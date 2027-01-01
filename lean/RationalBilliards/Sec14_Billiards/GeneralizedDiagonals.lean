/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec14_Billiards.OrbitsBetweenCorners
import RationalBilliards.Sec14_Billiards.SlitUnfoldingSurface
import RationalBilliards.Sec15_LShape.Diagonals

/-!
# Generalized diagonals of a polygonal domain, counted without orientation

A *generalized diagonal* of `Q` is a billiard trajectory that starts and ends at vertices of `Q` and
meets no vertex in between.  The vertices are all the ends of the sides of `Q` (`Sat18Cnt.ends Q`);
holes, slits and slits that end on other sides are allowed.

* `Table.IsGenDiagonal Q P w P' w' ℓ`: (D) a generalized diagonal with its orientation: it leaves
  the vertex `P` in the unit direction `w`, which points into `Q`, arrives at the vertex `P'`, has
  the length `ℓ`, and `w'` is the opposite of the direction of arrival;
* `Table.diagonalCount Q R`: (D) **`D_Q(R)`**, the number of generalized diagonals of length at most
  `R`, without orientation;
* `Table.IsGenDiagonal.symm`: **the reversed trajectory is a generalized diagonal of the same
  length**, and the reverse of the reverse is the diagonal, for every polygonal domain;
* `Table.finite_starts`, `Table.diagonalCount_lt_top`: finitely many diagonals of bounded length;
* `Table.two_mul_diagonalCount`: twice `D_Q(R)` is the number of diagonals with orientation plus the
  number of those that are their own reverse; the latter is bounded (`Table.finite_selfReverse`);
* `Table.sum_diagCount`: the number of diagonals with orientation is the sum of
  `Table.diagCount Q P P' R` over all pairs of vertices.

No `sorry`, no axiom.
-/

open Set Filter Topology

namespace RationalBilliards

/-- **the orbits of an involution on a finite set**: twice the number of orbits is the number of
points plus the number of fixed points -/
lemma two_mul_ncard_pairs {X : Type*} {A : Set X} (hA : A.Finite) {r : X → X}
    (hr : ∀ a ∈ A, r a ∈ A) (hrr : ∀ a ∈ A, r (r a) = a) :
    2 * ((fun a => s(a, r a)) '' A).ncard = A.ncard + {a ∈ A | r a = a}.ncard := by
  classical
  obtain ⟨A, rfl⟩ := hA.exists_finset_coe
  have h1 : ((fun a => s(a, r a)) '' (A : Set X)) = ↑(A.image fun a => s(a, r a)) := by simp
  have h2 : {a ∈ (A : Set X) | r a = a} = ↑(A.filter fun a => r a = a) := by ext; simp
  rw [h1, h2, ncard_coe_finset, ncard_coe_finset, ncard_coe_finset,
    Finset.card_eq_sum_card_image (fun a => s(a, r a)) A,
    Finset.card_eq_sum_card_fiberwise (s := A.filter fun a => r a = a)
      (t := A.image fun a => s(a, r a)) (f := fun a => s(a, r a))
      (fun a ha => Finset.mem_coe.2 (Finset.mem_image_of_mem _ (Finset.mem_filter.1 ha).1)),
    ← Finset.sum_add_distrib, mul_comm, ← smul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_congr rfl fun z hz => ?_
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hz
  have key : ∀ b ∈ A, s(b, r b) = s(a, r a) ↔ b = a ∨ b = r a := fun b hb => by
    rw [Sym2.eq_iff]
    constructor
    · rintro (⟨h, -⟩ | ⟨h, -⟩)
      · exact Or.inl h
      · exact Or.inr h
    · rintro (rfl | rfl)
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr ⟨rfl, hrr a ha⟩
  by_cases hfix : r a = a
  · have e1 : A.filter (fun b => s(b, r b) = s(a, r a)) = {a} := by
      ext b
      simp only [Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨hb, h⟩; rcases (key b hb).1 h with h | h
        · exact h
        · rw [h, hfix]
      · rintro rfl; exact ⟨ha, rfl⟩
    have e2 : (A.filter fun b => r b = b).filter (fun b => s(b, r b) = s(a, r a)) = {a} := by
      ext b
      simp only [Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨⟨hb, -⟩, h⟩; rcases (key b hb).1 h with h | h
        · exact h
        · rw [h, hfix]
      · rintro rfl; exact ⟨⟨ha, hfix⟩, rfl⟩
    rw [e1, e2]; rfl
  · have e1 : A.filter (fun b => s(b, r b) = s(a, r a)) = {a, r a} := by
      ext b
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hb, h⟩; exact (key b hb).1 h
      · rintro (rfl | rfl)
        · exact ⟨ha, rfl⟩
        · exact ⟨hr a ha, (key _ (hr a ha)).2 (Or.inr rfl)⟩
    have e2 : (A.filter fun b => r b = b).filter (fun b => s(b, r b) = s(a, r a)) = ∅ := by
      ext b
      simp only [Finset.mem_filter, Finset.notMem_empty, iff_false]
      rintro ⟨⟨hb, hbb⟩, h⟩
      rcases (key b hb).1 h with h | h
      · exact hfix (h ▸ hbb)
      · rw [h, hrr a ha] at hbb; exact hfix hbb.symm
    rw [e1, e2, Finset.card_pair (Ne.symm hfix)]; rfl

namespace Table

open PolySystem Sat18Cnt

variable {Q : Table}

/-! ### The definitions -/

/-- (D) **a generalized diagonal of `Q` with its orientation**: the billiard trajectory that leaves
the vertex `P` in the unit direction `w`, pointing into `Q`, arrives at the vertex `P'` after
finitely many reflections in open sides, so that it meets no vertex in between; `ℓ` is its length
and `w'` is the opposite of the direction in which it arrives.  A direction `w` that points into `Q`
near `P` determines the corner of `Q` at `P` from which the trajectory starts, also when several
corners of `Q` have the vertex `P` in common, and a slit is met on the bank from which the
trajectory comes.  A side of `Q` is not a diagonal, since `w` points into the open set `Q`.  So
`(P, w)` is the diagonal with its orientation and `(P', w')` is the same diagonal with the other
one. -/
structure IsGenDiagonal (Q : Table) (P w P' w' : ℂ) (ℓ : ℝ) : Prop where
  start : P ∈ ends Q
  stop : P' ∈ ends Q
  diagonal : Q.IsDiagonal P P' w ℓ
  arrive : ∃ k x, Q.billiard.orbit ⟨(), P, w⟩ k = some x ∧ Q.billiard.hitPoint x = P' ∧
    w' = -x.vel

/-- (D) **`D_Q(R)`**: the number of generalized diagonals of `Q` (billiard trajectories that start
and end at vertices of `Q` and meet no vertex in between) of length at most `R`, counted without
orientation.  The diagonal that starts as `(P, w)` and whose reverse starts as `(P', w')` is counted
as the unordered pair of `(P, w)` and `(P', w')`: a diagonal and its reverse count once, and a
diagonal that is its own reverse, because it hits a side at a right angle, counts once.  The
vertices are the ends of all sides, those of slits and holes included. -/
noncomputable def diagonalCount (Q : Table) (R : ℝ) : ℕ∞ :=
  {d : Sym2 (ℂ × ℂ) | ∃ P w P' w' ℓ, Q.IsGenDiagonal P w P' w' ℓ ∧ ℓ ≤ R ∧
    d = s((P, w), (P', w'))}.encard

/-! ### The flow of the table and the flow of the unfolding -/

lemma billiard_marked (Q : Table) : ∀ i, Q.billiard.marked i = ∅ := fun _ => rfl

lemma unfolding_marked (Q : Table) : ∀ g, Q.unfolding.marked g = ∅ := fun _ => rfl

lemma mem_obstacles_billiard {i : Unit} {p : ℂ} : p ∈ Q.billiard.obstacles i ↔ p ∈ ends Q :=
  mem_obstacles_iff (billiard_marked Q)

lemma mem_obstacles_unfolding {g : Q.reflGroup} {p : ℂ} :
    (g : ℂ ≃ₗᵢ[ℝ] ℂ) p ∈ Q.unfolding.obstacles g ↔ p ∈ ends Q := by
  rw [mem_obstacles_iff (unfolding_marked Q)]
  have hi := (g : ℂ ≃ₗᵢ[ℝ] ℂ).injective
  constructor
  · rintro ⟨e₂, he₂, h⟩
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 (show e₂ ∈ Q.sides.image (orientSide g) from he₂)
    refine ⟨e, he, ?_⟩
    unfold orientSide at h
    split_ifs at h
    · exact h.imp (fun h => hi h) fun h => hi h
    · exact h.symm.imp (fun h => hi h) fun h => hi h
  · rintro ⟨e, he, h⟩
    refine ⟨orientSide g e, Finset.mem_image.2 ⟨e, he, rfl⟩, ?_⟩
    unfold orientSide
    split_ifs
    · exact h.imp (fun h => congrArg _ h) fun h => congrArg _ h
    · exact h.symm.imp (fun h => congrArg _ h) fun h => congrArg _ h

/-- the generalized diagonals are the trajectories of the billiard from corner to corner -/
lemma isGenDiagonal_iff (hQ : Q.IsPolygonalDomain) {P w P' w' : ℂ} {ℓ : ℝ} :
    Q.IsGenDiagonal P w P' w' ℓ ↔
      ∃ k x, Q.billiard.IsConn ⟨(), P, w⟩ k x ℓ ∧ Q.billiard.hitPoint x = P' ∧ w' = -x.vel := by
  have hW := hQ.billiard_wellFormed
  have hM := billiard_marked Q
  constructor
  · rintro ⟨h1, h2, ⟨h3, h4, k, x, h5, h6, h7⟩, k', x', h8, h9, h10⟩
    have hx : Q.billiard.hitPoint x ∈ Q.billiard.obstacles x.piece := by
      rw [h6]; exact mem_obstacles_billiard.2 h2
    have hx' : Q.billiard.hitPoint x' ∈ Q.billiard.obstacles x'.piece := by
      rw [h9]; exact mem_obstacles_billiard.2 h2
    obtain ⟨rfl, rfl⟩ := orbit_end_unique hW hM h5 hx h8 hx'
    refine ⟨k, x, ⟨h3, mem_obstacles_billiard.2 h1, ?_, h5, hx, h7⟩, h6, h10⟩
    obtain ⟨u, hu, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 h4
    have hu0 : (0 : ℝ) < u := hu
    refine (half_pos hu0).trans_le (le_hitTime hW (⟨(), P, w⟩ : State Unit)
      (norm_ne_zero_iff.1 (by rw [h3]; exact one_ne_zero)) fun t ht0 ht => ?_)
    exact hsub ⟨ht0, by linarith⟩
  · rintro ⟨k, x, h, h6, h10⟩
    refine ⟨mem_obstacles_billiard.1 h.start, h6 ▸ mem_obstacles_billiard.1 h.stop,
      ⟨h.norm, ?_, k, x, h.orbit, h6, h.len⟩, k, x, h.orbit, h6, h10⟩
    filter_upwards [Ioo_mem_nhdsGT h.enter] with t ht
    exact mem_piece_of_lt_hitTime (S := Q.billiard) ⟨(), P, w⟩ ht.1 ht.2

lemma sum_segLength_lift (hQ : Q.IsPolygonalDomain) (g : Q.reflGroup) (c : State Unit) (k : ℕ) :
    ∑ l ∈ Finset.range k, Q.unfolding.segLength (Q.unfolding.orbit (Q.liftState g c) l) =
      ∑ l ∈ Finset.range k, Q.billiard.segLength (Q.billiard.orbit c l) := by
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [orbit_lift hQ]
  cases Q.billiard.orbit c l with
  | none => rfl
  | some b => exact segLength_liftState _ b

/-- **the trajectories of the unfolding from corner to corner are the lifts of those of the
billiard** -/
lemma isConn_lift_iff (hQ : Q.IsPolygonalDomain) (g : Q.reflGroup) {c : State Unit} {k : ℕ}
    {y : State Q.reflGroup} {ℓ : ℝ} : Q.unfolding.IsConn (Q.liftState g c) k y ℓ ↔
      ∃ x, Q.billiard.IsConn c k x ℓ ∧ y = Q.liftState (g * Q.word c k) x := by
  have hn : ‖(Q.liftState g c).vel‖ = ‖c.vel‖ := LinearIsometryEquiv.norm_map _ _
  constructor
  · intro h
    have h1 := h.orbit
    rw [orbit_lift hQ] at h1
    obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.1 h1
    refine ⟨x, ⟨hn ▸ h.norm, mem_obstacles_billiard.2 (mem_obstacles_unfolding.1 h.start), ?_, hx,
      mem_obstacles_billiard.2 ?_, ?_⟩, rfl⟩
    · have := h.enter; rwa [hitTime_liftState] at this
    · have := h.stop; rw [hitPoint_liftState] at this; exact mem_obstacles_unfolding.1 this
    · rw [h.len, sum_segLength_lift hQ]
  · rintro ⟨x, h, rfl⟩
    refine ⟨hn.trans h.norm, mem_obstacles_unfolding.2 (mem_obstacles_billiard.1 h.start), ?_, ?_,
      ?_, ?_⟩
    · rw [hitTime_liftState]; exact h.enter
    · rw [orbit_lift hQ, h.orbit]; rfl
    · rw [hitPoint_liftState]
      exact mem_obstacles_unfolding.2 (mem_obstacles_billiard.1 h.stop)
    · rw [h.len, sum_segLength_lift hQ]

lemma bar_liftState (g : Q.reflGroup) (c : State Unit) :
    Q.unfolding.bar (Q.liftState g c) = Q.liftState g (Q.billiard.bar c) := by
  refine State.ext rfl ?_ ?_
  · exact hitPoint_liftState g c
  · exact (map_neg _ _).symm

/-- **the billiard flow is reversible**: the reversed trajectory from corner to corner -/
theorem isConn_reverse (hQ : Q.IsPolygonalDomain) {c x : State Unit} {k : ℕ} {ℓ : ℝ}
    (h : Q.billiard.IsConn c k x ℓ) : Q.billiard.IsConn (Q.billiard.bar x) k (Q.billiard.bar c) ℓ
      := by
  have h1 := ((isConn_lift_iff hQ 1).2 ⟨x, h, rfl⟩).reverse (unfolding_isGlued hQ)
    (unfolding_marked Q)
  rw [bar_liftState, bar_liftState] at h1
  obtain ⟨x', h2, h3⟩ := (isConn_lift_iff hQ _).1 h1
  rwa [(liftState_injective h3).2]

/-- **the reverse of a generalized diagonal** is a generalized diagonal of the same length, and the
reverse of the reverse is the diagonal -/
theorem IsGenDiagonal.symm (hQ : Q.IsPolygonalDomain) {P w P' w' : ℂ} {ℓ : ℝ}
    (h : Q.IsGenDiagonal P w P' w' ℓ) : Q.IsGenDiagonal P' w' P w ℓ := by
  obtain ⟨k, x, h1, rfl, rfl⟩ := (isGenDiagonal_iff hQ).1 h
  have hc := obstacle_not_mem hQ.billiard_wellFormed (billiard_marked Q) h1.start
  refine (isGenDiagonal_iff hQ).2 ⟨k, _, isConn_reverse hQ h1, ?_, (neg_neg w).symm⟩
  exact hitPoint_rev_leg hQ.billiard_wellFormed (⟨(), P, w⟩ : State Unit)
    (vel_ne_zero_of_hitTime h1.enter hc) h1.enter hc

/-- the start of a generalized diagonal, with its direction, determines the end and the length -/
theorem IsGenDiagonal.unique (hQ : Q.IsPolygonalDomain) {P w P' w' P₁ w₁ : ℂ} {ℓ ℓ₁ : ℝ}
    (h : Q.IsGenDiagonal P w P' w' ℓ) (h₁ : Q.IsGenDiagonal P w P₁ w₁ ℓ₁) :
    P' = P₁ ∧ w' = w₁ ∧ ℓ = ℓ₁ := by
  obtain ⟨k, x, a1, rfl, rfl⟩ := (isGenDiagonal_iff hQ).1 h
  obtain ⟨k', x', b1, rfl, rfl⟩ := (isGenDiagonal_iff hQ).1 h₁
  obtain ⟨-, rfl, rfl⟩ := a1.unique hQ.billiard_wellFormed (billiard_marked Q) b1
  exact ⟨rfl, rfl, rfl⟩

/-! ### The starts -/

/-- (D) the starts `(P, w)` of the generalized diagonals of length at most `R`, that is the
generalized diagonals with their orientation -/
def diagonalStarts (Q : Table) (R : ℝ) : Set (ℂ × ℂ) :=
  {d | ∃ P' w' ℓ, Q.IsGenDiagonal d.1 d.2 P' w' ℓ ∧ ℓ ≤ R}

lemma diagonalStarts_eq (hQ : Q.IsPolygonalDomain) (R : ℝ) : Q.diagonalStarts R =
    (fun c : State Unit => (c.pos, c.vel)) ''
      {c | ∃ k x ℓ, Q.billiard.IsConn c k x ℓ ∧ ℓ ≤ R} := by
  ext ⟨P, w⟩
  constructor
  · rintro ⟨P', w', ℓ, h, hR⟩
    obtain ⟨k, x, h1, -, -⟩ := (isGenDiagonal_iff hQ).1 h
    exact ⟨⟨(), P, w⟩, ⟨k, x, ℓ, h1, hR⟩, rfl⟩
  · rintro ⟨⟨⟨⟩, P, w⟩, ⟨k, x, ℓ, h1, hR⟩, h⟩
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 h
    exact ⟨_, _, ℓ, (isGenDiagonal_iff hQ).2 ⟨k, x, h1, rfl, rfl⟩, hR⟩

lemma injective_posVel : Function.Injective fun c : State Unit => (c.pos, c.vel) := by
  rintro ⟨⟨⟩, p, v⟩ ⟨⟨⟩, p', v'⟩ h
  obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 h
  rfl

/-- the starts in the unfolding are the lifts of the starts in the table, one in each copy -/
lemma starts_unfolding (hQ : Q.IsPolygonalDomain) (R : ℝ) :
    {c : State Q.reflGroup | ∃ k x ℓ, Q.unfolding.IsConn c k x ℓ ∧ ℓ ≤ R} =
      (fun t : Q.reflGroup × State Unit => Q.liftState t.1 t.2) ''
        (univ ×ˢ {c | ∃ k x ℓ, Q.billiard.IsConn c k x ℓ ∧ ℓ ≤ R}) := by
  ext c
  constructor
  · rintro ⟨k, x, ℓ, h, hR⟩
    rw [← liftState_proj c] at h
    obtain ⟨x', h', -⟩ := (isConn_lift_iff hQ _).1 h
    exact ⟨(c.piece, proj c), ⟨mem_univ _, k, x', ℓ, h', hR⟩, liftState_proj c⟩
  · rintro ⟨⟨g, c⟩, ⟨-, k, x, ℓ, h, hR⟩, rfl⟩
    exact ⟨k, _, ℓ, (isConn_lift_iff hQ g).2 ⟨x, h, rfl⟩, hR⟩

/-- **finitely many generalized diagonals of bounded length** -/
theorem finite_starts (hQ : Q.IsPolygonalDomain) (hr : Q.IsRational) (R : ℝ) :
    (Q.diagonalStarts R).Finite := by
  have : Finite Q.reflGroup := hr.to_subtype
  have h1 := finite_isConn (unfolding_isGlued hQ) (unfolding_marked Q) R
  rw [starts_unfolding hQ] at h1
  rw [diagonalStarts_eq hQ]
  refine Finite.image _ ?_
  have h2 := h1.preimage (f := fun c : State Unit => Q.liftState 1 c)
    (fun a _ b _ h => (liftState_injective h).2)
  exact h2.subset fun c hc => ⟨(1, c), ⟨mem_univ _, hc⟩, rfl⟩

/-- **`|G_Q|` starts in the unfolding over each start in the table** -/
theorem ncard_starts_unfolding (hQ : Q.IsPolygonalDomain) (R : ℝ) :
    {c : State Q.reflGroup | ∃ k x ℓ, Q.unfolding.IsConn c k x ℓ ∧ ℓ ≤ R}.ncard =
      Q.groupOrder * (Q.diagonalStarts R).ncard := by
  rw [starts_unfolding hQ, ncard_image_of_injective, ncard_prod, ncard_univ, diagonalStarts_eq hQ,
    ncard_image_of_injective _ injective_posVel]
  · rfl
  · rintro ⟨g, c⟩ ⟨g', c'⟩ h
    obtain ⟨rfl, rfl⟩ := liftState_injective h
    rfl

open Classical in
/-- (D) the start of the reversed diagonal -/
noncomputable def reverseStart (Q : Table) (d : ℂ × ℂ) : ℂ × ℂ :=
  if h : ∃ d' : ℂ × ℂ, ∃ ℓ, Q.IsGenDiagonal d.1 d.2 d'.1 d'.2 ℓ then h.choose else d

lemma reverseStart_eq (hQ : Q.IsPolygonalDomain) {P w P' w' : ℂ} {ℓ : ℝ}
    (h : Q.IsGenDiagonal P w P' w' ℓ) : Q.reverseStart (P, w) = (P', w') := by
  have hex : ∃ d' : ℂ × ℂ, ∃ ℓ, Q.IsGenDiagonal (P, w).1 (P, w).2 d'.1 d'.2 ℓ :=
    ⟨(P', w'), ℓ, h⟩
  unfold reverseStart
  rw [dite_eq_left_of_eq_true (eq_true hex)]
  obtain ⟨ℓ', h'⟩ := hex.choose_spec
  obtain ⟨h1, h2, -⟩ := h'.unique hQ h
  exact Prod.ext h1 h2

/-- `D_Q(R)` counts the orbits of the reversal on the starts -/
lemma diagonalCount_eq (hQ : Q.IsPolygonalDomain) (R : ℝ) : Q.diagonalCount R =
    ((fun d => s(d, Q.reverseStart d)) '' Q.diagonalStarts R).encard := by
  unfold diagonalCount
  congr 1
  ext z
  constructor
  · rintro ⟨P, w, P', w', ℓ, h, hR, rfl⟩
    exact ⟨(P, w), ⟨P', w', ℓ, h, hR⟩, by simp only [reverseStart_eq hQ h]⟩
  · rintro ⟨⟨P, w⟩, ⟨P', w', ℓ, h, hR⟩, rfl⟩
    exact ⟨P, w, P', w', ℓ, h, hR, by simp only [reverseStart_eq hQ h]⟩

theorem diagonalCount_lt_top (hQ : Q.IsPolygonalDomain) (hr : Q.IsRational) (R : ℝ) :
    Q.diagonalCount R < ⊤ := by
  rw [diagonalCount_eq hQ]
  exact ((finite_starts hQ hr R).image _).encard_lt_top

/-- (D) the generalized diagonals that are their own reverse -/
def selfReverse (Q : Table) (R : ℝ) : Set (ℂ × ℂ) :=
  {d | ∃ ℓ, Q.IsGenDiagonal d.1 d.2 d.1 d.2 ℓ ∧ ℓ ≤ R}

/-- **twice `D_Q(R)`** is the number of diagonals with orientation plus the number of those that are
their own reverse -/
theorem two_mul_diagonalCount (hQ : Q.IsPolygonalDomain) (hr : Q.IsRational) (R : ℝ) :
    2 * (Q.diagonalCount R).toNat = (Q.diagonalStarts R).ncard + (Q.selfReverse R).ncard := by
  have h1 := two_mul_ncard_pairs (finite_starts hQ hr R) (r := Q.reverseStart)
    (by
      rintro ⟨P, w⟩ ⟨P', w', ℓ, h, hR⟩
      rw [reverseStart_eq hQ h]; exact ⟨P, w, ℓ, h.symm hQ, hR⟩)
    (by
      rintro ⟨P, w⟩ ⟨P', w', ℓ, h, hR⟩
      rw [reverseStart_eq hQ h, reverseStart_eq hQ (h.symm hQ)])
  have h2 : {d ∈ Q.diagonalStarts R | Q.reverseStart d = d} = Q.selfReverse R := by
    ext ⟨P, w⟩
    constructor
    · rintro ⟨⟨P', w', ℓ, h, hR⟩, h'⟩
      rw [reverseStart_eq hQ h] at h'
      obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 h'
      exact ⟨ℓ, h, hR⟩
    · rintro ⟨ℓ, h, hR⟩
      exact ⟨⟨P, w, ℓ, h, hR⟩, reverseStart_eq hQ h⟩
  rw [h2] at h1
  rw [diagonalCount_eq hQ]; exact h1

/-- **a diagonal that is its own reverse has one of finitely many directions**: it hits a side at a
right angle (its middle point is on this side), so that its direction is not generic -/
theorem IsGenDiagonal.not_generic (hQ : Q.IsPolygonalDomain) {P w : ℂ} {ℓ : ℝ}
    (h : Q.IsGenDiagonal P w P w ℓ) : ‖w‖ = 1 ∧ ¬ Q.IsGeneric w := by
  have hS := unfolding_isGlued hQ
  have hW := hS.wellFormed
  have hM := unfolding_marked Q
  obtain ⟨k, x, h1, h2, h3⟩ := (isGenDiagonal_iff hQ).1 h
  refine ⟨h1.norm, fun hgen => ?_⟩
  have hw0 : w ≠ 0 := norm_ne_zero_iff.1 (by rw [show ‖w‖ = 1 from h1.norm]; exact one_ne_zero)
  set c : State Unit := ⟨(), P, w⟩ with hc
  have hbar : Q.billiard.bar x = c := State.ext rfl h2 h3.symm
  have h4 := (isConn_lift_iff hQ 1).2 ⟨x, h1, rfl⟩
  obtain ⟨y, e, hy0, hyk, hy, he⟩ := exists_states hS h4.enter (obstacle_not_mem hW hM h4.start)
    h4.orbit
  set g₁ : Q.reflGroup := 1 * Q.word c k with hg₁
  have hyb : Q.unfolding.bar (y k) = act g₁ (y 0) := by
    rw [hyk, bar_liftState, hbar, hy0, act_liftState, mul_one]
  -- the reversal is the image under an element of the group
  have key : ∀ j ≤ k, Q.unfolding.bar (y (k - j)) = act g₁ (y j) := fun j hj => by
    have a1 := orbit_bar hS hM he j hj
    rw [hyb, orbit_act hQ, hy0, (hy j hj).1] at a1
    exact (Option.some.inj a1).symm
  have hvel : ∀ j ≤ k, (y j).vel = w := fun j hj => by
    rw [(hy j hj).2.1]; rfl
  have hv : (g₁ : ℂ ≃ₗᵢ[ℝ] ℂ) w = -w := by
    have := congrArg State.vel (key 0 (Nat.zero_le _))
    change -(y (k - 0)).vel = (g₁ : ℂ ≃ₗᵢ[ℝ] ℂ) (y 0).vel at this
    rw [hvel _ (by omega), hvel _ (Nat.zero_le _)] at this
    exact this.symm
  have hp : ∀ j ≤ k, (y (k - j)).piece = g₁ * (y j).piece := fun j hj =>
    congrArg State.piece (key j hj)
  rcases Nat.even_or_odd' k with ⟨m, rfl | rfl⟩
  · have a1 := hp m (by omega)
    rw [show 2 * m - m = m by omega] at a1
    have a2 : g₁ = 1 := by simpa using a1.symm
    rw [a2] at hv
    have a3 : w = -w := hv
    exact hw0 (by linear_combination a3 / 2)
  · obtain ⟨a1, -, a3, -⟩ := he m (by omega)
    have a4 := hp m (by omega)
    rw [show 2 * m + 1 - m = m + 1 by omega, a3] at a4
    obtain ⟨f, hf, hfe⟩ := Finset.mem_image.1
      (show e m ∈ Q.sides.image (orientSide ((y m).piece : ℂ ≃ₗᵢ[ℝ] ℂ)) from a1)
    set g := (y m).piece
    have a5 : g * ⟨linRefl (f.2 - f.1), Q.linRefl_mem hf⟩ = g₁ * g := by
      rw [← unfolding_next_orientSide Q g hf, hfe]; exact a4
    have hd : f.2 - f.1 ≠ 0 := sub_ne_zero.2 (hQ.side_ne f hf).symm
    have a6 : ∀ z, (g : ℂ ≃ₗᵢ[ℝ] ℂ) (linRefl (f.2 - f.1) z) =
        (g₁ : ℂ ≃ₗᵢ[ℝ] ℂ) ((g : ℂ ≃ₗᵢ[ℝ] ℂ) z) := fun z =>
      congrArg (fun q : Q.reflGroup => (q : ℂ ≃ₗᵢ[ℝ] ℂ) z) a5
    have hg0 : ∀ z, (g : ℂ ≃ₗᵢ[ℝ] ℂ) z = 0 → z = 0 := fun z hz =>
      (map_eq_zero_iff (g : ℂ ≃ₗᵢ[ℝ] ℂ) (g : ℂ ≃ₗᵢ[ℝ] ℂ).injective).1 hz
    rcases hgen g₁ g₁.2 (Or.inr hv) with b | b
    · have := a6 (Complex.I * (f.2 - f.1))
      rw [b, linRefl_I_mul, map_neg] at this
      have := hg0 (Complex.I * (f.2 - f.1)) (by linear_combination -this / 2)
      exact (mul_ne_zero Complex.I_ne_zero hd) this
    · have := a6 (f.2 - f.1)
      rw [b, linRefl_self] at this
      exact hd (hg0 _ (by linear_combination this / 2))

lemma finite_ends (Q : Table) : (ends Q).Finite := by
  have := Q.billiard.finite_obstacles ()
  exact this.subset fun p hp => mem_obstacles_billiard.2 hp

/-- **the number of generalized diagonals that are their own reverse is bounded** -/
theorem finite_selfReverse (hQ : Q.IsPolygonalDomain) (hr : Q.IsRational) :
    (⋃ R, Q.selfReverse R).Finite := by
  refine ((finite_ends Q).prod (finite_nonGeneric hr)).subset ?_
  rintro ⟨P, w⟩ h
  obtain ⟨R, ℓ, h, -⟩ := mem_iUnion.1 h
  exact ⟨h.start, h.not_generic hQ⟩

/-- `D_Q(R)` and the diagonals with orientation -/
theorem diagonalCount_near (hQ : Q.IsPolygonalDomain) (hr : Q.IsRational) :
    ∃ K : ℝ, ∀ R, |2 * ((Q.diagonalCount R).toNat : ℝ) - (Q.diagonalStarts R).ncard| ≤ K := by
  refine ⟨(⋃ R, Q.selfReverse R).ncard, fun R => ?_⟩
  have h1 := two_mul_diagonalCount hQ hr R
  have h2 := ncard_le_ncard (subset_iUnion Q.selfReverse R) (finite_selfReverse hQ hr)
  have h3 : 2 * ((Q.diagonalCount R).toNat : ℝ) =
      (Q.diagonalStarts R).ncard + (Q.selfReverse R).ncard := by exact_mod_cast h1
  rw [h3, add_sub_cancel_left, abs_of_nonneg (Nat.cast_nonneg _)]
  exact_mod_cast h2

/-! ### Diagonals between two given vertices -/

/-- **the diagonals with orientation, sorted by their ends**: their number is the sum over all pairs
of vertices `P`, `P'` of the number `Table.diagCount Q P P' R` of directions at `P` in which a
diagonal of length at most `R` runs to `P'` -/
theorem sum_diagCount (hQ : Q.IsPolygonalDomain) (hr : Q.IsRational) (R : ℝ) :
    (Q.diagonalStarts R).ncard = ∑ P ∈ (finite_ends Q).toFinset,
      ∑ P' ∈ (finite_ends Q).toFinset, Q.diagCount P P' R := by
  classical
  have hfin := finite_starts hQ hr R
  have hmem : ∀ d ∈ Q.diagonalStarts R, d.1 ∈ ends Q ∧ (Q.reverseStart d).1 ∈ ends Q := by
    rintro ⟨P, w⟩ ⟨P', w', ℓ, h, -⟩
    rw [reverseStart_eq hQ h]; exact ⟨h.start, h.stop⟩
  rw [ncard_eq_toFinset_card _ hfin, Finset.card_eq_sum_card_fiberwise
    (f := fun d => (d.1, (Q.reverseStart d).1))
    (t := (finite_ends Q).toFinset ×ˢ (finite_ends Q).toFinset)
    (fun d hd => by
      have := hmem d (hfin.mem_toFinset.1 hd)
      simp [this.1, this.2]), Finset.sum_product]
  refine Finset.sum_congr rfl fun P hP => Finset.sum_congr rfl fun P' hP' => ?_
  rw [Finite.mem_toFinset] at hP hP'
  have h1 : {w : ℂ | ∃ ℓ ≤ R, Q.IsDiagonal P P' w ℓ} = Prod.snd ''
      (↑(hfin.toFinset.filter fun d => (d.1, (Q.reverseStart d).1) = (P, P')) : Set (ℂ × ℂ)) := by
    ext w
    simp only [Finset.coe_filter, Finite.mem_toFinset, mem_image, mem_ofPred_eq, Prod.mk.injEq,
      Prod.exists, exists_eq_right]
    constructor
    · rintro ⟨ℓ, hR, h⟩
      obtain ⟨-, -, k, x, h1, h2, -⟩ := id h
      have h3 : Q.IsGenDiagonal P w P' (-x.vel) ℓ := ⟨hP, hP', h, k, x, h1, h2, rfl⟩
      exact ⟨P, ⟨_, _, ℓ, h3, hR⟩, rfl, by rw [reverseStart_eq hQ h3]⟩
    · rintro ⟨_, ⟨P₁, w₁, ℓ, h, hR⟩, rfl, h2⟩
      rw [reverseStart_eq hQ h] at h2
      obtain rfl : P₁ = P' := h2
      exact ⟨ℓ, hR, h.diagonal⟩
  rw [diagCount, h1, InjOn.ncard_image, ncard_coe_finset]
  rintro ⟨P₁, w₁⟩ h ⟨P₂, w₂⟩ h' (rfl : w₁ = w₂)
  simp only [Finset.coe_filter, mem_ofPred_eq, Prod.mk.injEq] at h h'
  rw [h.2.1, h'.2.1]

end Table

end RationalBilliards
