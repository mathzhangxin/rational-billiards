/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec15_LShape.CoreCurveNonzero

/-!
# The unbranched cyclic covers of a polygonal surface: connectedness, vertices, genus

"For a nonzero class `χ ∈ H¹(Z;𝔽_p)` let `Z_χ → Z` be the associated connected unbranched cyclic
cover of degree `p`, with the pulled-back translation structure and marked at its zeros"
(tex 6118–6121).  "By the Riemann–Hurwitz formula the genus `h_i` of `Z_i` satisfies
`h_i - 1 = p_i (h_{i-1} - 1)` … Each double zero of `Z_{i-1}` has `p_i` preimages, all double zeros"
(tex 6237–6240).  Proved here for polygonal surfaces:

* `isLinked_cover`: `Z_χ` is connected if `χ` is not a coboundary;
* `mem_cornerClass_cover`, `ncard_vertex_cover`: over each vertex there are `p` vertices, and the
  corners around each of them are the corners around the vertex below (the cover is unbranched);
* `hasGenus_cover`: the genus is `p(h - 1) + 1`;
* `IsDZ`, `IsDZ.cover`: with `h - 1` double zeros below there are `p(h - 1)` double zeros above;
* `exists_isDZ_of_genus_two`: the induction over the prime factors of `g - 1` (tex 6232–6240).
-/

open Set Module MeasureTheory

namespace RationalBilliards
namespace PolySystem

variable {ι : Type*} {S : PolySystem ι}

variable (S) in
/-- (D) at each corner of a piece one side starts (a simple polygon) -/
def SimpleCorners : Prop :=
  ∀ i, ∀ e ∈ S.sides i, ∀ e' ∈ S.sides i, e.1 = e'.1 → e = e'

/-- (D) the corner at which a side starts -/
def corner (x : S.Side) : ι × ℂ := (x.1, x.2.1.1)

lemma corner_inj (hU : S.SimpleCorners) {x y : S.Side} (h : corner x = corner y) : x = y := by
  obtain ⟨i, e, he⟩ := x
  obtain ⟨j, e', he'⟩ := y
  obtain rfl : i = j := congrArg Prod.fst h
  exact Side.ext' rfl (hU i e he e' he' (congrArg Prod.snd h))

section

variable (hS : S.IsTranslationSurface) (hP : S.IsPolygonal) (hL : S.IsLinked)
  {K : Type*} [AddCommGroup K]

open Classical in
/-- (D) a function of the sides as a function of the corners -/
noncomputable def ofCorner (t : S.Side → K) (w : ι × ℂ) : K :=
  if h : ∃ x : S.Side, corner x = w then t h.choose else 0

lemma ofCorner_corner (hU : S.SimpleCorners) (t : S.Side → K) (x : S.Side) :
    ofCorner t (corner x) = t x := by
  have h : ∃ y : S.Side, corner y = corner x := ⟨x, rfl⟩
  unfold ofCorner
  rw [dite_eq_left_of_eq_true (eq_true h), corner_inj hU h.choose_spec]

/-- one gluing step between corners is `rot ∘ τ` or its inverse -/
lemma ofCorner_step (hU : S.SimpleCorners) {t χ : S.Side → K}
    (ht : ∀ x, t ((cells hS hP hL).rot (glueSide hS x)) = t x + χ x)
    (hχ : ∀ x, χ (glueSide hS x) = -χ x) (x : S.Side) {q : ℂ}
    (hq : q = x.2.1.1 ∨ q = x.2.1.2) :
    ofCorner t (S.next x.1 x.2.1, q + S.shift x.1 x.2.1) = ofCorner t (x.1, q) + χ x := by
  rcases hq with rfl | rfl
  · have h1 : corner ((cells hS hP hL).rot (glueSide hS x)) =
        (S.next x.1 x.2.1, x.2.1.1 + S.shift x.1 x.2.1) :=
      Prod.ext rfl (Loop.rot_ends hS hP hL (glueSide hS x))
    rw [← h1, ofCorner_corner hU, ht]
    exact congrArg (· + χ x) (ofCorner_corner hU t x).symm
  · have h1 : corner ((cells hS hP hL).rot x) = (x.1, x.2.1.2) :=
      Prod.ext rfl (Loop.rot_ends hS hP hL x)
    have h2 := ht (glueSide hS x)
    rw [Loop.glueSide_glueSide, hχ] at h2
    rw [← h1, ofCorner_corner hU, h2]
    have h3 : ofCorner t (corner (glueSide hS x)) = _ := ofCorner_corner hU t (glueSide hS x)
    show ofCorner t (corner (glueSide hS x)) = _
    rw [h3]; abel

end

variable {p : ℕ} [Finite ι] [hp : Fact p.Prime] (hS : S.IsTranslationSurface)
  (hP : S.IsPolygonal) (hL : S.IsLinked)

/-- **a closed cochain has no monodromy around the vertices**: around each vertex it is the
difference of a function of the corners -/
theorem exists_corner_potential (hU : S.SimpleCorners) {x : S.Side → ZMod p}
    (hx : x ∈ closedCo p hS hP hL) :
    ∃ T : ι × ℂ → ZMod p, ∀ (s : S.Side) (q : ℂ), (q = s.2.1.1 ∨ q = s.2.1.2) →
      T (S.next s.1 s.2.1, q + S.shift s.1 s.2.1) = T (s.1, q) + x s := by
  classical
  have : Finite S.Vertex := Finite.of_surjective _ (cells hS hP hL).start_surj
  let := Fintype.ofFinite S.Vertex
  obtain ⟨t, ht⟩ := (cells hS hP hL).exists_corner_function (ZMod p) (fun a ha u w huw => by
    have h1 : S.cornerClass (corner u) = S.cornerClass (corner w) := congrArg Subtype.val huw
    have h2 : Relation.EqvGen S.CornerStep (corner u) (corner w) := by
      have : corner w ∈ S.cornerClass (corner w) := Relation.EqvGen.refl _
      rw [← h1] at this; exact this
    have h3 : ∀ v v', Relation.EqvGen S.CornerStep v v' → ofCorner a v = ofCorner a v' := by
      intro v v' h
      induction h with
      | rel v v' h =>
        obtain ⟨e, he, hq, rfl⟩ := h
        have := ofCorner_step hS hP hL hU (t := a) (χ := 0)
          (fun x => by rw [Pi.zero_apply, add_zero]; exact ha x) (by simp) ⟨v.1, e, he⟩ hq
        rw [Pi.zero_apply, add_zero] at this
        exact this.symm
      | refl v => rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
    rw [← ofCorner_corner hU a u, ← ofCorner_corner hU a w]
    exact h3 _ _ h2) (χ := x) (by unfold closedCo at hx; convert hx)
  exact ⟨ofCorner t, fun s q hq => ofCorner_step hS hP hL hU ht hx.1 s hq⟩

/-! ### The cover -/

section Cover

variable {x : S.Side → ZMod p}

omit [Finite ι] hp in
lemma isPolygonal_cover (hP : S.IsPolygonal) (χ : ι → ℂ × ℂ → ZMod p) :
    (S.cyclicCover χ).IsPolygonal := fun i => hP i.1

/-- **the cover is connected** (tex 6118–6119) -/
theorem isLinked_cover (hx : x ∈ closedCo p hS hP hL) (hx' : x ∉ exactCo p hS hP hL) :
    (S.cyclicCover (ofSide x)).IsLinked := by
  let Z := S.cyclicCover (ofSide x)
  let R : ι × ZMod p → ι × ZMod p → Prop := fun a b => ∃ e ∈ Z.sides a, Z.next a e = b
  have hZ := isTranslationSurface_cyclicCover S (ofSide x) hS (isCochain_ofSide hS hP hL hx)
  have hsymm : ∀ {a b}, Relation.ReflTransGen R a b → Relation.ReflTransGen R b a := by
    intro a b h
    induction h with
    | refl => exact .refl
    | @tail c d _ h ih =>
      obtain ⟨e, he, rfl⟩ := h
      exact (Relation.ReflTransGen.single
        ⟨_, hZ.glued_mem c e he, hZ.next_next c e he⟩).trans ih
  -- the deck group
  have hdeck : ∀ (d : ZMod p) {a b}, Relation.ReflTransGen R a b →
      Relation.ReflTransGen R (a.1, a.2 + d) (b.1, b.2 + d) := by
    intro d a b h
    induction h with
    | refl => exact .refl
    | @tail c c' _ h ih =>
      obtain ⟨e, he, rfl⟩ := h
      exact ih.tail ⟨e, he, Prod.ext rfl (by
        show c.2 + d + ofSide x c.1 e = c.2 + ofSide x c.1 e + d; ring)⟩
  -- every piece is reached on some sheet
  have hreach : ∀ i j, ∃ k, Relation.ReflTransGen R (i, 0) (j, k) := by
    intro i j
    have h := hL i j
    induction h with
    | refl => exact ⟨0, .refl⟩
    | tail _ h ih =>
      obtain ⟨k, hk⟩ := ih
      obtain ⟨e, he, rfl⟩ := h
      exact ⟨_, hk.tail ⟨e, he, rfl⟩⟩
  rintro ⟨i, k⟩ ⟨j, l⟩
  show Relation.ReflTransGen R (i, k) (j, l)
  by_cases hd : ∃ d : ZMod p, d ≠ 0 ∧ Relation.ReflTransGen R (i, 0) (i, d)
  · -- a nontrivial deck transformation is reached, so all are
    obtain ⟨d, hd0, hd⟩ := hd
    have hmul : ∀ m : ℕ, Relation.ReflTransGen R (i, 0) (i, m * d) := by
      intro m
      induction m with
      | zero => rw [Nat.cast_zero, zero_mul]
      | succ m ih =>
        have := hdeck (m * d) hd
        rw [show (0 : ZMod p) + m * d = m * d by ring,
          show d + m * d = ((m + 1 : ℕ) : ZMod p) * d by push_cast; ring] at this
        exact ih.trans this
    have hall : ∀ c : ZMod p, Relation.ReflTransGen R (i, 0) (i, c) := fun c => by
      have := hmul (c / d).val
      rwa [ZMod.natCast_zmod_val, div_mul_cancel₀ _ hd0] at this
    obtain ⟨m, hm⟩ := hreach i j
    have h1 := hall (l - m - k)
    have h2 := hdeck k h1
    have h3 := hdeck (l - m) hm
    simp only [zero_add] at h2 h3
    rw [show l - m - k + k = l - m by ring] at h2
    rw [show m + (l - m) = l by ring] at h3
    exact h2.trans h3
  · -- otherwise the sheet is a function of the piece and `x` is a coboundary
    push Not at hd
    exfalso
    choose c hc using hreach i
    have huniq : ∀ j k k', Relation.ReflTransGen R (i, 0) (j, k) →
        Relation.ReflTransGen R (i, 0) (j, k') → k = k' := by
      intro j k k' h1 h2
      have h3 := hdeck (k' - k) (hsymm h1)
      simp only [zero_add] at h3
      rw [show k + (k' - k) = k' by ring] at h3
      have h4 := h2.trans h3
      by_contra hne
      exact hd (k' - k) (sub_ne_zero.2 (Ne.symm hne)) h4
    refine hx' ⟨c, funext fun s => ?_⟩
    show c (S.next s.1 s.2.1) - c s.1 = x s
    have h1 : Relation.ReflTransGen R (i, 0) (S.next s.1 s.2.1, c s.1 + ofSide x s.1 s.2.1) :=
      (hc s.1).tail ⟨s.2.1, s.2.2, rfl⟩
    rw [huniq _ _ _ (hc _) h1, ofSide_mem x s.2.2]
    ring

omit [Finite ι] in
/-- **the corners around a vertex of the cover** are the corners around the vertex below -/
theorem mem_cornerClass_cover {T : ι × ℂ → ZMod p}
    (hT : ∀ (s : S.Side) (q : ℂ), (q = s.2.1.1 ∨ q = s.2.1.2) →
      T (S.next s.1 s.2.1, q + S.shift s.1 s.2.1) = T (s.1, q) + x s)
    (v w : (ι × ZMod p) × ℂ) :
    w ∈ (S.cyclicCover (ofSide x)).cornerClass v ↔
      (w.1.1, w.2) ∈ S.cornerClass (v.1.1, v.2) ∧
        w.1.2 - T (w.1.1, w.2) = v.1.2 - T (v.1.1, v.2) := by
  constructor
  · intro h
    change Relation.EqvGen _ v w at h
    induction h with
    | rel v w h =>
      obtain ⟨e, he, hq, rfl⟩ := h
      refine ⟨Relation.EqvGen.rel _ _ ⟨e, he, hq, rfl⟩, ?_⟩
      have h1 := hT ⟨v.1.1, e, he⟩ v.2 hq
      have h2 : ofSide x v.1.1 e = x ⟨v.1.1, e, he⟩ := ofSide_mem x he
      show v.1.2 + ofSide x v.1.1 e - T (S.next v.1.1 e, v.2 + S.shift v.1.1 e) = _
      rw [h1, h2]; ring
    | refl v => exact ⟨Relation.EqvGen.refl _, rfl⟩
    | symm _ _ _ ih => exact ⟨Relation.EqvGen.symm _ _ ih.1, ih.2.symm⟩
    | trans _ _ _ _ _ ih1 ih2 => exact ⟨Relation.EqvGen.trans _ _ _ ih1.1 ih2.1, ih2.2.trans ih1.2⟩
  · rintro ⟨h1, h2⟩
    have key : ∀ a b, Relation.EqvGen S.CornerStep a b → ∀ d,
        Relation.EqvGen (S.cyclicCover (ofSide x)).CornerStep ((a.1, d + T a), a.2)
          ((b.1, d + T b), b.2) := by
      intro a b h
      induction h with
      | rel a b h =>
        obtain ⟨e, he, hq, rfl⟩ := h
        intro d
        refine Relation.EqvGen.rel _ _ ⟨e, he, hq, ?_⟩
        have h1 := hT ⟨a.1, e, he⟩ a.2 hq
        have h2 : ofSide x a.1 e = x ⟨a.1, e, he⟩ := ofSide_mem x he
        refine Prod.ext (Prod.ext rfl ?_) rfl
        show d + T (S.next a.1 e, a.2 + S.shift a.1 e) = d + T a + ofSide x a.1 e
        rw [h1, h2]; ring
      | refl a => exact fun d => Relation.EqvGen.refl _
      | symm _ _ _ ih => exact fun d => Relation.EqvGen.symm _ _ (ih d)
      | trans _ _ _ _ _ ih1 ih2 => exact fun d => Relation.EqvGen.trans _ _ _ (ih1 d) (ih2 d)
    have h3 := key _ _ h1 (v.1.2 - T (v.1.1, v.2))
    have h4 : v.1.2 - T (v.1.1, v.2) + T (v.1.1, v.2) = v.1.2 := by ring
    have h5 : v.1.2 - T (v.1.1, v.2) + T (w.1.1, w.2) = w.1.2 := by rw [← h2]; ring
    simp only [h4, h5] at h3
    exact h3

/-- **over each vertex there are `p` vertices** (tex 6118–6121) -/
theorem ncard_vertex_cover (hU : S.SimpleCorners) (hx : x ∈ closedCo p hS hP hL) :
    ((S.cyclicCover (ofSide x)).cornerClass '' (S.cyclicCover (ofSide x)).cornerSet).ncard =
      p * (S.cornerClass '' S.cornerSet).ncard := by
  obtain ⟨T, hT⟩ := exists_corner_potential hS hP hL hU hx
  let Ψ : Set (ι × ℂ) × ZMod p → Set ((ι × ZMod p) × ℂ) := fun C =>
    {w | (w.1.1, w.2) ∈ C.1 ∧ w.1.2 - T (w.1.1, w.2) = C.2}
  have h1 : (S.cyclicCover (ofSide x)).cornerClass '' (S.cyclicCover (ofSide x)).cornerSet =
      Ψ '' ((S.cornerClass '' S.cornerSet) ×ˢ univ) := by
    ext C
    constructor
    · rintro ⟨v, hv, rfl⟩
      refine ⟨(S.cornerClass (v.1.1, v.2), v.1.2 - T (v.1.1, v.2)),
        ⟨⟨(v.1.1, v.2), hv, rfl⟩, mem_univ _⟩, ?_⟩
      ext w
      exact (mem_cornerClass_cover hT v w).symm
    · rintro ⟨⟨_, d⟩, ⟨⟨v, hv, rfl⟩, -⟩, rfl⟩
      refine ⟨((v.1, d + T v), v.2), hv, ?_⟩
      ext w
      rw [mem_cornerClass_cover hT]
      show _ ∧ _ = d + T v - T v ↔ _
      rw [add_sub_cancel_right]; exact Iff.rfl
  have h2 : InjOn Ψ ((S.cornerClass '' S.cornerSet) ×ˢ univ) := by
    rintro ⟨_, d⟩ ⟨⟨v, hv, rfl⟩, -⟩ ⟨_, d'⟩ ⟨⟨v', hv', rfl⟩, -⟩ h
    have h3 : ∀ C : Set (ι × ℂ), ∀ d, ∀ a, a ∈ C ↔ ((a.1, d + T a), a.2) ∈ Ψ (C, d) := by
      intro C d a
      show _ ↔ _ ∧ d + T a - T a = d
      rw [add_sub_cancel_right]; exact ⟨fun h => ⟨h, rfl⟩, fun h => h.1⟩
    have h4 : ((v.1, d + T v), v.2) ∈ Ψ (S.cornerClass v, d) :=
      (h3 _ d v).1 (Relation.EqvGen.refl _)
    rw [h] at h4
    have h5 : d = d' := by
      have := h4.2
      change d + T v - T v = d' at this
      rwa [add_sub_cancel_right] at this
    subst h5
    refine Prod.ext ?_ rfl
    ext a
    show a ∈ S.cornerClass v ↔ a ∈ S.cornerClass v'
    rw [h3 _ d a, h, ← h3 _ d a]
  rw [h1, h2.ncard_image, ncard_prod, ncard_univ, Nat.card_zmod, mul_comm]

/-- **the genus of the cover** is `p(h - 1) + 1` -/
theorem hasGenus_cover (hU : S.SimpleCorners) (hx : x ∈ closedCo p hS hP hL) {h : ℕ}
    (hE : S.HasGenus (h + 1)) : (S.cyclicCover (ofSide x)).HasGenus (p * h + 1) := by
  unfold HasGenus at hE ⊢
  rw [ncard_vertex_cover hS hP hL hU hx, Nat.card_prod, Nat.card_zmod]
  have h1 : Nat.card (S.cyclicCover (ofSide x)).Side = Nat.card S.Side * p := by
    refine Eq.trans (Nat.card_congr (β := S.Side × ZMod p) ?_)
      (by rw [Nat.card_prod, Nat.card_zmod])
    exact
      { toFun := fun s => (⟨s.1.1, s.2⟩, s.1.2)
        invFun := fun s => ⟨(s.1.1, s.2), s.1.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  rw [h1]
  have h2 : (Nat.card S.Side + 4) * p =
    (2 * (S.cornerClass '' S.cornerSet).ncard + 2 * Nat.card ι + 4 * (h + 1)) * p := by rw [hE]
  linarith

end Cover

/-! ### Surfaces whose zeros are all double -/

variable (S) in
/-- (D) a connected polygonal surface of genus `g` with `g - 1` vertices, each of total angle `6π`,
and no other marked points: `IsDoubleZeroSurface` without the normalization of the area, with simple
polygons as pieces and Euler's formula for the genus -/
structure IsDZ (g : ℕ) : Prop where
  surf : S.IsTranslationSurface
  polygonal : S.IsPolygonal
  simple : S.SimpleCorners
  linked : S.IsLinked
  convex : ∀ i, Convex ℝ (S.piece i)
  marked : ∀ i, S.marked i = ∅
  genus : S.HasGenus g
  zeros : (S.cornerClass '' S.cornerSet).ncard = g - 1
  angle : ∀ v ∈ S.cornerSet, ∃ ε₀ > 0, ∀ ε, 0 < ε → ε < ε₀ →
    ∑ᶠ w ∈ S.cornerClass v, (volume (S.piece w.1 ∩ Metric.ball w.2 ε)).toReal =
      3 * Real.pi * ε ^ 2

/-- (D) the area -/
noncomputable def area (S : PolySystem ι) : ℝ := ∑ᶠ i, (volume (S.piece i)).toReal

omit [Finite ι] in
lemma IsPolygonal.piece_nonempty (hS : S.IsTranslationSurface) (hP : S.IsPolygonal) (i : ι) :
    (S.piece i).Nonempty := by
  by_contra h
  rw [not_nonempty_iff_eq_empty] at h
  obtain ⟨e, he⟩ := (hP i).1
  have h1 : e.1 ∈ frontier (S.piece i) := by
    rw [hS.wellFormed.frontier_eq]
    exact mem_iUnion₂.2 ⟨e, he, left_mem_segment ℝ _ _⟩
  rw [h, frontier_empty] at h1
  exact h1

omit [Finite ι] in
/-- with area one it is a surface of Theorem 1.9 (ii) -/
theorem IsDZ.isDoubleZeroSurface {g : ℕ} (h : S.IsDZ g) (ha : S.area = 1) :
    S.IsDoubleZeroSurface g :=
  ⟨h.surf, fun i => ⟨h.convex i, h.polygonal.piece_nonempty h.surf i⟩, h.linked, h.marked, ha,
    h.zeros, h.angle⟩

/-- **the covers of a surface with double zeros have double zeros**: genus `p(h - 1) + 1`,
`p(h - 1)` zeros (tex 6237–6240) -/
theorem IsDZ.cover {h : ℕ} (hS : S.IsDZ (h + 1)) {x : S.Side → ZMod p}
    (hx : x ∈ closedCo p hS.surf hS.polygonal hS.linked)
    (hx' : x ∉ exactCo p hS.surf hS.polygonal hS.linked) :
    (S.cyclicCover (ofSide x)).IsDZ (p * h + 1) where
  surf := isTranslationSurface_cyclicCover S (ofSide x) hS.surf (isCochain_ofSide _ _ _ hx)
  polygonal := isPolygonal_cover hS.polygonal _
  simple i := hS.simple i.1
  linked := isLinked_cover _ _ _ hx hx'
  convex i := hS.convex i.1
  marked i := hS.marked i.1
  genus := hasGenus_cover _ _ _ hS.simple hx hS.genus
  zeros := by
    rw [ncard_vertex_cover _ _ _ hS.simple hx, hS.zeros, Nat.add_sub_cancel, Nat.add_sub_cancel]
  angle v hv := by
    obtain ⟨T, hT⟩ := exists_corner_potential _ _ _ hS.simple hx
    obtain ⟨ε₀, hε₀, h1⟩ := hS.angle (v.1.1, v.2) hv
    refine ⟨ε₀, hε₀, fun ε h2 h3 => ?_⟩
    rw [← h1 ε h2 h3]
    refine finsum_mem_eq_of_bijOn (fun w : (ι × ZMod p) × ℂ => (w.1.1, w.2)) ⟨?_, ?_, ?_⟩
      fun w _ => rfl
    · exact fun w hw => ((mem_cornerClass_cover hT v w).1 hw).1
    · intro w hw w' hw' h4
      have h5 := ((mem_cornerClass_cover hT v w).1 hw).2
      have h6 := ((mem_cornerClass_cover hT v w').1 hw').2
      obtain ⟨e1, e2⟩ : w.1.1 = w'.1.1 ∧ w.2 = w'.2 := Prod.mk.inj h4
      rw [e1, e2, ← h6] at h5
      exact Prod.ext (Prod.ext e1 (sub_left_injective h5)) e2
    · intro a ha
      refine ⟨((a.1, v.1.2 - T (v.1.1, v.2) + T a), a.2), ?_, rfl⟩
      refine (mem_cornerClass_cover hT v _).2 ⟨ha, ?_⟩
      show v.1.2 - T (v.1.1, v.2) + T a - T a = _
      ring

/-- the area of a cover -/
lemma area_cover (χ : ι → ℂ × ℂ → ZMod p) : (S.cyclicCover χ).area = p * S.area := by
  let := Fintype.ofFinite ι
  unfold area
  rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, Fintype.sum_prod_type]
  show ∑ i, ∑ _k : ZMod p, (volume (S.piece i)).toReal = _
  simp only [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, Finset.mul_sum]

/-- **one step of the construction of Theorem 1.9 (ii)** (tex 6233–6236): if `Φ_Z` does not converge
at rate `r`, some connected cyclic cover of degree `p` does not either -/
theorem IsDZ.exists_cover {h : ℕ} (hh : 1 ≤ h) (hS : S.IsDZ (h + 1)) {ρ : ℝ → ℝ}
    (hρ : ∀ t, 1 ≤ t → 0 < ρ t ∧ ρ t ≤ 1) (hn : ¬ ConvergesAtRate S.rate (majorant ρ)) (p : ℕ)
    [Fact p.Prime] : ∃ S' : PolySystem (ι × ZMod p), S'.IsDZ (p * h + 1) ∧ S'.area = p * S.area ∧
      ¬ ConvergesAtRate S'.rate (majorant ρ) := by
  have : Nonempty ι := by
    by_contra he
    rw [not_nonempty_iff] at he
    have h1 := hS.zeros
    have h2 : S.cornerClass '' S.cornerSet = ∅ := by
      rw [image_eq_empty]; exact eq_empty_of_forall_notMem fun v _ => he.elim v.1
    rw [h2, ncard_empty] at h1
    omega
  by_contra hcon
  push Not at hcon
  exact hn (lemma_15_14_rate (p := p) hS.surf hS.polygonal hS.linked hS.convex (by omega) hS.genus
    hρ fun j => hcon _ (hS.cover j.2.1 j.2.2) (area_cover _))

end PolySystem

/-- **The covers of Theorem 1.9 (ii)** (tex 6232–6240): from a surface of genus two with one double
zero for which `Φ` does not converge at rate `r`, surfaces of every genus `n + 1` with `n` double
zeros and the same property, by the prime factors of `n` -/
theorem exists_isDZ_of_genus_two {ρ : ℝ → ℝ} (hρ : ∀ t, 1 ≤ t → 0 < ρ t ∧ ρ t ≤ 1) {A : ℝ}
    (h₂ : ∃ (ι : Type) (_ : Finite ι) (S : PolySystem ι), S.IsDZ 2 ∧ S.area = A ∧
      ¬ ConvergesAtRate S.rate (majorant ρ)) (n : ℕ) (hn : 1 ≤ n) :
    ∃ (ι : Type) (_ : Finite ι) (S : PolySystem ι), S.IsDZ (n + 1) ∧ S.area = n * A ∧
      ¬ ConvergesAtRate S.rate (majorant ρ) := by
  induction n using induction_on_primes with
  | zero => omega
  | one => simpa using h₂
  | prime_mul p a hp ih =>
    have ha : 1 ≤ a := Nat.pos_of_ne_zero (by rintro rfl; simp at hn)
    obtain ⟨ι, _, S, h1, h2, h3⟩ := ih ha
    have : Fact p.Prime := ⟨hp⟩
    obtain ⟨S', h4, h5, h6⟩ := h1.exists_cover ha hρ h3 p
    exact ⟨ι × ZMod p, inferInstance, S', h4, by rw [h5, h2]; push_cast; ring, h6⟩

end RationalBilliards
