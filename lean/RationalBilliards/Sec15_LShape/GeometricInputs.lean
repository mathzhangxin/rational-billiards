/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec14_Billiards.Domains
import RationalBilliards.Sec15_LShape.Statements
import RationalBilliards.Sec15_LShape.Limit
import RationalBilliards.Sec14_Billiards.LocalFiniteness
import RationalBilliards.Sec14_Billiards.Rationality
import RationalBilliards.Sec14_Billiards.UnfoldingCylinders

/-!
# Lemma 15.2 and Proposition 15.9 from the geometry of the L-shaped surfaces

`LDiagInputs`: the cylinders of the surface of an L-shaped table, the half-turn, the bands of a
cylinder, folding the middle circle to a diagonal and lifting back. From it Lemma 15.2 off the axes
(`LDiagInputs.card_lBg_eq`, `LDiagInputs.card_genCyl`). `STInputs`: the data on square-tiled
surfaces behind Lemma 15.6, with Proposition 15.9 (`STInputs.prop159`). Both are constructed
elsewhere, so that the statements in `Main.lean` have no such premise.
-/

open Filter Topology Real Set MeasureTheory

namespace RationalBilliards

/-- If two functions have the same fibres on `s`, their images of `s` have the same number of
elements. -/
lemma ncard_image_eq_of_fiber_iff {α β γ : Type*} {s : Set α} (f : α → β) (g : α → γ)
    (h : ∀ x ∈ s, ∀ y ∈ s, f x = f y ↔ g x = g y) : (f '' s).ncard = (g '' s).ncard := by
  classical
  refine Set.ncard_congr (fun b hb => g (Classical.choose hb)) ?_ ?_ ?_
  · intro b hb
    exact ⟨_, (Classical.choose_spec hb).1, rfl⟩
  · intro b b' hb hb' heq
    have h1 := Classical.choose_spec hb
    have h2 := Classical.choose_spec hb'
    rw [← h1.2, ← h2.2]
    exact (h _ h1.1 _ h2.1).2 heq
  · rintro c ⟨x, hx, rfl⟩
    have hb : f x ∈ f '' s := ⟨x, hx, rfl⟩
    refine ⟨f x, hb, ?_⟩
    have h1 := Classical.choose_spec hb
    exact (h _ h1.1 _ hx).1 h1.2

/-- A map from a finite set onto `t` all of whose fibres have two elements: `|s| = 2 |t|`. -/
lemma ncard_eq_two_mul_of_fibers {α β : Type*} {s : Set α} {t : Set β} (hs : s.Finite)
    (f : α → β) (hmaps : ∀ x ∈ s, f x ∈ t) (hfib : ∀ y ∈ t, {x | x ∈ s ∧ f x = y}.ncard = 2) :
    s.ncard = 2 * t.ncard := by
  classical
  have hts : t ⊆ f '' s := by
    intro y hy
    have h2 := hfib y hy
    obtain ⟨x, hx⟩ := Set.nonempty_of_ncard_ne_zero (by rw [h2]; norm_num)
    exact ⟨x, hx.1, hx.2⟩
  have ht : t.Finite := (hs.image f).subset hts
  rw [Set.ncard_eq_toFinset_card s hs, Set.ncard_eq_toFinset_card t ht,
    Finset.card_eq_sum_card_fiberwise (f := f) (t := ht.toFinset)
      (fun x hx => by simpa using hmaps x (by simpa using hx))]
  rw [Finset.sum_congr rfl (g := fun _ => 2), Finset.sum_const, smul_eq_mul, mul_comm]
  intro y hy
  have hy' : y ∈ t := by simpa using hy
  rw [← hfib y hy', ← Set.ncard_coe_finset]
  congr 1
  ext x
  simp

/-- `∑_{p ∈ s} |W p| = |{(p, w) : p ∈ s, w ∈ W p}|` for finite sets `W p`. -/
lemma sum_ncard_eq_ncard {α β : Type*} [DecidableEq α] (s : Finset α) (W : α → Set β)
    (hW : ∀ p ∈ s, (W p).Finite) :
    ∑ p ∈ s, (W p).ncard = {x : α × β | x.1 ∈ s ∧ x.2 ∈ W x.1}.ncard := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, ih (fun p hp => hW p (Finset.mem_insert_of_mem hp))]
    have hset : {x : α × β | x.1 ∈ insert a s ∧ x.2 ∈ W x.1} =
        ({a} ×ˢ W a) ∪ {x : α × β | x.1 ∈ s ∧ x.2 ∈ W x.1} := by
      ext ⟨p, w⟩
      simp only [Finset.mem_insert, mem_ofPred_eq, mem_union, mem_prod, mem_singleton_iff]
      constructor
      · rintro ⟨rfl | hp, hw⟩
        · exact Or.inl ⟨rfl, hw⟩
        · exact Or.inr ⟨hp, hw⟩
      · rintro (⟨rfl, hw⟩ | ⟨hp, hw⟩)
        · exact ⟨Or.inl rfl, hw⟩
        · exact ⟨Or.inr hp, hw⟩
    have hfin : {x : α × β | x.1 ∈ s ∧ x.2 ∈ W x.1}.Finite := by
      refine (Set.Finite.biUnion s.finite_toSet fun p hp =>
        (Set.finite_singleton p).prod (hW p (Finset.mem_insert_of_mem hp))).subset ?_
      rintro ⟨p, w⟩ ⟨hp, hw⟩
      exact Set.mem_biUnion hp ⟨rfl, hw⟩
    have hdisj : Disjoint ({a} ×ˢ W a) {x : α × β | x.1 ∈ s ∧ x.2 ∈ W x.1} := by
      rw [Set.disjoint_left]
      rintro ⟨p, w⟩ ⟨hp, -⟩ ⟨hp', -⟩
      simp only [mem_singleton_iff] at hp
      exact ha (hp ▸ hp')
    rw [hset, Set.ncard_union_eq hdisj ((Set.finite_singleton a).prod
      (hW a (Finset.mem_insert_self a s))) hfin, Set.ncard_prod, Set.ncard_singleton, one_mul]

/-! ### Lemma 15.2 -/

/-- The parameters `0 < a, b < 1` of the L-shaped tables. -/
def lParams : Set (ℝ × ℝ) := Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1

/-- The L-shaped table `Q(z.1, z.2)`. -/
noncomputable abbrev lQ (z : ℝ × ℝ) : Table := Table.LShape z.1 z.2

/-- Its five convex corners. -/
noncomputable abbrev lCorner (z : ℝ × ℝ) : Fin 5 → ℂ := Table.LShapeCorner z.1 z.2

section
variable {z : ℝ × ℝ} (hz : z ∈ lParams)
include hz

lemma lQ_hQ : (lQ z).IsPolygonalDomain :=
  Table.LShape_isPolygonalDomain z.1 z.2 hz.1.1 hz.1.2 hz.2.1 hz.2.2

lemma lQ_rat : (lQ z).IsRational :=
  Table.LShape_isRational z.1 z.2 hz.1.1 hz.1.2 hz.2.1 hz.2.2

lemma lQ_left : (lQ z).LeftOriented :=
  Table.LShape_leftOriented z.1 z.2 hz.1.1 hz.1.2 hz.2.1 hz.2.2

lemma lScale_pos' : 0 < Table.lScale z.1 z.2 := by
  have hA : 0 < z.2 + z.1 * (1 - z.2) := by nlinarith [hz.1.1, hz.1.2, hz.2.1, hz.2.2]
  unfold Table.lScale
  exact div_pos one_pos (Real.sqrt_pos.2 hA)

lemma cnj_mem_lQ : cnj ∈ (lQ z).reflGroup := by
  have he : ((⟨0, 0⟩ : ℂ), (⟨Table.lScale z.1 z.2, 0⟩ : ℂ)) ∈ (lQ z).sides := by
    simp [lQ, Table.LShape]
  have h := Table.linRefl_mem (lQ z) he
  have hd : (⟨Table.lScale z.1 z.2, 0⟩ : ℂ) - ⟨0, 0⟩ = ((Table.lScale z.1 z.2 : ℝ) : ℂ) := by
    apply Complex.ext <;> simp
  have heq : linRefl ((Table.lScale z.1 z.2 : ℝ) : ℂ) = cnj := by
    ext1 w; exact linRefl_ofReal _ (lScale_pos' hz).ne' w
  simp only at h
  rwa [hd, heq] at h

lemma ncnj_mem_lQ : ncnj ∈ (lQ z).reflGroup := by
  have he : ((⟨Table.lScale z.1 z.2, 0⟩ : ℂ),
      (⟨Table.lScale z.1 z.2, Table.lScale z.1 z.2 * z.2⟩ : ℂ)) ∈ (lQ z).sides := by
    simp [lQ, Table.LShape]
  have h := Table.linRefl_mem (lQ z) he
  have hd : (⟨Table.lScale z.1 z.2, Table.lScale z.1 z.2 * z.2⟩ : ℂ) -
      ⟨Table.lScale z.1 z.2, 0⟩ = ((Table.lScale z.1 z.2 * z.2 : ℝ) : ℂ) * Complex.I := by
    apply Complex.ext <;> simp
  have heq : linRefl (((Table.lScale z.1 z.2 * z.2 : ℝ) : ℂ) * Complex.I) = ncnj := by
    ext1 w
    rw [linRefl_ofReal_mul_I _ (mul_pos (lScale_pos' hz) hz.2.1).ne' w]
    simp
  simp only at h
  rwa [hd, heq] at h

/-- The half-turn `z ↦ -z` belongs to `G_Q`. -/
lemma nid_mem_lQ : nid ∈ (lQ z).reflGroup := by
  have h := (lQ z).reflGroup.mul_mem (cnj_mem_lQ hz) (ncnj_mem_lQ hz)
  have heq : cnj * ncnj = nid := by ext1 w; simp
  rwa [heq] at h

end

/-- The nonaxial (generic) generalized diagonals of `Q(z)` joining two distinct convex corners
`i < j`, of length in `J`, each given by its pair of corners and its initial direction at the
first corner. -/
def genDiag (z : ℝ × ℝ) (J : Set ℝ) : Set ((Fin 5 × Fin 5) × ℂ) :=
  {x | x.1 ∈ lPairs ∧ (lQ z).IsGeneric x.2 ∧
    ∃ ℓ ∈ J, (lQ z).IsDiagonal (lCorner z x.1.1) (lCorner z x.1.2) x.2 ℓ}

/-- The half-turn as an element of `G_Q`. -/
noncomputable def hT {z : ℝ × ℝ} (hz : z ∈ lParams) : (lQ z).reflGroup := ⟨nid, nid_mem_lQ hz⟩

lemma hT_apply {z : ℝ × ℝ} {hz : z ∈ lParams} (w : ℂ) :
    ((hT hz : (lQ z).reflGroup) : ℂ ≃ₗᵢ[ℝ] ℂ) w = -w := by
  simp [hT]

lemma hT_ne_one {z : ℝ × ℝ} {hz : z ∈ lParams} : hT hz ≠ 1 := by
  intro h
  have := congrArg (fun g : (lQ z).reflGroup => (g : ℂ ≃ₗᵢ[ℝ] ℂ) 1) h
  simp [hT] at this
  norm_num at this

/-- `G_Q` acts freely on the nonaxial bands (proved in the project, Section 14.3). -/
lemma lQ_free {z : ℝ × ℝ} (hz : z ∈ lParams) (F : (lQ z).unfolding.Family)
    (hF : Table.XGeneric F) (c : (lQ z).reflGroup)
    (hc : Table.actFamily (lQ_hQ hz) (lQ_rat hz) c F = F) : c = 1 :=
  Table.free_of_neg (lQ_hQ hz) (lQ_rat hz) (fun A hA c hc =>
    Table.not_eqvGen_neg (lQ_hQ hz) (lQ_rat hz) (lQ_left hz) A hA c hc) F hF c hc

/-- **The geometric inputs of Lemma 15.2** for the table `Q = Q(z)`.

Notation: `X_Q = (lQ z).unfolding` is the unfolding in four copies with all vertex images marked
(lengths of `Q` kept); its `Family`s are the *bands* (maximal cylinders of parallel closed
trajectories avoiding the six vertex images). `X` is the paper's surface: `X_Q` with the five
regular vertex marks forgotten and lengths divided by two (line 5656: "Unfold the area-one billiard
in four copies, forget the five regular vertex marks and divide lengths by two. The resulting
area-one surface `X` lies in `H(2)`, and its only marked point is its zero."). `Cyl` stands for
the cylinders of `X`. Only nonaxial (`Table.XGeneric`) bands are concerned.

What is **not** an input, because it is proved in the project: "the four sign changes act freely
on the bands off the axes" (`Table.free_of_neg`, `Table.not_eqvGen_neg`), the identification of
periodic billiard families with `G_Q`-orbits of bands (Proposition 14.3: `Table.projFamily_*`,
`Table.exists_act_of_projFamily_eq`), local finiteness, and `G_Q ⊆ {1, z̄, -z̄, -1}`. -/
structure LDiagInputs (z : ℝ × ℝ) (hz : z ∈ lParams) where
  /-- (D) The cylinders of `X`. -/
  Cyl : Type
  /-- (G) The cylinder of `X` containing a nonaxial band of `X_Q` (line 5682: "Restoring the
  marks splits the cylinder into two bands"). -/
  cylOf : (lQ z).unfolding.Family → Cyl
  /-- (D) The circumference of a cylinder of `X`. -/
  circ : Cyl → ℝ
  /-- (G) The four sign changes `G_Q` act on `X` by automorphisms, hence on its cylinders. -/
  cylAct : (lQ z).reflGroup → Cyl → Cyl
  /-- (G) The diagonal of a cylinder: the corners `(i, j)`, `i < j`, and the initial direction at
  `i` (lines 5679–5681: "Its two fixed points cut the middle circle into halves that fold to the
  same diagonal"). -/
  diag : Cyl → (Fin 5 × Fin 5) × ℂ
  /-- (D/G) A closed trajectory in a band of `X_Q` is a core curve of the cylinder of `X_Q` that
  contains the band; this cylinder has twice the circumference of the cylinder of `X` (lengths
  divided by two, line 5656). -/
  primLength_eq : ∀ A : (lQ z).unfolding.periodicStates,
    Table.XGeneric ((lQ z).unfolding.fam A) →
      (lQ z).unfolding.primLength A = 2 * circ (cylOf ((lQ z).unfolding.fam A))
  /-- (G) The action of `G_Q` on bands covers its action on cylinders. -/
  cylOf_act : ∀ F, Table.XGeneric F → ∀ c,
    cylOf (Table.actFamily (lQ_hQ hz) (lQ_rat hz) c F) = cylAct c (cylOf F)
  /-- (G) Line 5682: "Restoring the marks splits the cylinder into two bands". -/
  two_bands : ∀ F, Table.XGeneric F → {F' | Table.XGeneric F' ∧ cylOf F' = cylOf F}.ncard = 2
  /-- (G) Lines 5673–5679: "The half-turn of the unfolding fixes the zero and the five regular
  vertices. Its quotient is a sphere, by the Riemann--Hurwitz formula, so it acts by `-1` on
  homology. It preserves each cylinder." (with the Gauss–Bonnet argument that follows). -/
  halfTurn : ∀ F, Table.XGeneric F → ∀ c : (lQ z).reflGroup,
    (∀ w, (c : ℂ ≃ₗᵢ[ℝ] ℂ) w = -w) → cylAct c (cylOf F) = cylOf F
  /-- (G) The diagonal joins two distinct convex corners (the two fixed points of the half-turn
  on the middle circle are two of the five regular Weierstrass points). -/
  diag_mem : ∀ F, Table.XGeneric F → (diag (cylOf F)).1 ∈ lPairs
  /-- (G) The diagonal is parallel to the middle circle up to a sign change, so it is nonaxial. -/
  diag_generic : ∀ F, Table.XGeneric F → (lQ z).IsGeneric (diag (cylOf F)).2
  /-- (G) Lines 5679–5681: "On each cylinder the half-turn sends `(s,t)` to `(c-s,H-t)` … Its
  two fixed points cut the middle circle into halves that fold to the same diagonal." The half
  of the middle circle has length `circ` (in the lengths of `Q`). -/
  diag_isDiagonal : ∀ F, Table.XGeneric F →
    (lQ z).IsDiagonal (lCorner z (diag (cylOf F)).1.1) (lCorner z (diag (cylOf F)).1.2)
      (diag (cylOf F)).2 (circ (cylOf F))
  /-- (G) The folding `X → Q` is invariant under the sign changes. -/
  diag_act : ∀ F, Table.XGeneric F → ∀ c, diag (cylAct c (cylOf F)) = diag (cylOf F)
  /-- (G) Lines 5684–5687: "Conversely, lift a diagonal and continue through the second endpoint
  by half-turn and reversal. This closes a regular geodesic. Its two endpoints on the middle
  circle are consecutive fixed points, since the diagonal has no interior vertex." -/
  diag_surj : ∀ p ∈ lPairs, ∀ (w : ℂ) (ℓ : ℝ), (lQ z).IsGeneric w →
    (lQ z).IsDiagonal (lCorner z p.1) (lCorner z p.2) w ℓ →
      ∃ F, Table.XGeneric F ∧ diag (cylOf F) = (p, w) ∧ circ (cylOf F) = ℓ
  /-- (G) Lines 5687–5688: "The choice of lift changes the cylinder only by a sign change". -/
  diag_lift : ∀ F F', Table.XGeneric F → Table.XGeneric F' → diag (cylOf F) = diag (cylOf F') →
    ∃ c, cylOf F' = cylAct c (cylOf F)

namespace LDiagInputs

variable {z : ℝ × ℝ} {hz : z ∈ lParams} (I : LDiagInputs z hz)

/-- The nonaxial cylinders of `X` with circumference in `J`. -/
def genCyl (J : Set ℝ) : Set I.Cyl :=
  {C | ∃ F, Table.XGeneric F ∧ I.cylOf F = C ∧ I.circ C ∈ J}

lemma mem_familiesUpTo_iff (F : (lQ z).unfolding.Family) (hF : Table.XGeneric F) (R : ℝ) :
    F ∈ (lQ z).unfolding.familiesUpTo R ↔ 2 * I.circ (I.cylOf F) ≤ R := by
  rw [PolySystem.mem_familiesUpTo]
  constructor
  · intro h
    obtain ⟨A, rfl⟩ := (lQ z).unfolding.exists_fam F
    have := h A rfl
    rwa [I.primLength_eq A hF] at this
  · intro h A hA
    subst hA
    rw [I.primLength_eq A hF]
    exact h

lemma circ_act (F : (lQ z).unfolding.Family) (hF : Table.XGeneric F) (c : (lQ z).reflGroup) :
    I.circ (I.cylOf (Table.actFamily (lQ_hQ hz) (lQ_rat hz) c F)) = I.circ (I.cylOf F) := by
  have hg : Table.XGeneric (Table.actFamily (lQ_hQ hz) (lQ_rat hz) c F) :=
    (Table.xGeneric_actFamily (lQ_hQ hz) (lQ_rat hz) c F).2 hF
  have key : ∀ R, 2 * I.circ (I.cylOf (Table.actFamily (lQ_hQ hz) (lQ_rat hz) c F)) ≤ R ↔
      2 * I.circ (I.cylOf F) ≤ R := by
    intro R
    rw [← I.mem_familiesUpTo_iff _ hg, ← I.mem_familiesUpTo_iff _ hF,
      Table.mem_familiesUpTo_iff_proj (lQ_hQ hz) (lQ_rat hz) hg,
      Table.mem_familiesUpTo_iff_proj (lQ_hQ hz) (lQ_rat hz) hF,
      Table.projFamily_actFamily]
  have h1 := (key _).1 le_rfl
  have h2 := (key _).2 le_rfl
  linarith

/-- The two bands of a nonaxial cylinder are exchanged by the half-turn. -/
lemma bands_eq (F : (lQ z).unfolding.Family) (hF : Table.XGeneric F) :
    {F' | Table.XGeneric F' ∧ I.cylOf F' = I.cylOf F} =
      {F, Table.actFamily (lQ_hQ hz) (lQ_rat hz) (hT hz) F} := by
  set S := {F' | Table.XGeneric F' ∧ I.cylOf F' = I.cylOf F} with hS
  have h2 : Table.actFamily (lQ_hQ hz) (lQ_rat hz) (hT hz) F ∈ S :=
    ⟨(Table.xGeneric_actFamily _ _ _ F).2 hF, by
      rw [I.cylOf_act F hF, I.halfTurn F hF _ hT_apply]⟩
  have hne : F ≠ Table.actFamily (lQ_hQ hz) (lQ_rat hz) (hT hz) F := fun heq =>
    hT_ne_one (lQ_free hz F hF _ heq.symm)
  have hcard := I.two_bands F hF
  have hfin : S.Finite := Set.finite_of_ncard_ne_zero (by rw [hcard]; norm_num)
  symm
  refine Set.eq_of_subset_of_ncard_le ?_ (by rw [hcard, Set.ncard_pair hne]) hfin
  intro F' hF'
  rcases hF' with rfl | rfl
  · exact ⟨hF, rfl⟩
  · exact h2

lemma proj_eq_iff (F F' : (lQ z).unfolding.Family) (hF : Table.XGeneric F)
    (hF' : Table.XGeneric F') :
    Table.projFamily (lQ_hQ hz) F = Table.projFamily (lQ_hQ hz) F' ↔
      I.diag (I.cylOf F) = I.diag (I.cylOf F') := by
  constructor
  · intro h
    obtain ⟨c, hc⟩ := Table.exists_act_of_projFamily_eq (lQ_hQ hz) (lQ_rat hz) h
    rw [← hc, I.cylOf_act F' hF' c, I.diag_act F' hF' c]
  · intro h
    obtain ⟨c, hc⟩ := I.diag_lift F F' hF hF' h
    have hg : Table.XGeneric (Table.actFamily (lQ_hQ hz) (lQ_rat hz) c F) :=
      (Table.xGeneric_actFamily _ _ c F).2 hF
    rw [← I.cylOf_act F hF c] at hc
    have hmem : F' ∈ {F'' | Table.XGeneric F'' ∧
        I.cylOf F'' = I.cylOf (Table.actFamily (lQ_hQ hz) (lQ_rat hz) c F)} := ⟨hF', hc⟩
    rw [I.bands_eq _ hg] at hmem
    rcases hmem with rfl | rfl
    · rw [Table.projFamily_actFamily]
    · rw [Table.projFamily_actFamily, Table.projFamily_actFamily]

end LDiagInputs

/-- The nonaxial bands of `X_Q` of length at most `R`. -/
def lXg (z : ℝ × ℝ) (R : ℝ) : Set (lQ z).unfolding.Family :=
  {F | F ∈ (lQ z).unfolding.familiesUpTo R ∧ Table.XGeneric F}

/-- The nonaxial periodic billiard families of `Q(z)` of length at most `R`. -/
def lBg {z : ℝ × ℝ} (hz : z ∈ lParams) (R : ℝ) : Set (lQ z).billiard.Family :=
  {F | F ∈ (lQ z).billiard.familiesUpTo R ∧ Table.BGeneric (lQ_hQ hz) F}

section
variable {z : ℝ × ℝ} (hz : z ∈ lParams)
include hz

lemma lQ_finite_unfolding (R : ℝ) : ((lQ z).unfolding.familiesUpTo R).Finite := by
  have : Finite (lQ z).reflGroup := (lQ_rat hz).to_subtype
  exact PolySystem.finite_familiesUpTo'
    ((lQ z).unfolding_isTranslationSurface' (lQ_hQ hz) (lQ_left hz)) R

lemma lQ_finite_nonGeneric : {F : (lQ z).unfolding.Family | ¬ Table.XGeneric F}.Finite :=
  Table.finite_nonGeneric_families (lQ_rat hz) fun v =>
    Table.finite_families_of_direction (lQ_hQ hz) (lQ_rat hz) (lQ_left hz) v

lemma lQ_finite_billiard (R : ℝ) : ((lQ z).billiard.familiesUpTo R).Finite :=
  (Table.unfolding_count (lQ_hQ hz) (lQ_rat hz) (lQ_finite_unfolding hz)
    (fun F hF c hc => lQ_free hz F hF c hc) (lQ_finite_nonGeneric hz)).1 R

lemma lXg_finite (R : ℝ) : (lXg z R).Finite :=
  (lQ_finite_unfolding hz R).subset fun _ h => h.1

lemma image_proj_lXg (R : ℝ) : Table.projFamily (lQ_hQ hz) '' lXg z R = lBg hz R := by
  ext F
  constructor
  · rintro ⟨F', ⟨h1, h2⟩, rfl⟩
    exact ⟨(Table.mem_familiesUpTo_iff_proj (lQ_hQ hz) (lQ_rat hz) h2 R).1 h1,
      (Table.bGeneric_projFamily (lQ_hQ hz) F').2 h2⟩
  · rintro ⟨h1, h2⟩
    obtain ⟨F', rfl⟩ := Table.projFamily_surjective (lQ_hQ hz) (lQ_rat hz) F
    have hg := (Table.bGeneric_projFamily (lQ_hQ hz) F').1 h2
    exact ⟨F', ⟨(Table.mem_familiesUpTo_iff_proj (lQ_hQ hz) (lQ_rat hz) hg R).2 h1, hg⟩, rfl⟩

end

namespace LDiagInputs

variable {z : ℝ × ℝ} {hz : z ∈ lParams} (I : LDiagInputs z hz)
include I

lemma image_diag_lXg (R : ℝ) :
    (fun F => I.diag (I.cylOf F)) '' lXg z R = genDiag z (Iic (R / 2)) := by
  ext x
  constructor
  · rintro ⟨F, ⟨h1, hF⟩, rfl⟩
    rw [I.mem_familiesUpTo_iff F hF] at h1
    refine ⟨I.diag_mem F hF, I.diag_generic F hF, I.circ (I.cylOf F), ?_, I.diag_isDiagonal F hF⟩
    show I.circ (I.cylOf F) ≤ R / 2
    linarith
  · rintro ⟨hp, hg, ℓ, hℓ, hd⟩
    obtain ⟨F, hF, hdF, hcF⟩ := I.diag_surj x.1 hp x.2 ℓ hg hd
    have hℓ' : ℓ ≤ R / 2 := hℓ
    refine ⟨F, ⟨(I.mem_familiesUpTo_iff F hF R).2 (by rw [hcF]; linarith), hF⟩, ?_⟩
    simp only [hdF]

/-- **Lemma 15.2, off the axes** (exact form): the nonaxial periodic billiard families of length
at most `R` are as many as the nonaxial generalized diagonals between distinct convex corners of
length at most `R/2`. -/
theorem card_lBg_eq (R : ℝ) : (lBg hz R).ncard = (genDiag z (Iic (R / 2))).ncard := by
  rw [← image_proj_lXg hz, ← I.image_diag_lXg]
  exact ncard_image_eq_of_fiber_iff _ _ fun F hF F' hF' => I.proj_eq_iff F F' hF.2 hF'.2

lemma finite_genDiag_Iic (L : ℝ) : (genDiag z (Iic L)).Finite := by
  have h := I.image_diag_lXg (2 * L)
  rw [show 2 * L / 2 = L by ring] at h
  rw [← h]
  exact (lXg_finite hz _).image _

/-- `N_Q(R)` is at least the number of nonaxial diagonals of length at most `R/2`. -/
theorem genDiag_le_N (R : ℝ) : (genDiag z (Iic (R / 2))).ncard ≤ (lQ z).N R := by
  rw [← I.card_lBg_eq]
  exact Set.ncard_le_ncard (fun _ h => h.1) (lQ_finite_billiard hz R)

end LDiagInputs

section
variable {z : ℝ × ℝ} (hz : z ∈ lParams)
include hz

lemma lQ_side_axis : ∀ e ∈ (lQ z).sides, (∃ x : ℝ, x ≠ 0 ∧ e.2 - e.1 = x) ∨
    (∃ x : ℝ, x ≠ 0 ∧ e.2 - e.1 = x * Complex.I) := by
  have hs := lScale_pos' hz
  have ha := hz.1.1; have ha1 := hz.1.2; have hb := hz.2.1; have hb1 := hz.2.2
  intro e he
  simp only [lQ, Table.LShape, Finset.mem_insert, Finset.mem_singleton] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl
  · left; exact ⟨Table.lScale z.1 z.2, hs.ne', by apply Complex.ext <;> simp⟩
  · right; exact ⟨Table.lScale z.1 z.2 * z.2, by positivity, by apply Complex.ext <;> simp⟩
  · left; exact ⟨Table.lScale z.1 z.2 * z.1 - Table.lScale z.1 z.2, by nlinarith,
      by apply Complex.ext <;> simp⟩
  · right; exact ⟨Table.lScale z.1 z.2 - Table.lScale z.1 z.2 * z.2, by nlinarith,
      by apply Complex.ext <;> simp⟩
  · left; exact ⟨-(Table.lScale z.1 z.2 * z.1), by nlinarith, by apply Complex.ext <;> simp⟩
  · right; exact ⟨-Table.lScale z.1 z.2, by linarith, by apply Complex.ext <;> simp⟩

/-- `G_Q` is contained in the Klein four-group `{1, z̄, -z̄, -1}`. -/
lemma lQ_reflGroup_cases (c : (lQ z).reflGroup) :
    (c : ℂ ≃ₗᵢ[ℝ] ℂ) = 1 ∨ (c : ℂ ≃ₗᵢ[ℝ] ℂ) = cnj ∨ (c : ℂ ≃ₗᵢ[ℝ] ℂ) = ncnj ∨
      (c : ℂ ≃ₗᵢ[ℝ] ℂ) = nid := by
  have hsub : ((lQ z).reflGroup : Set (ℂ ≃ₗᵢ[ℝ] ℂ)) ⊆ klein := by
    intro f hf
    induction hf using Subgroup.closure_induction with
    | mem r hr =>
      obtain ⟨e, he, rfl⟩ := hr
      rcases lQ_side_axis hz e he with ⟨x, hx, hd⟩ | ⟨x, hx, hd⟩
      · rw [hd]
        have : linRefl (x : ℂ) = cnj := by ext1 w; exact linRefl_ofReal x hx w
        rw [this]; simp [klein]
      · rw [hd]
        have : linRefl ((x : ℂ) * Complex.I) = ncnj := by
          ext1 w; rw [linRefl_ofReal_mul_I x hx w]; simp
        rw [this]; simp [klein]
    | one => simp [klein]
    | mul f g _ _ hf hg => exact klein_mul_mem hf hg
    | inv f _ hf => exact klein_inv_mem hf
  have := hsub c.2
  simpa [klein] using this

/-- `z ↦ z̄` as an element of `G_Q`. -/
noncomputable def sigG : (lQ z).reflGroup := ⟨cnj, cnj_mem_lQ hz⟩

end

namespace LDiagInputs

variable {z : ℝ × ℝ} {hz : z ∈ lParams} (I : LDiagInputs z hz)
include I

/-- **Lemma 15.2** (`N_Q(R) = ∑_{i<j} D_ij(R/2)` up to the bounded axial counts). -/
theorem N_eq_diagonals : ∃ K : ℝ, ∀ R : ℝ, |((lQ z).N R : ℝ) -
    ∑ p ∈ lPairs, ((lQ z).diagCount (lCorner z p.1) (lCorner z p.2) (R / 2) : ℝ)| ≤ K := by
  set NB : Set (lQ z).billiard.Family :=
    Table.projFamily (lQ_hQ hz) '' {F | ¬ Table.XGeneric F} with hNB
  have hNBfin : NB.Finite := (lQ_finite_nonGeneric hz).image _
  set NG : Set ℂ := {v | ‖v‖ = 1 ∧ ¬ (lQ z).IsGeneric v} with hNG
  have hNGfin : NG.Finite := Table.finite_nonGeneric (lQ_rat hz)
  set E : Set ((Fin 5 × Fin 5) × ℂ) := (lPairs : Set (Fin 5 × Fin 5)) ×ˢ NG with hE
  have hEfin : E.Finite := lPairs.finite_toSet.prod hNGfin
  refine ⟨NB.ncard + E.ncard, fun R => ?_⟩
  -- the billiard side
  set Bn : Set (lQ z).billiard.Family :=
    {F | F ∈ (lQ z).billiard.familiesUpTo R ∧ ¬ Table.BGeneric (lQ_hQ hz) F} with hBn
  have hBnsub : Bn ⊆ NB := by
    intro F h
    obtain ⟨F', rfl⟩ := Table.projFamily_surjective (lQ_hQ hz) (lQ_rat hz) F
    exact ⟨F', fun hg => h.2 ((Table.bGeneric_projFamily (lQ_hQ hz) F').2 hg), rfl⟩
  have hbfin := lQ_finite_billiard hz R
  have hN : ((lQ z).N R : ℝ) = (lBg hz R).ncard + Bn.ncard := by
    have hsplit : (lQ z).billiard.familiesUpTo R = lBg hz R ∪ Bn := by
      ext F
      simp only [lBg, hBn, mem_union, mem_ofPred_eq]
      by_cases hg : Table.BGeneric (lQ_hQ hz) F <;> simp [hg]
    have hdisj : Disjoint (lBg hz R) Bn := by
      rw [Set.disjoint_left]
      intro F h1 h2
      exact h2.2 h1.2
    have : (lQ z).N R = (lBg hz R).ncard + Bn.ncard := by
      show ((lQ z).billiard.familiesUpTo R).ncard = _
      rw [hsplit, Set.ncard_union_eq hdisj (hbfin.subset fun _ h => h.1)
        (hbfin.subset fun _ h => h.1)]
    exact_mod_cast this
  -- the diagonal side
  set W : Fin 5 × Fin 5 → Set ℂ := fun p =>
    {w | ∃ ℓ ≤ R / 2, (lQ z).IsDiagonal (lCorner z p.1) (lCorner z p.2) w ℓ} with hW
  have hWfin : ∀ p ∈ lPairs, (W p).Finite := by
    intro p hp
    refine (((I.finite_genDiag_Iic (R / 2)).image Prod.snd).union hNGfin).subset ?_
    rintro w ⟨ℓ, hℓ, hd⟩
    by_cases hg : (lQ z).IsGeneric w
    · exact Or.inl ⟨(p, w), ⟨hp, hg, ℓ, hℓ, hd⟩, rfl⟩
    · exact Or.inr ⟨hd.1, hg⟩
  set Dall : Set ((Fin 5 × Fin 5) × ℂ) := {x | x.1 ∈ lPairs ∧ x.2 ∈ W x.1} with hDall
  have hsum : ∑ p ∈ lPairs, ((lQ z).diagCount (lCorner z p.1) (lCorner z p.2) (R / 2) : ℝ) =
      Dall.ncard := by
    rw [← sum_ncard_eq_ncard lPairs W hWfin]
    push_cast
    rfl
  set Dn : Set ((Fin 5 × Fin 5) × ℂ) := {x | x ∈ Dall ∧ ¬ (lQ z).IsGeneric x.2} with hDn
  have hDnsub : Dn ⊆ E := by
    rintro ⟨p, w⟩ ⟨⟨hp, ℓ, -, hd⟩, hg⟩
    exact ⟨hp, hd.1, hg⟩
  have hD : (Dall.ncard : ℝ) = (genDiag z (Iic (R / 2))).ncard + Dn.ncard := by
    have hsplit : Dall = genDiag z (Iic (R / 2)) ∪ Dn := by
      ext ⟨p, w⟩
      simp only [hDall, hDn, hW, genDiag, mem_union, mem_ofPred_eq, mem_Iic]
      by_cases hg : (lQ z).IsGeneric w <;> simp [hg]
    have hdisj : Disjoint (genDiag z (Iic (R / 2))) Dn := by
      rw [Set.disjoint_left]
      intro x h1 h2
      exact h2.2 h1.2.1
    have : Dall.ncard = (genDiag z (Iic (R / 2))).ncard + Dn.ncard := by
      rw [hsplit, Set.ncard_union_eq hdisj (I.finite_genDiag_Iic _) (hEfin.subset hDnsub)]
    exact_mod_cast this
  have h1 : (Bn.ncard : ℝ) ≤ NB.ncard := by exact_mod_cast Set.ncard_le_ncard hBnsub hNBfin
  have h2 : (Dn.ncard : ℝ) ≤ E.ncard := by exact_mod_cast Set.ncard_le_ncard hDnsub hEfin
  have h3 : ((lBg hz R).ncard : ℝ) = (genDiag z (Iic (R / 2))).ncard := by
    exact_mod_cast I.card_lBg_eq R
  rw [hsum, hN, hD, h3, abs_le]
  have h4 : (0 : ℝ) ≤ Bn.ncard := Nat.cast_nonneg _
  have h5 : (0 : ℝ) ≤ Dn.ncard := Nat.cast_nonneg _
  have h6 : (0 : ℝ) ≤ NB.ncard := Nat.cast_nonneg _
  have h7 : (0 : ℝ) ≤ E.ncard := Nat.cast_nonneg _
  constructor <;> linarith

lemma cylAct_cases (F0 : (lQ z).unfolding.Family) (hF0 : Table.XGeneric F0)
    (c : (lQ z).reflGroup) :
    I.cylAct c (I.cylOf F0) = I.cylOf F0 ∨
      I.cylAct c (I.cylOf F0) = I.cylOf (Table.actFamily (lQ_hQ hz) (lQ_rat hz) (sigG hz) F0) := by
  have hσg : Table.XGeneric (Table.actFamily (lQ_hQ hz) (lQ_rat hz) (sigG hz) F0) :=
    (Table.xGeneric_actFamily _ _ _ F0).2 hF0
  rcases lQ_reflGroup_cases hz c with h | h | h | h
  · left
    have hc : c = 1 := Subtype.ext h
    rw [hc, ← I.cylOf_act F0 hF0, Table.actFamily_one]
  · right
    have hc : c = sigG hz := Subtype.ext h
    rw [hc, ← I.cylOf_act F0 hF0]
  · right
    have hc : c = hT hz * sigG hz := by
      apply Subtype.ext
      rw [h]
      ext1 w
      simp [hT, sigG]
    rw [hc, ← I.cylOf_act F0 hF0, ← Table.actFamily_mul, I.cylOf_act _ hσg,
      I.halfTurn _ hσg _ hT_apply]
  · left
    exact I.halfTurn F0 hF0 c fun w => by rw [h]; rfl

lemma cylOf_sig_ne (F0 : (lQ z).unfolding.Family) (hF0 : Table.XGeneric F0) :
    I.cylOf F0 ≠ I.cylOf (Table.actFamily (lQ_hQ hz) (lQ_rat hz) (sigG hz) F0) := by
  intro heq
  have hσg : Table.XGeneric (Table.actFamily (lQ_hQ hz) (lQ_rat hz) (sigG hz) F0) :=
    (Table.xGeneric_actFamily _ _ _ F0).2 hF0
  have hmem : Table.actFamily (lQ_hQ hz) (lQ_rat hz) (sigG hz) F0 ∈
      {F' | Table.XGeneric F' ∧ I.cylOf F' = I.cylOf F0} := ⟨hσg, heq.symm⟩
  rw [I.bands_eq F0 hF0] at hmem
  rcases hmem with h | h
  · have h1 := lQ_free hz F0 hF0 _ h
    have := congrArg (fun g : (lQ z).reflGroup => (g : ℂ ≃ₗᵢ[ℝ] ℂ) Complex.I) h1
    simp [sigG] at this
    have h2 := congrArg Complex.im this
    simp at h2
    norm_num at h2
  · have h1 : Table.actFamily (lQ_hQ hz) (lQ_rat hz) ((hT hz)⁻¹ * sigG hz) F0 = F0 := by
      rw [← Table.actFamily_mul, h, Table.actFamily_mul, inv_mul_cancel, Table.actFamily_one]
    have h2 := lQ_free hz F0 hF0 _ h1
    rw [inv_mul_eq_one] at h2
    have := congrArg (fun g : (lQ z).reflGroup => (g : ℂ ≃ₗᵢ[ℝ] ℂ) 1) h2
    simp [sigG, hT] at this
    norm_num at this

/-- **Lemma 15.2, first equality** (off the axes): the nonaxial cylinders of `X` with
circumference in a bounded set `J` are twice as many as the nonaxial diagonals with length in
`J`; equivalently `N_Q(R) = (1/2) N_X(R/2)` off the axes, by `card_lBg_eq`. -/
theorem card_genCyl {J : Set ℝ} (hJ : BddAbove J) :
    (I.genCyl J).ncard = 2 * (genDiag z J).ncard := by
  obtain ⟨L, hL⟩ := hJ
  have hfin : (I.genCyl J).Finite := by
    refine ((lXg_finite hz (2 * L)).image I.cylOf).subset ?_
    rintro C ⟨F, hF, rfl, hJF⟩
    exact ⟨F, ⟨(I.mem_familiesUpTo_iff F hF _).2 (by linarith [hL hJF]), hF⟩, rfl⟩
  refine ncard_eq_two_mul_of_fibers hfin I.diag ?_ ?_
  · rintro C ⟨F, hF, rfl, hJF⟩
    exact ⟨I.diag_mem F hF, I.diag_generic F hF, _, hJF, I.diag_isDiagonal F hF⟩
  · rintro y ⟨hp, hg, ℓ, hℓ, hd⟩
    obtain ⟨F0, hF0, hdF, hcF⟩ := I.diag_surj y.1 hp y.2 ℓ hg hd
    simp only [Prod.mk.eta] at hdF
    have hσg : Table.XGeneric (Table.actFamily (lQ_hQ hz) (lQ_rat hz) (sigG hz) F0) :=
      (Table.xGeneric_actFamily _ _ _ F0).2 hF0
    have hfib : {C | C ∈ I.genCyl J ∧ I.diag C = y} =
        {I.cylOf F0, I.cylOf (Table.actFamily (lQ_hQ hz) (lQ_rat hz) (sigG hz) F0)} := by
      ext C
      constructor
      · rintro ⟨⟨F, hF, rfl, -⟩, hdC⟩
        rw [← hdF] at hdC
        obtain ⟨c, hc⟩ := I.diag_lift F0 F hF0 hF hdC.symm
        rw [hc]
        rcases I.cylAct_cases F0 hF0 c with h | h
        · exact Or.inl h
        · exact Or.inr h
      · rintro (rfl | rfl)
        · exact ⟨⟨F0, hF0, rfl, by rw [hcF]; exact hℓ⟩, by rw [hdF]⟩
        · refine ⟨⟨_, hσg, rfl, by rw [I.circ_act F0 hF0, hcF]; exact hℓ⟩, ?_⟩
          rw [I.cylOf_act F0 hF0, I.diag_act F0 hF0, hdF]
    rw [hfib, Set.ncard_pair (I.cylOf_sig_ne F0 hF0)]

end LDiagInputs

/-! ### Section 15.2: square-tiled surfaces and Proposition 15.9 -/

/-- The excess `n ∑_{Y ∈ s} (S(Y) + P(Y)/2) - (10/3) |s|` of a finite set `s` of `n`-square
surfaces. -/
noncomputable def stExcess {Surf : Type} (S P : Surf → ℝ) (n : ℕ) (s : Finset Surf) : ℝ :=
  n * ∑ Y ∈ s, (S Y + P Y / 2) - 10 / 3 * s.card

open Classical in
/-- The elements of `s` satisfying `q`. -/
noncomputable def filterProp {Surf : Type} (q : Surf → Prop) (s : Finset Surf) : Finset Surf :=
  s.filter q

lemma mem_filterProp {Surf : Type} {q : Surf → Prop} {s : Finset Surf} {Y : Surf} :
    Y ∈ filterProp q s ↔ Y ∈ s ∧ q Y := by
  classical
  unfold filterProp
  rw [Finset.mem_filter]

/-- **The inputs of Section 15.2 about square-tiled surfaces** (Lemma 15.6 and the paragraph
"Primitive orbits"). All of them concern actual square-tiled surfaces and are inputs; the
closed forms `D_n, S_n, P_n` are the definitions `LShapeArith.Dn, Sn, Pn`. -/
structure STInputs where
  /-- (D) Square-tiled surfaces in `H(2)`, up to translation equivalence. -/
  Surf : Type
  /-- (D) The `n`-square surfaces (a finite set). -/
  surfs : ℕ → Finset Surf
  /-- (D) Line 5766: "`S(Y)` the sum of `w^{-2}` over the horizontal cylinder circumferences `w`
  on `Y`, measured in tile units". -/
  S : Surf → ℝ
  /-- (D) "In the one-cylinder case let `P(Y)` be the sum of `(u+v)^{-2}` over the three pairs of
  loop lengths, and otherwise put `P(Y)=0`." -/
  P : Surf → ℝ
  /-- (D) Primitive: "the period lattice before normalization is `ℤ²`". -/
  prim : Surf → Prop
  /-- (D) The `SL₂(ℤ)`-orbits. -/
  Orb : Type
  /-- (D) The orbit of a surface. -/
  orbit : Surf → Orb
  /-- (D) `SL₂(ℤ)` preserves `ℤ²`, so primitivity is constant on orbits. -/
  prim_orbit : ∀ Y Y', orbit Y = orbit Y' → (prim Y ↔ prim Y')
  /-- (G) **Lemma 15.6**, first formula (15.6): the number `D_n` of `n`-square surfaces. -/
  card_surfs : ∀ n, 0 < n → ((surfs n).card : ℝ) = LShapeArith.Dn n
  /-- (G) **Lemma 15.6**, second formula: `S_n = ∑_Y S(Y)`. -/
  sum_S : ∀ n, 0 < n → ∑ Y ∈ surfs n, S Y = LShapeArith.Sn n
  /-- (G) **Lemma 15.6**, third formula: `P_n = ∑_Y P(Y)`. -/
  sum_P : ∀ n, 0 < n → ∑ Y ∈ surfs n, P Y = LShapeArith.Pn n
  /-- (G) Lines 5942–5951: "Write `F_d^*` for the excess on primitive surfaces alone. Then
  `F_n=∑_{ld=n}σ_1(l) F_d^*`." (Hermite normal form of the period lattice, [LR06]). Here
  `F_n = n(S_n + P_n/2) - (10/3) D_n` with the sums over all `n`-square surfaces. -/
  prim_decomp : ∀ n, 0 < n → stExcess S P n (surfs n) =
    ∑ d ∈ n.divisors, LShapeArith.sig 1 (n / d) * stExcess S P d (filterProp prim (surfs d))

namespace STInputs

variable (T : STInputs)

/-- The `n`-square surfaces in the orbit `O`. -/
noncomputable def orbSurfs (n : ℕ) (O : T.Orb) : Finset T.Surf :=
  filterProp (fun Y => T.orbit Y = O) (T.surfs n)

/-- `B(𝒪) = (n/|𝒪|) ∑_{Y ∈ 𝒪} (S(Y) + P(Y)/2)` (15.5). -/
noncomputable def B (n : ℕ) (O : T.Orb) : ℝ :=
  n / (T.orbSurfs n O).card * ∑ Y ∈ T.orbSurfs n O, (T.S Y + T.P Y / 2)

/-- `O` is a primitive orbit of `n`-square surfaces. -/
def IsPrimOrbit (n : ℕ) (O : T.Orb) : Prop := ∃ Y ∈ T.surfs n, T.orbit Y = O ∧ T.prim Y

/-- The excess over all `n`-square surfaces is `F_n` (Lemma 15.6). -/
lemma excess_all (n : ℕ) (hn : 0 < n) : stExcess T.S T.P n (T.surfs n) = LShapeArith.Fn n := by
  unfold stExcess LShapeArith.Fn
  rw [Finset.sum_add_distrib, ← Finset.sum_div, T.sum_S n hn, T.sum_P n hn, T.card_surfs n hn]

/-- The excess over primitive `d`-square surfaces is the arithmetic `F*_d`: both satisfy
`F_n = ∑_{ld = n} σ₁(l) F*_d`. -/
lemma excess_prim_eq_Fstar : ∀ n : ℕ, 0 < n →
    stExcess T.S T.P n (filterProp T.prim (T.surfs n)) = LShapeArith.Fstar n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    have h1 := T.prim_decomp n hn
    rw [T.excess_all n hn, ← Nat.insert_self_properDivisors hn.ne',
      Finset.sum_insert Nat.self_notMem_properDivisors, Nat.div_self hn,
      LShapeArith.sig_one_one, one_mul] at h1
    have h2 : ∑ d ∈ n.properDivisors, LShapeArith.sig 1 (n / d) *
        stExcess T.S T.P d (filterProp T.prim (T.surfs d)) =
        ∑ d ∈ n.properDivisors, LShapeArith.sig 1 (n / d) * LShapeArith.Fstar d :=
      Finset.sum_congr rfl fun d hd => by
        rw [ih d (Nat.mem_properDivisors.1 hd).2 (Nat.pos_of_mem_properDivisors hd)]
    rw [h2] at h1
    rw [LShapeArith.Fstar_eq n]
    linarith

/-- **Proposition 15.9**: for arbitrarily large odd `n`, some primitive orbit `𝒪` of `n`-square
surfaces in `H(2)` has `B(𝒪) > 10/3`. -/
theorem prop159 : ∀ N : ℕ, ∃ n, N < n ∧ Odd n ∧ ∃ O, T.IsPrimOrbit n O ∧ 10 / 3 < T.B n O := by
  classical
  intro N
  obtain ⟨d, hd, hodd, hpos⟩ := LShapeArith.exists_odd_Fstar_pos' N
  have hd0 : 0 < d := hodd.pos
  refine ⟨d, hd, hodd, ?_⟩
  rw [← T.excess_prim_eq_Fstar d hd0] at hpos
  set s := filterProp T.prim (T.surfs d) with hs
  have hexp : stExcess T.S T.P d s = ∑ Y ∈ s, ((d : ℝ) * (T.S Y + T.P Y / 2) - 10 / 3) := by
    unfold stExcess
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
    ring
  rw [hexp, ← Finset.sum_fiberwise_of_maps_to (g := T.orbit) (t := s.image T.orbit)
    (fun Y hY => Finset.mem_image_of_mem _ hY)] at hpos
  have hpos' : ∑ O ∈ s.image T.orbit, (0 : ℝ) < ∑ O ∈ s.image T.orbit,
      ∑ Y ∈ s with T.orbit Y = O, ((d : ℝ) * (T.S Y + T.P Y / 2) - 10 / 3) := by
    rw [Finset.sum_const_zero]; exact hpos
  obtain ⟨O, hO, hOpos⟩ := Finset.exists_lt_of_sum_lt hpos'
  obtain ⟨Y0, hY0, rfl⟩ := Finset.mem_image.1 hO
  have hY0' := mem_filterProp.1 hY0
  have hset : (s.filter fun Y => T.orbit Y = T.orbit Y0) = T.orbSurfs d (T.orbit Y0) := by
    ext Y
    rw [Finset.mem_filter, hs, mem_filterProp, orbSurfs, mem_filterProp]
    constructor
    · rintro ⟨⟨h1, -⟩, h2⟩
      exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨⟨h1, (T.prim_orbit Y Y0 h2).2 hY0'.2⟩, h2⟩
  rw [hset] at hOpos
  refine ⟨T.orbit Y0, ⟨Y0, hY0'.1, rfl, hY0'.2⟩, ?_⟩
  have hmem : Y0 ∈ T.orbSurfs d (T.orbit Y0) := by
    rw [orbSurfs, mem_filterProp]; exact ⟨hY0'.1, rfl⟩
  have hcard : (0 : ℝ) < (T.orbSurfs d (T.orbit Y0)).card := by
    exact_mod_cast Finset.card_pos.2 ⟨Y0, hmem⟩
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul] at hOpos
  unfold B
  rw [div_mul_eq_mul_div, lt_div_iff₀ hcard]
  linarith

end STInputs

/-! ### The step "A favorable model" of the proof of Theorem 15.1 -/

lemma genDiag_mono {z : ℝ × ℝ} {J J' : Set ℝ} (h : J ⊆ J') : genDiag z J ⊆ genDiag z J' :=
  fun _ ⟨h1, h2, ℓ, hℓ, hd⟩ => ⟨h1, h2, ℓ, h hℓ, hd⟩

/-! ### The three statements from the inputs -/

/-- **Lemma 15.2** for `Q(a, b)`, from the geometric inputs `LDiagInputs`. -/
theorem Table.LShape_N_eq_diagonals_of_inputs {a b : ℝ} (ha : 0 < a) (ha1 : a < 1) (hb : 0 < b)
    (hb1 : b < 1) (I : LDiagInputs (a, b) ⟨⟨ha, ha1⟩, ⟨hb, hb1⟩⟩) :
    ∃ K : ℝ, ∀ R : ℝ, |((Table.LShape a b).N R : ℝ) -
      ∑ p ∈ lPairs, ((Table.LShape a b).diagCount (Table.LShapeCorner a b p.1)
        (Table.LShapeCorner a b p.2) (R / 2) : ℝ)| ≤ K :=
  I.N_eq_diagonals

end RationalBilliards
