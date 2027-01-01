/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec14_Billiards.RegularMarkedPoints
import RationalBilliards.Sec01_Theorems.FlatTori
import RationalBilliards.Sec01_Theorems.HomogeneousMeasures

/-!
# Theorem 1.3 for a torus with one marked point, on its stratum

"If `X` is a torus with one marked point, then `μ_X` is the invariant probability measure on the
space `SL(2, ℝ)/SL(2, ℤ)` of such tori" (tex 277–278).  Here the space is the stratum
`𝔐.Stratum` of the type `(1, (0))` of any model `(X, A, 𝔐)`:

* `exists_section`, `transitive`: `SL(2, ℝ)` acts transitively on the unit area locus (the area
  and the two period coordinates determine a matrix; the locus is connected);
* `clsM`, `continuous_clsM`: the class in `SL(2, ℝ)/SL(2, ℤ)` of the period lattice of a point;
* `existsUnique_torus`: there is exactly one `SL(2, ℝ)`-invariant probability measure `ν` on the
  stratum; it is ergodic and has full support;
* **`theorem_1_3_torus_stratum`**: Theorem 1.3 for `ν` at every point, with `c_cyl(ν) = 3/π²`.

No `sorry`, no axiom.
-/

open MeasureTheory Set Filter Topology Metric Function Dynamics Matrix
open scoped Manifold MatrixGroups ENNReal Real

namespace RationalBilliards
namespace Sat19

open Moduli Sat18Cnt

/-! ### Lattices -/

section Lattice

/-- a lattice consists of the integer multiples of its primitive vectors -/
lemma latSet_eq_prim (v₁ v₂ : EuclideanSpace ℝ (Fin 2)) :
    planarLatticeSet v₁ v₂ = {w | ∃ (n : ℤ), ∃ p ∈ planarLatticePrim v₁ v₂, w = (n : ℝ) • p} := by
  ext w
  rw [mem_planarLatticeSet_iff]
  constructor
  · rintro ⟨⟨a, b⟩, rfl⟩
    rcases Nat.eq_zero_or_pos (Int.gcd a b) with h | h
    · obtain ⟨rfl, rfl⟩ := Int.gcd_eq_zero_iff.1 h
      refine ⟨0, _, mem_planarLatticePrim_iff.2 ⟨(1, 0), by simp, rfl⟩, ?_⟩
      simp [planarLatticeVec]
    · obtain ⟨a', b', h1, h2, h3⟩ := Int.exists_gcd_one h
      refine ⟨Int.gcd a b, _, mem_planarLatticePrim_iff.2 ⟨(a', b'), h1, rfl⟩, ?_⟩
      simp only [planarLatticeVec, smul_add, smul_smul]
      congr 2
      · conv_lhs => rw [h2]
        push_cast; ring
      · conv_lhs => rw [h3]
        push_cast; ring
  · rintro ⟨n, p, hp, rfl⟩
    obtain ⟨⟨a, b⟩, -, rfl⟩ := mem_planarLatticePrim_iff.1 hp
    refine ⟨(n * a, n * b), ?_⟩
    simp only [planarLatticeVec, smul_add, smul_smul]
    push_cast; rfl

/-- the action on vectors, in both notations -/
lemma toC_act (h : SL(2, ℝ)) (v : EuclideanSpace ℝ (Fin 2)) :
    toC (sl2PlanarAct h v) = matAct h (toC v) := by
  rw [toC_apply, toC_apply]
  apply Complex.ext <;> simp [matAct, sl2PlanarAct]

lemma act_smul (h : SL(2, ℝ)) (c : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    sl2PlanarAct h (c • v) = c • sl2PlanarAct h v := by
  ext i; fin_cases i <;> simp [sl2PlanarAct] <;> ring

/-- matrices with the same lattice of columns are in the same class -/
lemma cls_eq_of_latSet {g g' : SL(2, ℝ)}
    (h : planarLatticeSet (Sat18Cnt.col g' 0) (Sat18Cnt.col g' 1) ⊆
      planarLatticeSet (Sat18Cnt.col g 0) (Sat18Cnt.col g 1)) :
    (g : Haar.Lat) = g' := by
  obtain ⟨⟨a, b⟩, h0⟩ := mem_planarLatticeSet_iff.1 (h (fst_mem_planarLatticeSet _ _))
  obtain ⟨⟨c, d⟩, h1⟩ := mem_planarLatticeSet_iff.1 (h (snd_mem_planarLatticeSet _ _))
  have e : ∀ i, g'.val i 0 = g.val i 0 * a + g.val i 1 * b := fun i => by
    have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v.ofLp i) h0
    simp only [planarLatticeVec, Sat18Cnt.col, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at this
    linarith
  have e' : ∀ i, g'.val i 1 = g.val i 0 * c + g.val i 1 * d := fun i => by
    have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v.ofLp i) h1
    simp only [planarLatticeVec, Sat18Cnt.col, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at this
    linarith
  have hd : (a : ℝ) * d - c * b = 1 := by
    have h2 := det_eq g'
    rw [e 0, e 1, e' 0, e' 1] at h2
    linear_combination h2 - ((a : ℝ) * d - c * b) * det_eq g
  let D : SL(2, ℤ) := ⟨!![a, c; b, d], by rw [det_fin_two_of]; exact_mod_cast hd⟩
  rw [QuotientGroup.eq]
  refine ⟨D, ?_⟩
  rw [eq_inv_mul_iff_mul_eq]
  ext i j
  have hD : ((Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) D : SL(2, ℝ)).val) =
      !![(a : ℝ), c; b, d] := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  change (g.val * (Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) D : SL(2, ℝ)).val) i j =
    g'.val i j
  rw [hD, Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases j
  · simpa using (e i).symm
  · simpa using (e' i).symm

variable {S₀ : Type} [TopologicalSpace S₀] [T2Space S₀] [CompactSpace S₀] [ConnectedSpace S₀]
  [ChartedSpace ℂ S₀] [IsManifold 𝓘(ℝ, ℂ) ((⊤ : ℕ∞) : WithTop ℕ∞) S₀] {m : ℕ}
  {p₀ : Fin m → S₀} {κ : Fin m → ℕ} {α α' : TranslationStructure S₀ p₀ κ}
  {v₁ v₂ w₁ w₂ : EuclideanSpace ℝ (Fin 2)} {P P' : ℂ → S₀}

/-- the primitive vectors of a torus are, up to sign, those of its cylinders -/
lemma prim_iff (h : IsTorus α v₁ v₂ P) (v : EuclideanSpace ℝ (Fin 2)) :
    v ∈ planarLatticePrim v₁ v₂ ↔ ∃ c : Cylinder α, toC v = c.vec ∨ toC v = -c.vec := by
  have hb := h.vec_bijOn
  have hinj : ∀ u ∈ planarLatticePrim v₁ v₂, toC u ∈ toC '' planarLatticePrim v₁ v₂ :=
    fun u hu => mem_image_of_mem _ hu
  have hneg : ∀ {u : EuclideanSpace ℝ (Fin 2)}, u ∈ planarLatticePrim v₁ v₂ →
      -u ∈ planarLatticePrim v₁ v₂ := fun {u} hu => neg_mem_planarLatticePrim_iff.2 hu
  constructor
  · intro hv
    have h0 : toC v ≠ 0 := by
      intro h0
      have h1 : v = 0 := toC.map_eq_zero_iff.1 h0
      obtain ⟨p, hp, hpv⟩ := mem_planarLatticePrim_iff.1 hv
      have h2 := indep h.det (s := p.1) (t := p.2) (s' := 0) (t' := 0) (by
        have : lat v₁ v₂ p = 0 := by rw [lat, hpv, h0]
        rw [lat_eq] at this; push_cast; rw [this]; simp)
      have h3 : p = (0, 0) := Prod.ext (by exact_mod_cast h2.1) (by exact_mod_cast h2.2)
      rw [h3] at hp; simp at hp
    rcases pos_or h0 with h1 | h1
    · obtain ⟨c, -, hc⟩ := hb.surjOn ⟨hinj v hv, h1⟩
      exact ⟨c, Or.inl hc.symm⟩
    · obtain ⟨c, -, hc⟩ := hb.surjOn ⟨by rw [← map_neg]; exact hinj _ (hneg hv), h1⟩
      exact ⟨c, Or.inr (by rw [hc, neg_neg])⟩
  · rintro ⟨c, hc⟩
    obtain ⟨u, hu, huc⟩ := (hb.mapsTo (mem_univ c)).1
    rcases hc with hc | hc
    · rw [← huc] at hc; rwa [toC.injective hc]
    · rw [← huc, ← map_neg] at hc; rw [toC.injective hc]; exact hneg hu

/-- **the lattice of a torus is determined by the vectors of its cylinders** -/
lemma latSet_of_cyl (h : IsTorus α v₁ v₂ P) (h' : IsTorus α' w₁ w₂ P') (B : SL(2, ℝ))
    (e : Cylinder α' ≃ Cylinder α)
    (he : ∀ c, c.vec = matAct B (e c).vec ∨ c.vec = -matAct B (e c).vec) :
    planarLatticeSet w₁ w₂ = sl2PlanarAct B '' planarLatticeSet v₁ v₂ := by
  have hneg : ∀ z : ℂ, matAct B (-z) = -matAct B z := fun z => by
    apply Complex.ext <;> simp [matAct] <;> ring
  have key : ∀ v, v ∈ planarLatticePrim v₁ v₂ ↔ sl2PlanarAct B v ∈ planarLatticePrim w₁ w₂ := by
    intro v
    rw [prim_iff h, prim_iff h', toC_act]
    have hinj : Injective (matAct B) := fun a b hab => by
      have := congrArg (matAct B⁻¹) hab
      rwa [← matAct_mul, ← matAct_mul, inv_mul_cancel, matAct_one, matAct_one] at this
    constructor
    · rintro ⟨c, hc⟩
      refine ⟨e.symm c, ?_⟩
      have h1 := he (e.symm c)
      rw [e.apply_symm_apply] at h1
      rcases hc with hc | hc <;> rcases h1 with h1 | h1 <;> rw [hc, h1] <;> simp [hneg]
    · rintro ⟨c, hc⟩
      refine ⟨e c, ?_⟩
      rcases hc with hc | hc <;> rcases he c with h1 | h1 <;> rw [h1] at hc
      · exact Or.inl (hinj hc)
      · exact Or.inr (hinj (by rw [hc, hneg]))
      · exact Or.inr (hinj (by rw [hc, hneg]))
      · exact Or.inl (hinj (by rw [hc, neg_neg]))
  rw [latSet_eq_prim, latSet_eq_prim]
  ext w
  constructor
  · rintro ⟨n, p, hp, rfl⟩
    have h1 : sl2PlanarAct B (sl2PlanarAct B⁻¹ p) = p := sl2PlanarAct_apply_inv _ _
    refine ⟨(n : ℝ) • sl2PlanarAct B⁻¹ p, ⟨n, _, (key _).2 (by rwa [h1]), rfl⟩, ?_⟩
    rw [act_smul, h1]
  · rintro ⟨_, ⟨n, p, hp, rfl⟩, rfl⟩
    exact ⟨n, _, (key p).1 hp, act_smul _ _ _⟩

/-- another basis of the same lattice -/
lemma IsTorus_congr (h : IsTorus α v₁ v₂ P) (hdet : planarBasisDet w₁ w₂ ≠ 0)
    (hl : planarLatticeSet w₁ w₂ = planarLatticeSet v₁ v₂) : IsTorus α w₁ w₂ P where
  det := hdet
  cont := h.cont
  surj := h.surj
  fiber z w := by
    have key : ∀ (a b : EuclideanSpace ℝ (Fin 2)), (∃ r : ℤ × ℤ, w = z + lat a b r) ↔
        toC.symm (w - z) ∈ planarLatticeSet a b := fun a b => by
      rw [mem_planarLatticeSet_iff]
      refine exists_congr fun r => ?_
      rw [lat]
      constructor
      · rintro rfl; rw [add_sub_cancel_left, toC.symm_apply_apply]
      · intro h; rw [h, toC.apply_symm_apply]; ring
    rw [h.fiber, key, key, hl]
  marked := h.marked
  mdiff := h.mdiff
  vel := h.vel

end Lattice

/-! ### The action on the unit area locus of the type `(1, (0))` -/

section Stratum

variable {κ : Fin 1 → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim 1 1)) X] [MulAction SL(2, ℝ) X]
  [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ} [hS : IsAbelianStratum 1 κ A] (𝔐 : SurfaceModel 1 κ A)

/-- (D) the matrix of the two periods -/
def perMat (w : PeriodSpace (abelianPeriodDim 1 1)) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![w.1 (0 : Fin 2), w.1 (1 : Fin 2); w.2 (0 : Fin 2), w.2 (1 : Fin 2)]

lemma perMat_injective : Injective perMat := by
  rintro ⟨a, b⟩ ⟨a', b'⟩ h
  have h00 : a (0 : Fin 2) = a' (0 : Fin 2) := congrFun (congrFun h 0) 0
  have h01 : a (1 : Fin 2) = a' (1 : Fin 2) := congrFun (congrFun h 0) 1
  have h10 : b (0 : Fin 2) = b' (0 : Fin 2) := congrFun (congrFun h 1) 0
  have h11 : b (1 : Fin 2) = b' (1 : Fin 2) := congrFun (congrFun h 1) 1
  have key : ∀ u v : Fin 2 → ℝ, u 0 = v 0 → u 1 = v 1 → u = v := fun u v h0 h1 =>
    funext fun j => by fin_cases j <;> assumption
  exact Prod.ext (key a a' h00 h01) (key b b' h10 h11)

lemma perMat_act (B : Matrix (Fin 2) (Fin 2) ℝ) (w : PeriodSpace (abelianPeriodDim 1 1)) :
    perMat (prodMatTwoRealAct (Fin (abelianPeriodDim 1 1) → ℝ) B w) = B * perMat w := by
  rw [prodMatTwoRealAct_apply]
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> rfl

lemma continuous_perMat : Continuous perMat := by
  have h : ∀ j : Fin 2, Continuous fun v : Fin (abelianPeriodDim 1 1) → ℝ => v j := fun j =>
    continuous_apply _
  have h1 := (h 0).comp (continuous_fst (Y := Fin (abelianPeriodDim 1 1) → ℝ))
  have h2 := (h 1).comp (continuous_fst (Y := Fin (abelianPeriodDim 1 1) → ℝ))
  have h3 := (h 0).comp (continuous_snd (X := Fin (abelianPeriodDim 1 1) → ℝ))
  have h4 := (h 1).comp (continuous_snd (X := Fin (abelianPeriodDim 1 1) → ℝ))
  refine continuous_matrix fun i j => ?_
  fin_cases i <;> fin_cases j <;> assumption

include 𝔐 in
/-- the area is a multiple of the determinant of the periods, near a point -/
lemma exists_area_det {e : OpenPartialHomeomorph X (PeriodSpace (abelianPeriodDim 1 1))}
    (he : e ∈ atlas (PeriodSpace (abelianPeriodDim 1 1)) X) {x : X} (hx : x ∈ e.source) :
    ∃ c : ℝ, ∀ᶠ y in 𝓝 x, A y = c * (perMat (e y)).det := by
  obtain ⟨U, β, γ, P, hU, hxU, _, _, _, _, hA⟩ := 𝔐.spec.2.2.2.2.1 e he x hx
  let Q : Matrix (Fin 2) (Fin 2) ℝ := (P.map (Int.castRingHom ℝ)).val
  refine ⟨Q 0 0 * Q 1 1 - Q 0 1 * Q 1 0, ?_⟩
  filter_upwards [hU.mem_nhds hxU] with y hy
  have h1 := (hA ⟨y, hy⟩).2
  dsimp only at h1
  rw [h1, riemannBilinearArea_eq_re_im, Fin.sum_univ_one]
  simp only [periodSpaceToComplex_re, periodSpaceToComplex_im]
  have hs : ∀ (i : Fin 2) (v : Fin 2 → ℝ), (Q *ᵥ v) i = Q i 0 * v 0 + Q i 1 * v 1 := fun i v => by
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have key : ∀ u v : Fin 2 → ℝ, (Q *ᵥ u) 0 * (Q *ᵥ v) 1 - (Q *ᵥ v) 0 * (Q *ᵥ u) 1 =
      (Q 0 0 * Q 1 1 - Q 0 1 * Q 1 0) * (u 0 * v 1 - u 1 * v 0) := fun u v => by
    rw [hs, hs, hs, hs]; ring
  rw [det_fin_two]
  exact key (e y).1 (e y).2

include 𝔐 in
/-- **the points near `x` are `σ x` with `σ` near `1`** -/
lemma exists_section (x : unitAreaLocus A) {V : Set SL(2, ℝ)} (hV : V ∈ 𝓝 (1 : SL(2, ℝ))) :
    ∀ᶠ y in 𝓝 x, ∃ σ ∈ V, σ • x = y := by
  set e := chartAt (PeriodSpace (abelianPeriodDim 1 1)) (x : X) with he
  have hea : e ∈ atlas (PeriodSpace (abelianPeriodDim 1 1)) X := chart_mem_atlas _ _
  have hx : (x : X) ∈ e.source := mem_chart_source _ _
  obtain ⟨c, hc⟩ := exists_area_det 𝔐 hea hx
  have hAx : A x = 1 := x.2
  have h1 : c * (perMat (e x)).det = 1 := by rw [← hc.self_of_nhds, hAx]
  have hdet : (perMat (e x)).det ≠ 0 := right_ne_zero_of_mul (h1.trans_ne one_ne_zero)
  have hc0 : c ≠ 0 := left_ne_zero_of_mul (h1.trans_ne one_ne_zero)
  have hloc := hS.periodManifold.local_sl2_linear e hea x hx
  obtain ⟨W, hW, hWV⟩ := (mem_nhds_induced (Subtype.val : SL(2, ℝ) → Matrix (Fin 2) (Fin 2) ℝ)
    (1 : SL(2, ℝ)) (V ∩ {g : SL(2, ℝ) | g • (x : X) ∈ e.source ∧
      e (g • (x : X)) = prodMatTwoRealAct (Fin (abelianPeriodDim 1 1) → ℝ) g.val (e x)})).1
      (inter_mem hV hloc)
  let M : X → Matrix (Fin 2) (Fin 2) ℝ := fun y => perMat (e y) * (perMat (e x))⁻¹
  have hMx : M x = 1 := Matrix.mul_nonsing_inv _ (Ne.isUnit hdet)
  have hM : ContinuousAt M x :=
    (continuous_perMat.continuousAt.comp (e.continuousAt hx)).mul continuousAt_const
  have h2 : ∀ᶠ y in 𝓝 (x : X), M y ∈ W := hM.eventually (by rw [hMx]; exact hW)
  have h3 := (h2.and (hc.and (e.open_source.mem_nhds hx)))
  have h4 : Tendsto (Subtype.val : unitAreaLocus A → X) (𝓝 x) (𝓝 (x : X)) :=
    continuous_subtypeVal.continuousAt
  filter_upwards [h4.eventually h3] with y hy
  obtain ⟨hyW, hyA, hys⟩ := hy
  have hAy : A y = 1 := y.2
  have h5 : (perMat (e y)).det = (perMat (e x)).det := by
    refine mul_left_cancel₀ hc0 ?_
    rw [h1, ← hyA, hAy]
  have h6 : (M y).det = 1 := by
    rw [det_mul, h5, det_nonsing_inv, Ring.mul_inverse_cancel _ (Ne.isUnit hdet)]
  let σ : SL(2, ℝ) := ⟨M y, h6⟩
  obtain ⟨hσV, hσs, hσe⟩ := hWV (show σ ∈ Subtype.val ⁻¹' W from hyW)
  refine ⟨σ, hσV, Subtype.ext (e.injOn hσs hys (perMat_injective ?_))⟩
  rw [hσe, perMat_act]
  change perMat (e y) * (perMat (e x))⁻¹ * perMat (e x) = _
  rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (Ne.isUnit hdet), Matrix.mul_one]

include 𝔐 in
/-- **`SL(2, ℝ)` acts transitively on the unit area locus** -/
theorem transitive (x y : unitAreaLocus A) : ∃ h : SL(2, ℝ), h • x = y := by
  have _ : ConnectedSpace (unitAreaLocus A) := hS.connected_unitArea
  have ho : ∀ z : unitAreaLocus A, IsOpen (MulAction.orbit SL(2, ℝ) z) := fun z => by
    refine isOpen_iff_mem_nhds.2 ?_
    rintro _ ⟨h, rfl⟩
    filter_upwards [exists_section 𝔐 (h • z) univ_mem] with w hw
    obtain ⟨σ, -, rfl⟩ := hw
    exact ⟨σ * h, mul_smul _ _ _⟩
  have hc : IsClosed (MulAction.orbit SL(2, ℝ) x) := by
    refine isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 fun z hz => ?_)
    filter_upwards [(ho z).mem_nhds (MulAction.mem_orbit_self z)] with w hw hwx
    refine hz ?_
    rw [← MulAction.orbit_eq_iff.2 hwx, MulAction.orbit_eq_iff.2 hw]
    exact MulAction.mem_orbit_self z
  have h1 := IsClopen.eq_univ ⟨hc, ho x⟩ ⟨x, MulAction.mem_orbit_self x⟩
  have h2 : y ∈ MulAction.orbit SL(2, ℝ) x := h1 ▸ mem_univ y
  exact h2

/-- it acts transitively on the stratum -/
theorem transitive_stratum (z w : 𝔐.Stratum) : ∃ h : SL(2, ℝ), h • z = w := by
  obtain ⟨h, hh⟩ := transitive 𝔐 (rep 𝔐 z) (rep 𝔐 w)
  refine ⟨h, ?_⟩
  rw [← proj_rep 𝔐 z, ← proj_rep 𝔐 w, ← 𝔐.proj_smul, hh]

/-- the projection to the stratum is open -/
theorem isOpenMap_proj : IsOpenMap 𝔐.proj := by
  intro W hW
  rw [← 𝔐.isQuotientMap_proj.isOpen_preimage]
  refine isOpen_iff_mem_nhds.2 ?_
  rintro y ⟨w, hw, hwy⟩
  have h1 : {σ : SL(2, ℝ) | σ • w ∈ W} ∈ 𝓝 (1 : SL(2, ℝ)) := by
    have h2 : Continuous fun σ : SL(2, ℝ) => σ • w := continuous_id.smul continuous_const
    exact h2.continuousAt.preimage_mem_nhds (by rw [one_smul]; exact hW.mem_nhds hw)
  filter_upwards [exists_section 𝔐 y h1] with y' hy'
  obtain ⟨σ, hσ, rfl⟩ := hy'
  exact ⟨σ • w, hσ, by rw [𝔐.proj_smul, 𝔐.proj_smul, hwy]⟩

/-- the action on the stratum is continuous in both variables -/
theorem continuous_act : Continuous fun q : SL(2, ℝ) × 𝔐.Stratum => q.1 • q.2 := by
  have h1 : IsOpenQuotientMap 𝔐.proj :=
    ⟨𝔐.isQuotientMap_proj.surjective, 𝔐.continuous_proj, isOpenMap_proj 𝔐⟩
  have h2 := (IsOpenQuotientMap.id (X := SL(2, ℝ))).prodMap h1
  rw [← h2.continuous_comp_iff]
  exact 𝔐.continuous_proj.comp (continuous_fst.smul continuous_snd)

theorem measurable_act : Measurable fun q : SL(2, ℝ) × 𝔐.Stratum => q.1 • q.2 :=
  (continuous_act 𝔐).measurable

/-! ### The lattice of a point -/

variable (h0 : ∀ i, κ i = 0)
include h0

lemma exists_torus (z : 𝔐.Stratum) : ∃ (g : SL(2, ℝ)) (P : ℂ → 𝔐.S₀),
    IsTorus (𝔐.α (rep 𝔐 z : X)) (Sat18Cnt.col g 0) (Sat18Cnt.col g 1) P := by
  have h1 : Sat13.flatArea (𝔐.α (rep 𝔐 z : X)) = 1 := by
    rw [𝔐.spec.2.2.2.2.2.2]
    have h2 : A (rep 𝔐 z : X) = 1 := (rep 𝔐 z).2
    rw [h2, ENNReal.ofReal_one]
  have h2 : range 𝔐.p₀ = {𝔐.p₀ 0} := by
    ext y; constructor
    · rintro ⟨i, rfl⟩; rw [Subsingleton.elim i 0]; rfl
    · rintro rfl; exact ⟨0, rfl⟩
  obtain ⟨g, P, -, h3⟩ := exists_isTorus (𝔐.α (rep 𝔐 z : X)) h0 h2 h1
  exact ⟨g, P, h3⟩

/-- (D) a matrix whose columns span the period lattice of a point of the stratum -/
noncomputable def matS (z : 𝔐.Stratum) : SL(2, ℝ) := (exists_torus 𝔐 h0 z).choose

lemma matS_spec (z : 𝔐.Stratum) : ∃ P : ℂ → 𝔐.S₀,
    IsTorus (𝔐.α (rep 𝔐 z : X)) (Sat18Cnt.col (matS 𝔐 h0 z) 0) (Sat18Cnt.col (matS 𝔐 h0 z) 1) P :=
  (exists_torus 𝔐 h0 z).choose_spec

/-- (D) the class in `SL(2, ℝ)/SL(2, ℤ)` of the period lattice -/
noncomputable def clsM (z : 𝔐.Stratum) : Haar.Lat := (matS 𝔐 h0 z : Haar.Lat)

lemma latSet_smul (B : SL(2, ℝ)) (z : 𝔐.Stratum) :
    planarLatticeSet (Sat18Cnt.col (matS 𝔐 h0 (B • z)) 0) (Sat18Cnt.col (matS 𝔐 h0 (B • z)) 1) =
      sl2PlanarAct B '' planarLatticeSet (Sat18Cnt.col (matS 𝔐 h0 z) 0)
        (Sat18Cnt.col (matS 𝔐 h0 z) 1) := by
  obtain ⟨P, hP⟩ := matS_spec 𝔐 h0 z
  obtain ⟨P', hP'⟩ := matS_spec 𝔐 h0 (B • z)
  obtain ⟨e, he⟩ := smul_cylS 𝔐 z B
  exact latSet_of_cyl hP hP' B e he

lemma clsM_smul (B : SL(2, ℝ)) (z : 𝔐.Stratum) : clsM 𝔐 h0 (B • z) = B • clsM 𝔐 h0 z := by
  have h1 := latSet_smul 𝔐 h0 B z
  rw [← latSet_act] at h1
  exact cls_eq_of_latSet h1.symm.subset

lemma continuous_clsM : Continuous (clsM 𝔐 h0) := by
  rw [𝔐.isQuotientMap_proj.continuous_iff, continuous_iff_continuousAt]
  intro x U hU
  have h1 : {σ : SL(2, ℝ) | σ • clsM 𝔐 h0 (𝔐.proj x) ∈ U} ∈ 𝓝 (1 : SL(2, ℝ)) := by
    obtain ⟨k, hk⟩ := QuotientGroup.mk_surjective (clsM 𝔐 h0 (𝔐.proj x))
    have h2 : Continuous fun σ : SL(2, ℝ) => σ • clsM 𝔐 h0 (𝔐.proj x) := by
      rw [← hk]
      exact continuous_quot_mk.comp (continuous_id.mul continuous_const)
    exact h2.continuousAt.preimage_mem_nhds (by rw [one_smul]; exact hU)
  refine mem_map.2 ?_
  filter_upwards [exists_section 𝔐 x h1] with y hy
  obtain ⟨σ, hσ, rfl⟩ := hy
  rw [mem_preimage, Function.comp_apply, 𝔐.proj_smul, clsM_smul]
  exact hσ

/-! ### Theorem 1.3 -/

/-- **Theorem 1.3 for a torus with one marked point** (tex 277–278, 294–303, Lemma 14.2), on the
stratum of any model of the type `(1, (0))`: for every `SL(2, ℝ)`-invariant probability measure `ν`
on it (there is exactly one, `existsUnique_torus`) and every point `z = [X]`,
`N_X(L) ~ π c_cyl L²`, `∫ N_Y(L) dν(Y) = π c_cyl L²` for all `L > 0`, and `c_cyl(ν) = 3/π²`. -/
theorem theorem_1_3_torus_stratum (ν : Measure 𝔐.Stratum) [IsProbabilityMeasure ν]
    (hν : ∀ h : SL(2, ℝ), MeasurePreserving (h • ·) ν ν) (z : 𝔐.Stratum) :
    CylAsymptotics ν (cylN 𝔐) z ∧ ccyl ν (cylN 𝔐) = ENNReal.ofReal (3 / π ^ 2) := by
  obtain ⟨-, s, -, -, hs, hsy⟩ := Haar.exists_measure
  have hs' : Measurable fun z => s (clsM 𝔐 h0 z) := hs.comp (continuous_clsM 𝔐 h0).measurable
  have hval : Measurable fun z => (s (clsM 𝔐 h0 z)).val := measurable_subtypeVal.comp hs'
  have hent : ∀ i j, Measurable fun z => (s (clsM 𝔐 h0 z)).val i j := fun i j =>
    measurable_pi_iff.1 (measurable_pi_iff.1 hval i) j
  have hcol : ∀ j, Measurable fun z => Sat18Cnt.col (s (clsM 𝔐 h0 z)) j := fun j =>
    (WithLp.measurable_toLp 2 _).comp (measurable_pi_iff.2 fun i => hent i j)
  have hlat : ∀ z, planarLatticeSet (Sat18Cnt.col (s (clsM 𝔐 h0 z)) 0)
      (Sat18Cnt.col (s (clsM 𝔐 h0 z)) 1) =
      planarLatticeSet (Sat18Cnt.col (matS 𝔐 h0 z) 0) (Sat18Cnt.col (matS 𝔐 h0 z) 1) := fun z => by
    have h2 := QuotientGroup.eq.1 (hsy (clsM 𝔐 h0 z)).symm
    have h3 := latSet_mul (matS 𝔐 h0 z) h2
    rwa [mul_inv_cancel_left] at h3
  have hT : ∀ z, ∃ P, IsTorus (𝔐.α (rep 𝔐 z : X)) (Sat18Cnt.col (s (clsM 𝔐 h0 z)) 0)
      (Sat18Cnt.col (s (clsM 𝔐 h0 z)) 1) P := fun z => by
    obtain ⟨P, hP⟩ := matS_spec 𝔐 h0 z
    exact ⟨P, IsTorus_congr hP (by rw [planarBasisDet_col]; exact one_ne_zero) (hlat z)⟩
  choose P hP using hT
  exact theorem_1_3_torus hP (fun z => by rw [planarBasisDet_col, abs_one]) (hcol 0) (hcol 1)
    (fun B z => by rw [hlat, hlat, latSet_smul]) ν hν z

omit h0

/-- **`μ_X` is *the* invariant probability measure on the space of tori with one marked point**
(tex 277–278): there is exactly one -/
theorem existsUnique_torus : ∃! ν : Measure 𝔐.Stratum,
    IsProbabilityMeasure ν ∧ ∀ h : SL(2, ℝ), MeasurePreserving (h • ·) ν ν := by
  obtain ⟨μ, hμ, -⟩ := hS.exists_masurVeechMeasure
  have this : IsProbabilityMeasure μ := hμ.2.1
  have hinv : SMulInvariantMeasure SL(2, ℝ) (unitAreaLocus A) μ := hμ.2.2.1
  have hp := 𝔐.measurable_proj
  have hP : IsProbabilityMeasure (μ.map 𝔐.proj) :=
    (Measure.isProbabilityMeasure_map_iff hp.aemeasurable).2 this
  have h1 : ∀ h : SL(2, ℝ), MeasurePreserving (h • ·) (μ.map 𝔐.proj) (μ.map 𝔐.proj) := fun h => by
    refine ⟨𝔐.measurable_const_smul_stratum h, ?_⟩
    have h2 : (h • ·) ∘ 𝔐.proj = 𝔐.proj ∘ (h • ·) := rfl
    have h3 : Measurable (h • · : unitAreaLocus A → unitAreaLocus A) :=
      (continuous_const_smul h).measurable
    rw [Measure.map_map (𝔐.measurable_const_smul_stratum h) hp, h2, ← Measure.map_map hp h3,
      (measurePreserving_smul h μ).map_eq]
  refine ⟨μ.map 𝔐.proj, ⟨hP, h1⟩, fun ν' hν' => ?_⟩
  have := hν'.1
  exact unique_of_transitive (measurable_act 𝔐) (transitive_stratum 𝔐) _ _ hν'.2 h1

end Stratum

end Sat19
end RationalBilliards
