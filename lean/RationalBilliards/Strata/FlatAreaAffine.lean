/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Strata.Moduli

/-!
# The flat area under affine homeomorphisms

`energy_homeo`: a homeomorphism of compact Riemann surfaces, `C¹` off finitely many points, whose
derivative carries the area form of `η'` to `c` times that of `η` multiplies the energy by `c`.
Hence an affine homeomorphism with linear part `B` multiplies the flat area by `|det B|`
(`flatArea_affine`), as the actions of `SL(2, ℝ)` and of the scalars in the class of strata
require.
-/

open MeasureTheory Set Filter Topology Metric Dynamics
open scoped ENNReal Manifold Real MatrixGroups

namespace RationalBilliards
namespace Sat13

open TauCeti.RiemannSurface

section General

variable {X Y : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [MeasurableSpace X] [BorelSpace X]
  [IsManifold 𝓘(ℂ) 1 X] [CompactSpace X] [Nonempty X]
  [TopologicalSpace Y] [ChartedSpace ℂ Y] [MeasurableSpace Y] [BorelSpace Y]
  [IsManifold 𝓘(ℂ) 1 Y] [CompactSpace Y] [Nonempty Y]

omit [IsManifold 𝓘(ℂ) 1 X] in
/-- a countable disjoint measurable cover by domains of charts of the atlas -/
lemma exists_atlas_cover : ∃ (c : ℕ → OpenPartialHomeomorph X ℂ)
    (D : ℕ → Set X), (∀ n, c n ∈ atlas ℂ X) ∧ (∀ n, D n ⊆ (c n).source) ∧
      (∀ n, MeasurableSet (D n)) ∧ Pairwise (Function.onFun Disjoint D) ∧ ⋃ n, D n = univ := by
  obtain ⟨t, htc, ht⟩ := countable_cover_nhds_of_sigmaCompact (X := X)
    (f := fun x => (chartAt ℂ x).source) fun x =>
      (chartAt ℂ x).open_source.mem_nhds (mem_chart_source ℂ x)
  have htne : t.Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty] at h
    rw [h] at ht
    simp only [mem_empty_iff_false, iUnion_false, iUnion_empty] at ht
    exact empty_ne_univ ht
  obtain ⟨f, rfl⟩ := htc.exists_eq_range htne
  refine ⟨fun n => chartAt ℂ (f n), disjointed fun n => (chartAt ℂ (f n)).source,
    fun n => chart_mem_atlas _ _, fun n => disjointed_subset _ n,
    fun n => MeasurableSet.disjointed (fun n => (chartAt ℂ (f n)).open_source.measurableSet) n,
    disjoint_disjointed _, ?_⟩
  rw [iUnion_disjointed]
  simpa using ht

omit [CompactSpace X] [Nonempty X] in
/-- points have energy zero -/
lemma IsEnergy.singleton {η : OneForm X} {ν : Measure X} (h : IsEnergy η ν) [T1Space X] (x : X) :
    ν {x} = 0 := by
  have h1 := h (chartAt ℂ x) (IsManifold.chart_mem_maximalAtlas x) {x}
    (singleton_subset_iff.2 (mem_chart_source ℂ x)) (measurableSet_singleton x)
  rw [h1, image_singleton]
  exact setLIntegral_measure_zero _ _ (measure_singleton _)

omit [CompactSpace X] [Nonempty X] in
lemma IsEnergy.finite {η : OneForm X} {ν : Measure X} (h : IsEnergy η ν) [T1Space X] {F : Set X}
    (hF : F.Finite) : ν F = 0 := by
  rw [← biUnion_of_singleton F, measure_biUnion_null_iff hF.countable]
  exact fun x _ => h.singleton x

/-- **Change of variables for the energy.** -/
theorem energy_homeo [T1Space X] [T1Space Y] {η : OneForm X} {η' : OneForm Y} {ν : Measure X}
    {ν' : Measure Y} (h : IsEnergy η ν) (h' : IsEnergy η' ν') (f : X ≃ₜ Y) {F : Set X}
    (hF : F.Finite) {c : ℝ} (hc : 0 ≤ c)
    (hD : ∀ z ∈ atlas ℂ X, ∀ w ∈ atlas ℂ Y, ∀ u ∈ z.target, z.symm u ∉ F →
      f (z.symm u) ∈ w.source → ∃ D : ℂ →L[ℝ] ℂ, HasFDerivAt (fun u => w (f (z.symm u))) D u ∧
        |D.det| * ‖η'.coeff w (w (f (z.symm u)))‖ ^ 2 = c * ‖η.coeff z u‖ ^ 2) :
    ν' univ = ENNReal.ofReal c * ν univ := by
  classical
  obtain ⟨z, D, hz, hDs, hDm, hDd, hDu⟩ := exists_atlas_cover (X := X)
  obtain ⟨w, C, hw, hCs, hCm, hCd, hCu⟩ := exists_atlas_cover (X := Y)
  -- one piece
  have hpiece : ∀ n k, ∀ s ⊆ D n ∩ f ⁻¹' C k, s ⊆ Fᶜ → MeasurableSet s →
      ν' (f '' s) = ENNReal.ofReal c * ν s := by
    intro n k s hs hsF hm
    have hsz : s ⊆ (z n).source := fun x hx => hDs n (hs hx).1
    have hsw : ∀ x ∈ s, f x ∈ (w k).source := fun x hx => hCs k (hs hx).2
    have hsub : f '' s ⊆ (w k).source := by rintro _ ⟨x, hx, rfl⟩; exact hsw x hx
    have hfm : MeasurableSet (f '' s) := f.toMeasurableEquiv.measurableSet_image.2 hm
    rw [h' (w k) (IsManifold.subset_maximalAtlas (hw k)) _ hsub hfm,
      h (z n) (IsManifold.subset_maximalAtlas (hz n)) _ hsz hm]
    let G : ℂ → ℂ := fun u => w k (f ((z n).symm u))
    have h1 : w k '' (f '' s) = G '' (z n '' s) := by
      rw [image_image, image_image]
      exact image_congr fun y hy => by simp only [G]; rw [(z n).left_inv (hsz hy)]
    have h2 : InjOn G (z n '' s) := by
      rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ e
      simp only [G, (z n).left_inv (hsz hx), (z n).left_inv (hsz hy)] at e
      rw [f.injective ((w k).injOn (hsw x hx) (hsw y hy) e)]
    have h3 : ∀ u ∈ z n '' s, ∃ D : ℂ →L[ℝ] ℂ, HasFDerivAt G D u ∧
        |D.det| * ‖η'.coeff (w k) (G u)‖ ^ 2 = c * ‖η.coeff (z n) u‖ ^ 2 := by
      rintro _ ⟨x, hx, rfl⟩
      have e := (z n).left_inv (hsz hx)
      exact hD (z n) (hz n) (w k) (hw k) _ ((z n).map_source (hsz hx)) (by rw [e]; exact hsF hx)
        (by rw [e]; exact hsw x hx)
    let G' : ℂ → ℂ →L[ℝ] ℂ := fun u => if hu : u ∈ z n '' s then (h3 u hu).choose else 0
    have h4 : ∀ u ∈ z n '' s, HasFDerivAt G (G' u) u ∧
        |(G' u).det| * ‖η'.coeff (w k) (G u)‖ ^ 2 = c * ‖η.coeff (z n) u‖ ^ 2 := fun u hu => by
      simp only [G', dite_eq_left hu]; exact (h3 u hu).choose_spec
    rw [h1, lintegral_image_eq_lintegral_abs_det_fderiv_mul volume
        (measurableSet_image (z n) hsz hm)
      (fun u hu => (h4 u hu).1.hasFDerivWithinAt) h2,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_congr_fun (measurableSet_image (z n) hsz hm) fun u hu => ?_
    have e := congrArg ENNReal.ofReal (h4 u hu).2
    rw [ENNReal.ofReal_mul (abs_nonneg _), ENNReal.ofReal_mul hc,
      ENNReal.ofReal_pow (norm_nonneg _), ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm,
      ofReal_norm] at e
    exact e
  -- all pieces
  let P : ℕ × ℕ → Set X := fun i => Fᶜ ∩ (D i.1 ∩ f ⁻¹' C i.2)
  have hPm : ∀ i, MeasurableSet (P i) := fun i =>
    hF.measurableSet.compl.inter ((hDm i.1).inter (f.continuous.measurable (hCm i.2)))
  have hPd : Pairwise (Function.onFun Disjoint P) := by
    rintro ⟨n, k⟩ ⟨n', k'⟩ hne
    rw [Function.onFun, disjoint_left]
    rintro x ⟨-, hx1, hx2⟩ ⟨-, hy1, hy2⟩
    by_cases e : n = n'
    · subst e
      have : k ≠ k' := fun e => hne (by rw [e])
      exact disjoint_left.1 (hCd this) hx2 hy2
    · exact disjoint_left.1 (hDd e) hx1 hy1
  have hPu : ⋃ i, P i = Fᶜ := by
    ext x
    simp only [P, mem_iUnion, mem_inter_iff, mem_preimage, Prod.exists]
    refine ⟨fun ⟨_, _, hx, _⟩ => hx, fun hx => ?_⟩
    obtain ⟨n, hn⟩ := mem_iUnion.1 (hDu.symm ▸ mem_univ x : x ∈ ⋃ n, D n)
    obtain ⟨k, hk⟩ := mem_iUnion.1 (hCu.symm ▸ mem_univ (f x) : f x ∈ ⋃ n, C n)
    exact ⟨n, k, hx, hn, hk⟩
  have e1 : ν univ = ∑' i, ν (P i) := by
    rw [← measure_iUnion hPd hPm, hPu]
    refine le_antisymm ?_ (measure_mono (subset_univ _))
    calc ν univ = ν (F ∪ Fᶜ) := by rw [union_compl_self]
      _ ≤ ν F + ν Fᶜ := measure_union_le _ _
      _ = ν Fᶜ := by rw [h.finite hF, zero_add]
  have e2 : ν' univ = ∑' i, ν' (f '' P i) := by
    rw [← measure_iUnion (fun i j hij => (disjoint_image_iff f.injective).2 (hPd hij))
      (fun i => f.toMeasurableEquiv.measurableSet_image.2 (hPm i)), ← image_iUnion, hPu]
    refine le_antisymm ?_ (measure_mono (subset_univ _))
    calc ν' univ = ν' (f '' F ∪ f '' Fᶜ) := by
          rw [← image_union, union_compl_self, image_univ, f.surjective.range_eq]
      _ ≤ ν' (f '' F) + ν' (f '' Fᶜ) := measure_union_le _ _
      _ = ν' (f '' Fᶜ) := by rw [h'.finite (hF.image f), zero_add]
  rw [e1, e2, ← ENNReal.tsum_mul_left]
  exact tsum_congr fun i => hpiece i.1 i.2 _ inter_subset_right inter_subset_left (hPm i)

end General

/-! ## Translation surfaces -/

section Surface

variable {S₀ : Type} [TopologicalSpace S₀] [T2Space S₀] [CompactSpace S₀] [ConnectedSpace S₀]
  [ChartedSpace ℂ S₀] [IsManifold 𝓘(ℝ, ℂ) ((⊤ : ℕ∞) : WithTop ℕ∞) S₀] {m : ℕ}
  {p₀ : Fin m → S₀} {κ : Fin m → ℕ}

open Cx

instance (α : TranslationStructure S₀ p₀ κ) : MeasurableSpace (Cx α) := borel S₀
instance (α : TranslationStructure S₀ p₀ κ) : BorelSpace (Cx α) :=
  @BorelSpace.mk S₀ _ (borel S₀) rfl
instance (α : TranslationStructure S₀ p₀ κ) : T2Space (Cx α) := inferInstanceAs (T2Space S₀)
instance (α : TranslationStructure S₀ p₀ κ) : T1Space (Cx α) := inferInstanceAs (T1Space S₀)
instance (α : TranslationStructure S₀ p₀ κ) : Nonempty (Cx α) := inferInstanceAs (Nonempty S₀)

/-- the real matrix `B` as a map of `ℂ = ℝ²` -/
noncomputable def matC (B : Matrix (Fin 2) (Fin 2) ℝ) : ℂ →L[ℝ] ℂ :=
  LinearMap.toContinuousLinearMap (Matrix.toLin Complex.basisOneI Complex.basisOneI B)

lemma matC_det (B : Matrix (Fin 2) (Fin 2) ℝ) : (matC B).det = B.det := by
  rw [ContinuousLinearMap.det, matC, LinearMap.coe_toContinuousLinearMap, LinearMap.det_toLin]

lemma matC_apply (B : Matrix (Fin 2) (Fin 2) ℝ) {v w : ℂ}
    (h : ![w.re, w.im] = B.mulVec ![v.re, v.im]) : matC B v = w := by
  have e0 := congrFun h 0
  have e1 := congrFun h 1
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one] at e0 e1
  rw [matC, LinearMap.coe_toContinuousLinearMap', Matrix.toLin_apply]
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Complex.coe_basisOneI,
    Complex.coe_basisOneI_repr, Matrix.cons_val_zero, Matrix.cons_val_one]
  apply Complex.ext <;> simp [e0, e1]

/-- **An affine homeomorphism with linear part `B` multiplies the flat area by `|det B|`.** -/
theorem flatArea_affine {α β : TranslationStructure S₀ p₀ κ} {B : Matrix (Fin 2) (Fin 2) ℝ}
    {f : S₀ ≃ₜ S₀} (hf : IsAffineHomeo α β B f) :
    flatArea β = ENNReal.ofReal |B.det| * flatArea α := by
  have h1 : IsEnergy (X := Cx α) (om α) (energyMeas (S₀ := S₀) α α.ω) := energyMeas_spec α α.ω
  have h2 : IsEnergy (X := Cx β) (om β) (energyMeas (S₀ := S₀) β β.ω) :=
    energyMeas_spec β β.ω
  refine energy_homeo (X := Cx α) (Y := Cx β) h1 h2 f (finite_range p₀) (abs_nonneg _) ?_
  intro z hz w hw u hu hp hfu
  change Zs α z u ∉ range p₀ at hp
  have hd1 := ((contMDiffAt_Zs hz hu).mdifferentiableAt one_ne_zero).hasMFDerivAt
  have hd2 := ((contMDiffAt_Z hw (y := f (Zs α z u)) hfu).mdifferentiableAt
    one_ne_zero).hasMFDerivAt
  have hd3 := HasMFDerivAt.comp u
    (HasMFDerivAt.comp (Zs α z u) hd2 (hf.mdifferentiableAt hp).hasMFDerivAt) hd1
  let D : ℂ →L[ℝ] ℂ := ((mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (Z β w) (f (Zs α z u))).comp
    (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f (Zs α z u))).comp (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (Zs α z) u)
  refine ⟨D, hd3.hasFDerivAt, ?_⟩
  set b : ℂ := (om β).coeff w (Z β w (f (Zs α z u))) with hb
  set a : ℂ := (om α).coeff z u with ha
  have key : ∀ v : ℂ, b * D v = matC B (a * v) := by
    intro v
    let v' : ℂ := (show ℂ →L[ℝ] ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (Zs α z) u) v
    have e1 : ![_, _] = B.mulVec ![_, _] := hf.form (Zs α z u) hp v'
    have e2 := matC_apply B e1
    rw [cov_coeff hz (Zs_mem hu), mfderiv_Z_Zs hz hu, Z_Zs hu] at e2
    rw [ha, e2]
    exact (cov_coeff hw hfu _).symm
  have hdet : ‖b‖ ^ 2 * D.det = B.det * ‖a‖ ^ 2 := by
    have e3 : ((ContinuousLinearMap.toSpanSingleton ℂ b).restrictScalars ℝ : ℂ →L[ℝ] ℂ).comp D =
        (matC B).comp ((ContinuousLinearMap.toSpanSingleton ℂ a).restrictScalars ℝ) :=
      ContinuousLinearMap.ext fun v => by
        have := key v
        simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars',
          ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]
        rw [mul_comm, this, mul_comm v a]
    have e4 := congrArg ContinuousLinearMap.det e3
    simp only [ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_comp,
      LinearMap.det_comp] at e4
    have e5 := det_mul_complex b
    have e6 := det_mul_complex a
    have e7 := matC_det B
    simp only [ContinuousLinearMap.det] at e5 e6 e7
    rw [e5, e6, e7] at e4
    exact e4
  have h3 := congrArg abs hdet
  rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg ‖b‖), abs_of_nonneg (sq_nonneg ‖a‖)] at h3
  rw [mul_comm]
  exact h3

/-- marked equivalent translation structures have the same flat area -/
theorem flatArea_markedDiffeo {α β : TranslationStructure S₀ p₀ κ} (h : α.IsMarkedDiffeoEquiv β) :
    flatArea β = flatArea α := by
  obtain ⟨f, hf⟩ := IsAffineHomeo.of_markedDiffeo h
  simpa using flatArea_affine hf

/-- a linear deformation by `B` on the same surface multiplies the flat area by `|det B|` -/
theorem flatArea_deformed {α β : TranslationStructure S₀ p₀ κ} {B : Matrix (Fin 2) (Fin 2) ℝ}
    (h : α.IsLinearlyDeformedBy B β) : flatArea β = ENNReal.ofReal |B.det| * flatArea α :=
  flatArea_affine (IsAffineHomeo.of_isLinearlyDeformedBy h)

end Surface

/-! ## The surfaces of a stratum -/

section Model

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type*} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] (𝔐 : SurfaceModel g κ A)

/-- the clause on the area: `A` is the flat area -/
theorem flatArea_eq (x : X) : flatArea (𝔐.α x) = ENNReal.ofReal (A x) :=
  𝔐.spec.2.2.2.2.2.2 x

/-- the surfaces of the unit area locus have flat area one (tex 776) -/
theorem flatArea_unit (x : unitAreaLocus A) : flatArea (𝔐.α x) = 1 := by
  have h : A x = 1 := x.2
  rw [flatArea_eq, h, ENNReal.ofReal_one]

end Model

end Sat13
end RationalBilliards
