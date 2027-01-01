/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import Mathlib.RingTheory.Complex
import PaperLib.Dynamics.HomogeneousTeichmullerRigidity.EskinMirzakhaniMohammadi
import TauCeti.Geometry.Manifold.Complex.Analytic

/-!
# The area of a translation surface

For a one-form `η` on a compact Riemann surface the area form `(i/2) η ∧ η̄` is a measure, `|h|² dA`
in every chart in which `η = h dw`.  This file is below the class of strata
(`Strata/AbelianStratum.lean`),
whose clause on the area uses it.

* `IsEnergy η ν`: `ν` is this measure; `exists_isEnergy`: it exists (the local expressions agree by
  the change of variables formula, "energy is conformally invariant in dimension two", tex 1679);
  `IsEnergy.unique`: there is only one, so nothing is chosen in the next definitions;
* `energyMeas α η`, `energy α η`: the measure and its total mass, for a translation surface;
* `flatArea α`: the total flat area of the surface, `energy α ω`.
-/

open MeasureTheory Set Filter Topology Metric Dynamics
open scoped ENNReal Manifold Real

namespace RationalBilliards
namespace Sat13

open TauCeti.RiemannSurface

section General

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [MeasurableSpace X]

/-- (D) `ν` is the measure `(i/2) η ∧ η̄`: in every chart it is `|h|² dA` for `η = h dw` -/
def IsEnergy (η : OneForm X) (ν : Measure X) : Prop :=
  ∀ c ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 X, ∀ s ⊆ c.source, MeasurableSet s →
    ν s = ∫⁻ w in c '' s, ‖η.coeff c w‖ₑ ^ 2

variable [IsManifold 𝓘(ℂ) 1 X] [BorelSpace X] (η : OneForm X)

/-- the measure of one chart -/
noncomputable def chartMeas (c : OpenPartialHomeomorph X ℂ) : Measure X :=
  Measure.map c.symm ((volume.restrict c.target).withDensity fun w => ‖η.coeff c w‖ₑ ^ 2)

omit [IsManifold 𝓘(ℂ) 1 X] [ChartedSpace ℂ X] in
lemma measurableSet_image (c : OpenPartialHomeomorph X ℂ) {s : Set X} (hs : s ⊆ c.source)
    (hm : MeasurableSet s) : MeasurableSet (c '' s) := by
  classical
  rw [c.image_eq_target_inter_inv_preimage hs]
  have h1 : Measurable (c.target.piecewise c.symm fun _ => c.symm 0) :=
    c.continuousOn_symm.measurable_piecewise continuousOn_const c.open_target.measurableSet
  have h2 : c.target ∩ c.symm ⁻¹' s =
      c.target ∩ (c.target.piecewise c.symm fun _ => c.symm 0) ⁻¹' s := by
    ext w
    simp only [mem_inter_iff, mem_preimage, and_congr_right_iff]
    intro hw
    rw [piecewise_eq_of_mem _ _ _ hw]
  rw [h2]
  exact c.open_target.measurableSet.inter (h1 hm)

omit [IsManifold 𝓘(ℂ) 1 X] in
lemma chartMeas_apply (c : OpenPartialHomeomorph X ℂ) {s : Set X} (hs : s ⊆ c.source)
    (hm : MeasurableSet s) : chartMeas η c s = ∫⁻ w in c '' s, ‖η.coeff c w‖ₑ ^ 2 := by
  have h1 : AEMeasurable c.symm (volume.restrict c.target) :=
    c.continuousOn_symm.aemeasurable c.open_target.measurableSet
  have h2 : c '' s = c.target ∩ c.symm ⁻¹' s := c.image_eq_target_inter_inv_preimage hs
  have h3 := measurableSet_image c hs hm
  have h4 : AEMeasurable c.symm
      ((volume.restrict c.target).withDensity fun w => ‖η.coeff c w‖ₑ ^ 2) :=
    h1.mono_ac (withDensity_absolutelyContinuous _ _)
  rw [chartMeas, Measure.map_apply_of_aemeasurable h4 hm]
  have h5 : ((volume.restrict c.target).withDensity fun w => ‖η.coeff c w‖ₑ ^ 2)
      (c.symm ⁻¹' s) = ((volume.restrict c.target).withDensity fun w => ‖η.coeff c w‖ₑ ^ 2)
        (c '' s) := by
    refine measure_congr ?_
    have h6 : ∀ᵐ w ∂((volume.restrict c.target).withDensity fun w => ‖η.coeff c w‖ₑ ^ 2),
        w ∈ c.target := (withDensity_absolutelyContinuous _ _).ae_le
          (ae_restrict_mem c.open_target.measurableSet)
    filter_upwards [h6] with w hw
    rw [h2]
    exact ⟨fun h => ⟨hw, h⟩, fun h => h.2⟩
  rw [h5, withDensity_apply _ h3, Measure.restrict_restrict h3, inter_eq_left.2]
  rw [h2]; exact inter_subset_left

/-- the determinant of a complex multiplication -/
lemma det_mul_complex (D : ℂ) :
    ((ContinuousLinearMap.toSpanSingleton ℂ D).restrictScalars ℝ : ℂ →L[ℝ] ℂ).det = ‖D‖ ^ 2 := by
  have h1 : (((ContinuousLinearMap.toSpanSingleton ℂ D).restrictScalars ℝ : ℂ →L[ℝ] ℂ) :
      ℂ →ₗ[ℝ] ℂ) = Algebra.lmul ℝ ℂ D := by
    refine LinearMap.ext fun w => ?_
    simp [mul_comm]
  rw [ContinuousLinearMap.det, h1, ← Algebra.norm_apply, Algebra.norm_complex_apply,
    Complex.normSq_eq_norm_sq]

omit [IsManifold 𝓘(ℂ) 1 X] in
/-- **conformal invariance**: two charts give the same measure (tex 1679) -/
theorem chart_change {c c' : OpenPartialHomeomorph X ℂ}
    (hc : c ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 X) (hc' : c' ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 X)
    {s : Set X} (hs : s ⊆ c.source) (hs' : s ⊆ c'.source) (hm : MeasurableSet s) :
    ∫⁻ w in c' '' s, ‖η.coeff c' w‖ₑ ^ 2 = ∫⁻ w in c '' s, ‖η.coeff c w‖ₑ ^ 2 := by
  have h1 : c' '' s = (fun w => c' (c.symm w)) '' (c '' s) := by
    rw [image_image]
    exact image_congr fun y hy => by rw [c.left_inv (hs hy)]
  have h2 : InjOn (fun w => c' (c.symm w)) (c '' s) := by
    rintro _ ⟨y, hy, rfl⟩ _ ⟨z, hz, rfl⟩ h
    simp only [c.left_inv (hs hy), c.left_inv (hs hz)] at h
    rw [c'.injOn (hs' hy) (hs' hz) h]
  have h3 : ∀ w ∈ c '' s, HasDerivAt (fun w => c' (c.symm w)) (deriv (c' ∘ c.symm) w) w := by
    rintro _ ⟨y, hy, rfl⟩
    exact (TauCeti.analyticAt_symm_trans hc hc' (hs hy) (hs' hy)).differentiableAt.hasDerivAt
  rw [h1, lintegral_image_eq_lintegral_abs_det_fderiv_mul volume (measurableSet_image c hs hm)
    (fun w hw => ((h3 w hw).hasFDerivAt.restrictScalars ℝ).hasFDerivWithinAt) h2]
  refine setLIntegral_congr_fun (measurableSet_image c hs hm) ?_
  rintro _ ⟨y, hy, rfl⟩
  dsimp only
  rw [det_mul_complex, abs_of_nonneg (sq_nonneg _), c.left_inv (hs hy),
    OneForm.coeff_eq_coeff_mul_deriv η hc' hc (hs' hy) (hs hy), eNorm_mul, mul_pow, mul_comm,
    ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

/-- a countable disjoint measurable cover by chart domains -/
lemma exists_chart_cover [CompactSpace X] [Nonempty X] : ∃ (c : ℕ → OpenPartialHomeomorph X ℂ)
    (D : ℕ → Set X), (∀ n, c n ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 X) ∧ (∀ n, D n ⊆ (c n).source) ∧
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
    fun n => IsManifold.chart_mem_maximalAtlas _, fun n => disjointed_subset _ n,
    fun n => MeasurableSet.disjointed (fun n => (chartAt ℂ (f n)).open_source.measurableSet) n,
    disjoint_disjointed _, ?_⟩
  rw [iUnion_disjointed]
  simpa using ht

/-- **the energy measure exists** -/
theorem exists_isEnergy [CompactSpace X] [Nonempty X] : ∃ ν : Measure X, IsEnergy η ν := by
  obtain ⟨c, D, hc, hDs, hDm, hDd, hDu⟩ := exists_chart_cover (X := X)
  refine ⟨Measure.sum fun n => (chartMeas η (c n)).restrict (D n), fun c' hc' s hs hm => ?_⟩
  rw [Measure.sum_apply _ hm]
  have h1 : ∀ n, (chartMeas η (c n)).restrict (D n) s = chartMeas η c' (s ∩ D n) := fun n => by
    rw [Measure.restrict_apply hm, chartMeas_apply η (c n) (inter_subset_right.trans (hDs n))
      (hm.inter (hDm n)), chartMeas_apply η c' (inter_subset_left.trans hs) (hm.inter (hDm n)),
      chart_change η hc' (hc n) (inter_subset_left.trans hs) (inter_subset_right.trans (hDs n))
        (hm.inter (hDm n))]
  simp_rw [h1]
  rw [← measure_iUnion (fun i j hij => ((hDd hij).mono inter_subset_right inter_subset_right))
    (fun n => hm.inter (hDm n)), ← inter_iUnion, hDu, inter_univ, chartMeas_apply η c' hs hm]

variable {η}

/-- there is only one energy measure -/
theorem IsEnergy.unique [CompactSpace X] [Nonempty X] {ν ν' : Measure X} (h : IsEnergy η ν)
    (h' : IsEnergy η ν') : ν = ν' := by
  obtain ⟨c, D, hc, hDs, hDm, hDd, hDu⟩ := exists_chart_cover (X := X)
  refine Measure.ext fun s hm => ?_
  have h1 : ∀ ν : Measure X, ν s = ∑' n, ν (s ∩ D n) := fun ν => by
    rw [← measure_iUnion (fun i j hij => ((hDd hij).mono inter_subset_right inter_subset_right))
      (fun n => hm.inter (hDm n)), ← inter_iUnion, hDu, inter_univ]
  rw [h1 ν, h1 ν']
  refine tsum_congr fun n => ?_
  rw [h _ (hc n) _ (inter_subset_right.trans (hDs n)) (hm.inter (hDm n)),
    h' _ (hc n) _ (inter_subset_right.trans (hDs n)) (hm.inter (hDm n))]

omit [IsManifold 𝓘(ℂ) 1 X] in
/-- the energy in a disk of a chart -/
theorem IsEnergy.on_disk {ν : Measure X} (h : IsEnergy η ν) {c : OpenPartialHomeomorph X ℂ}
    (hc : c ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 X) {R : ℝ} (hR : ball 0 R ⊆ c.target) :
    ν (c.symm '' ball 0 R) = ∫⁻ w in ball (0 : ℂ) R, ‖η.coeff c w‖ₑ ^ 2 := by
  have h1 : c.symm '' ball 0 R ⊆ c.source := by
    rintro _ ⟨w, hw, rfl⟩; exact c.map_target (hR hw)
  have h2 : c '' (c.symm '' ball 0 R) = ball 0 R := by
    rw [image_image]
    refine (image_congr fun w hw => c.right_inv (hR hw)).trans (image_id' _)
  rw [h c hc _ h1 (c.symm.isOpen_image_of_subset_source isOpen_ball hR).measurableSet, h2]

omit [IsManifold 𝓘(ℂ) 1 X] [BorelSpace X] in
/-- the energy measure of a multiple of a form -/
theorem IsEnergy.const_smul {ν : Measure X} (h : IsEnergy η ν) (a : ℂ) :
    IsEnergy (a • η) ((‖a‖ₑ ^ 2) • ν) := fun c hc s hs hm => by
  rw [smul_apply, h c hc s hs hm, smul_eq_mul,
    ← lintegral_const_mul' _ _ (by simp)]
  refine lintegral_congr fun w => ?_
  rw [OneForm.coeff_const_smul, Pi.smul_apply, smul_eq_mul, eNorm_mul, mul_pow]

end General

/-! ## Translation surfaces -/

section Surface

variable {S₀ : Type} [TopologicalSpace S₀] [T2Space S₀] [CompactSpace S₀] [ConnectedSpace S₀]
  [bc : ChartedSpace ℂ S₀] [IsManifold 𝓘(ℝ, ℂ) ((⊤ : ℕ∞) : WithTop ℕ∞) S₀] {m : ℕ}
  {p₀ : Fin m → S₀} {κ : Fin m → ℕ}

/-- (D) the area form `(i/2) η ∧ η̄` of a one-form on the Riemann surface of `α`, as a measure -/
noncomputable def energyMeas (α : TranslationStructure S₀ p₀ κ)
    (η : @OneForm S₀ _ α.complexCharts) : @Measure S₀ (borel S₀) :=
  (@exists_isEnergy S₀ _ α.complexCharts (borel S₀) α.isRiemannSurface
    (@BorelSpace.mk S₀ _ (borel S₀) rfl) η _ _).choose

theorem energyMeas_spec (α : TranslationStructure S₀ p₀ κ) (η : @OneForm S₀ _ α.complexCharts) :
    @IsEnergy S₀ _ α.complexCharts (borel S₀) η (energyMeas α η) :=
  (@exists_isEnergy S₀ _ α.complexCharts (borel S₀) α.isRiemannSurface
    (@BorelSpace.mk S₀ _ (borel S₀) rfl) η _ _).choose_spec

/-- (D) **the energy** `(i/2) ∫ η ∧ η̄` of a one-form; for `η = ω` it is the flat area of the
surface -/
noncomputable def energy (α : TranslationStructure S₀ p₀ κ)
    (η : @OneForm S₀ _ α.complexCharts) : ℝ≥0∞ := energyMeas α η univ

/-- the energy of a multiple of a form -/
theorem energy_smul (α : TranslationStructure S₀ p₀ κ) (a : ℂ)
    (η : @OneForm S₀ _ α.complexCharts) : energy α (a • η) = ‖a‖ₑ ^ 2 * energy α η := by
  have h1 := @IsEnergy.const_smul S₀ _ α.complexCharts (borel S₀) η _ (energyMeas_spec α η) a
  have h2 := @IsEnergy.unique S₀ _ α.complexCharts (borel S₀) α.isRiemannSurface
    (@BorelSpace.mk S₀ _ (borel S₀) rfl) _ _ _ _ _ (energyMeas_spec α (a • η)) h1
  rw [energy, h2]; rfl

/-- (D) **the flat area of a translation surface**: the total mass of `(i/2) ω ∧ ω̄`, that is, of
the Lebesgue measure `dA` in the charts in which `ω = dw` (tex 753–757, 776: "Unit area") -/
noncomputable def flatArea (α : TranslationStructure S₀ p₀ κ) : ℝ≥0∞ := energy α α.ω

end Surface

end Sat13
end RationalBilliards
