/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Strata.C26_LebesgueMeasure

/-!
# Construction of a stratum, 27: the Masur–Veech measure from finite volume

Paper v14, tex 772–790.  `X` is an integral period manifold with area `A`, `μ` its Lebesgue measure
(`Sat20.IsLeb`).

* **`exists_masurVeech`**: if the volume `μ {A ≤ 1}` is finite, the cone measure of `μ` on the
  surfaces of area one, normalized, is an affine invariant probability measure of full support: the
  field `exists_masurVeechMeasure` of the class of strata.

So of the theorem of Masur and Veech (H. Masur, *Interval exchange transformations and measured
foliations*; W. Veech, *Gauss measures for transformations on the space of interval exchange maps*,
Ann. of Math. 115 (1982)) only the finiteness of the volume is used.

No `sorry`, no axiom.
-/

open Set Filter Topology MeasureTheory
open scoped MatrixGroups ENNReal Pointwise

namespace RationalBilliards
namespace Sat20

open Dynamics Sat19Com

variable {d : ℕ} {X : Type} [TopologicalSpace X] [SecondCountableTopology X] [MeasurableSpace X]
  [BorelSpace X] [ChartedSpace (PeriodSpace d) X] [MulAction SL(2, ℝ) X]
  [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ} {μ : Measure X}

/-- (D) **the volume is finite** (Masur; Veech, Ann. of Math. 115 (1982)): the Lebesgue measure of
the period charts of the set of the points of area at most one -/
def FiniteVolume (d : ℕ) [ChartedSpace (PeriodSpace d) X] (A : X → ℝ) : Prop :=
  ∃ μ : Measure X, IsLeb d μ ∧ μ {x | A x ≤ 1} < ∞

omit [TopologicalSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace d) X] [MulAction SL(2, ℝ) X] in
lemma truncated_one (hA : ∀ x : X, 0 < A x)
    (hs : ∀ (r : {r : ℝ // 0 < r}) (x : X), A (r • x) = (r : ℝ) ^ 2 * A x) :
    truncatedCone A 1 univ = {x | A x ≤ 1} := by
  ext x
  rw [mem_truncatedCone_iff]
  constructor
  · rintro ⟨r, hr, y, -, rfl⟩
    have hy : A y = 1 := y.2
    have hr0 := r.2
    change A (r • (y : X)) ≤ 1
    rw [hs, hy, mul_one]
    nlinarith
  · intro hx
    have hx' : A x ≤ 1 := hx
    have h0 : 0 < Real.sqrt (A x) := Real.sqrt_pos.2 (hA x)
    let r : {r : ℝ // 0 < r} := ⟨Real.sqrt (A x), h0⟩
    refine ⟨r, Real.sqrt_le_one.2 hx', ⟨r⁻¹ • x, ?_⟩, mem_univ _, by simp⟩
    change A (r⁻¹ • x) = 1
    rw [hs]
    change (Real.sqrt (A x))⁻¹ ^ 2 * A x = 1
    rw [inv_pow, Real.sq_sqrt (hA x).le, inv_mul_cancel₀ (hA x).ne']

omit [SecondCountableTopology X] [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] in
/-- a chart carries the measure to Lebesgue measure -/
lemma IsLeb.map_chart (hμ : IsLeb d μ) {e : OpenPartialHomeomorph X (PeriodSpace d)}
    (he : e ∈ atlas (PeriodSpace d) X) :
    Measure.map e (μ.restrict e.source) = volume.restrict (e '' e.source) := by
  have hsm := e.open_source.measurableSet
  refine Measure.ext fun S hS => ?_
  rw [Measure.map_apply_of_aemeasurable (e.continuousOn.aemeasurable hsm) hS,
    Measure.restrict_apply' hsm, Measure.restrict_apply hS]
  have h1 : MeasurableSet (e ⁻¹' S ∩ e.source) := by
    have h2 := hsm.subtype_image
      ((continuousOn_iff_continuous_restrict.1 e.continuousOn).measurable hS)
    convert h2 using 1
    ext x
    constructor
    · rintro ⟨h3, h4⟩; exact ⟨⟨x, h4⟩, h3, rfl⟩
    · rintro ⟨⟨y, h4⟩, h3, rfl⟩; exact ⟨h3, h4⟩
  rw [hμ e he _ h1 inter_subset_right]
  congr 1
  ext z
  constructor
  · rintro ⟨x, ⟨h2, h3⟩, rfl⟩; exact ⟨h2, x, h3, rfl⟩
  · rintro ⟨h2, x, h3, rfl⟩; exact ⟨x, ⟨h2, h3⟩, rfl⟩

omit [SecondCountableTopology X] [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] in
/-- a measure on the complexification of the whole space that is carried to Lebesgue measure -/
lemma exists_haar_top (d : ℕ) : ∃ m : Measure (complexifiedSubspace (⊤ : Submodule ℝ (Fin d → ℝ))),
    m.IsAddHaarMeasure ∧ Measure.map Subtype.val m = (volume : Measure (PeriodSpace d)) := by
  have h0 : complexifiedSubspace (⊤ : Submodule ℝ (Fin d → ℝ)) = ⊤ := by
    ext z; simp
  let e : complexifiedSubspace (⊤ : Submodule ℝ (Fin d → ℝ)) ≃L[ℝ] PeriodSpace d :=
    (LinearEquiv.ofTop _ h0).toContinuousLinearEquiv
  refine ⟨Measure.map e.symm volume, e.symm.isAddHaarMeasure_map _, ?_⟩
  rw [Measure.map_map measurable_subtypeVal e.symm.continuous.measurable]
  have h1 : (Subtype.val ∘ e.symm : PeriodSpace d → PeriodSpace d) = id := by
    funext z; exact e.apply_symm_apply z
  rw [h1, Measure.map_id]

/-- **the Masur–Veech measure**: if the volume is finite, there is an affine invariant probability
measure of full support on the surfaces of area one; its cone measure is Lebesgue measure in the
period charts, up to a constant -/
theorem exists_masurVeech (hd : 1 ≤ d) [Nonempty X] [hP : IsIntegralPeriodManifold d X A]
    (hμ : IsLeb d μ) (hfin : μ {x | A x ≤ 1} < ∞) :
    ∃ ν : Measure (unitAreaLocus A), IsAffineInvariantMeasure d A ν ∧ ν.support = univ ∧
      μ = μ {x | A x ≤ 1} • homogeneousConeMeasure A d ν := by
  have hQ : IsQuadraticConeScaling A := hP.isQuadraticConeScaling
  have hc1 : ContinuousSMul SL(2, ℝ) X := hP.continuousSMul_sl2
  have hc2 : ContinuousSMul {r : ℝ // 0 < r} X := hQ.continuousSMul
  have hcomm : SMulCommClass SL(2, ℝ) {r : ℝ // 0 < r} X := ⟨hP.smul_comm_posReal⟩
  have hT := truncated_one hQ.area_pos hQ.area_smul
  obtain ⟨x₀⟩ := ‹Nonempty X›
  -- the mass of the cone
  have hZ0 : μ (truncatedCone A 1 univ) ≠ 0 := by
    rw [hT]
    have h1 : IsOpen {x : X | A x < 1} := isOpen_lt hQ.continuous_area continuous_const
    refine ((hμ.pos h1 ?_).trans_le (measure_mono fun x (hx : A x < 1) =>
      (hx.le : A x ≤ 1))).ne'
    obtain ⟨y, h2⟩ : ∃ y : X, A y = 1 := ⟨_, inv_sqrt_smul_mem_unitAreaLocus A x₀⟩
    refine ⟨(⟨1 / 2, by norm_num⟩ : {r : ℝ // 0 < r}) • y, ?_⟩
    change A _ < 1
    rw [hQ.area_smul, h2]; norm_num
  have hZt : μ (truncatedCone A 1 univ) ≠ ∞ := by rw [hT]; exact hfin.ne
  set Z := μ (truncatedCone A 1 univ) with hZ
  set ν := recoveredUnitAreaMeasure A μ with hν
  have hprob : IsProbabilityMeasure ν := isProbabilityMeasure_recoveredUnitAreaMeasure A μ hZ0 hZt
  have hcone : μ = Z • homogeneousConeMeasure A d ν :=
    eq_smul_homogeneousConeMeasure_of_homogeneous A hd μ (fun c E hE => hμ.smul_pos hP c hE)
      hZ0 hZt
  have hcone' : homogeneousConeMeasure A d ν = Z⁻¹ • μ := by
    conv_rhs => rw [hcone]
    rw [smul_smul, ENNReal.inv_mul_cancel hZ0 hZt, one_smul]
  have hZi : Z⁻¹ ≠ 0 := ENNReal.inv_ne_zero.2 hZt
  have hZi' : Z⁻¹ ≠ ∞ := ENNReal.inv_ne_top.2 hZ0
  -- the support
  have hsupp : ν.support = univ := by
    have h1 : (homogeneousConeMeasure A d ν).support = univ := by
      refine eq_univ_of_forall fun x => (Measure.mem_support_iff_forall x).2 fun U hU => ?_
      obtain ⟨V, hVU, hV, hxV⟩ := _root_.mem_nhds_iff.1 hU
      rw [hcone', Measure.smul_apply, smul_eq_mul]
      exact ENNReal.mul_pos hZi ((hμ.pos hV ⟨x, hxV⟩).trans_le (measure_mono hVU)).ne'
    rw [support_homogeneousConeMeasure A hd] at h1
    refine eq_univ_of_forall fun y => ?_
    obtain ⟨⟨r, z⟩, ⟨-, hz⟩, h2⟩ := h1.ge (mem_univ (y : X))
    have h3 : radialConeHomeomorph A (r, z) = radialConeHomeomorph A (1, y) := by
      refine h2.trans ?_
      change (y : X) = (1 : {r : ℝ // 0 < r}) • (y : X)
      rw [one_smul]
    have h4 := (radialConeHomeomorph A).injective h3
    rw [← (Prod.mk.inj h4).2]; exact hz
  obtain ⟨m, hm, hmv⟩ := exists_haar_top d
  have hne : Nonempty X := ⟨x₀⟩
  refine ⟨ν, ⟨inferInstance, hprob, ?_, ?_, d, hd, le_rfl, fun x _ => ?_⟩, hsupp, ?_⟩
  · refine (smulInvariantMeasure_homogeneousConeMeasure_iff A hd hP.area_sl2_invariant ν).2 ⟨?_⟩
    intro g s hs
    have h1 := congrArg (fun m : Measure X => m s) (hμ.smul_sl hP g)
    simp only [Measure.map_apply (continuous_const_smul g).measurable hs] at h1
    rw [hcone', Measure.smul_apply, Measure.smul_apply, h1]
  · rw [hsupp]; exact isAffineInvariantSubmanifold_univ d hd A
  · set e := chartAt (PeriodSpace d) x with he
    have hcu : radialConeMap A '' (univ ×ˢ ν.support) = univ := by
      rw [hsupp, univ_prod_univ, image_univ, ← radialConeHomeomorph_def]
      exact (radialConeHomeomorph A).surjective.range_eq
    refine ⟨e, chart_mem_atlas _ x, mem_chart_source _ x, 1, fun _ => ⊤, e.source, fun _ => Z⁻¹,
      fun _ => m, one_pos, fun _ => by rw [finrank_top, Module.finrank_fin_fun], e.open_source,
      mem_chart_source _ x, Subset.rfl, fun _ => ⟨hZi, hZi', hm⟩, ?_, ?_⟩
    · rw [hcu, show (⋃ _ : Fin 1, (complexifiedSubspace (⊤ : Submodule ℝ (Fin d → ℝ)) :
          Set (PeriodSpace d))) = univ by ext z; simp, inter_univ, inter_univ]
    · rw [Fin.sum_univ_one, hmv, hcone', Measure.restrict_smul, Measure.map_smul,
        hμ.map_chart (chart_mem_atlas _ x)]
      exact e.continuousOn.aemeasurable e.open_source.measurableSet
  · rw [← hT]; exact hcone

/-- **the field `exists_masurVeechMeasure` of the class of strata from finite volume alone** -/
theorem exists_masurVeechMeasure (hd : 1 ≤ d) [Nonempty X] [hP : IsIntegralPeriodManifold d X A]
    (h : FiniteVolume d A) :
    ∃ ν : Measure (unitAreaLocus A), IsAffineInvariantMeasure d A ν ∧ ν.support = univ := by
  obtain ⟨μ, hμ, hfin⟩ := h
  obtain ⟨ν, h1, h2, -⟩ := exists_masurVeech hd hμ hfin
  exact ⟨ν, h1, h2⟩

end Sat20
end RationalBilliards
