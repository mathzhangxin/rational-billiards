/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec11_Relative.HaarCells
import RationalBilliards.MarkedCover.CoverLifts

/-!
# Invariant probability measures on a homogeneous space of `SL(2, ℝ)`

"If `X` is a torus with one marked point, then `μ_X` is *the* invariant probability measure on the
space `SL(2, ℝ)/SL(2, ℤ)` of such tori" (tex 277–278).  For a transitive action of `SL(2, ℝ)`
(continuous in both variables) an invariant probability measure

* has the null sets `E` with `{h : h y ∈ E}` Haar-null (`null_iff`);
* is ergodic (`ergodicSMul_of_transitive`), has full support (`support_of_transitive`), and is the
  only one (`unique_of_transitive`).

No `sorry`, no axiom.
-/

open MeasureTheory Set Filter Topology
open scoped MatrixGroups ENNReal

namespace RationalBilliards
namespace Sat19

open HaarCells

variable {Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y] [MulAction SL(2, ℝ) Y]

omit [TopologicalSpace Y] [BorelSpace Y] in
/-- the measure of the times at which a point is in a set, averaged over the points -/
lemma lintegral_visits (hact : Measurable fun q : SL(2, ℝ) × Y => q.1 • q.2) (ν : Measure Y)
    [IsProbabilityMeasure ν] (hν : ∀ h : SL(2, ℝ), MeasurePreserving (h • ·) ν ν) {E : Set Y}
    (hE : MeasurableSet E) : ∫⁻ y, ηSL {h | h • y ∈ E} ∂ν = ν E * ηSL univ := by
  have hm : MeasurableSet {q : SL(2, ℝ) × Y | q.1 • q.2 ∈ E} := hact hE
  have h1 := Measure.prod_apply_symm (μ := ηSL) (ν := ν) hm
  have h2 := Measure.prod_apply (μ := ηSL) (ν := ν) hm
  rw [h1] at h2
  refine h2.trans ?_
  have h3 : ∀ h : SL(2, ℝ), ν (Prod.mk h ⁻¹' {q : SL(2, ℝ) × Y | q.1 • q.2 ∈ E}) = ν E :=
    fun h => (hν h).measure_preimage hE.nullMeasurableSet
  simp_rw [h3]
  rw [lintegral_const]

omit [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y] in
/-- a set of times that is null for one point is null for every point -/
lemma visits_null (htr : ∀ y y' : Y, ∃ h : SL(2, ℝ), h • y = y') {E : Set Y} {y₀ : Y}
    (h0 : ηSL {h | h • y₀ ∈ E} = 0) (y : Y) : ηSL {h | h • y ∈ E} = 0 := by
  obtain ⟨k, rfl⟩ := htr y₀ y
  have h1 : {h : SL(2, ℝ) | h • k • y₀ ∈ E} = (fun h => h * k) ⁻¹' {h | h • y₀ ∈ E} := by
    ext h; simp only [mem_ofPred_eq, mem_preimage, mul_smul]
  rw [h1, measure_mul_right_null]
  exact h0

lemma ηSL_univ_ne : ηSL (univ : Set SL(2, ℝ)) ≠ 0 :=
  (isOpen_univ.measure_pos ηSL univ_nonempty).ne'

omit [TopologicalSpace Y] [BorelSpace Y] in
/-- **the null sets of an invariant probability measure on a homogeneous space** -/
theorem null_iff (hact : Measurable fun q : SL(2, ℝ) × Y => q.1 • q.2)
    (htr : ∀ y y' : Y, ∃ h : SL(2, ℝ), h • y = y') (ν : Measure Y) [IsProbabilityMeasure ν]
    (hν : ∀ h : SL(2, ℝ), MeasurePreserving (h • ·) ν ν) {E : Set Y} (hE : MeasurableSet E) :
    ν E = 0 ↔ ∀ y, ηSL {h | h • y ∈ E} = 0 := by
  have h1 := lintegral_visits hact ν hν hE
  have hm : Measurable fun y => ηSL {h : SL(2, ℝ) | h • y ∈ E} :=
    measurable_measure_prodMk_right (hact hE)
  constructor
  · intro h0
    rw [h0, zero_mul, lintegral_eq_zero_iff hm] at h1
    have : (ae ν).NeBot := inferInstance
    obtain ⟨y₀, hy₀⟩ := h1.exists
    exact visits_null htr hy₀
  · intro h0
    simp_rw [h0, lintegral_zero] at h1
    exact (mul_eq_zero.1 h1.symm).resolve_right ηSL_univ_ne

omit [TopologicalSpace Y] [BorelSpace Y] in
/-- **an invariant probability measure on a homogeneous space is ergodic** -/
theorem ergodicSMul_of_transitive (hact : Measurable fun q : SL(2, ℝ) × Y => q.1 • q.2)
    (htr : ∀ y y' : Y, ∃ h : SL(2, ℝ), h • y = y') (ν : Measure Y) [IsProbabilityMeasure ν]
    (hν : ∀ h : SL(2, ℝ), MeasurePreserving (h • ·) ν ν) : ErgodicSMul SL(2, ℝ) Y ν where
  measure_preimage_smul h _ hs := (hν h).measure_preimage hs.nullMeasurableSet
  aeconst_of_forall_preimage_smul_ae_eq := by
    intro E hE hinv
    -- the pairs at which the indicator changes
    let D : Set (SL(2, ℝ) × Y) := {q | ¬ (q.1 • q.2 ∈ E ↔ q.2 ∈ E)}
    have hD : MeasurableSet D := by
      have h1 : MeasurableSet {q : SL(2, ℝ) × Y | q.1 • q.2 ∈ E} := hact hE
      have h2 : MeasurableSet {q : SL(2, ℝ) × Y | q.2 ∈ E} := measurable_snd hE
      have h3 : D = ({q : SL(2, ℝ) × Y | q.1 • q.2 ∈ E} \ {q | q.2 ∈ E}) ∪
          ({q | q.2 ∈ E} \ {q | q.1 • q.2 ∈ E}) := by
        ext q; simp only [D, mem_ofPred_eq, mem_union, Set.mem_sdiff]; tauto
      rw [h3]
      exact (h1.diff h2).union (h2.diff h1)
    have h0 : (ηSL.prod ν) D = 0 := by
      rw [Measure.prod_apply hD, lintegral_eq_zero_iff (measurable_measure_prodMk_left hD)]
      refine Eventually.of_forall fun h => ?_
      exact ae_iff.1 (hinv h).mem_iff
    rw [Measure.prod_apply_symm hD, lintegral_eq_zero_iff (measurable_measure_prodMk_right hD)]
      at h0
    have : (ae ν).NeBot := inferInstance
    obtain ⟨y₀, hy₀⟩ := h0.exists
    have hy₁ : ηSL {h : SL(2, ℝ) | ¬ (h • y₀ ∈ E ↔ y₀ ∈ E)} = 0 := hy₀
    rw [eventuallyEmptyOrUniv_iff']
    by_cases h : y₀ ∈ E
    · right
      have h1 : ν Eᶜ = 0 := (null_iff hact htr ν hν hE.compl).2 (visits_null htr (y₀ := y₀) (by
        refine measure_mono_null (fun k hk => ?_) hy₁
        simp only [mem_ofPred_eq, h, iff_true]; exact hk))
      filter_upwards [measure_eq_zero_iff_ae_notMem.1 h1] with y hy
      exact ⟨fun _ => trivial, fun _ => notMem_compl_iff.1 hy⟩
    · left
      have h1 : ν E = 0 := (null_iff hact htr ν hν hE).2 (visits_null htr (y₀ := y₀) (by
        refine measure_mono_null (fun k hk => ?_) hy₁
        simp only [mem_ofPred_eq, h, iff_false, not_not]; exact hk))
      filter_upwards [measure_eq_zero_iff_ae_notMem.1 h1] with y hy
      exact ⟨fun h => hy h, fun h => h.elim⟩

omit [TopologicalSpace Y] [BorelSpace Y] in
/-- **the invariant probability measure on a homogeneous space is unique** -/
theorem unique_of_transitive (hact : Measurable fun q : SL(2, ℝ) × Y => q.1 • q.2)
    (htr : ∀ y y' : Y, ∃ h : SL(2, ℝ), h • y = y') (ν ν' : Measure Y) [IsProbabilityMeasure ν]
    [IsProbabilityMeasure ν'] (hν : ∀ h : SL(2, ℝ), MeasurePreserving (h • ·) ν ν)
    (hν' : ∀ h : SL(2, ℝ), MeasurePreserving (h • ·) ν' ν') : ν = ν' := by
  have := ergodicSMul_of_transitive hact htr ν' hν'
  have : MeasurableConstSMul SL(2, ℝ) Y := ⟨fun c => (hν c).measurable⟩
  refine eq_of_absolutelyContinuous_of_ergodicSMul (G := SL(2, ℝ)) (fun c => (hν c).map_eq) ?_
  refine Measure.AbsolutelyContinuous.mk fun s hs h0 => ?_
  exact (null_iff hact htr ν hν hs).2 ((null_iff hact htr ν' hν' hs).1 h0)

/-- **it has full support** -/
theorem support_of_transitive (hact : Continuous fun q : SL(2, ℝ) × Y => q.1 • q.2)
    (hact' : Measurable fun q : SL(2, ℝ) × Y => q.1 • q.2)
    (htr : ∀ y y' : Y, ∃ h : SL(2, ℝ), h • y = y') (ν : Measure Y) [IsProbabilityMeasure ν]
    (hν : ∀ h : SL(2, ℝ), MeasurePreserving (h • ·) ν ν) : ν.support = univ := by
  refine eq_univ_of_forall fun y => ?_
  rw [Measure.mem_support_iff_forall]
  intro U hU
  obtain ⟨V, hVU, hV, hyV⟩ := mem_nhds_iff.1 hU
  refine (pos_iff_ne_zero.2 fun h0 => ?_).trans_le (measure_mono hVU)
  have h1 := (null_iff hact' htr ν hν hV.measurableSet).1 h0 y
  have h2 : IsOpen {h : SL(2, ℝ) | h • y ∈ V} :=
    hV.preimage (hact.comp (continuous_id.prodMk continuous_const))
  exact (h2.measure_pos ηSL ⟨1, by rwa [mem_ofPred_eq, one_smul]⟩).ne' h1

end Sat19
end RationalBilliards
