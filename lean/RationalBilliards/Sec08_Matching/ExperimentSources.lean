/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec08_Matching.DepthsPlanesRows
import RationalBilliards.Sec12_Closing.ClosingSetting

/-!
# The sources of the experiment

The sources are the points of the stratum with the law `ν` and its labels (Definition 2.4): every
labelling is concentrated on its label sets, the restriction of `ν` to a set of labels is the
integral of these labels (`restrict_preimage_eq_bind`), and `labelData_of_isLabelling` collects
these facts.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal MatrixGroups

namespace RationalBilliards
namespace StratumDisc2

section Sources

variable {Z : Type*} [MeasurableSpace Z]

/-- the label kernel, cut down to the labels that are concentrated on their own atom -/
noncomputable def labC (lab : Z → Measure Z) (z : Z) : Measure Z := by
  classical
  exact if ∀ᵐ w ∂(lab z), lab w = lab z then lab z else 0

lemma ae_labC_mem (lab : Z → Measure Z) (z : Z) : ∀ᵐ w ∂(labC lab z), lab w = lab z := by
  classical
  unfold labC
  split_ifs with h
  · exact h
  · simp

lemma labC_eq_of (lab : Z → Measure Z) {z : Z} (h : ∀ᵐ w ∂(lab z), lab w = lab z) :
    labC lab z = lab z := by
  classical
  unfold labC
  simp only [h, ite_true]

/-- **The restriction of `ν` to a saturated set is the integral of its labels.** -/
theorem restrict_preimage_eq_bind (ν : Measure Z) {lab : Z → Measure Z} (hlab : Measurable lab)
    (hbind : ν = ν.bind lab) (hatom : ∀ᵐ z ∂ν, ∀ᵐ w ∂(lab z), lab w = lab z)
    {S : Set (Measure Z)} (hS : MeasurableSet S) :
    ν.restrict (lab ⁻¹' S) = (ν.restrict (lab ⁻¹' S)).bind lab := by
  have hT : MeasurableSet (lab ⁻¹' S) := hlab hS
  ext B hB
  rw [Measure.restrict_apply hB, Measure.bind_apply hB hlab.aemeasurable]
  conv_lhs => rw [hbind]
  rw [Measure.bind_apply (hB.inter hT) hlab.aemeasurable, ← lintegral_indicator hT]
  refine lintegral_congr_ae ?_
  filter_upwards [hatom] with z hz
  by_cases hzS : z ∈ lab ⁻¹' S
  · rw [indicator_of_mem hzS]
    refine measure_inter_conull ?_
    refine measure_eq_zero_iff_ae_notMem.2 ?_
    filter_upwards [hz] with w hw
    simp only [mem_compl_iff, mem_preimage, not_not, hw]
    exact hzS
  · rw [indicator_of_notMem hzS]
    refine measure_mono_null inter_subset_right (measure_eq_zero_iff_ae_notMem.2 ?_)
    filter_upwards [hz] with w hw
    simp only [mem_preimage, hw]
    exact hzS

/-- **The source measure of a stage experiment**: the normalized restriction of `ν` to the
points whose label lies in `S`. -/
noncomputable def stageMeas (ν : Measure Z) (lab : Z → Measure Z) (S : Set (Measure Z)) :
    Measure Z :=
  (ν (lab ⁻¹' S))⁻¹ • ν.restrict (lab ⁻¹' S)

variable (ν : Measure Z) {lab : Z → Measure Z} {S : Set (Measure Z)}

lemma stageMeas_le : stageMeas ν lab S ≤ (ν (lab ⁻¹' S))⁻¹ • ν := by
  intro B
  simp only [stageMeas, smul_apply, smul_eq_mul]
  gcongr
  exact Measure.restrict_le_self

lemma isProbabilityMeasure_stageMeas [IsFiniteMeasure ν] (h0 : ν (lab ⁻¹' S) ≠ 0) :
    IsProbabilityMeasure (stageMeas ν lab S) := by
  constructor
  simp only [stageMeas, smul_apply, Measure.restrict_apply MeasurableSet.univ,
    univ_inter, smul_eq_mul]
  exact ENNReal.inv_mul_cancel h0 (measure_ne_top _ _)

lemma inv_mass_ne_top (h0 : ν (lab ⁻¹' S) ≠ 0) : (ν (lab ⁻¹' S))⁻¹ ≠ ⊤ :=
  ENNReal.inv_ne_top.2 h0

lemma stageMeas_ac {s : Set Z} (hs : ν s = 0) : stageMeas ν lab S s = 0 := by
  have h := stageMeas_le ν (lab := lab) (S := S) s
  rw [smul_apply, hs, smul_zero] at h
  exact nonpos_iff_eq_zero.1 h

lemma ae_stageMeas_of_ae {p : Z → Prop} (h : ∀ᵐ z ∂ν, p z) : ∀ᵐ z ∂(stageMeas ν lab S), p z :=
  stageMeas_ac ν h

/-- the sources of the stage carry labels in `S` -/
lemma ae_stageMeas_lab_mem (hlab : Measurable lab) (hS : MeasurableSet S) :
    ∀ᵐ z ∂(stageMeas ν lab S), lab z ∈ S := by
  unfold stageMeas
  exact Measure.ae_smul_measure (ae_restrict_mem (hlab hS)) _

/-- **The ergodic decomposition of the source measure**: the stage measure is the integral of the
(cut-down) labels of its points. -/
theorem stageMeas_eq_bind (hlab : Measurable lab) (hbind : ν = ν.bind lab)
    (hatom : ∀ᵐ z ∂ν, ∀ᵐ w ∂(lab z), lab w = lab z) (hS : MeasurableSet S) :
    stageMeas ν lab S = (stageMeas ν lab S).bind (labC lab) := by
  have hae : labC lab =ᵐ[stageMeas ν lab S] lab :=
    ae_stageMeas_of_ae ν (hatom.mono fun z hz => labC_eq_of lab hz)
  rw [Measure.bind_congr_right hae]
  ext B hB
  rw [Measure.bind_apply hB hlab.aemeasurable]
  simp only [stageMeas, smul_apply, smul_eq_mul, lintegral_smul_measure]
  congr 1
  rw [restrict_preimage_eq_bind ν hlab hbind hatom hS, Measure.bind_apply hB hlab.aemeasurable,
    ← restrict_preimage_eq_bind ν hlab hbind hatom hS]

lemma aemeasurable_labC (hlab : Measurable lab) (hatom : ∀ᵐ z ∂ν, ∀ᵐ w ∂(lab z), lab w = lab z) :
    AEMeasurable (labC lab) (stageMeas ν lab S) :=
  hlab.aemeasurable.congr (ae_stageMeas_of_ae ν (hatom.mono fun _ hz => (labC_eq_of lab hz).symm))

/-- **A terminal chart event of positive mass**: if countably many measurable chart events
cover `ν`-almost every point, one of them has positive mass for the stage measure. -/
theorem exists_terminal_event [IsFiniteMeasure ν] (h0 : ν (lab ⁻¹' S) ≠ 0) (Ech : ℕ → Set Z)
    (hcov : ν (⋃ k, Ech k)ᶜ = 0) : ∃ k, stageMeas ν lab S (Ech k) ≠ 0 := by
  have := isProbabilityMeasure_stageMeas ν h0
  by_contra hall
  push Not at hall
  have h1 : stageMeas ν lab S (⋃ k, Ech k) = 0 := measure_iUnion_null hall
  have h2 : stageMeas ν lab S (⋃ k, Ech k)ᶜ = 0 := stageMeas_ac ν hcov
  have := measure_union_null h1 h2
  rw [union_compl_self, measure_univ] at this
  exact one_ne_zero this

end Sources

section Atoms

variable {Z : Type*} [TopologicalSpace Z] [PolishSpace Z] [MeasurableSpace Z] [BorelSpace Z]
  [MulAction SL(2, ℝ) Z] [ContinuousSMul SL(2, ℝ) Z]

open BackwardMoments Labels in
/-- **Every labelling is concentrated on its atoms**: for a `U`-invariant probability measure
`ν` and a measurable labelling `lab` (`lab z` is the label of `z` for `ν`-a.e. `z`), for
`ν`-almost every `z`, `lab z`-almost every `w` has `lab w = lab z`.  (Uniqueness of labels and
`ae_ae_labelOf_eq` for the conditional measures.) -/
theorem ae_ae_lab_eq (ν : Measure Z) [IsProbabilityMeasure ν]
    (hU : ∀ s : ℝ, ν.map (fun z => SL2.uSL s • z) = ν) {lab : Z → Measure Z}
    (hlabm : Measurable lab) (hlab : ∀ᵐ z ∂ν, IsLabel (lab z) z) :
    ∀ᵐ z ∂ν, ∀ᵐ w ∂(lab z), lab w = lab z := by
  let _ : PseudoMetricSpace Z := TopologicalSpace.pseudoMetrizableSpacePseudoMetric Z
  have : Nonempty Z := nonempty_of_isProbabilityMeasure ν
  obtain ⟨V, hV⟩ := exists_isApproxFamily (Z := Z)
  have hgen := ae_isPositiveGeneric_labelOf ν hU hV
  have heq : ∀ᵐ z ∂ν, lab z = labelOf ν z := by
    filter_upwards [hlab, hgen] with z h h'
    have := h.1
    exact IsPositiveGeneric.unique h.2.2 h'
  have hbind : ν = ν.bind lab := Theorem18Top.eq_bind_of_ae_generic ν hU lab hlabm
    (hlab.mono fun z hz => ⟨hz.1, hz.2.2⟩)
  set N := toMeasurable ν {z | ¬ lab z = labelOf ν z} with hNdef
  have hNm : MeasurableSet N := measurableSet_toMeasurable _ _
  have hN0 : ν N = 0 := by rw [hNdef, measure_toMeasurable]; exact ae_iff.1 heq
  have hlabN : ∀ᵐ z ∂ν, lab z N = 0 := by
    have h := hN0
    have hm : Measurable fun z => lab z N := (Measure.measurable_coe hNm).comp hlabm
    rw [hbind, Measure.bind_apply hNm hlabm.aemeasurable, lintegral_eq_zero_iff hm] at h
    exact h
  filter_upwards [heq, hlabN, ae_ae_labelOf_eq ν hV] with z hz hzN hzat
  rw [← hz] at hzat
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 hzN, hzat] with w hwN hweq
  have hw : lab w = labelOf ν w := by
    by_contra h
    exact hwN (subset_toMeasurable _ _ h)
  rw [hw, hweq, hz]

end Atoms

/-! ## The experiment of a stage with fixed sources -/

section Assembly

open StratumSkel StratumDisc ExperimentCore DiscreteAssembly DiscreteLoss

variable {Z : Type} [MeasurableSpace Z]

/-- **Labels of `ν`** (Definition 2.4, abstractly): a measurable labelling, `ν` is the
integral of its labels, and the labels are concentrated on their atoms.  On the stratum this is
**proved** from `IsLabelling` (`StratumInputs.labelData_of_isLabelling`). -/
structure LabelData (ν : Measure Z) (lab : Z → Measure Z) : Prop where
  meas : Measurable lab
  bind : ν = ν.bind lab
  atom : ∀ᵐ z ∂ν, ∀ᵐ w ∂(lab z), lab w = lab z

instance stageMeas.isProb (ν : Measure Z) [IsFiniteMeasure ν] (lab : Z → Measure Z)
    (S : Set (Measure Z)) [h : Fact (ν (lab ⁻¹' S) ≠ 0)] : IsProbabilityMeasure (stageMeas ν lab
        S) :=
  isProbabilityMeasure_stageMeas ν h.out

instance (ρ : Measure Z) [IsFiniteMeasure ρ] {W : ℕ → Z → ℝ} {Bst : ℝ}
    (CI : ChartInputs ρ W Bst) : Nonempty CI.toChartData.Xs := CI.nXs

variable {ν : Measure Z} [IsFiniteMeasure ν] {lab : Z → Measure Z} {hL : LabelData ν lab}
  {S : Set (Measure Z)} {hS : MeasurableSet S} [Fact (ν (lab ⁻¹' S) ≠ 0)] {E : Set Z}
  {W : ℕ → Z → ℝ} {K : DiscreteConstants} {I lamJ γ bud : ℝ} {h : ℕ}

end Assembly

end StratumDisc2

/-! ## On the stratum -/

namespace Thm18

open Dynamics Moduli SectionToBox DiscreteAssembly StratumDisc StratumDisc2

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)} {𝔐 : SurfaceModel g κ A}

/-- **The labels of `ν` on the stratum** (Definition 2.4): every labelling of a `U`-invariant
probability measure is measurable, `ν` is the integral of its labels (`eq_bind_of_isLabel`) and
the labels are concentrated on their atoms (`ae_ae_lab_eq`). -/
theorem labelData_of_isLabelling (ν : Measure (unitAreaLocus A)) [IsProbabilityMeasure ν]
    (hU : ∀ s : ℝ, ν.map (fun y => SL2.uSL s • y) = ν) (lab : unitAreaLocus A → Measure
        (unitAreaLocus A))
    (hL : IsLabelling ν lab) : LabelData ν lab := by
  have := Labels.polishSpace_unitAreaLocus (g := g) (κ := κ) (A := A)
  exact ⟨hL.1, eq_bind_of_isLabel ν hU lab hL.2, ae_ae_lab_eq ν hU hL.1 hL.2⟩

end Thm18
end RationalBilliards
