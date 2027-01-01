/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Basic.Birkhoff
import RationalBilliards.Sec12_Closing.CriterionFromSections
import Mathlib.Probability.Kernel.CondDistrib

/-!
# Labels exist almost everywhere (Definition 2.4)

For every `U`-invariant probability measure on a Polish space with a continuous `SL(2, ℝ)` action
there is a measurable choice of labels at almost every point (`exists_label`): the label of `z` is
the ergodic measure for which `z` is generic for `t → +∞`. `exists_label_unitAreaLocus` is the case
of a stratum. Paper: tex 992–995.
-/

open MeasureTheory Filter Topology Set ProbabilityTheory
open scoped ENNReal NNReal MatrixGroups BoundedContinuousFunction

namespace RationalBilliards
namespace Labels

open BackwardMoments

section Polish

open TopologicalSpace

/-- The one-point compactification of a locally compact, second-countable Hausdorff space is
second countable. -/
theorem secondCountableTopology_onePoint {Y : Type*} [TopologicalSpace Y] [T2Space Y]
    [LocallyCompactSpace Y] [SecondCountableTopology Y] :
    SecondCountableTopology (OnePoint Y) := by
  let K : CompactExhaustion Y := CompactExhaustion.choice Y
  let S : Set (Set (OnePoint Y)) :=
    ((fun U : Set Y => ((↑) : Y → OnePoint Y) '' U) '' countableBasis Y) ∪
      range (fun n : ℕ => (((↑) : Y → OnePoint Y) '' K n)ᶜ)
  have hSc : S.Countable :=
    ((countable_countableBasis Y).image _).union (countable_range _)
  have hS : IsTopologicalBasis S := by
    refine isTopologicalBasis_of_isOpen_of_nhds ?_ ?_
    · rintro u (⟨U, hU, rfl⟩ | ⟨n, rfl⟩)
      · exact OnePoint.isOpen_image_coe.2 (isOpen_of_mem_countableBasis hU)
      · exact OnePoint.isOpen_compl_image_coe.2 ⟨(K.isCompact n).isClosed, K.isCompact n⟩
    · intro a u hau hu
      induction a using OnePoint.rec with
      | infty =>
        obtain ⟨n, hn⟩ := K.exists_superset_of_isCompact ((OnePoint.isOpen_iff_of_mem hau).1 hu).2
        refine ⟨_, Or.inr ⟨n, rfl⟩, ?_, ?_⟩
        · simp
        · intro x hx
          induction x using OnePoint.rec with
          | infty => exact hau
          | coe y =>
            by_contra hyu
            exact hx ⟨y, hn hyu, rfl⟩
      | coe y =>
        have hpre : IsOpen (((↑) : Y → OnePoint Y) ⁻¹' u) := hu.preimage OnePoint.continuous_coe
        obtain ⟨U, hU, hyU, hUu⟩ :=
          (isBasis_countableBasis Y).exists_subset_of_mem_open (show y ∈ _ from hau) hpre
        refine ⟨_, Or.inl ⟨U, hU, rfl⟩, ⟨y, hyU, rfl⟩, ?_⟩
        rintro _ ⟨z, hz, rfl⟩
        exact hUu hz
  exact hS.secondCountableTopology hSc

/-- A locally compact, second-countable Hausdorff space is Polish. -/
theorem polishSpace_of_locallyCompact (Y : Type*) [TopologicalSpace Y] [T2Space Y]
    [LocallyCompactSpace Y] [SecondCountableTopology Y] : PolishSpace Y := by
  have := secondCountableTopology_onePoint (Y := Y)
  have : MetrizableSpace (OnePoint Y) := metrizableSpace_of_t3_secondCountable _
  let _ := metrizableSpaceMetric (OnePoint Y)
  have : PolishSpace (OnePoint Y) := inferInstance
  have : PolishSpace (range ((↑) : Y → OnePoint Y)) := OnePoint.isOpen_range_coe.polishSpace
  exact (OnePoint.isOpenEmbedding_coe.isEmbedding.toHomeomorph).isClosedEmbedding.polishSpace

end Polish

section Invariants

variable (Z : Type*) [MeasurableSpace Z] [MulAction SL(2, ℝ) Z]

set_option warn.classDefReducibility false in
/-- The σ-algebra `I` of measurable sets invariant under every `u_t`. -/
noncomputable def horoInvariants : MeasurableSpace Z :=
  ⨅ t : ℝ, MeasurableSpace.invariants (fun z : Z => SL2.uSL t • z)

variable {Z}

/-- Membership in the invariant σ-algebra. -/
lemma measurableSet_horoInvariants {s : Set Z} :
    MeasurableSet[horoInvariants Z] s ↔
      MeasurableSet s ∧ ∀ t : ℝ, (fun z : Z => SL2.uSL t • z) ⁻¹' s = s := by
  rw [horoInvariants, MeasurableSpace.measurableSet_iInf]
  simp only [MeasurableSpace.measurableSet_invariants]
  exact ⟨fun h => ⟨(h 0).1, fun t => (h t).2⟩, fun h t => ⟨h.1, h.2 t⟩⟩

lemma horoInvariants_le : horoInvariants Z ≤ ‹MeasurableSpace Z› :=
  fun _ hs => (measurableSet_horoInvariants.1 hs).1

/-- A measurable function invariant under every `u_t` is measurable for `horoInvariants`. -/
lemma measurable_horoInvariants {β : Type*} [MeasurableSpace β] {F : Z → β} (hF : Measurable F)
    (hinv : ∀ (t : ℝ) (z : Z), F (SL2.uSL t • z) = F z) : Measurable[horoInvariants Z] F :=
  fun _ hB => measurableSet_horoInvariants.2 ⟨hF hB, fun t => by ext z; simp [hinv]⟩

end Invariants

section Flow

variable {Z : Type*} [TopologicalSpace Z] [MeasurableSpace Z] [BorelSpace Z]
  [MulAction SL(2, ℝ) Z] [ContinuousSMul SL(2, ℝ) Z]

/-- **The Birkhoff limit is the conditional expectation** on the invariant σ-algebra: for a
`U`-invariant finite measure `ν` and bounded measurable `f`, the limit `flowLimit` of the time
averages `τ⁻¹ ∫_0^τ f(u_t z) dt` (`Basic/Birkhoff.lean`) is `ν[f | horoInvariants]` almost
everywhere. -/
theorem flowLimit_ae_eq_condExp (ν : Measure Z) [IsFiniteMeasure ν]
    (hU : ∀ s : ℝ, ν.map (fun z => SL2.uSL s • z) = ν) {f : Z → ℝ} {C : ℝ} (hf : Measurable f)
    (hC : ∀ z, |f z| ≤ C) :
    flowLimit (fun t (z : Z) => SL2.uSL t • z) f =ᵐ[ν] ν[f | horoInvariants Z] := by
  have hpres : ∀ t, MeasurePreserving (fun z : Z => SL2.uSL t • z) ν ν := fun t =>
    ⟨(continuous_const_smul _).measurable, hU t⟩
  have hLm : Measurable (flowLimit (fun t (z : Z) => SL2.uSL t • z) f) :=
    measurable_birkhoffLimit (hpres 1).measurable (measurable_flowUnit measurable_horocycleFlow hf)
  have hLinv : Measurable[horoInvariants Z] (flowLimit (fun t (z : Z) => SL2.uSL t • z) f) :=
    measurable_horoInvariants hLm fun t z =>
      flowLimit_apply measurable_horocycleFlow hf hC horocycleFlow_add t z
  have hfi : Integrable f ν := Integrable.of_bound hf.aestronglyMeasurable C
    (ae_of_all _ fun z => by rw [Real.norm_eq_abs]; exact hC z)
  have hLi : Integrable (flowLimit (fun t (z : Z) => SL2.uSL t • z) f) ν :=
    integrable_birkhoffLimit (hpres 1) (integrable_flowUnit measurable_horocycleFlow hf hC)
  refine ae_eq_condExp_of_forall_setIntegral_eq horoInvariants_le hfi
    (fun s _ _ => hLi.integrableOn) (fun s hs _ => ?_)
    (hLinv.stronglyMeasurable.aestronglyMeasurable)
  obtain ⟨hsm, hsinv⟩ := measurableSet_horoInvariants.1 hs
  have hpres' : ∀ t, MeasurePreserving (fun z : Z => SL2.uSL t • z) (ν.restrict s)
      (ν.restrict s) := fun t => by
    have := (hpres t).restrict_preimage hsm
    rwa [hsinv t] at this
  exact integral_flowLimit measurable_horocycleFlow hpres' hf hC

end Flow

section Approx

variable {Z : Type*} [TopologicalSpace Z] [MeasurableSpace Z]

/-- A countable family `V s` (`s : Finset ℕ`) of open sets approximating every open set from
inside in measure, for every measure. -/
def IsApproxFamily (V : Finset ℕ → Set Z) : Prop :=
  (∀ s, IsOpen (V s)) ∧ ∀ (ρ : Measure Z) (G : Set Z), IsOpen G → ∀ b < ρ G,
    ∃ s, V s ⊆ G ∧ b < ρ (V s)

lemma exists_isApproxFamily [SecondCountableTopology Z] : ∃ V : Finset ℕ → Set Z,
    IsApproxFamily V := by
  obtain ⟨B, hBc, -, hB⟩ := TopologicalSpace.exists_countable_basis Z
  obtain ⟨e, he⟩ : ∃ e : ℕ → Set Z, insert ∅ B = range e :=
    (hBc.insert ∅).exists_eq_range (insert_nonempty _ _)
  have he_open : ∀ n, IsOpen (e n) := fun n => by
    have : e n ∈ insert ∅ B := he.symm ▸ mem_range_self n
    rcases this with h | h
    · rw [h]; exact isOpen_empty
    · exact hB.isOpen h
  have hBe : B ⊆ range e := he ▸ subset_insert _ _
  exact ⟨fun s => ⋃ n ∈ s, e n, fun s => isOpen_biUnion fun n _ => he_open n,
    fun ρ G hG b hb => exists_finset_approx ρ hB hBe hG hb⟩

/-- Finite measures with the same total mass agreeing on an approximating family are equal. -/
lemma eq_of_isApproxFamily [BorelSpace Z] {V : Finset ℕ → Set Z} (hV : IsApproxFamily V)
    {ρ ρ' : Measure Z} [IsFiniteMeasure ρ] (huniv : ρ univ = ρ' univ)
    (h : ∀ s, ρ (V s) = ρ' (V s)) : ρ = ρ' := by
  have hopen : ∀ G : Set Z, IsOpen G → ∀ {μ μ' : Measure Z}, (∀ s, μ (V s) = μ' (V s)) →
      μ G ≤ μ' G := by
    intro G hG μ μ' hμ
    refine le_of_forall_lt fun b hb => ?_
    obtain ⟨s, hsG, hs⟩ := hV.2 μ G hG b hb
    rw [hμ s] at hs
    exact hs.trans_le (measure_mono hsG)
  refine ext_of_generate_finite {G | IsOpen G} (BorelSpace.measurable_eq) isPiSystem_isOpen
    (fun G hG => le_antisymm (hopen G hG h) (hopen G hG fun s => (h s).symm)) huniv

end Approx

section Generic

variable {Z : Type*} [PseudoMetricSpace Z] [MeasurableSpace Z] [BorelSpace Z]
  [MulAction SL(2, ℝ) Z] [ContinuousSMul SL(2, ℝ) Z]

/-- **Portmanteau criterion for genericity.**  If the time averages along `t ↦ u_t • y` of the
functions `approxIndicator (V s) j` converge to their `ρ`-integrals, where `V` is an
approximating family and `ρ` a probability measure, then `y` is generic for `ρ`. -/
theorem isPositiveGeneric_of_approx {V : Finset ℕ → Set Z} (hV : IsApproxFamily V)
    (ρ : Measure Z) [IsProbabilityMeasure ρ] (y : Z)
    (hy : ∀ s : Finset ℕ, ∀ j : ℕ, Tendsto (fun τ : ℝ =>
      τ⁻¹ * ∫ t in (0 : ℝ)..τ, approxIndicator (V s) j (SL2.uSL t • y)) atTop
      (𝓝 (∫ x, approxIndicator (V s) j x ∂ρ))) :
    IsPositiveGeneric ρ y := by
  set φ : ℝ → Z → Z := fun t z => SL2.uSL t • z with hφdef
  have hφy : Measurable fun t => φ t y := measurable_flow_apply measurable_horocycleFlow y
  let P : ℝ → ProbabilityMeasure Z := fun τ =>
    if hτ : 0 < τ then ⟨flowEmpirical φ τ y, isProbabilityMeasure_flowEmpirical hφy hτ⟩
    else ⟨ρ, inferInstance⟩
  have hP : ∀ τ, 0 < τ → (P τ : Measure Z) = flowEmpirical φ τ y := fun τ hτ => by
    simp [P, hτ]
  let ρ' : ProbabilityMeasure Z := ⟨ρ, inferInstance⟩
  have hconv : Tendsto P atTop (𝓝 ρ') := by
    refine MeasureTheory.tendsto_of_forall_isOpen_le_liminf' fun G hG => ?_
    refine le_of_forall_lt fun b hb => ?_
    obtain ⟨b', hbb', hb'⟩ := exists_between hb
    refine hbb'.trans_le (le_liminf_of_le (by isBoundedDefault) ?_)
    obtain ⟨s, hsG, hs⟩ := hV.2 ρ G hG b' hb'
    by_cases hc : (V s)ᶜ.Nonempty
    · have h1 := (ENNReal.tendsto_ofReal (tendsto_integral_approxIndicator (ν := ρ) (hV.1 s)
        hc)).eventually (lt_mem_nhds (show b' < ENNReal.ofReal (ρ.real (V s)) by
          rwa [ofReal_measureReal (measure_ne_top ρ _)]))
      obtain ⟨j, hj⟩ := h1.exists
      have h2 := (ENNReal.tendsto_ofReal (hy s j)).eventually (lt_mem_nhds hj)
      filter_upwards [h2, eventually_gt_atTop 0] with τ hτ hτ0
      have := isProbabilityMeasure_flowEmpirical hφy hτ0
      rw [hP τ hτ0]
      calc b' ≤ ENNReal.ofReal (τ⁻¹ * ∫ t in (0 : ℝ)..τ, approxIndicator (V s) j (φ t y)) :=
            hτ.le
        _ = ENNReal.ofReal (∫ x, approxIndicator (V s) j x ∂(flowEmpirical φ τ y)) := by
            rw [integral_flowEmpirical hφy hτ0 (continuous_approxIndicator _ j).measurable]
        _ ≤ flowEmpirical φ τ y (V s) :=
            ofReal_integral_approxIndicator_le _ (hV.1 s).measurableSet j
        _ ≤ flowEmpirical φ τ y G := measure_mono hsG
    · have hVs : V s = univ := by
        simpa [not_nonempty_iff_eq_empty] using hc
      have hG' : G = univ := eq_univ_of_univ_subset (hVs ▸ hsG)
      refine Eventually.of_forall fun τ => ?_
      rw [hG', measure_univ]
      exact (hb'.trans_le prob_le_one).le
  intro f
  have := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hconv) f
  refine this.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with τ hτ
  rw [hP τ hτ, integral_flowEmpirical hφy hτ f.continuous.measurable]

end Generic

/-- Every element of the horocycle group is some `u_t`. -/
lemma exists_eq_uSL_of_mem {g : SL(2, ℝ)} (hg : g ∈ horocycleSubgroup) : ∃ t, g = SL2.uSL t := by
  induction hg using Subgroup.closure_induction with
  | mem x hx => obtain ⟨t, rfl⟩ := hx; exact ⟨t, rfl⟩
  | one => exact ⟨0, SL2.uSL_zero.symm⟩
  | mul x y _ _ hx hy =>
    obtain ⟨a, rfl⟩ := hx; obtain ⟨b, rfl⟩ := hy; exact ⟨a + b, SL2.uSL_mul a b⟩
  | inv x _ hx =>
    obtain ⟨a, rfl⟩ := hx
    exact ⟨-a, inv_eq_of_mul_eq_one_right (by rw [SL2.uSL_mul, add_neg_cancel, SL2.uSL_zero])⟩

section Avg

variable {Z : Type*} [TopologicalSpace Z] [MeasurableSpace Z] [BorelSpace Z]
  [MulAction SL(2, ℝ) Z] [ContinuousSMul SL(2, ℝ) Z]

/-- The time average `n⁻¹ ∫_0^n φ(u_t z) dt`. -/
noncomputable def horoAvg (φ : Z →ᵇ ℝ) (T : ℝ) (z : Z) : ℝ :=
  T⁻¹ * ∫ t in (0 : ℝ)..T, φ (SL2.uSL t • z)

omit [MeasurableSpace Z] [BorelSpace Z] in
lemma continuous_horoAvg (φ : Z →ᵇ ℝ) (T : ℝ) : Continuous (horoAvg φ T) :=
  continuous_const.mul <| intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
    (f := fun z t => φ (SL2.uSL t • z))
    (φ.continuous.comp ((SL2.continuous_uSL.comp continuous_snd).smul continuous_fst))
    continuous_const

omit [MeasurableSpace Z] [BorelSpace Z] [ContinuousSMul SL(2, ℝ) Z] in
lemma norm_horoAvg_le (φ : Z →ᵇ ℝ) {T : ℝ} (hT : 0 < T) (z : Z) : ‖horoAvg φ T z‖ ≤ ‖φ‖ := by
  have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := T)
    (f := fun t => φ (SL2.uSL t • z)) (C := ‖φ‖) (fun t _ => φ.norm_coe_le_norm _)
  rw [sub_zero, abs_of_pos hT] at h1
  rw [horoAvg, norm_mul, norm_inv, Real.norm_eq_abs T, abs_of_pos hT]
  calc T⁻¹ * ‖∫ t in (0 : ℝ)..T, φ (SL2.uSL t • z)‖ ≤ T⁻¹ * (‖φ‖ * T) := by gcongr
    _ = ‖φ‖ := by field_simp

/-- For a `U`-invariant finite measure, time averages have the same integral (Fubini). -/
lemma integral_horoAvg {ζ : Measure Z} [IsFiniteMeasure ζ]
    (hU : ∀ s : ℝ, ζ.map (fun z => SL2.uSL s • z) = ζ) (φ : Z →ᵇ ℝ) {T : ℝ} (hT : 0 < T) :
    ∫ z, horoAvg φ T z ∂ζ = ∫ z, φ z ∂ζ := by
  have : IsFiniteMeasure (volume.restrict (Ioc (0 : ℝ) T)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
  have hc : Continuous fun p : Z × ℝ => φ (SL2.uSL p.2 • p.1) :=
    φ.continuous.comp ((SL2.continuous_uSL.comp continuous_snd).smul continuous_fst)
  have hint : Integrable (Function.uncurry fun (z : Z) (t : ℝ) => φ (SL2.uSL t • z))
      (ζ.prod (volume.restrict (Ioc (0 : ℝ) T))) :=
    Integrable.of_bound (C := ‖φ‖) hc.aestronglyMeasurable
      (Eventually.of_forall fun p => φ.norm_coe_le_norm _)
  simp only [horoAvg]
  rw [integral_const_mul]
  simp_rw [intervalIntegral.integral_of_le hT.le]
  rw [integral_integral_swap hint]
  have hinner : ∀ t : ℝ, ∫ z, φ (SL2.uSL t • z) ∂ζ = ∫ z, φ z ∂ζ := fun t => by
    conv_rhs => rw [← hU t]
    rw [integral_map (BackwardMoments.measurable_smul_const (Y := Z) _).aemeasurable
      φ.continuous.aestronglyMeasurable]
  simp_rw [hinner]
  rw [setIntegral_const, Measure.real, Real.volume_Ioc, ENNReal.toReal_ofReal (by linarith),
    sub_zero, smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hT.ne', one_mul]

end Avg

section Ergodic

variable {Z : Type*} [TopologicalSpace Z] [TopologicalSpace.PseudoMetrizableSpace Z]
  [MeasurableSpace Z] [BorelSpace Z] [MulAction SL(2, ℝ) Z] [ContinuousSMul SL(2, ℝ) Z]

/-- A measure for which some point is generic in positive time is `U`-invariant. -/
theorem map_smul_eq_of_isPositiveGeneric {η : Measure Z} [IsProbabilityMeasure η] {z : Z}
    (h : IsPositiveGeneric η z) (s : ℝ) : η.map (fun w => SL2.uSL s • w) = η := by
  have hm : Measurable (fun w : Z => SL2.uSL s • w) := (continuous_const_smul _).measurable
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun φ => ?_
  rw [integral_map hm.aemeasurable φ.continuous.aestronglyMeasurable]
  let ψ : Z →ᵇ ℝ := φ.compContinuous ⟨fun w => SL2.uSL s • w, continuous_const_smul _⟩
  have h1 := h ψ
  have h2 := Theorem18Top.isPositiveGeneric_smul_uSL h s φ
  have e : ∀ t : ℝ, ψ (SL2.uSL t • z) = φ (SL2.uSL t • SL2.uSL s • z) := fun t => by
    change φ (SL2.uSL s • SL2.uSL t • z) = φ (SL2.uSL t • SL2.uSL s • z)
    rw [smul_smul, smul_smul, SL2.uSL_mul, SL2.uSL_mul, add_comm]
  simp_rw [e] at h1
  exact tendsto_nhds_unique h1 h2

/-- **Ergodicity from genericity.**  A `U`-invariant probability measure `η` for which
`η`-almost every point is generic in positive time is `U`-ergodic.  Proof: for a `U`-invariant
(mod `η`) measurable `A` and bounded continuous `φ`, `∫_A φ = ∫_A (time averages of φ)
→ η(A) ∫ φ`, so `η|_A = η(A) η`, and `η(A) = η(A)²`. -/
theorem ergodicSMul_of_ae_isPositiveGeneric (η : Measure Z) [IsProbabilityMeasure η]
    (hU : ∀ s : ℝ, η.map (fun w => SL2.uSL s • w) = η)
    (hgen : ∀ᵐ w ∂η, IsPositiveGeneric η w) : ErgodicSMul horocycleSubgroup Z η where
  measure_preimage_smul c F hF := by
    obtain ⟨t, ht⟩ := exists_eq_uSL_of_mem c.2
    change η ((fun w => (c : SL(2, ℝ)) • w) ⁻¹' F) = η F
    rw [ht, ← Measure.map_apply (continuous_const_smul _).measurable hF, hU t]
  aeconst_of_forall_preimage_smul_ae_eq {A} hA hinv := by
    have hinvA : ∀ s : ℝ, (η.restrict A).map (fun w => SL2.uSL s • w) = η.restrict A := by
      intro s
      have hm : Measurable (fun w : Z => SL2.uSL s • w) := (continuous_const_smul _).measurable
      have h1 : (fun w : Z => SL2.uSL s • w) ⁻¹' A =ᵐ[η] A :=
        hinv ⟨SL2.uSL s, uSL_mem_horocycleSubgroup s⟩
      calc (η.restrict A).map (fun w => SL2.uSL s • w)
          = (η.restrict ((fun w : Z => SL2.uSL s • w) ⁻¹' A)).map (fun w => SL2.uSL s • w) := by
            rw [Measure.restrict_congr_set h1]
        _ = η.restrict A := by rw [← Measure.restrict_map hm hA, hU s]
    have : IsFiniteMeasure (η A • η) := Measure.smul_finite η (measure_ne_top η A)
    have key : η.restrict A = η A • η := by
      refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun φ => ?_
      rw [integral_smul_measure]
      have hlim : Tendsto (fun n : ℕ => ∫ w, horoAvg φ n w ∂(η.restrict A)) atTop
          (𝓝 (∫ _w, (∫ x, φ x ∂η) ∂(η.restrict A))) := by
        refine tendsto_integral_filter_of_dominated_convergence (fun _ => ‖φ‖)
          (Eventually.of_forall fun n => (continuous_horoAvg φ n).aestronglyMeasurable)
          ?_ (integrable_const _) ?_
        · filter_upwards [eventually_gt_atTop 0] with n hn
          exact Eventually.of_forall (norm_horoAvg_le φ (Nat.cast_pos.2 hn))
        · filter_upwards [ae_restrict_of_ae hgen] with w hw
          exact (hw φ).comp tendsto_natCast_atTop_atTop
      have hconst : ∀ᶠ n : ℕ in atTop, ∫ w, horoAvg φ n w ∂(η.restrict A) =
          ∫ w, φ w ∂(η.restrict A) := by
        filter_upwards [eventually_gt_atTop 0] with n hn
        exact integral_horoAvg hinvA φ (Nat.cast_pos.2 hn)
      rw [tendsto_nhds_unique ((tendsto_congr' hconst).2 tendsto_const_nhds) hlim,
        integral_const, smul_eq_mul, measureReal_restrict_apply_univ, smul_eq_mul, measureReal_def]
    have hsq : η A = η A * η A := by
      have := congrArg (fun μ : Measure Z => μ A) key
      simpa [Measure.restrict_apply hA, inter_self] using this
    rw [eventuallyEmptyOrUniv_iff]
    have hfin : η A ≠ ∞ := measure_ne_top η A
    rcases eq_or_ne (η A) 0 with h0 | h0
    · right
      exact measure_eq_zero_iff_ae_notMem.1 h0
    · left
      have h1 : η A = 1 := by
        have := (ENNReal.mul_eq_left h0 hfin).1 hsq.symm
        exact this
      rw [ae_iff]
      change η Aᶜ = 0
      rw [measure_compl hA hfin, measure_univ, h1, tsub_self]

end Ergodic

section Kernel

variable {Z : Type*} [MeasurableSpace Z] [MulAction SL(2, ℝ) Z] [StandardBorelSpace Z]
  [Nonempty Z]

/-- The conditional distribution of `ν` given the `U`-invariant σ-algebra. -/
noncomputable def labelKernel (ν : Measure Z) [IsFiniteMeasure ν] :
    @Kernel Z Z (horoInvariants Z) _ :=
  @condDistrib Z Z Z _ _ _ _ (horoInvariants Z) id id ν _

/-- `labelOf ν z`: the conditional measure of `ν` at `z` given the `U`-invariant σ-algebra. -/
noncomputable def labelOf (ν : Measure Z) [IsFiniteMeasure ν] (z : Z) : Measure Z :=
  labelKernel ν z

variable (ν : Measure Z) [IsFiniteMeasure ν]

instance (z : Z) : IsProbabilityMeasure (labelOf ν z) := by
  unfold labelOf labelKernel; infer_instance

/-- The labels depend measurably on the point, even for the invariant σ-algebra. -/
lemma measurable_labelOf_inv : Measurable[horoInvariants Z] (labelOf ν) :=
  (labelKernel ν).measurable

lemma measurable_labelOf : Measurable (labelOf ν) :=
  (measurable_labelOf_inv ν).mono horoInvariants_le le_rfl

/-- `ν[f | I] = ∫ f d(labelOf ν ·)` almost everywhere (regular conditional probability). -/
lemma condExp_ae_eq_integral_labelOf {f : Z → ℝ} (hfi : Integrable f ν) :
    ν[f | horoInvariants Z] =ᵐ[ν] fun z => ∫ y, f y ∂(labelOf ν z) := by
  have h := condExp_ae_eq_integral_condDistrib_id (mβ := horoInvariants Z) (μ := ν)
    (X := id) (measurable_id'' horoInvariants_le) hfi
  rw [MeasurableSpace.comap_id] at h
  exact h

/-- For a set `C` of the invariant σ-algebra, `lab z (C) = 1_C(z)` for almost every `z`
(`ν[1_C | I] = 1_C`). -/
lemma ae_labelOf_real_eq_indicator {C : Set Z} (hC : MeasurableSet[horoInvariants Z] C) :
    ∀ᵐ z ∂ν, (labelOf ν z).real C = C.indicator 1 z := by
  have hCm : MeasurableSet C := horoInvariants_le C hC
  have hfi : Integrable (C.indicator (1 : Z → ℝ)) ν := (integrable_const 1).indicator hCm
  have h1 := condExp_ae_eq_integral_labelOf ν hfi
  have hsm : StronglyMeasurable[horoInvariants Z] (C.indicator (1 : Z → ℝ)) :=
    stronglyMeasurable_const.indicator hC
  rw [condExp_of_stronglyMeasurable horoInvariants_le hsm hfi] at h1
  filter_upwards [h1] with z hz
  rw [hz, integral_indicator_one hCm]

/-- **The label is concentrated on its atom**: for almost every `z`, `lab z`-almost every `w` has
`lab w = lab z`. -/
theorem ae_ae_labelOf_eq [TopologicalSpace Z] [BorelSpace Z] {V : Finset ℕ → Set Z}
    (hV : IsApproxFamily V) : ∀ᵐ z ∂ν, ∀ᵐ w ∂(labelOf ν z), labelOf ν w = labelOf ν z := by
  set F : Finset ℕ → Z → ℝ := fun s w => (labelOf ν w).real (V s) with hFdef
  have hF : ∀ s, Measurable[horoInvariants Z] (F s) := fun s =>
    ((Measure.measurable_coe (hV.1 s).measurableSet).comp (measurable_labelOf_inv ν)).ennreal_toReal
  set C : Finset ℕ → ℚ → Set Z := fun s q => F s ⁻¹' Iic (q : ℝ) with hCdef
  have hC : ∀ s q, MeasurableSet[horoInvariants Z] (C s q) := fun s q => hF s measurableSet_Iic
  have h1 : ∀ᵐ z ∂ν, ∀ s q, (labelOf ν z).real (C s q) = (C s q).indicator 1 z := by
    rw [ae_all_iff]; intro s; rw [ae_all_iff]; intro q
    exact ae_labelOf_real_eq_indicator ν (hC s q)
  filter_upwards [h1] with z hz
  have h2 : ∀ s q, ∀ᵐ w ∂(labelOf ν z), (w ∈ C s q ↔ z ∈ C s q) := by
    intro s q
    have hCm : MeasurableSet (C s q) := horoInvariants_le _ (hC s q)
    have h := hz s q
    by_cases hzC : z ∈ C s q
    · rw [indicator_of_mem hzC, Pi.one_apply, measureReal_def, ENNReal.toReal_eq_one_iff] at h
      have h0 : (labelOf ν z) (C s q)ᶜ = 0 := by
        rw [measure_compl hCm (measure_ne_top _ _), measure_univ, h, tsub_self]
      filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0] with w hw
      simp only [mem_compl_iff, not_not] at hw
      exact iff_of_true hw hzC
    · rw [indicator_of_notMem hzC, measureReal_eq_zero_iff] at h
      filter_upwards [measure_eq_zero_iff_ae_notMem.1 h] with w hw
      exact iff_of_false hw hzC
  have h3 : ∀ s, ∀ᵐ w ∂(labelOf ν z), F s w = F s z := by
    intro s
    filter_upwards [ae_all_iff.2 (h2 s)] with w hw
    have hw' : ∀ q : ℚ, F s w ≤ q ↔ F s z ≤ q := hw
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hlt
      exact absurd ((hw' q).1 hq1.le) (not_le.2 hq2)
    · obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hlt
      exact absurd ((hw' q).2 hq1.le) (not_le.2 hq2)
  filter_upwards [ae_all_iff.2 h3] with w hw
  refine eq_of_isApproxFamily hV (by rw [measure_univ, measure_univ]) fun s => ?_
  exact (measureReal_eq_measureReal_iff).1 (hw s)

end Kernel

section Generic'

variable {Z : Type*} [PseudoMetricSpace Z] [MeasurableSpace Z] [BorelSpace Z]
  [MulAction SL(2, ℝ) Z] [ContinuousSMul SL(2, ℝ) Z] [StandardBorelSpace Z] [Nonempty Z]

/-- **Almost every point is generic for its label**: for `U`-invariant `ν`, `ν`-almost every `z`
is generic in positive time for `labelOf ν z` (Birkhoff's theorem for a countable family, the
identification of the limit with the conditional expectation, and the portmanteau theorem). -/
theorem ae_isPositiveGeneric_labelOf (ν : Measure Z) [IsFiniteMeasure ν]
    (hU : ∀ s : ℝ, ν.map (fun z => SL2.uSL s • z) = ν) {V : Finset ℕ → Set Z}
    (hV : IsApproxFamily V) : ∀ᵐ z ∂ν, IsPositiveGeneric (labelOf ν z) z := by
  have hpres : ∀ t, MeasurePreserving (fun z : Z => SL2.uSL t • z) ν ν := fun t =>
    ⟨(continuous_const_smul _).measurable, hU t⟩
  have hae : ∀ᵐ z ∂ν, ∀ s : Finset ℕ, ∀ j : ℕ, Tendsto (fun τ : ℝ =>
      τ⁻¹ * ∫ t in (0 : ℝ)..τ, approxIndicator (V s) j (SL2.uSL t • z)) atTop
      (𝓝 (∫ x, approxIndicator (V s) j x ∂(labelOf ν z))) := by
    rw [ae_all_iff]; intro s; rw [ae_all_iff]; intro j
    have hf := (continuous_approxIndicator (V s) j).measurable
    have hC := abs_approxIndicator_le (V s) j
    have hfi : Integrable (approxIndicator (V s) j) ν :=
      Integrable.of_bound hf.aestronglyMeasurable 1
      (ae_of_all _ fun z => by rw [Real.norm_eq_abs]; exact hC z)
    filter_upwards [ae_tendsto_flowLimit (φ := fun t (z : Z) => SL2.uSL t • z)
      measurable_horocycleFlow horocycleFlow_add hpres hf hC, flowLimit_ae_eq_condExp ν hU hf hC,
      condExp_ae_eq_integral_labelOf ν hfi] with z h1 h2 h3
    rwa [h2, h3] at h1
  filter_upwards [hae] with z hz
  exact isPositiveGeneric_of_approx hV _ z hz

end Generic'

section Main

variable {Z : Type*} [TopologicalSpace Z] [PolishSpace Z] [MeasurableSpace Z] [BorelSpace Z]
  [MulAction SL(2, ℝ) Z] [ContinuousSMul SL(2, ℝ) Z]

/-- **Existence of labels (Definition 2.4) almost everywhere.**  Let `Z` be a Polish space with
its Borel σ-algebra and a continuous action of `SL(2, ℝ)`, and `ν` a probability measure on `Z`
invariant under the horocycle flow `u_s`.  Then there is a measurable map `lab : Z → Measure Z`
such that for `ν`-almost every `z`, `lab z` is the label of `z`: a `U`-ergodic probability
measure for which `z` is generic in positive time.  Moreover `ν = ∫ lab z dν(z)` (the
decomposition of `ν` into its labels). -/
theorem exists_label (ν : Measure Z) [IsProbabilityMeasure ν]
    (hU : ∀ s : ℝ, ν.map (fun z => SL2.uSL s • z) = ν) :
    ∃ lab : Z → Measure Z, Measurable lab ∧ (∀ᵐ z ∂ν, IsLabel (lab z) z) ∧ ν = ν.bind lab := by
  let _ : PseudoMetricSpace Z := TopologicalSpace.pseudoMetrizableSpacePseudoMetric Z
  have : Nonempty Z := nonempty_of_isProbabilityMeasure ν
  obtain ⟨V, hV⟩ := exists_isApproxFamily (Z := Z)
  have hgen := ae_isPositiveGeneric_labelOf ν hU hV
  have hbind : ν = ν.bind (labelOf ν) := Theorem18Top.eq_bind_of_ae_generic ν hU (labelOf ν)
    (measurable_labelOf ν) (hgen.mono fun z hz => ⟨inferInstance, hz⟩)
  refine ⟨labelOf ν, measurable_labelOf ν, ?_, hbind⟩
  set N := toMeasurable ν {z | ¬ IsPositiveGeneric (labelOf ν z) z} with hNdef
  have hNm : MeasurableSet N := measurableSet_toMeasurable _ _
  have hN0 : ν N = 0 := by rw [hNdef, measure_toMeasurable]; exact ae_iff.1 hgen
  have hlabN : ∀ᵐ z ∂ν, labelOf ν z N = 0 := by
    have h := hN0
    have hm : Measurable fun z => labelOf ν z N :=
      (Measure.measurable_coe hNm).comp (measurable_labelOf ν)
    rw [hbind, Measure.bind_apply hNm (measurable_labelOf ν).aemeasurable,
      lintegral_eq_zero_iff hm] at h
    exact h
  filter_upwards [hgen, hlabN, ae_ae_labelOf_eq ν hV] with z hz hzN hzat
  refine ⟨inferInstance, ?_, hz⟩
  refine ergodicSMul_of_ae_isPositiveGeneric _ (map_smul_eq_of_isPositiveGeneric hz) ?_
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 hzN, hzat] with w hwN hweq
  have hw : IsPositiveGeneric (labelOf ν w) w := by
    by_contra h
    exact hwN (subset_toMeasurable _ _ h)
  rwa [hweq] at hw

end Main

section Stratum

open Dynamics Moduli Theorem18Top

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type*} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A]

include hS in
/-- The unit-area locus is a Polish space (closed in a locally compact, second-countable
Hausdorff space). -/
theorem polishSpace_unitAreaLocus : PolishSpace (unitAreaLocus A) := by
  have : IsQuadraticConeScaling A := hS.periodManifold.isQuadraticConeScaling
  have : LocallyCompactSpace (unitAreaLocus A) :=
    (isClosed_unitAreaLocus A).isClosedEmbedding_subtypeVal.locallyCompactSpace
  exact polishSpace_of_locallyCompact _

/-- **Existence of labels on the stratum** (Definition 2.4): every `U`-invariant probability
measure `ν` on the unit-area locus admits a measurable choice of labels `lab`, with
`IsLabel (lab z) z` for `ν`-almost every `z`, and `ν = ∫ lab z dν(z)`.  This discharges the
hypotheses `lab`, `hlabm`, `hlab` of `backward_moment_criterion_of_sections`. -/
theorem exists_label_unitAreaLocus (ν : Measure (unitAreaLocus A)) [IsProbabilityMeasure ν]
    (hU : ∀ s : ℝ, ν.map (fun y => SL2.uSL s • y) = ν) :
    ∃ lab : unitAreaLocus A → Measure (unitAreaLocus A), Measurable lab ∧
      (∀ᵐ z ∂ν, IsLabel (lab z) z) ∧ ν = ν.bind lab := by
  have := polishSpace_unitAreaLocus (g := g) (κ := κ) (A := A)
  exact exists_label ν hU

end Stratum

end Labels
end RationalBilliards
