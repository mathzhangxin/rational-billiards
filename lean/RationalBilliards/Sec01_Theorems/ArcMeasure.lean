/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec02_Criterion.CircleMeasure

/-!
# Arcs: from the circle limit to absolutely continuous angular measures

This is the first half of the proof of Corollary 1.2 in abstract form. Let `ρ` be a probability
measure on the line of angles, dominated by a multiple of Lebesgue measure on one period and
continuous under translations (`TranslationContinuous`).

Proof (as in the paper): a limit of arc measures is dominated by a multiple of `μ`, because the
arc measures are dominated by the circle measures; it is `U`-invariant, because
`a_t r_{-s e^{-2t}} a_{-t} → u_s` and the small shift of the angle changes `ρ` little.
-/

open MeasureTheory Filter Topology Set Real BoundedContinuousFunction
open scoped Dynamics ENNReal NNReal MatrixGroups

namespace RationalBilliards

open Moduli

section Period

variable {Y : Type*} [TopologicalSpace Y] [MulAction SL(2, ℝ) Y] [ContinuousSMul SL(2, ℝ) Y]
  [MeasurableSpace Y] [BorelSpace Y]

/-- Lebesgue measure on any period, pushed forward under `θ ↦ a_t r_θ x`, is `2π` times the
circle measure. -/
lemma map_restrict_period (t : ℝ) (x : Y) (α : ℝ) :
    (volume.restrict (Ioc α (α + 2 * π))).map (fun θ : ℝ => (SL2.aSL t * SL2.rSL θ) • x) =
      ENNReal.ofReal (2 * π) • circleMeasure t x := by
  have h2π : (0 : ℝ) < 2 * π := by positivity
  have hF := (continuous_circle t x).measurable
  rw [circleMeasure, smul_smul, ENNReal.mul_inv_cancel two_pi_ne_zero' ENNReal.ofReal_ne_top,
    one_smul]
  ext E hE
  rw [Measure.map_apply hF hE, Measure.map_apply hF hE, Measure.restrict_apply (hF hE),
    Measure.restrict_apply (hF hE)]
  have h0 := isAddFundamentalDomain_Ioc h2π 0 volume
  rw [zero_add] at h0
  refine (isAddFundamentalDomain_Ioc h2π α volume).measure_set_eq h0 (hF hE) ?_
  rintro ⟨_, n, rfl⟩
  ext θ
  simp only [mem_preimage, AddSubgroup.vadd_def, vadd_eq_add]
  have hper : SL2.rSL (n • (2 * π) + θ) = SL2.rSL θ := by
    rw [add_comm]
    exact (SL2.rSL_periodic.zsmul n) θ
  rw [hper]

end Period

/-- A measure on the line is **translation continuous** if small translations change the
integrals of bounded continuous functions little, uniformly in the function. -/
def TranslationContinuous (ρ : Measure ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ ψ : ℝ → ℝ, Continuous ψ → ∀ B : ℝ, (∀ θ, |ψ θ| ≤ B) →
    |∫ θ, ψ (ε + θ) ∂ρ - ∫ θ, ψ θ ∂ρ| ≤ δ * B

section Arc

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [TopologicalSpace.PseudoMetrizableSpace Y]
  [SecondCountableTopology Y] [MulAction SL(2, ℝ) Y] [ContinuousSMul SL(2, ℝ) Y]
  [MeasurableSpace Y] [BorelSpace Y]

/-- The **arc measure**: the push-forward of an angular probability measure `ρ` under
`θ ↦ a_t r_θ x`. -/
noncomputable def arcProb (ρ : Measure ℝ) [IsProbabilityMeasure ρ] (t : ℝ) (x : Y) :
    ProbabilityMeasure Y :=
  ⟨ρ.map (fun θ : ℝ => (SL2.aSL t * SL2.rSL θ) • x),
    inferInstance⟩

omit [T2Space Y] [TopologicalSpace.PseudoMetrizableSpace Y] [SecondCountableTopology Y] in
lemma integral_arcProb (ρ : Measure ℝ) [IsProbabilityMeasure ρ] (t : ℝ) (x : Y) (φ : Y →ᵇ ℝ) :
    ∫ y, φ y ∂((arcProb ρ t x : ProbabilityMeasure Y) : Measure Y) =
      ∫ θ, φ ((SL2.aSL t * SL2.rSL θ) • x) ∂ρ :=
  integral_map (continuous_circle t x).measurable.aemeasurable
    φ.continuous.aestronglyMeasurable

/-- **Arc limit from the circle limit.** -/
theorem tendsto_arcProb (x₀ : Y) (μ : ProbabilityMeasure Y)
    (hcirc : Tendsto (fun t : ℝ => circleProb t x₀) atTop (𝓝 μ))
    (htight : ∃ t₀ : ℝ, ∀ ε : ℝ≥0∞, 0 < ε →
      ∃ K : Set Y, IsCompact K ∧ ∀ t, t₀ < t → circleMeasure t x₀ Kᶜ ≤ ε)
    (hE : ∀ ν : Measure Y, IsProbabilityMeasure ν → ν ≪ (μ : Measure Y) →
      (∀ s : ℝ, ν.map (fun y => SL2.uSL s • y) = ν) → ν = (μ : Measure Y))
    (ρ : Measure ℝ) [IsProbabilityMeasure ρ] {α : ℝ} {C : ℝ≥0∞} (hC : C ≠ ∞)
    (hρ : ρ ≤ C • volume.restrict (Ioc α (α + 2 * π))) (hρc : TranslationContinuous ρ) :
    Tendsto (fun t : ℝ => arcProb ρ t x₀) atTop (𝓝 μ) := by
  classical
  obtain ⟨t₀, htight⟩ := htight
  set c : ℝ≥0∞ := C * ENNReal.ofReal (2 * π) with hc
  have hcfin : c ≠ ∞ := ENNReal.mul_ne_top hC ENNReal.ofReal_ne_top
  -- domination of arc measures by circle measures
  have hdom : ∀ t, ((arcProb ρ t x₀ : ProbabilityMeasure Y) : Measure Y) ≤
      c • circleMeasure t x₀ := by
    intro t
    have hF := (continuous_circle t x₀).measurable
    calc ρ.map (fun θ : ℝ => (SL2.aSL t * SL2.rSL θ) • x₀)
        ≤ (C • volume.restrict (Ioc α (α + 2 * π))).map
            (fun θ : ℝ => (SL2.aSL t * SL2.rSL θ) • x₀) := Measure.map_mono hρ hF
      _ = c • circleMeasure t x₀ := by
          rw [Measure.map_smul, map_restrict_period, smul_smul]
          exact hF.aemeasurable
  -- tightness of the arc measures
  have htightA : ∀ ε : ℝ≥0∞, 0 < ε → ∃ K : Set Y, IsCompact K ∧
      ∀ t, t₀ < t → ((arcProb ρ t x₀ : ProbabilityMeasure Y) : Measure Y) Kᶜ ≤ ε := by
    intro ε hε
    have hc1 : c + 1 ≠ ∞ := ENNReal.add_ne_top.2 ⟨hcfin, ENNReal.one_ne_top⟩
    obtain ⟨K, hK, h⟩ := htight (ε / (c + 1)) (ENNReal.div_pos hε.ne' hc1)
    refine ⟨K, hK, fun t ht => ?_⟩
    calc ((arcProb ρ t x₀ : ProbabilityMeasure Y) : Measure Y) Kᶜ
        ≤ (c • circleMeasure t x₀) Kᶜ := hdom t _
      _ = c * circleMeasure t x₀ Kᶜ := by rw [smul_apply, smul_eq_mul]
      _ ≤ c * (ε / (c + 1)) := by gcongr; exact h t ht
      _ ≤ (c + 1) * (ε / (c + 1)) := by gcongr; exact le_self_add
      _ ≤ ε := ENNReal.mul_div_le
  -- reduce to subsequences
  apply tendsto_of_subseq_tendsto
  intro ns hns
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hns.eventually (eventually_gt_atTop t₀))
  set ts : ℕ → ℝ := fun n => ns (n + N) with hts_def
  have hts : ∀ n, t₀ < ts n := fun n => hN (n + N) (Nat.le_add_left N n)
  have htsTop : Tendsto ts atTop atTop := hns.comp (tendsto_add_atTop_nat N)
  have hSt : IsTightMeasureSet
      {((η : ProbabilityMeasure Y) : Measure Y) | η ∈ range fun n => arcProb ρ (ts n) x₀} := by
    rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
    intro ε hε
    obtain ⟨K, hK, h⟩ := htightA ε hε
    refine ⟨K, hK, ?_⟩
    rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩
    exact h _ (hts n)
  have hcomp := isCompact_closure_of_isTightMeasureSet hSt
  obtain ⟨ν, -, φ', hφ', hlim⟩ :=
    hcomp.tendsto_subseq (fun n => subset_closure (mem_range_self n))
  suffices hνμ : ν = μ by
    refine ⟨fun n => φ' n + N, ?_⟩
    rw [← hνμ]
    exact hlim
  set τ : ℕ → ℝ := fun n => ts (φ' n) with hτdef
  have hτ : ∀ n, t₀ < τ n := fun n => hts _
  have hτTop : Tendsto τ atTop atTop := htsTop.comp hφ'.tendsto_atTop
  have hlim' : Tendsto (fun n => arcProb ρ (τ n) x₀) atTop (𝓝 ν) := hlim
  have hcirc' : Tendsto (fun n => circleProb (τ n) x₀) atTop (𝓝 μ) := hcirc.comp hτTop
  refine Subtype.ext (hE (ν : Measure Y) inferInstance ?_ ?_)
  · -- absolute continuity: `ν ≤ c μ` on closed sets
    have hclosed : ∀ F : Set Y, IsClosed F → (ν : Measure Y) F ≤ c * (μ : Measure Y) F := by
      intro F hF
      have hf : ∀ f : Y →ᵇ ℝ≥0, ∫⁻ y, f y ∂(ν : Measure Y) ≤ c * ∫⁻ y, f y ∂(μ : Measure Y) := by
        intro f
        have h1 := ProbabilityMeasure.tendsto_iff_forall_lintegral_tendsto.1 hlim' f
        have h2 := ProbabilityMeasure.tendsto_iff_forall_lintegral_tendsto.1 hcirc' f
        have h3 : Tendsto (fun n => c * ∫⁻ y, f y ∂(circleMeasure (τ n) x₀)) atTop
            (𝓝 (c * ∫⁻ y, f y ∂(μ : Measure Y))) :=
          ENNReal.Tendsto.const_mul h2 (Or.inr hcfin)
        refine le_of_tendsto_of_tendsto' h1 h3 fun n => ?_
        calc ∫⁻ y, f y ∂((arcProb ρ (τ n) x₀ : ProbabilityMeasure Y) : Measure Y)
            ≤ ∫⁻ y, f y ∂(c • circleMeasure (τ n) x₀) := lintegral_mono' (hdom (τ n)) le_rfl
          _ = c * ∫⁻ y, f y ∂(circleMeasure (τ n) x₀) := by rw [lintegral_smul_measure, smul_eq_mul]
      have h4 : Tendsto (fun n => c * ∫⁻ y, (hF.apprSeq n y : ℝ≥0∞) ∂(μ : Measure Y)) atTop
          (𝓝 (c * (μ : Measure Y) F)) :=
        ENNReal.Tendsto.const_mul (HasOuterApproxClosed.tendsto_lintegral_apprSeq hF _)
          (Or.inr hcfin)
      refine ge_of_tendsto' h4 fun n => ?_
      exact (HasOuterApproxClosed.measure_le_lintegral hF _ n).trans (hf _)
    refine Measure.AbsolutelyContinuous.mk fun E hE hμE => ?_
    rw [hE.measure_eq_iSup_isClosed_of_ne_top (measure_ne_top _ _)]
    refine le_antisymm (iSup₂_le fun F hFE => iSup_le fun hF => ?_) bot_le
    calc (ν : Measure Y) F ≤ c * (μ : Measure Y) F := hclosed F hF
      _ ≤ c * (μ : Measure Y) E := by gcongr
      _ = 0 := by rw [hμE, mul_zero]
  · -- `U`-invariance
    intro s
    apply ext_of_forall_integral_eq_of_IsFiniteMeasure
    intro φ
    have hmeas : AEMeasurable (fun y : Y => SL2.uSL s • y) (ν : Measure Y) :=
      (continuous_const_smul _).measurable.aemeasurable
    rw [integral_map hmeas φ.continuous.aestronglyMeasurable]
    let φu : Y →ᵇ ℝ := φ.compContinuous ⟨fun y => SL2.uSL s • y, continuous_const_smul _⟩
    have hw := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hlim'
    have L1 : Tendsto (fun n => ∫ y, φ (SL2.uSL s • y)
        ∂((arcProb ρ (τ n) x₀ : ProbabilityMeasure Y) : Measure Y)) atTop
        (𝓝 (∫ y, φ (SL2.uSL s • y) ∂(ν : Measure Y))) := hw φu
    have L2 : Tendsto (fun n => ∫ y, φ y
        ∂((arcProb ρ (τ n) x₀ : ProbabilityMeasure Y) : Measure Y)) atTop
        (𝓝 (∫ y, φ y ∂(ν : Measure Y))) := hw φ
    set εs : ℕ → ℝ := fun n => -s * exp (-2 * τ n) with hεs
    have hε0 : Tendsto εs atTop (𝓝 0) := by
      have he : Tendsto (fun n => exp (-2 * τ n)) atTop (𝓝 0) :=
        tendsto_exp_atBot.comp (hτTop.const_mul_atTop_of_neg (by norm_num))
      have := he.const_mul (-s)
      simpa only [mul_zero] using this
    set hseq : ℕ → SL(2, ℝ) := fun n =>
      SL2.aSL (τ n) * SL2.rSL (εs n) * SL2.aSL (-(τ n)) with hseq_def
    have hh : Tendsto hseq atTop (𝓝 (SL2.uSL s)) := (SL2.tendsto_aSL_rSL_aSL s).comp hτTop
    have L4 := tendsto_integral_smul_sub
      (ρs := fun n => ((arcProb ρ (τ n) x₀ : ProbabilityMeasure Y) : Measure Y))
      (fun ε hε => by
        obtain ⟨K, hK, h⟩ := htightA ε hε
        exact ⟨K, hK, fun n => h _ (hτ n)⟩) hh φ
    -- the shift of the angle
    have L3 : Tendsto (fun n => ∫ y, φ (hseq n • y)
          ∂((arcProb ρ (τ n) x₀ : ProbabilityMeasure Y) : Measure Y) -
        ∫ y, φ y ∂((arcProb ρ (τ n) x₀ : ProbabilityMeasure Y) : Measure Y)) atTop (𝓝 0) := by
      rw [Metric.tendsto_atTop]
      intro δ hδ
      have hB : (0 : ℝ) ≤ ‖φ‖ := norm_nonneg _
      have hδ' : 0 < δ / (2 * (‖φ‖ + 1)) := by positivity
      obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 (hε0.eventually (hρc _ hδ'))
      refine ⟨n₀, fun n hn => ?_⟩
      let ψ : Y →ᵇ ℝ := φ.compContinuous ⟨fun y => hseq n • y, continuous_const_smul _⟩
      have e1 : ∫ y, φ (hseq n • y) ∂((arcProb ρ (τ n) x₀ : ProbabilityMeasure Y) : Measure Y) =
          ∫ θ, φ ((SL2.aSL (τ n) * SL2.rSL (εs n + θ)) • x₀) ∂ρ := by
        have := integral_arcProb ρ (τ n) x₀ ψ
        rw [show (∫ y, φ (hseq n • y) ∂((arcProb ρ (τ n) x₀ : ProbabilityMeasure Y) : Measure Y)) =
          ∫ y, ψ y ∂((arcProb ρ (τ n) x₀ : ProbabilityMeasure Y) : Measure Y) from rfl, this]
        refine integral_congr_ae (Eventually.of_forall fun θ => ?_)
        change φ (hseq n • (SL2.aSL (τ n) * SL2.rSL θ) • x₀) = _
        rw [← mul_smul]
        have : hseq n * (SL2.aSL (τ n) * SL2.rSL θ) = SL2.aSL (τ n) * SL2.rSL (εs n + θ) := by
          rw [← SL2.rSL_mul]
          calc SL2.aSL (τ n) * SL2.rSL (εs n) * SL2.aSL (-(τ n)) * (SL2.aSL (τ n) * SL2.rSL θ)
              = SL2.aSL (τ n) * SL2.rSL (εs n) * (SL2.aSL (-(τ n)) * SL2.aSL (τ n)) *
                  SL2.rSL θ := by group
            _ = SL2.aSL (τ n) * (SL2.rSL (εs n) * SL2.rSL θ) := by
                rw [SL2.aSL_neg_mul_aSL]; group
        rw [this]
      rw [e1, integral_arcProb, Real.dist_eq, sub_zero]
      have hψc : Continuous fun θ : ℝ => φ ((SL2.aSL (τ n) * SL2.rSL θ) • x₀) :=
        φ.continuous.comp (continuous_circle (τ n) x₀)
      have key := hn₀ n hn (fun θ : ℝ => φ ((SL2.aSL (τ n) * SL2.rSL θ) • x₀)) hψc ‖φ‖
        (fun θ => φ.norm_coe_le_norm _)
      calc |∫ θ, φ ((SL2.aSL (τ n) * SL2.rSL (εs n + θ)) • x₀) ∂ρ -
            ∫ θ, φ ((SL2.aSL (τ n) * SL2.rSL θ) • x₀) ∂ρ|
          ≤ δ / (2 * (‖φ‖ + 1)) * ‖φ‖ := key
        _ < δ := by
            rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
            nlinarith
    have L5 : Tendsto (fun n => ∫ y, φ (SL2.uSL s • y)
        ∂((arcProb ρ (τ n) x₀ : ProbabilityMeasure Y) : Measure Y)) atTop
        (𝓝 (∫ y, φ y ∂(ν : Measure Y))) := by
      have := (L2.add L3).sub L4
      simpa using this
    exact tendsto_nhds_unique L1 L5

end Arc

end RationalBilliards
