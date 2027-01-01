/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec01_Theorems.ArcMeasure

/-!
# Angular measures with continuous densities

For a continuous compactly supported `g ≥ 0` with `m = ∫_α^{α+2π} g > 0`, the probability measure
`densityMeasure g α` with density `g / m` on the period `(α, α + 2π]` is dominated by a multiple
of Lebesgue measure and is translation continuous.  These are the two hypotheses of
`tendsto_arcProb`.
-/

open MeasureTheory Filter Topology Set Real
open scoped ENNReal NNReal

namespace RationalBilliards

/-- The effect of a shift of the angle on `∫_a^b g(θ) ψ(θ) dθ`: an interior term controlled by
the modulus of continuity of `g` and two boundary terms. -/
lemma shift_integral_bound {g ψ : ℝ → ℝ} (hg : Continuous g) (hψ : Continuous ψ) {G₀ B ω : ℝ}
    (hG : ∀ θ, |g θ| ≤ G₀) (hB : ∀ θ, |ψ θ| ≤ B) (a b ε : ℝ)
    (hω : ∀ θ, |g (θ - ε) - g θ| ≤ ω) :
    |(∫ θ in a..b, g θ * ψ (ε + θ)) - ∫ θ in a..b, g θ * ψ θ| ≤
      ω * B * |b - a| + 2 * (G₀ * B * |ε|) := by
  have hG0 : 0 ≤ G₀ := (abs_nonneg _).trans (hG 0)
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  have hω0 : 0 ≤ ω := (abs_nonneg _).trans (hω 0)
  set h : ℝ → ℝ := fun θ => g (θ - ε) * ψ θ with hh
  have hhc : Continuous h := (hg.comp (continuous_id.sub continuous_const)).mul hψ
  have hint : ∀ c d : ℝ, IntervalIntegrable h volume c d := fun c d => hhc.intervalIntegrable c d
  have hgψ : Continuous fun θ => g θ * ψ θ := hg.mul hψ
  have step1 : ∫ θ in a..b, g θ * ψ (ε + θ) = ∫ θ in ε + a..ε + b, h θ := by
    rw [← intervalIntegral.integral_comp_add_left h ε]
    refine intervalIntegral.integral_congr fun θ _ => ?_
    simp only [hh, add_sub_cancel_left]
  have step2 : ∫ θ in ε + a..ε + b, h θ =
      (∫ θ in ε + a..a, h θ) + (∫ θ in a..b, h θ) + ∫ θ in b..ε + b, h θ := by
    rw [intervalIntegral.integral_add_adjacent_intervals (hint _ _) (hint _ _),
      intervalIntegral.integral_add_adjacent_intervals (hint _ _) (hint _ _)]
  have hb1 : |∫ θ in ε + a..a, h θ| ≤ G₀ * B * |ε| := by
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := ε + a) (b := a) (f := h)
      (C := G₀ * B) fun θ _ => by
        rw [Real.norm_eq_abs, hh, abs_mul]
        exact mul_le_mul (hG _) (hB _) (abs_nonneg _) hG0
    simpa [abs_sub_comm] using this
  have hb2 : |∫ θ in b..ε + b, h θ| ≤ G₀ * B * |ε| := by
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := b) (b := ε + b) (f := h)
      (C := G₀ * B) fun θ _ => by
        rw [Real.norm_eq_abs, hh, abs_mul]
        exact mul_le_mul (hG _) (hB _) (abs_nonneg _) hG0
    simpa using this
  have hb3 : |(∫ θ in a..b, h θ) - ∫ θ in a..b, g θ * ψ θ| ≤ ω * B * |b - a| := by
    rw [← intervalIntegral.integral_sub (hint _ _) (hgψ.intervalIntegrable _ _)]
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := b)
      (f := fun θ => h θ - g θ * ψ θ) (C := ω * B) fun θ _ => by
        rw [Real.norm_eq_abs, hh]
        have : g (θ - ε) * ψ θ - g θ * ψ θ = (g (θ - ε) - g θ) * ψ θ := by ring
        rw [this, abs_mul]
        exact mul_le_mul (hω _) (hB _) (abs_nonneg _) hω0
    simpa using this
  rw [step1, step2]
  have e : (∫ θ in ε + a..a, h θ) + (∫ θ in a..b, h θ) + (∫ θ in b..ε + b, h θ) -
      ∫ θ in a..b, g θ * ψ θ =
      (∫ θ in ε + a..a, h θ) + (∫ θ in b..ε + b, h θ) +
        ((∫ θ in a..b, h θ) - ∫ θ in a..b, g θ * ψ θ) := by ring
  rw [e]
  calc |(∫ θ in ε + a..a, h θ) + (∫ θ in b..ε + b, h θ) +
        ((∫ θ in a..b, h θ) - ∫ θ in a..b, g θ * ψ θ)|
      ≤ |∫ θ in ε + a..a, h θ| + |∫ θ in b..ε + b, h θ| +
        |(∫ θ in a..b, h θ) - ∫ θ in a..b, g θ * ψ θ| := abs_add_three _ _ _
    _ ≤ ω * B * |b - a| + 2 * (G₀ * B * |ε|) := by linarith

/-- The angular measure with density `g / ∫_α^{α+2π} g` on the period `(α, α + 2π]`. -/
noncomputable def densityMeasure (g : ℝ → ℝ) (α : ℝ) : Measure ℝ :=
  (ENNReal.ofReal (∫ θ in α..α + 2 * π, g θ))⁻¹ •
    (volume.restrict (Ioc α (α + 2 * π))).withDensity (fun θ => ENNReal.ofReal (g θ))

section

variable {g : ℝ → ℝ} (hg : Continuous g) (hg0 : ∀ θ, 0 ≤ g θ) (α : ℝ)

include hg hg0

lemma integral_densityMeasure (ψ : ℝ → ℝ) :
    ∫ θ, ψ θ ∂(densityMeasure g α) =
      (∫ θ in α..α + 2 * π, g θ)⁻¹ * ∫ θ in α..α + 2 * π, g θ * ψ θ := by
  have hle : α ≤ α + 2 * π := by linarith [Real.pi_pos]
  have hm0 : 0 ≤ ∫ θ in α..α + 2 * π, g θ :=
    intervalIntegral.integral_nonneg hle fun θ _ => hg0 θ
  have h1 : ∫ θ, ψ θ ∂((volume.restrict (Ioc α (α + 2 * π))).withDensity
      (fun θ => ENNReal.ofReal (g θ))) = ∫ θ in Ioc α (α + 2 * π), g θ * ψ θ := by
    rw [integral_withDensity_eq_integral_toReal_smul hg.measurable.ennreal_ofReal
      (Eventually.of_forall fun θ => ENNReal.ofReal_lt_top) ψ]
    refine integral_congr_ae (Eventually.of_forall fun θ => ?_)
    simp [ENNReal.toReal_ofReal (hg0 θ)]
  rw [densityMeasure, integral_smul_measure, h1, ENNReal.toReal_inv, ENNReal.toReal_ofReal hm0,
    smul_eq_mul, intervalIntegral.integral_of_le hle, intervalIntegral.integral_of_le hle]

lemma isProbabilityMeasure_densityMeasure (hm : 0 < ∫ θ in α..α + 2 * π, g θ) :
    IsProbabilityMeasure (densityMeasure g α) := by
  have hle : α ≤ α + 2 * π := by linarith [Real.pi_pos]
  constructor
  have hint : Integrable g (volume.restrict (Ioc α (α + 2 * π))) :=
    (hg.integrableOn_Icc (a := α) (b := α + 2 * π)).mono_set Ioc_subset_Icc_self
  rw [densityMeasure, smul_apply, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ, ← ofReal_integral_eq_lintegral_ofReal hint
      (Eventually.of_forall hg0), ← intervalIntegral.integral_of_le hle, smul_eq_mul]
  exact ENNReal.inv_mul_cancel (by simpa using hm) ENNReal.ofReal_ne_top

omit hg hg0 in
lemma densityMeasure_le {G₀ : ℝ} (hG : ∀ θ, g θ ≤ G₀) :
    densityMeasure g α ≤ ((ENNReal.ofReal (∫ θ in α..α + 2 * π, g θ))⁻¹ * ENNReal.ofReal G₀) •
      volume.restrict (Ioc α (α + 2 * π)) := by
  have hle' : (volume.restrict (Ioc α (α + 2 * π))).withDensity (fun θ => ENNReal.ofReal (g θ))
      ≤ ENNReal.ofReal G₀ • volume.restrict (Ioc α (α + 2 * π)) :=
    calc (volume.restrict (Ioc α (α + 2 * π))).withDensity (fun θ => ENNReal.ofReal (g θ))
        ≤ (volume.restrict (Ioc α (α + 2 * π))).withDensity (fun _ => ENNReal.ofReal G₀) :=
          withDensity_mono (Eventually.of_forall fun θ => ENNReal.ofReal_le_ofReal (hG θ))
      _ = ENNReal.ofReal G₀ • volume.restrict (Ioc α (α + 2 * π)) := withDensity_const _
  rw [densityMeasure, mul_smul]
  refine Measure.le_iff.2 fun s _ => ?_
  simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  gcongr
  exact hle' s

lemma translationContinuous_densityMeasure (hgc : HasCompactSupport g)
    (hm : 0 < ∫ θ in α..α + 2 * π, g θ) : TranslationContinuous (densityMeasure g α) := by
  set m := ∫ θ in α..α + 2 * π, g θ with hmdef
  obtain ⟨G₀, hG₀⟩ : ∃ G₀ : ℝ, ∀ θ, |g θ| ≤ G₀ := by
    obtain ⟨C, hC⟩ := hgc.exists_bound_of_continuous hg
    exact ⟨C, fun θ => by simpa using hC θ⟩
  have hG₀0 : 0 ≤ G₀ := (abs_nonneg _).trans (hG₀ 0)
  have huc : UniformContinuous g := hgc.uniformContinuous_of_continuous hg
  intro δ hδ
  have hπ := Real.pi_pos
  set ω₀ : ℝ := δ * m / (4 * π) with hω₀
  have hω₀pos : 0 < ω₀ := by positivity
  obtain ⟨η₁, hη₁, huc'⟩ := Metric.uniformContinuous_iff.1 huc ω₀ hω₀pos
  set η₂ : ℝ := δ * m / (4 * (G₀ + 1)) with hη₂
  have hη₂pos : 0 < η₂ := by positivity
  have hnhds : ∀ᶠ ε in 𝓝 (0 : ℝ), |ε| < min η₁ η₂ := by
    have := Metric.ball_mem_nhds (0 : ℝ) (lt_min hη₁ hη₂pos)
    filter_upwards [this] with ε hε
    simpa [Real.dist_eq] using hε
  filter_upwards [hnhds] with ε hε ψ hψ B hB
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  have hε1 : |ε| < η₁ := lt_of_lt_of_le hε (min_le_left _ _)
  have hε2 : |ε| < η₂ := lt_of_lt_of_le hε (min_le_right _ _)
  have hω : ∀ θ, |g (θ - ε) - g θ| ≤ ω₀ := by
    intro θ
    have : dist (θ - ε) θ < η₁ := by simpa [Real.dist_eq] using hε1
    exact (huc' this).le
  rw [integral_densityMeasure hg hg0 α (fun θ => ψ (ε + θ)), integral_densityMeasure hg hg0 α ψ,
    ← mul_sub, abs_mul, abs_of_pos (inv_pos.2 hm)]
  have key := shift_integral_bound hg hψ hG₀ hB α (α + 2 * π) ε hω
  have h2π : |α + 2 * π - α| = 2 * π := by
    rw [add_sub_cancel_left, abs_of_pos (by positivity)]
  rw [h2π] at key
  rw [inv_mul_le_iff₀ hm]
  have e1 : ω₀ * B * (2 * π) = δ * m * B / 2 := by
    rw [hω₀]; field_simp; ring
  have e2 : 2 * (G₀ * B * |ε|) ≤ δ * m * B / 2 := by
    have h1 : G₀ * |ε| ≤ (G₀ + 1) * η₂ :=
      mul_le_mul (by linarith) hε2.le (abs_nonneg _) (by linarith)
    have h2 : (G₀ + 1) * η₂ = δ * m / 4 := by rw [hη₂]; field_simp
    have h3 : G₀ * |ε| ≤ δ * m / 4 := h2 ▸ h1
    nlinarith [mul_le_mul_of_nonneg_right h3 hB0]
  calc |(∫ θ in α..α + 2 * π, g θ * ψ (ε + θ)) - ∫ θ in α..α + 2 * π, g θ * ψ θ|
      ≤ ω₀ * B * (2 * π) + 2 * (G₀ * B * |ε|) := key
    _ ≤ m * (δ * B) := by rw [e1]; nlinarith

end

end RationalBilliards
