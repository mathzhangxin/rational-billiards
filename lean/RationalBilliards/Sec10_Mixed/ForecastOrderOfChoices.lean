/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec11_Relative.InitialLaws

/-!
# The order of choices of Lemma 10.2

`ForecastWire.exists_choice`: "The order is to fix the compact bounds, take `u` large, and then
make the comparison errors and `|α|` small. This gives no uniform rate in the late visit index"
(tex 4402–4404).
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal MatrixGroups

namespace RationalBilliards
namespace ForecastWire

open StageChartsV2 StageForecastV3

variable {Z : Type} [MeasurableSpace Z] {ρ : Measure Z} [IsFiniteMeasure ρ] {W : ℕ → Z → ℝ}
  {Bst : ℝ}

/-- **The order of choices of Lemma 10.2** ("fix the compact bounds, take `u` large, and then
make the comparison errors and `|α|` small", tex 4402–4403): for compact constants
`M, K_g, K_l, K_r ≥ 0`, a rate `c_l > 0` and a target `r > 0`, there are a test length
`u ≥ u₀`, a comparison budget `e > 0` and a mass `m > 0` with
`2m + M (K_g e + K_l e^{-c_l u}) + K_r e ≤ r`. -/
theorem exists_choice (M Kg Kl Kr cl u₀ r : ℝ) (hM : 0 ≤ M) (hKg : 0 ≤ Kg) (hKl : 0 ≤ Kl)
    (hKr : 0 ≤ Kr) (hcl : 0 < cl) (hr : 0 < r) :
    ∃ u e m : ℝ, u₀ ≤ u ∧ 0 < u ∧ 0 < e ∧ 0 < m ∧
      (m + m) + (M * (Kg * e + Kl * Real.exp (-(cl * u))) + Kr * e) ≤ r := by
  set X := 4 * (M * Kl + 1) / r with hX
  have hX0 : 0 < X := by positivity
  refine ⟨max (max 1 u₀) (Real.log X / cl), r / (4 * (M * Kg + Kr + 1)), r / 8,
    (le_max_right 1 u₀).trans (le_max_left _ _),
    lt_of_lt_of_le one_pos ((le_max_left 1 u₀).trans (le_max_left _ _)),
    by positivity, by positivity, ?_⟩
  have hu : Real.log X ≤ cl * max (max 1 u₀) (Real.log X / cl) := by
    have := le_max_right (max 1 u₀) (Real.log X / cl)
    calc Real.log X = cl * (Real.log X / cl) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left this hcl.le
  have hE : Real.exp (-(cl * max (max 1 u₀) (Real.log X / cl))) ≤ r / (4 * (M * Kl + 1)) := by
    calc Real.exp (-(cl * max (max 1 u₀) (Real.log X / cl))) ≤ Real.exp (-(Real.log X)) :=
          Real.exp_le_exp.2 (by linarith)
      _ = X⁻¹ := by rw [Real.exp_neg, Real.exp_log hX0]
      _ = r / (4 * (M * Kl + 1)) := by rw [hX, inv_div]
  have h1 : M * Kl * Real.exp (-(cl * max (max 1 u₀) (Real.log X / cl))) ≤ r / 4 := by
    calc M * Kl * Real.exp (-(cl * max (max 1 u₀) (Real.log X / cl))) ≤
        M * Kl * (r / (4 * (M * Kl + 1))) := mul_le_mul_of_nonneg_left hE (by positivity)
      _ ≤ r / 4 := by
          rw [div_eq_mul_inv, div_eq_mul_inv]
          have hp : 0 < M * Kl + 1 := by positivity
          rw [mul_inv, ← mul_assoc, ← mul_assoc]
          have : M * Kl * r * 4⁻¹ * (M * Kl + 1)⁻¹ = r * 4⁻¹ * (M * Kl / (M * Kl + 1)) := by
            field_simp
          rw [this]
          have hq : M * Kl / (M * Kl + 1) ≤ 1 := by
            rw [div_le_one hp]; linarith
          nlinarith [mul_nonneg hr.le (by norm_num : (0 : ℝ) ≤ 4⁻¹)]
  have h2 : (M * Kg + Kr) * (r / (4 * (M * Kg + Kr + 1))) ≤ r / 4 := by
    have hp : 0 < M * Kg + Kr + 1 := by positivity
    have hq : (M * Kg + Kr) / (M * Kg + Kr + 1) ≤ 1 := by rw [div_le_one hp]; linarith
    have : (M * Kg + Kr) * (r / (4 * (M * Kg + Kr + 1))) =
        r / 4 * ((M * Kg + Kr) / (M * Kg + Kr + 1)) := by field_simp
    rw [this]
    nlinarith [hr.le]
  nlinarith [h1, h2]

end ForecastWire

end RationalBilliards
