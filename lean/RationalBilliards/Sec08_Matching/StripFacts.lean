/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec10_Mixed.ExperimentObjects

/-!
# Two facts for the strip estimates of Lemma 8.8

Measurable images of Borel sets are null measurable (Lusin;
`nullMeasurableSet_image_of_standardBorel`); "By the margin in the choice of `L`" the bound of tex
3528–3533 is small for large `u` (`margin_eventually`).
-/

open MeasureTheory Set Filter Matrix
open scoped ENNReal NNReal Topology

namespace RationalBilliards
namespace Sat8OrigStrip

/-- **Measurable images of Borel sets are universally measurable** (Lusin): for a measurable map
`f : X → Y` between standard Borel spaces and a measurable set `s ⊆ X`, the image `f '' s` is null
measurable for every finite measure on `Y`.  The image is analytic for a Polish topology
generating the σ-algebra of `Y` (`MeasurableSet.analyticSet_image`), and analytic sets are
universally measurable (`StratumMixed.Analytic.nullMeasurableSet_of_analyticSet`). -/
theorem nullMeasurableSet_image_of_standardBorel {X Y : Type*} [MeasurableSpace X]
    [StandardBorelSpace X] [MeasurableSpace Y] [StandardBorelSpace Y] {f : X → Y}
    (hf : Measurable f) {s : Set X} (hs : MeasurableSet s) (μ : Measure Y) [IsFiniteMeasure μ] :
    NullMeasurableSet (f '' s) μ := by
  let := upgradeStandardBorel Y
  exact StratumMixed.Analytic.nullMeasurableSet_of_analyticSet (hs.analyticSet_image hf) μ

/-- **"By the margin in the choice of `L`, the displayed bound is `o(e^{Λ_{k-1}R-(D_1+1)u})`
uniformly"** (tex 3531–3532), normalised by `e^{Λ_{k-1}R}`: with `R = Lu`,
`L(λ_{k-1} - λ_k) > D_1 + 2` and `2εL < 1/2` (the signs of `L`, `ε` are not needed) and any
`ζ ≤ e^{-(D_1+2)u}` ("Set
`ζ = e^{-(D_1+2)u}`", tex 3499), for all large `u` the transported bound
`2C₂(ζ e^{εLu} + e^{-(g-2ε)Lu})` is at most `e^{-(D_1+1)u}/4`.  (The factor `2` is the
continuity step "throughout a cell having this witness"; `1/4` is a choice of `c_* < 1/2`.) -/
theorem margin_eventually {D₁ L ε g C₂ : ℝ} (hLg : D₁ + 2 < L * g) (hεL : 2 * ε * L < 1 / 2) :
    ∀ᶠ u : ℕ in atTop, ∀ ζ : ℝ, 0 ≤ ζ → ζ ≤ Real.exp (-((D₁ + 2) * u)) →
      2 * C₂ * (ζ * Real.exp (ε * (L * u)) + Real.exp (-((g - 2 * ε) * (L * u)))) ≤
        Real.exp (-((D₁ + 1) * u)) / 4 := by
  -- `16 |C₂| e^{-u/2} ≤ 1` for large `u`
  have hlim : Tendsto (fun u : ℕ => 16 * |C₂| * Real.exp (-(u : ℝ) / 2)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun u : ℕ => -(u : ℝ) / 2) atTop atBot :=
      (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop).atBot_div_const
        (by norm_num : (0 : ℝ) < 2)
    have h2 := (Real.tendsto_exp_atBot.comp h1).const_mul (16 * |C₂|)
    rw [mul_zero] at h2
    exact h2
  filter_upwards [hlim.eventually (ge_mem_nhds one_pos)] with u hu ζ hζ0 hζ
  set U : ℝ := (u : ℝ) with hU
  have hU0 : 0 ≤ U := Nat.cast_nonneg u
  -- the two terms are at most `e^{-(D₁ + 3/2) u}`
  have hεLU : ε * (L * U) ≤ U / 4 := by
    have : ε * L ≤ 1 / 4 := by linarith
    calc ε * (L * U) = (ε * L) * U := by ring
      _ ≤ (1 / 4) * U := mul_le_mul_of_nonneg_right this hU0
      _ = U / 4 := by ring
  have hT1 : ζ * Real.exp (ε * (L * U)) ≤ Real.exp (-((D₁ + 3 / 2) * U)) := by
    calc ζ * Real.exp (ε * (L * U)) ≤ Real.exp (-((D₁ + 2) * U)) * Real.exp (ε * (L * U)) :=
          mul_le_mul_of_nonneg_right hζ (Real.exp_pos _).le
      _ = Real.exp (-((D₁ + 2) * U) + ε * (L * U)) := (Real.exp_add _ _).symm
      _ ≤ Real.exp (-((D₁ + 3 / 2) * U)) := Real.exp_le_exp.2 (by nlinarith)
  have hT2 : Real.exp (-((g - 2 * ε) * (L * U))) ≤ Real.exp (-((D₁ + 3 / 2) * U)) := by
    refine Real.exp_le_exp.2 ?_
    have h1 : (D₁ + 2) * U ≤ L * g * U := mul_le_mul_of_nonneg_right hLg.le hU0
    have h2 : 2 * (ε * (L * U)) ≤ U / 2 := by linarith
    nlinarith
  set E : ℝ := Real.exp (-((D₁ + 3 / 2) * U)) with hE
  have hsplit : Real.exp (-((D₁ + 1) * U)) = Real.exp (U / 2) * E := by
    rw [hE, ← Real.exp_add]; congr 1; ring
  have hX0 : 0 ≤ ζ * Real.exp (ε * (L * U)) + Real.exp (-((g - 2 * ε) * (L * U))) := by
    positivity
  have hX : ζ * Real.exp (ε * (L * U)) + Real.exp (-((g - 2 * ε) * (L * U))) ≤ 2 * E := by
    linarith
  have hC : 2 * C₂ * (ζ * Real.exp (ε * (L * U)) + Real.exp (-((g - 2 * ε) * (L * U)))) ≤
      2 * |C₂| * (2 * E) := by
    calc _ ≤ 2 * |C₂| * (ζ * Real.exp (ε * (L * U)) +
          Real.exp (-((g - 2 * ε) * (L * U)))) :=
          mul_le_mul_of_nonneg_right (by linarith [le_abs_self C₂]) hX0
      _ ≤ 2 * |C₂| * (2 * E) := mul_le_mul_of_nonneg_left hX (by positivity)
  -- `16 |C₂| e^{-u/2} ≤ 1` gives `4 |C₂| E ≤ e^{-(D₁+1)u}/4`
  have hu' : 16 * |C₂| * Real.exp (-U / 2) ≤ 1 := hu
  have hE0 : 0 ≤ E := (Real.exp_pos _).le
  have hexp : Real.exp (-U / 2) * Real.exp (U / 2) = 1 := by
    rw [← Real.exp_add, show -U / 2 + U / 2 = 0 by ring, Real.exp_zero]
  have key : 16 * |C₂| * E ≤ Real.exp (U / 2) * E := by
    have h := mul_le_mul_of_nonneg_right hu' (mul_nonneg (Real.exp_pos (U / 2)).le hE0)
    calc 16 * |C₂| * E = 16 * |C₂| * Real.exp (-U / 2) * (Real.exp (U / 2) * E) := by
          rw [show 16 * |C₂| * Real.exp (-U / 2) * (Real.exp (U / 2) * E) =
            16 * |C₂| * (Real.exp (-U / 2) * Real.exp (U / 2)) * E by ring, hexp, mul_one]
      _ ≤ 1 * (Real.exp (U / 2) * E) := h
      _ = Real.exp (U / 2) * E := one_mul _
  rw [hsplit]
  linarith

end Sat8OrigStrip
end RationalBilliards
