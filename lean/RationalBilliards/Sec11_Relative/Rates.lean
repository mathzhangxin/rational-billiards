/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.Tactic.Positivity

/-!
# The relative directions: the rates of Proposition 11.1

At the last positive stage `n` the plane `S` of relative directions is the whole kernel `K` almost
surely (Proposition 11.1). The arithmetic of the proof: the incidence rate `2 + n + s + Λ_n`
(`relIncRate`), the description rate `n + s - Λ_n` (`relDescRate`), "The gap is `2 + 2Λ_n`,
including for `n = 0`" (`rel_rate_gap`, `rel_rate_gap_pos`), and Remark 11.7
(`rel_rates_rank_one`).
-/

open MeasureTheory

namespace RationalBilliards

namespace RelDirections

/-- the incidence rate of Proposition 11.1: `2 + n + s + Λ_n` ("Use (9.x) with
`dim D = 2 + n + s` to get incidence rate at least `2 + n + s + Λ_n`") -/
def relIncRate (n s : ℕ) (Λ : ℕ → ℝ) : ℝ := 2 + n + s + Λ n

/-- the description rate of Proposition 11.1: `n + s - Λ_n` ("there are at most
`C e^{(n + s - Λ_n + ε) h}` matrices … gives upper rate `n + s - Λ_n`, up to small losses") -/
def relDescRate (n s : ℕ) (Λ : ℕ → ℝ) : ℝ := n + s - Λ n

/-- "The gap is `2 + 2Λ_n`, including for `n = 0` with `Λ_0 = 0`." -/
theorem rel_rate_gap (n s : ℕ) (Λ : ℕ → ℝ) :
    relIncRate n s Λ - relDescRate n s Λ = 2 + 2 * Λ n := by
  unfold relIncRate relDescRate
  ring

/-- the gap is positive: `Λ_n = λ_1 + ⋯ + λ_n ≥ 0` -/
theorem rel_rate_gap_pos (n s : ℕ) (Λ : ℕ → ℝ) (hΛ : 0 ≤ Λ n) :
    0 < relIncRate n s Λ - relDescRate n s Λ := by
  rw [rel_rate_gap]
  linarith

/-- Remark 11.7 (rank one): for `n = 0` the rates are `s + 2` and `s`. -/
theorem rel_rates_rank_one (s : ℕ) (Λ : ℕ → ℝ) (hΛ0 : Λ 0 = 0) :
    relIncRate 0 s Λ = s + 2 ∧ relDescRate 0 s Λ = s := by
  unfold relIncRate relDescRate
  rw [hΛ0]
  constructor <;> push_cast <;> ring

end RelDirections

end RationalBilliards
