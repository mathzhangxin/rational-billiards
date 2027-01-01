/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec09_Counting.AveragedCounting

/-!
# The averaged contradiction ("order of choices")

After Lemma 9.7 the paper fixes `E`, `p₀` and the dimensional constants, then `γ` with the budget
`p₀ a / (8 (a + b))` for the mean loss, then `h`, then `N`. `averaged_contradiction'`: the counting
inequality `p₀ (a h - log 2) ⌊N / h⌋ ≤ 2 (a + b) N x_N + K` for all large `N` contradicts this
budget.
-/

namespace RationalBilliards

/-- `liminf_mean_loss_ge` with the counting inequality assumed only for large `N` -/
theorem liminf_mean_loss_ge_of_eventually {p₀ a b K : ℝ} {h : ℕ} (hh : 0 < h) (hp : 0 < p₀)
    (hab : 0 < a + b) (x : ℕ → ℝ) (hx : ∀ N, 0 ≤ x N)
    (hineq : ∀ᶠ N : ℕ in Filter.atTop,
      p₀ * (a * h - Real.log 2) * (N / h : ℕ) ≤ 2 * (a + b) * (N * x N) + K) :
    ∀ ε > 0, ∀ᶠ N : ℕ in Filter.atTop,
      p₀ * (a - Real.log 2 / h) / (2 * (a + b)) - ε ≤ x N := by
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.1 hineq
  -- the finitely many `N < N₁` are absorbed into the constant
  refine liminf_mean_loss_ge (K := |K| + |p₀ * (a * h - Real.log 2)| * N₁) hh hp hab x hx ?_
  intro N _
  have hx' : 0 ≤ 2 * (a + b) * (N * x N) :=
    mul_nonneg (mul_nonneg zero_le_two hab.le) (mul_nonneg (Nat.cast_nonneg N) (hx N))
  have hc : 0 ≤ |p₀ * (a * h - Real.log 2)| * N₁ :=
    mul_nonneg (abs_nonneg _) (Nat.cast_nonneg N₁)
  rcases le_or_gt N₁ N with hN | hN
  · have h1 := hN₁ N hN
    linarith [le_abs_self K]
  · have h1 : ((N / h : ℕ) : ℝ) ≤ N₁ := by
      exact_mod_cast (Nat.div_le_self N h).trans hN.le
    have h2 : p₀ * (a * h - Real.log 2) * (N / h : ℕ) ≤ |p₀ * (a * h - Real.log 2)| * N₁ :=
      (mul_le_mul_of_nonneg_right (le_abs_self _) (Nat.cast_nonneg _)).trans
        (mul_le_mul_of_nonneg_left h1 (abs_nonneg _))
    linarith [abs_nonneg K]

/-- **the averaged contradiction**, with the counting inequality assumed only for large `N`: it
is incompatible with a mean loss below the budget `p₀ a / (8 (a + b))` along arbitrarily large
`N` -/
theorem averaged_contradiction' {p₀ a b K : ℝ} {h : ℕ} (hh : 0 < h) (hp : 0 < p₀) (ha : 0 < a)
    (hb : 0 ≤ b) (hlog : Real.log 2 / h < a / 2) (x : ℕ → ℝ) (hx : ∀ N, 0 ≤ x N)
    (hineq : ∀ᶠ N : ℕ in Filter.atTop,
      p₀ * (a * h - Real.log 2) * (N / h : ℕ) ≤ 2 * (a + b) * (N * x N) + K)
    (hbudget : ∃ᶠ N : ℕ in Filter.atTop, x N < p₀ * a / (8 * (a + b))) : False := by
  have hab : 0 < a + b := by linarith
  have hε : 0 < p₀ * a / (8 * (a + b)) := div_pos (mul_pos hp ha) (by linarith)
  have hev := liminf_mean_loss_ge_of_eventually hh hp hab x hx hineq _ hε
  -- the lower bound exceeds twice the budget
  have hgap : 2 * (p₀ * a / (8 * (a + b))) < p₀ * (a - Real.log 2 / h) / (2 * (a + b)) := by
    have e : 2 * (p₀ * a / (8 * (a + b))) = p₀ * (a / 2) / (2 * (a + b)) := by
      field_simp
      ring
    rw [e]
    exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left (by linarith) hp) (by linarith)
  obtain ⟨N, hN1, hN2⟩ := (hbudget.and_eventually hev).exists
  linarith

end RationalBilliards
