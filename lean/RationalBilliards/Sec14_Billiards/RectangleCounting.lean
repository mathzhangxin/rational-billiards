/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec15_LShape.Statements
import RationalBilliards.Sec14_Billiards.RectAsymptotic

/-!
# Counting for rectangles

`Table.rect_asymptotic`: for the rectangle with sides `a`, `b` the counting function is asymptotic
to `3/(8πab) R²`, by counting coprime pairs (Remark 1.5 (3)). The theorems of the introduction are
in `Main.lean`; the constants are `Sat18Cnt.ccyl μ N`, that is `c_cyl(μ)` with
`π c_cyl(μ) = ∫ N_Y(1) dμ(Y)`, and `Sat18Cnt.CQ`. Paper: tex 268–281.
-/

open Filter Topology Real

namespace RationalBilliards

/-! ### Proposition 14.3 and Theorem 1.4: rational billiards -/

/-- **Remark 1.5 (3), Example 14.4.** For the `a × b` rectangle, `N_Q(R) ~ 3 R^2 / (8 π a b)`.

Proved in `Sec14_Billiards/RectFold.lean`, `Sec14_Billiards/RectOrbit.lean`,
`Sec14_Billiards/RectPeriodic.lean`, `Sec14_Billiards/RectFamilies.lean`,
`Sec14_Billiards/RectCount.lean` and `Sec14_Billiards/RectAsymptotic.lean`: the periodic families of
the rectangle are in
bijection with the pairs of coprime natural numbers `(m, n)`, the family of `(m, n)` having
primitive length `√((2 a m)² + (2 b n)²)`; the count of coprime pairs in an ellipse is taken
from PaperLib. -/
theorem Table.rect_asymptotic (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    Tendsto (fun R => ((Table.rect a b).N R : ℝ) / R ^ 2) atTop (𝓝 (3 / (8 * π * a * b))) :=
  Rect.rect_asymptotic ha hb

/-! ### Theorem 1.8: an L-shaped table with no power saving -/

/-- **Theorem 1.8 (i) and (ii)** (Theorem 15.1; the construction of Sections 15.1–15.3).

Proved in `Sec15_LShape/Statements.lean` from the external theorem [AEZ16, Theorem 1.7 (ii)], Lemma
15.2
(`hdiag : Table.LShape_N_eq_diagonalsStatement`) and the persistence of favorable models on open
sets (`hopen : Table.LShape_open_excessStatement`); both are proved (`Main.lean`). -/
theorem Table.LShape_noPowerSaving_core (hdiag : Table.LShape_N_eq_diagonalsStatement)
    (hopen : Table.LShape_open_excessStatement) :
    ∃ a b : ℝ, Liouville a ∧ Liouville b ∧
      0 < a - 3 / 8 ∧ a - 3 / 8 < 2 ^ (-44 : ℤ) ∧ 0 < b - 5 / 16 ∧ b - 5 / 16 < 2 ^ (-44 : ℤ) ∧
      (∀ C, Tendsto (fun R => ((Table.LShape a b).N R : ℝ) / R ^ 2) atTop (𝓝 C) →
        C = 5 / (4 * π)) ∧
      (∃ᶠ m : ℕ in atTop,
        ((Table.LShape a b).N ((2 : ℝ) ^ m) : ℝ) > (5 / (4 * π) + 1 / m) * 4 ^ m) :=
  Table.LShape_noPowerSaving_core' hdiag hopen

/-- **Theorem 1.8.** There are Liouville numbers `a, b` with `0 < a - 3/8 < 2^{-44}` and
`0 < b - 5/16 < 2^{-44}` such that for `Q = Q(a, b)`:
(i) if `N_Q(R)/R^2` converges, its limit is `5/(4π)`;
(ii) `N_Q(2^m) > (5/(4π) + 1/m) 4^m` for infinitely many `m`;
and in particular there are no `C` and `δ > 0` with `N_Q(R) = C R^2 + O(R^{2-δ})`.

The last clause is proved here from (i) and (ii). `hdiag`, `hopen`: Lemma 15.2 and the open excess
statement (both are proved). -/
theorem Table.LShape_noPowerSaving (hdiag : Table.LShape_N_eq_diagonalsStatement)
    (hopen : Table.LShape_open_excessStatement) :
    ∃ a b : ℝ, Liouville a ∧ Liouville b ∧
      0 < a - 3 / 8 ∧ a - 3 / 8 < 2 ^ (-44 : ℤ) ∧ 0 < b - 5 / 16 ∧ b - 5 / 16 < 2 ^ (-44 : ℤ) ∧
      (∀ C, Tendsto (fun R => ((Table.LShape a b).N R : ℝ) / R ^ 2) atTop (𝓝 C) →
        C = 5 / (4 * π)) ∧
      (∃ᶠ m : ℕ in atTop,
        ((Table.LShape a b).N ((2 : ℝ) ^ m) : ℝ) > (5 / (4 * π) + 1 / m) * 4 ^ m) ∧
      ¬ ∃ C δ : ℝ, 0 < δ ∧
        (fun R => ((Table.LShape a b).N R : ℝ) - C * R ^ 2) =O[atTop] (fun R => R ^ (2 - δ)) := by
  obtain ⟨a, b, ha, hb, h1, h2, h3, h4, hi, hii⟩ := Table.LShape_noPowerSaving_core hdiag hopen
  exact ⟨a, b, ha, hb, h1, h2, h3, h4, hi, hii, not_powerSaving_of_excess hi hii⟩

/-! ### Theorem 1.9 (no prescribed rate), part (i) -/

/-- **Theorem 1.9 (i)** (Theorem 15.11, table part; Section 15.4). For every `ρ : [1, ∞) → (0, 1]`
tending to `0` there is an L-shaped table `Q(a, b)` such that for every `c ∈ ℝ`,
`limsup_{R→∞} |N_Q(R)/R^2 - c| / ρ(R) = ∞`.  `hdiag`, `hopen`: as in Theorem 1.8. -/
theorem Table.LShape_noPrescribedRate (hdiag : Table.LShape_N_eq_diagonalsStatement)
    (hopen : Table.LShape_open_excessStatement) (ρ : ℝ → ℝ) (hρ : ∀ R, 1 ≤ R → 0 < ρ R ∧ ρ R ≤ 1)
    (hρ0 : Tendsto ρ atTop (𝓝 0)) :
    ∃ a b : ℝ, 0 < a ∧ a < 1 ∧ 0 < b ∧ b < 1 ∧ ∀ c : ℝ,
      ¬ IsBoundedUnder (· ≤ ·) atTop
        (fun R => |((Table.LShape a b).N R : ℝ) / R ^ 2 - c| / ρ R) :=
  Table.LShape_noPrescribedRate' hdiag hopen ρ hρ hρ0

end RationalBilliards
