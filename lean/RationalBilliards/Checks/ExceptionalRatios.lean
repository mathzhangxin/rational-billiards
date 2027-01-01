/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec15_LShape.Diagonals

/-!
# Check: the exceptional side ratios of [AEZ16, Theorem 1.7]

Paper v14, tex 5691–5699: "the side ratios in [AEZ16, Theorem 1.7 (ii)] lie outside the rational and
quadratic exceptions".  No theorem of the project depends on this file.

The axiom `AEZ16.weak_asymptotic_diagonals` for the table `Q(a, b)` excludes the pairs with
`LExceptional (1 / a) (1 / b)`.  Two tables that it excludes:

* `half`: `a = b = 1/2` (rational ratios);
* `golden`: `a = b = 2/(1 + √5)` (ratios in `ℚ(√5)`).

No `sorry`, no axiom.
-/

namespace RationalBilliards
namespace Chk

/-- `a = b = 1/2` is excluded -/
theorem half : LExceptional (1 / (1 / 2)) (1 / (1 / 2)) :=
  Or.inl ⟨⟨2, by norm_num⟩, ⟨2, by norm_num⟩⟩

/-- `a = b = 2/(1 + √5)` is excluded -/
theorem golden : LExceptional (1 / (2 / (1 + √5))) (1 / (2 / (1 + √5))) := by
  refine Or.inr ⟨5, by norm_num, ?_, 1/2, 1/2, 1/2, 1/2, ?_, ?_, ?_⟩
  · rintro ⟨r, hr⟩
    have : r ≤ 2 ∨ 3 ≤ r := by omega
    rcases this with h | h <;> nlinarith
  · push_cast; rw [one_div_div]; ring
  · push_cast; rw [one_div_div]; ring
  · push_cast; ring

end Chk
end RationalBilliards
