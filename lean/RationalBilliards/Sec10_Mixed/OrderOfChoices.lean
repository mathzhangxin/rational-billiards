/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec10_Mixed.GridNumbers
import RationalBilliards.Sec10_Mixed.ForecastNumbers

/-!
# The constants of a mixed stage, in the order of the choices

Paper, tex 4055–4070, 4158–4174, 4402–4404, 4452–4482.

* `exists_tests`: the constants `C_u, C_w` of the tests (10.4) for all block lengths at once;
* `exists_mixNums`: the packing constants of a stage, before the block length;
* `exists_mixLate`: the bound of `|α|` and the first late visit, after the block length.
-/

open Filter Topology Matrix Set
open scoped ENNReal NNReal

namespace RationalBilliards
namespace Sat17Mix

open StageMixedV6 Sat14Mix Sat15Mix Sat16Mix MixedAssembly

/-- **the constants of the tests are chosen before the block length** (tex 4305–4331): the meshes
`c = c_r = 1` and one pair `C_u, C_w` serve every tolerance `τ ≤ 1` and every bound `st ≤ s₁` -/
theorem exists_tests {sz s₁ rB fB xB g₀ Bq wB : ℝ} (hrB : 0 ≤ rB) (hfB : 0 ≤ fB) (hxB : 0 ≤ xB)
    (hg₀ : 0 < g₀) : ∃ Cu Cw : ℝ, 0 ≤ Cu ∧ 0 ≤ Cw ∧ ∀ (τ τr : ℝ) (b : Bool) (Nb : RowNums),
      0 < τ → τ ≤ 1 → Nb.sz = sz → Nb.st ≤ s₁ → Nb.rB = rB → Nb.fB = fB → Nb.xB = xB →
      TestNum ⟨1, 1, τ, Cu, Cw, b, τr⟩ Nb g₀ Bq wB := by
  refine ⟨|xB / g₀ + (wB * (sz * rB) * |Bq| + 1)|, |xB + (s₁ * rB + 1)|, abs_nonneg _,
    abs_nonneg _, ?_⟩
  rintro τ τr b ⟨aB, sz', st, rB', pB, yB, fB', xB', nB⟩ hτ hτ1 hsz hst hr hf hx
  dsimp only at hsz hst hr hf hx
  subst hsz hr hf hx
  have h0 : 0 < 1 + fB' * xB' := by positivity
  have hs : sigT ⟨1, 1, τ, |xB' / g₀ + (wB * (sz' * rB') * |Bq| + 1)|, |xB' + (s₁ * rB' + 1)|, b,
      τr⟩ ⟨aB, sz', st, rB', pB, yB, fB', xB', nB⟩ ≤ 1 := by
    show τ * min 1 1 / (1 + fB' * xB') ≤ 1
    rw [min_self, mul_one, div_le_one h0]
    nlinarith [mul_nonneg hfB hxB]
  refine ⟨one_pos, one_pos, ?_, ?_⟩
  · show _ * xB' / g₀ + _ ≤ |_| * 1
    rw [mul_one]
    refine le_trans ?_ (le_abs_self _)
    gcongr
    exact mul_le_of_le_one_left hxB hs
  · show _ * xB' + (st * rB' + 1) ≤ |_| * 1
    rw [mul_one]
    refine le_trans ?_ (le_abs_self _)
    gcongr
    exact mul_le_of_le_one_left hxB hs

/-- **the constants of a stage before the block length** (tex 4055–4070, 4402–4404): after the
compact bounds `C₁, C_s, C_p`, the tests, the meshes, the number `N` of coarse indices and the given
constants `c, a, R` of the chart grid -/
theorem exists_mixNums (d N : ℕ) (qb : Bool) {CJ C₁ Cs Cp Cu Cw cz ct c a R yS : ℝ} (hcz : 0 < cz)
    (hct : 0 < ct) (ha : 0 < a) : ∃ a₀ C C₀ Cα Rn Ccell Cgap : ℝ, 0 < a₀ ∧ 2 * a₀ < 1 ∧ 0 ≤ C ∧
      0 ≤ C₀ ∧ 1 ≤ Cα ∧ 0 ≤ Ccell ∧ c ≤ C ∧ a₀ ≤ a ∧ R ≤ C₀ ∧ (d : ℝ) ≤ C₀ ^ 2 ∧ d * C₁ < C₀ ∧
      yS ≤ C₀ ∧ Cp ^ 2 * C ≤ Cα ∧ 0 ≤ Rn ∧
      4 * (2 * (CJ * C₁ * Cu * Cp + C * C * Cα)) * (Cs * 1) * Real.exp 1 ≤ Rn * cz ∧
      4 * (2 * (CJ * C₁ * Cw + C * C * (1 + hSize Cs (CJ * C₁) Cu Cp 1))) * 1 ≤ Rn * ct ∧
      (N : ℝ) * ((2 * (Rn + 1) + 2) ^ (d * d) * (2 * (Rn + 1) + 2) ^ Sat13Mix.dimT qb d) ≤ Ccell ∧
      (N : ℝ) * (4 * ⌈Real.log Cα⌉₊ + 4) *
        (2 * (2 + 8 * d * C ^ 2 * Real.exp (Real.log Cα + 1)) + 2) ^ (d * d +
          Sat13Mix.dimT qb d) *
        (2 ^ d * (2 * (C₀ + C * a₀) / a₀) ^ d * (C + 1) ^ d) ≤ Cgap := by
  set a₀ := min a (1 / 4) with ha₀
  set C := max c 0 with hC
  set C₀ := |R| + d + |d * C₁| + |yS| + 1 with hC₀
  set Cα := max 1 (Cp ^ 2 * C) with hCα
  set r₁ := 4 * (2 * (CJ * C₁ * Cu * Cp + C * C * Cα)) * (Cs * 1) * Real.exp 1 with hr₁
  set r₂ := 4 * (2 * (CJ * C₁ * Cw + C * C * (1 + hSize Cs (CJ * C₁) Cu Cp 1))) * 1 with hr₂
  set Rn := |r₁| / cz + |r₂| / ct with hRn
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have h1 := abs_nonneg R
  have h2 := abs_nonneg (d * C₁)
  have h3 := abs_nonneg yS
  have hR0 : 0 ≤ Rn := by positivity
  refine ⟨a₀, C, C₀, Cα, Rn, _, _, lt_min ha (by norm_num), ?_, le_max_right _ _, by positivity,
    le_max_left _ _, ?_, le_max_left _ _, min_le_left _ _, ?_, ?_, ?_, ?_, le_max_right _ _, hR0, ?_,
    ?_, le_rfl, le_rfl⟩
  · have := min_le_right a (1 / 4); linarith
  · positivity
  · have := le_abs_self R; linarith
  · have h4 : (d : ℝ) + 1 ≤ C₀ := by linarith
    nlinarith
  · have := le_abs_self (d * C₁); linarith
  · have := le_abs_self yS; linarith
  · have h4 : r₁ ≤ |r₁| / cz * cz := by rw [div_mul_cancel₀ _ hcz.ne']; exact le_abs_self _
    have h5 : 0 ≤ |r₂| / ct * cz := by positivity
    calc r₁ ≤ |r₁| / cz * cz + |r₂| / ct * cz := by linarith
      _ = Rn * cz := by rw [hRn]; ring
  · have h4 : r₂ ≤ |r₂| / ct * ct := by rw [div_mul_cancel₀ _ hct.ne']; exact le_abs_self _
    have h5 : 0 ≤ |r₁| / cz * ct := by positivity
    calc r₂ ≤ |r₁| / cz * ct + |r₂| / ct * ct := by linarith
      _ = Rn * ct := by rw [hRn]; ring

/-- **the bound of `|α|` and the first late visit** (tex 4149–4150, 4166, 4402–4404), after the
block length `h`: `s₀` the smallness of the graphs, `ρ` the mesh of the cells of the plane data -/
theorem exists_mixLate {d A₁ A₂ Cs cz ct s₀ e₁ ρ : ℝ} (hs : 0 < s₀) (he : 0 < e₁) (hρ : 0 < ρ) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ Cs * 1 * δ ≤ e₁ ∧ ∀ᶠ j₀ : ℕ in atTop,
      Cs * (d * (cz * Real.exp (-(j₀ : ℝ)) * δ + ct * Real.exp (-(j₀ : ℝ)))) ≤ 1 / 2 ∧
      A₁ * (1 * Real.exp (-(j₀ : ℝ)) * δ) * Cs + A₂ * (1 * Real.exp (-(j₀ : ℝ))) ≤ s₀ ∧
      cz * Real.exp (-(j₀ : ℝ)) * δ + ct * Real.exp (-(j₀ : ℝ)) ≤ ρ := by
  obtain ⟨δ, h1, h2, h3, h4⟩ := exists_late_numbers (d := Cs * d) (a₁ := A₁ * Cs) (a₂ := A₂)
    (a₃ := Cs) (cz := cz) (ct := ct) hs he hρ (by norm_num : (0 : ℝ) < 1 / 2)
  refine ⟨δ, h1, h2, by rw [mul_one]; exact h3, h4.mono fun j₀ h => ⟨?_, ?_, h.2.2⟩⟩
  · rw [← mul_assoc]; exact h.1
  · refine le_trans (le_of_eq ?_) h.2.1; ring

end Sat17Mix
end RationalBilliards
