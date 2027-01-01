/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Basic.FractionalMoment
import PaperLib.Dynamics.HomogeneousTeichmullerRigidity.EskinMirzakhaniMohammadi

/-!
# The tail bound (5.10) at a cut

End of the proof of the prefix estimate (Lemma 5.8).

The quotient factor `‖T̄_R‖` is at most `e^{(χ+ε/2)R}` outside a set of small probability `δ`,
and the other factor has a bounded `p`-th moment (`prefix_moment`), so by Markov's inequality it
exceeds `e^{εR/2}` with probability at most `C e^{-pεR/2}`.  Since
`{f g > e^{(χ+ε)R}} ⊆ {g > e^{(χ+ε/2)R}} ∪ {f > e^{εR/2}}`, subadditivity gives
`P {‖T_R S^{[j]}‖ > e^{(χ+ε)R}} ≤ δ + C e^{-pεR/2}` (`measure_prod_gt_le`).  No independence at
the cut is used, and only the factor with the moment bound has to be measurable.
-/

open MeasureTheory
open scoped ENNReal

namespace RationalBilliards

/-- abstract tail bound for a product: if `X ≤ f * g`, `f` has a bounded `p`-th moment and `g`
exceeds `exp ((χ + ε/2) R)` with probability at most `δ`, then `X` exceeds `exp ((χ + ε) R)`
with probability at most `δ + C exp (-(p ε R / 2))` -/
theorem measure_prod_gt_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {X f g : Ω → ℝ≥0∞} (hf : Measurable f) (hXfg : ∀ ω, X ω ≤ f ω * g ω) {p C χ ε R : ℝ}
    (hp : 0 < p) (hmom : ∫⁻ ω, f ω ^ p ∂μ ≤ ENNReal.ofReal C) {δ : ℝ≥0∞}
    (hg : μ {ω | ENNReal.ofReal (Real.exp ((χ + ε / 2) * R)) < g ω} ≤ δ) :
    μ {ω | ENNReal.ofReal (Real.exp ((χ + ε) * R)) < X ω} ≤
      δ + ENNReal.ofReal (C * Real.exp (-(p * ε * R / 2))) := by
  have hsub : {ω | ENNReal.ofReal (Real.exp ((χ + ε) * R)) < X ω} ⊆
      {ω | ENNReal.ofReal (Real.exp ((χ + ε / 2) * R)) < g ω} ∪
        {ω | ENNReal.ofReal (Real.exp (ε * R / 2)) < f ω} := by
    intro ω hω
    have hω' : ENNReal.ofReal (Real.exp ((χ + ε) * R)) < X ω := hω
    by_contra hcon
    rw [Set.mem_union, not_or] at hcon
    have h1 : g ω ≤ ENNReal.ofReal (Real.exp ((χ + ε / 2) * R)) := not_lt.1 hcon.1
    have h2 : f ω ≤ ENNReal.ofReal (Real.exp (ε * R / 2)) := not_lt.1 hcon.2
    have h3 : X ω ≤ ENNReal.ofReal (Real.exp ((χ + ε) * R)) := by
      refine (hXfg ω).trans ((mul_le_mul' h2 h1).trans_eq ?_)
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
      congr 2
      ring
    exact absurd hω' (not_lt.2 h3)
  -- Markov's inequality for the factor with the moment bound, at `t = exp (ε R / 2)`
  have hM := measure_gt_le_of_fractional_moment μ hf hp hmom (Real.exp_pos (ε * R / 2))
  have hC : C / Real.exp (ε * R / 2) ^ p = C * Real.exp (-(p * ε * R / 2)) := by
    rw [← Real.exp_mul, div_eq_mul_inv, ← Real.exp_neg]
    congr 2
    ring
  rw [hC] at hM
  exact (measure_mono hsub).trans ((measure_union_le _ _).trans (add_le_add hg hM))

end RationalBilliards
