/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Strata.Moduli
import Mathlib.Probability.Kernel.Composition.MeasureComp

/-!
# Backward genericity of labels (abstract form of Corollary 4.5)

Let a probability measure `ν` on a space with an `SL(2, ℝ)` action be disintegrated over a space of
labels. If `ν`-almost every point is backward generic for a bounded function `h`, then for almost
every label the backward averages of the label converge on `h` (`tendsto_average_integral_real`,
dominated convergence; Corollary 4.5).
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal MatrixGroups

namespace RationalBilliards

/-! ### One label: real times -/

section Real

variable {Z : Type*} [MeasurableSpace Z] [MulAction SL(2, ℝ) Z]

private lemma measurable_backward (hact : Measurable fun p : ℝ × Z => SL2.aSL p.1 • p.2)
    (h : Z → ℝ) (hh : Measurable h) :
    Measurable fun p : ℝ × Z => h (SL2.aSL (-p.1) • p.2) := by
  have h1 : Measurable fun p : ℝ × Z => ((-p.1, p.2) : ℝ × Z) :=
    (measurable_fst.neg).prodMk measurable_snd
  have h2 := Measurable.comp (g := fun p : ℝ × Z => SL2.aSL p.1 • p.2)
    (f := fun p : ℝ × Z => ((-p.1, p.2) : ℝ × Z)) hact h1
  have h3 := Measurable.comp (g := h) hh h2
  simp only [Function.comp_def] at h3
  exact h3

/-- Fubini for the backward averages of a bounded measurable function. -/
theorem intervalIntegral_integral_backward_swap
    (hact : Measurable fun p : ℝ × Z => SL2.aSL p.1 • p.2)
    (θ : Measure Z) [IsFiniteMeasure θ] (h : Z → ℝ) (hh : Measurable h) {b : ℝ}
    (hb : ∀ z, |h z| ≤ b) (T : ℝ) :
    ∫ t in (0 : ℝ)..T, ∫ z, h (SL2.aSL (-t) • z) ∂θ =
      ∫ z, (∫ t in (0 : ℝ)..T, h (SL2.aSL (-t) • z)) ∂θ := by
  have hfin : IsFiniteMeasure ((volume : Measure ℝ).restrict (Set.uIoc 0 T)) :=
    ⟨by rw [Measure.restrict_apply_univ, Set.uIoc, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
  refine intervalIntegral_integral_swap (f := fun t z => h (SL2.aSL (-t) • z)) ?_
  refine Integrable.of_bound (C := b)
    (measurable_backward hact h hh).stronglyMeasurable.aestronglyMeasurable
    (Eventually.of_forall fun p => ?_)
  exact hb _

/-- **Dominated convergence for the averaged measures of one label (real times).**
If `θ`-almost every point is backward generic for the bounded measurable function `h`, with
limit `m`, then the integrals of `h` against the averaged measures
`(1/T) ∫_0^T (a_{-t})_* θ dt` tend to `m`. -/
theorem tendsto_average_integral_real
    (hact : Measurable fun p : ℝ × Z => SL2.aSL p.1 • p.2)
    (θ : Measure Z) [IsProbabilityMeasure θ] (h : Z → ℝ) (hh : Measurable h) {b : ℝ}
    (hb : ∀ z, |h z| ≤ b) (m : ℝ)
    (hgen : ∀ᵐ z ∂θ, Tendsto (fun T : ℝ => (∫ t in (0 : ℝ)..T, h (SL2.aSL (-t) • z)) / T)
      atTop (𝓝 m)) :
    Tendsto (fun T : ℝ => (∫ t in (0 : ℝ)..T, ∫ z, h (SL2.aSL (-t) • z) ∂θ) / T)
      atTop (𝓝 m) := by
  have hmeas := measurable_backward hact h hh
  -- the Birkhoff averages, as functions of the point
  have hFmeas : ∀ T : ℝ, 0 ≤ T →
      AEStronglyMeasurable (fun z => (∫ t in (0 : ℝ)..T, h (SL2.aSL (-t) • z)) / T) θ := by
    intro T hT
    have h1 : StronglyMeasurable fun z : Z =>
        ∫ t, h (SL2.aSL (-t) • z) ∂((volume : Measure ℝ).restrict (Set.Ioc 0 T)) :=
      hmeas.stronglyMeasurable.integral_prod_left'
        (μ := (volume : Measure ℝ).restrict (Set.Ioc 0 T))
    have h2 : (fun z : Z => (∫ t in (0 : ℝ)..T, h (SL2.aSL (-t) • z)) / T) =
        fun z : Z =>
          (∫ t, h (SL2.aSL (-t) • z) ∂((volume : Measure ℝ).restrict (Set.Ioc 0 T))) / T := by
      funext z
      rw [intervalIntegral.integral_of_le hT]
    rw [h2]
    exact (h1.measurable.div_const T).stronglyMeasurable.aestronglyMeasurable
  have hFbound : ∀ T : ℝ, 0 < T → ∀ z : Z,
      ‖(∫ t in (0 : ℝ)..T, h (SL2.aSL (-t) • z)) / T‖ ≤ b := by
    intro T hT z
    have h1 : ‖∫ t in (0 : ℝ)..T, h (SL2.aSL (-t) • z)‖ ≤ b * |T - 0| :=
      intervalIntegral.norm_integral_le_of_norm_le_const fun t _ => hb _
    rw [sub_zero, abs_of_pos hT] at h1
    rw [norm_div, Real.norm_of_nonneg hT.le, div_le_iff₀ hT]
    exact h1
  have hlim : Tendsto
      (fun T : ℝ => ∫ z, (∫ t in (0 : ℝ)..T, h (SL2.aSL (-t) • z)) / T ∂θ) atTop
      (𝓝 (∫ _z : Z, m ∂θ)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => b) ?_ ?_
      (integrable_const b) hgen
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT using hFmeas T hT
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
      exact Eventually.of_forall (hFbound T hT)
  have hconst : ∫ _z : Z, m ∂θ = m := by simp
  rw [hconst] at hlim
  refine hlim.congr fun T => ?_
  rw [intervalIntegral_integral_backward_swap hact θ h hh hb T, integral_div]

end Real

end RationalBilliards
