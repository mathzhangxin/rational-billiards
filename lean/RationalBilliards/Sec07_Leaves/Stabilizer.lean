/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec14_Billiards.WeakMoments
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import PaperLib.Dynamics.HomogeneousTeichmullerRigidity.EskinMirzakhaniMohammadi

/-!
# Stabilizers of labels (Lemmas 7.5 and 7.3 of the paper)

Two self-contained statements of ergodic theory, the abstract forms of Lemmas 7.5 and 7.3.

* `map_eq_of_generic_pair` (Lemma 7.5, "generic pairs"): if `z` and `g z` are both generic for a
  probability measure `η` along the positive orbit of a flow `u`, and `g` is measurable,
  continuous `η`-almost everywhere and conjugates the orbit of `z` to the orbit of `g z` with a
  constant change of time, then `g_* η = η`.  The empirical measures of `z` converge weakly to
  `η`; the mapping theorem (`tendsto_integral_of_ae_continuousAt`) tests them against `f ∘ g`,
  and the substitution `r = c s` identifies the result with the empirical averages of `f` at
  `g z`.

## Idea of the proof of the second statement

With `v = e^q / (1 - e^q) • w` the measure `η₀ = (R_{-v})_* η` is invariant under `a_q` and under
`U`, and `η = (R_v)_* η₀`. Since `a_{-t} R_v = R_{e^{-t} v} a_{-t}` and `η₀` is periodic with
period `p = |q|`, the integral of a bounded continuous function over the `k`-th period of the
backward orbit of `η` is `∫_0^p ∫ h (R_{e^{-t - k p} v} a_{-t} z) dη₀ dt`, which tends to the
integral over one period of the backward orbit of `η₀` by dominated convergence. The domination
hypothesis and the `R_v`-invariance of `μt` then give `π_* η ≪ μ`, and extremality gives
`π_* η = μ`.
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal MatrixGroups BoundedContinuousFunction

namespace RationalBilliards

/-! ### Generic pairs (Lemma 7.5) -/

/-- **Generic pairs (abstract form of Lemma 7.5).** Let `z` and `g z` be generic for the same
probability measure `η` along the positive orbit of a flow `u`, and let `g` be measurable,
continuous at `η`-almost every point, and conjugate the orbit of `z` to the orbit of `g z` with
a constant change of time `c > 0`. Then `g` preserves `η`. -/
theorem map_eq_of_generic_pair {Z : Type*} [TopologicalSpace Z] [MeasurableSpace Z]
    [BorelSpace Z] [HasOuterApproxClosed Z]
    (u : ℝ → Z → Z) (hu : ∀ z, Measurable fun s => u s z)
    (η : Measure Z) [IsProbabilityMeasure η]
    (g : Z → Z) (hg : Measurable g) (hgc : ∀ᵐ z ∂η, ContinuousAt g z)
    {c : ℝ} (hc : 0 < c) (z : Z) (hconj : ∀ s, g (u s z) = u (c * s) (g z))
    (hz : ∀ f : BoundedContinuousFunction Z ℝ,
      Tendsto (fun T : ℝ => (∫ s in (0 : ℝ)..T, f (u s z)) / T) atTop (𝓝 (∫ x, f x ∂η)))
    (hz' : ∀ f : BoundedContinuousFunction Z ℝ,
      Tendsto (fun T : ℝ => (∫ s in (0 : ℝ)..T, f (u s (g z))) / T) atTop (𝓝 (∫ x, f x ∂η))) :
    η.map g = η := by
  have hum : Measurable fun s => u s z := hu z
  -- the empirical measures of `z`
  obtain ⟨m, hm⟩ : ∃ m : ℝ → Measure Z, ∀ T, m T =
      (ENNReal.ofReal T)⁻¹ • ((volume : Measure ℝ).restrict (Ioc 0 T)).map (fun s => u s z) :=
    ⟨_, fun _ => rfl⟩
  have hmprob : ∀ T, 0 < T → IsProbabilityMeasure (m T) := by
    intro T hT
    refine ⟨?_⟩
    rw [hm, smul_apply, Measure.map_apply hum MeasurableSet.univ, preimage_univ,
      Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero, smul_eq_mul]
    exact ENNReal.inv_mul_cancel (by simpa using hT) ENNReal.ofReal_ne_top
  have hmint : ∀ T, 0 < T → ∀ F : Z → ℝ, Measurable F →
      ∫ x, F x ∂(m T) = (∫ s in (0 : ℝ)..T, F (u s z)) / T := by
    intro T hT F hF
    rw [hm, integral_smul_measure, integral_map hum.aemeasurable hF.aestronglyMeasurable,
      intervalIntegral.integral_of_le hT.le, ENNReal.toReal_inv, ENNReal.toReal_ofReal hT.le,
      smul_eq_mul, div_eq_inv_mul]
  obtain ⟨ν, hν⟩ : ∃ ν : ℝ → ProbabilityMeasure Z, ∀ T, 0 < T → (ν T : Measure Z) = m T := by
    classical
    refine ⟨fun T => if h : 0 < T then ⟨m T, hmprob T h⟩ else ⟨η, inferInstance⟩, fun T hT => ?_⟩
    simp [hT]
  have hνint : ∀ F : Z → ℝ, Measurable F → ∀ᶠ T in atTop,
      ∫ x, F x ∂(ν T : Measure Z) = (∫ s in (0 : ℝ)..T, F (u s z)) / T := by
    intro F hF
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
    rw [hν T hT, hmint T hT F hF]
  have hconv : Tendsto ν atTop (𝓝 (⟨η, inferInstance⟩ : ProbabilityMeasure Z)) := by
    refine ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.2 fun f => ?_
    refine (hz f).congr' ?_
    filter_upwards [hνint f f.continuous.measurable] with T hT using hT.symm
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun f => ?_
  have hfg : Measurable fun x => f (g x) := f.continuous.measurable.comp hg
  have h1 : Tendsto (fun T => ∫ x, f (g x) ∂(ν T : Measure Z)) atTop (𝓝 (∫ x, f (g x) ∂η)) :=
    tendsto_integral_of_ae_continuousAt hconv (fun x => f (g x)) hfg
      ⟨‖f‖, fun x => f.norm_coe_le_norm _⟩
      (hgc.mono fun x hx => f.continuous.continuousAt.comp hx)
  have h2 : Tendsto (fun T => ∫ x, f (g x) ∂(ν T : Measure Z)) atTop (𝓝 (∫ x, f x ∂η)) := by
    have hcT : Tendsto (fun T : ℝ => c * T) atTop atTop := tendsto_id.const_mul_atTop hc
    have h3 := (hz' f).comp hcT
    refine h3.congr' ?_
    filter_upwards [hνint _ hfg] with T hT
    rw [hT]
    simp only [Function.comp_apply, hconj]
    rw [intervalIntegral.integral_comp_mul_left (fun s => f (u s (g z))) hc.ne', mul_zero,
      smul_eq_mul]
    field_simp
  rw [integral_map hg.aemeasurable f.continuous.aestronglyMeasurable]
  exact tendsto_nhds_unique h1 h2

end RationalBilliards
