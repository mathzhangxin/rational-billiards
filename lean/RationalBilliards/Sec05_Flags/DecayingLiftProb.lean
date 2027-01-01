/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec05_Flags.PlaneBundle
import RationalBilliards.Sec05_Flags.RelativeExtension

/-!
# The decaying lift of a contracted plane (Proposition 5.3 (iii), probabilistic part)

Let `B : PlaneBundle Ω Z ι d k` be the bundle of `k`-planes over the base and `R : RelCocycle Ω d r`
the relative extension of the same absolute cocycle (`R.A = B.A`).  Over a plane `z` with base point
`x = π z` and frame `P`, the series
`κ_z v = -∑_{l ≥ 0} C(a_{-1}, a_{-l} x) A(a_{-l}, x) P v` (`RelCocycle.lift`) defines the backward
decaying lift.  This file proves the probabilistic statements of Proposition 5.3 (iii):

* `RelCocycle.ae_stepC_le`: the one-step shears along a backward orbit grow subexponentially
  almost surely (Borel–Cantelli from the exponential tails `RelCocycle.StepTails`).

The idea: by `PlaneBundle.backward_vec_le` and the rates of the volumes and of the exterior
norms, the transport over backward time `l` contracts the plane at rate `Λ - Λ' - ε` outside
mass `C e^{-cl}`; the shear at time `l` is at most `e^{βl}` outside mass `C e^{-cβl}`.  When both
hold from a time `L₀` on, the terms of the series are dominated by a geometric series from `L₀`
on, and the deterministic lemmas of `Sec05_Flags/DecayingLift.lean` apply (the first `L₀` terms only
need a
finite bound, or, for the norm of the lift, the Hodge bound on the unit diagonal step).

Vectors carry the sup norm; the Euclidean square norm is `w ⬝ᵥ w`.
-/

open MeasureTheory Filter Topology Matrix
open scoped ENNReal MatrixGroups

namespace RationalBilliards

namespace RelCocycle

/-! ### The shears along backward orbits -/

section Shear

variable {Ω : Type*} [MeasurableSpace Ω] [MulAction SL(2, ℝ) Ω] {d r : ℕ}
  (R : RelCocycle Ω d r)

/-- the exceptional probabilities of the shear at backward time `l` -/
private lemma stepC_mass (hΩ : ∀ g : SL(2, ℝ), Measurable fun x : Ω => g • x)
    (Good : Measure Ω → Prop) (hGood_prob : ∀ ρ, Good ρ → IsProbabilityMeasure ρ)
    (hGood_map : ∀ ρ, Good ρ → ∀ s : ℕ, Good (ρ.map fun x => SL2.aSL (-(s : ℝ)) • x))
    {C₁ c₁ : ℝ} (h : ∀ ρ : Measure Ω, Good ρ → ∀ t : ℝ, 0 ≤ t →
      ρ.real {x | t < Real.log (1 + entrySum (R.C (SL2.aSL (-1)) x))} ≤ C₁ * Real.exp (-c₁ * t))
    (ρ : Measure Ω) (hρ : Good ρ) (l : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    ρ.real {x | Real.exp t < entrySum (R.stepC x l)} ≤ C₁ * Real.exp (-c₁ * t) := by
  have hρp := hGood_prob ρ hρ
  have hρl := hGood_prob _ (hGood_map ρ hρ l)
  refine le_trans ?_ (h _ (hGood_map ρ hρ l) t ht)
  refine ENNReal.toReal_mono (measure_ne_top _ _) ?_
  refine le_trans (measure_mono ?_) (Measure.le_map_apply (hΩ _).aemeasurable _)
  intro x hx
  have hx' : Real.exp t < entrySum (R.C (SL2.aSL (-1)) (SL2.aSL (-(l : ℝ)) • x)) := hx
  change t < Real.log (1 + entrySum (R.C (SL2.aSL (-1)) (SL2.aSL (-(l : ℝ)) • x)))
  rw [Real.lt_log_iff_exp_lt (by linarith [Real.exp_pos t])]
  linarith

/-- almost sure subexponential growth of the one-step shears along backward orbits -/
theorem ae_stepC_le (hΩ : ∀ g : SL(2, ℝ), Measurable fun x : Ω => g • x)
    (Good : Measure Ω → Prop) (hGood_prob : ∀ ρ, Good ρ → IsProbabilityMeasure ρ)
    (hGood_map : ∀ ρ, Good ρ → ∀ s : ℕ, Good (ρ.map fun x => SL2.aSL (-(s : ℝ)) • x))
    (hstep : R.StepTails Good) (ρ : Measure Ω) (hρ : Good ρ) :
    ∀ᵐ x ∂ρ, ∀ β : ℝ, 0 < β → ∀ᶠ l : ℕ in Filter.atTop,
      entrySum (R.stepC x l) ≤ Real.exp (β * l) := by
  obtain ⟨C₁, c₁, hc₁, h⟩ := hstep
  have hρp := hGood_prob ρ hρ
  have hm : ∀ m : ℕ, ∀ᵐ x ∂ρ, ∀ᶠ l : ℕ in atTop,
      ¬ (Real.exp (1 / ((m : ℝ) + 1) * l) < entrySum (R.stepC x l)) := by
    intro m
    obtain ⟨β, hβdef⟩ : ∃ β : ℝ, β = 1 / ((m : ℝ) + 1) := ⟨_, rfl⟩
    have hβ : 0 < β := by
      rw [hβdef]
      positivity
    rw [← hβdef]
    have hr0 : 0 ≤ Real.exp (-(c₁ * β)) := (Real.exp_pos _).le
    have hr1 : Real.exp (-(c₁ * β)) < 1 := by
      rw [Real.exp_lt_one_iff]
      have := mul_pos hc₁ hβ
      linarith
    have hsum : Summable fun l : ℕ => |C₁| * Real.exp (-(c₁ * β)) ^ l :=
      (summable_geometric_of_lt_one hr0 hr1).mul_left _
    have hle : ∀ l : ℕ, ρ {x | Real.exp (β * l) < entrySum (R.stepC x l)} ≤
        ENNReal.ofReal (|C₁| * Real.exp (-(c₁ * β)) ^ l) := by
      intro l
      rw [← ofReal_measureReal (measure_ne_top _ _)]
      refine ENNReal.ofReal_le_ofReal
        ((R.stepC_mass hΩ Good hGood_prob hGood_map h ρ hρ l (t := β * l)
          (by positivity)).trans ?_)
      have e : -c₁ * (β * l) = l * -(c₁ * β) := by ring
      rw [← Real.exp_natCast_mul, e]
      exact mul_le_mul_of_nonneg_right (le_abs_self C₁) (Real.exp_pos _).le
    have hfin : ∑' l : ℕ, ρ {x | Real.exp (β * l) < entrySum (R.stepC x l)} ≠ ∞ := by
      refine ne_top_of_le_ne_top ?_ (tsum_le_tsum hle)
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun l => by positivity) hsum]
      exact ENNReal.ofReal_ne_top
    exact ae_eventually_notMem hfin
  rw [← ae_all_iff] at hm
  filter_upwards [hm] with x hx
  intro β hβ
  obtain ⟨m, hmβ⟩ := exists_nat_one_div_lt hβ
  filter_upwards [hx m] with l hl
  exact (not_lt.1 hl).trans
    (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hmβ.le (Nat.cast_nonneg l)))

end Shear

end RelCocycle

end RationalBilliards
