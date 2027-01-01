/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# The trapezoid rule and a first-order Euler–Maclaurin bound

For a twice differentiable `F : ℝ → ℂ`,

* `trapezoid_bound`: `‖∫_a^b F - (b - a)/2 (F a + F b)‖ ≤ (b - a)²/8 ∫_a^b ‖F''‖`;
* `euler_maclaurin_bound`: for a progression of step `h > 0` starting at `a`,
  `‖h ∑_{j ≥ 0} F (a + j h) - ∫_a^∞ F - (h/2) F a‖ ≤ (h²/8) ∫_a^∞ ‖F''‖`.

These replace the Mellin transforms in the proof of Lemma 15.7 of the paper
(Section 15.2).
-/

open Set Filter Topology MeasureTheory intervalIntegral

namespace RationalBilliards

/-- The trapezoid rule with the Peano kernel `(x - a)(b - x)/2`. -/
theorem trapezoid_identity {F F' F'' : ℝ → ℂ} {a b : ℝ} (hab : a ≤ b)
    (hF : ∀ x ∈ Icc a b, HasDerivAt F (F' x) x) (hF' : ∀ x ∈ Icc a b, HasDerivAt F' (F'' x) x)
    (hc : ContinuousOn F'' (Icc a b)) :
    ∫ x in a..b, ((((x - a) * (b - x) / 2 : ℝ)) : ℂ) * F'' x =
      (b - a) / 2 * (F a + F b) - ∫ x in a..b, F x := by
  have huIcc : uIcc a b = Icc a b := uIcc_of_le hab
  have hF'c : ContinuousOn F' (Icc a b) := fun x hx => (hF' x hx).continuousAt.continuousWithinAt
  have hF'' : IntervalIntegrable F'' volume a b := by
    apply ContinuousOn.intervalIntegrable; rwa [huIcc]
  have hF'i : IntervalIntegrable F' volume a b := by
    apply ContinuousOn.intervalIntegrable; rwa [huIcc]
  -- first integration by parts
  have h1 : ∫ x in a..b, ((((x - a) * (b - x) / 2 : ℝ)) : ℂ) * F'' x =
      -∫ x in a..b, ((((a + b) / 2 - x : ℝ)) : ℂ) * F' x := by
    have hK : ∀ x ∈ uIcc a b,
        HasDerivAt (fun x : ℝ => ((((x - a) * (b - x) / 2 : ℝ)) : ℂ))
          ((((a + b) / 2 - x : ℝ)) : ℂ) x := by
      intro x _
      have h : HasDerivAt (fun x : ℝ => (x - a) * (b - x) / 2) ((a + b) / 2 - x) x := by
        have h1 : HasDerivAt (fun x : ℝ => x - a) 1 x := (hasDerivAt_id x).sub_const a
        have h2 : HasDerivAt (fun x : ℝ => b - x) (-1) x := (hasDerivAt_id x).const_sub b
        convert (h1.mul h2).div_const 2 using 1
        ring
      exact h.ofReal_comp
    have hK' : IntervalIntegrable (fun x : ℝ => ((((a + b) / 2 - x : ℝ)) : ℂ)) volume a b :=
      Continuous.intervalIntegrable (by fun_prop) _ _
    have := integral_mul_deriv_eq_deriv_mul hK (fun x hx => hF' x (huIcc ▸ hx)) hK' hF''
    rw [this]
    simp
  -- second integration by parts
  have h2 : ∫ x in a..b, ((((a + b) / 2 - x : ℝ)) : ℂ) * F' x =
      -((b - a) / 2 * (F a + F b)) + ∫ x in a..b, F x := by
    have hK : ∀ x ∈ uIcc a b,
        HasDerivAt (fun x : ℝ => ((((a + b) / 2 - x : ℝ)) : ℂ)) (((-1 : ℝ)) : ℂ) x := by
      intro x _
      have h : HasDerivAt (fun x : ℝ => (a + b) / 2 - x) (-1) x :=
        (hasDerivAt_id x).const_sub _
      exact h.ofReal_comp
    have hK' : IntervalIntegrable (fun _ : ℝ => (((-1 : ℝ)) : ℂ)) volume a b :=
      intervalIntegrable_const
    have := integral_mul_deriv_eq_deriv_mul hK (fun x hx => hF x (huIcc ▸ hx)) hK' hF'i
    rw [this]
    have h3 : ∫ x in a..b, (((-1 : ℝ)) : ℂ) * F x = -∫ x in a..b, F x := by
      rw [← intervalIntegral.integral_neg]
      congr 1
      ext x
      push_cast
      ring
    rw [h3]
    push_cast
    ring
  rw [h1, h2]
  ring

/-- **The trapezoid rule**:
`‖∫_a^b F - (b - a)/2 (F a + F b)‖ ≤ (b - a)²/8 ∫_a^b ‖F''‖`. -/
theorem trapezoid_bound {F F' F'' : ℝ → ℂ} {a b : ℝ} (hab : a ≤ b)
    (hF : ∀ x ∈ Icc a b, HasDerivAt F (F' x) x) (hF' : ∀ x ∈ Icc a b, HasDerivAt F' (F'' x) x)
    (hc : ContinuousOn F'' (Icc a b)) :
    ‖(∫ x in a..b, F x) - (b - a) / 2 * (F a + F b)‖ ≤
      (b - a) ^ 2 / 8 * ∫ x in a..b, ‖F'' x‖ := by
  have huIcc : uIcc a b = Icc a b := uIcc_of_le hab
  have hid := trapezoid_identity hab hF hF' hc
  have heq : (∫ x in a..b, F x) - (b - a) / 2 * (F a + F b) =
      -∫ x in a..b, ((((x - a) * (b - x) / 2 : ℝ)) : ℂ) * F'' x := by
    rw [hid]; ring
  rw [heq, norm_neg]
  have hF''n : IntervalIntegrable (fun x => ‖F'' x‖) volume a b := by
    apply ContinuousOn.intervalIntegrable
    rw [huIcc]
    exact hc.norm
  calc ‖∫ x in a..b, ((((x - a) * (b - x) / 2 : ℝ)) : ℂ) * F'' x‖
      ≤ ∫ x in a..b, ‖((((x - a) * (b - x) / 2 : ℝ)) : ℂ) * F'' x‖ :=
        norm_integral_le_integral_norm hab
    _ ≤ ∫ x in a..b, (b - a) ^ 2 / 8 * ‖F'' x‖ := by
        refine integral_mono_on hab ?_ (hF''n.const_mul _) fun x hx => ?_
        · apply ContinuousOn.intervalIntegrable
          rw [huIcc]
          exact ((Complex.continuous_ofReal.comp (by fun_prop)).continuousOn.mul hc).norm
        · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
          have h1 : 0 ≤ (x - a) * (b - x) := mul_nonneg (by linarith [hx.1]) (by linarith [hx.2])
          rw [abs_of_nonneg (by positivity)]
          nlinarith [sq_nonneg ((x - a) - (b - x))]
    _ = (b - a) ^ 2 / 8 * ∫ x in a..b, ‖F'' x‖ := by
        rw [intervalIntegral.integral_const_mul]

/-- **A first-order Euler–Maclaurin bound** on a progression of step `h` starting at `a`. -/
theorem euler_maclaurin_bound {F F' F'' : ℝ → ℂ} {a h : ℝ} (hh : 0 < h)
    (hF : ∀ x ∈ Ici a, HasDerivAt F (F' x) x) (hF' : ∀ x ∈ Ici a, HasDerivAt F' (F'' x) x)
    (hc : ContinuousOn F'' (Ici a)) (hint : IntegrableOn F (Ioi a))
    (hint'' : IntegrableOn F'' (Ioi a)) (hsum : Summable fun j : ℕ => F (a + j * h))
    (hlim : Tendsto F atTop (𝓝 0)) :
    ‖h * ∑' j : ℕ, F (a + j * h) - (∫ x in Ioi a, F x) - h / 2 * F a‖ ≤
      h ^ 2 / 8 * ∫ x in Ioi a, ‖F'' x‖ := by
  set x : ℕ → ℝ := fun j => a + j * h with hx
  have hxmono : ∀ j, x j ≤ x (j + 1) := fun j => by
    simp only [hx]; push_cast; nlinarith
  have hxa : ∀ j, a ≤ x j := fun j => by
    simp only [hx]; have : (0 : ℝ) ≤ j * h := by positivity
    linarith
  have hx0 : x 0 = a := by simp [hx]
  have hFc : ContinuousOn F (Ici a) := fun y hy => (hF y hy).continuousAt.continuousWithinAt
  have hsubIcc : ∀ j, Icc (x j) (x (j + 1)) ⊆ Ici a := fun j y hy => (hxa j).trans hy.1
  have hFi : ∀ j, IntervalIntegrable F volume (x j) (x (j + 1)) := fun j => by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le (hxmono j)]
    exact hFc.mono (hsubIcc j)
  have hF''i : ∀ j, IntervalIntegrable (fun y => ‖F'' y‖) volume (x j) (x (j + 1)) := fun j => by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le (hxmono j)]
    exact (hc.mono (hsubIcc j)).norm
  -- the error on each interval
  have herr : ∀ j, ‖(∫ y in x j..x (j + 1), F y) - h / 2 * (F (x j) + F (x (j + 1)))‖ ≤
      h ^ 2 / 8 * ∫ y in x j..x (j + 1), ‖F'' y‖ := by
    intro j
    have hd : x (j + 1) - x j = h := by simp only [hx]; push_cast; ring
    have hd' : ((x (j + 1) : ℂ)) - (x j : ℂ) = (h : ℂ) := by
      rw [← Complex.ofReal_sub, hd]
    have := trapezoid_bound (hxmono j) (fun y hy => hF y (hsubIcc j hy))
      (fun y hy => hF' y (hsubIcc j hy)) (hc.mono (hsubIcc j))
    rwa [hd, hd'] at this
  -- the finite identity
  have hfin : ∀ N : ℕ, h * ∑ j ∈ Finset.range N, F (x j) - (∫ y in a..x N, F y) - h / 2 * F a =
      -(∑ j ∈ Finset.range N,
        ((∫ y in x j..x (j + 1), F y) - h / 2 * (F (x j) + F (x (j + 1))))) -
        h / 2 * F (x N) := by
    intro N
    have h1 : ∑ j ∈ Finset.range N, ∫ y in x j..x (j + 1), F y = ∫ y in a..x N, F y := by
      rw [sum_integral_adjacent_intervals fun k _ => hFi k, hx0]
    have h2 : ∀ M : ℕ, ∑ j ∈ Finset.range M, (F (x j) + F (x (j + 1))) =
        2 * ∑ j ∈ Finset.range M, F (x j) - F a + F (x M) := by
      intro M
      induction M with
      | zero => simp [hx0]
      | succ M ih => rw [Finset.sum_range_succ, ih, Finset.sum_range_succ]; ring
    rw [Finset.sum_sub_distrib, h1, ← Finset.mul_sum, h2 N]
    ring
  have hbound : ∀ N : ℕ,
      ‖h * ∑ j ∈ Finset.range N, F (x j) - (∫ y in a..x N, F y) - h / 2 * F a‖ ≤
        h ^ 2 / 8 * (∫ y in Ioi a, ‖F'' y‖) + h / 2 * ‖F (x N)‖ := by
    intro N
    rw [hfin N]
    have h1 : ‖∑ j ∈ Finset.range N,
        ((∫ y in x j..x (j + 1), F y) - h / 2 * (F (x j) + F (x (j + 1))))‖ ≤
        h ^ 2 / 8 * ∫ y in a..x N, ‖F'' y‖ := by
      calc _ ≤ ∑ j ∈ Finset.range N, h ^ 2 / 8 * ∫ y in x j..x (j + 1), ‖F'' y‖ :=
            (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => herr j)
        _ = h ^ 2 / 8 * ∫ y in a..x N, ‖F'' y‖ := by
            rw [← Finset.mul_sum, sum_integral_adjacent_intervals fun k _ => hF''i k, hx0]
    have h2 : ∫ y in a..x N, ‖F'' y‖ ≤ ∫ y in Ioi a, ‖F'' y‖ := by
      rw [integral_of_le (hxa N)]
      exact setIntegral_mono_set hint''.norm (Eventually.of_forall fun y => norm_nonneg _)
        (Eventually.of_forall Ioc_subset_Ioi_self)
    have h3 : ‖h / 2 * F (x N)‖ = h / 2 * ‖F (x N)‖ := by
      rw [norm_mul]
      congr 1
      rw [show (h / 2 : ℂ) = ((h / 2 : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos (half_pos hh)]
    calc _ ≤ ‖∑ j ∈ Finset.range N,
          ((∫ y in x j..x (j + 1), F y) - h / 2 * (F (x j) + F (x (j + 1))))‖ +
          ‖h / 2 * F (x N)‖ := by
          rw [sub_eq_add_neg, ← neg_add]
          rw [norm_neg]
          exact norm_add_le _ _
      _ ≤ _ := by
          rw [h3]
          have := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ h ^ 2 / 8)
          linarith
  -- pass to the limit
  have hxtop : Tendsto x atTop atTop := by
    simp only [hx]
    exact tendsto_atTop_add_const_left _ _
      (tendsto_natCast_atTop_atTop.atTop_mul_const hh)
  have hl1 : Tendsto (fun N : ℕ => h * ∑ j ∈ Finset.range N, F (x j) - (∫ y in a..x N, F y) -
      h / 2 * F a) atTop (𝓝 (h * ∑' j : ℕ, F (a + j * h) - (∫ y in Ioi a, F y) - h / 2 * F a)) :=
    ((hsum.hasSum.tendsto_sum_nat.const_mul _).sub
      (intervalIntegral_tendsto_integral_Ioi a hint hxtop)).sub tendsto_const_nhds
  have hl2 : Tendsto (fun N : ℕ => h ^ 2 / 8 * (∫ y in Ioi a, ‖F'' y‖) + h / 2 * ‖F (x N)‖) atTop
      (𝓝 (h ^ 2 / 8 * (∫ y in Ioi a, ‖F'' y‖) + h / 2 * ‖(0 : ℂ)‖)) :=
    tendsto_const_nhds.add (((hlim.comp hxtop).norm).const_mul _)
  rw [norm_zero, mul_zero, add_zero] at hl2
  exact le_of_tendsto_of_tendsto' hl1.norm hl2 hbound

end RationalBilliards
