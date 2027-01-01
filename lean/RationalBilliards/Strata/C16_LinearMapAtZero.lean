/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Tactic

/-!
# Construction of a stratum, 16: a linear map at a zero, straightened

For the action of `SL(2, ℝ)` on structures on one fixed smooth surface a linear map `L⁻¹` near `1`
in the flat coordinate `w = z ^ n` has to be joined to the identity away from the zero, and lifted
to the natural coordinate `z`.  `th` is a cut-off identity; `tK M s w = w - M (s th (w / s))` is
`w - M w` near `0` and `w` for `|w| ≥ s`; `tw n M s` is its lift, `(tw z) ^ n = tK (z ^ n)`.

Only the plane occurs here.  No `sorry`, no axiom.
-/

open Set Filter Topology Metric

namespace RationalBilliards
namespace Sat19

set_option linter.unusedSectionVars false

/-- (D) the identity, cut off -/
noncomputable def th (w : ℂ) : ℂ := ((Real.smoothTransition ((1 - ‖w‖ ^ 2) * (4 / 3)) : ℝ) : ℂ) * w

lemma th_out {w : ℂ} (h : 1 ≤ ‖w‖) : th w = 0 := by
  have h1 : (1 - ‖w‖ ^ 2) * (4 / 3) ≤ 0 := by nlinarith
  rw [th, Real.smoothTransition.zero_of_nonpos h1]; simp

lemma th_in {w : ℂ} (h : ‖w‖ ≤ 1 / 2) : th w = w := by
  have h1 : 1 ≤ (1 - ‖w‖ ^ 2) * (4 / 3) := by nlinarith [norm_nonneg w]
  rw [th, Real.smoothTransition.one_of_one_le h1]; simp

lemma contDiff_th : ContDiff ℝ 1 th := by
  have h1 : ContDiff ℝ 1 fun w : ℂ => (1 - ‖w‖ ^ 2) * (4 / 3) :=
    (contDiff_const.sub (ContDiff.norm_sq ℝ contDiff_id)).mul contDiff_const
  exact (Complex.ofRealCLM.contDiff.comp (Real.smoothTransition.contDiff.comp h1)).mul contDiff_id

lemma exists_th_bound : ∃ C : ℝ, 1 ≤ C ∧ ∀ w, ‖fderiv ℝ th w‖ ≤ C := by
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn
    (contDiff_th.continuous_fderiv one_ne_zero).continuousOn
  refine ⟨max C 1, le_max_right _ _, fun w => ?_⟩
  by_cases h : ‖w‖ ≤ 1
  · exact (hC w (by simpa using h)).trans (le_max_left _ _)
  · have h1 : th =ᶠ[𝓝 w] fun _ => 0 := by
      have h2 : ∀ᶠ z in 𝓝 w, 1 < ‖z‖ :=
        continuous_norm.continuousAt.eventually (lt_mem_nhds (not_le.1 h))
      filter_upwards [h2] with z hz using th_out hz.le
    rw [h1.fderiv_eq]
    simp

/-- (D) the bound of the derivative of `th` -/
noncomputable def cth : ℝ := exists_th_bound.choose

lemma one_le_cth : 1 ≤ cth := exists_th_bound.choose_spec.1
lemma cth_bound (w : ℂ) : ‖fderiv ℝ th w‖ ≤ cth := exists_th_bound.choose_spec.2 w

/-- (D) the cut-off identity at the scale `s` -/
noncomputable def ths (s : ℝ) (w : ℂ) : ℂ := (s : ℂ) * th ((s : ℂ)⁻¹ * w)

section Scale

variable {s : ℝ} (hs : 0 < s)

include hs

lemma ths_out {w : ℂ} (h : s ≤ ‖w‖) : ths s w = 0 := by
  rw [ths, th_out, mul_zero]
  rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hs.le, ← div_eq_inv_mul,
    le_div_iff₀ hs, one_mul]
  exact h

lemma ths_in {w : ℂ} (h : ‖w‖ ≤ s / 2) : ths s w = w := by
  have hs' : (s : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  rw [ths, th_in, mul_inv_cancel_left₀ hs']
  rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hs.le, ← div_eq_inv_mul,
    div_le_iff₀ hs]
  linarith

lemma hasFDerivAt_ths (w : ℂ) : HasFDerivAt (ths s) (fderiv ℝ th ((s : ℂ)⁻¹ * w)) w := by
  have hs' : (s : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  have h1 : HasFDerivAt th (fderiv ℝ th ((s : ℂ)⁻¹ * w)) ((s : ℂ)⁻¹ * w) :=
    (contDiff_th.differentiable one_ne_zero _).hasFDerivAt
  have h2 : HasFDerivAt (fun w : ℂ => (s : ℂ)⁻¹ * w)
      (s⁻¹ • ContinuousLinearMap.id ℝ ℂ) w := by
    have := (hasFDerivAt_id (𝕜 := ℝ) w).const_smul s⁻¹
    refine this.congr_of_eventuallyEq (Eventually.of_forall fun z => ?_)
    simp [Complex.real_smul]
  have h3 := (h1.comp w h2).const_smul s
  refine (h3.congr_fderiv ?_).congr_of_eventuallyEq (Eventually.of_forall fun z => ?_)
  · ext v
    change s • fderiv ℝ th ((s : ℂ)⁻¹ * w) (s⁻¹ • v) = _
    rw [map_smul, smul_smul, mul_inv_cancel₀ hs.ne', one_smul]
  · simp [ths, Complex.real_smul, Function.comp]

lemma contDiff_ths : ContDiff ℝ 1 (ths s) :=
  contDiff_const.mul (contDiff_th.comp (contDiff_const.mul contDiff_id))

lemma ths_lip (w w' : ℂ) : ‖ths s w - ths s w'‖ ≤ cth * ‖w - w'‖ := by
  refine Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le (𝕜 := ℝ) (s := univ)
    (f' := fun w => fderiv ℝ th ((s : ℂ)⁻¹ * w))
    (fun z _ => (hasFDerivAt_ths hs z).hasFDerivWithinAt) (fun z _ => cth_bound _) convex_univ
    (mem_univ _) (mem_univ _)

@[simp] lemma ths_zero : ths s 0 = 0 := by simp [ths, th]

end Scale

/-- (D) the straightened linear map `1 - M` -/
noncomputable def tK (M : ℂ →L[ℝ] ℂ) (s : ℝ) (w : ℂ) : ℂ := w - M (ths s w)

/-- (D) the quotient `tK w / w` -/
noncomputable def tq (M : ℂ →L[ℝ] ℂ) (s : ℝ) (w : ℂ) : ℂ := 1 - M (ths s w) / w

/-- (D) the lift to the natural coordinate -/
noncomputable def tw (n : ℕ) (M : ℂ →L[ℝ] ℂ) (s : ℝ) (z : ℂ) : ℂ :=
  z * Complex.exp (Complex.log (tq M s (z ^ n)) / n)

section Tw

variable {M : ℂ →L[ℝ] ℂ} {s : ℝ} (hs : 0 < s) (hM : ‖M‖ * cth ≤ 1 / 2) {n : ℕ} (hn : n ≠ 0)

include hs hM

lemma mths_lip (w w' : ℂ) : ‖M (ths s w) - M (ths s w')‖ ≤ 1 / 2 * ‖w - w'‖ := by
  rw [← map_sub]
  calc ‖M (ths s w - ths s w')‖ ≤ ‖M‖ * (cth * ‖w - w'‖) :=
        (M.le_opNorm _).trans (mul_le_mul_of_nonneg_left (ths_lip hs w w') (norm_nonneg _))
    _ = ‖M‖ * cth * ‖w - w'‖ := by ring
    _ ≤ 1 / 2 * ‖w - w'‖ := mul_le_mul_of_nonneg_right hM (norm_nonneg _)

lemma mths_le (w : ℂ) : ‖M (ths s w)‖ ≤ 1 / 2 * ‖w‖ := by
  have := mths_lip hs hM w 0
  rwa [ths_zero hs, map_zero, sub_zero, sub_zero] at this

lemma tK_inj {w w' : ℂ} (h : tK M s w = tK M s w') : w = w' := by
  have h1 := mths_lip hs hM w w'
  have h2 : M (ths s w) - M (ths s w') = w - w' := by
    simp only [tK] at h; linear_combination -h
  rw [h2] at h1
  have h3 : ‖w - w'‖ = 0 := by linarith [norm_nonneg (w - w')]
  exact sub_eq_zero.1 (norm_eq_zero.1 h3)

lemma tK_surj (w₁ : ℂ) : ∃ w, tK M s w = w₁ := by
  let g : ℂ → ℂ := fun w => w₁ + M (ths s w)
  have hg : ContractingWith (1 / 2 : NNReal) g := by
    refine ⟨by rw [← NNReal.coe_lt_coe]; norm_num, LipschitzWith.of_dist_le_mul fun w w' => ?_⟩
    rw [dist_eq_norm, dist_eq_norm, show g w - g w' = M (ths s w) - M (ths s w') by
      simp only [g]; ring]
    have := mths_lip hs hM w w'
    simpa using this
  refine ⟨ContractingWith.fixedPoint g hg, ?_⟩
  have h1 : w₁ + M (ths s (ContractingWith.fixedPoint g hg)) = ContractingWith.fixedPoint g hg :=
    hg.fixedPoint_isFixedPt
  rw [tK]; linear_combination -h1

omit hM in
lemma tK_out {w : ℂ} (h : s ≤ ‖w‖) : tK M s w = w := by
  rw [tK, ths_out hs h, map_zero, sub_zero]

lemma tK_zero : tK M s 0 = 0 := by simp [tK, ths_zero hs]

/-- the disc is preserved -/
lemma tK_lt {w : ℂ} (h : ‖w‖ < s) : ‖tK M s w‖ < s := by
  by_contra h1
  have h2 := tK_out (M := M) hs (not_lt.1 h1)
  rw [tK_inj hs hM h2] at h1
  exact h1 h

lemma tq_near (w : ℂ) : ‖tq M s w - 1‖ ≤ 1 / 2 := by
  rw [tq, sub_sub_cancel_left, norm_neg, norm_div]
  exact div_le_of_le_mul₀ (norm_nonneg _) (by norm_num) (mths_le hs hM w)

lemma tq_slit (w : ℂ) : tq M s w ∈ Complex.slitPlane := by
  have h1 := (Complex.abs_re_le_norm _).trans (tq_near hs hM w)
  rw [Complex.sub_re, Complex.one_re, abs_le] at h1
  exact Or.inl (by linarith [h1.1])

lemma mul_tq (w : ℂ) : w * tq M s w = tK M s w := by
  by_cases h : w = 0
  · subst h; rw [zero_mul, tK_zero hs hM]
  · rw [tq, tK, mul_sub, mul_one, mul_div_cancel₀ _ h]

include hn

lemma root_pow (w : ℂ) : Complex.exp (Complex.log (tq M s w) / n) ^ n = tq M s w := by
  rw [← Complex.exp_natCast_mul, mul_div_cancel₀ _ (Nat.cast_ne_zero.2 hn),
    Complex.exp_log (Complex.slitPlane_ne_zero (tq_slit hs hM w))]

/-- **the lift** -/
lemma tw_pow (z : ℂ) : tw n M s z ^ n = tK M s (z ^ n) := by
  rw [tw, mul_pow, root_pow hs hM hn, mul_tq hs hM]

lemma tw_inj {z z' : ℂ} (h : tw n M s z = tw n M s z') : z = z' := by
  have h1 : z ^ n = z' ^ n := tK_inj hs hM (by rw [← tw_pow hs hM hn, ← tw_pow hs hM hn, h])
  rw [tw, tw, h1] at h
  exact mul_right_cancel₀ (Complex.exp_ne_zero _) h

omit hs hM in
lemma tw_zero : tw n M s 0 = 0 := by rw [tw, zero_mul]

omit hM in
lemma tw_out {z : ℂ} (h : s ≤ ‖z‖ ^ n) : tw n M s z = z := by
  rw [tw, tq, ths_out hs (by rwa [norm_pow]), map_zero, zero_div, sub_zero, Complex.log_one,
    zero_div, Complex.exp_zero, mul_one]

lemma tw_lt {z : ℂ} (h : ‖z‖ ^ n < s) : ‖tw n M s z‖ ^ n < s := by
  rw [← norm_pow, tw_pow hs hM hn]
  exact tK_lt hs hM (by rwa [norm_pow])

lemma tw_surj (z₁ : ℂ) : ∃ z, tw n M s z = z₁ := by
  obtain ⟨w, hw⟩ := tK_surj hs hM (z₁ ^ n)
  refine ⟨z₁ / Complex.exp (Complex.log (tq M s w) / n), ?_⟩
  have h1 : (z₁ / Complex.exp (Complex.log (tq M s w) / n)) ^ n = w := by
    rw [div_pow, root_pow hs hM hn, ← hw, ← mul_tq hs hM,
      mul_div_cancel_right₀ _ (Complex.slitPlane_ne_zero (tq_slit hs hM w))]
  rw [tw, h1, div_mul_cancel₀ _ (Complex.exp_ne_zero _)]

/-- the lift moves points by a bounded factor -/
lemma tw_le (z : ℂ) : ‖tw n M s z‖ ≤ 2 * ‖z‖ := by
  refine le_of_pow_le_pow_left₀ hn (by positivity) ?_
  have h1 : ‖tw n M s z‖ ^ n ≤ 3 / 2 * ‖z‖ ^ n := by
    rw [← norm_pow, tw_pow hs hM hn, tK]
    refine (norm_sub_le _ _).trans ?_
    have := mths_le hs hM (z ^ n)
    rw [norm_pow] at this ⊢
    linarith
  refine h1.trans ?_
  rw [mul_pow]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  calc (3 / 2 : ℝ) ≤ 2 := by norm_num
    _ = 2 ^ 1 := (pow_one _).symm
    _ ≤ 2 ^ n := pow_le_pow_right₀ (by norm_num) (Nat.one_le_iff_ne_zero.2 hn)

/-- the lift is `C¹` off `0` -/
lemma contDiffAt_tw {z : ℂ} (hz : z ≠ 0) : ContDiffAt ℝ 1 (tw n M s) z := by
  have h1 : ContDiffAt ℝ 1 (fun z : ℂ => tq M s (z ^ n)) z := by
    have h2 : ContDiffAt ℝ 1 (fun z : ℂ => M (ths s (z ^ n))) z :=
      (M.contDiff.comp ((contDiff_ths hs).comp (contDiff_id.pow n))).contDiffAt
    have h3 : ContDiffAt ℝ 1 (fun z : ℂ => z ^ n) z := (contDiff_id.pow n).contDiffAt
    exact contDiffAt_const.sub (h2.mul (h3.inv (pow_ne_zero n hz)))
  have h2 : ContDiffAt ℝ 1 Complex.log (tq M s (z ^ n)) :=
    (Complex.contDiffAt_log (n := 1) (tq_slit hs hM _)).restrict_scalars ℝ
  have h3 : ContDiffAt ℝ 1 (fun z : ℂ => Complex.log (tq M s (z ^ n)) / n) z :=
    by
    simp only [div_eq_mul_inv]
    exact (h2.comp z h1).mul contDiffAt_const
  exact contDiffAt_id.mul (((Complex.contDiff_exp (𝕜 := ℂ)).restrict_scalars ℝ).contDiffAt.comp z h3)

end Tw

/-- the lifts for the multiples of `M` are continuous together -/
lemma continuous_tw {M : ℂ →L[ℝ] ℂ} {s : ℝ} (hs : 0 < s) (hM : ‖M‖ * cth ≤ 1 / 2) {n : ℕ}
    (hn : n ≠ 0) : Continuous fun q : unitInterval × ℂ => tw n ((q.1 : ℝ) • M) s q.2 := by
  have hM' : ∀ t : unitInterval, ‖(t : ℝ) • M‖ * cth ≤ 1 / 2 := fun t => by
    rw [norm_smul, Real.norm_of_nonneg t.2.1]
    have h1 : 0 ≤ ‖M‖ * cth := mul_nonneg (norm_nonneg _) (zero_le_one.trans one_le_cth)
    calc (t : ℝ) * ‖M‖ * cth = t * (‖M‖ * cth) := by ring
      _ ≤ 1 * (‖M‖ * cth) := mul_le_mul_of_nonneg_right t.2.2 h1
      _ ≤ 1 / 2 := by rw [one_mul]; exact hM
  refine continuous_iff_continuousAt.2 fun ⟨t, z⟩ => ?_
  by_cases hz : z = 0
  · subst hz
    have h1 : Tendsto (fun q : unitInterval × ℂ => 2 * ‖q.2‖) (𝓝 (t, 0)) (𝓝 0) := by
      have : Continuous fun q : unitInterval × ℂ => 2 * ‖q.2‖ := by fun_prop
      simpa using this.tendsto (t, 0)
    change Tendsto _ _ (𝓝 (tw n ((t : ℝ) • M) s 0))
    rw [tw_zero hn]
    exact squeeze_zero_norm (fun q => tw_le hs (hM' q.1) hn q.2) h1
  · have h1 : ContinuousAt (fun q : unitInterval × ℂ => tq ((q.1 : ℝ) • M) s (q.2 ^ n)) (t, z) := by
      have h2 : Continuous fun q : unitInterval × ℂ => ((q.1 : ℝ) • M) (ths s (q.2 ^ n)) := by
        change Continuous fun q : unitInterval × ℂ => (q.1 : ℝ) • M (ths s (q.2 ^ n))
        exact (continuous_subtypeVal.comp continuous_fst).smul
          (M.continuous.comp ((contDiff_ths hs).continuous.comp (continuous_snd.pow n)))
      have h3 : ContinuousAt (fun q : unitInterval × ℂ => q.2 ^ n) (t, z) :=
        (continuous_snd.pow n).continuousAt
      exact continuousAt_const.sub (h2.continuousAt.div h3 (pow_ne_zero n hz))
    exact continuousAt_snd.mul (Complex.continuous_exp.continuousAt.comp
      ((h1.clog (tq_slit hs (hM' t) _)).div_const _))

end Sat19
end RationalBilliards
