/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.Instances.Matrix

/-!
# The one-parameter subgroups of `SL(2, ℝ)` used in the paper

Section 1.2 of the paper fixes
`a_t = diag(e^t, e^{-t})`, `u_s = [[1, s], [0, 1]]`, `r_θ` (counterclockwise rotation),
and Section 2.3 uses the lower unipotent `ū_b = [[1, 0], [b, 1]]`.

We define them as real `2 × 2` matrices and prove the two matrix identities that are used in
Section 2.3 (proofs of Theorem 1.1 from Theorem 1.10, and of Corollary 1.2):

* `aConj_rot_tendsto`:  `a_t r_{-s e^{-2t}} a_{-t} → u_s` as `t → ∞`;
* `a_mul_u_eq`:  `a_t u_s = ū_{e^{-2t} s/(1+s^2)} a_{log √(1+s^2)} a_t r_{-arctan s}`.
-/

open Real Matrix Filter Topology

namespace RationalBilliards.SL2

/-- `a_t = diag(e^t, e^{-t})`, the Teichmüller geodesic flow. -/
noncomputable def a (t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![exp t, 0; 0, exp (-t)]

/-- `u_s`, the (upper) horocycle flow. -/
def u (s : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![1, s; 0, 1]

/-- `ū_b`, the lower unipotent. -/
def ubar (b : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; b, 1]

/-- `r_θ`, counterclockwise rotation by `θ`. -/
noncomputable def r (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![cos θ, -sin θ; sin θ, cos θ]

lemma det_a (t : ℝ) : (a t).det = 1 := by
  simp [a, Matrix.det_fin_two, ← exp_add]

lemma det_u (s : ℝ) : (u s).det = 1 := by simp [u, Matrix.det_fin_two]

lemma det_ubar (b : ℝ) : (ubar b).det = 1 := by simp [ubar, Matrix.det_fin_two]

lemma det_r (θ : ℝ) : (r θ).det = 1 := by
  simp [r, Matrix.det_fin_two]; nlinarith [sin_sq_add_cos_sq θ]

/-- The exact identity used for horocycle arcs in the proof of Corollary 1.2. -/
theorem a_mul_u_eq (t s : ℝ) :
    a t * u s =
      ubar (exp (-2 * t) * s / (1 + s ^ 2)) * a (log (sqrt (1 + s ^ 2))) * a t *
        r (-arctan s) := by
  have h1 : (0 : ℝ) < 1 + s ^ 2 := by positivity
  have hsq : sqrt (1 + s ^ 2) ^ 2 = 1 + s ^ 2 := sq_sqrt h1.le
  have hpos : 0 < sqrt (1 + s ^ 2) := sqrt_pos.2 h1
  have hc : cos (arctan s) = 1 / sqrt (1 + s ^ 2) := by
    rw [cos_arctan]
  have hs : sin (arctan s) = s / sqrt (1 + s ^ 2) := by
    rw [sin_arctan]
  have e1 : exp (log (sqrt (1 + s ^ 2))) = sqrt (1 + s ^ 2) := exp_log hpos
  have e2 : exp (-log (sqrt (1 + s ^ 2))) = 1 / sqrt (1 + s ^ 2) := by
    rw [exp_neg, e1, one_div]
  have e4 : exp (-(t * 2)) * exp t = exp (-t) := by rw [← exp_add]; ring_nf
  have e5 : ∀ c : ℝ, c * exp (-(t * 2)) * exp t = c * exp (-t) := fun c => by
    rw [mul_assoc, e4]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [a, u, ubar, r, Matrix.mul_apply, Fin.sum_univ_two, cos_neg, sin_neg, hc, hs, e1, e2]
  all_goals first
    | (field_simp; done)
    | (field_simp; ring_nf; done)
    | (field_simp; ring_nf; rw [hsq]; simp only [e5]; ring)

/-- `a_t r_{-s e^{-2t}} a_{-t} → u_s` entrywise as `t → ∞` (proof of Theorem 1.1, Section 2.3). -/
theorem aConj_rot_tendsto (s : ℝ) :
    Tendsto (fun t : ℝ => a t * r (-s * exp (-2 * t)) * a (-t)) atTop (𝓝 (u s)) := by
  -- the angle `x(t) = s e^{-2t}` tends to `0`
  have he : Tendsto (fun t : ℝ => exp (-2 * t)) atTop (𝓝 0) := by
    have h : Tendsto (fun t : ℝ => -2 * t) atTop atBot :=
      tendsto_id.const_mul_atTop_of_neg (by norm_num)
    exact tendsto_exp_atBot.comp h
  have hx : Tendsto (fun t : ℝ => s * exp (-2 * t)) atTop (𝓝 0) := by
    simpa using he.const_mul s
  have hcos : Tendsto (fun t : ℝ => cos (-s * exp (-2 * t))) atTop (𝓝 1) := by
    have := (continuous_cos.tendsto 0).comp hx.neg
    simpa [Function.comp_def, neg_mul] using this
  have hsin0 : Tendsto (fun t : ℝ => sin (-s * exp (-2 * t))) atTop (𝓝 0) := by
    have := (continuous_sin.tendsto 0).comp hx.neg
    simpa [Function.comp_def, neg_mul] using this
  -- `e^{2t} sin(s e^{-2t}) → s`
  have hsin : Tendsto (fun t : ℝ => exp t * sin (s * exp (-2 * t)) * exp t) atTop (𝓝 s) := by
    rcases eq_or_ne s 0 with rfl | hs
    · simp
    · have hslope := (hasDerivAt_sin 0).tendsto_slope_zero
      have hx' : Tendsto (fun t : ℝ => s * exp (-2 * t)) atTop (𝓝[≠] 0) :=
        tendsto_nhdsWithin_iff.2 ⟨hx, Eventually.of_forall fun t =>
          mul_ne_zero hs (exp_pos _).ne'⟩
      have := (hslope.comp hx').const_mul s
      simp only [Function.comp_def, zero_add, sin_zero, sub_zero, cos_zero, mul_one,
        smul_eq_mul] at this
      refine this.congr' (Eventually.of_forall fun t => ?_)
      have hE2 : (exp (-2 * t))⁻¹ = exp t * exp t := by
        rw [← exp_neg, ← exp_add]; ring_nf
      dsimp only
      rw [mul_inv, hE2, ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hs, one_mul]; ring
  have h00 : Tendsto (fun t : ℝ => exp t * cos (-s * exp (-2 * t)) * exp (-t)) atTop (𝓝 1) := by
    refine hcos.congr' (Eventually.of_forall fun t => ?_)
    dsimp only
    rw [mul_comm (exp t), mul_assoc, ← exp_add]; simp
  have h11 : Tendsto (fun t : ℝ => exp (-t) * cos (-s * exp (-2 * t)) * exp t) atTop (𝓝 1) := by
    refine hcos.congr' (Eventually.of_forall fun t => ?_)
    dsimp only
    rw [mul_comm (exp (-t)), mul_assoc, ← exp_add]; simp
  have h10 : Tendsto (fun t : ℝ => exp (-t) * sin (-s * exp (-2 * t)) * exp (-t)) atTop
      (𝓝 0) := by
    have := he.mul hsin0
    simp only [zero_mul] at this
    refine this.congr' (Eventually.of_forall fun t => ?_)
    have : exp (-2 * t) = exp (-t) * exp (-t) := by rw [← exp_add]; ring_nf
    dsimp only
    rw [this]; ring
  refine tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => ?_
  fin_cases i <;> fin_cases j
  · simpa [a, r, u, Matrix.mul_apply, Fin.sum_univ_two] using h00
  · have := hsin
    simp only [a, r, u, Matrix.mul_apply, Fin.sum_univ_two]
    simpa [neg_mul, sin_neg] using this
  · simpa [a, r, u, Matrix.mul_apply, Fin.sum_univ_two] using h10
  · simpa [a, r, u, Matrix.mul_apply, Fin.sum_univ_two] using h11

end RationalBilliards.SL2
