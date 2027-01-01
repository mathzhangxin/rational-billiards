/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec15_LShape.LShapeNumerics
import RationalBilliards.Sec15_LShape.LambertRoots

/-!
# The Dedekind sum as a sum of logarithms over roots of unity

For `ω = e^{2πi h/k}` with `(h, k) = 1`,

`∑_{ρ=1}^{k-1} (1/2 - ρ/k) (-log (1 - ω^ρ)) = π i s(h, k)`,

where `s(h, k)` is the Dedekind sum (`sum_R0_dedekind`).  This is the constant term in the
expansion of `∑ σ_{-1}(n) zⁿ` at `z → ω` (Lemma 15.7 of the paper).
-/

open Finset Real

namespace RationalBilliards.Lambert

open RationalBilliards.LShapeArith

/-- `1 - e^{2πiθ} = 2 sin(πθ) e^{i(πθ - π/2)}`. -/
lemma one_sub_exp_eq {θ : ℝ} (h0 : 0 < θ) (h1 : θ < 1) :
    1 - Complex.exp (2 * π * θ * Complex.I) =
      Complex.exp ((Real.log (2 * Real.sin (π * θ)) : ℝ) +
        ((π * θ - π / 2 : ℝ) : ℂ) * Complex.I) := by
  have hs : 0 < Real.sin (π * θ) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos])
  rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log (by positivity)]
  have e1 : ((π * θ - π / 2 : ℝ) : ℂ) * Complex.I =
      (π * θ : ℂ) * Complex.I + (-(π / 2 : ℂ)) * Complex.I := by push_cast; ring
  have e2 : Complex.exp ((-(π / 2 : ℂ)) * Complex.I) = -Complex.I := by
    rw [Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg, Complex.cos_pi_div_two,
      Complex.sin_pi_div_two]
    ring
  rw [e1, Complex.exp_add, e2]
  obtain ⟨E, hE⟩ : ∃ E, E = Complex.exp ((π * θ : ℂ) * Complex.I) := ⟨_, rfl⟩
  have hE0 : E ≠ 0 := hE ▸ Complex.exp_ne_zero _
  have h2 : Complex.exp (2 * π * θ * Complex.I) = E ^ 2 := by
    rw [hE, sq, ← Complex.exp_add]
    congr 1
    ring
  have h3 : ((2 * Real.sin (π * θ) : ℝ) : ℂ) = 2 * ((E⁻¹ - E) * Complex.I / 2) := by
    push_cast
    rw [Complex.sin, hE, ← Complex.exp_neg, neg_mul]
  rw [h2, h3, ← hE]
  linear_combination (E⁻¹ - E) * E * Complex.I_sq - inv_mul_cancel₀ hE0

/-- `-log (1 - e^{2πiθ}) = -log (2 sin πθ) - iπ(θ - 1/2)` for `0 < θ < 1`. -/
lemma neg_log_one_sub_exp {θ : ℝ} (h0 : 0 < θ) (h1 : θ < 1) :
    -Complex.log (1 - Complex.exp (2 * π * θ * Complex.I)) =
      -(Real.log (2 * Real.sin (π * θ)) : ℝ) - ((π * (θ - 1 / 2) : ℝ) : ℂ) * Complex.I := by
  rw [one_sub_exp_eq h0 h1, Complex.log_exp]
  · push_cast
    ring
  · simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
      Complex.I_im, Complex.I_re, mul_one, mul_zero, add_zero, zero_add]
    nlinarith [Real.pi_pos]
  · simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
      Complex.I_im, Complex.I_re, mul_one, mul_zero, add_zero, zero_add]
    nlinarith [Real.pi_pos]

/-- The fractional part `{hρ/k}`. -/
noncomputable def frac (h k ρ : ℕ) : ℝ := Int.fract ((h : ℝ) * ρ / k)

lemma frac_pos {h k ρ : ℕ} (hhk : Nat.Coprime h k) (hρ : 0 < ρ) (hρk : ρ < k) :
    0 < frac h k ρ := by
  unfold frac
  refine lt_of_le_of_ne (Int.fract_nonneg _) fun h0 => ?_
  have hk0 : (k : ℝ) ≠ 0 := by
    have : 0 < k := by omega
    positivity
  have h1 : (h : ℝ) * ρ / k = ⌊(h : ℝ) * ρ / k⌋ := by
    have := Int.self_sub_floor ((h : ℝ) * ρ / k)
    linarith
  rw [div_eq_iff hk0] at h1
  have h2 : ((h * ρ : ℕ) : ℤ) = ⌊(h : ℝ) * ρ / k⌋ * (k : ℤ) := by
    have : (((h * ρ : ℕ) : ℤ) : ℝ) = ((⌊(h : ℝ) * ρ / k⌋ * (k : ℤ) : ℤ) : ℝ) := by
      push_cast
      exact h1
    exact_mod_cast this
  have h3 : (k : ℤ) ∣ ((h * ρ : ℕ) : ℤ) := Dvd.intro_left _ h2.symm
  have h4 : k ∣ h * ρ := Int.natCast_dvd_natCast.1 h3
  have h5 : k ∣ ρ := (Nat.Coprime.symm hhk).dvd_of_dvd_mul_left h4
  exact absurd (Nat.le_of_dvd hρ h5) (by omega)

lemma frac_lt_one (h k ρ : ℕ) : frac h k ρ < 1 := Int.fract_lt_one _

lemma frac_reflect {h k ρ : ℕ} (hhk : Nat.Coprime h k) (hρ : 0 < ρ) (hρk : ρ < k) :
    frac h k (k - ρ) = 1 - frac h k ρ := by
  have hpos := frac_pos hhk hρ hρk
  unfold frac at hpos ⊢
  have hk0 : (k : ℝ) ≠ 0 := by
    have : 0 < k := by omega
    positivity
  have e : (h : ℝ) * ((k - ρ : ℕ) : ℝ) / k = (h : ℝ) + -((h : ℝ) * ρ / k) := by
    rw [Nat.cast_sub hρk.le]
    field_simp
    ring
  rw [e, Int.fract_natCast_add, Int.fract_neg hpos.ne']

/-- `ω^ρ = e^{2πi{hρ/k}}` for `ω = e^{2πih/k}`. -/
lemma root_pow_eq (h k ρ : ℕ) (hk : 0 < k) :
    Complex.exp (2 * π * Complex.I * (h / k)) ^ ρ =
      Complex.exp (2 * π * (frac h k ρ : ℝ) * Complex.I) := by
  have hk0 : (k : ℂ) ≠ 0 := by exact_mod_cast hk.ne'
  rw [← Complex.exp_natCast_mul]
  have h1 : (frac h k ρ : ℝ) = (h : ℝ) * ρ / k - ⌊(h : ℝ) * ρ / k⌋ := by
    unfold frac
    exact (Int.self_sub_floor _).symm
  have e : (ρ : ℂ) * (2 * π * Complex.I * (h / k)) =
      2 * π * (frac h k ρ : ℝ) * Complex.I +
        (⌊(h : ℝ) * ρ / k⌋ : ℂ) * (2 * π * Complex.I) := by
    rw [h1]
    push_cast
    field_simp
    ring
  rw [e, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- **The Dedekind sum as a sum of logarithms.** -/
theorem sum_R0_dedekind {h k : ℕ} (hk : 0 < k) (hhk : Nat.Coprime h k) :
    ∑ r ∈ range (k - 1), ((1 : ℂ) / 2 - ((r : ℂ) + 1) / k) *
        R0 (Complex.exp (2 * π * Complex.I * (h / k)) ^ (r + 1)) 0 =
      π * Complex.I * (dedekind h k : ℝ) := by
  -- the real parts cancel by the reflection `ρ ↦ k - ρ`
  obtain ⟨a, ha⟩ : ∃ a : ℕ → ℝ, a = fun r : ℕ =>
      (1 / 2 - ((r : ℝ) + 1) / k) * Real.log (2 * Real.sin (π * frac h k (r + 1))) := ⟨_, rfl⟩
  have hterm : ∀ r ∈ range (k - 1), ((1 : ℂ) / 2 - ((r : ℂ) + 1) / k) *
        R0 (Complex.exp (2 * π * Complex.I * (h / k)) ^ (r + 1)) 0 =
      -(a r : ℂ) + π * Complex.I *
        (((((r + 1 : ℕ) : ℝ) / k - 1 / 2) * (frac h k (r + 1) - 1 / 2) : ℝ) : ℂ) := by
    intro r hr
    have hr' : r + 1 < k := by have := Finset.mem_range.1 hr; omega
    unfold R0
    rw [vv_zero, root_pow_eq h k (r + 1) hk,
      neg_log_one_sub_exp (frac_pos hhk (Nat.succ_pos r) hr') (frac_lt_one _ _ _), ha]
    push_cast
    ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hrefl : ∑ r ∈ range (k - 1), a r = 0 := by
    have h1 := Finset.sum_range_reflect a (k - 1)
    have h2 : ∀ r ∈ range (k - 1), a (k - 1 - 1 - r) = -a r := by
      intro r hr
      have hr' : r + 1 < k := by have := Finset.mem_range.1 hr; omega
      have e1 : k - 1 - 1 - r + 1 = k - (r + 1) := by omega
      rw [ha]
      simp only
      rw [e1, frac_reflect hhk (Nat.succ_pos r) hr']
      have e2 : π * (1 - frac h k (r + 1)) = π - π * frac h k (r + 1) := by ring
      rw [e2, Real.sin_pi_sub]
      have e3 : ((k - 1 - 1 - r : ℕ) : ℝ) + 1 = (k : ℝ) - ((r : ℝ) + 1) := by
        have : ((k - 1 - 1 - r : ℕ) : ℝ) + 1 = ((k - 1 - 1 - r + 1 : ℕ) : ℝ) := by push_cast; ring
        rw [this, e1, Nat.cast_sub hr'.le]
        push_cast
        ring
      have hk0 : (k : ℝ) ≠ 0 := by positivity
      rw [e3]
      field_simp
      ring
    rw [Finset.sum_congr rfl h2, Finset.sum_neg_distrib] at h1
    linarith
  have hded : dedekind h k = ∑ r ∈ range (k - 1),
      (((r + 1 : ℕ) : ℝ) / k - 1 / 2) * (frac h k (r + 1) - 1 / 2) := by
    unfold dedekind
    rw [Finset.sum_Ico_eq_sum_range]
    refine Finset.sum_congr rfl fun r _ => ?_
    unfold frac
    rw [add_comm 1 r]
  have hcast : ∑ r ∈ range (k - 1), -(a r : ℂ) = 0 := by
    rw [Finset.sum_neg_distrib, ← Complex.ofReal_sum, hrefl]
    simp
  rw [hcast, zero_add, hded]
  push_cast
  rfl

end RationalBilliards.Lambert
