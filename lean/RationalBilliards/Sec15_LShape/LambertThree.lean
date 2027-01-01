/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec15_LShape.LambertClosed

/-!
# The Lambert series of `σ₃(n)/n` and of `τ(n)` near a root of unity

For a primitive `k`-th root of unity `ζ` and `z = ζ e^{-t}`, as `t ↓ 0`:

* `sigma_three_asymp`: `∑ (σ₃(n)/n) zⁿ = 2 ζ(4)/(k⁴ t³) + O(1/t)`;
* `tau_asymp`: `t² ∑ τ(n) zⁿ → 0`.

The first uses the elementary estimate `|∑_{w ≥ 1} w² e^{-wx} - 2/x³| ≤ 160/x` (`psi2r_bound`).
-/

open Finset Real Filter Topology

namespace RationalBilliards.Lambert

open RationalBilliards.LShapeArith

/-! ### The zeta values over `m + 1` -/

lemma hasSum_zeta_two_succ : HasSum (fun m : ℕ => 1 / ((m : ℝ) + 1) ^ 2) (π ^ 2 / 6) := by
  have h := (hasSum_nat_add_iff' 1).2 hasSum_zeta_two
  have h0 : ∑ i ∈ range 1, (1 : ℝ) / (i : ℝ) ^ 2 = 0 := by simp
  rw [h0, sub_zero] at h
  have e : (fun m : ℕ => 1 / ((m : ℝ) + 1) ^ 2) = fun m : ℕ => 1 / (((m + 1 : ℕ) : ℝ)) ^ 2 := by
    funext m
    push_cast
    rfl
  rw [e]
  exact h

lemma hasSum_zeta_four_succ : HasSum (fun m : ℕ => 1 / ((m : ℝ) + 1) ^ 4) (π ^ 4 / 90) := by
  have h := (hasSum_nat_add_iff' 1).2 hasSum_zeta_four
  have h0 : ∑ i ∈ range 1, (1 : ℝ) / (i : ℝ) ^ 4 = 0 := by simp
  rw [h0, sub_zero] at h
  have e : (fun m : ℕ => 1 / ((m : ℝ) + 1) ^ 4) = fun m : ℕ => 1 / (((m + 1 : ℕ) : ℝ)) ^ 4 := by
    funext m
    push_cast
    rfl
  rw [e]
  exact h

/-! ### The series `∑ w² e^{-wx}` -/

/-- `∑_{w ≥ 1} w² e^{-wx} = e^{-x}(1 + e^{-x})/(1 - e^{-x})³`. -/
noncomputable def psi2r (x : ℝ) : ℝ :=
  Real.exp (-x) * (1 + Real.exp (-x)) / (1 - Real.exp (-x)) ^ 3

lemma abs_mul_le_one {a b : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) : |a * b| ≤ 1 := by
  rw [abs_mul]
  calc |a| * |b| ≤ 1 * 1 := mul_le_mul ha hb (abs_nonneg _) zero_le_one
    _ = 1 := one_mul 1

lemma psi2r_bound_small {x : ℝ} (hx : 0 < x) (hx1 : x ≤ 1) : |psi2r x - 2 / x ^ 3| ≤ 160 / x := by
  have hb := Real.exp_bound (x := -x) (by rw [abs_neg, abs_of_pos hx]; exact hx1) (n := 4)
    (by norm_num)
  have hsum : ∑ m ∈ range 4, (-x) ^ m / (m.factorial : ℝ) = 1 - x + x ^ 2 / 2 - x ^ 3 / 6 := by
    simp [Finset.sum_range_succ, Nat.factorial]
    ring
  rw [hsum, abs_neg, abs_of_pos hx] at hb
  have hx4 : 0 < x ^ 4 := pow_pos hx 4
  have hb' : |Real.exp (-x) - (1 - x + x ^ 2 / 2 - x ^ 3 / 6)| ≤ x ^ 4 * (1 / 6) := by
    refine hb.trans (mul_le_mul_of_nonneg_left ?_ hx4.le)
    norm_num [Nat.factorial]
  obtain ⟨κ, hκ⟩ : ∃ κ : ℝ, κ = (Real.exp (-x) - (1 - x + x ^ 2 / 2 - x ^ 3 / 6)) / x ^ 4 :=
    ⟨_, rfl⟩
  have hκ1 : |κ| ≤ 1 / 6 := by
    rw [hκ, abs_div, abs_of_pos hx4, div_le_iff₀ hx4]
    linarith
  have hy : Real.exp (-x) = 1 - x + x ^ 2 / 2 - x ^ 3 / 6 + x ^ 4 * κ := by
    rw [hκ]
    field_simp
    ring
  have hκ' : |κ| ≤ 1 := hκ1.trans (by norm_num)
  have hxa : |x| ≤ 1 := by rwa [abs_of_pos hx]
  have hxk : |x * κ| ≤ 1 / 6 := by
    rw [abs_mul, abs_of_pos hx]
    calc x * |κ| ≤ 1 * (1 / 6) := mul_le_mul hx1 hκ1 (abs_nonneg _) zero_le_one
      _ = 1 / 6 := one_mul _
  obtain ⟨n, hn⟩ : ∃ n : ℝ, n = -1 / 2 + x / 6 - x ^ 2 * κ := ⟨_, rfl⟩
  have hn1 : |n| ≤ 1 := by
    have h1 := abs_le.1 hxk
    have h2 : x ^ 2 * κ = x * (x * κ) := by ring
    rw [abs_le, hn, h2]
    constructor <;> nlinarith [h1.1, h1.2]
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = 1 + x * n := ⟨_, rfl⟩
  have h1y : 1 - Real.exp (-x) = x * m := by
    rw [hy, hm, hn]
    ring
  have hmhalf : 1 / 2 ≤ m := by
    have h1 := abs_le.1 hxk
    have h2 : m = 1 - x / 2 + x ^ 2 * (1 / 6 - x * κ) := by rw [hm, hn]; ring
    rw [h2]
    nlinarith [sq_nonneg x, h1.1, h1.2, mul_nonneg (sq_nonneg x) (by linarith : (0 : ℝ) ≤ 1 / 6 - x * κ)]
  have hm0 : 0 < m := by linarith
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ,
      Q = 6 * (x * κ) - 3 * n - 6 * n ^ 2 + 2 * (x * n) + (x * n) ^ 2 - 2 * ((x * n) * n ^ 2) :=
    ⟨_, rfl⟩
  have hident : Real.exp (-x) * (1 + Real.exp (-x)) - 2 * m ^ 3 = x ^ 2 * Q := by
    have e : Real.exp (-x) = 1 - x * m := by linarith
    rw [e, hQ, hm, hn]
    ring
  have hval : psi2r x - 2 / x ^ 3 = Q / (x * m ^ 3) := by
    unfold psi2r
    rw [h1y]
    calc Real.exp (-x) * (1 + Real.exp (-x)) / (x * m) ^ 3 - 2 / x ^ 3
        = (Real.exp (-x) * (1 + Real.exp (-x)) - 2 * m ^ 3) / (x ^ 3 * m ^ 3) := by
          field_simp
      _ = x ^ 2 * Q / (x ^ 3 * m ^ 3) := by rw [hident]
      _ = Q / (x * m ^ 3) := by field_simp
  have hQ20 : |Q| ≤ 20 := by
    have h1 := abs_le.1 (abs_mul_le_one hxa hκ')
    have h2 := abs_le.1 hn1
    have h3 : |n ^ 2| ≤ 1 := by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) hn1
    have h3' := abs_le.1 h3
    have h4 : |x * n| ≤ 1 := abs_mul_le_one hxa hn1
    have h4' := abs_le.1 h4
    have h5 : |(x * n) ^ 2| ≤ 1 := by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) h4
    have h5' := abs_le.1 h5
    have h6 := abs_le.1 (abs_mul_le_one h4 h3)
    rw [hQ, abs_le]
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3'.1, h3'.2, h4'.1, h4'.2, h5'.1, h5'.2,
      h6.1, h6.2]
  rw [hval, abs_div, abs_of_pos (by positivity : 0 < x * m ^ 3)]
  have hm3 : 1 / 8 ≤ m ^ 3 := by
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) hmhalf 3
    norm_num at this
    linarith
  rw [div_le_div_iff₀ (by positivity) hx]
  nlinarith [mul_nonneg hx.le (abs_nonneg Q), mul_le_mul_of_nonneg_left hm3 hx.le]

lemma psi2r_bound_large {x : ℝ} (hx : 1 ≤ x) : |psi2r x - 2 / x ^ 3| ≤ 160 / x := by
  have hx0 : 0 < x := by linarith
  have hy0 : 0 < Real.exp (-x) := Real.exp_pos _
  have hy1 : Real.exp (-x) ≤ 1 / (1 + x) := by
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ (by linarith) (by linarith [Real.add_one_le_exp x])
  have hy2 : Real.exp (-x) ≤ 1 / 2 := hy1.trans (by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith)
  have hy3 : Real.exp (-x) ≤ 1 / x := hy1.trans (by
    rw [div_le_div_iff₀ (by linarith) hx0]; linarith)
  have hd : 1 / 8 ≤ (1 - Real.exp (-x)) ^ 3 := by
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by linarith : 1 / 2 ≤ 1 - Real.exp (-x)) 3
    norm_num at this
    linarith
  have hd0 : 0 < (1 - Real.exp (-x)) ^ 3 := by linarith
  have h1 : 0 ≤ psi2r x := by
    unfold psi2r
    positivity
  have h2 : psi2r x ≤ 16 / x := by
    unfold psi2r
    rw [div_le_div_iff₀ hd0 hx0]
    have h3 : Real.exp (-x) * x ≤ 1 := by
      have := (le_div_iff₀ hx0).1 hy3
      linarith
    nlinarith [mul_nonneg hy0.le hx0.le]
  have h3 : 0 ≤ 2 / x ^ 3 := by positivity
  have h4 : 2 / x ^ 3 ≤ 2 / x := by
    refine div_le_div_of_nonneg_left (by norm_num) hx0 ?_
    nlinarith [sq_nonneg x, mul_nonneg hx0.le hx0.le]
  have h5 : 16 / x ≤ 160 / x := div_le_div_of_nonneg_right (by norm_num) hx0.le
  have h6 : 2 / x ≤ 160 / x := div_le_div_of_nonneg_right (by norm_num) hx0.le
  rw [abs_le]
  constructor <;> linarith

/-- `|∑_{w ≥ 1} w² e^{-wx} - 2/x³| ≤ 160/x` for `x > 0`. -/
lemma psi2r_bound {x : ℝ} (hx : 0 < x) : |psi2r x - 2 / x ^ 3| ≤ 160 / x := by
  rcases le_total x 1 with h | h
  · exact psi2r_bound_small hx h
  · exact psi2r_bound_large h

/-- The class `d ≡ 0` of the Lambert series of `σ₃(n)/n`. -/
lemma last_class_three {k : ℕ} (hk : 0 < k) {u : ℝ} (hu : 0 < u) :
    Summable (fun j : ℕ => 1 / (((j : ℝ) + 1) * k) * psi2r (((j : ℝ) + 1) * u)) ∧
      |∑' j : ℕ, 1 / (((j : ℝ) + 1) * k) * psi2r (((j : ℝ) + 1) * u) -
        π ^ 4 / (45 * k * u ^ 3)| ≤ 160 * (π ^ 2 / 6) / (k * u) := by
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  obtain ⟨a, ha⟩ : ∃ a : ℕ → ℝ, a = fun j : ℕ =>
      1 / (((j : ℝ) + 1) * k) * psi2r (((j : ℝ) + 1) * u) := ⟨_, rfl⟩
  obtain ⟨mn, hmn⟩ : ∃ mn : ℕ → ℝ, mn = fun j : ℕ =>
      2 / (k * u ^ 3) * (1 / ((j : ℝ) + 1) ^ 4) := ⟨_, rfl⟩
  have hj : ∀ j : ℕ, (0 : ℝ) < (j : ℝ) + 1 := fun j => by positivity
  have hb : ∀ j : ℕ, ‖a j - mn j‖ ≤ 160 / (k * u) * (1 / ((j : ℝ) + 1) ^ 2) := by
    intro j
    have h1 := psi2r_bound (x := ((j : ℝ) + 1) * u) (mul_pos (hj j) hu)
    have h2 : a j - mn j = 1 / (((j : ℝ) + 1) * k) *
        (psi2r (((j : ℝ) + 1) * u) - 2 / (((j : ℝ) + 1) * u) ^ 3) := by
      rw [ha, hmn]
      have := hj j
      field_simp
    rw [h2, Real.norm_eq_abs, abs_mul, abs_of_pos (by have := hj j; positivity)]
    calc 1 / (((j : ℝ) + 1) * k) * |psi2r (((j : ℝ) + 1) * u) - 2 / (((j : ℝ) + 1) * u) ^ 3|
        ≤ 1 / (((j : ℝ) + 1) * k) * (160 / (((j : ℝ) + 1) * u)) :=
          mul_le_mul_of_nonneg_left h1 (by have := hj j; positivity)
      _ = 160 / (k * u) * (1 / ((j : ℝ) + 1) ^ 2) := by
          have := hj j
          field_simp
  have hE := hasSum_zeta_two_succ.mul_left (160 / (k * u))
  have hmain : HasSum mn (2 / (k * u ^ 3) * (π ^ 4 / 90)) := by
    rw [hmn]
    exact hasSum_zeta_four_succ.mul_left _
  have hdiff : Summable fun j => a j - mn j := Summable.of_norm_bounded hE.summable hb
  have hsa : Summable a := by
    have := hdiff.add hmain.summable
    refine this.congr fun j => ?_
    ring
  refine ⟨by rw [ha] at hsa; exact hsa, ?_⟩
  have h1 : ∑' j : ℕ, a j - ∑' j : ℕ, mn j = ∑' j : ℕ, (a j - mn j) :=
    (hsa.tsum_sub hmain.summable).symm
  have h2 : ‖∑' j : ℕ, (a j - mn j)‖ ≤ ∑' j : ℕ, 160 / (k * u) * (1 / ((j : ℝ) + 1) ^ 2) :=
    (norm_tsum_le_tsum_norm hdiff.norm).trans (hdiff.norm.tsum_le_tsum hb hE.summable)
  rw [hE.tsum_eq, ← h1, hmain.tsum_eq, Real.norm_eq_abs] at h2
  have e1 : 2 / (k * u ^ 3) * (π ^ 4 / 90) = π ^ 4 / (45 * k * u ^ 3) := by
    field_simp
    ring
  have e2 : 160 / (k * u) * (π ^ 2 / 6) = 160 * (π ^ 2 / 6) / (k * u) := by ring
  rw [e1, e2, ha] at h2
  exact h2

variable {ζ : ℂ} {k : ℕ}

lemma psi_sq_vv_one {x : ℝ} (hx : 0 < x) :
    psi (fun w => (w : ℂ) ^ 2) (vv 1 x) = ((psi2r x : ℝ) : ℂ) := by
  rw [psi_sq (norm_vv_lt_one norm_one hx), vv_one]
  unfold psi2r
  push_cast
  rfl

/-- `∑ (σ₃(n)/n) zⁿ = 2ζ(4)/(k⁴ t³) + O(1/t)` for `z = ζ e^{-t}`. -/
theorem sigma_three_asymp (hω : IsPrimitiveRoot ζ k) (hk : 0 < k) :
    ∃ C : ℝ, ∀ t : ℝ, 0 < t → (k : ℝ) * t ≤ 1 →
      ‖∑' n : ℕ, ((sig 3 n / n : ℝ) : ℂ) * vv ζ t ^ n -
        ((π ^ 4 / (45 * (k : ℝ) ^ 4 * t ^ 3) : ℝ) : ℂ)‖ ≤ C / t := by
  have hζ : ‖ζ‖ = 1 := by simpa using norm_root_pow hω hk 1
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = ∑ r ∈ range (k - 1),
      2 / (‖1 - ζ ^ (r + 1)‖ / 2) ^ 3 := ⟨_, rfl⟩
  refine ⟨2 * D / k + 160 * (π ^ 2 / 6) / (k : ℝ) ^ 2, fun t ht hkt => ?_⟩
  have hu : 0 < (k : ℝ) * t := by positivity
  have hg : ∀ d : ℕ, ‖(1 : ℂ) / (d : ℂ)‖ ≤ 1 := fun d => by
    rw [norm_div, norm_one, Complex.norm_natCast]
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · simp
    · rw [div_le_one (by exact_mod_cast hd)]
      exact_mod_cast hd
  obtain ⟨-, -, -, hsplit⟩ := tsum_classes (g := fun d => 1 / (d : ℂ))
    (c := fun w => (w : ℂ) ^ 2) (K := 2) hg (fun w => by simp) hk hω.pow_eq_one hζ ht
  have hconv : ∀ n : ℕ, ((sig 3 n / n : ℝ) : ℂ) * vv ζ t ^ n =
      conv (fun d => 1 / (d : ℂ)) (fun w => (w : ℂ) ^ 2) n * vv ζ t ^ n := fun n => by
    rw [conv_sig_three]
  rw [tsum_congr hconv, hsplit]
  -- the class `d ≡ 0`
  obtain ⟨hls, hlb⟩ := last_class_three hk hu
  have hlast : ∑' j : ℕ, 1 / (((j + 1) * k : ℕ) : ℂ) *
        psi (fun w => (w : ℂ) ^ 2) (vv 1 (((j + 1 : ℕ) : ℝ) * (k * t))) =
      ((∑' j : ℕ, 1 / (((j : ℝ) + 1) * k) * psi2r (((j : ℝ) + 1) * (k * t)) : ℝ) : ℂ) := by
    rw [Complex.ofReal_tsum]
    refine tsum_congr fun j => ?_
    have hx : 0 < ((j + 1 : ℕ) : ℝ) * (k * t) := by positivity
    rw [psi_sq_vv_one hx]
    push_cast
    rfl
  rw [hlast]
  -- the classes `d ≢ 0`
  have hclass : ∀ r ∈ range (k - 1),
      ‖∑' j : ℕ, 1 / ((j * k + r + 1 : ℕ) : ℂ) *
        psi (fun w => (w : ℂ) ^ 2) (vv (ζ ^ (r + 1)) (((j * k + r + 1 : ℕ) : ℝ) * t))‖ ≤
      2 / (‖1 - ζ ^ (r + 1)‖ / 2) ^ 3 * (1 + 1 / (k * t)) := by
    intro r hr
    have hr' : r + 1 < k := by have := Finset.mem_range.1 hr; omega
    have hξ := norm_root_pow hω hk (r + 1)
    have hξ1 : ζ ^ (r + 1) ≠ 1 := hω.pow_ne_one_of_pos_of_lt (Nat.succ_ne_zero r) hr'
    have hδ : 0 < ‖1 - ζ ^ (r + 1)‖ / 2 := half_pos (norm_one_sub_pos hξ1)
    refine (tail_bound (a := ((r : ℝ) + 1) * t) (h := k * t) (by positivity) (by positivity) hu
      fun j => ?_).2
    have hx : ((j * k + r + 1 : ℕ) : ℝ) * t = ((r : ℝ) + 1) * t + j * (k * t) := by
      push_cast; ring
    have hx0 : 0 < ((j * k + r + 1 : ℕ) : ℝ) * t := by positivity
    rw [← hx, psi_sq (norm_vv_lt_one hξ hx0), norm_mul]
    have h1 := hg (j * k + r + 1)
    have h2 : ‖vv (ζ ^ (r + 1)) (((j * k + r + 1 : ℕ) : ℝ) * t) *
          (1 + vv (ζ ^ (r + 1)) (((j * k + r + 1 : ℕ) : ℝ) * t)) /
          (1 - vv (ζ ^ (r + 1)) (((j * k + r + 1 : ℕ) : ℝ) * t)) ^ 3‖ ≤
        2 / (‖1 - ζ ^ (r + 1)‖ / 2) ^ 3 * Real.exp (-(((j * k + r + 1 : ℕ) : ℝ) * t)) := by
      rw [norm_div, norm_mul, norm_pow, norm_vv hξ]
      have h3 : ‖1 + vv (ζ ^ (r + 1)) (((j * k + r + 1 : ℕ) : ℝ) * t)‖ ≤ 2 := by
        have := norm_add_le (1 : ℂ) (vv (ζ ^ (r + 1)) (((j * k + r + 1 : ℕ) : ℝ) * t))
        rw [norm_one, norm_vv hξ] at this
        linarith [exp_neg_le_one hx0.le]
      have h4 := pow_le_pow_left₀ hδ.le (half_le_norm_one_sub hξ hx0.le) 3
      have he := Real.exp_pos (-(((j * k + r + 1 : ℕ) : ℝ) * t))
      have hn0 : ‖1 - ζ ^ (r + 1)‖ ≠ 0 := (norm_one_sub_pos hξ1).ne'
      rw [div_le_iff₀ (lt_of_lt_of_le (by positivity) h4)]
      calc Real.exp (-(((j * k + r + 1 : ℕ) : ℝ) * t)) *
            ‖1 + vv (ζ ^ (r + 1)) (((j * k + r + 1 : ℕ) : ℝ) * t)‖
          ≤ Real.exp (-(((j * k + r + 1 : ℕ) : ℝ) * t)) * 2 :=
            mul_le_mul_of_nonneg_left h3 he.le
        _ = 2 / (‖1 - ζ ^ (r + 1)‖ / 2) ^ 3 * Real.exp (-(((j * k + r + 1 : ℕ) : ℝ) * t)) *
            (‖1 - ζ ^ (r + 1)‖ / 2) ^ 3 := by field_simp
        _ ≤ 2 / (‖1 - ζ ^ (r + 1)‖ / 2) ^ 3 * Real.exp (-(((j * k + r + 1 : ℕ) : ℝ) * t)) *
            ‖1 - vv (ζ ^ (r + 1)) (((j * k + r + 1 : ℕ) : ℝ) * t)‖ ^ 3 :=
            mul_le_mul_of_nonneg_left h4 (by positivity)
    calc ‖(1 : ℂ) / ((j * k + r + 1 : ℕ) : ℂ)‖ * _ ≤ 1 * _ :=
          mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
      _ ≤ _ := by rw [one_mul]; exact h2
  obtain ⟨T, hT⟩ : ∃ T : ℂ, T = ∑ r ∈ range (k - 1), ∑' j : ℕ, 1 / ((j * k + r + 1 : ℕ) : ℂ) *
      psi (fun w => (w : ℂ) ^ 2) (vv (ζ ^ (r + 1)) (((j * k + r + 1 : ℕ) : ℝ) * t)) := ⟨_, rfl⟩
  rw [← hT]
  have h2kt : 1 + 1 / ((k : ℝ) * t) ≤ 2 / ((k : ℝ) * t) := by
    rw [le_div_iff₀ hu]
    have : (1 + 1 / ((k : ℝ) * t)) * ((k : ℝ) * t) = (k : ℝ) * t + 1 := by field_simp
    linarith
  have hD0 : 0 ≤ D := by
    rw [hD]
    exact Finset.sum_nonneg fun r _ => by positivity
  have hTb : ‖T‖ ≤ D * (2 / ((k : ℝ) * t)) := by
    rw [hT]
    refine (norm_sum_le _ _).trans ?_
    calc ∑ r ∈ range (k - 1), ‖∑' j : ℕ, 1 / ((j * k + r + 1 : ℕ) : ℂ) *
          psi (fun w => (w : ℂ) ^ 2) (vv (ζ ^ (r + 1)) (((j * k + r + 1 : ℕ) : ℝ) * t))‖
        ≤ ∑ r ∈ range (k - 1), 2 / (‖1 - ζ ^ (r + 1)‖ / 2) ^ 3 * (1 + 1 / (k * t)) :=
          Finset.sum_le_sum hclass
      _ = D * (1 + 1 / (k * t)) := by rw [hD, Finset.sum_mul]
      _ ≤ D * (2 / ((k : ℝ) * t)) := mul_le_mul_of_nonneg_left h2kt hD0
  have e1 : π ^ 4 / (45 * (k : ℝ) ^ 4 * t ^ 3) = π ^ 4 / (45 * k * ((k : ℝ) * t) ^ 3) := by
    field_simp
  rw [e1, add_sub_assoc, ← Complex.ofReal_sub]
  refine (norm_add_le _ _).trans ?_
  rw [Complex.norm_real, Real.norm_eq_abs]
  calc ‖T‖ + |∑' j : ℕ, 1 / (((j : ℝ) + 1) * k) * psi2r (((j : ℝ) + 1) * (k * t)) -
        π ^ 4 / (45 * k * ((k : ℝ) * t) ^ 3)|
      ≤ D * (2 / ((k : ℝ) * t)) + 160 * (π ^ 2 / 6) / (k * ((k : ℝ) * t)) := add_le_add hTb hlb
    _ = (2 * D / k + 160 * (π ^ 2 / 6) / (k : ℝ) ^ 2) / t := by
        field_simp

end RationalBilliards.Lambert
