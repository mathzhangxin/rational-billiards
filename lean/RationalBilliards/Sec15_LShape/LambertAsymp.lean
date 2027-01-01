/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec15_LShape.LambertClosed

/-!
# The Lambert series of `σ₁` and `σ₋₁` near a root of unity

For a primitive `k`-th root of unity `ζ` and `z = ζ e^{-t}`, as `t ↓ 0`:

* `sigma_one_asymp`: `∑ σ₁(n) zⁿ = ζ(2)/(k² t²) - 1/(2t) + O(1)`;
* `sigma_neg_one_asymp`:
  `∑ σ₋₁(n) zⁿ = ζ(2)/(k² t) + (1/2) log (k t/2π) + ∑_{ρ=1}^{k-1} (1/2 - ρ/k)(-log (1 - ζ^ρ)) +
  O(t)`.

These are two of the expansions behind Lemma 15.7 of the paper.
-/

open Finset Real Filter Topology

namespace RationalBilliards.Lambert

open RationalBilliards.LShapeArith

/-- Decay of a Lambert series with nonnegative coefficients: `u² ∑ a(n) e^{-nu} ≤ 6 ∑ a(n) e^{-n}`
for `u ≥ 1`. -/
lemma sq_mul_lam_le {a : ℕ → ℝ} {K : ℕ} (ha0 : ∀ n, 0 ≤ a n) (ha : ∀ n, |a n| ≤ (n : ℝ) ^ K)
    (hz : a 0 = 0) {u : ℝ} (hu : 1 ≤ u) : u ^ 2 * lam a u ≤ 6 * lam a 1 := by
  have hs1 := summable_lam ha (u := 1) one_pos
  have hsu := summable_lam ha (u := u) (by linarith)
  have hterm : ∀ n : ℕ, a n * Real.exp (-(n * u)) ≤
      Real.exp (-(u - 1)) * (a n * Real.exp (-(n * 1))) := by
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [hz]
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have h1 : Real.exp (-(n * u)) ≤ Real.exp (-(u - 1)) * Real.exp (-(n * 1)) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.2 (by nlinarith [mul_nonneg (sub_nonneg.2 hn1) (sub_nonneg.2 hu)])
    calc a n * Real.exp (-(n * u)) ≤ a n * (Real.exp (-(u - 1)) * Real.exp (-(n * 1))) :=
          mul_le_mul_of_nonneg_left h1 (ha0 n)
      _ = Real.exp (-(u - 1)) * (a n * Real.exp (-(n * 1))) := by ring
  have h1 : lam a u ≤ Real.exp (-(u - 1)) * lam a 1 := by
    unfold lam
    rw [← tsum_mul_left]
    exact hsu.tsum_le_tsum hterm (hs1.mul_left _)
  have h2 : u ^ 2 * Real.exp (-(u - 1)) ≤ 6 := by
    have h3 := Real.quadratic_le_exp_of_nonneg (x := u - 1) (by linarith)
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
    nlinarith
  have hl : 0 ≤ lam a 1 := tsum_nonneg fun n => mul_nonneg (ha0 n) (Real.exp_pos _).le
  calc u ^ 2 * lam a u ≤ u ^ 2 * (Real.exp (-(u - 1)) * lam a 1) :=
        mul_le_mul_of_nonneg_left h1 (sq_nonneg u)
    _ = (u ^ 2 * Real.exp (-(u - 1))) * lam a 1 := by ring
    _ ≤ 6 * lam a 1 := mul_le_mul_of_nonneg_right h2 hl

/-- The dual argument `4π²/(k t)` is at least one when `k t ≤ 1`. -/
lemma one_le_dual {x : ℝ} (hx : 0 < x) (hx1 : x ≤ 1) : 1 ≤ 4 * π ^ 2 / x := by
  rw [le_div_iff₀ hx]
  have := Real.pi_gt_three
  nlinarith

variable {ζ : ℂ} {k : ℕ}

/-- `∑ σ₁(n) zⁿ = ζ(2)/(k² t²) - 1/(2t) + O(1)` for `z = ζ e^{-t}`. -/
theorem sigma_one_asymp (hω : IsPrimitiveRoot ζ k) (hk : 0 < k) :
    ∃ C : ℝ, ∀ t : ℝ, 0 < t → (k : ℝ) * t ≤ 1 →
      ‖∑' n : ℕ, ((sig 1 n : ℝ) : ℂ) * vv ζ t ^ n -
        ((π ^ 2 / (6 * (k : ℝ) ^ 2 * t ^ 2) - 1 / (2 * t) : ℝ) : ℂ)‖ ≤ C := by
  have hζ : ‖ζ‖ = 1 := by simpa using norm_root_pow hω hk 1
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = ∑ r ∈ range (k - 1),
      (1 / (‖1 - ζ ^ (r + 1)‖ / 2) ^ 2 + 1 / (‖1 - ζ ^ (r + 1)‖ / 2) ^ 4) := ⟨_, rfl⟩
  refine ⟨D + (1 / 24 + 6 * lam (sig 1) 1 / (4 * π ^ 2)), fun t ht hkt => ?_⟩
  have hu : 0 < (k : ℝ) * t := by positivity
  obtain ⟨-, -, -, hsplit⟩ := tsum_classes (g := fun _ => 1) (c := fun w => (w : ℂ)) (K := 1)
    (fun _ => by simp) (fun w => by simp) hk hω.pow_eq_one hζ ht
  have hconv : ∀ n : ℕ, ((sig 1 n : ℝ) : ℂ) * vv ζ t ^ n =
      conv (fun _ => 1) (fun w => (w : ℂ)) n * vv ζ t ^ n := fun n => by rw [conv_sig_one]
  rw [tsum_congr hconv, hsplit]
  simp only [one_mul]
  rw [tsum_last_class (K := 1) (fun w => by simp) conv_sig_one hu, lam_sig_one hu]
  -- the classes `d ≢ 0`
  have hclass : ∀ r ∈ range (k - 1),
      ‖∑' j : ℕ, psi (fun w => (w : ℂ)) (vv (ζ ^ (r + 1)) (((j * k + r + 1 : ℕ) : ℝ) * t)) -
        ζ ^ (r + 1) / (1 - ζ ^ (r + 1)) / ((k * t : ℝ) : ℂ)‖ ≤
      1 / (‖1 - ζ ^ (r + 1)‖ / 2) ^ 2 + 1 / (‖1 - ζ ^ (r + 1)‖ / 2) ^ 4 := by
    intro r hr
    have hr' : r + 1 < k := by have := Finset.mem_range.1 hr; omega
    have hξ := norm_root_pow hω hk (r + 1)
    have hξ1 : ζ ^ (r + 1) ≠ 1 := hω.pow_ne_one_of_pos_of_lt (Nat.succ_ne_zero r) hr'
    have e : ∀ j : ℕ, psi (fun w => (w : ℂ)) (vv (ζ ^ (r + 1)) (((j * k + r + 1 : ℕ) : ℝ) * t)) =
        R2 (ζ ^ (r + 1)) (((r : ℝ) + 1) * t + j * (k * t)) := by
      intro j
      have hx : ((j * k + r + 1 : ℕ) : ℝ) * t = ((r : ℝ) + 1) * t + j * (k * t) := by
        push_cast; ring
      rw [hx, psi_id (norm_vv_lt_one hξ (by positivity))]
      rfl
    rw [tsum_congr e]
    have hrk : ((r : ℝ) + 1) * t ≤ k * t :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hr'.le) ht.le
    have hb := sum_R2 hξ hξ1 (a := ((r : ℝ) + 1) * t) (h := k * t) (by positivity) hu hrk
    refine hb.trans ?_
    have hδ : 0 < ‖1 - ζ ^ (r + 1)‖ / 2 := half_pos (norm_one_sub_pos hξ1)
    have : (k : ℝ) * t / (‖1 - ζ ^ (r + 1)‖ / 2) ^ 4 ≤ 1 / (‖1 - ζ ^ (r + 1)‖ / 2) ^ 4 :=
      div_le_div_of_nonneg_right hkt (by positivity)
    linarith
  have hm : ∑ r ∈ range (k - 1), ζ ^ (r + 1) / (1 - ζ ^ (r + 1)) / ((k * t : ℝ) : ℂ) =
      -((k : ℂ) - 1) / 2 / ((k * t : ℝ) : ℂ) := by
    rw [← Finset.sum_div, sum_root_div hω hk]
  obtain ⟨T, hT⟩ : ∃ T : ℂ, T = ∑ r ∈ range (k - 1), ∑' j : ℕ,
      psi (fun w => (w : ℂ)) (vv (ζ ^ (r + 1)) (((j * k + r + 1 : ℕ) : ℝ) * t)) := ⟨_, rfl⟩
  obtain ⟨L, hL⟩ : ∃ L : ℝ, L = lam (sig 1) (4 * π ^ 2 / (k * t)) := ⟨_, rfl⟩
  rw [← hT, ← hL]
  have hTm : ‖T - -((k : ℂ) - 1) / 2 / ((k * t : ℝ) : ℂ)‖ ≤ D := by
    rw [← hm, hT, ← Finset.sum_sub_distrib, hD]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum hclass)
  have hkc : (k : ℂ) ≠ 0 := by exact_mod_cast hk.ne'
  have htc : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  have hid : T + ((π ^ 2 / (6 * ((k : ℝ) * t) ^ 2) - 1 / (2 * ((k : ℝ) * t)) + 1 / 24 -
        4 * π ^ 2 / ((k : ℝ) * t) ^ 2 * L : ℝ) : ℂ) -
      ((π ^ 2 / (6 * (k : ℝ) ^ 2 * t ^ 2) - 1 / (2 * t) : ℝ) : ℂ) =
      (T - -((k : ℂ) - 1) / 2 / ((k * t : ℝ) : ℂ)) +
        ((1 / 24 - 4 * π ^ 2 / ((k : ℝ) * t) ^ 2 * L : ℝ) : ℂ) := by
    push_cast
    field_simp
    ring
  rw [hid]
  have hL0 : 0 ≤ L := by
    rw [hL]
    exact tsum_nonneg fun n => mul_nonneg (sig_nonneg _ _) (Real.exp_pos _).le
  have hLb : 4 * π ^ 2 / ((k : ℝ) * t) ^ 2 * L ≤ 6 * lam (sig 1) 1 / (4 * π ^ 2) := by
    have h1 := sq_mul_lam_le (a := sig 1) (K := 2) (sig_nonneg 1) (abs_sig_le_sq le_rfl)
      (sig_zero_right 1) (one_le_dual hu hkt)
    rw [← hL] at h1
    have hπ : 0 < π := Real.pi_pos
    have e : 4 * π ^ 2 / ((k : ℝ) * t) ^ 2 * L =
        (4 * π ^ 2 / ((k : ℝ) * t)) ^ 2 * L / (4 * π ^ 2) := by
      field_simp
    rw [e]
    exact div_le_div_of_nonneg_right h1 (by positivity)
  have hreal : ‖((1 / 24 - 4 * π ^ 2 / ((k : ℝ) * t) ^ 2 * L : ℝ) : ℂ)‖ ≤
      1 / 24 + 6 * lam (sig 1) 1 / (4 * π ^ 2) := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_le]
    have h0 : 0 ≤ 4 * π ^ 2 / ((k : ℝ) * t) ^ 2 * L := by positivity
    constructor <;> linarith
  exact (norm_add_le _ _).trans (add_le_add hTm hreal)

/-- `∑ σ₋₁(n) zⁿ = ζ(2)/(k² t) + (1/2) log (k t/2π) + c + O(t)` for `z = ζ e^{-t}`, with
`c = ∑_{ρ=1}^{k-1} (1/2 - ρ/k)(-log (1 - ζ^ρ))`. -/
theorem sigma_neg_one_asymp (hω : IsPrimitiveRoot ζ k) (hk : 0 < k) :
    ∃ C : ℝ, ∀ t : ℝ, 0 < t → (k : ℝ) * t ≤ 1 →
      ‖∑' n : ℕ, ((sig (-1) n : ℝ) : ℂ) * vv ζ t ^ n -
        (((π ^ 2 / (6 * (k : ℝ) ^ 2 * t) + Real.log (k * t / (2 * π)) / 2 : ℝ) : ℂ) +
          ∑ r ∈ range (k - 1), ((1 : ℂ) / 2 - ((r : ℂ) + 1) / k) * R0 (ζ ^ (r + 1)) 0)‖ ≤
      C * t := by
  have hζ : ‖ζ‖ = 1 := by simpa using norm_root_pow hω hk 1
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = ∑ r ∈ range (k - 1),
      (1 / (8 * (‖1 - ζ ^ (r + 1)‖ / 2) ^ 2) + 3 / (2 * (‖1 - ζ ^ (r + 1)‖ / 2))) := ⟨_, rfl⟩
  refine ⟨k * (D + (1 / 24 + lam (sig (-1)) 1)), fun t ht hkt => ?_⟩
  have hu : 0 < (k : ℝ) * t := by positivity
  have hkc : (k : ℂ) ≠ 0 := by exact_mod_cast hk.ne'
  have htc : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  obtain ⟨-, -, -, hsplit⟩ := tsum_classes (g := fun _ => 1) (c := fun w => 1 / (w : ℂ)) (K := 0)
    (fun _ => by simp) (fun w => by
      rw [pow_zero, norm_div, norm_one, Complex.norm_natCast]
      rcases Nat.eq_zero_or_pos w with rfl | hw
      · simp
      · rw [div_le_one (by exact_mod_cast hw)]
        exact_mod_cast hw) hk hω.pow_eq_one hζ ht
  have hconv : ∀ n : ℕ, ((sig (-1) n : ℝ) : ℂ) * vv ζ t ^ n =
      conv (fun _ => 1) (fun w => 1 / (w : ℂ)) n * vv ζ t ^ n := fun n => by
    rw [conv_sig_neg_one]
  have hcw : ∀ w : ℕ, ‖(1 : ℂ) / (w : ℂ)‖ ≤ (w : ℝ) ^ 0 := fun w => by
    rw [pow_zero, norm_div, norm_one, Complex.norm_natCast]
    rcases Nat.eq_zero_or_pos w with rfl | hw
    · simp
    · rw [div_le_one (by exact_mod_cast hw)]
      exact_mod_cast hw
  rw [tsum_congr hconv, hsplit]
  simp only [one_mul]
  rw [tsum_last_class (K := 0) hcw conv_sig_neg_one hu, lam_sig_neg_one hu]
  -- the classes `d ≢ 0`
  have hclass : ∀ r ∈ range (k - 1),
      ‖∑' j : ℕ, psi (fun w => 1 / (w : ℂ)) (vv (ζ ^ (r + 1)) (((j * k + r + 1 : ℕ) : ℝ) * t)) -
        (li2 (ζ ^ (r + 1)) / ((k * t : ℝ) : ℂ) +
          ((1 : ℂ) / 2 - ((r : ℂ) + 1) / k) * R0 (ζ ^ (r + 1)) 0)‖ ≤
      (k : ℝ) * t * (1 / (8 * (‖1 - ζ ^ (r + 1)‖ / 2) ^ 2) +
        3 / (2 * (‖1 - ζ ^ (r + 1)‖ / 2))) := by
    intro r hr
    have hr' : r + 1 < k := by have := Finset.mem_range.1 hr; omega
    have hξ := norm_root_pow hω hk (r + 1)
    have hξ1 : ζ ^ (r + 1) ≠ 1 := hω.pow_ne_one_of_pos_of_lt (Nat.succ_ne_zero r) hr'
    have e : ∀ j : ℕ,
        psi (fun w => 1 / (w : ℂ)) (vv (ζ ^ (r + 1)) (((j * k + r + 1 : ℕ) : ℝ) * t)) =
        R0 (ζ ^ (r + 1)) (((r : ℝ) + 1) * t + j * (k * t)) := by
      intro j
      have hx : ((j * k + r + 1 : ℕ) : ℝ) * t = ((r : ℝ) + 1) * t + j * (k * t) := by
        push_cast; ring
      rw [hx, psi_inv (norm_vv_lt_one hξ (by positivity))]
      rfl
    rw [tsum_congr e]
    have hrk : ((r : ℝ) + 1) * t ≤ k * t :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hr'.le) ht.le
    have hb := sum_R0 hξ hξ1 (a := ((r : ℝ) + 1) * t) (h := k * t) (by positivity) hu hrk
    have e2 : ((1 : ℂ) / 2 - ((((r : ℝ) + 1) * t : ℝ) : ℂ) / ((k * t : ℝ) : ℂ)) =
        (1 : ℂ) / 2 - ((r : ℂ) + 1) / k := by
      push_cast
      field_simp
    rw [e2] at hb
    rw [← sub_sub]
    exact hb
  have hm : ∑ r ∈ range (k - 1), (li2 (ζ ^ (r + 1)) / ((k * t : ℝ) : ℂ) +
        ((1 : ℂ) / 2 - ((r : ℂ) + 1) / k) * R0 (ζ ^ (r + 1)) 0) =
      (π : ℂ) ^ 2 / 6 * (1 / k - 1) / ((k * t : ℝ) : ℂ) +
        ∑ r ∈ range (k - 1), ((1 : ℂ) / 2 - ((r : ℂ) + 1) / k) * R0 (ζ ^ (r + 1)) 0 := by
    rw [Finset.sum_add_distrib, ← Finset.sum_div, sum_li2 hω hk]
  obtain ⟨T, hT⟩ : ∃ T : ℂ, T = ∑ r ∈ range (k - 1), ∑' j : ℕ,
      psi (fun w => 1 / (w : ℂ)) (vv (ζ ^ (r + 1)) (((j * k + r + 1 : ℕ) : ℝ) * t)) := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c : ℂ, c = ∑ r ∈ range (k - 1),
      ((1 : ℂ) / 2 - ((r : ℂ) + 1) / k) * R0 (ζ ^ (r + 1)) 0 := ⟨_, rfl⟩
  obtain ⟨L, hL⟩ : ∃ L : ℝ, L = lam (sig (-1)) (4 * π ^ 2 / (k * t)) := ⟨_, rfl⟩
  rw [← hc] at hm ⊢
  rw [← hT, ← hL]
  have hTm : ‖T - ((π : ℂ) ^ 2 / 6 * (1 / k - 1) / ((k * t : ℝ) : ℂ) + c)‖ ≤ k * t * D := by
    rw [← hm, hT, ← Finset.sum_sub_distrib, hD, Finset.mul_sum]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum hclass)
  have hid : T + ((π ^ 2 / (6 * ((k : ℝ) * t)) + Real.log ((k : ℝ) * t / (2 * π)) / 2 -
        (k : ℝ) * t / 24 + L : ℝ) : ℂ) -
      (((π ^ 2 / (6 * (k : ℝ) ^ 2 * t) + Real.log (k * t / (2 * π)) / 2 : ℝ) : ℂ) + c) =
      (T - ((π : ℂ) ^ 2 / 6 * (1 / k - 1) / ((k * t : ℝ) : ℂ) + c)) +
        ((-((k : ℝ) * t / 24) + L : ℝ) : ℂ) := by
    obtain ⟨lg, hlg⟩ : ∃ lg : ℝ, lg = Real.log ((k : ℝ) * t / (2 * π)) := ⟨_, rfl⟩
    rw [← hlg]
    push_cast
    field_simp
    ring
  rw [hid]
  have hL0 : 0 ≤ L := by
    rw [hL]
    exact tsum_nonneg fun n => mul_nonneg (sig_nonneg _ _) (Real.exp_pos _).le
  have hM0 : 0 ≤ lam (sig (-1)) 1 :=
    tsum_nonneg fun n => mul_nonneg (sig_nonneg _ _) (Real.exp_pos _).le
  have hLb : L ≤ lam (sig (-1)) 1 * ((k : ℝ) * t) := by
    have h1 := sq_mul_lam_le (a := sig (-1)) (K := 2) (sig_nonneg (-1))
      (abs_sig_le_sq (by norm_num)) (sig_zero_right (-1)) (one_le_dual hu hkt)
    rw [← hL] at h1
    have hπ : 3 < π := Real.pi_gt_three
    have h2 : (1 : ℝ) ≤ π ^ 2 := by nlinarith
    have h3 : (4 * π ^ 2 / ((k : ℝ) * t)) ^ 2 * L = 16 * π ^ 4 * L / ((k : ℝ) * t) ^ 2 := by
      field_simp
      ring
    rw [h3, div_le_iff₀ (by positivity)] at h1
    have h4 : (1 : ℝ) ≤ π ^ 4 := by nlinarith
    have h5 : ((k : ℝ) * t) ^ 2 ≤ (k : ℝ) * t := by nlinarith
    nlinarith [mul_nonneg hL0 (sub_nonneg.2 h4), mul_nonneg hM0 (sub_nonneg.2 h5)]
  have hreal : ‖((-((k : ℝ) * t / 24) + L : ℝ) : ℂ)‖ ≤
      (k : ℝ) * t * (1 / 24 + lam (sig (-1)) 1) := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_le]
    constructor <;> nlinarith
  calc ‖(T - ((π : ℂ) ^ 2 / 6 * (1 / k - 1) / ((k * t : ℝ) : ℂ) + c)) +
        ((-((k : ℝ) * t / 24) + L : ℝ) : ℂ)‖
      ≤ k * t * D + (k : ℝ) * t * (1 / 24 + lam (sig (-1)) 1) :=
        (norm_add_le _ _).trans (add_le_add hTm hreal)
    _ = k * (D + (1 / 24 + lam (sig (-1)) 1)) * t := by ring

end RationalBilliards.Lambert
