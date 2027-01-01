/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec15_LShape.LambertThree
import Mathlib.Analysis.Normed.Group.Tannery

/-!
# The Lambert series of `τ(n)` and of `P_n`: closed forms

* `tau_asymp`: `t² ∑ τ(n) zⁿ → 0` for `z = ζ e^{-t}`, `|ζ| = 1`.
* `psi_cP`: with `c(w) = w ∑_{j=2}^{w-1} (j-1)/j²` (so that `P_n = ∑_{w ∣ n} c(w)`),
  `(1 - y)² ∑_{w ≥ 1} c(w) y^w = y² - y² log (1 - y) - y Li₂(y)`.
-/

open Finset Real Filter Topology

namespace RationalBilliards.Lambert

open RationalBilliards.LShapeArith

/-! ### A norm bound for Lambert series with nonnegative coefficients -/

lemma norm_gf_le {a : ℕ → ℝ} {K : ℕ} (ha0 : ∀ n, 0 ≤ a n) (ha : ∀ n, |a n| ≤ (n : ℝ) ^ K)
    {ζ : ℂ} (hζ : ‖ζ‖ = 1) {t : ℝ} (ht : 0 < t) :
    ‖∑' n : ℕ, ((a n : ℝ) : ℂ) * vv ζ t ^ n‖ ≤ lam a t := by
  have hs := summable_lam ha ht
  have hn : ∀ n : ℕ, ‖((a n : ℝ) : ℂ) * vv ζ t ^ n‖ = a n * Real.exp (-(n * t)) := by
    intro n
    rw [norm_mul, norm_pow, norm_vv hζ, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (ha0 n), exp_neg_nat_mul]
  have hs' : Summable fun n : ℕ => ‖((a n : ℝ) : ℂ) * vv ζ t ^ n‖ := by
    simp only [hn]
    exact hs
  refine (norm_tsum_le_tsum_norm hs').trans (le_of_eq ?_)
  unfold lam
  exact tsum_congr hn

/-! ### The series of `τ(n)` -/

/-- `e^{-x}/(1 - e^{-x}) = 1/(e^x - 1)`. -/
noncomputable def qexp (x : ℝ) : ℝ := Real.exp (-x) / (1 - Real.exp (-x))

lemma qexp_nonneg {x : ℝ} (hx : 0 < x) : 0 ≤ qexp x := by
  unfold qexp
  have := exp_neg_lt_one hx
  exact div_nonneg (Real.exp_pos _).le (by linarith)

lemma qexp_eq {x : ℝ} (hx : 0 < x) : qexp x = 1 / (Real.exp x - 1) := by
  unfold qexp
  have h1 : (1 : ℝ) < Real.exp x := by linarith [Real.add_one_le_exp x]
  rw [Real.exp_neg]
  have h2 : Real.exp x ≠ 0 := (Real.exp_pos x).ne'
  have h3 : Real.exp x - 1 ≠ 0 := by linarith
  field_simp

lemma qexp_le_inv {x : ℝ} (hx : 0 < x) : qexp x ≤ 1 / x := by
  rw [qexp_eq hx]
  exact one_div_le_one_div_of_le hx (by linarith [Real.add_one_le_exp x])

lemma qexp_le_two_div_sq {x : ℝ} (hx : 0 < x) : qexp x ≤ 2 / x ^ 2 := by
  rw [qexp_eq hx]
  have h1 := Real.quadratic_le_exp_of_nonneg hx.le
  rw [div_le_div_iff₀ (by nlinarith) (by positivity)]
  nlinarith

lemma lam_sig_zero {t : ℝ} (ht : 0 < t) :
    lam (sig 0) t = ∑' j : ℕ, qexp (((j : ℝ) + 1) * t) := by
  have h := tsum_last_class (c := fun _ => (1 : ℂ)) (K := 0) (fun w => by simp) conv_sig_zero ht
  have e : ∀ j : ℕ, psi (fun _ => (1 : ℂ)) (vv 1 (((j + 1 : ℕ) : ℝ) * t)) =
      ((qexp (((j : ℝ) + 1) * t) : ℝ) : ℂ) := by
    intro j
    have hx : 0 < ((j + 1 : ℕ) : ℝ) * t := by positivity
    rw [psi_one (norm_vv_lt_one norm_one hx), vv_one]
    unfold qexp
    push_cast
    rfl
  rw [tsum_congr e, ← Complex.ofReal_tsum] at h
  exact (Complex.ofReal_injective h).symm

theorem tendsto_sq_mul_lam_sig_zero :
    Tendsto (fun t : ℝ => t ^ 2 * lam (sig 0) t) (𝓝[>] 0) (𝓝 0) := by
  have hj : ∀ j : ℕ, (0 : ℝ) < (j : ℝ) + 1 := fun j => by positivity
  have hT : Tendsto (fun t : ℝ => ∑' j : ℕ, t ^ 2 * qexp (((j : ℝ) + 1) * t)) (𝓝[>] 0)
      (𝓝 (∑' _j : ℕ, (0 : ℝ))) := by
    refine tendsto_tsum_of_dominated_convergence
      (bound := fun j : ℕ => 2 * (1 / ((j : ℝ) + 1) ^ 2)) (hasSum_zeta_two_succ.mul_left 2).summable
      (fun j => ?_) ?_
    · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id) ?_ ?_
      · filter_upwards [self_mem_nhdsWithin] with t ht
        exact mul_nonneg (sq_nonneg t) (qexp_nonneg (mul_pos (hj j) ht))
      · filter_upwards [self_mem_nhdsWithin] with t ht
        have ht0 : (0 : ℝ) < t := ht
        have h1 := qexp_le_inv (mul_pos (hj j) ht0)
        have h2 : t ^ 2 * (1 / (((j : ℝ) + 1) * t)) ≤ t := by
          have h3 : t ^ 2 * (1 / (((j : ℝ) + 1) * t)) = t / ((j : ℝ) + 1) := by
            have := hj j
            field_simp
          rw [h3]
          exact div_le_self ht0.le (by linarith [Nat.cast_nonneg (α := ℝ) j])
        exact (mul_le_mul_of_nonneg_left h1 (sq_nonneg t)).trans h2
    · filter_upwards [self_mem_nhdsWithin] with t ht j
      have ht0 : (0 : ℝ) < t := ht
      have hx := mul_pos (hj j) ht0
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg t) (qexp_nonneg hx))]
      have h1 := qexp_le_two_div_sq hx
      have h2 : t ^ 2 * (2 / (((j : ℝ) + 1) * t) ^ 2) = 2 * (1 / ((j : ℝ) + 1) ^ 2) := by
        have := hj j
        field_simp
      rw [← h2]
      exact mul_le_mul_of_nonneg_left h1 (sq_nonneg t)
  rw [tsum_zero] at hT
  refine hT.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [lam_sig_zero ht, tsum_mul_left]

/-- `t² ∑ τ(n) zⁿ → 0` for `z = ζ e^{-t}`. -/
theorem tau_asymp {ζ : ℂ} (hζ : ‖ζ‖ = 1) :
    Tendsto (fun t : ℝ => (t : ℂ) ^ 2 * ∑' n : ℕ, ((sig 0 n : ℝ) : ℂ) * vv ζ t ^ n) (𝓝[>] 0)
      (𝓝 0) := by
  refine squeeze_zero_norm' ?_ tendsto_sq_mul_lam_sig_zero
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht0 : (0 : ℝ) < t := ht
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht0]
  exact mul_le_mul_of_nonneg_left
    (norm_gf_le (K := 2) (sig_nonneg 0) (abs_sig_le_sq (by norm_num)) hζ ht0) (sq_nonneg t)

/-! ### The weights of `P_n` -/

/-- `b_j = (j - 1)/j²`. -/
noncomputable def bP (j : ℕ) : ℝ := ((j : ℝ) - 1) / (j : ℝ) ^ 2

/-- `β(w) = ∑_{j=2}^{w-1} (j - 1)/j²`. -/
noncomputable def betaP (w : ℕ) : ℝ := ∑ j ∈ Ico 2 w, bP j

/-- `c(w) = w β(w)`, so that `P_n = ∑_{w ∣ n} c(w)`. -/
noncomputable def cPr (w : ℕ) : ℝ := (w : ℝ) * betaP w

/-- The weight `c(w)` as a complex number. -/
noncomputable def cP (w : ℕ) : ℂ := ((cPr w : ℝ) : ℂ)

lemma bP_one : bP 1 = 0 := by simp [bP]

lemma bP_bounds {j : ℕ} (hj : 1 ≤ j) : 0 ≤ bP j ∧ bP j ≤ 1 := by
  unfold bP
  have h1 : (1 : ℝ) ≤ j := by exact_mod_cast hj
  constructor
  · exact div_nonneg (by linarith) (by positivity)
  · rw [div_le_one (by positivity)]
    nlinarith

lemma betaP_nonneg (w : ℕ) : 0 ≤ betaP w :=
  Finset.sum_nonneg fun j hj => (bP_bounds (by have := (Finset.mem_Ico.1 hj).1; omega)).1

lemma betaP_le (w : ℕ) : betaP w ≤ w := by
  unfold betaP
  calc ∑ j ∈ Ico 2 w, bP j ≤ ∑ _j ∈ Ico 2 w, (1 : ℝ) :=
        Finset.sum_le_sum fun j hj => (bP_bounds (by have := (Finset.mem_Ico.1 hj).1; omega)).2
    _ = ((w - 2 : ℕ) : ℝ) := by simp
    _ ≤ w := by exact_mod_cast Nat.sub_le w 2

lemma norm_cP_le (w : ℕ) : ‖cP w‖ ≤ (w : ℝ) ^ 2 := by
  unfold cP cPr
  rw [Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg (Nat.cast_nonneg w) (betaP_nonneg w)), sq]
  exact mul_le_mul_of_nonneg_left (betaP_le w) (Nat.cast_nonneg w)

lemma conv_cP (n : ℕ) : conv (fun _ => 1) cP n = ((Pn n : ℝ) : ℂ) := by
  rw [conv_one]
  unfold cP Pn
  rw [Complex.ofReal_sum]
  rfl

lemma betaP_succ {w : ℕ} (hw : 1 ≤ w) : betaP (w + 1) = betaP w + bP w := by
  unfold betaP
  rcases Nat.lt_or_ge w 2 with h | h
  · have hw1 : w = 1 := by omega
    subst hw1
    simp [bP_one]
  · exact Finset.sum_Ico_succ_top h _

lemma cPr_zero : cPr 0 = 0 := by simp [cPr]

lemma cPr_one : cPr 1 = 0 := by simp [cPr, betaP]

lemma cPr_two : cPr 2 = 0 := by simp [cPr, betaP]

/-- The second difference of `c`. -/
lemma cPr_second_diff (m : ℕ) :
    cPr (m + 3) - 2 * cPr (m + 2) + cPr (m + 1) = 1 / ((m : ℝ) + 1) - 1 / ((m : ℝ) + 2) ^ 2 := by
  unfold cPr
  rw [betaP_succ (w := m + 2) (by omega), betaP_succ (w := m + 1) (by omega)]
  unfold bP
  push_cast
  have h1 : (m : ℝ) + 1 ≠ 0 := by positivity
  have h2 : (m : ℝ) + 2 ≠ 0 := by positivity
  field_simp
  ring

/-! ### The closed form -/

/-- Multiplying a power series by `(1 - y)²`. -/
lemma sq_mul_tsum {a : ℕ → ℂ} {y : ℂ} (hs : Summable fun w : ℕ => a w * y ^ w) :
    (1 - y) ^ 2 * ∑' w : ℕ, a w * y ^ w =
      a 0 + (a 1 - 2 * a 0) * y +
        ∑' w : ℕ, (a (w + 2) - 2 * a (w + 1) + a w) * y ^ (w + 2) := by
  obtain ⟨S, hS⟩ : ∃ S : ℂ, S = ∑' w : ℕ, a w * y ^ w := ⟨_, rfl⟩
  have h : HasSum (fun w : ℕ => a w * y ^ w) S := hS ▸ hs.hasSum
  have H2 := (hasSum_nat_add_iff' (f := fun w : ℕ => a w * y ^ w) 2).2 h
  have H1 := (hasSum_nat_add_iff' (f := fun w : ℕ => a w * y ^ w) 1).2 h
  have H := (H2.sub ((H1.mul_left y).mul_left 2)).add (h.mul_left (y ^ 2))
  have e : (fun w : ℕ => a (w + 2) * y ^ (w + 2) - 2 * (y * (a (w + 1) * y ^ (w + 1))) +
      y ^ 2 * (a w * y ^ w)) = fun w : ℕ => (a (w + 2) - 2 * a (w + 1) + a w) * y ^ (w + 2) := by
    funext w
    ring
  rw [e] at H
  rw [← hS, H.tsum_eq]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  ring

/-- `Li₂(y) = ∑_{m ≥ 1} y^m/m²` as a series. -/
noncomputable def Liser (y : ℂ) : ℂ := ∑' m : ℕ, y ^ (m + 1) / ((m : ℂ) + 1) ^ 2

lemma norm_natCast_add_one (m : ℕ) : ‖((m : ℂ) + 1)‖ = (m : ℝ) + 1 := by
  rw [show ((m : ℂ) + 1) = (((m : ℝ) + 1 : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (by positivity)]

lemma hasSum_Liser {y : ℂ} (hy : ‖y‖ ≤ 1) :
    HasSum (fun m : ℕ => y ^ (m + 1) / ((m : ℂ) + 1) ^ 2) (Liser y) ∧ ‖Liser y‖ ≤ π ^ 2 / 6 := by
  have hb : ∀ m : ℕ, ‖y ^ (m + 1) / ((m : ℂ) + 1) ^ 2‖ ≤ 1 / ((m : ℝ) + 1) ^ 2 := by
    intro m
    rw [norm_div, norm_pow, norm_pow, norm_natCast_add_one]
    exact div_le_div_of_nonneg_right (pow_le_one₀ (norm_nonneg _) hy) (by positivity)
  have hs : Summable fun m : ℕ => y ^ (m + 1) / ((m : ℂ) + 1) ^ 2 :=
    Summable.of_norm_bounded hasSum_zeta_two_succ.summable hb
  refine ⟨hs.hasSum, ?_⟩
  have := (norm_tsum_le_tsum_norm hs.norm).trans
    (hs.norm.tsum_le_tsum hb hasSum_zeta_two_succ.summable)
  rwa [hasSum_zeta_two_succ.tsum_eq] at this

/-- **The closed form of `∑ c(w) y^w`**:
`(1 - y)² ∑_{w ≥ 1} c(w) y^w = y² - y² log (1 - y) - y Li₂(y)`. -/
theorem psi_cP {y : ℂ} (hy : ‖y‖ < 1) :
    (1 - y) ^ 2 * psi cP y = y ^ 2 + y ^ 2 * (-Complex.log (1 - y)) - y * Liser y := by
  have hs : Summable fun w : ℕ => cP w * y ^ w := by
    refine Summable.of_norm_bounded (summable_norm_pow_mul_geometric_of_norm_lt_one 2 hy) fun w => ?_
    rw [norm_mul, norm_mul, norm_pow, norm_pow, Complex.norm_natCast]
    exact mul_le_mul_of_nonneg_right (norm_cP_le w) (by positivity)
  have h0 : cP 0 = 0 := by simp [cP, cPr_zero]
  have h1 : cP 1 = 0 := by simp [cP, cPr_one]
  have h2 : cP 2 = 0 := by simp [cP, cPr_two]
  have hpsi : psi cP y = ∑' w : ℕ, cP w * y ^ w := by
    rw [hs.tsum_eq_zero_add, h0, zero_mul, zero_add]
    rfl
  rw [hpsi, sq_mul_tsum hs, h0, h1]
  -- the second differences
  have hE : ∀ m : ℕ, (cP (m + 1 + 2) - 2 * cP (m + 1 + 1) + cP (m + 1)) * y ^ (m + 1 + 2) =
      y ^ 2 * (y ^ (m + 1) / ((m : ℂ) + 1)) - y * (y ^ (m + 2) / ((m : ℂ) + 2) ^ 2) := by
    intro m
    have h3 : cP (m + 1 + 2) - 2 * cP (m + 1 + 1) + cP (m + 1) =
        ((1 / ((m : ℝ) + 1) - 1 / ((m : ℝ) + 2) ^ 2 : ℝ) : ℂ) := by
      rw [← cPr_second_diff m]
      unfold cP
      push_cast
      rfl
    rw [h3]
    push_cast
    ring
  have hL := (Complex.hasSum_taylorSeries_neg_log' hy).mul_left (y ^ 2)
  have hLi := (hasSum_Liser hy.le).1
  have hLi' := (hasSum_nat_add_iff' (f := fun m : ℕ => y ^ (m + 1) / ((m : ℂ) + 1) ^ 2) 1).2 hLi
  have e1 : (fun m : ℕ => y ^ (m + 1 + 1) / (((m + 1 : ℕ) : ℂ) + 1) ^ 2) =
      fun m : ℕ => y ^ (m + 2) / ((m : ℂ) + 2) ^ 2 := by
    funext m
    push_cast
    ring_nf
  rw [e1] at hLi'
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at hLi'
  have hsum := hL.sub (hLi'.mul_left y)
  have hsE : Summable fun w : ℕ => (cP (w + 2) - 2 * cP (w + 1) + cP w) * y ^ (w + 2) := by
    refine (summable_nat_add_iff 1).1 ?_
    simp only [hE]
    exact hsum.summable
  rw [hsE.tsum_eq_zero_add, h0, h1, h2, tsum_congr hE, hsum.tsum_eq]
  simp
  ring

end RationalBilliards.Lambert
