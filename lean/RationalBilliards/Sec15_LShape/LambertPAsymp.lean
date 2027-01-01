/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec15_LShape.LambertP

/-!
# The Lambert series of `P_n` near a root of unity

* `lam_Pn_asymp`: `τ² ∑ P_n e^{-nτ} + ζ(2) log τ → ζ(2)(1 - ζ(2)) + ζ'(2)` as `τ ↓ 0`;
* `P_asymp`: for a primitive `k`-th root of unity `ζ` and `z = ζ e^{-t}`,
  `t² ∑ P_n zⁿ + (ζ(2)/k²) log t → (ζ(2)/k²)(1 - ζ(2) - log k) + ζ'(2)/k²`.

Here `ζ(2) = π²/6` and `ζ'(2) = -∑ (log n)/n²` (`zetaDeriv2`).
-/

open Finset Real Filter Topology

namespace RationalBilliards.Lambert

open RationalBilliards.LShapeArith

/-- `∑ (log n)/n²` converges. -/
lemma summable_log_div_sq : Summable fun n : ℕ => Real.log n / (n : ℝ) ^ 2 := by
  obtain ⟨f, hf⟩ : ∃ f : ℕ → ℝ, f = fun n : ℕ => Real.log n / (n : ℝ) ^ 2 := ⟨_, rfl⟩
  have hf0 : ∀ n, 0 ≤ f n := fun n => by
    rw [hf]
    exact div_nonneg (Real.log_natCast_nonneg n) (by positivity)
  obtain ⟨F, hF⟩ : ∃ F : ℝ → ℝ, F = fun x : ℝ => (Real.log x + 1) / x := ⟨_, rfl⟩
  have hstep : ∀ m : ℕ, f (m + 4) ≤ F (m + 3) - F (m + 4) := by
    intro m
    have h := log_div_sq_le (x := (m : ℝ) + 3) (by linarith [Nat.cast_nonneg (α := ℝ) m])
    rw [hf, hF]
    simp only
    push_cast
    rw [show (m : ℝ) + 3 + 1 = (m : ℝ) + 4 by ring] at h
    exact h
  have hFpos : ∀ N : ℕ, 0 ≤ F (N + 3) := fun N => by
    rw [hF]
    have h1 : (0 : ℝ) ≤ Real.log ((N : ℝ) + 3) :=
      Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) N])
    have h2 : (0 : ℝ) < (N : ℝ) + 3 := by linarith [Nat.cast_nonneg (α := ℝ) N]
    positivity
  have hpartial : ∀ N : ℕ, ∑ m ∈ range N, f (m + 4) ≤ F 3 := by
    intro N
    have htel : ∑ m ∈ range N, f (m + 4) ≤ F 3 - F (N + 3) := by
      induction N with
      | zero => simp
      | succ N ih =>
        rw [Finset.sum_range_succ]
        have := hstep N
        push_cast
        rw [show (N : ℝ) + 1 + 3 = (N : ℝ) + 4 by ring]
        linarith
    linarith [hFpos N]
  have hsum4 : Summable fun m : ℕ => f (m + 4) :=
    summable_of_sum_range_le (fun m => hf0 (m + 4)) hpartial
  have hsum : Summable f := (summable_nat_add_iff 4).1 hsum4
  rw [← hf]
  exact hsum

/-- `∑_{j ≥ 0} log (j + 1)/(j + 1)² = -ζ'(2)`. -/
lemma hasSum_log_div_sq_succ :
    HasSum (fun j : ℕ => Real.log ((j : ℝ) + 1) / ((j : ℝ) + 1) ^ 2) (-zetaDeriv2) := by
  have h := summable_log_div_sq
  have h1 := h.tsum_eq_zero_add
  have h2 : HasSum (fun j : ℕ => Real.log ((j + 1 : ℕ) : ℝ) / (((j + 1 : ℕ) : ℝ)) ^ 2)
      (∑' j : ℕ, Real.log ((j + 1 : ℕ) : ℝ) / (((j + 1 : ℕ) : ℝ)) ^ 2) :=
    ((summable_nat_add_iff 1).2 h).hasSum
  have h3 : -zetaDeriv2 = ∑' j : ℕ, Real.log ((j + 1 : ℕ) : ℝ) / (((j + 1 : ℕ) : ℝ)) ^ 2 := by
    unfold zetaDeriv2
    rw [neg_neg, h1]
    simp
  rw [h3]
  have e : (fun j : ℕ => Real.log ((j : ℝ) + 1) / ((j : ℝ) + 1) ^ 2) =
      fun j : ℕ => Real.log ((j + 1 : ℕ) : ℝ) / (((j + 1 : ℕ) : ℝ)) ^ 2 := by
    funext j
    push_cast
    rfl
  rw [e]
  exact h2

/-! ### The real closed form -/

/-- `Li₂(r) = ∑_{m ≥ 1} r^m/m²` for real `r`. -/
noncomputable def Li2r (r : ℝ) : ℝ := ∑' m : ℕ, r ^ (m + 1) / ((m : ℝ) + 1) ^ 2

/-- `∑_{w ≥ 1} c(w) e^{-wx}` in closed form. -/
noncomputable def psiPr (x : ℝ) : ℝ :=
  (Real.exp (-x) ^ 2 + Real.exp (-x) ^ 2 * (-Real.log (1 - Real.exp (-x))) -
    Real.exp (-x) * Li2r (Real.exp (-x))) / (1 - Real.exp (-x)) ^ 2

lemma Liser_ofReal (r : ℝ) : Liser (r : ℂ) = ((Li2r r : ℝ) : ℂ) := by
  unfold Liser Li2r
  rw [Complex.ofReal_tsum]
  refine tsum_congr fun m => ?_
  push_cast
  rfl

lemma Li2r_bounds {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 1) : 0 ≤ Li2r r ∧ Li2r r ≤ π ^ 2 / 6 := by
  have hb : ∀ m : ℕ, r ^ (m + 1) / ((m : ℝ) + 1) ^ 2 ≤ 1 / ((m : ℝ) + 1) ^ 2 := fun m =>
    div_le_div_of_nonneg_right (pow_le_one₀ h0 h1) (by positivity)
  have hn : ∀ m : ℕ, 0 ≤ r ^ (m + 1) / ((m : ℝ) + 1) ^ 2 := fun m => by positivity
  have hs : Summable fun m : ℕ => r ^ (m + 1) / ((m : ℝ) + 1) ^ 2 :=
    Summable.of_nonneg_of_le hn hb hasSum_zeta_two_succ.summable
  refine ⟨tsum_nonneg hn, ?_⟩
  have := hs.tsum_le_tsum hb hasSum_zeta_two_succ.summable
  rwa [hasSum_zeta_two_succ.tsum_eq] at this

lemma psi_cP_vv_one {x : ℝ} (hx : 0 < x) : psi cP (vv 1 x) = ((psiPr x : ℝ) : ℂ) := by
  have hy := norm_vv_lt_one norm_one hx
  have h := psi_cP hy
  have h1 := one_sub_ne_zero hy
  have h2 : psi cP (vv 1 x) = (vv 1 x ^ 2 + vv 1 x ^ 2 * (-Complex.log (1 - vv 1 x)) -
      vv 1 x * Liser (vv 1 x)) / (1 - vv 1 x) ^ 2 := by
    rw [← h]
    field_simp
  rw [h2, vv_one, Liser_ofReal]
  have hr : 0 ≤ 1 - Real.exp (-x) := by linarith [exp_neg_lt_one hx]
  have hlog : Complex.log (1 - ((Real.exp (-x) : ℝ) : ℂ)) =
      ((Real.log (1 - Real.exp (-x)) : ℝ) : ℂ) := by
    rw [Complex.ofReal_log hr]
    push_cast
    rfl
  rw [hlog]
  unfold psiPr
  push_cast
  rfl

/-! ### The error term `ε(x) = x² Ψ(x) - (1 - ζ(2) - log x)` -/

/-- `ε(x) = x² ∑ c(w) e^{-wx} - (1 - ζ(2) - log x)`. -/
noncomputable def epsP (x : ℝ) : ℝ := x ^ 2 * psiPr x - (1 - π ^ 2 / 6 - Real.log x)

/-- `w(x) = x e^{-x}/(1 - e^{-x}) = x/(e^x - 1)`. -/
noncomputable def wexp (x : ℝ) : ℝ := x * Real.exp (-x) / (1 - Real.exp (-x))

lemma wexp_bounds {x : ℝ} (hx : 0 < x) : 0 < wexp x ∧ 1 - x ≤ wexp x ∧ wexp x ≤ 1 := by
  have hr0 : 0 < Real.exp (-x) := Real.exp_pos _
  have hr1 := exp_neg_lt_one hx
  have hD : 0 < 1 - Real.exp (-x) := by linarith
  have h1 : Real.exp (-x) * (1 + x) ≤ 1 := by
    have h2 : Real.exp (-x) ≤ 1 / (1 + x) := by
      rw [Real.exp_neg, one_div]
      exact inv_anti₀ (by linarith) (by linarith [Real.add_one_le_exp x])
    have := (le_div_iff₀ (by linarith : (0 : ℝ) < 1 + x)).1 h2
    linarith
  have h3 : 1 - x ≤ Real.exp (-x) := by linarith [Real.add_one_le_exp (-x)]
  unfold wexp
  refine ⟨by positivity, ?_, ?_⟩
  · rw [le_div_iff₀ hD]
    nlinarith
  · rw [div_le_one hD]
    nlinarith

lemma epsP_eq {x : ℝ} (hx : 0 < x) :
    epsP x = (wexp x ^ 2 - 1) + (1 - wexp x ^ 2) * Real.log x + wexp x ^ 2 * x +
      wexp x ^ 2 * Real.log (wexp x) +
      (π ^ 2 / 6 - wexp x ^ 2 / Real.exp (-x) * Li2r (Real.exp (-x))) := by
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = Real.exp (-x) := ⟨_, rfl⟩
  have hr0 : 0 < r := hr ▸ Real.exp_pos _
  have hr1 : r < 1 := hr ▸ exp_neg_lt_one hx
  have hD : 0 < 1 - r := by linarith
  have hlw : Real.log (wexp x) = Real.log x + -x - Real.log (1 - r) := by
    unfold wexp
    rw [← hr, Real.log_div (mul_pos hx hr0).ne' hD.ne', Real.log_mul hx.ne' hr0.ne', hr,
      Real.log_exp]
  have hlD : Real.log (1 - r) = Real.log x - x - Real.log (wexp x) := by linarith
  have hw : wexp x = x * r / (1 - r) := by unfold wexp; rw [← hr]
  unfold epsP psiPr
  rw [← hr, hlD]
  obtain ⟨lw, hlwdef⟩ : ∃ lw : ℝ, lw = Real.log (wexp x) := ⟨_, rfl⟩
  rw [← hlwdef, hw]
  field_simp
  ring

lemma tendsto_exp_neg_nhdsGT : Tendsto (fun x : ℝ => Real.exp (-x)) (𝓝[>] 0) (𝓝 1) := by
  have h : Tendsto (fun x : ℝ => Real.exp (-x)) (𝓝 0) (𝓝 (Real.exp (-0))) :=
    (Real.continuous_exp.comp continuous_neg).tendsto 0
  rw [neg_zero, Real.exp_zero] at h
  exact tendsto_nhdsWithin_of_tendsto_nhds h

lemma tendsto_id_nhdsGT : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) :=
  tendsto_nhdsWithin_of_tendsto_nhds tendsto_id

lemma tendsto_wexp : Tendsto wexp (𝓝[>] 0) (𝓝 1) := by
  have h1 : Tendsto (fun x : ℝ => 1 - x) (𝓝[>] 0) (𝓝 1) := by
    have := (tendsto_const_nhds (x := (1 : ℝ))).sub tendsto_id_nhdsGT
    rwa [sub_zero] at this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h1 tendsto_const_nhds ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with x hx
    exact (wexp_bounds hx).2.1
  · filter_upwards [self_mem_nhdsWithin] with x hx
    exact (wexp_bounds hx).2.2

lemma tendsto_Li2r : Tendsto (fun x : ℝ => Li2r (Real.exp (-x))) (𝓝[>] 0) (𝓝 (π ^ 2 / 6)) := by
  rw [← hasSum_zeta_two_succ.tsum_eq]
  unfold Li2r
  refine tendsto_tsum_of_dominated_convergence
    (bound := fun m : ℕ => 1 / ((m : ℝ) + 1) ^ 2) hasSum_zeta_two_succ.summable (fun m => ?_) ?_
  · have h := (tendsto_exp_neg_nhdsGT.pow (m + 1)).div_const (((m : ℝ) + 1) ^ 2)
    rwa [one_pow] at h
  · filter_upwards [self_mem_nhdsWithin] with x hx m
    have hx0 : (0 : ℝ) < x := hx
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact div_le_div_of_nonneg_right
      (pow_le_one₀ (Real.exp_pos _).le (exp_neg_lt_one hx0).le) (by positivity)

/-- `ε(x) → 0` as `x ↓ 0`. -/
theorem tendsto_epsP : Tendsto epsP (𝓝[>] 0) (𝓝 0) := by
  have hw := tendsto_wexp
  have hw2 := hw.pow 2
  have hlog : Tendsto (fun x : ℝ => (1 - wexp x ^ 2) * Real.log x) (𝓝[>] 0) (𝓝 0) := by
    have h0 : Tendsto (fun x : ℝ => 2 * |x * Real.log x|) (𝓝[>] 0) (𝓝 0) := by
      have h1 : Tendsto (fun x : ℝ => x * Real.log x) (𝓝 0) (𝓝 (0 * Real.log 0)) :=
        Real.continuous_mul_log.tendsto 0
      rw [zero_mul] at h1
      have h1' : Tendsto (fun x : ℝ => x * Real.log x) (𝓝[>] 0) (𝓝 0) :=
        tendsto_nhdsWithin_of_tendsto_nhds h1
      have h2 := h1'.abs.const_mul 2
      rwa [abs_zero, mul_zero] at h2
    refine squeeze_zero_norm' ?_ h0
    filter_upwards [self_mem_nhdsWithin] with x hx
    have hx0 : (0 : ℝ) < x := hx
    obtain ⟨hw0, hwl, hwu⟩ := wexp_bounds hx0
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos hx0]
    have h3 : |1 - wexp x ^ 2| ≤ 2 * x := by
      rw [abs_of_nonneg (by nlinarith)]
      nlinarith
    calc |1 - wexp x ^ 2| * |Real.log x| ≤ 2 * x * |Real.log x| :=
          mul_le_mul_of_nonneg_right h3 (abs_nonneg _)
      _ = 2 * (x * |Real.log x|) := by ring
  have hwl : Tendsto (fun x : ℝ => wexp x ^ 2 * Real.log (wexp x)) (𝓝[>] 0)
      (𝓝 (1 ^ 2 * Real.log 1)) := hw2.mul (hw.log one_ne_zero)
  have hli : Tendsto (fun x : ℝ => wexp x ^ 2 / Real.exp (-x) * Li2r (Real.exp (-x))) (𝓝[>] 0)
      (𝓝 (1 ^ 2 / 1 * (π ^ 2 / 6))) :=
    (hw2.div tendsto_exp_neg_nhdsGT one_ne_zero).mul tendsto_Li2r
  have hall := ((((hw2.sub_const 1).add hlog).add (hw2.mul tendsto_id_nhdsGT)).add hwl).add
    (hli.const_sub (π ^ 2 / 6))
  have hval : (1 : ℝ) ^ 2 - 1 + 0 + 1 ^ 2 * 0 + 1 ^ 2 * Real.log 1 +
      (π ^ 2 / 6 - 1 ^ 2 / 1 * (π ^ 2 / 6)) = 0 := by
    rw [Real.log_one]
    ring
  rw [hval] at hall
  refine hall.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  exact (epsP_eq hx).symm

lemma pi_sq_div_six_le : π ^ 2 / 6 ≤ 2 := by
  have h1 := Real.pi_lt_d2
  have h2 := Real.pi_pos
  nlinarith

lemma epsP_bound_small {x : ℝ} (hx : 0 < x) (hx1 : x ≤ 1) : |epsP x| ≤ 27 := by
  obtain ⟨hw0, hwl, hwu⟩ := wexp_bounds hx
  have hπ := pi_sq_div_six_le
  have hπ0 : 0 ≤ π ^ 2 / 6 := by positivity
  have hr0 : 0 < Real.exp (-x) := Real.exp_pos _
  have hr1 := exp_neg_lt_one hx
  obtain ⟨hL0, hL1⟩ := Li2r_bounds hr0.le hr1.le
  have hr3 : 1 / 3 ≤ Real.exp (-x) := by
    have h1 : Real.exp (-1) ≤ Real.exp (-x) := Real.exp_le_exp.2 (by linarith)
    have h2 : (1 : ℝ) / 3 ≤ Real.exp (-1) := by
      rw [Real.exp_neg, one_div]
      exact inv_anti₀ (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
    linarith
  have hlx : Real.log x ≤ 0 := Real.log_nonpos hx.le hx1
  have hlx' : x - 1 ≤ x * Real.log x := by
    have := Real.one_sub_inv_le_log_of_pos hx
    have h2 : x * (1 - x⁻¹) = x - 1 := by field_simp
    nlinarith
  have hlw : Real.log (wexp x) ≤ 0 := Real.log_nonpos hw0.le hwu
  have hlw' : wexp x - 1 ≤ wexp x * Real.log (wexp x) := by
    have := Real.one_sub_inv_le_log_of_pos hw0
    have h2 : wexp x * (1 - (wexp x)⁻¹) = wexp x - 1 := by field_simp
    nlinarith
  have hw2 : wexp x ^ 2 ≤ 1 := pow_le_one₀ hw0.le hwu
  have hw2' : 0 ≤ wexp x ^ 2 := sq_nonneg _
  -- the five terms
  have t2a : (1 - wexp x ^ 2) * Real.log x ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by linarith) hlx
  have t2b : -2 ≤ (1 - wexp x ^ 2) * Real.log x := by
    have h1 : 1 - wexp x ^ 2 ≤ 2 * x := by nlinarith
    have h2 : (2 * x) * Real.log x ≤ (1 - wexp x ^ 2) * Real.log x :=
      mul_le_mul_of_nonpos_right h1 hlx
    nlinarith
  have t3a : 0 ≤ wexp x ^ 2 * x := by positivity
  have t3b : wexp x ^ 2 * x ≤ 1 := by nlinarith
  have t4a : wexp x ^ 2 * Real.log (wexp x) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hw2' hlw
  have t4b : -1 ≤ wexp x ^ 2 * Real.log (wexp x) := by
    have h1 : wexp x ^ 2 * Real.log (wexp x) = wexp x * (wexp x * Real.log (wexp x)) := by ring
    rw [h1]
    nlinarith
  have t5a : 0 ≤ wexp x ^ 2 / Real.exp (-x) * Li2r (Real.exp (-x)) := by positivity
  have t5b : wexp x ^ 2 / Real.exp (-x) * Li2r (Real.exp (-x)) ≤ 6 := by
    have h1 : wexp x ^ 2 / Real.exp (-x) ≤ 3 := by
      rw [div_le_iff₀ hr0]
      nlinarith
    calc wexp x ^ 2 / Real.exp (-x) * Li2r (Real.exp (-x)) ≤ 3 * 2 :=
          mul_le_mul h1 (hL1.trans hπ) hL0 (by norm_num)
      _ = 6 := by norm_num
  rw [epsP_eq hx, abs_le]
  constructor <;> linarith

lemma epsP_bound_large {x : ℝ} (hx : 1 ≤ x) : |epsP x| ≤ 27 + Real.log x := by
  have hx0 : 0 < x := by linarith
  have hπ := pi_sq_div_six_le
  have hπ0 : 0 ≤ π ^ 2 / 6 := by positivity
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = Real.exp (-x) := ⟨_, rfl⟩
  have hr0 : 0 < r := hr ▸ Real.exp_pos _
  have hr1 : r ≤ 1 / (1 + x) := by
    rw [hr, Real.exp_neg, one_div]
    exact inv_anti₀ (by linarith) (by linarith [Real.add_one_le_exp x])
  have hr2 : r ≤ 1 / 2 := hr1.trans (by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith)
  have hrx : x ^ 2 * r ≤ 2 := by
    have h1 := Real.quadratic_le_exp_of_nonneg hx0.le
    have h2 : r * Real.exp x = 1 := by rw [hr, ← Real.exp_add]; simp
    nlinarith [mul_nonneg hr0.le (sq_nonneg x)]
  obtain ⟨hL0, hL1⟩ := Li2r_bounds hr0.le (by linarith : r ≤ 1)
  have hD : 1 / 2 ≤ 1 - r := by linarith
  have hD0 : 0 < 1 - r := by linarith
  have hl0 : Real.log (1 - r) ≤ 0 := Real.log_nonpos hD0.le (by linarith)
  have hl1 : -1 ≤ Real.log (1 - r) := by
    have h1 := Real.one_sub_inv_le_log_of_pos hD0
    have h2 : (1 - r)⁻¹ ≤ 2 := by
      rw [inv_le_comm₀ hD0 (by norm_num)]
      linarith
    linarith
  have hlogx : 0 ≤ Real.log x := Real.log_nonneg hx
  obtain ⟨N, hN⟩ : ∃ N : ℝ, N = r ^ 2 + r ^ 2 * (-Real.log (1 - r)) - r * Li2r r := ⟨_, rfl⟩
  have hNb : |N| ≤ 2 * r := by
    have h1 : 0 ≤ r ^ 2 * (-Real.log (1 - r)) := mul_nonneg (sq_nonneg r) (by linarith)
    have h2 : r ^ 2 * (-Real.log (1 - r)) ≤ r ^ 2 := by nlinarith [sq_nonneg r]
    have h3 : 0 ≤ r * Li2r r := mul_nonneg hr0.le hL0
    have h4 : r * Li2r r ≤ r * 2 := mul_le_mul_of_nonneg_left (hL1.trans hπ) hr0.le
    have h5 : r ^ 2 ≤ r / 2 := by nlinarith
    rw [hN, abs_le]
    constructor <;> nlinarith
  have hpsi : |x ^ 2 * psiPr x| ≤ 16 := by
    unfold psiPr
    rw [← hr, ← hN, abs_mul, abs_div, abs_of_nonneg (sq_nonneg x),
      abs_of_pos (pow_pos hD0 2)]
    have hD2 : 1 / 4 ≤ (1 - r) ^ 2 := by nlinarith
    calc x ^ 2 * (|N| / (1 - r) ^ 2) ≤ x ^ 2 * (2 * r / (1 / 4)) := by
          refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg x)
          exact div_le_div₀ (by positivity) hNb (by norm_num) hD2
      _ = 8 * (x ^ 2 * r) := by ring
      _ ≤ 16 := by linarith
  have h := abs_le.1 hpsi
  unfold epsP
  rw [abs_le]
  constructor <;> linarith [h.1, h.2]

/-! ### The real Lambert series of `P_n` -/

lemma lam_Pn_eq {τ : ℝ} (hτ : 0 < τ) : lam Pn τ = ∑' j : ℕ, psiPr (((j : ℝ) + 1) * τ) := by
  have h := tsum_last_class (c := cP) (K := 2) norm_cP_le conv_cP hτ
  have e : ∀ j : ℕ, psi cP (vv 1 (((j + 1 : ℕ) : ℝ) * τ)) =
      ((psiPr (((j : ℝ) + 1) * τ) : ℝ) : ℂ) := by
    intro j
    have hx : 0 < ((j + 1 : ℕ) : ℝ) * τ := by positivity
    rw [psi_cP_vv_one hx]
    push_cast
    rfl
  rw [tsum_congr e, ← Complex.ofReal_tsum] at h
  exact (Complex.ofReal_injective h).symm

lemma summable_bound_P :
    Summable fun j : ℕ => (27 + Real.log ((j : ℝ) + 1)) / ((j : ℝ) + 1) ^ 2 := by
  have h := (hasSum_zeta_two_succ.mul_left 27).summable.add hasSum_log_div_sq_succ.summable
  refine h.congr fun j => ?_
  ring

lemma epsP_bound_j {τ : ℝ} (hτ : 0 < τ) (hτ1 : τ ≤ 1) (j : ℕ) :
    |epsP (((j : ℝ) + 1) * τ)| ≤ 27 + Real.log ((j : ℝ) + 1) := by
  have hj : (1 : ℝ) ≤ (j : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) j]
  have hx : 0 < ((j : ℝ) + 1) * τ := by positivity
  have hlj : 0 ≤ Real.log ((j : ℝ) + 1) := Real.log_nonneg hj
  rcases le_total (((j : ℝ) + 1) * τ) 1 with h | h
  · exact (epsP_bound_small hx h).trans (by linarith)
  · refine (epsP_bound_large h).trans ?_
    have : Real.log (((j : ℝ) + 1) * τ) ≤ Real.log ((j : ℝ) + 1) :=
      Real.log_le_log hx (by nlinarith)
    linarith

/-- `τ² ∑ P_n e^{-nτ} + ζ(2) log τ → ζ(2)(1 - ζ(2)) + ζ'(2)` as `τ ↓ 0`. -/
theorem lam_Pn_asymp :
    Tendsto (fun τ : ℝ => τ ^ 2 * lam Pn τ + π ^ 2 / 6 * Real.log τ) (𝓝[>] 0)
      (𝓝 (π ^ 2 / 6 * (1 - π ^ 2 / 6) + zetaDeriv2)) := by
  have hj : ∀ j : ℕ, (0 : ℝ) < (j : ℝ) + 1 := fun j => by positivity
  -- the error sum tends to zero
  have hT : Tendsto (fun τ : ℝ => ∑' j : ℕ, epsP (((j : ℝ) + 1) * τ) / ((j : ℝ) + 1) ^ 2)
      (𝓝[>] 0) (𝓝 (∑' _j : ℕ, (0 : ℝ))) := by
    refine tendsto_tsum_of_dominated_convergence
      (bound := fun j : ℕ => (27 + Real.log ((j : ℝ) + 1)) / ((j : ℝ) + 1) ^ 2) summable_bound_P
      (fun j => ?_) ?_
    · have h1 : Tendsto (fun τ : ℝ => ((j : ℝ) + 1) * τ) (𝓝[>] 0) (𝓝[>] 0) := by
        refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
        · have := (tendsto_id_nhdsGT).const_mul ((j : ℝ) + 1)
          rwa [mul_zero] at this
        · filter_upwards [self_mem_nhdsWithin] with τ hτ
          exact mul_pos (hj j) hτ
      have h2 := (tendsto_epsP.comp h1).div_const (((j : ℝ) + 1) ^ 2)
      rwa [zero_div] at h2
    · filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with τ hτ j
      rw [Real.norm_eq_abs, abs_div, abs_of_pos (pow_pos (hj j) 2)]
      exact div_le_div_of_nonneg_right (epsP_bound_j hτ.1 hτ.2.le j) (by positivity)
  rw [tsum_zero] at hT
  have hT' := hT.const_add (π ^ 2 / 6 * (1 - π ^ 2 / 6) + zetaDeriv2)
  rw [add_zero] at hT'
  refine hT'.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with τ hτ
  have hτ0 : 0 < τ := hτ.1
  have hse : Summable fun j : ℕ => epsP (((j : ℝ) + 1) * τ) / ((j : ℝ) + 1) ^ 2 := by
    refine Summable.of_norm_bounded summable_bound_P fun j => ?_
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (pow_pos (hj j) 2)]
    exact div_le_div_of_nonneg_right (epsP_bound_j hτ0 hτ.2.le j) (by positivity)
  have Hz := hasSum_zeta_two_succ.mul_right (1 - π ^ 2 / 6 - Real.log τ)
  have H := (Hz.sub hasSum_log_div_sq_succ).add hse.hasSum
  have hterm : ∀ j : ℕ, τ ^ 2 * psiPr (((j : ℝ) + 1) * τ) =
      1 / ((j : ℝ) + 1) ^ 2 * (1 - π ^ 2 / 6 - Real.log τ) -
        Real.log ((j : ℝ) + 1) / ((j : ℝ) + 1) ^ 2 +
        epsP (((j : ℝ) + 1) * τ) / ((j : ℝ) + 1) ^ 2 := by
    intro j
    unfold epsP
    rw [Real.log_mul (hj j).ne' hτ0.ne']
    have := hj j
    field_simp
    ring
  rw [lam_Pn_eq hτ0, ← tsum_mul_left, tsum_congr hterm, H.tsum_eq]
  ring

end RationalBilliards.Lambert
