/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec15_LShape.LambertModular
import RationalBilliards.Sec15_LShape.RootIdentities

/-!
# Closed forms for the Lambert series of Section 15.2

* Closed forms of `Ψ_c(y) = ∑_{w ≥ 1} c(w) y^w` for `c(w) = w, 1/w, w², 1`.
* The divisor sums `σ_j` as Dirichlet convolutions.
* `tsum_classes`: for a `k`-th root of unity `ζ` and `z = ζ e^{-t}`, the Lambert series
  `∑_n (g ⋆ c)(n) zⁿ` splits into the residue classes of `d` modulo `k`; the class `d ≡ 0` is a
  real Lambert series in `e^{-kt}`.
* `tail_bound`: a geometric bound for the classes `d ≢ 0`.
-/

open Finset Real Filter Topology

namespace RationalBilliards.Lambert

open RationalBilliards.LShapeArith

variable {y : ℂ}

lemma one_sub_ne_zero (hy : ‖y‖ < 1) : (1 : ℂ) - y ≠ 0 := by
  intro h
  have : y = 1 := (sub_eq_zero.1 h).symm
  rw [this, norm_one] at hy
  exact lt_irrefl _ hy

/-! ### Closed forms -/

lemma psi_id (hy : ‖y‖ < 1) : psi (fun w => (w : ℂ)) y = y / (1 - y) ^ 2 := by
  have h0 := hasSum_coe_mul_geometric_of_norm_lt_one hy
  have h1 := h0.summable.tsum_eq_zero_add
  rw [h0.tsum_eq] at h1
  simp only [Nat.cast_zero, zero_mul, zero_add] at h1
  unfold psi
  exact h1.symm

lemma psi_inv (hy : ‖y‖ < 1) : psi (fun w => 1 / (w : ℂ)) y = -Complex.log (1 - y) := by
  have h := Complex.hasSum_taylorSeries_neg_log' hy
  unfold psi
  rw [← h.tsum_eq]
  refine tsum_congr fun w => ?_
  push_cast
  ring

lemma psi_sq (hy : ‖y‖ < 1) : psi (fun w => (w : ℂ) ^ 2) y = y * (1 + y) / (1 - y) ^ 3 := by
  have h2 := hasSum_choose_mul_geometric_of_norm_lt_one 2 hy
  have h1 := hasSum_choose_mul_geometric_of_norm_lt_one 1 hy
  have h := ((h2.mul_left 2).sub h1).mul_left y
  have hy1 := one_sub_ne_zero hy
  have hval : y * (2 * (1 / (1 - y) ^ (2 + 1)) - 1 / (1 - y) ^ (1 + 1)) =
      y * (1 + y) / (1 - y) ^ 3 := by
    field_simp
    ring
  rw [hval] at h
  unfold psi
  rw [← h.tsum_eq]
  refine tsum_congr fun w => ?_
  rw [Nat.cast_choose_two ℂ (w + 2), Nat.choose_one_right]
  push_cast
  ring

lemma psi_one (hy : ‖y‖ < 1) : psi (fun _ => (1 : ℂ)) y = y / (1 - y) := by
  have h := (hasSum_geometric_of_norm_lt_one hy).mul_left y
  unfold psi
  rw [div_eq_mul_inv, ← h.tsum_eq]
  refine tsum_congr fun w => ?_
  rw [one_mul, pow_succ']

/-! ### Divisor sums as convolutions -/

lemma conv_one (c : ℕ → ℂ) (n : ℕ) : conv (fun _ => 1) c n = ∑ i ∈ n.divisors, c i := by
  unfold conv
  rw [Nat.sum_divisorsAntidiagonal' (f := fun _ b => (1 : ℂ) * c b)]
  simp only [one_mul]

lemma conv_sig_one (n : ℕ) : conv (fun _ => 1) (fun w => (w : ℂ)) n = (sig 1 n : ℝ) := by
  rw [conv_one]
  unfold sig
  push_cast
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [zpow_one]

lemma conv_sig_neg_one (n : ℕ) :
    conv (fun _ => 1) (fun w => 1 / (w : ℂ)) n = (sig (-1) n : ℝ) := by
  rw [conv_one]
  unfold sig
  push_cast
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [zpow_neg_one, one_div]

lemma conv_sig_zero (n : ℕ) : conv (fun _ => 1) (fun _ => (1 : ℂ)) n = (sig 0 n : ℝ) := by
  rw [conv_one]
  unfold sig
  push_cast
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [zpow_zero]

lemma conv_sig_three (n : ℕ) :
    conv (fun d => 1 / (d : ℂ)) (fun w => (w : ℂ) ^ 2) n = ((sig 3 n / n : ℝ) : ℂ) := by
  unfold conv
  rw [Nat.sum_divisorsAntidiagonal' (f := fun a b => 1 / (a : ℂ) * (b : ℂ) ^ 2)]
  unfold sig
  rw [Finset.sum_div]
  push_cast
  refine Finset.sum_congr rfl fun d hd => ?_
  have hdn : d ∣ n := Nat.dvd_of_mem_divisors hd
  have hd0 : (d : ℂ) ≠ 0 := by
    have := Nat.pos_of_mem_divisors hd
    exact_mod_cast this.ne'
  have hn0 : (n : ℂ) ≠ 0 := by
    have := (Nat.mem_divisors.1 hd).2
    exact_mod_cast this
  rw [Nat.cast_div hdn hd0]
  have e : ((d : ℂ)) ^ (3 : ℤ) = (d : ℂ) ^ 3 := by norm_cast
  rw [e]
  field_simp

/-! ### Splitting into residue classes -/

lemma vv_one (x : ℝ) : vv 1 x = ((Real.exp (-x) : ℝ) : ℂ) := by
  unfold vv
  rw [one_mul]
  push_cast
  rfl

lemma norm_vv_lt_one {ζ : ℂ} (hζ : ‖ζ‖ = 1) {t : ℝ} (ht : 0 < t) : ‖vv ζ t‖ < 1 := by
  rw [norm_vv hζ]
  exact exp_neg_lt_one ht

/-- For a `k`-th root of unity `ζ` and `z = ζ e^{-t}`, the Lambert series `∑ (g ⋆ c)(n) zⁿ`
splits into the residue classes of `d` modulo `k`. -/
theorem tsum_classes {g c : ℕ → ℂ} {K : ℕ} (hg : ∀ d, ‖g d‖ ≤ 1)
    (hc : ∀ w, ‖c w‖ ≤ (w : ℝ) ^ K) {ζ : ℂ} {k : ℕ} (hk : 0 < k) (hζk : ζ ^ k = 1)
    (hζ : ‖ζ‖ = 1) {t : ℝ} (ht : 0 < t) :
    Summable (fun n : ℕ => conv g c n * vv ζ t ^ n) ∧
      (∀ r, Summable fun j : ℕ =>
        g (j * k + r + 1) * psi c (vv (ζ ^ (r + 1)) (((j * k + r + 1 : ℕ) : ℝ) * t))) ∧
      Summable (fun j : ℕ => g ((j + 1) * k) * psi c (vv 1 (((j + 1 : ℕ) : ℝ) * (k * t)))) ∧
      ∑' n : ℕ, conv g c n * vv ζ t ^ n =
        ∑ r ∈ range (k - 1), ∑' j : ℕ,
            g (j * k + r + 1) * psi c (vv (ζ ^ (r + 1)) (((j * k + r + 1 : ℕ) : ℝ) * t)) +
          ∑' j : ℕ, g ((j + 1) * k) * psi c (vv 1 (((j + 1 : ℕ) : ℝ) * (k * t))) := by
  have hz := norm_vv_lt_one hζ ht
  obtain ⟨h1, h2, h3⟩ := tsum_conv hg hc hz
  obtain ⟨h4, h5⟩ := tsum_residues (H := fun d => g d * psi c (vv ζ t ^ d)) hk h2
  have hpow : ∀ j r : ℕ, vv ζ t ^ (j * k + r + 1) =
      vv (ζ ^ (r + 1)) (((j * k + r + 1 : ℕ) : ℝ) * t) := by
    intro j r
    rw [vv_pow]
    unfold vv
    have e : ζ ^ (j * k + r + 1) = ζ ^ (r + 1) := by
      rw [add_assoc, pow_add, mul_comm j k, pow_mul, hζk, one_pow, one_mul]
    rw [e]
    congr 2
    push_cast
    ring
  have hlast : ∀ j : ℕ, g (j * k + (k - 1) + 1) *
        psi c (vv (ζ ^ (k - 1 + 1)) (((j * k + (k - 1) + 1 : ℕ) : ℝ) * t)) =
      g ((j + 1) * k) * psi c (vv 1 (((j + 1 : ℕ) : ℝ) * (k * t))) := by
    intro j
    have e1 : k - 1 + 1 = k := by omega
    have e2 : j * k + (k - 1) + 1 = (j + 1) * k := by
      rw [add_assoc, e1]; ring
    rw [e2, e1, hζk]
    congr 3
    push_cast
    ring
  have h4' : ∀ r, Summable fun j : ℕ =>
      g (j * k + r + 1) * psi c (vv (ζ ^ (r + 1)) (((j * k + r + 1 : ℕ) : ℝ) * t)) := by
    intro r
    have := h4 r
    simp only [hpow] at this
    exact this
  have h6 : Summable (fun j : ℕ => g ((j + 1) * k) * psi c (vv 1 (((j + 1 : ℕ) : ℝ) * (k * t)))) := by
    have := h4' (k - 1)
    simp only [hlast] at this
    exact this
  refine ⟨h1, h4', h6, ?_⟩
  rw [h3, h5]
  have hk1 : k = (k - 1) + 1 := by omega
  rw [hk1, Finset.sum_range_succ, ← hk1]
  simp only [hpow]
  rw [tsum_congr hlast]

/-- The class `d ≡ 0 (mod k)` for `g = 1` is a real Lambert series. -/
lemma tsum_last_class {c : ℕ → ℂ} {K : ℕ} (hc : ∀ w, ‖c w‖ ≤ (w : ℝ) ^ K) {a : ℕ → ℝ}
    (hconv : ∀ n, conv (fun _ => 1) c n = (a n : ℝ)) {u : ℝ} (hu : 0 < u) :
    ∑' j : ℕ, psi c (vv 1 (((j + 1 : ℕ) : ℝ) * u)) = (lam a u : ℝ) := by
  have hz : ‖((Real.exp (-u) : ℝ) : ℂ)‖ < 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact exp_neg_lt_one hu
  obtain ⟨-, -, h3⟩ := tsum_conv (g := fun _ => 1) (c := c) (fun _ => by simp) hc hz
  have e1 : ∀ j : ℕ, psi c (vv 1 (((j + 1 : ℕ) : ℝ) * u)) =
      (1 : ℂ) * psi c (((Real.exp (-u) : ℝ) : ℂ) ^ (j + 1)) := by
    intro j
    rw [vv_one, one_mul, ← Complex.ofReal_pow, ← exp_neg_nat_mul]
  rw [tsum_congr e1, ← h3]
  unfold lam
  rw [Complex.ofReal_tsum]
  refine tsum_congr fun n => ?_
  rw [hconv, exp_neg_nat_mul]
  push_cast
  rfl

/-- A geometric bound: if `‖u j‖ ≤ C e^{-(a + j h)}` then `‖∑ u j‖ ≤ C (1 + 1/h)`. -/
lemma tail_bound {u : ℕ → ℂ} {C a h : ℝ} (hC : 0 ≤ C) (ha : 0 ≤ a) (hh : 0 < h)
    (hu : ∀ j : ℕ, ‖u j‖ ≤ C * Real.exp (-(a + j * h))) :
    Summable u ∧ ‖∑' j : ℕ, u j‖ ≤ C * (1 + 1 / h) := by
  have hr0 : 0 < Real.exp (-h) := Real.exp_pos _
  have hr1 := exp_neg_lt_one hh
  have hgeo := hasSum_geometric_of_lt_one hr0.le hr1
  have hb : ∀ j : ℕ, ‖u j‖ ≤ C * Real.exp (-h) ^ j := by
    intro j
    refine (hu j).trans (mul_le_mul_of_nonneg_left ?_ hC)
    rw [← exp_neg_nat_mul]
    exact Real.exp_le_exp.2 (by linarith)
  have hsum : Summable fun j : ℕ => C * Real.exp (-h) ^ j := hgeo.summable.mul_left C
  have hs : Summable u := Summable.of_norm_bounded hsum hb
  refine ⟨hs, ?_⟩
  have h1 : ‖∑' j : ℕ, u j‖ ≤ ∑' j : ℕ, C * Real.exp (-h) ^ j :=
    (norm_tsum_le_tsum_norm hs.norm).trans (hs.norm.tsum_le_tsum hb hsum)
  rw [tsum_mul_left, hgeo.tsum_eq] at h1
  refine h1.trans (mul_le_mul_of_nonneg_left ?_ hC)
  have h2 : Real.exp (-h) ≤ 1 / (1 + h) := by
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ (by linarith) (by linarith [Real.add_one_le_exp h])
  have h3 : h / (1 + h) ≤ 1 - Real.exp (-h) := by
    have : 1 - 1 / (1 + h) = h / (1 + h) := by field_simp; ring
    linarith
  have h4 : (0 : ℝ) < h / (1 + h) := by positivity
  calc (1 - Real.exp (-h))⁻¹ ≤ (h / (1 + h))⁻¹ := inv_anti₀ h4 h3
    _ = 1 + 1 / h := by field_simp; ring

end RationalBilliards.Lambert
