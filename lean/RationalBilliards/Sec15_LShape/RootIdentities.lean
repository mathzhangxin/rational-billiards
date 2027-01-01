/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec15_LShape.LambertRoots
import RationalBilliards.Sec15_LShape.LambertSeries
import Mathlib.NumberTheory.ZetaValues
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Identities over the `k`-th roots of unity

For a primitive `k`-th root of unity `ω`:

* `hasSum_li2`: `Li₂(ζ) = ∑_{m ≥ 1} ζ^m/m²` (termwise integration);
* `sum_li2`: `∑_{ρ=1}^{k-1} Li₂(ω^ρ) = ζ(2) (1/k - 1)`;
* `sum_root_div`: `∑_{ρ=1}^{k-1} ω^ρ/(1 - ω^ρ) = -(k - 1)/2`.

These give the leading terms in Lemma 15.7 of the paper.
-/

open Set Filter Topology MeasureTheory Finset Real

namespace RationalBilliards

namespace Lambert

variable {ζ : ℂ}

lemma vv_pow (ζ : ℂ) (x : ℝ) (m : ℕ) :
    vv ζ x ^ m = ζ ^ m * Complex.exp (-(m : ℂ) * x) := by
  unfold vv
  rw [mul_pow, ← Complex.exp_natCast_mul]
  congr 2
  ring

/-- `Li₂(ζ) = ∑_{m ≥ 1} ζ^m/m²`, by termwise integration. -/
theorem hasSum_li2 (hζ : ‖ζ‖ = 1) :
    HasSum (fun m : ℕ => ζ ^ (m + 1) / ((m : ℂ) + 1) ^ 2) (li2 ζ) := by
  let F : ℕ → ℝ → ℂ := fun m x => vv ζ x ^ (m + 1) / ((m : ℂ) + 1)
  have hre : ∀ m : ℕ, (-((m + 1 : ℕ) : ℂ)).re < 0 := fun m => by
    rw [Complex.neg_re, Complex.natCast_re]
    have : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
    linarith
  have hm1 : ∀ m : ℕ, ((m : ℂ) + 1) ≠ 0 := fun m => by exact_mod_cast Nat.succ_ne_zero m
  have hFeq : ∀ m : ℕ, F m = fun x : ℝ =>
      (ζ ^ (m + 1) / ((m : ℂ) + 1)) * Complex.exp (-((m + 1 : ℕ) : ℂ) * x) := by
    intro m
    funext x
    show vv ζ x ^ (m + 1) / ((m : ℂ) + 1) = _
    rw [vv_pow]
    ring
  have hint : ∀ m, Integrable (F m) (volume.restrict (Ioi 0)) := by
    intro m
    rw [hFeq]
    exact (integrableOn_exp_mul_complex_Ioi (hre m) 0).const_mul _
  have hval : ∀ m, ∫ x in Ioi (0 : ℝ), F m x = ζ ^ (m + 1) / ((m : ℂ) + 1) ^ 2 := by
    intro m
    rw [hFeq]
    simp only
    rw [integral_const_mul, integral_exp_mul_complex_Ioi (hre m) 0]
    have := hm1 m
    push_cast
    simp only [mul_zero, Complex.exp_zero]
    field_simp
  have hnorm : ∀ m, ∫ x in Ioi (0 : ℝ), ‖F m x‖ = 1 / ((m : ℝ) + 1) ^ 2 := by
    intro m
    have h1 : ∀ x : ℝ, ‖F m x‖ = (1 / ((m : ℝ) + 1)) * Real.exp (-((m : ℝ) + 1) * x) := by
      intro x
      show ‖vv ζ x ^ (m + 1) / ((m : ℂ) + 1)‖ = _
      rw [norm_div, norm_pow, norm_vv hζ, ← Real.exp_natCast_mul]
      have : ‖((m : ℂ) + 1)‖ = (m : ℝ) + 1 := by
        rw [show ((m : ℂ) + 1) = (((m : ℝ) + 1 : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real,
          Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      rw [this]
      push_cast
      rw [div_eq_inv_mul, one_div]
      congr 2
      ring
    simp only [h1]
    rw [integral_const_mul, integral_exp_mul_Ioi (by
      have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      linarith) 0]
    have hm : ((m : ℝ) + 1) ≠ 0 := by positivity
    simp only [mul_zero, Real.exp_zero]
    field_simp
  have hsum : Summable fun m : ℕ => ∫ x in Ioi (0 : ℝ), ‖F m x‖ := by
    simp only [hnorm]
    have := (summable_nat_add_iff 1).2 hasSum_zeta_two.summable
    refine this.congr fun m => ?_
    push_cast
    rfl
  have h := hasSum_integral_of_summable_integral_norm hint hsum
  have hlim : ∫ x in Ioi (0 : ℝ), ∑' m : ℕ, F m x = li2 ζ := by
    unfold li2
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
    have hv : ‖vv ζ x‖ < 1 := by
      rw [norm_vv hζ]
      calc Real.exp (-x) < Real.exp 0 := Real.exp_lt_exp.2 (by linarith [mem_Ioi.1 hx])
        _ = 1 := Real.exp_zero
    exact (Complex.hasSum_taylorSeries_neg_log' hv).tsum_eq
  rw [hlim] at h
  convert h using 1
  funext m
  exact (hval m).symm

/-! ### Sums over the nontrivial `k`-th roots of unity -/

variable {ω : ℂ} {k : ℕ}

/-- `∑_{i < k} u^i` for a `k`-th root of unity `u = ω^l`. -/
lemma geom_sum_root (hω : IsPrimitiveRoot ω k) (l : ℕ) :
    ∑ i ∈ range k, (ω ^ l) ^ i = if k ∣ l then (k : ℂ) else 0 := by
  split_ifs with h
  · have : ω ^ l = 1 := (hω.pow_eq_one_iff_dvd l).2 h
    simp [this]
  · have hne : ω ^ l - 1 ≠ 0 := sub_ne_zero.2 fun h1 => h ((hω.pow_eq_one_iff_dvd l).1 h1)
    have h1 := geom_sum_mul (ω ^ l) k
    have h2 : (ω ^ l) ^ k = 1 := by
      rw [← pow_mul, mul_comm, pow_mul, hω.pow_eq_one, one_pow]
    rw [h2, sub_self] at h1
    exact (mul_eq_zero.1 h1).resolve_right hne

lemma norm_root_pow (hω : IsPrimitiveRoot ω k) (hk : 0 < k) (l : ℕ) : ‖ω ^ l‖ = 1 := by
  have h1 : ‖ω‖ ^ k = 1 := by rw [← norm_pow, hω.pow_eq_one, norm_one]
  have h2 : ‖ω‖ = 1 := (pow_eq_one_iff_of_nonneg (norm_nonneg _) hk.ne').1 h1
  rw [norm_pow, h2, one_pow]

lemma hasSum_zeta_two_complex :
    HasSum (fun m : ℕ => 1 / ((m : ℂ) + 1) ^ 2) ((π : ℂ) ^ 2 / 6) := by
  have h := (hasSum_nat_add_iff' 1).2 hasSum_zeta_two
  have h0 : ∑ i ∈ range 1, (1 : ℝ) / (i : ℝ) ^ 2 = 0 := by simp
  rw [h0, sub_zero] at h
  have h' := Complex.hasSum_ofReal.2 h
  have e1 : (fun m : ℕ => (((1 : ℝ) / ((m + 1 : ℕ) : ℝ) ^ 2 : ℝ) : ℂ)) =
      fun m : ℕ => 1 / ((m : ℂ) + 1) ^ 2 := by
    funext m
    push_cast
    rfl
  have e2 : ((π ^ 2 / 6 : ℝ) : ℂ) = (π : ℂ) ^ 2 / 6 := by push_cast; rfl
  rw [e1, e2] at h'
  exact h'

/-- The indicator of the multiples of `k`, weighted by `k/d²`. -/
noncomputable def mulTerm (k d : ℕ) : ℂ := (if k ∣ d then (k : ℂ) else 0) / (d : ℂ) ^ 2

lemma norm_mulTerm_le (k d : ℕ) : ‖mulTerm k (d + 1)‖ ≤ (k : ℝ) * ‖(1 : ℂ) / ((d : ℂ) + 1) ^ 2‖ := by
  unfold mulTerm
  rw [norm_div, norm_div, norm_one]
  have e : ‖((d + 1 : ℕ) : ℂ) ^ 2‖ = ‖((d : ℂ) + 1) ^ 2‖ := by push_cast; rfl
  rw [e, mul_one_div]
  refine div_le_div_of_nonneg_right ?_ (norm_nonneg _)
  split_ifs
  · rw [Complex.norm_natCast]
  · rw [norm_zero]; exact Nat.cast_nonneg k

lemma hasSum_mulTerm (hk : 0 < k) :
    HasSum (fun m : ℕ => mulTerm k (m + 1)) ((1 / (k : ℂ)) * ((π : ℂ) ^ 2 / 6)) := by
  have hkc : (k : ℂ) ≠ 0 := by exact_mod_cast hk.ne'
  have hH : Summable fun d : ℕ => mulTerm k (d + 1) :=
    Summable.of_norm_bounded (hasSum_zeta_two_complex.summable.norm.mul_left (k : ℝ))
      fun d => norm_mulTerm_le k d
  obtain ⟨-, hsplit⟩ := tsum_residues hk hH
  have hlast : ∀ j : ℕ, mulTerm k (j * k + (k - 1) + 1) =
      (1 / (k : ℂ)) * (1 / ((j : ℂ) + 1) ^ 2) := by
    intro j
    have e : j * k + (k - 1) + 1 = (j + 1) * k := by
      have : k - 1 + 1 = k := by omega
      rw [add_assoc, this]; ring
    rw [e]
    unfold mulTerm
    rw [if_pos (Dvd.intro_left _ rfl)]
    push_cast
    field_simp
  have hother : ∀ r ∈ range (k - 1), ∀ j : ℕ, mulTerm k (j * k + r + 1) = 0 := by
    intro r hr j
    have hr' : r + 1 < k := by have := Finset.mem_range.1 hr; omega
    have hnd : ¬ k ∣ j * k + r + 1 := by
      intro hd
      have h2 : k ∣ r + 1 := by
        have h3 : k ∣ j * k := Dvd.intro_left _ rfl
        have h4 : j * k + r + 1 = j * k + (r + 1) := by ring
        rw [h4] at hd
        exact (Nat.dvd_add_right h3).1 hd
      exact absurd (Nat.le_of_dvd (Nat.succ_pos r) h2) (by omega)
    unfold mulTerm
    rw [if_neg hnd, zero_div]
  have hval : ∑' d : ℕ, mulTerm k (d + 1) = (1 / (k : ℂ)) * ((π : ℂ) ^ 2 / 6) := by
    rw [hsplit]
    have hk1 : k = (k - 1) + 1 := by omega
    rw [hk1, Finset.sum_range_succ, ← hk1]
    rw [Finset.sum_eq_zero fun r hr => by rw [tsum_congr (hother r hr), tsum_zero], zero_add,
      tsum_congr hlast, tsum_mul_left, hasSum_zeta_two_complex.tsum_eq]
  rw [← hval]
  exact hH.hasSum

/-- `∑_{ρ=1}^{k-1} Li₂(ω^ρ) = ζ(2) (1/k - 1)`. -/
theorem sum_li2 (hω : IsPrimitiveRoot ω k) (hk : 0 < k) :
    ∑ r ∈ range (k - 1), li2 (ω ^ (r + 1)) = (π : ℂ) ^ 2 / 6 * (1 / k - 1) := by
  have h1 : HasSum (fun m : ℕ => ∑ r ∈ range (k - 1),
      (ω ^ (r + 1)) ^ (m + 1) / ((m : ℂ) + 1) ^ 2) (∑ r ∈ range (k - 1), li2 (ω ^ (r + 1))) :=
    hasSum_sum fun r _ => hasSum_li2 (norm_root_pow hω hk (r + 1))
  have hcoef : ∀ m : ℕ, ∑ r ∈ range (k - 1), (ω ^ (r + 1)) ^ (m + 1) / ((m : ℂ) + 1) ^ 2 =
      mulTerm k (m + 1) - 1 / ((m : ℂ) + 1) ^ 2 := by
    intro m
    unfold mulTerm
    have e : ((m + 1 : ℕ) : ℂ) ^ 2 = ((m : ℂ) + 1) ^ 2 := by push_cast; rfl
    rw [e, ← Finset.sum_div, ← sub_div]
    congr 1
    have h2 := geom_sum_root hω (m + 1)
    have hk1 : k = (k - 1) + 1 := by omega
    rw [hk1, Finset.sum_range_succ', ← hk1, pow_zero] at h2
    rw [← h2]
    have h3 : ∀ r : ℕ, (ω ^ (r + 1)) ^ (m + 1) = (ω ^ (m + 1)) ^ (r + 1) := fun r => by
      rw [← pow_mul, ← pow_mul, mul_comm]
    simp only [h3]
    ring
  have h2 : HasSum (fun m : ℕ => mulTerm k (m + 1) - 1 / ((m : ℂ) + 1) ^ 2)
      ((1 / (k : ℂ)) * ((π : ℂ) ^ 2 / 6) - (π : ℂ) ^ 2 / 6) :=
    (hasSum_mulTerm hk).sub hasSum_zeta_two_complex
  have h3 : HasSum (fun m : ℕ => mulTerm k (m + 1) - 1 / ((m : ℂ) + 1) ^ 2)
      (∑ r ∈ range (k - 1), li2 (ω ^ (r + 1))) := by
    have e : (fun m : ℕ => mulTerm k (m + 1) - 1 / ((m : ℂ) + 1) ^ 2) = fun m : ℕ =>
        ∑ r ∈ range (k - 1), (ω ^ (r + 1)) ^ (m + 1) / ((m : ℂ) + 1) ^ 2 := by
      funext m
      exact (hcoef m).symm
    rw [e]
    exact h1
  rw [h3.unique h2]
  ring

/-- `∑_{ρ=1}^{k-1} ω^ρ/(1 - ω^ρ) = -(k - 1)/2`. -/
theorem sum_root_div (hω : IsPrimitiveRoot ω k) (hk : 0 < k) :
    ∑ r ∈ range (k - 1), ω ^ (r + 1) / (1 - ω ^ (r + 1)) = -((k : ℂ) - 1) / 2 := by
  have hpair : ∀ r ∈ range (k - 1),
      ω ^ (r + 1) / (1 - ω ^ (r + 1)) + ω ^ (k - 1 - 1 - r + 1) / (1 - ω ^ (k - 1 - 1 - r + 1)) =
        -1 := by
    intro r hr
    have hr' : r + 1 < k := by have := Finset.mem_range.1 hr; omega
    have hne : ω ^ (r + 1) ≠ 1 := hω.pow_ne_one_of_pos_of_lt (Nat.succ_ne_zero r) hr'
    have hu0 : ω ^ (r + 1) ≠ 0 := by
      intro h0
      have : (ω ^ (r + 1)) ^ k = 1 := by rw [← pow_mul, mul_comm, pow_mul, hω.pow_eq_one, one_pow]
      rw [h0, zero_pow hk.ne'] at this
      exact zero_ne_one this
    have hinv : ω ^ (k - 1 - 1 - r + 1) = (ω ^ (r + 1))⁻¹ := by
      have e : k - 1 - 1 - r + 1 + (r + 1) = k := by omega
      have h1 : ω ^ (k - 1 - 1 - r + 1) * ω ^ (r + 1) = 1 := by
        rw [← pow_add, e, hω.pow_eq_one]
      exact eq_inv_of_mul_eq_one_left h1
    rw [hinv]
    have h1 : (1 - ω ^ (r + 1)) ≠ 0 := sub_ne_zero.2 (Ne.symm hne)
    have h2 : (1 - (ω ^ (r + 1))⁻¹) ≠ 0 := by
      intro h
      have : (ω ^ (r + 1))⁻¹ = 1 := (sub_eq_zero.1 h).symm
      exact hne (inv_eq_one.1 this)
    field_simp
    ring
  have hrefl := Finset.sum_range_reflect (fun r => ω ^ (r + 1) / (1 - ω ^ (r + 1))) (k - 1)
  have hsum : ∑ r ∈ range (k - 1), (ω ^ (r + 1) / (1 - ω ^ (r + 1)) +
      ω ^ (k - 1 - 1 - r + 1) / (1 - ω ^ (k - 1 - 1 - r + 1))) = ∑ _r ∈ range (k - 1), (-1 : ℂ) :=
    Finset.sum_congr rfl hpair
  rw [Finset.sum_add_distrib, hrefl, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
  have hk1 : ((k - 1 : ℕ) : ℂ) = (k : ℂ) - 1 := by
    rw [Nat.cast_sub hk]; simp
  rw [hk1] at hsum
  linear_combination hsum / 2

end Lambert

end RationalBilliards
