/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec15_LShape.DedekindIdentity
import RationalBilliards.Sec15_LShape.LambertAsymp
import RationalBilliards.Sec15_LShape.LambertPAsymp

/-!
# Lemma 15.7: the generating function of `F_n/n` near a root of unity

For `(h, k) = 1`, `ζ = e^{2πih/k}` and `z = ζ e^{-t}`,

`t² ∑_n (F_n/n) zⁿ → (ζ(2)/k²) (K + π i s(h, k))` as `t ↓ 0`

(`excess_root_limit`), where `K` is the constant of (15.8) and `s(h, k)` the Dedekind sum.
-/

open Finset Real Filter Topology

namespace RationalBilliards.Lambert

open RationalBilliards.LShapeArith

/-- The generating function `∑ a(n) zⁿ` at `z = ζ e^{-t}`. -/
noncomputable def gf (a : ℕ → ℝ) (ζ : ℂ) (t : ℝ) : ℂ := ∑' n : ℕ, ((a n : ℝ) : ℂ) * vv ζ t ^ n

/-! ### The series of `P_n` at a root of unity -/

lemma norm_psi_cP_le {ξ : ℂ} (hξ : ‖ξ‖ = 1) (hξ1 : ξ ≠ 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 0 < x → ‖psi cP (vv ξ x)‖ ≤ C * Real.exp (-x) := by
  obtain ⟨C0, hC0⟩ := exists_R0_bound hξ hξ1
  have hC00 : 0 ≤ C0 := by
    have := (norm_nonneg _).trans (hC0 0 le_rfl)
    simpa using this
  have hδ : 0 < ‖1 - ξ‖ / 2 := half_pos (norm_one_sub_pos hξ1)
  have hπ0 : 0 ≤ π ^ 2 / 6 := by positivity
  refine ⟨(1 + C0 + π ^ 2 / 6) / (‖1 - ξ‖ / 2) ^ 2, by positivity, fun x hx => ?_⟩
  have hy := norm_vv_lt_one hξ hx
  have h := psi_cP hy
  have h1 := one_sub_ne_zero hy
  have h2 : psi cP (vv ξ x) = (vv ξ x ^ 2 + vv ξ x ^ 2 * (-Complex.log (1 - vv ξ x)) -
      vv ξ x * Liser (vv ξ x)) / (1 - vv ξ x) ^ 2 := by
    rw [← h]
    field_simp
  have hv : ‖vv ξ x‖ = Real.exp (-x) := norm_vv hξ x
  have he0 := Real.exp_pos (-x)
  have he1 := exp_neg_le_one hx.le
  have hR : ‖-Complex.log (1 - vv ξ x)‖ ≤ C0 := by
    have h3 : ‖R0 ξ x‖ ≤ C0 * Real.exp (-x) := hC0 x hx.le
    have h4 : C0 * Real.exp (-x) ≤ C0 := by nlinarith
    exact h3.trans h4
  have hLi := (hasSum_Liser hy.le).2
  have he2 : Real.exp (-x) ^ 2 ≤ Real.exp (-x) := by nlinarith
  have hnum : ‖vv ξ x ^ 2 + vv ξ x ^ 2 * (-Complex.log (1 - vv ξ x)) - vv ξ x * Liser (vv ξ x)‖ ≤
      Real.exp (-x) * (1 + C0 + π ^ 2 / 6) := by
    have a1 : ‖vv ξ x ^ 2‖ ≤ Real.exp (-x) * 1 := by rw [norm_pow, hv]; linarith
    have a2 : ‖vv ξ x ^ 2 * (-Complex.log (1 - vv ξ x))‖ ≤ Real.exp (-x) * C0 := by
      rw [norm_mul, norm_pow, hv]
      exact mul_le_mul he2 hR (norm_nonneg _) he0.le
    have a3 : ‖vv ξ x * Liser (vv ξ x)‖ ≤ Real.exp (-x) * (π ^ 2 / 6) := by
      rw [norm_mul, hv]
      exact mul_le_mul_of_nonneg_left hLi he0.le
    calc _ ≤ ‖vv ξ x ^ 2 + vv ξ x ^ 2 * (-Complex.log (1 - vv ξ x))‖ +
          ‖vv ξ x * Liser (vv ξ x)‖ := norm_sub_le _ _
      _ ≤ (‖vv ξ x ^ 2‖ + ‖vv ξ x ^ 2 * (-Complex.log (1 - vv ξ x))‖) +
          ‖vv ξ x * Liser (vv ξ x)‖ := add_le_add (norm_add_le _ _) le_rfl
      _ ≤ Real.exp (-x) * (1 + C0 + π ^ 2 / 6) := by linarith
  have hden : (‖1 - ξ‖ / 2) ^ 2 ≤ ‖1 - vv ξ x‖ ^ 2 :=
    pow_le_pow_left₀ hδ.le (half_le_norm_one_sub hξ hx.le) 2
  rw [h2, norm_div, norm_pow]
  calc _ ≤ Real.exp (-x) * (1 + C0 + π ^ 2 / 6) / (‖1 - ξ‖ / 2) ^ 2 :=
        div_le_div₀ (by positivity) hnum (by positivity) hden
    _ = (1 + C0 + π ^ 2 / 6) / (‖1 - ξ‖ / 2) ^ 2 * Real.exp (-x) := by ring

variable {ζ : ℂ} {k : ℕ}

/-- `t² ∑ P_n zⁿ + (ζ(2)/k²) log t → (ζ(2)/k²)(1 - ζ(2) - log k) + ζ'(2)/k²` for
`z = ζ e^{-t}`. -/
theorem P_asymp (hω : IsPrimitiveRoot ζ k) (hk : 0 < k) :
    Tendsto (fun t : ℝ => (t : ℂ) ^ 2 * gf Pn ζ t +
        ((π ^ 2 / (6 * (k : ℝ) ^ 2) * Real.log t : ℝ) : ℂ)) (𝓝[>] 0)
      (𝓝 ((π ^ 2 / (6 * (k : ℝ) ^ 2) * (1 - π ^ 2 / 6 - Real.log k) +
        zetaDeriv2 / (k : ℝ) ^ 2 : ℝ) : ℂ)) := by
  have hζ : ‖ζ‖ = 1 := by simpa using norm_root_pow hω hk 1
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  -- the constants for the classes `d ≢ 0`
  have hex : ∀ r : ℕ, ∃ C : ℝ, 0 ≤ C ∧ (r ∈ range (k - 1) →
      ∀ x : ℝ, 0 < x → ‖psi cP (vv (ζ ^ (r + 1)) x)‖ ≤ C * Real.exp (-x)) := by
    intro r
    by_cases hr : r ∈ range (k - 1)
    · have hr' : r + 1 < k := by have := Finset.mem_range.1 hr; omega
      obtain ⟨C, hC0, hC⟩ := norm_psi_cP_le (norm_root_pow hω hk (r + 1))
        (hω.pow_ne_one_of_pos_of_lt (Nat.succ_ne_zero r) hr')
      exact ⟨C, hC0, fun _ => hC⟩
    · exact ⟨0, le_rfl, fun h => absurd h hr⟩
  choose Cr hCr0 hCr using hex
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = ∑ r ∈ range (k - 1), Cr r := ⟨_, rfl⟩
  have hD0 : 0 ≤ D := hD ▸ Finset.sum_nonneg fun r _ => hCr0 r
  -- the splitting
  obtain ⟨T, hT⟩ : ∃ T : ℝ → ℂ, T = fun t : ℝ => ∑ r ∈ range (k - 1), ∑' j : ℕ,
      psi cP (vv (ζ ^ (r + 1)) (((j * k + r + 1 : ℕ) : ℝ) * t)) := ⟨_, rfl⟩
  have hsplit : ∀ t : ℝ, 0 < t → gf Pn ζ t = T t + ((lam Pn (k * t) : ℝ) : ℂ) := by
    intro t ht
    have hu : 0 < (k : ℝ) * t := by positivity
    obtain ⟨-, -, -, hs⟩ := tsum_classes (g := fun _ => 1) (c := cP) (K := 2)
      (fun _ => by simp) norm_cP_le hk hω.pow_eq_one hζ ht
    have hconv : ∀ n : ℕ, ((Pn n : ℝ) : ℂ) * vv ζ t ^ n =
        conv (fun _ => 1) cP n * vv ζ t ^ n := fun n => by rw [conv_cP]
    unfold gf
    rw [tsum_congr hconv, hs]
    simp only [one_mul]
    rw [tsum_last_class (K := 2) norm_cP_le conv_cP hu, hT]
  have hTb : ∀ t : ℝ, 0 < t → ‖T t‖ ≤ D * (1 + 1 / (k * t)) := by
    intro t ht
    have hu : 0 < (k : ℝ) * t := by positivity
    rw [hT, hD, Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun r hr => ?_)
    refine (tail_bound (a := ((r : ℝ) + 1) * t) (h := k * t) (hCr0 r) (by positivity) hu
      fun j => ?_).2
    have hx : ((j * k + r + 1 : ℕ) : ℝ) * t = ((r : ℝ) + 1) * t + j * (k * t) := by
      push_cast; ring
    have hx0 : 0 < ((j * k + r + 1 : ℕ) : ℝ) * t := by positivity
    rw [← hx]
    exact hCr r hr _ hx0
  -- the classes `d ≢ 0` are negligible
  have h1 : Tendsto (fun t : ℝ => (t : ℂ) ^ 2 * T t) (𝓝[>] 0) (𝓝 0) := by
    have hB : Tendsto (fun t : ℝ => D * (t ^ 2 + t / k)) (𝓝[>] 0) (𝓝 0) := by
      have := ((tendsto_id_nhdsGT.pow 2).add (tendsto_id_nhdsGT.div_const (k : ℝ))).const_mul D
      simpa using this
    refine squeeze_zero_norm' ?_ hB
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht0 : (0 : ℝ) < t := ht
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht0]
    calc t ^ 2 * ‖T t‖ ≤ t ^ 2 * (D * (1 + 1 / (k * t))) :=
          mul_le_mul_of_nonneg_left (hTb t ht0) (sq_nonneg t)
      _ = D * (t ^ 2 + t / k) := by field_simp
  -- the class `d ≡ 0`
  have h2 : Tendsto (fun t : ℝ => (1 / (k : ℝ) ^ 2 * (((k : ℝ) * t) ^ 2 * lam Pn (k * t) +
        π ^ 2 / 6 * Real.log (k * t)) - π ^ 2 / (6 * (k : ℝ) ^ 2) * Real.log k)) (𝓝[>] 0)
      (𝓝 (1 / (k : ℝ) ^ 2 * (π ^ 2 / 6 * (1 - π ^ 2 / 6) + zetaDeriv2) -
        π ^ 2 / (6 * (k : ℝ) ^ 2) * Real.log k)) := by
    have hkt : Tendsto (fun t : ℝ => (k : ℝ) * t) (𝓝[>] 0) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have := (tendsto_id_nhdsGT).const_mul (k : ℝ)
        rwa [mul_zero] at this
      · filter_upwards [self_mem_nhdsWithin] with t ht
        exact mul_pos hkR ht
    exact ((lam_Pn_asymp.comp hkt).const_mul _).sub_const _
  have h3 := h1.add h2.ofReal
  have hval : (0 : ℂ) + ((1 / (k : ℝ) ^ 2 * (π ^ 2 / 6 * (1 - π ^ 2 / 6) + zetaDeriv2) -
        π ^ 2 / (6 * (k : ℝ) ^ 2) * Real.log k : ℝ) : ℂ) =
      ((π ^ 2 / (6 * (k : ℝ) ^ 2) * (1 - π ^ 2 / 6 - Real.log k) +
        zetaDeriv2 / (k : ℝ) ^ 2 : ℝ) : ℂ) := by
    rw [zero_add]
    congr 1
    field_simp
    ring
  rw [hval] at h3
  refine h3.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht0 : (0 : ℝ) < t := ht
  rw [hsplit t ht0, Real.log_mul hkR.ne' ht0.ne']
  push_cast
  field_simp
  ring

/-! ### The decomposition of `F_n/n` -/

lemma sig_one_eq (n : ℕ) : sig 1 n = n * sig (-1) n := by
  unfold sig
  rw [Finset.mul_sum, ← Nat.sum_div_divisors n fun d => ((d : ℝ)) ^ (1 : ℤ)]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hdn : d ∣ n := Nat.dvd_of_mem_divisors hd
  have hd0 : (d : ℝ) ≠ 0 := by
    have := Nat.pos_of_mem_divisors hd
    positivity
  rw [zpow_one, zpow_neg_one, Nat.cast_div hdn hd0, div_eq_mul_inv]

/-- The Cauchy product `∑_{l + r = n} σ₁(l) σ₋₁(r) = (n/2) T_n`. -/
noncomputable def cau (n : ℕ) : ℝ := ∑ p ∈ antidiagonal n, sig 1 p.1 * sig (-1) p.2

lemma mul_Tn (n : ℕ) : (n : ℝ) * Tn n = 2 * cau n := by
  unfold Tn cau
  rw [Finset.mul_sum]
  have h1 : ∀ p ∈ antidiagonal n, (n : ℝ) * (sig (-1) p.1 * sig (-1) p.2) =
      sig 1 p.1 * sig (-1) p.2 + sig (-1) p.1 * sig 1 p.2 := by
    intro p hp
    have := Finset.mem_antidiagonal.1 hp
    rw [sig_one_eq p.1, sig_one_eq p.2, ← this]
    push_cast
    ring
  have h2 : ∑ p ∈ antidiagonal n, sig (-1) p.1 * sig 1 p.2 =
      ∑ p ∈ antidiagonal n, sig 1 p.1 * sig (-1) p.2 := by
    rw [← Finset.Nat.sum_antidiagonal_swap (f := fun p : ℕ × ℕ => sig (-1) p.1 * sig 1 p.2)]
    refine Finset.sum_congr rfl fun p _ => ?_
    simp only [Prod.fst_swap, Prod.snd_swap]
    ring
  rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, h2]
  ring

/-- `F_n/n = (n/2) T_n - (5/4) σ₃(n)/n + (5/3) σ₁(n) + P_n/2 + τ(n)/2 - (11/12) σ₋₁(n)`. -/
lemma Fn_div (n : ℕ) :
    Fn n / n = cau n - 5 / 4 * (sig 3 n / n) + 5 / 3 * sig 1 n + 1 / 2 * Pn n +
      1 / 2 * sig 0 n - 11 / 12 * sig (-1) n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [Fn, Dn, Sn, Pn, cau, sig]
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have h1 := sig_one_eq n
  have h2 := mul_Tn n
  obtain ⟨s3, hs3⟩ : ∃ s3 : ℝ, s3 = sig 3 n / n := ⟨_, rfl⟩
  have hs3' : s3 * n = sig 3 n := by rw [hs3]; field_simp
  rw [← hs3, div_eq_iff hn0]
  unfold Fn Sn Dn
  linear_combination ((n : ℝ) / 2) * h2 - (5 / 4 : ℝ) * h1 + (5 / 4 : ℝ) * hs3'

/-! ### The generating function of `F_n/n` -/

lemma summable_gf_conv {g c : ℕ → ℂ} {K : ℕ} (hg : ∀ d, ‖g d‖ ≤ 1)
    (hc : ∀ w, ‖c w‖ ≤ (w : ℝ) ^ K) {a : ℕ → ℝ} (hconv : ∀ n, conv g c n = ((a n : ℝ) : ℂ))
    (hζ : ‖ζ‖ = 1) {t : ℝ} (ht : 0 < t) :
    Summable fun n : ℕ => ((a n : ℝ) : ℂ) * vv ζ t ^ n := by
  have h := (tsum_conv hg hc (norm_vv_lt_one hζ ht)).1
  simp only [hconv] at h
  exact h

lemma norm_one_div_natCast_le (d : ℕ) : ‖(1 : ℂ) / (d : ℂ)‖ ≤ 1 := by
  rw [norm_div, norm_one, Complex.norm_natCast]
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp
  · rw [div_le_one (by exact_mod_cast hd)]
    exact_mod_cast hd

/-- The generating function of `F_n/n` in terms of those of the divisor sums and of `P_n`. -/
theorem gf_Fn (hζ : ‖ζ‖ = 1) {t : ℝ} (ht : 0 < t) :
    HasSum (fun n : ℕ => ((Fn n / n : ℝ) : ℂ) * vv ζ t ^ n)
      (gf (sig 1) ζ t * gf (sig (-1)) ζ t - 5 / 4 * gf (fun n => sig 3 n / n) ζ t +
        5 / 3 * gf (sig 1) ζ t + 1 / 2 * gf Pn ζ t + 1 / 2 * gf (sig 0) ζ t -
        11 / 12 * gf (sig (-1)) ζ t) := by
  have s1 : Summable fun n : ℕ => ((sig 1 n : ℝ) : ℂ) * vv ζ t ^ n :=
    summable_gf_conv (g := fun _ => 1) (c := fun w => (w : ℂ)) (K := 1) (fun _ => by simp)
      (fun w => by simp) conv_sig_one hζ ht
  have sm : Summable fun n : ℕ => ((sig (-1) n : ℝ) : ℂ) * vv ζ t ^ n :=
    summable_gf_conv (g := fun _ => 1) (c := fun w => 1 / (w : ℂ)) (K := 0) (fun _ => by simp)
      (fun w => by rw [pow_zero]; exact norm_one_div_natCast_le w) conv_sig_neg_one hζ ht
  have s0 : Summable fun n : ℕ => ((sig 0 n : ℝ) : ℂ) * vv ζ t ^ n :=
    summable_gf_conv (g := fun _ => 1) (c := fun _ => (1 : ℂ)) (K := 0) (fun _ => by simp)
      (fun w => by simp) conv_sig_zero hζ ht
  have s3 : Summable fun n : ℕ => ((sig 3 n / n : ℝ) : ℂ) * vv ζ t ^ n :=
    summable_gf_conv (g := fun d => 1 / (d : ℂ)) (c := fun w => (w : ℂ) ^ 2) (K := 2)
      norm_one_div_natCast_le (fun w => by simp) conv_sig_three hζ ht
  have sP : Summable fun n : ℕ => ((Pn n : ℝ) : ℂ) * vv ζ t ^ n :=
    summable_gf_conv (g := fun _ => 1) (c := cP) (K := 2) (fun _ => by simp) norm_cP_le
      conv_cP hζ ht
  -- the Cauchy product
  have hprod := tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm
    (summable_norm_iff.2 s1) (summable_norm_iff.2 sm)
  have hps := summable_norm_sum_mul_antidiagonal_of_summable_norm
    (summable_norm_iff.2 s1) (summable_norm_iff.2 sm)
  have hterm : ∀ n : ℕ, ∑ kl ∈ antidiagonal n, ((sig 1 kl.1 : ℝ) : ℂ) * vv ζ t ^ kl.1 *
      (((sig (-1) kl.2 : ℝ) : ℂ) * vv ζ t ^ kl.2) = ((cau n : ℝ) : ℂ) * vv ζ t ^ n := by
    intro n
    unfold cau
    rw [Complex.ofReal_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun p hp => ?_
    have := Finset.mem_antidiagonal.1 hp
    rw [← this, pow_add]
    push_cast
    ring
  simp only [hterm] at hprod hps
  have sc : Summable fun n : ℕ => ((cau n : ℝ) : ℂ) * vv ζ t ^ n := summable_norm_iff.1 hps
  have hc : HasSum (fun n : ℕ => ((cau n : ℝ) : ℂ) * vv ζ t ^ n)
      (gf (sig 1) ζ t * gf (sig (-1)) ζ t) := by
    unfold gf
    rw [hprod]
    exact sc.hasSum
  have H := (((((hc.sub (s3.hasSum.mul_left (5 / 4))).add (s1.hasSum.mul_left (5 / 3))).add
    (sP.hasSum.mul_left (1 / 2))).add (s0.hasSum.mul_left (1 / 2))).sub
    (sm.hasSum.mul_left (11 / 12)))
  have e : (fun n : ℕ => ((Fn n / n : ℝ) : ℂ) * vv ζ t ^ n) = fun n : ℕ =>
      ((cau n : ℝ) : ℂ) * vv ζ t ^ n - 5 / 4 * (((sig 3 n / n : ℝ) : ℂ) * vv ζ t ^ n) +
        5 / 3 * (((sig 1 n : ℝ) : ℂ) * vv ζ t ^ n) + 1 / 2 * (((Pn n : ℝ) : ℂ) * vv ζ t ^ n) +
        1 / 2 * (((sig 0 n : ℝ) : ℂ) * vv ζ t ^ n) -
        11 / 12 * (((sig (-1) n : ℝ) : ℂ) * vv ζ t ^ n) := by
    funext n
    rw [Fn_div]
    push_cast
    ring
  rw [e]
  exact H

/-! ### The limit at a root of unity -/

/-- **Lemma 15.7** at a primitive `k`-th root of unity `ζ`, with the constant written as a sum of
logarithms: `t² ∑ (F_n/n) zⁿ → (ζ(2)/k²)(K + ∑_{ρ=1}^{k-1} (1/2 - ρ/k)(-log (1 - ζ^ρ)))`. -/
theorem excess_root_limit_aux (hω : IsPrimitiveRoot ζ k) (hk : 0 < k) :
    Tendsto (fun t : ℝ => (t : ℂ) ^ 2 * ∑' n : ℕ, ((Fn n / n : ℝ) : ℂ) * vv ζ t ^ n) (𝓝[>] 0)
      (𝓝 (((π ^ 2 / (6 * (k : ℝ) ^ 2) : ℝ) : ℂ) * (((Kconst : ℝ) : ℂ) +
        ∑ r ∈ range (k - 1), ((1 : ℂ) / 2 - ((r : ℂ) + 1) / k) * R0 (ζ ^ (r + 1)) 0))) := by
  have hζ : ‖ζ‖ = 1 := by simpa using norm_root_pow hω hk 1
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hπ : 0 < π := Real.pi_pos
  obtain ⟨c, hc⟩ : ∃ c : ℂ, c = ∑ r ∈ range (k - 1),
      ((1 : ℂ) / 2 - ((r : ℂ) + 1) / k) * R0 (ζ ^ (r + 1)) 0 := ⟨_, rfl⟩
  obtain ⟨lk, hlk⟩ : ∃ lk : ℝ, lk = Real.log (k / (2 * π)) := ⟨_, rfl⟩
  obtain ⟨C1, h1⟩ := sigma_one_asymp hω hk
  obtain ⟨C0, h0⟩ := sigma_neg_one_asymp hω hk
  obtain ⟨C3, h3⟩ := sigma_three_asymp hω hk
  rw [← hc] at h0 ⊢
  have hP := P_asymp hω hk
  have hτ : Tendsto (fun t : ℝ => (t : ℂ) ^ 2 * gf (sig 0) ζ t) (𝓝[>] 0) (𝓝 0) := tau_asymp hζ
  -- the error functions
  obtain ⟨E1, hE1⟩ : ∃ E1 : ℝ → ℂ, E1 = fun t : ℝ => gf (sig 1) ζ t -
      ((π ^ 2 / (6 * (k : ℝ) ^ 2 * t ^ 2) - 1 / (2 * t) : ℝ) : ℂ) := ⟨_, rfl⟩
  obtain ⟨E0, hE0⟩ : ∃ E0 : ℝ → ℂ, E0 = fun t : ℝ => gf (sig (-1)) ζ t -
      (((π ^ 2 / (6 * (k : ℝ) ^ 2 * t) + Real.log (k * t / (2 * π)) / 2 : ℝ) : ℂ) + c) :=
    ⟨_, rfl⟩
  obtain ⟨E3, hE3⟩ : ∃ E3 : ℝ → ℂ, E3 = fun t : ℝ => gf (fun n => sig 3 n / n) ζ t -
      ((π ^ 4 / (45 * (k : ℝ) ^ 4 * t ^ 3) : ℝ) : ℂ) := ⟨_, rfl⟩
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t ∧ (k : ℝ) * t ≤ 1 := by
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / k by positivity)] with t ht
    refine ⟨ht.1, ?_⟩
    have := ht.2.le
    rw [le_div_iff₀ hkR] at this
    linarith
  have tt : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := tendsto_id_nhdsGT
  have tE0 : Tendsto E0 (𝓝[>] 0) (𝓝 0) := by
    have hB : Tendsto (fun t : ℝ => C0 * t) (𝓝[>] 0) (𝓝 0) := by
      simpa using tt.const_mul C0
    refine squeeze_zero_norm' ?_ hB
    filter_upwards [hev] with t ht
    rw [hE0]
    exact h0 t ht.1 ht.2
  have bE1 : IsBoundedUnder (· ≤ ·) (𝓝[>] 0) (norm ∘ E1) :=
    ⟨C1, Filter.eventually_map.2 (hev.mono fun t ht => by
      rw [Function.comp_apply, hE1]
      exact h1 t ht.1 ht.2)⟩
  have tE3 : Tendsto (fun t : ℝ => (t : ℂ) ^ 2 * E3 t) (𝓝[>] 0) (𝓝 0) := by
    have hB : Tendsto (fun t : ℝ => C3 * t) (𝓝[>] 0) (𝓝 0) := by
      simpa using tt.const_mul C3
    refine squeeze_zero_norm' ?_ hB
    filter_upwards [hev] with t ht
    have ht0 := ht.1
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht0]
    have h4 : ‖E3 t‖ ≤ C3 / t := by
      rw [hE3]
      exact h3 t ht.1 ht.2
    calc t ^ 2 * ‖E3 t‖ ≤ t ^ 2 * (C3 / t) := mul_le_mul_of_nonneg_left h4 (sq_nonneg t)
      _ = C3 * t := by field_simp
  -- real functions of `(t, t log t)` tending to zero
  have hg : Tendsto (fun t : ℝ => t * Real.log t) (𝓝[>] 0) (𝓝 0) := by
    have h : Tendsto (fun x : ℝ => x * Real.log x) (𝓝 0) (𝓝 (0 * Real.log 0)) :=
      Real.continuous_mul_log.tendsto 0
    rw [zero_mul] at h
    exact tendsto_nhdsWithin_of_tendsto_nhds h
  have hpair : Tendsto (fun t : ℝ => (t, t * Real.log t)) (𝓝[>] 0) (𝓝 ((0 : ℝ), (0 : ℝ))) :=
    tt.prodMk_nhds hg
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = π ^ 2 / (6 * (k : ℝ) ^ 2) := ⟨_, rfl⟩
  have hρ : Tendsto (fun t : ℝ => -(t * Real.log t + t * lk) / 4 - 5 * t / 6 - 11 / 12 * A * t -
      11 / 24 * t * (t * Real.log t + t * lk)) (𝓝[>] 0) (𝓝 0) := by
    have hcont : Continuous fun p : ℝ × ℝ => -(p.2 + p.1 * lk) / 4 - 5 * p.1 / 6 -
        11 / 12 * A * p.1 - 11 / 24 * p.1 * (p.2 + p.1 * lk) := by fun_prop
    have h := (hcont.tendsto' ((0 : ℝ), (0 : ℝ)) 0 (by simp)).comp hpair
    simp only [Function.comp_def] at h
    exact h
  have hκ : Tendsto (fun t : ℝ => -t / 2 - 11 / 12 * t ^ 2) (𝓝[>] 0) (𝓝 0) := by
    have hcont : Continuous fun t : ℝ => -t / 2 - 11 / 12 * t ^ 2 := by fun_prop
    exact tendsto_nhdsWithin_of_tendsto_nhds (hcont.tendsto' 0 0 (by simp))
  have hm0 : Tendsto (fun t : ℝ => A * t + t * (t * Real.log t + t * lk) / 2) (𝓝[>] 0)
      (𝓝 0) := by
    have hcont : Continuous fun p : ℝ × ℝ => A * p.1 + p.1 * (p.2 + p.1 * lk) / 2 := by fun_prop
    have h := (hcont.tendsto' ((0 : ℝ), (0 : ℝ)) 0 (by simp)).comp hpair
    simp only [Function.comp_def] at h
    exact h
  have hAt : Tendsto (fun t : ℝ => A - t / 2) (𝓝[>] 0) (𝓝 A) := by
    have hcont : Continuous fun t : ℝ => A - t / 2 := by fun_prop
    exact tendsto_nhdsWithin_of_tendsto_nhds (hcont.tendsto' 0 A (by simp))
  have tt2 : Tendsto (fun t : ℝ => (t : ℂ) ^ 2) (𝓝[>] 0) (𝓝 0) := by
    have := (tt.ofReal).pow 2
    simpa using this
  have hin : Tendsto (fun t : ℝ => ((A * t + t * (t * Real.log t + t * lk) / 2 : ℝ) : ℂ) +
      (t : ℂ) ^ 2 * c + (t : ℂ) ^ 2 * E0 t + 5 / 3 * (t : ℂ) ^ 2) (𝓝[>] 0) (𝓝 0) := by
    have := ((hm0.ofReal.add (tt2.mul_const c)).add (tt2.mul tE0)).add (tt2.const_mul (5 / 3))
    simpa using this
  have hW := Filter.isBoundedUnder_le_mul_tendsto_zero bE1 hin
  rw [← hA] at hP
  -- assemble
  obtain ⟨Z0, hZ0⟩ : ∃ Z0 : ℂ, Z0 = ((A : ℝ) : ℂ) * c +
      ((A * lk / 2 - A / 2 + 5 * A / 3 : ℝ) : ℂ) := ⟨_, rfl⟩
  obtain ⟨P0, hP0⟩ : ∃ P0 : ℂ, P0 = ((A * (1 - π ^ 2 / 6 - Real.log k) +
      zetaDeriv2 / (k : ℝ) ^ 2 : ℝ) : ℂ) := ⟨_, rfl⟩
  rw [← hP0] at hP
  have a0 : Tendsto (fun _ : ℝ => Z0) (𝓝[>] 0) (𝓝 Z0) := tendsto_const_nhds
  have a1 := a0.add hρ.ofReal
  have a2 := a1.add (hκ.ofReal.mul_const c)
  have a3' : Tendsto (fun t : ℝ => ((A - t / 2 : ℝ) : ℂ) - 11 / 12 * (t : ℂ) ^ 2) (𝓝[>] 0)
      (𝓝 (((A : ℝ) : ℂ) - 11 / 12 * 0)) := (hAt.ofReal).sub (tt2.const_mul (11 / 12))
  have a3 := a2.add (a3'.mul tE0)
  have a4 := a3.add hW
  have a5 := a4.sub (tE3.const_mul (5 / 4))
  have a6 := a5.add (hP.const_mul (1 / 2))
  have hall := a6.add (hτ.const_mul (1 / 2))
  have hval : Z0 + ((0 : ℝ) : ℂ) + ((0 : ℝ) : ℂ) * c + (((A : ℝ) : ℂ) - 11 / 12 * 0) * 0 + 0 -
      5 / 4 * 0 + 1 / 2 * P0 + 1 / 2 * 0 =
      ((π ^ 2 / (6 * (k : ℝ) ^ 2) : ℝ) : ℂ) * (((Kconst : ℝ) : ℂ) + c) := by
    have hlk' : lk = Real.log k - Real.log (2 * π) := by
      rw [hlk, Real.log_div hkR.ne' (by positivity)]
    have hreal : (A * lk / 2 - A / 2 + 5 * A / 3) +
        1 / 2 * (A * (1 - π ^ 2 / 6 - Real.log k) + zetaDeriv2 / (k : ℝ) ^ 2) = A * Kconst := by
      unfold Kconst
      rw [zeta2_eq, hlk', hA]
      field_simp
      ring
    have hc' : Z0 + 1 / 2 * P0 = ((A : ℝ) : ℂ) * c + ((A : ℝ) : ℂ) * ((Kconst : ℝ) : ℂ) := by
      have h5 : (((A * lk / 2 - A / 2 + 5 * A / 3) +
          1 / 2 * (A * (1 - π ^ 2 / 6 - Real.log k) + zetaDeriv2 / (k : ℝ) ^ 2) : ℝ) : ℂ) =
          ((A * Kconst : ℝ) : ℂ) := by rw [hreal]
      rw [hZ0, hP0]
      push_cast at h5 ⊢
      linear_combination h5
    rw [← hA]
    push_cast
    linear_combination hc'
  rw [hval] at hall
  refine hall.congr' ?_
  filter_upwards [hev] with t ht
  have ht0 := ht.1
  have htc : (t : ℂ) ≠ 0 := by exact_mod_cast ht0.ne'
  rw [(gf_Fn hζ ht0).tsum_eq]
  obtain ⟨lt, hlt⟩ : ∃ lt : ℝ, lt = Real.log t := ⟨_, rfl⟩
  have hℓ : Real.log (k * t / (2 * π)) = lt + lk := by
    rw [hlt, hlk, show (k : ℝ) * t / (2 * π) = t * (k / (2 * π)) by ring,
      Real.log_mul ht0.ne' (by positivity)]
  obtain ⟨e1, he1⟩ : ∃ e1 : ℂ, e1 = E1 t := ⟨_, rfl⟩
  obtain ⟨e0, he0⟩ : ∃ e0 : ℂ, e0 = E0 t := ⟨_, rfl⟩
  obtain ⟨e3, he3⟩ : ∃ e3 : ℂ, e3 = E3 t := ⟨_, rfl⟩
  have ha1 : π ^ 2 / (6 * (k : ℝ) ^ 2 * t ^ 2) - 1 / (2 * t) = A / t ^ 2 - 1 / (2 * t) := by
    rw [hA]; field_simp
  have ha0 : π ^ 2 / (6 * (k : ℝ) ^ 2 * t) + (lt + lk) / 2 = A / t + (lt + lk) / 2 := by
    rw [hA]; field_simp
  have hb3 : π ^ 4 / (45 * (k : ℝ) ^ 4 * t ^ 3) = 4 / 5 * A ^ 2 / t ^ 3 := by
    rw [hA]; field_simp; ring
  have hF1 : gf (sig 1) ζ t = ((A / t ^ 2 - 1 / (2 * t) : ℝ) : ℂ) + e1 := by
    rw [he1, hE1]
    beta_reduce
    rw [← ha1]; ring
  have hFm : gf (sig (-1)) ζ t = ((A / t + (lt + lk) / 2 : ℝ) : ℂ) + c + e0 := by
    rw [he0, hE0]
    beta_reduce
    rw [hℓ, ← ha0]; ring
  have hF3 : gf (fun n => sig 3 n / n) ζ t = ((4 / 5 * A ^ 2 / t ^ 3 : ℝ) : ℂ) + e3 := by
    rw [he3, hE3]
    beta_reduce
    rw [← hb3]; ring
  rw [← he1, ← he0, ← he3, ← hlt, hF1, hFm, hF3, hZ0]
  obtain ⟨fp, hfp⟩ : ∃ fp : ℂ, fp = gf Pn ζ t := ⟨_, rfl⟩
  obtain ⟨fτ, hfτ⟩ : ∃ fτ : ℂ, fτ = gf (sig 0) ζ t := ⟨_, rfl⟩
  rw [← hfp, ← hfτ]
  push_cast
  field_simp
  ring

/-- **Lemma 15.7.** For `(h, k) = 1`, `ζ = e^{2πih/k}` and `z = ζ e^{-t}`:
`t² ∑_n (F_n/n) zⁿ → (ζ(2)/k²) (K + π i s(h, k))` as `t ↓ 0`. -/
theorem excess_root_limit {h k : ℕ} (hk : 0 < k) (hhk : Nat.Coprime h k) :
    Tendsto (fun t : ℝ => (t : ℂ) ^ 2 * ∑' n : ℕ, ((Fn n / n : ℝ) : ℂ) *
        vv (Complex.exp (2 * π * Complex.I * (h / k))) t ^ n) (𝓝[>] 0)
      (𝓝 (((π ^ 2 / (6 * (k : ℝ) ^ 2) : ℝ) : ℂ) * (((Kconst : ℝ) : ℂ) +
        π * Complex.I * ((dedekind h k : ℝ) : ℂ)))) := by
  have hω := Complex.isPrimitiveRoot_exp_of_coprime h k hk.ne' hhk
  have h1 := excess_root_limit_aux hω hk
  rw [sum_R0_dedekind hk hhk] at h1
  exact h1

end RationalBilliards.Lambert
