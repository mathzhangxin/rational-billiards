/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec15_LShape.LShapeNumerics
import Mathlib.NumberTheory.Harmonic.Bounds

/-!
# Section 15.2: the sums over square-tiled surfaces, and the arithmetic of Proposition 15.9

The arithmetic of Section 15.2 that involves no surface. The closed forms `D_n`, `S_n`, `P_n` of
(15.6) are taken as definitions (that they are the sums over the surfaces in `H(2)` is Lemma 15.6,
`Sq.lemma156`); `F_n = n (S_n + P_n/2) - (10/3) D_n` and the primitive excess `F*_d` (`Fn_eq_sum`);
from the limit (15.9) (`Statement159`, proved in `Sec15_LShape/Limit.lean`) and Lemma 15.8 follows
`F*_d > 0`
for arbitrarily large odd `d`.
-/

open Real Finset Filter Topology

namespace RationalBilliards.LShapeArith

/-- `σ_j(n) = ∑_{d ∣ n} d^j`, for an integer exponent `j` (`σ_j(0) = 0`). -/
noncomputable def sig (j : ℤ) (n : ℕ) : ℝ := ∑ d ∈ n.divisors, (d : ℝ) ^ j

/-- `T_n = ∑_{l + r = n} σ_{-1}(l) σ_{-1}(r)`, with positive indices. -/
noncomputable def Tn (n : ℕ) : ℝ := ∑ p ∈ antidiagonal n, sig (-1) p.1 * sig (-1) p.2

/-- `D_n = (3/8) (σ₃(n) - (2n - 1) σ₁(n))` (15.6). -/
noncomputable def Dn (n : ℕ) : ℝ := 3 / 8 * (sig 3 n - (2 * n - 1) * sig 1 n)

/-- `S_n = (n/2) T_n - (5/6) σ₁(n) + (1/2) τ(n) + (1/3) σ_{-1}(n)` (15.6). -/
noncomputable def Sn (n : ℕ) : ℝ :=
  n / 2 * Tn n - 5 / 6 * sig 1 n + 1 / 2 * sig 0 n + 1 / 3 * sig (-1) n

/-- `P_n = ∑_{w ∣ n} w ∑_{j=2}^{w-1} (j - 1)/j²` (15.6). -/
noncomputable def Pn (n : ℕ) : ℝ :=
  ∑ w ∈ n.divisors, (w : ℝ) * ∑ j ∈ Ico 2 w, ((j : ℝ) - 1) / (j : ℝ) ^ 2

/-- `F_n = n (S_n + P_n/2) - (10/3) D_n`. -/
noncomputable def Fn (n : ℕ) : ℝ := n * (Sn n + Pn n / 2) - 10 / 3 * Dn n

/-- The excess `F*_d` on primitive surfaces, defined by `F_n = ∑_{l d = n} σ₁(l) F*_d`. -/
noncomputable def Fstar : ℕ → ℝ
  | n => Fn n - ∑ d ∈ n.properDivisors.attach, sig 1 (n / d.1) * Fstar d.1
termination_by n => n
decreasing_by exact (Nat.mem_properDivisors.1 d.2).2

lemma sig_one_one : sig 1 1 = 1 := by simp [sig]

lemma Fstar_eq (n : ℕ) :
    Fstar n = Fn n - ∑ d ∈ n.properDivisors, sig 1 (n / d) * Fstar d := by
  rw [Fstar]
  exact congrArg (fun x => Fn n - x)
    (Finset.sum_attach n.properDivisors fun d => sig 1 (n / d) * Fstar d)

/-- `F_n = ∑_{l d = n} σ₁(l) F*_d`. -/
lemma Fn_eq_sum {n : ℕ} (hn : n ≠ 0) : Fn n = ∑ d ∈ n.divisors, sig 1 (n / d) * Fstar d := by
  rw [← Nat.insert_self_properDivisors hn, Finset.sum_insert Nat.self_notMem_properDivisors,
    Nat.div_self (Nat.pos_of_ne_zero hn), sig_one_one, one_mul, Fstar_eq n]
  ring

lemma sig_nonneg (j : ℤ) (n : ℕ) : 0 ≤ sig j n :=
  Finset.sum_nonneg fun d _ => by positivity

/-- `σ₁(m) ≤ m (1 + log m)`. -/
lemma sig_one_le (m : ℕ) : sig 1 m ≤ m * (1 + Real.log m) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [sig]
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have h1 : sig 1 m = ∑ d ∈ m.divisors, (m : ℝ) * ((d : ℝ))⁻¹ := by
    unfold sig
    rw [← Nat.sum_div_divisors m fun d => ((d : ℝ)) ^ (1 : ℤ)]
    refine Finset.sum_congr rfl fun d hd => ?_
    have hdm : d ∣ m := Nat.dvd_of_mem_divisors hd
    have hd0 : (d : ℝ) ≠ 0 := by
      have := Nat.pos_of_mem_divisors hd
      positivity
    rw [zpow_one, Nat.cast_div hdm hd0, div_eq_mul_inv]
  have h2 : ∑ d ∈ m.divisors, ((d : ℝ))⁻¹ ≤ ∑ d ∈ Icc 1 m, ((d : ℝ))⁻¹ := by
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun d hd => ?_) fun d _ _ => by positivity
    exact Finset.mem_Icc.2 ⟨Nat.pos_of_mem_divisors hd, Nat.divisor_le hd⟩
  have h3 : ∑ d ∈ Icc 1 m, ((d : ℝ))⁻¹ = (harmonic m : ℝ) := by
    rw [harmonic_eq_sum_Icc]
    push_cast
    rfl
  have h4 := harmonic_le_one_add_log m
  rw [h1, ← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (by linarith) hm'.le

/-- The sum in (15.9) over the progression `n ≡ 1 (mod 120)`. -/
noncomputable def progressionSum (t : ℝ) : ℝ :=
  ∑' n : ℕ, if n % 120 = 1 then Fn n / n * Real.exp (-(n * t)) else 0

/-- The statement of the limit (15.9), deduced in the paper from Lemma 15.7:
`lim_{t ↓ 0} (120 t²/ζ(2)) ∑_{n ≡ 1 (120)} (F_n/n) e^{-nt} = (16/25) K + ∑_{k ∣ 120} B_k`. -/
def Statement159 : Prop :=
  Tendsto (fun t : ℝ => 120 * t ^ 2 / zeta2 * progressionSum t) (𝓝[>] 0)
    (𝓝 (16 / 25 * Kconst + sumB))

/-- `1 + log n ≤ ε n + (1 + |log ε|)` for every natural `n`. -/
lemma one_add_log_le {ε : ℝ} (hε : 0 < ε) (n : ℕ) :
    1 + Real.log n ≤ ε * n + (1 + |Real.log ε|) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 := Real.log_le_sub_one_of_pos (mul_pos hε hn')
  rw [Real.log_mul hε.ne' hn'.ne'] at h1
  have h2 := neg_abs_le (Real.log ε)
  linarith

/-- A bound for the geometric sums: for `0 < t ≤ 1`,
`t² ∑ (ε n + C) e^{-nt} ≤ 4 ε + 2 C t`. -/
lemma sq_mul_tsum_le {t ε C : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) (hε : 0 ≤ ε) (hC : 0 ≤ C) :
    Summable (fun n : ℕ => (ε * n + C) * Real.exp (-(n * t))) ∧
      t ^ 2 * ∑' n : ℕ, (ε * n + C) * Real.exp (-(n * t)) ≤ 4 * ε + 2 * C * t := by
  obtain ⟨r, hr⟩ : ∃ r, r = Real.exp (-t) := ⟨_, rfl⟩
  have hr0 : 0 < r := hr ▸ Real.exp_pos _
  have hr1 : r < 1 := by
    rw [hr]
    calc Real.exp (-t) < Real.exp 0 := Real.exp_lt_exp.2 (by linarith)
      _ = 1 := Real.exp_zero
  have hnorm : ‖r‖ < 1 := by rwa [Real.norm_eq_abs, abs_of_pos hr0]
  have hexp : ∀ n : ℕ, Real.exp (-(n * t)) = r ^ n := fun n => by
    rw [hr, ← Real.exp_natCast_mul]
    congr 1
    ring
  have hs1 : HasSum (fun n : ℕ => (n : ℝ) * r ^ n) (r / (1 - r) ^ 2) :=
    hasSum_coe_mul_geometric_of_norm_lt_one hnorm
  have hs2 : HasSum (fun n : ℕ => r ^ n) (1 - r)⁻¹ := hasSum_geometric_of_lt_one hr0.le hr1
  have hfun : (fun n : ℕ => (ε * n + C) * Real.exp (-(n * t))) =
      fun n : ℕ => ε * ((n : ℝ) * r ^ n) + C * r ^ n := by
    funext n
    rw [hexp]
    ring
  have hs : HasSum (fun n : ℕ => (ε * n + C) * Real.exp (-(n * t)))
      (ε * (r / (1 - r) ^ 2) + C * (1 - r)⁻¹) := by
    rw [hfun]
    exact (hs1.mul_left ε).add (hs2.mul_left C)
  refine ⟨hs.summable, ?_⟩
  rw [hs.tsum_eq]
  -- `1 - r ≥ t/2`
  have hq : t / 2 ≤ 1 - r := by
    have h1 : r ≤ 1 / (1 + t) := by
      rw [hr, Real.exp_neg, one_div]
      exact inv_anti₀ (by linarith) (by linarith [Real.add_one_le_exp t])
    have h2 : 1 / (1 + t) ≤ 1 - t / 2 := by
      rw [div_le_iff₀ (by linarith)]
      nlinarith
    linarith
  have hq0 : 0 < 1 - r := by linarith
  have h1 : t ^ 2 * (r / (1 - r) ^ 2) ≤ 4 := by
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    nlinarith
  have h2 : t ^ 2 * (1 - r)⁻¹ ≤ 2 * t := by
    rw [← div_eq_mul_inv, div_le_iff₀ hq0]
    nlinarith
  calc t ^ 2 * (ε * (r / (1 - r) ^ 2) + C * (1 - r)⁻¹)
      = ε * (t ^ 2 * (r / (1 - r) ^ 2)) + C * (t ^ 2 * (1 - r)⁻¹) := by ring
    _ ≤ ε * 4 + C * (2 * t) :=
        add_le_add (mul_le_mul_of_nonneg_left h1 hε) (mul_le_mul_of_nonneg_left h2 hC)
    _ = 4 * ε + 2 * C * t := by ring

/-- **The arithmetic core of Proposition 15.9.** Assume the limit (15.9).  Then `F*_d > 0` for
arbitrarily large odd `d`.  (By Lemma 15.8 the limit is positive; if only finitely many odd `d`
had `F*_d > 0`, the bound `σ₁(l)/l ≤ 1 + log l` would give `F_n/n ≤ C (1 + log n)` on the
progression `n ≡ 1 (mod 120)`, and the scaled sum would have upper limit at most zero.) -/
theorem exists_odd_Fstar_pos (h : Statement159) : ∀ N : ℕ, ∃ d, N < d ∧ Odd d ∧ 0 < Fstar d := by
  by_contra hcon
  push Not at hcon
  obtain ⟨N0, hN0⟩ := hcon
  obtain ⟨M, hM⟩ : ∃ M, M = ∑ d ∈ range (N0 + 1), |Fstar d| := ⟨_, rfl⟩
  have hM0 : 0 ≤ M := hM ▸ Finset.sum_nonneg fun d _ => abs_nonneg _
  -- the bound on the progression
  have hA : ∀ n : ℕ, n % 120 = 1 → Fn n / n ≤ M * (1 + Real.log n) := by
    intro n hn
    have hn0 : n ≠ 0 := by rintro rfl; simp at hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn0
    have hodd : Odd n := Nat.odd_iff.2 (by omega)
    have hlogn : 0 ≤ Real.log n := Real.log_natCast_nonneg n
    rw [div_le_iff₀ hn', Fn_eq_sum hn0]
    have hterm : ∀ d ∈ n.divisors, sig 1 (n / d) * Fstar d ≤
        if d ∈ range (N0 + 1) then (n : ℝ) * (1 + Real.log n) * |Fstar d| else 0 := by
      intro d hd
      have hdn : d ∣ n := Nat.dvd_of_mem_divisors hd
      split_ifs with hdN
      · have h1 : sig 1 (n / d) ≤ (n : ℝ) * (1 + Real.log n) := by
          refine (sig_one_le (n / d)).trans ?_
          have hm1 : 1 ≤ n / d := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) hdn)
            (Nat.pos_of_mem_divisors hd)
          have hm2 : ((n / d : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.div_le_self n d
          have hm3 : Real.log ((n / d : ℕ) : ℝ) ≤ Real.log n :=
            Real.log_le_log (by exact_mod_cast hm1) hm2
          have hm4 : 0 ≤ Real.log ((n / d : ℕ) : ℝ) := Real.log_natCast_nonneg _
          have hm5 : (0 : ℝ) ≤ ((n / d : ℕ) : ℝ) := Nat.cast_nonneg _
          nlinarith
        calc sig 1 (n / d) * Fstar d ≤ sig 1 (n / d) * |Fstar d| :=
              mul_le_mul_of_nonneg_left (le_abs_self _) (sig_nonneg _ _)
          _ ≤ (n : ℝ) * (1 + Real.log n) * |Fstar d| :=
              mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
      · have hlt : N0 < d := by
          rw [Finset.mem_range] at hdN
          omega
        exact mul_nonpos_of_nonneg_of_nonpos (sig_nonneg _ _)
          (hN0 d hlt (Odd.of_dvd_nat hodd hdn))
    calc ∑ d ∈ n.divisors, sig 1 (n / d) * Fstar d
        ≤ ∑ d ∈ n.divisors,
            if d ∈ range (N0 + 1) then (n : ℝ) * (1 + Real.log n) * |Fstar d| else 0 :=
          Finset.sum_le_sum hterm
      _ = ∑ d ∈ n.divisors.filter (· ∈ range (N0 + 1)),
            (n : ℝ) * (1 + Real.log n) * |Fstar d| := (Finset.sum_filter _ _).symm
      _ ≤ ∑ d ∈ range (N0 + 1), (n : ℝ) * (1 + Real.log n) * |Fstar d| :=
          Finset.sum_le_sum_of_subset_of_nonneg
            (fun d hd => (Finset.mem_filter.1 hd).2) fun d _ _ => by positivity
      _ = M * (1 + Real.log n) * n := by
          rw [← Finset.mul_sum, ← hM]
          ring
  -- the limit is positive
  obtain ⟨c, hc⟩ : ∃ c, c = 16 / 25 * Kconst + sumB := ⟨_, rfl⟩
  have hcpos : 0 < c := by
    rw [hc]
    exact limit_pos
  have hz := zeta2_bounds.1
  have hz0 : 0 < zeta2 := by linarith
  obtain ⟨A, hAdef⟩ : ∃ A, A = 120 * M / zeta2 := ⟨_, rfl⟩
  have hA0 : 0 ≤ A := by rw [hAdef]; positivity
  obtain ⟨ε, hεdef⟩ : ∃ ε, ε = c / (16 * (A + 1)) := ⟨_, rfl⟩
  have hε : 0 < ε := by rw [hεdef]; positivity
  obtain ⟨C, hCdef⟩ : ∃ C, C = 1 + |Real.log ε| := ⟨_, rfl⟩
  have hC1 : 1 ≤ C := by rw [hCdef]; linarith [abs_nonneg (Real.log ε)]
  obtain ⟨δ, hδdef⟩ : ∃ δ, δ = min 1 (c / (8 * (A + 1) * C)) := ⟨_, rfl⟩
  have hδ : 0 < δ := by rw [hδdef]; exact lt_min one_pos (by positivity)
  -- the bound for small `t`
  have hbound : ∀ t ∈ Set.Ioo (0 : ℝ) δ, 120 * t ^ 2 / zeta2 * progressionSum t ≤ c / 2 := by
    intro t ht
    have ht0 : 0 < t := ht.1
    have ht1 : t ≤ 1 := ht.2.le.trans (hδdef ▸ min_le_left _ _)
    have ht2 : t ≤ c / (8 * (A + 1) * C) := ht.2.le.trans (hδdef ▸ min_le_right _ _)
    obtain ⟨hsum, hle⟩ := sq_mul_tsum_le (C := C) ht0 ht1 hε.le (by linarith)
    have hprog : progressionSum t ≤ M * ∑' n : ℕ, (ε * n + C) * Real.exp (-(n * t)) := by
      rw [← tsum_mul_left]
      unfold progressionSum
      by_cases hs : Summable fun n : ℕ =>
          if n % 120 = 1 then Fn n / n * Real.exp (-(n * t)) else 0
      · refine hs.tsum_le_tsum (fun n => ?_) (hsum.mul_left M)
        have hexp : 0 < Real.exp (-(n * t)) := Real.exp_pos _
        have hb := one_add_log_le hε n
        rw [← hCdef] at hb
        have hpos : 0 ≤ ε * n + C := by positivity
        split_ifs with hn
        · calc Fn n / n * Real.exp (-(n * t)) ≤ M * (1 + Real.log n) * Real.exp (-(n * t)) :=
                mul_le_mul_of_nonneg_right (hA n hn) hexp.le
            _ ≤ M * (ε * n + C) * Real.exp (-(n * t)) :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb hM0) hexp.le
            _ = M * ((ε * n + C) * Real.exp (-(n * t))) := by ring
        · positivity
      · rw [tsum_eq_zero_of_not_summable hs]
        exact tsum_nonneg fun n => by positivity
    have h1 : 120 * t ^ 2 / zeta2 * progressionSum t ≤
        A * (t ^ 2 * ∑' n : ℕ, (ε * n + C) * Real.exp (-(n * t))) := by
      have := mul_le_mul_of_nonneg_left hprog (by positivity : (0 : ℝ) ≤ 120 * t ^ 2 / zeta2)
      rw [hAdef]
      calc 120 * t ^ 2 / zeta2 * progressionSum t
          ≤ 120 * t ^ 2 / zeta2 * (M * ∑' n : ℕ, (ε * n + C) * Real.exp (-(n * t))) := this
        _ = 120 * M / zeta2 * (t ^ 2 * ∑' n : ℕ, (ε * n + C) * Real.exp (-(n * t))) := by ring
    have h2 : A * (t ^ 2 * ∑' n : ℕ, (ε * n + C) * Real.exp (-(n * t))) ≤
        A * (4 * ε + 2 * C * t) := mul_le_mul_of_nonneg_left hle hA0
    have h3 : A * (4 * ε) ≤ c / 4 := by
      rw [hεdef]
      have : A * (4 * (c / (16 * (A + 1)))) = c / 4 * (A / (A + 1)) := by
        field_simp
        ring
      rw [this]
      have h4 : A / (A + 1) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
      nlinarith
    have h4 : A * (2 * C * t) ≤ c / 4 := by
      have h5 : A * (2 * C * t) ≤ A * (2 * C * (c / (8 * (A + 1) * C))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ht2 (by linarith)) hA0
      have h6 : A * (2 * C * (c / (8 * (A + 1) * C))) = c / 4 * (A / (A + 1)) := by
        have hC0 : C ≠ 0 := by linarith
        field_simp
        ring
      have h7 : A / (A + 1) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
      nlinarith
    linarith
  have hlim : Tendsto (fun t : ℝ => 120 * t ^ 2 / zeta2 * progressionSum t) (𝓝[>] 0) (𝓝 c) :=
    hc ▸ h
  have hev1 : ∀ᶠ t in 𝓝[>] (0 : ℝ), c / 2 < 120 * t ^ 2 / zeta2 * progressionSum t :=
    hlim.eventually (lt_mem_nhds (by linarith))
  have hev2 : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Set.Ioo (0 : ℝ) δ := Ioo_mem_nhdsGT hδ
  obtain ⟨t, ht1, ht2⟩ := (hev1.and hev2).exists
  linarith [hbound t ht2]

end RationalBilliards.LShapeArith
