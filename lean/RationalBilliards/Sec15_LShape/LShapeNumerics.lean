/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Monotone
import Mathlib.NumberTheory.ZetaValues

/-!
# Lemma 15.8: the numerical bound

**Lemma 15.8** (Section 15.2, "A positive progression"): `(16/25) K + ∑_{k ∣ 120} B_k` exceeds a
positive number, where `s(h, k)` is the Dedekind sum,
`B_k = (π/k²) ∑*_{h mod k} s(h, k) sin(2πh/k)` and `K = 5/3 - log(2π)/2 + ζ'(2)/(2ζ(2)) - ζ(2)/2`.
The bounds are checked by the kernel in exact rational arithmetic.
-/

open Real Finset

namespace RationalBilliards.LShapeArith

/-! ### Taylor bounds for the sine -/

lemma nonneg_of_hasDerivAt {f f' : ℝ → ℝ} (h0 : f 0 = 0) (hd : ∀ x, HasDerivAt f (f' x) x)
    (hf' : ∀ x, 0 ≤ x → 0 ≤ f' x) : ∀ x, 0 ≤ x → 0 ≤ f x := by
  intro x hx
  have hmono : MonotoneOn f (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun y _ => (hd y).continuousAt.continuousWithinAt)
      (fun y _ => (hd y).differentiableAt.differentiableWithinAt) fun y hy => ?_
    rw [(hd y).deriv]
    rw [interior_Ici] at hy
    exact hf' y (le_of_lt hy)
  have := hmono (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 hx) hx
  rwa [h0] at this

private lemma c0 (x : ℝ) (_ : 0 ≤ x) : 0 ≤ 1 - cos x := by linarith [Real.cos_le_one x]

private lemma s1 : ∀ x : ℝ, 0 ≤ x → 0 ≤ x - sin x :=
  nonneg_of_hasDerivAt (f := fun x => x - sin x) (f' := fun x => 1 - cos x) (by simp)
    (fun x => (hasDerivAt_id x).sub (Real.hasDerivAt_sin x)) c0

private lemma c2 : ∀ x : ℝ, 0 ≤ x → 0 ≤ x ^ 2 / 2 - 1 + cos x :=
  nonneg_of_hasDerivAt (f := fun x => x ^ 2 / 2 - 1 + cos x) (f' := fun x => x - sin x)
    (by simp)
    (fun x => ((((hasDerivAt_pow 2 x).div_const 2).sub (hasDerivAt_const x (1 : ℝ))).add
      (Real.hasDerivAt_cos x)).congr_deriv (by norm_num; ring)) s1

private lemma s3 : ∀ x : ℝ, 0 ≤ x → 0 ≤ x ^ 3 / 6 - x + sin x :=
  nonneg_of_hasDerivAt (f := fun x => x ^ 3 / 6 - x + sin x)
    (f' := fun x => x ^ 2 / 2 - 1 + cos x) (by simp)
    (fun x => ((((hasDerivAt_pow 3 x).div_const 6).sub (hasDerivAt_id x)).add
      (Real.hasDerivAt_sin x)).congr_deriv (by norm_num; ring)) c2

private lemma c4 : ∀ x : ℝ, 0 ≤ x → 0 ≤ x ^ 4 / 24 - x ^ 2 / 2 + 1 - cos x :=
  nonneg_of_hasDerivAt (f := fun x => x ^ 4 / 24 - x ^ 2 / 2 + 1 - cos x)
    (f' := fun x => x ^ 3 / 6 - x + sin x) (by simp)
    (fun x => (((((hasDerivAt_pow 4 x).div_const 24).sub ((hasDerivAt_pow 2 x).div_const 2)).add
      (hasDerivAt_const x (1 : ℝ))).sub (Real.hasDerivAt_cos x)).congr_deriv
        (by norm_num; ring)) s3

private lemma s5 : ∀ x : ℝ, 0 ≤ x → 0 ≤ x ^ 5 / 120 - x ^ 3 / 6 + x - sin x :=
  nonneg_of_hasDerivAt (f := fun x => x ^ 5 / 120 - x ^ 3 / 6 + x - sin x)
    (f' := fun x => x ^ 4 / 24 - x ^ 2 / 2 + 1 - cos x) (by simp)
    (fun x => (((((hasDerivAt_pow 5 x).div_const 120).sub ((hasDerivAt_pow 3 x).div_const 6)).add
      (hasDerivAt_id x)).sub (Real.hasDerivAt_sin x)).congr_deriv (by norm_num; ring)) c4

private lemma c6 : ∀ x : ℝ, 0 ≤ x → 0 ≤ x ^ 6 / 720 - x ^ 4 / 24 + x ^ 2 / 2 - 1 + cos x :=
  nonneg_of_hasDerivAt (f := fun x => x ^ 6 / 720 - x ^ 4 / 24 + x ^ 2 / 2 - 1 + cos x)
    (f' := fun x => x ^ 5 / 120 - x ^ 3 / 6 + x - sin x) (by simp)
    (fun x => ((((((hasDerivAt_pow 6 x).div_const 720).sub
      ((hasDerivAt_pow 4 x).div_const 24)).add ((hasDerivAt_pow 2 x).div_const 2)).sub
      (hasDerivAt_const x (1 : ℝ))).add (Real.hasDerivAt_cos x)).congr_deriv
        (by norm_num; ring)) s5

private lemma s7 : ∀ x : ℝ, 0 ≤ x →
    0 ≤ x ^ 7 / 5040 - x ^ 5 / 120 + x ^ 3 / 6 - x + sin x :=
  nonneg_of_hasDerivAt (f := fun x => x ^ 7 / 5040 - x ^ 5 / 120 + x ^ 3 / 6 - x + sin x)
    (f' := fun x => x ^ 6 / 720 - x ^ 4 / 24 + x ^ 2 / 2 - 1 + cos x) (by simp)
    (fun x => ((((((hasDerivAt_pow 7 x).div_const 5040).sub
      ((hasDerivAt_pow 5 x).div_const 120)).add ((hasDerivAt_pow 3 x).div_const 6)).sub
      (hasDerivAt_id x)).add (Real.hasDerivAt_sin x)).congr_deriv (by norm_num; ring)) c6

private lemma c8 : ∀ x : ℝ, 0 ≤ x →
    0 ≤ x ^ 8 / 40320 - x ^ 6 / 720 + x ^ 4 / 24 - x ^ 2 / 2 + 1 - cos x :=
  nonneg_of_hasDerivAt
    (f := fun x => x ^ 8 / 40320 - x ^ 6 / 720 + x ^ 4 / 24 - x ^ 2 / 2 + 1 - cos x)
    (f' := fun x => x ^ 7 / 5040 - x ^ 5 / 120 + x ^ 3 / 6 - x + sin x) (by simp)
    (fun x => (((((((hasDerivAt_pow 8 x).div_const 40320).sub
      ((hasDerivAt_pow 6 x).div_const 720)).add ((hasDerivAt_pow 4 x).div_const 24)).sub
      ((hasDerivAt_pow 2 x).div_const 2)).add (hasDerivAt_const x (1 : ℝ))).sub
      (Real.hasDerivAt_cos x)).congr_deriv (by norm_num; ring)) s7

private lemma s9 : ∀ x : ℝ, 0 ≤ x →
    0 ≤ x ^ 9 / 362880 - x ^ 7 / 5040 + x ^ 5 / 120 - x ^ 3 / 6 + x - sin x :=
  nonneg_of_hasDerivAt
    (f := fun x => x ^ 9 / 362880 - x ^ 7 / 5040 + x ^ 5 / 120 - x ^ 3 / 6 + x - sin x)
    (f' := fun x => x ^ 8 / 40320 - x ^ 6 / 720 + x ^ 4 / 24 - x ^ 2 / 2 + 1 - cos x) (by simp)
    (fun x => (((((((hasDerivAt_pow 9 x).div_const 362880).sub
      ((hasDerivAt_pow 7 x).div_const 5040)).add ((hasDerivAt_pow 5 x).div_const 120)).sub
      ((hasDerivAt_pow 3 x).div_const 6)).add (hasDerivAt_id x)).sub
      (Real.hasDerivAt_sin x)).congr_deriv (by norm_num; ring)) c8

/-- The Taylor polynomial of the sine of degree seven. -/
def T7 {α : Type*} [Field α] (x : α) : α := x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040

lemma T7_le_sin {x : ℝ} (hx : 0 ≤ x) : T7 x ≤ sin x := by
  have := s7 x hx
  unfold T7
  linarith

lemma sin_le_T7_add {x : ℝ} (hx : 0 ≤ x) : sin x ≤ T7 x + x ^ 9 / 362880 := by
  have := s9 x hx
  unfold T7
  linarith

/-! ### The approximation of `π sin(π u)` with `p = 3.14` -/

/-- For `0 ≤ u ≤ 1/2`, `π sin(π u)` is within `1/100` of `p T7(p u)`, `p = 3.14`. -/
lemma abs_pi_sin_sub_le {u : ℝ} (hu0 : 0 ≤ u) (hu : u ≤ 1 / 2) :
    |π * sin (π * u) - 3.14 * T7 (3.14 * u)| ≤ 1 / 100 := by
  have hp1 : (3.14 : ℝ) < π := Real.pi_gt_d2
  have hp2 : π < 3.1416 := Real.pi_lt_d4
  have hx0 : (0 : ℝ) ≤ 3.14 * u := by positivity
  have hx1 : (3.14 : ℝ) * u ≤ 1.57 := by linarith
  -- `π sin(π u) - p sin(p u)`
  have hA : |π * sin (π * u) - 3.14 * sin (3.14 * u)| ≤ 0.0042 := by
    have e : π * sin (π * u) - 3.14 * sin (3.14 * u) =
        (π - 3.14) * sin (π * u) + 3.14 * (sin (π * u) - sin (3.14 * u)) := by ring
    have h1 : |(π - 3.14) * sin (π * u)| ≤ π - 3.14 := by
      rw [abs_mul, abs_of_pos (by linarith : (0 : ℝ) < π - 3.14)]
      exact mul_le_of_le_one_right (by linarith) (Real.abs_sin_le_one _)
    have h2 : |(3.14 : ℝ) * (sin (π * u) - sin (3.14 * u))| ≤ 3.14 * ((π - 3.14) * u) := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3.14)]
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      have := Real.abs_sin_sub_sin_le (π * u) (3.14 * u)
      rwa [← sub_mul, abs_mul, abs_of_pos (by linarith : (0 : ℝ) < π - 3.14),
        abs_of_nonneg hu0] at this
    rw [e]
    have h3 := abs_add_le ((π - 3.14) * sin (π * u)) (3.14 * (sin (π * u) - sin (3.14 * u)))
    nlinarith
  -- `p sin(p u) - p T7(p u)`
  have hB1 : 0 ≤ sin (3.14 * u) - T7 (3.14 * u) := by linarith [T7_le_sin hx0]
  have hB2 : sin (3.14 * u) - T7 (3.14 * u) ≤ 0.00016 := by
    have h1 := sin_le_T7_add hx0
    have h2 : (3.14 * u) ^ 9 ≤ (1.57 : ℝ) ^ 9 := pow_le_pow_left₀ hx0 hx1 9
    have h3 : (1.57 : ℝ) ^ 9 / 362880 ≤ 0.00016 := by norm_num
    have h4 : (3.14 * u) ^ 9 / 362880 ≤ (1.57 : ℝ) ^ 9 / 362880 :=
      div_le_div_of_nonneg_right h2 (by norm_num)
    linarith
  have e : π * sin (π * u) - 3.14 * T7 (3.14 * u) =
      (π * sin (π * u) - 3.14 * sin (3.14 * u)) + 3.14 * (sin (3.14 * u) - T7 (3.14 * u)) := by
    ring
  rw [e, abs_le]
  have hA' := abs_le.1 hA
  constructor <;> nlinarith [hA'.1, hA'.2]

/-- The approximation of `π sin(π t)` on `[0, 2]`, reduced to `[0, 1/2]` by symmetry. -/
def approx {α : Type*} [Field α] [LinearOrder α] (t : α) : α :=
  if t ≤ 1 / 2 then 3.14 * T7 (3.14 * t)
  else if t ≤ 1 then 3.14 * T7 (3.14 * (1 - t))
  else if t ≤ 3 / 2 then -(3.14 * T7 (3.14 * (t - 1)))
  else -(3.14 * T7 (3.14 * (2 - t)))

lemma abs_pi_sin_sub_approx_le {t : ℝ} (ht0 : 0 ≤ t) (ht2 : t ≤ 2) :
    |π * sin (π * t) - approx t| ≤ 1 / 100 := by
  unfold approx
  split_ifs with h1 h2 h3
  · exact abs_pi_sin_sub_le ht0 h1
  · have e : sin (π * t) = sin (π * (1 - t)) := by
      rw [show π * (1 - t) = π - π * t by ring, Real.sin_pi_sub]
    rw [e]
    exact abs_pi_sin_sub_le (by linarith) (by linarith)
  · have e : sin (π * t) = -sin (π * (t - 1)) := by
      rw [show π * t = π * (t - 1) + π by ring, Real.sin_add_pi]
    rw [e, mul_neg, neg_sub_neg, abs_sub_comm]
    exact abs_pi_sin_sub_le (by linarith) (by linarith)
  · have e : sin (π * t) = -sin (π * (2 - t)) := by
      rw [show π * (2 - t) = 2 * π - π * t by ring, Real.sin_two_pi_sub, neg_neg]
    rw [e, mul_neg, neg_sub_neg, abs_sub_comm]
    exact abs_pi_sin_sub_le (by linarith) (by linarith)

lemma cast_T7 (x : ℚ) : ((T7 x : ℚ) : ℝ) = T7 (x : ℝ) := by
  unfold T7
  push_cast
  ring

lemma cast_approx (t : ℚ) : ((approx t : ℚ) : ℝ) = approx (t : ℝ) := by
  have e1 : ((t : ℝ) ≤ 1 / 2) ↔ t ≤ 1 / 2 := by
    rw [← Rat.cast_le (K := ℝ)]; norm_num
  have e2 : ((t : ℝ) ≤ 1) ↔ t ≤ 1 := by
    rw [← Rat.cast_le (K := ℝ)]; norm_num
  have e3 : ((t : ℝ) ≤ 3 / 2) ↔ t ≤ 3 / 2 := by
    rw [← Rat.cast_le (K := ℝ)]; norm_num
  unfold approx
  simp only [e1, e2, e3]
  split_ifs <;> simp only [Rat.cast_neg, Rat.cast_mul, cast_T7] <;> push_cast <;> ring_nf

/-! ### Dedekind sums and the constants `B_k` -/

/-- The Dedekind sum `s(h, k) = ∑_{r=1}^{k-1} (r/k - 1/2) ({hr/k} - 1/2)`, as a rational. -/
def dedekindQ (h k : ℕ) : ℚ :=
  ∑ r ∈ Ico 1 k, ((r : ℚ) / k - 1 / 2) * (Int.fract ((h : ℚ) * r / k) - 1 / 2)

/-- The Dedekind sum `s(h, k) = ∑_{r=1}^{k-1} (r/k - 1/2) ({hr/k} - 1/2)`. -/
noncomputable def dedekind (h k : ℕ) : ℝ :=
  ∑ r ∈ Ico 1 k, ((r : ℝ) / k - 1 / 2) * (Int.fract ((h : ℝ) * r / k) - 1 / 2)

lemma dedekind_eq (h k : ℕ) : dedekind h k = (dedekindQ h k : ℝ) := by
  unfold dedekind dedekindQ
  rw [Rat.cast_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Rat.cast_mul, Rat.cast_sub, Rat.cast_sub, Rat.cast_fract]
  push_cast
  rfl

/-- The constants `B_k = (π/k²) ∑*_{h mod k} s(h, k) sin(2πh/k)` of (15.9). -/
noncomputable def Bconst (k : ℕ) : ℝ :=
  π / (k : ℝ) ^ 2 * ∑ h ∈ (range k).filter (fun h => Nat.Coprime h k),
    dedekind h k * sin (2 * π * h / k)

/-- The rational lower bound for `B_k` of the proof of Lemma 15.8 (the sum over all reduced
residues `h`; the paper pairs `h` with `k - h`). -/
def lowerQ (k : ℕ) : ℚ :=
  1 / (k : ℚ) ^ 2 * ∑ h ∈ (range k).filter (fun h => Nat.Coprime h k),
    (dedekindQ h k * approx (2 * (h : ℚ) / k) - |dedekindQ h k| / 100)

lemma term_le (h k : ℕ) (hk : 0 < k) (hhk : h < k) :
    ((dedekindQ h k * approx (2 * (h : ℚ) / k) - |dedekindQ h k| / 100 : ℚ) : ℝ) ≤
      dedekind h k * (π * sin (π * (2 * (h : ℝ) / k))) := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hh' : (h : ℝ) < k := by exact_mod_cast hhk
  have ht0 : (0 : ℝ) ≤ 2 * (h : ℝ) / k := by positivity
  have ht2 : 2 * (h : ℝ) / k ≤ 2 := by
    rw [div_le_iff₀ hk']
    linarith
  have hb := abs_le.1 (abs_pi_sin_sub_approx_le ht0 ht2)
  have hc : ((2 * (h : ℚ) / k : ℚ) : ℝ) = 2 * (h : ℝ) / k := by push_cast; ring
  rw [Rat.cast_sub, Rat.cast_mul, cast_approx, hc, Rat.cast_div, Rat.cast_abs, ← dedekind_eq]
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = approx (2 * (h : ℝ) / k) := ⟨_, rfl⟩
  rw [← hA] at hb ⊢
  have h100 : ((100 : ℚ) : ℝ) = 100 := by norm_num
  rw [h100]
  rcases le_total 0 (dedekind h k) with h0 | h0
  · rw [abs_of_nonneg h0]
    nlinarith [hb.1, hb.2]
  · rw [abs_of_nonpos h0]
    nlinarith [hb.1, hb.2]

lemma lowerQ_le (k : ℕ) (hk : 0 < k) : (lowerQ k : ℝ) ≤ Bconst k := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hB : Bconst k = 1 / (k : ℝ) ^ 2 * ∑ h ∈ (range k).filter (fun h => Nat.Coprime h k),
      dedekind h k * (π * sin (π * (2 * (h : ℝ) / k))) := by
    unfold Bconst
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [show π * (2 * (h : ℝ) / k) = 2 * π * h / k by ring]
    ring
  have hc : ((1 / (k : ℚ) ^ 2 : ℚ) : ℝ) = 1 / (k : ℝ) ^ 2 := by push_cast; ring
  rw [hB]
  unfold lowerQ
  rw [Rat.cast_mul, hc, Rat.cast_sum]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact Finset.sum_le_sum fun h hh =>
    term_le h k hk (Finset.mem_range.1 (Finset.mem_filter.1 hh).1)

/-- The table of Lemma 15.8: the rational lower bounds sum to at least `0.294`. -/
lemma sum_lowerQ : (294 : ℚ) / 1000 ≤ ∑ k ∈ Nat.divisors 120, lowerQ k := by
  decide +kernel

/-- The sum `∑_{k ∣ 120} B_k` of (15.9). -/
noncomputable def sumB : ℝ := ∑ k ∈ Nat.divisors 120, Bconst k

/-- `∑_{k ∣ 120} B_k ≥ 0.294` (the table of Lemma 15.8). -/
theorem sumB_ge : (0.294 : ℝ) ≤ sumB := by
  have h1 : ((∑ k ∈ Nat.divisors 120, lowerQ k : ℚ) : ℝ) ≤ ∑ k ∈ Nat.divisors 120, Bconst k := by
    push_cast
    exact Finset.sum_le_sum fun k hk => lowerQ_le k (Nat.pos_of_mem_divisors hk)
  have h2 : ((294 / 1000 : ℚ) : ℝ) ≤ ((∑ k ∈ Nat.divisors 120, lowerQ k : ℚ) : ℝ) := by
    exact_mod_cast sum_lowerQ
  have h3 : ((294 / 1000 : ℚ) : ℝ) = 0.294 := by norm_num
  have h4 : ((294 / 1000 : ℚ) : ℝ) ≤ sumB := h2.trans h1
  rw [h3] at h4
  exact h4

-- `sumB` is a finite sum over the divisors of `120`; it must not be unfolded by the elaborator
-- (reducing the order relation of `ℝ` on it would evaluate the whole sum).
attribute [irreducible] sumB

/-! ### The constant `K` -/

/-- `ζ(2) = ∑ 1/n²`. -/
noncomputable def zeta2 : ℝ := ∑' n : ℕ, 1 / (n : ℝ) ^ 2

/-- `ζ'(2) = -∑ (log n)/n²`. -/
noncomputable def zetaDeriv2 : ℝ := -∑' n : ℕ, Real.log n / (n : ℝ) ^ 2

/-- The constant `K = 5/3 - log(2π)/2 + ζ'(2)/(2ζ(2)) - ζ(2)/2` of (15.8). -/
noncomputable def Kconst : ℝ :=
  5 / 3 - Real.log (2 * π) / 2 + zetaDeriv2 / (2 * zeta2) - zeta2 / 2

lemma zeta2_eq : zeta2 = π ^ 2 / 6 := hasSum_zeta_two.tsum_eq

lemma zeta2_bounds : 1.64 < zeta2 ∧ zeta2 < 1.65 := by
  rw [zeta2_eq]
  have h1 : (3.14 : ℝ) < π := Real.pi_gt_d2
  have h2 : π < 3.1416 := Real.pi_lt_d4
  constructor <;> nlinarith

/-- `log(2π) < 1.85`. -/
lemma log_two_pi_lt : Real.log (2 * π) < 1.85 := by
  have h2 : π < 3.1416 := Real.pi_lt_d4
  rw [Real.log_lt_iff_lt_exp (by positivity)]
  have e : (1.85 : ℝ) = ((16 : ℕ) : ℝ) * 0.115625 := by norm_num
  rw [e, Real.exp_natCast_mul]
  have h3 : (1 : ℝ) + 0.115625 + 0.115625 ^ 2 / 2 ≤ Real.exp 0.115625 :=
    Real.quadratic_le_exp_of_nonneg (by norm_num)
  have h4 : ((1 : ℝ) + 0.115625 + 0.115625 ^ 2 / 2) ^ 16 ≤ Real.exp 0.115625 ^ 16 :=
    pow_le_pow_left₀ (by norm_num) h3 16
  have h5 : (6.2832 : ℝ) < ((1 : ℝ) + 0.115625 + 0.115625 ^ 2 / 2) ^ 16 := by norm_num
  linarith

/-- `log 3 < 1.11`. -/
lemma log_three_lt : Real.log 3 < 1.11 := by
  rw [Real.log_lt_iff_lt_exp (by norm_num)]
  have e : (1.11 : ℝ) = ((8 : ℕ) : ℝ) * 0.13875 := by norm_num
  rw [e, Real.exp_natCast_mul]
  have h3 : (1 : ℝ) + 0.13875 + 0.13875 ^ 2 / 2 ≤ Real.exp 0.13875 :=
    Real.quadratic_le_exp_of_nonneg (by norm_num)
  have h4 : ((1 : ℝ) + 0.13875 + 0.13875 ^ 2 / 2) ^ 8 ≤ Real.exp 0.13875 ^ 8 :=
    pow_le_pow_left₀ (by norm_num) h3 8
  have h5 : (3 : ℝ) < ((1 : ℝ) + 0.13875 + 0.13875 ^ 2 / 2) ^ 8 := by norm_num
  linarith

lemma hasDerivAt_logAddOneDiv {y : ℝ} (hy0 : y ≠ 0) :
    HasDerivAt (fun y : ℝ => (Real.log y + 1) / y) (-(Real.log y / y ^ 2)) y := by
  have h := ((Real.hasDerivAt_log hy0).add_const 1).div (hasDerivAt_id y) hy0
  refine h.congr_deriv ?_
  simp only [id]
  field_simp
  ring

lemma exp_half_le : Real.exp 2⁻¹ ≤ 3 := by
  have h1 : Real.exp 2⁻¹ ≤ Real.exp 1 := Real.exp_le_exp.2 (by norm_num)
  have h2 := Real.exp_one_lt_d9
  linarith

/-- `(log x)/x²` is nonincreasing on `[3, ∞)`. -/
lemma log_div_sq_anti {c z : ℝ} (hc : 3 ≤ c) (hcz : c ≤ z) :
    Real.log z / z ^ 2 ≤ Real.log c / c ^ 2 := by
  have hanti := Real.log_div_self_rpow_antitoneOn (a := 2) (by norm_num)
  have hc1 : Real.exp 2⁻¹ ≤ c := exp_half_le.trans hc
  have h := hanti (Set.mem_Ici.2 hc1) (Set.mem_Ici.2 (hc1.trans hcz)) hcz
  have e : ∀ y : ℝ, y ^ (2 : ℝ) = y ^ 2 := fun y => Real.rpow_two y
  simp only [e] at h
  exact h

/-- One step of the comparison of `∑ (log n)/n²` with the integral of `(log x)/x²`:
`(log (x+1))/(x+1)² ≤ F(x) - F(x+1)` for `x ≥ 3`, where `F(x) = (log x + 1)/x`. -/
lemma log_div_sq_le {x : ℝ} (hx : 3 ≤ x) :
    Real.log (x + 1) / (x + 1) ^ 2 ≤ (Real.log x + 1) / x - (Real.log (x + 1) + 1) / (x + 1) := by
  have hcont : ContinuousOn (fun y : ℝ => (Real.log y + 1) / y) (Set.Icc x (x + 1)) := by
    intro y hy
    have hy0 : y ≠ 0 := by linarith [hy.1]
    exact (hasDerivAt_logAddOneDiv hy0).continuousAt.continuousWithinAt
  obtain ⟨c, hc, hceq⟩ := exists_hasDerivAt_eq_slope (fun y : ℝ => (Real.log y + 1) / y)
    (fun y => -(Real.log y / y ^ 2)) (by linarith : x < x + 1) hcont
    (fun y hy => hasDerivAt_logAddOneDiv (by linarith [hy.1]))
  have h1 : x + 1 - x = 1 := by ring
  rw [h1, div_one] at hceq
  have h2 := log_div_sq_anti (by linarith [hc.1] : (3 : ℝ) ≤ c) hc.2.le
  linarith

/-- `-ζ'(2) < 1`: keep the terms at two and three, and compare the rest with the integral of
`(log x)/x²` from three. -/
lemma neg_zetaDeriv2_lt : -zetaDeriv2 < 1 ∧ 0 ≤ -zetaDeriv2 := by
  unfold zetaDeriv2
  rw [neg_neg]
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
  have htsum4 : ∑' m : ℕ, f (m + 4) ≤ F 3 :=
    Real.tsum_le_of_sum_range_le (fun m => hf0 (m + 4)) hpartial
  have hsum : Summable f := (summable_nat_add_iff 4).1 hsum4
  have hsplit := hsum.sum_add_tsum_nat_add 4
  have hhead : ∑ i ∈ range 4, f i = Real.log 2 / 4 + Real.log 3 / 9 := by
    rw [hf]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  have hF3 : F 3 = (Real.log 3 + 1) / 3 := by rw [hF]
  have hl2 := Real.log_two_lt_d9
  have hl3 := log_three_lt
  rw [← hf]
  constructor
  · rw [← hsplit, hhead]
    rw [hF3] at htsum4
    linarith
  · exact tsum_nonneg hf0

/-- `K > -2/5`. -/
theorem Kconst_gt : -2 / 5 < Kconst := by
  obtain ⟨hz1, hz2⟩ := zeta2_bounds
  obtain ⟨hd1, hd2⟩ := neg_zetaDeriv2_lt
  have hl := log_two_pi_lt
  obtain ⟨y, hy⟩ : ∃ y, y = zetaDeriv2 / (2 * zeta2) := ⟨_, rfl⟩
  have hy1 : y * (2 * zeta2) = zetaDeriv2 := by
    rw [hy, div_mul_cancel₀ _ (by linarith)]
  have hy0 : y ≤ 0 := by
    rw [hy]
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
  have hy2 : -0.305 < y := by nlinarith
  unfold Kconst
  rw [← hy]
  linarith

private lemma combine {K S : ℝ} (h1 : -2 / 5 < K) (h2 : (0.294 : ℝ) ≤ S) :
    (0.038 : ℝ) < 16 / 25 * K + S := by
  norm_num at h1 h2 ⊢
  linarith

/-- **Lemma 15.8.** The right side of (15.9), `(16/25) K + ∑_{k ∣ 120} B_k`, exceeds `0.038`. -/
theorem lemma_15_8 : (0.038 : ℝ) < 16 / 25 * Kconst + sumB := by
  have h1 := Kconst_gt
  have h2 := sumB_ge
  generalize Kconst = K at h1 ⊢
  generalize sumB = S at h2 ⊢
  exact combine h1 h2

/-- The right side of (15.9) is positive. -/
theorem limit_pos : 0 < 16 / 25 * Kconst + sumB := by
  have h1 := Kconst_gt
  have h2 := sumB_ge
  generalize Kconst = K at h1 ⊢
  generalize sumB = S at h2 ⊢
  norm_num at h1 h2 ⊢
  linarith

end RationalBilliards.LShapeArith
