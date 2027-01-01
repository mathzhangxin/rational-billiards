/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec15_LShape.LShapeSums
import RationalBilliards.Sec15_LShape.LambertSeries
import Mathlib.NumberTheory.ModularForms.Discriminant

/-!
# Two real Lambert series, from the modular transformations of `E₂` and `η`

For `τ > 0`,
```
∑ σ₁(n) e^{-nτ}    = π²/(6τ²) - 1/(2τ) + 1/24 - (4π²/τ²) ∑ σ₁(n) e^{-4π²n/τ},
∑ σ₋₁(n) e^{-nτ}   = π²/(6τ) + (1/2) log(τ/2π) - τ/24 + ∑ σ₋₁(n) e^{-4π²n/τ}
```
(`lam_sig_one`, `lam_sig_neg_one`).  These are the transformation laws of `E₂` and of the
Dedekind eta function under `z ↦ -1/z`, which are in Mathlib; they give the asymptotics as
`τ ↓ 0` used in Lemma 15.7 of the paper at the rational point `h/k = 0/1`, and for the residue
class `d ≡ 0 (mod k)` in general.
-/

open Real Filter Topology UpperHalfPlane

namespace RationalBilliards.LShapeArith

/-- The real Lambert-type series `∑ a(n) e^{-n u}`. -/
noncomputable def lam (a : ℕ → ℝ) (u : ℝ) : ℝ := ∑' n : ℕ, a n * Real.exp (-(n * u))

lemma exp_neg_nat_mul (n : ℕ) (u : ℝ) : Real.exp (-(n * u)) = Real.exp (-u) ^ n := by
  rw [← Real.exp_natCast_mul]
  congr 1
  ring

lemma summable_lam {a : ℕ → ℝ} {k : ℕ} (ha : ∀ n, |a n| ≤ (n : ℝ) ^ k) {u : ℝ} (hu : 0 < u) :
    Summable fun n : ℕ => a n * Real.exp (-(n * u)) := by
  have hr0 : 0 < Real.exp (-u) := Real.exp_pos _
  have hr1 : Real.exp (-u) < 1 := by
    calc Real.exp (-u) < Real.exp 0 := Real.exp_lt_exp.2 (by linarith)
      _ = 1 := Real.exp_zero
  have hnorm : ‖Real.exp (-u)‖ < 1 := by rwa [Real.norm_eq_abs, abs_of_pos hr0]
  have h := summable_pow_mul_geometric_of_norm_lt_one k hnorm
  refine Summable.of_norm_bounded h fun n => ?_
  rw [exp_neg_nat_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (pow_pos hr0 n)]
  exact mul_le_mul_of_nonneg_right (ha n) (pow_pos hr0 n).le

/-- `0 ≤ σ_j(n) ≤ n²` for `j ≤ 1`. -/
lemma sig_le_sq {j : ℤ} (hj : j ≤ 1) (n : ℕ) : sig j n ≤ (n : ℝ) ^ 2 := by
  unfold sig
  calc ∑ d ∈ n.divisors, (d : ℝ) ^ j ≤ ∑ _d ∈ n.divisors, (n : ℝ) := by
        refine Finset.sum_le_sum fun d hd => ?_
        have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast Nat.pos_of_mem_divisors hd
        have hdn : (d : ℝ) ≤ n := by exact_mod_cast Nat.divisor_le hd
        calc (d : ℝ) ^ j ≤ (d : ℝ) ^ (1 : ℤ) := zpow_le_zpow_right₀ hd1 hj
          _ = d := zpow_one _
          _ ≤ n := hdn
    _ = n.divisors.card * (n : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (n : ℝ) * n := by
        refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
        exact_mod_cast Nat.card_divisors_le_self n
    _ = (n : ℝ) ^ 2 := by ring

lemma abs_sig_le_sq {j : ℤ} (hj : j ≤ 1) (n : ℕ) : |sig j n| ≤ (n : ℝ) ^ 2 := by
  rw [abs_of_nonneg (sig_nonneg j n)]
  exact sig_le_sq hj n

lemma sig_zero_right (j : ℤ) : sig j 0 = 0 := by simp [sig]

/-- The value of `E₂` on the imaginary axis. -/
lemma E2_I_mul {y : ℝ} (z : ℍ) (hz : (z : ℂ) = Complex.I * y) (hy : 0 < y) :
    EisensteinSeries.E2 z = 1 - 24 * ((lam (sig 1) (2 * π * y) : ℝ) : ℂ) := by
  rw [EisensteinSeries.E2_eq_tsum_cexp, hz]
  have hq : Complex.exp (2 * π * Complex.I * (Complex.I * y)) =
      ((Real.exp (-(2 * π * y)) : ℝ) : ℂ) := by
    rw [Complex.ofReal_exp]
    congr 1
    push_cast
    linear_combination (2 * (π : ℂ) * y) * Complex.I_sq
  rw [hq]
  congr 2
  rw [tsum_pnat_eq_tsum_succ (f := fun n : ℕ =>
    ((ArithmeticFunction.sigma 1 n : ℕ) : ℂ) * ((Real.exp (-(2 * π * y)) : ℝ) : ℂ) ^ n)]
  have hu : 0 < 2 * π * y := by positivity
  unfold lam
  rw [(summable_lam (abs_sig_le_sq le_rfl) hu).tsum_eq_zero_add, sig_zero_right, zero_mul,
    zero_add, Complex.ofReal_tsum]
  refine tsum_congr fun n => ?_
  have h1 : sig 1 (n + 1) = ((ArithmeticFunction.sigma 1 (n + 1) : ℕ) : ℝ) := by
    simp [sig, ArithmeticFunction.sigma_apply]
  rw [h1, exp_neg_nat_mul]
  push_cast
  ring

/-- **The Lambert series of `σ₁`** (the transformation of `E₂` under `z ↦ -1/z`). -/
theorem lam_sig_one {τ : ℝ} (hτ : 0 < τ) :
    lam (sig 1) τ = π ^ 2 / (6 * τ ^ 2) - 1 / (2 * τ) + 1 / 24 -
      4 * π ^ 2 / τ ^ 2 * lam (sig 1) (4 * π ^ 2 / τ) := by
  have hπ : 0 < π := Real.pi_pos
  obtain ⟨y, hy⟩ : ∃ y : ℝ, y = τ / (2 * π) := ⟨_, rfl⟩
  have hy0 : 0 < y := by rw [hy]; positivity
  have hyi : 0 < y⁻¹ := inv_pos.2 hy0
  let z : ℍ := ⟨Complex.I * y, by simpa using hy0⟩
  let z' : ℍ := ⟨Complex.I * (y⁻¹ : ℝ), by simpa using hy0⟩
  have hz : (z : ℂ) = Complex.I * y := rfl
  have hz' : (z' : ℂ) = Complex.I * (y⁻¹ : ℝ) := rfl
  have hyne : (y : ℂ) ≠ 0 := by exact_mod_cast hy0.ne'
  have hS : ModularGroup.S • z = z' := by
    apply UpperHalfPlane.ext
    rw [UpperHalfPlane.modular_S_smul]
    show (-(Complex.I * (y : ℂ)))⁻¹ = Complex.I * ((y⁻¹ : ℝ) : ℂ)
    push_cast
    rw [inv_eq_iff_eq_inv, mul_inv, Complex.inv_I, inv_inv]
    ring
  have hG := EisensteinSeries.G2_S_transform z
  rw [hS] at hG
  have hE : ∀ w : ℍ, EisensteinSeries.E2 w =
      (1 / (2 * riemannZeta 2)) * EisensteinSeries.G2 w := fun w => rfl
  have h1 := E2_I_mul z hz hy0
  have h2 := E2_I_mul z' hz' hyi
  rw [hE] at h1 h2
  have hζ : riemannZeta 2 = (π : ℂ) ^ 2 / 6 := riemannZeta_two
  have hπc : (π : ℂ) ≠ 0 := by exact_mod_cast hπ.ne'
  have hζne : (2 * riemannZeta 2 : ℂ) ≠ 0 := by
    rw [hζ]; positivity
  -- the relation between the two values
  have key : (1 - 24 * ((lam (sig 1) (2 * π * y) : ℝ) : ℂ)) =
      -((y : ℂ) ^ 2)⁻¹ * (1 - 24 * ((lam (sig 1) (2 * π * y⁻¹) : ℝ) : ℂ)) + 6 / (π * y) := by
    rw [← h1, ← h2, hG, hz]
    have hI2 : (Complex.I * (y : ℂ)) ^ 2 = -(y : ℂ) ^ 2 := by
      rw [mul_pow, Complex.I_sq]; ring
    rw [hI2, hζ]
    have hIne : Complex.I ≠ 0 := Complex.I_ne_zero
    field_simp
    ring
  have key' : (1 - 24 * lam (sig 1) (2 * π * y)) =
      -(y ^ 2)⁻¹ * (1 - 24 * lam (sig 1) (2 * π * y⁻¹)) + 6 / (π * y) := by
    exact_mod_cast key
  have e1 : 2 * π * y = τ := by rw [hy]; field_simp
  have e2 : 2 * π * y⁻¹ = 4 * π ^ 2 / τ := by rw [hy]; field_simp; ring
  rw [e1, e2] at key'
  have e3 : (y ^ 2)⁻¹ = 4 * π ^ 2 / τ ^ 2 := by rw [hy]; field_simp; norm_num
  have e4 : 6 / (π * y) = 12 / τ := by rw [hy]; field_simp; ring
  rw [e3, e4] at key'
  have hτne : τ ≠ 0 := hτ.ne'
  field_simp at key' ⊢
  linarith

/-! ### The Lambert series of `σ₋₁` and the eta function -/

lemma exp_neg_lt_one {u : ℝ} (hu : 0 < u) : Real.exp (-u) < 1 := by
  calc Real.exp (-u) < Real.exp 0 := Real.exp_lt_exp.2 (by linarith)
    _ = 1 := Real.exp_zero

/-- `∑_{d ≥ 1} log (1 - e^{-d u}) = -∑ σ₋₁(n) e^{-n u}`. -/
lemma tsum_log_one_sub {u : ℝ} (hu : 0 < u) :
    Summable (fun d : ℕ => Real.log (1 - Real.exp (-u) ^ (d + 1))) ∧
      ∑' d : ℕ, Real.log (1 - Real.exp (-u) ^ (d + 1)) = -lam (sig (-1)) u := by
  have hr0 : 0 < Real.exp (-u) := Real.exp_pos _
  have hr1 := exp_neg_lt_one hu
  have hz : ‖((Real.exp (-u) : ℝ) : ℂ)‖ < 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr0]; exact hr1
  have hg : ∀ d : ℕ, ‖(fun _ : ℕ => (1 : ℂ)) d‖ ≤ 1 := fun d => by simp
  have hc : ∀ w : ℕ, ‖(fun w : ℕ => ((w : ℂ))⁻¹) w‖ ≤ (w : ℝ) ^ 0 := by
    intro w
    rw [pow_zero, norm_inv, Complex.norm_natCast]
    rcases Nat.eq_zero_or_pos w with rfl | hw
    · simp
    · exact inv_le_one_of_one_le₀ (by exact_mod_cast hw)
  obtain ⟨hs1, hs2, heq⟩ := Lambert.tsum_conv hg hc hz
  -- the coefficients
  have hconv : ∀ n : ℕ, Lambert.conv (fun _ => (1 : ℂ)) (fun w : ℕ => ((w : ℂ))⁻¹) n =
      ((sig (-1) n : ℝ) : ℂ) := by
    intro n
    unfold Lambert.conv sig
    rw [Nat.sum_divisorsAntidiagonal' (fun _ w : ℕ => (1 : ℂ) * ((w : ℂ))⁻¹)]
    push_cast
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [one_mul, zpow_neg, zpow_one]
  -- the inner sums
  have hpsi : ∀ d : ℕ, Lambert.psi (fun w : ℕ => ((w : ℂ))⁻¹)
      (((Real.exp (-u) : ℝ) : ℂ) ^ (d + 1)) =
      -((Real.log (1 - Real.exp (-u) ^ (d + 1)) : ℝ) : ℂ) := by
    intro d
    have hy : ‖((Real.exp (-u) : ℝ) : ℂ) ^ (d + 1)‖ < 1 := by
      rw [norm_pow]
      exact pow_lt_one₀ (norm_nonneg _) hz (Nat.succ_ne_zero d)
    have h := (Complex.hasSum_taylorSeries_neg_log' hy).tsum_eq
    unfold Lambert.psi
    have h2 : ∀ w : ℕ, (((w + 1 : ℕ) : ℂ))⁻¹ * (((Real.exp (-u) : ℝ) : ℂ) ^ (d + 1)) ^ (w + 1) =
        (((Real.exp (-u) : ℝ) : ℂ) ^ (d + 1)) ^ (w + 1) / ((w : ℂ) + 1) := fun w => by
      push_cast
      rw [div_eq_inv_mul]
    rw [tsum_congr h2, h]
    have hpos : 0 ≤ 1 - Real.exp (-u) ^ (d + 1) := by
      have : Real.exp (-u) ^ (d + 1) < 1 := pow_lt_one₀ hr0.le hr1 (Nat.succ_ne_zero d)
      linarith
    rw [Complex.ofReal_log hpos]
    push_cast
    rfl
  have hs2' : Summable fun d : ℕ => ((Real.log (1 - Real.exp (-u) ^ (d + 1)) : ℝ) : ℂ) := by
    have : Summable fun d : ℕ => -((Real.log (1 - Real.exp (-u) ^ (d + 1)) : ℝ) : ℂ) := by
      refine hs2.congr fun d => ?_
      rw [one_mul, hpsi d]
    simpa using this.neg
  have hsr : Summable fun d : ℕ => Real.log (1 - Real.exp (-u) ^ (d + 1)) :=
    Complex.summable_ofReal.1 hs2'
  refine ⟨hsr, ?_⟩
  have h3 : ((lam (sig (-1)) u : ℝ) : ℂ) =
      -((∑' d : ℕ, Real.log (1 - Real.exp (-u) ^ (d + 1)) : ℝ) : ℂ) := by
    unfold lam
    rw [Complex.ofReal_tsum, Complex.ofReal_tsum, ← tsum_neg]
    have e1 : ∀ n : ℕ, ((sig (-1) n * Real.exp (-(n * u)) : ℝ) : ℂ) =
        Lambert.conv (fun _ => (1 : ℂ)) (fun w : ℕ => ((w : ℂ))⁻¹) n *
          ((Real.exp (-u) : ℝ) : ℂ) ^ n := fun n => by
      rw [hconv, exp_neg_nat_mul]; push_cast; ring
    rw [tsum_congr e1, heq]
    refine tsum_congr fun d => ?_
    rw [one_mul, hpsi d]
  have h4 : lam (sig (-1)) u = -∑' d : ℕ, Real.log (1 - Real.exp (-u) ^ (d + 1)) := by
    exact_mod_cast h3
  rw [h4, neg_neg]

/-- The value of the Dedekind eta function on the imaginary axis. -/
lemma eta_I_mul {y : ℝ} (hy : 0 < y) :
    ModularForm.eta (Complex.I * y) =
      ((Real.exp (-(2 * π * y) / 24 - lam (sig (-1)) (2 * π * y)) : ℝ) : ℂ) := by
  have hu : 0 < 2 * π * y := by positivity
  obtain ⟨u, hudef⟩ : ∃ u : ℝ, u = 2 * π * y := ⟨_, rfl⟩
  rw [← hudef] at hu ⊢
  have hr0 : 0 < Real.exp (-u) := Real.exp_pos _
  have hr1 := exp_neg_lt_one hu
  obtain ⟨hsr, hsum⟩ := tsum_log_one_sub hu
  unfold ModularForm.eta
  have hq : Function.Periodic.qParam 24 (Complex.I * y) = ((Real.exp (-u / 24) : ℝ) : ℂ) := by
    unfold Function.Periodic.qParam
    rw [Complex.ofReal_exp]
    congr 1
    rw [hudef]
    push_cast
    linear_combination (2 * (π : ℂ) * y / 24) * Complex.I_sq
  have hfac : ∀ n : ℕ, (1 - ModularForm.eta_q n (Complex.I * y)) =
      ((1 - Real.exp (-u) ^ (n + 1) : ℝ) : ℂ) := by
    intro n
    rw [ModularForm.eta_q_eq_cexp]
    have : Complex.exp (2 * π * Complex.I * (n + 1) * (Complex.I * y)) =
        ((Real.exp (-u) ^ (n + 1) : ℝ) : ℂ) := by
      rw [← exp_neg_nat_mul, Complex.ofReal_exp]
      congr 1
      rw [hudef]
      push_cast
      linear_combination (2 * (π : ℂ) * y * (n + 1)) * Complex.I_sq
    rw [this]
    push_cast
    rfl
  have hne : ∀ n : ℕ, ((1 - Real.exp (-u) ^ (n + 1) : ℝ) : ℂ) ≠ 0 := by
    intro n
    have : Real.exp (-u) ^ (n + 1) < 1 := pow_lt_one₀ hr0.le hr1 (Nat.succ_ne_zero n)
    have h0 : (1 - Real.exp (-u) ^ (n + 1)) ≠ 0 := ne_of_gt (by linarith)
    exact_mod_cast h0
  have hlog : ∀ n : ℕ, Complex.log ((1 - Real.exp (-u) ^ (n + 1) : ℝ) : ℂ) =
      ((Real.log (1 - Real.exp (-u) ^ (n + 1)) : ℝ) : ℂ) := by
    intro n
    have : Real.exp (-u) ^ (n + 1) < 1 := pow_lt_one₀ hr0.le hr1 (Nat.succ_ne_zero n)
    rw [Complex.ofReal_log (by linarith)]
  have hprod : ∏' n : ℕ, (1 - ModularForm.eta_q n (Complex.I * y)) =
      ((Real.exp (-lam (sig (-1)) u) : ℝ) : ℂ) := by
    rw [tprod_congr hfac, ← Complex.cexp_tsum_eq_tprod hne]
    · rw [tsum_congr hlog, ← Complex.ofReal_tsum, hsum, Complex.ofReal_exp]
    · exact (Complex.summable_ofReal.2 hsr).congr fun n => (hlog n).symm
  rw [hq, hprod, ← Complex.ofReal_mul, ← Real.exp_add]
  congr 2

lemma sq_csqrt (w : ℂ) : Complex.sqrt w ^ 2 = w := by
  have := Complex.cpow_nat_inv_pow w (n := 2) two_ne_zero
  simp [Complex.sqrt]

/-- **The Lambert series of `σ₋₁`** (the transformation of `η` under `z ↦ -1/z`). -/
theorem lam_sig_neg_one {τ : ℝ} (hτ : 0 < τ) :
    lam (sig (-1)) τ = π ^ 2 / (6 * τ) + Real.log (τ / (2 * π)) / 2 - τ / 24 +
      lam (sig (-1)) (4 * π ^ 2 / τ) := by
  have hπ : 0 < π := Real.pi_pos
  obtain ⟨y, hy⟩ : ∃ y : ℝ, y = τ / (2 * π) := ⟨_, rfl⟩
  have hy0 : 0 < y := by rw [hy]; positivity
  have hyi : 0 < y⁻¹ := inv_pos.2 hy0
  have hyne : (y : ℂ) ≠ 0 := by exact_mod_cast hy0.ne'
  have hmem : Complex.I * (y : ℂ) ∈ upperHalfPlaneSet := by
    show 0 < (Complex.I * (y : ℂ)).im
    simpa using hy0
  have h := ModularForm.eta_comp_eq_csqrt_I_inv hmem
  have harg : -1 / (Complex.I * (y : ℂ)) = Complex.I * ((y⁻¹ : ℝ) : ℂ) := by
    push_cast
    rw [div_eq_mul_inv, mul_inv, Complex.inv_I]
    ring
  have h' : ModularForm.eta (Complex.I * ((y⁻¹ : ℝ) : ℂ)) =
      (Complex.sqrt Complex.I)⁻¹ * (Complex.sqrt (Complex.I * y) * ModularForm.eta (Complex.I * y)) := by
    rw [← harg]
    exact h
  have hsq : ModularForm.eta (Complex.I * ((y⁻¹ : ℝ) : ℂ)) ^ 2 =
      (y : ℂ) * ModularForm.eta (Complex.I * y) ^ 2 := by
    rw [h', mul_pow, mul_pow, inv_pow, sq_csqrt, sq_csqrt]
    have hI : Complex.I ≠ 0 := Complex.I_ne_zero
    field_simp
  rw [eta_I_mul hy0, eta_I_mul hyi] at hsq
  have hsq' : Real.exp (-(2 * π * y⁻¹) / 24 - lam (sig (-1)) (2 * π * y⁻¹)) ^ 2 =
      y * Real.exp (-(2 * π * y) / 24 - lam (sig (-1)) (2 * π * y)) ^ 2 := by
    exact_mod_cast hsq
  have hlog := congrArg Real.log hsq'
  rw [Real.log_mul hy0.ne' (pow_ne_zero _ (Real.exp_pos _).ne'), Real.log_pow, Real.log_pow,
    Real.log_exp, Real.log_exp] at hlog
  have e1 : 2 * π * y = τ := by rw [hy]; field_simp
  have e2 : 2 * π * y⁻¹ = 4 * π ^ 2 / τ := by rw [hy]; field_simp; ring
  rw [e1, e2, hy] at hlog
  have e3 : -(4 * π ^ 2 / τ) / 24 = -(π ^ 2 / (6 * τ)) := by field_simp; ring
  rw [e3] at hlog
  push_cast at hlog
  linarith

end RationalBilliards.LShapeArith
