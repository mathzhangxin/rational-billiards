/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
import Mathlib.Analysis.Matrix.MeasurableSpace
import Mathlib.Dynamics.Ergodic.Ergodic
import Mathlib.MeasureTheory.Function.L1Space.Integrable

/-!
# The multiplicative ergodic theorem of [Ru79], as a statement (no axiom)

`Ruelle79.METStatement`: Theorems (1.6) and (3.1), with §2 and §(3.2), of D. Ruelle, *Ergodic
theory of differentiable dynamical systems*, Publ. IHÉS 50 (1979) 27–58, for invertible cocycles;
it is proved in `Lyapunov/MultiplicativeErgodic.lean` (`Sat19Met.met`). For a cocycle preserving a
nondegenerate form,
Oseledets summands of exponents that are not opposite are orthogonal (`METData.form_eq_zero`), and
every exponent has its opposite (`METData.exists_partner`).
-/

open MeasureTheory Filter Topology Matrix

noncomputable section

namespace Ruelle79

variable {Ω : Type*} {m : ℕ}

/-- `T_x^n = T(τ^{n-1}x) ⋯ T(τx) T(x)` ([Ru79], Theorem 1.6 and Theorem 3.1). -/
def iter (τ : Ω → Ω) (T : Ω → Matrix (Fin m) (Fin m) ℝ) : ℕ → Ω → Matrix (Fin m) (Fin m) ℝ
  | 0, _ => 1
  | n + 1, x => T (τ^[n] x) * iter τ T n x

/-- `T_x^{-n} = T^{-1}(τ^{-n}x) ⋯ T^{-1}(τ^{-2}x) T^{-1}(τ^{-1}x)` ([Ru79], Theorem 3.1). -/
def iterInv (τ : Ω ≃ Ω) (T : Ω → Matrix (Fin m) (Fin m) ℝ) :
    ℕ → Ω → Matrix (Fin m) (Fin m) ℝ
  | 0, _ => 1
  | n + 1, x => (T (τ.symm^[n + 1] x))⁻¹ * iterInv τ T n x

/-- `T_x^k` for `k ∈ ℤ`: `iter` for `k ≥ 0`, `iterInv` for `k < 0` ([Ru79], Theorem 3.1). -/
def iterZ (τ : Ω ≃ Ω) (T : Ω → Matrix (Fin m) (Fin m) ℝ) : ℤ → Ω → Matrix (Fin m) (Fin m) ℝ
  | Int.ofNat n, x => iter τ T n x
  | Int.negSucc n, x => iterInv τ T (n + 1) x

/-- The Euclidean norm of a vector of `ℝ^m`. -/
noncomputable def eucl (v : Fin m → ℝ) : ℝ := Real.sqrt (v ⬝ᵥ v)

/-- `log⁺` of the entry-sum norm of a matrix: `max(0, log ‖M‖) = log (max 1 ‖M‖)`. -/
noncomputable def logPlusNorm (M : Matrix (Fin m) (Fin m) ℝ) : ℝ :=
  Real.log (max 1 (∑ i, ∑ j, |M i j|))

/-- `(Aᵀ A)^{1/2n}` ([Ru79], Theorem 1.6 a)), by the functional calculus of the symmetric
positive semidefinite matrix `Aᵀ A = Aᴴ A` (over `ℝ`, `ᴴ = ᵀ`). -/
noncomputable def gramRoot (A : Matrix (Fin m) (Fin m) ℝ) (n : ℕ) : Matrix (Fin m) (Fin m) ℝ :=
  (isHermitian_conjTranspose_mul_self A).cfc (fun t => t ^ ((2 * (n : ℝ))⁻¹))

/-- The fields are the statements of the source: exponents, filtration, Oseledets spaces and their
measurability. Indices of exponents start at `0` (Ruelle: `1, …, s`). -/
structure METData [MeasurableSpace Ω] (ρ : Measure Ω) (τ : Ω ≃ᵐ Ω)
    (T : Ω → Matrix (Fin m) (Fin m) ℝ) where
  /-- Thm 3.1: "There is then `Δ ⊂ M` such that `τΔ = Δ`, `ρ(Δ) = 1`". -/
  Δ : Set Ω
  null_compl : ρ Δᶜ = 0
  image_eq : τ '' Δ = Δ
  /-- the number `s = s(x)` of exponents -/
  s : Ω → ℕ
  /-- the exponents `λ_x^{(r)}` (finite: (3.2) "the `λ_x^{(r)}` are all finite") -/
  lam : Ω → ℕ → ℝ
  /-- the splitting `W_x^{(r)}` of Thm 3.1 -/
  W : Ω → ℕ → Submodule ℝ (Fin m → ℝ)
  /-- the projections onto the summands of the splitting (its measurability) -/
  P : ℕ → Ω → Matrix (Fin m) (Fin m) ℝ
  /-- the limit `Λ_x` of Thm 1.6 a) -/
  Λ : Ω → Matrix (Fin m) (Fin m) ℝ
  /-- Thm 1.6 b), Thm 3.1: `λ_x^{(1)} < … < λ_x^{(s)}`. -/
  lam_strictMono : ∀ x ∈ Δ, ∀ r r', r < r' → r' < s x → lam x r < lam x r'
  /-- Thm 1.6 a): `lim_{n→∞} (T_x^{n*} T_x^n)^{1/2n} = Λ_x` exists. -/
  tendsto_Λ : ∀ x ∈ Δ, Tendsto (fun n => gramRoot (iter τ T n x) n) atTop (𝓝 (Λ x))
  /-- Thm 1.6 b): "`exp λ_x^{(1)} < … < exp λ_x^{(s)}` the eigenvalues of `Λ_x`". -/
  hasEigenvalue_iff : ∀ x ∈ Δ, ∀ t : ℝ, Module.End.HasEigenvalue (Matrix.toLin' (Λ x)) t ↔
    ∃ r < s x, t = Real.exp (lam x r)
  /-- Thm 1.6 b) `m_x^{(r)} = dim U_x^{(r)}` and (3.2) `m_x^{(r)} = dim W_x^{(r)}`. -/
  finrank_eigenspace : ∀ x ∈ Δ, ∀ r < s x,
    Module.finrank ℝ (Module.End.eigenspace (Matrix.toLin' (Λ x)) (Real.exp (lam x r))) =
      Module.finrank ℝ (W x r)
  /-- Thm 1.6 b): `lim (1/n) log ‖T_x^n u‖ = λ_x^{(r)}` for `u ∈ V_x^{(r)} \ V_x^{(r-1)}`,
  `V_x^{(r)} = U_x^{(1)} + ⋯ + U_x^{(r)}`. -/
  fwd_rate : ∀ x ∈ Δ, ∀ r < s x, ∀ u : Fin m → ℝ,
    u ∈ (⨆ (r' : ℕ) (_ : r' ≤ r),
      Module.End.eigenspace (Matrix.toLin' (Λ x)) (Real.exp (lam x r'))) →
    u ∉ (⨆ (r' : ℕ) (_ : r' < r),
      Module.End.eigenspace (Matrix.toLin' (Λ x)) (Real.exp (lam x r'))) →
    Tendsto (fun n : ℕ => Real.log (eucl (iter τ T n x *ᵥ u)) / n) atTop (𝓝 (lam x r))
  /-- Thm 1.6 b), §2: the spectrum is `τ`-invariant. -/
  inv_s : ∀ x ∈ Δ, s (τ x) = s x
  inv_lam : ∀ x ∈ Δ, ∀ r < s x, lam (τ x) r = lam x r
  /-- Thm 3.1: a splitting `W_x^{(1)} ⊕ ⋯ ⊕ W_x^{(s)}` of `ℝ^m`. -/
  indep : ∀ x ∈ Δ, iSupIndep (W x)
  iSup_eq_top : ∀ x ∈ Δ, ⨆ r, W x r = ⊤
  W_eq_bot : ∀ x ∈ Δ, ∀ r, s x ≤ r → W x r = ⊥
  /-- Thm 3.1: the splitting is measurable (its projections are). -/
  aemeasurable_P : ∀ r, AEMeasurable (P r) ρ
  P_idem : ∀ x ∈ Δ, ∀ r, P r x * P r x = P r x
  range_P : ∀ x ∈ Δ, ∀ r, LinearMap.range (Matrix.toLin' (P r x)) = W x r
  ker_P : ∀ x ∈ Δ, ∀ r r', r' ≠ r → W x r' ≤ LinearMap.ker (Matrix.toLin' (P r x))
  /-- Thm 3.1: `lim_{k→±∞} (1/k) log ‖T_x^k u‖ = λ_x^{(r)}` if `0 ≠ u ∈ W_x^{(r)}`. -/
  rate_atTop : ∀ x ∈ Δ, ∀ r, ∀ u ∈ W x r, u ≠ 0 → Tendsto
    (fun k : ℤ => Real.log (eucl (iterZ τ.toEquiv T k x *ᵥ u)) / k) atTop (𝓝 (lam x r))
  rate_atBot : ∀ x ∈ Δ, ∀ r, ∀ u ∈ W x r, u ≠ 0 → Tendsto
    (fun k : ℤ => Real.log (eucl (iterZ τ.toEquiv T k x *ᵥ u)) / k) atBot (𝓝 (lam x r))
  /-- (3.2): `T(x) W_x^{(r)} = W_{τx}^{(r)}`. -/
  map_W : ∀ x ∈ Δ, ∀ r, (W x r).map (Matrix.toLin' (T x)) = W (τ x) r
  /-- §2: "If `ρ` is `τ`-ergodic, the spectrum is almost everywhere constant." -/
  ergodic_const : Ergodic τ ρ → ∃ (s₀ : ℕ) (lam₀ : ℕ → ℝ) (m₀ : ℕ → ℕ), ∀ᵐ x ∂ρ,
    s x = s₀ ∧ ∀ r < s₀, lam x r = lam₀ r ∧ Module.finrank ℝ (W x r) = m₀ r

/-- **[Ru79] Theorems 1.6 and 3.1 (with §2 and §3.2), invertible case.** -/
def METStatement : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (ρ : Measure Ω) [IsProbabilityMeasure ρ] (τ : Ω ≃ᵐ Ω),
    MeasurePreserving τ ρ ρ → ∀ (m : ℕ) (T : Ω → Matrix (Fin m) (Fin m) ℝ), Measurable T →
    (∀ x, IsUnit (T x).det) → Integrable (fun x => logPlusNorm (T x)) ρ →
    Integrable (fun x => logPlusNorm (T x)⁻¹) ρ → Nonempty (METData ρ τ T)

/-! ### Consequences -/

/-- The bilinear form `uᵀ J v`. -/
def form (J : Matrix (Fin m) (Fin m) ℝ) (u v : Fin m → ℝ) : ℝ := u ⬝ᵥ (J *ᵥ v)

lemma form_add_left (J : Matrix (Fin m) (Fin m) ℝ) (u u' v : Fin m → ℝ) :
    form J (u + u') v = form J u v + form J u' v := by
  simp only [form, add_dotProduct]

lemma form_add_right (J : Matrix (Fin m) (Fin m) ℝ) (u v v' : Fin m → ℝ) :
    form J u (v + v') = form J u v + form J u v' := by
  simp only [form, mulVec_add, dotProduct_add]

lemma form_smul_left (J : Matrix (Fin m) (Fin m) ℝ) (c : ℝ) (u v : Fin m → ℝ) :
    form J (c • u) v = c • form J u v := by
  simp only [form, smul_dotProduct]

lemma form_smul_right (J : Matrix (Fin m) (Fin m) ℝ) (c : ℝ) (u v : Fin m → ℝ) :
    form J u (c • v) = c • form J u v := by
  simp only [form, mulVec_smul, dotProduct_smul]

lemma form_zero_left (J : Matrix (Fin m) (Fin m) ℝ) (v : Fin m → ℝ) : form J 0 v = 0 := by
  simp [form]

lemma form_zero_right (J : Matrix (Fin m) (Fin m) ℝ) (u : Fin m → ℝ) : form J u 0 = 0 := by
  simp [form]

lemma form_mulVec (J A : Matrix (Fin m) (Fin m) ℝ) (u v : Fin m → ℝ) :
    form J (A *ᵥ u) (A *ᵥ v) = form (Aᵀ * J * A) u v := by
  unfold form
  calc (A *ᵥ u) ⬝ᵥ (J *ᵥ (A *ᵥ v)) = (u ᵥ* Aᵀ) ⬝ᵥ ((J * A) *ᵥ v) := by
        rw [vecMul_transpose, mulVec_mulVec]
    _ = ((u ᵥ* Aᵀ) ᵥ* (J * A)) ⬝ᵥ v := dotProduct_mulVec _ _ _
    _ = (u ᵥ* (Aᵀ * J * A)) ⬝ᵥ v := by rw [vecMul_vecMul, Matrix.mul_assoc]
    _ = u ⬝ᵥ ((Aᵀ * J * A) *ᵥ v) := (dotProduct_mulVec _ _ _).symm

lemma eucl_nonneg (v : Fin m → ℝ) : 0 ≤ eucl v := Real.sqrt_nonneg _

lemma abs_le_eucl (v : Fin m → ℝ) (i : Fin m) : |v i| ≤ eucl v := by
  refine Real.abs_le_sqrt ?_
  rw [sq]
  exact Finset.single_le_sum (f := fun j => v j * v j) (fun j _ => mul_self_nonneg _)
    (Finset.mem_univ i)

lemma abs_form_le (J : Matrix (Fin m) (Fin m) ℝ) (a b : Fin m → ℝ) :
    |form J a b| ≤ (∑ i, ∑ j, |J i j|) * eucl a * eucl b := by
  unfold form
  simp only [dotProduct, mulVec]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [abs_mul, Finset.sum_mul, Finset.sum_mul]
  calc |a i| * |∑ j, J i j * b j| ≤ |a i| * ∑ j, |J i j * b j| :=
        mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (abs_nonneg _)
    _ = ∑ j, |J i j| * (|a i| * |b j|) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_; rw [abs_mul]; ring
    _ ≤ ∑ j, |J i j| * eucl a * eucl b := Finset.sum_le_sum fun j _ => by
        have h := mul_le_mul (abs_le_eucl a i) (abs_le_eucl b j) (abs_nonneg _) (eucl_nonneg a)
        have h' := mul_le_mul_of_nonneg_left h (abs_nonneg (J i j))
        linarith

lemma iter_symp (τ : Ω → Ω) (T : Ω → Matrix (Fin m) (Fin m) ℝ) (J : Matrix (Fin m) (Fin m) ℝ)
    (hJ : ∀ x, (T x)ᵀ * J * T x = J) : ∀ n x, (iter τ T n x)ᵀ * J * iter τ T n x = J
  | 0, x => by simp [iter]
  | n + 1, x => by
    simp only [iter, transpose_mul]
    rw [show (iter τ T n x)ᵀ * (T (τ^[n] x))ᵀ * J * (T (τ^[n] x) * iter τ T n x) =
      (iter τ T n x)ᵀ * ((T (τ^[n] x))ᵀ * J * T (τ^[n] x)) * iter τ T n x by
        simp only [Matrix.mul_assoc]]
    rw [hJ, iter_symp τ T J hJ n x]

lemma inv_symp (A J : Matrix (Fin m) (Fin m) ℝ) (hA : IsUnit A.det) (h : Aᵀ * J * A = J) :
    (A⁻¹)ᵀ * J * A⁻¹ = J := by
  calc (A⁻¹)ᵀ * J * A⁻¹ = (A⁻¹)ᵀ * (Aᵀ * J * A) * A⁻¹ := by rw [h]
    _ = (A * A⁻¹)ᵀ * J * (A * A⁻¹) := by rw [transpose_mul]; simp only [Matrix.mul_assoc]
    _ = J := by rw [mul_nonsing_inv _ hA]; simp

lemma iterInv_symp (τ : Ω ≃ Ω) (T : Ω → Matrix (Fin m) (Fin m) ℝ)
    (J : Matrix (Fin m) (Fin m) ℝ) (hdet : ∀ x, IsUnit (T x).det)
    (hJ : ∀ x, (T x)ᵀ * J * T x = J) : ∀ n x, (iterInv τ T n x)ᵀ * J * iterInv τ T n x = J
  | 0, x => by simp [iterInv]
  | n + 1, x => by
    simp only [iterInv, transpose_mul]
    set B := (T (τ.symm^[n + 1] x))⁻¹
    rw [show (iterInv τ T n x)ᵀ * Bᵀ * J * (B * iterInv τ T n x) =
      (iterInv τ T n x)ᵀ * (Bᵀ * J * B) * iterInv τ T n x by simp only [Matrix.mul_assoc]]
    rw [inv_symp _ _ (hdet _) (hJ _), iterInv_symp τ T J hdet hJ n x]

lemma iterZ_symp (τ : Ω ≃ Ω) (T : Ω → Matrix (Fin m) (Fin m) ℝ)
    (J : Matrix (Fin m) (Fin m) ℝ) (hdet : ∀ x, IsUnit (T x).det)
    (hJ : ∀ x, (T x)ᵀ * J * T x = J) : ∀ k x, (iterZ τ T k x)ᵀ * J * iterZ τ T k x = J
  | Int.ofNat n, x => iter_symp τ T J hJ n x
  | Int.negSucc n, x => iterInv_symp τ T J hdet hJ (n + 1) x

private lemma tendsto_div_succ (c : ℝ) :
    Tendsto (fun n : ℕ => c / ((n : ℝ) + 1)) atTop (𝓝 0) := by
  have h := tendsto_one_div_add_atTop_nhds_zero_nat.const_mul c
  rw [mul_zero] at h
  exact h.congr fun n => mul_one_div _ _

/-- If `|c| ≤ C a_n b_n` and `a_n`, `b_n` grow at exponential rates with negative sum, `c = 0`. -/
private lemma eq_zero_of_rates {C c α β : ℝ} {a b : ℕ → ℝ} (hbd : ∀ n, |c| ≤ C * a n * b n)
    (hα : Tendsto (fun n : ℕ => Real.log (a n) / ((n : ℝ) + 1)) atTop (𝓝 α))
    (hβ : Tendsto (fun n : ℕ => Real.log (b n) / ((n : ℝ) + 1)) atTop (𝓝 β))
    (hneg : α + β < 0) : c = 0 := by
  by_contra hc
  have hcpos : 0 < |c| := abs_pos.2 hc
  have key : ∀ n : ℕ, Real.log |c| / ((n : ℝ) + 1) ≤ Real.log C / ((n : ℝ) + 1) +
      Real.log (a n) / ((n : ℝ) + 1) + Real.log (b n) / ((n : ℝ) + 1) := by
    intro n
    have hp : 0 < C * a n * b n := hcpos.trans_le (hbd n)
    have hC0 : C ≠ 0 := by rintro rfl; simp at hp
    have ha0 : a n ≠ 0 := by intro h; rw [h] at hp; simp at hp
    have hb0 : b n ≠ 0 := by intro h; rw [h] at hp; simp at hp
    have hl : Real.log |c| ≤ Real.log C + Real.log (a n) + Real.log (b n) := by
      rw [← Real.log_mul hC0 ha0, ← Real.log_mul (mul_ne_zero hC0 ha0) hb0]
      exact Real.log_le_log hcpos (hbd n)
    have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    rw [← add_div, ← add_div]
    exact div_le_div_of_nonneg_right hl hn.le
  have hsum := ((tendsto_div_succ (Real.log C)).add hα).add hβ
  have h := le_of_tendsto_of_tendsto' (tendsto_div_succ (Real.log |c|)) hsum key
  linarith

variable [MeasurableSpace Ω] {ρ : Measure Ω} {τ : Ω ≃ᵐ Ω} {T : Ω → Matrix (Fin m) (Fin m) ℝ}

namespace METData

/-- Forward rate along `n + 1 → ∞` (Thm 3.1, `k → +∞`). -/
lemma rate_succ (D : METData ρ τ T) {x : Ω} (hx : x ∈ D.Δ) {r : ℕ} {u : Fin m → ℝ}
    (hu : u ∈ D.W x r) (hu0 : u ≠ 0) :
    Tendsto (fun n : ℕ => Real.log (eucl (iterZ τ.toEquiv T ((n : ℤ) + 1) x *ᵥ u)) /
      ((n : ℝ) + 1)) atTop (𝓝 (D.lam x r)) := by
  have hφ : Tendsto (fun n : ℕ => (n : ℤ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
  refine ((D.rate_atTop x hx r u hu hu0).comp hφ).congr fun n => ?_
  simp only [Function.comp_apply, Int.cast_add, Int.cast_natCast, Int.cast_one]

/-- Backward rate (Thm 3.1, `k → -∞`): `(1/n) log ‖T_x^{-n} u‖ → -λ_x^{(r)}`. -/
lemma rate_neg_succ (D : METData ρ τ T) {x : Ω} (hx : x ∈ D.Δ) {r : ℕ} {u : Fin m → ℝ}
    (hu : u ∈ D.W x r) (hu0 : u ≠ 0) :
    Tendsto (fun n : ℕ => Real.log (eucl (iterZ τ.toEquiv T (-((n : ℤ) + 1)) x *ᵥ u)) /
      ((n : ℝ) + 1)) atTop (𝓝 (-D.lam x r)) := by
  have hφ : Tendsto (fun n : ℕ => -((n : ℤ) + 1)) atTop atBot :=
    tendsto_neg_atTop_atBot.comp (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
  refine ((D.rate_atBot x hx r u hu hu0).comp hφ).neg.congr fun n => ?_
  simp only [Function.comp_apply, Int.cast_neg, Int.cast_add, Int.cast_natCast, Int.cast_one,
    div_neg, neg_neg]

/-- **Oseledets summands of non-opposite exponents are `J`-orthogonal** for a cocycle preserving
`J` (`Tᵀ J T = J`): if `u ∈ W_x^{(r)}`, `v ∈ W_x^{(r')}` and `λ^{(r)} + λ^{(r')} ≠ 0`, then
`uᵀ J v = 0`. The pairing is invariant along the orbit and bounded by `‖T^k u‖ ‖T^k v‖`, which
tends to `0` as `k → +∞` (if `λ + λ' < 0`) or `k → -∞` (if `λ + λ' > 0`). -/
theorem form_eq_zero (D : METData ρ τ T) (hdet : ∀ x, IsUnit (T x).det)
    (J : Matrix (Fin m) (Fin m) ℝ) (hJ : ∀ x, (T x)ᵀ * J * T x = J) {x : Ω} (hx : x ∈ D.Δ)
    {r r' : ℕ} {u v : Fin m → ℝ} (hu : u ∈ D.W x r) (hv : v ∈ D.W x r')
    (hne : D.lam x r + D.lam x r' ≠ 0) : form J u v = 0 := by
  by_cases hu0 : u = 0
  · rw [hu0, form_zero_left]
  by_cases hv0 : v = 0
  · rw [hv0, form_zero_right]
  have hbd : ∀ k : ℤ, |form J u v| ≤ (∑ i, ∑ j, |J i j|) *
      eucl (iterZ τ.toEquiv T k x *ᵥ u) * eucl (iterZ τ.toEquiv T k x *ᵥ v) := fun k => by
    have h := form_mulVec J (iterZ τ.toEquiv T k x) u v
    rw [iterZ_symp τ.toEquiv T J hdet hJ k x] at h
    rw [← h]
    exact abs_form_le _ _ _
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact eq_zero_of_rates (fun n => hbd ((n : ℤ) + 1)) (D.rate_succ hx hu hu0)
      (D.rate_succ hx hv hv0) hlt
  · exact eq_zero_of_rates (fun n => hbd (-((n : ℤ) + 1))) (D.rate_neg_succ hx hu hu0)
      (D.rate_neg_succ hx hv hv0) (by linarith)

lemma lam_injOn (D : METData ρ τ T) {x : Ω} (hx : x ∈ D.Δ) {j k : ℕ} (hj : j < D.s x)
    (hk : k < D.s x) (h : D.lam x j = D.lam x k) : j = k := by
  rcases lt_trichotomy j k with h1 | h1 | h1
  · have := D.lam_strictMono x hx j k h1 hk; linarith
  · exact h1
  · have := D.lam_strictMono x hx k j h1 hj; linarith

private lemma eq_zero_of_form {J : Matrix (Fin m) (Fin m) ℝ} (hJ : IsUnit J.det)
    {u : Fin m → ℝ} (h : ∀ w, form J u w = 0) : u = 0 := by
  have := h (J⁻¹ *ᵥ u)
  rw [form, mulVec_mulVec, mul_nonsing_inv _ hJ, one_mulVec] at this
  exact dotProduct_self_eq_zero.1 this

private lemma eq_zero_of_forall_W (D : METData ρ τ T) {x : Ω} (hx : x ∈ D.Δ)
    {J : Matrix (Fin m) (Fin m) ℝ} (hJ : IsUnit J.det) (u : Fin m → ℝ)
    (h : ∀ j, ∀ w ∈ D.W x j, form J u w = 0) : u = 0 := by
  refine eq_zero_of_form hJ fun w => ?_
  have hw : w ∈ ⨆ j, D.W x j := by rw [D.iSup_eq_top x hx]; trivial
  exact Submodule.iSup_induction _ (motive := fun w => form J u w = 0) hw h (form_zero_right J u)
    fun a b ha hb => by rw [form_add_right, ha, hb, add_zero]

/-- **Partner exponents**: for a cocycle preserving a nondegenerate `J`, every exponent
`λ_x^{(r)}` has an opposite `λ_x^{(r')} = -λ_x^{(r)}`, and `dim W_x^{(r)} ≤ dim W_x^{(r')}`
(`u ↦ uᵀ J ·` embeds `W_x^{(r)}` into the dual of `W_x^{(r')}`). -/
theorem exists_partner (D : METData ρ τ T) (hdet : ∀ x, IsUnit (T x).det)
    (J : Matrix (Fin m) (Fin m) ℝ) (hJdet : IsUnit J.det) (hJ : ∀ x, (T x)ᵀ * J * T x = J)
    {x : Ω} (hx : x ∈ D.Δ) {r : ℕ} (hr : r < D.s x) :
    ∃ r' < D.s x, D.lam x r' = -D.lam x r ∧
      Module.finrank ℝ (D.W x r) ≤ Module.finrank ℝ (D.W x r') := by
  have hvan : ∀ u ∈ D.W x r, ∀ j, (j < D.s x → D.lam x j ≠ -D.lam x r) →
      ∀ w ∈ D.W x j, form J u w = 0 := by
    intro u hu j hj w hw
    by_cases hjs : j < D.s x
    · exact D.form_eq_zero hdet J hJ hx hu hw fun h => hj hjs (by linarith)
    · rw [D.W_eq_bot x hx j (not_lt.1 hjs)] at hw
      rw [(Submodule.mem_bot ℝ).1 hw, form_zero_right]
  have hne : D.W x r ≠ ⊥ := by
    have hev : Module.End.HasEigenvalue (Matrix.toLin' (D.Λ x)) (Real.exp (D.lam x r)) :=
      (D.hasEigenvalue_iff x hx _).2 ⟨r, hr, rfl⟩
    rw [Module.End.hasEigenvalue_iff] at hev
    intro hbot
    have h1 := D.finrank_eigenspace x hx r hr
    rw [hbot, finrank_bot] at h1
    exact hev (Submodule.finrank_eq_zero.1 h1)
  obtain ⟨u, hu, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  have hex : ∃ r' < D.s x, D.lam x r' = -D.lam x r := by
    by_contra hno
    refine hu0 (eq_zero_of_forall_W D hx hJdet u fun j => hvan u hu j fun hj h => hno ⟨j, hj, h⟩)
  obtain ⟨r', hr', hlam⟩ := hex
  refine ⟨r', hr', hlam, ?_⟩
  let φ : D.W x r →ₗ[ℝ] Module.Dual ℝ (D.W x r') :=
    LinearMap.mk₂ ℝ (fun u v => form J u v) (fun a b c => form_add_left J a b c)
      (fun c a b => form_smul_left J c a b) (fun a b c => form_add_right J a b c)
      (fun c a b => form_smul_right J c a b)
  have hinj : Function.Injective φ := by
    refine (injective_iff_map_eq_zero φ).2 fun u hu => ?_
    refine Subtype.ext (eq_zero_of_forall_W D hx hJdet u fun j w hw => ?_)
    by_cases hj : j = r'
    · subst hj
      have := LinearMap.congr_fun hu ⟨w, hw⟩
      simpa [φ] using this
    · refine hvan u u.2 j (fun hjs h => hj ?_) w hw
      exact D.lam_injOn hx hjs hr' (by rw [h, hlam])
  have := LinearMap.finrank_le_finrank_of_injective hinj
  rwa [Subspace.dual_finrank_eq] at this

end METData

end Ruelle79

end
