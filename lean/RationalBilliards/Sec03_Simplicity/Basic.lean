/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec03_Simplicity.Setup

/-!
# Section 3: basic consequences of the simplicity setup

This file collects the formal consequences of the data in `SimplicitySetup` which are used
throughout the simplicity argument.

* `SL2.uSL_mul`, `SL2.ubarSL_mul`, `SL2.aSL_mul_uSL_comm`, `SL2.aSL_neg_mul_ubarSL_comm`: the
  relations between the one-parameter subgroups `a_t`, `u_s`, `ū_s` of `SL(2, ℝ)`;
  `SL2.upper_eq`, `SL2.lower_eq`: an upper (lower) triangular element is `± a_t u_s`
  (`± a_t ū_s`).
* `frameChange_mul`, `qCoc_eq_of_frameChange`: changes of adapted frames form a monoid, and the
  quotient cocycle `qCoc` of a map which sends a frame to a change of an injective frame is the
  lower right block of that change of frame.
* `SimplicitySetup.τ_diag`: under a diagonal element the pairing transforms by
  `τ x = c • (D(g, x)ᵀ * τ (g x) * D'(g, x))` with `c ≠ 0`.
* measurability of `D`, `D'` along the one-parameter groups, and of `τ`.

The idea is always the same: an identity `A * Φ x = Φ y * c` determines the change of frame `c`,
because the frame `Φ y` has a left inverse.
-/

open MeasureTheory Filter Topology
open scoped MatrixGroups

namespace RationalBilliards

/-! ### Algebra of the one-parameter subgroups -/

namespace SL2

lemma uSL_zero : uSL 0 = 1 := by
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;> simp [uSL, u]

lemma uSL_mul (s s' : ℝ) : uSL s * uSL s' = uSL (s + s') := by
  apply Subtype.ext
  change u s * u s' = u (s + s')
  ext i j
  fin_cases i <;> fin_cases j <;> simp [u, Matrix.mul_apply, Fin.sum_univ_two, add_comm]

lemma ubarSL_zero : ubarSL 0 = 1 := by
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;> simp [ubarSL, ubar]

lemma ubarSL_mul (s s' : ℝ) : ubarSL s * ubarSL s' = ubarSL (s + s') := by
  apply Subtype.ext
  change ubar s * ubar s' = ubar (s + s')
  ext i j
  fin_cases i <;> fin_cases j <;> simp [ubar, Matrix.mul_apply, Fin.sum_univ_two]

/-- The matrix of `a_t u_s`. -/
lemma aSL_mul_uSL_val (t s : ℝ) :
    (aSL t * uSL s).1 = !![Real.exp t, Real.exp t * s; 0, Real.exp (-t)] := by
  change a t * u s = _
  ext i j
  fin_cases i <;> fin_cases j <;> simp [a, u, Matrix.mul_apply, Fin.sum_univ_two]

/-- The matrix of `a_t ū_s`. -/
lemma aSL_mul_ubarSL_val (t s : ℝ) :
    (aSL t * ubarSL s).1 = !![Real.exp t, 0; Real.exp (-t) * s, Real.exp (-t)] := by
  change a t * ubar s = _
  ext i j
  fin_cases i <;> fin_cases j <;> simp [a, ubar, Matrix.mul_apply, Fin.sum_univ_two]

lemma aSL_mul_uSL_comm (t s : ℝ) : aSL t * uSL s = uSL (Real.exp (2 * t) * s) * aSL t := by
  apply Subtype.ext
  change a t * u s = u (Real.exp (2 * t) * s) * a t
  have h : Real.exp (2 * t) * Real.exp (-t) = Real.exp t := by
    rw [← Real.exp_add]; congr 1; ring
  ext i j
  fin_cases i <;> fin_cases j <;> simp [a, u, Matrix.mul_apply, Fin.sum_univ_two]
  rw [mul_right_comm, h]

lemma aSL_neg_mul_ubarSL_comm (t s : ℝ) :
    aSL (-t) * ubarSL s = ubarSL (Real.exp (2 * t) * s) * aSL (-t) := by
  apply Subtype.ext
  change a (-t) * ubar s = ubar (Real.exp (2 * t) * s) * a (-t)
  have h : Real.exp (2 * t) * Real.exp (-t) = Real.exp t := by
    rw [← Real.exp_add]; congr 1; ring
  ext i j
  fin_cases i <;> fin_cases j <;> simp [a, ubar, Matrix.mul_apply, Fin.sum_univ_two]
  rw [mul_right_comm, h]

lemma neg_one_mul_eq (g : SL(2, ℝ)) : (-1 : SL(2, ℝ)) * g = -g := neg_one_mul g

/-- `-1` is central in `SL(2, ℝ)`. -/
lemma neg_one_mul_comm (g : SL(2, ℝ)) : (-1 : SL(2, ℝ)) * g = g * -1 := by
  rw [neg_one_mul, mul_neg_one]

/-- Upper triangular elements are `± a_t u_s`. -/
lemma upper_eq (g : SL(2, ℝ)) (h : g.1 1 0 = 0) :
    g = aSL (Real.log |g.1 0 0|) * uSL (g.1 0 1 / g.1 0 0) ∨
    g = -(aSL (Real.log |g.1 0 0|) * uSL (g.1 0 1 / g.1 0 0)) := by
  have hdet : g.1 0 0 * g.1 1 1 = 1 := by
    have h1 := g.2
    rw [Matrix.det_fin_two, h] at h1
    linarith
  have h0 : g.1 0 0 ≠ 0 := left_ne_zero_of_mul_eq_one hdet
  have h11 : g.1 1 1 = (g.1 0 0)⁻¹ := eq_inv_of_mul_eq_one_right hdet
  rcases lt_or_gt_of_ne h0 with hneg | hpos
  · right
    apply Subtype.ext
    rw [Matrix.SpecialLinearGroup.coe_neg, aSL_mul_uSL_val, Real.exp_neg,
      Real.exp_log (abs_pos.2 h0), abs_of_neg hneg]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [h, h11]
    field_simp
  · left
    apply Subtype.ext
    rw [aSL_mul_uSL_val, Real.exp_neg, Real.exp_log (abs_pos.2 h0), abs_of_pos hpos]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [h, h11]
    field_simp

/-- Lower triangular elements are `± a_t ū_s`. -/
lemma lower_eq (g : SL(2, ℝ)) (h : g.1 0 1 = 0) :
    g = aSL (Real.log |g.1 0 0|) * ubarSL (g.1 0 0 * g.1 1 0) ∨
    g = -(aSL (Real.log |g.1 0 0|) * ubarSL (g.1 0 0 * g.1 1 0)) := by
  have hdet : g.1 0 0 * g.1 1 1 = 1 := by
    have h1 := g.2
    rw [Matrix.det_fin_two, h] at h1
    linarith
  have h0 : g.1 0 0 ≠ 0 := left_ne_zero_of_mul_eq_one hdet
  have h11 : g.1 1 1 = (g.1 0 0)⁻¹ := eq_inv_of_mul_eq_one_right hdet
  rcases lt_or_gt_of_ne h0 with hneg | hpos
  · right
    apply Subtype.ext
    rw [Matrix.SpecialLinearGroup.coe_neg, aSL_mul_ubarSL_val, Real.exp_neg,
      Real.exp_log (abs_pos.2 h0), abs_of_neg hneg]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [h, h11]
    field_simp
  · left
    apply Subtype.ext
    rw [aSL_mul_ubarSL_val, Real.exp_neg, Real.exp_log (abs_pos.2 h0), abs_of_pos hpos]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [h, h11]
    field_simp

/-- The inverse of an upper triangular element is upper triangular. -/
lemma inv_val_10 (g : SL(2, ℝ)) (h : g.1 1 0 = 0) : (g⁻¹).1 1 0 = 0 := by
  rw [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]
  simp [h]

/-- The inverse of a lower triangular element is lower triangular. -/
lemma inv_val_01 (g : SL(2, ℝ)) (h : g.1 0 1 = 0) : (g⁻¹).1 0 1 = 0 := by
  rw [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]
  simp [h]

end SL2

/-! ### Frame algebra -/

variable {N m k : ℕ}

lemma frameChange_mul (gh gh' : Matrix (Fin m) (Fin m) ℝ) (y y' : Matrix (Fin m) (Fin k) ℝ)
    (gl gl' : Matrix (Fin k) (Fin k) ℝ) :
    frameChange gh y gl * frameChange gh' y' gl' =
      frameChange (gh * gh') (gh * y' + y * gl') (gl * gl') := by
  simp only [frameChange, Matrix.fromBlocks_multiply, Matrix.mul_zero, add_zero, Matrix.zero_mul,
    zero_add]

lemma frameChange_one :
    frameChange (1 : Matrix (Fin m) (Fin m) ℝ) (0 : Matrix (Fin m) (Fin k) ℝ) 1 = 1 :=
  Matrix.fromBlocks_one

lemma isUnit_det_transpose_mul_self {Φ : Matrix (Fin N) (Fin m ⊕ Fin k) ℝ}
    (hinj : Function.Injective Φ.mulVec) : IsUnit (Φ.transpose * Φ).det := by
  rw [← Matrix.isUnit_iff_isUnit_det, ← Matrix.mulVec_injective_iff_isUnit]
  intro v w hvw
  apply hinj
  have h0 : (Φ.transpose * Φ).mulVec (v - w) = 0 := by
    rw [Matrix.mulVec_sub, hvw, sub_self]
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial,
    Matrix.conjTranspose_mul_self_mulVec_eq_zero, Matrix.mulVec_sub] at h0
  exact sub_eq_zero.1 h0

lemma qCoc_eq_of_frameChange {A : Matrix (Fin N) (Fin N) ℝ}
    {Φx Φy : Matrix (Fin N) (Fin m ⊕ Fin k) ℝ} (hinj : Function.Injective Φy.mulVec)
    {gh : Matrix (Fin m) (Fin m) ℝ} {y : Matrix (Fin m) (Fin k) ℝ} {gl : Matrix (Fin k) (Fin k) ℝ}
    (h : A * Φx = Φy * frameChange gh y gl) : qCoc A Φx Φy = gl := by
  have hu := isUnit_det_transpose_mul_self hinj
  have e : (Φy.transpose * Φy)⁻¹ * Φy.transpose * A * Φx = frameChange gh y gl := by
    rw [Matrix.mul_assoc, h, Matrix.mul_assoc, ← Matrix.mul_assoc Φy.transpose,
      Matrix.nonsing_inv_mul_cancel_left _ _ hu]
  rw [qCoc, e, frameChange, Matrix.toBlocks_fromBlocks₂₂]

/-! ### Measurability of matrix operations -/

section Measurable

variable {α : Type*} [MeasurableSpace α] {p q r : Type*}

lemma measurable_matrix_mul [Fintype q] {M : α → Matrix p q ℝ} {M' : α → Matrix q r ℝ}
    (hM : Measurable M) (hM' : Measurable M') : Measurable fun x => M x * M' x := by
  refine Measurable.of_eval_matrix _ fun i j => ?_
  simp only [Matrix.mul_apply]
  exact Finset.measurable_sum _ fun l _ => hM.eval_matrix.mul hM'.eval_matrix

lemma measurable_matrix_transpose {M : α → Matrix p q ℝ} (hM : Measurable M) :
    Measurable fun x => (M x).transpose :=
  Measurable.of_eval_matrix _ fun _ _ => hM.eval_matrix

lemma measurable_matrix_det [Fintype p] [DecidableEq p] {M : α → Matrix p p ℝ}
    (hM : Measurable M) : Measurable fun x => (M x).det := by
  simp only [Matrix.det_apply]
  exact Finset.measurable_sum _ fun σ _ =>
    (Finset.measurable_prod _ fun i _ => hM.eval_matrix).const_smul _

lemma measurable_matrix_adjugate [Fintype p] [DecidableEq p] {M : α → Matrix p p ℝ}
    (hM : Measurable M) : Measurable fun x => (M x).adjugate := by
  refine Measurable.of_eval_matrix _ fun i j => ?_
  simp only [Matrix.adjugate_apply]
  refine measurable_matrix_det (Measurable.of_eval_matrix _ fun i' j' => ?_)
  simp only [Matrix.updateRow_apply]
  split_ifs
  · exact measurable_const
  · exact hM.eval_matrix

lemma measurable_matrix_inv [Fintype p] [DecidableEq p] {M : α → Matrix p p ℝ}
    (hM : Measurable M) : Measurable fun x => (M x)⁻¹ := by
  refine Measurable.of_eval_matrix _ fun i j => ?_
  have e : (fun x => (M x)⁻¹ i j) = fun x => ((M x).det)⁻¹ * (M x).adjugate i j := by
    funext x
    rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv']
  rw [e]
  exact (measurable_matrix_det hM).inv.mul (measurable_matrix_adjugate hM).eval_matrix

lemma measurable_qCoc {A : α → Matrix (Fin N) (Fin N) ℝ}
    {Φx Φy : α → Matrix (Fin N) (Fin m ⊕ Fin k) ℝ} (hA : Measurable A) (hx : Measurable Φx)
    (hy : Measurable Φy) : Measurable fun x => qCoc (A x) (Φx x) (Φy x) := by
  have h := measurable_matrix_mul (measurable_matrix_mul (measurable_matrix_mul
    (measurable_matrix_inv (measurable_matrix_mul (measurable_matrix_transpose hy) hy))
    (measurable_matrix_transpose hy)) hA) hx
  exact Measurable.of_eval_matrix _ fun i j => h.eval_matrix (i := Sum.inr i) (j := Sum.inr j)

lemma measurable_schurAdj (J : Matrix (Fin N) (Fin N) ℝ)
    {Φ Φ' : α → Matrix (Fin N) (Fin m ⊕ Fin k) ℝ} (hΦ : Measurable Φ) (hΦ' : Measurable Φ') :
    Measurable fun x => schurAdj J (Φ x) (Φ' x) := by
  have hG : Measurable fun x => gram J (Φ x) (Φ' x) :=
    measurable_matrix_mul (measurable_matrix_mul (measurable_matrix_transpose hΦ)
      measurable_const) hΦ'
  have h11 : Measurable fun x => (gram J (Φ x) (Φ' x)).toBlocks₁₁ :=
    Measurable.of_eval_matrix _ fun i j => hG.eval_matrix (i := Sum.inl i) (j := Sum.inl j)
  have h12 : Measurable fun x => (gram J (Φ x) (Φ' x)).toBlocks₁₂ :=
    Measurable.of_eval_matrix _ fun i j => hG.eval_matrix (i := Sum.inl i) (j := Sum.inr j)
  have h21 : Measurable fun x => (gram J (Φ x) (Φ' x)).toBlocks₂₁ :=
    Measurable.of_eval_matrix _ fun i j => hG.eval_matrix (i := Sum.inr i) (j := Sum.inl j)
  have h22 : Measurable fun x => (gram J (Φ x) (Φ' x)).toBlocks₂₂ :=
    Measurable.of_eval_matrix _ fun i j => hG.eval_matrix (i := Sum.inr i) (j := Sum.inr j)
  have hprod := measurable_matrix_mul (measurable_matrix_mul h21 (measurable_matrix_adjugate h11))
    h12
  refine Measurable.of_eval_matrix _ fun i j => ?_
  simp only [schurAdj, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  exact ((measurable_matrix_det h11).mul h22.eval_matrix).sub hprod.eval_matrix

end Measurable

/-! ### The setup -/

namespace SimplicitySetup

variable {Ω : Type*} [MeasurableSpace Ω] [MulAction SL(2, ℝ) Ω] (S : SimplicitySetup Ω N m k)

lemma A_inv_mul (g : SL(2, ℝ)) (x : Ω) : S.A g⁻¹ (g • x) * S.A g x = 1 := by
  rw [← S.A_mul, inv_mul_cancel, S.A_one]

lemma A_mul_inv (g : SL(2, ℝ)) (x : Ω) : S.A g x * S.A g⁻¹ (g • x) = 1 := by
  have h := S.A_inv_mul g⁻¹ (g • x)
  rwa [inv_inv, inv_smul_smul] at h

lemma A_det (g : SL(2, ℝ)) (x : Ω) : IsUnit (S.A g x).det := by
  have h := congrArg Matrix.det (S.A_mul_inv g x)
  rw [Matrix.det_mul, Matrix.det_one] at h
  exact IsUnit.of_mul_eq_one _ h

lemma gram_A (g : SL(2, ℝ)) (x : Ω) (Ψ Ψ' : Matrix (Fin N) (Fin m ⊕ Fin k) ℝ) :
    gram S.J (S.A g x * Ψ) (S.A g x * Ψ') = gram S.J Ψ Ψ' := by
  unfold gram
  rw [Matrix.transpose_mul]
  calc Ψ.transpose * (S.A g x).transpose * S.J * (S.A g x * Ψ')
      = Ψ.transpose * ((S.A g x).transpose * S.J * S.A g x) * Ψ' := by
        simp only [Matrix.mul_assoc]
    _ = Ψ.transpose * S.J * Ψ' := by rw [S.A_symp]

lemma schurAdj_A (g : SL(2, ℝ)) (x : Ω) (Ψ Ψ' : Matrix (Fin N) (Fin m ⊕ Fin k) ℝ) :
    schurAdj S.J (S.A g x * Ψ) (S.A g x * Ψ') = schurAdj S.J Ψ Ψ' := by
  simp only [schurAdj, S.gram_A]

/-- The regular set `reg` of the backward flag is invariant under the whole upper triangular
group (`g = ± a_t u_s`). -/
lemma reg_tri (g : SL(2, ℝ)) (hg : g.1 1 0 = 0) {x : Ω} (hx : x ∈ S.reg) : g • x ∈ S.reg := by
  have hau : (SL2.aSL (Real.log |g.1 0 0|) * SL2.uSL (g.1 0 1 / g.1 0 0)) • x ∈ S.reg := by
    rw [mul_smul]
    exact S.reg_a _ _ (S.reg_u _ _ hx)
  rcases SL2.upper_eq g hg with h | h
  · rw [h]; exact hau
  · rw [h, ← neg_one_mul, mul_smul]; exact S.reg_neg _ hau

/-- The regular set `reg'` of the forward flag is invariant under the whole lower triangular
group (`g = ± a_t ū_s`). -/
lemma reg'_tri (g : SL(2, ℝ)) (hg : g.1 0 1 = 0) {x : Ω} (hx : x ∈ S.reg') :
    g • x ∈ S.reg' := by
  have hau : (SL2.aSL (Real.log |g.1 0 0|) * SL2.ubarSL (g.1 0 0 * g.1 1 0)) • x ∈ S.reg' := by
    rw [mul_smul]
    exact S.reg'_a _ _ (S.reg'_ubar _ _ hx)
  rcases SL2.lower_eq g hg with h | h
  · rw [h]; exact hau
  · rw [h, ← neg_one_mul, mul_smul]; exact S.reg'_neg _ hau

lemma reg_tri_iff (g : SL(2, ℝ)) (hg : g.1 1 0 = 0) (x : Ω) : g • x ∈ S.reg ↔ x ∈ S.reg := by
  refine ⟨fun h => ?_, S.reg_tri g hg⟩
  have := S.reg_tri g⁻¹ (SL2.inv_val_10 g hg) h
  rwa [inv_smul_smul] at this

lemma reg'_tri_iff (g : SL(2, ℝ)) (hg : g.1 0 1 = 0) (x : Ω) :
    g • x ∈ S.reg' ↔ x ∈ S.reg' := by
  refine ⟨fun h => ?_, S.reg'_tri g hg⟩
  have := S.reg'_tri g⁻¹ (SL2.inv_val_01 g hg) h
  rwa [inv_smul_smul] at this

/-- Equivariance of a family of frames under `g` and under `h`, on a set `R` with `h R ⊆ R`,
gives equivariance under `g * h` on `R`. -/
lemma equivariant_mul (Ψ : Ω → Matrix (Fin N) (Fin m ⊕ Fin k) ℝ) {R : Set Ω} {g h : SL(2, ℝ)}
    (hg : ∀ x ∈ R, ∃ gh y gl, IsUnit (gh : Matrix (Fin m) (Fin m) ℝ).det ∧
      IsUnit (gl : Matrix (Fin k) (Fin k) ℝ).det ∧
      S.A g x * Ψ x = Ψ (g • x) * frameChange gh y gl)
    (hh : ∀ x ∈ R, ∃ gh y gl, IsUnit (gh : Matrix (Fin m) (Fin m) ℝ).det ∧
      IsUnit (gl : Matrix (Fin k) (Fin k) ℝ).det ∧
      S.A h x * Ψ x = Ψ (h • x) * frameChange gh y gl)
    (hR : ∀ x ∈ R, h • x ∈ R) (x : Ω) (hx : x ∈ R) :
    ∃ gh y gl, IsUnit (gh : Matrix (Fin m) (Fin m) ℝ).det ∧
      IsUnit (gl : Matrix (Fin k) (Fin k) ℝ).det ∧
      S.A (g * h) x * Ψ x = Ψ ((g * h) • x) * frameChange gh y gl := by
  obtain ⟨gh₁, y₁, gl₁, hgh₁, hgl₁, e₁⟩ := hh x hx
  obtain ⟨gh₂, y₂, gl₂, hgh₂, hgl₂, e₂⟩ := hg (h • x) (hR x hx)
  refine ⟨gh₂ * gh₁, gh₂ * y₁ + y₂ * gl₁, gl₂ * gl₁, ?_, ?_, ?_⟩
  · rw [Matrix.det_mul]; exact hgh₂.mul hgh₁
  · rw [Matrix.det_mul]; exact hgl₂.mul hgl₁
  · rw [S.A_mul, mul_smul, Matrix.mul_assoc, e₁, ← Matrix.mul_assoc, e₂, Matrix.mul_assoc,
      frameChange_mul]

/-- The backward flag is equivariant under the whole upper triangular group, on `reg`. -/
lemma Φ_tri (g : SL(2, ℝ)) (hg : g.1 1 0 = 0) (x : Ω) (hx : x ∈ S.reg) :
    ∃ gh y gl, IsUnit (gh : Matrix (Fin m) (Fin m) ℝ).det ∧
      IsUnit (gl : Matrix (Fin k) (Fin k) ℝ).det ∧
      S.A g x * S.Φ x = S.Φ (g • x) * frameChange gh y gl := by
  have hau := S.equivariant_mul S.Φ (S.Φ_a (Real.log |g.1 0 0|)) (S.Φ_u (g.1 0 1 / g.1 0 0))
    (S.reg_u _)
  rcases SL2.upper_eq g hg with h | h
  · rw [h]
    exact hau x hx
  · rw [h, ← neg_one_mul]
    refine S.equivariant_mul S.Φ S.Φ_neg hau (fun y hy => ?_) x hx
    rw [mul_smul]
    exact S.reg_a _ _ (S.reg_u _ _ hy)

/-- The forward flag is equivariant under the whole lower triangular group, on `reg'`. -/
lemma Φ'_tri (g : SL(2, ℝ)) (hg : g.1 0 1 = 0) (x : Ω) (hx : x ∈ S.reg') :
    ∃ gh y gl, IsUnit (gh : Matrix (Fin m) (Fin m) ℝ).det ∧
      IsUnit (gl : Matrix (Fin k) (Fin k) ℝ).det ∧
      S.A g x * S.Φ' x = S.Φ' (g • x) * frameChange gh y gl := by
  have hau := S.equivariant_mul S.Φ' (S.Φ'_a (Real.log |g.1 0 0|))
    (S.Φ'_ubar (g.1 0 0 * g.1 1 0)) (S.reg'_ubar _)
  rcases SL2.lower_eq g hg with h | h
  · rw [h]
    exact hau x hx
  · rw [h, ← neg_one_mul]
    refine S.equivariant_mul S.Φ' S.Φ'_neg hau (fun y hy => ?_) x hx
    rw [mul_smul]
    exact S.reg'_a _ _ (S.reg'_ubar _ _ hy)

lemma D_of_mem {g : SL(2, ℝ)} {x : Ω} (hx : x ∈ S.reg) :
    S.D g x = qCoc (S.A g x) (S.Φ x) (S.Φ (g • x)) := by
  simp only [D, hx, ite_true]

lemma D_of_not_mem {g : SL(2, ℝ)} {x : Ω} (hx : x ∉ S.reg) : S.D g x = 1 := by
  simp only [D, hx, ite_false]

lemma D'_of_mem {g : SL(2, ℝ)} {x : Ω} (hx : x ∈ S.reg') :
    S.D' g x = qCoc (S.A g x) (S.Φ' x) (S.Φ' (g • x)) := by
  simp only [D', hx, ite_true]

lemma D'_of_not_mem {g : SL(2, ℝ)} {x : Ω} (hx : x ∉ S.reg') : S.D' g x = 1 := by
  simp only [D', hx, ite_false]

lemma D_eq {g : SL(2, ℝ)} {x : Ω} (hx : x ∈ S.reg) {gh : Matrix (Fin m) (Fin m) ℝ}
    {y : Matrix (Fin m) (Fin k) ℝ} {gl : Matrix (Fin k) (Fin k) ℝ}
    (h : S.A g x * S.Φ x = S.Φ (g • x) * frameChange gh y gl) : S.D g x = gl := by
  rw [S.D_of_mem hx]
  exact qCoc_eq_of_frameChange (S.Φ_inj _) h

lemma D'_eq {g : SL(2, ℝ)} {x : Ω} (hx : x ∈ S.reg') {gh : Matrix (Fin m) (Fin m) ℝ}
    {y : Matrix (Fin m) (Fin k) ℝ} {gl : Matrix (Fin k) (Fin k) ℝ}
    (h : S.A g x * S.Φ' x = S.Φ' (g • x) * frameChange gh y gl) : S.D' g x = gl := by
  rw [S.D'_of_mem hx]
  exact qCoc_eq_of_frameChange (S.Φ'_inj _) h

lemma A_mul_Φ (g : SL(2, ℝ)) (hg : g.1 1 0 = 0) (x : Ω) (hx : x ∈ S.reg) :
    ∃ gh y, IsUnit (gh : Matrix (Fin m) (Fin m) ℝ).det ∧
      S.A g x * S.Φ x = S.Φ (g • x) * frameChange gh y (S.D g x) := by
  obtain ⟨gh, y, gl, hgh, -, e⟩ := S.Φ_tri g hg x hx
  exact ⟨gh, y, hgh, by rw [S.D_eq hx e]; exact e⟩

lemma A_mul_Φ' (g : SL(2, ℝ)) (hg : g.1 0 1 = 0) (x : Ω) (hx : x ∈ S.reg') :
    ∃ gh y, IsUnit (gh : Matrix (Fin m) (Fin m) ℝ).det ∧
      S.A g x * S.Φ' x = S.Φ' (g • x) * frameChange gh y (S.D' g x) := by
  obtain ⟨gh, y, gl, hgh, -, e⟩ := S.Φ'_tri g hg x hx
  exact ⟨gh, y, hgh, by rw [S.D'_eq hx e]; exact e⟩

lemma D_det (g : SL(2, ℝ)) (hg : g.1 1 0 = 0) (x : Ω) : IsUnit (S.D g x).det := by
  by_cases hx : x ∈ S.reg
  · obtain ⟨gh, y, gl, -, hgl, e⟩ := S.Φ_tri g hg x hx
    rwa [S.D_eq hx e]
  · rw [S.D_of_not_mem hx, Matrix.det_one]
    exact isUnit_one

lemma D'_det (g : SL(2, ℝ)) (hg : g.1 0 1 = 0) (x : Ω) : IsUnit (S.D' g x).det := by
  by_cases hx : x ∈ S.reg'
  · obtain ⟨gh, y, gl, -, hgl, e⟩ := S.Φ'_tri g hg x hx
    rwa [S.D'_eq hx e]
  · rw [S.D'_of_not_mem hx, Matrix.det_one]
    exact isUnit_one

lemma D_one (x : Ω) : S.D 1 x = 1 := by
  by_cases hx : x ∈ S.reg
  · refine S.D_eq hx (gh := 1) (y := 0) ?_
    rw [S.A_one, one_smul, frameChange_one, Matrix.one_mul, Matrix.mul_one]
  · exact S.D_of_not_mem hx

lemma D'_one (x : Ω) : S.D' 1 x = 1 := by
  by_cases hx : x ∈ S.reg'
  · refine S.D'_eq hx (gh := 1) (y := 0) ?_
    rw [S.A_one, one_smul, frameChange_one, Matrix.one_mul, Matrix.mul_one]
  · exact S.D'_of_not_mem hx

lemma D_mul (g h : SL(2, ℝ)) (hg : g.1 1 0 = 0) (hh : h.1 1 0 = 0) (x : Ω) :
    S.D (g * h) x = S.D g (h • x) * S.D h x := by
  by_cases hx : x ∈ S.reg
  · have hhx : h • x ∈ S.reg := S.reg_tri h hh hx
    obtain ⟨gh₁, y₁, -, e₁⟩ := S.A_mul_Φ h hh x hx
    obtain ⟨gh₂, y₂, -, e₂⟩ := S.A_mul_Φ g hg (h • x) hhx
    refine S.D_eq hx (gh := gh₂ * gh₁) (y := gh₂ * y₁ + y₂ * S.D h x) ?_
    rw [S.A_mul, mul_smul, Matrix.mul_assoc, e₁, ← Matrix.mul_assoc, e₂, Matrix.mul_assoc,
      frameChange_mul]
  · have hhx : h • x ∉ S.reg := fun h' => hx ((S.reg_tri_iff h hh x).1 h')
    rw [S.D_of_not_mem hx, S.D_of_not_mem hx, S.D_of_not_mem hhx, Matrix.mul_one]

lemma D'_mul (g h : SL(2, ℝ)) (hg : g.1 0 1 = 0) (hh : h.1 0 1 = 0) (x : Ω) :
    S.D' (g * h) x = S.D' g (h • x) * S.D' h x := by
  by_cases hx : x ∈ S.reg'
  · have hhx : h • x ∈ S.reg' := S.reg'_tri h hh hx
    obtain ⟨gh₁, y₁, -, e₁⟩ := S.A_mul_Φ' h hh x hx
    obtain ⟨gh₂, y₂, -, e₂⟩ := S.A_mul_Φ' g hg (h • x) hhx
    refine S.D'_eq hx (gh := gh₂ * gh₁) (y := gh₂ * y₁ + y₂ * S.D' h x) ?_
    rw [S.A_mul, mul_smul, Matrix.mul_assoc, e₁, ← Matrix.mul_assoc, e₂, Matrix.mul_assoc,
      frameChange_mul]
  · have hhx : h • x ∉ S.reg' := fun h' => hx ((S.reg'_tri_iff h hh x).1 h')
    rw [S.D'_of_not_mem hx, S.D'_of_not_mem hx, S.D'_of_not_mem hhx, Matrix.mul_one]

/-- Transformation of the pairing under diagonal elements, at points where both flags are
defined. -/
lemma τ_diag (g : SL(2, ℝ)) (h10 : g.1 1 0 = 0) (h01 : g.1 0 1 = 0) (x : Ω) (hx : x ∈ S.reg)
    (hx' : x ∈ S.reg') :
    ∃ c : ℝ, c ≠ 0 ∧ S.τ x = c • ((S.D g x).transpose * S.τ (g • x) * S.D' g x) := by
  obtain ⟨gh, y, hgh, e⟩ := S.A_mul_Φ g h10 x hx
  obtain ⟨gh', y', hgh', e'⟩ := S.A_mul_Φ' g h01 x hx'
  refine ⟨gh.det * gh'.det, mul_ne_zero hgh.ne_zero hgh'.ne_zero, ?_⟩
  have h := S.schurAdj_A g x (S.Φ x) (S.Φ' x)
  rw [e, e', schurAdj_frameChange_left, schurAdj_frameChange_right] at h
  rw [τ, τ, ← h, Matrix.mul_smul, smul_smul, Matrix.mul_assoc]

/-- `κ` is equivariant under `a_t` for the quotient cocycle `D` (which agrees with the
quotient cocycle in the frames on the conull set `reg`). -/
lemma κ_a' (t : ℝ) : ∀ᵐ x ∂S.μ,
    (S.κ x).map (sphAct (S.D (SL2.aSL t) x)) = S.κ (SL2.aSL t • x) := by
  filter_upwards [S.κ_a t, S.reg_ae] with x hx hr
  rw [S.D_of_mem hr]
  exact hx

/-- `κ` is equivariant under `-1` for the quotient cocycle `D`. -/
lemma κ_neg' : ∀ᵐ x ∂S.μ,
    (S.κ x).map (sphAct (S.D (-1) x)) = S.κ ((-1 : SL(2, ℝ)) • x) := by
  filter_upwards [S.κ_neg, S.reg_ae] with x hx hr
  rw [S.D_of_mem hr]
  exact hx

/-! ### Measurability -/

lemma measurable_D_a : Measurable fun p : ℝ × Ω => S.D (SL2.aSL p.1) p.2 := by
  classical
  exact Measurable.ite (S.reg_meas.preimage measurable_snd)
    (measurable_qCoc S.A_meas_a (S.Φ_meas.comp measurable_snd) (S.Φ_meas.comp S.meas_a))
    measurable_const

lemma measurable_D_u : Measurable fun p : ℝ × Ω => S.D (SL2.uSL p.1) p.2 := by
  classical
  exact Measurable.ite (S.reg_meas.preimage measurable_snd)
    (measurable_qCoc S.A_meas_u (S.Φ_meas.comp measurable_snd) (S.Φ_meas.comp S.meas_u))
    measurable_const

lemma measurable_D'_a : Measurable fun p : ℝ × Ω => S.D' (SL2.aSL p.1) p.2 := by
  classical
  exact Measurable.ite (S.reg'_meas.preimage measurable_snd)
    (measurable_qCoc S.A_meas_a (S.Φ'_meas.comp measurable_snd) (S.Φ'_meas.comp S.meas_a))
    measurable_const

lemma measurable_D'_ubar : Measurable fun p : ℝ × Ω => S.D' (SL2.ubarSL p.1) p.2 := by
  classical
  exact Measurable.ite (S.reg'_meas.preimage measurable_snd)
    (measurable_qCoc S.A_meas_ubar (S.Φ'_meas.comp measurable_snd) (S.Φ'_meas.comp S.meas_ubar))
    measurable_const

lemma measurable_τ : Measurable S.τ :=
  measurable_schurAdj S.J S.Φ_meas S.Φ'_meas

end SimplicitySetup

end RationalBilliards
