/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec03_Simplicity.ProjZariski

/-!
# Invertible symmetric matrices generate `GL_k(ℝ)`; a criterion for projective Zariski density

* `closure_symm_eq_top` — the invertible symmetric matrices generate the group `GL_k(ℝ)`.
  Every invertible matrix is a product of invertible diagonal matrices and transvections
  (`Matrix.diagonal_transvection_induction_of_det_ne_zero`); a diagonal matrix is symmetric, and
  a transvection `T = 1 + c E_{ij}` is the product `(T P) P` of two symmetric matrices, `P` being
  the permutation matrix of the transposition `(i j)`.
* `eq_zero_of_matEval_GL_eq_zero` — `GL_k(ℝ)` is Zariski dense in the space of matrices: a
  polynomial in the matrix entries vanishing at every invertible matrix is zero (multiply by the
  determinant polynomial).
* `projZariskiDense_of_symm` — if every homogeneous polynomial vanishing on a subgroup `Γ` also
  vanishes at every invertible symmetric matrix, then `Γ` is projectively Zariski dense.  The set
  `Z` of the `g` at which every homogeneous polynomial vanishing on `Γ` vanishes is closed under
  multiplication (translate the polynomials: first `Γ Z ⊆ Z`, then `Z Z ⊆ Z`); it contains the
  invertible symmetric matrices, which are stable under inversion and generate `GL_k(ℝ)`, so
  `Z = GL_k(ℝ)`.
-/

open MvPolynomial

namespace RationalBilliards

variable {k : ℕ}

/-! ### Invertible symmetric matrices generate `GL_k(ℝ)` -/

/-- The permutation matrix of the transposition `(i j)`. -/
private def swapMatrix (i j : Fin k) : Matrix (Fin k) (Fin k) ℝ :=
  Matrix.of fun a b => if a = Equiv.swap i j b then 1 else 0

private lemma swapMatrix_isSymm (i j : Fin k) : (swapMatrix i j).IsSymm := by
  ext a b
  simp only [swapMatrix, Matrix.transpose_apply, Matrix.of_apply]
  have : b = Equiv.swap i j a ↔ a = Equiv.swap i j b := by
    constructor <;> rintro rfl <;> simp
  simp [this]

private lemma swapMatrix_mul_self (i j : Fin k) : swapMatrix i j * swapMatrix i j = 1 := by
  ext a b
  simp only [swapMatrix, Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply]
  simp +contextual

private lemma transvection_mul_swapMatrix_isSymm {i j : Fin k} (hij : i ≠ j) (c : ℝ) :
    (Matrix.transvection i j c * swapMatrix i j).IsSymm := by
  have key : Matrix.transvection i j c * swapMatrix i j =
      swapMatrix i j + Matrix.single i i c := by
    rw [Matrix.transvection, add_mul, one_mul]
    congr 1
    ext a b
    simp only [swapMatrix, Matrix.mul_apply, Matrix.of_apply, Matrix.single_apply]
    by_cases hb : b = i
    · subst hb
      simp
    · have : ¬ j = Equiv.swap i j b := by
        intro h
        apply hb
        have := congrArg (Equiv.swap i j) h
        simpa using this.symm
      simp [this, Ne.symm hb]
  rw [key]
  have h1 := swapMatrix_isSymm i j
  unfold Matrix.IsSymm at *
  rw [Matrix.transpose_add, h1, Matrix.transpose_single]

/-- The invertible symmetric matrices generate `GL_k(ℝ)`. -/
theorem closure_symm_eq_top {k : ℕ} :
    Subgroup.closure {s : GL (Fin k) ℝ | (s : Matrix (Fin k) (Fin k) ℝ).IsSymm} = ⊤ := by
  rw [eq_top_iff]
  rintro g -
  set S : Set (GL (Fin k) ℝ) := {s : GL (Fin k) ℝ | (s : Matrix (Fin k) (Fin k) ℝ).IsSymm}
  have hg : (g : Matrix (Fin k) (Fin k) ℝ).det ≠ 0 :=
    ((Matrix.isUnit_iff_isUnit_det _).1 g.isUnit).ne_zero
  refine Matrix.diagonal_transvection_induction_of_det_ne_zero
    (fun M => ∀ u : GL (Fin k) ℝ, (u : Matrix (Fin k) (Fin k) ℝ) = M → u ∈ Subgroup.closure S)
    (g : Matrix (Fin k) (Fin k) ℝ) hg ?_ ?_ ?_ g rfl
  · intro D _ u hu
    refine Subgroup.subset_closure ?_
    change (u : Matrix (Fin k) (Fin k) ℝ).IsSymm
    rw [hu]
    exact Matrix.isSymm_diagonal D
  · intro t u hu
    let P : GL (Fin k) ℝ :=
      ⟨swapMatrix t.i t.j, swapMatrix t.i t.j, swapMatrix_mul_self _ _, swapMatrix_mul_self _ _⟩
    have hPP : P * P = 1 := Units.ext (swapMatrix_mul_self _ _)
    have hP : P ∈ Subgroup.closure S := Subgroup.subset_closure (swapMatrix_isSymm _ _)
    have huP : u * P ∈ Subgroup.closure S := by
      refine Subgroup.subset_closure ?_
      change ((u * P : GL (Fin k) ℝ) : Matrix (Fin k) (Fin k) ℝ).IsSymm
      rw [Units.val_mul, hu]
      exact transvection_mul_swapMatrix_isSymm t.hij t.c
    have : u = u * P * P := by rw [mul_assoc, hPP, mul_one]
    rw [this]
    exact mul_mem huP hP
  · intro A B hA hB ihA ihB u hu
    have : u = Matrix.GeneralLinearGroup.mkOfDetNeZero A hA *
        Matrix.GeneralLinearGroup.mkOfDetNeZero B hB := Units.ext (by simp [hu])
    rw [this]
    exact mul_mem (ihA _ rfl) (ihB _ rfl)

/-! ### Translating polynomials -/

/-- Substitution `M ↦ A * M` on polynomials in the matrix entries. -/
private noncomputable def leftSubst (A : Matrix (Fin k) (Fin k) ℝ)
    (p : MvPolynomial (Fin k × Fin k) ℝ) : MvPolynomial (Fin k × Fin k) ℝ :=
  aeval (fun ij : Fin k × Fin k => ∑ l, C (A ij.1 l) * X (l, ij.2)) p

/-- Substitution `M ↦ M * A` on polynomials in the matrix entries. -/
private noncomputable def rightSubst (A : Matrix (Fin k) (Fin k) ℝ)
    (p : MvPolynomial (Fin k × Fin k) ℝ) : MvPolynomial (Fin k × Fin k) ℝ :=
  aeval (fun ij : Fin k × Fin k => ∑ l, C (A l ij.2) * X (ij.1, l)) p

private lemma matEval_aeval (M : Matrix (Fin k) (Fin k) ℝ)
    (g : Fin k × Fin k → MvPolynomial (Fin k × Fin k) ℝ) (p : MvPolynomial (Fin k × Fin k) ℝ) :
    matEval M (aeval g p) = MvPolynomial.eval (fun ij => matEval M (g ij)) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

private lemma matEval_leftSubst (A M : Matrix (Fin k) (Fin k) ℝ)
    (p : MvPolynomial (Fin k × Fin k) ℝ) :
    matEval M (leftSubst A p) = matEval (A * M) p := by
  rw [leftSubst, matEval_aeval, matEval]
  refine congrArg (fun f => MvPolynomial.eval f p) (funext fun ij => ?_)
  simp [matEval_sum, Matrix.mul_apply]

private lemma matEval_rightSubst (A M : Matrix (Fin k) (Fin k) ℝ)
    (p : MvPolynomial (Fin k × Fin k) ℝ) :
    matEval M (rightSubst A p) = matEval (M * A) p := by
  rw [rightSubst, matEval_aeval, matEval]
  refine congrArg (fun f => MvPolynomial.eval f p) (funext fun ij => ?_)
  simp [matEval_sum, Matrix.mul_apply, mul_comm]

private lemma leftSubst_isHomogeneous (A : Matrix (Fin k) (Fin k) ℝ)
    {p : MvPolynomial (Fin k × Fin k) ℝ} {n : ℕ} (hp : p.IsHomogeneous n) :
    (leftSubst A p).IsHomogeneous n := by
  have := hp.aeval (n := 1) (fun ij : Fin k × Fin k => ∑ l, C (A ij.1 l) * X (l, ij.2))
    (fun ij => IsHomogeneous.sum _ _ _ fun l _ => isHomogeneous_C_mul_X _ _)
  rwa [one_mul] at this

private lemma rightSubst_isHomogeneous (A : Matrix (Fin k) (Fin k) ℝ)
    {p : MvPolynomial (Fin k × Fin k) ℝ} {n : ℕ} (hp : p.IsHomogeneous n) :
    (rightSubst A p).IsHomogeneous n := by
  have := hp.aeval (n := 1) (fun ij : Fin k × Fin k => ∑ l, C (A l ij.2) * X (ij.1, l))
    (fun ij => IsHomogeneous.sum _ _ _ fun l _ => isHomogeneous_C_mul_X _ _)
  rwa [one_mul] at this

/-! ### The projective Zariski closure of a subgroup -/

/-- `g` lies in the projective Zariski closure of `Γ`: every homogeneous polynomial vanishing
on `Γ` vanishes at `g`. -/
private def InProjClosure (Γ : Subgroup (GL (Fin k) ℝ)) (g : GL (Fin k) ℝ) : Prop :=
  ∀ (n : ℕ) (p : MvPolynomial (Fin k × Fin k) ℝ), p.IsHomogeneous n →
    (∀ γ ∈ Γ, matEval (γ : Matrix (Fin k) (Fin k) ℝ) p = 0) →
    matEval (g : Matrix (Fin k) (Fin k) ℝ) p = 0

private lemma inProjClosure_of_mem {Γ : Subgroup (GL (Fin k) ℝ)} {g : GL (Fin k) ℝ}
    (hg : g ∈ Γ) : InProjClosure Γ g :=
  fun _ _ _ hp => hp g hg

private lemma InProjClosure.mul {Γ : Subgroup (GL (Fin k) ℝ)} {a b : GL (Fin k) ℝ}
    (ha : InProjClosure Γ a) (hb : InProjClosure Γ b) : InProjClosure Γ (a * b) := by
  -- first step: `Γ * Z ⊆ Z`
  have step : ∀ γ ∈ Γ, InProjClosure Γ (γ * b) := by
    intro γ hγ n p hp hpΓ
    have := hb n (leftSubst (γ : Matrix (Fin k) (Fin k) ℝ) p) (leftSubst_isHomogeneous _ hp)
      (fun γ' hγ' => by
        rw [matEval_leftSubst, ← Units.val_mul]
        exact hpΓ _ (mul_mem hγ hγ'))
    rwa [matEval_leftSubst, ← Units.val_mul] at this
  intro n p hp hpΓ
  have := ha n (rightSubst (b : Matrix (Fin k) (Fin k) ℝ) p) (rightSubst_isHomogeneous _ hp)
    (fun γ hγ => by
      rw [matEval_rightSubst, ← Units.val_mul]
      exact step γ hγ n p hp hpΓ)
  rwa [matEval_rightSubst, ← Units.val_mul] at this

/-! ### `GL_k(ℝ)` is Zariski dense in the space of matrices -/

/-- The determinant, as a polynomial in the matrix entries. -/
private noncomputable def detPoly (k : ℕ) : MvPolynomial (Fin k × Fin k) ℝ :=
  Matrix.det (Matrix.of fun i j : Fin k => (X (i, j) : MvPolynomial (Fin k × Fin k) ℝ))

private lemma matEval_detPoly (M : Matrix (Fin k) (Fin k) ℝ) : matEval M (detPoly k) = M.det := by
  rw [matEval, detPoly, RingHom.map_det]
  congr 1
  ext i j
  simp

/-- A polynomial in the matrix entries that vanishes at every invertible matrix is zero. -/
lemma eq_zero_of_matEval_GL_eq_zero {p : MvPolynomial (Fin k × Fin k) ℝ}
    (h : ∀ g : GL (Fin k) ℝ, matEval (g : Matrix (Fin k) (Fin k) ℝ) p = 0) : p = 0 := by
  have hD : detPoly k ≠ 0 := by
    intro h0
    have := matEval_detPoly (1 : Matrix (Fin k) (Fin k) ℝ)
    rw [h0] at this
    simp at this
  have : p * detPoly k = 0 := by
    apply eq_zero_of_matEval_eq_zero
    intro M
    rw [matEval_mul, matEval_detPoly]
    by_cases hM : M.det = 0
    · rw [hM, mul_zero]
    · have hMp : matEval M p = 0 := h (Matrix.GeneralLinearGroup.mkOfDetNeZero M hM)
      rw [hMp, zero_mul]
  exact (mul_eq_zero.1 this).resolve_right hD

/-! ### The criterion -/

/-- If every homogeneous polynomial vanishing on the subgroup `Γ` also vanishes at every
invertible symmetric matrix, then `Γ` is projectively Zariski dense. -/
theorem projZariskiDense_of_symm {k : ℕ} (Γ : Subgroup (GL (Fin k) ℝ))
    (h : ∀ (n : ℕ) (p : MvPolynomial (Fin k × Fin k) ℝ), p.IsHomogeneous n →
      (∀ g ∈ Γ, matEval (g : Matrix (Fin k) (Fin k) ℝ) p = 0) →
      ∀ s : GL (Fin k) ℝ, (s : Matrix (Fin k) (Fin k) ℝ).IsSymm →
        matEval (s : Matrix (Fin k) (Fin k) ℝ) p = 0) :
    ProjZariskiDense (Γ : Set (GL (Fin k) ℝ)) := by
  have hall : ∀ g : GL (Fin k) ℝ, InProjClosure Γ g := by
    intro g
    have hg : g ∈ Subgroup.closure {s : GL (Fin k) ℝ | (s : Matrix (Fin k) (Fin k) ℝ).IsSymm} := by
      rw [closure_symm_eq_top]; trivial
    have : InProjClosure Γ g ∧ InProjClosure Γ g⁻¹ := by
      induction hg using Subgroup.closure_induction with
      | mem s hs =>
        refine ⟨fun n p hp hpΓ => h n p hp hpΓ s hs, fun n p hp hpΓ => h n p hp hpΓ s⁻¹ ?_⟩
        rw [Matrix.coe_units_inv]
        exact Matrix.IsSymm.inv hs
      | one =>
        rw [inv_one]
        exact ⟨inProjClosure_of_mem (one_mem Γ), inProjClosure_of_mem (one_mem Γ)⟩
      | mul x y _ _ hx hy =>
        rw [mul_inv_rev]
        exact ⟨hx.1.mul hy.1, hy.2.mul hx.2⟩
      | inv x _ hx =>
        rw [inv_inv]
        exact ⟨hx.2, hx.1⟩
    exact this.1
  intro n p hp hpΓ
  exact eq_zero_of_matEval_GL_eq_zero fun g => hall g n p hp hpΓ

end RationalBilliards
