/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# Projective Zariski density in `GL_k(ℝ)`

Section 3 of the paper ("Simplicity by transport on a repeated Lyapunov block") uses subgroups of
`PGL_k(ℝ)` that are Zariski dense.  A subset `Γ ⊆ GL_k(ℝ)` has Zariski dense image in `PGL_k(ℝ)`
exactly when the cone `ℝ^× Γ` is Zariski dense in `GL_k(ℝ)`, i.e. when every polynomial in the
matrix entries that vanishes on `ℝ^× Γ` vanishes identically.  A polynomial vanishes on a cone
exactly when each of its homogeneous components does, so this is the condition

* `ProjZariskiDense Γ` — every *homogeneous* polynomial in the `k²` matrix entries that vanishes
  on `Γ` is zero.

`matEval M p` is the value of the polynomial `p` at the matrix `M`.
-/

open MvPolynomial

namespace RationalBilliards

variable {k : ℕ}

/-- The value at the matrix `M` of a polynomial in the matrix entries. -/
noncomputable def matEval (M : Matrix (Fin k) (Fin k) ℝ) (p : MvPolynomial (Fin k × Fin k) ℝ) :
    ℝ :=
  MvPolynomial.eval (fun ij : Fin k × Fin k => M ij.1 ij.2) p

/-- `Γ ⊆ GL_k(ℝ)` has Zariski dense image in `PGL_k(ℝ)`: every homogeneous polynomial in the
matrix entries that vanishes on `Γ` is zero. -/
def ProjZariskiDense (Γ : Set (GL (Fin k) ℝ)) : Prop :=
  ∀ (n : ℕ) (p : MvPolynomial (Fin k × Fin k) ℝ), p.IsHomogeneous n →
    (∀ g ∈ Γ, matEval (g : Matrix (Fin k) (Fin k) ℝ) p = 0) → p = 0

@[simp] lemma matEval_zero (M : Matrix (Fin k) (Fin k) ℝ) : matEval M 0 = 0 := by
  simp [matEval]

@[simp] lemma matEval_add (M : Matrix (Fin k) (Fin k) ℝ) (p q : MvPolynomial (Fin k × Fin k) ℝ) :
    matEval M (p + q) = matEval M p + matEval M q := by
  simp [matEval]

@[simp] lemma matEval_mul (M : Matrix (Fin k) (Fin k) ℝ) (p q : MvPolynomial (Fin k × Fin k) ℝ) :
    matEval M (p * q) = matEval M p * matEval M q := by
  simp [matEval]

@[simp] lemma matEval_sub (M : Matrix (Fin k) (Fin k) ℝ) (p q : MvPolynomial (Fin k × Fin k) ℝ) :
    matEval M (p - q) = matEval M p - matEval M q := by
  simp [matEval]

@[simp] lemma matEval_C (M : Matrix (Fin k) (Fin k) ℝ) (c : ℝ) :
    matEval M (C c) = c := by
  simp [matEval]

@[simp] lemma matEval_X (M : Matrix (Fin k) (Fin k) ℝ) (ij : Fin k × Fin k) :
    matEval M (X ij) = M ij.1 ij.2 := by
  simp [matEval]

lemma matEval_sum {ι : Type*} (M : Matrix (Fin k) (Fin k) ℝ) (s : Finset ι)
    (f : ι → MvPolynomial (Fin k × Fin k) ℝ) :
    matEval M (∑ i ∈ s, f i) = ∑ i ∈ s, matEval M (f i) := by
  simp [matEval]

lemma matEval_prod {ι : Type*} (M : Matrix (Fin k) (Fin k) ℝ) (s : Finset ι)
    (f : ι → MvPolynomial (Fin k × Fin k) ℝ) :
    matEval M (∏ i ∈ s, f i) = ∏ i ∈ s, matEval M (f i) := by
  simp [matEval]

/-- A polynomial in the matrix entries that vanishes at every matrix is zero. -/
lemma eq_zero_of_matEval_eq_zero {p : MvPolynomial (Fin k × Fin k) ℝ}
    (h : ∀ M : Matrix (Fin k) (Fin k) ℝ, matEval M p = 0) : p = 0 := by
  apply MvPolynomial.funext
  intro x
  have := h (Matrix.of fun i j => x (i, j))
  simpa [matEval] using this

end RationalBilliards
