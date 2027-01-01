/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec08_Matching.LinearStrips

/-!
# Volumes of transported planes

Paper, tex 3634–3642 ("At a retained hit the determinant of `T` on `D` is comparable to
`Jac(T|_P)`, by bounded graph slopes and the identity on `S`.  Symplectic duality between `V_a/P`
and `F` identifies this last volume with `Jac(T|_F)`, up to compact constants").

* `gram_ratio`: if `T F = F' Δ` for frames `F, F'` of the two planes, then
  `vol(TM)² vol(F)² = vol(M)² vol(F')² det Δ²` for every frame `M` of the plane of `F`;
* `gram_le`, `le_gram`: volumes from upper and lower bounds of `|M v|`.
-/

open Matrix

namespace RationalBilliards
namespace Sat14Com

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] {d m : ℕ}

/-- squared volume of a frame with any finite index type -/
noncomputable def gd (M : Matrix (Fin d) ι ℝ) : ℝ := (M.transpose * M).det

lemma gd_fin (M : Matrix (Fin d) (Fin m) ℝ) : gd M = gramDet M := rfl

lemma gd_mul (M : Matrix (Fin d) ι ℝ) (C : Matrix ι ι ℝ) : gd (M * C) = C.det ^ 2 * gd M := by
  have e : (M * C).transpose * (M * C) = C.transpose * (M.transpose * M) * C := by
    simp only [transpose_mul, Matrix.mul_assoc]
  rw [gd, e, det_mul, det_mul, det_transpose, gd]; ring

lemma gd_submatrix (M : Matrix (Fin d) ι ℝ) (e : κ ≃ ι) : gd (M.submatrix id e) = gd M := by
  have : (M.submatrix id e).transpose * M.submatrix id e = (M.transpose * M).submatrix e e := by
    ext i j; simp [Matrix.mul_apply]
  rw [gd, this, det_submatrix_equiv_self]; rfl

/-- **Volume of the transported plane, read in frames** (tex 3638–3642) -/
theorem gram_ratio (T : Matrix (Fin d) (Fin d) ℝ) (F F' : Matrix (Fin d) ι ℝ) (Δ : Matrix ι ι ℝ)
    (h : T * F = F' * Δ) (M : Matrix (Fin d) κ ℝ) (e : κ ≃ ι) (C : Matrix ι κ ℝ)
    (hM : M = F * C) : gd (T * M) * gd F = gd M * gd F' * Δ.det ^ 2 := by
  set C' : Matrix ι ι ℝ := C.submatrix id e.symm
  have hC : C = C'.submatrix id e := by ext i j; simp [C']
  have h1 : M = (F * C').submatrix id e := by
    rw [hM, hC]; ext i j; simp [Matrix.mul_apply]
  have h2 : T * M = (T * F * C').submatrix id e := by
    rw [h1, Matrix.mul_assoc]; ext i j; simp [Matrix.mul_apply]
  rw [h2, h1, gd_submatrix, gd_submatrix, gd_mul, gd_mul, h, gd_mul]; ring

/-- the volume of `[M | N]` for orthogonal blocks -/
lemma gd_fromCols (M : Matrix (Fin d) ι ℝ) (N : Matrix (Fin d) κ ℝ) (h : N.transpose * M = 0) :
    gd (fromCols M N) = gd M * gd N := by
  have h' : M.transpose * N = 0 := by
    have := congrArg transpose h
    rwa [transpose_mul, transpose_transpose, transpose_zero] at this
  rw [gd, transpose_fromCols, fromRows_mul_fromCols, h, h', det_fromBlocks_zero₂₁]; rfl

lemma gd_sq (M : Matrix (Fin d) ι ℝ) (e : Fin d ≃ ι) :
    gd M = (M.submatrix id e).det ^ 2 := by
  rw [← gd_submatrix M e, gd, det_mul, det_transpose]; ring

/-- **Symplectic duality for volumes** (tex 3639–3642): the planes are the kernels of `E`, `E'` and
the equations are transported by `Cᵀ E' T = E` -/
theorem gram_dual {k : ℕ} (T : Matrix (Fin d) (Fin d) ℝ) (hT : T.det ^ 2 = 1)
    (M : Matrix (Fin d) (Fin m) ℝ) (E E' : Matrix (Fin k) (Fin d) ℝ) (C : Matrix (Fin k) (Fin k) ℝ)
    (hd : m + k = d) (hM : E * M = 0) (hTM : E' * (T * M) = 0)
    (hC : C.transpose * (E' * T) = E) (hE : 0 < gd E.transpose) (hG : 0 < gd (T * M)) :
    gd (T * M) * gd E.transpose = gd M * gd E'.transpose * C.det ^ 2 := by
  set X := fromCols M E.transpose
  set Y := fromCols (T * M) E'.transpose
  have e : Fin d ≃ Fin m ⊕ Fin k := (finCongr hd.symm).trans finSumFinEquiv.symm
  have hX : gd X = gd M * gd E.transpose := gd_fromCols _ _ (by rwa [transpose_transpose])
  have hY : gd Y = gd (T * M) * gd E'.transpose :=
    gd_fromCols _ _ (by rwa [transpose_transpose])
  have hYX : (Y.transpose * (T * X)).det = gd (T * M) * (E' * T * E.transpose).det := by
    have h1 : Y.transpose * (T * X) = fromBlocks ((T * M).transpose * (T * M))
        ((T * M).transpose * (T * E.transpose)) 0 (E' * T * E.transpose) := by
      rw [show T * X = fromCols (T * M) (T * E.transpose) from mul_fromCols _ _ _,
        transpose_fromCols, fromRows_mul_fromCols, transpose_transpose, hTM, Matrix.mul_assoc E']
    rw [h1, det_fromBlocks_zero₂₁]; rfl
  have hc : C.det * (E' * T * E.transpose).det = gd E.transpose := by
    rw [← det_transpose C, ← det_mul, ← Matrix.mul_assoc, hC, gd, transpose_transpose]
  have hsq : (Y.transpose * (T * X)).det ^ 2 = gd Y * gd X := by
    have h1 : (Y.transpose * (T * X)).submatrix e e =
        (Y.submatrix id e).transpose * (T * X.submatrix id e) := by
      ext i j; simp [Matrix.mul_apply]
    rw [← det_submatrix_equiv_self e, h1, det_mul, det_mul, det_transpose, gd_sq Y e, gd_sq X e]
    linear_combination (Y.submatrix id e).det ^ 2 * (X.submatrix id e).det ^ 2 * hT
  rw [hYX, hX, hY] at hsq
  set a := gd (T * M)
  set b := gd E.transpose
  set c := (E' * T * E.transpose).det
  have h3 : a * b * (a * b) = a * b * (gd M * gd E'.transpose * C.det ^ 2) := by
    calc a * b * (a * b) = (a * c) ^ 2 * C.det ^ 2 := by rw [← hc]; ring
      _ = _ := by rw [hsq]; ring
  exact mul_left_cancel₀ (mul_pos hG hE).ne' h3

lemma gd_one : gd (1 : Matrix (Fin d) (Fin d) ℝ) = 1 := by simp [gd]

/-- upper bound of a volume -/
theorem gram_le (M : Matrix (Fin d) ι ℝ) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ v, (M *ᵥ v) ⬝ᵥ (M *ᵥ v) ≤ c ^ 2 * (v ⬝ᵥ v)) : gd M ≤ c ^ (2 * Fintype.card ι) := by
  set e := (Fintype.equivFin ι).symm
  have h1 := gramDet_mul_le_of_opNorm (M.submatrix id e)
    (1 : Matrix (Fin (Fintype.card ι)) (Fin (Fintype.card ι)) ℝ) hc
    fun v => by
      have h2 := h (v ∘ e.symm)
      have h3 : M.submatrix id e *ᵥ v = M *ᵥ (v ∘ e.symm) := by
        ext i
        simp only [mulVec, dotProduct, submatrix_apply, id, Function.comp_apply]
        exact Fintype.sum_equiv e _ _ fun x => by simp
      have h4 : (v ∘ e.symm) ⬝ᵥ (v ∘ e.symm) = v ⬝ᵥ v :=
        Fintype.sum_equiv e.symm _ _ fun x => rfl
      rw [h3, ← h4]; exact h2
  rwa [Matrix.mul_one, ← gd_fin, ← gd_fin, gd_submatrix, gd_one, mul_one] at h1

/-- lower bound of a volume -/
theorem le_gram (M : Matrix (Fin d) ι ℝ) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ v, c ^ 2 * (v ⬝ᵥ v) ≤ (M *ᵥ v) ⬝ᵥ (M *ᵥ v)) : c ^ (2 * Fintype.card ι) ≤ gd M := by
  set e := (Fintype.equivFin ι).symm
  have h1 := le_gramDet_mul_of_lower (M.submatrix id e)
    (1 : Matrix (Fin (Fintype.card ι)) (Fin (Fintype.card ι)) ℝ) hc
    fun v => by
      have h2 := h (v ∘ e.symm)
      have h3 : M.submatrix id e *ᵥ v = M *ᵥ (v ∘ e.symm) := by
        ext i
        simp only [mulVec, dotProduct, submatrix_apply, id, Function.comp_apply]
        exact Fintype.sum_equiv e _ _ fun x => by simp
      have h4 : (v ∘ e.symm) ⬝ᵥ (v ∘ e.symm) = v ⬝ᵥ v :=
        Fintype.sum_equiv e.symm _ _ fun x => rfl
      rw [h3, ← h4]; exact h2
  rwa [Matrix.mul_one, ← gd_fin, ← gd_fin, gd_submatrix, gd_one, mul_one] at h1

end Sat14Com
end RationalBilliards
