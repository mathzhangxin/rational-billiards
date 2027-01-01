/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Basic.CauchyBinet
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Volumes of `l`-frames, logarithmic Jacobians and norms of exterior powers

An `l`-frame in `ℝ^d` is a matrix `P : Matrix (Fin d) (Fin l) ℝ`, whose columns span a plane of
dimension at most `l`.  Everything here is expressed through the Gram determinant
`gramDet P = det (Pᵀ P)`, the square of the `l`-dimensional volume of the frame; no exterior
algebra is used.

* `gramDet_nonneg`, `gramDet_pos_iff`: the squared volume is nonnegative, and positive exactly
  when the frame is injective (its columns are linearly independent);
* `gramDet_mul_right`: a change of frame `c` multiplies the squared volume by `det c ^ 2`;
* `det_transpose_mul_sq_le`: the Cauchy–Schwarz inequality
  `det (Qᵀ P) ^ 2 ≤ gramDet Q * gramDet P` (Cauchy–Binet and the Cauchy–Schwarz inequality for
  the maximal minors);
* `logJac A P`: the logarithm of the factor by which `A` multiplies the volume of the frame `P`.
* `extNormSq l A`: the supremum of `gramDet (A * P)` over the frames of volume `1`, that is the
  square of the operator norm of the `l`-th exterior power of `A`.  It satisfies
  `gramDet (A * P) ≤ extNormSq l A * gramDet P` for all frames (`gramDet_mul_le_extNormSq`) and
  is the least such constant (`extNormSq_le_of_forall`); it is submultiplicative
  (`extNormSq_mul_le`), invariant under transposition (`extNormSq_transpose`) and under
  orthogonal matrices on either side, comparable to the volumes of the images of the coordinate
  planes (`extNormSq_le_choose_mul`, `gramDet_submatrix_le_extNormSq`), and unchanged by
  inversion of matrices which are symplectic for a compatible form
  (`extNormSq_inv_of_symplectic`).

**Degenerate cases.**  If `l > d` every frame has `gramDet = 0`, the supremum is over the empty
set and `extNormSq l A = 0`.  If `l = 0` every frame has `gramDet = 1` and `extNormSq 0 A = 1`.
All statements below hold in these cases too.
-/

open Matrix

namespace RationalBilliards

variable {d l : ℕ}

/-! ### Gram determinants -/

/-- the squared volume of the frame `P` -/
def gramDet (P : Matrix (Fin d) (Fin l) ℝ) : ℝ := (P.transpose * P).det

lemma gramDet_nonneg (P : Matrix (Fin d) (Fin l) ℝ) : 0 ≤ gramDet P :=
  det_transpose_mul_self_nonneg P

/-- the squared volume is positive exactly when the columns of the frame are independent -/
lemma gramDet_pos_iff (P : Matrix (Fin d) (Fin l) ℝ) :
    0 < gramDet P ↔ Function.Injective P.mulVec := by
  constructor
  · intro h v w hvw
    have hu : IsUnit (P.transpose * P) :=
      (Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 h.ne')
    refine Matrix.mulVec_injective_iff_isUnit.2 hu ?_
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hvw]
  · intro hinj
    have hu : IsUnit (P.transpose * P).det := by
      rw [← Matrix.isUnit_iff_isUnit_det, ← Matrix.mulVec_injective_iff_isUnit]
      intro v w hvw
      apply hinj
      have h0 : (P.transpose * P).mulVec (v - w) = 0 := by
        rw [Matrix.mulVec_sub, hvw, sub_self]
      rw [← Matrix.conjTranspose_eq_transpose_of_trivial,
        Matrix.conjTranspose_mul_self_mulVec_eq_zero, Matrix.mulVec_sub] at h0
      exact sub_eq_zero.1 h0
    exact lt_of_le_of_ne (gramDet_nonneg P) (Ne.symm hu.ne_zero)

lemma gramDet_mul_right (P : Matrix (Fin d) (Fin l) ℝ) (c : Matrix (Fin l) (Fin l) ℝ) :
    gramDet (P * c) = c.det ^ 2 * gramDet P := by
  have h : (P * c).transpose * (P * c) = c.transpose * (P.transpose * P) * c := by
    rw [Matrix.transpose_mul]
    simp only [Matrix.mul_assoc]
  rw [gramDet, h, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, gramDet]
  ring

/-- Cauchy–Schwarz for the determinant pairing of two frames -/
theorem det_transpose_mul_sq_le (P Q : Matrix (Fin d) (Fin l) ℝ) :
    (Q.transpose * P).det ^ 2 ≤ gramDet Q * gramDet P := by
  have h : (Q.transpose * P).det =
      ∑ S : {S : Finset (Fin d) // S.card = l}, minor Q S * minor P S := by
    rw [det_mul_eq_sum_minors]
    refine Finset.sum_congr rfl fun S _ => ?_
    have h' : Q.transpose.submatrix id (subsetEmb S) =
        (Q.submatrix (subsetEmb S) id).transpose := rfl
    rw [h', Matrix.det_transpose, minor, minor]
  rw [h, gramDet, gramDet, det_transpose_mul_self_eq_sum_sq, det_transpose_mul_self_eq_sum_sq]
  exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _

/-- an orthogonal matrix preserves volumes -/
lemma gramDet_orthogonal_mul {O : Matrix (Fin d) (Fin d) ℝ} (hO : O.transpose * O = 1)
    (P : Matrix (Fin d) (Fin l) ℝ) : gramDet (O * P) = gramDet P := by
  have h : (O * P).transpose * (O * P) = P.transpose * P := by
    rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc O.transpose, hO,
      Matrix.one_mul]
  rw [gramDet, h, gramDet]

/-- a degenerate frame has a degenerate image -/
lemma gramDet_mul_left_eq_zero (A : Matrix (Fin d) (Fin d) ℝ) {P : Matrix (Fin d) (Fin l) ℝ}
    (h : gramDet P = 0) : gramDet (A * P) = 0 := by
  by_contra hne
  have hpos : 0 < gramDet (A * P) := lt_of_le_of_ne (gramDet_nonneg _) (Ne.symm hne)
  have hinj : Function.Injective P.mulVec := fun v w hvw =>
    (gramDet_pos_iff _).1 hpos (by rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hvw])
  exact ((gramDet_pos_iff P).2 hinj).ne' h

/-- an invertible matrix maps nondegenerate frames to nondegenerate frames -/
lemma gramDet_mul_left_pos {A : Matrix (Fin d) (Fin d) ℝ} (hA : IsUnit A.det)
    {P : Matrix (Fin d) (Fin l) ℝ} (hP : Function.Injective P.mulVec) :
    0 < gramDet (A * P) := by
  refine (gramDet_pos_iff _).2 fun v w hvw => hP ?_
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec] at hvw
  exact Matrix.mulVec_injective_iff_isUnit.2 ((Matrix.isUnit_iff_isUnit_det _).2 hA) hvw

/-- a nondegenerate frame can be rescaled to have volume `1` -/
private lemma exists_det_sq_mul_gramDet_eq_one {P : Matrix (Fin d) (Fin l) ℝ}
    (h : 0 < gramDet P) : ∃ c : Matrix (Fin l) (Fin l) ℝ, c.det ^ 2 * gramDet P = 1 := by
  cases l with
  | zero => exact ⟨1, by simp [gramDet]⟩
  | succ n =>
    refine ⟨Matrix.diagonal (Function.update (fun _ => 1) 0 (√(gramDet P))⁻¹), ?_⟩
    rw [Matrix.det_diagonal, Finset.prod_update_of_mem (Finset.mem_univ _)]
    simp only [Finset.prod_const_one, mul_one]
    rw [inv_pow, Real.sq_sqrt h.le, inv_mul_cancel₀ h.ne']

/-! ### The logarithmic Jacobian -/

/-- the logarithmic Jacobian of `A` on the plane spanned by the columns of `P` -/
noncomputable def logJac (A : Matrix (Fin d) (Fin d) ℝ) (P : Matrix (Fin d) (Fin l) ℝ) : ℝ :=
  (Real.log (gramDet (A * P)) - Real.log (gramDet P)) / 2

/-- `logJac A P` is unchanged by a change of frame, provided `A` does not degenerate the
frame `P` (the hypothesis `h` cannot be dropped: `Real.log 0 = 0`). -/
lemma logJac_mul_right_of_imp (A : Matrix (Fin d) (Fin d) ℝ) (P : Matrix (Fin d) (Fin l) ℝ)
    {c : Matrix (Fin l) (Fin l) ℝ} (hc : IsUnit c.det)
    (h : gramDet (A * P) = 0 → gramDet P = 0) : logJac A (P * c) = logJac A P := by
  have hc2 : c.det ^ 2 ≠ 0 := pow_ne_zero 2 hc.ne_zero
  unfold logJac
  rw [← Matrix.mul_assoc, gramDet_mul_right, gramDet_mul_right]
  by_cases hP : gramDet P = 0
  · rw [hP, gramDet_mul_left_eq_zero A hP, mul_zero]
  · rw [Real.log_mul hc2 (fun h0 => hP (h h0)), Real.log_mul hc2 hP]
    ring

/-- it depends only on the plane -/
lemma logJac_mul_right {A : Matrix (Fin d) (Fin d) ℝ} (hA : IsUnit A.det)
    (P : Matrix (Fin d) (Fin l) ℝ) {c : Matrix (Fin l) (Fin l) ℝ} (hc : IsUnit c.det) :
    logJac A (P * c) = logJac A P := by
  refine logJac_mul_right_of_imp A P hc fun h0 => ?_
  by_contra hne
  have hpos : 0 < gramDet P := lt_of_le_of_ne (gramDet_nonneg _) (Ne.symm hne)
  exact (gramDet_mul_left_pos hA ((gramDet_pos_iff P).1 hpos)).ne' h0

/-! ### The norm of the exterior power -/

/-- the square of the norm of the `l`-th exterior power of `A`: the supremum of the squared
volume distortion over all `l`-frames -/
noncomputable def extNormSq (l : ℕ) (A : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  sSup {r : ℝ | ∃ P : Matrix (Fin d) (Fin l) ℝ, gramDet P = 1 ∧ r = gramDet (A * P)}

lemma extNormSq_bddAbove (A : Matrix (Fin d) (Fin d) ℝ) :
    BddAbove {r : ℝ | ∃ P : Matrix (Fin d) (Fin l) ℝ, gramDet P = 1 ∧ r = gramDet (A * P)} := by
  refine ⟨(d.choose l : ℝ) * ∑ S : {S : Finset (Fin d) // S.card = l},
    gramDet (A.submatrix id (subsetEmb S)), ?_⟩
  rintro r ⟨P, hP, rfl⟩
  have h := det_gram_mul_le A P (M := ∑ S : {S : Finset (Fin d) // S.card = l},
    gramDet (A.submatrix id (subsetEmb S))) fun S =>
      Finset.single_le_sum (f := fun S : {S : Finset (Fin d) // S.card = l} =>
        gramDet (A.submatrix id (subsetEmb S))) (fun T _ => gramDet_nonneg _)
        (Finset.mem_univ S)
  have h' : gramDet (A * P) ≤ (d.choose l : ℝ) * (∑ S : {S : Finset (Fin d) // S.card = l},
      gramDet (A.submatrix id (subsetEmb S))) * gramDet P := h
  rwa [hP, mul_one] at h'

lemma extNormSq_nonneg (A : Matrix (Fin d) (Fin d) ℝ) : 0 ≤ extNormSq l A := by
  refine Real.sSup_nonneg ?_
  rintro r ⟨P, -, rfl⟩
  exact gramDet_nonneg _

/-- the defining inequality, for all frames -/
theorem gramDet_mul_le_extNormSq (A : Matrix (Fin d) (Fin d) ℝ) (P : Matrix (Fin d) (Fin l) ℝ) :
    gramDet (A * P) ≤ extNormSq l A * gramDet P := by
  rcases (gramDet_nonneg P).eq_or_lt with h0 | hpos
  · rw [← h0, mul_zero, gramDet_mul_left_eq_zero A h0.symm]
  · obtain ⟨c, hc⟩ := exists_det_sq_mul_gramDet_eq_one hpos
    have hmem : gramDet (A * (P * c)) ≤ extNormSq l A :=
      le_csSup (extNormSq_bddAbove A) ⟨P * c, by rw [gramDet_mul_right, hc], rfl⟩
    rw [← Matrix.mul_assoc, gramDet_mul_right] at hmem
    calc gramDet (A * P) = c.det ^ 2 * gramDet (A * P) * gramDet P := by
          rw [mul_right_comm, hc, one_mul]
      _ ≤ extNormSq l A * gramDet P := mul_le_mul_of_nonneg_right hmem hpos.le

/-- `extNormSq l A` is the least constant in `gramDet_mul_le_extNormSq` -/
theorem extNormSq_le_of_forall {A : Matrix (Fin d) (Fin d) ℝ} {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ P : Matrix (Fin d) (Fin l) ℝ, gramDet (A * P) ≤ M * gramDet P) :
    extNormSq l A ≤ M := by
  refine Real.sSup_le ?_ hM
  rintro r ⟨P, hP, rfl⟩
  have h' := h P
  rwa [hP, mul_one] at h'

/-- comparison with the coordinate planes (the estimate used for the growth lemma) -/
theorem extNormSq_le_choose_mul {A : Matrix (Fin d) (Fin d) ℝ} {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ S : {S : Finset (Fin d) // S.card = l}, gramDet (A.submatrix id (subsetEmb S)) ≤ M) :
    extNormSq l A ≤ (d.choose l : ℝ) * M :=
  extNormSq_le_of_forall (mul_nonneg (Nat.cast_nonneg _) hM) fun P => det_gram_mul_le A P h

/-- the image of a coordinate plane has squared volume at most `extNormSq l A` -/
theorem gramDet_submatrix_le_extNormSq (A : Matrix (Fin d) (Fin d) ℝ)
    (S : {S : Finset (Fin d) // S.card = l}) :
    gramDet (A.submatrix id (subsetEmb S)) ≤ extNormSq l A := by
  have hE : A.submatrix id (subsetEmb S) =
      A * (1 : Matrix (Fin d) (Fin d) ℝ).submatrix id (subsetEmb S) := by
    ext i j
    simp [Matrix.mul_apply, Matrix.one_apply]
  have h1 : gramDet ((1 : Matrix (Fin d) (Fin d) ℝ).submatrix id (subsetEmb S)) = 1 := by
    have h : ((1 : Matrix (Fin d) (Fin d) ℝ).submatrix id (subsetEmb S)).transpose *
        (1 : Matrix (Fin d) (Fin d) ℝ).submatrix id (subsetEmb S) = 1 := by
      ext i j
      simp [Matrix.mul_apply, Matrix.one_apply, (subsetEmb_injective S).eq_iff]
    rw [gramDet, h, Matrix.det_one]
  have h2 := gramDet_mul_le_extNormSq A
    ((1 : Matrix (Fin d) (Fin d) ℝ).submatrix id (subsetEmb S))
  rwa [h1, mul_one, ← hE] at h2

theorem extNormSq_mul_le (A B : Matrix (Fin d) (Fin d) ℝ) :
    extNormSq l (A * B) ≤ extNormSq l A * extNormSq l B := by
  refine extNormSq_le_of_forall (mul_nonneg (extNormSq_nonneg A) (extNormSq_nonneg B))
    fun P => ?_
  calc gramDet (A * B * P) = gramDet (A * (B * P)) := by rw [Matrix.mul_assoc]
    _ ≤ extNormSq l A * gramDet (B * P) := gramDet_mul_le_extNormSq A _
    _ ≤ extNormSq l A * (extNormSq l B * gramDet P) :=
        mul_le_mul_of_nonneg_left (gramDet_mul_le_extNormSq B P) (extNormSq_nonneg A)
    _ = extNormSq l A * extNormSq l B * gramDet P := by ring

private lemma extNormSq_transpose_le (A : Matrix (Fin d) (Fin d) ℝ) :
    extNormSq l A.transpose ≤ extNormSq l A := by
  refine extNormSq_le_of_forall (extNormSq_nonneg A) fun P => ?_
  obtain ⟨Q, hQ⟩ : ∃ Q : Matrix (Fin d) (Fin l) ℝ, Q = A.transpose * P := ⟨_, rfl⟩
  rw [← hQ]
  have hQt : Q.transpose = P.transpose * A := by
    rw [hQ, Matrix.transpose_mul, Matrix.transpose_transpose]
  have h1 : gramDet Q = (P.transpose * (A * Q)).det := by
    rw [gramDet, hQt, Matrix.mul_assoc]
  have h2 := det_transpose_mul_sq_le (A * Q) P
  rw [← h1] at h2
  have h3 := mul_le_mul_of_nonneg_left (gramDet_mul_le_extNormSq A Q) (gramDet_nonneg P)
  rcases (gramDet_nonneg Q).eq_or_lt with h0 | hpos
  · rw [← h0]
    exact mul_nonneg (extNormSq_nonneg A) (gramDet_nonneg P)
  · have h4 : gramDet Q * gramDet Q ≤ extNormSq l A * gramDet P * gramDet Q := by
      calc gramDet Q * gramDet Q = gramDet Q ^ 2 := (sq _).symm
        _ ≤ gramDet P * gramDet (A * Q) := h2
        _ ≤ gramDet P * (extNormSq l A * gramDet Q) := h3
        _ = extNormSq l A * gramDet P * gramDet Q := by ring
    exact le_of_mul_le_mul_right h4 hpos

/-- duality: the norm of the exterior power of the transpose -/
theorem extNormSq_transpose (A : Matrix (Fin d) (Fin d) ℝ) :
    extNormSq l A.transpose = extNormSq l A := by
  refine le_antisymm (extNormSq_transpose_le A) ?_
  have h := extNormSq_transpose_le (l := l) A.transpose
  rwa [Matrix.transpose_transpose] at h

theorem extNormSq_orthogonal_mul {O : Matrix (Fin d) (Fin d) ℝ} (hO : O.transpose * O = 1)
    (A : Matrix (Fin d) (Fin d) ℝ) : extNormSq l (O * A) = extNormSq l A := by
  simp only [extNormSq, Matrix.mul_assoc, gramDet_orthogonal_mul hO]

private lemma extNormSq_mul_orthogonal_le {O : Matrix (Fin d) (Fin d) ℝ}
    (hO : O.transpose * O = 1) (A : Matrix (Fin d) (Fin d) ℝ) :
    extNormSq l (A * O) ≤ extNormSq l A := by
  refine extNormSq_le_of_forall (extNormSq_nonneg A) fun P => ?_
  have h := gramDet_mul_le_extNormSq A (O * P)
  rwa [gramDet_orthogonal_mul hO, ← Matrix.mul_assoc] at h

theorem extNormSq_mul_orthogonal {O : Matrix (Fin d) (Fin d) ℝ} (hO : O.transpose * O = 1)
    (A : Matrix (Fin d) (Fin d) ℝ) : extNormSq l (A * O) = extNormSq l A := by
  have hO' : O * O.transpose = 1 := mul_eq_one_comm.1 hO
  refine le_antisymm (extNormSq_mul_orthogonal_le hO A) ?_
  have h := extNormSq_mul_orthogonal_le (l := l) (O := O.transpose)
    (by rw [Matrix.transpose_transpose]; exact hO') (A * O)
  rwa [Matrix.mul_assoc, hO', Matrix.mul_one] at h

/-- symplectic matrices (for a compatible form: `J` orthogonal) and their inverses have the
same exterior norms -/
theorem extNormSq_inv_of_symplectic {J A : Matrix (Fin d) (Fin d) ℝ}
    (hJ : J.transpose * J = 1) (hA : A.transpose * J * A = J) :
    extNormSq l A⁻¹ = extNormSq l A := by
  have hJ' : J * J.transpose = 1 := mul_eq_one_comm.1 hJ
  have hinv : A⁻¹ = J.transpose * A.transpose * J := by
    apply Matrix.inv_eq_left_inv
    rw [Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc A.transpose, hA, hJ]
  rw [hinv, extNormSq_mul_orthogonal hJ,
    extNormSq_orthogonal_mul (by rw [Matrix.transpose_transpose]; exact hJ'),
    extNormSq_transpose]

end RationalBilliards
