/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Basic.SingularPlanes
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# Volumes of hyperplanes of a `k`-plane

For a `k`-frame `X` (a `d × k` matrix), the `(k-1)`-vectors of the plane spanned by its columns
are parametrised by covectors `φ ∈ ℝ^k` (`∧^{k-1} F ≅ F^*`): the `(k-1)`-vector dual to `φ` has
squared norm `hypVolSq X φ = φᵀ adj(XᵀX) φ`.  This file contains the deterministic linear
algebra of this quantity used in the two-interval estimate.

* `hypVolSq_mul_gramDet` (**the hyperplane formula**): if the columns of the `k × (k-1)` matrix
  `H` are annihilated by `φ`, then `hypVolSq X φ * gramDet H = (φ ⬝ᵥ φ) * gramDet (X * H)`.
  Proof: let `M = [H | φ]` and `r` the last row of `adj M` (the generalised cross product of the
  columns of `H`).  The `(last, last)` entry of `adj (Mᵀ XᵀX M) = adj M * adj (XᵀX) * (adj M)ᵀ`
  is on the one hand `gramDet (X * H)` and on the other hand `rᵀ adj(XᵀX) r`; moreover
  `det M ^ 2 = (φ ⬝ᵥ φ) * gramDet H` and `(φ ⬝ᵥ φ) r = det M • φ` when `det M ≠ 0`.
* `hypFrame`, `vecMul_hypFrame`, `gramDet_hypFrame`: an explicit frame of the hyperplane `φ^⊥`.
* `hypVolSq_nonneg`, `hypVolSq_smul`, `sqrt_hypVolSq_add_le`: `sqrt ∘ hypVolSq X` is a seminorm.
* `hypVolSq_mul_left`: transport by a square matrix.
* `gramDet_mul_dotProduct_le_hypVolSq`, `hypVolSq_le_extNormSq`: the two bounds
  `vol_k(T P)² ‖φ‖² / ‖T‖² ≤ hypVolSq (T P) φ ≤ ‖∧^{k-1} T‖² ‖φ‖²` for an orthonormal frame `P`.
* `pencil_small_set`: the parameters `b` for which `v + b w` is small form a short interval.
-/

open Matrix

namespace RationalBilliards

/-- the squared norm of the `(k-1)`-vector of the frame `X` dual to the covector `φ` -/
def hypVolSq {d k : ℕ} (X : Matrix (Fin d) (Fin k) ℝ) (φ : Fin k → ℝ) : ℝ :=
  φ ⬝ᵥ ((X.transpose * X).adjugate.mulVec φ)

@[simp]
lemma hypVolSq_zero {d k : ℕ} (X : Matrix (Fin d) (Fin k) ℝ) : hypVolSq X 0 = 0 := by
  simp [hypVolSq]

lemma hypVolSq_smul {d k : ℕ} (X : Matrix (Fin d) (Fin k) ℝ) (a : ℝ) (φ : Fin k → ℝ) :
    hypVolSq X (a • φ) = a ^ 2 * hypVolSq X φ := by
  simp only [hypVolSq, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]
  ring

/-- a degenerate frame has a degenerate image (rectangular version) -/
lemma gramDet_mul_eq_zero {d k l : ℕ} (X : Matrix (Fin d) (Fin k) ℝ)
    {H : Matrix (Fin k) (Fin l) ℝ} (h : gramDet H = 0) : gramDet (X * H) = 0 := by
  by_contra hne
  have hpos : 0 < gramDet (X * H) := lt_of_le_of_ne (gramDet_nonneg _) (Ne.symm hne)
  have hinj : Function.Injective H.mulVec := fun v w hvw =>
    (gramDet_pos_iff _).1 hpos (by rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hvw])
  exact ((gramDet_pos_iff H).2 hinj).ne' h

/-! ### The hyperplane formula -/

/-- the square matrix `[H | φ]` -/
private def border {l : ℕ} (H : Matrix (Fin (l + 1)) (Fin l) ℝ) (φ : Fin (l + 1) → ℝ) :
    Matrix (Fin (l + 1)) (Fin (l + 1)) ℝ :=
  Matrix.of fun i j => Fin.lastCases (motive := fun _ => ℝ) (φ i) (fun q => H i q) j

private lemma border_last {l : ℕ} (H : Matrix (Fin (l + 1)) (Fin l) ℝ) (φ : Fin (l + 1) → ℝ)
    (i : Fin (l + 1)) : border H φ i (Fin.last l) = φ i := by
  simp [border]

private lemma border_castSucc {l : ℕ} (H : Matrix (Fin (l + 1)) (Fin l) ℝ)
    (φ : Fin (l + 1) → ℝ) (i : Fin (l + 1)) (q : Fin l) :
    border H φ i (Fin.castSucc q) = H i q := by
  simp [border]

private lemma det_of_last_row {l : ℕ} (A : Matrix (Fin (l + 1)) (Fin (l + 1)) ℝ)
    (h : ∀ q : Fin l, A (Fin.last l) (Fin.castSucc q) = 0) :
    A.det = A (Fin.last l) (Fin.last l) * (A.submatrix Fin.castSucc Fin.castSucc).det := by
  rw [Matrix.det_succ_row A (Fin.last l), Fin.sum_univ_castSucc]
  simp [h, Fin.succAbove_last, ← two_mul, pow_mul]

private lemma adjugate_last_last {l : ℕ} (A : Matrix (Fin (l + 1)) (Fin (l + 1)) ℝ) :
    A.adjugate (Fin.last l) (Fin.last l) = (A.submatrix Fin.castSucc Fin.castSucc).det := by
  rw [Matrix.adjugate_fin_succ_eq_det_submatrix]
  simp [Fin.succAbove_last, ← two_mul, pow_mul]

private lemma mul_mul_transpose_apply_self {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ)
    (i : Fin n) : (A * B * A.transpose) i i = (A i) ⬝ᵥ (B.mulVec (A i)) := by
  rw [Matrix.dotProduct_mulVec]
  rfl

private lemma hypVolSq_mul_gramDet_aux {d l : ℕ} (X : Matrix (Fin d) (Fin (l + 1)) ℝ)
    (φ : Fin (l + 1) → ℝ) (H : Matrix (Fin (l + 1)) (Fin l) ℝ)
    (hH : Matrix.vecMul φ H = 0) :
    hypVolSq X φ * gramDet H = (φ ⬝ᵥ φ) * gramDet (X * H) := by
  obtain ⟨M, hM⟩ : ∃ M, M = border H φ := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r : Fin (l + 1) → ℝ, r = M.adjugate (Fin.last l) := ⟨_, rfl⟩
  have hlast : ∀ i, M i (Fin.last l) = φ i := fun i => by rw [hM, border_last]
  have hcs : ∀ i q, M i (Fin.castSucc q) = H i q := fun i q => by rw [hM, border_castSucc]
  have hH' : ∀ q, ∑ i, φ i * H i q = 0 := fun q => congrFun hH q
  -- `det M ^ 2 = ‖φ‖² vol(H)²`
  have h1 : M.det * M.det = (φ ⬝ᵥ φ) * gramDet H := by
    have e : (M.transpose * M).det = M.det * M.det := by
      rw [Matrix.det_mul, Matrix.det_transpose]
    have h0 : ∀ q : Fin l, (M.transpose * M) (Fin.last l) (Fin.castSucc q) = 0 := fun q => by
      simp only [Matrix.mul_apply, Matrix.transpose_apply, hlast, hcs]
      exact hH' q
    have e1 : (M.transpose * M) (Fin.last l) (Fin.last l) = φ ⬝ᵥ φ := by
      simp only [Matrix.mul_apply, Matrix.transpose_apply, hlast, dotProduct]
    have e2 : (M.transpose * M).submatrix Fin.castSucc Fin.castSucc = H.transpose * H := by
      ext p q
      simp only [Matrix.submatrix_apply, Matrix.mul_apply, Matrix.transpose_apply, hcs]
    rw [← e, det_of_last_row _ h0, e1, e2, gramDet]
  -- `vol(X H)² = rᵀ adj(XᵀX) r`
  have h2 : gramDet (X * H) = hypVolSq X r := by
    have hN : (X * M).transpose * (X * M) = M.transpose * (X.transpose * X) * M := by
      rw [Matrix.transpose_mul]
      simp only [Matrix.mul_assoc]
    have hsub : ((X * M).transpose * (X * M)).submatrix Fin.castSucc Fin.castSucc =
        (X * H).transpose * (X * H) := by
      ext p q
      simp only [Matrix.submatrix_apply, Matrix.mul_apply, Matrix.transpose_apply, hcs]
    rw [gramDet, ← hsub, ← adjugate_last_last, hN, Matrix.adjugate_mul_distrib,
      Matrix.adjugate_mul_distrib, ← Matrix.adjugate_transpose, ← Matrix.mul_assoc,
      mul_mul_transpose_apply_self, hypVolSq, hr]
  -- `r` and `φ` are proportional
  have h3 : M.det • ((φ ⬝ᵥ φ) • r - M.det • φ) = 0 := by
    have hrM : Matrix.vecMul r M = M.det • Pi.single (Fin.last l) 1 := by
      ext j
      have h := congrFun (congrFun (Matrix.adjugate_mul M) (Fin.last l)) j
      rw [Matrix.mul_apply] at h
      simp only [Matrix.vecMul, dotProduct, hr, h, Matrix.smul_apply, Matrix.one_apply,
        Pi.smul_apply, Pi.single_apply, eq_comm]
    have hφM : Matrix.vecMul φ M = (φ ⬝ᵥ φ) • Pi.single (Fin.last l) 1 := by
      ext j
      refine Fin.lastCases ?_ (fun q => ?_) j
      · simp [Matrix.vecMul, dotProduct, hlast]
      · simp [Matrix.vecMul, dotProduct, hcs, hH' q]
    have hv : Matrix.vecMul ((φ ⬝ᵥ φ) • r - M.det • φ) M = 0 := by
      rw [Matrix.sub_vecMul, Matrix.smul_vecMul, Matrix.smul_vecMul, hrM, hφM, smul_smul,
        smul_smul, mul_comm, sub_self]
    have h := congrArg (fun u => Matrix.vecMul u M.adjugate) hv
    simp only [Matrix.vecMul_vecMul, Matrix.mul_adjugate, Matrix.vecMul_smul,
      Matrix.vecMul_one, Matrix.zero_vecMul] at h
    exact h
  by_cases hD : M.det = 0
  · have h0 : (φ ⬝ᵥ φ) * gramDet H = 0 := by rw [← h1, hD, mul_zero]
    rcases mul_eq_zero.1 h0 with ha | hg
    · have hφ : φ = 0 := dotProduct_self_eq_zero.1 ha
      rw [ha, hφ, hypVolSq_zero, zero_mul, zero_mul]
    · rw [hg, gramDet_mul_eq_zero X hg, mul_zero, mul_zero]
  · have h4 : (φ ⬝ᵥ φ) • r = M.det • φ :=
      sub_eq_zero.1 ((smul_eq_zero.1 h3).resolve_left hD)
    have ha : φ ⬝ᵥ φ ≠ 0 := by
      intro ha
      rw [ha, zero_mul] at h1
      exact hD (mul_self_eq_zero.1 h1)
    have h5 : (φ ⬝ᵥ φ) ^ 2 * gramDet (X * H) = M.det ^ 2 * hypVolSq X φ := by
      rw [h2, ← hypVolSq_smul, ← hypVolSq_smul, h4]
    have h6 : (φ ⬝ᵥ φ) * ((φ ⬝ᵥ φ) * gramDet (X * H) - hypVolSq X φ * gramDet H) = 0 := by
      linear_combination h5 + hypVolSq X φ * h1
    have h7 := (mul_eq_zero.1 h6).resolve_left ha
    linarith

/-- **the hyperplane formula**: if the columns of `H` span a hyperplane annihilated by `φ`, then
`‖φ‖² vol(X H)² = hypVolSq X φ · vol(H)²` -/
theorem hypVolSq_mul_gramDet {d k l : ℕ} (hkl : l + 1 = k) (X : Matrix (Fin d) (Fin k) ℝ)
    (φ : Fin k → ℝ) (H : Matrix (Fin k) (Fin l) ℝ) (hH : Matrix.vecMul φ H = 0) :
    hypVolSq X φ * gramDet H = (φ ⬝ᵥ φ) * gramDet (X * H) := by
  subst hkl
  exact hypVolSq_mul_gramDet_aux X φ H hH

/-! ### An explicit frame of a hyperplane -/

/-- an explicit frame of the hyperplane `φ^⊥`: delete the index `i` and use the columns
`e_j - (φ_j / φ_i) e_i`, `j ≠ i` -/
noncomputable def hypFrame {k l : ℕ} (hkl : l + 1 = k) (φ : Fin k → ℝ) (i : Fin k) :
    Matrix (Fin k) (Fin l) ℝ :=
  Matrix.of fun p q =>
    (if p = Fin.cast hkl ((Fin.cast hkl.symm i).succAbove q) then 1 else 0) -
      (if p = i then φ (Fin.cast hkl ((Fin.cast hkl.symm i).succAbove q)) / φ i else 0)

private lemma hypFrame_self {l : ℕ} (φ : Fin (l + 1) → ℝ) (i : Fin (l + 1)) (q : Fin l) :
    hypFrame rfl φ i i q = -(φ (i.succAbove q) / φ i) := by
  simp [hypFrame, (Fin.succAbove_ne i q).symm]

private lemma hypFrame_succAbove {l : ℕ} (φ : Fin (l + 1) → ℝ) (i : Fin (l + 1))
    (p q : Fin l) : hypFrame rfl φ i (i.succAbove p) q = if p = q then 1 else 0 := by
  simp [hypFrame, Fin.succAbove_ne i p]

lemma vecMul_hypFrame {k l : ℕ} (hkl : l + 1 = k) (φ : Fin k → ℝ) (i : Fin k) (hi : φ i ≠ 0) :
    Matrix.vecMul φ (hypFrame hkl φ i) = 0 := by
  subst hkl
  ext q
  simp only [Matrix.vecMul, dotProduct, Pi.zero_apply]
  rw [Fin.sum_univ_succAbove _ i]
  simp only [hypFrame_self, hypFrame_succAbove, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  field_simp
  ring

lemma gramDet_hypFrame {k l : ℕ} (hkl : l + 1 = k) (φ : Fin k → ℝ) (i : Fin k) (hi : φ i ≠ 0) :
    gramDet (hypFrame hkl φ i) = (φ ⬝ᵥ φ) / φ i ^ 2 := by
  subst hkl
  obtain ⟨u, hu⟩ : ∃ u : Fin l → ℝ, u = fun q => φ (i.succAbove q) / φ i := ⟨_, rfl⟩
  have hG : (hypFrame rfl φ i).transpose * hypFrame rfl φ i =
      1 + Matrix.replicateCol Unit u * Matrix.replicateRow Unit u := by
    ext p q
    rw [Matrix.mul_apply, Fin.sum_univ_succAbove _ i]
    simp only [Matrix.transpose_apply, hypFrame_self, hypFrame_succAbove, Matrix.add_apply,
      Matrix.one_apply, Matrix.mul_apply, Matrix.replicateCol_apply,
      Matrix.replicateRow_apply, Finset.univ_unique, Finset.sum_singleton, hu, ite_mul,
      one_mul, zero_mul, neg_mul_neg]
    rw [add_comm, Finset.sum_ite_eq']
    simp
  rw [gramDet, hG, Matrix.det_one_add_replicateCol_mul_replicateRow, dotProduct, dotProduct,
    Fin.sum_univ_succAbove _ i, hu]
  have e : ∀ q : Fin l, φ (i.succAbove q) / φ i * (φ (i.succAbove q) / φ i) =
      φ (i.succAbove q) * φ (i.succAbove q) / φ i ^ 2 := fun q => by
    field_simp
  simp only [e]
  rw [← Finset.sum_div]
  field_simp

/-! ### The seminorm -/

private lemma dotProduct_self_pos {k : ℕ} {φ : Fin k → ℝ} (hφ : φ ≠ 0) : 0 < φ ⬝ᵥ φ :=
  lt_of_le_of_ne (Finset.sum_nonneg fun i _ => mul_self_nonneg (φ i))
    fun h => hφ (dotProduct_self_eq_zero.1 h.symm)

lemma hypVolSq_nonneg {d k : ℕ} (X : Matrix (Fin d) (Fin k) ℝ) (φ : Fin k → ℝ) :
    0 ≤ hypVolSq X φ := by
  by_cases hφ : φ = 0
  · rw [hφ, hypVolSq_zero]
  obtain ⟨i, hi⟩ : ∃ i, φ i ≠ 0 := by
    by_contra h
    exact hφ (funext fun i => not_not.1 fun hi => h ⟨i, hi⟩)
  obtain ⟨l, rfl⟩ : ∃ l, k = l + 1 := ⟨k - 1, by have := i.2; omega⟩
  have hpos : 0 < φ ⬝ᵥ φ := dotProduct_self_pos hφ
  have hg : 0 < gramDet (hypFrame rfl φ i) := by
    rw [gramDet_hypFrame rfl φ i hi]
    exact div_pos hpos (by positivity)
  have h := hypVolSq_mul_gramDet rfl X φ (hypFrame rfl φ i) (vecMul_hypFrame rfl φ i hi)
  have h' : 0 ≤ hypVolSq X φ * gramDet (hypFrame rfl φ i) := by
    rw [h]
    exact mul_nonneg hpos.le (gramDet_nonneg _)
  exact nonneg_of_mul_nonneg_left h' hg

/-- the bilinear form polarising `hypVolSq` -/
private def hypBil {d k : ℕ} (X : Matrix (Fin d) (Fin k) ℝ) (φ ψ : Fin k → ℝ) : ℝ :=
  φ ⬝ᵥ ((X.transpose * X).adjugate.mulVec ψ)

private lemma hypBil_comm {d k : ℕ} (X : Matrix (Fin d) (Fin k) ℝ) (φ ψ : Fin k → ℝ) :
    hypBil X φ ψ = hypBil X ψ φ := by
  have hs : (X.transpose * X).adjugate.transpose = (X.transpose * X).adjugate := by
    rw [Matrix.adjugate_transpose, Matrix.transpose_mul, Matrix.transpose_transpose]
  unfold hypBil
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hs, dotProduct_comm]

private lemma hypVolSq_add_smul {d k : ℕ} (X : Matrix (Fin d) (Fin k) ℝ) (φ ψ : Fin k → ℝ)
    (t : ℝ) :
    hypVolSq X (φ + t • ψ) = hypVolSq X ψ * (t * t) + 2 * hypBil X φ ψ * t + hypVolSq X φ := by
  have h := hypBil_comm X ψ φ
  unfold hypBil at h
  simp only [hypVolSq, hypBil, Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add,
    add_dotProduct, dotProduct_smul, smul_dotProduct, smul_eq_mul, h]
  ring

private lemma hypBil_sq_le {d k : ℕ} (X : Matrix (Fin d) (Fin k) ℝ) (φ ψ : Fin k → ℝ) :
    hypBil X φ ψ ^ 2 ≤ hypVolSq X φ * hypVolSq X ψ := by
  have h := discrim_le_zero (a := hypVolSq X ψ) (b := 2 * hypBil X φ ψ) (c := hypVolSq X φ)
    fun t => by
      rw [← hypVolSq_add_smul]
      exact hypVolSq_nonneg X _
  rw [discrim] at h
  nlinarith

/-- `sqrt ∘ hypVolSq X` is a seminorm -/
lemma sqrt_hypVolSq_add_le {d k : ℕ} (X : Matrix (Fin d) (Fin k) ℝ) (φ ψ : Fin k → ℝ) :
    Real.sqrt (hypVolSq X (φ + ψ)) ≤ Real.sqrt (hypVolSq X φ) + Real.sqrt (hypVolSq X ψ) := by
  have h1 := hypVolSq_add_smul X φ ψ 1
  rw [one_smul] at h1
  have hφ := hypVolSq_nonneg X φ
  have hψ := hypVolSq_nonneg X ψ
  have hB : hypBil X φ ψ ≤ Real.sqrt (hypVolSq X φ) * Real.sqrt (hypVolSq X ψ) := by
    rw [← Real.sqrt_mul hφ]
    exact Real.le_sqrt_of_sq_le (hypBil_sq_le X φ ψ)
  have h2 : hypVolSq X (φ + ψ) ≤ (Real.sqrt (hypVolSq X φ) + Real.sqrt (hypVolSq X ψ)) ^ 2 := by
    have e1 := Real.sq_sqrt hφ
    have e2 := Real.sq_sqrt hψ
    nlinarith
  calc Real.sqrt (hypVolSq X (φ + ψ))
      ≤ Real.sqrt ((Real.sqrt (hypVolSq X φ) + Real.sqrt (hypVolSq X ψ)) ^ 2) :=
        Real.sqrt_le_sqrt h2
    _ = Real.sqrt (hypVolSq X φ) + Real.sqrt (hypVolSq X ψ) :=
        Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))

/-! ### Transport and the two bounds -/

/-- transport: for `T` square, `hypVolSq (T * X) φ` in terms of the hyperplane frame -/
theorem hypVolSq_mul_left {d k l : ℕ} (hkl : l + 1 = k) (T : Matrix (Fin d) (Fin d) ℝ)
    (X : Matrix (Fin d) (Fin k) ℝ) (φ : Fin k → ℝ) (H : Matrix (Fin k) (Fin l) ℝ)
    (hH : Matrix.vecMul φ H = 0) (hpos : 0 < gramDet (X * H)) :
    hypVolSq (T * X) φ = hypVolSq X φ * (gramDet (T * (X * H)) / gramDet (X * H)) := by
  have hg : gramDet H ≠ 0 := fun h0 => hpos.ne' (gramDet_mul_eq_zero X h0)
  have h1 := hypVolSq_mul_gramDet hkl X φ H hH
  have h2 := hypVolSq_mul_gramDet hkl (T * X) φ H hH
  rw [Matrix.mul_assoc] at h2
  have h3 : gramDet H * (hypVolSq (T * X) φ * gramDet (X * H) -
      hypVolSq X φ * gramDet (T * (X * H))) = 0 := by
    linear_combination gramDet (X * H) * h2 - gramDet (T * (X * H)) * h1
  have h4 := (mul_eq_zero.1 h3).resolve_left hg
  rw [mul_div_assoc', eq_div_iff hpos.ne']
  linarith

/-- **first interval**: the least `(k-1)`-volume on `F` is at least the `k`-volume divided by the
largest singular value: `hypVolSq (T P) φ · ‖T‖² ≥ vol(T P)² ‖φ‖²` for an orthonormal frame `P` -/
theorem gramDet_mul_dotProduct_le_hypVolSq {d k : ℕ} (_hk : 0 < k)
    (T : Matrix (Fin d) (Fin d) ℝ) {P : Matrix (Fin d) (Fin k) ℝ} (hP : P.transpose * P = 1)
    (φ : Fin k → ℝ) :
    gramDet (T * P) * (φ ⬝ᵥ φ) ≤ hypVolSq (T * P) φ * extNormSq 1 T := by
  obtain ⟨W, τ, hW, hτ, -, hG⟩ := exists_orthogonal_diag_sorted_of_gram (T * P)
  have hW' : W * W.transpose = 1 := mul_eq_one_comm.1 hW
  have hdet : W.det * W.det = 1 := by
    have h := congrArg Matrix.det hW
    rwa [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h
  obtain ⟨c, hc⟩ : ∃ c : Fin k → ℝ, c = fun p => ∏ q ∈ Finset.univ.erase p, τ q := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y : Fin k → ℝ, y = W.transpose.mulVec φ := ⟨_, rfl⟩
  have hadjW : W.adjugate = W.det • W.transpose := by
    calc W.adjugate = W.adjugate * (W * W.transpose) := by rw [hW', Matrix.mul_one]
      _ = W.det • W.transpose := by
        rw [← Matrix.mul_assoc, Matrix.adjugate_mul, Matrix.smul_mul, Matrix.one_mul]
  have hadj : ((T * P).transpose * (T * P)).adjugate =
      W * Matrix.diagonal c * W.transpose := by
    rw [hG, Matrix.adjugate_mul_distrib, Matrix.adjugate_mul_distrib,
      ← Matrix.adjugate_transpose, hadjW, Matrix.adjugate_diagonal, ← hc]
    simp only [Matrix.transpose_smul, Matrix.transpose_transpose, Matrix.smul_mul,
      Matrix.mul_smul, smul_smul, hdet, one_smul, Matrix.mul_assoc]
  have hh : hypVolSq (T * P) φ = ∑ p, c p * (y p * y p) := by
    rw [hypVolSq, hadj, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, ← hy, dotProduct]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Matrix.mulVec_diagonal]
    ring
  have hyy : φ ⬝ᵥ φ = ∑ p, y p * y p := by
    calc φ ⬝ᵥ φ = φ ⬝ᵥ (W.mulVec (W.transpose.mulVec φ)) := by
          rw [Matrix.mulVec_mulVec, hW', Matrix.one_mulVec]
      _ = y ⬝ᵥ y := by rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, ← hy]
  have hprod : gramDet (T * P) = ∏ p, τ p := by
    rw [gramDet, hG, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_transpose]
    linear_combination (∏ p, τ p) * hdet
  have hD : W.transpose * ((T * P).transpose * (T * P)) * W = Matrix.diagonal τ := by
    rw [hG]
    simp only [Matrix.mul_assoc]
    rw [hW, Matrix.mul_one, ← Matrix.mul_assoc, hW, Matrix.one_mul]
  have hτE : ∀ p, τ p ≤ extNormSq 1 T := fun p => by
    obtain ⟨w, hw⟩ : ∃ w : Matrix (Fin k) (Fin 1) ℝ, w = W.submatrix id (fun _ => p) :=
      ⟨_, rfl⟩
    have e1 : gramDet (P * w) = 1 := by
      have e : (P * w).transpose * (P * w) = w.transpose * w := by
        rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc P.transpose, hP,
          Matrix.one_mul]
      have h := congrFun (congrFun hW p) p
      rw [Matrix.one_apply_eq] at h
      rw [gramDet, e, Matrix.det_fin_one, hw]
      exact h
    have e2 : gramDet (T * (P * w)) = τ p := by
      have e : (T * (P * w)).transpose * (T * (P * w)) =
          w.transpose * ((T * P).transpose * (T * P)) * w := by
        rw [← Matrix.mul_assoc T, Matrix.transpose_mul]
        simp only [Matrix.mul_assoc]
      have h := congrFun (congrFun hD p) p
      rw [Matrix.diagonal_apply_eq] at h
      rw [gramDet, e, Matrix.det_fin_one, hw]
      exact h
    have h := gramDet_mul_le_extNormSq T (P * w)
    rwa [e1, e2, mul_one] at h
  have hc0 : ∀ p, 0 ≤ c p := fun p => by
    rw [hc]
    exact Finset.prod_nonneg fun q _ => hτ q
  have hτc : ∀ p, τ p * c p = ∏ q, τ q := fun p => by
    rw [hc]
    exact Finset.mul_prod_erase Finset.univ τ (Finset.mem_univ p)
  calc gramDet (T * P) * (φ ⬝ᵥ φ) = ∑ p, τ p * (c p * (y p * y p)) := by
        rw [hprod, hyy, Finset.mul_sum]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [← hτc p]
        ring
    _ ≤ ∑ p, extNormSq 1 T * (c p * (y p * y p)) :=
        Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_right (hτE p)
          (mul_nonneg (hc0 p) (mul_self_nonneg _))
    _ = hypVolSq (T * P) φ * extNormSq 1 T := by rw [hh, ← Finset.mul_sum, mul_comm]

/-- **the difference step**: `hypVolSq (T P) φ ≤ ‖∧^{k-1} T‖² ‖φ‖²` for an orthonormal frame -/
theorem hypVolSq_le_extNormSq {d k l : ℕ} (hkl : l + 1 = k) (T : Matrix (Fin d) (Fin d) ℝ)
    {P : Matrix (Fin d) (Fin k) ℝ} (hP : P.transpose * P = 1) (φ : Fin k → ℝ) :
    hypVolSq (T * P) φ ≤ extNormSq l T * (φ ⬝ᵥ φ) := by
  by_cases hφ : φ = 0
  · rw [hφ, hypVolSq_zero, dotProduct_zero, mul_zero]
  obtain ⟨i, hi⟩ : ∃ i, φ i ≠ 0 := by
    by_contra h
    exact hφ (funext fun i => not_not.1 fun hi => h ⟨i, hi⟩)
  have hpos : 0 < φ ⬝ᵥ φ := dotProduct_self_pos hφ
  have hg : 0 < gramDet (hypFrame hkl φ i) := by
    rw [gramDet_hypFrame hkl φ i hi]
    exact div_pos hpos (by positivity)
  have h := hypVolSq_mul_gramDet hkl (T * P) φ (hypFrame hkl φ i) (vecMul_hypFrame hkl φ i hi)
  have hPH : gramDet (P * hypFrame hkl φ i) = gramDet (hypFrame hkl φ i) := by
    have e : (P * hypFrame hkl φ i).transpose * (P * hypFrame hkl φ i) =
        (hypFrame hkl φ i).transpose * hypFrame hkl φ i := by
      rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc P.transpose, hP,
        Matrix.one_mul]
    rw [gramDet, e, gramDet]
  have h2 := gramDet_mul_le_extNormSq T (P * hypFrame hkl φ i)
  rw [hPH, ← Matrix.mul_assoc] at h2
  have h3 : hypVolSq (T * P) φ * gramDet (hypFrame hkl φ i) ≤
      extNormSq l T * (φ ⬝ᵥ φ) * gramDet (hypFrame hkl φ i) := by
    rw [h]
    calc (φ ⬝ᵥ φ) * gramDet (T * P * hypFrame hkl φ i)
        ≤ (φ ⬝ᵥ φ) * (extNormSq l T * gramDet (hypFrame hkl φ i)) :=
          mul_le_mul_of_nonneg_left h2 hpos.le
      _ = extNormSq l T * (φ ⬝ᵥ φ) * gramDet (hypFrame hkl φ i) := by ring
  exact le_of_mul_le_mul_right h3 hg

/-! ### The pencil lemma -/

/-- **the pencil lemma**: if `‖v‖ + ‖w‖ = 1` (sup norms) and `0 < r ≤ 1/4`, the parameters
`b ∈ [-2, 2]` with `‖v + b w‖ ≤ r` lie in an interval of length at most `8 r` -/
theorem pencil_small_set {k : ℕ} (v w : Fin k → ℝ) (hvw : ‖v‖ + ‖w‖ = 1) {r : ℝ} (_hr : 0 < r)
    (hr4 : r ≤ 1 / 4) :
    ∃ b₀ : ℝ, {b : ℝ | b ∈ Set.Icc (-2 : ℝ) 2 ∧ ‖v + b • w‖ ≤ r} ⊆
      Set.Icc (b₀ - 8 * r) (b₀ + 8 * r) := by
  by_cases hne : ∃ b₀ : ℝ, b₀ ∈ Set.Icc (-2 : ℝ) 2 ∧ ‖v + b₀ • w‖ ≤ r
  · obtain ⟨b₀, hb₀, hb₀r⟩ := hne
    refine ⟨b₀, ?_⟩
    rintro b ⟨-, hbr⟩
    have h1 : ‖v‖ ≤ r + 2 * ‖w‖ := by
      calc ‖v‖ = ‖(v + b₀ • w) - b₀ • w‖ := by rw [add_sub_cancel_right]
        _ ≤ ‖v + b₀ • w‖ + ‖b₀ • w‖ := norm_sub_le _ _
        _ ≤ r + 2 * ‖w‖ := by
          rw [norm_smul, Real.norm_eq_abs]
          have h := mul_le_mul_of_nonneg_right (abs_le.2 hb₀) (norm_nonneg w)
          linarith
    have hw : 1 / 4 ≤ ‖w‖ := by linarith
    have h2 : |b - b₀| * ‖w‖ ≤ 2 * r := by
      have e : (b - b₀) • w = (v + b • w) - (v + b₀ • w) := by
        rw [sub_smul]
        abel
      calc |b - b₀| * ‖w‖ = ‖(b - b₀) • w‖ := by rw [norm_smul, Real.norm_eq_abs]
        _ = ‖(v + b • w) - (v + b₀ • w)‖ := by rw [e]
        _ ≤ ‖v + b • w‖ + ‖v + b₀ • w‖ := norm_sub_le _ _
        _ ≤ 2 * r := by linarith
    have h3 : |b - b₀| ≤ 8 * r := by
      have h := mul_le_mul_of_nonneg_left hw (abs_nonneg (b - b₀))
      linarith
    rw [abs_le] at h3
    exact ⟨by linarith [h3.1], by linarith [h3.2]⟩
  · exact ⟨0, fun b hb => (hne ⟨b, hb⟩).elim⟩

end RationalBilliards
