/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Basic.SingularGap
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Data.Fin.Tuple.Sort

/-!
# Singular values, exterior norms and planes of minimal volume

This file contains the deterministic linear algebra behind canonical flags.  For a real
`d × d` matrix `T`, write `TᵀT = O diag(σ) Oᵀ` with `O` orthogonal and `σ` nonnegative and
increasing (`exists_orthogonal_diag_sorted`, from the spectral theorem; the `σ i` are the squared
singular values).  Then, with `extNormSq l T` the square of the norm of `∧^l T`:

* `extNormSq_eq_of_diag`: `extNormSq l T` is the largest product of `l` of the `σ i`
  (`extNormSq_eq_prod_Ico`: the product of the `l` largest, when `σ` is sorted);
* `det_sq_mul_gramDet_le`: every `h`-frame `Q` satisfies
  `det T ^ 2 * vol(Q)² ≤ vol(T Q)² * ‖∧^{d-h} T‖²` (the least `h`-volume is the determinant
  divided by the largest `(d-h)`-volume);
* `one_sub_det_sq_le_of_extNormSq`: if `det T = ±1` and
  `‖∧^{d-k-1}T‖² ‖∧^{d-k+1}T‖² < ‖∧^{d-k}T‖⁴`, i.e. the `k`-th and `(k+1)`-st smallest singular
  values differ, then two unit `k`-frames whose `T`-volume is within a factor `1 + η` of the
  minimum are nearly parallel, quantitatively;
* `frames_eq_of_rates`: hence, along a sequence `T j` whose exterior norms have exponential
  growth rates with a gap, the plane whose backward volume decays at the fastest rate is unique;
* `dotProduct_mulVec_le_on_plane`: the operator norm of `T` on a `k`-plane is at most the
  `k`-volume of its image times `‖∧^{d-k+1} T‖` (divide the volume by the least
  `(k-1)`-volume).

Frames are matrices `P : Matrix (Fin d) (Fin k) ℝ`, volumes are Gram determinants (`gramDet`),
and the `l`-subsets of `Fin d` are the subtype `{S : Finset (Fin d) // S.card = l}`, as in
`RationalBilliards.CauchyBinet`.  To handle products of consecutive `σ i` we extend `σ` to a
function `extσ σ : ℕ → ℝ` (equal to `1` beyond `d`), so that
`extNormSq l T = ∏ n ∈ Finset.Ico (d - l) d, extσ σ n`.
-/

open Finset Function Matrix

namespace RationalBilliards

/-! ### The spectral decomposition -/

/-- spectral decomposition of a Gram matrix `MᵀM`, with eigenvalues in increasing order -/
theorem exists_orthogonal_diag_sorted_of_gram {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) :
    ∃ (W : Matrix (Fin n) (Fin n) ℝ) (τ : Fin n → ℝ), W.transpose * W = 1 ∧ (∀ i, 0 ≤ τ i) ∧
      Monotone τ ∧ M.transpose * M = W * Matrix.diagonal τ * W.transpose := by
  have hA : (M.conjTranspose * M).IsHermitian := Matrix.isHermitian_conjTranspose_mul_self M
  obtain ⟨U, hU⟩ : ∃ U : Matrix (Fin n) (Fin n) ℝ,
      U = (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) := ⟨_, rfl⟩
  obtain ⟨σ, hσ⟩ : ∃ σ : Fin n → ℝ, σ = hA.eigenvalues := ⟨_, rfl⟩
  have hUU : U.transpose * U = 1 := by
    have h := Unitary.coe_star_mul_self hA.eigenvectorUnitary
    rwa [← hU, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] at h
  have hspec : M.transpose * M = U * Matrix.diagonal σ * U.transpose := by
    have h := hA.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply, ← hU, Matrix.star_eq_conjTranspose,
      RCLike.ofReal_real_eq_id, Function.id_comp, ← hσ] at h
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using h
  have hnn : ∀ i, 0 ≤ σ i := fun i => by
    rw [hσ]
    exact Matrix.eigenvalues_conjTranspose_mul_self_nonneg M i
  refine ⟨U.submatrix id (Tuple.sort σ), σ ∘ Tuple.sort σ, ?_, fun i => hnn _,
    Tuple.monotone_sort σ, ?_⟩
  · ext i j
    have h := congrFun (congrFun hUU (Tuple.sort σ i)) (Tuple.sort σ j)
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply,
      Matrix.submatrix_apply, id, (Tuple.sort σ).injective.eq_iff] at h ⊢
    exact h
  · rw [hspec]
    ext i j
    rw [Matrix.mul_apply, Matrix.mul_apply]
    simp only [Matrix.mul_diagonal, Matrix.transpose_apply, Matrix.submatrix_apply, id,
      Function.comp_apply]
    exact (Equiv.sum_comp (Tuple.sort σ) fun k => U i k * σ k * U j k).symm

/-- spectral decomposition of `TᵀT` with eigenvalues in increasing order -/
theorem exists_orthogonal_diag_sorted {d : ℕ} (T : Matrix (Fin d) (Fin d) ℝ) :
    ∃ (O : Matrix (Fin d) (Fin d) ℝ) (σ : Fin d → ℝ), O.transpose * O = 1 ∧ (∀ i, 0 ≤ σ i) ∧
      Monotone σ ∧ T.transpose * T = O * Matrix.diagonal σ * O.transpose :=
  exists_orthogonal_diag_sorted_of_gram T

/-! ### Frames of singular directions -/

/-- a frame of columns of an orthogonal matrix is orthonormal -/
private lemma transpose_submatrix_mul_self {d l : ℕ} {O : Matrix (Fin d) (Fin d) ℝ}
    (hO : O.transpose * O = 1) {f : Fin l → Fin d} (hf : Injective f) :
    (O.submatrix id f).transpose * O.submatrix id f = 1 := by
  ext i j
  have h := congrFun (congrFun hO (f i)) (f j)
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply,
    Matrix.submatrix_apply, id, hf.eq_iff] at h ⊢
  exact h

/-- the Gram matrix of the image of a frame of singular directions is diagonal -/
private lemma gram_mul_submatrix_of_diag {m d l : ℕ} {M : Matrix (Fin m) (Fin d) ℝ}
    {O : Matrix (Fin d) (Fin d) ℝ} {σ : Fin d → ℝ} (hO : O.transpose * O = 1)
    (hT : M.transpose * M = O * Matrix.diagonal σ * O.transpose)
    {f : Fin l → Fin d} (hf : Injective f) :
    (M * O.submatrix id f).transpose * (M * O.submatrix id f) = Matrix.diagonal (σ ∘ f) := by
  have h1 : O.transpose * (M.transpose * M) * O = Matrix.diagonal σ := by
    rw [hT]
    calc O.transpose * (O * Matrix.diagonal σ * O.transpose) * O
        = (O.transpose * O) * Matrix.diagonal σ * (O.transpose * O) := by
          simp only [Matrix.mul_assoc]
      _ = Matrix.diagonal σ := by rw [hO, Matrix.one_mul, Matrix.mul_one]
  have h2 : (M * O.submatrix id f).transpose * (M * O.submatrix id f) =
      (O.transpose * (M.transpose * M) * O).submatrix f f := by
    have e : M * O.submatrix id f = (M * O).submatrix id f := by
      ext i j
      simp [Matrix.mul_apply]
    rw [e]
    ext i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply, id]
    have e2 : (M * O).transpose * (M * O) = O.transpose * (M.transpose * M) * O := by
      rw [Matrix.transpose_mul]
      simp only [Matrix.mul_assoc]
    have h := congrFun (congrFun e2 (f i)) (f j)
    simp only [Matrix.mul_apply, Matrix.transpose_apply] at h
    exact h
  rw [h2, h1, Matrix.submatrix_diagonal _ _ hf]

private lemma gramDet_mul_submatrix_of_diag {d l : ℕ} {T O : Matrix (Fin d) (Fin d) ℝ}
    {σ : Fin d → ℝ} (hO : O.transpose * O = 1)
    (hT : T.transpose * T = O * Matrix.diagonal σ * O.transpose)
    {f : Fin l → Fin d} (hf : Injective f) :
    gramDet (T * O.submatrix id f) = ∏ j, σ (f j) := by
  rw [gramDet, gram_mul_submatrix_of_diag hO hT hf, Matrix.det_diagonal]
  rfl

private lemma gramDet_submatrix_orthogonal {d l : ℕ} {O : Matrix (Fin d) (Fin d) ℝ}
    (hO : O.transpose * O = 1) {f : Fin l → Fin d} (hf : Injective f) :
    gramDet (O.submatrix id f) = 1 := by
  rw [gramDet, transpose_submatrix_mul_self hO hf, Matrix.det_one]

private lemma prod_subsetEmb {d l : ℕ} (σ : Fin d → ℝ) (S : {S : Finset (Fin d) // S.card = l}) :
    ∏ j, σ (subsetEmb S j) = ∏ i ∈ S.1, σ i := by
  rw [← image_subsetEmb S, prod_image fun a _ b _ h => subsetEmb_injective S h]

/-- a product of `l` squared singular values is at most `extNormSq l T` -/
private lemma prod_le_extNormSq {d l : ℕ} {T O : Matrix (Fin d) (Fin d) ℝ} {σ : Fin d → ℝ}
    (hO : O.transpose * O = 1) (hT : T.transpose * T = O * Matrix.diagonal σ * O.transpose)
    (S : {S : Finset (Fin d) // S.card = l}) : ∏ i ∈ S.1, σ i ≤ extNormSq l T := by
  have h := gramDet_mul_le_extNormSq T (O.submatrix id (subsetEmb S))
  rwa [gramDet_mul_submatrix_of_diag hO hT (subsetEmb_injective S),
    gramDet_submatrix_orthogonal hO (subsetEmb_injective S), mul_one, prod_subsetEmb] at h

private lemma mul_transpose_eq_one' {d : ℕ} {O : Matrix (Fin d) (Fin d) ℝ}
    (hO : O.transpose * O = 1) : O * O.transpose = 1 :=
  mul_eq_one_comm.1 hO

/-- the exterior norm is the largest product of `l` squared singular values -/
theorem extNormSq_eq_of_diag {d l : ℕ} {T O : Matrix (Fin d) (Fin d) ℝ} {σ : Fin d → ℝ}
    (hO : O.transpose * O = 1) (hσ : ∀ i, 0 ≤ σ i)
    (hT : T.transpose * T = O * Matrix.diagonal σ * O.transpose)
    (S₁ : {S : Finset (Fin d) // S.card = l})
    (hS₁ : ∀ S : {S : Finset (Fin d) // S.card = l}, ∏ i ∈ S.1, σ i ≤ ∏ i ∈ S₁.1, σ i) :
    extNormSq l T = ∏ i ∈ S₁.1, σ i := by
  refine le_antisymm ?_ (prod_le_extNormSq hO hT S₁)
  refine extNormSq_le_of_forall (prod_nonneg fun i _ => hσ i) fun P => ?_
  have hP : gramDet P = gramDet (O.transpose * P) :=
    (gramDet_orthogonal_mul (by rw [Matrix.transpose_transpose]; exact mul_transpose_eq_one' hO)
      P).symm
  rw [gramDet_mul_eq_sum_of_diag hO hT, hP, gramDet_eq_sum_sq, mul_sum]
  exact sum_le_sum fun S _ => mul_le_mul_of_nonneg_right (hS₁ S) (sq_nonneg _)

/-! ### The least volume -/

private lemma det_sq_eq_prod {d : ℕ} {T O : Matrix (Fin d) (Fin d) ℝ} {σ : Fin d → ℝ}
    (hO : O.transpose * O = 1) (hT : T.transpose * T = O * Matrix.diagonal σ * O.transpose) :
    T.det ^ 2 = ∏ i, σ i := by
  have h1 : (T.transpose * T).det = T.det ^ 2 := by
    rw [Matrix.det_mul, Matrix.det_transpose, sq]
  have h2 : O.det * O.transpose.det = 1 := by
    rw [← Matrix.det_mul, mul_transpose_eq_one' hO, Matrix.det_one]
  rw [← h1, hT, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, mul_right_comm, h2, one_mul]

/-- the least `h`-volume: `vol(TQ)² · ‖∧^{d-h} T‖² ≥ det(T)² · vol(Q)²` -/
theorem det_sq_mul_gramDet_le {d h : ℕ} (_hh : h ≤ d) (T : Matrix (Fin d) (Fin d) ℝ)
    (Q : Matrix (Fin d) (Fin h) ℝ) :
    T.det ^ 2 * gramDet Q ≤ gramDet (T * Q) * extNormSq (d - h) T := by
  obtain ⟨O, σ, hO, hσ, -, hT⟩ := exists_orthogonal_diag_sorted T
  have hQ : gramDet Q = gramDet (O.transpose * Q) :=
    (gramDet_orthogonal_mul (by rw [Matrix.transpose_transpose]; exact mul_transpose_eq_one' hO)
      Q).symm
  rw [gramDet_mul_eq_sum_of_diag hO hT, hQ, gramDet_eq_sum_sq, mul_sum, sum_mul]
  refine sum_le_sum fun S _ => ?_
  have hc : (S.1ᶜ).card = d - h := by
    rw [card_compl, S.2, Fintype.card_fin]
  have h1 := prod_le_extNormSq hO hT (⟨S.1ᶜ, hc⟩ : {S : Finset (Fin d) // S.card = d - h})
  have h2 : (∏ i ∈ S.1, σ i) * ∏ i ∈ S.1ᶜ, σ i = T.det ^ 2 := by
    rw [prod_mul_prod_compl, det_sq_eq_prod hO hT]
  have h3 : 0 ≤ ∏ i ∈ S.1, σ i := prod_nonneg fun i _ => hσ i
  calc T.det ^ 2 * minor (O.transpose * Q) S ^ 2
      = (∏ i ∈ S.1, σ i) * (∏ i ∈ S.1ᶜ, σ i) * minor (O.transpose * Q) S ^ 2 := by rw [h2]
    _ ≤ (∏ i ∈ S.1, σ i) * extNormSq (d - h) T * minor (O.transpose * Q) S ^ 2 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 h3) (sq_nonneg _)
    _ = (∏ i ∈ S.1, σ i) * minor (O.transpose * Q) S ^ 2 * extNormSq (d - h) T := by ring

/-! ### The operator norm on a plane -/

/-- **operator norm on a plane**: `|T P v|² ≤ vol(TP)² · ‖∧^{d-k+1}T‖² · |v|²` for an orthonormal
`k`-frame `P` and `det T = ±1` ("divide the volume by the least `(k-1)`-volume") -/
theorem dotProduct_mulVec_le_on_plane {d k : ℕ} (hk : 0 < k) (hkd : k ≤ d)
    {T : Matrix (Fin d) (Fin d) ℝ} (hdet : T.det ^ 2 = 1)
    {P : Matrix (Fin d) (Fin k) ℝ} (hP : P.transpose * P = 1) (v : Fin k → ℝ) :
    (T.mulVec (P.mulVec v)) ⬝ᵥ (T.mulVec (P.mulVec v)) ≤
      gramDet (T * P) * extNormSq (d - k + 1) T * (v ⬝ᵥ v) := by
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  obtain ⟨W, τ, hW, hτ, hmono, hG⟩ := exists_orthogonal_diag_sorted_of_gram (T * P)
  have hW' : W * W.transpose = 1 := mul_eq_one_comm.1 hW
  -- the quadratic form in the eigenbasis
  obtain ⟨w, hw⟩ : ∃ w : Fin (k' + 1) → ℝ, w = W.transpose.mulVec v := ⟨_, rfl⟩
  have hquad : (T.mulVec (P.mulVec v)) ⬝ᵥ (T.mulVec (P.mulVec v)) = ∑ i, τ i * w i ^ 2 := by
    have e1 : T.mulVec (P.mulVec v) = (T * P).mulVec v := by rw [Matrix.mulVec_mulVec]
    have e2 : ∀ A : Matrix (Fin d) (Fin (k' + 1)) ℝ,
        A.mulVec v ⬝ᵥ A.mulVec v = v ⬝ᵥ (A.transpose * A).mulVec v := fun A => by
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec v, Matrix.vecMul_transpose]
    rw [e1, e2, hG, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← hw,
      Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, ← hw]
    simp only [dotProduct, Matrix.mulVec_diagonal]
    exact sum_congr rfl fun i _ => by ring
  have hnorm : w ⬝ᵥ w = v ⬝ᵥ v := by
    rw [hw, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, Matrix.mulVec_mulVec, hW',
      Matrix.one_mulVec]
  have hle : ∑ i, τ i * w i ^ 2 ≤ τ (Fin.last k') * (v ⬝ᵥ v) := by
    rw [← hnorm, dotProduct, mul_sum]
    refine sum_le_sum fun i _ => ?_
    rw [← sq]
    exact mul_le_mul_of_nonneg_right (hmono (Fin.le_last i)) (sq_nonneg _)
  -- the volume of `T * P` is the product of the `τ i`
  have hvol : gramDet (T * P) = (∏ i : Fin k', τ (Fin.castSucc i)) * τ (Fin.last k') := by
    have h2 : W.det * W.transpose.det = 1 := by
      rw [← Matrix.det_mul, hW', Matrix.det_one]
    rw [gramDet, hG, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, mul_right_comm, h2,
      one_mul, Fin.prod_univ_castSucc]
  -- the frame of the `k - 1` smallest directions
  have hinj : Injective (Fin.castSucc : Fin k' → Fin (k' + 1)) := Fin.castSucc_injective k'
  obtain ⟨Q, hQ⟩ : ∃ Q : Matrix (Fin d) (Fin k') ℝ, Q = P * W.submatrix id Fin.castSucc :=
    ⟨_, rfl⟩
  have hQ1 : gramDet Q = 1 := by
    have e : Q.transpose * Q =
        (W.submatrix id Fin.castSucc).transpose * W.submatrix id Fin.castSucc := by
      rw [hQ, Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc P.transpose, hP,
        Matrix.one_mul]
    rw [gramDet, e, transpose_submatrix_mul_self hW hinj, Matrix.det_one]
  have hQ2 : gramDet (T * Q) = ∏ i : Fin k', τ (Fin.castSucc i) := by
    rw [hQ, ← Matrix.mul_assoc, gramDet, gram_mul_submatrix_of_diag hW hG hinj,
      Matrix.det_diagonal]
    rfl
  have h3 := det_sq_mul_gramDet_le (by omega : k' ≤ d) T Q
  rw [hdet, hQ1, hQ2, one_mul, show d - k' = d - (k' + 1) + 1 by omega] at h3
  have hlast : 0 ≤ τ (Fin.last k') := hτ _
  have hvv : 0 ≤ v ⬝ᵥ v := by
    rw [dotProduct]
    exact sum_nonneg fun i _ => mul_self_nonneg _
  calc (T.mulVec (P.mulVec v)) ⬝ᵥ (T.mulVec (P.mulVec v)) = ∑ i, τ i * w i ^ 2 := hquad
    _ ≤ τ (Fin.last k') * (v ⬝ᵥ v) := hle
    _ ≤ gramDet (T * P) * extNormSq (d - (k' + 1) + 1) T * (v ⬝ᵥ v) := by
        refine mul_le_mul_of_nonneg_right ?_ hvv
        rw [hvol]
        calc τ (Fin.last k') = τ (Fin.last k') * 1 := (mul_one _).symm
          _ ≤ τ (Fin.last k') *
              ((∏ i : Fin k', τ (Fin.castSucc i)) * extNormSq (d - (k' + 1) + 1) T) :=
            mul_le_mul_of_nonneg_left h3 hlast
          _ = (∏ i : Fin k', τ (Fin.castSucc i)) * τ (Fin.last k') *
              extNormSq (d - (k' + 1) + 1) T := by ring

/-! ### Sorted singular values -/

/-- the extension of `σ` to `ℕ` by `1` -/
private noncomputable def extσ {d : ℕ} (σ : Fin d → ℝ) (n : ℕ) : ℝ :=
  if h : n < d then σ ⟨n, h⟩ else 1

private lemma extσ_val {d : ℕ} (σ : Fin d → ℝ) (i : Fin d) : extσ σ i.val = σ i := by
  simp [extσ]

private lemma extσ_of_lt {d : ℕ} (σ : Fin d → ℝ) {n : ℕ} (h : n < d) : extσ σ n = σ ⟨n, h⟩ :=
  extσ_val σ ⟨n, h⟩

private lemma extσ_nonneg {d : ℕ} {σ : Fin d → ℝ} (hσ : ∀ i, 0 ≤ σ i) (n : ℕ) :
    0 ≤ extσ σ n := by
  unfold extσ
  split_ifs
  · exact hσ _
  · exact zero_le_one

private lemma extσ_pos {d : ℕ} {σ : Fin d → ℝ} (hσ : ∀ i, 0 < σ i) (n : ℕ) : 0 < extσ σ n := by
  unfold extσ
  split_ifs
  · exact hσ _
  · exact one_pos

private lemma prod_extσ_range {d : ℕ} (σ : Fin d → ℝ) : ∏ n ∈ range d, extσ σ n = ∏ i, σ i := by
  rw [← Fin.prod_univ_eq_prod_range]
  exact prod_congr rfl fun i _ => extσ_val σ i

/-- the enumeration of the `l` largest indices -/
private def topEmb {d l : ℕ} (h : l ≤ d) (j : Fin l) : Fin d := ⟨d - l + j, by omega⟩

private lemma topEmb_injective {d l : ℕ} (h : l ≤ d) : Injective (topEmb h) := fun a b hab => by
  have h' : d - l + a.val = d - l + b.val := congrArg Fin.val hab
  exact Fin.ext (by omega)

/-- the set of the `l` largest indices -/
private def topSet {d l : ℕ} (h : l ≤ d) : {S : Finset (Fin d) // S.card = l} :=
  ⟨univ.image (topEmb h), by
    rw [card_image_of_injective _ (topEmb_injective h), card_univ, Fintype.card_fin]⟩

/-- the set of the `l` smallest indices -/
private def botSet {d l : ℕ} (h : l ≤ d) : {S : Finset (Fin d) // S.card = l} :=
  ⟨univ.image (Fin.castLE h), by
    rw [card_image_of_injective _ (Fin.castLE_injective h), card_univ, Fintype.card_fin]⟩

private lemma prod_topSet_eq {d l : ℕ} (σ : Fin d → ℝ) (h : l ≤ d) :
    ∏ i ∈ (topSet h).1, σ i = ∏ j, σ (topEmb h j) :=
  prod_image fun _ _ _ _ hab => topEmb_injective h hab

private lemma prod_topSet {d l : ℕ} (σ : Fin d → ℝ) (h : l ≤ d) :
    ∏ i ∈ (topSet h).1, σ i = ∏ n ∈ Ico (d - l) d, extσ σ n := by
  rw [prod_topSet_eq, prod_Ico_eq_prod_range, show d - (d - l) = l by omega,
    ← Fin.prod_univ_eq_prod_range]
  exact prod_congr rfl fun j _ => (extσ_val σ (topEmb h j)).symm

private lemma prod_botSet {d l : ℕ} (σ : Fin d → ℝ) (h : l ≤ d) :
    ∏ i ∈ (botSet h).1, σ i = ∏ n ∈ range l, extσ σ n := by
  have e : ∏ i ∈ (botSet h).1, σ i = ∏ j, σ (Fin.castLE h j) :=
    prod_image fun _ _ _ _ hab => Fin.castLE_injective h hab
  rw [e, ← Fin.prod_univ_eq_prod_range]
  exact prod_congr rfl fun j _ => (extσ_val σ (Fin.castLE h j)).symm

/-- an increasing map `Fin l → Fin d` lies above the identity -/
private lemma val_le_of_strictMono {d l : ℕ} {f : Fin l → Fin d} (hf : StrictMono f) :
    ∀ (n : ℕ) (hn : n < l), n ≤ (f ⟨n, hn⟩).val := by
  intro n
  induction n with
  | zero => exact fun _ => Nat.zero_le _
  | succ n ih =>
    intro hn
    have h1 := ih (by omega)
    have h2 : (f ⟨n, by omega⟩).val < (f ⟨n + 1, hn⟩).val :=
      hf (show (⟨n, by omega⟩ : Fin l) < ⟨n + 1, hn⟩ from Nat.lt_succ_self n)
    omega

/-- an increasing map `Fin l → Fin d` lies below the enumeration of the `l` largest indices -/
private lemma val_add_le_of_strictMono {d l : ℕ} {f : Fin l → Fin d} (hf : StrictMono f) :
    ∀ (n : ℕ) (j : Fin l), j.val + n + 1 = l → (f j).val + n + 1 ≤ d := by
  intro n
  induction n with
  | zero => exact fun j _ => (f j).2
  | succ n ih =>
    intro j hj
    have h1 := ih ⟨j.val + 1, by omega⟩ (by simp only; omega)
    have h2 : (f j).val < (f ⟨j.val + 1, by omega⟩).val :=
      hf (show j < ⟨j.val + 1, by omega⟩ from Nat.lt_succ_self j.val)
    omega

/-- for increasing `σ ≥ 0` the `l` largest indices maximise the product -/
private lemma prod_le_prod_topSet {d l : ℕ} {σ : Fin d → ℝ} (hmono : Monotone σ)
    (hσ : ∀ i, 0 ≤ σ i) (h : l ≤ d) (S : {S : Finset (Fin d) // S.card = l}) :
    ∏ i ∈ S.1, σ i ≤ ∏ i ∈ (topSet h).1, σ i := by
  rw [← prod_subsetEmb, prod_topSet_eq]
  refine Finset.prod_le_prod₀ (fun j _ => hσ _) fun j _ => hmono ?_
  have h1 := val_add_le_of_strictMono (subsetEmb_strictMono S) (l - 1 - j.val) j (by omega)
  refine Fin.le_def.2 ?_
  have h2 : (topEmb h j).val = d - l + j.val := rfl
  omega

/-- the exterior norm in terms of sorted squared singular values -/
private lemma extNormSq_eq_prod_Ico {d l : ℕ} {T O : Matrix (Fin d) (Fin d) ℝ} {σ : Fin d → ℝ}
    (hO : O.transpose * O = 1) (hσ : ∀ i, 0 ≤ σ i) (hmono : Monotone σ)
    (hT : T.transpose * T = O * Matrix.diagonal σ * O.transpose) (h : l ≤ d) :
    extNormSq l T = ∏ n ∈ Ico (d - l) d, extσ σ n := by
  rw [extNormSq_eq_of_diag hO hσ hT (topSet h) (prod_le_prod_topSet hmono hσ h), prod_topSet]

/-- for increasing `σ ≥ 0`, a `k`-subset other than the `k` smallest indices has product at
least that of the indices `0, …, k - 2, k` -/
private lemma prod_ge_of_ne_botSet {d k' : ℕ} {σ : Fin d → ℝ} (hmono : Monotone σ)
    (hσ : ∀ i, 0 ≤ σ i) (h : k' + 1 < d) (S : {S : Finset (Fin d) // S.card = k' + 1})
    (hS : S ≠ botSet h.le) :
    (∏ n ∈ range k', extσ σ n) * extσ σ (k' + 1) ≤ ∏ i ∈ S.1, σ i := by
  rw [← prod_subsetEmb, Fin.prod_univ_castSucc]
  have hlast : k' + 1 ≤ (subsetEmb S (Fin.last k')).val := by
    by_contra hlt
    refine hS (Subtype.ext ?_)
    refine Finset.eq_of_subset_of_card_le (fun i hi => ?_) (by rw [S.2, (botSet h.le).2])
    rw [← image_subsetEmb S] at hi
    obtain ⟨j, -, rfl⟩ := mem_image.1 hi
    have h1 : (subsetEmb S j).val ≤ (subsetEmb S (Fin.last k')).val :=
      (subsetEmb_strictMono S).monotone (Fin.le_last j)
    show subsetEmb S j ∈ univ.image (Fin.castLE h.le)
    exact mem_image.2 ⟨⟨(subsetEmb S j).val, by omega⟩, mem_univ _, Fin.ext rfl⟩
  refine mul_le_mul ?_ ?_ (extσ_nonneg hσ _) (prod_nonneg fun j _ => hσ _)
  · rw [← Fin.prod_univ_eq_prod_range]
    refine Finset.prod_le_prod₀ (fun j _ => extσ_nonneg hσ _) fun j _ => ?_
    rw [extσ_of_lt σ (show j.val < d by omega)]
    exact hmono (Fin.le_def.2
      (val_le_of_strictMono (subsetEmb_strictMono S) j.val (by omega)))
  · rw [extσ_of_lt σ h]
    exact hmono (Fin.le_def.2 hlast)

private lemma pos_of_det_sq_eq_one {d : ℕ} {T O : Matrix (Fin d) (Fin d) ℝ} {σ : Fin d → ℝ}
    (hO : O.transpose * O = 1) (hσ : ∀ i, 0 ≤ σ i)
    (hT : T.transpose * T = O * Matrix.diagonal σ * O.transpose) (hdet : T.det ^ 2 = 1)
    (i : Fin d) : 0 < σ i := by
  refine lt_of_le_of_ne (hσ i) fun h0 => ?_
  have h1 : ∏ i, σ i = 0 := prod_eq_zero (mem_univ i) h0.symm
  rw [← det_sq_eq_prod hO hT, hdet] at h1
  exact one_ne_zero h1

/-- exterior norms of matrices of determinant `±1` are positive -/
private lemma extNormSq_pos_of_det {d l : ℕ} (hl : l ≤ d) {T : Matrix (Fin d) (Fin d) ℝ}
    (hdet : T.det ^ 2 = 1) : 0 < extNormSq l T := by
  obtain ⟨O, σ, hO, hσ, hmono, hT⟩ := exists_orthogonal_diag_sorted T
  rw [extNormSq_eq_prod_Ico hO hσ hmono hT hl]
  exact prod_pos fun n _ => extσ_pos (pos_of_det_sq_eq_one hO hσ hT hdet) n

/-! ### The gap lemma -/

/-- **gap lemma in terms of exterior norms**: two unit `k`-frames whose `T`-volume is nearly
minimal are nearly parallel, when `‖∧^{d-k}T‖² > ‖∧^{d-k-1}T‖ ‖∧^{d-k+1}T‖` -/
theorem one_sub_det_sq_le_of_extNormSq {d k : ℕ} (hk : 0 < k) (hkd : k < d)
    {T : Matrix (Fin d) (Fin d) ℝ} (hdet : T.det ^ 2 = 1)
    (hgap : extNormSq (d - k - 1) T * extNormSq (d - k + 1) T < extNormSq (d - k) T ^ 2)
    {P P' : Matrix (Fin d) (Fin k) ℝ} (hP : gramDet P = 1) (hP' : gramDet P' = 1) {η : ℝ}
    (hvol : gramDet (T * P) * extNormSq (d - k) T ≤ 1 + η)
    (hvol' : gramDet (T * P') * extNormSq (d - k) T ≤ 1 + η) :
    1 - (P.transpose * P').det ^ 2 ≤
      4 * η * (extNormSq (d - k - 1) T * extNormSq (d - k + 1) T) /
        (extNormSq (d - k) T ^ 2 - extNormSq (d - k - 1) T * extNormSq (d - k + 1) T) := by
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  obtain ⟨O, σ, hO, hσ, hmono, hT⟩ := exists_orthogonal_diag_sorted T
  have hpos := pos_of_det_sq_eq_one hO hσ hT hdet
  obtain ⟨s, hs⟩ : ∃ s : ℕ → ℝ, s = extσ σ := ⟨_, rfl⟩
  have hspos : ∀ n, 0 < s n := fun n => by
    rw [hs]
    exact extσ_pos hpos n
  -- the three exterior norms
  have hE0 : extNormSq (d - (k' + 1)) T = ∏ n ∈ Ico (k' + 1) d, s n := by
    rw [extNormSq_eq_prod_Ico hO hσ hmono hT (by omega),
      show d - (d - (k' + 1)) = k' + 1 by omega, hs]
  have hE1 : extNormSq (d - (k' + 1) - 1) T = ∏ n ∈ Ico (k' + 2) d, s n := by
    rw [extNormSq_eq_prod_Ico hO hσ hmono hT (by omega),
      show d - (d - (k' + 1) - 1) = k' + 2 by omega, hs]
  have hE2 : extNormSq (d - (k' + 1) + 1) T = ∏ n ∈ Ico k' d, s n := by
    rw [extNormSq_eq_prod_Ico hO hσ hmono hT (by omega),
      show d - (d - (k' + 1) + 1) = k' by omega, hs]
  obtain ⟨a, ha⟩ : ∃ a, a = ∏ n ∈ range k', s n := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c, c = ∏ n ∈ Ico (k' + 2) d, s n := ⟨_, rfl⟩
  obtain ⟨x, hx⟩ : ∃ x, x = s k' := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y, y = s (k' + 1) := ⟨_, rfl⟩
  have ha0 : 0 < a := by
    rw [ha]
    exact prod_pos fun n _ => hspos n
  have hc0 : 0 < c := by
    rw [hc]
    exact prod_pos fun n _ => hspos n
  have hx0 : 0 < x := hx ▸ hspos _
  have hy0 : 0 < y := hy ▸ hspos _
  have h0 : ∏ n ∈ Ico (k' + 1) d, s n = y * c := by
    rw [prod_eq_prod_Ico_succ_bot hkd, hy, hc]
  have h2 : ∏ n ∈ Ico k' d, s n = x * (y * c) := by
    rw [prod_eq_prod_Ico_succ_bot (by omega : k' < d), h0, hx]
  have hall : a * (x * (y * c)) = 1 := by
    rw [← h2, ha, prod_range_mul_prod_Ico _ (by omega : k' ≤ d), hs, prod_extσ_range,
      ← det_sq_eq_prod hO hT, hdet]
  rw [hE0, hE1, hE2, h0, h2, ← hc] at hgap ⊢
  rw [hE0, h0] at hvol hvol'
  -- the gap between the smallest and the other products of `k` singular values
  have hyc : 0 < y * c * c := mul_pos (mul_pos hy0 hc0) hc0
  have hxy : x < y := by
    have h : x * (y * c * c) < y * (y * c * c) := by
      have e1 : c * (x * (y * c)) = x * (y * c * c) := by ring
      have e2 : (y * c) ^ 2 = y * (y * c * c) := by ring
      rw [← e1, ← e2]
      exact hgap
    exact lt_of_mul_lt_mul_right h hyc.le
  have hS₀ : ∏ i ∈ (botSet hkd.le).1, σ i = a * x := by
    rw [prod_botSet, prod_range_succ, ← hs, ← ha, ← hx]
  have hgapS : ∀ S : {S : Finset (Fin d) // S.card = k' + 1}, S ≠ botSet hkd.le →
      a * y ≤ ∏ i ∈ S.1, σ i := fun S hS => by
    have h := prod_ge_of_ne_botSet hmono hσ hkd S hS
    rwa [← hs, ← ha, ← hy] at h
  have hmM : a * x < a * y := mul_lt_mul_of_pos_left hxy ha0
  have hvolm : ∀ Q : Matrix (Fin d) (Fin (k' + 1)) ℝ, gramDet (T * Q) * (y * c) ≤ 1 + η →
      gramDet (T * Q) ≤ a * x + η * (a * x) := fun Q hQ => by
    calc gramDet (T * Q) = gramDet (T * Q) * (a * (x * (y * c))) := by rw [hall, mul_one]
      _ = gramDet (T * Q) * (y * c) * (a * x) := by ring
      _ ≤ (1 + η) * (a * x) := mul_le_mul_of_nonneg_right hQ (mul_pos ha0 hx0).le
      _ = a * x + η * (a * x) := by ring
  have h1 := one_sub_minor_sq_le_of_gap hO hT (botSet hkd.le) hmM hS₀ hgapS hP (hvolm P hvol)
  have h1' := one_sub_minor_sq_le_of_gap hO hT (botSet hkd.le) hmM hS₀ hgapS hP' (hvolm P' hvol')
  have h := one_sub_det_sq_le hO (botSet hkd.le) hP hP' h1 h1'
  have hd1 : a * y - a * x ≠ 0 := (sub_pos.2 hmM).ne'
  have hd2 : (y * c) ^ 2 - c * (x * (y * c)) ≠ 0 := (sub_pos.2 hgap).ne'
  have e : 4 * η * (c * (x * (y * c))) / ((y * c) ^ 2 - c * (x * (y * c))) =
      2 * (η * (a * x) / (a * y - a * x) + η * (a * x) / (a * y - a * x)) := by
    have hd3 : y - x ≠ 0 := (sub_pos.2 hxy).ne'
    have e1 : (y * c) ^ 2 - c * (x * (y * c)) = y * c * c * (y - x) := by ring
    have e2 : a * y - a * x = a * (y - x) := by ring
    rw [e1, e2]
    field_simp
    ring
  rw [e]
  exact h

/-! ### Uniqueness of the plane of minimal backward volume -/

/-- a nondegenerate frame can be rescaled to have volume `1` -/
private lemma exists_isUnit_gramDet_mul_eq_one {d l : ℕ} {P : Matrix (Fin d) (Fin l) ℝ}
    (h : 0 < gramDet P) :
    ∃ c : Matrix (Fin l) (Fin l) ℝ, IsUnit c.det ∧ gramDet (P * c) = 1 := by
  cases l with
  | zero => exact ⟨1, by simp, by simp [gramDet]⟩
  | succ n =>
    obtain ⟨c, hc⟩ : ∃ c : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ, c = Matrix.diagonal
      (Function.update (fun _ => (1 : ℝ)) (0 : Fin (n + 1)) (√(gramDet P))⁻¹) := ⟨_, rfl⟩
    have hdet : c.det = (√(gramDet P))⁻¹ := by
      rw [hc, Matrix.det_diagonal, Finset.prod_update_of_mem (Finset.mem_univ _)]
      simp
    refine ⟨c, ?_, ?_⟩
    · rw [hdet]
      exact isUnit_iff_ne_zero.2 (inv_ne_zero (Real.sqrt_ne_zero'.2 h))
    · rw [gramDet_mul_right, hdet, inv_pow, Real.sq_sqrt h.le, inv_mul_cancel₀ h.ne']

/-- the case of unit frames and `0 < k < d` of `frames_eq_of_rates` -/
private lemma one_sub_det_sq_le_zero_of_rates {d k : ℕ} (hk : 0 < k) (hkd : k < d)
    {T : ℕ → Matrix (Fin d) (Fin d) ℝ} (hdet : ∀ j, (T j).det ^ 2 = 1) (Λ : ℕ → ℝ)
    (hE : ∀ l ≤ d, Filter.Tendsto (fun j : ℕ => Real.log (extNormSq l (T j)) / (2 * j))
      Filter.atTop (nhds (Λ l)))
    (hgap : Λ (d - k - 1) + Λ (d - k + 1) < 2 * Λ (d - k))
    {P P' : Matrix (Fin d) (Fin k) ℝ} (hP : gramDet P = 1) (hP' : gramDet P' = 1)
    (hvol : ∀ ε > 0, ∀ᶠ j : ℕ in Filter.atTop,
      Real.log (gramDet (T j * P)) ≤ 2 * ((-Λ (d - k) + ε) * j))
    (hvol' : ∀ ε > 0, ∀ᶠ j : ℕ in Filter.atTop,
      Real.log (gramDet (T j * P')) ≤ 2 * ((-Λ (d - k) + ε) * j)) :
    1 - (P.transpose * P').det ^ 2 ≤ 0 := by
  obtain ⟨L, hL⟩ : ∃ L, L = Λ (d - k) := ⟨_, rfl⟩
  obtain ⟨Lm, hLm⟩ : ∃ Lm, Lm = Λ (d - k - 1) := ⟨_, rfl⟩
  obtain ⟨Lp, hLp⟩ : ∃ Lp, Lp = Λ (d - k + 1) := ⟨_, rfl⟩
  rw [← hL, ← hLm, ← hLp] at hgap
  rw [← hL] at hvol hvol'
  obtain ⟨ε, hε⟩ : ∃ ε, ε = (2 * L - Lm - Lp) / 8 := ⟨_, rfl⟩
  have hε0 : 0 < ε := by
    rw [hε]
    linarith
  have hr1 : Real.exp (-(4 * ε)) < 1 := Real.exp_lt_one_iff.2 (by linarith)
  have hlim : Filter.Tendsto (fun j : ℕ => 4 * Real.exp (-(4 * ε)) ^ j) Filter.atTop
      (nhds 0) := by
    have h := (tendsto_pow_atTop_nhds_zero_of_lt_one (Real.exp_nonneg (-(4 * ε))) hr1).const_mul 4
    rwa [mul_zero] at h
  refine ge_of_tendsto hlim ?_
  have t0 := hE (d - k) (Nat.sub_le _ _)
  have tm := hE (d - k - 1) (by omega)
  have tp := hE (d - k + 1) (by omega)
  rw [← hL] at t0
  rw [← hLm] at tm
  rw [← hLp] at tp
  filter_upwards [Filter.eventually_gt_atTop 0,
    t0.eventually_lt_const (lt_add_of_pos_right L hε0),
    t0.eventually_const_lt (sub_lt_self L hε0),
    tm.eventually_lt_const (lt_add_of_pos_right Lm hε0),
    tp.eventually_lt_const (lt_add_of_pos_right Lp hε0),
    hvol ε hε0, hvol' ε hε0] with j hj h1 h2 h3 h4 h5 h6
  obtain ⟨z, hz⟩ : ∃ z : ℝ, z = j := ⟨_, rfl⟩
  have hz0 : 0 < z := by
    rw [hz]
    exact Nat.cast_pos.2 hj
  rw [← hz] at h1 h2 h3 h4 h5 h6
  have hTu : IsUnit (T j).det := isUnit_iff_ne_zero.2 fun h0 => by
    have h := hdet j
    rw [h0] at h
    norm_num at h
  obtain ⟨E0, hE0⟩ : ∃ E0, E0 = extNormSq (d - k) (T j) := ⟨_, rfl⟩
  obtain ⟨Em, hEm⟩ : ∃ Em, Em = extNormSq (d - k - 1) (T j) := ⟨_, rfl⟩
  obtain ⟨Ep, hEp⟩ : ∃ Ep, Ep = extNormSq (d - k + 1) (T j) := ⟨_, rfl⟩
  have hE0p : 0 < E0 := hE0 ▸ extNormSq_pos_of_det (Nat.sub_le _ _) (hdet j)
  have hEmp : 0 < Em := hEm ▸ extNormSq_pos_of_det (by omega) (hdet j)
  have hEpp : 0 < Ep := hEp ▸ extNormSq_pos_of_det (by omega) (hdet j)
  obtain ⟨G, hG⟩ : ∃ G, G = gramDet (T j * P) := ⟨_, rfl⟩
  obtain ⟨G', hG'⟩ : ∃ G', G' = gramDet (T j * P') := ⟨_, rfl⟩
  have hGp : 0 < G := hG ▸ gramDet_mul_left_pos hTu
    ((gramDet_pos_iff P).1 (by rw [hP]; exact one_pos))
  have hG'p : 0 < G' := hG' ▸ gramDet_mul_left_pos hTu
    ((gramDet_pos_iff P').1 (by rw [hP']; exact one_pos))
  rw [← hE0] at h1 h2
  rw [← hEm] at h3
  rw [← hEp] at h4
  rw [← hG] at h5
  rw [← hG'] at h6
  have h2z : 0 < 2 * z := by linarith
  rw [div_lt_iff₀ h2z] at h1 h3 h4
  rw [lt_div_iff₀ h2z] at h2
  -- `u = exp (-4 ε j)` and `V = exp (4 ε j) = 1 + η`
  obtain ⟨u, hu⟩ : ∃ u, u = Real.exp (-(4 * ε * z)) := ⟨_, rfl⟩
  obtain ⟨V, hV⟩ : ∃ V, V = Real.exp (4 * ε * z) := ⟨_, rfl⟩
  have hupow : Real.exp (-(4 * ε)) ^ j = u := by
    rw [hu, hz, ← Real.exp_natCast_mul]
    congr 1
    ring
  have hu0 : 0 < u := hu ▸ Real.exp_pos _
  have hu1 : u < 1 := by
    rw [hu]
    exact Real.exp_lt_one_iff.2 (by nlinarith)
  have hV1 : 1 ≤ V := by
    rw [hV]
    exact Real.one_le_exp (by nlinarith)
  have hVu : V * u = 1 := by
    rw [hV, hu, ← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hGE : ∀ {g : ℝ}, 0 < g → Real.log g ≤ 2 * ((-L + ε) * z) → g * E0 ≤ 1 + (V - 1) := by
    intro g hg hlog
    have e1 : g * E0 = Real.exp (Real.log g + Real.log E0) := by
      rw [Real.exp_add, Real.exp_log hg, Real.exp_log hE0p]
    rw [e1, hV, add_sub_cancel]
    exact Real.exp_le_exp.2 (by nlinarith)
  have hXY : Em * Ep ≤ u ^ 2 * E0 ^ 2 := by
    have e1 : Em * Ep = Real.exp (Real.log Em + Real.log Ep) := by
      rw [Real.exp_add, Real.exp_log hEmp, Real.exp_log hEpp]
    have e2 : u ^ 2 * E0 ^ 2 =
        Real.exp (-(4 * ε * z) + -(4 * ε * z) + (Real.log E0 + Real.log E0)) := by
      rw [Real.exp_add, Real.exp_add, Real.exp_add, Real.exp_log hE0p, ← hu]
      ring
    rw [e1, e2]
    refine Real.exp_le_exp.2 ?_
    have e3 : ε * z = (2 * L - Lm - Lp) / 8 * z := by rw [hε]
    nlinarith
  have hY : 0 < E0 ^ 2 := pow_pos hE0p 2
  have hX : 0 ≤ Em * Ep := (mul_pos hEmp hEpp).le
  have hu2 : u ^ 2 < 1 := by nlinarith
  have hgapE : Em * Ep < E0 ^ 2 := by nlinarith
  rw [hupow]
  have hmain := one_sub_det_sq_le_of_extNormSq hk hkd (hdet j) (η := V - 1)
    (by rw [← hEm, ← hEp, ← hE0]; exact hgapE) hP hP'
    (by rw [← hG, ← hE0]; exact hGE hGp h5) (by rw [← hG', ← hE0]; exact hGE hG'p h6)
  rw [← hEm, ← hEp, ← hE0] at hmain
  refine hmain.trans ?_
  rw [div_le_iff₀ (sub_pos.2 hgapE)]
  have hV1' : 0 ≤ V - 1 + u := by linarith
  have s1 : (V - 1 + u) * (Em * Ep) ≤ (V - 1 + u) * (u ^ 2 * E0 ^ 2) :=
    mul_le_mul_of_nonneg_left hXY hV1'
  have s2 : (V - 1 + u) * (u ^ 2 * E0 ^ 2) = (u - u ^ 2 * (1 - u)) * E0 ^ 2 := by
    have h : V * u ^ 2 = u := by rw [sq, ← mul_assoc, hVu, one_mul]
    linear_combination E0 ^ 2 * h
  have s3 : (u - u ^ 2 * (1 - u)) * E0 ^ 2 ≤ u * E0 ^ 2 := by
    refine mul_le_mul_of_nonneg_right ?_ hY.le
    have h := mul_nonneg (sq_nonneg u) (sub_nonneg.2 hu1.le)
    linarith
  linarith

/-- **uniqueness of the plane of minimal backward volume.**  Let `T j` be matrices of
determinant `±1` whose exterior norms grow at the rates `Λ l` in the degrees `d-k-1, d-k, d-k+1`,
with a gap `Λ (d-k-1) + Λ (d-k+1) < 2 Λ (d-k)`.  Two `k`-frames whose logarithmic Jacobians under
`T j` are asymptotically at most `-Λ (d-k)` span the same plane. -/
theorem frames_eq_of_rates {d k : ℕ} (hkd : k ≤ d) {T : ℕ → Matrix (Fin d) (Fin d) ℝ}
    (hdet : ∀ j, (T j).det ^ 2 = 1) (Λ : ℕ → ℝ)
    (hE : ∀ l ≤ d, Filter.Tendsto (fun j : ℕ => Real.log (extNormSq l (T j)) / (2 * j))
      Filter.atTop (nhds (Λ l)))
    (hgap : 0 < k → k < d → Λ (d - k - 1) + Λ (d - k + 1) < 2 * Λ (d - k))
    {P P' : Matrix (Fin d) (Fin k) ℝ} (hP : 0 < gramDet P) (hP' : 0 < gramDet P')
    (hvol : ∀ ε > 0, ∀ᶠ j : ℕ in Filter.atTop, logJac (T j) P ≤ (-Λ (d - k) + ε) * j)
    (hvol' : ∀ ε > 0, ∀ᶠ j : ℕ in Filter.atTop, logJac (T j) P' ≤ (-Λ (d - k) + ε) * j) :
    ∃ c : Matrix (Fin k) (Fin k) ℝ, IsUnit c.det ∧ P' = P * c := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact ⟨1, by simp, by ext i j; exact j.elim0⟩
  rcases hkd.eq_or_lt with rfl | hkd'
  · -- square frames
    have hdet_ne : ∀ {Q : Matrix (Fin k) (Fin k) ℝ}, 0 < gramDet Q → IsUnit Q.det := by
      intro Q hQ
      refine isUnit_iff_ne_zero.2 fun h0 => ?_
      rw [gramDet, Matrix.det_mul, Matrix.det_transpose, h0, mul_zero] at hQ
      exact lt_irrefl _ hQ
    refine ⟨P⁻¹ * P', ?_, ?_⟩
    · rw [Matrix.det_mul]
      exact (Matrix.isUnit_nonsing_inv_det_iff.2 (hdet_ne hP)).mul (hdet_ne hP')
    · rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ (hdet_ne hP), Matrix.one_mul]
  -- the main case: normalise the frames
  obtain ⟨c₁, hc₁, hP₁⟩ := exists_isUnit_gramDet_mul_eq_one hP
  obtain ⟨c₁', hc₁', hP₁'⟩ := exists_isUnit_gramDet_mul_eq_one hP'
  have hTu : ∀ j, IsUnit (T j).det := fun j => isUnit_iff_ne_zero.2 fun h0 => by
    have h := hdet j
    rw [h0] at h
    norm_num at h
  have hconv : ∀ {Q : Matrix (Fin d) (Fin k) ℝ} {c : Matrix (Fin k) (Fin k) ℝ}, IsUnit c.det →
      gramDet (Q * c) = 1 →
      (∀ ε > 0, ∀ᶠ j : ℕ in Filter.atTop, logJac (T j) Q ≤ (-Λ (d - k) + ε) * j) →
      ∀ ε > 0, ∀ᶠ j : ℕ in Filter.atTop,
        Real.log (gramDet (T j * (Q * c))) ≤ 2 * ((-Λ (d - k) + ε) * j) := by
    intro Q c hc hQc hQ ε hε
    filter_upwards [hQ ε hε] with j hj
    rw [← logJac_mul_right (hTu j) Q hc, logJac, hQc, Real.log_one, sub_zero] at hj
    linarith
  have h1 := one_sub_det_sq_le_zero_of_rates hk hkd' hdet Λ hE (hgap hk hkd') hP₁ hP₁'
    (hconv hc₁ hP₁ hvol) (hconv hc₁' hP₁' hvol')
  have h2 := det_transpose_mul_sq_le (P' * c₁') (P * c₁)
  rw [hP₁, hP₁', mul_one] at h2
  obtain ⟨c, hc, hcP⟩ := exists_mul_eq_of_det_sq_eq_one hP₁ hP₁' (le_antisymm h2 (by linarith))
  refine ⟨c₁ * c * c₁'⁻¹, ?_, ?_⟩
  · rw [Matrix.det_mul, Matrix.det_mul]
    exact (hc₁.mul hc).mul (Matrix.isUnit_nonsing_inv_det_iff.2 hc₁')
  · rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← hcP, Matrix.mul_assoc,
      Matrix.mul_nonsing_inv _ hc₁', Matrix.mul_one]

end RationalBilliards
