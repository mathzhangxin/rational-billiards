/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# The pairing of two isotropic flags, in frames

In a symplectic vector space `(ℝ^N, ω)`, `ω(u, v) = uᵀ J v`, two isotropic flags `H ⊂ L` and
`H' ⊂ L'` with `dim H = dim H' = m`, `dim L = dim L' = m + k` are described by *frames*:
`N × (m + k)` matrices `Φ = [h | l]`, `Φ' = [h' | l']` whose first `m` columns span `H` (resp.
`H'`) and whose columns span `L` (resp. `L'`). The pairing `L/H × L'/H' → ℝ`,
`([u], [u']) ↦ ω(u - h(u), u')`, where `h(u) ∈ H` makes `u - h(u)` orthogonal to `H'`, has in
these frames the matrix `e - b a⁻¹ c`, the Schur complement of `a` in the Gram matrix
`Φᵀ J Φ' = [[a, c], [b, e]]`.

This file collects the algebra of this Schur complement in a form which is polynomial in the
frames: we use `schurAdj = det a • e - b * adj a * c`, which makes sense over any commutative
ring and commutes with base change (`schurAdj_map`).

## Main results

* `schurAdj_frameChange_left`, `schurAdj_frameChange_right`: under a change of adapted frame
  `[h | l] ↦ [h gh | h x + l gl]` the matrix `schurAdj` is multiplied by `det gh` and by `glᵀ` on
  the left (resp. `gl` on the right).
* `isotropic_specL`, `isotropic_specR`, `gram_specL_specR`, `schurAdj_specL_specR`: for base
  frames with Gram matrix `[[a, 0], [0, 1]]` and symmetric `S`, `T`, the frames
  `[h₀ | l₀ + l₀' S]` and `[h₀' | l₀' + l₀ T]` are isotropic with Gram matrix
  `[[a, 0], [0, 1 - Sᵀ T]]`.
* `mulVec_injective_of_gram`: a frame with an invertible Gram matrix against another frame has
  linearly independent columns.
-/

namespace RationalBilliards

open Matrix

variable {R : Type*} [CommRing R] {N m k : ℕ}

/-! ### Definitions -/

/-- The Gram matrix `Φᵀ J Φ'` of two frames. -/
def gram (J : Matrix (Fin N) (Fin N) R) (Φ Φ' : Matrix (Fin N) (Fin m ⊕ Fin k) R) :
    Matrix (Fin m ⊕ Fin k) (Fin m ⊕ Fin k) R := Φ.transpose * J * Φ'

/-- The polynomial form `det a • e - b * adj a * c` of the Schur complement of the upper left
block `a` in the Gram matrix `[[a, c], [b, e]]`. -/
def schurAdj (J : Matrix (Fin N) (Fin N) R) (Φ Φ' : Matrix (Fin N) (Fin m ⊕ Fin k) R) :
    Matrix (Fin k) (Fin k) R :=
  (gram J Φ Φ').toBlocks₁₁.det • (gram J Φ Φ').toBlocks₂₂
    - (gram J Φ Φ').toBlocks₂₁ * (gram J Φ Φ').toBlocks₁₁.adjugate * (gram J Φ Φ').toBlocks₁₂

/-- A frame is isotropic. -/
def Isotropic (J : Matrix (Fin N) (Fin N) R) (Φ : Matrix (Fin N) (Fin m ⊕ Fin k) R) : Prop :=
  Φ.transpose * J * Φ = 0

/-- The change of adapted frame `[h | l] ↦ [h gh | h x + l gl]`. -/
def frameChange (gh : Matrix (Fin m) (Fin m) R) (x : Matrix (Fin m) (Fin k) R)
    (gl : Matrix (Fin k) (Fin k) R) : Matrix (Fin m ⊕ Fin k) (Fin m ⊕ Fin k) R :=
  Matrix.fromBlocks gh x 0 gl

/-- The frame `[h₀ | l₀ + l₀' S]` built from two base frames. -/
def specL (Φ₀ Φ₀' : Matrix (Fin N) (Fin m ⊕ Fin k) R) (S : Matrix (Fin k) (Fin k) R) :
    Matrix (Fin N) (Fin m ⊕ Fin k) R :=
  Φ₀ + Φ₀' * Matrix.fromBlocks 0 0 0 S

/-- The frame `[h₀' | l₀' + l₀ T]` built from two base frames. -/
def specR (Φ₀ Φ₀' : Matrix (Fin N) (Fin m ⊕ Fin k) R) (T : Matrix (Fin k) (Fin k) R) :
    Matrix (Fin N) (Fin m ⊕ Fin k) R :=
  Φ₀' + Φ₀ * Matrix.fromBlocks 0 0 0 T

/-! ### Elementary properties of the Gram matrix -/

lemma isotropic_iff_gram {J : Matrix (Fin N) (Fin N) R} {Φ : Matrix (Fin N) (Fin m ⊕ Fin k) R} :
    Isotropic J Φ ↔ gram J Φ Φ = 0 := Iff.rfl

lemma gram_mul_left (J : Matrix (Fin N) (Fin N) R) (Φ Φ' : Matrix (Fin N) (Fin m ⊕ Fin k) R)
    (g : Matrix (Fin m ⊕ Fin k) (Fin m ⊕ Fin k) R) :
    gram J (Φ * g) Φ' = g.transpose * gram J Φ Φ' := by
  simp only [gram, transpose_mul, Matrix.mul_assoc]

lemma gram_mul_right (J : Matrix (Fin N) (Fin N) R) (Φ Φ' : Matrix (Fin N) (Fin m ⊕ Fin k) R)
    (g : Matrix (Fin m ⊕ Fin k) (Fin m ⊕ Fin k) R) :
    gram J Φ (Φ' * g) = gram J Φ Φ' * g := by
  simp only [gram, Matrix.mul_assoc]

lemma gram_add_left (J : Matrix (Fin N) (Fin N) R) (Φ Ψ Φ' : Matrix (Fin N) (Fin m ⊕ Fin k) R) :
    gram J (Φ + Ψ) Φ' = gram J Φ Φ' + gram J Ψ Φ' := by
  simp only [gram, transpose_add, Matrix.add_mul]

lemma gram_add_right (J : Matrix (Fin N) (Fin N) R) (Φ Φ' Ψ : Matrix (Fin N) (Fin m ⊕ Fin k) R) :
    gram J Φ (Φ' + Ψ) = gram J Φ Φ' + gram J Φ Ψ := by
  simp only [gram, Matrix.mul_add]

/-- For an antisymmetric form, the Gram matrix is antisymmetric in the two frames. -/
lemma gram_transpose {J : Matrix (Fin N) (Fin N) R} (hJ : J.transpose = -J)
    (Φ Φ' : Matrix (Fin N) (Fin m ⊕ Fin k) R) :
    (gram J Φ Φ').transpose = -gram J Φ' Φ := by
  simp only [gram, transpose_mul, transpose_transpose, hJ, Matrix.mul_neg, Matrix.neg_mul,
    Matrix.mul_assoc]

/-- Base change. -/
lemma gram_map {S : Type*} [CommRing S] (f : R →+* S) (J : Matrix (Fin N) (Fin N) R)
    (Φ Φ' : Matrix (Fin N) (Fin m ⊕ Fin k) R) :
    (gram J Φ Φ').map f = gram (J.map f) (Φ.map f) (Φ'.map f) := by
  simp only [gram, Matrix.map_mul, transpose_map]

/-- Base change. -/
lemma schurAdj_map {S : Type*} [CommRing S] (f : R →+* S) (J : Matrix (Fin N) (Fin N) R)
    (Φ Φ' : Matrix (Fin N) (Fin m ⊕ Fin k) R) :
    (schurAdj J Φ Φ').map f = schurAdj (J.map f) (Φ.map f) (Φ'.map f) := by
  have h11 : (gram (J.map f) (Φ.map f) (Φ'.map f)).toBlocks₁₁ = (gram J Φ Φ').toBlocks₁₁.map f := by
    rw [← gram_map]; rfl
  have h12 : (gram (J.map f) (Φ.map f) (Φ'.map f)).toBlocks₁₂ = (gram J Φ Φ').toBlocks₁₂.map f := by
    rw [← gram_map]; rfl
  have h21 : (gram (J.map f) (Φ.map f) (Φ'.map f)).toBlocks₂₁ = (gram J Φ Φ').toBlocks₂₁.map f := by
    rw [← gram_map]; rfl
  have h22 : (gram (J.map f) (Φ.map f) (Φ'.map f)).toBlocks₂₂ = (gram J Φ Φ').toBlocks₂₂.map f := by
    rw [← gram_map]; rfl
  have hdet : ((gram J Φ Φ').toBlocks₁₁.map f).det = f (gram J Φ Φ').toBlocks₁₁.det := by
    rw [RingHom.map_det, RingHom.mapMatrix_apply]
  have hadj : ((gram J Φ Φ').toBlocks₁₁.map f).adjugate =
      (gram J Φ Φ').toBlocks₁₁.adjugate.map f := by
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_adjugate, RingHom.mapMatrix_apply]
  rw [schurAdj, schurAdj, h11, h12, h21, h22, hdet, hadj,
    Matrix.map_sub _ (map_sub f), Matrix.map_mul, Matrix.map_mul]
  congr 1
  ext i j
  simp [Matrix.smul_apply]

/-! ### Change of frames -/

lemma gram_frameChange_left (J : Matrix (Fin N) (Fin N) R)
    (Φ Φ' : Matrix (Fin N) (Fin m ⊕ Fin k) R) (gh : Matrix (Fin m) (Fin m) R)
    (x : Matrix (Fin m) (Fin k) R) (gl : Matrix (Fin k) (Fin k) R) :
    gram J (Φ * frameChange gh x gl) Φ' = (frameChange gh x gl).transpose * gram J Φ Φ' :=
  gram_mul_left J Φ Φ' _

lemma gram_frameChange_right (J : Matrix (Fin N) (Fin N) R)
    (Φ Φ' : Matrix (Fin N) (Fin m ⊕ Fin k) R) (gh : Matrix (Fin m) (Fin m) R)
    (x : Matrix (Fin m) (Fin k) R) (gl : Matrix (Fin k) (Fin k) R) :
    gram J Φ (Φ' * frameChange gh x gl) = gram J Φ Φ' * frameChange gh x gl :=
  gram_mul_right J Φ Φ' _

/-- The Schur complement in terms of the blocks of the Gram matrix. -/
lemma schurAdj_of_gram_eq {J : Matrix (Fin N) (Fin N) R} {Φ Φ' : Matrix (Fin N) (Fin m ⊕ Fin k) R}
    {a : Matrix (Fin m) (Fin m) R} {c : Matrix (Fin m) (Fin k) R} {b : Matrix (Fin k) (Fin m) R}
    {e : Matrix (Fin k) (Fin k) R} (hG : gram J Φ Φ' = Matrix.fromBlocks a c b e) :
    schurAdj J Φ Φ' = a.det • e - b * a.adjugate * c := by
  simp only [schurAdj, hG, toBlocks_fromBlocks₁₁, toBlocks_fromBlocks₁₂, toBlocks_fromBlocks₂₁,
    toBlocks_fromBlocks₂₂]

/-- The Gram matrix is the block matrix of its blocks. -/
private lemma gram_eq_fromBlocks (J : Matrix (Fin N) (Fin N) R)
    (Φ Φ' : Matrix (Fin N) (Fin m ⊕ Fin k) R) :
    gram J Φ Φ' = Matrix.fromBlocks (gram J Φ Φ').toBlocks₁₁ (gram J Φ Φ').toBlocks₁₂
      (gram J Φ Φ').toBlocks₂₁ (gram J Φ Φ').toBlocks₂₂ :=
  (fromBlocks_toBlocks _).symm

private lemma schur_left_aux (a : Matrix (Fin m) (Fin m) R) (c : Matrix (Fin m) (Fin k) R)
    (b : Matrix (Fin k) (Fin m) R) (e : Matrix (Fin k) (Fin k) R) (gh : Matrix (Fin m) (Fin m) R)
    (x : Matrix (Fin m) (Fin k) R) (gl : Matrix (Fin k) (Fin k) R) :
    (gh.transpose * a).det • (x.transpose * c + gl.transpose * e)
        - (x.transpose * a + gl.transpose * b) * (gh.transpose * a).adjugate * (gh.transpose * c)
      = gh.det • (gl.transpose * (a.det • e - b * a.adjugate * c)) := by
  have h1 : (gh.transpose * a).adjugate * (gh.transpose * c) = gh.det • (a.adjugate * c) := by
    rw [adjugate_mul_distrib, Matrix.mul_assoc, ← Matrix.mul_assoc gh.transpose.adjugate,
      adjugate_mul, det_transpose, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul]
  have h2 : a * (a.adjugate * c) = a.det • c := by
    rw [← Matrix.mul_assoc, mul_adjugate, Matrix.smul_mul, Matrix.one_mul]
  rw [Matrix.mul_assoc, h1, det_mul, det_transpose]
  simp only [Matrix.add_mul, Matrix.mul_smul, Matrix.mul_sub, Matrix.mul_assoc, h2]
  module

private lemma schur_right_aux (a : Matrix (Fin m) (Fin m) R) (c : Matrix (Fin m) (Fin k) R)
    (b : Matrix (Fin k) (Fin m) R) (e : Matrix (Fin k) (Fin k) R) (gh : Matrix (Fin m) (Fin m) R)
    (x : Matrix (Fin m) (Fin k) R) (gl : Matrix (Fin k) (Fin k) R) :
    (a * gh).det • (b * x + e * gl) - b * gh * (a * gh).adjugate * (a * x + c * gl)
      = gh.det • ((a.det • e - b * a.adjugate * c) * gl) := by
  have h1 : b * gh * (a * gh).adjugate = gh.det • (b * a.adjugate) := by
    rw [adjugate_mul_distrib, Matrix.mul_assoc, ← Matrix.mul_assoc gh, mul_adjugate,
      Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul]
  have h2 : b * a.adjugate * a = a.det • b := by
    rw [Matrix.mul_assoc, adjugate_mul, Matrix.mul_smul, Matrix.mul_one]
  have h3 : b * a.adjugate * (a * x) = a.det • (b * x) := by
    rw [← Matrix.mul_assoc, h2, Matrix.smul_mul]
  rw [h1, det_mul]
  simp only [Matrix.mul_add, Matrix.smul_mul, Matrix.sub_mul, h3]
  simp only [Matrix.mul_assoc]
  module

/-- Change of the left frame. -/
lemma schurAdj_frameChange_left (J : Matrix (Fin N) (Fin N) R)
    (Φ Φ' : Matrix (Fin N) (Fin m ⊕ Fin k) R) (gh : Matrix (Fin m) (Fin m) R)
    (x : Matrix (Fin m) (Fin k) R) (gl : Matrix (Fin k) (Fin k) R) :
    schurAdj J (Φ * frameChange gh x gl) Φ' = gh.det • (gl.transpose * schurAdj J Φ Φ') := by
  have hG := gram_eq_fromBlocks J Φ Φ'
  have hG' : gram J (Φ * frameChange gh x gl) Φ' = Matrix.fromBlocks
      (gh.transpose * (gram J Φ Φ').toBlocks₁₁) (gh.transpose * (gram J Φ Φ').toBlocks₁₂)
      (x.transpose * (gram J Φ Φ').toBlocks₁₁ + gl.transpose * (gram J Φ Φ').toBlocks₂₁)
      (x.transpose * (gram J Φ Φ').toBlocks₁₂ + gl.transpose * (gram J Φ Φ').toBlocks₂₂) := by
    rw [gram_frameChange_left, frameChange, fromBlocks_transpose]
    conv_lhs => rw [hG]
    rw [fromBlocks_multiply]
    simp only [transpose_zero, Matrix.zero_mul, add_zero]
  rw [schurAdj_of_gram_eq hG', schurAdj_of_gram_eq hG]
  exact schur_left_aux _ _ _ _ _ _ _

/-- Change of the right frame. -/
lemma schurAdj_frameChange_right (J : Matrix (Fin N) (Fin N) R)
    (Φ Φ' : Matrix (Fin N) (Fin m ⊕ Fin k) R) (gh : Matrix (Fin m) (Fin m) R)
    (x : Matrix (Fin m) (Fin k) R) (gl : Matrix (Fin k) (Fin k) R) :
    schurAdj J Φ (Φ' * frameChange gh x gl) = gh.det • (schurAdj J Φ Φ' * gl) := by
  have hG := gram_eq_fromBlocks J Φ Φ'
  have hG' : gram J Φ (Φ' * frameChange gh x gl) = Matrix.fromBlocks
      ((gram J Φ Φ').toBlocks₁₁ * gh)
      ((gram J Φ Φ').toBlocks₁₁ * x + (gram J Φ Φ').toBlocks₁₂ * gl)
      ((gram J Φ Φ').toBlocks₂₁ * gh)
      ((gram J Φ Φ').toBlocks₂₁ * x + (gram J Φ Φ').toBlocks₂₂ * gl) := by
    rw [gram_frameChange_right, frameChange]
    conv_lhs => rw [hG]
    rw [fromBlocks_multiply]
    simp only [Matrix.mul_zero, add_zero]
  rw [schurAdj_of_gram_eq hG', schurAdj_of_gram_eq hG]
  exact schur_right_aux _ _ _ _ _ _ _

/-- Isotropy is preserved by a change of frame. -/
lemma Isotropic.frameChange {J : Matrix (Fin N) (Fin N) R} {Φ : Matrix (Fin N) (Fin m ⊕ Fin k) R}
    (h : Isotropic J Φ) (g : Matrix (Fin m ⊕ Fin k) (Fin m ⊕ Fin k) R) : Isotropic J (Φ * g) := by
  rw [isotropic_iff_gram] at h ⊢
  rw [gram_mul_left, gram_mul_right, h, Matrix.zero_mul, Matrix.mul_zero]

/-! ### The special frames -/

section Special

variable {J : Matrix (Fin N) (Fin N) R} {Φ₀ Φ₀' : Matrix (Fin N) (Fin m ⊕ Fin k) R}

/-- The special frames: Gram matrices. -/
lemma gram_specL_base (h₀' : Isotropic J Φ₀') (S : Matrix (Fin k) (Fin k) R) :
    gram J (specL Φ₀ Φ₀' S) Φ₀' = gram J Φ₀ Φ₀' := by
  rw [isotropic_iff_gram] at h₀'
  rw [specL, gram_add_left, gram_mul_left, h₀', Matrix.mul_zero, add_zero]

/-- The special frames: Gram matrices. -/
lemma gram_base_specR (h₀ : Isotropic J Φ₀) (T : Matrix (Fin k) (Fin k) R) :
    gram J Φ₀ (specR Φ₀ Φ₀' T) = gram J Φ₀ Φ₀' := by
  rw [isotropic_iff_gram] at h₀
  rw [specR, gram_add_right, gram_mul_right, h₀, Matrix.zero_mul, add_zero]

/-- The special frames: Gram matrices. -/
lemma gram_specL_specR (hJ : J.transpose = -J) (h₀ : Isotropic J Φ₀) (h₀' : Isotropic J Φ₀')
    {a : Matrix (Fin m) (Fin m) R} (hG : gram J Φ₀ Φ₀' = Matrix.fromBlocks a 0 0 1)
    (S T : Matrix (Fin k) (Fin k) R) :
    gram J (specL Φ₀ Φ₀' S) (specR Φ₀ Φ₀' T) =
      Matrix.fromBlocks a 0 0 (1 - S.transpose * T) := by
  have hG' : gram J Φ₀' Φ₀ = -Matrix.fromBlocks a.transpose 0 0 1 := by
    rw [← neg_eq_iff_eq_neg, ← gram_transpose hJ, hG, fromBlocks_transpose]
    simp only [transpose_zero, transpose_one]
  rw [isotropic_iff_gram] at h₀ h₀'
  rw [specL, specR, gram_add_left, gram_add_right, gram_add_right, gram_mul_left, gram_mul_left,
    gram_mul_right, gram_mul_right, h₀, h₀', hG, hG', fromBlocks_transpose]
  simp only [Matrix.zero_mul, Matrix.mul_zero, add_zero, Matrix.neg_mul, Matrix.mul_neg,
    fromBlocks_multiply, transpose_zero, Matrix.one_mul, zero_add, zero_sub, fromBlocks_neg,
    fromBlocks_add, neg_zero, ← sub_eq_add_neg]

/-- The special frames: isotropy. -/
lemma isotropic_specL (hJ : J.transpose = -J) (h₀ : Isotropic J Φ₀) (h₀' : Isotropic J Φ₀')
    {a : Matrix (Fin m) (Fin m) R} (hG : gram J Φ₀ Φ₀' = Matrix.fromBlocks a 0 0 1)
    {S : Matrix (Fin k) (Fin k) R} (hS : S.transpose = S) : Isotropic J (specL Φ₀ Φ₀' S) := by
  have hG' : gram J Φ₀' Φ₀ = -Matrix.fromBlocks a.transpose 0 0 1 := by
    rw [← neg_eq_iff_eq_neg, ← gram_transpose hJ, hG, fromBlocks_transpose]
    simp only [transpose_zero, transpose_one]
  rw [isotropic_iff_gram] at h₀ h₀' ⊢
  rw [specL, gram_add_left, gram_add_right, gram_add_right, gram_mul_left, gram_mul_left,
    gram_mul_right, gram_mul_right, h₀, h₀', hG, hG', fromBlocks_transpose]
  simp only [Matrix.zero_mul, Matrix.mul_zero, add_zero, Matrix.mul_neg, fromBlocks_multiply,
    transpose_zero, Matrix.mul_one, Matrix.one_mul, zero_add, hS, add_neg_cancel]

/-- The special frames: isotropy. -/
lemma isotropic_specR (hJ : J.transpose = -J) (h₀ : Isotropic J Φ₀) (h₀' : Isotropic J Φ₀')
    {a : Matrix (Fin m) (Fin m) R} (hG : gram J Φ₀ Φ₀' = Matrix.fromBlocks a 0 0 1)
    {T : Matrix (Fin k) (Fin k) R} (hT : T.transpose = T) : Isotropic J (specR Φ₀ Φ₀' T) := by
  have hG' : gram J Φ₀' Φ₀ = -Matrix.fromBlocks a.transpose 0 0 1 := by
    rw [← neg_eq_iff_eq_neg, ← gram_transpose hJ, hG, fromBlocks_transpose]
    simp only [transpose_zero, transpose_one]
  rw [isotropic_iff_gram] at h₀ h₀' ⊢
  rw [specR, gram_add_left, gram_add_right, gram_add_right, gram_mul_left, gram_mul_left,
    gram_mul_right, gram_mul_right, h₀, h₀', hG, hG', fromBlocks_transpose]
  simp only [Matrix.zero_mul, Matrix.mul_zero, add_zero, Matrix.neg_mul, fromBlocks_multiply,
    transpose_zero, Matrix.mul_one, Matrix.one_mul, zero_add, hT, neg_add_cancel]

end Special

/-- The special frames: Schur complements. -/
lemma schurAdj_of_gram {J : Matrix (Fin N) (Fin N) R} {Φ Φ' : Matrix (Fin N) (Fin m ⊕ Fin k) R}
    {a : Matrix (Fin m) (Fin m) R} {e : Matrix (Fin k) (Fin k) R}
    (hG : gram J Φ Φ' = Matrix.fromBlocks a 0 0 e) : schurAdj J Φ Φ' = a.det • e := by
  rw [schurAdj_of_gram_eq hG, Matrix.zero_mul, Matrix.zero_mul, sub_zero]

/-- The special frames: the Schur complement of `[h₀ | l₀ + l₀' S]` against
`[h₀' | l₀' + l₀ T]` is `det a • (1 - Sᵀ T)`. -/
lemma schurAdj_specL_specR {J : Matrix (Fin N) (Fin N) R}
    {Φ₀ Φ₀' : Matrix (Fin N) (Fin m ⊕ Fin k) R} (hJ : J.transpose = -J) (h₀ : Isotropic J Φ₀)
    (h₀' : Isotropic J Φ₀') {a : Matrix (Fin m) (Fin m) R}
    (hG : gram J Φ₀ Φ₀' = Matrix.fromBlocks a 0 0 1) (S T : Matrix (Fin k) (Fin k) R) :
    schurAdj J (specL Φ₀ Φ₀' S) (specR Φ₀ Φ₀' T) = a.det • (1 - S.transpose * T) :=
  schurAdj_of_gram (gram_specL_specR hJ h₀ h₀' hG S T)

/-! ### Normalisation and linear independence, over the reals -/

/-- A frame with an invertible Gram matrix against another frame has linearly independent
columns: `Φ * v = 0 → v = 0`. -/
lemma mulVec_injective_of_gram {J : Matrix (Fin N) (Fin N) ℝ}
    {Φ Φ' : Matrix (Fin N) (Fin m ⊕ Fin k) ℝ} (h : IsUnit (gram J Φ Φ').det) :
    Function.Injective Φ.mulVec := by
  intro v w hvw
  have h' : IsUnit (gram J Φ Φ').transpose.det := by rwa [det_transpose]
  have key : ∀ u : Fin m ⊕ Fin k → ℝ, (gram J Φ Φ').transpose.mulVec u =
      Φ'.transpose.mulVec (J.transpose.mulVec (Φ.mulVec u)) := by
    intro u
    simp only [gram, transpose_mul, transpose_transpose, mulVec_mulVec, Matrix.mul_assoc]
  have hGvw : (gram J Φ Φ').transpose.mulVec v = (gram J Φ Φ').transpose.mulVec w := by
    rw [key, key, hvw]
  have := congrArg ((gram J Φ Φ').transpose⁻¹.mulVec) hGvw
  simpa only [mulVec_mulVec, nonsing_inv_mul _ h', one_mulVec] using this

/-- A frame with an invertible Gram matrix against another frame has linearly independent
columns: the version for the right frame. -/
lemma mulVec_injective_of_gram' {J : Matrix (Fin N) (Fin N) ℝ}
    {Φ Φ' : Matrix (Fin N) (Fin m ⊕ Fin k) ℝ} (h : IsUnit (gram J Φ Φ').det) :
    Function.Injective Φ'.mulVec := by
  intro v w hvw
  have key : ∀ u : Fin m ⊕ Fin k → ℝ, (gram J Φ Φ').mulVec u =
      Φ.transpose.mulVec (J.mulVec (Φ'.mulVec u)) := by
    intro u
    simp only [gram, mulVec_mulVec, Matrix.mul_assoc]
  have hGvw : (gram J Φ Φ').mulVec v = (gram J Φ Φ').mulVec w := by
    rw [key, key, hvw]
  have := congrArg ((gram J Φ Φ')⁻¹.mulVec) hGvw
  simpa only [mulVec_mulVec, nonsing_inv_mul _ h, one_mulVec] using this

end RationalBilliards
