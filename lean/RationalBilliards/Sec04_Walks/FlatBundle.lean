/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.MarkedCover.CoverStructure
import RationalBilliards.Sec04_Walks.WalkDrift

/-!
# The flat bundle of `k`-planes

The random walk of Lemma 4.2 (tex 1385–1450) runs "on the bundle of `l`-planes" (tex 1408), with
the cocycle "log of the Hodge volume of the transported plane" ("Volumes are Hodge volumes", tex
1322). `FlatBundle I k = (M̃ × Gr_k(𝒱_a)) / Γ`, with `M̃` the marked cover and `Γ` its deck group
acting on the Grassmannian by its matrices, is a separable metric space with a continuous
`SL(2, ℝ)` action, and carries the setting `GrowthSetup` of Section 4.
-/

open Matrix Filter Topology
open scoped MatrixGroups ENNReal

namespace RationalBilliards

/-! ## Linear algebra of planes as orthogonal projections -/

namespace FlatGr

variable {N : ℕ}

/-- `P` is an orthogonal projection (symmetric idempotent). -/
structure IsOrthProj (P : Matrix (Fin N) (Fin N) ℝ) : Prop where
  symm : Pᵀ = P
  idem : P * P = P

namespace IsOrthProj

variable {P : Matrix (Fin N) (Fin N) ℝ} (hP : IsOrthProj P)
include hP

lemma mul_compl : P * (1 - P) = 0 := by rw [Matrix.mul_sub, Matrix.mul_one, hP.idem, sub_self]

lemma compl_mul : (1 - P) * P = 0 := by rw [Matrix.sub_mul, Matrix.one_mul, hP.idem, sub_self]

lemma compl_idem : (1 - P) * (1 - P) = 1 - P := by
  rw [Matrix.sub_mul, Matrix.one_mul, hP.mul_compl, sub_zero]

lemma compl_symm : (1 - P)ᵀ = 1 - P := by rw [transpose_sub, transpose_one, hP.symm]

lemma compl : IsOrthProj (1 - P) := ⟨hP.compl_symm, hP.compl_idem⟩

end IsOrthProj

lemma mulVec_add_compl (P : Matrix (Fin N) (Fin N) ℝ) (v : Fin N → ℝ) :
    P *ᵥ v + (1 - P) *ᵥ v = v := by
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, add_sub_cancel]

lemma dot_mulVec_gram {m : Type*} [Fintype m] (X : Matrix m (Fin N) ℝ) (v : Fin N → ℝ) :
    v ⬝ᵥ ((Xᵀ * X) *ᵥ v) = (X *ᵥ v) ⬝ᵥ (X *ᵥ v) := by
  rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]

lemma dot_self_nonneg' {m : Type*} [Fintype m] (v : m → ℝ) : 0 ≤ v ⬝ᵥ v :=
  Finset.sum_nonneg fun i _ => mul_self_nonneg (v i)

/-- A sum of two Gram matrices is nonsingular if the two maps have no common kernel. -/
lemma det_gram_add_ne_zero {m m' : Type*} [Fintype m] [Fintype m'] (X : Matrix m (Fin N) ℝ)
    (Y : Matrix m' (Fin N) ℝ) (h : ∀ v, X *ᵥ v = 0 → Y *ᵥ v = 0 → v = 0) :
    (Xᵀ * X + Yᵀ * Y).det ≠ 0 := by
  intro h0
  obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
  have h1 : v ⬝ᵥ ((Xᵀ * X + Yᵀ * Y) *ᵥ v) = 0 := by rw [hv, dotProduct_zero]
  rw [Matrix.add_mulVec, dotProduct_add, dot_mulVec_gram, dot_mulVec_gram] at h1
  have hX := dot_self_nonneg' (X *ᵥ v)
  have hY := dot_self_nonneg' (Y *ᵥ v)
  have hX0 : (X *ᵥ v) ⬝ᵥ (X *ᵥ v) = 0 := by linarith
  have hY0 : (Y *ᵥ v) ⬝ᵥ (Y *ᵥ v) = 0 := by linarith
  exact hv0 (h v (dotProduct_self_eq_zero.1 hX0) (dotProduct_self_eq_zero.1 hY0))

/-! ### Volumes -/

/-- `P H P + (1 - P)`: the Gram matrix of `H` on the plane `range P`, extended by the identity
on its orthogonal complement. -/
def volMat (H P : Matrix (Fin N) (Fin N) ℝ) : Matrix (Fin N) (Fin N) ℝ := P * H * P + (1 - P)

/-- The squared volume, for the inner product with Gram matrix `H`, of a Euclidean-orthonormal
frame of the plane `range P`. -/
noncomputable def volSq (H P : Matrix (Fin N) (Fin N) ℝ) : ℝ := (volMat H P).det

lemma volMat_gram {L P : Matrix (Fin N) (Fin N) ℝ} (hP : IsOrthProj P) :
    volMat (Lᵀ * L) P = (L * P)ᵀ * (L * P) + (1 - P)ᵀ * (1 - P) := by
  rw [volMat, hP.compl_symm, hP.compl_idem, transpose_mul, hP.symm]
  simp only [Matrix.mul_assoc]

lemma mulVec_eq_zero_of_mul {L : Matrix (Fin N) (Fin N) ℝ} (hL : IsUnit L.det)
    {M : Matrix (Fin N) (Fin N) ℝ} {v : Fin N → ℝ} (h : (L * M) *ᵥ v = 0) : M *ᵥ v = 0 := by
  have h2 := congrArg (fun w => L⁻¹ *ᵥ w) h
  simp only [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hL,
    Matrix.one_mul, Matrix.mulVec_zero] at h2
  exact h2

lemma volMat_det_ne_zero {L P : Matrix (Fin N) (Fin N) ℝ} (hL : IsUnit L.det)
    (hP : IsOrthProj P) : (volMat (Lᵀ * L) P).det ≠ 0 := by
  rw [volMat_gram hP]
  refine det_gram_add_ne_zero _ _ fun v h1 h2 => ?_
  have hPv : P *ᵥ v = 0 := mulVec_eq_zero_of_mul hL h1
  rw [← mulVec_add_compl P v, hPv, h2, add_zero]

lemma volSq_ne_zero {L P : Matrix (Fin N) (Fin N) ℝ} (hL : IsUnit L.det) (hP : IsOrthProj P) :
    volSq (Lᵀ * L) P ≠ 0 := volMat_det_ne_zero hL hP

lemma volSq_one {P : Matrix (Fin N) (Fin N) ℝ} (hP : IsOrthProj P) : volSq 1 P = 1 := by
  rw [volSq, volMat, Matrix.mul_one, hP.idem, add_sub_cancel, Matrix.det_one]

lemma volMat_transpose {H P : Matrix (Fin N) (Fin N) ℝ} (hH : Hᵀ = H) (hP : IsOrthProj P) :
    (volMat H P)ᵀ = volMat H P := by
  rw [volMat, transpose_add, transpose_mul, transpose_mul, hP.symm, hH, hP.compl_symm,
    Matrix.mul_assoc]

/-! ### The image of a plane under an invertible matrix -/

/-- The orthogonal projection onto `ρ (range P)`: `ρ P W⁻¹ P ρᵀ` with `W = P ρᵀ ρ P + (1 - P)`. -/
noncomputable def push (ρ P : Matrix (Fin N) (Fin N) ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  ρ * P * (volMat (ρᵀ * ρ) P)⁻¹ * P * ρᵀ

/-- the right factor of `push ρ P = ρ P X` -/
noncomputable def pushX (ρ P : Matrix (Fin N) (Fin N) ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  (volMat (ρᵀ * ρ) P)⁻¹ * P * ρᵀ

lemma push_eq (ρ P : Matrix (Fin N) (Fin N) ℝ) : push ρ P = ρ * P * pushX ρ P := by
  simp only [push, pushX, Matrix.mul_assoc]

section push

variable {ρ P : Matrix (Fin N) (Fin N) ℝ} (hρ : IsUnit ρ.det) (hP : IsOrthProj P)
include hρ hP

lemma isUnit_volMat : IsUnit (volMat (ρᵀ * ρ) P).det :=
  isUnit_iff_ne_zero.2 (volMat_det_ne_zero hρ hP)

/-- `W⁻¹ (P ρᵀ ρ P) = P` -/
lemma inv_volMat_mul : (volMat (ρᵀ * ρ) P)⁻¹ * (P * (ρᵀ * (ρ * P))) = P := by
  have hWP : volMat (ρᵀ * ρ) P * P = P * (ρᵀ * (ρ * P)) := by
    rw [volMat, Matrix.add_mul, hP.compl_mul, add_zero]
    simp only [Matrix.mul_assoc, hP.idem]
  rw [← hWP, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (isUnit_volMat hρ hP), Matrix.one_mul]

lemma push_mul_self : push ρ P * (ρ * P) = ρ * P := by
  have h := inv_volMat_mul hρ hP
  simp only [push, Matrix.mul_assoc] at h ⊢
  rw [h, hP.idem]

omit hρ in
lemma push_transpose : (push ρ P)ᵀ = push ρ P := by
  have hW : (volMat (ρᵀ * ρ) P)ᵀ = volMat (ρᵀ * ρ) P :=
    volMat_transpose (by rw [transpose_mul, transpose_transpose]) hP
  simp only [push, transpose_mul, transpose_transpose, hP.symm, transpose_nonsing_inv, hW,
    Matrix.mul_assoc]

lemma push_idem : push ρ P * push ρ P = push ρ P := by
  rw [show push ρ P * push ρ P = push ρ P * (ρ * P) * pushX ρ P by
    rw [Matrix.mul_assoc, ← push_eq], push_mul_self hρ hP, ← push_eq]

lemma isOrthProj_push : IsOrthProj (push ρ P) := ⟨push_transpose hP, push_idem hρ hP⟩

lemma trace_push : (push ρ P).trace = P.trace := by
  have h := inv_volMat_mul hρ hP
  rw [push, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.trace_mul_comm,
    Matrix.mul_assoc, Matrix.mul_assoc, Matrix.trace_mul_comm]
  simp only [Matrix.mul_assoc] at h ⊢
  rw [h]

end push

/-- uniqueness: an orthogonal projection fixing `ρ (range P)` with range in it is `push ρ P` -/
lemma eq_push_of {ρ P Q : Matrix (Fin N) (Fin N) ℝ} (hρ : IsUnit ρ.det) (hP : IsOrthProj P)
    (hQ : IsOrthProj Q) (h1 : Q * (ρ * P) = ρ * P) (h2 : ∃ Y, Q = ρ * P * Y) : Q = push ρ P := by
  obtain ⟨Y, rfl⟩ := h2
  have hR := isOrthProj_push hρ hP
  have hQR : ρ * P * Y * push ρ P = push ρ P := by
    rw [push_eq ρ P, ← Matrix.mul_assoc, h1]
  have hRQ : push ρ P * (ρ * P * Y) = ρ * P * Y := by
    rw [← Matrix.mul_assoc, push_mul_self hρ hP]
  calc ρ * P * Y = (push ρ P * (ρ * P * Y))ᵀ := by rw [hRQ, hQ.symm]
    _ = ρ * P * Y * push ρ P := by rw [transpose_mul, hR.symm, hQ.symm]
    _ = push ρ P := hQR

lemma push_one {P : Matrix (Fin N) (Fin N) ℝ} (hP : IsOrthProj P) : push 1 P = P :=
  (eq_push_of (by simp) hP hP (by rw [Matrix.one_mul, hP.idem])
    ⟨1, by rw [Matrix.one_mul, Matrix.mul_one]⟩).symm

lemma push_mul {ρ₁ ρ₂ P : Matrix (Fin N) (Fin N) ℝ} (h₁ : IsUnit ρ₁.det) (h₂ : IsUnit ρ₂.det)
    (hP : IsOrthProj P) : push (ρ₁ * ρ₂) P = push ρ₁ (push ρ₂ P) := by
  have h12 : IsUnit (ρ₁ * ρ₂).det := by rw [Matrix.det_mul]; exact h₁.mul h₂
  have hQ₂ := isOrthProj_push h₂ hP
  refine (eq_push_of h12 hP (isOrthProj_push h₁ hQ₂) ?_ ?_).symm
  · have e : ρ₁ * ρ₂ * P = ρ₁ * push ρ₂ P * (ρ₂ * P) := by
      rw [Matrix.mul_assoc ρ₁ (push ρ₂ P), push_mul_self h₂ hP, Matrix.mul_assoc]
    rw [e, ← Matrix.mul_assoc, push_mul_self h₁ hQ₂]
  · refine ⟨pushX ρ₂ P * pushX ρ₁ (push ρ₂ P), ?_⟩
    rw [push_eq ρ₁, push_eq ρ₂]
    simp only [Matrix.mul_assoc]

/-! ### Change of volumes under a linear map -/

section conj

variable {ρ P : Matrix (Fin N) (Fin N) ℝ} (hρ : IsUnit ρ.det) (hP : IsOrthProj P)
include hρ hP

private lemma push_mul_conjA :
    push ρ P * (ρ * P + (1 - push ρ P) * ρ * (1 - P)) = ρ * P := by
  have hQ := isOrthProj_push hρ hP
  rw [Matrix.mul_add, push_mul_self hρ hP, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    hQ.mul_compl, Matrix.zero_mul, Matrix.zero_mul, add_zero]

private lemma compl_push_mul_conjA :
    (1 - push ρ P) * (ρ * P + (1 - push ρ P) * ρ * (1 - P)) = (1 - push ρ P) * ρ * (1 - P) := by
  have hQ := isOrthProj_push hρ hP
  have hDρP : (1 - push ρ P) * (ρ * P) = 0 := by
    rw [Matrix.sub_mul, Matrix.one_mul, push_mul_self hρ hP, sub_self]
  rw [Matrix.mul_add, hDρP, zero_add, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hQ.compl_idem]

/-- the change of frame in `volSq_conj` is nonsingular -/
lemma det_conjA_ne_zero : (ρ * P + (1 - push ρ P) * ρ * (1 - P)).det ≠ 0 := by
  intro h0
  obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
  have h1 : (ρ * P) *ᵥ v = 0 := by
    rw [← push_mul_conjA hρ hP, ← Matrix.mulVec_mulVec, hv, Matrix.mulVec_zero]
  have hPv : P *ᵥ v = 0 := mulVec_eq_zero_of_mul hρ h1
  have hCv : (1 - P) *ᵥ v = v := by rw [Matrix.sub_mulVec, Matrix.one_mulVec, hPv, sub_zero]
  have h2 : ((1 - push ρ P) * ρ) *ᵥ v = 0 := by
    have h := congrArg ((1 - push ρ P) *ᵥ ·) hv
    simp only [Matrix.mulVec_mulVec, compl_push_mul_conjA hρ hP, Matrix.mulVec_zero] at h
    rwa [← Matrix.mulVec_mulVec, hCv] at h
  have h4 : (ρ * (1 - P * pushX ρ P * ρ)) *ᵥ v = 0 := by
    rw [Matrix.sub_mul, Matrix.one_mul, push_eq] at h2
    rw [Matrix.mul_sub, Matrix.mul_one]
    simpa only [Matrix.mul_assoc] using h2
  have h5 := mulVec_eq_zero_of_mul hρ h4
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero] at h5
  have h6 : P *ᵥ v = v := by
    conv_lhs => rw [h5]
    rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hP.idem, ← h5]
  exact hv0 (h6.symm.trans hPv)

/-- **Change of volumes.**  For an invertible `ρ` and an orthogonal projection `P`, with
`Q = push ρ P` the projection onto `ρ (range P)`, the squared volume of `range P` for the form
`ρᵀ X ρ` is a multiple, independent of `X`, of the squared volume of `range Q` for `X`. -/
theorem volSq_conj (X : Matrix (Fin N) (Fin N) ℝ) :
    volSq (ρᵀ * X * ρ) P * (P + (1 - P) * (ρᵀ * (1 - push ρ P) * ρ) * (1 - P)).det =
      (ρ * P + (1 - push ρ P) * ρ * (1 - P)).det ^ 2 * volSq X (push ρ P) := by
  have hQ := isOrthProj_push hρ hP
  have hQA := push_mul_conjA hρ hP
  have hDA := compl_push_mul_conjA hρ hP
  have hPC := hP.mul_compl
  have hCP := hP.compl_mul
  have hCC := hP.compl_idem
  have hCs := hP.compl_symm
  have hPs := hP.symm
  have hPP := hP.idem
  have hDD := hQ.compl_idem
  have hDs := hQ.compl_symm
  have hQs := hQ.symm
  unfold volSq volMat
  generalize ρ * P + (1 - push ρ P) * ρ * (1 - P) = A at hQA hDA ⊢
  generalize 1 - push ρ P = D at hQA hDA hDD hDs ⊢
  generalize push ρ P = Q at hQA hDA hDD hDs hQs ⊢
  generalize 1 - P = C at hPC hCP hCC hCs hDA ⊢
  have hPC' : ∀ M : Matrix (Fin N) (Fin N) ℝ, P * (C * M) = 0 := fun M => by
    rw [← Matrix.mul_assoc, hPC, Matrix.zero_mul]
  have hCC' : ∀ M : Matrix (Fin N) (Fin N) ℝ, C * (C * M) = C * M := fun M => by
    rw [← Matrix.mul_assoc, hCC]
  have h1 : ∀ M : Matrix (Fin N) (Fin N) ℝ, Aᵀ * (Q * M) = P * (ρᵀ * M) := fun M => by
    have e : Aᵀ * Q = P * ρᵀ := by
      calc Aᵀ * Q = (Q * A)ᵀ := by rw [transpose_mul, hQs]
        _ = P * ρᵀ := by rw [hQA, transpose_mul, hPs]
    rw [← Matrix.mul_assoc, e, Matrix.mul_assoc]
  have h2 : Aᵀ * (D * A) = C * (ρᵀ * (D * (ρ * C))) := by
    calc Aᵀ * (D * A) = (D * A)ᵀ * (D * A) := by
          rw [transpose_mul, hDs, Matrix.mul_assoc, ← Matrix.mul_assoc D D A, hDD]
      _ = (D * ρ * C)ᵀ * (D * ρ * C) := by rw [hDA]
      _ = C * (ρᵀ * (D * (ρ * C))) := by
          rw [transpose_mul, transpose_mul, hCs, hDs]
          simp only [Matrix.mul_assoc]
          rw [← Matrix.mul_assoc D D, hDD]
  have key : Aᵀ * (Q * X * Q + D) * A =
      (P * (ρᵀ * X * ρ) * P + C) * (P + C * (ρᵀ * D * ρ) * C) := by
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc, h1, hQA, h2, hPC', hCC', hPP,
      hCP, Matrix.mul_zero, add_zero, zero_add]
  have hdet := congrArg Matrix.det key
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose] at hdet
  rw [← hdet]
  ring

/-- **Ratios of volumes are invariant.**  The logarithmic ratio of the volumes of `range P` for
`ρᵀ X₁ ρ` and `ρᵀ X₂ ρ` equals that of `range (push ρ P)` for `X₁` and `X₂`. -/
theorem log_volSq_conj_sub {X₁ X₂ : Matrix (Fin N) (Fin N) ℝ}
    (h₁ : volSq X₁ (push ρ P) ≠ 0) (h₂ : volSq X₂ (push ρ P) ≠ 0) :
    Real.log (volSq (ρᵀ * X₁ * ρ) P) - Real.log (volSq (ρᵀ * X₂ * ρ) P) =
      Real.log (volSq X₁ (push ρ P)) - Real.log (volSq X₂ (push ρ P)) := by
  have e₁ := volSq_conj hρ hP X₁
  have e₂ := volSq_conj hρ hP X₂
  set D := (P + (1 - P) * (ρᵀ * (1 - push ρ P) * ρ) * (1 - P)).det
  set E := (ρ * P + (1 - push ρ P) * ρ * (1 - P)).det ^ 2
  have hE : E ≠ 0 := pow_ne_zero 2 (det_conjA_ne_zero hρ hP)
  have hEb₁ : E * volSq X₁ (push ρ P) ≠ 0 := mul_ne_zero hE h₁
  have hEb₂ : E * volSq X₂ (push ρ P) ≠ 0 := mul_ne_zero hE h₂
  rw [← e₁] at hEb₁
  rw [← e₂] at hEb₂
  have ha₁ := left_ne_zero_of_mul hEb₁
  have ha₂ := left_ne_zero_of_mul hEb₂
  have hD := right_ne_zero_of_mul hEb₁
  have l₁ := congrArg Real.log e₁
  have l₂ := congrArg Real.log e₂
  rw [Real.log_mul ha₁ hD, Real.log_mul hE h₁] at l₁
  rw [Real.log_mul ha₂ hD, Real.log_mul hE h₂] at l₂
  linarith

end conj

/-! ### Polarization -/

/-- symmetric matrices with the same quadratic form are equal -/
lemma eq_of_quad_eq {S T : Matrix (Fin N) (Fin N) ℝ} (hS : Sᵀ = S) (hT : Tᵀ = T)
    (h : ∀ a, a ⬝ᵥ (S *ᵥ a) = a ⬝ᵥ (T *ᵥ a)) : S = T := by
  have hq : ∀ a, a ⬝ᵥ ((S - T) *ᵥ a) = 0 := fun a => by
    rw [Matrix.sub_mulVec, dotProduct_sub, h, sub_self]
  have hD : (S - T)ᵀ = S - T := by rw [transpose_sub, hS, hT]
  have e1 : ∀ i j, Pi.single i (1 : ℝ) ⬝ᵥ ((S - T) *ᵥ Pi.single j 1) = (S - T) i j := by
    intro i j
    rw [Matrix.mulVec_single_one, single_one_dotProduct]
    rfl
  refine sub_eq_zero.1 (Matrix.ext fun i j => ?_)
  have e := hq (Pi.single i 1 + Pi.single j 1)
  rw [Matrix.mulVec_add, dotProduct_add, add_dotProduct, add_dotProduct, e1, e1, e1, e1] at e
  have hii := hq (Pi.single i 1)
  have hjj := hq (Pi.single j 1)
  rw [e1] at hii hjj
  have hji : (S - T) j i = (S - T) i j := by
    rw [← Matrix.transpose_apply (S - T) i j, hD]
  rw [Matrix.zero_apply]
  linarith

/-! ### The Grassmannian -/

/-- The orthogonal projections of trace `k`: the Grassmannian of `k`-planes in `ℝ^N`. -/
def grSet (N k : ℕ) : Set (Matrix (Fin N) (Fin N) ℝ) := {P | IsOrthProj P ∧ P.trace = k}

/-- The Grassmannian of `k`-planes in `ℝ^N` (each plane represented by its orthogonal
projection). -/
abbrev Gr (N k : ℕ) := ↥(grSet N k)

lemma abs_le_one_of_isOrthProj {P : Matrix (Fin N) (Fin N) ℝ} (hP : IsOrthProj P) (i j : Fin N) :
    |P i j| ≤ 1 := by
  have hsum : ∀ i, P i i = ∑ l, P i l ^ 2 := fun i => by
    have h := congrFun (congrFun hP.idem i) i
    rw [Matrix.mul_apply] at h
    rw [← h]
    refine Finset.sum_congr rfl fun l _ => ?_
    have hs : P l i = P i l := by rw [← Matrix.transpose_apply P i l, hP.symm]
    rw [hs, sq]
  have hle : ∀ i l, P i l ^ 2 ≤ P i i := fun i l => by
    rw [hsum i]
    exact Finset.single_le_sum (f := fun l => P i l ^ 2) (fun l _ => sq_nonneg _)
      (Finset.mem_univ l)
  have hii : P i i ≤ 1 := by
    have h1 := hle i i
    have h0 : 0 ≤ P i i := le_trans (sq_nonneg _) h1
    nlinarith
  have h2 := hle i j
  exact abs_le.2 ⟨by nlinarith, by nlinarith⟩

lemma isClosed_isOrthProj : IsClosed {P : Matrix (Fin N) (Fin N) ℝ | IsOrthProj P} := by
  have e : {P : Matrix (Fin N) (Fin N) ℝ | IsOrthProj P} =
      {P | Pᵀ = P} ∩ {P | P * P = P} := by
    ext P
    exact ⟨fun h => ⟨h.symm, h.idem⟩, fun h => ⟨h.1, h.2⟩⟩
  rw [e]
  exact (isClosed_eq continuous_id.matrix_transpose continuous_id).inter
    (isClosed_eq (continuous_id.matrix_mul continuous_id) continuous_id)

lemma isClosed_grSet (k : ℕ) : IsClosed (grSet N k) :=
  isClosed_isOrthProj.inter (isClosed_eq continuous_id.matrix_trace continuous_const)

lemma isCompact_box (c : ℝ) :
    IsCompact {M : Matrix (Fin N) (Fin N) ℝ | ∀ i j, |M i j| ≤ c} := by
  have e : {M : Matrix (Fin N) (Fin N) ℝ | ∀ i j, |M i j| ≤ c} =
      Set.pi Set.univ fun _ : Fin N => Set.pi Set.univ fun _ : Fin N => Set.Icc (-c) c := by
    ext M
    constructor
    · intro h i _ j _
      exact abs_le.1 (h i j)
    · intro h i j
      exact abs_le.2 (h i (Set.mem_univ _) j (Set.mem_univ _))
  rw [e]
  exact isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc

lemma isCompact_isOrthProj : IsCompact {P : Matrix (Fin N) (Fin N) ℝ | IsOrthProj P} :=
  (isCompact_box 1).of_isClosed_subset isClosed_isOrthProj fun _ hP =>
    abs_le_one_of_isOrthProj hP

lemma isCompact_grSet (k : ℕ) : IsCompact (grSet N k) :=
  isCompact_isOrthProj.of_isClosed_subset (isClosed_grSet k) fun _ hP => hP.1

instance (k : ℕ) : CompactSpace (Gr N k) := isCompact_iff_compactSpace.1 (isCompact_grSet k)

/-- the volume function is continuous -/
lemma continuous_volSq : Continuous fun q : Matrix (Fin N) (Fin N) ℝ × Matrix (Fin N) (Fin N) ℝ =>
    volSq q.1 q.2 :=
  (((continuous_snd.matrix_mul continuous_fst).matrix_mul continuous_snd).add
    (continuous_const.sub continuous_snd)).matrix_det

/-- the image of planes under an invertible matrix is continuous -/
lemma continuous_push {ρ : Matrix (Fin N) (Fin N) ℝ} (hρ : IsUnit ρ.det) (k : ℕ) :
    Continuous fun P : Gr N k => push ρ P.1 := by
  have hW : Continuous fun P : Gr N k => volMat (ρᵀ * ρ) P.1 :=
    ((continuous_subtypeVal.matrix_mul continuous_const).matrix_mul continuous_subtypeVal).add
      (continuous_const.sub continuous_subtypeVal)
  have hinv : Continuous fun P : Gr N k => (volMat (ρᵀ * ρ) P.1)⁻¹ := by
    refine continuous_iff_continuousAt.2 fun P => ?_
    refine ContinuousAt.comp (g := Inv.inv) ?_ hW.continuousAt
    refine continuousAt_matrix_inv _ ?_
    rw [Ring.inverse_eq_inv']
    exact continuousAt_inv₀ (volMat_det_ne_zero hρ P.2.1)
  exact ((((continuous_const.matrix_mul continuous_subtypeVal).matrix_mul hinv).matrix_mul
    continuous_subtypeVal).matrix_mul continuous_const)

/-- A bound for the volume distortion by matrices with entries in `[-3, 3]`. -/
theorem exists_volSq_bound (N : ℕ) : ∃ S : ℝ, 1 ≤ S ∧ ∀ M Q : Matrix (Fin N) (Fin N) ℝ,
    IsOrthProj Q → (∀ i j, |M i j| ≤ 3) → |volSq (Mᵀ * M) Q| ≤ S := by
  have hK : IsCompact ({M : Matrix (Fin N) (Fin N) ℝ | ∀ i j, |M i j| ≤ 3} ×ˢ
      {P : Matrix (Fin N) (Fin N) ℝ | IsOrthProj P}) :=
    (isCompact_box 3).prod isCompact_isOrthProj
  have hf : Continuous fun q : Matrix (Fin N) (Fin N) ℝ × Matrix (Fin N) (Fin N) ℝ =>
      volSq (q.1ᵀ * q.1) q.2 := by
    have h := continuous_volSq.comp ((continuous_fst.matrix_transpose.matrix_mul
      continuous_fst).prodMk continuous_snd (f := fun q : Matrix (Fin N) (Fin N) ℝ ×
        Matrix (Fin N) (Fin N) ℝ => q.1ᵀ * q.1))
    exact h
  have hg : Continuous fun q : Matrix (Fin N) (Fin N) ℝ × Matrix (Fin N) (Fin N) ℝ =>
      |volSq (q.1ᵀ * q.1) q.2| := continuous_abs.comp hf
  obtain ⟨C, hC⟩ := IsCompact.bddAbove_image hK hg.continuousOn
  refine ⟨max C 1, le_max_right _ _, fun M Q hQ hM => ?_⟩
  have hmem : (M, Q) ∈ {M : Matrix (Fin N) (Fin N) ℝ | ∀ i j, |M i j| ≤ 3} ×ˢ
      {P : Matrix (Fin N) (Fin N) ℝ | IsOrthProj P} := ⟨hM, hQ⟩
  have h1 := hC (Set.mem_image_of_mem _ hmem)
  exact h1.trans (le_max_left _ _)

/-- **Bounded distortion of volumes.**  If `‖L₁ a‖² ≤ 9 ‖L₀ a‖²` for all `a`, the volume of a
plane for the Gram matrix `L₁ᵀ L₁` is at most `S` times its volume for `L₀ᵀ L₀`, where `S` bounds
the volumes for `Mᵀ M`, `|M_ij| ≤ 3`. -/
theorem log_volSq_sub_le {S : ℝ}
    (hS : ∀ M Q : Matrix (Fin N) (Fin N) ℝ, IsOrthProj Q → (∀ i j, |M i j| ≤ 3) →
      |volSq (Mᵀ * M) Q| ≤ S)
    {L₀ L₁ P : Matrix (Fin N) (Fin N) ℝ} (h₀ : IsUnit L₀.det) (h₁ : IsUnit L₁.det)
    (hP : IsOrthProj P) (h : ∀ a, (L₁ *ᵥ a) ⬝ᵥ (L₁ *ᵥ a) ≤ 9 * ((L₀ *ᵥ a) ⬝ᵥ (L₀ *ᵥ a))) :
    Real.log (volSq (L₁ᵀ * L₁) P) - Real.log (volSq (L₀ᵀ * L₀) P) ≤ Real.log S := by
  set M := L₁ * L₀⁻¹ with hMdef
  have hML : M * L₀ = L₁ := by
    rw [hMdef, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ h₀, Matrix.mul_one]
  have hM : IsUnit M.det := by
    rw [hMdef, Matrix.det_mul]
    exact h₁.mul (Matrix.isUnit_nonsing_inv_det _ h₀)
  have hQ := isOrthProj_push h₀ hP
  have e1 : L₁ᵀ * L₁ = L₀ᵀ * (Mᵀ * M) * L₀ := by
    rw [← hML, transpose_mul]
    simp only [Matrix.mul_assoc]
  have e2 : L₀ᵀ * L₀ = L₀ᵀ * 1 * L₀ := by rw [Matrix.mul_one]
  have hne : volSq (Mᵀ * M) (push L₀ P) ≠ 0 := volSq_ne_zero hM hQ
  have h1 : volSq 1 (push L₀ P) ≠ 0 := by rw [volSq_one hQ]; exact one_ne_zero
  rw [e1, e2, log_volSq_conj_sub h₀ hP hne h1, volSq_one hQ, Real.log_one, sub_zero,
    ← Real.log_abs]
  refine Real.log_le_log (abs_pos.2 hne) (hS M _ hQ fun i j => ?_)
  have hcol : M *ᵥ Pi.single j 1 = L₁ *ᵥ (L₀⁻¹ *ᵥ Pi.single j 1) := by
    rw [Matrix.mulVec_mulVec]
  have hL0 : L₀ *ᵥ (L₀⁻¹ *ᵥ Pi.single j 1) = Pi.single j 1 := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ h₀, Matrix.one_mulVec]
  have hb := h (L₀⁻¹ *ᵥ Pi.single j 1)
  rw [← hcol, hL0, single_one_dotProduct, Pi.single_eq_same] at hb
  have hentry : (M *ᵥ Pi.single j (1 : ℝ)) i = M i j := by
    rw [Matrix.mulVec_single_one]
    rfl
  have hsq : M i j * M i j ≤ (M *ᵥ Pi.single j 1) ⬝ᵥ (M *ᵥ Pi.single j 1) := by
    rw [← hentry]
    exact Finset.single_le_sum (f := fun l => (M *ᵥ Pi.single j (1 : ℝ)) l *
      (M *ᵥ Pi.single j (1 : ℝ)) l) (fun l _ => mul_self_nonneg _) (Finset.mem_univ i)
  exact abs_le.2 ⟨by nlinarith, by nlinarith⟩

/-! ### Topological lemmas -/

/-- A properly discontinuous action on `T` gives a properly discontinuous diagonal action on
`T × Y`. -/
theorem properlyDiscontinuousSMul_prod {Γ T Y : Type*} [Group Γ] [TopologicalSpace T]
    [TopologicalSpace Y] [MulAction Γ T] [MulAction Γ Y] [ProperlyDiscontinuousSMul Γ T] :
    ProperlyDiscontinuousSMul Γ (T × Y) where
  finite_disjoint_inter_image {K L} hK hL := by
    refine (ProperlyDiscontinuousSMul.finite_disjoint_inter_image (Γ := Γ)
      (hK.image continuous_fst) (hL.image continuous_fst)).subset fun γ hγ => ?_
    obtain ⟨z, ⟨w, hw, rfl⟩, hzL⟩ := hγ
    exact ⟨γ • w.1, ⟨w.1, ⟨w, hw, rfl⟩, rfl⟩, ⟨γ • w, hzL, rfl⟩⟩

instance (N : ℕ) : SecondCountableTopology (Matrix (Fin N) (Fin N) ℝ) :=
  inferInstanceAs (SecondCountableTopology (Fin N → Fin N → ℝ))

/-! ### The Cartan decomposition of `u_s` -/

/-- `u_s = r_α a_τ r_{α - π/2}` with `τ = arsinh (s/2)`; for `|s| ≤ 2`, `e^{2|τ|} ≤ 9`. -/
theorem uSL_eq_kak (s : ℝ) : ∃ α τ : ℝ,
    SL2.uSL s = SL2.rSL α * SL2.aSL τ * SL2.rSL (α - Real.pi / 2) ∧
      (|s| ≤ 2 → Real.exp (2 * |τ|) ≤ 9) := by
  set τ := Real.arsinh (s / 2)
  set x := Real.exp (-τ)
  set y := Real.exp τ
  have hx : 0 < x := Real.exp_pos _
  have hy : 0 < y := Real.exp_pos _
  have hxy : x * y = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have hs : y - x = s := by
    have h := Real.sinh_arsinh (s / 2)
    rw [Real.sinh_eq] at h
    change (y - x) / 2 = s / 2 at h
    linarith
  set r := Real.sqrt (1 + x ^ 2)
  have hr : r ^ 2 = 1 + x ^ 2 := Real.sq_sqrt (by positivity)
  have hr0 : 0 < r := Real.sqrt_pos.2 (by positivity)
  refine ⟨Real.arctan x, τ, ?_, fun habs => ?_⟩
  · apply Subtype.ext
    change SL2.u s = SL2.r (Real.arctan x) * SL2.a τ * SL2.r (Real.arctan x - Real.pi / 2)
    have hc : Real.cos (Real.arctan x) = 1 / r := by rw [Real.cos_arctan]
    have hsn : Real.sin (Real.arctan x) = x / r := by rw [Real.sin_arctan]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [SL2.u, SL2.r, SL2.a, Matrix.mul_apply, Fin.sum_univ_two, Real.cos_sub_pi_div_two,
        Real.sin_sub_pi_div_two, hc, hsn]
    all_goals rw [show Real.exp τ = y from rfl, show Real.exp (-τ) = x from rfl]
    all_goals field_simp
    · linear_combination hr - hxy
    · linear_combination s * hr - (1 + x ^ 2) * hs + x * hxy
    · linear_combination -x * hxy
    · linear_combination hr - hxy
  · obtain ⟨hs1, hs2⟩ := abs_le.1 habs
    have hy3 : y ≤ 3 := by nlinarith
    have hx3 : x ≤ 3 := by nlinarith
    rcases le_total 0 τ with h | h
    · rw [abs_of_nonneg h, two_mul, Real.exp_add]
      change y * y ≤ 9
      nlinarith
    · rw [abs_of_nonpos h, two_mul, Real.exp_add]
      change x * x ≤ 9
      nlinarith

end FlatGr

/-! ## The flat bundle over the stratum -/

namespace Thm18

open Dynamics Moduli FlatGr MeasureTheory

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type*} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}

/-- **The covering-space inputs of the flat bundle** (both (G): covering theory and the
properness of the intrinsic immersion; not dynamical).  They are needed for the quotient
`(M̃ × Gr_k) / Γ` to be Hausdorff and for the heights pulled back to it to have compact
sublevel sets. -/
structure FlatInputs [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)}
    (G : Cover (g := g) (κ := κ) μ) : Prop where
  /-- (G) The deck group acts properly discontinuously on the marked cover: `M̃` is "a connected
  marked covering with globally defined period rows, for example a universal cover. … Deck
  matrices form a countable system" (tex 2184–2187).  Not an input at the top level:
  it holds for every `Cover` (`Thm18.Sat8.properDisc`, from `chart` and `dev_local`). -/
  properDisc : ProperlyDiscontinuousSMul G.Γ G.Mt
  /-- (G) `M̃ → M` is proper modulo deck transformations: every compact subset of `M` is covered
  by the deck translates of a compact subset of `M̃`.  "The intrinsic immersion is
  proper [EMM15, Definitions 1.1–1.2]" (tex 1006–1007), and `M̃ / Γ` is a finite cover of the
  intrinsic branch (tex 986–988: "the corresponding finite cover"). -/
  proper : ∀ K : Set (unitAreaLocus A), IsCompact K →
    ∃ L : Set G.Mt, IsCompact L ∧ ∀ p : G.Mt, G.pr p ∈ K → ∃ γ : G.Γ, γ • p ∈ L

namespace Cover

variable [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)}
  (G : Cover (g := g) (κ := κ) μ)

/-! ### Hodge norms in matrix form -/

/-- `L(p) = Ψ(p)⁻¹`, so that the Hodge Gram matrix is `L(p)ᵀ L(p)`. -/
noncomputable def hL (p : G.Mt) : Matrix (Fin G.V.N) (Fin G.V.N) ℝ := (G.hframe p)⁻¹

lemma isUnit_hL (p : G.Mt) : IsUnit (G.hL p).det :=
  Matrix.isUnit_nonsing_inv_det _ (G.isUnit_det_hframe p)

lemma hodgeG_eq (p : G.Mt) : G.hodgeG p = (G.hL p)ᵀ * G.hL p := by
  have hF := G.isUnit_det_hframe p
  calc G.hodgeG p = ((G.hframe p)⁻¹)ᵀ * (G.hframe p)ᵀ * G.hodgeG p *
        (G.hframe p * (G.hframe p)⁻¹) := by
        rw [← transpose_mul, Matrix.mul_nonsing_inv _ hF, transpose_one, Matrix.one_mul,
          Matrix.mul_one]
    _ = ((G.hframe p)⁻¹)ᵀ * ((G.hframe p)ᵀ * G.hodgeG p * G.hframe p) * (G.hframe p)⁻¹ := by
        simp only [Matrix.mul_assoc]
    _ = (G.hL p)ᵀ * G.hL p := by rw [G.hframe_orth, Matrix.mul_one]; rfl

lemma hodgeG_symm (p : G.Mt) : (G.hodgeG p)ᵀ = G.hodgeG p := by
  rw [G.hodgeG_eq, transpose_mul, transpose_transpose]

lemma quad_incl (H : Matrix (Fin G.V.N) (Fin G.V.N) ℝ) (a : Fin G.V.N → ℝ) :
    G.V.quad H (G.V.incl a) = a ⬝ᵥ (H *ᵥ a) := by
  rw [VModel.quad, G.V.absP_incl]

lemma quad_hodge (p : G.Mt) (a : Fin G.V.N → ℝ) :
    G.V.quad (G.hodgeG p) (G.V.incl a) = (G.hL p *ᵥ a) ⬝ᵥ (G.hL p *ᵥ a) := by
  rw [quad_incl, G.hodgeG_eq, dot_mulVec_gram]

lemma volSq_hodge_ne_zero {k : ℕ} (p : G.Mt) (P : Gr G.V.N k) :
    volSq (G.hodgeG p) P.1 ≠ 0 := by
  rw [G.hodgeG_eq]
  exact volSq_ne_zero (G.isUnit_hL p) P.2.1

lemma isUnit_ρabs (γ : G.Γ) : IsUnit (G.ρabs γ).det :=
  Matrix.isUnit_det_of_right_inverse (B := G.ρabs γ⁻¹)
    (by rw [← G.ρabs_mul, mul_inv_cancel, G.ρabs_one])

/-- The Hodge Gram matrices of deck-related points are related by the deck matrix. -/
lemma hodgeG_deck (γ : G.Γ) (p : G.Mt) :
    G.hodgeG p = (G.ρabs γ)ᵀ * G.hodgeG (γ • p) * G.ρabs γ := by
  refine eq_of_quad_eq (G.hodgeG_symm p) (by
    rw [transpose_mul, transpose_mul, transpose_transpose, G.hodgeG_symm, Matrix.mul_assoc])
    fun a => ?_
  have h := G.hodge_deck γ p (G.V.incl a)
  rw [quad_incl, VModel.quad, G.absP_ρ, G.V.absP_incl] at h
  rw [← h]
  conv_rhs => rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    Matrix.vecMul_transpose]

/-- Rotations are Hodge isometries (Gram matrix form). -/
lemma hodgeG_rot (θ : ℝ) (p : G.Mt) : G.hodgeG (SL2.rSL θ • p) = G.hodgeG p := by
  refine eq_of_quad_eq (G.hodgeG_symm _) (G.hodgeG_symm p) fun a => ?_
  have h := G.hodge_rot θ p (G.V.incl a)
  rwa [quad_incl, quad_incl] at h

lemma hL_forni (t : ℝ) (p : G.Mt) (a : Fin G.V.N → ℝ) :
    (G.hL (SL2.aSL t • p) *ᵥ a) ⬝ᵥ (G.hL (SL2.aSL t • p) *ᵥ a) ≤
      Real.exp (2 * |t|) * ((G.hL p *ᵥ a) ⬝ᵥ (G.hL p *ᵥ a)) := by
  have h := G.forni t p (G.V.incl a)
  rwa [quad_hodge, quad_hodge] at h

/-! ### The deck action on planes -/

/-- The deck group acts on `k`-planes of the absolute part through the deck matrices. -/
noncomputable instance instMulActionGr (k : ℕ) : MulAction G.Γ (Gr G.V.N k) where
  smul γ P := ⟨push (G.ρabs γ) P.1, isOrthProj_push (G.isUnit_ρabs γ) P.2.1,
    by rw [trace_push (G.isUnit_ρabs γ) P.2.1, P.2.2]⟩
  one_smul P := Subtype.ext (by
    change push (G.ρabs 1) P.1 = P.1
    rw [G.ρabs_one, push_one P.2.1])
  mul_smul γ γ' P := Subtype.ext (by
    change push (G.ρabs (γ * γ')) P.1 = push (G.ρabs γ) (push (G.ρabs γ') P.1)
    rw [G.ρabs_mul, push_mul (G.isUnit_ρabs γ) (G.isUnit_ρabs γ') P.2.1])

lemma smul_gr_val {k : ℕ} (γ : G.Γ) (P : Gr G.V.N k) : (γ • P).1 = push (G.ρabs γ) P.1 := rfl

instance instContinuousConstSMulGr (k : ℕ) : ContinuousConstSMul G.Γ (Gr G.V.N k) :=
  ⟨fun γ => (continuous_push (G.isUnit_ρabs γ) k).subtype_mk _⟩

instance instContinuousConstSMulMt : ContinuousConstSMul G.Γ G.Mt := ⟨G.deck_cont⟩

instance instContinuousSMulMt : ContinuousSMul SL(2, ℝ) G.Mt := ⟨G.act_cont⟩

instance : LocallyCompactSpace G.Mt := G.locallyCompactSpace_Mt

/-! ### The cocycle on representatives -/

/-- `c(h, (p, P)) = log vol_{H(h p)} P − log vol_{H(p)} P` (the plane `P` does not move in flat
coordinates; `volSq` is the squared volume, hence the factor `1/2`). -/
noncomputable def cT (k : ℕ) (h : SL(2, ℝ)) (z : G.Mt × Gr G.V.N k) : ℝ :=
  (Real.log (volSq (G.hodgeG (h • z.1)) z.2.1) - Real.log (volSq (G.hodgeG z.1) z.2.1)) / 2

/-- the cocycle is invariant under deck transformations -/
lemma cT_smul (k : ℕ) (h : SL(2, ℝ)) (γ : G.Γ) (z : G.Mt × Gr G.V.N k) :
    G.cT k h (γ • z) = G.cT k h z := by
  obtain ⟨p, P⟩ := z
  have e := log_volSq_conj_sub (G.isUnit_ρabs γ) P.2.1 (X₁ := G.hodgeG (γ • h • p))
    (X₂ := G.hodgeG (γ • p)) (G.volSq_hodge_ne_zero _ (γ • P)) (G.volSq_hodge_ne_zero _ (γ • P))
  rw [← G.hodgeG_deck, ← G.hodgeG_deck] at e
  change (Real.log (volSq (G.hodgeG (h • γ • p)) (γ • P).1) -
      Real.log (volSq (G.hodgeG (γ • p)) (γ • P).1)) / 2 =
    (Real.log (volSq (G.hodgeG (h • p)) P.1) - Real.log (volSq (G.hodgeG p) P.1)) / 2
  rw [← G.deck_comm, smul_gr_val, e]

lemma cT_mul (k : ℕ) (h h' : SL(2, ℝ)) (z : G.Mt × Gr G.V.N k) :
    G.cT k (h * h') z = G.cT k h (h' • z.1, z.2) + G.cT k h' z := by
  simp only [cT, mul_smul]
  ring

lemma continuous_cT_comp (k : ℕ) {Y : Type*} [TopologicalSpace Y] {φ : Y → SL(2, ℝ)}
    (hφ : Continuous φ) {w : Y → G.Mt × Gr G.V.N k} (hw : Continuous w) :
    Continuous fun y => G.cT k (φ y) (w y) := by
  have hP : Continuous fun y => (w y).2.1 := continuous_subtypeVal.comp (continuous_snd.comp hw)
  have hv : ∀ f : Y → G.Mt, Continuous f →
      Continuous fun y => Real.log (volSq (G.hodgeG (f y)) (w y).2.1) := fun f hf => by
    have hH : Continuous fun y => G.hodgeG (f y) := G.hodgeG_cont.comp hf
    have h1 : Continuous fun y => volSq (G.hodgeG (f y)) (w y).2.1 :=
      (((hP.matrix_mul hH).matrix_mul hP).add (continuous_const.sub hP)).matrix_det
    exact h1.log fun y => G.volSq_hodge_ne_zero (f y) (w y).2
  have hs : Continuous fun y => φ y • (w y).1 := hφ.smul (continuous_fst.comp hw)
  exact ((hv _ hs).sub (hv _ (continuous_fst.comp hw))).div_const 2

lemma cT_rSL (k : ℕ) (θ : ℝ) (z : G.Mt × Gr G.V.N k) : G.cT k (SL2.rSL θ) z = 0 := by
  simp only [cT, G.hodgeG_rot, sub_self, zero_div]

/-- a bound for the volume distortion by matrices with entries in `[-3, 3]` -/
noncomputable def Sc : ℝ := (exists_volSq_bound G.V.N).choose

lemma one_le_Sc : 1 ≤ G.Sc := (exists_volSq_bound G.V.N).choose_spec.1

lemma Sc_spec : ∀ M Q : Matrix (Fin G.V.N) (Fin G.V.N) ℝ, IsOrthProj Q →
    (∀ i j, |M i j| ≤ 3) → |volSq (Mᵀ * M) Q| ≤ G.Sc :=
  (exists_volSq_bound G.V.N).choose_spec.2

/-- the cocycle is bounded where the Hodge norms at `p` and `h p` are comparable -/
lemma abs_cT_le (k : ℕ) (h : SL(2, ℝ)) (p : G.Mt) (P : Gr G.V.N k)
    (h₁ : ∀ a, (G.hL (h • p) *ᵥ a) ⬝ᵥ (G.hL (h • p) *ᵥ a) ≤ 9 * ((G.hL p *ᵥ a) ⬝ᵥ (G.hL p *ᵥ a)))
    (h₂ : ∀ a, (G.hL p *ᵥ a) ⬝ᵥ (G.hL p *ᵥ a) ≤ 9 * ((G.hL (h • p) *ᵥ a) ⬝ᵥ (G.hL (h • p) *ᵥ a))) :
    |G.cT k h (p, P)| ≤ Real.log G.Sc := by
  have e1 := log_volSq_sub_le G.Sc_spec (G.isUnit_hL p) (G.isUnit_hL (h • p)) P.2.1 h₁
  have e2 := log_volSq_sub_le G.Sc_spec (G.isUnit_hL (h • p)) (G.isUnit_hL p) P.2.1 h₂
  rw [← G.hodgeG_eq, ← G.hodgeG_eq] at e1 e2
  have hS : 0 ≤ Real.log G.Sc := Real.log_nonneg G.one_le_Sc
  change |(Real.log (volSq (G.hodgeG (h • p)) P.1) - Real.log (volSq (G.hodgeG p) P.1)) / 2| ≤ _
  rw [abs_le]
  constructor <;> linarith

/-- the cocycle along `a_t`, `e^{2|t|} ≤ 9`, is bounded (by [Fo02], field `forni`) -/
lemma abs_cT_aSL_le (k : ℕ) {t : ℝ} (ht : Real.exp (2 * |t|) ≤ 9) (z : G.Mt × Gr G.V.N k) :
    |G.cT k (SL2.aSL t) z| ≤ Real.log G.Sc := by
  obtain ⟨p, P⟩ := z
  refine G.abs_cT_le k _ p P (fun a => ?_) (fun a => ?_)
  · exact (G.hL_forni t p a).trans (mul_le_mul_of_nonneg_right ht (dot_self_nonneg' _))
  · have h := G.hL_forni (-t) (SL2.aSL t • p) a
    rw [← mul_smul, SL2.aSL_mul, neg_add_cancel, SL2.aSL_zero, one_smul, abs_neg] at h
    exact h.trans (mul_le_mul_of_nonneg_right ht (dot_self_nonneg' _))

/-! ### The flat bundle of planes -/

variable {G : Cover (g := g) (κ := κ) μ}

/-- **The flat bundle of `k`-planes** of the absolute part `𝒱_a` over the marked cover modulo
deck transformations: `(M̃ × Gr_k(𝒱_a)) / Γ`, `γ · (p, P) = (γ p, ρ_abs(γ) P)`. -/
noncomputable def FlatBundle (_I : FlatInputs G) (k : ℕ) : Type :=
  Quotient (MulAction.orbitRel G.Γ (G.Mt × Gr G.V.N k))

namespace FlatBundle

variable (I : FlatInputs G) (k : ℕ)

instance : TopologicalSpace (FlatBundle I k) :=
  inferInstanceAs (TopologicalSpace (Quotient (MulAction.orbitRel G.Γ (G.Mt × Gr G.V.N k))))

/-- the class of a pair (point of the marked cover, plane) -/
noncomputable def mk : G.Mt × Gr G.V.N k → FlatBundle I k := Quotient.mk _

lemma isOpenQuotientMap_mk : IsOpenQuotientMap (mk I k) :=
  MulAction.isOpenQuotientMap_quotientMk

lemma continuous_mk : Continuous (mk I k) := (isOpenQuotientMap_mk I k).continuous

lemma mk_smul (γ : G.Γ) (z : G.Mt × Gr G.V.N k) : mk I k (γ • z) = mk I k z :=
  Quotient.sound ⟨γ, rfl⟩

lemma mk_surjective : Function.Surjective (mk I k) := Quotient.mk_surjective

instance : T2Space (FlatBundle I k) := by
  have := I.properDisc
  have : ProperlyDiscontinuousSMul G.Γ (G.Mt × Gr G.V.N k) := properlyDiscontinuousSMul_prod
  exact t2Space_of_properlyDiscontinuousSMul_of_t2Space

instance : SecondCountableTopology (FlatBundle I k) :=
  ContinuousConstSMul.secondCountableTopology

instance : LocallyCompactSpace (FlatBundle I k) := (isOpenQuotientMap_mk I k).locallyCompactSpace

/-- the flat bundle is metrizable (locally compact, Hausdorff, second countable) -/
noncomputable instance instMetricSpace : MetricSpace (FlatBundle I k) :=
  TopologicalSpace.metrizableSpaceMetric _

instance : MeasurableSpace (FlatBundle I k) := borel _

instance : BorelSpace (FlatBundle I k) := ⟨rfl⟩

/-! #### The action of `SL(2, ℝ)`: planes do not move in flat coordinates -/

/-- `h · [p, P] = [h p, P]` -/
noncomputable instance : MulAction SL(2, ℝ) (FlatBundle I k) where
  smul h := Quotient.map' (fun z : G.Mt × Gr G.V.N k => (h • z.1, z.2)) fun a b hab => by
    obtain ⟨γ, hγ⟩ := hab
    refine ⟨γ, ?_⟩
    rw [← hγ]
    change (γ • h • b.1, γ • b.2) = (h • (γ • b.1), γ • b.2)
    rw [G.deck_comm]
  one_smul := by
    rintro ⟨z⟩
    change mk I k ((1 : SL(2, ℝ)) • z.1, z.2) = mk I k z
    rw [one_smul]
  mul_smul h h' := by
    rintro ⟨z⟩
    change mk I k ((h * h') • z.1, z.2) = mk I k (h • h' • z.1, z.2)
    rw [mul_smul]

lemma smul_mk (h : SL(2, ℝ)) (z : G.Mt × Gr G.V.N k) :
    h • mk I k z = mk I k (h • z.1, z.2) := rfl

instance : ContinuousSMul SL(2, ℝ) (FlatBundle I k) := by
  refine ⟨?_⟩
  have hq := (IsOpenQuotientMap.id (X := SL(2, ℝ))).prodMap (isOpenQuotientMap_mk I k)
  rw [← hq.continuous_comp_iff]
  exact (continuous_mk I k).comp ((G.act_cont.comp (continuous_fst.prodMk
    (continuous_fst.comp continuous_snd))).prodMk (continuous_snd.comp continuous_snd))

/-! #### The projection to `M` -/

/-- the projection `[p, P] ↦ pr p ∈ M` -/
noncomputable def proj : FlatBundle I k → unitAreaLocus A :=
  Quotient.lift (fun z : G.Mt × Gr G.V.N k => G.pr z.1) fun a b hab => by
    obtain ⟨γ, hγ⟩ := hab
    rw [← hγ]
    exact G.pr_deck γ b.1

lemma proj_mk (z : G.Mt × Gr G.V.N k) : proj I k (mk I k z) = G.pr z.1 := rfl

lemma continuous_proj : Continuous (proj I k) :=
  G.pr_cont.comp continuous_fst |>.quotient_lift _

lemma proj_smul (h : SL(2, ℝ)) (z : FlatBundle I k) : proj I k (h • z) = h • proj I k z := by
  obtain ⟨z, rfl⟩ := mk_surjective I k z
  exact G.pr_smul h z.1

lemma proj_mem_support (z : FlatBundle I k) : proj I k z ∈ μ.support := by
  obtain ⟨z, rfl⟩ := mk_surjective I k z
  exact G.pr_mem z.1

/-- **Properness of the projection**: preimages of compact sets are compact.  In particular the
fibres are compact. -/
theorem isCompact_preimage_proj {K : Set (unitAreaLocus A)} (hK : IsCompact K) :
    IsCompact (proj I k ⁻¹' K) := by
  obtain ⟨L, hL, hLK⟩ := I.proper K hK
  have hc : IsCompact (mk I k '' (L ×ˢ Set.univ)) :=
    (hL.prod isCompact_univ).image (continuous_mk I k)
  refine hc.of_isClosed_subset (hK.isClosed.preimage (continuous_proj I k)) fun z hz => ?_
  obtain ⟨z, rfl⟩ := mk_surjective I k z
  obtain ⟨γ, hγ⟩ := hLK z.1 hz
  exact ⟨γ • z, ⟨hγ, Set.mem_univ _⟩, mk_smul I k γ z⟩

/-! #### The cocycle -/

/-- **The cocycle** `c(h, [p, P]) = log vol_{H(h p)} P − log vol_{H(p)} P` on the flat bundle
(well defined by deck invariance of the Hodge norm). -/
noncomputable def c (h : SL(2, ℝ)) : FlatBundle I k → ℝ :=
  Quotient.lift (G.cT k h) fun a b hab => by
    obtain ⟨γ, hγ⟩ := hab
    rw [← hγ]
    exact G.cT_smul k h γ b

lemma c_mk (h : SL(2, ℝ)) (z : G.Mt × Gr G.V.N k) : c I k h (mk I k z) = G.cT k h z := rfl

lemma c_mul (h h' : SL(2, ℝ)) (z : FlatBundle I k) :
    c I k (h * h') z = c I k h (h' • z) + c I k h' z := by
  obtain ⟨z, rfl⟩ := mk_surjective I k z
  exact G.cT_mul k h h' z

lemma continuous_c (h : SL(2, ℝ)) : Continuous (c I k h) :=
  (G.continuous_cT_comp k continuous_const continuous_id).quotient_lift _

lemma continuous_c_u : Continuous fun q : ℝ × FlatBundle I k => c I k (SL2.uSL q.1) q.2 := by
  have hq := (IsOpenQuotientMap.id (X := ℝ)).prodMap (isOpenQuotientMap_mk I k)
  rw [← hq.continuous_comp_iff]
  exact G.continuous_cT_comp k (SL2.continuous_uSL.comp continuous_fst) continuous_snd

lemma c_rSL (θ : ℝ) (z : FlatBundle I k) : c I k (SL2.rSL θ) z = 0 := by
  obtain ⟨z, rfl⟩ := mk_surjective I k z
  exact G.cT_rSL k θ z

lemma abs_c_aSL_le {t : ℝ} (ht : Real.exp (2 * |t|) ≤ 9) (z : FlatBundle I k) :
    |c I k (SL2.aSL t) z| ≤ Real.log G.Sc := by
  obtain ⟨z, rfl⟩ := mk_surjective I k z
  exact G.abs_cT_aSL_le k ht z

private lemma exp_two_le_nine : Real.exp 2 ≤ 9 := by
  have h1 := Real.exp_one_lt_d9
  have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
  nlinarith [Real.exp_pos 1]

lemma abs_c_aSL_one_le (z : FlatBundle I k) : |c I k (SL2.aSL 1) z| ≤ Real.log G.Sc :=
  abs_c_aSL_le I k (by rw [abs_one, mul_one]; exact exp_two_le_nine) z

/-- the cocycle is bounded on `u_s`, `|s| ≤ 2` (Cartan decomposition, rotation invariance and
the bound of [Fo02]) -/
lemma abs_c_uSL_le {s : ℝ} (hs : s ∈ Set.Icc (-2 : ℝ) 2) (z : FlatBundle I k) :
    |c I k (SL2.uSL s) z| ≤ Real.log G.Sc := by
  obtain ⟨α, τ, hu, hτ⟩ := uSL_eq_kak s
  rw [hu, c_mul, c_mul, c_rSL, c_rSL, zero_add, add_zero]
  exact abs_c_aSL_le I k (hτ (abs_le.2 hs)) _

/-! #### Heights -/

/-- Regularized heights on `M` pull back to regularized heights on the flat bundle (the
compactness of sublevel sets uses the properness of the projection). -/
theorem isRegularHeight_comp {Nset : Set (unitAreaLocus A)} {F : unitAreaLocus A → ℝ≥0∞}
    (hF : IsRegularHeight Nset F) :
    IsRegularHeight (proj I k ⁻¹' Nset) fun z => F (proj I k z) where
  lsc := hF.lsc.comp (continuous_proj I k)
  one_le z := hF.one_le _
  rot θ z := by rw [proj_smul]; exact hF.rot θ _
  eq_top_iff z := hF.eq_top_iff _
  compact_sublevel ℓ hℓ := ⟨isCompact_preimage_proj I k (hF.compact_sublevel ℓ hℓ).1,
    (hF.compact_sublevel ℓ hℓ).2.preimage (proj I k)⟩
  contraction := by
    obtain ⟨b, hb, hc⟩ := hF.contraction
    refine ⟨b, hb, fun c hc0 hc1 => ?_⟩
    obtain ⟨t₀, ht₀, h⟩ := hc c hc0 hc1
    refine ⟨t₀, ht₀, fun z hz t ht => ?_⟩
    have h' := h (proj I k z) hz t ht
    simpa only [circleAvg, proj_smul] using h'
  distortion := by
    obtain ⟨σ, h1, h2, h3⟩ := hF.distortion
    exact ⟨σ, h1, h2, h3.mono fun h hh z => by rw [proj_smul]; exact hh _⟩

/-! #### The growth setup -/

/-- **The `GrowthSetup` on the flat bundle of `k`-planes**, from the marked cover, its
covering-space inputs `I`, and a family of regularized heights on `M` (Lemma 2.1). -/
noncomputable def growthSetup {ι : Type*} (Nset : ι → Set (unitAreaLocus A))
    (F : ι → unitAreaLocus A → ℝ≥0∞) (hF : ∀ a, IsRegularHeight (Nset a) (F a)) (a₀ : ι) :
    GrowthSetup (FlatBundle I k) ι where
  act_cont h := continuous_const_smul h
  act_cont_u := (SL2.continuous_uSL.comp continuous_fst).smul continuous_snd
  c := c I k
  c_mul := c_mul I k
  c_cont := continuous_c I k
  c_cont_u := continuous_c_u I k
  Cc := Real.log G.Sc
  c_bdd_u _ hs z := abs_c_uSL_le I k hs z
  c_bdd_a z := abs_c_aSL_one_le I k z
  f a z := F a (proj I k z)
  f_lsc a L := (isRegularHeight_comp I k (hF a)).lsc.isOpen_preimage L
  a₀ := a₀
  f_proper L hL := ((isRegularHeight_comp I k (hF a₀)).compact_sublevel L hL).1
  drift := drift_of_isRegularHeight fun a => isRegularHeight_comp I k (hF a)

end FlatBundle

end Cover

end Thm18

end RationalBilliards
