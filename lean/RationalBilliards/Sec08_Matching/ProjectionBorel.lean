/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec08_Matching.GraphOperator

/-!
# The projection `P_Y` as a Borel function of its data

Paper, tex 3084–3091: "use `Q` plus the orthogonal complement of `Q + (TD ∩ Y₂^⊥)` inside
`Y₂^⊥`, in a fixed terminal chart.  The projection is uniformly bounded [...] it depends on `T`,
`D`, `y` and the fixed kernel data".

`pyM B M x₁ φ` is this projection as a matrix: `B` a frame of `Q`, `M` a frame of `TD ∩ Y₂^⊥`,
`x₁ ∈ TD` with `φ x₁ = 1`, `φ = Ω(·, Y₂)`:

* `measurable_pyM`: it is a Borel function of `(B, M, x₁, φ)`, so the partner can be chosen Borel.
-/

open MeasureTheory Set Filter Topology Matrix
open scoped ENNReal NNReal MatrixGroups

namespace RationalBilliards
namespace Sat15Com

open MixedCase Sat10Len

section Py

variable {d p k : ℕ}

/-- `(1 - Π_Q) M` -/
noncomputable def nyM (B : Matrix (Fin d) (Fin k) ℝ) (M : Matrix (Fin d) (Fin p) ℝ) :
    Matrix (Fin d) (Fin p) ℝ := (1 - pM B) * M

/-- **the projection `P_Y` of the paper as a matrix** (D; tex 3084–3091) -/
noncomputable def pyM (B : Matrix (Fin d) (Fin k) ℝ) (M : Matrix (Fin d) (Fin p) ℝ)
    (x₁ φ : Fin d → ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  (1 - M * (((nyM B M).transpose * nyM B M)⁻¹ * (nyM B M).transpose)) * (1 - vecMulVec x₁ φ)

variable {B : Matrix (Fin d) (Fin k) ℝ} {M : Matrix (Fin d) (Fin p) ℝ} {x₁ φ : Fin d → ℝ}

lemma one_sub_pM (y : Fin d → ℝ) : (1 - pM B) *ᵥ y = y - prR B y := by
  rw [sub_mulVec, one_mulVec, pM_mulVec]

lemma perp_pM (y : Fin d → ℝ) (c : Fin k → ℝ) : (B *ᵥ c) ⬝ᵥ (y - prR B y) = 0 := by
  rw [dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, (prR_split B y).2, zero_dotProduct]

lemma pM_symm (y w : Fin d → ℝ) : (y - prR B y) ⬝ᵥ w = y ⬝ᵥ (w - prR B w) := by
  obtain ⟨⟨c, hc⟩, -⟩ := prR_split B y
  obtain ⟨⟨e, he⟩, -⟩ := prR_split B w
  have h1 : (y - prR B y) ⬝ᵥ prR B w = 0 := by rw [he, dotProduct_comm]; exact perp_pM y e
  have h2 : prR B y ⬝ᵥ (w - prR B w) = 0 := by rw [hc]; exact perp_pM w c
  calc (y - prR B y) ⬝ᵥ w = (y - prR B y) ⬝ᵥ (w - prR B w) + (y - prR B y) ⬝ᵥ prR B w := by
        rw [← dotProduct_add, sub_add_cancel]
    _ = (y - prR B y) ⬝ᵥ (w - prR B w) + prR B y ⬝ᵥ (w - prR B w) := by rw [h1, h2]
    _ = _ := by rw [← add_dotProduct, sub_add_cancel]

/-- the rows of `Nᵀ` pair as `Mᵀ (1 - Π_Q)` -/
lemma nyM_dot (c : Fin p → ℝ) (w : Fin d → ℝ) :
    c ⬝ᵥ ((nyM B M).transpose *ᵥ w) = (M *ᵥ c) ⬝ᵥ (w - prR B w) := by
  rw [dotProduct_mulVec, vecMul_transpose, nyM, ← mulVec_mulVec, one_sub_pM, pM_symm]

lemma nyM_self (c : Fin p → ℝ) :
    (nyM B M).transpose *ᵥ (M *ᵥ c) = ((nyM B M).transpose * nyM B M) *ᵥ c := by
  refine eq_of_dot fun e => ?_
  rw [nyM_dot, ← mulVec_mulVec, dotProduct_mulVec e, vecMul_transpose, nyM, ← mulVec_mulVec,
    ← mulVec_mulVec, one_sub_pM, one_sub_pM, pM_symm]
  congr 1
  have h1 : prR B (M *ᵥ c - prR B (M *ᵥ c)) = 0 := by
    obtain ⟨⟨a, ha⟩, h⟩ := prR_split B (M *ᵥ c - prR B (M *ᵥ c))
    refine dotProduct_self_eq_zero.1 ?_
    have h2 : prR B (M *ᵥ c - prR B (M *ᵥ c)) ⬝ᵥ (M *ᵥ c - prR B (M *ᵥ c)) = 0 := by
      rw [ha]; exact perp_pM _ _
    have h3 : prR B (M *ᵥ c - prR B (M *ᵥ c)) ⬝ᵥ ((M *ᵥ c - prR B (M *ᵥ c)) -
        prR B (M *ᵥ c - prR B (M *ᵥ c))) = 0 := by
      nth_rewrite 1 [ha]; exact perp_pM _ _
    rw [dotProduct_sub, h2] at h3
    linarith
  rw [h1, sub_zero]

lemma nyM_fix (c : Fin k → ℝ) : (nyM B M).transpose *ᵥ (B *ᵥ c) = 0 := by
  refine eq_of_dot fun e => ?_
  obtain ⟨⟨a, ha⟩, -⟩ := prR_split B (B *ᵥ c)
  have h1 : B *ᵥ c - prR B (B *ᵥ c) = 0 := by
    refine dotProduct_self_eq_zero.1 ?_
    have : B *ᵥ c - prR B (B *ᵥ c) = B *ᵥ (c - a) := by rw [mulVec_sub, ← ha]
    nth_rewrite 1 [this]
    exact perp_pM _ _
  rw [nyM_dot, h1, dotProduct_zero, dotProduct_zero]

/-- the value of the projection -/
lemma pyM_apply (v : Fin d → ℝ) : ∃ c, pyM B M x₁ φ *ᵥ v = v - (φ ⬝ᵥ v) • x₁ - M *ᵥ c ∧
    c = ((nyM B M).transpose * nyM B M)⁻¹ *ᵥ
      ((nyM B M).transpose *ᵥ (v - (φ ⬝ᵥ v) • x₁)) := by
  refine ⟨_, ?_, rfl⟩
  have h1 : (1 - vecMulVec x₁ φ) *ᵥ v = v - (φ ⬝ᵥ v) • x₁ := by
    rw [sub_mulVec, one_mulVec, vecMulVec_mulVec]
    ext i; simp [mul_comm]
  rw [pyM, ← mulVec_mulVec, h1, sub_mulVec, one_mulVec, ← mulVec_mulVec, ← mulVec_mulVec]

/-- the data of the projection: `x₁, M` a frame of `TD`, `M` and `B` frames in `Y₂^⊥`, independent
-/
structure PyOK (B : Matrix (Fin d) (Fin k) ℝ) (M : Matrix (Fin d) (Fin p) ℝ) (x₁ φ : Fin d → ℝ) :
    Prop where
  one : φ ⬝ᵥ x₁ = 1
  hM : ∀ c, φ ⬝ᵥ (M *ᵥ c) = 0
  hB : ∀ c, φ ⬝ᵥ (B *ᵥ c) = 0
  inj : ∀ c e, M *ᵥ c = B *ᵥ e → c = 0

lemma PyOK.unit (H : PyOK B M x₁ φ) : IsUnit ((nyM B M).transpose * nyM B M).det := by
  rw [← Matrix.isUnit_iff_isUnit_det, ← Matrix.mulVec_injective_iff_isUnit]
  refine (injective_iff_map_eq_zero (Matrix.mulVecLin _)).2 fun c hc => ?_
  have h1 : ((nyM B M).transpose * nyM B M) *ᵥ c = 0 := hc
  have h2 : c ⬝ᵥ ((nyM B M).transpose *ᵥ (nyM B M *ᵥ c)) = 0 := by
    rw [mulVec_mulVec, h1, dotProduct_zero]
  rw [dotProduct_mulVec, vecMul_transpose] at h2
  have h3 := dotProduct_self_eq_zero.1 h2
  rw [nyM, ← mulVec_mulVec, one_sub_pM] at h3
  obtain ⟨⟨e, he⟩, -⟩ := prR_split B (M *ᵥ c)
  exact H.inj c e ((sub_eq_zero.1 h3).trans he)

lemma PyOK.im (H : PyOK B M x₁ φ) (v : Fin d → ℝ) : φ ⬝ᵥ (pyM B M x₁ φ *ᵥ v) = 0 := by
  obtain ⟨c, h, -⟩ := pyM_apply (B := B) (M := M) (x₁ := x₁) (φ := φ) v
  rw [h, dotProduct_sub, dotProduct_sub, dotProduct_smul, H.one, H.hM, smul_eq_mul]; ring

lemma PyOK.nt (H : PyOK B M x₁ φ) (v : Fin d → ℝ) :
    (nyM B M).transpose *ᵥ (pyM B M x₁ φ *ᵥ v) = 0 := by
  obtain ⟨c, h, hc⟩ := pyM_apply (B := B) (M := M) (x₁ := x₁) (φ := φ) v
  rw [h, mulVec_sub, nyM_self, hc, mulVec_mulVec, Matrix.mul_nonsing_inv _ H.unit, one_mulVec,
    sub_self]

lemma PyOK.eq_self (_ : PyOK B M x₁ φ) {z : Fin d → ℝ} (h1 : φ ⬝ᵥ z = 0)
    (h2 : (nyM B M).transpose *ᵥ z = 0) : pyM B M x₁ φ *ᵥ z = z := by
  obtain ⟨c, h, hc⟩ := pyM_apply (B := B) (M := M) (x₁ := x₁) (φ := φ) z
  rw [h1, zero_smul, sub_zero] at h hc
  rw [h, hc, h2, mulVec_zero, mulVec_zero, sub_zero]

theorem PyOK.proj (H : PyOK B M x₁ φ) (v : Fin d → ℝ) :
    pyM B M x₁ φ *ᵥ (pyM B M x₁ φ *ᵥ v) = pyM B M x₁ φ *ᵥ v := H.eq_self (H.im v) (H.nt v)

theorem PyOK.fix (H : PyOK B M x₁ φ) (c : Fin k → ℝ) : pyM B M x₁ φ *ᵥ (B *ᵥ c) = B *ᵥ c :=
  H.eq_self (H.hB c) (nyM_fix c)

lemma PyOK.zero (H : PyOK B M x₁ φ) (t : ℝ) (c : Fin p → ℝ) :
    pyM B M x₁ φ *ᵥ (t • x₁ + M *ᵥ c) = 0 := by
  obtain ⟨e, h, he⟩ := pyM_apply (B := B) (M := M) (x₁ := x₁) (φ := φ) (t • x₁ + M *ᵥ c)
  have h1 : φ ⬝ᵥ (t • x₁ + M *ᵥ c) = t := by
    rw [dotProduct_add, dotProduct_smul, H.one, H.hM, smul_eq_mul]; ring
  rw [h1, add_sub_cancel_left] at h he
  rw [nyM_self, mulVec_mulVec, Matrix.nonsing_inv_mul _ H.unit, one_mulVec] at he
  rw [h, he, sub_self]

theorem PyOK.ker (H : PyOK B M x₁ φ) (v : Fin d → ℝ) :
    pyM B M x₁ φ *ᵥ v = 0 ↔ ∃ (t : ℝ) (c : Fin p → ℝ), v = t • x₁ + M *ᵥ c := by
  constructor
  · intro h0
    obtain ⟨c, h, -⟩ := pyM_apply (B := B) (M := M) (x₁ := x₁) (φ := φ) v
    rw [h0] at h
    refine ⟨φ ⬝ᵥ v, c, ?_⟩
    have := sub_eq_zero.1 h.symm
    rw [← this]; abel
  · rintro ⟨t, c, rfl⟩; exact H.zero t c

/-- **the bound of the projection** (tex 3088: "uniformly bounded, by transversality") -/
theorem PyOK.le (H : PyOK B M x₁ φ) {c₀ : ℝ} (hc₀ : 0 ≤ c₀)
    (hang : ∀ c e, eucl (B *ᵥ e) ≤ c₀ * eucl (M *ᵥ c + B *ᵥ e)) {x₂ : Fin d → ℝ} {c₂ : Fin p → ℝ}
    (hx₂ : x₂ = x₁ + M *ᵥ c₂) (v : Fin d → ℝ) :
    eucl (pyM B M x₁ φ *ᵥ v) ≤ (1 + c₀) * eucl (v - (φ ⬝ᵥ v) • x₂) := by
  set w := v - (φ ⬝ᵥ v) • x₂ with hw
  have h2 : φ ⬝ᵥ x₂ = 1 := by rw [hx₂, dotProduct_add, H.one, H.hM, add_zero]
  have hφw : φ ⬝ᵥ w = 0 := by rw [hw, dotProduct_sub, dotProduct_smul, h2, smul_eq_mul]; ring
  have h3 : pyM B M x₁ φ *ᵥ v = pyM B M x₁ φ *ᵥ w := by
    have h4 := H.zero (φ ⬝ᵥ v) ((φ ⬝ᵥ v) • c₂)
    have h5 : (φ ⬝ᵥ v) • x₂ = (φ ⬝ᵥ v) • x₁ + M *ᵥ ((φ ⬝ᵥ v) • c₂) := by
      rw [hx₂, smul_add, mulVec_smul]
    rw [hw, mulVec_sub, h5, h4, sub_zero]
  rw [h3]
  obtain ⟨c, h, -⟩ := pyM_apply (B := B) (M := M) (x₁ := x₁) (φ := φ) w
  rw [hφw, zero_smul, sub_zero] at h
  set z := pyM B M x₁ φ *ᵥ w with hz
  obtain ⟨⟨e, he⟩, -⟩ := prR_split B z
  set u := z - prR B z with hu
  have h6 : ∀ e', (B *ᵥ e') ⬝ᵥ u = 0 := fun e' => perp_pM z e'
  have h7 : ∀ c', (M *ᵥ c') ⬝ᵥ u = 0 := fun c' => by
    rw [hu, ← nyM_dot, hz, H.nt, dotProduct_zero]
  have h8 : w = (M *ᵥ c + B *ᵥ e) + u := by
    rw [hu, ← he, h]; abel
  have h9 : (M *ᵥ c + B *ᵥ e) ⬝ᵥ u = 0 := by rw [add_dotProduct, h6, h7, add_zero]
  have h10 : eucl (M *ᵥ c + B *ᵥ e) ≤ eucl w := by
    conv_rhs => rw [h8]
    exact eucl_le_of_perp h9
  have h11 : eucl u ≤ eucl w := by
    conv_rhs => rw [h8, add_comm]
    exact eucl_le_of_perp (by rw [dotProduct_comm]; exact h9)
  have h12 : z = B *ᵥ e + u := by rw [hu, ← he]; abel
  calc eucl z ≤ eucl (B *ᵥ e) + eucl u := by rw [h12]; exact eucl_add_le _ _
    _ ≤ c₀ * eucl w + eucl w := add_le_add ((hang c e).trans
        (mul_le_mul_of_nonneg_left h10 hc₀)) h11
    _ = _ := by ring

/-- **the projection is a Borel function of its data** (tex 3089: "it depends on `T`, `D`, `y` and
the fixed kernel data") -/
theorem measurable_pyM {Z : Type*} [MeasurableSpace Z] {B : Z → Matrix (Fin d) (Fin k) ℝ}
    {M : Z → Matrix (Fin d) (Fin p) ℝ} {x₁ φ : Z → Fin d → ℝ} (hB : Measurable B)
    (hM : Measurable M) (hx : Measurable x₁) (hφ : Measurable φ) :
    Measurable fun z => pyM (B z) (M z) (x₁ z) (φ z) := by
  have h1 : Measurable fun z => nyM (B z) (M z) :=
    meas_mul (measurable_msub.comp (measurable_const.prodMk (measurable_pM.comp hB))) hM
  have h2 := measurable_mtr.comp h1
  have h3 := meas_mul hM (meas_mul (StageTestsV4.measurable_matrix_inv.comp (meas_mul h2 h1)) h2)
  have h4 : Measurable fun z => vecMulVec (x₁ z) (φ z) :=
    measurable_pi_iff.2 fun i => measurable_pi_iff.2 fun j =>
      ((measurable_pi_apply i).comp hx).mul ((measurable_pi_apply j).comp hφ)
  exact meas_mul (measurable_msub.comp (measurable_const.prodMk h3))
    (measurable_msub.comp (measurable_const.prodMk h4))

end Py

end Sat15Com
end RationalBilliards
