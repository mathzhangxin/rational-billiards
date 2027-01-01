/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec11_Relative.ExceptionalMasses

/-!
# Lemma 5.8, the relative row, on the stratum

Lemma 5.8 (tex 1930–2063) for the row used in Section 11.5 (tex 4745–4755),
`B₀ = π⁻¹(E_n + ℝ π y)`, read in `𝓑 = E_n ⊕ K`: `relPrefixTail_stratum`, the estimate (5.10). It is
the bound for the centres where the splitting is not contracted.
-/

open MeasureTheory Filter Topology Set Matrix
open scoped ENNReal NNReal MatrixGroups

namespace RationalBilliards

/-! ## 1. Linear algebra: the quotient norm by the symplectic pairing -/

namespace RelPrefix58

open Cor59Alg

section LinAlg

variable {d n : ℕ}

/-- moving a matrix across the dot product -/
lemma dot_mulVec_l {a b : ℕ} (M : Matrix (Fin a) (Fin b) ℝ) (c : Fin b → ℝ) (w : Fin a → ℝ) :
    (M *ᵥ c) ⬝ᵥ w = c ⬝ᵥ (Mᵀ *ᵥ w) := by
  rw [Matrix.mulVec_transpose, dotProduct_comm, Matrix.dotProduct_mulVec, dotProduct_comm]

lemma dot_mulVec_mulVec (A : Matrix (Fin d) (Fin n) ℝ) (x y : Fin n → ℝ) :
    (A *ᵥ x) ⬝ᵥ (A *ᵥ y) = x ⬝ᵥ ((Aᵀ * A) *ᵥ y) := by
  rw [dot_mulVec_l, Matrix.mulVec_mulVec]

/-- the Euclidean norm of the image under a matrix is bounded by the entrywise `ℓ¹` norm -/
lemma eucl_mulVec_le {a b : ℕ} (X : Matrix (Fin a) (Fin b) ℝ) (w : Fin b → ℝ) :
    eucl (X *ᵥ w) ≤ entrySum X * eucl w := by
  have hw : ∀ k, |w k| ≤ eucl w := fun k => by
    rw [eucl, ← Real.sqrt_sq_eq_abs]
    refine Real.sqrt_le_sqrt ?_
    simp only [dotProduct]
    have := Finset.single_le_sum (f := fun i => w i * w i) (fun i _ => mul_self_nonneg (w i))
      (Finset.mem_univ k)
    simpa [sq] using this
  have hrow : ∀ i, |(X *ᵥ w) i| ≤ (∑ k, |X i k|) * eucl w := fun i => by
    simp only [Matrix.mulVec, dotProduct]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun k _ => by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hw k) (abs_nonneg _)
  -- `eucl ≤ ℓ¹`
  have hl1 : ∀ v : Fin a → ℝ, eucl v ≤ ∑ i, |v i| := fun v => by
    rw [eucl]
    refine Real.sqrt_le_iff.2 ⟨Finset.sum_nonneg fun _ _ => abs_nonneg _, ?_⟩
    simp only [dotProduct]
    calc ∑ i, v i * v i = ∑ i, |v i| * |v i| := by
          refine Finset.sum_congr rfl fun i _ => ?_; rw [← abs_mul, abs_mul_self]
      _ ≤ (∑ i, |v i|) ^ 2 := by
          rw [sq, Finset.sum_mul]
          exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
            (Finset.single_le_sum (f := fun i => |v i|) (fun _ _ => abs_nonneg _)
              (Finset.mem_univ i)) (abs_nonneg _)
  calc eucl (X *ᵥ w) ≤ ∑ i, |(X *ᵥ w) i| := hl1 _
    _ ≤ ∑ i, (∑ k, |X i k|) * eucl w := Finset.sum_le_sum fun i _ => hrow i
    _ = entrySum X * eucl w := by rw [← Finset.sum_mul]; rfl

lemma dot_mulVec_r {a b : ℕ} (M : Matrix (Fin a) (Fin b) ℝ) (c : Fin a → ℝ) (w : Fin b → ℝ) :
    c ⬝ᵥ (M *ᵥ w) = (Mᵀ *ᵥ c) ⬝ᵥ w := by
  rw [dot_mulVec_l, Matrix.transpose_transpose]

lemma abs_dot_le (x y : Fin d → ℝ) : |x ⬝ᵥ y| ≤ eucl x * eucl y := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ x y
  rw [eucl, eucl, ← Real.sqrt_mul (dotProduct_self_nonneg' x), ← Real.sqrt_sq_eq_abs]
  refine Real.sqrt_le_sqrt ?_
  simpa only [dotProduct, sq] using h

lemma eucl_orth_mulVec {J : Matrix (Fin d) (Fin d) ℝ} (hJo : Jᵀ * J = 1) (v : Fin d → ℝ) :
    eucl (J *ᵥ v) = eucl v := by
  rw [eucl, eucl, dot_mulVec_mulVec, hJo, Matrix.one_mulVec]

/-- **the dual (quotient) quadratic form** `qf Γ b = bᵀ Γ⁻¹ b`: for the Gram matrix `Γ` of a frame
of a Lagrangian plane `L`, the squared quotient norm of the class whose symplectic pairing with the
frame is `b` -/
noncomputable def qf (Γ : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ) : ℝ := b ⬝ᵥ (Γ⁻¹ *ᵥ b)

lemma isUnit_gram {G : Matrix (Fin d) (Fin n) ℝ} (hG : 0 < gramDet G) : IsUnit (Gᵀ * G).det :=
  isUnit_iff_ne_zero.2 hG.ne'

lemma gram_symm (G : Matrix (Fin d) (Fin n) ℝ) : (Gᵀ * G)ᵀ = Gᵀ * G := by
  rw [Matrix.transpose_mul, Matrix.transpose_transpose]

lemma gram_inv_symm (G : Matrix (Fin d) (Fin n) ℝ) : ((Gᵀ * G)⁻¹)ᵀ = (Gᵀ * G)⁻¹ := by
  rw [Matrix.transpose_nonsing_inv, gram_symm]

/-- the representative `y = J G Γ⁻¹ b` -/
noncomputable def yv (J : Matrix (Fin d) (Fin d) ℝ) (G : Matrix (Fin d) (Fin n) ℝ)
    (b : Fin n → ℝ) : Fin d → ℝ :=
  J *ᵥ (G *ᵥ ((Gᵀ * G)⁻¹ *ᵥ b))

lemma yv_dot {J : Matrix (Fin d) (Fin d) ℝ} (hJo : Jᵀ * J = 1) {G : Matrix (Fin d) (Fin n) ℝ}
    (hG : 0 < gramDet G) (b v : Fin n → ℝ) : yv J G b ⬝ᵥ (J *ᵥ (G *ᵥ v)) = b ⬝ᵥ v := by
  rw [yv, dot_mulVec_mulVec, hJo, Matrix.one_mulVec, dot_mulVec_mulVec, dot_mulVec_l,
    gram_inv_symm, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_gram hG),
    Matrix.one_mulVec]

lemma yv_dot_self {J : Matrix (Fin d) (Fin d) ℝ} (hJo : Jᵀ * J = 1)
    {G : Matrix (Fin d) (Fin n) ℝ} (hG : 0 < gramDet G) (b : Fin n → ℝ) :
    yv J G b ⬝ᵥ yv J G b = qf (Gᵀ * G) b := by
  exact yv_dot hJo hG b ((Gᵀ * G)⁻¹ *ᵥ b)

lemma qf_nonneg {J : Matrix (Fin d) (Fin d) ℝ} (hJo : Jᵀ * J = 1)
    {G : Matrix (Fin d) (Fin n) ℝ} (hG : 0 < gramDet G) (b : Fin n → ℝ) :
    0 ≤ qf (Gᵀ * G) b := by
  rw [← yv_dot_self hJo hG]; exact dotProduct_self_nonneg' _

/-- **Cauchy–Schwarz for the pairing**: `b·v ≤ √(qf Γ b) |G v|` -/
lemma dot_le_sqrt_qf {J : Matrix (Fin d) (Fin d) ℝ} (hJo : Jᵀ * J = 1)
    {G : Matrix (Fin d) (Fin n) ℝ} (hG : 0 < gramDet G) (b v : Fin n → ℝ) :
    b ⬝ᵥ v ≤ Real.sqrt (qf (Gᵀ * G) b) * eucl (G *ᵥ v) := by
  rw [← yv_dot hJo hG, ← yv_dot_self hJo hG, ← eucl_orth_mulVec hJo (G *ᵥ v)]
  exact (le_abs_self _).trans (abs_dot_le _ _)

/-- **duality**: if the frame `G'` is shorter than `s` times `G` on every vector, the quotient
norm for `G` is at most `s` times the quotient norm for `G'` ("take the dual of the backward map
on `E_n`", tex 2035) -/
lemma sqrt_qf_le {J : Matrix (Fin d) (Fin d) ℝ} (hJo : Jᵀ * J = 1)
    {G G' : Matrix (Fin d) (Fin n) ℝ} (hG : 0 < gramDet G) (hG' : 0 < gramDet G') {s : ℝ}
    (hs : 0 ≤ s) (hGG : ∀ v, eucl (G' *ᵥ v) ≤ s * eucl (G *ᵥ v)) (b : Fin n → ℝ) :
    Real.sqrt (qf (Gᵀ * G) b) ≤ s * Real.sqrt (qf (G'ᵀ * G') b) := by
  set v₀ := (Gᵀ * G)⁻¹ *ᵥ b
  have h1 : b ⬝ᵥ v₀ = qf (Gᵀ * G) b := rfl
  have h2 : eucl (G *ᵥ v₀) = Real.sqrt (qf (Gᵀ * G) b) := by
    rw [eucl, dot_mulVec_mulVec]
    change √(v₀ ⬝ᵥ ((Gᵀ * G) *ᵥ ((Gᵀ * G)⁻¹ *ᵥ b))) = _
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_gram hG), Matrix.one_mulVec,
      dotProduct_comm]
    rfl
  have h3 := dot_le_sqrt_qf hJo hG' b v₀
  rw [h1] at h3
  have hq := qf_nonneg hJo hG b
  have hq' := Real.sqrt_nonneg (qf (G'ᵀ * G') b)
  rcases (Real.sqrt_nonneg (qf (Gᵀ * G) b)).eq_or_lt with h0 | h0
  · rw [← h0]; positivity
  · have h4 : qf (Gᵀ * G) b ≤ Real.sqrt (qf (G'ᵀ * G') b) * (s * Real.sqrt (qf (Gᵀ * G) b)) :=
      h3.trans (mul_le_mul_of_nonneg_left (h2 ▸ hGG v₀) hq')
    have h5 : Real.sqrt (qf (Gᵀ * G) b) * Real.sqrt (qf (Gᵀ * G) b) ≤
        (s * Real.sqrt (qf (G'ᵀ * G') b)) * Real.sqrt (qf (Gᵀ * G) b) := by
      rw [Real.mul_self_sqrt hq]; linarith
    exact le_of_mul_le_mul_right h5 h0

/-- the Lagrangian property of the column span of `G` for the form `J` -/
def IsLag (J : Matrix (Fin d) (Fin d) ℝ) (G : Matrix (Fin d) (Fin n) ℝ) : Prop :=
  ∀ α : Fin d → ℝ, (∀ u, α ⬝ᵥ (J *ᵥ (G *ᵥ u)) = 0) → ∃ u, α = G *ᵥ u

/-- **the residual is the representative `J G Γ⁻¹ b`** for a Lagrangian frame `G`, when the
symplectic pairing of `x` with the frame is `b` ("the quotient there is pairing with `E_n`, with
the dual Hodge norm; the exact sequence exists since `E_n` is Lagrangian in `B`", tex 1985–1987)
-/
lemma res_eq_yv {J : Matrix (Fin d) (Fin d) ℝ} (hJo : Jᵀ * J = 1)
    {G : Matrix (Fin d) (Fin n) ℝ} (hG : 0 < gramDet G) (hiso : Gᵀ * J * G = 0)
    (hlag : IsLag J G) {x : Fin d → ℝ} {b : Fin n → ℝ} (hx : Gᵀ *ᵥ (Jᵀ *ᵥ x) = b) :
    res G x = yv J G b := by
  obtain ⟨u₀, hu₀⟩ := hlag (x - yv J G b) fun u => by
    rw [sub_dotProduct, yv_dot hJo hG, dot_mulVec_r, dot_mulVec_r, hx, sub_self]
  have hxe : x = yv J G b + G *ᵥ u₀ := by rw [← hu₀]; abel
  have hc : coef G (yv J G b) = 0 := by
    rw [coef, yv, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    have e : (Gᵀ * G)⁻¹ * Gᵀ * J * G = (Gᵀ * G)⁻¹ * (Gᵀ * J * G) := by
      simp only [Matrix.mul_assoc]
    rw [e, hiso, Matrix.mul_zero, Matrix.zero_mulVec]
  rw [hxe, res_add hG, res, hc, Matrix.mulVec_zero, sub_zero]

lemma eucl_res_eq {J : Matrix (Fin d) (Fin d) ℝ} (hJo : Jᵀ * J = 1)
    {G : Matrix (Fin d) (Fin n) ℝ} (hG : 0 < gramDet G) (hiso : Gᵀ * J * G = 0)
    (hlag : IsLag J G) {x : Fin d → ℝ} {b : Fin n → ℝ} (hx : Gᵀ *ᵥ (Jᵀ *ᵥ x) = b) :
    eucl (res G x) = Real.sqrt (qf (Gᵀ * G) b) := by
  rw [res_eq_yv hJo hG hiso hlag hx, eucl, yv_dot_self hJo hG]

/-! ### Transport by a symplectic matrix -/

variable {J : Matrix (Fin d) (Fin d) ℝ}

lemma iso_transport {A : Matrix (Fin d) (Fin d) ℝ} (hA : Aᵀ * J * A = J)
    {P : Matrix (Fin d) (Fin n) ℝ} (hP : Pᵀ * J * P = 0) : (A * P)ᵀ * J * (A * P) = 0 := by
  rw [Matrix.transpose_mul]
  calc Pᵀ * Aᵀ * J * (A * P) = Pᵀ * (Aᵀ * J * A) * P := by simp only [Matrix.mul_assoc]
    _ = 0 := by rw [hA, hP]

lemma lag_transport {A : Matrix (Fin d) (Fin d) ℝ} (hA : Aᵀ * J * A = J) (hdet : IsUnit A.det)
    {P : Matrix (Fin d) (Fin n) ℝ} (hP : IsLag J P) : IsLag J (A * P) := by
  have hJA : (A⁻¹)ᵀ * J = J * A := by
    calc (A⁻¹)ᵀ * J = (A⁻¹)ᵀ * (Aᵀ * J * A) := by rw [hA]
      _ = (A * A⁻¹)ᵀ * J * A := by rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
      _ = J * A := by rw [Matrix.mul_nonsing_inv _ hdet, Matrix.transpose_one, Matrix.one_mul]
  intro α hα
  obtain ⟨u, hu⟩ := hP (A⁻¹ *ᵥ α) fun u => by
    rw [dot_mulVec_l, Matrix.mulVec_mulVec, hJA, ← Matrix.mulVec_mulVec]
    have h := hα u
    rwa [← Matrix.mulVec_mulVec] at h
  refine ⟨u, ?_⟩
  rw [← Matrix.mulVec_mulVec, ← hu, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet,
    Matrix.one_mulVec]

lemma pair_transport {A : Matrix (Fin d) (Fin d) ℝ} (hA : Aᵀ * J * A = J)
    (P : Matrix (Fin d) (Fin n) ℝ) (x : Fin d → ℝ) :
    (A * P)ᵀ *ᵥ (Jᵀ *ᵥ (A *ᵥ x)) = Pᵀ *ᵥ (Jᵀ *ᵥ x) := by
  have hT : Aᵀ * Jᵀ * A = Jᵀ := by
    have := congrArg Matrix.transpose hA
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose] at this
    rw [Matrix.mul_assoc]; exact this
  rw [Matrix.transpose_mul, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
  congr 1
  calc Pᵀ * Aᵀ * Jᵀ * A = Pᵀ * (Aᵀ * Jᵀ * A) := by simp only [Matrix.mul_assoc]
    _ = Pᵀ * Jᵀ := by rw [hT]

end LinAlg

end RelPrefix58

/-! ## 2. The pulled-back terminal splitting along a segment (Lemma 5.8, deterministic part) -/

namespace RelPrefix58

open Cor59Alg

section Seg

variable {d n r : ℕ}

lemma eucl_append_le {a c : ℕ} (x : Fin a → ℝ) (z : Fin c → ℝ) :
    eucl (Fin.append x z) ≤ eucl x + eucl z := by
  have e : Fin.append x z ⬝ᵥ Fin.append x z = x ⬝ᵥ x + z ⬝ᵥ z := by
    simp only [dotProduct, Fin.sum_univ_add, Fin.append_left, Fin.append_right]
  rw [eucl, e]
  refine Real.sqrt_le_iff.2 ⟨add_nonneg (eucl_nonneg x) (eucl_nonneg z), ?_⟩
  have hx : x ⬝ᵥ x = eucl x ^ 2 := (MixedCase.eucl_sq x).symm
  have hz : z ⬝ᵥ z = eucl z ^ 2 := (MixedCase.eucl_sq z).symm
  rw [hx, hz]
  nlinarith [eucl_nonneg x, eucl_nonneg z]

lemma eucl_sum_le' {ι : Type*} (s : Finset ι) (f : ι → Fin d → ℝ) :
    eucl (∑ i ∈ s, f i) ≤ ∑ i ∈ s, eucl (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [eucl]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (eucl_add_le _ _).trans (add_le_add le_rfl ih)

/-- **a backward orbit segment of the relative cocycle on `π⁻¹B`, read at its terminal point**:
the one-step absolute transports `As l` (symplectic for `J`, invertible, of norm at most `K`
together with their inverses: the Hodge bound for the unit step), the one-step shears `Cs l`, and
a frame `P` of a Lagrangian plane (the terminal `E_n`).  The transport over `m` steps is
`[[A_m, 0], [C_m, 1]]` with `A_m = As (m-1) ⋯ As 0`, `C_m = ∑_{l<m} Cs l A_l`. -/
structure SegData (d n r : ℕ) where
  J : Matrix (Fin d) (Fin d) ℝ
  As : ℕ → Matrix (Fin d) (Fin d) ℝ
  Cs : ℕ → Matrix (Fin r) (Fin d) ℝ
  P : Matrix (Fin d) (Fin n) ℝ
  hJo : Jᵀ * J = 1
  hsymp : ∀ l, (As l)ᵀ * J * As l = J
  hdet : ∀ l, IsUnit (As l).det
  hP : 0 < gramDet P
  hiso : Pᵀ * J * P = 0
  hlag : IsLag J P
  K : ℝ
  hK : 0 ≤ K
  hKf : ∀ l v, eucl (As l *ᵥ v) ≤ K * eucl v
  hKb : ∀ l v, eucl ((As l)⁻¹ *ᵥ v) ≤ K * eucl v

namespace SegData

variable (S : SegData d n r)

/-- the absolute transport over `m` steps -/
def Am (m : ℕ) : Matrix (Fin d) (Fin d) ℝ := segProd S.As 0 m

/-- the shear over `m` steps -/
def Cm (m : ℕ) : Matrix (Fin r) (Fin d) ℝ := ∑ l ∈ Finset.range m, S.Cs l * S.Am l

/-- the transported frame of the Lagrangian plane -/
def G (m : ℕ) : Matrix (Fin d) (Fin n) ℝ := S.Am m * S.P

/-- the terminal (Hodge-orthogonal) representative of the class with pairing `b` -/
noncomputable def x0 (b : Fin n → ℝ) : Fin d → ℝ := yv S.J S.P b

/-- the quotient norm, after `m` steps, of the class with pairing `b` -/
noncomputable def q (b : Fin n → ℝ) (m : ℕ) : ℝ := Real.sqrt (qf ((S.G m)ᵀ * S.G m) b)

/-- the coefficients of the orthogonal splitting after `m` steps -/
noncomputable def κ (b : Fin n → ℝ) (m : ℕ) : Fin n → ℝ := coef (S.G m) (S.Am m *ᵥ S.x0 b)

/-- the pull-back to the terminal point of the reference representative after `m` steps -/
noncomputable def u (b : Fin n → ℝ) (m : ℕ) : Fin d → ℝ := S.x0 b - S.P *ᵥ S.κ b m

lemma Am_zero : S.Am 0 = 1 := rfl

lemma Am_succ (m : ℕ) : S.Am (m + 1) = S.As m * S.Am m := by
  rw [Am, segProd_succ, zero_add]; rfl

lemma Am_symp (m : ℕ) : (S.Am m)ᵀ * S.J * S.Am m = S.J := by
  induction m with
  | zero => simp [Am_zero]
  | succ m ih =>
    rw [Am_succ, Matrix.transpose_mul]
    calc (S.Am m)ᵀ * (S.As m)ᵀ * S.J * (S.As m * S.Am m)
        = (S.Am m)ᵀ * ((S.As m)ᵀ * S.J * S.As m) * S.Am m := by simp only [Matrix.mul_assoc]
      _ = S.J := by rw [S.hsymp, ih]

lemma Am_det (m : ℕ) : IsUnit (S.Am m).det := by
  induction m with
  | zero => simp [Am_zero]
  | succ m ih => rw [Am_succ, Matrix.det_mul]; exact (S.hdet m).mul ih

lemma G_zero : S.G 0 = S.P := by rw [G, Am_zero, Matrix.one_mul]

lemma G_succ (m : ℕ) : S.G (m + 1) = S.As m * S.G m := by
  rw [G, G, Am_succ, Matrix.mul_assoc]

lemma G_pos (m : ℕ) : 0 < gramDet (S.G m) :=
  gramDet_mul_left_pos (S.Am_det m) ((gramDet_pos_iff _).1 S.hP)

lemma G_iso (m : ℕ) : (S.G m)ᵀ * S.J * S.G m = 0 := iso_transport (S.Am_symp m) S.hiso

lemma G_lag (m : ℕ) : IsLag S.J (S.G m) := lag_transport (S.Am_symp m) (S.Am_det m) S.hlag

lemma pair_x0 (b : Fin n → ℝ) : S.Pᵀ *ᵥ (S.Jᵀ *ᵥ S.x0 b) = b := by
  rw [x0, yv, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
    Matrix.mulVec_mulVec]
  have e : S.Pᵀ * S.Jᵀ * S.J * S.P * (S.Pᵀ * S.P)⁻¹ = 1 := by
    have : S.Pᵀ * S.Jᵀ * S.J * S.P = S.Pᵀ * (S.Jᵀ * S.J) * S.P := by
      simp only [Matrix.mul_assoc]
    rw [this, S.hJo, Matrix.mul_one, Matrix.mul_nonsing_inv _ (isUnit_gram S.hP)]
  rw [e, Matrix.one_mulVec]

lemma pair_m (b : Fin n → ℝ) (m : ℕ) :
    (S.G m)ᵀ *ᵥ (S.Jᵀ *ᵥ (S.Am m *ᵥ S.x0 b)) = b := by
  rw [G, pair_transport (S.Am_symp m), pair_x0]

lemma eucl_res_m (b : Fin n → ℝ) (m : ℕ) :
    eucl (res (S.G m) (S.Am m *ᵥ S.x0 b)) = S.q b m :=
  eucl_res_eq S.hJo (S.G_pos m) (S.G_iso m) (S.G_lag m) (S.pair_m b m)

lemma q_nonneg (b : Fin n → ℝ) (m : ℕ) : 0 ≤ S.q b m := Real.sqrt_nonneg _

lemma Am_u (b : Fin n → ℝ) (m : ℕ) :
    S.Am m *ᵥ S.u b m = res (S.G m) (S.Am m *ᵥ S.x0 b) := by
  rw [u, Matrix.mulVec_sub, Matrix.mulVec_mulVec]; rfl

lemma κ_zero (b : Fin n → ℝ) : S.κ b 0 = 0 := by
  rw [κ, Am_zero, Matrix.one_mulVec, G_zero, x0, coef, yv, Matrix.mulVec_mulVec,
    Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
  have e : (S.Pᵀ * S.P)⁻¹ * S.Pᵀ * S.J * S.P = (S.Pᵀ * S.P)⁻¹ * (S.Pᵀ * S.J * S.P) := by
    simp only [Matrix.mul_assoc]
  rw [e, S.hiso, Matrix.mul_zero, Matrix.zero_mulVec]

/-! the transported frame and the quotient norms under an upper bound `Bd` for the transport of
the plane (`hBd`) -/
section Bd

variable {Bd : ℕ → ℕ → ℝ} (hBd0 : ∀ m l, 0 ≤ Bd m l)
  (hBd : ∀ m l v, eucl (S.G (m + l) *ᵥ v) ≤ Bd m l * eucl (S.G m *ᵥ v))

include hBd0 hBd in
/-- duality: the quotient norms grow under forward transport at most by the bound for the
backward transport of the plane ("take the dual of the backward map on `E_n`") -/
lemma q_le (b : Fin n → ℝ) (m l : ℕ) : S.q b m ≤ Bd m l * S.q b (m + l) :=
  sqrt_qf_le S.hJo (S.G_pos m) (S.G_pos (m + l)) (hBd0 m l) (hBd m l) b

/-- one increment of the orthogonal splittings, read after one more step, is bounded by the
image of the orthogonal representative under one step -/
lemma incr_le (b : Fin n → ℝ) (m : ℕ) :
    eucl (S.G (m + 1) *ᵥ (S.κ b (m + 1) - S.κ b m)) ≤ S.K * S.q b m := by
  set w := S.Am (m + 1) *ᵥ S.u b m with hw
  have hres : res (S.G (m + 1)) w = res (S.G (m + 1)) (S.Am (m + 1) *ᵥ S.x0 b) := by
    have : w = S.Am (m + 1) *ᵥ S.x0 b + S.G (m + 1) *ᵥ (-S.κ b m) := by
      rw [hw, u, Matrix.mulVec_sub, Matrix.mulVec_neg, G, ← Matrix.mulVec_mulVec]
      abel
    rw [this, res_add (S.G_pos _)]
  have e : S.G (m + 1) *ᵥ (S.κ b (m + 1) - S.κ b m) = w - res (S.G (m + 1)) w := by
    rw [hres, res, hw, u]
    simp only [κ, G, Matrix.mulVec_sub, ← Matrix.mulVec_mulVec]
    abel
  rw [e]
  refine (eucl_sub_res_le (S.G_pos _) w).trans ?_
  rw [hw, Am_succ, ← Matrix.mulVec_mulVec, Am_u, ← S.eucl_res_m b m]
  exact S.hKf m _

end Bd

/-- the one-step shear norm -/
noncomputable def sc (t : ℕ) : ℝ := entrySum (S.Cs t)

lemma sc_nonneg (t : ℕ) : 0 ≤ S.sc t := entrySum_nonneg _

/-- **the increment bound `Δ_l`** at distance `l = i - m` from the start (tex 2017–2022: backward
norm on `B₀ = E_n ⊕ K` with the kernel sum, quotient norm, one step) -/
noncomputable def Dl (Bd : ℕ → ℕ → ℝ) (i m : ℕ) : ℝ :=
  S.K * Bd m (i - m) * (Bd (m + 1) (i - m - 1) + S.K * S.sc m +
    ∑ t ∈ Finset.range (i - m - 1), S.sc (m + 1 + t) * Bd (m + 1) t) +
  S.K * S.sc m * Bd (m + 1) (i - m - 1)

/-- the contribution of a bounded terminal correction of size `M` (the last choice `σ_*`) -/
noncomputable def Tm (Bd : ℕ → ℕ → ℝ) (M : ℝ) (i : ℕ) : ℝ :=
  M * Bd 0 i * (Bd 0 i + ∑ t ∈ Finset.range i, S.sc t * Bd 0 t + 1)

lemma Cm_zero : S.Cm 0 = 0 := by simp [Cm]

lemma Cm_succ (m : ℕ) : S.Cm (m + 1) = S.Cm m + S.Cs m * S.Am m := by
  rw [Cm, Finset.sum_range_succ]; rfl

lemma Cm_sub {m i : ℕ} (hmi : m ≤ i) :
    S.Cm i - S.Cm m = ∑ t ∈ Finset.range (i - m), S.Cs (m + t) * S.Am (m + t) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmi
  rw [Nat.add_sub_cancel_left, Cm, Cm, Finset.sum_range_add, add_sub_cancel_left]

lemma inv_As_G (m : ℕ) (v : Fin n → ℝ) : (S.As m)⁻¹ *ᵥ (S.G (m + 1) *ᵥ v) = S.G m *ᵥ v := by
  rw [G_succ, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul_cancel_left _ _ (S.hdet m)]

lemma inv_As_Am (m : ℕ) (v : Fin d → ℝ) :
    (S.As m)⁻¹ *ᵥ (S.Am (m + 1) *ᵥ v) = S.Am m *ᵥ v := by
  rw [Am_succ, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul_cancel_left _ _ (S.hdet m)]

lemma eucl_Cs_le (t : ℕ) (w : Fin d → ℝ) : eucl (S.Cs t *ᵥ w) ≤ S.sc t * eucl w :=
  eucl_mulVec_le _ _

/-- the shear of the terminal representative, telescoped along the reference splittings -/
lemma Cm_x0_eq (b : Fin n → ℝ) (i : ℕ) :
    S.Cm i *ᵥ S.x0 b = ∑ m ∈ Finset.range i, (S.Cs m *ᵥ (S.Am m *ᵥ S.u b (m + 1)) +
      (S.Cm i - S.Cm m) *ᵥ (S.P *ᵥ (S.κ b (m + 1) - S.κ b m))) := by
  have h1 : ∀ m, S.Cm (m + 1) *ᵥ S.u b (m + 1) - S.Cm m *ᵥ S.u b m =
      S.Cs m *ᵥ (S.Am m *ᵥ S.u b (m + 1)) - S.Cm m *ᵥ (S.P *ᵥ (S.κ b (m + 1) - S.κ b m)) := by
    intro m
    rw [Cm_succ, Matrix.add_mulVec, ← Matrix.mulVec_mulVec]
    simp only [u, Matrix.mulVec_sub]
    abel
  have h2 := Finset.sum_range_sub (fun m => S.Cm m *ᵥ S.u b m) i
  simp only [h1, Cm_zero, Matrix.zero_mulVec, sub_zero] at h2
  have h3 : ∑ m ∈ Finset.range i, S.Cm i *ᵥ (S.P *ᵥ (S.κ b (m + 1) - S.κ b m)) =
      S.Cm i *ᵥ (S.P *ᵥ S.κ b i) := by
    rw [← Matrix.mulVec_sum, ← Matrix.mulVec_sum, Finset.sum_range_sub (S.κ b) i, κ_zero,
      sub_zero]
  rw [Finset.sum_sub_distrib] at h2
  have hA : ∑ m ∈ Finset.range i, S.Cs m *ᵥ (S.Am m *ᵥ S.u b (m + 1)) = S.Cm i *ᵥ S.u b i +
      ∑ m ∈ Finset.range i, S.Cm m *ᵥ (S.P *ᵥ (S.κ b (m + 1) - S.κ b m)) := by
    rw [← h2]; abel
  simp only [Matrix.sub_mulVec, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [hA, h3, u, Matrix.mulVec_sub]
  abel

lemma Am_P (m : ℕ) (v : Fin n → ℝ) : S.Am m *ᵥ (S.P *ᵥ v) = S.G m *ᵥ v := by
  rw [Matrix.mulVec_mulVec]; rfl

section Bd2

variable {Bd : ℕ → ℕ → ℝ} (hBd0 : ∀ m l, 0 ≤ Bd m l)
  (hBd : ∀ m l v, eucl (S.G (m + l) *ᵥ v) ≤ Bd m l * eucl (S.G m *ᵥ v))

include hBd0 hBd in
/-- **one increment of the telescoping sum** (tex 2017–2022), at distance `i - m ≥ 1` -/
lemma incr_total_le (b : Fin n → ℝ) {m i : ℕ} (hmi : m < i) :
    eucl (S.G i *ᵥ (S.κ b (m + 1) - S.κ b m)) + eucl (S.Cs m *ᵥ (S.Am m *ᵥ S.u b (m + 1))) +
      eucl ((S.Cm i - S.Cm m) *ᵥ (S.P *ᵥ (S.κ b (m + 1) - S.κ b m))) ≤
      S.Dl Bd i m * S.q b i := by
  obtain ⟨t, rfl⟩ : ∃ t, i = m + 1 + t := ⟨i - m - 1, by omega⟩
  have hl : m + 1 + t - m = t + 1 := by omega
  have hl1 : m + 1 + t - m - 1 = t := by omega
  set δ := S.κ b (m + 1) - S.κ b m
  have hinc := S.incr_le b m
  have hK := S.hK
  have hqm : S.q b m ≤ Bd m (t + 1) * S.q b (m + 1 + t) := by
    have := S.q_le hBd0 hBd b m (t + 1)
    rwa [show m + (t + 1) = m + 1 + t by omega] at this
  have hqm1 : S.q b (m + 1) ≤ Bd (m + 1) t * S.q b (m + 1 + t) := S.q_le hBd0 hBd b (m + 1) t
  have hqi := S.q_nonneg b (m + 1 + t)
  have hBmt := hBd0 m (t + 1)
  have hBm1 := hBd0 (m + 1) t
  -- (1) the plane component
  have e1 : eucl (S.G (m + 1 + t) *ᵥ δ) ≤ Bd (m + 1) t * (S.K * S.q b m) :=
    (hBd (m + 1) t δ).trans (mul_le_mul_of_nonneg_left hinc hBm1)
  -- (2) the one-step shear of the next reference representative
  have e2 : eucl (S.Cs m *ᵥ (S.Am m *ᵥ S.u b (m + 1))) ≤ S.sc m * (S.K * S.q b (m + 1)) := by
    refine (S.eucl_Cs_le m _).trans (mul_le_mul_of_nonneg_left ?_ (S.sc_nonneg m))
    rw [← S.inv_As_Am m, Am_u, ← S.eucl_res_m b (m + 1)]
    exact S.hKb m _
  -- (3) the kernel sum of the increment
  have e3 : eucl ((S.Cm (m + 1 + t) - S.Cm m) *ᵥ (S.P *ᵥ δ)) ≤
      (S.K * S.sc m + ∑ t' ∈ Finset.range t, S.sc (m + 1 + t') * Bd (m + 1) t') *
        eucl (S.G (m + 1) *ᵥ δ) := by
    rw [S.Cm_sub (by omega), hl, Matrix.sum_mulVec, Finset.sum_range_succ']
    refine (eucl_add_le _ _).trans ?_
    rw [add_mul, add_comm (S.K * S.sc m * _)]
    refine add_le_add ((eucl_sum_le' _ _).trans ?_) ?_
    · rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun t' _ => ?_
      rw [← Matrix.mulVec_mulVec, Am_P, show m + (t' + 1) = m + 1 + t' by omega]
      refine (S.eucl_Cs_le _ _).trans ?_
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (hBd (m + 1) t' δ) (S.sc_nonneg _)
    · rw [add_zero, ← Matrix.mulVec_mulVec, Am_P]
      refine (S.eucl_Cs_le _ _).trans ?_
      rw [← S.inv_As_G m δ, mul_comm S.K, mul_assoc]
      exact mul_le_mul_of_nonneg_left (S.hKb m _) (S.sc_nonneg _)
  have hsum0 : 0 ≤ ∑ t' ∈ Finset.range t, S.sc (m + 1 + t') * Bd (m + 1) t' :=
    Finset.sum_nonneg fun t' _ => mul_nonneg (S.sc_nonneg _) (hBd0 _ _)
  have e3' : eucl ((S.Cm (m + 1 + t) - S.Cm m) *ᵥ (S.P *ᵥ δ)) ≤
      (S.K * S.sc m + ∑ t' ∈ Finset.range t, S.sc (m + 1 + t') * Bd (m + 1) t') *
        (S.K * S.q b m) :=
    e3.trans (mul_le_mul_of_nonneg_left hinc (by
      have := S.sc_nonneg m; positivity))
  rw [Dl, hl, Nat.add_sub_cancel]
  have hKq : S.K * S.q b m ≤ S.K * (Bd m (t + 1) * S.q b (m + 1 + t)) :=
    mul_le_mul_of_nonneg_left hqm hK
  have hscm := S.sc_nonneg m
  calc _ ≤ Bd (m + 1) t * (S.K * S.q b m) + S.sc m * (S.K * S.q b (m + 1)) +
        (S.K * S.sc m + ∑ t' ∈ Finset.range t, S.sc (m + 1 + t') * Bd (m + 1) t') *
          (S.K * S.q b m) := add_le_add (add_le_add e1 e2) e3'
    _ ≤ Bd (m + 1) t * (S.K * (Bd m (t + 1) * S.q b (m + 1 + t))) +
        S.sc m * (S.K * (Bd (m + 1) t * S.q b (m + 1 + t))) +
        (S.K * S.sc m + ∑ t' ∈ Finset.range t, S.sc (m + 1 + t') * Bd (m + 1) t') *
          (S.K * (Bd m (t + 1) * S.q b (m + 1 + t))) := by
        gcongr
    _ = _ := by ring

include hBd0 hBd in
/-- **the norm of the pulled-back terminal splitting** (proof of Lemma 5.8, (5.9), deterministic
part): for the terminal choice `σ_* = σ + (correction of size ≤ M)`, the image after `i` steps
is at most `(1 + ∑_{m<i} Δ + T) q_i`, `q_i` the quotient norm there -/
theorem N_le (b : Fin n → ℝ) (hb : Fin n → ℝ) (kb : Fin r → ℝ) {M : ℝ} (hM : 0 ≤ M)
    (hcP : eucl (S.P *ᵥ hb) ≤ M * S.q b 0) (hck : eucl kb ≤ M * S.q b 0) (i : ℕ) :
    eucl (extMat (S.Am i) (S.Cm i) *ᵥ Fin.append (S.x0 b + S.P *ᵥ hb) kb) ≤
      (1 + ∑ m ∈ Finset.range i, S.Dl Bd i m + S.Tm Bd M i) * S.q b i := by
  rw [extMat_mulVec]
  refine (eucl_append_le _ _).trans ?_
  have hqi := S.q_nonneg b i
  have hq0 : S.q b 0 ≤ Bd 0 i * S.q b i := by
    have := S.q_le hBd0 hBd b 0 i; rwa [zero_add] at this
  have hB0 : ∀ v, eucl (S.G i *ᵥ v) ≤ Bd 0 i * eucl (S.P *ᵥ v) := fun v => by
    have := hBd 0 i v; rwa [zero_add, G_zero] at this
  have hB0t : ∀ t v, eucl (S.G t *ᵥ v) ≤ Bd 0 t * eucl (S.P *ᵥ v) := fun t v => by
    have := hBd 0 t v; rwa [zero_add, G_zero] at this
  -- the absolute part
  have hA : eucl (S.Am i *ᵥ S.x0 b) ≤ S.q b i +
      ∑ m ∈ Finset.range i, eucl (S.G i *ᵥ (S.κ b (m + 1) - S.κ b m)) := by
    have e : S.Am i *ᵥ S.x0 b = res (S.G i) (S.Am i *ᵥ S.x0 b) +
        ∑ m ∈ Finset.range i, S.G i *ᵥ (S.κ b (m + 1) - S.κ b m) := by
      rw [← Matrix.mulVec_sum, Finset.sum_range_sub (S.κ b) i, κ_zero, sub_zero, res, κ]
      abel
    rw [e, ← S.eucl_res_m b i]
    exact (eucl_add_le _ _).trans (add_le_add le_rfl (eucl_sum_le' _ _))
  -- the shear part
  have hC : eucl (S.Cm i *ᵥ S.x0 b) ≤ ∑ m ∈ Finset.range i,
      (eucl (S.Cs m *ᵥ (S.Am m *ᵥ S.u b (m + 1))) +
        eucl ((S.Cm i - S.Cm m) *ᵥ (S.P *ᵥ (S.κ b (m + 1) - S.κ b m)))) := by
    rw [Cm_x0_eq]
    exact (eucl_sum_le' _ _).trans (Finset.sum_le_sum fun m _ => eucl_add_le _ _)
  have hinc : ∑ m ∈ Finset.range i, eucl (S.G i *ᵥ (S.κ b (m + 1) - S.κ b m)) +
      ∑ m ∈ Finset.range i, (eucl (S.Cs m *ᵥ (S.Am m *ᵥ S.u b (m + 1))) +
        eucl ((S.Cm i - S.Cm m) *ᵥ (S.P *ᵥ (S.κ b (m + 1) - S.κ b m)))) ≤
      (∑ m ∈ Finset.range i, S.Dl Bd i m) * S.q b i := by
    rw [← Finset.sum_add_distrib, Finset.sum_mul]
    exact Finset.sum_le_sum fun m hm => by
      rw [← add_assoc]; exact S.incr_total_le hBd0 hBd b (Finset.mem_range.1 hm)
  -- the terminal correction
  have hcorr : eucl (S.G i *ᵥ hb) + (eucl (S.Cm i *ᵥ (S.P *ᵥ hb)) + eucl kb) ≤
      S.Tm Bd M i * S.q b i := by
    have hsumC : eucl (S.Cm i *ᵥ (S.P *ᵥ hb)) ≤
        (∑ t ∈ Finset.range i, S.sc t * Bd 0 t) * (M * S.q b 0) := by
      rw [Cm, Matrix.sum_mulVec]
      refine (eucl_sum_le' _ _).trans ?_
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun t _ => ?_
      rw [← Matrix.mulVec_mulVec, Am_P]
      refine (S.eucl_Cs_le _ _).trans ?_
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left ((hB0t t hb).trans ?_) (S.sc_nonneg _)
      exact mul_le_mul_of_nonneg_left hcP (hBd0 _ _)
    have hS0 : 0 ≤ ∑ t ∈ Finset.range i, S.sc t * Bd 0 t :=
      Finset.sum_nonneg fun t _ => mul_nonneg (S.sc_nonneg _) (hBd0 _ _)
    have hBi := hBd0 0 i
    have hMq : M * S.q b 0 ≤ M * (Bd 0 i * S.q b i) := mul_le_mul_of_nonneg_left hq0 hM
    calc _ ≤ Bd 0 i * (M * S.q b 0) + ((∑ t ∈ Finset.range i, S.sc t * Bd 0 t) *
          (M * S.q b 0) + M * S.q b 0) :=
          add_le_add ((hB0 hb).trans (mul_le_mul_of_nonneg_left hcP hBi))
            (add_le_add hsumC hck)
      _ ≤ Bd 0 i * (M * (Bd 0 i * S.q b i)) + ((∑ t ∈ Finset.range i, S.sc t * Bd 0 t) *
          (M * (Bd 0 i * S.q b i)) + M * (Bd 0 i * S.q b i)) := by gcongr
      _ = _ := by rw [Tm]; ring
  have e1 : S.Am i *ᵥ (S.x0 b + S.P *ᵥ hb) = S.Am i *ᵥ S.x0 b + S.G i *ᵥ hb := by
    rw [Matrix.mulVec_add, G, ← Matrix.mulVec_mulVec]
  have e2 : S.Cm i *ᵥ (S.x0 b + S.P *ᵥ hb) + kb =
      S.Cm i *ᵥ S.x0 b + (S.Cm i *ᵥ (S.P *ᵥ hb) + kb) := by
    rw [Matrix.mulVec_add, add_assoc]
  rw [e1, e2]
  calc _ ≤ (eucl (S.Am i *ᵥ S.x0 b) + eucl (S.G i *ᵥ hb)) +
        (eucl (S.Cm i *ᵥ S.x0 b) + (eucl (S.Cm i *ᵥ (S.P *ᵥ hb)) + eucl kb)) :=
        add_le_add (eucl_add_le _ _)
          ((eucl_add_le _ _).trans (add_le_add le_rfl (eucl_add_le _ _)))
    _ ≤ (S.q b i + ∑ m ∈ Finset.range i, eucl (S.G i *ᵥ (S.κ b (m + 1) - S.κ b m)) +
          eucl (S.G i *ᵥ hb)) + (∑ m ∈ Finset.range i,
          (eucl (S.Cs m *ᵥ (S.Am m *ᵥ S.u b (m + 1))) +
            eucl ((S.Cm i - S.Cm m) *ᵥ (S.P *ᵥ (S.κ b (m + 1) - S.κ b m)))) +
          (eucl (S.Cm i *ᵥ (S.P *ᵥ hb)) + eucl kb)) := by gcongr
    _ = S.q b i + (∑ m ∈ Finset.range i, eucl (S.G i *ᵥ (S.κ b (m + 1) - S.κ b m)) +
          ∑ m ∈ Finset.range i, (eucl (S.Cs m *ᵥ (S.Am m *ᵥ S.u b (m + 1))) +
            eucl ((S.Cm i - S.Cm m) *ᵥ (S.P *ᵥ (S.κ b (m + 1) - S.κ b m))))) +
          (eucl (S.G i *ᵥ hb) + (eucl (S.Cm i *ᵥ (S.P *ᵥ hb)) + eucl kb)) := by ring
    _ ≤ S.q b i + (∑ m ∈ Finset.range i, S.Dl Bd i m) * S.q b i + S.Tm Bd M i * S.q b i :=
        add_le_add (add_le_add le_rfl hinc) hcorr
    _ = _ := by ring

end Bd2

end SegData

end Seg

end RelPrefix58

/-! ## 3. Explicit majorants and orthonormal coordinates on the quotient -/

namespace RelPrefix58

open Cor59Alg

section Maj

variable {d n : ℕ}

/-- **the explicit (measurable) majorant of the transport of a plane**: `X = G' Γ⁻¹ Gᵀ` maps
`G v` to `G' v` and vanishes on the orthogonal complement -/
noncomputable def majX (G G' : Matrix (Fin d) (Fin n) ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  G' * (Gᵀ * G)⁻¹ * Gᵀ

lemma majX_mul {G : Matrix (Fin d) (Fin n) ℝ} (hG : 0 < gramDet G)
    (G' : Matrix (Fin d) (Fin n) ℝ) : majX G G' * G = G' := by
  rw [majX, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (isUnit_gram hG),
    Matrix.mul_one]

/-- the majorant bounds the transport of the plane -/
lemma eucl_le_majX {G : Matrix (Fin d) (Fin n) ℝ} (hG : 0 < gramDet G)
    (G' : Matrix (Fin d) (Fin n) ℝ) (v : Fin n → ℝ) :
    eucl (G' *ᵥ v) ≤ entrySum (majX G G') * eucl (G *ᵥ v) := by
  conv_lhs => rw [← majX_mul hG G', ← Matrix.mulVec_mulVec]
  exact eucl_mulVec_le _ _

/-- the majorant is at most `d²` times any bound for the transport of the plane -/
lemma entrySum_majX_le {G G' : Matrix (Fin d) (Fin n) ℝ} (hG : 0 < gramDet G) {s : ℝ} (hs0 : 0 ≤ s)
    (hs : ∀ v, eucl (G' *ᵥ v) ≤ s * eucl (G *ᵥ v)) :
    entrySum (majX G G') ≤ (d : ℝ) ^ 2 * s := by
  have hent : ∀ i j, |majX G G' i j| ≤ s := by
    intro i j
    set e : Fin d → ℝ := Pi.single j 1
    have he : eucl e = 1 := by
      rw [eucl]; simp [e, dotProduct, Pi.single_apply]
    have h1 : majX G G' i j = (majX G G' *ᵥ e) i := by
      simp [e, Matrix.mulVec, dotProduct, Pi.single_apply]
    have h2 : |(majX G G' *ᵥ e) i| ≤ eucl (majX G G' *ᵥ e) := by
      rw [eucl, ← Real.sqrt_sq_eq_abs]
      refine Real.sqrt_le_sqrt ?_
      have := Finset.single_le_sum (f := fun k => (majX G G' *ᵥ e) k * (majX G G' *ᵥ e) k)
        (fun k _ => mul_self_nonneg _) (Finset.mem_univ i)
      simpa [dotProduct, sq] using this
    have h3 : majX G G' *ᵥ e = G' *ᵥ coef G e := by
      rw [majX, coef, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
    have h4 : eucl (G *ᵥ coef G e) ≤ 1 := by
      have := eucl_sub_res_le hG e
      rw [res, sub_sub_cancel, he] at this
      exact this
    rw [h1]
    refine h2.trans ?_
    rw [h3]
    exact (hs _).trans (by nlinarith [eucl_nonneg (G *ᵥ coef G e)])
  calc entrySum (majX G G') = ∑ i, ∑ j, |majX G G' i j| := rfl
    _ ≤ ∑ _i : Fin d, ∑ _j : Fin d, s := Finset.sum_le_sum fun i _ =>
        Finset.sum_le_sum fun j _ => hent i j
    _ = (d : ℝ) ^ 2 * s := by simp [Finset.sum_const, Finset.card_univ]; ring

/-- **orthonormal coordinates for a positive definite Gram matrix**: some `X` with
`Xᵀ Γ X = 1` (spectral theorem, `exists_orthogonal_diag_sorted_of_gram`) -/
lemma exists_onz {G : Matrix (Fin d) (Fin n) ℝ} (hG : 0 < gramDet G) :
    ∃ X : Matrix (Fin n) (Fin n) ℝ, Xᵀ * (Gᵀ * G) * X = 1 := by
  obtain ⟨W, τ, hW, hτ0, -, hspec⟩ := exists_orthogonal_diag_sorted_of_gram G
  have hτ : ∀ i, 0 < τ i := by
    intro i
    refine lt_of_le_of_ne (hτ0 i) fun h => ?_
    have hdet : (Gᵀ * G).det = 0 := by
      rw [hspec, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal,
        Finset.prod_eq_zero (Finset.mem_univ i) h.symm, mul_zero, zero_mul]
    exact hG.ne' hdet
  refine ⟨W * Matrix.diagonal fun i => (Real.sqrt (τ i))⁻¹, ?_⟩
  rw [hspec, Matrix.transpose_mul, Matrix.diagonal_transpose]
  have e : (Matrix.diagonal fun i => (Real.sqrt (τ i))⁻¹) * Wᵀ * (W * Matrix.diagonal τ * Wᵀ) *
      (W * Matrix.diagonal fun i => (Real.sqrt (τ i))⁻¹) =
      (Matrix.diagonal fun i => (Real.sqrt (τ i))⁻¹) * (Wᵀ * W) * Matrix.diagonal τ * (Wᵀ * W) *
        Matrix.diagonal fun i => (Real.sqrt (τ i))⁻¹ := by
    simp only [Matrix.mul_assoc]
  rw [e, hW, Matrix.mul_one, Matrix.mul_one, Matrix.diagonal_mul_diagonal,
    Matrix.diagonal_mul_diagonal]
  rw [← Matrix.diagonal_one]
  congr 1
  funext i
  have h1 := Real.sqrt_pos.2 (hτ i)
  have h2 := Real.sq_sqrt (hτ i).le
  field_simp
  linarith

/-- the chosen orthonormal coordinates (`0` if the Gram matrix is degenerate) -/
noncomputable def onz (Γ : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  open Classical in if h : ∃ X : Matrix (Fin n) (Fin n) ℝ, Xᵀ * Γ * X = 1 then h.choose else 0

lemma onz_spec {G : Matrix (Fin d) (Fin n) ℝ} (hG : 0 < gramDet G) :
    (onz (Gᵀ * G))ᵀ * (Gᵀ * G) * onz (Gᵀ * G) = 1 := by
  have h := exists_onz hG
  unfold onz
  rw [dite_eq_left_of_eq_true (eq_true h)]
  exact h.choose_spec

/-- **the coordinates `θ` are orthonormal for the dual norm**: with `b = Γ X θ`,
`qf Γ b = |θ|²` -/
lemma qf_onz {G : Matrix (Fin d) (Fin n) ℝ} (hG : 0 < gramDet G) (θ : Fin n → ℝ) :
    qf (Gᵀ * G) ((Gᵀ * G) *ᵥ (onz (Gᵀ * G) *ᵥ θ)) = θ ⬝ᵥ θ := by
  rw [qf, Matrix.mulVec_mulVec (M := (Gᵀ * G)⁻¹), Matrix.nonsing_inv_mul _ (isUnit_gram hG),
    Matrix.one_mulVec, dot_mulVec_l, gram_symm, dot_mulVec_l,
    Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
  have h := onz_spec hG
  simp only [Matrix.mul_assoc] at h ⊢
  rw [h, Matrix.one_mulVec]

end Maj

end RelPrefix58

/-! ## 4. The probabilistic part of Lemma 5.8 (relative row), abstract form -/

namespace RelPrefix58

section Prob

variable {Ω : Type*} [MeasurableSpace Ω]

private lemma tsum_ofReal_geom' {a q : ℝ} (ha : 0 ≤ a) (hq0 : 0 ≤ q) (hq1 : q < 1) :
    ∑' k : ℕ, ENNReal.ofReal (a * q ^ k) = ENNReal.ofReal (a / (1 - q)) := by
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity)
    ((summable_geometric_of_lt_one hq0 hq1).mul_left a), tsum_mul_left,
    tsum_geometric_of_lt_one hq0 hq1, div_eq_mul_inv]

/-- **fractional moments from exponential logarithmic tails**: if `log(1 + X)` has the tail
`C e^{-c s}`, then `E (1 + X)^p ≤ 1 + C e^p / (1 - e^{p - c})` for `0 < p < c` (used for the
one-step shears, Lemma 5.2) -/
lemma lintegral_rpow_le_of_logTail (μ : Measure Ω) [IsProbabilityMeasure μ] {X : Ω → ℝ}
    (hX : Measurable X) (hX0 : ∀ ω, 0 ≤ X ω) {C c p : ℝ} (hC : 0 ≤ C) (hp : 0 < p)
    (hpc : p < c)
    (htail : ∀ s : ℝ, 0 ≤ s →
      μ {ω | s < Real.log (1 + X ω)} ≤ ENNReal.ofReal (C * Real.exp (-c * s))) :
    ∫⁻ ω, ENNReal.ofReal ((1 + X ω) ^ p) ∂μ ≤
      ENNReal.ofReal (1 + C * Real.exp p / (1 - Real.exp (p - c))) := by
  set L : Ω → ℝ := fun ω => Real.log (1 + X ω) with hL
  have hLm : Measurable L := Real.measurable_log.comp (measurable_const.add hX)
  have hL0 : ∀ ω, 0 ≤ L ω := fun ω => Real.log_nonneg (by linarith [hX0 ω])
  set E : ℕ → Set Ω := fun k => {ω | (k : ℝ) < L ω} with hE
  have hEm : ∀ k, MeasurableSet (E k) := fun k => measurableSet_lt measurable_const hLm
  have hpt : ∀ ω, ENNReal.ofReal ((1 + X ω) ^ p) ≤ 1 +
      ∑' k : ℕ, (E k).indicator (fun _ => ENNReal.ofReal (Real.exp (p * (k + 1)))) ω := by
    intro ω
    have hpos : 0 < 1 + X ω := by linarith [hX0 ω]
    have e : (1 + X ω) ^ p = Real.exp (p * L ω) := by
      rw [Real.rpow_def_of_pos hpos, mul_comm]
    rw [e]
    rcases (hL0 ω).eq_or_lt with h0 | h0
    · rw [← h0, mul_zero, Real.exp_zero, ENNReal.ofReal_one]
      exact le_self_add
    · set k := ⌈L ω⌉₊ - 1 with hk
      have hc1 : 1 ≤ ⌈L ω⌉₊ := Nat.one_le_iff_ne_zero.2 (Nat.ceil_pos.2 h0).ne'
      have hk1 : ((k : ℕ) : ℝ) + 1 = ⌈L ω⌉₊ := by
        rw [hk, Nat.cast_sub hc1, Nat.cast_one]; ring
      have hkL : (k : ℝ) < L ω := by
        have := Nat.ceil_lt_add_one (hL0 ω); linarith
      have hLk : L ω ≤ k + 1 := by rw [hk1]; exact Nat.le_ceil _
      refine le_trans ?_ (le_add_left (le_tsum _ k))
      rw [Set.indicator_of_mem (show ω ∈ E k from hkL)]
      exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hLk hp.le))
  have hq0 : 0 ≤ Real.exp (p - c) := (Real.exp_pos _).le
  have hq1 : Real.exp (p - c) < 1 := Real.exp_lt_one_iff.2 (by linarith)
  calc ∫⁻ ω, ENNReal.ofReal ((1 + X ω) ^ p) ∂μ
      ≤ ∫⁻ ω, (1 + ∑' k : ℕ,
          (E k).indicator (fun _ => ENNReal.ofReal (Real.exp (p * (k + 1)))) ω) ∂μ :=
        lintegral_mono hpt
    _ = 1 + ∑' k : ℕ, ENNReal.ofReal (Real.exp (p * (k + 1))) * μ (E k) := by
        rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, one_mul,
          lintegral_tsum fun k => (measurable_const.indicator (hEm k)).aemeasurable]
        congr 1
        refine tsum_congr fun k => ?_
        rw [lintegral_indicator_const (hEm k)]
    _ ≤ 1 + ∑' k : ℕ, ENNReal.ofReal (C * Real.exp p * Real.exp (p - c) ^ k) := by
        gcongr with k
        refine (mul_le_mul' le_rfl (htail k (Nat.cast_nonneg k))).trans_eq ?_
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_natCast_mul]
        congr 1
        rw [mul_comm (Real.exp _), mul_assoc, ← Real.exp_add, mul_assoc, ← Real.exp_add]
        congr 2
        ring
    _ = 1 + ENNReal.ofReal (C * Real.exp p / (1 - Real.exp (p - c))) := by
        rw [tsum_ofReal_geom' (by positivity) hq0 hq1]
    _ = ENNReal.ofReal (1 + C * Real.exp p / (1 - Real.exp (p - c))) := by
        rw [ENNReal.ofReal_add zero_le_one (div_nonneg (by positivity) (by linarith)),
          ENNReal.ofReal_one]

/-- `l e^{-a l} ≤ (2/a) e^{-(a/2) l}` -/
lemma nat_mul_exp_le {a : ℝ} (ha : 0 < a) (l : ℕ) :
    (l : ℝ) * Real.exp (-a * l) ≤ 2 / a * Real.exp (-(a / 2) * l) := by
  have h1 : a / 2 * l ≤ Real.exp (a / 2 * l) := by
    have := Real.add_one_le_exp (a / 2 * l); linarith
  have h2 : (l : ℝ) ≤ 2 / a * Real.exp (a / 2 * l) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ ha]; linarith
  calc (l : ℝ) * Real.exp (-a * l) ≤ 2 / a * Real.exp (a / 2 * l) * Real.exp (-a * l) :=
        mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
    _ = 2 / a * Real.exp (-(a / 2) * l) := by
        rw [mul_assoc, ← Real.exp_add]; congr 2; ring

/-- the increment bound `Δ` as a function (`SegData.Dl`) -/
noncomputable def DlF (K : ℝ) (Bd : ℕ → ℕ → Ω → ℝ) (sc : ℕ → Ω → ℝ) (i m : ℕ) (ω : Ω) : ℝ :=
  K * Bd m (i - m) ω * (Bd (m + 1) (i - m - 1) ω + K * sc m ω +
    ∑ t ∈ Finset.range (i - m - 1), sc (m + 1 + t) ω * Bd (m + 1) t ω) +
  K * sc m ω * Bd (m + 1) (i - m - 1) ω

/-- the terminal correction term as a function (`SegData.Tm`) -/
noncomputable def TmF (Bd : ℕ → ℕ → Ω → ℝ) (sc : ℕ → Ω → ℝ) (M : ℝ) (i : ℕ) (ω : Ω) : ℝ :=
  M * Bd 0 i ω * (Bd 0 i ω + ∑ t ∈ Finset.range i, sc t ω * Bd 0 t ω + 1)

/-- the bound for the norm of the pulled-back splitting -/
noncomputable def SF (K : ℝ) (Bd : ℕ → ℕ → Ω → ℝ) (sc : ℕ → Ω → ℝ) (M : ℝ) (i : ℕ)
    (ω : Ω) : ℝ :=
  1 + ∑ m ∈ Finset.range i, DlF K Bd sc i m ω + TmF Bd sc M i ω

/-- **the inputs of the probabilistic part of Lemma 5.8, relative row** (on a probability space
`Ω` of terminal points): `Bd m l` bounds the backward transport of `E_n` from the `m`-th earlier
point over `l` more steps, `sc t` is the `t`-th one-step shear.
* `hH` (Hodge bound for the unit steps): `Bd m l ≤ D K^l` almost surely;
* `hT` (Proposition 5.3 (ii) at the intermediate points, rate `χ = -λ_n`): exponential tails of
  `Bd m l > D e^{(χ+η)l}`, uniformly in `m`;
* `hS` (Lemma 5.2): exponential tails of `log(1 + sc t)`, uniformly in `t`. -/
structure PrefixIn (μ : Measure Ω) (Bd : ℕ → ℕ → Ω → ℝ) (sc : ℕ → Ω → ℝ) (χ K D : ℝ) :
    Prop where
  hχ : χ < 0
  hK : 1 ≤ K
  hD : 1 ≤ D
  hBdm : ∀ m l, Measurable (Bd m l)
  hscm : ∀ t, Measurable (sc t)
  hBd0 : ∀ m l ω, 0 ≤ Bd m l ω
  hsc0 : ∀ t ω, 0 ≤ sc t ω
  hH : ∀ᵐ ω ∂μ, ∀ m l, Bd m l ω ≤ D * K ^ l
  hT : ∀ η : ℝ, 0 < η → ∃ C c : ℝ, 0 < c ∧ ∀ m l : ℕ,
    μ {ω | D * Real.exp ((χ + η) * l) < Bd m l ω} ≤ ENNReal.ofReal (C * Real.exp (-c * l))
  hS : ∃ C c : ℝ, 0 < c ∧ ∀ (t : ℕ) (s : ℝ), 0 ≤ s →
    μ {ω | s < Real.log (1 + sc t ω)} ≤ ENNReal.ofReal (C * Real.exp (-c * s))

namespace PrefixIn

variable {μ : Measure Ω} {Bd : ℕ → ℕ → Ω → ℝ} {sc : ℕ → Ω → ℝ} {χ K D : ℝ}

lemma measurable_DlF (H : PrefixIn μ Bd sc χ K D) (i m : ℕ) : Measurable (DlF K Bd sc i m) := by
  unfold DlF
  refine (Measurable.const_mul (H.hBdm _ _) _ |>.mul ((((H.hBdm _ _).add
    ((H.hscm _).const_mul _)).add (Finset.measurable_sum _ fun t _ =>
      (H.hscm _).mul (H.hBdm _ _))))).add ?_
  exact ((H.hscm _).const_mul _).mul (H.hBdm _ _)

lemma measurable_TmF (H : PrefixIn μ Bd sc χ K D) (M : ℝ) (i : ℕ) :
    Measurable (TmF Bd sc M i) := by
  unfold TmF
  exact ((H.hBdm _ _).const_mul _).mul (((H.hBdm _ _).add (Finset.measurable_sum _ fun t _ =>
    (H.hscm _).mul (H.hBdm _ _))).add measurable_const)

lemma measurable_SF (H : PrefixIn μ Bd sc χ K D) (M : ℝ) (i : ℕ) :
    Measurable (SF K Bd sc M i) := by
  unfold SF
  exact (measurable_const.add (Finset.measurable_sum _ fun m _ => H.measurable_DlF i m)).add
    (H.measurable_TmF M i)

/-- **the prefixes on `E_n`** have norm at most `D e^{ηh}` (Hodge bound for short prefixes,
Proposition 5.3 (ii) for the rest, tex 2037–2039), outside exponentially small mass -/
lemma prefixB_mass (H : PrefixIn μ Bd sc χ K D) {η : ℝ} (hη : 0 < η) :
    ∃ C c : ℝ, 0 ≤ C ∧ 0 < c ∧ ∀ s L h : ℕ, L ≤ h →
      μ {ω | ∃ t < L, D * Real.exp (η * h) < Bd s t ω} ≤
        ENNReal.ofReal (C * Real.exp (-c * h)) := by
  obtain ⟨CT, cT, hcT, hT⟩ := H.hT η hη
  have hlogK : 0 ≤ Real.log K := Real.log_nonneg H.hK
  set δ := η / (Real.log K + 1) with hδ
  have hδ0 : 0 < δ := div_pos hη (by linarith)
  have hδK : δ * Real.log K ≤ η := by
    rw [hδ, div_mul_eq_mul_div, div_le_iff₀ (by linarith)]; nlinarith
  set CT' := max CT 0
  set a := cT * δ with ha
  have ha0 : 0 < a := mul_pos hcT hδ0
  refine ⟨CT' * (2 / a), a / 2, by positivity, by positivity, fun s L h hLh => ?_⟩
  set N := {ω : Ω | ¬ ∀ m l, Bd m l ω ≤ D * K ^ l}
  have hN : μ N = 0 := by
    have := H.hH; rw [ae_iff] at this; exact this
  have hsub : {ω | ∃ t < L, D * Real.exp (η * h) < Bd s t ω} ⊆
      N ∪ ⋃ t ∈ (Finset.range L).filter (fun t : ℕ => δ * h ≤ (t : ℝ)),
        {ω | D * Real.exp ((χ + η) * t) < Bd s t ω} := by
    rintro ω ⟨t, htL, hlt⟩
    by_contra hno
    simp only [Set.mem_union, Set.mem_iUnion, Finset.mem_filter, Finset.mem_range,
      exists_prop, not_or, not_exists, not_and, Set.mem_ofPred_eq] at hno
    obtain ⟨hgood, htail⟩ := hno
    have hgood' : ∀ m l, Bd m l ω ≤ D * K ^ l := by
      by_contra h'; exact hgood h'
    rcases lt_or_ge (t : ℝ) (δ * h) with ht | ht
    · -- Hodge bound
      have h1 := hgood' s t
      have h2 : D * K ^ t ≤ D * Real.exp (η * h) := by
        refine mul_le_mul_of_nonneg_left ?_ (by linarith [H.hD])
        rw [← Real.exp_log (by linarith [H.hK] : (0 : ℝ) < K), ← Real.exp_natCast_mul]
        refine Real.exp_le_exp.2 ?_
        have : (t : ℝ) * Real.log K ≤ δ * h * Real.log K :=
          mul_le_mul_of_nonneg_right ht.le hlogK
        nlinarith [Nat.cast_nonneg (α := ℝ) h]
      linarith
    · have h1 := not_lt.1 (htail t ⟨htL, ht⟩)
      have h2 : D * Real.exp ((χ + η) * t) ≤ D * Real.exp (η * h) := by
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by linarith [H.hD])
        have : (χ + η) * t ≤ η * t := by nlinarith [H.hχ, Nat.cast_nonneg (α := ℝ) t]
        have : (t : ℝ) ≤ h := by exact_mod_cast (htL.le.trans hLh)
        nlinarith
      linarith
  have hT' : ∀ t ∈ (Finset.range L).filter (fun t : ℕ => δ * h ≤ (t : ℝ)),
      μ {ω | D * Real.exp ((χ + η) * t) < Bd s t ω} ≤
        ENNReal.ofReal (CT' * Real.exp (-a * h)) := by
    intro t ht
    rw [Finset.mem_filter] at ht
    refine (hT s t).trans (ENNReal.ofReal_le_ofReal ?_)
    refine mul_le_mul (le_max_left _ _) (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le
      (le_max_right _ _)
    rw [ha]; nlinarith [ht.2]
  calc μ {ω | ∃ t < L, D * Real.exp (η * h) < Bd s t ω}
      ≤ μ N + ∑ t ∈ (Finset.range L).filter (fun t : ℕ => δ * h ≤ (t : ℝ)),
          μ {ω | D * Real.exp ((χ + η) * t) < Bd s t ω} :=
        (measure_mono hsub).trans ((measure_union_le _ _).trans
          (add_le_add le_rfl (measure_biUnion_finset_le _ _)))
    _ ≤ 0 + ∑ _t ∈ (Finset.range L).filter (fun t : ℕ => δ * h ≤ (t : ℝ)),
          ENNReal.ofReal (CT' * Real.exp (-a * h)) := by
        rw [hN]; exact add_le_add le_rfl (Finset.sum_le_sum hT')
    _ ≤ ∑ _t ∈ Finset.range h, ENNReal.ofReal (CT' * Real.exp (-a * h)) := by
        rw [zero_add]
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => zero_le
        intro t ht
        rw [Finset.mem_filter, Finset.mem_range] at ht
        exact Finset.mem_range.2 (lt_of_lt_of_le ht.1 hLh)
    _ = ENNReal.ofReal (h * (CT' * Real.exp (-a * h))) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
          ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    _ ≤ ENNReal.ofReal (CT' * (2 / a) * Real.exp (-(a / 2) * h)) := by
        refine ENNReal.ofReal_le_ofReal ?_
        have := nat_mul_exp_le ha0 h
        have hC : 0 ≤ CT' := le_max_right _ _
        calc (h : ℝ) * (CT' * Real.exp (-a * h)) = CT' * (h * Real.exp (-a * h)) := by ring
          _ ≤ CT' * (2 / a * Real.exp (-(a / 2) * h)) := mul_le_mul_of_nonneg_left this hC
          _ = _ := by ring

/-- **the one-step shears in a window of length `≤ h`** are at most `e^{ηh}` outside
exponentially small mass (Lemma 5.2, tex 2039–2041) -/
lemma prefixS_mass (H : PrefixIn μ Bd sc χ K D) {η : ℝ} (hη : 0 < η) :
    ∃ C c : ℝ, 0 ≤ C ∧ 0 < c ∧ ∀ s L h : ℕ, L ≤ h →
      μ {ω | ∃ t < L, η * h < Real.log (1 + sc (s + t) ω)} ≤
        ENNReal.ofReal (C * Real.exp (-c * h)) := by
  obtain ⟨CS, cS, hcS, hS⟩ := H.hS
  set CS' := max CS 0
  set a := cS * η with ha
  have ha0 : 0 < a := mul_pos hcS hη
  refine ⟨CS' * (2 / a), a / 2, by positivity, by positivity, fun s L h hLh => ?_⟩
  have hsub : {ω | ∃ t < L, η * h < Real.log (1 + sc (s + t) ω)} ⊆
      ⋃ t ∈ Finset.range h, {ω | η * h < Real.log (1 + sc (s + t) ω)} := by
    rintro ω ⟨t, htL, hlt⟩
    simp only [Set.mem_iUnion, Finset.mem_range, exists_prop]
    exact ⟨t, lt_of_lt_of_le htL hLh, hlt⟩
  calc μ {ω | ∃ t < L, η * h < Real.log (1 + sc (s + t) ω)}
      ≤ ∑ t ∈ Finset.range h, μ {ω | η * h < Real.log (1 + sc (s + t) ω)} :=
        (measure_mono hsub).trans (measure_biUnion_finset_le _ _)
    _ ≤ ∑ _t ∈ Finset.range h, ENNReal.ofReal (CS' * Real.exp (-a * h)) := by
        refine Finset.sum_le_sum fun t _ => (hS (s + t) _ (by positivity)).trans
          (ENNReal.ofReal_le_ofReal ?_)
        refine mul_le_mul (le_max_left _ _) (Real.exp_le_exp.2 (le_of_eq ?_)) (Real.exp_pos _).le
          (le_max_right _ _)
        rw [ha]; ring
    _ = ENNReal.ofReal (h * (CS' * Real.exp (-a * h))) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
          ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    _ ≤ ENNReal.ofReal (CS' * (2 / a) * Real.exp (-(a / 2) * h)) := by
        refine ENNReal.ofReal_le_ofReal ?_
        have := nat_mul_exp_le ha0 h
        have hC : 0 ≤ CS' := le_max_right _ _
        calc (h : ℝ) * (CS' * Real.exp (-a * h)) = CS' * (h * Real.exp (-a * h)) := by ring
          _ ≤ CS' * (2 / a * Real.exp (-(a / 2) * h)) := mul_le_mul_of_nonneg_left this hC
          _ = _ := by ring

/-- **the increments `Δ_l` have exponential tails** (tex 2023–2040, (5.9)): outside the bad events
of Proposition 5.3 (ii) (`hT`, twice), the prefix bounds on `E_n` and the shear bounds, the
increment at distance `l` is at most `C (l+1) e^{(χ + 3η) l}` with `η = -χ/8` -/
lemma Dl_tail (H : PrefixIn μ Bd sc χ K D) :
    ∃ C a b : ℝ, 1 ≤ C ∧ 0 < a ∧ 0 < b ∧ ∀ i m : ℕ, m < i →
      μ {ω | C * Real.exp (-a * (i - m : ℕ)) < DlF K Bd sc i m ω} ≤
        ENNReal.ofReal (C * Real.exp (-b * (i - m : ℕ))) := by
  set lam := -χ with hlam
  have hlam0 : 0 < lam := by rw [hlam]; linarith [H.hχ]
  set η := lam / 8 with hη
  have hη0 : 0 < η := by positivity
  obtain ⟨CT, cT, hcT, hT⟩ := H.hT η hη0
  obtain ⟨CB, cB, hCB, hcB, hB⟩ := H.prefixB_mass hη0
  obtain ⟨CS, cS, hCS, hcS, hS⟩ := H.prefixS_mass hη0
  set CT' := max CT 0
  have hCT' : 0 ≤ CT' := le_max_right _ _
  set E0 := Real.exp (-(χ + η))
  have hE0 : 1 ≤ E0 := Real.one_le_exp_iff.2 (by rw [hη, hlam]; linarith [H.hχ])
  have hK0 : 0 ≤ K := by linarith [H.hK]
  have hD0 : 0 ≤ D := by linarith [H.hD]
  set Q1 := K * D * (D * E0 + K + D) + K * D * E0
  have hQ1 : 0 ≤ Q1 := by positivity
  set a0 := 5 * lam / 8 with ha0
  have ha00 : 0 < a0 := by positivity
  set C := max 1 (max (Q1 * (2 / a0)) (CT' + CT' * Real.exp cT + CB + CS))
  set b := min cT (min cB cS)
  have hb : 0 < b := lt_min hcT (lt_min hcB hcS)
  refine ⟨C, a0 / 2, b, le_max_left _ _, by positivity, hb, fun i m hmi => ?_⟩
  obtain ⟨l, rfl⟩ : ∃ l, i = m + (l + 1) := ⟨i - m - 1, by omega⟩
  rw [show m + (l + 1) - m = l + 1 by omega]
  set T1 := {ω | D * Real.exp ((χ + η) * ((l + 1 : ℕ) : ℝ)) < Bd m (l + 1) ω}
  set T2 := {ω | D * Real.exp ((χ + η) * (l : ℝ)) < Bd (m + 1) l ω}
  set PB := {ω | ∃ t < l, D * Real.exp (η * ((l + 1 : ℕ) : ℝ)) < Bd (m + 1) t ω}
  set PS := {ω | ∃ t < l + 1, η * ((l + 1 : ℕ) : ℝ) < Real.log (1 + sc (m + t) ω)}
  have hsub : {ω | C * Real.exp (-(a0 / 2) * ((l + 1 : ℕ) : ℝ)) < DlF K Bd sc (m + (l + 1)) m ω} ⊆
      T1 ∪ T2 ∪ PB ∪ PS := by
    intro ω hω
    by_contra hno
    simp only [Set.mem_union, not_or] at hno
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hno
    have hA : Bd m (l + 1) ω ≤ D * Real.exp ((χ + η) * ((l + 1 : ℕ) : ℝ)) := not_lt.1 h1
    have hB : Bd (m + 1) l ω ≤ D * Real.exp ((χ + η) * (l : ℝ)) := not_lt.1 h2
    have hC : ∀ t < l, Bd (m + 1) t ω ≤ D * Real.exp (η * ((l + 1 : ℕ) : ℝ)) := fun t ht =>
      not_lt.1 fun h => h3 ⟨t, ht, h⟩
    have hS' : ∀ t < l + 1, sc (m + t) ω ≤ Real.exp (η * ((l + 1 : ℕ) : ℝ)) := fun t ht => by
      have h := not_lt.1 fun h => h4 ⟨t, ht, h⟩
      have h' := Real.exp_le_exp.2 h
      rw [Real.exp_log (by linarith [H.hsc0 (m + t) ω])] at h'
      linarith
    set E := Real.exp ((χ + η) * ((l + 1 : ℕ) : ℝ))
    set F := Real.exp (η * ((l + 1 : ℕ) : ℝ))
    have hE0' : 0 ≤ E := (Real.exp_pos _).le
    have hE1 : E ≤ 1 := Real.exp_le_one_iff.2 (mul_nonpos_of_nonpos_of_nonneg
      (by rw [hη, hlam]; linarith [H.hχ]) (Nat.cast_nonneg _))
    have hF1 : 1 ≤ F := Real.one_le_exp_iff.2 (by positivity)
    have hEl : Real.exp ((χ + η) * (l : ℝ)) = E * E0 := by
      rw [← Real.exp_add]; congr 1; push_cast; ring
    rw [hEl] at hB
    have hsm : sc m ω ≤ F := by have := hS' 0 (by omega); rwa [add_zero] at this
    have hsum : ∑ t ∈ Finset.range l, sc (m + 1 + t) ω * Bd (m + 1) t ω ≤ l * (F * (D * F)) := by
      have : ∑ t ∈ Finset.range l, sc (m + 1 + t) ω * Bd (m + 1) t ω ≤
          ∑ _t ∈ Finset.range l, F * (D * F) := Finset.sum_le_sum fun t ht => by
        have ht' := Finset.mem_range.1 ht
        have h1 := hS' (1 + t) (by omega)
        rw [← add_assoc] at h1
        exact mul_le_mul h1 (hC t ht') (H.hBd0 _ _ _) (by positivity)
      simpa [Finset.sum_const, Finset.card_range] using this
    have hDl : DlF K Bd sc (m + (l + 1)) m ω ≤ E * F ^ 2 * ((l + 1 : ℕ) : ℝ) * Q1 := by
      simp only [DlF, show m + (l + 1) - m = l + 1 by omega]
      have e1 : K * Bd m (l + 1) ω * (Bd (m + 1) l ω + K * sc m ω +
          ∑ t ∈ Finset.range l, sc (m + 1 + t) ω * Bd (m + 1) t ω) ≤
          K * (D * E) * (D * (E * E0) + K * F + l * (F * (D * F))) := by
        refine mul_le_mul (mul_le_mul_of_nonneg_left hA hK0) (add_le_add (add_le_add hB
          (mul_le_mul_of_nonneg_left hsm hK0)) hsum) (by
            have := H.hsc0 m ω; have := H.hBd0 (m + 1) l ω
            have : 0 ≤ ∑ t ∈ Finset.range l, sc (m + 1 + t) ω * Bd (m + 1) t ω :=
              Finset.sum_nonneg fun t _ => mul_nonneg (H.hsc0 _ _) (H.hBd0 _ _ _)
            positivity) (by positivity)
      have e2 : K * sc m ω * Bd (m + 1) l ω ≤ K * F * (D * (E * E0)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hsm hK0) hB (H.hBd0 _ _ _) (by positivity)
      refine (add_le_add e1 e2).trans ?_
      have hl1 : (1 : ℝ) ≤ ((l + 1 : ℕ) : ℝ) := by norm_cast; omega
      have hll : (l : ℝ) ≤ ((l + 1 : ℕ) : ℝ) := by norm_cast; omega
      have hF2 : F ≤ F ^ 2 := by rw [sq]; exact le_mul_of_one_le_right (by linarith) hF1
      have hF21 : 1 ≤ F ^ 2 := hF1.trans hF2
      set L1 := ((l + 1 : ℕ) : ℝ)
      have hEE : E * E0 ≤ E0 * F ^ 2 := by
        calc E * E0 ≤ 1 * E0 := mul_le_mul_of_nonneg_right hE1 (by positivity)
          _ ≤ F ^ 2 * E0 := mul_le_mul_of_nonneg_right hF21 (by positivity)
          _ = E0 * F ^ 2 := mul_comm _ _
      have i1 : D * (E * E0) ≤ D * (E0 * F ^ 2) * L1 :=
        (mul_le_mul_of_nonneg_left hEE hD0).trans (le_mul_of_one_le_right (by positivity) hl1)
      have i2 : K * F ≤ K * F ^ 2 * L1 :=
        (mul_le_mul_of_nonneg_left hF2 hK0).trans (le_mul_of_one_le_right (by positivity) hl1)
      have i3 : (l : ℝ) * (F * (D * F)) ≤ D * F ^ 2 * L1 := by
        have : (l : ℝ) * (F * (D * F)) = D * F ^ 2 * l := by ring
        rw [this]; exact mul_le_mul_of_nonneg_left hll (by positivity)
      have i4 : K * F * (D * (E * E0)) ≤ K * D * E0 * E * F ^ 2 * L1 := by
        have : K * F * (D * (E * E0)) = K * D * E0 * E * F := by ring
        rw [this]
        exact (mul_le_mul_of_nonneg_left hF2 (by positivity)).trans
          (le_mul_of_one_le_right (by positivity) hl1)
      calc K * (D * E) * (D * (E * E0) + K * F + l * (F * (D * F))) + K * F * (D * (E * E0))
          ≤ K * (D * E) * (D * (E0 * F ^ 2) * L1 + K * F ^ 2 * L1 + D * F ^ 2 * L1) +
            K * D * E0 * E * F ^ 2 * L1 :=
            add_le_add (mul_le_mul_of_nonneg_left (add_le_add (add_le_add i1 i2) i3)
              (by positivity)) i4
        _ = E * F ^ 2 * L1 * Q1 := by ring
    have hEF : E * F ^ 2 = Real.exp (-a0 * ((l + 1 : ℕ) : ℝ)) := by
      rw [sq, ← Real.exp_add, ← Real.exp_add]; congr 1; rw [ha0, hη, hlam]; ring
    have hdec := nat_mul_exp_le ha00 (l + 1)
    have hfin : DlF K Bd sc (m + (l + 1)) m ω ≤ C * Real.exp (-(a0 / 2) * ((l + 1 : ℕ) : ℝ)) := by
      refine hDl.trans ?_
      rw [hEF]
      calc Real.exp (-a0 * ((l + 1 : ℕ) : ℝ)) * ((l + 1 : ℕ) : ℝ) * Q1
          = Q1 * (((l + 1 : ℕ) : ℝ) * Real.exp (-a0 * ((l + 1 : ℕ) : ℝ))) := by ring
        _ ≤ Q1 * (2 / a0 * Real.exp (-(a0 / 2) * ((l + 1 : ℕ) : ℝ))) :=
          mul_le_mul_of_nonneg_left hdec hQ1
        _ = Q1 * (2 / a0) * Real.exp (-(a0 / 2) * ((l + 1 : ℕ) : ℝ)) := by ring
        _ ≤ C * Real.exp (-(a0 / 2) * ((l + 1 : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _))
            (Real.exp_pos _).le
    exact absurd hω (not_lt.2 hfin)
  have hl0 : (0 : ℝ) ≤ ((l + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
  have hbT : b ≤ cT := min_le_left _ _
  have hbB : b ≤ cB := (min_le_right cT (min cB cS)).trans (min_le_left cB cS)
  have hbS : b ≤ cS := (min_le_right cT (min cB cS)).trans (min_le_right cB cS)
  have hm1 : μ T1 ≤ ENNReal.ofReal (CT' * Real.exp (-b * ((l + 1 : ℕ) : ℝ))) :=
    (hT m (l + 1)).trans (ENNReal.ofReal_le_ofReal (mul_le_mul (le_max_left _ _)
      (Real.exp_le_exp.2 (by nlinarith)) (Real.exp_pos _).le hCT'))
  have hm2 : μ T2 ≤ ENNReal.ofReal (CT' * Real.exp cT * Real.exp (-b * ((l + 1 : ℕ) : ℝ))) := by
    refine (hT (m + 1) l).trans (ENNReal.ofReal_le_ofReal ?_)
    rw [mul_assoc]
    refine mul_le_mul (le_max_left _ _) ?_ (Real.exp_pos _).le hCT'
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have hl0' : (0 : ℝ) ≤ (l : ℝ) := Nat.cast_nonneg _
    push_cast; nlinarith
  have hm3 : μ PB ≤ ENNReal.ofReal (CB * Real.exp (-b * ((l + 1 : ℕ) : ℝ))) :=
    (hB (m + 1) l (l + 1) (by omega)).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.2 (by nlinarith)) hCB))
  have hm4 : μ PS ≤ ENNReal.ofReal (CS * Real.exp (-b * ((l + 1 : ℕ) : ℝ))) :=
    (hS m (l + 1) (l + 1) le_rfl).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.2 (by nlinarith)) hCS))
  calc μ {ω | C * Real.exp (-(a0 / 2) * ((l + 1 : ℕ) : ℝ)) < DlF K Bd sc (m + (l + 1)) m ω}
      ≤ μ T1 + μ T2 + μ PB + μ PS := (measure_mono hsub).trans
        ((measure_union_le _ _).trans (add_le_add ((measure_union_le _ _).trans
          (add_le_add (measure_union_le _ _) le_rfl)) le_rfl))
    _ ≤ ENNReal.ofReal (CT' * Real.exp (-b * ((l + 1 : ℕ) : ℝ))) +
        ENNReal.ofReal (CT' * Real.exp cT * Real.exp (-b * ((l + 1 : ℕ) : ℝ))) +
        ENNReal.ofReal (CB * Real.exp (-b * ((l + 1 : ℕ) : ℝ))) +
        ENNReal.ofReal (CS * Real.exp (-b * ((l + 1 : ℕ) : ℝ))) := by gcongr
    _ = ENNReal.ofReal ((CT' + CT' * Real.exp cT + CB + CS) *
          Real.exp (-b * ((l + 1 : ℕ) : ℝ))) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1; ring
    _ ≤ ENNReal.ofReal (C * Real.exp (-b * ((l + 1 : ℕ) : ℝ))) :=
        ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
          ((le_max_right _ _).trans (le_max_right _ _)) (Real.exp_pos _).le)

/-- **the terminal correction has exponential tails**: a bounded change `σ_* - σ` of the last
choice, transported back over `i` steps (tex 2009–2011: "uniform over bounded terminal choices")
-/
lemma Tm_tail (H : PrefixIn μ Bd sc χ K D) {M : ℝ} (hM : 0 ≤ M) :
    ∃ C a b : ℝ, 1 ≤ C ∧ 0 < a ∧ 0 < b ∧ ∀ i : ℕ,
      μ {ω | C * Real.exp (-a * i) < TmF Bd sc M i ω} ≤ ENNReal.ofReal (C * Real.exp (-b * i)) := by
  set lam := -χ with hlam
  have hlam0 : 0 < lam := by rw [hlam]; linarith [H.hχ]
  set η := lam / 8 with hη
  have hη0 : 0 < η := by positivity
  obtain ⟨CT, cT, hcT, hT⟩ := H.hT η hη0
  obtain ⟨CB, cB, hCB, hcB, hB⟩ := H.prefixB_mass hη0
  obtain ⟨CS, cS, hCS, hcS, hS⟩ := H.prefixS_mass hη0
  set CT' := max CT 0
  have hCT' : 0 ≤ CT' := le_max_right _ _
  have hD0 : 0 ≤ D := by linarith [H.hD]
  set Q1 := M * D * (2 * D + 1)
  have hQ1 : 0 ≤ Q1 := by positivity
  set a0 := 5 * lam / 8 with ha0
  have ha00 : 0 < a0 := by positivity
  set C := max 1 (max (Q1 * (Real.exp a0 * (2 / a0))) (CT' + CB + CS))
  set b := min cT (min cB cS)
  have hb : 0 < b := lt_min hcT (lt_min hcB hcS)
  refine ⟨C, a0 / 2, b, le_max_left _ _, by positivity, hb, fun i => ?_⟩
  set T1 := {ω | D * Real.exp ((χ + η) * (i : ℝ)) < Bd 0 i ω}
  set PB := {ω | ∃ t < i, D * Real.exp (η * (i : ℝ)) < Bd 0 t ω}
  set PS := {ω | ∃ t < i, η * (i : ℝ) < Real.log (1 + sc (0 + t) ω)}
  have hsub : {ω | C * Real.exp (-(a0 / 2) * (i : ℝ)) < TmF Bd sc M i ω} ⊆ T1 ∪ PB ∪ PS := by
    intro ω hω
    by_contra hno
    simp only [Set.mem_union, not_or] at hno
    obtain ⟨⟨h1, h3⟩, h4⟩ := hno
    have hA : Bd 0 i ω ≤ D * Real.exp ((χ + η) * (i : ℝ)) := not_lt.1 h1
    have hC : ∀ t < i, Bd 0 t ω ≤ D * Real.exp (η * (i : ℝ)) := fun t ht =>
      not_lt.1 fun h => h3 ⟨t, ht, h⟩
    have hS' : ∀ t < i, sc t ω ≤ Real.exp (η * (i : ℝ)) := fun t ht => by
      have h := not_lt.1 fun h => h4 ⟨t, ht, h⟩
      have h' := Real.exp_le_exp.2 h
      rw [zero_add, Real.exp_log (by linarith [H.hsc0 t ω])] at h'
      linarith
    set E := Real.exp ((χ + η) * (i : ℝ))
    set F := Real.exp (η * (i : ℝ))
    have hE1 : E ≤ 1 := Real.exp_le_one_iff.2 (mul_nonpos_of_nonpos_of_nonneg
      (by rw [hη, hlam]; linarith [H.hχ]) (Nat.cast_nonneg _))
    have hF1 : 1 ≤ F := Real.one_le_exp_iff.2 (by positivity)
    have hF2 : F ≤ F ^ 2 := by rw [sq]; exact le_mul_of_one_le_right (by linarith) hF1
    have hF21 : 1 ≤ F ^ 2 := hF1.trans hF2
    have hsum : ∑ t ∈ Finset.range i, sc t ω * Bd 0 t ω ≤ i * (F * (D * F)) := by
      have : ∑ t ∈ Finset.range i, sc t ω * Bd 0 t ω ≤ ∑ _t ∈ Finset.range i, F * (D * F) :=
        Finset.sum_le_sum fun t ht => mul_le_mul (hS' t (Finset.mem_range.1 ht))
          (hC t (Finset.mem_range.1 ht)) (H.hBd0 _ _ _) (by positivity)
      simpa [Finset.sum_const, Finset.card_range] using this
    have hI1 : (1 : ℝ) ≤ (i : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) i]
    have hTm : TmF Bd sc M i ω ≤ E * F ^ 2 * ((i : ℝ) + 1) * Q1 := by
      have hs0 : 0 ≤ ∑ t ∈ Finset.range i, sc t ω * Bd 0 t ω :=
        Finset.sum_nonneg fun t _ => mul_nonneg (H.hsc0 _ _) (H.hBd0 _ _ _)
      have e1 : TmF Bd sc M i ω ≤ M * (D * E) * (D * E + i * (F * (D * F)) + 1) := by
        unfold TmF
        exact mul_le_mul (mul_le_mul_of_nonneg_left hA hM) (add_le_add (add_le_add hA hsum)
          le_rfl) (by have := H.hBd0 0 i ω; positivity) (by positivity)
      refine e1.trans ?_
      have i1 : D * E ≤ D * F ^ 2 * ((i : ℝ) + 1) :=
        (mul_le_mul_of_nonneg_left (hE1.trans hF21) hD0).trans
          (le_mul_of_one_le_right (by positivity) hI1)
      have i2 : (i : ℝ) * (F * (D * F)) ≤ D * F ^ 2 * ((i : ℝ) + 1) := by
        have : (i : ℝ) * (F * (D * F)) = D * F ^ 2 * i := by ring
        rw [this]; exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      have i3 : (1 : ℝ) ≤ F ^ 2 * ((i : ℝ) + 1) := by nlinarith
      calc M * (D * E) * (D * E + i * (F * (D * F)) + 1)
          ≤ M * (D * E) * (D * F ^ 2 * ((i : ℝ) + 1) + D * F ^ 2 * ((i : ℝ) + 1) +
              F ^ 2 * ((i : ℝ) + 1)) :=
            mul_le_mul_of_nonneg_left (add_le_add (add_le_add i1 i2) i3)
              (by have := (Real.exp_pos ((χ + η) * (i : ℝ))).le; positivity)
        _ = E * F ^ 2 * ((i : ℝ) + 1) * Q1 := by ring
    have hEF : E * F ^ 2 = Real.exp (-a0 * (i : ℝ)) := by
      rw [sq, ← Real.exp_add, ← Real.exp_add]; congr 1; rw [ha0, hη, hlam]; ring
    have hdec := nat_mul_exp_le ha00 (i + 1)
    have hfin : TmF Bd sc M i ω ≤ C * Real.exp (-(a0 / 2) * (i : ℝ)) := by
      refine hTm.trans ?_
      rw [hEF]
      have e2 : Real.exp (-a0 * (i : ℝ)) * ((i : ℝ) + 1) =
          Real.exp a0 * (((i + 1 : ℕ) : ℝ) * Real.exp (-a0 * ((i + 1 : ℕ) : ℝ))) := by
        have : Real.exp (-a0 * (i : ℝ)) = Real.exp a0 * Real.exp (-a0 * ((i + 1 : ℕ) : ℝ)) := by
          rw [← Real.exp_add]; congr 1; push_cast; ring
        rw [this]; push_cast; ring
      have e3 : Real.exp (-(a0 / 2) * ((i + 1 : ℕ) : ℝ)) ≤ Real.exp (-(a0 / 2) * (i : ℝ)) :=
        Real.exp_le_exp.2 (by push_cast; nlinarith)
      calc Real.exp (-a0 * (i : ℝ)) * ((i : ℝ) + 1) * Q1
          = Q1 * (Real.exp a0 * (((i + 1 : ℕ) : ℝ) * Real.exp (-a0 * ((i + 1 : ℕ) : ℝ)))) := by
            rw [e2]; ring
        _ ≤ Q1 * (Real.exp a0 * (2 / a0 * Real.exp (-(a0 / 2) * (i : ℝ)))) := by
            exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
              (hdec.trans (mul_le_mul_of_nonneg_left e3 (by positivity))) (Real.exp_pos _).le) hQ1
        _ = Q1 * (Real.exp a0 * (2 / a0)) * Real.exp (-(a0 / 2) * (i : ℝ)) := by ring
        _ ≤ C * Real.exp (-(a0 / 2) * (i : ℝ)) :=
          mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _))
            (Real.exp_pos _).le
    exact absurd hω (not_lt.2 hfin)
  have hl0 : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg _
  have hbT : b ≤ cT := min_le_left _ _
  have hbB : b ≤ cB := (min_le_right cT (min cB cS)).trans (min_le_left cB cS)
  have hbS : b ≤ cS := (min_le_right cT (min cB cS)).trans (min_le_right cB cS)
  have hm1 : μ T1 ≤ ENNReal.ofReal (CT' * Real.exp (-b * (i : ℝ))) :=
    (hT 0 i).trans (ENNReal.ofReal_le_ofReal (mul_le_mul (le_max_left _ _)
      (Real.exp_le_exp.2 (by nlinarith)) (Real.exp_pos _).le hCT'))
  have hm3 : μ PB ≤ ENNReal.ofReal (CB * Real.exp (-b * (i : ℝ))) :=
    (hB 0 i i le_rfl).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.2 (by nlinarith)) hCB))
  have hm4 : μ PS ≤ ENNReal.ofReal (CS * Real.exp (-b * (i : ℝ))) :=
    (hS 0 i i le_rfl).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.2 (by nlinarith)) hCS))
  calc μ {ω | C * Real.exp (-(a0 / 2) * (i : ℝ)) < TmF Bd sc M i ω}
      ≤ μ T1 + μ PB + μ PS := (measure_mono hsub).trans
        ((measure_union_le _ _).trans (add_le_add (measure_union_le _ _) le_rfl))
    _ ≤ ENNReal.ofReal (CT' * Real.exp (-b * (i : ℝ))) +
        ENNReal.ofReal (CB * Real.exp (-b * (i : ℝ))) +
        ENNReal.ofReal (CS * Real.exp (-b * (i : ℝ))) := by gcongr
    _ = ENNReal.ofReal ((CT' + CB + CS) * Real.exp (-b * (i : ℝ))) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1; ring
    _ ≤ ENNReal.ofReal (C * Real.exp (-b * (i : ℝ))) :=
        ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
          ((le_max_right _ _).trans (le_max_right _ _)) (Real.exp_pos _).le)

lemma DlF_nonneg (H : PrefixIn μ Bd sc χ K D) (i m : ℕ) (ω : Ω) : 0 ≤ DlF K Bd sc i m ω := by
  have hK0 : 0 ≤ K := by linarith [H.hK]
  have := H.hBd0 m (i - m) ω; have := H.hBd0 (m + 1) (i - m - 1) ω; have := H.hsc0 m ω
  have : 0 ≤ ∑ t ∈ Finset.range (i - m - 1), sc (m + 1 + t) ω * Bd (m + 1) t ω :=
    Finset.sum_nonneg fun t _ => mul_nonneg (H.hsc0 _ _) (H.hBd0 _ _ _)
  unfold DlF; positivity

lemma TmF_nonneg (H : PrefixIn μ Bd sc χ K D) {M : ℝ} (hM : 0 ≤ M) (i : ℕ) (ω : Ω) :
    0 ≤ TmF Bd sc M i ω := by
  have := H.hBd0 0 i ω
  have : 0 ≤ ∑ t ∈ Finset.range i, sc t ω * Bd 0 t ω :=
    Finset.sum_nonneg fun t _ => mul_nonneg (H.hsc0 _ _) (H.hBd0 _ _ _)
  unfold TmF; positivity

/-- **crude moments** (tex 2042–2048: "an inverse on a segment of length `l` has `J` norm at
most `C r^{-2} e^{3l}` … quotient norms are at most `e^l`, and the single step has the same
polynomial bound"): here the Hodge bound for the absolute steps and the fractional moments of the
one-step shears (Lemma 5.2) -/
lemma crude_mom (H : PrefixIn μ Bd sc χ K D) [IsProbabilityMeasure μ] {M : ℝ} (hM : 0 ≤ M) :
    ∃ p₀ C A : ℝ, 0 < p₀ ∧ p₀ ≤ 1 ∧ 1 ≤ C ∧ 0 ≤ A ∧
      (∀ i m : ℕ, m < i → ∫⁻ ω, ENNReal.ofReal (DlF K Bd sc i m ω) ^ p₀ ∂μ ≤
        ENNReal.ofReal (C * Real.exp (A * (i - m : ℕ)))) ∧
      ∀ i : ℕ, ∫⁻ ω, ENNReal.ofReal (TmF Bd sc M i ω) ^ p₀ ∂μ ≤
        ENNReal.ofReal (C * Real.exp (A * i)) := by
  obtain ⟨CS, cS, hcS, hS⟩ := H.hS
  set CS' := max CS 0
  set p₀ := min 1 (cS / 2) with hp₀
  have hp₀0 : 0 < p₀ := lt_min one_pos (by positivity)
  have hp₀1 : p₀ ≤ 1 := min_le_left _ _
  have hp₀c : p₀ < cS := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  set Mom := 1 + CS' * Real.exp p₀ / (1 - Real.exp (p₀ - cS))
  have hq1 : Real.exp (p₀ - cS) < 1 := Real.exp_lt_one_iff.2 (by linarith)
  have hMom : 1 ≤ Mom := le_add_of_nonneg_right (div_nonneg (by positivity) (by linarith))
  have hmom1 : ∀ t, ∫⁻ ω, ENNReal.ofReal ((1 + sc t ω) ^ p₀) ∂μ ≤ ENNReal.ofReal Mom :=
    fun t => lintegral_rpow_le_of_logTail μ (H.hscm t) (H.hsc0 t) (le_max_right _ _) hp₀0 hp₀c
      fun s hs => (hS t s hs).trans (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le))
  have hK0 : 0 ≤ K := by linarith [H.hK]
  have hD0 : 0 ≤ D := by linarith [H.hD]
  set C := 2 * (M + 1) * K ^ 2 * D ^ 2 * Mom
  have hC1 : 1 ≤ C := by
    have h1 : 1 ≤ K ^ 2 := one_le_pow₀ H.hK
    have h2 : 1 ≤ D ^ 2 := one_le_pow₀ H.hD
    have : 1 ≤ (M + 1) * K ^ 2 * D ^ 2 * Mom := by
      have := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_left hM) h1) h2) hMom
      linarith
    simp only [C]; nlinarith
  set A := 2 * Real.log K + 1
  have hlogK : 0 ≤ Real.log K := Real.log_nonneg H.hK
  -- a generic estimate: `ofReal f ≤ ofReal c₀ * ∑_{t<L} ofReal (1 + sc (s+t))` a.e.
  have hgen : ∀ (f : Ω → ℝ) (c₀ : ℝ) (s L : ℕ), Measurable f → 1 ≤ c₀ →
      (∀ᵐ ω ∂μ, f ω ≤ c₀ * ∑ t ∈ Finset.range L, (1 + sc (s + t) ω)) →
      ∫⁻ ω, ENNReal.ofReal (f ω) ^ p₀ ∂μ ≤ ENNReal.ofReal (c₀ * L * Mom) := by
    intro f c₀ s L hf hc₀ hle
    have hc0 : 0 ≤ c₀ := by linarith
    calc ∫⁻ ω, ENNReal.ofReal (f ω) ^ p₀ ∂μ
        ≤ ∫⁻ ω, ENNReal.ofReal c₀ * ∑ t ∈ Finset.range L,
            ENNReal.ofReal ((1 + sc (s + t) ω) ^ p₀) ∂μ := by
          refine lintegral_mono_ae (hle.mono fun ω hω => ?_)
          have hs0 : ∀ t, 0 ≤ 1 + sc (s + t) ω := fun t => by linarith [H.hsc0 (s + t) ω]
          calc ENNReal.ofReal (f ω) ^ p₀
              ≤ ENNReal.ofReal (c₀ * ∑ t ∈ Finset.range L, (1 + sc (s + t) ω)) ^ p₀ :=
                ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hω) hp₀0.le
            _ = ENNReal.ofReal c₀ ^ p₀ *
                (∑ t ∈ Finset.range L, ENNReal.ofReal (1 + sc (s + t) ω)) ^ p₀ := by
                rw [ENNReal.ofReal_mul hc0, ENNReal.ofReal_sum_of_nonneg fun t _ => hs0 t,
                  ENNReal.mul_rpow_of_nonneg _ _ hp₀0.le]
            _ ≤ ENNReal.ofReal c₀ * ∑ t ∈ Finset.range L,
                ENNReal.ofReal (1 + sc (s + t) ω) ^ p₀ := by
                refine mul_le_mul' ?_ (ENNReal.rpow_sum_le_sum_rpow _ _ hp₀0 hp₀1)
                rw [ENNReal.ofReal_rpow_of_nonneg hc0 hp₀0.le]
                exact ENNReal.ofReal_le_ofReal (Real.rpow_le_self_of_one_le hc₀ hp₀1)
            _ = _ := by
                congr 1
                exact Finset.sum_congr rfl fun t _ =>
                  ENNReal.ofReal_rpow_of_nonneg (hs0 t) hp₀0.le
      _ = ENNReal.ofReal c₀ * ∑ t ∈ Finset.range L,
            ∫⁻ ω, ENNReal.ofReal ((1 + sc (s + t) ω) ^ p₀) ∂μ := by
          have hm : ∀ t, Measurable fun ω => ENNReal.ofReal ((1 + sc (s + t) ω) ^ p₀) :=
            fun t => ENNReal.measurable_ofReal.comp ((measurable_const.add (H.hscm _)).pow_const _)
          rw [lintegral_const_mul _ (Finset.measurable_sum _ fun t _ => hm t),
            lintegral_finsetSum _ fun t _ => hm t]
      _ ≤ ENNReal.ofReal c₀ * ∑ _t ∈ Finset.range L, ENNReal.ofReal Mom := by
          gcongr with t; exact hmom1 _
      _ = ENNReal.ofReal (c₀ * L * Mom) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
            ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ← ENNReal.ofReal_mul hc0, mul_assoc]
  refine ⟨p₀, C, A, hp₀0, hp₀1, hC1, by positivity, fun i m hmi => ?_, fun i => ?_⟩
  · obtain ⟨l, rfl⟩ : ∃ l, i = m + (l + 1) := ⟨i - m - 1, by omega⟩
    rw [show m + (l + 1) - m = l + 1 by omega]
    set Q := D * K ^ (l + 1)
    have hQ1 : 1 ≤ Q := one_le_mul_of_one_le_of_one_le H.hD (one_le_pow₀ H.hK)
    have hc₀ : 1 ≤ 2 * K ^ 2 * Q ^ 2 := by
      have := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (n := 2) H.hK) (one_le_pow₀ (n := 2) hQ1)
      nlinarith
    refine (hgen _ _ m (l + 1) (H.measurable_DlF _ _) hc₀ ?_).trans ?_
    · filter_upwards [H.hH] with ω hω
      have hQt : ∀ t ≤ l + 1, ∀ s, Bd s t ω ≤ Q := fun t ht s =>
        (hω s t).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ H.hK ht) hD0)
      simp only [DlF, show m + (l + 1) - m = l + 1 by omega, Nat.add_sub_cancel]
      set S' := ∑ t ∈ Finset.range l, sc (m + 1 + t) ω
      have hS'0 : 0 ≤ S' := Finset.sum_nonneg fun t _ => H.hsc0 _ _
      have hsm := H.hsc0 m ω
      have hsum1 : ∑ t ∈ Finset.range l, sc (m + 1 + t) ω * Bd (m + 1) t ω ≤ Q * S' := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun t ht => by
          rw [mul_comm]; exact mul_le_mul_of_nonneg_right
            (hQt t (by have := Finset.mem_range.1 ht; omega) _) (H.hsc0 _ _)
      have hsplit : ∑ t ∈ Finset.range (l + 1), (1 + sc (m + t) ω) =
          (l + 1 : ℕ) + (sc m ω + S') := by
        rw [Finset.sum_range_succ', Finset.sum_add_distrib]
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, add_zero]
        rw [show (∑ t ∈ Finset.range l, sc (m + (t + 1)) ω) = S' from
          Finset.sum_congr rfl fun t _ => by rw [← add_assoc, add_right_comm]]
        push_cast; ring
      rw [hsplit]
      have hB1 := hQt (l + 1) le_rfl m
      have hB2 := hQt l (by omega) (m + 1)
      have hB10 := H.hBd0 m (l + 1) ω
      have hB20 := H.hBd0 (m + 1) l ω
      have hl1 : (1 : ℝ) ≤ ((l + 1 : ℕ) : ℝ) := by norm_cast; omega
      have hK1 := H.hK
      calc K * Bd m (l + 1) ω * (Bd (m + 1) l ω + K * sc m ω +
            ∑ t ∈ Finset.range l, sc (m + 1 + t) ω * Bd (m + 1) t ω) +
            K * sc m ω * Bd (m + 1) l ω
          ≤ K * Q * (Q + K * sc m ω + Q * S') + K * sc m ω * Q := by
            have hX : 0 ≤ Bd (m + 1) l ω + K * sc m ω +
                ∑ t ∈ Finset.range l, sc (m + 1 + t) ω * Bd (m + 1) t ω := by
              have : 0 ≤ ∑ t ∈ Finset.range l, sc (m + 1 + t) ω * Bd (m + 1) t ω :=
                Finset.sum_nonneg fun t _ => mul_nonneg (H.hsc0 _ _) (H.hBd0 _ _ _)
              positivity
            exact add_le_add (mul_le_mul (mul_le_mul_of_nonneg_left hB1 hK0)
              (add_le_add (add_le_add hB2 le_rfl) hsum1) hX (by positivity))
              (mul_le_mul_of_nonneg_left hB2 (by positivity))
        _ ≤ 2 * K ^ 2 * Q ^ 2 * (1 + (sc m ω + S')) := by
          have e1 : K * Q * Q ≤ K ^ 2 * Q ^ 2 := by nlinarith
          have e2 : K * Q * (K * sc m ω) ≤ K ^ 2 * Q ^ 2 * sc m ω := by
            have : K * Q * (K * sc m ω) = K ^ 2 * Q * sc m ω := by ring
            rw [this]
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
              (by nlinarith) (by positivity)) hsm
          have e3 : K * Q * (Q * S') ≤ K ^ 2 * Q ^ 2 * S' := by
            have : K * Q * (Q * S') = K * Q ^ 2 * S' := by ring
            rw [this]
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by nlinarith)
              (by positivity)) hS'0
          have e4 : K * sc m ω * Q ≤ K ^ 2 * Q ^ 2 * sc m ω := by
            have : K * sc m ω * Q = K * Q * sc m ω := by ring
            rw [this]
            exact mul_le_mul_of_nonneg_right (by nlinarith) hsm
          nlinarith
        _ ≤ 2 * K ^ 2 * Q ^ 2 * (((l + 1 : ℕ) : ℝ) + (sc m ω + S')) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    · refine ENNReal.ofReal_le_ofReal ?_
      have hKl : K ^ (2 * (l + 1)) = Real.exp (2 * Real.log K * ((l + 1 : ℕ) : ℝ)) := by
        rw [← Real.exp_log (by linarith [H.hK] : (0 : ℝ) < K), ← Real.exp_natCast_mul,
          Real.exp_log (by linarith [H.hK] : (0 : ℝ) < K)]
        congr 1; push_cast; ring
      have hle : ((l + 1 : ℕ) : ℝ) ≤ Real.exp ((l + 1 : ℕ) : ℝ) := by
        have := Real.add_one_le_exp ((l + 1 : ℕ) : ℝ); linarith
      calc 2 * K ^ 2 * Q ^ 2 * ((l + 1 : ℕ) : ℝ) * Mom
          = 2 * K ^ 2 * D ^ 2 * Mom * (K ^ (2 * (l + 1)) * ((l + 1 : ℕ) : ℝ)) := by
            simp only [Q]; ring
        _ ≤ 2 * K ^ 2 * D ^ 2 * Mom * (Real.exp (2 * Real.log K * ((l + 1 : ℕ) : ℝ)) *
            Real.exp ((l + 1 : ℕ) : ℝ)) := by
            rw [hKl]; gcongr
        _ ≤ C * Real.exp (A * ((l + 1 : ℕ) : ℝ)) := by
            rw [← Real.exp_add]
            have : 2 * Real.log K * ((l + 1 : ℕ) : ℝ) + ((l + 1 : ℕ) : ℝ) =
                A * ((l + 1 : ℕ) : ℝ) := by simp only [A]; ring
            rw [this]
            refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
            simp only [C]
            have : 0 ≤ K ^ 2 * D ^ 2 * Mom := by positivity
            nlinarith
  · set Q := D * K ^ i
    have hQ1 : 1 ≤ Q := one_le_mul_of_one_le_of_one_le H.hD (one_le_pow₀ H.hK)
    have hc₀ : 1 ≤ 2 * (M + 1) * Q ^ 2 := by
      have := one_le_pow₀ (n := 2) hQ1
      nlinarith
    refine (hgen _ _ 0 (i + 1) (H.measurable_TmF M i) hc₀ ?_).trans ?_
    · filter_upwards [H.hH] with ω hω
      have hQt : ∀ t ≤ i, Bd 0 t ω ≤ Q := fun t ht =>
        (hω 0 t).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ H.hK ht) hD0)
      unfold TmF
      set S' := ∑ t ∈ Finset.range i, sc t ω
      have hS'0 : 0 ≤ S' := Finset.sum_nonneg fun t _ => H.hsc0 _ _
      have hsum1 : ∑ t ∈ Finset.range i, sc t ω * Bd 0 t ω ≤ Q * S' := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun t ht => by
          rw [mul_comm]; exact mul_le_mul_of_nonneg_right
            (hQt t (Finset.mem_range.1 ht).le) (H.hsc0 _ _)
      have hsplit : 1 + S' ≤ ∑ t ∈ Finset.range (i + 1), (1 + sc (0 + t) ω) := by
        rw [Finset.sum_range_succ, Finset.sum_add_distrib]
        simp only [zero_add, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
        have := H.hsc0 i ω
        have : (0 : ℝ) ≤ i := Nat.cast_nonneg i
        linarith
      have hB := hQt i le_rfl
      have hB0 := H.hBd0 0 i ω
      calc M * Bd 0 i ω * (Bd 0 i ω + ∑ t ∈ Finset.range i, sc t ω * Bd 0 t ω + 1)
          ≤ M * Q * (Q + Q * S' + 1) := by
            have hX : 0 ≤ Bd 0 i ω + ∑ t ∈ Finset.range i, sc t ω * Bd 0 t ω + 1 := by
              have : 0 ≤ ∑ t ∈ Finset.range i, sc t ω * Bd 0 t ω :=
                Finset.sum_nonneg fun t _ => mul_nonneg (H.hsc0 _ _) (H.hBd0 _ _ _)
              positivity
            exact mul_le_mul (mul_le_mul_of_nonneg_left hB hM)
              (add_le_add (add_le_add hB hsum1) le_rfl) hX (by positivity)
        _ ≤ M * Q * (2 * Q * (1 + S')) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ Q) hS'0]
        _ ≤ 2 * (M + 1) * Q ^ 2 * (1 + S') := by
            have : M * Q * (2 * Q * (1 + S')) = 2 * M * Q ^ 2 * (1 + S') := by ring
            rw [this]
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith)
              (by positivity)) (by positivity)
        _ ≤ 2 * (M + 1) * Q ^ 2 * ∑ t ∈ Finset.range (i + 1), (1 + sc (0 + t) ω) :=
          mul_le_mul_of_nonneg_left hsplit (by positivity)
    · refine ENNReal.ofReal_le_ofReal ?_
      have hKl : K ^ (2 * i) = Real.exp (2 * Real.log K * (i : ℝ)) := by
        rw [← Real.exp_log (by linarith [H.hK] : (0 : ℝ) < K), ← Real.exp_natCast_mul,
          Real.exp_log (by linarith [H.hK] : (0 : ℝ) < K)]
        congr 1; push_cast; ring
      have hle : ((i + 1 : ℕ) : ℝ) ≤ Real.exp (i : ℝ) := by
        have := Real.add_one_le_exp (i : ℝ); push_cast; linarith
      calc 2 * (M + 1) * Q ^ 2 * ((i + 1 : ℕ) : ℝ) * Mom
          = 2 * (M + 1) * D ^ 2 * Mom * (K ^ (2 * i) * ((i + 1 : ℕ) : ℝ)) := by
            simp only [Q]; ring
        _ ≤ 2 * (M + 1) * D ^ 2 * Mom * (Real.exp (2 * Real.log K * (i : ℝ)) *
            Real.exp (i : ℝ)) := by rw [hKl]; gcongr
        _ ≤ C * Real.exp (A * i) := by
            rw [← Real.exp_add]
            have : 2 * Real.log K * (i : ℝ) + (i : ℝ) = A * i := by simp only [A]; ring
            rw [this]
            refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
            simp only [C]
            have h1 : 1 ≤ K ^ 2 := one_le_pow₀ H.hK
            have : 0 ≤ 2 * (M + 1) * D ^ 2 * Mom := by positivity
            nlinarith

/-- **Lemma 5.8, (5.9), relative row, abstract form**: a uniformly bounded fractional moment of
the bound `SF` for the norm of the pulled-back splitting (`SegData.N_le`).  The increments are
the `Δ_l` of the paper with exponential tails (`Dl_tail`) and crude moments (`crude_mom`); the
terminal correction is one more term (`Tm_tail`); `exists_fractional_moment` (Hölder,
subadditivity of `x^p`). -/
theorem moment (H : PrefixIn μ Bd sc χ K D) [IsProbabilityMeasure μ] {M : ℝ} (hM : 0 ≤ M) :
    ∃ p C : ℝ, 0 < p ∧ p ≤ 1 ∧ 0 ≤ C ∧
      ∀ i : ℕ, ∫⁻ ω, ENNReal.ofReal (SF K Bd sc M i ω) ^ p ∂μ ≤ ENNReal.ofReal C := by
  obtain ⟨C1, a1, b1, hC1, ha1, hb1, hDl⟩ := H.Dl_tail
  obtain ⟨C2, a2, b2, hC2, ha2, hb2, hTm⟩ := H.Tm_tail hM
  obtain ⟨p₀, C3, A, hp₀, hp₀1, hC3, hA, hmD, hmT⟩ := H.crude_mom hM
  set Kf := max C1 (max C2 (C3 * Real.exp A))
  have hKf : 1 ≤ Kf := hC1.trans (le_max_left _ _)
  have hC1K : C1 ≤ Kf := le_max_left _ _
  have hC2K : C2 ≤ Kf := (le_max_left _ _).trans (le_max_right _ _)
  have hC3K : C3 * Real.exp A ≤ Kf := (le_max_right _ _).trans (le_max_right _ _)
  have hC3K' : C3 ≤ Kf := (le_mul_of_one_le_right (by linarith) (Real.one_le_exp_iff.2 hA)).trans
    hC3K
  set a := min a1 a2
  set b := min b1 b2
  have ha : 0 < a := lt_min ha1 ha2
  have hb : 0 < b := lt_min hb1 hb2
  obtain ⟨p, Cf, hp, hp1, -, hCf, hmain⟩ := exists_fractional_moment hKf ha hb hA hp₀
  refine ⟨p, 1 + Cf, hp, hp1, by linarith, fun i => ?_⟩
  set Δ : ℕ → Ω → ℝ≥0∞ := fun l ω =>
    if l < i then ENNReal.ofReal (DlF K Bd sc i (i - 1 - l) ω)
    else ENNReal.ofReal (TmF Bd sc M i ω) with hΔ
  have hΔm : ∀ l, Measurable (Δ l) := fun l => by
    simp only [hΔ]
    split_ifs
    · exact ENNReal.measurable_ofReal.comp (H.measurable_DlF _ _)
    · exact ENNReal.measurable_ofReal.comp (H.measurable_TmF _ _)
  have hexp_le : ∀ (c c' : ℝ) (x : ℕ), c' ≤ c → Real.exp (-c * x) ≤ Real.exp (-c' * x) :=
    fun c c' x hcc => Real.exp_le_exp.2 (by nlinarith [Nat.cast_nonneg (α := ℝ) x])
  have htail : ∀ l, l < i + 1 → μ {ω | ENNReal.ofReal (Kf * Real.exp (-a * l)) < Δ l ω} ≤
      ENNReal.ofReal (Kf * Real.exp (-b * l)) := by
    intro l hl
    by_cases hli : l < i
    · have hm : i - 1 - l < i := by omega
      have hdist : i - (i - 1 - l) = l + 1 := by omega
      have h := hDl i (i - 1 - l) hm
      rw [hdist] at h
      refine le_trans (measure_mono fun ω hω => ?_) (h.trans (ENNReal.ofReal_le_ofReal ?_))
      · have hω' : ENNReal.ofReal (Kf * Real.exp (-a * l)) <
            ENNReal.ofReal (DlF K Bd sc i (i - 1 - l) ω) := by
          simpa [hΔ, hli] using hω
        rw [ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity)] at hω'
        refine lt_of_le_of_lt ?_ hω'
        refine mul_le_mul hC1K ((Real.exp_le_exp.2 ?_)) (Real.exp_pos _).le (by linarith)
        have : a ≤ a1 := min_le_left _ _
        push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) l]
      · refine mul_le_mul hC1K (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le (by linarith)
        have : b ≤ b1 := min_le_left _ _
        push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) l]
    · have hli' : l = i := by omega
      subst hli'
      refine le_trans (measure_mono fun ω hω => ?_) ((hTm l).trans (ENNReal.ofReal_le_ofReal ?_))
      · have hω' : ENNReal.ofReal (Kf * Real.exp (-a * l)) <
            ENNReal.ofReal (TmF Bd sc M l ω) := by
          simpa [hΔ, hli] using hω
        rw [ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity)] at hω'
        exact lt_of_le_of_lt (mul_le_mul hC2K (hexp_le _ _ _ (min_le_right _ _)) (Real.exp_pos _).le
          (by linarith)) hω'
      · exact mul_le_mul hC2K (hexp_le _ _ _ (min_le_right _ _)) (Real.exp_pos _).le (by linarith)
  have hmom : ∀ l, l < i + 1 → ∫⁻ ω, Δ l ω ^ p₀ ∂μ ≤ ENNReal.ofReal (Kf * Real.exp (A * l)) := by
    intro l hl
    by_cases hli : l < i
    · have hm : i - 1 - l < i := by omega
      have hdist : i - (i - 1 - l) = l + 1 := by omega
      have h := hmD i (i - 1 - l) hm
      rw [hdist] at h
      have e : ∫⁻ ω, Δ l ω ^ p₀ ∂μ =
          ∫⁻ ω, ENNReal.ofReal (DlF K Bd sc i (i - 1 - l) ω) ^ p₀ ∂μ := by
        simp [hΔ, hli]
      rw [e]
      refine h.trans (ENNReal.ofReal_le_ofReal ?_)
      have : Real.exp (A * ((l + 1 : ℕ) : ℝ)) = Real.exp A * Real.exp (A * l) := by
        rw [← Real.exp_add]; congr 1; push_cast; ring
      rw [this, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right hC3K (Real.exp_pos _).le
    · have hli' : l = i := by omega
      subst hli'
      have e : ∫⁻ ω, Δ l ω ^ p₀ ∂μ = ∫⁻ ω, ENNReal.ofReal (TmF Bd sc M l ω) ^ p₀ ∂μ := by
        simp [hΔ]
      rw [e]
      exact (hmT l).trans (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right hC3K' (Real.exp_pos _).le))
  have hsum := hmain μ (i + 1) Δ hΔm htail hmom
  have hS : ∀ ω, ENNReal.ofReal (SF K Bd sc M i ω) =
      1 + ∑ l ∈ Finset.range (i + 1), Δ l ω := by
    intro ω
    have e1 : ∑ l ∈ Finset.range (i + 1), Δ l ω =
        ∑ m ∈ Finset.range i, ENNReal.ofReal (DlF K Bd sc i m ω) +
          ENNReal.ofReal (TmF Bd sc M i ω) := by
      rw [Finset.sum_range_succ]
      congr 1
      · rw [← Finset.sum_range_reflect]
        refine Finset.sum_congr rfl fun l hl => ?_
        have hl' := Finset.mem_range.1 hl
        simp only [hΔ, show i - 1 - l < i by omega, ite_true]
        congr 2; omega
      · simp [hΔ]
    rw [e1, SF, ENNReal.ofReal_add (add_nonneg zero_le_one
      (Finset.sum_nonneg fun m _ => H.DlF_nonneg i m ω)) (H.TmF_nonneg hM i ω),
      ENNReal.ofReal_add zero_le_one (Finset.sum_nonneg fun m _ => H.DlF_nonneg i m ω),
      ENNReal.ofReal_one, ENNReal.ofReal_sum_of_nonneg fun m _ => H.DlF_nonneg i m ω, add_assoc]
  calc ∫⁻ ω, ENNReal.ofReal (SF K Bd sc M i ω) ^ p ∂μ
      = ∫⁻ ω, (1 + ∑ l ∈ Finset.range (i + 1), Δ l ω) ^ p ∂μ := by simp_rw [hS]
    _ ≤ ∫⁻ ω, (1 + (∑ l ∈ Finset.range (i + 1), Δ l ω) ^ p) ∂μ := by
        refine lintegral_mono fun ω => ?_
        refine (ENNReal.rpow_add_le_add_rpow _ _ hp.le hp1).trans ?_
        rw [ENNReal.one_rpow]
    _ = 1 + ∫⁻ ω, (∑ l ∈ Finset.range (i + 1), Δ l ω) ^ p ∂μ := by
        rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, one_mul]
    _ ≤ 1 + ENNReal.ofReal Cf := add_le_add le_rfl hsum
    _ = ENNReal.ofReal (1 + Cf) := by rw [ENNReal.ofReal_add zero_le_one hCf, ENNReal.ofReal_one]

/-- **Lemma 5.8, (5.10), relative row, abstract form** ("For a cut at `R` there is an exact
identity `T_R S^{[j]} = S^{[j-R]} T̄_R` … The quotient factor is at most `e^{(χ+ε/2)R}`, with
exponential exceptions. The other factor exceeds `e^{εR/2}` with probability at most
`C_M e^{-pεR/2}`, by (5.9). No independence at the cut was used", tex 2054–2063): the product of
the bound `SF` at the cut and of the transport bound of `E_n` over the remaining `R` steps
exceeds `e^{(χ+ε)R}` with exponentially small probability, uniformly in the cut. -/
theorem cut_tail (H : PrefixIn μ Bd sc χ K D) [IsProbabilityMeasure μ] {M : ℝ} (hM : 0 ≤ M)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C c : ℝ, 0 < c ∧ ∀ i R : ℕ,
      μ {ω | Real.exp ((χ + ε) * R) < SF K Bd sc M i ω * Bd i R ω} ≤
        ENNReal.ofReal (C * Real.exp (-c * R)) := by
  obtain ⟨p, Cm, hp, -, hCm, hmom⟩ := H.moment hM
  obtain ⟨CT, cT, hcT, hT⟩ := H.hT (ε / 2) (by positivity)
  set CT' := max CT 0
  have hD0 : 0 < D := by linarith [H.hD]
  refine ⟨CT' + Cm * D ^ p, min cT (p * ε / 2), lt_min hcT (by positivity), fun i R => ?_⟩
  set t := Real.exp (ε / 2 * R) / D
  have ht : 0 < t := div_pos (Real.exp_pos _) hD0
  have hsub : {ω | Real.exp ((χ + ε) * R) < SF K Bd sc M i ω * Bd i R ω} ⊆
      {ω | D * Real.exp ((χ + ε / 2) * R) < Bd i R ω} ∪
        {ω | ENNReal.ofReal t < ENNReal.ofReal (SF K Bd sc M i ω)} := by
    intro ω hω
    by_contra hno
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_lt] at hno
    obtain ⟨h1, h2⟩ := hno
    rw [ENNReal.ofReal_le_ofReal_iff ht.le] at h2
    have hS0 : 0 ≤ SF K Bd sc M i ω := by
      unfold SF
      have := Finset.sum_nonneg fun m (_ : m ∈ Finset.range i) => H.DlF_nonneg i m ω
      have := H.TmF_nonneg hM i ω
      positivity
    have : SF K Bd sc M i ω * Bd i R ω ≤ t * (D * Real.exp ((χ + ε / 2) * R)) :=
      mul_le_mul h2 h1 (H.hBd0 _ _ _) ht.le
    have e : t * (D * Real.exp ((χ + ε / 2) * R)) = Real.exp ((χ + ε) * R) := by
      have e' : Real.exp (ε / 2 * R) / D * (D * Real.exp ((χ + ε / 2) * R)) =
          Real.exp (ε / 2 * R) * Real.exp ((χ + ε / 2) * R) := by field_simp
      simp only [t]
      rw [e', ← Real.exp_add]
      congr 1; ring
    have hω' : Real.exp ((χ + ε) * R) < SF K Bd sc M i ω * Bd i R ω := hω
    linarith
  have hm1 : μ {ω | D * Real.exp ((χ + ε / 2) * R) < Bd i R ω} ≤
      ENNReal.ofReal (CT' * Real.exp (-min cT (p * ε / 2) * R)) :=
    (hT i R).trans (ENNReal.ofReal_le_ofReal (mul_le_mul (le_max_left _ _)
      (Real.exp_le_exp.2 (by nlinarith [min_le_left cT (p * ε / 2), Nat.cast_nonneg (α := ℝ) R]))
      (Real.exp_pos _).le (le_max_right _ _)))
  have hm2 := measure_gt_le_of_fractional_moment μ
    (ENNReal.measurable_ofReal.comp (H.measurable_SF M i)) hp (hmom i) ht
  have hm2' : Cm / t ^ p ≤ Cm * D ^ p * Real.exp (-min cT (p * ε / 2) * R) := by
    have htp : t ^ p = Real.exp (p * ε / 2 * R) / D ^ p := by
      simp only [t]
      rw [Real.div_rpow (Real.exp_pos _).le hD0.le, ← Real.exp_mul]
      congr 2; ring
    rw [htp, div_div_eq_mul_div, div_eq_mul_inv, ← Real.exp_neg]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
    nlinarith [min_le_right cT (p * ε / 2), Nat.cast_nonneg (α := ℝ) R]
  calc μ {ω | Real.exp ((χ + ε) * R) < SF K Bd sc M i ω * Bd i R ω}
      ≤ μ {ω | D * Real.exp ((χ + ε / 2) * R) < Bd i R ω} +
          μ {ω | ENNReal.ofReal t < ENNReal.ofReal (SF K Bd sc M i ω)} :=
        (measure_mono hsub).trans (measure_union_le _ _)
    _ ≤ ENNReal.ofReal (CT' * Real.exp (-min cT (p * ε / 2) * R)) +
          ENNReal.ofReal (Cm * D ^ p * Real.exp (-min cT (p * ε / 2) * R)) :=
        add_le_add hm1 (hm2.trans (ENNReal.ofReal_le_ofReal hm2'))
    _ = ENNReal.ofReal ((CT' + Cm * D ^ p) * Real.exp (-min cT (p * ε / 2) * R)) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring

end PrefixIn

end Prob

end RelPrefix58

/-! ## 5. The relative splitting on the stratum -/

namespace RelPrefix58

open Thm18 Dynamics Moduli

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)}

section Defs

variable (G : Cover (g := g) (κ := κ) μ) {n : ℕ}
  (P : unitAreaLocus A → Matrix (Fin (G.V.N - 2)) (Fin n) ℝ)

/-- the frame of `E_n` transported back `k` steps from the terminal point `Y`, in the Hodge
frames of the relative cocycle (`A(a_{-k}, Y) P(Y)`) -/
noncomputable def GY (k : ℕ) (Y : unitAreaLocus A) : Matrix (Fin (G.V.N - 2)) (Fin n) ℝ :=
  segProd (G.relCocycle.stepA Y) 0 k * P Y

/-- the explicit bound for the backward transport of `E_n` from the `k`-th earlier point over `l`
more steps (`majX`) -/
noncomputable def BdY (k l : ℕ) (Y : unitAreaLocus A) : ℝ :=
  entrySum (majX (GY G P k Y) (GY G P (k + l) Y))

/-- the norm of the `t`-th one-step shear along the backward orbit of `Y` -/
noncomputable def scY (t : ℕ) (Y : unitAreaLocus A) : ℝ := entrySum (G.relCocycle.stepC Y t)

/-- the quotient (dual Hodge) norm at `a_{-k} Y` of the class of `B/E_n` whose symplectic
pairing with the transported frame is `b` -/
noncomputable def qY (k : ℕ) (Y : unitAreaLocus A) (b : Fin n → ℝ) : ℝ :=
  Real.sqrt (qf ((GY G P k Y)ᵀ * GY G P k Y) b)

/-- the terminal splitting `σ_*` of the class with pairing `b`, read in `𝓑 = π⁻¹B`: the
Hodge-orthogonal (reference) representative `J P (PᵀP)⁻¹ b` in `B`, zero kernel coordinate, plus
a terminal correction `(P Hc b, Kc b) ∈ E_n ⊕ K` -/
noncomputable def termV (Hc : Matrix (Fin n) (Fin n) ℝ) (Kc : Matrix (Fin G.V.r) (Fin n) ℝ)
    (Y : unitAreaLocus A) (b : Fin n → ℝ) : Fin (G.V.N - 2 + G.V.r) → ℝ :=
  Fin.append (yv G.V.Jb (P Y) b + P Y *ᵥ (Hc *ᵥ b)) (Kc *ᵥ b)

/-- the norm at `a_{-i} Y` of the pulled-back terminal splitting -/
noncomputable def NY (Hc : unitAreaLocus A → Matrix (Fin n) (Fin n) ℝ)
    (Kc : unitAreaLocus A → Matrix (Fin G.V.r) (Fin n) ℝ) (i : ℕ) (Y : unitAreaLocus A)
    (b : Fin n → ℝ) : ℝ :=
  eucl (G.relCocycle.M (SL2.aSL (-(i : ℝ))) Y *ᵥ termV G P (Hc Y) (Kc Y) Y b)

/-- the Hodge constant of the unit step used here -/
noncomputable def KS : ℝ := 3 * ((G.V.N - 2 : ℕ) : ℝ) ^ 6 + 1

/-- the dimension constant of the majorant -/
noncomputable def DS : ℝ := ((G.V.N - 2 : ℕ) : ℝ) ^ 2 + 1

/-- **Lemma 5.8 (5.10), relative row, on the stratum** (the statement): the plane field `P` is
nondegenerate almost surely, and for every size `M` of a terminal correction and every slack
`ε > 0` there are `C, c > 0` such that for every terminal choice `σ_* = σ + (P Hc, Kc)` with
`‖(P Hc, Kc)‖ ≤ M` (in the quotient norm at the terminal point), every `j` and `R ≤ j`, outside
`ρ`-mass `C e^{-cR}`, `‖T_R S^{[j]}‖ ≤ e^{(χ+ε)R}`: the pulled-back splitting of every class,
transported to `a_{-(j-R)} Y`, has norm at most `e^{(χ+ε)R}` times its quotient norm at
`a_{-j} Y` ("For every `ε > 0` and `1 ≤ R ≤ j`, `ℙ_ρ{‖T_R S^{[j]}‖ > e^{(χ+ε)R}} ≤
C_{ε,M} e^{-c_ε R}`. The estimates are uniform over bounded terminal choices", tex 2003–2010) -/
def RelPrefixTail (ρ : Measure (unitAreaLocus A)) (χ : ℝ) : Prop :=
  (∀ᵐ Y ∂ρ, 0 < gramDet (P Y)) ∧
  ∀ M : ℝ, 0 ≤ M → ∀ ε : ℝ, 0 < ε → ∃ C c : ℝ, 0 < c ∧
    ∀ (Hc : unitAreaLocus A → Matrix (Fin n) (Fin n) ℝ)
      (Kc : unitAreaLocus A → Matrix (Fin G.V.r) (Fin n) ℝ),
      (∀ Y b, eucl (P Y *ᵥ (Hc Y *ᵥ b)) ≤ M * qY G P 0 Y b ∧
        eucl (Kc Y *ᵥ b) ≤ M * qY G P 0 Y b) →
      ∀ j R : ℕ, R ≤ j →
        ρ {Y | ∃ b : Fin n → ℝ,
          Real.exp ((χ + ε) * R) * qY G P j Y b < NY G P Hc Kc (j - R) Y b} ≤
          ENNReal.ofReal (C * Real.exp (-c * R))

end Defs

section Det

variable (G : Cover (g := g) (κ := κ) μ)

lemma stepA_symp (Y : unitAreaLocus A) (l : ℕ) :
    (G.relCocycle.stepA Y l)ᵀ * G.V.Jb * G.relCocycle.stepA Y l = G.V.Jb :=
  G.balCocycle_symp _ _

lemma entrySum_stepA_le (Y : unitAreaLocus A) (l : ℕ) :
    entrySum (G.relCocycle.stepA Y l) ≤ 3 * ((G.V.N - 2 : ℕ) : ℝ) ^ 2 := by
  calc entrySum (G.relCocycle.stepA Y l)
      ≤ ∑ _i : Fin (G.V.N - 2), ∑ _j : Fin (G.V.N - 2), (3 : ℝ) :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
          G.abs_balCocycle_aSL_le _ i j
    _ = 3 * ((G.V.N - 2 : ℕ) : ℝ) ^ 2 := by simp [Finset.sum_const, Finset.card_univ]; ring

lemma entrySum_Jb_le : entrySum G.V.Jb ≤ ((G.V.N - 2 : ℕ) : ℝ) ^ 2 := by
  have h1 : ∀ i j, |G.V.Jb i j| ≤ 1 := by
    intro i j
    have h := congrFun (congrFun G.V.Jb_orth j) j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq] at h
    have h2 : G.V.Jb i j * G.V.Jb i j ≤ 1 := by
      rw [← h]
      exact Finset.single_le_sum (f := fun k => G.V.Jb k j * G.V.Jb k j)
        (fun k _ => mul_self_nonneg _) (Finset.mem_univ i)
    rw [← abs_mul_abs_self] at h2
    nlinarith [abs_nonneg (G.V.Jb i j)]
  calc entrySum G.V.Jb ≤ ∑ _i : Fin (G.V.N - 2), ∑ _j : Fin (G.V.N - 2), (1 : ℝ) :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => h1 i j
    _ = ((G.V.N - 2 : ℕ) : ℝ) ^ 2 := by simp [Finset.sum_const, Finset.card_univ]; ring

lemma entrySum_transpose {a b : ℕ} (X : Matrix (Fin a) (Fin b) ℝ) :
    entrySum Xᵀ = entrySum X := by
  unfold entrySum; rw [Finset.sum_comm]; rfl

lemma inv_stepA_eq (Y : unitAreaLocus A) (l : ℕ) :
    (G.relCocycle.stepA Y l)⁻¹ = G.V.Jbᵀ * (G.relCocycle.stepA Y l)ᵀ * G.V.Jb := by
  refine Matrix.inv_eq_left_inv ?_
  calc G.V.Jbᵀ * (G.relCocycle.stepA Y l)ᵀ * G.V.Jb * G.relCocycle.stepA Y l
      = G.V.Jbᵀ * ((G.relCocycle.stepA Y l)ᵀ * G.V.Jb * G.relCocycle.stepA Y l) := by
        simp only [Matrix.mul_assoc]
    _ = 1 := by rw [stepA_symp, G.V.Jb_orth]

lemma KS_one_le : 1 ≤ KS G := by
  unfold KS; have := Nat.cast_nonneg (α := ℝ) (G.V.N - 2); nlinarith [pow_nonneg this 6]

lemma DS_one_le : 1 ≤ DS G := by unfold DS; nlinarith [sq_nonneg ((G.V.N - 2 : ℕ) : ℝ)]

lemma eucl_stepA_le (Y : unitAreaLocus A) (l : ℕ) (v : Fin (G.V.N - 2) → ℝ) :
    eucl (G.relCocycle.stepA Y l *ᵥ v) ≤ KS G * eucl v := by
  refine (eucl_mulVec_le _ _).trans (mul_le_mul_of_nonneg_right ?_ (eucl_nonneg _))
  refine (entrySum_stepA_le G Y l).trans ?_
  unfold KS
  have h26 : ((G.V.N - 2 : ℕ) : ℝ) ^ 2 ≤ ((G.V.N - 2 : ℕ) : ℝ) ^ 6 := by
    rcases Nat.eq_zero_or_pos (G.V.N - 2) with h | h
    · rw [h]; norm_num
    · exact pow_le_pow_right₀ (by exact_mod_cast h) (by norm_num)
  linarith

lemma eucl_inv_stepA_le (Y : unitAreaLocus A) (l : ℕ) (v : Fin (G.V.N - 2) → ℝ) :
    eucl ((G.relCocycle.stepA Y l)⁻¹ *ᵥ v) ≤ KS G * eucl v := by
  rw [inv_stepA_eq]
  refine (eucl_mulVec_le _ _).trans (mul_le_mul_of_nonneg_right ?_ (eucl_nonneg _))
  have hd := Nat.cast_nonneg (α := ℝ) (G.V.N - 2)
  calc entrySum (G.V.Jbᵀ * (G.relCocycle.stepA Y l)ᵀ * G.V.Jb)
      ≤ entrySum (G.V.Jbᵀ * (G.relCocycle.stepA Y l)ᵀ) * entrySum G.V.Jb := entrySum_mul_le _ _
    _ ≤ (entrySum G.V.Jbᵀ * entrySum (G.relCocycle.stepA Y l)ᵀ) * entrySum G.V.Jb :=
        mul_le_mul_of_nonneg_right (entrySum_mul_le _ _) (entrySum_nonneg _)
    _ ≤ (((G.V.N - 2 : ℕ) : ℝ) ^ 2 * (3 * ((G.V.N - 2 : ℕ) : ℝ) ^ 2)) *
          ((G.V.N - 2 : ℕ) : ℝ) ^ 2 := by
        rw [entrySum_transpose, entrySum_transpose]
        have hJ := entrySum_Jb_le G
        have hA := entrySum_stepA_le G Y l
        exact mul_le_mul (mul_le_mul hJ hA (entrySum_nonneg _) (by positivity)) hJ
          (entrySum_nonneg _) (by positivity)
    _ ≤ KS G := by
        unfold KS
        have : ((G.V.N - 2 : ℕ) : ℝ) ^ 2 * (3 * ((G.V.N - 2 : ℕ) : ℝ) ^ 2) *
            ((G.V.N - 2 : ℕ) : ℝ) ^ 2 = 3 * ((G.V.N - 2 : ℕ) : ℝ) ^ 6 := by ring
        rw [this]; linarith

variable {n : ℕ} (P : unitAreaLocus A → Matrix (Fin (G.V.N - 2)) (Fin n) ℝ)

/-- **the segment at a terminal point** with a nondegenerate Lagrangian frame of `E_n` -/
noncomputable def segY (Y : unitAreaLocus A) (hP : 0 < gramDet (P Y))
    (hiso : (P Y)ᵀ * G.V.Jb * P Y = 0) (hlag : IsLag G.V.Jb (P Y)) :
    SegData (G.V.N - 2) n G.V.r where
  J := G.V.Jb
  As := G.relCocycle.stepA Y
  Cs := G.relCocycle.stepC Y
  P := P Y
  hJo := G.V.Jb_orth
  hsymp := stepA_symp G Y
  hdet l := isUnit_det_of_symp G.V.Jb_orth (stepA_symp G Y l)
  hP := hP
  hiso := hiso
  hlag := hlag
  K := KS G
  hK := by linarith [KS_one_le G]
  hKf := eucl_stepA_le G Y
  hKb := eucl_inv_stepA_le G Y

lemma M_aSL_neg_eq (Y : unitAreaLocus A) (i : ℕ) :
    G.relCocycle.M (SL2.aSL (-(i : ℝ))) Y =
      extMat (segProd (G.relCocycle.stepA Y) 0 i)
        (∑ l ∈ Finset.range i, G.relCocycle.stepC Y l * segProd (G.relCocycle.stepA Y) 0 l) := by
  rw [RelCocycle.M, ← RelCocycle.segProd_stepA', L57R.RelCocycle.C_aSL_neg_nat]

/-- **the norm of the pulled-back splitting on the stratum, deterministic part** (`N_le`, `q_le`):
at a terminal point with a nondegenerate Lagrangian frame of `E_n`, for every class `b`,
`N_i(b) ≤ SF_i · Bd(i, R) · q_{i+R}(b)` -/
theorem NY_le (Y : unitAreaLocus A) (hP : 0 < gramDet (P Y))
    (hiso : (P Y)ᵀ * G.V.Jb * P Y = 0) (hlag : IsLag G.V.Jb (P Y))
    (Hc : unitAreaLocus A → Matrix (Fin n) (Fin n) ℝ)
    (Kc : unitAreaLocus A → Matrix (Fin G.V.r) (Fin n) ℝ) {M : ℝ} (hM : 0 ≤ M)
    (hcorr : ∀ b, eucl (P Y *ᵥ (Hc Y *ᵥ b)) ≤ M * qY G P 0 Y b ∧
      eucl (Kc Y *ᵥ b) ≤ M * qY G P 0 Y b) (i R : ℕ) (b : Fin n → ℝ) :
    NY G P Hc Kc i Y b ≤ SF (KS G) (BdY G P) (scY G) M i Y * BdY G P i R Y *
      qY G P (i + R) Y b := by
  set S := segY G P Y hP hiso hlag
  have hBd0 : ∀ k l, 0 ≤ BdY G P k l Y := fun k l => entrySum_nonneg _
  have hBd : ∀ k l v, eucl (S.G (k + l) *ᵥ v) ≤ BdY G P k l Y * eucl (S.G k *ᵥ v) :=
    fun k l v => eucl_le_majX (S.G_pos k) _ v
  have h1 := S.N_le hBd0 hBd b (Hc Y *ᵥ b) (Kc Y *ᵥ b) hM (hcorr b).1 (hcorr b).2 i
  have h2 := S.q_le hBd0 hBd b i R
  have e1 : NY G P Hc Kc i Y b =
      eucl (extMat (S.Am i) (S.Cm i) *ᵥ Fin.append (S.x0 b + S.P *ᵥ (Hc Y *ᵥ b)) (Kc Y *ᵥ b)) := by
    rw [NY, M_aSL_neg_eq]; rfl
  have e2 : (1 + ∑ m ∈ Finset.range i, S.Dl (fun k l => BdY G P k l Y) i m +
      S.Tm (fun k l => BdY G P k l Y) M i) = SF (KS G) (BdY G P) (scY G) M i Y := rfl
  rw [e1]
  refine h1.trans ?_
  rw [e2, mul_assoc]
  refine mul_le_mul_of_nonneg_left h2 ?_
  rw [← e2]
  have := Finset.sum_nonneg fun m (_ : m ∈ Finset.range i) =>
    (show 0 ≤ S.Dl (fun k l => BdY G P k l Y) i m by
      unfold SegData.Dl
      have := S.hK
      have := hBd0 m (i - m); have := hBd0 (m + 1) (i - m - 1); have := S.sc_nonneg m
      have : 0 ≤ ∑ t ∈ Finset.range (i - m - 1), S.sc (m + 1 + t) * BdY G P (m + 1) t Y :=
        Finset.sum_nonneg fun t _ => mul_nonneg (S.sc_nonneg _) (hBd0 _ _)
      positivity)
  have : 0 ≤ S.Tm (fun k l => BdY G P k l Y) M i := by
    unfold SegData.Tm
    have := hBd0 0 i
    have : 0 ≤ ∑ t ∈ Finset.range i, S.sc t * BdY G P 0 t Y :=
      Finset.sum_nonneg fun t _ => mul_nonneg (S.sc_nonneg _) (hBd0 _ _)
    positivity
  positivity

end Det

end RelPrefix58

/-! ## 6. Lemma 5.8, relative row, on the stratum -/

namespace RelPrefix58

open Thm18 Dynamics Moduli Cover.FlatBundle

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)}

lemma measurable_entrySum' {α : Type*} [MeasurableSpace α] {a b : ℕ}
    {M : α → Matrix (Fin a) (Fin b) ℝ} (hM : Measurable M) : Measurable fun x => entrySum (M x) :=
  Finset.measurable_sum _ fun _ _ => Finset.measurable_sum _ fun _ _ =>
    continuous_abs.measurable.comp hM.eval_matrix

section Stratum

variable {𝔐 : SurfaceModel g κ A} (I : StratumInputs 𝔐 μ) (FI : FlatInputs I.G)
  (Fl : ∀ k, k ≤ I.G.V.N - 2 → Cover.FlatBundle FI 0 → Cover.FlatBundle.bSub FI k)

private lemma iso_cast {k₁ n : ℕ} (e : k₁ = n) (h₁ : k₁ ≤ I.G.V.N - 2) (hn : n ≤ I.G.V.N - 2)
    (ω : Cover.FlatBundle FI 0)
    (h : (frS FI k₁ (Fl k₁ h₁ ω).1)ᵀ * I.G.V.Jb * frS FI n (Fl n hn ω).1 = 0) :
    (frS FI n (Fl n hn ω).1)ᵀ * I.G.V.Jb * frS FI n (Fl n hn ω).1 = 0 := by
  subst e; exact h

/-- at a good base point the canonical frame of `E_n` is nondegenerate, isotropic and Lagrangian
(`StratumInputs.lagrangian_of_baseGood`; the isotropy from `F_n^{⊥_B} = F_{2n-n}`) -/
lemma frame_props {x : unitAreaLocus A} (hx : I.BaseGood FI Fl x) :
    0 < gramDet (I.canonFrames FI Fl ((I.G.V.N - 2) / 2) x) ∧
    (I.canonFrames FI Fl ((I.G.V.N - 2) / 2) x)ᵀ * I.G.V.Jb *
      I.canonFrames FI Fl ((I.G.V.N - 2) / 2) x = 0 ∧
    IsLag I.G.V.Jb (I.canonFrames FI Fl ((I.G.V.N - 2) / 2) x) := by
  refine ⟨(gramDet_pos_iff _).2 (hx.2.1.1 _ le_rfl), ?_,
    fun α hα => I.lagrangian_of_baseGood FI Fl hx α hα⟩
  obtain ⟨-, -, hperp⟩ := hx
  have hn : (I.G.V.N - 2) / 2 ≤ I.G.V.N - 2 := Nat.div_le_self _ _
  obtain ⟨j, hj⟩ := I.even_dimB
  have e : I.G.V.N - 2 - (I.G.V.N - 2) / 2 = (I.G.V.N - 2) / 2 := by omega
  have h1 := perpB_orth FI ((I.G.V.N - 2) / 2) hn (Fl ((I.G.V.N - 2) / 2) hn (τB FI x))
  rw [hperp] at h1
  have hQ := iso_cast I FI Fl e (Nat.sub_le _ _) hn _ h1
  have hP : I.canonFrames FI Fl ((I.G.V.N - 2) / 2) x =
      (orthB FI x)ᵀ * frS FI ((I.G.V.N - 2) / 2) (Fl ((I.G.V.N - 2) / 2) hn (τB FI x)).1 := by
    simp only [StratumInputs.canonFrames, hn, ↓reduceDIte]; rfl
  rw [hP, Matrix.transpose_mul, Matrix.transpose_transpose]
  calc (frS FI _ (Fl _ hn (τB FI x)).1)ᵀ * orthB FI x * I.G.V.Jb *
        ((orthB FI x)ᵀ * frS FI _ (Fl _ hn (τB FI x)).1)
      = (frS FI _ (Fl _ hn (τB FI x)).1)ᵀ * (orthB FI x * I.G.V.Jb * (orthB FI x)ᵀ) *
          frS FI _ (Fl _ hn (τB FI x)).1 := by simp only [Matrix.mul_assoc]
    _ = 0 := by rw [I.orthB_Jb FI x, hQ]

lemma GY_eq {n : ℕ} (P : unitAreaLocus A → Matrix (Fin (I.G.V.N - 2)) (Fin n) ℝ) (k : ℕ)
    (Y : unitAreaLocus A) : GY I.G P k Y = I.G.balCocycle (SL2.aSL (-(k : ℝ))) Y * P Y := by
  rw [GY, RelCocycle.segProd_stepA', Cover.relCocycle_A]

lemma GY_pos {n : ℕ} (P : unitAreaLocus A → Matrix (Fin (I.G.V.N - 2)) (Fin n) ℝ)
    {Y : unitAreaLocus A} (hP : 0 < gramDet (P Y)) (k : ℕ) : 0 < gramDet (GY I.G P k Y) := by
  rw [GY_eq]
  exact gramDet_mul_left_pos (isUnit_det_of_symp I.G.V.Jb_orth (I.G.balCocycle_symp _ _))
    ((gramDet_pos_iff _).1 hP)

/-- the Hodge bound for the transport of the plane over `l` steps -/
lemma eucl_GY_le {n : ℕ} (P : unitAreaLocus A → Matrix (Fin (I.G.V.N - 2)) (Fin n) ℝ)
    (Y : unitAreaLocus A) (k l : ℕ) (v : Fin n → ℝ) :
    eucl (GY I.G P (k + l) Y *ᵥ v) ≤ KS I.G ^ l * eucl (GY I.G P k Y *ᵥ v) := by
  induction l with
  | zero => simp
  | succ l ih =>
    have e : GY I.G P (k + (l + 1)) Y = I.G.relCocycle.stepA Y (k + l) * GY I.G P (k + l) Y := by
      rw [GY, GY, ← add_assoc, segProd_succ, zero_add, Matrix.mul_assoc]
    rw [e, ← Matrix.mulVec_mulVec, pow_succ]
    refine (eucl_stepA_le I.G Y _ _).trans ?_
    calc KS I.G * eucl (GY I.G P (k + l) Y *ᵥ v)
        ≤ KS I.G * (KS I.G ^ l * eucl (GY I.G P k Y *ᵥ v)) :=
          mul_le_mul_of_nonneg_left ih (by linarith [KS_one_le I.G])
      _ = _ := by ring

variable [𝔐.CoverFacts]

/-- **Lemma 5.8, (5.10), relative row, on the stratum** (`B₀ = π⁻¹(E_n + ℝπy)`, read in
`𝓑` after the projection `𝒫`: `E_n ⊕ K`; `B₁ = E_n^*`; `χ = -λ_n = Λ_{n-1} - Λ_n`), for the
canonical flag of `ν` and every bounded terminal choice.

Proof (tex 2014–2063).  For a terminal point at which the frame of `E_n` is Lagrangian
(`frame_props`), the deterministic bound `NY_le` (telescoping of the splittings with the triangular
formula in `J`, `SegData.N_le`; duality of the quotient norms, `sqrt_qf_le`).  The inputs of the
abstract probabilistic part (`PrefixIn`): the Hodge bound for the unit steps (`hH`), Proposition
5.3 (ii) at the intermediate points for the pushed plane (`StratumCor59.tail_G`, transported to
`M` by the orthogonal frame changes, `L57R.dot_balCocycle_canon`), the shear tails of Lemma 5.2
for the measures `ρ_s` (`stepTails_backwardClass`); then `PrefixIn.cut_tail` (moment (5.9) and
the cut identity).  For `n = 0` the quotient is trivial.

Hypotheses: the setting of Theorem 1.10 (D/E: `hg, hκ, x₀, hμ, herg, hsupp, ν, hU, hsys, hheight`),
`hdich, huniq` (Lemma 2.3), `hlen` (G: systole comparison, for (2.2)), `O` (MET), `hgood` (E:
`ae_good_of_heights`), `hFl` (D: `Fl` is the canonical flag of `ν`), as in `L57R.tail_holds`. -/
theorem relPrefixTail_stratum (hg : 2 ≤ g) (hκ : ∀ i, 1 ≤ κ i) (x₀ : unitAreaLocus A)
    (hμ : IsAffineInvariantMeasure (abelianPeriodDim g m) A μ)
    (herg : ErgodicSMul SL(2, ℝ) (unitAreaLocus A) μ)
    (hsupp : μ.support = closure (MulAction.orbit SL(2, ℝ) x₀))
    (hdich : BackwardMoments.SupportDichotomy g κ A 𝔐 x₀)
    (huniq : BackwardMoments.AffineUnique g κ A x₀ μ)
    (hlen : ∀ x : unitAreaLocus A, ∀ r ∈ Icc (0 : ℝ) 1,
      Real.exp (-1) * 𝔐.sys (x : X) ≤ 𝔐.sys ((SL2.aSL (-r) • x : unitAreaLocus A) : X))
    (O : ∀ b, 2 * b ≤ I.G.V.N - 2 → OseledetsInput I b)
    (ν : Measure (unitAreaLocus A)) [IsProbabilityMeasure ν]
    (hU : ∀ s : ℝ, ν.map (fun y => SL2.uSL s • y) = ν)
    (hsys : ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ j : ℕ,
      ∫⁻ y, 𝔐.sysInv (3 / 2) y ∂(ν.map fun y => SL2.aSL (-(j : ℝ)) • y) ≤ C)
    (hheight : ∀ N ∈ 𝔐.excludedLoci x₀, ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ j : ℕ,
      ∫⁻ y, 𝔐.height hg hκ N y ∂(ν.map fun y => SL2.aSL (-(j : ℝ)) • y) ≤ C)
    (hgood : ∀ᵐ x ∂ν, x ∈ I.G.good) (hFl : I.IsCanonFlag FI ν Fl) :
    RelPrefixTail I.G (I.canonFrames FI Fl ((I.G.V.N - 2) / 2)) ν
      (I.Λ ((I.G.V.N - 2) / 2 - 1) - I.Λ ((I.G.V.N - 2) / 2)) := by
  have : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
  set n := (I.G.V.N - 2) / 2 with hndef
  have hn : n ≤ I.G.V.N - 2 := Nat.div_le_self _ _
  set P := I.canonFrames FI Fl n with hPdef
  set χ := I.Λ (n - 1) - I.Λ n with hχdef
  have hbase := I.ae_baseGood hg hκ x₀ FI ν hgood Fl hFl
  refine ⟨hbase.mono fun x hx => (frame_props I FI Fl hx).1, fun M hM ε hε => ?_⟩
  rcases Nat.eq_zero_or_pos n with hn0 | hn0
  · -- the quotient `E_n^*` is trivial
    refine ⟨0, 1, one_pos, fun Hc Kc _ j R _ => ?_⟩
    have hempty : {Y | ∃ b : Fin n → ℝ,
        Real.exp ((χ + ε) * R) * qY I.G P j Y b < NY I.G P Hc Kc (j - R) Y b} = ∅ := by
      refine Set.eq_empty_iff_forall_notMem.2 fun Y ⟨b, hb⟩ => ?_
      have hb0 : ∀ c : Fin n → ℝ, c = 0 := fun c => funext fun i => absurd i.2 (by omega)
      have hN : NY I.G P Hc Kc (j - R) Y b = 0 := by
        have hv : termV I.G P (Hc Y) (Kc Y) Y b = 0 := by
          rw [termV, hb0 b, yv, Matrix.mulVec_zero, Matrix.mulVec_zero, Matrix.mulVec_zero,
            Matrix.mulVec_zero, Matrix.mulVec_zero, Matrix.mulVec_zero, add_zero]
          ext i; refine Fin.addCases (fun _ => ?_) (fun _ => ?_) i <;> simp
        rw [NY, hv, Matrix.mulVec_zero]; simp [eucl]
      rw [hN] at hb
      exact absurd hb (not_lt.2 (mul_nonneg (Real.exp_pos _).le (Real.sqrt_nonneg _)))
    rw [hempty, measure_empty]; exact zero_le
  -- the inputs of the abstract part
  have hdec := ErgodicDecompositionP.hasErgodicDecomposition_upperTriangular (A := A) hg hκ 𝔐
  let F : 𝔐.excludedLoci x₀ → unitAreaLocus A → ℝ≥0∞ := fun a => 𝔐.height hg hκ a.1
  have hF : ∀ a : 𝔐.excludedLoci x₀, IsRegularHeight a.1 (F a) := fun a =>
    𝔐.isRegularHeight_height hg hκ (a.2.imp id And.left)
  choose Cb hCb hH using fun a : 𝔐.excludedLoci x₀ => hheight a.1 a.2
  obtain ⟨hFm, hπ, hFU, -, -, -⟩ := hFl
  obtain ⟨hρp, hρU, hρH⟩ := tauLift_props FI F (fun a => (hF a).lsc.measurable) Cb ν hU hgood
    (fun s a => hH a s)
  obtain ⟨Cs, hCs, hCss⟩ := BackwardMoments.sysmoment hg hκ 𝔐 hlen ν hsys ν ENNReal.one_ne_top
    (by rw [one_smul])
  obtain ⟨C₁, c₁, hc₁, hSt⟩ := I.stepTails_backwardClass hg hκ ν ⟨Cs, hCs, hCss⟩
  have hPm : Measurable P := by
    have e : P = relFrame FI n (Fl n hn) := by
      funext x; simp only [hPdef, StratumInputs.canonFrames, hn, ↓reduceDIte]
    rw [e]; exact measurable_relFrame FI (hFm n hn)
  have hGm : ∀ k, Measurable (GY I.G P k) := fun k => by
    have e : GY I.G P k = fun Y => I.G.balCocycle (SL2.aSL (-(k : ℝ))) Y * P Y :=
      funext fun Y => GY_eq I P k Y
    rw [e]; exact measurable_matrix_mul (I.G.measurable_balCocycle _) hPm
  have hd2 : ((I.G.V.N - 2 : ℕ) : ℝ) ^ 2 ≤ DS I.G := by unfold DS; linarith
  have hgoodP : ∀ᵐ Y ∂ν, 0 < gramDet (P Y) := hbase.mono fun x hx => (frame_props I FI Fl hx).1
  have H : PrefixIn ν (BdY I.G P) (scY I.G) χ (KS I.G) (DS I.G) := {
    hχ := by
      have h := L57R.Λ_lt_succ I (l := n - 1) (by omega)
      rw [Nat.sub_add_cancel hn0] at h
      rw [hχdef]; linarith
    hK := KS_one_le I.G
    hD := DS_one_le I.G
    hBdm := fun k l => measurable_entrySum' (measurable_matrix_mul (measurable_matrix_mul
      (hGm _) (measurable_matrix_inv (measurable_matrix_mul (measurable_matrix_transpose (hGm _))
        (hGm _)))) (measurable_matrix_transpose (hGm _)))
    hscm := fun t => measurable_entrySum' ((I.G.relCocycle.C_meas _).comp
      (measurable_smul_unitArea _))
    hBd0 := fun _ _ _ => entrySum_nonneg _
    hsc0 := fun _ _ => entrySum_nonneg _
    hH := by
      filter_upwards [hgoodP] with Y hY
      intro k l
      refine (entrySum_majX_le (GY_pos I P hY k) (pow_nonneg (by linarith [KS_one_le I.G]) l)
        (eucl_GY_le I P Y k l)).trans ?_
      exact mul_le_mul_of_nonneg_right hd2 (pow_nonneg (by linarith [KS_one_le I.G]) l)
    hT := fun η hη => by
      obtain ⟨C₂, c₂, hc₂, hT⟩ := tail_G I FI hg hκ x₀ hμ herg hsupp hdec hdich huniq F hF
        ⟨∅, Or.inl rfl⟩ O Cb hCb (ν.map (τB FI)) hρU hρH hn0 hn (hFm n hn) (hπ n hn) (hFU n hn)
        (ε := η) hη
      refine ⟨C₂, c₂, hc₂, fun k l => ?_⟩
      set CtS := {ω : Cover.FlatBundle FI 0 | ∃ v : Fin n → ℝ,
        Real.exp (2 * l * (I.Λ (n - 1) - I.Λ n + η)) *
          (((Abw FI k ω * frS FI n (Fl n hn ω).1) *ᵥ v) ⬝ᵥ
            ((Abw FI k ω * frS FI n (Fl n hn ω).1) *ᵥ v)) <
        ((Abw FI (k + l) ω * frS FI n (Fl n hn ω).1) *ᵥ v) ⬝ᵥ
          ((Abw FI (k + l) ω * frS FI n (Fl n hn ω).1) *ᵥ v)}
      have hsub : {Y | DS I.G * Real.exp ((χ + η) * l) < BdY I.G P k l Y} ⊆
          {Y | ¬ (Y ∈ I.G.good ∧ 0 < gramDet (P Y))} ∪ τB FI ⁻¹' CtS := by
        intro Y hY
        by_contra hno
        simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not, Set.mem_preimage] at hno
        obtain ⟨⟨hYg, hYP⟩, hct⟩ := hno
        have hct' : ∀ v : Fin n → ℝ, eucl (GY I.G P (k + l) Y *ᵥ v) ≤
            Real.exp ((χ + η) * l) * eucl (GY I.G P k Y *ᵥ v) := by
          intro v
          have h1 := not_lt.1 fun h => hct ⟨v, h⟩
          have e1 : ∀ k', (GY I.G P k' Y *ᵥ v) ⬝ᵥ (GY I.G P k' Y *ᵥ v) =
              ((Abw FI k' (τB FI Y) * frS FI n (Fl n hn (τB FI Y)).1) *ᵥ v) ⬝ᵥ
                ((Abw FI k' (τB FI Y) * frS FI n (Fl n hn (τB FI Y)).1) *ᵥ v) := fun k' => by
            rw [GY_eq, ← Matrix.mulVec_mulVec]
            exact L57R.dot_balCocycle_canon I FI Fl hn hYg k' v
          rw [← e1, ← e1] at h1
          have e2 : Real.exp (2 * l * (I.Λ (n - 1) - I.Λ n + η)) =
              Real.exp ((χ + η) * l) ^ 2 := by
            rw [← Real.exp_natCast_mul]; congr 1; rw [hχdef]; push_cast; ring
          rw [e2] at h1
          rw [eucl, eucl, ← Real.sqrt_sq (Real.exp_pos ((χ + η) * l)).le, ← Real.sqrt_mul
            (sq_nonneg _)]
          exact Real.sqrt_le_sqrt h1
        have hb := entrySum_majX_le (GY_pos I P hYP k) (Real.exp_pos _).le hct'
        have hY' : DS I.G * Real.exp ((χ + η) * l) < BdY I.G P k l Y := hY
        have : BdY I.G P k l Y ≤ DS I.G * Real.exp ((χ + η) * l) :=
          hb.trans (mul_le_mul_of_nonneg_right hd2 (Real.exp_pos _).le)
        linarith
      have hnull : ν {Y | ¬ (Y ∈ I.G.good ∧ 0 < gramDet (P Y))} = 0 := by
        rw [← ae_iff]; filter_upwards [hgood, hgoodP] with Y h1 h2 using ⟨h1, h2⟩
      calc ν {Y | DS I.G * Real.exp ((χ + η) * l) < BdY I.G P k l Y}
          ≤ ν {Y | ¬ (Y ∈ I.G.good ∧ 0 < gramDet (P Y))} + ν (τB FI ⁻¹' CtS) :=
            (measure_mono hsub).trans (measure_union_le _ _)
        _ ≤ 0 + (ν.map (τB FI)) CtS := add_le_add (le_of_eq hnull)
            (Measure.le_map_apply (measurable_τB FI).aemeasurable _)
        _ ≤ ENNReal.ofReal (C₂ * Real.exp (-c₂ * l)) := by rw [zero_add]; exact hT k l
    hS := by
      refine ⟨max C₁ 0, c₁, hc₁, fun t s hs => ?_⟩
      set f : unitAreaLocus A → unitAreaLocus A := fun x => SL2.aSL (-(t : ℝ)) • x
      set T := {y : unitAreaLocus A | s <
        Real.log (1 + entrySum (I.G.relCocycle.C (SL2.aSL (-1)) y))}
      have hST : {Y | s < Real.log (1 + scY I.G t Y)} = f ⁻¹' T := rfl
      have hbc : backwardClass ν (ν.map f) := ⟨(t : ℝ), Nat.cast_nonneg _, rfl⟩
      have h1 := hSt (ν.map f) hbc s hs
      have hprob : IsProbabilityMeasure (ν.map f) :=
        backwardClass_prob measurable_smul_unitArea ν hbc
      calc ν {Y | s < Real.log (1 + scY I.G t Y)} ≤ ν.map f T := by
            rw [hST]; exact Measure.le_map_apply (measurable_smul_unitArea _).aemeasurable T
        _ = ENNReal.ofReal ((ν.map f).real T) := (ofReal_measureReal (measure_ne_top _ _)).symm
        _ ≤ ENNReal.ofReal (max C₁ 0 * Real.exp (-c₁ * s)) := ENNReal.ofReal_le_ofReal
            (h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)) }
  obtain ⟨C, c, hc, hcut⟩ := H.cut_tail hM hε
  refine ⟨C, c, hc, fun Hc Kc hcorr j R hRj => ?_⟩
  have hsub : {Y | ∃ b : Fin n → ℝ,
      Real.exp ((χ + ε) * R) * qY I.G P j Y b < NY I.G P Hc Kc (j - R) Y b} ⊆
      {Y | ¬ I.BaseGood FI Fl Y} ∪ {Y | Real.exp ((χ + ε) * R) <
        SF (KS I.G) (BdY I.G P) (scY I.G) M (j - R) Y * BdY I.G P (j - R) R Y} := by
    rintro Y ⟨b, hb⟩
    by_contra hno
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not, not_lt] at hno
    obtain ⟨hY, hle⟩ := hno
    obtain ⟨hP, hiso, hlag⟩ := frame_props I FI Fl hY
    have h1 := NY_le I.G P Y hP hiso hlag Hc Kc hM (fun b => hcorr Y b) (j - R) R b
    rw [Nat.sub_add_cancel hRj] at h1
    have hq := Real.sqrt_nonneg (qf ((GY I.G P j Y)ᵀ * GY I.G P j Y) b)
    have h2 : NY I.G P Hc Kc (j - R) Y b ≤ Real.exp ((χ + ε) * R) * qY I.G P j Y b :=
      h1.trans (mul_le_mul_of_nonneg_right hle hq)
    linarith
  have hnull : ν {Y | ¬ I.BaseGood FI Fl Y} = 0 := by rw [← ae_iff]; exact hbase
  calc ν {Y | ∃ b : Fin n → ℝ,
        Real.exp ((χ + ε) * R) * qY I.G P j Y b < NY I.G P Hc Kc (j - R) Y b}
      ≤ ν {Y | ¬ I.BaseGood FI Fl Y} + ν {Y | Real.exp ((χ + ε) * R) <
          SF (KS I.G) (BdY I.G P) (scY I.G) M (j - R) Y * BdY I.G P (j - R) R Y} :=
        (measure_mono hsub).trans (measure_union_le _ _)
    _ ≤ 0 + ENNReal.ofReal (C * Real.exp (-c * R)) := add_le_add (le_of_eq hnull) (hcut _ _)
    _ = _ := zero_add _

end Stratum

end RelPrefix58

/-! ## 7. The splitting operator of the centers pinned to the stratum; the mass of `badS` -/

namespace CocyclePinS

open RelCocyclePin RelPrefix58 Thm18 Dynamics Moduli RelFlat

section PinS

variable {g : ℕ} {mS : ℕ} {κ : Fin mS → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g mS)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)}

/-- **the embedding of `𝓑 = π⁻¹B` into `V`** in the adapted coordinates `e` (tautological
coordinates zero): the inverse of the projection `𝒫` on `𝓑` -/
def embV {d k : ℕ} (e : Fin d ≃ Fin (k + 2)) (w : Fin k → ℝ) : Fin d → ℝ :=
  fun i => Fin.append w (0 : Fin 2 → ℝ) (e i)

lemma blk_mulVec_embV {d k : ℕ} (e : Fin d ≃ Fin (k + 2)) (M : Matrix (Fin k) (Fin k) ℝ)
    (w : Fin k → ℝ) : blk e M *ᵥ embV e w = embV e (M *ᵥ w) := by
  funext i
  have h := congrFun (extMat_mulVec M (0 : Matrix (Fin 2) (Fin k) ℝ) w 0) (e i)
  simp only [Matrix.zero_mulVec, add_zero] at h
  change ∑ j, blk e M i j * Fin.append w (0 : Fin 2 → ℝ) (e j) = Fin.append (M *ᵥ w) 0 (e i)
  rw [← h]
  simp only [blk, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm, Matrix.mulVec,
    dotProduct]
  exact Equiv.sum_comp e (fun j => extMat M 0 (e i) j * Fin.append w 0 j)

lemma eucl_embV {d k : ℕ} (e : Fin d ≃ Fin (k + 2)) (w : Fin k → ℝ) :
    eucl (embV e w) = eucl w := by
  have h1 : embV e w ⬝ᵥ embV e w = Fin.append w (0 : Fin 2 → ℝ) ⬝ᵥ Fin.append w 0 := by
    simp only [embV, dotProduct]
    exact Equiv.sum_comp e (fun j => Fin.append w (0 : Fin 2 → ℝ) j * Fin.append w 0 j)
  have h2 : Fin.append w (0 : Fin 2 → ℝ) ⬝ᵥ Fin.append w 0 = w ⬝ᵥ w := by
    simp [dotProduct, Fin.sum_univ_add]
  rw [eucl, eucl, h1, h2]

/-- the class with orthonormal coordinates `θ` at the earlier point `a_{-j} Y`, as its symplectic
pairing `b = Γ X θ` with the transported frame (`X` orthonormal coordinates of the dual Hodge
norm there, `onz`) -/
noncomputable def bθ (G : Cover (g := g) (κ := κ) μ) {n : ℕ}
    (P : unitAreaLocus A → Matrix (Fin (G.V.N - 2)) (Fin n) ℝ) (j : ℕ) (Y : unitAreaLocus A)
    (θ : Fin n → ℝ) : Fin n → ℝ :=
  ((GY G P j Y)ᵀ * GY G P j Y) *ᵥ (onz ((GY G P j Y)ᵀ * GY G P j Y) *ᵥ θ)

/-- **the splitting operator of a center pinned to the paper's `𝒫 S^{[j]}`** (D: "Use `S^{[j]}`
with image `C_j` and the fixed terminal cutoff", tex 4746–4747; "Removing the actual `y`
coordinate by the projection `𝒫` to `𝓑` commutes with transport between fibers", tex 4755–4756;
the relative row of Lemma 5.8, tex 1984–1993).  For a center `z` of index `j = Jv`, with terminal
point `Y = a_j (pz z)` (so that `pz z = a_{-j} Y`, the law of the centers being `ρ_j`):
* `eθ`: the coefficients `θ` are orthonormal coordinates of the dual Hodge norm on `E_n^*` at the
  center ("`θ = Ω(πw, ·)|_{E_n}` … `‖θ‖ ≪ 1`", tex 4769–4772);
* `Hc, Kc, hcorr`: the terminal choice `σ_* = σ + (P Hc, Kc)`, `σ` the reference inverse
  ("the Hodge minimum norm absolute inverse and zero kernel coordinate in `J`", tex 1989–1990),
  the correction into `B₀ = E_n ⊕ K` of size at most `Mt` in the quotient norm at the terminal
  point ("a terminal right inverse `σ_*` of norm at most `M`", tex 1995; "One may impose a terminal
  cutoff by replacing the inverse off the cutoff by the reference inverse", tex 2010–2011; the
  flat terminal choice of tex 4520–4524 on compact terminal hits, the reference inverse off them);
* `hScpin`: `Sc z θ` is the image in `V` (`embV`) of `M(a_{-j}, Y) σ_*(b)`, i.e. of
  `S^{[j]} = T_j⁻¹ σ_* T̄_j` applied to the class with coordinates `θ`, `T_j⁻¹ = M(a_{-j}, Y)` the
  backward transport of the relative cocycle on `𝓑`. -/
structure PinS {G : Cover (g := g) (κ := κ) μ} {RW : RelWalk G} {BL : BaseLaw RW}
    {Λ Dl η' : ℝ} {L m d i : ℕ} (E : Exc115InS RW BL Λ Dl η' L m d i) {n : ℕ}
    (P : unitAreaLocus A → Matrix (Fin (G.V.N - 2)) (Fin n) ℝ) (Mt : ℝ) : Type where
  eθ : Fin E.C.qS ≃ Fin n
  Hc : unitAreaLocus A → Matrix (Fin n) (Fin n) ℝ
  Kc : unitAreaLocus A → Matrix (Fin G.V.r) (Fin n) ℝ
  hcorr : ∀ Y b, eucl (P Y *ᵥ (Hc Y *ᵥ b)) ≤ Mt * qY G P 0 Y b ∧
    eucl (Kc Y *ᵥ b) ≤ Mt * qY G P 0 Y b
  hScpin : ∀ z (θ : Fin E.C.qS → ℝ), E.C.Sc z *ᵥ θ =
    embV E.eV (G.relCocycle.M (SL2.aSL (-(E.Jv : ℝ))) (SL2.aSL (E.Jv : ℝ) • E.pz z) *ᵥ
      termV G P (Hc (SL2.aSL (E.Jv : ℝ) • E.pz z)) (Kc (SL2.aSL (E.Jv : ℝ) • E.pz z))
        (SL2.aSL (E.Jv : ℝ) • E.pz z)
        (bθ G P E.Jv (SL2.aSL (E.Jv : ℝ) • E.pz z) fun k => θ (eθ.symm k)))

/-- the constant of the tail certificate `HS` at size `M` and slack `ε` -/
noncomputable def tailS {G : Cover (g := g) (κ := κ) μ} {n : ℕ}
    {P : unitAreaLocus A → Matrix (Fin (G.V.N - 2)) (Fin n) ℝ} {ρ : Measure (unitAreaLocus A)}
    {χ : ℝ} (HS : RelPrefixTail G P ρ χ) {M : ℝ} (hM : 0 ≤ M) {ε : ℝ} (hε : 0 < ε) (R : ℕ) : ℝ :=
  (HS.2 M hM ε hε).choose * Real.exp (-(HS.2 M hM ε hε).choose_spec.choose * R)

lemma tailS_spec {G : Cover (g := g) (κ := κ) μ} {n : ℕ}
    {P : unitAreaLocus A → Matrix (Fin (G.V.N - 2)) (Fin n) ℝ} {ρ : Measure (unitAreaLocus A)}
    {χ : ℝ} (HS : RelPrefixTail G P ρ χ) {M : ℝ} (hM : 0 ≤ M) {ε : ℝ} (hε : 0 < ε)
    (Hc : unitAreaLocus A → Matrix (Fin n) (Fin n) ℝ)
    (Kc : unitAreaLocus A → Matrix (Fin G.V.r) (Fin n) ℝ)
    (hcorr : ∀ Y b, eucl (P Y *ᵥ (Hc Y *ᵥ b)) ≤ M * qY G P 0 Y b ∧
      eucl (Kc Y *ᵥ b) ≤ M * qY G P 0 Y b) (j R : ℕ) (hR : R ≤ j) :
    ρ {Y | ∃ b : Fin n → ℝ,
      Real.exp ((χ + ε) * R) * qY G P j Y b < NY G P Hc Kc (j - R) Y b} ≤
      ENNReal.ofReal (tailS HS hM hε R) :=
  (HS.2 M hM ε hε).choose_spec.choose_spec.2 Hc Kc hcorr j R hR

lemma GY_pos' (G : Cover (g := g) (κ := κ) μ) {n : ℕ}
    (P : unitAreaLocus A → Matrix (Fin (G.V.N - 2)) (Fin n) ℝ)
    {Y : unitAreaLocus A} (hP : 0 < gramDet (P Y)) (k : ℕ) : 0 < gramDet (GY G P k Y) := by
  have e : GY G P k Y = G.balCocycle (SL2.aSL (-(k : ℝ))) Y * P Y := by
    rw [GY, RelCocycle.segProd_stepA', Cover.relCocycle_A]
  rw [e]
  exact gramDet_mul_left_pos (isUnit_det_of_symp G.V.Jb_orth (G.balCocycle_symp _ _))
    ((gramDet_pos_iff _).1 hP)

/-- **the mass of `badS` at the visit** (Lemma 5.8, (5.10), relative row, transferred to the
centers): if the coefficient bound times the rate of (5.10) is below the threshold, the centers
where `Tr(a_R) Sc θ` exceeds the threshold for some `‖θ‖ ≤ Cθ` have mass at most the tail of the
certificate `HS` at `R = L m ≤ j` ("`‖T_R S^{[j]}‖_J ≤ e^{-(λ_n-ε)R}` off exponentially small
original mass in `R`", tex 4752–4754).  The law of the centers is `ρ_j = (a_{-j})_* ρ`
(`hνpin`), the transport is pinned (`hTrpin`) and the splitting is pinned (`hScpin`); the cocycle
identity gives `Tr(a_R) Sc = M(a_{-(j-R)}, Y) σ_*`, the transported splitting of (5.10). -/
theorem PinS.measure_badS {G : Cover (g := g) (κ := κ) μ} {RW : RelWalk G} {BL : BaseLaw RW}
    {Λ Dl η' : ℝ} {L m d i : ℕ} {E : Exc115InS RW BL Λ Dl η' L m d i} {n : ℕ}
    {P : unitAreaLocus A → Matrix (Fin (G.V.N - 2)) (Fin n) ℝ} {Mt : ℝ} (Pn : PinS E P Mt)
    {χ : ℝ} (HS : RelPrefixTail G P BL.ρ χ) (hMt : 0 ≤ Mt) {ε : ℝ} (hε : 0 < ε) {thr : ℝ}
    (hthr : E.C.Cθ * Real.exp ((χ + ε) * ((L * m : ℕ) : ℝ)) ≤ thr) :
    E.C.B.ν (badS E.C.Tr E.C.Sc E.C.Cθ ((L : ℝ) * m) thr) ≤
      ENNReal.ofReal (tailS HS hMt hε (L * m)) := by
  have := E.isProbabilityMeasure_ρ
  set R := L * m with hRdef
  have hR : R ≤ E.Jv := E.hJv
  set S2 : Set (unitAreaLocus A) := {Y | ∃ b : Fin n → ℝ,
      Real.exp ((χ + ε) * R) * qY G P E.Jv Y b < NY G P Pn.Hc Pn.Kc (E.Jv - R) Y b} ∪
    {Y | ¬ 0 < gramDet (P Y)} with hS2
  set T := toMeasurable BL.ρ S2
  have hTm : MeasurableSet T := measurableSet_toMeasurable _ _
  have hfm : Measurable fun x : unitAreaLocus A => SL2.aSL (E.Jv : ℝ) • x :=
    measurable_smul_unitArea _
  have hgm : Measurable fun x : unitAreaLocus A => SL2.aSL (-(E.Jv : ℝ)) • x :=
    measurable_smul_unitArea _
  set S' := (fun x : unitAreaLocus A => SL2.aSL (E.Jv : ℝ) • x) ⁻¹' T
  have hS'm : MeasurableSet S' := hfm hTm
  have hsub : badS E.C.Tr E.C.Sc E.C.Cθ ((L : ℝ) * m) thr ⊆ E.pz ⁻¹' S' := by
    rintro z ⟨θ, hθ, hlt⟩
    show SL2.aSL (E.Jv : ℝ) • E.pz z ∈ T
    refine subset_toMeasurable _ _ ?_
    set Y := SL2.aSL (E.Jv : ℝ) • E.pz z with hY
    by_cases hP : 0 < gramDet (P Y)
    · refine Or.inl ⟨bθ G P E.Jv Y fun k => θ (Pn.eθ.symm k), ?_⟩
      have hZ : SL2.aSL (-(E.Jv : ℝ)) • Y = E.pz z := by
        rw [hY, smul_smul, SL2.aSL_mul, neg_add_cancel, SL2.aSL_zero, one_smul]
      have hM : E.C.Tr (SL2.aSL ((L : ℝ) * m)) z *ᵥ (E.C.Sc z *ᵥ θ) =
          embV E.eV (G.relCocycle.M (SL2.aSL (-((E.Jv - R : ℕ) : ℝ))) Y *ᵥ
            termV G P (Pn.Hc Y) (Pn.Kc Y) Y (bθ G P E.Jv Y fun k => θ (Pn.eθ.symm k))) := by
        rw [Pn.hScpin, E.hTrpin, blk_mulVec_embV, Matrix.mulVec_mulVec, ← hY, ← hZ,
          ← RelCocycle.M_mul, SL2.aSL_mul]
        congr 4
        rw [Nat.cast_sub hR]
        have : ((R : ℕ) : ℝ) = (L : ℝ) * m := by rw [hRdef]; push_cast; ring
        rw [this]; ring
      have hq : qY G P E.Jv Y (bθ G P E.Jv Y fun k => θ (Pn.eθ.symm k)) = eucl θ := by
        rw [qY, bθ, qf_onz (GY_pos' G P hP E.Jv)]
        have : (fun k => θ (Pn.eθ.symm k)) ⬝ᵥ (fun k => θ (Pn.eθ.symm k)) = θ ⬝ᵥ θ := by
          simp only [dotProduct]
          exact Equiv.sum_comp Pn.eθ.symm (fun k => θ k * θ k)
        rw [this]; rfl
      rw [E.hTrpin] at hlt
      rw [← E.hTrpin, hM, eucl_embV] at hlt
      rw [hq]
      calc Real.exp ((χ + ε) * R) * eucl θ ≤ Real.exp ((χ + ε) * R) * E.C.Cθ :=
            mul_le_mul_of_nonneg_left hθ (Real.exp_pos _).le
        _ = E.C.Cθ * Real.exp ((χ + ε) * ((L * m : ℕ) : ℝ)) := by rw [mul_comm]
        _ ≤ thr := hthr
        _ < _ := hlt
    · exact Or.inr hP
  have hpre : (fun x : unitAreaLocus A => SL2.aSL (-(E.Jv : ℝ)) • x) ⁻¹' S' = T := by
    ext x
    simp only [S', Set.mem_preimage, smul_smul, SL2.aSL_mul, add_neg_cancel, SL2.aSL_zero,
      one_smul]
  have hnull : BL.ρ {Y | ¬ 0 < gramDet (P Y)} = 0 := by
    rw [← ae_iff]; exact HS.1
  calc E.C.B.ν (badS E.C.Tr E.C.Sc E.C.Cθ ((L : ℝ) * m) thr)
      ≤ E.C.B.ν (E.pz ⁻¹' S') := measure_mono hsub
    _ ≤ (E.C.B.ν.map E.pz) S' := Measure.le_map_apply E.hpz.aemeasurable _
    _ = (BL.ρ.map fun x => SL2.aSL (-(E.Jv : ℝ)) • x) S' := by rw [E.hνpin]
    _ = BL.ρ T := by rw [Measure.map_apply hgm hS'm, hpre]
    _ = BL.ρ S2 := measure_toMeasurable _
    _ ≤ BL.ρ {Y | ∃ b : Fin n → ℝ,
          Real.exp ((χ + ε) * R) * qY G P E.Jv Y b < NY G P Pn.Hc Pn.Kc (E.Jv - R) Y b} +
        BL.ρ {Y | ¬ 0 < gramDet (P Y)} := measure_union_le _ _
    _ ≤ ENNReal.ofReal (tailS HS hMt hε R) + 0 :=
        add_le_add (tailS_spec HS hMt hε Pn.Hc Pn.Kc Pn.hcorr E.Jv R hR) (le_of_eq hnull)
    _ = _ := add_zero _

end PinS

end CocyclePinS

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

end RationalBilliards
