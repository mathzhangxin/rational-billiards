/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec04_Walks.GrowthFromErgodicTheorem
import RationalBilliards.Basic.Compound
import RationalBilliards.Sec05_Flags.ExtMat
import RationalBilliards.Lyapunov.SpectralProjections
import Mathlib.Analysis.CStarAlgebra.Matrix

/-!
# Singular values and compound matrices

For the multiplicative ergodic theorem [Ru79].  `cN l A` is the sum of the absolute values of the
entries of the `l`-th compound of `A` (submultiplicative by Cauchy–Binet).  `exists_sv`: an
invertible matrix has an orthonormal basis of right singular vectors with antitone singular values.
`log_cN`: `log (cN l A)` differs from the sum of the logarithms of the `l` largest singular values
by at most a constant that depends only on the size.  `sl i A = log cN (i+1) A - log cN i A` is a
measurable substitute of `log σ_i`.  `sl_inv`: the singular values of the inverse.
-/

open Set Filter Topology Matrix
open scoped InnerProductSpace RealInnerProductSpace

namespace RationalBilliards
namespace Sat19Met

variable {m : ℕ}

/-- the matrix as a map of the Euclidean space -/
noncomputable def eM (A : Matrix (Fin m) (Fin m) ℝ) :
    EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
  Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ) A

lemma eM_mul (A B : Matrix (Fin m) (Fin m) ℝ) : eM (A * B) = eM A * eM B :=
  map_mul (Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ)) A B

lemma eM_one : eM (1 : Matrix (Fin m) (Fin m) ℝ) = 1 :=
  map_one (Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ))

lemma eM_apply (A : Matrix (Fin m) (Fin m) ℝ) (x : EuclideanSpace ℝ (Fin m)) (i : Fin m) :
    eM A x i = ∑ j, A i j * x j := rfl

/-- the entry sum of the `l`-th compound -/
noncomputable def cN (l : ℕ) (A : Matrix (Fin m) (Fin m) ℝ) : ℝ := ∑ S, ∑ T, |compound l A S T|

lemma cN_nonneg (l : ℕ) (A : Matrix (Fin m) (Fin m) ℝ) : 0 ≤ cN l A :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _

lemma cN_mul (l : ℕ) (A B : Matrix (Fin m) (Fin m) ℝ) : cN l (A * B) ≤ cN l A * cN l B := by
  unfold cN
  rw [compound_mul]
  calc ∑ S, ∑ T, |(compound l A * compound l B) S T|
      ≤ ∑ S, ∑ T, ∑ R, |compound l A S R| * |compound l B R T| := by
        refine Finset.sum_le_sum fun S _ => Finset.sum_le_sum fun T _ => ?_
        rw [Matrix.mul_apply]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
        exact Finset.sum_congr rfl fun R _ => abs_mul _ _
    _ = ∑ S, ∑ R, |compound l A S R| * ∑ T, |compound l B R T| := by
        refine Finset.sum_congr rfl fun S _ => ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun R _ => (Finset.mul_sum _ _ _).symm
    _ ≤ ∑ S, ∑ R, |compound l A S R| * ∑ R', ∑ T, |compound l B R' T| := by
        refine Finset.sum_le_sum fun S _ => Finset.sum_le_sum fun R _ =>
          mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        exact Finset.single_le_sum (f := fun R => ∑ T, |compound l B R T|)
          (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ R)
    _ = _ := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun S _ => (Finset.sum_mul _ _ _).symm

lemma cN_one {l : ℕ} (hl : l ≤ m) : 1 ≤ cN l (1 : Matrix (Fin m) (Fin m) ℝ) := by
  have h0 : 0 < Fintype.card {S : Finset (Fin m) // S.card = l} := by
    rw [card_subsets]; exact Nat.choose_pos hl
  obtain ⟨S⟩ := Fintype.card_pos_iff.1 h0
  unfold cN
  rw [compound_one]
  refine le_trans ?_ (Finset.single_le_sum (f := fun S => ∑ T, |(1 : Matrix _ _ ℝ) S T|)
    (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ S))
  refine le_trans ?_ (Finset.single_le_sum (f := fun T => |(1 : Matrix _ _ ℝ) S T|)
    (fun _ _ => abs_nonneg _) (Finset.mem_univ S))
  simp

lemma cN_pos {l : ℕ} (hl : l ≤ m) {A : Matrix (Fin m) (Fin m) ℝ} (hA : IsUnit A.det) :
    0 < cN l A := by
  refine lt_of_le_of_ne (cN_nonneg l A) fun h => ?_
  have h1 := cN_mul l A A⁻¹
  rw [Matrix.mul_nonsing_inv _ hA, ← h, zero_mul] at h1
  exact absurd ((cN_one hl).trans h1) (by norm_num)

lemma cN_inv {l : ℕ} (hl : l ≤ m) {A : Matrix (Fin m) (Fin m) ℝ} (hA : IsUnit A.det) :
    1 ≤ cN l A * cN l A⁻¹ := by
  have h1 := cN_mul l A A⁻¹
  rw [Matrix.mul_nonsing_inv _ hA] at h1
  exact (cN_one hl).trans h1

/-- the constant of the comparison -/
noncomputable def cK (l m : ℕ) : ℝ :=
  1 + (Fintype.card {S : Finset (Fin m) // S.card = l} : ℝ) ^ 2 * (l.factorial : ℝ)

lemma one_le_cK (l m : ℕ) : 1 ≤ cK l m := by
  unfold cK
  have : (0 : ℝ) ≤ (Fintype.card {S : Finset (Fin m) // S.card = l} : ℝ) ^ 2 *
      (l.factorial : ℝ) := by positivity
  linarith

lemma cN_le_of {l : ℕ} {A : Matrix (Fin m) (Fin m) ℝ} {t : ℝ} (ht : 0 ≤ t)
    (h : ∀ S T, |compound l A S T| ≤ (l.factorial : ℝ) * t) : cN l A ≤ cK l m * t := by
  unfold cN cK
  calc ∑ S, ∑ T, |compound l A S T| ≤ ∑ S : {S : Finset (Fin m) // S.card = l},
        ∑ T : {S : Finset (Fin m) // S.card = l}, (l.factorial : ℝ) * t :=
        Finset.sum_le_sum fun S _ => Finset.sum_le_sum fun T _ => h S T
    _ = (Fintype.card {S : Finset (Fin m) // S.card = l} : ℝ) ^ 2 * (l.factorial : ℝ) * t := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
    _ ≤ _ := by nlinarith

lemma abs_compound_le {l : ℕ} {A : Matrix (Fin m) (Fin m) ℝ} {t : ℝ} (h : ∀ i j, |A i j| ≤ t)
    (S T : {S : Finset (Fin m) // S.card = l}) : |compound l A S T| ≤
        (l.factorial : ℝ) * t ^ l := by
  exact abs_det_le_factorial_mul_pow _ fun i j => h _ _

/-- the compounds are bounded by powers of the entry sum -/
lemma cN_le_pow (l : ℕ) (A : Matrix (Fin m) (Fin m) ℝ) :
    cN l A ≤ cK l m * (max 1 (∑ i, ∑ j, |A i j|)) ^ l := by
  refine cN_le_of (by positivity) fun S T => abs_compound_le (fun i j => ?_) S T
  refine le_trans ?_ (le_max_right _ _)
  exact (Finset.single_le_sum (f := fun j => |A i j|) (fun _ _ => abs_nonneg _)
    (Finset.mem_univ j)).trans (Finset.single_le_sum (f := fun i => ∑ j, |A i j|)
      (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ i))

lemma cN_orth (l : ℕ) {U : Matrix (Fin m) (Fin m) ℝ} (h : ∀ i j, |U i j| ≤ 1) :
    cN l U ≤ cK l m := by
  have := cN_le_of (A := U) (l := l) zero_le_one fun S T => by
    have := abs_compound_le h S T
    simpa using this
  simpa using this

/-- the first `l` indices -/
lemma exists_first {l : ℕ} (hl : l ≤ m) :
    ∃ S : {S : Finset (Fin m) // S.card = l}, subsetEmb S = Fin.castLE hl :=
  exists_subsetEmb_eq (Fin.strictMono_castLE hl)

lemma compound_diag {l : ℕ} (σ : Fin m → ℝ) (S T : {S : Finset (Fin m) // S.card = l}) :
    compound l (diagonal σ) S T =
      (∏ i, σ (subsetEmb S i)) * compound l (1 : Matrix (Fin m) (Fin m) ℝ) S T := by
  rw [compound_apply, compound_apply, ← Matrix.det_diagonal, ← Matrix.det_mul]
  congr 1
  ext i j
  rw [Matrix.diagonal_mul]
  simp only [Matrix.submatrix_apply, Matrix.diagonal_apply, Matrix.one_apply]
  split_ifs <;> simp

lemma prod_eq_exp {l : ℕ} {σ : Fin m → ℝ} (hσ : ∀ i, 0 < σ i) (f : Fin l → Fin m) :
    ∏ i, σ (f i) = Real.exp (∑ i, Real.log (σ (f i))) := by
  rw [Real.exp_sum]
  exact Finset.prod_congr rfl fun i _ => (Real.exp_log (hσ _)).symm

/-- the logarithm of the product of the `l` largest values -/
noncomputable def topS {l : ℕ} (hl : l ≤ m) (σ : Fin m → ℝ) : ℝ :=
  ∑ i : Fin l, Real.log (σ (Fin.castLE hl i))

lemma cN_diag {l : ℕ} (hl : l ≤ m) {σ : Fin m → ℝ} (hσ : ∀ i, 0 < σ i) (ha : Antitone σ) :
    Real.exp (topS hl σ) ≤ cN l (diagonal σ) ∧ cN l (diagonal σ) ≤
        cK l m * Real.exp (topS hl σ) := by
  have hla : Antitone fun i => Real.log (σ i) := fun i j h => Real.log_le_log (hσ _) (ha h)
  constructor
  · obtain ⟨S, hS⟩ := exists_first hl
    unfold cN
    refine le_trans ?_ (Finset.single_le_sum (f := fun S => ∑ T, |compound l (diagonal σ) S T|)
      (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ S))
    refine le_trans ?_ (Finset.single_le_sum (f := fun T => |compound l (diagonal σ) S T|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ S))
    show _ ≤ |compound l (diagonal σ) S S|
    rw [compound_diag, compound_one, Matrix.one_apply_eq, mul_one, prod_eq_exp hσ, hS, topS]
    exact le_abs_self _
  · refine cN_le_of (Real.exp_pos _).le fun S T => ?_
    rw [compound_diag, compound_one, abs_mul, prod_eq_exp hσ, Real.abs_exp]
    have h1 : Real.exp (∑ i, Real.log (σ (subsetEmb S i))) ≤ Real.exp (topS hl σ) :=
      Real.exp_le_exp.2 (Ruelle79.sum_subsetEmb_le hl hla S)
    have h2 : |(1 : Matrix {S : Finset (Fin m) // S.card = l} _ ℝ) S T| ≤ 1 := by
      rw [Matrix.one_apply]; split_ifs <;> simp
    have h3 : (1 : ℝ) ≤ l.factorial := by exact_mod_cast Nat.factorial_pos l
    calc _ ≤ Real.exp (topS hl σ) * 1 :=
          mul_le_mul h1 h2 (abs_nonneg _) (Real.exp_pos _).le
      _ ≤ _ := by rw [mul_one]; nlinarith [Real.exp_pos (topS hl σ)]

/-- the matrix with the columns `v j` -/
noncomputable def colM (v : Fin m → EuclideanSpace ℝ (Fin m)) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i j => v j i

lemma colM_gram (v w : Fin m → EuclideanSpace ℝ (Fin m)) (i j : Fin m) :
    ((colM v)ᵀ * colM w) i j = ⟪v i, w j⟫ := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, colM, Matrix.of_apply, PiLp.inner_apply]
  exact Finset.sum_congr rfl fun k _ => by simp [mul_comm]

lemma mul_colM (A : Matrix (Fin m) (Fin m) ℝ) (v : Fin m → EuclideanSpace ℝ (Fin m)) :
    A * colM v = colM fun j => eM A (v j) := by
  ext i j
  simp only [Matrix.mul_apply, colM, Matrix.of_apply, eM_apply]

lemma colM_orth {v : Fin m → EuclideanSpace ℝ (Fin m)}
    (h : ∀ i j, ⟪v i, v j⟫ = if i = j then (1 : ℝ) else 0) :
    (colM v)ᵀ * colM v = 1 ∧ (∀ i j, |colM v i j| ≤ 1) := by
  constructor
  · ext i j
    rw [colM_gram, h, Matrix.one_apply]
  · intro i j
    have h1 : ‖v j‖ = 1 := by
      have := h j j
      simp only [ite_true] at this
      rw [real_inner_self_eq_norm_sq] at this
      nlinarith [norm_nonneg (v j)]
    calc |colM v i j| = ‖v j i‖ := rfl
      _ ≤ ‖v j‖ := PiLp.norm_apply_le (v j) i
      _ = 1 := h1

/-- **the compounds and the singular values** -/
theorem log_cN {l : ℕ} (hl : l ≤ m) {A : Matrix (Fin m) (Fin m) ℝ} (hA : IsUnit A.det)
    {b : OrthonormalBasis (Fin m) ℝ (EuclideanSpace ℝ (Fin m))} {σ : Fin m → ℝ}
    (h : SV (eM A) b σ) (ha : Antitone σ) :
    |Real.log (cN l A) - topS hl σ| ≤ 3 * Real.log (cK l m) := by
  have hσ := h.pos
  obtain ⟨hU1, hU2⟩ := colM_orth (v := fun j => b j) fun i j => b.inner_eq_ite i j
  let w : Fin m → EuclideanSpace ℝ (Fin m) := fun j => (σ j)⁻¹ • eM A (b j)
  have hw : ∀ i j, ⟪w i, w j⟫ = if i = j then (1 : ℝ) else 0 := fun i j => by
    show ⟪(σ i)⁻¹ • eM A (b i), (σ j)⁻¹ • eM A (b j)⟫ = _
    rw [real_inner_smul_left, real_inner_smul_right, h.orth]
    split_ifs with hij
    · subst hij; have := (hσ i).ne'; field_simp
    · simp
  obtain ⟨hV1, hV2⟩ := colM_orth hw
  set U := colM fun j => b j with hUdef
  set V := colM w with hVdef
  have hU3 : U * Uᵀ = 1 := mul_eq_one_comm.1 hU1
  have hAU : A * U = V * diagonal σ := by
    rw [mul_colM]
    ext i j
    rw [Matrix.mul_diagonal]
    show eM A (b j) i = ((σ j)⁻¹ • eM A (b j)) i * σ j
    have := (hσ j).ne'
    simp only [PiLp.smul_apply, smul_eq_mul]
    field_simp
  have hA2 : A = V * diagonal σ * Uᵀ := by
    rw [← hAU, Matrix.mul_assoc, hU3, Matrix.mul_one]
  have hD : diagonal σ = Vᵀ * A * U := by
    rw [Matrix.mul_assoc, hAU, ← Matrix.mul_assoc, hV1, Matrix.one_mul]
  have hK := one_le_cK l m
  have cU := cN_orth l hU2
  have cUt := cN_orth l (U := Uᵀ) fun i j => hU2 j i
  have cV := cN_orth l hV2
  have cVt := cN_orth l (U := Vᵀ) fun i j => hV2 j i
  obtain ⟨d1, d2⟩ := cN_diag hl hσ ha
  have hpos := cN_pos hl hA
  have e1 : cN l A ≤ cK l m ^ 3 * Real.exp (topS hl σ) := by
    have h1 : cN l A ≤ cN l V * cN l (diagonal σ) * cN l Uᵀ := by
      conv_lhs => rw [hA2]
      exact (cN_mul _ _ _).trans (mul_le_mul_of_nonneg_right (cN_mul _ _ _) (cN_nonneg _ _))
    refine h1.trans ?_
    calc _ ≤ cK l m * (cK l m * Real.exp (topS hl σ)) * cK l m := by
          have h0 := cN_nonneg l (diagonal σ)
          have h0' := cN_nonneg l Uᵀ
          have h0'' := cN_nonneg l V
          gcongr
      _ = _ := by ring
  have e2 : Real.exp (topS hl σ) ≤ cK l m ^ 3 * cN l A := by
    have h1 : cN l (diagonal σ) ≤ cN l Vᵀ * cN l A * cN l U := by
      rw [hD]
      exact (cN_mul _ _ _).trans (mul_le_mul_of_nonneg_right (cN_mul _ _ _) (cN_nonneg _ _))
    refine d1.trans (h1.trans ?_)
    calc _ ≤ cK l m * cN l A * cK l m := by
          have h0' := cN_nonneg l U
          gcongr
      _ ≤ cK l m ^ 3 * cN l A := by
          have : cK l m * cN l A * cK l m = cK l m ^ 2 * cN l A := by ring
          rw [this]
          exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hK (by norm_num)) hpos.le
  have hKp : (0 : ℝ) < cK l m ^ 3 := by positivity
  have f1 := Real.log_le_log hpos e1
  have f2 := Real.log_le_log (Real.exp_pos _) e2
  rw [Real.log_mul hKp.ne' (Real.exp_pos _).ne', Real.log_exp, Real.log_pow] at f1
  rw [Real.log_mul hKp.ne' hpos.ne', Real.log_exp, Real.log_pow] at f2
  push_cast at f1 f2
  rw [abs_le]
  constructor <;> linarith

/-- the measurable substitute of the logarithm of the `i`-th singular value -/
noncomputable def sl (i : Fin m) (A : Matrix (Fin m) (Fin m) ℝ) : ℝ :=
  Real.log (cN (i + 1) A) - Real.log (cN i A)

/-- the constant of `sl_sub` -/
noncomputable def cL (m : ℕ) : ℝ := 6 * ∑ l ∈ Finset.range (m + 1), Real.log (cK l m)

theorem sl_sub {A : Matrix (Fin m) (Fin m) ℝ} (hA : IsUnit A.det)
    {b : OrthonormalBasis (Fin m) ℝ (EuclideanSpace ℝ (Fin m))} {σ : Fin m → ℝ}
    (h : SV (eM A) b σ) (ha : Antitone σ) (i : Fin m) :
    |sl i A - Real.log (σ i)| ≤ cL m := by
  have h1 := log_cN (l := i + 1) i.2 hA h ha
  have h2 := log_cN (l := i) i.2.le hA h ha
  have h3 : topS (l := i + 1) i.2 σ = topS (l := i) i.2.le σ + Real.log (σ i) := by
    unfold topS
    rw [Fin.sum_univ_castSucc]; rfl
  have hle : ∀ l ≤ m, Real.log (cK l m) ≤ ∑ l ∈ Finset.range (m + 1), Real.log (cK l m) :=
    fun l hl => Finset.single_le_sum (f := fun l => Real.log (cK l m))
      (fun l _ => Real.log_nonneg (one_le_cK l m)) (Finset.mem_range.2 (by omega))
  have h4 := hle (i + 1) i.2
  have h5 := hle i i.2.le
  rw [h3] at h1
  unfold sl cL
  rw [abs_le] at h1 h2 ⊢
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

/-- **antitone singular values exist** -/
theorem exists_sv {A : Matrix (Fin m) (Fin m) ℝ} (hA : IsUnit A.det) :
    ∃ (b : OrthonormalBasis (Fin m) ℝ (EuclideanSpace ℝ (Fin m))) (σ : Fin m → ℝ),
      SV (eM A) b σ ∧ Antitone σ ∧ ∀ i, (Aᵀ * A) *ᵥ ⇑(b i) = σ i ^ 2 • ⇑(b i) := by
  have hH := isHermitian_conjTranspose_mul_self A
  let e : Fin m ≃ Fin m :=
    (finCongr (Fintype.card_fin m).symm).trans (Fintype.equivOfCardEq (Fintype.card_fin _))
  have hinj : ∀ v : Fin m → ℝ, A *ᵥ v = 0 → v = 0 := fun v hv => by
    have := congrArg (fun w => A⁻¹ *ᵥ w) hv
    simpa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hA] using this
  have hH2 : ∀ i, (Aᵀ * A) *ᵥ ⇑(hH.eigenvectorBasis i) =
      hH.eigenvalues i • ⇑(hH.eigenvectorBasis i) := fun i => by
    exact (congrArg (fun B : Matrix (Fin m) (Fin m) ℝ => (B * A) *ᵥ ⇑(hH.eigenvectorBasis i))
      (conjTranspose_eq_transpose_of_trivial A)).symm.trans (hH.mulVec_eigenvectorBasis i)
  have hin : ∀ i j, ⟪eM A (hH.eigenvectorBasis i), eM A (hH.eigenvectorBasis j)⟫ =
      if i = j then hH.eigenvalues i else 0 := fun i j => by
    have h1 : ⟪eM A (hH.eigenvectorBasis i), eM A (hH.eigenvectorBasis j)⟫ =
        ⟪hH.eigenvectorBasis i, eM (Aᵀ * A) (hH.eigenvectorBasis j)⟫ := by
      rw [eM_mul]
      have : eM Aᵀ = ContinuousLinearMap.adjoint (eM A) := by
        have := map_star (Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ)) A
        rw [Matrix.star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] at this
        exact this
      rw [this]
      exact (ContinuousLinearMap.adjoint_inner_right (eM A) _ _).symm
    have h2 : eM (Aᵀ * A) (hH.eigenvectorBasis j) =
        hH.eigenvalues j • hH.eigenvectorBasis j := by
      ext k
      exact congrFun (hH2 j) k
    rw [h1, h2, real_inner_smul_right, OrthonormalBasis.inner_eq_ite]
    split_ifs with hij
    · subst hij; simp
    · simp
  have hpos : ∀ i, 0 < hH.eigenvalues i := fun i => by
    have h1 := hin i i
    simp only [ite_true] at h1
    rw [real_inner_self_eq_norm_sq] at h1
    rw [← h1]
    have : eM A (hH.eigenvectorBasis i) ≠ 0 := fun h0 => by
      have h2 := hinj (⇑(hH.eigenvectorBasis i)) (by
        ext k; exact congrArg (fun z : EuclideanSpace ℝ (Fin m) => z k) h0)
      have h3 : hH.eigenvectorBasis i = 0 := by ext k; exact congrFun h2 k
      have h4 := hH.eigenvectorBasis.orthonormal.1 i
      rw [h3, norm_zero] at h4
      exact zero_ne_one h4
    have := norm_pos_iff.2 this
    positivity
  refine ⟨hH.eigenvectorBasis.reindex e.symm, fun i => Real.sqrt (hH.eigenvalues (e i)),
    ⟨fun i => Real.sqrt_pos.2 (hpos _), fun i j => ?_⟩, fun i j hij => ?_, fun i => ?_⟩
  · rw [OrthonormalBasis.reindex_apply, OrthonormalBasis.reindex_apply, Equiv.symm_symm, hin,
      Real.sq_sqrt (hpos _).le]
    simp
  · refine Real.sqrt_le_sqrt ?_
    have h1 : ∀ i, hH.eigenvalues (e i) = hH.eigenvalues₀ (Fin.cast (Fintype.card_fin m).symm i) :=
      fun i => by simp [IsHermitian.eigenvalues, e]
    show hH.eigenvalues (e j) ≤ hH.eigenvalues (e i)
    rw [h1, h1]
    exact hH.eigenvalues₀_antitone hij
  · rw [OrthonormalBasis.reindex_apply, Equiv.symm_symm]
    show _ = Real.sqrt (hH.eigenvalues (e i)) ^ 2 • _
    rw [Real.sq_sqrt (hpos _).le]
    exact hH2 (e i)

/-- **the singular values of the inverse** -/
theorem sl_inv {A : Matrix (Fin m) (Fin m) ℝ} (hA : IsUnit A.det) (i : Fin m) :
    |sl i A⁻¹ + sl (Fin.rev i) A| ≤ 2 * cL m := by
  obtain ⟨b, σ, h, ha, -⟩ := exists_sv hA
  have hσ := h.pos
  have hinv : eM A⁻¹ * eM A = 1 := by
    rw [← eM_mul, Matrix.nonsing_inv_mul _ hA, eM_one]
  let w : Fin m → EuclideanSpace ℝ (Fin m) := fun j => (σ j)⁻¹ • eM A (b j)
  have hw : ∀ i j, ⟪w i, w j⟫ = if i = j then (1 : ℝ) else 0 := fun i j => by
    show ⟪(σ i)⁻¹ • eM A (b i), (σ j)⁻¹ • eM A (b j)⟫ = _
    rw [real_inner_smul_left, real_inner_smul_right, h.orth]
    split_ifs with hij
    · subst hij; have := (hσ i).ne'; field_simp
    · simp
  have hon : Orthonormal ℝ w := orthonormal_iff_ite.2 hw
  have : Nonempty (Fin m) := ⟨i⟩
  let b' : OrthonormalBasis (Fin m) ℝ (EuclideanSpace ℝ (Fin m)) :=
    (basisOfOrthonormalOfCardEqFinrank hon (by simp)).toOrthonormalBasis (by simpa using hon)
  have hb' : ∀ j, b' j = w j := fun j => by simp [b']
  have hAb : ∀ j, eM A⁻¹ (b' j) = (σ j)⁻¹ • b j := fun j => by
    rw [hb']
    show eM A⁻¹ ((σ j)⁻¹ • eM A (b j)) = _
    rw [map_smul]
    exact congrArg (fun F : _ →L[ℝ] EuclideanSpace ℝ (Fin m) => (σ j)⁻¹ • F (b j)) hinv
  have h' : SV (eM A⁻¹) (b'.reindex Fin.revPerm) fun j => (σ (Fin.rev j))⁻¹ := by
    refine ⟨fun j => inv_pos.2 (hσ _), fun i j => ?_⟩
    rw [OrthonormalBasis.reindex_apply, OrthonormalBasis.reindex_apply, hAb, hAb,
      real_inner_smul_left, real_inner_smul_right, OrthonormalBasis.inner_eq_ite]
    simp only [Fin.revPerm_symm, Fin.revPerm_apply, Fin.rev_inj]
    split_ifs with hij
    · subst hij; ring
    · simp
  have ha' : Antitone fun j => (σ (Fin.rev j))⁻¹ := fun i j hij =>
    inv_anti₀ (hσ _) (ha (Fin.rev_le_rev.2 hij))
  have hA' : IsUnit (A⁻¹).det := by
    rw [Matrix.det_nonsing_inv]; exact (Ring.inverse_unit hA.unit).symm ▸ (hA.unit⁻¹).isUnit
  have e1 := sl_sub hA' h' ha' i
  have e2 := sl_sub hA h ha (Fin.rev i)
  simp only [Real.log_inv] at e1
  rw [abs_le] at e1 e2 ⊢
  constructor <;> linarith [e1.1, e1.2, e2.1, e2.2]

lemma measurable_cN (l : ℕ) : Measurable (cN (m := m) l) := by
  refine Continuous.measurable ?_
  unfold cN compound
  fun_prop

lemma measurable_sl (i : Fin m) : Measurable (sl i) :=
  (Real.measurable_log.comp (measurable_cN _)).sub (Real.measurable_log.comp (measurable_cN _))

end Sat19Met
end RationalBilliards
