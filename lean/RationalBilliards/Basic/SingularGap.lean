/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Basic.ExtNorm

/-!
# Singular gaps and nearly minimal frames

Let `T` be a real `d × d` matrix with `TᵀT = O diag(σ) Oᵀ`, `O` orthogonal (so the `σ i` are the
squared singular values of `T`).  If the smallest singular value of the `k`-th exterior power of
`T` is separated from the others by a gap, then two `k`-planes on which `T` has nearly minimal
volume are nearly equal, and in the limit they coincide.  This is formalised with frames
`P : Matrix (Fin d) (Fin k) ℝ` and their Plücker coordinates `minor (Oᵀ * P) S`, `S` a
`k`-subset of `Fin d`; no exterior algebra is used.

* `gramDet_mul_eq_sum_of_diag`: `gramDet (T * P) = ∑ S, (∏ i ∈ S, σ i) * minor (Oᵀ * P) S ^ 2`
  (Cauchy–Binet for `Wᵀ diag(σ) W`, `W = Oᵀ P`);
* `gramDet_mul_ge_of_gap`: if `∏ i ∈ S₀, σ i = m2` and `∏ i ∈ S, σ i ≥ M2` for `S ≠ S₀`, then
  for a unit frame `gramDet (T * P) ≥ m2 * q ^ 2 + M2 * (1 - q ^ 2)`, `q` the `S₀`-coordinate;
* `one_sub_minor_sq_le_of_gap`: hence `1 - q ^ 2 ≤ η / (M2 - m2)` if
  `gramDet (T * P) ≤ m2 + η`;
* `one_sub_det_sq_le`: two unit frames with `1 - q ^ 2 ≤ δ`, `1 - q' ^ 2 ≤ δ'` satisfy
  `1 - det (Pᵀ P') ^ 2 ≤ 2 * (δ + δ')`;
* `exists_mul_eq_of_det_sq_eq`, `exists_mul_eq_of_det_sq_eq_one`: the equality case of the
  Cauchy–Schwarz inequality `det (Pᵀ P') ^ 2 ≤ gramDet P * gramDet P'`: the two frames span
  the same plane, `P' = P * c` with `c` invertible.

For the equality case, equality in the Cauchy–Schwarz inequality for the Plücker vectors gives
`minor P' S = t * minor P S` for all `S`, with `t ≠ 0`; hence
`det (P'.submatrix f id) = t * det (P.submatrix f id)` for *every* map `f : Fin k → Fin d`
(both sides vanish if `f` is not injective, and an injective `f` is an increasing enumeration
composed with a permutation).  By Cramer's rule the entries of `P * adjugate B`, `B` the
`k × k` block of `P` on the rows of some `S` with `minor P S ≠ 0`, are such determinants, so
`P' * B'⁻¹ = P * B⁻¹`.
-/

open Finset Function Equiv Matrix

namespace RationalBilliards

variable {d k : ℕ}

/-! ### Plücker coordinates and the determinant pairing -/

/-- the determinant pairing of two frames in Plücker coordinates (Cauchy–Binet) -/
theorem det_transpose_mul_eq_sum_minors (P Q : Matrix (Fin d) (Fin k) ℝ) :
    (P.transpose * Q).det =
      ∑ S : {S : Finset (Fin d) // S.card = k}, minor P S * minor Q S := by
  rw [det_mul_eq_sum_minors]
  refine sum_congr rfl fun S _ => ?_
  have h : P.transpose.submatrix id (subsetEmb S) = (P.submatrix (subsetEmb S) id).transpose :=
    rfl
  rw [h, det_transpose, minor, minor]

/-- the squared volume in Plücker coordinates -/
theorem gramDet_eq_sum_sq (P : Matrix (Fin d) (Fin k) ℝ) :
    gramDet P = ∑ S : {S : Finset (Fin d) // S.card = k}, minor P S ^ 2 :=
  det_transpose_mul_self_eq_sum_sq P

private lemma mul_transpose_eq_one {O : Matrix (Fin d) (Fin d) ℝ} (hO : O.transpose * O = 1) :
    O * O.transpose = 1 :=
  mul_eq_one_comm.1 hO

/-- the Plücker vector of `Oᵀ * P` is a unit vector if `P` is a unit frame -/
private lemma sum_minor_sq_eq_one {O : Matrix (Fin d) (Fin d) ℝ} (hO : O.transpose * O = 1)
    {P : Matrix (Fin d) (Fin k) ℝ} (hP : gramDet P = 1) :
    ∑ S : {S : Finset (Fin d) // S.card = k}, minor (O.transpose * P) S ^ 2 = 1 := by
  rw [← gramDet_eq_sum_sq, gramDet_orthogonal_mul
    (by rw [Matrix.transpose_transpose]; exact mul_transpose_eq_one hO), hP]

/-! ### The Gram determinant of `T * P` -/

/-- the Gram determinant of a product, in Plücker coordinates of `OᵀP`, when `TᵀT` is
diagonalised by the orthogonal matrix `O`: `TᵀT = O diag(σ) Oᵀ` -/
theorem gramDet_mul_eq_sum_of_diag {T O : Matrix (Fin d) (Fin d) ℝ} {σ : Fin d → ℝ}
    (_hO : O.transpose * O = 1) (hT : T.transpose * T = O * Matrix.diagonal σ * O.transpose)
    (P : Matrix (Fin d) (Fin k) ℝ) :
    gramDet (T * P) = ∑ S : {S : Finset (Fin d) // S.card = k},
      (∏ i ∈ S.1, σ i) * minor (O.transpose * P) S ^ 2 := by
  obtain ⟨W, hW⟩ : ∃ W : Matrix (Fin d) (Fin k) ℝ, W = O.transpose * P := ⟨_, rfl⟩
  have h1 : (T * P).transpose * (T * P) = W.transpose * Matrix.diagonal σ * W := by
    have hWt : W.transpose = P.transpose * O := by
      rw [hW, Matrix.transpose_mul, Matrix.transpose_transpose]
    calc (T * P).transpose * (T * P) = P.transpose * (T.transpose * T) * P := by
          rw [Matrix.transpose_mul]
          simp only [Matrix.mul_assoc]
      _ = W.transpose * Matrix.diagonal σ * W := by
          rw [hT, hWt, hW]
          simp only [Matrix.mul_assoc]
  rw [gramDet, h1, det_mul_eq_sum_minors, ← hW]
  refine sum_congr rfl fun S _ => ?_
  have h2 : (W.transpose * Matrix.diagonal σ).submatrix id (subsetEmb S) =
      (W.submatrix (subsetEmb S) id).transpose * Matrix.diagonal (σ ∘ subsetEmb S) := by
    ext i j
    simp [Matrix.mul_diagonal]
  have h3 : ∏ j, σ (subsetEmb S j) = ∏ i ∈ S.1, σ i := by
    rw [← image_subsetEmb S, prod_image fun a _ b _ h => subsetEmb_injective S h]
  rw [h2, det_mul, det_transpose, det_diagonal]
  simp only [Function.comp_apply]
  rw [h3, minor]
  ring

/-- **gap inequality**: if one `k`-subset `S₀` of singular directions has volume `m²` and all
others at least `M²`, then `vol(TP)² ≥ m² q² + M² (1 - q²)` for unit frames, where `q` is the
`S₀`-Plücker coordinate -/
theorem gramDet_mul_ge_of_gap {T O : Matrix (Fin d) (Fin d) ℝ} {σ : Fin d → ℝ}
    (hO : O.transpose * O = 1) (hT : T.transpose * T = O * Matrix.diagonal σ * O.transpose)
    (S₀ : {S : Finset (Fin d) // S.card = k}) {m2 M2 : ℝ}
    (hS₀ : ∏ i ∈ S₀.1, σ i = m2)
    (hgap : ∀ S : {S : Finset (Fin d) // S.card = k}, S ≠ S₀ → M2 ≤ ∏ i ∈ S.1, σ i)
    {P : Matrix (Fin d) (Fin k) ℝ} (hP : gramDet P = 1) :
    m2 * minor (O.transpose * P) S₀ ^ 2 + M2 * (1 - minor (O.transpose * P) S₀ ^ 2) ≤
      gramDet (T * P) := by
  have h1 := sum_minor_sq_eq_one hO hP
  rw [← add_sum_erase univ _ (mem_univ S₀)] at h1
  rw [gramDet_mul_eq_sum_of_diag hO hT, ← add_sum_erase univ _ (mem_univ S₀), hS₀,
    show 1 - minor (O.transpose * P) S₀ ^ 2 =
      ∑ S ∈ univ.erase S₀, minor (O.transpose * P) S ^ 2 by linarith, mul_sum]
  exact add_le_add_right (sum_le_sum fun S hS =>
    mul_le_mul_of_nonneg_right (hgap S (ne_of_mem_erase hS)) (sq_nonneg _)) _

/-- consequently a unit frame of nearly minimal volume is nearly aligned with `S₀` -/
theorem one_sub_minor_sq_le_of_gap {T O : Matrix (Fin d) (Fin d) ℝ} {σ : Fin d → ℝ}
    (hO : O.transpose * O = 1) (hT : T.transpose * T = O * Matrix.diagonal σ * O.transpose)
    (S₀ : {S : Finset (Fin d) // S.card = k}) {m2 M2 : ℝ} (hmM : m2 < M2)
    (hS₀ : ∏ i ∈ S₀.1, σ i = m2)
    (hgap : ∀ S : {S : Finset (Fin d) // S.card = k}, S ≠ S₀ → M2 ≤ ∏ i ∈ S.1, σ i)
    {P : Matrix (Fin d) (Fin k) ℝ} (hP : gramDet P = 1) {η : ℝ}
    (hvol : gramDet (T * P) ≤ m2 + η) :
    1 - minor (O.transpose * P) S₀ ^ 2 ≤ η / (M2 - m2) := by
  have h := gramDet_mul_ge_of_gap hO hT S₀ hS₀ hgap hP
  rw [le_div_iff₀ (sub_pos.2 hmM)]
  linarith

/-! ### Two frames nearly aligned with the same coordinate plane -/

/-- two unit vectors with large coordinate at the same index have inner product close to
`±1` -/
private lemma one_sub_sum_mul_sq_le {ι : Type*} [Fintype ι] [DecidableEq ι] (s₀ : ι)
    {p p' : ι → ℝ} (hp : ∑ s, p s ^ 2 = 1) (hp' : ∑ s, p' s ^ 2 = 1) {δ δ' : ℝ}
    (h : 1 - p s₀ ^ 2 ≤ δ) (h' : 1 - p' s₀ ^ 2 ≤ δ') :
    1 - (∑ s, p s * p' s) ^ 2 ≤ 2 * (δ + δ') := by
  rw [← add_sum_erase univ _ (mem_univ s₀)] at hp hp' ⊢
  have hcs : (∑ s ∈ univ.erase s₀, p s * p' s) ^ 2 ≤
      (∑ s ∈ univ.erase s₀, p s ^ 2) * ∑ s ∈ univ.erase s₀, p' s ^ 2 :=
    sum_mul_sq_le_sq_mul_sq _ _ _
  have ha : 0 ≤ ∑ s ∈ univ.erase s₀, p s ^ 2 := sum_nonneg fun s _ => sq_nonneg _
  have hb : 0 ≤ ∑ s ∈ univ.erase s₀, p' s ^ 2 := sum_nonneg fun s _ => sq_nonneg _
  obtain ⟨a, haeq⟩ : ∃ a, a = ∑ s ∈ univ.erase s₀, p s ^ 2 := ⟨_, rfl⟩
  obtain ⟨b, hbeq⟩ : ∃ b, b = ∑ s ∈ univ.erase s₀, p' s ^ 2 := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r, r = ∑ s ∈ univ.erase s₀, p s * p' s := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, q = p s₀ := ⟨_, rfl⟩
  obtain ⟨q', hq'⟩ : ∃ q', q' = p' s₀ := ⟨_, rfl⟩
  rw [← haeq, ← hbeq, ← hr] at hcs
  rw [← haeq] at ha
  rw [← hbeq] at hb
  rw [← haeq, ← hq] at hp
  rw [← hbeq, ← hq'] at hp'
  rw [← hq] at h
  rw [← hq'] at h'
  rw [← hr, ← hq, ← hq']
  have hq2 : q ^ 2 = 1 - a := by linarith
  have hq'2 : q' ^ 2 = 1 - b := by linarith
  have ha1 : a ≤ 1 := by nlinarith [sq_nonneg q]
  have hb1 : b ≤ 1 := by nlinarith [sq_nonneg q']
  -- the cross term
  have hx : (2 * (q * q' * r)) ^ 2 ≤ (a + b) ^ 2 := by
    have e : (2 * (q * q' * r)) ^ 2 = 4 * ((1 - a) * (1 - b) * r ^ 2) := by
      rw [← hq2, ← hq'2]; ring
    have h1 : (1 - a) * (1 - b) * r ^ 2 ≤ 1 * (a * b) :=
      mul_le_mul (by nlinarith) hcs (sq_nonneg r) zero_le_one
    nlinarith [sq_nonneg (a - b)]
  have hx' := abs_le_of_sq_le_sq' hx (add_nonneg ha hb)
  have e : 1 - (q * q' + r) ^ 2 = a + b - a * b - 2 * (q * q' * r) - r ^ 2 := by
    have : (q * q' + r) ^ 2 = q ^ 2 * q' ^ 2 + 2 * (q * q' * r) + r ^ 2 := by ring
    rw [this, hq2, hq'2]; ring
  rw [e]
  nlinarith [sq_nonneg r, mul_nonneg ha hb, hx'.1]

/-- two unit frames that are both nearly aligned with the same coordinate `k`-plane (in any
orthonormal basis `O`) have determinant pairing close to `±1` -/
theorem one_sub_det_sq_le {O : Matrix (Fin d) (Fin d) ℝ} (hO : O.transpose * O = 1)
    (S₀ : {S : Finset (Fin d) // S.card = k}) {P P' : Matrix (Fin d) (Fin k) ℝ}
    (hP : gramDet P = 1) (hP' : gramDet P' = 1) {δ δ' : ℝ}
    (h : 1 - minor (O.transpose * P) S₀ ^ 2 ≤ δ) (h' : 1 - minor (O.transpose * P') S₀ ^ 2 ≤ δ') :
    1 - (P.transpose * P').det ^ 2 ≤ 2 * (δ + δ') := by
  have h1 : P.transpose * P' = (O.transpose * P).transpose * (O.transpose * P') := by
    rw [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc,
      ← Matrix.mul_assoc O, mul_transpose_eq_one hO, Matrix.one_mul]
  rw [h1, det_transpose_mul_eq_sum_minors]
  exact one_sub_sum_mul_sq_le S₀ (sum_minor_sq_eq_one hO hP) (sum_minor_sq_eq_one hO hP') h h'

/-! ### The equality case -/

/-- an injective map `Fin k → Fin d` is an increasing enumeration composed with a
permutation -/
private lemma exists_subsetEmb_comp {f : Fin k → Fin d} (hf : Injective f) :
    ∃ (S : {S : Finset (Fin d) // S.card = k}) (τ : Perm (Fin k)), f = subsetEmb S ∘ τ := by
  let S : {S : Finset (Fin d) // S.card = k} := ⟨univ.image f, by
    rw [card_image_of_injective _ hf, card_univ, Fintype.card_fin]⟩
  have hmem : ∀ i, f i ∈ S.1 := fun i => mem_image_of_mem f (mem_univ i)
  let g : Fin k → Fin k := fun i => (S.1.orderIsoOfFin S.2).symm ⟨f i, hmem i⟩
  have hg : ∀ i, subsetEmb S (g i) = f i := fun i => by
    have h := S.1.coe_orderIsoOfFin_apply S.2 (g i)
    simp only [g, OrderIso.apply_symm_apply] at h
    exact h.symm
  have hginj : Injective g := fun i j hij => hf (by rw [← hg i, ← hg j, hij])
  refine ⟨S, Equiv.ofBijective g (Finite.injective_iff_bijective.1 hginj), ?_⟩
  funext i
  exact (hg i).symm

/-- if the Plücker vectors of two frames are proportional, so are the determinants of all the
`k × k` matrices formed from their rows (with repetitions and in any order) -/
private lemma det_submatrix_eq_of_minor_eq {P P' : Matrix (Fin d) (Fin k) ℝ} {t : ℝ}
    (h : ∀ S : {S : Finset (Fin d) // S.card = k}, minor P' S = t * minor P S)
    (f : Fin k → Fin d) : (P'.submatrix f id).det = t * (P.submatrix f id).det := by
  by_cases hf : Injective f
  · obtain ⟨S, τ, rfl⟩ := exists_subsetEmb_comp hf
    have e : ∀ Q : Matrix (Fin d) (Fin k) ℝ,
        (Q.submatrix (subsetEmb S ∘ τ) id).det = Perm.sign τ * minor Q S := fun Q => by
      have h' : Q.submatrix (subsetEmb S ∘ τ) id = (Q.submatrix (subsetEmb S) id).submatrix τ id :=
        rfl
      rw [h', det_permute, minor]
    rw [e, e, h]
    ring
  · obtain ⟨i, j, hij, hne⟩ : ∃ i j, f i = f j ∧ i ≠ j := by
      simpa [Injective] using hf
    have e : ∀ Q : Matrix (Fin d) (Fin k) ℝ, (Q.submatrix f id).det = 0 := fun Q =>
      det_zero_of_row_eq hne (by ext a; simp [hij])
    rw [e, e, mul_zero]

/-- Cramer's rule: the entries of `P * adjugate B`, `B` a `k × k` block of rows of `P`, are
the determinants of the blocks obtained by replacing one row -/
private lemma mul_adjugate_submatrix_apply (P : Matrix (Fin d) (Fin k) ℝ) (g : Fin k → Fin d)
    (i : Fin d) (j : Fin k) :
    (P * adjugate (P.submatrix g id)) i j = (P.submatrix (Function.update g j i) id).det := by
  have h : P.submatrix (Function.update g j i) id = (P.submatrix g id).updateRow j (P i) := by
    ext a b
    by_cases ha : a = j
    · subst ha
      simp
    · simp [ha]
  rw [h, ← cramer_transpose_apply, cramer_eq_adjugate_mulVec, ← adjugate_transpose]
  simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, mul_comm]

/-- the same for arbitrary injective frames: equality in the Cauchy–Schwarz inequality
`det (PᵀP')² ≤ gramDet P * gramDet P'` -/
theorem exists_mul_eq_of_det_sq_eq {P P' : Matrix (Fin d) (Fin k) ℝ}
    (hP : 0 < gramDet P) (hP' : 0 < gramDet P')
    (h : (P.transpose * P').det ^ 2 = gramDet P * gramDet P') :
    ∃ c : Matrix (Fin k) (Fin k) ℝ, IsUnit c.det ∧ P' = P * c := by
  rw [det_transpose_mul_eq_sum_minors, gramDet_eq_sum_sq P, gramDet_eq_sum_sq P'] at h
  rw [gramDet_eq_sum_sq] at hP hP'
  -- equality in the Cauchy–Schwarz inequality for the Plücker vectors
  obtain ⟨t, ht, hmin⟩ : ∃ t : ℝ, t ≠ 0 ∧
      ∀ S : {S : Finset (Fin d) // S.card = k}, minor P' S = t * minor P S := by
    obtain ⟨a, ha⟩ : ∃ a, a = ∑ S : {S : Finset (Fin d) // S.card = k}, minor P S ^ 2 :=
      ⟨_, rfl⟩
    obtain ⟨a', ha'⟩ : ∃ a', a' = ∑ S : {S : Finset (Fin d) // S.card = k}, minor P' S ^ 2 :=
      ⟨_, rfl⟩
    obtain ⟨b, hb⟩ : ∃ b, b = ∑ S : {S : Finset (Fin d) // S.card = k},
      minor P S * minor P' S := ⟨_, rfl⟩
    rw [← ha, ← ha', ← hb] at h
    rw [← ha] at hP
    rw [← ha'] at hP'
    have hkey : ∑ S : {S : Finset (Fin d) // S.card = k},
        (a * minor P' S - b * minor P S) ^ 2 = 0 := by
      have e : ∀ S : {S : Finset (Fin d) // S.card = k}, (a * minor P' S - b * minor P S) ^ 2 =
          a ^ 2 * minor P' S ^ 2 - 2 * a * b * (minor P S * minor P' S) +
            b ^ 2 * minor P S ^ 2 := fun S => by ring
      rw [sum_congr rfl fun S _ => e S, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum,
        ← mul_sum, ← ha, ← ha', ← hb]
      linear_combination (-a) * h
    have hb0 : b ≠ 0 := fun h0 => by
      rw [h0] at h
      nlinarith [mul_pos hP hP']
    refine ⟨b / a, div_ne_zero hb0 hP.ne', fun S => ?_⟩
    have h1 := (sum_eq_zero_iff_of_nonneg fun S _ => sq_nonneg _).1 hkey S (mem_univ S)
    have h2 : a * minor P' S = b * minor P S := sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h1)
    field_simp
    linarith
  -- a nonvanishing Plücker coordinate of `P`
  obtain ⟨S, -, hS⟩ := exists_ne_zero_of_sum_ne_zero hP.ne'
  have hB : (P.submatrix (subsetEmb S) id).det ≠ 0 := fun h0 => hS (by rw [minor, h0]; simp)
  have hB' : (P'.submatrix (subsetEmb S) id).det = t * (P.submatrix (subsetEmb S) id).det :=
    hmin S
  have hB'0 : (P'.submatrix (subsetEmb S) id).det ≠ 0 := by
    rw [hB']
    exact mul_ne_zero ht hB
  have hadj : P' * adjugate (P'.submatrix (subsetEmb S) id) =
      t • (P * adjugate (P.submatrix (subsetEmb S) id)) := by
    ext i j
    rw [Matrix.smul_apply, mul_adjugate_submatrix_apply, mul_adjugate_submatrix_apply,
      det_submatrix_eq_of_minor_eq hmin, smul_eq_mul]
  have hinv : P' * (P'.submatrix (subsetEmb S) id)⁻¹ = P * (P.submatrix (subsetEmb S) id)⁻¹ := by
    rw [Matrix.inv_def, Matrix.inv_def, Matrix.mul_smul, Matrix.mul_smul, hadj, hB',
      Ring.inverse_eq_inv', smul_smul, mul_inv, mul_comm t⁻¹, mul_assoc,
      inv_mul_cancel₀ ht, mul_one]
  refine ⟨(P.submatrix (subsetEmb S) id)⁻¹ * P'.submatrix (subsetEmb S) id, ?_, ?_⟩
  · rw [det_mul]
    exact (Matrix.isUnit_nonsing_inv_det_iff.2 (isUnit_iff_ne_zero.2 hB)).mul
      (isUnit_iff_ne_zero.2 hB'0)
  · rw [← Matrix.mul_assoc, ← hinv, Matrix.mul_assoc,
      Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hB'0), Matrix.mul_one]

/-- **equality case**: unit frames with determinant pairing `±1` span the same plane -/
theorem exists_mul_eq_of_det_sq_eq_one {P P' : Matrix (Fin d) (Fin k) ℝ}
    (hP : gramDet P = 1) (hP' : gramDet P' = 1) (h : (P.transpose * P').det ^ 2 = 1) :
    ∃ c : Matrix (Fin k) (Fin k) ℝ, IsUnit c.det ∧ P' = P * c :=
  exists_mul_eq_of_det_sq_eq (by rw [hP]; exact one_pos) (by rw [hP']; exact one_pos)
    (by rw [h, hP, hP', mul_one])

end RationalBilliards
