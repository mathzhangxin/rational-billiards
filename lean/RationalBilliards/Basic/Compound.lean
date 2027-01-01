/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Basic.SingularGap
import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Compound matrices and block-triangular matrices

The `l`-th compound matrix `compound l M` of an `n × n` matrix `M` is the matrix of its `l × l`
minors, indexed by the `l`-subsets `{S : Finset (Fin n) // S.card = l}` of `Fin n` (it is the
matrix of the `l`-th exterior power of `M` in the standard basis; no exterior algebra is used).

**Part A.**
* `compound_mul`, `compound_one`: the compound matrix is multiplicative (Cauchy–Binet);
* `minor_mul_eq_compound`: the Plücker coordinates of `M * P` are obtained from those of `P`
  by applying `compound l M`;
* `compound_sq_le_extNormSq`, `extNormSq_le_sum_compound_sq`: the square `extNormSq l M` of the
  norm of the exterior power lies between the squares of the entries of the compound matrix and
  the square of its Hilbert–Schmidt norm;

**Part B.**  Let `n = d + r`, the first `d` indices being *absolute* and the last `r` being
*kernel* indices, and let `M` be block lower triangular (`IsBlockTri d M`: no entries from
kernel columns to absolute rows).  Grade the `l`-subsets by the number `absCount d S` of their
absolute indices.
* `compound_eq_zero_of_absCount_lt`: `compound l M S' S = 0` if `S'` has more absolute indices
  than `S`;
* `abs_compound_le_of_absCount_eq`: if moreover the kernel block is the identity
  (`IsUnipBlock d M`), then the entries with `absCount d S' = absCount d S = b` are bounded by
  the norm of the `b`-th exterior power of the absolute block;
* `exists_compound_eq_absMinor`: every `b × b` minor of the absolute block is such an entry.

The increasing enumeration `subsetEmb S` lists the absolute indices of `S` first
(`subsetEmb_val_lt_iff`), so the matrix `M.submatrix (subsetEmb S') (subsetEmb S)` is block
lower triangular for the splitting `l = b + (l - b)` and its determinant is the product of the
determinants of the diagonal blocks (`det_submatrix_of_isBlockTri`).
-/

open Finset Function Matrix

namespace RationalBilliards

/-! ### Part A: compound matrices -/

/-- the `l`-th compound matrix: the matrix of `l × l` minors -/
def compound {n : ℕ} (l : ℕ) (M : Matrix (Fin n) (Fin n) ℝ) :
    Matrix {S : Finset (Fin n) // S.card = l} {S : Finset (Fin n) // S.card = l} ℝ :=
  fun S' S => (M.submatrix (subsetEmb S') (subsetEmb S)).det

theorem compound_apply {n l : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (S' S : {S : Finset (Fin n) // S.card = l}) :
    compound l M S' S = (M.submatrix (subsetEmb S') (subsetEmb S)).det :=
  rfl

/-- the compound matrix of a product (Cauchy–Binet) -/
theorem compound_mul {n l : ℕ} (M N : Matrix (Fin n) (Fin n) ℝ) :
    compound l (M * N) = compound l M * compound l N := by
  ext S' S
  have h : (M * N).submatrix (subsetEmb S') (subsetEmb S) =
      M.submatrix (subsetEmb S') id * N.submatrix id (subsetEmb S) := by
    ext i j
    simp [Matrix.mul_apply]
  rw [compound_apply, h, det_mul_eq_sum_minors, Matrix.mul_apply]
  rfl

theorem compound_one {n l : ℕ} : compound l (1 : Matrix (Fin n) (Fin n) ℝ) = 1 := by
  ext S' S
  rw [compound_apply, Matrix.one_apply]
  by_cases hS : S' = S
  · subst hS
    rw [ite_eq_left rfl, Matrix.submatrix_one _ (subsetEmb_injective S'), det_one]
  · rw [ite_eq_right hS]
    obtain ⟨i, hi', hi⟩ : ∃ i ∈ S'.1, i ∉ S.1 := by
      by_contra hcon
      push Not at hcon
      exact hS (Subtype.ext (Finset.eq_of_subset_of_card_le hcon (by rw [S.2, S'.2])))
    obtain ⟨p, -, rfl⟩ := Finset.mem_image.1 ((image_subsetEmb S').symm ▸ hi')
    refine det_eq_zero_of_row_eq_zero p fun q => ?_
    rw [submatrix_apply, Matrix.one_apply, ite_eq_right]
    exact fun heq => hi (heq ▸ subsetEmb_mem S q)

/-- the Plücker coordinates of `M * P` -/
theorem minor_mul_eq_compound {n l : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (P : Matrix (Fin n) (Fin l) ℝ) (S' : {S : Finset (Fin n) // S.card = l}) :
    minor (M * P) S' = ∑ S, compound l M S' S * minor P S :=
  minor_mul M P S'

/-- the squares of the entries of a column of the compound matrix add up to the squared volume
of the image of a coordinate plane -/
theorem sum_compound_sq_eq_gramDet {n l : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (S : {S : Finset (Fin n) // S.card = l}) :
    ∑ S', compound l M S' S ^ 2 = gramDet (M.submatrix id (subsetEmb S)) := by
  rw [gramDet_eq_sum_sq]
  rfl

theorem compound_sq_le_extNormSq {n l : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (S' S : {S : Finset (Fin n) // S.card = l}) : compound l M S' S ^ 2 ≤ extNormSq l M := by
  refine le_trans ?_ (gramDet_submatrix_le_extNormSq M S)
  rw [← sum_compound_sq_eq_gramDet]
  exact Finset.single_le_sum
    (f := fun T : {S : Finset (Fin n) // S.card = l} => compound l M T S ^ 2)
    (fun T _ => sq_nonneg _) (Finset.mem_univ S')

theorem extNormSq_le_sum_compound_sq {n l : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    extNormSq l M ≤ ∑ S', ∑ S, compound l M S' S ^ 2 := by
  refine extNormSq_le_of_forall
    (Finset.sum_nonneg fun S' _ => Finset.sum_nonneg fun S _ => sq_nonneg _) fun P => ?_
  rw [gramDet_eq_sum_sq, gramDet_eq_sum_sq, Finset.sum_mul]
  refine Finset.sum_le_sum fun S' _ => ?_
  rw [minor_mul_eq_compound]
  exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _

theorem abs_compound_le_sqrt_extNormSq {n l : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (S' S : {S : Finset (Fin n) // S.card = l}) :
    |compound l M S' S| ≤ Real.sqrt (extNormSq l M) :=
  Real.abs_le_sqrt (compound_sq_le_extNormSq M S' S)

theorem sqrt_extNormSq_le_sum_abs_compound {n l : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    Real.sqrt (extNormSq l M) ≤ ∑ S', ∑ S, |compound l M S' S| := by
  have h0 : ∀ S' : {S : Finset (Fin n) // S.card = l}, 0 ≤ ∑ S, |compound l M S' S| :=
    fun S' => Finset.sum_nonneg fun S _ => abs_nonneg _
  rw [Real.sqrt_le_left (Finset.sum_nonneg fun S' _ => h0 S')]
  calc extNormSq l M ≤ ∑ S', ∑ S, compound l M S' S ^ 2 := extNormSq_le_sum_compound_sq M
    _ = ∑ S', ∑ S, |compound l M S' S| ^ 2 := by simp only [sq_abs]
    _ ≤ ∑ S', (∑ S, |compound l M S' S|) ^ 2 :=
        Finset.sum_le_sum fun S' _ => Finset.sum_sq_le_sq_sum_of_nonneg fun S _ => abs_nonneg _
    _ ≤ (∑ S', ∑ S, |compound l M S' S|) ^ 2 :=
        Finset.sum_sq_le_sq_sum_of_nonneg fun S' _ => h0 S'

/-! ### Part B: block-triangular matrices -/

/-- number of absolute indices in a subset -/
def absCount (d : ℕ) {n : ℕ} (S : Finset (Fin n)) : ℕ :=
  (S.filter fun i : Fin n => (i : ℕ) < d).card

/-- block lower triangular: no entries from kernel columns to absolute rows -/
def IsBlockTri (d : ℕ) {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ i j : Fin n, (i : ℕ) < d → d ≤ (j : ℕ) → M i j = 0

/-- the kernel block is the identity -/
def IsUnipBlock (d : ℕ) {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ i j : Fin n, d ≤ (i : ℕ) → d ≤ (j : ℕ) → M i j = if i = j then 1 else 0

theorem absCount_le {d n l : ℕ} (S : {S : Finset (Fin n) // S.card = l}) :
    absCount d S.1 ≤ l :=
  (Finset.card_filter_le _ _).trans_eq S.2

/-- the increasing enumeration of a subset lists its absolute indices first -/
theorem subsetEmb_val_lt_iff {n l : ℕ} (d : ℕ) (S : {S : Finset (Fin n) // S.card = l})
    (q : Fin l) : (subsetEmb S q : ℕ) < d ↔ (q : ℕ) < absCount d S.1 := by
  constructor
  · intro hq
    have hsub : (Finset.Iic q).image (subsetEmb S) ⊆ S.1.filter fun i : Fin n => (i : ℕ) < d := by
      intro i hi
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hi
      refine Finset.mem_filter.2 ⟨subsetEmb_mem S p, lt_of_le_of_lt ?_ hq⟩
      exact Fin.le_def.1 ((subsetEmb_strictMono S).monotone (Finset.mem_Iic.1 hp))
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ (subsetEmb_injective S), Fin.card_Iic] at hcard
    unfold absCount
    omega
  · intro hq
    by_contra hcon
    have hsub : (S.1.filter fun i : Fin n => (i : ℕ) < d) ⊆ (Finset.Iio q).image (subsetEmb S) := by
      intro i hi
      obtain ⟨hiS, hid⟩ := Finset.mem_filter.1 hi
      obtain ⟨p, -, rfl⟩ := Finset.mem_image.1 ((image_subsetEmb S).symm ▸ hiS)
      refine Finset.mem_image.2 ⟨p, Finset.mem_Iio.2 ?_, rfl⟩
      by_contra hpq
      have := Fin.le_def.1 ((subsetEmb_strictMono S).monotone (not_lt.1 hpq))
      omega
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ (subsetEmb_injective S), Fin.card_Iio] at hcard
    unfold absCount at hq
    omega

/-- the number of absolute indices is determined by the increasing enumeration -/
theorem absCount_eq_of_forall {d n l b : ℕ} (S : {S : Finset (Fin n) // S.card = l})
    (hbl : b ≤ l) (h : ∀ q : Fin l, (subsetEmb S q : ℕ) < d ↔ (q : ℕ) < b) :
    absCount d S.1 = b := by
  have hle := absCount_le (d := d) S
  rcases lt_trichotomy (absCount d S.1) b with hlt | heq | hgt
  · have h1 := (h ⟨absCount d S.1, by omega⟩).2 hlt
    have h2 := (subsetEmb_val_lt_iff d S ⟨absCount d S.1, by omega⟩).1 h1
    exact absurd h2 (lt_irrefl _)
  · exact heq
  · have h1 := (subsetEmb_val_lt_iff d S ⟨b, by omega⟩).2 hgt
    have h2 := (h ⟨b, by omega⟩).1 h1
    exact absurd h2 (lt_irrefl _)

/-- a strictly increasing map `Fin k → Fin n` is the increasing enumeration of its image -/
theorem exists_subsetEmb_eq {n k : ℕ} {f : Fin k → Fin n} (hf : StrictMono f) :
    ∃ T : {S : Finset (Fin n) // S.card = k}, subsetEmb T = f := by
  refine ⟨⟨Finset.univ.image f, by
    rw [Finset.card_image_of_injective _ hf.injective, Finset.card_univ, Fintype.card_fin]⟩, ?_⟩
  exact (Finset.orderEmbOfFin_unique _
    (fun x => Finset.mem_image_of_mem f (Finset.mem_univ x)) hf).symm

/-- the compound matrix is triangular for the grading by the number of absolute indices -/
theorem compound_eq_zero_of_absCount_lt {d n l : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : IsBlockTri d M) (S' S : {S : Finset (Fin n) // S.card = l})
    (h : absCount d S.1 < absCount d S'.1) : compound l M S' S = 0 := by
  have hle := absCount_le (d := d) S'
  rw [compound_apply, det_apply]
  refine Finset.sum_eq_zero fun σ _ => ?_
  -- some row `σ i` among the first `absCount d S'` meets a column `i` beyond `absCount d S`
  obtain ⟨i, hi, hσi⟩ : ∃ i : Fin l, absCount d S.1 ≤ (i : ℕ) ∧ ((σ i : Fin l) : ℕ) <
      absCount d S'.1 := by
    by_contra hcon
    push Not at hcon
    have hinj : (Finset.univ.filter fun i : Fin l => (i : ℕ) < absCount d S'.1).card ≤
        (Finset.univ.filter fun i : Fin l => (i : ℕ) < absCount d S.1).card := by
      refine Finset.card_le_card_of_injOn σ.symm (fun j hj => ?_) σ.symm.injective.injOn
      have hj' : (j : ℕ) < absCount d S'.1 := (Finset.mem_filter.1 hj).2
      refine Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩)
      by_contra hge
      have := hcon (σ.symm j) (not_lt.1 hge)
      rw [Equiv.apply_symm_apply] at this
      omega
    rw [Fin.card_filter_val_lt, Fin.card_filter_val_lt] at hinj
    omega
  have hzero : (M.submatrix (subsetEmb S') (subsetEmb S)) (σ i) i = 0 :=
    hM _ _ ((subsetEmb_val_lt_iff d S' (σ i)).2 hσi)
      (not_lt.1 fun hlt => absurd ((subsetEmb_val_lt_iff d S i).1 hlt) (not_lt.2 hi))
  rw [Finset.prod_eq_zero (f := fun k => (M.submatrix (subsetEmb S') (subsetEmb S)) (σ k) k)
    (Finset.mem_univ i) hzero, smul_zero]

/-! ### The block decomposition of a minor -/

/-- the indices beyond the first `b` -/
private def highIdx {b l : ℕ} (hbl : b ≤ l) (q : Fin (l - b)) : Fin l :=
  ⟨b + q, by omega⟩

private lemma highIdx_strictMono {b l : ℕ} (hbl : b ≤ l) : StrictMono (highIdx hbl) := by
  intro p q hpq
  have := Fin.lt_def.1 hpq
  exact Fin.lt_def.2 (by simp only [highIdx]; omega)

/-- the determinant of a block lower triangular submatrix is the product of the determinants
of its diagonal blocks -/
private theorem det_submatrix_of_isBlockTri {d n l b : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : IsBlockTri d M) (hbl : b ≤ l) {f' f : Fin l → Fin n}
    (hf' : ∀ q : Fin l, (q : ℕ) < b → (f' q : ℕ) < d)
    (hf : ∀ q : Fin l, b ≤ (q : ℕ) → d ≤ (f q : ℕ)) :
    (M.submatrix f' f).det =
      (M.submatrix (f' ∘ Fin.castLE hbl) (f ∘ Fin.castLE hbl)).det *
        (M.submatrix (f' ∘ highIdx hbl) (f ∘ highIdx hbl)).det := by
  have h : b + (l - b) = l := by omega
  obtain ⟨e, hl, hr⟩ : ∃ e : Fin b ⊕ Fin (l - b) ≃ Fin l,
      (∀ p, e (Sum.inl p) = Fin.castLE hbl p) ∧ ∀ q, e (Sum.inr q) = highIdx hbl q :=
    ⟨finSumFinEquiv.trans (finCongr h), fun p => Fin.ext (by simp),
      fun q => Fin.ext (by simp [highIdx])⟩
  have hX : (M.submatrix f' f).submatrix e e =
      fromBlocks (M.submatrix (f' ∘ Fin.castLE hbl) (f ∘ Fin.castLE hbl)) 0
        (M.submatrix (f' ∘ highIdx hbl) (f ∘ Fin.castLE hbl))
        (M.submatrix (f' ∘ highIdx hbl) (f ∘ highIdx hbl)) := by
    ext (p | p) (q | q)
    · simp [hl]
    · simp only [submatrix_apply, hl, hr, fromBlocks_apply₁₂]
      exact hM _ _ (hf' _ (by simp)) (hf _ (by simp [highIdx]))
    · simp [hl, hr]
    · simp [hr]
  rw [← det_submatrix_equiv_self e, hX, det_fromBlocks_zero₁₂]

/-- a minor of the identity matrix has absolute value at most `1` -/
private lemma abs_det_one_submatrix_le {n k : ℕ} {g' g : Fin k → Fin n} (hg' : StrictMono g')
    (hg : StrictMono g) : |((1 : Matrix (Fin n) (Fin n) ℝ).submatrix g' g).det| ≤ 1 := by
  obtain ⟨T', rfl⟩ := exists_subsetEmb_eq hg'
  obtain ⟨T, rfl⟩ := exists_subsetEmb_eq hg
  rw [← compound_apply, compound_one, Matrix.one_apply]
  split_ifs <;> simp

/-- a strictly increasing family of absolute indices comes from a subset of `Fin d` -/
private lemma exists_castAdd_subsetEmb_eq {d r k : ℕ} {g : Fin k → Fin (d + r)}
    (hg : StrictMono g) (hgd : ∀ q, (g q : ℕ) < d) :
    ∃ T : {S : Finset (Fin d) // S.card = k}, ∀ q, Fin.castAdd r (subsetEmb T q) = g q := by
  obtain ⟨T, hT⟩ := exists_subsetEmb_eq (f := fun q => (⟨g q, hgd q⟩ : Fin d))
    (fun p q hpq => Fin.lt_def.2 (Fin.lt_def.1 (hg hpq)))
  exact ⟨T, fun q => Fin.ext (by rw [hT]; rfl)⟩

/-- the grade-diagonal entries are minors of the absolute block -/
theorem abs_compound_le_of_absCount_eq {d r l : ℕ} {M : Matrix (Fin (d + r)) (Fin (d + r)) ℝ}
    (hM : IsBlockTri d M) (hM' : IsUnipBlock d M)
    (S' S : {S : Finset (Fin (d + r)) // S.card = l}) (h : absCount d S'.1 = absCount d S.1) :
    |compound l M S' S| ≤
      Real.sqrt (extNormSq (absCount d S.1) (M.submatrix (Fin.castAdd r) (Fin.castAdd r))) := by
  have hbl : absCount d S.1 ≤ l := absCount_le S
  have hlow' : ∀ q : Fin l, (q : ℕ) < absCount d S.1 → (subsetEmb S' q : ℕ) < d :=
    fun q hq => (subsetEmb_val_lt_iff d S' q).2 (h ▸ hq)
  have hlow : ∀ q : Fin l, (q : ℕ) < absCount d S.1 → (subsetEmb S q : ℕ) < d :=
    fun q hq => (subsetEmb_val_lt_iff d S q).2 hq
  have hhigh' : ∀ q : Fin l, absCount d S.1 ≤ (q : ℕ) → d ≤ (subsetEmb S' q : ℕ) :=
    fun q hq => not_lt.1 fun hlt =>
      absurd ((subsetEmb_val_lt_iff d S' q).1 hlt) (not_lt.2 (h ▸ hq))
  have hhigh : ∀ q : Fin l, absCount d S.1 ≤ (q : ℕ) → d ≤ (subsetEmb S q : ℕ) :=
    fun q hq => not_lt.1 fun hlt => absurd ((subsetEmb_val_lt_iff d S q).1 hlt) (not_lt.2 hq)
  rw [compound_apply, det_submatrix_of_isBlockTri hM hbl hlow' hhigh, abs_mul]
  -- the upper left block is a minor of the absolute block
  have h1 : |(M.submatrix (subsetEmb S' ∘ Fin.castLE hbl) (subsetEmb S ∘ Fin.castLE hbl)).det| ≤
      Real.sqrt (extNormSq (absCount d S.1) (M.submatrix (Fin.castAdd r) (Fin.castAdd r))) := by
    obtain ⟨T', hT'⟩ := exists_castAdd_subsetEmb_eq (r := r)
      ((subsetEmb_strictMono S').comp (Fin.strictMono_castLE hbl))
      (fun q => hlow' _ (by simp))
    obtain ⟨T, hT⟩ := exists_castAdd_subsetEmb_eq (r := r)
      ((subsetEmb_strictMono S).comp (Fin.strictMono_castLE hbl))
      (fun q => hlow _ (by simp))
    have hsub : M.submatrix (subsetEmb S' ∘ Fin.castLE hbl) (subsetEmb S ∘ Fin.castLE hbl) =
        (M.submatrix (Fin.castAdd r) (Fin.castAdd r)).submatrix (subsetEmb T')
          (subsetEmb T) := by
      ext p q
      simp only [submatrix_apply, hT', hT]
    rw [hsub, ← compound_apply]
    exact abs_compound_le_sqrt_extNormSq _ T' T
  -- the lower right block is a minor of the identity
  have h2 : |(M.submatrix (subsetEmb S' ∘ highIdx hbl) (subsetEmb S ∘ highIdx hbl)).det| ≤ 1 := by
    have hsub : M.submatrix (subsetEmb S' ∘ highIdx hbl) (subsetEmb S ∘ highIdx hbl) =
        (1 : Matrix (Fin (d + r)) (Fin (d + r)) ℝ).submatrix (subsetEmb S' ∘ highIdx hbl)
          (subsetEmb S ∘ highIdx hbl) := by
      ext p q
      simp only [submatrix_apply, Function.comp_apply, Matrix.one_apply]
      exact hM' _ _ (hhigh' _ (by simp [highIdx])) (hhigh _ (by simp [highIdx]))
    rw [hsub]
    exact abs_det_one_submatrix_le ((subsetEmb_strictMono S').comp (highIdx_strictMono hbl))
      ((subsetEmb_strictMono S).comp (highIdx_strictMono hbl))
  calc _ ≤ Real.sqrt (extNormSq (absCount d S.1)
        (M.submatrix (Fin.castAdd r) (Fin.castAdd r))) * 1 :=
        mul_le_mul h1 h2 (abs_nonneg _) (Real.sqrt_nonneg _)
    _ = _ := mul_one _

/-- the enumeration of a subset of the absolute indices followed by the first kernel indices -/
private def extEmb {d r l b : ℕ} (hlr : l - b ≤ r) (T : {S : Finset (Fin d) // S.card = b})
    (q : Fin l) : Fin (d + r) :=
  if h : (q : ℕ) < b then Fin.castAdd r (subsetEmb T ⟨q, h⟩)
  else ⟨d + ((q : ℕ) - b), by have := q.2; omega⟩

private lemma extEmb_val_lt_iff {d r l b : ℕ} (hlr : l - b ≤ r)
    (T : {S : Finset (Fin d) // S.card = b}) (q : Fin l) :
    (extEmb hlr T q : ℕ) < d ↔ (q : ℕ) < b := by
  unfold extEmb
  split_ifs with h
  · simp [h]
  · simp [h]

private lemma extEmb_strictMono {d r l b : ℕ} (hlr : l - b ≤ r)
    (T : {S : Finset (Fin d) // S.card = b}) : StrictMono (extEmb (l := l) hlr T) := by
  intro p q hpq
  have hpq' := Fin.lt_def.1 hpq
  rw [Fin.lt_def]
  unfold extEmb
  split_ifs with hp hq hq
  · exact Fin.lt_def.1 (subsetEmb_strictMono T (show (⟨p, hp⟩ : Fin b) < ⟨q, hq⟩ from hpq'))
  · have := (subsetEmb T ⟨p, hp⟩).2
    simp only [Fin.val_castAdd]
    omega
  · omega
  · simp only
    omega

/-- every minor of the absolute block of degree `b` appears as a grade-diagonal entry of the
compound matrix of degree `l`, when `l - b ≤ r` -/
theorem exists_compound_eq_absMinor {d r l b : ℕ} {M : Matrix (Fin (d + r)) (Fin (d + r)) ℝ}
    (hM : IsBlockTri d M) (hM' : IsUnipBlock d M) (hbl : b ≤ l) (hlr : l - b ≤ r)
    (T' T : {S : Finset (Fin d) // S.card = b}) :
    ∃ S' S : {S : Finset (Fin (d + r)) // S.card = l},
      absCount d S'.1 = b ∧ absCount d S.1 = b ∧
      compound l M S' S =
        compound b (M.submatrix (Fin.castAdd r) (Fin.castAdd r)) T' T := by
  obtain ⟨S', hS'⟩ := exists_subsetEmb_eq (extEmb_strictMono (l := l) hlr T')
  obtain ⟨S, hS⟩ := exists_subsetEmb_eq (extEmb_strictMono (l := l) hlr T)
  refine ⟨S', S, absCount_eq_of_forall S' hbl fun q => by rw [hS', extEmb_val_lt_iff],
    absCount_eq_of_forall S hbl fun q => by rw [hS, extEmb_val_lt_iff], ?_⟩
  rw [compound_apply, hS', hS, det_submatrix_of_isBlockTri hM hbl
    (fun q hq => (extEmb_val_lt_iff hlr T' q).2 hq)
    (fun q hq => not_lt.1 fun hlt => absurd ((extEmb_val_lt_iff hlr T q).1 hlt) (not_lt.2 hq))]
  have h1 : M.submatrix (extEmb hlr T' ∘ Fin.castLE hbl) (extEmb hlr T ∘ Fin.castLE hbl) =
      (M.submatrix (Fin.castAdd r) (Fin.castAdd r)).submatrix (subsetEmb T') (subsetEmb T) := by
    ext p q
    simp [extEmb]
  have h2 : M.submatrix (extEmb hlr T' ∘ highIdx hbl) (extEmb hlr T ∘ highIdx hbl) = 1 := by
    ext p q
    have hp : (extEmb hlr T' (highIdx hbl p) : ℕ) = d + p := by simp [extEmb, highIdx]
    have hq : (extEmb hlr T (highIdx hbl q) : ℕ) = d + q := by simp [extEmb, highIdx]
    rw [submatrix_apply, Function.comp_apply, Function.comp_apply,
      hM' _ _ (by omega) (by omega), Matrix.one_apply]
    refine if_congr ?_ rfl rfl
    rw [Fin.ext_iff, Fin.ext_iff, hp, hq]
    omega
  rw [h1, h2, det_one, mul_one, compound_apply]

end RationalBilliards
