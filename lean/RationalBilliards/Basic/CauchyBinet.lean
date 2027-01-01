/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# The Cauchy–Binet formula and volumes of `l`-frames

For `A : Matrix (Fin l) (Fin d) R` and `B : Matrix (Fin d) (Fin l) R` over a commutative ring,
`det (A * B) = ∑ S, det (A restricted to the columns S) * det (B restricted to the rows S)`,
the sum running over the `l`-element subsets `S` of `Fin d` (`det_mul_eq_sum_minors`).

**Indexing.** The `l`-subsets are indexed by the subtype `{S : Finset (Fin d) // S.card = l}`
(a `Fintype` with `d.choose l` elements), and `subsetEmb S : Fin l → Fin d` is the increasing
enumeration `S.1.orderEmbOfFin S.2`.  (A total function `Finset (Fin d) → Fin l → Fin d` does
not exist when `d = 0 < l`, so the enumeration is only defined on the subtype.)

**Proof.** Expanding the determinant and the entries of the product as in `Matrix.det_mul`,
`det (A * B) = ∑ f : Fin l → Fin d, det (A.submatrix id f) * ∏ i, B (f i) i`.  The terms with `f`
not injective vanish (two equal columns).  The injective `f` with image `S` are exactly the
`subsetEmb S ∘ τ`, `τ` a permutation of `Fin l`; for these
`det (A.submatrix id f) = sign τ * det (A.submatrix id (subsetEmb S))`, and the signed sum over
`τ` of `∏ i, B (subsetEmb S (τ i)) i` is the determinant of `B.submatrix (subsetEmb S) id`.

Consequences, for `P : Matrix (Fin d) (Fin l) R` with maximal minors `minor P S`:

* `det_transpose_mul_self_eq_sum_sq`: the Gram determinant `det (Pᵀ * P)` is the sum of the
  squares of the maximal minors; over `ℝ` it is nonnegative (`det_transpose_mul_self_nonneg`);
* `minor_mul`: the maximal minors (Plücker coordinates) of `A * P`;
* `det_gram_mul_le`: `det ((A P)ᵀ (A P)) ≤ C(d, l) * M * det (Pᵀ P)` if `M` bounds the Gram
  determinants of the images under `A` of the coordinate `l`-planes.
-/

open Finset Function Equiv Matrix

namespace RationalBilliards

variable {R : Type*} [CommRing R] {l d : ℕ}

/-- The increasing enumeration `Fin l → Fin d` of an `l`-element subset of `Fin d`. -/
def subsetEmb (S : {S : Finset (Fin d) // S.card = l}) : Fin l → Fin d :=
  S.1.orderEmbOfFin S.2

theorem subsetEmb_injective (S : {S : Finset (Fin d) // S.card = l}) :
    Injective (subsetEmb S) :=
  (S.1.orderEmbOfFin S.2).injective

theorem subsetEmb_strictMono (S : {S : Finset (Fin d) // S.card = l}) :
    StrictMono (subsetEmb S) :=
  (S.1.orderEmbOfFin S.2).strictMono

theorem image_subsetEmb (S : {S : Finset (Fin d) // S.card = l}) :
    (univ : Finset (Fin l)).image (subsetEmb S) = S.1 :=
  S.1.image_orderEmbOfFin_univ S.2

theorem subsetEmb_mem (S : {S : Finset (Fin d) // S.card = l}) (i : Fin l) :
    subsetEmb S i ∈ S.1 :=
  S.1.orderEmbOfFin_mem S.2 i

/-- The number of `l`-element subsets of `Fin d`. -/
theorem card_subsets (l d : ℕ) :
    Fintype.card {S : Finset (Fin d) // S.card = l} = d.choose l := by
  rw [Fintype.card_of_subtype (powersetCard l (univ : Finset (Fin d)))
    (fun S => by simp [mem_powersetCard])]
  simp

/-- The maximal minor of a `d × l` matrix on the rows in the `l`-subset `S`. -/
def minor (P : Matrix (Fin d) (Fin l) R) (S : {S : Finset (Fin d) // S.card = l}) : R :=
  (P.submatrix (subsetEmb S) id).det

/-! ### Cauchy–Binet -/

/-- First step: expand `det (A * B)` over all maps `f : Fin l → Fin d`. -/
private theorem det_mul_eq_sum_fun (A : Matrix (Fin l) (Fin d) R)
    (B : Matrix (Fin d) (Fin l) R) :
    (A * B).det = ∑ f : Fin l → Fin d, (A.submatrix id f).det * ∏ i, B (f i) i := by
  simp only [det_apply', Matrix.mul_apply, prod_univ_sum, mul_sum, sum_mul,
    Fintype.piFinset_univ, submatrix_apply, id]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun f _ => sum_congr rfl fun σ _ => ?_
  rw [prod_mul_distrib]
  ring

/-- A matrix with a repeated column has determinant zero. -/
private theorem det_submatrix_eq_zero_of_not_injective (A : Matrix (Fin l) (Fin d) R)
    {f : Fin l → Fin d} (hf : ¬ Injective f) : (A.submatrix id f).det = 0 := by
  obtain ⟨i, j, hij, hne⟩ : ∃ i j, f i = f j ∧ i ≠ j := by
    simpa [Injective] using hf
  exact det_zero_of_column_eq hne fun k => by simp [hij]

/-- The contribution of the injective maps with image `S`. -/
private theorem sum_fiber (A : Matrix (Fin l) (Fin d) R) (B : Matrix (Fin d) (Fin l) R)
    (S : {S : Finset (Fin d) // S.card = l}) :
    ∑ f : Fin l → Fin d with Injective f ∧ univ.image f = S.1,
        (A.submatrix id f).det * ∏ i, B (f i) i =
      (A.submatrix id (subsetEmb S)).det * (B.submatrix (subsetEmb S) id).det := by
  have key : ∑ τ : Perm (Fin l),
      (A.submatrix id (subsetEmb S ∘ τ)).det * ∏ i, B ((subsetEmb S ∘ τ) i) i =
      (A.submatrix id (subsetEmb S)).det * (B.submatrix (subsetEmb S) id).det := by
    rw [det_apply' (B.submatrix (subsetEmb S) id), mul_sum]
    refine sum_congr rfl fun τ _ => ?_
    have h : A.submatrix id (subsetEmb S ∘ τ) = (A.submatrix id (subsetEmb S)).submatrix id τ :=
      rfl
    rw [h, det_permute']
    simp only [Function.comp_apply, submatrix_apply, id]
    ring
  rw [← key]
  symm
  refine sum_bij (fun τ _ => subsetEmb S ∘ τ) (fun τ _ => ?_) (fun τ _ τ' _ h => ?_)
    (fun f hf => ?_) (fun _ _ => rfl)
  · rw [mem_filter]
    refine ⟨mem_univ _, (subsetEmb_injective S).comp τ.injective, ?_⟩
    rw [← image_image, image_univ_equiv, image_subsetEmb]
  · ext i
    have := congrFun h i
    simp only [Function.comp_apply] at this
    exact congrArg Fin.val (subsetEmb_injective S this)
  · obtain ⟨-, hinj, himg⟩ := mem_filter.1 hf
    have hmem : ∀ i, f i ∈ S.1 := fun i => himg ▸ mem_image_of_mem f (mem_univ i)
    let g : Fin l → Fin l := fun i => (S.1.orderIsoOfFin S.2).symm ⟨f i, hmem i⟩
    have hg : ∀ i, subsetEmb S (g i) = f i := fun i => by
      have h := S.1.coe_orderIsoOfFin_apply S.2 (g i)
      simp only [g, OrderIso.apply_symm_apply] at h
      exact h.symm
    have hginj : Injective g := fun i j hij => hinj (by rw [← hg i, ← hg j, hij])
    refine ⟨Equiv.ofBijective g (Finite.injective_iff_bijective.1 hginj), mem_univ _, ?_⟩
    funext i
    exact hg i

/-- **Cauchy–Binet.** The determinant of the product of an `l × d` and a `d × l` matrix is the
sum over the `l`-subsets `S` of `Fin d` of the products of the corresponding maximal minors. -/
theorem det_mul_eq_sum_minors (A : Matrix (Fin l) (Fin d) R) (B : Matrix (Fin d) (Fin l) R) :
    (A * B).det = ∑ S : {S : Finset (Fin d) // S.card = l},
      (A.submatrix id (subsetEmb S)).det * (B.submatrix (subsetEmb S) id).det := by
  rw [det_mul_eq_sum_fun]
  have h1 : ∑ f : Fin l → Fin d, (A.submatrix id f).det * ∏ i, B (f i) i =
      ∑ f : Fin l → Fin d with Injective f, (A.submatrix id f).det * ∏ i, B (f i) i := by
    refine (sum_subset (filter_subset _ _) fun f _ hf => ?_).symm
    rw [det_submatrix_eq_zero_of_not_injective A (by simpa using hf), zero_mul]
  have h2 : ∀ f ∈ (univ : Finset (Fin l → Fin d)).filter Injective,
      univ.image f ∈ powersetCard l (univ : Finset (Fin d)) := fun f hf => by
    rw [mem_powersetCard]
    exact ⟨subset_univ _, by rw [card_image_of_injective _ (mem_filter.1 hf).2, card_univ,
      Fintype.card_fin]⟩
  rw [h1, ← sum_fiberwise_of_maps_to h2,
    sum_subtype (p := fun S : Finset (Fin d) => S.card = l)
      (powersetCard l (univ : Finset (Fin d))) (fun S => by simp [mem_powersetCard])]
  refine sum_congr rfl fun S _ => ?_
  rw [filter_filter]
  exact sum_fiber A B S

/-! ### Gram determinants and maximal minors -/

/-- The Gram determinant is the sum of the squares of the maximal minors. -/
theorem det_transpose_mul_self_eq_sum_sq (P : Matrix (Fin d) (Fin l) R) :
    (P.transpose * P).det = ∑ S : {S : Finset (Fin d) // S.card = l}, minor P S ^ 2 := by
  rw [det_mul_eq_sum_minors]
  refine sum_congr rfl fun S _ => ?_
  have h : P.transpose.submatrix id (subsetEmb S) = (P.submatrix (subsetEmb S) id).transpose :=
    rfl
  rw [h, det_transpose, minor, sq]

/-- Gram determinants of real matrices are nonnegative. -/
theorem det_transpose_mul_self_nonneg (P : Matrix (Fin d) (Fin l) ℝ) :
    0 ≤ (P.transpose * P).det := by
  rw [det_transpose_mul_self_eq_sum_sq]
  exact sum_nonneg fun S _ => sq_nonneg _

/-- Plücker coordinates of `A * P` (Cauchy–Binet for the maximal minors of a product). -/
theorem minor_mul (A : Matrix (Fin d) (Fin d) R) (P : Matrix (Fin d) (Fin l) R)
    (T : {S : Finset (Fin d) // S.card = l}) :
    minor (A * P) T = ∑ S : {S : Finset (Fin d) // S.card = l},
      (A.submatrix (subsetEmb T) (subsetEmb S)).det * minor P S := by
  have h : (A * P).submatrix (subsetEmb T) id = A.submatrix (subsetEmb T) id * P := by
    ext i j
    simp [Matrix.mul_apply]
  rw [minor, h, det_mul_eq_sum_minors]
  rfl

/-- The volume of the frame `A * P` is controlled by the volumes of the images under `A` of the
coordinate `l`-planes: if `M` bounds the Gram determinants of the matrices `A.submatrix id e_S`
(the columns of `A` in the `l`-subset `S`), then
`det ((A P)ᵀ (A P)) ≤ C(d, l) * M * det (Pᵀ P)`. -/
theorem det_gram_mul_le (A : Matrix (Fin d) (Fin d) ℝ) (P : Matrix (Fin d) (Fin l) ℝ) {M : ℝ}
    (hM : ∀ S : {S : Finset (Fin d) // S.card = l},
      ((A.submatrix id (subsetEmb S)).transpose * A.submatrix id (subsetEmb S)).det ≤ M) :
    ((A * P).transpose * (A * P)).det ≤ (d.choose l : ℝ) * M * (P.transpose * P).det := by
  have hcol : ∀ S : {S : Finset (Fin d) // S.card = l},
      ∑ T : {S : Finset (Fin d) // S.card = l},
        (A.submatrix (subsetEmb T) (subsetEmb S)).det ^ 2 ≤ M := fun S => by
    have h := det_transpose_mul_self_eq_sum_sq (A.submatrix id (subsetEmb S))
    simp only [minor, submatrix_submatrix, Function.comp_id, Function.id_comp] at h
    rw [← h]
    exact hM S
  have hP := det_transpose_mul_self_nonneg P
  calc ((A * P).transpose * (A * P)).det
      = ∑ T : {S : Finset (Fin d) // S.card = l},
          (∑ S : {S : Finset (Fin d) // S.card = l},
            (A.submatrix (subsetEmb T) (subsetEmb S)).det * minor P S) ^ 2 := by
        rw [det_transpose_mul_self_eq_sum_sq]
        exact sum_congr rfl fun T _ => by rw [minor_mul]
    _ ≤ ∑ T : {S : Finset (Fin d) // S.card = l},
          (∑ S : {S : Finset (Fin d) // S.card = l},
            (A.submatrix (subsetEmb T) (subsetEmb S)).det ^ 2) * (P.transpose * P).det := by
        refine sum_le_sum fun T _ => ?_
        rw [det_transpose_mul_self_eq_sum_sq P]
        exact sum_mul_sq_le_sq_mul_sq _ _ _
    _ = (∑ S : {S : Finset (Fin d) // S.card = l},
          ∑ T : {S : Finset (Fin d) // S.card = l},
            (A.submatrix (subsetEmb T) (subsetEmb S)).det ^ 2) * (P.transpose * P).det := by
        rw [← sum_mul, Finset.sum_comm]
    _ ≤ (∑ _S : {S : Finset (Fin d) // S.card = l}, M) * (P.transpose * P).det :=
        mul_le_mul_of_nonneg_right (sum_le_sum fun S _ => hcol S) hP
    _ = (d.choose l : ℝ) * M * (P.transpose * P).det := by
        rw [sum_const, card_univ, card_subsets, nsmul_eq_mul]

end RationalBilliards
