/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Basic.Compound
import RationalBilliards.Sec05_Flags.GradedProduct

/-!
# Extension matrices and their exterior norms (Lemma 5.5, deterministic part)

The relative cocycle of the paper acts on `ℝ^d ⊕ ℝ^r` (absolute part and relative kernel) by
block lower triangular matrices `extMat A C = [[A, 0], [C, 1]]`.  This file contains the
deterministic part of Lemma 5.5 (relative exterior norms).

* `extMat_mul`, `extMat_one`, `segProd_extMat`: extension matrices are closed under products,
  and the shear of a long product telescopes;
* `isGrTri_compound_extMat`: the `i`-th compound matrix of an extension matrix is triangular
  for the grading of the `i`-subsets by their number of absolute indices;
* `sqrt_extNormSq_segProd_extMat_le` (**upper bound**): if on every sub-segment the exterior
  norms of the absolute block are at most `exp (len * Mr + τ)` and every one-step compound norm
  is at most `exp τ`, then the exterior norm of the product over `j` steps is at most
  `K (j + 1)^i exp ((2 i + 1) τ) exp (j * Mr)`;
* `sqrt_extNormSq_le_extMat` (**lower bound**): the exterior norms of the absolute block are
  controlled by those of the extension matrix ("compress to a diagonal block");
* `n1_compound_extMat_le`: the one-step compound norm is polynomial in the entries.

## Idea of the proof

The grade-diagonal part of the compound matrix of `extMat A C` consists of the minors
`det A[T', T] * det 1[U', U]`, hence is bounded by the exterior norms of `A`
(`abs_compound_le_of_absCount_eq`); the upper bound is then the block expansion bound
`n1_segProd_le_sharp` applied to the compound matrices, which are multiplicative
(`compound_mul`).
-/

open Finset Matrix

namespace RationalBilliards

/-! ### Extension matrices -/

/-- the extension matrix `[[A, 0], [C, 1]]` on `ℝ^d ⊕ ℝ^r` -/
def extMat {d r : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (C : Matrix (Fin r) (Fin d) ℝ) :
    Matrix (Fin (d + r)) (Fin (d + r)) ℝ :=
  Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks A 0 C 1)

@[simp]
theorem extMat_castAdd_castAdd {d r : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (C : Matrix (Fin r) (Fin d) ℝ) (p q : Fin d) :
    extMat A C (Fin.castAdd r p) (Fin.castAdd r q) = A p q := by
  simp [extMat]

@[simp]
theorem extMat_castAdd_natAdd {d r : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (C : Matrix (Fin r) (Fin d) ℝ) (p : Fin d) (q : Fin r) :
    extMat A C (Fin.castAdd r p) (Fin.natAdd d q) = 0 := by
  simp [extMat]

@[simp]
theorem extMat_natAdd_castAdd {d r : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (C : Matrix (Fin r) (Fin d) ℝ) (p : Fin r) (q : Fin d) :
    extMat A C (Fin.natAdd d p) (Fin.castAdd r q) = C p q := by
  simp [extMat]

@[simp]
theorem extMat_natAdd_natAdd {d r : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (C : Matrix (Fin r) (Fin d) ℝ) (p q : Fin r) :
    extMat A C (Fin.natAdd d p) (Fin.natAdd d q) = (1 : Matrix (Fin r) (Fin r) ℝ) p q := by
  simp [extMat]

theorem extMat_mul {d r : ℕ} (A A' : Matrix (Fin d) (Fin d) ℝ) (C C' : Matrix (Fin r) (Fin d) ℝ) :
    extMat A C * extMat A' C' = extMat (A * A') (C * A' + C') := by
  unfold extMat
  rw [Matrix.reindex_apply, Matrix.reindex_apply, Matrix.submatrix_mul_equiv,
    Matrix.fromBlocks_multiply]
  simp

theorem extMat_one {d r : ℕ} :
    extMat (1 : Matrix (Fin d) (Fin d) ℝ) (0 : Matrix (Fin r) (Fin d) ℝ) = 1 := by
  unfold extMat
  rw [Matrix.fromBlocks_one, Matrix.reindex_apply, Matrix.submatrix_one_equiv]

theorem isBlockTri_extMat {d r : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (C : Matrix (Fin r) (Fin d) ℝ) :
    IsBlockTri d (extMat A C) := by
  intro p q
  induction p using Fin.addCases with
  | left p =>
    induction q using Fin.addCases with
    | left q => intro _ hq; simp at hq; omega
    | right q => intro _ _; exact extMat_castAdd_natAdd A C p q
  | right p => intro hp; simp at hp

theorem isUnipBlock_extMat {d r : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (C : Matrix (Fin r) (Fin d) ℝ) : IsUnipBlock d (extMat A C) := by
  intro p q
  induction p using Fin.addCases with
  | left p => intro hp; simp at hp; omega
  | right p =>
    induction q using Fin.addCases with
    | left q => intro _ hq; simp at hq; omega
    | right q =>
      intro _ _
      rw [extMat_natAdd_natAdd, Matrix.one_apply]
      refine if_congr ?_ rfl rfl
      rw [Fin.ext_iff, Fin.ext_iff, Fin.val_natAdd, Fin.val_natAdd]
      omega

theorem extMat_submatrix_castAdd {d r : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (C : Matrix (Fin r) (Fin d) ℝ) :
    (extMat A C).submatrix (Fin.castAdd r) (Fin.castAdd r) = A := by
  ext p q
  simp

/-- action on vectors: `(v, z) ↦ (A v, C v + z)` -/
theorem extMat_mulVec {d r : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (C : Matrix (Fin r) (Fin d) ℝ)
    (v : Fin d → ℝ) (z : Fin r → ℝ) :
    (extMat A C).mulVec (Fin.append v z) = Fin.append (A.mulVec v) (C.mulVec v + z) := by
  ext p
  induction p using Fin.addCases with
  | left p =>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_add]
  | right p =>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_add, Matrix.one_apply]

/-- products of extension matrices: the shear of the product telescopes -/
theorem segProd_extMat {d r : ℕ} (As : ℕ → Matrix (Fin d) (Fin d) ℝ)
    (Cs : ℕ → Matrix (Fin r) (Fin d) ℝ) (s len : ℕ) :
    segProd (fun t => extMat (As t) (Cs t)) s len =
      extMat (segProd As s len) (∑ l ∈ Finset.range len, Cs (s + l) * segProd As s l) := by
  induction len with
  | zero => simp [extMat_one]
  | succ len ih =>
    rw [segProd_succ, ih, extMat_mul, segProd_succ, Finset.sum_range_succ,
      add_comm (Cs (s + len) * segProd As s len)]

/-! ### Compound matrices of extension matrices -/

/-- the compound matrix of an ordered product is the ordered product of the compound
matrices -/
theorem segProd_compound {n : ℕ} (i : ℕ) (M : ℕ → Matrix (Fin n) (Fin n) ℝ) (s len : ℕ) :
    segProd (fun t => compound i (M t)) s len = compound i (segProd M s len) := by
  induction len with
  | zero => simp [compound_one]
  | succ len ih => rw [segProd_succ, ih, segProd_succ, compound_mul]

/-- the compound matrix of an extension matrix is graded-triangular for the number of absolute
indices -/
theorem isGrTri_compound_extMat {d r i : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (C : Matrix (Fin r) (Fin d) ℝ) :
    IsGrTri (fun S : {S : Finset (Fin (d + r)) // S.card = i} => absCount d S.1)
      (compound i (extMat A C)) :=
  fun S' S h => compound_eq_zero_of_absCount_lt (isBlockTri_extMat A C) S' S h

/-- a subset has at most `d` absolute indices -/
theorem absCount_le_left {d n : ℕ} (S : Finset (Fin n)) : absCount d S ≤ d := by
  unfold absCount
  calc (S.filter fun i : Fin n => (i : ℕ) < d).card
      ≤ (Finset.univ.filter fun i : Fin n => (i : ℕ) < d).card :=
        Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ S))
    _ = min n d := Fin.card_filter_val_lt
    _ ≤ d := min_le_right _ _

/-- an `l`-subset of `Fin (d + r)` has at most `r` kernel indices -/
theorem sub_absCount_le {d r l : ℕ} (S : {S : Finset (Fin (d + r)) // S.card = l}) :
    l - absCount d S.1 ≤ r := by
  have h1 := Finset.card_filter_add_card_filter_not (s := S.1) fun i : Fin (d + r) => (i : ℕ) < d
  have h2 : (S.1.filter fun i : Fin (d + r) => ¬ (i : ℕ) < d).card ≤ r := by
    have h3 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin (d + r))))
      fun i : Fin (d + r) => (i : ℕ) < d
    rw [Fin.card_filter_val_lt, Finset.card_univ, Fintype.card_fin,
      min_eq_right (Nat.le_add_right d r)] at h3
    have h4 := Finset.card_le_card (Finset.filter_subset_filter
      (fun i : Fin (d + r) => ¬ (i : ℕ) < d) (Finset.subset_univ S.1))
    omega
  have h5 := S.2
  unfold absCount
  omega

/-- **Lemma 5.5, deterministic upper bound.**  If on every sub-segment the absolute exterior
norms in all degrees `b ≤ d` are at most `exp(len · Mr + τ)` and every one-step compound norm is
at most `exp τ`, then the exterior norm of the product over `j` steps is at most
`K (j+1)^i exp((2i+1) τ) exp(j · Mr)`. -/
theorem sqrt_extNormSq_segProd_extMat_le {d r i : ℕ} (As : ℕ → Matrix (Fin d) (Fin d) ℝ)
    (Cs : ℕ → Matrix (Fin r) (Fin d) ℝ) {Mr τ : ℝ} (hMr : 0 ≤ Mr) (hτ : 0 ≤ τ) (j : ℕ)
    (hseg : ∀ s len, s + len ≤ j → ∀ b ≤ d, b ≤ i → i - b ≤ r →
      Real.sqrt (extNormSq b (segProd As s len)) ≤ Real.exp (Mr * len + τ))
    (hstep : ∀ t, t < j → n1 (compound i (extMat (As t) (Cs t))) ≤ Real.exp τ) :
    Real.sqrt (extNormSq i (segProd (fun t => extMat (As t) (Cs t)) 0 j)) ≤
      (2 : ℝ) ^ i * (((d + r).choose i : ℝ) ^ 2) ^ (i + 1) * ((j : ℝ) + 1) ^ i *
        Real.exp ((2 * i + 1) * τ) * Real.exp (Mr * j) := by
  set gr : {S : Finset (Fin (d + r)) // S.card = i} → ℕ := fun S => absCount d S.1 with hgr
  set N : ℕ → Matrix {S : Finset (Fin (d + r)) // S.card = i}
      {S : Finset (Fin (d + r)) // S.card = i} ℝ :=
    fun t => compound i (extMat (As t) (Cs t)) with hN
  have hle : Real.sqrt (extNormSq i (segProd (fun t => extMat (As t) (Cs t)) 0 j)) ≤
      n1 (segProd N 0 j) := by
    rw [hN, segProd_compound]
    exact sqrt_extNormSq_le_sum_abs_compound _
  refine hle.trans ?_
  rcases Nat.eq_zero_or_pos ((d + r).choose i) with hc | hc
  · -- no `i`-subsets at all
    have hempty : IsEmpty {S : Finset (Fin (d + r)) // S.card = i} :=
      Fintype.card_eq_zero_iff.1 ((card_subsets i (d + r)).trans hc)
    have h0 : n1 (segProd N 0 j) = 0 := by
      unfold n1
      rw [Finset.univ_eq_empty, Finset.sum_empty]
    rw [h0]
    positivity
  · have hc1 : (1 : ℝ) ≤ ((d + r).choose i : ℝ) ^ 2 :=
      one_le_pow₀ (by exact_mod_cast hc)
    have hV : (1 : ℝ) ≤ Real.exp τ := Real.one_le_exp hτ
    have hU : (1 : ℝ) ≤ ((d + r).choose i : ℝ) ^ 2 * Real.exp τ :=
      one_le_mul_of_one_le_of_one_le hc1 hV
    have hdiag : ∀ s len, s + len ≤ j → n1 (grDiag gr (segProd N s len)) ≤
        ((d + r).choose i : ℝ) ^ 2 * Real.exp τ * Real.exp (Mr * len) := by
      intro s len hsl
      have hentry : ∀ S' S : {S : Finset (Fin (d + r)) // S.card = i},
          |grDiag gr (segProd N s len) S' S| ≤ Real.exp (Mr * len + τ) := by
        intro S' S
        unfold grDiag
        split_ifs with h
        · rw [hN, segProd_compound, segProd_extMat]
          refine (abs_compound_le_of_absCount_eq (isBlockTri_extMat _ _)
            (isUnipBlock_extMat _ _) S' S h).trans ?_
          rw [extMat_submatrix_castAdd]
          exact hseg s len hsl _ (absCount_le_left S.1) (absCount_le S) (sub_absCount_le S)
        · rw [abs_zero]
          exact (Real.exp_pos _).le
      calc n1 (grDiag gr (segProd N s len))
          ≤ ∑ _S' : {S : Finset (Fin (d + r)) // S.card = i},
              ∑ _S : {S : Finset (Fin (d + r)) // S.card = i}, Real.exp (Mr * len + τ) :=
            Finset.sum_le_sum fun S' _ => Finset.sum_le_sum fun S _ => hentry S' S
        _ = ((d + r).choose i : ℝ) ^ 2 * Real.exp τ * Real.exp (Mr * len) := by
            simp only [Finset.sum_const, Finset.card_univ, card_subsets, nsmul_eq_mul]
            rw [Real.exp_add]
            ring
    have hmain := n1_segProd_le_sharp gr (N := N) (fun t => isGrTri_compound_extMat _ _)
      (g := i) (fun S => absCount_le S) hU hV hMr j hdiag hstep
    refine hmain.trans_eq ?_
    have hexp : Real.exp ((2 * i + 1) * τ) = Real.exp τ ^ (i + 1) * Real.exp τ ^ i := by
      rw [← Real.exp_natCast_mul, ← Real.exp_natCast_mul, ← Real.exp_add]
      congr 1
      push_cast
      ring
    rw [hexp, mul_pow]
    ring

/-- **Lemma 5.5, deterministic lower bound**: "compress to a diagonal block". -/
theorem sqrt_extNormSq_le_extMat {d r i b : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (C : Matrix (Fin r) (Fin d) ℝ) (hbi : b ≤ i) (hir : i - b ≤ r) :
    Real.sqrt (extNormSq b A) ≤ (d.choose b : ℝ) * Real.sqrt (extNormSq i (extMat A C)) := by
  have hE : 0 ≤ extNormSq i (extMat A C) := extNormSq_nonneg _
  have hentry : ∀ T' T : {S : Finset (Fin d) // S.card = b},
      compound b A T' T ^ 2 ≤ extNormSq i (extMat A C) := by
    intro T' T
    obtain ⟨S', S, -, -, hS⟩ := exists_compound_eq_absMinor (isBlockTri_extMat A C)
      (isUnipBlock_extMat A C) hbi hir T' T
    rw [extMat_submatrix_castAdd] at hS
    rw [← hS]
    exact compound_sq_le_extNormSq _ S' S
  rw [Real.sqrt_le_left (mul_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _)), mul_pow,
    Real.sq_sqrt hE]
  calc extNormSq b A ≤ ∑ T', ∑ T, compound b A T' T ^ 2 := extNormSq_le_sum_compound_sq A
    _ ≤ ∑ _T' : {S : Finset (Fin d) // S.card = b},
          ∑ _T : {S : Finset (Fin d) // S.card = b}, extNormSq i (extMat A C) :=
        Finset.sum_le_sum fun T' _ => Finset.sum_le_sum fun T _ => hentry T' T
    _ = (d.choose b : ℝ) ^ 2 * extNormSq i (extMat A C) := by
        simp only [Finset.sum_const, Finset.card_univ, card_subsets, nsmul_eq_mul]
        ring

/-! ### The one-step bound -/

/-- a determinant of size `k` with entries bounded by `m` is at most `k! m^k` -/
theorem abs_det_le_factorial_mul_pow {k : ℕ} (X : Matrix (Fin k) (Fin k) ℝ) {m : ℝ}
    (hX : ∀ p q, |X p q| ≤ m) : |X.det| ≤ (k.factorial : ℝ) * m ^ k := by
  rw [Matrix.det_apply]
  calc |∑ σ : Equiv.Perm (Fin k), Equiv.Perm.sign σ • ∏ p, X (σ p) p|
      ≤ ∑ σ : Equiv.Perm (Fin k), |Equiv.Perm.sign σ • ∏ p, X (σ p) p| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _σ : Equiv.Perm (Fin k), m ^ k := by
        refine Finset.sum_le_sum fun σ _ => ?_
        have h1 : |Equiv.Perm.sign σ • ∏ p, X (σ p) p| = ∏ p, |X (σ p) p| := by
          rw [← Finset.abs_prod]
          rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
        rw [h1]
        calc ∏ p, |X (σ p) p| ≤ ∏ _p : Fin k, m :=
              Finset.prod_le_prod₀ (fun p _ => abs_nonneg (X (σ p) p)) fun p _ => hX (σ p) p
          _ = m ^ k := by simp
    _ = (k.factorial : ℝ) * m ^ k := by
        simp [Finset.sum_const, Finset.card_univ, Fintype.card_perm]

/-- the entries of an extension matrix are bounded by those of its blocks -/
theorem abs_extMat_le {d r : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (C : Matrix (Fin r) (Fin d) ℝ)
    {m : ℝ} (hm : 1 ≤ m) (hA : ∀ p q, |A p q| ≤ m) (hC : ∀ p q, |C p q| ≤ m)
    (p q : Fin (d + r)) : |extMat A C p q| ≤ m := by
  induction p using Fin.addCases with
  | left p =>
    induction q using Fin.addCases with
    | left q => rw [extMat_castAdd_castAdd]; exact hA p q
    | right q => rw [extMat_castAdd_natAdd, abs_zero]; linarith
  | right p =>
    induction q using Fin.addCases with
    | left q => rw [extMat_natAdd_castAdd]; exact hC p q
    | right q =>
      rw [extMat_natAdd_natAdd, Matrix.one_apply]
      split_ifs
      · rw [abs_one]; exact hm
      · rw [abs_zero]; linarith

/-- one-step bound: the compound norm of an extension matrix is polynomial in its entries -/
theorem n1_compound_extMat_le {d r i : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (C : Matrix (Fin r) (Fin d) ℝ) {m : ℝ} (hm : 1 ≤ m) (hA : ∀ p q, |A p q| ≤ m)
    (hC : ∀ p q, |C p q| ≤ m) :
    n1 (compound i (extMat A C)) ≤ ((d + r).choose i : ℝ) ^ 2 * (i.factorial : ℝ) * m ^ i := by
  calc n1 (compound i (extMat A C))
      ≤ ∑ _S' : {S : Finset (Fin (d + r)) // S.card = i},
          ∑ _S : {S : Finset (Fin (d + r)) // S.card = i}, (i.factorial : ℝ) * m ^ i :=
        Finset.sum_le_sum fun S' _ => Finset.sum_le_sum fun S _ =>
          abs_det_le_factorial_mul_pow _ fun p q => abs_extMat_le A C hm hA hC _ _
    _ = ((d + r).choose i : ℝ) ^ 2 * (i.factorial : ℝ) * m ^ i := by
        simp only [Finset.sum_const, Finset.card_univ, card_subsets, nsmul_eq_mul]
        ring

end RationalBilliards
