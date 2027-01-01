/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Products of matrices that are triangular for a grading

This file formalizes the block expansion used in Lemma 5.5 of the paper: "a term in the block
expansion of a long product uses at most `i` off-diagonal steps and at most `i + 1` diagonal
segments; there are at most `C_i (1 + j)^i` terms".

The index set `n` carries a grading `gr : n → ℕ`, and a matrix is *graded-triangular*
(`IsGrTri`) if its `(i, j)` entry vanishes whenever `gr j < gr i`.  For a sequence `N t` of
graded-triangular matrices we consider the ordered products
`segProd N s len = N (s + len - 1) * ⋯ * N s`, measured in the entrywise `ℓ¹` norm `n1`.

The sharper `n1_segProd_le_sharp` drops the factor `(g + 1)²`.

## Idea of the proof

Let `E r` be the coordinate projection onto the indices of grade `r` and `F q` the one onto the
indices of grade `< q`.  A graded-triangular `X` satisfies `X * E r = F r * X * E r +
E r * X * E r`: from a column of grade `r` one either stays in grade `r` or drops to a smaller
grade.  Decomposing a path through the product according to its *first exit* from the grade `r`
it starts in gives, for `T len w = segProd N (s + w) len * (E r * segProd N s w * E r)`,
the recursion
`T (len + 1) w = segProd N (s + w + 1) len * F r * (N (s + w) * (E r * segProd N s w * E r))
  + T len (w + 1)`.
The diagonal segment `E r * segProd N s w * E r` is bounded as a whole by `U e^{M w}`, the exit
step by `V`, and the remaining product, which starts in grade `< r`, by induction on `r`.
Summing over the `≤ L` exit times gives the factor `L + 1` gained at each grade.
-/

open Finset

namespace RationalBilliards

variable {n : Type*} [Fintype n] [DecidableEq n] (gr : n → ℕ)

/-! ### The entrywise `ℓ¹` norm -/

/-- entrywise `ℓ¹` norm -/
def n1 (X : Matrix n n ℝ) : ℝ := ∑ i, ∑ j, |X i j|

omit [DecidableEq n] in
lemma n1_nonneg (X : Matrix n n ℝ) : 0 ≤ n1 X :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _

omit [DecidableEq n] in
@[simp]
lemma n1_zero : n1 (0 : Matrix n n ℝ) = 0 := by
  simp [n1]

omit [DecidableEq n] in
/-- `n1` is monotone for the entrywise comparison of absolute values. -/
lemma n1_le_of_abs_le {X Y : Matrix n n ℝ} (h : ∀ i j, |X i j| ≤ |Y i j|) : n1 X ≤ n1 Y :=
  Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => h i j

omit [DecidableEq n] in
lemma n1_mul_le (X Y : Matrix n n ℝ) : n1 (X * Y) ≤ n1 X * n1 Y := by
  have hrow : ∀ k, ∑ j, |Y k j| ≤ n1 Y := fun k =>
    Finset.single_le_sum (f := fun k => ∑ j, |Y k j|)
      (fun k _ => Finset.sum_nonneg fun j _ => abs_nonneg _) (Finset.mem_univ k)
  calc n1 (X * Y) = ∑ i, ∑ j, |∑ k, X i k * Y k j| := by simp only [n1, Matrix.mul_apply]
    _ ≤ ∑ i, ∑ j, ∑ k, |X i k| * |Y k j| := by
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
        refine (Finset.abs_sum_le_sum_abs _ _).trans_eq ?_
        simp only [abs_mul]
    _ = ∑ i, ∑ k, |X i k| * ∑ j, |Y k j| := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_comm]
        simp only [Finset.mul_sum]
    _ ≤ ∑ i, ∑ k, |X i k| * n1 Y := by
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun k _ => ?_
        exact mul_le_mul_of_nonneg_left (hrow k) (abs_nonneg _)
    _ = n1 X * n1 Y := by simp only [n1, Finset.sum_mul]

omit [DecidableEq n] in
lemma n1_add_le (X Y : Matrix n n ℝ) : n1 (X + Y) ≤ n1 X + n1 Y := by
  simp only [n1, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => abs_add_le _ _

/-! ### Graded-triangular matrices -/

/-- triangular for the grading: entries only from columns of grade at least the row's grade -/
def IsGrTri (X : Matrix n n ℝ) : Prop := ∀ i j, gr j < gr i → X i j = 0

omit [DecidableEq n] in
lemma IsGrTri.mul {X Y : Matrix n n ℝ} (hX : IsGrTri gr X) (hY : IsGrTri gr Y) :
    IsGrTri gr (X * Y) := by
  intro i j hij
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun k _ => ?_
  rcases lt_or_ge (gr k) (gr i) with h | h
  · rw [hX i k h, zero_mul]
  · rw [hY k j (hij.trans_le h), mul_zero]

omit [Fintype n] in
lemma isGrTri_one : IsGrTri gr (1 : Matrix n n ℝ) := by
  intro i j hij
  exact Matrix.one_apply_ne (by rintro rfl; exact lt_irrefl _ hij)

/-- the grade-diagonal part -/
def grDiag (X : Matrix n n ℝ) : Matrix n n ℝ := fun i j => if gr i = gr j then X i j else 0

/-! ### Ordered products -/

/-- the ordered product `N (s + len - 1) * ⋯ * N (s + 1) * N s` -/
def segProd (N : ℕ → Matrix n n ℝ) (s : ℕ) : ℕ → Matrix n n ℝ
  | 0 => 1
  | len + 1 => N (s + len) * segProd N s len

@[simp]
lemma segProd_zero (N : ℕ → Matrix n n ℝ) (s : ℕ) : segProd N s 0 = 1 := rfl

lemma segProd_succ (N : ℕ → Matrix n n ℝ) (s len : ℕ) :
    segProd N s (len + 1) = N (s + len) * segProd N s len := rfl

lemma segProd_add (N : ℕ → Matrix n n ℝ) (s a b : ℕ) :
    segProd N s (a + b) = segProd N (s + a) b * segProd N s a := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [← add_assoc, segProd_succ, ih, segProd_succ, Matrix.mul_assoc, add_assoc]

/-- peeling off the first (rightmost) factor -/
lemma segProd_succ' (N : ℕ → Matrix n n ℝ) (s len : ℕ) :
    segProd N s (len + 1) = segProd N (s + 1) len * N s := by
  rw [add_comm len 1, segProd_add, segProd_succ, segProd_zero, add_zero, Matrix.mul_one]

lemma isGrTri_segProd {N : ℕ → Matrix n n ℝ} (hN : ∀ t, IsGrTri gr (N t)) (s len : ℕ) :
    IsGrTri gr (segProd N s len) := by
  induction len with
  | zero => exact isGrTri_one gr
  | succ len ih => exact (hN _).mul gr ih

/-! ### Coordinate projections attached to the grading -/

/-- the coordinate projection onto the indices of grade `r` -/
private def grProj (r : ℕ) : Matrix n n ℝ := Matrix.diagonal fun i => if gr i = r then 1 else 0

/-- the coordinate projection onto the indices of grade `< q` -/
private def grBelow (q : ℕ) : Matrix n n ℝ := Matrix.diagonal fun i => if gr i < q then 1 else 0

omit [Fintype n] in
private lemma grBelow_zero : grBelow gr 0 = (0 : Matrix n n ℝ) := by
  simp [grBelow]

omit [Fintype n] in
private lemma grBelow_succ (q : ℕ) : grBelow gr (q + 1) = grBelow gr q + grProj gr q := by
  rw [grBelow, grBelow, grProj, Matrix.diagonal_add]
  congr 1
  funext i
  rcases lt_trichotomy (gr i) q with h | h | h
  · simp [h, h.ne, h.trans (Nat.lt_succ_self q)]
  · simp [h]
  · simp [h.ne', h.not_gt, (Nat.succ_le_of_lt h).not_gt]

omit [Fintype n] in
private lemma grBelow_eq_one {g : ℕ} (hg : ∀ i, gr i ≤ g) :
    grBelow gr (g + 1) = (1 : Matrix n n ℝ) := by
  rw [grBelow, ← Matrix.diagonal_one]
  congr 1
  funext i
  simp [Nat.lt_succ_of_le (hg i)]

private lemma grProj_mul_self (r : ℕ) :
    grProj gr r * grProj gr r = (grProj gr r : Matrix n n ℝ) := by
  rw [grProj, Matrix.diagonal_mul_diagonal]
  congr 1
  funext i
  split_ifs <;> simp

/-- from a column of grade `r`, a graded-triangular matrix either drops to a smaller grade or
stays in grade `r` -/
private lemma mul_grProj_eq {X : Matrix n n ℝ} (hX : IsGrTri gr X) (r : ℕ) :
    X * grProj gr r = grBelow gr r * (X * grProj gr r) + grProj gr r * (X * grProj gr r) := by
  ext i j
  simp only [grProj, grBelow, Matrix.add_apply, Matrix.diagonal_mul, Matrix.mul_diagonal]
  by_cases hj : gr j = r
  · rcases lt_trichotomy (gr i) r with h | h | h
    · simp [h, h.ne]
    · simp [h]
    · simp [hX i j (hj ▸ h)]
  · simp [hj]

/-- a graded-triangular matrix does not map grade `< r` to grade `r` -/
private lemma grProj_mul_grBelow_eq_zero {X : Matrix n n ℝ} (hX : IsGrTri gr X) (r : ℕ) :
    grProj gr r * X * grBelow gr r = 0 := by
  ext i j
  simp only [grProj, grBelow, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.zero_apply]
  by_cases hi : gr i = r
  · by_cases hj : gr j < r
    · simp [hX i j (hi ▸ hj)]
    · simp [hj]
  · simp [hi]

/-- the grade-`r` diagonal block is multiplicative on graded-triangular matrices -/
private lemma grProj_mul_mul {X Y : Matrix n n ℝ} (hX : IsGrTri gr X) (hY : IsGrTri gr Y)
    (r : ℕ) :
    grProj gr r * (X * Y) * grProj gr r =
      grProj gr r * X * (grProj gr r * Y * grProj gr r) := by
  calc grProj gr r * (X * Y) * grProj gr r
      = grProj gr r * X * (Y * grProj gr r) := by simp only [Matrix.mul_assoc]
    _ = grProj gr r * X *
          (grBelow gr r * (Y * grProj gr r) + grProj gr r * (Y * grProj gr r)) := by
        rw [← mul_grProj_eq gr hY r]
    _ = grProj gr r * X * grBelow gr r * (Y * grProj gr r) +
          grProj gr r * X * (grProj gr r * Y * grProj gr r) := by
        simp only [Matrix.mul_add, Matrix.mul_assoc]
    _ = grProj gr r * X * (grProj gr r * Y * grProj gr r) := by
        rw [grProj_mul_grBelow_eq_zero gr hX r, Matrix.zero_mul, zero_add]

private lemma n1_grProj_mul_grProj_le (X : Matrix n n ℝ) (r : ℕ) :
    n1 (grProj gr r * X * grProj gr r) ≤ n1 (grDiag gr X) := by
  refine n1_le_of_abs_le fun i j => ?_
  simp only [grProj, grDiag, Matrix.diagonal_mul, Matrix.mul_diagonal]
  by_cases hi : gr i = r
  · by_cases hj : gr j = r
    · simp [hi, hj]
    · simp [hj]
  · simp [hi]

/-! ### The block expansion bound -/

/-- **First exit decomposition.**  The part of a product starting in grade `r` is bounded by the
diagonal bound plus `L` times a bound `K` for the terms "stay in grade `r` for `w` steps, exit
to a smaller grade at step `w`, then continue for `len` steps". -/
private lemma n1_segProd_mul_grProj_le {N : ℕ → Matrix n n ℝ} (hN : ∀ t, IsGrTri gr (N t))
    {U M K : ℝ} (hU : 0 ≤ U) (hM : 0 ≤ M) (j r s L : ℕ) (hsL : s + L ≤ j)
    (hdiag : ∀ s len, s + len ≤ j → n1 (grDiag gr (segProd N s len)) ≤ U * Real.exp (M * len))
    (hexit : ∀ len w, len + 1 + w ≤ L →
      n1 (segProd N (s + w + 1) len * grBelow gr r) *
        (n1 (N (s + w)) * (U * Real.exp (M * w))) ≤ K) :
    n1 (segProd N s L * grProj gr r) ≤ U * Real.exp (M * L) + L * K := by
  have hD : ∀ w, w ≤ L →
      n1 (grProj gr r * segProd N s w * grProj gr r) ≤ U * Real.exp (M * w) := fun w hw =>
    (n1_grProj_mul_grProj_le gr _ r).trans (hdiag s w (by omega))
  have key : ∀ len w, len + w ≤ L →
      n1 (segProd N (s + w) len * (grProj gr r * segProd N s w * grProj gr r)) ≤
        U * Real.exp (M * L) + len * K := by
    intro len
    induction len with
    | zero =>
      intro w hw
      simp only [segProd_zero, Matrix.one_mul, Nat.cast_zero, zero_mul, add_zero]
      have hwL : (w : ℝ) ≤ L := by exact_mod_cast (by omega : w ≤ L)
      exact (hD w (by omega)).trans (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hwL hM)) hU)
    | succ len ih =>
      intro w hw
      have ht := mul_grProj_eq gr (hN (s + w)) r
      have hf := grProj_mul_mul gr (hN (s + w)) (isGrTri_segProd gr hN s w) r
      have hsplit : segProd N (s + w) (len + 1) *
            (grProj gr r * segProd N s w * grProj gr r) =
          segProd N (s + w + 1) len * grBelow gr r *
              (N (s + w) * (grProj gr r * segProd N s w * grProj gr r)) +
            segProd N (s + (w + 1)) len *
              (grProj gr r * segProd N s (w + 1) * grProj gr r) := by
        calc segProd N (s + w) (len + 1) * (grProj gr r * segProd N s w * grProj gr r)
            = segProd N (s + w + 1) len *
                (N (s + w) * grProj gr r * (segProd N s w * grProj gr r)) := by
              rw [segProd_succ']
              simp only [Matrix.mul_assoc]
          _ = segProd N (s + w + 1) len *
                ((grBelow gr r * (N (s + w) * grProj gr r) +
                  grProj gr r * (N (s + w) * grProj gr r)) *
                    (segProd N s w * grProj gr r)) := by
              rw [← ht]
          _ = segProd N (s + w + 1) len * grBelow gr r *
                  (N (s + w) * (grProj gr r * segProd N s w * grProj gr r)) +
                segProd N (s + w + 1) len *
                  (grProj gr r * N (s + w) * (grProj gr r * segProd N s w * grProj gr r)) := by
              simp only [Matrix.mul_assoc, Matrix.add_mul, Matrix.mul_add]
          _ = _ := by
              rw [← hf, segProd_succ, add_assoc s w 1]
      rw [hsplit]
      refine (n1_add_le _ _).trans ?_
      have h1 : n1 (segProd N (s + w + 1) len * grBelow gr r *
          (N (s + w) * (grProj gr r * segProd N s w * grProj gr r))) ≤ K := by
        refine le_trans ?_ (hexit len w (by omega))
        refine (n1_mul_le _ _).trans (mul_le_mul_of_nonneg_left ?_ (n1_nonneg _))
        exact (n1_mul_le _ _).trans
          (mul_le_mul_of_nonneg_left (hD w (by omega)) (n1_nonneg _))
      have h2 := ih (w + 1) (by omega)
      push_cast
      linarith
  have h := key L 0 (by omega)
  rw [add_zero, segProd_zero, Matrix.mul_one, grProj_mul_self] at h
  exact h

/-- the bound for the part of a product starting in grades `≤ q`, by induction on `q` -/
private lemma n1_segProd_mul_grBelow_le {N : ℕ → Matrix n n ℝ} (hN : ∀ t, IsGrTri gr (N t))
    {U V M : ℝ} (hU : 1 ≤ U) (hV : 1 ≤ V) (hM : 0 ≤ M) (j : ℕ)
    (hdiag : ∀ s len, s + len ≤ j → n1 (grDiag gr (segProd N s len)) ≤ U * Real.exp (M * len))
    (hstep : ∀ t, t < j → n1 (N t) ≤ V) (q : ℕ) :
    ∀ s L, s + L ≤ j → n1 (segProd N s L * grBelow gr (q + 1)) ≤
      2 ^ q * ((L : ℝ) + 1) ^ q * U ^ (q + 1) * V ^ q * Real.exp (M * L) := by
  have hU0 : (0 : ℝ) ≤ U := zero_le_one.trans hU
  have hV0 : (0 : ℝ) ≤ V := zero_le_one.trans hV
  induction q with
  | zero =>
    intro s L hsL
    have h := n1_segProd_mul_grProj_le gr hN (K := 0) hU0 hM j 0 s L hsL hdiag
      (by intro len w _; simp [grBelow_zero])
    rw [grBelow_succ, grBelow_zero, zero_add]
    simpa using h
  | succ q ih =>
    intro s L hsL
    have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg L
    have hE0 : 0 ≤ Real.exp (M * L) := (Real.exp_pos _).le
    set K : ℝ := 2 ^ q * ((L : ℝ) + 1) ^ q * U ^ (q + 2) * V ^ (q + 1) * Real.exp (M * L)
      with hKdef
    have hK0 : 0 ≤ K := by positivity
    have hexit : ∀ len w, len + 1 + w ≤ L →
        n1 (segProd N (s + w + 1) len * grBelow gr (q + 1)) *
          (n1 (N (s + w)) * (U * Real.exp (M * w))) ≤ K := by
      intro len w hlw
      have h1 := ih (s + w + 1) len (by omega)
      have h2 := hstep (s + w) (by omega)
      have hlen : ((len : ℝ) + 1) ^ q ≤ ((L : ℝ) + 1) ^ q := by
        have : (len : ℝ) ≤ L := by exact_mod_cast (by omega : len ≤ L)
        exact pow_le_pow_left₀ (by positivity) (by linarith) q
      have hexp : Real.exp (M * len + M * w) ≤ Real.exp (M * L) := by
        have : (len : ℝ) + w ≤ L := by exact_mod_cast (by omega : len + w ≤ L)
        refine Real.exp_le_exp.2 ?_
        rw [← mul_add]
        exact mul_le_mul_of_nonneg_left this hM
      calc n1 (segProd N (s + w + 1) len * grBelow gr (q + 1)) *
            (n1 (N (s + w)) * (U * Real.exp (M * w)))
          ≤ (2 ^ q * ((len : ℝ) + 1) ^ q * U ^ (q + 1) * V ^ q * Real.exp (M * len)) *
              (V * (U * Real.exp (M * w))) := by
            refine mul_le_mul h1 ?_ ?_ ?_
            · exact mul_le_mul_of_nonneg_right h2 (by positivity)
            · exact mul_nonneg (n1_nonneg _) (by positivity)
            · positivity
        _ = 2 ^ q * ((len : ℝ) + 1) ^ q * U ^ (q + 2) * V ^ (q + 1) *
              Real.exp (M * len + M * w) := by
            rw [Real.exp_add]
            ring
        _ ≤ K := by
            rw [hKdef]
            gcongr
    have h1 := ih s L hsL
    have h2 := n1_segProd_mul_grProj_le gr hN hU0 hM j (q + 1) s L hsL hdiag hexit
    rw [grBelow_succ, Matrix.mul_add]
    refine (n1_add_le _ _).trans ?_
    have hb1 : 2 ^ q * ((L : ℝ) + 1) ^ q * U ^ (q + 1) * V ^ q * Real.exp (M * L) ≤ K := by
      have hA : 0 ≤ 2 ^ q * ((L : ℝ) + 1) ^ q * U ^ (q + 1) * V ^ q * Real.exp (M * L) := by
        positivity
      have hUV : 1 ≤ U * V := one_le_mul_of_one_le_of_one_le hU hV
      calc 2 ^ q * ((L : ℝ) + 1) ^ q * U ^ (q + 1) * V ^ q * Real.exp (M * L)
          ≤ 2 ^ q * ((L : ℝ) + 1) ^ q * U ^ (q + 1) * V ^ q * Real.exp (M * L) * (U * V) :=
            le_mul_of_one_le_right hA hUV
        _ = K := by rw [hKdef]; ring
    have hb2 : U * Real.exp (M * L) ≤ K := by
      have hA : 0 ≤ U * Real.exp (M * L) := mul_nonneg hU0 hE0
      have h2q : (1 : ℝ) ≤ 2 ^ q := one_le_pow₀ one_le_two
      have hLq : (1 : ℝ) ≤ ((L : ℝ) + 1) ^ q := one_le_pow₀ (by linarith)
      have hUq : (1 : ℝ) ≤ U ^ (q + 1) := one_le_pow₀ hU
      have hVq : (1 : ℝ) ≤ V ^ (q + 1) := one_le_pow₀ hV
      have hC : (1 : ℝ) ≤ 2 ^ q * ((L : ℝ) + 1) ^ q * U ^ (q + 1) * V ^ (q + 1) :=
        one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
          (one_le_mul_of_one_le_of_one_le h2q hLq) hUq) hVq
      calc U * Real.exp (M * L)
          ≤ U * Real.exp (M * L) * (2 ^ q * ((L : ℝ) + 1) ^ q * U ^ (q + 1) * V ^ (q + 1)) :=
            le_mul_of_one_le_right hA hC
        _ = K := by rw [hKdef]; ring
    have htarget : 2 ^ (q + 1) * ((L : ℝ) + 1) ^ (q + 1) * U ^ (q + 1 + 1) * V ^ (q + 1) *
        Real.exp (M * L) = 2 * ((L : ℝ) + 1) * K := by
      rw [hKdef]; ring
    rw [htarget]
    have hLK : 0 ≤ (L : ℝ) * K := mul_nonneg hL0 hK0
    linarith

/-- **the block expansion bound**, sharp form: if all grades are at most `g`, every
grade-diagonal part of a sub-product of length `len` has norm at most `U e^{M len}`, and every
single factor has norm at most `V`, then the whole product of length `j` has norm at most
`2^g (j+1)^g U^{g+1} V^g e^{M j}`. -/
theorem n1_segProd_le_sharp {N : ℕ → Matrix n n ℝ} (hN : ∀ t, IsGrTri gr (N t)) {g : ℕ}
    (hg : ∀ i, gr i ≤ g) {U V M : ℝ} (hU : 1 ≤ U) (hV : 1 ≤ V) (hM : 0 ≤ M) (j : ℕ)
    (hdiag : ∀ s len, s + len ≤ j → n1 (grDiag gr (segProd N s len)) ≤ U * Real.exp (M * len))
    (hstep : ∀ t, t < j → n1 (N t) ≤ V) :
    n1 (segProd N 0 j) ≤
      2 ^ g * ((j : ℝ) + 1) ^ g * U ^ (g + 1) * V ^ g * Real.exp (M * j) := by
  have h := n1_segProd_mul_grBelow_le gr hN hU hV hM j hdiag hstep g 0 j (by omega)
  rwa [grBelow_eq_one gr hg, Matrix.mul_one] at h

end RationalBilliards
