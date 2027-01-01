/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec11_Relative.FlatBundle
import RationalBilliards.Sec05_Flags.RateSetting

/-!
# Lemma 5.7 on the stratum

The two estimates that the proof of Lemma 5.7 uses besides the volume bound: Lemma 5.5 (3) for the
relative transport on all of `V` ("taking the inverse exterior norm, splitting off the actual row
pair with factors `e^{±l}` and using the preceding balanced estimates", tex 1911–1925; `ext_holds`)
and the slope estimate of Proposition 5.3 (iii) (`tail_holds`); together `l57Rest_of_inputs`.
-/

open MeasureTheory Filter Topology Set Matrix
open scoped ENNReal NNReal MatrixGroups

namespace RationalBilliards
namespace Thm18
namespace L57R

open Dynamics Moduli Top10 CD2

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ} [hS : IsAbelianStratum g κ A]
  {𝔐 : SurfaceModel g κ A} {μ : Measure (unitAreaLocus A)}

/-! ### Part 1: the exponents `Λ_b` and the rates of Lemma 5.5 -/

section Rates

variable (I : StratumInputs 𝔐 μ)

/-- the increments of `Λ` are the Kontsevich–Zorich exponents -/
lemma Λ_succ_sub (l : ℕ) : I.Λ (l + 1) - I.Λ l =
    if h : l + 1 < I.kzI.spec.p then I.kzI.spec.χ ⟨l + 1, h⟩ else 0 := by
  rw [I.Λ_eq_psum, I.Λ_eq_psum, AssemblyLambda.psum_succ]
  ring

/-- the exponents lie in `[-1, 1]` -/
lemma abs_χ_le (i : Fin I.kzI.spec.p) : |I.kzI.spec.χ i| ≤ 1 := by
  obtain ⟨hp0, htop1, -⟩ := I.kzI.top
  have h1 : I.kzI.spec.χ i ≤ 1 := by
    rw [← htop1]
    exact I.kzI.spec.χ_anti.antitone (Fin.mk_le_of_le_val (Nat.zero_le _))
  have h2 : -1 ≤ I.kzI.spec.χ i := by
    have h3 := (I.kzI.symm ⟨0, hp0⟩).1
    rw [htop1] at h3
    rw [← h3]
    refine I.kzI.spec.χ_anti.antitone ?_
    rw [Fin.le_def, Fin.val_rev]
    change (i : ℕ) ≤ I.kzI.spec.p - (0 + 1)
    have := i.2
    omega
  exact abs_le.2 ⟨h2, h1⟩

/-- `|Λ_{l+1} - Λ_l| ≤ 1` -/
lemma abs_Λ_succ_sub_le (l : ℕ) : |I.Λ (l + 1) - I.Λ l| ≤ 1 := by
  rw [Λ_succ_sub I]
  split_ifs
  · exact abs_χ_le I _
  · rw [abs_zero]; exact zero_le_one

lemma Λ_succ_le (l : ℕ) : I.Λ (l + 1) ≤ I.Λ l + 1 := by
  have := (abs_le.1 (abs_Λ_succ_sub_le I l)).2; linarith

lemma Λ_le_succ (l : ℕ) : I.Λ l ≤ I.Λ (l + 1) + 1 := by
  have := (abs_le.1 (abs_Λ_succ_sub_le I l)).1; linarith

variable [IsProbabilityMeasure μ]

/-- `Λ` is increasing on the bottom half -/
lemma Λ_lt_succ {l : ℕ} (hl : 2 * (l + 1) ≤ I.G.V.N - 2) : I.Λ l < I.Λ (l + 1) := by
  have hp := I.le_p
  have h := Λ_succ_sub I l
  rw [dite_eq_left_of_eq_true (eq_true (by omega : l + 1 < I.kzI.spec.p))] at h
  have := I.χ_pos ⟨l + 1, by omega⟩ (by simpa using hl)
  linarith

lemma Λ_mono {c t : ℕ} (hc : c ≤ t) (hm : 2 * t ≤ I.G.V.N - 2) : I.Λ c ≤ I.Λ t := by
  induction t with
  | zero => rw [Nat.le_zero.1 hc]
  | succ t ih =>
    rcases Nat.lt_or_ge c (t + 1) with h | h
    · exact (ih (by omega) (by omega)).trans (Λ_lt_succ I hm).le
    · rw [le_antisymm hc h]

/-- `Λ_c ≤ Λ_{n}` for every `c ≤ 2n` -/
lemma Λ_le_mid {c : ℕ} (hc : c ≤ I.G.V.N - 2) : I.Λ c ≤ I.Λ ((I.G.V.N - 2) / 2) := by
  by_cases h2 : 2 * c ≤ I.G.V.N - 2
  · exact Λ_mono I (by omega) (Nat.mul_div_le _ _)
  · rw [← I.Λ_symm (l := c) hc]
    exact Λ_mono I (by omega) (Nat.mul_div_le _ _)

/-- `Λ_c = Λ_{2n - c}` written through `c' = 2n - c` -/
lemma Λ_eq_compl {c : ℕ} (hc : c ≤ I.G.V.N - 2) : I.Λ c = I.Λ (I.G.V.N - 2 - c) := by
  rw [← I.Λ_symm (l := I.G.V.N - 2 - c) (Nat.sub_le _ _), Nat.sub_sub_self hc]

/-- **The rate comparison for the first exterior degree `N + r - i`** (tex 1911–1925): the
exponents of the relative transport on `π⁻¹B` in the degrees `b = N + r - i - a`, `a ≤ 2`
(`a` slots of the row pair), plus `1` when exactly one row slot is used, are at most
`Γ_{k-1} = Γm i`. -/
lemma rate_le_Γm {i : ℕ} (hi : i ≤ (I.G.V.N - 2) / 2) (hN : 2 ≤ I.G.V.N) {b : ℕ}
    (hb1 : b ≤ I.G.V.N + I.G.V.r - i) (hb2 : I.G.V.N + I.G.V.r - i - b ≤ 2) {c : ℕ}
    (hc : c ≤ I.G.V.N - 2) (hcb : c ≤ b) (hbc : b - c ≤ I.G.V.r) :
    I.Λ c + (if I.G.V.N + I.G.V.r - i - b = 1 then 1 else 0) ≤ Γm I i := by
  have hi2 : 2 * i ≤ I.G.V.N - 2 := by omega
  rw [Λ_eq_compl I hc]
  set c' := I.G.V.N - 2 - c with hc'
  rcases Nat.eq_zero_or_pos i with rfl | hi0
  · have h0 : c' = 0 := by omega
    have ha : I.G.V.N + I.G.V.r - 0 - b ≠ 1 := by omega
    simp only [Γm, ↓reduceIte, h0, I.Λ_zero, ha]
    norm_num
  simp only [Γm, Nat.pos_iff_ne_zero.1 hi0, ↓reduceIte]
  by_cases ha1 : I.G.V.N + I.G.V.r - i - b = 1
  · rw [ite_eq_left_of_eq_true _ _ (eq_true ha1)]
    have := Λ_mono I (c := c') (t := i - 1) (by omega) (by omega)
    linarith
  · rw [ite_eq_right_of_eq_false _ _ (eq_false ha1), add_zero]
    by_cases ha0 : I.G.V.N + I.G.V.r - i - b = 0
    · have := Λ_mono I (c := c') (t := i - 1) (by omega) (by omega)
      linarith
    · have h1 := Λ_mono I (c := c') (t := i) (by omega) hi2
      have h2 := Λ_succ_le I (i - 1)
      rw [Nat.sub_add_cancel hi0] at h2
      linarith

/-- **The rate comparison for the second exterior degree `N + r - i - 2`** (tex 1911–1925),
against `Γ_{k+1} = Γp i`. -/
lemma rate_le_Γp {i : ℕ} (hi : i ≤ (I.G.V.N - 2) / 2) {b : ℕ}
    (hb2 : I.G.V.N + I.G.V.r - (i + 2) - b ≤ 2)
    {c : ℕ} (hc : c ≤ I.G.V.N - 2) (hcb : c ≤ b) (hbc : b - c ≤ I.G.V.r) :
    I.Λ c + (if I.G.V.N + I.G.V.r - (i + 2) - b = 1 then 1 else 0) ≤ Γp I i := by
  have hi2 : 2 * i ≤ I.G.V.N - 2 := by omega
  rw [Λ_eq_compl I hc]
  set c' := I.G.V.N - 2 - c with hc'
  have hc'N : c' ≤ I.G.V.N - 2 := Nat.sub_le _ _
  -- `Λ_i ≤ Γp i` and `Λ_n ≤ Γp i` when `i + 1 ≥ n`
  have hΓi : I.Λ i ≤ Γp I i := by
    unfold Γp
    split_ifs
    · linarith [Λ_le_succ I i]
    · linarith
  by_cases ha1 : I.G.V.N + I.G.V.r - (i + 2) - b = 1
  · rw [ite_eq_left_of_eq_true _ _ (eq_true ha1)]
    by_cases hlt : i < (I.G.V.N - 2) / 2
    · have := Λ_mono I (c := c') (t := i + 1) (by omega) (by omega)
      simp only [Γp, hlt, true_or, ↓reduceIte]
      linarith
    · have hin : i = (I.G.V.N - 2) / 2 := by omega
      by_cases hr : I.G.V.r = 0
      · have hcc : c' = i + 1 := by omega
        simp only [Γp, hr, or_true, ↓reduceIte, hcc, le_refl]
      · have := Λ_le_mid I hc'N
        simp only [Γp, hlt, hr, or_self, ↓reduceIte]
        rw [← hin] at this
        linarith
  · rw [ite_eq_right_of_eq_false _ _ (eq_false ha1), add_zero]
    by_cases ha0 : I.G.V.N + I.G.V.r - (i + 2) - b = 0
    · exact (Λ_mono I (c := c') (t := i) (by omega) hi2).trans hΓi
    · -- two row slots: `c' ≤ i + 2`
      by_cases h4 : 2 * (i + 2) ≤ I.G.V.N - 2
      · have h1 := Λ_mono I (c := c') (t := i + 2) (by omega) h4
        have h2 := Λ_succ_le I (i + 1)
        have hlt : i < (I.G.V.N - 2) / 2 := by omega
        simp only [Γp, hlt, true_or, ↓reduceIte]
        linarith
      · have h1 := Λ_le_mid I hc'N
        by_cases hlt : i < (I.G.V.N - 2) / 2
        · have he : i + 1 = (I.G.V.N - 2) / 2 := by omega
          simp only [Γp, hlt, true_or, ↓reduceIte]
          rw [he]
          linarith
        · have hin : i = (I.G.V.N - 2) / 2 := by omega
          rw [← hin] at h1
          exact h1.trans hΓi

end Rates

/-! ### Part 2: exterior norms of the row pair split off -/

section Block

variable {n l : ℕ}

lemma compound_diagonal_self (w : Fin n → ℝ) (S : {S : Finset (Fin n) // S.card = l}) :
    compound l (Matrix.diagonal w) S S = ∏ s ∈ S.1, w s := by
  rw [compound_apply, Matrix.submatrix_diagonal _ _ (subsetEmb_injective S), Matrix.det_diagonal]
  conv_rhs => rw [← image_subsetEmb S]
  rw [Finset.prod_image (fun a _ b _ h => subsetEmb_injective S h)]
  rfl

lemma compound_diagonal_ne (w : Fin n → ℝ) {S' S : {S : Finset (Fin n) // S.card = l}}
    (h : S' ≠ S) : compound l (Matrix.diagonal w) S' S = 0 := by
  have : ∃ t ∈ S'.1, t ∉ S.1 := by
    by_contra hc
    push Not at hc
    exact h (Subtype.ext (Finset.eq_of_subset_of_card_le hc (by rw [S.2, S'.2])))
  obtain ⟨t, ht, htS⟩ := this
  rw [← image_subsetEmb S'] at ht
  obtain ⟨k, -, hk⟩ := Finset.mem_image.1 ht
  rw [compound_apply]
  refine Matrix.det_eq_zero_of_row_eq_zero k fun j => ?_
  rw [Matrix.submatrix_apply, Matrix.diagonal_apply_ne]
  intro he
  apply htS
  rw [← hk, he]
  exact subsetEmb_mem S j

lemma compound_transpose (M : Matrix (Fin n) (Fin n) ℝ)
    (S' S : {S : Finset (Fin n) // S.card = l}) :
    compound l M.transpose S S' = compound l M S' S := by
  rw [compound_apply, compound_apply, ← Matrix.transpose_submatrix, Matrix.det_transpose]

lemma compound_mul_diagonal (M : Matrix (Fin n) (Fin n) ℝ) (w : Fin n → ℝ)
    (S' S : {S : Finset (Fin n) // S.card = l}) :
    compound l (M * Matrix.diagonal w) S' S = compound l M S' S * ∏ s ∈ S.1, w s := by
  rw [compound_mul, Matrix.mul_apply, Finset.sum_eq_single S, compound_diagonal_self]
  · intro T _ hT
    rw [compound_diagonal_ne w hT, mul_zero]
  · intro h; exact absurd (Finset.mem_univ S) h

/-- the weights `(1, …, 1, e^t, e^{-t})`: the diagonal transport of the row pair `(x, y)` in
Hodge-orthonormal frames (`a_{-t}` multiplies the rows by `e^{-t}`, `e^{t}`) -/
noncomputable def rowW (d : ℕ) (t : ℝ) : Fin (d + 2) → ℝ :=
  Fin.append (fun _ => 1) ![Real.exp t, Real.exp (-t)]

lemma rowW_eq (d : ℕ) (t : ℝ) (s : Fin (d + 2)) : rowW d t s =
    (if s = Fin.natAdd d 0 then Real.exp t else 1) *
      (if s = Fin.natAdd d 1 then Real.exp (-t) else 1) := by
  induction s using Fin.addCases with
  | left s =>
    have h0 : Fin.castAdd 2 s ≠ Fin.natAdd d 0 := by
      intro h; have := congrArg Fin.val h; simp at this; omega
    have h1 : Fin.castAdd 2 s ≠ Fin.natAdd d 1 := by
      intro h; have := congrArg Fin.val h; simp at this; omega
    simp [rowW, h0, h1]
  | right s =>
    fin_cases s
    · have h1 : Fin.natAdd d (0 : Fin 2) ≠ Fin.natAdd d 1 := by
        intro h; have := congrArg Fin.val h; simp at this
      simp [rowW, h1]
    · have h1 : Fin.natAdd d (1 : Fin 2) ≠ Fin.natAdd d 0 := by
        intro h; have := congrArg Fin.val h; simp at this
      simp [rowW, h1]

lemma card_filter_not_lt {d : ℕ} (S : {S : Finset (Fin (d + 2)) // S.card = l}) :
    (S.1.filter fun i : Fin (d + 2) => ¬ (i : ℕ) < d).card = l - absCount d S.1 := by
  have h := Finset.card_filter_add_card_filter_not (s := S.1) fun i : Fin (d + 2) => (i : ℕ) < d
  rw [S.2] at h
  unfold absCount
  omega

lemma prod_rowW_le {d : ℕ} {t : ℝ} (ht : 0 ≤ t) (S : {S : Finset (Fin (d + 2)) // S.card = l}) :
    |∏ s ∈ S.1, rowW d t s| ≤ if l - absCount d S.1 = 1 then Real.exp t else 1 := by
  simp only [rowW_eq, Finset.prod_mul_distrib, Finset.prod_ite_eq', abs_mul]
  have he : 1 ≤ Real.exp t := Real.one_le_exp ht
  have he' : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have hK := card_filter_not_lt S
  set K := S.1.filter fun i : Fin (d + 2) => ¬ (i : ℕ) < d
  have hmem : ∀ i ∈ K, i = Fin.natAdd d 0 ∨ i = Fin.natAdd d 1 := by
    intro i hi
    have hi' := (Finset.mem_filter.1 hi).2
    rcases i with ⟨i, hi2⟩
    simp only [Fin.ext_iff, Fin.val_natAdd]
    simp at hi'
    omega
  have hK0 : ∀ i, i ∈ S.1 → (i = Fin.natAdd d 0 ∨ i = Fin.natAdd d 1) → i ∈ K := by
    intro i hi hi'
    refine Finset.mem_filter.2 ⟨hi, ?_⟩
    rcases hi' with rfl | rfl <;> simp
  by_cases h0 : Fin.natAdd d 0 ∈ S.1 <;> by_cases h1 : Fin.natAdd d 1 ∈ S.1
  · simp only [h0, h1, ↓reduceIte, Real.abs_exp]
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    split_ifs <;> linarith
  · have hKe : K = {Fin.natAdd d 0} := by
      ext i
      simp only [Finset.mem_singleton]
      constructor
      · intro hi
        rcases hmem i hi with h | h
        · exact h
        · exact absurd (h ▸ (Finset.mem_filter.1 hi).1) h1
      · rintro rfl; exact hK0 _ h0 (Or.inl rfl)
    rw [hKe, Finset.card_singleton] at hK
    simp only [h0, h1, ↓reduceIte, Real.abs_exp, abs_one, mul_one, ← hK, le_refl]
  · have hKe : K = {Fin.natAdd d 1} := by
      ext i
      simp only [Finset.mem_singleton]
      constructor
      · intro hi
        rcases hmem i hi with h | h
        · exact absurd (h ▸ (Finset.mem_filter.1 hi).1) h0
        · exact h
      · rintro rfl; exact hK0 _ h1 (Or.inr rfl)
    rw [hKe, Finset.card_singleton] at hK
    simp only [h0, h1, ↓reduceIte, Real.abs_exp, abs_one, one_mul, ← hK]
    linarith
  · simp only [h0, h1, ↓reduceIte, abs_one, mul_one]
    split_ifs <;> linarith

lemma isBlockTri_extMat_zero_transpose {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) :
    IsBlockTri d (extMat A (0 : Matrix (Fin 2) (Fin d) ℝ)).transpose := by
  intro p q hp hq
  rw [Matrix.transpose_apply]
  induction p using Fin.addCases with
  | left p =>
    induction q using Fin.addCases with
    | left q => simp at hq; omega
    | right q => rw [extMat_natAdd_castAdd, Matrix.zero_apply]
  | right p => simp at hp

/-- **Exterior norms after splitting off the row pair** (tex 1923–1925: "splitting off the
actual row pair with factors `e^{±l}`"): for the block matrix `diag(A, e^t, e^{-t})`, every
minor of size `l` is a minor of `A` of size `b` (the number of slots in the first block) times
the product of the row-pair factors it uses, which is `e^{±t}` if it uses exactly one of them and
`1` otherwise. -/
theorem sqrt_extNormSq_block_le {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) {t B : ℝ} (ht : 0 ≤ t)
    (hB0 : 0 ≤ B) (hB : ∀ b ≤ d, b ≤ l → l - b ≤ 2 →
      Real.sqrt (extNormSq b A) * (if l - b = 1 then Real.exp t else 1) ≤ B) :
    Real.sqrt (extNormSq l (extMat A (0 : Matrix (Fin 2) (Fin d) ℝ) *
      Matrix.diagonal (rowW d t))) ≤ ((d + 2).choose l : ℝ) ^ 2 * B := by
  refine (sqrt_extNormSq_le_sum_abs_compound _).trans ?_
  have hentry : ∀ S' S : {S : Finset (Fin (d + 2)) // S.card = l},
      |compound l (extMat A (0 : Matrix (Fin 2) (Fin d) ℝ) * Matrix.diagonal (rowW d t)) S' S|
        ≤ B := by
    intro S' S
    rw [compound_mul_diagonal, abs_mul]
    rcases lt_trichotomy (absCount d S'.1) (absCount d S.1) with h | h | h
    · rw [← compound_transpose,
        compound_eq_zero_of_absCount_lt (isBlockTri_extMat_zero_transpose A) S S' h,
        abs_zero, zero_mul]
      exact hB0
    · have h1 := abs_compound_le_of_absCount_eq (isBlockTri_extMat A (0 : Matrix (Fin 2) (Fin d) ℝ))
        (isUnipBlock_extMat A (0 : Matrix (Fin 2) (Fin d) ℝ)) S' S h
      rw [extMat_submatrix_castAdd] at h1
      have h2 := prod_rowW_le (d := d) ht S
      refine (mul_le_mul h1 h2 (abs_nonneg _) (Real.sqrt_nonneg _)).trans ?_
      exact hB _ (absCount_le_left S.1) (absCount_le S) (sub_absCount_le S)
    · rw [compound_eq_zero_of_absCount_lt
        (isBlockTri_extMat A (0 : Matrix (Fin 2) (Fin d) ℝ)) S' S h, abs_zero, zero_mul]
      exact hB0
  calc ∑ S', ∑ S, |compound l (extMat A (0 : Matrix (Fin 2) (Fin d) ℝ) *
        Matrix.diagonal (rowW d t)) S' S|
      ≤ ∑ _S' : {S : Finset (Fin (d + 2)) // S.card = l},
          ∑ _S : {S : Finset (Fin (d + 2)) // S.card = l}, B :=
        Finset.sum_le_sum fun S' _ => Finset.sum_le_sum fun S _ => hentry S' S
    _ = ((d + 2).choose l : ℝ) ^ 2 * B := by
        simp only [Finset.sum_const, Finset.card_univ, card_subsets, nsmul_eq_mul]
        ring

/-- **Exterior norms in orthonormal frames**: if `T Q = Q' D` with `Q, Q'` orthonormal frames
of the same dimension, the exterior norms of `T` are at most those of `D`. -/
theorem extNormSq_le_of_mul_eq {k : ℕ} (hnk : k = n) {T : Matrix (Fin n) (Fin n) ℝ}
    {D : Matrix (Fin k) (Fin k) ℝ} {Q Q' : Matrix (Fin n) (Fin k) ℝ}
    (hQ : Q.transpose * Q = 1) (hQ' : Q'.transpose * Q' = 1) (h : T * Q = Q' * D) :
    extNormSq l T ≤ extNormSq l D := by
  subst hnk
  have hQQ : Q * Q.transpose = 1 := mul_eq_one_comm.1 hQ
  refine extNormSq_le_of_forall (extNormSq_nonneg _) fun P => ?_
  have e : T * P = Q' * (D * (Q.transpose * P)) := by
    calc T * P = T * (Q * Q.transpose) * P := by rw [hQQ, Matrix.mul_one]
      _ = Q' * (D * (Q.transpose * P)) := by
          rw [← Matrix.mul_assoc T, h]; simp only [Matrix.mul_assoc]
  rw [e, gramDet_orthogonal_mul hQ']
  refine (gramDet_mul_le_extNormSq D _).trans_eq ?_
  rw [gramDet_orthogonal_mul (O := Q.transpose) (by rw [Matrix.transpose_transpose, hQQ])]

end Block

/-! ### Part 3: orthonormal frames adapted to the row pair and to `π⁻¹B` -/

section Polar

variable {n k k' : ℕ}

/-- polarization -/
lemma dot_eq_of_sq_eq {X : Matrix (Fin k) (Fin n) ℝ} {Y : Matrix (Fin k') (Fin n) ℝ}
    (h : ∀ a, (X *ᵥ a) ⬝ᵥ (X *ᵥ a) = (Y *ᵥ a) ⬝ᵥ (Y *ᵥ a)) (a b : Fin n → ℝ) :
    (X *ᵥ a) ⬝ᵥ (X *ᵥ b) = (Y *ᵥ a) ⬝ᵥ (Y *ᵥ b) := by
  have h1 := h (a + b)
  simp only [Matrix.mulVec_add, add_dotProduct, dotProduct_add] at h1
  rw [h a, h b] at h1
  have e1 := dotProduct_comm (X *ᵥ b) (X *ᵥ a)
  have e2 := dotProduct_comm (Y *ᵥ b) (Y *ᵥ a)
  linarith

/-- an isometry has orthonormal columns -/
lemma transpose_mul_self_eq_one {Q : Matrix (Fin k) (Fin n) ℝ}
    (h : ∀ w, (Q *ᵥ w) ⬝ᵥ (Q *ᵥ w) = w ⬝ᵥ w) : Q.transpose * Q = 1 := by
  have h' : ∀ a, (Q *ᵥ a) ⬝ᵥ (Q *ᵥ a) = ((1 : Matrix (Fin n) (Fin n) ℝ) *ᵥ a) ⬝ᵥ
      ((1 : Matrix (Fin n) (Fin n) ℝ) *ᵥ a) := fun a => by rw [Matrix.one_mulVec]; exact h a
  ext i j
  have := dot_eq_of_sq_eq h' (Pi.single i 1) (Pi.single j 1)
  rw [Matrix.one_mulVec, Matrix.one_mulVec, Matrix.mulVec_single_one,
    Matrix.mulVec_single_one] at this
  have e1 : (Q.transpose * Q) i j = Q.col i ⬝ᵥ Q.col j := by
    simp [Matrix.mul_apply, dotProduct]
  rw [e1, this, Matrix.one_apply]
  simp [Pi.single_apply, eq_comm]

end Polar

variable (G : Cover (g := g) (κ := κ) μ)

/-- **The row pair in the ambient harmonic norm** (G).  "The pair `(πx, πy)` is Hodge-orthonormal
in area one" (tex 806–807); "The tautological plane and `B` are Hodge-orthogonal, symplectic,
flat-invariant summands of `𝒱_a`" (tex 799–801); "The actual row `y` has harmonic norm one"
(tex 1868), and the same holds for `x` (the harmonic representative of the tautological classes
is the holomorphic form itself, so the rows are their own harmonic lifts: "Components along the
tautological plane refer to the flat rows, including their relative coordinates", tex 1624–1626).
These are facts of Hodge theory on the surface `q`, used only to split off the row pair from
the relative transport (tex 1923–1925). -/
structure RowSplit : Prop where
  /-- (G) `‖πx‖ = 1` in the Hodge norm (tex 806–807) -/
  hodge_x : ∀ q : G.Mt, G.V.quad (G.hodgeG q) (G.dev q).1 = 1
  /-- (G) `‖πy‖ = 1` in the Hodge norm (tex 806–807) -/
  hodge_y : ∀ q : G.Mt, G.V.quad (G.hodgeG q) (G.dev q).2 = 1
  /-- (G) `πx ⊥ πy` in the Hodge norm (tex 806–807) -/
  hodge_xy : ∀ q : G.Mt, G.V.absP (G.dev q).1 ⬝ᵥ (G.hodgeG q *ᵥ G.V.absP (G.dev q).2) = 0
  /-- (G) the row `x` has ambient harmonic norm one (tex 1868 for `y`; same for `x`) -/
  harm_x : ∀ q : G.Mt, G.harmQ q (G.dev q).1 = 1
  /-- (G) "The actual row `y` has harmonic norm one" (tex 1868) -/
  harm_y : ∀ q : G.Mt, G.harmQ q (G.dev q).2 = 1
  /-- (G) `πx ⊥ B` in the Hodge norm (tex 799–800) -/
  perp_x : ∀ (q : G.Mt) (c : Fin (G.V.N - 2) → ℝ),
    G.V.absP (G.dev q).1 ⬝ᵥ (G.hodgeG q *ᵥ (G.bframe q *ᵥ c)) = 0
  /-- (G) `πy ⊥ B` in the Hodge norm (tex 799–800) -/
  perp_y : ∀ (q : G.Mt) (c : Fin (G.V.N - 2) → ℝ),
    G.V.absP (G.dev q).2 ⬝ᵥ (G.hodgeG q *ᵥ (G.bframe q *ᵥ c)) = 0

variable {G}

lemma hLr_acoord (q : G.Mt) (v : Fin G.V.dV → ℝ) :
    G.hLr q *ᵥ G.acoord v =
      Fin.append (G.hL q *ᵥ G.V.absP v) ((G.V.adapt v).2 - G.hs q *ᵥ G.V.absP v) := by
  rw [Cover.acoord, Cover.hLr_mulVec]
  rfl

lemma dot_hodgeG (q : G.Mt) (a b : Fin G.V.N → ℝ) :
    a ⬝ᵥ (G.hodgeG q *ᵥ b) = (G.hL q *ᵥ a) ⬝ᵥ (G.hL q *ᵥ b) := by
  rw [G.hodgeG_eq, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose,
    dotProduct_comm]

/-- a vector of ambient harmonic norm equal to its Hodge norm is its own harmonic lift -/
lemma defect_eq_zero {q : G.Mt} {v : Fin G.V.dV → ℝ} (h1 : G.V.quad (G.hodgeG q) v = 1)
    (h2 : G.harmQ q v = 1) : (G.V.adapt v).2 - G.hs q *ᵥ G.V.absP v = 0 := by
  rw [G.harmQ_eq] at h2
  have h3 : (G.hL q *ᵥ G.V.absP v) ⬝ᵥ (G.hL q *ᵥ G.V.absP v) = 1 := by
    rw [← dot_hodgeG]; exact h1
  rw [h3] at h2
  exact dotProduct_self_eq_zero.1 (by linarith)

/-- the Hodge inner product is deck invariant (polarization of `hodge_deck`) -/
lemma hodge_deck_dot (γ : G.Γ) (q : G.Mt) (a b : Fin G.V.N → ℝ) :
    (G.hL (γ • q) *ᵥ (G.ρabs γ *ᵥ a)) ⬝ᵥ (G.hL (γ • q) *ᵥ (G.ρabs γ *ᵥ b)) =
      (G.hL q *ᵥ a) ⬝ᵥ (G.hL q *ᵥ b) := by
  have h : ∀ a, ((G.hL (γ • q) * G.ρabs γ) *ᵥ a) ⬝ᵥ ((G.hL (γ • q) * G.ρabs γ) *ᵥ a) =
      (G.hL q *ᵥ a) ⬝ᵥ (G.hL q *ᵥ a) := by
    intro a
    have h1 := G.hodge_deck γ q (G.V.incl a)
    unfold VModel.quad at h1
    rw [G.absP_ρ, G.V.absP_incl, dot_hodgeG, dot_hodgeG] at h1
    rw [← Matrix.mulVec_mulVec]
    exact h1
  have := dot_eq_of_sq_eq h a b
  simpa only [← Matrix.mulVec_mulVec] using this

/-- the harmonic coordinates `(α, z) ↦ Ψ_B(s) α + harmonic lift + z` at `s`, as a linear map -/
noncomputable def hvL (s : G.Mt) : (Fin (G.V.N - 2 + G.V.r) → ℝ) →ₗ[ℝ] (Fin G.V.dV → ℝ) :=
  G.V.adapt.symm.toLinearMap ∘ₗ LinearMap.prod
    ((G.bframe s).mulVecLin ∘ₗ LinearMap.funLeft ℝ ℝ (Fin.castAdd G.V.r))
    ((G.hs s * G.bframe s).mulVecLin ∘ₗ LinearMap.funLeft ℝ ℝ (Fin.castAdd G.V.r) +
      LinearMap.funLeft ℝ ℝ (Fin.natAdd (G.V.N - 2)))

lemma hvL_append (s : G.Mt) (α : Fin (G.V.N - 2) → ℝ) (z : Fin G.V.r → ℝ) :
    hvL s (Fin.append α z) = G.V.vec (G.bframe s *ᵥ α) (G.hs s *ᵥ (G.bframe s *ᵥ α) + z) := by
  have h1 : (Fin.append α z) ∘ Fin.castAdd G.V.r = α := funext fun j => Fin.append_left _ _ j
  have h2 : (Fin.append α z) ∘ Fin.natAdd (G.V.N - 2) = z := funext fun j => Fin.append_right _ _ j
  simp only [hvL, LinearMap.coe_comp, Function.comp_apply, VModel.vec,
    LinearEquiv.coe_toLinearMap]
  congr 1
  refine Prod.ext ?_ ?_
  · change G.bframe s *ᵥ (Fin.append α z ∘ Fin.castAdd G.V.r) = _
    rw [h1]
  · change (G.hs s * G.bframe s) *ᵥ (Fin.append α z ∘ Fin.castAdd G.V.r) +
      Fin.append α z ∘ Fin.natAdd (G.V.N - 2) = _
    rw [h1, h2, Matrix.mulVec_mulVec]

/-- **The frame of `V` at `q = γ s`**: `π⁻¹B` in the harmonic coordinates at `s` transported by
the deck matrix `ρ(γ)`, followed by the two rows `(x, y)` of `q` -/
noncomputable def frL (γ : G.Γ) (s : G.Mt) :
    (Fin (G.V.N - 2 + G.V.r + 2) → ℝ) →ₗ[ℝ] (Fin G.V.dV → ℝ) :=
  (G.ρ γ).toLinearMap ∘ₗ hvL s ∘ₗ LinearMap.funLeft ℝ ℝ (Fin.castAdd 2) +
    (LinearMap.proj (Fin.natAdd (G.V.N - 2 + G.V.r) (0 : Fin 2))).smulRight (G.dev (γ • s)).1 +
    (LinearMap.proj (Fin.natAdd (G.V.N - 2 + G.V.r) (1 : Fin 2))).smulRight (G.dev (γ • s)).2

lemma frL_append (γ : G.Γ) (s : G.Mt) (w : Fin (G.V.N - 2 + G.V.r) → ℝ) (u : Fin 2 → ℝ) :
    frL γ s (Fin.append w u) =
      G.ρ γ (hvL s w) + u 0 • (G.dev (γ • s)).1 + u 1 • (G.dev (γ • s)).2 := by
  have h1 : (Fin.append w u) ∘ Fin.castAdd 2 = w := funext fun j => Fin.append_left _ _ j
  simp only [frL, LinearMap.add_apply, LinearMap.coe_comp, Function.comp_apply,
    LinearMap.smulRight_apply, LinearMap.proj_apply, Fin.append_right,
    LinearEquiv.coe_toLinearMap]
  rw [show (LinearMap.funLeft ℝ ℝ (Fin.castAdd 2)) (Fin.append w u) = w from h1]

section FrameMat

variable (I : StratumInputs 𝔐 μ)

/-- **The frame `frL γ s` read in the relative harmonic coordinates at `γ s`** (the coordinates
in which `Cover.trR` is written) -/
noncomputable def frM (γ : I.G.Γ) (s : I.G.Mt) :
    Matrix (Fin (I.G.V.N + I.G.V.r)) (Fin (I.G.V.N - 2 + I.G.V.r + 2)) ℝ :=
  I.G.hLr (γ • s) * I.acM * LinearMap.toMatrix' (frL γ s)

lemma frM_mulVec (γ : I.G.Γ) (s : I.G.Mt) (w : Fin (I.G.V.N - 2 + I.G.V.r + 2) → ℝ) :
    frM I γ s *ᵥ w = I.G.hLr (γ • s) *ᵥ I.acL (frL γ s w) := by
  rw [frM, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, LinearMap.toMatrix'_mulVec,
    I.acM_mulVec]
  rfl

/-- the relative harmonic coordinates of a deck image of a harmonic vector -/
lemma hLr_acoord_ρ_hvL (γ : I.G.Γ) (s : I.G.Mt) (α : Fin (I.G.V.N - 2) → ℝ)
    (z : Fin I.G.V.r → ℝ) :
    I.G.hLr (γ • s) *ᵥ I.acL (I.G.ρ γ (hvL s (Fin.append α z))) =
      Fin.append (I.G.hL (γ • s) *ᵥ (I.G.ρabs γ *ᵥ (I.G.bframe s *ᵥ α))) z := by
  change I.G.hLr (γ • s) *ᵥ I.G.acoord _ = _
  rw [hvL_append, I.G.ρ_vec_add, I.G.hs_deck_apply, Cover.vec_add_vec, add_zero, hLr_acoord,
    Cover.adapt_vec, VModel.absP_vec, add_sub_cancel_left]

lemma hLr_acoord_row {q : I.G.Mt} {v : Fin I.G.V.dV → ℝ} (h1 : I.G.V.quad (I.G.hodgeG q) v = 1)
    (h2 : I.G.harmQ q v = 1) :
    I.G.hLr q *ᵥ I.acL v = Fin.append (I.G.hL q *ᵥ I.G.V.absP v) 0 := by
  change I.G.hLr q *ᵥ I.G.acoord v = _
  rw [hLr_acoord, defect_eq_zero h1 h2]

private lemma append_lin {n r : ℕ} (a b c : Fin n → ℝ) (z : Fin r → ℝ) (s t : ℝ) :
    Fin.append a z + s • Fin.append b (0 : Fin r → ℝ) + t • Fin.append c (0 : Fin r → ℝ) =
      Fin.append (a + s • b + t • c) z := by
  ext i
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp

/-- the Hodge norm of the harmonic vector `Ψ_B α` is `|α|` -/
lemma hL_bframe_dot (s : I.G.Mt) (α : Fin (I.G.V.N - 2) → ℝ) :
    (I.G.hL s *ᵥ (I.G.bframe s *ᵥ α)) ⬝ᵥ (I.G.hL s *ᵥ (I.G.bframe s *ᵥ α)) = α ⬝ᵥ α := by
  have h := I.G.harmQ_harmonic s α 0
  rw [I.G.harmQ_eq, Cover.adapt_vec, VModel.absP_vec, add_zero, sub_self] at h
  simpa using h

/-- **The frames `frM γ s` are orthonormal** (`RowSplit`, deck invariance of the harmonic norm,
Hodge orthonormality of `Ψ_B`). -/
theorem frM_orth (R : RowSplit I.G) (γ : I.G.Γ) (s : I.G.Mt) :
    (frM I γ s).transpose * frM I γ s = 1 := by
  refine transpose_mul_self_eq_one fun w => ?_
  obtain ⟨w1, u, rfl⟩ : ∃ w1 u, w = Fin.append w1 u := ⟨_, _, Fin.append_castAdd_natAdd.symm⟩
  obtain ⟨α, z, rfl⟩ : ∃ α z, w1 = Fin.append α z := ⟨_, _, Fin.append_castAdd_natAdd.symm⟩
  set q := γ • s with hq
  rw [frM_mulVec, frL_append, map_add, map_add, map_smul, map_smul, Matrix.mulVec_add,
    Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, hLr_acoord_ρ_hvL,
    hLr_acoord_row I (R.hodge_x q) (R.harm_x q), hLr_acoord_row I (R.hodge_y q) (R.harm_y q),
    append_lin, RelPlanes.append_dot_append, RelPlanes.append_dot_append,
    RelPlanes.append_dot_append]
  have hx : I.G.V.absP (I.G.dev q).1 = I.G.ρabs γ *ᵥ I.G.V.absP (I.G.dev s).1 := by
    rw [hq, I.G.dev_deck, I.G.absP_ρ]
  have hy : I.G.V.absP (I.G.dev q).2 = I.G.ρabs γ *ᵥ I.G.V.absP (I.G.dev s).2 := by
    rw [hq, I.G.dev_deck, I.G.absP_ρ]
  set v1 := I.G.hL q *ᵥ (I.G.ρabs γ *ᵥ (I.G.bframe s *ᵥ α))
  set v2 := I.G.hL q *ᵥ I.G.V.absP (I.G.dev q).1
  set v3 := I.G.hL q *ᵥ I.G.V.absP (I.G.dev q).2
  have h11 : v1 ⬝ᵥ v1 = α ⬝ᵥ α := by
    simp only [v1]; rw [hq, hodge_deck_dot, hL_bframe_dot]
  have h12 : v1 ⬝ᵥ v2 = 0 := by
    simp only [v1, v2]
    rw [hx, hq, hodge_deck_dot, dotProduct_comm, ← dot_hodgeG]; exact R.perp_x s α
  have h13 : v1 ⬝ᵥ v3 = 0 := by
    simp only [v1, v3]
    rw [hy, hq, hodge_deck_dot, dotProduct_comm, ← dot_hodgeG]; exact R.perp_y s α
  have h22 : v2 ⬝ᵥ v2 = 1 := by rw [← dot_hodgeG]; exact R.hodge_x q
  have h33 : v3 ⬝ᵥ v3 = 1 := by rw [← dot_hodgeG]; exact R.hodge_y q
  have h23 : v2 ⬝ᵥ v3 = 0 := by rw [← dot_hodgeG]; exact R.hodge_xy q
  have h21 : v2 ⬝ᵥ v1 = 0 := by rw [dotProduct_comm]; exact h12
  have h31 : v3 ⬝ᵥ v1 = 0 := by rw [dotProduct_comm]; exact h13
  have h32 : v3 ⬝ᵥ v2 = 0 := by rw [dotProduct_comm]; exact h23
  simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul,
    h11, h12, h13, h22, h33, h23, h21, h31, h32]
  simp only [dotProduct, Fin.sum_univ_two]
  ring

/-- the row-pair weights applied to a vector -/
lemma diagonal_rowW_mulVec {d : ℕ} (t : ℝ) (w : Fin d → ℝ) (u : Fin 2 → ℝ) :
    Matrix.diagonal (rowW d t) *ᵥ Fin.append w u =
      Fin.append w ![Real.exp t * u 0, Real.exp (-t) * u 1] := by
  ext i
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i
  · simp [rowW, Matrix.mulVec_diagonal]
  · fin_cases i <;> simp [rowW, Matrix.mulVec_diagonal]

/-- **The relative transport in the frames `frM`** (Section 5.3 and the row pair): at a lift `p`
of a point `x` of the good locus, with `γ_p` the deck element of `p` and `δ = γ(a_{-L}, x)`,
`trR(a_{-L}, p) frM(γ_p, s(x)) = frM(γ_p δ, s(a_{-L}x)) · diag(M(a_{-L}, x), e^L, e^{-L})`:
on `π⁻¹B` the transport is `Cover.relCocycle` (`transport_harmonic`), and the rows `x, y` of `p`
are `e^{L}`, `e^{-L}` times the rows of `a_{-L} p` (`dev_aSL`). -/
theorem trR_mul_frM {x : unitAreaLocus A} (hx : x ∈ I.G.good) {p : I.G.Mt} (hp : I.G.pr p = x)
    (L : ℕ) :
    I.G.trR (SL2.aSL (-(L : ℝ))) p * frM I (I.G.repElt p) (I.G.sec x) =
      frM I (I.G.repElt p * I.G.deckElt (SL2.aSL (-(L : ℝ))) x)
          (I.G.sec (SL2.aSL (-(L : ℝ)) • x)) *
        (extMat (I.G.relCocycle.M (SL2.aSL (-(L : ℝ))) x)
          (0 : Matrix (Fin 2) (Fin (I.G.V.N - 2 + I.G.V.r)) ℝ) *
          Matrix.diagonal (rowW (I.G.V.N - 2 + I.G.V.r) L)) := by
  subst hp
  set h := SL2.aSL (-(L : ℝ)) with hh
  have hrep : I.G.repElt p • I.G.sec (I.G.pr p) = p := I.G.repElt_spec hx
  have hq' : (I.G.repElt p * I.G.deckElt h (I.G.pr p)) • I.G.sec (h • I.G.pr p) = h • p := by
    rw [mul_smul, I.G.deckElt_spec h hx, I.G.deck_comm, hrep]
  have key : LinearMap.toMatrix' (frL (I.G.repElt p) (I.G.sec (I.G.pr p))) =
      LinearMap.toMatrix' (frL (I.G.repElt p * I.G.deckElt h (I.G.pr p))
        (I.G.sec (h • I.G.pr p))) *
      (extMat (I.G.relCocycle.M h (I.G.pr p))
          (0 : Matrix (Fin 2) (Fin (I.G.V.N - 2 + I.G.V.r)) ℝ) *
          Matrix.diagonal (rowW (I.G.V.N - 2 + I.G.V.r) L)) := by
    refine FlatGr.mat_ext_mulVec fun w => ?_
    rw [← Matrix.mulVec_mulVec, LinearMap.toMatrix'_mulVec, LinearMap.toMatrix'_mulVec]
    obtain ⟨w1, u, rfl⟩ : ∃ w1 u, w = Fin.append w1 u :=
      ⟨_, _, Fin.append_castAdd_natAdd.symm⟩
    obtain ⟨α, z, rfl⟩ : ∃ α z, w1 = Fin.append α z := ⟨_, _, Fin.append_castAdd_natAdd.symm⟩
    rw [← Matrix.mulVec_mulVec, diagonal_rowW_mulVec, extMat_mulVec, Matrix.zero_mulVec,
      zero_add, RelCocycle.M, extMat_mulVec, Cover.relCocycle_A, Cover.relCocycle_C,
      frL_append, frL_append, hvL_append, hvL_append, hrep, hq', I.G.dev_aSL, neg_neg,
      add_comm (I.G.shearB h (I.G.pr p) *ᵥ α) z, ← I.G.transport_harmonic h hx α z, map_mul,
      mul_apply_eq_comp, ← mul_apply_eq_comp (I.G.ρ (I.G.deckElt h (I.G.pr p))), ← map_mul,
      mul_inv_cancel, map_one, FunLike.coe_one_eq_id, id_eq, smul_smul, smul_smul]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [show Real.exp (L : ℝ) * u 0 * Real.exp (-(L : ℝ)) = u 0 by
        rw [mul_comm, ← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul],
      show Real.exp (-(L : ℝ)) * u 1 * Real.exp (L : ℝ) = u 1 by
        rw [mul_comm, ← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]]
  unfold frM
  rw [hrep, hq', Matrix.mul_assoc (I.G.hLr p), I.G.trR_mul_hLr, key]
  simp only [Matrix.mul_assoc]

end FrameMat

/-! ### Part 4: Lemma 5.5 (3) for the relative transport on `V` (`L57Rest.ext`) -/

section Ext

lemma two_le_N (G : Cover (g := g) (κ := κ) μ) (p : G.Mt) : 2 ≤ G.V.N := by
  by_contra hN
  push Not at hN
  have h := G.dev_area p
  rw [VModel.Ωf_apply] at h
  have hJ : G.V.J = 0 := by
    ext i j
    have hij : i = j := Fin.ext (by have := i.2; have := j.2; omega)
    subst hij
    have h1 := congrFun (congrFun G.V.J_anti i) i
    simp only [Matrix.transpose_apply, Matrix.neg_apply] at h1
    simp only [Matrix.zero_apply]
    linarith
  rw [hJ, Matrix.zero_mulVec, dotProduct_zero] at h
  exact zero_ne_one h

/-- Borel–Cantelli for exponentially small probabilities -/
lemma ae_eventually_notMem_of_exp {Ω : Type*} [MeasurableSpace Ω] (ρ : Measure Ω)
    [IsFiniteMeasure ρ] {S : ℕ → Set Ω} {C c : ℝ} (hc : 0 < c)
    (h : ∀ j : ℕ, ρ.real (S j) ≤ C * Real.exp (-c * j)) : ∀ᵐ x ∂ρ, ∀ᶠ j in atTop, x ∉ S j := by
  have hle : ∀ j, ρ (S j) ≤ ENNReal.ofReal (C * Real.exp (-c * j)) := fun j => by
    rw [← ofReal_measureReal (measure_ne_top _ _)]
    exact ENNReal.ofReal_le_ofReal (h j)
  have hgeo : Summable fun j : ℕ => C * Real.exp (-c * j) := by
    have h1 : Summable fun j : ℕ => Real.exp (-c) ^ j :=
      summable_geometric_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.2 (by linarith))
    refine (h1.mul_left C).congr fun j => ?_
    rw [← Real.exp_natCast_mul]
    ring_nf
  have hsum : ∑' j, ρ (S j) ≠ ∞ := by
    refine ne_top_of_le_ne_top ?_ (tsum_le_tsum hle)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun j => measureReal_nonneg.trans (h j)) hgeo]
    exact ENNReal.ofReal_ne_top
  exact ae_eventually_notMem hsum

lemma relRate_congr {Λ Λ' : ℕ → ℝ} {d r i : ℕ} (h : ∀ b ≤ d, Λ b = Λ' b) :
    RelCocycle.relRate Λ d r i = RelCocycle.relRate Λ' d r i := by
  unfold RelCocycle.relRate
  split_ifs with hne
  · exact Finset.sup'_congr hne rfl fun b hb => h b (by simp at hb; omega)
  · rfl

lemma sqrt_le_exp_of_log {E t : ℝ} (hE : 0 ≤ E) (h : Real.log E / 2 ≤ t) :
    Real.sqrt E ≤ Real.exp t := by
  rcases hE.eq_or_lt with h0 | hpos
  · rw [← h0, Real.sqrt_zero]; exact (Real.exp_pos _).le
  · rw [← Real.exp_log (Real.sqrt_pos.2 hpos), Real.log_sqrt hpos.le]
    exact Real.exp_le_exp.2 h

variable (I : StratumInputs 𝔐 μ)

/-- **Lemma 5.5 on `π⁻¹B`, almost surely along the backward orbit** (tex 1808–1810; "Summation
gives the simultaneous assertion for all sufficiently large `l` almost surely", tex 1862):
`RelCocycle.ext_norm_bound` for `Cover.relCocycle` over the class `{(a_{-s})_*ν}` (exterior rates
of the absolute part from `normRates_backwardClass_of_oseledets`, shear tails from
`stepTails_backwardClass` and the moments (2.2) of `BackwardMoments.sysmoment`), then
Borel–Cantelli.  Hypotheses: the setting of Theorem 1.10 and its inputs `hdich, huniq` (Lemma 2.3),
`hlen` (G, systole comparison), `O` (MET); `hgood` (E: `ae_good_of_heights`). -/
theorem ae_relCocycle_ext [𝔐.CoverFacts] (hg : 2 ≤ g) (hκ : ∀ i, 1 ≤ κ i) (x₀ : unitAreaLocus A)
    (hμ : IsAffineInvariantMeasure (abelianPeriodDim g m) A μ)
    (herg : ErgodicSMul SL(2, ℝ) (unitAreaLocus A) μ)
    (hsupp : μ.support = closure (MulAction.orbit SL(2, ℝ) x₀))
    (hdich : BackwardMoments.SupportDichotomy g κ A 𝔐 x₀)
    (huniq : BackwardMoments.AffineUnique g κ A x₀ μ)
    (hlen : ∀ x : unitAreaLocus A, ∀ r ∈ Icc (0 : ℝ) 1,
      Real.exp (-1) * 𝔐.sys (x : X) ≤ 𝔐.sys ((SL2.aSL (-r) • x : unitAreaLocus A) : X))
    (FI : FlatInputs I.G) (O : ∀ b, 2 * b ≤ I.G.V.N - 2 → OseledetsInput I b)
    (ν : Measure (unitAreaLocus A)) [IsProbabilityMeasure ν]
    (hU : ∀ s : ℝ, ν.map (fun y => SL2.uSL s • y) = ν)
    (hsys : ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ j : ℕ,
      ∫⁻ y, 𝔐.sysInv (3 / 2) y ∂(ν.map fun y => SL2.aSL (-(j : ℝ)) • y) ≤ C)
    (hheight : ∀ N ∈ 𝔐.excludedLoci x₀, ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ j : ℕ,
      ∫⁻ y, 𝔐.height hg hκ N y ∂(ν.map fun y => SL2.aSL (-(j : ℝ)) • y) ≤ C)
    (hgood : ∀ᵐ x ∂ν, x ∈ I.G.good) :
    ∀ᵐ x ∂ν, ∀ b ≤ I.G.V.N - 2 + I.G.V.r, ∀ k : ℕ, ∀ᶠ L : ℕ in atTop,
      Real.sqrt (extNormSq b (I.G.relCocycle.M (SL2.aSL (-(L : ℝ))) x)) ≤
        Real.exp (L * (RelCocycle.relRate I.Λ (I.G.V.N - 2) I.G.V.r b + 1 / ((k : ℝ) + 1))) := by
  have : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
  have hdec := ErgodicDecompositionP.hasErgodicDecomposition_upperTriangular (A := A) hg hκ 𝔐
  let F : 𝔐.excludedLoci x₀ → unitAreaLocus A → ℝ≥0∞ := fun a => 𝔐.height hg hκ a.1
  have hF : ∀ a : 𝔐.excludedLoci x₀, IsRegularHeight a.1 (F a) := fun a =>
    𝔐.isRegularHeight_height hg hκ (a.2.imp id And.left)
  choose Cb hCb hH using fun a : 𝔐.excludedLoci x₀ => hheight a.1 a.2
  obtain ⟨C, hC, hCs⟩ := BackwardMoments.sysmoment hg hκ 𝔐 hlen ν hsys ν ENNReal.one_ne_top
    (by rw [one_smul])
  let Λ' : ℕ → ℝ := fun b => if b ≤ I.G.V.N - 2 then I.Λ b else 0
  have hΛ' : ∀ b, 0 ≤ Λ' b := fun b => by
    by_cases hb : b ≤ I.G.V.N - 2
    · simp only [Λ', hb, ↓reduceIte]; exact I.Λ_nonneg hb
    · simp only [Λ', hb, ↓reduceIte, le_refl]
  have hΛΛ' : ∀ b ≤ I.G.V.N - 2, I.Λ b = Λ' b := fun b hb => by simp only [Λ', hb, ↓reduceIte]
  have hnorm := RelCocycle.normRates_congr (Λ := I.Λ) (Λ' := Λ') _ _ hΛΛ'
    (Cover.normRates_backwardClass_of_oseledets I FI hg hκ x₀ hμ herg hsupp hdec hdich huniq F
      hF ⟨∅, Or.inl rfl⟩ O ν hU hgood Cb hCb (fun j a => hH a j))
  have hstep := I.stepTails_backwardClass hg hκ ν ⟨C, hC, hCs⟩
  have h0 : SL2.aSL 0 = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [SL2.aSL, SL2.a]
  have hνν : backwardClass ν ν := ⟨0, le_rfl, by
    have e : (fun x : unitAreaLocus A => SL2.aSL (-0) • x) = id :=
      funext fun x => by rw [neg_zero, h0, one_smul]; rfl
    rw [e, Measure.map_id]⟩
  refine ae_all_iff.2 fun b => ?_
  by_cases hb : b ≤ I.G.V.N - 2 + I.G.V.r
  swap
  · exact Eventually.of_forall fun x h => absurd h hb
  refine (ae_all_iff.2 fun k => ?_).mono fun x hx _ k => hx k
  have hε : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
  obtain ⟨C', c', hc', hbd⟩ := I.G.relCocycle.ext_norm_bound measurable_smul_unitArea
    (backwardClass ν) (fun ρ h => backwardClass_prob measurable_smul_unitArea ν h)
    (fun ρ h s => backwardClass_map measurable_smul_unitArea h (Nat.cast_nonneg s)) Λ' hΛ'
    hnorm hstep hb hε
  filter_upwards [ae_eventually_notMem_of_exp ν hc' fun j => hbd j ν hνν] with x hx
  filter_upwards [hx] with L hL
  simp only [not_lt] at hL
  rw [relRate_congr hΛΛ']
  refine sqrt_le_exp_of_log (extNormSq_nonneg _) ?_
  have := (abs_le.1 hL).2
  nlinarith

/-- **The deterministic assembly of Lemma 5.5 (3) at one lift** (tex 1923–1925): if the exterior
norms of `Cover.relCocycle` along the backward orbit of `x` have the rates `relRate`, and every
degree `b = l - a` (`a ≤ 2` slots of the row pair) has `relRate b + [a = 1] ≤ Γ`, then the
exterior norm of degree `l` of the relative transport `trR(a_{-L}, p)` on all of `V` is
`≤ e^{2(Γ+ε)L}` for all large `L`.  Proof: `trR_mul_frM` (orthonormal frames splitting off the
row pair, `RowSplit`), `extNormSq_le_of_mul_eq`, `sqrt_extNormSq_block_le`. -/
theorem ext_le_of_rates (R : RowSplit I.G) {x : unitAreaLocus A} (hxg : x ∈ I.G.good)
    {p : I.G.Mt} (hp : I.G.pr p = x) {l : ℕ} {Γ : ℝ}
    (hΓ : ∀ b ≤ I.G.V.N - 2 + I.G.V.r, b ≤ l → l - b ≤ 2 →
      RelCocycle.relRate I.Λ (I.G.V.N - 2) I.G.V.r b + (if l - b = 1 then 1 else 0) ≤ Γ)
    (hM : ∀ b ≤ I.G.V.N - 2 + I.G.V.r, ∀ k : ℕ, ∀ᶠ L : ℕ in atTop,
      Real.sqrt (extNormSq b (I.G.relCocycle.M (SL2.aSL (-(L : ℝ))) x)) ≤
        Real.exp (L * (RelCocycle.relRate I.Λ (I.G.V.N - 2) I.G.V.r b + 1 / ((k : ℝ) + 1))))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ L : ℕ in atTop, extNormSq l (I.G.trR (SL2.aSL (-(L : ℝ))) p) ≤
      Real.exp (2 * (Γ + ε) * L) := by
  have hN := two_le_N I.G p
  set d' := I.G.V.N - 2 + I.G.V.r with hd'
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt (half_pos hε)
  set δ : ℝ := 1 / ((k : ℝ) + 1) with hδ
  have hδ0 : 0 < δ := by positivity
  set K : ℝ := ((d' + 2).choose l : ℝ) ^ 2 with hK
  have hall : ∀ᶠ L : ℕ in atTop, ∀ b : Fin (d' + 1),
      Real.sqrt (extNormSq b (I.G.relCocycle.M (SL2.aSL (-(L : ℝ))) x)) ≤
        Real.exp (L * (RelCocycle.relRate I.Λ (I.G.V.N - 2) I.G.V.r b + δ)) :=
    Filter.eventually_all.2 fun b => hM b (by omega) k
  have hKev : ∀ᶠ L : ℕ in atTop, K ^ 2 ≤ Real.exp (2 * (ε - δ) * L) :=
    (Real.tendsto_exp_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop
      (by linarith : (0 : ℝ) < 2 * (ε - δ)))).eventually_ge_atTop _
  filter_upwards [hall, hKev] with L hL hKL
  set B := Real.exp (L * (Γ + δ)) with hB
  have hblock := sqrt_extNormSq_block_le (l := l) (I.G.relCocycle.M (SL2.aSL (-(L : ℝ))) x)
    (t := L) (B := B) (Nat.cast_nonneg L) (Real.exp_pos _).le fun b hbd hbl hb2 => by
      have h1 := hL ⟨b, by omega⟩
      have h2 := hΓ b hbd hbl hb2
      have hw : (if l - b = 1 then Real.exp (L : ℝ) else 1) =
          Real.exp (L * (if l - b = 1 then 1 else 0)) := by
        split_ifs <;> simp
      rw [hw]
      refine (mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le).trans ?_
      rw [← Real.exp_add, hB]
      refine Real.exp_le_exp.2 ?_
      have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg L
      nlinarith
  have hcmp := extNormSq_le_of_mul_eq (l := l) (show d' + 2 = I.G.V.N + I.G.V.r by omega)
    (frM_orth I R _ _) (frM_orth I R _ _) (trR_mul_frM I hxg hp L)
  have hD0 := extNormSq_nonneg (l := l) (extMat (I.G.relCocycle.M (SL2.aSL (-(L : ℝ))) x)
    (0 : Matrix (Fin 2) (Fin d') ℝ) * Matrix.diagonal (rowW d' L))
  have hsq : extNormSq l (extMat (I.G.relCocycle.M (SL2.aSL (-(L : ℝ))) x)
      (0 : Matrix (Fin 2) (Fin d') ℝ) * Matrix.diagonal (rowW d' L)) ≤ (K * B) ^ 2 := by
    rw [← Real.sq_sqrt hD0]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hblock 2
  refine hcmp.trans (hsq.trans ?_)
  rw [mul_pow, hB, ← Real.exp_natCast_mul]
  calc K ^ 2 * Real.exp (((2 : ℕ) : ℝ) * (L * (Γ + δ)))
      ≤ Real.exp (2 * (ε - δ) * L) * Real.exp (((2 : ℕ) : ℝ) * (L * (Γ + δ))) :=
        mul_le_mul_of_nonneg_right hKL (Real.exp_pos _).le
    _ = Real.exp (2 * (Γ + ε) * L) := by
        rw [← Real.exp_add]; congr 1; push_cast; ring

end Ext

/-! ### Part 5: the slope estimate of Proposition 5.3 (iii) (`L57Rest.tail`) -/

section SupNorm

variable {m n : ℕ}

private lemma norm_mulVec_le_entrySum' (X : Matrix (Fin m) (Fin n) ℝ) (w : Fin n → ℝ) :
    ‖X *ᵥ w‖ ≤ entrySum X * ‖w‖ := by
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg (entrySum_nonneg X) (norm_nonneg w))).2
    fun i => ?_
  rw [Real.norm_eq_abs]
  calc |(X *ᵥ w) i| = |∑ j, X i j * w j| := rfl
    _ ≤ ∑ j, |X i j * w j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j, |X i j| * ‖w‖ := Finset.sum_le_sum fun j _ => by
        rw [abs_mul]
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        rw [← Real.norm_eq_abs]
        exact norm_le_pi_norm w j
    _ = (∑ j, |X i j|) * ‖w‖ := (Finset.sum_mul _ _ _).symm
    _ ≤ entrySum X * ‖w‖ := mul_le_mul_of_nonneg_right
        (Finset.single_le_sum (f := fun i => ∑ j, |X i j|)
          (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ i))
        (norm_nonneg w)

private lemma norm_le_sqrt_dot (w : Fin n → ℝ) : ‖w‖ ≤ √(w ⬝ᵥ w) := by
  refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun i => ?_
  rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
  refine Real.sqrt_le_sqrt ?_
  rw [dotProduct, sq]
  exact Finset.single_le_sum (f := fun i => w i * w i) (fun j _ => mul_self_nonneg _)
    (Finset.mem_univ i)

private lemma dot_le_card_mul_norm_sq (w : Fin n → ℝ) : w ⬝ᵥ w ≤ (n : ℝ) * ‖w‖ ^ 2 := by
  rw [dotProduct]
  calc ∑ i, w i * w i ≤ ∑ _i : Fin n, ‖w‖ ^ 2 := Finset.sum_le_sum fun i _ => by
        have h : |w i| ≤ ‖w‖ := by
          rw [← Real.norm_eq_abs]
          exact norm_le_pi_norm w i
        rw [← sq]
        exact sq_le_sq' (abs_le.1 h).1 (abs_le.1 h).2
    _ = (n : ℝ) * ‖w‖ ^ 2 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

private lemma frob_le_entrySum_sq (X : Matrix (Fin m) (Fin n) ℝ) : frob X ≤ entrySum X ^ 2 := by
  unfold frob entrySum
  calc ∑ i, ∑ j, X i j ^ 2 = ∑ i, ∑ j, |X i j| ^ 2 := by simp only [sq_abs]
    _ ≤ ∑ i, (∑ j, |X i j|) ^ 2 :=
        Finset.sum_le_sum fun i _ => Finset.sum_sq_le_sq_sum_of_nonneg fun j _ => abs_nonneg _
    _ ≤ (∑ i, ∑ j, |X i j|) ^ 2 :=
        Finset.sum_sq_le_sq_sum_of_nonneg fun i _ =>
          Finset.sum_nonneg fun j _ => abs_nonneg _

/-- `|X w| ≤ (entry sum of X) |w|` in the Euclidean norms -/
private lemma sqrt_dot_mulVec_le (X : Matrix (Fin m) (Fin n) ℝ) (w : Fin n → ℝ) :
    √((X *ᵥ w) ⬝ᵥ (X *ᵥ w)) ≤ entrySum X * √(w ⬝ᵥ w) := by
  have h := (CD2.mulVec_dot_le_frob X w).trans
    (mul_le_mul_of_nonneg_right (frob_le_entrySum_sq X) (dotProduct_self_nonneg' w))
  calc √((X *ᵥ w) ⬝ᵥ (X *ᵥ w)) ≤ √(entrySum X ^ 2 * (w ⬝ᵥ w)) := Real.sqrt_le_sqrt h
    _ = entrySum X * √(w ⬝ᵥ w) := by
        rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (entrySum_nonneg X)]

end SupNorm

/-- the shear of a backward transport is the sum of the one-step shears along the orbit -/
lemma RelCocycle.C_aSL_neg_nat {Ω : Type*} [MeasurableSpace Ω] [MulAction SL(2, ℝ) Ω] {d r : ℕ}
    (R : RelCocycle Ω d r) (x : Ω) (L : ℕ) :
    R.C (SL2.aSL (-(L : ℝ))) x =
      ∑ l ∈ Finset.range L, R.stepC x l * segProd (R.stepA x) 0 l := by
  induction L with
  | zero =>
    rw [Finset.sum_range_zero, Nat.cast_zero, neg_zero, SL2.aSL_zero]
    exact RelCocycle.C_one R x
  | succ L ih =>
    rw [show L + 1 = L + 1 from rfl, SL2.aSL_neg_nat_add L 1, Nat.cast_one, R.C_mul, ih,
      Finset.sum_range_succ, RelCocycle.segProd_stepA', add_comm]
    rfl

/-- **The tail of the decaying lift** (proof of Proposition 5.3 (iii), deterministic part): if the
terms `C_{L+m} A_{L+m} P v` of the series (5.3) are at most `Q q^m |A_L P v|`, `q < 1`, then the
kernel coordinate after `L` steps of the decaying lift `(P v, κ v)` is at most
`√r Q/(1-q) |A_L P v|`; the kernel coordinate at time `L` is minus the tail of the series. -/
theorem kerCoord_sq_le {d r n : ℕ} (As : ℕ → Matrix (Fin d) (Fin d) ℝ)
    (Cs : ℕ → Matrix (Fin r) (Fin d) ℝ) (P : Matrix (Fin d) (Fin n) ℝ) (L : ℕ) {Q q : ℝ}
    (hQ : 0 ≤ Q) (hq0 : 0 ≤ q) (hq1 : q < 1)
    (h : ∀ (k : ℕ) (v : Fin n → ℝ),
      √((Cs (L + k) *ᵥ (segProd As 0 (L + k) *ᵥ (P *ᵥ v))) ⬝ᵥ
          (Cs (L + k) *ᵥ (segProd As 0 (L + k) *ᵥ (P *ᵥ v)))) ≤
        Q * q ^ k * √((segProd As 0 L *ᵥ (P *ᵥ v)) ⬝ᵥ (segProd As 0 L *ᵥ (P *ᵥ v))))
    (v : Fin n → ℝ) :
    (kerCoord As Cs P L v (kerLift As Cs P *ᵥ v)) ⬝ᵥ (kerCoord As Cs P L v (kerLift As Cs P *ᵥ v))
      ≤ (r : ℝ) * (Q / (1 - q)) ^ 2 *
        ((segProd As 0 L *ᵥ (P *ᵥ v)) ⬝ᵥ (segProd As 0 L *ᵥ (P *ᵥ v))) := by
  set t : (Fin n → ℝ) → ℕ → Fin r → ℝ :=
    fun v l => Cs l *ᵥ (segProd As 0 l *ᵥ (P *ᵥ v)) with ht
  -- a summable bound for the terms, linear in `‖v‖`
  set E : ℝ := √(frob (segProd As 0 L * P)) * √(n : ℝ) with hE
  have hE0 : 0 ≤ E := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hAL : ∀ v : Fin n → ℝ,
      √((segProd As 0 L *ᵥ (P *ᵥ v)) ⬝ᵥ (segProd As 0 L *ᵥ (P *ᵥ v))) ≤ E * ‖v‖ := by
    intro v
    have h1 := CD2.mulVec_dot_le_frob (segProd As 0 L * P) v
    rw [← Matrix.mulVec_mulVec] at h1
    calc √((segProd As 0 L *ᵥ (P *ᵥ v)) ⬝ᵥ (segProd As 0 L *ᵥ (P *ᵥ v)))
        ≤ √(frob (segProd As 0 L * P) * (v ⬝ᵥ v)) := Real.sqrt_le_sqrt h1
      _ = √(frob (segProd As 0 L * P)) * √(v ⬝ᵥ v) := Real.sqrt_mul (frob_nonneg _) _
      _ ≤ √(frob (segProd As 0 L * P)) * (√(n : ℝ) * ‖v‖) := by
          refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
          rw [← Real.sqrt_sq (norm_nonneg v), ← Real.sqrt_mul (Nat.cast_nonneg n)]
          exact Real.sqrt_le_sqrt (dot_le_card_mul_norm_sq v)
      _ = E * ‖v‖ := by rw [hE]; ring
  obtain ⟨b, hbdef⟩ : ∃ b : ℕ → ℝ, b = fun l =>
      if l < L then entrySum (Cs l) * entrySum (segProd As 0 l) * entrySum P
      else Q * q ^ (l - L) * E := ⟨_, rfl⟩
  have hb : Summable b := by
    refine (summable_nat_add_iff L).1 ?_
    have e : (fun l : ℕ => b (l + L)) = fun l : ℕ => Q * E * q ^ l := by
      funext l
      have hlt : ¬ l + L < L := by omega
      simp only [hbdef, hlt, ↓reduceIte, Nat.add_sub_cancel]
      ring
    rw [e]
    exact (summable_geometric_of_lt_one hq0 hq1).mul_left _
  have hterm : ∀ (l : ℕ) (v : Fin n → ℝ), ‖t v l‖ ≤ b l * ‖v‖ := by
    intro l v
    by_cases hl : l < L
    · simp only [hbdef, hl, ↓reduceIte, ht]
      calc ‖Cs l *ᵥ (segProd As 0 l *ᵥ (P *ᵥ v))‖
          ≤ entrySum (Cs l) * ‖segProd As 0 l *ᵥ (P *ᵥ v)‖ := norm_mulVec_le_entrySum' _ _
        _ ≤ entrySum (Cs l) * (entrySum (segProd As 0 l) * (entrySum P * ‖v‖)) :=
            mul_le_mul_of_nonneg_left
              ((norm_mulVec_le_entrySum' _ _).trans
                (mul_le_mul_of_nonneg_left (norm_mulVec_le_entrySum' _ _) (entrySum_nonneg _)))
              (entrySum_nonneg _)
        _ = entrySum (Cs l) * entrySum (segProd As 0 l) * entrySum P * ‖v‖ := by ring
    · simp only [hbdef, hl, ↓reduceIte, ht]
      obtain ⟨k, rfl⟩ : ∃ k, l = L + k := ⟨l - L, by omega⟩
      rw [Nat.add_sub_cancel_left]
      calc ‖Cs (L + k) *ᵥ (segProd As 0 (L + k) *ᵥ (P *ᵥ v))‖
          ≤ √((Cs (L + k) *ᵥ (segProd As 0 (L + k) *ᵥ (P *ᵥ v))) ⬝ᵥ
              (Cs (L + k) *ᵥ (segProd As 0 (L + k) *ᵥ (P *ᵥ v)))) := norm_le_sqrt_dot _
        _ ≤ Q * q ^ k * √((segProd As 0 L *ᵥ (P *ᵥ v)) ⬝ᵥ (segProd As 0 L *ᵥ (P *ᵥ v))) :=
            h k v
        _ ≤ Q * q ^ k * (E * ‖v‖) :=
            mul_le_mul_of_nonneg_left (hAL v) (mul_nonneg hQ (pow_nonneg hq0 _))
        _ = Q * q ^ k * E * ‖v‖ := by ring
  have hs := hasSum_kerLift As Cs P hb hterm v
  -- the kernel coordinate at time `L` is minus the tail of the series
  have e1 : kerCoord As Cs P L v (kerLift As Cs P *ᵥ v) = -∑' k, t v (k + L) := by
    have h1 : ∑ l ∈ Finset.range L, t v l + ∑' k, t v (k + L) = -(kerLift As Cs P *ᵥ v) := by
      rw [hs.summable.sum_add_tsum_nat_add, hs.tsum_eq]
    simp only [kerCoord]
    rw [eq_neg_iff_add_eq_zero, add_assoc, h1, add_neg_cancel]
  set Ev := √((segProd As 0 L *ᵥ (P *ᵥ v)) ⬝ᵥ (segProd As 0 L *ᵥ (P *ᵥ v))) with hEv
  have hg : HasSum (fun k : ℕ => Q * Ev * q ^ k) (Q * Ev * (1 - q)⁻¹) :=
    (hasSum_geometric_of_lt_one hq0 hq1).mul_left _
  have hnorm : ‖kerCoord As Cs P L v (kerLift As Cs P *ᵥ v)‖ ≤ Q * Ev * (1 - q)⁻¹ := by
    rw [e1, norm_neg]
    refine tsum_of_norm_bounded hg fun k => ?_
    refine (norm_le_sqrt_dot _).trans ?_
    rw [add_comm k L]
    calc _ ≤ Q * q ^ k * Ev := h k v
      _ = Q * Ev * q ^ k := by ring
  have hq' : 0 < 1 - q := by linarith
  have hEv0 : 0 ≤ Ev := Real.sqrt_nonneg _
  have hn0 : 0 ≤ ‖kerCoord As Cs P L v (kerLift As Cs P *ᵥ v)‖ := norm_nonneg _
  calc _ ≤ (r : ℝ) * ‖kerCoord As Cs P L v (kerLift As Cs P *ᵥ v)‖ ^ 2 :=
        dot_le_card_mul_norm_sq _
    _ ≤ (r : ℝ) * (Q * Ev * (1 - q)⁻¹) ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hn0 hnorm 2) (Nat.cast_nonneg r)
    _ = (r : ℝ) * (Q / (1 - q)) ^ 2 * Ev ^ 2 := by rw [div_eq_mul_inv]; ring
    _ = _ := by rw [hEv, Real.sq_sqrt (dotProduct_self_nonneg' _)]

/-- **The slope of a frame is controlled by the ratio of its kernel and absolute parts**: for
`S = Z (XᵀX)⁻¹ Xᵀ` (`Cover.slopeM`), if `|Z u|² ≤ K |X u|²` for all `u`, then `‖S‖²_F ≤ n K`
(each column of `S` is `Z c` with `X c` the orthogonal projection of a unit vector). -/
theorem frob_slope_le {n r i : ℕ} (X : Matrix (Fin n) (Fin i) ℝ) (Z : Matrix (Fin r) (Fin i) ℝ)
    {K : ℝ} (hK : 0 ≤ K) (h : ∀ u, (Z *ᵥ u) ⬝ᵥ (Z *ᵥ u) ≤ K * ((X *ᵥ u) ⬝ᵥ (X *ᵥ u))) :
    frob (Z * (X.transpose * X)⁻¹ * X.transpose) ≤ n * K := by
  rcases (gramDet_nonneg X).eq_or_lt with h0 | hpos
  · have hinv : (X.transpose * X)⁻¹ = 0 := Matrix.nonsing_inv_apply_not_isUnit _
      (by rw [isUnit_iff_ne_zero, ← gramDet]; exact fun h' => h' h0.symm)
    rw [hinv, Matrix.mul_zero, Matrix.zero_mul]
    simp only [frob, Matrix.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, Finset.sum_const_zero]
    positivity
  set S := Z * (X.transpose * X)⁻¹ * X.transpose
  have hcol : ∀ j : Fin n, ∑ k, S k j ^ 2 ≤ K := by
    intro j
    set e : Fin n → ℝ := Pi.single j 1
    set c := Cor59Alg.coef X e
    have hS : S *ᵥ e = Z *ᵥ c := by
      simp only [S, c, Cor59Alg.coef, Matrix.mulVec_mulVec, Matrix.mul_assoc]
    have hres := Cor59Alg.res_orth hpos e
    have hsplit : e = X *ᵥ c + Cor59Alg.res X e := by
      simp only [Cor59Alg.res, c]; abel
    have horth : (X *ᵥ c) ⬝ᵥ Cor59Alg.res X e = 0 := by
      rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hres,
        zero_dotProduct]
    have hXc : (X *ᵥ c) ⬝ᵥ (X *ᵥ c) ≤ 1 := by
      have he : e ⬝ᵥ e = 1 := by simp [e]
      have h2 : e ⬝ᵥ e = (X *ᵥ c) ⬝ᵥ (X *ᵥ c) + Cor59Alg.res X e ⬝ᵥ Cor59Alg.res X e := by
        conv_lhs => rw [hsplit]
        rw [add_dotProduct, dotProduct_add, dotProduct_add, horth,
          dotProduct_comm (Cor59Alg.res X e), horth]
        ring
      have := dotProduct_self_nonneg' (Cor59Alg.res X e)
      linarith
    have hcj : ∑ k, S k j ^ 2 = (S *ᵥ e) ⬝ᵥ (S *ᵥ e) := by
      simp only [e, Matrix.mulVec_single_one, dotProduct, Matrix.col_apply, sq]
    rw [hcj, hS]
    calc (Z *ᵥ c) ⬝ᵥ (Z *ᵥ c) ≤ K * ((X *ᵥ c) ⬝ᵥ (X *ᵥ c)) := h c
      _ ≤ K * 1 := mul_le_mul_of_nonneg_left hXc hK
      _ = K := mul_one K
  calc frob S = ∑ j, ∑ k, S k j ^ 2 := by rw [frob, Finset.sum_comm]
    _ ≤ ∑ _j : Fin n, K := Finset.sum_le_sum fun j _ => hcol j
    _ = n * K := by simp

section Slope

variable (I : StratumInputs 𝔐 μ)

/-- `transport_harmonic` in the parametrization `hvL` -/
lemma hvL_transport (h : SL(2, ℝ)) {x : unitAreaLocus A} (hx : x ∈ I.G.good)
    (α : Fin (I.G.V.N - 2) → ℝ) (z : Fin I.G.V.r → ℝ) :
    hvL (I.G.sec x) (Fin.append α z) = I.G.ρ (I.G.deckElt h x)
      (hvL (I.G.sec (h • x)) (Fin.append (I.G.balCocycle h x *ᵥ α) (I.G.shearB h x *ᵥ α + z))) := by
  rw [hvL_append, hvL_append, add_comm (I.G.shearB h x *ᵥ α) z,
    ← I.G.transport_harmonic h hx α z, ← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one,
    FunLike.coe_one_eq_id, id_eq]

lemma absPart_mulVec {i : ℕ} (E : Matrix (Fin (I.G.V.N + I.G.V.r)) (Fin i) ℝ) (u : Fin i → ℝ) :
    I.G.absPart E *ᵥ u = fun j => (E *ᵥ u) (Fin.castAdd I.G.V.r j) := by
  ext j; simp [Cover.absPart, Matrix.mulVec, dotProduct]

lemma absBlock_mulVec {i : ℕ} (E : Matrix (Fin (I.G.V.N + I.G.V.r)) (Fin i) ℝ) (q : I.G.Mt)
    (u : Fin i → ℝ) :
    (I.G.hL q * I.G.absPart E) *ᵥ u = fun j => (I.G.hLr q *ᵥ (E *ᵥ u)) (Fin.castAdd I.G.V.r j) := by
  have hE : E *ᵥ u = Fin.append (I.G.absPart E *ᵥ u)
      (fun j => (E *ᵥ u) (Fin.natAdd I.G.V.N j)) := by
    rw [absPart_mulVec]; exact Fin.append_castAdd_natAdd.symm
  rw [hE, Cover.hLr_mulVec, ← Matrix.mulVec_mulVec]
  ext j
  rw [Fin.append_left]

lemma kerBlock_mulVec {i : ℕ} (E : Matrix (Fin (I.G.V.N + I.G.V.r)) (Fin i) ℝ) (q : I.G.Mt)
    (u : Fin i → ℝ) :
    (I.G.hLr q * E).submatrix (Fin.natAdd I.G.V.N) id *ᵥ u =
      fun j => (I.G.hLr q *ᵥ (E *ᵥ u)) (Fin.natAdd I.G.V.N j) := by
  ext j
  rw [Matrix.mulVec_mulVec]
  simp [Matrix.mulVec, dotProduct]

variable (FI : FlatInputs I.G)
  (Fl : ∀ k, k ≤ I.G.V.N - 2 → Cover.FlatBundle FI 0 → Cover.FlatBundle.bSub FI k)

/-- **The lifted plane `Ê_i` at time `L` in the relative harmonic coordinates of `a_{-L} p`**
(the deterministic part of the proof of Proposition 5.3 (iii), tex 1738–1745): its absolute part
is the transport `A(a_{-L}, x) P` of the canonical frame (read in the Hodge-orthonormal frame
`Ψ_B` at `s(a_{-L}x)` and the deck matrix), and its kernel part is the kernel coordinate after `L`
steps of the decaying lift `(P v, κ_x v)` (the shear `C(a_{-L}, x)` is the sum of the one-step
shears, `C_aSL_neg_nat`). -/
theorem hLr_EA {x : unitAreaLocus A} (hx : x ∈ I.G.good) {p : I.G.Mt} (hp : I.G.pr p = x)
    (i L : ℕ) (u : Fin i → ℝ) :
    I.G.hLr (SL2.aSL (-(L : ℝ)) • p) *ᵥ (I.EA FI Fl i p *ᵥ u) =
      Fin.append (I.G.hL (SL2.aSL (-(L : ℝ)) • p) *ᵥ
          (I.G.ρabs (I.G.repElt p * I.G.deckElt (SL2.aSL (-(L : ℝ))) x) *ᵥ
            (I.G.bframe (I.G.sec (SL2.aSL (-(L : ℝ)) • x)) *ᵥ
              (I.G.balCocycle (SL2.aSL (-(L : ℝ))) x *ᵥ (I.canonFrames FI Fl i x *ᵥ u)))))
        (kerCoord (I.G.relCocycle.stepA x) (I.G.relCocycle.stepC x) (I.canonFrames FI Fl i x) L u
          (I.G.relCocycle.lift x (I.canonFrames FI Fl i x) *ᵥ u)) := by
  subst hp
  set h := SL2.aSL (-(L : ℝ)) with hh
  have hrep : I.G.repElt p • I.G.sec (I.G.pr p) = p := I.G.repElt_spec hx
  have hq' : (I.G.repElt p * I.G.deckElt h (I.G.pr p)) • I.G.sec (h • I.G.pr p) = h • p := by
    rw [mul_smul, I.G.deckElt_spec h hx, I.G.deck_comm, hrep]
  set P := I.canonFrames FI Fl i (I.G.pr p)
  set κ' := I.G.relCocycle.lift (I.G.pr p) P
  have hharm : I.harmVec (I.G.pr p) (P *ᵥ u) (κ' *ᵥ u) =
      hvL (I.G.sec (I.G.pr p)) (Fin.append (P *ᵥ u) (κ' *ᵥ u)) := by
    rw [hvL_append]; rfl
  rw [StratumInputs.EA, ← Matrix.mulVec_mulVec, I.acM_mulVec, I.ptLift_mulVec, hharm,
    hvL_transport I h hx, ← mul_apply_eq_comp, ← map_mul]
  have e := hLr_acoord_ρ_hvL I (I.G.repElt p * I.G.deckElt h (I.G.pr p)) (I.G.sec (h • I.G.pr p))
    (I.G.balCocycle h (I.G.pr p) *ᵥ (P *ᵥ u)) (I.G.shearB h (I.G.pr p) *ᵥ (P *ᵥ u) + κ' *ᵥ u)
  rw [hq'] at e
  change I.G.hLr (h • p) *ᵥ I.acL _ = _
  rw [e]
  congr 1
  rw [kerCoord, ← Cover.relCocycle_C, RelCocycle.C_aSL_neg_nat, Matrix.sum_mulVec, add_comm]
  congr 1
  refine Finset.sum_congr rfl fun l _ => ?_
  simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]

/-- **The slope of `Ê_i` at time `L` is controlled by the decaying lift** (proof of
Proposition 5.3 (iii)): if the kernel coordinate after `L` steps is at most `√K` times the
transported absolute vector, the Frobenius norm of the slope of the transported plane in the
relative harmonic coordinates of `a_{-L} p` is at most `N K` (`frob_slope_le`, the absolute part
being read in Hodge-orthonormal coordinates). -/
theorem frob_slopeM_le {x : unitAreaLocus A} (hx : x ∈ I.G.good) {p : I.G.Mt}
    (hp : I.G.pr p = x) (i L : ℕ) {K : ℝ} (hK : 0 ≤ K)
    (hker : ∀ u : Fin i → ℝ,
      (kerCoord (I.G.relCocycle.stepA x) (I.G.relCocycle.stepC x) (I.canonFrames FI Fl i x) L u
          (I.G.relCocycle.lift x (I.canonFrames FI Fl i x) *ᵥ u)) ⬝ᵥ
        (kerCoord (I.G.relCocycle.stepA x) (I.G.relCocycle.stepC x) (I.canonFrames FI Fl i x) L u
          (I.G.relCocycle.lift x (I.canonFrames FI Fl i x) *ᵥ u)) ≤
      K * ((I.G.balCocycle (SL2.aSL (-(L : ℝ))) x *ᵥ (I.canonFrames FI Fl i x *ᵥ u)) ⬝ᵥ
        (I.G.balCocycle (SL2.aSL (-(L : ℝ))) x *ᵥ (I.canonFrames FI Fl i x *ᵥ u)))) :
    frob (I.G.slopeM (I.EA FI Fl i p) (SL2.aSL (-(L : ℝ)) • p)) ≤ I.G.V.N * K := by
  refine frob_slope_le _ _ hK fun u => ?_
  rw [absBlock_mulVec, kerBlock_mulVec, hLr_EA I FI Fl hx hp i L u]
  simp only [Fin.append_left, Fin.append_right]
  have hrep : I.G.repElt p • I.G.sec x = p := by subst hp; exact I.G.repElt_spec hx
  have hq' : (I.G.repElt p * I.G.deckElt (SL2.aSL (-(L : ℝ))) x) •
      I.G.sec (SL2.aSL (-(L : ℝ)) • x) = SL2.aSL (-(L : ℝ)) • p := by
    rw [mul_smul, I.G.deckElt_spec _ hx, I.G.deck_comm, hrep]
  rw [← hq', hodge_deck_dot, hL_bframe_dot]
  exact hker u

end Slope

section TailGood

open Cover.FlatBundle

variable (I : StratumInputs 𝔐 μ) (FI : FlatInputs I.G)
  (Fl : ∀ k, k ≤ I.G.V.N - 2 → Cover.FlatBundle FI 0 → Cover.FlatBundle.bSub FI k)

/-- the transported canonical frame on `M` has the norms of the transported frame on `M̃/Γ` -/
lemma dot_balCocycle_canon {i : ℕ} (hi : i ≤ I.G.V.N - 2) {x : unitAreaLocus A}
    (hx : x ∈ I.G.good) (l : ℕ) (v : Fin i → ℝ) :
    (I.G.balCocycle (SL2.aSL (-(l : ℝ))) x *ᵥ (I.canonFrames FI Fl i x *ᵥ v)) ⬝ᵥ
        (I.G.balCocycle (SL2.aSL (-(l : ℝ))) x *ᵥ (I.canonFrames FI Fl i x *ᵥ v)) =
      ((Abw FI l (τB FI x) * frS FI i (Fl i hi (τB FI x)).1) *ᵥ v) ⬝ᵥ
        ((Abw FI l (τB FI x) * frS FI i (Fl i hi (τB FI x)).1) *ᵥ v) := by
  have hc : I.canonFrames FI Fl i x = relFrame FI i (Fl i hi) x := by
    simp only [StratumInputs.canonFrames, hi, ↓reduceDIte]
  rw [hc, Matrix.mulVec_mulVec, balCocycle_mul_relFrame FI i _ hx, ← Matrix.mulVec_mulVec,
    dot_transpose_mulVec_of_orth (orthB_mul_transpose FI _)]
  rfl

/-- **The decaying lift is controlled outside the bad events** (proof of Proposition 5.3 (iii),
tex 1738–1751): if the one-step shears satisfy `log(1 + |C_{L+k}|) ≤ ξ' L + β k` and the
transported plane contracts, `|A_{L+k} P v|² ≤ e^{2ξ'L + 2kκ} |A_L P v|²` (`κ = -λ_i + η`), with
`β + κ < 0`, then at every lift `p` of `x` the slope of `Ê_i` at time `L` has
`‖S‖²_F ≤ N r (e^{2ξ'L}/(1-q))²`, `q = e^{β+κ}` (`kerCoord_sq_le`, `frob_slopeM_le`). -/
theorem frob_le_of_good [IsProbabilityMeasure μ] {i : ℕ} (hi : i ≤ I.G.V.N - 2)
    {x : unitAreaLocus A} (hx : x ∈ I.G.good) (L : ℕ) {ξ' β κ : ℝ}
    (hβκ : β + κ < 0)
    (hsh : ∀ k : ℕ, Real.log (1 + entrySum (I.G.relCocycle.stepC x (L + k))) ≤ ξ' * L + β * k)
    (hA : ∀ (k : ℕ) (v : Fin i → ℝ),
      ((Abw FI (L + k) (τB FI x) * frS FI i (Fl i hi (τB FI x)).1) *ᵥ v) ⬝ᵥ
          ((Abw FI (L + k) (τB FI x) * frS FI i (Fl i hi (τB FI x)).1) *ᵥ v) ≤
        Real.exp (2 * (ξ' * L) + 2 * (k * κ)) *
          (((Abw FI L (τB FI x) * frS FI i (Fl i hi (τB FI x)).1) *ᵥ v) ⬝ᵥ
            ((Abw FI L (τB FI x) * frS FI i (Fl i hi (τB FI x)).1) *ᵥ v)))
    {p : I.G.Mt} (hp : I.G.pr p = x) :
    frob (I.G.slopeM (I.EA FI Fl i p) (SL2.aSL (-(L : ℝ)) • p)) ≤
      I.G.V.N * (I.G.V.r * (Real.exp (2 * (ξ' * L)) / (1 - Real.exp (β + κ))) ^ 2) := by
  set q := Real.exp (β + κ) with hq
  have hq1 : q < 1 := Real.exp_lt_one_iff.2 hβκ
  have hseg : ∀ l, segProd (I.G.relCocycle.stepA x) 0 l = I.G.balCocycle (SL2.aSL (-(l : ℝ))) x :=
    fun l => by rw [RelCocycle.segProd_stepA', Cover.relCocycle_A]
  refine frob_slopeM_le I FI Fl hx hp i L (by positivity) fun u => ?_
  have h := kerCoord_sq_le (I.G.relCocycle.stepA x) (I.G.relCocycle.stepC x)
    (I.canonFrames FI Fl i x) L (Q := Real.exp (2 * (ξ' * L))) (q := q) (Real.exp_pos _).le
    (Real.exp_pos _).le hq1 (fun k v => ?_) u
  · rw [hseg] at h
    exact h
  -- one term of the series
  set w := segProd (I.G.relCocycle.stepA x) 0 (L + k) *ᵥ (I.canonFrames FI Fl i x *ᵥ v)
  have h1 := sqrt_dot_mulVec_le (I.G.relCocycle.stepC x (L + k)) w
  have h2 : entrySum (I.G.relCocycle.stepC x (L + k)) ≤ Real.exp (ξ' * L + β * k) := by
    have h3 := Real.exp_le_exp.2 (hsh k)
    rw [Real.exp_log (by linarith [entrySum_nonneg (I.G.relCocycle.stepC x (L + k))])] at h3
    linarith
  have h4 : w ⬝ᵥ w ≤ Real.exp (2 * (ξ' * L) + 2 * (k * κ)) *
      ((segProd (I.G.relCocycle.stepA x) 0 L *ᵥ (I.canonFrames FI Fl i x *ᵥ v)) ⬝ᵥ
        (segProd (I.G.relCocycle.stepA x) 0 L *ᵥ (I.canonFrames FI Fl i x *ᵥ v))) := by
    simp only [w, hseg]
    rw [dot_balCocycle_canon I FI Fl hi hx, dot_balCocycle_canon I FI Fl hi hx]
    exact hA k v
  have h5 : √(w ⬝ᵥ w) ≤ Real.exp (ξ' * L + k * κ) *
      √((segProd (I.G.relCocycle.stepA x) 0 L *ᵥ (I.canonFrames FI Fl i x *ᵥ v)) ⬝ᵥ
        (segProd (I.G.relCocycle.stepA x) 0 L *ᵥ (I.canonFrames FI Fl i x *ᵥ v))) := by
    have e : Real.exp (2 * (ξ' * L) + 2 * (k * κ)) = Real.exp (ξ' * L + k * κ) ^ 2 := by
      rw [← Real.exp_natCast_mul]; congr 1; push_cast; ring
    rw [e] at h4
    calc √(w ⬝ᵥ w) ≤ √(Real.exp (ξ' * L + k * κ) ^ 2 * ((segProd (I.G.relCocycle.stepA x) 0 L *ᵥ
          (I.canonFrames FI Fl i x *ᵥ v)) ⬝ᵥ (segProd (I.G.relCocycle.stepA x) 0 L *ᵥ
          (I.canonFrames FI Fl i x *ᵥ v)))) := Real.sqrt_le_sqrt h4
      _ = _ := by rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (Real.exp_pos _).le]
  calc _ ≤ entrySum (I.G.relCocycle.stepC x (L + k)) * √(w ⬝ᵥ w) := h1
    _ ≤ Real.exp (ξ' * L + β * k) * (Real.exp (ξ' * L + k * κ) *
          √((segProd (I.G.relCocycle.stepA x) 0 L *ᵥ (I.canonFrames FI Fl i x *ᵥ v)) ⬝ᵥ
            (segProd (I.G.relCocycle.stepA x) 0 L *ᵥ (I.canonFrames FI Fl i x *ᵥ v)))) :=
        mul_le_mul h2 h5 (Real.sqrt_nonneg _) (Real.exp_pos _).le
    _ = _ := by
        rw [hq, ← Real.exp_natCast_mul, ← mul_assoc, ← Real.exp_add, ← Real.exp_add]
        congr 2
        ring

end TailGood

section TailProb

open Cover.FlatBundle

private lemma tsum_ofReal_geom {a r : ℝ} (ha : 0 ≤ a) (hr0 : 0 ≤ r) (hr1 : r < 1) :
    ∑' k : ℕ, ENNReal.ofReal (a * r ^ k) = ENNReal.ofReal (a / (1 - r)) := by
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity)
    ((summable_geometric_of_lt_one hr0 hr1).mul_left a), tsum_mul_left,
    tsum_geometric_of_lt_one hr0 hr1, div_eq_mul_inv]

private lemma two_terms {A₁ A₂ x₁ x₂ y d₁ d₂ k : ℝ} (hA₁ : 0 ≤ A₁) (hA₂ : 0 ≤ A₂)
    (hd₁ : 0 < d₁) (hd₂ : 0 < d₂) (h₁ : x₁ ≤ y) (h₂ : x₂ ≤ k * y) :
    A₁ * x₁ / d₁ + A₂ * x₂ / d₂ ≤ (A₁ / d₁ + A₂ * k / d₂) * y := by
  have e1 : A₁ * x₁ / d₁ ≤ A₁ / d₁ * y := by
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h₁ hA₁) hd₁.le
  have e2 : A₂ * x₂ / d₂ ≤ A₂ * k / d₂ * y := by
    rw [div_mul_eq_mul_div, mul_assoc]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h₂ hA₂) hd₂.le
  rw [add_mul]
  exact add_le_add e1 e2

variable (I : StratumInputs 𝔐 μ) (FI : FlatInputs I.G)
  (Fl : ∀ k, k ≤ I.G.V.N - 2 → Cover.FlatBundle FI 0 → Cover.FlatBundle.bSub FI k)

/-- **`L57Rest.tail`: the slope estimate of Proposition 5.3 (iii) on the stratum** (tex
1746–1751: "The entire lift has norm at most `C_ξ e^{ξL}` outside mass `O_ξ(e^{-c_ξ L})`, for any
`ξ > 0`: cut the sum after `⌊ξL/3⌋` terms, bounding each earlier shear and absolute prefix by
`e^{ξL/3}` by the shear tails and Hodge distortion, respectively").  For the canonical flag of
`ν` and `1 ≤ i ≤ n`, the slope of the lifted plane `Ê_i`, transported to `a_{-L} p` and read in
the relative harmonic coordinates there, has squared Frobenius norm `≤ C e^{ξL}` at every lift
`p` of `x`, outside `ν`-mass `C' e^{-cL}`.

Proof.  The kernel coordinate of `Ê_i` at time `L` is minus the tail `∑_{k≥0} C_{L+k} A_{L+k} P v`
of the series (5.3) (`hLr_EA`, `kerCoord_sq_le`), and the slope is bounded by the ratio of the
kernel and absolute parts (`frob_slopeM_le`).  Outside the bad events
* (shear tails) `log(1 + |C_{L+k}|) > ξL/4 + λk/4` (Lemma 5.2: `stepTails_backwardClass` for
  `(a_{-(L+k)})_* ν`), summed over `k ≥ 0`;
* (contraction tails) `|A_{L+k} P v|² > e^{2k(-λ_i + λ_i/4)} |A_L P v|²` for `k ≥ δL`
  (Proposition 5.3 (ii) at the intermediate point `a_{-L} x` for the pushed plane, uniformly in
  `L`: `StratumCor59.tail_G`), summed over `k ≥ δL`;
the terms with `k < δL` are bounded by the Hodge distortion (`Abw_bwd`), and every term is at
most `e^{ξL/2} q^k |A_L P v|`, `q = e^{-λ_i/2}`.  The exceptional mass is `O(e^{-cL})`.

Hypotheses: the setting of Theorem 1.10 (D/E: `hg, hκ, x₀, hμ, herg, hsupp, ν, hU, hsys, hheight`),
`hdich, huniq` (Lemma 2.3), `hlen` (G: systole comparison, for (2.2)), `O` (MET), `hgood` (E:
`ae_good_of_heights`), `hFl` (D: `Fl` is the canonical flag of `ν`). -/
theorem tail_holds [𝔐.CoverFacts] (hg : 2 ≤ g) (hκ : ∀ i, 1 ≤ κ i) (x₀ : unitAreaLocus A)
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
    ∀ i ≤ (I.G.V.N - 2) / 2, ∀ ξ : ℝ, 0 < ξ → ∃ C C' c : ℝ, 0 ≤ C' ∧ 0 < c ∧
      ∀ L : ℕ, ν {x | ∃ p : I.G.Mt, I.G.pr p = x ∧ C * Real.exp (ξ * L) <
        frob (I.G.slopeM (I.EA FI Fl i p) (SL2.aSL (-(L : ℝ)) • p))} ≤
          ENNReal.ofReal (C' * Real.exp (-(c * L))) := by
  intro i hi ξ hξ
  have : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
  rcases Nat.eq_zero_or_pos i with rfl | hi0
  · -- `Ê_0 = 0`: the slope vanishes
    refine ⟨0, 0, 1, le_rfl, one_pos, fun L => ?_⟩
    have hempty : {x | ∃ p : I.G.Mt, I.G.pr p = x ∧ 0 * Real.exp (ξ * L) <
        frob (I.G.slopeM (I.EA FI Fl 0 p) (SL2.aSL (-(L : ℝ)) • p))} = ∅ := by
      refine Set.eq_empty_iff_forall_notMem.2 fun x ⟨p, _, hlt⟩ => ?_
      have h0 : I.G.slopeM (I.EA FI Fl 0 p) (SL2.aSL (-(L : ℝ)) • p) = 0 := by
        ext a b; simp [Cover.slopeM, Matrix.mul_apply]
      rw [h0, zero_mul] at hlt
      simp [frob] at hlt
    rw [hempty, measure_empty]
    exact zero_le
  have hi' : i ≤ I.G.V.N - 2 := hi.trans (Nat.div_le_self _ _)
  set lam := I.Λ i - I.Λ (i - 1) with hlamdef
  have hlam : 0 < lam := by
    have := Λ_lt_succ I (l := i - 1) (by omega)
    rw [Nat.sub_add_cancel hi0] at this
    linarith
  -- the setting of Lemma 4.2 and Lemma 5.2 for `ν`
  have hdec := ErgodicDecompositionP.hasErgodicDecomposition_upperTriangular (A := A) hg hκ 𝔐
  let F : 𝔐.excludedLoci x₀ → unitAreaLocus A → ℝ≥0∞ := fun a => 𝔐.height hg hκ a.1
  have hF : ∀ a : 𝔐.excludedLoci x₀, IsRegularHeight a.1 (F a) := fun a =>
    𝔐.isRegularHeight_height hg hκ (a.2.imp id And.left)
  choose Cb hCb hH using fun a : 𝔐.excludedLoci x₀ => hheight a.1 a.2
  obtain ⟨hFm, hπ, hFU, -, -, -⟩ := hFl
  obtain ⟨hρp, hρU, hρH⟩ := tauLift_props FI F (fun a => (hF a).lsc.measurable) Cb ν hU hgood
    (fun s a => hH a s)
  set η := lam / 4 with hη
  obtain ⟨C₂, c₂, hc₂, hT⟩ := tail_G I FI hg hκ x₀ hμ herg hsupp hdec hdich huniq F hF
    ⟨∅, Or.inl rfl⟩ O Cb hCb (ν.map (τB FI)) hρU hρH hi0 hi' (hFm i hi') (hπ i hi') (hFU i hi')
    (ε := η) (by positivity)
  obtain ⟨Cs, hCs, hCss⟩ := BackwardMoments.sysmoment hg hκ 𝔐 hlen ν hsys ν ENNReal.one_ne_top
    (by rw [one_smul])
  obtain ⟨C₁, c₁, hc₁, hS⟩ := I.stepTails_backwardClass hg hκ ν ⟨Cs, hCs, hCss⟩
  -- constants
  set ξ' := ξ / 4 with hξ'
  set κ' := I.Λ (i - 1) - I.Λ i + η with hκ'
  have hlam' : I.Λ (i - 1) - I.Λ i = -lam := by rw [hlamdef]; ring
  have hβκ : η + κ' < 0 := by rw [hκ', hlam', hη]; linarith
  set q := Real.exp (η + κ') with hq
  set K0 : ℝ := (81 : ℝ) ^ (I.G.V.N - 2) with hK0
  have hK0pos : 0 < K0 := by positivity
  have hlogK0 : 0 ≤ Real.log K0 := Real.log_nonneg (one_le_pow₀ (by norm_num))
  set a0 := Real.log K0 + 2 * lam + 1 with ha0
  have ha0pos : 0 < a0 := by linarith
  set δ := 2 * ξ' / a0 with hδ
  have hδpos : 0 < δ := by positivity
  set C₁' := max C₁ 0
  set C₂' := max C₂ 0
  have hr1 : Real.exp (-(c₁ * η)) < 1 := Real.exp_lt_one_iff.2 (by
    have : 0 < c₁ * η := mul_pos hc₁ (by positivity)
    linarith)
  have hr2 : Real.exp (-c₂) < 1 := Real.exp_lt_one_iff.2 (by linarith)
  refine ⟨I.G.V.N * (I.G.V.r * (1 / (1 - q)) ^ 2),
    C₁' / (1 - Real.exp (-(c₁ * η))) + C₂' * Real.exp c₂ / (1 - Real.exp (-c₂)),
    min (c₁ * ξ') (c₂ * δ), ?_, lt_min (mul_pos hc₁ (by positivity)) (mul_pos hc₂ hδpos),
    fun L => ?_⟩
  · have h1 : 0 < 1 - Real.exp (-(c₁ * η)) := by linarith
    have h2 : 0 < 1 - Real.exp (-c₂) := by linarith
    positivity
  set M := ⌊δ * L⌋₊ with hM
  set Sh : ℕ → Set (unitAreaLocus A) := fun k =>
    {x | ξ' * L + η * k < Real.log (1 + entrySum (I.G.relCocycle.stepC x (L + k)))} with hSh
  set CtS : ℕ → Set (Cover.FlatBundle FI 0) := fun k => {ω | ∃ v : Fin i → ℝ,
      Real.exp (2 * k * (I.Λ (i - 1) - I.Λ i + η)) *
        (((Abw FI L ω * frS FI i (Fl i hi' ω).1) *ᵥ v) ⬝ᵥ
          ((Abw FI L ω * frS FI i (Fl i hi' ω).1) *ᵥ v)) <
      ((Abw FI (L + k) ω * frS FI i (Fl i hi' ω).1) *ᵥ v) ⬝ᵥ
        ((Abw FI (L + k) ω * frS FI i (Fl i hi' ω).1) *ᵥ v)} with hCtS
  -- the target set lies in the bad set
  have hsub : {x | ∃ p : I.G.Mt, I.G.pr p = x ∧
      I.G.V.N * (I.G.V.r * (1 / (1 - q)) ^ 2) * Real.exp (ξ * L) <
        frob (I.G.slopeM (I.EA FI Fl i p) (SL2.aSL (-(L : ℝ)) • p))} ⊆
      (I.G.good)ᶜ ∪ (⋃ k, Sh k) ∪ ⋃ k, τB FI ⁻¹' CtS (M + k) := by
    rintro x ⟨p, hp, hlt⟩
    by_contra hB
    simp only [Set.mem_union, Set.mem_iUnion, Set.mem_compl_iff, not_or, not_not,
      not_exists, Set.mem_preimage] at hB
    obtain ⟨⟨hxg, hsh⟩, hct⟩ := hB
    have hsh' : ∀ k : ℕ, Real.log (1 + entrySum (I.G.relCocycle.stepC x (L + k))) ≤
        ξ' * L + η * k := fun k => not_lt.1 (hsh k)
    have hA : ∀ (k : ℕ) (v : Fin i → ℝ),
        ((Abw FI (L + k) (τB FI x) * frS FI i (Fl i hi' (τB FI x)).1) *ᵥ v) ⬝ᵥ
            ((Abw FI (L + k) (τB FI x) * frS FI i (Fl i hi' (τB FI x)).1) *ᵥ v) ≤
          Real.exp (2 * (ξ' * L) + 2 * (k * κ')) *
            (((Abw FI L (τB FI x) * frS FI i (Fl i hi' (τB FI x)).1) *ᵥ v) ⬝ᵥ
              ((Abw FI L (τB FI x) * frS FI i (Fl i hi' (τB FI x)).1) *ᵥ v)) := by
      intro k v
      have hdot0 := dotProduct_self_nonneg' ((Abw FI L (τB FI x) *
        frS FI i (Fl i hi' (τB FI x)).1) *ᵥ v)
      rcases Nat.lt_or_ge k M with hk | hk
      · -- Hodge distortion on the short prefix
        have h1 := Abw_bwd FI (τB FI x) L k (frS FI i (Fl i hi' (τB FI x)).1 *ᵥ v)
        simp only [Matrix.mulVec_mulVec] at h1
        refine h1.trans (mul_le_mul_of_nonneg_right ?_ hdot0)
        rw [← hK0, ← Real.exp_log hK0pos, ← Real.exp_natCast_mul]
        refine Real.exp_le_exp.2 ?_
        have hkM : (k : ℝ) ≤ δ * L := by
          have := Nat.floor_le (a := δ * L) (by positivity)
          exact (Nat.cast_le.2 hk.le).trans this
        have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
        have hka : (k : ℝ) * a0 ≤ 2 * ξ' * L := by
          calc (k : ℝ) * a0 ≤ δ * L * a0 := mul_le_mul_of_nonneg_right hkM ha0pos.le
            _ = 2 * ξ' * L := by rw [hδ]; field_simp
        have : (k : ℝ) * Real.log K0 ≤ 2 * (ξ' * L) + 2 * (k * κ') := by
          rw [hκ', hη]
          have : I.Λ (i - 1) - I.Λ i = -lam := by rw [hlamdef]; ring
          rw [this]
          nlinarith
        exact this
      · -- the contraction tail of the pushed plane
        have h1 := hct (k - M)
        rw [Nat.add_sub_cancel' hk] at h1
        simp only [hCtS, Set.mem_ofPred_eq, not_exists, not_lt] at h1
        refine (h1 v).trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) hdot0)
        have : 0 ≤ ξ' * L := by positivity
        rw [hκ']
        nlinarith
    have hb := frob_le_of_good I FI Fl hi' hxg L hβκ hsh' hA hp
    have e : I.G.V.N * (I.G.V.r * (Real.exp (2 * (ξ' * L)) / (1 - q)) ^ 2) =
        I.G.V.N * (I.G.V.r * (1 / (1 - q)) ^ 2) * Real.exp (ξ * L) := by
      rw [div_pow, div_pow, one_pow, ← Real.exp_natCast_mul]
      have : Real.exp (((2 : ℕ) : ℝ) * (2 * (ξ' * L))) = Real.exp (ξ * L) := by
        congr 1; rw [hξ']; push_cast; ring
      rw [this]
      ring
    rw [e] at hb
    exact absurd hlt (not_lt.2 hb)
  -- the masses of the bad events
  have hgood0 : ν (I.G.good)ᶜ = 0 := ae_iff.1 hgood
  have hShk : ∀ k : ℕ, ν (Sh k) ≤
      ENNReal.ofReal (C₁' * Real.exp (-(c₁ * (ξ' * L))) * Real.exp (-(c₁ * η)) ^ k) := by
    intro k
    set f : unitAreaLocus A → unitAreaLocus A := fun x => SL2.aSL (-((L + k : ℕ) : ℝ)) • x
    set T := {y : unitAreaLocus A | ξ' * L + η * k <
      Real.log (1 + entrySum (I.G.relCocycle.C (SL2.aSL (-1)) y))}
    have hST : Sh k = f ⁻¹' T := rfl
    have hbc : backwardClass ν (ν.map f) := ⟨(L + k : ℕ), Nat.cast_nonneg _, rfl⟩
    have ht0 : 0 ≤ ξ' * L + η * k := by positivity
    have h1 := hS (ν.map f) hbc _ ht0
    have hprob : IsProbabilityMeasure (ν.map f) :=
      backwardClass_prob measurable_smul_unitArea ν hbc
    calc ν (Sh k) ≤ ν.map f T := by
          rw [hST]; exact Measure.le_map_apply (measurable_smul_unitArea _).aemeasurable T
      _ = ENNReal.ofReal ((ν.map f).real T) := (ofReal_measureReal (measure_ne_top _ _)).symm
      _ ≤ ENNReal.ofReal (C₁ * Real.exp (-c₁ * (ξ' * L + η * k))) := ENNReal.ofReal_le_ofReal h1
      _ ≤ ENNReal.ofReal (C₁' * Real.exp (-(c₁ * (ξ' * L))) * Real.exp (-(c₁ * η)) ^ k) := by
          refine ENNReal.ofReal_le_ofReal ?_
          rw [← Real.exp_natCast_mul, mul_assoc, ← Real.exp_add]
          have e : -c₁ * (ξ' * L + η * k) = -(c₁ * (ξ' * L)) + k * -(c₁ * η) := by ring
          rw [e]
          exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le
  have hCtk : ∀ k : ℕ, ν (τB FI ⁻¹' CtS (M + k)) ≤
      ENNReal.ofReal (C₂' * Real.exp (-(c₂ * M)) * Real.exp (-c₂) ^ k) := by
    intro k
    calc ν (τB FI ⁻¹' CtS (M + k)) ≤ (ν.map (τB FI)) (CtS (M + k)) :=
          Measure.le_map_apply (measurable_τB FI).aemeasurable _
      _ ≤ ENNReal.ofReal (C₂ * Real.exp (-c₂ * ((M + k : ℕ) : ℝ))) := hT L (M + k)
      _ ≤ _ := by
          refine ENNReal.ofReal_le_ofReal ?_
          rw [← Real.exp_natCast_mul, mul_assoc, ← Real.exp_add]
          have e : -c₂ * ((M + k : ℕ) : ℝ) = -(c₂ * M) + k * -c₂ := by push_cast; ring
          rw [e]
          exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le
  have hC₁' : 0 ≤ C₁' := le_max_right _ _
  have hC₂' : 0 ≤ C₂' := le_max_right _ _
  have hsumSh : ν (⋃ k, Sh k) ≤ ENNReal.ofReal (C₁' * Real.exp (-(c₁ * (ξ' * L))) /
      (1 - Real.exp (-(c₁ * η)))) := by
    refine (measure_iUnion_le _).trans ((tsum_le_tsum hShk).trans_eq ?_)
    exact tsum_ofReal_geom (by positivity) (Real.exp_pos _).le hr1
  have hsumCt : ν (⋃ k, τB FI ⁻¹' CtS (M + k)) ≤ ENNReal.ofReal (C₂' * Real.exp (-(c₂ * M)) /
      (1 - Real.exp (-c₂))) := by
    refine (measure_iUnion_le _).trans ((tsum_le_tsum hCtk).trans_eq ?_)
    exact tsum_ofReal_geom (by positivity) (Real.exp_pos _).le hr2
  set c := min (c₁ * ξ') (c₂ * δ) with hc
  have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg L
  have he1 : Real.exp (-(c₁ * (ξ' * L))) ≤ Real.exp (-(c * L)) := Real.exp_le_exp.2 (by
    have := min_le_left (c₁ * ξ') (c₂ * δ)
    nlinarith)
  have he2 : Real.exp (-(c₂ * M)) ≤ Real.exp c₂ * Real.exp (-(c * L)) := by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have h1 : δ * L < M + 1 := Nat.lt_floor_add_one _
    have := min_le_right (c₁ * ξ') (c₂ * δ)
    nlinarith
  have hd1 : 0 < 1 - Real.exp (-(c₁ * η)) := by linarith
  have hd2 : 0 < 1 - Real.exp (-c₂) := by linarith
  calc ν {x | ∃ p : I.G.Mt, I.G.pr p = x ∧
        I.G.V.N * (I.G.V.r * (1 / (1 - q)) ^ 2) * Real.exp (ξ * L) <
          frob (I.G.slopeM (I.EA FI Fl i p) (SL2.aSL (-(L : ℝ)) • p))}
      ≤ ν ((I.G.good)ᶜ ∪ (⋃ k, Sh k) ∪ ⋃ k, τB FI ⁻¹' CtS (M + k)) := measure_mono hsub
    _ ≤ ν (I.G.good)ᶜ + ν (⋃ k, Sh k) + ν (⋃ k, τB FI ⁻¹' CtS (M + k)) :=
        (measure_union_le _ _).trans (add_le_add (measure_union_le _ _) le_rfl)
    _ ≤ 0 + ENNReal.ofReal (C₁' * Real.exp (-(c₁ * (ξ' * L))) / (1 - Real.exp (-(c₁ * η)))) +
        ENNReal.ofReal (C₂' * Real.exp (-(c₂ * M)) / (1 - Real.exp (-c₂))) := by
        rw [hgood0]
        exact add_le_add (add_le_add le_rfl hsumSh) hsumCt
    _ = ENNReal.ofReal (C₁' * Real.exp (-(c₁ * (ξ' * L))) / (1 - Real.exp (-(c₁ * η))) +
        C₂' * Real.exp (-(c₂ * M)) / (1 - Real.exp (-c₂))) := by
        rw [zero_add, ENNReal.ofReal_add (by positivity) (by positivity)]
    _ ≤ _ := ENNReal.ofReal_le_ofReal (two_terms hC₁' hC₂' hd1 hd2 he1 he2)

end TailProb

/-! ### The two fields of `L57Rest` -/

section Fields

variable (I : StratumInputs 𝔐 μ)

/-- **`L57Rest.ext`: Lemma 5.5 (3) for the relative transport on all of `V`** (tex 1808–1810,
1849–1852, used in Lemma 5.7, tex 1923–1925: "taking the inverse exterior norm, splitting off
the actual row pair with factors `e^{±l}` and using the preceding balanced estimates").  For
`ν`-almost every `x`, every lift `p`, every slack `ε > 0` and all large `L` (in particular at the
compact returns), the exterior norms of `trR(a_{-L}, p)` in the degrees `N + r - i` and
`N + r - i - 2` are at most `e^{2(Γ_{k∓1}+ε)L}`.

Proof: `ae_relCocycle_ext` (Lemma 5.5 on `π⁻¹B` with its exponential tails and Borel–Cantelli)
and `ext_le_of_rates` (the row pair split off in orthonormal frames), with the rate arithmetic
`rate_le_Γm`, `rate_le_Γp` (`Λ` symmetric, increasing on the bottom half, increments `≤ 1`).
Hypotheses: those of `ae_relCocycle_ext` and `R : RowSplit I.G` (G, quoted there). -/
theorem ext_holds [𝔐.CoverFacts] (hg : 2 ≤ g) (hκ : ∀ i, 1 ≤ κ i) (x₀ : unitAreaLocus A)
    (hμ : IsAffineInvariantMeasure (abelianPeriodDim g m) A μ)
    (herg : ErgodicSMul SL(2, ℝ) (unitAreaLocus A) μ)
    (hsupp : μ.support = closure (MulAction.orbit SL(2, ℝ) x₀))
    (hdich : BackwardMoments.SupportDichotomy g κ A 𝔐 x₀)
    (huniq : BackwardMoments.AffineUnique g κ A x₀ μ)
    (hlen : ∀ x : unitAreaLocus A, ∀ r ∈ Icc (0 : ℝ) 1,
      Real.exp (-1) * 𝔐.sys (x : X) ≤ 𝔐.sys ((SL2.aSL (-r) • x : unitAreaLocus A) : X))
    (R : RowSplit I.G) (FI : FlatInputs I.G) (O : ∀ b, 2 * b ≤ I.G.V.N - 2 → OseledetsInput I b)
    (ν : Measure (unitAreaLocus A)) [IsProbabilityMeasure ν]
    (hU : ∀ s : ℝ, ν.map (fun y => SL2.uSL s • y) = ν)
    (hsys : ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ j : ℕ,
      ∫⁻ y, 𝔐.sysInv (3 / 2) y ∂(ν.map fun y => SL2.aSL (-(j : ℝ)) • y) ≤ C)
    (hheight : ∀ N ∈ 𝔐.excludedLoci x₀, ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ j : ℕ,
      ∫⁻ y, 𝔐.height hg hκ N y ∂(ν.map fun y => SL2.aSL (-(j : ℝ)) • y) ≤ C)
    (hgood : ∀ᵐ x ∂ν, x ∈ I.G.good) (Kc : ℕ → Set (unitAreaLocus A)) :
    ∀ i ≤ (I.G.V.N - 2) / 2, ∀ᵐ x ∂ν, ∀ p : I.G.Mt, I.G.pr p = x → ∀ n, ∀ ε > 0,
      ∀ᶠ L : ℕ in atTop, L ∈ I.retK Kc n p →
        extNormSq (I.G.V.N + I.G.V.r - i) (I.G.trR (SL2.aSL (-(L : ℝ))) p) ≤
            Real.exp (2 * (Γm I i + ε) * L) ∧
          extNormSq (I.G.V.N + I.G.V.r - (i + 2)) (I.G.trR (SL2.aSL (-(L : ℝ))) p) ≤
            Real.exp (2 * (Γp I i + ε) * L) := by
  intro i hi
  have : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
  filter_upwards [ae_relCocycle_ext I hg hκ x₀ hμ herg hsupp hdich huniq hlen FI O ν hU hsys
    hheight hgood, hgood] with x hx hxg p hp n ε hε
  have hN := two_le_N I.G p
  have hΓ1 : ∀ b ≤ I.G.V.N - 2 + I.G.V.r, b ≤ I.G.V.N + I.G.V.r - i →
      I.G.V.N + I.G.V.r - i - b ≤ 2 →
      RelCocycle.relRate I.Λ (I.G.V.N - 2) I.G.V.r b +
        (if I.G.V.N + I.G.V.r - i - b = 1 then 1 else 0) ≤ Γm I i := by
    intro b hbd hbl hb2
    obtain ⟨c, hc, hcb, hbc, he⟩ := RelCocycle.exists_eq_relRate (Λ := I.Λ)
      (d := I.G.V.N - 2) (r := I.G.V.r) hbd
    rw [he]
    exact rate_le_Γm I hi hN hbl hb2 hc hcb hbc
  have hΓ2 : ∀ b ≤ I.G.V.N - 2 + I.G.V.r, b ≤ I.G.V.N + I.G.V.r - (i + 2) →
      I.G.V.N + I.G.V.r - (i + 2) - b ≤ 2 →
      RelCocycle.relRate I.Λ (I.G.V.N - 2) I.G.V.r b +
        (if I.G.V.N + I.G.V.r - (i + 2) - b = 1 then 1 else 0) ≤ Γp I i := by
    intro b hbd _ hb2
    obtain ⟨c, hc, hcb, hbc, he⟩ := RelCocycle.exists_eq_relRate (Λ := I.Λ)
      (d := I.G.V.N - 2) (r := I.G.V.r) hbd
    rw [he]
    exact rate_le_Γp I hi hb2 hc hcb hbc
  filter_upwards [ext_le_of_rates I R hxg hp hΓ1 hx hε, ext_le_of_rates I R hxg hp hΓ2 hx hε]
    with L h1 h2 _ using ⟨h1, h2⟩

/-- **`L57Rest` holds** (both fields, for the canonical flag of `ν`): `ext_holds`, `tail_holds`.
The only new input is `R : RowSplit I.G` (G); everything else is the setting of Theorem 1.10 and
its inputs `hdich, huniq, hlen, O`, the good locus `hgood` (E: `ae_good_of_heights`). -/
theorem l57Rest_of_inputs [𝔐.CoverFacts] (hg : 2 ≤ g) (hκ : ∀ i, 1 ≤ κ i) (x₀ : unitAreaLocus A)
    (hμ : IsAffineInvariantMeasure (abelianPeriodDim g m) A μ)
    (herg : ErgodicSMul SL(2, ℝ) (unitAreaLocus A) μ)
    (hsupp : μ.support = closure (MulAction.orbit SL(2, ℝ) x₀))
    (hdich : BackwardMoments.SupportDichotomy g κ A 𝔐 x₀)
    (huniq : BackwardMoments.AffineUnique g κ A x₀ μ)
    (hlen : ∀ x : unitAreaLocus A, ∀ r ∈ Icc (0 : ℝ) 1,
      Real.exp (-1) * 𝔐.sys (x : X) ≤ 𝔐.sys ((SL2.aSL (-r) • x : unitAreaLocus A) : X))
    (R : RowSplit I.G) (FI : FlatInputs I.G) (O : ∀ b, 2 * b ≤ I.G.V.N - 2 → OseledetsInput I b)
    (ν : Measure (unitAreaLocus A)) [IsProbabilityMeasure ν]
    (hU : ∀ s : ℝ, ν.map (fun y => SL2.uSL s • y) = ν)
    (hsys : ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ j : ℕ,
      ∫⁻ y, 𝔐.sysInv (3 / 2) y ∂(ν.map fun y => SL2.aSL (-(j : ℝ)) • y) ≤ C)
    (hheight : ∀ N ∈ 𝔐.excludedLoci x₀, ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ j : ℕ,
      ∫⁻ y, 𝔐.height hg hκ N y ∂(ν.map fun y => SL2.aSL (-(j : ℝ)) • y) ≤ C)
    (hgood : ∀ᵐ x ∂ν, x ∈ I.G.good)
    (Fl : ∀ k, k ≤ I.G.V.N - 2 → Cover.FlatBundle FI 0 → Cover.FlatBundle.bSub FI k)
    (hFl : I.IsCanonFlag FI ν Fl) (Kc : ℕ → Set (unitAreaLocus A)) :
    L57Rest I FI Fl Kc ν where
  ext := ext_holds I hg hκ x₀ hμ herg hsupp hdich huniq hlen R FI O ν hU hsys hheight hgood Kc
  tail := tail_holds I FI Fl hg hκ x₀ hμ herg hsupp hdich huniq hlen O ν hU hsys hheight hgood hFl

end Fields

end L57R
end Thm18
end RationalBilliards
