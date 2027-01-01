/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec03_Simplicity.ProjZariski
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Instances.Matrix

/-!
# Bounded matrix groups preserve a quadratic form

`sqSum M` is the sum of the squares of the entries of the matrix `M`.  A subgroup `Γ ⊆ GL_k(ℝ)`
is *bounded modulo scalars* when `sqSum g ^ k ≤ B * det g ^ 2` for all `g ∈ Γ` (both sides are
homogeneous of degree `2k` in `g`, so this bounds the image of `Γ` in `PGL_k(ℝ)`).

* `exists_invariant_form` — such a `Γ` preserves, up to scale, a bilinear form `Q` with positive
  diagonal: `gᵀ Q g = c(g) • Q` for all `g ∈ Γ`.
* `not_projZariskiDense_of_bounded` — for `k ≥ 2` such a `Γ` is not projectively Zariski dense:
  the homogeneous quadratic polynomial `(Mᵀ Q M)₀₀ Q₁₁ - (Mᵀ Q M)₁₁ Q₀₀` vanishes on `Γ`, but
  not at the matrix unit `E₀₀`.

## Idea of the proof

Let `N` be the set of the scalar multiples `s • g`, `g ∈ Γ`, of determinant `±1`.  It contains
`1`, is closed under products and inverses, and `sqSum A ≤ b := max 1 B` on `N`.  It acts on
bilinear forms by `Q ↦ Aᵀ Q A`, and this action distorts `sqSum` by at most the factor `b²`.
The function `F Q = ⨆ A ∈ N, sqSum (Aᵀ Q A)` is `N`-invariant, lower semicontinuous, and
strictly convex by the parallelogram identity for `sqSum`.  The set `C` of the `Q` with
`|(Aᵀ Q A) i j| ≤ b` and `1 ≤ b * (Aᵀ Q A) i i` for all `A ∈ N` is compact, `N`-invariant,
closed under midpoints, and contains `1` (Cauchy–Schwarz).  So `F` has a unique minimiser on
`C`, which is therefore fixed by `N` (`exists_fixed_of_bounded`).
-/

open MvPolynomial

namespace RationalBilliards

variable {k : ℕ}

/-- The sum of the squares of the entries of a matrix. -/
def sqSum (M : Matrix (Fin k) (Fin k) ℝ) : ℝ := ∑ i, ∑ j, M i j ^ 2

lemma sqSum_nonneg (M : Matrix (Fin k) (Fin k) ℝ) : 0 ≤ sqSum M :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma sqSum_transpose (M : Matrix (Fin k) (Fin k) ℝ) : sqSum M.transpose = sqSum M := by
  simp only [sqSum, Matrix.transpose_apply]
  exact Finset.sum_comm

lemma sqSum_smul (c : ℝ) (M : Matrix (Fin k) (Fin k) ℝ) :
    sqSum (c • M) = c ^ 2 * sqSum M := by
  simp only [sqSum, Matrix.smul_apply, smul_eq_mul, mul_pow, Finset.mul_sum]

private lemma sqSum_eq_zero {M : Matrix (Fin k) (Fin k) ℝ} (h : sqSum M = 0) : M = 0 := by
  ext i j
  have h1 := (Finset.sum_eq_zero_iff_of_nonneg
    (fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg (M i j))).1 h i (Finset.mem_univ i)
  have h2 := (Finset.sum_eq_zero_iff_of_nonneg
    (fun j _ => sq_nonneg (M i j))).1 h1 j (Finset.mem_univ j)
  simpa using h2

private lemma row_le_sqSum (M : Matrix (Fin k) (Fin k) ℝ) (i : Fin k) :
    ∑ j, M i j ^ 2 ≤ sqSum M :=
  Finset.single_le_sum (f := fun i => ∑ j, M i j ^ 2)
    (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ i)

private lemma col_le_sqSum (M : Matrix (Fin k) (Fin k) ℝ) (j : Fin k) :
    ∑ i, M i j ^ 2 ≤ sqSum M := by
  rw [← sqSum_transpose]
  exact row_le_sqSum M.transpose j

lemma sqSum_mul_le (A B : Matrix (Fin k) (Fin k) ℝ) : sqSum (A * B) ≤ sqSum A * sqSum B := by
  have h : ∀ i j, (A * B) i j ^ 2 ≤ (∑ l, A i l ^ 2) * ∑ l, B l j ^ 2 := fun i j => by
    rw [Matrix.mul_apply]
    exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _
  calc sqSum (A * B) ≤ ∑ i, ∑ j, (∑ l, A i l ^ 2) * ∑ l, B l j ^ 2 :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => h i j
    _ = sqSum A * sqSum B := by
        rw [← Finset.sum_mul_sum, ← sqSum_transpose B]
        rfl

/-- The parallelogram identity for `sqSum`. -/
private lemma sqSum_midpoint (X Y : Matrix (Fin k) (Fin k) ℝ) :
    sqSum ((1 / 2 : ℝ) • (X + Y)) = (sqSum X + sqSum Y) / 2 - sqSum (X - Y) / 4 := by
  simp only [sqSum, Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, smul_eq_mul]
  simp only [div_eq_mul_inv, ← Finset.sum_add_distrib, Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

private lemma continuous_sqSum : Continuous (sqSum : Matrix (Fin k) (Fin k) ℝ → ℝ) := by
  unfold sqSum
  fun_prop

/-- Conjugation `Q ↦ Aᵀ Q A` of a bilinear form by a matrix. -/
private def formConj (A Q : Matrix (Fin k) (Fin k) ℝ) : Matrix (Fin k) (Fin k) ℝ :=
  A.transpose * Q * A

private lemma formConj_formConj (A B Q : Matrix (Fin k) (Fin k) ℝ) :
    formConj A (formConj B Q) = formConj (B * A) Q := by
  simp only [formConj, Matrix.transpose_mul, Matrix.mul_assoc]

@[simp] private lemma formConj_one (Q : Matrix (Fin k) (Fin k) ℝ) : formConj 1 Q = Q := by
  simp [formConj]

private lemma formConj_add (A Q Q' : Matrix (Fin k) (Fin k) ℝ) :
    formConj A (Q + Q') = formConj A Q + formConj A Q' := by
  simp only [formConj, Matrix.mul_add, Matrix.add_mul]

private lemma formConj_sub (A Q Q' : Matrix (Fin k) (Fin k) ℝ) :
    formConj A (Q - Q') = formConj A Q - formConj A Q' := by
  simp only [formConj, Matrix.mul_sub, Matrix.sub_mul]

private lemma formConj_smul (A : Matrix (Fin k) (Fin k) ℝ) (c : ℝ)
    (Q : Matrix (Fin k) (Fin k) ℝ) :
    formConj A (c • Q) = c • formConj A Q := by
  simp only [formConj, Matrix.mul_smul, Matrix.smul_mul]

private lemma continuous_formConj (A : Matrix (Fin k) (Fin k) ℝ) : Continuous (formConj A) := by
  unfold formConj
  fun_prop

private lemma sqSum_formConj_le (A Q : Matrix (Fin k) (Fin k) ℝ) :
    sqSum (formConj A Q) ≤ sqSum A ^ 2 * sqSum Q := by
  have h1 := sqSum_mul_le (A.transpose * Q) A
  have h2 := sqSum_mul_le A.transpose Q
  rw [sqSum_transpose] at h2
  have h3 := mul_le_mul_of_nonneg_right h2 (sqSum_nonneg A)
  unfold formConj
  nlinarith [sqSum_nonneg A, sqSum_nonneg Q]

/-- A set of matrices with uniformly bounded entries that is closed under products and contains
right inverses of its elements preserves a bilinear form with positive diagonal. -/
private lemma exists_fixed_of_bounded (N : Set (Matrix (Fin k) (Fin k) ℝ)) (b : ℝ)
    (hb : 1 ≤ b) (h1 : 1 ∈ N) (hmul : ∀ A ∈ N, ∀ A' ∈ N, A * A' ∈ N)
    (hinv : ∀ A ∈ N, ∃ A' ∈ N, A * A' = 1) (hbd : ∀ A ∈ N, sqSum A ≤ b) :
    ∃ Q : Matrix (Fin k) (Fin k) ℝ, (∀ i, 0 < Q i i) ∧ ∀ A ∈ N, formConj A Q = Q := by
  have hb0 : 0 < b := by linarith
  have : Nonempty N := ⟨⟨1, h1⟩⟩
  -- two-sided bounds for the conjugation action
  have hup : ∀ A ∈ N, ∀ Q, sqSum (formConj A Q) ≤ b ^ 2 * sqSum Q := fun A hA Q =>
    (sqSum_formConj_le A Q).trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (sqSum_nonneg A) (hbd A hA) 2) (sqSum_nonneg Q))
  have hlow : ∀ A ∈ N, ∀ Q, sqSum Q ≤ b ^ 2 * sqSum (formConj A Q) := by
    intro A hA Q
    obtain ⟨A', hA', hAA'⟩ := hinv A hA
    have := hup A' hA' (formConj A Q)
    rwa [formConj_formConj, hAA', formConj_one] at this
  -- the function to be minimised
  set F : Matrix (Fin k) (Fin k) ℝ → ℝ :=
    fun Q => ⨆ A : N, sqSum (formConj (A : Matrix (Fin k) (Fin k) ℝ) Q)
  have hbdd : ∀ Q, BddAbove
      (Set.range fun A : N => sqSum (formConj (A : Matrix (Fin k) (Fin k) ℝ) Q)) := by
    intro Q
    refine ⟨b ^ 2 * sqSum Q, ?_⟩
    rintro _ ⟨A, rfl⟩
    exact hup A A.2 Q
  have hle : ∀ A ∈ N, ∀ Q, sqSum (formConj A Q) ≤ F Q := fun A hA Q =>
    le_ciSup (hbdd Q) (⟨A, hA⟩ : N)
  have hFle : ∀ B ∈ N, ∀ Q, F (formConj B Q) ≤ F Q := by
    intro B hB Q
    refine ciSup_le fun A => ?_
    rw [formConj_formConj]
    exact hle _ (hmul B hB A A.2) Q
  have hFconj : ∀ B ∈ N, ∀ Q, F (formConj B Q) = F Q := by
    intro B hB Q
    refine le_antisymm (hFle B hB Q) ?_
    obtain ⟨B', hB', hBB'⟩ := hinv B hB
    have := hFle B' hB' (formConj B Q)
    rwa [formConj_formConj, hBB', formConj_one] at this
  have hlsc : LowerSemicontinuous F :=
    lowerSemicontinuous_ciSup hbdd fun A =>
      (continuous_sqSum.comp (continuous_formConj _)).lowerSemicontinuous
  -- the compact convex invariant set
  set C : Set (Matrix (Fin k) (Fin k) ℝ) :=
    {Q | ∀ A ∈ N, ∀ i j, |formConj A Q i j| ≤ b ∧ 1 ≤ b * formConj A Q i i} with hC
  have hCcompact : IsCompact C := by
    have hbox : IsCompact {Q : Matrix (Fin k) (Fin k) ℝ | ∀ i j, Q i j ∈ Set.Icc (-b) b} := by
      have h : IsCompact (Set.pi Set.univ fun _ : Fin k =>
          Set.pi Set.univ fun _ : Fin k => Set.Icc (-b) b) :=
        isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc
      have e : {Q : Fin k → Fin k → ℝ | ∀ i j, Q i j ∈ Set.Icc (-b) b} =
          Set.pi Set.univ fun _ : Fin k => Set.pi Set.univ fun _ : Fin k => Set.Icc (-b) b := by
        ext Q
        simp only [Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, forall_const]
      rw [← e] at h
      exact h
    refine hbox.of_isClosed_subset ?_ ?_
    · have : C = ⋂ A ∈ N, ⋂ i, ⋂ j,
          {Q | |formConj A Q i j| ≤ b ∧ 1 ≤ b * formConj A Q i i} := by
        ext Q
        simp [hC]
      rw [this]
      refine isClosed_biInter fun A _ => isClosed_iInter fun i => isClosed_iInter fun j => ?_
      have c1 : Continuous fun Q : Matrix (Fin k) (Fin k) ℝ => formConj A Q i j :=
        (continuous_formConj A).matrix_elem i j
      have c2 : Continuous fun Q : Matrix (Fin k) (Fin k) ℝ => formConj A Q i i :=
        (continuous_formConj A).matrix_elem i i
      exact (isClosed_le (continuous_abs.comp c1) continuous_const).inter
        (isClosed_le continuous_const (continuous_const.mul c2))
    · intro Q hQ i j
      have := (hQ 1 h1 i j).1
      rw [formConj_one] at this
      exact abs_le.1 this
  have hCone : (1 : Matrix (Fin k) (Fin k) ℝ) ∈ C := by
    intro A hA i j
    have e : ∀ i j, formConj A 1 i j = ∑ l, A l i * A l j := fun i j => by
      simp [formConj, Matrix.mul_apply]
    constructor
    · rw [e]
      refine abs_le_of_sq_le_sq ?_ hb0.le
      calc (∑ l, A l i * A l j) ^ 2 ≤ (∑ l, A l i ^ 2) * ∑ l, A l j ^ 2 :=
            Finset.sum_mul_sq_le_sq_mul_sq _ _ _
        _ ≤ b * b := mul_le_mul ((col_le_sqSum A i).trans (hbd A hA))
            ((col_le_sqSum A j).trans (hbd A hA))
            (Finset.sum_nonneg fun _ _ => sq_nonneg _) hb0.le
        _ = b ^ 2 := (sq b).symm
    · obtain ⟨A', hA', hAA'⟩ := hinv A hA
      have hA'A : A' * A = 1 := mul_eq_one_comm.1 hAA'
      have h := congrFun (congrFun hA'A i) i
      rw [Matrix.mul_apply, Matrix.one_apply_eq] at h
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun l => A' i l) (fun l => A l i)
      rw [h, one_pow] at hcs
      have h2 : formConj A 1 i i = ∑ l, A l i ^ 2 := by
        rw [e]
        exact Finset.sum_congr rfl fun l _ => (sq _).symm
      rw [h2]
      have h3 : ∑ l, A' i l ^ 2 ≤ b := (row_le_sqSum A' i).trans (hbd A' hA')
      have h4 : 0 ≤ ∑ l, A l i ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
      exact hcs.trans (mul_le_mul_of_nonneg_right h3 h4)
  have hCconj : ∀ B ∈ N, ∀ Q ∈ C, formConj B Q ∈ C := by
    intro B hB Q hQ A hA i j
    rw [formConj_formConj]
    exact hQ _ (hmul B hB A hA) i j
  have hCmid : ∀ Q ∈ C, ∀ Q' ∈ C, (1 / 2 : ℝ) • (Q + Q') ∈ C := by
    intro Q hQ Q' hQ' A hA i j
    obtain ⟨h1, h2⟩ := hQ A hA i j
    obtain ⟨h1', h2'⟩ := hQ' A hA i j
    rw [formConj_smul, formConj_add]
    simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
    rw [abs_le] at *
    refine ⟨⟨?_, ?_⟩, ?_⟩ <;> linarith
  -- a minimiser of `F` on `C`
  obtain ⟨Q, hQC, hQmin⟩ :=
    LowerSemicontinuousOn.exists_isMinOn ⟨1, hCone⟩ hCcompact (hlsc.lowerSemicontinuousOn C)
  -- the minimiser is unique, by strict convexity
  have huniq : ∀ Q' ∈ C, F Q' = F Q → Q' = Q := by
    intro Q' hQ' hFQ'
    by_contra hne
    have hD : 0 < sqSum (Q' - Q) :=
      lt_of_le_of_ne (sqSum_nonneg _) fun h => hne (sub_eq_zero.1 (sqSum_eq_zero h.symm))
    have hmin : F Q ≤ F ((1 / 2 : ℝ) • (Q' + Q)) := hQmin (hCmid Q' hQ' Q hQC)
    have hlt : F ((1 / 2 : ℝ) • (Q' + Q)) ≤ F Q - sqSum (Q' - Q) / (4 * b ^ 2) := by
      refine ciSup_le fun A => ?_
      have e : formConj (A : Matrix (Fin k) (Fin k) ℝ) ((1 / 2 : ℝ) • (Q' + Q)) =
          (1 / 2 : ℝ) • (formConj A Q' + formConj A Q) := by rw [formConj_smul, formConj_add]
      rw [e, sqSum_midpoint, ← formConj_sub]
      have a1 := hle A A.2 Q'
      have a2 := hle A A.2 Q
      have a3 := hlow A A.2 (Q' - Q)
      have a4 : sqSum (Q' - Q) / (4 * b ^ 2) ≤
          sqSum (formConj (A : Matrix (Fin k) (Fin k) ℝ) (Q' - Q)) / 4 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        linarith
      linarith
    have : 0 < sqSum (Q' - Q) / (4 * b ^ 2) := by positivity
    linarith
  refine ⟨Q, fun i => ?_, fun A hA => huniq _ (hCconj A hA Q hQC) (hFconj A hA Q)⟩
  have h := (hQC 1 h1 i i).2
  rw [formConj_one] at h
  by_contra hneg
  have := mul_nonpos_of_nonneg_of_nonpos hb0.le (not_lt.1 hneg)
  linarith

/-- A subgroup of `GL_k(ℝ)` that is bounded modulo scalars preserves a positive definite
quadratic form up to scale. -/
theorem exists_invariant_form {k : ℕ} (Γ : Subgroup (GL (Fin k) ℝ)) (B : ℝ)
    (hB : ∀ g ∈ Γ, sqSum (g : Matrix (Fin k) (Fin k) ℝ) ^ k ≤
      B * (g : Matrix (Fin k) (Fin k) ℝ).det ^ 2) :
    ∃ Q : Matrix (Fin k) (Fin k) ℝ, (∀ i, 0 < Q i i) ∧
      ∀ g ∈ Γ, ∃ c : ℝ, (g : Matrix (Fin k) (Fin k) ℝ).transpose * Q *
        (g : Matrix (Fin k) (Fin k) ℝ) = c • Q := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact ⟨0, fun i => i.elim0, fun g _ => ⟨0, by simp⟩⟩
  have hk0 : k ≠ 0 := hk.ne'
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  -- the scalar multiples of elements of `Γ` of determinant `±1`
  set N : Set (Matrix (Fin k) (Fin k) ℝ) :=
    {A | |A.det| = 1 ∧ ∃ s : ℝ, ∃ g ∈ Γ, A = s • (g : Matrix (Fin k) (Fin k) ℝ)}
  have h1 : (1 : Matrix (Fin k) (Fin k) ℝ) ∈ N := ⟨by simp, 1, 1, Γ.one_mem, by simp⟩
  have hmul : ∀ A ∈ N, ∀ A' ∈ N, A * A' ∈ N := by
    rintro A ⟨hA, s, g, hg, rfl⟩ A' ⟨hA', t, h, hh, rfl⟩
    refine ⟨by rw [Matrix.det_mul, abs_mul, hA, hA', mul_one], s * t, g * h,
      Γ.mul_mem hg hh, ?_⟩
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Units.val_mul]
  have hinv : ∀ A ∈ N, ∃ A' ∈ N, A * A' = 1 := by
    rintro A ⟨hA, s, g, hg, rfl⟩
    have hs : s ≠ 0 := by
      rintro rfl
      simp at hA
    have hmul1 : s • (g : Matrix (Fin k) (Fin k) ℝ) *
        (s⁻¹ • ((g⁻¹ : GL (Fin k) ℝ) : Matrix (Fin k) (Fin k) ℝ)) = 1 := by
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hs, one_smul,
        ← Units.val_mul, mul_inv_cancel, Units.val_one]
    refine ⟨s⁻¹ • ((g⁻¹ : GL (Fin k) ℝ) : Matrix (Fin k) (Fin k) ℝ),
      ⟨?_, s⁻¹, g⁻¹, Γ.inv_mem hg, rfl⟩, hmul1⟩
    have h := congrArg (fun M => |Matrix.det M|) hmul1
    simp only [Matrix.det_mul, abs_mul, hA, one_mul, Matrix.det_one, abs_one] at h
    exact h
  have hbd : ∀ A ∈ N, sqSum A ≤ max 1 B := by
    rintro A ⟨hA, s, g, hg, rfl⟩
    have hpow : sqSum (s • (g : Matrix (Fin k) (Fin k) ℝ)) ^ k ≤ B := by
      rw [sqSum_smul, mul_pow]
      have hdet : (s ^ k * (g : Matrix (Fin k) (Fin k) ℝ).det) ^ 2 = 1 := by
        rw [Matrix.det_smul, Fintype.card_fin] at hA
        rw [← sq_abs, hA, one_pow]
      calc (s ^ 2) ^ k * sqSum (g : Matrix (Fin k) (Fin k) ℝ) ^ k
          ≤ (s ^ 2) ^ k * (B * (g : Matrix (Fin k) (Fin k) ℝ).det ^ 2) :=
            mul_le_mul_of_nonneg_left (hB g hg) (by positivity)
        _ = B * (s ^ k * (g : Matrix (Fin k) (Fin k) ℝ).det) ^ 2 := by ring
        _ = B := by rw [hdet, mul_one]
    rcases le_or_gt (sqSum (s • (g : Matrix (Fin k) (Fin k) ℝ))) 1 with h | h
    · exact h.trans (le_max_left _ _)
    · exact ((le_self_pow₀ h.le hk0).trans hpow).trans (le_max_right _ _)
  obtain ⟨Q, hQpos, hQ⟩ :=
    exists_fixed_of_bounded N (max 1 B) (le_max_left _ _) h1 hmul hinv hbd
  refine ⟨Q, hQpos, fun g hg => ?_⟩
  have hd0 : (g : Matrix (Fin k) (Fin k) ℝ).det ≠ 0 :=
    ((Matrix.isUnit_iff_isUnit_det _).1 g.isUnit).ne_zero
  have hd1 : |(g : Matrix (Fin k) (Fin k) ℝ).det| ≠ 0 := abs_ne_zero.2 hd0
  obtain ⟨s, hsk⟩ : ∃ s : ℝ, s ^ k = |(g : Matrix (Fin k) (Fin k) ℝ).det|⁻¹ :=
    ⟨_, Real.rpow_inv_natCast_pow (by positivity) hk0⟩
  have hs0 : s ≠ 0 := by
    rintro rfl
    rw [zero_pow hk0] at hsk
    exact inv_ne_zero hd1 hsk.symm
  have hmem : s • (g : Matrix (Fin k) (Fin k) ℝ) ∈ N := by
    refine ⟨?_, s, g, hg, rfl⟩
    rw [Matrix.det_smul, Fintype.card_fin, hsk, abs_mul, abs_inv, abs_abs, inv_mul_cancel₀ hd1]
  have h := hQ _ hmem
  simp only [formConj, Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul] at h
  exact ⟨(s * s)⁻¹, (eq_inv_smul_iff₀ (mul_ne_zero hs0 hs0)).2 h⟩

/-- A subgroup of `GL_k(ℝ)`, `k ≥ 2`, that is bounded modulo scalars is not projectively
Zariski dense. -/
theorem not_projZariskiDense_of_bounded {k : ℕ} (hk : 2 ≤ k) (Γ : Subgroup (GL (Fin k) ℝ))
    (B : ℝ) (hB : ∀ g ∈ Γ, sqSum (g : Matrix (Fin k) (Fin k) ℝ) ^ k ≤
      B * (g : Matrix (Fin k) (Fin k) ℝ).det ^ 2) :
    ¬ ProjZariskiDense (Γ : Set (GL (Fin k) ℝ)) := by
  intro hdense
  obtain ⟨Q, hQpos, hQ⟩ := exists_invariant_form Γ B hB
  let i₀ : Fin k := ⟨0, by omega⟩
  let i₁ : Fin k := ⟨1, by omega⟩
  have hne : i₀ ≠ i₁ := by simp [i₀, i₁, Fin.ext_iff]
  -- the polynomial `M ↦ (Mᵀ Q M) i i`
  let quadPoly : Fin k → MvPolynomial (Fin k × Fin k) ℝ :=
    fun i => ∑ l, ∑ m, C (Q l m) * X (l, i) * X (m, i)
  have hquad_hom : ∀ i, (quadPoly i).IsHomogeneous 2 := fun i =>
    IsHomogeneous.sum _ _ _ fun l _ => IsHomogeneous.sum _ _ _ fun m _ =>
      (isHomogeneous_C_mul_X (Q l m) (l, i)).mul (isHomogeneous_X ℝ (m, i))
  have hquad_eval : ∀ (M : Matrix (Fin k) (Fin k) ℝ) (i : Fin k),
      matEval M (quadPoly i) = (M.transpose * Q * M) i i := by
    intro M i
    simp only [quadPoly, matEval_sum, matEval_mul, matEval_C, matEval_X, Matrix.mul_apply,
      Matrix.transpose_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun l _ => by ring
  set p : MvPolynomial (Fin k × Fin k) ℝ :=
    quadPoly i₀ * C (Q i₁ i₁) - quadPoly i₁ * C (Q i₀ i₀) with hp
  have hp_hom : p.IsHomogeneous 2 :=
    ((hquad_hom i₀).mul (isHomogeneous_C _ _)).sub ((hquad_hom i₁).mul (isHomogeneous_C _ _))
  have hp_van : ∀ g ∈ (Γ : Set (GL (Fin k) ℝ)),
      matEval (g : Matrix (Fin k) (Fin k) ℝ) p = 0 := by
    intro g hg
    obtain ⟨c, hc⟩ := hQ g hg
    simp only [hp, matEval_sub, matEval_mul, matEval_C, hquad_eval, hc, Matrix.smul_apply,
      smul_eq_mul]
    ring
  have hp0 : p = 0 := hdense 2 p hp_hom hp_van
  have hval : matEval (Matrix.single i₀ i₀ (1 : ℝ)) p = Q i₀ i₀ * Q i₁ i₁ := by
    simp only [hp, matEval_sub, matEval_mul, matEval_C, hquad_eval]
    simp [Matrix.mul_apply, Matrix.single_apply, hne]
  rw [hp0, matEval_zero] at hval
  exact (mul_pos (hQpos i₀) (hQpos i₁)).ne hval

end RationalBilliards
