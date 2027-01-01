/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Averaged counting

This file formalizes, in abstract form, the probabilistic and combinatorial content of the
averaged counting lemma (Lemma 9.7 of the paper).

Let `ρ` be a finite measure, `E` a measurable set of mass `p₀ > 0` and `s j : Ω → [0, 1]`
measurable functions (the conditional hit probabilities at the sites `j`).  For a binary pattern
`σ` on `L` sites its weight is `w_σ = ∫_E ∏_{σ_i = 1} s_i ∏_{σ_i = 0} (1 - s_i) dρ`
(`patWeight`).

* `sum_patWeight`, `sum_zeros_mul_patWeight`: the weights sum to `p₀`, and
  `∑_σ (number of zeros of σ) w_σ = ∑_i ∫_E (1 - s_i)`; both by expanding products.
* `le_adjOnes_add`: each zero destroys at most two adjacent pairs of ones.
* `pattern_average`: if `w_σ ≤ C' exp (t m_σ - A)` (`m_σ` the number of zeros), then Jensen's
  inequality for the probability weights `w_σ / p₀` gives
  `p₀ (A - L log 2) ≤ t ∑_i ∫_E (1 - s_i) + p₀ log (C' / p₀)`.
* `offset_bound`: the same conclusion from the pattern bound in the paper's form
  `w_σ ≤ C_* exp (-a h g_σ + b (j_σ - g_σ h))`.
* `averaged_counting`: the inequality `(*)` of the paper, obtained by summing `offset_bound` over
  the `h` offsets (the sites of different offsets are disjoint).
* `liminf_mean_loss_ge`: the resulting lower bound for the mean loss as `N → ∞`.
* `tsum_tree_le`: summation down the tree of histories.
-/

open MeasureTheory

namespace RationalBilliards

variable {Ω : Type*} [MeasurableSpace Ω]

/-- the weight of a binary pattern `σ` on `L` sites -/
noncomputable def patWeight (ρ : Measure Ω) (E : Set Ω) {L : ℕ} (s : Fin L → Ω → ℝ)
    (σ : Fin L → Bool) : ℝ :=
  ∫ ω in E, ∏ i, (if σ i then s i ω else 1 - s i ω) ∂ρ

/-- number of zeros (misses) of a pattern -/
def zeros {L : ℕ} (σ : Fin L → Bool) : ℕ := (Finset.univ.filter fun i => σ i = false).card

/-- number of adjacent pairs of ones -/
def adjOnes {L : ℕ} (σ : Fin L → Bool) : ℕ :=
  (Finset.univ.filter fun i : Fin L =>
    σ i = true ∧ ∃ h : (i : ℕ) + 1 < L, σ ⟨i + 1, h⟩ = true).card

/-- each miss destroys at most two adjacent pairs -/
lemma le_adjOnes_add {L : ℕ} (σ : Fin L → Bool) : L ≤ adjOnes σ + 1 + 2 * zeros σ := by
  classical
  set G : Finset (Fin L) := Finset.univ.filter fun i : Fin L =>
    σ i = true ∧ ∃ h : (i : ℕ) + 1 < L, σ ⟨i + 1, h⟩ = true with hG
  set Z : Finset (Fin L) := Finset.univ.filter fun i => σ i = false with hZ
  set B : Finset (Fin L) := Finset.univ.filter fun i : Fin L => ¬ (i : ℕ) + 1 < L with hB
  set P : Finset (Fin L) := Finset.univ.filter fun i : Fin L =>
    ∃ h : (i : ℕ) + 1 < L, σ ⟨i + 1, h⟩ = false with hP
  have hcover : (Finset.univ : Finset (Fin L)) ⊆ G ∪ (Z ∪ (B ∪ P)) := by
    intro i _
    simp only [hG, hZ, hB, hP, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases h1 : σ i = true
    · by_cases h2 : (i : ℕ) + 1 < L
      · by_cases h3 : σ ⟨i + 1, h2⟩ = true
        · exact Or.inl ⟨h1, h2, h3⟩
        · exact Or.inr (Or.inr (Or.inr ⟨h2, by simpa using h3⟩))
      · exact Or.inr (Or.inr (Or.inl h2))
    · exact Or.inr (Or.inl (by simpa using h1))
  have hBcard : B.card ≤ 1 := by
    refine Finset.card_le_one.2 fun x hx y hy => ?_
    simp only [hB, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
    exact Fin.ext (by omega)
  have hPcard : P.card ≤ Z.card := by
    refine Finset.card_le_card_of_injOn
      (fun i : Fin L => if h : (i : ℕ) + 1 < L then (⟨i + 1, h⟩ : Fin L) else i) ?_ ?_
    · intro i hi
      have hi' := hi
      simp only [hP, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hi'
      obtain ⟨h, hσ⟩ := hi'
      simp only [hZ, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq, h,
        ↓reduceDIte]
      exact hσ
    · intro x hx y hy hxy
      have hx' := hx
      have hy' := hy
      simp only [hP, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hx' hy'
      obtain ⟨h1, -⟩ := hx'
      obtain ⟨h2, -⟩ := hy'
      simp only [h1, h2, ↓reduceDIte, Fin.mk.injEq] at hxy
      exact Fin.ext (by omega)
  have hcard : L ≤ G.card + (Z.card + (B.card + P.card)) := by
    calc L = (Finset.univ : Finset (Fin L)).card := by simp
      _ ≤ (G ∪ (Z ∪ (B ∪ P))).card := Finset.card_le_card hcover
      _ ≤ G.card + (Z ∪ (B ∪ P)).card := Finset.card_union_le _ _
      _ ≤ G.card + (Z.card + (B ∪ P).card) := by
          gcongr; exact Finset.card_union_le _ _
      _ ≤ G.card + (Z.card + (B.card + P.card)) := by
          gcongr; exact Finset.card_union_le _ _
  have hGa : adjOnes σ = G.card := rfl
  have hZa : zeros σ = Z.card := rfl
  omega

/-- the generating identity for sums over binary patterns -/
lemma sum_prod_ite_bool {L : ℕ} (x y : Fin L → ℝ) :
    ∑ σ : Fin L → Bool, ∏ i, (if σ i then x i else y i) = ∏ i, (x i + y i) := by
  have h := Finset.prod_univ_sum (fun _ : Fin L => (Finset.univ : Finset Bool))
    (fun i b => if b then x i else y i)
  simp only [Fintype.piFinset_univ, Fintype.sum_bool, ite_true, Bool.false_eq_true, ite_false] at h
  exact h.symm

private lemma sum_zeros_mul_prod {L : ℕ} (x : Fin L → ℝ) :
    ∑ σ : Fin L → Bool, (zeros σ : ℝ) * ∏ i, (if σ i then x i else 1 - x i) =
      ∑ i, (1 - x i) := by
  classical
  have hz : ∀ σ : Fin L → Bool, (zeros σ : ℝ) = ∑ i, (if σ i = false then (1 : ℝ) else 0) := by
    intro σ
    rw [zeros, Finset.card_filter, Nat.cast_sum]
    exact Finset.sum_congr rfl fun i _ => by split_ifs <;> simp
  simp_rw [hz, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i₀ _ => ?_
  have hterm : ∀ σ : Fin L → Bool,
      (if σ i₀ = false then (1 : ℝ) else 0) * ∏ i, (if σ i then x i else 1 - x i) =
        ∏ i, (if σ i then Function.update x i₀ 0 i else 1 - x i) := by
    intro σ
    by_cases h : σ i₀ = false
    · simp only [h, ↓reduceIte, one_mul]
      refine Finset.prod_congr rfl fun i _ => ?_
      by_cases hi : i = i₀
      · subst hi; simp [h]
      · rw [Function.update_of_ne hi]
    · have h' : σ i₀ = true := by simpa using h
      have e1 : (if σ i₀ = false then (1 : ℝ) else 0) = 0 := by simp [h']
      rw [e1, zero_mul]
      symm
      refine Finset.prod_eq_zero (i := i₀) (Finset.mem_univ i₀) ?_
      simp [h']
  simp_rw [hterm]
  rw [sum_prod_ite_bool, Finset.prod_eq_single i₀]
  · simp
  · intro i _ hi
    rw [Function.update_of_ne hi]; ring
  · intro h; exact absurd (Finset.mem_univ _) h

section Weights

variable (ρ : Measure Ω) [IsFiniteMeasure ρ] {E : Set Ω} {L : ℕ} (s : Fin L → Ω → ℝ)

private lemma measurable_patProd (hs : ∀ i, Measurable (s i)) (σ : Fin L → Bool) :
    Measurable fun ω => ∏ i, (if σ i then s i ω else 1 - s i ω) := by
  refine Finset.measurable_prod _ fun i _ => ?_
  by_cases h : σ i = true
  · simpa [h] using hs i
  · have h' : σ i = false := by simpa using h
    simp only [h', Bool.false_eq_true, ↓reduceIte]
    exact measurable_const.sub (hs i)

omit [MeasurableSpace Ω] in
private lemma patProd_mem_Icc (hs01 : ∀ i ω, s i ω ∈ Set.Icc (0 : ℝ) 1) (σ : Fin L → Bool)
    (ω : Ω) : (∏ i, (if σ i then s i ω else 1 - s i ω)) ∈ Set.Icc (0 : ℝ) 1 := by
  have h : ∀ i, (if σ i then s i ω else 1 - s i ω) ∈ Set.Icc (0 : ℝ) 1 := by
    intro i
    have := hs01 i ω
    split_ifs
    · exact this
    · exact ⟨by linarith [this.2], by linarith [this.1]⟩
  exact ⟨Finset.prod_nonneg fun i _ => (h i).1,
    Finset.prod_le_one₀ (fun i _ => (h i).1) fun i _ => (h i).2⟩

private lemma integrable_patProd (hs : ∀ i, Measurable (s i))
    (hs01 : ∀ i ω, s i ω ∈ Set.Icc (0 : ℝ) 1) (σ : Fin L → Bool) :
    Integrable (fun ω => ∏ i, (if σ i then s i ω else 1 - s i ω)) (ρ.restrict E) :=
  Integrable.of_mem_Icc 0 1 (measurable_patProd s hs σ).aemeasurable
    (Filter.Eventually.of_forall fun ω => patProd_mem_Icc s hs01 σ ω)

omit [IsFiniteMeasure ρ] in
/-- the weight of a pattern is nonnegative -/
lemma patWeight_nonneg (hs01 : ∀ i ω, s i ω ∈ Set.Icc (0 : ℝ) 1) (σ : Fin L → Bool) :
    0 ≤ patWeight ρ E s σ :=
  integral_nonneg fun ω => (patProd_mem_Icc s hs01 σ ω).1

end Weights

/-- the weights sum to the mass of `E` -/
lemma sum_patWeight (ρ : Measure Ω) [IsFiniteMeasure ρ] {E : Set Ω} (hE : MeasurableSet E)
    {L : ℕ} (s : Fin L → Ω → ℝ) (hs : ∀ i, Measurable (s i))
    (hs01 : ∀ i ω, s i ω ∈ Set.Icc (0 : ℝ) 1) :
    ∑ σ, patWeight ρ E s σ = (ρ E).toReal := by
  have _ := hE
  simp only [patWeight]
  rw [← integral_finsetSum _ fun σ _ => integrable_patProd ρ s hs hs01 σ]
  have h : ∀ ω, ∑ σ : Fin L → Bool, ∏ i, (if σ i then s i ω else 1 - s i ω) = 1 := by
    intro ω
    rw [sum_prod_ite_bool (fun i => s i ω) (fun i => 1 - s i ω)]
    exact Finset.prod_eq_one fun i _ => by ring
  simp_rw [h]
  rw [setIntegral_const, smul_eq_mul, mul_one, measureReal_def]

/-- the mean number of misses -/
lemma sum_zeros_mul_patWeight (ρ : Measure Ω) [IsFiniteMeasure ρ] {E : Set Ω}
    (hE : MeasurableSet E) {L : ℕ} (s : Fin L → Ω → ℝ) (hs : ∀ i, Measurable (s i))
    (hs01 : ∀ i ω, s i ω ∈ Set.Icc (0 : ℝ) 1) :
    ∑ σ, (zeros σ : ℝ) * patWeight ρ E s σ = ∑ i, ∫ ω in E, (1 - s i ω) ∂ρ := by
  have _ := hE
  simp only [patWeight]
  simp_rw [← integral_const_mul]
  rw [← integral_finsetSum _ fun σ _ => (integrable_patProd ρ s hs hs01 σ).const_mul _]
  simp_rw [sum_zeros_mul_prod]
  refine integral_finsetSum _ fun i _ => ?_
  exact Integrable.of_mem_Icc 0 1 (measurable_const.sub (hs i)).aemeasurable
    (Filter.Eventually.of_forall fun ω =>
      ⟨by linarith [(hs01 i ω).2], by linarith [(hs01 i ω).1]⟩)

/-- Jensen's inequality for finitely many weights of total mass `p₀`: the finite core of
`pattern_average` -/
private lemma exp_le_card_mul {ι : Type*} [Fintype ι] (w m : ι → ℝ) {p₀ C' t A S : ℝ}
    (hp : 0 < p₀) (hw0 : ∀ σ, 0 ≤ w σ) (hsum : ∑ σ, w σ = p₀)
    (hmean : ∑ σ, m σ * w σ = S) (hw : ∀ σ, w σ ≤ C' * Real.exp (t * m σ - A)) :
    Real.exp (A - t * S / p₀) ≤ Fintype.card ι * (C' / p₀) := by
  have hJ : Real.exp (∑ σ, (w σ / p₀) • (A - t * m σ)) ≤
      ∑ σ, (w σ / p₀) • Real.exp (A - t * m σ) :=
    convexOn_exp.map_sum_le (fun σ _ => div_nonneg (hw0 σ) hp.le)
      (by rw [← Finset.sum_div, hsum, div_self hp.ne']) (fun σ _ => Set.mem_univ _)
  have hexpo : ∑ σ, (w σ / p₀) • (A - t * m σ) = A - t * S / p₀ := by
    simp only [smul_eq_mul]
    have h1 : ∀ σ : ι, w σ / p₀ * (A - t * m σ) = A * (w σ / p₀) - t / p₀ * (m σ * w σ) := by
      intro σ; field_simp
    simp_rw [h1]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.sum_div, hsum,
      hmean, div_self hp.ne']
    ring
  have hterm : ∀ σ, (w σ / p₀) • Real.exp (A - t * m σ) ≤ C' / p₀ := by
    intro σ
    rw [smul_eq_mul, div_mul_eq_mul_div]
    refine div_le_div_of_nonneg_right ?_ hp.le
    calc w σ * Real.exp (A - t * m σ)
        ≤ C' * Real.exp (t * m σ - A) * Real.exp (A - t * m σ) :=
          mul_le_mul_of_nonneg_right (hw σ) (Real.exp_pos _).le
      _ = C' := by rw [mul_assoc, ← Real.exp_add]; simp
  rw [← hexpo]
  refine hJ.trans ((Finset.sum_le_sum fun σ _ => hterm σ).trans_eq ?_)
  simp [Finset.sum_const, Finset.card_univ]

/-- **averaging over patterns** (Jensen) -/
theorem pattern_average (ρ : Measure Ω) [IsFiniteMeasure ρ] {E : Set Ω} (hE : MeasurableSet E)
    (hp : 0 < (ρ E).toReal) {L : ℕ} (s : Fin L → Ω → ℝ) (hs : ∀ i, Measurable (s i))
    (hs01 : ∀ i ω, s i ω ∈ Set.Icc (0 : ℝ) 1) {C' t A : ℝ} (hC' : 0 < C') (ht : 0 ≤ t)
    (hw : ∀ σ, patWeight ρ E s σ ≤ C' * Real.exp (t * zeros σ - A)) :
    (ρ E).toReal * (A - L * Real.log 2) ≤
      t * ∑ i, ∫ ω in E, (1 - s i ω) ∂ρ + (ρ E).toReal * Real.log (C' / (ρ E).toReal) := by
  have _ := ht
  have hbound := exp_le_card_mul (fun σ => patWeight ρ E s σ) (fun σ => (zeros σ : ℝ)) hp
    (fun σ => patWeight_nonneg ρ s hs01 σ) (sum_patWeight ρ hE s hs hs01)
    (sum_zeros_mul_patWeight ρ hE s hs hs01) hw
  have hcard : (Fintype.card (Fin L → Bool) : ℝ) = 2 ^ L := by simp
  rw [hcard] at hbound
  have hpos : 0 < (2 : ℝ) ^ L * (C' / (ρ E).toReal) := by positivity
  have hlog := (Real.le_log_iff_exp_le hpos).2 hbound
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow] at hlog
  have h1 := mul_le_mul_of_nonneg_left hlog hp.le
  have e : (ρ E).toReal * (A - t * (∑ i, ∫ ω in E, (1 - s i ω) ∂ρ) / (ρ E).toReal) =
      (ρ E).toReal * A - t * ∑ i, ∫ ω in E, (1 - s i ω) ∂ρ := by
    field_simp
  rw [e] at h1
  linarith

/-- the bound for one offset, from the pattern bound in the paper's form -/
theorem offset_bound (ρ : Measure Ω) [IsFiniteMeasure ρ] {E : Set Ω} (hE : MeasurableSet E)
    (hp : 0 < (ρ E).toReal) {L : ℕ} (s : Fin L → Ω → ℝ) (hs : ∀ i, Measurable (s i))
    (hs01 : ∀ i ω, s i ω ∈ Set.Icc (0 : ℝ) 1) {Cs a b h : ℝ} (hCs : 0 < Cs) (ha : 0 < a)
    (hb : 0 ≤ b) (hh : 0 < h) (j : (Fin L → Bool) → ℝ) (hj : ∀ σ, j σ ≤ h * L)
    (hw : ∀ σ, patWeight ρ E s σ ≤
      Cs * Real.exp (-(a * h * adjOnes σ) + b * (j σ - adjOnes σ * h))) :
    (ρ E).toReal * (a * h * L - L * Real.log 2) ≤
      2 * (a + b) * h * ∑ i, ∫ ω in E, (1 - s i ω) ∂ρ +
        (ρ E).toReal * Real.log (Cs * Real.exp ((a + b) * h) / (ρ E).toReal) := by
  refine pattern_average ρ hE hp s hs hs01 (C' := Cs * Real.exp ((a + b) * h))
    (t := 2 * (a + b) * h) (A := a * h * L) (by positivity) (by positivity) fun σ => ?_
  refine (hw σ).trans ?_
  rw [mul_assoc Cs, ← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hCs.le
  have hL : (L : ℝ) ≤ adjOnes σ + 1 + 2 * zeros σ := by exact_mod_cast le_adjOnes_add σ
  have h1 : a * h * (L - adjOnes σ) ≤ a * h * (1 + 2 * zeros σ) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have h3 : h * (L - adjOnes σ) ≤ h * (1 + 2 * zeros σ) :=
    mul_le_mul_of_nonneg_left (by linarith) hh.le
  have h2 : b * (j σ - adjOnes σ * h) ≤ b * (h * (1 + 2 * zeros σ)) := by
    refine mul_le_mul_of_nonneg_left ?_ hb
    have := hj σ
    linarith
  linarith

/-- the inequality `(*)` for `L` sites per offset, `L * h ≤ N` -/
theorem averaged_counting_of_le (ρ : Measure Ω) [IsFiniteMeasure ρ] {E : Set Ω}
    (hE : MeasurableSet E) (hp : 0 < (ρ E).toReal) (N h L : ℕ) (hh : 0 < h) (hLN : L * h ≤ N)
    (s : ℕ → Ω → ℝ) (hs : ∀ j, Measurable (s j)) (hs01 : ∀ j ω, s j ω ∈ Set.Icc (0 : ℝ) 1)
    {Cs a b : ℝ} (hCs : 0 < Cs) (ha : 0 < a) (hb : 0 ≤ b)
    (j : ℕ → (Fin L → Bool) → ℝ) (hj : ∀ r σ, j r σ ≤ h * L)
    (hw : ∀ r ∈ Finset.Icc 1 h, ∀ σ : Fin L → Bool,
      patWeight ρ E (fun i => s (r + i * h)) σ ≤
        Cs * Real.exp (-(a * h * adjOnes σ) + b * (j r σ - adjOnes σ * h))) :
    (ρ E).toReal * (a * h - Real.log 2) * L ≤
      2 * (a + b) * ∑ j ∈ Finset.Icc 1 N, ∫ ω in E, (1 - s j ω) ∂ρ +
        (ρ E).toReal * Real.log (Cs * Real.exp ((a + b) * h) / (ρ E).toReal) := by
  classical
  have hhR : (0 : ℝ) < h := by exact_mod_cast hh
  have hF0 : ∀ j, 0 ≤ ∫ ω in E, (1 - s j ω) ∂ρ := fun j =>
    integral_nonneg fun ω => sub_nonneg.2 (hs01 j ω).2
  -- the bound for each offset
  have hoff : ∀ r ∈ Finset.Icc 1 h,
      (ρ E).toReal * (a * h * L - L * Real.log 2) ≤
        2 * (a + b) * h * ∑ i : Fin L, ∫ ω in E, (1 - s (r + i * h) ω) ∂ρ +
          (ρ E).toReal * Real.log (Cs * Real.exp ((a + b) * h) / (ρ E).toReal) := fun r hr =>
    offset_bound ρ hE hp (fun i : Fin L => s (r + i * h)) (fun i => hs _) (fun i ω => hs01 _ ω)
      hCs ha hb hhR (j r) (hj r) (hw r hr)
  have hsum := Finset.sum_le_sum hoff
  rw [Finset.sum_const, Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc,
    ← Finset.mul_sum] at hsum
  simp only [add_tsub_cancel_right, nsmul_eq_mul] at hsum
  -- the sites of different offsets are disjoint
  have hsites : ∑ r ∈ Finset.Icc 1 h, ∑ i : Fin L, ∫ ω in E, (1 - s (r + i * h) ω) ∂ρ ≤
      ∑ j ∈ Finset.Icc 1 N, ∫ ω in E, (1 - s j ω) ∂ρ := by
    rw [← Finset.sum_product' (Finset.Icc 1 h) (Finset.univ : Finset (Fin L))
      (fun r i => ∫ ω in E, (1 - s (r + i * h) ω) ∂ρ)]
    have hinj : Set.InjOn (fun p : ℕ × Fin L => p.1 + (p.2 : ℕ) * h)
        ((Finset.Icc 1 h ×ˢ (Finset.univ : Finset (Fin L)) : Finset (ℕ × Fin L)) :
          Set (ℕ × Fin L)) := by
      intro x hx y hy hxy
      simp only [Finset.coe_product, Finset.coe_Icc, Finset.coe_univ, Set.mem_prod, Set.mem_Icc,
        Set.mem_univ, and_true] at hx hy
      simp only at hxy
      have hi : (x.2 : ℕ) = y.2 := by
        rcases lt_trichotomy (x.2 : ℕ) (y.2 : ℕ) with hlt | heq | hgt
        · have := Nat.mul_le_mul_right h (Nat.succ_le_of_lt hlt)
          rw [Nat.succ_mul] at this
          omega
        · exact heq
        · have := Nat.mul_le_mul_right h (Nat.succ_le_of_lt hgt)
          rw [Nat.succ_mul] at this
          omega
      have hr : x.1 = y.1 := by rw [hi] at hxy; omega
      exact Prod.ext hr (Fin.ext hi)
    rw [← Finset.sum_image (s := Finset.Icc 1 h ×ˢ (Finset.univ : Finset (Fin L)))
      (g := fun p : ℕ × Fin L => p.1 + (p.2 : ℕ) * h)
      (f := fun j => ∫ ω in E, (1 - s j ω) ∂ρ) hinj]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun j _ _ => hF0 j
    intro j hj
    simp only [Finset.mem_image, Finset.mem_product, Finset.mem_Icc, Finset.mem_univ,
      and_true] at hj
    obtain ⟨⟨r, i⟩, ⟨hr1, hr2⟩, rfl⟩ := hj
    have hi : (i : ℕ) * h + h ≤ L * h := by
      have := Nat.mul_le_mul_right h (Nat.succ_le_of_lt i.2)
      rwa [Nat.succ_mul] at this
    simp only [Finset.mem_Icc]
    constructor <;> omega
  have hD : 0 ≤ 2 * (a + b) * h := by positivity
  have h1 := mul_le_mul_of_nonneg_left hsites hD
  have key : (h : ℝ) * ((ρ E).toReal * (a * h - Real.log 2) * L) ≤
      h * (2 * (a + b) * ∑ j ∈ Finset.Icc 1 N, ∫ ω in E, (1 - s j ω) ∂ρ +
        (ρ E).toReal * Real.log (Cs * Real.exp ((a + b) * h) / (ρ E).toReal)) := by
    linarith
  exact le_of_mul_le_mul_left key hhR

/-- **Lemma 9.7 (averaged counting), inequality (*)**: all offsets `r = 1, …, h` -/
theorem averaged_counting (ρ : Measure Ω) [IsFiniteMeasure ρ] {E : Set Ω} (hE : MeasurableSet E)
    (hp : 0 < (ρ E).toReal) (N h : ℕ) (hh : 0 < h) (s : ℕ → Ω → ℝ) (hs : ∀ j, Measurable (s j))
    (hs01 : ∀ j ω, s j ω ∈ Set.Icc (0 : ℝ) 1) {Cs a b : ℝ} (hCs : 0 < Cs) (ha : 0 < a)
    (hb : 0 ≤ b) (j : ℕ → (Fin (N / h) → Bool) → ℝ) (hj : ∀ r σ, j r σ ≤ h * (N / h : ℕ))
    (hw : ∀ r ∈ Finset.Icc 1 h, ∀ σ : Fin (N / h) → Bool,
      patWeight ρ E (fun i => s (r + i * h)) σ ≤
        Cs * Real.exp (-(a * h * adjOnes σ) + b * (j r σ - adjOnes σ * h))) :
    (ρ E).toReal * (a * h - Real.log 2) * (N / h : ℕ) ≤
      2 * (a + b) * ∑ j ∈ Finset.Icc 1 N, ∫ ω in E, (1 - s j ω) ∂ρ +
        (ρ E).toReal * Real.log (Cs * Real.exp ((a + b) * h) / (ρ E).toReal) :=
  averaged_counting_of_le ρ hE hp N h (N / h) hh (Nat.div_mul_le_self N h) s hs hs01 hCs ha hb
    j hj hw

/-- the liminf form -/
theorem liminf_mean_loss_ge {p₀ a b K : ℝ} {h : ℕ} (hh : 0 < h) (hp : 0 < p₀) (hab : 0 < a + b)
    (x : ℕ → ℝ) (hx : ∀ N, 0 ≤ x N)
    (hineq : ∀ N : ℕ, 1 ≤ N →
      p₀ * (a * h - Real.log 2) * (N / h : ℕ) ≤ 2 * (a + b) * (N * x N) + K) :
    ∀ ε > 0, ∀ᶠ N : ℕ in Filter.atTop,
      p₀ * (a - Real.log 2 / h) / (2 * (a + b)) - ε ≤ x N := by
  intro ε hε
  have hhR : (0 : ℝ) < h := by exact_mod_cast hh
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = p₀ * (a * h - Real.log 2) := ⟨_, rfl⟩
  rw [← hc] at hineq
  have hT : p₀ * (a - Real.log 2 / h) / (2 * (a + b)) = c / (h * (2 * (a + b))) := by
    rw [hc]; field_simp
  rw [hT]
  rcases le_or_gt c 0 with hc0 | hc0
  · refine Filter.Eventually.of_forall fun N => ?_
    have h1 : c / (h * (2 * (a + b))) ≤ 0 := div_nonpos_of_nonpos_of_nonneg hc0 (by positivity)
    linarith [hx N]
  · obtain ⟨N₀, hN₀⟩ := exists_nat_gt ((c + K) / (2 * (a + b) * ε))
    filter_upwards [Filter.eventually_ge_atTop (max N₀ 1)] with N hN
    have hN1 : 1 ≤ N := le_trans (le_max_right _ _) hN
    have hNN : N₀ ≤ N := le_trans (le_max_left _ _) hN
    have hNR : (0 : ℝ) < N := by exact_mod_cast hN1
    have hfloor : (N : ℝ) / h - 1 ≤ ((N / h : ℕ) : ℝ) := by
      have h1 : N < (N / h + 1) * h := by
        have e1 := Nat.div_add_mod N h
        have e2 := Nat.mod_lt N hh
        have e3 : (N / h + 1) * h = h * (N / h) + h := by ring
        omega
      have h2 : (N : ℝ) < (((N / h : ℕ) : ℝ) + 1) * h := by exact_mod_cast h1
      rw [sub_le_iff_le_add, div_le_iff₀ hhR]
      exact h2.le
    have h4 : c * ((N : ℝ) / h - 1) ≤ 2 * (a + b) * (N * x N) + K :=
      le_trans (mul_le_mul_of_nonneg_left hfloor hc0.le) (hineq N hN1)
    have h5 : c + K < 2 * (a + b) * ε * N := by
      have h6 : (c + K) / (2 * (a + b) * ε) < N := lt_of_lt_of_le hN₀ (by exact_mod_cast hNN)
      rwa [div_lt_iff₀ (by positivity), mul_comm] at h6
    rw [sub_le_iff_le_add, div_le_iff₀ (by positivity)]
    have h7 : c * (N / h) < 2 * (a + b) * N * (x N + ε) := by nlinarith
    have h8 : c * ((N : ℝ) / h) * h = c * N := by field_simp
    have h9 : c * N < (x N + ε) * (h * (2 * (a + b))) * N := by
      have := mul_lt_mul_of_pos_right h7 hhR
      rw [h8] at this
      linarith
    exact (lt_of_mul_lt_mul_right h9 hNR.le).le

/-- summing down the tree of histories, with the nodes indexed by natural numbers -/
theorem tsum_tree_le_nat {O : Type*} (n : ℕ) (d : (i : ℕ) → (Fin i → O) → O → ENNReal)
    (M : ℕ → ENNReal) (hd : ∀ i pre, ∑' o, d i pre o ≤ M i) :
    ∑' η : Fin n → O, ∏ i : Fin n, d i (fun k => η ⟨k, k.2.trans i.2⟩) (η i) ≤
      ∏ i : Fin n, M i := by
  induction n with
  | zero => simp
  | succ n ih =>
    let e : O × (Fin n → O) ≃ (Fin (n + 1) → O) := Fin.snocEquiv fun _ => O
    have hs : ∀ (o : O) (η' : Fin n → O) (k : ℕ) (hk : k < n) (hk' : k < n + 1),
        e (o, η') ⟨k, hk'⟩ = η' ⟨k, hk⟩ := fun o η' k hk hk' =>
      Fin.snoc_castSucc (α := fun _ => O) (x := o) (p := η') (i := ⟨k, hk⟩)
    have hl : ∀ (o : O) (η' : Fin n → O), e (o, η') (Fin.last n) = o := fun o η' =>
      Fin.snoc_last (α := fun _ => O) (x := o) (p := η')
    have hstep : ∀ (η' : Fin n → O) (o : O),
        ∏ i : Fin (n + 1), d i (fun k => e (o, η') ⟨k, k.2.trans i.2⟩) (e (o, η') i) =
          (∏ i : Fin n, d i (fun k => η' ⟨k, k.2.trans i.2⟩) (η' i)) * d n η' o := by
      intro η' o
      rw [Fin.prod_univ_castSucc]
      congr 1
      · refine Finset.prod_congr rfl fun i _ => ?_
        have h1 : (fun k : Fin (i : ℕ) => e (o, η') ⟨k, k.2.trans (Nat.lt_succ_of_lt i.2)⟩) =
            fun k : Fin (i : ℕ) => η' ⟨k, k.2.trans i.2⟩ := funext fun k => hs o η' k _ _
        have h2 : e (o, η') (Fin.castSucc i) = η' i := hs o η' i i.2 _
        rw [h2]
        exact congrArg (fun pre => d (i : ℕ) pre (η' i)) h1
      · have h1 : (fun k : Fin n => e (o, η') ⟨k, k.2.trans (Nat.lt_succ_self n)⟩) = η' :=
          funext fun k => hs o η' k k.2 _
        rw [hl]
        exact congrArg (fun pre => d n pre o) h1
    rw [← e.tsum_eq, tsum_prod', tsum_comm]
    simp_rw [hstep, ENNReal.tsum_mul_left]
    calc ∑' η' : Fin n → O,
          (∏ i : Fin n, d i (fun k => η' ⟨k, k.2.trans i.2⟩) (η' i)) * ∑' o, d n η' o
        ≤ ∑' η' : Fin n → O,
          (∏ i : Fin n, d i (fun k => η' ⟨k, k.2.trans i.2⟩) (η' i)) * M n :=
          tsum_le_tsum fun η' => by gcongr; exact hd n η'
      _ = (∑' η' : Fin n → O, ∏ i : Fin n, d i (fun k => η' ⟨k, k.2.trans i.2⟩) (η' i)) * M n :=
          ENNReal.tsum_mul_right
      _ ≤ (∏ i : Fin n, M i) * M n := by gcongr
      _ = ∏ i : Fin (n + 1), M i := (Fin.prod_univ_castSucc (fun i : Fin (n + 1) => M i)).symm

/-- **summing down the tree of histories**: if at every node the outgoing weights sum to at most
the step bound, the sum over histories of length `n` of the products of the weights is at most
the product of the step bounds -/
theorem tsum_tree_le {O : Type*} (n : ℕ) (d : (i : Fin n) → (Fin i → O) → O → ENNReal)
    (M : Fin n → ENNReal) (hd : ∀ i pre, ∑' o, d i pre o ≤ M i) :
    ∑' η : Fin n → O, ∏ i : Fin n, d i (fun k => η ⟨k, k.2.trans i.2⟩) (η i) ≤ ∏ i, M i := by
  have h := tsum_tree_le_nat n (fun i pre o => if h : i < n then d ⟨i, h⟩ pre o else 0)
    (fun i => if h : i < n then M ⟨i, h⟩ else 0) (fun i pre => by
      by_cases h : i < n
      · simp only [h, ↓reduceDIte]
        exact hd ⟨i, h⟩ pre
      · simp [h])
  simp only [Fin.is_lt, ↓reduceDIte] at h
  exact h

end RationalBilliards
