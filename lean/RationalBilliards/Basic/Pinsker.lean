/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-!
# Entropy, Kullback–Leibler divergence and Pinsker's inequality for finite probability vectors

`entropy p = ∑ a, negMulLog (p a)` lies between `0` and `log (card α)`; `klDiv p q ≥ 0` (Gibbs);
**Pinsker's inequality** `2 * tvDist p q ^ 2 ≤ klDiv p q` (`two_mul_tvDist_sq_le_klDiv`). Used for
Lemma 8.2.
-/

namespace RationalBilliards

open Finset Real

/-- probability vectors on a finite type -/
def IsPmf {α : Type*} [Fintype α] (p : α → ℝ) : Prop := (∀ a, 0 ≤ p a) ∧ ∑ a, p a = 1

/-- Shannon entropy (natural units) -/
noncomputable def entropy {α : Type*} [Fintype α] (p : α → ℝ) : ℝ := ∑ a, Real.negMulLog (p a)

/-- Kullback–Leibler divergence `∑ p log (p / q)` (with `0 log (0/q) = 0`) -/
noncomputable def klDiv {α : Type*} [Fintype α] (p q : α → ℝ) : ℝ :=
  ∑ a, p a * Real.log (p a / q a)

/-- total variation distance `½ ∑ |p - q|` -/
noncomputable def tvDist {α : Type*} [Fintype α] (p q : α → ℝ) : ℝ := (∑ a, |p a - q a|) / 2

/-- An entry of a probability vector is at most one. -/
lemma IsPmf.le_one {α : Type*} [Fintype α] {p : α → ℝ} (hp : IsPmf p) (a : α) : p a ≤ 1 :=
  hp.2 ▸ single_le_sum (fun b _ => hp.1 b) (mem_univ a)

/-! ### Entropy and Gibbs' inequality -/

lemma entropy_nonneg {α : Type*} [Fintype α] {p : α → ℝ} (hp : IsPmf p) : 0 ≤ entropy p :=
  sum_nonneg fun a _ => negMulLog_nonneg (hp.1 a) (hp.le_one a)

/-- The basic termwise bound behind Gibbs' inequality: `p - q ≤ p log (p / q)`. -/
private lemma sub_le_mul_log_div {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hac : q = 0 → p = 0) :
    p - q ≤ p * Real.log (p / q) := by
  rcases hp.eq_or_lt with rfl | hp'
  · simpa using hq
  · have hq' : 0 < q := hq.lt_of_ne' fun h => hp'.ne' (hac h)
    have h := Real.log_le_sub_one_of_pos (div_pos hq' hp')
    have h2 : Real.log (p / q) = -Real.log (q / p) := by
      rw [← Real.log_inv, inv_div]
    have h3 : p * Real.log (q / p) ≤ p * (q / p - 1) := mul_le_mul_of_nonneg_left h hp
    have h4 : p * (q / p - 1) = q - p := by field_simp
    rw [h2]
    linarith

/-- Gibbs' inequality, for `p` absolutely continuous with respect to `q` -/
theorem klDiv_nonneg {α : Type*} [Fintype α] {p q : α → ℝ} (hp : IsPmf p) (hq : IsPmf q)
    (hac : ∀ a, q a = 0 → p a = 0) : 0 ≤ klDiv p q := by
  have h : ∑ a, (p a - q a) ≤ klDiv p q :=
    sum_le_sum fun a _ => sub_le_mul_log_div (hp.1 a) (hq.1 a) (hac a)
  rw [sum_sub_distrib, hp.2, hq.2] at h
  linarith

lemma entropy_le_log_card {α : Type*} [Fintype α] [Nonempty α] {p : α → ℝ} (hp : IsPmf p) :
    entropy p ≤ Real.log (Fintype.card α) := by
  have hn : (0 : ℝ) < Fintype.card α := by exact_mod_cast Fintype.card_pos
  have hu : IsPmf (fun _ : α => ((Fintype.card α : ℝ))⁻¹) := by
    refine ⟨fun _ => (inv_pos.2 hn).le, ?_⟩
    simp [hn.ne']
  have h := klDiv_nonneg hp hu fun a ha => absurd ha (inv_pos.2 hn).ne'
  have hkl : klDiv p (fun _ : α => ((Fintype.card α : ℝ))⁻¹) =
      Real.log (Fintype.card α) - entropy p := by
    have hterm : ∀ a, p a * Real.log (p a / ((Fintype.card α : ℝ))⁻¹) =
        p a * Real.log (Fintype.card α) - Real.negMulLog (p a) := by
      intro a
      rcases eq_or_ne (p a) 0 with h0 | h0
      · simp [h0]
      · rw [div_inv_eq_mul, Real.log_mul h0 hn.ne', Real.negMulLog]
        ring
    simp only [klDiv, hterm, sum_sub_distrib, ← sum_mul, hp.2, one_mul, entropy]
  linarith

/-! ### Pinsker's inequality -/

/-- The derivative of `log x + 1 / (4 x) + 27 / (4 (x + 2))` is `(x - 1)³ / (x² (x + 2)²)`. -/
private lemma hasDerivAt_pinskerAux {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun y : ℝ => Real.log y + 1 / 4 * y⁻¹ + 27 / 4 * (y + 2)⁻¹)
      ((x - 1) ^ 3 / (x ^ 2 * (x + 2) ^ 2)) x := by
  have hx2 : x + 2 ≠ 0 := by positivity
  have h1 := Real.hasDerivAt_log hx.ne'
  have h2 := (hasDerivAt_inv hx.ne').const_mul (1 / 4 : ℝ)
  have h3 := (((hasDerivAt_id x).add_const (2 : ℝ)).inv hx2).const_mul (27 / 4 : ℝ)
  have h := (h1.add h2).add h3
  simp only [id_eq] at h
  convert h using 1
  field_simp
  ring

/-- The scalar inequality behind Pinsker: `log x + 1 / (4 x) + 27 / (4 (x + 2))` is minimal at
`x = 1`. -/
private lemma pinskerAux_ge {x : ℝ} (hx : 0 < x) :
    5 / 2 ≤ Real.log x + 1 / 4 * x⁻¹ + 27 / 4 * (x + 2)⁻¹ := by
  have h1 : Real.log 1 + 1 / 4 * (1 : ℝ)⁻¹ + 27 / 4 * ((1 : ℝ) + 2)⁻¹ = 5 / 2 := by norm_num
  rcases le_total 1 x with h | h
  · have hmono : MonotoneOn (fun y : ℝ => Real.log y + 1 / 4 * y⁻¹ + 27 / 4 * (y + 2)⁻¹)
        (Set.Ici 1) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 1)
        (f' := fun y => (y - 1) ^ 3 / (y ^ 2 * (y + 2) ^ 2))
        (fun y hy => (hasDerivAt_pinskerAux
          (lt_of_lt_of_le one_pos hy)).continuousAt.continuousWithinAt)
        (fun y hy => (hasDerivAt_pinskerAux
          (lt_of_lt_of_le one_pos (interior_subset hy))).hasDerivWithinAt) ?_
      intro y hy
      rw [interior_Ici, Set.mem_Ioi] at hy
      have : 0 ≤ y - 1 := by linarith
      positivity
    have := hmono (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 h) h
    simp only at this
    linarith
  · have hanti : AntitoneOn (fun y : ℝ => Real.log y + 1 / 4 * y⁻¹ + 27 / 4 * (y + 2)⁻¹)
        (Set.Ioc 0 1) := by
      refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ioc 0 1)
        (f' := fun y => (y - 1) ^ 3 / (y ^ 2 * (y + 2) ^ 2))
        (fun y hy => (hasDerivAt_pinskerAux hy.1).continuousAt.continuousWithinAt)
        (fun y hy => (hasDerivAt_pinskerAux (interior_subset hy).1).hasDerivWithinAt) ?_
      intro y hy
      rw [interior_Ioc, Set.mem_Ioo] at hy
      have h0 : 0 ≤ (1 - y) ^ 3 / (y ^ 2 * (y + 2) ^ 2) := by
        have : 0 ≤ 1 - y := by linarith
        positivity
      have h3 : (y - 1) ^ 3 / (y ^ 2 * (y + 2) ^ 2) = -((1 - y) ^ 3 / (y ^ 2 * (y + 2) ^ 2)) := by
        ring
      rw [h3]
      linarith
    have := hanti (Set.mem_Ioc.2 ⟨hx, h⟩) (Set.mem_Ioc.2 ⟨one_pos, le_rfl⟩) h
    simp only at this
    linarith

/-- The termwise bound behind Pinsker's inequality:
`3 (p - q)² / (2 (p + 2 q)) ≤ p log (p / q) - p + q`. -/
private lemma pinsker_term {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hac : q = 0 → p = 0) :
    3 / 2 * ((p - q) ^ 2 / (p + 2 * q)) ≤ p * Real.log (p / q) - p + q := by
  rcases hq.eq_or_lt with rfl | hq'
  · simp [hac rfl]
  rcases hp.eq_or_lt with rfl | hp'
  · have h : 3 / 2 * ((0 - q) ^ 2 / (0 + 2 * q)) = 3 / 4 * q := by
      field_simp
      ring
    rw [h]
    simp only [zero_mul, zero_sub, neg_zero, zero_add]
    linarith
  · have h := pinskerAux_ge (div_pos hp' hq')
    have h2 : p * (5 / 2 - 1 / 4 * (p / q)⁻¹ - 27 / 4 * (p / q + 2)⁻¹) ≤ p * Real.log (p / q) :=
      mul_le_mul_of_nonneg_left (by linarith) hp
    have h3 : 3 / 2 * ((p - q) ^ 2 / (p + 2 * q)) =
        p * (5 / 2 - 1 / 4 * (p / q)⁻¹ - 27 / 4 * (p / q + 2)⁻¹) - p + q := by
      have : p + 2 * q ≠ 0 := by positivity
      have : p / q + 2 ≠ 0 := by positivity
      field_simp
      ring
    linarith

/-- **Pinsker's inequality**: `2 TV(p, q)² ≤ KL(p ‖ q)` -/
theorem two_mul_tvDist_sq_le_klDiv {α : Type*} [Fintype α] {p q : α → ℝ} (hp : IsPmf p)
    (hq : IsPmf q) (hac : ∀ a, q a = 0 → p a = 0) : 2 * tvDist p q ^ 2 ≤ klDiv p q := by
  -- Cauchy–Schwarz
  have hCS : (∑ a, |p a - q a|) ^ 2 ≤
      (∑ a, (p a - q a) ^ 2 / (p a + 2 * q a)) * ∑ a, (p a + 2 * q a) := by
    refine sum_sq_le_sum_mul_sum_of_sq_le_mul univ
      (fun a _ => div_nonneg (sq_nonneg _) ?_) (fun a _ => ?_) (fun a _ => ?_)
    · linarith [hp.1 a, hq.1 a]
    · linarith [hp.1 a, hq.1 a]
    · rw [sq_abs]
      rcases eq_or_ne (p a + 2 * q a) 0 with h0 | h0
      · have hq0 : q a = 0 := by linarith [hp.1 a, hq.1 a]
        have hp0 : p a = 0 := hac a hq0
        simp [hq0, hp0]
      · rw [div_mul_cancel₀ _ h0]
  have hsum : ∑ a, (p a + 2 * q a) = 3 := by
    rw [sum_add_distrib, ← mul_sum, hp.2, hq.2]
    norm_num
  -- the termwise bound, summed
  have hterm : ∑ a, 3 / 2 * ((p a - q a) ^ 2 / (p a + 2 * q a)) ≤
      ∑ a, (p a * Real.log (p a / q a) - p a + q a) :=
    sum_le_sum fun a _ => pinsker_term (hp.1 a) (hq.1 a) (hac a)
  rw [← mul_sum, sum_add_distrib, sum_sub_distrib, hp.2, hq.2] at hterm
  rw [hsum] at hCS
  simp only [tvDist, klDiv]
  nlinarith

/-! ### Mutual information -/

/-- first marginal of a joint probability vector -/
def marg₁ {α β : Type*} [Fintype β] (r : α × β → ℝ) : α → ℝ := fun a => ∑ b, r (a, b)

/-- second marginal of a joint probability vector -/
def marg₂ {α β : Type*} [Fintype α] (r : α × β → ℝ) : β → ℝ := fun b => ∑ a, r (a, b)

/-- mutual information of a joint probability vector -/
noncomputable def mutualInfo {α β : Type*} [Fintype α] [Fintype β] (r : α × β → ℝ) : ℝ :=
  klDiv r (fun x => marg₁ r x.1 * marg₂ r x.2)

lemma marg₁_nonneg {α β : Type*} [Fintype β] {r : α × β → ℝ} (hr : ∀ x, 0 ≤ r x) (a : α) :
    0 ≤ marg₁ r a :=
  sum_nonneg fun b _ => hr (a, b)

lemma marg₂_nonneg {α β : Type*} [Fintype α] {r : α × β → ℝ} (hr : ∀ x, 0 ≤ r x) (b : β) :
    0 ≤ marg₂ r b :=
  sum_nonneg fun a _ => hr (a, b)

lemma le_marg₁ {α β : Type*} [Fintype β] {r : α × β → ℝ} (hr : ∀ x, 0 ≤ r x) (a : α) (b : β) :
    r (a, b) ≤ marg₁ r a :=
  single_le_sum (f := fun b => r (a, b)) (fun b _ => hr (a, b)) (mem_univ b)

lemma le_marg₂ {α β : Type*} [Fintype α] {r : α × β → ℝ} (hr : ∀ x, 0 ≤ r x) (a : α) (b : β) :
    r (a, b) ≤ marg₂ r b :=
  single_le_sum (f := fun a => r (a, b)) (fun a _ => hr (a, b)) (mem_univ a)

/-- The first marginal of a probability vector is a probability vector. -/
lemma IsPmf.marg₁ {α β : Type*} [Fintype α] [Fintype β] {r : α × β → ℝ} (hr : IsPmf r) :
    IsPmf (marg₁ r) :=
  ⟨marg₁_nonneg hr.1, by simp only [RationalBilliards.marg₁, ← Fintype.sum_prod_type, hr.2]⟩

/-- The second marginal of a probability vector is a probability vector. -/
lemma IsPmf.marg₂ {α β : Type*} [Fintype α] [Fintype β] {r : α × β → ℝ} (hr : IsPmf r) :
    IsPmf (marg₂ r) :=
  ⟨marg₂_nonneg hr.1,
    by simp only [RationalBilliards.marg₂, ← Fintype.sum_prod_type_right, hr.2]⟩

/-- The product of two probability vectors is a probability vector. -/
lemma IsPmf.prod {α β : Type*} [Fintype α] [Fintype β] {p : α → ℝ} {q : β → ℝ} (hp : IsPmf p)
    (hq : IsPmf q) : IsPmf (fun x : α × β => p x.1 * q x.2) := by
  refine ⟨fun x => mul_nonneg (hp.1 _) (hq.1 _), ?_⟩
  rw [Fintype.sum_prod_type]
  simp only [← mul_sum, hq.2, mul_one, hp.2]

/-- A joint probability vector is absolutely continuous with respect to the product of its
marginals. -/
lemma eq_zero_of_marg_mul_eq_zero {α β : Type*} [Fintype α] [Fintype β] {r : α × β → ℝ}
    (hr : ∀ x, 0 ≤ r x) (x : α × β) (h : marg₁ r x.1 * marg₂ r x.2 = 0) : r x = 0 := by
  rcases mul_eq_zero.1 h with h | h
  · exact le_antisymm (h ▸ le_marg₁ hr x.1 x.2) (hr x)
  · exact le_antisymm (h ▸ le_marg₂ hr x.1 x.2) (hr x)

/-- `I(X;Y) = H(Y) - H(Y|X)`, written as `H(X) + H(Y) - H(X,Y)` -/
theorem mutualInfo_eq {α β : Type*} [Fintype α] [Fintype β] {r : α × β → ℝ} (hr : IsPmf r) :
    mutualInfo r = entropy (marg₁ r) + entropy (marg₂ r) - entropy r := by
  have hterm : ∀ x : α × β, r x * Real.log (r x / (marg₁ r x.1 * marg₂ r x.2)) =
      -(r x * Real.log (marg₁ r x.1)) + -(r x * Real.log (marg₂ r x.2)) - Real.negMulLog (r x) := by
    intro x
    rcases eq_or_ne (r x) 0 with h0 | h0
    · simp [h0]
    · have h1 : marg₁ r x.1 ≠ 0 := fun h =>
        h0 (eq_zero_of_marg_mul_eq_zero hr.1 x (by rw [h, zero_mul]))
      have h2 : marg₂ r x.2 ≠ 0 := fun h =>
        h0 (eq_zero_of_marg_mul_eq_zero hr.1 x (by rw [h, mul_zero]))
      rw [Real.log_div h0 (mul_ne_zero h1 h2), Real.log_mul h1 h2, Real.negMulLog]
      ring
  have h1 : ∑ x : α × β, -(r x * Real.log (marg₁ r x.1)) = entropy (marg₁ r) := by
    rw [Fintype.sum_prod_type, entropy]
    refine sum_congr rfl fun a _ => ?_
    simp only [← neg_mul, ← sum_mul, ← sum_neg_distrib, Real.negMulLog, marg₁]
  have h2 : ∑ x : α × β, -(r x * Real.log (marg₂ r x.2)) = entropy (marg₂ r) := by
    rw [Fintype.sum_prod_type_right, entropy]
    refine sum_congr rfl fun b _ => ?_
    simp only [← neg_mul, ← sum_mul, ← sum_neg_distrib, Real.negMulLog, marg₂]
  simp only [mutualInfo, klDiv, hterm, sum_sub_distrib, sum_add_distrib, h1, h2, entropy]

/-- Pinsker for the joint law against the product of its marginals -/
theorem two_mul_tvDist_sq_le_mutualInfo {α β : Type*} [Fintype α] [Fintype β] {r : α × β → ℝ}
    (hr : IsPmf r) :
    2 * tvDist r (fun x => marg₁ r x.1 * marg₂ r x.2) ^ 2 ≤ mutualInfo r :=
  two_mul_tvDist_sq_le_klDiv hr (hr.marg₁.prod hr.marg₂) (eq_zero_of_marg_mul_eq_zero hr.1)

end RationalBilliards
