/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Basic.Pinsker
import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondJensen

/-!
# The information budget of a finite record

A finite record `B` (a random variable with values in a finite type `𝔅`) is revealed about a
process whose cells `C j` are observed one at a time along an increasing family of histories
`F j` (`C j` is `F (j + 1)`-measurable).  This file proves that the total mean dependence between
the cells and the record, given the histories, is at most `sqrt (n log |𝔅| / 2)`
(`info_budget`), the estimate used in the finite first-row estimate (Lemma 8.2).

* `condProb m μ E` is the conditional probability of the event `E` given `m`, `condEntropy m μ B`
  the conditional entropy of `B` given `m`, and `condDep m μ C B ω` the total variation distance
  between the conditional joint law of `(C, B)` given `m` and the product of its conditional
  marginals.
* `integral_condDep_sq_le`: if `C` is measurable with respect to a larger history `m₂`, then
  `∫ condDep m₁ μ C B ^ 2 ≤ (condEntropy m₁ μ B - condEntropy m₂ μ B) / 2`.  Pointwise, Pinsker's
  inequality bounds `2 condDep ^ 2` by the mutual information of the conditional joint law `r`,
  which is `H(B | m₁) - ∑ ψ (r (c, b), r₁ c)` with the perspective function
  `ψ (x, y) = -x log (x / y)`.  The conditional Jensen inequality for the concave function `ψ`
  on `{0 ≤ x ≤ y ≤ 1}`, applied to the pairs `(1_{C = c} P(B = b | m₂), 1_{C = c})`, bounds the
  mean of the sum from below by the conditional entropy of `B` given `m₂`.
* `info_budget`: the terms telescope, the conditional entropies lie in `[0, log |𝔅|]`, and the
  Cauchy–Schwarz inequality gives the bound.
-/

open MeasureTheory Finset Real

namespace RationalBilliards

/-- conditional probability of an event given a sub-σ-algebra, as a real function -/
noncomputable def condProb {Ω : Type*} {m0 : MeasurableSpace Ω} (m : MeasurableSpace Ω)
    (μ : Measure[m0] Ω) (E : Set Ω) : Ω → ℝ :=
  μ[E.indicator (fun _ => (1 : ℝ)) | m]

/-- the total variation between the conditional joint law of `(C, B)` given `m` and the product
of its conditional marginals, at `ω` -/
noncomputable def condDep {Ω 𝒞 𝔅 : Type*} {m0 : MeasurableSpace Ω} [Fintype 𝒞] [Fintype 𝔅]
    (m : MeasurableSpace Ω) (μ : Measure[m0] Ω) (C : Ω → 𝒞) (B : Ω → 𝔅) (ω : Ω) : ℝ :=
  (∑ c, ∑ b, |condProb m μ (C ⁻¹' {c} ∩ B ⁻¹' {b}) ω -
      condProb m μ (C ⁻¹' {c}) ω * condProb m μ (B ⁻¹' {b}) ω|) / 2

/-- conditional entropy of a finite-valued `B` given `m` -/
noncomputable def condEntropy {Ω 𝔅 : Type*} {m0 : MeasurableSpace Ω} [Fintype 𝔅]
    (m : MeasurableSpace Ω) (μ : Measure[m0] Ω) (B : Ω → 𝔅) : ℝ :=
  ∫ ω, ∑ b, Real.negMulLog (condProb m μ (B ⁻¹' {b}) ω) ∂μ

/-! ### The perspective of `negMulLog` -/

/-- The perspective function `ψ (x, y) = -x log (x / y)` of `negMulLog`. -/
private noncomputable def persp (p : ℝ × ℝ) : ℝ := Real.negMulLog p.1 + p.1 * Real.log p.2

/-- The domain `{0 ≤ x ≤ y ≤ 1}` on which the perspective function is used. -/
private def perspSet : Set (ℝ × ℝ) := {p | 0 ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ 1}

private lemma isClosed_perspSet : IsClosed perspSet :=
  (isClosed_le continuous_const continuous_fst).inter
    ((isClosed_le continuous_fst continuous_snd).inter
      (isClosed_le continuous_snd continuous_const))

private lemma convex_perspSet : Convex ℝ perspSet := by
  rintro ⟨x₁, y₁⟩ ⟨h1, h2, h3⟩ ⟨x₂, y₂⟩ ⟨h4, h5, h6⟩ a b ha hb hab
  simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at h1 h2 h3 h4 h5 h6 ⊢
  refine ⟨by positivity, ?_, ?_⟩
  · nlinarith
  · nlinarith

private lemma persp_zero_left (y : ℝ) : persp (0, y) = 0 := by simp [persp]

private lemma persp_one_right (x : ℝ) : persp (x, 1) = Real.negMulLog x := by simp [persp]

/-- For positive arguments, `ψ (x, y) = -x log (x / y)`. -/
private lemma persp_eq {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    persp (x, y) = -(x * Real.log (x / y)) := by
  simp only [persp, Real.negMulLog]
  rw [Real.log_div hx.ne' hy.ne']
  ring

/-- The tangent planes of the perspective function lie above it. -/
private lemma persp_le_tangent {x y q : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hq : 0 < q) :
    persp (x, y) ≤ q * y - x - x * Real.log q := by
  rcases hx.eq_or_lt with rfl | hx'
  · rw [persp_zero_left]
    nlinarith
  · have hy : 0 < y := hx'.trans_le hxy
    have h := Real.log_le_sub_one_of_pos (div_pos (mul_pos hq hy) hx')
    have h1 : Real.log (q * y / x) = Real.log q - Real.log (x / y) := by
      rw [Real.log_div (mul_pos hq hy).ne' hx'.ne', Real.log_mul hq.ne' hy.ne',
        Real.log_div hx'.ne' hy.ne']
      ring
    have h2 : x * Real.log (q * y / x) ≤ x * (q * y / x - 1) := mul_le_mul_of_nonneg_left h hx
    have h3 : x * (q * y / x - 1) = q * y - x := by field_simp
    rw [persp_eq hx' hy]
    rw [h1] at h2
    nlinarith

private lemma persp_eq_tangent {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    persp (x, y) = x / y * y - x - x * Real.log (x / y) := by
  rw [persp_eq hx hy, div_mul_cancel₀ _ hy.ne']
  ring

private lemma concaveOn_persp : ConcaveOn ℝ perspSet persp := by
  refine ⟨convex_perspSet, ?_⟩
  rintro ⟨x₁, y₁⟩ ⟨h1, h2, h3⟩ ⟨x₂, y₂⟩ ⟨h4, h5, h6⟩ a b ha hb hab
  simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at h1 h2 h3 h4 h5 h6 ⊢
  have hx : 0 ≤ a * x₁ + b * x₂ := by positivity
  rcases hx.eq_or_lt with hx0 | hx'
  · rw [← hx0, persp_zero_left]
    have e1 : a * x₁ = 0 := by nlinarith [mul_nonneg ha h1, mul_nonneg hb h4]
    have e2 : b * x₂ = 0 := by nlinarith [mul_nonneg ha h1, mul_nonneg hb h4]
    have t1 : a * persp (x₁, y₁) = 0 := by
      rcases mul_eq_zero.1 e1 with h | h
      · rw [h, zero_mul]
      · rw [h, persp_zero_left, mul_zero]
    have t2 : b * persp (x₂, y₂) = 0 := by
      rcases mul_eq_zero.1 e2 with h | h
      · rw [h, zero_mul]
      · rw [h, persp_zero_left, mul_zero]
    rw [t1, t2, add_zero]
  · have hy' : 0 < a * y₁ + b * y₂ := hx'.trans_le (by nlinarith)
    set q := (a * x₁ + b * x₂) / (a * y₁ + b * y₂) with hq
    have hq0 : 0 < q := div_pos hx' hy'
    have t1 := mul_le_mul_of_nonneg_left (persp_le_tangent h1 h2 hq0) ha
    have t2 := mul_le_mul_of_nonneg_left (persp_le_tangent h4 h5 hq0) hb
    rw [persp_eq_tangent hx' hy', ← hq]
    nlinarith

private lemma persp_nonneg {p : ℝ × ℝ} (hp : p ∈ perspSet) : 0 ≤ persp p := by
  obtain ⟨x, y⟩ := p
  obtain ⟨h1, h2, h3⟩ := hp
  simp only at h1 h2 h3
  rcases h1.eq_or_lt with rfl | hx
  · rw [persp_zero_left]
  · rw [persp_eq hx (hx.trans_le h2), neg_nonneg]
    exact mul_nonpos_of_nonneg_of_nonpos h1
      (Real.log_nonpos (div_nonneg h1 (h1.trans h2)) ((div_le_one (hx.trans_le h2)).2 h2))

private lemma persp_le_negMulLog {p : ℝ × ℝ} (hp : p ∈ perspSet) :
    persp p ≤ Real.negMulLog p.1 := by
  obtain ⟨h1, h2, h3⟩ := hp
  have := mul_nonpos_of_nonneg_of_nonpos h1 (Real.log_nonpos (h1.trans h2) h3)
  simp only [persp]
  linarith

private lemma persp_le_one {p : ℝ × ℝ} (hp : p ∈ perspSet) : persp p ≤ 1 := by
  have h := Real.negMulLog_le_one_sub_self hp.1
  linarith [persp_le_negMulLog hp, hp.1]

private lemma upperSemicontinuousOn_persp : UpperSemicontinuousOn persp perspSet := by
  rintro ⟨x, y⟩ hp
  rcases eq_or_ne y 0 with rfl | hy
  · have hx : x = 0 := le_antisymm hp.2.1 hp.1
    subst hx
    intro c hc
    rw [persp_zero_left] at hc
    have hcont : ContinuousAt (fun p : ℝ × ℝ => Real.negMulLog p.1) (0, 0) :=
      (Real.continuous_negMulLog.comp continuous_fst).continuousAt
    have hev : ∀ᶠ p : ℝ × ℝ in nhds (0, 0), Real.negMulLog p.1 < c := by
      refine hcont.eventually_lt continuousAt_const ?_
      simpa using hc
    filter_upwards [nhdsWithin_le_nhds hev, self_mem_nhdsWithin] with p hp1 hp2
    exact (persp_le_negMulLog hp2).trans_lt hp1
  · have hcont : ContinuousAt persp (x, y) :=
      (Real.continuous_negMulLog.comp continuous_fst).continuousAt.add
        (continuous_fst.continuousAt.mul
          (continuous_snd.continuousAt.log hy))
    exact hcont.continuousWithinAt.upperSemicontinuousWithinAt

private lemma measurable_persp : Measurable persp :=
  (Real.continuous_negMulLog.measurable.comp measurable_fst).add
    (measurable_fst.mul (Real.measurable_log.comp measurable_snd))

/-- The sum of the perspective function over a joint probability vector is the conditional
entropy `H(X, Y) - H(X)`. -/
private lemma sum_persp_eq {α β : Type*} [Fintype α] [Fintype β] (r : α × β → ℝ) :
    ∑ a, ∑ b, persp (r (a, b), marg₁ r a) = entropy r - entropy (marg₁ r) := by
  have h : ∀ a, ∑ b, persp (r (a, b), marg₁ r a) =
      ∑ b, Real.negMulLog (r (a, b)) - Real.negMulLog (marg₁ r a) := by
    intro a
    simp only [persp, sum_add_distrib, ← sum_mul]
    have : ∑ b, r (a, b) = marg₁ r a := rfl
    rw [this, Real.negMulLog]
    ring
  simp only [h, sum_sub_distrib, entropy, Fintype.sum_prod_type]

/-- Pinsker's inequality for a joint probability vector, in the form used below. -/
private lemma two_mul_tvDist_sq_le_sub_persp {α β : Type*} [Fintype α] [Fintype β]
    {r : α × β → ℝ} (hr : IsPmf r) :
    2 * tvDist r (fun x => marg₁ r x.1 * marg₂ r x.2) ^ 2 ≤
      entropy (marg₂ r) - ∑ a, ∑ b, persp (r (a, b), marg₁ r a) := by
  have h := two_mul_tvDist_sq_le_mutualInfo hr
  rw [mutualInfo_eq hr] at h
  rw [sum_persp_eq]
  linarith

/-- The total variation distance of two probability vectors is at most one. -/
private lemma tvDist_le_one {α : Type*} [Fintype α] {p q : α → ℝ} (hp : IsPmf p)
    (hq : IsPmf q) : tvDist p q ≤ 1 := by
  have h : ∑ a, |p a - q a| ≤ ∑ a, (p a + q a) :=
    sum_le_sum fun a _ => abs_sub_le_iff.2 ⟨by linarith [hp.1 a, hq.1 a],
      by linarith [hp.1 a, hq.1 a]⟩
  rw [sum_add_distrib, hp.2, hq.2] at h
  simp only [tvDist]
  linarith

/-! ### Conditional probabilities -/

section CondProb

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure[m0] Ω} [IsProbabilityMeasure μ]
  {m : MeasurableSpace Ω}

private lemma integrable_indicator_one {E : Set Ω} (hE : MeasurableSet[m0] E) :
    Integrable (E.indicator fun _ => (1 : ℝ)) μ :=
  (integrable_const 1).indicator hE

omit [IsProbabilityMeasure μ] in
lemma measurable_condProb (hm : m ≤ m0) (E : Set Ω) : Measurable[m0] (condProb m μ E) :=
  (stronglyMeasurable_condExp.mono hm).measurable

omit [IsProbabilityMeasure μ] in
lemma integrable_condProb (E : Set Ω) : Integrable (condProb m μ E) μ :=
  integrable_condExp

omit [IsProbabilityMeasure μ] in
lemma condProb_nonneg (m : MeasurableSpace Ω) (E : Set Ω) : 0 ≤ᵐ[μ] condProb m μ E :=
  condExp_nonneg (Filter.Eventually.of_forall fun ω =>
    Set.indicator_nonneg (fun _ _ => zero_le_one) ω)

/-- The conditional probability is monotone in the event. -/
lemma condProb_mono (m : MeasurableSpace Ω) {A E : Set Ω} (hA : MeasurableSet[m0] A)
    (hE : MeasurableSet[m0] E) (h : A ⊆ E) : condProb m μ A ≤ᵐ[μ] condProb m μ E :=
  condExp_mono (integrable_indicator_one hA) (integrable_indicator_one hE)
    (Filter.Eventually.of_forall fun ω =>
      Set.indicator_le_indicator_of_subset h (fun _ => zero_le_one) ω)

lemma condProb_univ (hm : m ≤ m0) : condProb m μ Set.univ = fun _ => 1 := by
  simp only [condProb, Set.indicator_univ]
  exact condExp_const hm 1

lemma condProb_le_one (hm : m ≤ m0) {E : Set Ω} (hE : MeasurableSet[m0] E) :
    ∀ᵐ ω ∂μ, condProb m μ E ω ≤ 1 := by
  have h := condProb_mono (μ := μ) m hE MeasurableSet.univ (Set.subset_univ E)
  rw [condProb_univ hm] at h
  exact h

/-- Finite additivity of the conditional probability along the level sets of a finite-valued
random variable. -/
lemma sum_condProb_preimage_inter {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (m : MeasurableSpace Ω) {X : Ω → α} (hX : Measurable[m0] X)
    {A : Set Ω} (hA : MeasurableSet[m0] A) :
    ∀ᵐ ω ∂μ, ∑ a, condProb m μ (X ⁻¹' {a} ∩ A) ω = condProb m μ A ω := by
  classical
  have hpt : A.indicator (fun _ => (1 : ℝ)) =
      ∑ a, (X ⁻¹' {a} ∩ A).indicator (fun _ => (1 : ℝ)) := by
    funext ω
    rw [Finset.sum_apply, Finset.sum_eq_single (X ω)]
    · by_cases hω : ω ∈ A <;> simp [Set.indicator, hω]
    · intro a _ ha
      have : ω ∉ X ⁻¹' {a} ∩ A := fun h => ha h.1.symm
      exact Set.indicator_of_notMem this _
    · simp
  have h := condExp_finsetSum (μ := μ) (s := Finset.univ)
    (f := fun a => (X ⁻¹' {a} ∩ A).indicator (fun _ => (1 : ℝ)))
    (fun a _ => integrable_indicator_one ((hX (measurableSet_singleton a)).inter hA)) m
  rw [← hpt] at h
  filter_upwards [h] with ω hω
  simp only [condProb]
  rw [hω, Finset.sum_apply]

lemma sum_condProb_inter_preimage {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (m : MeasurableSpace Ω) {X : Ω → α} (hX : Measurable[m0] X)
    {A : Set Ω} (hA : MeasurableSet[m0] A) :
    ∀ᵐ ω ∂μ, ∑ a, condProb m μ (A ∩ X ⁻¹' {a}) ω = condProb m μ A ω := by
  simpa only [Set.inter_comm] using sum_condProb_preimage_inter (μ := μ) m hX hA

/-- The conditional law of a finite-valued random variable is almost surely a probability
vector. -/
lemma ae_isPmf_condProb {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (hm : m ≤ m0) {X : Ω → α} (hX : Measurable[m0] X) :
    ∀ᵐ ω ∂μ, IsPmf fun a => condProb m μ (X ⁻¹' {a}) ω := by
  have hs := sum_condProb_preimage_inter (μ := μ) m hX MeasurableSet.univ
  filter_upwards [ae_all_iff.2 fun a => condProb_nonneg (μ := μ) m (X ⁻¹' {a}), hs] with ω h0 h1
  refine ⟨h0, ?_⟩
  simpa only [Set.inter_univ, condProb_univ hm] using h1

lemma integrable_negMulLog_condProb (hm : m ≤ m0) {E : Set Ω} (hE : MeasurableSet[m0] E) :
    Integrable (fun ω => Real.negMulLog (condProb m μ E ω)) μ := by
  refine Integrable.of_bound (Real.continuous_negMulLog.comp_aestronglyMeasurable
    (integrable_condProb E).aestronglyMeasurable) 1 ?_
  filter_upwards [condProb_nonneg (μ := μ) m E, condProb_le_one hm hE] with ω h0 h1
  have h0' : 0 ≤ condProb m μ E ω := h0
  rw [Real.norm_of_nonneg (Real.negMulLog_nonneg h0' h1)]
  linarith [Real.negMulLog_le_one_sub_self h0']

/-! ### Conditional entropy -/

/-- The conditional entropy is nonnegative. -/
lemma condEntropy_nonneg {𝔅 : Type*} [Fintype 𝔅] [MeasurableSpace 𝔅]
    [MeasurableSingletonClass 𝔅] {B : Ω → 𝔅} (hm : m ≤ m0) (hB : Measurable[m0] B) :
    0 ≤ condEntropy m μ B :=
  integral_nonneg_of_ae (by
    filter_upwards [ae_isPmf_condProb (μ := μ) hm hB] with ω h using entropy_nonneg h)

/-- The conditional entropy of a finite-valued `B` is at most `log |𝔅|`. -/
lemma condEntropy_le_log_card {𝔅 : Type*} [Fintype 𝔅] [Nonempty 𝔅] [MeasurableSpace 𝔅]
    [MeasurableSingletonClass 𝔅] {B : Ω → 𝔅} (hm : m ≤ m0) (hB : Measurable[m0] B) :
    condEntropy m μ B ≤ Real.log (Fintype.card 𝔅) := by
  have h := integral_mono_ae (μ := μ)
    (integrable_finsetSum _ fun b _ =>
      integrable_negMulLog_condProb hm (hB (measurableSet_singleton b)))
    (integrable_const (Real.log (Fintype.card 𝔅))) (by
      filter_upwards [ae_isPmf_condProb (μ := μ) hm hB] with ω h using entropy_le_log_card h)
  simpa [condEntropy] using h

/-! ### The entropy decrease controls the dependence -/

private lemma integrable_persp_condProb (hm : m ≤ m0) {A E : Set Ω} (hA : MeasurableSet[m0] A)
    (hE : MeasurableSet[m0] E) :
    Integrable (fun ω => persp (condProb m μ (A ∩ E) ω, condProb m μ A ω)) μ := by
  have hmem : ∀ᵐ ω ∂μ, (condProb m μ (A ∩ E) ω, condProb m μ A ω) ∈ perspSet := by
    filter_upwards [condProb_nonneg (μ := μ) m (A ∩ E),
      condProb_mono (μ := μ) m (hA.inter hE) hA Set.inter_subset_left,
      condProb_le_one hm hA] with ω h1 h2 h3
    exact ⟨h1, h2, h3⟩
  refine Integrable.of_bound (measurable_persp.comp
    ((measurable_condProb hm _).prodMk (measurable_condProb hm _))).aestronglyMeasurable 1 ?_
  filter_upwards [hmem] with ω h
  rw [Real.norm_of_nonneg (persp_nonneg h)]
  exact persp_le_one h

/-- The conditional Jensen inequality for the perspective function, applied to the pair
`(1_A P(E | m₂), 1_A)` with `A ∈ m₂`. -/
private lemma integral_indicator_negMulLog_le {m₁ m₂ : MeasurableSpace Ω} (hm : m₁ ≤ m₂)
    (hm₂ : m₂ ≤ m0) {A E : Set Ω} (hA : MeasurableSet[m₂] A) (hE : MeasurableSet[m0] E) :
    ∫ ω, A.indicator (fun ω => Real.negMulLog (condProb m₂ μ E ω)) ω ∂μ ≤
      ∫ ω, persp (condProb m₁ μ (A ∩ E) ω, condProb m₁ μ A ω) ∂μ := by
  have hA0 : MeasurableSet[m0] A := hm₂ _ hA
  let f : Ω → ℝ × ℝ := fun ω => (condProb m₂ μ (A ∩ E) ω, A.indicator (fun _ => (1 : ℝ)) ω)
  have hU : condProb m₂ μ (A ∩ E) =ᵐ[μ] A.indicator (condProb m₂ μ E) := by
    have h := condExp_indicator (μ := μ) (m := m₂) (integrable_indicator_one hE) hA
    rwa [Set.indicator_indicator] at h
  have hf_int : Integrable f μ := (integrable_condProb _).prodMk (integrable_indicator_one hA0)
  have hpf : persp ∘ f =ᵐ[μ] A.indicator (fun ω => Real.negMulLog (condProb m₂ μ E ω)) := by
    filter_upwards [hU] with ω hω
    simp only [Function.comp_apply, f, hω]
    by_cases h : ω ∈ A
    · simp only [Set.indicator_of_mem h, persp_one_right]
    · simp only [Set.indicator_of_notMem h, persp_zero_left]
  have hmem : ∀ᵐ ω ∂μ, f ω ∈ perspSet := by
    filter_upwards [hU, condProb_nonneg (μ := μ) m₂ E, condProb_le_one hm₂ hE] with ω hω h0 h1
    simp only [f, hω]
    by_cases h : ω ∈ A
    · simp only [Set.indicator_of_mem h]
      exact ⟨h0, h1, le_rfl⟩
    · simp only [Set.indicator_of_notMem h]
      exact ⟨le_rfl, le_rfl, zero_le_one⟩
  have hpf_int : Integrable (persp ∘ f) μ :=
    ((integrable_negMulLog_condProb hm₂ hE).indicator hA0).congr hpf.symm
  have hJ := concaveOn_persp.condExp_map_le (μ := μ) (m := m₁) (hm.trans hm₂)
    upperSemicontinuousOn_persp hmem isClosed_perspSet hf_int hpf_int
  have h1 := (ContinuousLinearMap.fst ℝ ℝ ℝ).comp_condExp_comm (μ := μ) (m := m₁) hf_int
  have h2 := (ContinuousLinearMap.snd ℝ ℝ ℝ).comp_condExp_comm (μ := μ) (m := m₁) hf_int
  have e1 : (⇑(ContinuousLinearMap.fst ℝ ℝ ℝ) ∘ f) = condProb m₂ μ (A ∩ E) := rfl
  have e2 : (⇑(ContinuousLinearMap.snd ℝ ℝ ℝ) ∘ f) = A.indicator (fun _ => (1 : ℝ)) := rfl
  rw [e1] at h1
  rw [e2] at h2
  have ht : μ[condProb m₂ μ (A ∩ E) | m₁] =ᵐ[μ] condProb m₁ μ (A ∩ E) :=
    condExp_condExp_of_le hm hm₂
  have hcomp : ∀ᵐ ω ∂μ, (μ[f | m₁]) ω = (condProb m₁ μ (A ∩ E) ω, condProb m₁ μ A ω) := by
    filter_upwards [h1, h2, ht] with ω a1 a2 a3
    exact Prod.ext (a1.trans a3) a2
  calc ∫ ω, A.indicator (fun ω => Real.negMulLog (condProb m₂ μ E ω)) ω ∂μ
      = ∫ ω, (persp ∘ f) ω ∂μ := (integral_congr_ae hpf).symm
    _ = ∫ ω, (μ[persp ∘ f | m₁]) ω ∂μ := (integral_condExp (hm.trans hm₂)).symm
    _ ≤ ∫ ω, persp (condProb m₁ μ (A ∩ E) ω, condProb m₁ μ A ω) ∂μ := by
        refine integral_mono_ae integrable_condExp
          (integrable_persp_condProb (hm.trans hm₂) hA0 hE) ?_
        filter_upwards [hJ, hcomp] with ω hω e
        rw [← e]
        exact hω

variable {𝒞 𝔅 : Type*} [Fintype 𝒞] [MeasurableSpace 𝒞] [MeasurableSingletonClass 𝒞]
  [Fintype 𝔅] [MeasurableSpace 𝔅] [MeasurableSingletonClass 𝔅] {C : Ω → 𝒞} {B : Ω → 𝔅}

/-- The conditional entropy of `B` given a history `m₂` that determines `C` is at most the mean
conditional entropy of `B` given `C` under the conditional law given `m₁ ≤ m₂`. -/
private lemma condEntropy_le_integral_persp {m₁ m₂ : MeasurableSpace Ω} (hm : m₁ ≤ m₂)
    (hm₂ : m₂ ≤ m0) (hC : Measurable[m₂] C) (hB : Measurable[m0] B) :
    condEntropy m₂ μ B ≤ ∫ ω, ∑ c, ∑ b,
      persp (condProb m₁ μ (C ⁻¹' {c} ∩ B ⁻¹' {b}) ω, condProb m₁ μ (C ⁻¹' {c}) ω) ∂μ := by
  classical
  have hCm : ∀ c, MeasurableSet[m₂] (C ⁻¹' {c}) := fun c => hC (measurableSet_singleton c)
  have hBm : ∀ b, MeasurableSet[m0] (B ⁻¹' {b}) := fun b => hB (measurableSet_singleton b)
  have hpt : ∀ ω, ∑ b, Real.negMulLog (condProb m₂ μ (B ⁻¹' {b}) ω) =
      ∑ c, ∑ b, (C ⁻¹' {c}).indicator
        (fun ω => Real.negMulLog (condProb m₂ μ (B ⁻¹' {b}) ω)) ω := by
    intro ω
    rw [Finset.sum_eq_single (C ω)]
    · refine sum_congr rfl fun b _ => ?_
      rw [Set.indicator_of_mem (show ω ∈ C ⁻¹' {C ω} from rfl)]
    · intro c _ hc
      refine sum_eq_zero fun b _ => Set.indicator_of_notMem (fun h => hc ?_) _
      exact (Set.mem_singleton_iff.1 h).symm
    · simp
  have hi1 : ∀ c b, Integrable (fun ω => (C ⁻¹' {c}).indicator
      (fun ω => Real.negMulLog (condProb m₂ μ (B ⁻¹' {b}) ω)) ω) μ := fun c b =>
    (integrable_negMulLog_condProb hm₂ (hBm b)).indicator (hm₂ _ (hCm c))
  have hi2 : ∀ c b, Integrable (fun ω =>
      persp (condProb m₁ μ (C ⁻¹' {c} ∩ B ⁻¹' {b}) ω, condProb m₁ μ (C ⁻¹' {c}) ω)) μ :=
    fun c b => integrable_persp_condProb (hm.trans hm₂) (hm₂ _ (hCm c)) (hBm b)
  unfold condEntropy
  simp only [hpt]
  rw [integral_finsetSum _ fun c _ => integrable_finsetSum _ fun b _ => hi1 c b,
    integral_finsetSum _ fun c _ => integrable_finsetSum _ fun b _ => hi2 c b]
  refine sum_le_sum fun c _ => ?_
  rw [integral_finsetSum _ fun b _ => hi1 c b, integral_finsetSum _ fun b _ => hi2 c b]
  exact sum_le_sum fun b _ => integral_indicator_negMulLog_le hm hm₂ (hCm c) (hBm b)

/-- Almost surely, the conditional joint law of `(C, B)` is a probability vector with the
conditional laws of `C` and `B` as marginals. -/
private lemma ae_isPmf_joint (hm : m ≤ m0) (hC : Measurable[m0] C) (hB : Measurable[m0] B) :
    ∀ᵐ ω ∂μ, IsPmf (fun x : 𝒞 × 𝔅 => condProb m μ (C ⁻¹' {x.1} ∩ B ⁻¹' {x.2}) ω) ∧
      (∀ c, ∑ b, condProb m μ (C ⁻¹' {c} ∩ B ⁻¹' {b}) ω = condProb m μ (C ⁻¹' {c}) ω) ∧
      ∀ b, ∑ c, condProb m μ (C ⁻¹' {c} ∩ B ⁻¹' {b}) ω = condProb m μ (B ⁻¹' {b}) ω := by
  filter_upwards [ae_all_iff.2 fun x : 𝒞 × 𝔅 =>
      condProb_nonneg (μ := μ) m (C ⁻¹' {x.1} ∩ B ⁻¹' {x.2}),
    ae_all_iff.2 fun c =>
      sum_condProb_inter_preimage (μ := μ) m hB (hC (measurableSet_singleton c)),
    ae_all_iff.2 fun b =>
      sum_condProb_preimage_inter (μ := μ) m hC (hB (measurableSet_singleton b)),
    ae_isPmf_condProb (μ := μ) hm hC] with ω h0 h1 h2 h3
  refine ⟨⟨h0, ?_⟩, h1, h2⟩
  rw [Fintype.sum_prod_type]
  simp only [h1]
  exact h3.2

/-- Pointwise Pinsker: the dependence is controlled by the conditional mutual information. -/
private lemma ae_condDep (hm : m ≤ m0) (hC : Measurable[m0] C) (hB : Measurable[m0] B) :
    ∀ᵐ ω ∂μ, condDep m μ C B ω ≤ 1 ∧ 2 * condDep m μ C B ω ^ 2 ≤
      ∑ b, Real.negMulLog (condProb m μ (B ⁻¹' {b}) ω) - ∑ c, ∑ b,
        persp (condProb m μ (C ⁻¹' {c} ∩ B ⁻¹' {b}) ω, condProb m μ (C ⁻¹' {c}) ω) := by
  filter_upwards [ae_isPmf_joint (μ := μ) hm hC hB] with ω ⟨hr, h1, h2⟩
  have e1 : marg₁ (fun x : 𝒞 × 𝔅 => condProb m μ (C ⁻¹' {x.1} ∩ B ⁻¹' {x.2}) ω) =
      fun c => condProb m μ (C ⁻¹' {c}) ω := funext h1
  have e2 : marg₂ (fun x : 𝒞 × 𝔅 => condProb m μ (C ⁻¹' {x.1} ∩ B ⁻¹' {x.2}) ω) =
      fun b => condProb m μ (B ⁻¹' {b}) ω := funext h2
  have hP := two_mul_tvDist_sq_le_sub_persp hr
  have hT := tvDist_le_one hr (hr.marg₁.prod hr.marg₂)
  have eD : tvDist (fun x : 𝒞 × 𝔅 => condProb m μ (C ⁻¹' {x.1} ∩ B ⁻¹' {x.2}) ω)
      (fun x => marg₁ (fun x : 𝒞 × 𝔅 => condProb m μ (C ⁻¹' {x.1} ∩ B ⁻¹' {x.2}) ω) x.1 *
        marg₂ (fun x : 𝒞 × 𝔅 => condProb m μ (C ⁻¹' {x.1} ∩ B ⁻¹' {x.2}) ω) x.2) =
      condDep m μ C B ω := by
    rw [e1, e2]
    simp only [tvDist, condDep, Fintype.sum_prod_type]
  rw [eD] at hP hT
  rw [e1, e2] at hP
  exact ⟨hT, hP⟩

omit [IsProbabilityMeasure μ] [MeasurableSpace 𝒞] [MeasurableSingletonClass 𝒞]
  [MeasurableSpace 𝔅] [MeasurableSingletonClass 𝔅] in
lemma condDep_nonneg (m : MeasurableSpace Ω) (ω : Ω) : 0 ≤ condDep m μ C B ω := by
  unfold condDep
  positivity

omit [IsProbabilityMeasure μ] [MeasurableSpace 𝒞] [MeasurableSingletonClass 𝒞]
  [MeasurableSpace 𝔅] [MeasurableSingletonClass 𝔅] in
lemma measurable_condDep (hm : m ≤ m0) : Measurable[m0] (condDep m μ C B) := by
  unfold condDep
  refine (Finset.measurable_sum _ fun c _ => Finset.measurable_sum _ fun b _ => ?_).div_const 2
  exact continuous_abs.measurable.comp ((measurable_condProb hm _).sub
    ((measurable_condProb hm _).mul (measurable_condProb hm _)))

/-- The dependence `condDep` is integrable (it takes values in `[0, 1]` almost surely). -/
lemma integrable_condDep (hm : m ≤ m0) (hC : Measurable[m0] C) (hB : Measurable[m0] B) :
    Integrable (condDep m μ C B) μ := by
  refine Integrable.of_bound (measurable_condDep hm).aestronglyMeasurable 1 ?_
  filter_upwards [ae_condDep (μ := μ) hm hC hB] with ω h
  rw [Real.norm_of_nonneg (condDep_nonneg m ω)]
  exact h.1

lemma integrable_condDep_sq (hm : m ≤ m0) (hC : Measurable[m0] C) (hB : Measurable[m0] B) :
    Integrable (fun ω => condDep m μ C B ω ^ 2) μ := by
  refine Integrable.of_bound ((measurable_condDep hm).pow_const 2).aestronglyMeasurable 1 ?_
  filter_upwards [ae_condDep (μ := μ) hm hC hB] with ω h
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact pow_le_one₀ (condDep_nonneg m ω) h.1

/-- **One step of the information budget.** If `C` is measurable with respect to the larger
history `m₂`, the mean squared dependence between `C` and `B` given `m₁` is at most half the
decrease of the conditional entropy of `B` from `m₁` to `m₂`. -/
theorem integral_condDep_sq_le {m₁ m₂ : MeasurableSpace Ω} (hm : m₁ ≤ m₂) (hm₂ : m₂ ≤ m0)
    (hC : Measurable[m₂] C) (hB : Measurable[m0] B) :
    ∫ ω, condDep m₁ μ C B ω ^ 2 ∂μ ≤ (condEntropy m₁ μ B - condEntropy m₂ μ B) / 2 := by
  have hm₁ : m₁ ≤ m0 := hm.trans hm₂
  have hC0 : Measurable[m0] C := hC.mono hm₂ le_rfl
  have hI1 : Integrable (fun ω => ∑ b, Real.negMulLog (condProb m₁ μ (B ⁻¹' {b}) ω)) μ :=
    integrable_finsetSum _ fun b _ =>
      integrable_negMulLog_condProb hm₁ (hB (measurableSet_singleton b))
  have hI2 : Integrable (fun ω => ∑ c, ∑ b,
      persp (condProb m₁ μ (C ⁻¹' {c} ∩ B ⁻¹' {b}) ω, condProb m₁ μ (C ⁻¹' {c}) ω)) μ :=
    integrable_finsetSum _ fun c _ => integrable_finsetSum _ fun b _ =>
      integrable_persp_condProb hm₁ (hC0 (measurableSet_singleton c))
        (hB (measurableSet_singleton b))
  have h : ∫ ω, 2 * condDep m₁ μ C B ω ^ 2 ∂μ ≤
      ∫ ω, (∑ b, Real.negMulLog (condProb m₁ μ (B ⁻¹' {b}) ω) - ∑ c, ∑ b,
        persp (condProb m₁ μ (C ⁻¹' {c} ∩ B ⁻¹' {b}) ω, condProb m₁ μ (C ⁻¹' {c}) ω)) ∂μ := by
    refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun ω => ?_) (hI1.sub hI2) ?_
    · exact mul_nonneg zero_le_two (sq_nonneg _)
    · filter_upwards [ae_condDep (μ := μ) hm₁ hC0 hB] with ω h using h.2
  rw [integral_const_mul, integral_sub hI1 hI2] at h
  have h3 := condEntropy_le_integral_persp (μ := μ) hm hm₂ hC hB
  have h4 : condEntropy m₁ μ B =
      ∫ ω, ∑ b, Real.negMulLog (condProb m₁ μ (B ⁻¹' {b}) ω) ∂μ := rfl
  linarith

end CondProb

/-! ### The information budget -/

private lemma sq_integral_le_integral_sq {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f : Ω → ℝ} (hf : Integrable f μ)
    (hf2 : Integrable (fun ω => f ω ^ 2) μ) : (∫ ω, f ω ∂μ) ^ 2 ≤ ∫ ω, f ω ^ 2 ∂μ := by
  set c := ∫ ω, f ω ∂μ with hc
  have hpos : ∀ ω, 0 ≤ f ω ^ 2 - 2 * c * f ω + c ^ 2 := fun ω => by
    nlinarith [sq_nonneg (f ω - c)]
  have h : 0 ≤ ∫ ω, (f ω ^ 2 - 2 * c * f ω + c ^ 2) ∂μ := integral_nonneg hpos
  have i1 : ∫ ω, (f ω ^ 2 - 2 * c * f ω + c ^ 2) ∂μ =
      (∫ ω, (f ω ^ 2 - 2 * c * f ω) ∂μ) + ∫ _, c ^ 2 ∂μ :=
    integral_add (hf2.sub (hf.const_mul _)) (integrable_const _)
  have i2 : ∫ ω, (f ω ^ 2 - 2 * c * f ω) ∂μ = (∫ ω, f ω ^ 2 ∂μ) - ∫ ω, 2 * c * f ω ∂μ :=
    integral_sub hf2 (hf.const_mul _)
  have i3 : ∫ ω, 2 * c * f ω ∂μ = 2 * c * c := by rw [integral_const_mul]
  have i4 : ∫ _ : Ω, c ^ 2 ∂μ = c ^ 2 := by simp
  nlinarith

/-- **the information budget**: the total mean dependence between the cells `C j` and the finite
record `B`, given the histories, is at most `sqrt(n log|𝔅| / 2)` -/
theorem info_budget {Ω 𝒞 𝔅 : Type*} {m0 : MeasurableSpace Ω} (μ : Measure Ω)
    [IsProbabilityMeasure μ] [Fintype 𝒞] [DecidableEq 𝒞] [MeasurableSpace 𝒞]
    [MeasurableSingletonClass 𝒞] [Fintype 𝔅] [DecidableEq 𝔅] [Nonempty 𝔅] [MeasurableSpace 𝔅]
    [MeasurableSingletonClass 𝔅] (n : ℕ) (F : ℕ → MeasurableSpace Ω) (hF : Monotone F)
    (hFle : ∀ j, F j ≤ m0) (C : ℕ → Ω → 𝒞) (hC : ∀ j, Measurable[F (j + 1)] (C j))
    (B : Ω → 𝔅) (hB : Measurable B) :
    ∑ j ∈ Finset.range n, ∫ ω, condDep (F j) μ (C j) B ω ∂μ ≤
      Real.sqrt (n * Real.log (Fintype.card 𝔅) / 2) := by
  have hC0 : ∀ j, Measurable (C j) := fun j => (hC j).mono (hFle _) le_rfl
  have hstep : ∀ j, (∫ ω, condDep (F j) μ (C j) B ω ∂μ) ^ 2 ≤
      (condEntropy (F j) μ B - condEntropy (F (j + 1)) μ B) / 2 := fun j =>
    (sq_integral_le_integral_sq (integrable_condDep (hFle j) (hC0 j) hB)
      (integrable_condDep_sq (hFle j) (hC0 j) hB)).trans
      (integral_condDep_sq_le (hF (Nat.le_succ j)) (hFle _) (hC j) hB)
  have hS0 : 0 ≤ ∑ j ∈ Finset.range n, ∫ ω, condDep (F j) μ (C j) B ω ∂μ :=
    sum_nonneg fun j _ => integral_nonneg fun ω => condDep_nonneg _ ω
  have hCS := sum_mul_sq_le_sq_mul_sq (Finset.range n)
    (fun j => ∫ ω, condDep (F j) μ (C j) B ω ∂μ) (fun _ => (1 : ℝ))
  simp only [mul_one, one_pow, sum_const, card_range, nsmul_eq_mul] at hCS
  have htel : ∑ j ∈ Finset.range n, (∫ ω, condDep (F j) μ (C j) B ω ∂μ) ^ 2 ≤
      (condEntropy (F 0) μ B - condEntropy (F n) μ B) / 2 := by
    refine (sum_le_sum fun j _ => hstep j).trans_eq ?_
    rw [← Finset.sum_div, Finset.sum_range_sub' (fun j => condEntropy (F j) μ B)]
  have h0 := condEntropy_le_log_card (μ := μ) (hFle 0) hB
  have hn := condEntropy_nonneg (μ := μ) (hFle n) hB
  have hfin : (∑ j ∈ Finset.range n, ∫ ω, condDep (F j) μ (C j) B ω ∂μ) ^ 2 ≤
      n * Real.log (Fintype.card 𝔅) / 2 := by
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have := mul_le_mul_of_nonneg_right
      (htel.trans (div_le_div_of_nonneg_right (by linarith) zero_le_two)) hn0
    linarith
  rw [← Real.sqrt_sq hS0]
  exact Real.sqrt_le_sqrt hfin

end RationalBilliards
