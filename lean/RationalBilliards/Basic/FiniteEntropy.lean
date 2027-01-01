/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Probability.ConditionalProbability
import Mathlib.Probability.Kernel.MeasurableLIntegral

/-!
# Shannon entropy and conditional mutual information of finite-valued maps

The entropy `ent κ A` of a finite-valued map `A` on a measure space and the conditional mutual
information `cmi κ A B C = H(A, C) + H(B, C) - H(A, B, C) - H(C)`: relabelling, chain rule, bounds,
the continuity estimate of Fano type (`cmi_le_add_fano`), and measurability in a parameter
(`measurable_ent_kernel`, `measurable_cmi_kernel`). Used for Lemma 8.2.
-/

namespace RationalBilliards

open MeasureTheory Real

/-! ### Elementary real inequalities -/

/-- `negMulLog` is superadditive on nonnegative numbers: `η(∑ pᵢ) ≤ ∑ η(pᵢ)`. -/
theorem negMulLog_sum_le {ι : Type*} (s : Finset ι) {p : ι → ℝ} (hp : ∀ i ∈ s, 0 ≤ p i) :
    negMulLog (∑ i ∈ s, p i) ≤ ∑ i ∈ s, negMulLog (p i) := by
  have h : negMulLog (∑ i ∈ s, p i) = ∑ i ∈ s, -(p i * log (∑ j ∈ s, p j)) := by
    simp only [negMulLog, neg_mul, Finset.sum_mul, Finset.sum_neg_distrib]
  rw [h]
  refine Finset.sum_le_sum fun i hi => ?_
  rcases (hp i hi).eq_or_lt with h0 | h0
  · simp [← h0]
  · have h1 : p i ≤ ∑ j ∈ s, p j := Finset.single_le_sum hp hi
    have h2 := Real.log_le_log h0 h1
    simp only [negMulLog, neg_mul, neg_le_neg_iff]
    exact mul_le_mul_of_nonneg_left h2 h0.le

/-- Jensen's inequality for `negMulLog`: `∑ η(pᵢ) ≤ η(∑ pᵢ) + (∑ pᵢ) log n` for `n` nonnegative
numbers `pᵢ`. -/
theorem sum_negMulLog_le {ι : Type*} [Fintype ι] {p : ι → ℝ} (hp : ∀ i, 0 ≤ p i) :
    ∑ i, negMulLog (p i) ≤ negMulLog (∑ i, p i) + (∑ i, p i) * log (Fintype.card ι) := by
  rcases isEmpty_or_nonempty ι with h | h
  · simp
  have hn : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have hJ := concaveOn_negMulLog.le_map_sum (t := Finset.univ)
    (w := fun _ : ι => (Fintype.card ι : ℝ)⁻¹) (p := p) (fun _ _ => by positivity)
    (by simp [Finset.card_univ, hn.ne']) (fun i _ => hp i)
  simp only [smul_eq_mul, ← Finset.mul_sum] at hJ
  have h2 : negMulLog ((Fintype.card ι : ℝ)⁻¹ * ∑ i, p i)
      = (Fintype.card ι : ℝ)⁻¹ * (negMulLog (∑ i, p i)
        + (∑ i, p i) * log (Fintype.card ι)) := by
    rw [negMulLog_mul]
    simp only [negMulLog, Real.log_inv]
    ring
  rw [h2] at hJ
  exact le_of_mul_le_mul_left hJ (by positivity)

/-- The summand in Gibbs' inequality for the mutual information. -/
private noncomputable def klTerm (p P Q : ℝ) : ℝ := p * (log p - log P - log Q) - p + P * Q

private theorem klTerm_eq {p P Q : ℝ} (hp : 0 < p) (hP : p ≤ P) (hQ : p ≤ Q) :
    klTerm p P Q = p * (P * Q / p - 1 - log (P * Q / p)) := by
  have hP' : 0 < P := hp.trans_le hP
  have hQ' : 0 < Q := hp.trans_le hQ
  rw [klTerm, Real.log_div (mul_pos hP' hQ').ne' hp.ne', Real.log_mul hP'.ne' hQ'.ne']
  field_simp
  ring

private theorem klTerm_nonneg {p P Q : ℝ} (hp : 0 ≤ p) (hP : p ≤ P) (hQ : p ≤ Q) :
    0 ≤ klTerm p P Q := by
  rcases hp.eq_or_lt with h0 | h0
  · subst h0
    simpa [klTerm] using mul_nonneg hP hQ
  · rw [klTerm_eq h0 hP hQ]
    have hx : 0 < P * Q / p := div_pos (mul_pos (h0.trans_le hP) (h0.trans_le hQ)) h0
    have := Real.log_le_sub_one_of_pos hx
    exact mul_nonneg h0.le (by linarith)

private theorem eq_of_klTerm_eq_zero {p P Q : ℝ} (hp : 0 ≤ p) (hP : p ≤ P) (hQ : p ≤ Q)
    (h : klTerm p P Q = 0) : p = P * Q := by
  rcases hp.eq_or_lt with h0 | h0
  · subst h0
    simpa [klTerm, eq_comm] using h
  · rw [klTerm_eq h0 hP hQ] at h
    have hx : 0 < P * Q / p := div_pos (mul_pos (h0.trans_le hP) (h0.trans_le hQ)) h0
    by_contra hne
    have hx1 : P * Q / p ≠ 1 := by
      intro h1
      rw [div_eq_one_iff_eq h0.ne'] at h1
      exact hne h1.symm
    have := Real.log_lt_sub_one_of_pos hx hx1
    have : 0 < p * (P * Q / p - 1 - log (P * Q / p)) := mul_pos h0 (by linarith)
    linarith

/-- The mutual information of a joint distribution `p` on `α × β` as a sum of Gibbs terms. -/
private theorem mutual_info_sum {α β : Type*} [Fintype α] [Fintype β] (p : α → β → ℝ)
    (h1 : ∑ a, ∑ b, p a b = 1) :
    ∑ a, negMulLog (∑ b, p a b) + ∑ b, negMulLog (∑ a, p a b) - ∑ a, ∑ b, negMulLog (p a b)
      = ∑ a, ∑ b, klTerm (p a b) (∑ b', p a b') (∑ a', p a' b) := by
  have e1 : ∀ a, negMulLog (∑ b, p a b) = ∑ b, -(p a b * log (∑ b', p a b')) := by
    intro a
    simp only [negMulLog, neg_mul, Finset.sum_mul, Finset.sum_neg_distrib]
  have e2 : ∑ b, negMulLog (∑ a, p a b) = ∑ a, ∑ b, -(p a b * log (∑ a', p a' b)) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp only [negMulLog, neg_mul, Finset.sum_mul, Finset.sum_neg_distrib]
  have e3 : ∑ a, ∑ b, (∑ b', p a b') * (∑ a', p a' b) = 1 := by
    rw [← Finset.sum_mul_sum, h1, Finset.sum_comm, h1, one_mul]
  have e4 : ∑ a, ∑ b, klTerm (p a b) (∑ b', p a b') (∑ a', p a' b)
      = ∑ a, ∑ b, (-(p a b * log (∑ b', p a b')) + -(p a b * log (∑ a', p a' b))
          - negMulLog (p a b)) - ∑ a, ∑ b, p a b
        + ∑ a, ∑ b, (∑ b', p a b') * (∑ a', p a' b) := by
    simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    simp only [klTerm, negMulLog]
    ring
  rw [e4, e3, h1, e2]
  simp only [e1, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  ring

variable {T : Type*} [MeasurableSpace T]

/-! ### Definitions -/

/-- Shannon entropy (in nats) of the finite-valued map `A` under the measure `κ`. -/
noncomputable def ent {α : Type*} [Fintype α] (κ : Measure T) (A : T → α) : ℝ :=
  ∑ a : α, Real.negMulLog (κ.real (A ⁻¹' {a}))

/-- Conditional mutual information `I(A ; B | C)` (in nats). -/
noncomputable def cmi {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (κ : Measure T) (A : T → α) (B : T → β) (C : T → γ) : ℝ :=
  ent κ (fun t => (A t, C t)) + ent κ (fun t => (B t, C t))
    - ent κ (fun t => (A t, B t, C t)) - ent κ C

/-- The binary entropy function (in nats). -/
noncomputable def binEnt (p : ℝ) : ℝ := Real.negMulLog p + Real.negMulLog (1 - p)

/-! ### Fibres -/

section Fibres

variable {α β : Type*}

omit [MeasurableSpace T] in
/-- The fibre of a pair of maps is the intersection of the fibres. -/
theorem preimage_pair_singleton (A : T → α) (B : T → β) (a : α) (b : β) :
    (fun t => (A t, B t)) ⁻¹' {(a, b)} = A ⁻¹' {a} ∩ B ⁻¹' {b} := by
  ext t
  simp [Prod.ext_iff]

variable [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]

/-- Marginalisation: the fibres of a measurable finite-valued map partition any set. -/
theorem sum_measureReal_fibre_inter (κ : Measure T) [IsFiniteMeasure κ] {A : T → α}
    (hA : Measurable A) (s : Set T) : ∑ a, κ.real (A ⁻¹' {a} ∩ s) = κ.real s := by
  have h := sum_measureReal_preimage_singleton (μ := κ.restrict s) Finset.univ (f := A)
    (fun y _ => hA (measurableSet_singleton y))
  simpa [measureReal_restrict_apply (hA (measurableSet_singleton _))] using h

/-- Marginalisation, with the fibre on the right. -/
theorem sum_measureReal_inter_fibre (κ : Measure T) [IsFiniteMeasure κ] {A : T → α}
    (hA : Measurable A) (s : Set T) : ∑ a, κ.real (s ∩ A ⁻¹' {a}) = κ.real s := by
  simpa [Set.inter_comm] using sum_measureReal_fibre_inter κ hA s

/-- The fibres of a measurable finite-valued map carry the total mass. -/
theorem sum_measureReal_fibre (κ : Measure T) [IsFiniteMeasure κ] {A : T → α}
    (hA : Measurable A) : ∑ a, κ.real (A ⁻¹' {a}) = κ.real Set.univ := by
  simpa using sum_measureReal_fibre_inter κ hA Set.univ

end Fibres

/-- Closes goals `Function.Injective f` for relabelling maps between products. -/
local macro "prod_inj" : tactic =>
  `(tactic| (intro x y h; simp only [Prod.mk.injEq] at h; aesop))

/-! ### Basic properties of the entropy -/

section Ent

variable {α α' β γ : Type*} [Fintype α] [Fintype α'] [Fintype β] [Fintype γ]
  {κ : Measure T} {A : T → α}

/-- The entropy with respect to the zero measure vanishes. -/
theorem ent_zero_measure (A : T → α) : ent (0 : Measure T) A = 0 := by
  simp [ent]

/-- The entropy of a constant map. -/
theorem ent_unit (κ : Measure T) : ent κ (fun _ : T => ()) = negMulLog (κ.real Set.univ) := by
  simp [ent]

/-- Relabelling the values of `A` by an injective map does not change the entropy
(general form, convenient for definitional unfolding of the relabelled map). -/
theorem ent_eq_of_comp {A' : T → α'} (f : α → α') (hf : Function.Injective f)
    (h : ∀ t, A' t = f (A t)) : ent κ A' = ent κ A := by
  obtain rfl : A' = fun t => f (A t) := funext h
  unfold ent
  symm
  refine Fintype.sum_of_injective f hf _ _ (fun a' ha' => ?_) (fun a => ?_)
  · have : (fun t => f (A t)) ⁻¹' {a'} = ∅ := by
      ext t
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
      exact fun h => ha' ⟨A t, h⟩
    simp [this]
  · congr 2
    ext t
    simp [hf.eq_iff]

/-- Relabelling the values of `A` by an injective map does not change the entropy. -/
theorem ent_comp_injective {f : α → α'} (hf : Function.Injective f) :
    ent κ (fun t => f (A t)) = ent κ A :=
  ent_eq_of_comp f hf fun _ => rfl

/-- The entropy of a pair does not depend on the order. -/
theorem ent_pair_comm (κ : Measure T) (A : T → α) (B : T → β) :
    ent κ (fun t => (A t, B t)) = ent κ (fun t => (B t, A t)) :=
  ent_eq_of_comp (fun x : β × α => (x.2, x.1)) (by prod_inj) fun _ => rfl

/-- Adjoining a constant does not change the entropy. -/
theorem ent_pair_unit (κ : Measure T) (A : T → α) : ent κ (fun t => (A t, ())) = ent κ A :=
  ent_eq_of_comp (fun a : α => (a, ())) (by prod_inj) fun _ => rfl

/-- The entropy with respect to a restriction to the fibres of `C`: decomposition of the joint
entropy `H(B, C)`. -/
theorem ent_pair_eq_sum_restrict [MeasurableSpace γ] [MeasurableSingletonClass γ] {C : T → γ}
    (hC : Measurable C) (B : T → β) :
    ent κ (fun t => (B t, C t)) = ∑ c, ent (κ.restrict (C ⁻¹' {c})) B := by
  unfold ent
  rw [Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun b _ => ?_
  rw [preimage_pair_singleton, measureReal_restrict_apply' (hC (measurableSet_singleton c))]

/-- The entropy of `C` as a sum over the fibres of `C`. -/
theorem ent_eq_sum_restrict_unit (κ : Measure T) (C : T → γ) :
    ent κ C = ∑ c, ent (κ.restrict (C ⁻¹' {c})) (fun _ => ()) := by
  simp [ent]

variable [MeasurableSpace α] [MeasurableSingletonClass α]

/-- Entropy of the image measure. -/
theorem ent_map {T' : Type*} [MeasurableSpace T'] {f : T → T'} {A : T' → α}
    (hf : Measurable f) (hA : Measurable A) :
    ent (κ.map f) A = ent κ (fun t => A (f t)) := by
  unfold ent
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_measureReal_apply hf (hA (measurableSet_singleton a))]
  rfl

/-- Lower bound for the entropy with respect to a finite measure. -/
theorem negMulLog_univ_le_ent [IsFiniteMeasure κ] (hA : Measurable A) :
    negMulLog (κ.real Set.univ) ≤ ent κ A := by
  rw [← sum_measureReal_fibre κ hA]
  exact negMulLog_sum_le _ fun _ _ => measureReal_nonneg

/-- Upper bound for the entropy with respect to a finite measure. -/
theorem ent_le_of_isFiniteMeasure [IsFiniteMeasure κ] (hA : Measurable A) :
    ent κ A ≤ negMulLog (κ.real Set.univ) + κ.real Set.univ * log (Fintype.card α) := by
  rw [← sum_measureReal_fibre κ hA]
  exact sum_negMulLog_le fun _ => measureReal_nonneg

/-- The entropy of a map with values in `α` is at most `log |α|`. -/
theorem ent_le_log_card [IsProbabilityMeasure κ] (hA : Measurable A) :
    ent κ A ≤ log (Fintype.card α) := by
  simpa using ent_le_of_isFiniteMeasure (κ := κ) hA

/-- Behaviour of the entropy under scaling of the measure. -/
theorem ent_smul [IsFiniteMeasure κ] (hA : Measurable A) (r : ENNReal) :
    ent (r • κ) A = r.toReal * ent κ A + negMulLog r.toReal * κ.real Set.univ := by
  unfold ent
  simp only [measureReal_ennreal_smul_apply, negMulLog_mul]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, sum_measureReal_fibre κ hA]
  ring

/-- Monotonicity of the entropy: `H(C) ≤ H(B, C)`. -/
theorem ent_le_ent_pair [MeasurableSpace γ] [MeasurableSingletonClass γ] [IsFiniteMeasure κ]
    {C : T → γ} (hA : Measurable A) (hC : Measurable C) :
    ent κ C ≤ ent κ (fun t => (A t, C t)) := by
  rw [ent_pair_eq_sum_restrict hC, ent_eq_sum_restrict_unit]
  refine Finset.sum_le_sum fun c _ => ?_
  rw [ent_unit]
  exact negMulLog_univ_le_ent hA

end Ent

/-! ### Conditional mutual information: relabelling and conditioning -/

section Cmi

variable {α α' β β' γ γ' : Type*} [Fintype α] [Fintype α'] [Fintype β] [Fintype β'] [Fintype γ]
  [Fintype γ'] {κ : Measure T} {A : T → α} {B : T → β} {C : T → γ}

/-- The conditional mutual information with respect to the zero measure vanishes. -/
theorem cmi_zero_measure (A : T → α) (B : T → β) (C : T → γ) :
    cmi (0 : Measure T) A B C = 0 := by
  simp [cmi, ent_zero_measure]

/-- The unconditional mutual information `I(A ; B) = H(A) + H(B) - H(A, B)` (up to the term
`η(κ(T))`, which vanishes for a probability measure). -/
theorem cmi_unit_eq (κ : Measure T) (A : T → α) (B : T → β) :
    cmi κ A B (fun _ : T => ()) =
      ent κ A + ent κ B - ent κ (fun t => (A t, B t)) - negMulLog (κ.real Set.univ) := by
  unfold cmi
  rw [ent_unit, ent_pair_unit, ent_pair_unit,
    ent_eq_of_comp (A := fun t => (A t, B t)) (fun x : α × β => (x.1, x.2, ())) (by prod_inj)
      fun _ => rfl]

/-- `I(A ; B | C) = H(B | C) - H(B | A, C)`. -/
theorem cmi_eq_condEnt_sub (κ : Measure T) (A : T → α) (B : T → β) (C : T → γ) :
    cmi κ A B C = (ent κ (fun t => (B t, C t)) - ent κ C)
      - (ent κ (fun t => (B t, (A t, C t))) - ent κ (fun t => (A t, C t))) := by
  unfold cmi
  rw [ent_eq_of_comp (A := fun t => (B t, (A t, C t)))
    (fun x : β × α × γ => (x.2.1, x.1, x.2.2)) (by prod_inj) fun _ => rfl]
  ring

/-- Symmetry of the conditional mutual information. -/
theorem cmi_comm (κ : Measure T) (A : T → α) (B : T → β) (C : T → γ) :
    cmi κ A B C = cmi κ B A C := by
  unfold cmi
  rw [ent_eq_of_comp (A := fun t => (B t, A t, C t))
    (fun x : β × α × γ => (x.2.1, x.1, x.2.2)) (by prod_inj) fun _ => rfl]
  ring

/-- Chain rule: `I(A ; (B, B') | C) = I(A ; B' | C) + I(A ; B | (B', C))`. -/
theorem cmi_chain (κ : Measure T) (A : T → α) (B : T → β) (B' : T → β') (C : T → γ) :
    cmi κ A (fun t => (B t, B' t)) C = cmi κ A B' C + cmi κ A B (fun t => (B' t, C t)) := by
  unfold cmi
  rw [ent_eq_of_comp (A := fun t => (B t, B' t, C t))
      (fun x : β × β' × γ => ((x.1, x.2.1), x.2.2)) (by prod_inj) fun _ => rfl,
    ent_eq_of_comp (A := fun t => (A t, B t, B' t, C t))
      (fun x : α × β × β' × γ => (x.1, (x.2.1, x.2.2.1), x.2.2.2)) (by prod_inj) fun _ => rfl]
  ring

/-- Conditioning as a sum over the fibres of `C` (restricted, unnormalised measures). -/
theorem cmi_eq_sum_restrict [MeasurableSpace γ] [MeasurableSingletonClass γ]
    (hC : Measurable C) (A : T → α) (B : T → β) :
    cmi κ A B C = ∑ c, cmi (κ.restrict (C ⁻¹' {c})) A B (fun _ => ()) := by
  have h3 : ent κ (fun t => (A t, B t, C t)) = ent κ (fun t => ((A t, B t), C t)) :=
    ent_eq_of_comp (fun x : (α × β) × γ => (x.1.1, x.1.2, x.2)) (by prod_inj) fun _ => rfl
  have h4 : ent κ C = ∑ c, negMulLog ((κ.restrict (C ⁻¹' {c})).real Set.univ) := by
    simp [ent]
  simp only [cmi_unit_eq, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [cmi, h3, h4, ent_pair_eq_sum_restrict hC A, ent_pair_eq_sum_restrict hC B,
    ent_pair_eq_sum_restrict hC fun t => (A t, B t)]

variable [MeasurableSpace α] [MeasurableSingletonClass α] [MeasurableSpace β]
  [MeasurableSingletonClass β] [MeasurableSpace γ] [MeasurableSingletonClass γ]

/-- Conditional mutual information with respect to the image measure. -/
theorem cmi_map {T' : Type*} [MeasurableSpace T'] {f : T → T'} {A : T' → α} {B : T' → β}
    {C : T' → γ} (hf : Measurable f) (hA : Measurable A) (hB : Measurable B)
    (hC : Measurable C) :
    cmi (κ.map f) A B C = cmi κ (fun t => A (f t)) (fun t => B (f t)) (fun t => C (f t)) := by
  unfold cmi
  rw [ent_map hf (hA.prodMk hC), ent_map hf (hB.prodMk hC), ent_map hf (hA.prodMk (hB.prodMk hC)),
    ent_map hf hC]

/-- The conditional mutual information is homogeneous in the measure. -/
theorem cmi_smul [IsFiniteMeasure κ] (hA : Measurable A) (hB : Measurable B) (hC : Measurable C)
    (r : ENNReal) : cmi (r • κ) A B C = r.toReal * cmi κ A B C := by
  unfold cmi
  rw [ent_smul (hA.prodMk hC), ent_smul (hB.prodMk hC), ent_smul (hA.prodMk (hB.prodMk hC)),
    ent_smul hC]
  ring

/-- The conditional mutual information under the conditional measure `κ[| s]`, weighted by
`κ(s)`, is the one under the restriction of `κ` to `s`. -/
theorem measureReal_mul_cmi_cond [IsFiniteMeasure κ] (hA : Measurable A) (hB : Measurable B)
    (hC : Measurable C) (s : Set T) :
    κ.real s * cmi (ProbabilityTheory.cond κ s) A B C = cmi (κ.restrict s) A B C := by
  by_cases h0 : κ s = 0
  · rw [Measure.restrict_eq_zero.2 h0]
    simp [cmi_zero_measure, measureReal_def, h0]
  · rw [ProbabilityTheory.cond, cmi_smul hA hB hC, ← mul_assoc, measureReal_def,
      ENNReal.toReal_inv, mul_inv_cancel₀, one_mul]
    exact ENNReal.toReal_ne_zero.2 ⟨h0, measure_ne_top _ _⟩

/-- Conditioning on the value of `C`:
`I(A ; B | C) = ∑ c, P(C = c) I(A ; B)` with the latter computed under `κ[| C = c]`. -/
theorem cmi_eq_sum_cond [IsFiniteMeasure κ] (hA : Measurable A) (hB : Measurable B)
    (hC : Measurable C) :
    cmi κ A B C = ∑ c : γ, κ.real (C ⁻¹' {c})
      * cmi (ProbabilityTheory.cond κ (C ⁻¹' {c})) A B (fun _ => ()) := by
  rw [cmi_eq_sum_restrict hC]
  exact Finset.sum_congr rfl fun c _ => (measureReal_mul_cmi_cond hA hB measurable_const _).symm

/-! ### Gibbs' inequality: nonnegativity and the equality case -/

private theorem cmi_unit_eq_sum_klTerm [IsProbabilityMeasure κ] (hA : Measurable A)
    (hB : Measurable B) :
    cmi κ A B (fun _ : T => ()) = ∑ a, ∑ b, klTerm (κ.real (A ⁻¹' {a} ∩ B ⁻¹' {b}))
      (κ.real (A ⁻¹' {a})) (κ.real (B ⁻¹' {b})) := by
  have hP : ∀ a, ∑ b, κ.real (A ⁻¹' {a} ∩ B ⁻¹' {b}) = κ.real (A ⁻¹' {a}) :=
    fun a => sum_measureReal_inter_fibre κ hB _
  have hQ : ∀ b, ∑ a, κ.real (A ⁻¹' {a} ∩ B ⁻¹' {b}) = κ.real (B ⁻¹' {b}) :=
    fun b => sum_measureReal_fibre_inter κ hA _
  have h1 : ∑ a, ∑ b, κ.real (A ⁻¹' {a} ∩ B ⁻¹' {b}) = 1 := by
    simp only [hP]
    rw [sum_measureReal_fibre κ hA]
    simp
  have h := mutual_info_sum (fun a b => κ.real (A ⁻¹' {a} ∩ B ⁻¹' {b})) h1
  simp only [hP, hQ] at h
  rw [← h, cmi_unit_eq]
  simp [ent, Fintype.sum_prod_type, preimage_pair_singleton]

omit [Fintype α] [Fintype β] [MeasurableSpace α] [MeasurableSingletonClass α]
  [MeasurableSpace β] [MeasurableSingletonClass β] in
private theorem klTerm_measure_nonneg [IsProbabilityMeasure κ] (a : α) (b : β) :
    0 ≤ klTerm (κ.real (A ⁻¹' {a} ∩ B ⁻¹' {b})) (κ.real (A ⁻¹' {a})) (κ.real (B ⁻¹' {b})) :=
  klTerm_nonneg measureReal_nonneg (measureReal_mono Set.inter_subset_left)
    (measureReal_mono Set.inter_subset_right)

/-- The mutual information `I(A ; B)` is nonnegative. -/
theorem cmi_unit_nonneg [IsProbabilityMeasure κ] (hA : Measurable A) (hB : Measurable B) :
    0 ≤ cmi κ A B (fun _ : T => ()) := by
  rw [cmi_unit_eq_sum_klTerm hA hB]
  exact Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => klTerm_measure_nonneg a b

/-- Vanishing mutual information implies independence. -/
theorem indep_of_cmi_eq_zero [IsProbabilityMeasure κ] (hA : Measurable A) (hB : Measurable B)
    (h : cmi κ A B (fun _ : T => ()) = 0) :
    ∀ a b, κ.real (A ⁻¹' {a} ∩ B ⁻¹' {b}) = κ.real (A ⁻¹' {a}) * κ.real (B ⁻¹' {b}) := by
  rw [cmi_unit_eq_sum_klTerm hA hB] at h
  intro a b
  have h' := (Finset.sum_eq_zero_iff_of_nonneg
    (fun a _ => Finset.sum_nonneg fun b _ => klTerm_measure_nonneg (κ := κ) (A := A) (B := B)
      a b)).1 h a (Finset.mem_univ a)
  have h'' := (Finset.sum_eq_zero_iff_of_nonneg
    (fun b _ => klTerm_measure_nonneg (κ := κ) (A := A) (B := B) a b)).1 h' b (Finset.mem_univ b)
  exact eq_of_klTerm_eq_zero measureReal_nonneg (measureReal_mono Set.inter_subset_left)
    (measureReal_mono Set.inter_subset_right) h''

/-- Strong subadditivity: the conditional mutual information is nonnegative. -/
theorem cmi_nonneg [IsFiniteMeasure κ] (hA : Measurable A) (hB : Measurable B)
    (hC : Measurable C) : 0 ≤ cmi κ A B C := by
  rw [cmi_eq_sum_cond hA hB hC]
  refine Finset.sum_nonneg fun c _ => ?_
  by_cases h0 : κ (C ⁻¹' {c}) = 0
  · simp [measureReal_def, h0]
  · have := ProbabilityTheory.cond_isProbabilityMeasure h0
    exact mul_nonneg measureReal_nonneg (cmi_unit_nonneg hA hB)

/-! ### Upper bounds -/

/-- `I(A ; B | C) ≤ H(B | C)`. -/
theorem cmi_le_condEnt [IsFiniteMeasure κ] (hA : Measurable A) (hB : Measurable B)
    (hC : Measurable C) :
    cmi κ A B C ≤ ent κ (fun t => (B t, C t)) - ent κ C := by
  rw [cmi_eq_condEnt_sub]
  have := ent_le_ent_pair (κ := κ) hB (hA.prodMk hC)
  linarith

/-- Conditioning does not increase the entropy: `H(B | C) ≤ H(B)`. -/
theorem condEnt_le_ent [IsProbabilityMeasure κ] (hB : Measurable B) (hC : Measurable C) :
    ent κ (fun t => (B t, C t)) - ent κ C ≤ ent κ B := by
  have h := cmi_unit_nonneg (κ := κ) hB hC
  rw [cmi_unit_eq, probReal_univ, negMulLog_one] at h
  linarith

/-- `I(A ; B | C) ≤ log |β|`. -/
theorem cmi_le_log_card [IsProbabilityMeasure κ] (hA : Measurable A) (hB : Measurable B)
    (hC : Measurable C) : cmi κ A B C ≤ log (Fintype.card β) :=
  (cmi_le_condEnt hA hB hC).trans ((condEnt_le_ent hB hC).trans (ent_le_log_card hB))

/-- Data processing: replacing `B` by a function of `(B, C)` does not increase
`I(A ; B | C)`. -/
theorem cmi_comp_le [MeasurableSpace β'] [MeasurableSingletonClass β'] [IsFiniteMeasure κ]
    (hA : Measurable A) (hB : Measurable B) (hC : Measurable C) (f : β → γ → β') :
    cmi κ A (fun t => f (B t) (C t)) C ≤ cmi κ A B C := by
  have hB' : Measurable fun t => f (B t) (C t) :=
    (Measurable.of_discrete (f := fun x : β × γ => f x.1 x.2)).comp (hB.prodMk hC)
  have h1 : cmi κ A (fun t => (B t, f (B t) (C t))) C = cmi κ A B C := by
    unfold cmi
    rw [ent_eq_of_comp (A := fun t => (B t, C t))
        (fun x : β × γ => ((x.1, f x.1 x.2), x.2)) (by prod_inj) fun _ => rfl,
      ent_eq_of_comp (A := fun t => (A t, B t, C t))
        (fun x : α × β × γ => (x.1, (x.2.1, f x.2.1 x.2.2), x.2.2)) (by prod_inj) fun _ => rfl]
  rw [← h1, cmi_chain]
  linarith [cmi_nonneg (κ := κ) hA hB (hB'.prodMk hC)]

end Cmi

/-! ### The binary entropy and a Fano-type inequality -/

/-- The binary entropy is at most `log 2` on `[0, 1]`. -/
theorem binEnt_le_log_two {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) : binEnt p ≤ log 2 := by
  have h := sum_negMulLog_le (p := fun b : Bool => if b then p else 1 - p)
    (fun b => by cases b <;> simp <;> linarith)
  simpa [binEnt] using h

/-- The binary entropy is continuous. -/
theorem continuous_binEnt : Continuous binEnt :=
  continuous_negMulLog.add (continuous_negMulLog.comp (continuous_const.sub continuous_id))

@[simp]
theorem binEnt_zero : binEnt 0 = 0 := by
  simp [binEnt]

@[simp]
theorem binEnt_one : binEnt 1 = 0 := by
  simp [binEnt]

section Fano

variable {α γ δ : Type*} [Fintype α] [Fintype γ] [Fintype δ]
  [MeasurableSpace α] [MeasurableSingletonClass α] [MeasurableSpace γ]
  [MeasurableSingletonClass γ] [MeasurableSpace δ] [MeasurableSingletonClass δ]
  {κ : Measure T} {A : T → α} {C : T → γ} {D D' : T → δ}

/-- If all fibres of `D` except the one over `d₀` are null, then the entropy of `D` is
`η(κ(T))` (which is `0` for a probability measure). -/
theorem ent_eq_of_fibre_null [IsFiniteMeasure κ] (hD : Measurable D) (d₀ : δ)
    (h : ∀ d, d ≠ d₀ → κ (D ⁻¹' {d}) = 0) : ent κ D = negMulLog (κ.real Set.univ) := by
  have h0 : ∀ d, d ≠ d₀ → κ.real (D ⁻¹' {d}) = 0 := fun d hd => by
    simp [measureReal_def, h d hd]
  rw [← sum_measureReal_fibre κ hD, Finset.sum_eq_single d₀ (fun d _ hd => h0 d hd) (by simp)]
  unfold ent
  rw [Finset.sum_eq_single d₀ (fun d _ hd => by rw [h0 d hd, negMulLog_zero]) (by simp)]

/-- Fano's inequality: `H(D | D') ≤ h(P(D ≠ D')) + P(D ≠ D') log |δ|`. -/
theorem condEnt_le_fano [IsProbabilityMeasure κ] (hD : Measurable D) (hD' : Measurable D') :
    ent κ (fun t => (D t, D' t)) - ent κ D'
      ≤ binEnt (κ.real {t | D t ≠ D' t})
        + κ.real {t | D t ≠ D' t} * log (Fintype.card δ) := by
  classical
  -- the error indicator `E = 1[D ≠ D']`
  set E : T → Bool := fun t => decide (D t ≠ D' t) with hEdef
  have hE : Measurable E :=
    (Measurable.of_discrete (f := fun x : δ × δ => decide (x.1 ≠ x.2))).comp (hD.prodMk hD')
  have hEt : E ⁻¹' {true} = {t | D t ≠ D' t} := by
    ext t
    simp [E]
  have hEf : E ⁻¹' {false} = {t | D t ≠ D' t}ᶜ := by
    ext t
    simp [E]
  have hmeas : MeasurableSet {t | D t ≠ D' t} := hEt ▸ hE (measurableSet_singleton true)
  -- `H(D, D') = H(D, E, D')`
  have ha : ent κ (fun t => (D t, (E t, D' t))) = ent κ (fun t => (D t, D' t)) :=
    ent_eq_of_comp (A := fun t => (D t, D' t))
      (fun x : δ × δ => (x.1, decide (x.1 ≠ x.2), x.2)) (by prod_inj) fun _ => rfl
  -- `H(E | D') ≤ H(E) = h(P(D ≠ D'))`
  have hb := condEnt_le_ent (κ := κ) hE hD'
  have hc : ent κ E = binEnt (κ.real {t | D t ≠ D' t}) := by
    unfold ent binEnt
    rw [Fintype.sum_bool, hEt, hEf, probReal_compl_eq_one_sub hmeas]
  -- `H(D | E, D') ≤ P(D ≠ D') log |δ|`
  have hd : ent κ (fun t => (D t, (E t, D' t))) - ent κ (fun t => (E t, D' t))
      ≤ κ.real {t | D t ≠ D' t} * log (Fintype.card δ) := by
    rw [ent_pair_eq_sum_restrict (hE.prodMk hD') D,
      ent_eq_sum_restrict_unit κ (fun t => (E t, D' t)), ← Finset.sum_sub_distrib]
    have key : ∀ x : Bool × δ,
        ent (κ.restrict ((fun t => (E t, D' t)) ⁻¹' {x})) D
          - ent (κ.restrict ((fun t => (E t, D' t)) ⁻¹' {x})) (fun _ => ())
        ≤ if x.1 then κ.real (E ⁻¹' {true} ∩ D' ⁻¹' {x.2}) * log (Fintype.card δ) else 0 := by
      rintro ⟨e, d'⟩
      rw [ent_unit]
      cases e
      · simp only [Bool.false_eq_true, ite_false, sub_nonpos]
        refine (ent_eq_of_fibre_null hD d' fun d hd => ?_).le
        rw [Measure.restrict_apply (hD (measurableSet_singleton d))]
        convert measure_empty (μ := κ)
        ext t
        simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff, Prod.mk.injEq,
          Set.mem_empty_iff_false, iff_false, not_and, E]
        intro h1 h2 h3
        simp only [ne_eq, decide_eq_false_iff_not, not_not] at h2
        exact hd (h1.symm.trans (h2.trans h3))
      · simp only [ite_true]
        have h := ent_le_of_isFiniteMeasure
          (κ := κ.restrict ((fun t => (E t, D' t)) ⁻¹' {(true, d')})) hD
        rw [measureReal_restrict_apply_univ, preimage_pair_singleton] at h ⊢
        linarith
    refine (Finset.sum_le_sum fun x _ => key x).trans_eq ?_
    rw [Fintype.sum_prod_type, Fintype.sum_bool]
    simp only [ite_true, Bool.false_eq_true, ite_false, Finset.sum_const_zero, add_zero]
    rw [← Finset.sum_mul, sum_measureReal_inter_fibre κ hD', hEt]
  linarith

/-- Fano-type continuity estimate: replacing `D` by `D'` changes `I(A ; D | C)` by at most
`h(P(D ≠ D')) + P(D ≠ D') log |δ|`. -/
theorem cmi_le_add_fano [IsProbabilityMeasure κ] (hA : Measurable A) (hC : Measurable C)
    (hD : Measurable D) (hD' : Measurable D') :
    cmi κ A D C ≤ cmi κ A D' C + binEnt (κ.real {t | D t ≠ D' t})
      + κ.real {t | D t ≠ D' t} * log (Fintype.card δ) := by
  -- `I(A ; D | C) ≤ I(A ; (D, D') | C) = I(A ; D' | C) + I(A ; D | (D', C))`
  have h1 : cmi κ A D C ≤ cmi κ A (fun t => (D t, D' t)) C :=
    cmi_comp_le hA (hD.prodMk hD') hC fun x _ => x.1
  have h2 := cmi_chain κ A D D' C
  -- `I(A ; D | (D', C)) ≤ H(D | D', C) ≤ H(D | D')`
  have h3 := cmi_le_condEnt (κ := κ) hA hD (hD'.prodMk hC)
  have h4 := cmi_nonneg (κ := κ) hC hD hD'
  have h5 : ent κ (fun t => (C t, D t, D' t)) = ent κ (fun t => (D t, (D' t, C t))) :=
    ent_eq_of_comp (A := fun t => (D t, (D' t, C t)))
      (fun x : δ × δ × γ => (x.2.2, x.1, x.2.1)) (by prod_inj) fun _ => rfl
  rw [cmi, h5, ent_pair_comm κ C D'] at h4
  have h6 := condEnt_le_fano (κ := κ) hD hD'
  linarith

end Fano

/-! ### Measurability in a parameter -/

section Kernel

variable {Ω α β γ : Type*} [MeasurableSpace Ω] [Fintype α] [Fintype β] [Fintype γ]
  [MeasurableSpace α] [MeasurableSingletonClass α] [MeasurableSpace β]
  [MeasurableSingletonClass β] [MeasurableSpace γ] [MeasurableSingletonClass γ]

/-- The entropy of a jointly measurable family of maps with respect to a kernel depends
measurably on the parameter. -/
theorem measurable_ent_kernel (κ : ProbabilityTheory.Kernel Ω T)
    [ProbabilityTheory.IsSFiniteKernel κ] {A : Ω × T → α} (hA : Measurable A) :
    Measurable fun x => ent (κ x) (fun t => A (x, t)) := by
  unfold ent
  refine Finset.measurable_fun_sum _ fun a _ => ?_
  have h := ProbabilityTheory.Kernel.measurable_kernel_prodMk_left (κ := κ)
    (hA (measurableSet_singleton a))
  exact continuous_negMulLog.measurable.comp h.ennreal_toReal

/-- The conditional mutual information of jointly measurable families of maps with respect to
a kernel depends measurably on the parameter. -/
theorem measurable_cmi_kernel (κ : ProbabilityTheory.Kernel Ω T)
    [ProbabilityTheory.IsSFiniteKernel κ] {A : Ω × T → α} {B : Ω × T → β} {C : Ω × T → γ}
    (hA : Measurable A) (hB : Measurable B) (hC : Measurable C) :
    Measurable fun x =>
      cmi (κ x) (fun t => A (x, t)) (fun t => B (x, t)) (fun t => C (x, t)) := by
  unfold cmi
  exact (((measurable_ent_kernel κ (hA.prodMk hC)).add
    (measurable_ent_kernel κ (hB.prodMk hC))).sub
    (measurable_ent_kernel κ (hA.prodMk (hB.prodMk hC)))).sub (measurable_ent_kernel κ hC)

end Kernel

end RationalBilliards
