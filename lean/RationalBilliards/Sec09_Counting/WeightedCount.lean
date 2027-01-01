/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import Mathlib.MeasureTheory.Integral.Lebesgue.Add

/-!
# The weighted count with a common partner distribution

This file proves Lemma 9.3 of the paper.  A partner is drawn from a finite measure `κ` on `X`.
Each outcome `o` has a family `Cand o` of candidates, and the candidate `c` succeeds on the
measurable set `S o c ⊆ X`.  Let `d_o = ⨆ c, κ (S o c)` be the best success probability for the
outcome `o`.  If for every finite set of outcomes and every choice of one candidate for each of
them, at most `M` of the chosen candidates succeed for `κ`-almost every partner, then
`∑ o, d_o ≤ M * κ univ` (`weighted_count`).

The proof: for a finite set `J` of outcomes and `δ > 0` choose for each `o ∈ J` a candidate
`c o` with `d_o ≤ κ (S o (c o)) + δ / (|J| + 1)`; then
`∑_{o ∈ J} κ (S o (c o)) = ∫ ∑_{o ∈ J} 1_{S o (c o)} dκ ≤ M * κ univ`.  Let `δ ↓ 0` and take the
supremum over `J`.

The candidates are chosen only for the outcomes in the finite set (`c : (o : J) → Cand o`), so that
outcomes without candidates (for which `d_o = 0`) are allowed.
-/

open MeasureTheory
open scoped ENNReal

namespace RationalBilliards

/-- a finite supremum of measures of sets is attained up to `ε` -/
private lemma exists_iSup_measure_le_add {X : Type*} [MeasurableSpace X] (κ : Measure X)
    [IsFiniteMeasure κ] {C : Type*} [Nonempty C] (T : C → Set X) {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ c, ⨆ c, κ (T c) ≤ κ (T c) + ε := by
  have hfin : ⨆ c, κ (T c) ≠ ∞ :=
    ne_top_of_le_ne_top (measure_ne_top κ Set.univ)
      (iSup_le fun c => measure_mono (Set.subset_univ _))
  by_cases h0 : ⨆ c, κ (T c) = 0
  · exact ⟨Classical.arbitrary C, by rw [h0]; exact zero_le⟩
  · obtain ⟨c, hc⟩ := lt_iSup_iff.1 (ENNReal.sub_lt_self hfin h0 hε)
    exact ⟨c, tsub_le_iff_right.1 hc.le⟩

/-- **Lemma 9.3 (weighted count).**  `X` is the partner space with the common kernel `κ`;
`O` the outcomes; `Cand o` the candidates with outcome `o`; `S o c` the success set of the
candidate `c`.  If for every finite set `J` of outcomes and every choice of one candidate for
each outcome in `J`, at most `M` of the chosen candidates succeed for `κ`-almost every partner,
then the suprema over the candidates of the success probabilities sum to at most `M` (times the
total mass of `κ`). -/
theorem weighted_count {X : Type*} [MeasurableSpace X] (κ : Measure X) [IsFiniteMeasure κ]
    {O : Type*} {Cand : O → Type*} (S : (o : O) → Cand o → Set X)
    (hS : ∀ o c, MeasurableSet (S o c)) (M : ℕ)
    (hM : ∀ (J : Finset O) (c : (o : J) → Cand o),
      ∀ᵐ a ∂κ, {o : J | a ∈ S o (c o)}.encard ≤ M) :
    ∑' o, ⨆ c, κ (S o c) ≤ M * κ Set.univ := by
  classical
  rw [tsum_eq_iSup_sum]
  refine iSup_le fun J₀ => ?_
  -- outcomes without candidates do not contribute
  obtain ⟨J, hJ⟩ : ∃ J : Finset O, J = J₀.filter fun o => Nonempty (Cand o) := ⟨_, rfl⟩
  have hJne : ∀ o ∈ J, Nonempty (Cand o) := fun o ho => by
    rw [hJ, Finset.mem_filter] at ho
    exact ho.2
  have hsum : ∑ o ∈ J₀, ⨆ c, κ (S o c) = ∑ o : J, ⨆ c, κ (S o c) := by
    rw [Finset.sum_coe_sort J fun o => ⨆ c, κ (S o c), hJ]
    refine (Finset.sum_filter_of_ne fun o _ ho => ?_).symm
    by_contra hemp
    rw [not_nonempty_iff] at hemp
    exact ho (by rw [iSup_of_empty]; rfl)
  rw [hsum]
  refine ENNReal.le_of_forall_pos_le_add fun δ hδ _ => ?_
  -- the choice of nearly optimal candidates
  obtain ⟨ε, hε⟩ : ∃ ε : ℝ≥0∞, ε = δ / (J.card + 1) := ⟨_, rfl⟩
  have hε0 : ε ≠ 0 := by
    rw [hε]
    exact (ENNReal.div_pos (by exact_mod_cast hδ.ne') (by finiteness)).ne'
  have hεsum : J.card * ε ≤ δ := by
    calc (J.card : ℝ≥0∞) * ε ≤ (J.card + 1) * (δ / (J.card + 1)) := by
          rw [hε]
          gcongr
          exact le_self_add
      _ ≤ δ := ENNReal.mul_div_le
  have hex : ∀ o : J, ∃ c : Cand o, ⨆ c, κ (S o c) ≤ κ (S o c) + ε := fun o =>
    haveI := hJne o o.2
    exists_iSup_measure_le_add κ (S o) hε0
  choose c hc using hex
  -- the count
  have hcount : ∑ o : J, κ (S o (c o)) ≤ M * κ Set.univ := by
    have h1 : ∑ o : J, κ (S o (c o)) =
        ∫⁻ a, ∑ o : J, (S o (c o)).indicator (fun _ => (1 : ℝ≥0∞)) a ∂κ := by
      rw [lintegral_finsetSum _ fun (o : J) _ => measurable_const.indicator (hS o (c o))]
      refine Finset.sum_congr rfl fun o _ => ?_
      rw [lintegral_indicator (hS o (c o)), lintegral_const, one_mul,
        Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
    rw [h1, ← lintegral_const]
    refine lintegral_mono_ae ?_
    filter_upwards [hM J c] with a ha
    have h3 : {o : J | a ∈ S o (c o)} =
        ((Finset.univ.filter fun o : J => a ∈ S o (c o) : Finset J) : Set J) := by
      ext o
      simp
    rw [h3, Set.encard_coe_eq_coe_finsetCard, Nat.cast_le] at ha
    have h2 : ∑ o : J, (S o (c o)).indicator (fun _ => (1 : ℝ≥0∞)) a =
        ((Finset.univ.filter fun o : J => a ∈ S o (c o)).card : ℝ≥0∞) := by
      rw [Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun o _ => ?_
      by_cases h : a ∈ S o (c o) <;> simp [h]
    rw [h2]
    exact_mod_cast ha
  calc ∑ o : J, ⨆ c, κ (S o c) ≤ ∑ o : J, (κ (S o (c o)) + ε) :=
        Finset.sum_le_sum fun o _ => hc o
    _ = ∑ o : J, κ (S o (c o)) + J.card * ε := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_coe,
          nsmul_eq_mul]
    _ ≤ M * κ Set.univ + δ := add_le_add hcount hεsum

end RationalBilliards
