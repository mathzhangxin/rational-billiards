/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Strata.AbelianStratum

/-!
# Compact sets of good points

`lusin_compact`: Lusin's theorem for finite measures that are inner regular for compact sets;
`exists_compact_good`: a property that holds almost surely holds on a compact set of nearly full
mass, with continuity of given measurable functions. Used for the sheets and the scales of Section
8 (tex 3359–3364).
-/

open MeasureTheory Filter Topology Set TopologicalSpace
open scoped ENNReal NNReal MatrixGroups CompactlySupported

namespace RationalBilliards
namespace SheetsScales

/-- **Lusin's theorem** (for finite measures inner regular for compact sets): a measurable map
into a second countable space is continuous on a compact set whose complement has mass `< ε`.
Proof: for each set `B` of a countable basis, compact sets inside `f⁻¹ B` and its complement
with small leftovers; on their union `f⁻¹ B` is relatively open. -/
theorem lusin_compact {Y Z : Type*} [TopologicalSpace Y] [T2Space Y] [MeasurableSpace Y]
    [BorelSpace Y] [TopologicalSpace Z] [SecondCountableTopology Z] [MeasurableSpace Z]
    [OpensMeasurableSpace Z] (ν : Measure Y) [IsFiniteMeasure ν] [ν.InnerRegularCompactLTTop]
    {f : Y → Z} (hf : Measurable f) {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ K : Set Y, IsCompact K ∧ ContinuousOn f K ∧ ν Kᶜ < ε := by
  set b := countableBasis Z with hb
  have : Countable b := (countable_countableBasis Z).to_subtype
  have hε2 : ε / 2 ≠ 0 := (ENNReal.div_pos hε (by norm_num)).ne'
  have hε4 : ε / 2 / 2 ≠ 0 := (ENNReal.div_pos hε2 (by norm_num)).ne'
  obtain ⟨δ, hδp, hδ⟩ := ENNReal.exists_pos_sum_of_countable' hε4 b
  have hA : ∀ B : b, MeasurableSet (f ⁻¹' (B : Set Z)) := fun B =>
    hf (isOpen_of_mem_countableBasis B.2).measurableSet
  choose K₁ hK₁s hK₁c hK₁ using fun B : b =>
    (hA B).exists_isCompact_sdiff_lt (measure_ne_top ν _) (hδp B).ne'
  choose K₂ hK₂s hK₂c hK₂ using fun B : b =>
    (hA B).compl.exists_isCompact_sdiff_lt (measure_ne_top ν _) (hδp B).ne'
  obtain ⟨K₀, -, hK₀c, hK₀⟩ :=
    (MeasurableSet.univ (α := Y)).exists_isCompact_sdiff_lt (measure_ne_top ν _) hε2
  set K := K₀ ∩ ⋂ B : b, (K₁ B ∪ K₂ B) with hK
  have hKc : IsCompact K :=
    hK₀c.inter_right (isClosed_iInter fun B => (hK₁c B).isClosed.union (hK₂c B).isClosed)
  refine ⟨K, hKc, ?_, ?_⟩
  · -- on `K`, `f ⁻¹' B` is the complement of the closed set `K₂ B`
    have hrel : ∀ B : b, f ⁻¹' (B : Set Z) ∩ K = (K₂ B)ᶜ ∩ K := by
      intro B; ext p
      simp only [mem_inter_iff, mem_compl_iff]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨fun h3 => hK₂s B h3 h1, h2⟩
      · rintro ⟨h1, h2⟩
        have hp : p ∈ K₁ B ∪ K₂ B := (mem_iInter.1 h2.2) B
        rcases hp with hp | hp
        · exact ⟨hK₁s B hp, h2⟩
        · exact absurd hp h1
    rw [continuousOn_iff']
    intro t ht
    refine ⟨⋃ B : {B : b | (B : Set Z) ⊆ t}, (K₂ B.1)ᶜ,
      isOpen_iUnion fun B => (hK₂c B.1).isClosed.isOpen_compl, ?_⟩
    have ht' : t = ⋃ B : {B : b | (B : Set Z) ⊆ t}, (B.1 : Set Z) := by
      apply Subset.antisymm
      · intro z hz
        obtain ⟨B, hB, hzB, hBt⟩ := (isBasis_countableBasis Z).exists_subset_of_mem_open hz ht
        exact mem_iUnion.2 ⟨⟨⟨B, hB⟩, hBt⟩, hzB⟩
      · exact iUnion_subset fun B => B.2
    conv_lhs => rw [ht']
    rw [preimage_iUnion, iUnion_inter, iUnion_inter]
    exact iUnion_congr fun B => hrel B.1
  · have hsub : Kᶜ ⊆ (univ \ K₀) ∪ ⋃ B : b, ((f ⁻¹' (B : Set Z)) \ K₁ B ∪
        ((f ⁻¹' (B : Set Z))ᶜ \ K₂ B)) := by
      intro p hp
      simp only [hK, mem_compl_iff, mem_inter_iff, mem_iInter, not_and,
        mem_union] at hp
      by_cases h0 : p ∈ K₀
      · obtain ⟨B, hB⟩ := not_forall.1 (hp h0)
        refine Or.inr (mem_iUnion.2 ⟨B, ?_⟩)
        simp only [mem_union, Set.mem_sdiff] at hB ⊢
        by_cases hfB : f p ∈ (B : Set Z)
        · exact Or.inl ⟨hfB, fun h => hB (Or.inl h)⟩
        · exact Or.inr ⟨hfB, fun h => hB (Or.inr h)⟩
      · exact Or.inl ⟨mem_univ _, h0⟩
    calc ν Kᶜ ≤ ν (univ \ K₀) + ∑' B : b, (δ B + δ B) := by
          refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
          gcongr
          refine (measure_iUnion_le _).trans (tsum_le_tsum fun B => ?_)
          exact (measure_union_le _ _).trans (add_le_add (hK₁ B).le (hK₂ B).le)
      _ < ε / 2 + ε / 2 := by
          rw [tsum_add]
          refine ENNReal.add_lt_add_of_lt_of_le (by finiteness) hK₀ ?_
          calc ∑' B, δ B + ∑' B, δ B ≤ ε / 2 / 2 + ε / 2 / 2 := add_le_add hδ.le hδ.le
            _ = ε / 2 := by
              exact ENNReal.add_halves _
      _ = ε := ENNReal.add_halves ε

/-- **A compact set of good points**: an almost sure property holds at every point of a compact
set whose complement has mass `< ε` (inner regularity on a measurable conull subset). -/
theorem exists_compact_good {Y : Type*} [TopologicalSpace Y] [T2Space Y] [MeasurableSpace Y]
    [BorelSpace Y] (ν : Measure Y) [IsFiniteMeasure ν] [ν.InnerRegularCompactLTTop]
    {P : Y → Prop} (hP : ∀ᵐ y ∂ν, P y) {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ K : Set Y, IsCompact K ∧ (∀ y ∈ K, P y) ∧ ν Kᶜ < ε := by
  set T := toMeasurable ν {y | ¬ P y} with hT
  have hT0 : ν T = 0 := by rw [hT, measure_toMeasurable]; exact ae_iff.1 hP
  obtain ⟨K, hKs, hKc, hK⟩ :=
    (measurableSet_toMeasurable ν _).compl.exists_isCompact_sdiff_lt (measure_ne_top ν _) hε
  refine ⟨K, hKc, fun y hy => ?_, ?_⟩
  · by_contra h
    exact hKs hy (subset_toMeasurable ν {y | ¬ P y} h)
  · have hsub : Kᶜ ⊆ (Tᶜ \ K) ∪ T := by
      intro y hy
      by_cases h : y ∈ T
      · exact Or.inr h
      · exact Or.inl ⟨h, hy⟩
    calc ν Kᶜ ≤ ν (Tᶜ \ K) + ν T := (measure_mono hsub).trans (measure_union_le _ _)
      _ < ε := by rw [hT0, add_zero]; exact hK

open Dynamics

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)}

end SheetsScales
end RationalBilliards
