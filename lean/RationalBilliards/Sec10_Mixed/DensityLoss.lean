/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec08_Matching.PatchCharts
import RationalBilliards.Sec08_Matching.ChartInterface

/-!
# The loss of the selected densities on a restricted set

`lintegral_selInd_diff_le`: the mass that the densities of the selected patches lose when the
sources are restricted to a set (Sections 8.2 and 10). Paper: tex 4179–4185, 4362, 3353, 3359–3361.
-/

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric Topology
open scoped ENNReal NNReal MatrixGroups CompactlySupported

namespace RationalBilliards
namespace Sat7Mix

/-! ## 3. The source retained as well -/

section SrcPartner

open DiscreteLoss PatchCharts ExperimentCore

variable {X 𝒱 Pt Y : Type} [MeasurableSpace X] [MeasurableSpace 𝒱] [MeasurableSpace Pt]
  [MeasurableSpace Y]

/-- the source loss of the selected densities on `G ∩ Bᶜ` -/
theorem lintegral_selInd_diff_le (ρ : Measure X) (E : Set X) {K : ℕ} (A : Fin K → Set X)
    (G : Set X) {B : Set X} (hB : MeasurableSet B) :
    ∫⁻ ω in E, ENNReal.ofReal (1 - ∑ i, selInd A (G ∩ Bᶜ) i ω) ∂ρ ≤
      ∫⁻ ω in E, ENNReal.ofReal (1 - ∑ i, selInd A G i ω) ∂ρ + ρ B := by
  have hpt : ∀ ω, ENNReal.ofReal (1 - ∑ i, selInd A (G ∩ Bᶜ) i ω) ≤
      ENNReal.ofReal (1 - ∑ i, selInd A G i ω) + B.indicator 1 ω := by
    intro ω
    rw [sum_selInd, sum_selInd]
    by_cases hω : ω ∈ B
    · have h0 : ω ∉ G ∩ Bᶜ ∩ ⋃ i, A i := fun h => h.1.2 hω
      rw [indicator_of_mem hω, indicator_of_notMem h0]
      simp
    · rw [indicator_of_notMem hω, add_zero]
      have e : (G ∩ Bᶜ ∩ ⋃ i, A i).indicator (1 : X → ℝ) ω = (G ∩ ⋃ i, A i).indicator 1 ω := by
        by_cases h : ω ∈ G ∩ ⋃ i, A i
        · have h1 : ω ∈ G ∩ Bᶜ ∩ ⋃ i, A i := ⟨⟨h.1, hω⟩, h.2⟩
          rw [indicator_of_mem h, indicator_of_mem h1]
        · have h1 : ω ∉ G ∩ Bᶜ ∩ ⋃ i, A i := fun h' => h ⟨h'.1.1, h'.2⟩
          rw [indicator_of_notMem h, indicator_of_notMem h1]
      rw [e]
  calc ∫⁻ ω in E, ENNReal.ofReal (1 - ∑ i, selInd A (G ∩ Bᶜ) i ω) ∂ρ
      ≤ ∫⁻ ω in E, (ENNReal.ofReal (1 - ∑ i, selInd A G i ω) + B.indicator 1 ω) ∂ρ :=
        lintegral_mono hpt
    _ = ∫⁻ ω in E, ENNReal.ofReal (1 - ∑ i, selInd A G i ω) ∂ρ +
          ∫⁻ ω in E, B.indicator 1 ω ∂ρ :=
        lintegral_add_right _ (measurable_one.indicator hB)
    _ ≤ _ := by
        gcongr
        rw [lintegral_indicator_one hB]
        exact Measure.restrict_apply_le _ _

omit [MeasurableSpace X] in
lemma selInd_mono {K : ℕ} (A : Fin K → Set X) {G G' : Set X} (h : G ⊆ G') (i : Fin K) (ω : X) :
    selInd A G i ω ≤ selInd A G' i ω := by
  unfold selInd
  exact indicator_le_indicator_of_subset (inter_subset_inter_left _ (inter_subset_inter_left _ h))
    (fun _ => zero_le_one) ω

omit [MeasurableSpace X] in
lemma selInd_eq_zero {K : ℕ} (A : Fin K → Set X) {G : Set X} (i : Fin K) {ω : X} (h : ω ∉ G) :
    selInd A G i ω = 0 := by
  have h1 : ω ∉ G ∩ A i ∩ ⋂ i' : Fin K, ⋂ (_ : i' < i), (A i')ᶜ := fun h' => h h'.1.1
  exact indicator_of_notMem h1 _

end SrcPartner

end Sat7Mix
end RationalBilliards
