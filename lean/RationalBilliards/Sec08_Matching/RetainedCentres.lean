/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec08_Matching.ChartInterface

/-!
# The retention of the terminal centres (Lemma 8.8, "The retained set")

`exists_partner_retention_terminal`: outside a set of small loss the terminal centres of the
retained pairs lie in a compact set on which the rays vary continuously (tex 3353–3366).
-/

open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology CompactlySupported

namespace RationalBilliards
namespace Sat8Rays

open StageChartsV2 StratumExp

variable {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]
  [MeasurableSpace Q] [BorelSpace Q]
  {X : Type} [MeasurableSpace X] {ρ : Measure X} [IsFiniteMeasure ρ] {W : ℕ → X → ℝ} {Bst : ℝ}

/-- **The retention of the terminal centres** (tex 3353–3366).  Hypotheses: `hlocT` (Lemma 7.17 at
the terminal points) and the measurability of the terminal rays (D).  Loss: `ε`. -/
theorem exists_partner_retention_terminal (D : ChartsR ρ W Bst) (Θt : X → Measure (ℝ × ℝ × Q))
    [∀ x, IsFiniteMeasureOnCompacts (Θt x)]
    (hΘtm : ∀ f : C_c(ℝ × ℝ × Q, ℝ), Measurable fun x => ∫ z, f z ∂(Θt x))
    (hlocT : ∀ᵐ x ∂ρ, ∃ U ∈ 𝓝 (gOne : ℝ × ℝ × ℝ × Q), ∀ p ∈ U, p.2.1 ≠ 0 →
      PreservesRay (Θt x) (gAct p) → gAct p 0 = 0) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ ∃ Bad : Set (D.𝒜 × D.Xs), MeasurableSet Bad ∧
      (∀ y : D.𝒜 × D.Xs, y ∉ Bad → LocSymBall (Θt (D.θ (D.tm y.1) y)) r) ∧
      ∀ j, ρ.map (D.ι j) Bad ≤ ε := by
  obtain ⟨r, hr0, -, BadT, hBTm, hBTρ, hBT⟩ :=
    exists_common_identity_nhds_of_family ρ Θt hΘtm hlocT hε
  set BadY : Set (D.𝒜 × D.Xs) := {y | D.θ (D.tm y.1) y ∈ BadT} with hBadY
  have hBadYm : MeasurableSet BadY := by
    have e : BadY = ⋃ j : ℕ, {y | D.tm y.1 = j} ∩ D.θ j ⁻¹' BadT := by
      ext y
      simp only [hBadY, mem_ofPred_eq, mem_iUnion, mem_inter_iff, mem_preimage]
      exact ⟨fun h => ⟨_, rfl, h⟩, fun ⟨j, hj, h⟩ => hj ▸ h⟩
    rw [e]
    exact MeasurableSet.iUnion fun j =>
      (D.htm.comp measurable_fst (measurableSet_singleton j)).inter (D.hθm j hBTm)
  refine ⟨r, hr0, BadY, hBadYm, fun y hy => hBT _ hy, fun j => ?_⟩
  rw [Measure.map_apply (D.hι j) hBadYm]
  have hsub : D.ι j ⁻¹' BadY ⊆ BadT ∪ D.ι j ⁻¹' (D.Hc j)ᶜ := by
    intro ω hω
    by_cases hH : D.ι j ω ∈ D.Hc j
    · left
      have h1 : D.θ (D.tm (D.ι j ω).1) (D.ι j ω) ∈ BadT := hω
      rwa [D.htmι j ω, D.hθ j ω hH] at h1
    · exact Or.inr hH
  calc ρ (D.ι j ⁻¹' BadY) ≤ ρ BadT + ρ (D.ι j ⁻¹' (D.Hc j)ᶜ) :=
        (measure_mono hsub).trans (measure_union_le _ _)
    _ ≤ ε := by
        rw [D.hHc_ae j, add_zero]
        exact hBTρ.le

end Sat8Rays
end RationalBilliards
