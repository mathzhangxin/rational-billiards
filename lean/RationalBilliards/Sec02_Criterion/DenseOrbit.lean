/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.MarkedCover.DeckGroups

/-!
# A point with dense orbit

`exists_dense_orbit`: an ergodic probability measure has a point whose orbit is dense in its
support.
-/

open MeasureTheory Filter Topology Set TopologicalSpace
open scoped ENNReal MatrixGroups Manifold

namespace RationalBilliards
open Dynamics Moduli

section gen

variable {Y : Type*} [TopologicalSpace Y] [SecondCountableTopology Y] [MeasurableSpace Y]
  [BorelSpace Y] [MulAction SL(2, ℝ) Y] [ContinuousSMul SL(2, ℝ) Y]

/-- an ergodic probability measure has a point whose orbit is dense in its support -/
lemma exists_dense_orbit (μ : Measure Y) [IsProbabilityMeasure μ] [ErgodicSMul SL(2, ℝ) Y μ] :
    ∃ x, μ.support = closure (MulAction.orbit SL(2, ℝ) x) := by
  have key : ∀ U ∈ countableBasis Y, ∀ᵐ x ∂μ, μ U ≠ 0 → ∃ h : SL(2, ℝ), h • x ∈ U := by
    intro U hU
    by_cases h0 : μ U = 0
    · exact Eventually.of_forall fun _ h => absurd h0 h
    have hUo := isOpen_of_mem_countableBasis hU
    set E : Set Y := {x | ∃ h : SL(2, ℝ), h • x ∈ U} with hE
    have hEo : IsOpen E := by
      have : E = ⋃ h : SL(2, ℝ), (fun x => h • x) ⁻¹' U := by ext; simp [hE]
      rw [this]; exact isOpen_iUnion fun h => hUo.preimage (continuous_const_smul h)
    have hinv : ∀ g : SL(2, ℝ), (g • ·) ⁻¹' E =ᵐ[μ] E := fun g => by
      have : (g • ·) ⁻¹' E = E := by
        ext x
        constructor
        · rintro ⟨h, hh⟩; exact ⟨h * g, by rw [mul_smul]; exact hh⟩
        · rintro ⟨h, hh⟩
          refine ⟨h * g⁻¹, ?_⟩
          change (h * g⁻¹) • g • x ∈ U
          rwa [mul_smul, inv_smul_smul]
      rw [this]
    have hc := aeconst_of_forall_preimage_smul_ae_eq (μ := μ) SL(2, ℝ)
      hEo.measurableSet.nullMeasurableSet hinv
    have hpos : μ E ≠ 0 := fun h => h0 (measure_mono_null
      (fun x hx => show ∃ h : SL(2, ℝ), h • x ∈ U from ⟨1, by rwa [one_smul]⟩) h)
    rcases Filter.eventuallyEmptyOrUniv_iff.1 hc with h | h
    · exact h.mono fun x hx _ => hx
    · exact absurd (ae_iff.1 h) (by simpa using hpos)
  have h2 := (ae_ball_iff (countable_countableBasis Y)).2 key
  obtain ⟨x, hx, hxs⟩ := (h2.and (show ∀ᵐ x ∂μ, x ∈ μ.support from Measure.support_mem_ae)).exists
  refine ⟨x, subset_antisymm (fun y hy => ?_) ?_⟩
  · rw [(isBasis_countableBasis Y).mem_closure_iff]
    intro U hU hyU
    have : μ U ≠ 0 := ((Measure.mem_support_iff_forall y).1 hy U
      ((isOpen_of_mem_countableBasis hU).mem_nhds hyU)).ne'
    obtain ⟨h, hh⟩ := hx U hU this
    exact ⟨h • x, hh, h, rfl⟩
  · refine closure_minimal ?_ Measure.isClosed_support
    rintro _ ⟨h, rfl⟩
    exact CoverLifts.smul_mem_support h hxs

end gen

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type*} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A]

end RationalBilliards
