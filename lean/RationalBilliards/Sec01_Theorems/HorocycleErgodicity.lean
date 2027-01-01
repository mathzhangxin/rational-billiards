/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Strata.Moduli
import Mathlib.Dynamics.Ergodic.RadonNikodym

/-!
# Ergodicity under the horocycle group

Two facts used in the proof of Corollary 1.2 ("Both ergodicity statements follow from the Mautner
phenomenon"):

* `ergodicSMul_horocycleSubgroup`: an `SL(2, ℝ)`-ergodic probability measure is ergodic under
  the horocycle group `U = {u_s}`.  The Mautner phenomenon itself is taken from PaperLib
  (`Dynamics.sl2_apply_eq_self_of_forall_sl2UpperHorocycle_eq`, proved there without axioms).
* `eq_of_absolutelyContinuous_of_ergodicSMul`: an invariant probability measure that is
  absolutely continuous with respect to an ergodic one is equal to it.
-/

open MeasureTheory Filter Topology Set
open scoped Dynamics ENNReal MatrixGroups

namespace RationalBilliards

open Dynamics

lemma SL2.uSL_eq (s : ℝ) : SL2.uSL s = sl2UpperHorocycle s := by
  apply Subtype.ext
  rw [sl2UpperHorocycle_def]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [SL2.uSL, SL2.u]

/-- The horocycle group `U = {u_s : s ∈ ℝ}`, as a subgroup of `SL(2, ℝ)`. -/
def horocycleSubgroup : Subgroup SL(2, ℝ) := Subgroup.closure (Set.range SL2.uSL)

lemma uSL_mem_horocycleSubgroup (s : ℝ) : SL2.uSL s ∈ horocycleSubgroup :=
  Subgroup.subset_closure ⟨s, rfl⟩

/-- **Mautner phenomenon**: an `SL(2, ℝ)`-ergodic probability measure is ergodic under the
horocycle group.  (Adapted from PaperLib's
`Dynamics.ergodicSMul_upperParabolicSubgroup_of_ergodicSMul_sl2`.) -/
theorem ergodicSMul_horocycleSubgroup
    {Y : Type*} [TopologicalSpace Y] [R1Space Y] [MeasurableSpace Y] [BorelSpace Y]
    [MulAction SL(2, ℝ) Y] [ContinuousSMul SL(2, ℝ) Y]
    {ν : Measure Y} [IsProbabilityMeasure ν] [ν.InnerRegularCompactLTTop]
    [ErgodicSMul SL(2, ℝ) Y ν] :
    ErgodicSMul horocycleSubgroup Y ν := by
  have hu0 := isUnitary_koopmanMeanZeroRep ℂ ν SL(2, ℝ)
  have hsc0 : (koopmanMeanZeroRep ℂ ν SL(2, ℝ)).IsJointlyContinuous :=
    hu0.isJointlyContinuous_iff_forall_continuous_apply.mpr fun u ↦
      Topology.IsInducing.subtypeVal.continuous_iff.mpr <|
        ((isJointlyContinuous_koopmanRep SL(2, ℝ) ν ℂ ℂ).continuous_apply u.val).congr fun g ↦
          (coe_koopmanMeanZeroRep_apply ℂ ν g u).symm
  have hbot_top : ((koopmanMeanZeroRep ℂ ν SL(2, ℝ)).restrict
      (⊤ : Subgroup SL(2, ℝ)).subtype).invariants = ⊥ :=
    (ergodicSMul_subgroup_iff_invariants_meanZeroLp_eq_bot ℂ ν ⊤).mp ⟨fun {_} hA hinv ↦
      ErgodicSMul.aeconst_of_forall_preimage_smul_ae_eq hA fun g ↦ hinv ⟨g, Subgroup.mem_top g⟩⟩
  rw [ergodicSMul_subgroup_iff_invariants_meanZeroLp_eq_bot ℂ ν horocycleSubgroup, eq_bot_iff]
  intro u hu
  have hsl2 := sl2_apply_eq_self_of_forall_sl2UpperHorocycle_eq hu0 hsc0 fun s ↦
    (ContRepresentation.mem_invariants u).mp hu
      ⟨sl2UpperHorocycle s, SL2.uSL_eq s ▸ uSL_mem_horocycleSubgroup s⟩
  have hu_top : u ∈ ((koopmanMeanZeroRep ℂ ν SL(2, ℝ)).restrict
      (⊤ : Subgroup SL(2, ℝ)).subtype).invariants :=
    (ContRepresentation.mem_invariants u).mpr fun g ↦ hsl2 g.val
  rwa [hbot_top] at hu_top

/-- An invariant probability measure that is absolutely continuous with respect to an ergodic
probability measure is equal to it. -/
theorem eq_of_absolutelyContinuous_of_ergodicSMul {α : Type*} [MeasurableSpace α] {G : Type*}
    [Group G] [MulAction G α] [MeasurableConstSMul G α]
    {μ ν : Measure α} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [ErgodicSMul G α μ]
    (hν : ∀ g : G, ν.map (fun x => g • x) = ν) (hac : ν ≪ μ) : ν = μ := by
  set f := ν.rnDeriv μ with hf
  have hfm : Measurable f := Measure.measurable_rnDeriv ν μ
  have hwd : μ.withDensity f = ν := Measure.withDensity_rnDeriv_eq ν μ hac
  have hint : ∫⁻ x, f x ∂μ = 1 := by
    rw [← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ, hwd, measure_univ]
  set E : Set α := {x | 1 < f x} with hE
  have hEm : MeasurableSet E := measurableSet_lt measurable_const hfm
  have hinv : ∀ g : G, (fun x => g • x) ⁻¹' E =ᵐ[μ] E := by
    intro g
    have hμ : MeasurePreserving (fun x : α => g • x) μ μ := measurePreserving_smul g μ
    have hν' : MeasurePreserving (fun x : α => g • x) ν ν := ⟨measurable_const_smul g, hν g⟩
    have hae := hν'.rnDeriv_comp_aeEq hμ
    filter_upwards [hae] with x hx
    have hx' : f (g • x) = f x := hx
    change (1 < f (g • x)) ↔ (1 < f x)
    rw [hx']
  have hconst := aeconst_of_forall_preimage_smul_ae_eq G hEm.nullMeasurableSet hinv
  rcases eventuallyEmptyOrUniv_iff'.1 hconst with h0 | h1
  · -- `f ≤ 1` a.e., so `ν ≤ μ`, and both have mass one
    have hle : f ≤ᵐ[μ] fun _ => 1 := by
      filter_upwards [h0] with x hx
      have : x ∉ E := fun hxE => hx.1 hxE
      exact not_lt.1 this
    have hνμ : ν ≤ μ := by
      rw [← hwd]
      calc μ.withDensity f ≤ μ.withDensity (fun _ => 1) := withDensity_mono hle
        _ = μ := withDensity_one
    exact (Measure.eq_of_le_of_measure_univ_eq hνμ (by simp)).symm ▸ rfl
  · -- `f > 1` a.e. contradicts `∫ f dμ = 1`
    exfalso
    have hgt : ∀ᵐ x ∂μ, (1 : ℝ≥0∞) < f x := by
      filter_upwards [h1] with x hx
      exact hx.2 trivial
    have hμ0 : μ ≠ 0 := IsProbabilityMeasure.ne_zero μ
    have := lintegral_strict_mono hμ0 hfm.aemeasurable (by simp) hgt
    rw [hint] at this
    simp at this

end RationalBilliards
