/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import Mathlib.Probability.Kernel.Disintegration.StandardBorel
import PaperLib.Dynamics.HomogeneousTeichmullerRigidity.EskinMirzakhaniMohammadi

/-!
# Conditional laws without atoms, by invariance under a flow

`ae_nullSingletonClass_condKernel`: if a flow preserves a measure and its label, and the coordinate
takes each value at most once along almost every orbit, then for almost every label the conditional
law of the coordinate has no atoms. Paper: tex 2470–2476, 2937–2946.
-/

open MeasureTheory Set Filter ProbabilityTheory
open scoped ENNReal

namespace RationalBilliards
namespace Sat6Charts

variable {M 𝒜 Xs : Type*} [MeasurableSpace M] [MeasurableSpace 𝒜] [StandardBorelSpace 𝒜]
  [Nonempty 𝒜] [MeasurableSpace Xs] [StandardBorelSpace Xs] [Nonempty Xs]

omit [Nonempty Xs] in
/-- the atoms of a finite measure are countable -/
lemma countable_atoms (m : Measure Xs) [IsFiniteMeasure m] : {x | m {x} ≠ 0}.Countable := by
  have h := Measure.countable_meas_pos_of_disjoint_iUnion (μ := m) (As := fun x : Xs => {x})
    (fun x => measurableSet_singleton x) (fun x y hxy => by simpa using hxy)
  exact h.mono fun x hx => pos_iff_ne_zero.2 hx

omit [StandardBorelSpace 𝒜] [Nonempty 𝒜] in
/-- **The conditional laws have no atoms, by invariance under a flow** (see the module
docstring). -/
theorem ae_nullSingletonClass_condKernel (ρ : Measure M) [IsFiniteMeasure ρ] (u : ℝ → M → M)
    (hu : Measurable fun q : ℝ × M => u q.1 q.2) (hinv : ∀ s, ρ.map (u s) = ρ)
    {ι : M → 𝒜 × Xs} (hι : Measurable ι)
    (horb : ∀ᵐ y ∂ρ, ∃ C : Set 𝒜, C.Countable ∧ (∀ᵐ s : ℝ, (ι (u s y)).1 ∈ C) ∧
      ∀ z, volume {s : ℝ | ι (u s y) = z} = 0) :
    ∀ᵐ a ∂(ρ.map ι).fst, NullSingletonClass ((ρ.map ι).condKernel a) := by
  set O := ρ.map ι with hO
  have hfin : IsFiniteMeasure O := by rw [hO]; infer_instance
  -- the set of atoms
  set B : Set (𝒜 × Xs) := {z | O.condKernel z.1 {z.2} ≠ 0} with hB
  have hBm : MeasurableSet B := by
    have ht : MeasurableSet {z : (𝒜 × Xs) × Xs | z.2 = z.1.2} :=
      measurableSet_eq_fun measurable_snd (measurable_snd.comp measurable_fst)
    have h := Kernel.measurable_kernel_prodMk_left (κ := O.condKernel.comap Prod.fst
      (measurable_fst : Measurable (Prod.fst : 𝒜 × Xs → 𝒜))) ht
    exact (h (measurableSet_singleton 0)).compl
  -- almost every orbit meets it in a null set of times
  have h1 : ∀ᵐ y ∂ρ, volume {s : ℝ | ι (u s y) ∈ B} = 0 := by
    filter_upwards [horb] with y ⟨C, hC, hCs, hz⟩
    have hcount : ({z : 𝒜 × Xs | z.1 ∈ C ∧ z ∈ B}).Countable := by
      have e : {z : 𝒜 × Xs | z.1 ∈ C ∧ z ∈ B} ⊆
          ⋃ a ∈ C, Prod.mk a '' {x | O.condKernel a {x} ≠ 0} := by
        rintro ⟨a, x⟩ ⟨ha, hx⟩
        exact mem_iUnion₂.2 ⟨a, ha, x, hx, rfl⟩
      exact (hC.biUnion fun a _ => (countable_atoms _).image _).mono e
    have hsub : {s : ℝ | ι (u s y) ∈ B} ⊆ {s | (ι (u s y)).1 ∉ C} ∪
        ⋃ z ∈ {z : 𝒜 × Xs | z.1 ∈ C ∧ z ∈ B}, {s : ℝ | ι (u s y) = z} := by
      intro s hs
      by_cases h : (ι (u s y)).1 ∈ C
      · exact Or.inr (mem_iUnion₂.2 ⟨_, ⟨h, hs⟩, rfl⟩)
      · exact Or.inl h
    refine measure_mono_null hsub (measure_union_null (ae_iff.1 hCs) ?_)
    exact (measure_biUnion_null_iff hcount).2 fun z _ => hz z
  -- so the invariant measure does not charge it
  have hm : MeasurableSet {q : ℝ × M | ι (u q.1 q.2) ∈ B} := (hι.comp hu) hBm
  have h2 : ((volume.restrict (Icc (0 : ℝ) 1)).prod ρ) {q : ℝ × M | ι (u q.1 q.2) ∈ B} = 0 := by
    rw [Measure.prod_apply_symm hm]
    refine (lintegral_congr_ae ?_).trans lintegral_zero
    filter_upwards [h1] with y hy
    exact le_antisymm ((Measure.restrict_le_self _).trans hy.le) bot_le
  have h3 : ρ (ι ⁻¹' B) = 0 := by
    have hne : (volume.restrict (Icc (0 : ℝ) 1)) ≠ 0 := by
      rw [Ne, Measure.restrict_eq_zero, Real.volume_Icc]
      simp
    have := ae_neBot.2 hne
    obtain ⟨s, hs⟩ := ((Measure.measure_prod_null hm).1 h2).exists
    have hus : Measurable (u s) := hu.comp measurable_prodMk_left
    rw [← hinv s, Measure.map_apply hus (hι hBm)]
    exact hs
  have h4 : (O.fst ⊗ₘ O.condKernel) B = 0 := by
    rw [Measure.disintegrate, hO, Measure.map_apply hι hBm, h3]
  filter_upwards [Measure.ae_ae_of_ae_compProd (p := fun z => z ∉ B)
    (measure_eq_zero_iff_ae_notMem.1 h4)] with a ha
  refine ⟨fun x => ?_⟩
  by_contra hx
  have hB0 : O.condKernel a {x | (a, x) ∈ B} = 0 := by
    rw [measure_eq_zero_iff_ae_notMem]; exact ha
  exact hx (measure_mono_null (singleton_subset_iff.2 (show (a, x) ∈ B from hx)) hB0)

end Sat6Charts
end RationalBilliards
