/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import Mathlib.Probability.Kernel.Composition.MeasureCompProd
import PaperLib.Dynamics.HomogeneousTeichmullerRigidity.EskinMirzakhaniMohammadi

/-!
# The averaged cost of the rows that are not retained

"Fixed compact losses and the geometric approximation errors at the chosen `ζ` are separate. First
choose the compact bounds, then `m`, then sufficiently late visits" (tex 4888–4891): the cost of
one patch split into these parts (`LateCost`), and its bound at the late visits
(`LateCost.hlateA`).
-/

open MeasureTheory Set Filter ProbabilityTheory
open scoped ENNReal

namespace RationalBilliards
namespace Sat7Rel

section Cost

variable {Z 𝓛 Pt Y T : Type} [MeasurableSpace Z] [MeasurableSpace 𝓛] [MeasurableSpace Pt]

/-- a condition on the source costs no more in the pair experiment than under the law of the
source (any set, measurable or not) -/
theorem compProd_fst_le (ν : Measure Z) [SFinite ν] (κ : Kernel Z Pt) [IsMarkovKernel κ]
    (B : Set Z) : (ν ⊗ₘ κ) (Prod.fst ⁻¹' B) ≤ ν B := by
  calc (ν ⊗ₘ κ) (Prod.fst ⁻¹' B) ≤ (ν ⊗ₘ κ) (Prod.fst ⁻¹' toMeasurable ν B) :=
        measure_mono (preimage_mono (subset_toMeasurable ν B))
    _ = (ν ⊗ₘ κ).fst (toMeasurable ν B) :=
        (Measure.fst_apply (measurableSet_toMeasurable ν B)).symm
    _ = ν B := by rw [Measure.fst_compProd, measure_toMeasurable]

/-- **The parts of the averaged cost of one patch** (tex 4888–4891, 2926–2932), see the module
docstring.  Classes: `hsrc` (Convention 8.1: the compact restrictions of the sources), `herr` (G,
the approximation errors at late visits), `hcov` (D/G), `hm` (C) -/
structure LateCost (ρ : Measure Z) (H : ℕ → Set Z) (labp : ℕ → ℕ → Z → 𝓛)
    (hlab : ∀ N j, Measurable (labp N j)) (κp : ℕ → ℕ → Kernel 𝓛 Pt) (cube : ℕ → Z → T)
    (Φ : ℕ → ℕ → Z × Pt → Y) (Bad : Set Y) (j₀ : ℕ) (Rt₀ : ℕ → ℕ → Set ((𝓛 × Pt) × T))
    (m₀ : ℝ≥0∞) : Type where
  Gsr : ℕ → ℕ → Set Z
  mS : ℝ≥0∞
  hsrc : ∀ᶠ N : ℕ in atTop, ∑ j ∈ (Finset.Icc 1 N).filter (fun j => j₀ ≤ j),
    ρ (H j ∩ (Gsr N j)ᶜ) ≤ N * mS
  Er : ℕ → ℕ → Set (Z × Pt)
  mE : ℝ≥0∞
  herr : ∀ᶠ N : ℕ in atTop, ∑ j ∈ (Finset.Icc 1 N).filter (fun j => j₀ ≤ j),
    ((ρ.restrict (H j)) ⊗ₘ (κp N j).comap (labp N j) (hlab N j)) (Er N j) ≤ N * mE
  hcov : ∀ N j, j₀ ≤ j → ∀ q : Z × Pt, q.1 ∈ H j → q.1 ∈ Gsr N j → Φ N j q ∉ Bad → q ∉ Er N j →
    ((labp N j q.1, q.2), cube j q.1) ∈ Rt₀ N j
  hm : mS + mE ≤ m₀

variable {ρ : Measure Z} {H : ℕ → Set Z} {labp : ℕ → ℕ → Z → 𝓛}
  {hlab : ∀ N j, Measurable (labp N j)} {κp : ℕ → ℕ → Kernel 𝓛 Pt} {cube : ℕ → Z → T}
  {Φ : ℕ → ℕ → Z × Pt → Y} {Bad : Set Y} {j₀ : ℕ} {Rt₀ : ℕ → ℕ → Set ((𝓛 × Pt) × T)}
  {m₀ : ℝ≥0∞}

/-- **From the parts** -/
theorem LateCost.hlateA [IsFiniteMeasure ρ] [∀ N j, IsMarkovKernel (κp N j)]
    (hH : ∀ j, MeasurableSet (H j))
    (C : LateCost ρ H labp hlab κp cube Φ Bad j₀ Rt₀ m₀) :
    ∀ᶠ N : ℕ in atTop, ∑ j ∈ (Finset.Icc 1 N).filter (fun j => j₀ ≤ j),
      ((ρ.restrict (H j)) ⊗ₘ (κp N j).comap (labp N j) (hlab N j))
        ({q | ((labp N j q.1, q.2), cube j q.1) ∉ Rt₀ N j} ∩ (Φ N j ⁻¹' Bad)ᶜ) ≤ N * m₀ := by
  filter_upwards [C.hsrc, C.herr] with N h1 h2
  have hpt : ∀ j ∈ (Finset.Icc 1 N).filter (fun j => j₀ ≤ j),
      ((ρ.restrict (H j)) ⊗ₘ (κp N j).comap (labp N j) (hlab N j))
        ({q | ((labp N j q.1, q.2), cube j q.1) ∉ Rt₀ N j} ∩ (Φ N j ⁻¹' Bad)ᶜ) ≤
      ρ (H j ∩ (C.Gsr N j)ᶜ) +
        ((ρ.restrict (H j)) ⊗ₘ (κp N j).comap (labp N j) (hlab N j)) (C.Er N j) := by
    intro j hj
    have hsub : {q | ((labp N j q.1, q.2), cube j q.1) ∉ Rt₀ N j} ∩ (Φ N j ⁻¹' Bad)ᶜ ⊆
        Prod.fst ⁻¹' ((H j)ᶜ ∪ (H j ∩ (C.Gsr N j)ᶜ)) ∪ C.Er N j := by
      rintro q ⟨hq, hb⟩
      by_cases h3 : q ∈ C.Er N j
      · exact Or.inr h3
      refine Or.inl ?_
      by_cases h4 : q.1 ∈ H j
      · by_cases h5 : q.1 ∈ C.Gsr N j
        · exact absurd (C.hcov N j (Finset.mem_filter.1 hj).2 q h4 h5 hb h3) hq
        · exact Or.inr ⟨h4, h5⟩
      · exact Or.inl h4
    refine (measure_mono hsub).trans ((measure_union_le _ _).trans (add_le_add ?_ le_rfl))
    refine (compProd_fst_le _ _ _).trans ?_
    refine (measure_union_le _ _).trans ?_
    rw [Measure.restrict_apply (hH j).compl, compl_inter_self, measure_empty, zero_add]
    exact Measure.restrict_apply_le _ _
  calc _ ≤ ∑ j ∈ (Finset.Icc 1 N).filter (fun j => j₀ ≤ j), (ρ (H j ∩ (C.Gsr N j)ᶜ) +
        ((ρ.restrict (H j)) ⊗ₘ (κp N j).comap (labp N j) (hlab N j)) (C.Er N j)) :=
        Finset.sum_le_sum hpt
    _ ≤ N * C.mS + N * C.mE := by rw [Finset.sum_add_distrib]; exact add_le_add h1 h2
    _ = N * (C.mS + C.mE) := by ring
    _ ≤ N * m₀ := by gcongr; exact C.hm

end Cost

end Sat7Rel
end RationalBilliards
