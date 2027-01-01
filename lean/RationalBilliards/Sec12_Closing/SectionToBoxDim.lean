/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec12_Closing.SectionToBox

/-!
# The leafwise section conclusion on a proper affine invariant manifold

`Sec12_Closing/SectionToBox.lean` derives Theorem 1.10 from the leafwise section conclusion with the
geometric
objects of Section 7 given as `SectionData (unitAreaLocus A) (abelianPeriodDim g m)`: developed
rows in the whole period space `ℝ^d`, `d = abelianPeriodDim g m`, and sections parametrized by
`ℝ^{d-1}`. For a proper affine invariant manifold `M` (the support of `μ`) the developed rows of
points of `M` lie in `V × V`, `V` the row tangent space of dimension `dV < d` (Section 7.2, tex
2202: "In the marked cover the row tangent space is the same vector space `V` throughout, by
flatness"), and the sections of complete components are cosets of `y^⊥ ⊂ V` (Lemma 7.2; tex 1867:
"the space `y^⊥ ⊂ V`"), of dimension `dV - 1`.

This file states Theorem 1.10 with the section data of an arbitrary dimension `dV`
(`backward_moment_criterion_of_leaf_sections_V`): the developed rows are read in coordinates of
`V ≅ ℝ^{dV}` (a linear basis of `V`), `Ω` is the area pairing restricted to `V`, and `Φ_b`
parametrizes the section by `V ∩ y^⊥ ≅ ℝ^{dV-1}` (since `Ω(x, y) = 1` for some `x ∈ V`, the
`Ω`-annihilator of `y` in `V` has codimension one even when `Ω|_V` is degenerate).  For
`M` the whole stratum, `dV = d` and this is the theorem of `Sec12_Closing/SectionToBox.lean`.

The proof is the one of `Sec12_Closing/SectionToBox.lean`: all its lemmas
(`LeafSectionConclusion.transport`,
`LeafSectionConclusion.disintegrates`, `LeafSectionConclusion.disintegrates_bwd`) are stated for
`SectionData X d` with arbitrary `d`; only the final instantiation fixed `d`.
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups

namespace RationalBilliards
namespace SectionToBox

open BackwardMoments Theorem18Top Dynamics Moduli

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type*} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A]

/-- **Theorem 1.10 (Backward moment criterion), from the leafwise section conclusion, for an affine
invariant manifold of any dimension.** As in `Sec12_Closing/SectionToBox.lean`, with the section
data
`S : SectionData (unitAreaLocus A) dV` of an arbitrary dimension `dV`:

* `dV`, `S`, `hSreg` — (D)/(G) the geometric objects of Section 7 on the marked cover of `M`
  (`SectionData`, `SectionData.IsRegular`), with the developed rows `(x, y) ∈ V × V` read in
  coordinates `V ≅ ℝ^{dV}`, `dV = dim V` (tex 2202: "In the marked cover the row tangent space is
  the same vector space `V` throughout, by flatness"), `Ω` the area pairing on `V`, and the
  complete components parametrized by their sections `y^⊥ ≅ ℝ^{dV-1}` (Lemma 7.2: "an injective local homeomorphism
  `Φ : y^⊥ → {fiber of the second row through p}` … whose developed rows are exactly
  `(x + w, y)`", with `y^⊥ ⊂ V`, tex 1867);
* `Wt`, `hW` — (G) a lifted sheet of the product box `B` (`IsBoxLift`);
* `hleaf` — the leafwise section conclusion for almost every exceptional label (the output of
  `closing_induction`, Section 12.1: "the conditional measure at fixed `y` is flat volume on
  `{Ω(x, y) = 1}`"), i.e. flat volume on the whole section `{x' ∈ V : Ω(x', y) = 1}` of the
  component.

All other hypotheses are those of `backward_moment_criterion_of_sections`
(`Sec12_Closing/CriterionFromSections.lean`),
with the same classification. -/
theorem backward_moment_criterion_of_leaf_sections_V (hg : 2 ≤ g) (hκ : ∀ i, 1 ≤ κ i)
    (𝔐 : SurfaceModel g κ A) [𝔐.CoverFacts]
    (x₀ : unitAreaLocus A) (μ : Measure (unitAreaLocus A))
    (hμ : IsAffineInvariantMeasure (abelianPeriodDim g m) A μ)
    (herg : ErgodicSMul SL(2, ℝ) (unitAreaLocus A) μ)
    (hsupp : μ.support = closure (MulAction.orbit SL(2, ℝ) x₀))
    (ν : Measure (unitAreaLocus A)) [IsProbabilityMeasure ν]
    (hνM : ν (closure (MulAction.orbit SL(2, ℝ) x₀))ᶜ = 0)
    (hU : ∀ s : ℝ, ν.map (fun y => SL2.uSL s • y) = ν)
    (hsys : ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ j : ℕ,
      ∫⁻ y, 𝔐.sysInv (3 / 2) y ∂(ν.map fun y => SL2.aSL (-(j : ℝ)) • y) ≤ C)
    (hheight : ∀ N ∈ 𝔐.excludedLoci x₀, ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ j : ℕ,
      ∫⁻ y, 𝔐.height hg hκ N y ∂(ν.map fun y => SL2.aSL (-(j : ℝ)) • y) ≤ C)
    -- the hypotheses of Lemma 2.3 (`Sec02_Criterion/BackwardAveragesFromAxioms.lean`)
    (hdec : HasErgodicDecomposition g κ A SL2.upperTriangular)
    (hdich : SupportDichotomy g κ A 𝔐 x₀)
    (huniq : AffineUnique g κ A x₀ μ)
    -- (E)/(standard) existence of labels almost everywhere
    (lab : unitAreaLocus A → Measure (unitAreaLocus A)) (hlabm : Measurable lab)
    (hlab : ∀ᵐ z ∂ν, IsLabel (lab z) z)
    -- (G) a regular product box
    (B : ProductBox (unitAreaLocus A)) (hB : B.IsRegular μ)
    -- (D)/(G) the objects of Section 7 on the marked cover of `M`, with sections of dimension
    -- `dV - 1`, and a lifted sheet of the box
    (dV : ℕ) (S : SectionData (unitAreaLocus A) dV) (hSreg : S.IsRegular)
    (Wt : Set S.M) (hW : IsBoxLift S B Wt)
    -- (D) the marked cover covers all of the orbit closure (tex 2184–2186)
    (hran : closure (MulAction.orbit SL(2, ℝ) x₀) ⊆ range S.pr)
    -- the leafwise section conclusion for almost every exceptional label
    (hleaf : ∀ᵐ z ∂ν, IsExceptional id μ (lab z) → LeafSectionConclusion S (lab z)) :
    ν = μ :=
  backward_moment_criterion_of_sections hg hκ 𝔐 x₀ μ hμ herg hsupp ν hνM hU hsys hheight hdec
    hdich huniq lab hlabm hlab B hB
    (by
      filter_upwards [hleaf, ae_label_bwd_carried x₀ ν hνM hU lab hlabm hlab] with z hz hc hexc
      exact (hz hexc).disintegrates_bwd hSreg hB hW fun j => (hc j).mono fun x hx => hran hx)

end SectionToBox
end RationalBilliards
