/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Main
import RationalBilliards.Sec01_Theorems.AffineWithoutLabels
import RationalBilliards.Sec01_Theorems.MeasureOnSource

/-!
# The measures of the introduction on the stratum of the paper and on `M`

The marked points of the paper have orders and no names (tex 221–224, 257–260).

* **`muX_unlabelled`**: the measure `μ_X` of tex 262–292 on the stratum without names, with all its
  properties: `Main.muX_unlabelled` and the clause "it is affine in period coordinates" (tex
  282–283, Proposition 13.4 (i), tex 5222–5225);
* **`source_measure`**: the measure `μ` on `M` (tex 225–228), for every space `N` between the marked
  cover and the stratum: a probability measure, invariant, ergodic, with support the image.
-/

open MeasureTheory Set Filter Topology Dynamics Function
open scoped MatrixGroups ENNReal BoundedContinuousFunction Real

namespace RationalBilliards
namespace Paper

open Moduli Sec13 Sat18Cnt Sat19 Sat21 Sat22M

/-- **`μ_X` on the stratum of the paper** (tex 266–292, Proposition 13.4, tex 5219–5235).  "To each
marked surface `X` we attach an ergodic `SL(2, ℝ)`-invariant probability measure `μ_X` whose support
is the closure of the orbit `SL(2, ℝ) · X` in this stratum. … It does not depend on the cover, it is
affine in period coordinates, and it is the limit of the circle averages of `X`."

For every marked surface `Z` of area one: `Z` is a point `P` of a stratum, and for every such `P`
there is exactly one measure `ν = μ_X` on the stratum with named marked points (`IsMuX`).  Its image
`ν' = ν.map forget` on the stratum `UStr P.𝔐` without names is an ergodic invariant probability
measure with support the orbit closure of `Z`, and if `Z` is not a torus with one marked point

* `ν'` is affine in period coordinates (`ULocallyAffine`: near every point of its support it is the
  image of a measure on an arbitrarily small open set of the level cover whose cone is in a period
  chart a finite sum of multiples of Lebesgue measures on linear subspaces);
* `ν'` is the limit of the circle averages of `Z`.

Differences from the paper: the paper states the affine clause for at least two marked points, here
it is also stated for the surfaces all of whose marked points are zeros, where `μ_X` is the affine
measure.  The period coordinates are those of the level cover `P.X` of the stratum. -/
theorem muX_unlabelled (Z : MarkedSurface) :
    (∃ (g : ℕ) (P : StratumPt g Z.κ), P.IsPt Z) ∧
    ∀ (g : ℕ) (P : StratumPt g Z.κ), P.IsPt Z → (∃! ν, IsMuX P ν) ∧
      ∀ ν, IsMuX P ν →
        IsProbabilityMeasure (ν.map (forget P.𝔐)) ∧
        ErgodicSMul SL(2, ℝ) (UStr P.𝔐) (ν.map (forget P.𝔐)) ∧
        (ν.map (forget P.𝔐)).support = closure (MulAction.orbit SL(2, ℝ) (uproj P.𝔐 P.x)) ∧
        (¬ IsTorusOne Z.κ → ULocallyAffine (ν.map (forget P.𝔐))) ∧
        (¬ IsTorusOne Z.κ → ∀ φ : UStr P.𝔐 →ᵇ ℝ, Tendsto (fun t : ℝ => (2 * π)⁻¹ *
          ∫ θ in (0 : ℝ)..2 * π, φ ((SL2.aSL t * SL2.rSL θ) • uproj P.𝔐 P.x)) atTop
          (𝓝 (∫ z, φ z ∂(ν.map (forget P.𝔐))))) := by
  refine ⟨(Main.measure_muX Z).1, fun g P hP => ⟨((Main.measure_muX Z).2 g P hP).2.1,
    fun ν hν => ?_⟩⟩
  obtain ⟨h1, h2, h3, h4, -⟩ := Main.muX_unlabelled Z P hν
  exact ⟨h1, h2, h3, fun ht => muX_affine P hν ht, h4⟩

/-- **The measure `μ` on `M`** (tex 225–228): the orbit closure "carries a unique ergodic
`SL(2, ℝ)`-invariant affine probability measure `μ` of full support.  We always regard `M` as the
source of its proper immersion into the stratum."

In `Main.theorem_1_1` and `Main.theorem_1_10` the measure on a space `N` between `M̃/Γ` and the
stratum is `S.meas` (`Source`; `M` itself is such an `N`, `Sat22M.source`).  For every such `N` this
is an ergodic `SL(2, ℝ)`-invariant probability measure, its image in the stratum is the affine
measure of the orbit closure, and its support is the closure of the image of `M̃/Γ` in `N`, which is
the image itself if `N` is a Hausdorff space.  For `M` the image is everything, so `μ` has full
support (`Sat22M.main`). -/
theorem source_measure (Z : MarkedSurface) {g : ℕ} (P : StratumPt g Z.κ)
    {μ : Measure (unitAreaLocus P.A)} (hμ : IsOrbitMeasure g Z.κ P.x μ)
    (G : Thm18.Cover (g := g) (κ := Z.κ) μ) (hG : Sat7.ProperMod G)
    (N : Type) [TopologicalSpace N] [SecondCountableTopology N] [MulAction SL(2, ℝ) N]
    [ContinuousConstSMul SL(2, ℝ) N] [MeasurableSpace N] [BorelSpace N] (S : Source P.𝔐 G N) :
    IsProbabilityMeasure S.meas ∧ ErgodicSMul SL(2, ℝ) N S.meas ∧
    S.meas.map S.j = μ.map (uproj P.𝔐) ∧ S.meas.support = closure (range S.π) ∧
    (T2Space N → S.meas.support = range S.π) := by
  have := hμ.affine.isProbabilityMeasure
  refine ⟨S.isProbabilityMeasure_meas, S.ergodic_meas hμ.affine hμ.ergodic, ?_,
    S.support_meas hμ.affine, fun _ => S.support_meas_of_isClosed hμ.affine
      (S.isProperMap_π hG P.cover.toCoverGeom).isClosedMap.isClosed_range⟩
  rw [Source.meas, Measure.map_map S.continuous_j.measurable S.measurable_lift]
  refine Measure.map_congr ?_
  filter_upwards [Measure.support_mem_ae (μ := μ)] with x hx
  exact (S.j_π _).trans (congrArg (uproj P.𝔐) (G.pr_sec x hx))

end Paper
end RationalBilliards

