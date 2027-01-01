/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Strata.C34_FiniteVolume

/-!
# Construction of a stratum, 35: the class of strata has instances of genus two, without input

* `hasTiles`: structures with Gaussian integral relative periods are square-tiled (`exists_tile`);
* **`finiteVolume`**: a component `Cp C x₀` of the constructed space has finite volume;
* **`mvInput_cp`**: `MVInput`, the field `exists_masurVeechMeasure` of the class, is a theorem;
* **`isAbelianStratum_cp'`**: a component is an instance of `IsAbelianStratum g κ`, if the area is a
  Riemann bilinear form in one chart;
* **`Dims.isAbelianStratum`**: for every L the component of its surface is an instance of
  `IsAbelianStratum 2 (2)`: no hypothesis, no axiom of the project.

The theorem of Masur and Veech (finite volume) is proved here by the count of square-tiled surfaces.

No `sorry`, no axiom.
-/

open Set Filter Topology Metric MeasureTheory Dynamics
open scoped Manifold ENNReal MatrixGroups

namespace RationalBilliards
namespace Sat20

open Sec13 Sat12Com Sat13 Sat19

variable {S₀ : Type} [TopologicalSpace S₀] [T2Space S₀] [CompactSpace S₀] [ConnectedSpace S₀]
  [bc : ChartedSpace ℂ S₀] [IsManifold 𝓘(ℝ, ℂ) ((⊤ : ℕ∞) : WithTop ℕ∞) S₀] {m : ℕ}
  {p₀ : Fin m → S₀} {κ : Fin m → ℕ}

/-- structures with Gaussian integral periods are square-tiled -/
theorem hasTiles (hm : 0 < m) : HasTiles p₀ κ := fun _ hG _ h𝓛 => exists_tile hm hG h𝓛

/-- **a component has finite volume** -/
theorem finiteVolume {d : ℕ} {γ : Fin d → ℝ → S₀} {θ : Fin d → FF S₀} (C : Coord p₀ γ θ)
    (x₀ : Sp p₀ κ) (hd : ∑ k, (κ k + 1) + 1 ≤ d) : FiniteVolume d (cpAr C x₀) :=
  finiteVolume_cp C x₀ (hasTiles C.hm) hd

variable {g : ℕ} {γ : Fin (abelianPeriodDim g m) → ℝ → S₀}
  {θ : Fin (abelianPeriodDim g m) → FF S₀}

/-- **the Masur–Veech measure of a component exists** -/
theorem mvInput_cp (hadm : IsAdmissibleAbelianStratum g κ) (C : Coord p₀ γ θ) (x₀ : Sp p₀ κ) :
    MVInput C x₀ := mvInput hadm C x₀ (hasTiles C.hm)

/-- **a component is an instance of the class of strata** -/
theorem isAbelianStratum_cp' (hadm : IsAdmissibleAbelianStratum g κ) (C : Coord p₀ γ θ)
    (x₀ : Sp p₀ κ) {h2 : 2 * g ≤ abelianPeriodDim g m}
    {e₀ : OpenPartialHomeomorph (Sp p₀ κ) (Fin (abelianPeriodDim g m) → ℂ)} (he₀ : IsPC γ θ e₀)
    (hx₀ : x₀ ∈ e₀.source) (hr : Rb g h2 e₀) : IsAbelianStratum g κ (cpAr C x₀) :=
  isAbelianStratum_cp hadm C x₀ he₀ hx₀ hr (mvInput_cp hadm C x₀)

end Sat20

namespace PolySystem.Dims

open Sat19 Sat13 Sat20

variable (D : Dims)

/-- **the Masur–Veech measure of the component of the L in `H(2)`** -/
theorem masurVeechInput : D.MasurVeechInput :=
  mvInput_cp isAdmissibleAbelianStratum_genusTwo D.coord_gam _

/-- **the component of the surface of an L in `H(2)` is an instance of the class of strata** -/
theorem isAbelianStratum : IsAbelianStratum 2 k2 D.arH :=
  D.isAbelianStratum_of_measure D.masurVeechInput

end PolySystem.Dims
end RationalBilliards
