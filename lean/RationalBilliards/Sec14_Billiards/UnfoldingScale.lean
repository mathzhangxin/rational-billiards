/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec14_Billiards.CountingConstants
import RationalBilliards.Sec14_Billiards.CylinderDescriptions
import RationalBilliards.Sec14_Billiards.TorusOnePoint
import RationalBilliards.Strata.Dilations

/-!
# The scale of `X_Q` with area one

`Table.unitScale`: the factor `1 / √(|G_Q| area(Q))` that normalizes the area of the unfolding
`X_Q` to one (tex 316–331).
-/

open Set Filter Topology Metric Dynamics Function MeasureTheory
open scoped Manifold MatrixGroups ENNReal Real

namespace RationalBilliards
namespace Sat18Cnt

section Billiard

open Moduli Sec13 Sat13

variable {g m : ℕ} {κ : Fin m → ℕ}
  {X : Type} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X] [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ} [hS : IsAbelianStratum g κ A]
  {X' : Type} [TopologicalSpace X'] [T2Space X'] [LocallyCompactSpace X']
  [SecondCountableTopology X'] [MeasurableSpace X'] [BorelSpace X']
  [ChartedSpace (PeriodSpace (abelianPeriodDim (upGenus g m) m)) X']
  [MulAction SL(2, ℝ) X'] [MulAction {r : ℝ // 0 < r} X'] {A' : X' → ℝ}
  [hS' : IsAbelianStratum (upGenus g m) (upOrder κ) A']
  {𝔐 : SurfaceModel g κ A} {𝔐' : SurfaceModel (upGenus g m) (upOrder κ) A'}
  {x' : unitAreaLocus A'} {x : unitAreaLocus A}

/-- (D) **the factor by which the lengths of the unfolding are multiplied in `X_Q`**: "We
divide its lengths by `√A`", `A = |G_Q| area(Q)` (tex 318–320) -/
noncomputable def unitScale (Q : Table) : ℝ := (√(Q.groupOrder * Q.area))⁻¹

end Billiard

end Sat18Cnt
end RationalBilliards
