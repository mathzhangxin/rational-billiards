/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec07_Leaves.JointDisintegration
import RationalBilliards.Sec05_Flags.PrefixRelativeRow

/-!
# The index space of the joint leaves is countably generated

`CanonData.countablyGenerated_idx`: the Borel structure of `Cmp × ℝ^d`, the index of the leaves of
the counting lift, is countably generated; used for the jointly measurable disintegration of
`Sec07_Leaves/JointDisintegration.lean`.
-/

open MeasureTheory Filter Topology Set Matrix
open scoped ENNReal NNReal MatrixGroups CompactlySupported Topology BoundedContinuousFunction

namespace RationalBilliards
namespace Thm18
namespace CanonData

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (Dynamics.PeriodSpace (Dynamics.abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {𝔐 : SurfaceModel g κ A}
  {μ : Measure (Dynamics.unitAreaLocus A)} {I : StratumInputs 𝔐 μ}

/-- The index space `Cmp × ℝ^dV` of the stages (`qc = qcP Pf`) is countably generated, from
`GeomData` (`countablyGenerated_cmp`). -/
lemma countablyGenerated_idx (GD : GeomData I) :
    MeasurableSpace.CountablyGenerated (I.G.Cmp × (Fin I.G.V.dV → ℝ)) := by
  have := countablyGenerated_cmp GD
  infer_instance

end CanonData
end Thm18
end RationalBilliards

open MeasureTheory Set Filter Matrix
open scoped ENNReal NNReal MatrixGroups Topology BoundedContinuousFunction

open MeasureTheory Filter Topology Set Matrix
open scoped ENNReal NNReal MatrixGroups
