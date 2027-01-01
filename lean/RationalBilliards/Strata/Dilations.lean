/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec15_LShape.LSurfaceInStratum
import RationalBilliards.Strata.TrajectoriesAreGeodesics
import RationalBilliards.Sec15_LShape.LiftsOfFamilies

/-!
# Dilations of the plane

`dil s`: multiplication by `s ≠ 0` as a real linear equivalence of `ℂ`, used to scale the lengths
of a polygonal surface.
-/

open Set Filter Topology Metric Function MeasureTheory Dynamics
open scoped Manifold Dynamics MatrixGroups ENNReal

namespace RationalBilliards

open Moduli Squeeze PolyNull

namespace Sat18

open PolySystem GeoSys

/-! ### A polygonal surface as a surface with a translation structure -/

section Placement

variable {T₀ : Type} [TopologicalSpace T₀] [T2Space T₀] [CompactSpace T₀] [ConnectedSpace T₀]
  [ChartedSpace ℂ T₀] [IsManifold 𝓘(ℝ, ℂ) ((⊤ : ℕ∞) : WithTop ℕ∞) T₀] {m : ℕ}
  {q₀ : Fin m → T₀} {κ : Fin m → ℕ}

/-- (D) the dilation by `s ≠ 0` -/
noncomputable def dil (s : ℝ) (hs : s ≠ 0) : ℂ ≃ₗ[ℝ] ℂ :=
  LinearEquiv.smulOfNeZero ℝ ℂ s hs

lemma norm_dil {s : ℝ} (hs : 0 < s) (w : ℂ) : ‖dil s hs.ne' w‖ = s * ‖w‖ := by
  change ‖s • w‖ = _
  rw [norm_smul, Real.norm_of_nonneg hs.le]

end Placement

end Sat18

end RationalBilliards
