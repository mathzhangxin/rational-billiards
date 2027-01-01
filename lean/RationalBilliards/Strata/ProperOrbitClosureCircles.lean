/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Strata.C36_ProperOrbitClosures
import RationalBilliards.Sec15_LShape.TheoremsOnH2Statements

/-!
# Theorem 1.1 at a proper orbit closure of `H(2)`

* **`exists_proper_orbit`**: every constructed component of complex dimension at least three
  contains a surface of area one whose `SL(2, ℝ)`-orbit closure is not the whole unit area locus;
* **`Dims.exists_proper_average`**: so in `H(2)` there are a surface and an affine invariant
  probability measure `μ` with `μ.support ≠ univ` to which the circle averages from it converge
  (Theorem 1.1, tex 230–238, at a proper closure): the case of proper support occurs.

No `sorry`, no axiom of its own; `exists_proper_average` uses the cited axioms of Theorem 1.1.
-/

open Set Filter Topology MeasureTheory Function Dynamics
open scoped ENNReal MatrixGroups Real Manifold BoundedContinuousFunction

namespace RationalBilliards
namespace Sat20

open Moduli Sec13 Sat13 Sat19

variable {S₀ : Type} [TopologicalSpace S₀] [T2Space S₀] [CompactSpace S₀] [ConnectedSpace S₀]
  [bc : ChartedSpace ℂ S₀] [IsManifold 𝓘(ℝ, ℂ) ((⊤ : ℕ∞) : WithTop ℕ∞) S₀] {g m : ℕ}
  {p₀ : Fin m → S₀} {κ : Fin m → ℕ} {γ : Fin (abelianPeriodDim g m) → ℝ → S₀}
  {θ : Fin (abelianPeriodDim g m) → FF S₀}

/-- **a proper orbit closure in every component** -/
theorem exists_proper_orbit (C : Coord p₀ γ θ) (x₀ : Sp p₀ κ) [IsAbelianStratum g κ (cpAr C x₀)]
    (h3 : 3 ≤ abelianPeriodDim g m) :
    ∃ x : unitAreaLocus (cpAr C x₀), closure (MulAction.orbit SL(2, ℝ) x) ≠ univ := by
  obtain ⟨x, W, hx, hW, hB, z, hz, hzW⟩ := exists_proper_cp C x₀ h3
  refine ⟨⟨x, hx⟩, fun h => hzW ?_⟩
  have h1 : closure (MulAction.orbit SL(2, ℝ) (⟨x, hx⟩ : unitAreaLocus (cpAr C x₀))) ⊆
      Subtype.val ⁻¹' W := by
    refine closure_minimal ?_ (hW.preimage continuous_subtypeVal)
    rintro _ ⟨B, rfl⟩
    exact hB B
  exact h1 (h.ge (mem_univ (⟨z, hz⟩ : unitAreaLocus (cpAr C x₀))))

end Sat20

namespace PolySystem.Dims

open Moduli Sec13 Sat13 Sat18 Sat18Cnt Sat19 Sat19Com

variable (D : Dims)

/-- **a surface in `H(2)` with a proper orbit closure** -/
theorem exists_proper_orbit :
    ∃ x : unitAreaLocus D.arH, closure (MulAction.orbit SL(2, ℝ) x) ≠ univ :=
  Sat20.exists_proper_orbit (g := 2) D.coord_gam _ (by norm_num [abelianPeriodDim])

/-- **Theorem 1.1 at a proper orbit closure of `H(2)`** -/
theorem exists_proper_average : ∃ (x₀ : unitAreaLocus D.arH) (μ : Measure (unitAreaLocus D.arH)),
    IsAffineInvariantMeasure (abelianPeriodDim 2 1) D.arH μ ∧
      ErgodicSMul SL(2, ℝ) (unitAreaLocus D.arH) μ ∧ μ.support ≠ univ ∧
      ∀ φ : unitAreaLocus D.arH →ᵇ ℝ, Tendsto (fun t : ℝ => (2 * Real.pi)⁻¹ *
        ∫ θ in (0 : ℝ)..2 * Real.pi, φ ((SL2.aSL t * SL2.rSL θ) • x₀)) atTop
          (𝓝 (∫ x, φ x ∂μ)) := by
  obtain ⟨x, hx⟩ := D.exists_proper_orbit
  obtain ⟨μ, h1, h2, h3, h4⟩ := D.circle_average x
  exact ⟨x, μ, h1, h2, by rw [h3]; exact hx, h4⟩

end PolySystem.Dims
end RationalBilliards
