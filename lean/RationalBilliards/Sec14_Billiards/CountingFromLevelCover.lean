/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec01_Theorems.CirclesAndSimplicity
import RationalBilliards.Sec14_Billiards.PolygonConstant

/-!
# Theorem 1.3 from the finite level cover

Theorem 1.3 with its constant from Theorem 1.1 and the finite normal level cover of the stratum
(tex 752–756, 985–990): all obstacles zeros (`theorem_1_3_zeros_of_class`, tex 273–276, 294–303)
and at least two obstacles, through the triple cover (`theorem_1_3_marked_of_class`). The cover is
supplied by `Sat19.strataFacts`.
-/

open Set Filter Topology MeasureTheory Function Dynamics
open scoped ENNReal MatrixGroups Real Manifold BoundedContinuousFunction

namespace RationalBilliards
namespace Sat19Com

open Moduli Sec13 Sat13 Sat18 Sat18Cnt GeoSys PolySystem Table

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

/-- **Theorem 1.3, all obstacles zeros** (tex 273–276, 294–303), from the finite level cover -/
theorem theorem_1_3_zeros_of_class (hg : 2 ≤ g) (hκ : ∀ i, 1 ≤ κ i) (G : CoverGeom₁ 𝔐)
    (x₀ : unitAreaLocus A) :
    ∃ μ : Measure (unitAreaLocus A), IsAffineInvariantMeasure (abelianPeriodDim g m) A μ ∧
      ErgodicSMul SL(2, ℝ) (unitAreaLocus A) μ ∧
      μ.support = closure (MulAction.orbit SL(2, ℝ) x₀) ∧
      CylAsymptotics (μ.map 𝔐.proj) (cylN 𝔐) (𝔐.proj x₀) := by
  have H := InputsCls.all11 ⟨G⟩
  obtain ⟨μ, hμ, herg, hsupp⟩ := H.emm21 hg hκ x₀
  exact ⟨μ, hμ, herg, hsupp, theorem_1_3_zeros_stratum 𝔐 hg hκ G.toCoverGeom₀.toCoverGeom x₀ μ hμ
    herg hsupp (H.theorem11 hg hκ x₀ μ hμ herg hsupp)⟩

/-- **Theorem 1.3 for a surface with at least two obstacles** (tex 279–284, 294–303), from the
triple
cover and the finite level covers of the two strata -/
theorem theorem_1_3_marked_of_class (hg : 1 ≤ g) (hm : 2 ≤ m) (h0 : Covers 𝔐 𝔐' x' x)
    (G : CoverGeom₁ 𝔐) (G' : CoverGeom₁ 𝔐') :
    ∃ (q : OrbCl x' → 𝔐.Stratum) (μ' : Measure (unitAreaLocus A')),
      IsQuotMap 𝔐 𝔐' x' x q ∧ IsOrbitMeasure (upGenus g m) (upOrder κ) x' μ' ∧
      ErgodicSMul SL(2, ℝ) 𝔐.Stratum (muX q μ') ∧
      (muX q μ').support = closure (MulAction.orbit SL(2, ℝ) (𝔐.proj x)) ∧
      LocallyAffine (muX q μ') ∧
      (∀ φ : 𝔐.Stratum →ᵇ ℝ, Tendsto (fun t : ℝ => (2 * Real.pi)⁻¹ *
        ∫ θ in (0 : ℝ)..2 * Real.pi, φ ((SL2.aSL t * SL2.rSL θ) • 𝔐.proj x)) atTop
        (𝓝 (∫ z, φ z ∂(muX q μ')))) ∧
      CylAsymptotics (muX q μ') (cylN 𝔐) (𝔐.proj x) :=
  theorem_1_3_marked_X38 hg hm h0 G.toCoverGeom₀.toCoverGeom (InputsCls.all11 ⟨G'⟩)

variable {Q : Table} (hQ : Q.IsPolygonalDomain) (hr : Q.IsRational)

end Sat19Com
end RationalBilliards
