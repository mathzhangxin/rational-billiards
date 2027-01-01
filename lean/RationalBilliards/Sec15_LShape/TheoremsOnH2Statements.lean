/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Strata.C35_Instances
import RationalBilliards.Sec15_LShape.TheoremsOnH2

/-!
# The theorems of the paper on `H(2)`, without any hypothesis on the stratum

`Sec15_LShape/TheoremsOnH2.lean` has the theorems for the component of the surface of an L-shaped
table in `H(2)`
from the one input `Dims.MasurVeechInput`; the input is a theorem (`Dims.masurVeechInput`,
`Strata/C35_Instances.lean`).  So for every L:

* `Dims.instH2`: the component is an instance of `IsAbelianStratum 2 (2)`;
* `Dims.circle_average` (Theorem 1.1), `Dims.cylinder_asymptotics` (Theorem 1.3, zeros),
  `Dims.backward_criterion` (Theorem 1.10), `Dims.simple_spectrum` (Theorem 1.11), at every point;
* **`exists_genus_two`**: such an instance exists, and its unit area locus has a point.

The remaining assumptions are the axioms for the cited theorems of the literature.
No `sorry`, no axiom of its own.
-/

open Set Filter Topology MeasureTheory Function Dynamics
open scoped ENNReal MatrixGroups Real Manifold BoundedContinuousFunction

namespace RationalBilliards
namespace PolySystem.Dims

open Moduli Sec13 Sat13 Sat18 Sat18Cnt Sat19 Sat19Com

variable (D : Dims)

/-- **the component of an L in `H(2)` is an instance of the class of strata** -/
instance instH2 : IsAbelianStratum 2 k2 D.arH := D.isAbelianStratum

/-- **Theorem 1.1** for the component of an L in `H(2)` -/
theorem circle_average (x₀ : unitAreaLocus D.arH) :
    ∃ μ : Measure (unitAreaLocus D.arH), IsAffineInvariantMeasure (abelianPeriodDim 2 1) D.arH μ ∧
      ErgodicSMul SL(2, ℝ) (unitAreaLocus D.arH) μ ∧
      μ.support = closure (MulAction.orbit SL(2, ℝ) x₀) ∧
      ∀ φ : unitAreaLocus D.arH →ᵇ ℝ, Tendsto (fun t : ℝ => (2 * Real.pi)⁻¹ *
        ∫ θ in (0 : ℝ)..2 * Real.pi, φ ((SL2.aSL t * SL2.rSL θ) • x₀)) atTop
          (𝓝 (∫ x, φ x ∂μ)) := D.theorem_1_1 D.masurVeechInput x₀

/-- **Theorem 1.3** (the obstacles are the zeros) for the component of an L in `H(2)` -/
theorem cylinder_asymptotics (x₀ : unitAreaLocus D.arH) :
    ∃ μ : Measure (unitAreaLocus D.arH), IsAffineInvariantMeasure (abelianPeriodDim 2 1) D.arH μ ∧
      ErgodicSMul SL(2, ℝ) (unitAreaLocus D.arH) μ ∧
      μ.support = closure (MulAction.orbit SL(2, ℝ) x₀) ∧
      CylAsymptotics (μ.map D.model.proj) (cylN D.model) (D.model.proj x₀) :=
  D.theorem_1_3 D.masurVeechInput x₀

/-- **Theorem 1.10** for the component of an L in `H(2)` -/
theorem backward_criterion (x₀ : unitAreaLocus D.arH) (μ : Measure (unitAreaLocus D.arH)) :
    backward_moment_criterionStatement le_rfl k2_pos D.model x₀ μ :=
  D.theorem_1_10 D.masurVeechInput x₀ μ

/-- **Theorem 1.11** for the component of an L in `H(2)` -/
theorem simple_spectrum {μ : Measure (unitAreaLocus D.arH)}
    (hμ : IsAffineInvariantMeasure (abelianPeriodDim 2 1) D.arH μ)
    (he : ErgodicSMul SL(2, ℝ) (unitAreaLocus D.arH) μ) :
    KZ.SimpleSpectrum (g := 2) (m := 1) (κ := k2) D.arH μ :=
  D.theorem_1_11 D.masurVeechInput hμ he

/-- (D) the L of three equal rectangles, of area one -/
noncomputable def three : Dims := ⟨1, 1, 1 / 3, 1 / 3, by norm_num, by norm_num, by norm_num,
  by norm_num⟩

/-- **there is a stratum of genus two in the sense of the class, with a surface of area one, and
this surface is an L-shaped one** -/
theorem exists_genus_two : IsAbelianStratum 2 k2 three.arH ∧ ∃ x : unitAreaLocus three.arH,
    (three.model.α x.1).IsMarkedDiffeoEquiv three.trans :=
  ⟨inferInstance, three.unitPt (by norm_num [three]), three.equiv_unitPt (by norm_num [three])⟩

end PolySystem.Dims
end RationalBilliards
