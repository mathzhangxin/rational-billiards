/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Strata.FiniteNormalCover
import RationalBilliards.Sec14_Billiards.CountingFromLevelCover

/-!
# The theorems of the paper on a stratum that exists: `H(2)`

`D : PolySystem.Dims` is an L-shaped table (tex 5656–5658); `D.H2` is the constructed component of
`H(2)` (with a level structure of level three) that contains its surface.  The **one** hypothesis is
`D.MasurVeechInput`: the Masur–Veech measure on the unit area locus of `D.H2` is finite (H. Masur,
W. A. Veech, Ann. of Math. 115 (1982)).  It is a theorem, `Dims.masurVeechInput` in
`Strata/C35_Instances.lean`; the statements without it are in
`Sec15_LShape/TheoremsOnH2Statements.lean`.  From it:

* `Dims.inputs`: the input of Theorems 1.1, 1.3, 1.10 holds (`InputsCls`): the class of strata and
  the level cover are not hypotheses;
* `Dims.theorem_1_1`, `theorem_1_3`, `theorem_1_10`, `theorem_1_11` for this stratum, at every point
  and for every measure as in the paper;
* `Dims.unitPt`: an L of area one is a point of the unit area locus, so the theorems speak of it.

Nothing about flat surfaces, moduli or Hodge theory is assumed.  No `sorry`, no axiom of its own;
the cited axioms are those of `theorem_1_10_of_class` and `theorem_1_11_of_class`.
-/

open Set Filter Topology MeasureTheory Function Dynamics
open scoped ENNReal MatrixGroups Real Manifold BoundedContinuousFunction

namespace RationalBilliards
namespace PolySystem.Dims

open Moduli Sec13 Sat13 Sat18 Sat18Cnt Sat19 Sat19Com

variable (D : Dims)

/-- **the level cover of the constructed stratum is a theorem** -/
noncomputable def coverGeom [IsAbelianStratum 2 k2 D.arH] : CoverGeom₁ D.model :=
  coverGeom_cp isAdmissibleAbelianStratum_genusTwo D.coord_gam _ D.e0_spec.1 D.e0_spec.2 D.rb_e0

/-- the input of Theorems 1.1, 1.3, 1.10 -/
noncomputable def inputs [IsAbelianStratum 2 k2 D.arH] : InputsCls D.model := ⟨D.coverGeom⟩

lemma k2_pos : ∀ i, 1 ≤ k2 i := fun i => by
  rw [Subsingleton.elim i 0]; exact one_le_two

/-- **Theorem 1.1** for the constructed component of `H(2)` -/
theorem theorem_1_1 (hMV : D.MasurVeechInput) (x₀ : unitAreaLocus D.arH) :
    have := D.isAbelianStratum_of_measure hMV
    ∃ μ : Measure (unitAreaLocus D.arH), IsAffineInvariantMeasure (abelianPeriodDim 2 1) D.arH μ ∧
      ErgodicSMul SL(2, ℝ) (unitAreaLocus D.arH) μ ∧
      μ.support = closure (MulAction.orbit SL(2, ℝ) x₀) ∧
      ∀ φ : unitAreaLocus D.arH →ᵇ ℝ, Tendsto (fun t : ℝ => (2 * Real.pi)⁻¹ *
        ∫ θ in (0 : ℝ)..2 * Real.pi, φ ((SL2.aSL t * SL2.rSL θ) • x₀)) atTop
          (𝓝 (∫ x, φ x ∂μ)) := by
  have := D.isAbelianStratum_of_measure hMV
  exact theorem_1_1_of_class le_rfl k2_pos D.coverGeom x₀

/-- **Theorem 1.3** (every obstacle a zero) for the constructed component of `H(2)` -/
theorem theorem_1_3 (hMV : D.MasurVeechInput) (x₀ : unitAreaLocus D.arH) :
    have := D.isAbelianStratum_of_measure hMV
    ∃ μ : Measure (unitAreaLocus D.arH), IsAffineInvariantMeasure (abelianPeriodDim 2 1) D.arH μ ∧
      ErgodicSMul SL(2, ℝ) (unitAreaLocus D.arH) μ ∧
      μ.support = closure (MulAction.orbit SL(2, ℝ) x₀) ∧
      CylAsymptotics (μ.map D.model.proj) (cylN D.model) (D.model.proj x₀) := by
  have := D.isAbelianStratum_of_measure hMV
  exact theorem_1_3_zeros_of_class le_rfl k2_pos D.coverGeom x₀

/-- **Theorem 1.10** for the constructed component of `H(2)` -/
theorem theorem_1_10 (hMV : D.MasurVeechInput) (x₀ : unitAreaLocus D.arH)
    (μ : Measure (unitAreaLocus D.arH)) :
    have := D.isAbelianStratum_of_measure hMV
    backward_moment_criterionStatement le_rfl k2_pos D.model x₀ μ := by
  have := D.isAbelianStratum_of_measure hMV
  exact theorem_1_10_of_class le_rfl k2_pos D.model x₀ μ D.inputs

/-- **Theorem 1.11** for the constructed component of `H(2)` -/
theorem theorem_1_11 (hMV : D.MasurVeechInput) {μ : Measure (unitAreaLocus D.arH)}
    (hμ : IsAffineInvariantMeasure (abelianPeriodDim 2 1) D.arH μ) :
    have := D.isAbelianStratum_of_measure hMV
    ErgodicSMul SL(2, ℝ) (unitAreaLocus D.arH) μ →
      KZ.SimpleSpectrum (g := 2) (m := 1) (κ := k2) D.arH μ := by
  have := D.isAbelianStratum_of_measure hMV
  exact fun herg => theorem_1_11_of_class le_rfl k2_pos D.model hμ herg

/-- (D) an L of area one as a point of the unit area locus -/
noncomputable def unitPt (h : D.a₀ * D.b₀ + D.a₁ * D.b₀ + D.a₀ * D.b₁ = 1) :
    unitAreaLocus D.arH := ⟨D.pt, by
  change ar (mkS D.trans : Sp D.zero k2) = 1
  rw [ar_mk, D.flatArea_trans, h, ENNReal.ofReal_one, ENNReal.toReal_one]⟩

/-- the surface of this point is the L -/
theorem equiv_unitPt [IsAbelianStratum 2 k2 D.arH]
    (h : D.a₀ * D.b₀ + D.a₁ * D.b₀ + D.a₀ * D.b₁ = 1) :
    (D.model.α (D.unitPt h).1).IsMarkedDiffeoEquiv D.trans := D.mk_pt

end PolySystem.Dims
end RationalBilliards
