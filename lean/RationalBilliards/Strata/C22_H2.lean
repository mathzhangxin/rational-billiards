/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Strata.C21_PeriodManifold
import RationalBilliards.Strata.C11_LSurface

/-!
# Construction of a stratum, 22: `H(2)`

The surface of an L (`PolySystem.Dims`, tex 5656–5658) has genus two and one double zero.  The space
of translation structures of this kind on its smooth surface, up to isomorphisms that are trivial on
`H₁(S₀, Σ; ℤ/3)`, is a Hausdorff, locally compact space with a countable base and an integral period
manifold of dimension `4 = abelianPeriodDim 2 1`, with every clause of `surfaceModel` except the
formula for the area in the period coordinates.

**`Dims.exists_h2`** has no hypothesis.  It is not an instance of the class of strata: missing are
the formula for the area, the restriction to a component, and the measure (literature: Masur,
Veech).

No `sorry`, no axiom.
-/

open Set Filter Topology Metric MeasureTheory Dynamics
open scoped Manifold MatrixGroups ENNReal

namespace RationalBilliards
namespace PolySystem.Dims

open Sec13 Sat19

/-- **the space of the translation surfaces with one double zero**: the clauses of the class of
strata that are constructed here -/
theorem exists_h2 (D : Dims) :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : T2Space X) (_ : LocallyCompactSpace X)
      (_ : SecondCountableTopology X) (_ : ChartedSpace (PeriodSpace (abelianPeriodDim 2 1)) X)
      (_ : MulAction SL(2, ℝ) X) (_ : MulAction {r : ℝ // 0 < r} X) (A : X → ℝ)
      (α : X → TranslationStructure D.Sf D.zero (![2] : Fin 1 → ℕ)),
      IsIntegralPeriodManifold (abelianPeriodDim 2 1) X A ∧
      (∀ q, ∃ x, (α x).IsMarkedDiffeoEquiv q) ∧
      (∀ q, {x : X | (α x).IsMarkedDiffeoEquiv q}.Finite) ∧
      (∀ (B : SL(2, ℝ)) (x : X), ∃ f, IsAffineHomeo (α x) (α (B • x)) B.val f) ∧
      (∀ (r : {r : ℝ // 0 < r}) (x : X), ∃ β : TranslationStructure D.Sf D.zero (![2] : Fin 1 → ℕ),
        (α x).IsLinearlyDeformedBy ((r : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) β ∧
          (α (r • x)).IsMarkedDiffeoEquiv β) ∧
      (∃ γ : Fin (abelianPeriodDim 2 1) → ℝ → D.Sf, (∀ j, Adm D.zero (γ j)) ∧
        ∀ e ∈ atlas (PeriodSpace (abelianPeriodDim 2 1)) X,
          ∃ β : e.source → TranslationStructure D.Sf D.zero (![2] : Fin 1 → ℕ),
            TranslationStructure.IsContinuousFamily β ∧
            (∀ y : e.source, (β y).IsMarkedDiffeoEquiv (α y)) ∧
            ∀ y : e.source, ∀ j,
              periodSpaceToComplex (abelianPeriodDim 2 1) (e y) j = (β y).pathPeriod (γ j)) ∧
      (∀ (x₀ : X) (β : unitInterval → TranslationStructure D.Sf D.zero (![2] : Fin 1 → ℕ)),
        TranslationStructure.IsContinuousFamily β → (β 0).IsMarkedDiffeoEquiv (α x₀) →
          ∃ c : unitInterval → X, Continuous c ∧ c 0 = x₀ ∧
            ∀ t : unitInterval, (α (c t)).IsMarkedDiffeoEquiv (β t)) ∧
      ∀ x : X, Sat13.flatArea (α x) = ENNReal.ofReal (A x) := by
  obtain ⟨γ, θ, C⟩ := D.exists_coord
  let κ : Fin 1 → ℕ := ![2]
  let α : Sp D.zero κ → TranslationStructure D.Sf D.zero κ := fun x => (mkS_surj x).choose
  have hα : ∀ x, mkS (α x) = x := fun x => (mkS_surj x).choose_spec
  refine ⟨Sp D.zero κ, inferInstance, t2Space C, locallyCompact C, secondCountable C, chS C,
    slAct C.hm C.inj, rsAct C.inj, ar, α, isIntegralPeriodManifold C, fun q => ?_,
    finite_fibre C α hα, slm_affine C.hm C.inj α hα, rsm_deformed C.inj α hα,
    ⟨γ, C.gens.adm, fun e he => chart_clause C α hα he⟩, path_lifting C α hα, fun x => ?_⟩
  · obtain ⟨g, hg, -⟩ := mkS_eq.1 (hα (mkS q))
    exact ⟨mkS q, hg.isMarkedDiffeoEquiv⟩
  · conv_rhs => rw [← hα x, ar_mk, ENNReal.ofReal_toReal (flatArea_lt_top _).ne]

end PolySystem.Dims
end RationalBilliards
