/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.MarkedCover.ComponentsAndSection
import RationalBilliards.Sec09_Counting.FinitelyManyPatches

/-!
# The linear coordinates of `y^⊥` of the constructed cover are bounded

`CoverCore.secIotaBdd`: over compact sets of marked points the linear parametrization of the
sections `{x : Ω(x, y) = 1}` is bounded (tex 2207–2215, 2964).
-/

open MeasureTheory Set Filter Topology Matrix
open scoped ENNReal NNReal MatrixGroups

namespace RationalBilliards
namespace Sat9Top

open Dynamics Moduli Thm18 SectionToBox

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)}
  (G : CoverCore (g := g) (κ := κ) μ)

/-- the coordinates of `y^⊥` of the constructed cover are isometric (tex 2207–2215: `Φ` is defined
on `y^⊥ ⊂ V` itself) -/
theorem CoverCore.secι_isometric (b : G.toCover.Cmp) (hb : b ∈ G.toCover.completeC)
    (v : Fin (G.V.dV - 1) → ℝ) :
    G.toCover.secι b v ⬝ᵥ G.toCover.secι b v = v ⬝ᵥ v := by
  obtain ⟨x, y, ι, -, -, -, h4, -, h5⟩ := (G.exists_prm.choose_spec.2 b hb).2
  have h : ∀ w, G.toCover.dev (G.toCover.Φ b w) = (x + ι w, y) := h4
  have h1 : ι = G.toCover.secι b := by
    refine LinearMap.ext fun w => ?_
    have e0 : x = G.toCover.secX b :=
      ((add_zero x).symm.trans (congrArg (x + ·) (map_zero ι).symm)).trans
        ((congrArg Prod.fst ((h 0).symm.trans ((G.toCover.sec_spec hb).2.2.2 0))).trans
          ((congrArg (G.toCover.secX b + ·) (map_zero (G.toCover.secι b))).trans (add_zero _)))
    have e1 : x + ι w = G.toCover.secX b + G.toCover.secι b w :=
      congrArg Prod.fst ((h w).symm.trans ((G.toCover.sec_spec hb).2.2.2 w))
    exact add_left_cancel (e1.trans (congrArg (· + G.toCover.secι b w) e0.symm))
  rw [← h1]
  exact h5 v

/-- **`SecIotaBdd` holds for the constructed cover** (tex 2207–2215, 2964): no hypothesis -/
theorem CoverCore.secIotaBdd : Sat10Inc.SecIotaBdd G.toCover :=
  Sat10Inc.secIotaBdd_of_isometric G.toCover G.secι_isometric

end Sat9Top
end RationalBilliards
