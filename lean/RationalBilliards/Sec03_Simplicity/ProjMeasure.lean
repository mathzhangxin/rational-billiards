/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

/-!
# Probability measures on projective space: definitions

A Borel probability measure on the projective space `ℙ(ℝ^k)` is the same thing as a probability
measure on the σ-algebra of Borel *cones* of `ℝ^k ∖ {0}` (sets invariant under multiplication by
nonzero scalars).  We represent such a measure by a Borel probability measure `ν` on `ℝ^k` with
`ν {0} = 0` (for instance its lift to the unit sphere); only the values of `ν` on cones matter.

* `IsCone C` — `C ⊆ ℝ^k` is invariant under multiplication by nonzero scalars.
* `ProjInvariant ν Γ` — the measure on projective space represented by `ν` is invariant under
  the projective action of every `g ∈ Γ ⊆ GL_k(ℝ)`: `ν (g⁻¹ C) = ν C` for every Borel cone `C`.
-/

open MeasureTheory

namespace RationalBilliards

variable {k : ℕ}

/-- `C` is invariant under multiplication by nonzero scalars. -/
def IsCone (C : Set (Fin k → ℝ)) : Prop :=
  ∀ c : ℝ, c ≠ 0 → ∀ v ∈ C, c • v ∈ C

/-- The measure on projective space represented by `ν` is invariant under the projective action
of every element of `Γ`. -/
def ProjInvariant (ν : Measure (Fin k → ℝ)) (Γ : Set (GL (Fin k) ℝ)) : Prop :=
  ∀ g ∈ Γ, ∀ C : Set (Fin k → ℝ), MeasurableSet C → IsCone C →
    ν ((fun v => (g : Matrix (Fin k) (Fin k) ℝ).mulVec v) ⁻¹' C) = ν C

/-- A linear subspace is a cone. -/
lemma isCone_submodule (W : Submodule ℝ (Fin k → ℝ)) : IsCone (W : Set (Fin k → ℝ)) :=
  fun c _ _ hv => W.smul_mem c hv

/-- A linear subspace of `ℝ^k` is a Borel set. -/
lemma measurableSet_submodule (W : Submodule ℝ (Fin k → ℝ)) :
    MeasurableSet (W : Set (Fin k → ℝ)) :=
  (Submodule.isClosed_of_finiteDimensional W).measurableSet

end RationalBilliards
