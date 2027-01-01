/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec01_Theorems.BackwardCriterionStratum

/-!
# The affine invariant submanifolds of the stratum and their heights, for Theorem 1.10

Paper v14, tex 219–224, 461–480.  The zeros of a surface of the stratum `H(κ)` have no names, and
the affine invariant submanifold that belongs to `y` is, on the level cover, `uLocus 𝔐 y`
(`Strata/Moduli.lean`, `Sec13_MarkedPoints/SurfacesWithoutNames.lean`).

* `countable_uLocus`: there are countably many of them ([EMM15, Proposition 2.16]);
* `exists_uHeight`: every one of them has a regularized height, the regularization of the function
  of [EMM15, Proposition 2.13] on the stratum; the whole family, as functions on the stratum:
  `Sat21.exists_heights`.

No `sorry`.  Cited axioms: none but those of [EMM15].
-/

open Set Filter Topology Metric MeasureTheory Dynamics
open scoped ENNReal Manifold MatrixGroups Matrix Dynamics

namespace RationalBilliards
namespace Sat20U

open Moduli

variable {g m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X] [MulAction SL(2, ℝ) X]
  [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ} [hS : IsAbelianStratum g κ A]
  {𝔐 : SurfaceModel g κ A}

/-- **countably many loci** ([EMM15, Proposition 2.16]) -/
theorem countable_uLocus (hg : 2 ≤ g) (hκ : ∀ i, 1 ≤ κ i) (G : 𝔐.CoverGeom) :
    (range (uLocus 𝔐)).Countable := by
  refine (EMM15.countable_affine_submanifolds hg hκ 𝔐).mono ?_
  rintro _ ⟨y, rfl⟩
  exact Sat6.isStratumLocus_uLocus G y

/-- Lemma 2.1 for the heights of [EMM15], whatever the own family of the model is -/
theorem isRegularHeight_heightEMM (hg : 2 ≤ g) (hκ : ∀ i, 1 ≤ κ i) [hcov : 𝔐.CoverFacts]
    {N : Set (unitAreaLocus A)} (hN : N = ∅ ∨ 𝔐.IsStratumLocus N) :
    IsRegularHeight N (𝔐.heightEMM hg hκ N) := by
  simp only [SurfaceModel.heightEMM]
  rw [dite_eq_left ⟨hN, hcov⟩]
  exact (Classical.choose_spec (EMM15.exists_height hg hκ 𝔐 N hN)).regularize

/-- **every locus has a regularized height**: the regularization of the height of [EMM15,
Proposition 2.13] -/
theorem exists_uHeight (hg : 2 ≤ g) (hκ : ∀ i, 1 ≤ κ i) (G : 𝔐.CoverGeom) (y : unitAreaLocus A) :
    ∃ F : unitAreaLocus A → ℝ≥0∞, IsRegularHeight (uLocus 𝔐 y) F ∧
      ∀ x z : unitAreaLocus A, 𝔐.Equiv (x : X) (z : X) → F x = F z :=
  have := SurfaceModel.CoverFacts.ofGeom G
  ⟨_, isRegularHeight_heightEMM hg hκ (Or.inr (Sat6.isStratumLocus_uLocus G y)),
    fun _ _ h => Sat20.heightEMM_equiv 𝔐 hg hκ G _ h⟩

end Sat20U
end RationalBilliards
