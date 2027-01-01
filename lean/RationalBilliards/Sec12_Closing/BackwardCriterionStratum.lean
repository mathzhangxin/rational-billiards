/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec12_Closing.BackwardCriterion
import RationalBilliards.Hodge.StarFlat
import RationalBilliards.MarkedCover.IsomorphismsLinear

/-!
# Theorem 1.10 from the finite level cover

**`theorem_1_10_of_class`**: Theorem 1.10 (tex 461–480) for a point of a stratum with a finite
normal level cover (`CoverGeom₁`, tex 752–756), which is supplied by `Sat19.strataFacts`. The marked
cover and its Hodge data are constructed; [Fi16a, Theorem 1.3] (`StarStatement`, tex 801–804) is
derived for it.
-/

open MeasureTheory Filter Topology Set Matrix
open scoped ENNReal NNReal MatrixGroups

namespace RationalBilliards
namespace Sat19Com

open Dynamics Moduli

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ} [hS : IsAbelianStratum g κ A]

/-- **[Fi16a, Theorem 1.3]** as quoted in tex 801–804, for the ergodic affine measures of the
stratum: on every marked cover as constructed (`exists_covDat`) the image of `𝒱_a` under the Hodge
star is flat (`CovDat.StarFlat`). -/
def StarStatement (𝔐 : SurfaceModel g κ A) : Prop :=
  ∀ (μ : Measure (unitAreaLocus A)), IsAffineInvariantMeasure (abelianPeriodDim g m) A μ →
    ErgodicSMul SL(2, ℝ) (unitAreaLocus A) μ → ∀ C : CovDat (mkData 𝔐) μ, C.StarFlat

/-- [Fi16a, Theorem 1.3] in genus at least two (`Sat19St.star_flat`) -/
theorem starStatement (hg : 2 ≤ g) (hκ : ∀ i, 1 ≤ κ i) (𝔐 : SurfaceModel g κ A) :
    StarStatement 𝔐 := fun _ hμ herg C => Sat19St.star_flat C hg hκ hμ herg

/-- **The input of Theorem 1.10 without the marked cover** -/
structure InputsCls (𝔐 : SurfaceModel g κ A) where
  /-- (G) the normal level cover (tex 752–756, 985–990) -/
  cover₁ : CoverGeom₁ 𝔐

variable {𝔐 : SurfaceModel g κ A}

/-- the data of the marked cover from the finite normal level cover -/
theorem InputsCls.base (T : InputsCls 𝔐) (hg : 2 ≤ g) (hκ : ∀ i, 1 ≤ κ i) {x₀ : unitAreaLocus A}
    {μ : Measure (unitAreaLocus A)}
    (hμ : IsAffineInvariantMeasure (abelianPeriodDim g m) A μ)
    (herg : ErgodicSMul SL(2, ℝ) (unitAreaLocus A) μ)
    (hsupp : μ.support = closure (MulAction.orbit SL(2, ℝ) x₀)) :
    Nonempty (Thm18.Inputs38XBase 𝔐 hμ) := by
  obtain ⟨C⟩ := exists_covDat (mkData 𝔐) hμ x₀ hsupp
  have hH := starStatement hg hκ 𝔐 μ hμ herg C
  exact ⟨⟨T.cover₁.toCoverGeom₀, C.geom hH.ask hμ, C.properMod hH.ask hμ⟩⟩

/-- one set of inputs serves every backward limit `ν` -/
theorem InputsCls.family (T : InputsCls 𝔐) (hg : 2 ≤ g) (hκ : ∀ i, 1 ≤ κ i) (x₀ : unitAreaLocus A)
    (μ : Measure (unitAreaLocus A)) : Thm18.FamilyInputs38X hg hκ 𝔐 x₀ μ :=
  fun hμ herg hsupp _ _ _ _ _ _ => let ⟨B⟩ := T.base hg hκ hμ herg hsupp; ⟨⟨B⟩⟩

/-- **Theorem 1.10 (Backward moment criterion)**, with the marked cover constructed -/
theorem theorem_1_10_of_class (hg : 2 ≤ g) (hκ : ∀ i, 1 ≤ κ i) (𝔐 : SurfaceModel g κ A)
    (x₀ : unitAreaLocus A) (μ : Measure (unitAreaLocus A)) (T : InputsCls 𝔐) :
    backward_moment_criterionStatement hg hκ 𝔐 x₀ μ :=
  theorem_1_10_X38 hg hκ 𝔐 x₀ μ (T.family hg hκ x₀ μ)

/-- the data of the marked cover of a measure, when the Hodge star is flat on it -/
theorem base_of_star (G : CoverGeom₁ 𝔐)
    {μ : Measure (unitAreaLocus A)} (hμ : IsAffineInvariantMeasure (abelianPeriodDim g m) A μ)
    {C : CovDat (mkData 𝔐) μ} (hC : C.StarFlat) : Nonempty (Thm18.Inputs38XBase 𝔐 hμ) :=
  ⟨⟨G.toCoverGeom₀, C.geom hC.ask hμ, C.properMod hC.ask hμ⟩⟩

/-- the inputs of Theorem 1.1 at every point and for every measure of the stratum -/
theorem InputsCls.all11 (T : InputsCls 𝔐) : Thm11.AllInputs38X' (g := g) (κ := κ) A :=
  fun hg hκ x₀ μ => ⟨𝔐, ⟨T.cover₁.toCoverGeom₀.toCoverGeom⟩, T.family hg hκ x₀ μ⟩

/-- the level cover is trivial when the points of the unit area locus are pairwise different
surfaces -/
def CoverGeom₁.ofInjective
    (h : ∀ x y : unitAreaLocus A, 𝔐.Equiv (x : X) (y : X) → x = y) : CoverGeom₁ 𝔐 :=
  letI : MulAction PUnit.{1} (unitAreaLocus A) :=
    { smul := fun _ x => x, one_smul := fun _ => rfl, mul_smul := fun _ _ _ => rfl }
  { Γ := PUnit
    continuous_deck := fun _ => continuous_id
    equiv_iff := fun x y => ⟨fun hxy => ⟨1, h x y hxy⟩, fun ⟨_, hγ⟩ => by
      have h1 : x = y := hγ
      rw [h1]; exact SurfaceModel.Equiv.refl 𝔐 _⟩ }

/-- **Theorem 1.10 without any hypothesis on covers**, on a model of the stratum whose points of
area one are pairwise different surfaces -/
theorem theorem_1_10_of_injective (hg : 2 ≤ g) (hκ : ∀ i, 1 ≤ κ i) (𝔐 : SurfaceModel g κ A)
    (x₀ : unitAreaLocus A) (μ : Measure (unitAreaLocus A))
    (h : ∀ x y : unitAreaLocus A, 𝔐.Equiv (x : X) (y : X) → x = y) :
    backward_moment_criterionStatement hg hκ 𝔐 x₀ μ :=
  theorem_1_10_of_class hg hκ 𝔐 x₀ μ ⟨CoverGeom₁.ofInjective h⟩

end Sat19Com
end RationalBilliards
