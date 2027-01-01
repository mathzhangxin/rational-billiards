/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec11_Relative.FlatBundle

/-!
# The walk of Lemma 11.4 and the labels of a relative stage

`relWalkPin`: the walk of Lemma 11.4 on the relative flat bundle; `RelLabelFacts`: what Section 11
uses of a label, namely Corollary 4.5 for it, the dimension of its stabilizer and the height
bounds.
-/

namespace RationalBilliards

namespace StageRelV7

section CountS15

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported BoundedContinuousFunction
open Dynamics Moduli Thm18 StratumRel RelDirections StageRelV6

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)} {𝔐 : SurfaceModel g κ A}

/-- **The facts about a label of the relative stage**: `η` is a probability measure, ergodic for
the horocycle flow (Definition 2.4, "labels"), almost every point of `η` is in the single-branch
locus `good` and has complete lifts (Lemma 7.2, almost sure half), and `η` is exceptional (the
definition of the relative stage set, tex 4495–4500). -/
def RelLabelFacts (I : StratumInputs 𝔐 μ) (η : Measure (unitAreaLocus A)) : Prop :=
  IsProbabilityMeasure η ∧ ErgodicSMul horocycleSubgroup (unitAreaLocus A) η ∧
    (∀ᵐ x ∂η, x ∈ I.G.good) ∧
    (∀ᵐ x ∂η, ∀ p : I.G.Mt, I.G.pr p = x → I.G.comp p ∈ I.G.completeC) ∧
    BackwardMoments.IsExceptional id μ η

end CountS15

end StageRelV7

namespace Thm18

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups
open Dynamics Moduli Centered LabelMeas Units2 SectionToBox StratumDisc2 DiscreteAssembly
open StratumCharts

section Top15

open Module

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ} [hS : IsAbelianStratum g κ A]

/-- **The walk of Lemma 11.4 with its data pinned**.  As `rateSetting` does for the base: the
covering inputs are the top-level `FI` ("the relative flat bundle" of the same cover, tex
4495–4500), the loci are the excluded loci `𝒜_M` of Theorem 1.10 (with `∅`), the heights are the
regularized heights of Lemma 2.1 (`SurfaceModel.height`, `isRegularHeight_height`), `a₀ = ∅`, and
the admissibility bound `Cb` is the bound of the backward height moments of `ν` in the hypothesis
of Theorem 1.10 ("`sup_i ∫ f_𝒩 dρ_i < ∞`", tex 1308–1311).  Only the star-norm inputs `SI` (G, "the
`J`-operator norm of `A(g, Z)` is at most `C r_Z^{-2} ‖g‖^3`", tex 4645–4648) remain free. -/
noncomputable def relWalkPin (hg : 2 ≤ g) (hκ : ∀ i, 1 ≤ κ i) (𝔐 : SurfaceModel g κ A)
    [𝔐.CoverFacts]
    (x₀ : unitAreaLocus A) {μ : Measure (unitAreaLocus A)} (ν : Measure (unitAreaLocus A))
    (hheight : ∀ N ∈ 𝔐.excludedLoci x₀, ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ j : ℕ,
      ∫⁻ y, 𝔐.height hg hκ N y ∂(ν.map fun y => SL2.aSL (-(j : ℝ)) • y) ≤ C)
    (I : StratumInputs 𝔐 μ) (FI : FlatInputs I.G)
    (SI : RelFlat.StarInputs I.G ((I.G.V.N - 2) / 2 + I.G.V.r)) : RelFlat.RelWalk I.G where
  FI := FI
  SI := SI
  ι := 𝔐.excludedLoci x₀
  Nset := fun a => a.1
  F := fun a => 𝔐.height hg hκ a.1
  hF := fun a => 𝔐.isRegularHeight_height hg hκ (a.2.imp id And.left)
  a₀ := ⟨∅, Or.inl rfl⟩
  Cb := fun a => (hheight a.1 a.2).choose

end Top15

end Thm18

end RationalBilliards
