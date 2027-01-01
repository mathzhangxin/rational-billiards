/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec12_Closing.PropositionsFromStages

/-!
# The rank of an orbit closure is at least one

`Cover.two_le_N`: the absolute part of the tangent space has dimension at least two, since it
contains `πx` and `πy`.
-/

open MeasureTheory Filter Topology Set Matrix
open scoped ENNReal NNReal MatrixGroups BoundedContinuousFunction

namespace RationalBilliards
namespace Thm18

open Dynamics Moduli Centered LabelMeas Units2 SectionToBox StratumDisc2 DiscreteAssembly
open StratumCharts PlaqueLabel StratumInputs Top10 StratumRel RelDirections StageRelV6 StageRelV7
open Module

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ} [hS : IsAbelianStratum g κ A]

variable {hg : 2 ≤ g} {hκ : ∀ i, 1 ≤ κ i} {𝔐 : SurfaceModel g κ A}
    {x₀ : unitAreaLocus A} {μ : Measure (unitAreaLocus A)}
    {hμ : IsAffineInvariantMeasure (abelianPeriodDim g m) A μ}
    {herg : ErgodicSMul SL(2, ℝ) (unitAreaLocus A) μ}
    {hsupp : μ.support = closure (MulAction.orbit SL(2, ℝ) x₀)}
    {ν : Measure (unitAreaLocus A)} [IsProbabilityMeasure ν]
    {hνM : ν (closure (MulAction.orbit SL(2, ℝ) x₀))ᶜ = 0}
    {hU : ∀ s : ℝ, ν.map (fun y => SL2.uSL s • y) = ν}
    {hsys : ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ j : ℕ,
      ∫⁻ y, 𝔐.sysInv (3 / 2) y ∂(ν.map fun y => SL2.aSL (-(j : ℝ)) • y) ≤ C}
    {hheight : ∀ N ∈ 𝔐.excludedLoci x₀, ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ j : ℕ,
      ∫⁻ y, 𝔐.height hg hκ N y ∂(ν.map fun y => SL2.aSL (-(j : ℝ)) • y) ≤ C}

/-! ### Dimensions -/

/-- **`2 ≤ N`** for a nonempty cover: `Ω(x, y) = 1` (tex 777). -/
theorem Cover.two_le_N (G : Cover (g := g) (κ := κ) μ) (p : G.Mt) : 2 ≤ G.V.N := by
  by_contra h
  have h1 : G.V.J = 0 := by
    ext i j
    have hij : i = j := Fin.ext (by omega)
    subst hij
    have h2 := congrFun (congrFun G.V.J_anti i) i
    simp only [Matrix.transpose_apply, Matrix.neg_apply] at h2
    simp only [Matrix.zero_apply]
    linarith
  have h3 := G.dev_area p
  rw [VModel.Ωf_apply, h1, Matrix.zero_mulVec, dotProduct_zero] at h3
  exact zero_ne_one h3

end Thm18
end RationalBilliards
