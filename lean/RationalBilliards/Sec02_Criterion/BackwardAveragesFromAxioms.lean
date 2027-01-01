/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec02_Criterion.BackwardAverages

/-!
# Lemma 2.3 with the cited theorems as axioms

Lemma 2.3, the convergence of the averaged backward measures
(`BackwardMoments.tendsto_backward_averages'`), with [EMM15, Theorem 1.3] for the upper triangular
group and the countability of the affine submanifolds as cited axioms.
-/

open MeasureTheory Filter Topology Set
open scoped Dynamics ENNReal Manifold MatrixGroups

namespace RationalBilliards
namespace BackwardMoments

open Dynamics Moduli

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type*} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A]

/-- [EMM15, Theorem 1.3] in the form `EMM15Thm13` used by `classification` (from the stratum
axiom and the (G) hypothesis `SurfaceModel.CoverFacts 𝔐`). -/
theorem emm15Thm13_upperTriangular (hg : 2 ≤ g) (hκ : ∀ i, 1 ≤ κ i) (𝔐 : SurfaceModel g κ A)
    [𝔐.CoverFacts] : EMM15Thm13 g κ A SL2.upperTriangular := by
  intro η hη herg
  exact EMM15.ergodic_P_invariant_affine hg hκ 𝔐 η

/-- [EMM15, Proposition 2.16] in the form `LociCountable`. -/
theorem lociCountable (hg : 2 ≤ g) (hκ : ∀ i, 1 ≤ κ i) (𝔐 : SurfaceModel g κ A) :
    LociCountable 𝔐 := by
  unfold LociCountable
  rcases h : 𝔐.goodOwn with _ | o
  · simp only [SurfaceModel.isLocus_iff_of_none h]
    exact EMM15.countable_affine_submanifolds hg hκ 𝔐
  · simp only [SurfaceModel.isLocus_iff_of_some h]
    exact (SurfaceModel.ownOK_of_goodOwn h).countable

/-- **Lemma 2.3, convergence of the averaged backward measures**, with [EMM15, Theorem 1.3] and
[EMM15, Proposition 2.16] supplied by the axioms. -/
theorem tendsto_backward_averages' (hg : 2 ≤ g) (hκ : ∀ i, 1 ≤ κ i) (𝔐 : SurfaceModel g κ A)
    [𝔐.CoverFacts]
    (x₀ : unitAreaLocus A) (μ : Measure (unitAreaLocus A))
    (hμ : IsAffineInvariantMeasure (abelianPeriodDim g m) A μ)
    (herg : ErgodicSMul SL(2, ℝ) (unitAreaLocus A) μ)
    (hdec : HasErgodicDecomposition g κ A SL2.upperTriangular)
    (hdich : SupportDichotomy g κ A 𝔐 x₀)
    (huniq : AffineUnique g κ A x₀ μ)
    (ν : Measure (unitAreaLocus A)) (hνM : ν (closure (MulAction.orbit SL(2, ℝ) x₀))ᶜ = 0)
    (hheight : ∀ N ∈ 𝔐.excludedLoci x₀, ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ j : ℕ,
      ∫⁻ y, 𝔐.height hg hκ N y ∂(ν.map fun y => SL2.aSL (-(j : ℝ)) • y) ≤ C)
    (ρ : Measure (unitAreaLocus A)) [IsProbabilityMeasure ρ]
    (hρU : ∀ σ : ℝ, ρ.map (fun y => SL2.uSL σ • y) = ρ)
    {c : ℝ≥0∞} (hc : c ≠ ∞) (hρν : ρ ≤ c • ν) :
    Tendsto (discAvgP ρ) atTop (𝓝 ⟨μ, hμ.isProbabilityMeasure⟩) ∧
      Tendsto (contAvgP ρ) atTop (𝓝 ⟨μ, hμ.isProbabilityMeasure⟩) :=
  tendsto_backward_averages hg hκ 𝔐 x₀ μ hμ herg SL2.upperTriangular (fun _ hp => hp)
    (emm15Thm13_upperTriangular hg hκ 𝔐) hdec (lociCountable hg hκ 𝔐) hdich huniq ν hνM hheight
    ρ hρU hc hρν

end BackwardMoments
end RationalBilliards
