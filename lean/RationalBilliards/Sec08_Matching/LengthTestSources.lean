/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec08_Matching.LengthTestStage
import RationalBilliards.Sec08_Matching.LT08_StageMeasures

/-!
# Lemma 8.8, the length test on a patch, IV: the estimates at the source for the measure of a stage

`goodRowsAt_stage`: for the canonical flag and the measure of a stage the estimates imposed at the
source (tex 3495–3505) hold outside a set of small mass, by the length test of
`Sec08_Matching/LT08_StageMeasures.lean`;
the factor `1 / ν(lab⁻¹ S)` of the stage measure goes into the constant.
-/

open MeasureTheory Set Filter Matrix
open scoped ENNReal NNReal MatrixGroups Topology

namespace RationalBilliards
namespace Sat10Len

open Dynamics Moduli StratumDisc2 Thm18 Thm18.StratumInputs
open FlatGr Cor59Alg MixedCase Thm18.Cover Thm18.Cover.FlatBundle Thm18.Sat9Len

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)} {𝔐 : SurfaceModel g κ A}

/-- **The estimates at the source hold for the stage measure** (tex 3495–3505), `k = r + 1` -/
theorem goodRowsAt_stage (I : StratumInputs 𝔐 μ) (FI : FlatInputs I.G) (hg : 2 ≤ g)
    (hκ : ∀ i, 1 ≤ κ i) [𝔐.CoverFacts]
    (x₀ : unitAreaLocus A) (hμ : IsAffineInvariantMeasure (abelianPeriodDim g m) A μ)
    (herg : ErgodicSMul SL(2, ℝ) (unitAreaLocus A) μ)
    (hsupp : μ.support = closure (MulAction.orbit SL(2, ℝ) x₀))
    (hdich : BackwardMoments.SupportDichotomy g κ A 𝔐 x₀)
    (huniq : BackwardMoments.AffineUnique g κ A x₀ μ)
    (O : ∀ b, 2 * b ≤ I.G.V.N - 2 → OseledetsInput I b) (hmb : MultBranchInLoci 𝔐 x₀ I.G)
    (ν : Measure (unitAreaLocus A)) [IsProbabilityMeasure ν]
    (hνM : ν (closure (MulAction.orbit SL(2, ℝ) x₀))ᶜ = 0)
    (hU : ∀ s : ℝ, ν.map (fun y => SL2.uSL s • y) = ν)
    (hheight : ∀ N ∈ 𝔐.excludedLoci x₀, ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ j : ℕ,
      ∫⁻ y, 𝔐.height hg hκ N y ∂(ν.map fun y => SL2.aSL (-(j : ℝ)) • y) ≤ C)
    (Fl : ∀ k, k ≤ I.G.V.N - 2 → FlatBundle FI 0 → bSub FI k) (hFl : I.IsCanonFlag FI ν Fl)
    {r : ℕ} (hr1 : r + 1 ≤ I.G.V.N - 2) (lab : unitAreaLocus A → Measure (unitAreaLocus A))
    (S : Set (Measure (unitAreaLocus A))) (hS : ν (lab ⁻¹' S) ≠ 0) :
    GoodRowsAt I FI (Fl r (Nat.le_of_succ_le hr1)) (Fl (r + 1) hr1) (stageMeas ν lab S) := by
  intro hr
  have : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
  obtain ⟨D₁, ε, L, h1, h2, h3, h4, h5, h6, h7⟩ := exists_exponents I hr hr1
  obtain ⟨C, c, hc, H⟩ := exists_goodRow_stage I FI hg hκ x₀ hμ herg hsupp hdich huniq O hmb ν hνM
    hU hheight Fl hFl hr hr1 h1 h2 L h4 h5
  have hfin : (ν (lab ⁻¹' S))⁻¹ ≠ ∞ := ENNReal.inv_ne_top.2 hS
  refine ⟨hr1, D₁, ε, L, C, (ν (lab ⁻¹' S))⁻¹.toReal * C, c, h3, h6, h7, hc, fun u j hj => ?_⟩
  obtain ⟨Bad, -, -, hB, hgood⟩ := H u j hj
  refine ⟨Bad, (hB lab S).trans_eq ?_, hgood⟩
  rw [mul_assoc, ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hfin]

end Sat10Len
end RationalBilliards
