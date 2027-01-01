/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec05_Flags.SplittingAtStage
import RationalBilliards.Sec10_Mixed.Assembly

/-!
# The index of Corollary 5.9 at the stages

"For `0 ≤ ℓ <`" `n` the index is `r = 2n - ℓ - 1` at a positive discrete stage and `r = k - 1` at a
negative one (`rkP`, `rknP`); Corollary 5.9 holds for every such index (`tightSeq_qnPin_any`).
Paper: tex 4095, 4202–4203.
-/

open MeasureTheory Filter Topology Set Matrix
open scoped ENNReal NNReal MatrixGroups

namespace RationalBilliards
namespace Thm18

open Dynamics Moduli Cor59Alg Cover Cover.FlatBundle StageChartsV2

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)} {𝔐 : SurfaceModel g κ A}

namespace StratumInputs

variable (I : StratumInputs 𝔐 μ)

/-! ### The flag indices of the discrete stages (`rk`, `rkn`) -/

/-- **(D) The index `r` of the positive discrete stage `ℓ`**: "For `0 ≤ ℓ < n`, take
`k = 2n − ℓ`, `F = F_k`, `G = F_{k−1}`" (tex 2459–2461), with `n = (N−2)/2`; the depth and
`q_j` use `G = F_r`, `F = F_{r+1}`, so `r = k − 1 = 2n − ℓ − 1`. -/
def rkP (ℓ : ℕ) : ℕ := 2 * ((I.G.V.N - 2) / 2) - ℓ - 1

theorem rkP_le (ℓ : ℕ) : I.rkP ℓ ≤ I.G.V.N - 2 := by
  unfold rkP; omega

theorem rkP_succ_le {ℓ : ℕ} (hℓ : ℓ < (I.G.V.N - 2) / 2) : I.rkP ℓ + 1 ≤ I.G.V.N - 2 := by
  unfold rkP; omega

/-- at a positive stage `r = 2n − ℓ − 1 ≥ n ≥ 1` -/
theorem rkP_pos {ℓ : ℕ} (hℓ : ℓ < (I.G.V.N - 2) / 2) : 0 < I.rkP ℓ := by
  unfold rkP; omega

/-- **(D) The index `r` of the negative discrete stage `k`**: "Thereafter we use
`k = n, n−1, …, 1`" with `F = F_k`, `G = F_{k−1}` (tex 2492–2496), so `r = k − 1`; capped at
`N − 2` only so that it is a flag index for every `k` (on the stages `1 ≤ k ≤ n` it is `k − 1`,
`rknP_eq`). -/
def rknP (k : ℕ) : ℕ := min (k - 1) (I.G.V.N - 2)

theorem rknP_eq {k : ℕ} (hkn : k ≤ (I.G.V.N - 2) / 2) : I.rknP k = k - 1 := by
  unfold rknP; omega

theorem rknP_succ_le {k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ (I.G.V.N - 2) / 2) :
    I.rknP k + 1 ≤ I.G.V.N - 2 := by
  unfold rknP; omega

variable (FI : FlatInputs I.G)

/-- **Corollary 5.9 for every index**: `qnPin` is tight for every stage measure, by
`tightSeq_qnPin_stage` when `r > 0` and `tightSeq_qnPin_zero` when `r = 0` ("For `k=1` the
splitting is unique"). Hypotheses: top-level hypotheses of Theorem 1.10 and a canonical flag. -/
theorem tightSeq_qnPin_any (hg : 2 ≤ g) (hκ : ∀ i, 1 ≤ κ i) [𝔐.CoverFacts]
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
    {r : ℕ} (hr1 : r + 1 ≤ I.G.V.N - 2)
    (lab : unitAreaLocus A → Measure (unitAreaLocus A)) (S : Set (Measure (unitAreaLocus A)))
    (h0 : ν (lab ⁻¹' S) ≠ 0) :
    TightSeq (StratumDisc2.stageMeas ν lab S) (I.qnPin FI Fl hr1) := by
  rcases Nat.eq_zero_or_pos r with h | h
  · subst h
    exact I.tightSeq_qnPin_zero FI Fl hr1 _
  · exact I.tightSeq_qnPin_stage FI hg hκ x₀ hμ herg hsupp hdich huniq O hmb ν hνM hU hheight
      Fl hFl h hr1 lab S h0

end StratumInputs
end Thm18
end RationalBilliards

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Filter Topology Set Matrix
open scoped ENNReal NNReal MatrixGroups
