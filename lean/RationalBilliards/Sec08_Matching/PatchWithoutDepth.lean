/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec09_Counting.DiscreteExperiment
import RationalBilliards.Sec08_Matching.ChartLayer

/-!
# Lemma 8.5 on a patch when no depth is used

In the mixed case the matching has no plane scale: the depth is `0`, and Lemma 8.5 holds without
the comparison of depths of Lemma 8.4 (tex 4084–4086).
-/

open MeasureTheory Set ProbabilityTheory
open scoped ENNReal NNReal

namespace RationalBilliards
namespace DiscreteBuilder24

open StratumDisc StratumSkel DiscreteLoss PatchCharts StageChartsV2 Sat6Charts

variable {X 𝒜 Xs Pt Y : Type} [MeasurableSpace X] [MeasurableSpace 𝒜] [StandardBorelSpace 𝒜]
  [Nonempty 𝒜] [MeasurableSpace Xs] [StandardBorelSpace Xs] [Nonempty Xs] [MeasurableSpace Pt]
  [MeasurableSpace Y] {ρ : Measure X} [IsFiniteMeasure ρ] {W : ℕ → X → ℝ} {Bst : ℝ}
  {ι : ℕ → X → 𝒜 × Xs} {Hc : ℕ → Set (𝒜 × Xs)} {θ : ℕ → 𝒜 × Xs → X}
  {κ : ℕ → ℕ → Kernel (ℤ × 𝒜) Pt} {Φ : ℕ → ℕ → X × Pt → Y} {τ : ℕ → X → Y} {Rs : ℕ → Set X}
  {qd : ℕ → X → ℝ} {Cq : ℝ} {j₀ : ℕ}

/-- the full record of a patch without depth -/
noncomputable def PatchBranchPre.toZero (B : PatchBranchPre ρ W Bst ι Hc θ κ Φ τ Rs qd Cq j₀)
    (hW0 : ∀ j ω, W j ω = 0) : PatchBranchIn ρ W Bst ι Hc θ κ Φ τ Rs qd Cq j₀ :=
  { B with
    E₀ := ℝ
    E := ℝ
    hdepthC := fun N j _ p _ _ _ _ => by
      have e : Real.exp (-(j : ℝ)) * Real.exp j = 1 := by rw [← Real.exp_add]; simp
      refine ⟨scaledDepthPre 1 (Real.exp j) (Real.exp_pos _), ?_, ?_, ?_⟩
      · show ‖(1 : ℝ)‖ ≤ 1
        rw [norm_one]
      · show Real.exp (-(j : ℝ)) * Real.exp j = _
        rw [e, hW0]; simp
      · show Real.exp (-(j : ℝ)) * Real.exp j = _
        rw [e, hW0]; simp }

/-- **Lemma 8.5 on a patch without depth** (`PatchBranchIn.hdom`) -/
theorem PatchBranchPre.hdom_zero (B : PatchBranchPre ρ W Bst ι Hc θ κ Φ τ Rs qd Cq j₀)
    (hW0 : ∀ j ω, W j ω = 0)
    (hι : ∀ j, Measurable (ι j)) (hHc : ∀ j, MeasurableSet (Hc j))
    (hθm : ∀ j, Measurable (θ j)) (hθ : ∀ j, ∀ ω ∈ ι j ⁻¹' Hc j, θ j (ι j ω) = ω)
    (hW : ∀ i, Measurable (W i)) (hRs : ∀ j, MeasurableSet (Rs j))
    (hqd : ∀ j ω, ω ∈ Rs j → qd j ω ≤ Cq) (hτ : ∀ j, Measurable (τ j))
    (hΦm : ∀ N j, Measurable (Φ N j)) {N j : ℕ} (hj : j₀ ≤ j) {u : X → ℝ} (hu : Measurable u)
    (hu01 : ∀ ω, u ω ∈ Icc (0 : ℝ) 1)
    (huH : ∀ ω, u ω ≤ (patchHs ι Hc j ∩ Rs j).indicator 1 ω)
    (hv : Measurable (patchV W Bst ι Hc N j)) :
    (experiment ρ u (patchV W Bst ι Hc N j) hv (κ N j)).map (Φ N j) ≤
      B.Cdom • ρ.map (τ j) :=
  (B.toZero hW0).hdom hι hHc hθm hθ hW hRs hqd hτ hΦm hj hu hu01 huH hv

end DiscreteBuilder24
end RationalBilliards
