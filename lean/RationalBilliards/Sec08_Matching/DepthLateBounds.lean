/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec08_Matching.DepthLateLimits

/-!
# The two bounds of the depth at the late visits of a discrete stage

`exists_late_fields`: on a retained set inside the compact set of Corollary 5.9 the depth `W_j` of
the paper is large and the ratio of the meshes is small at every late visit (tex 1955–1959,
4066–4070).
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups Matrix

namespace RationalBilliards
namespace Sat13Com

open Dynamics Moduli StratumCharts StageChartsV2 StratumDisc2 Thm18 Thm18.StratumInputs
open FlatGr Cor59Alg MixedCase Thm18.Cover Thm18.Cover.FlatBundle Disc38Mesh

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ} [hS : IsAbelianStratum g κ A]
  {𝔐 : SurfaceModel g κ A} {μ : Measure (unitAreaLocus A)}

/-- **the fields `hWlate` and `hWr`** for every retained set inside `Kr ∩ Rm`, from the visit `jl₀`
on.  The block length `h`, the widths `c, c_r` and the level `Wlate` are chosen before `jl₀, Rm`
("the starting index can depend on the widths", tex 4068).  Hypotheses: `exists_lateRm`. -/
theorem exists_late_fields [𝔐.CoverFacts] (I : StratumInputs 𝔐 μ) (FI : FlatInputs I.G)
    (hg : 2 ≤ g) (hκ : ∀ i, 1 ≤ κ i) (x₀ : unitAreaLocus A)
    (hμ : IsAffineInvariantMeasure (abelianPeriodDim g m) A μ)
    (herg : ErgodicSMul SL(2, ℝ) (unitAreaLocus A) μ)
    (hsupp : μ.support = closure (MulAction.orbit SL(2, ℝ) x₀))
    (hdich : BackwardMoments.SupportDichotomy g κ A 𝔐 x₀)
    (huniq : BackwardMoments.AffineUnique g κ A x₀ μ)
    (O : ∀ b, 2 * b ≤ I.G.V.N - 2 → OseledetsInput I b) (hmb : MultBranchInLoci 𝔐 x₀ I.G)
    (ν : Measure (unitAreaLocus A)) [IsProbabilityMeasure ν]
    (hνM₀ : ν (closure (MulAction.orbit SL(2, ℝ) x₀))ᶜ = 0)
    (hU : ∀ s : ℝ, ν.map (fun y => SL2.uSL s • y) = ν)
    (hheight : ∀ N ∈ 𝔐.excludedLoci x₀, ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ j : ℕ,
      ∫⁻ y, 𝔐.height hg hκ N y ∂(ν.map fun y => SL2.aSL (-(j : ℝ)) • y) ≤ C)
    (Fl : ∀ k, k ≤ I.G.V.N - 2 → FlatBundle FI 0 → bSub FI k) (hFl : I.IsCanonFlag FI ν Fl)
    {r : ℕ} (hr1 : r + 1 ≤ I.G.V.N - 2)
    (lab : unitAreaLocus A → Measure (unitAreaLocus A)) (S : Set (Measure (unitAreaLocus A)))
    (h0 : ν (lab ⁻¹' S) ≠ 0)
    {Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)} {p : ℕ} (P : PlaqueAtlas I.G Wf p)
    {Kr : Set ((ℕ × P.𝒜) × (Fin p → ℝ))} (hKr : MeasurableSet Kr)
    {W : ℕ → unitAreaLocus A → ℝ} (hW : ∀ j, Measurable (W j))
    (hcmp : Sat6Depth.DepthCmp P Kr W (stageDepthP I FI (Fl r (Nat.le_of_succ_le hr1))
      (I.wCan FI (Fl r (Nat.le_of_succ_le hr1)) (Fl (r + 1) hr1))))
    (h : ℕ) (c : ℝ) {cr : ℝ} (hcr : 0 < cr) (Wlate : ℝ) {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ (jl₀ : ℕ) (Rm : Set ((ℕ × P.𝒜) × (Fin p → ℝ))), 1 ≤ jl₀ ∧ MeasurableSet Rm ∧
      (∀ j, stageMeas ν lab S (PlaqueAtlasT.earlyPt P j ⁻¹' Rmᶜ) < ε) ∧
      ∀ Rg : Set ((ℕ × P.𝒜) × (Fin p → ℝ)), Rg ⊆ Kr ∩ Rm →
        (∀ j ω, jl₀ ≤ j → PlaqueAtlasT.earlyPt P j ω ∈ PlaqueAtlasT.hitReg P j →
          PlaqueAtlasT.earlyPt P j ω ∈ Rg → Wlate ≤ W j ω) ∧
        (I.Λ (r + 1) - I.Λ r < 0 → ∀ j ω, jl₀ ≤ j →
          PlaqueAtlasT.earlyPt P j ω ∈ PlaqueAtlasT.hitReg P j → PlaqueAtlasT.earlyPt P j ω ∈ Rg →
            Real.exp (h + 2) * (c * Real.exp (-W j ω)) ≤ cr * Real.exp (-(j : ℝ))) := by
  obtain ⟨j₁, Rm, h1, h2, h3⟩ := exists_lateRm I FI hg hκ x₀ hμ herg hsupp hdich huniq O hmb ν hνM₀
    hU hheight Fl hFl hr1 lab S h0 P hKr hW hcmp Wlate (Real.exp (h + 2) * c / cr) hε
  refine ⟨max 1 j₁, Rm, le_max_left _ _, h1, h2, fun Rg hRg => ⟨fun j ω hj hh hR => ?_,
    fun hneg j ω hj hh hR => ?_⟩⟩
  · exact (h3 j ω ((le_max_right _ _).trans hj) hh (hRg hR).1 (hRg hR).2).1
  · have h4 := (h3 j ω ((le_max_right _ _).trans hj) hh (hRg hR).1 (hRg hR).2).2 hneg
    have h5 := mul_le_mul_of_nonneg_left h4 hcr.le
    refine le_trans (le_of_eq ?_) h5
    field_simp

end Sat13Com
end RationalBilliards
