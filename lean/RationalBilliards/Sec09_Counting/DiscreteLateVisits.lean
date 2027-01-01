/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec08_Matching.DepthLateBounds
import RationalBilliards.Sec08_Matching.ChartsForChoices

/-!
# The late visits of a discrete stage

"when `Q ≠ 0` we have `b_j → 0`" (tex 3080–3081), "by using late hits at fixed `h`" (tex
3887–3888), "the starting index can depend on the widths" (tex 4066–4070): sets of plaque data with
small loss at every visit on which the depth is large and the mesh ratios are small from some visit
on (`LateSet`, `exists_lateSet`).
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups Matrix

namespace RationalBilliards
namespace Sat13Disc

open Dynamics Moduli StratumCharts StageChartsV2 StratumDisc2 Thm18 Thm18.StratumInputs
open FlatGr Cor59Alg MixedCase Thm18.Cover Thm18.Cover.FlatBundle Disc38Mesh

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ} [hS : IsAbelianStratum g κ A]
  {𝔐 : SurfaceModel g κ A} {μ : Measure (unitAreaLocus A)}

/-- **The late visits**: the plaque data `RmL`, of loss `< εL` at every visit, and the first visit
`jL` from which on, at the visits over `Kr` with plaque datum in `RmL`, the depth is at least `Wl`
and, if `q` (that is `Q ≠ 0`), the fine width `c e^{-W_j}` is at most `e^{-h-2}` times the coarse
width `c_r e^{-j}`. -/
structure LateSet {G : Cover (g := g) (κ := κ) μ}
    {Wf : G.Cmp → Submodule ℝ (Fin (G.V.dV - 1) → ℝ)} {p : ℕ} (P : PlaqueAtlas G Wf p)
    (ρ : Measure (unitAreaLocus A)) (Kr : Set ((ℕ × P.𝒜) × (Fin p → ℝ)))
    (W : ℕ → unitAreaLocus A → ℝ) (h : ℕ) (q : Bool) (c cr Wl : ℝ) (εL : ℝ≥0∞) (jL : ℕ)
    (RmL : Set ((ℕ × P.𝒜) × (Fin p → ℝ))) : Prop where
  meas : MeasurableSet RmL
  loss : ∀ j, ρ (PlaqueAtlasT.earlyPt P j ⁻¹' RmLᶜ) < εL
  late : ∀ j ω, jL ≤ j → PlaqueAtlasT.earlyPt P j ω ∈ PlaqueAtlasT.hitReg P j →
    PlaqueAtlasT.earlyPt P j ω ∈ Kr → PlaqueAtlasT.earlyPt P j ω ∈ RmL → Wl ≤ W j ω
  ratio : q = true → ∀ j ω, jL ≤ j → PlaqueAtlasT.earlyPt P j ω ∈ PlaqueAtlasT.hitReg P j →
    PlaqueAtlasT.earlyPt P j ω ∈ Kr → PlaqueAtlasT.earlyPt P j ω ∈ RmL →
      Real.exp (h + 2) * (c * Real.exp (-W j ω)) ≤ cr * Real.exp (-(j : ℝ))

/-- the retained set of the supplied chart record lies in the set `Rm` of the choice -/
lemma Rg_subset_Rm {G : Cover (g := g) (κ := κ) μ}
    {Wf : G.Cmp → Submodule ℝ (Fin (G.V.dV - 1) → ℝ)} {p : ℕ} {P : PlaqueAtlas G Wf p}
    {ρ : Measure (unitAreaLocus A)} [IsFiniteMeasure ρ] {W : ℕ → unitAreaLocus A → ℝ}
    {Ch : Sat7DiscChart.ChartChoice P ρ} {qn : ℕ → unitAreaLocus A → ℝ} {Cq : ℝ} {η : ℝ≥0∞}
    {CI : ChartRestStage.ChartRestIn P ρ W Ch.Bst Ch.C} (h : Ch.IsRec qn Cq η CI) :
    CI.Rg ⊆ Ch.Rm := by
  obtain ⟨K₀, -, -, -, -, -, -, h⟩ := h
  rw [h]
  exact fun y hy => hy.1.2

/-- **The late visits exist** (tex 3080–3081, 4068; `Sat13Com.exists_late_fields`).  Hypotheses:
those of Theorem 1.10, the canonical flag, the depth comparison on `Kr`, and `hq` (`Q ≠ 0` occurs
only
where the exponent of `b_j` is negative: the positive stages, `Disc38Mesh.Λ_rkP_succ_sub_neg`). -/
theorem exists_lateSet [𝔐.CoverFacts] (I : StratumInputs 𝔐 μ) (FI : FlatInputs I.G)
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
    {q : Bool} (hq : q = true → I.Λ (r + 1) - I.Λ r < 0)
    (h : ℕ) (c : ℝ) {cr : ℝ} (hcr : 0 < cr) (Wl : ℝ) {εL : ℝ≥0∞} (hε : 0 < εL) :
    ∃ (jL : ℕ) (RmL : Set ((ℕ × P.𝒜) × (Fin p → ℝ))),
      LateSet P (stageMeas ν lab S) Kr W h q c cr Wl εL jL RmL := by
  obtain ⟨jL, Rm, -, h1, h2, h3⟩ := Sat13Com.exists_late_fields I FI hg hκ x₀ hμ herg hsupp hdich
    huniq O hmb ν hνM₀ hU hheight Fl hFl hr1 lab S h0 P hKr hW hcmp h c hcr Wl hε.ne'
  obtain ⟨h4, h5⟩ := h3 (Kr ∩ Rm) subset_rfl
  exact ⟨jL, Rm, h1, h2, fun j ω hj hh hK hR => h4 j ω hj hh ⟨hK, hR⟩,
    fun hqt j ω hj hh hK hR => h5 (hq hqt) j ω hj hh ⟨hK, hR⟩⟩

end Sat13Disc
end RationalBilliards
