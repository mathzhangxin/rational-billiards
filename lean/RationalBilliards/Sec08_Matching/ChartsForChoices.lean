/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec08_Matching.ChartsWithNorm

/-!
# The charts of a discrete stage for given choices

`ChartChoice`: the constant of (8.4), the message code, the first visit and the retained set;
`exists_isRec`: for every choice the global charts of Section 8.1 exist with these data (tex
2845–2925, 3593–3618).
-/

open MeasureTheory Set Filter Matrix Topology
open scoped ENNReal NNReal MatrixGroups

namespace RationalBilliards
namespace Sat7DiscChart

open Dynamics Moduli Thm18 Cor59Alg MixedCase Cover Cover.FlatBundle StageChartsV2 StratumDisc2
  StratumCharts ChartRestStage Sat6Charts

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)}

section Choice

variable {G : Cover (g := g) (κ := κ) μ} {Wf : G.Cmp → Submodule ℝ (Fin (G.V.dV - 1) → ℝ)}
  {p : ℕ}

/-- **The choices behind the chart record of the discrete builder** (D/C): the constant `B` of the
matching integers (8.4), the codes of the plaque data (`ChartRestStage.CodeIn`), the first visit
allowed ("losing the visits `j < j₀`, `o(1)` in the average", tex 4066–4070), and the timed set
`Rm` of margins and operator bounds with its share `ε`.  The only statement in it is `hRm_lt`: the
loss of `Rm` is `< ε` at every visit ("losing arbitrarily little mass", tex 3678–3679; Convention
8.1 has the averaged form); for sets `{F ≤ ℓ}` of an earlier point it follows from the uniform
moment bounds (`DiscreteBuilder.exists_compact_visit_loss`), and for `Rm = univ` it says `0 < ε`.
-/
structure ChartChoice (P : PlaqueAtlas G Wf p) (ρ : Measure (unitAreaLocus A)) where
  Bst : ℝ
  C : CodeIn P
  j₀ : ℕ
  Rm : Set ((ℕ × P.𝒜) × (Fin p → ℝ))
  hRm : MeasurableSet Rm
  ε : ℝ≥0∞
  hRm_lt : ∀ j, ρ (PlaqueAtlasT.earlyPt P j ⁻¹' Rmᶜ) < ε

/-- **What is known of the chart record supplied to the builder**: the pinned norm `qn` of `q_j`,
its level `Cq` and share `η`, the first visit `j₀`, the loss `2 ε` and the retained set. -/
def ChartChoice.IsRec {P : PlaqueAtlas G Wf p} {ρ : Measure (unitAreaLocus A)} [IsFiniteMeasure ρ]
    {W : ℕ → unitAreaLocus A → ℝ} (Ch : ChartChoice P ρ) (qn : ℕ → unitAreaLocus A → ℝ) (Cq : ℝ)
    (η : ℝ≥0∞) (CI : ChartRestIn P ρ W Ch.Bst Ch.C) : Prop :=
  ∃ K₀ : Set (P.𝒜 × (Fin p → ℝ)), IsCompact K₀ ∧ CI.qn = qn ∧ CI.Cq = Cq ∧ CI.j₀ = Ch.j₀ ∧
    CI.ηq = η ∧ CI.εG = 2 * Ch.ε ∧ CI.Rg = PlaqueAtlasT.untime P ⁻¹' K₀ ∩ Ch.Rm ∩ geOne P qn

end Choice

variable {𝔐 : SurfaceModel g κ A} (I : StratumInputs 𝔐 μ) (FI : FlatInputs I.G)

/-- **The chart record exists for every choice** (`Sat6Charts.exists_chartRestIn_qnPin`): the
hypotheses are those of Theorem 1.10, the canonical flag, `hmb`, the closed charts of the atlas, a
measurable depth and the level `C_q` of the order of choices of the top theorem. -/
theorem exists_isRec (hg : 2 ≤ g) (hκ : ∀ i, 1 ≤ κ i) [𝔐.CoverFacts]
    (x₀ : unitAreaLocus A) (hμ : IsAffineInvariantMeasure (abelianPeriodDim g m) A μ)
    (hsupp : μ.support = closure (MulAction.orbit SL(2, ℝ) x₀)) (hmb : MultBranchInLoci 𝔐 x₀ I.G)
    (ν : Measure (unitAreaLocus A)) [IsProbabilityMeasure ν]
    (hνM : ν (closure (MulAction.orbit SL(2, ℝ) x₀))ᶜ = 0)
    (hνC : ∀ᵐ x ∂ν, ∀ q : I.G.Mt, I.G.pr q = x → I.G.comp q ∈ I.G.completeC)
    (hU : ∀ s : ℝ, ν.map (fun y => SL2.uSL s • y) = ν)
    (hheight : ∀ N ∈ 𝔐.excludedLoci x₀, ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ j : ℕ,
      ∫⁻ y, 𝔐.height hg hκ N y ∂(ν.map fun y => SL2.aSL (-(j : ℝ)) • y) ≤ C)
    (Fl : ∀ k, k ≤ I.G.V.N - 2 → FlatBundle FI 0 → bSub FI k) (hFl : I.IsCanonFlag FI ν Fl)
    {r : ℕ} (hr1 : r + 1 ≤ I.G.V.N - 2)
    (lab : unitAreaLocus A → Measure (unitAreaLocus A)) (S : Set (Measure (unitAreaLocus A)))
    [h0 : Fact (ν (lab ⁻¹' S) ≠ 0)]
    {Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)} {p : ℕ} (P : PlaqueAtlas I.G Wf p)
    (hPP : DiscreteBuilder.PlaqueProper P) {W : ℕ → unitAreaLocus A → ℝ}
    (hW : ∀ i, Measurable (W i)) {η : ℝ≥0∞} (Cq : ℝ)
    (hCq : ∀ j, stageMeas ν lab S {ω | Cq < I.qnPin FI Fl hr1 j ω} ≤ η)
    (Ch : ChartChoice P (stageMeas ν lab S)) :
    ∃ CI : ChartRestIn P (stageMeas ν lab S) W Ch.Bst Ch.C,
      Ch.IsRec (I.qnPin FI Fl hr1) Cq η CI := by
  obtain ⟨R, K₀, hK, h1, h2, h3, h4, h5, h6⟩ := exists_chartRestIn_qnPin I FI hg hκ x₀ hμ hsupp hmb
    ν hνM hνC hU hheight Fl hFl hr1 lab S P hPP hW Cq hCq Ch.Rm Ch.hRm
    (fun j => (Ch.hRm_lt j).le) Ch.j₀ ((zero_le).trans_lt (Ch.hRm_lt 0)) Ch.Bst Ch.C
  exact ⟨R, K₀, hK, h1, h2, h3, h4, h5.trans (two_mul _).symm, h6⟩

end Sat7DiscChart
end RationalBilliards
