/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec11_Relative.TerminalChoice

/-!
# The terminal cutoff exists at any loss

Paper, tex 2010–2011 ("fixed terminal cutoff"), 4745–4749.

At almost every source the point lies in the set `TmB` at which the flat choice is made (`ae_tmB`),
and the mass outside `TmC C` is as small as wanted for large `C` (`exists_cutoff`). Imported by
nothing.
-/

open MeasureTheory Set Filter Matrix ProbabilityTheory
open scoped ENNReal NNReal MatrixGroups Topology

namespace RationalBilliards
namespace Sat14Rel

open Dynamics Moduli Thm18 StratumCharts StratumDisc StratumDisc2 StratumInputs

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)} {𝔐 : SurfaceModel g κ A}
  {I : StratumInputs 𝔐 μ} (FI : FlatInputs I.G)
  {Fl : ∀ k, k ≤ I.G.V.N - 2 → Cover.FlatBundle FI 0 → Cover.FlatBundle.bSub FI k}
  (ν : Measure (unitAreaLocus A)) [IsProbabilityMeasure ν]

/-- **almost every source is a point at which the flat terminal choice is made** -/
theorem ae_tmB (hg : 2 ≤ g) (hκ : ∀ i, 1 ≤ κ i) (x₀ : unitAreaLocus A)
    [𝔐.CoverFacts] (hFl : I.IsCanonFlag FI ν Fl)
    (Kc : ℕ → Set (unitAreaLocus A)) (Γm Γp : ℕ → ℝ) (hRd : FlagFlow.DiagCharts I FI Fl Kc Γm Γp)
    (hgap : ∀ i ≤ (I.G.V.N - 2) / 2, Γm i + Γp i < 2 * (I.Λ i + 1))
    (hRν : ∀ᵐ x ∂ν, I.RdGood FI Fl (I.Gd57 FI Kc Γm Γp Fl) x) (hνg : ∀ᵐ x ∂ν, x ∈ I.G.good)
    (hνC : ∀ᵐ x ∂ν, ∀ q : I.G.Mt, I.G.pr q = x → I.G.comp q ∈ I.G.completeC) :
    ∀ᵐ Y ∂ν, Y ∈ TmB (I.canonFrames FI Fl ((I.G.V.N - 2) / 2))
      (Sat11Rel.plane57 hRd hgap (le_refl ((I.G.V.N - 2) / 2))) := by
  filter_upwards [Sat11Rel.ae_mem_reg57 hνg hRν, hνg, hνC, I.ae_baseGood hg hκ x₀ FI ν hνg Fl hFl]
    with Y h1 h2 h3 h4
  obtain ⟨h5, h6, h7⟩ := RelPrefix58.frame_props I FI Fl h4
  exact ⟨h1, h2, h3 _ (I.G.pr_sec _ h2.2), h5, h6, h7⟩

/-- **The terminal cutoff at any loss** (tex 4745–4749): for large `C` the sources of the stage
outside the retained terminal points have mass at most `ε` -/
theorem exists_cutoff (hg : 2 ≤ g) (hκ : ∀ i, 1 ≤ κ i) (x₀ : unitAreaLocus A)
    [𝔐.CoverFacts] (hFl : I.IsCanonFlag FI ν Fl)
    (Kc : ℕ → Set (unitAreaLocus A)) (Γm Γp : ℕ → ℝ) (hRd : FlagFlow.DiagCharts I FI Fl Kc Γm Γp)
    (hgap : ∀ i ≤ (I.G.V.N - 2) / 2, Γm i + Γp i < 2 * (I.Λ i + 1))
    (hRν : ∀ᵐ x ∂ν, I.RdGood FI Fl (I.Gd57 FI Kc Γm Γp Fl) x) (hνg : ∀ᵐ x ∂ν, x ∈ I.G.good)
    (hνC : ∀ᵐ x ∂ν, ∀ q : I.G.Mt, I.G.pr q = x → I.G.comp q ∈ I.G.completeC)
    (lab : unitAreaLocus A → Measure (unitAreaLocus A)) (S : Set (Measure (unitAreaLocus A)))
    [Fact (ν (lab ⁻¹' S) ≠ 0)] {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ C : ℝ, 0 ≤ C ∧ stageMeas ν lab S (TmC (I.canonFrames FI Fl ((I.G.V.N - 2) / 2))
      (Sat11Rel.plane57 hRd hgap (le_refl ((I.G.V.N - 2) / 2))) C)ᶜ ≤ ε :=
  exists_term_loss _ (ae_stageMeas_of_ae ν (ae_tmB FI ν hg hκ x₀ hFl Kc Γm Γp hRd hgap hRν hνg
      hνC)) hε

end Sat14Rel
end RationalBilliards
