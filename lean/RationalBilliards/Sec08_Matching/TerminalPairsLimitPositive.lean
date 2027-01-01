/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec08_Matching.RetainedPairsClosePositive
import RationalBilliards.Sec08_Matching.TerminalPairsLimitStatement

/-!
# The limiting position of the terminal pairs of the positive discrete stages

`closeStepPos`: the retained pairs of the patches of a positive discrete stage are on average close
to the limiting position, in the setting of Theorem 1.10 (tex 3404–3438, with the second sentence of
Lemma 8.3).
-/

open MeasureTheory Filter Topology Set Matrix
open scoped ENNReal NNReal MatrixGroups

namespace RationalBilliards
namespace Sat17Com

open Dynamics Moduli Centered LabelMeas Units2 SectionToBox StratumDisc2 DiscreteAssembly
open StratumCharts PlaqueLabel Thm18 Thm18.StratumInputs Thm18.Top10 StratumRel RelDirections
open StageRelV6 StageRelV7

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)} {𝔐 : SurfaceModel g κ A}

/-- **the terminal pairs of the positive discrete stages are close to the limiting position**
(tex 3404–3438), in the setting of Theorem 1.10 -/
theorem closeStepPos [𝔐.CoverFacts] (hg : 2 ≤ g)
    (hκ : ∀ i, 1 ≤ κ i) (x₀ : unitAreaLocus A)
    (hμ : IsAffineInvariantMeasure (abelianPeriodDim g m) A μ)
    (herg : ErgodicSMul SL(2, ℝ) (unitAreaLocus A) μ)
    (hsupp : μ.support = closure (MulAction.orbit SL(2, ℝ) x₀))
    (hdich : BackwardMoments.SupportDichotomy g κ A 𝔐 x₀)
    (huniq : BackwardMoments.AffineUnique g κ A x₀ μ)
    (hlen : ∀ x : unitAreaLocus A, ∀ r ∈ Icc (0 : ℝ) 1,
      Real.exp (-1) * 𝔐.sys (x : X) ≤ 𝔐.sys ((SL2.aSL (-r) • x : unitAreaLocus A) : X))
    (I : StratumInputs 𝔐 μ) (FI : FlatInputs I.G)
    (O : ∀ b, 2 * b ≤ I.G.V.N - 2 → OseledetsInput I b)
    (hrow : ∀ q : I.G.Mt, I.G.harmQ q (I.G.dev q).2 ≤ 1)
    (I7 : Sec7Inputs I.G) (GD : GeomData I)
    (ν : Measure (unitAreaLocus A)) [IsProbabilityMeasure ν]
    (hU : ∀ s : ℝ, ν.map (fun y => SL2.uSL s • y) = ν)
    (hsys : ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ j : ℕ,
      ∫⁻ y, 𝔐.sysInv (3 / 2) y ∂(ν.map fun y => SL2.aSL (-(j : ℝ)) • y) ≤ C)
    (hheight : ∀ N ∈ 𝔐.excludedLoci x₀, ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ j : ℕ,
      ∫⁻ y, 𝔐.height hg hκ N y ∂(ν.map fun y => SL2.aSL (-(j : ℝ)) • y) ≤ C)
    (hgood : ∀ᵐ x ∂ν, x ∈ I.G.good) (Kc : ℕ → Set (unitAreaLocus A))
    (hDiag : ∀ Fl, FlagE I FI ν Kc (Γm I) (Γp I) Fl →
      FlagFlow.DiagCharts I FI Fl Kc (Γm I) (Γp I)) :
    CloseStepPos I FI I7 GD ν hU Kc := by
  intro hνM hνC δy cy Cy₀ hY lab hlab _ Fl hFl s ℓ hℓ S hSm hSS hF At hPl Kr hKrm hKrR pG 𝒢 hUs DL
    hDH Cst hCst W hWD Rb K hd γ εI CrB h c₀ cr₀ δG hc₀ hcr₀ hδG Sc Cq η₀ CI hγ hεI hCI hlblS Gs
        hGs1
    hGs hfacts hHs hp Q hMd
  have : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
  obtain ⟨δ', hδ1, hY'⟩ := hY.exists_le_one
  obtain ⟨Rl, Pln, L, Vt, Cq', CW, δyr, ρ, Rb', Z, hP, hG, hρ, hρ₁, hs, hW, hRs, hH, hw, hBs, hr⟩ :=
    hMd
  obtain ⟨hLc, -, hQ, hLift, hRow⟩ := hr
  exact closeAll_pos hg hκ x₀ hμ herg hsupp hdich huniq hlen I FI O hrow I7 GD ν hU hsys hheight
    hgood hνM hνC hY' hδ1 hlab (hDiag Fl hFl) (gap_Γ I) hFl hℓ hSm
    (fun η hη => (hSS hη).1.1.2) At (fun _ => ⊤) hPl.frame hKrm DL hWD hp Z hP hG hρ hρ₁ hs hW hRs
        hH hw hBs
    hLc hLift hRow Q hQ (labelData_of_isLabelling ν hU lab hlab) hlblS hfacts hY
    (fun j x h1 h2 => (hCst Q.Cb Q.hCb j x h1 h2).1) hHs hDH hGs

end Sat17Com
end RationalBilliards
