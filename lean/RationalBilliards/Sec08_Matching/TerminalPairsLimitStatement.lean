/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec08_Matching.PatchesWithPartner
import RationalBilliards.Sec08_Matching.TerminalPairsLimitStatements
import RationalBilliards.Sec08_Matching.PlaqueAtlasCanonical

/-!
# The limiting position of the terminal pairs: statement

`CloseStepPos`, `CloseStepNeg`: the retained pairs of the constructed patches of a discrete stage
are on average close to the limiting position (tex 3404–3438, with the second sentence of Lemma
8.3), in the setting of Theorem 1.10. Proved in `Sec08_Matching/TerminalPairsLimitPositive.lean` and
`Sec08_Matching/TerminalPairsLimitNegative.lean`.
-/

open MeasureTheory Filter Topology Set Matrix
open scoped ENNReal NNReal MatrixGroups BoundedContinuousFunction

namespace RationalBilliards
namespace Thm18

open Dynamics Moduli Centered LabelMeas Units2 SectionToBox StratumDisc2 DiscreteAssembly
open StratumCharts PlaqueLabel StratumInputs Top10 StratumRel RelDirections StageRelV6 StageRelV7
open Module

section Top

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A]

variable {𝔐 : SurfaceModel g κ A} {μ : Measure (unitAreaLocus A)}

/-- **the terminal pairs of the positive discrete stages are close to the limiting position** (tex
3404–3438), for the constructed patches (`Made`): `Sat17Disc.CloseAll` -/
def CloseStepPos (I : StratumInputs 𝔐 μ) (FI : FlatInputs I.G) (I7 : Sec7Inputs I.G)
    (GD : GeomData I) (ν : Measure (unitAreaLocus A)) [IsProbabilityMeasure ν]
    (hU : ∀ s : ℝ, ν.map (fun y => SL2.uSL s • y) = ν) (Kc : ℕ → Set (unitAreaLocus A)) : Prop :=
  ∀ (hνM' : ν (μ.support)ᶜ = 0)
      (hνC : ∀ᵐ x ∂ν, ∀ q : I.G.Mt, I.G.pr q = x → I.G.comp q ∈ I.G.completeC),
      ∀ (δy cy : {c : ℝ // 0 < c}) (Cy₀ : ℝ≥0) (hY : Sat14Disc.YTail I ν δy cy Cy₀),
      ∀ lab (hlab : IsLabelling ν lab)
        (_ : ∀ j : ℕ, IsLabelling (ν.map fun y => SL2.aSL (-(j : ℝ)) • y) lab) Fl,
        ∀ hFl : FlagE I FI ν Kc (Γm I) (Γp I) Fl, ∀ s,
      ∀ ℓ (hℓ : ℓ < (I.G.V.N - 2) / 2),
      ∀ (S : Set (Measure (unitAreaLocus A))) (hSm : MeasurableSet S),
      S ⊆ {η | (I.ExS s η ∧ I.SecAt (I.gWpos FI Fl (I.Gd57 FI Kc (Γm I) (Γp I) Fl) ℓ η) η) ∧
        I.CaseAt (I.DiscC (((Sat13Disc.DlPos I7 GD FI Fl hFl.1.1 ν lab s ℓ).D η).zetaU η)) η} →
      ∀ (_ : Fact (ν (lab ⁻¹' S) ≠ 0)),
      ∀ (At : GeomAtlas.AtlasData I.G lab (Sat8Rel.stgPlane I7 GD FI Fl ν lab s ℓ)
          (1 + s + ℓ))
        (_ : Sat17Disc.StagePl FI Fl ℓ Sat17Disc.vPos At (fun _ => ⊤) ν S)
        (Kr : Set ((ℕ × (Sat10Inc.atl At fun _ => ⊤).𝒜) ×
          (Fin (1 + s + ℓ) → ℝ))),
        MeasurableSet Kr → Sat11Com.RetReg (Sat10Inc.atl At fun _ => ⊤) Kr →
      ∀ (pG : GeomAtlas.Code I.G → ℕ) (𝒢 : Set (ℕ × (Sat10Inc.atl At fun _ => ⊤).𝒜)),
          Sat15Disc.IsUsed I (Sat10Inc.atl At fun _ => ⊤)
            (ChartRestStage.lblR_of_atlas At.toLabelAtlasL) 𝒢 →
      ∀ DL : Sat8Depth.FlagLabelIn I FI (Fl (I.rkP ℓ) (Nat.le_of_succ_le (I.rkP_succ_le hℓ)))
          (Fl ((I.rkP ℓ) + 1) (I.rkP_succ_le hℓ)) (Sat10Inc.atl At fun _ => ⊤) Kr,
      ∀ hDH : ∀ᵐ ω ∂ν, lab ω ∈ S → ∀ j, ω ∈ DL.H j,
      ∀ (Cst : Set (unitAreaLocus A) → ℝ≥0) (hCst : ∀ C₀, IsCompact C₀ →
          Sat14Disc.NormBd DL C₀ (Cst C₀)),
      ∀ (W : ℕ → unitAreaLocus A → ℝ) (hWD : (DL.depth hFl.1).IsDepth W) (Rb : ℝ)
        (K : DiscreteConstants) (hd : K.d = I.G.V.dV) (γ εI CrB : ℝ) (h : ℕ)
        (c₀ cr₀ δG : ℝ) (hc₀ : 0 < c₀) (hcr₀ : 0 < cr₀) (hδG : 0 < δG)
        (Sc : Sat15Disc.StdChoice (P := Sat10Inc.atl At fun _ => ⊤) hd
            (Sat13Disc.qB (I.G.V.r - s))
              (ChartRestStage.measurable_lblR_of_atlas At.toLabelAtlasL) (stageMeas ν lab S) pG 𝒢
              Rb hc₀ hcr₀ hδG) (Cq : ℝ) (η₀ : ℝ≥0∞)
        (CI : ChartRestStage.ChartRestIn (Sat10Inc.atl At fun _ => ⊤) (stageMeas ν lab S) W
              Sc.Bst Sc.code), 0 < γ → 0 < εI →
            Sc.toChoice.IsRec (I.qnPin FI Fl (I.rkP_succ_le hℓ)) Cq η₀ CI →
      ∀ hlblS : ∀ᵐ ω ∂ν, ∀ j, StageChartsV2.PlaqueAtlasT.earlyPt (Sat10Inc.atl At fun _ => ⊤) j ω ∈
              StageChartsV2.PlaqueAtlasT.hitReg (Sat10Inc.atl At fun _ => ⊤) j →
            Sc.code.lblR (StageChartsV2.PlaqueAtlasT.earlyPt (Sat10Inc.atl At fun _ => ⊤) j ω).1 =
              lab ω,
      ∀ Gs : {s : Set (unitAreaLocus A) // MeasurableSet s},
          (∀ ω ∈ Gs.1, lab ω ∈ S ∧ ω ∈ I.G.good ∧
            ω ∈ Sat13Disc.StageReads I (Sat10Inc.atl At fun _ => ⊤) lab (ℓ ≠ 0) s ∧
            ω ∈ Sat15Disc.VisOK I (Sat10Inc.atl At fun _ => ⊤)
              (ChartRestStage.lblR_of_atlas At.toLabelAtlasL) lab 𝒢 ∧ ∀ j, ω ∈ DL.H j) →
      ∀ hGs : ∀ᵐ ω ∂(stageMeas ν lab S), ω ∈ Gs.1,
      ∀ hfacts : ∀ᵐ ζ ∂ν, lab ζ ∈ S → ∀ j : ℕ, Sat10Inc.LabFacts I lab
            (Sat8Rel.stgPlane I7 GD FI Fl ν lab s ℓ)
            (1 + s + ℓ)
            (Sat10Inc.bwd j (lab ζ)),
      ∀ hHs : ∀ n, Sat14Com.HsecAll (Sat14Disc.sub At n) (fun _ => ⊤) ν S (DL.depth hFl.1).L
            δy.1,
      ∀ (hp : 1 ≤ (1 + s + ℓ))
        (Q : Sat14Disc.StagePatches At (fun _ => ⊤) ν hνM' hνC S CI Kr hWD.flat hp δy cy Gs),
        Sat16Disc.Made FI Fl (I.rkP_succ_le hℓ) pG 𝒢 Q →
        Sat17Disc.CloseAll GD (Sat10Inc.atl At fun _ => ⊤) ν hνM' hνC lab S
          (Sat13Disc.DlPos I7 GD FI Fl hFl.1.1 ν lab s ℓ) Kr CI I7
          hWD.flat (DL.depth hFl.1).hlbl DL (Sat13Disc.measurable_PfPos I7 GD FI Fl hFl.1.1 ν ℓ)
          (Sat14Disc.fam Q I7 (labelData_of_isLabelling ν hU lab hlab) hSm hlblS hfacts hY
              (fun j x h1 h2 => (hCst Q.Cb Q.hCb j x h1 h2).1) hHs hDH hGs
              (DL.depth hFl.1).hlbl) Gs

/-- **the terminal pairs of the negative discrete stages are close to the limiting position** (tex
3404–3438), for the constructed patches (`Made`): `Sat17Disc.CloseAll` -/
def CloseStepNeg (I : StratumInputs 𝔐 μ) (FI : FlatInputs I.G) (I7 : Sec7Inputs I.G)
    (GD : GeomData I) (ν : Measure (unitAreaLocus A)) [IsProbabilityMeasure ν]
    (hU : ∀ s : ℝ, ν.map (fun y => SL2.uSL s • y) = ν) (Kc : ℕ → Set (unitAreaLocus A)) : Prop :=
  ∀ (hνM' : ν (μ.support)ᶜ = 0)
      (hνC : ∀ᵐ x ∂ν, ∀ q : I.G.Mt, I.G.pr q = x → I.G.comp q ∈ I.G.completeC),
      ∀ (δy cy : {c : ℝ // 0 < c}) (Cy₀ : ℝ≥0) (hY : Sat14Disc.YTail I ν δy cy Cy₀),
      ∀ lab (hlab : IsLabelling ν lab)
        (_ : ∀ j : ℕ, IsLabelling (ν.map fun y => SL2.aSL (-(j : ℝ)) • y) lab) Fl,
        ∀ hFl : FlagE I FI ν Kc (Γm I) (Γp I) Fl, ∀ k (hk1 : 1 ≤ k)
      (hkn : k ≤ (I.G.V.N - 2) / 2),
      ∀ (S : Set (Measure (unitAreaLocus A))) (hSm : MeasurableSet S),
      S ⊆ {η | ((BackwardMoments.IsExceptional id μ η ∧
        I.SecAt (I.gWneg FI Fl (I.Gd57 FI Kc (Γm I) (Γp I) Fl) k η) η) ∧
        Module.finrank ℝ (I.relStab η) = I.G.V.r) ∧
        I.CaseAt (I.DiscC (((Sat13Disc.DlNeg I7 GD FI Fl hFl.1.1 k).D η).zetaU η)) η} →
      ∀ (_ : Fact (ν (lab ⁻¹' S) ≠ 0)),
      ∀ (At : GeomAtlas.AtlasData I.G lab (Sat17Disc.stgPlaneN I7 GD FI Fl ν k
          (2 * ((I.G.V.N - 2) / 2) + 1 - k + I.G.V.r))
          (2 * ((I.G.V.N - 2) / 2) + 1 - k + I.G.V.r))
        (_ : Sat17Disc.StagePl FI Fl k Sat17Disc.vNeg At (fun _ => ⊤) ν S)
        (Kr : Set ((ℕ × (Sat10Inc.atl At fun _ => ⊤).𝒜) ×
          (Fin (2 * ((I.G.V.N - 2) / 2) + 1 - k + I.G.V.r) → ℝ))),
        MeasurableSet Kr → Sat11Com.RetReg (Sat10Inc.atl At fun _ => ⊤) Kr →
      ∀ (pG : GeomAtlas.Code I.G → ℕ) (𝒢 : Set (ℕ × (Sat10Inc.atl At fun _ => ⊤).𝒜)),
          Sat15Disc.IsUsed I (Sat10Inc.atl At fun _ => ⊤)
            (ChartRestStage.lblR_of_atlas At.toLabelAtlasL) 𝒢 →
      ∀ DL : Sat8Depth.FlagLabelIn I FI (Fl (I.rknP k) (Nat.le_of_succ_le (I.rknP_succ_le hk1 hkn)))
          (Fl ((I.rknP k) + 1) (I.rknP_succ_le hk1 hkn)) (Sat10Inc.atl At fun _ => ⊤) Kr,
      ∀ hDH : ∀ᵐ ω ∂ν, lab ω ∈ S → ∀ j, ω ∈ DL.H j,
      ∀ (Cst : Set (unitAreaLocus A) → ℝ≥0) (hCst : ∀ C₀, IsCompact C₀ →
          Sat14Disc.NormBd DL C₀ (Cst C₀)),
      ∀ (W : ℕ → unitAreaLocus A → ℝ) (hWD : (DL.depth hFl.1).IsDepth W) (Rb : ℝ)
        (K : DiscreteConstants) (hd : K.d = I.G.V.dV) (γ εI CrB : ℝ) (h : ℕ)
        (c₀ cr₀ δG : ℝ) (hc₀ : 0 < c₀) (hcr₀ : 0 < cr₀) (hδG : 0 < δG)
        (Sc : Sat15Disc.StdChoice (P := Sat10Inc.atl At fun _ => ⊤) hd
            (Sat13Disc.qB 0)
              (ChartRestStage.measurable_lblR_of_atlas At.toLabelAtlasL) (stageMeas ν lab S) pG 𝒢
              Rb hc₀ hcr₀ hδG) (Cq : ℝ) (η₀ : ℝ≥0∞)
        (CI : ChartRestStage.ChartRestIn (Sat10Inc.atl At fun _ => ⊤) (stageMeas ν lab S) W
              Sc.Bst Sc.code), 0 < γ → 0 < εI →
            Sc.toChoice.IsRec (I.qnPin FI Fl (I.rknP_succ_le hk1 hkn)) Cq η₀ CI →
      ∀ hlblS : ∀ᵐ ω ∂ν, ∀ j, StageChartsV2.PlaqueAtlasT.earlyPt (Sat10Inc.atl At fun _ => ⊤) j ω ∈
              StageChartsV2.PlaqueAtlasT.hitReg (Sat10Inc.atl At fun _ => ⊤) j →
            Sc.code.lblR (StageChartsV2.PlaqueAtlasT.earlyPt (Sat10Inc.atl At fun _ => ⊤) j ω).1 =
              lab ω,
      ∀ Gs : {s : Set (unitAreaLocus A) // MeasurableSet s},
          (∀ ω ∈ Gs.1, lab ω ∈ S ∧ ω ∈ I.G.good ∧
            ω ∈ Sat13Disc.StageReads I (Sat10Inc.atl At fun _ => ⊤) lab True I.G.V.r ∧
            ω ∈ Sat15Disc.VisOK I (Sat10Inc.atl At fun _ => ⊤)
              (ChartRestStage.lblR_of_atlas At.toLabelAtlasL) lab 𝒢 ∧ ∀ j, ω ∈ DL.H j) →
      ∀ hGs : ∀ᵐ ω ∂(stageMeas ν lab S), ω ∈ Gs.1,
      ∀ hfacts : ∀ᵐ ζ ∂ν, lab ζ ∈ S → ∀ j : ℕ, Sat10Inc.LabFacts I lab
            (Sat17Disc.stgPlaneN I7 GD FI Fl ν k
          (2 * ((I.G.V.N - 2) / 2) + 1 - k + I.G.V.r))
            (2 * ((I.G.V.N - 2) / 2) + 1 - k + I.G.V.r)
            (Sat10Inc.bwd j (lab ζ)),
      ∀ hHs : ∀ n, Sat14Com.HsecAll (Sat14Disc.sub At n) (fun _ => ⊤) ν S (DL.depth hFl.1).L
            δy.1,
      ∀ (hp : 1 ≤ (2 * ((I.G.V.N - 2) / 2) + 1 - k + I.G.V.r))
        (Q : Sat14Disc.StagePatches At (fun _ => ⊤) ν hνM' hνC S CI Kr hWD.flat hp δy cy Gs),
        Sat16Disc.Made FI Fl (I.rknP_succ_le hk1 hkn) pG 𝒢 Q →
        Sat17Disc.CloseAll GD (Sat10Inc.atl At fun _ => ⊤) ν hνM' hνC lab S
          (Sat13Disc.DlNeg I7 GD FI Fl hFl.1.1 k) Kr CI I7
          hWD.flat (DL.depth hFl.1).hlbl DL (Sat13Disc.measurable_PfNeg I7 GD FI Fl hFl.1.1 ν k)
          (Sat14Disc.fam Q I7 (labelData_of_isLabelling ν hU lab hlab) hSm hlblS hfacts hY
              (fun j x h1 h2 => (hCst Q.Cb Q.hCb j x h1 h2).1) hHs hDH hGs
              (DL.depth hFl.1).hlbl) Gs

end Top

end Thm18
end RationalBilliards
