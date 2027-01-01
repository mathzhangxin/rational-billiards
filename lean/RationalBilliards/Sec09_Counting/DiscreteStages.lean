/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec08_Matching.DiscreteConstants
import RationalBilliards.Sec08_Matching.PatchDepthPlanes
import RationalBilliards.Sec08_Matching.PlaqueAtlasFacts
import RationalBilliards.Sec08_Matching.TerminalPairsLimitStatement

/-!
# The discrete stages of Theorem 1.10 from the terminal pairs

The discrete stages of Proposition 9.8 exist for all large `h`, positive (`hgeom_of_terms`) and
negative (`hgeomn_of_terms`), when the retained pairs of the patches are on average close to the
limiting position (tex 3404–3438 with the second sentence of Lemma 8.3); this is proved in
`Sec08_Matching/TerminalPairsLimitPositive.lean` and
`Sec08_Matching/TerminalPairsLimitNegative.lean`.
-/

open MeasureTheory Filter Topology Set Matrix
open scoped ENNReal NNReal MatrixGroups BoundedContinuousFunction

namespace RationalBilliards
namespace Thm18

open Dynamics Moduli Centered LabelMeas Units2 SectionToBox StratumDisc2 DiscreteAssembly
open StratumCharts PlaqueLabel StratumInputs Top10 StratumRel RelDirections StageRelV6 StageRelV7
open Module CanonData GeomCoords CaseParam

section Top

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A]

private lemma loss3 {Ω Y : Type*} [MeasurableSpace Ω] (ρ : Measure Ω) (f : Ω → Y)
    (R₁ R₂ R₃ : Set Y) :
    ρ (f ⁻¹' (R₁ ∩ R₂ ∩ R₃)ᶜ) ≤ ρ (f ⁻¹' R₁ᶜ) + ρ (f ⁻¹' R₂ᶜ) + ρ (f ⁻¹' R₃ᶜ) := by
  rw [compl_inter, compl_inter, preimage_union, preimage_union]
  exact (measure_union_le _ _).trans (add_le_add (measure_union_le _ _) le_rfl)

private lemma exists_third {a : ℝ≥0∞} (ha : 0 < a) : ∃ ε : ℝ≥0∞, 0 < ε ∧ ε + ε + ε < a := by
  obtain ⟨y, hy0, hy⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 ha
  have h0 : (0 : ℝ≥0) < y := by exact_mod_cast hy0
  refine ⟨(y / 3 : ℝ≥0), by exact_mod_cast (by positivity : 0 < y / 3), lt_of_le_of_lt ?_ hy⟩
  rw [← ENNReal.coe_add, ← ENNReal.coe_add]
  exact_mod_cast (by rw [← NNReal.coe_le_coe]; push_cast; linarith : y / 3 + y / 3 + y / 3 ≤ y)

variable {𝔐 : SurfaceModel g κ A} {μ : Measure (unitAreaLocus A)}

/-- **The input of `hgeom_of_terms`** (positive discrete stages, Proposition 9.8); a theorem in the
setting of Theorem 1.10 (`Sat17Com.closeStepPos`) -/
structure DiscInPos (I : StratumInputs 𝔐 μ) (FI : FlatInputs I.G) (I7 : Sec7Inputs I.G)
    (GD : GeomData I) (ν : Measure (unitAreaLocus A)) [IsProbabilityMeasure ν]
    (hU : ∀ s : ℝ, ν.map (fun y => SL2.uSL s • y) = ν) (Kc : ℕ → Set (unitAreaLocus A)) :
    Prop where
  /-- The terminal pairs are close to the limiting position on average (tex 3404–3438) -/
  terms : CloseStepPos I FI I7 GD ν hU Kc

set_option maxHeartbeats 3200000 in
/-- **The clause `hgeom` of Theorem 1.10 from the terminal pairs** (tex 2937–4070). Hypotheses: the
setting of Theorem 1.10 and the closeness of the terminal pairs (`H98`, tex 3404–3438; proved in
`Sec08_Matching/TerminalPairsLimitPositive.lean`); every other choice and record of the clause is
constructed. -/
theorem hgeom_of_terms [𝔐.CoverFacts] (hg : 2 ≤ g) (hκ : ∀ i, 1 ≤ κ i) (x₀ : unitAreaLocus A)
    (hμ : IsAffineInvariantMeasure (abelianPeriodDim g m) A μ)
    (herg : ErgodicSMul SL(2, ℝ) (unitAreaLocus A) μ)
    (hsupp : μ.support = closure (MulAction.orbit SL(2, ℝ) x₀))
    (hdich : BackwardMoments.SupportDichotomy g κ A 𝔐 x₀)
    (huniq : BackwardMoments.AffineUnique g κ A x₀ μ)
    (hlen : ∀ x : unitAreaLocus A, ∀ r ∈ Set.Icc (0 : ℝ) 1,
      Real.exp (-1) * 𝔐.sys (x : X) ≤ 𝔐.sys ((SL2.aSL (-r) • x : unitAreaLocus A) : X))
    (I : StratumInputs 𝔐 μ) (FI : FlatInputs I.G)
    (O : ∀ b, 2 * b ≤ I.G.V.N - 2 → OseledetsInput I b)
    (hrow : ∀ q : I.G.Mt, I.G.harmQ q (I.G.dev q).2 ≤ 1)
    (I7 : Sec7Inputs I.G) (GD : GeomData I) (hιs : Sat11Mix.SecIso I.G)
    (hΦb : GeomAtlas.PhiLocBdd I.G) (hιb : Sat10Inc.SecIotaBdd I.G)
    (ν : Measure (unitAreaLocus A)) [IsProbabilityMeasure ν]
    (hU : ∀ s : ℝ, ν.map (fun y => SL2.uSL s • y) = ν)
    (hsys : ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ j : ℕ,
      ∫⁻ y, 𝔐.sysInv (3 / 2) y ∂(ν.map fun y => SL2.aSL (-(j : ℝ)) • y) ≤ C)
    (hheight : ∀ N ∈ 𝔐.excludedLoci x₀, ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ j : ℕ,
      ∫⁻ y, 𝔐.height hg hκ N y ∂(ν.map fun y => SL2.aSL (-(j : ℝ)) • y) ≤ C)
    (hgood : ∀ᵐ x ∂ν, x ∈ I.G.good) (hSecR : Sat15Com.SecRegAt I.G ν)
    (Kc : ℕ → Set (unitAreaLocus A))
    (hDiag : ∀ Fl, FlagE I FI ν Kc (Γm I) (Γp I) Fl → FlagFlow.DiagCharts I FI Fl Kc (Γm I) (Γp I))
    (hdeck : I.G.DeckPermutesComponents) (hmb : MultBranchInLoci 𝔐 x₀ I.G)
    -- a spare index of a component (D; tex 2889–2890: the value of the unused labels)
    (hspare : ∃ b₀ : I.G.Cmp, b₀ ∉ I.G.completeC)
    -- the terminal pairs (tex 3404–3438)
    (H98 : DiscInPos I FI I7 GD ν hU Kc) :
      ∃ Ech : ℕ → Set (unitAreaLocus A), ν (⋃ k, Ech k)ᶜ = 0 ∧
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
      ∀ (_ : Fact (ν (lab ⁻¹' S) ≠ 0)) (k : ℕ), stageMeas ν lab S (Ech k) ≠ 0 →
      ∀ γ > 0, ∃ (B : ℝ) (q : ℕ), ∀ bud > 0, ∃ η₀ : ℝ≥0∞, 0 < η₀ ∧ ∀ Cq : ℝ,
        (∀ j, stageMeas ν lab S {ω | Cq < I.qnPin FI Fl (I.rkP_succ_le hℓ) j ω} ≤ η₀) →
        ∃ At : GeomAtlas.AtlasData I.G lab (Sat8Rel.stgPlane I7 GD FI Fl ν lab s ℓ)
          (1 + s + ℓ),
        ∀ (Kr : Set ((ℕ × (Sat10Inc.atl At fun _ => ⊤).𝒜) × (Fin (1 + s + ℓ) → ℝ)))
          (hKr : MeasurableSet Kr), Sat11Com.RetReg (Sat10Inc.atl At fun _ => ⊤) Kr →
        ∀ (cG aG RG δG : ℝ) (pG : GeomAtlas.Code I.G → ℕ), 0 < aG →
        ∀ hδG : 0 < δG, Measurable pG →
          (Set.range pG).Finite →
        ∀ 𝒢 : Set (ℕ × (Sat10Inc.atl At fun _ => ⊤).𝒜),
          Sat15Disc.IsUsed I (Sat10Inc.atl At fun _ => ⊤)
            (ChartRestStage.lblR_of_atlas At.toLabelAtlasL) 𝒢 →
          (∀ᵐ ω ∂(stageMeas ν lab S), ω ∈ Sat15Disc.VisOK I (Sat10Inc.atl At fun _ => ⊤)
            (ChartRestStage.lblR_of_atlas At.toLabelAtlasL) lab 𝒢) →
        ∃ (Ct : Set (unitAreaLocus A)) (_ : IsCompact Ct) (_ : Ct ⊆ I.G.good), ∀ κi : ℝ → ℝ,
        ∃ tF : unitAreaLocus A → ℝ, Sat8Depth.TermNorm I FI
          (Fl (I.rkP ℓ) (Nat.le_of_succ_le (I.rkP_succ_le hℓ)))
          (Fl (I.rkP ℓ + 1) (I.rkP_succ_le hℓ)) tF ∧
        ∀ DL : Sat8Depth.FlagLabelIn I FI (Fl (I.rkP ℓ) (Nat.le_of_succ_le (I.rkP_succ_le hℓ)))
          (Fl (I.rkP ℓ + 1) (I.rkP_succ_le hℓ)) (Sat10Inc.atl At fun _ => ⊤) Kr,
        DL.tF = tF →
        ∀ hDH : ∀ᵐ ω ∂ν, lab ω ∈ S → ∀ j, ω ∈ DL.H j,
        ∀ (Cst : Set (unitAreaLocus A) → ℝ≥0) (hCst : ∀ C₀, IsCompact C₀ →
          Sat14Disc.NormBd DL C₀ (Cst C₀)),
        ∀ (Cen : Set (unitAreaLocus A) → ℝ≥0) (hCen : ∀ C₀, IsCompact C₀ →
          Sat14Disc.EndC DL C₀ (Cen C₀)),
        ∀ (W : ℕ → unitAreaLocus A → ℝ) (hWD : (DL.depth hFl.1).IsDepth W) (cW Rb : ℝ), 0 ≤ cW → 0 ≤
            Rb →
        ∃ εb εκ : ℝ≥0∞, 0 < εb ∧ 0 < εκ ∧ ∀ (CrB κ₂ : ℝ)
          (RLf : Set ((ℕ × (Sat10Inc.atl At fun _ => ⊤).𝒜) × (Fin _ → ℝ))), 1 ≤ κ₂ →
          MeasurableSet RLf → (∀ j, stageMeas ν lab S
            (StageChartsV2.PlaqueAtlasT.earlyPt (Sat10Inc.atl At fun _ => ⊤) j ⁻¹' RLfᶜ) ≤ εκ) →
        ∃ K : DiscreteConstants,
        K.m = discPackDim s ℓ ∧ K.B = B ∧ K.q = q ∧
        cG ≤ K.C ∧ K.a₀ * K.ρb ≤ aG ∧ RG ≤ K.C₀ * K.ρb ∧ ∃ (hd : K.d = I.G.V.dV)
          (εI : ℝ), 0 < εI ∧
          κi (Real.exp CrB) ≤ K.Cinc ∧ εI ≤ γ ∧ ∀ᶠ h : ℕ in atTop,
          ∃ (c₀ cr₀ Wl γL : ℝ) (εL : ℝ≥0∞) (hc₀ : 0 < c₀) (hcr₀ : 0 < cr₀), 0 < γL ∧ 0 < εL ∧
          ∀ (jL : ℕ) (RmL : Set ((ℕ × (Sat10Inc.atl At fun _ => ⊤).𝒜) × (Fin _ → ℝ))),
          Sat13Disc.LateSet (Sat10Inc.atl At fun _ => ⊤) (stageMeas ν lab S) Kr W h
            (Sat13Disc.qB (I.G.V.r - s)) c₀ cr₀ Wl εL jL RmL →
          (∀ j ω, jL ≤ j → StageChartsV2.PlaqueAtlasT.earlyPt (Sat10Inc.atl At fun _ => ⊤) j ω ∈
              StageChartsV2.PlaqueAtlasT.hitReg (Sat10Inc.atl At fun _ => ⊤) j →
            StageChartsV2.PlaqueAtlasT.earlyPt (Sat10Inc.atl At fun _ => ⊤) j ω ∈ RmL →
              Sat8Depth.GYSmall DL γL j ω) →
          ∃ Sc : Sat15Disc.StdChoice (P := Sat10Inc.atl At fun _ => ⊤) hd
            (Sat13Disc.qB (I.G.V.r - s))
              (ChartRestStage.measurable_lblR_of_atlas At.toLabelAtlasL) (stageMeas ν lab S) pG 𝒢
              Rb hc₀ hcr₀ hδG,
          Sc.Rm ⊆ RmL ∧ Sc.Rm ⊆ RLf ∧ jL ≤ Sc.j₀ ∧ Sc.Rm ⊆ Sat11Com.termSet _ Ct ∧
          ∀ CI : ChartRestStage.ChartRestIn (Sat10Inc.atl At fun _ => ⊤) (stageMeas ν lab S) W
              Sc.Bst Sc.code,
            Sc.toChoice.IsRec (I.qnPin FI Fl (I.rkP_succ_le hℓ)) Cq η₀ CI →
          ∀ hlblS : ∀ᵐ ω ∂ν, ∀ j, StageChartsV2.PlaqueAtlasT.earlyPt (Sat10Inc.atl At fun _ => ⊤) j
              ω ∈
              StageChartsV2.PlaqueAtlasT.hitReg (Sat10Inc.atl At fun _ => ⊤) j →
            Sc.code.lblR (StageChartsV2.PlaqueAtlasT.earlyPt (Sat10Inc.atl At fun _ => ⊤) j ω).1 =
              lab
                ω,
          ∀ Gs : {s : Set (unitAreaLocus A) // MeasurableSet s},
          (∀ ω ∈ Gs.1, lab ω ∈ S ∧ ω ∈ I.G.good ∧
            ω ∈ Sat13Disc.StageReads I (Sat10Inc.atl At fun _ => ⊤) lab (ℓ ≠ 0) s ∧
            ω ∈ Sat15Disc.VisOK I (Sat10Inc.atl At fun _ => ⊤)
              (ChartRestStage.lblR_of_atlas At.toLabelAtlasL) lab 𝒢 ∧ ∀ j, ω ∈ DL.H j) →
          ∀ hGs : ∀ᵐ ω ∂(stageMeas ν lab S), ω ∈ Gs.1,
          ∀ hfacts : ∀ᵐ ζ ∂ν, lab ζ ∈ S → ∀ j : ℕ, Sat10Inc.LabFacts I lab
            (Sat8Rel.stgPlane I7 GD FI Fl ν lab s ℓ) (1 + s + ℓ)
            (Sat10Inc.bwd j (lab ζ)),
          ∀ hHs : ∀ n, Sat14Com.HsecAll (Sat14Disc.sub At n) (fun _ => ⊤) ν S (DL.depth hFl.1).L
            δy.1,
          ∃ Q : Sat14Disc.StagePatches At (fun _ => ⊤) ν hνM' hνC S CI Kr hWD.flat (by omega)
              δy cy Gs,
          Nonempty (DiscreteBuilder24.StageRestGB24F I GD hdeck (Sat10Inc.atl At fun _ => ⊤) ν hνM'
            hνC lab
            (labelData_of_isLabelling ν hU lab hlab) S hSm (Ech k)
            W K (discIncRate s I.Λ ℓ) (I.Λ ℓ)
            (discJacRate I.Λ ℓ) γ bud h (Sat13Disc.DlPos I7 GD FI Fl hFl.1.1 ν lab s ℓ).D (ℓ ≠ 0)
                εb εI
            (Real.exp CrB) (I.Λ ℓ)
            (I.gWpos FI Fl (I.Gd57 FI Kc (Γm I) (Γp I) Fl) ℓ) Kr hKr CI hd
            hlblS I7 (DL.depth hFl.1).L _ hWD.flat (DL.depth hFl.1).hlbl DL cW Rb
            (Sat13Disc.PfPos I7 GD FI Fl ν ℓ) (Sat13Disc.measurable_PfPos I7 GD FI Fl hFl.1.1 ν ℓ)
            (Sat13Disc.PfPos_const I7 GD FI Fl ν ℓ) Wl jL
            (Sat14Disc.fam Q I7 (labelData_of_isLabelling ν hU lab hlab) hSm hlblS hfacts hY
              (fun j x h1 h2 => (hCst Q.Cb Q.hCb j x h1 h2).1) hHs hDH hGs
              (DL.depth hFl.1).hlbl) γL
            (Cst Q.Cb) (Cen (Q.Cb ∪ Ct)) Ct 𝒢 Sc.Np (Q.Npt + 1) κ₂ Sc.ρ
            Gs) := by
  have : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
  have h2n := StageRelV6.two_mul_half_dimB I
  refine ⟨fun _ => univ, by rw [iUnion_const, compl_univ, measure_empty], ?_⟩
  intro hνM' hνC δy cy Cy₀ hY lab hlab hlabE Fl hFl s ℓ hℓ S hSm hSS hF k _ γ hγ
  set Bd : ℝ := 4 * ((I.G.V.dV * I.G.V.dV + I.G.V.dV * I.G.V.dV : ℕ) : ℝ) + 2 * I.G.V.dV with hBd
  refine ⟨Bd, 1, fun bud hbud => ?_⟩
  obtain ⟨ε₀, hε₀, hb0⟩ := exists_third (ENNReal.ofReal_pos.2 (half_pos hbud))
  obtain ⟨ε₁, hε₁, hb1⟩ := exists_third hε₀
  obtain ⟨ε, hε0, h3⟩ := exists_third hε₁
  refine ⟨ε₀, hε₀, fun Cq _ => ?_⟩
  have hp : 1 ≤ (1 + s + ℓ) := by omega
  -- the charts of the stage: the atlas over the canonical planes (tex 2885–2890, 2937–2956)
  have hpV : 1 + s + ℓ ≤ I.G.V.dV - 1 :=
    Sat8Rel.stage_dim_le I hF.out (fun η hη => (hSS hη).1.1.2) hℓ.le
  obtain ⟨b₀, hb₀⟩ := hspare
  set At₀ := Sat8Rel.stageAtlas I7 GD FI ν s ℓ hFl.1.1 hlab.1 hpV b₀ hb₀ 1 one_pos with hAt₀
  set At := Sat16Disc.towardY GD At₀ (Fin.cast (Nat.sub_add_cancel hp) 0) with hAtd
  refine ⟨At, ?_⟩
  intro Kr hKrm hKrR cG aG RG δG pG haG hδG hpG hpf 𝒢 hUs _
  obtain ⟨δ', hδ1, hY'⟩ := hY.exists_le_one
  have hPl := Sat17Disc.stagePl_pos I7 GD hpV At (fun _ => ⊤) hFl.1.1 hU hlab hlabE hνM' hνC
    (hDiag Fl hFl) (gap_Γ I) hFl.2.2 hℓ.le hSm (fun η hη => (hSS hη).1.1.2)
    (fun η hη => (hSS hη).1.2)
  have hfacts := hPl.facts
  have H := Sat17Disc.stageKind_pos_pl hg hκ x₀ hμ herg hsupp hdich huniq hlen I FI O hrow I7 hιs ν
    hU hsys hheight hgood hνM' hνC hY' hδ1 hlab hlabE (hDiag Fl hFl) (gap_Γ I) hFl hℓ hSm
    (fun η hη => (hSS hη).1.1.2) At (fun _ => ⊤) Cq hPl
  obtain ⟨Ct, hCt, hCtg, tF, htN, hP⟩ := Sat16Disc.exists_discPartG (δy := δy) (cy := cy) GD I7
    hιb hιs hΦb (Sat11Com.sysLB hg hκ 𝔐 hμ herg) I.shear hSecR hgood hνM' hνC hFl.1
    (labelData_of_isLabelling ν hU lab hlab) hSm hfacts δ'.2 H hpG hpf
    (ChartRestStage.measurable_lblR_of_atlas At.toLabelAtlasL) hUs hε0.ne'
  refine ⟨Ct, hCt, hCtg, fun κi => ⟨tF, htN, ?_⟩⟩
  intro DL hDt hDH Cst hCst Cen hCen W hWD cW Rb _ hRb0
  obtain ⟨Kb, n₀, -, -, hP⟩ := hP hKrR DL hDt Cst Cen hCst W hWD
  refine ⟨ε₀, ε, hε₀, hε0, fun CrB κ₂ RLf hκ₂ hRf hRfl => ?_⟩
  obtain ⟨ρ₁, hρ₁, hcon⟩ := Sat16Disc.exists_consts I
    (1 + s + ℓ)
    (discPackDim s ℓ) 1
    (Sat13Disc.qB (I.G.V.r - s)) (ℓ ≠ 0) (cW := cW) (δ := δG) cG RG (κi (Real.exp CrB)) hRb0 hκ₂
    hγ haG
    hBd.symm.le
  obtain ⟨Np, Kp, Ap, ρ, cw, hρ, hρl, hcw, -, -, j₁, RmP, pix, r1, r2, r3, x1, x2, x3, hP⟩ :=
    hP n₀ le_rfl 1 (fun _ => 0) measurable_const (fun _ => one_pos) Rb ρ₁ hρ₁
  obtain ⟨K, hd, k1, k2, k3, k4, k5, k6, k7, hev⟩ := hcon ρ hρ hρl Np Kp 2
  refine ⟨K, k1, k2, k3, k4, k5, k6, hd, γ, hγ, k7, le_rfl, hev.mono fun h hh => ?_⟩
  obtain ⟨W₀, j₂, hnum⟩ := hh cw cw hcw hcw
  refine ⟨cw, cw, W₀, cw, ε, hcw, hcw, hcw, hε0, fun jL RmL hLs hGy => ?_⟩
  refine ⟨{ Bst := max (2 / cy.1) (3 / δy.1) + 1, j₀ := max j₁ jL, Rm := RmP ∩ RmL ∩ RLf
            hRm := (r1.inter hLs.meas).inter hRf, ε := ε₁, hRm_lt := fun j => ?_
            pix := pix, hpix := x1, Np := Np, hNp := x2, ρ := ρ, hpixOK := x3 _ _ },
    fun _ h => h.1.2, fun _ h => h.2, le_max_right _ _, fun _ h => r3 h.1.1, ?_⟩
  · refine lt_of_le_of_lt (loss3 _ _ _ _ _) ?_
    calc _ ≤ ε + ε + ε := add_le_add (add_le_add (r2 j) (hLs.loss j).le) (hRfl j)
      _ < ε₁ := h3
  intro CI hCI hlblS Gs hGs1 hGs hfacts' hHs
  obtain ⟨Q, -, hMd, e2, -, ⟨e4, -⟩, e5⟩ := hP hcw hcw hδG le_rfl le_rfl hcw.le le_rfl _ rfl
    (inter_subset_left.trans inter_subset_left) (le_max_left _ _) (lt_add_one _)
    hCI hp hlblS (fun ω hω => (hGs1 ω hω).2.2.2.1) hGs hY hHs hDH
  refine ⟨Q, ?_⟩
  have hηε : (CI.toV2.ηq + CI.toV2.εG) + ε₀ < ENNReal.ofReal (bud / 2) := by
    obtain ⟨K₁, -, -, -, -, q1, q2, -⟩ := hCI
    have e1 : CI.toV2.ηq = ε₀ := q1
    have e3 : CI.toV2.εG = 2 * ε₁ := q2
    rw [e1, e3]
    refine lt_of_le_of_lt (add_le_add_left (add_le_add_right ?_ ε₀) ε₀) hb0
    rw [two_mul]
    exact (le_add_of_nonneg_right zero_le).trans hb1.le
  refine Sat16Disc.rest_of_terms Q (j₁ := j₂) hιs (fun ω hω j hj => ?_) ?_ MeasurableSet.univ
    (by rw [k3]) e5 hηε (fun jl₀ hjl => ?_) fun εR hεR hεR2 => ?_
  · -- the frame along the second row
    have hhit : StageChartsV2.PlaqueAtlasT.earlyPt (Sat10Inc.atl At fun _ => ⊤) j ω ∈
        StageChartsV2.PlaqueAtlasT.hitReg (Sat10Inc.atl At fun _ => ⊤) j :=
      (StageChartsV2.PlaqueAtlasT.earlyPt_mem_iff _ j ω).2
        (((Sat10Inc.atl At fun _ => ⊤).earlyPt_mem_iff j ω).2 hj)
    have h1 := (hUs.2 _ ((hGs1 ω hω).2.2.2.1 j hhit).1).2.2.2
    rw [Sat16Disc.label_glob At _ j hj] at h1
    exact Sat16Disc.first_of_labOK GD At₀ _ (fun _ => ⊤) hj.2 h1
  · have := div_pos two_pos cy.2
    exact lt_of_lt_of_le (this.trans_le (le_max_left _ (3 / δy.1))) (by simp)
  · rw [e2, e4]
    exact hnum W₀ le_rfl jl₀ hjl
  · refine Sat16Disc.termAll_of_pairs hgood (labelData_of_isLabelling ν hU lab hlab)
      (hlab.2.mono fun z hz => hz.1) hSm hεR hεR2 hKrm (fun M ε' hε' => ?_) ?_
    · -- the depths of the retained visits tend to infinity in measure (Lemma 8.3)
      obtain ⟨jL', Rm', hLt', -⟩ := Sat14Disc.exists_lateSet_gy hg hκ x₀ hμ herg hsupp hdich huniq
        O hmb ν (by rw [← hsupp]; exact hνM') hU hheight hFl.1 lab S hF.out hKrm DL hWD.flat.hW
        hWD.cmp (q := Sat13Disc.qB 0) (fun h0 => absurd rfl (Sat13Disc.qB_true.1 h0)) 0 0
        one_pos M one_pos hε'
      refine ⟨jL', fun j hj => (measure_mono ?_).trans (hLt'.loss j).le⟩
      rintro ω ⟨a1, a2, a3⟩ a4
      exact absurd (hLt'.late j ω hj a1 a2 a4) (not_le.2 a3)
    have hLD := labelData_of_isLabelling ν hU lab hlab
    -- almost every source is genuine for the scales (tex 3366–3396)
    have hsp : haveI := countablyGenerated_idx GD; haveI := measurableEq_idx GD
        ∀ᵐ ω ∂(stageMeas ν lab S), Sat17Disc.SrcPt (Sat13Disc.PfPos I7 GD FI Fl ν ℓ)
        (Sat13Disc.DlPos I7 GD FI Fl hFl.1.1 ν lab s ℓ) lab (GeomCoords.bump (s + ℓ + 1))
        (lcJ I I7 (measurable_qcP (Sat13Disc.measurable_PfPos I7 GD FI Fl hFl.1.1 ν ℓ))) DL ω := by
      filter_upwards [ae_stageMeas_of_ae ν (Sat17Disc.ae_srcPt_pos_pl hg hκ x₀ I7 GD
          hdeck At (fun _ => ⊤) hU hLD hlab hlabE hgood hνM' hνC hheight (hDiag Fl hFl)
          (gap_Γ I) hFl hℓ hSm (fun η hη => (hSS hη).1.1.2) hPl (fun η hη => (hSS hη).1.2) DL hDH),
        ae_stageMeas_lab_mem ν hlab.1 hSm] with ω h1 h2
      exact h1 h2
    have hlb : ∀ᵐ ω ∂(stageMeas ν lab S), ∀ j, ChartRestStage.lblR_of_atlas At.toLabelAtlasL
        (StageChartsV2.PlaqueAtlasT.earlyPt (Sat10Inc.atl At fun _ => ⊤) j ω).1 = lab ω := by
      filter_upwards [ae_stageMeas_of_ae ν hlblS, ae_all_iff.2 fun j =>
        measure_eq_zero_iff_ae_notMem.1 (StageChartsV2.PlaqueAtlasT.earlyPt_mem_ae
          (Sat10Inc.atl At fun _ => ⊤) (stageMeas ν lab S) (stageMeas_ac ν hνM')
          (ae_stageMeas_of_ae ν hνC) j)] with ω h1 h2 j
      exact h1 j (not_not.1 (h2 j))
    -- the depths on the patches (Lemma 8.4), the transversal planes (tex 3063–3067)
    have hN := fun j x h1 h2 => (hCst Q.Cb Q.hCb j x h1 h2).1
    have hDp := Sat17Disc.depthsOK_of (DL := DL) (Fm := Sat14Disc.fam Q I7 hLD hSm hlblS hfacts' hY
        hN hHs hDH hGs (DL.depth hFl.1).hlbl) e5 (fun _ => subset_rfl)
      (fun j hj ω h => hWD.term j hj ω h) (fun _ _ => rfl) (fun j _ h => DL.finrank_Gp j h) hcw.le
      (fun j ω hj hH hh hR _ hu => Sat14Disc.GYSmall.with_term (hGy j ω ((le_max_right j₁ jL).trans
        ((Sat14Disc.j₀_of_isRec hCI).ge.trans hj)) hh (Sat13Disc.Rg_subset_Rm hCI hR).1.2) hH hu)
      (fun i j ω h => by
        rw [Sat14Disc.qn_of_isRec hCI]
        exact hCst Q.Cb Q.hCb j ω (Q.hit_H i j h) (Q.base_mem i j h))
      (fun ω h1 h2 => (hCen _ (Q.hCb.union hCt)).1 ω h1 (Or.inr h2))
      (fun i j ω h h2 => (hCen _ (Q.hCb.union hCt)).2 j ω (Q.hit_H i j h) (Or.inr h2)
        (Or.inl (Q.base_mem i j h)))
      (Sat14Disc.mem_of_termSet fun y hy => r3 (Sat13Disc.Rg_subset_Rm hCI hy).1.1)
    exact Sat17Disc.pairAll_of_close hDp
      (Sat17Disc.transOK_of_made hMd I7 hLD hSm hlblS hfacts' hY hN hHs hDH hGs
        (DL.depth hFl.1).hlbl) hdeck (Sat13Disc.PfPos_const I7 GD FI Fl ν ℓ)
      (hFl.1.2.1 _ _) (hFl.1.2.1 _ _) hlab.1 (hFl.1.1 _ _) (hFl.1.1 _ _) hsp hlb
      (fun j hj ω h => hWD.term j hj ω h) hKrm hεR
      (H98.terms hνM' hνC δy cy Cy₀ hY lab hlab hlabE Fl hFl s ℓ hℓ S hSm hSS hF At hPl Kr
        hKrm hKrR pG 𝒢 hUs DL hDH Cst hCst W hWD Rb K hd γ γ CrB h cw cw δG hcw
        hcw hδG _ Cq ε₀ CI hγ hγ hCI hlblS Gs hGs1 hGs hfacts' hHs hp Q hMd)

/-- **The input of `hgeomn_of_terms`** (negative discrete stages, Proposition 9.8); a theorem in
the setting of Theorem 1.10 (`Sat17Com.closeStepNeg`) -/
structure DiscInNeg (I : StratumInputs 𝔐 μ) (FI : FlatInputs I.G) (I7 : Sec7Inputs I.G)
    (GD : GeomData I) (ν : Measure (unitAreaLocus A)) [IsProbabilityMeasure ν]
    (hU : ∀ s : ℝ, ν.map (fun y => SL2.uSL s • y) = ν) (Kc : ℕ → Set (unitAreaLocus A)) :
    Prop where
  /-- The terminal pairs are close to the limiting position on average (tex 3404–3438) -/
  terms : CloseStepNeg I FI I7 GD ν hU Kc

set_option maxHeartbeats 3200000 in
/-- **The clause `hgeomn` of Theorem 1.10 from the terminal pairs** (tex 2937–4070). Hypotheses: the
setting of Theorem 1.10 and the closeness of the terminal pairs (`H98`, tex 3404–3438; proved in
`Sec08_Matching/TerminalPairsLimitPositive.lean`); every other choice and record of the clause is
constructed. -/
theorem hgeomn_of_terms [𝔐.CoverFacts] (hg : 2 ≤ g) (hκ : ∀ i, 1 ≤ κ i) (x₀ : unitAreaLocus A)
    (hμ : IsAffineInvariantMeasure (abelianPeriodDim g m) A μ)
    (herg : ErgodicSMul SL(2, ℝ) (unitAreaLocus A) μ)
    (hsupp : μ.support = closure (MulAction.orbit SL(2, ℝ) x₀))
    (hdich : BackwardMoments.SupportDichotomy g κ A 𝔐 x₀)
    (huniq : BackwardMoments.AffineUnique g κ A x₀ μ)
    (I : StratumInputs 𝔐 μ) (FI : FlatInputs I.G)
    (O : ∀ b, 2 * b ≤ I.G.V.N - 2 → OseledetsInput I b)
    (hrow : ∀ q : I.G.Mt, I.G.harmQ q (I.G.dev q).2 ≤ 1)
    (I7 : Sec7Inputs I.G) (GD : GeomData I) (hιs : Sat11Mix.SecIso I.G)
    (hΦb : GeomAtlas.PhiLocBdd I.G) (hιb : Sat10Inc.SecIotaBdd I.G)
    (ν : Measure (unitAreaLocus A)) [IsProbabilityMeasure ν]
    (hU : ∀ s : ℝ, ν.map (fun y => SL2.uSL s • y) = ν)
    (hheight : ∀ N ∈ 𝔐.excludedLoci x₀, ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ j : ℕ,
      ∫⁻ y, 𝔐.height hg hκ N y ∂(ν.map fun y => SL2.aSL (-(j : ℝ)) • y) ≤ C)
    (hgood : ∀ᵐ x ∂ν, x ∈ I.G.good) (hSecR : Sat15Com.SecRegAt I.G ν)
    (Kc : ℕ → Set (unitAreaLocus A))
    (hDiag : ∀ Fl, FlagE I FI ν Kc (Γm I) (Γp I) Fl → FlagFlow.DiagCharts I FI Fl Kc (Γm I) (Γp I))
    (hdeck : I.G.DeckPermutesComponents) (hmb : MultBranchInLoci 𝔐 x₀ I.G)
    -- a spare index of a component (D; tex 2889–2890: the value of the unused labels)
    (hspare : ∃ b₀ : I.G.Cmp, b₀ ∉ I.G.completeC)
    -- the terminal pairs (tex 3404–3438)
    (H98 : DiscInNeg I FI I7 GD ν hU Kc) :
      ∃ Echn : ℕ → Set (unitAreaLocus A), ν (⋃ k, Echn k)ᶜ = 0 ∧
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
      ∀ (_ : Fact (ν (lab ⁻¹' S) ≠ 0)) (e : ℕ), stageMeas ν lab S (Echn e) ≠ 0 →
      ∀ γ > 0, ∃ (B : ℝ) (q : ℕ), ∀ bud > 0, ∃ η₀ : ℝ≥0∞, 0 < η₀ ∧ ∀ Cq : ℝ,
        (∀ j, stageMeas ν lab S {ω | Cq < I.qnPin FI Fl (I.rknP_succ_le hk1 hkn) j ω} ≤ η₀) →
        ∃ At : GeomAtlas.AtlasData I.G lab (Sat17Disc.stgPlaneN I7 GD FI Fl ν k
          (2 * ((I.G.V.N - 2) / 2) + 1 - k + I.G.V.r))
          (2 * ((I.G.V.N - 2) / 2) + 1 - k + I.G.V.r),
        ∀ (Kr : Set ((ℕ × (Sat10Inc.atl At fun _ => ⊤).𝒜) ×
          (Fin (2 * ((I.G.V.N - 2) / 2) + 1 - k + I.G.V.r) → ℝ)))
          (hKr : MeasurableSet Kr), Sat11Com.RetReg (Sat10Inc.atl At fun _ => ⊤) Kr →
        ∀ (cG aG RG δG : ℝ) (pG : GeomAtlas.Code I.G → ℕ), 0 < aG →
        ∀ hδG : 0 < δG, Measurable pG →
          (Set.range pG).Finite →
        ∀ 𝒢 : Set (ℕ × (Sat10Inc.atl At fun _ => ⊤).𝒜),
          Sat15Disc.IsUsed I (Sat10Inc.atl At fun _ => ⊤)
            (ChartRestStage.lblR_of_atlas At.toLabelAtlasL) 𝒢 →
          (∀ᵐ ω ∂(stageMeas ν lab S), ω ∈ Sat15Disc.VisOK I (Sat10Inc.atl At fun _ => ⊤)
            (ChartRestStage.lblR_of_atlas At.toLabelAtlasL) lab 𝒢) →
        ∃ (Ct : Set (unitAreaLocus A)) (_ : IsCompact Ct) (_ : Ct ⊆ I.G.good), ∀ κi : ℝ → ℝ,
        ∃ tF : unitAreaLocus A → ℝ, Sat8Depth.TermNorm I FI
          (Fl (I.rknP k)
          (Nat.le_of_succ_le (I.rknP_succ_le hk1 hkn)))
          (Fl (I.rknP k + 1) (I.rknP_succ_le hk1 hkn)) tF ∧
        ∀ DL : Sat8Depth.FlagLabelIn I FI (Fl (I.rknP k)
          (Nat.le_of_succ_le (I.rknP_succ_le hk1 hkn)))
          (Fl (I.rknP k + 1) (I.rknP_succ_le hk1 hkn)) (Sat10Inc.atl At fun _ => ⊤) Kr,
        DL.tF = tF →
        ∀ hDH : ∀ᵐ ω ∂ν, lab ω ∈ S → ∀ j, ω ∈ DL.H j,
        ∀ (Cst : Set (unitAreaLocus A) → ℝ≥0) (hCst : ∀ C₀, IsCompact C₀ →
          Sat14Disc.NormBd DL C₀ (Cst C₀)),
        ∀ (Cen : Set (unitAreaLocus A) → ℝ≥0) (hCen : ∀ C₀, IsCompact C₀ →
          Sat14Disc.EndC DL C₀ (Cen C₀)),
        ∀ (W : ℕ → unitAreaLocus A → ℝ) (hWD : (DL.depth hFl.1).IsDepth W) (cW Rb : ℝ), 0 ≤ cW → 0 ≤
            Rb →
        ∃ εb εκ : ℝ≥0∞, 0 < εb ∧ 0 < εκ ∧ ∀ (CrB κ₂ : ℝ)
          (RLf : Set ((ℕ × (Sat10Inc.atl At fun _ => ⊤).𝒜) × (Fin _ → ℝ))), 1 ≤ κ₂ →
          MeasurableSet RLf → (∀ j, stageMeas ν lab S
            (StageChartsV2.PlaqueAtlasT.earlyPt (Sat10Inc.atl At fun _ => ⊤) j ⁻¹' RLfᶜ) ≤ εκ) →
        ∃ K : DiscreteConstants,
        K.m = 2 * ((I.G.V.N - 2) / 2) + 2 - k + I.G.V.r ∧ K.B = B ∧ K.q = q ∧
        cG ≤ K.C ∧ K.a₀ * K.ρb ≤ aG ∧ RG ≤ K.C₀ * K.ρb ∧
        ∃ (hd : K.d = I.G.V.dV)
          (εI : ℝ), 0 < εI ∧
          κi (Real.exp CrB) ≤ K.Cinc ∧ εI ≤ γ ∧ ∀ᶠ h : ℕ in atTop,
          ∃ (c₀ cr₀ Wl γL : ℝ) (εL : ℝ≥0∞) (hc₀ : 0 < c₀) (hcr₀ : 0 < cr₀), 0 < γL ∧ 0 < εL ∧
          ∀ (jL : ℕ) (RmL : Set ((ℕ × (Sat10Inc.atl At fun _ => ⊤).𝒜) × (Fin _ → ℝ))),
          Sat13Disc.LateSet (Sat10Inc.atl At fun _ => ⊤) (stageMeas ν lab S) Kr W h
            (Sat13Disc.qB 0) c₀ cr₀ Wl εL jL RmL →
          (∀ j ω, jL ≤ j → StageChartsV2.PlaqueAtlasT.earlyPt (Sat10Inc.atl At fun _ => ⊤) j ω ∈
              StageChartsV2.PlaqueAtlasT.hitReg (Sat10Inc.atl At fun _ => ⊤) j →
            StageChartsV2.PlaqueAtlasT.earlyPt (Sat10Inc.atl At fun _ => ⊤) j ω ∈ RmL →
              Sat8Depth.GYSmall DL γL j ω) →
          ∃ Sc : Sat15Disc.StdChoice (P := Sat10Inc.atl At fun _ => ⊤) hd (Sat13Disc.qB 0)
              (ChartRestStage.measurable_lblR_of_atlas At.toLabelAtlasL) (stageMeas ν lab S) pG 𝒢
              Rb hc₀ hcr₀ hδG,
          Sc.Rm ⊆ RmL ∧ Sc.Rm ⊆ RLf ∧ jL ≤ Sc.j₀ ∧ Sc.Rm ⊆ Sat11Com.termSet _ Ct ∧
          ∀ CI : ChartRestStage.ChartRestIn (Sat10Inc.atl At fun _ => ⊤) (stageMeas ν lab S) W
              Sc.Bst Sc.code,
            Sc.toChoice.IsRec (I.qnPin FI Fl (I.rknP_succ_le hk1 hkn)) Cq η₀ CI →
          ∀ hlblS : ∀ᵐ ω ∂ν, ∀ j, StageChartsV2.PlaqueAtlasT.earlyPt (Sat10Inc.atl At fun _ => ⊤) j
              ω ∈
              StageChartsV2.PlaqueAtlasT.hitReg (Sat10Inc.atl At fun _ => ⊤) j →
            Sc.code.lblR (StageChartsV2.PlaqueAtlasT.earlyPt (Sat10Inc.atl At fun _ => ⊤) j ω).1 =
              lab
                ω,
          ∀ Gs : {s : Set (unitAreaLocus A) // MeasurableSet s},
          (∀ ω ∈ Gs.1, lab ω ∈ S ∧ ω ∈ I.G.good ∧
            ω ∈ Sat13Disc.StageReads I (Sat10Inc.atl At fun _ => ⊤) lab True I.G.V.r ∧
            ω ∈ Sat15Disc.VisOK I (Sat10Inc.atl At fun _ => ⊤)
              (ChartRestStage.lblR_of_atlas At.toLabelAtlasL) lab 𝒢 ∧ ∀ j, ω ∈ DL.H j) →
          ∀ hGs : ∀ᵐ ω ∂(stageMeas ν lab S), ω ∈ Gs.1,
          ∀ hfacts : ∀ᵐ ζ ∂ν, lab ζ ∈ S → ∀ j : ℕ, Sat10Inc.LabFacts I lab
            (Sat17Disc.stgPlaneN I7 GD FI Fl ν k
          (2 * ((I.G.V.N - 2) / 2) + 1 - k + I.G.V.r)) (2 * ((I.G.V.N - 2) / 2) + 1 - k +
                I.G.V.r)
            (Sat10Inc.bwd j (lab ζ)),
          ∀ hHs : ∀ n, Sat14Com.HsecAll (Sat14Disc.sub At n) (fun _ => ⊤) ν S (DL.depth hFl.1).L
            δy.1,
          ∃ Q : Sat14Disc.StagePatches At (fun _ => ⊤) ν hνM' hνC S CI Kr hWD.flat (by omega)
              δy cy Gs,
          Nonempty (DiscreteBuilder24.StageRestGB24F I GD hdeck (Sat10Inc.atl At fun _ => ⊤) ν hνM'
            hνC lab
            (labelData_of_isLabelling ν hU lab hlab) S hSm (Echn e)
            W K
            (((2 * ((I.G.V.N - 2) / 2) + 2 - k + I.G.V.r : ℕ) : ℝ) + I.Λ k) (I.Λ k) (I.Λ k) γ bud
            h
            (Sat13Disc.DlNeg I7 GD FI Fl hFl.1.1 k).D True εb εI (Real.exp CrB) (I.Λ k)
            (I.gWneg FI Fl (I.Gd57 FI Kc (Γm I) (Γp I) Fl) k) Kr hKr CI hd
            hlblS I7 (DL.depth hFl.1).L _ hWD.flat (DL.depth hFl.1).hlbl DL cW Rb
            (Sat13Disc.PfNeg I7 GD FI Fl ν k) (Sat13Disc.measurable_PfNeg I7 GD FI Fl hFl.1.1 ν k)
            (Sat13Disc.PfNeg_const I7 GD FI Fl ν k) Wl jL
            (Sat14Disc.fam Q I7 (labelData_of_isLabelling ν hU lab hlab) hSm hlblS hfacts hY
              (fun j x h1 h2 => (hCst Q.Cb Q.hCb j x h1 h2).1) hHs hDH hGs
              (DL.depth hFl.1).hlbl) γL
            (Cst Q.Cb) (Cen (Q.Cb ∪ Ct)) Ct 𝒢 Sc.Np (Q.Npt + 1) κ₂ Sc.ρ
            Gs) := by
  have : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
  have h2n := StageRelV6.two_mul_half_dimB I
  refine ⟨fun _ => univ, by rw [iUnion_const, compl_univ, measure_empty], ?_⟩
  intro hνM' hνC δy cy Cy₀ hY lab hlab hlabE Fl hFl k hk1 hkn S hSm hSS hF e _ γ hγ
  set Bd : ℝ := 4 * ((I.G.V.dV * I.G.V.dV + I.G.V.dV * I.G.V.dV : ℕ) : ℝ) + 2 * I.G.V.dV with hBd
  refine ⟨Bd, 1, fun bud hbud => ?_⟩
  obtain ⟨ε₀, hε₀, hb0⟩ := exists_third (ENNReal.ofReal_pos.2 (half_pos hbud))
  obtain ⟨ε₁, hε₁, hb1⟩ := exists_third hε₀
  obtain ⟨ε, hε0, h3⟩ := exists_third hε₁
  refine ⟨ε₀, hε₀, fun Cq _ => ?_⟩
  have hp : 1 ≤ (2 * ((I.G.V.N - 2) / 2) + 1 - k + I.G.V.r) := by omega
  have hdim : I.G.V.dV - (k + 1) = 2 * ((I.G.V.N - 2) / 2) + 1 - k + I.G.V.r := by
    have h2 := StageRelV6.two_mul_half_dimB I
    have h3 := I.dV_eq
    omega
  -- the charts of the stage: the atlas over the canonical planes (tex 2885–2890, 2937–2956)
  obtain ⟨b₀, hb₀⟩ := hspare
  set At₀ := Sat17Disc.stageAtlasN I7 GD FI Fl ν hFl.1.1 hlab.1 (k := k)
    (p := 2 * ((I.G.V.N - 2) / 2) + 1 - k + I.G.V.r) (by omega) b₀ hb₀ 1 one_pos with hAt₀
  set At := Sat16Disc.towardY GD At₀ (Fin.cast (Nat.sub_add_cancel hp) 0) with hAtd
  refine ⟨At, ?_⟩
  intro Kr hKrm hKrR cG aG RG δG pG haG hδG hpG hpf 𝒢 hUs _
  obtain ⟨δ', hδ1, hY'⟩ := hY.exists_le_one
  have hPl := Sat17Disc.stagePl_neg I7 GD hFl.1.1 hU hlabE (hDiag Fl hFl) (gap_Γ I) hFl.2.2 hνC
    hdim.symm At (fun _ => ⊤) hlab hνM' hkn hSm (fun η hη => (hSS hη).1.2)
    (fun η hη => (hSS hη).1.1.2)
  have hfacts := hPl.facts
  have H := Sat17Disc.stageKind_neg_pl hg hκ x₀ hμ herg hsupp hdich huniq I FI O hrow I7 hιs ν hU
    hheight hgood hνM' hνC hY' hδ1 hlab hlabE (hDiag Fl hFl) (gap_Γ I) hFl hk1 hkn hdim.symm hSm
    (fun η hη => (hSS hη).1.2) At (fun _ => ⊤) Cq hPl
  obtain ⟨Ct, hCt, hCtg, tF, htN, hP⟩ := Sat16Disc.exists_discPartG (δy := δy) (cy := cy) GD I7
    hιb hιs hΦb (Sat11Com.sysLB hg hκ 𝔐 hμ herg) I.shear hSecR hgood hνM' hνC hFl.1
    (labelData_of_isLabelling ν hU lab hlab) hSm hfacts δ'.2 H hpG hpf
    (ChartRestStage.measurable_lblR_of_atlas At.toLabelAtlasL) hUs hε0.ne'
  refine ⟨Ct, hCt, hCtg, fun κi => ⟨tF, htN, ?_⟩⟩
  intro DL hDt hDH Cst hCst Cen hCen W hWD cW Rb _ hRb0
  obtain ⟨Kb, n₀, -, -, hP⟩ := hP hKrR DL hDt Cst Cen hCst W hWD
  refine ⟨ε₀, ε, hε₀, hε0, fun CrB κ₂ RLf hκ₂ hRf hRfl => ?_⟩
  obtain ⟨ρ₁, hρ₁, hcon⟩ := Sat16Disc.exists_consts I
    (2 * ((I.G.V.N - 2) / 2) + 1 - k + I.G.V.r)
    (2 * ((I.G.V.N - 2) / 2) + 2 - k + I.G.V.r) 1
    (Sat13Disc.qB 0) True (cW := cW) (δ := δG) cG RG (κi (Real.exp CrB)) hRb0 hκ₂
    hγ haG
    hBd.symm.le
  obtain ⟨Np, Kp, Ap, ρ, cw, hρ, hρl, hcw, -, -, j₁, RmP, pix, r1, r2, r3, x1, x2, x3, hP⟩ :=
    hP n₀ le_rfl 1 (fun _ => 0) measurable_const (fun _ => one_pos) Rb ρ₁ hρ₁
  obtain ⟨K, hd, k1, k2, k3, k4, k5, k6, k7, hev⟩ := hcon ρ hρ hρl Np Kp 2
  refine ⟨K, k1, k2, k3, k4, k5, k6, hd, γ, hγ, k7, le_rfl, hev.mono fun h hh => ?_⟩
  obtain ⟨W₀, j₂, hnum⟩ := hh cw cw hcw hcw
  refine ⟨cw, cw, W₀, cw, ε, hcw, hcw, hcw, hε0, fun jL RmL hLs hGy => ?_⟩
  refine ⟨{ Bst := max (2 / cy.1) (3 / δy.1) + 1, j₀ := max j₁ jL, Rm := RmP ∩ RmL ∩ RLf
            hRm := (r1.inter hLs.meas).inter hRf, ε := ε₁, hRm_lt := fun j => ?_
            pix := pix, hpix := x1, Np := Np, hNp := x2, ρ := ρ, hpixOK := x3 _ _ },
    fun _ h => h.1.2, fun _ h => h.2, le_max_right _ _, fun _ h => r3 h.1.1, ?_⟩
  · refine lt_of_le_of_lt (loss3 _ _ _ _ _) ?_
    calc _ ≤ ε + ε + ε := add_le_add (add_le_add (r2 j) (hLs.loss j).le) (hRfl j)
      _ < ε₁ := h3
  intro CI hCI hlblS Gs hGs1 hGs hfacts' hHs
  obtain ⟨Q, -, hMd, e2, -, ⟨e4, -⟩, e5⟩ := hP hcw hcw hδG le_rfl le_rfl hcw.le le_rfl _ rfl
    (inter_subset_left.trans inter_subset_left) (le_max_left _ _) (lt_add_one _)
    hCI hp hlblS (fun ω hω => (hGs1 ω hω).2.2.2.1) hGs hY hHs hDH
  refine ⟨Q, ?_⟩
  have hηε : (CI.toV2.ηq + CI.toV2.εG) + ε₀ < ENNReal.ofReal (bud / 2) := by
    obtain ⟨K₁, -, -, -, -, q1, q2, -⟩ := hCI
    have e1 : CI.toV2.ηq = ε₀ := q1
    have e3 : CI.toV2.εG = 2 * ε₁ := q2
    rw [e1, e3]
    refine lt_of_le_of_lt (add_le_add_left (add_le_add_right ?_ ε₀) ε₀) hb0
    rw [two_mul]
    exact (le_add_of_nonneg_right zero_le).trans hb1.le
  refine Sat16Disc.rest_of_terms Q (j₁ := j₂) hιs (fun ω hω j hj => ?_) ?_ MeasurableSet.univ
    (by rw [k3]) e5 hηε (fun jl₀ hjl => ?_) fun εR hεR hεR2 => ?_
  · -- the frame along the second row
    have hhit : StageChartsV2.PlaqueAtlasT.earlyPt (Sat10Inc.atl At fun _ => ⊤) j ω ∈
        StageChartsV2.PlaqueAtlasT.hitReg (Sat10Inc.atl At fun _ => ⊤) j :=
      (StageChartsV2.PlaqueAtlasT.earlyPt_mem_iff _ j ω).2
        (((Sat10Inc.atl At fun _ => ⊤).earlyPt_mem_iff j ω).2 hj)
    have h1 := (hUs.2 _ ((hGs1 ω hω).2.2.2.1 j hhit).1).2.2.2
    rw [Sat16Disc.label_glob At _ j hj] at h1
    exact Sat16Disc.first_of_labOK GD At₀ _ (fun _ => ⊤) hj.2 h1
  · have := div_pos two_pos cy.2
    exact lt_of_lt_of_le (this.trans_le (le_max_left _ (3 / δy.1))) (by simp)
  · rw [e2, e4]
    exact hnum W₀ le_rfl jl₀ hjl
  · refine Sat16Disc.termAll_of_pairs hgood (labelData_of_isLabelling ν hU lab hlab)
      (hlab.2.mono fun z hz => hz.1) hSm hεR hεR2 hKrm (fun M ε' hε' => ?_) ?_
    · -- the depths of the retained visits tend to infinity in measure (Lemma 8.3)
      obtain ⟨jL', Rm', hLt', -⟩ := Sat14Disc.exists_lateSet_gy hg hκ x₀ hμ herg hsupp hdich huniq
        O hmb ν (by rw [← hsupp]; exact hνM') hU hheight hFl.1 lab S hF.out hKrm DL hWD.flat.hW
        hWD.cmp (q := Sat13Disc.qB 0) (fun h0 => absurd rfl (Sat13Disc.qB_true.1 h0)) 0 0
        one_pos M one_pos hε'
      refine ⟨jL', fun j hj => (measure_mono ?_).trans (hLt'.loss j).le⟩
      rintro ω ⟨a1, a2, a3⟩ a4
      exact absurd (hLt'.late j ω hj a1 a2 a4) (not_le.2 a3)
    have hLD := labelData_of_isLabelling ν hU lab hlab
    -- almost every source is genuine for the scales (tex 3366–3396)
    have hsp : haveI := countablyGenerated_idx GD; haveI := measurableEq_idx GD
        ∀ᵐ ω ∂(stageMeas ν lab S), Sat17Disc.SrcPt (Sat13Disc.PfNeg I7 GD FI Fl ν k)
        (Sat13Disc.DlNeg I7 GD FI Fl hFl.1.1 k) lab (GeomCoords.bump (I.dwn k + 1))
        (lcJ I I7 (measurable_qcP (Sat13Disc.measurable_PfNeg I7 GD FI Fl hFl.1.1 ν k))) DL ω := by
      filter_upwards [ae_stageMeas_of_ae ν (Sat17Disc.ae_srcPt_neg_pl hg hκ x₀ I7 GD
          hdeck hdim.symm At (fun _ => ⊤) hU hLD hlab hlabE hgood hνM' hνC hheight
          (hDiag Fl hFl) (gap_Γ I) hFl hk1 hkn hSm (fun η hη => (hSS hη).1.2) hPl
          (fun η hη => (hSS hη).1.1.2) DL hDH),
        ae_stageMeas_lab_mem ν hlab.1 hSm] with ω h1 h2
      exact h1 h2
    have hlb : ∀ᵐ ω ∂(stageMeas ν lab S), ∀ j, ChartRestStage.lblR_of_atlas At.toLabelAtlasL
        (StageChartsV2.PlaqueAtlasT.earlyPt (Sat10Inc.atl At fun _ => ⊤) j ω).1 = lab ω := by
      filter_upwards [ae_stageMeas_of_ae ν hlblS, ae_all_iff.2 fun j =>
        measure_eq_zero_iff_ae_notMem.1 (StageChartsV2.PlaqueAtlasT.earlyPt_mem_ae
          (Sat10Inc.atl At fun _ => ⊤) (stageMeas ν lab S) (stageMeas_ac ν hνM')
          (ae_stageMeas_of_ae ν hνC) j)] with ω h1 h2 j
      exact h1 j (not_not.1 (h2 j))
    -- the depths on the patches (Lemma 8.4), the transversal planes (tex 3063–3067)
    have hN := fun j x h1 h2 => (hCst Q.Cb Q.hCb j x h1 h2).1
    have hDp := Sat17Disc.depthsOK_of (DL := DL) (Fm := Sat14Disc.fam Q I7 hLD hSm hlblS hfacts' hY
        hN hHs hDH hGs (DL.depth hFl.1).hlbl) e5 (fun _ => subset_rfl)
      (fun j hj ω h => hWD.term j hj ω h) (fun _ _ => rfl) (fun j _ h => DL.finrank_Gp j h) hcw.le
      (fun j ω hj hH hh hR _ hu => Sat14Disc.GYSmall.with_term (hGy j ω ((le_max_right j₁ jL).trans
        ((Sat14Disc.j₀_of_isRec hCI).ge.trans hj)) hh (Sat13Disc.Rg_subset_Rm hCI hR).1.2) hH hu)
      (fun i j ω h => by
        rw [Sat14Disc.qn_of_isRec hCI]
        exact hCst Q.Cb Q.hCb j ω (Q.hit_H i j h) (Q.base_mem i j h))
      (fun ω h1 h2 => (hCen _ (Q.hCb.union hCt)).1 ω h1 (Or.inr h2))
      (fun i j ω h h2 => (hCen _ (Q.hCb.union hCt)).2 j ω (Q.hit_H i j h) (Or.inr h2)
        (Or.inl (Q.base_mem i j h)))
      (Sat14Disc.mem_of_termSet fun y hy => r3 (Sat13Disc.Rg_subset_Rm hCI hy).1.1)
    exact Sat17Disc.pairAll_of_close hDp
      (Sat17Disc.transOK_of_made hMd I7 hLD hSm hlblS hfacts' hY hN hHs hDH hGs
        (DL.depth hFl.1).hlbl) hdeck (Sat13Disc.PfNeg_const I7 GD FI Fl ν k)
      (hFl.1.2.1 _ _) (hFl.1.2.1 _ _) hlab.1 (hFl.1.1 _ _) (hFl.1.1 _ _) hsp hlb
      (fun j hj ω h => hWD.term j hj ω h) hKrm hεR
      (H98.terms hνM' hνC δy cy Cy₀ hY lab hlab hlabE Fl hFl k hk1 hkn S hSm hSS hF At hPl Kr
        hKrm hKrR pG 𝒢 hUs DL hDH Cst hCst W hWD Rb K hd γ γ CrB h cw cw δG hcw
        hcw hδG _ Cq ε₀ CI hγ hγ hCI hlblS Gs hGs1 hGs hfacts' hHs hp Q hMd)

end Top

end Thm18
end RationalBilliards
