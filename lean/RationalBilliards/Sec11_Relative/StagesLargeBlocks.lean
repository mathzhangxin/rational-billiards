/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec11_Relative.Incidence
import RationalBilliards.Sec11_Relative.Grid
import RationalBilliards.Sec11_Relative.PartnerInCell
import RationalBilliards.Sec11_Relative.PlaneOfPlaqueLabel
import RationalBilliards.Sec11_Relative.PairsAreMatchedRows
import RationalBilliards.Sec11_Relative.StabilizerInPlaquePlanes

/-!
# The relative stages for all large block lengths

`Thm18.hgeomRel_tail`: a relative stage of Proposition 11.1 exists for all large `h`, with the
paper's order of choices: compact bounds, patches, constants, then `h`, then the late visit (tex
4056, 4890–4891, 4904–4905).
-/

open MeasureTheory Set Filter Matrix ProbabilityTheory
open scoped ENNReal NNReal MatrixGroups CompactlySupported Topology BoundedContinuousFunction

namespace RationalBilliards
namespace Thm18

open Dynamics Moduli Centered LabelMeas Units2 SectionToBox StratumDisc2 DiscreteAssembly
open StratumCharts PlaqueLabel StratumInputs

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ} [hS : IsAbelianStratum g κ A]

open StratumInputs Top10 StratumRel RelDirections StageRelV6 StageRelV7 StageGoodBlocks StageDiscV7
  StageCodingV3 StageTestsV4 StageChartsV2 in
set_option maxHeartbeats 1600000 in
-- the terms of the builder are large
/-- **The clause `hgeomRel` after the atlas**, see the module docstring -/
theorem hgeomRel_tail (hg : 2 ≤ g) (hκ : ∀ i, 1 ≤ κ i)
    (𝔐 : SurfaceModel g κ A) [𝔐.CoverFacts] (x₀ : unitAreaLocus A) (μ : Measure (unitAreaLocus A))
    (hμ : IsAffineInvariantMeasure (abelianPeriodDim g m) A μ)
    (herg : ErgodicSMul SL(2, ℝ) (unitAreaLocus A) μ)
    (hsupp : μ.support = closure (MulAction.orbit SL(2, ℝ) x₀))
    (ν : Measure (unitAreaLocus A)) [IsProbabilityMeasure ν]
    (hνM : ν (closure (MulAction.orbit SL(2, ℝ) x₀))ᶜ = 0)
    (hU : ∀ s : ℝ, ν.map (fun y => SL2.uSL s • y) = ν)
    (hheight : ∀ N ∈ 𝔐.excludedLoci x₀, ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ j : ℕ,
      ∫⁻ y, 𝔐.height hg hκ N y ∂(ν.map fun y => SL2.aSL (-(j : ℝ)) • y) ≤ C)
    -- (G)/(X) inputs
    (hdich : BackwardMoments.SupportDichotomy g κ A 𝔐 x₀)
    (huniq : BackwardMoments.AffineUnique g κ A x₀ μ)
    (I : StratumInputs 𝔐 μ) (I7 : Sec7Inputs I.G) (hmb : MultBranchInLoci 𝔐 x₀ I.G)
    (hdeck : I.G.DeckPermutesComponents) (J : I.G.RelTransJoint)
    (FI : FlatInputs I.G) (O : ∀ b, 2 * b ≤ I.G.V.N - 2 → OseledetsInput I b)
    (Kc : ℕ → Set (unitAreaLocus A)) (GD : GeomData I) (hΦ : GeomAtlas.PhiLocBdd I.G)
    (Ech : ℕ → Set (unitAreaLocus A))
    (SI : RelFlat.StarInputs I.G ((I.G.V.N - 2) / 2 + I.G.V.r))
    (HL : RelFlat.L114 (relWalkPin hg hκ 𝔐 x₀ ν hheight I FI SI)
      (I.Λ ((I.G.V.N - 2) / 2)))
    (HA : CocyclePinS.RelTailsUp I.G.relCocycle (backwardClass ν)
      (I.Λ ((I.G.V.N - 2) / 2))) (HU : CocyclePinS.ShearTailU I.G ν)
    (hνM' : ν (μ.support)ᶜ = 0)
    (hνC : ∀ᵐ x ∂ν, ∀ q : I.G.Mt, I.G.pr q = x → I.G.comp q ∈ I.G.completeC)
    (lab) (hlab : IsLabelling ν lab)
    (hlabE : ∀ j : ℕ, IsLabelling (ν.map fun y => SL2.aSL (-(j : ℝ)) • y) lab)
    (Fl) (hFl : FlagE I FI ν Kc (Γm I) (Γp I) Fl)
    (HS : RelPrefix58.RelPrefixTail I.G (I.canonFrames FI Fl ((I.G.V.N - 2) / 2)) ν
      (I.Λ ((I.G.V.N - 2) / 2 - 1) - I.Λ ((I.G.V.N - 2) / 2))) (s : ℕ)
    (S : Set (Measure (unitAreaLocus A))) (hSm : MeasurableSet S)
    (hSsub : S ⊆ {η | ((BackwardMoments.IsExceptional id μ η ∧
      I.SecAt (I.gWpos FI Fl (I.Gd57 FI Kc (Γm I) (Γp I) Fl) ((I.G.V.N - 2) / 2) η) η) ∧
      Module.finrank ℝ (I.relStab η) = s) ∧ ¬ I.relStab η = I.G.V.K})
    [hS0 : Fact (ν (lab ⁻¹' S) ≠ 0)] (e : ℕ) (hEe : MeasurableSet (Ech e))
    (γ B : ℝ) (q : ℕ) (hq : 1 ≤ q) (bud : ℝ)
    (D : GeomAtlas.AtlasData I.G lab
      (Sat8Rel.stgPlane I7 GD FI Fl ν lab s ((I.G.V.N - 2) / 2)) (1 + s + (I.G.V.N - 2) / 2))
    (hna : Sat7Rel.SecNoAtom D.toLabelAtlasL.toPlaqueAtlas (stageMeas ν lab S))
    (VP : Sat8Rel.VisitPrem (relWalkPin hg hκ 𝔐 x₀ ν hheight I FI SI)
      (basePin hg hκ 𝔐 x₀ ν hU hheight I FI SI)
      (I.canonFrames FI Fl ((I.G.V.N - 2) / 2)))
    -- the loss of the good blocks, fixed first
    (εb : ℝ≥0∞) (hεb : εb < ENNReal.ofReal bud)
    -- the compact set that the patches cover, fixed before the cubes
    (Cr : Set (unitAreaLocus A))
    (hCr : Sat13Rel.RegCpt I.G ν lab S ((ENNReal.ofReal bud - εb) / 6) Cr)
    -- (G) the return charts of Lemma 5.7 (hypothesis `hDiag` of `backward_moment_criterion_top38`)
    (hDg : FlagFlow.DiagCharts I FI Fl Kc (Γm I) (Γp I))
    -- (G) the linear coordinates of `y^⊥` are bounded over compact sets
    (hι : Sat10Inc.SecIotaBdd I.G)
    -- (G/C) the marked section is regular (a premise of the clause)
    (hreg : Sat9Sec.SecReg I.G)
    -- (D) the first direction of the cubes is `y`, proved for the constructed atlas
    (hfst : Rel24.FirstY D (fun _ => ⊤) ν S)
    (Hr : ∀ (hF : Rel24.StageFacts D (fun _ => ⊤) ν S
      (I.canonFrames FI Fl ((I.G.V.N - 2) / 2)) s ((ENNReal.ofReal bud - εb) / 6) Cr) (Kr)
          (L : Set I.G.Mt) (Gs : Set
      (unitAreaLocus A))
      (hKr : Sat12Rel.RegRet D.toLabelAtlasL.toPlaqueAtlas Kr L) (hGs : MeasurableSet Gs)
      (_ : Gs ⊆ I.G.good) (Cx Cy : ℝ), 0 ≤ Cx → 0 ≤ Cy →
      (∀ (K : DiscreteConstants) (hd : K.d = I.G.V.dV) (j : ℕ) ω,
        PlaqueAtlasT.earlyPt D.toLabelAtlasL.toPlaqueAtlas j ω ∈ Kr →
        eucl (coneMatK I.G D.toLabelAtlasL.toPlaqueAtlas hd
          (PlaqueAtlasT.earlyPt D.toLabelAtlasL.toPlaqueAtlas j ω).1 *ᵥ
            srcCone I.G D.toLabelAtlasL.toPlaqueAtlas j ω) ≤ Cx ∧
        eucl (omK I.G hd *ᵥ rowCast I.G hd (labRow I.G D.toLabelAtlasL.toPlaqueAtlas
          (PlaqueAtlasT.earlyPt D.toLabelAtlasL.toPlaqueAtlas j ω).1)) ≤ Cy ∧
        eucl (rowCast I.G hd (labRow I.G D.toLabelAtlasL.toPlaqueAtlas
          (PlaqueAtlasT.earlyPt D.toLabelAtlasL.toPlaqueAtlas j ω).1)) ≤ Cy) →
      ∀ cI : ℝ≥0∞, cI ≠ ⊤ → ∀ (cG aG RG δ : ℝ) (pidx : D.toLabelAtlasL.toPlaqueAtlas.𝒜 → ℕ),
      0 < aG → 0 ≤ RG → 0 < δ → Measurable pidx → (Set.range pidx).Finite →
      ∃ (PD : Rel24.PatchAsk D (fun _ => ⊤) ν S ((ENNReal.ofReal bud - εb) / 6) Cr
          (Sat11Rel.plane57 hDg
            (@gap_Γ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ I hμ.isProbabilityMeasure)
            (le_refl ((I.G.V.N - 2) / 2))) s hF.lo)
        (_ : PD.CodeTie pidx δ PD.C.cr),
            ∃ εg εS : ℝ≥0∞,
      εg ≠ 0 ∧ εS ≠ 0 ∧ ∀ (CS₀ Cl₀ : ℝ), 0 ≤ CS₀ → 0 ≤ Cl₀ →
      ∀ (Gr : Sat10Rel.StageGraph (I.relModelInOf I7 hdeck hμ herg J) ν lab S εg)
        (Kr₂) (L₂ : Set I.G.Mt)
        (hKr₂ : Sat10Rel.CptRet D.toLabelAtlasL.toPlaqueAtlas Kr₂ L₂),
        (∀ N : ℕ, ∑ j ∈ Finset.Icc 1 N, stageMeas ν lab S
          (PlaqueAtlasT.earlyPt D.toLabelAtlasL.toPlaqueAtlas j ⁻¹' Kr₂)ᶜ ≤ N * εg) →
      ∀ Cy₂ : ℝ, 0 ≤ Cy₂ → (∀ (K : DiscreteConstants) (hd : K.d = I.G.V.dV), ∀ y ∈ Kr₂,
        eucl (rowCast I.G hd (labRow I.G D.toLabelAtlasL.toPlaqueAtlas y.1)) ≤ Cy₂) →
      ∃ K : DiscreteConstants,
        K.m = (I.G.V.N - 2) / 2 + s ∧ K.B = B ∧ K.q = q ∧ ∃ (hd : K.d = I.G.V.dV)
          (Bg : StageGoodBlocks.GoodBridge
            (rateSetting hg hκ 𝔐 x₀ μ hμ herg hsupp ν hheight hdich huniq I FI O)
            D.toLabelAtlasL.toPlaqueAtlas hd (stageMeas ν lab S)) (εI Cm : ℝ),
          Bg.kb = (I.G.V.N - 2) / 2 ∧ Bg.kr = (I.G.V.N - 2) / 2 ∧ 0 < εI ∧ 2 * Bg.δK < εb ∧
          ∀ᶠ h : ℕ in atTop,
          Nonempty (Rel24.RelRest I (I.relModelInOf I7 hdeck hμ herg J)
            D.toLabelAtlasL.toPlaqueAtlas ν hνM' hνC lab
            (labelData_of_isLabelling ν hU lab hlab) S hSm
            (Ech e) K (RelDirections.relIncRate ((I.G.V.N - 2) / 2) s I.Λ)
            (I.Λ ((I.G.V.N - 2) / 2)) (I.Λ ((I.G.V.N - 2) / 2)) γ bud h s
            εb εI (Real.exp Bg.Cr)
            (I.Λ ((I.G.V.N - 2) / 2)) Cm (relWalkPin hg hκ 𝔐 x₀ ν hheight I FI SI)
            (I.Λ ((I.G.V.N - 2) / 2)) HL (basePin hg hκ 𝔐 x₀ ν hU hheight I FI SI) HA HU
            (I.canonFrames FI Fl ((I.G.V.N - 2) / 2))
            (I.Λ ((I.G.V.N - 2) / 2 - 1) - I.Λ ((I.G.V.N - 2) / 2)) HS
            (fun _ hη => (hSsub hη).2) (fun _ hη => (hSsub hη).1.2) rfl
            (CocyclePinS.canonFrames_hPSm I FI ν Fl hFl.1)
            (CocyclePinS.canonFrames_hPSi I FI Fl) VP hna rfl
            hd hEe hKr.cptRet.meas hGs (PD.pt hF hνM' hνC hna I7
              (labelData_of_isLabelling ν hU lab hlab))
            (PD.pts hF x₀)
            (Sat11Rel.plane57 hDg (@gap_Γ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ I
              hμ.isProbabilityMeasure)
              le_rfl)
            ((PD.pt hF hνM' hνC hna I7
              (labelData_of_isLabelling ν hU lab hlab)).shareR bud εb)
            ((PD.pt hF hνM' hνC hna I7
              (labelData_of_isLabelling ν hU lab hlab)).shareF bud εb) Gr hKr₂.meas Cx Cy Cy₂ cI cG
            aG RG εS CS₀ Cl₀ PD.C.cr
            (Rel24.Nrem (1 + s + (I.G.V.N - 2) / 2) pidx δ PD.Kp))) :
    ∃ K : DiscreteConstants,
        K.m = (I.G.V.N - 2) / 2 + s ∧ K.B = B ∧ K.q = q ∧ ∃ (hd : K.d = I.G.V.dV)
          (Bg : StageGoodBlocks.GoodBridge
            (rateSetting hg hκ 𝔐 x₀ μ hμ herg hsupp ν hheight hdich huniq I FI O)
            D.toLabelAtlasL.toPlaqueAtlas hd (stageMeas ν lab S)) (εb : ℝ≥0∞) (εI Cm : ℝ),
          Bg.kb = (I.G.V.N - 2) / 2 ∧ Bg.kr = (I.G.V.N - 2) / 2 ∧ 0 < εI ∧ 2 * Bg.δK < εb ∧
          ∀ᶠ h : ℕ in atTop,
          Nonempty (Rel24.StageRelIn24 I (I.relModelInOf I7 hdeck hμ herg J)
            D.toLabelAtlasL.toPlaqueAtlas ν hνM' hνC lab
            (labelData_of_isLabelling ν hU lab hlab) S hSm
            (Ech e) K (RelDirections.relIncRate ((I.G.V.N - 2) / 2) s I.Λ)
            (I.Λ ((I.G.V.N - 2) / 2)) (I.Λ ((I.G.V.N - 2) / 2)) γ bud h s
            εb εI (Real.exp Bg.Cr)
            (I.Λ ((I.G.V.N - 2) / 2)) Cm (relWalkPin hg hκ 𝔐 x₀ ν hheight I FI SI)
            (I.Λ ((I.G.V.N - 2) / 2)) HL (basePin hg hκ 𝔐 x₀ ν hU hheight I FI SI) HA HU
            (I.canonFrames FI Fl ((I.G.V.N - 2) / 2))
            (I.Λ ((I.G.V.N - 2) / 2 - 1) - I.Λ ((I.G.V.N - 2) / 2)) HS
            (fun _ hη => (hSsub hη).2) (fun _ hη => (hSsub hη).1.2) rfl
            (CocyclePinS.canonFrames_hPSm I FI ν Fl hFl.1)
            (CocyclePinS.canonFrames_hPSi I FI Fl) VP hna rfl) := by
  have hfacts : ∀ᵐ ζ ∂ν, lab ζ ∈ S → ∀ j : ℕ, Sat10Inc.LabFacts I lab
      (Sat8Rel.stgPlane I7 GD FI Fl ν lab s ((I.G.V.N - 2) / 2)) (1 + s + (I.G.V.N - 2) / 2)
      (Sat10Inc.bwd j (lab ζ)) :=
    (Sat10Inc.ae_labFacts_stgPlane I7 GD hFl.1.1 hU hlab hlabE hDg
      (@gap_Γ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ I hμ.isProbabilityMeasure) hFl.2.2 hνC
      (s := s) le_rfl (Sat8Rel.stage_dim_le I (Fact.out (p := ν (lab ⁻¹' S) ≠ 0))
        (fun _ hη => (hSsub hη).1.2) le_rfl)).mono
      fun ζ h hζ => h (hSsub hζ).1.1.2 (hSsub hζ).1.2
  -- the planes of the atlas contain the second row and are transported by the block matrices
  -- (tex 2457–2490, 2821, 3719–3721)
  have hrows : ∀ᵐ ω ∂(stageMeas ν lab S), ω ∈ Rel24.RowSet I.G (Sat10Inc.atl D fun _ => ⊤) := by
    refine ae_all_iff.2 fun j => ?_
    filter_upwards [ae_stageMeas_of_ae ν (S := S) (lab := lab)
      (Sat13Rel.ae_row_mem I7 GD FI ν hFl.1.1 hU hlabE hlab Kc (Γm I) (Γp I) hDg
        (@gap_Γ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ I hμ.isProbabilityMeasure) hFl.2.2 hνC
        (s := s) le_rfl (Sat8Rel.stage_dim_le I (Fact.out (p := ν (lab ⁻¹' S) ≠ 0))
          (fun _ hη => (hSsub hη).1.2) le_rfl) D (fun _ => ⊤) j),
      ae_stageMeas_lab_mem ν hlab.1 hSm] with ω h1 h2 hi
    exact h1 (hSsub h2).1.2 hi
  have hTr : ∀ᵐ ω ∂(stageMeas ν lab S), ω ∈ Rel24.TrSet I.G (Sat10Inc.atl D fun _ => ⊤) ∩
      Rel24.RowSet I.G (Sat10Inc.atl D fun _ => ⊤) := by
    filter_upwards [ae_stageMeas_of_ae ν (S := S) (lab := lab)
      (Sat13Rel.ae_trSet I7 GD FI ν hFl.1.1 hU hlab hlabE Kc (Γm I) (Γp I) hDg
        (@gap_Γ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ I hμ.isProbabilityMeasure) hFl.2.2 hνC
        (s := s) le_rfl (Sat8Rel.stage_dim_le I (Fact.out (p := ν (lab ⁻¹' S) ≠ 0))
          (fun _ hη => (hSsub hη).1.2) le_rfl) D fun _ => ⊤),
      ae_stageMeas_lab_mem ν hlab.1 hSm, hrows] with ω h1 h2 h3
    exact ⟨h1 (hSsub h2).1.2, h3⟩
  -- the form on the planes has rank two (tex 4913–4917)
  have hTr2 : ∀ᵐ ω ∂(stageMeas ν lab S), ω ∈ (Rel24.TrSet I.G (Sat10Inc.atl D fun _ => ⊤) ∩
      Rel24.RowSet I.G (Sat10Inc.atl D fun _ => ⊤)) ∩
        Sat14Rel.RankSet I.G (Sat10Inc.atl D fun _ => ⊤) := by
    filter_upwards [hTr, ae_stageMeas_of_ae ν (S := S) (lab := lab)
      (Sat14Rel.ae_rankSet I7 GD FI ν hFl.1.1 hU hlabE hlab Kc (Γm I) (Γp I) hDg
        (@gap_Γ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ I hμ.isProbabilityMeasure) hFl.2.2 hνC
        (s := s) (Sat8Rel.stage_dim_le I (Fact.out (p := ν (lab ⁻¹' S) ≠ 0))
          (fun _ hη => (hSsub hη).1.2) le_rfl) D fun _ => ⊤),
      ae_stageMeas_lab_mem ν hlab.1 hSm] with ω h1 h2 h3
    exact ⟨h1, h2 (hSsub h3).1.2⟩
  -- the planes from the earlier points, regular points of Lemma 5.7 (tex 4497, 4872–4874)
  have hPln : ∀ᵐ ω ∂(stageMeas ν lab S), ω ∈ Rel24.RowSet I.G (Sat10Inc.atl D fun _ => ⊤) ∧
      ω ∈ Sat14Rel.RankSet I.G (Sat10Inc.atl D fun _ => ⊤) ∧
      ω ∈ Sat14Rel.PlnSet I.G (I.canonFrames FI Fl ((I.G.V.N - 2) / 2)) (Sat11Rel.plane57 hDg
        (@gap_Γ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ I hμ.isProbabilityMeasure)
        (le_refl ((I.G.V.N - 2) / 2))).R s (Sat10Inc.atl D fun _ => ⊤) := by
    filter_upwards [hTr2, ae_stageMeas_of_ae ν (S := S) (lab := lab)
      (Sat14Rel.ae_plnSet I7 GD FI ν hFl.1.1 hU hlabE hlab Kc (Γm I) (Γp I) hDg
        (@gap_Γ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ I hμ.isProbabilityMeasure) hFl.2.2
        (ae_good_of_heights hg hκ 𝔐 x₀ hsupp I.G hmb
          (BackwardMoments.lociCountable hg hκ 𝔐) ν hνM hheight) hνC
        (s := s) (Sat8Rel.stage_dim_le I (Fact.out (p := ν (lab ⁻¹' S) ≠ 0))
          (fun _ hη => (hSsub hη).1.2) le_rfl) D fun _ => ⊤),
      ae_stageMeas_lab_mem ν hlab.1 hSm] with ω h1 h2 h3
    exact ⟨h1.1.2, h1.2, h2 (hSsub h3).1.2⟩
  -- the stabilizer of the label lies in the planes from the earlier points (tex 4497)
  have hStb : ∀ᵐ ω ∂(stageMeas ν lab S), ∀ j : ℕ,
      PlaqueAtlasT.earlyPt (Sat10Inc.atl D fun _ => ⊤) j ω ∈
        PlaqueAtlasT.hitReg (Sat10Inc.atl D fun _ => ⊤) j →
      I.relStab (lab ω) ≤ LinearMap.range (StageIncV3.coneV I.G (Sat10Inc.atl D fun _ => ⊤)
        (PlaqueAtlasT.earlyPt (Sat10Inc.atl D fun _ => ⊤) j ω).1.2) := by
    filter_upwards [ae_stageMeas_of_ae ν (S := S) (lab := lab)
      (Sat14Rel.ae_relStab_le I7 GD FI ν hFl.1.1 hU hlabE hlab Kc (Γm I) (Γp I) hDg
        (@gap_Γ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ I hμ.isProbabilityMeasure) hFl.2.2
        (ae_good_of_heights hg hκ 𝔐 x₀ hsupp I.G hmb
          (BackwardMoments.lociCountable hg hκ 𝔐) ν hνM hheight) hνC
        (s := s) (Sat8Rel.stage_dim_le I (Fact.out (p := ν (lab ⁻¹' S) ≠ 0))
          (fun _ hη => (hSsub hη).1.2) le_rfl) D fun _ => ⊤),
      ae_stageMeas_lab_mem ν hlab.1 hSm] with ω h2 h3
    exact h2 (hSsub h3).1.2
  have hF : Rel24.StageFacts D (fun _ => ⊤) ν S
      (I.canonFrames FI Fl ((I.G.V.N - 2) / 2)) s ((ENNReal.ofReal bud - εb) / 6) Cr :=
    { dim := by omega
      dimV := by
        have h1 := I.dV_eq
        have h2 := I.finrank_K
        obtain ⟨k, hk⟩ := I.even_dimB
        omega
      meas := hSm
      facts := hfacts
      label := fun C hC => ae_stageMeas_of_ae ν (mem_ae_iff.2
        (DiscreteBuilder24.lblG0_compl_null (C := C) (by
          rw [hC]; exact Sat6Labels.hlblS_of_earlier hlab hlabE D.toLabelAtlasL)))
      prob := hlab.2.mono fun _ h => h.1
      cov := hCr
      frames := fun Y => (gramDet_pos_iff _).2 (CocyclePinS.canonFrames_hPSi I FI Fl Y)
      mPS := CocyclePinS.canonFrames_hPSm I FI ν Fl hFl.1
      row := fun j => by
        filter_upwards [hrows] with ω h1 hi
        exact Sat13Rel.mem_colSp_of_rows _ hi (h1 j hi)
      good := ae_stageMeas_of_ae ν (ae_good_of_heights hg hκ 𝔐 x₀ hsupp I.G hmb
        (BackwardMoments.lociCountable hg hκ 𝔐) ν hνM hheight)
      first := hfst
      src := by
        have := VP.prob
        have h1 : ∀ J : ℕ, ∀ᵐ ω ∂(stageMeas ν lab S), Sat9Rel.FlagAt I.G
            (I.canonFrames FI Fl ((I.G.V.N - 2) / 2)) J (SL2.aSL (-(J : ℝ)) • ω) := fun J =>
          ae_stageMeas_of_ae ν (VP.flag J)
        filter_upwards [ae_all_iff.2 h1, hPln] with ω h2 h3
        exact ⟨h2, fun j hj => ⟨mem_univ _, (h3.2.2 j hj).2⟩⟩
      lo := have := hμ.isProbabilityMeasure; Sat15Rel.srcLo_of HS VP.HI VP.LT (Cd := (ν (lab ⁻¹'
          S))⁻¹)
        (ENNReal.inv_ne_top.2 (Fact.out : ν (lab ⁻¹' S) ≠ 0)) (stageMeas_le ν)
        (by
          rcases Nat.eq_zero_or_pos ((I.G.V.N - 2) / 2) with h0 | h0
          · exact Or.inr h0
          · have h1 := L57R.Λ_lt_succ I (l := (I.G.V.N - 2) / 2 - 1) (by omega)
            rw [Nat.sub_add_cancel h0] at h1
            exact Or.inl (by linarith)) (Sat11Com.sysLB hg hκ 𝔐 hμ herg) I.shear }
  have hrate : RelDirections.relIncRate ((I.G.V.N - 2) / 2) s I.Λ ≤
      ((1 + s + (I.G.V.N - 2) / 2 + 1 : ℕ) : ℝ) + I.Λ ((I.G.V.N - 2) / 2) := by
    rw [RelDirections.relIncRate]; push_cast; linarith
  obtain ⟨K, hd, εI, Cret, Cm, ⟨h1, h2, h3, Bg, h4, h5, h6, h7, rfl⟩, hev⟩ :=
    Rel24.exists_relStage I (I.relModelInOf I7 hdeck hμ herg J) D.toLabelAtlasL.toPlaqueAtlas ν
      hνM' hνC lab (labelData_of_isLabelling ν hU lab hlab) S hSm (Ech e)
      (RelDirections.relIncRate ((I.G.V.N - 2) / 2) s I.Λ) (I.Λ ((I.G.V.N - 2) / 2))
      (I.Λ ((I.G.V.N - 2) / 2)) γ bud s εb (I.Λ ((I.G.V.N - 2) / 2))
      (relWalkPin hg hκ 𝔐 x₀ ν hheight I FI SI) (I.Λ ((I.G.V.N - 2) / 2)) HL
      (basePin hg hκ 𝔐 x₀ ν hU hheight I FI SI) HA HU (I.canonFrames FI Fl ((I.G.V.N - 2) / 2))
      (I.Λ ((I.G.V.N - 2) / 2 - 1) - I.Λ ((I.G.V.N - 2) / 2)) HS
      (fun _ hη => (hSsub hη).2) (fun _ hη => (hSsub hη).1.2) rfl
      (CocyclePinS.canonFrames_hPSm I FI ν Fl hFl.1) (CocyclePinS.canonFrames_hPSi I FI Fl) VP hna
      rfl hg hκ x₀ hU hlab
      (fun ε hε => Sat12Com.exists_cptRet_reg_good hg hκ 𝔐 x₀ hμ herg hsupp hdich huniq ν hνM hU
        hheight hνC (ae_good_of_heights hg hκ 𝔐 x₀ hsupp I.G hmb
          (BackwardMoments.lociCountable hg hκ 𝔐) ν hνM hheight) hreg _
        (D.plaqueProper hΦ GD.sec_bdd _) lab S hε)
      (I.ae_label_backward_generic_Cb FI hg hκ x₀ hμ herg hsupp hdich huniq hmb ν hνM hU hheight
        lab hlab)
      (fun _ hη => (hSsub hη).1.1.1) GD.sec_bdd (D.plaqueProper hΦ GD.sec_bdd _)
      (ae_good_of_heights hg hκ 𝔐 x₀ hsupp I.G hmb
        (BackwardMoments.lociCountable hg hκ 𝔐) ν hνM hheight) hheight hEe hεb
      (Sat11Rel.plane57 hDg (@gap_Γ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ I hμ.isProbabilityMeasure)
        le_rfl)
      ((Rel24.TrSet I.G (Sat10Inc.atl D fun _ => ⊤) ∩ Rel24.RowSet I.G
          (Sat10Inc.atl D fun _ => ⊤)) ∩ Sat14Rel.RankSet I.G (Sat10Inc.atl D fun _ => ⊤)) hTr2
      (Rel24.PatTie D (fun _ => ⊤) ν S (Sat11Rel.plane57 hDg
        (@gap_Γ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ I hμ.isProbabilityMeasure) le_rfl) hF hνM' hνC
        hna I7 (labelData_of_isLabelling ν hU lab hlab))
      (fun K hd εI Cret Cm => K.m = (I.G.V.N - 2) / 2 + s ∧ K.B = B ∧ K.q = q ∧
        ∃ Bg : StageGoodBlocks.GoodBridge
            (rateSetting hg hκ 𝔐 x₀ μ hμ herg hsupp ν hheight hdich huniq I FI O)
            D.toLabelAtlasL.toPlaqueAtlas hd (stageMeas ν lab S),
          Bg.kb = (I.G.V.N - 2) / 2 ∧ Bg.kr = (I.G.V.N - 2) / 2 ∧ 0 < εI ∧ 2 * Bg.δK < εb ∧
          Cret = Real.exp Bg.Cr)
      (fun _ _ _ _ _ h => h.1)
      (Sat8Rel.stage_dim_le I (Fact.out (p := ν (lab ⁻¹' S) ≠ 0))
        (fun _ hη => (hSsub hη).1.2) le_rfl)
      (by
        rintro _ _ _ _ _ ⟨Q, rfl, -, -⟩
        exact Q.partOk hF hνM' hνC hna I7 _)
      (by
        rintro _ _ _ _ _ ⟨Q, rfl, hT, -⟩
        rw [← hT.hcr]
        exact Q.realOk hF hνM' hνC hna I7 _ hPln)
      (fun _ hd hKm ω hω => Sat14Rel.radF_spec hKm hω.1.2 hω.2)
      rfl
      (fun h2 => by
        have := hμ.isProbabilityMeasure
        have h1 := L57R.Λ_lt_succ I (l := (I.G.V.N - 2) / 2 - 1) (by omega)
        rw [Nat.sub_add_cancel (by omega)] at h1
        linarith)
      (Rel24.exists_incConst I (I.relModelInOf I7 hdeck hμ herg J) _ D ν
        hνM' hνC (labelData_of_isLabelling ν hU lab hlab) S hSm (Ech e)
        (RelDirections.relIncRate ((I.G.V.N - 2) / 2) s I.Λ) (I.Λ ((I.G.V.N - 2) / 2))
        (I.Λ ((I.G.V.N - 2) / 2)) γ bud s εb (I.Λ ((I.G.V.N - 2) / 2))
        (relWalkPin hg hκ 𝔐 x₀ ν hheight I FI SI) (I.Λ ((I.G.V.N - 2) / 2)) HL
        (basePin hg hκ 𝔐 x₀ ν hU hheight I FI SI) HA HU
        (I.canonFrames FI Fl ((I.G.V.N - 2) / 2))
        (I.Λ ((I.G.V.N - 2) / 2 - 1) - I.Λ ((I.G.V.N - 2) / 2)) HS
        (fun _ hη => (hSsub hη).2) (fun _ hη => (hSsub hη).1.2) rfl
        (CocyclePinS.canonFrames_hPSm I FI ν Fl hFl.1) (CocyclePinS.canonFrames_hPSi I FI Fl) VP
        hna hEe _ I7 GD hι hfacts hrate rfl)
      (fun Kr L Gs C₀ hKr hGs hGg hGC hC₀ hGT => Rel24.exists_gridTie I
        (I.relModelInOf I7 hdeck hμ herg J) _ D ν
        hνM' hνC (labelData_of_isLabelling ν hU lab hlab) S hSm (Ech e)
        (RelDirections.relIncRate ((I.G.V.N - 2) / 2) s I.Λ) (I.Λ ((I.G.V.N - 2) / 2))
        (I.Λ ((I.G.V.N - 2) / 2)) γ bud s εb (I.Λ ((I.G.V.N - 2) / 2))
        (relWalkPin hg hκ 𝔐 x₀ ν hheight I FI SI) (I.Λ ((I.G.V.N - 2) / 2)) HL
        (basePin hg hκ 𝔐 x₀ ν hU hheight I FI SI) HA HU
        (I.canonFrames FI Fl ((I.G.V.N - 2) / 2))
        (I.Λ ((I.G.V.N - 2) / 2 - 1) - I.Λ ((I.G.V.N - 2) / 2)) HS
        (fun _ hη => (hSsub hη).2) (fun _ hη => (hSsub hη).1.2) rfl
        (CocyclePinS.canonFrames_hPSm I FI ν Fl hFl.1) (CocyclePinS.canonFrames_hPSi I FI Fl) VP
        hna hEe _ (Sat11Com.sysLB hg hκ 𝔐 hμ herg) I7 hι rfl hF GD.sec_bdd
        Kr L Gs C₀ hKr hGs hGg hGC hC₀ (hGT.trans inter_subset_left))
      (fun Kr L Gs hKr hGs hGg Cx Cy hx hy hb cI hcI cG aG RG δ pidx g1 g2 g3 g4 g5 => by
        obtain ⟨PD, hPc, εg, εS, h0, h0', H⟩ := Hr hF Kr L Gs hKr hGs hGg Cx Cy hx hy hb cI hcI
          cG aG RG δ
          pidx g1 g2 g3 g4 g5
        refine ⟨PD.pt hF hνM' hνC hna I7 (labelData_of_isLabelling ν hU lab hlab),
          PD.C.cr, _, ⟨PD, rfl, hPc, rfl⟩, PD.pts hF x₀,
          PD.decOk hF (CocyclePinS.canonFrames_hPSm I FI ν Fl hFl.1) hνM' hνC hna I7 _
            (hPln.mono fun _ h => h.2.2) hStb, εg, εS, h0, h0', fun
            CS₀ Cl₀ k1 k2 Gr Kr₂ L₂ hKr₂ hl Cy₂ hy₂ hb₂ => ?_⟩
        obtain ⟨K, h1, h2, h3, hd, Bg, εI, Cm, h4, h5, h6, h7, hev⟩ := H CS₀ Cl₀ k1 k2 Gr Kr₂ L₂
          hKr₂ hl Cy₂ hy₂ hb₂
        exact ⟨K, hd, εI, _, Cm, by omega, ⟨h1, h2, h3, Bg, h4, h5, h6, h7, rfl⟩, hev⟩)
  exact ⟨K, h1, h2, h3, hd, Bg, εb, εI, Cm, h4, h5, h6, h7, hev⟩

end Thm18
end RationalBilliards
