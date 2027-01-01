/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec11_Relative.TerminalCutoff
import RationalBilliards.MarkedCover.RegularSectionForLaw
import RationalBilliards.Sec11_Relative.PatchesExist

/-!
# The relative stages of Theorem 1.10

`Thm18.hgeomRel_holds`: for all large block lengths the relative stage of Proposition 11.1 exists
(tex 4503–4512, proof 4514–4951), with the constants chosen as in tex 4056–4057, 4784–4785,
4886–4891, 4904–4905 and 4927–4936.
-/

open MeasureTheory Set Filter Matrix ProbabilityTheory
open scoped ENNReal NNReal MatrixGroups CompactlySupported Topology BoundedContinuousFunction

namespace RationalBilliards
namespace Thm18

open Dynamics Moduli Centered LabelMeas Units2 SectionToBox StratumDisc2 DiscreteAssembly
open StratumCharts PlaqueLabel StratumInputs

section Clause
open Module

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ} [hS : IsAbelianStratum g κ A]

open StratumInputs Top10 in
open StratumRel RelDirections StageRelV6 StageRelV7 in
set_option maxHeartbeats 1600000 in
-- the terms of the clause are large
/-- **The relative stages of Proposition 11.1 exist for all large block lengths**, see the module
docstring -/
theorem hgeomRel_holds (hg : 2 ≤ g) (hκ : ∀ i, 1 ≤ κ i)
    (𝔐 : SurfaceModel g κ A) [𝔐.CoverFacts] (x₀ : unitAreaLocus A) (μ : Measure (unitAreaLocus A))
    (hμ : IsAffineInvariantMeasure (abelianPeriodDim g m) A μ)
    (herg : ErgodicSMul SL(2, ℝ) (unitAreaLocus A) μ)
    (hsupp : μ.support = closure (MulAction.orbit SL(2, ℝ) x₀))
    (ν : Measure (unitAreaLocus A)) [IsProbabilityMeasure ν]
    (hνM : ν (closure (MulAction.orbit SL(2, ℝ) x₀))ᶜ = 0)
    (hU : ∀ s : ℝ, ν.map (fun y => SL2.uSL s • y) = ν)
    (hheight : ∀ N ∈ 𝔐.excludedLoci x₀, ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ j : ℕ,
      ∫⁻ y, 𝔐.height hg hκ N y ∂(ν.map fun y => SL2.aSL (-(j : ℝ)) • y) ≤ C)
    (I : StratumInputs 𝔐 μ) (I7 : Sec7Inputs I.G) (hmb : MultBranchInLoci 𝔐 x₀ I.G)
    (hdeck : I.G.DeckPermutesComponents) (J : I.G.RelTransJoint)
    -- (G) the coordinates of `y^⊥` are isometric; a theorem for the constructed cover
    (hιs : Sat11Mix.SecIso I.G)
    -- (D) the unused value of the component index (tex 2889–2890); a theorem for the constructed
    -- cover (`Sat9Top.CoverCore.spare`)
    (hsp : ∃ b₀ : I.G.Cmp, b₀ ∉ I.G.completeC)
    (FI : FlatInputs I.G) (Kc : ℕ → Set (unitAreaLocus A)) (GD : GeomData I)
    (SI : RelFlat.StarInputs I.G ((I.G.V.N - 2) / 2 + I.G.V.r)) :
    Sat15Com.SecRegAt I.G ν → GeomAtlas.PhiLocBdd I.G → Sat10Inc.SecIotaBdd I.G →
      ∃ Ech : ℕ → Set (unitAreaLocus A), ν (⋃ k, Ech k)ᶜ = 0 ∧
      ∀ (HL : RelFlat.L114 (relWalkPin hg hκ 𝔐 x₀ ν hheight I FI SI)
        (I.Λ ((I.G.V.N - 2) / 2)))
      (HA : CocyclePinS.RelTailsUp I.G.relCocycle (backwardClass ν)
        (I.Λ ((I.G.V.N - 2) / 2))) (HU : CocyclePinS.ShearTailU I.G ν)
      (hνM' : ν (μ.support)ᶜ = 0)
      (hνC : ∀ᵐ x ∂ν, ∀ q : I.G.Mt, I.G.pr q = x → I.G.comp q ∈ I.G.completeC),
      ∀ lab (hlab : IsLabelling ν lab)
        (_ : ∀ j : ℕ, IsLabelling (ν.map fun y => SL2.aSL (-(j : ℝ)) • y) lab)
        Fl (hFl : FlagE I FI ν Kc (Γm I) (Γp I) Fl),
      ∀ HS : RelPrefix58.RelPrefixTail I.G (I.canonFrames FI Fl ((I.G.V.N - 2) / 2)) ν
        (I.Λ ((I.G.V.N - 2) / 2 - 1) - I.Λ ((I.G.V.N - 2) / 2)), ∀ s,
      ∀ (S : Set (Measure (unitAreaLocus A))) (hSm : MeasurableSet S)
        (hSsub : S ⊆ {η | ((BackwardMoments.IsExceptional id μ η ∧
          I.SecAt (I.gWpos FI Fl (I.Gd57 FI Kc (Γm I) (Γp I) Fl) ((I.G.V.N - 2) / 2) η) η) ∧
          Module.finrank ℝ (I.relStab η) = s) ∧ ¬ I.relStab η = I.G.V.K})
        (_ : Fact (ν (lab ⁻¹' S) ≠ 0))
        (e : ℕ), stageMeas ν lab S (Ech e) ≠ 0 →
      -- the atlas comes after the stage set and its positive mass (tex 2295–2305): asked for every
      -- `s` it would be contradictory at `s = dim V` the atlas is **constructed**
      -- (`Sat8Rel.stageAtlas`, over the Borel form `Sat8Rel.stgPlane` of the stage planes `gWpos`,
      -- `Sat8Rel.ae_stgPlane_eq_gWpos`); its data are (G) an incomplete component `b₀`, the junk
      -- value (tex 2889-2890; here `K ≠ 0`), and (C) the side `L > 0` of the cubes (tex 2942)
      ∀ γ > 0, ∃ (B : ℝ) (q : ℕ), ∀ bud > 0,
      -- the loss of the good blocks, then one compact set of small loss, whose cubes the
      -- patches have to cover ("A finite family suffices on the retained compact sets", tex
      -- 2954-2955); it exists (`Sat13Rel.exists_regCpt`, used at the top) and comes before the
      -- cubes
      ∃ εb : ℝ≥0∞, 0 < εb ∧ εb < ENNReal.ofReal bud ∧ ∀ Cr : Set (unitAreaLocus A),
        Sat13Rel.RegCpt I.G ν lab S ((ENNReal.ofReal bud - εb) / 6) Cr →
      -- the atlas (the cubes) after the budget ("Choose the compact bounds and
      -- coarse patches to meet their share of this budget", tex 4056; cubes, tex 2942-2956)
      ∃ D : GeomAtlas.AtlasData I.G lab
        (Sat8Rel.stgPlane I7 GD FI Fl ν lab s ((I.G.V.N - 2) / 2)) (1 + s + (I.G.V.N - 2) / 2),
      (∃ (b₀ : I.G.Cmp) (hb₀ : b₀ ∉ I.G.completeC) (L : ℝ) (hL : 0 < L),
        D = Sat8Rel.stageAtlas I7 GD FI ν s ((I.G.V.N - 2) / 2) hFl.1.1 hlab.1
          (Sat8Rel.stage_dim_le I (Fact.out (p := ν (lab ⁻¹' S) ≠ 0))
            (fun _ hη => (hSsub hη).1.2) le_rfl) b₀ hb₀ L hL) ∧
        -- a premise, proved at the top (`Sat8Rel.secNoAtom_stageAtlas`)
      ∀ (hna : Sat7Rel.SecNoAtom D.toLabelAtlasL.toPlaqueAtlas (stageMeas ν lab S))
        -- a premise, proved at the top
        (VP : Sat8Rel.VisitPrem (relWalkPin hg hκ 𝔐 x₀ ν hheight I FI SI)
          (basePin hg hκ 𝔐 x₀ ν hU hheight I FI SI)
          (I.canonFrames FI Fl ((I.G.V.N - 2) / 2)))
        -- what the constructions of `hgeomRel_tail` ask (`Sec11_Relative/StagesLargeBlocks.lean`):
        -- the
        -- loss of the good blocks, then for a compact restriction over regular points of the
        -- section
        -- (over a cut of the section `RelRest` is contradictory) the patches and their
        -- ties
        -- (tex 4056), then for a compact terminal graph the constants (tex 4890-4891), then the
        -- rest of the builder for all large `h`; `hDg` (Lemma 5.7) is a premise, proved at the top
        (hDg : FlagFlow.DiagCharts I FI Fl Kc (Γm I) (Γp I)),
      1 ≤ q ∧ ∃ hEe : MeasurableSet (Ech e),
      ∀ (hF : Rel24.StageFacts D (fun _ => ⊤) ν S (I.canonFrames FI Fl ((I.G.V.N - 2) / 2)) s
        ((ENNReal.ofReal bud - εb) / 6) Cr)
      (Kr) (L : Set I.G.Mt) (Gs : Set (unitAreaLocus A))
      (hKr : Sat12Rel.RegRet D.toLabelAtlasL.toPlaqueAtlas Kr L) (hGs : MeasurableSet Gs)
      (_ : Gs ⊆ I.G.good) (Cx Cy : ℝ), 0 ≤ Cx → 0 ≤ Cy →
      (∀ (K : DiscreteConstants) (hd : K.d = I.G.V.dV) (j : ℕ) ω,
        StageChartsV2.PlaqueAtlasT.earlyPt D.toLabelAtlasL.toPlaqueAtlas j ω ∈ Kr →
        eucl (StageGoodBlocks.coneMatK I.G D.toLabelAtlasL.toPlaqueAtlas hd
          (StageChartsV2.PlaqueAtlasT.earlyPt D.toLabelAtlasL.toPlaqueAtlas j ω).1 *ᵥ
            StageTestsV4.srcCone I.G D.toLabelAtlasL.toPlaqueAtlas j ω) ≤ Cx ∧
        eucl (StageDiscV7.omK I.G hd *ᵥ StageCodingV3.rowCast I.G hd
          (StageTestsV4.labRow I.G D.toLabelAtlasL.toPlaqueAtlas
          (StageChartsV2.PlaqueAtlasT.earlyPt D.toLabelAtlasL.toPlaqueAtlas j ω).1)) ≤ Cy ∧
        eucl (StageCodingV3.rowCast I.G hd
          (StageTestsV4.labRow I.G D.toLabelAtlasL.toPlaqueAtlas
          (StageChartsV2.PlaqueAtlasT.earlyPt D.toLabelAtlasL.toPlaqueAtlas j ω).1)) ≤ Cy) →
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
          (StageChartsV2.PlaqueAtlasT.earlyPt D.toLabelAtlasL.toPlaqueAtlas j ⁻¹' Kr₂)ᶜ ≤ N * εg) →
      ∀ Cy₂ : ℝ, 0 ≤ Cy₂ → (∀ (K : DiscreteConstants) (hd : K.d = I.G.V.dV), ∀ y ∈ Kr₂,
        eucl (StageCodingV3.rowCast I.G hd
          (StageTestsV4.labRow I.G D.toLabelAtlasL.toPlaqueAtlas y.1)) ≤ Cy₂) →
      -- the bridge of Lemma 4.2 (`StageGoodBlocks.GoodBridge`) is **constructed**
      -- (`Sat14Com.exists_goodBridge_stg`); the prover is given the constant `CrB`
      ∀ CrB : ℝ,
      ∃ K : DiscreteConstants,
        K.m = (I.G.V.N - 2) / 2 + s ∧ K.B = B ∧ K.q = q ∧ ∃ (hd : K.d = I.G.V.dV)
          (εI Cm : ℝ), 0 < εI ∧
          ∀ᶠ h : ℕ in atTop,
          Nonempty (Rel24.RelRest I (I.relModelInOf I7 hdeck hμ herg J)
            D.toLabelAtlasL.toPlaqueAtlas ν hνM' hνC lab
            (labelData_of_isLabelling ν hU lab hlab) S hSm
            (Ech e) K (RelDirections.relIncRate ((I.G.V.N - 2) / 2) s I.Λ)
            (I.Λ ((I.G.V.N - 2) / 2)) (I.Λ ((I.G.V.N - 2) / 2)) γ bud h s
            εb εI (Real.exp CrB)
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
            (Sat11Rel.plane57 hDg
              (@gap_Γ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ I hμ.isProbabilityMeasure) le_rfl)
            ((PD.pt hF hνM' hνC hna I7
              (labelData_of_isLabelling ν hU lab hlab)).shareR bud εb)
            ((PD.pt hF hνM' hνC hna I7
              (labelData_of_isLabelling ν hU lab hlab)).shareF bud εb) Gr hKr₂.meas Cx Cy Cy₂ cI cG
            aG RG εS CS₀ Cl₀ PD.C.cr
            (Rel24.Nrem (1 + s + (I.G.V.N - 2) / 2) pidx δ PD.Kp)) := by
  intro hSecR hΦb hιb
  have hμp : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
  have hgoodν := ae_good_of_heights hg hκ 𝔐 x₀ hsupp I.G hmb
    (BackwardMoments.lociCountable hg hκ 𝔐) ν hνM hheight
  refine ⟨fun _ => univ, by rw [iUnion_const, compl_univ, measure_empty], ?_⟩
  intro HL HA HU hνM' hνC lab hlab hlabE Fl hFl HS s S hSm hSsub hS0 e _ γ hγ
  have hdim : 1 + s + (I.G.V.N - 2) / 2 ≤ I.G.V.dV - 1 :=
    Sat8Rel.stage_dim_le I hS0.out (fun _ hη => (hSsub hη).1.2) le_rfl
  refine ⟨4 * ((I.G.V.dV * I.G.V.dV : ℕ) : ℝ) + 2 * I.G.V.dV, 1, fun bud hbud => ?_⟩
  have hb0 : 0 < ENNReal.ofReal bud := ENNReal.ofReal_pos.2 hbud
  have hb2 : ENNReal.ofReal bud / 2 < ENNReal.ofReal bud :=
    ENNReal.half_lt_self hb0.ne' ENNReal.ofReal_ne_top
  refine ⟨ENNReal.ofReal bud / 2, ENNReal.half_pos hb0.ne', hb2, fun Cr hCr => ?_⟩
  have hshare : (ENNReal.ofReal bud - ENNReal.ofReal bud / 2) / 6 ≠ 0 :=
    (ENNReal.div_pos (tsub_pos_of_lt hb2).ne' (by norm_num : (6 : ℝ≥0∞) ≠ ⊤)).ne'
  obtain ⟨b₀, hb₀⟩ := hsp
  obtain ⟨L, hL, hP⟩ := Sat16Rel.exists_patchAsk I7 hιb hιs
    (Sat8Rel.stageAtlas I7 GD FI ν s ((I.G.V.N - 2) / 2) hFl.1.1 hlab.1 hdim b₀ hb₀ 1 one_pos)
    (fun _ => ⊤) ν S hCr hshare
  refine ⟨Sat8Rel.stageAtlas I7 GD FI ν s ((I.G.V.N - 2) / 2) hFl.1.1 hlab.1 hdim b₀ hb₀ L hL,
    ⟨b₀, hb₀, L, hL, rfl⟩, ?_⟩
  intro hna VP hDg
  refine ⟨le_rfl, MeasurableSet.univ, ?_⟩
  intro hF Kr L₁ Gs hKr hGs hGg Cx Cy hCx hCy hbd cI hcI cG aG RG δ pidx haG hRG hδ hpm hpf
  -- the patches
  obtain ⟨PD, hT⟩ := hP L hL le_rfl
    (Sat11Rel.plane57 hDg (gap_Γ I) (le_refl ((I.G.V.N - 2) / 2))) s hF.lo
    (fun ε hε => by
      obtain ⟨C, -, h⟩ := Sat14Rel.exists_cutoff FI ν hg hκ x₀ hFl.1 Kc (Γm I) (Γp I) hDg
        (gap_Γ I) (EarlierLaws.ae_rdGood_zero hFl.2.2) hgoodν hνC lab S hε
      exact ⟨C, h⟩)
    (fun ε hε => by
      have hc : (ν (lab ⁻¹' S))⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.2 hS0.out
      have h1 : ε / ((ν (lab ⁻¹' S))⁻¹ + 1) ≠ 0 := (ENNReal.div_pos hε (ENNReal.add_ne_top.2
        ⟨hc, ENNReal.one_ne_top⟩)).ne'
      obtain ⟨Ct, Ls, -, -, h2, h3, h4, h5⟩ := hSecR.exists_compact hgoodν h1
      refine ⟨Ls, h2, h3, (stageMeas_le ν _).trans ?_⟩
      rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
      calc _ ≤ ((ν (lab ⁻¹' S))⁻¹ + 1) * (ε / ((ν (lab ⁻¹' S))⁻¹ + 1)) :=
            mul_le_mul' le_self_add ((measure_mono (s := {Y | I.G.sec Y ∉ Ls}) (t := Ctᶜ)
              fun Y (hY : I.G.sec Y ∉ Ls) hC => hY (h4 Y hC)).trans h5.le)
        _ ≤ ε := ENNReal.mul_div_le)
    hpm hδ
  refine ⟨PD, hT, 1, 1, one_ne_zero, one_ne_zero, ?_⟩
  intro CS₀ Cl₀ hCS hCl Gr Kr₂ L₂ hKr₂ hl Cy₂ hy₂ hb₂ CrB
  -- the constants
  set Ti : Rel24.PatchTies (PD.pt hF hνM' hνC hna I7 (labelData_of_isLabelling ν hU lab hlab))
    (I.canonFrames FI Fl ((I.G.V.N - 2) / 2)) := PD.pts hF x₀ with hTi
  let K₀ : DiscreteConstants :=
    { d := I.G.V.dV, m := (I.G.V.N - 2) / 2 + s
      B := 4 * ((I.G.V.dV * I.G.V.dV : ℕ) : ℝ) + 2 * I.G.V.dV
      q := 1, ρb := 1, a₀ := min aG (1 / 4), C := max cG 0, C₀ := |RG| + 1, KJ := 1, Crest := 0
      Cinc := (cI * ENNReal.ofReal (Real.exp CrB)).toReal + 1, Cgap := 0
      hB := by positivity
      hρb := one_pos
      ha₀ := lt_min haG (by norm_num)
      ha₀' := by have := min_le_right aG (1 / 4); linarith
      hC := le_max_right _ _
      hC₀ := by positivity
      hKJ := one_pos
      hCrest := le_rfl
      hCinc := by positivity }
  let K : DiscreteConstants := { K₀ with
    Crest := max ((Rel24.Nrem (1 + s + (I.G.V.N - 2) / 2) pidx δ PD.Kp : ℝ) *
      (2 * (Sat13Rel.Rnear K₀ Cx Cy (Sat15Rel.CzMin (Module.finrank ℝ I.G.V.K - s) K₀.d
        Ti.C₀ CS₀ Cl₀ ‖Sat6RelRankOne.formCLM (StageDiscV7.omK I.G (K := K₀) rfl)‖)
          + 1) + 2) ^ (K₀.d * K₀.d)) 0
    Cgap := (Rel24.Nrem (1 + s + (I.G.V.N - 2) / 2) pidx δ PD.Kp : ℝ) *
      (2 * Sat13Rel.MsgCells.Rgap K₀ + 2) ^ (K₀.d * K₀.d) *
        (2 ^ K₀.d * (2 * (K₀.C₀ + K₀.C * K₀.a₀) / K₀.a₀) ^ K₀.d * (K₀.C + 1) ^ K₀.d)
    hCrest := le_max_right _ _ }
  refine ⟨K, rfl, rfl, rfl, rfl, γ,
    entrySum (StageDiscV7.omK I.G (K := K) rfl) * Cx * max Cy Cy₂, hγ, Eventually.of_forall fun h =>
      ⟨{ hεγ := le_rfl
         hcI := ?_
         hcG := le_max_left _ _
         haG := by show min aG (1 / 4) * 1 ≤ aG; rw [mul_one]; exact min_le_left _ _
         hRG := by show |RG| ≤ (|RG| + 1) * 1; linarith
         hcpos := PD.C.hcr
         hBK := le_rfl
         hCgap := le_rfl
         hCrest := le_max_left _ _
         hC₀ := by show (0 : ℝ) < |RG| + 1; positivity
         hCm := by
          have := Real.add_one_le_exp
            (entrySum (StageDiscV7.omK I.G (K := K) rfl) * Cx * max Cy Cy₂)
          linarith }⟩⟩
  show cI * ENNReal.ofReal (Real.exp CrB) ≤
    ENNReal.ofReal ((cI * ENNReal.ofReal (Real.exp CrB)).toReal + 1)
  have h1 : cI * ENNReal.ofReal (Real.exp CrB) ≠ ⊤ :=
    ENNReal.mul_ne_top hcI ENNReal.ofReal_ne_top
  calc _ = ENNReal.ofReal (cI * ENNReal.ofReal (Real.exp CrB)).toReal :=
        (ENNReal.ofReal_toReal h1).symm
    _ ≤ _ := ENNReal.ofReal_le_ofReal (by linarith)

end Clause

end Thm18
end RationalBilliards
