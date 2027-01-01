/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec11_Relative.PatchLossRelative
import RationalBilliards.Sec11_Relative.StagesLargeBlocks
import RationalBilliards.Sec11_Relative.Stages

/-!
# The patches of the clause `hgeomRel` and their averaged loss (Lemma 11.6)

`Sat22.hgeomRelW`, `Sat22.hgeomRel_tailW`: `Thm18.hgeomRel_holds`, `Thm18.hgeomRel_tail` (their
texts), with the averaged loss of the constructed patches as conclusion, for every small side of the
cells (`exists_patchAsk_width`: the patches with cells of any smaller side).

No `sorry`, no axiom of its own.
-/

open MeasureTheory Set Filter Matrix ProbabilityTheory
open scoped ENNReal NNReal MatrixGroups CompactlySupported Topology BoundedContinuousFunction

namespace RationalBilliards
namespace Sat22

open Thm18
open Dynamics Moduli Centered LabelMeas Units2 SectionToBox StratumDisc2 DiscreteAssembly
open StratumCharts PlaqueLabel StratumInputs

section Width

open StratumCharts StageChartsV2 StageCodingV3 StratumSkel PatchCharts GeomAtlas Sat10Inc Rel24
  StratumInputs

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)} {𝔐 : SurfaceModel g κ A}
  {I : StratumInputs 𝔐 μ} {lab : unitAreaLocus A → Measure (unitAreaLocus A)}
  {Wst : Measure (unitAreaLocus A) → I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)} {p : ℕ}
  {D : AtlasData I.G lab Wst p} {Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)}
  {ν : Measure (unitAreaLocus A)} [IsFiniteMeasure ν]
  {S : Set (Measure (unitAreaLocus A))} [Fact (ν (lab ⁻¹' S) ≠ 0)] {εunc : ℝ≥0∞}
  {Cr : Set (unitAreaLocus A)} {nP : ℕ}
  {PS : unitAreaLocus A → Matrix (Fin (I.G.V.N - 2)) (Fin nP) ℝ}
  {P57 : Sat11Rel.Plane57 I.G PS} {s : ℕ} {Lo : Sat15Rel.SrcLo I.G PS (stageMeas ν lab S)}

omit [IsFiniteMeasure ν] [Fact (ν (lab ⁻¹' S) ≠ 0)] in
/-- **the same patches with cells of any smaller side `c`** and any coarse index and first-row
cells: "a sufficiently small fixed `c`" (tex 4785) -/
theorem exists_patchAsk_width (Q : PatchAsk D Wf ν S εunc Cr P57 s Lo) {pidx : Code I.G → ℕ}
    (hpx : Measurable pidx) {c δ : ℝ} (hc : 0 < c) (hcQ : c ≤ Q.C.cr) (hδ : 0 < δ) :
    ∃ Q' : PatchAsk D Wf ν S εunc Cr P57 s Lo, Q'.CodeTie pidx δ c := by
  let C := Sat16Rel.relCode D Wf hpx hc hδ
  refine ⟨{ Q with
    C := C
    hC := rfl
    cp := fun _ _ j q => matchCode C j q.2
    hcp := fun _ _ j => (measurable_matchCode C j).comp measurable_snd
    hr' := rfl
    hgc := fun _ => rfl
    hcpm := fun _ _ _ _ => rfl
    hcsm := le_trans (by show 2 * ((I.G.V.dV : ℝ) * I.G.V.dV * (c * _)) ≤ _; gcongr) Q.hcsm
    hβ₁ := le_trans (by show 2 * ((I.G.V.dV : ℝ) * I.G.V.dV * c) ≤ _; gcongr) Q.hβ₁ }, ?_⟩
  exact ⟨fun _ => rfl, rfl, rfl, rfl⟩

end Width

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
/-- **The clause `hgeomRel` with the terminal events equal to the whole space** (the text of
`Thm18.hgeomRel_holds`) -/
theorem hgeomRelW (hg : 2 ≤ g) (hκ : ∀ i, 1 ≤ κ i)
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
      ∃ Ech : ℕ → Set (unitAreaLocus A), (∀ e, Ech e = univ) ∧ ν (⋃ k, Ech k)ᶜ = 0 ∧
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
      -- `s` it would be contradictory at `s = dim V` (`Sat7Rel.atlasData_dim_le`)
      -- round 8: the atlas is **constructed** (`Sat8Rel.stageAtlas`, over the Borel form
      -- `Sat8Rel.stgPlane` of the stage planes `gWpos`, `Sat8Rel.ae_stgPlane_eq_gWpos`);
      -- its data are (G) an incomplete component `b₀`, the junk value (tex 2889-2890; here `K ≠ 0`,
      -- `Sat8Rel.K_ne_bot_of_stage`), and (C) the side `L > 0` of the cubes (tex 2942)
      ∀ γ > 0, ∃ (B : ℝ) (q : ℕ), ∀ bud > 0,
      -- round 13: the loss of the good blocks, then one compact set of small loss, whose cubes the
      -- patches have to cover ("A finite family suffices on the retained compact sets", tex
      -- 2954-2955); it exists (`Sat13Rel.exists_regCpt`, used at the top) and comes before the
      -- cubes
      ∃ εb : ℝ≥0∞, 0 < εb ∧ εb < ENNReal.ofReal bud ∧ ∀ Cr : Set (unitAreaLocus A),
        Sat13Rel.RegCpt I.G ν lab S ((ENNReal.ofReal bud - εb) / 6) Cr →
      -- round 9: the atlas (the cubes) after the budget ("Choose the compact bounds and
      -- coarse patches to meet their share of this budget", tex 4056; cubes, tex 2942-2956)
      ∃ D : GeomAtlas.AtlasData I.G lab
        (Sat8Rel.stgPlane I7 GD FI Fl ν lab s ((I.G.V.N - 2) / 2)) (1 + s + (I.G.V.N - 2) / 2),
      (∃ (b₀ : I.G.Cmp) (hb₀ : b₀ ∉ I.G.completeC) (L : ℝ) (hL : 0 < L),
        D = Sat8Rel.stageAtlas I7 GD FI ν s ((I.G.V.N - 2) / 2) hFl.1.1 hlab.1
          (Sat8Rel.stage_dim_le I (Fact.out (p := ν (lab ⁻¹' S) ≠ 0))
            (fun _ hη => (hSsub hη).1.2) le_rfl) b₀ hb₀ L hL) ∧
        -- round 7: a premise, proved at the top (`Sat8Rel.secNoAtom_stageAtlas`)
      ∀ (hna : Sat7Rel.SecNoAtom D.toLabelAtlasL.toPlaqueAtlas (stageMeas ν lab S))
        -- round 8: a premise, proved at the top (`Sat8Rel.visitPrem_stratum`)
        (VP : Sat8Rel.VisitPrem (relWalkPin hg hκ 𝔐 x₀ ν hheight I FI SI)
          (basePin hg hκ 𝔐 x₀ ν hU hheight I FI SI)
          (I.canonFrames FI Fl ((I.G.V.N - 2) / 2)))
        -- round 11: what the constructions of `hgeomRel_tail` leave open
        -- (`Sec11_Relative/StagesLargeBlocks.lean`): the
        -- loss of the good blocks, then for a compact restriction over regular points of the
        -- section
        -- (round 12: over a cut of the section `RelRest` is contradictory) the patches and their
        -- ties
        -- (tex 4056), then for a compact terminal graph the constants (tex 4890-4891), then the
        -- rest of the builder for all large `h`; `hDg` (Lemma 5.7) is a premise, proved at the top
        (hDg : FlagFlow.DiagCharts I FI Fl Kc (Γm I) (Γp I)),
      1 ≤ q ∧ ∃ hEe : MeasurableSet (Ech e),
      ∀ (hF : Rel24.StageFacts D (fun _ => ⊤) ν S (I.canonFrames FI Fl ((I.G.V.N - 2) / 2)) s
        ((ENNReal.ofReal bud - εb) / 6) Cr),
      -- "a sufficiently small fixed `c`" (tex 4785): every side `cr` of the cells below a bound
      -- that comes after the compact bounds
      ∃ cw : ℝ, 0 < cw ∧ ∀ cr : ℝ, 0 < cr → cr ≤ cw → ∀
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
        (_ : PD.CodeTie pidx δ cr),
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
      -- (round 14) the bridge of Lemma 4.2 (`StageGoodBlocks.GoodBridge`) is **constructed**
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
            aG RG εS CS₀ Cl₀ cr
            (Rel24.Nrem (1 + s + (I.G.V.N - 2) / 2) pidx δ PD.Kp)) := by
  intro hSecR hΦb hιb
  have hμp : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
  have hgoodν := ae_good_of_heights hg hκ 𝔐 x₀ hsupp I.G hmb
    (BackwardMoments.lociCountable hg hκ 𝔐) ν hνM hheight
  refine ⟨fun _ => univ, fun _ => rfl, by rw [iUnion_const, compl_univ, measure_empty], ?_⟩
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
  intro hF
  -- the patches
  obtain ⟨PD₀, -⟩ := hP L hL le_rfl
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
    (pidx := fun _ => 0) measurable_const (δ := 1) one_pos
  refine ⟨PD₀.C.cr, PD₀.C.hcr, ?_⟩
  intro cr hcr0 hcr Kr L₁ Gs hKr hGs hGg Cx Cy hCx hCy hbd cI hcI cG aG RG δ pidx haG hRG hδ hpm hpf
  obtain ⟨PD, hT⟩ := exists_patchAsk_width PD₀ hpm hcr0 hcr hδ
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
         hcpos := hcr0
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

section Tail

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ} [hS : IsAbelianStratum g κ A]

open StratumInputs Top10 StratumRel RelDirections StageRelV6 StageRelV7 StageGoodBlocks StageDiscV7
  StageCodingV3 StageTestsV4 StageChartsV2 in
set_option maxHeartbeats 1600000 in
-- the terms of the builder are large
/-- **The averaged loss of the patches of the clause `hgeomRel`** (the text of
`Thm18.hgeomRel_tail`, with `exists_relStageW`), for every side `crr` of the cells for which the
clause holds -/
theorem hgeomRel_tailW (hg : 2 ≤ g) (hκ : ∀ i, 1 ≤ κ i)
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
    (γ B : ℝ) (hγ : 0 < γ) (q : ℕ) (hq : 1 ≤ q) (bud : ℝ)
    (D : GeomAtlas.AtlasData I.G lab
      (Sat8Rel.stgPlane I7 GD FI Fl ν lab s ((I.G.V.N - 2) / 2)) (1 + s + (I.G.V.N - 2) / 2))
    (hna : Sat7Rel.SecNoAtom D.toLabelAtlasL.toPlaqueAtlas (stageMeas ν lab S))
    (VP : Sat8Rel.VisitPrem (relWalkPin hg hκ 𝔐 x₀ ν hheight I FI SI)
      (basePin hg hκ 𝔐 x₀ ν hU hheight I FI SI)
      (I.canonFrames FI Fl ((I.G.V.N - 2) / 2)))
    -- the loss of the good blocks, fixed first
    (εb : ℝ≥0∞) (hεb : εb < ENNReal.ofReal bud)
    -- the compact set that the patches cover, fixed before the cubes (round 13)
    (Cr : Set (unitAreaLocus A))
    (hCr : Sat13Rel.RegCpt I.G ν lab S ((ENNReal.ofReal bud - εb) / 6) Cr)
    -- (G) the return charts of Lemma 5.7 (hypothesis `hDiag` of `backward_moment_criterion_top38`)
    (hDg : FlagFlow.DiagCharts I FI Fl Kc (Γm I) (Γp I))
    -- (G) the linear coordinates of `y^⊥` are bounded over compact sets
    (hι : Sat10Inc.SecIotaBdd I.G)
    -- (G/C) the marked section is regular (a premise of the clause)
    (hreg : Sat9Sec.SecReg I.G)
    -- (D) the first direction of the cubes is `y`, proved for the constructed atlas
    (hfst : Rel24.FirstY D (fun _ => ⊤) ν S) :
    ∃ (hF : Rel24.StageFacts D (fun _ => ⊤) ν S
      (I.canonFrames FI Fl ((I.G.V.N - 2) / 2)) s ((ENNReal.ofReal bud - εb) / 6) Cr),
      -- for every side `crr` of the cells for which the clause `hgeomRelW` holds
      ∀ crr : ℝ, (∀ (Kr)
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
        (_ : PD.CodeTie pidx δ crr),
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
            aG RG εS CS₀ Cl₀ crr
            (Rel24.Nrem (1 + s + (I.G.V.N - 2) / 2) pidx δ PD.Kp))) →
      ∃ (PD : Rel24.PatchAsk D (fun _ => ⊤) ν S ((ENNReal.ofReal bud - εb) / 6) Cr
          (Sat11Rel.plane57 hDg
            (@gap_Γ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ I hμ.isProbabilityMeasure)
            (le_refl ((I.G.V.N - 2) / 2))) s hF.lo)
      (pidx : D.toLabelAtlasL.toPlaqueAtlas.𝒜 → ℕ) (δ : ℝ), 0 < PD.C.cr ∧
      (Set.range pidx).Finite ∧ PD.CodeTie pidx δ PD.C.cr ∧ PD.C.cr = crr ∧
      ∃ (K : DiscreteConstants) (hd : K.d = I.G.V.dV) (Cz : ℝ) (Gs : Set (unitAreaLocus A)),
        (∀ ω ∈ Gs, Sat14Rel.RadOk I.G D.toLabelAtlasL.toPlaqueAtlas hd ω) ∧ ∀ᶠ h : ℕ in atTop,
        LossM (PD.pt hF hνM' hνC hna I7 (labelData_of_isLabelling ν hU lab hlab)).M
          (stageMeas ν lab S) (Ech e) (MixRel22.okRel I D.toLabelAtlasL.toPlaqueAtlas ν hνM' hνC lab
              S
            ((PD.pt hF hνM' hνC hna I7 (labelData_of_isLabelling ν hU lab hlab)).Rc.R hna
              (PD.pt hF hνM' hνC hna I7 (labelData_of_isLabelling ν hU lab hlab)).Bst) hd s
            (Sat14Rel.radF I.G D.toLabelAtlasL.toPlaqueAtlas hd) PD.C.cr Cz h fun i =>
              ((PD.pt hF hνM' hνC hna I7 (labelData_of_isLabelling ν hU lab hlab)).PB i).gl)
          Gs bud := by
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
  refine ⟨hF, fun crr Hr => ?_⟩
  obtain ⟨Pt, pidx, δ, cW, Nk, hcW, hfin, ⟨⟨Q, rfl, hT, -⟩, hcrr⟩, K, hd, Cz, Gs, hGR, hev⟩ :=
    exists_relStageW I (I.relModelInOf I7 hdeck hμ herg J) D.toLabelAtlasL.toPlaqueAtlas ν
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
      (fun Pt pidx δ cW Nk => Rel24.PatTie D (fun _ => ⊤) ν S (Sat11Rel.plane57 hDg
        (@gap_Γ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ I hμ.isProbabilityMeasure) le_rfl) hF hνM' hνC
        hna I7 (labelData_of_isLabelling ν hU lab hlab) Pt pidx δ cW Nk ∧ cW = crr)
      (fun K hd εI Cret Cm => K.m = (I.G.V.N - 2) / 2 + s ∧ K.B = B ∧ K.q = q ∧
        ∃ Bg : StageGoodBlocks.GoodBridge
            (rateSetting hg hκ 𝔐 x₀ μ hμ herg hsupp ν hheight hdich huniq I FI O)
            D.toLabelAtlasL.toPlaqueAtlas hd (stageMeas ν lab S),
          Bg.kb = (I.G.V.N - 2) / 2 ∧ Bg.kr = (I.G.V.N - 2) / 2 ∧ 0 < εI ∧ 2 * Bg.δK < εb ∧
          Cret = Real.exp Bg.Cr)
      FI.proper
      (by
        rintro K hd εI Cret Cm ⟨-, -, -, Bg, h4, h5, h6, h7, rfl⟩
        obtain ⟨h₀, j₀, hl⟩ := StageMixRelV9.gb7_loss hνM' hνC Bg
          (mul_pos K.hKJ (Real.exp_pos (-Cm))) hγ h6 h7
        refine ⟨h₀, j₀, fun h hh jl hjl j => ?_⟩
        have := hl h hh jl hjl j
        rw [h4, h5] at this
        exact this)
      (fun _ _ _ _ _ h => h.1)
      (Sat8Rel.stage_dim_le I (Fact.out (p := ν (lab ⁻¹' S) ≠ 0))
        (fun _ hη => (hSsub hη).1.2) le_rfl)
      (by
        rintro _ _ _ _ _ ⟨⟨Q, rfl, -, -⟩, -⟩
        exact Q.partOk hF hνM' hνC hna I7 _)
      (by
        rintro _ _ _ _ _ ⟨⟨Q, rfl, hT, -⟩, -⟩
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
      (fun Kr L Gs C₀ hKr hGs hGg hGC hC₀ hGT => by
        obtain ⟨cG, aG, RG, δ, pidx, a1, a2, a3, a4, a5, H⟩ := Rel24.exists_gridTie I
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
          hna hEe (Sat11Rel.plane57 hDg
            (@gap_Γ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ I hμ.isProbabilityMeasure) le_rfl)
          (Sat11Com.sysLB hg hκ 𝔐 hμ herg) I7 hι rfl hF GD.sec_bdd
          Kr L Gs C₀ hKr hGs hGg hGC hC₀ (hGT.trans inter_subset_left)
        exact ⟨cG, aG, RG, δ, pidx, a1, a2, a3, a4, a5, fun K hd h εI Cret Cm Pt Ti εR εF εg Gr Kr₂
          hKr₂ Cx Cy Cy₂ cI εS CS₀ Cl₀ cW Nk R jl hTie => H K hd h εI Cret Cm Pt Ti εR εF εg Gr Kr₂
            hKr₂ Cx Cy Cy₂ cI εS CS₀ Cl₀ cW Nk R jl hTie.1⟩)
      (fun Kr L Gs hKr hGs hGg Cx Cy hx hy hb cI hcI cG aG RG δ pidx g1 g2 g3 g4 g5 => by
        obtain ⟨PD, hPc, εg, εS, h0, h0', H⟩ := Hr Kr L Gs hKr hGs hGg Cx Cy hx hy hb cI hcI
          cG aG RG δ
          pidx g1 g2 g3 g4 g5
        refine ⟨PD.pt hF hνM' hνC hna I7 (labelData_of_isLabelling ν hU lab hlab),
          crr, _, ⟨⟨PD, rfl, hPc, rfl⟩, rfl⟩, PD.pts hF x₀,
          PD.decOk hF (CocyclePinS.canonFrames_hPSm I FI ν Fl hFl.1) hνM' hνC hna I7 _
            (hPln.mono fun _ h => h.2.2) hStb, εg, εS, h0, h0', fun
            CS₀ Cl₀ k1 k2 Gr Kr₂ L₂ hKr₂ hl Cy₂ hy₂ hb₂ => ?_⟩
        obtain ⟨K, h1, h2, h3, hd, Bg, εI, Cm, h4, h5, h6, h7, hev⟩ := H CS₀ Cl₀ k1 k2 Gr Kr₂ L₂
          hKr₂ hl Cy₂ hy₂ hb₂
        exact ⟨K, hd, εI, _, Cm, by omega, ⟨h1, h2, h3, Bg, h4, h5, h6, h7, rfl⟩, hev⟩)
  obtain rfl := hT.hcr
  exact ⟨Q, pidx, δ, hcW, hfin, hT, hcrr, K, hd, Cz, Gs, hGR, hev⟩

end Tail

end Sat22
end RationalBilliards
