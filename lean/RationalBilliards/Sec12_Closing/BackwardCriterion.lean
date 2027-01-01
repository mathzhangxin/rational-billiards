/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec11_Relative.HaarCells
import RationalBilliards.Sec08_Matching.LengthTestSources
import RationalBilliards.Sec11_Relative.StagesLargeBlocks
import RationalBilliards.Sec11_Relative.LogHeightTails
import RationalBilliards.Sec07_Leaves.FullSpaceBound
import RationalBilliards.Sec07_Leaves.SectionCoordinatesBounded
import RationalBilliards.Sec09_Counting.DiscreteStageRegular
import RationalBilliards.Hodge.RowSplit
import RationalBilliards.Sec09_Counting.DepthChangeExponent
import RationalBilliards.Sec09_Counting.DiscreteGridIncidence
import RationalBilliards.Sec09_Counting.DepthSizeFirstMatrices
import RationalBilliards.Sec11_Relative.AtlasFirstDirection
import RationalBilliards.Sec10_Mixed.FirstMatrixContinuation
import RationalBilliards.Lyapunov.ChartSpectrum
import RationalBilliards.Sec09_Counting.DiscreteStages
import RationalBilliards.Sec11_Relative.Stages
import RationalBilliards.Sec08_Matching.TerminalPairsLimitPositive
import RationalBilliards.Sec08_Matching.TerminalPairsLimitNegative
import RationalBilliards.Sec10_Mixed.Stages
import RationalBilliards.Lyapunov.MultiplicativeErgodic
import RationalBilliards.Sec05_Flags.DiagonalReturnCharts
import RationalBilliards.Sec02_Criterion.SupportDichotomy
import RationalBilliards.Sec07_Leaves.L717_Rate
import RationalBilliards.Sec11_Relative.RelativeSpectrum
import RationalBilliards.Sec12_Closing.ProductBoxExists
import RationalBilliards.MarkedCover.CoverData
import RationalBilliards.MarkedCover.CoverFactsOfCover
import RationalBilliards.Sec07_Leaves.RelativeTranslationDownstairs
import RationalBilliards.Sec11_Relative.WalkClassification

/-!
# Theorem 1.10 from the marked cover and the stages

`backward_moment_criterion_top38`: Theorem 1.10 (tex 461–480) for an orbit closure with its marked
cover (`Inputs38XBase`), by Section 12.1 from the stages of Propositions 9.8, 10.3 and 11.1, which
are theorems. The marked cover is constructed in `Sec12_Closing/BackwardCriterionStratum.lean`.
`StratumPresentationI38` and
`count_tendsto_of_stratumI38`: the counting step of Theorem 1.3 from it.
-/

open MeasureTheory Set Filter Matrix ProbabilityTheory
open scoped ENNReal NNReal MatrixGroups CompactlySupported Topology BoundedContinuousFunction

namespace RationalBilliards
namespace Thm18

open Dynamics Moduli Centered LabelMeas Units2 SectionToBox StratumDisc2 DiscreteAssembly
open StratumCharts PlaqueLabel StratumInputs

/-- `{P ∧ Q}` is null measurable if `{P}` and `{P → Q}` are (copy of the private lemma of
`Theorem18Top33`). -/
private lemma nm_and_of_imp {α : Type*} [MeasurableSpace α] {m : Measure α} {P Q : α → Prop}
    (hP : NullMeasurableSet {x | P x} m) (hPQ : NullMeasurableSet {x | P x → Q x} m) :
    NullMeasurableSet {x | P x ∧ Q x} m := by
  convert hP.inter hPQ using 1
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_inter_iff]
  exact ⟨fun h => ⟨h.1, fun _ => h.2⟩, fun h => ⟨h.1, h.2 h.1⟩⟩

/-! ## 4. `backward_moment_criterion_top38` -/

section Top38
open Module

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ} [hS : IsAbelianStratum g κ A]

open StratumInputs Top10 in
open StratumRel RelDirections StageRelV6 StageRelV7 in
set_option maxHeartbeats 3200000 in
/-- **Theorem 1.10 (Backward moment criterion)** for an orbit closure with its marked cover: `ν = μ`
(tex 461–480). The hypotheses besides those of the paper are the objects and facts that the paper
has fixed before Section 9: the marked cover and its geometry (`I`, `I7`, `GD` and the others),
Theorem 1.11 through the exponents, the multiplicative ergodic theorem, the canonical flags for all
earlier laws and the heights. They are supplied for every orbit closure in
`Sec12_Closing/BackwardCriterionStratum.lean`. The
stages of Propositions 9.8 (`hgeom_of_terms`, `hgeomn_of_terms`), 10.3
(`Sat18Mix.hgeomMix_of_relIso`) and 11.1 (`hgeomRel_holds`) are constructed in the proof, which
then applies the induction of Section 12.1 (`backward_moment_criterion_closingSK35`). -/
theorem backward_moment_criterion_top38 (hg : 2 ≤ g) (hκ : ∀ i, 1 ≤ κ i)
    (𝔐 : SurfaceModel g κ A) [𝔐.CoverFacts] (x₀ : unitAreaLocus A) (μ : Measure (unitAreaLocus A))
    (hμ : IsAffineInvariantMeasure (abelianPeriodDim g m) A μ)
    (herg : ErgodicSMul SL(2, ℝ) (unitAreaLocus A) μ)
    (hsupp : μ.support = closure (MulAction.orbit SL(2, ℝ) x₀))
    (ν : Measure (unitAreaLocus A)) [IsProbabilityMeasure ν]
    (hνM : ν (closure (MulAction.orbit SL(2, ℝ) x₀))ᶜ = 0)
    (hU : ∀ s : ℝ, ν.map (fun y => SL2.uSL s • y) = ν)
    (hsys : ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ j : ℕ,
      ∫⁻ y, 𝔐.sysInv (3 / 2) y ∂(ν.map fun y => SL2.aSL (-(j : ℝ)) • y) ≤ C)
    (hheight : ∀ N ∈ 𝔐.excludedLoci x₀, ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ j : ℕ,
      ∫⁻ y, 𝔐.height hg hκ N y ∂(ν.map fun y => SL2.aSL (-(j : ℝ)) • y) ≤ C)
    -- (G)/(X) inputs
    (hdich : BackwardMoments.SupportDichotomy g κ A 𝔐 x₀)
    (huniq : BackwardMoments.AffineUnique g κ A x₀ μ)
    (hlen : ∀ x : unitAreaLocus A, ∀ r ∈ Icc (0 : ℝ) 1,
      Real.exp (-1) * 𝔐.sys (x : X) ≤ 𝔐.sys ((SL2.aSL (-r) • x : unitAreaLocus A) : X))
    (B : Theorem18Top.ProductBox (unitAreaLocus A)) (hB : B.IsRegular μ)
    (I : StratumInputs 𝔐 μ) (Wt : Set I.G.Mt) (hW : IsBoxLift I.G.toSectionData B Wt)
    (I7 : Sec7Inputs I.G) (hmb : MultBranchInLoci 𝔐 x₀ I.G)
    (hdeck : I.G.DeckPermutesComponents)
    -- (G) the relative translation downstairs, a Borel map that is continuous at the complete
    -- single-branch points (`Cover.RelTransJoint`, tex 2266–2268, 2338–2341); it gives the
    -- transport domains of Lemma 7.5 (`RelTransJoint.toDomain`) and is the input `Fm.J` of the
    -- relative builder
    (J : I.G.RelTransJoint)
    -- (G) `μ` is Lebesgue on the flat leaves of the complete components (`Sat6L717.LeafLebesgue`,
    -- tex 768–770 with Lemma 7.2, used at tex 2817–2822), for Lemma 7.17 at the discrete stages
    (hLL : Sat6L717.LeafLebesgue I)
    -- (C) the open set is conull for `μ` and for the law `ν` of the terminal points
    -- (`Sat15Com.SecRegAt`; proved for the constructed cover: `Inputs38XBase.secRegAt`)
    -- (C) the Borel section `sec` is continuous on an open conull set (tex 2937–2955: the paper
    -- reads hits in fixed marked charts), and (C) the flat charts `Φ_b` are locally bounded (tex
    -- 2207–2216).  Both are properties of chosen objects that the fields of `Cover` do not give;
    -- they are theorems for the constructed cover (`Sat9Top.CoverCore.secReg`, `phiLocBdd`, and
    -- `secIotaBdd`: isometric coordinates of `y^⊥`, tex 2207–2215, 2964) and premises of the stage
    -- hypotheses: without them these ask for something that need not exist
    (hSecR : Sat15Com.SecRegAt I.G ν) (hΦb : GeomAtlas.PhiLocBdd I.G)
    (hιb : Sat10Inc.SecIotaBdd I.G)
    -- (G) the coordinates of `y^⊥` are isometric (tex 2207–2215, 2964); a theorem for the
    -- constructed cover (`Sat9Top.CoverCore.secι_isometric`)
    (hιs : Sat11Mix.SecIso I.G)
    -- (D) an index of no complete component, the unused value of the plaque labels (tex
    -- 2889–2890); a theorem for the constructed cover (`Inputs38XBase.exists_spare`).
    (hsp : ∃ b₀ : I.G.Cmp, b₀ ∉ I.G.completeC)
    (FI : FlatInputs I.G) (O : ∀ b, 2 * b ≤ I.G.V.N - 2 → OseledetsInput I b)
    -- (G) the row pair in the harmonic norms (Hodge theory, tex 799–807, 1868)
    (hRS : L57R.RowSplit I.G)
    -- (D) the compact exhaustion of Lemma 5.7 ("Work on a countable compact exhaustion")
    (Kc : ℕ → Set (unitAreaLocus A)) (hKc : ∀ n, IsCompact (Kc n))
    (hexh : ∀ K : Set (unitAreaLocus A), IsCompact K → ∃ n, K ⊆ Kc n)
    -- (G) the return charts of Lemma 5.7 after a diagonal move (`FlagFlow.DiagCharts`); its
    -- `t = 0` case is the chart fact `hR57` (`FlagFlow.hR_of_hRd`)
    (hDiag : ∀ Fl, FlagE I FI ν Kc (Γm I) (Γp I) Fl → FlagFlow.DiagCharts I FI Fl Kc (Γm I) (Γp I))
    -- (G) boxes, marked lifts, margins, joint chart measurability (`GeomData`)
    (GD : GeomData I)
    -- Proposition 9.8 (positive and negative stages): its clauses are
    -- theorems (`hgeom_of_terms`, `hgeomn_of_terms`) and so is their one input, the closeness of
    -- the terminal ends of the retained pairs (`Sat17Com.closeStepPos`, `closeStepNeg`; tex
    -- 3404–3438).  For the text of the clauses see `Sec09_Counting/DiscreteStages.lean`.
    -- Proposition 10.3 (mixed case): its clause is a theorem
    -- (`Sat18Mix.hgeomMix_of_relIso`; tex 4084–4486) and so is its last step, the terminal
    -- comparison
    -- at the rows (`MixRel22.StageMixPre.nearSteps`; tex 4339–4344). For the text of the clause
    -- see `Sec10_Mixed/Stages.lean`.
    -- (D) the coordinates of the relative kernel are isometric (tex 4103–4110, 4155): one
    -- complement `Q = K ⊖ S` in the coordinates of `V` and in those of `K`
    (hiso : Sat17Mix.RelIso I.G.V)
    -- (G/E/X) the inputs of Lemma 11.4 on the relative flat bundle (`RelFlat.l114_of_flat`)
    (SI : RelFlat.StarInputs I.G ((I.G.V.N - 2) / 2 + I.G.V.r))
    (hBadm : MeasurableSet (relPlaneModelFwd I.G ((I.G.V.N - 2) / 2)
      (RelFlat.RelBundle.projW FI ((I.G.V.N - 2) / 2 + I.G.V.r))
      (RelFlat.RelBundle.planeW FI ((I.G.V.N - 2) / 2 + I.G.V.r))
      (RelFlat.RelBundle.projW_smul FI _) (RelFlat.RelBundle.planeW_smul FI _)).Bad)
    -- (Gx) the multiplicative ergodic theorem [Ru79] as a statement (no axiom)
    (hMET : Ruelle79.METStatement)
    -- (E) the inputs of Lemma 11.4 for the relative cocycle (`OseledetsRelA`: integrability of
    -- `log⁺‖M^{±1}‖`, the spectrum of `𝓑`, the dimension count); `OseledetsRelX` is derived
    (ORA : OseledetsRelA I.G ((I.G.V.N - 2) / 2) ((I.G.V.N - 2) / 2 + I.G.V.r)
      (I.Λ ((I.G.V.N - 2) / 2)))
    (ℓr : unitAreaLocus A → ℝ) (hℓr : ∀ k : ℕ, Measurable fun x => ℓr (SL2.aSL k • x))
    {C₀ qm : ℝ} (hC₀ : 0 < C₀) (hqm : 0 ≤ qm)
    (hCz : ∀ x, SI.Cz x ≤ C₀ * Real.exp (qm * ℓr x))
    {pm : ℝ} (hpm : 0 < pm) {Mm : ℝ≥0∞} (hMm : Mm ≠ ⊤)
    (hmom : ∀ k : ℕ, ∫⁻ x, ENNReal.ofReal (Real.exp (pm * ℓr (SL2.aSL k • x))) ∂μ ≤ Mm)
    (EFW : EFW18X I μ ((I.G.V.N - 2) / 2))
    (hinvR : ∀ h : SL(2, ℝ), μ.map (fun x => h • x) = μ)
    (hΦm : Measurable fun p : unitAreaLocus A × SL(2, ℝ) =>
      PhiH I.G ((I.G.V.N - 2) / 2) p.1 p.2)
    -- (G) the operator bound of Lemma 5.2 for the relative cocycle (tex 4645–4646)
    {C₁ q₁ : ℝ} (hq₁ : 0 ≤ q₁)
    (hMg : ∀ (h : SL(2, ℝ)), ∀ z ∈ I.G.good, ∀ w : Vrel I.G,
      ‖relArel I.G h z w‖ ≤ C₁ * Real.exp (q₁ * ℓr z) * RelFlat.sz h ^ 3 * ‖w‖)
    -- (D) the log-height `ℓr` of Lemma 11.4 is `log sys⁻¹` (moment form)
    (hℓsys : ∀ x, ENNReal.ofReal (Real.exp ((3 / 2) * ℓr x)) ≤ 1 + 𝔐.sysInv (3 / 2) x) :
    ν = μ := by
  have hμp : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
  have hrow₀ : ∀ q : I.G.Mt, I.G.harmQ q (I.G.dev q).2 ≤ 1 := fun q => (hRS.harm_y q).le
  have hgood₀ := ae_good_of_heights hg hκ 𝔐 x₀ hsupp I.G hmb
    (BackwardMoments.lociCountable hg hκ 𝔐) ν hνM hheight
  obtain ⟨Ech, hcov, hgeom⟩ := hgeom_of_terms hg hκ x₀ hμ herg hsupp hdich huniq hlen I FI O hrow₀
    I7 GD hιs hΦb hιb ν hU hsys hheight hgood₀ hSecR Kc hDiag hdeck hmb hsp
    ⟨Sat17Com.closeStepPos hg hκ x₀ hμ herg hsupp hdich huniq hlen I FI O hrow₀ I7 GD ν hU hsys
      hheight hgood₀ Kc hDiag⟩
  obtain ⟨Echn, hcovn, hgeomn⟩ := hgeomn_of_terms hg hκ x₀ hμ herg hsupp hdich huniq I FI O
    hrow₀ I7 GD hιs hΦb hιb ν hU hheight hgood₀ hSecR Kc hDiag hdeck hmb hsp
    ⟨Sat17Com.closeStepNeg hg hκ x₀ hμ herg hsupp hdich huniq hlen I FI O hrow₀ I7 GD ν hU hsys
      hheight hgood₀ Kc hDiag⟩
  -- Proposition 10.3 (mixed): the clause is a theorem (`Sec10_Mixed/Stages.lean`)
  obtain ⟨EchM, hcovM, hgeomMix⟩ := Sat18Mix.hgeomMix_of_relIso hg hκ x₀ hμ herg hsupp hdich huniq
      hlen
    I FI O hrow₀ I7 GD hιs hΦb hιb I.shear hsp ν hνM hU hsys hheight hgood₀ hSecR Kc hdeck J hmb
        hiso
  -- Proposition 11.1 (relative): the clause is a theorem (`Sec11_Relative/Stages.lean`)
  obtain ⟨EchR, hcovR, hgeomRel⟩ := hgeomRel_holds hg hκ 𝔐 x₀ μ hμ herg hsupp ν hνM hU hheight I I7
    hmb hdeck J hιs hsp FI Kc GD SI hSecR hΦb hιb
  -- the transport domains of Lemma 7.5, one parameter at a time, from the joint input `J`
  have hR : ∀ z ∈ I.G.V.K, Nonempty (I.G.RelTransDomain z) := fun z hz => ⟨J.toDomain ⟨z, hz⟩⟩
  -- Lemma 11.4's Oseledets input from the multiplicative ergodic theorem (`OseledetsRelA.toX`)
  have O114 : OseledetsRelX I.G μ ((I.G.V.N - 2) / 2) ((I.G.V.N - 2) / 2 + I.G.V.r)
      (I.Λ ((I.G.V.N - 2) / 2)) := ORA.toX hMET hμ
  obtain ⟨hΛ0, hΛ, hΛn, hΛ'⟩ := rates_of_I I
  have hgoodν := ae_good_of_heights hg hκ 𝔐 x₀ hsupp I.G hmb
    (BackwardMoments.lociCountable hg hκ 𝔐) ν hνM hheight
  have hrow : ∀ q : I.G.Mt, I.G.harmQ q (I.G.dev q).2 ≤ 1 := fun q => (hRS.harm_y q).le
  have hνM' : ν (μ.support)ᶜ = 0 := by rw [hsupp]; exact hνM
  have hdec := ErgodicDecompositionP.hasErgodicDecomposition_upperTriangular (A := A) hg hκ 𝔐
  have hcomplν := I.ae_complete_of_inputs hg hκ x₀ hμ herg hsupp hdec hdich huniq hlen FI O hrow
    ν hU hsys hheight hgoodν
  have hyν := I.ae_yperp_of_inputs hg hκ x₀ hμ herg hsupp hdich huniq hlen hmb FI O hrow ν hνM
    hU hsys hheight
  -- Lemma `yperp`: the exceptional sources of the pairs of visits
  obtain ⟨δy₀, cy, Cy₀, hY₁⟩ := Sat14Disc.exists_yperp_tail I hg hκ x₀ hμ herg hsupp hdich huniq
    hlen hmb FI O ν hνM hU hsys hheight
  obtain ⟨δy, hδ1, hY₀⟩ := hY₁.exists_le_one
  -- (5.4) with one rate (`Sat6L717.ae_yperpRate_of_inputs`), for Lemma 7.17 at the discrete stages
  obtain ⟨κr, hκr, hYν⟩ := Sat6L717.ae_yperpRate_of_inputs I hg hκ x₀ hμ herg hsupp hdich huniq hlen
    hmb FI O hrow ν hνM hU hsys hheight
  have hlg := I.ae_label_good_complete hg hκ x₀ hμ herg hsupp hdich huniq hlen hmb FI O hrow ν hνM
    hU hsys hheight
  -- Lemma 5.7: `L57Inputs` from Lemma 5.5 (3) and Proposition 5.3 (iii)
  have hL57 : ∀ Fl, I.IsCanonFlag FI ν Fl → I.L57Inputs FI Fl Kc (Γm I) (Γp I) ν :=
    fun Fl hFl => l57Inputs_of hg hκ x₀ hμ herg hsupp hdich huniq I FI O ν hU hgoodν hheight Fl hFl
      Kc hKc hexh (L57R.l57Rest_of_inputs I hg hκ x₀ hμ herg hsupp hdich huniq hlen hRS FI O ν hU
        hsys hheight hgoodν Fl hFl Kc)
  -- the estimates of Lemma 5.7 under the earlier laws, proved (`Top38D.l57Est_earlier`)
  have hL57e : ∀ j : ℕ, ∀ Fl, I.IsCanonFlag FI (ν.map fun y => SL2.aSL (-(j : ℝ)) • y) Fl →
      EarlierLaws.L57Est I FI Fl Kc (Γm I) (Γp I) (ν.map fun y => SL2.aSL (-(j : ℝ)) • y) :=
    fun j Fl hFl => Top38D.l57Est_earlier hg hκ x₀ hμ herg hsupp hdich huniq hlen I hRS FI O ν
      hνM hU hsys hheight hgoodν Kc hKc hexh j Fl hFl
  -- Lemma 7.2 almost surely for the labels, the label facts, Corollary 4.5
  have hc : ∀ lab, IsLabelling ν lab →
      ∀ᵐ z ∂ν, ∀ᵐ q ∂(I.G.lift (lab z)), I.G.comp q ∈ I.G.completeC := by
    intro lab hlab
    filter_upwards [hlg lab hlab] with z hz
    exact I.ae_lift_of_ae (lab z) hz.2
  have hlf : ∀ lab, IsLabelling ν lab → ∀ᵐ z ∂ν, BackwardMoments.IsExceptional id μ (lab z) →
      StageRelV7.RelLabelFacts I (lab z) := by
    intro lab hlab
    filter_upwards [hlg lab hlab, hlab.2] with z hz hl hex
    exact ⟨hl.1, hl.2.1, hz.1, hz.2, hex⟩
  have hgen := fun lab (hlab : IsLabelling ν lab) => LabelGenFlags.ae_hgen_of_top17 hg hκ x₀ hμ
    herg hsupp ν hνM hU hheight hdich huniq I hmb FI lab hlab
  -- Corollary 5.9 at every flag index (`θ_j` is tight)
  have htight : ∀ Fl, I.IsCanonFlag FI ν Fl → ∀ {r : ℕ} (hr1 : r + 1 ≤ I.G.V.N - 2)
      (lab : unitAreaLocus A → Measure (unitAreaLocus A)) (S : Set (Measure (unitAreaLocus A))),
      ν (lab ⁻¹' S) ≠ 0 → StageChartsV2.TightSeq (stageMeas ν lab S) (I.qnPin FI Fl hr1) :=
    fun Fl hFl r hr1 lab S h0 => I.tightSeq_qnPin_any FI hg hκ x₀ hμ herg hsupp hdich huniq O hmb
      ν hνM hU hheight Fl hFl hr1 lab S h0
  -- the reading predicate of Lemma 5.7 for almost every label (`top3`)
  have hRd : ∀ lab, IsLabelling ν lab → ∀ Fl, I.IsCanonFlag FI ν Fl →
      ∀ᵐ z ∂ν, ∀ᵐ x ∂(lab z), I.RdGood FI Fl (I.Gd57 FI Kc (Γm I) (Γp I) Fl) x := by
    intro lab hlab Fl hFl
    have hBG := I.ae_baseGood hg hκ x₀ FI ν hgoodν Fl hFl
    have hGd := I.ae_gd57 FI Fl Kc (Γm I) (Γp I) hrow ν hBG hyν (hL57 Fl hFl)
    refine ae_ae_of_bind ν lab hlab.1 (labelData_of_isLabelling ν hU lab hlab).bind ?_
    filter_upwards [hBG, hGd] with x h1 h2
    exact ⟨h1, h2⟩
  -- `hR57` from the diagonal return charts (`t = 0`)
  have hR57 : ∀ Fl, FlagE I FI ν Kc (Γm I) (Γp I) Fl → ∀ p p' : I.G.Mt,
      I.Good57 FI Fl Kc (Γm I) (Γp I) p → I.Good57 FI Fl Kc (Γm I) (Γp I) p' →
      I.G.comp p = I.G.comp p' → ∃ R : I.G.RelSecondRowCharts p p', ∃ n,
        ∀ j, R.l j ∈ I.retK Kc n p ∧ R.l j ∈ I.retK Kc n p' :=
    fun Fl hFl p p' hp hp' hc => FlagFlow.hR_of_hRd I (hDiag Fl hFl) p p' hp hp' hc
  -- (c) the leaf relation at the labels, proved (`Top35.ae_leafDeckAt_pos/neg`)
  have hleafL : ∀ lab, IsLabelling ν lab → ∀ Fl, FlagE I FI ν Kc (Γm I) (Γp I) Fl → ∀ s,
      ∀ ℓ < (I.G.V.N - 2) / 2, ∀ᵐ z ∂ν, I.ExS s (lab z) → ∀ γ : I.G.Γ,
        ∀ᵐ p ∂(I.G.lift (lab z)),
          LeafDeckAt (I.Dpos FI Kc (Γm I) (Γp I) Fl s ℓ (lab z)) (lab z) γ p := by
    intro lab hlab Fl hFl s ℓ hℓ
    filter_upwards [hc lab hlab, hRd lab hlab Fl hFl.1, hlab.2] with z hzc hzR hzl hE γ
    have := hzl.1
    have hPD := I.posData_exists I7 Fl hFl.1.1 (hR57 Fl hFl) (hL57 Fl hFl.1).gap (lab z) hzR
      hE.2 hℓ
    have hbase : ∀ᵐ p ∂(I.G.lift (lab z)), I.BaseGood FI Fl (I.G.pr p) :=
      I.ae_lift_of_ae (lab z) (hzR.mono fun x hx p hp => hp ▸ hx.1)
    exact Top35.ae_leafDeckAt_pos FI Fl Kc (Γm I) (Γp I) I7 GD hdeck hℓ hE.2 hPD hbase hzc γ
  have hleafLn : ∀ lab, IsLabelling ν lab → ∀ Fl, FlagE I FI ν Kc (Γm I) (Γp I) Fl → ∀ k,
      1 ≤ k → k ≤ (I.G.V.N - 2) / 2 → ∀ᵐ z ∂ν, ∀ γ : I.G.Γ, ∀ᵐ p ∂(I.G.lift (lab z)),
        LeafDeckAt (I.Dneg FI Kc (Γm I) (Γp I) Fl k (lab z)) (lab z) γ p := by
    intro lab hlab Fl hFl k hk1 hkn
    filter_upwards [hc lab hlab, hRd lab hlab Fl hFl.1, hlab.2] with z hzc hzR hzl γ
    have := hzl.1
    have hND := I.negData_exists I7 Fl hFl.1.1 (hR57 Fl hFl) (hL57 Fl hFl.1).gap (lab z) hzR
      hk1 hkn
    have hbase : ∀ᵐ p ∂(I.G.lift (lab z)), I.BaseGood FI Fl (I.G.pr p) :=
      I.ae_lift_of_ae (lab z) (hzR.mono fun x hx p hp => hp ▸ hx.1)
    exact Top35.ae_leafDeckAt_neg FI Fl Kc (Γm I) (Γp I) I7 GD hdeck hk1 hkn hND hbase hzc γ
  -- the null measurability of the stage and case sets (`hnm, hnmn, hnmMix, hnmRel`):
  -- section sets by `SecCaseMeas.nullMeasurableSet_secAt_gW*`, case sets by
  -- `CanonPlanes.hcase_*_canon`, labels by `LabelNullMeasS.nullMeasurableSet_*`
  have := Labels.polishSpace_unitAreaLocus (g := g) (κ := κ) (A := A)
  have hlab1 : ∀ lab, IsLabelling ν lab → ∀ᵐ z ∂ν, lab z univ ≤ 1 := fun lab hlab =>
    hlab.2.mono fun z hz => by have := hz.1; exact measure_univ.le
  have hprobL : ∀ lab, IsLabelling ν lab → ∀ᵐ z ∂ν, IsFiniteMeasure (lab z) := fun lab hlab =>
    hlab.2.mono fun z hz => by have := hz.1; infer_instance
  have hRνF : ∀ Fl, FlagE I FI ν Kc (Γm I) (Γp I) Fl →
      ∀ᵐ x ∂ν, I.RdGood FI Fl (I.Gd57 FI Kc (Γm I) (Γp I) Fl) x :=
    fun Fl hFl => EarlierLaws.ae_rdGood_zero hFl.2.2
  -- the reading predicate and Lemma 7.2 for almost every label, for the law of the labels
  have hGL : ∀ lab, IsLabelling ν lab → ∀ Fl, FlagE I FI ν Kc (Γm I) (Γp I) Fl →
      ∀ᵐ η ∂(ν.map lab), IsFiniteMeasure η ∧ ∀ᵐ x ∂η,
        I.RdGood FI Fl (I.Gd57 FI Kc (Γm I) (Γp I) Fl) x ∧
          ∀ p : I.G.Mt, I.G.pr p = x → I.G.comp p ∈ I.G.completeC :=
    fun lab hlab Fl hFl => Top38D.ae_map_goodLabels hlab.1
      (labelData_of_isLabelling ν hU lab hlab).bind (hprobL lab hlab)
      ((hRνF Fl hFl).and hcomplν)
  have hsecP : ∀ lab, IsLabelling ν lab → ∀ Fl, FlagE I FI ν Kc (Γm I) (Γp I) Fl →
      ∀ ℓ ≤ (I.G.V.N - 2) / 2, NullMeasurableSet
        {η | I.SecAt (I.gWpos FI Fl (I.Gd57 FI Kc (Γm I) (Γp I) Fl) ℓ η) η} (ν.map lab) :=
    fun lab hlab Fl hFl ℓ hℓ => SecCaseMeas.nullMeasurableSet_secAt_gWpos I FI Kc (Γm I) (Γp I) I7
      Fl hFl.1.1 (hR57 Fl hFl) (gap_Γ I) ν lab hlab.1 (labelData_of_isLabelling ν hU lab hlab).bind
      (hprobL lab hlab) (hRνF Fl hFl) hℓ
  have hsecN : ∀ lab, IsLabelling ν lab → ∀ Fl, FlagE I FI ν Kc (Γm I) (Γp I) Fl →
      ∀ k ≤ (I.G.V.N - 2) / 2, NullMeasurableSet
        {η | I.SecAt (I.gWneg FI Fl (I.Gd57 FI Kc (Γm I) (Γp I) Fl) k η) η} (ν.map lab) :=
    fun lab hlab Fl hFl k hk => SecCaseMeas.nullMeasurableSet_secAt_gWneg I FI Kc (Γm I) (Γp I) I7
      Fl hFl.1.1 (hR57 Fl hFl) (gap_Γ I) ν lab hlab.1 (labelData_of_isLabelling ν hU lab hlab).bind
      (hprobL lab hlab) (hRνF Fl hFl) hk
  have hnm : ∀ lab, IsLabelling ν lab → ∀ Fl, FlagE I FI ν Kc (Γm I) (Γp I) Fl → ∀ s,
      ∀ ℓ < (I.G.V.N - 2) / 2, NullMeasurableSet {η | (I.ExS s η ∧
        I.SecAt (I.gWpos FI Fl (I.Gd57 FI Kc (Γm I) (Γp I) Fl) ℓ η) η) ∧
        I.CaseAt (I.DiscC ((I.Dpos FI Kc (Γm I) (Γp I) Fl s ℓ η).zetaU η)) η} (ν.map lab) :=
    fun lab hlab Fl hFl s ℓ hℓ => LabelNullMeasS.nullMeasurableSet_exS_and I I7 hlab s
      (Q := fun η => I.SecAt (I.gWpos FI Fl (I.Gd57 FI Kc (Γm I) (Γp I) Fl) ℓ η) η)
      (R := fun η => I.CaseAt (I.DiscC ((I.Dpos FI Kc (Γm I) (Γp I) Fl s ℓ η).zetaU η)) η)
      (nm_and_of_imp (hsecP lab hlab Fl hFl ℓ hℓ.le)
        (CanonPlanes.hcase_disc_pos_canon I7 GD FI Fl hFl.1.1 Kc (Γm I) (Γp I) (hDiag Fl hFl)
          (gap_Γ I) hlab.1 (labelData_of_isLabelling ν hU lab hlab).bind (hlab1 lab hlab)
          (hRνF Fl hFl) hcomplν hℓ))
  have hnmMix : ∀ lab, IsLabelling ν lab → ∀ Fl, FlagE I FI ν Kc (Γm I) (Γp I) Fl → ∀ s,
      ∀ ℓ < (I.G.V.N - 2) / 2, NullMeasurableSet {η | (I.ExS s η ∧
        I.SecAt (I.gWpos FI Fl (I.Gd57 FI Kc (Γm I) (Γp I) Fl) ℓ η) η) ∧
        I.CaseAt (I.MixC ((I.Dpos FI Kc (Γm I) (Γp I) Fl s ℓ η).zetaU η)) η} (ν.map lab) :=
    fun lab hlab Fl hFl s ℓ hℓ => LabelNullMeasS.nullMeasurableSet_exS_and I I7 hlab s
      (Q := fun η => I.SecAt (I.gWpos FI Fl (I.Gd57 FI Kc (Γm I) (Γp I) Fl) ℓ η) η)
      (R := fun η => I.CaseAt (I.MixC ((I.Dpos FI Kc (Γm I) (Γp I) Fl s ℓ η).zetaU η)) η)
      (nm_and_of_imp (hsecP lab hlab Fl hFl ℓ hℓ.le)
        (CanonPlanes.hcase_mix_pos_canon I7 GD FI Fl hFl.1.1 Kc (Γm I) (Γp I) (hDiag Fl hFl)
          (gap_Γ I) hlab.1 (labelData_of_isLabelling ν hU lab hlab).bind (hlab1 lab hlab)
          (hRνF Fl hFl) hcomplν hℓ))
  have hnmn : ∀ lab, IsLabelling ν lab → ∀ Fl, FlagE I FI ν Kc (Γm I) (Γp I) Fl → ∀ k, 1 ≤ k →
      k ≤ (I.G.V.N - 2) / 2 → NullMeasurableSet {η | ((BackwardMoments.IsExceptional id μ η ∧
        I.SecAt (I.gWneg FI Fl (I.Gd57 FI Kc (Γm I) (Γp I) Fl) k η) η) ∧
        Module.finrank ℝ (I.relStab η) = I.G.V.r) ∧
        I.CaseAt (I.DiscC ((I.Dneg FI Kc (Γm I) (Γp I) Fl k η).zetaU η)) η} (ν.map lab) :=
    fun lab hlab Fl hFl k hk1 hkn => LabelNullMeasS.nullMeasurableSet_exc_finrank_and I I7 hlab
      I.G.V.r (Q := fun η => I.SecAt (I.gWneg FI Fl (I.Gd57 FI Kc (Γm I) (Γp I) Fl) k η) η)
      (R := fun η => I.CaseAt (I.DiscC ((I.Dneg FI Kc (Γm I) (Γp I) Fl k η).zetaU η)) η)
      (nm_and_of_imp (hsecN lab hlab Fl hFl k hkn)
        (CanonPlanes.hcase_neg_canon I7 GD FI Fl hFl.1.1 Kc (Γm I) (Γp I) (hDiag Fl hFl)
          (gap_Γ I) hlab.1 (labelData_of_isLabelling ν hU lab hlab).bind (hlab1 lab hlab)
          (hRνF Fl hFl) hcomplν hk1 hkn))
  have hnmRel : ∀ lab, IsLabelling ν lab → ∀ Fl, FlagE I FI ν Kc (Γm I) (Γp I) Fl → ∀ s,
      NullMeasurableSet {η | ((BackwardMoments.IsExceptional id μ η ∧
        I.SecAt (I.gWpos FI Fl (I.Gd57 FI Kc (Γm I) (Γp I) Fl) ((I.G.V.N - 2) / 2) η) η) ∧
        Module.finrank ℝ (I.relStab η) = s) ∧ ¬ I.relStab η = I.G.V.K} (ν.map lab) :=
    fun lab hlab Fl hFl s => LabelNullMeasS.nullMeasurableSet_exc_finrank_ne I I7 hlab s
      (Q := fun η =>
        I.SecAt (I.gWpos FI Fl (I.Gd57 FI Kc (Γm I) (Γp I) Fl) ((I.G.V.N - 2) / 2) η) η)
      (hsecP lab hlab Fl hFl _ le_rfl)
  -- Lemma 11.4 and the tails of §11
  have hhoro := Top17.hhoro_of_cell I.G ((I.G.V.N - 2) / 2) _ _ O114 hinvR ℓr hℓr hpm hMm hmom
    hq₁ hMg HaarCells.ηSL HaarCells.hcell_ηSL hΦm
  have HL : RelFlat.L114 (relWalkPin hg hκ 𝔐 x₀ ν hheight I FI SI)
      (I.Λ ((I.G.V.N - 2) / 2)) :=
    RelFlat.l114_of_flat I (relWalkPin hg hκ 𝔐 x₀ ν hheight I FI SI)
      (fun a => (hheight a.1 a.2).choose_spec.1) (fun a h x => excludedLoci_smul_iff a h x) μ
      (RelFlat.ae_good I.G) hBadm _ O114 ℓr hℓr hC₀ hqm hCz hpm hMm hmom EFW hinvR herg
      HaarCells.ηSL HaarCells.hqi_ηSL hΦm hhoro
      (hdense_of_inputs I hμ FI O114 ℓr hℓr hpm hMm hmom hq₁ hMg hΦm)
      (Top18.hclass_relWalkPin hg hκ 𝔐 x₀ μ hμ herg hsupp ν hheight hdich huniq I FI SI)
  have HA := relTailsUp_stratum hg hκ x₀ hμ herg hsupp hdich huniq hlen I FI O ν hU hsys
    hheight hgoodν
  have HU := Sat10Top.shearTailU I ν hgoodν
    (measurable_const.add (𝔐.lowerSemicontinuous_sysInv hg hκ (by norm_num)).measurable)
    (Sat10Top.integral_one_add ν hsys) ℓr hℓsys hq₁ hMg
  have HS := fun Fl (hFl : I.IsCanonFlag FI ν Fl) => RelPrefix58.relPrefixTail_stratum I FI Fl hg
    hκ x₀ hμ herg hsupp hdich huniq hlen O ν hU hsys hheight hgoodν hFl
  refine backward_moment_criterion_closingSK35 hg hκ 𝔐 x₀ μ hμ herg hsupp ν hνM hU hsys hheight
    hdich huniq hlen B hB I Wt hW I7 hmb hdeck hR FI O hrow Kc (Γm I) (Γp I) hL57 hL57e ?_ ?_
    ?_ ?_ ?_ ?_ ?_ ?_
  · -- `hdeckθ` at the labels: the leaf relation, proved (`Top35.ae_leafDeckAt_pos`)
    intro lab hlab Fl hFl s ℓ hℓ
    filter_upwards [hleafL lab hlab Fl hFl s ℓ hℓ] with z hz hex _ γ
    filter_upwards [hz hex γ] with p hp _
    exact hp.theta
  · intro lab hlab Fl hFl k hk1 hkn
    filter_upwards [hleafLn lab hlab Fl hFl k hk1 hkn] with z hz _ γ
    filter_upwards [hz γ] with p hp _
    exact hp.theta
  · -- Lemma 7.16 per unit with the data's own direction (`ae_cosetData_canon`), positive
    intro lab hlab Fl hFl s ℓ hℓ
    have hgL := ae_ae_of_bind ν lab hlab.1 (labelData_of_isLabelling ν hU lab hlab).bind hgoodν
    have hcL := ae_ae_of_bind ν lab hlab.1 (labelData_of_isLabelling ν hU lab hlab).bind hcomplν
    have h := Top34.ae_cosetData_canon I I7 GD hg hκ x₀ ν hU lab hlab hheight hyν hcomplν hgoodν
      (fun η => I.ExS s η ∧ I.SecAt (I.gWpos FI Fl (I.Gd57 FI Kc (Γm I) (Γp I) Fl) ℓ η) η ∧
        I.CaseAt (I.ScalC ((I.Dpos FI Kc (Γm I) (Γp I) Fl s ℓ η).zetaU η)) η)
      (fun η => I.Dpos FI Kc (Γm I) (Γp I) Fl s ℓ η)
      (fun η => I.gEpos FI Fl (I.Gd57 FI Kc (Γm I) (Γp I) Fl) ℓ η) (by
        filter_upwards [hgL, hcL, hRd lab hlab Fl hFl.1, hlab.2]
          with z hzg hzc hzR hzl hE
        have := hzl.1
        have hPD := I.posData_exists I7 Fl hFl.1.1 (hR57 Fl hFl) (hL57 Fl hFl.1).gap (lab z) hzR
          hE.1.2 hℓ
        have hDs := I.Dpos_spec FI Kc (Γm I) (Γp I) hPD
        have hbase : ∀ᵐ p ∂(I.G.lift (lab z)), I.BaseGood FI Fl (I.G.pr p) :=
          I.ae_lift_of_ae (lab z) (hzR.mono fun x hx p hp => hp ▸ hx.1)
        refine ⟨Top34.ae_frameFacts_pos FI Fl Kc (Γm I) (Γp I) hℓ hE.1.2 hDs hbase,
          fun γ => ?_, ?_⟩
        · filter_upwards [Top35.ae_leafDeckAt_pos FI Fl Kc (Γm I) (Γp I) I7 GD hdeck hℓ hE.1.2
              hPD hbase (I.ae_lift_of_ae (lab z) hzc) γ,
            Top34.ae_frameDeck_pos FI Fl Kc (Γm I) (Γp I) hℓ hE.1.2 hDs hbase γ] with p h1 h2 _
          exact h1.deckFrameAt h2
        exact ⟨
          I.linkE_Dpos_of_case Fl s ℓ (lab z) hzg hzc hE.2.2,
          I.ae_good_pos I7 FI Fl Kc (Γm I) (Γp I) (hR57 Fl hFl) (hL57 Fl hFl.1).gap (lab z) hzR
            hzc hE.1.2 hℓ (I.Dpos_spec FI Kc (Γm I) (Γp I) hPD) hE.2.1, hE.2.2⟩)
    exact h.mono fun _ h hex hsec hsc => h ⟨hex, hsec, hsc⟩
  · -- negative stages
    intro lab hlab Fl hFl k hk1 hkn
    have hgL := ae_ae_of_bind ν lab hlab.1 (labelData_of_isLabelling ν hU lab hlab).bind hgoodν
    have hcL := ae_ae_of_bind ν lab hlab.1 (labelData_of_isLabelling ν hU lab hlab).bind hcomplν
    have h := Top34.ae_cosetData_canon I I7 GD hg hκ x₀ ν hU lab hlab hheight hyν hcomplν hgoodν
      (fun η => (BackwardMoments.IsExceptional id μ η ∧ I.relStab η = I.G.V.K) ∧
        I.SecAt (I.gWneg FI Fl (I.Gd57 FI Kc (Γm I) (Γp I) Fl) k η) η ∧
        I.CaseAt (I.ScalC ((I.Dneg FI Kc (Γm I) (Γp I) Fl k η).zetaU η)) η)
      (fun η => I.Dneg FI Kc (Γm I) (Γp I) Fl k η)
      (fun η => I.gEneg FI Fl (I.Gd57 FI Kc (Γm I) (Γp I) Fl) k η) (by
        filter_upwards [hgL, hcL, hRd lab hlab Fl hFl.1, hlab.2]
          with z hzg hzc hzR hzl hE
        have := hzl.1
        have hND := I.negData_exists I7 Fl hFl.1.1 (hR57 Fl hFl) (hL57 Fl hFl.1).gap (lab z) hzR
          hk1 hkn
        have hDs := I.Dneg_spec FI Kc (Γm I) (Γp I) hND
        have hbase : ∀ᵐ p ∂(I.G.lift (lab z)), I.BaseGood FI Fl (I.G.pr p) :=
          I.ae_lift_of_ae (lab z) (hzR.mono fun x hx p hp => hp ▸ hx.1)
        refine ⟨Top34.ae_frameFacts_neg FI Fl Kc (Γm I) (Γp I) hk1 hkn hDs hbase,
          fun γ => ?_, ?_⟩
        · filter_upwards [Top35.ae_leafDeckAt_neg FI Fl Kc (Γm I) (Γp I) I7 GD hdeck hk1 hkn hND
              hbase (I.ae_lift_of_ae (lab z) hzc) γ,
            Top34.ae_frameDeck_neg FI Fl Kc (Γm I) (Γp I) hk1 hkn hDs hbase γ] with p h1 h2 _
          exact h1.deckFrameAt h2
        exact ⟨
          I.linkE_Dneg_of_case Fl k (lab z) hzg hzc hE.2.2,
          I.ae_good_neg I7 FI Fl Kc (Γm I) (Γp I) (hR57 Fl hFl) (hL57 Fl hFl.1).gap (lab z) hzR
            hzc hk1 hkn (I.Dneg_spec FI Kc (Γm I) (Γp I) hND) hE.2.1, hE.2.2⟩)
    exact h.mono fun _ h hex hsk hsec hsc => h ⟨⟨hex, hsk⟩, hsec, hsc⟩
  · -- Proposition 10.3 at every positive stage from `StageMixV25L` (label form of the closing).
    -- The statement concerns `lab z` at `ν`-almost every `z`, so it is enough to prove it for
    -- one labelling of `ν` (`BoxFlow.ae_eq_of_isLabelling`); we take one that also labels every
    -- earlier law (`MixedLeaf.exists_isLabelling_earlier`; Definition 2.4, tex 992–994: the
    -- label is a function of the point, and the builder reads it at the earlier points)
    intro lab₀ hlab₀ Fl hFl s ℓ hℓ
    have : PolishSpace (unitAreaLocus A) := Labels.polishSpace_unitAreaLocus (g := g) (κ := κ)
    obtain ⟨lab, hlab, hlabE⟩ := MixedLeaf.exists_isLabelling_earlier ν hU
    suffices key : ∀ᵐ z ∂ν, I.ExS s (lab z) →
        I.SecAt (I.gWpos FI Fl (I.Gd57 FI Kc (Γm I) (Γp I) Fl) ℓ (lab z)) (lab z) →
          ¬ I.CaseAt (I.MixC ((I.Dpos FI Kc (Γm I) (Γp I) Fl s ℓ (lab z)).zetaU (lab z)))
            (lab z) by
      filter_upwards [key, BoxFlow.ae_eq_of_isLabelling hlab₀ hlab] with z hz he
      rw [he]
      exact hz
    -- the stage data and the coset line of the hypothesis (chosen before `S`)
    obtain ⟨Pc, hPcE⟩ : ∃ Pc, Pc = Sat14.DlMix I7 GD FI Fl hFl.1.1 ν lab s ℓ := ⟨_, rfl⟩
    obtain ⟨hPc, hOr, hOe, hEb⟩ := Sat14.DlMix_spec I7 GD FI Fl hFl.1.1 (s := s) Kc (Γm I) (Γp I)
      (hDiag Fl hFl) (gap_Γ I) hU hlabE hFl.2.2 hcomplν hℓ
    rw [← hPcE] at hPc hOr hOe hEb
    obtain ⟨Bq, hBqm, hLA⟩ := hgeomMix hνM' hcomplν lab hlab hlabE Fl hFl (hDiag Fl hFl) s ℓ hℓ
      Pc hPcE hPc hOr hOe hEb
    have hDl := Sat10Mix.posStageData_zero FI Fl Kc (Γm I) (Γp I) hlab.1 hPc
    -- the data are the paper's data at the label of almost every point; their cases are those
    -- of `Dpos` (`Top38D.ae_map_caseAt_iff_Dpos`)
    have hDl' : ∀ᵐ η ∂(ν.map lab), Module.finrank ℝ (I.relStab η) = s →
        CaseQFree.PosDataQ FI Fl Kc (Γm I) (Γp I) s ℓ η (Pc.D η) := hDl
    have hiff := Top38D.ae_map_caseAt_iff_Dpos FI Fl Kc (Γm I) (Γp I) I7 hFl.1.1 (hR57 Fl hFl)
      (gap_Γ I) (hGL lab hlab Fl hFl) hℓ hDl
    have h := MixRel22.mix_excluded_stage_of_V25L I (I.relModelInOf I7 hdeck hμ herg J) GD I7 hιb
      (rateSetting hg hκ 𝔐 x₀ μ hμ herg hsupp ν hheight hdich huniq I FI O) ν hνM'
      hcomplν lab (labelData_of_isLabelling ν hU lab hlab)
      (fun η => I.ExS s η ∧ I.SecAt (I.gWpos FI Fl (I.Gd57 FI Kc (Γm I) (Γp I) Fl) ℓ η) η)
      Pc (Sat10Mix.lineJ Pc I7 GD) (Sat10Mix.measurable_lineJ Pc I7 GD) Bq hBqm ℓ s
      rfl hΛ0 (fun h0 => hΛ ℓ (Nat.pos_of_ne_zero h0) hℓ) Fl (Sat10Mix.lenIdx_le I hℓ)
      -- the length test at the canonical flag (tex 4377-4404)
      (fun hd Ch => Sat10Mix.exists_lenConst I FI Fl _ hd hg hκ x₀ hμ herg hsupp hdich huniq O hmb ν
        hνM hU
        hheight hFl.1 Ch)
      -- the growth events of Lemma 10.1 at the visits (tex 4236-4256)
      (Sat15Mix.exists_growC hg hκ x₀ hμ herg hsupp hdich huniq hlen I FI O ν hU hsys hheight
        hgoodν hFl.1 (Sat10Mix.lenIdx_le I hℓ) (Sat15Mix.two_iM_le I hℓ)) hιs EchM hcovM
      (Top38D.nm_case_congr (hnmMix lab hlab Fl hFl s ℓ hℓ)
        (hiff.mono fun η hη hP => (hη hP.1.2 hP.2).2)) ?_
    · -- back to the case of `Dpos` (the case partition of the closing argument)
      filter_upwards [h, ae_of_ae_map hlab.1.aemeasurable hiff] with z hz hi h1 h2 hm
      exact hz ⟨h1, h2⟩ ((hi h1.2 h2).2.2 hm)
    intro S hSm hSsub hF k hk γ hγ
    -- the section volume along the enlarged planes at the labels of every visit (Lemmas 7.14, 7.16;
    -- tex 2609-2610, 4117-4124; `Sat10Mix.secVolE_top`)
    have hvol := Sat10Mix.secVolE_top I7 GD FI Fl Kc (Γm I) (Γp I) hg hκ x₀ hμ herg hsupp hdich
      huniq hlen
      hmb O hrow hdeck (hDiag Fl hFl) (gap_Γ I) hνM hU hsys hheight hgoodν hcomplν hlab hlabE
        hFl.2.2 hℓ Pc hPc
      Bq S hSsub
    -- the facts at the earlier points and the transport of the mixed vector to the terminal label
    -- (tex 2457–2482, 4111–4117, 4408–4412)
    have hTv := Sat16Mix.ae_visFlagS I7 GD FI Fl Kc (Γm I) (Γp I) hdeck (hDiag Fl hFl) (gap_Γ I) hℓ
      ν hU hlab (labelData_of_isLabelling ν hU lab hlab) hlabE Pc hPc hOr hOe Bq hSm
      (fun η hη => (hSsub hη).1.1.2)
      (hvol.mono fun ζ h hζ j => (h hζ j).1)
      (Sat10Mix.ae_ae_mixEarlier hU hlabE hFl.2.2)
      (Sat10Mix.ae_ae_mixEarlier hU hlabE (Sat8Rel.ae_complete_earlier ν hcomplν)) hcomplν
      hgoodν hFl.1.1 hFl.2.2 hg hκ x₀ hheight hFl.1 hFl.2.1
    obtain ⟨Gd, hGd, hGd1, hGd2⟩ := Sat14Mix.exists_goodSet hlab.1 hSm hTv
    obtain ⟨B', q, hBq⟩ := hLA S hSm hSsub hvol Gd hGd hGd1 hGd2 hF k hk γ hγ
    refine ⟨B', q, fun bud hbud => ?_⟩
    obtain ⟨η₀, hη₀, hPq⟩ := hBq bud hbud
    obtain ⟨Cq, hCq⟩ := htight Fl hFl.1 (I.rkP_succ_le hℓ) lab S hF.out η₀ hη₀
    obtain ⟨D, ⟨b₀, hb₀, L₀, hL₀, hDe⟩, hD⟩ := hPq Cq hCq
    -- the frame of the constructed atlas is turned toward `y` (tex 4865)
    have hFA := Sat16Mix.firstAt_atlas I7 GD FI ν hFl.1.1 hlab.1 _ b₀ hb₀ L₀ hL₀ hDe
    -- "we work at late retained hits, where `|α|` is arbitrarily small" (tex 4149–4150)
    have hAl := MixRel22.smallAl_of_lowV fun ε hε =>
      Sat16Mix.exists_lowV_mass I7 GD FI Fl Kc (Γm I) (Γp I) hg hκ x₀ hμ herg hsupp hdich huniq O ν
        hgoodν hU hheight hFl.1.1 hFl.1 (Sat8Rel.liftTail_stratum hg hκ x₀ hμ herg hsupp hdich
          huniq hlen I FI O ν hU hsys hheight hgoodν Fl hFl.2.1 (ℓ + 1) hℓ)
        hdeck (hDiag Fl hFl) (gap_Γ I) hℓ hlab (labelData_of_isLabelling ν hU lab hlab) hlabE Pc
        hPc hOr hOe Bq hSm (hvol.mono fun ζ h hζ j => (h hζ j).1)
        (Sat10Mix.ae_ae_mixEarlier hU hlabE hFl.2.2)
        (Sat10Mix.ae_ae_mixEarlier hU hlabE (Sat8Rel.ae_complete_earlier ν hcomplν)) hε
    -- the facts of the enlarged planes at every visit (tex 4102-4124, 4408-4416): premise of Lemma
    -- 9.2 along them (`Sat11Mix.EnlRet.enlIncP`)
    have hEF : ∀ (L : ℝ) (hL0 : 0 < L), ∀ᵐ ζ ∂ν, lab ζ ∈ S → ∀ j : ℕ,
        Sat10Inc.EnlFacts (Sat10Inc.enlMix D Pc.D
          (Sat10Mix.DmL Pc.D (Sat10Mix.lineJ Pc I7 GD) (Sat10Mix.measurable_lineJ Pc I7 GD) Bq)
          (Sat10Inc.measurable_eMix GD hlab.1 Pc _ (Sat10Mix.measurable_lineJ Pc I7 GD)) hL0)
          (Sat10Inc.bwd j (lab ζ)) := fun L hL0 =>
      Sat10Inc.ae_enlFacts_mix I7 FI Fl Kc (Γm I) (Γp I) (hDiag Fl hFl) (gap_Γ I) hℓ hU hlab
        hlabE hFl.2.2 (by omega) (.of_forall fun ζ hζ => (hSsub hζ).1.1.2)
        (fun j => ae_of_ae_map hlab.1.aemeasurable
          ((Sat10Mix.ae_map_mixEarlier_iff hlab.1).1 hPc j))
        (Sat16Mix.ae_stgPlane_visit I7 GD FI Fl Kc (Γm I) (Γp I) hFl.1.1 hU hlab hlabE
          (hDiag Fl hFl) (gap_Γ I) hFl.2.2 hcomplν hℓ.le fun η hη => (hSsub hη).1.1.2)
        (hvol.mono fun ζ h hζ j => (h hζ j).2)
    -- the retained set over regular points of the section, and the constants of the chart grid
    obtain ⟨ε₀, εg, hε₀, hεg, hD⟩ := hD hEF
    -- the compact terminal graph of the stage (tex 2321–2325)
    obtain ⟨Gr⟩ := Sat10Rel.exists_stageGraph_stratum (I.relModelInOf I7 hdeck hμ herg J) FI hg hκ
      x₀ hsupp hdich huniq hmb ν hνM hU hheight hcomplν hlab hSm s
      (fun η hη => (hSsub hη).1.1.1) (fun η hη => (hSsub hη).1.1.2) hεg
    obtain ⟨Kr₀, hKrR, hKrm, hKrl⟩ := Sat12Com.exists_retReg_atl hg hκ 𝔐 x₀ hμ herg hsupp
      hdich huniq ν hνM hU hheight GD hΦb hSecR.secReg hcomplν D (fun _ => ⊤) S hε₀
    obtain ⟨c, a, R, δ, pidx, ha, hR0, hδ, hpm, hpf, hGG⟩ := Sat12Mix.gridGiven_mixSkel21 (ν := ν)
      (S := S) (Sat10Top.rsys_lb hg hκ 𝔐 hμ herg) I7 hιb D hKrR
    -- the bridge of Lemma 4.2 on the stage
    obtain ⟨εb, hεb, hDB⟩ := hD Gr Kr₀ hKrm hKrR hKrl c a R δ pidx ha hR0 hδ hpm hpf
    obtain ⟨δB, hδB, hδε⟩ := Sat14Com.exists_share hεb
    obtain ⟨CrB, hBr⟩ := Sat14Com.exists_goodBridge_stg I7 GD hg hκ x₀ hμ herg hsupp hU
      hsys hheight hdich huniq hlen O hιs hlab hlabE hνM' hcomplν (hDiag Fl hFl) (gap_Γ I) hFl
      hℓ.le (Sat8Rel.stage_dim_le I hF.out (fun _ hη => (hSsub hη).1.1.2) hℓ.le) D (fun _ => ⊤)
      hSm (fun η hη => (hSsub hη).1.1.2) hF.out hδB
    obtain ⟨K, ⟨hKc, hKa, hKC⟩, hKm, hKB, hKq, hd, εI, Cm, h3, hev⟩ := hDB CrB
    obtain ⟨Bg, h1, h2, e3, e4⟩ := hBr K.dc hd
    have h4 : 2 * Bg.δK < εb := by rw [e4]; exact hδε
    subst e3
    refine ⟨_, _, D, fun _ => ⊤, by omega, Gd,
      ⟨hGd, hGd1, fun ω h j => (hGd2 ω h j).1, Sat10Inc.label_at_visit hlab hlabE, hEF⟩, εg, Gr,
        ⟨by omega, ?_, hEF⟩, hFA, hAl, K, hKm, hKB,
          hKq, hd, Bg, εb, εI, Cm, h1, h2,
      h3, h4, hev.mono fun _ ⟨T, hTq, _, _, hTk, hTg, hTc⟩ => ⟨T,
        fun ω h j => by
          rw [Sat16Mix.iM_lenIdx I hℓ]; exact hGd2 ω (hTg h) j,
        ⟨fun ω h j => by
          rw [Sat16Mix.iM_lenIdx I hℓ]; exact hGd2 ω h j,
          hTq.trans (Sat16Mix.qnPin_congr I FI Fl (Sat10Mix.lenIdx_succ I hℓ).symm _ _)⟩, fun jl =>
        hGG hKc hKa hKC hTk (fun ω h => (hGd2 ω (hTg h) 0).1.2.1) hTc, by
        obtain ⟨Cs, hCs, hGs⟩ := T.hGsc
        obtain ⟨c', hc'⟩ := Sat13Mix.exists_initBd GD (Sat10Top.rsys_lb hg hκ 𝔐 hμ herg) hKrR hCs
        obtain ⟨n, tp, cr, Ri, hIc⟩ := Sat15Mix.exists_initCont_cpt GD
          (Sat10Top.rsys_lb hg hκ 𝔐 hμ herg) hKrR hCs
        exact ⟨⟨c', hc'.mono hTk hGs⟩, n, tp, cr, Ri,
          hIc.mono hTk hGs⟩⟩⟩
    unfold MixedCase.mixedIncRate
    push_cast
    linarith
  · -- Proposition 11.1 from `Rel24.StageRelIn24` (`Rel24.rel_excluded_of_stageRelIn24`)
    -- As for the mixed case it is enough to prove the statement for one labelling of `ν`, taken
    -- to label every earlier law too (the plaque atlas reads the label at the earlier points)
    intro lab₀ hlab₀ Fl hFl
    have : PolishSpace (unitAreaLocus A) := Labels.polishSpace_unitAreaLocus (g := g) (κ := κ)
    obtain ⟨lab, hlab, hlabE⟩ := MixedLeaf.exists_isLabelling_earlier ν hU
    suffices key : ∀ᵐ z ∂ν, BackwardMoments.IsExceptional id μ (lab z) →
        I.SecAt (I.gWpos FI Fl (I.Gd57 FI Kc (Γm I) (Γp I) Fl) ((I.G.V.N - 2) / 2) (lab z))
          (lab z) → I.relStab (lab z) = I.G.V.K by
      filter_upwards [key, BoxFlow.ae_eq_of_isLabelling hlab₀ hlab] with z hz he
      rw [he]
      exact hz
    have h := Rel24.rel_excluded_of_stageRelIn24 I FI.proper
      (I.relModelInOf I7 hdeck hμ herg J) ν hνM' hcomplν
      lab (labelData_of_isLabelling ν hU lab hlab)
      (fun η => BackwardMoments.IsExceptional id μ η ∧
        I.SecAt (I.gWpos FI Fl (I.Gd57 FI Kc (Γm I) (Γp I) Fl) ((I.G.V.N - 2) / 2) η) η)
      ((I.G.V.N - 2) / 2) I.Λ hΛn EchR hcovR
      (fun s => hnmRel lab hlab Fl hFl s) ?_
    · exact h.mono fun z hz h1 h2 => hz ⟨h1, h2⟩
    intro s S hSm hSsub hF e he
    intro γ hγ
    obtain ⟨B', q, hBq⟩ := hgeomRel HL HA HU hνM' hcomplν lab hlab hlabE Fl hFl
      (HS Fl hFl.1) s S hSm hSsub hF e he γ hγ
    refine ⟨B', q, fun bud hbud => ?_⟩
    obtain ⟨εb₀, hεp, hεb₀, hCrD⟩ := hBq bud hbud
    obtain ⟨Cr, hCr⟩ := Sat13Rel.exists_regCpt hg hκ 𝔐 x₀ hμ herg hdich huniq ν hνM hνM' hU hheight
      hSecR.secReg lab S (ENNReal.div_pos (tsub_pos_of_lt hεb₀).ne' (by norm_num :
          (6 : ℝ≥0∞) ≠ ⊤)).ne'
    obtain ⟨D, ⟨b₀, hb₀, L, hL, hD⟩, hLA⟩ := hCrD Cr hCr
    -- the section laws have no atoms, from the flags at the earlier laws
    have hna : Sat7Rel.SecNoAtom D.toLabelAtlasL.toPlaqueAtlas (stageMeas ν lab S) :=
      hD ▸ Sat8Rel.secNoAtom_stageAtlas I7 GD FI ν hFl.1.1 hU hlab hlabE Kc (Γm I) (Γp I)
        (hDiag Fl hFl) (hL57 Fl hFl.1).gap hFl.2.2 hgoodν hcomplν le_rfl _ hSm
        (fun _ hη => (hSsub hη).1.2) b₀ hb₀ L hL _
    have hr1 := CocyclePinS.one_le_r_of_relStab_ne I ν lab S (fun _ hη => (hSsub hη).2) hF.out
    have VP := Sat10Top.visitPrem hg hκ x₀ hμ herg hsupp hdich huniq hlen I FI O ν hU hsys
      hheight hgoodν (by omega) Fl hFl.2.1 (relWalkPin hg hκ 𝔐 x₀ ν hheight I FI SI)
      (basePin hg hκ 𝔐 x₀ ν hU hheight I FI SI) rfl ℓr hℓr hℓsys hC₀ hqm hCz
    obtain ⟨hq1, hEe, hHr⟩ := hLA hna VP (hDiag Fl hFl)
    -- the bridge of Lemma 4.2 on the stage
    obtain ⟨δB, hδB, hδε⟩ := Sat14Com.exists_share hεp
    obtain ⟨CrB, hBr⟩ := Sat14Com.exists_goodBridge_stg I7 GD hg hκ x₀ hμ herg hsupp hU
      hsys hheight hdich huniq hlen O hιs hlab hlabE hνM' hcomplν (hDiag Fl hFl) (gap_Γ I) hFl
      le_rfl (Sat8Rel.stage_dim_le I hF.out (fun _ hη => (hSsub hη).1.2) le_rfl) D (fun _ => ⊤)
      hSm (fun η hη => (hSsub hη).1.2) hF.out hδB
    obtain ⟨K, hKm, hKB, hKq, hd, Bg, εb, εI, Cm, h1, h2, h3, h4, hev⟩ :=
      hgeomRel_tail hg hκ 𝔐 x₀ μ hμ herg hsupp ν hνM hU hheight hdich huniq I I7 hmb hdeck J FI O
        Kc GD hΦb EchR SI HL HA HU hνM' hcomplν lab hlab hlabE Fl hFl (HS Fl hFl.1) s S hSm hSsub
        e hEe γ B' q hq1 bud D hna VP εb₀ hεb₀ Cr hCr (hDiag Fl hFl) hιb hSecR.secReg
        (Sat14Rel.firstY_atlas I7 GD FI ν hFl.1.1 hU hlabE hlab Kc (Γm I) (Γp I) (hDiag Fl hFl)
          (hL57 Fl hFl.1).gap hFl.2.2 hcomplν hSm (fun _ hη => (hSsub hη).1.2) le_rfl _ b₀ hb₀ L hL
          _ hD)
        (fun hF' Kr L Gs a1 a2 a3 Cx Cy a4 a5 a6 cI a7 cG aG RG δ pidx a8 a9 a10 a11 a12 => by
          obtain ⟨PD, c1, εg, εS, c2, c3, H⟩ := hHr hF' Kr L Gs a1 a2 a3 Cx Cy a4 a5 a6 cI a7
            cG aG RG δ pidx a8 a9 a10 a11 a12
          refine ⟨PD, c1, εg, εS, c2, c3, fun CS Cl d1 d2 Gr Kr₂ L₂ d3 d4 Cy₂ d5 d6 => ?_⟩
          obtain ⟨K, k1, k2, k3, hd, εI, Cm, k4, hev⟩ :=
            H CS Cl d1 d2 Gr Kr₂ L₂ d3 d4 Cy₂ d5 d6 CrB
          obtain ⟨Bg, b1, b2, e3, e4⟩ := hBr K hd
          rw [← e3] at hev
          exact ⟨K, k1, k2, k3, hd, Bg, εI, Cm, b1, b2, k4, by rw [e4]; exact hδε, hev⟩)
    obtain ⟨h₀, j₀, hl⟩ := StageMixRelV9.gb7_loss hνM' hcomplν Bg
      (mul_pos K.hKJ (Real.exp_pos (-Cm))) hγ h3 h4
    refine ⟨_, _, D.toLabelAtlasL.toPlaqueAtlas, K, hKm, hKB, hKq, ?_⟩
    filter_upwards [hev, eventually_ge_atTop h₀] with hh ⟨T⟩ hhh
    -- the builder has no field about rays: no label facts of Lemma 7.17 are needed
    refine ⟨εb, εI, Real.exp Bg.Cr, I.Λ ((I.G.V.N - 2) / 2), Cm,
      relWalkPin hg hκ 𝔐 x₀ ν hheight I FI SI, I.Λ ((I.G.V.N - 2) / 2), HL,
      basePin hg hκ 𝔐 x₀ ν hU hheight I FI SI, HA, HU, (I.G.V.N - 2) / 2,
      I.canonFrames FI Fl ((I.G.V.N - 2) / 2),
      I.Λ ((I.G.V.N - 2) / 2 - 1) - I.Λ ((I.G.V.N - 2) / 2), HS Fl hFl.1, rfl,
      CocyclePinS.canonFrames_hPSm I FI ν Fl hFl.1, CocyclePinS.canonFrames_hPSi I FI Fl, VP, hna,
      rfl, T,
      Real.exp_pos _, rfl, ?_⟩
    refine ⟨max T.jl₀ j₀, le_max_left _ _, fun j => ?_⟩
    have := hl hh hhh (max T.jl₀ j₀) (le_max_right _ _) j
    rw [h1, h2] at this
    exact this
  · -- Proposition 9.8 at every positive stage from `StageRestGB24F`
    -- (`disc_excluded_stage_base` after `StageRestGB24F.toGB24`)
    -- As for the mixed case it is enough to prove the statement for one labelling of `ν`, taken
    -- to label every earlier law too (the builder reads the label at the earlier points)
    intro lab₀ hlab₀ Fl hFl s ℓ hℓ
    have : PolishSpace (unitAreaLocus A) := Labels.polishSpace_unitAreaLocus (g := g) (κ := κ)
    obtain ⟨lab, hlab, hlabE⟩ := MixedLeaf.exists_isLabelling_earlier ν hU
    suffices key : ∀ᵐ z ∂ν, I.ExS s (lab z) →
        I.SecAt (I.gWpos FI Fl (I.Gd57 FI Kc (Γm I) (Γp I) Fl) ℓ (lab z)) (lab z) →
          ¬ I.CaseAt (I.DiscC ((I.Dpos FI Kc (Γm I) (Γp I) Fl s ℓ (lab z)).zetaU (lab z)))
            (lab z) by
      filter_upwards [key, BoxFlow.ae_eq_of_isLabelling hlab₀ hlab] with z hz he
      rw [he]
      exact hz
    have hgoodL : ∀ᵐ z ∂ν, ∀ᵐ x ∂(lab z), x ∈ I.G.good :=
      ae_ae_of_bind ν lab hlab.1 (labelData_of_isLabelling ν hU lab hlab).bind hgoodν
    -- the stage data of the hypothesis (chosen before `S`); their cases are those of `Dpos`
    have hgeomD := hgeom hνM' hcomplν δy cy Cy₀ hY₀ lab hlab hlabE Fl hFl s ℓ hℓ
    have hLD := labelData_of_isLabelling ν hU lab hlab
    set Dl := (Sat13Disc.DlPos I7 GD FI Fl hFl.1.1 ν lab s ℓ).D with hDle
    have hDl : Top38D.PosStageData FI Fl Kc (Γm I) (Γp I) ν lab s ℓ Dl :=
      Top38D.posStageData_DposC I7 _ GD FI Fl hFl.1.1 Kc (Γm I) (Γp I) (hDiag Fl hFl) (gap_Γ I)
        hlab.1 rfl (hlab.2.mono fun z hz => hz.1) (hGL lab hlab Fl hFl) hℓ
    have hiff := Top38D.ae_map_caseAt_iff_Dpos FI Fl Kc (Γm I) (Γp I) I7 hFl.1.1 (hR57 Fl hFl)
      (gap_Γ I) (hGL lab hlab Fl hFl) hℓ hDl
    -- the closing is applied to the stage class `{ExS ∧ SecAt ∧ discrete case}` (the only class
    -- on which the hypothesis is used)
    have h := Sat11Top.disc_excluded_stage_base hg hκ x₀ I
      (rateSetting hg hκ 𝔐 x₀ μ hμ herg hsupp ν hheight hdich huniq I FI O) ν hνM'
      hcomplν lab (labelData_of_isLabelling ν hU lab hlab) hSecR.secReg hsupp hdich huniq hU
      hheight hR hdeck hμ herg
      (fun η => (I.ExS s η ∧ I.SecAt (I.gWpos FI Fl (I.Gd57 FI Kc (Γm I) (Γp I) Fl) ℓ η) η) ∧
        I.CaseAt (I.DiscC ((Dl η).zetaU η)) η)
      Dl (I.gWpos FI Fl (I.Gd57 FI Kc (Γm I) (Γp I) Fl) ℓ)
      (fun _ h => h.1.2) (hc lab hlab) ((hlf lab hlab).mono fun z h hS => h hS.1.1.1)
      (hgen lab hlab) ℓ hΛ0 (fun h0 => hΛ ℓ (Nat.pos_of_ne_zero h0) hℓ)
      s Ech hcov
      (Top38D.nm_case_congr_self (hnm lab hlab Fl hFl s ℓ hℓ)
        (hiff.mono fun η hη hP => (hη hP.1.2 hP.2).1)) ?_
    · -- back to the case of `Dpos` (the case partition of the closing argument)
      filter_upwards [h, ae_of_ae_map hlab.1.aemeasurable hiff] with z hz hi h1 h2 hd
      have hd' := (hi h1.2 h2).1.2 hd
      exact hz ⟨⟨h1, h2⟩, hd'⟩ hd'
    intro S hSm hSS hF k hk γ hγ
    obtain ⟨B', q, hBq⟩ := hgeomD S hSm hSS hF k hk γ hγ
    refine ⟨B', q, fun bud hbud => ?_⟩
    obtain ⟨η₀, hη₀, hPq⟩ := hBq bud hbud
    obtain ⟨Cq, hCq⟩ := htight Fl hFl.1 (I.rkP_succ_le hℓ) lab S hF.out η₀ hη₀
    obtain ⟨At, hKr⟩ := hPq Cq hCq
    have hpp := At.plaqueProper hΦb GD.sec_bdd fun _ => ⊤
    refine ⟨_, _, (Sat10Inc.atl At fun _ => ⊤), hpp, fun Kr hKrm hKrR => ?_⟩
    -- the depth from the flat norms of the stage (`Sat8Depth.exists_depth_stage`)
    obtain ⟨cG, aG, RG, δG, pG, haG, hδG, hpGm, hpGf, hGF⟩ := Sat12Disc.exists_gridFacts (ν := ν)
      (S := S) (Sat10Top.rsys_lb hg hκ 𝔐 hμ herg) I7 hιb At hKrR
    -- Lemma 7.4 at the labels of every visit, and with it the incidence inputs of Lemma 9.2
    obtain ⟨Rb, hRb0, hRb⟩ := Sat12Disc.exists_rowBd hKrR
    have hpV : 1 + s + ℓ ≤ I.G.V.dV - 1 :=
      Sat8Rel.stage_dim_le I hF.out (fun η hη => (hSS hη).1.1.2) hℓ.le
    -- the facts at the visits, for the atlas over the canonical planes
    have hPlA := fun At' => Sat17Disc.stagePl_pos I7 GD hpV At' (fun _ => ⊤) hFl.1.1 hU hlab hlabE
      hνM' hcomplν (hDiag Fl hFl) (gap_Γ I) hFl.2.2 hℓ.le hSm (fun η hη => (hSS hη).1.1.2)
      (fun η hη => (hSS hη).1.2)
    have hPl := hPlA At
    -- the used labels of the patch index
    have hlblS := Sat6Labels.hlblS_of_earlier (Wf := fun _ => ⊤) hlab hlabE At.toLabelAtlasL
    obtain ⟨𝒢, hUs, hVs⟩ := Sat15Disc.exists_used (P := Sat10Inc.atl At fun _ => ⊤)
      (lbl := ChartRestStage.lblR_of_atlas At.toLabelAtlasL) (lab := lab)
      (Sat17Disc.ae_lab_pos_pl I7 At _ hlab hlabE hνM' hcomplν (hDiag Fl hFl) (gap_Γ I) hFl hℓ hSm
        (fun η hη => (hSS hη).1.1.2) hPl (hlblS := hlblS))
      (ae_stageMeas_of_ae ν hlblS)
    obtain ⟨Ct, hCt, hCtg, hDL⟩ := hKr Kr hKrm hKrR cG aG RG δG pG haG hδG hpGm hpGf 𝒢 hUs hVs
    have hfacts := hPl.facts
    obtain ⟨κi, hIF⟩ := Sat12Disc.exists_incFacts I7 GD hιb At hfacts hKrR hCt hCtg
    obtain ⟨DL₀, hDH₀⟩ := Sat17Disc.exists_flagLabel_pos_pl I7 GD FI Fl Kc (Γm I) (Γp I) hg hκ x₀
        At _
        hU
      hheight hlab hlabE hνM' hcomplν (hDiag Fl hFl) (gap_Γ I) hFl hℓ
      (fun η hη => (hSS hη).1.1.2) hPl hSm hKrR
    -- the terminal norm that the prover has named
    obtain ⟨tF, htN, hDL⟩ := hDL κi
    obtain ⟨DL, hDt, hDH⟩ := DL₀.exists_withTerm htN
      (Q := fun H => ∀ᵐ ω ∂ν, lab ω ∈ S → ∀ j, ω ∈ H j) hDH₀
    obtain ⟨Cst, hCst⟩ := Sat14Disc.exists_normFun GD hFl.1.2.1 DL
    obtain ⟨Cen, hCen⟩ := Sat14Disc.exists_endFun GD (Sat10Top.rsys_lb hg hκ 𝔐 hμ herg)
      hFl.1.2.1 DL
    have hDD := hDL DL hDt hDH Cst hCst Cen hCen
    obtain ⟨W, hWD⟩ := (DL.depth hFl.1).exists_isDepth (hFl.1.1 _ _) (hFl.1.1 _ _)
    have hWm := hWD.flat.hW
    -- the step of the depth at the retained visits (tex 3906, 3929)
    obtain ⟨cW, hcW, hdep⟩ := Sat12Disc.exists_depth_step2 GD (Sat10Top.rsys_lb hg hκ 𝔐 hμ herg)
      hKrR.retBase DL (hFl.1.1 _ _) (hFl.1.1 _ _) (hFl.1.2.1 _ _) (hFl.1.2.1 _ _) hWD
    -- the bridge of Lemma 4.2 on the stage
    obtain ⟨εb, εκ, hεb, hεκ, hDB⟩ := hDD W hWD cW Rb hcW hRb0
    -- the lifts of the absolute planes are tight along the visits
    obtain ⟨κ₂, hκ₂, RLf, hRfm, hRfl, hRfb⟩ := Sat17Disc.exists_lowSet_pos_pl hιs I7 At (fun _ => ⊤)
      (Sat8Rel.liftTail_stratum hg hκ x₀ hμ herg hsupp hdich huniq hlen I FI O ν hU hsys hheight
        hgoodν Fl hFl.2.1 ℓ hℓ.le) hgoodν hlab hlabE hνM' hcomplν (hDiag Fl hFl) (gap_Γ I) hFl hℓ
      hSm (fun η hη => (hSS hη).1.1.2) hPl hKrR hεκ.ne'
    obtain ⟨δB, hδB, hδε⟩ := Sat14Com.exists_share hεb
    obtain ⟨CrB, hBr⟩ := Sat17Disc.exists_goodBridge_pos_pl I7 GD hg hκ x₀ hμ herg hsupp hU
      hsys hheight hdich huniq hlen O hιs hlab hlabE hνM' hcomplν (hDiag Fl hFl) (gap_Γ I) hFl
      hℓ.le At (fun _ => ⊤) hSm (fun η hη => (hSS hη).1.1.2) hPl hF.out hδB
    obtain ⟨K, hKm, hKB, hKq, hKC, hKa, hKR, hd, εI, h3, hκi, hεγ, hev⟩ := hDB CrB κ₂ RLf hκ₂ hRfm
      hRfl
    obtain ⟨Bg, h1, h2, e3, e4⟩ := hBr K hd
    have h4 : 2 * Bg.δK < εb := by rw [e4]; exact hδε
    subst e3
    -- the builder without `in717`: `In717F` rebuilt at the labels (`StageRestGB24F.toGB24`)
    exact ⟨W, K, hKm, hKB, hKq, hd, Bg, εb, εI, h1, h2, h3, h4, hev.mono fun h₀ ⟨c₀, cr₀, Wl, γL,
        εL,
        hc₀, hcr₀, hγL, hεL, hX⟩ => by
      -- the late visits
      obtain ⟨jL, RmL, hLt, hGy⟩ := Sat14Disc.exists_lateSet_gy hg hκ x₀ hμ herg hsupp hdich huniq O
        hmb ν hνM hU hheight hFl.1 lab S hF.out hKrm DL hWm hWD.cmp
        (fun _ => Disc38Mesh.Λ_rkP_succ_sub_neg I hℓ) h₀ c₀ hcr₀ Wl hγL hεL
      obtain ⟨Sc, hRL, hRlo, hj₀L, hRm, hCh⟩ := hX jL RmL hLt hGy
      -- the chart record is supplied by the existence lemma
      obtain ⟨CI, hCI⟩ := Sat7DiscChart.exists_isRec I FI hg hκ x₀ hμ hsupp hmb ν hνM hcomplν hU
        hheight Fl hFl.1 (I.rkP_succ_le hℓ) lab S (Sat10Inc.atl At fun _ => ⊤) hpp hWm Cq hCq
        Sc.toChoice
      obtain ⟨Gs, hGs1, hGs⟩ := Sat15Disc.exists_srcSet (ρ := stageMeas ν lab S) (q := fun ω =>
        lab ω ∈ S ∧ ω ∈ I.G.good ∧
          ω ∈ Sat13Disc.StageReads I (Sat10Inc.atl At fun _ => ⊤) lab (ℓ ≠ 0) s ∧
          ω ∈ Sat15Disc.VisOK I (Sat10Inc.atl At fun _ => ⊤)
            (ChartRestStage.lblR_of_atlas At.toLabelAtlasL) lab 𝒢 ∧ ∀ j, ω ∈ DL.H j) (by
        filter_upwards [ae_stageMeas_lab_mem ν hlab.1 hSm, ae_stageMeas_of_ae ν hgoodν,
          ae_stageMeas_of_ae ν (Sat17Disc.ae_stageReads_pos_pl I7 At _ hU hlab hlabE hνM'
          hcomplν
        (hDiag Fl hFl) (gap_Γ I) hFl hℓ hSm (fun η hη => (hSS hη).1.1.2) hPl),
          hVs, ae_stageMeas_of_ae ν hDH] with ω a1 a2 a3 a4 a5
        exact ⟨a1, a2, a3 a1, a4, a5 a1⟩)
      obtain ⟨Q, ⟨T⟩⟩ := hCh CI hCI hlblS Gs hGs1 hGs hfacts
        fun n => Sat17Disc.hsecAll_pos_pl I7 GD hg hκ x₀ hsupp hmb hrow hdeck hιs hνM hνM' hU
          hheight
          hlab
          hlabE hcomplν (hDiag Fl hFl) (gap_Γ I) hFl hℓ hδ1 At (fun _ => ⊤) hSm
          (fun η hη => (hSS hη).1.1.2) (fun η hη => (hSS hη).1.2) DL hDH (Sat14Disc.sub At n)
          (hPlA _)
      obtain ⟨RF⟩ := Sat13Disc.rayFacts_pos I7 GD FI Fl hFl.1.1 Kc (Γm I) (Γp I) (hDiag Fl hFl)
        (gap_Γ I) hνM' hLD (hlab.2.mono fun z hz => hz.1)
        (by simpa [SL2.aSL_zero] using hFl.2.2 0) hcomplν hℓ hSm
        (fun η hη => (hSS hη).1.1.2) (fun η hη => (hSS hη).1.2) (Sat14.sheetAtlas I I7)
      have hsr : s ≤ I.G.V.r := by
        obtain ⟨z, hz⟩ := nonempty_of_measure_ne_zero hF.out
        rw [← (hSS hz).1.1.2, ← I.finrank_K]
        exact Submodule.finrank_mono (I.relStab_le_K _)
      exact ⟨T.toGB24 (fun ω h => ⟨(hGs1 ω h).2.1, by
          refine ⟨(hGs1 ω h).2.2.1.1, (hGs1 ω h).2.2.1.2.1, fun h0 => ?_⟩
          obtain ⟨b1, b2⟩ := (hGs1 ω h).2.2.1.2.2 h0
          exact ⟨by rw [b1, hKm, discPackDim, ite_eq_left (not_not.1 h0), Nat.add_sub_cancel], b2⟩,
            (hGs1 ω h).2.2.2.1⟩)
        (fun j ω h _ => (hGs1 ω h).2.2.2.2 j) hGs
        (hGF T hKC hKa hKR Sc.codeRef hcW hdep (fun ω h => (hGs1 ω h).2.1)
          fun j ω h _ => (hGs1 ω h).2.2.2.2 j)
        (hIF T hκi hεγ (Sat11Com.Rg_subset_of_isRec hRm hCI)) rfl Sc.hpixOK Sc.hNp hUs
        (fun j ω h hK h' => hRfb j ω h (hRlo (Sat13Disc.Rg_subset_Rm hCI h')) hK) (Nat.succ_pos _)
        (Sat15Disc.cellsOf_layer Q) hRb0 (fun j ω h h' => hRb j ω h h')
            (hFl.1.2.1 _ _) (hFl.1.2.1 _ _)
        (Sat10Len.goodRowsAt_stage I FI hg hκ x₀ hμ herg hsupp hdich huniq O hmb ν hνM hU hheight Fl
          hFl.1 (I.rkP_succ_le hℓ) lab S hF.out) (fun _ => subset_rfl)
        (fun J j h1 h2 ω h3 h4 => hWD.flat.hsub J j h1 h2 ω h3 h4)
        (fun j hj ω h => hWD.term j hj ω h) (fun _ _ => rfl) (fun j _ h => DL.finrank_Gp j h)
        (Sat14Disc.initBd GD (Sat10Top.rsys_lb hg hκ 𝔐 hμ herg) hKrR DL (hFl.1.1 _ _) (hFl.1.1 _ _)
          (hFl.1.2.1 _ _) (hFl.1.2.1 _ _) hWD hCt hCtg (Sat11Com.Rg_subset_of_isRec hRm hCI))
        hγL.le (fun j ω hj hH hh hR _ hu => Sat14Disc.GYSmall.with_term (hGy j ω (hj₀L.trans
          ((Sat14Disc.j₀_of_isRec hCI).ge.trans hj)) hh
            (hRL (Sat13Disc.Rg_subset_Rm hCI hR))) hH hu)
        (fun i j ω h => by
          rw [Sat14Disc.qn_of_isRec hCI]
          exact hCst Q.Cb Q.hCb j ω (Q.hit_H i j h) (Q.base_mem i j h))
        (fun ω h1 h2 => (hCen _ (Q.hCb.union hCt)).1 ω h1 (Or.inr h2))
        (fun i j ω h h2 => (hCen _ (Q.hCb.union hCt)).2 j ω (Q.hit_H i j h) (Or.inr h2)
          (Or.inl (Q.base_mem i j h)))
        (Sat14Disc.mem_of_termSet (Sat11Com.Rg_subset_of_isRec hRm hCI))
        (fun h0 => by
          have h2 := StageRelV6.two_mul_half_dimB I
          unfold StratumInputs.rkP
          omega)
        (fun h0 => by
          have h2 := StageRelV6.two_mul_half_dimB I
          unfold StratumInputs.rkP
          omega)
        (fun h0 => by rw [hKm, discPackDim, ite_eq_right h0]; omega)
        (fun h0 => by
          obtain ⟨z, hz⟩ := nonempty_of_measure_ne_zero hF.out
          refine ⟨lab z, ?_⟩
          rw [(hSS hz).1.1.2, hKm, discPackDim, ite_eq_left (not_not.1 h0), Nat.add_sub_cancel])
        (fun h0 => by rw [hKm, discPackDim, ite_eq_left (not_not.1 h0)]; omega)
        (fun h0 => ite_eq_left (not_not.1 h0))
        (by rw [discIncRate, show 2 + ℓ + s = 1 + s + ℓ + 1 by omega])
        (hlab.2.mono fun z hz _ => hz.1) (hlab.2.mono fun z hz _ => hz.2.1)
        (hgoodL.mono fun z hz _ => hz) ((hgen lab hlab).mono fun z hz _ => hz)
        RF (fun j ω h1 h2 h3 h4 => hLt.late j ω h1 h2 h3 (hRL (Sat13Disc.Rg_subset_Rm hCI h4)))
        (fun hq j ω h1 h2 h3 h4 =>
          hLt.ratio hq j ω h1 h2 h3 (hRL (Sat13Disc.Rg_subset_Rm hCI h4)))
        ((hc lab hlab).mono fun _ h _ => h)
        (Eventually.of_forall fun z hz => (hSS hz).2) hR
        ((I.ae_label_h73 FI hg hκ x₀ hμ herg hsupp hdich huniq hmb hlen O hrow hdeck ν hνM hU hsys
          hheight lab hlab).mono fun z h hz => h (hSS hz).1.1.1)
        hκr (Sat6L717.ae_yperpUnif_label hlab.1 (labelData_of_isLabelling ν hU lab hlab).bind hYν)
        herg (Sat11Floor.cocycleFloor hg hκ hμ herg I) hLL⟩⟩
  · -- Proposition 9.8 at every negative stage from `StageRestGB24F`
    -- (`disc_excluded_negstage_base`), entered only by labels with `S(η) = K`
    intro lab₀ hlab₀ Fl hFl k hk1 hkn
    have : PolishSpace (unitAreaLocus A) := Labels.polishSpace_unitAreaLocus (g := g) (κ := κ)
    obtain ⟨lab, hlab, hlabE⟩ := MixedLeaf.exists_isLabelling_earlier ν hU
    suffices key : ∀ᵐ z ∂ν, BackwardMoments.IsExceptional id μ (lab z) →
        I.relStab (lab z) = I.G.V.K →
        I.SecAt (I.gWneg FI Fl (I.Gd57 FI Kc (Γm I) (Γp I) Fl) k (lab z)) (lab z) →
          ¬ I.CaseAt (I.DiscC ((I.Dneg FI Kc (Γm I) (Γp I) Fl k (lab z)).zetaU (lab z)))
            (lab z) by
      filter_upwards [key, BoxFlow.ae_eq_of_isLabelling hlab₀ hlab] with z hz he
      rw [he]
      exact hz
    have hgoodL : ∀ᵐ z ∂ν, ∀ᵐ x ∂(lab z), x ∈ I.G.good :=
      ae_ae_of_bind ν lab hlab.1 (labelData_of_isLabelling ν hU lab hlab).bind hgoodν
    -- the stage data of the hypothesis (chosen before `S`); their case is that of `Dneg`
    have hgeomD := hgeomn hνM' hcomplν δy cy Cy₀ hY₀ lab hlab hlabE Fl hFl k hk1 hkn
    have hLD := labelData_of_isLabelling ν hU lab hlab
    set Dl := (Sat13Disc.DlNeg I7 GD FI Fl hFl.1.1 k).D with hDle
    have hDl : Top38D.NegStageData FI Fl Kc (Γm I) (Γp I) ν lab k Dl :=
      Top38D.negStageData_DnegC I7 GD FI Fl hFl.1.1 Kc (Γm I) (Γp I) (hDiag Fl hFl) (gap_Γ I)
        (hGL lab hlab Fl hFl) hk1 hkn
    have hiff := Top38D.ae_map_caseAt_iff_Dneg FI Fl Kc (Γm I) (Γp I) I7 hFl.1.1 (hR57 Fl hFl)
      (gap_Γ I) (hGL lab hlab Fl hFl) hk1 hkn hDl
    have h := Sat11Top.disc_excluded_negstage_base hg hκ x₀ I
      (rateSetting hg hκ 𝔐 x₀ μ hμ herg hsupp ν hheight hdich huniq I FI O) ν hνM'
      hcomplν lab (labelData_of_isLabelling ν hU lab hlab) hSecR.secReg hsupp hdich huniq hU
      hheight hR hdeck hμ herg
      (fun η => ((BackwardMoments.IsExceptional id μ η ∧
        I.SecAt (I.gWneg FI Fl (I.Gd57 FI Kc (Γm I) (Γp I) Fl) k η) η) ∧
        Module.finrank ℝ (I.relStab η) = I.G.V.r) ∧ I.CaseAt (I.DiscC ((Dl η).zetaU η)) η)
      Dl (I.gWneg FI Fl (I.Gd57 FI Kc (Γm I) (Γp I) Fl) k)
      (fun _ h => h.1.1.2) (hc lab hlab) ((hlf lab hlab).mono fun z h hS => h hS.1.1.1)
      (hgen lab hlab) k (hΛ' k hk1 hkn) (2 * ((I.G.V.N - 2) / 2) + 2 - k + I.G.V.r)
      Echn hcovn
      (Top38D.nm_case_congr_self (hnmn lab hlab Fl hFl k hk1 hkn)
        (hiff.mono fun η hη hP => hη hP.1.2)) ?_
    · -- back to the case of `Dneg` (the case partition of the closing argument)
      filter_upwards [h, ae_of_ae_map hlab.1.aemeasurable hiff] with z hz hi hex hSK hsec hd
      have hd' := (hi hsec).2 hd
      exact hz ⟨⟨⟨hex, hsec⟩, by rw [hSK]; exact I.finrank_K⟩, hd'⟩ hd'
    intro S hSm hSS hF e he γ hγ
    obtain ⟨B', q, hBq⟩ := hgeomD S hSm hSS hF e he γ hγ
    refine ⟨B', q, fun bud hbud => ?_⟩
    obtain ⟨η₀, hη₀, hPq⟩ := hBq bud hbud
    obtain ⟨Cq, hCq⟩ := htight Fl hFl.1 (I.rknP_succ_le hk1 hkn) lab S hF.out η₀ hη₀
    obtain ⟨At, hKr⟩ := hPq Cq hCq
    have hpp := At.plaqueProper hΦb GD.sec_bdd fun _ => ⊤
    refine ⟨_, _, (Sat10Inc.atl At fun _ => ⊤), hpp, fun Kr hKrm hKrR => ?_⟩
    -- the depth from the flat norms of the stage (`Sat8Depth.exists_depth_stage`)
    obtain ⟨cG, aG, RG, δG, pG, haG, hδG, hpGm, hpGf, hGF⟩ := Sat12Disc.exists_gridFacts (ν := ν)
      (S := S) (Sat10Top.rsys_lb hg hκ 𝔐 hμ herg) I7 hιb At hKrR
    -- Lemma 7.4 at the labels of every visit, and with it the incidence inputs of Lemma 9.2
    have hdim : I.G.V.dV - (k + 1) = 2 * ((I.G.V.N - 2) / 2) + 1 - k + I.G.V.r := by
      have h2 := StageRelV6.two_mul_half_dimB I
      have h3 := I.dV_eq
      omega
    obtain ⟨Rb, hRb0, hRb⟩ := Sat12Disc.exists_rowBd hKrR
    -- the facts at the visits, for the atlas over the canonical planes
    have hPlA := fun At' => Sat17Disc.stagePl_neg I7 GD hFl.1.1 hU hlabE (hDiag Fl hFl) (gap_Γ I)
      hFl.2.2 hcomplν hdim.symm At' (fun _ => ⊤) hlab hνM' hkn hSm (fun η hη => (hSS hη).1.2)
      (fun η hη => (hSS hη).1.1.2)
    have hPl := hPlA At
    -- the used labels of the patch index
    have hlblS := Sat6Labels.hlblS_of_earlier (Wf := fun _ => ⊤) hlab hlabE At.toLabelAtlasL
    obtain ⟨𝒢, hUs, hVs⟩ := Sat15Disc.exists_used (P := Sat10Inc.atl At fun _ => ⊤)
      (lbl := ChartRestStage.lblR_of_atlas At.toLabelAtlasL) (lab := lab)
      (Sat17Disc.ae_lab_neg_pl I7 hdim.symm At _ hlab hlabE hνM' hcomplν (hDiag Fl hFl) (gap_Γ I)
        hFl
        hkn hSm (fun η hη => (hSS hη).1.2) hPl (hlblS := hlblS))
      (ae_stageMeas_of_ae ν hlblS)
    obtain ⟨Ct, hCt, hCtg, hDL⟩ := hKr Kr hKrm hKrR cG aG RG δG pG haG hδG hpGm hpGf 𝒢 hUs hVs
    have hfacts := hPl.facts
    obtain ⟨κi, hIF⟩ := Sat12Disc.exists_incFacts I7 GD hιb At hfacts hKrR hCt hCtg
    obtain ⟨DL₀, hDH₀⟩ := Sat17Disc.exists_flagLabel_neg_pl I7 GD FI Fl Kc (Γm I) (Γp I) hg hκ x₀
      hdim.symm At _ hU hheight hlab hlabE hνM' hcomplν (hDiag Fl hFl) (gap_Γ I) hFl hk1 hkn
      (fun η hη => (hSS hη).1.2) hPl hSm hKrR
    -- the terminal norm that the prover has named
    obtain ⟨tF, htN, hDL⟩ := hDL κi
    obtain ⟨DL, hDt, hDH⟩ := DL₀.exists_withTerm htN
      (Q := fun H => ∀ᵐ ω ∂ν, lab ω ∈ S → ∀ j, ω ∈ H j) hDH₀
    obtain ⟨Cst, hCst⟩ := Sat14Disc.exists_normFun GD hFl.1.2.1 DL
    obtain ⟨Cen, hCen⟩ := Sat14Disc.exists_endFun GD (Sat10Top.rsys_lb hg hκ 𝔐 hμ herg)
      hFl.1.2.1 DL
    have hDD := hDL DL hDt hDH Cst hCst Cen hCen
    obtain ⟨W, hWD⟩ := (DL.depth hFl.1).exists_isDepth (hFl.1.1 _ _) (hFl.1.1 _ _)
    have hWm := hWD.flat.hW
    -- the step of the depth at the retained visits (tex 3906, 3929)
    obtain ⟨cW, hcW, hdep⟩ := Sat12Disc.exists_depth_step2 GD (Sat10Top.rsys_lb hg hκ 𝔐 hμ herg)
      hKrR.retBase DL (hFl.1.1 _ _) (hFl.1.1 _ _) (hFl.1.2.1 _ _) (hFl.1.2.1 _ _) hWD
    -- the bridge of Lemma 4.2 on the stage
    obtain ⟨εb, εκ, hεb, hεκ, hDB⟩ := hDD W hWD cW Rb hcW hRb0
    -- the lifts of the absolute planes are tight along the visits
    obtain ⟨κ₂, hκ₂, RLf, hRfm, hRfl, hRfb⟩ := Sat17Disc.exists_lowSet_neg_pl hιs I7 hdim.symm At
      (fun _ => ⊤) hlab hlabE hνM' hcomplν (hDiag Fl hFl) (gap_Γ I) hFl hkn hSm
      (fun η hη => (hSS hη).1.2) hPl hKrR εκ
    obtain ⟨δB, hδB, hδε⟩ := Sat14Com.exists_share hεb
    obtain ⟨CrB, hBr⟩ := Sat17Disc.exists_goodBridge_neg_pl I7 GD hg hκ x₀ hμ herg hsupp hU
      hheight hdich huniq O hιs hlab hlabE hνM' hcomplν (hDiag Fl hFl) (gap_Γ I) hFl hk1 hkn
      hdim.symm At (fun _ => ⊤) hSm (fun η hη => (hSS hη).1.2) hPl hF.out hδB
    obtain ⟨K, hKm, hKB, hKq, hKC, hKa, hKR, hd, εI, h3, hκi, hεγ, hev⟩ := hDB CrB κ₂ RLf hκ₂ hRfm
      hRfl
    obtain ⟨Bg, h1, h2, e3, e4⟩ := hBr K hd
    have h4 : 2 * Bg.δK < εb := by rw [e4]; exact hδε
    subst e3
    -- the builder without `in717`: `In717F` rebuilt at the labels (`StageRestGB24F.toGB24`)
    exact ⟨W, K, hKm, hKB, hKq, hd, Bg, εb, εI, h1, h2, h3, h4, hev.mono fun h₀ ⟨c₀, cr₀, Wl, γL,
        εL,
        hc₀, hcr₀, hγL, hεL, hX⟩ => by
      -- the late visits
      obtain ⟨jL, RmL, hLt, hGy⟩ := Sat14Disc.exists_lateSet_gy hg hκ x₀ hμ herg hsupp hdich huniq O
        hmb ν hνM hU hheight hFl.1 lab S hF.out hKrm DL hWm hWD.cmp
        (q := Sat13Disc.qB 0) (fun h0 => absurd rfl (Sat13Disc.qB_true.1 h0)) h₀ c₀ hcr₀ Wl hγL hεL
      obtain ⟨Sc, hRL, hRlo, hj₀L, hRm, hCh⟩ := hX jL RmL hLt hGy
      -- the chart record is supplied by the existence lemma
      obtain ⟨CI, hCI⟩ := Sat7DiscChart.exists_isRec I FI hg hκ x₀ hμ hsupp hmb ν hνM hcomplν hU
        hheight Fl hFl.1 (I.rknP_succ_le hk1 hkn) lab S (Sat10Inc.atl At fun _ => ⊤) hpp hWm Cq hCq
            Sc.toChoice
      obtain ⟨Gs, hGs1, hGs⟩ := Sat15Disc.exists_srcSet (ρ := stageMeas ν lab S) (q := fun ω =>
        lab ω ∈ S ∧ ω ∈ I.G.good ∧
          ω ∈ Sat13Disc.StageReads I (Sat10Inc.atl At fun _ => ⊤) lab True I.G.V.r ∧
          ω ∈ Sat15Disc.VisOK I (Sat10Inc.atl At fun _ => ⊤)
            (ChartRestStage.lblR_of_atlas At.toLabelAtlasL) lab 𝒢 ∧ ∀ j, ω ∈ DL.H j) (by
        filter_upwards [ae_stageMeas_lab_mem ν hlab.1 hSm, ae_stageMeas_of_ae ν hgoodν,
          ae_stageMeas_of_ae ν (Sat17Disc.ae_stageReads_neg_pl I7 hdim.symm At _ hU hlab
          hlabE
          hνM'
        hcomplν (hDiag Fl hFl) (gap_Γ I) hFl hkn hSm (fun η hη => (hSS hη).1.2) hPl),
          hVs, ae_stageMeas_of_ae ν hDH] with ω a1 a2 a3 a4 a5
        exact ⟨a1, a2, a3 a1, a4, a5 a1⟩)
      obtain ⟨Q, ⟨T⟩⟩ := hCh CI hCI hlblS Gs hGs1 hGs hfacts
        fun n => Sat17Disc.hsecAll_neg_pl I7 GD hg hκ x₀ hsupp hmb hrow hdeck hιs hνM hνM' hU
          hheight
          hlab
          hlabE hcomplν (hDiag Fl hFl) (gap_Γ I) hFl hk1 hkn hdim.symm hδ1 At (fun _ => ⊤) hSm
          (fun η hη => (hSS hη).1.2) (fun η hη => (hSS hη).1.1.2) DL hDH (Sat14Disc.sub At n)
          (hPlA _)
      obtain ⟨RF⟩ := Sat13Disc.rayFacts_neg I7 GD FI Fl hFl.1.1 Kc (Γm I) (Γp I) (hDiag Fl hFl)
        (gap_Γ I) hνM' hLD (hlab.2.mono fun z hz => hz.1)
        (by simpa [SL2.aSL_zero] using hFl.2.2 0) hcomplν hk1 hkn hSm
        (fun η hη => (hSS hη).1.1.2) (Sat14.sheetAtlas I I7)
      exact ⟨T.toGB24 (fun ω h => ⟨(hGs1 ω h).2.1, ⟨(hGs1 ω h).2.2.1.1,
            (hGs1 ω h).2.2.1.2.1, fun h0 => absurd trivial h0⟩, (hGs1 ω h).2.2.2.1⟩)
        (fun j ω h _ => (hGs1 ω h).2.2.2.2 j) hGs
        (hGF T hKC hKa hKR Sc.codeRef hcW hdep (fun ω h => (hGs1 ω h).2.1)
          fun j ω h _ => (hGs1 ω h).2.2.2.2 j)
        (hIF T hκi hεγ (Sat11Com.Rg_subset_of_isRec hRm hCI)) rfl Sc.hpixOK Sc.hNp hUs
        (fun j ω h hK h' => hRfb j ω h (hRlo (Sat13Disc.Rg_subset_Rm hCI h')) hK) (Nat.succ_pos _)
        (Sat15Disc.cellsOf_layer Q) hRb0 (fun j ω h h' => hRb j ω h h')
            (hFl.1.2.1 _ _) (hFl.1.2.1 _ _)
        (Sat10Len.goodRowsAt_stage I FI hg hκ x₀ hμ herg hsupp hdich huniq O hmb ν hνM hU hheight Fl
          hFl.1 (I.rknP_succ_le hk1 hkn) lab S hF.out) (fun _ => subset_rfl)
        (fun J j h1 h2 ω h3 h4 => hWD.flat.hsub J j h1 h2 ω h3 h4)
        (fun j hj ω h => hWD.term j hj ω h) (fun _ _ => rfl) (fun j _ h => DL.finrank_Gp j h)
        (Sat14Disc.initBd GD (Sat10Top.rsys_lb hg hκ 𝔐 hμ herg) hKrR DL (hFl.1.1 _ _) (hFl.1.1 _ _)
          (hFl.1.2.1 _ _) (hFl.1.2.1 _ _) hWD hCt hCtg (Sat11Com.Rg_subset_of_isRec hRm hCI))
        hγL.le (fun j ω hj hH hh hR _ hu => Sat14Disc.GYSmall.with_term (hGy j ω (hj₀L.trans
          ((Sat14Disc.j₀_of_isRec hCI).ge.trans hj)) hh
            (hRL (Sat13Disc.Rg_subset_Rm hCI hR))) hH hu)
        (fun i j ω h => by
          rw [Sat14Disc.qn_of_isRec hCI]
          exact hCst Q.Cb Q.hCb j ω (Q.hit_H i j h) (Q.base_mem i j h))
        (fun ω h1 h2 => (hCen _ (Q.hCb.union hCt)).1 ω h1 (Or.inr h2))
        (fun i j ω h h2 => (hCen _ (Q.hCb.union hCt)).2 j ω (Q.hit_H i j h) (Or.inr h2)
          (Or.inl (Q.base_mem i j h)))
        (Sat14Disc.mem_of_termSet (Sat11Com.Rg_subset_of_isRec hRm hCI))
        (fun _ => by
          have h2 := StageRelV6.two_mul_half_dimB I
          unfold StratumInputs.rknP
          omega)
        (fun h0 => absurd trivial h0)
        (fun _ => by rw [hKm]; omega) (fun h0 => absurd trivial h0)
        (fun h0 => absurd trivial h0) (fun h0 => absurd trivial h0)
        (by rw [show 2 * ((I.G.V.N - 2) / 2) + 2 - k + I.G.V.r =
          2 * ((I.G.V.N - 2) / 2) + 1 - k + I.G.V.r + 1 by omega])
        (hlab.2.mono fun z hz _ => hz.1) (hlab.2.mono fun z hz _ => hz.2.1)
        (hgoodL.mono fun z hz _ => hz) ((hgen lab hlab).mono fun z hz _ => hz)
        RF (fun j ω h1 h2 h3 h4 => hLt.late j ω h1 h2 h3 (hRL (Sat13Disc.Rg_subset_Rm hCI h4)))
        (fun hq j ω h1 h2 h3 h4 =>
          hLt.ratio hq j ω h1 h2 h3 (hRL (Sat13Disc.Rg_subset_Rm hCI h4)))
        ((hc lab hlab).mono fun _ h _ => h)
        (Eventually.of_forall fun z hz => (hSS hz).2) hR
        ((I.ae_label_h73 FI hg hκ x₀ hμ herg hsupp hdich huniq hmb hlen O hrow hdeck ν hνM hU hsys
          hheight lab hlab).mono fun z h hz => h (hSS hz).1.1.1)
        hκr (Sat6L717.ae_yperpUnif_label hlab.1 (labelData_of_isLabelling ν hU lab hlab).bind hYν)
        herg (Sat11Floor.cocycleFloor hg hκ hμ herg I) hLL⟩⟩

end Top38

end Thm18
end RationalBilliards

/-! ## 5. The input package `Inputs38X` -/

open MeasureTheory Filter Topology Set Matrix
open scoped ENNReal NNReal MatrixGroups BoundedContinuousFunction

namespace RationalBilliards
namespace Thm18

open Dynamics Moduli Centered LabelMeas Units2 SectionToBox StratumDisc2 DiscreteAssembly
open StratumCharts PlaqueLabel StratumInputs Top10 StratumRel RelDirections StageRelV6 StageRelV7
open Module

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ} [hS : IsAbelianStratum g κ A]

/-- **The inputs of Theorem 1.10 that do not depend on the backward limit `ν`**: the level cover and
the marked cover with its geometry (for the class of strata the marked cover is constructed,
`Sat19Com.InputsCls.base`). -/
structure Inputs38XBase (𝔐 : SurfaceModel g κ A) {μ : Measure (unitAreaLocus A)}
    (hμ : IsAffineInvariantMeasure (abelianPeriodDim g m) A μ) where
  /-- (G) The level cover is a finite normal cover with labelled zeros (`Sat15.CoverGeom₀`), the
  paper's own setup: "Local computations are carried out on a finite manifold cover of `M` given by
  a normal torsion-free level structure with labelled zeros; measures on `M` are lifted to it by
  counting sheets with orbifold multiplicity" (tex 752–756, 985–990). The facts
  `SurfaceModel.CoverFacts` used by the cover versions of [EMM15] are derived from it
  (`SurfaceModel.CoverFacts.ofGeom`). -/
  cover₀ : Sat15.CoverGeom₀ 𝔐
  /-- (G) The geometry of the marked cover (these are constructed) with the harmonic splitting read
  on the paths of the surfaces (`Sat18Com.HarmAsk`: definitions; the Hodge norm is the energy of
  the harmonic representative; the area is one by the class of strata). Proved from it: the shear
  bound (5.2) of Lemma 5.2 (`Sat9Top.StratumGeom.shear`; tex 1654–1694) and the Hodge star of the
  abelian differential, `∗ Re ω = Im ω` (tex 799–807). (`Sat9Top.StratumGeom`; tex 766–2272.) -/
  C₀ : Sat9Top.StratumGeom 𝔐 hμ
  /-- (G) `M̃ → M` is proper modulo deck transformations: "The intrinsic immersion is proper
    [EMM15, Definitions 1.1–1.2]" (tex 1006–1007), and `M̃ / Γ` is a finite cover of the intrinsic
    branch (tex 985–988). -/
  hprop : Sat7.ProperMod C₀.G.toCover

namespace Inputs38XBase

/-- **The same inputs with the section chosen for the law `ν` of the terminal points** (C; tex 2321,
2926–2955): only the constructed Borel section changes. -/
noncomputable def forLaw {𝔐 : SurfaceModel g κ A} {μ : Measure (unitAreaLocus A)}
    {hμ : IsAffineInvariantMeasure (abelianPeriodDim g m) A μ} (T : Inputs38XBase 𝔐 hμ)
    (ν : Measure (unitAreaLocus A)) : Inputs38XBase 𝔐 hμ where
  cover₀ := T.cover₀
  C₀ := T.C₀.forLaw ν
  hprop := T.C₀.properMod_forLaw ν T.hprop

variable {𝔐 : SurfaceModel g κ A} {μ : Measure (unitAreaLocus A)}
  {hμ₀ : IsAffineInvariantMeasure (abelianPeriodDim g m) A μ} (T : Inputs38XBase 𝔐 hμ₀)

/-- (Gx) The multiplicative ergodic theorem [Ru79] (Thm 1.6, Thm 3.1, §2, §3.2). The symmetry of
the spectrum, the Lyapunov rates on `B` and the Oseledets input of Lemma 11.4 are derived from it.
-/
theorem hMET (_T : Inputs38XBase 𝔐 hμ₀) : Ruelle79.METStatement := Sat19Met.met

/-- the level cover, with the commutation of the deck group with `SL(2, ℝ)` (proved) -/
def cover : 𝔐.CoverGeom := T.cover₀.toCoverGeom

/-- The stratum core of the constructed cover (`Sat9Top.CoverCore.toCover`: Borel component index,
Borel `Φ` of Lemma 7.2, section and counting lift are constructed). -/
noncomputable abbrev C : Sat7.StratumCore 𝔐 μ := T.C₀.toCore

/-- the Hodge row split (tex 799–807, 1868), proved (`Sat11Top.HarmPeriods.rowSplit`) -/
theorem hRS : L57R.RowSplit T.C₀.G.toCover :=
  T.C₀.per.rowSplit

/-- **The strict Hodge inequality on `B`** along `a_1` (tex 1039–1042), proved by Dirichlet's
principle on the surfaces (`Sat11Top.HarmData.strict`, `Hodge/ForniBound.lean`). With `hMET` it
gives
the clause `1 > λ₁` of Theorem 1.11 (`Sat7.top_of_strictHodge`). -/
theorem hstrict : Sat7.StrictHodge T.C₀.G.toCover := fun p a ha hB _ =>
  (T.C₀.mc.harm T.C₀.harm).strict (T.C₀.mc.hodge_pos T.C₀.harm) (T.C₀.mc.dev_area T.C₀.harm)
    p a ha hB

/-- **The Kontsevich–Zorich spectrum of `μ`** (tex 488–492), constructed from the multiplicative
ergodic theorem and the marked cover (`Sat15.nonempty_spectrum`) -/
noncomputable def kzS (hμ : IsAffineInvariantMeasure (abelianPeriodDim g m) A μ)
    (herg : ErgodicSMul SL(2, ℝ) (unitAreaLocus A) μ) :
    KZ.Spectrum (g := g) (m := m) (κ := κ) A μ :=
  (Sat15.nonempty_spectrum T.hMET hμ herg T.C.G T.hprop T.hRS).some

/-- **The stratum inputs**, constructed (`Sat7.StratumCore.toStratumInputs`): Theorem 1.11, the
Lyapunov rates, the algebraic hull, the geometric half of Lemma 7.2 and the continuity of the
relative translations are proved. -/
noncomputable def I (hg : 2 ≤ g) (hκ : ∀ i, 1 ≤ κ i)
    (hμ : IsAffineInvariantMeasure (abelianPeriodDim g m) A μ)
    (herg : ErgodicSMul SL(2, ℝ) (unitAreaLocus A) μ) : StratumInputs 𝔐 μ :=
  T.C.toStratumInputs hg hκ T.hMET hμ herg T.hprop T.hRS T.hstrict (T.kzS hμ herg)

/-- the flat bundle inputs of the cover -/
theorem FI (hg : 2 ≤ g) (hκ : ∀ i, 1 ≤ κ i)
    (hμ : IsAffineInvariantMeasure (abelianPeriodDim g m) A μ)
    (herg : ErgodicSMul SL(2, ℝ) (unitAreaLocus A) μ) : FlatInputs (T.I hg hκ hμ herg).G :=
  Sat8.flatInputs T.C.G T.hprop

/-- **`GeomData`, constructed** (`Sat9Top.geomStratum`): boxes, marked lifts, margins (tex 2524,
2638–2647, 2943–2955), the jointly Borel evaluation map of Lemma 7.2 (tex 2216) and the standard
Borel index space (tex 2361–2362). -/
noncomputable def GD (hg : 2 ≤ g) (hκ : ∀ i, 1 ≤ κ i)
    (hμ : IsAffineInvariantMeasure (abelianPeriodDim g m) A μ)
    (herg : ErgodicSMul SL(2, ℝ) (unitAreaLocus A) μ) : GeomData (T.I hg hκ hμ herg) :=
  Sat9Top.geomData _ T.C₀.G rfl T.hprop

/-- **The relative translation downstairs, constructed** (`Sat9Top.exists_relTrans`; tex 2266–2268,
2338–2341). -/
noncomputable def J (hg : 2 ≤ g) (hκ : ∀ i, 1 ≤ κ i)
    (hμ : IsAffineInvariantMeasure (abelianPeriodDim g m) A μ)
    (herg : ErgodicSMul SL(2, ℝ) (unitAreaLocus A) μ) :
    (T.I hg hκ hμ herg).G.RelTransJoint :=
  Sat9Top.relTransJoint T.C.G T.hprop

/-- **The kernel coordinates of the marked cover are isometric** (tex 4103–4110, 4155), so that
`Q = K ⊖ S` is one complement in the coordinates of `V` and in those of `K`. The coordinates are
normalized in the construction of the cover (`Sat13.MarkedCover.V`). -/
theorem relIso_forLaw (hg : 2 ≤ g) (hκ : ∀ i, 1 ≤ κ i)
    (hμ : IsAffineInvariantMeasure (abelianPeriodDim g m) A μ)
    (herg : ErgodicSMul SL(2, ℝ) (unitAreaLocus A) μ) (ν : Measure (unitAreaLocus A)) :
    Sat18Com.RelIso ((T.forLaw ν).I hg hκ hμ herg).G.V := Sat18Com.relIso_nrmV _ _

/-- **An index that is not complete exists** (`Sat9Top.CoverCore.spare`): the value of the unused
labels of a plaque atlas (tex 2889–2890), the `b₀` of the relative stage. -/
theorem exists_spare (hg : 2 ≤ g) (hκ : ∀ i, 1 ≤ κ i)
    (hμ : IsAffineInvariantMeasure (abelianPeriodDim g m) A μ)
    (herg : ErgodicSMul SL(2, ℝ) (unitAreaLocus A) μ) :
    ∃ b₀ : (T.I hg hκ hμ herg).G.Cmp, b₀ ∉ (T.I hg hκ hμ herg).G.completeC :=
  T.C₀.G.spare

end Inputs38XBase

open Classical in
/-- **The compact exhaustion of Lemma 5.7** ("Work on a countable compact exhaustion", tex 1892): a
sequence of compact sets, every compact set lying in one of them (`Kc_spec`). -/
noncomputable def Kc {Y : Type*} [TopologicalSpace Y] : ℕ → Set Y :=
  if h : ∃ K : ℕ → Set Y, (∀ n, IsCompact (K n)) ∧ ∀ L : Set Y, IsCompact L → ∃ n, L ⊆ K n then
    h.choose else fun _ => ∅

include hS in
theorem Kc_spec : (∀ n, IsCompact ((Kc : ℕ → Set (unitAreaLocus A)) n)) ∧
      ∀ K : Set (unitAreaLocus A), IsCompact K → ∃ n, K ⊆ Kc n := by
  have : IsQuadraticConeScaling A := hS.periodManifold.isQuadraticConeScaling
  have : LocallyCompactSpace (unitAreaLocus A) :=
    (isClosed_unitAreaLocus A).isClosedEmbedding_subtypeVal.locallyCompactSpace
  have h : ∃ K : ℕ → Set (unitAreaLocus A), (∀ n, IsCompact (K n)) ∧
      ∀ L : Set (unitAreaLocus A), IsCompact L → ∃ n, L ⊆ K n :=
    ⟨(default : CompactExhaustion (unitAreaLocus A)), CompactExhaustion.isCompact _,
      fun L hL => CompactExhaustion.exists_superset_of_isCompact _ hL⟩
  have e : (Kc : ℕ → Set (unitAreaLocus A)) = h.choose := dite_eq_left h
  rw [e]
  exact h.choose_spec

/-- **The data of Theorem 1.10 at one backward limit `ν`**: the marked cover with its geometry and
the multiplicative ergodic theorem (`Inputs38XBase`). No field depends on `ν`. Everything else is
constructed from them: the stratum data `base.I`, the boxes `base.GD`, the star norm and the
constants of Lemma 5.2 (`Sec11_Relative/StarNormStratum.lean`), the isometric coordinates of the
relative kernel
(`base.relIso_forLaw`). -/
structure Inputs38X (hg : 2 ≤ g) (hκ : ∀ i, 1 ≤ κ i) (𝔐 : SurfaceModel g κ A)
    (x₀ : unitAreaLocus A) (μ : Measure (unitAreaLocus A))
    (hμ : IsAffineInvariantMeasure (abelianPeriodDim g m) A μ)
    (herg : ErgodicSMul SL(2, ℝ) (unitAreaLocus A) μ)
    (hsupp : μ.support = closure (MulAction.orbit SL(2, ℝ) x₀))
    (ν : Measure (unitAreaLocus A)) [IsProbabilityMeasure ν]
    (hνM : ν (closure (MulAction.orbit SL(2, ℝ) x₀))ᶜ = 0)
    (hU : ∀ s : ℝ, ν.map (fun y => SL2.uSL s • y) = ν)
    (hsys : ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ j : ℕ,
      ∫⁻ y, 𝔐.sysInv (3 / 2) y ∂(ν.map fun y => SL2.aSL (-(j : ℝ)) • y) ≤ C)
    (hheight : ∀ N ∈ 𝔐.excludedLoci x₀, ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ j : ℕ,
      ∫⁻ y, 𝔐.height hg hκ N y ∂(ν.map fun y => SL2.aSL (-(j : ℝ)) • y) ≤ C) where
  /-- (G)/(X) the inputs that do not depend on `ν` -/
  base : Inputs38XBase 𝔐 hμ
variable {hg : 2 ≤ g} {hκ : ∀ i, 1 ≤ κ i} {𝔐 : SurfaceModel g κ A}
    {x₀ : unitAreaLocus A} {μ : Measure (unitAreaLocus A)}
    {hμ : IsAffineInvariantMeasure (abelianPeriodDim g m) A μ}
    {herg : ErgodicSMul SL(2, ℝ) (unitAreaLocus A) μ}
    {hsupp : μ.support = closure (MulAction.orbit SL(2, ℝ) x₀)}
    {ν : Measure (unitAreaLocus A)} [IsProbabilityMeasure ν]
    {hνM : ν (closure (MulAction.orbit SL(2, ℝ) x₀))ᶜ = 0}
    {hU : ∀ s : ℝ, ν.map (fun y => SL2.uSL s • y) = ν}
    {hsys : ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ j : ℕ,
      ∫⁻ y, 𝔐.sysInv (3 / 2) y ∂(ν.map fun y => SL2.aSL (-(j : ℝ)) • y) ≤ C}
    {hheight : ∀ N ∈ 𝔐.excludedLoci x₀, ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ j : ℕ,
      ∫⁻ y, 𝔐.height hg hκ N y ∂(ν.map fun y => SL2.aSL (-(j : ℝ)) • y) ≤ C}

set_option maxHeartbeats 1600000 in
/-- **Theorem 1.10 at one measure `ν`** from the objects built from the marked cover, through
`backward_moment_criterion_top38`. The uniqueness of the affine measure is [EMM15, p. 2], the
integrability of the inverse systole [NRW20, Theorem 2.3], and the hull of the discrete case
[EFW18]; the logarithmic height is `max(log sys⁻¹, 0)`. -/
theorem conclusion_of_cover (hg : 2 ≤ g) (hκ : ∀ i, 1 ≤ κ i)
    (hμ : IsAffineInvariantMeasure (abelianPeriodDim g m) A μ)
    (herg : ErgodicSMul SL(2, ℝ) (unitAreaLocus A) μ)
    (hsupp : μ.support = closure (MulAction.orbit SL(2, ℝ) x₀))
    (hνM : ν (closure (MulAction.orbit SL(2, ℝ) x₀))ᶜ = 0)
    (hU : ∀ s : ℝ, ν.map (fun y => SL2.uSL s • y) = ν)
    (hsys : ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ j : ℕ,
      ∫⁻ y, 𝔐.sysInv (3 / 2) y ∂(ν.map fun y => SL2.aSL (-(j : ℝ)) • y) ≤ C)
    (hheight : ∀ N ∈ 𝔐.excludedLoci x₀, ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ j : ℕ,
      ∫⁻ y, 𝔐.height hg hκ N y ∂(ν.map fun y => SL2.aSL (-(j : ℝ)) • y) ≤ C)
    (cover : 𝔐.CoverGeom) (hMET : Ruelle79.METStatement)
    (I : StratumInputs 𝔐 μ) (FI : FlatInputs I.G) (GD : GeomData I) (I7 : Sec7Inputs I.G)
    (hdeck : I.G.DeckPermutesComponents) (J : I.G.RelTransJoint) (hloc : Sat7.LocPlaque I.G)
    (hRS : L57R.RowSplit I.G) (hSecR : Sat15Com.SecRegAt I.G ν) (hΦb : GeomAtlas.PhiLocBdd I.G)
    (hιb : Sat10Inc.SecIotaBdd I.G) (hιs : Sat11Mix.SecIso I.G)
    (hsp : ∃ b₀ : I.G.Cmp, b₀ ∉ I.G.completeC)
    (hiso : Sat17Mix.RelIso I.G.V) : ν = μ := by
  have : 𝔐.CoverFacts := SurfaceModel.CoverFacts.ofGeom cover
  have : LocallyCompactSpace I.G.Mt := I.G.locallyCompactSpace_Mt
  have : PolishSpace I.G.Mt := Labels.polishSpace_of_locallyCompact _
  obtain ⟨B, Wt, hB, hW⟩ := Sat9Box.exists_box (Sat10Top.rsys_lb hg hκ 𝔐 hμ herg) I.G FI.proper
    I.shear hμ
  obtain ⟨C₀, qm, hC₀, hqm, hCz⟩ := Sat10Top.starSI_Cz_le hg hκ hμ herg I
  obtain ⟨C₁, hC₁⟩ := Sat10Top.relArel_bound hg hκ hμ herg I
  exact backward_moment_criterion_top38 hg hκ 𝔐 x₀ μ hμ herg hsupp ν hνM hU hsys hheight
    (Sat6.supportDichotomy_of_cover cover x₀ μ hμ herg hsupp)
    (Sat15.affineUnique x₀ μ hμ herg hsupp) (Sat6.hlen 𝔐) B hB I Wt hW I7
    (Sat6.multBranchInLoci_of_closed cover x₀ μ hμ herg hsupp I.G
      (I.G.isClosed_multBranch FI.proper))
    hdeck J (Sat7.leafLebesgue_of_affine hμ hloc) hSecR hΦb hιb hιs hsp FI
    (Sat6.oseledetsInput_of_met hMET I hμ (Sat6.bSpectrum_of_rates I hμ)) hRS
    Kc (Kc_spec (g := g) (κ := κ)).1 (Kc_spec (g := g) (κ := κ)).2 (fun Fl _ =>
      Sat6.diagCharts I I7 FI hdeck Fl Kc (Kc_spec (g := g) (κ := κ)).1
        (Kc_spec (g := g) (κ := κ)).2 (Γm I) (Γp I)) GD
    hiso
    (Sat10Top.starSI hg hκ hμ herg I) (Sat6.measurableSet_bad I.G I7 FI _ _) hMET
    (Sat10Top.oseledetsRelA hg hκ hμ herg I.G zero_le_two hC₁
      (Sat6.relSpectrum_of_bSpectrum hMET I.G hμ (Sat6.bSpectrum_of_rates I hμ)))
    (Sat10Top.logSys 𝔐) (Sat10Top.measurable_logSys_smul hg hκ 𝔐) hC₀ hqm hCz one_pos
    (ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top,
      NRW20.systole_integrable hg hκ 𝔐 μ hμ herg 1 le_rfl one_lt_two⟩)
    (Sat10Top.hmom_logSys 𝔐 μ hμ)
    (EFW18.EFW_of_axiom hg hκ hμ I _) (hinvR_of_affine μ hμ)
    (Sat6.measurable_PhiH I.G _) zero_le_two hC₁
    (Sat10Top.ofReal_exp_logSys_le 𝔐 (by norm_num))

/-- **The section chosen for `ν` is regular for `μ` and `ν`** (tex 2321, 2926–2955): the points
that are not good are `ν`-null by the height bounds of Theorem 1.10. -/
theorem Inputs38XBase.secRegAt
    {hμ₀ : IsAffineInvariantMeasure (abelianPeriodDim g m) A μ} (T : Inputs38XBase 𝔐 hμ₀)
    (hg : 2 ≤ g) (hκ : ∀ i, 1 ≤ κ i)
    (hμ : IsAffineInvariantMeasure (abelianPeriodDim g m) A μ)
    (herg : ErgodicSMul SL(2, ℝ) (unitAreaLocus A) μ)
    (hsupp : μ.support = closure (MulAction.orbit SL(2, ℝ) x₀))
    (hνM : ν (closure (MulAction.orbit SL(2, ℝ) x₀))ᶜ = 0)
    (hheight : ∀ N ∈ 𝔐.excludedLoci x₀, ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ j : ℕ,
      ∫⁻ y, 𝔐.height hg hκ N y ∂(ν.map fun y => SL2.aSL (-(j : ℝ)) • y) ≤ C) :
    Sat15Com.SecRegAt (T.forLaw ν).C₀.G.toCover ν := by
  have := hμ.isProbabilityMeasure
  have : 𝔐.CoverFacts := SurfaceModel.CoverFacts.ofGeom T.cover
  have hgood := ae_good_of_heights hg hκ 𝔐 x₀ hsupp (T.forLaw ν).C.G
    (Sat6.multBranchInLoci_of_closed T.cover x₀ μ hμ herg hsupp (T.forLaw ν).C.G
      ((T.forLaw ν).C.G.isClosed_multBranch
        (Sat8.flatInputs (T.forLaw ν).C.G (T.forLaw ν).hprop).proper))
    (BackwardMoments.lociCountable hg hκ 𝔐) ν hνM hheight
  have : SFinite (T.forLaw ν).C₀.G.reg := inferInstanceAs (SFinite ν)
  exact (T.forLaw ν).C₀.G.secRegAt (T.forLaw ν).hprop hgood

/-- **Theorem 1.10 at one measure `ν`** from `Inputs38X`. -/
theorem Inputs38X.conclusion
    (H : Inputs38X hg hκ 𝔐 x₀ μ hμ herg hsupp ν hνM hU hsys hheight) : ν = μ :=
  conclusion_of_cover hg hκ hμ herg hsupp hνM hU hsys hheight H.base.cover H.base.hMET
    ((H.base.forLaw ν).I hg hκ hμ herg) ((H.base.forLaw ν).FI hg hκ hμ herg)
    ((H.base.forLaw ν).GD hg hκ hμ herg)
    (Sat8.sec7Inputs (H.base.forLaw ν).C.G (H.base.forLaw ν).C₀.G.stdCmp)
    (Sat8.deckPermutes (H.base.forLaw ν).C.G) ((H.base.forLaw ν).J hg hκ hμ herg)
    (Sat8.locPlaque (H.base.forLaw ν).C.G) (H.base.forLaw ν).hRS
    (H.base.secRegAt hg hκ hμ herg hsupp hνM hheight)
    (H.base.forLaw ν).C₀.G.phiLocBdd (H.base.forLaw ν).C₀.G.secIotaBdd
    (by exact (H.base.forLaw ν).C₀.G.secι_isometric)
    ((H.base.forLaw ν).exists_spare hg hκ hμ herg) (H.base.relIso_forLaw hg hκ hμ herg ν)

/-- The inputs `Inputs38X` for every measure `ν` allowed by the statement of Theorem 1.10. -/
def FamilyInputs38X (hg : 2 ≤ g) (hκ : ∀ i, 1 ≤ κ i) (𝔐 : SurfaceModel g κ A)
    (x₀ : unitAreaLocus A) (μ : Measure (unitAreaLocus A)) : Prop :=
  ∀ (hμ : IsAffineInvariantMeasure (abelianPeriodDim g m) A μ)
    (herg : ErgodicSMul SL(2, ℝ) (unitAreaLocus A) μ)
    (hsupp : μ.support = closure (MulAction.orbit SL(2, ℝ) x₀))
    (ν : Measure (unitAreaLocus A)) [IsProbabilityMeasure ν]
    (hνM : ν (closure (MulAction.orbit SL(2, ℝ) x₀))ᶜ = 0)
    (hU : ∀ s : ℝ, ν.map (fun y => SL2.uSL s • y) = ν)
    (hsys : ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ j : ℕ,
      ∫⁻ y, 𝔐.sysInv (3 / 2) y ∂(ν.map fun y => SL2.aSL (-(j : ℝ)) • y) ≤ C)
    (hheight : ∀ N ∈ 𝔐.excludedLoci x₀, ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ j : ℕ,
      ∫⁻ y, 𝔐.height hg hκ N y ∂(ν.map fun y => SL2.aSL (-(j : ℝ)) • y) ≤ C),
    Nonempty (Inputs38X hg hκ 𝔐 x₀ μ hμ herg hsupp ν hνM hU hsys hheight)

/-- **One marked cover serves every `ν`**: no input of Theorem 1.10 depends on the backward limit
any more.  The cover is asked for an ergodic `μ` whose support is the closure of one orbit -/
theorem familyInputs38X_of_base (hg : 2 ≤ g) (hκ : ∀ i, 1 ≤ κ i) (𝔐 : SurfaceModel g κ A)
    (x₀ : unitAreaLocus A) (μ : Measure (unitAreaLocus A))
    (T : ∀ hμ : IsAffineInvariantMeasure (abelianPeriodDim g m) A μ,
      ErgodicSMul SL(2, ℝ) (unitAreaLocus A) μ →
      μ.support = closure (MulAction.orbit SL(2, ℝ) x₀) → Inputs38XBase 𝔐 hμ) :
    FamilyInputs38X hg hκ 𝔐 x₀ μ :=
  fun hμ herg hsupp _ _ _ _ _ _ => ⟨⟨T hμ herg hsupp⟩⟩

end Thm18

section MainX38

open Dynamics Moduli

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ} [hS : IsAbelianStratum g κ A]

/-- **Theorem 1.10 (Backward moment criterion)** from `Thm18.FamilyInputs38X` for every allowed `ν`,
through `backward_moment_criterion_top38`. -/
theorem theorem_1_10_X38 (hg : 2 ≤ g) (hκ : ∀ i, 1 ≤ κ i) (𝔐 : SurfaceModel g κ A)
    (x₀ : unitAreaLocus A) (μ : Measure (unitAreaLocus A))
    (H : Thm18.FamilyInputs38X hg hκ 𝔐 x₀ μ) :
    backward_moment_criterionStatement hg hκ 𝔐 x₀ μ := by
  intro hμ herg hsupp ν _ hνM hU hsys hheight
  obtain ⟨T⟩ := H hμ herg hsupp ν hνM hU hsys hheight
  exact T.conclusion

/-- **Theorem 1.10 (Backward moment criterion)** from the marked cover of `M` with its geometry and
the multiplicative ergodic theorem (`Inputs38XBase`). -/
theorem theorem_1_10_of_base (hg : 2 ≤ g) (hκ : ∀ i, 1 ≤ κ i) (𝔐 : SurfaceModel g κ A)
    (x₀ : unitAreaLocus A) (μ : Measure (unitAreaLocus A))
    (T : ∀ hμ : IsAffineInvariantMeasure (abelianPeriodDim g m) A μ,
      ErgodicSMul SL(2, ℝ) (unitAreaLocus A) μ →
      μ.support = closure (MulAction.orbit SL(2, ℝ) x₀) → Thm18.Inputs38XBase 𝔐 hμ) :
    backward_moment_criterionStatement hg hκ 𝔐 x₀ μ :=
  theorem_1_10_X38 hg hκ 𝔐 x₀ μ (Thm18.familyInputs38X_of_base hg hκ 𝔐 x₀ μ T)

/-- **The inputs of Theorem 1.1**: a surface model whose cover is the paper's normal level cover
(`SurfaceModel.CoverGeom`, (G), tex 752–756) and `Thm18.FamilyInputs38X` for it. -/
def Thm11.Inputs38X (hg : 2 ≤ g) (hκ : ∀ i, 1 ≤ κ i) (x₀ : unitAreaLocus A)
    (μ : Measure (unitAreaLocus A)) : Prop :=
  ∃ 𝔐 : SurfaceModel g κ A, Nonempty 𝔐.CoverGeom ∧ Thm18.FamilyInputs38X hg hκ 𝔐 x₀ μ

/-- From `Thm11.Inputs38X`, Theorem 1.10 for a surface model satisfying `CoverFacts` (the
hypothesis `H18` of `circle_limit`). -/
theorem Thm11.Inputs38X.thm18 {hg : 2 ≤ g} {hκ : ∀ i, 1 ≤ κ i} {x₀ : unitAreaLocus A}
    {μ : Measure (unitAreaLocus A)} (H : Thm11.Inputs38X hg hκ x₀ μ) :
    ∃ 𝔐 : SurfaceModel g κ A, 𝔐.CoverFacts ∧ backward_moment_criterionStatement hg hκ 𝔐 x₀ μ :=
  let ⟨𝔐, ⟨G⟩, h𝔐⟩ := H
  ⟨𝔐, SurfaceModel.CoverFacts.ofGeom G, theorem_1_10_X38 hg hκ 𝔐 x₀ μ h𝔐⟩

/-- **Theorem 1.1**, weak convergence of the circle measures, from `Thm11.Inputs38X`. -/
theorem theorem_1_1_weak_X38 (hg : 2 ≤ g) (hκ : ∀ i, 1 ≤ κ i) (x₀ : unitAreaLocus A)
    (μ : Measure (unitAreaLocus A)) (hμ : IsAffineInvariantMeasure (abelianPeriodDim g m) A μ)
    (herg : ErgodicSMul SL(2, ℝ) (unitAreaLocus A) μ)
    (hsupp : μ.support = closure (MulAction.orbit SL(2, ℝ) x₀))
    (H : Thm11.Inputs38X hg hκ x₀ μ) :
    Tendsto (fun t : ℝ => circleProb t x₀) atTop
      (𝓝 (⟨μ, hμ.isProbabilityMeasure⟩ : ProbabilityMeasure (unitAreaLocus A))) :=
  tendsto_circleProb hg hκ x₀ μ hμ herg hsupp H.thm18

/-- **Theorem 1.1 (Individual circle limit)** from `Thm11.Inputs38X`. -/
theorem theorem_1_1_X38 (hg : 2 ≤ g) (hκ : ∀ i, 1 ≤ κ i) (x₀ : unitAreaLocus A)
    (μ : Measure (unitAreaLocus A)) (hμ : IsAffineInvariantMeasure (abelianPeriodDim g m) A μ)
    (herg : ErgodicSMul SL(2, ℝ) (unitAreaLocus A) μ)
    (hsupp : μ.support = closure (MulAction.orbit SL(2, ℝ) x₀))
    (H : Thm11.Inputs38X hg hκ x₀ μ) (φ : unitAreaLocus A →ᵇ ℝ) :
    Tendsto (fun t : ℝ => (2 * Real.pi)⁻¹ *
        ∫ θ in (0 : ℝ)..2 * Real.pi, φ ((SL2.aSL t * SL2.rSL θ) • x₀))
      atTop (𝓝 (∫ x, φ x ∂μ)) :=
  circle_limit hg hκ x₀ μ hμ herg hsupp H.thm18 φ

end MainX38

section Thm13X38

open Dynamics Moduli

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X]

/-- **`Thm11.Inputs38X` at one given stratum**: the inputs of Theorem 1.1 for every point and
measure of the stratum `X` of `A`. -/
def Thm11.AllInputs38X' (A : X → ℝ) [IsAbelianStratum g κ A] : Prop :=
  ∀ (hg : 2 ≤ g) (hκ : ∀ i, 1 ≤ κ i) (x₀ : unitAreaLocus A) (μ : Measure (unitAreaLocus A)),
    Thm11.Inputs38X (g := g) (κ := κ) hg hκ x₀ μ

/-- **Theorem 1.1 at the given stratum** from `Thm11.AllInputs38X'`. -/
theorem Thm11.AllInputs38X'.theorem11 {A : X → ℝ} [IsAbelianStratum g κ A]
    (H : Thm11.AllInputs38X' (g := g) (κ := κ) A) (hg : 2 ≤ g) (hκ : ∀ i, 1 ≤ κ i)
    (x₀ : unitAreaLocus A)
    (μ : Measure (unitAreaLocus A)) (hμ : IsAffineInvariantMeasure (abelianPeriodDim g m) A μ)
    (herg : ErgodicSMul SL(2, ℝ) (unitAreaLocus A) μ)
    (hsupp : μ.support = closure (MulAction.orbit SL(2, ℝ) x₀)) :
    Tendsto (fun t : ℝ => circleProb t x₀) atTop
      (𝓝 (⟨μ, hμ.isProbabilityMeasure⟩ : ProbabilityMeasure (unitAreaLocus A))) :=
  theorem_1_1_weak_X38 hg hκ x₀ μ hμ herg hsupp (H hg hκ x₀ μ)

/-- **[EMM15, Theorem 2.1] at the given stratum** from `Thm11.AllInputs38X'` (the cover component
does not depend on the measure; it is read at `μ = 0`). -/
theorem Thm11.AllInputs38X'.emm21 {A : X → ℝ} [IsAbelianStratum g κ A]
    (H : Thm11.AllInputs38X' (g := g) (κ := κ) A) (hg : 2 ≤ g) (hκ : ∀ i, 1 ≤ κ i)
    (x₀ : unitAreaLocus A) :
    ∃ μ : Measure (unitAreaLocus A), IsAffineInvariantMeasure (abelianPeriodDim g m) A μ ∧
      ErgodicSMul SL(2, ℝ) (unitAreaLocus A) μ ∧
      μ.support = closure (MulAction.orbit SL(2, ℝ) x₀) := by
  obtain ⟨𝔐, ⟨G⟩, -⟩ := H hg hκ x₀ 0
  have := SurfaceModel.CoverFacts.ofGeom G
  exact EMM15.orbit_closure_affine hg hκ 𝔐 x₀

end Thm13X38

/-- (G) **The presented surface in an ordinary stratum, with the inputs of Theorem 1.1 at that
stratum** (`h11 : Thm11.AllInputs38X'`). -/
structure StratumPresentationI38 {ι : Type*} [Finite ι] (P : PolySystem ι) where
  g : ℕ
  m : ℕ
  κ : Fin m → ℕ
  X : Type
  [instTop : TopologicalSpace X]
  [instT2 : T2Space X]
  [instLC : LocallyCompactSpace X]
  [instSC : SecondCountableTopology X]
  [instMS : MeasurableSpace X]
  [instBorel : BorelSpace X]
  [instCharted : ChartedSpace (Dynamics.PeriodSpace (Dynamics.abelianPeriodDim g m)) X]
  [instSL : MulAction SL(2, ℝ) X]
  [instR : MulAction {r : ℝ // 0 < r} X]
  A : X → ℝ
  [instStratum : IsAbelianStratum g κ A]
  cyl : StratumCylindersG (g := g) (κ := κ) P A
  h11 : Thm11.AllInputs38X' (g := g) (κ := κ) A

/-- **Theorem 1.3, situations (a) and (b), from the inputs at the presented stratum.** -/
theorem count_tendsto_of_stratumI38 {ι : Type*} [Finite ι] (P : PolySystem ι)
    (B : StratumPresentationI38 P) :
    ∃ c, 0 < c ∧ Tendsto (fun L => (P.count L : ℝ) / L ^ 2) atTop (𝓝 c) := by
  cases B with
  | mk g m κ X A cyl h11 =>
  exact count_tendsto_of_stratumG_at (h11.theorem11 cyl.hg cyl.hκ) (h11.emm21 cyl.hg cyl.hκ)
    NRW20.thm22 Vo03.thm13 P cyl

end RationalBilliards
