/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec12_Closing.StageStatements
import RationalBilliards.MarkedCover.CoverFactsOfCover

/-!
# Propositions 9.8, 10.3 and 11.1 in the setting of Theorem 1.10

For an orbit closure with its marked cover: the discrete case is excluded (`Inputs38X₀.prop98`,
Proposition 9.8), the mixed case is excluded (`Inputs38X₀.prop103`, tex 4478–4482) and the relative
directions are complete (`Inputs38X₀.prop111`).  `Inputs38X₀.conclusion`: Theorem 1.10 at one
measure `ν`.
-/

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

section Stage

variable {cover : 𝔐.CoverGeom} {hMET : Ruelle79.METStatement} {I : StratumInputs 𝔐 μ}
  {FI : FlatInputs I.G} {GD : GeomData I} {I7 : Sec7Inputs I.G}
  {hdeck : I.G.DeckPermutesComponents} {J : I.G.RelTransJoint}

set_option maxHeartbeats 1600000 in
/-- **The stages exist for all large block lengths if and only if the proposition holds**
(`Sat8Cert.stageHyp_iff`), for an orbit closure with its marked cover -/
theorem stageHyp_iff₀ (cover : 𝔐.CoverGeom) (hMET : Ruelle79.METStatement) (GD : GeomData I)
    (I7 : Sec7Inputs I.G) (hdeck : I.G.DeckPermutesComponents) (J : I.G.RelTransJoint)
    (hνM : ν (closure (MulAction.orbit SL(2, ℝ) x₀))ᶜ = 0)
    (hU : ∀ s : ℝ, ν.map (fun y => SL2.uSL s • y) = ν)
    (hsys : ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ j : ℕ,
      ∫⁻ y, 𝔐.sysInv (3 / 2) y ∂(ν.map fun y => SL2.aSL (-(j : ℝ)) • y) ≤ C)
    (hheight : ∀ N ∈ 𝔐.excludedLoci x₀, ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ j : ℕ,
      ∫⁻ y, 𝔐.height hg hκ N y ∂(ν.map fun y => SL2.aSL (-(j : ℝ)) • y) ≤ C)
    (hloc : Sat7.LocPlaque I.G) (hRS : L57R.RowSplit I.G)
    (hSecR : Sat15Com.SecRegAt I.G ν) (hΦb : GeomAtlas.PhiLocBdd I.G)
    (hιb : Sat10Inc.SecIotaBdd I.G) (hιs : Sat11Mix.SecIso I.G)
    (hsp : ∃ b₀ : I.G.Cmp, b₀ ∉ I.G.completeC) :
    haveI : 𝔐.CoverFacts := SurfaceModel.CoverFacts.ofGeom cover
    (DiscInPos I FI I7 GD ν hU Kc ↔ Prop98Pos I FI Kc ν) ∧
    (DiscInNeg I FI I7 GD ν hU Kc ↔ Prop98Neg I FI Kc ν) ∧
    (StageHyp103 hg hκ 𝔐 x₀ μ hμ herg hsupp ν hU hheight
        (Sat6.supportDichotomy_of_cover cover x₀ μ hμ herg hsupp)
        (Sat15.affineUnique x₀ μ hμ herg hsupp) I I7 hdeck J FI
        (Sat6.oseledetsInput_of_met hMET I hμ (Sat6.bSpectrum_of_rates I hμ)) Kc GD ↔
      Prop103 I FI Kc ν) ∧
    (StageHyp111 hg hκ 𝔐 x₀ μ hμ herg hsupp ν hU hheight
        (Sat6.supportDichotomy_of_cover cover x₀ μ hμ herg hsupp)
        (Sat15.affineUnique x₀ μ hμ herg hsupp) I I7 hdeck J FI
        (Sat6.oseledetsInput_of_met hMET I hμ (Sat6.bSpectrum_of_rates I hμ)) Kc GD
        (Sat10Top.starSI hg hκ hμ herg I) ↔
      Prop111 I FI Kc ν) := by
  have : 𝔐.CoverFacts := SurfaceModel.CoverFacts.ofGeom cover
  have : LocallyCompactSpace I.G.Mt := I.G.locallyCompactSpace_Mt
  have : PolishSpace I.G.Mt := Labels.polishSpace_of_locallyCompact _
  obtain ⟨C₀, qm, hC₀, hqm, hCz⟩ := Sat10Top.starSI_Cz_le hg hκ hμ herg I
  obtain ⟨C₁, hC₁⟩ := Sat10Top.relArel_bound hg hκ hμ herg I
  exact Thm18.stageHyp_iff hg hκ 𝔐 x₀ μ hμ herg hsupp ν hνM hU hsys hheight
    (Sat6.supportDichotomy_of_cover cover x₀ μ hμ herg hsupp)
    (Sat15.affineUnique x₀ μ hμ herg hsupp) (Sat6.hlen 𝔐) I I7
    (Sat6.multBranchInLoci_of_closed cover x₀ μ hμ herg hsupp I.G
      (I.G.isClosed_multBranch FI.proper))
    hdeck J (Sat7.leafLebesgue_of_affine hμ hloc) hSecR hΦb hιb hιs hsp FI
    (Sat6.oseledetsInput_of_met hMET I hμ (Sat6.bSpectrum_of_rates I hμ)) hRS
    Kc (Kc_spec (g := g) (κ := κ)).1 (Kc_spec (g := g) (κ := κ)).2 (fun Fl _ =>
      Sat6.diagCharts I I7 FI hdeck Fl Kc (Kc_spec (g := g) (κ := κ)).1
        (Kc_spec (g := g) (κ := κ)).2 (Γm I) (Γp I)) GD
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

/-- **Proposition 11.1 from the other inputs** (`stageHyp111_holds`). -/
theorem prop111_of_inputs {FI : FlatInputs I.G} (cover : 𝔐.CoverGeom)
    (hMET : Ruelle79.METStatement) (GD : GeomData I) (I7 : Sec7Inputs I.G)
    (hdeck : I.G.DeckPermutesComponents) (J : I.G.RelTransJoint)
    (hμ : IsAffineInvariantMeasure (abelianPeriodDim g m) A μ)
    (herg : ErgodicSMul SL(2, ℝ) (unitAreaLocus A) μ)
    (hsupp : μ.support = closure (MulAction.orbit SL(2, ℝ) x₀))
    (hνM : ν (closure (MulAction.orbit SL(2, ℝ) x₀))ᶜ = 0)
    (hU : ∀ s : ℝ, ν.map (fun y => SL2.uSL s • y) = ν)
    (hsys : ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ j : ℕ,
      ∫⁻ y, 𝔐.sysInv (3 / 2) y ∂(ν.map fun y => SL2.aSL (-(j : ℝ)) • y) ≤ C)
    (hheight : ∀ N ∈ 𝔐.excludedLoci x₀, ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ j : ℕ,
      ∫⁻ y, 𝔐.height hg hκ N y ∂(ν.map fun y => SL2.aSL (-(j : ℝ)) • y) ≤ C)
    (hloc : Sat7.LocPlaque I.G) (hRS : L57R.RowSplit I.G)
    (hSecR : Sat15Com.SecRegAt I.G ν) (hΦb : GeomAtlas.PhiLocBdd I.G)
    (hιb : Sat10Inc.SecIotaBdd I.G) (hιs : Sat11Mix.SecIso I.G)
    (hsp : ∃ b₀ : I.G.Cmp, b₀ ∉ I.G.completeC) : Prop111 I FI Kc ν :=
  haveI : 𝔐.CoverFacts := SurfaceModel.CoverFacts.ofGeom cover
  (stageHyp_iff₀ (hsupp := hsupp) cover hMET GD I7 hdeck J hνM hU hsys hheight hloc hRS hSecR hΦb
    hιb hιs hsp).2.2.2.1 (stageHyp111_holds hg hκ 𝔐 x₀ μ hμ herg hsupp ν hνM hU hheight _ _ I I7
      (Sat6.multBranchInLoci_of_closed cover x₀ μ hμ herg hsupp I.G
        (I.G.isClosed_multBranch FI.proper)) hdeck J hιs hsp FI _ Kc GD _)

set_option maxHeartbeats 1600000 in
/-- **Proposition 9.8 from the other inputs** (tex 4071–4082, positive and negative stages): the
clauses are theorems (`hgeom_of_terms`, `hgeomn_of_terms`) and so is their one input, the closeness
of the terminal ends of the retained pairs (`Sat17Com.closeStepPos`, `closeStepNeg`). -/
theorem prop98_of_inputs {FI : FlatInputs I.G} (cover : 𝔐.CoverGeom)
    (hMET : Ruelle79.METStatement) (GD : GeomData I) (I7 : Sec7Inputs I.G)
    (hdeck : I.G.DeckPermutesComponents) (J : I.G.RelTransJoint)
    (hμ : IsAffineInvariantMeasure (abelianPeriodDim g m) A μ)
    (herg : ErgodicSMul SL(2, ℝ) (unitAreaLocus A) μ)
    (hsupp : μ.support = closure (MulAction.orbit SL(2, ℝ) x₀))
    (hνM : ν (closure (MulAction.orbit SL(2, ℝ) x₀))ᶜ = 0)
    (hU : ∀ s : ℝ, ν.map (fun y => SL2.uSL s • y) = ν)
    (hsys : ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ j : ℕ,
      ∫⁻ y, 𝔐.sysInv (3 / 2) y ∂(ν.map fun y => SL2.aSL (-(j : ℝ)) • y) ≤ C)
    (hheight : ∀ N ∈ 𝔐.excludedLoci x₀, ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ j : ℕ,
      ∫⁻ y, 𝔐.height hg hκ N y ∂(ν.map fun y => SL2.aSL (-(j : ℝ)) • y) ≤ C)
    (hloc : Sat7.LocPlaque I.G) (hRS : L57R.RowSplit I.G)
    (hSecR : Sat15Com.SecRegAt I.G ν) (hΦb : GeomAtlas.PhiLocBdd I.G)
    (hιb : Sat10Inc.SecIotaBdd I.G) (hιs : Sat11Mix.SecIso I.G)
    (hsp : ∃ b₀ : I.G.Cmp, b₀ ∉ I.G.completeC) : Prop98Pos I FI Kc ν ∧ Prop98Neg I FI Kc ν := by
  have : 𝔐.CoverFacts := SurfaceModel.CoverFacts.ofGeom cover
  have : LocallyCompactSpace I.G.Mt := I.G.locallyCompactSpace_Mt
  have : PolishSpace I.G.Mt := Labels.polishSpace_of_locallyCompact _
  have h := stageHyp_iff₀ (hμ := hμ) (herg := herg) (hsupp := hsupp) (FI := FI) cover hMET GD I7
    hdeck J hνM hU hsys hheight hloc hRS hSecR hΦb hιb hιs hsp
  have hdich := Sat6.supportDichotomy_of_cover cover x₀ μ hμ herg hsupp
  have huniq := Sat15.affineUnique x₀ μ hμ herg hsupp
  have O := Sat6.oseledetsInput_of_met hMET I hμ (Sat6.bSpectrum_of_rates I hμ)
  have hgood := ae_good_of_heights hg hκ 𝔐 x₀ hsupp I.G
    (Sat6.multBranchInLoci_of_closed cover x₀ μ hμ herg hsupp I.G
      (I.G.isClosed_multBranch FI.proper)) (BackwardMoments.lociCountable hg hκ 𝔐) ν hνM hheight
  have hDiag := fun Fl (_ : FlagE I FI ν Kc (Γm I) (Γp I) Fl) =>
    Sat6.diagCharts I I7 FI hdeck Fl Kc (Kc_spec (g := g) (κ := κ)).1
      (Kc_spec (g := g) (κ := κ)).2 (Γm I) (Γp I)
  exact ⟨h.1.1 ⟨Sat17Com.closeStepPos hg hκ x₀ hμ herg hsupp hdich huniq (Sat6.hlen 𝔐) I FI O
      (fun q => (hRS.harm_y q).le) I7 GD ν hU hsys hheight hgood Kc hDiag⟩,
    h.2.1.1 ⟨Sat17Com.closeStepNeg hg hκ x₀ hμ herg hsupp hdich huniq (Sat6.hlen 𝔐) I FI O
      (fun q => (hRS.harm_y q).le) I7 GD ν hU hsys hheight hgood Kc hDiag⟩⟩

set_option maxHeartbeats 1600000 in
/-- **Proposition 10.3 from the other inputs** (tex 4478–4482, proof tex 4084–4488): the clause is
a theorem (`Sat18Mix.hgeomMix_of_relIso`), and so is its last step, the terminal comparison at the
rows (`MixRel22.StageMixPre.nearSteps`; tex 4339–4344).  `hiso`: the coordinates of the relative
kernel are isometric (D; `Inputs38XBase.relIso_forLaw`). -/
theorem prop103_of_inputs {FI : FlatInputs I.G} (cover : 𝔐.CoverGeom)
    (hMET : Ruelle79.METStatement) (GD : GeomData I) (I7 : Sec7Inputs I.G)
    (hdeck : I.G.DeckPermutesComponents) (J : I.G.RelTransJoint)
    (hμ : IsAffineInvariantMeasure (abelianPeriodDim g m) A μ)
    (herg : ErgodicSMul SL(2, ℝ) (unitAreaLocus A) μ)
    (hsupp : μ.support = closure (MulAction.orbit SL(2, ℝ) x₀))
    (hνM : ν (closure (MulAction.orbit SL(2, ℝ) x₀))ᶜ = 0)
    (hU : ∀ s : ℝ, ν.map (fun y => SL2.uSL s • y) = ν)
    (hsys : ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ j : ℕ,
      ∫⁻ y, 𝔐.sysInv (3 / 2) y ∂(ν.map fun y => SL2.aSL (-(j : ℝ)) • y) ≤ C)
    (hheight : ∀ N ∈ 𝔐.excludedLoci x₀, ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ j : ℕ,
      ∫⁻ y, 𝔐.height hg hκ N y ∂(ν.map fun y => SL2.aSL (-(j : ℝ)) • y) ≤ C)
    (hloc : Sat7.LocPlaque I.G) (hRS : L57R.RowSplit I.G)
    (hSecR : Sat15Com.SecRegAt I.G ν) (hΦb : GeomAtlas.PhiLocBdd I.G)
    (hιb : Sat10Inc.SecIotaBdd I.G) (hιs : Sat11Mix.SecIso I.G)
    (hsp : ∃ b₀ : I.G.Cmp, b₀ ∉ I.G.completeC) (hiso : Sat17Mix.RelIso I.G.V) :
    Prop103 I FI Kc ν := by
  have : 𝔐.CoverFacts := SurfaceModel.CoverFacts.ofGeom cover
  have : LocallyCompactSpace I.G.Mt := I.G.locallyCompactSpace_Mt
  have : PolishSpace I.G.Mt := Labels.polishSpace_of_locallyCompact _
  have h := stageHyp_iff₀ (hμ := hμ) (herg := herg) (hsupp := hsupp) (FI := FI) cover hMET GD I7
    hdeck J hνM hU hsys hheight hloc hRS hSecR hΦb hιb hιs hsp
  have hmb := Sat6.multBranchInLoci_of_closed cover x₀ μ hμ herg hsupp I.G
    (I.G.isClosed_multBranch FI.proper)
  have hgood := ae_good_of_heights hg hκ 𝔐 x₀ hsupp I.G hmb
    (BackwardMoments.lociCountable hg hκ 𝔐) ν hνM hheight
  exact h.2.2.1.1 fun hSecR hΦb hιb => Sat18Mix.hgeomMix_of_relIso hg hκ x₀ hμ herg hsupp
    (Sat6.supportDichotomy_of_cover cover x₀ μ hμ herg hsupp)
    (Sat15.affineUnique x₀ μ hμ herg hsupp) (Sat6.hlen 𝔐) I FI
    (Sat6.oseledetsInput_of_met hMET I hμ (Sat6.bSpectrum_of_rates I hμ))
    (fun q => (hRS.harm_y q).le) I7 GD hιs hΦb hιb I.shear hsp ν hνM hU hsys hheight hgood hSecR Kc
    hdeck J hmb hiso

end Stage

/-! ### `Inputs38X₀` -/

/-- **The inputs of Theorem 1.10**: `Inputs38X`; nothing here depends on `ν`. -/
structure Inputs38X₀ (hg : 2 ≤ g) (hκ : ∀ i, 1 ≤ κ i) (𝔐 : SurfaceModel g κ A)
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

namespace Inputs38X₀

variable (H : Inputs38X₀ hg hκ 𝔐 x₀ μ hμ herg hsupp ν hνM hU hsys hheight)

/-- The stratum inputs (constructed from `base`). -/
noncomputable abbrev I : StratumInputs 𝔐 μ := (H.base.forLaw ν).I hg hκ hμ herg

/-- The flat bundle inputs (proved from `base`). -/
theorem FI : FlatInputs H.I.G := (H.base.forLaw ν).FI hg hκ hμ herg

/-- The compact exhaustion. -/
noncomputable abbrev Kc (_H : Inputs38X₀ hg hκ 𝔐 x₀ μ hμ herg hsupp ν hνM hU hsys hheight) :
    ℕ → Set (unitAreaLocus A) := Thm18.Kc

end Inputs38X₀

/-- **Proposition 9.8** (tex 4071–4082) in the setting of Theorem 1.10, for a backward limit `ν` -/
theorem Inputs38X₀.prop98 (H : Inputs38X₀ hg hκ 𝔐 x₀ μ hμ herg hsupp ν hνM hU hsys hheight) :
    Prop98Pos H.I H.FI H.Kc ν ∧ Prop98Neg H.I H.FI H.Kc ν :=
  prop98_of_inputs (hg := hg) (hκ := hκ) H.base.cover H.base.hMET
    ((H.base.forLaw ν).GD hg hκ hμ herg)
    (Sat8.sec7Inputs (H.base.forLaw ν).C.G (H.base.forLaw ν).C₀.G.stdCmp)
    (Sat8.deckPermutes (H.base.forLaw ν).C.G) ((H.base.forLaw ν).J hg hκ hμ herg) hμ herg hsupp hνM
    hU hsys hheight (Sat8.locPlaque (H.base.forLaw ν).C.G) (H.base.forLaw ν).hRS
    (H.base.secRegAt hg hκ hμ herg hsupp hνM hheight) (H.base.forLaw ν).C₀.G.phiLocBdd
    (H.base.forLaw ν).C₀.G.secIotaBdd (by exact (H.base.forLaw ν).C₀.G.secι_isometric)
    ((H.base.forLaw ν).exists_spare hg hκ hμ herg)

/-- **Proposition 11.1** (tex 4503–4512) in the setting of Theorem 1.10, for a backward limit `ν` -/
theorem Inputs38X₀.prop111 (H : Inputs38X₀ hg hκ 𝔐 x₀ μ hμ herg hsupp ν hνM hU hsys hheight) :
    Prop111 H.I H.FI H.Kc ν :=
  prop111_of_inputs (hg := hg) (hκ := hκ) H.base.cover H.base.hMET
    ((H.base.forLaw ν).GD hg hκ hμ herg)
    (Sat8.sec7Inputs (H.base.forLaw ν).C.G (H.base.forLaw ν).C₀.G.stdCmp)
    (Sat8.deckPermutes (H.base.forLaw ν).C.G) ((H.base.forLaw ν).J hg hκ hμ herg) hμ herg hsupp hνM
    hU hsys hheight (Sat8.locPlaque (H.base.forLaw ν).C.G) (H.base.forLaw ν).hRS
    (H.base.secRegAt hg hκ hμ herg hsupp hνM hheight) (H.base.forLaw ν).C₀.G.phiLocBdd
    (H.base.forLaw ν).C₀.G.secIotaBdd (by exact (H.base.forLaw ν).C₀.G.secι_isometric)
    ((H.base.forLaw ν).exists_spare hg hκ hμ herg)

/-- **Proposition 10.3** (tex 4478–4482) in the setting of Theorem 1.10, for a backward limit `ν` -/
theorem Inputs38X₀.prop103 (H : Inputs38X₀ hg hκ 𝔐 x₀ μ hμ herg hsupp ν hνM hU hsys hheight) :
    Prop103 H.I H.FI H.Kc ν :=
  prop103_of_inputs (hg := hg) (hκ := hκ) H.base.cover H.base.hMET
    ((H.base.forLaw ν).GD hg hκ hμ herg)
    (Sat8.sec7Inputs (H.base.forLaw ν).C.G (H.base.forLaw ν).C₀.G.stdCmp)
    (Sat8.deckPermutes (H.base.forLaw ν).C.G) ((H.base.forLaw ν).J hg hκ hμ herg) hμ herg hsupp hνM
    hU hsys hheight (Sat8.locPlaque (H.base.forLaw ν).C.G) (H.base.forLaw ν).hRS
    (H.base.secRegAt hg hκ hμ herg hsupp hνM hheight) (H.base.forLaw ν).C₀.G.phiLocBdd
    (H.base.forLaw ν).C₀.G.secIotaBdd (by exact (H.base.forLaw ν).C₀.G.secι_isometric)
    ((H.base.forLaw ν).exists_spare hg hκ hμ herg) (H.base.relIso_forLaw hg hκ hμ herg ν)

/-- The same record in the form of `Sec12_Closing/BackwardCriterion.lean`. -/
noncomputable def Inputs38X₀.toInputs38X
    (H : Inputs38X₀ hg hκ 𝔐 x₀ μ hμ herg hsupp ν hνM hU hsys hheight) :
    Inputs38X hg hκ 𝔐 x₀ μ hμ herg hsupp ν hνM hU hsys hheight :=
  ⟨H.base⟩

/-- **Theorem 1.10 at one measure `ν`**: `ν = μ`. -/
theorem Inputs38X₀.conclusion
    (H : Inputs38X₀ hg hκ 𝔐 x₀ μ hμ herg hsupp ν hνM hU hsys hheight) : ν = μ :=
  H.toInputs38X.conclusion

end Thm18
end RationalBilliards
