/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec12_Closing.BackwardCriterion

/-!
# The stages of Theorem 1.10 and Propositions 9.8, 10.3 and 11.1

The statements of the three propositions as the closing argument of Section 12 uses them
(`Prop98Pos`, `Prop98Neg`, tex 4071–4074, and the statements of Propositions 10.3 and 11.1), and
the statement for each that its stages exist for all large block lengths (`stageHyp111_holds` for
Proposition 11.1); the two forms are equivalent (`stageHyp_iff`).
-/

open MeasureTheory Set Filter Matrix ProbabilityTheory
open scoped ENNReal NNReal MatrixGroups CompactlySupported Topology BoundedContinuousFunction

namespace RationalBilliards
namespace Thm18

open Dynamics Moduli Centered LabelMeas Units2 SectionToBox StratumDisc2 DiscreteAssembly
open StratumCharts PlaqueLabel StratumInputs
open Top10

/-- `{P ∧ Q}` is null measurable if `{P}` and `{P → Q}` are (copy of the private lemma of
`Theorem18Top33`). -/
private lemma nm_and_of_imp {α : Type*} [MeasurableSpace α] {m : Measure α} {P Q : α → Prop}
    (hP : NullMeasurableSet {x | P x} m) (hPQ : NullMeasurableSet {x | P x → Q x} m) :
    NullMeasurableSet {x | P x ∧ Q x} m := by
  convert hP.inter hPQ using 1
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_inter_iff]
  exact ⟨fun h => ⟨h.1, fun _ => h.2⟩, fun h => ⟨h.1, h.2 h.1⟩⟩

-- the four hypotheses keep the parameters of the theorem; some occur only in the
-- constructed bridge of Lemma 4.2 and not in the clause
set_option linter.unusedVariables false

section Cert
open Module

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ} [hS : IsAbelianStratum g κ A]

variable {𝔐 : SurfaceModel g κ A} {μ : Measure (unitAreaLocus A)}

/-- **Proposition 9.8, positive stages** (tex 4071–4074), as the closing argument takes it: for
every labelling and every flag, the label of almost every point is not an exceptional label with
`dim S(η) = s`, the section hypothesis at `ℓ` and the discrete case. -/
def Prop98Pos (I : StratumInputs 𝔐 μ) (FI : FlatInputs I.G) (Kc : ℕ → Set (unitAreaLocus A))
    (ν : Measure (unitAreaLocus A)) : Prop :=
  ∀ lab, IsLabelling ν lab → ∀ Fl, FlagE I FI ν Kc (Γm I) (Γp I) Fl →
    ∀ s, ∀ ℓ < (I.G.V.N - 2) / 2, ∀ᵐ z ∂ν, I.ExS s (lab z) →
      I.SecAt (I.gWpos FI Fl (I.Gd57 FI Kc (Γm I) (Γp I) Fl) ℓ (lab z)) (lab z) →
        ¬ I.CaseAt (I.DiscC ((I.Dpos FI Kc (Γm I) (Γp I) Fl s ℓ (lab z)).zetaU (lab z))) (lab z)

/-- **Proposition 9.8, negative stages** (tex 4071–4074; the stages `k ≤ n`, tex 2494–2505),
for `S(η) = K`. -/
def Prop98Neg (I : StratumInputs 𝔐 μ) (FI : FlatInputs I.G) (Kc : ℕ → Set (unitAreaLocus A))
    (ν : Measure (unitAreaLocus A)) : Prop :=
  ∀ lab, IsLabelling ν lab → ∀ Fl, FlagE I FI ν Kc (Γm I) (Γp I) Fl →
    ∀ k, 1 ≤ k → k ≤ (I.G.V.N - 2) / 2 → ∀ᵐ z ∂ν, BackwardMoments.IsExceptional id μ (lab z) →
      I.relStab (lab z) = I.G.V.K →
      I.SecAt (I.gWneg FI Fl (I.Gd57 FI Kc (Γm I) (Γp I) Fl) k (lab z)) (lab z) →
        ¬ I.CaseAt (I.DiscC ((I.Dneg FI Kc (Γm I) (Γp I) Fl k (lab z)).zetaU (lab z))) (lab z)

/-- **Proposition 10.3** (tex 4478–4482): as `Prop98Pos` for the mixed case. -/
def Prop103 (I : StratumInputs 𝔐 μ) (FI : FlatInputs I.G) (Kc : ℕ → Set (unitAreaLocus A))
    (ν : Measure (unitAreaLocus A)) : Prop :=
  ∀ lab, IsLabelling ν lab → ∀ Fl, FlagE I FI ν Kc (Γm I) (Γp I) Fl →
    ∀ s, ∀ ℓ < (I.G.V.N - 2) / 2, ∀ᵐ z ∂ν, I.ExS s (lab z) →
      I.SecAt (I.gWpos FI Fl (I.Gd57 FI Kc (Γm I) (Γp I) Fl) ℓ (lab z)) (lab z) →
        ¬ I.CaseAt (I.MixC ((I.Dpos FI Kc (Γm I) (Γp I) Fl s ℓ (lab z)).zetaU (lab z))) (lab z)

/-- **Proposition 11.1** (tex 4503–4512): for every labelling and every flag, almost every
exceptional label with the section hypothesis at `n` has `S(η) = K`. -/
def Prop111 (I : StratumInputs 𝔐 μ) (FI : FlatInputs I.G) (Kc : ℕ → Set (unitAreaLocus A))
    (ν : Measure (unitAreaLocus A)) : Prop :=
  ∀ lab, IsLabelling ν lab → ∀ Fl, FlagE I FI ν Kc (Γm I) (Γp I) Fl →
    ∀ᵐ z ∂ν, BackwardMoments.IsExceptional id μ (lab z) →
      I.SecAt (I.gWpos FI Fl (I.Gd57 FI Kc (Γm I) (Γp I) Fl) ((I.G.V.N - 2) / 2) (lab z))
        (lab z) → I.relStab (lab z) = I.G.V.K

open StratumInputs Top10 in
open StratumRel RelDirections StageRelV6 StageRelV7 in
/-- **The clause `hgeomMix`** (Proposition 10.3), proved in `Sat18Mix.hgeomMix_of_relIso`. -/
def StageHyp103 (hg : 2 ≤ g) (hκ : ∀ i, 1 ≤ κ i)
    (𝔐 : SurfaceModel g κ A) [𝔐.CoverFacts] (x₀ : unitAreaLocus A) (μ : Measure (unitAreaLocus A))
    (hμ : IsAffineInvariantMeasure (abelianPeriodDim g m) A μ)
    (herg : ErgodicSMul SL(2, ℝ) (unitAreaLocus A) μ)
    (hsupp : μ.support = closure (MulAction.orbit SL(2, ℝ) x₀))
    (ν : Measure (unitAreaLocus A)) [IsProbabilityMeasure ν]
    (hU : ∀ s : ℝ, ν.map (fun y => SL2.uSL s • y) = ν)
    (hheight : ∀ N ∈ 𝔐.excludedLoci x₀, ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ j : ℕ,
      ∫⁻ y, 𝔐.height hg hκ N y ∂(ν.map fun y => SL2.aSL (-(j : ℝ)) • y) ≤ C)
    (hdich : BackwardMoments.SupportDichotomy g κ A 𝔐 x₀)
    (huniq : BackwardMoments.AffineUnique g κ A x₀ μ)
    (I : StratumInputs 𝔐 μ) (I7 : Sec7Inputs I.G) (hdeck : I.G.DeckPermutesComponents)
    (J : I.G.RelTransJoint)
    (FI : FlatInputs I.G) (O : ∀ b, 2 * b ≤ I.G.V.N - 2 → OseledetsInput I b)
    (Kc : ℕ → Set (unitAreaLocus A)) (GD : GeomData I) : Prop :=
    Sat15Com.SecRegAt I.G ν → GeomAtlas.PhiLocBdd I.G → Sat10Inc.SecIotaBdd I.G →
    ∃ Ech : ℕ → Set (unitAreaLocus A), ν (⋃ k, Ech k)ᶜ = 0 ∧
    ∀ (hνM' : ν (μ.support)ᶜ = 0)
      (hνC : ∀ᵐ x ∂ν, ∀ q : I.G.Mt, I.G.pr q = x → I.G.comp q ∈ I.G.completeC),
      ∀ lab (hlab : IsLabelling ν lab)
        (hlabE : ∀ j : ℕ, IsLabelling (ν.map fun y => SL2.aSL (-(j : ℝ)) • y) lab) Fl,
        ∀ hFl : FlagE I FI ν Kc (Γm I) (Γp I) Fl,
        -- the return charts are handed over (they are premises of the lemmas on the data)
        FlagFlow.DiagCharts I FI Fl Kc (Γm I) (Γp I) → ∀ s,
      ∀ ℓ (hℓ : ℓ < (I.G.V.N - 2) / 2),
      -- (D) `Pc` is the canonical family `Sat14.DlMix` (the paper's data (7.3) at the
      -- labels of all visits), and its properties are handed over (E, proved: `Sat14.DlMix_spec`).
      ∀ Pc : CaseParam.PCoord I (Sat10Mix.Lbl I) (s + ℓ) (I.G.V.r - s),
        Pc = Sat14.DlMix I7 GD FI Fl hFl.1.1 ν lab s ℓ →
        Top38D.PosStageData FI Fl Kc (Γm I) (Γp I) (Sat8Rel.mixEarlier ν) lab s ℓ Pc.D →
        -- (D, tex 4103) `Q = K ⊖ S` (`Sat12Mix.orthQ_DposC`)
        (∀ᵐ η ∂((Sat8Rel.mixEarlier ν).map lab), Module.finrank ℝ (I.relStab η) = s →
          Sat12Mix.OrthQ I η (Pc.D η)) →
        -- (D, tex 4113–4114) `e ⟂ W` (`Sat13Com.orthE_DposC`)
        (∀ᵐ η ∂((Sat8Rel.mixEarlier ν).map lab), Module.finrank ℝ (I.relStab η) = s →
          Sat13Com.OrthE I η (Pc.D η)) →
        (∀ η p, eucl ((Pc.D η).e p) ≤ 2) →
      ∃ (Bq : Sat10Mix.Lbl I → Matrix (Fin (I.G.V.r - s)) (Fin (I.G.V.r - s - 1)) ℝ)
        (hBq : Measurable Bq),
      ∀ (S : Set (Measure (unitAreaLocus A))) (hSm : MeasurableSet S),
      ∀ hSsub : S ⊆ {η | (I.ExS s η ∧
          I.SecAt (I.gWpos FI Fl (I.Gd57 FI Kc (Γm I) (Γp I) Fl) ℓ η) η) ∧
        I.CaseAt (I.MixC ((Pc.D η).zetaU η)) η},
      Sat10Mix.SecVolE I7 GD FI Fl Kc (Γm I) (Γp I) ν lab Pc Bq S →
      -- (E; tex 2457–2482, 4096–4119, 4408–4412) a set `Gd` of good
      -- sources, of full measure in the stage, is handed over: at the earlier point of every visit
      -- the frame (7.3) is direct, `W = span(y, S, Ê_ℓ)`, `S ⊂ W`, `Q ⟂ S`, the line projects
      -- nontrivially to `Q`, `span(W, e)` is isotropic, and the mixed vector is transported to the
      -- terminal point (the last statement only); by `Sat16Mix.ae_visFlag`,
      -- `W, e ⊂ S + span(y, Ê_{ℓ+1})` and `e ⟂ W`
      -- (`Sat16Mix.ae_rowFl`, tex 2889–2901): the frame of `F_{ℓ+1}` is that of `S + ℝy + Ê_ℓ`
      -- and one more vector, whence the representatives `q_j` and the flag planes of the rows
      ∀ (Gd : Set (unitAreaLocus A)) (hGdm : MeasurableSet Gd)
        (hGd1 : ∀ᵐ ω ∂ν, lab ω ∈ S → ω ∈ Gd) (hGd2 : ∀ ω ∈ Gd, ∀ j : ℕ, ω ∈ Sat16Mix.srcV I
          FI Fl lab (Sat8Rel.stgPlane I7 GD FI Fl ν lab s ℓ) Pc.D
          (Sat10Mix.DmL Pc.D (Sat10Mix.lineJ Pc I7 GD) (Sat10Mix.measurable_lineJ Pc I7 GD) Bq)
          (¬ ℓ ≠ 0) (ℓ + 1) j),
      ∀ (_ : Fact (ν (lab ⁻¹' S) ≠ 0)) (k : ℕ), stageMeas ν lab S (Ech k) ≠ 0 →
      ∀ γ > 0, ∃ (B : ℝ) (q : ℕ), ∀ bud > 0, ∃ η₀ : ℝ≥0∞, 0 < η₀ ∧ ∀ Cq : ℝ,
        (∀ j, stageMeas ν lab S {ω | Cq < I.qnPin FI Fl (I.rkP_succ_le hℓ) j ω} ≤ η₀) →
        -- the atlas is **constructed** (`Sat8Rel.stageAtlas`, over the Borel
        -- planes `Sat8Rel.stgPlane`), as in `hgeomRel`: over the planes `gWpos`, which are read at
        -- chosen points, no atlas can be supplied.  Its data are (G) an incomplete component `b₀`,
        -- the junk value (tex 2889–2890), and (C) the side `L` of the cubes (tex 2942)
        ∃ D : GeomAtlas.AtlasData I.G lab (Sat8Rel.stgPlane I7 GD FI Fl ν lab s ℓ) (1 + s + ℓ),
        (∃ (b₀ : I.G.Cmp) (hb₀ : b₀ ∉ I.G.completeC) (L : ℝ) (hL : 0 < L),
          D = Sat8Rel.stageAtlas I7 GD FI ν s ℓ hFl.1.1 hlab.1
            (Sat8Rel.stage_dim_le I (Fact.out (p := ν (lab ⁻¹' S) ≠ 0))
              (fun _ hη => (hSsub hη).1.1.2) hℓ.le) b₀ hb₀ L hL) ∧
        -- (E, proved: `Sat10Inc.ae_enlFacts_mix`; tex 4102–4124) the facts of the enlarged planes
        ∀ hEF : (∀ (L : ℝ) (hL0 : 0 < L), ∀ᵐ ζ ∂ν, lab ζ ∈ S → ∀ j : ℕ,
          Sat10Inc.EnlFacts (Sat10Inc.enlMix D Pc.D
            (Sat10Mix.DmL Pc.D (Sat10Mix.lineJ Pc I7 GD) (Sat10Mix.measurable_lineJ Pc I7 GD) Bq)
            (Sat10Inc.measurable_eMix GD hlab.1 Pc _ (Sat10Mix.measurable_lineJ Pc I7 GD)) hL0)
            (Sat10Inc.bwd j (lab ζ))),
        -- (C) the share of the retained set. The retained set `Kr₀` over regular points
        -- of the section (it exists, `Sat12Com.exists_retReg_atl`; loss for all large `N`) and the
        -- constants of the chart grid are handed over; the builder adapts to them
        -- the compact terminal graph `Gr` of the stage, for the loss `εg` of the prover,
        -- is handed over, as in `hgeomRel` (it exists, `Sat10Rel.exists_stageGraph_stratum`; tex
        -- 2321–2325, 4339–4343)
        ∃ ε₀ εg : ℝ≥0∞, ε₀ ≠ 0 ∧ εg ≠ 0 ∧
        ∀ (Gr : Sat10Rel.StageGraph (I.relModelInOf I7 hdeck hμ herg J) ν lab S εg)
          (Kr₀ : Set ((ℕ × (Sat10Inc.atl D fun _ => ⊤).𝒜) ×
            (Fin (1 + s + ℓ) → ℝ))), MeasurableSet Kr₀ →
          Sat11Com.RetReg (Sat10Inc.atl D fun _ => ⊤) Kr₀ →
          (∀ᶠ N : ℕ in atTop, ∑ j ∈ Finset.Icc 1 N, (stageMeas ν lab S).map
            (StageChartsV2.PlaqueAtlasT.earlyPt (Sat10Inc.atl D fun _ => ⊤) j) Kr₀ᶜ ≤ N * ε₀) →
        ∀ (c a R δ : ℝ) (pidx : GeomAtlas.Code I.G → ℕ), 0 < a → 0 ≤ R → 0 < δ →
          Measurable pidx → (Set.range pidx).Finite →
        -- the bridge of Lemma 4.2 (`StageGoodBlocks.GoodBridge`) is **constructed**; the prover
        -- gives the loss `εb` of the good blocks and is given the constant `CrB`
        ∃ εb : ℝ≥0∞, 0 < εb ∧ ∀ CrB : ℝ,
        ∃ K : MixedAssembly.MixedConstants, (c ≤ K.C ∧ K.a₀ ≤ a ∧ R ≤ K.C₀) ∧
        K.m = MixedAssembly.mixPackDim s ℓ ∧ K.B = B ∧ K.q = q ∧ ∃ (_ : K.dc.d = I.G.V.dV)
          (εI Cm : ℝ), 0 < εI ∧ ∀ᶠ h : ℕ in atTop,
          ∃ T : MixRel22.StageMixV25L I (I.relModelInOf I7 hdeck hμ herg J)
            GD FI Fl (Sat10Mix.lenIdx_le I hℓ) D (fun _ => ⊤) ν hνM' hνC
            (labelData_of_isLabelling ν hU lab hlab) S hSm
            (Ech k) K (MixedCase.mixedIncRate s I.Λ ℓ) (I.Λ ℓ) (MixedAssembly.mixJacRate I.Λ ℓ)
            γ bud h Pc (Sat10Mix.lineJ Pc I7 GD) (Sat10Mix.measurable_lineJ Pc I7 GD) Bq hBq
            (ℓ ≠ 0) εb εI (Real.exp CrB) (I.Λ ℓ) Cm I7 (by omega) Gd
            -- (E, proved) the good sources and the facts of the enlarged planes, from
            -- which the patches are constructed (`Sat15Mix.MixPatchIn`)
            ⟨hGdm, hGd1, fun ω h j => (hGd2 ω h j).1, Sat10Inc.label_at_visit hlab hlabE,
              hEF⟩ Gr,
            T.Z.qn = I.qnPin FI Fl (I.rkP_succ_le hℓ) ∧ T.Z.Cq = Cq ∧ T.Z.ηq = η₀ ∧
              T.Kr ⊆ Kr₀ ∧ T.Gs ⊆ Gd ∧
              Sat12Mix.CellTie T.cell pidx δ

open StratumInputs Top10 in
open StratumRel RelDirections StageRelV6 StageRelV7 in
/-- **The relative stages of Proposition 11.1 exist for all large block lengths** (a statement,
proved by `stageHyp111_holds`) -/
def StageHyp111 (hg : 2 ≤ g) (hκ : ∀ i, 1 ≤ κ i)
    (𝔐 : SurfaceModel g κ A) [𝔐.CoverFacts] (x₀ : unitAreaLocus A) (μ : Measure (unitAreaLocus A))
    (hμ : IsAffineInvariantMeasure (abelianPeriodDim g m) A μ)
    (herg : ErgodicSMul SL(2, ℝ) (unitAreaLocus A) μ)
    (hsupp : μ.support = closure (MulAction.orbit SL(2, ℝ) x₀))
    (ν : Measure (unitAreaLocus A)) [IsProbabilityMeasure ν]
    (hU : ∀ s : ℝ, ν.map (fun y => SL2.uSL s • y) = ν)
    (hheight : ∀ N ∈ 𝔐.excludedLoci x₀, ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ j : ℕ,
      ∫⁻ y, 𝔐.height hg hκ N y ∂(ν.map fun y => SL2.aSL (-(j : ℝ)) • y) ≤ C)
    (hdich : BackwardMoments.SupportDichotomy g κ A 𝔐 x₀)
    (huniq : BackwardMoments.AffineUnique g κ A x₀ μ)
    (I : StratumInputs 𝔐 μ) (I7 : Sec7Inputs I.G) (hdeck : I.G.DeckPermutesComponents)
    (J : I.G.RelTransJoint)
    (FI : FlatInputs I.G) (O : ∀ b, 2 * b ≤ I.G.V.N - 2 → OseledetsInput I b)
    (Kc : ℕ → Set (unitAreaLocus A)) (GD : GeomData I)
    (SI : RelFlat.StarInputs I.G ((I.G.V.N - 2) / 2 + I.G.V.r)) : Prop :=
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
            (Rel24.Nrem (1 + s + (I.G.V.N - 2) / 2) pidx δ PD.Kp))

/-- **The relative stages of Proposition 11.1 exist for all large block lengths** -/
theorem stageHyp111_holds (hg : 2 ≤ g) (hκ : ∀ i, 1 ≤ κ i)
    (𝔐 : SurfaceModel g κ A) [𝔐.CoverFacts] (x₀ : unitAreaLocus A) (μ : Measure (unitAreaLocus A))
    (hμ : IsAffineInvariantMeasure (abelianPeriodDim g m) A μ)
    (herg : ErgodicSMul SL(2, ℝ) (unitAreaLocus A) μ)
    (hsupp : μ.support = closure (MulAction.orbit SL(2, ℝ) x₀))
    (ν : Measure (unitAreaLocus A)) [IsProbabilityMeasure ν]
    (hνM : ν (closure (MulAction.orbit SL(2, ℝ) x₀))ᶜ = 0)
    (hU : ∀ s : ℝ, ν.map (fun y => SL2.uSL s • y) = ν)
    (hheight : ∀ N ∈ 𝔐.excludedLoci x₀, ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ j : ℕ,
      ∫⁻ y, 𝔐.height hg hκ N y ∂(ν.map fun y => SL2.aSL (-(j : ℝ)) • y) ≤ C)
    (hdich : BackwardMoments.SupportDichotomy g κ A 𝔐 x₀)
    (huniq : BackwardMoments.AffineUnique g κ A x₀ μ)
    (I : StratumInputs 𝔐 μ) (I7 : Sec7Inputs I.G) (hmb : MultBranchInLoci 𝔐 x₀ I.G)
    (hdeck : I.G.DeckPermutesComponents) (J : I.G.RelTransJoint)
    (hιs : Sat11Mix.SecIso I.G) (hsp : ∃ b₀ : I.G.Cmp, b₀ ∉ I.G.completeC)
    (FI : FlatInputs I.G) (O : ∀ b, 2 * b ≤ I.G.V.N - 2 → OseledetsInput I b)
    (Kc : ℕ → Set (unitAreaLocus A)) (GD : GeomData I)
    (SI : RelFlat.StarInputs I.G ((I.G.V.N - 2) / 2 + I.G.V.r)) :
    StageHyp111 hg hκ 𝔐 x₀ μ hμ herg hsupp ν hU hheight hdich huniq I I7 hdeck J FI O Kc GD SI :=
  hgeomRel_holds hg hκ 𝔐 x₀ μ hμ herg hsupp ν hνM hU hheight I I7 hmb hdeck J hιs hsp FI Kc GD SI

set_option maxHeartbeats 8000000 in
open StratumInputs Top10 in
open StratumRel RelDirections StageRelV6 StageRelV7 in
/-- **The stages exist for all large block lengths if and only if the proposition holds**, for each
of Propositions 9.8 (positive and negative stages), 10.3 and 11.1, in the setting of Theorem 1.10
-/
theorem stageHyp_iff (hg : 2 ≤ g) (hκ : ∀ i, 1 ≤ κ i)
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
    (hdich : BackwardMoments.SupportDichotomy g κ A 𝔐 x₀)
    (huniq : BackwardMoments.AffineUnique g κ A x₀ μ)
    (hlen : ∀ x : unitAreaLocus A, ∀ r ∈ Icc (0 : ℝ) 1,
      Real.exp (-1) * 𝔐.sys (x : X) ≤ 𝔐.sys ((SL2.aSL (-r) • x : unitAreaLocus A) : X))
    (I : StratumInputs 𝔐 μ)
    (I7 : Sec7Inputs I.G) (hmb : MultBranchInLoci 𝔐 x₀ I.G)
    (hdeck : I.G.DeckPermutesComponents)
    (J : I.G.RelTransJoint)
    (hLL : Sat6L717.LeafLebesgue I)
    (hSecR : Sat15Com.SecRegAt I.G ν) (hΦb : GeomAtlas.PhiLocBdd I.G)
    (hιb : Sat10Inc.SecIotaBdd I.G) (hιs : Sat11Mix.SecIso I.G)
    (hsp : ∃ b₀ : I.G.Cmp, b₀ ∉ I.G.completeC)
    (FI : FlatInputs I.G) (O : ∀ b, 2 * b ≤ I.G.V.N - 2 → OseledetsInput I b)
    (hRS : L57R.RowSplit I.G)
    (Kc : ℕ → Set (unitAreaLocus A)) (hKc : ∀ n, IsCompact (Kc n))
    (hexh : ∀ K : Set (unitAreaLocus A), IsCompact K → ∃ n, K ⊆ Kc n)
    (hDiag : ∀ Fl, FlagE I FI ν Kc (Γm I) (Γp I) Fl → FlagFlow.DiagCharts I FI Fl Kc (Γm I) (Γp I))
    (GD : GeomData I)
    (SI : RelFlat.StarInputs I.G ((I.G.V.N - 2) / 2 + I.G.V.r))
    (hBadm : MeasurableSet (relPlaneModelFwd I.G ((I.G.V.N - 2) / 2)
      (RelFlat.RelBundle.projW FI ((I.G.V.N - 2) / 2 + I.G.V.r))
      (RelFlat.RelBundle.planeW FI ((I.G.V.N - 2) / 2 + I.G.V.r))
      (RelFlat.RelBundle.projW_smul FI _) (RelFlat.RelBundle.planeW_smul FI _)).Bad)
    (hMET : Ruelle79.METStatement)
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
    {C₁ q₁ : ℝ} (hq₁ : 0 ≤ q₁)
    (hMg : ∀ (h : SL(2, ℝ)), ∀ z ∈ I.G.good, ∀ w : Vrel I.G,
      ‖relArel I.G h z w‖ ≤ C₁ * Real.exp (q₁ * ℓr z) * RelFlat.sz h ^ 3 * ‖w‖)
    (hℓsys : ∀ x, ENNReal.ofReal (Real.exp ((3 / 2) * ℓr x)) ≤ 1 + 𝔐.sysInv (3 / 2) x)
    :
    (DiscInPos I FI I7 GD ν hU Kc ↔ Prop98Pos I FI Kc ν) ∧
    (DiscInNeg I FI I7 GD ν hU Kc ↔ Prop98Neg I FI Kc ν) ∧
    (StageHyp103 hg hκ 𝔐 x₀ μ hμ herg hsupp ν hU hheight hdich huniq I I7 hdeck
        J FI O Kc GD ↔ Prop103 I FI Kc ν) ∧
    (StageHyp111 hg hκ 𝔐 x₀ μ hμ herg hsupp ν hU hheight hdich huniq I I7 hdeck
        J FI O Kc GD SI ↔ Prop111 I FI Kc ν) := by
  have hμp : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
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
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · intro hdiscP
    obtain ⟨Ech, hcov, hgeom⟩ := hgeom_of_terms hg hκ x₀ hμ herg hsupp hdich huniq hlen I FI O hrow
      I7 GD hιs hΦb hιb ν hU hsys hheight hgoodν hSecR Kc hDiag hdeck hmb hsp hdiscP
    intro lab₀ hlab₀ Fl hFl s ℓ hℓ
    -- Proposition 9.8 at every positive stage from `StageRestGB24F`
    -- (`disc_excluded_stage_base` after `StageRestGB24F.toGB24`)
    -- As for the mixed case it is enough to prove the statement for one labelling of `ν`, taken
    -- to label every earlier law too (the builder reads the label at the earlier points)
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
  · -- the proposition gives the hypothesis: the data `Dpos`, no stage set of positive mass
    intro hP
    suffices key : ∀ lab, IsLabelling ν lab → ∀ Fl, ∀ hFl : FlagE I FI ν Kc (Γm I) (Γp I) Fl,
        ∀ s ℓ, ℓ < (I.G.V.N - 2) / 2 → ∀ S : Set (Measure (unitAreaLocus A)),
        S ⊆ {η | (I.ExS s η ∧ I.SecAt (I.gWpos FI Fl (I.Gd57 FI Kc (Γm I) (Γp I) Fl) ℓ η) η) ∧
          I.CaseAt (I.DiscC (((Sat13Disc.DlPos I7 GD FI Fl hFl.1.1 ν lab s ℓ).D η).zetaU η)) η} →
        ¬ Fact (ν (lab ⁻¹' S) ≠ 0) from
      ⟨fun _ _ _ _ _ _ lab hlab _ Fl hFl s ℓ hℓ S _ hSS hF =>
          absurd hF (key lab hlab Fl hFl s ℓ hℓ S hSS)⟩
    intro lab hlab Fl hFl s ℓ hℓ
    -- the case of the canonical data is that of `Dpos`, almost surely
    have hDl := Top38D.posStageData_DposC I7 _ GD FI Fl hFl.1.1 Kc (Γm I) (Γp I) (hDiag Fl hFl)
      (gap_Γ I) hlab.1 rfl (hlab.2.mono fun z hz => hz.1) (hGL lab hlab Fl hFl) (s := s) hℓ
    have hiff := Top38D.ae_map_caseAt_iff_Dpos FI Fl Kc (Γm I) (Γp I) I7 hFl.1.1 (hR57 Fl hFl)
      (gap_Γ I) (hGL lab hlab Fl hFl) hℓ hDl
    intro S hSS hF
    refine absurd (measure_eq_zero_iff_ae_notMem.2 ?_) hF.out
    filter_upwards [hP lab hlab Fl hFl s ℓ hℓ, ae_of_ae_map hlab.1.aemeasurable hiff]
      with z hz hi hzS
    have h1 := (hSS hzS).1
    exact hz h1.1 h1.2 ((hi h1.1.2 h1.2).1.1 (hSS hzS).2)
  · intro hdiscN
    obtain ⟨Echn, hcovn, hgeomn⟩ := hgeomn_of_terms hg hκ x₀ hμ herg hsupp hdich huniq I FI O
      hrow I7 GD hιs hΦb hιb ν hU hheight hgoodν hSecR Kc hDiag hdeck hmb hsp hdiscN
    intro lab₀ hlab₀ Fl hFl k hk1 hkn
    -- Proposition 9.8 at every negative stage from `StageRestGB24F`
    -- (`disc_excluded_negstage_base`), entered only by labels with `S(η) = K`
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
  · intro hP
    suffices key : ∀ lab, IsLabelling ν lab → ∀ Fl, ∀ hFl : FlagE I FI ν Kc (Γm I) (Γp I) Fl,
        ∀ k, 1 ≤ k → k ≤ (I.G.V.N - 2) / 2 → ∀ S : Set (Measure (unitAreaLocus A)),
        S ⊆ {η | ((BackwardMoments.IsExceptional id μ η ∧
          I.SecAt (I.gWneg FI Fl (I.Gd57 FI Kc (Γm I) (Γp I) Fl) k η) η) ∧
          Module.finrank ℝ (I.relStab η) = I.G.V.r) ∧
          I.CaseAt (I.DiscC (((Sat13Disc.DlNeg I7 GD FI Fl hFl.1.1 k).D η).zetaU η)) η} →
        ¬ Fact (ν (lab ⁻¹' S) ≠ 0) from
      ⟨fun _ _ _ _ _ _ lab hlab _ Fl hFl k hk1 hkn S _ hSS hF =>
          absurd hF (key lab hlab Fl hFl k hk1 hkn S hSS)⟩
    intro lab hlab Fl hFl k hk1 hkn
    have hDl := Top38D.negStageData_DnegC I7 GD FI Fl hFl.1.1 Kc (Γm I) (Γp I) (hDiag Fl hFl)
      (gap_Γ I) (hGL lab hlab Fl hFl) hk1 hkn
    have hiff := Top38D.ae_map_caseAt_iff_Dneg FI Fl Kc (Γm I) (Γp I) I7 hFl.1.1 (hR57 Fl hFl)
      (gap_Γ I) (hGL lab hlab Fl hFl) hk1 hkn hDl
    intro S hSS hF
    refine absurd (measure_eq_zero_iff_ae_notMem.2 ?_) hF.out
    filter_upwards [hP lab hlab Fl hFl k hk1 hkn, ae_of_ae_map hlab.1.aemeasurable hiff]
      with z hz hi hzS
    have h1 := (hSS hzS).1
    exact hz h1.1.1 (Submodule.eq_of_le_of_finrank_eq (I.relStab_le_K _)
      (h1.2.trans I.finrank_K.symm)) h1.1.2 ((hi h1.1.2).1 (hSS hzS).2)
  · intro hgeomMix
    obtain ⟨Ech, hcov, hgeomMix⟩ := hgeomMix hSecR hΦb hιb
    intro lab₀ hlab₀ Fl hFl s ℓ hℓ
    -- Proposition 10.3 at every positive stage from `StageMixV25L` (label form of the closing).
    -- The statement concerns `lab z` at `ν`-almost every `z`, so it is enough to prove it for
    -- one labelling of `ν` (`BoxFlow.ae_eq_of_isLabelling`); we take one that also labels every
    -- earlier law (`MixedLeaf.exists_isLabelling_earlier`; Definition 2.4, tex 992–994: the
    -- label is a function of the point, and the builder reads it at the earlier points)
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
        hgoodν hFl.1 (Sat10Mix.lenIdx_le I hℓ) (Sat15Mix.two_iM_le I hℓ)) hιs Ech hcov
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
  · intro hP _ _ _
    refine ⟨fun _ => Set.univ, by rw [Set.iUnion_const, Set.compl_univ, measure_empty], ?_⟩
    intro hνM' hνC lab hlab hlabE Fl hFl _ s ℓ hℓ
    intro Pc _ hPc _ _ _
    have hiff := Top38D.ae_map_caseAt_iff_Dpos FI Fl Kc (Γm I) (Γp I) I7 hFl.1.1 (hR57 Fl hFl)
      (gap_Γ I) (hGL lab hlab Fl hFl) hℓ (Sat10Mix.posStageData_zero FI Fl Kc (Γm I) (Γp I) hlab.1
        hPc)
    refine ⟨fun _ => 0, measurable_const, ?_⟩
    intro S hSm hSS _ _ _ _ _ hF
    refine absurd (measure_eq_zero_iff_ae_notMem.2 ?_) hF.out
    filter_upwards [hP lab hlab Fl hFl s ℓ hℓ, ae_of_ae_map hlab.1.aemeasurable hiff] with z hz hi
      hzS
    exact hz (hSS hzS).1.1 (hSS hzS).1.2 ((hi (hSS hzS).1.1.2 (hSS hzS).1.2).2.1 (hSS hzS).2)
  · intro hgeomRel
    obtain ⟨Ech, hcov, hgeomRel⟩ := hgeomRel hSecR hΦb hιb
    intro lab₀ hlab₀ Fl hFl
    -- Proposition 11.1 from `Rel24.StageRelIn24` (`Rel24.rel_excluded_of_stageRelIn24`)
    -- As for the mixed case it is enough to prove the statement for one labelling of `ν`, taken
    -- to label every earlier law too (the plaque atlas reads the label at the earlier points)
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
      ((I.G.V.N - 2) / 2) I.Λ hΛn Ech hcov
      (fun s => hnmRel lab hlab Fl hFl s) ?_
    · exact h.mono fun z hz h1 h2 => hz ⟨h1, h2⟩
    intro s S hSm hSsub hF e he
    intro γ hγ
    obtain ⟨B', q, hBq⟩ := hgeomRel HL HA HU hνM' hcomplν lab hlab hlabE Fl hFl
      (HS Fl hFl.1) s S hSm hSsub hF e he γ hγ
    refine ⟨B', q, fun bud hbud => ?_⟩
    obtain ⟨εb₀, hεp, hεb₀, hCrD⟩ := hBq bud hbud
    obtain ⟨Cr, hCr⟩ := Sat13Rel.exists_regCpt hg hκ 𝔐 x₀ hμ herg hdich huniq ν hνM hνM' hU hheight
      hSecR.secReg lab S (ENNReal.div_pos (tsub_pos_of_lt hεb₀).ne' (by norm_num : (6 : ℝ≥0∞) ≠
          ⊤)).ne'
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
        Kc GD hΦb Ech SI HL HA HU hνM' hcomplν lab hlab hlabE Fl hFl (HS Fl hFl.1) s S hSm hSsub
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
  · intro hP _ _ _
    refine ⟨fun _ => Set.univ, by rw [Set.iUnion_const, Set.compl_univ, measure_empty], ?_⟩
    intro _ _ _ hνM' hνC lab hlab _ Fl hFl _ s S hSm hSS hF
    exact absurd (measure_eq_zero_iff_ae_notMem.2 ((hP lab hlab Fl hFl).mono
      fun z hz hzS => (hSS hzS).2 (hz (hSS hzS).1.1.1 (hSS hzS).1.1.2))) hF.out

end Cert

end Thm18
end RationalBilliards
