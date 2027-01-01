/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec08_Matching.ReadingAlmostSure
import RationalBilliards.Sec10_Mixed.StageCoordinateData
import RationalBilliards.Sec10_Mixed.RowBoundsMass
import RationalBilliards.Sec10_Mixed.EnlargedCubeMargin
import RationalBilliards.Sec10_Mixed.StageOverAtlas
import RationalBilliards.Sec10_Mixed.RetainedSourcesOfStage
import RationalBilliards.Sec10_Mixed.OrderOfChoices
import RationalBilliards.Sec10_Mixed.TruncationMass
import RationalBilliards.Sec10_Mixed.ListFromNearness
import RationalBilliards.Sec10_Mixed.PatchesOrderOfChoices
import RationalBilliards.Sec08_Matching.ChartsWithNorm

/-!
# The mixed stages of Theorem 1.10 from the terminal comparison

`hgeomMix_of_steps`: the mixed stages of Proposition 10.3 exist for all large block lengths (tex
4084–4490) when the terminal points of the failing pairs are near (`MixSteps`, tex 4339–4344) and
the coordinates of the relative kernel are isometric (`RelIso`, tex 4103–4110). Both are proved in
`Sec10_Mixed/Stages.lean` and `MarkedCover/NormalizedCoordinates.lean`.
-/

open MeasureTheory Filter Topology Set Matrix
open scoped ENNReal NNReal MatrixGroups BoundedContinuousFunction

namespace RationalBilliards
namespace Sat17Mix

open Thm18 Dynamics Moduli Centered LabelMeas Units2 SectionToBox StratumDisc2 DiscreteAssembly
open StratumCharts PlaqueLabel StratumInputs Top10 StratumRel RelDirections StageRelV6 StageRelV7
open Module

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {𝔐 : SurfaceModel g κ A} {μ : Measure (unitAreaLocus A)}

/-- **the coordinates of the relative kernel are isometric** (D/G; tex 4103–4110, 4155: `Q = K ⊖ S`
and `Q' = Q ⊖ ℝ z₀` are orthogonal complements in one Euclidean metric of `V`).  The correction of
Lemma 8.5 takes the complement of `S` in the coordinates `V.adapt`, the row test of Lemma 10.2 in
those of `V`; they are one complement only if `V.adapt` is an isometry on `K` -/
def RelIso (V : VModel) : Prop :=
  ∀ v ∈ V.K, ∀ w ∈ V.K, Sat10Len.relP V v ⬝ᵥ Sat10Len.relP V w = v ⬝ᵥ w

/-- the rows of a compact set of marked points are bounded, and so is the pairing with the second
row -/
lemma exists_rows_bd (G : Cover (g := g) (κ := κ) μ) {L : Set G.Mt} (hL : IsCompact L) :
    ∃ M B : ℝ, 0 ≤ B ∧ ∀ q ∈ L, eucl (G.dev q).1 ≤ M ∧
      ∀ v, |G.V.Ωf v (G.dev q).2| ≤ B * eucl v := by
  obtain ⟨B, hB, hΩ⟩ : ∃ B : ℝ, 1 ≤ B ∧ ∀ u v : Fin G.V.dV → ℝ, |G.V.Ωf u v| ≤ B * ‖u‖ * ‖v‖ :=
    Sat11Com.exists_Ω_bound G.V
  obtain ⟨M, hM⟩ := hL.exists_bound_of_continuousOn (f := fun q => eucl (G.dev q).1)
    ((Pencils115.continuous_eucl.comp (continuous_fst.comp G.dev_cont))).continuousOn
  obtain ⟨N, hN⟩ := hL.exists_bound_of_continuousOn G.dev_cont.continuousOn
  refine ⟨M, B * |N|, by positivity, fun q hq => ⟨(le_abs_self _).trans (hM q hq), fun v => ?_⟩⟩
  have h1 : ‖(G.dev q).2‖ ≤ |N| := ((norm_snd_le _).trans (hN q hq)).trans (le_abs_self _)
  have h2 : ‖v‖ ≤ eucl v := Sat14Com.norm_le_eucl _
  have h3 : 0 ≤ B := by linarith
  calc _ ≤ B * ‖v‖ * ‖(G.dev q).2‖ := hΩ _ _
    _ ≤ B * eucl v * |N| := by
        have := eucl_nonneg v
        gcongr
    _ = _ := by ring

/-- a source of positive density is in the restrictions and a hit -/
lemma mem_of_uOf_pos {Z : Type} [MeasurableSpace Z] {ρ : Measure Z} [IsFiniteMeasure ρ]
    {W : ℕ → Z → ℝ} {Bst : ℝ} {CR : StageChartsV2.ChartsR ρ W Bst} {K : Set (CR.𝒜 × CR.Xs)} {G : Set
        Z} {N j : ℕ} {ω : Z}
    (h : 0 < CR.uOf K G N j ω) : CR.ι j ω ∈ K ∧ ω ∈ G ∧ ω ∈ CR.Hs j := by
  by_contra hn
  have h3 := indicator_of_notMem (M := ℝ) (f := fun _ => 1)
    (show ω ∉ CR.ι j ⁻¹' (K ∩ CR.Rt) ∩ G ∩ CR.Hs j from
      fun hm => hn ⟨hm.1.1.1, hm.1.2, hm.2⟩)
  exact lt_irrefl _ (h.trans_eq h3)

/-- the restrictions of the length test depend on the dimension only -/
lemma liftBd_congr {I : StratumInputs 𝔐 μ} {FI : FlatInputs I.G}
    {Fl : ∀ k, k ≤ I.G.V.N - 2 → Cover.FlatBundle FI 0 → Cover.FlatBundle.bSub FI k} {l : ℕ}
    {hl : l + 2 ≤ I.G.V.N - 2} {K K' : DiscreteAssembly.DiscreteConstants} (hd : K.d = I.G.V.dV)
    (hd' : K'.d = I.G.V.dV) {dw dq dq' : ℕ} {lab : unitAreaLocus A → Measure (unitAreaLocus A)}
    {Dl : Sat10Mix.Lbl I → I.CoordData dw dq} {Dq : ∀ η, CDQ.CoordDataQ (Dl η) dq'} {L : Set I.G.Mt}
    {Ct : Sat15Mix.TermNum} {j : ℕ} {ω : unitAreaLocus A}
    (H : Sat15Mix.LiftBd I FI Fl hl hd lab Dl Dq L Ct j ω) :
    Sat15Mix.LiftBd I FI Fl hl hd' lab Dl Dq L Ct j ω := by
  obtain ⟨d, m1, B1, q1, r1, a1, C1, C2, KJ1, c1, c2, c3, _, _, _, _, _, _, _, _, _⟩ := K
  obtain ⟨d', m1', B1', q1', r1', a1', C1', C2', KJ1', c1', c2', c3', _, _, _, _, _, _, _, _, _⟩ :=
      K'
  simp only at hd hd'
  subst hd hd'
  obtain ⟨h0, hj, hc⟩ := H
  exact ⟨h0, hj, ⟨hc.good, hc.perp, hc.low, hc.up⟩⟩

/-- the constants with the dimension of the stage only -/
@[reducible] noncomputable def omK0 (I : StratumInputs 𝔐 μ) : MixedAssembly.MixedConstants :=
  ⟨I.G.V.dV, 0, 0, 0, 1 / 4, 0, 0, 1, 1, 0, 1, 0, le_rfl, by norm_num, by norm_num, le_rfl, le_rfl,
    one_pos, le_rfl, le_rfl, one_pos⟩

/-- **The terminal comparison at the rows of the constructed patches** (tex 4339–4344): for the
canonical stage data, every set of constants and every retained set of the clause `hgeomMix`,
`StageMixPre.NearSteps` holds at every stage whose patches are those of Lemma 8.5 (`PatchMade`),
whose retention `Bad` contains the complement of the compact terminal graph (`BadOn`), and whose
retained sources have the end lifts and the terminal angle of the paper (`LiftBd`, `AngOk`).  **The
one step of the paper that `hgeomMix_of_steps` assumes**: a theorem, `Sat18Mix.mixSteps_top`. -/
def MixSteps [𝔐.CoverFacts] (hμ : IsAffineInvariantMeasure (abelianPeriodDim g m) A μ)
    (herg : ErgodicSMul SL(2, ℝ) (unitAreaLocus A) μ)
    (I : StratumInputs 𝔐 μ) (FI : FlatInputs I.G) (I7 : Sec7Inputs I.G) (GD : GeomData I)
    (hdeck : I.G.DeckPermutesComponents) (J : I.G.RelTransJoint)
    (ν : Measure (unitAreaLocus A)) [IsProbabilityMeasure ν]
    (hU : ∀ s : ℝ, ν.map (fun y => SL2.uSL s • y) = ν) (Kc : ℕ → Set (unitAreaLocus A)) : Prop :=
      RelIso I.G.V → ∀ (hνM' : ν (μ.support)ᶜ = 0)
      (hνC : ∀ᵐ x ∂ν, ∀ q : I.G.Mt, I.G.pr q = x → I.G.comp q ∈ I.G.completeC),
      ∀ lab (hlab : IsLabelling ν lab)
        (hlabE : ∀ j : ℕ, IsLabelling (ν.map fun y => SL2.aSL (-(j : ℝ)) • y) lab) Fl,
        ∀ hFl : FlagE I FI ν Kc (Γm I) (Γp I) Fl,
        FlagFlow.DiagCharts I FI Fl Kc (Γm I) (Γp I) → ∀ s,
      ∀ ℓ (hℓ : ℓ < (I.G.V.N - 2) / 2),
      ∀ Pc : CaseParam.PCoord I (Sat10Mix.Lbl I) (s + ℓ) (I.G.V.r - s),
        Pc = Sat14.DlMix I7 GD FI Fl hFl.1.1 ν lab s ℓ →
        Top38D.PosStageData FI Fl Kc (Γm I) (Γp I) (Sat8Rel.mixEarlier ν) lab s ℓ Pc.D →
        (∀ᵐ η ∂((Sat8Rel.mixEarlier ν).map lab), Module.finrank ℝ (I.relStab η) = s →
          Sat12Mix.OrthQ I η (Pc.D η)) →
        (∀ᵐ η ∂((Sat8Rel.mixEarlier ν).map lab), Module.finrank ℝ (I.relStab η) = s →
          Sat13Com.OrthE I η (Pc.D η)) →
        (∀ η p, eucl ((Pc.D η).e p) ≤ 2) →
      ∀ (Bq : Sat10Mix.Lbl I → Matrix (Fin (I.G.V.r - s)) (Fin (I.G.V.r - s - 1)) ℝ)
        (hBq : Measurable Bq),
      ∀ (S : Set (Measure (unitAreaLocus A))) (hSm : MeasurableSet S),
      ∀ hSsub : S ⊆ {η | (I.ExS s η ∧
          I.SecAt (I.gWpos FI Fl (I.Gd57 FI Kc (Γm I) (Γp I) Fl) ℓ η) η) ∧
        I.CaseAt (I.MixC ((Pc.D η).zetaU η)) η},
      Sat10Mix.SecVolE I7 GD FI Fl Kc (Γm I) (Γp I) ν lab Pc Bq S →
      ∀ (Gd : Set (unitAreaLocus A)) (hGdm : MeasurableSet Gd)
        (hGd1 : ∀ᵐ ω ∂ν, lab ω ∈ S → ω ∈ Gd) (hGd2 : ∀ ω ∈ Gd, ∀ j : ℕ, ω ∈ Sat16Mix.srcV I
          FI Fl lab (Sat8Rel.stgPlane I7 GD FI Fl ν lab s ℓ) Pc.D
          (Sat10Mix.DmL Pc.D (Sat10Mix.lineJ Pc I7 GD) (Sat10Mix.measurable_lineJ Pc I7 GD) Bq)
          (¬ ℓ ≠ 0) (ℓ + 1) j),
      ∀ (_ : Fact (ν (lab ⁻¹' S) ≠ 0)),
      ∀ D : GeomAtlas.AtlasData I.G lab (Sat8Rel.stgPlane I7 GD FI Fl ν lab s ℓ) (1 + s + ℓ),
        (∃ (b₀ : I.G.Cmp) (hb₀ : b₀ ∉ I.G.completeC) (L : ℝ) (hL : 0 < L),
          D = Sat8Rel.stageAtlas I7 GD FI ν s ℓ hFl.1.1 hlab.1
            (Sat8Rel.stage_dim_le I (Fact.out (p := ν (lab ⁻¹' S) ≠ 0))
              (fun _ hη => (hSsub hη).1.1.2) hℓ.le) b₀ hb₀ L hL) →
        ∀ hEF : (∀ (L : ℝ) (hL0 : 0 < L), ∀ᵐ ζ ∂ν, lab ζ ∈ S → ∀ j : ℕ,
          Sat10Inc.EnlFacts (Sat10Inc.enlMix D Pc.D
            (Sat10Mix.DmL Pc.D (Sat10Mix.lineJ Pc I7 GD) (Sat10Mix.measurable_lineJ Pc I7 GD) Bq)
            (Sat10Inc.measurable_eMix GD hlab.1 Pc _ (Sat10Mix.measurable_lineJ Pc I7 GD)) hL0)
            (Sat10Inc.bwd j (lab ζ))),
        ∀ (εg : ℝ≥0∞) (Gr : Sat10Rel.StageGraph (I.relModelInOf I7 hdeck hμ herg J) ν lab S εg)
        (E : Set (unitAreaLocus A)) (K : MixedAssembly.MixedConstants) (γ bud : ℝ) (h : ℕ)
        (εb : ℝ≥0∞) (εI CrB Cm : ℝ) (hp1 : 1 + s + ℓ + 1 ≤ I.G.V.dV - 1), 0 < γ →
          ∀ T : MixRel22.StageMixPre I (I.relModelInOf I7 hdeck hμ herg J)
            GD FI Fl (Sat10Mix.lenIdx_le I hℓ) D (fun _ => ⊤) ν hνM' hνC
            (labelData_of_isLabelling ν hU lab hlab) S hSm
            E K (MixedCase.mixedIncRate s I.Λ ℓ) (I.Λ ℓ) (MixedAssembly.mixJacRate I.Λ ℓ)
            γ bud h Pc (Sat10Mix.lineJ Pc I7 GD) (Sat10Mix.measurable_lineJ Pc I7 GD) Bq hBq
            (ℓ ≠ 0) εb εI (Real.exp CrB) (I.Λ ℓ) Cm I7 (by omega) Gd
            ⟨hGdm, hGd1, fun ω h j => (hGd2 ω h j).1, Sat10Inc.label_at_visit hlab hlabE,
              hEF⟩ Gr,
          T.Z.qn = I.qnPin FI Fl (Sat10Mix.lenIdx_le I hℓ) →
          MixRel22.BadOn (Sat10Inc.atl D fun _ => ⊤) Gr T.Bad →
          PatchMade hp1 FI Fl (Sat10Mix.lenIdx_le I hℓ) ℓ T.Qp →
          ∀ {L : Set I.G.Mt} (hLc : IsCompact L) (Ct : Sat15Mix.TermNum),
            (∀ j, T.jl₀ ≤ j → ∀ ω, StageChartsV2.PlaqueAtlasT.earlyPt (Sat10Inc.atl D fun _ => ⊤) j
                ω ∈
                StageChartsV2.PlaqueAtlasT.hitReg (Sat10Inc.atl D fun _ => ⊤) j →
              StageChartsV2.PlaqueAtlasT.earlyPt (Sat10Inc.atl D fun _ => ⊤) j ω ∈
                (StageChartsV2.stageCR (Sat10Inc.atl D fun _ => ⊤) ν hνM' hνC lab S
                  (T.Z.toV2 T.Bst)).Rt →
              StageChartsV2.PlaqueAtlasT.earlyPt (Sat10Inc.atl D fun _ => ⊤) j ω ∉ T.Bad →
                Sat15Mix.LiftBd I FI Fl (Sat10Mix.lenIdx_le I hℓ) T.hd lab Pc.D
                  (Sat10Mix.DmL Pc.D (Sat10Mix.lineJ Pc I7 GD) (Sat10Mix.measurable_lineJ Pc I7 GD)
                      Bq)
                  L Ct j ω) →
            T.AngOk → T.NearSteps hLc

set_option maxHeartbeats 6400000 in
/-- **The clause `hgeomMix` of Theorem 1.10 from the terminal comparison at the rows** (tex
4084–4486). Hypotheses: the setting of Theorem 1.10, `RelIso` (a normalization of the model,
`MarkedCover/KernelIsometric.lean`), and the terminal comparison at the rows of the constructed
patches
(`MixSteps`, tex 4339–4344); every other choice, record and step of the clause is constructed or
proved -/
theorem hgeomMix_of_steps [𝔐.CoverFacts] (hg : 2 ≤ g) (hκ : ∀ i, 1 ≤ κ i) (x₀ : unitAreaLocus A)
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
    (hΦb : GeomAtlas.PhiLocBdd I.G) (hιb : Sat10Inc.SecIotaBdd I.G) (hsh : Sat9Box.ShearBound 𝔐 I.G)
    (hsp : ∃ b₀ : I.G.Cmp, b₀ ∉ I.G.completeC)
    (ν : Measure (unitAreaLocus A)) [IsProbabilityMeasure ν]
    (hνM : ν (closure (MulAction.orbit SL(2, ℝ) x₀))ᶜ = 0)
    (hU : ∀ s : ℝ, ν.map (fun y => SL2.uSL s • y) = ν)
    (hsys : ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ j : ℕ,
      ∫⁻ y, 𝔐.sysInv (3 / 2) y ∂(ν.map fun y => SL2.aSL (-(j : ℝ)) • y) ≤ C)
    (hheight : ∀ N ∈ 𝔐.excludedLoci x₀, ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ j : ℕ,
      ∫⁻ y, 𝔐.height hg hκ N y ∂(ν.map fun y => SL2.aSL (-(j : ℝ)) • y) ≤ C)
    (hgood : ∀ᵐ x ∂ν, x ∈ I.G.good) (hSecR : Sat15Com.SecRegAt I.G ν)
    (Kc : ℕ → Set (unitAreaLocus A))
    (hdeck : I.G.DeckPermutesComponents) (J : I.G.RelTransJoint) (hmb : MultBranchInLoci 𝔐 x₀ I.G)
    (hiso : RelIso I.G.V)
    -- the steps at the rows of the constructed patches (tex 4189–4404)
    (Hst : MixSteps hμ herg I FI I7 GD hdeck J ν hU Kc) :
      ∃ Ech : ℕ → Set (unitAreaLocus A), ν (⋃ k, Ech k)ᶜ = 0 ∧
      ∀ (hνM' : ν (μ.support)ᶜ = 0)
      (hνC : ∀ᵐ x ∂ν, ∀ q : I.G.Mt, I.G.pr q = x → I.G.comp q ∈ I.G.completeC),
      ∀ lab (hlab : IsLabelling ν lab)
        (hlabE : ∀ j : ℕ, IsLabelling (ν.map fun y => SL2.aSL (-(j : ℝ)) • y) lab) Fl,
        ∀ hFl : FlagE I FI ν Kc (Γm I) (Γp I) Fl,
        FlagFlow.DiagCharts I FI Fl Kc (Γm I) (Γp I) → ∀ s,
      ∀ ℓ (hℓ : ℓ < (I.G.V.N - 2) / 2),
      ∀ Pc : CaseParam.PCoord I (Sat10Mix.Lbl I) (s + ℓ) (I.G.V.r - s),
        Pc = Sat14.DlMix I7 GD FI Fl hFl.1.1 ν lab s ℓ →
        Top38D.PosStageData FI Fl Kc (Γm I) (Γp I) (Sat8Rel.mixEarlier ν) lab s ℓ Pc.D →
        (∀ᵐ η ∂((Sat8Rel.mixEarlier ν).map lab), Module.finrank ℝ (I.relStab η) = s →
          Sat12Mix.OrthQ I η (Pc.D η)) →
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
      ∀ (Gd : Set (unitAreaLocus A)) (hGdm : MeasurableSet Gd)
        (hGd1 : ∀ᵐ ω ∂ν, lab ω ∈ S → ω ∈ Gd) (hGd2 : ∀ ω ∈ Gd, ∀ j : ℕ, ω ∈ Sat16Mix.srcV I
          FI Fl lab (Sat8Rel.stgPlane I7 GD FI Fl ν lab s ℓ) Pc.D
          (Sat10Mix.DmL Pc.D (Sat10Mix.lineJ Pc I7 GD) (Sat10Mix.measurable_lineJ Pc I7 GD) Bq)
          (¬ ℓ ≠ 0) (ℓ + 1) j),
      ∀ (_ : Fact (ν (lab ⁻¹' S) ≠ 0)) (k : ℕ), stageMeas ν lab S (Ech k) ≠ 0 →
      ∀ γ > 0, ∃ (B : ℝ) (q : ℕ), ∀ bud > 0, ∃ η₀ : ℝ≥0∞, 0 < η₀ ∧ ∀ Cq : ℝ,
        (∀ j, stageMeas ν lab S {ω | Cq < I.qnPin FI Fl (I.rkP_succ_le hℓ) j ω} ≤ η₀) →
        ∃ D : GeomAtlas.AtlasData I.G lab (Sat8Rel.stgPlane I7 GD FI Fl ν lab s ℓ) (1 + s + ℓ),
        (∃ (b₀ : I.G.Cmp) (hb₀ : b₀ ∉ I.G.completeC) (L : ℝ) (hL : 0 < L),
          D = Sat8Rel.stageAtlas I7 GD FI ν s ℓ hFl.1.1 hlab.1
            (Sat8Rel.stage_dim_le I (Fact.out (p := ν (lab ⁻¹' S) ≠ 0))
              (fun _ hη => (hSsub hη).1.1.2) hℓ.le) b₀ hb₀ L hL) ∧
        ∀ hEF : (∀ (L : ℝ) (hL0 : 0 < L), ∀ᵐ ζ ∂ν, lab ζ ∈ S → ∀ j : ℕ,
          Sat10Inc.EnlFacts (Sat10Inc.enlMix D Pc.D
            (Sat10Mix.DmL Pc.D (Sat10Mix.lineJ Pc I7 GD) (Sat10Mix.measurable_lineJ Pc I7 GD) Bq)
            (Sat10Inc.measurable_eMix GD hlab.1 Pc _ (Sat10Mix.measurable_lineJ Pc I7 GD)) hL0)
            (Sat10Inc.bwd j (lab ζ))),
        ∃ ε₀ εg : ℝ≥0∞, ε₀ ≠ 0 ∧ εg ≠ 0 ∧
        ∀ (Gr : Sat10Rel.StageGraph (I.relModelInOf I7 hdeck hμ herg J) ν lab S εg)
          (Kr₀ : Set ((ℕ × (Sat10Inc.atl D fun _ => ⊤).𝒜) ×
            (Fin (1 + s + ℓ) → ℝ))), MeasurableSet Kr₀ →
          Sat11Com.RetReg (Sat10Inc.atl D fun _ => ⊤) Kr₀ →
          (∀ᶠ N : ℕ in atTop, ∑ j ∈ Finset.Icc 1 N, (stageMeas ν lab S).map
            (StageChartsV2.PlaqueAtlasT.earlyPt (Sat10Inc.atl D fun _ => ⊤) j) Kr₀ᶜ ≤ N * ε₀) →
        ∀ (c a R δ : ℝ) (pidx : GeomAtlas.Code I.G → ℕ), 0 < a → 0 ≤ R → 0 < δ →
          Measurable pidx → (Set.range pidx).Finite →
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
            ⟨hGdm, hGd1, fun ω h j => (hGd2 ω h j).1, Sat10Inc.label_at_visit hlab hlabE,
              hEF⟩ Gr,
            T.Z.qn = I.qnPin FI Fl (I.rkP_succ_le hℓ) ∧ T.Z.Cq = Cq ∧ T.Z.ηq = η₀ ∧
              T.Kr ⊆ Kr₀ ∧ T.Gs ⊆ Gd ∧
              Sat12Mix.CellTie T.cell pidx δ := by
  classical
  have hprob : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
  refine ⟨fun _ => univ, by rw [iUnion_const, compl_univ, measure_empty], ?_⟩
  intro hνM' hνC lab hlab hlabE Fl hFl hRd s ℓ hℓ Pc hPcE hPc hOr hOe hEb
  refine ⟨fun _ => 0, measurable_const, ?_⟩
  intro S hSm hSsub hvol Gd hGdm hGd1 hGd2 hF k _ γ hγ
  set Bq : Sat10Mix.Lbl I → Matrix (Fin (I.G.V.r - s)) (Fin (I.G.V.r - s - 1)) ℝ := fun _ => 0
    with hBqd
  have hL := labelData_of_isLabelling ν hU lab hlab
  have hSs : ∀ η ∈ S, Module.finrank ℝ (I.relStab η) = s := fun η hη => (hSsub hη).1.1.2
  have hst := hvol.mono fun ζ h hζ j => (h hζ j).1
  have hRν := Sat10Mix.ae_ae_mixEarlier hU hlabE hFl.2.2
  have hcν := Sat10Mix.ae_ae_mixEarlier hU hlabE (Sat8Rel.ae_complete_earlier ν hνC)
  have hlb := Sat10Top.rsys_lb hg hκ 𝔐 hμ herg
  have h0 : ν (lab ⁻¹' S) ≠ 0 := hF.out
  set hl := Sat10Mix.lenIdx_le I hℓ with hldef
  set l := Sat10Mix.lenIdx I ℓ with hld
  have hk1 : ℓ + 1 = I.G.V.N - 2 - (l + 1) := (Sat16Mix.iM_lenIdx I hℓ).symm
  have hk2 : ℓ = I.G.V.N - 2 - (l + 1 + 1) := by omega
  -- the dimensions
  obtain ⟨na, hna⟩ : ∃ na, 1 + s + ℓ + 1 + 1 + (I.G.V.r - s - 1) + na = I.G.V.dV := by
    obtain ⟨ω, hω1, hω2⟩ : ∃ ω, lab ω ∈ S ∧ ω ∈ Gd := by
      by_contra hn
      push Not at hn
      refine h0 (measure_mono_null (fun ω hω => ?_) (ae_iff.1 hGd1))
      exact fun h => hn ω hω (h hω)
    have h1 := (hGd2 ω hω2 0).1.2.2.2.1.finrank_dbAt
    have h2 := (Sat13Mix.dbAt lab Pc.D (Sat10Mix.DmL Pc.D (Sat10Mix.lineJ Pc I7 GD)
      (Sat10Mix.measurable_lineJ Pc I7 GD) Bq) (Sat10Inc.secAtJ I.G 0 ω)).finrank_le
    rw [h1, Module.finrank_fin_fun] at h2
    exact ⟨I.G.V.dV - (1 + s + ℓ + 1 + 1 + (I.G.V.r - s - 1)), by omega⟩
  have hp1 : 1 + s + ℓ + 1 ≤ I.G.V.dV - 1 := by omega
  refine ⟨4 * ((I.G.V.dV * I.G.V.dV + I.G.V.dV * I.G.V.dV : ℕ) : ℝ) + 2 * I.G.V.dV, 1,
    fun bud hbud => ?_⟩
  -- the shares
  obtain ⟨e, he0, het, hesum⟩ : ∃ e : ℝ≥0∞, e ≠ 0 ∧ e ≠ ⊤ ∧ 20 * e < ENNReal.ofReal bud := by
    refine ⟨ENNReal.ofReal (bud / 40), (ENNReal.ofReal_pos.2 (by positivity)).ne',
      ENNReal.ofReal_ne_top, ?_⟩
    rw [show (20 : ℝ≥0∞) = ENNReal.ofReal 20 by norm_num, ← ENNReal.ofReal_mul (by norm_num)]
    exact (ENNReal.ofReal_lt_ofReal_iff hbud).2 (by linarith)
  refine ⟨e, pos_iff_ne_zero.2 he0, fun Cq hCq => ?_⟩
  obtain ⟨b₀, hb₀⟩ := hsp
  set D := Sat8Rel.stageAtlas I7 GD FI ν s ℓ hFl.1.1 hlab.1
    (Sat8Rel.stage_dim_le I (Fact.out (p := ν (lab ⁻¹' S) ≠ 0)) (fun _ hη => (hSsub hη).1.1.2)
        hℓ.le)
      b₀ hb₀ 1 one_pos with hDd
  refine ⟨D, ⟨b₀, hb₀, 1, one_pos, rfl⟩, fun hEF => ?_⟩
  -- the compact bounds and the truncations (tex 4137–4150)
  have LT := Sat8Rel.liftTail_stratum hg hκ x₀ hμ herg hsupp hdich huniq hlen I FI O ν hU hsys
    hheight hgood Fl hFl.2.1 (ℓ + 1) hℓ
  obtain ⟨Lo, Cl, Lt, M, Mt, κt, hLo, hCl, hLt, hLtf, hM0, hMt0, hκt, hmass⟩ :=
    exists_srcOk_mass (l := l) (hl := hl) I7 GD FI Fl Kc (Γm I) (Γp I) (Pc := Pc) (Bq := Bq)
      hg hκ x₀ hμ herg hsupp hdich huniq O ν hgood hU hheight hSecR hFl.1.1 hFl.1 LT hdeck hRd
      (gap_Γ I) hℓ hk2 hlab hL hlabE hPc hOr hOe hSm hSs hst hRν hcν hνC he0
  obtain ⟨Cc, hCc⟩ := Sat13Rel.exists_regCpt hg hκ 𝔐 x₀ hμ herg hdich huniq ν hνM hνM' hU hheight
    hSecR.secReg lab S he0
  obtain ⟨hC₀, hC₀f, hCcl⟩ := Sat16Com.cover_of_regCpt hCc
  obtain ⟨δy, cy, Cy, hY⟩ := Sat14Disc.exists_yperp_tail I hg hκ x₀ hμ herg hsupp hdich huniq hlen
    hmb FI O ν hνM hU hsys hheight
  obtain ⟨δy', hδy1, hY'⟩ := hY.exists_le_one
  -- the end lifts and the terminal truncations of the length test (tex 1810–1812, 4140–4142)
  have hPc0 : Top38D.PosStageData FI Fl Kc (Γm I) (Γp I) ν lab s ℓ Pc.D :=
    Sat10Mix.posStageData_zero FI Fl Kc (Γm I) (Γp I) hlab.1 hPc
  have hFT := Sat13Mix.ae_flagT (I := I) (FI := FI) (Fl := Fl) hg hκ x₀ ν hgood hU hheight hFl.1 hl
  obtain ⟨LL, Ct₁, hLL, hLLm⟩ := Sat15Mix.exists_liftBd_mass hg hκ x₀ I FI GD Fl Kc (Γm I) (Γp I) hl
      hk2
    hℓ hFl.1.1 (K := (omK0 I).dc) rfl ν hgood hheight hlab hL Pc hPc0 (Sat10Mix.lineJ Pc I7 GD)
    (Sat10Mix.measurable_lineJ Pc I7 GD) Bq hSm hSs hFT hνC
    (pos_iff_ne_zero.2 (mul_ne_zero h0 he0))
  set C₁ := Sat16Mix.lowC I Lo Cl with hC₁
  have hC₁0 : 0 ≤ C₁ := Sat16Mix.lowC_nonneg I Lo Cl
  -- the patches (tex 2943–2957, 3204–3260, 4247–4288)
  have hp : 1 + s + ℓ = s + ℓ + 1 := by omega
  obtain ⟨Lq, hLq, δ₀, hδ₀, hPat⟩ := exists_mixPatchO hg hκ x₀ hμ herg hsupp hdich huniq hlen I FI O
    hrow ν hU hsys hheight hgood hY' hδy1 hRd (gap_Γ I) hFl (ℓ := ℓ) (r := l + 1) (by omega)
    (by omega) hl I7 hιb hιs hlb hsh D (fun _ => ⊤) GD Pc (Sat10Mix.measurable_lineJ Pc I7 GD) Bq hp
    hp1 hC₀ hC₀f
  obtain ⟨δm, hδm, hδmle, hδme⟩ : ∃ δm > 0, δm ≤ δ₀ ∧
      ENNReal.ofReal (2 * (1 + s + ℓ + 1 : ℕ) * δm) ≤ e := by
    refine ⟨min δ₀ (e.toReal / (2 * (1 + s + ℓ + 1 : ℕ))), lt_min hδ₀ (div_pos
      (ENNReal.toReal_pos he0 het) (by positivity)), min_le_left _ _, ?_⟩
    rw [ENNReal.ofReal_le_iff_le_toReal het]
    calc _ ≤ 2 * ((1 + s + ℓ + 1 : ℕ) : ℝ) * (e.toReal / (2 * (1 + s + ℓ + 1 : ℕ))) := by
          gcongr; exact min_le_right _ _
      _ = e.toReal := by field_simp
  have hcRI := Sat15Com.cRI_nonneg I.G.V
  have hcRP := Sat15Com.cRP_nonneg I.G.V
  have hhat : 0 ≤ hatC I C₁ M Mt := by
    have h1 := pinX_nonneg (I := I) hC₁0
    have h2 := Sat16Mix.pairB_nonneg I
    have h3 := Sat13Disc.cIn_nonneg I.G.V
    unfold hatC; positivity
  have hsplC : 0 ≤ Sat16Mix.splC I C₁ := zero_le_one.trans (Sat16Mix.one_le_splC _)
  obtain ⟨BadP, jP, hBadP, Kp, CT, cs, hcs, hQ⟩ := hPat δm hδm hδmle hLt hLtf (Cq := max Cq 0)
    (c₀ := Sat15Com.cRI I.G.V * Sat15Com.cRP I.G.V * (1 + 2 * κt)) (Cα := hatC I C₁ M Mt)
    (Cs := Sat16Mix.splC I C₁) (le_max_right _ _) (by positivity) hhat hsplC
    (mul_ne_zero h0 he0)
  -- the share of the retention: after `Kp, C_T` (tex 3686)
  set Cd : ℝ≥0∞ := 1 + Kp * ((((1 : ℕ) : ℝ≥0∞) * (CT : ℝ≥0∞) ^ (1 + s + ℓ + 1)) *
    ((2 * ⌈(2 + Real.log 2 : ℝ)⌉₊ + 1 : ℕ) : ℝ≥0∞)) with hCdd
  have hCd0 : Cd ≠ 0 := by rw [hCdd]; exact (lt_of_lt_of_le one_pos le_self_add).ne'
  have hCdt : Cd ≠ ⊤ := by
    rw [hCdd]
    exact ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top, ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
      (ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
        (ENNReal.pow_ne_top ENNReal.coe_ne_top)) (ENNReal.natCast_ne_top _))⟩
  set εR := e / Cd with hεRd
  have hεR0 : εR ≠ 0 := (ENNReal.div_pos he0 hCdt).ne'
  have hεRe : εR ≤ e := by
    rw [hεRd]
    exact ENNReal.div_le_of_le_mul (by
      calc e = e * 1 := (mul_one e).symm
        _ ≤ e * Cd := by gcongr; rw [hCdd]; exact le_self_add)
  have hεR2 : εR / 2 ≠ 0 := (ENNReal.half_pos hεR0).ne'
  refine ⟨εR / 2, εR / 2, hεR2, hεR2, ?_⟩
  intro Gr Kr₀ hKrm hKrR hKrl cG aG RG δG pidx haG hRG hδG hpm hpf
  have hpp : DiscreteBuilder.PlaqueProper (Sat10Inc.atl D fun _ => ⊤) := D.plaqueProper hΦb
      GD.sec_bdd fun _ => ⊤
  -- the coarse index of the clause (tex 4168, 4174–4175)
  obtain ⟨px₀, N₀, hpx₀, hN₀, htie⟩ := Sat12Mix.exists_px (p := 1 + s + ℓ) pidx hpm hpf hδG
  obtain ⟨Rb, hRb0, hRb⟩ := Sat12Disc.exists_rowBd hKrR
  -- the retained sources (tex 4137–4142, 4411–4414)
  obtain ⟨Cs₀, Gs, Cp₀, δf, hCs₀, hGsC, hGsG, hGsm, hδf, hpin, hfar, hGsl⟩ :=
    exists_srcSet (l := l) I7 GD FI Fl Kc (Γm I) (Γp I) hg hκ x₀ ν hgood hU hheight hSecR hFl.1.1
      hFl.1 hl hℓ hk2 hlab hL Pc hPc Bq hSm hSs hνC hGdm hGd1
      (top := ¬ ℓ ≠ 0) (Wst := Sat8Rel.stgPlane I7 GD FI Fl ν lab s ℓ)
      (fun ω hω => by
        have h1 := (hGd2 ω hω 0).1.2.2.2.1
        have e : Sat10Inc.secAtJ I.G 0 ω = I.G.sec ω := by
          simp [Sat10Inc.secAtJ, SL2.aSL_zero]
        rwa [e] at h1) he0
  -- the retention of the two ends (tex 2321, 4291–4293)
  set TΓ : Set (unitAreaLocus A) := (toMeasurable (stageMeas ν lab S)
    {ω | ¬ (Sat10Rel.labPM lab ω ∈ Gr.C ∧ (Sat10Rel.labPM lab ω, ω) ∈ Gr.Γg)})ᶜ with hTΓ
  have hTm : MeasurableSet TΓ := (measurableSet_toMeasurable _ _).compl
  have hTl : stageMeas ν lab S TΓᶜ ≤ εR / 2 := by
    rw [hTΓ, compl_compl]; exact (measure_toMeasurable _).trans_le Gr.hloss
  have hTg : ∀ ω ∈ TΓ, Sat10Rel.labPM lab ω ∈ Gr.C ∧ (Sat10Rel.labPM lab ω, ω) ∈ Gr.Γg :=
    fun ω h => by
      by_contra hn
      exact h (subset_toMeasurable _ _ hn)
  have hdK : (omK0 I).d = I.G.V.dV := rfl
  set Rw : Set ((ℕ × (Sat10Inc.atl D fun _ => ⊤).𝒜) × (Fin (1 + s + ℓ) → ℝ)) :=
    {y | eucl (StageTestsV4.labRow I.G (Sat10Inc.atl D fun _ => ⊤) y.1) ≤ Rb} with hRw
  have hRwm : MeasurableSet Rw :=
    measurableSet_le ((Pencils115.continuous_eucl.measurable).comp
      ((StageTestsV4.measurable_labRow I.G _).comp measurable_fst)) measurable_const
  set Bad := Sat10Rel.badSet (Sat10Inc.atl D fun _ => ⊤) (Kr₀ ∩ Rw) TΓ with hBad
  have hBadm : MeasurableSet Bad := Sat10Rel.measurableSet_badSet (Sat10Inc.atl D fun _ => ⊤)
      (hKrm.inter hRwm) hTm
  have hhit : ∀ j, ∀ᵐ ω ∂(stageMeas ν lab S),
      StageChartsV2.PlaqueAtlasT.earlyPt (Sat10Inc.atl D fun _ => ⊤) j ω ∈
          StageChartsV2.PlaqueAtlasT.hitReg (Sat10Inc.atl D fun _ => ⊤) j := fun j =>
    ae_stageMeas_of_ae ν (ae_iff.2 (StageChartsV2.PlaqueAtlasT.earlyPt_mem_ae (Sat10Inc.atl D fun _
        => ⊤) ν hνM' hνC j))
  have hrwE : ∀ j ω, StageChartsV2.PlaqueAtlasT.earlyPt (Sat10Inc.atl D fun _ => ⊤) j ω ∈
      StageChartsV2.PlaqueAtlasT.hitReg (Sat10Inc.atl D fun _ => ⊤) j →
      StageChartsV2.PlaqueAtlasT.earlyPt (Sat10Inc.atl D fun _ => ⊤) j ω ∈ Kr₀ →
        eucl (StageTestsV4.labRow I.G (Sat10Inc.atl D fun _ => ⊤)
          (StageChartsV2.PlaqueAtlasT.earlyPt (Sat10Inc.atl D fun _ => ⊤) j ω).1) ≤ Rb :=
    fun j ω k1 k2 => by
      have hg : ω ∈ StratumCharts.goodAt I.G j := ((Sat10Inc.atl D fun _ => ⊤).earlyPt_mem_iff j
        ω).1 ((StageChartsV2.PlaqueAtlasT.earlyPt_mem_iff _ j ω).1 k1)
      rw [Sat13Disc.labRow_visit _ hg]
      exact (hRb j ω k1 k2).2
  have hBadl : ∀ᶠ N : ℕ in atTop, ∑ j ∈ Finset.Icc 1 N, (stageMeas ν lab S).map
      (StageChartsV2.PlaqueAtlasT.earlyPt (Sat10Inc.atl D fun _ => ⊤) j) Bad ≤ N * εR := by
    filter_upwards [hKrl] with N hN
    calc _ ≤ ∑ j ∈ Finset.Icc 1 N, ((stageMeas ν lab S).map
          (StageChartsV2.PlaqueAtlasT.earlyPt (Sat10Inc.atl D fun _ => ⊤) j) Kr₀ᶜ + εR / 2) := by
          refine Finset.sum_le_sum fun j _ => ?_
          refine (Sat10Rel.map_badSet_le _ (stageMeas ν lab S) (stageMeas_ac ν hνM')
            (ae_stageMeas_of_ae ν hνC) (hKrm.inter hRwm) hTm j).trans (add_le_add ?_ hTl)
          rw [Measure.map_apply (StageChartsV2.PlaqueAtlasT.measurable_earlyPt _ j) hKrm.compl]
          refine measure_mono_ae ?_
          filter_upwards [hhit j] with ω h1 h2 h3
          exact h2 ⟨h3, hrwE j ω h1 h3⟩
      _ ≤ N * (εR / 2) + N * (εR / 2) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul,
            Nat.add_sub_cancel]
          exact add_le_add hN le_rfl
      _ = N * εR := by rw [← mul_add, ENNReal.add_halves]
  have hBon : MixRel22.BadOn (Sat10Inc.atl D fun _ => ⊤) Gr Bad := by
    refine ⟨Kr₀, hKrR, fun y hy => ?_⟩
    have h1 := not_not.1 hy
    exact ⟨h1.1.1, h1.2.1, hTg _ h1.2.2⟩
  -- the budget shares after the coarse data; the constants of the tests (tex 4305–4331)
  refine ⟨e, pos_iff_ne_zero.2 he0, fun CrB => ?_⟩
  set cz := cs / 2 with hcz
  have hcz0 : 0 < cz := half_pos hcs
  set J₀ := StageDiscV7.omK (K := (omK0 I).dc) I.G hdK with hJ₀
  have hG₀ : 0 < (Sat16Mix.genK I (Sat16Mix.pinC I C₁) C₁)⁻¹ :=
    inv_pos.2 (Sat16Mix.genK_pos I (Sat16Mix.pinC_nonneg _) hC₁0)
  have hcr0 : (0 : ℝ) ≤ C₁ + 2 * (((1 + s + ℓ + 1 : ℕ) : ℝ) * Lq) := by positivity
  obtain ⟨Cu, Cw, hCu, hCw, hTest⟩ := exists_tests
    (sz := 2 * Sat16Mix.splC I C₁ * ((I.G.V.dV : ℝ) * cz))
    (s₁ := 2 * Sat16Mix.splC I C₁ * ((I.G.V.dV : ℝ) * (cz * 1 + cz)))
    (rB := C₁ + 2 * (((1 + s + ℓ + 1 : ℕ) : ℝ) * Lq))
    (fB := Sat14Mix.matN J₀ * C₁)
    (xB := C₁ + 2 * (((1 + s + ℓ + 1 : ℕ) : ℝ) * Lq) + ((1 + s + ℓ : ℕ) : ℝ) * D.L)
    (g₀ := (Sat16Mix.genK I (Sat16Mix.pinC I C₁) C₁)⁻¹)
    (Bq := Sat16Mix.pinC I C₁ * C₁ * (Sat16Mix.absB I * C₁ * Cq))
    (wB := ‖Sat9Mix.omCLM J₀‖) hcr0
    (mul_nonneg (Sat14Mix.matN_nonneg _) hC₁0)
    (add_nonneg hcr0 (mul_nonneg (Nat.cast_nonneg _) D.hL.le)) hG₀
  obtain ⟨a₀, C, C₀, Cα, Rn, Ccell, Cgap, na0, na1, nC, nC₀, nCα, nCc, ncC, naa, nRC, ndC, ndC₁,
      nyS, nCp, nRn, nR1, nR2, nCcell, nCgap⟩ :=
    exists_mixNums I.G.V.dV ((Kp + 1) * N₀) (decide (I.G.V.r - s - 1 ≠ 0))
      (CJ := Sat14Mix.matN J₀) (C₁ := C₁) (Cs := Sat16Mix.splC I C₁) (Cp := Sat16Mix.pinC I C₁)
      (Cu := Cu) (Cw := Cw) (c := cG) (R := RG) (yS := Rb + Rb) hcz0 hcz0 haG
  -- the constant of the incidence (tex 4408–4416)
  obtain ⟨Cb, hCb, hCbK⟩ := hKrR.retBase.base
  set X₁ : ℝ≥0∞ := Sat14Mix.outC (Sat10Inc.enlMix D Pc.D
      (Sat10Mix.DmL Pc.D (Sat10Mix.lineJ Pc I7 GD) (Sat10Mix.measurable_lineJ Pc I7 GD) Bq)
      (Sat10Inc.measurable_eMix GD hlab.1 Pc _ (Sat10Mix.measurable_lineJ Pc I7 GD))
        (one_pos : (0 : ℝ) < 1)) Cb *
    ENNReal.ofReal ((1 / D.L) ^ (1 + s + ℓ) * (1 * (1 + 1)⁻¹))⁻¹ *
    ((1 + s + ℓ + 1 + 1 : ℕ) : ℝ≥0∞) * volume (Metric.closedBall (0 : StageIncV3.Ep (1 + s + ℓ + 1))
      (Sat14Mix.rowBd I Cs₀)) * ENNReal.ofReal (δf⁻¹ * Real.exp CrB) with hX₁
  have hX₁t : X₁ ≠ ⊤ := by
    have h1 := Sat10Inc.exists_outerConstE I7 GD hιb (Sat10Inc.enlMix D Pc.D
      (Sat10Mix.DmL Pc.D (Sat10Mix.lineJ Pc I7 GD) (Sat10Mix.measurable_lineJ Pc I7 GD) Bq)
      (Sat10Inc.measurable_eMix GD hlab.1 Pc _ (Sat10Mix.measurable_lineJ Pc I7 GD))
        (one_pos : (0 : ℝ) < 1)) hCb
    have h2 : Sat14Mix.outC (Sat10Inc.enlMix D Pc.D
      (Sat10Mix.DmL Pc.D (Sat10Mix.lineJ Pc I7 GD) (Sat10Mix.measurable_lineJ Pc I7 GD) Bq)
      (Sat10Inc.measurable_eMix GD hlab.1 Pc _ (Sat10Mix.measurable_lineJ Pc I7 GD))
        (one_pos : (0 : ℝ) < 1)) Cb ≠ ⊤ := by
      rw [Sat14Mix.outC, dite_eq_left h1]; exact h1.choose_spec.1
    have hD0 : (0 : ℝ) < (1 / D.L) ^ (1 + s + ℓ) * (1 * (1 + 1)⁻¹) := by
      have := D.hL; positivity
    exact ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top h2
      ENNReal.ofReal_ne_top) (ENNReal.natCast_ne_top _))
        (Metric.isBounded_closedBall.measure_lt_top).ne) ENNReal.ofReal_ne_top
  set K : MixedAssembly.MixedConstants :=
    ⟨I.G.V.dV, MixedAssembly.mixPackDim s ℓ,
      4 * ((I.G.V.dV * I.G.V.dV + I.G.V.dV * I.G.V.dV : ℕ) : ℝ) + 2 * I.G.V.dV, 1, a₀, C, C₀, 1, Cα,
      Ccell, max 1 X₁.toReal, Cgap, by positivity, na0, na1, nC, nC₀, one_pos, nCα, nCc,
      lt_max_of_lt_left one_pos⟩ with hK
  refine ⟨K, ⟨ncC, naa, nRC⟩, rfl, rfl, rfl, rfl, min γ 1,
    2 * (1 + Sat16Mix.lowK I C₁), lt_min hγ one_pos, ?_⟩
  -- the block length (tex 4402–4404)
  have ev1 : ∀ᶠ h : ℕ in atTop, 4 * (I.G.V.dV : ℝ) * C ^ 2 ≤ Real.exp (2 * h) ∧
      2 * (I.G.V.dV : ℝ) ≤ Real.exp (4 * h) := by
    have h1 : Tendsto (fun h : ℕ => Real.exp (2 * h)) atTop atTop :=
      Real.tendsto_exp_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop two_pos)
    have h2 : Tendsto (fun h : ℕ => Real.exp (4 * h)) atTop atTop :=
      Real.tendsto_exp_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop four_pos)
    exact (h1.eventually_ge_atTop _).and (h2.eventually_ge_atTop _)
  filter_upwards [ev1] with h ⟨hh1, hh2⟩
  set ρb : ℝ := if ℓ ≠ 0 then Real.exp (-(h : ℝ)) else 1 with hρb
  have hρ0 : 0 < ρb := by rw [hρb]; split_ifs <;> positivity
  have hρ1 : ρb ≤ 1 := by
    rw [hρb]; split_ifs
    · exact Real.exp_le_one_iff.2 (neg_nonpos.2 (Nat.cast_nonneg _))
    · exact le_rfl
  obtain ⟨δα, hδα, hδα1, hrt, hlate⟩ := exists_mixLate (d := I.G.V.dV)
    (A₁ := Sat15Mix.hSize (Sat16Mix.splC I C₁) (Sat14Mix.matN J₀ * C₁) Cu (Sat16Mix.pinC I C₁) 1)
    (A₂ := Sat14Mix.matN J₀ * C₁ * Cw + 1) (Cs := Sat16Mix.splC I C₁) (cz := cz) (ct := cz)
    (s₀ := Sat14Mix.smallC K h) (e₁ := Real.exp (-(10 * (h : ℝ))))
    (ρ := ρb * Real.exp (-(4 * (h : ℝ)))) (by unfold Sat14Mix.smallC; positivity)
    (Real.exp_pos _) (by positivity)
  obtain ⟨j₁, hj₁⟩ := hmass δα hδα
  obtain ⟨j₀, ⟨hl1, hl2, hl3⟩, hj₀⟩ := (hlate.and (eventually_ge_atTop (max j₁ jP))).exists
  -- the retained set of the charts (tex 4137–4150)
  have HS : Sat15Mix.StageSrc D GD hlab.1 Pc (Sat10Mix.lineJ Pc I7 GD)
      (Sat10Mix.measurable_lineJ Pc I7 GD) Bq (¬ ℓ ≠ 0) ν S Gd :=
    ⟨hGdm, hGd1, fun ω h j => (hGd2 ω h j).1, Sat10Inc.label_at_visit hlab hlabE, hEF⟩
  set Qs : ℕ → Set (unitAreaLocus A) := fun j => {ω | j₀ ≤ j →
    ((SrcOk I7 GD FI Fl hl lab Pc Bq Lo Cl Lt M Mt κt δα j ω ∧
      Sat15Mix.LiftBd I FI Fl hl (K := (omK0 I).dc) rfl lab Pc.D
      (Sat10Mix.DmL Pc.D (Sat10Mix.lineJ Pc I7 GD) (Sat10Mix.measurable_lineJ Pc I7 GD) Bq) LL Ct₁ j
          ω) ∧ ω ∉ BadP j ∧
    (SL2.aSL (-(j : ℝ)) • ω ∈ (Sat15Mix.RdE D GD hlab.1 Pc (Sat10Mix.measurable_lineJ Pc I7 GD) Bq
        hLq).hitS (Sat15Mix.RdE D GD hlab.1 Pc (Sat10Mix.measurable_lineJ Pc I7 GD) Bq hLq).full →
      ∀ k, δm ≤ ((Sat15Mix.RdE D GD hlab.1 Pc (Sat10Mix.measurable_lineJ Pc I7 GD) Bq hLq).r
          (Sat10Inc.secAtJ I.G j ω)).2 k ∧
        ((Sat15Mix.RdE D GD hlab.1 Pc (Sat10Mix.measurable_lineJ Pc I7 GD) Bq hLq).r
          (Sat10Inc.secAtJ I.G j ω)).2 k ≤ 1 - δm))} with hQsd
  have hQs : ∀ j, stageMeas ν lab S (Qs j)ᶜ ≤ e + e + e + e := by
    intro j
    by_cases hj : j₀ ≤ j
    · refine (measure_mono (t := {ω | ¬ SrcOk I7 GD FI Fl hl lab Pc Bq Lo Cl Lt M Mt κt δα j ω} ∪
        {ω | lab ω ∈ S ∧ ¬ Sat15Mix.LiftBd I FI Fl hl (K := (omK0 I).dc) rfl lab Pc.D
      (Sat10Mix.DmL Pc.D (Sat10Mix.lineJ Pc I7 GD) (Sat10Mix.measurable_lineJ Pc I7 GD) Bq) LL Ct₁ j
          ω} ∪ (lab ⁻¹' S)ᶜ ∪ BadP j ∪ {ω | SL2.aSL (-(j : ℝ)) • ω ∈ (Sat15Mix.RdE D GD hlab.1 Pc
          (Sat10Mix.measurable_lineJ Pc I7 GD) Bq hLq).hitS (Sat15Mix.RdE D GD hlab.1 Pc
            (Sat10Mix.measurable_lineJ Pc I7 GD) Bq hLq).full ∧
          ¬ ∀ k, δm ≤ ((Sat15Mix.RdE D GD hlab.1 Pc (Sat10Mix.measurable_lineJ Pc I7 GD) Bq hLq).r
            (Sat10Inc.secAtJ I.G j ω)).2 k ∧ ((Sat15Mix.RdE D GD hlab.1 Pc
              (Sat10Mix.measurable_lineJ Pc I7 GD) Bq hLq).r
                (Sat10Inc.secAtJ I.G j ω)).2 k ≤ 1 - δm}) fun ω hω => ?_).trans
        ((measure_union_le _ _).trans (add_le_add ((measure_union_le _ _).trans (add_le_add
          ((measure_union_le _ _).trans (add_le_add ((measure_union_le _ _).trans (add_le_add
            (hj₁ j ((le_max_left _ _).trans (hj₀.trans hj)))
            (Sat14Com.stage_share h0 _ (hLLm j)))) (le_of_eq
              (ae_iff.1 (ae_stageMeas_lab_mem ν hL.meas hSm)))))
          (Sat14Com.stage_share h0 _ (hBadP j ((le_max_right _ _).trans (hj₀.trans hj))))))
          ((Sat16Com.margin_loss_E I7 HS hL hSm hLq δm j).trans hδme))) |>.trans
            (le_of_eq (by rw [add_zero]))
      by_contra hn
      simp only [mem_union, not_or, mem_ofPred_eq, not_not, not_and, mem_compl_iff] at hn
      exact hω fun _ => ⟨⟨hn.1.1.1.1, hn.1.1.1.2 hn.1.1.2⟩, hn.1.2, hn.2⟩
    · rw [show (Qs j)ᶜ = ∅ by
        rw [compl_empty_iff]; exact eq_univ_of_forall fun ω h => absurd h hj, measure_empty]
      exact zero_le
  obtain ⟨RL, hRLm, hRLl, hRLQ⟩ := Sat15Disc.exists_visitSet hhit Qs hQs
  have hna' := Sat8Rel.secNoAtom_stageAtlas (I7 := I7) (GD := GD) (FI := FI) (ν := ν) (S := S)
    hFl.1.1 hU hlab hlabE Kc (Γm I) (Γp I) hRd (gap_Γ I) hFl.2.2 hgood hνC hℓ.le
    (Sat8Rel.stage_dim_le I (Fact.out (p := ν (lab ⁻¹' S) ≠ 0)) (fun _ hη => (hSsub hη).1.1.2)
      hℓ.le) hSm hSs b₀ hb₀ 1 one_pos (fun _ => ⊤)
  obtain ⟨Z, K₀, hK₀, hZq, hZC, hZj, hZη, hZε, hZR⟩ := Sat6Charts.exists_chartRestZ_qnPin (I := I)
    (FI := FI) hg hκ x₀ hμ hsupp hmb ν hνM hνC hU hheight Fl hFl.1 (I.rkP_succ_le hℓ) lab S
    (Sat10Inc.atl D fun _ => ⊤) hpp Cq hCq RL hRLm hRLl j₀ (pos_iff_ne_zero.2 he0) hna'
  have hhitG : ∀ ω ∈ Gd, ∀ j, StageChartsV2.PlaqueAtlasT.earlyPt (Sat10Inc.atl D fun _ => ⊤) j ω ∈
      StageChartsV2.PlaqueAtlasT.hitReg (Sat10Inc.atl D fun _ => ⊤) j := fun ω hω j =>
    (StageChartsV2.PlaqueAtlasT.earlyPt_mem_iff _ j ω).2
      (((Sat10Inc.atl D fun _ => ⊤).earlyPt_mem_iff j ω).2 (hGd2 ω hω j).1.1)
  have hRtQ : ∀ j, j₀ ≤ j → ∀ ω, StageChartsV2.PlaqueAtlasT.earlyPt (Sat10Inc.atl D fun _ => ⊤) j ω
      ∈
      StageChartsV2.PlaqueAtlasT.hitReg (Sat10Inc.atl D fun _ => ⊤) j →
      (StageChartsV2.stageCR (Sat10Inc.atl D fun _ => ⊤) ν hνM' hνC lab S (Z.toV2 0)).ι j ω ∈
        (StageChartsV2.stageCR (Sat10Inc.atl D fun _ => ⊤) ν hνM' hνC lab S (Z.toV2 0)).Rt →
      (SrcOk I7 GD FI Fl hl lab Pc Bq Lo Cl Lt M Mt κt δα j ω ∧
      Sat15Mix.LiftBd I FI Fl hl (K := (omK0 I).dc) rfl lab Pc.D
      (Sat10Mix.DmL Pc.D (Sat10Mix.lineJ Pc I7 GD) (Sat10Mix.measurable_lineJ Pc I7 GD) Bq) LL Ct₁ j
          ω) ∧ ω ∉ BadP j ∧ _ :=
    fun j hj ω h1 h2 => by
      have h3 : StageChartsV2.PlaqueAtlasT.earlyPt (Sat10Inc.atl D fun _ => ⊤) j ω ∈ Z.Rg := h2.2
      rw [hZR] at h3
      exact hRLQ j ω h1 h3.1.2 hj
  have hRsm : ∀ j, MeasurableSet ((StageChartsV2.stageCR (Sat10Inc.atl D fun _ => ⊤) ν hνM' hνC lab
      S (Z.toV2 0)).ι j ⁻¹'
      (StageChartsV2.stageCR (Sat10Inc.atl D fun _ => ⊤) ν hνM' hνC lab S (Z.toV2 0)).Rt) := fun j
          =>
    (StageChartsV2.stageCR (Sat10Inc.atl D fun _ => ⊤) ν hνM' hνC lab S (Z.toV2 0)).hι j
      (StageChartsV2.ChartsR.measurableSet_Rt _)
  obtain ⟨Q, hQL, hQp, hQN, hQC, hQu, hQM, hQK, hQT, hQpr⟩ := hQ (K := K.dc) rfl (ℓ ≠ 0) ρb hcz0
      hcz0
    (add_halves cs).le HS hRsm (j₀ := Z.j₀) (fun j hj ω hω hG hh => by
      rw [hZj] at hj
      obtain ⟨k1, k2, k3⟩ := hRtQ j hj ω (hhitG ω hG.1 j) hω
      refine k1.1.srcHit hLo hδα1 hk1 (hGd2 ω hG.1 j) (by omega) hna k2 ?_ (k3 hh)
      have h5 : Z.qn j (StageChartsV2.PlaqueAtlasT.toZero (Sat10Inc.atl D fun _ => ⊤) j
          (StageChartsV2.PlaqueAtlasT.earlyPt (Sat10Inc.atl D fun _ => ⊤) j ω)) ≤ Z.Cq := hω.1
      rw [StageChartsV2.PlaqueAtlasT.toZero_earlyPt _ j ω (hhitG ω hG.1 j), hZq, hZC,
        ← Sat16Mix.qnPin_congr I FI Fl (Sat10Mix.lenIdx_succ I hℓ) hl (I.rkP_succ_le hℓ)] at h5
      exact h5.trans (le_max_left _ _))
    hpx₀ hN₀ subset_rfl hCcl
  have hKpe : ((Kp : ℝ≥0∞) + 1) ≠ 0 := by positivity
  have hKpt : ((Kp : ℝ≥0∞) + 1) ≠ ⊤ :=
    ENNReal.add_ne_top.2 ⟨ENNReal.natCast_ne_top _, ENNReal.one_ne_top⟩
  obtain ⟨MT, BT, hBT, hrT⟩ := exists_rows_bd I.G hLt
  obtain ⟨T, hT1, hT2, hT3, hT4, hT5, hT6, hT7, hT8, hT9, hT10⟩ : ∃ T : MixRel22.StageMixPre I
      (I.relModelInOf I7 hdeck hμ herg J)
      GD FI Fl (Sat10Mix.lenIdx_le I hℓ) D (fun _ => ⊤) ν hνM' hνC
      (labelData_of_isLabelling ν hU lab hlab) S hSm
      univ K (MixedCase.mixedIncRate s I.Λ ℓ) (I.Λ ℓ) (MixedAssembly.mixJacRate I.Λ ℓ)
      γ bud h Pc (Sat10Mix.lineJ Pc I7 GD) (Sat10Mix.measurable_lineJ Pc I7 GD) Bq measurable_const
      (ℓ ≠ 0) e (min γ 1) (Real.exp CrB) (I.Λ ℓ) (2 * (1 + Sat16Mix.lowK I C₁)) I7 (by omega) Gd
      HS Gr, T.Z.qn = I.qnPin FI Fl (I.rkP_succ_le hℓ) ∧ T.Z.Cq = Cq ∧ T.Z.ηq = e ∧
        T.Kr ⊆ Kr₀ ∧ T.Gs ⊆ Gd ∧
        (∀ y y', (∀ k, y.2 k ∈ Ico (0 : ℝ) 1) → (∀ k, y'.2 k ∈ Ico (0 : ℝ) 1) →
          T.Qp.px y = T.Qp.px y' → pidx y.1.2 = pidx y'.1.2 ∧
            ChartRestStage.cellZ δG y.2 = ChartRestStage.cellZ δG y'.2) ∧
        MixRel22.BadOn (Sat10Inc.atl D fun _ => ⊤) Gr T.Bad ∧
        PatchMade hp1 FI Fl (Sat10Mix.lenIdx_le I hℓ) ℓ T.Qp ∧
        (∀ j, T.jl₀ ≤ j → ∀ ω, StageChartsV2.PlaqueAtlasT.earlyPt (Sat10Inc.atl D fun _ => ⊤) j ω ∈
            StageChartsV2.PlaqueAtlasT.hitReg (Sat10Inc.atl D fun _ => ⊤) j →
          StageChartsV2.PlaqueAtlasT.earlyPt (Sat10Inc.atl D fun _ => ⊤) j ω ∈
            (StageChartsV2.stageCR (Sat10Inc.atl D fun _ => ⊤) ν hνM' hνC lab S
              (T.Z.toV2 T.Bst)).Rt →
          StageChartsV2.PlaqueAtlasT.earlyPt (Sat10Inc.atl D fun _ => ⊤) j ω ∉ T.Bad →
            Sat15Mix.LiftBd I FI Fl (Sat10Mix.lenIdx_le I hℓ) T.hd lab Pc.D
              (Sat10Mix.DmL Pc.D (Sat10Mix.lineJ Pc I7 GD) (Sat10Mix.measurable_lineJ Pc I7 GD) Bq)
              LL Ct₁ j ω) ∧ T.AngOk := by
    refine ⟨{
      Bst := 0
      Z := Z
      hd := rfl
      hE := MeasurableSet.univ
      Kr := Kr₀
      hKr := hKrm
      Gs := Gs
      hGs := hGsm
      εK := εR / 2 + e
      hKrL := ?hKrL
      hq := le_rfl
      Tp := ⟨1, 1, Real.exp (-(12 * (h : ℝ))), Cu, Cw, decide (¬ ℓ ≠ 0), Real.exp (-(12 * (h : ℝ)))⟩
      htop := decide_eq_true_iff
      hτ := rfl
      hτr := rfl
      εR := εR
      hεR := pos_iff_ne_zero.2 hεR0
      Bad := Bad
      hBadm := hBadm
      hBadj := hBadl
      jl₀ := j₀
      ρb := ρb
      hρb := ⟨hρ0, hρ1, fun h => by rw [hρb, ite_eq_right h]⟩
      cz := cz
      hcz := hcz0
      ct := cz
      hct := hcz0
      Qp := Q
      εFp := fun _ => e / (Kp + 1)
      hεFp := fun _ => ENNReal.div_pos he0 hKpt
      Lo := Lo
      hLo := hLo
      Cl := Cl
      δα := δα
      hδα := ⟨hδα.le, hδα1⟩
      hlow := ?hlow
      hlate := hl1
      hTn := ?hTn
      hpr := ?hpr
      y'B := Rb
      hyBad := ?hyBad
      hbud := ?hbud
      hdC := ndC
      hεγ := min_le_left _ _
      hCαp := nCp
      Cp₀ := Cp₀
      hterm := hpin
      hGsc := ⟨Cs₀, hCs₀, hGsC⟩
      hgrid := ?hgrid
      Rn := Rn
      hRn := nRn
      hnear := ?hnear
      hplane := ?hplane
      hCcell := ?hCcell
      hBn := ?hBn
      hCgap := ?hCgap }, hZq, hZC, hZη, subset_rfl, hGsG, ?tie, hBon, hQM,
      fun j hj ω h1 h2 _ => liftBd_congr _ _ (hRtQ j hj ω h1 h2).1.2, ⟨_, MT, BT, ?angc, hBT,
        fun j hj ω hG h2 => ⟨Sat16Com.angAt_of_term (hGd2 ω hG j).1 (by omega)
          ((hRtQ j hj ω (hhitG ω hG j) h2).1.1.trm D _ (by omega) (hGd2 ω hG j).1),
          hrT _ (hRtQ j hj ω (hhitG ω hG j) h2).1.1.term⟩⟩⟩
    case angc => positivity
    case tie =>
      intro y y' h1 h2 h3
      refine htie y y' h1 h2 ?_
      have h4 : Q.idx y * Q.N₀ + Q.px₀ y = Q.idx y' * Q.N₀ + Q.px₀ y' := h3
      rw [hQN, hQp] at h4
      have h5 := congrArg (· % N₀) h4
      simpa [Nat.mul_add_mod, Nat.add_mod, Nat.mod_eq_of_lt (hN₀ y),
        Nat.mod_eq_of_lt (hN₀ y')] using h5
    case hKrL =>
      filter_upwards [hKrl] with N hN
      calc _ ≤ ∑ j ∈ Finset.Icc 1 N, ((stageMeas ν lab S).map
            (StageChartsV2.PlaqueAtlasT.earlyPt (Sat10Inc.atl D fun _ => ⊤) j) Kr₀ᶜ + e) := by
            refine Finset.sum_le_sum fun j _ => ?_
            rw [compl_inter]
            refine (measure_union_le _ _).trans (add_le_add ?_ hGsl)
            rw [Measure.map_apply (StageChartsV2.PlaqueAtlasT.measurable_earlyPt _ j) hKrm.compl]
            exact le_rfl
        _ ≤ N * (εR / 2) + N * e := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul,
              Nat.add_sub_cancel]
            exact add_le_add hN le_rfl
        _ = N * (εR / 2 + e) := (mul_add _ _ _).symm
    case hlow =>
      intro j hj ω h1 h2 _
      rw [Sat16Mix.iM_lenIdx I hℓ]
      exact (hRtQ j hj ω h1 h2).1.1.low
    case hTn =>
      rw [hZC, hQL]
      refine hTest _ _ _ _ (Real.exp_pos _) (Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity)))
        rfl ?_ rfl rfl rfl
      show 2 * Sat16Mix.splC I C₁ * ((I.G.V.dV : ℝ) * (cz * δα + cz)) ≤ _
      gcongr
    case hpr =>
      exact fun i N j hj => hQpr (Z.toV2 0) (labelData_of_isLabelling ν hU lab hlab) hSm i N j hj
    case hyBad =>
      intro y hy
      exact (not_not.1 hy).1.2
    case hbud =>
      have hC1 : ∀ i, (Q.PB (hνM := hνM') (hνC := hνC) HS (Z.toV2 0) I7
          (labelData_of_isLabelling ν hU lab hlab) hSm (by omega) i).Cdom =
          (((1 : ℕ) : ℝ≥0∞) * (CT : ℝ≥0∞) ^ (1 + s + ℓ + 1)) *
            ((2 * ⌈(2 + Real.log 2 : ℝ)⌉₊ + 1 : ℕ) : ℝ≥0∞) := fun i => by rw [← hQT]; rfl
      have hF1 : (Finset.univ : Finset (Fin (Q.M (hνM := hνM') (hνC := hνC) HS (by omega)
          (Z.toV2 0)).Kp)).card = Kp := by
        rw [Finset.card_univ, Fintype.card_fin]; exact hQK
      have hF0 : (Finset.univ : Finset (Fin Q.Kp)).card = Kp := by
        rw [Finset.card_univ, Fintype.card_fin]; exact hQK
      rw [hZη, hZε, hQu]
      refine lt_of_le_of_lt ?_ hesum
      have g1 : (1 + ∑ i, (Q.PB (hνM := hνM') (hνC := hνC) HS (Z.toV2 0) I7
          (labelData_of_isLabelling ν hU lab hlab) hSm (by omega) i).Cdom) * εR ≤ e := by
        rw [Finset.sum_congr rfl fun i _ => hC1 i, Finset.sum_const, hF0, nsmul_eq_mul, ← hCdd,
          hεRd, ENNReal.mul_div_cancel hCd0 hCdt]
      have g2 : ∑ _i : Fin (Q.M (hνM := hνM') (hνC := hνC) HS (by omega) (Z.toV2 0)).Kp,
          e / ((Kp : ℝ≥0∞) + 1) ≤ e := by
        rw [Finset.sum_const, hF1, nsmul_eq_mul]
        calc (Kp : ℝ≥0∞) * (e / (Kp + 1)) ≤ (Kp + 1) * (e / (Kp + 1)) := by
              gcongr; exact le_self_add
          _ = e := ENNReal.mul_div_cancel hKpe hKpt
      have g3 : εR / 2 ≤ e := (ENNReal.half_le_self).trans hεRe
      calc _ ≤ e + (e + (e + e + e + e)) + e + (e + e) + e + e + e :=
            add_le_add (add_le_add (add_le_add (add_le_add le_rfl (add_le_add g3 le_rfl)) le_rfl)
              g1) g2
        _ = 12 * e := by ring
        _ ≤ 20 * e := by gcongr; norm_num
    case hgrid =>
      intro jl hjl H
      have hRet : ∀ N j, ∀ ω ∈ Sat15Mix.retOf H N j,
          StageChartsV2.PlaqueAtlasT.earlyPt (Sat10Inc.atl D fun _ => ⊤) j ω ∈ Kr₀ ∧ ω ∈ Gs ∧
            StageChartsV2.PlaqueAtlasT.earlyPt (Sat10Inc.atl D fun _ => ⊤) j ω ∈
              StageChartsV2.PlaqueAtlasT.hitReg (Sat10Inc.atl D fun _ => ⊤) j := by
        intro N j ω hω
        have h0 : 0 < (StageChartsV2.stageCR (Sat10Inc.atl D fun _ => ⊤) ν hνM' hνC lab S (Z.toV2
            0)).uOf (Kr₀ ∩ StageLossV4.ChartsR.Kg (StageChartsV2.stageCR (Sat10Inc.atl D fun _ => ⊤)
            ν hνM' hνC lab S (Z.toV2 0)) _ jl) Gs N j ω := hω.2
        have h1 := mem_of_uOf_pos h0
        exact ⟨h1.1.1, h1.2.1, h1.2.2⟩
      refine ⟨⟨{
        Lc := 1
        hLc := one_pos
        C := Cb
        hC := hCb
        hcpt := fun N j ω hω => hCbK j ω (hRet N j ω hω).2.2 (hRet N j ω hω).1
        C' := Cs₀
        hC' := hCs₀
        hsrc := fun N j ω hω => hGsC (hRet N j ω hω).2.1
        δ := δf
        hδ0 := hδf
        hfar := fun N j ω hω => hfar ω (hRet N j ω hω).2.1
        hCinc := ?_ }⟩, fun hfr => ⟨fun N ζ j msg => ae_of_all _ fun a ω hω ha => ?_, le_rfl⟩⟩
      · refine le_trans ?_ (ENNReal.ofReal_le_ofReal (le_max_right 1 X₁.toReal))
        rw [ENNReal.ofReal_toReal hX₁t]
      · have hℓ0 : ℓ = 0 := not_not.1 hfr
        obtain ⟨k1, -, k3⟩ := hRet N j ω hω.1.1.2
        obtain ⟨i, hi⟩ := mem_iUnion.1 ha
        have hb := not_not.1 hi.2
        have hrow := row_Φp (Q := Q) hb.2.1.2
        have e1 : eucl (StageTestsV4.labRow I.G (Sat10Inc.atl D fun _ => ⊤) a) ≤ Rb :=
          (congrArg eucl hrow).ge.trans hb.1.2
        have e2 := (hRb j ω k3 k1).2
        have e3 : ρb = 1 := by rw [hρb, ite_eq_right hfr]
        have e4 : (0 : ℝ) ≤ C₀ * ρb := mul_nonneg nC₀ hρ0.le
        refine (eucl_le_iff _ e4).1 ?_
        refine le_trans ?_ (nyS.trans_eq (by rw [e3, mul_one]))
        refine le_trans ?_ (add_le_add e2 e1)
        rw [eucl_eq_norm, eucl_eq_norm, eucl_eq_norm, WithLp.toLp_sub]
        exact norm_sub_le _ _
    case hnear =>
      exact ⟨⟨zero_le_one, zero_le_one, hCu, hCw⟩, hl2, fun _ => hrt.trans_eq (mul_one _).symm,
        nR1, fun _ => nR2⟩
    case hplane =>
      refine fun _ => ⟨ndC₁, hl3, ⟨hh1, hh2⟩, ?_⟩
      exact (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)
    case hCcell =>
      rw [hQK, hQN]
      exact nCcell
    case hBn =>
      show 4 * ((I.G.V.dV * I.G.V.dV + Sat13Mix.dimT (decide (I.G.V.r - s - 1 ≠ 0)) I.G.V.dV : ℕ) :
        ℝ) + 2 * (I.G.V.dV : ℝ) ≤ _
      have h1 := Sat13Mix.dimT_le (decide (I.G.V.r - s - 1 ≠ 0)) I.G.V.dV
      show _ ≤ 4 * ((I.G.V.dV * I.G.V.dV + I.G.V.dV * I.G.V.dV : ℕ) : ℝ) + 2 * (I.G.V.dV : ℝ)
      gcongr
    case hCgap =>
      rw [hQK, hQN]
      exact nCgap
  exact ⟨{ toStageMixPre := T
           FcP := MixRel22.steps_of_rowSteps (hLc := hLL) (Ct := Ct₁) hT9 hT7 hT10 hiso
            (fun ω hω j => by rw [Sat16Mix.iM_lenIdx I hℓ]; exact hGd2 ω hω j) hp1 hT8.phi
            (MixRel22.rowSteps_of_list (Ct := Ct₁) hT9 hT7
              (fun ω hω j => by rw [Sat16Mix.iM_lenIdx I hℓ]; exact hGd2 ω hω j)
              (Sat16Mix.firstAt_atlas I7 GD FI ν hFl.1.1 hlab.1 _ b₀ hb₀ 1 one_pos rfl) hιs
              (fun i N N' j => (hT8.phi i N j).trans (hT8.phi i N' j).symm)
              (MixRel22.listSteps_of_near (Ct := Ct₁) hT9 hT7
              (fun i N N' j => (hT8.phi i N j).trans (hT8.phi i N' j).symm)
              (Hst hiso hνM' hνC lab hlab hlabE Fl hFl hRd s ℓ hℓ Pc hPcE hPc hOr hOe hEb Bq
                measurable_const S hSm hSsub hvol Gd hGdm hGd1 hGd2 hF D ⟨b₀, hb₀, 1, one_pos, rfl⟩
                hEF (εR / 2) Gr univ K γ bud h e (min γ 1) CrB (2 * (1 + Sat16Mix.lowK I C₁)) hp1 hγ
                T (hT1.trans (Sat16Mix.qnPin_congr I FI Fl (Sat10Mix.lenIdx_succ I hℓ).symm _ _))
                hT7 hT8 hLL Ct₁ hT9 hT10))) },
    hT1, hT2, hT3, hT4, hT5, fun N j m y y' h1 h2 h3 =>
      hT6 y y' h1 h2 (congrArg (fun c => c.1.1) h3)⟩

end Sat17Mix
end RationalBilliards
