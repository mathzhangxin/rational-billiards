/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec08_Matching.TerminalSecondRow
import RationalBilliards.Sec10_Mixed.StagesFromTerminalComparison
import RationalBilliards.Sec10_Mixed.TerminalRowsNear

/-!
# The mixed stages of Theorem 1.10 (Proposition 10.3)

`hgeomMix_of_relIso`: for all large block lengths the mixed stage of Proposition 10.3 exists (tex
4084–4490), in the setting of Theorem 1.10 with isometric coordinates of the relative kernel. The
second rows contract off a set of small mass (`rowYC_top`, tex 1782–1810), and the terminal points
of the failing pairs are near (`mixSteps_top`, tex 4339–4344).
-/

open MeasureTheory Filter Topology Set Matrix
open scoped ENNReal NNReal MatrixGroups BoundedContinuousFunction

namespace RationalBilliards
namespace Sat18Mix

open Thm18 Dynamics Moduli Centered LabelMeas Units2 SectionToBox StratumDisc2 DiscreteAssembly
open StratumCharts PlaqueLabel StratumInputs Top10 StratumRel RelDirections StageRelV6 StageRelV7
open Module

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {𝔐 : SurfaceModel g κ A} {μ : Measure (unitAreaLocus A)}

open Sat17Mix

/-- **the second rows contract off a set of small mass** (tex 1782–1810, 3143–3146, 4342) -/
theorem rowYC_top [𝔐.CoverFacts] (hg : 2 ≤ g) (hκ : ∀ i, 1 ≤ κ i) (x₀ : unitAreaLocus A)
    (hμ : IsAffineInvariantMeasure (abelianPeriodDim g m) A μ)
    (herg : ErgodicSMul SL(2, ℝ) (unitAreaLocus A) μ)
    (hsupp : μ.support = closure (MulAction.orbit SL(2, ℝ) x₀))
    (hdich : BackwardMoments.SupportDichotomy g κ A 𝔐 x₀)
    (huniq : BackwardMoments.AffineUnique g κ A x₀ μ)
    (hlen : ∀ x : unitAreaLocus A, ∀ r ∈ Set.Icc (0 : ℝ) 1,
      Real.exp (-1) * 𝔐.sys (x : X) ≤ 𝔐.sys ((SL2.aSL (-r) • x : unitAreaLocus A) : X))
    (I : StratumInputs 𝔐 μ) (FI : FlatInputs I.G)
    (O : ∀ b, 2 * b ≤ I.G.V.N - 2 → OseledetsInput I b)
    (ν : Measure (unitAreaLocus A)) [IsProbabilityMeasure ν]
    (hU : ∀ s : ℝ, ν.map (fun y => SL2.uSL s • y) = ν)
    (hsys : ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ j : ℕ,
      ∫⁻ y, 𝔐.sysInv (3 / 2) y ∂(ν.map fun y => SL2.aSL (-(j : ℝ)) • y) ≤ C)
    (hheight : ∀ N ∈ 𝔐.excludedLoci x₀, ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ j : ℕ,
      ∫⁻ y, 𝔐.height hg hκ N y ∂(ν.map fun y => SL2.aSL (-(j : ℝ)) • y) ≤ C)
    (hgood : ∀ᵐ x ∂ν, x ∈ I.G.good) (hN : 1 ≤ I.G.V.N - 2) {L : Set I.G.Mt} (hL : IsCompact L) :
    MixRel22.RowYC I ν L := fun _ hε =>
  Sat17Com.exists_rowY hg hκ x₀ hμ herg hsupp hdich huniq hlen I FI O ν hU hsys hheight hgood hN hL
      hL
    hε

set_option maxHeartbeats 3200000 in
/-- **The terminal comparison at the rows of the constructed patches holds** (tex 4339–4344): the
hypothesis `Hst` of `Sat17Mix.hgeomMix_of_steps` is a theorem in the setting of Theorem 1.10 -/
theorem mixSteps_top [𝔐.CoverFacts] (hg : 2 ≤ g) (hκ : ∀ i, 1 ≤ κ i) (x₀ : unitAreaLocus A)
    (hμ : IsAffineInvariantMeasure (abelianPeriodDim g m) A μ)
    (herg : ErgodicSMul SL(2, ℝ) (unitAreaLocus A) μ)
    (hsupp : μ.support = closure (MulAction.orbit SL(2, ℝ) x₀))
    (hdich : BackwardMoments.SupportDichotomy g κ A 𝔐 x₀)
    (huniq : BackwardMoments.AffineUnique g κ A x₀ μ)
    (hlen : ∀ x : unitAreaLocus A, ∀ r ∈ Set.Icc (0 : ℝ) 1,
      Real.exp (-1) * 𝔐.sys (x : X) ≤ 𝔐.sys ((SL2.aSL (-r) • x : unitAreaLocus A) : X))
    (I : StratumInputs 𝔐 μ) (FI : FlatInputs I.G)
    (O : ∀ b, 2 * b ≤ I.G.V.N - 2 → OseledetsInput I b)
    (I7 : Sec7Inputs I.G) (GD : GeomData I) (hιs : Sat11Mix.SecIso I.G)
    (ν : Measure (unitAreaLocus A)) [IsProbabilityMeasure ν]
    (hU : ∀ s : ℝ, ν.map (fun y => SL2.uSL s • y) = ν)
    (hsys : ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ j : ℕ,
      ∫⁻ y, 𝔐.sysInv (3 / 2) y ∂(ν.map fun y => SL2.aSL (-(j : ℝ)) • y) ≤ C)
    (hheight : ∀ N ∈ 𝔐.excludedLoci x₀, ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ j : ℕ,
      ∫⁻ y, 𝔐.height hg hκ N y ∂(ν.map fun y => SL2.aSL (-(j : ℝ)) • y) ≤ C)
    (hgood : ∀ᵐ x ∂ν, x ∈ I.G.good)
    (Kc : ℕ → Set (unitAreaLocus A))
    (hdeck : I.G.DeckPermutesComponents) (J : I.G.RelTransJoint)
    : MixSteps hμ herg I FI I7 GD hdeck J ν hU Kc := by
  intro hiso hνM' hνC lab hlab hlabE Fl hFl _ s ℓ hℓ Pc _ _ _ _ _ Bq hBq S hSm hSsub _ Gd hGdm hGd1
    hGd2 hF D hDe hEF εg Gr E K γ bud h εb εI CrB Cm hp1 _ T hqn hBon hPM L hLc Ct hLift hAng
  obtain ⟨b₀, hb₀, L₀, hL₀, hDe⟩ := hDe
  have hl := Sat10Mix.lenIdx_le I hℓ
  exact T.nearSteps hLc hLift hBon hιs
    ⟨fun ω hω j => by rw [Sat16Mix.iM_lenIdx I hℓ]; exact hGd2 ω hω j, hqn⟩
    (Sat16Mix.firstAt_atlas I7 GD FI ν hFl.1.1 hlab.1 _ b₀ hb₀ L₀ hL₀ hDe) hiso hAng hp1 hPM.phi
    (rowYC_top hg hκ x₀ hμ herg hsupp hdich huniq hlen I FI O ν hU hsys hheight hgood (by omega)
        hLc)

/-- **The clause `hgeomMix` of Theorem 1.10** (Proposition 10.3, tex 4084–4486), in the setting of
Theorem
1.10 with the isometric coordinates `RelIso` of the relative kernel (D, a normalization of the
model):
every other choice, record and step of the clause is constructed or proved -/
theorem hgeomMix_of_relIso [𝔐.CoverFacts] (hg : 2 ≤ g) (hκ : ∀ i, 1 ≤ κ i) (x₀ : unitAreaLocus A)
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
    (hiso : RelIso I.G.V) :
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
              Sat12Mix.CellTie T.cell pidx δ :=
  hgeomMix_of_steps hg hκ x₀ hμ herg hsupp hdich huniq hlen I FI O hrow I7 GD hιs hΦb hιb hsh hsp ν
    hνM hU hsys hheight hgood hSecR Kc hdeck J hmb hiso
    (mixSteps_top hg hκ x₀ hμ herg hsupp hdich huniq hlen I FI O I7 GD hιs ν hU hsys hheight hgood
        Kc
      hdeck J)

end Sat18Mix
end RationalBilliards
