/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec10_Mixed.MixedForecastOnPatches
import RationalBilliards.Statements.Sec08_Lemma88

/-!
# Lemma 10.2 (Mixed forecast) for the points of a stratum

* `Setting.MixForecast`: the assertion of Lemma 10.2 at a positive stage;
* `Setting.lemma_10_2`.

No `sorry`, no axiom of its own.
-/

open MeasureTheory Filter Topology Set Matrix ProbabilityTheory
open scoped ENNReal NNReal MatrixGroups

namespace RationalBilliards
namespace Sat21

open Dynamics Moduli Sat19 Sec13 Thm18 Thm18.StratumInputs Thm18.Cover Thm18.Cover.FlatBundle Top10
  Sat22 Sat10Inc StageCodingV3 StratumCharts GeomAtlas StratumDisc2 Sat14Com Sat8Depth
  StageChartsV2 StratumSkel StratumDisc PatchCharts Sat15Com MixRel22

namespace Setting

variable {g m : ℕ} {κ : Fin m → ℕ} {S : Setting g κ} {ν : Measure (unitAreaLocus S.P.A)}

/-- (D) **the assertion of Lemma 10.2 at the positive stage `ℓ`** for a set `T` of labels with
`dim S(η) = s`; `ρ = stageMeas ν lab T` is `ν` conditioned on the labels in `T`, and `Pc` the
canonical coordinates of the stage (`Sat14.DlMix`): `W` of the label, the absolute direction `e`,
the frame of `Q`, the larger cosets; `lineJ` is the vector `q` of the mixed line `ℝ(1, q)` of the
label and the larger coset, so that `v̂ = e/|q|`, `z₀ = q/|q|`, `α p̂ ≡ v̂`, `α = |v̂|`.

For every loss `ε > 0` there are a plaque atlas `At` over the canonical planes of the stage,
finitely many patches (cubes of the enlarged sections of side `Lq`, with labels in the sets `Ap i`)
and a bound `cw > 0` of the admissible widths; for all widths `0 < c, c_r ≤ cw` there are the
implied constants `C_u, C_w` of the tests; and **for every `τ > 0`** the tests (eq:mixedtests), and
for `ℓ = 0` also (eq:mixedrow), hold outside averaged loss `ε` (`MixTail`, `MixTestsOK`, `MixExp`).
-/
def MixForecast (D : S.StageData ν) (hprob : IsProbabilityMeasure ν)
    (lab : unitAreaLocus S.P.A → Measure (unitAreaLocus S.P.A)) (hlab : Measurable lab)
    (T : Set (Measure (unitAreaLocus S.P.A))) (h0 : ν (lab ⁻¹' T) ≠ 0) (s ℓ : ℕ) : Prop :=
  have : Fact (ν (lab ⁻¹' T) ≠ 0) := ⟨h0⟩
  let Pc := Sat14.DlMix S.i7 S.gd S.FI D.Fl D.flag.1.1 ν lab s ℓ
  ∀ ε : ℝ, 0 < ε → ∃ (At : AtlasData S.I.G lab
      (Sat8Rel.stgPlane S.i7 S.gd S.FI D.Fl ν lab s ℓ) (1 + s + ℓ)) (Lq : ℝ) (Kp : ℕ)
      (Ap : Fin Kp → Set (ELab S.I (1 + s + ℓ))) (cw : ℝ), 0 < cw ∧
    ∀ c cr : ℝ, 0 < c → 0 < cr → c ≤ cw → cr ≤ cw → ∃ Cu Cw : ℝ, ∀ τ : ℝ, 0 < τ →
      MixTail At (fun _ => ⊤) S.gd hlab Pc (Sat10Mix.measurable_lineJ Pc S.i7 S.gd) (fun _ => 0)
        (stageMeas ν lab T) (ℓ ≠ 0) Lq Ap c cr τ Cu Cw ε

set_option maxHeartbeats 6400000 in
/-- Lemma 10.2 at a set of labels at which the stage is mixed, for a section that is regular for
`ν` and the earlier laws -/
theorem mixForecast_of [hprob : IsProbabilityMeasure ν] (h : S.Initial ν) (D : S.StageData ν)
    (hSecR : SecRegAt S.I.G ν) {lab : unitAreaLocus S.P.A → Measure (unitAreaLocus S.P.A)}
    (V : VisitLab D lab) {s ℓ : ℕ} (hℓ : ℓ < (S.I.G.V.N - 2) / 2)
    {T : Set (Measure (unitAreaLocus S.P.A))} (hSm : MeasurableSet T) (h0 : ν (lab ⁻¹' T) ≠ 0)
    (hSsub : T ⊆ {η | (S.I.ExS s η ∧
      S.I.SecAt (S.I.gWpos S.FI D.Fl (S.I.Gd57 S.FI Kc (Γm S.I) (Γp S.I) D.Fl) ℓ η) η) ∧
      S.I.CaseAt (S.I.MixC (((Sat14.DlMix S.i7 S.gd S.FI D.Fl D.flag.1.1 ν lab s ℓ).D
        η).zetaU η)) η}) :
    MixForecast D hprob lab V.isLab.1 T h0 s ℓ := by
  have hF : Fact (ν (lab ⁻¹' T) ≠ 0) := ⟨h0⟩
  have := S.coverFacts
  have := S.isProb
  have : LocallyCompactSpace S.I.G.Mt := S.I.G.locallyCompactSpace_Mt
  have : PolishSpace S.I.G.Mt := Labels.polishSpace_of_locallyCompact _
  have := Labels.polishSpace_unitAreaLocus (g := g) (κ := κ) (A := S.P.A)
  have hg := S.hg
  have hκ := S.hκ
  have hμ := S.hμ.affine
  have herg := S.hμ.ergodic
  have hsupp := S.hμ.support
  have hdich := S.hdich
  have huniq := S.huniq
  have hlen := Sat6.hlen S.P.𝔐
  have hmb := S.hmb
  have hdeck := S.deckPerm
  have hιs := S.secIso
  have hιb := S.iotaBdd
  have hU := h.uInv
  have hsys := h.sys
  have hheight := h.height
  have hνM := h.carried
  have hνM' := h.supp0
  have hcomplν := h.ae_complete
  have hgoodν := h.ae_good
  have hlab := V.isLab
  have hlabE := V.earlier
  have hΦb : PhiLocBdd S.I.G := S.T.C₀.G.phiLocBdd
  have hrow : ∀ q : S.I.G.Mt, S.I.G.harmQ q (S.I.G.dev q).2 ≤ 1 := fun q => (S.T.hRS.harm_y q).le
  have hDiag := D.diag
  have hFl := D.flag
  have htight := S.I.tightSeq_qnPin_any S.FI hg hκ S.x₀ hμ herg hsupp hdich huniq
      S.osel hmb ν hνM hU hheight D.Fl hFl.1 (S.I.rkP_succ_le hℓ) lab T hF.out
  let J := S.T.J S.hg S.hκ S.hμ.affine S.hμ.ergodic
  have hiso : Sat18Com.RelIso S.I.G.V := Sat18Com.relIso_nrmV _ _
  obtain ⟨Pc, hPcE⟩ : ∃ Pc, Pc = Sat14.DlMix S.i7 S.gd S.FI D.Fl hFl.1.1 ν lab s ℓ := ⟨_, rfl⟩
  obtain ⟨hPc, hOr, hOe, hEb⟩ := Sat14.DlMix_spec S.i7 S.gd S.FI D.Fl hFl.1.1 (s := s) Kc (Γm S.I)
    (Γp S.I) hDiag (gap_Γ S.I) hU hlabE hFl.2.2 hcomplν hℓ
  rw [← hPcE] at hPc hOr hOe hEb hSsub
  obtain ⟨Bq, hBqm, hBq0, hLA⟩ := hgeomMixW hg hκ S.x₀ hμ herg hsupp hdich huniq hlen S.I S.FI
      S.osel
    hrow S.i7 S.gd hιs hΦb hιb S.I.shear S.spare ν hνM hU hsys hheight hgoodν hSecR Kc hdeck J hmb
    hiso (Sat18Mix.mixSteps_top hg hκ S.x₀ hμ herg hsupp hdich huniq hlen S.I S.FI S.osel S.i7 S.gd
      hιs ν hU hsys hheight hgoodν Kc hdeck J) hνM' hcomplν lab hlab hlabE D.Fl hFl hDiag s ℓ hℓ
      Pc hPcE hPc hOr hOe hEb
  have hvol := Sat10Mix.secVolE_top S.i7 S.gd S.FI D.Fl Kc (Γm S.I) (Γp S.I) hg hκ S.x₀ hμ herg
    hsupp hdich huniq hlen hmb S.osel hrow hdeck hDiag (gap_Γ S.I) hνM hU hsys hheight hgoodν
    hcomplν hlab hlabE hFl.2.2 hℓ Pc hPc Bq T hSsub
  have hTv := Sat16Mix.ae_visFlagS S.i7 S.gd S.FI D.Fl Kc (Γm S.I) (Γp S.I) hdeck hDiag (gap_Γ S.I)
    hℓ ν hU hlab (labelData_of_isLabelling ν hU lab hlab) hlabE Pc hPc hOr hOe Bq hSm
    (fun η hη => (hSsub hη).1.1.2)
    (hvol.mono fun ζ h hζ j => (h hζ j).1)
    (Sat10Mix.ae_ae_mixEarlier hU hlabE hFl.2.2)
    (Sat10Mix.ae_ae_mixEarlier hU hlabE (Sat8Rel.ae_complete_earlier ν hcomplν)) hcomplν
    hgoodν hFl.1.1 hFl.2.2 hg hκ S.x₀ hheight hFl.1 hFl.2.1
  obtain ⟨Gd, hGd, hGd1, hGd2⟩ := Sat14Mix.exists_goodSet hlab.1 hSm hTv
  obtain ⟨B', q, hBq⟩ := hLA T hSm hSsub hvol Gd hGd hGd1 hGd2 hF 1 one_pos
  intro bud hbud
  obtain ⟨η₀, hη₀, hPq⟩ := hBq bud hbud
  obtain ⟨Cq, hCq⟩ := htight η₀ hη₀
  obtain ⟨At, ⟨b₀, hb₀, L₀, hL₀, hDe⟩, hD⟩ := hPq Cq hCq
  have hFA := Sat16Mix.firstAt_atlas S.i7 S.gd S.FI ν hFl.1.1 hlab.1 _ b₀ hb₀ L₀ hL₀ hDe
  have hAl := MixRel22.smallAl_of_lowV fun ε hε =>
    Sat16Mix.exists_lowV_mass S.i7 S.gd S.FI D.Fl Kc (Γm S.I) (Γp S.I) hg hκ S.x₀ hμ herg hsupp
        hdich
      huniq S.osel ν hgoodν hU hheight hFl.1.1 hFl.1 (Sat8Rel.liftTail_stratum hg hκ S.x₀ hμ herg
        hsupp hdich huniq hlen S.I S.FI S.osel ν hU hsys hheight hgoodν D.Fl hFl.2.1 (ℓ + 1) hℓ)
      hdeck hDiag (gap_Γ S.I) hℓ hlab (labelData_of_isLabelling ν hU lab hlab) hlabE Pc
      hPc hOr hOe Bq hSm (hvol.mono fun ζ h hζ j => (h hζ j).1)
      (Sat10Mix.ae_ae_mixEarlier hU hlabE hFl.2.2)
      (Sat10Mix.ae_ae_mixEarlier hU hlabE (Sat8Rel.ae_complete_earlier ν hcomplν)) hε
  have hEF : ∀ (L : ℝ) (hL0 : 0 < L), ∀ᵐ ζ ∂ν, lab ζ ∈ T → ∀ j : ℕ,
      Sat10Inc.EnlFacts (Sat10Inc.enlMix At Pc.D
        (Sat10Mix.DmL Pc.D (Sat10Mix.lineJ Pc S.i7 S.gd) (Sat10Mix.measurable_lineJ Pc S.i7 S.gd)
            Bq)
        (Sat10Inc.measurable_eMix S.gd hlab.1 Pc _ (Sat10Mix.measurable_lineJ Pc S.i7 S.gd)) hL0)
        (Sat10Inc.bwd j (lab ζ)) := fun L hL0 =>
    Sat10Inc.ae_enlFacts_mix S.i7 S.FI D.Fl Kc (Γm S.I) (Γp S.I) hDiag (gap_Γ S.I) hℓ hU hlab
      hlabE hFl.2.2 (by omega) (.of_forall fun ζ hζ => (hSsub hζ).1.1.2)
      (fun j => ae_of_ae_map hlab.1.aemeasurable
        ((Sat10Mix.ae_map_mixEarlier_iff hlab.1).1 hPc j))
      (Sat16Mix.ae_stgPlane_visit S.i7 S.gd S.FI D.Fl Kc (Γm S.I) (Γp S.I) hFl.1.1 hU hlab hlabE
        hDiag (gap_Γ S.I) hFl.2.2 hcomplν hℓ.le fun η hη => (hSsub hη).1.1.2)
      (hvol.mono fun ζ h hζ j => (h hζ j).2)
  obtain ⟨ε₀, εg, hε₀, hεg, hD⟩ := hD hEF
  obtain ⟨Gr⟩ := Sat10Rel.exists_stageGraph_stratum (S.I.relModelInOf S.i7 hdeck hμ herg J) S.FI hg
      hκ
    S.x₀ hsupp hdich huniq hmb ν hνM hU hheight hcomplν hlab hSm s
    (fun η hη => (hSsub hη).1.1.1) (fun η hη => (hSsub hη).1.1.2) hεg
  obtain ⟨Kr₀, hKrR, hKrm, hKrl⟩ := Sat12Com.exists_retReg_atl hg hκ S.P.𝔐 S.x₀ hμ herg hsupp
    hdich huniq ν hνM hU hheight S.gd hΦb hSecR.secReg hcomplν At (fun _ => ⊤) T hε₀
  obtain ⟨c, a, R, δ, pidx, ha, hR0, hδ, hpm, hpf, hGG⟩ := Sat12Mix.gridGiven_mixSkel21 (ν := ν)
    (S := T) (Sat10Top.rsys_lb hg hκ S.P.𝔐 hμ herg) S.i7 hιb At hKrR
  obtain ⟨εb, hεb, hDB⟩ := hD Gr Kr₀ hKrm hKrR hKrl c a R δ pidx ha hR0 hδ hpm hpf
  obtain ⟨δB, hδB, hδε⟩ := Sat14Com.exists_share hεb
  obtain ⟨CrB, hBr⟩ := Sat14Com.exists_goodBridge_stg S.i7 S.gd hg hκ S.x₀ hμ herg hsupp hU
    hsys hheight hdich huniq hlen S.osel hιs hlab hlabE hνM' hcomplν hDiag (gap_Γ S.I) hFl
    hℓ.le (Sat8Rel.stage_dim_le S.I hF.out (fun _ hη => (hSsub hη).1.1.2) hℓ.le) At (fun _ => ⊤)
    hSm (fun η hη => (hSsub hη).1.1.2) hF.out hδB
  obtain ⟨Lq, Kp, Ap, cw, hcw, hDc⟩ := hDB CrB
  refine ⟨At, Lq, Kp, Ap, cw, hcw, fun c₀ cr₀ hc₀ hcr₀ hcc hcrc => ?_⟩
  obtain ⟨Cu, Cw, K, -, -, -, -, hd, εI, Cm, h3, hev⟩ := hDc c₀ cr₀ hc₀ hcr₀ hcc hcrc
  obtain ⟨Bg, h1, h2, e3, e4⟩ := hBr K.dc hd
  have h4 : 2 * Bg.δK < εb := by rw [e4]; exact hδε
  subst e3
  obtain ⟨h₀, j₀, hl⟩ := StageMixRelV9.gb7_loss hνM' hcomplν Bg
    (mul_pos K.hKJ (Real.exp_pos (-Cm))) (one_pos : (0 : ℝ) < 1) h3 h4
  refine ⟨Cu / c₀, Cw / cr₀, fun τ hτ => ?_⟩
  have hexp : ∀ t : ℝ, 0 < t → ∀ᶠ hh : ℕ in atTop, Real.exp (-(12 * (hh : ℝ))) ≤ t := fun t ht =>
    ((Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0 : ℝ) <
          12))).eventually_lt_const
        ht).mono fun _ h => h.le
  obtain ⟨hh, ⟨T', hTq, -, -, -, hTg, -, hcz, hct, hTc, hTcr, hCu, hCw, hLq, hK, hAp⟩, hhh, x1, x2,
      x3⟩ :=
    (hev.and ((eventually_ge_atTop h₀).and ((hexp _ (mul_pos hτ hc₀)).and
      ((hexp _ (mul_pos hτ hcr₀)).and (hexp _ hτ))))).exists
  have hres := mixTail_of T' (τ := τ) hTc hTcr (by rw [hcz]; exact x1) (by rw [hct]; exact x2) x3
    (fun hd Ch => Sat10Mix.exists_lenConst S.I S.FI D.Fl _ hd hg hκ S.x₀ hμ herg hsupp hdich huniq
      S.osel hmb ν hνM hU hheight hFl.1 Ch)
    (Sat15Mix.exists_growC hg hκ S.x₀ hμ herg hsupp hdich huniq hlen S.I S.FI S.osel ν hU hsys
      hheight hgoodν hFl.1 (Sat10Mix.lenIdx_le S.I hℓ) (Sat15Mix.two_iM_le S.I hℓ)) hιs hFA hAl
    ⟨fun ω h j => by
      rw [Sat16Mix.iM_lenIdx S.I hℓ]; exact hGd2 ω h j,
      hTq.trans (Sat16Mix.qnPin_congr S.I S.FI D.Fl (Sat10Mix.lenIdx_succ S.I hℓ).symm _ _)⟩
    (max T'.jl₀ j₀) (le_max_left _ _) (fun j => by
      have h5 := hl hh hhh _ (le_max_right T'.jl₀ j₀) j
      rwa [h1, h2] at h5)
  replace hres := (MixTail.congr_patches hK hAp hLq).1 hres
  rw [hcz, hct, hCu, hCw] at hres
  subst hBq0
  subst hPcE
  exact hres

/-- a full part of the labels gives the same assertion -/
theorem MixForecast.congr_meas {D : S.StageData ν} {hprob : IsProbabilityMeasure ν}
    {lab : unitAreaLocus S.P.A → Measure (unitAreaLocus S.P.A)} {hlab : Measurable lab}
    {T T' : Set (Measure (unitAreaLocus S.P.A))} {h0 : ν (lab ⁻¹' T) ≠ 0}
    {h0' : ν (lab ⁻¹' T') ≠ 0} {s ℓ : ℕ} (h : MixForecast D hprob lab hlab T' h0' s ℓ)
    (e : stageMeas ν lab T' = stageMeas ν lab T) : MixForecast D hprob lab hlab T h0 s ℓ := by
  have key : ∀ (ρ ρ' : Measure (unitAreaLocus S.P.A)) (i1 : IsFiniteMeasure ρ)
      (i2 : IsFiniteMeasure ρ'), ρ' = ρ → ∀
      (At : AtlasData S.I.G lab (Sat8Rel.stgPlane S.i7 S.gd S.FI D.Fl ν lab s ℓ) (1 + s + ℓ))
      (Lq : ℝ) (Kp : ℕ) (Ap : Fin Kp → Set (ELab S.I (1 + s + ℓ))) (c cr τ Cu Cw ε : ℝ),
      MixTail At (fun _ => ⊤) S.gd hlab (Sat14.DlMix S.i7 S.gd S.FI D.Fl D.flag.1.1 ν lab s ℓ)
        (Sat10Mix.measurable_lineJ (Sat14.DlMix S.i7 S.gd S.FI D.Fl D.flag.1.1 ν lab s ℓ) S.i7 S.gd)
        (fun _ => 0) ρ' (ℓ ≠ 0) Lq Ap c cr τ Cu Cw ε →
      MixTail At (fun _ => ⊤) S.gd hlab (Sat14.DlMix S.i7 S.gd S.FI D.Fl D.flag.1.1 ν lab s ℓ)
        (Sat10Mix.measurable_lineJ (Sat14.DlMix S.i7 S.gd S.FI D.Fl D.flag.1.1 ν lab s ℓ) S.i7 S.gd)
        (fun _ => 0) ρ (ℓ ≠ 0) Lq Ap c cr τ Cu Cw ε := by
    rintro ρ _ _ _ rfl _ _ _ _ _ _ _ _ _ _ h
    exact h
  intro ε hε
  obtain ⟨At, Lq, Kp, Ap, cw, hcw, hr⟩ := h ε hε
  refine ⟨At, Lq, Kp, Ap, cw, hcw, fun c cr h1 h2 h3 h4 => ?_⟩
  obtain ⟨Cu, Cw, hr⟩ := hr c cr h1 h2 h3 h4
  exact ⟨Cu, Cw, fun τ hτ => key _ _ _ _ e At Lq Kp Ap c cr τ Cu Cw ε (hr τ hτ)⟩

/-- Lemma 10.2 for a section that is regular for `ν` and the earlier laws -/
theorem lemma_10_2_of_secReg [hprob : IsProbabilityMeasure ν] (h : S.Initial ν)
    (D : S.StageData ν) (hsecR : SecRegAt S.I.G ν)
    {lab : unitAreaLocus S.P.A → Measure (unitAreaLocus S.P.A)} (V : VisitLab D lab) (s ℓ : ℕ)
    (hℓ : ℓ < D.n) {T : Set (Measure (unitAreaLocus S.P.A))} (hTm : MeasurableSet T)
    (hTs : ∀ η ∈ T, D.Exc η ∧ D.dimStab η = s) (hsec : ∀ η ∈ T, D.SecPos ℓ η ∧ D.MixedPos ℓ η)
    (h0 : ν (lab ⁻¹' T) ≠ 0) : MixForecast D hprob lab V.isLab.1 T h0 s ℓ := by
  have := S.coverFacts
  have := S.isProb
  have := Labels.polishSpace_unitAreaLocus (g := g) (κ := κ) (A := S.P.A)
  have hL := labelData_of_isLabelling ν h.uInv lab V.isLab
  have hP : ∀ᵐ z ∂ν, IsProbabilityMeasure (lab z) := V.isLab.2.mono fun z hz => hz.1
  have hfin : ∀ᵐ z ∂ν, IsFiniteMeasure (lab z) := hP.mono fun _ _ => inferInstance
  have hRν := EarlierLaws.ae_rdGood_zero D.flag.2.2
  have hgl := Top38D.ae_map_goodLabels V.isLab.1 hL.bind hfin (hRν.and h.ae_complete)
  obtain ⟨hPc, -, -, -⟩ := Sat14.DlMix_spec S.i7 S.gd S.FI D.Fl D.flag.1.1 (s := s) Kc (Γm S.I)
    (Γp S.I) D.diag (gap_Γ S.I) h.uInv V.earlier D.flag.2.2 h.ae_complete hℓ
  have hDl := Sat10Mix.posStageData_zero S.FI D.Fl Kc (Γm S.I) (Γp S.I) V.isLab.1 hPc
  have hiff := Top38D.ae_map_caseAt_iff_Dpos S.FI D.Fl Kc (Γm S.I) (Γp S.I) S.i7 D.flag.1.1 D.hR57
    (gap_Γ S.I) hgl hℓ hDl
  obtain ⟨T', hT', hTm', hQ, he⟩ := exists_subset_of_ae (ν := ν) V.isLab.1 hTm (hiff.mono
    fun η hη hηT => (hη (hTs η hηT).2 (hsec η hηT).1).2.2 (by
      have h1 : ∀ s', D.dimStab η = s' → S.I.CaseAt (S.I.MixC ((S.I.Dpos S.FI Kc (Γm S.I) (Γp S.I)
          D.Fl s' ℓ η).zetaU η)) η := by
        rintro _ rfl
        exact (hsec η hηT).2
      exact h1 s (hTs η hηT).2))
  have h0' : ν (lab ⁻¹' T') ≠ 0 := by
    rw [measure_congr (eventuallyEqSet_iff.2 he : (lab ⁻¹' T' : Set _) =ᵐ[ν] lab ⁻¹' T)]
    exact h0
  exact (mixForecast_of h D hsecR V hℓ hTm' h0' fun η hη => ⟨⟨hTs η (hT' hη), (hsec η (hT' hη)).1⟩,
    hQ η hη⟩).congr_meas (stageMeas_congr he)

/-- **Lemma 10.2 (Mixed forecast)** (tex 4333–4404): "For every `τ > 0` the tests (eq:mixedtests),
and for `ℓ = 0` also (eq:mixedrow), hold outside arbitrarily small averaged loss."

`ν` satisfies the hypotheses of Theorem 1.10, `lab` labels `ν` and the earlier laws (it exists,
`exists_visitLab`), and `T` is a set of exceptional labels of positive mass with `dim S(η) = s` at
the positive stage `0 ≤ ℓ < n`: the section hypothesis of the stage holds and the identity component
of `J_x` is a line with both projections nonzero (the standing assumptions of Section 10, tex
4084–4100).  The assertion is `MixForecast`, with the tests `MixTestsOK` and the experiments
`MixExp`; its proof takes the records of the stage from the proof of Proposition 10.3
(`Sat22.hgeomMixW`, `Sat18Mix.mixSteps_top`), not the contradiction of that proposition.

**Vacuity.**  By Proposition 10.3 (`prop_10_3`) no such `T` exists for the points of a stratum: the
hypotheses of the lemma contradict each other in the end.  This is how the paper argues (the lemma
is a step of the proof of that proposition); so for a stratum the statement carries no information
beyond Proposition 10.3, only its proof does.

Differences: the loss `ε` is fixed first, then the atlas, the patches and the bound `cw` of the
admissible widths, the widths, the constants implied in `|u| ≪ r_j`, `‖w‖ ≪ t_j`, and then `τ`; only
the side of the row bins ("sufficiently narrow full row bins first when `ℓ > 0`", tex 4343–4344) and
the retained densities depend on `τ`.  The frame and the reference row `x` of the
tests are those of the plaque label read in the patch, which lies on the enlarged section of the
source (a clause of `MixTail`): `x` is the row of the corner of its plaque, not the row of the
source.  The atlas is asserted to exist and is not arbitrary.  The fundamental domain of the section
`M → M̃` is the one chosen for `ν` (`S.atLaw ν`). -/
theorem lemma_10_2 (h : S.Initial ν) (D : (S.atLaw ν).StageData ν)
    {lab : unitAreaLocus (S.atLaw ν).P.A → Measure (unitAreaLocus (S.atLaw ν).P.A)}
    (V : VisitLab (S := S.atLaw ν) D lab) (s ℓ : ℕ) (hℓ : ℓ < D.n)
    {T : Set (Measure (unitAreaLocus (S.atLaw ν).P.A))} (hTm : MeasurableSet T)
    (hTs : ∀ η ∈ T, D.Exc η ∧ D.dimStab η = s) (hsec : ∀ η ∈ T, D.SecPos ℓ η ∧ D.MixedPos ℓ η)
    (h0 : ν (lab ⁻¹' T) ≠ 0) :
    MixForecast (S := S.atLaw ν) D h.atLaw.prob lab V.isLab.1 T h0 s ℓ :=
  lemma_10_2_of_secReg (S := S.atLaw ν) (hprob := h.atLaw.prob) h.atLaw D h.secRegAt V s ℓ hℓ hTm
    hTs hsec h0

end Setting

end Sat21
end RationalBilliards
