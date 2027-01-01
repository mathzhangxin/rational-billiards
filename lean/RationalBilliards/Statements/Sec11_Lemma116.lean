/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec11_Relative.RelativeForecastOnPatches

/-!
# Lemma 11.6 (Relative forecast) for the points of a stratum: the theorem

* `Setting.RelForecast`: the assertion of Lemma 11.6;
* `Setting.lemma_11_6`.

No `sorry`, no axiom of its own.
-/

open MeasureTheory Filter Topology Set Matrix ProbabilityTheory
open scoped ENNReal NNReal MatrixGroups

namespace RationalBilliards
namespace Sat21

open Dynamics Moduli Sat19 Sec13 Thm18 Thm18.StratumInputs Thm18.Cover Thm18.Cover.FlatBundle Top10
  Sat22 Sat10Inc StageCodingV3 StratumCharts GeomAtlas StratumDisc2 Sat14Com Sat8Depth
  StageChartsV2 StratumSkel StratumDisc PatchCharts Sat15Com StageGraphObjs

namespace Setting

variable {g m : ℕ} {κ : Fin m → ℕ} {S : Setting g κ} {ν : Measure (unitAreaLocus S.P.A)}

/-- (D) **the assertion of Lemma 11.6** for a set `T` of labels with `dim S(η) = s`;
`ρ = stageMeas ν lab T` is `ν` conditioned on the labels in `T`.  For every loss `ε > 0` there are a
plaque atlas `At` over the planes `span(x, y, Ê_n, S)` of the stage (`Sat8Rel.stgPlane` at the stage
`n`) and a bound `cw > 0` of the admissible widths, such that for every width `0 < c ≤ cw` ("a
sufficiently small fixed `c`", tex 4785) the forecasts (11.6) hold outside averaged loss `ε`
(`RelTail`, `RelTestsOK`, `RelExp`). -/
def RelForecast (D : S.StageData ν) (hprob : IsProbabilityMeasure ν)
    (lab : unitAreaLocus S.P.A → Measure (unitAreaLocus S.P.A))
    (T : Set (Measure (unitAreaLocus S.P.A))) (h0 : ν (lab ⁻¹' T) ≠ 0) (s : ℕ) : Prop :=
  have : Fact (ν (lab ⁻¹' T) ≠ 0) := ⟨h0⟩
  ∀ ε : ℝ, 0 < ε → ∃ (At : AtlasData S.I.G lab
      (Sat8Rel.stgPlane S.i7 S.gd S.FI D.Fl ν lab s ((S.I.G.V.N - 2) / 2))
        (1 + s + (S.I.G.V.N - 2) / 2)) (cw : ℝ), 0 < cw ∧
    ∀ c : ℝ, 0 < c → c ≤ cw → RelTail At (stageMeas ν lab T) c ε

set_option maxHeartbeats 6400000 in
/-- Lemma 11.6 for a section that is regular for `ν` and the earlier laws -/
theorem lemma_11_6_of_secReg [hprob : IsProbabilityMeasure ν] (h : S.Initial ν)
    (D : S.StageData ν) (hSecR : SecRegAt S.I.G ν)
    {lab : unitAreaLocus S.P.A → Measure (unitAreaLocus S.P.A)} (V : VisitLab D lab) {s : ℕ}
    {T : Set (Measure (unitAreaLocus S.P.A))} (hSm : MeasurableSet T) (h0 : ν (lab ⁻¹' T) ≠ 0)
    (hSsub : T ⊆ {η | ((BackwardMoments.IsExceptional id S.μ η ∧
      S.I.SecAt (S.I.gWpos S.FI D.Fl (S.I.Gd57 S.FI Kc (Γm S.I) (Γp S.I) D.Fl)
        ((S.I.G.V.N - 2) / 2) η) η) ∧
      Module.finrank ℝ (S.I.relStab η) = s) ∧ ¬ S.I.relStab η = S.I.G.V.K}) :
    RelForecast D hprob lab T h0 s := by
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
  have hDiag := D.diag
  have hFl := D.flag
  let J := S.T.J S.hg S.hκ S.hμ.affine S.hμ.ergodic
  -- the inputs of Section 11
  let SI := Sat10Top.starSI S.hg S.hκ S.hμ.affine S.hμ.ergodic S.I
  obtain ⟨C₀, qm, hC₀, hqm, hCz⟩ := Sat10Top.starSI_Cz_le S.hg S.hκ S.hμ.affine S.hμ.ergodic S.I
  obtain ⟨C₁, hC₁⟩ := Sat10Top.relArel_bound S.hg S.hκ S.hμ.affine S.hμ.ergodic S.I
  have HL : RelFlat.L114 (relWalkPin hg hκ S.P.𝔐 S.x₀ ν hheight S.I S.FI SI)
      (S.I.Λ ((S.I.G.V.N - 2) / 2)) :=
    S.relL114 (fun a => (hheight a.1 a.2).choose) (fun a => (hheight a.1 a.2).choose_spec.1)
  have HA := relTailsUp_stratum hg hκ S.x₀ hμ herg hsupp hdich huniq hlen S.I S.FI S.osel ν hU
    hsys hheight hgoodν
  have hℓsys := Sat10Top.ofReal_exp_logSys_le S.P.𝔐 (p := 3 / 2) (by norm_num)
  have HU := Sat10Top.shearTailU S.I ν hgoodν
    (measurable_const.add (S.P.𝔐.lowerSemicontinuous_sysInv S.hg S.hκ (by norm_num)).measurable)
    (Sat10Top.integral_one_add ν hsys) (Sat10Top.logSys S.P.𝔐) hℓsys zero_le_two hC₁
  have HS := RelPrefix58.relPrefixTail_stratum S.I S.FI D.Fl hg hκ S.x₀ hμ herg hsupp hdich huniq
    hlen S.osel ν hU hsys hheight hgoodν hFl.1
  obtain ⟨Ech, hE1, -, hR⟩ := hgeomRelW hg hκ S.P.𝔐 S.x₀ S.μ hμ herg hsupp ν hνM hU hheight S.I S.i7
    hmb hdeck J hιs S.spare S.FI Kc S.gd SI hSecR hΦb hιb
  intro bud hbud
  obtain ⟨B', q, hBq⟩ := hR HL HA HU hνM' hcomplν lab hlab hlabE D.Fl hFl HS s T hSm hSsub hF 0
    (by rw [hE1, measure_univ]; exact one_ne_zero) 1 one_pos
  obtain ⟨εb₀, hεp, hεb₀, hCrD⟩ := hBq bud hbud
  obtain ⟨Cr, hCr⟩ := Sat13Rel.exists_regCpt hg hκ S.P.𝔐 S.x₀ hμ herg hdich huniq ν hνM hνM' hU
    hheight hSecR.secReg lab T (ENNReal.div_pos (tsub_pos_of_lt hεb₀).ne'
      (by norm_num : (6 : ℝ≥0∞) ≠ ⊤)).ne'
  obtain ⟨At, ⟨b₀, hb₀, L, hL, hD⟩, hLA⟩ := hCrD Cr hCr
  have hna : Sat7Rel.SecNoAtom At.toLabelAtlasL.toPlaqueAtlas (stageMeas ν lab T) :=
    hD ▸ Sat8Rel.secNoAtom_stageAtlas S.i7 S.gd S.FI ν hFl.1.1 hU hlab hlabE Kc (Γm S.I) (Γp S.I)
      hDiag (gap_Γ S.I) hFl.2.2 hgoodν hcomplν le_rfl _ hSm
      (fun _ hη => (hSsub hη).1.2) b₀ hb₀ L hL _
  have hr1 := CocyclePinS.one_le_r_of_relStab_ne S.I ν lab T (fun _ hη => (hSsub hη).2) hF.out
  have VP := Sat10Top.visitPrem hg hκ S.x₀ hμ herg hsupp hdich huniq hlen S.I S.FI S.osel ν hU hsys
    hheight hgoodν (by omega) D.Fl hFl.2.1 (relWalkPin hg hκ S.P.𝔐 S.x₀ ν hheight S.I S.FI SI)
    (basePin hg hκ S.P.𝔐 S.x₀ ν hU hheight S.I S.FI SI) rfl (Sat10Top.logSys S.P.𝔐)
    (Sat10Top.measurable_logSys_smul S.hg S.hκ S.P.𝔐) hℓsys hC₀ hqm hCz
  obtain ⟨hq1, hEe, hHr⟩ := hLA hna VP hDiag
  obtain ⟨δB, hδB, hδε⟩ := Sat14Com.exists_share hεp
  have hstg := Sat8Rel.stage_dim_le S.I hF.out (fun _ hη => (hSsub hη).1.2) le_rfl
  obtain ⟨CrB, hBr⟩ := Sat14Com.exists_goodBridge_stg S.i7 S.gd hg hκ S.x₀ hμ herg hsupp hU
    hsys hheight hdich huniq hlen S.osel hιs hlab hlabE hνM' hcomplν hDiag (gap_Γ S.I) hFl
    le_rfl hstg At (fun _ => ⊤) hSm (fun η hη => (hSsub hη).1.2) hF.out hδB
  obtain ⟨hFc, hTail⟩ :=
    hgeomRel_tailW hg hκ S.P.𝔐 S.x₀ S.μ hμ herg hsupp ν hνM hU hheight hdich huniq S.I S.i7 hmb
        hdeck
      J S.FI S.osel Kc S.gd hΦb Ech SI HL HA HU hνM' hcomplν lab hlab hlabE D.Fl hFl HS s T hSm
          hSsub
      0 hEe 1 B' one_pos q hq1 bud At hna VP εb₀ hεb₀ Cr hCr hDiag hιb hSecR.secReg
      (Sat14Rel.firstY_atlas S.i7 S.gd S.FI ν hFl.1.1 hU hlabE hlab Kc (Γm S.I) (Γp S.I) hDiag
        (gap_Γ S.I) hFl.2.2 hcomplν hSm (fun _ hη => (hSsub hη).1.2) le_rfl _ b₀ hb₀ L hL
        _ hD)
  obtain ⟨cw, hcw, hHw⟩ := hHr hFc
  refine ⟨At, cw, hcw, fun c hc hcc => ?_⟩
  obtain ⟨PD, pidx, δ, -, hfin, hT, hPc, K, hd, Cz, Gs, hGR, hev⟩ := hTail c
      (fun Kr L Gs a1 a2 a3 Cx Cy a4 a5 a6 cI a7 cG aG RG δ pidx a8 a9 a10 a11 a12 => by
        obtain ⟨PD, c1, εg, εS, c2, c3, H⟩ := hHw c hc hcc Kr L Gs a1 a2 a3 Cx Cy a4 a5 a6 cI a7
          cG aG RG δ pidx a8 a9 a10 a11 a12
        refine ⟨PD, c1, εg, εS, c2, c3, fun CS Cl d1 d2 Gr Kr₂ L₂ d3 d4 Cy₂ d5 d6 => ?_⟩
        obtain ⟨K, k1, k2, k3, hd, εI, Cm, k4, hev⟩ :=
          H CS Cl d1 d2 Gr Kr₂ L₂ d3 d4 Cy₂ d5 d6 CrB
        obtain ⟨Bg, b1, b2, e3, e4⟩ := hBr K hd
        rw [← e3] at hev
        exact ⟨K, k1, k2, k3, hd, Bg, εI, Cm, b1, b2, k4, by rw [e4]; exact hδε, hev⟩)
  -- the patch index is measurable: it is the second entry of the index of the code
  have hpix : Measurable pidx := by
    have e : pidx = fun a => (Nat.unpair (PD.C.pidx (0, a))).2 := by
      funext a
      rw [hT.hpix (0, a), Nat.unpair_pair]
    rw [e]
    exact (Measurable.of_discrete (f := fun n : ℕ => (Nat.unpair n).2)).comp
      (PD.C.hpidx.comp (measurable_const.prodMk measurable_id))
  obtain ⟨Np, hNp⟩ := hfin.bddAbove
  have hNp' : ∀ a, pidx a < Np + 1 := fun a => Nat.lt_succ_of_le (hNp ⟨a, rfl⟩)
  -- `dim Q = dim K - s` at the visits
  have hdim : ∀ᵐ ω ∂(stageMeas ν lab T), ∀ j : ℕ, PlaqueAtlasT.earlyPt (atlT At) j ω ∈
      PlaqueAtlasT.hitReg (atlT At) j → Module.finrank ℝ (relQnat S.I.G (atlT At) hd
        (PlaqueAtlasT.earlyPt (atlT At) j ω).1) = Module.finrank ℝ S.I.G.V.K - s := by
    filter_upwards [ae_stageMeas_of_ae ν (S := T) (lab := lab)
      (Sat14Rel.ae_plnSet S.i7 S.gd S.FI ν hFl.1.1 hU hlabE hlab Kc (Γm S.I) (Γp S.I) hDiag
        (gap_Γ S.I) hFl.2.2 hgoodν hcomplν (s := s) hstg At fun _ => ⊤),
      ae_stageMeas_lab_mem ν hlab.1 hSm] with ω h1 h2 j hj
    have hrl := h1 (hSsub h2).1.2 j hj
    have k1 := StageGraphObjs.finrank_relQnat S.I.G (atlT At) hd
      (PlaqueAtlasT.earlyPt (atlT At) j ω).1
    have k2 := hrl.finrank_inf (CocyclePinS.canonFrames_hPSi S.I S.FI D.Fl _) hd
    have k3 : Module.finrank ℝ (StageGraphObjs.colSp (StageGoodBlocks.coneMatK S.I.G (atlT At) hd
      (PlaqueAtlasT.earlyPt (atlT At) j ω).1) ⊓ StageGraphObjs.Kc S.I.G hd :
        Submodule ℝ (StageRelV6.En K.d)) = s := k2
    omega
  rw [hE1] at hev
  subst hPc
  exact relTail_of hFc PD hpix hNp' hT hGR hdim hev

/-- **Lemma 11.6 (Relative forecast)** (tex 4817–4824).

"For every `τ > 0`, outside arbitrarily small averaged loss there is `w ∈ Q` with `‖w‖ ≪ cd` such
that, with `φ = Ω(·, y)|_D`, `‖[H]_{V/D} - φ ⊗ [w]_{V/D}‖ ≤ τ c d`, `dist(y' - y, Ê_n + S) ≤ τ`."

`ν` satisfies the hypotheses of Theorem 1.10, `lab` labels `ν` and the earlier laws (it exists,
`exists_visitLab`), and `T` is a set of exceptional labels of positive mass with `dim S(η) = s`,
with section volume at the stage `D = span(x, y, Ê_n, S)` and `S(η) ≠ K`: the standing assumptions
of Section 11 (tex 4503–4512).  The assertion is `RelForecast`, with the tests `RelTestsOK` and the
experiments `RelExp`; its proof takes the records of the stage from the proof of Proposition 11.1
(`Sat22.hgeomRelW`, `Sat22.hgeomRel_tailW`), not the contradiction of that proposition.

**Vacuity.**  By Proposition 11.1 (`prop_11_1`) no such `T` exists for the points of a stratum: the
hypotheses of the lemma contradict each other in the end.  This is how the paper argues (the lemma
is a step of the proof of that proposition); so for a stratum the statement carries no information
beyond Proposition 11.1, only its proof does.

Differences: the loss `ε` is fixed first, then the atlas and a bound `cw` of the widths; then every
width `0 < c ≤ cw` ("a sufficiently small fixed `c`"); then the patches and the constant `C_z`
implied in `‖w‖ ≪ cd`, which may depend on `c`; and then `τ`, on which only the retained densities
depend. `Q` is the
orthogonal complement of `D ∩ K` in `K`, and `V/D` has the norm of the orthogonal complement of `D`.
`Ê_n + S` is stated as the radical of `Ω` on `D`, which is what it is by tex 4911–4917.  The atlas
is asserted to exist and is not arbitrary.  The rows `y`, `y'` of
the tests are those of the corners of the plaques of the two labels (`labRow`).  The
fundamental domain of the section `M → M̃` is the one chosen for `ν` (`S.atLaw ν`). -/
theorem lemma_11_6 (h : S.Initial ν) (D : (S.atLaw ν).StageData ν)
    {lab : unitAreaLocus (S.atLaw ν).P.A → Measure (unitAreaLocus (S.atLaw ν).P.A)}
    (V : VisitLab (S := S.atLaw ν) D lab) (s : ℕ)
    {T : Set (Measure (unitAreaLocus (S.atLaw ν).P.A))} (hTm : MeasurableSet T)
    (hTs : ∀ η ∈ T, D.Exc η ∧ D.dimStab η = s)
    (hsec : ∀ η ∈ T, D.SecPos D.n η ∧ (S.atLaw ν).I.relStab η ≠ (S.atLaw ν).I.G.V.K)
    (h0 : ν (lab ⁻¹' T) ≠ 0) :
    RelForecast (S := S.atLaw ν) D h.atLaw.prob lab T h0 s :=
  lemma_11_6_of_secReg (S := S.atLaw ν) (hprob := h.atLaw.prob) h.atLaw D h.secRegAt V hTm h0
    fun η hη => ⟨⟨⟨(hTs η hη).1, (hsec η hη).1⟩, (hTs η hη).2⟩, (hsec η hη).2⟩

end Setting

end Sat21
end RationalBilliards
