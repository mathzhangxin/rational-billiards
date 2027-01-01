/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec09_Counting.ForecastFromLoss
import RationalBilliards.Sec12_Closing.StageStatements

/-!
# Lemma 8.8 at a positive discrete stage

`Setting.forecast_pos`: `Setting.Forecast` at a set of labels at which the stage is discrete, from
the records constructed in the proof of Proposition 9.8 (`Sat22.hgeomW`, `Sat17Com.closeStepPos`)
with the choices of `Sat8Cert` (its text, by script).

No `sorry`, no axiom.
-/

open MeasureTheory Filter Topology Set Matrix ProbabilityTheory
open scoped ENNReal NNReal MatrixGroups

namespace RationalBilliards
namespace Sat21

open Dynamics Moduli Sat19 Sec13 Thm18 Thm18.StratumInputs Thm18.Cover Thm18.Cover.FlatBundle Top10
  Sat22 Sat10Inc StageCodingV3 StratumCharts GeomAtlas StratumDisc2 Sat14Com Sat8Depth
  StageChartsV2 StratumSkel StratumDisc PatchCharts DiscreteBuilder21 DiscreteBuilder24 Sat15Disc
  Sat15Com ChartRestStage Sat14Disc DiscreteBuilder22 DiscreteBuilder23 StageTestsV4 Sat10Len
  DiscreteLoss DiscreteAssembly

namespace Setting

variable {g m : ℕ} {κ : Fin m → ℕ} {S : Setting g κ} {ν : Measure (unitAreaLocus S.P.A)}

/-- the comparison of the depth of a stage with `-log D_j` in Hodge norms -/
theorem depth_compare [IsProbabilityMeasure ν] (_h : S.Initial ν) (D : S.StageData ν)
    {lab : unitAreaLocus S.P.A → Measure (unitAreaLocus S.P.A)}
    {Wst : Measure (unitAreaLocus S.P.A) → S.I.G.Cmp → Submodule ℝ (Fin (S.I.G.V.dV - 1) → ℝ)}
    {p : ℕ} {At : AtlasData S.I.G lab Wst p} {T : Set (Measure (unitAreaLocus S.P.A))}
    [Fact (ν (lab ⁻¹' T) ≠ 0)] {r : ℕ} (hr : r + 1 ≤ S.dimB)
    {Kr : Set ((ℕ × (atlT At).𝒜) × (Fin p → ℝ))}
    (DL : FlagLabelIn S.I S.FI (D.Fl r (Nat.le_of_succ_le hr)) (D.Fl (r + 1) hr) (atlT At) Kr)
    {W : ℕ → unitAreaLocus S.P.A → ℝ}
    (hterm : ∀ j, 1 ≤ j → ∀ ω ∈ (DL.depth D.flag.1).L.H j,
      W j ω = (j : ℝ) - DL.tF ω + (DL.depth D.flag.1).L.flatLog j ω)
    (hDH : ∀ᵐ ω ∂ν, lab ω ∈ T → ∀ j, ω ∈ DL.H j) (hLD : LabelData ν lab) (hTm : MeasurableSet T)
    {C₀ : Set (unitAreaLocus S.P.A)} {Cst : ℝ≥0} (hCst : NormBd DL C₀ Cst) :
    ∃ c : ℝ, ∀ᵐ Y ∂(stageMeas ν lab T), ∀ j : ℕ, 1 ≤ j →
      SL2.aSL (-(j : ℝ)) • Y ∈ C₀ → |W j Y - D.hodgeDepth hr j Y| ≤ c := by
  refine ⟨(DL.depth D.flag.1).Ct + Cst, ?_⟩
  filter_upwards [ae_stageMeas_of_ae ν hDH, ae_stageMeas_lab_mem ν hLD.meas hTm] with Y h1 h2 j hj
    hY
  have h3 := hterm j hj Y (h1 h2 j)
  have h4 := (hCst j Y (h1 h2 j) hY).1
  have h5 := (DL.depth D.flag.1).hCt Y
  obtain ⟨p1, p2⟩ := DL.hpos j Y (h1 h2 j)
  have h6 : D.hodgeDepth hr j Y = j - Real.log (eucl (S.I.wCan S.FI
      (D.Fl r (Nat.le_of_succ_le hr)) (D.Fl (r + 1) hr) (τB S.FI Y))) +
        hodLog S.I S.FI (D.Fl r (Nat.le_of_succ_le hr)) (D.Fl (r + 1) hr) j Y := by
    unfold StageData.hodgeDepth Disc38Mesh.stageDepthP Disc38Mesh.paperDepth hodLog
    rw [Real.log_div p1.ne' p2.ne']
    ring
  rw [h3, h6]
  have h7 : (DL.depth D.flag.1).L.flatLog j Y = Real.log |DL.ln
    (PlaqueAtlasT.earlyPt (atlT At) j Y).1 ⬝ᵥ flatRep S.I S.FI
      (D.Fl r (Nat.le_of_succ_le hr)) (D.Fl (r + 1) hr) j Y| := rfl
  have h8 : (DL.depth D.flag.1).tF Y = DL.tF Y := rfl
  rw [← h7] at h4
  rw [h8] at h5
  rw [abs_le] at h4 h5 ⊢
  constructor <;> linarith [h4.1, h4.2, h5.1, h5.2]

/-- the unit vectors of a flag label record are those of the lines `F_j ∩ G_j^⊥` -/
theorem isLine_of_flagLabel [IsProbabilityMeasure ν] (D : S.StageData ν)
    {lab : unitAreaLocus S.P.A → Measure (unitAreaLocus S.P.A)}
    {Wst : Measure (unitAreaLocus S.P.A) → S.I.G.Cmp → Submodule ℝ (Fin (S.I.G.V.dV - 1) → ℝ)}
    {p : ℕ} {At : AtlasData S.I.G lab Wst p} {T : Set (Measure (unitAreaLocus S.P.A))}
    [Fact (ν (lab ⁻¹' T) ≠ 0)] {r : ℕ} (hr : r + 1 ≤ S.dimB)
    {Kr : Set ((ℕ × (atlT At).𝒜) × (Fin p → ℝ))}
    (DL : FlagLabelIn S.I S.FI (D.Fl r (Nat.le_of_succ_le hr)) (D.Fl (r + 1) hr) (atlT At) Kr)
    (hDH : ∀ᵐ ω ∂ν, lab ω ∈ T → ∀ j, ω ∈ DL.H j) (hLD : LabelData ν lab) (hTm : MeasurableSet T) :
    IsLine D (stageMeas ν lab T) hr At DL.ln := by
  filter_upwards [ae_stageMeas_of_ae ν hDH, ae_stageMeas_lab_mem ν hLD.meas hTm] with Y h1 h2 j
  exact ⟨DL.hln1 j Y (h1 h2 j), _, DL.hlnG j Y (h1 h2 j), DL.hGp j Y (h1 h2 j),
    DL.hFp j Y (h1 h2 j)⟩

/-- the tolerances `e^{-10h}`, `e^{-6h}` are below `τ` for all large `h` -/
theorem exp_small {τ : ℝ} (hτ : 0 < τ) : ∀ᶠ h : ℕ in atTop,
    Real.exp (-(10 * (h : ℝ))) ≤ τ ∧ Real.exp (-(6 * (h : ℝ))) ≤ τ := by
  have h1 : ∀ a : ℝ, 0 < a → ∀ᶠ h : ℕ in atTop, Real.exp (-(a * (h : ℝ))) ≤ τ := fun a ha =>
    ((Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_natCast_atTop_atTop.const_mul_atTop ha)).eventually_lt_const hτ).mono
        fun _ h => h.le
  exact (h1 10 (by norm_num)).and (h1 6 (by norm_num))

set_option maxHeartbeats 6400000 in
/-- `Forecast` at a positive discrete stage, for a section that is regular for `ν` and the earlier
laws -/
theorem forecast_pos [hprob : IsProbabilityMeasure ν] (h : S.Initial ν) (D : S.StageData ν)
    (hSecR : SecRegAt S.I.G ν) {lab : unitAreaLocus S.P.A → Measure (unitAreaLocus S.P.A)}
    (V : VisitLab D lab) {s ℓ : ℕ} (hℓ : ℓ < (S.I.G.V.N - 2) / 2)
    {T : Set (Measure (unitAreaLocus S.P.A))} (hSm : MeasurableSet T)
    [hF : Fact (ν (lab ⁻¹' T) ≠ 0)]
    (hSS : T ⊆ {η | (S.I.ExS s η ∧
      S.I.SecAt (S.I.gWpos S.FI D.Fl (S.I.Gd57 S.FI Kc (Γm S.I) (Γp S.I) D.Fl) ℓ η) η) ∧
      S.I.CaseAt (S.I.DiscC (((Sat13Disc.DlPos S.i7 S.gd S.FI D.Fl D.flag.1.1 ν lab s ℓ).D
        η).zetaU η)) η})
    (At₀ : AtlasData S.I.G lab (Sat8Rel.stgPlane S.i7 S.gd S.FI D.Fl ν lab s ℓ) (1 + s + ℓ)) :
    Forecast D (stageMeas ν lab T) (S.I.rkP_succ_le hℓ) (Sat16Disc.towardY S.gd At₀
      (Fin.cast (Nat.sub_add_cancel (by omega : 1 ≤ 1 + s + ℓ)) 0)) (Sat13Disc.qB (S.I.G.V.r - s))
        (ℓ = 0) := by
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
  have hDiag : ∀ Fl, FlagE S.I S.FI ν Kc (Γm S.I) (Γp S.I) Fl →
      FlagFlow.DiagCharts S.I S.FI Fl Kc (Γm S.I) (Γp S.I) := fun Fl _ =>
    Sat6.diagCharts S.I S.i7 S.FI S.deckPerm Fl Kc (Kc_spec (g := g) (κ := κ)).1
      (Kc_spec (g := g) (κ := κ)).2 (Γm S.I) (Γp S.I)
  have hLD := labelData_of_isLabelling ν hU lab hlab
  have hgoodL : ∀ᵐ z ∂ν, ∀ᵐ x ∂(lab z), x ∈ S.I.G.good :=
    ae_ae_of_bind ν lab hlab.1 hLD.bind hgoodν
  have hlg := S.I.ae_label_good_complete hg hκ S.x₀ hμ herg hsupp hdich huniq hlen hmb S.FI S.osel
    hrow ν hνM hU hsys hheight
  have hc : ∀ lab, IsLabelling ν lab →
      ∀ᵐ z ∂ν, ∀ᵐ q ∂(S.I.G.lift (lab z)), S.I.G.comp q ∈ S.I.G.completeC := by
    intro lab hlab
    filter_upwards [hlg lab hlab] with z hz
    exact S.I.ae_lift_of_ae (lab z) hz.2
  have hlf : ∀ lab, IsLabelling ν lab → ∀ᵐ z ∂ν, BackwardMoments.IsExceptional id S.μ (lab z) →
      StageRelV7.RelLabelFacts S.I (lab z) := by
    intro lab hlab
    filter_upwards [hlg lab hlab, hlab.2] with z hz hl hex
    exact ⟨hl.1, hl.2.1, hz.1, hz.2, hex⟩
  have hgen := fun lab (hlab : IsLabelling ν lab) => LabelGenFlags.ae_hgen_of_top17 hg hκ S.x₀ hμ
    herg hsupp ν hνM hU hheight hdich huniq S.I hmb S.FI lab hlab
  have htight : ∀ Fl, S.I.IsCanonFlag S.FI ν Fl → ∀ {r : ℕ} (hr1 : r + 1 ≤ S.I.G.V.N - 2)
      (lab : unitAreaLocus S.P.A → Measure (unitAreaLocus S.P.A))
      (T : Set (Measure (unitAreaLocus S.P.A))),
      ν (lab ⁻¹' T) ≠ 0 → StageChartsV2.TightSeq (stageMeas ν lab T) (S.I.qnPin S.FI Fl hr1) :=
    fun Fl hFl r hr1 lab T h0 => S.I.tightSeq_qnPin_any S.FI hg hκ S.x₀ hμ herg hsupp hdich huniq
      S.osel hmb ν hνM hU hheight Fl hFl hr1 lab T h0
  obtain ⟨κr, hκr, hYν⟩ := Sat6L717.ae_yperpRate_of_inputs S.I hg hκ S.x₀ hμ herg hsupp hdich huniq
    hlen hmb S.FI S.osel hrow ν hνM hU hsys hheight
  have hR : ∀ z ∈ S.I.G.V.K, Nonempty (S.I.G.RelTransDomain z) :=
    fun z hz => ⟨(S.T.J S.hg S.hκ S.hμ.affine S.hμ.ergodic).toDomain ⟨z, hz⟩⟩
  have hLL : Sat6L717.LeafLebesgue S.I :=
    Sat7.leafLebesgue_of_affine S.hμ.affine (Sat8.locPlaque S.T.C.G)
  obtain ⟨δy₀, cy, Cy₀, hY₁⟩ := Sat14Disc.exists_yperp_tail S.I hg hκ S.x₀ hμ herg hsupp hdich huniq
    hlen hmb S.FI S.osel ν hνM hU hsys hheight
  obtain ⟨δy, hδ1, hY₀⟩ := hY₁.exists_le_one
  have hgeomD := hgeomW hg hκ S.x₀ hμ herg hsupp hdich huniq hlen S.I S.FI S.osel hrow S.i7 S.gd hιs
    hΦb hιb ν hU hsys hheight hgoodν hSecR Kc hDiag hdeck hmb ⟨Sat17Com.closeStepPos hg hκ S.x₀ hμ
      herg hsupp hdich huniq hlen S.I S.FI S.osel hrow S.i7 S.gd ν hU hsys hheight hgoodν Kc hDiag⟩
    hνM' hcomplν δy cy Cy₀ hY₀ lab hlab hlabE D.Fl D.flag s ℓ hℓ
  obtain ⟨B', q, hBq⟩ := hgeomD T hSm hSS hF 1 one_pos
  intro bud hbud
  obtain ⟨η₀, hη₀, hPq⟩ := hBq bud hbud
  obtain ⟨Cq, hCq⟩ := htight D.Fl D.flag.1 (S.I.rkP_succ_le hℓ) lab T hF.out η₀ hη₀
  obtain ⟨At, hAt, hKr⟩ := hPq Cq hCq At₀
  rw [← hAt]
  have hpp := At.plaqueProper hΦb S.gd.sec_bdd fun _ => ⊤
  obtain ⟨Kr, hKrR, hKrm, hKrl⟩ := Sat12Com.exists_retReg_stage hg hκ S.P.𝔐 S.x₀ hμ herg hsupp hdich
    huniq ν hνM hU hheight hcomplν hSecR.secReg (atlT At) hpp lab T
    (ENNReal.ofReal_pos.2 (by positivity : 0 < bud / 8)).ne'
  -- the depth from the flat norms of the stage (`Sat8Depth.exists_depth_stage`)
  obtain ⟨cG, aG, RG, δG, pG, haG, hδG, hpGm, hpGf, hGF⟩ := Sat12Disc.exists_gridFacts (ν := ν)
    (S := T) (Sat10Top.rsys_lb hg hκ S.P.𝔐 hμ herg) S.i7 hιb At hKrR
  -- Lemma 7.4 at the labels of every visit, and with it the incidence inputs of Lemma 9.2
  obtain ⟨Rb, hRb0, hRb⟩ := Sat12Disc.exists_rowBd hKrR
  have hpV : 1 + s + ℓ ≤ S.I.G.V.dV - 1 :=
    Sat8Rel.stage_dim_le S.I hF.out (fun η hη => (hSS hη).1.1.2) hℓ.le
  -- the facts at the visits, for the atlas over the canonical planes
  have hPlA := fun At' => Sat17Disc.stagePl_pos S.i7 S.gd hpV At' (fun _ => ⊤) D.flag.1.1 hU hlab
      hlabE
    hνM' hcomplν D.diag (gap_Γ S.I) D.flag.2.2 hℓ.le hSm (fun η hη => (hSS hη).1.1.2)
    (fun η hη => (hSS hη).1.2)
  have hPl := hPlA At
  -- the used labels of the patch index
  have hlblS := Sat6Labels.hlblS_of_earlier (Wf := fun _ => ⊤) hlab hlabE At.toLabelAtlasL
  obtain ⟨𝒢, hUs, hVs⟩ := Sat15Disc.exists_used (P := Sat10Inc.atl At fun _ => ⊤)
    (lbl := ChartRestStage.lblR_of_atlas At.toLabelAtlasL) (lab := lab)
    (Sat17Disc.ae_lab_pos_pl S.i7 At _ hlab hlabE hνM' hcomplν D.diag (gap_Γ S.I) D.flag hℓ hSm
      (fun η hη => (hSS hη).1.1.2) hPl (hlblS := hlblS))
    (ae_stageMeas_of_ae ν hlblS)
  obtain ⟨Ct, hCt, hCtg, hDL⟩ := hKr Kr hKrm hKrR cG aG RG δG pG haG hδG hpGm hpGf 𝒢 hUs hVs
  have hfacts := hPl.facts
  obtain ⟨κi, hIF⟩ := Sat12Disc.exists_incFacts S.i7 S.gd hιb At hfacts hKrR hCt hCtg
  obtain ⟨DL₀, hDH₀⟩ := Sat17Disc.exists_flagLabel_pos_pl S.i7 S.gd S.FI D.Fl Kc (Γm S.I) (Γp S.I)
      hg hκ S.x₀
      At _
      hU
    hheight hlab hlabE hνM' hcomplν D.diag (gap_Γ S.I) D.flag hℓ
    (fun η hη => (hSS hη).1.1.2) hPl hSm hKrR
  -- the terminal norm that the prover has named
  obtain ⟨tF, htN, hDL⟩ := hDL κi
  obtain ⟨DL, hDt, hDH⟩ := DL₀.exists_withTerm htN
    (Q := fun H => ∀ᵐ ω ∂ν, lab ω ∈ T → ∀ j, ω ∈ H j) hDH₀
  obtain ⟨Cst, hCst⟩ := Sat14Disc.exists_normFun S.gd D.flag.1.2.1 DL
  obtain ⟨Cen, hCen⟩ := Sat14Disc.exists_endFun S.gd (Sat10Top.rsys_lb hg hκ S.P.𝔐 hμ herg)
    D.flag.1.2.1 DL
  have hDD := hDL DL hDt hDH Cst hCst Cen hCen
  obtain ⟨W, hWD⟩ := (DL.depth D.flag.1).exists_isDepth (D.flag.1.1 _ _) (D.flag.1.1 _ _)
  have hWm := hWD.flat.hW
  -- the step of the depth at the retained visits (tex 3906, 3929)
  obtain ⟨cW, hcW, hdep⟩ := Sat12Disc.exists_depth_step2 S.gd (Sat10Top.rsys_lb hg hκ S.P.𝔐 hμ herg)
    hKrR.retBase DL (D.flag.1.1 _ _) (D.flag.1.1 _ _) (D.flag.1.2.1 _ _) (D.flag.1.2.1 _ _) hWD
  -- the bridge of Lemma 4.2 on the stage
  obtain ⟨εb, εκ, hεb, hεκ, hDB⟩ := hDD W hWD cW Rb hcW hRb0
  -- the lifts of the absolute planes are tight along the visits
  obtain ⟨κ₂, hκ₂, RLf, hRfm, hRfl, hRfb⟩ := Sat17Disc.exists_lowSet_pos_pl hιs S.i7 At (fun _ => ⊤)
    (Sat8Rel.liftTail_stratum hg hκ S.x₀ hμ herg hsupp hdich huniq hlen S.I S.FI S.osel ν hU hsys
      hheight
      hgoodν D.Fl D.flag.2.1 ℓ hℓ.le) hgoodν hlab hlabE hνM' hcomplν D.diag (gap_Γ S.I) D.flag hℓ
    hSm (fun η hη => (hSS hη).1.1.2) hPl hKrR hεκ.ne'
  obtain ⟨δB, hδB, hδε⟩ := Sat14Com.exists_share hεb
  obtain ⟨CrB, hBr⟩ := Sat17Disc.exists_goodBridge_pos_pl S.i7 S.gd hg hκ S.x₀ hμ herg hsupp hU
    hsys hheight hdich huniq hlen S.osel hιs hlab hlabE hνM' hcomplν D.diag (gap_Γ S.I) D.flag
    hℓ.le At (fun _ => ⊤) hSm (fun η hη => (hSS hη).1.1.2) hPl hF.out hδB
  obtain ⟨K, hKm, hKB, hKq, hKC, hKa, hKR, hd, εI, h3, hκi, hεγ, cw, Kp, n₁, Ap, pix, hcw, hev⟩ :=
    hDB CrB κ₂ RLf hκ₂ hRfm hRfl
  obtain ⟨Bg, h1, h2, e3, e4⟩ := hBr K hd
  have h4 : 2 * Bg.δK < εb := by rw [e4]; exact hδε
  subst e3
  refine ⟨W, hWm, DL.ln, fun C₀ hC₀ => depth_compare h D (S.I.rkP_succ_le hℓ) DL hWD.term hDH
    hLD hSm (hCst C₀ hC₀), isLine_of_flagLabel D (S.I.rkP_succ_le hℓ) DL hDH hLD hSm,
    max (2 / cy.1) (3 / δy.1) + 1, Kp, n₁, Ap, pix, fun _ => 0, cw,
    (add_pos ((div_pos three_pos δy.2).trans_le (le_max_right _ _)) one_pos), hcw,
    fun c₀ cr₀ hc₀ hcr₀ hcc hcrc τ hτ => ?_⟩
  obtain ⟨hh, ⟨Wl, γL, εL, hγL, hεL, hX⟩, hcore, hexp⟩ := ((hev c₀ cr₀ hc₀ hcr₀ hcc hcrc).and
    ((core24_ev (Dl := (Sat13Disc.DlPos S.i7 S.gd S.FI D.Fl D.flag.1.1 ν lab s ℓ).D)
      (lamB := S.I.Λ ℓ) (lamI := S.I.Λ ℓ) Bg
      (by rw [h1]) (by rw [h2]) rfl one_pos h3 h4 hKrl hR hdeck hμ herg
      (Eventually.of_forall fun z hz => (hSS hz).1.2) ((hc lab hlab).mono fun _ h _ => h)
      ((hlf lab hlab).mono fun z h hz => h (hSS hz).1.1.1) (hgen lab hlab)
      (fun η hη => (hSS hη).2)).and (exp_small hτ))).exists
  -- the late visits
  obtain ⟨jL, RmL, hLt, hGy⟩ := Sat14Disc.exists_lateSet_gy hg hκ S.x₀ hμ herg hsupp hdich huniq
      S.osel
    hmb ν hνM hU hheight D.flag.1 lab T hF.out hKrm DL hWm hWD.cmp
    (fun _ => Disc38Mesh.Λ_rkP_succ_sub_neg S.I hℓ) hh c₀ hcr₀ Wl hγL hεL
  obtain ⟨Sc, hpx, hBs, hRL, hRlo, hj₀L, hRm, hCh⟩ := hX jL RmL hLt hGy
  -- the chart record is supplied by the existence lemma
  obtain ⟨CI, hCI⟩ := Sat7DiscChart.exists_isRec S.I S.FI hg hκ S.x₀ hμ hsupp hmb ν hνM hcomplν hU
    hheight D.Fl D.flag.1 (S.I.rkP_succ_le hℓ) lab T (Sat10Inc.atl At fun _ => ⊤) hpp hWm Cq hCq
    Sc.toChoice
  obtain ⟨Gs, hGs1, hGs⟩ := Sat15Disc.exists_srcSet (ρ := stageMeas ν lab T) (q := fun ω =>
    lab ω ∈ T ∧ ω ∈ S.I.G.good ∧
      ω ∈ Sat13Disc.StageReads S.I (Sat10Inc.atl At fun _ => ⊤) lab (ℓ ≠ 0) s ∧
      ω ∈ Sat15Disc.VisOK S.I (Sat10Inc.atl At fun _ => ⊤)
        (ChartRestStage.lblR_of_atlas At.toLabelAtlasL) lab 𝒢 ∧ ∀ j, ω ∈ DL.H j) (by
    filter_upwards [ae_stageMeas_lab_mem ν hlab.1 hSm, ae_stageMeas_of_ae ν hgoodν,
      ae_stageMeas_of_ae ν (Sat17Disc.ae_stageReads_pos_pl S.i7 At _ hU hlab hlabE hνM'
      hcomplν
    D.diag (gap_Γ S.I) D.flag hℓ hSm (fun η hη => (hSS hη).1.1.2) hPl),
      hVs, ae_stageMeas_of_ae ν hDH] with ω a1 a2 a3 a4 a5
    exact ⟨a1, a2, a3 a1, a4, a5 a1⟩)
  obtain ⟨Q, eQ, eN, ⟨eK, hAp⟩, -, ⟨Tb⟩⟩ := hCh CI hCI hlblS Gs hGs1 hGs hfacts
    fun n => Sat17Disc.hsecAll_pos_pl S.i7 S.gd hg hκ S.x₀ hsupp hmb hrow hdeck hιs hνM hνM' hU
      hheight
      hlab
      hlabE hcomplν D.diag (gap_Γ S.I) D.flag hℓ hδ1 At (fun _ => ⊤) hSm
      (fun η hη => (hSS hη).1.1.2) (fun η hη => (hSS hη).1.2) DL hDH (Sat14Disc.sub At n)
      (hPlA _)
  obtain ⟨RF⟩ := Sat13Disc.rayFacts_pos S.i7 S.gd S.FI D.Fl D.flag.1.1 Kc (Γm S.I) (Γp S.I) D.diag
    (gap_Γ S.I) hνM' hLD (hlab.2.mono fun z hz => hz.1)
    (by simpa [SL2.aSL_zero] using D.flag.2.2 0) hcomplν hℓ hSm
    (fun η hη => (hSS hη).1.1.2) (fun η hη => (hSS hη).1.2) (Sat14.sheetAtlas S.I S.i7)
  have hsr : s ≤ S.I.G.V.r := by
    obtain ⟨z, hz⟩ := nonempty_of_measure_ne_zero hF.out
    rw [← (hSS hz).1.1.2, ← S.I.finrank_K]
    exact Submodule.finrank_mono (S.I.relStab_le_K _)
  let T24 := (Tb.toGB24 (fun ω h => ⟨(hGs1 ω h).2.1, by
      refine ⟨(hGs1 ω h).2.2.1.1, (hGs1 ω h).2.2.1.2.1, fun h0 => ?_⟩
      obtain ⟨b1, b2⟩ := (hGs1 ω h).2.2.1.2.2 h0
      exact ⟨by rw [b1, hKm, discPackDim, ite_eq_left (not_not.1 h0), Nat.add_sub_cancel], b2⟩,
        (hGs1 ω h).2.2.2.1⟩)
    (fun j ω h _ => (hGs1 ω h).2.2.2.2 j) hGs
    (hGF Tb hKC hKa hKR Sc.codeRef hcW hdep (fun ω h => (hGs1 ω h).2.1)
      fun j ω h _ => (hGs1 ω h).2.2.2.2 j)
    (hIF Tb hκi hεγ (Sat11Com.Rg_subset_of_isRec hRm hCI)) rfl Sc.hpixOK Sc.hNp hUs
    (fun j ω h hK h' => hRfb j ω h (hRlo (Sat13Disc.Rg_subset_Rm hCI h')) hK) (Nat.succ_pos _)
    (Sat15Disc.cellsOf_layer Q) hRb0 (fun j ω h h' => hRb j ω h h')
        (D.flag.1.2.1 _ _) (D.flag.1.2.1 _ _)
    (Sat10Len.goodRowsAt_stage S.I S.FI hg hκ S.x₀ hμ herg hsupp hdich huniq S.osel hmb ν hνM hU
      hheight D.Fl
      D.flag.1 (S.I.rkP_succ_le hℓ) lab T hF.out) (fun _ => subset_rfl)
    (fun J j h1 h2 ω h3 h4 => hWD.flat.hsub J j h1 h2 ω h3 h4)
    (fun j hj ω h => hWD.term j hj ω h) (fun _ _ => rfl) (fun j _ h => DL.finrank_Gp j h)
    (Sat14Disc.initBd S.gd (Sat10Top.rsys_lb hg hκ S.P.𝔐 hμ herg) hKrR DL (D.flag.1.1 _ _)
      (D.flag.1.1 _ _)
      (D.flag.1.2.1 _ _) (D.flag.1.2.1 _ _) hWD hCt hCtg (Sat11Com.Rg_subset_of_isRec hRm hCI))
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
      have h2 := StageRelV6.two_mul_half_dimB S.I
      unfold StratumInputs.rkP
      omega)
    (fun h0 => by
      have h2 := StageRelV6.two_mul_half_dimB S.I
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
    ((S.I.ae_label_h73 S.FI hg hκ S.x₀ hμ herg hsupp hdich huniq hmb hlen S.osel hrow hdeck ν hνM hU
      hsys
      hheight lab hlab).mono fun z h hz => h (hSS hz).1.1.1)
    hκr (Sat6L717.ae_yperpUnif_label hlab.1 (labelData_of_isLabelling ν hU lab hlab).bind hYν)
    herg (Sat11Floor.cocycleFloor hg hκ hμ herg S.I) hLL)
  obtain ⟨jl, J, Bad, hBadm, hloss⟩ := hcore T24
  rw [Measure.restrict_univ] at hloss
  subst eQ
  have hpt : Q.pt = fun _ => 0 := funext fun a =>
    Nat.lt_one_iff.1 ((Q.hNpt a).trans_eq eN)
  rw [← hBs]
  have hG1 : ∀ᵐ Y ∂(stageMeas ν lab T), Y ∈ lblG0 ν (atlT At) Sc.code lab :=
    ae_stageMeas_of_ae ν ((measure_eq_zero_iff_ae_notMem.1 (lblG0_compl_null hlblS)).mono
      fun _ h => not_not.1 h)
  have hH1 : ∀ᵐ Y ∂(stageMeas ν lab T), ∀ j, Y ∈ HLn Gs (DL.depth D.flag.1).L j := by
    filter_upwards [ae_stageMeas_of_ae ν hDH, ae_stageMeas_lab_mem ν hLD.meas hSm, hGs] with Y a b c
    exact fun j => ⟨⟨a b j, a b 0⟩, c⟩
  exact forecast_tail _ DL hWm (Tb.hτ.le.trans hexp.1) Tb.hTpc Tb.hTpcr
    (fun h0 => Tb.htop.2 (not_not.2 h0)) (fun h0 => (Tb.hτr (not_not.2 h0)).le.trans hexp.2)
      (fun N j => (T24.Sk0 jl J hBadm).hRet N j) hBadm hloss eK
    (partnerExp Q hG1 hH1 Sc.hNp) (fun i => ⟨rfl, hAp i, hpx, hpt, rfl, rfl, rfl⟩) (fun _ _ => rfl)
    (fun i N j u hv => partnerExp_exper Q hG1 hH1 Sc.hNp i hWm N j u hv)

end Setting

end Sat21
end RationalBilliards
