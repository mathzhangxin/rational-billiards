/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec08_Matching.RetainedPairsClosePositive
import RationalBilliards.Sec08_Matching.NegativeCodes
import RationalBilliards.Sec07_Leaves.NegativeStageFrame

/-!
# The retained pairs of a negative discrete stage are close to the limiting position

Paper, tex 2492–2499, 3404–3438: `closeAll_neg`, the statement `Sat17Disc.CloseAll` for the
patches `Sat16Com.mkQ` of a negative stage (`S = K`, `Q = 0`), in the setting of Theorem 1.10.  As
`Sat17Com.closeAll_pos`; the displacement is read modulo `W` by eq:FYGY for `F_Y` and `G_Y`.
-/

open MeasureTheory Set Filter Topology Matrix
open scoped ENNReal NNReal MatrixGroups

namespace RationalBilliards
namespace Sat17Com

open MixedCase Dynamics Moduli Thm18 GeomAtlas Sat11Com StratumCharts StageChartsV2 Sat14Disc
open StageTestsV4 StageCodingV3 Sat10Len Sat13Disc Sat15Disc DiscreteAssembly StageDiscV7
open StageIncV3 Disc38AbsTest Sat12Disc Sat15Com Sat11Depth Sat10Inc Sat7DiscMsg StratumDisc2
open Thm18.Cover Thm18.Cover.FlatBundle Sat9Sec ChartRestStage Sat12Rel Sat9Box StratumDisc
  StratumSkel PatchCharts DiscreteBuilder24 Sat8Depth Sat16Com Sat16Disc Sat17Disc
open Thm18.GeomCoords Sat10Geom Sat8Limit SheetInputs

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)} {𝔐 : SurfaceModel g κ A}

set_option maxHeartbeats 3200000 in
/-- **the retained pairs of a negative discrete stage are close to the limiting position**
(tex 2492–2499, 3404–3438) -/
theorem closeAll_neg [𝔐.CoverFacts] (hg : 2 ≤ g)
    (hκ : ∀ i, 1 ≤ κ i) (x₀ : unitAreaLocus A)
    (hμ : IsAffineInvariantMeasure (abelianPeriodDim g m) A μ)
    (herg : ErgodicSMul SL(2, ℝ) (unitAreaLocus A) μ)
    (hsupp : μ.support = closure (MulAction.orbit SL(2, ℝ) x₀))
    (hdich : BackwardMoments.SupportDichotomy g κ A 𝔐 x₀)
    (huniq : BackwardMoments.AffineUnique g κ A x₀ μ)
    (hlen : ∀ x : unitAreaLocus A, ∀ r ∈ Icc (0 : ℝ) 1,
      Real.exp (-1) * 𝔐.sys (x : X) ≤ 𝔐.sys ((SL2.aSL (-r) • x : unitAreaLocus A) : X))
    (I : StratumInputs 𝔐 μ) (FI : FlatInputs I.G)
    (O : ∀ b, 2 * b ≤ I.G.V.N - 2 → OseledetsInput I b)
    (hrow : ∀ q : I.G.Mt, I.G.harmQ q (I.G.dev q).2 ≤ 1)
    (I7 : Sec7Inputs I.G) (GD : GeomData I)
    (ν : Measure (unitAreaLocus A)) [IsProbabilityMeasure ν]
    (hU : ∀ s : ℝ, ν.map (fun y => SL2.uSL s • y) = ν)
    (hsys : ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ j : ℕ,
      ∫⁻ y, 𝔐.sysInv (3 / 2) y ∂(ν.map fun y => SL2.aSL (-(j : ℝ)) • y) ≤ C)
    (hheight : ∀ N ∈ 𝔐.excludedLoci x₀, ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ j : ℕ,
      ∫⁻ y, 𝔐.height hg hκ N y ∂(ν.map fun y => SL2.aSL (-(j : ℝ)) • y) ≤ C)
    (hgood : ∀ᵐ x ∂ν, x ∈ I.G.good) (hνM : ν (μ.support)ᶜ = 0)
    (hνC : ∀ᵐ x ∂ν, ∀ q : I.G.Mt, I.G.pr q = x → I.G.comp q ∈ I.G.completeC)
    {δ₁ cy₁ : {c : ℝ // 0 < c}} {Cy₁ : ℝ≥0} (hY₁ : YTail I ν δ₁ cy₁ Cy₁) (hδ1 : δ₁.1 ≤ 1)
    {lab : unitAreaLocus A → Measure (unitAreaLocus A)} (h₀ : IsLabelling ν lab)
    {Fl : ∀ k, k ≤ I.G.V.N - 2 → FlatBundle FI 0 → bSub FI k}
    {Kc : ℕ → Set (unitAreaLocus A)}
    {Γm Γp : ℕ → ℝ} (hRd : FlagFlow.DiagCharts I FI Fl Kc Γm Γp)
    (hgap : ∀ i ≤ (I.G.V.N - 2) / 2, Γm i + Γp i < 2 * (I.Λ i + 1))
    (hFl : FlagE I FI ν Kc Γm Γp Fl) {k p₀ : ℕ} (hk1 : 1 ≤ k)
    (hkn : k ≤ (I.G.V.N - 2) / 2)
    {S : Set (Measure (unitAreaLocus A))} [Fact (ν (lab ⁻¹' S) ≠ 0)] (hSm : MeasurableSet S)
    {Wst : Measure (unitAreaLocus A) → I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)}
    (D : AtlasData I.G lab Wst p₀)
    (Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ))
    -- the plaque plane of a visit (tex 2497; `Sat13Disc.ae_frame_neg`)
    (hPlane : ∀ᵐ ω ∂ν, lab ω ∈ S → ∀ j : ℕ, ω ∈ goodAt I.G j ∧
      LinearMap.range (labFrame I.G (atl D Wf)
        (PlaqueAtlasT.earlyPt (atl D Wf) j ω).1).mulVecLin =
        Submodule.span ℝ {(rows I.G j ω).1} ⊔ I.omegaPerp
          (LinearMap.range (I.relPl FI Fl k (secAtJ I.G j ω)).mulVecLin))
    {Kr : Set ((ℕ × (atl D Wf).𝒜) × (Fin p₀ → ℝ))} (hKrm : MeasurableSet Kr)
    (DL : FlagLabelIn I FI (Fl (I.rknP k) (Nat.le_of_succ_le (I.rknP_succ_le hk1 hkn)))
      (Fl (I.rknP k + 1) (I.rknP_succ_le hk1 hkn)) (atl D Wf) Kr)
    {W : ℕ → unitAreaLocus A → ℝ} (hWD : (DL.depth hFl.1).IsDepth W)
    -- the code and the chart record of the stage
    {K : DiscreteConstants} {hd : K.d = I.G.V.dV} {pG : (atl D Wf).𝒜 → ℕ}
    {𝒢 : Set (ℕ × (atl D Wf).𝒜)} {lbl : ℕ × (atl D Wf).𝒜 → Measure (unitAreaLocus A)}
    {pix : ℕ × (atl D Wf).𝒜 → ℕ} {q : Bool} {LC : GeomAtlas.LabelCode (unitAreaLocus A)}
    {hlbl : Measurable lbl} {hpix : Measurable pix} {c cr δ : ℝ} {hc : 0 < c} {hcr : 0 < cr}
    {hδ : 0 < δ} {Bst : ℝ}
    {CI : ChartRestIn (atl D Wf) (stageMeas ν lab S) W Bst
      (stdCode I.G (atl D Wf) hd q LC hlbl hpix hc hcr hδ)}
    {δy cy : {c : ℝ // 0 < c}} {Gs : {s : Set (unitAreaLocus A) // MeasurableSet s}}
    (hp : 1 ≤ p₀)
    -- the numbers of the patches (`Sat16Disc.Made`)
    {Rl : Prop} {Pln : Submodule ℝ (Fin I.G.V.dV → ℝ) → I.G.Mt → Prop} {L Vt : Set I.G.Mt}
    {Cq CW δyr ρ Rb : ℝ} (Z : PatchNum FI Fl (I.rknP_succ_le hk1 hkn) D Wf Rl Pln Kr L Vt Cq CW δyr)
    (hP : PixOK I.G (atl D Wf) hd pG 𝒢 Rb ρ pix)
    (hG : ∀ a ∈ 𝒢, LabOK I.G (atl D Wf) lbl I.relStab a) (hρ : 0 ≤ ρ) (hρ₁ : ρ ≤ Z.r₁)
    (hs : PatchSmall K I.G.V Z.κ₂ ρ) (hW : ∀ i, Measurable (W i))
    (hRs : ∀ j, MeasurableSet ((stageCR (atl D Wf) ν hνM hνC lab S CI.toV2).ι j ⁻¹'
      (stageCR (atl D Wf) ν hνM hνC lab S CI.toV2).Rt))
    (hH : HitsOK ν S Z Rb 𝒢 lbl (stdCode I.G (atl D Wf) hd q LC hlbl hpix hc hcr hδ) Gs
      (DL.depth hFl.1).L W (fun j => (stageCR (atl D Wf) ν hνM hνC lab S CI.toV2).ι j ⁻¹'
      (stageCR (atl D Wf) ν hνM hνC lab S CI.toV2).Rt)
        (stageCR (atl D Wf) ν hνM hνC lab S CI.toV2).j₀)
    (hw : WidOK Z c cr (stageCR (atl D Wf) ν hνM hνC lab S CI.toV2).j₀)
    (hBs : max (2 / cy.1) (3 / δy.1) < Bst) (hLc : IsCompact L)
    (hLift : LiftAll I.G Z.Kb L Z.ρs Z.δm Z.c₁ Z.C₂ Z.r₂ Z.θ₂) (hRow : RowSm I.G Z.Kb Z.r₂)
    -- the data of the family of the patches
    (Q : StagePatches D Wf ν hνM hνC S CI Kr hWD.flat hp δy cy Gs)
    (hQ : Q = mkQ ν S Z hP hG hρ hρ₁ hs hW hRs hH hw hBs)
    (hL : LabelData ν lab)
    (hlblS : ∀ᵐ ω ∂ν, ∀ j, PlaqueAtlasT.earlyPt (atl D Wf) j ω ∈ PlaqueAtlasT.hitReg (atl D Wf) j →
      (stdCode I.G (atl D Wf) hd q LC hlbl hpix hc hcr hδ).lblR
        (PlaqueAtlasT.earlyPt (atl D Wf) j ω).1 = lab ω)
    (hfacts : ∀ᵐ ζ ∂ν, lab ζ ∈ S → ∀ j : ℕ, LabFacts I lab Wst p₀
      (bwd j (lab ζ)))
    {Cy₀ : ℝ≥0} (hY : YTail I ν δy cy Cy₀)
    {CN : ℝ} (hN : ∀ j, ∀ x ∈ (DL.depth hFl.1).L.H j, SL2.aSL (-(j : ℝ)) • x ∈ Q.Cb →
      |(DL.depth hFl.1).L.flatLog j x - hodLog I FI (Fl (I.rknP k) (Nat.le_of_succ_le
        (I.rknP_succ_le hk1 hkn))) (Fl (I.rknP k + 1) (I.rknP_succ_le hk1 hkn)) j x| ≤ CN)
    (hHs : ∀ n, Sat14Com.HsecAll (sub D n) Wf ν S (DL.depth hFl.1).L δy.1)
    (hH1 : ∀ᵐ ω ∂ν, lab ω ∈ S → ∀ j, ω ∈ (DL.depth hFl.1).L.H j)
    (hGs : ∀ᵐ ω ∂(stageMeas ν lab S), ω ∈ Gs.1) :
    CloseAll GD (atl D Wf) ν hνM hνC lab S (DlNeg I7 GD FI Fl hFl.1.1 k) Kr CI I7 hWD.flat
      (DL.depth hFl.1).hlbl DL (measurable_PfNeg I7 GD FI Fl hFl.1.1 ν k)
      (fam Q I7 hL hSm hlblS hfacts hY hN hHs hH1 hGs (DL.depth hFl.1).hlbl) Gs := by
  classical
  have := Labels.polishSpace_unitAreaLocus (g := g) (κ := κ) (A := A)
  have : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
  have h0 : ν (lab ⁻¹' S) ≠ 0 := Fact.out
  have hkr : k = I.rknP k + 1 := by rw [I.rknP_eq hkn]; omega
  have hHg : ∀ j, (DL.depth hFl.1).L.H j ⊆ I.G.good := DL.hHg
  set Pc := DlNeg I7 GD FI Fl hFl.1.1 k with hPcd
  have hZ0 : ∀ η q, (Pc.D η).A (Z0 I q) = (Pc.D η).A q ∧ (Pc.D η).e (Z0 I q) = (Pc.D η).e q :=
    fun η q => Thm18.Sat6L717.DnegC_Z0 FI Fl I7 GD hFl.1.1 k η q
  refine closeAll_of_pt hKrm GD Pc Q hHg I7 hL hSm hlblS hfacts hY hN hHs hH1 hGs
    (DL.depth hFl.1).hlbl DL (measurable_PfNeg I7 GD FI Fl hFl.1.1 ν k)
    (measurable_encM (measurable_frZ (Pc := Pc) hL.meas)) ?_
  intro R T Gr hIn hfc
  obtain ⟨⟨-, hRmono, hRex, hTc, hTq⟩, ⟨hc1, hc2, -⟩, -, -, -, hGrT⟩ := hIn
  obtain ⟨n₁, hn₁⟩ := hRex L hLc
  refine ⟨n₁, fun J n hJn hn e he ε hε => ?_⟩
  -- the constants
  obtain ⟨cb, hcb, hcrb, w1, w2⟩ := hw.cb
  set M := cWid I.G.V Z.κ₂ CW * cb with hM
  have hM0 : 0 ≤ M := mul_nonneg (cWid_nonneg I.G.V Z.hκ₂ Z.hCW) (hc.le.trans hcb)
  set ε₂ := ν (lab ⁻¹' S) * ε with hε₂d
  have hε₂ : ε₂ ≠ 0 := mul_ne_zero h0 hε
  have hNT : ∀ q ∈ T n, NFrame (Pc.D (lab (I.G.pr q))) q ∧
      PfNeg I7 GD FI Fl ν k (Z0 I q) = (Pc.D (lab (I.G.pr q))).Mm (Z0 I q) ∧
        IsProbabilityMeasure (lab (I.G.pr q)) := fun q hq =>
    ⟨(hTq n q hq).2.1, (hTq n q hq).1.1.frame.2, (hTq n q hq).2.2⟩
  obtain ⟨j₁, Bad, hBad, hj₁⟩ := exists_neg_close hg hκ x₀ hμ herg hsupp hdich huniq hlen I FI O
    hrow ν hU hsys hheight hgood hY₁ hδ1 hRd hgap hFl hkr (by rw [← hkr]; exact hkn)
    (I.rknP_succ_le hk1 hkn) Z.hKb hLc Z.hκ₂ hM0 hε₂ I7 GD Pc lab hZ0 (PfNeg I7 GD FI Fl ν k)
    (hTc n) hNT (hc1 n) (hc2 n) (continuousOn_of_encM (hfc n)) he
  obtain ⟨-, hbw⟩ := bT_tail hg hκ x₀ hμ herg hsupp hdich huniq I FI O ν hU hheight
    hgood hFl.1 (I.rknP_succ_le hk1 hkn) one_pos
  -- the null set
  have hnull : ∀ᵐ ω ∂ν, lab ω ∈ S →
      ((Pc.D (lab ω)).Full (I.G.sec ω) → FrNeg FI Fl k (Pc.D (lab ω)) (I.G.sec ω)) ∧
      (∀ j : ℕ, ω ∈ goodAt I.G j ∧
        LinearMap.range (labFrame I.G (atl D Wf)
          (PlaqueAtlasT.earlyPt (atl D Wf) j ω).1).mulVecLin =
          Submodule.span ℝ {(rows I.G j ω).1} ⊔ I.omegaPerp
            (LinearMap.range (I.relPl FI Fl k (secAtJ I.G j ω)).mulVecLin)) ∧
      0 < eucl (I.wCan FI (Fl (I.rknP k) (Nat.le_of_succ_le (I.rknP_succ_le hk1 hkn)))
        (Fl (I.rknP k + 1) (I.rknP_succ_le hk1 hkn)) (τB FI ω)) := by
    filter_upwards [ae_frNeg I7 GD hL h₀ hgood hνM hνC hRd hgap hFl hk1 hkn hSm,
      hPlane, hbw] with ω h1 h2 h3 hω
    exact ⟨h1 hω, h2 hω, h3.1.1⟩
  set Nl : Set (unitAreaLocus A) := {ω | ¬ (lab ω ∈ S →
      ((Pc.D (lab ω)).Full (I.G.sec ω) → FrNeg FI Fl k (Pc.D (lab ω)) (I.G.sec ω)) ∧
      (∀ j : ℕ, ω ∈ goodAt I.G j ∧
        LinearMap.range (labFrame I.G (atl D Wf)
          (PlaqueAtlasT.earlyPt (atl D Wf) j ω).1).mulVecLin =
          Submodule.span ℝ {(rows I.G j ω).1} ⊔ I.omegaPerp
            (LinearMap.range (I.relPl FI Fl k (secAtJ I.G j ω)).mulVecLin)) ∧
      0 < eucl (I.wCan FI (Fl (I.rknP k) (Nat.le_of_succ_le (I.rknP_succ_le hk1 hkn)))
        (Fl (I.rknP k + 1) (I.rknP_succ_le hk1 hkn)) (τB FI ω)))} ∪ {ω | ¬ lab ω ∈ S} with hNl
  have hNl0 : stageMeas ν lab S Nl = 0 := measure_union_null
    (ae_iff.1 (ae_stageMeas_of_ae ν hnull)) (ae_iff.1 (ae_stageMeas_lab_mem ν hL.meas hSm))
  subst hQ
  refine ⟨j₁, fun j hj => ⟨Bad j ∪ Nl, ?_, ?_⟩⟩
  · calc _ ≤ _ := measure_union_le _ _
      _ ≤ ε + 0 := add_le_add (Sat14Com.stage_share h0 _ (hBad j hj)) hNl0.le
      _ = ε := add_zero _
  intro i N ω hω hHit hRt hj0 hGr a' ha1 ha2 hb ω' hω' hg' hl' hT'
  simp only [mem_union, not_or, mem_ofPred_eq, not_not, hNl] at hω
  obtain ⟨hωB, hωf, hωS⟩ := hω
  obtain ⟨hFr, hPl, hWp⟩ := hωf hωS
  -- the hit
  obtain ⟨y, hyd⟩ : ∃ y, y = rdQ D Wf Z.n j ω := ⟨_, rfl⟩
  obtain ⟨a, x⟩ := y
  have hHit' : (a, x) ∈ hitQ D Wf ν S (stdCode I.G (atl D Wf) hd q LC hlbl hpix hc hcr hδ)
      (HLn Gs (DL.depth hFl.1).L) Z.n measurable_const (pt := fun _ => 0) Z.Ap i j := by
    rw [hyd]; exact hHit
  have hωe : ω = PlaqueAtlasT.toZero (atl (sub D Z.n) Wf) j (a, x) := by
    rw [hyd]; exact (toZero_earlyPt_hitD (sub D Z.n) Wf (Z.hfull i) j hHit).symm
  obtain ⟨v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14⟩ :=
    hit_vis hHg Z.hfull hHit' hωe
  have hO := (hH i j hj0 a x hHit' (by rw [← hωe]; exact hRt)).1
  have hab := Z.hPB i a.2 v1 a'.2 ha2
  -- the matching cell
  obtain ⟨mz, hmz⟩ : ∃ mz : ℤ, mz = mjOf W Bst (patchHs (fun j => rdQ D Wf Z.n j)
      (hitQ D Wf ν S (stdCode I.G (atl D Wf) hd q LC hlbl hpix hc hcr hδ)
        (HLn Gs (DL.depth hFl.1).L) Z.n (pt := fun _ => 0) measurable_const Z.Ap i)) N j ω :=
    ⟨_, rfl⟩
  have hb' : binQ D Wf (stdCode I.G (atl D Wf) hd q LC hlbl hpix hc hcr hδ) Z.n (fun _ => 0) j mz
      a' = binQ D Wf (stdCode I.G (atl D Wf) hd q LC hlbl hpix hc hcr hδ) Z.n (fun _ => 0) j mz
        a := by
    have ha : a = (rdQ D Wf Z.n j ω).1 := congrArg Prod.fst hyd
    rw [ha, hmz]; exact hb
  have hcl := ψS_of_binQ D Wf (stdCode I.G (atl D Wf) hd q LC hlbl hpix hc hcr hδ) Z.n
    (pt := fun _ => 0) N j (m₁ := mz) (m₂ := mz) (by simp) hb'
  obtain ⟨e1, e2, e3⟩ := close_of_ψS hcl
  have hm₀ : Real.exp (-(mz : ℝ)) ≤ Real.exp 2 * Real.exp (-W j (SL2.aSL (j : ℝ) •
      I.G.pr ((atl (sub D Z.n) Wf).plaqueEv (a.2, x)))) := by
    have h5 := exp_mjOf_le (W := W) Bst (patchHs (fun j => rdQ D Wf Z.n j) (hitQ D Wf ν S
      (stdCode I.G (atl D Wf) hd q LC hlbl hpix hc hcr hδ) (HLn Gs (DL.depth hFl.1).L) Z.n
      (pt := fun _ => 0) measurable_const Z.Ap i)) N j ω (Real.exp_pos ((j : ℝ) - W j ω))
      (by rw [Real.log_exp]; ring)
    have e : -(j : ℝ) + ((j : ℝ) - W j ω) = -W j ω := by ring
    rw [← Real.exp_add (-(j : ℝ)), e, ← hmz] at h5
    rw [← v12]; exact h5
  obtain ⟨hB, -, hTr, hLS⟩ := pair_data (W := W) Z.hCp Z.hCσ Z.hSu Z.hLem hLift hP hG Z.hκ₂ hρ
    hρ₁ hs Z.hCW Z.hrp hab e1 e2 e3 hO hm₀ hcb hcrb (w2 j hj0).1 w1 (w2 j hj0).2
  -- in the global coordinates
  have hev : (atl D Wf).plaqueEv ((glT D Wf Z.n a).2, toZ D Wf Z.n a x) =
      (atl (sub D Z.n) Wf).plaqueEv (a.2, x) := ev_glob D Wf Z.n a x
  have hEa : PlaqueAtlasT.earlyPt (atl D Wf) j ω = (glT D Wf Z.n a, toZ D Wf Z.n a x) := by
    have h1 := glT_earlyPt D Wf Z.n j v6
    have h2 := toZ_earlyPt D Wf Z.n j v6
    rw [v13] at h1 h2
    exact Prod.ext h1.symm h2.symm
  rw [← v12] at hB
  have hYd : ω = SL2.aSL (j : ℝ) • I.G.pr ((atl D Wf).plaqueEv ((glT D Wf Z.n a).2,
      toZ D Wf Z.n a x)) := by rw [hev]; exact v12
  rw [← hYd] at hLS
  have hω'2 : ω' = SL2.aSL (j : ℝ) • I.G.pr ((atl D Wf).plaqueEv ((glT D Wf Z.n a').2,
      PhiB (atl D Wf) j (glT D Wf Z.n a) (glT D Wf Z.n a') (toZ D Wf Z.n a x))) := by
    rw [hω', hEa]; rfl
  rw [← hω'2] at hLS
  have hsecL : I.G.sec ω ∈ L := by rw [v12]; exact hO.term
  have hprω : I.G.pr (I.G.sec ω) = ω := I.G.pr_sec _ v7.2
  have hprω' : I.G.pr (I.G.sec ω') = ω' := I.G.pr_sec _ hg'.2
  have hT1 : I.G.sec ω ∈ T n := hGrT J n hJn _ (hRmono hn (hn₁ hsecL)) (by rw [hprω]; exact hGr)
  have hlabe : lab ω' = lab ω := by
    have h1 := (hTq n _ hT1).2.2
    have h2 := (hTq n _ hT').2.2
    rw [hprω] at h1
    rw [hprω'] at h2
    have h3 : LC.code (lab ω') = LC.code (lab ω) := hl'
    rw [← LC.dec_code _ h1, ← LC.dec_code _ h2, h3]
  have hNF := (hTq n _ hT1).2.1
  rw [hprω] at hNF
  have hFull := full_of_Z0 _ (hZ0 (lab ω)) hNF.2.1
  -- the second rows
  have hzI : x ∈ Icc (0 : Fin p₀ → ℝ) 1 := hO.cube
  have hnear : ‖labRow I.G (atl D Wf) (glT D Wf Z.n a') -
      (I.G.dev ((atl (sub D Z.n) Wf).plaqueEv (a.2, x))).2‖ ≤ Z.r₂ := by
    have h1 := sheet_snd (hab.near x hzI)
    have h2 : (I.G.dev ((atl (sub D Z.n) Wf).plaqueEv (a'.2, x))).2 =
        labRow I.G (atl D Wf) (glT D Wf Z.n a') := by
      rw [← ev_glob D Wf Z.n a' x]
      exact labRow_eq I.G (atl D Wf) (a := glT D Wf Z.n a') hab.cmpl' _
    rw [← h2]
    exact h1.trans Z.hrp
  have hgp' : I.G.pr ((atl D Wf).plaqueEv ((glT D Wf Z.n a').2,
      PhiB (atl D Wf) j (glT D Wf Z.n a) (glT D Wf Z.n a') (toZ D Wf Z.n a x))) ∈ I.G.good := by
    rw [hω'2] at hg'
    exact (I.G.smul_mem_good_iff _ _).1 hg'
  have hmain := hj₁ (atl D Wf) (glT D Wf Z.n a) (glT D Wf Z.n a') (toZ D Wf Z.n a x) j ω hj
    hab.cmpl hab.cmpl' (by rw [hev]; exact hnear.trans hRow.1)
    (by rw [hev]; exact hRow.2 _ hO.mem _ hnear) hB.htr hB.low (by rw [hev]; exact hO.mem)
    (by rw [hev]; exact hO.good) (by rw [hev]; exact hO.sec) hYd hωB hsecL

    (by
      have h1 := (hPl j).2
      rw [hEa] at h1
      rw [hev]
      have h2 : (rows I.G j ω).1 = (I.G.dev ((atl (sub D Z.n) Wf).plaqueEv (a.2, x))).1 := by
        rw [← v10]; rfl
      rw [← h2, ← v10]; exact h1)
    (hFr hFull) hB.abs hgp' hTr (I.G.sec ω') (by rw [hω'2]) hT1 hT'
    (by rw [hprω', hlabe]) hLS
  refine pairClose_of (hr1 := I.rknP_succ_le hk1 hkn) hEa hab.cmpl (by rw [hev]; exact hO.good)
    (by rw [hev]; exact hO.sec) hYd hWp.ne' ?_ (hZ0 (lab ω) (I.G.sec ω)).2 hmain.2
  have h1 := ln_dot_ne DL (fun ω => hFl.1.2.1 _ _ ω) (fun ω => hFl.1.2.1 _ _ ω) (j := j) v3
  rw [hEa] at h1
  exact h1

end Sat17Com
end RationalBilliards
