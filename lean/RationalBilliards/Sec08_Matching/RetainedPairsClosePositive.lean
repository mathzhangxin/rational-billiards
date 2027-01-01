/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec08_Matching.LimitPositionAverages
import RationalBilliards.Sec07_Leaves.PositiveStageFrames
import RationalBilliards.Sec08_Matching.PairInOneCell

/-!
# The retained pairs of a positive discrete stage are close to the limiting position

Paper, tex 3404–3438: `closeAll_pos`, the statement `Sat17Disc.CloseAll` for the patches
`Sat16Com.mkQ` of a positive stage, in the setting of Theorem 1.10.  Besides the numbers of the
patches (`PatchNum`, `HitsOK`, `WidOK`) it uses the lifted segment of a pair and the closeness of
the second rows of a patch (`LiftAll`, `RowSm`, both from `Sat17Com.exists_lem85S`).

The Borel function of the terminal centre named by the prover is the frame of `W⁺` at the normalized
centre (`Sat17Com.frZ`; tex 3359–3364: "flags, kernel frames").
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

/-- a finite matrix as a vector: the form in which the Borel functions of the centre are named -/
noncomputable def encM {Z a b : Type*} [Fintype a] [Fintype b] (F : Z → Matrix a b ℝ) (q : Z) :
    Fin (Fintype.card (a × b)) → ℝ :=
  fun i => F q ((Fintype.equivFin (a × b)).symm i).1 ((Fintype.equivFin (a × b)).symm i).2

lemma measurable_encM {Z a b : Type*} [MeasurableSpace Z] [Fintype a] [Fintype b]
    {F : Z → Matrix a b ℝ} (h : Measurable F) : Measurable (encM F) :=
  measurable_pi_iff.2 fun _ => h.eval_matrix

lemma continuousOn_of_encM {Z a b : Type*} [TopologicalSpace Z] [Fintype a] [Fintype b]
    {F : Z → Matrix a b ℝ} {T : Set Z} (h : ContinuousOn (encM F) T) : ContinuousOn F T := by
  refine continuousOn_pi.2 fun i => continuousOn_pi.2 fun k => ?_
  have h1 := continuousOn_pi.1 h (Fintype.equivFin (a × b) (i, k))
  refine h1.congr fun q _ => ?_
  simp [encM]

set_option maxHeartbeats 3200000 in
/-- **the retained pairs of a positive discrete stage are close to the limiting position**
(tex 3404–3438) -/
theorem closeAll_pos [𝔐.CoverFacts] (hg : 2 ≤ g)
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
    (hFl : FlagE I FI ν Kc Γm Γp Fl) {s ℓ : ℕ} (hℓ : ℓ < (I.G.V.N - 2) / 2)
    {S : Set (Measure (unitAreaLocus A))} [Fact (ν (lab ⁻¹' S) ≠ 0)] (hSm : MeasurableSet S)
    (hSs : ∀ η ∈ S, Module.finrank ℝ (I.relStab η) = s)
    {Wst : Measure (unitAreaLocus A) → I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)}
    (D : AtlasData I.G lab Wst (1 + s + ℓ))
    (Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ))
    -- the plaque plane of a visit (tex 2465; the frames of the positive stages)
    (hPlane : ∀ᵐ ω ∂ν, lab ω ∈ S → ∀ j : ℕ, ω ∈ goodAt I.G j ∧
      LinearMap.range (labFrame I.G (atl D Wf)
        (PlaqueAtlasT.earlyPt (atl D Wf) j ω).1).mulVecLin =
        Submodule.span ℝ {(rows I.G j ω).1} ⊔ (I.relStab (lab ω) ⊔
          LinearMap.range (I.relPl FI Fl ℓ (secAtJ I.G j ω)).mulVecLin))
    {Kr : Set ((ℕ × (atl D Wf).𝒜) × (Fin (1 + s + ℓ) → ℝ))} (hKrm : MeasurableSet Kr)
    (DL : FlagLabelIn I FI (Fl (I.rkP ℓ) (Nat.le_of_succ_le (I.rkP_succ_le hℓ)))
      (Fl (I.rkP ℓ + 1) (I.rkP_succ_le hℓ)) (atl D Wf) Kr)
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
    (hp : 1 ≤ 1 + s + ℓ)
    -- the numbers of the patches (`Sat16Disc.Made`)
    {Rl : Prop} {Pln : Submodule ℝ (Fin I.G.V.dV → ℝ) → I.G.Mt → Prop} {L Vt : Set I.G.Mt}
    {Cq CW δyr ρ Rb : ℝ} (Z : PatchNum FI Fl (I.rkP_succ_le hℓ) D Wf Rl Pln Kr L Vt Cq CW δyr)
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
    (hfacts : ∀ᵐ ζ ∂ν, lab ζ ∈ S → ∀ j : ℕ, LabFacts I lab Wst (1 + s + ℓ)
      (bwd j (lab ζ)))
    {Cy₀ : ℝ≥0} (hY : YTail I ν δy cy Cy₀)
    {CN : ℝ} (hN : ∀ j, ∀ x ∈ (DL.depth hFl.1).L.H j, SL2.aSL (-(j : ℝ)) • x ∈ Q.Cb →
      |(DL.depth hFl.1).L.flatLog j x - hodLog I FI (Fl (I.rkP ℓ) (Nat.le_of_succ_le
        (I.rkP_succ_le hℓ))) (Fl (I.rkP ℓ + 1) (I.rkP_succ_le hℓ)) j x| ≤ CN)
    (hHs : ∀ n, Sat14Com.HsecAll (sub D n) Wf ν S (DL.depth hFl.1).L δy.1)
    (hH1 : ∀ᵐ ω ∂ν, lab ω ∈ S → ∀ j, ω ∈ (DL.depth hFl.1).L.H j)
    (hGs : ∀ᵐ ω ∂(stageMeas ν lab S), ω ∈ Gs.1) :
    CloseAll GD (atl D Wf) ν hνM hνC lab S (DlPos I7 GD FI Fl hFl.1.1 ν lab s ℓ) Kr CI I7 hWD.flat
      (DL.depth hFl.1).hlbl DL (measurable_PfPos I7 GD FI Fl hFl.1.1 ν ℓ)
      (fam Q I7 hL hSm hlblS hfacts hY hN hHs hH1 hGs (DL.depth hFl.1).hlbl) Gs := by
  classical
  have := Labels.polishSpace_unitAreaLocus (g := g) (κ := κ) (A := A)
  have : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
  have h0 : ν (lab ⁻¹' S) ≠ 0 := Fact.out
  have h2n := StageRelV6.two_mul_half_dimB I
  have hr : I.rkP ℓ + (ℓ + 1) = I.G.V.N - 2 := by unfold StratumInputs.rkP; omega
  have hHg : ∀ j, (DL.depth hFl.1).L.H j ⊆ I.G.good := DL.hHg
  set Pc := DlPos I7 GD FI Fl hFl.1.1 ν lab s ℓ with hPcd
  have hZ0 : ∀ η q, (Pc.D η).A (Z0 I q) = (Pc.D η).A q ∧ (Pc.D η).e (Z0 I q) = (Pc.D η).e q :=
    fun η q => Thm18.Sat6L717.DposC_Z0 FI Fl I7 _ GD hFl.1.1 s ℓ η q
  refine closeAll_of_pt hKrm GD Pc Q hHg I7 hL hSm hlblS hfacts hY hN hHs hH1 hGs
    (DL.depth hFl.1).hlbl DL (measurable_PfPos I7 GD FI Fl hFl.1.1 ν ℓ)
    (measurable_encM (measurable_frZ (Pc := Pc) hL.meas)) ?_
  intro R T Gr hIn hfc
  obtain ⟨⟨-, hRmono, hRex, hTc, hTq⟩, ⟨hc1, hc2, -⟩, -, -, -, hGrT⟩ := hIn
  obtain ⟨n₁, hn₁⟩ := hRex L hLc
  refine ⟨n₁, fun J n hJn hn e he ε hε => ?_⟩
  -- the constants
  obtain ⟨cb, hcb, hcrb, w1, w2⟩ := hw.cb
  set M := cWid I.G.V Z.κ₂ CW * cb with hM
  have hM0 : 0 ≤ M := mul_nonneg (cWid_nonneg I.G.V Z.hκ₂ Z.hCW) (hc.le.trans hcb)
  set ε₂ := ν (lab ⁻¹' S) * (ε / 2) with hε₂d
  have hε₂ : ε₂ ≠ 0 := mul_ne_zero h0 (ENNReal.half_pos hε).ne'
  obtain ⟨jB, Bad, hBad, H⟩ := exists_pos_close hg hκ x₀ hμ herg hsupp hdich huniq hlen I FI O hrow
      ν
    hU hsys hheight hgood hY₁ hδ1 hRd hgap hFl (ℓ := ℓ) (by omega) hr (I.rkP_succ_le hℓ) Z.hKb hLc
    (le_max_right Cq 0) Z.hκ₂ hM0 hM0 hε₂ I7 GD Pc lab hZ0 (PfPos I7 GD FI Fl ν ℓ)
  have hneg := Disc38Mesh.Λ_rkP_succ_sub_neg I hℓ
  obtain ⟨⟨C, c₀, hc₀, hb1⟩, hbw⟩ := bT_tail hg hκ x₀ hμ herg hsupp hdich huniq I FI O ν hU hheight
    hgood hFl.1 (I.rkP_succ_le hℓ) (neg_pos.2 hneg)
  obtain ⟨jb, hjb⟩ : ∃ jb : ℕ, ∀ j, jb ≤ j →
      ν {ω | 1 < bT I FI Fl (I.rkP_succ_le hℓ) j ω} ≤ ε₂ := by
    have h2 : Tendsto (fun j : ℕ => ENNReal.ofReal (C * Real.exp (-c₀ * j))) atTop (𝓝 0) := by
      have h3 : Tendsto (fun j : ℕ => C * Real.exp (-c₀ * j)) atTop (𝓝 (C * 0)) := by
        refine Tendsto.const_mul C (Real.tendsto_exp_atBot.comp ?_)
        exact tendsto_natCast_atTop_atTop.const_mul_atTop_of_neg (by linarith)
      rw [mul_zero] at h3
      simpa using ENNReal.tendsto_ofReal h3
    obtain ⟨jb, h3⟩ := eventually_atTop.1 (h2.eventually_le_const (pos_iff_ne_zero.2 hε₂))
    refine ⟨jb, fun j hj => (measure_mono fun ω hω => ?_).trans ((hb1 j).trans (h3 j hj))⟩
    show Real.exp ((I.Λ (I.rkP ℓ + 1) - I.Λ (I.rkP ℓ) +
      -(I.Λ (I.rkP ℓ + 1) - I.Λ (I.rkP ℓ))) * j) < _
    rw [add_neg_cancel, zero_mul, Real.exp_zero]
    exact hω
  have hNT : ∀ q ∈ T n, NFrame (Pc.D (lab (I.G.pr q))) q ∧
      PfPos I7 GD FI Fl ν ℓ (Z0 I q) = (Pc.D (lab (I.G.pr q))).Mm (Z0 I q) ∧
        IsProbabilityMeasure (lab (I.G.pr q)) := fun q hq =>
    ⟨(hTq n q hq).2.1, (hTq n q hq).1.1.frame.2, (hTq n q hq).2.2⟩
  obtain ⟨j₁, hj₁⟩ := H (T n) (hTc n) hNT (hc1 n) (hc2 n) (continuousOn_of_encM (hfc n)) e he
  -- the null set
  have hnull : ∀ᵐ ω ∂ν, lab ω ∈ S →
      ((Pc.D (lab ω)).Full (I.G.sec ω) → FrAt FI Fl (lab ω) s ℓ (Pc.D (lab ω)) (I.G.sec ω)) ∧
      (∀ j : ℕ, ω ∈ goodAt I.G j ∧
        LinearMap.range (labFrame I.G (atl D Wf)
          (PlaqueAtlasT.earlyPt (atl D Wf) j ω).1).mulVecLin =
          Submodule.span ℝ {(rows I.G j ω).1} ⊔ (I.relStab (lab ω) ⊔
            LinearMap.range (I.relPl FI Fl ℓ (secAtJ I.G j ω)).mulVecLin)) ∧
      0 < eucl (I.wCan FI (Fl (I.rkP ℓ) (Nat.le_of_succ_le (I.rkP_succ_le hℓ)))
        (Fl (I.rkP ℓ + 1) (I.rkP_succ_le hℓ)) (τB FI ω)) := by
    filter_upwards [ae_frAt_pos I7 GD hL h₀ hgood hνM hνC hRd hgap hFl hℓ hSm hSs,
      hPlane, hbw] with ω h1 h2 h3 hω
    exact ⟨h1 hω, h2 hω, h3.1.1⟩
  set Nl : Set (unitAreaLocus A) := {ω | ¬ (lab ω ∈ S →
      ((Pc.D (lab ω)).Full (I.G.sec ω) → FrAt FI Fl (lab ω) s ℓ (Pc.D (lab ω)) (I.G.sec ω)) ∧
      (∀ j : ℕ, ω ∈ goodAt I.G j ∧
        LinearMap.range (labFrame I.G (atl D Wf)
          (PlaqueAtlasT.earlyPt (atl D Wf) j ω).1).mulVecLin =
          Submodule.span ℝ {(rows I.G j ω).1} ⊔ (I.relStab (lab ω) ⊔
            LinearMap.range (I.relPl FI Fl ℓ (secAtJ I.G j ω)).mulVecLin)) ∧
      0 < eucl (I.wCan FI (Fl (I.rkP ℓ) (Nat.le_of_succ_le (I.rkP_succ_le hℓ)))
        (Fl (I.rkP ℓ + 1) (I.rkP_succ_le hℓ)) (τB FI ω)))} ∪ {ω | ¬ lab ω ∈ S} with hNl
  have hNl0 : stageMeas ν lab S Nl = 0 := measure_union_null
    (ae_iff.1 (ae_stageMeas_of_ae ν hnull)) (ae_iff.1 (ae_stageMeas_lab_mem ν hL.meas hSm))
  subst hQ
  refine ⟨max (max jB jb) j₁, fun j hj => ⟨(Bad j ∪
    {ω | 1 < bT I FI Fl (I.rkP_succ_le hℓ) j ω}) ∪ Nl, ?_, ?_⟩⟩
  · have l1 : jB ≤ j := ((le_max_left _ _).trans (le_max_left _ _)).trans hj
    have l2 : jb ≤ j := ((le_max_right _ _).trans (le_max_left _ _)).trans hj
    calc _ ≤ _ := measure_union_le _ _
      _ ≤ (ε / 2 + ε / 2) + 0 := add_le_add ((measure_union_le _ _).trans (add_le_add
          (Sat14Com.stage_share h0 _ (hBad j l1)) (Sat14Com.stage_share h0 _ (hjb j l2)))) hNl0.le
      _ = ε := by rw [add_zero, ENNReal.add_halves]
  intro i N ω hω hHit hRt hj0 hGr a' ha1 ha2 hb ω' hω' hg' hl' hT'
  have hj1 : j₁ ≤ j := (le_max_right _ _).trans hj
  simp only [mem_union, not_or, mem_ofPred_eq, not_not, hNl, not_lt] at hω
  obtain ⟨⟨hωB, hωb⟩, hωf, hωS⟩ := hω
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
  obtain ⟨hB, hRl, hTr, hLS⟩ := pair_data (W := W) Z.hCp Z.hCσ Z.hSu Z.hLem hLift hP hG Z.hκ₂ hρ
    hρ₁ hs Z.hCW Z.hrp hab e1 e2 e3 hO hm₀ hcb hcrb (w2 j hj0).1 w1 (w2 j hj0).2
  -- in the global coordinates
  have hev : (atl D Wf).plaqueEv ((glT D Wf Z.n a).2, toZ D Wf Z.n a x) =
      (atl (sub D Z.n) Wf).plaqueEv (a.2, x) := ev_glob D Wf Z.n a x
  have hEa : PlaqueAtlasT.earlyPt (atl D Wf) j ω = (glT D Wf Z.n a, toZ D Wf Z.n a x) := by
    have h1 := glT_earlyPt D Wf Z.n j v6
    have h2 := toZ_earlyPt D Wf Z.n j v6
    rw [v13] at h1 h2
    exact Prod.ext h1.symm h2.symm
  rw [← v12] at hB hRl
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
  have hzI : x ∈ Icc (0 : Fin (1 + s + ℓ) → ℝ) 1 := hO.cube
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
  have hmain := hj₁ (atl D Wf) (glT D Wf Z.n a) (glT D Wf Z.n a') (toZ D Wf Z.n a x) j ω hj1
    hab.cmpl hab.cmpl' (by rw [hev]; exact hnear.trans hRow.1)
    (by rw [hev]; exact hRow.2 _ hO.mem _ hnear) hB.htr hB.low (by rw [hev]; exact hO.mem)
    (by rw [hev]; exact hO.good) (by rw [hev]; exact hO.sec) hYd hωB hsecL
    (by rw [v12]; exact hO.qn.trans (le_max_left _ _)) (I.relStab_le_K _)
    (by
      have h1 := (hPl j).2
      rw [hEa] at h1
      rw [hev]
      have h2 : (rows I.G j ω).1 = (I.G.dev ((atl (sub D Z.n) Wf).plaqueEv (a.2, x))).1 := by
        rw [← v10]; rfl
      rw [← h2, ← v10]; exact h1)
    (hFr hFull) hB.abs (hRl hωb) hgp' hTr (I.G.sec ω') (by rw [hω'2]) hT1 hT'
    (by rw [hprω', hlabe]) hLS
  refine pairClose_of (hr1 := I.rkP_succ_le hℓ) hEa hab.cmpl (by rw [hev]; exact hO.good)
    (by rw [hev]; exact hO.sec) hYd hWp.ne' ?_ (hZ0 (lab ω) (I.G.sec ω)).2 hmain.2
  have h1 := ln_dot_ne DL (fun ω => hFl.1.2.1 _ _ ω) (fun ω => hFl.1.2.1 _ _ ω) (j := j) v3
  rw [hEa] at h1
  exact h1

end Sat17Com
end RationalBilliards
