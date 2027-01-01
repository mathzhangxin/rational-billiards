/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec08_Matching.DiscretePatchFamily
import RationalBilliards.Sec08_Matching.DiscreteChoices
import RationalBilliards.Sec09_Counting.AbsoluteLiftsBounded
import RationalBilliards.Sec08_Matching.PatchStageData
import RationalBilliards.Sec08_Matching.PatchesWithDepth
import RationalBilliards.Sec08_Matching.TerminalNormSmallness
import RationalBilliards.Sec08_Matching.ExpansionWithSegment

/-!
# The patches of a discrete stage with their partner

`exists_discPartG`: the constants and the patches of a discrete stage, with the corrected partner
given by the correction equation, on which the terminal pairs (tex 3353–3442) depend.
-/

open MeasureTheory Set Filter Topology Matrix ProbabilityTheory
open scoped ENNReal NNReal MatrixGroups

namespace RationalBilliards
namespace Sat16Disc

open Sat16Com

open MixedCase Dynamics Moduli Thm18 GeomAtlas Sat11Com StratumCharts StageChartsV2 Sat14Disc
open StageTestsV4 StageCodingV3 Sat10Len Sat13Disc Sat15Disc DiscreteAssembly StageDiscV7
open StageIncV3 Disc38AbsTest Sat12Disc Sat15Com Sat11Depth Sat10Inc Sat7DiscMsg StratumDisc2
open Thm18.Cover Thm18.Cover.FlatBundle Sat9Sec ChartRestStage Sat12Rel Sat9Box StratumDisc
  StratumSkel PatchCharts DiscreteBuilder24 Sat8Depth

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)} {𝔐 : SurfaceModel g κ A}
  {I : StratumInputs 𝔐 μ} {lab : unitAreaLocus A → Measure (unitAreaLocus A)}
  {Wst : Measure (unitAreaLocus A) → I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)} {p : ℕ}

/-- **the patches of a discrete stage are those of `Sat16Com.mkQ`** (D): the partner is the
explicit corrected partner `PhiG` of tex 3101–3146, the hits at the retained sources satisfy
`HitsOK` (terminal lift in a compact set `L`, `‖q_j‖ ≤ C_q`, bounded lifts), so that the bounds of
`PartSupply` (Lemma 8.3, eq:yperp) hold at every matched pair, and the widths and patches are
small. It is what the terminal pairs (tex 3353–3442) use of the patches; also the lifted segment
between the two terminal ends and the closeness of the second rows of a patch (`Sat17Com.LiftAll`,
`Sat17Com.RowSm`; tex 3143–3150, 2841–2842) -/
def Made (FI : FlatInputs I.G) (Fl : ∀ k, k ≤ I.G.V.N - 2 → FlatBundle FI 0 → bSub FI k) {r : ℕ}
    (hr1 : r + 1 ≤ I.G.V.N - 2) {D : AtlasData I.G lab Wst p}
    {Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)}
    {ν : Measure (unitAreaLocus A)} [IsFiniteMeasure ν]
    {S : Set (Measure (unitAreaLocus A))} [Fact (ν (lab ⁻¹' S) ≠ 0)]
    {Kr : Set ((ℕ × (atl D Wf).𝒜) × (Fin p → ℝ))}
    {K : DiscreteConstants} {hd : K.d = I.G.V.dV} (pG : (atl D Wf).𝒜 → ℕ)
    (𝒢 : Set (ℕ × (atl D Wf).𝒜)) {lbl : ℕ × (atl D Wf).𝒜 → Measure (unitAreaLocus A)}
    {pix : ℕ × (atl D Wf).𝒜 → ℕ} {q : Bool} {LC : GeomAtlas.LabelCode (unitAreaLocus A)}
    {hlbl : Measurable lbl} {hpix : Measurable pix} {c cr δ : ℝ} {hc : 0 < c} {hcr : 0 < cr}
    {hδ : 0 < δ} {nN : ℕ} {Ln : Sat8Depth.FlatLineIn (unitAreaLocus A) (ℕ × (atl D Wf).𝒜) nN}
    {W : ℕ → unitAreaLocus A → ℝ} {Bst : ℝ} {Rs : ℕ → Set (unitAreaLocus A)} {j₀ : ℕ}
    {Gs : {s : Set (unitAreaLocus A) // MeasurableSet s}} {δy cy : {c : ℝ // 0 < c}}
    (Q : DiscPatchIn D Wf ν S (stdCode I.G (atl D Wf) hd q LC hlbl hpix hc hcr hδ) Ln W Bst Rs j₀ Kr
      δy cy Gs) : Prop :=
  ∃ (Rl : Prop) (Pln : Submodule ℝ (Fin I.G.V.dV → ℝ) → I.G.Mt → Prop) (L Vt : Set I.G.Mt)
    (Cq CW δyr ρ Rb : ℝ) (Z : PatchNum FI Fl hr1 D Wf Rl Pln Kr L Vt Cq CW δyr)
    (hP : PixOK I.G (atl D Wf) hd pG 𝒢 Rb ρ pix)
    (hG : ∀ a ∈ 𝒢, LabOK I.G (atl D Wf) lbl I.relStab a) (hρ : 0 ≤ ρ) (hρ₁ : ρ ≤ Z.r₁)
    (hs : PatchSmall K I.G.V Z.κ₂ ρ) (hW : ∀ i, Measurable (W i)) (hRs : ∀ j, MeasurableSet (Rs j))
    (hH : HitsOK ν S Z Rb 𝒢 lbl (stdCode I.G (atl D Wf) hd q LC hlbl hpix hc hcr hδ) Gs Ln W Rs j₀)
    (hw : WidOK Z c cr j₀) (hBs : max (2 / cy.1) (3 / δy.1) < Bst),
    IsCompact L ∧ 0 < δyr ∧ Q = mkQ ν S Z hP hG hρ hρ₁ hs hW hRs hH hw hBs ∧
      Sat17Com.LiftAll I.G Z.Kb L Z.ρs Z.δm Z.c₁ Z.C₂ Z.r₂ Z.θ₂ ∧ Sat17Com.RowSm I.G Z.Kb Z.r₂

section Main

variable {FI : FlatInputs I.G} {Fl : ∀ k, k ≤ I.G.V.N - 2 → FlatBundle FI 0 → bSub FI k}
  {r : ℕ} {hr1 : r + 1 ≤ I.G.V.N - 2} {D : AtlasData I.G lab Wst p}
  {Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)}
  {ν : Measure (unitAreaLocus A)} [IsProbabilityMeasure ν]
  {S : Set (Measure (unitAreaLocus A))} [Fact (ν (lab ⁻¹' S) ≠ 0)]
  {Rl : Prop} {Pln : Submodule ℝ (Fin I.G.V.dV → ℝ) → I.G.Mt → Prop}

set_option maxHeartbeats 3200000 in
/-- **The constants and the patches of a discrete stage, with the partner** (tex 1940–1968,
2943–2957, 3055–3246, 4053–4070), with `Made` in the conclusion -/
theorem exists_discPartG (GD : GeomData I) (I7 : Sec7Inputs I.G) (hιb : SecIotaBdd I.G)
    (hιs : Sat11Mix.SecIso I.G) (hΦb : PhiLocBdd I.G) (hlb : SysLB 𝔐 μ) (hsh : ShearBound 𝔐 I.G)
    (hsec : SecRegAt I.G ν) (hgood : ∀ᵐ x ∂ν, x ∈ I.G.good) (hνM : ν (μ.support)ᶜ = 0)
    (hνC : ∀ᵐ x ∂ν, ∀ q : I.G.Mt, I.G.pr q = x → I.G.comp q ∈ I.G.completeC)
    (hFl : I.IsCanonFlag FI ν Fl) (hL : LabelData ν lab) (hSm : MeasurableSet S)
    (hfacts : ∀ᵐ ζ ∂ν, lab ζ ∈ S → ∀ j : ℕ, LabFacts I lab Wst p (bwd j (lab ζ)))
    {Cq : ℝ} {δy cy : {c : ℝ // 0 < c}} {δ' : ℝ} (hδ' : 0 < δ')
    (H : StageKind FI Fl hr1 D Wf ν S Rl Pln (max Cq 0) δ')
    {pG : (atl D Wf).𝒜 → ℕ} (hpG : Measurable pG) (hpf : (range pG).Finite)
    {𝒢 : Set (ℕ × (atl D Wf).𝒜)} {lbl : ℕ × (atl D Wf).𝒜 → Measure (unitAreaLocus A)}
    (hlbl : Measurable lbl) (hU : IsUsed I (atl D Wf) lbl 𝒢) {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ Ct : Set (unitAreaLocus A), IsCompact Ct ∧ Ct ⊆ I.G.good ∧
    ∃ tF : unitAreaLocus A → ℝ,
      TermNorm I FI (Fl r (Nat.le_of_succ_le hr1)) (Fl (r + 1) hr1) tF ∧
    ∀ {Kr : Set ((ℕ × (atl D Wf).𝒜) × (Fin p → ℝ))}, RetReg (atl D Wf) Kr →
    ∀ (DL : FlagLabelIn I FI (Fl r (Nat.le_of_succ_le hr1)) (Fl (r + 1) hr1) (atl D Wf) Kr),
      DL.tF = tF →
    ∀ (Cst Cen : Set (unitAreaLocus A) → ℝ≥0)
      (hCst : ∀ C₀, IsCompact C₀ → NormBd DL C₀ (Cst C₀))
      (W : ℕ → unitAreaLocus A → ℝ) (hWD : (DL.depth hFl).IsDepth W),
    ∃ (Kb : Set I.G.Mt) (n₀ : ℕ), IsCompact Kb ∧ Kb ⊆ interior (fdom I.G) ∧
    ∀ n, n₀ ≤ n → ∀ (Nu : ℕ) (u : Code I.G → ℕ), Measurable u → (∀ a, u a < Nu) →
    ∀ (Rb ρ₁ : ℝ), 0 < ρ₁ →
    ∃ (Np Kp : ℕ) (Ap : Fin Kp → Set (Code I.G)) (ρ cw : ℝ), 0 < ρ ∧ ρ ≤ ρ₁ ∧ 0 < cw ∧
      (∀ i, Ap i ⊆ cubesIn (sub D n) Kb) ∧ (∀ i, ∀ a ∈ Ap i, ∀ a' ∈ Ap i, u a = u a') ∧
    ∃ (j₁ : ℕ) (RmP : Set ((ℕ × (atl D Wf).𝒜) × (Fin p → ℝ))) (pix : ℕ × (atl D Wf).𝒜 → ℕ),
      MeasurableSet RmP ∧
      (∀ j, stageMeas ν lab S (PlaqueAtlasT.earlyPt (atl D Wf) j ⁻¹' RmPᶜ) ≤ ε) ∧
      RmP ⊆ termSet _ Ct ∧ Measurable pix ∧ (∀ a, pix a < Np) ∧
      (∀ (K : DiscreteConstants) (hd : K.d = I.G.V.dV),
        PixOK I.G (atl D Wf) hd pG 𝒢 Rb ρ pix) ∧
    ∀ {c₀ cr₀ γL δG : ℝ} (hc₀ : 0 < c₀) (hcr₀ : 0 < cr₀) (hδG : 0 < δG), c₀ ≤ cw → cr₀ ≤ cw →
      0 ≤ γL → γL ≤ cw →
    ∀ {K : DiscreteConstants} {hd : K.d = I.G.V.dV} {q : Bool}
      (Sc : StdChoice (P := atl D Wf) hd q hlbl (stageMeas ν lab S) pG 𝒢 Rb hc₀ hcr₀ hδG),
      Sc.pix = pix → Sc.Rm ⊆ RmP → j₁ ≤ Sc.j₀ → max (2 / cy.1) (3 / δy.1) < Sc.Bst →
    ∀ {η₀ : ℝ≥0∞} {CI : ChartRestIn (atl D Wf) (stageMeas ν lab S) W Sc.Bst Sc.code},
      Sc.toChoice.IsRec (I.qnPin FI Fl hr1) Cq η₀ CI →
    ∀ (hp : 1 ≤ p) (hlblS : ∀ᵐ ω ∂ν, ∀ j, PlaqueAtlasT.earlyPt (atl D Wf) j ω ∈
        PlaqueAtlasT.hitReg (atl D Wf) j →
          Sc.code.lblR (PlaqueAtlasT.earlyPt (atl D Wf) j ω).1 = lab ω)
      {Gs : {s : Set (unitAreaLocus A) // MeasurableSet s}}
      (_ : ∀ ω ∈ Gs.1, ω ∈ VisOK I (atl D Wf) lbl lab 𝒢)
      (hGs : ∀ᵐ ω ∂(stageMeas ν lab S), ω ∈ Gs.1)
      {Cy₀ : ℝ≥0} (hY : YTail I ν δy cy Cy₀)
      (hHs : ∀ n, Sat14Com.HsecAll (sub D n) Wf ν S (DL.depth hFl).L δy.1)
      (hDH : ∀ᵐ ω ∂ν, lab ω ∈ S → ∀ j, ω ∈ (DL.depth hFl).L.H j),
    ∃ Q : StagePatches D Wf ν hνM hνC S CI Kr hWD.flat hp δy cy Gs,
      Q.n = n ∧ Made FI Fl hr1 pG 𝒢 Q ∧ Q.Npt = 1 ∧ Q.Cb = I.G.pr '' Kb ∧
      (∃ e : Q.Kp = Kp, ∀ i, Q.Ap i = Ap (Fin.cast e i)) ∧
      ∀ i, Nonempty (PatchDepthLow ((fam Q I7 hL hSm hlblS hfacts hY
        (fun j x h1 h2 => (hCst Q.Cb Q.hCb j x h1 h2).1) hHs hDH hGs (DL.depth hFl).hlbl).PBI i)
          (DL.depth hFl).L DL.tF (fun j ω => I.G.V.absP (rows I.G j ω).2) Sc.code.pc Sc.code.c
          (Real.exp (DL.Ct + Cst Q.Cb) * γL) (Cst Q.Cb) (Cen (Q.Cb ∪ Ct)) Ct) := by
  classical
  have h0 : ν (lab ⁻¹' S) ≠ 0 := Fact.out
  set ε₁ := ε / 6 with hε₁d
  have hε₁ : ε₁ ≠ 0 := (ENNReal.div_pos hε (by norm_num)).ne'
  set ε₂ := ν (lab ⁻¹' S) * ε₁ with hε₂d
  have hε₂ : ε₂ ≠ 0 := mul_ne_zero h0 hε₁
  obtain ⟨Ct, Ct₀, L, Vt, hCt, hCtg, -, hCC, hLc, hLf, hVt, hLV, hCL, hloss, hend⟩ :=
    exists_terminal FI hsec hgood hε₂
  obtain ⟨tF, htN, htF⟩ := exists_termNorm (Fl := Fl) GD hFl.1 hFl.2.1 hr1 hCt
    (Ch := fun _ => 1) measurable_const (Cc := 1) (fun ω _ _ u => by simp)
  refine ⟨Ct, hCt, hCtg, tF, htN, ?_⟩
  intro Kr hKr DL hDt Cst Cen hCst W hWD
  obtain ⟨Kb, hKb, hKbf, -, n₀, hpat⟩ := exists_discPatches I7 hιb hιs D Wf hKr
  obtain ⟨Kr', hKr', hover⟩ := exists_retReg_over GD hΦb D Wf hKb hKbf
  obtain ⟨κ₂, hκ₂, RLl, hRLm, hRLl, hRLb⟩ := H.low hKr' hε₁
  have hκ0 : 0 ≤ κ₂ := zero_le_one.trans hκ₂
  obtain ⟨Cp, Cσ, jB, Bad, hCp, hCσ, hBad, r₁, hr₁, θ₁, hθ₁, hSu⟩ := H.sup hKb hLc hκ0 hε₂
  obtain ⟨RbK, hRbK⟩ := hKb.exists_bound_of_continuousOn (f := fun q => eucl (I.G.dev q).2)
    (continuous_eucl.comp (continuous_snd.comp I.G.dev_cont)).continuousOn
  have hCbc : IsCompact (I.G.pr '' Kb) := hKb.image I.G.pr_cont
  refine ⟨Kb, n₀, hKb, hKbf, fun n hn Nu u hum hub Rb ρ₁ hρ₁ => ?_⟩
  obtain ⟨ρs, hρs, δ₀, hδ₀, c₁, hc₁, C₂, hC₂, hpat⟩ := hpat n hn
  obtain ⟨δm, hδm, hδδ, hδl⟩ := exists_margin p hδ₀ hε₁
  obtain ⟨r₂, hr₂, θ₂, hθ₂, CT, hLem, hLift, hRow⟩ :=
    Sat17Com.exists_lem85S hlb hsh hKb hLc hLf hVt hLV hρs hδm hc₁ hC₂.le
  obtain ⟨Kp₀, Ap₀, a1, a2, a3, a4, a5, a6⟩ := hpat δm hδδ r₂ hr₂
  -- the patches refined by the index of the user
  let Ap : Fin (Kp₀ * Nu) → Set (Code I.G) := fun k =>
    Ap₀ (finProdFinEquiv.symm k).1 ∩ u ⁻¹' {((finProdFinEquiv.symm k).2 : ℕ)}
  have hApm : ∀ i, MeasurableSet (Ap i) := fun i => (a1 _).inter (hum (measurableSet_singleton _))
  have hAps : ∀ i, Ap i ⊆ Ap₀ (finProdFinEquiv.symm i).1 := fun i => inter_subset_left
  set CW := Real.exp (DL.Ct + Cst (I.G.pr '' Kb)) with hCW
  let Z : PatchNum FI Fl hr1 D Wf Rl Pln Kr L Vt (max Cq 0) CW δ' :=
    { Kb := Kb, hKb := hKb, hKbf := hKbf, n := n, Kp := Kp₀ * Nu, Ap := Ap, hAp := hApm
      hfull := fun i => (hAps i).trans (a2 _)
      hcov := fun j ω hω hK => by
        obtain ⟨i, hi⟩ := mem_iUnion.1 (a4 j ω hω hK)
        refine mem_iUnion.2 ⟨finProdFinEquiv (i, ⟨u (rdQ D Wf n j ω).1.2, hub _⟩), ?_⟩
        simp only [Ap, Equiv.symm_apply_apply]
        exact ⟨hi, rfl⟩
      hbox := fun i y hy => a5 _ y (hAps i hy)
      κ₂ := κ₂, hκ₂ := hκ0, Bad := Bad, Cp := Cp, hCp := hCp, Cσ := Cσ, hCσ := hCσ, r₁ := r₁
      θ₁ := θ₁, hSu := hSu, ρs := ρs, δm := δm, c₁ := c₁, C₂ := C₂, r₂ := r₂, θ₂ := θ₂, CT := CT
      hLem := hLem, rp := r₂, hrp := le_rfl
      hPB := fun i a ha a' ha' => a6 _ a (hAps i ha) a' (hAps i ha')
      hCW := (Real.exp_pos _).le }
  -- the smallness conditions
  set Cf := Cst (I.G.pr '' Kb) with hCf
  set Ce := Cen (I.G.pr '' Kb ∪ Ct) with hCe
  set LF : ℝ≥0 := ⟨cFL I.G.V, cFL_nonneg _⟩ with hLF
  obtain ⟨C₁, hC₁, e₀, he₀, hsm⟩ := hsm_ok Cf Ce 1 LF Cq
  have hcF := cFL_nonneg I.G.V; have hcA := cAP_nonneg I.G.V
  let K₀ : DiscreteConstants :=
    { d := I.G.V.dV, m := 0, B := 0, q := 0, ρb := 1, a₀ := 1 / 4, C := 0, C₀ := 0, KJ := 1,
      Crest := 0, Cinc := 1, Cgap := 0, hB := le_rfl, hρb := one_pos, ha₀ := by norm_num,
      ha₀' := by norm_num, hC := le_rfl, hC₀ := le_rfl, hKJ := one_pos, hCrest := le_rfl,
      hCinc := one_pos }
  set M₁ := 2 * cFL I.G.V + (I.G.V.N + 1) + cAP I.G.V * (I.G.V.dV + 1) with hM₁
  have hM₁0 : 0 < M₁ := by positivity
  obtain ⟨ρ, hρ, hρt, hρS⟩ := exists_patchSmall K₀ I.G.V hκ0
    (t := min (min ρ₁ r₁) (e₀ / M₁)) (lt_min (lt_min hρ₁ hr₁) (by positivity))
  have hρa : ρ ≤ ρ₁ := hρt.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hρb : ρ ≤ r₁ := hρt.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hρc : M₁ * ρ ≤ e₀ := by
    have := hρt.trans (min_le_right _ _)
    rwa [le_div_iff₀' hM₁0] at this
  obtain ⟨Np, pix, b1, b2, b3, b4⟩ := exists_pix_uniform I.G (atl D Wf) hpG hpf hU.1 (max Rb RbK)
    DL.hln hρ
  -- the widths
  set Mw := cWid I.G.V κ₂ CW with hMw
  have hMw0 : 0 ≤ Mw := cWid_nonneg _ hκ0 (Real.exp_pos _).le
  set Mγ := (Cf : ℝ) * (Ce * (1 : ℝ≥0)) * CW with hMγ
  have hMγ0 : 0 ≤ Mγ := by positivity
  set cw := min (θ₂ / (Cp * Mw + 1)) (min e₀ (e₀ / (Mγ + 1))) with hcw
  have hcw0 : 0 < cw := lt_min (by positivity) (lt_min he₀ (by positivity))
  have hcw1 : Cp * (Mw * cw) ≤ θ₂ := by
    have h1 : cw ≤ θ₂ / (Cp * Mw + 1) := min_le_left _ _
    rw [le_div_iff₀ (by positivity)] at h1
    nlinarith [hcw0.le, mul_nonneg hCp hMw0]
  have hcw2 : cw ≤ e₀ := (min_le_right _ _).trans (min_le_left _ _)
  have hcw3 : Mγ * cw ≤ e₀ := by
    have h1 : cw ≤ e₀ / (Mγ + 1) := (min_le_right _ _).trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at h1
    nlinarith [hcw0.le]
  obtain ⟨jσ, hjσ⟩ := exists_late_exp hδ' (Cσ * (Cp * (Mw * cw))) (lt_min hθ₁ hθ₂)
  obtain ⟨jb, hjb⟩ : ∃ jb : ℕ, Rl → ∀ j, jb ≤ j → ν {ω | 1 < bT I FI Fl hr1 j ω} ≤ ε₂ := by
    by_cases h : Rl
    · obtain ⟨jb, h1⟩ := H.bdd h hε₂; exact ⟨jb, fun _ => h1⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  set j₁ := max (max jB jb) (max jσ 1) with hj₁
  have l1 : jB ≤ j₁ := (le_max_left _ _).trans (le_max_left _ _)
  have l2 : jb ≤ j₁ := (le_max_right _ _).trans (le_max_left _ _)
  have l3 : jσ ≤ j₁ := (le_max_left _ _).trans (le_max_right _ _)
  have l4 : 1 ≤ j₁ := (le_max_right _ _).trans (le_max_right _ _)
  -- the retained visits
  have hhit : ∀ j, ∀ᵐ ω ∂(stageMeas ν lab S), PlaqueAtlasT.earlyPt (atl D Wf) j ω ∈
      PlaqueAtlasT.hitReg (atl D Wf) j := fun j => ae_stageMeas_of_ae ν
    (ae_iff.2 (PlaqueAtlasT.earlyPt_mem_ae (atl D Wf) ν hνM hνC j))
  let Qs : ℕ → Set (unitAreaLocus A) := fun j => {ω | ω ∈ Ct₀ ∧ ω ∈ marG (sub D n) Wf δm j ∧
    Pln (LinearMap.range (labFrame I.G (atl D Wf)
      (PlaqueAtlasT.earlyPt (atl D Wf) j ω).1).mulVecLin) (secAtJ I.G j ω) ∧
    (j₁ ≤ j → ω ∉ Bad j) ∧ (j₁ ≤ j → Rl → bT I FI Fl hr1 j ω ≤ 1)}
  have hQs : ∀ j, stageMeas ν lab S (Qs j)ᶜ ≤ 4 * ε₁ := fun j => by
    have s1 : stageMeas ν lab S Ct₀ᶜ ≤ ε₁ := Sat14Com.stage_share h0 _ hloss.le
    have s2 : stageMeas ν lab S (marG (sub D n) Wf δm j)ᶜ ≤ ε₁ :=
      (measure_marG_le (sub D n) Wf I7 hL hSm hfacts δm j).trans hδl
    have s3 : stageMeas ν lab S {ω | ¬ (j₁ ≤ j → ω ∉ Bad j)} ≤ ε₁ := by
      by_cases hj : j₁ ≤ j
      · refine (measure_mono fun ω hω => ?_).trans (Sat14Com.stage_share h0 _
          (hBad j (l1.trans hj)))
        simpa [hj] using hω
      · simp [hj]
    have s4 : stageMeas ν lab S {ω | ¬ (j₁ ≤ j → Rl → bT I FI Fl hr1 j ω ≤ 1)} ≤ ε₁ := by
      by_cases hj : j₁ ≤ j
      · by_cases hR : Rl
        · refine (measure_mono fun ω hω => ?_).trans (Sat14Com.stage_share h0 _
            (hjb hR j (l2.trans hj)))
          simpa [hj, hR] using hω
        · simp [hR]
      · simp [hj]
    have s5 : stageMeas ν lab S {ω | ¬ Pln (LinearMap.range (labFrame I.G (atl D Wf)
      (PlaqueAtlasT.earlyPt (atl D Wf) j ω).1).mulVecLin) (secAtJ I.G j ω)} = 0 :=
      ae_iff.1 (H.pln.mono fun ω h => h j)
    have hsub : (Qs j)ᶜ ⊆ (Ct₀ᶜ ∪ (marG (sub D n) Wf δm j)ᶜ) ∪
        ({ω | ¬ (j₁ ≤ j → ω ∉ Bad j)} ∪ {ω | ¬ (j₁ ≤ j → Rl → bT I FI Fl hr1 j ω ≤ 1)}) ∪
          {ω | ¬ Pln (LinearMap.range (labFrame I.G (atl D Wf)
            (PlaqueAtlasT.earlyPt (atl D Wf) j ω).1).mulVecLin) (secAtJ I.G j ω)} := by
      intro ω hω
      by_contra hc
      simp only [mem_union, not_or, mem_compl_iff, mem_ofPred_eq, not_not] at hc
      exact hω ⟨hc.1.1.1, hc.1.1.2, hc.2, hc.1.2.1, hc.1.2.2⟩
    calc _ ≤ _ := measure_mono hsub
      _ ≤ ((ε₁ + ε₁) + (ε₁ + ε₁)) + 0 := (measure_union_le _ _).trans (add_le_add
          ((measure_union_le _ _).trans (add_le_add ((measure_union_le _ _).trans
            (add_le_add s1 s2)) ((measure_union_le _ _).trans (add_le_add s3 s4)))) s5.le)
      _ = 4 * ε₁ := by ring
  obtain ⟨RLq, hq1, hq2, hq3⟩ := exists_visitSet hhit Qs hQs
  have htm : MeasurableSet (termSet (atl D Wf) Ct) := measurableSet_termSet _ hCt.measurableSet
  have htl : ∀ j, stageMeas ν lab S (PlaqueAtlasT.earlyPt (atl D Wf) j ⁻¹'
      (termSet (atl D Wf) Ct)ᶜ) ≤ ε₁ := fun j =>
    (loss_termSet_le (atl D Wf) _ (stageMeas_ac ν hνM) (ae_stageMeas_of_ae ν hνC) Ct j).trans
      ((measure_mono (compl_subset_compl.2 hCC)).trans (Sat14Com.stage_share h0 _ hloss.le))
  refine ⟨Np, Kp₀ * Nu, Ap, ρ, cw, hρ, hρa, hcw0, fun i => (hAps i).trans (a3 _),
    fun i a ha a' ha' => (show u a = _ from ha.2).trans (show u a' = _ from ha'.2).symm,
    j₁, RLq ∩ RLl ∩ termSet (atl D Wf) Ct, pix, (hq1.inter hRLm).inter htm, fun j => ?_,
    inter_subset_right, b1, b2, fun K hd => ?_, ?_⟩
  · have hsub : PlaqueAtlasT.earlyPt (atl D Wf) j ⁻¹' (RLq ∩ RLl ∩ termSet (atl D Wf) Ct)ᶜ ⊆
        (PlaqueAtlasT.earlyPt (atl D Wf) j ⁻¹' RLqᶜ ∪ PlaqueAtlasT.earlyPt (atl D Wf) j ⁻¹' RLlᶜ) ∪
          PlaqueAtlasT.earlyPt (atl D Wf) j ⁻¹' (termSet (atl D Wf) Ct)ᶜ := by
      intro ω hω
      by_contra hc
      simp only [mem_union, not_or, mem_preimage, mem_compl_iff, not_not] at hc
      exact hω ⟨⟨hc.1.1, hc.1.2⟩, hc.2⟩
    calc _ ≤ _ := measure_mono hsub
      _ ≤ (4 * ε₁ + ε₁) + ε₁ := (measure_union_le _ _).trans (add_le_add
          ((measure_union_le _ _).trans (add_le_add (hq2 j) (hRLl j))) (htl j))
      _ = 6 * ε₁ := by ring
      _ = ε := ENNReal.mul_div_cancel (by norm_num) (by norm_num)
  · obtain ⟨h1, h2⟩ := b4 K hd
    exact ⟨h1, fun a a' h ha hr => h2 a a' h ha (hr.trans (le_max_left _ _))⟩
  intro c₀ cr₀ γL δG hc₀ hcr₀ hδG hcc hcrc hγ0 hγc K hd q Sc hSp hSR hSj hBs η₀ CI hCI hp hlblS Gs
    hGsV hGs Cy₀ hY hHs hDH
  subst hSp
  have hP : PixOK I.G (atl D Wf) hd pG 𝒢 (max Rb RbK) ρ Sc.pix := b4 K hd
  have hPS : PatchSmall K I.G.V Z.κ₂ ρ := patchSmall_congr (K := K₀) rfl hd hρS
  have hW : ∀ i, Measurable (W i) := hWD.flat.hW
  set CR := stageCR (atl D Wf) ν hνM hνC lab S CI.toV2 with hCR
  have hRs : ∀ j, MeasurableSet (CR.ι j ⁻¹' CR.Rt) := fun j => CR.hι j CR.measurableSet_Rt
  have hj₀ : CR.j₀ = Sc.j₀ := j₀_of_isRec hCI
  have hCq : CR.Cq = Cq := by obtain ⟨K₁, -, -, h, -⟩ := hCI; exact h
  have hqn : CR.qn = I.qnPin FI Fl hr1 := qn_of_isRec hCI
  have hj₁₀ : j₁ ≤ CR.j₀ := by rw [hj₀]; exact hSj
  have hw : WidOK Z c₀ cr₀ CR.j₀ := ⟨cw, hcc, hcrc, hcw1, fun j hj => by
    have h1 := hjσ j (l3.trans (hj₁₀.trans hj))
    have h2 : Cσ * Real.exp (-(δ' * j)) * (Cp * (Mw * cw)) =
      Real.exp (-(δ' * j)) * (Cσ * (Cp * (Mw * cw))) := by ring
    exact ⟨h2.le.trans (h1.trans (min_le_left _ _)), h2.le.trans (h1.trans (min_le_right _ _))⟩⟩
  have hHg : ∀ j, (DL.depth hFl).L.H j ⊆ I.G.good := DL.hHg
  have hH : HitsOK ν S Z (max Rb RbK) 𝒢 lbl Sc.code Gs (DL.depth hFl).L W
      (fun j => CR.ι j ⁻¹' CR.Rt) CR.j₀ := by
    intro i j hj a x hx hR
    have hjj : j₁ ≤ j := hj₁₀.trans hj
    obtain ⟨v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14⟩ :=
      hit_vis hHg Z.hfull hx rfl
    set ω := PlaqueAtlasT.toZero (atl (sub D Z.n) Wf) j (a, x) with hω
    have hR' : PlaqueAtlasT.earlyPt (atl D Wf) j ω ∈ CR.Rt := hR
    obtain ⟨r1, r2⟩ := (CR.mem_Rt_iff (j := j) rfl).1 hR'
    have r1' : CR.qn j ω ≤ CR.Cq := by
      have e : PlaqueAtlasT.toZero (atl D Wf) j (PlaqueAtlasT.earlyPt (atl D Wf) j ω) = ω :=
        PlaqueAtlasT.toZero_earlyPt _ j ω v14
      have r1'' : CR.qn j (PlaqueAtlasT.toZero (atl D Wf) j
        (PlaqueAtlasT.earlyPt (atl D Wf) j ω)) ≤ CR.Cq := r1
      rwa [e] at r1''
    have r3 := hSR (Sat13Disc.Rg_subset_Rm hCI r2)
    obtain ⟨t1, t2, t3, t4, t5⟩ := hq3 j ω v14 r3.1.1
    have hxI : x ∈ Icc (0 : Fin p → ℝ) 1 :=
      ⟨fun k => (hx.2.2.1 k (mem_univ k)).1, fun k => (hx.2.2.1 k (mem_univ k)).2.le⟩
    have hKx : (atl (sub D Z.n) Wf).plaqueEv (a.2, x) ∈ Kb :=
      (Z.hPB i _ v1 _ v1).mem x hxI
    have hbase : SL2.aSL (-(j : ℝ)) • ω ∈ I.G.pr '' Kb := by
      refine ⟨_, hKx, ?_⟩
      rw [← v10, secAtJ, I.G.pr_sec _ ((I.G.smul_mem_support_iff _ _).2 v7.2)]
    have hlow := hRLb j ω v14 r3.1.2 (hover j ω v6 (by
      show secAtJ I.G j ω ∈ Kb
      rw [v10]; exact hKx))
    obtain ⟨u1, u2, u3⟩ := hGsV ω v5 j v14
    have hrw := (stratum_rows I.G (atl D Wf) v6 v14.2).2
    have hrow : eucl (labRow I.G (atl D Wf) (PlaqueAtlasT.earlyPt (atl D Wf) j ω).1) ≤
        max Rb RbK := by
      rw [hrw]
      have e : (rows I.G j ω).2 = (I.G.dev ((atl (sub D Z.n) Wf).plaqueEv (a.2, x))).2 := by
        rw [← v10]; rfl
      rw [e]
      exact ((le_abs_self _).trans (hRbK _ hKx)).trans (le_max_right _ _)
    rw [v11] at u1 u3 hrow hlow
    refine ⟨⟨hxI, hKx, v8, v9, ?_, ?_, ?_, ?_, ⟨u1, hrow, u3, hlow⟩, ?_, ?_⟩, ?_⟩
    · rw [← v12]; exact t4 hjj
    · rw [← v12]; exact hCL _ t1
    · rw [← v12]
      rw [hqn, hCq] at r1'
      exact r1'.trans (le_max_left _ _)
    · rw [← v11, ← v10]; exact t3
    · rw [← v12]
      exact exp_depth_le hFl DL (hCst _ hCbc) hWD (l4.trans hjj) v3 hbase
    · intro h; rw [← v12]; exact t5 hjj h
    · have h5 : (PlaqueAtlasT.earlyPt (atl (sub D Z.n) Wf) j ω).2 ∈ Sat15Rel.marSet p δm := by
        refine t2 ?_
        rw [v13]
        exact ⟨hx.1, Z.hfull i v1, hx.2.2.1, hx.2.2.2.1, hx.2.2.2.2.1, mem_univ _⟩
      rw [v13] at h5
      exact h5
  let Q : StagePatches D Wf ν hνM hνC S CI Kr hWD.flat hp δy cy Gs :=
    mkQ ν S Z hP hU.2 hρ.le hρb hPS hW hRs hH hw hBs
  refine ⟨Q, rfl, ⟨_, _, _, _, _, _, _, _, _, Z, hP, hU.2, hρ.le, hρb, hPS, hW, hRs, hH, hw, hBs,
    hLc, hδ', rfl, hLift, hRow⟩, rfl, rfl, ⟨rfl, fun i => rfl⟩, fun i => ⟨?_⟩⟩
  have hγN : 0 ≤ (Cf : ℝ) * (Ce * (1 : ℝ≥0)) * (Real.exp (DL.Ct + Cst (I.G.pr '' Kb)) * γL) := by
    positivity
  have hδ1 : 0 ≤ 2 * (cFL I.G.V * ρ) + (I.G.V.N + 1) * ρ := by positivity
  have hδ2 : 0 ≤ cAP I.G.V * ((I.G.V.dV + 1) * ρ) := by positivity
  have hG1 : ∀ᵐ ω ∂(stageMeas ν lab S), ω ∈ lblG0 ν (atl D Wf) Sc.code lab :=
    ae_stageMeas_of_ae ν (by
      have h := measure_eq_zero_iff_ae_notMem.1 (lblG0_compl_null hlblS)
      exact h.mono fun ω h => not_not.1 h)
  have hH2 : ∀ᵐ ω ∂(stageMeas ν lab S), ∀ j, ω ∈ HLn Gs (DL.depth hFl).L j := by
    filter_upwards [ae_stageMeas_of_ae ν hDH, ae_stageMeas_lab_mem ν hL.meas hSm, hGs] with ω a b c
    exact fun j => ⟨⟨a b j, a b 0⟩, c⟩
  exact mkDepth (hFl := hFl) (Bst := Sc.Bst) ν S Z DL hP hU.2 hρ.le hρb hPS hW hRs hH hw hBs b3 I7
    hL hSm hfacts hG1 hH2 i _ hend (by rw [hDt]; exact htF DL) LF
    ⟨_, hδ1⟩ ⟨_, hδ2⟩ ⟨_, hγN⟩ C₁ le_rfl le_rfl le_rfl le_rfl hC₁ (by
      have hγe : (Cf : ℝ) * (Ce * (1 : ℝ≥0)) * (Real.exp (DL.Ct + Cst (I.G.pr '' Kb)) * γL) ≤
          e₀ := by
        have e : (Cf : ℝ) * (Ce * (1 : ℝ≥0)) * (Real.exp (DL.Ct + Cst (I.G.pr '' Kb)) * γL) =
          Mγ * γL := by rw [hMγ, hCW]; ring
        rw [e]; exact (mul_le_mul_of_nonneg_left hγc hMγ0).trans hcw3
      have h1 : 2 * (cFL I.G.V * ρ) + (I.G.V.N + 1) * ρ ≤ e₀ := by
        refine le_trans ?_ hρc
        rw [hM₁]
        have : 0 ≤ cAP I.G.V * (I.G.V.dV + 1) * ρ := by positivity
        linarith
      have h2 : cAP I.G.V * ((I.G.V.dV + 1) * ρ) ≤ e₀ := by
        refine le_trans ?_ hρc
        rw [hM₁]
        have : 0 ≤ (2 * cFL I.G.V + (I.G.V.N + 1)) * ρ := by positivity
        linarith
      have := hsm _ _ _ c₀ hδ1 h1 hδ2 h2 hγN hγe hc₀.le (hcc.trans hcw2)
      rw [hCq]
      exact this)

end Main

end Sat16Disc
end RationalBilliards
