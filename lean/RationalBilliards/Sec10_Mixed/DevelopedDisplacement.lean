/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec10_Mixed.RowSteps
import RationalBilliards.Sec10_Mixed.CorrectionAtRow

/-!
# The developed displacement at the rows of a mixed stage

At every row of a patch and all late visits the correction equation has a small solution `v₀`, and
`d⁻¹ T v₀` is close to a vector of `Q` (`StageMixPre.row_corr`; eq. (10.3), tex 4192–4256).
-/

open MeasureTheory Set Filter Matrix ProbabilityTheory
open scoped ENNReal NNReal MatrixGroups CompactlySupported Topology BoundedContinuousFunction

namespace RationalBilliards
namespace MixRel22

open StageChartsV2 StageForecastV3
open StageMixedV7 StageMixedV8 StageGraphObjs LabelMeas
open MixedForecast MixedCase StratumMixed MixedAssembly StageMixedV6
open Dynamics Moduli StratumCharts StageCodingV3 StageIncV3 StageLossV4
open StratumSkel StratumDisc StratumDisc2 ExperimentCore DiscreteAssembly StratumExp Thm18
  Thm18.StratumInputs Meas77 StageTestsV4 StageGoodBlocks StageDiscV7
open ForecastWire StageMixRelV9 CDQ DiscreteBuilder
open DiscreteLoss PatchCharts DiscreteBuilder21 MixRel21 Sat7Mix Sat8Mix Sat9Mix Sat10Mix Sat11Mix
  Sat14Mix Sat15Mix Sat16Mix Sat17Mix
open Sat10Inc (atl)
open DiscreteBuilder22
open Thm18.CanonData Thm18.GeomCoords Thm18.Stage717 Sheets717 GeomIn717

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)} {𝔐 : SurfaceModel g κ A}

open Sat17Mix RelLists76
open Sat10Inc (ELab bwd)
open Sat18Mix
open scoped InnerProductSpace

section Steps

variable {I : StratumInputs 𝔐 μ} {Fm : I.RelModelIn} {GD : GeomData I}
    {FI : FlatInputs I.G}
    {Fl : ∀ k, k ≤ I.G.V.N - 2 → Cover.FlatBundle FI 0 → Cover.FlatBundle.bSub FI k} {l : ℕ}
    {hl : l + 2 ≤ I.G.V.N - 2}
    {lab : unitAreaLocus A → Measure (unitAreaLocus A)}
    {Wst : Measure (unitAreaLocus A) → I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)} {p : ℕ}
    {D : GeomAtlas.AtlasData I.G lab Wst p}
    {Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)}
    {ν : Measure (unitAreaLocus A)} [IsFiniteMeasure ν] {hνM : ν (μ.support)ᶜ = 0}
    {hνC : ∀ᵐ x ∂ν, ∀ q : I.G.Mt, I.G.pr q = x → I.G.comp q ∈ I.G.completeC}
    {hL : LabelData ν lab}
    {S : Set (Measure (unitAreaLocus A))} {hS : MeasurableSet S} [Fact (ν (lab ⁻¹' S) ≠ 0)]
    {E : Set (unitAreaLocus A)} {K : MixedConstants} {Irt lamI lamJ γ bud : ℝ} {h : ℕ}
    {dw dq : ℕ} {Pc : CaseParam.PCoord I (Lbl I) dw dq}
    {lq : Lbl I → I.G.Cmp × (Fin I.G.V.dV → ℝ) → Fin dq → ℝ}
    {hlq : Measurable fun x : Lbl I × (I.G.Cmp × (Fin I.G.V.dV → ℝ)) => lq x.1 x.2}
    {Bq : Lbl I → Matrix (Fin dq) (Fin (dq - 1)) ℝ} {hBq : Measurable Bq} {UseFr : Prop}
    {εb : ℝ≥0∞} {εI Cret lamB Cm : ℝ} {Is7 : Sec7Inputs I.G} {hdw : p = dw + 1}
    {Gd : Set (unitAreaLocus A)}
    {HS : StageSrc D GD hL.meas Pc lq hlq Bq (¬ UseFr) ν S Gd} {εg : ℝ≥0∞}
    {Gr : Sat10Rel.StageGraph Fm ν lab S εg}
    (T : StageMixPre I Fm GD FI Fl hl D Wf ν hνM hνC hL S hS E K Irt lamI lamJ γ bud h Pc lq hlq
      Bq hBq UseFr εb εI Cret lamB Cm Is7 hdw Gd HS Gr)

variable {T}

set_option maxHeartbeats 1600000 in
/-- **the two labels of a row are in one matching cell** (tex 2897–2899, 4170–4179) -/
theorem StageMixPre.row_cel {i : Fin T.Qp.Kp} {Eg : ℕ → Set ((ℕ × (atl D Wf).𝒜) × (Fin p → ℝ))}
    {Exc : ℕ → ℕ → Set ((ℕ × (atl D Wf).𝒜) × (Fin p → ℝ))} {N j : ℕ}
    {ll : (ℤ × (ℕ × ELab I p)) × (ℕ × (atl D Wf).𝒜)} {t : Fin (p + 1) → ℝ}
    (h : (ll, t) ∈ T.Rows i Eg Exc N j) :
    (mixDat D Wf Pc.D (DmL Pc.D lq hlq Bq) T.hd T.Qp.px (αS Pc lq) UseFr T.ρb T.cz
        T.ct).lcode ll.2 = (mixDat D Wf Pc.D (DmL Pc.D lq hlq Bq) T.hd T.Qp.px (αS Pc lq) UseFr T.ρb
          T.cz T.ct).lcode (glE D Wf Pc.D (DmL Pc.D lq hlq Bq) ll.1.2) := by
  have hz : (zrP T.Qp.R j (ll.1.2, t), ll.2) ∈ prSet T.Qp i N j := h.2.2.2.2.2.2.2.2.2.2
  have hc := hz.2.2.2.2.2.2.2.2.1
  have hv := h.2.2.1
  have hP := h.1
  set ω := zrP T.Qp.R j (ll.1.2, t) with hω
  have hsg := HS.hGd2 ω h.2.1 j
  have hv' : ((0 : ℤ), ((T.Qp.M (hνM := hνM) (hνC := hνC) HS hdw (T.Z.toV2 T.Bst)).ιp i j ω).1) =
      ll.1 := (congrFun (v_W0 (T.Qp.M (hνM := hνM) (hνC := hνC) HS hdw (T.Z.toV2 T.Bst)) i N j)
        ω).symm.trans hv
  have ha : ll.1.2 = (j, ((Sat15Mix.RdE D GD D.hlab Pc hlq Bq T.Qp.hLq).r
      (Sat10Inc.secAtJ I.G j ω)).1) :=
    (congrArg Prod.snd hv').symm.trans (T.Qp.rd_hit (T.Qp.mem_A.1 hP).1)
  have hgs := Sat16Com.gsL_src (D := D) (Wf := Wf) (GD := GD) (hlab := D.hlab) (hLq := T.Qp.hLq)
    (K := K.dc) (hd := T.hd) hsg hdw
  have hb : glE D Wf Pc.D (DmL Pc.D lq hlq Bq) ll.1.2 =
      Sat17Com.bSr D Wf GD Pc hlq Bq T.Qp.hLq j ω := by rw [ha]; exact glE_of hgs.1
  rw [hb]
  exact hc

/-- the growth events of a late retained row -/
theorem StageMixPre.row_growGood {Ch : LenChart I l} {Λ : LenConst I FI Fl hl T.hd ν Ch}
    {Gc : GrowC I FI Fl hl ν} {u : ℕ} {i : Fin T.Qp.Kp}
    {Exc : ℕ → ℕ → Set ((ℕ × (atl D Wf).𝒜) × (Fin p → ℝ))} {N j : ℕ}
    {ll : (ℤ × (ℕ × ELab I p)) × (ℕ × (atl D Wf).𝒜)} {t : Fin (p + 1) → ℝ}
    (h : (ll, t) ∈ T.Rows i (rowE (atl D Wf) Λ Gc u) Exc N j) :
    PlaqueAtlasT.earlyPt (atl D Wf) j (zrP T.Qp.R j (ll.1.2, t)) ∈ PlaqueAtlasT.hitReg (atl D Wf) j
        ∧
      GrowGood I FI Fl hl Gc.εr Gc.δ j (zrP T.Qp.R j (ll.1.2, t)) := by
  have hh := (PlaqueAtlasT.earlyPt_mem_iff (atl D Wf) j (zrP T.Qp.R j (ll.1.2, t))).2
    (((atl D Wf).earlyPt_mem_iff j _).2 (HS.hGd2 _ h.2.1 j).1)
  exact ⟨hh, growGood_of_notMem hh fun h' => h.2.2.2.2.2.2.1 (Or.inl h')⟩

set_option maxHeartbeats 1600000 in
/-- **the facts of a pair of labels at a hit with equal cells** (tex 4096–4137, 4158–4168): the
setting of the pair, the facts of its source, the transversality -/
theorem StageMixPre.src_row (hp : p = dw + 1) (i : Fin T.M.Kp) {j : ℕ} (hj : T.jl₀ ≤ j)
    {ω : unitAreaLocus A} (hω : ω ∈ patchHs (T.M.ιp i) (T.M.Hcp i) j)
    (hg : ω ∈ srcV I FI Fl lab Wst Pc.D (DmL Pc.D lq hlq Bq) (¬ UseFr) (iM I.G.V.N l) j)
    (hB : T.CR.ι j ω ∉ T.Bad) (hR : T.CR.ι j ω ∈ T.CR.Rt) {N : ℕ}
    {w : (ℤ × T.M.𝒜p) × T.CR.𝒜} (hv : T.M.v i N j ω = w.1)
    (hc : T.Cd.lcode w.2 = T.Cd.lcode ((T.PB i).gl w.1.2)) {Ch : LenChart I l}
    (Λ : LenConst I FI Fl hl T.hd ν Ch) (u : ℕ) :
    PairFacts (T.Geo j (lwP (T.PB i).gl w)) (T.Obj.φ j (lwP (T.PB i).gl w))
      (T.Obj.x j (lwP (T.PB i).gl w)) (T.Qp.X₀p w.1.2) (T.Qp.Wrp w.1.2)
      (T.Obj.α j (lwP (T.PB i).gl w).1.2) ∧
    RowSrc (mixSpec I FI Fl hl T.hd Λ lab Pc.D (DmL Pc.D lq hlq Bq) p u) j ω
      (T.Geo j (lwP (T.PB i).gl w)) (cubeRow (T.Qp.X₀p w.1.2) (T.Qp.Wrp w.1.2) (T.cubeP i j ω))
      (T.Obj.α j (lwP (T.PB i).gl w).1.2) ∧ (T.Geo j (lwP (T.PB i).gl w)).Tr := by
  obtain ⟨⟨m, a'⟩, b⟩ := w
  have hv' : ((0 : ℤ), (T.M.ιp i j ω).1) = (m, a') :=
    (congrFun (v_W0 T.M i N j) ω).symm.trans hv
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hv'
  obtain ⟨h1, h2⟩ := pairFacts_src (hd := T.hd) hg.1 hp (T.hglS i j ω hω) (T.hpinL j _)
    (T.hspan i j ω hω) (T.hrowC i j ω hω)
    (mixFt I.G (atl D Wf) T.hd (mvU I (atl D Wf) D.lbl Pc.D (DmL Pc.D lq hlq Bq) T.hd) b)
    (T.Nf ((T.PB i).gl (T.M.ιp i j ω).1)) (dj j * T.αf j ((T.PB i).gl (T.M.ιp i j ω).1))
  exact ⟨h1,
    { rows := ⟨T.hrowC i j ω hω, congrArg (toEn I.G T.hd) h2⟩
      flag := fun Eh hEh hE => iE_src (hd := T.hd) hg.1 hp (T.hglS i j ω hω) (T.hspan i j ω hω)
        (T.hrowC i j ω hω) hEh (perp_rows hE.1)
      tr := exists_flatT T.hd j ω
      mix := ⟨hg.1.2.2.2.2.1, isM_src (hd := T.hd) hg.1 hp (T.hglS i j ω hω) (T.hpinL j _)⟩ },
    (T.brBd_row hp i j hj ω hω hg hB hR b (hc.trans (T.lcode_gl hp i j ω hω))).1⟩

set_option maxHeartbeats 3200000 in
/-- **the correction and the developed displacement at the rows** (tex 4189–4271).  Order of the
constants: the compact set `L`, the constants `Λ, G_c`; the two errors `b₀, e₁`; then the first late
visit `J`, for every test length `u` and every choice of exceptional sets -/
theorem StageMixPre.row_corr {L : Set I.G.Mt} (hLc : IsCompact L) {Ct : TermNum}
    (hLift : ∀ j, T.jl₀ ≤ j → ∀ ω,
      (stageCR (atl D Wf) ν hνM hνC lab S (T.Z.toV2 T.Bst)).ι j ω ∈ PlaqueAtlasT.hitReg (atl D Wf) j
          →
      (stageCR (atl D Wf) ν hνM hνC lab S (T.Z.toV2 T.Bst)).ι j ω ∈
        (stageCR (atl D Wf) ν hνM hνC lab S (T.Z.toV2 T.Bst)).Rt →
      (stageCR (atl D Wf) ν hνM hνC lab S (T.Z.toV2 T.Bst)).ι j ω ∉ T.Bad →
        LiftBd I FI Fl hl T.hd lab Pc.D (DmL Pc.D lq hlq Bq) L Ct j ω)
    (hιs : Sat11Mix.SecIso I.G) (hGd : T.GdOK) (hFA : FirstAt D)
    (hiso : ∀ v ∈ I.G.V.K, ∀ w ∈ I.G.V.K,
      Sat10Len.relP I.G.V v ⬝ᵥ Sat10Len.relP I.G.V w = v ⬝ᵥ w)
    (hAng : T.AngOk) (i : Fin T.Qp.Kp) (Cc : ℝ)
    (Λ : LenConst I FI Fl hl T.hd ν ((T.chN hLc 1 Cc one_pos).chart l)) (Gc : GrowC I FI Fl hl ν)
    {b₀ e₁ : ℝ} (hb₀ : 0 < b₀) (he₁ : 0 < e₁) :
    ∃ J : ℕ, ∀ (u N j : ℕ) (Exc : ℕ → ℕ → Set ((ℕ × (atl D Wf).𝒜) × (Fin p → ℝ)))
      (ll : (ℤ × (ℕ × ELab I p)) × (ℕ × (atl D Wf).𝒜)) (t : Fin (p + 1) → ℝ), T.jl₀ ≤ j → J ≤ j →
      (ll, t) ∈ T.Rows i (rowE (atl D Wf) Λ Gc u) Exc N j →
      ∃ (T' : En K.d ≃L[ℝ] En K.d) (v₀ f : En K.d),
        (∀ v, T' (toEn I.G T.hd v) =
          toEn I.G T.hd (I.G.ρ (γint I.G j 0 (zrP T.Qp.R j (ll.1.2, t))) v)) ∧
        EqV (T.Geo j ((ll.1.1, glE D Wf Pc.D (DmL Pc.D lq hlq Bq) ll.1.2), ll.2))
          (T.Obj.Δ₀ j ((ll.1.1, glE D Wf Pc.D (DmL Pc.D lq hlq Bq) ll.1.2), ll.2))
          (T.Obj.α j (glE D Wf Pc.D (DmL Pc.D lq hlq Bq) ll.1.2)) (dj j)
          (cubeRow (T.Qp.X₀p ll.1.2) (T.Qp.Wrp ll.1.2) t) T' v₀ ∧
        (T.Geo j ((ll.1.1, glE D Wf Pc.D (DmL Pc.D lq hlq Bq) ll.1.2), ll.2)).Ω v₀
          (T.Geo j ((ll.1.1, glE D Wf Pc.D (DmL Pc.D lq hlq Bq) ll.1.2), ll.2)).y = 0 ∧
        ‖v₀‖ ≤ b₀ ∧
        f ∈ (T.Geo j ((ll.1.1, glE D Wf Pc.D (DmL Pc.D lq hlq Bq) ll.1.2), ll.2)).Qf ∧
        ‖(dj j)⁻¹ • T' v₀ - f‖ ≤ e₁ := by
  obtain ⟨c₀, MA, BA, hc₀, hBA, hA⟩ := hAng
  have hp : p = dw + 1 := hdw
  have hC₁ : 0 ≤ T.C₁ := lowC_nonneg I T.Lo T.Cl
  have hcz := T.hcz.le
  have hct := T.hct.le
  have hδα := T.hδα.1
  have hLq := T.Qp.hLq
  have hDL := D.hL
  have hsz : 0 ≤ (geoN I K T.hd T.C₁ T.cz T.ct T.δα T.Qp.Lq (p + 1) (p * D.L)).sz := by
    show 0 ≤ 2 * splC I T.C₁ * (K.d * T.cz)
    have := zero_le_one.trans T.hCsp
    positivity
  have hstn : 0 ≤ (geoN I K T.hd T.C₁ T.cz T.ct T.δα T.Qp.Lq (p + 1) (p * D.L)).st := by
    show 0 ≤ 2 * splC I T.C₁ * (K.d * (T.cz * T.δα + T.ct))
    have := zero_le_one.trans T.hCsp
    positivity
  have hrB : 0 ≤ (geoN I K T.hd T.C₁ T.cz T.ct T.δα T.Qp.Lq (p + 1) (p * D.L)).rB := by
    show 0 ≤ T.C₁ + 2 * ((p + 1 : ℕ) * T.Qp.Lq); positivity
  have hnB : 0 ≤ (geoN I K T.hd T.C₁ T.cz T.ct T.δα T.Qp.Lq (p + 1) (p * D.L)).nB := by
    exact zero_le_one.trans T.hCsp
  obtain ⟨J, hJ⟩ := exists_corr_late (cJf := cJK I T.hd l Λ.Da (pinC I T.C₁)) (CE := ehK T.C₁)
    (CP := |(1 + c₀) * (1 + BA * MA)|) (wB := ‖omCLM (omK (K := K.dc) I.G T.hd)‖) (yB := T.C₁)
    (Bq := pinC I T.C₁ * T.C₁ * (absB I * T.C₁ * T.Z.Cq))
    (growN Λ Gc Ct) (cJK_pos _ _ _ _ _ _) (by unfold ehK; positivity) (abs_nonneg _) hb₀ he₁
    (norm_nonneg (omCLM (omK (K := K.dc) I.G T.hd))) hsz hstn hrB hC₁ hnB
    (by
      show 0 < lamM I l - muM I l - 3 * Gc.εr
      linarith [Gc.hεr, Gc.hgap])
    (tendsto_backB _ _ Gc.hδ)
  refine ⟨J, fun u N j Exc ll t hj hJj h => ?_⟩
  obtain ⟨hh, hGG⟩ := StageMixPre.row_growGood h
  have hcel := StageMixPre.row_cel h
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := id h
  have hg := hGd.1 _ h2 j
  have h2' := hg.1.2.1
  have hLB := hLift j hj _ hh h6 h5
  have hNum := T.size_row hιs hp i hj (N := N) (w := ll) h1 hg h5 h6 h3 hcel
  have hFl := T.flagRow hGd hp Λ i hj h1 hg h5 h6
    (by
      show _ ≤ 1 + |pinC I T.C1 * T.C1| + _
      linarith [le_abs_self (pinC I T.C1 * T.C1),
        abs_nonneg (pairB I * pinC I T.C1 * (absB I * T.C1 * T.Z.Cq))])
    (by
      show _ ≤ 1 + _ + |pairB I * pinC I T.C1 * (absB I * T.C1 * T.Z.Cq)|
      linarith [le_abs_self (pairB I * pinC I T.C1 * (absB I * T.C1 * T.Z.Cq)),
        abs_nonneg (pinC I T.C1 * T.C1)]) u (N := N) (w := ll) h3
  have hGen := T.gen_row hp i hj h1 hg h5 h6 (N := N) (w := ll) h3
  have hFst := T.first_row hFA hp i h1 hg (N := N) (w := ll) h3
  obtain ⟨hE0, Eh, hEh, hEs, hEc⟩ := T.exists_plane hp Λ i hj u (N := N) (w := ll)
    (Q := {zrP T.Qp.R j (ll.1.2, t)}) (singleton_nonempty _) (by
      rintro _ rfl; exact ⟨h1, hg, h3, h5, h6⟩)
  obtain ⟨hPF, hRS, hTr⟩ := T.src_row hp i hj h1 hg h5 h6 (N := N) (w := ll) h3 hcel Λ u
  have hrow := hNum.row
  have h4' : T.cubeP i j (zrP T.Qp.R j (ll.1.2, t)) = t := h4
  rw [h4'] at hRS
  have ht : t ∈ Icc (0 : Fin (p + 1) → ℝ) 1 := h4' ▸ T.cubeP_mem i j _ h1
  refine hJ j hJj (RS := mixSpec I FI Fl hl T.hd Λ lab Pc.D (DmL Pc.D lq hlq Bq) p u)
    (IsJ0 := flagJ I FI Fl (l := l) T.hd Λ.Da) (ω := zrP T.Qp.R j (ll.1.2, t))
    (mixSpec_sound I FI Fl hl T.hd Λ lab Pc.D (DmL Pc.D lq hlq Bq) u j _ rfl)
    (mixGeo_facts I (atl D Wf) ν hνM hνC lab S (T.Z.toV2 T.Bst) T.hd
      (mvU I (atl D Wf) D.lbl Pc.D (DmL Pc.D lq hlq Bq) T.hd)
      (ZqF D Wf Pc.D (DmL Pc.D lq hlq Bq) T.hd) T.Nf T.ph T.αf T.SZ T.z0f j
      (lwP (T.PB i).gl ll)) (dj_pos j) hPF hTr (norm_pos_iff.1 (hGen.1.trans_le hGen.2)) hFst hRS
    (growRow Λ Gc Ct p u h2' hGG hLB) hFl hEh (hEs _ rfl) hEc le_rfl hNum.hH hNum.hΔ
    ((norm_row_le _ _ ht).trans hNum.row) hNum.y hNum.pr (fun T' hT' => ?_)
  obtain ⟨a1, a2, a3⟩ := hA j hj _ h2 h6
  exact (StageMixPre.row_PYbd h hiso hc₀ hBA a1 a2 a3 hT').trans (le_abs_self _)

end Steps

end MixRel22
end RationalBilliards
