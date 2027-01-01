/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec10_Mixed.ParameterList

/-!
# The list at the rows from the nearness of the terminal points

`NearAt`: the terminal points of a failing pair are near (tex 4339–4344), off a set of pairs of
small averaged mass. `listSteps_of_near`: then the parameter of a row is a possible one of the
label of its source; the parameter is orthogonal to `S(η)` (`row_perp`, tex 4110–4115).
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
open scoped InnerProductSpace

/-- **the terminal points of a failing pair are near** (tex 4339–4344).  `ρj` the laws of the
earlier points, `Rw Exc N j` the rows off the exceptional sets, `OK` the tests, `Nr` "the time of
the row is at most one and the translated source is within the error of the partner".
`N₀, Exc, hExcm` (D), `hExc` (Convention 8.1: "outside arbitrarily small mass"), `near` -/
structure NearAt {Y L : Type} [MeasurableSpace Y] {pc : ℕ} (ρj : ℕ → Measure Y) (j₀ : ℕ)
    (Rw : (ℕ → ℕ → Set Y) → ℕ → ℕ → Set (L × (Fin (pc + 1) → ℝ))) (OK : ℕ → L → Prop)
    (Nr : ℕ → ℕ → L → (Fin (pc + 1) → ℝ) → Prop) (m : ℝ≥0∞) where
  N₀ : ℕ
  Exc : ℕ → ℕ → Set Y
  hExcm : ∀ N j, MeasurableSet (Exc N j)
  hExc : ∀ᶠ N : ℕ in atTop, ∑ j ∈ (Finset.Icc 1 N).filter (fun j => j₀ ≤ j), ρj j (Exc N j) ≤ N * m
  near : ∀ N j, N₀ ≤ N → j₀ ≤ j → ∀ l t, (l, t) ∈ Rw Exc N j → ¬ OK j l → Nr N j l t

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

/-- **the terminal points of a row are near at the level `e`** (D; tex 4339–4344): `|b| ≤ 1`, and
the
source, translated by `z` and moved by `a_b`, is within `e` of the partner -/
def StageMixPre.NearRow (i : Fin T.Qp.Kp) (e : ℝ) (N j : ℕ)
    (l : (ℤ × (ℕ × ELab I p)) × (ℕ × (atl D Wf).𝒜)) (t : Fin (p + 1) → ℝ) : Prop :=
  |(mixPr T.Qp Fm i l t).1| ≤ 1 ∧
    Sat10Rel.dU (g := g) (κ := κ) A (SL2.aSL (mixPr T.Qp Fm i l t).1 •
      Fm.J.map (Fm.eK (mixPr T.Qp Fm i l t).2, zrP T.Qp.R j (l.1.2, t)))
      (prP T.Qp i N j (zrP T.Qp.R j (l.1.2, t), l.2)) ≤ e

/-- **the step at a stage** (tex 4339–4344), with the objects of the stage: for the constants `Λ`
of Lemma 9.7 (on the charts of the compact set `L`) and `Gc` of the growth bounds, for every test
length `u ≥ u₀`, every loss `m > 0` and every level `e > 0`, `NearAt` -/
def StageMixPre.NearSteps {L : Set I.G.Mt} (hLc : IsCompact L) : Prop :=
  ∀ i : Fin T.Qp.Kp, ∀ (Cc : ℝ)
    (Λ : LenConst I FI Fl hl T.hd ν ((T.chN hLc 1 Cc one_pos).chart l)) (Gc : GrowC I FI Fl hl ν),
    ∃ u₀ : ℝ, ∀ jl : ℕ, T.jl₀ ≤ jl → ∀ (u : ℕ) (m : ℝ), u₀ ≤ u → 0 < u → 0 < m →
      ∀ e : ℝ, 0 < e → Nonempty (NearAt (pc := p)
        (fun j => (stageMeas ν lab S).map
          ((stageCR (atl D Wf) ν hνM hνC lab S (T.Z.toV2 T.Bst)).ι j)) (max T.Z.j₀ jl)
        (T.Rows i (rowE (atl D Wf) Λ Gc u))
        (fun j l => T.Obj.OK T.Tp j ((l.1.1, (glE D Wf Pc.D (DmL Pc.D lq hlq Bq) l.1.2)), l.2))
        (T.NearRow i e) (ENNReal.ofReal m))

variable {T}

set_option maxHeartbeats 1600000 in
/-- **both terminal points of a row are on the compact graph of the ergodic label of the source**
(tex
2321–2324, 4281–4283) -/
theorem StageMixPre.row_graph {i : Fin T.Qp.Kp} {Eg : ℕ → Set ((ℕ × (atl D Wf).𝒜) × (Fin p → ℝ))}
    {Exc : ℕ → ℕ → Set ((ℕ × (atl D Wf).𝒜) × (Fin p → ℝ))} {N j : ℕ}
    {l : (ℤ × (ℕ × ELab I p)) × (ℕ × (atl D Wf).𝒜)} {t : Fin (p + 1) → ℝ}
    (hBon : BadOn (atl D Wf) Gr T.Bad) (h : (l, t) ∈ T.Rows i Eg Exc N j) :
    (Sat10Rel.labPM lab (zrP T.Qp.R j (l.1.2, t)), zrP T.Qp.R j (l.1.2, t)) ∈ Gr.Γg ∧
      (Sat10Rel.labPM lab (zrP T.Qp.R j (l.1.2, t)),
        prP T.Qp i N j (zrP T.Qp.R j (l.1.2, t), l.2)) ∈ Gr.Γg := by
  obtain ⟨hp, hle⟩ := StageMixPre.row_lab h
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := h
  set ω := zrP T.Qp.R j (l.1.2, t) with hω
  have hsg := HS.hGd2 ω h2
  have hee : PlaqueAtlasT.earlyPt (atl D Wf) j (prP T.Qp i N j (ω, l.2)) = T.Qp.Φp i N j (ω, l.2) :=
    earlyPt_prP h11
  obtain ⟨Kr₀, -, hB⟩ := hBon
  have hhj : PlaqueAtlasT.earlyPt (atl D Wf) j ω ∈ PlaqueAtlasT.hitReg (atl D Wf) j :=
    (PlaqueAtlasT.earlyPt_mem_iff (atl D Wf) j ω).2 (((atl D Wf).earlyPt_mem_iff j ω).2 (hsg j).1)
  have e1 := hB _ h5
  have e2 := hB _ h9
  have e1t : PlaqueAtlasT.toZero (atl D Wf) j (PlaqueAtlasT.earlyPt (atl D Wf) j ω) = ω :=
    PlaqueAtlasT.toZero_earlyPt _ j ω hhj
  have hp' : PlaqueAtlasT.toZero (atl D Wf) (T.Qp.Φp i N j (ω, l.2)).1.1 (T.Qp.Φp i N j (ω, l.2)) =
      prP T.Qp i N j (ω, l.2) := by
    have h12 := e2.2.1
    have h13 : (T.Qp.Φp i N j (ω, l.2)).1.1 = j := by rw [← hee]; rfl
    change T.Qp.Φp i N j (ω, l.2) ∈ PlaqueAtlasT.hitReg (atl D Wf) (T.Qp.Φp i N j (ω, l.2)).1.1
        at h12
    rw [h13, ← hee] at h12
    rw [h13, ← hee]
    exact PlaqueAtlasT.toZero_earlyPt _ j _ h12
  have e3 : (Sat10Rel.labPM lab (prP T.Qp i N j (ω, l.2)), prP T.Qp i N j (ω, l.2)) ∈ Gr.Γg := by
    have := e2.2.2.2
    change (Sat10Rel.labPM lab (PlaqueAtlasT.toZero (atl D Wf) (T.Qp.Φp i N j (ω, l.2)).1.1
      (T.Qp.Φp i N j (ω, l.2))), PlaqueAtlasT.toZero (atl D Wf) (T.Qp.Φp i N j (ω, l.2)).1.1
      (T.Qp.Φp i N j (ω, l.2))) ∈ Gr.Γg at this
    rwa [hp'] at this
  have e4 : (Sat10Rel.labPM lab ω, ω) ∈ Gr.Γg := by
    have := e1.2.2.2
    change (Sat10Rel.labPM lab (PlaqueAtlasT.toZero (atl D Wf) j (PlaqueAtlasT.earlyPt (atl D Wf) j
        ω)),
      PlaqueAtlasT.toZero (atl D Wf) j (PlaqueAtlasT.earlyPt (atl D Wf) j ω)) ∈ Gr.Γg at this
    rwa [e1t] at this
  have hp2 : IsProbabilityMeasure (lab (prP T.Qp i N j (ω, l.2))) := by rw [hle]; exact hp
  have e5 : Sat10Rel.labPM lab (prP T.Qp i N j (ω, l.2)) = Sat10Rel.labPM lab ω :=
    Subtype.ext ((Sat10Rel.labPM_coe hp2).trans (hle.trans (Sat10Rel.labPM_coe hp).symm))
  exact ⟨e4, e5 ▸ e3⟩

set_option maxHeartbeats 1600000 in
/-- **the ergodic label of the enlarged source section of a row** is the measure of the source,
transported (tex 2281, 4281–4283) -/
theorem StageMixPre.row_lbl {i : Fin T.Qp.Kp} {Eg : ℕ → Set ((ℕ × (atl D Wf).𝒜) × (Fin p → ℝ))}
    {Exc : ℕ → ℕ → Set ((ℕ × (atl D Wf).𝒜) × (Fin p → ℝ))} {N j : ℕ}
    {l : (ℤ × (ℕ × ELab I p)) × (ℕ × (atl D Wf).𝒜)} {t : Fin (p + 1) → ℝ}
    (h : (l, t) ∈ T.Rows i Eg Exc N j) :
    D.lbl (glE D Wf Pc.D (DmL Pc.D lq hlq Bq) l.1.2).2 = bwd j (lab (zrP T.Qp.R j (l.1.2, t))) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := h
  set ω := zrP T.Qp.R j (l.1.2, t) with hω
  have hsg := HS.hGd2 ω h2
  have hv : ((0 : ℤ), ((T.Qp.M (hνM := hνM) (hνC := hνC) HS hdw (T.Z.toV2 T.Bst)).ιp i j ω).1) = l.1
      := (congrFun (v_W0 (T.Qp.M (hνM := hνM) (hνC := hνC) HS hdw (T.Z.toV2 T.Bst)) i N j)
      ω).symm.trans h3
  have ha : l.1.2 = (rdP T.Qp.R (T.Qp.Ap i) j ω).1 := (congrArg Prod.snd hv).symm
  have hs := T.Qp.hglS HS hdw h1
  have hbd : lab (SL2.aSL (-(j : ℝ)) • ω) = bwd j (lab ω) := by
    have h12 := (T.Qp.mem_A.1 h1).2.1.2 j
    have i1 : IsProbabilityMeasure (lab (SL2.aSL (-(j : ℝ)) • ω)) := by
      refine ⟨?_⟩
      have := (hsg j).2.2.1
      rwa [show I.G.pr (Sat10Inc.secAtJ I.G j ω) = SL2.aSL (-(j : ℝ)) • ω from
        I.G.pr_sec _ ((I.G.smul_mem_support_iff _ _).2 (hsg j).1.1)] at this
    have i0 : IsProbabilityMeasure (lab ω) := prob_src (hsg 0)
    have i2 : IsProbabilityMeasure (bwd j (lab ω)) :=
      ⟨by rw [bwd, Measure.map_apply (Sat10Inc.measurable_aSL j) MeasurableSet.univ,
        preimage_univ, i0.measure_univ]⟩
    have h13 := congrArg D.LC.dec h12
    rwa [D.LC.dec_code _ i1, D.LC.dec_code _ i2] at h13
  rw [ha]
  refine hs.hlbl.trans ?_
  rw [early_eq (hsg j).1]
  refine (D.lbl_codeOf (hsg j).1.2).trans ?_
  exact (congrArg lab (I.G.pr_sec _ ((I.G.smul_mem_support_iff _ _).2 (hsg j).1.1))).trans hbd

set_option maxHeartbeats 1600000 in
/-- **the parameter `z` of a row is orthogonal to `S(η)`** (tex 4110–4115, 4342), for the ergodic
label
`η` of the source -/
theorem StageMixPre.row_perp {i : Fin T.Qp.Kp} {Eg : ℕ → Set ((ℕ × (atl D Wf).𝒜) × (Fin p → ℝ))}
    {Exc : ℕ → ℕ → Set ((ℕ × (atl D Wf).𝒜) × (Fin p → ℝ))} {N j : ℕ}
    {l : (ℤ × (ℕ × ELab I p)) × (ℕ × (atl D Wf).𝒜)} {t : Fin (p + 1) → ℝ}
    (hBon : BadOn (atl D Wf) Gr T.Bad) (h : (l, t) ∈ T.Rows i Eg Exc N j) :
    (mixPr T.Qp Fm i l t).2 ∈
      (I.SK Fm.eK (Sat10Rel.labPM lab (zrP T.Qp.R j (l.1.2, t)) : Measure (unitAreaLocus A)))ᗮ := by
  obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11⟩ := StageMixPre.row_facts hBon h
  obtain ⟨hp, hle⟩ := StageMixPre.row_lab h
  have hq : rowZq T.Qp i l.1.2 l.2 t ∈ QL D Wf Pc.D (DmL Pc.D lq hlq Bq) T.hd
      (glE D Wf Pc.D (DmL Pc.D lq hlq Bq) l.1.2) := by
    rw [rowZq_eq]; exact Submodule.starProjection_apply_mem _ _
  obtain ⟨c, hc⟩ := mem_QL D Wf Pc.D (DmL Pc.D lq hlq Bq) T.hd hq
  have hK : rowZq T.Qp i l.1.2 l.2 t ∈ StageGraphObjs.Kc I.G T.hd := by
    rw [hc]; exact ⟨_, ⟨_, MixGeo.qK f7 c, rfl⟩, rfl⟩
  have hη : I.relStab (D.lbl (glE D Wf Pc.D (DmL Pc.D lq hlq Bq) l.1.2).2) =
      I.relStab (lab (zrP T.Qp.R j (l.1.2, t))) := by
    rw [StageMixPre.row_lbl h]; exact FlagFlow.relStab_map_aSL I (-(j : ℝ)) _
  rw [Fm.mem_orth_iff]
  intro v hvK hv
  rw [Sat10Rel.labPM_coe hp, ← hη] at hv
  rw [← Sat15Rel.inner_cst T.hd, ← Sat15Rel.incL_apply]
  show ⟪_, Sat15Rel.incL Fm T.hd (Sat15Rel.prL Fm T.hd (rowZq T.Qp i l.1.2 l.2 t))⟫_ℝ = 0
  rw [Sat15Rel.incL_prL Fm T.hd hK, hc]
  exact (Sat14Mix.inner_toEn T.hd v _).trans (MixGeo.orth f7 v hv c)

set_option maxHeartbeats 1600000 in
/-- the size of the parameter `z` of a row (tex 4330–4332) -/
theorem StageMixPre.row_size {i : Fin T.Qp.Kp} {Eg : ℕ → Set ((ℕ × (atl D Wf).𝒜) × (Fin p → ℝ))}
    {Exc : ℕ → ℕ → Set ((ℕ × (atl D Wf).𝒜) × (Fin p → ℝ))} {N j : ℕ}
    {l : (ℤ × (ℕ × ELab I p)) × (ℕ × (atl D Wf).𝒜)} {t : Fin (p + 1) → ℝ}
    (hBon : BadOn (atl D Wf) Gr T.Bad) (h : (l, t) ∈ T.Rows i Eg Exc N j) :
    ‖(mixPr T.Qp Fm i l t).2‖ ≤ ‖rowD T.Qp i l.1.2 l.2 t‖ := by
  obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11⟩ := StageMixPre.row_facts hBon h
  have hq : rowZq T.Qp i l.1.2 l.2 t ∈ QL D Wf Pc.D (DmL Pc.D lq hlq Bq) T.hd
      (glE D Wf Pc.D (DmL Pc.D lq hlq Bq) l.1.2) := by
    rw [rowZq_eq]; exact Submodule.starProjection_apply_mem _ _
  obtain ⟨c, hc⟩ := mem_QL D Wf Pc.D (DmL Pc.D lq hlq Bq) T.hd hq
  have hK : rowZq T.Qp i l.1.2 l.2 t ∈ StageGraphObjs.Kc I.G T.hd := by
    rw [hc]; exact ⟨_, ⟨_, MixGeo.qK f7 c, rfl⟩, rfl⟩
  show ‖Sat15Rel.prL Fm T.hd (rowZq T.Qp i l.1.2 l.2 t)‖ ≤ _
  rw [← (Sat15Rel.incL Fm T.hd).norm_map, Sat15Rel.incL_prL Fm T.hd hK, rowZq_eq]
  exact Submodule.norm_starProjection_apply_le _ _

set_option maxHeartbeats 1600000 in
/-- **the list of the rows from the nearness of the terminal points** (tex 4339–4344): the size `R`
of
the parameters is chosen from the compact sets of the two ends -/
theorem listSteps_of_near {L : Set I.G.Mt} {hLc : IsCompact L} {Ct : TermNum}
    (hLift : ∀ j, T.jl₀ ≤ j → ∀ ω,
      (stageCR (atl D Wf) ν hνM hνC lab S (T.Z.toV2 T.Bst)).ι j ω ∈ PlaqueAtlasT.hitReg (atl D Wf) j
          →
      (stageCR (atl D Wf) ν hνM hνC lab S (T.Z.toV2 T.Bst)).ι j ω ∈
        (stageCR (atl D Wf) ν hνM hνC lab S (T.Z.toV2 T.Bst)).Rt →
      (stageCR (atl D Wf) ν hνM hνC lab S (T.Z.toV2 T.Bst)).ι j ω ∉ T.Bad →
        LiftBd I FI Fl hl T.hd lab Pc.D (DmL Pc.D lq hlq Bq) L Ct j ω)
    (hBon : BadOn (atl D Wf) Gr T.Bad)
    (hφ : ∀ i N N' j, T.Qp.Φg i N j = T.Qp.Φg i N' j) (H : T.NearSteps hLc) : T.ListSteps hLc := by
  obtain ⟨B, BL, hB0, hBL0, hL1, hD⟩ := StageMixPre.exists_disp_bd (T := T) hLc hLift hBon
  intro i
  refine ⟨max B 1, fun Cc Λ Gc => ?_⟩
  obtain ⟨u₀, hu₀⟩ := H i Cc Λ Gc
  refine ⟨u₀, fun jl hjl u m hu hu0 hm => ?_⟩
  have hev : ∀ᶠ e : ℝ in 𝓝[>] (0 : ℝ), Nonempty (ListAt (pc := p)
        (fun j => (stageMeas ν lab S).map
          ((stageCR (atl D Wf) ν hνM hνC lab S (T.Z.toV2 T.Bst)).ι j)) (max T.Z.j₀ jl)
        (T.Rows i (rowE (atl D Wf) Λ Gc u))
        (fun j l => T.Obj.OK T.Tp j ((l.1.1, (glE D Wf Pc.D (DmL Pc.D lq hlq Bq) l.1.2)), l.2))
        (fun j l t => mixPr T.Qp Fm i l t ∈ (T.Lst i (max B 1)).W e
          (Sat10Rel.labPM lab (zrP T.Qp.R j (l.1.2, t)))) (ENNReal.ofReal m)) := by
    filter_upwards [self_mem_nhdsWithin] with e he
    obtain ⟨r⟩ := hu₀ jl hjl u m hu hu0 hm e he
    refine ⟨{
      N₀ := r.N₀
      Exc := r.Exc
      hExcm := r.hExcm
      hExc := r.hExc
      list := fun N j hN hj l t hr hOK => ?_ }⟩
    obtain ⟨hb, hdu⟩ := r.near N j hN hj l t hr hOK
    obtain ⟨hg1, hg2⟩ := StageMixPre.row_graph hBon hr
    refine Sat10Rel.GraphModel.mem_W_of_close (Gr.model (mixRowPar T.Qp Fm i (max B 1)))
      ⟨mem_closedBall_zero_iff.2 ?_, mem_closedBall_zero_iff.2 ?_⟩
      (StageMixPre.row_perp hBon hr) hg1 hg2 hdu
    · rw [Real.norm_eq_abs]; exact hb.trans (le_max_right _ _)
    · exact (StageMixPre.row_size hBon hr).trans ((hD i _ r.Exc N j l t
        (hjl.trans ((le_max_right _ _).trans hj)) hφ hr).trans (le_max_left _ _))
  exact hev.frequently

end Steps

end MixRel22
end RationalBilliards
