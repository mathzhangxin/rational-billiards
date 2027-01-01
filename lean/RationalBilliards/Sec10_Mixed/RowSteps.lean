/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec10_Mixed.PartnerAtRow
import RationalBilliards.Sec10_Mixed.PartnerSameLabel
import RationalBilliards.Sec10_Mixed.PartnerFirstRow
import RationalBilliards.Sec10_Mixed.PropositionAtStage

/-!
# The steps at the rows of a mixed stage, in the form of the paper

The steps of Lemma 10.2 at the rows of a mixed stage (tex 4189–4404) with the parameter of a row as
in the paper, `b = -log Ω(x, y')` and the projection to `Q` of the displacement of the terminal
points: the list (tex 4339–4344) and the length test (tex 4377–4404), from which the forecasts of
the stage follow (`steps_of_rowSteps`).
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

/-- **what the retention `Bad` of a stage contains** (C; "Take a compact set of generic points with
their exceptional labels", tex 2321; 4291–4293): the kept earlier points lie in one compact
restriction over good points of the section, on the complete plaques, and their terminal points lie
over the compact terminal graph -/
def BadOn {I : StratumInputs 𝔐 μ} {F : I.RelModelIn} {ν : Measure (unitAreaLocus A)}
    {lab : unitAreaLocus A → Measure (unitAreaLocus A)} {S : Set (Measure (unitAreaLocus A))}
    {εg : ℝ≥0∞} {Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)} {p : ℕ}
    (P : PlaqueAtlas I.G Wf p) (Gr : Sat10Rel.StageGraph F ν lab S εg)
    (Bad : Set ((ℕ × P.𝒜) × (Fin p → ℝ))) : Prop :=
  ∃ Kr₀, Sat11Com.RetReg P Kr₀ ∧ ∀ y, y ∉ Bad → y ∈ Kr₀ ∧
    y ∈ StageChartsV2.PlaqueAtlasT.hitReg P y.1.1 ∧
    Sat10Rel.labPM lab (StageChartsV2.PlaqueAtlasT.toZero P y.1.1 y) ∈ Gr.C ∧
    (Sat10Rel.labPM lab (StageChartsV2.PlaqueAtlasT.toZero P y.1.1 y),
      StageChartsV2.PlaqueAtlasT.toZero P y.1.1 y) ∈ Gr.Γg

/-- **The steps of Sections 10.3, 10.4 at the rows of a patch, with the objects of the paper** (tex
4189–4404).  Parameters (D, instantiated in `StageMixPre.RowAt`): `ρj` the laws of the earlier
points, `Rw Exc
N j` the rows `(l, t)` off the exceptional sets, `src` the source of a row, `OK, GOK,
ROK` the tests,
`Cel` equal cells, `InW` "the parameter of the row is a possible one of the label of its source",
`G`
the objects of a pair of labels, `RS` the record of the rows, `ar` the pairing of the parameter with
`z₀`.  Proved, not asked: the bound of `P_Y` (tex 4196–4197, `row_PYbd`), the first row of the
corrected
partner (tex 4247–4258, `row_partner`), `y' ∈ D̃'` (tex 4350, `row_plane`), one ergodic measure at
both
ends (tex 2322–2324, `row_lab`).
* `N₀, Exc, hExcm` (D), `hExc` (Convention 8.1; tex 4342–4344): the averaged loss;
* `list` (tex 4339–4344): off the exceptional sets the parameter `(b, z)` of a row is possible;
* `len` (tex 4377–4404): the data of the length test on the chords -/
structure RowSteps2 {Y L Zs : Type} [MeasurableSpace Y] {n r pc : ℕ} (ρj : ℕ → Measure Y) (j₀ : ℕ)
    (Rw : (ℕ → ℕ → Set Y) → ℕ → ℕ → Set (L × (Fin (pc + 1) → ℝ)))
    (src : ℕ → L → (Fin (pc + 1) → ℝ) → Zs) (OK GOK : ℕ → L → Prop) (ROK Cel : L → Prop)
    (InW : ℕ → L → (Fin (pc + 1) → ℝ) → Prop) (G : ℕ → L → PairGeo n r) (RS : RowSpec Zs n r pc)
    (Ln : ℕ → L → Set (Fin (pc + 1) → ℝ) → ℝ → ℝ → ℝ → ℝ → Prop)
    (ar : ℕ → L → (Fin (pc + 1) → ℝ) → ℝ) (CE : ℝ) (A : StNums) (u : ℕ)
    (m : ℝ≥0∞) where
  N₀ : ℕ
  Exc : ℕ → ℕ → Set Y
  hExcm : ∀ N j, MeasurableSet (Exc N j)
  hExc : ∀ᶠ N : ℕ in atTop, ∑ j ∈ (Finset.Icc 1 N).filter (fun j => j₀ ≤ j), ρj j (Exc N j) ≤ N * m
  list : ∀ N j, N₀ ≤ N → j₀ ≤ j → ∀ l t, (l, t) ∈ Rw Exc N j → ¬ OK j l → InW j l t
  len : ∀ N j, N₀ ≤ N → j₀ ≤ j → ∀ l, Cel l → ¬ GOK j l →
    ∀ Eh ≤ (G j l).Dp, (∀ e ∈ Eh, ∀ k ∈ (G j l).rad, ‖e‖ ≤ CE * ‖e + k‖) →
    ∀ A₀ ⊆ {t | (l, t) ∈ Rw Exc N j}, MeasurableSet A₀ → (∀ t ∈ A₀, RS.IsE j (src j l t) Eh) →
    ∀ t₀, (l, t₀) ∈ Rw Exc N j → ∀ ζ' : ℝ, 0 ≤ ζ' → ζ' ≤ A.Kz * Real.exp (-(A.Dz * u)) →
      Ln j l A₀ (ar j l t₀) (A.Kκ * Real.exp (-(A.cl * u))) (A.Kδ * Real.exp (-(A.cl * u))) ζ'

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

/-- the objects of the pairs of labels of the stage -/
noncomputable abbrev StageMixPre.Obj := (mixObjP I (atl D Wf) ν hνM hνC lab S (T.Z.toV2 T.Bst) T.hd
              (mvU I (atl D Wf) D.lbl Pc.D (DmL Pc.D lq hlq Bq) T.hd)
              (ZqF D Wf Pc.D (DmL Pc.D lq hlq Bq) T.hd) (ofP D Wf Pc.D (DmL Pc.D lq hlq Bq) T.hd
                (naE T.hd (K.d - (p + 1 + 1 + (dq - 1))) (DmL Pc.D lq hlq Bq)))
                (ofC D Wf Pc.D (phS Pc lq T.hd)) (fun j => ofC D Wf Pc.D (αS Pc lq j)) (SL D Wf Pc.D
                (DmL Pc.D lq hlq Bq) T.hd))

/-- the geometric objects of a pair of labels -/
noncomputable abbrev StageMixPre.Geo := (mixGeo I (atl D Wf) ν hνM hνC lab S (T.Z.toV2 T.Bst) T.hd
              (mvU I (atl D Wf) D.lbl Pc.D (DmL Pc.D lq hlq Bq) T.hd)
              (ZqF D Wf Pc.D (DmL Pc.D lq hlq Bq) T.hd) (ofP D Wf Pc.D (DmL Pc.D lq hlq Bq) T.hd
                (naE T.hd (K.d - (p + 1 + 1 + (dq - 1))) (DmL Pc.D lq hlq Bq)))
                (ofC D Wf Pc.D (phS Pc lq T.hd)) (fun j => ofC D Wf Pc.D (αS Pc lq j)) (zL D Wf Pc.D
                (DmL Pc.D lq hlq Bq) T.hd))

/-- the constant of the compact restriction -/
noncomputable abbrev StageMixPre.C1 : ℝ := lowC I T.Lo T.Cl

/-- **the compact data of the length test** (C; tex 4402), with the bound of the factor `Ω(p̂, q_j)`
chosen from the bounds of the restriction (tex 4210–4213) -/
noncomputable def StageMixPre.chN {L : Set I.G.Mt} (hLc : IsCompact L) (RE Cc : ℝ) {δE : ℝ}
    (hδE : 0 < δE) : LenNum I :=
  ⟨L, hLc, RE, δE, hδE, Cc, 1 + |pinC I T.C1 * T.C1| +
    |pairB I * pinC I T.C1 * (absB I * T.C1 * T.Z.Cq)|, by positivity⟩

/-- the rows of a patch off the exceptional sets -/
noncomputable abbrev StageMixPre.Rows (i : Fin T.Qp.Kp) (Eg : ℕ → Set ((ℕ × (atl D Wf).𝒜) × (Fin p →
    ℝ)))
    (Exc : ℕ → ℕ → Set ((ℕ × (atl D Wf).𝒜) × (Fin p → ℝ))) (N j : ℕ) :=
  rowsQ (D := (stageCR (atl D Wf) ν hνM hνC lab S (T.Z.toV2 T.Bst)))
    (fun j a t => zrP T.Qp.R j (a, t)) (patchHs ((T.Qp.M (hνM := hνM) (hνC := hνC) HS hdw (T.Z.toV2
        T.Bst)).ιp i) ((T.Qp.M (hνM := hνM) (hνC := hνC) HS hdw (T.Z.toV2 T.Bst)).Hcp i))
    Gd ((T.Qp.M (hνM := hνM) (hνC := hνC) HS hdw (T.Z.toV2 T.Bst)).v i) (T.Qp.cubeP i) (stageCR (atl
        D Wf) ν hνM hνC lab S (T.Z.toV2 T.Bst)).ι ((T.Qp.M (hνM := hνM) (hνC := hνC) HS hdw
        (T.Z.toV2 T.Bst)).Φp i)
    (prSet T.Qp i) T.Bad (stageCR (atl D Wf) ν hνM hνC lab S (T.Z.toV2 T.Bst)).Rt Eg Exc N j

/-- the list model of the rows of a patch (tex 2320–2351, 4339–4343) -/
noncomputable abbrev StageMixPre.Lst (i : Fin T.Qp.Kp) (R : ℝ) :
    RelDisp76 ((ℤ × (ℕ × ELab I p)) × (ℕ × (atl D Wf).𝒜)) p dq :=
  (Gr.model (mixRowPar T.Qp Fm i R)).model.model.toRelDisp76

/-- **the steps at the rows of the patch `i`** (`RowSteps2` with the objects of the stage) -/
def StageMixPre.RowAt (i : Fin T.Qp.Kp) (R : ℝ) {Ch : LenChart I l}
    (Λ : LenConst I FI Fl hl T.hd ν Ch) (Gc : GrowC I FI Fl hl ν) (A : StNums) (jl u : ℕ) (m : ℝ≥0∞)
    (ee : (T.Lst i R).E) : Prop :=
  Nonempty (RowSteps2 (pc := p) (fun j => (stageMeas ν lab S).map ((stageCR (atl D Wf) ν hνM hνC lab
      S (T.Z.toV2 T.Bst)).ι j)) (max T.Z.j₀ jl)
    (T.Rows i (rowE (atl D Wf) Λ Gc u)) (fun j l t => zrP T.Qp.R j (l.1.2, t))
    (fun j l => T.Obj.OK T.Tp j ((l.1.1, (glE D Wf Pc.D (DmL Pc.D lq hlq Bq) l.1.2)), l.2)) (fun j l
        => T.Obj.GOK T.Tp j ((l.1.1, (glE D Wf Pc.D (DmL Pc.D lq hlq Bq) l.1.2)), l.2))
    (fun l => T.Obj.ROK T.Tp ((l.1.1, (glE D Wf Pc.D (DmL Pc.D lq hlq Bq) l.1.2)), l.2)) (fun l =>
        (mixDat D Wf Pc.D (DmL Pc.D lq hlq Bq) T.hd T.Qp.px (αS Pc lq) UseFr T.ρb T.cz T.ct).lcode
        l.2 = (mixDat D Wf Pc.D (DmL Pc.D lq hlq Bq) T.hd T.Qp.px (αS Pc lq) UseFr T.ρb T.cz
        T.ct).lcode (glE D Wf Pc.D (DmL Pc.D lq hlq Bq) l.1.2))
    (fun j l t => mixPr T.Qp Fm i l t ∈ (T.Lst i R).W ee
      (Sat10Rel.labPM lab (zrP T.Qp.R j (l.1.2, t))))
    (fun j l => T.Geo j ((l.1.1, (glE D Wf Pc.D (DmL Pc.D lq hlq Bq) l.1.2)), l.2))
    (mixSpec I FI Fl hl T.hd Λ lab Pc.D (DmL Pc.D lq hlq Bq) p u)
    (fun j l A₀ a κ₀ δ ζ' => Nonempty (LenRows0 Λ u j (T.Geo j ((l.1.1, (glE D Wf Pc.D (DmL Pc.D lq
        hlq Bq) l.1.2)), l.2)) (T.Qp.X₀p l.1.2)
      (T.Qp.Wrp l.1.2) A₀ (fun t => zrP T.Qp.R j (l.1.2, t)) a κ₀ δ ζ'))
    (fun j l t => ⟪(T.Geo j ((l.1.1, (glE D Wf Pc.D (DmL Pc.D lq hlq Bq) l.1.2)), l.2)).z₀, qInc D
        Wf Pc.D (DmL Pc.D lq hlq Bq) T.hd (glE D Wf Pc.D (DmL Pc.D lq hlq Bq) l.1.2)
      (qCrd D Wf Pc.D (DmL Pc.D lq hlq Bq) T.hd Fm (glE D Wf Pc.D (DmL Pc.D lq hlq Bq) l.1.2) (mixPr
          T.Qp Fm i l t).2)⟫_ℝ)
    (ehK T.C1) A u m)

/-- **The steps of a stage in the form of the paper**: after the compact set `L` of the end lifts
and
the terminal truncations, compact bounds of the length test and a size `R` of the parameters; then,
for
the constants of Lemma 9.7 and of the growth bounds, numbers `A`; then `RowAt` at arbitrarily small
levels -/
def StageMixPre.RowSteps {L : Set I.G.Mt} (hLc : IsCompact L) : Prop :=
  ∀ i : Fin T.Qp.Kp, ∃ (RE Cc δE R : ℝ) (hδE : 0 < δE),
    ∀ (Λ : LenConst I FI Fl hl T.hd ν ((T.chN hLc RE Cc hδE).chart l)) (Gc : GrowC I FI Fl hl ν),
    ∃ A : StNums, ∀ jl : ℕ, T.jl₀ ≤ jl → ∀ (u : ℕ) (m : ℝ), A.u₀ ≤ u → 0 < u → 0 < m →
      ∃ᶠ ee in (T.Lst i R).l, T.RowAt i R Λ Gc A jl u (ENNReal.ofReal m) ee

variable {T}

/-- **the facts of a row** (tex 4281–4288): the time of the label, the first row, the good points,
the
plane `Q` of the label in `K`, the ergodic label of the terminal point, the second rows -/
theorem StageMixPre.row_facts {i : Fin T.Qp.Kp} {Eg : ℕ → Set ((ℕ × (atl D Wf).𝒜) × (Fin p → ℝ))}
    {Exc : ℕ → ℕ → Set ((ℕ × (atl D Wf).𝒜) × (Fin p → ℝ))} {N j : ℕ}
    {l : (ℤ × (ℕ × ELab I p)) × (ℕ × (atl D Wf).𝒜)} {t : Fin (p + 1) → ℝ}
    (hBon : BadOn (atl D Wf) Gr T.Bad) (h : (l, t) ∈ T.Rows i Eg Exc N j) :
    l.1.2.1 = j ∧ zrP T.Qp.R j (l.1.2, t) ∈ patchHs ((T.Qp.M (hνM := hνM) (hνC := hνC) HS hdw
        (T.Z.toV2 T.Bst)).ιp i) ((T.Qp.M (hνM := hνM) (hνC := hνC) HS hdw (T.Z.toV2 T.Bst)).Hcp i) j
        ∧
      cubeRow (T.Qp.X₀p l.1.2) (T.Qp.Wrp l.1.2) t =
        toEn I.G T.hd (rows I.G j (zrP T.Qp.R j (l.1.2, t))).1 ∧
      zrP T.Qp.R j (l.1.2, t) ∈ I.G.good ∧
      prP T.Qp i N j (zrP T.Qp.R j (l.1.2, t), l.2) ∈ I.G.good ∧
      prP T.Qp i N j (zrP T.Qp.R j (l.1.2, t), l.2) ∈ Prod.snd '' Gr.Γg ∧
      LabGeo D Wf Pc.D (DmL Pc.D lq hlq Bq) (¬ UseFr) (glE D Wf Pc.D (DmL Pc.D lq hlq Bq) l.1.2) ∧
      rowLbl T.Qp l = Sat10Rel.labPM lab (zrP T.Qp.R j (l.1.2, t)) ∧
      Sat10Rel.labPM lab (zrP T.Qp.R j (l.1.2, t)) ∈ Gr.C ∧
      labRow I.G (atl D Wf) (glE D Wf Pc.D (DmL Pc.D lq hlq Bq) l.1.2) = (rows I.G j (zrP T.Qp.R j
          (l.1.2, t))).2 ∧
      eucl (labRow I.G (atl D Wf) l.2) ≤ T.y'B := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := h
  set ω := zrP T.Qp.R j (l.1.2, t) with hω
  have hsg := HS.hGd2 ω h2
  have hv : ((0 : ℤ), ((T.Qp.M (hνM := hνM) (hνC := hνC) HS hdw (T.Z.toV2 T.Bst)).ιp i j ω).1) = l.1
      := (congrFun (v_W0 (T.Qp.M (hνM := hνM) (hνC := hνC) HS hdw (T.Z.toV2 T.Bst)) i N j)
      ω).symm.trans h3
  have ha : l.1.2 = (rdP T.Qp.R (T.Qp.Ap i) j ω).1 := (congrArg Prod.snd hv).symm
  have hc : (rdP T.Qp.R (T.Qp.Ap i) j ω).2 = t := h4
  have hs := T.Qp.hglS HS hdw h1
  obtain ⟨k1, k2⟩ := labGeo_early (D := D) (Wf := Wf) (hsg j) hdw
  have hLG := k1.of_secC (hs.secC_eq k1 hdw k2)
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
  refine ⟨by rw [ha]; rfl, h1, ?_, (hsg j).2.1, (Gr.hΓg _ e3).1, ⟨_, e3, rfl⟩, by rw [ha]; exact
      hLG,
    ?_, ?_, ?_, ?_⟩
  · rw [ha, ← hc]; exact T.Qp.hrowC h1
  · -- the label of the source, transported
    have hbd : lab (SL2.aSL (-(j : ℝ)) • ω) = bwd j (lab ω) := by
      have h12 := (T.Qp.mem_A.1 h1).2.1.2 j
      have hu : lab (SL2.aSL (-(j : ℝ)) • ω) univ = 1 := by
        have := (hsg j).2.2.1
        rwa [show I.G.pr (Sat10Inc.secAtJ I.G j ω) = SL2.aSL (-(j : ℝ)) • ω from
          I.G.pr_sec _ ((I.G.smul_mem_support_iff _ _).2 (hsg j).1.1)] at this
      have hu0 : lab ω univ = 1 := by
        have := (hsg 0).2.2.1
        rw [show I.G.pr (Sat10Inc.secAtJ I.G 0 ω) = SL2.aSL (-((0 : ℕ) : ℝ)) • ω from
          I.G.pr_sec _ ((I.G.smul_mem_support_iff _ _).2 (hsg 0).1.1)] at this
        simpa [SL2.aSL_zero] using this
      have i1 : IsProbabilityMeasure (lab (SL2.aSL (-(j : ℝ)) • ω)) := ⟨hu⟩
      have i0 : IsProbabilityMeasure (lab ω) := ⟨hu0⟩
      have i2 : IsProbabilityMeasure (bwd j (lab ω)) :=
        ⟨by rw [bwd, Measure.map_apply (Sat10Inc.measurable_aSL j) MeasurableSet.univ,
          preimage_univ, hu0]⟩
      have h13 := congrArg D.LC.dec h12
      rwa [D.LC.dec_code _ i1, D.LC.dec_code _ i2] at h13
    have hu0 : lab ω univ = 1 := by
      have := (hsg 0).2.2.1
      rw [show I.G.pr (Sat10Inc.secAtJ I.G 0 ω) = SL2.aSL (-((0 : ℕ) : ℝ)) • ω from
        I.G.pr_sec _ ((I.G.smul_mem_support_iff _ _).2 (hsg 0).1.1)] at this
      simpa [SL2.aSL_zero] using this
    have h14 : D.lbl (glE D Wf Pc.D (DmL Pc.D lq hlq Bq) l.1.2).2 = bwd j (lab ω) := by
      rw [ha]
      refine hs.hlbl.trans ?_
      rw [early_eq (hsg j).1]
      refine (D.lbl_codeOf (hsg j).1.2).trans ?_
      exact (congrArg lab (I.G.pr_sec _ ((I.G.smul_mem_support_iff _ _).2 (hsg j).1.1))).trans hbd
    have h15 : l.1.2.1 = j := by rw [ha]; rfl
    have h16 : fwdM I j (bwd j (lab ω)) = lab ω := by
      rw [fwdM, bwd, Measure.map_map (continuous_const_smul _).measurable
        (continuous_const_smul _).measurable]
      convert Measure.map_id using 2
      funext x
      simp [smul_smul, SL2.aSL_mul, SL2.aSL_zero]
    refine Subtype.ext ?_
    show (if fwdM I l.1.2.1 (D.lbl _) univ = 1 then _ else _) = if lab ω univ = 1 then _ else _
    rw [ite_eq_left hu0, h15, h14, h16, ite_eq_left hu0]
  · have := e1.2.2.1
    change Sat10Rel.labPM lab (PlaqueAtlasT.toZero (atl D Wf) j (PlaqueAtlasT.earlyPt (atl D Wf) j
        ω))
      ∈ Gr.C at this
    rwa [e1t] at this
  · rw [ha]
    exact (hs.row k2).trans (labRow_earlyPt_of_good I.G (atl D Wf) (hsg j).1)
  · have h12 := T.hyBad _ h9
    have h13 : labRow I.G (atl D Wf) (T.Qp.Φp i N j (ω, l.2)).1 = labRow I.G (atl D Wf) l.2 :=
      row_prSet h11
    change eucl (rowCast I.G T.hd (labRow I.G (atl D Wf) (T.Qp.Φp i N j (ω, l.2)).1)) ≤ _ at h12
    rwa [h13, eucl_rowCast7] at h12

set_option maxHeartbeats 1600000 in
/-- **the second row of the partner label of a row lies in the plane `D̃` of that label** (tex 4100,
4350) -/
theorem StageMixPre.row_plane {i : Fin T.Qp.Kp} {Eg : ℕ → Set ((ℕ × (atl D Wf).𝒜) × (Fin p → ℝ))}
    {Exc : ℕ → ℕ → Set ((ℕ × (atl D Wf).𝒜) × (Fin p → ℝ))} {N j : ℕ}
    {l : (ℤ × (ℕ × ELab I p)) × (ℕ × (atl D Wf).𝒜)} {t : Fin (p + 1) → ℝ}
    (h : (l, t) ∈ T.Rows i Eg Exc N j) : toEn I.G T.hd (labRow I.G (atl D Wf) l.2) ∈
      (rowSet D Wf Pc.D (DmL Pc.D lq hlq Bq) T.hd l.2).Dp := by
  have h11 : (zrP T.Qp.R j (l.1.2, t), l.2) ∈ prSet T.Qp i N j := h.2.2.2.2.2.2.2.2.2.2
  have h12 := plane_prSet h11
  exact h12

set_option maxHeartbeats 1600000 in
/-- **the terminal points of a row have the same ergodic measure** (tex 2322–2324, 4281–4283; needed
for the step `list`) -/
theorem StageMixPre.row_lab {i : Fin T.Qp.Kp} {Eg : ℕ → Set ((ℕ × (atl D Wf).𝒜) × (Fin p → ℝ))}
    {Exc : ℕ → ℕ → Set ((ℕ × (atl D Wf).𝒜) × (Fin p → ℝ))} {N j : ℕ}
    {l : (ℤ × (ℕ × ELab I p)) × (ℕ × (atl D Wf).𝒜)} {t : Fin (p + 1) → ℝ}
    (h : (l, t) ∈ T.Rows i Eg Exc N j) :
    IsProbabilityMeasure (lab (zrP T.Qp.R j (l.1.2, t))) ∧
      lab (prP T.Qp i N j (zrP T.Qp.R j (l.1.2, t), l.2)) = lab (zrP T.Qp.R j (l.1.2, t)) := by
  have h11 : (zrP T.Qp.R j (l.1.2, t), l.2) ∈ prSet T.Qp i N j := h.2.2.2.2.2.2.2.2.2.2
  have h12 := prob_src (HS.hGd2 _ h.2.1 0)
  exact ⟨h12, lab_prSet h11 h12⟩

set_option maxHeartbeats 4000000 in
/-- **the first row of the corrected partner at a row** (tex 4247–4258), from the unique solution at
the
pairs of `prSet` (`Sat17Com.prU`) and the transversality of the pair (`brBd_row`, tex 4164–4168) -/
theorem StageMixPre.row_partner {i : Fin T.Qp.Kp} {Eg : ℕ → Set ((ℕ × (atl D Wf).𝒜) × (Fin p → ℝ))}
    {Exc : ℕ → ℕ → Set ((ℕ × (atl D Wf).𝒜) × (Fin p → ℝ))} {N j : ℕ}
    {ll : (ℤ × (ℕ × ELab I p)) × (ℕ × (atl D Wf).𝒜)} {t : Fin (p + 1) → ℝ}
    (hBon : BadOn (atl D Wf) Gr T.Bad)
    (hGv : ∀ ω ∈ Gd, ∀ j, ω ∈ srcV I FI Fl lab Wst Pc.D (DmL Pc.D lq hlq Bq) (¬ UseFr)
      (iM I.G.V.N l) j)
    (h : (ll, t) ∈ T.Rows i Eg Exc N j) (hj : T.jl₀ ≤ j) (hp1 : p + 1 ≤ I.G.V.dV - 1)
    (hφ : T.Qp.Φg i N j = Sat16Com.PhiM D Wf GD Pc hlq Bq hp1 T.Qp.hLq j)
    (hiso : ∀ v ∈ I.G.V.K, ∀ w ∈ I.G.V.K,
      Sat10Len.relP I.G.V v ⬝ᵥ Sat10Len.relP I.G.V w = v ⬝ᵥ w)
    (hcel : (mixDat D Wf Pc.D (DmL Pc.D lq hlq Bq) T.hd T.Qp.px (αS Pc lq) UseFr T.ρb T.cz
        T.ct).lcode ll.2 = (mixDat D Wf Pc.D (DmL Pc.D lq hlq Bq) T.hd T.Qp.px (αS Pc lq) UseFr T.ρb
          T.cz T.ct).lcode (glE D Wf Pc.D (DmL Pc.D lq hlq Bq) ll.1.2))
    {T' : En K.d ≃L[ℝ] En K.d}
    (hT : ∀ v, T' (toEn I.G T.hd v) =
      toEn I.G T.hd (I.G.ρ (γint I.G j 0 (zrP T.Qp.R j (ll.1.2, t))) v)) {v₀ : En K.d}
    (hv₀ : v₀ = T'.symm ((T.Geo j ((ll.1.1, glE D Wf Pc.D (DmL Pc.D lq hlq Bq) ll.1.2), ll.2)).PY T'
      (T' (graphMap (T.Geo j ((ll.1.1, glE D Wf Pc.D (DmL Pc.D lq hlq Bq) ll.1.2), ll.2)).H₀
        (T.Obj.Δ₀ j ((ll.1.1, glE D Wf Pc.D (DmL Pc.D lq hlq Bq) ll.1.2), ll.2))
        (T.Obj.α j (glE D Wf Pc.D (DmL Pc.D lq hlq Bq) ll.1.2)) (dj j)
        (projAlong (T.Geo j ((ll.1.1, glE D Wf Pc.D (DmL Pc.D lq hlq Bq) ll.1.2), ll.2)).Dp
          (T.Geo j ((ll.1.1, glE D Wf Pc.D (DmL Pc.D lq hlq Bq) ll.1.2), ll.2)).Npl
          (cubeRow (T.Qp.X₀p ll.1.2) (T.Qp.Wrp ll.1.2) t + v₀)))))) :
    toEn I.G T.hd (rows I.G j (prP T.Qp i N j (zrP T.Qp.R j (ll.1.2, t), ll.2))).1 =
      (omCLM (omK I.G T.hd) (cubeRow (T.Qp.X₀p ll.1.2) (T.Qp.Wrp ll.1.2) t + v₀)
        (toEn I.G T.hd (labRow I.G (atl D Wf) ll.2)))⁻¹ •
          (cubeRow (T.Qp.X₀p ll.1.2) (T.Qp.Wrp ll.1.2) t + v₀) := by
  obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11⟩ := StageMixPre.row_facts hBon h
  have hz : (zrP T.Qp.R j (ll.1.2, t), ll.2) ∈ prSet T.Qp i N j := h.2.2.2.2.2.2.2.2.2.2
  have hU := hz.2.2.2.2.2.2.1 hp1
  have hGd := h.2.1
  have hB := h.2.2.2.2.1
  have hR := h.2.2.2.2.2.1
  have hv := h.2.2.1
  set ω := zrP T.Qp.R j (ll.1.2, t) with hω
  have hsg := HS.hGd2 ω hGd j
  have hv' : ((0 : ℤ), ((T.Qp.M (hνM := hνM) (hνC := hνC) HS hdw (T.Z.toV2 T.Bst)).ιp i j ω).1) =
      ll.1 := (congrFun (v_W0 (T.Qp.M (hνM := hνM) (hνC := hνC) HS hdw (T.Z.toV2 T.Bst)) i N j)
        ω).symm.trans hv
  have ha : ll.1.2 = (j, ((Sat15Mix.RdE D GD D.hlab Pc hlq Bq T.Qp.hLq).r
      (Sat10Inc.secAtJ I.G j ω)).1) :=
    (congrArg Prod.snd hv').symm.trans (T.Qp.rd_hit (T.Qp.mem_A.1 f2).1)
  have hgs := Sat16Com.gsL_src (D := D) (Wf := Wf) (GD := GD) (hlab := D.hlab) (hLq := T.Qp.hLq)
    (K := K.dc) (hd := T.hd) hsg hdw
  have hb : glE D Wf Pc.D (DmL Pc.D lq hlq Bq) ll.1.2 =
      Sat17Com.bSr D Wf GD Pc hlq Bq T.Qp.hLq j ω := by rw [ha]; exact glE_of hgs.1
  have hbG : glE D Wf Pc.D (DmL Pc.D lq hlq Bq) ll.1.2 ∈ Sat17Com.GnB D Wf Pc hlq Bq := by
    rw [hb]; exact ⟨Sat16Com.GsB_of_GsE hgs.1, hgs.2.1⟩
  have hs := T.Qp.hglS HS hdw f2
  have hs' : SameEnl D Wf Pc.D (DmL Pc.D lq hlq Bq) (glE D Wf Pc.D (DmL Pc.D lq hlq Bq) ll.1.2)
      (PlaqueAtlasT.earlyPt (atl D Wf) j ω).1 := by
    have e := (congrArg Prod.snd hv').symm
    rw [e]; exact hs
  obtain ⟨k1, k2⟩ := labGeo_early (D := D) (Wf := Wf) hsg hdw
  have hcl : D.cmpOf (glE D Wf Pc.D (DmL Pc.D lq hlq Bq) ll.1.2).2 ∈ I.G.completeC := hs'.cmp ▸ k2
  have hq : evB D Wf Pc.D (DmL Pc.D lq hlq Bq) (glE D Wf Pc.D (DmL Pc.D lq hlq Bq) ll.1.2)
      (Sat17Com.tSr D GD Pc hlq Bq T.Qp.hLq j ω) = Sat10Inc.secAtJ I.G j ω := by
    rw [hb]
    have e1 := ev_eq_evB (Sat10Inc.enlMix D Pc.D (DmL Pc.D lq hlq Bq)
      (Sat10Inc.measurable_eMix GD D.hlab Pc (DmL Pc.D lq hlq Bq) hlq) T.Qp.hLq) hgs.1
        ((Sat15Mix.RdE D GD D.hlab Pc hlq Bq T.Qp.hLq).r (Sat10Inc.secAtJ I.G j ω)).2
    exact e1.symm.trans ((Sat15Mix.RdE D GD D.hlab Pc hlq Bq T.Qp.hLq).ev_r _ hsg.1.2)
  have hgj : SL2.aSL (-(j : ℝ)) • ω ∈ I.G.good := (I.G.smul_mem_good_iff _ _).2 hsg.2.1
  have hpr : I.G.pr (Sat10Inc.secAtJ I.G j ω) = SL2.aSL (-(j : ℝ)) • ω := I.G.pr_sec _ hgj.2
  have hT2 : ∀ v, T' (toEn I.G T.hd v) =
      toEn I.G T.hd (I.G.ρ (Sat15Com.gB I.G j (Sat10Inc.secAtJ I.G j ω))⁻¹ v) := fun v => by
    rw [Sat15Com.gB_eq (by rw [hpr]; exact hgj) (by rw [hpr]; rfl), hT,
      ← Sat16Mix.γint_visit hsg.2.1]
  -- the transversality of the pair
  obtain ⟨g1, g2, g3, -, g5⟩ := sameLab (K := K.dc) T.hd hsg hdw hs'
  have hbr : ∀ a, ((0 : ℤ), (T.M.ιp i j ω).1) = a →
      (mixDat D Wf Pc.D (DmL Pc.D lq hlq Bq) T.hd T.Qp.px (αS Pc lq) UseFr T.ρb T.cz T.ct).lcode
          ll.2 =
        (mixDat D Wf Pc.D (DmL Pc.D lq hlq Bq) T.hd T.Qp.px (αS Pc lq) UseFr T.ρb T.cz T.ct).lcode
          (glE D Wf Pc.D (DmL Pc.D lq hlq Bq) a.2) →
      trM (mixFt I.G (atl D Wf) (K := K.dc) T.hd
          (mvU I (atl D Wf) D.lbl Pc.D (DmL Pc.D lq hlq Bq) T.hd)
          (glE D Wf Pc.D (DmL Pc.D lq hlq Bq) a.2))
        (mixFt I.G (atl D Wf) (K := K.dc) T.hd
          (mvU I (atl D Wf) D.lbl Pc.D (DmL Pc.D lq hlq Bq) T.hd) ll.2)
        (T.Nf (glE D Wf Pc.D (DmL Pc.D lq hlq Bq) a.2))
        (ZqF D Wf Pc.D (DmL Pc.D lq hlq Bq) (K := K.dc) T.hd
          (glE D Wf Pc.D (DmL Pc.D lq hlq Bq) a.2)) := by
    rintro _ rfl hc
    exact (T.brBd_row hdw i j hj ω f2 (hGv ω hGd j) hB hR ll.2
      (hc.trans (T.lcode_gl hdw i j ω f2))).1
  have htr := hbr _ hv' hcel
  have hpart := Sat17Mix.partner_geo (K := K.dc) (GD := GD) (hp1 := hp1) T.hd f7 hdw hiso hbG hU.1
    (t := Sat17Com.tSr D GD Pc hlq Bq T.Qp.hLq j ω) (by rw [hb]; exact hU.2) hq
    (α := T.Obj.α j (glE D Wf Pc.D (DmL Pc.D lq hlq Bq) ll.1.2))
    ((T.hpinL j _ f7 hcl).ne_zero T.hd f7) g1 htr hT2
    (T.Geo j ((ll.1.1, glE D Wf Pc.D (DmL Pc.D lq hlq Bq) ll.1.2), ll.2)) rfl
    (T.Obj.Δ₀ j ((ll.1.1, glE D Wf Pc.D (DmL Pc.D lq hlq Bq) ll.1.2), ll.2)) rfl
    (v₀ := v₀) (by rw [f3] at hv₀; exact hv₀)
  rw [f3]
  refine Eq.trans ?_ hpart
  show toEn I.G T.hd (I.G.dev (Sat10Inc.secAtJ I.G j (prP T.Qp i N j (ω, ll.2)))).1 = _
  rw [secAtJ_prP hz, prQ, hφ, hb]
  rfl

/-- **the terminal angle and the bounds of the terminal rows at the retained good sources** (C/E;
tex 4193–4200: "It is bounded on the terminal truncations, by compactness and the bound away from
zero on the absolute quotient of `v̂_Y`") -/
def StageMixPre.AngOk (T : StageMixPre I Fm GD FI Fl hl D Wf ν hνM hνC hL S hS E K Irt lamI lamJ γ
    bud h
      Pc lq hlq Bq hBq UseFr εb εI Cret lamB Cm Is7 hdw Gd HS Gr) : Prop :=
  ∃ c₀ M B : ℝ, 0 ≤ c₀ ∧ 0 ≤ B ∧ ∀ j, T.jl₀ ≤ j → ∀ ω ∈ Gd,
    (stageCR (atl D Wf) ν hνM hνC lab S (T.Z.toV2 T.Bst)).ι j ω ∈
      (stageCR (atl D Wf) ν hνM hνC lab S (T.Z.toV2 T.Bst)).Rt →
      Sat16Com.AngAt I.G (Sat16Com.dtS D Wf Pc hlq Bq j ω) (Sat10Inc.secAtJ I.G j ω) j c₀ ∧
        eucl (I.G.dev (I.G.sec ω)).1 ≤ M ∧
          ∀ v, |I.G.V.Ωf v (I.G.dev (I.G.sec ω)).2| ≤ B * eucl v

set_option maxHeartbeats 1600000 in
/-- **`P_Y` is bounded at the rows** (tex 4196–4197) -/
theorem StageMixPre.row_PYbd {i : Fin T.Qp.Kp} {Eg : ℕ → Set ((ℕ × (atl D Wf).𝒜) × (Fin p → ℝ))}
    {Exc : ℕ → ℕ → Set ((ℕ × (atl D Wf).𝒜) × (Fin p → ℝ))} {N j : ℕ}
    {l : (ℤ × (ℕ × ELab I p)) × (ℕ × (atl D Wf).𝒜)} {t : Fin (p + 1) → ℝ}
    (h : (l, t) ∈ T.Rows i Eg Exc N j)
    (hiso : ∀ v ∈ I.G.V.K, ∀ w ∈ I.G.V.K,
      Sat10Len.relP I.G.V v ⬝ᵥ Sat10Len.relP I.G.V w = v ⬝ᵥ w)
    {c₀ M B : ℝ} (hc₀ : 0 ≤ c₀) (hB : 0 ≤ B)
    (hang : Sat16Com.AngAt I.G (Sat16Com.dtS D Wf Pc hlq Bq j (zrP T.Qp.R j (l.1.2, t)))
      (Sat10Inc.secAtJ I.G j (zrP T.Qp.R j (l.1.2, t))) j c₀)
    (hM1 : eucl (I.G.dev (I.G.sec (zrP T.Qp.R j (l.1.2, t)))).1 ≤ M)
    (hM2 : ∀ v, |I.G.V.Ωf v (I.G.dev (I.G.sec (zrP T.Qp.R j (l.1.2, t)))).2| ≤ B * eucl v)
    {T' : En K.d ≃L[ℝ] En K.d}
    (hT : ∀ v, T' (toEn I.G T.hd v) =
      toEn I.G T.hd (I.G.ρ (γint I.G j 0 (zrP T.Qp.R j (l.1.2, t))) v)) :
    ‖(T.Geo j ((l.1.1, glE D Wf Pc.D (DmL Pc.D lq hlq Bq) l.1.2), l.2)).PY T'‖ ≤ (1 + c₀) * (1 + B *
        M) := by
  obtain ⟨h1, h2, h3, -⟩ := h
  set ω := zrP T.Qp.R j (l.1.2, t) with hω
  have hsg := HS.hGd2 ω h2 j
  have hv : ((0 : ℤ), ((T.Qp.M (hνM := hνM) (hνC := hνC) HS hdw (T.Z.toV2 T.Bst)).ιp i j ω).1) =
      l.1 := (congrFun (v_W0 (T.Qp.M (hνM := hνM) (hνC := hνC) HS hdw (T.Z.toV2 T.Bst)) i N j)
        ω).symm.trans h3
  have ha : l.1.2 = (rdP T.Qp.R (T.Qp.Ap i) j ω).1 := (congrArg Prod.snd hv).symm
  have hs : SameEnl D Wf Pc.D (DmL Pc.D lq hlq Bq) (glE D Wf Pc.D (DmL Pc.D lq hlq Bq) l.1.2)
      (PlaqueAtlasT.earlyPt (atl D Wf) j ω).1 := by rw [ha]; exact T.Qp.hglS HS hdw h1
  obtain ⟨k1, k2⟩ := labGeo_early (D := D) (Wf := Wf) hsg hdw
  have hLG := k1.of_secC (hs.secC_eq k1 hdw k2)
  have hcl : D.cmpOf (glE D Wf Pc.D (DmL Pc.D lq hlq Bq) l.1.2).2 ∈ I.G.completeC := hs.cmp ▸ k2
  have hgj : SL2.aSL (-(j : ℝ)) • ω ∈ I.G.good := (I.G.smul_mem_good_iff _ _).2 hsg.2.1
  have hpr : I.G.pr (Sat10Inc.secAtJ I.G j ω) = SL2.aSL (-(j : ℝ)) • ω := I.G.pr_sec _ hgj.2
  have hback : SL2.aSL (j : ℝ) • I.G.pr (Sat10Inc.secAtJ I.G j ω) = ω := by
    rw [hpr, smul_smul, SL2.aSL_mul, add_neg_cancel, SL2.aSL_zero, one_smul]
  have hx : (I.G.dev (Sat10Inc.secAtJ I.G j ω)).1 ∈
      dtL D Wf Pc.D (DmL Pc.D lq hlq Bq) (glE D Wf Pc.D (DmL Pc.D lq hlq Bq) l.1.2) := by
    rw [hs.plane]
    refine Submodule.mem_sup_left ?_
    have e : Sat10Inc.secAtJ I.G j ω = (atl D Wf).plaqueEv ((atl D Wf).earlyPt j ω) :=
      ((atl D Wf).plaqueEv_earlyPt hsg.1).symm
    rw [e]
    exact ⟨_, (dev_plaqueEv_fst I.G (P := atl D Wf) (a := ((atl D Wf).earlyPt j ω).1) k2 _).symm⟩
  have hang' : Sat16Com.AngAt I.G (dtL D Wf Pc.D (DmL Pc.D lq hlq Bq)
      (PlaqueAtlasT.earlyPt (atl D Wf) j ω).1) (Sat10Inc.secAtJ I.G j ω) j c₀ := hang
  have hb : 0 ≤ (1 + c₀) * (1 + B * M) := by
    have : 0 ≤ M := (eucl_nonneg _).trans hM1
    positivity
  have g1 : (T.Geo j ((l.1.1, glE D Wf Pc.D (DmL Pc.D lq hlq Bq) l.1.2), l.2)).Ω = omCLM (omK (K :=
      K.dc) I.G T.hd) := rfl
  have g2 : (T.Geo j ((l.1.1, glE D Wf Pc.D (DmL Pc.D lq hlq Bq) l.1.2), l.2)).Dp = colS (mixFt I.G
      (atl D Wf) (K := K.dc) T.hd
      (mvU I (atl D Wf) D.lbl Pc.D (DmL Pc.D lq hlq Bq) T.hd)
        (glE D Wf Pc.D (DmL Pc.D lq hlq Bq) l.1.2)) := rfl
  have g3 : (T.Geo j ((l.1.1, glE D Wf Pc.D (DmL Pc.D lq hlq Bq) l.1.2), l.2)).Qf = QL D Wf Pc.D
      (DmL Pc.D lq hlq Bq) T.hd
      (glE D Wf Pc.D (DmL Pc.D lq hlq Bq) l.1.2) :=
    (QL_eq D Wf Pc.D (DmL Pc.D lq hlq Bq) T.hd _).symm
  have g4 : (T.Geo j ((l.1.1, glE D Wf Pc.D (DmL Pc.D lq hlq Bq) l.1.2), l.2)).y = toEn I.G T.hd
      (labRow I.G (atl D Wf)
      (glE D Wf Pc.D (DmL Pc.D lq hlq Bq) l.1.2)) := rfl
  have g5 : labRow I.G (atl D Wf) (glE D Wf Pc.D (DmL Pc.D lq hlq Bq) l.1.2) =
      (I.G.dev (Sat10Inc.secAtJ I.G j ω)).2 :=
    (hs.row k2).trans (labRow_earlyPt_of_good I.G (atl D Wf) hsg.1)
  have g6 : ∀ v, T' (toEn I.G T.hd v) =
      toEn I.G T.hd (I.G.ρ (Sat13Rel.trMat I.G j (Sat10Inc.secAtJ I.G j ω))⁻¹ v) := fun v => by
    rw [hT, ← Sat16Mix.γint_visit hsg.2.1]
  rw [← hs.plane] at hang'
  generalize T.Geo j ((l.1.1, glE D Wf Pc.D (DmL Pc.D lq hlq Bq) l.1.2), l.2) = Pg at g1 g2 g3 g4 ⊢
  refine ContinuousLinearMap.opNorm_le_bound _ hb fun v => ?_
  exact Sat17Com.norm_PY_geo (K := K.dc) T.hd hLG hdw hcl hiso Pg g1 g2 g3 g4
    (q := Sat10Inc.secAtJ I.G j ω) (by rw [hpr]; exact hgj) j g5 hx g6 hc₀ hang'
    (by rw [hback]; exact hM1) (by rw [hback]; exact hM2) hB v

set_option maxHeartbeats 3200000 in
/-- **The steps of a stage from the steps in the form of the paper** (tex 4189–4404): the list model
(`mixRowPar`), the compact bounds of the length test, the error levels and the data of the corrected
partner (`ContRow`) are constructed -/
theorem steps_of_rowSteps {L : Set I.G.Mt} {hLc : IsCompact L} {Ct : TermNum}
    (hLift : ∀ j, T.jl₀ ≤ j → ∀ ω,
      (stageCR (atl D Wf) ν hνM hνC lab S (T.Z.toV2 T.Bst)).ι j ω ∈ PlaqueAtlasT.hitReg (atl D Wf) j
          → (stageCR (atl D Wf) ν hνM hνC lab S (T.Z.toV2 T.Bst)).ι j ω ∈ (stageCR (atl D Wf) ν hνM
          hνC lab S (T.Z.toV2 T.Bst)).Rt → (stageCR (atl D Wf) ν hνM hνC lab S (T.Z.toV2 T.Bst)).ι j
          ω ∉ T.Bad →
        LiftBd I FI Fl hl T.hd lab Pc.D (DmL Pc.D lq hlq Bq) L Ct j ω)
    (hBon : BadOn (atl D Wf) Gr T.Bad) (hAng : T.AngOk)
    (hiso : ∀ v ∈ I.G.V.K, ∀ w ∈ I.G.V.K,
      Sat10Len.relP I.G.V v ⬝ᵥ Sat10Len.relP I.G.V w = v ⬝ᵥ w)
    (hGv : ∀ ω ∈ Gd, ∀ j, ω ∈ srcV I FI Fl lab Wst Pc.D (DmL Pc.D lq hlq Bq) (¬ UseFr)
      (iM I.G.V.N l) j) (hp1 : p + 1 ≤ I.G.V.dV - 1)
    (hφM : ∀ i N j, T.Qp.Φg i N j = Sat16Com.PhiM D Wf GD Pc hlq Bq hp1 T.Qp.hLq j)
    (H : T.RowSteps hLc) : T.Steps := by
  have hφ : ∀ i N N' j, T.Qp.Φg i N j = T.Qp.Φg i N' j := fun i N N' j =>
    (hφM i N j).trans (hφM i N' j).symm
  intro i
  change Fin T.Qp.Kp at i
  obtain ⟨RE, Cc, δE, R, hδE, hH⟩ := H i
  refine ⟨mixRowPar T.Qp Fm i R, T.chN hLc RE Cc hδE, Ct, hLift, ⟨?_, ?_⟩, fun Λ Gc => ?_⟩
  · have h1 := le_abs_self (pinC I T.C1 * T.C1)
    have h2 := abs_nonneg (pairB I * pinC I T.C1 * (absB I * T.C1 * T.Z.Cq))
    show pinC I T.C1 * T.C1 ≤ 1 + |pinC I T.C1 * T.C1| +
      |pairB I * pinC I T.C1 * (absB I * T.C1 * T.Z.Cq)|
    linarith
  · have h1 := le_abs_self (pairB I * pinC I T.C1 * (absB I * T.C1 * T.Z.Cq))
    have h2 := abs_nonneg (pinC I T.C1 * T.C1)
    show pairB I * pinC I T.C1 * (absB I * T.C1 * T.Z.Cq) ≤ 1 + |pinC I T.C1 * T.C1| +
      |pairB I * pinC I T.C1 * (absB I * T.C1 * T.Z.Cq)|
    linarith
  obtain ⟨A, hA⟩ := hH Λ Gc
  obtain ⟨c₀, MT, BT, hc₀, hBT, hang⟩ := hAng
  -- the bound of the terminal points over the graph
  obtain ⟨BX, hBX0, hBX⟩ : ∃ BX : ℝ, 0 ≤ BX ∧ ∀ ω ∈ Prod.snd '' Gr.Γg, ω ∈ I.G.good →
      ‖toEn I.G T.hd (rows I.G 0 ω).1‖ ≤ BX := by
    obtain ⟨Lk, hLk, hs⟩ := GD.sec_bdd _ (Gr.hΓ.image continuous_snd)
    obtain ⟨B, hB⟩ := hLk.exists_bound_of_continuousOn (f := fun q => eucl (I.G.dev q).1)
      ((Pencils115.continuous_eucl.comp (continuous_fst.comp I.G.dev_cont))).continuousOn
    refine ⟨max B 0, le_max_right _ _, fun ω hω hg => ?_⟩
    rw [Sat14Mix.norm_toEn, Sat12Mix.rows_zero]
    exact ((le_abs_self _).trans (hB _ (hs ω hω hg.2))).trans (le_max_left _ _)
  refine ⟨{ A with
    CI := dq
    hCI := Nat.cast_nonneg _
    CP := |(1 + c₀) * (1 + BT * MT)|
    hCP := abs_nonneg _ }, fun jl hjl u e₀ m hu hu0 he₀ hm => ?_⟩
  refine (hA jl hjl u m hu hu0 hm).mono fun ee hee => ?_
  obtain ⟨r⟩ := hee
  -- the error level of the correction: `e₁ = e₀/4`, `ζ₀ = 3e₀/4`
  set wB := ‖omCLM (omK (K := K.dc) I.G T.hd)‖ with hwB
  set YB := |T.y'B| + T.C1 with hYB
  have hC1 : 0 ≤ T.C1 := lowC_nonneg _ _ _
  have hYB0 : 0 ≤ YB := by positivity
  obtain ⟨b₀, hb₀, hb₀'⟩ := exists_small (A := 2 * (wB * YB * BX)) (by positivity) (half_pos he₀)
  refine ⟨{
    N₀ := r.N₀
    Exc := r.Exc
    hExcm := r.hExcm
    hExc := r.hExc
    hGp := fun N j hN hj l t h hOK => ?_
    b₀ := b₀
    hb₀ := hb₀
    e₁ := e₀ / 4
    he₁ := by positivity
    ζ₀ := 3 * e₀ / 4
    hζ₀ := by positivity
    he := by linarith
    ιQ := fun _ l => qInc D Wf Pc.D (DmL Pc.D lq hlq Bq) T.hd (glE D Wf Pc.D (DmL Pc.D lq hlq Bq)
        l.1.2)
    hιQ := fun N j _ _ l _ ξ => ?_
    hιn := fun _ l => norm_qInc_le D Wf Pc.D (DmL Pc.D lq hlq Bq) T.hd _
    hrow := fun N j hN hj l hc hG t h T' hT q hq hpq hqB =>
      ⟨by
        obtain ⟨k1, k2, k3⟩ := hang j (hjl.trans ((le_max_right _ _).trans hj)) _ h.2.1
            h.2.2.2.2.2.1
        exact (StageMixPre.row_PYbd h hiso hc₀ hBT k1 k2 k3 hT).trans (le_abs_self _),
        fun v₀ hv₀ => ?_⟩
    hlen := r.len
    hyt := fun N j hN hj l hc hex hG hR => ⟨hex.elim fun t ht => StageMixPre.row_plane ht, fun t h
        => ?_⟩ }⟩
  · obtain ⟨-, -, -, -, -, -, -, f1, f2, -, -⟩ := StageMixPre.row_facts hBon h
    have h1 := r.list N j hN hj l t h hOK
    have h2 : ∀ η, rowLbl T.Qp l = η → mixPr T.Qp Fm i l t ∈ (T.Lst i R).W ee η →
        mixPr T.Qp Fm i l t ∈ (T.Lst i R).W ee (rowLbl T.Qp l) := by
      rintro _ rfl h; exact h
    exact ⟨show rowLbl T.Qp l ∈ Gr.C from f1.symm ▸ f2, h2 _ f1 h1⟩
  · have h1 := qInc_mem D Wf Pc.D (DmL Pc.D lq hlq Bq) T.hd (glE D Wf Pc.D (DmL Pc.D lq hlq Bq)
      l.1.2) ξ
    rw [QL_eq] at h1
    exact h1
  · obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11⟩ := StageMixPre.row_facts hBon h
    have hpart := StageMixPre.row_partner hBon hGv h (hjl.trans ((le_max_right _ _).trans hj)) hp1
      (hφM i N j) hiso hc hT hv₀
    have hQf : (T.Geo j ((l.1.1, glE D Wf Pc.D (DmL Pc.D lq hlq Bq) l.1.2), l.2)).Qf =
        QL D Wf Pc.D (DmL Pc.D lq hlq Bq) T.hd (glE D Wf Pc.D (DmL Pc.D lq hlq Bq) l.1.2) :=
      (QL_eq D Wf Pc.D (DmL Pc.D lq hlq Bq) T.hd _).symm
    have hω : rowSrc T.Qp l.1.2 t = zrP T.Qp.R j (l.1.2, t) := by
      show zrP T.Qp.R l.1.2.1 (l.1.2, t) = _
      rw [f1]
    refine contRow_mk (Q := T.Qp) (Fm := Fm) (mz := l.1.1) Λ u rfl hQf ?_ f1 (hφ i N 0 j) hω
      h.2.2.2.2.2.2.2.2.2.2 f3 f4 f5 hT hpart ?_
    · rw [hQf]
      intro v hv
      obtain ⟨c, rfl⟩ := mem_QL D Wf Pc.D (DmL Pc.D lq hlq Bq) T.hd hv
      exact ⟨_, ⟨_, f7.qK c, rfl⟩, rfl⟩
    · -- the smallness of the correction
      have g1 : ‖toEn I.G T.hd (labRow I.G (atl D Wf) l.2) -
          (T.Geo j ((l.1.1, glE D Wf Pc.D (DmL Pc.D lq hlq Bq) l.1.2), l.2)).y‖ ≤ YB := by
        refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
        · rw [Sat14Mix.norm_toEn]; exact f11.trans (le_abs_self _)
        · show ‖toEn I.G T.hd (labRow I.G (atl D Wf) (glE D Wf Pc.D (DmL Pc.D lq hlq Bq) l.1.2))‖ ≤
            _
          rw [Sat14Mix.norm_toEn, f10]
          have hj' : T.jl₀ ≤ j := hjl.trans ((le_max_right _ _).trans hj)
          have hh : (stageCR (atl D Wf) ν hνM hνC lab S (T.Z.toV2 T.Bst)).ι j (zrP T.Qp.R j (l.1.2,
              t)) ∈ PlaqueAtlasT.hitReg (atl D Wf) j :=
            (PlaqueAtlasT.earlyPt_mem_iff (atl D Wf) j _).2 (((atl D Wf).earlyPt_mem_iff j _).2
              (HS.hGd2 _ h.2.1 j).1)
          exact ((T.hlow j hj' _ hh h.2.2.2.2.2.1 (Or.inl h.2.2.2.2.1)).low T.hLo f4).rowy
      have g2 := hBX _ f6 f5
      have g3 := hb₀' b₀ le_rfl
      calc e₀ / 4 + 2 * (wB * b₀ * _ * _) ≤ e₀ / 4 + 2 * (wB * b₀ * YB * BX) := by gcongr
        _ = e₀ / 4 + 2 * (wB * YB * BX) * b₀ := by ring
        _ ≤ 3 * e₀ / 4 := by linarith
  · obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11⟩ := StageMixPre.row_facts hBon h
    have hz : (zrP T.Qp.R j (l.1.2, t), l.2) ∈ prSet T.Qp i N j := h.2.2.2.2.2.2.2.2.2.2
    have hpos : 0 < omCLM (omK I.G T.hd) (cubeRow (T.Qp.X₀p l.1.2) (T.Qp.Wrp l.1.2) t)
        (toEn I.G T.hd (labRow I.G (atl D Wf) l.2)) := by
      rw [f3, form_toEn, labRow_eq_prQ hz]; exact hz.2.2.2.1
    have hlog : Real.exp (- -Real.log (omCLM (omK I.G T.hd) (cubeRow (T.Qp.X₀p l.1.2)
        (T.Qp.Wrp l.1.2) t) (toEn I.G T.hd (labRow I.G (atl D Wf) l.2)))) = _ :=
      (congrArg Real.exp (neg_neg _)).trans (Real.exp_log hpos)
    exact hlog.symm

end Steps

end MixRel22
end RationalBilliards
