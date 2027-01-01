/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec10_Mixed.PairObjectBounds

/-!
# The list of possible parameters at the rows of a mixed stage

"For fixed labels the alternatives are vectors `a z₀ + z'` with `z' ∈ Q'`, and a vanishing limiting
time … The errors can be made smaller than any prescribed fixed threshold" (tex 4339–4344):
`ListAt` is this terminal comparison at the rows of a patch, and `rowSteps_of_list` derives from it
the steps of the length test (tex 4377–4404).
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

/-- **the terminal comparison at the rows of a patch** (tex 4339–4344).  `ρj` the laws of the
earlier points, `Rw Exc N j` the rows off the exceptional sets, `OK` the tests, `InW` "the
parameter `(b, z)` of the row is a possible one of the label of its source at the error level".
`N₀, Exc, hExcm` (D), `hExc` (Convention 8.1: "outside arbitrarily small mass"), `list` -/
structure ListAt {Y L : Type} [MeasurableSpace Y] {pc : ℕ} (ρj : ℕ → Measure Y) (j₀ : ℕ)
    (Rw : (ℕ → ℕ → Set Y) → ℕ → ℕ → Set (L × (Fin (pc + 1) → ℝ))) (OK : ℕ → L → Prop)
    (InW : ℕ → L → (Fin (pc + 1) → ℝ) → Prop) (m : ℝ≥0∞) where
  N₀ : ℕ
  Exc : ℕ → ℕ → Set Y
  hExcm : ∀ N j, MeasurableSet (Exc N j)
  hExc : ∀ᶠ N : ℕ in atTop, ∑ j ∈ (Finset.Icc 1 N).filter (fun j => j₀ ≤ j), ρj j (Exc N j) ≤ N * m
  list : ∀ N j, N₀ ≤ N → j₀ ≤ j → ∀ l t, (l, t) ∈ Rw Exc N j → ¬ OK j l → InW j l t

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

/-- **the step at a stage** (tex 4339–4344), with the objects of the stage: a size `R` of the
parameters, then, for the constants `Λ` of Lemma 9.7 (on the charts of the compact set `L`) and
`Gc` of the growth bounds, for every test length `u ≥ u₀` and every loss `m > 0`, `ListAt` at
arbitrarily small levels -/
def StageMixPre.ListSteps {L : Set I.G.Mt} (hLc : IsCompact L) : Prop :=
  ∀ i : Fin T.Qp.Kp, ∃ R : ℝ, ∀ (Cc : ℝ)
    (Λ : LenConst I FI Fl hl T.hd ν ((T.chN hLc 1 Cc one_pos).chart l)) (Gc : GrowC I FI Fl hl ν),
    ∃ u₀ : ℝ, ∀ jl : ℕ, T.jl₀ ≤ jl → ∀ (u : ℕ) (m : ℝ), u₀ ≤ u → 0 < u → 0 < m →
      ∃ᶠ ee in (T.Lst i R).l, Nonempty (ListAt (pc := p)
        (fun j => (stageMeas ν lab S).map
          ((stageCR (atl D Wf) ν hνM hνC lab S (T.Z.toV2 T.Bst)).ι j)) (max T.Z.j₀ jl)
        (T.Rows i (rowE (atl D Wf) Λ Gc u))
        (fun j l => T.Obj.OK T.Tp j ((l.1.1, (glE D Wf Pc.D (DmL Pc.D lq hlq Bq) l.1.2)), l.2))
        (fun j l t => mixPr T.Qp Fm i l t ∈ (T.Lst i R).W ee
          (Sat10Rel.labPM lab (zrP T.Qp.R j (l.1.2, t)))) (ENNReal.ofReal m))

variable {T}

set_option maxHeartbeats 1600000 in
/-- **the steps of a stage from the terminal comparison** (tex 4377–4404 constructed) -/
theorem rowSteps_of_list {L : Set I.G.Mt} {hLc : IsCompact L} {Ct : TermNum}
    (hLift : ∀ j, T.jl₀ ≤ j → ∀ ω,
      (stageCR (atl D Wf) ν hνM hνC lab S (T.Z.toV2 T.Bst)).ι j ω ∈ PlaqueAtlasT.hitReg (atl D Wf) j →
      (stageCR (atl D Wf) ν hνM hνC lab S (T.Z.toV2 T.Bst)).ι j ω ∈
        (stageCR (atl D Wf) ν hνM hνC lab S (T.Z.toV2 T.Bst)).Rt →
      (stageCR (atl D Wf) ν hνM hνC lab S (T.Z.toV2 T.Bst)).ι j ω ∉ T.Bad →
        LiftBd I FI Fl hl T.hd lab Pc.D (DmL Pc.D lq hlq Bq) L Ct j ω)
    (hBon : BadOn (atl D Wf) Gr T.Bad)
    (hGv : ∀ ω ∈ Gd, ∀ j, ω ∈ srcV I FI Fl lab Wst Pc.D (DmL Pc.D lq hlq Bq) (¬ UseFr)
      (iM I.G.V.N l) j) (hFA : FirstAt D) (hιs : Sat11Mix.SecIso I.G)
    (hφ : ∀ i N N' j, T.Qp.Φg i N j = T.Qp.Φg i N' j) (H : T.ListSteps hLc) : T.RowSteps hLc := by
  obtain ⟨Cc, hCc⟩ := StageMixPre.exists_len' (T := T) hLc hLift hBon hGv hFA hιs hφ
  intro i
  obtain ⟨R, hR⟩ := H i
  refine ⟨1, Cc, 1, R, one_pos, fun Λ Gc => ?_⟩
  obtain ⟨Kκ, Kδ, cl, Kz, Dz, h1, h2, h3, h4, hL⟩ := hCc Λ
  obtain ⟨u₀, hu₀⟩ := hR Cc Λ Gc
  refine ⟨{
    CP := 0
    CI := 0
    Kκ := Kκ
    Kδ := Kδ
    cl := cl
    Kz := Kz
    Dz := Dz
    u₀ := max u₀ Λ.u₁
    hCP := le_rfl
    hCI := le_rfl
    hKκ := h1
    hKδ := h2
    hcl := h3
    hKz := h4 }, fun jl hjl u m hu hu0 hm => ?_⟩
  refine (hu₀ jl hjl u m ((le_max_left _ _).trans hu) hu0 hm).mono fun ee hee => ?_
  obtain ⟨r⟩ := hee
  refine ⟨{
    N₀ := r.N₀
    Exc := r.Exc
    hExcm := r.hExcm
    hExc := r.hExc
    list := r.list
    len := fun N j hN hj l hc hG Eh hEh hEs A₀ hA hAm hE t₀ ht₀ ζ' hz0 hz => ?_ }⟩
  exact hL i _ r.Exc N j u (hjl.trans ((le_max_right _ _).trans hj))
    (by exact_mod_cast (le_max_right _ _).trans hu) l hc Eh A₀ hA hE t₀ ht₀ ζ' hz0 hz

end Steps

end MixRel22
end RationalBilliards
