/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec10_Mixed.InitialCells
import RationalBilliards.Sec08_Matching.PatchWithoutDepth
import RationalBilliards.Sec10_Mixed.FrameAtZero
import RationalBilliards.Sec10_Mixed.LengthTestNumbers
import RationalBilliards.Sec10_Mixed.BasePointRowBounded
import RationalBilliards.Sec10_Mixed.CubeCoordinates
import RationalBilliards.Sec10_Mixed.AbsolutePlaneOfPair
import RationalBilliards.Sec10_Mixed.FirstCubeDirection
import RationalBilliards.Sec10_Mixed.GeneratorLowerBound
import RationalBilliards.Sec10_Mixed.GridNumbers
import RationalBilliards.Sec10_Mixed.GraphSize
import RationalBilliards.Sec10_Mixed.EarlierPointRestrictions
import RationalBilliards.Sec10_Mixed.ForecastNumbers
import RationalBilliards.Sec10_Mixed.PairsOnSheet
import RationalBilliards.Sec10_Mixed.RowTestBounds
import RationalBilliards.Sec10_Mixed.DensityLoss
import RationalBilliards.Sec10_Mixed.RestrictionLoss

/-!
# Proposition 10.3 at one stage

"Testing a moving normal": Lemma 7.6 is applied to the terminal comparison (tex 4339–4344).
`MixRel22.StageMixPre` collects the choices and data of a mixed stage before the forecasts; from
the complete stage follow the mixed experiment (`StageMixV25L.experiment`) and Proposition 10.3 at
the stage (`mix_excluded_stage_of_V25L`, tex 4084–4486).
-/

open MeasureTheory Set Filter Matrix ProbabilityTheory
open scoped ENNReal NNReal MatrixGroups CompactlySupported Topology BoundedContinuousFunction

namespace RationalBilliards
namespace MixRel22

section MixStage25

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

section BuilderV25L

/-- the numbers of `Sat16Mix.GeoNum` at the stage: `C₁` the bound of the lifts, `cz, ct` the meshes
of the cells, `δα` the bound of `|α|`, `L` the side of the cubes, `n` their dimension, `B` the
distance of the
base point of the global label from the corner of the cube -/
noncomputable def geoN (I : StratumInputs 𝔐 μ) (K : MixedConstants) (hd : K.d = I.G.V.dV)
    (C₁ cz ct δα L : ℝ) (n : ℕ) (B : ℝ) : RowNums where
  aB := δα
  sz := 2 * splC I C₁ * (K.d * cz)
  st := 2 * splC I C₁ * (K.d * (cz * δα + ct))
  rB := C₁ + 2 * (n * L)
  pB := pinC I C₁
  yB := C₁
  fB := matN (omK I.G (K := K.dc) hd) * C₁
  xB := C₁ + 2 * (n * L) + B
  nB := splC I C₁

/-- **The mixed stage** (Proposition 10.3, tex 4084–4486). Parameters as there, without the
section spaces and the section vectors of the mixed line; `Fm` the stage-independent inputs of the
list model of Lemma 7.6 (`StratumInputs.RelModelIn`, as of the stage); `dq = dim Q`,
`dq - 1 = dim Q'`; `lq` the vector of the mixed line of a larger coset (D, tex 4113–4115), read at
the larger coset of the plaque point (`Sat11Mix.vecU`). -/
structure StageMixPre (I : StratumInputs 𝔐 μ) (Fm : I.RelModelIn) (GD : GeomData I)
    (FI : FlatInputs I.G)
    (Fl : ∀ k, k ≤ I.G.V.N - 2 → Cover.FlatBundle FI 0 → Cover.FlatBundle.bSub FI k) {l : ℕ}
    (hl : l + 2 ≤ I.G.V.N - 2)
    {lab : unitAreaLocus A → Measure (unitAreaLocus A)}
    {Wst : Measure (unitAreaLocus A) → I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)} {p : ℕ}
    (D : GeomAtlas.AtlasData I.G lab Wst p)
    (Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ))
    (ν : Measure (unitAreaLocus A)) [IsFiniteMeasure ν] (hνM : ν (μ.support)ᶜ = 0)
    (hνC : ∀ᵐ x ∂ν, ∀ q : I.G.Mt, I.G.pr q = x → I.G.comp q ∈ I.G.completeC)
    (hL : LabelData ν lab)
    (S : Set (Measure (unitAreaLocus A))) (hS : MeasurableSet S) [Fact (ν (lab ⁻¹' S) ≠ 0)]
    (E : Set (unitAreaLocus A)) (K : MixedConstants) (Irt lamI lamJ γ bud : ℝ) (h : ℕ)
    {dw dq : ℕ} (Pc : CaseParam.PCoord I (Lbl I) dw dq)
    (lq : Lbl I → I.G.Cmp × (Fin I.G.V.dV → ℝ) → Fin dq → ℝ)
    (hlq : Measurable fun x : Lbl I × (I.G.Cmp × (Fin I.G.V.dV → ℝ)) => lq x.1 x.2)
    (Bq : Lbl I → Matrix (Fin dq) (Fin (dq - 1)) ℝ) (hBq : Measurable Bq) (UseFr : Prop)
    (εb : ℝ≥0∞) (εI Cret lamB Cm : ℝ) (Is7 : Sec7Inputs I.G) (hdw : p = dw + 1)
    (Gd : Set (unitAreaLocus A))
    (HS : StageSrc D GD hL.meas Pc lq hlq Bq (¬ UseFr) ν S Gd) {εg : ℝ≥0∞}
    (Gr : Sat10Rel.StageGraph Fm ν lab S εg) where
  Bst : ℝ
  /-- **The used part of the global charts** (`ChartRestStage.ChartRestZ`, classified there;
  constructed on a real plaque atlas by `Sat6Charts.exists_chartRestZ_qnPin`): the retained set,
  the bound on `q_j`, their losses, the first visit `j₀`, and the absence of atoms of the section
  laws. The record of the stage is `R := Z.toV2 Bst` (one bin; its partner carries no information).
-/
  Z : ChartRestStage.ChartRestZ (atl D Wf) (stageMeas ν lab S)
  hd : K.dc.d = I.G.V.dV
  hE : MeasurableSet E
  /-- (C) **the compact restriction of the earlier points, chosen** ("Choose the compact bounds and
  coarse patches to meet their share of this budget", tex 4056): `hgrid` is asked for `Kr`, `Gs`
  only, and `jl₀` may depend on them. Such a set exists for every share `ε_K > 0` by the heights
  and `PlaqueProper` (`Sat6RelStage.exists_restriction`); that replaces
  `hpp, Gr, hGrm, hGr, hGr_ae'`. `Kr` is a set of **timed** plaque data, so it may also contain the
  smallness of `α` at late visits (tex 4149–4150, "We work at late retained hits, where `|α|` is
  arbitrarily small"; tex 4422–4423, 4452–4453), which no preimage `RetCpt` of a compact set of
  untimed data can express -/
  Kr : Set ((ℕ × (atl D Wf).𝒜) × (Fin p → ℝ))
  hKr : MeasurableSet Kr
  /-- (C) the growth restriction of the sources (Convention 8.1, tex 2926–2932); `univ` is
  allowed -/
  Gs : Set (unitAreaLocus A)
  hGs : MeasurableSet Gs
  /-- (D) the share of the two restrictions -/
  εK : ℝ≥0∞
  /-- (C/G) the mean loss of the two restrictions is within the share (Convention 8.1: "make the
  upper limit as `N → ∞` of the mean discarded mass at most that budget", tex 2926–2932) -/
  hKrL : ∀ᶠ N : ℕ in atTop, ∑ j ∈ Finset.Icc 1 N,
    stageMeas ν lab S ((stageCR (atl D Wf) ν hνM hνC lab S (Z.toV2 Bst)).ι j ⁻¹' Kr ∩ Gs)ᶜ ≤ N * εK
  hq : 1 ≤ K.q
  /-- (D) the parameters of the tests -/
  Tp : MixPar
  htop : Tp.top = true ↔ ¬ UseFr
  /-- (D) the tolerance of the graph tests: "Take `τ = e^{-12h}`" (tex 4452) -/
  hτ : Tp.τ = Real.exp (-(12 * (h : ℝ)))
  /-- (D) the tolerance of the row test at `ℓ = 0`: "Use the row prediction (eq:mixedrow) at
  tolerance `e^{-12h}`" (tex 4434) -/
  hτr : Tp.τr = Real.exp (-(12 * (h : ℝ)))
  /-- (D) the retention share, fixed first; positive -/
  εR : ℝ≥0∞
  hεR : 0 < εR
  /-- (C) **the retention of the two ends, chosen by the stage**: `Bad` is the complement of a
  compact set of earlier points ("Take a compact set of generic points with their exceptional
  labels", tex 2321; "Charge the terminal compact set and all exceptional transport events to the
  original marginals", tex 4291–4293; "Choose the compact bounds and coarse patches to meet their
  share of this budget", tex 4056). -/
  Bad : Set ((ℕ × (atl D Wf).𝒜) × (Fin p → ℝ))
  hBadm : MeasurableSet Bad
  /-- The mean loss of the retention is within its share (Convention 8.1, tex 2926–2932). the
  retained set `Rt` of the charts need not contain `Badᶜ`: its loss `η_q + ε_G`, fixed before the
  patches, is paid once, by the sources (`Sat8Mix.srcPart`), and only `ε_R`, which can be named
  after the patches, is multiplied by the constants of Lemma 8.5 (tex 4055–4070, 3686) -/
  hBadj : ∀ᶠ N : ℕ in atTop, ∑ j ∈ Finset.Icc 1 N,
    (stageMeas ν lab S).map ((stageCR (atl D Wf) ν hνM hνC lab S (Z.toV2 Bst)).ι j) Bad ≤ N * εR
  /-- (D) the first late visit allowed ("the starting index can depend on the widths", tex
  4068; "This gives no uniform rate in the late visit index", tex 4403–4404) -/
  jl₀ : ℕ
  /-- (C) the side of the second-row bins: "For `ℓ > 0` take `ρ_b = ε_h`" (tex 4419) -/
  ρb : ℝ
  /-- (C) `0 < ρ_b ≤ 1`; (D) "For `ℓ = 0` use `ρ_b = 1`" (tex 4432) -/
  hρb : 0 < ρb ∧ ρb ≤ 1 ∧ (¬ UseFr → ρb = 1)
  /-- (C) the constants of the meshes `cd|α|`, `c_r d` in the units of the coordinates (tex
  4172–4174) -/
  cz : ℝ
  /-- (C) a number -/
  hcz : 0 < cz
  ct : ℝ
  /-- (C) a number -/
  hct : 0 < ct
  /-- **The patches of the enlarged plaques** (`Sat15Mix.MixPatchIn`, classified there; tex
2894–2957, 3224–3260, 3680–3691, 4170–4188, 4279–4288). -/
  Qp : MixPatchIn D Wf GD hL.meas Pc hlq Bq (K := K.dc) hd UseFr ρb cz ct ν S Gd
    (fun j => (stageCR (atl D Wf) ν hνM hνC lab S (Z.toV2 Bst)).ι j ⁻¹'
      (stageCR (atl D Wf) ν hνM hνC lab S (Z.toV2 Bst)).Rt)
    (stageCR (atl D Wf) ν hνM hνC lab S (Z.toV2 Bst)).j₀
  /-- (D) the forecast shares of the patches -/
  εFp : Fin (Qp.M (hνM := hνM) (hνC := hνC) HS hdw (Z.toV2 Bst)).Kp → ℝ≥0∞
  /-- (D) the forecast shares are positive -/
  hεFp : ∀ i, 0 < εFp i
  /-- (C) **the compact restriction of the earlier points** (tex 4137–4142, 4157–4158): a compact
set of marked points and a bound of the slope of the canonical lift `Ê_{ℓ+1}` ("At retained earlier
hits all lifted slopes are bounded"). the constants of the flat splitting (`Sat16Mix.splC`), of the
bounds of `p̂` (`pinC`) and of the transversality of `v̂ + z₀` (`lowK`) are functions of them. -/
  Lo : Set I.G.Mt
  /-- (C) compact -/
  hLo : IsCompact Lo
  /-- (C) the bound of the slope -/
  Cl : ℝ
  /-- (C) the bound of `|α|` at the retained visits ("We work at late retained hits, where `|α|` is
  arbitrarily small", tex 4149–4150) -/
  δα : ℝ
  /-- (C) a number -/
  hδα : 0 ≤ δα ∧ δα ≤ 1
  /-- (C) **the earlier points of the late visits are in the restriction** (`Sat16Mix.LowV`), in the
  retained set of the charts and in one of the two restrictions of the builder (`Kr`, the complement
  of `Bad`).  It fails with arbitrarily small mass at every late visit, with `Lo, Cl` chosen before
  `δα` (`Sat16Mix.exists_lowV_mass`, `exists_lowSet`) -/
  hlow : ∀ j, jl₀ ≤ j → ∀ ω,
    (stageCR (atl D Wf) ν hνM hνC lab S (Z.toV2 Bst)).ι j ω ∈ PlaqueAtlasT.hitReg (atl D Wf) j →
    (stageCR (atl D Wf) ν hνM hνC lab S (Z.toV2 Bst)).ι j ω ∈
      (stageCR (atl D Wf) ν hνM hνC lab S (Z.toV2 Bst)).Rt →
    ((stageCR (atl D Wf) ν hνM hνC lab S (Z.toV2 Bst)).ι j ω ∉ Bad ∨
      (stageCR (atl D Wf) ν hνM hνC lab S (Z.toV2 Bst)).ι j ω ∈ Kr) →
    LowV I FI Fl (iM I.G.V.N l) lab Pc.D (DmL Pc.D lq hlq Bq) Lo Cl δα j ω
  /-- (C, order of choices) two meshes are small against the flat splitting at the late visits
  ("throughout a sufficiently small neighborhood", tex 4166; `Sat16Mix.exists_late_numbers`) -/
  hlate : splC I (lowC I Lo Cl) * (K.d * (cz * Real.exp (-(jl₀ : ℝ)) * δα +
    ct * Real.exp (-(jl₀ : ℝ)))) ≤ 1 / 2
  /-- (C) **the constants of the tests (10.4)** (`Sat17Mix.TestNum`): positive meshes `c, c_r`, then
`C_u, C_w` large against the compact bounds -/
  hTn : TestNum Tp (geoN I K hd (lowC I Lo Cl) cz ct δα Qp.Lq (p + 1) (p * D.L))
    (genK I (pinC I (lowC I Lo Cl)) (lowC I Lo Cl))⁻¹
    (pinC I (lowC I Lo Cl) * lowC I Lo Cl * (absB I * lowC I Lo Cl * Z.Cq)) ‖omCLM (omK I.G hd)‖
  /-- (Lemma 8.5; tex 3224–3246, 4270–4273) **the partner lies on the sheet of the source**, for
almost every pair of a retained source and a partner label of the kernel of a patch
(`Sat17Mix.prSet`: canonical lift, common matrix, positive pairing). -/
  hpr : ∀ (i : Fin (Qp.M (hνM := hνM) (hνC := hνC) HS hdw (Z.toV2 Bst)).Kp) (N j : ℕ), Z.j₀ ≤ j →
    ∀ᵐ x ∂(((stageMeas ν lab S).restrict (patchHs
      ((Qp.M (hνM := hνM) (hνC := hνC) HS hdw (Z.toV2 Bst)).ιp i)
      ((Qp.M (hνM := hνM) (hνC := hνC) HS hdw (Z.toV2 Bst)).Hcp i) j)) ⊗ₘ
      ((Qp.M (hνM := hνM) (hνC := hνC) HS hdw (Z.toV2 Bst)).κp i N j).comap
        ((Qp.M (hνM := hνM) (hνC := hνC) HS hdw (Z.toV2 Bst)).v i N j)
        ((Qp.M (hνM := hνM) (hνC := hνC) HS hdw (Z.toV2 Bst)).measurable_v
          (fun _ => measurable_const) i N j)),
      (stageCR (atl D Wf) ν hνM hνC lab S (Z.toV2 Bst)).ι j x.1 ∈
        (stageCR (atl D Wf) ν hνM hνC lab S (Z.toV2 Bst)).Rt → x ∈ prSet Qp i N j
  y'B : ℝ
  /-- (C) the second rows of the retained points are bounded ("Take a compact set", tex 2321; used
  at
  the partners in the row test, tex 4343–4354) -/
  hyBad : ∀ y, y ∉ Bad → eucl (rowCast I.G hd (labRow I.G (atl D Wf) y.1)) ≤ y'B
  /-- (D, order of choices) the shares of the source restrictions, the mass hit by no patch, the
  retention of the two ends of all patches and the forecasts of all patches are below the budget
  ("arbitrarily small subsequent errors may be summed over this family", tex 3686) -/
  hbud : (Z.ηq + Z.εG) + εb + εK + Qp.εunc + (1 + ∑ i, (Qp.PB (hνM := hνM) (hνC := hνC) HS (Z.toV2
      Bst) Is7 hL hS hdw i).Cdom) * εR + ∑ i, εFp i <
    ENNReal.ofReal bud
  hdC : (K.d : ℝ) ≤ K.C₀ ^ 2
  /-- (C) the slack of the good blocks is at most `γ` ("after reducing their slack", tex 4247) -/
  hεγ : εI ≤ γ
  /-- (C, order of choices) the constant of the ratio `e^{-l} ≪ |α₁/α| ≪ e^l` (tex 4452–4459), from
  the bounds of `p̂` (`Sat16Mix.pinBd_src`) -/
  hCαp : pinC I (lowC I Lo Cl) ^ 2 * K.C ≤ K.Cα
  /-- (C) **the truncations at the terminal points** (tex 4140–4142: "At terminal hits truncate
  `v̂_Y` above, and its absolute quotient norm away from zero. These bounds lose arbitrarily little
  mass"): `v̂_Y + z₀` of the terminal label is at most `Cp₀`, and its distance from `W + K` at
  least `Cp₀⁻¹` (`AlphaPin` with `α = 1` and `p̂ = v̂_Y + z₀`).  One law, no visit; the loss is
  small: `Sat13Mix.exists_termPin_mass`.  With the bounds of `p̂` it gives `e^{-j} ≪ |α_j| ≪ e^j`
  (`initAll`) and with it the number of initial cells -/
  Cp₀ : ℝ
  /-- (C, tex 4140–4142) the truncations at the terminal points, as described at `Cp₀` -/
  hterm : ∀ ω ∈ Gs, Sat13Mix.AlphaPin lab Pc.D (DmL Pc.D lq hlq Bq) (I.G.sec ω)
    (Sat12Mix.mixAt lab Pc.D (DmL Pc.D lq hlq Bq) (I.G.sec ω)) 1 Cp₀
  /-- (C) the retained sources lie in a compact set ("Take a compact set of generic points with
their exceptional labels", tex 2321; 2926–2933). It gives the bounds of the transport to the
terminal point and the first matrix by continuation (`Sat13Mix.exists_initBd`,
`Sat15Mix.exists_initCont_cpt`). -/
  hGsc : ∃ Cs : Set (unitAreaLocus A), IsCompact Cs ∧ Gs ⊆ Cs
  /-- The grid data of Section 10.5 (tex 4406–4486) for the restrictions `Kr`, `Gs` and the
retention `Bad` of the stage, at every late start. the facts `Sat12Mix.GridGiven` of the skeleton
(chart norms, continuation, radius, composition of the matrices, coding of the outcomes) are
**handed over**; they are proved for a retained set over regular points of the section
(`Sat12Mix.gridGiven_mixSkel21`). Asked: the numbers `Sat15Mix.NearNum` of the two successor
estimates (C), the data `Sat14Mix.EnlRet0` of the retained set for the incidence estimate along the
enlarged planes `span(D, v̂ + z₀)`, `v̂ + z₀` the vector of the graph tests (tex 4408–4416; they
are proved, `Sat11Mix.EnlRet.enlIncP`), the numbers `Sat15Mix.PlaneNum` of the plane data for
`ℓ > 0` (it is proved from the equal cells, `Sat15Mix.planeDataR`) or `Sat14Mix.RowFr0` (`ℓ = 0`)
(tex 4418–4436), and the order of choices of the constants. Classification of the pieces: the grid
of the mixed stage. -/
  hgrid : ∀ jl : ℕ, jl₀ ≤ jl →
      ∀ H : Sat12Mix.GridGiven (mixSkel21 I (atl D Wf) ν hνM hνC lab hL S hS (Z.toV2 Bst)
          (fun _ _ _ => (mixDat D Wf Pc.D (DmL Pc.D lq hlq Bq) hd Qp.px (αS Pc lq) UseFr ρb cz
              ct).code)
          (fun _ _ _ => measurable_mixDat D Wf Pc hlq Bq hd Qp.measurable_px (measurable_αS Pc GD
              hlq) UseFr ρb cz ct)
          (fun _ _ _ _ => ()) (fun _ _ _ _ _ => Z.bin_eq Bst _ _) hd hE
          (mixObjP I (atl D Wf) ν hνM hνC lab S (Z.toV2 Bst) hd
              (mvU I (atl D Wf) D.lbl Pc.D (DmL Pc.D lq hlq Bq) hd)
              (ZqF D Wf Pc.D (DmL Pc.D lq hlq Bq) hd) (ofP D Wf Pc.D (DmL Pc.D lq hlq Bq) hd
                (naE hd (K.d - (p + 1 + 1 + (dq - 1))) (DmL Pc.D lq hlq Bq)))
                (ofC D Wf Pc.D (phS Pc lq hd))
            (fun j => ofC D Wf Pc.D (αS Pc lq j)) (SL D Wf Pc.D (DmL Pc.D lq hlq Bq) hd)) Tp
          (mixObjP_measurableSet_OK I (atl D Wf) ν hνM hνC lab S (Z.toV2 Bst) hd
              (mvU I (atl D Wf) D.lbl Pc.D (DmL Pc.D lq hlq Bq) hd)
              (ZqF D Wf Pc.D (DmL Pc.D lq hlq Bq) hd) (ofP D Wf Pc.D (DmL Pc.D lq hlq Bq) hd
                (naE hd (K.d - (p + 1 + 1 + (dq - 1))) (DmL Pc.D lq hlq Bq)))
                (ofC D Wf Pc.D (phS Pc lq hd)) (fun j => ofC D Wf Pc.D (αS Pc lq j)) (SL D Wf Pc.D
                (DmL Pc.D lq hlq Bq) hd)
                (measurable_mvU (atl D Wf) Pc hlq hd D.measurable_lbl)
                    (measurable_ZqF D Wf Pc hlq Bq hd)
                (measurable_ofP D Wf Pc hlq Bq hd (measurable_naE hd _ Pc hlq Bq)) (measurable_ofC D
                    Wf Pc (measurable_phS Pc
                    GD hlq hd))
                (fun j => measurable_ofC D Wf Pc (measurable_αS Pc GD hlq j)) (measurable_SL D Wf
                    Pc hlq Bq hd) Tp)
          (mGb7 I.G (atl D Wf) hd (K.KJ * Real.exp (-Cm)) lamB γ lamI εI Cret h jl) jl hKr hGs
            hBadm
              (Qp.M (hνM := hνM) (hνC := hνC) HS hdw (Z.toV2 Bst))
              (okMixP I (atl D Wf) ν hνM hνC lab S (Z.toV2 Bst) hd
              (mvU I (atl D Wf) D.lbl Pc.D (DmL Pc.D lq hlq Bq) hd)
              (ZqF D Wf Pc.D (DmL Pc.D lq hlq Bq) hd) (ofP D Wf Pc.D (DmL Pc.D lq hlq Bq) hd
                (naE hd (K.d - (p + 1 + 1 + (dq - 1))) (DmL Pc.D lq hlq Bq)))
                (ofC D Wf Pc.D (phS Pc lq hd)) (fun j => ofC D Wf Pc.D (αS Pc lq j)) (SL D Wf Pc.D
                (DmL Pc.D lq hlq Bq) hd) Tp
              fun i => (Qp.PB (hνM := hνM) (hνC := hνC) HS (Z.toV2 Bst) Is7 hL hS hdw i).gl)
            (hokMixP I (atl D Wf) ν hνM hνC lab S (Z.toV2 Bst) hd
              (mvU I (atl D Wf) D.lbl Pc.D (DmL Pc.D lq hlq Bq) hd)
              (ZqF D Wf Pc.D (DmL Pc.D lq hlq Bq) hd) (ofP D Wf Pc.D (DmL Pc.D lq hlq Bq) hd
                (naE hd (K.d - (p + 1 + 1 + (dq - 1))) (DmL Pc.D lq hlq Bq)))
                (ofC D Wf Pc.D (phS Pc lq hd)) (fun j => ofC D Wf Pc.D (αS Pc lq j)) (SL D Wf Pc.D
                (DmL Pc.D lq hlq Bq) hd)
                (measurable_mvU (atl D Wf) Pc hlq hd D.measurable_lbl)
                    (measurable_ZqF D Wf Pc hlq Bq hd)
                (measurable_ofP D Wf Pc hlq Bq hd (measurable_naE hd _ Pc hlq Bq)) (measurable_ofC D
                    Wf Pc (measurable_phS Pc
                    GD hlq hd))
                (fun j => measurable_ofC D Wf Pc (measurable_αS Pc GD hlq j)) (measurable_SL D Wf
                    Pc hlq Bq hd)
              Tp fun i => (Qp.PB (hνM := hνM) (hνC := hνC) HS (Z.toV2 Bst) Is7 hL hS hdw i).hgl)),
      Nonempty (EnlRet0 D Pc.D (DmL Pc.D lq hlq Bq)
            (Sat10Inc.measurable_eMix GD hL.meas Pc (DmL Pc.D lq hlq Bq) hlq) (retOf H)
            Cret K.dc.Cinc) ∧
          (¬ UseFr → RowFr0 ((codeOf_skel rfl).objs H hρb.1 h)
            (fun a => rowCast I.G hd (labRow I.G (atl D Wf) a)))
  /-- (C) the number of meshes in the two successor estimates -/
  Rn : ℝ
  /-- (C) a number -/
  hRn : 0 ≤ Rn
  /-- (C) **the numbers of the two successor estimates** at the first late visit
  (`Sat16Mix.NearNum0`) -/
  hnear : NearNum0 K h (matN (omK (K := K.dc) I.G hd)) (lowC I Lo Cl) δα jl₀
    (splC I (lowC I Lo Cl)) (pinC I (lowC I Lo Cl)) Tp cz ct Rn (decide (dq - 1 ≠ 0))
  /-- (C) **the numbers of the plane data for `ℓ > 0`** at the first late visit
  (`Sat16Mix.PlaneNum0`) -/
  hplane : UseFr → PlaneNum0 K h (lowC I Lo Cl) δα (1 + lowK I (lowC I Lo Cl)) jl₀ ρb cz ct Cm
  /-- (C, order of choices) the constant of the cells -/
  hCcell : (((Qp.Kp + 1) * Qp.N₀ : ℕ) : ℝ) * ((2 * (Rn + 1) + 2) ^ (K.d * K.d) *
    (2 * (Rn + 1) + 2) ^ Sat13Mix.dimT (decide (dq - 1 ≠ 0)) K.d) ≤ K.Ccell
  /-- (C, order of choices) the exponent of the counts -/
  hBn : 4 * ((K.d * K.d + Sat13Mix.dimT (decide (dq - 1 ≠ 0)) K.d : ℕ) : ℝ) + 2 * K.d ≤ K.B
  /-- (C, order of choices) the constant of the gaps -/
  hCgap : (((Qp.Kp + 1) * Qp.N₀ : ℕ) : ℝ) * (4 * ⌈Real.log K.Cα⌉₊ + 4) *
    (2 * (2 + 8 * K.d * K.C ^ 2 * Real.exp (Real.log K.Cα + 1)) + 2) ^ (K.d * K.d +
        Sat13Mix.dimT (decide (dq - 1 ≠ 0)) K.d) *
    (2 ^ K.d * (2 * (K.C₀ + K.C * K.a₀) / K.a₀) ^ K.d * (K.C + 1) ^ K.d) ≤ K.Cgap

/-- **The steps of Sections 10.3, 10.4 at the rows of the patches of a stage** (tex 4189–4404), the
one thing that Proposition 10.3 asks beyond the choices `StageMixPre`.

**The data of Lemma 10.2 for each patch, with the list of Lemma 7.6** (tex 4333–4404). First the
data of the list model on the stratum (`StratumInputs.RelModelData`: compact set of labels,
parameters `(q, z)`, `z ∈ Q(η)`, coordinates of `Q` of number `dim Q = dq`, limit relation; tex
2320–2351, 4339–4343); the stabilizer and the plane `S(η)` of the model are those of the stratum.
Then, at every late start, `Sat8Mix.MixFcChoiceR`: at arbitrarily small error levels an exceptional
set of earlier points of small averaged mass, off which almost every row of the experiment has the
data of Sections 10.3, 10.4, each row with its own matrix and normal `q_j` (tex 4271–4273,
4287–4289). the matrix and the normal are those of the source of the row (`Sat10Mix.mixSpec`), and
the length test of tex 4394–4404 is not asked: the stage names the compact data `Ch` of the test,
receives its constants `Λ` (they exist, `Sat10Mix.exists_lenConst`; "The order is to fix the
compact bounds, take `u` large", tex 4402), and gives the length data `Sat10Mix.LenRows` of the
rows. the growth bounds of the rows (Lemma 5.5, Prop. 5.3, Cor. 5.9 at the visits; tex 4236–4256)
are not asked: the stage names the terminal truncations `Ct` and says that both end lifts and the
terminal point of the retained sources are in the compact restrictions (C, `Sat15Mix.LiftBd`), and
that the bound `Cq` of the factor `Ω(p̂, q_j)` is large against the bounds of the restriction (C;
tex 4210–4213), receives the growth constants `Gc` (they exist, `Sat15Mix.exists_growC`), and the
exceptional sets `growE` of vanishing mass are paid by the consumer
(`Sat15Mix.growRow, growE_mass`); the same for "the source is a good row" of the length test (tex
4394–4404), whose exceptional set has mass `O(e^{-cu})` (`Sat15Mix.lenE_mass`). the rows of the
comparison, their sources and the covering are constructed (`Sat16Mix.MixFcChoiceQ`); `q_j` with
its bound and the flag plane of a row are theorems (`StageMixPre.flagRow`). every number of
`MixFcChoiceQ` is chosen by a theorem (`Sat17Mix.mixFcChoiceQ_of_steps`); asked are the compact
bounds `A` and the steps of the paper at the rows, at arbitrarily small error levels
(`Sat17Mix.StepAt`) -/
def StageMixPre.Steps {I : StratumInputs 𝔐 μ} {Fm : I.RelModelIn} {GD : GeomData I}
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
      Bq hBq UseFr εb εI Cret lamB Cm Is7 hdw Gd HS Gr) : Prop :=
  ∀ i : Fin (T.Qp.M (hνM := hνM) (hνC := hνC) HS hdw (T.Z.toV2 T.Bst)).Kp,
    ∃ GM : Sat10Rel.RowPar Fm ((ℤ × (T.Qp.M (hνM := hνM) (hνC := hνC) HS hdw (T.Z.toV2 T.Bst)).𝒜p) ×
        (stageCR (atl D Wf) ν hνM hνC lab S (T.Z.toV2 T.Bst)).𝒜) p
        dq,
    ∃ (Ch : LenNum I) (Ct : TermNum), (∀ j, T.jl₀ ≤ j → ∀ ω,
      (stageCR (atl D Wf) ν hνM hνC lab S (T.Z.toV2 T.Bst)).ι j ω ∈ PlaqueAtlasT.hitReg (atl D Wf) j
          →
      (stageCR (atl D Wf) ν hνM hνC lab S (T.Z.toV2 T.Bst)).ι j ω ∈
        (stageCR (atl D Wf) ν hνM hνC lab S (T.Z.toV2 T.Bst)).Rt →
      (stageCR (atl D Wf) ν hνM hνC lab S (T.Z.toV2 T.Bst)).ι j ω ∉ T.Bad →
      LiftBd I FI Fl hl T.hd lab Pc.D (DmL Pc.D lq hlq Bq) Ch.Lc Ct j ω) ∧
    (pinC I (lowC I T.Lo T.Cl) * lowC I T.Lo T.Cl ≤ Ch.Cq ∧ pairB I * pinC I (lowC I T.Lo T.Cl) *
      (absB I * lowC I T.Lo T.Cl * T.Z.Cq) ≤ Ch.Cq) ∧
    ∀ (Λ : LenConst I FI Fl hl T.hd ν (Ch.chart l)) (Gc : GrowC I FI Fl hl ν),
    ∃ A : StNums, ∀ jl : ℕ, T.jl₀ ≤ jl → ∀ (u : ℕ) (e₀ m : ℝ), A.u₀ ≤ u → 0 < u → 0 < e₀ → 0 < m →
      ∃ᶠ ee in (Gr.model GM).model.model.toRelDisp76.l, Nonempty (StepAt
      (mixObjP I (atl D Wf) ν hνM hνC lab S (T.Z.toV2 T.Bst) T.hd
              (mvU I (atl D Wf) D.lbl Pc.D (DmL Pc.D lq hlq Bq) T.hd)
              (ZqF D Wf Pc.D (DmL Pc.D lq hlq Bq) T.hd) (ofP D Wf Pc.D (DmL Pc.D lq hlq Bq) T.hd
                (naE T.hd (K.d - (p + 1 + 1 + (dq - 1))) (DmL Pc.D lq hlq Bq)))
                (ofC D Wf Pc.D (phS Pc lq T.hd)) (fun j => ofC D Wf Pc.D (αS Pc lq j)) (SL D Wf Pc.D
                (DmL Pc.D lq hlq Bq) T.hd))
      (mixGeo I (atl D Wf) ν hνM hνC lab S (T.Z.toV2 T.Bst) T.hd
              (mvU I (atl D Wf) D.lbl Pc.D (DmL Pc.D lq hlq Bq) T.hd)
              (ZqF D Wf Pc.D (DmL Pc.D lq hlq Bq) T.hd) (ofP D Wf Pc.D (DmL Pc.D lq hlq Bq) T.hd
                (naE T.hd (K.d - (p + 1 + 1 + (dq - 1))) (DmL Pc.D lq hlq Bq)))
                (ofC D Wf Pc.D (phS Pc lq T.hd)) (fun j => ofC D Wf Pc.D (αS Pc lq j)) (zL D Wf Pc.D
                (DmL Pc.D lq hlq Bq) T.hd))
      (rowSet D Wf Pc.D (DmL Pc.D lq hlq Bq) T.hd)
      T.Tp p (max T.Z.j₀ jl) (mixSpec I FI Fl hl T.hd Λ lab Pc.D
        (DmL Pc.D lq hlq Bq) p u)
        (pinC I (lowC I T.Lo T.Cl) * lowC I T.Lo T.Cl * (absB I * lowC I T.Lo T.Cl * T.Z.Cq))
        (ehK (lowC I T.Lo T.Cl))
        (fun j G _ x₀ w A₀ src a κ₀ δ ζ' => Nonempty (LenRows0 Λ u j G x₀ w A₀ src a κ₀ δ ζ'))
        (patchHs ((T.Qp.M (hνM := hνM) (hνC := hνC) HS hdw (T.Z.toV2 T.Bst)).ιp i) ((T.Qp.M (hνM :=
            hνM)
            (hνC := hνC) HS hdw (T.Z.toV2 T.Bst)).Hcp i))
      Gd ((T.Qp.M (hνM := hνM) (hνC := hνC) HS hdw (T.Z.toV2 T.Bst)).v i)
      (T.Qp.cubeP i) (fun j a t => zrP T.Qp.R j (a, t))
      (T.Qp.PB (hνM := hνM) (hνC := hνC) HS (T.Z.toV2 T.Bst) Is7 hL hS hdw i).gl
      (fun _ => T.Qp.X₀p) (fun _ => T.Qp.Wrp) (fun _ => T.Qp.X₀p) (fun _ => T.Qp.Wrp)
      (stageCR (atl D Wf) ν hνM hνC lab S (T.Z.toV2 T.Bst)).ι ((T.Qp.M (hνM := hνM) (hνC := hνC) HS
          hdw
          (T.Z.toV2 T.Bst)).Φp i) (prSet T.Qp i) T.Bad
      (stageCR (atl D Wf) ν hνM hνC lab S (T.Z.toV2 T.Bst)).Rt
      (fun l => (mixDat D Wf Pc.D (DmL Pc.D lq hlq Bq) T.hd T.Qp.px (αS Pc lq) UseFr T.ρb T.cz
          T.ct).lcode
          l.2 = (mixDat D Wf Pc.D (DmL Pc.D lq hlq Bq) T.hd T.Qp.px (αS Pc lq) UseFr T.ρb T.cz
              T.ct).lcode
          ((T.Qp.PB (hνM := hνM) (hνC := hνC) HS (T.Z.toV2 T.Bst) Is7 hL hS hdw i).gl l.1.2))
      (rowE (atl D Wf) Λ Gc u)
      (Gr.model GM).model.model.toRelDisp76 A u e₀ (ENNReal.ofReal m) ee)

/-- **The builder of a mixed stage**: the choices and the steps -/
structure StageMixV25L (I : StratumInputs 𝔐 μ) (Fm : I.RelModelIn) (GD : GeomData I)
    (FI : FlatInputs I.G)
    (Fl : ∀ k, k ≤ I.G.V.N - 2 → Cover.FlatBundle FI 0 → Cover.FlatBundle.bSub FI k) {l : ℕ}
    (hl : l + 2 ≤ I.G.V.N - 2)
    {lab : unitAreaLocus A → Measure (unitAreaLocus A)}
    {Wst : Measure (unitAreaLocus A) → I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)} {p : ℕ}
    (D : GeomAtlas.AtlasData I.G lab Wst p)
    (Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ))
    (ν : Measure (unitAreaLocus A)) [IsFiniteMeasure ν] (hνM : ν (μ.support)ᶜ = 0)
    (hνC : ∀ᵐ x ∂ν, ∀ q : I.G.Mt, I.G.pr q = x → I.G.comp q ∈ I.G.completeC)
    (hL : LabelData ν lab)
    (S : Set (Measure (unitAreaLocus A))) (hS : MeasurableSet S) [Fact (ν (lab ⁻¹' S) ≠ 0)]
    (E : Set (unitAreaLocus A)) (K : MixedConstants) (Irt lamI lamJ γ bud : ℝ) (h : ℕ)
    {dw dq : ℕ} (Pc : CaseParam.PCoord I (Lbl I) dw dq)
    (lq : Lbl I → I.G.Cmp × (Fin I.G.V.dV → ℝ) → Fin dq → ℝ)
    (hlq : Measurable fun x : Lbl I × (I.G.Cmp × (Fin I.G.V.dV → ℝ)) => lq x.1 x.2)
    (Bq : Lbl I → Matrix (Fin dq) (Fin (dq - 1)) ℝ) (hBq : Measurable Bq) (UseFr : Prop)
    (εb : ℝ≥0∞) (εI Cret lamB Cm : ℝ) (Is7 : Sec7Inputs I.G) (hdw : p = dw + 1)
    (Gd : Set (unitAreaLocus A))
    (HS : StageSrc D GD hL.meas Pc lq hlq Bq (¬ UseFr) ν S Gd) {εg : ℝ≥0∞}
    (Gr : Sat10Rel.StageGraph Fm ν lab S εg)
    extends StageMixPre I Fm GD FI Fl hl D Wf ν hνM hνC hL S hS E K Irt lamI lamJ γ bud h Pc lq hlq
      Bq hBq UseFr εb εI Cret lamB Cm Is7 hdw Gd HS Gr where
  /-- The steps at the rows of the patches -/
  FcP : toStageMixPre.Steps

end BuilderV25L

section DerivedV25L

/-- a positive retention: the earlier point is in the restriction and in the set of the charts -/
theorem mem_uOf_pos {Z' : Type} [MeasurableSpace Z'] {ρ : Measure Z'} [IsFiniteMeasure ρ]
    {W : ℕ → Z' → ℝ} {Bst : ℝ} (D : ChartsR ρ W Bst) {K : Set (D.𝒜 × D.Xs)} {Gr : Set Z'}
    {N j : ℕ} {ω : Z'} (h : 0 < D.uOf K Gr N j ω) : D.ι j ω ∈ K ∧ D.ι j ω ∈ D.Rt := by
  classical
  by_contra hω
  simp only [ChartsR.uOf, indicator] at h
  split_ifs at h with h1
  · exact hω ⟨h1.1.1.1, h1.1.1.2⟩
  · exact lt_irrefl _ h

/-- the flat transport of a source from the visit `j` to the time zero exists (tex 3719–3720) -/
theorem exists_flatT {I : StratumInputs 𝔐 μ} {K : DiscreteConstants} (hd : K.d = I.G.V.dV) (j : ℕ)
    (ω : unitAreaLocus A) : ∃ T : En K.d ≃L[ℝ] En K.d,
      ∀ v, T (toEn I.G hd v) = toEn I.G hd (I.G.ρ (γint I.G j 0 ω) v) :=
  ⟨(((toEn I.G hd).symm.trans (I.G.ρ (γint I.G j 0 ω))).trans
    (toEn I.G hd)).toContinuousLinearEquiv,
    fun v => by
      show toEn I.G hd (I.G.ρ (γint I.G j 0 ω) ((toEn I.G hd).symm (toEn I.G hd v))) = _
      rw [LinearEquiv.symm_apply_apply]⟩

/-- the absolute part of `Ê_ℓ` lies in `B = span(π x, π y)^⊥`: it is orthogonal to both rows of the
source (tex 4096) -/
theorem perp_rows {I : StratumInputs 𝔐 μ} {FI : FlatInputs I.G}
    {Fl : ∀ k, k ≤ I.G.V.N - 2 → Cover.FlatBundle FI 0 → Cover.FlatBundle.bSub FI k} {l : ℕ}
    {hl : l + 1 + 1 ≤ I.G.V.N - 2} {K : DiscreteConstants} {hd : K.d = I.G.V.dV} {j : ℕ}
    {ω : unitAreaLocus A} {Eh : Submodule ℝ (En K.d)} (H : IsEh I FI Fl hl hd j ω Eh)
    (e : Fin I.G.V.dV → ℝ) (he : toEn I.G hd e ∈ Eh) :
    I.G.V.Ωf e (rows I.G j ω).1 = 0 ∧ I.G.V.Ωf e (rows I.G j ω).2 = 0 := by
  obtain ⟨Q, hQ, hr⟩ := H.1
  obtain ⟨v, hv⟩ : absL I.G hd (toEn I.G hd e) ∈ LinearMap.range Q.1.mulVecLin := hr ▸ ⟨_, he, rfl⟩
  have hv' : Q.1 *ᵥ v = I.G.V.absP e := by
    refine hv.trans ?_
    show I.G.V.absP ((toEn I.G hd).symm (toEn I.G hd e)) = _
    rw [LinearEquiv.symm_apply_apply]
  have hB : I.G.planeInB (earlierLift I j ω, Q) := (Cover.FlatBundle.mem_bSub_mk FI _ _).1 (by
    rw [hQ]; exact (SL2.aSL (-(j : ℝ)) • Fl (I.G.V.N - 2 - (l + 1 + 1)) (Nat.sub_le _ _)
      (Cover.FlatBundle.τB FI ω)).2)
  obtain ⟨h1, h2⟩ := hB v
  rw [hv'] at h1 h2
  exact ⟨by rw [I.Ωf_anti, VModel.Ωf_apply]; exact neg_eq_zero.2 h1,
    by rw [I.Ωf_anti, VModel.Ωf_apply]; exact neg_eq_zero.2 h2⟩

variable {I : StratumInputs 𝔐 μ} {Fm : I.RelModelIn} {GD : GeomData I} {FI : FlatInputs I.G}
  {Fl : ∀ k, k ≤ I.G.V.N - 2 → Cover.FlatBundle FI 0 → Cover.FlatBundle.bSub FI k} {l : ℕ}
  {hl : l + 2 ≤ I.G.V.N - 2}
  {lab : unitAreaLocus A → Measure (unitAreaLocus A)}
  {Wst : Measure (unitAreaLocus A) → I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)} {p : ℕ}
  {D : GeomAtlas.AtlasData I.G lab Wst p}
  {Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)} {ν : Measure (unitAreaLocus A)}
      [IsFiniteMeasure ν]
  {hνM : ν (μ.support)ᶜ = 0}
  {hνC : ∀ᵐ x ∂ν, ∀ q : I.G.Mt, I.G.pr q = x → I.G.comp q ∈ I.G.completeC}
  {hL : LabelData ν lab}
  {S : Set (Measure (unitAreaLocus A))} {hS : MeasurableSet S} [Fact (ν (lab ⁻¹' S) ≠ 0)]
  {E : Set (unitAreaLocus A)} {K : MixedConstants} {Irt lamI lamJ γ bud : ℝ} {h : ℕ}
  {dw dq : ℕ} {Pc : CaseParam.PCoord I (Lbl I) dw dq}
  {lq : Lbl I → I.G.Cmp × (Fin I.G.V.dV → ℝ) → Fin dq → ℝ}
  {hlq : Measurable fun x : Lbl I × (I.G.Cmp × (Fin I.G.V.dV → ℝ)) => lq x.1 x.2}
  {Bq : Lbl I → Matrix (Fin dq) (Fin (dq - 1)) ℝ} {hBq : Measurable Bq} {UseFr : Prop}
  {εb : ℝ≥0∞} {εI Cret lamB Cm : ℝ}
  {Is7 : Sec7Inputs I.G} {hdw : p = dw + 1} {Gd : Set (unitAreaLocus A)}
  {HS : StageSrc D GD hL.meas Pc lq hlq Bq (¬ UseFr) ν S Gd} {εg : ℝ≥0∞}
  {Gr : Sat10Rel.StageGraph Fm ν lab S εg}

/-! ### The patches (constructed from `Qp`) -/

/-- the coarse index of the messages -/
noncomputable abbrev StageMixPre.px
    (T : StageMixPre I Fm GD FI Fl hl D Wf ν hνM hνC hL S hS E K Irt lamI lamJ γ bud h Pc lq hlq
      Bq hBq UseFr εb εI Cret lamB Cm Is7 hdw Gd HS Gr) :=
  T.Qp.px

/-- it is measurable -/
theorem StageMixPre.hpx
    (T : StageMixPre I Fm GD FI Fl hl D Wf ν hνM hνC hL S hS E K Irt lamI lamJ γ bud h Pc lq hlq
      Bq hBq UseFr εb εI Cret lamB Cm Is7 hdw Gd HS Gr) : Measurable T.px :=
  T.Qp.measurable_px

/-- the number of coarse indices -/
abbrev StageMixPre.Npx
    (T : StageMixPre I Fm GD FI Fl hl D Wf ν hνM hνC hL S hS E K Irt lamI lamJ γ bud h Pc lq hlq
      Bq hBq UseFr εb εI Cret lamB Cm Is7 hdw Gd HS Gr) : ℕ :=
  (T.Qp.Kp + 1) * T.Qp.N₀

/-- finitely many coarse patches (tex 4168) -/
theorem StageMixPre.hNpx
    (T : StageMixPre I Fm GD FI Fl hl D Wf ν hνM hνC hL S hS E K Irt lamI lamJ γ bud h Pc lq hlq
      Bq hBq UseFr εb εI Cret lamB Cm Is7 hdw Gd HS Gr) : ∀ y, T.px y < T.Npx :=
  T.Qp.px_lt

/-- the patch layer (`Sat15Mix.MixPatchIn.M`) -/
noncomputable abbrev StageMixPre.M
    (T : StageMixPre I Fm GD FI Fl hl D Wf ν hνM hνC hL S hS E K Irt lamI lamJ γ bud h Pc lq hlq
      Bq hBq UseFr εb εI Cret lamB Cm Is7 hdw Gd HS Gr) :=
  T.Qp.M (hνM := hνM) (hνC := hνC) HS hdw (T.Z.toV2 T.Bst)

/-- the transport back to the source -/
noncomputable abbrev StageMixPre.θp
    (T : StageMixPre I Fm GD FI Fl hl D Wf ν hνM hνC hL S hS E K Irt lamI lamJ γ bud h Pc lq hlq
      Bq hBq UseFr εb εI Cret lamB Cm Is7 hdw Gd HS Gr) (_ : Fin T.M.Kp) (j : ℕ) :
    T.M.𝒜p × (Fin (p + 1) → ℝ) → unitAreaLocus A :=
  zrP T.Qp.R j

/-- it is measurable -/
theorem StageMixPre.hθpm
    (T : StageMixPre I Fm GD FI Fl hl D Wf ν hνM hνC hL S hS E K Irt lamI lamJ γ bud h Pc lq hlq
      Bq hBq UseFr εb εI Cret lamB Cm Is7 hdw Gd HS Gr) (i : Fin T.M.Kp) (j : ℕ) :
    Measurable (T.θp i j) :=
  measurable_zrP T.Qp.R j

/-- it inverts the reading at the hits (tex 2905–2906) -/
theorem StageMixPre.hθp
    (T : StageMixPre I Fm GD FI Fl hl D Wf ν hνM hνC hL S hS E K Irt lamI lamJ γ bud h Pc lq hlq
      Bq hBq UseFr εb εI Cret lamB Cm Is7 hdw Gd HS Gr) (i : Fin T.M.Kp) (j : ℕ) :
    ∀ ω ∈ T.M.ιp i j ⁻¹' T.M.Hcp i j, T.θp i j (T.M.ιp i j ω) = ω :=
  fun _ h => zrP_rdP T.Qp.R (T.Qp.mem_A.1 h).1

/-- the inputs of Lemma 8.5 for each patch -/
noncomputable abbrev StageMixPre.PB
    (T : StageMixPre I Fm GD FI Fl hl D Wf ν hνM hνC hL S hS E K Irt lamI lamJ γ bud h Pc lq hlq
      Bq hBq UseFr εb εI Cret lamB Cm Is7 hdw Gd HS Gr) (i : Fin T.M.Kp) :=
  T.Qp.PB (hνM := hνM) (hνC := hνC) HS (T.Z.toV2 T.Bst) Is7 hL hS hdw i

/-- the section cube of each patch on the enlarged sections -/
noncomputable abbrev StageMixPre.cubeP
    (T : StageMixPre I Fm GD FI Fl hl D Wf ν hνM hνC hL S hS E K Irt lamI lamJ γ bud h Pc lq hlq
      Bq hBq UseFr εb εI Cret lamB Cm Is7 hdw Gd HS Gr) : Fin T.M.Kp → ℕ → unitAreaLocus A →
    Fin (p + 1) → ℝ :=
  T.Qp.cubeP

/-- it is measurable -/
theorem StageMixPre.hcubeP
    (T : StageMixPre I Fm GD FI Fl hl D Wf ν hνM hνC hL S hS E K Irt lamI lamJ γ bud h Pc lq hlq
      Bq hBq UseFr εb εI Cret lamB Cm Is7 hdw Gd HS Gr) (i : Fin T.M.Kp) (j : ℕ) :
    Measurable (T.cubeP i j) :=
  T.Qp.measurable_cubeP i j

/-- given the label at a hit, the cube coordinate is uniform (tex 2937–2945, 4291) -/
theorem StageMixPre.hflatU
    (T : StageMixPre I Fm GD FI Fl hl D Wf ν hνM hνC hL S hS E K Irt lamI lamJ γ bud h Pc lq hlq
      Bq hBq UseFr εb εI Cret lamB Cm Is7 hdw Gd HS Gr) (i : Fin T.M.Kp) (j : ℕ) :
    GeomAtlas.FlatLaw ((stageMeas ν lab S).restrict (patchHs (T.M.ιp i) (T.M.Hcp i) j))
      (fun ω => (T.M.ιp i j ω).1) (T.cubeP i j) :=
  T.Qp.hflatU HS Is7 hL hS i j

/-- the origin of the cube of a patch label -/
noncomputable abbrev StageMixPre.X₀p
    (T : StageMixPre I Fm GD FI Fl hl D Wf ν hνM hνC hL S hS E K Irt lamI lamJ γ bud h Pc lq hlq
      Bq hBq UseFr εb εI Cret lamB Cm Is7 hdw Gd HS Gr) (_ : Fin T.M.Kp) (_ : ℕ) : T.M.𝒜p → En K.d
          :=
  T.Qp.X₀p

/-- the directions of the cube of a patch label -/
noncomputable abbrev StageMixPre.Wrp
    (T : StageMixPre I Fm GD FI Fl hl D Wf ν hνM hνC hL S hS E K Irt lamI lamJ γ bud h Pc lq hlq
      Bq hBq UseFr εb εI Cret lamB Cm Is7 hdw Gd HS Gr) (_ : Fin T.M.Kp) (_ : ℕ) :
    T.M.𝒜p → Fin (p + 1) → En K.d :=
  T.Qp.Wrp

/-- the cube coordinate is a coordinate of the actual first row (tex 2939–2945, 4279) -/
theorem StageMixPre.hrowC
    (T : StageMixPre I Fm GD FI Fl hl D Wf ν hνM hνC hL S hS E K Irt lamI lamJ γ bud h Pc lq hlq
      Bq hBq UseFr εb εI Cret lamB Cm Is7 hdw Gd HS Gr) (i : Fin T.M.Kp) (j : ℕ) (ω : unitAreaLocus
          A)
    (h : ω ∈ patchHs (T.M.ιp i) (T.M.Hcp i) j) :
    cubeRow (T.X₀p i j (T.M.ιp i j ω).1) (T.Wrp i j (T.M.ιp i j ω).1) (T.cubeP i j ω) =
      WithLp.toLp 2 (rowCast I.G T.hd (rows I.G j ω).1) :=
  T.Qp.hrowC h

/-- the cube coordinates of a hit are in the unit cube (tex 2939–2945) -/
theorem StageMixPre.cubeP_mem
    (T : StageMixPre I Fm GD FI Fl hl D Wf ν hνM hνC hL S hS E K Irt lamI lamJ γ bud h Pc lq hlq
      Bq hBq UseFr εb εI Cret lamB Cm Is7 hdw Gd HS Gr) (i : Fin T.M.Kp) (j : ℕ) (ω : unitAreaLocus
          A)
    (h : ω ∈ patchHs (T.M.ιp i) (T.M.Hcp i) j) :
    T.cubeP i j ω ∈ Icc (0 : Fin (p + 1) → ℝ) 1 := by
  have h1 := (T.Qp.mem_A.1 h).1
  have h2 : T.cubeP i j ω = (T.Qp.R.r (I.G.sec (SL2.aSL (-(j : ℝ)) • ω))).2 := by
    show (T.Qp.R.rdS (T.Qp.Ap i) j ω).2 = _
    rw [T.Qp.R.rdS_of_hit h1]
  rw [h2]
  have h3 := T.Qp.R.hIb _ h1.2.1
  exact ⟨fun k => (h3 k (mem_univ _)).1, fun k => (h3 k (mem_univ _)).2.le⟩

/-- the cube of a patch lies in the enlarged plane of the paper (tex 4111–4132) -/
theorem StageMixPre.hspan
    (T : StageMixPre I Fm GD FI Fl hl D Wf ν hνM hνC hL S hS E K Irt lamI lamJ γ bud h Pc lq hlq
      Bq hBq UseFr εb εI Cret lamB Cm Is7 hdw Gd HS Gr) (i : Fin T.M.Kp) (j : ℕ) (ω : unitAreaLocus
          A)
    (h : ω ∈ patchHs (T.M.ιp i) (T.M.Hcp i) j) :
    CubeAt D Wf Pc.D (DmL Pc.D lq hlq Bq) T.hd ((T.PB i).gl (T.M.ιp i j ω).1)
      (T.X₀p i j (T.M.ιp i j ω).1) (T.Wrp i j (T.M.ιp i j ω).1) :=
  T.Qp.hspan HS hdw h

/-- the global label read in a patch lies on the enlarged section of the source (tex 4281–4288) -/
theorem StageMixPre.hglS
    (T : StageMixPre I Fm GD FI Fl hl D Wf ν hνM hνC hL S hS E K Irt lamI lamJ γ bud h Pc lq hlq
      Bq hBq UseFr εb εI Cret lamB Cm Is7 hdw Gd HS Gr) (i : Fin T.M.Kp) (j : ℕ) (ω : unitAreaLocus
          A)
    (h : ω ∈ patchHs (T.M.ιp i) (T.M.Hcp i) j) :
    SameEnl D Wf Pc.D (DmL Pc.D lq hlq Bq) ((T.PB i).gl (T.M.ιp i j ω).1)
      ((stageCR (atl D Wf) ν hνM hνC lab S (T.Z.toV2 T.Bst)).ι j ω).1 :=
  T.Qp.hglS HS hdw h

/-- the share of the mass hit by no patch -/
abbrev StageMixPre.εunc
    (T : StageMixPre I Fm GD FI Fl hl D Wf ν hνM hνC hL S hS E K Irt lamI lamJ γ bud h Pc lq hlq
      Bq hBq UseFr εb εI Cret lamB Cm Is7 hdw Gd HS Gr) : ℝ≥0∞ :=
  T.Qp.εunc

/-- the mass hit by no patch, on average over the visits (tex 2926–2933, 2954–2955) -/
theorem StageMixPre.hunc
    (T : StageMixPre I Fm GD FI Fl hl D Wf ν hνM hνC hL S hS E K Irt lamI lamJ γ bud h Pc lq hlq
      Bq hBq UseFr εb εI Cret lamB Cm Is7 hdw Gd HS Gr) : ∀ᶠ N : ℕ in atTop,
    ∑ j ∈ Finset.Icc 1 N, stageMeas ν lab S (⋃ i, patchHs (T.M.ιp i) (T.M.Hcp i) j)ᶜ ≤ N * T.εunc :=
  T.Qp.hunc HS hS hνM hνC

/-- "Resample from the unweighted outer labels in these cells" (tex 4184–4188) -/
theorem StageMixPre.hfib
    (T : StageMixPre I Fm GD FI Fl hl D Wf ν hνM hνC hL S hS E K Irt lamI lamJ γ bud h Pc lq hlq
      Bq hBq UseFr εb εI Cret lamB Cm Is7 hdw Gd HS Gr) (i : Fin T.M.Kp) (N j : ℕ) (ω :
          unitAreaLocus
          A)
    (h : ω ∈ patchHs (T.M.ιp i) (T.M.Hcp i) j) :
    ∀ᵐ a ∂(T.M.κp i N j (T.M.v i N j ω)), T.Qp.Cd.lcode a =
      T.Qp.Cd.lcode ((stageCR (atl D Wf) ν hνM hνC lab S (T.Z.toV2 T.Bst)).ι j ω).1 :=
  T.Qp.hfib HS (T.Z.toV2 T.Bst) hdw i N j h

/-- the dimension of the absolute complement `𝒩_a` -/
abbrev StageMixPre.na
    (_ : StageMixPre I Fm GD FI Fl hl D Wf ν hνM hνC hL S hS E K Irt lamI lamJ γ bud h Pc lq hlq
      Bq hBq UseFr εb εI Cret lamB Cm Is7 hdw Gd HS Gr) : ℕ :=
  K.d - (p + 1 + 1 + (dq - 1))

/-- the absolute complement `𝒩_a` (constructed: `Sat16Mix.naE`, tex 4158–4167) -/
noncomputable abbrev StageMixPre.NfE
    (T : StageMixPre I Fm GD FI Fl hl D Wf ν hνM hνC hL S hS E K Irt lamI lamJ γ bud h Pc lq hlq
      Bq hBq UseFr εb εI Cret lamB Cm Is7 hdw Gd HS Gr) :=
  naE T.hd T.na (DmL Pc.D lq hlq Bq)

/-- it is measurable -/
theorem StageMixPre.hNfE
    (T : StageMixPre I Fm GD FI Fl hl D Wf ν hνM hνC hL S hS E K Irt lamI lamJ γ bud h Pc lq hlq
      Bq hBq UseFr εb εI Cret lamB Cm Is7 hdw Gd HS Gr) : Measurable T.NfE :=
  measurable_naE T.hd _ Pc hlq Bq

/-- the bound of the restriction of the earlier points -/
noncomputable abbrev StageMixPre.C₁
    (T : StageMixPre I Fm GD FI Fl hl D Wf ν hνM hνC hL S hS E K Irt lamI lamJ γ bud h Pc lq hlq
      Bq hBq UseFr εb εI Cret lamB Cm Is7 hdw Gd HS Gr) : ℝ := lowC I T.Lo T.Cl

/-- the constant of the flat splitting -/
noncomputable abbrev StageMixPre.Csp
    (T : StageMixPre I Fm GD FI Fl hl D Wf ν hνM hνC hL S hS E K Irt lamI lamJ γ bud h Pc lq hlq
      Bq hBq UseFr εb εI Cret lamB Cm Is7 hdw Gd HS Gr) : ℝ := splC I T.C₁

theorem StageMixPre.hCsp
    (T : StageMixPre I Fm GD FI Fl hl D Wf ν hνM hνC hL S hS E K Irt lamI lamJ γ bud h Pc lq hlq
      Bq hBq UseFr εb εI Cret lamB Cm Is7 hdw Gd HS Gr) : 1 ≤ T.Csp := one_le_splC _

/-- the constant of the bounds of `p̂` -/
noncomputable abbrev StageMixPre.Cph
    (T : StageMixPre I Fm GD FI Fl hl D Wf ν hνM hνC hL S hS E K Irt lamI lamJ γ bud h Pc lq hlq
      Bq hBq UseFr εb εI Cret lamB Cm Is7 hdw Gd HS Gr) : ℝ := pinC I T.C₁

theorem StageMixPre.hCph
    (T : StageMixPre I Fm GD FI Fl hl D Wf ν hνM hνC hL S hS E K Irt lamI lamJ γ bud h Pc lq hlq
      Bq hBq UseFr εb εI Cret lamB Cm Is7 hdw Gd HS Gr) : 0 ≤ T.Cph := pinC_nonneg _

/-- `V = D̃ ⊕ Q' ⊕ 𝒩_a` in dimensions (tex 4153–4167): the stage has a good source, and `D̃ + Q'` is
a direct sum there -/
theorem StageMixPre.hna
    (T : StageMixPre I Fm GD FI Fl hl D Wf ν hνM hνC hL S hS E K Irt lamI lamJ γ bud h Pc lq hlq
      Bq hBq UseFr εb εI Cret lamB Cm Is7 hdw Gd HS Gr) :
    p + 1 + 1 + (dq - 1) + T.na = K.d := by
  obtain ⟨ω, hω1, hω2⟩ : ∃ ω, lab ω ∈ S ∧ ω ∈ Gd := by
    by_contra hn
    push Not at hn
    refine (Fact.out : ν (lab ⁻¹' S) ≠ 0) (measure_mono_null (fun ω hω => ?_) (ae_iff.1 HS.hGd1))
    exact fun h => hn ω hω (h hω)
  have h1 := (HS.hGd2 ω hω2 0).2.2.2.1.finrank_dbAt
  have h2 := (Sat13Mix.dbAt lab Pc.D (DmL Pc.D lq hlq Bq) (Sat10Inc.secAtJ I.G 0 ω)).finrank_le
  rw [h1, Module.finrank_fin_fun] at h2
  have h3 : K.d = I.G.V.dV := T.hd
  have h4 : p = dw + 1 := hdw
  show _ + (K.d - _) = _
  omega

/-- the generator `p̂` as a function of the ergodic label and the larger coset (constructed:
`Sat15Mix.phS`) -/
noncomputable abbrev StageMixPre.phE
    (T : StageMixPre I Fm GD FI Fl hl D Wf ν hνM hνC hL S hS E K Irt lamI lamJ γ bud h Pc lq hlq
      Bq hBq UseFr εb εI Cret lamB Cm Is7 hdw Gd HS Gr) := phS Pc lq T.hd

/-- the coefficient `α` as a function of the ergodic label and the larger coset (constructed) -/
noncomputable abbrev StageMixPre.αE
    (_ : StageMixPre I Fm GD FI Fl hl D Wf ν hνM hνC hL S hS E K Irt lamI lamJ γ bud h Pc lq hlq
      Bq hBq UseFr εb εI Cret lamB Cm Is7 hdw Gd HS Gr) := αS Pc lq

theorem StageMixPre.hphE
    (T : StageMixPre I Fm GD FI Fl hl D Wf ν hνM hνC hL S hS E K Irt lamI lamJ γ bud h Pc lq hlq
      Bq hBq UseFr εb εI Cret lamB Cm Is7 hdw Gd HS Gr) : Measurable T.phE := measurable_phS Pc GD
          hlq
          T.hd

theorem StageMixPre.hαE
    (T : StageMixPre I Fm GD FI Fl hl D Wf ν hνM hνC hL S hS E K Irt lamI lamJ γ bud h Pc lq hlq
      Bq hBq UseFr εb εI Cret lamB Cm Is7 hdw Gd HS Gr) : ∀ j, Measurable (T.αE j) := measurable_αS
          Pc
          GD hlq

/-- the definition of `α p̂` at every plaque label with the facts (`Sat15Mix.pinL_S`) -/
theorem StageMixPre.hpinL
    (T : StageMixPre I Fm GD FI Fl hl D Wf ν hνM hνC hL S hS E K Irt lamI lamJ γ bud h Pc lq hlq
      Bq hBq UseFr εb εI Cret lamB Cm Is7 hdw Gd HS Gr) (j : ℕ) (a : ℕ × (atl D Wf).𝒜)
    (H : LabGeo D Wf Pc.D (DmL Pc.D lq hlq Bq) (¬ UseFr) a) (hc : D.cmpOf a.2 ∈ I.G.completeC) :
    PinL D Wf Pc.D (DmL Pc.D lq hlq Bq) T.hd a (ofC D Wf Pc.D T.phE a)
      (ofC D Wf Pc.D (T.αE j) a) := pinL_S Pc hlq Bq T.hd j a H hc

/-- the generator `p̂` of a plaque label -/
noncomputable abbrev StageMixPre.ph
    (T : StageMixPre I Fm GD FI Fl hl D Wf ν hνM hνC hL S hS E K Irt lamI lamJ γ bud h Pc lq hlq
      Bq hBq UseFr εb εI Cret lamB Cm Is7 hdw Gd HS Gr) := ofC D Wf Pc.D T.phE

/-- the coefficient `α` of a plaque label -/
noncomputable abbrev StageMixPre.αf
    (T : StageMixPre I Fm GD FI Fl hl D Wf ν hνM hνC hL S hS E K Irt lamI lamJ γ bud h Pc lq hlq
      Bq hBq UseFr εb εI Cret lamB Cm Is7 hdw Gd HS Gr) := fun j => ofC D Wf Pc.D (T.αE j)

/-- the frame of `𝒩_a` of a plaque label -/
noncomputable abbrev StageMixPre.Nf
    (T : StageMixPre I Fm GD FI Fl hl D Wf ν hνM hνC hL S hS E K Irt lamI lamJ γ bud h Pc lq hlq
      Bq hBq UseFr εb εI Cret lamB Cm Is7 hdw Gd HS Gr) :=
  ofP D Wf Pc.D (DmL Pc.D lq hlq Bq) T.hd T.NfE

/-- the frame of `S + ℝ z₀` of a plaque label -/
noncomputable abbrev StageMixPre.SZ
    (T : StageMixPre I Fm GD FI Fl hl D Wf ν hνM hνC hL S hS E K Irt lamI lamJ γ bud h Pc lq hlq
      Bq hBq UseFr εb εI Cret lamB Cm Is7 hdw Gd HS Gr) :=
  SL D Wf Pc.D (DmL Pc.D lq hlq Bq) T.hd

/-- the vector `z₀` of a plaque label -/
noncomputable abbrev StageMixPre.z0f
    (T : StageMixPre I Fm GD FI Fl hl D Wf ν hνM hνC hL S hS E K Irt lamI lamJ γ bud h Pc lq hlq
      Bq hBq UseFr εb εI Cret lamB Cm Is7 hdw Gd HS Gr) :=
  zL D Wf Pc.D (DmL Pc.D lq hlq Bq) T.hd

theorem StageMixPre.hph
    (T : StageMixPre I Fm GD FI Fl hl D Wf ν hνM hνC hL S hS E K Irt lamI lamJ γ bud h Pc lq hlq
      Bq hBq UseFr εb εI Cret lamB Cm Is7 hdw Gd HS Gr) : Measurable T.ph := measurable_ofC D Wf Pc
          T.hphE

theorem StageMixPre.hαf
    (T : StageMixPre I Fm GD FI Fl hl D Wf ν hνM hνC hL S hS E K Irt lamI lamJ γ bud h Pc lq hlq
      Bq hBq UseFr εb εI Cret lamB Cm Is7 hdw Gd HS Gr) : ∀ j, Measurable (T.αf j) :=
  fun j => measurable_ofC D Wf Pc (T.hαE j)

theorem StageMixPre.hNf
    (T : StageMixPre I Fm GD FI Fl hl D Wf ν hνM hνC hL S hS E K Irt lamI lamJ γ bud h Pc lq hlq
      Bq hBq UseFr εb εI Cret lamB Cm Is7 hdw Gd HS Gr) : Measurable T.Nf := measurable_ofP D Wf Pc
          hlq Bq T.hd
        T.hNfE

theorem StageMixPre.hSZ
    (T : StageMixPre I Fm GD FI Fl hl D Wf ν hνM hνC hL S hS E K Irt lamI lamJ γ bud h Pc lq hlq
      Bq hBq UseFr εb εI Cret lamB Cm Is7 hdw Gd HS Gr) : Measurable T.SZ := measurable_SL D Wf Pc
          hlq
          Bq T.hd

/-- the data of the matching rule of the stage (`Sat15Mix.mixDat`) -/
noncomputable abbrev StageMixPre.Cd
    (T : StageMixPre I Fm GD FI Fl hl D Wf ν hνM hνC hL S hS E K Irt lamI lamJ γ bud h Pc lq hlq
      Bq hBq UseFr εb εI Cret lamB Cm Is7 hdw Gd HS Gr) :=
  mixDat D Wf Pc.D (DmL Pc.D lq hlq Bq) T.hd T.px T.αE UseFr T.ρb T.cz T.ct

/-- the cells of the messages of the stage -/
noncomputable abbrev StageMixPre.cell
    (T : StageMixPre I Fm GD FI Fl hl D Wf ν hνM hνC hL S hS E K Irt lamI lamJ γ bud h Pc lq hlq
      Bq hBq UseFr εb εI Cret lamB Cm Is7 hdw Gd HS Gr) :
    ℕ → ℕ → ℤ → (ℕ × (atl D Wf).𝒜) × (Fin p → ℝ) → MCode K.dc.d := fun _ _ _ => T.Cd.code

theorem StageMixPre.hcell
    (T : StageMixPre I Fm GD FI Fl hl D Wf ν hνM hνC hL S hS E K Irt lamI lamJ γ bud h Pc lq hlq
      Bq hBq UseFr εb εI Cret lamB Cm Is7 hdw Gd HS Gr) : ∀ N j m, Measurable (T.cell N j m) := fun
          _
          _ _ =>
  measurable_mixDat D Wf Pc hlq Bq T.hd T.hpx T.hαE UseFr T.ρb T.cz T.ct

/-- the global charts of the stage (`ChartRestZ.toV2`) -/
noncomputable abbrev StageMixPre.CR
    (T : StageMixPre I Fm GD FI Fl hl D Wf ν hνM hνC hL S hS E K Irt lamI lamJ γ bud h Pc lq hlq
      Bq hBq UseFr εb εI Cret lamB Cm Is7 hdw Gd HS Gr) :
    ChartsR (stageMeas ν lab S) (W0 A) T.Bst :=
  stageCR (atl D Wf) ν hνM hνC lab S (T.Z.toV2 T.Bst)

/-- the tests of the patches -/
abbrev StageMixPre.OKp
    (T : StageMixPre I Fm GD FI Fl hl D Wf ν hνM hνC hL S hS E K Irt lamI lamJ γ bud h Pc lq hlq
      Bq hBq UseFr εb εI Cret lamB Cm Is7 hdw Gd HS Gr) :=
  okMixP I (atl D Wf) ν hνM hνC lab S (T.Z.toV2 T.Bst) T.hd
              (mvU I (atl D Wf) D.lbl Pc.D (DmL Pc.D lq hlq Bq) T.hd)
              (ZqF D Wf Pc.D (DmL Pc.D lq hlq Bq) T.hd) T.Nf T.ph T.αf T.SZ
    T.Tp
    fun i => (T.PB i).gl

/-- the graph tests of the patches -/
abbrev StageMixPre.GOKp
    (T : StageMixPre I Fm GD FI Fl hl D Wf ν hνM hνC hL S hS E K Irt lamI lamJ γ bud h Pc lq hlq
      Bq hBq UseFr εb εI Cret lamB Cm Is7 hdw Gd HS Gr) :=
  patchTests ((mixObjP I (atl D Wf) ν hνM hνC lab S (T.Z.toV2 T.Bst) T.hd
              (mvU I (atl D Wf) D.lbl Pc.D (DmL Pc.D lq hlq Bq) T.hd)
              (ZqF D Wf Pc.D (DmL Pc.D lq hlq Bq) T.hd) T.Nf T.ph T.αf T.SZ).GOK T.Tp)
                  fun i => (T.PB i).gl

theorem StageMixPre.hOKp
    (T : StageMixPre I Fm GD FI Fl hl D Wf ν hνM hνC hL S hS E K Irt lamI lamJ γ bud h Pc lq hlq
      Bq hBq UseFr εb εI Cret lamB Cm Is7 hdw Gd HS Gr) : ∀ i j, MeasurableSet {l | T.OKp i j l} :=
  hokMixP I (atl D Wf) ν hνM hνC lab S (T.Z.toV2 T.Bst) T.hd
              (mvU I (atl D Wf) D.lbl Pc.D (DmL Pc.D lq hlq Bq) T.hd)
              (ZqF D Wf Pc.D (DmL Pc.D lq hlq Bq) T.hd) T.Nf T.ph T.αf T.SZ
                  (measurable_mvU (atl D Wf) Pc hlq T.hd D.measurable_lbl)
        (measurable_ZqF D Wf Pc hlq Bq T.hd) T.hNf
    T.hph T.hαf T.hSZ T.Tp fun i => (T.PB i).hgl

theorem StageMixPre.hGOKp
    (T : StageMixPre I Fm GD FI Fl hl D Wf ν hνM hνC hL S hS E K Irt lamI lamJ γ bud h Pc lq hlq
      Bq hBq UseFr εb εI Cret lamB Cm Is7 hdw Gd HS Gr) : ∀ i j, MeasurableSet {l | T.GOKp i j l} :=
  measurableSet_patchTests (mixObjP_measurableSet_GOK I (atl D Wf) ν hνM hνC lab S (T.Z.toV2 T.Bst)
    T.hd
              (mvU I (atl D Wf) D.lbl Pc.D (DmL Pc.D lq hlq Bq) T.hd)
              (ZqF D Wf Pc.D (DmL Pc.D lq hlq Bq) T.hd) T.Nf T.ph T.αf T.SZ
                  (measurable_mvU (atl D Wf) Pc hlq T.hd D.measurable_lbl)
        (measurable_ZqF D Wf Pc hlq Bq T.hd) T.hNf T.hph T.hαf T.Tp)
    fun i => (T.PB i).hgl

/-- the uniformity of the cube coordinate given the label and the (zero) integer -/
theorem StageMixPre.hflatP
    (T : StageMixPre I Fm GD FI Fl hl D Wf ν hνM hνC hL S hS E K Irt lamI lamJ γ bud h Pc lq hlq
      Bq hBq UseFr εb εI Cret lamB Cm Is7 hdw Gd HS Gr) (i : Fin T.M.Kp) (N j : ℕ) :
    ((stageMeas ν lab S).restrict (patchHs (T.M.ιp i) (T.M.Hcp i) j)).map
      (fun ω => (T.M.v i N j ω, T.cubeP i j ω)) =
    (((stageMeas ν lab S).restrict (patchHs (T.M.ιp i) (T.M.Hcp i) j)).map (T.M.v i N j)).prod
      (volume.restrict (Icc (0 : Fin (p + 1) → ℝ) 1)) := by
  rw [v_W0 T.M i N j]
  exact flatLaw_zero (T.M.hιp i j).fst (T.hcubeP i j) (T.hflatU i j)

/-- **the row test (10.5) of a patch is the row test of the source** -/
theorem StageMixPre.hrowP
    (T : StageMixPre I Fm GD FI Fl hl D Wf ν hνM hνC hL S hS E K Irt lamI lamJ γ bud h Pc lq hlq
      Bq hBq UseFr εb εI Cret lamB Cm Is7 hdw Gd HS Gr) (hp : p = dw + 1) :
    ¬ UseFr → ∀ (i : Fin T.M.Kp) N j ω (a : ℕ × (atl D Wf).𝒜),
      ω ∈ SrcGood Pc.D (DmL Pc.D lq hlq Bq) (¬ UseFr) Wst lab j →
      ω ∈ patchHs (T.M.ιp i) (T.M.Hcp i) j → T.OKp i j (T.M.v i N j ω, a) →
      ∃ c : Fin (dw + 1) → ℝ, eucl (rowCast I.G T.hd (labRow I.G (atl D Wf) a) -
        rowCast I.G T.hd (rows I.G j ω).2 - T.SZ (T.CR.ι j ω).1 *ᵥ c) ≤ T.Tp.τr := by
  intro hU i N j ω a hg hω hok
  obtain ⟨c, hc⟩ := hok.2 (T.htop.2 hU)
  refine ⟨c, ?_⟩
  obtain ⟨h1, h2⟩ := labGeo_early (D := D) (Wf := Wf) hg hp
  have h3 := (T.hglS i j ω hω).secC_eq h1 hp h2
  have e1 := (T.hglS i j ω hω).row h2
  have e3 := SL_eq (hd := T.hd) (h1.of_secC h3) hU h3
  have e2 : labRow I.G (atl D Wf) (T.CR.ι j ω).1 = (rows I.G j ω).2 := labRow_earlyPt_of_good I.G
      (atl D Wf) hg.1
  change eucl (rowCast I.G T.hd (labRow I.G (atl D Wf) a) -
    rowCast I.G T.hd (labRow I.G (atl D Wf) ((T.PB i).gl (T.M.ιp i j ω).1)) -
    T.SZ ((T.PB i).gl (T.M.ιp i j ω).1) *ᵥ c) ≤ T.Tp.τr at hc
  rw [e1, e2] at hc
  exact (le_of_eq (congrArg (fun M : Matrix (Fin K.d) (Fin (dw + 1)) ℝ =>
    eucl (rowCast I.G T.hd (labRow I.G (atl D Wf) a) - rowCast I.G T.hd (rows I.G j ω).2 -
      M *ᵥ c)) e3.symm)).trans hc

/-- **Lemma 8.5 for the patch `i`** -/
theorem StageMixPre.hdomP
    (T : StageMixPre I Fm GD FI Fl hl D Wf ν hνM hνC hL S hS E K Irt lamI lamJ γ bud h Pc lq hlq
      Bq hBq UseFr εb εI Cret lamB Cm Is7 hdw Gd HS Gr) (i : Fin T.M.Kp) (N j : ℕ)
    (hj : T.CR.j₀ ≤ j)
    (u : unitAreaLocus A → ℝ) (hu : Measurable u) (hu01 : ∀ ω, u ω ∈ Icc (0 : ℝ) 1)
    (huH : ∀ ω, u ω ≤ (patchHs (T.M.ιp i) (T.M.Hcp i) j ∩
      T.CR.ι j ⁻¹' T.CR.Rt).indicator 1 ω) :
    (experiment (stageMeas ν lab S) u (T.M.v i N j)
      (T.M.measurable_v (fun _ => measurable_const) i N j) (T.M.κp i N j)).map (T.M.Φp i N j) ≤
      (T.PB i).Cdom • (stageMeas ν lab S).map (T.CR.ι j) :=
  (T.PB i).hdom_zero (fun _ _ => rfl) (T.M.hιp i) (T.M.hHcp i) (T.hθpm i) (T.hθp i)
    (fun _ => measurable_const) (fun j => T.CR.hι j T.CR.measurableSet_Rt)
    (fun _ _ _ => le_refl _)
    T.CR.hι (T.M.hΦp i) hj hu hu01 huH _

/-- **the retained sources are good** (`Sat14Mix.SrcGood`): the earlier points of all visits have a
probability label, the frame (7.3) is direct there, the mixed vector is transported to the terminal
one.  Not a field: in the top theorem a set `Gd` of good sources of full measure is handed over and
the stage chooses `Gs ⊆ Gd` -/
def StageMixPre.GsOK
    (T : StageMixPre I Fm GD FI Fl hl D Wf ν hνM hνC hL S hS E K Irt lamI lamJ γ bud h Pc lq hlq
      Bq hBq UseFr εb εI Cret lamB Cm Is7 hdw Gd HS Gr) : Prop :=
  ∀ ω ∈ T.Gs, ∀ j, ω ∈ srcV I FI Fl lab Wst Pc.D (DmL Pc.D lq hlq Bq) (¬ UseFr) (iM I.G.V.N l) j

/-- **what the clause hands over about the good sources and the cutoff** (all proved at the top,
`Sat16Mix.ae_visFlagS`; D): every point of the handed set `Gd` is a good source at every visit, and
the function `q_n` of the charts is the length `θ_j` of the representative `q_j` (Corollary 5.9) -/
def StageMixPre.GdOK
    (T : StageMixPre I Fm GD FI Fl hl D Wf ν hνM hνC hL S hS E K Irt lamI lamJ γ bud h Pc lq hlq
      Bq hBq UseFr εb εI Cret lamB Cm Is7 hdw Gd HS Gr) : Prop :=
  (∀ ω ∈ Gd, ∀ j, ω ∈ srcV I FI Fl lab Wst Pc.D (DmL Pc.D lq hlq Bq) (¬ UseFr) (iM I.G.V.N l) j) ∧
    T.Z.qn = I.qnPin FI Fl hl

/-- **the bounds at the earlier point of a retained visit** (`Sat16Mix.LowAt`), from the restriction
`hlow` -/
theorem StageMixPre.lowPt
    (T : StageMixPre I Fm GD FI Fl hl D Wf ν hνM hνC hL S hS E K Irt lamI lamJ γ bud h Pc lq hlq
      Bq hBq UseFr εb εI Cret lamB Cm Is7 hdw Gd HS Gr) {j : ℕ} (hj : T.jl₀ ≤ j)
    {ω : unitAreaLocus A} (hg : ω ∈ I.G.good)
    (hh : T.CR.ι j ω ∈ PlaqueAtlasT.hitReg (atl D Wf) j) (hR : T.CR.ι j ω ∈ T.CR.Rt)
    (hB : T.CR.ι j ω ∉ T.Bad ∨ T.CR.ι j ω ∈ T.Kr) :
    LowAt I FI Fl (iM I.G.V.N l) T.C₁ (Sat10Inc.secAtJ I.G j ω) :=
  (T.hlow j hj ω hh hR hB).low T.hLo hg

/-- the coefficient `α` of a retained visit is small -/
theorem StageMixPre.al_le
    (T : StageMixPre I Fm GD FI Fl hl D Wf ν hνM hνC hL S hS E K Irt lamI lamJ γ bud h Pc lq hlq
      Bq hBq UseFr εb εI Cret lamB Cm Is7 hdw Gd HS Gr) (hp : p = dw + 1) {j : ℕ}
    (hj : T.jl₀ ≤ j) {ω : unitAreaLocus A}
    (hg : ω ∈ SrcGood Pc.D (DmL Pc.D lq hlq Bq) (¬ UseFr) Wst lab j)
    (hh : T.CR.ι j ω ∈ PlaqueAtlasT.hitReg (atl D Wf) j) (hR : T.CR.ι j ω ∈ T.CR.Rt)
    (hB : T.CR.ι j ω ∉ T.Bad ∨ T.CR.ι j ω ∈ T.Kr) :
    |T.Cd.al (T.CR.ι j ω).1| ≤ T.δα := by
  have h1 : T.Cd.al (T.CR.ι j ω).1 =
      eucl (Sat13Com.hatV lab Pc.D (DmL Pc.D lq hlq Bq) (Sat10Inc.secAtJ I.G j ω)) :=
    αS_src (Wf := Wf) Pc hlq Bq hg hp (PlaqueAtlasT.earlyPt (atl D Wf) j ω).1.1
  rw [h1, abs_of_nonneg (eucl_nonneg _)]
  exact (T.hlow j hj ω hh hR hB).al

/-- **the flat splitting `V = D̃ ⊕ Q' ⊕ 𝒩_a` with one constant at the retained visits**
(`Sat15Mix.SplLab`, tex 4149–4168) -/
theorem StageMixPre.splLab
    (T : StageMixPre I Fm GD FI Fl hl D Wf ν hνM hνC hL S hS E K Irt lamI lamJ γ bud h Pc lq hlq
      Bq hBq UseFr εb εI Cret lamB Cm Is7 hdw Gd HS Gr) (hp : p = dw + 1) {j : ℕ}
    (hj : T.jl₀ ≤ j) {ω : unitAreaLocus A}
    (hg : ω ∈ srcV I FI Fl lab Wst Pc.D (DmL Pc.D lq hlq Bq) (¬ UseFr) (iM I.G.V.N l) j)
    (hh : T.CR.ι j ω ∈ PlaqueAtlasT.hitReg (atl D Wf) j) (hR : T.CR.ι j ω ∈ T.CR.Rt)
    (hB : T.CR.ι j ω ∉ T.Bad ∨ T.CR.ι j ω ∈ T.Kr) :
    SplLab K (Ft (K := K.dc) T.hd D Wf Pc.D (DmL Pc.D lq hlq Bq)) T.Nf
      (ZqF D Wf Pc.D (DmL Pc.D lq hlq Bq) T.hd) T.Cd.al T.cz T.ct T.Csp (T.CR.ι j ω).1 where
  spl := splitBd_src T.hd hg.1 hp hg.2.1 (T.lowPt hj hg.1.2.1 hh hR hB) T.hna
  inj := inj_naE T.hd hg.1 hp T.hna
  late := by
    refine le_trans ?_ T.hlate
    have hj1 : (T.CR.ι j ω).1.1 = j := congrArg Prod.fst (early_eq (D := D) (Wf := Wf) hg.1.1)
    have he : Real.exp (-(j : ℝ)) ≤ Real.exp (-(T.jl₀ : ℝ)) :=
      Real.exp_le_exp.2 (neg_le_neg (Nat.cast_le.2 hj))
    have hα := T.al_le hp hj hg.1 hh hR hB
    have hα0 := abs_nonneg (T.Cd.al (T.CR.ι j ω).1)
    have hcz := T.hcz
    have hct := T.hct
    have hCs := zero_le_one.trans T.hCsp
    rw [hj1]
    gcongr

/-- the definition of `α p̂` at a retained source (tex 4137–4140): `hpinL` with the bounds `hpin` -/
theorem StageMixPre.alphaPin
    (T : StageMixPre I Fm GD FI Fl hl D Wf ν hνM hνC hL S hS E K Irt lamI lamJ γ bud h Pc lq hlq
      Bq hBq UseFr εb εI Cret lamB Cm Is7 hdw Gd HS Gr) (hG : T.GsOK) (hp : p = dw + 1) {j : ℕ}
    (hj : T.jl₀ ≤ j)
    {ω : unitAreaLocus A} (h5 : ω ∈ T.Gs) (h4 : T.CR.ι j ω ∈ T.Kr)
    (h3 : T.CR.ι j ω ∈ PlaqueAtlasT.hitReg (atl D Wf) j) (hR : T.CR.ι j ω ∈ T.CR.Rt) :
    Sat13Mix.AlphaPin lab Pc.D (DmL Pc.D lq hlq Bq) (Sat10Inc.secAtJ I.G j ω)
      ((rowCastL I.G T.hd).symm (T.ph (T.CR.ι j ω).1)) (T.αf j (T.CR.ι j ω).1) T.Cph :=
  alphaPin_src (hd := T.hd) (hG ω h5 j).1 hp (T.hpinL j _)
    (pinBd_src T.hd Pc hlq Bq (hG ω h5 j).1 hp (hG ω h5 j).2.1
      (T.lowPt hj (hG ω h5 j).1.2.1 h3 hR (Or.inr h4)))

/-- the pinned skeleton of a retention at the late start `jl` -/
noncomputable abbrev StageMixPre.Sk0
    (T : StageMixPre I Fm GD FI Fl hl D Wf ν hνM hνC hL S hS E K Irt lamI lamJ γ bud h Pc lq hlq
      Bq hBq UseFr εb εI Cret lamB Cm Is7 hdw Gd HS Gr) (jl : ℕ) {Bad : Set ((ℕ × (atl D Wf).𝒜) ×
          (Fin
          p → ℝ))}
    (hBad : MeasurableSet Bad) : Skeleton K.dc (stageMeas ν lab S E).toReal :=
  mixSkel I (atl D Wf) ν hνM hνC lab hL S hS (T.Z.toV2 T.Bst) T.cell T.hcell (fun _ _ _ _ => ())
    (fun _ _ _ _ _ => T.Z.bin_eq T.Bst _ _) T.hd T.hE
    (mixObjP I (atl D Wf) ν hνM hνC lab S (T.Z.toV2 T.Bst) T.hd
              (mvU I (atl D Wf) D.lbl Pc.D (DmL Pc.D lq hlq Bq) T.hd)
              (ZqF D Wf Pc.D (DmL Pc.D lq hlq Bq) T.hd) T.Nf T.ph
      T.αf T.SZ)
    T.Tp (mixObjP_measurableSet_OK I (atl D Wf) ν hνM hνC lab S (T.Z.toV2 T.Bst) T.hd
              (mvU I (atl D Wf) D.lbl Pc.D (DmL Pc.D lq hlq Bq) T.hd)
              (ZqF D Wf Pc.D (DmL Pc.D lq hlq Bq) T.hd) T.Nf T.ph T.αf T.SZ
                  (measurable_mvU (atl D Wf) Pc hlq T.hd D.measurable_lbl)
        (measurable_ZqF D Wf Pc hlq Bq T.hd) T.hNf T.hph T.hαf T.hSZ T.Tp)
    (mGb7 I.G (atl D Wf) T.hd (K.KJ * Real.exp (-Cm)) lamB γ lamI εI Cret h jl) jl T.hKr T.hGs hBad

/-- the skeleton `mixSkel21` of a retention at the late start `jl` (that of the field `hgrid`) -/
noncomputable abbrev StageMixPre.Sk
    (T : StageMixPre I Fm GD FI Fl hl D Wf ν hνM hνC hL S hS E K Irt lamI lamJ γ bud h Pc lq hlq
      Bq hBq UseFr εb εI Cret lamB Cm Is7 hdw Gd HS Gr) (jl : ℕ) {Bad : Set ((ℕ × (atl D Wf).𝒜) ×
          (Fin
          p → ℝ))}
    (hBad : MeasurableSet Bad) : Skeleton K.dc (stageMeas ν lab S E).toReal :=
  mixSkel21 I (atl D Wf) ν hνM hνC lab hL S hS (T.Z.toV2 T.Bst) T.cell T.hcell (fun _ _ _ _ => ())
    (fun _ _ _ _ _ => T.Z.bin_eq T.Bst _ _) T.hd T.hE
    (mixObjP I (atl D Wf) ν hνM hνC lab S (T.Z.toV2 T.Bst) T.hd
              (mvU I (atl D Wf) D.lbl Pc.D (DmL Pc.D lq hlq Bq) T.hd)
              (ZqF D Wf Pc.D (DmL Pc.D lq hlq Bq) T.hd) T.Nf T.ph
      T.αf T.SZ)
    T.Tp (mixObjP_measurableSet_OK I (atl D Wf) ν hνM hνC lab S (T.Z.toV2 T.Bst) T.hd
              (mvU I (atl D Wf) D.lbl Pc.D (DmL Pc.D lq hlq Bq) T.hd)
              (ZqF D Wf Pc.D (DmL Pc.D lq hlq Bq) T.hd) T.Nf T.ph T.αf T.SZ
                  (measurable_mvU (atl D Wf) Pc hlq T.hd D.measurable_lbl)
        (measurable_ZqF D Wf Pc hlq Bq T.hd) T.hNf T.hph T.hαf T.hSZ T.Tp)
    (mGb7 I.G (atl D Wf) T.hd (K.KJ * Real.exp (-Cm)) lamB γ lamI εI Cret h jl) jl T.hKr T.hGs hBad
    T.M T.OKp T.hOKp

/-- **`e^{-j} ≪ |α_j| ≪ e^j` and the bound of the second rows** (tex 3946–3947, 4140–4142), for the
skeleton of the stage: from the definition of `α, p̂` at the visit (`hpin`), the truncations at the
terminal point (`hterm`), the transport of the mixed vector (`hTv`) and the bounds of the transport
over the compact restrictions (`hIn`, proved: `Sat13Mix.exists_initBd`) -/
theorem StageMixPre.initAll
    (T : StageMixPre I Fm GD FI Fl hl D Wf ν hνM hνC hL S hS E K Irt lamI lamJ γ bud h Pc lq hlq
      Bq hBq UseFr εb εI Cret lamB Cm Is7 hdw Gd HS Gr) (hG : T.GsOK) (hp : p = dw + 1) (jl : ℕ)
    (hjl : T.jl₀ ≤ jl)
    (Mo : MixedObjects (T.Sk jl T.hBadm) h) (hα : Mo.alpha = fun j ω => T.αf j (T.CR.ι j ω).1)
    (hTv : ∀ N j, ∀ ω ∈ (T.Sk jl T.hBadm).Ret N j,
      Sat12Mix.TermVec lab Pc.D (DmL Pc.D lq hlq Bq) j ω)
    (hfr : ∀ N j, ∀ ω ∈ (T.Sk jl T.hBadm).Ret N j,
      Function.Injective (Sat12Mix.planeAt lab Pc.D (Sat10Inc.secAtJ I.G j ω)).mulVec)
    {c : ℝ} (hIn : Sat13Mix.InitBd (atl D Wf) T.Kr T.Gs c) :
    Sat13Mix.InitAll Mo (max 1 (max T.Cph T.Cp₀ ^ 2 * c)) c := by
  have key : ∀ N j, ∀ ω ∈ (T.Sk jl T.hBadm).Ret N j,
      (|T.αf j (T.CR.ι j ω).1| ≤ max T.Cph T.Cp₀ ^ 2 * c * Real.exp j ∧
        1 ≤ max T.Cph T.Cp₀ ^ 2 * c * Real.exp j * |T.αf j (T.CR.ι j ω).1|) ∧
      eucl (rows I.G j ω).2 ≤ c := by
    intro N j ω hω
    obtain ⟨-, h2, -⟩ := StageLossV4.ChartsR.good_of_uOf_pos T.CR (N := N) hω.2
    obtain ⟨h3, h4, h5⟩ := Sat10Inc.ret_mixSkel21 hω
    obtain ⟨h6, h7⟩ := hIn.2 j ω h5 h3 h4
    exact ⟨Sat13Mix.alpha_bounds T.hCph hIn.1 (T.hterm ω h5)
      (T.alphaPin hG hp (hjl.trans h2) h5 h4 h3 (mem_uOf_pos (N := N) T.CR hω.2).2)
      (hTv N j ω hω) (hfr N j ω hω) h6, h7⟩
  have hle : ∀ j : ℕ, max T.Cph T.Cp₀ ^ 2 * c * Real.exp j ≤
      max 1 (max T.Cph T.Cp₀ ^ 2 * c) * Real.exp j := fun j =>
    mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le
  refine ⟨le_max_left _ _, fun N j ω hω => ?_, fun N j ω hω => ?_⟩
  · obtain ⟨⟨h1, h2⟩, -⟩ := key N j ω hω
    rw [hα]
    exact ⟨h1.trans (hle j), h2.trans (mul_le_mul_of_nonneg_right (hle j) (abs_nonneg _))⟩
  · refine le_trans (le_of_eq ?_) (key N j ω hω).2
    exact eucl_rowCast7 I.G T.hd _

/-- **The first matrix from the terminal row** (tex 3943–3945), for the skeleton of the stage:
from the continuation over the compact restrictions (`hIc`) -/
theorem StageMixPre.initRows
    (T : StageMixPre I Fm GD FI Fl hl D Wf ν hνM hνC hL S hS E K Irt lamI lamJ γ bud h Pc lq hlq
      Bq hBq UseFr εb εI Cret lamB Cm Is7 hdw Gd HS Gr) (jl : ℕ)
    (hgd : ∀ N j, ∀ ω ∈ (T.Sk jl T.hBadm).Ret N j, ω ∈ I.G.good) {n : ℕ}
    {tp : unitAreaLocus A → ℕ} {cr R : ℝ}
    (hIc : Sat13Mix.InitCont (atl D Wf) T.Kr T.Gs n tp cr R) :
    Sat13Mix.InitRows (T.Sk jl T.hBadm) n tp
      (fun ω => rowCast I.G T.hd (I.G.dev (I.G.sec ω)).2) cr R := by
  refine ⟨hIc.1, fun N l ω hω => ?_, fun N N' l ω ω' hω hω' hm htp hrow => ?_⟩
  · obtain ⟨-, -, h5⟩ := Sat10Inc.ret_mixSkel21 hω
    obtain ⟨h1, h2⟩ := hIc.2.1 ω h5 (hgd N l ω hω)
    refine ⟨h1, fun i => le_trans ?_ h2⟩
    rw [← eucl_rowCast7 I.G T.hd]
    exact Ruelle79.abs_le_eucl _ i
  · obtain ⟨h3, h4, h5⟩ := Sat10Inc.ret_mixSkel21 hω
    obtain ⟨h3', h4', h5'⟩ := Sat10Inc.ret_mixSkel21 hω'
    have h6 : γret I.G l ω = γret I.G l ω' := hIc.2.2 l ω h5 ω' h5' (hgd N l ω hω)
      (hgd N' l ω' hω') h3 h4 h3' h4' htp fun i => by
        have := hrow (finCongr T.hd.symm i)
        simpa [rowCast] using this
    refine Prod.ext ?_ hm
    show flatOf I.G (γret I.G l ω)⁻¹ = flatOf I.G (γret I.G l ω')⁻¹
    rw [h6]

/-- the matrix of an outcome of the skeleton is the transport of the lifts between the visits -/
theorem StageMixPre.A_mulVec
    (T : StageMixPre I Fm GD FI Fl hl D Wf ν hνM hνC hL S hS E K Irt lamI lamJ γ bud h Pc lq hlq
      Bq hBq UseFr εb εI Cret lamB Cm Is7 hdw Gd HS Gr) (jl N j l : ℕ) (ω : unitAreaLocus A)
    (v : Fin I.G.V.dV → ℝ) :
    (T.Sk jl T.hBadm).A ((T.Sk jl T.hBadm).out N j (j + l) ω) *ᵥ rowCast I.G T.hd v =
      rowCast I.G T.hd (I.G.ρ (γint I.G j (j + l) ω) v) := by
  show Matrix.reindex (finCongr T.hd.symm) (finCongr T.hd.symm)
    (flatOf I.G (γint I.G j (j + l) ω)⁻¹).mat⁻¹ *ᵥ rowCast I.G T.hd v = _
  rw [flatOf_inv_mat_inv, reindex_mulVec_rowCast, flatHom_mulVec]

/-- the matrices of the skeleton are invertible -/
theorem StageMixPre.A_inv
    (T : StageMixPre I Fm GD FI Fl hl D Wf ν hνM hνC hL S hS E K Irt lamI lamJ γ bud h Pc lq hlq
      Bq hBq UseFr εb εI Cret lamB Cm Is7 hdw Gd HS Gr) (jl N j l : ℕ) (ω : unitAreaLocus A) :
    Matrix.reindex (finCongr T.hd.symm) (finCongr T.hd.symm)
      (flatOf I.G (γint I.G j (j + l) ω)⁻¹).mat *
        (T.Sk jl T.hBadm).A ((T.Sk jl T.hBadm).out N j (j + l) ω) = 1 := by
  show _ * Matrix.reindex (finCongr T.hd.symm) (finCongr T.hd.symm)
    (flatOf I.G (γint I.G j (j + l) ω)⁻¹).mat⁻¹ = 1
  refine Matrix.ext_of_mulVec_single fun k => ?_
  have e : Pi.single k 1 = rowCast I.G T.hd ((rowCastL I.G T.hd).symm (Pi.single k 1)) :=
    ((rowCastL I.G T.hd).apply_symm_apply _).symm
  rw [← Matrix.mulVec_mulVec, e, flatOf_inv_mat_inv, reindex_mulVec_rowCast,
    reindex_mulVec_rowCast, flatOf_mat, flatHom_mulVec, flatHom_mulVec, Matrix.one_mulVec]
  simp [map_inv]

/-- a plane transported by the flat matrices is transported by the matrices of the skeleton -/
theorem StageMixPre.map_plane
    (T : StageMixPre I Fm GD FI Fl hl D Wf ν hνM hνC hL S hS E K Irt lamI lamJ γ bud h Pc lq hlq
      Bq hBq UseFr εb εI Cret lamB Cm Is7 hdw Gd HS Gr) (jl N j l : ℕ) (ω : unitAreaLocus A)
    {V V' : Submodule ℝ (Fin I.G.V.dV → ℝ)}
    (h : V' = V.map (I.G.ρ (γint I.G j (j + l) ω)).toLinearMap) :
    V'.map (rowCastL I.G T.hd).toLinearMap = (V.map (rowCastL I.G T.hd).toLinearMap).map
      ((T.Sk jl T.hBadm).A ((T.Sk jl T.hBadm).out N j (j + l) ω)).mulVecLin := by
  rw [h, ← Submodule.map_comp, ← Submodule.map_comp]
  congr 1
  refine LinearMap.ext fun v => ?_
  exact (T.A_mulVec jl N j l ω v).symm

/-- **The planes `D̃ + Q'` and `D̃` of the retained sources are transported by the matrices of the
skeleton** (tex 4408–4414, 4452), from the transport of the mixed vector and of `z₀` (`hTv`) -/
theorem StageMixPre.planeTr
    (T : StageMixPre I Fm GD FI Fl hl D Wf ν hνM hνC hL S hS E K Irt lamI lamJ γ bud h Pc lq hlq
      Bq hBq UseFr εb εI Cret lamB Cm Is7 hdw Gd HS Gr) (jl : ℕ)
    (hgd : ∀ N j, ∀ ω ∈ (T.Sk jl T.hBadm).Ret N j, ω ∈ I.G.good)
    (hTv : ∀ N j, ∀ ω ∈ (T.Sk jl T.hBadm).Ret N j,
      Sat12Mix.TermVec lab Pc.D (DmL Pc.D lq hlq Bq) j ω)
    (hfr : ∀ N j, ∀ ω ∈ (T.Sk jl T.hBadm).Ret N j,
      Function.Injective (Sat12Mix.planeAt lab Pc.D (Sat10Inc.secAtJ I.G j ω)).mulVec) :
    Sat13Mix.PlaneTr (T.Sk jl T.hBadm) (Sat13Mix.dbS lab Pc.D (DmL Pc.D lq hlq Bq) T.hd) ∧
      Sat13Mix.PlaneTr (T.Sk jl T.hBadm) (Sat13Mix.dtS lab Pc.D (DmL Pc.D lq hlq Bq) T.hd) :=
  ⟨fun N j l ω hω => T.map_plane jl N j l ω (Sat13Mix.map_dbAt (hTv N j ω hω.1)
      (hTv N (j + l) ω hω.2) (hgd N j ω hω.1) (hfr N j ω hω.1) (hfr N (j + l) ω hω.2)),
    fun N j l ω hω => T.map_plane jl N j l ω (Sat13Mix.map_dtAt (hTv N j ω hω.1)
      (hTv N (j + l) ω hω.2) (hgd N j ω hω.1) (hfr N j ω hω.1) (hfr N (j + l) ω hω.2))⟩

/-- **"At retained earlier hits all lifted slopes are bounded"** (tex 4140–4142), for the skeleton
of the stage: `|v̂| = |α| ≤ δ_α ≤ 1` at the retained visits (`hlow`). -/
theorem StageMixPre.slopes
    (T : StageMixPre I Fm GD FI Fl hl D Wf ν hνM hνC hL S hS E K Irt lamI lamJ γ bud h Pc lq hlq
      Bq hBq UseFr εb εI Cret lamB Cm Is7 hdw Gd HS Gr) (hG : T.GsOK) (jl : ℕ) (hjl : T.jl₀ ≤ jl) :
    ∀ N j, ∀ ω ∈ (T.Sk jl T.hBadm).Ret N j,
      Sat11Mix.SlopeOne lab Pc.D (DmL Pc.D lq hlq Bq) j ω := fun N j ω hω => by
  obtain ⟨-, h2, -⟩ := StageLossV4.ChartsR.good_of_uOf_pos T.CR (N := N) hω.2
  obtain ⟨h3, h4, h5⟩ := Sat10Inc.ret_mixSkel21 hω
  have h6 := (T.hlow j (hjl.trans h2) ω h3 (mem_uOf_pos (N := N) T.CR hω.2).2 (Or.inr h4)).al
  exact (Sat13Com.eucl_e_le_of_hatU _ (hG ω h5 j).1.2.2.2.1.rel (h6.trans T.hδα.2)).trans_eq
    (one_mul _)

/-- **`e^{-l} ≪ |α₁/α| ≪ e^l` at every gap** (tex 4452–4459), for the skeleton of the stage: from
the definition of `α, p̂` (`hpin`), the transport of the mixed vector to the terminal one at both
visits (`hTv`), the frames of `W` (`hfr`) and the chart norms (`H`) -/
theorem StageMixPre.ratioAll
    (T : StageMixPre I Fm GD FI Fl hl D Wf ν hνM hνC hL S hS E K Irt lamI lamJ γ bud h Pc lq hlq
      Bq hBq UseFr εb εI Cret lamB Cm Is7 hdw Gd HS Gr) (hG : T.GsOK) (hp : p = dw + 1) (jl : ℕ)
    (hjl : T.jl₀ ≤ jl)
    (H : Sat12Mix.GridGiven (T.Sk jl T.hBadm)) (Mo : MixedObjects (T.Sk jl T.hBadm) h)
    (hα : Mo.alpha = fun j ω => T.αf j (T.CR.ι j ω).1)
    (hTv : ∀ N j, ∀ ω ∈ (T.Sk jl T.hBadm).Ret N j,
      Sat12Mix.TermVec lab Pc.D (DmL Pc.D lq hlq Bq) j ω)
    (hfr : ∀ N j, ∀ ω ∈ (T.Sk jl T.hBadm).Ret N j,
      Function.Injective (Sat12Mix.planeAt lab Pc.D (Sat10Inc.secAtJ I.G j ω)).mulVec) :
    Sat13Mix.RatioAll Mo := by
  have hpin : ∀ N j, ∀ ω ∈ (T.Sk jl T.hBadm).Ret N j,
      Sat13Mix.AlphaPin lab Pc.D (DmL Pc.D lq hlq Bq) (Sat10Inc.secAtJ I.G j ω)
        ((rowCastL I.G T.hd).symm (T.ph (T.CR.ι j ω).1)) (T.αf j (T.CR.ι j ω).1) T.Cph := by
    intro N j ω hω
    obtain ⟨-, h2, -⟩ := StageLossV4.ChartsR.good_of_uOf_pos T.CR (N := N) hω.2
    obtain ⟨h3, h4, h5⟩ := Sat10Inc.ret_mixSkel21 hω
    exact T.alphaPin hG hp (hjl.trans h2) h5 h4 h3 (mem_uOf_pos (N := N) T.CR hω.2).2
  intro N j l ω hω
  have hC := K.hC
  have hb : 0 ≤ K.C * Real.exp l := mul_nonneg hC (Real.exp_pos _).le
  -- the matrix of the outcome is the transport of the lifts
  have hA : ∀ v, (T.Sk jl T.hBadm).A ((T.Sk jl T.hBadm).out N j (j + l) ω) *ᵥ rowCast I.G T.hd v =
      rowCast I.G T.hd (I.G.ρ (γint I.G j (j + l) ω) v) := fun v => by
    show Matrix.reindex (finCongr T.hd.symm) (finCongr T.hd.symm)
      (flatOf I.G (γint I.G j (j + l) ω)⁻¹).mat⁻¹ *ᵥ rowCast I.G T.hd v = _
    rw [flatOf_inv_mat_inv, reindex_mulVec_rowCast, flatHom_mulVec]
  have hsq : ∀ {a b : ℝ} {u v : Fin K.d → ℝ}, 0 ≤ a → nsq u ≤ a ^ 2 * nsq v →
      eucl u ≤ a * eucl v := fun {a b u v} ha h => by
    have e : ∀ w : Fin K.d → ℝ, nsq w = eucl w ^ 2 := fun w => (eucl_sq w).symm
    rw [e, e, ← mul_pow] at h
    exact le_of_sq_le_sq h (mul_nonneg ha (eucl_nonneg _))
  have hn := H.norm N j l ω hω.1 hω.2
  have hes : ∀ w, eucl ((Real.exp l • (T.Sk jl T.hBadm).A
      ((T.Sk jl T.hBadm).out N j (j + l) ω)) *ᵥ w) = Real.exp l *
        eucl ((T.Sk jl T.hBadm).A ((T.Sk jl T.hBadm).out N j (j + l) ω) *ᵥ w) := fun w => by
    rw [Matrix.smul_mulVec, Sat11Mix.eucl_smul, abs_of_pos (Real.exp_pos _)]
  have h1 := (hpin N j ω hω.1).ratio T.hCph hb (hpin N (j + l) ω hω.2) (hTv N j ω hω.1)
    (hTv N (j + l) ω hω.2) (hfr N j ω hω.1) (hfr N (j + l) ω hω.2)
    (fun v => by
      have h2 := hsq (b := 0) (by positivity) (hn (rowCast I.G T.hd v)).2
      rw [hes, hA, eucl_rowCast7, eucl_rowCast7, two_mul, Real.exp_add] at h2
      have h3 : Real.exp l * eucl (I.G.ρ (γint I.G j (j + l) ω) v) ≤
          Real.exp l * (K.C * Real.exp l * eucl v) := h2.trans (le_of_eq (by ring))
      exact le_of_mul_le_mul_left h3 (Real.exp_pos _))
    (fun v => by
      have h2 := hsq (b := 0) hC (hn (rowCast I.G T.hd v)).1
      rw [hes, hA, eucl_rowCast7, eucl_rowCast7] at h2
      exact h2.trans (le_of_eq (by ring)))
  have hc : T.Cph ^ 2 * (K.C * Real.exp l) ≤ K.Cα * Real.exp l := by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right T.hCαp (Real.exp_pos _).le
  rw [hα]
  exact ⟨(hpin N j ω hω.1).hα0, h1.1.trans (mul_le_mul_of_nonneg_right hc (abs_nonneg _)),
    h1.2.trans (mul_le_mul_of_nonneg_right hc (abs_nonneg _))⟩

/-- **The row test (10.5) through the success set of the patches** (`ℓ = 0`) -/
theorem StageMixPre.hrow
    (T : StageMixPre I Fm GD FI Fl hl D Wf ν hνM hνC hL S hS E K Irt lamI lamJ γ bud h Pc lq hlq
      Bq hBq UseFr εb εI Cret lamB Cm Is7 hdw Gd HS Gr) (hG : T.GsOK) (hp : p = dw + 1) (hU : ¬
          UseFr)
          (jl : ℕ)
    {Bad : Set ((ℕ × (atl D Wf).𝒜) × (Fin p → ℝ))} (hBad : MeasurableSet Bad) (N j : ℕ)
    (ω : unitAreaLocus A) (a : ℕ × (atl D Wf).𝒜) (hω : ω ∈ (T.Sk jl hBad).Ret N j)
    (ha : a ∈ (T.Sk jl hBad).Suc N j ω) :
    ∃ c : Fin (dw + 1) → ℝ, eucl (rowCast I.G T.hd (labRow I.G (atl D Wf) a) -
      (T.Sk jl hBad).y N j ω -
      T.SZ (T.CR.ι j ω).1 *ᵥ c) ≤ T.Tp.τr := by
  obtain ⟨i, hi⟩ := mem_iUnion.1 ha
  exact T.hrowP hp hU i N j ω a (hG ω (Sat10Inc.ret_mixSkel21 hω).2.2 j).1 hi.1.1 hi.1.2

/-- **The flat patch experiments of a stage, combined, at the retention `Bad` of the stage**. -/
theorem StageMixPre.exists_patchFlatLoss
    (T : StageMixPre I Fm GD FI Fl hl D Wf ν hνM hνC hL S hS E K Irt lamI lamJ γ bud h Pc lq hlq
      Bq hBq UseFr εb εI Cret lamB Cm Is7 hdw Gd HS Gr) (jl : ℕ)
    {ε : ℝ≥0∞}
    (F : ∀ i : Fin T.M.Kp, FlatFcV (stageMeas ν lab S)
      (fun _ j => patchHs (T.M.ιp i) (T.M.Hcp i) j) (T.M.v i)
      (T.M.measurable_v (fun _ => measurable_const) i)
      (T.M.κp i) p (T.cubeP i) (T.OKp i) (T.GOKp i) (max T.Z.j₀ jl)
      (srcPart T.CR.ι (T.M.Φp i) T.Bad T.CR.Rt) (badS T.Bad))
    (hFs : ∀ i, (F i).εret + ((F i).sG + (F i).sR) ≤ T.εFp i)
    (hε0 : 0 < ε)
    (hgap : ε + ((T.Z.ηq + T.Z.εG) + εb + T.εK + T.εunc +
      (1 + ∑ i, (T.PB i).Cdom) * T.εR + ∑ i, T.εFp i) <
        ENNReal.ofReal bud)
    (hGb : ∀ j, stageMeas ν lab S
      (Gb7 I.G (atl D Wf) T.hd (K.KJ * Real.exp (-Cm)) lamB γ lamI εI Cret h jl j)ᶜ ≤ εb) :
    Nonempty (PatchFlatLossR (stageMeas ν lab S) E
      (T.M.sI (T.Sk0 jl T.hBadm).Ret T.OKp T.Bad) bud) := by
  classical
  have hsrc0 : ∀ N : ℕ, ∑ j ∈ Finset.Icc 1 N, ∫⁻ ω in E, ENNReal.ofReal
      (1 - (T.CR.ι j ⁻¹' T.Kr ∩ T.Gs).indicator
        (fun _ => (1 : ℝ)) ω) ∂(stageMeas ν lab S) ≤ ∑ j ∈ Finset.Icc 1 N,
      stageMeas ν lab S (T.CR.ι j ⁻¹' T.Kr ∩ T.Gs)ᶜ := fun N =>
    Finset.sum_le_sum fun j _ => lintegral_one_sub_indicator_le24 _ E
      ((T.CR.hι j T.hKr).inter T.hGs)
  have hKr' : MeasurableSet (T.Kr ∩ StageLossV4.ChartsR.Kg T.CR
      (Gb7 I.G (atl D Wf) T.hd (K.KJ * Real.exp (-Cm)) lamB γ lamI εI Cret h jl) jl) :=
    T.hKr.inter (ChartsR.measurableSet_Kg T.CR
      (mGb7 I.G (atl D Wf) T.hd (K.KJ * Real.exp (-Cm)) lamB γ lamI εI Cret h jl) jl)
  have hRetRt : ∀ N j, (T.Sk0 jl T.hBadm).Ret N j ⊆ T.CR.ι j ⁻¹' T.CR.Rt :=
    fun N j ω hω => mem_Rt_of_uOf_pos T.CR (N := N) (j := j)
      (K := T.Kr ∩ StageLossV4.ChartsR.Kg T.CR
        (Gb7 I.G (atl D Wf) T.hd (K.KJ * Real.exp (-Cm)) lamB γ lamI εI Cret h jl) jl)
      (G := T.Gs) hω.2
  -- the retained hits whose source has its earlier point outside `T.Bad` (tex 3353, 3359–3361)
  have hB1 : ∀ j, MeasurableSet (T.CR.ι j ⁻¹' T.Bad) := fun j => T.CR.hι j T.hBadm
  set G' : ℕ → ℕ → Set (unitAreaLocus A) :=
    fun N j => (T.Sk0 jl T.hBadm).Ret N j ∩ (T.CR.ι j ⁻¹' T.Bad)ᶜ with hG'
  have hG'm : ∀ N j, MeasurableSet (G' N j) := fun N j =>
    ((T.Sk0 jl T.hBadm).hRet N j).inter (hB1 j).compl
  refine ⟨{
    K := T.M.Kp
    j₀ := max T.Z.j₀ jl
    N₀ := Finset.univ.sup fun i => (F i).N₀
    P := fun i => flatVisitOfV (stageMeas ν lab S) (fun _ j => patchHs (T.M.ιp i) (T.M.Hcp i) j)
      (fun _ j => T.M.measurableSet_A j i)
      (fun N j => selInd (T.M.A j) (G' N j) i)
      (fun N j => measurable_selInd (T.M.measurableSet_A j) (hG'm N j) i)
      (fun N j ω => selInd_mem_Icc _ _ i ω) (fun N j ω => selInd_le_indicator _ _ i ω)
      (T.M.v i) (T.M.measurable_v (fun _ => measurable_const) i) (T.M.κp i)
      (T.OKp i) (T.GOKp i) (T.hOKp i) (T.hGOKp i)
      (fun j ω => Sum.inl (T.CR.ι j ω)) (fun j => measurable_inl.comp (T.CR.hι j))
      (srcPart T.CR.ι (T.M.Φp i) T.Bad T.CR.Rt)
      (measurable_srcPart T.CR.hι (T.M.hΦp i) T.hBadm T.CR.measurableSet_Rt) (badS T.Bad)
      (measurableSet_badS T.hBadm)
      (max T.Z.j₀ jl) (T.PB i).Cdom
      (fun N j hj => map_srcPart_le T.CR.hι (T.M.hΦp i) T.hBadm T.CR.measurableSet_Rt
        (fun ω hω => selInd_eq_zero _ i fun h : ω ∈ G' N j => hω ⟨h.2, hRetRt N j h.1⟩)
        (T.hdomP i N j (le_trans (le_max_left _ _) hj) _
          (measurable_selInd (T.M.measurableSet_A j) (hG'm N j) i)
          (fun ω => selInd_mem_Icc _ _ i ω)
          (fun ω => selInd_le_inter _ _ _ (inter_subset_left.trans (hRetRt N j)) i ω)))
      p (T.cubeP i) (T.hcubeP i) (T.hflatP i) (F i)
      T.εR (T.hBadj.mono fun N hN =>
        (Finset.sum_le_sum fun j _ => (map_inl_badS (T.CR.hι j) T.hBadm).le).trans hN)
      _ (Finset.le_sup (f := fun i => (F i).N₀) (Finset.mem_univ i))
    hsel := fun N j ω => sum_selInd_le_one _ _ ω
    hs_ge := fun N j ω _ => Finset.sum_le_sum fun i _ => by
      refine mul_le_mul (selInd_mono _ inter_subset_left i ω) ?_ ENNReal.toReal_nonneg
        (selInd_mem_Icc _ _ i ω).1
      refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono fun a ha => ?_)
      exact ⟨ha.1, (srcPart_mem.1 ha.2).2⟩
    εsrc := ε + T.εK + ((T.Z.ηq + T.Z.εG) + εb) + T.εunc + T.εR
    hsrc := ?_
    hbud := ?_ }⟩
  · -- the source loss: compact and growth restrictions, good blocks, early visits, retained
    -- set, and the mass hit by no patch
    obtain ⟨n₀, hn₀⟩ := ENNReal.exists_nat_mul_gt hε0.ne' (ENNReal.natCast_ne_top jl)
    obtain ⟨n₁, hn₁⟩ := eventually_atTop.1 ((T.hunc.and T.hKrL).and T.hBadj)
    refine eventually_atTop.2 ⟨max n₀ n₁, fun N hN' => ?_⟩
    have hN : n₀ ≤ N := (le_max_left _ _).trans hN'
    have hN1 : n₁ ≤ N := (le_max_right _ _).trans hN'
    have hjlN : (jl : ℝ≥0∞) ≤ N * ε := hn₀.le.trans (by gcongr)
    have hKgj : ∀ j, stageMeas ν lab S (T.CR.ι j ⁻¹'
        (StageLossV4.ChartsR.Kg T.CR
          (Gb7 I.G (atl D Wf) T.hd (K.KJ * Real.exp (-Cm)) lamB γ lamI εI Cret h jl) jl)ᶜ) ≤
        εb + (if j < jl then 1 else 0) := fun j => by
      split_ifs with hj
      · exact (prob_le_one).trans le_add_self
      · rw [add_zero]
        exact (StageLossV4.ChartsR.measure_not_Kg_le T.CR _ (not_lt.1 hj)).trans (hGb j)
    have hcard : ∑ j ∈ Finset.Icc 1 N, (if j < jl then (1 : ℝ≥0∞) else 0) ≤ jl := by
      rw [Finset.sum_boole]
      have hsub : (Finset.Icc 1 N).filter (fun j => j < jl) ⊆ Finset.range jl := fun j hj =>
        Finset.mem_range.2 (Finset.mem_filter.1 hj).2
      simpa using Finset.card_le_card hsub
    calc ∑ j ∈ (Finset.Icc 1 N).filter (fun j => max T.Z.j₀ jl ≤ j),
          ∫⁻ ω in E, ENNReal.ofReal
            (1 - ∑ i, selInd (T.M.A j) (G' N j) i ω) ∂(stageMeas ν lab S)
        ≤ ∑ j ∈ Finset.Icc 1 N, ∫⁻ ω in E, ENNReal.ofReal
            (1 - ∑ i, selInd (T.M.A j) (G' N j) i ω) ∂(stageMeas ν lab S) :=
          Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
      _ ≤ ∑ j ∈ Finset.Icc 1 N, (((((∫⁻ ω in E, ENNReal.ofReal
            (1 - (T.CR.ι j ⁻¹' T.Kr ∩ T.Gs).indicator
              (fun _ => (1 : ℝ)) ω) ∂(stageMeas ν lab S)) +
            (εb + (if j < jl then 1 else 0))) + (T.Z.ηq + T.Z.εG)) +
            stageMeas ν lab S (⋃ i, patchHs (T.M.ιp i) (T.M.Hcp i) j)ᶜ) +
            (stageMeas ν lab S).map (T.CR.ι j) T.Bad) := by
          refine Finset.sum_le_sum fun j _ => ?_
          rw [Measure.map_apply (T.CR.hι j) T.hBadm]
          refine (lintegral_selInd_diff_le (stageMeas ν lab S) E (T.M.A j)
            ((T.Sk0 jl T.hBadm).Ret N j) (hB1 j)).trans (add_le_add ?_ le_rfl)
          refine (lintegral_one_sub_sum_selInd_le_base (stageMeas ν lab S) E
            (T.M.measurableSet_A j) _ (T.CR.measurable_uOf hKr' T.hGs N j)
            (uOf_le_indicator T.CR _ _ N j)).trans ?_
          refine add_le_add ?_ le_rfl
          refine (StageLossV4.ChartsR.lintegral_one_sub_uOfG_le T.CR E
            T.Kr T.Gs _ (mGb7 I.G (atl D Wf) T.hd (K.KJ * Real.exp (-Cm)) lamB γ lamI εI Cret h jl)
                jl
            N j).trans ?_
          refine add_le_add (add_le_add le_rfl (hKgj j)) le_rfl
      _ = ∑ j ∈ Finset.Icc 1 N, ∫⁻ ω in E, ENNReal.ofReal
            (1 - (T.CR.ι j ⁻¹' T.Kr ∩ T.Gs).indicator
              (fun _ => (1 : ℝ)) ω) ∂(stageMeas ν lab S) +
            (N * εb + ∑ j ∈ Finset.Icc 1 N, (if j < jl then (1 : ℝ≥0∞) else 0)) +
            N * (T.Z.ηq + T.Z.εG) + ∑ j ∈ Finset.Icc 1 N,
              stageMeas ν lab S (⋃ i, patchHs (T.M.ιp i) (T.M.Hcp i) j)ᶜ +
            ∑ j ∈ Finset.Icc 1 N, (stageMeas ν lab S).map (T.CR.ι j) T.Bad := by
          simp only [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul,
            Nat.add_sub_cancel]
          ring
      _ ≤ N * T.εK + (N * εb + N * ε) + N * (T.Z.ηq + T.Z.εG) + N * T.εunc +
            N * T.εR := by
          gcongr
          · exact (hsrc0 N).trans (hn₁ N hN1).1.2
          · exact hcard.trans hjlN
          · exact (hn₁ N hN1).1.1
          · exact (hn₁ N hN1).2
      _ = N * (ε + T.εK + ((T.Z.ηq + T.Z.εG) + εb) + T.εunc +
            T.εR) := by ring
  · -- the budget: the shares of all patches together
    have hsum : ∑ i, (((T.PB i).Cdom * T.εR + (F i).εret) + ((F i).sG + (F i).sR)) ≤
        (∑ i, (T.PB i).Cdom) * T.εR + ∑ i, T.εFp i := by
      rw [Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ => ?_
      calc (T.PB i).Cdom * T.εR + (F i).εret + ((F i).sG + (F i).sR)
          = (T.PB i).Cdom * T.εR + ((F i).εret + ((F i).sG + (F i).sR)) := by ring
        _ ≤ _ := add_le_add le_rfl (hFs i)
    refine lt_of_le_of_lt ?_ hgap
    calc ε + T.εK + ((T.Z.ηq + T.Z.εG) + εb) + T.εunc + T.εR +
          ∑ i, (((T.PB i).Cdom * T.εR + (F i).εret) + ((F i).sG + (F i).sR))
        ≤ ε + T.εK + ((T.Z.ηq + T.Z.εG) + εb) + T.εunc + T.εR +
          ((∑ i, (T.PB i).Cdom) * T.εR + ∑ i, T.εFp i) := by gcongr
      _ = _ := by ring

/-- `Cdom ≠ ∞` for every patch, from the budget -/
theorem StageMixPre.Cdom_ne_top
    (T : StageMixPre I Fm GD FI Fl hl D Wf ν hνM hνC hL S hS E K Irt lamI lamJ γ bud h Pc lq hlq
      Bq hBq UseFr εb εI Cret lamB Cm Is7 hdw Gd HS Gr) (i : Fin T.M.Kp) :
    (T.PB i).Cdom ≠ ⊤ := by
  intro h0
  have h1 : (1 + ∑ i, (T.PB i).Cdom) * T.εR = ⊤ := by
    have h2 : (1 + ∑ i, (T.PB i).Cdom) = ⊤ := by
      refine ENNReal.add_eq_top.2 (Or.inr (ENNReal.sum_eq_top.2 ⟨i, Finset.mem_univ i, h0⟩))
    rw [h2]
    exact ENNReal.top_mul T.hεR.ne'
  have h2 : (T.Z.ηq + T.Z.εG) + εb + T.εK + T.εunc + (1 + ∑ i, (T.PB i).Cdom) * T.εR +
      ∑ i, T.εFp i < ENNReal.ofReal bud := T.hbud
  rw [h1] at h2
  simp at h2

/-- the cell of the global label of a patch is that of the source -/
theorem StageMixPre.lcode_gl
    (T : StageMixPre I Fm GD FI Fl hl D Wf ν hνM hνC hL S hS E K Irt lamI lamJ γ bud h Pc lq hlq
      Bq hBq UseFr εb εI Cret lamB Cm Is7 hdw Gd HS Gr) (hp : p = dw + 1) (i : Fin T.M.Kp) (j : ℕ)
    (ω : unitAreaLocus A) (h : ω ∈ patchHs (T.M.ιp i) (T.M.Hcp i) j) :
    T.Cd.lcode ((T.PB i).gl (T.M.ιp i j ω).1) = T.Cd.lcode (T.CR.ι j ω).1 :=
  T.Qp.lcE_hit HS hp h

/-- a source of a patch is a hit -/
theorem StageMixPre.hit_of_patch
    (T : StageMixPre I Fm GD FI Fl hl D Wf ν hνM hνC hL S hS E K Irt lamI lamJ γ bud h Pc lq hlq
      Bq hBq UseFr εb εI Cret lamB Cm Is7 hdw Gd HS Gr) {i : Fin T.M.Kp} {j : ℕ}
    {ω : unitAreaLocus A} (h : ω ∈ patchHs (T.M.ιp i) (T.M.Hcp i) j) :
    PlaqueAtlasT.earlyPt (atl D Wf) j ω ∈ PlaqueAtlasT.hitReg (atl D Wf) j :=
  (PlaqueAtlasT.earlyPt_mem_iff (atl D Wf) j ω).2
    (((atl D Wf).earlyPt_mem_iff j ω).2 (T.Qp.src_hit HS h).1)

/-- the pairs in one cell form a measurable set -/
theorem StageMixPre.measurableSet_cel
    (T : StageMixPre I Fm GD FI Fl hl D Wf ν hνM hνC hL S hS E K Irt lamI lamJ γ bud h Pc lq hlq
      Bq hBq UseFr εb εI Cret lamB Cm Is7 hdw Gd HS Gr) (i : Fin T.M.Kp) :
    MeasurableSet {l : (ℤ × T.M.𝒜p) × T.CR.𝒜 |
      T.Cd.lcode l.2 = T.Cd.lcode ((T.PB i).gl l.1.2)} := by
  have h : Measurable T.Cd.lcode :=
    measurable_lcE D Wf GD Pc hlq Bq T.hd UseFr T.ρb T.cz T.ct
  exact measurableSet_eq_fun (h.comp measurable_snd)
    (h.comp ((T.PB i).hgl.comp (measurable_snd.comp measurable_fst)))

/-- **The transversality of a pair of a row and the bound of the bracket** (tex 4158–4168, 4181),
from the flat splitting at the retained source and the equal cells -/
theorem StageMixPre.brBd_row
    (T : StageMixPre I Fm GD FI Fl hl D Wf ν hνM hνC hL S hS E K Irt lamI lamJ γ bud h Pc lq hlq
      Bq hBq UseFr εb εI Cret lamB Cm Is7 hdw Gd HS Gr) (hp : p = dw + 1) (i : Fin T.M.Kp) (j : ℕ)
    (hj : T.jl₀ ≤ j) (ω : unitAreaLocus A) (h : ω ∈ patchHs (T.M.ιp i) (T.M.Hcp i) j)
    (hgv : ω ∈ srcV I FI Fl lab Wst Pc.D (DmL Pc.D lq hlq Bq) (¬ UseFr) (iM I.G.V.N l) j)
    (hB : T.CR.ι j ω ∉ T.Bad)
    (hR : T.CR.ι j ω ∈ T.CR.Rt) (b : T.CR.𝒜) (hc : T.Cd.lcode b = T.Cd.lcode (T.CR.ι j ω).1) :
    BrBd (mixGeo I (atl D Wf) ν hνM hνC lab S (T.Z.toV2 T.Bst) T.hd
      (mvU I (atl D Wf) D.lbl Pc.D (DmL Pc.D lq hlq Bq) T.hd)
      (ZqF D Wf Pc.D (DmL Pc.D lq hlq Bq) T.hd) T.Nf T.ph T.αf T.z0f j
      (lwP (T.PB i).gl (((0 : ℤ), (T.M.ιp i j ω).1), b))) T.Csp := by
  have hg := hgv.1
  have hh : T.CR.ι j ω ∈ PlaqueAtlasT.hitReg (atl D Wf) j :=
    (PlaqueAtlasT.earlyPt_mem_iff (atl D Wf) j ω).2 (((atl D Wf).earlyPt_mem_iff j ω).2 hg.1)
  have hs := T.splLab hp hj hgv hh hR (Or.inl hB)
  have F := srcFr (K := K) (Wf := Wf) T.hd hg hp (αE := T.αE)
    (pin_src (hd := T.hd) hg hp (T.hpinL j _)).1
  have htr := trM_of_lcode (C := T.Cd) T.hcz T.hct (fun _ _ => rfl) (fun _ _ => rfl)
    (fun hq => not_not.1 (of_decide_eq_false hq)) T.hna F T.hCsp hs hc
  have hspl := hs.spl
  obtain ⟨g1, g2, g3, -, g5⟩ := sameLab (K := K.dc) T.hd hg hp (T.hglS i j ω h)
  have e3 : T.Nf ((T.PB i).gl (T.M.ιp i j ω).1) = T.Nf (T.CR.ι j ω).1 := g5 T.NfE
  have htr' : trM (Ft (K := K.dc) T.hd D Wf Pc.D (DmL Pc.D lq hlq Bq) (T.CR.ι j ω).1)
      (Ft (K := K.dc) T.hd D Wf Pc.D (DmL Pc.D lq hlq Bq) b)
      (T.Nf ((T.PB i).gl (T.M.ιp i j ω).1))
      (ZqF D Wf Pc.D (DmL Pc.D lq hlq Bq) T.hd ((T.PB i).gl (T.M.ιp i j ω).1)) := by
    rw [e3]; exact g3 ▸ htr
  have hsp' : SplitBd (Ft (K := K.dc) T.hd D Wf Pc.D (DmL Pc.D lq hlq Bq) (T.CR.ι j ω).1)
      (T.Nf ((T.PB i).gl (T.M.ιp i j ω).1))
      (ZqF D Wf Pc.D (DmL Pc.D lq hlq Bq) T.hd ((T.PB i).gl (T.M.ιp i j ω).1)) T.Csp := by
    rw [e3]; exact g3 ▸ hspl
  exact brBd_geoOf (K := K) (zero_le_one.trans T.hCsp) hsp' htr' g1 g2

/-- **The bounds of the objects of a pair of labels in one cell** (tex 4136–4150, 4166–4184, 4230;
(10.2): `‖H‖ ≪ cd|α|`, `‖Δ‖ ≪ c_r d + cd|α|`), `Sat16Mix.GeoNum` with the numbers `geoN`; handed
over. -/
theorem StageMixPre.size_row
    (T : StageMixPre I Fm GD FI Fl hl D Wf ν hνM hνC hL S hS E K Irt lamI lamJ γ bud h Pc lq hlq
      Bq hBq UseFr εb εI Cret lamB Cm Is7 hdw Gd HS Gr) (hιs : Sat11Mix.SecIso I.G)
    (hp : p = dw + 1) (i : Fin T.M.Kp) {j : ℕ}
    (hj : T.jl₀ ≤ j) {ω : unitAreaLocus A} (h : ω ∈ patchHs (T.M.ιp i) (T.M.Hcp i) j)
    (hgv : ω ∈ srcV I FI Fl lab Wst Pc.D (DmL Pc.D lq hlq Bq) (¬ UseFr) (iM I.G.V.N l) j)
    (hB : T.CR.ι j ω ∉ T.Bad) (hR : T.CR.ι j ω ∈ T.CR.Rt) {N : ℕ}
    {w : (ℤ × T.M.𝒜p) × T.CR.𝒜} (hv : T.M.v i N j ω = w.1)
    (hc : T.Cd.lcode w.2 = T.Cd.lcode ((T.PB i).gl w.1.2)) :
    GeoNum (geoN I K T.hd T.C₁ T.cz T.ct T.δα T.Qp.Lq (p + 1) (p * D.L))
      (mixGeo I (atl D Wf) ν hνM hνC lab S (T.Z.toV2 T.Bst) T.hd
        (mvU I (atl D Wf) D.lbl Pc.D (DmL Pc.D lq hlq Bq) T.hd)
        (ZqF D Wf Pc.D (DmL Pc.D lq hlq Bq) T.hd) T.Nf T.ph T.αf T.z0f j
        (lwP (T.PB i).gl w))
      ((mixObjP I (atl D Wf) ν hνM hνC lab S (T.Z.toV2 T.Bst) T.hd
        (mvU I (atl D Wf) D.lbl Pc.D (DmL Pc.D lq hlq Bq) T.hd)
        (ZqF D Wf Pc.D (DmL Pc.D lq hlq Bq) T.hd) T.Nf T.ph T.αf T.SZ).Δ₀ j
        (lwP (T.PB i).gl w))
      ((mixObjP I (atl D Wf) ν hνM hνC lab S (T.Z.toV2 T.Bst) T.hd
        (mvU I (atl D Wf) D.lbl Pc.D (DmL Pc.D lq hlq Bq) T.hd)
        (ZqF D Wf Pc.D (DmL Pc.D lq hlq Bq) T.hd) T.Nf T.ph T.αf T.SZ).φ j
        (lwP (T.PB i).gl w))
      ((mixObjP I (atl D Wf) ν hνM hνC lab S (T.Z.toV2 T.Bst) T.hd
        (mvU I (atl D Wf) D.lbl Pc.D (DmL Pc.D lq hlq Bq) T.hd)
        (ZqF D Wf Pc.D (DmL Pc.D lq hlq Bq) T.hd) T.Nf T.ph T.αf T.SZ).x j
        (lwP (T.PB i).gl w))
      (T.Qp.X₀p w.1.2) (T.Qp.Wrp w.1.2) (T.αf j ((T.PB i).gl w.1.2)) := by
  obtain ⟨⟨m, a'⟩, b⟩ := w
  have hv' : ((0 : ℤ), (T.M.ιp i j ω).1) = (m, a') :=
    (congrFun (v_W0 T.M i N j) ω).symm.trans hv
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hv'
  have hc' := hc.trans (T.lcode_gl hp i j ω h)
  have hg := hgv.1
  have hh : T.CR.ι j ω ∈ PlaqueAtlasT.hitReg (atl D Wf) j :=
    (PlaqueAtlasT.earlyPt_mem_iff (atl D Wf) j ω).2 (((atl D Wf).earlyPt_mem_iff j ω).2 hg.1)
  have L := T.lowPt hj hg.2.1 hh hR (Or.inl hB)
  have hs := T.splLab hp hj hgv hh hR (Or.inl hB)
  have F := srcFr (K := K) (Wf := Wf) T.hd hg hp (αE := T.αE)
    (pin_src (hd := T.hd) hg hp (T.hpinL j _)).1
  obtain ⟨g1, g2, g3, g4, g5⟩ := sameLab (K := K.dc) T.hd hg hp (T.hglS i j ω h)
  have e2 : T.Cd.al (T.CR.ι j ω).1 = T.αf j ((T.PB i).gl (T.M.ιp i j ω).1) := (g4 (T.αE j)).symm
  have e3 : T.Nf ((T.PB i).gl (T.M.ιp i j ω).1) = T.Nf (T.CR.ι j ω).1 := g5 T.NfE
  have e4 : ZqF D Wf Pc.D (DmL Pc.D lq hlq Bq) T.hd ((T.PB i).gl (T.M.ιp i j ω).1) =
    ZqF D Wf Pc.D (DmL Pc.D lq hlq Bq) T.hd (T.CR.ι j ω).1 := g3
  have e5 : T.ph ((T.PB i).gl (T.M.ιp i j ω).1) = T.ph (T.CR.ι j ω).1 := g4 T.phE
  have hj1 : (T.CR.ι j ω).1.1 = j := congrArg Prod.fst (early_eq (D := D) (Wf := Wf) hg.1)
  have key := size_of_lcode (C := T.Cd) (a := (T.CR.ι j ω).1) T.hcz T.hct (fun _ _ => rfl)
    (fun _ _ => rfl) (fun hq => not_not.1 (of_decide_eq_false hq)) T.hna F T.hCsp hs hc' g1 g2
  have hal := T.al_le hp hj hg hh hR (Or.inl hB)
  have hCs := zero_le_one.trans T.hCsp
  have hcz := T.hcz
  rw [hj1, e2, ← e3, ← e4] at key
  rw [e2] at hal
  obtain ⟨-, h2⟩ := pairFacts_src (hd := T.hd) hg hp (T.hglS i j ω h) (T.hpinL j _)
    (T.hspan i j ω h) (T.hrowC i j ω h)
    (mixFt I.G (atl D Wf) T.hd (mvU I (atl D Wf) D.lbl Pc.D (DmL Pc.D lq hlq Bq) T.hd) b)
    (T.Nf ((T.PB i).gl (T.M.ιp i j ω).1)) (dj j * T.αf j ((T.PB i).gl (T.M.ιp i j ω).1))
  have hy : eucl (rowCast I.G T.hd (labRow I.G (atl D Wf) ((T.PB i).gl (T.M.ιp i j ω).1))) ≤
      T.C₁ := by
    rw [h2, eucl_rowCast7]; exact L.rowy
  have hhit := (T.Qp.mem_A.1 h).1
  have hrd : (T.M.ιp i j ω).1 = (j, (T.Qp.R.r (Sat10Inc.secAtJ I.G j ω)).1) := T.Qp.rd_hit hhit
  have hcmp : T.Qp.R.cmp (T.Qp.R.r (Sat10Inc.secAtJ I.G j ω)).1 ∈ I.G.completeC := by
    rw [T.Qp.R.hcmp (Sat10Inc.secAtJ I.G j ω) hg.1.2]; exact hg.1.2
  have hwn : ∀ k, ‖T.Qp.Wrp (T.M.ιp i j ω).1 k‖ = T.Qp.Lq := fun k => by
    have h3 := Wr_inner (D := D) T.hd hιs hg hp (hme := Sat10Inc.measurable_eMix GD hL.meas Pc
      (DmL Pc.D lq hlq Bq) hlq) (hL := T.Qp.hLq) k k
    have h4 : T.Qp.Wrp (T.M.ιp i j ω).1 k = toEn I.G T.hd
        (T.Qp.R.wd (T.Qp.R.r (Sat10Inc.secAtJ I.G j ω)).1 k) := by
      rw [hrd]; exact congrArg (toEn I.G T.hd) (T.Qp.R.dirc_eq hcmp k)
    have h5 : ‖T.Qp.Wrp (T.M.ιp i j ω).1 k‖ ^ 2 = T.Qp.Lq ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, h4]
      exact h3.trans (ite_eq_left rfl)
    exact (sq_eq_sq₀ (norm_nonneg _) T.Qp.hLq.le).1 h5
  have hrow := rowB_le (C := T.C₁) (by rw [← toEn_apply, Sat14Mix.norm_toEn]; exact L.rowx) hwn
    (T.cubeP_mem i j ω h) (T.hrowC i j ω h)
  refine ⟨hal, key.1, key.2.1.trans ?_, hrow, ?_, ?_, ?_, ?_, ?_, key.2.2⟩
  · exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (add_le_add
      (mul_le_mul_of_nonneg_left hal hcz.le) le_rfl) (Nat.cast_nonneg _)) (by positivity)
  · have h6 := (pinBd_src (D := D) (Wf := Wf) T.hd Pc hlq Bq hg hp hgv.2.1 L).up
    rw [← eucl_rowCast7 I.G T.hd] at h6
    refine le_trans (le_of_eq ?_) h6
    show ‖(WithLp.toLp 2 (T.ph ((T.PB i).gl (T.M.ιp i j ω).1)) : En K.d)‖ = _
    rw [e5, ← eucl_eq_norm]
    exact congrArg eucl ((rowCastL I.G T.hd).apply_symm_apply _).symm
  · show ‖(WithLp.toLp 2 (rowCast I.G T.hd _) : En K.d)‖ ≤ _
    rw [← eucl_eq_norm]; exact hy
  · refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (matN_nonneg _)
      ((eucl_nonneg _).trans hy)) fun v => ?_
    exact phi_le g1 hy v
  · refine norm_barM_le (gram_unit (inj_of_colS_sum (inj_of_gram_unit F.gFZ) ?_))
    rw [colS_fromCols, colS_fromCols]
    exact congrArg₂ (· ⊔ ·) g2 (congrArg colS e4)
  · have h7 := base_le (D := D) (Wf := Wf) (Dq := DmL Pc.D lq hlq Bq) T.hd hιs hg
      (hme := Sat10Inc.measurable_eMix GD hL.meas Pc (DmL Pc.D lq hlq Bq) hlq) (hL := T.Qp.hLq)
    have h8 : (T.PB i).gl (T.M.ιp i j ω).1 =
        (j, Sat10Inc.EnlIn.alC (D := D) (T.Qp.R.r (Sat10Inc.secAtJ I.G j ω)).1) :=
      T.Qp.gl_hit HS hp h
    have h9 : T.Qp.X₀p (T.M.ιp i j ω).1 =
        toEn I.G T.hd (T.Qp.R.x₀ (T.Qp.R.r (Sat10Inc.secAtJ I.G j ω)).1) := by
      rw [hrd]; exact congrArg (toEn I.G T.hd) (T.Qp.R.org_eq hcmp)
    have h10 : ‖T.Qp.X₀p (T.M.ιp i j ω).1‖ ≤ T.C₁ + 2 * ((p + 1 : ℕ) * T.Qp.Lq) :=
      le_trans (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => norm_nonneg _)) hrow
    show ‖(WithLp.toLp 2 (coneMatK I.G (atl D Wf) T.hd ((T.PB i).gl (T.M.ιp i j ω).1) *ᵥ
      Fin.cons 1 0) : En K.d)‖ ≤ T.C₁ + 2 * ((p + 1 : ℕ) * T.Qp.Lq) + p * D.L
    rw [h8]
    refine h7.trans (add_le_add_left ?_ _)
    rw [h9] at h10; exact h10

/-- **The representative `q_j` and the flag plane at the rows of a patch** (`Sat16Mix.FlagRow`; tex
4198–4213, 4237–4241) -/
theorem StageMixPre.flagRow
    (T : StageMixPre I Fm GD FI Fl hl D Wf ν hνM hνC hL S hS E K Irt lamI lamJ γ bud h Pc lq hlq
      Bq hBq UseFr εb εI Cret lamB Cm Is7 hdw Gd HS Gr) (hGd : T.GdOK) (hp : p = dw + 1)
    {Ch : LenChart I l} (Λ : LenConst I FI Fl hl T.hd ν Ch) (i : Fin T.M.Kp) {j : ℕ}
    (hj : T.jl₀ ≤ j) {ω : unitAreaLocus A} (hω : ω ∈ patchHs (T.M.ιp i) (T.M.Hcp i) j)
    (hg : ω ∈ srcV I FI Fl lab Wst Pc.D (DmL Pc.D lq hlq Bq) (¬ UseFr) (iM I.G.V.N l) j)
    (hB : T.CR.ι j ω ∉ T.Bad) (hR : T.CR.ι j ω ∈ T.CR.Rt)
    (hc1 : pinC I T.C₁ * T.C₁ ≤ Ch.Cq)
    (hc2 : pairB I * pinC I T.C₁ * (absB I * T.C₁ * T.Z.Cq) ≤ Ch.Cq) (u : ℕ) {N : ℕ}
    {w : (ℤ × T.M.𝒜p) × T.CR.𝒜} (hv : T.M.v i N j ω = w.1) :
    FlagRow (mixSpec I FI Fl hl T.hd Λ lab Pc.D (DmL Pc.D lq hlq Bq) p u)
      (flagJ I FI Fl (l := l) T.hd Λ.Da) (cJK I T.hd l Λ.Da (pinC I T.C₁))
      (pinC I T.C₁ * T.C₁ * (absB I * T.C₁ * T.Z.Cq)) j ω
      (mixGeo I (atl D Wf) ν hνM hνC lab S (T.Z.toV2 T.Bst) T.hd
        (mvU I (atl D Wf) D.lbl Pc.D (DmL Pc.D lq hlq Bq) T.hd)
        (ZqF D Wf Pc.D (DmL Pc.D lq hlq Bq) T.hd) T.Nf T.ph T.αf T.z0f j
        (lwP (T.PB i).gl w)) := by
  obtain ⟨⟨m, a'⟩, b⟩ := w
  have hv' : ((0 : ℤ), (T.M.ιp i j ω).1) = (m, a') :=
    (congrFun (v_W0 T.M i N j) ω).symm.trans hv
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hv'
  obtain ⟨h1, -⟩ := pairFacts_src (hd := T.hd) hg.1 hp (T.hglS i j ω hω) (T.hpinL j _)
    (T.hspan i j ω hω) (T.hrowC i j ω hω)
    (mixFt I.G (atl D Wf) T.hd (mvU I (atl D Wf) D.lbl Pc.D (DmL Pc.D lq hlq Bq) T.hd) b)
    (T.Nf ((T.PB i).gl (T.M.ιp i j ω).1)) (dj j * T.αf j ((T.PB i).gl (T.M.ιp i j ω).1))
  obtain ⟨-, -, -, g4, -⟩ := sameLab T.hd hg.1 hp (T.hglS i j ω hω)
  have hh : T.CR.ι j ω ∈ PlaqueAtlasT.hitReg (atl D Wf) j :=
    (PlaqueAtlasT.earlyPt_mem_iff (atl D Wf) j ω).2 (((atl D Wf).earlyPt_mem_iff j ω).2 hg.1.1)
  have hθ : I.qnPin FI Fl hl j ω ≤ T.Z.Cq := by
    have h2 : T.Z.qn j (PlaqueAtlasT.toZero (atl D Wf) j (PlaqueAtlasT.earlyPt (atl D Wf) j ω)) ≤
        T.Z.Cq := hR.1
    rwa [PlaqueAtlasT.toZero_earlyPt (atl D Wf) j ω hh, hGd.2] at h2
  refine flagRow_src (D := D) (Wf := Wf) Pc hlq Bq T.hd Λ p u hg hp
    (T.lowPt hj hg.1.2.1 hh hR (Or.inl hB)) hθ hc1 hc2 rfl
    (congrArg (WithLp.toLp 2) (g4 T.phE)) ?_
  rw [← T.hrowC i j ω hω]
  exact h1.hip _ (Submodule.add_mem _ h1.hx₀ (Submodule.sum_mem _ fun k _ =>
    Submodule.smul_mem _ _ (h1.hw k)))

/-- **The plane `Ê_ℓ` of the rows of a pair of labels** (tex 4283–4288, 4138;
`Sat16Mix.exists_Eh`): one plane in `D̃` for all rows, with the slope bound `ehK` of
the compact restriction -/
theorem StageMixPre.exists_plane
    (T : StageMixPre I Fm GD FI Fl hl D Wf ν hνM hνC hL S hS E K Irt lamI lamJ γ bud h Pc lq hlq
      Bq hBq UseFr εb εI Cret lamB Cm Is7 hdw Gd HS Gr) (hp : p = dw + 1)
    {Ch : LenChart I l} (Λ : LenConst I FI Fl hl T.hd ν Ch) (i : Fin T.M.Kp) {j : ℕ}
    (hj : T.jl₀ ≤ j) (u : ℕ) {N : ℕ} {w : (ℤ × T.M.𝒜p) × T.CR.𝒜} {Q : Set (unitAreaLocus A)}
    (hne : Q.Nonempty) (hQ : ∀ ω ∈ Q, ω ∈ patchHs (T.M.ιp i) (T.M.Hcp i) j ∧
      ω ∈ srcV I FI Fl lab Wst Pc.D (DmL Pc.D lq hlq Bq) (¬ UseFr) (iM I.G.V.N l) j ∧
      T.M.v i N j ω = w.1 ∧ T.CR.ι j ω ∉ T.Bad ∧ T.CR.ι j ω ∈ T.CR.Rt) :
    0 ≤ ehK T.C₁ ∧ ∃ Eh ≤ (mixGeo I (atl D Wf) ν hνM hνC lab S (T.Z.toV2 T.Bst) T.hd
        (mvU I (atl D Wf) D.lbl Pc.D (DmL Pc.D lq hlq Bq) T.hd)
        (ZqF D Wf Pc.D (DmL Pc.D lq hlq Bq) T.hd) T.Nf T.ph T.αf T.z0f j
        (lwP (T.PB i).gl w)).Dp,
      (∀ ω ∈ Q, (mixSpec I FI Fl hl T.hd Λ lab Pc.D (DmL Pc.D lq hlq Bq) p u).IsE j ω Eh) ∧
        ∀ e ∈ Eh, ∀ k ∈ (mixGeo I (atl D Wf) ν hνM hνC lab S (T.Z.toV2 T.Bst) T.hd
          (mvU I (atl D Wf) D.lbl Pc.D (DmL Pc.D lq hlq Bq) T.hd)
          (ZqF D Wf Pc.D (DmL Pc.D lq hlq Bq) T.hd) T.Nf T.ph T.αf T.z0f j
          (lwP (T.PB i).gl w)).rad, ‖e‖ ≤ ehK T.C₁ * ‖e + k‖ := by
  obtain ⟨⟨m, a'⟩, b⟩ := w
  obtain ⟨ω₀, h₀⟩ := id hne
  have key : ∀ ω ∈ Q, m = 0 ∧ (T.M.ιp i j ω).1 = a' := fun ω hω => by
    have h1 := (congrFun (v_W0 T.M i N j) ω).symm.trans (hQ ω hω).2.2.1
    exact ⟨(congrArg Prod.fst h1).symm, congrArg Prod.snd h1⟩
  obtain ⟨rfl, rfl⟩ := key ω₀ h₀
  refine exists_Eh (top := ¬ UseFr) (hd := T.hd) hp Λ p u (T.hspan i j ω₀ (hQ ω₀ h₀).1) (C := T.C₁)
      hne
    (fun ω hω => ?_) rfl rfl
  obtain ⟨h1, h2, -, h4, h5⟩ := hQ ω hω
  have e := (key ω hω).2
  have hh : T.CR.ι j ω ∈ PlaqueAtlasT.hitReg (atl D Wf) j :=
    (PlaqueAtlasT.earlyPt_mem_iff (atl D Wf) j ω).2 (((atl D Wf).earlyPt_mem_iff j ω).2 h2.1.1)
  have hs := T.hglS i j ω h1
  have hr := T.hrowC i j ω h1
  rw [e] at hs hr
  exact ⟨h2, hs, ⟨_, hr⟩, T.lowPt hj h2.1.2.1 hh h5 (Or.inl h4)⟩

/-- **The generator `[p̂]_{D̄}` of the graph tests at the rows of a patch is bounded below** (tex
4326–4331; `Sat16Mix.gen_src`) -/
theorem StageMixPre.gen_row
    (T : StageMixPre I Fm GD FI Fl hl D Wf ν hνM hνC hL S hS E K Irt lamI lamJ γ bud h Pc lq hlq
      Bq hBq UseFr εb εI Cret lamB Cm Is7 hdw Gd HS Gr) (hp : p = dw + 1) (i : Fin T.M.Kp) {j : ℕ}
    (hj : T.jl₀ ≤ j) {ω : unitAreaLocus A} (hω : ω ∈ patchHs (T.M.ιp i) (T.M.Hcp i) j)
    (hg : ω ∈ srcV I FI Fl lab Wst Pc.D (DmL Pc.D lq hlq Bq) (¬ UseFr) (iM I.G.V.N l) j)
    (hB : T.CR.ι j ω ∉ T.Bad) (hR : T.CR.ι j ω ∈ T.CR.Rt) {N : ℕ}
    {w : (ℤ × T.M.𝒜p) × T.CR.𝒜} (hv : T.M.v i N j ω = w.1) :
    0 < (genK I (pinC I T.C₁) T.C₁)⁻¹ ∧ (genK I (pinC I T.C₁) T.C₁)⁻¹ ≤
      ‖(mixObjP I (atl D Wf) ν hνM hνC lab S (T.Z.toV2 T.Bst) T.hd
        (mvU I (atl D Wf) D.lbl Pc.D (DmL Pc.D lq hlq Bq) T.hd)
        (ZqF D Wf Pc.D (DmL Pc.D lq hlq Bq) T.hd) T.Nf T.ph T.αf T.SZ).g j
          (lwP (T.PB i).gl w)‖ := by
  obtain ⟨⟨m, a'⟩, b⟩ := w
  have hv' : ((0 : ℤ), (T.M.ιp i j ω).1) = (m, a') :=
    (congrFun (v_W0 T.M i N j) ω).symm.trans hv
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hv'
  have hh : T.CR.ι j ω ∈ PlaqueAtlasT.hitReg (atl D Wf) j :=
    (PlaqueAtlasT.earlyPt_mem_iff (atl D Wf) j ω).2 (((atl D Wf).earlyPt_mem_iff j ω).2 hg.1.1)
  exact gen_src (D := D) (Wf := Wf) Pc hlq Bq T.hd hg hp (T.lowPt hj hg.1.2.1 hh hR (Or.inl hB))
    ((T.al_le hp hj hg.1 hh hR (Or.inl hB)).trans T.hδα.2) (T.hglS i j ω hω)

/-- **The coordinates of `D̃` in the cube of a label of a patch are bounded** (tex 2937–2950,
3470–3471, 4279; `Sat16Mix.basis_abs`) -/
theorem StageMixV25L.basis_row
    (T : StageMixV25L I Fm GD FI Fl hl D Wf ν hνM hνC hL S hS E K Irt lamI lamJ γ bud h Pc lq hlq
      Bq hBq UseFr εb εI Cret lamB Cm Is7 hdw Gd HS Gr) (hιs : Sat11Mix.SecIso I.G)
    (hp : p = dw + 1) (i : Fin T.M.Kp) {j : ℕ}
    (hj : T.jl₀ ≤ j) {ω : unitAreaLocus A} (hω : ω ∈ patchHs (T.M.ιp i) (T.M.Hcp i) j)
    (hg : ω ∈ srcV I FI Fl lab Wst Pc.D (DmL Pc.D lq hlq Bq) (¬ UseFr) (iM I.G.V.N l) j)
    (hB : T.CR.ι j ω ∉ T.Bad) (hR : T.CR.ι j ω ∈ T.CR.Rt) {N : ℕ}
    {w : (ℤ × T.M.𝒜p) × T.CR.𝒜} (hv : T.M.v i N j ω = w.1) :
    (∀ v ∈ (mixGeo I (atl D Wf) ν hνM hνC lab S (T.Z.toV2 T.Bst) T.hd
        (mvU I (atl D Wf) D.lbl Pc.D (DmL Pc.D lq hlq Bq) T.hd)
        (ZqF D Wf Pc.D (DmL Pc.D lq hlq Bq) T.hd) T.Nf T.ph T.αf T.z0f j
        (lwP (T.PB i).gl w)).Dp, ∃ (a₀ : ℝ) (a : Fin (p + 1) → ℝ),
      v = a₀ • T.Qp.X₀p w.1.2 + ∑ k, a k • T.Qp.Wrp w.1.2 k ∧ |a₀| + ∑ k, |a k| ≤
        cubK ‖omCLM (omK I.G T.hd)‖ T.C₁ T.Qp.Lq (p + 1) * ‖v‖) ∧
    ∀ v ∈ (rowSet D Wf Pc.D (DmL Pc.D lq hlq Bq) T.hd (lwP (T.PB i).gl w).1.2).Dp,
      ∃ (a₀ : ℝ) (a : Fin (p + 1) → ℝ),
      v = a₀ • T.Qp.X₀p w.1.2 + ∑ k, a k • T.Qp.Wrp w.1.2 k ∧ |a₀| + ∑ k, |a k| ≤
        cubK ‖omCLM (omK I.G T.hd)‖ T.C₁ T.Qp.Lq (p + 1) * ‖v‖ := by
  obtain ⟨⟨m, a'⟩, b⟩ := w
  have hv' : ((0 : ℤ), (T.M.ιp i j ω).1) = (m, a') :=
    (congrFun (v_W0 T.M i N j) ω).symm.trans hv
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hv'
  have hh : T.CR.ι j ω ∈ PlaqueAtlasT.hitReg (atl D Wf) j :=
    (PlaqueAtlasT.earlyPt_mem_iff (atl D Wf) j ω).2 (((atl D Wf).earlyPt_mem_iff j ω).2 hg.1.1)
  have L := T.lowPt hj hg.1.2.1 hh hR (Or.inl hB)
  obtain ⟨h1, h2⟩ := pairFacts_src (hd := T.hd) hg.1 hp (T.hglS i j ω hω) (T.hpinL j _)
    (T.hspan i j ω hω) (T.hrowC i j ω hω)
    (mixFt I.G (atl D Wf) T.hd (mvU I (atl D Wf) D.lbl Pc.D (DmL Pc.D lq hlq Bq) T.hd) b)
    (T.Nf ((T.PB i).gl (T.M.ιp i j ω).1)) (dj j * T.αf j ((T.PB i).gl (T.M.ιp i j ω).1))
  have hhit := (T.Qp.mem_A.1 hω).1
  have hrd : (T.M.ιp i j ω).1 = (j, (T.Qp.R.r (Sat10Inc.secAtJ I.G j ω)).1) := T.Qp.rd_hit hhit
  have hcmp : T.Qp.R.cmp (T.Qp.R.r (Sat10Inc.secAtJ I.G j ω)).1 ∈ I.G.completeC := by
    rw [T.Qp.R.hcmp (Sat10Inc.secAtJ I.G j ω) hg.1.1.2]; exact hg.1.1.2
  have hin : ∀ k k', inner ℝ (T.Qp.Wrp (T.M.ιp i j ω).1 k) (T.Qp.Wrp (T.M.ιp i j ω).1 k') =
      if k = k' then T.Qp.Lq ^ 2 else 0 := fun k k' => by
    have h3 := Wr_inner (D := D) T.hd hιs hg.1 hp (hme := Sat10Inc.measurable_eMix GD hL.meas Pc
      (DmL Pc.D lq hlq Bq) hlq) (hL := T.Qp.hLq) k k'
    have h4 : ∀ k, T.Qp.Wrp (T.M.ιp i j ω).1 k = toEn I.G T.hd
        (T.Qp.R.wd (T.Qp.R.r (Sat10Inc.secAtJ I.G j ω)).1 k) := fun k => by
      rw [hrd]; exact congrArg (toEn I.G T.hd) (T.Qp.R.dirc_eq hcmp k)
    rw [h4, h4]; exact h3
  have key : ∀ v ∈ colS (mixFt I.G (atl D Wf) T.hd (mvU I (atl D Wf) D.lbl Pc.D
      (DmL Pc.D lq hlq Bq) T.hd) ((T.PB i).gl (T.M.ιp i j ω).1)),
      ∃ (a₀ : ℝ) (a : Fin (p + 1) → ℝ), v = a₀ • T.Qp.X₀p (T.M.ιp i j ω).1 +
        ∑ k, a k • T.Qp.Wrp (T.M.ιp i j ω).1 k ∧ |a₀| + ∑ k, |a k| ≤
          cubK ‖omCLM (omK I.G T.hd)‖ T.C₁ T.Qp.Lq (p + 1) * ‖v‖ := fun v hv0 => by
    refine basis_abs (y := toEn I.G T.hd (rows I.G j ω).2) (x := toEn I.G T.hd (rows I.G j ω).1)
      T.Qp.hLq le_rfl hin ?_ (fun k => ?_) ?_ ?_ (T.cubeP_mem i j ω hω) (T.hrowC i j ω hω) ?_
    · have := h1.hx₀y
      rw [← h2]; exact this
    · have := h1.hwy k
      rw [← h2]; exact this
    · rw [Sat14Mix.norm_toEn]; exact L.rowy
    · rw [Sat14Mix.norm_toEn]; exact L.rowx
    · rw [(T.hspan i j ω hω).1]; exact hv0
  exact ⟨key, key⟩

/-- **The first direction of the cube of a label of a patch is `y`** (tex 4865, 4377–4394;
`Sat16Mix.first_dir`). `hFA` holds for the constructed atlas (`Sat16Mix.firstAt_atlas`)
-/
theorem StageMixPre.first_row
    (T : StageMixPre I Fm GD FI Fl hl D Wf ν hνM hνC hL S hS E K Irt lamI lamJ γ bud h Pc lq hlq
      Bq hBq UseFr εb εI Cret lamB Cm Is7 hdw Gd HS Gr) (hFA : FirstAt D)
    (hp : p = dw + 1) (i : Fin T.M.Kp) {j : ℕ}
    {ω : unitAreaLocus A} (hω : ω ∈ patchHs (T.M.ιp i) (T.M.Hcp i) j)
    (hg : ω ∈ srcV I FI Fl lab Wst Pc.D (DmL Pc.D lq hlq Bq) (¬ UseFr) (iM I.G.V.N l) j) {N : ℕ}
    {w : (ℤ × T.M.𝒜p) × T.CR.𝒜} (hv : T.M.v i N j ω = w.1) :
    ∃ c : ℝ, T.Qp.Wrp w.1.2 0 = c • (mixGeo I (atl D Wf) ν hνM hνC lab S (T.Z.toV2 T.Bst) T.hd
        (mvU I (atl D Wf) D.lbl Pc.D (DmL Pc.D lq hlq Bq) T.hd)
        (ZqF D Wf Pc.D (DmL Pc.D lq hlq Bq) T.hd) T.Nf T.ph T.αf T.z0f j
        (lwP (T.PB i).gl w)).y := by
  obtain ⟨⟨m, a'⟩, b⟩ := w
  have hv' : ((0 : ℤ), (T.M.ιp i j ω).1) = (m, a') :=
    (congrFun (v_W0 T.M i N j) ω).symm.trans hv
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hv'
  obtain ⟨-, h2⟩ := pairFacts_src (hd := T.hd) hg.1 hp (T.hglS i j ω hω) (T.hpinL j _)
    (T.hspan i j ω hω) (T.hrowC i j ω hω)
    (mixFt I.G (atl D Wf) T.hd (mvU I (atl D Wf) D.lbl Pc.D (DmL Pc.D lq hlq Bq) T.hd) b)
    (T.Nf ((T.PB i).gl (T.M.ιp i j ω).1)) (dj j * T.αf j ((T.PB i).gl (T.M.ιp i j ω).1))
  have hrd : (T.M.ιp i j ω).1 = (j, (T.Qp.R.r (Sat10Inc.secAtJ I.G j ω)).1) :=
    T.Qp.rd_hit (T.Qp.mem_A.1 hω).1
  have hcmp : T.Qp.R.cmp (T.Qp.R.r (Sat10Inc.secAtJ I.G j ω)).1 ∈ I.G.completeC := by
    rw [T.Qp.R.hcmp (Sat10Inc.secAtJ I.G j ω) hg.1.1.2]; exact hg.1.1.2
  obtain ⟨c, hc⟩ := first_dir (D := D) hFA T.hd hg hp (hme := Sat10Inc.measurable_eMix GD hL.meas Pc
    (DmL Pc.D lq hlq Bq) hlq) (hL := T.Qp.hLq)
  refine ⟨c, ?_⟩
  have h4 : T.Qp.Wrp (T.M.ιp i j ω).1 0 = toEn I.G T.hd
      (T.Qp.R.wd (T.Qp.R.r (Sat10Inc.secAtJ I.G j ω)).1 0) := by
    rw [hrd]; exact congrArg (toEn I.G T.hd) (T.Qp.R.dirc_eq hcmp 0)
  refine h4.trans (hc.trans ?_)
  rw [← h2]
  rfl

/-- **"We work at late retained hits, where `|α|` is arbitrarily small"** (tex 4149–4150): the
smallness of `|α|` at the late visits, handed over (proved at the top from
`Sat16Mix.exists_lowV_mass`) -/
def SmallAl (I : StratumInputs 𝔐 μ) (ν : Measure (unitAreaLocus A)) [IsFiniteMeasure ν]
    (lab : unitAreaLocus A → Measure (unitAreaLocus A)) (S : Set (Measure (unitAreaLocus A)))
    {dw dq dq' : ℕ} (Dl : Lbl I → I.CoordData dw dq) (Dq : ∀ η, CDQ.CoordDataQ (Dl η) dq') : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ ε : ℝ≥0∞, 0 < ε → ∃ j₁ : ℕ, ∀ j, j₁ ≤ j → stageMeas ν lab S
    {ω | ¬ eucl (Sat13Com.hatV lab Dl Dq (Sat10Inc.secAtJ I.G j ω)) ≤ δ} ≤ ε

/-- the smallness of `|α|` from the compact restriction of the bounds (tex 4144–4150;
`Sat16Mix.LowV`, `Sat16Mix.exists_lowV_mass`) -/
theorem smallAl_of_lowV {I : StratumInputs 𝔐 μ} {ν : Measure (unitAreaLocus A)} [IsFiniteMeasure ν]
    {lab : unitAreaLocus A → Measure (unitAreaLocus A)} {S : Set (Measure (unitAreaLocus A))}
    {dw dq dq' : ℕ} {Dl : Lbl I → I.CoordData dw dq} {Dq : ∀ η, CDQ.CoordDataQ (Dl η) dq'}
    {FI : FlatInputs I.G}
    {Fl : ∀ k, k ≤ I.G.V.N - 2 → Cover.FlatBundle FI 0 → Cover.FlatBundle.bSub FI k} {k : ℕ}
    (H : ∀ ε : ℝ≥0∞, ε ≠ 0 → ∃ (L : Set I.G.Mt) (Cl : ℝ), IsCompact L ∧ 0 ≤ Cl ∧
      ∀ δ : ℝ, 0 < δ → ∃ j₁ : ℕ, ∀ j, j₁ ≤ j → stageMeas ν lab S
        {ω | ¬ Sat16Mix.LowV I FI Fl k lab Dl Dq L Cl δ j ω} ≤ ε) :
    SmallAl I ν lab S Dl Dq := fun δ hδ ε hε => by
  obtain ⟨L, Cl, -, -, h⟩ := H ε hε.ne'
  obtain ⟨j₁, h1⟩ := h δ hδ
  exact ⟨j₁, fun j hj => (measure_mono fun ω hω =>
    mt (fun h2 : Sat16Mix.LowV I FI Fl k lab Dl Dq L Cl δ j ω => h2.al) hω).trans (h1 j hj)⟩

/-- **The bounds of the row test at the rows of a patch** (tex 4343–4354; `Sat17Mix.RowBds`) -/
theorem StageMixV25L.rowBds_row
    (T : StageMixV25L I Fm GD FI Fl hl D Wf ν hνM hνC hL S hS E K Irt lamI lamJ γ bud h Pc lq hlq
      Bq hBq UseFr εb εI Cret lamB Cm Is7 hdw Gd HS Gr) (hιs : Sat11Mix.SecIso I.G)
    (hp : p = dw + 1) (i : Fin T.M.Kp) {j : ℕ}
    (hj : T.jl₀ ≤ j) {ω : unitAreaLocus A} (h : ω ∈ patchHs (T.M.ιp i) (T.M.Hcp i) j)
    (hgv : ω ∈ srcV I FI Fl lab Wst Pc.D (DmL Pc.D lq hlq Bq) (¬ UseFr) (iM I.G.V.N l) j)
    (hB : T.CR.ι j ω ∉ T.Bad) (hR : T.CR.ι j ω ∈ T.CR.Rt) {N : ℕ}
    {w : (ℤ × T.M.𝒜p) × T.CR.𝒜} (hv : T.M.v i N j ω = w.1)
    (hΦ : T.M.Φp i N j (ω, w.2) ∉ T.Bad) (hP : (ω, w.2) ∈ prSet T.Qp i N j)
    (hc : T.Cd.lcode w.2 = T.Cd.lcode ((T.PB i).gl w.1.2)) :
    RowBds (T.C₁ + 2 * ((p + 1 : ℕ) * T.Qp.Lq)) T.C₁ (max T.y'B 0) (matN (omK I.G (K := K.dc) T.hd)
        * T.C₁)
      (2 * pinC I T.C₁)
      (1 + ‖omCLM (omK I.G T.hd)‖ * (T.C₁ + 2 * ((p + 1 : ℕ) * T.Qp.Lq)) * T.C₁)
      (T.Qp.X₀p w.1.2) ((mixObjP I (atl D Wf) ν hνM hνC lab S (T.Z.toV2 T.Bst) T.hd
        (mvU I (atl D Wf) D.lbl Pc.D (DmL Pc.D lq hlq Bq) T.hd)
        (ZqF D Wf Pc.D (DmL Pc.D lq hlq Bq) T.hd) T.Nf T.ph T.αf T.SZ).yr (lwP (T.PB i).gl w).1.2)
      ((mixObjP I (atl D Wf) ν hνM hνC lab S (T.Z.toV2 T.Bst) T.hd
        (mvU I (atl D Wf) D.lbl Pc.D (DmL Pc.D lq hlq Bq) T.hd)
        (ZqF D Wf Pc.D (DmL Pc.D lq hlq Bq) T.hd) T.Nf T.ph T.αf T.SZ).yr (lwP (T.PB i).gl w).2)
            ((mixObjP I (atl D Wf) ν hνM hνC lab S (T.Z.toV2 T.Bst) T.hd
        (mvU I (atl D Wf) D.lbl Pc.D (DmL Pc.D lq hlq Bq) T.hd)
        (ZqF D Wf Pc.D (DmL Pc.D lq hlq Bq) T.hd) T.Nf T.ph T.αf T.SZ).φ j (lwP (T.PB i).gl w))
      ((mixObjP I (atl D Wf) ν hνM hνC lab S (T.Z.toV2 T.Bst) T.hd
        (mvU I (atl D Wf) D.lbl Pc.D (DmL Pc.D lq hlq Bq) T.hd)
        (ZqF D Wf Pc.D (DmL Pc.D lq hlq Bq) T.hd) T.Nf T.ph T.αf T.SZ).g j (lwP (T.PB i).gl w))
      (rowSet D Wf Pc.D (DmL Pc.D lq hlq Bq) T.hd (lwP (T.PB i).gl w).1.2).z₀
      ((rowSet D Wf Pc.D (DmL Pc.D lq hlq Bq) T.hd (lwP (T.PB i).gl w).1.2).mx
        ((mixObjP I (atl D Wf) ν hνM hνC lab S (T.Z.toV2 T.Bst) T.hd
        (mvU I (atl D Wf) D.lbl Pc.D (DmL Pc.D lq hlq Bq) T.hd)
        (ZqF D Wf Pc.D (DmL Pc.D lq hlq Bq) T.hd) T.Nf T.ph T.αf T.SZ).yr (lwP (T.PB i).gl w).1.2)
            (T.Qp.X₀p w.1.2))
      ((mixObjP I (atl D Wf) ν hνM hνC lab S (T.Z.toV2 T.Bst) T.hd
        (mvU I (atl D Wf) D.lbl Pc.D (DmL Pc.D lq hlq Bq) T.hd)
        (ZqF D Wf Pc.D (DmL Pc.D lq hlq Bq) T.hd) T.Nf T.ph T.αf T.SZ).α j (lwP (T.PB i).gl w).1.2)
            := by
  have hz := T.size_row hιs hp i hj h hgv hB hR hv hc
  obtain ⟨⟨m, a'⟩, b⟩ := w
  have hv' : ((0 : ℤ), (T.M.ιp i j ω).1) = (m, a') :=
    (congrFun (v_W0 T.M i N j) ω).symm.trans hv
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hv'
  obtain ⟨h1, h2⟩ := pairFacts_src (hd := T.hd) hgv.1 hp (T.hglS i j ω h) (T.hpinL j _)
    (T.hspan i j ω h) (T.hrowC i j ω h)
    (mixFt I.G (atl D Wf) T.hd (mvU I (atl D Wf) D.lbl Pc.D (DmL Pc.D lq hlq Bq) T.hd) b)
    (T.Nf ((T.PB i).gl (T.M.ιp i j ω).1)) (dj j * T.αf j ((T.PB i).gl (T.M.ιp i j ω).1))
  have hx : ‖T.Qp.X₀p (T.M.ιp i j ω).1‖ ≤ T.C₁ + 2 * ((p + 1 : ℕ) * T.Qp.Lq) :=
    le_trans (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => norm_nonneg _)) hz.row
  have hcmp : D.cmpOf ((T.PB i).gl (T.M.ιp i j ω).1).2 ∈ I.G.completeC :=
    (T.hglS i j ω h).cmp ▸ (labGeo_early (D := D) (Wf := Wf) hgv.1 hp).2
  have hM := norm_M_sub D Wf Pc hlq Bq T.hd j _ hcmp
  have hK := h1.hK
  refine ⟨hx, hz.y, ?_, hz.phi, ?_, ?_⟩
  · have h3 := T.hyBad _ hΦ
    have h4 : labRow I.G (atl D Wf) (T.M.Φp i N j (ω, b)).1 = labRow I.G (atl D Wf) b :=
      row_prSet hP
    rw [h4] at h3
    exact ((eucl_eq_norm _).symm.trans_le h3).trans (le_max_left _ _)
  · have F := mixGeo_facts I (atl D Wf) ν hνM hνC lab S (T.Z.toV2 T.Bst) T.hd
      (mvU I (atl D Wf) D.lbl Pc.D (DmL Pc.D lq hlq Bq) T.hd)
      (ZqF D Wf Pc.D (DmL Pc.D lq hlq Bq) T.hd) T.Nf T.ph T.αf T.SZ T.z0f j
      (lwP (T.PB i).gl ((0, (T.M.ιp i j ω).1), b))
    rw [F.hg]
    exact (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul hz.br hz.pv (norm_nonneg _) zero_le_two)
  · refine norm_mx_sub _ _ _ (fun v => ?_) le_rfl hx hz.y (hM.le.trans (le_abs_self _))
    have h5 : (WithLp.toLp 2 (T.z0f ((T.PB i).gl (T.M.ιp i j ω).1)) : En K.d) ∈
        (mixGeo I (atl D Wf) ν hνM hνC lab S (T.Z.toV2 T.Bst) T.hd
          (mvU I (atl D Wf) D.lbl Pc.D (DmL Pc.D lq hlq Bq) T.hd)
          (ZqF D Wf Pc.D (DmL Pc.D lq hlq Bq) T.hd) T.Nf T.ph T.αf T.z0f j
          (lwP (T.PB i).gl ((0, (T.M.ιp i j ω).1), b))).rad :=
      hK.le (Submodule.mem_sup_right (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _)))
    exact PairGeo.mem_rad.1 h5 v

set_option maxHeartbeats 800000 in
/-- **The averaged conclusion of Lemma 10.2 for the patches of the stage** (tex 4333–4404), from the
row data `FcP` (`Sat8Mix.MixFcChoiceR.toFlatFcV`) and Lemma 8.5 for the patch
(`StageMixV25L.hdomP`). -/
theorem StageMixV25L.exists_flatFc
    (T : StageMixV25L I Fm GD FI Fl hl D Wf ν hνM hνC hL S hS E K Irt lamI lamJ γ bud h Pc lq hlq
      Bq hBq UseFr εb εI Cret lamB Cm Is7 hdw Gd HS Gr)
    (hLen : ∀ {K : DiscreteConstants} (hd : K.d = I.G.V.dV) (Ch : LenChart I l),
      Nonempty (LenConst I FI Fl hl hd ν Ch))
    (hGrow : Nonempty (GrowC I FI Fl hl ν)) (hιs : Sat11Mix.SecIso I.G) (hFA : FirstAt D)
    (hAl : SmallAl I ν lab S Pc.D (DmL Pc.D lq hlq Bq)) (hGd : T.GdOK) (hp : p = dw + 1) (jl : ℕ)
    (hjl : T.jl₀ ≤ jl) (i : Fin T.M.Kp) :
    ∃ F : FlatFcV (stageMeas ν lab S)
      (fun _ j => patchHs (T.M.ιp i) (T.M.Hcp i) j) (T.M.v i)
      (T.M.measurable_v (fun _ => measurable_const) i)
      (T.M.κp i) p (T.cubeP i) (T.OKp i) (T.GOKp i) (max T.Z.j₀ jl)
      (srcPart T.CR.ι (T.M.Φp i) T.Bad T.CR.Rt) (badS T.Bad),
      F.εret + (F.sG + F.sR) ≤ T.εFp i := by
  obtain ⟨GM, Ch, Ct, hLift, ⟨hc1, hc2⟩, hD⟩ := T.FcP i
  obtain ⟨Gc⟩ := hGrow
  obtain ⟨Λ⟩ := hLen T.hd (Ch.chart l)
  obtain ⟨A, hst⟩ := hD Λ Gc
  have hC₁ : 0 ≤ T.C₁ := lowC_nonneg I T.Lo T.Cl
  have hCs := zero_le_one.trans T.hCsp
  have hcz := T.hcz.le
  have hct := T.hct.le
  have hδα := T.hδα.1
  have hLq := T.Qp.hLq
  have hDL := D.hL
  have hpin := pinC_nonneg (I := I) T.C₁
  have hom := matN_nonneg (omK I.G (K := K.dc) T.hd)
  have hsz : 0 ≤ (geoN I K T.hd T.C₁ T.cz T.ct T.δα T.Qp.Lq (p + 1) (p * D.L)).sz := by
    show 0 ≤ 2 * splC I T.C₁ * (K.d * T.cz); positivity
  have hstn : 0 ≤ (geoN I K T.hd T.C₁ T.cz T.ct T.δα T.Qp.Lq (p + 1) (p * D.L)).st := by
    show 0 ≤ 2 * splC I T.C₁ * (K.d * (T.cz * T.δα + T.ct)); positivity
  have hrB : 0 ≤ (geoN I K T.hd T.C₁ T.cz T.ct T.δα T.Qp.Lq (p + 1) (p * D.L)).rB := by
    show 0 ≤ T.C₁ + 2 * ((p + 1 : ℕ) * T.Qp.Lq); positivity
  have hxB : 0 ≤ (geoN I K T.hd T.C₁ T.cz T.ct T.δα T.Qp.Lq (p + 1) (p * D.L)).xB := by
    show 0 ≤ T.C₁ + 2 * ((p + 1 : ℕ) * T.Qp.Lq) + p * D.L; positivity
  have hfB : 0 ≤ (geoN I K T.hd T.C₁ T.cz T.ct T.δα T.Qp.Lq (p + 1) (p * D.L)).fB :=
    mul_nonneg hom hC₁
  have hg₀ : 0 < (genK I (pinC I (lowC I T.Lo T.Cl)) (lowC I T.Lo T.Cl))⁻¹ :=
    inv_pos.2 (genK_pos I hpin hC₁)
  obtain ⟨hσ, hσc, hσcr, hCu0, hCw0⟩ := T.hTn.spec (by rw [T.hτ]; exact Real.exp_pos _) hg₀
    (norm_nonneg (omCLM (omK (K := K.dc) I.G T.hd))) hfB hxB hsz hstn hrB
  have hz1 : ∀ a, ‖(WithLp.toLp 2 (T.z0f a) : En K.d)‖ ≤ 1 := fun a => by
    rw [← eucl_eq_norm]
    exact (eucl_rowCast7 I.G T.hd _).trans_le (Sat11Mix.eucl_unitS_smul_le _)
  have hαm : Measurable fun y : (ℕ × (atl D Wf).𝒜) × (Fin p → ℝ) =>
      ofC D Wf Pc.D (αS Pc lq 0) y.1 :=
    (measurable_ofC D Wf Pc (measurable_αS Pc GD hlq 0)).comp measurable_fst
  have hsmA : ∀ δ : ℝ, 0 < δ → ∀ ε : ℝ≥0∞, 0 < ε → ∃ j₁ : ℕ, ∀ j, j₁ ≤ j → stageMeas ν lab S
      {ω | ¬ |ofC D Wf Pc.D (αS Pc lq 0) (T.CR.ι j ω).1| ≤ δ} ≤ ε := by
    intro δ hδ ε hε
    obtain ⟨j₁, h⟩ := hAl δ hδ ε hε
    refine ⟨j₁, fun j hj => (measure_mono_ae ?_).trans (h j hj)⟩
    filter_upwards [ae_stageMeas_of_ae ν HS.hGd1, ae_stageMeas_lab_mem ν hL.meas hS]
      with ω h1 h2 h3 h4
    refine h3 ?_
    have h5 : ofC D Wf Pc.D (αS Pc lq 0) (T.CR.ι j ω).1 =
        eucl (Sat13Com.hatV lab Pc.D (DmL Pc.D lq hlq Bq) (Sat10Inc.secAtJ I.G j ω)) :=
      αS_src (Wf := Wf) Pc hlq Bq (hGd.1 ω (h1 h2) j).1 hp 0
    show |_| ≤ _
    rw [h5, abs_of_nonneg (eucl_nonneg _)]
    exact h4
  -- the numbers of the forecast are chosen
  -- the objects are read from the steps, before the bounds are elaborated
  have hF := fun
      a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24
      a25 a26 a27 a28 a29 a30 a31 a32 a33 a34 a35 a36 a37 a38 =>
    mixFcChoiceQ_of_steps
    (σ := sigT T.Tp (geoN I K T.hd T.C₁ T.cz T.ct T.δα T.Qp.Lq (p + 1) (p * D.L)))
    (g₀ := (genK I (pinC I (lowC I T.Lo T.Cl)) (lowC I T.Lo T.Cl))⁻¹) (cJf := cJK I T.hd l Λ.Da
        (pinC I T.C₁))
    (Cb := cubK ‖omCLM (omK I.G T.hd)‖ T.C₁ T.Qp.Lq (p + 1)) (Gn := growN Λ Gc Ct)
    (Cs := splC I T.C₁) (Nb := geoN I K T.hd T.C₁ T.cz T.ct T.δα T.Qp.Lq (p + 1) (p * D.L))
    A (wB := ‖omCLM (omK I.G T.hd)‖) (XB := T.C₁ + 2 * ((p + 1 : ℕ) * T.Qp.Lq)) (yB := T.C₁)
    (y'B := max T.y'B 0) (φB := matN (omK I.G (K := K.dc) T.hd) * T.C₁) (gB := 2 * pinC I T.C₁)
    (mB := 1 + ‖omCLM (omK I.G T.hd)‖ * (T.C₁ + 2 * ((p + 1 : ℕ) * T.Qp.Lq)) * T.C₁)
      a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24
      a25 a26 a27 a28 a29 a30 a31 a32 a33 a34 a35 a36 a37 a38
      (hst jl hjl)
  obtain ⟨C₀⟩ := hF
    T.hTn.hc T.hTn.hcr (by rw [T.hτ]; exact Real.exp_pos _) (by rw [T.hτr]; exact Real.exp_pos _)
    hCu0 hCw0 (cJK_pos _ _ _ _ _ _) (by unfold ehK; positivity) hg₀ (by unfold cubK; positivity)
    hCs (norm_nonneg (omCLM (omK (K := K.dc) I.G T.hd))) hsz hstn hrB hpin hC₁ hfB hCs hrB hC₁
    (le_max_right _ _)
    (mul_nonneg hom hC₁) (by positivity) (by positivity) hσ hσc hσcr T.hTn.hCu T.hTn.hCw
    (by
      show 0 < lamM I l - muM I l - 3 * Gc.εr
      linarith [Gc.hεr, Gc.hgap])
    (tendsto_backB _ _ Gc.hδ) (fun j ω hω => T.cubeP_mem i j ω hω) (fun _ _ => le_rfl)
    (fun _ _ => hz1 _) (fun _ => le_rfl)
    (fun N j hj l ω hω hg hv hB hR hΦ hP hc => T.rowBds_row hιs hp i
      (hjl.trans ((le_max_right _ _).trans hj)) hω (hGd.1 ω hg j) hB hR hv hΦ hP hc)
    (fun δ m hδ hm => by
      obtain ⟨E, h1, h2, h3⟩ := exists_smallE (stageMeas ν lab S) T.CR.hι hαm hsmA (max T.Z.j₀ jl)
        hδ hm
      refine ⟨E, h1, h2, fun N j hj l ω hω hg hv hB hR hE => ?_⟩
      obtain ⟨h4, h5⟩ := h3 j _ hE
      refine ⟨h4, ?_⟩
      obtain ⟨⟨m, a'⟩, b⟩ := l
      have hv' : ((0 : ℤ), (T.M.ιp i j ω).1) = (m, a') :=
        (congrFun (v_W0 T.M i N j) ω).symm.trans hv
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hv'
      obtain ⟨-, -, -, g4, -⟩ := sameLab (K := K.dc) T.hd (hGd.1 ω hg j).1 hp (T.hglS i j ω hω)
      have h6 : T.αf j ((T.PB i).gl (T.M.ιp i j ω).1) =
          ofC D Wf Pc.D (αS Pc lq 0) (T.CR.ι j ω).1 := g4 (αS Pc lq 0)
      show |T.αf j ((T.PB i).gl (T.M.ιp i j ω).1)| ≤ δ
      rw [h6]; exact h5)
  have hκ : ∀ N j, IsMarkovKernel (T.M.κp i N j) := fun N j => by
    unfold PatchMsg.κp; infer_instance
  -- the rows, their sources, the representatives `q_j` and the flag planes
  obtain ⟨C⟩ := C₀.toR (hκ := hκ) (hlab := T.M.measurable_v (fun _ => measurable_const) i)
    (IsJ0 := flagJ I FI Fl (l := l) T.hd Λ.Da)
    (Gd := srcV I FI Fl lab Wst Pc.D (DmL Pc.D lq hlq Bq) (¬ UseFr) (iM I.G.V.N l))
    (fun j => measurable_zrP T.Qp.R j)
    (fun N j ω hω => by
      have hv : T.M.v i N j ω = ((0 : ℤ), (T.M.ιp i j ω).1) := congrFun (v_W0 T.M i N j) ω
      rw [hv]; exact T.hθp i j ω hω)
    (fun j => T.M.measurableSet_A j i) HS.hGdm hGd.1
    (by filter_upwards [ae_stageMeas_of_ae ν HS.hGd1, ae_stageMeas_lab_mem ν hL.meas hS]
          with ω h1 h2 using h1 h2)
    (T.hcubeP i) T.CR.hι (T.M.hΦp i) T.hBadm T.CR.measurableSet_Rt
    (fun u j => (measurableSet_growE (atl D Wf) Gc j).union (measurableSet_lenE (atl D Wf) Λ u j))
    (fun N j => measurableSet_prSet T.Qp i N j)
    (fun N j hj => (T.hpr i N j ((le_max_left _ _).trans hj)).mono fun x h _ hR => h hR)
    (fun _ _ => cJK_pos _ _ _ _ _ _)
    (fun u N j hj l ω hω hg hv hB hR => T.flagRow hGd hp Λ i
      (hjl.trans ((le_max_right _ _).trans hj)) hω hg hB hR hc1 hc2 u hv)
    (fun u N j hj l Q hne hQ => T.exists_plane hp Λ i
      (hjl.trans ((le_max_right _ _).trans hj)) u hne hQ)
    (fun j ω hω => T.cubeP_mem i j ω hω)
    (fun N j hj l ω hω hg hv hB hR => T.gen_row hp i
      (hjl.trans ((le_max_right _ _).trans hj)) hω hg hB hR hv)
    (fun N j hj l ω hω hg hv hB hR => T.basis_row hιs hp i
      (hjl.trans ((le_max_right _ _).trans hj)) hω hg hB hR hv)
    (fun N j l ω hω hg hv => T.first_row hFA hp i hω hg hv)
    (fun N j hj l ω hω hg hv hB hR hc => T.size_row hιs hp i
      (hjl.trans ((le_max_right _ _).trans hj)) hω hg hB hR hv hc)
  refine C.toFlatFcV (hκ := hκ) (T.hεFp i)
      (mixGeo_facts I (atl D Wf) ν hνM hνC lab S (T.Z.toV2 T.Bst) T.hd
              (mvU I (atl D Wf) D.lbl Pc.D (DmL Pc.D lq hlq Bq) T.hd)
              (ZqF D Wf Pc.D (DmL Pc.D lq hlq Bq) T.hd) T.Nf T.ph T.αf T.SZ T.z0f)
      (fun u j _ => mixSpec_sound I FI Fl hl T.hd Λ lab Pc.D (DmL Pc.D lq hlq Bq) u j _ rfl)
      (fun N j l ω hω hg hv => ?_)
      (fun _ => by rw [T.hτr]; exact Real.exp_pos _) (fun j w hx hα hT hN hy => ?_)
      (fun ht N j l ω hω hg hv => ?_)
      (T.measurableSet_cel i) (fun N j ω hω => ?_) (fun N j hj l ω hω hg hv hB hR hc => ?_)
      (fun u j => (measurableSet_growE (atl D Wf) Gc j).union (measurableSet_lenE (atl D Wf) Λ u j))
      (mul_nonneg ENNReal.toReal_nonneg (abs_nonneg Λ.C)) Λ.hc
      (fun u δ hδ => rowE_mass hνM hνC Λ Gc (inv_mass_ne_top ν Fact.out) (stageMeas_le ν) _ u hδ)
      (fun u j hj ω hω hg hB hR hE => ?_)
      (fun u j hj A₀ src hA G Eh x₀ w a κ₀ δ ζ' hL => ln_of_notMem (P := atl D Wf) Λ
        (fun t ht => ⟨T.hit_of_patch (hA t ht).1, fun h => (hA t ht).2 (Or.inr h)⟩) hL)
      (fun j => T.M.measurableSet_A j i)
      T.CR.hι (T.M.hΦp i) T.hBadm T.CR.measurableSet_Rt (T.Cdom_ne_top i)
      fun N j hj u hu hu01 huH => ?_
  · obtain ⟨⟨m, a'⟩, b⟩ := l
    have hv' : ((0 : ℤ), (T.M.ιp i j ω).1) = (m, a') :=
      (congrFun (v_W0 T.M i N j) ω).symm.trans hv
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hv'
    obtain ⟨h1, h2⟩ := pairFacts_src (hd := T.hd) hg.1 hp (T.hglS i j ω hω) (T.hpinL j _)
      (T.hspan i j ω hω) (T.hrowC i j ω hω) _ _ _
    exact ⟨h1, fun u =>
      { rows := ⟨T.hrowC i j ω hω, congrArg (toEn I.G T.hd) h2⟩
        flag := fun Eh hEh hE => iE_src (hd := T.hd) hg.1 hp (T.hglS i j ω hω) (T.hspan i j ω hω)
          (T.hrowC i j ω hω) hEh (perp_rows hE.1)
        tr := exists_flatT T.hd j ω
        mix := ⟨hg.1.2.2.2.2.1, isM_src (hd := T.hd) hg.1 hp (T.hglS i j ω hω) (T.hpinL j _)⟩ }⟩
  · obtain ⟨u, hu, hy'⟩ := exists_graph (gram_of_phi hx) hN.1 (dj_pos j).ne' hα hy
    exact ⟨u, hu, dist_le_of_tests (mixGeo_facts I (atl D Wf) ν hνM hνC lab S (T.Z.toV2 T.Bst) T.hd
      (mvU I (atl D Wf) D.lbl Pc.D (DmL Pc.D lq hlq Bq) T.hd)
      (ZqF D Wf Pc.D (DmL Pc.D lq hlq Bq) T.hd) T.Nf T.ph T.αf T.SZ T.z0f j w) hT hN hu hy'⟩
  · obtain ⟨⟨m, a'⟩, b⟩ := l
    have hv' : ((0 : ℤ), (T.M.ιp i j ω).1) = (m, a') :=
      (congrFun (v_W0 T.M i N j) ω).symm.trans hv
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hv'
    exact rowFacts_src (hd := T.hd) hg.1 (T.htop.1 ht) hp (T.hglS i j ω hω) (T.hspan i j ω hω)
      (T.hrowC i j ω hω)
  · have hv : T.M.v i N j ω = ((0 : ℤ), (T.M.ιp i j ω).1) := congrFun (v_W0 T.M i N j) ω
    filter_upwards [T.hfib i N j ω hω] with a ha
    rw [hv]
    exact ha.trans (T.lcode_gl hp i j ω hω).symm
  · obtain ⟨⟨m, a'⟩, b⟩ := l
    have hv' : ((0 : ℤ), (T.M.ιp i j ω).1) = (m, a') :=
      (congrFun (v_W0 T.M i N j) ω).symm.trans hv
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hv'
    exact T.brBd_row hp i j (hjl.trans ((le_max_right _ _).trans hj)) ω hω hg hB hR b
      (hc.trans (T.lcode_gl hp i j ω hω))
  · have hh : T.CR.ι j ω ∈ PlaqueAtlasT.hitReg (atl D Wf) j :=
      (PlaqueAtlasT.earlyPt_mem_iff (atl D Wf) j ω).2 (((atl D Wf).earlyPt_mem_iff j ω).2 hg.1.1)
    exact growRow Λ Gc Ct p u hg.1.2.1 (growGood_of_notMem hh fun h => hE (Or.inl h))
      (hLift j (hjl.trans ((le_max_right _ _).trans hj)) ω hh hR hB)
  refine T.hdomP i N j (le_trans (le_max_left _ _) hj) u hu hu01 fun ω => (huH ω).trans ?_
  have hs : patchHs (T.M.ιp i) (T.M.Hcp i) j ∩ T.CR.ι j ⁻¹' (T.Badᶜ ∩ T.CR.Rt) ⊆
      patchHs (T.M.ιp i) (T.M.Hcp i) j ∩ T.CR.ι j ⁻¹' T.CR.Rt := fun ω' h' => ⟨h'.1, h'.2.2⟩
  exact indicator_le_indicator_of_subset hs (fun _ => zero_le_one) ω

/-- **The mean loss of a stage** (Sections 10.2–10.4 with Section 8) at a late start `jl ≥ jl₀` with
good-block loss `≤ ε_b`: Lemma 10.2 for the patches, the combined patch experiments.  Lemma 7.17
is not used (tex 4339–4343). -/
theorem StageMixV25L.exists_loss
    (T : StageMixV25L I Fm GD FI Fl hl D Wf ν hνM hνC hL S hS E K Irt lamI lamJ γ bud h Pc lq hlq
      Bq hBq UseFr εb εI Cret lamB Cm Is7 hdw Gd HS Gr)
    (hLen : ∀ {K : DiscreteConstants} (hd : K.d = I.G.V.dV) (Ch : LenChart I l),
      Nonempty (LenConst I FI Fl hl hd ν Ch))
    (hGrow : Nonempty (GrowC I FI Fl hl ν)) (hιs : Sat11Mix.SecIso I.G) (hFA : FirstAt D)
    (hAl : SmallAl I ν lab S Pc.D (DmL Pc.D lq hlq Bq)) (hGd : T.GdOK) (hp : p = dw + 1) (jl : ℕ)
    (hjl : T.jl₀ ≤ jl)
    (hGb : ∀ j, stageMeas ν lab S
      (Gb7 I.G (atl D Wf) T.hd (K.KJ * Real.exp (-Cm)) lamB γ lamI εI Cret h jl j)ᶜ ≤ εb) :
    ∃ᶠ N : ℕ in atTop,
      meanLossN (T.Sk jl T.hBadm).ρ (T.Sk jl T.hBadm).E (T.Sk jl T.hBadm).s N < bud := by
  classical
  obtain ⟨ε, hε0, hεlt⟩ := exists_between (tsub_pos_iff_lt.2 T.hbud)
  have hgap := lt_tsub_iff_right.1 hεlt
  choose F hFs using fun i => T.exists_flatFc hLen hGrow hιs hFA hAl hGd hp jl hjl i
  obtain ⟨PL⟩ := T.exists_patchFlatLoss jl F hFs hε0 hgap hGb
  exact PL.frequently_meanLossN_lt prob_le_one T.hE
      (T.M.measurable_sI (fun _ => measurable_const) (T.Sk0 jl T.hBadm).hRet T.hOKp T.hBadm)
      (T.M.sI_mem _ _ _)

/-- **The two successor estimates of the stage** (tex 4448–4484), from the success sets of the
patches, the cells of the partners (`hfib`) and the numbers `NearNum` -/
noncomputable def StageMixV25L.nearT
    (T : StageMixV25L I Fm GD FI Fl hl D Wf ν hνM hνC hL S hS E K Irt lamI lamJ γ bud h Pc lq hlq
      Bq hBq UseFr εb εI Cret lamB Cm Is7 hdw Gd HS Gr) (hG : T.GsOK) (hp : p = dw + 1) (jl : ℕ)
    (hjl : T.jl₀ ≤ jl) (H : Sat12Mix.GridGiven (T.Sk jl T.hBadm))
    (hCO : CodeOf (T.Sk jl T.hBadm) T.Cd Prod.snd (PlaqueAtlasT.earlyPt (atl D Wf)))
    (G : Sat13Mix.MixedGridL (hCO.objs H T.hρb.1 h)
      (Sat13Mix.dbS lab Pc.D (DmL Pc.D lq hlq Bq) T.hd)
      (Sat13Mix.dtS lab Pc.D (DmL Pc.D lq hlq Bq) T.hd))
    (hGq : G.q = T.Cd.q) (hGcz : G.cz = T.cz) (hGct : G.ct = T.ct) {Rn : ℝ}
    (Nm : NearNum (K := K) h (omK I.G T.hd) (T.Sk jl T.hBadm).Ret
      (fun j ω => (T.CR.ι j ω).1) T.Cd.al T.Cd.yv T.Csp T.Cph T.Tp T.cz T.ct Rn T.Cd.q) :
    NearTests (hCO.objs H T.hρb.1 h) (Sat13Mix.dbS lab Pc.D (DmL Pc.D lq hlq Bq) T.hd)
      (Sat13Mix.dtS lab Pc.D (DmL Pc.D lq hlq Bq) T.hd) G (omK I.G T.hd)
      (I.G.V.K.map (rowCastL I.G T.hd).toLinearMap) (fun j ω => T.ph (T.CR.ι j ω).1) Rn := by
  have hsg : ∀ N j, ∀ ω ∈ (T.Sk jl T.hBadm).Ret N j,
      ω ∈ SrcGood Pc.D (DmL Pc.D lq hlq Bq) (¬ UseFr) Wst lab j := fun N j ω hω =>
    (hG ω (Sat10Inc.ret_mixSkel21 hω).2.2 j).1
  refine nearTests (Nr := T.Nf) hCO H T.hρb.1 G hGq hGcz hGct (fun _ _ => rfl) (fun _ _ => rfl)
      (fun hq => ?_)
    T.hna T.hcz T.hct (fun N j ω hω => ?_) (fun N j ζ ω ω' hω hω' => ?_) T.hτ (fun a => a)
    (fun N ζ j msg => ?_) (fun N j ω hω a ha => ?_) (fun N j ω hω => ?_) T.hCph T.hCsp
    (fun N j ω hω => ?_) Nm
  · exact not_not.1 (of_decide_eq_false hq)
  · exact srcFr T.hd (hsg N j ω hω) hp (pin_src (hd := T.hd) (hsg N j ω hω) hp (T.hpinL j _)).1
  · exact colS_ZqF_label T.hd (hsg N j ω hω.2) (hsg N j ω' hω'.2) hp
      ((show lab ω = lab ζ from hω.1).trans (show lab ω' = lab ζ from hω'.1).symm)
  · have h1 := ae_cell_of_msg T.M (c := T.Cd.lcode) (f := fun j ω => T.Cd.lcode (T.CR.ι j ω).1)
      (fun N j ω ω' hm => ?_) T.hfib N j ζ msg
    · filter_upwards [h1] with a ha ω hω has
      obtain ⟨-, -, h3⟩ := StageLossV4.ChartsR.good_of_uOf_pos T.CR (N := N) hω.1.1.2.2
      obtain ⟨i, hi⟩ := mem_iUnion.1 has
      exact ha ω hω.1.1.1 hω.1.1.2.1 hω.2 ⟨i, hi.1.1⟩
    · have h2 : T.Cd.code (T.CR.ι j ω) = T.Cd.code (T.CR.ι j ω') := congrArg Prod.snd hm
      exact Prod.ext (congrArg (fun c => c.1.2) h2) (congrArg (fun c => c.2) h2)
  · obtain ⟨i, hi⟩ := mem_iUnion.1 ha
    have hg := hsg N j ω hω
    have hsE := T.hglS i j ω hi.1.1
    obtain ⟨g1, g2, g3, g4, g5⟩ := sameLab T.hd hg hp hsE
    have g6 := hsE.row (labGeo_early (D := D) (Wf := Wf) hg hp).2
    refine ⟨Ft (K := K.dc) T.hd D Wf Pc.D (DmL Pc.D lq hlq Bq) ((T.PB i).gl (T.M.ιp i j ω).1),
      WithLp.toLp 2 (coneMatK I.G (atl D Wf) T.hd ((T.PB i).gl (T.M.ιp i j ω).1) *ᵥ Fin.cons 1 0),
      g1, g2, ?_⟩
    have e1 : T.ph (T.CR.ι j ω).1 = T.ph ((T.PB i).gl (T.M.ιp i j ω).1) := (g4 T.phE).symm
    have e2 : T.Cd.al (T.CR.ι j ω).1 = T.αf j ((T.PB i).gl (T.M.ιp i j ω).1) := (g4 (T.αE j)).symm
    have e3 : T.Nf (T.CR.ι j ω).1 = T.Nf ((T.PB i).gl (T.M.ιp i j ω).1) := (g5 T.NfE).symm
    have e4 : T.Cd.yv (T.CR.ι j ω).1 = rowCast I.G T.hd
      (labRow I.G (atl D Wf) ((T.PB i).gl (T.M.ιp i j ω).1)) := congrArg (rowCast I.G T.hd) g6.symm
    exact PairOKT.congr e3 g3.symm e1 e4 e2 hi.1.2.1
  · obtain ⟨-, h2, -⟩ := StageLossV4.ChartsR.good_of_uOf_pos T.CR (N := N) hω.2
    obtain ⟨h3, h4, h5⟩ := Sat10Inc.ret_mixSkel21 hω
    have hg := hG ω h5 j
    have h6 := (pinBd_src (D := D) (Wf := Wf) T.hd Pc hlq Bq hg.1 hp hg.2.1 (T.lowPt (hjl.trans h2)
      hg.1.2.1 h3 (mem_uOf_pos (N := N) T.CR hω.2).2 (Or.inr h4))).up
    rw [← eucl_rowCast7 I.G T.hd] at h6
    refine le_trans (le_of_eq ?_) h6
    exact congrArg eucl ((rowCastL I.G T.hd).apply_symm_apply _).symm
  · obtain ⟨-, h2, -⟩ := StageLossV4.ChartsR.good_of_uOf_pos T.CR (N := N) hω.2
    obtain ⟨h3, h4⟩ := mem_uOf_pos (N := N) T.CR hω.2
    exact T.splLab hp (hjl.trans h2) (hG ω (Sat10Inc.ret_mixSkel21 hω).2.2 j) hω.1 h4 (Or.inr h3.1)

/-- **The plane data for `ℓ > 0` at the stage** (tex 4418–4430): from the equal cells of the
messages and the numbers `PlaneNum` (`Sat15Mix.planeDataR`) -/
theorem StageMixV25L.planeR
    (T : StageMixV25L I Fm GD FI Fl hl D Wf ν hνM hνC hL S hS E K Irt lamI lamJ γ bud h Pc lq hlq
      Bq hBq UseFr εb εI Cret lamB Cm Is7 hdw Gd HS Gr) (hG : T.GsOK) (hp : p = dw + 1) (hU : UseFr)
    (hm : K.m = dw + 3) (jl : ℕ) (hsl : ∀ N j, ∀ ω ∈ (T.Sk jl T.hBadm).Ret N j,
      Sat11Mix.SlopeOne lab Pc.D (DmL Pc.D lq hlq Bq) j ω)
    (H : Sat12Mix.GridGiven (T.Sk jl T.hBadm))
    (hCO : CodeOf (T.Sk jl T.hBadm) T.Cd Prod.snd (PlaqueAtlasT.earlyPt (atl D Wf)))
    (Pn : PlaneNum K h (T.Sk jl T.hBadm).Ret (fun j ω => (T.CR.ι j ω).1)
      (coneMatK (K := K.dc) I.G (atl D Wf) T.hd)
      (mvU I (atl D Wf) D.lbl Pc.D (DmL Pc.D lq hlq Bq) T.hd) T.Cd.al T.Cd.yv T.ρb T.cz T.ct Cm) :
    MixedPlaneDataR (hCO.objs H T.hρb.1 h) Cm (blockJac I.G (atl D Wf) T.hd h) := by
  classical
  have hsg : ∀ N j, ∀ ω ∈ (T.Sk jl T.hBadm).Ret N j,
      ω ∈ SrcGood Pc.D (DmL Pc.D lq hlq Bq) (¬ UseFr) Wst lab j := fun N j ω hω =>
    (hG ω (Sat10Inc.ret_mixSkel21 hω).2.2 j).1
  have hna := T.hna
  have hb : T.Cd.bd = true := decide_eq_true hU
  have hal : ∀ N j, ∀ ω ∈ (T.Sk jl T.hBadm).Ret N j,
      T.Cd.al (PlaqueAtlasT.earlyPt (atl D Wf) j ω).1 ≠ 0 := fun N j ω hω =>
    (pin_src (hd := T.hd) (hsg N j ω hω) hp (T.hpinL j _)).1
  exact planeDataR (S := T.Sk jl T.hBadm) (ιs := fun ω => ω) T.hd hCO (fun _ _ => rfl) H T.hρb.1
    T.hρb.2.1 hb T.hcz T.hct (fun _ _ => rfl) (fun _ _ => rfl)
    (fun hq => not_not.1 (of_decide_eq_false hq)) hp hm (by omega) hsg hsl hal
    (fun N j l ω v => T.A_mulVec jl N j l ω v) (fun _ _ _ => rfl) Pn

/-- **The mixed experiment of a stage from `StageMixV25L`** (Proposition 10.3, Sections 10.2–10.5
with Sections 8–9): the mean loss (`exists_loss`), then the grid data at the retention of the
stage, with Lemma 9.2 from the incidence inputs on the enlarged sections at each visit
(`Sat9Mix.EnlIncP`, `Sat7Mix.EnlInc.hinc`) and the row packing from `MixedPlaneDataR` (`ℓ > 0`) or
from the row test through success and the row frames of the kernel partners (`ℓ = 0`). -/
theorem StageMixV25L.experiment
    (T : StageMixV25L I Fm GD FI Fl hl D Wf ν hνM hνC hL S hS E K Irt lamI lamJ γ bud h Pc lq hlq
      Bq hBq UseFr εb εI Cret lamB Cm Is7 hdw Gd HS Gr)
    (hLen : ∀ {K : DiscreteConstants} (hd : K.d = I.G.V.dV) (Ch : LenChart I l),
      Nonempty (LenConst I FI Fl hl hd ν Ch))
    (hGrow : Nonempty (GrowC I FI Fl hl ν)) (hAl : SmallAl I ν lab S Pc.D (DmL Pc.D lq hlq Bq))
    (hFA : FirstAt D) (hG : T.GsOK) (hGd : T.GdOK) (hp : p = dw + 1) (hrate : Irt ≤ ((p + 1 + 1 :
        ℕ) : ℝ) + lamI)
    (hfacts : ∀ (L : ℝ) (hL0 : 0 < L), ∀ᵐ ζ ∂ν, lab ζ ∈ S → ∀ j : ℕ,
      Sat10Inc.EnlFacts (Sat10Inc.enlMix D Pc.D (DmL Pc.D lq hlq Bq)
        (Sat10Inc.measurable_eMix GD hL.meas Pc (DmL Pc.D lq hlq Bq) hlq) hL0)
            (Sat10Inc.bwd j (lab ζ)))
    (I7 : Sec7Inputs I.G) (hιb : Sat10Inc.SecIotaBdd I.G)
    (hιs : Sat11Mix.SecIso I.G) (hGG : ∀ jl, Sat12Mix.GridGiven (T.Sk jl T.hBadm))
    (hIn : (∃ c, Sat13Mix.InitBd (atl D Wf) T.Kr T.Gs c) ∧
      ∃ n tp cr R, Sat13Mix.InitCont (atl D Wf) T.Kr T.Gs n tp cr R)
    (hC : 0 < Cret) (hlam : UseFr → lamB = lamJ) (hJ0 : ¬ UseFr → lamJ = 0 ∧ K.m = dw + 1)
    (hJ1 : UseFr → K.m = dw + 3)
    (hγ0 : 0 ≤ γ) (jl : ℕ) (hjl : T.jl₀ ≤ jl)
    (hGb : ∀ j, stageMeas ν lab S
      (Gb7 I.G (atl D Wf) T.hd (K.KJ * Real.exp (-Cm)) lamB γ lamI εI Cret h jl j)ᶜ ≤ εb) :
    Nonempty (MixedExperiment K Irt lamJ γ (stageMeas ν lab S E).toReal bud h) := by
  classical
  have H := hGG jl
  have hloss := T.exists_loss hLen hGrow hιs hFA hAl hGd hp jl hjl hGb
  obtain ⟨⟨E90⟩, hRF⟩ := T.hgrid jl hjl H
  have hRn := T.hRn
  have hsg : ∀ N j, ∀ ω ∈ (T.Sk jl T.hBadm).Ret N j,
      ω ∈ SrcGood Pc.D (DmL Pc.D lq hlq Bq) (¬ UseFr) Wst lab j := fun N j ω hω =>
    (hG ω (Sat10Inc.ret_mixSkel21 hω).2.2 j).1
  -- the bounds of the restriction at the retained sources
  have hlo : ∀ N j, ∀ ω ∈ (T.Sk jl T.hBadm).Ret N j, T.jl₀ ≤ j ∧
      LowAt I FI Fl (iM I.G.V.N l) T.C₁ (Sat10Inc.secAtJ I.G j ω) ∧
        |T.Cd.al (T.CR.ι j ω).1| ≤ T.δα := fun N j ω hω => by
    obtain ⟨-, h2, -⟩ := StageLossV4.ChartsR.good_of_uOf_pos T.CR (N := N) hω.2
    obtain ⟨h3, h4, h5⟩ := Sat10Inc.ret_mixSkel21 hω
    have hR := (mem_uOf_pos (N := N) T.CR hω.2).2
    exact ⟨hjl.trans h2, T.lowPt (hjl.trans h2) (hG ω h5 j).1.2.1 h3 hR (Or.inr h4),
      T.al_le hp (hjl.trans h2) (hG ω h5 j).1 h3 hR (Or.inr h4)⟩
  have hyv : ∀ N j, ∀ ω ∈ (T.Sk jl T.hBadm).Ret N j, eucl (T.Cd.yv (T.CR.ι j ω).1) ≤ T.C₁ :=
    fun N j ω hω => by
      have h1 : T.Cd.yv (T.CR.ι j ω).1 = rowCast I.G T.hd (rows I.G j ω).2 :=
        congrArg (rowCast I.G T.hd) (labRow_earlyPt_of_good I.G (atl D Wf) (hsg N j ω hω).1)
      rw [h1, eucl_rowCast7]
      exact (hlo N j ω hω).2.1.rowy
  have hC1 : 0 ≤ T.C₁ := lowC_nonneg _ _ _
  -- the objects and the coding are read from the cells
  have hCO : CodeOf (T.Sk jl T.hBadm) T.Cd Prod.snd (PlaqueAtlasT.earlyPt (atl D Wf)) :=
    codeOf_skel rfl
  let Mo : MixedObjects (T.Sk jl T.hBadm) h := hCO.objs H T.hρb.1 h
  have hα : Mo.alpha = fun j ω => T.αf j (T.CR.ι j ω).1 := rfl
  have hbd : Mo.binned = true ↔ UseFr := decide_eq_true_iff
  have hb : Mo.binned ≠ true → Mo.ρb = 1 := fun hn => T.hρb.2.2 fun hU => hn (hbd.2 hU)
  have hρ : Mo.ρb ≤ 1 := T.hρb.2.1
  have : Countable (T.Sk jl T.hBadm).Msg := inferInstanceAs (Countable (ℤ × MCode K.dc.d))
  obtain ⟨G, hGN, hGq, hGcz, hGct⟩ := hCO.exists_grid H T.hρb.1 h
    (Db := Sat13Mix.dbS lab Pc.D (DmL Pc.D lq hlq Bq) T.hd)
    (Dt := Sat13Mix.dtS lab Pc.D (DmL Pc.D lq hlq Bq) T.hd)
    (fun N j ω hω i => mixDat_Zb T.hd T.px T.αE UseFr T.ρb T.cz T.ct (hsg N j ω hω) hp i)
    (fun _ N j ω hω i => mixDat_Zt T.hd T.px T.αE UseFr T.ρb T.cz T.ct (hsg N j ω hω) hp i)
    T.hcz T.hct T.hNpx
  have hCcell : G.Np * ((2 * (T.Rn + 1) + 2) ^ (K.d * K.d) *
      (2 * (T.Rn + 1) + 2) ^ Sat13Mix.dimT G.q K.d) ≤ K.Ccell := by
    rw [hGN, hGq]; exact T.hCcell
  have hBg : 4 * ((K.d * K.d + Sat13Mix.dimT G.q K.d : ℕ) : ℝ) + 2 * K.d ≤ K.B := by
    rw [hGq]; exact T.hBn
  have hCgap : G.Np * (4 * ⌈Real.log K.Cα⌉₊ + 4) *
      (2 * G.Rg + 2) ^ (K.d * K.d + Sat13Mix.dimT G.q K.d) *
      (2 ^ K.d * (2 * (K.C₀ + K.C * K.a₀) / K.a₀) ^ K.d * (K.C + 1) ^ K.d) ≤ K.Cgap := by
    rw [hGN, hGq]; exact T.hCgap
  -- the two tests at the partners, from the success sets and the equal cells
  have Dn₀ : NearTests Mo (Sat13Mix.dbS lab Pc.D (DmL Pc.D lq hlq Bq) T.hd)
      (Sat13Mix.dtS lab Pc.D (DmL Pc.D lq hlq Bq) T.hd) G (omK I.G T.hd)
      (I.G.V.K.map (rowCastL I.G T.hd).toLinearMap) (fun j ω => T.ph (T.CR.ι j ω).1) T.Rn :=
    T.nearT hG hp jl hjl H hCO G hGq hGcz hGct (T.hnear.toNear hC1 (zero_le_one.trans T.hCsp)
      T.hCph (fun N j ω hω => (hlo N j ω hω).1) hyv fun N j ω hω => (hlo N j ω hω).2.2)
  have hBi : 2 * ((K.d * K.d + Sat13Mix.dimT G.q K.d : ℕ) : ℝ) + 2 * K.d ≤ K.B := by
    have : (0 : ℝ) ≤ ((K.d * K.d + Sat13Mix.dimT G.q K.d : ℕ) : ℝ) := Nat.cast_nonneg _
    linarith
  have E9 := E90.toRet I7 GD hιb Wf hsg
  have hgd : ∀ N j, ∀ ω ∈ (T.Sk jl T.hBadm).Ret N j, ω ∈ I.G.good := fun N j ω hω =>
    (hsg N j ω hω).2.1
  have hfr : ∀ N j, ∀ ω ∈ (T.Sk jl T.hBadm).Ret N j,
      Function.Injective (Sat12Mix.planeAt lab Pc.D (Sat10Inc.secAtJ I.G j ω)).mulVec :=
    fun N j ω hω => Thm18.GeomCoords.Mw_injective _ (E9.hfr N j ω hω).1
  have hkb : ∀ N j, ∀ ω ∈ (T.Sk jl T.hBadm).Ret N j, Module.finrank ℝ
      (Sat13Mix.dbS lab Pc.D (DmL Pc.D lq hlq Bq) T.hd j ω) = dw + 3 + (dq - 1) := fun N j ω hω =>
    (LinearEquiv.finrank_map_eq _ _).trans (hsg N j ω hω).2.2.2.1.finrank_dbAt
  have hr : Sat13Mix.RatioAll Mo := T.ratioAll hG hp jl hjl H Mo hα E9.hTv hfr
  obtain ⟨hTb, hTt⟩ := T.planeTr jl hgd E9.hTv hfr
  obtain ⟨⟨c, hIn⟩, n, tp, cr, R, hIc⟩ := hIn
  have hI := T.initAll hG hp jl hjl Mo hα E9.hTv hfr hIn
  have hW := T.initRows jl hgd hIc
  have hkt : ∀ N j, ∀ ω ∈ (T.Sk jl T.hBadm).Ret N j, Module.finrank ℝ
      (Sat13Mix.dtS lab Pc.D (DmL Pc.D lq hlq Bq) T.hd j ω) = dw + 3 := fun N j ω hω =>
    (LinearEquiv.finrank_map_eq _ _).trans (Sat13Mix.finrank_dtAt
      (((atl D Wf).earlyPt_mem_iff j ω).1 ((PlaqueAtlasT.earlyPt_mem_iff (atl D Wf) j ω).1 hω.1)).2
      (E9.hfr N j ω hω).1 (E9.hfr N j ω hω).2.1 (hfr N j ω hω))
  have hph : PhTr Mo (Sat13Mix.dbS lab Pc.D (DmL Pc.D lq hlq Bq) T.hd)
      (fun j ω => T.ph (T.CR.ι j ω).1) := by
    intro N j l' ω hω
    obtain ⟨ha0, he⟩ := pin_src (hd := T.hd) (hsg N j ω hω.1) hp (T.hpinL j _)
    obtain ⟨-, he'⟩ := pin_src (hd := T.hd) (hsg N (j + l') ω hω.2) hp (T.hpinL (j + l') _)
    have hzK : Sat12Mix.zAt lab Pc.D (DmL Pc.D lq hlq Bq) (Sat10Inc.secAtJ I.G j ω) ∈ I.G.V.K :=
      MixGeo.zU_mem (hsg N j ω hω.1).2.2.2.1 _
    obtain ⟨c, hc, hm⟩ := ph_transport ha0 he he' hzK (E9.hTv N j ω hω.1)
      (E9.hTv N (j + l') ω hω.2) (hgd N j ω hω.1) (hfr N j ω hω.1) (hfr N (j + l') ω hω.2)
    refine ⟨c, by rw [hα]; exact hc, _, hm, ?_⟩
    have e1 := T.A_mulVec jl N j l' ω ((rowCastL I.G T.hd).symm (T.ph (T.CR.ι j ω).1))
    have e2 : ∀ v, rowCast I.G T.hd ((rowCastL I.G T.hd).symm v) = v :=
      (rowCastL I.G T.hd).apply_symm_apply
    rw [e2] at e1
    refine Eq.trans ?_ (congrArg (· - c • T.ph (T.CR.ι (j + l') ω).1) e1.symm)
    refine ((rowCastL I.G T.hd).map_sub _ _).trans ?_
    rw [map_smul]
    exact congrArg (fun v => rowCast I.G T.hd (I.G.ρ (γint I.G j (j + l') ω)
      ((rowCastL I.G T.hd).symm (T.ph (T.CR.ι j ω).1))) - c • v)
        (e2 (T.ph (T.CR.ι (j + l') ω).1))
  have Dn₁ := Dn₀.toNear H hr hTb hph (fun N j l' ω => Sat7Rel.flatCast_symp I.G T.hd _)
    (fun N j l' ω w hw => Sat7Rel.flatCast_fix I.G T.hd _ w hw) hkb (by omega) hkt (by omega)
  have Dn := Dn₁.toNear hr H hTb hTt hI hkt hkb hW hb hρ T.hdC
  have hplane : MixedPlaneData Mo lamJ γ := by
    by_cases hU : UseFr
    · have hκ : 0 < 1 + lowK I T.C₁ := by linarith [one_le_lowK I T.C₁]
      have Pn := (T.hplane hU).toPlane (Ret := (T.Sk jl T.hBadm).Ret)
        (lb := fun j ω => (T.CR.ι j ω).1) (F := coneMatK (K := K.dc) I.G (atl D Wf) T.hd)
        (v := mvU I (atl D Wf) D.lbl Pc.D (DmL Pc.D lq hlq Bq) T.hd) (al := T.Cd.al)
        (yv := T.Cd.yv) hC1 hκ T.hcz T.hct (fun N j ω hω => (hlo N j ω hω).1) hyv
        (fun N j ω hω => (hlo N j ω hω).2.2) fun N j ω hω c =>
          far_src (D := D) (Wf := Wf) T.hd (hsg N j ω hω) hp
            (hG ω (Sat10Inc.ret_mixSkel21 hω).2.2 j).2.1 (hlo N j ω hω).2.1 c
      have hPR := T.planeR hG hp hU (hJ1 hU) jl (T.slopes hG jl hjl) H hCO Pn
      refine hPR.toData fun N j ω hω => ?_
      obtain ⟨h1', -, h3'⟩ := StageLossV4.ChartsR.good_of_uOf_pos T.CR (N := N) hω.2
      exact (h3'.1.1 h1').trans_eq (by rw [hlam hU])
    · have hdV : dw + 1 ≤ K.d := by
        have h1 := AtlasData_dim D
        have h2 : K.d = I.G.V.dV := T.hd
        omega
      have hbf : Mo.binned = false := decide_eq_false hU
      have hC1 : 1 ≤ K.C₀ := by
        have h1 : (1 : ℝ) ≤ K.d := by exact_mod_cast (by omega : 1 ≤ K.d)
        by_contra hn
        have h2 := T.hdC
        nlinarith [K.hC₀, not_le.1 hn]
      have hτr : T.Tp.τr ≤ K.C₀ * Mo.ρb * Real.exp (-(4 * (h : ℝ))) := by
        rw [T.hτr, show Mo.ρb = 1 from T.hρb.2.2 hU, mul_one]
        refine (Real.exp_le_exp.2 ?_).trans (le_mul_of_one_le_left (Real.exp_pos _).le hC1)
        have : (0 : ℝ) ≤ h := Nat.cast_nonneg h
        linarith
      refine (hRF hU).planeData hbf hτr (hJ0 hU).1 hγ0 ((hJ0 hU).2.trans_le hdV)
        (fun N j ω a hω ha => T.hrow hG hp hU jl T.hBadm N j ω a hω ha) (fun N j ζ ω₀ h₀ => ?_)
        fun N j ω => ⟨_, T.A_inv jl N j h ω⟩
      obtain ⟨Q, hQ0, hQK, hQ⟩ := exists_Qz (D := D) (Wf := Wf) T.hd (hsg N j ω₀ h₀.2) hU hp
        (hJ0 hU).2
      refine ⟨Q, hQ0, fun ω hω => ⟨fun c => hQ j ω (hsg N j ω hω.2)
        ((show lab ω = lab ζ from hω.1).trans (show lab ω₀ = lab ζ from h₀.1).symm) c, ?_⟩⟩
      refine Matrix.ext_of_mulVec_single fun k => ?_
      obtain ⟨u, hu, hu'⟩ := hQK (Pi.single k 1)
      rw [← Matrix.mulVec_mulVec, hu']
      exact (T.A_mulVec jl N j h ω u).trans (by rw [I.G.ρ_K _ u hu])
  exact ⟨toExperimentCells ((G.toC hr H hTb hTt hI hkt hkb hW).toGrid H hb hρ T.hdC)
    (fun N => ((Classical.choice (E9.enlIncP hp hιs (T.slopes hG jl hjl) (hfacts _ E9.hLc) T.hεγ
        hrate
        N)).toEnlInc
        (fun j ω => vecU I (atl D Wf) D.lbl Pc.D (DmL Pc.D lq hlq Bq)
            (PlaqueAtlasT.earlyPt (atl D Wf) j ω).1)
        (fun j ω => range_enlCone I (atl D Wf) _ (PlaqueAtlasT.earlyPt (atl D Wf) j ω).1)).hinc hC
            fun j ω hω
          => by
      obtain ⟨h1', h2', h3'⟩ := StageLossV4.ChartsR.good_of_uOf_pos T.CR (N := N) hω.2
      exact h3'.1.2 h2' h1')
    hRn Dn hCcell T.hdC hplane hBg hBi T.hq hCgap hloss⟩

end DerivedV25L

section ClosingV25L

/-- **Proposition 10.3 at one stage from `StageMixV25L`**, with the experiments from
`StageMixV25L.experiment`. The hypotheses that served Lemma 7.17 at the terminal points (the deck
equivariance of the units, the sections, the frames, the relative label facts, the generic points,
the ergodicity of the labels) are not used by the consumer any more; the list model `Fm` has them
where Lemma 7.6 uses them. -/
theorem mix_excluded_stage_of_V25L [𝔐.CoverFacts]
    (I : StratumInputs 𝔐 μ) (Fm : I.RelModelIn) (GD : GeomData I) (I7 : Sec7Inputs I.G)
    (hιb : Sat10Inc.SecIotaBdd I.G) {FI : FlatInputs I.G} (Rs : RateSetting I FI)
    (ν : Measure (unitAreaLocus A)) [IsProbabilityMeasure ν] (hνM : ν (μ.support)ᶜ = 0)
    (hνC : ∀ᵐ x ∂ν, ∀ q : I.G.Mt, I.G.pr q = x → I.G.comp q ∈ I.G.completeC)
    (lab : unitAreaLocus A → Measure (unitAreaLocus A)) (hL : LabelData ν lab)
    (Sec : Measure (unitAreaLocus A) → Prop) {dw dq : ℕ}
    (Pc : CaseParam.PCoord I (Lbl I) dw dq)
    (lq : Lbl I → I.G.Cmp × (Fin I.G.V.dV → ℝ) → Fin dq → ℝ)
    (hlq : Measurable fun x : Lbl I × (I.G.Cmp × (Fin I.G.V.dV → ℝ)) => lq x.1 x.2)
    (Bq : Lbl I → Matrix (Fin dq) (Fin (dq - 1)) ℝ) (hBq : Measurable Bq)
    (ℓ s : ℕ) (hdw : dw = s + ℓ) (hΛ0 : I.Λ 0 = 0) (hΛℓ : ℓ ≠ 0 → 0 < I.Λ ℓ)
    (Fl : ∀ k, k ≤ I.G.V.N - 2 → Cover.FlatBundle FI 0 → Cover.FlatBundle.bSub FI k) {l : ℕ}
    (hl : l + 2 ≤ I.G.V.N - 2)
    (hLen : ∀ {K : DiscreteConstants} (hd : K.d = I.G.V.dV) (Ch : LenChart I l),
      Nonempty (LenConst I FI Fl hl hd ν Ch))
    (hGrow : Nonempty (GrowC I FI Fl hl ν))
    (hιs : Sat11Mix.SecIso I.G)
    (Ech : ℕ → Set (unitAreaLocus A)) (hcov : ν (⋃ k, Ech k)ᶜ = 0)
    (hnm : NullMeasurableSet {η | Sec η ∧ I.CaseAt (I.MixC ((Pc.D η).zetaU η)) η} (ν.map lab))
    (hgeom : ∀ (S : Set (Measure (unitAreaLocus A))) (hS : MeasurableSet S),
      S ⊆ {η | Sec η ∧ I.CaseAt (I.MixC ((Pc.D η).zetaU η)) η} →
      ∀ (_ : Fact (ν (lab ⁻¹' S) ≠ 0)) (k : ℕ), stageMeas ν lab S (Ech k) ≠ 0 →
      ∀ γ > 0, ∃ (B : ℝ) (q : ℕ), ∀ bud > 0,
        ∃ (Wst : Measure (unitAreaLocus A) → I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)) (p : ℕ)
          (D : GeomAtlas.AtlasData I.G lab Wst p)
          (Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)) (hpw : p = dw + 1)
          (Gd : Set (unitAreaLocus A))
          (HS : StageSrc D GD hL.meas Pc lq hlq Bq (¬ ℓ ≠ 0) ν S Gd) (εg : ℝ≥0∞)
          (Gr : Sat10Rel.StageGraph Fm ν lab S εg),
        (p = dw + 1 ∧ mixedIncRate s I.Λ ℓ ≤ ((p + 1 + 1 : ℕ) : ℝ) + I.Λ ℓ ∧
          ∀ (L : ℝ) (hL0 : 0 < L), ∀ᵐ ζ ∂ν, lab ζ ∈ S → ∀ j : ℕ,
            Sat10Inc.EnlFacts (Sat10Inc.enlMix D Pc.D (DmL Pc.D lq hlq Bq)
              (Sat10Inc.measurable_eMix GD hL.meas Pc (DmL Pc.D lq hlq Bq) hlq) hL0)
              (Sat10Inc.bwd j (lab ζ))) ∧ FirstAt D ∧
        SmallAl I ν lab S Pc.D (DmL Pc.D lq hlq Bq) ∧
        ∃ K : MixedConstants,
        K.m = mixPackDim s ℓ ∧ K.B = B ∧ K.q = q ∧ ∃ (hd : K.dc.d = I.G.V.dV)
          (Bg : GoodBridge Rs (atl D Wf) hd (stageMeas ν lab S)) (εb : ℝ≥0∞) (εI Cm : ℝ),
          Bg.kb = ℓ ∧ Bg.kr = ℓ ∧ 0 < εI ∧ 2 * Bg.δK < εb ∧ ∀ᶠ h : ℕ in atTop,
          ∃ T : StageMixV25L I Fm GD FI Fl hl D Wf ν hνM hνC hL S hS (Ech k) K
            (MixedCase.mixedIncRate s I.Λ ℓ) (I.Λ ℓ) (mixJacRate I.Λ ℓ) γ bud h Pc lq hlq
            Bq hBq (ℓ ≠ 0) εb εI (Real.exp Bg.Cr) (I.Λ ℓ) Cm I7 hpw Gd HS Gr,
            T.GsOK ∧ T.GdOK ∧ (∀ jl, Sat12Mix.GridGiven (T.Sk jl T.hBadm)) ∧
            (∃ c, Sat13Mix.InitBd (atl D Wf) T.Kr T.Gs c) ∧
            ∃ n tp cr R, Sat13Mix.InitCont (atl D Wf) T.Kr T.Gs n tp cr R) :
    ∀ᵐ z ∂ν, Sec (lab z) → ¬ I.CaseAt (I.MixC ((Pc.D (lab z)).zetaU (lab z))) (lab z) := by
  set Mix : Measure (unitAreaLocus A) → Prop :=
    fun η => I.CaseAt (I.MixC ((Pc.D η).zetaU η)) η with hMix
  have key : (ν.map lab) {η | Sec η ∧ Mix η} = 0 := by
    by_contra hne
    obtain ⟨S, hSsub, hSm, hSeq⟩ := hnm.exists_measurable_subset_ae_eq
    have hmass : ν (lab ⁻¹' S) ≠ 0 := by
      rw [← Measure.map_apply hL.meas hSm, measure_congr hSeq]
      exact hne
    have hF : Fact (ν (lab ⁻¹' S) ≠ 0) := ⟨hmass⟩
    obtain ⟨k, hk⟩ := exists_terminal_event ν hmass Ech hcov
    have hgap : ((mixPackDim s ℓ : ℕ) : ℝ) - mixJacRate I.Λ ℓ <
        MixedCase.mixedIncRate s I.Λ ℓ := by
      have e := mix_rate_gap s I.Λ hΛ0 ℓ
      split_ifs at e with h0
      · linarith
      · have := hΛℓ h0
        linarith
    refine no_mixed_experiments hgap (p₀ := (stageMeas ν lab S (Ech k)).toReal)
      (ENNReal.toReal_pos hk (measure_ne_top _ _)) fun γ hγ => ?_
    obtain ⟨B, q, hBq⟩ := hgeom S hSm hSsub hF k hk γ hγ
    refine ⟨B, q, fun bud hbud => ?_⟩
    obtain ⟨Wst, p, D, Wf, hpw, Gd, HS, εg, Gr, ⟨hp, hrate, hfacts⟩, hFA, hAl, K, h1, h2, h3, hd,
        Bg,
        εb, εI, Cm,
        hkb, hkr, e5, e6,
        hev⟩ := hBq bud hbud
    refine ⟨K, h1, h2, h3, ?_⟩
    obtain ⟨h₀, j₀, hl⟩ := gb7_loss hνM hνC Bg (mul_pos K.hKJ (Real.exp_pos (-Cm))) hγ e5 e6
    filter_upwards [hev, eventually_ge_atTop h₀] with hh ⟨V, hVo, hVd, hVG, hVI⟩ hhh
    refine V.experiment hLen hGrow hAl hFA hVo hVd hp hrate hfacts I7 hιb hιs hVG hVI (Real.exp_pos
        _)
      (fun hℓ0 => by simp [mixJacRate, hℓ0])
      (fun hℓ0 => by
        have h0 : ℓ = 0 := not_not.1 hℓ0
        refine ⟨by simp [mixJacRate, h0], ?_⟩
        rw [h1, hdw, h0]; simp [mixPackDim])
      (fun hℓ0 => by rw [h1, hdw, mixPackDim, ite_eq_right hℓ0]; omega) hγ.le
      (max V.jl₀ j₀) (le_max_left _ _) fun j => ?_
    have := hl hh hhh _ (le_max_right V.jl₀ j₀) j
    rwa [hkb, hkr] at this
  have hae : ∀ᵐ η ∂(ν.map lab), Sec η → ¬ Mix η := by
    rw [ae_iff]
    refine measure_mono_null (fun η hη => ?_) key
    simp only [mem_ofPred_eq, not_imp, not_not] at hη
    exact hη
  exact ae_of_ae_map hL.meas.aemeasurable hae

end ClosingV25L

end MixStage25

end MixRel22
end RationalBilliards
