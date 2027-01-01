/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec11_Relative.StageOrderOfChoices
import RationalBilliards.Sec11_Relative.PatchesCompactCover
import RationalBilliards.Sec11_Relative.PartnerPlaneGraph
import RationalBilliards.Sec11_Relative.MatchedRowBounds
import RationalBilliards.Sec11_Relative.DirectSum
import RationalBilliards.Sec11_Relative.TerminalInverseBorel
import RationalBilliards.Sec07_Leaves.ConicalPeriodBox
import RationalBilliards.Sec11_Relative.RetainedSourceConstants
import RationalBilliards.Sec11_Relative.PartnerBorel
import RationalBilliards.Sec08_Matching.MatchingCells

/-!
# The patches of the relative stage, constructed from the plaque atlas

`PatchIn`: finitely many Borel sets of plaque labels with cubes inside the chart that cover the
cubes meeting a given compact set, with the matching cells of the planes (`cellBin`, tex 2866–2877,
2898–2908, 2937–2942). `StageFacts` lists what the construction uses of the stage.
-/

open MeasureTheory Set Filter Matrix ProbabilityTheory
open scoped ENNReal NNReal MatrixGroups Topology

namespace RationalBilliards
namespace Rel24

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open Dynamics Moduli StratumCharts StageChartsV2 StageCodingV3 StratumSkel StratumDisc StratumDisc2
  DiscreteAssembly Thm18 Thm18.StratumInputs LabelMeas PatchCharts DiscreteBuilder21
  DiscreteBuilder24 StageMixedV6 ChartRestStage GeomAtlas GeomCharts Sat10Inc Sat11Com Sat12Rel
  PlaqueLabel

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)} {𝔐 : SurfaceModel g κ A}
  {I : StratumInputs 𝔐 μ} {lab : unitAreaLocus A → Measure (unitAreaLocus A)}
  {Wst : Measure (unitAreaLocus A) → I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)} {p : ℕ}

/-- **the matching bins of a patch at the integer `m`** (D; tex 2866–2877, 2898–2900): the code of
the
exact label, the integer, the cell -/
noncomputable def cellBin {Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)}
    {P : PlaqueAtlas I.G Wf p} (C : CodeIn P)
    (c : ℤ × (ℕ × P.𝒜) → ℕ) (m : ℤ) (a : ℕ × P.𝒜) : ℝ × ℤ × ℕ :=
  (C.LC.code (C.lblR a), m, c (m, a))

lemma measurable_cellBin {Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)}
    {P : PlaqueAtlas I.G Wf p} (C : CodeIn P)
    {c : ℤ × (ℕ × P.𝒜) → ℕ} (hc : Measurable c) (m : ℤ) : Measurable (cellBin C c m) :=
  (C.LC.hcode.comp C.hlblR).prodMk (measurable_const.prodMk (hc.comp measurable_prodMk_left))

/-- **the matching cell** (D; tex 4783–4784): the patch index and the cell of the plane of side
`c_r e^{-j}` -/
noncomputable def matchCode {Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)}
    {P : PlaqueAtlas I.G Wf p} (C : CodeIn P) (j : ℕ) (a : ℕ × P.𝒜) : ℕ :=
  Encodable.encode (C.pidx a, cellZ (C.cr * Real.exp (-(j : ℝ))) (C.gc a))

lemma measurable_matchCode {Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)}
    {P : PlaqueAtlas I.G Wf p} (C : CodeIn P) (j : ℕ) : Measurable (matchCode C j) :=
  (Measurable.of_discrete (f := fun q : ℕ × (Fin C.r' → ℤ) => Encodable.encode q)).comp
    (C.hpidx.prodMk (measurable_cellZ _ C.hgc))

/-- the coordinates of a plane do not depend on the name of its dimension -/
lemma projCoord_planeOf_cast {Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)}
    (P : PlaqueAtlas I.G Wf p) {dK n : ℕ} (hd : dK = I.G.V.dV) (hn : n = I.G.V.dV * I.G.V.dV)
    (e : dK * dK = n) (a : ℕ × P.𝒜) (i : Fin (dK * dK)) :
    StageIncV3.projCoord hn (StageIncV3.planeOf I.G P rfl a)
        (Fin.cast e i) = StageIncV3.projCoord rfl (StageIncV3.planeOf I.G P hd a) i := by
  subst hd
  subst e
  rfl

/-- the labels of a plaque atlas are a standard Borel space -/
lemma standardBorel_atl {Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)}
    (P : PlaqueAtlas I.G Wf p) : StandardBorelSpace P.𝒜 := inferInstance

instance (D : AtlasData I.G lab Wst p) (Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)) :
    StandardBorelSpace (atl D Wf).𝒜 := standardBorel_atl _

section In

variable (D : AtlasData I.G lab Wst p) (Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ))
  (ν : Measure (unitAreaLocus A)) [IsFiniteMeasure ν]
  (S : Set (Measure (unitAreaLocus A))) [Fact (ν (lab ⁻¹' S) ≠ 0)]

/-- the hits of the patch `Ap` (tex 2943–2945): whole cubes inside the chart, sources in the conull
set where the carried label is the label of the source -/
noncomputable abbrev hitP (C : CodeIn (atl D Wf)) (Ap : Set (Code I.G)) :
    ℕ → Set ((ℕ × (atl D Wf).𝒜) × (Fin p → ℝ)) :=
  hitD D Wf Ap fun _ => lblG0 ν (atl D Wf) C lab

/-- the outer label measure of the patch at the visit `j` (tex 2894–2896, 3684) -/
noncomputable abbrev lawP (C : CodeIn (atl D Wf)) (Ap : Set (Code I.G)) (j : ℕ) :
    Measure (ℕ × (atl D Wf).𝒜) :=
  (outerLaw (stageMeas ν lab S) (PlaqueAtlasT.earlyPt (atl D Wf) j) (hitP D Wf ν C Ap j)).fst

/-- **Data for the patches of a relative stage**, see the head of the file.

Classes: `hC, hcp, hr', hgc, hcpm` (D); `hAp, hfull, hcov, hcsm, hlab, hLc, hin, hCx,
hεT, hM` (C) -/
structure PatchIn (Cr : Set (unitAreaLocus A)) {nP : ℕ}
    {PS : unitAreaLocus A → Matrix (Fin (I.G.V.N - 2)) (Fin nP) ℝ}
    (P57 : Sat11Rel.Plane57 I.G PS) (s : ℕ)
    (Lo : Sat15Rel.SrcLo I.G PS (stageMeas ν lab S)) where
  /-- (D) the unused bound of the depths -/
  Bst : ℝ
  /-- (C) **the retained source domain** (tex 3211–3212, 3245) -/
  Rc : Sat7Rel.RelRet (atl D Wf) (stageMeas ν lab S)
  /-- (D) the code of the messages; its label is that of the plaque -/
  C : CodeIn (atl D Wf)
  hC : C.lblR = lblR_of_atlas D.toLabelAtlasL
  /-- (C) the patches: finitely many Borel sets of labels, with cubes inside the chart (tex
  2943–2950) -/
  Kp : ℕ
  Ap : Fin Kp → Set (Code I.G)
  hAp : ∀ i, MeasurableSet (Ap i)
  hfull : ∀ i, Ap i ⊆ (cubeReadD D).full
  /-- (D) the matching cells: "the same cell of `D` of side `cd`" (tex 4783–4784) -/
  cp : Fin Kp → ℕ → ℕ → ℤ × (ℕ × (atl D Wf).𝒜) → ℕ
  hcp : ∀ i N j, Measurable (cp i N j)
  /-- (D) the cells of the message code are those of the plane `D`, read by the entries of its
  projector, and the matching cells are these cells in the same patch (tex 4783–4784) -/
  hr' : C.r' = I.G.V.dV * I.G.V.dV
  hgc : ∀ a, C.gc a = StageIncV3.projCoord hr' (StageIncV3.planeOf I.G (atl D Wf) rfl a)
  hcpm : ∀ i N j q, cp i N j q = matchCode C j q.2
  /-- (C) **the terminal cutoff** ("fixed terminal cutoff", tex 4746–4747, 2010–2011): it fixes the
  retained terminal points `Tm` and the flat terminal choice `Hc, Kc` of `σ_*`, which are
  **constructed** by a formula, as Borel functions, together with their bound (`PatchIn.hcorr`) and
  the flatness on the components (`PatchIn.hshear`, tex 1936–1940). Any loss of terminal points can
  be prescribed (`Sat14Rel.exists_term_loss`) -/
  Cσ : ℝ
  /-- (C) "Choose compact transverse bounds before a sufficiently small fixed `c`" (tex 4784–4785)
  -/
  B85 : Sat13Rel.Bd85 ‖Sat6RelRankOne.formCLM (StageDiscV7.omK I.G (K := Sat13Rel.K85 I.G) rfl)‖
  /-- (C) the margin `ρs` of the sheets, the size `rp` of the patches, the margin `δs` of the cube
  coordinates and the constants `c₁, C₂` of the plaques (tex 2943–2955, 4785) -/
  ρs : ℝ
  hρs : 0 < ρs
  rp : ℝ
  δs : ℝ
  hδs : B85.ηm ≤ δs
  /-- (C) "a sufficiently small fixed `c`" (tex 4785): the side of the cells at the first visit -/
  hcsm : 2 * ((I.G.V.dV : ℝ) * I.G.V.dV * (C.cr * Real.exp (-(Rc.j₀ : ℝ)))) ≤ B85.β
  /-- (C) **the cubes of the patches lie in one compact set of marked points** ("A finite family
  suffices on the retained compact sets, using frame patches of compact closure", tex 2954–2955);
  met by `Sat10Inc.cubesIn` for cubes of small side (`Sat13Rel.exists_cover`) -/
  Lc : Set I.G.Mt
  hLc : IsCompact Lc
  /-- (C) **two labels of one patch are close** ("use a common small second-row patch", "a finite
family suffices on the retained compact sets, using frame patches of compact closure", tex
2943–2957, 4785). Such patches exist together with `hAp, hfull, hcov`: `Sat15Com.exists_relPatches`
-/
  hpair : ∀ i, ∀ a ∈ Ap i, ∀ a' ∈ Ap i, Sat15Com.PairBd (atl D Wf) Lc ρs rp δs B85.c₁
    (B85.C₂ / (I.G.V.dV + 1)) a a'
  hCy : ∀ q ∈ Lc, eucl (I.G.dev q).2 ≤ B85.Cy
  hrp : (I.G.V.dV + 1) * rp ≤ B85.ηp
  /-- (C) the patches are small compared with the conical period boxes over `Lc` (tex 2187–2188,
2943–2957). with it the boxes are proved (`PatchIn.hbox_ex`) -/
  hrbox : rp ≤ (Sat15Rel.boxNum hLc hρs).2
  /-- (C) "Choose compact transverse bounds" (tex 4784): the bound of the first rows after the
  compact set; `cptC` is the constant of the period charts over it (tex 812) -/
  hCx : Sat15Rel.cptC I.G hLc ≤ B85.Cx
  /-- (C) the loss of the sources over which `S^{[j]}` or the slope of the lift is large, uniform in
  the visit (tex 4747–4749: "a further fixed cutoff") -/
  εT : ℝ≥0∞
  hεT : εT ≠ 0
  /-- (C) the transverse bound `M` after the compact set, the terminal cutoff and this loss (tex
4747–4751, 4784–4785): `Lo.C` are the constants `C_S, C_l` of the tails. the bound of
`V = D ⊕ C_j ⊕ Q` itself is **proved** -/
  hM : Sat15Rel.trM (Sat15Rel.cptC I.G hLc) (Lo.C (2 * (Cσ ^ 3) ^ 2) εT).1
    (Lo.C (2 * (Cσ ^ 3) ^ 2) εT).2 ≤ B85.M
  /-- (C) the marked terminal points stay in a compact set inside the fundamental domain of the
  section ("ending in the chosen terminal chart", tex 3141–3153, 4745–4746); the share outside is a
  number of `PatchAsk.hRcl`, as small as wanted for a section that is regular for `ν`
  (`Sat15Com.SecRegAt.exists_compact`) -/
  Lσ : Set I.G.Mt
  hLσ : IsCompact Lσ
  hLσf : Lσ ⊆ interior (GeomAtlas.fdom I.G)
  /-- (C) "then sufficiently late visits" (tex 4530–4533, 4886–4887): from the first visit on the
  prefix bound `‖T|_{C_j}‖ ≤ 1` fails with probability at most `ε_T` -/
  hJ₀ : Lo.J (2 * (Cσ ^ 3) ^ 2) εT ≤ Rc.j₀
  /-- (C) the size of the patches and the side of the cells after all compact bounds ("Choose
compact transverse bounds before a sufficiently small fixed `c`", tex 4784–4785). with these
numbers **the continuation fact is proved** (tex 3235–3243: "the interpolation … gives an actual
trajectory … with matrix `T`"): `PatchAsk.shr_cont` -/
  hη₁ : ‖Sat6RelRankOne.formCLM (StageDiscV7.omK I.G (K := Sat13Rel.K85 I.G) rfl)‖ *
    (3 * B85.Cx) * B85.ηp ≤ (Lo.cont.num Lc Lσ ρs B85.M B85.Cx (max Cσ 0)).1
  hrη : rp ≤ (Lo.cont.num Lc Lσ ρs B85.M B85.Cx (max Cσ 0)).1
  hβ₁ : 2 * ((I.G.V.dV : ℝ) * I.G.V.dV * C.cr) ≤
    (Lo.cont.num Lc Lσ ρs B85.M B85.Cx (max Cσ 0)).2
  /-- (C) the patches cover the cubes that meet the compact set `Cr` ("A finite family suffices on
  the retained compact sets", tex 2954–2955); exists for cubes of small side with bounded hits,
  `Sat13Rel.exists_cover`.  The share of the sources outside the patches is then proved
  (`Sat13Rel.hunc_of_cov`) -/
  hcov : meetL D Cr ⊆ ⋃ i, Ap i

/-- **The patches of a relative stage, as asked**: `PatchIn` with the budget of the retained source
domain.

Classes: `hRcl` (C): the losses of the source domain (tex 4056–4057, 4745–4749: "outside a set of
arbitrarily small measure"): the part left out by the prover, the terminal cutoff (as small as
wanted for large `Cσ`, `Sat14Rel.exists_cutoff`), the margin (`2 p ηm`, uniform in the visit and in
the number of patches), the tails. Order: `Cr`, the cubes, `Lc`, `ηm`, `ηp` and the patches, `Cσ`,
`εT`, `M`, `β`, the side of the cells. -/
structure PatchAsk (εunc : ℝ≥0∞) (Cr : Set (unitAreaLocus A)) {nP : ℕ}
    {PS : unitAreaLocus A → Matrix (Fin (I.G.V.N - 2)) (Fin nP) ℝ}
    (P57 : Sat11Rel.Plane57 I.G PS) (s : ℕ) (Lo : Sat15Rel.SrcLo I.G PS (stageMeas ν lab S))
    extends PatchIn D Wf ν S Cr P57 s Lo where
  hRcl : 4 * (Rc.εG + stageMeas ν lab S (Sat14Rel.TmC PS P57 Cσ)ᶜ +
    stageMeas ν lab S {Y | I.G.sec Y ∉ Lσ} +
      ENNReal.ofReal (2 * p * B85.ηm) + (εT + εT)) ≤ εunc

variable {D Wf ν S} {εunc : ℝ≥0∞} {Cr : Set (unitAreaLocus A)} {nP : ℕ}
  {PS : unitAreaLocus A → Matrix (Fin (I.G.V.N - 2)) (Fin nP) ℝ} {P57 : Sat11Rel.Plane57 I.G PS}
  {s : ℕ} {Lo : Sat15Rel.SrcLo I.G PS (stageMeas ν lab S)}

namespace PatchIn

variable (Q : PatchIn D Wf ν S Cr P57 s Lo)

/-- (C) the terminal correction of the splitting `σ_*` in `E_n` (tex 1984–1993, 4746–4747) -/
noncomputable def Hc : unitAreaLocus A → Matrix (Fin nP) (Fin nP) ℝ := Sat15Rel.borH PS Q.Cσ

/-- (C) the terminal correction of the splitting `σ_*` in `K` -/
noncomputable def Kc : unitAreaLocus A → Matrix (Fin I.G.V.r) (Fin nP) ℝ :=
  Sat15Rel.borK PS Q.Cσ

open Classical in
/-- **the cube coordinate of the corrected partner on the plaque of the drawn label** (tex
4786–4788): "project `x` to `D'` along `C_j ⊕ Q` and divide by the pairing with `y'`", by the
formula `Sat15Rel.matchZ` -/
noncomputable def Φc (_ : Fin Q.Kp) (_ j : ℕ)
    (q : ((ℕ × (atl D Wf).𝒜) × (Fin p → ℝ)) × (ℕ × (atl D Wf).𝒜)) : Fin p → ℝ :=
  if Measurable PS then Sat15Rel.matchZ (atl D Wf) PS Q.Hc Q.Kc j q.1.1 q.2
    ((atl D Wf).plaqueEv (q.1.1.2, q.1.2)) else 0

theorem hΦc (i : Fin Q.Kp) (N j : ℕ) : Measurable (Q.Φc i N j) := by
  unfold Φc
  by_cases h : Measurable PS
  · simp only [h, ↓reduceIte]
    have hz : Measurable fun q : ((ℕ × (atl D Wf).𝒜) × (Fin p → ℝ)) × (ℕ × (atl D Wf).𝒜) =>
        (atl D Wf).plaqueEv (q.1.1.2, q.1.2) := (atl D Wf).measurable_plaqueEv.comp
      ((measurable_snd.comp (measurable_fst.comp measurable_fst)).prodMk
        (measurable_snd.comp measurable_fst))
    exact Sat15Rel.measurable_matchZ (atl D Wf) h (Sat15Rel.measurable_borH h _)
      (Sat15Rel.measurable_borK h _) j (measurable_fst.comp measurable_fst) measurable_snd hz
  · simp only [h, ↓reduceIte]
    exact measurable_const

/-- (C) the retained terminal points -/
def Tm : Set (unitAreaLocus A) := Sat14Rel.TmC PS P57 Q.Cσ

/-- the terminal complements are flat on the components (tex 1936–1940) -/
theorem hshear : Sat13Rel.ShearOK I.G PS Q.Hc Q.Kc Q.Tm := Sat15Rel.shearOK_bor PS P57 Q.Cσ

/-- the bound of the terminal choice: "a terminal right inverse `σ_*` of norm at most `M`" (tex
1995) -/
def Mt : ℝ := 2 * (Q.Cσ ^ 3) ^ 2

theorem hMt : 0 ≤ Q.Mt := by unfold Mt; positivity

/-- the terminal correction is bounded (tex 1995) -/
theorem hcorr (Y : unitAreaLocus A) (b : Fin nP → ℝ) :
    eucl (PS Y *ᵥ (Q.Hc Y *ᵥ b)) ≤ Q.Mt * RelPrefix58.qY I.G PS 0 Y b ∧
      eucl (Q.Kc Y *ᵥ b) ≤ Q.Mt * RelPrefix58.qY I.G PS 0 Y b :=
  Sat15Rel.corr_bor PS Q.Cσ Y b

/-- the cubes of the patches lie in the compact set `Lc` (tex 2954–2955) -/
theorem hin (i : Fin Q.Kp) (a : Code I.G) (ha : a ∈ Q.Ap i) (z : Fin p → ℝ) (hz : z ∈ Ib p) :
    (atl D Wf).plaqueEv (a, z) ∈ Q.Lc :=
  (Q.hpair i a ha a ha).mem z
    ⟨fun k => (hz k (mem_univ k)).1, fun k => (hz k (mem_univ k)).2.le⟩

variable (εunc) in
/-- **the retained sources are good points with retained terminal points and compact bounds, of
small loss** (tex 3211–3212, 4745–4751, 4784–4787); proved for `Q.shr` (`PatchIn.shr_srcOK`), a
hypothesis of the constructions of this file -/
structure SrcOK0 : Prop where
  good : ∀ i j, ∀ y ∈ hitP D Wf ν Q.C (Q.Ap i) j ∩ Q.Rc.Rg,
    I.G.pr ((atl D Wf).plaqueEv (y.1.2, y.2)) ∈ I.G.good
  term : ∀ i j, ∀ y ∈ hitP D Wf ν Q.C (Q.Ap i) j ∩ Q.Rc.Rg,
    SL2.aSL (j : ℝ) • I.G.pr ((atl D Wf).plaqueEv (y.1.2, y.2)) ∈ Q.Tm
  geo : ∀ i j, ∀ y ∈ hitP D Wf ν Q.C (Q.Ap i) j ∩ Q.Rc.Rg,
    Sat13Rel.SrcGeo (atl D Wf) (K := Sat13Rel.K85 I.G) rfl Q.B85 s PS Q.Hc Q.Kc j y.1 y.2
  loss : 4 * Q.Rc.εG ≤ εunc
  dimV : I.G.V.dV ≤ p + 1 + nP + (Module.finrank ℝ I.G.V.K - s)
  /-- the frames of the projected flag are Borel -/
  mPS : Measurable PS
  /-- `dim Q = dim K - s` at the labels of the retained sources (tex 4497, 4785) -/
  dimQ : ∀ i j, ∀ y ∈ hitP D Wf ν Q.C (Q.Ap i) j ∩ Q.Rc.Rg,
    Module.finrank ℝ (StageGraphObjs.relQnat I.G (atl D Wf) (K := Sat13Rel.K85 I.G) rfl y.1) =
      Module.finrank ℝ I.G.V.K - s

variable {Q} in
/-- the full record of a retained source -/
theorem SrcOK0.srcBd (h : Q.SrcOK0 εunc) (i : Fin Q.Kp) (j : ℕ)
    (y : (ℕ × (atl D Wf).𝒜) × (Fin p → ℝ)) (hy : y ∈ hitP D Wf ν Q.C (Q.Ap i) j ∩ Q.Rc.Rg) :
    Sat13Rel.SrcBd (atl D Wf) (K := Sat13Rel.K85 I.G) rfl Q.B85 s PS Q.Hc Q.Kc Q.Tm j y.1 y.2 :=
  { h.geo i j y hy with
    good := h.good i j y hy
    term := h.term i j y hy
    tr := Sat14Rel.transv_of_bd (atl D Wf) (K := Sat13Rel.K85 I.G) rfl (Q.hfull i hy.1.2.1).1
      (h.good i j y hy) (h.term i j y hy).1.2.2.2.1 (h.term i j y hy).1.2.2.2.2.1 h.dimV
      (h.geo i j y hy).trb }

variable (εunc) in
/-- **the retained sources with the continuation fact** (tex 3235–3243): the corrected partner has
the transport matrix of its source; proved for `Q.shr` (`PatchAsk.shr_srcOK`) -/
structure SrcOK : Prop extends Q.SrcOK0 εunc where
  cont : ∀ i N j m, Q.Rc.j₀ ≤ j →
    ∀ᵐ q ∂(lawP D Wf ν S Q.C (Q.Ap i) j ⊗ₘ matchKernel (lawP D Wf ν S Q.C (Q.Ap i) j)
      (measurable_cellBin Q.C (Q.hcp i N j) m)), ∀ x, (q.1, x) ∈ hitP D Wf ν Q.C (Q.Ap i) j ∩
          Q.Rc.Rg →
        Sat13Rel.trMat I.G j ((atl D Wf).plaqueEv (q.2.2, Q.Φc i N j ((q.1, x), q.2))) =
          Sat13Rel.trMat I.G j ((atl D Wf).plaqueEv (q.1.2, x))

variable {Q} in
/-- the full record of a retained source -/
theorem SrcOK.srcBd (h : Q.SrcOK εunc) (i : Fin Q.Kp) (j : ℕ)
    (y : (ℕ × (atl D Wf).𝒜) × (Fin p → ℝ)) (hy : y ∈ hitP D Wf ν Q.C (Q.Ap i) j ∩ Q.Rc.Rg) :
    Sat13Rel.SrcBd (atl D Wf) (K := Sat13Rel.K85 I.G) rfl Q.B85 s PS Q.Hc Q.Kc Q.Tm j y.1 y.2 :=
  h.toSrcOK0.srcBd i j y hy

/-- the patch layer (tex 3680–3691) with the outer kernels constructed -/
noncomputable def layer : Sat7DiscMsg.PatchLayer (atl D Wf) :=
  patchLayer D Wf Q.Kp Q.Ap Q.hAp (Gd := fun _ => lblG0 ν (atl D Wf) Q.C lab)
    (fun _ => measurableSet_lblG0 ν (atl D Wf) Q.C lab) Q.cp Q.hcp
    (fun i N j => cellKernel (lawP D Wf ν S Q.C (Q.Ap i) j) (cellBin Q.C (Q.cp i N j)))
    (fun i N j q => (q.2, Q.Φc i N j (PlaqueAtlasT.earlyPt (atl D Wf) j q.1, q.2)))
    (fun i N j => measurable_snd.prodMk ((Q.hΦc i N j).comp
      (((PlaqueAtlasT.measurable_earlyPt (atl D Wf) j).comp measurable_fst).prodMk
        measurable_snd)))

variable (hνM : ν (μ.support)ᶜ = 0)
  (hνC : ∀ᵐ x ∂ν, ∀ q : I.G.Mt, I.G.pr q = x → I.G.comp q ∈ I.G.completeC)
  (hna : Sat7Rel.SecNoAtom (atl D Wf) (stageMeas ν lab S))

/-- the kernel of the patch, its labels read as plaque labels -/
noncomputable abbrev kapP (i : Fin Q.Kp) (N j : ℕ) :
    Kernel (ℤ × (ℕ × (atl D Wf).𝒜)) (ℕ × (atl D Wf).𝒜) :=
  (cellKernel (lawP D Wf ν S Q.C (Q.Ap i) j) (cellBin Q.C (Q.cp i N j))).comap
    (Q.layer.ψp Q.C i N j) (Q.layer.measurable_ψp Q.C i N j)

/-- the corrected earlier point of the patch, its labels read as plaque labels -/
noncomputable abbrev PhiP (i : Fin Q.Kp) (N j : ℕ)
    (q : unitAreaLocus A × (ℕ × (atl D Wf).𝒜)) : (ℕ × (atl D Wf).𝒜) × (Fin p → ℝ) :=
  Q.layer.Φp i N j q

omit [IsFiniteMeasure ν] [Fact (ν (lab ⁻¹' S) ≠ 0)] in
/-- the law of the labels of the hits of a patch -/
lemma lawP_eq (C : CodeIn (atl D Wf)) {Ap : Set (Code I.G)} (hAp : MeasurableSet Ap) (j : ℕ) :
    lawP D Wf ν S C Ap j = ((stageMeas ν lab S).restrict
      (patchHs (fun j => PlaqueAtlasT.earlyPt (atl D Wf) j) (hitP D Wf ν C Ap) j)).map
        fun ω => (PlaqueAtlasT.earlyPt (atl D Wf) j ω).1 := by
  have hι := PlaqueAtlasT.measurable_earlyPt (atl D Wf) j
  have h0 : outerLaw (stageMeas ν lab S) (PlaqueAtlasT.earlyPt (atl D Wf) j) (hitP D Wf ν C Ap j) =
      ((stageMeas ν lab S).restrict (PlaqueAtlasT.earlyPt (atl D Wf) j ⁻¹' hitP D Wf ν C Ap j)).map
        (PlaqueAtlasT.earlyPt (atl D Wf) j) :=
    Measure.restrict_map hι
      (measurableSet_hitD D Wf hAp (fun _ => measurableSet_lblG0 ν _ C lab) j)
  rw [lawP, h0, Measure.fst, Measure.map_map measurable_fst hι]
  rfl

variable (D Wf ν S) in
/-- **the plane of the plaque label of an earlier point contains the second row** (tex 2457–2490,
2821: `W = [S(η) + ℝy + E]`); proved at the top (`Sat13Rel.ae_row_mem`) -/
def _root_.RationalBilliards.Rel24.RowIn : Prop := ∀ j : ℕ, ∀ᵐ ω ∂(stageMeas ν lab S),
  PlaqueAtlasT.earlyPt (atl D Wf) j ω ∈ PlaqueAtlasT.hitReg (atl D Wf) j →
    Sat10Rel.cst I.G (K := Sat13Rel.K85 I.G) rfl
      (StageTestsV4.labRow I.G (atl D Wf) (PlaqueAtlasT.earlyPt (atl D Wf) j ω).1) ∈
        StageGraphObjs.colSp (StageGoodBlocks.coneMatK I.G (atl D Wf) (K := Sat13Rel.K85 I.G) rfl
          (PlaqueAtlasT.earlyPt (atl D Wf) j ω).1)

omit [IsFiniteMeasure ν] [Fact (ν (lab ⁻¹' S) ≠ 0)] in
/-- membership of the second row in the plane as an equation of Borel maps -/
lemma row_mem_iff {a : ℕ × (atl D Wf).𝒜} (ha : (atl D Wf).cmp a.2 ∈ I.G.completeC) :
    Sat10Rel.cst I.G (K := Sat13Rel.K85 I.G) rfl (StageTestsV4.labRow I.G (atl D Wf) a) ∈
        StageGraphObjs.colSp (StageGoodBlocks.coneMatK I.G (atl D Wf)
            (K := Sat13Rel.K85 I.G) rfl a) ↔
      StageMixedV7.projM (StageGoodBlocks.coneMatK I.G (atl D Wf) (K := Sat13Rel.K85 I.G) rfl a) *ᵥ
        rowCast I.G (K := Sat13Rel.K85 I.G) rfl (StageTestsV4.labRow I.G (atl D Wf) a) =
          rowCast I.G (K := Sat13Rel.K85 I.G) rfl (StageTestsV4.labRow I.G (atl D Wf) a) := by
  rw [StageGraphObjs.mem_colSp_iff_perp (Or.inl (StageDiscV7.isUnit_gram_coneMatK I.G (atl D Wf)
      (K := Sat13Rel.K85 I.G) rfl ha)),
    StageGraphObjs.mCLM_apply, WithLp.toLp_eq_zero, Matrix.sub_mulVec, Matrix.one_mulVec,
    sub_eq_zero]
  exact eq_comm

/-- facts about the first label of a matched pair -/
lemma ae_fst_compProd {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {L : Measure α}
    [SFinite L] {K : Kernel α β} [IsMarkovKernel K] {q : α → Prop} (h : ∀ᵐ a ∂L, q a) :
    ∀ᵐ x ∂(L ⊗ₘ K), q x.1 :=
  ae_of_ae_map measurable_fst.aemeasurable (by
    rw [show Measure.map Prod.fst (L ⊗ₘ K) = L from Measure.fst_compProd _ _]; exact h)

/-- the second row lies in the plane for almost every label of the hits of a patch -/
lemma ae_row_lawP (hrow : RowIn D Wf ν S) (C : CodeIn (atl D Wf)) {Ap : Set (Code I.G)}
    (hAp : MeasurableSet Ap) (hfull : Ap ⊆ (cubeReadD D).full) (j : ℕ) :
    ∀ᵐ a ∂(lawP D Wf ν S C Ap j), Sat10Rel.cst I.G (K := Sat13Rel.K85 I.G) rfl
      (StageTestsV4.labRow I.G (atl D Wf) a) ∈ StageGraphObjs.colSp (StageGoodBlocks.coneMatK I.G
        (atl D Wf) (K := Sat13Rel.K85 I.G) rfl a) := by
  have hι := PlaqueAtlasT.measurable_earlyPt (atl D Wf) j
  have hm1 := StageGraphObjs.measurable_projM.comp (StageGoodBlocks.measurable_coneMatK I.G
    (atl D Wf) (K := Sat13Rel.K85 I.G) rfl)
  have hm2 : Measurable fun a : ℕ × (atl D Wf).𝒜 => rowCast I.G (K := Sat13Rel.K85 I.G) rfl
      (StageTestsV4.labRow I.G (atl D Wf) a) :=
    measurable_pi_iff.2 fun k => (measurable_pi_apply _).comp
      (StageTestsV4.measurable_labRow I.G (atl D Wf))
  have hms : MeasurableSet {a : ℕ × (atl D Wf).𝒜 | StageMixedV7.projM (StageGoodBlocks.coneMatK I.G
      (atl D Wf) (K := Sat13Rel.K85 I.G) rfl a) *ᵥ rowCast I.G (K := Sat13Rel.K85 I.G) rfl
        (StageTestsV4.labRow I.G (atl D Wf) a) =
          rowCast I.G (K := Sat13Rel.K85 I.G) rfl (StageTestsV4.labRow I.G (atl D Wf) a)} := by
    refine measurableSet_eq_fun (measurable_pi_iff.2 fun k => ?_) hm2
    have h : Measurable fun a : ℕ × (atl D Wf).𝒜 => ∑ l, (StageMixedV7.projM ∘
        StageGoodBlocks.coneMatK I.G (atl D Wf) (K := Sat13Rel.K85 I.G) rfl) a k l *
          rowCast I.G (K := Sat13Rel.K85 I.G) rfl (StageTestsV4.labRow I.G (atl D Wf) a) l :=
      Finset.measurable_fun_sum _ fun l _ =>
        (hm1.eval_matrix (i := k) (j := l)).mul (measurable_pi_iff.1 hm2 l)
    exact h
  have hc : ∀ᵐ ω ∂((stageMeas ν lab S).restrict
      (patchHs (fun j => PlaqueAtlasT.earlyPt (atl D Wf) j) (hitP D Wf ν C Ap) j)),
      (atl D Wf).cmp (PlaqueAtlasT.earlyPt (atl D Wf) j ω).1.2 ∈ I.G.completeC ∧
      PlaqueAtlasT.earlyPt (atl D Wf) j ω ∈ PlaqueAtlasT.hitReg (atl D Wf) j :=
    (ae_restrict_mem (hι (measurableSet_hitD D Wf hAp (fun _ => measurableSet_lblG0 ν _ C lab)
      j))).mono fun ω hω => ⟨(hfull hω.2.1).1, hω.1, (hfull hω.2.1).1⟩
  have h1 : ∀ᵐ a ∂(lawP D Wf ν S C Ap j), (atl D Wf).cmp a.2 ∈ I.G.completeC ∧
      StageMixedV7.projM (StageGoodBlocks.coneMatK I.G
      (atl D Wf) (K := Sat13Rel.K85 I.G) rfl a) *ᵥ rowCast I.G (K := Sat13Rel.K85 I.G) rfl
        (StageTestsV4.labRow I.G (atl D Wf) a) =
          rowCast I.G (K := Sat13Rel.K85 I.G) rfl (StageTestsV4.labRow I.G (atl D Wf) a) := by
    rw [lawP_eq C hAp j]
    refine (ae_map_iff (measurable_fst.comp hι).aemeasurable
      ((((atl D Wf).hcmp.comp measurable_snd) I.G.measurableSet_completeC).inter hms)).2 ?_
    filter_upwards [hc, ae_restrict_of_ae (hrow j)] with ω h2 h3
    exact ⟨h2.1, (row_mem_iff h2.1).1 (h3 h2.2)⟩
  exact h1.mono fun a ha => (row_mem_iff ha.1).2 ha.2

omit [IsFiniteMeasure ν] [Fact (ν (lab ⁻¹' S) ≠ 0)] in
/-- the branch with the marking `γ` is measurable -/
lemma measurableSet_branch (a : ℕ × (atl D Wf).𝒜) (j : ℕ) (γ : I.G.Γ) :
    MeasurableSet {x : Fin p → ℝ | γ • I.G.sec (SL2.aSL (j : ℝ) •
      I.G.pr ((atl D Wf).plaqueEv (a.2, x))) = SL2.aSL (j : ℝ) • (atl D Wf).plaqueEv (a.2, x)} := by
  have h1 : Measurable fun x : Fin p → ℝ => (atl D Wf).plaqueEv (a.2, x) :=
    (atl D Wf).measurable_plaqueEv.comp measurable_prodMk_left
  refine measurableSet_eq_fun ((I.G.deck_cont γ).measurable.comp (I.G.sec_meas.comp
    ((continuous_const_smul (SL2.aSL (j : ℝ))).measurable.comp
        (I.G.pr_cont.measurable.comp h1)))) ?_
  exact (I.G.continuous_smul_const _).measurable.comp h1

/-- facts about the second label of a matched pair: the kernel preserves the label measure (tex
2898–2908) -/
lemma ae_snd_match {α β : Type} [MeasurableSpace α] [Nonempty α] [StandardBorelSpace α]
    [MeasurableSpace β] [StandardBorelSpace β] {L : Measure α} [IsFiniteMeasure L] {ψ : α → β}
    (hψ : Measurable ψ) {q : α → Prop} (h : ∀ᵐ a ∂L, q a) :
    ∀ᵐ x ∂(L ⊗ₘ matchKernel L hψ), q x.2 :=
  ae_of_ae_map measurable_snd.aemeasurable (by
    have h1 := Measure.snd_compProd L (matchKernel L hψ)
    rw [bind_matchKernel L hψ] at h1
    rw [show Measure.map Prod.snd (L ⊗ₘ matchKernel L hψ) = L from h1]; exact h)

omit [IsFiniteMeasure ν] [Fact (ν (lab ⁻¹' S) ≠ 0)] in
/-- labels in one cell have close planes -/
lemma close_of_cells {P : PlaqueAtlas I.G Wf p} {C : CodeIn P}
    (hr' : C.r' = I.G.V.dV * I.G.V.dV)
    (hgc : ∀ a, C.gc a = StageIncV3.projCoord hr' (StageIncV3.planeOf I.G P rfl a)) {sc : ℝ}
        (hs : 0 < sc)
    {a a' : ℕ × P.𝒜} (h : cellZ sc (C.gc a) = cellZ sc (C.gc a')) :
    ∀ v ∈ StageIncV3.planeOf I.G P (dK := (Sat13Rel.K85 I.G).d) rfl a',
      distTo (StageIncV3.planeOf I.G P (dK := (Sat13Rel.K85 I.G).d) rfl a) v ≤
        (((Sat13Rel.K85 I.G).d : ℝ) * (Sat13Rel.K85 I.G).d * sc) * eucl v := by
  refine Sat13Rel.distTo_le_of_projCoord fun k => ?_
  have h7 := Sat12Disc.abs_sub_le_of_cellZ hs h (Fin.cast hr'.symm k)
  rw [hgc, hgc] at h7
  exact h7

omit [IsFiniteMeasure ν] [Fact (ν (lab ⁻¹' S) ≠ 0)] in
/-- matched labels lie in one cell -/
lemma cell_of_match {P : PlaqueAtlas I.G Wf p} {C : CodeIn P} {j : ℕ} {m : ℤ} {a a' : ℕ × P.𝒜}
    {c : ℤ × (ℕ × P.𝒜) → ℕ} (hc : ∀ q, c q = matchCode C j q.2)
    (h : cellBin C c m a' = cellBin C c m a) :
    cellZ (C.cr * Real.exp (-(j : ℝ))) (C.gc a) = cellZ (C.cr * Real.exp (-(j : ℝ))) (C.gc a') := by
  have h5 : c (m, a') = c (m, a) := congrArg (fun x : ℝ × ℤ × ℕ => x.2.2) h
  rw [hc, hc] at h5
  exact (Prod.ext_iff.1 (Encodable.encode_injective h5)).2.symm

omit [IsFiniteMeasure ν] [Fact (ν (lab ⁻¹' S) ≠ 0)] in
/-- the graph difference of two labels in one small cell -/
lemma graph_of_cells {P : PlaqueAtlas I.G Wf p} {C : CodeIn P} (hr' : C.r' = I.G.V.dV * I.G.V.dV)
    (hgc : ∀ a, C.gc a = StageIncV3.projCoord hr' (StageIncV3.planeOf I.G P rfl a)) {β : ℝ}
        (hβ : β ≤ 1 / 2)
    {j₀ j : ℕ} (hj : j₀ ≤ j)
    (hsm : 2 * ((I.G.V.dV : ℝ) * I.G.V.dV * (C.cr * Real.exp (-(j₀ : ℝ)))) ≤ β)
    {a a' : ℕ × P.𝒜} (ha : P.cmp a.2 ∈ I.G.completeC) (ha' : P.cmp a'.2 ∈ I.G.completeC)
    (h : cellZ (C.cr * Real.exp (-(j : ℝ))) (C.gc a) =
      cellZ (C.cr * Real.exp (-(j : ℝ))) (C.gc a')) :
    ∀ v ∈ StageGraphObjs.colSp (StageGoodBlocks.coneMatK I.G P (K := Sat13Rel.K85 I.G) rfl a),
      ‖Real.exp (-(j : ℝ)) • StageGraphObjs.mCLM (StageGraphObjs.relHm I.G P
        (K := Sat13Rel.K85 I.G) rfl j a a') v‖ ≤ β * ‖v‖ := by
  have hs : 0 < C.cr * Real.exp (-(j : ℝ)) := mul_pos C.hcr (Real.exp_pos _)
  have h8 := close_of_cells hr' hgc hs h
  have h10 : C.cr * Real.exp (-(j : ℝ)) ≤ C.cr * Real.exp (-(j₀ : ℝ)) := by
    have : ((j₀ : ℕ) : ℝ) ≤ j := Nat.cast_le.2 hj
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) C.hcr.le
  have h9 : 2 * ((I.G.V.dV : ℝ) * I.G.V.dV * (C.cr * Real.exp (-(j : ℝ)))) ≤ β :=
    le_trans (by gcongr) hsm
  have h12 : 0 ≤ (I.G.V.dV : ℝ) * I.G.V.dV * (C.cr * Real.exp (-(j : ℝ))) := by positivity
  intro v hv
  exact (Sat13Rel.graph_le_of_close ha ha' (δ := (I.G.V.dV : ℝ) * I.G.V.dV *
    (C.cr * Real.exp (-(j : ℝ)))) h12 (by linarith) h8 j v hv).trans
      (mul_le_mul_of_nonneg_right h9 (norm_nonneg _))

omit [IsFiniteMeasure ν] [Fact (ν (lab ⁻¹' S) ≠ 0)] in
/-- the labels of the hits of a patch lie in the patch -/
lemma ae_mem_lawP (C : CodeIn (atl D Wf)) {Ap : Set (Code I.G)} (hAp : MeasurableSet Ap) (j : ℕ) :
    ∀ᵐ a ∂(lawP D Wf ν S C Ap j), a.2 ∈ Ap := by
  have hι := PlaqueAtlasT.measurable_earlyPt (atl D Wf) j
  rw [lawP_eq C hAp j]
  refine (ae_map_iff (measurable_fst.comp hι).aemeasurable (measurable_snd hAp)).2 ?_
  exact (ae_restrict_mem (hι (measurableSet_hitD D Wf hAp (fun _ =>
    measurableSet_lblG0 ν _ C lab) j))).mono fun ω hω => hω.2.1

/-- both labels of a matched pair lie in the patch -/
lemma ae_mem_pair (i : Fin Q.Kp) (N j : ℕ) (m : ℤ) :
    ∀ᵐ q ∂(lawP D Wf ν S Q.C (Q.Ap i) j ⊗ₘ matchKernel (lawP D Wf ν S Q.C (Q.Ap i) j)
      (measurable_cellBin Q.C (Q.hcp i N j) m)), q.1.2 ∈ Q.Ap i ∧ q.2.2 ∈ Q.Ap i :=
  (ae_fst_compProd (ae_mem_lawP Q.C (Q.hAp i) j)).and
    (ae_snd_match (measurable_cellBin Q.C (Q.hcp i N j) m) (ae_mem_lawP Q.C (Q.hAp i) j))

/-- **matched labels are close, with the bounds of the patches** (tex 2943–2950, 4783–4786) -/
lemma labBd_of_mem (i : Fin Q.Kp) {a a' : ℕ × (atl D Wf).𝒜} (ha : a.2 ∈ Q.Ap i) (ha' : a'.2 ∈
    Q.Ap i) :
    Sat13Rel.LabBd (atl D Wf) (K := Sat13Rel.K85 I.G) rfl Q.B85 a a' :=
  Sat15Rel.labBd_of_pairBd (atl D Wf) (K := Sat13Rel.K85 I.G) rfl Q.B85 (Q.hpair i _ ha _ ha')
    Q.hCy Q.hrp le_rfl (le_of_eq (mul_div_cancel₀ _ (by positivity)))

lemma hlab (i : Fin Q.Kp) (N j : ℕ) (m : ℤ) :
    ∀ᵐ q ∂(lawP D Wf ν S Q.C (Q.Ap i) j ⊗ₘ matchKernel (lawP D Wf ν S Q.C (Q.Ap i) j)
      (measurable_cellBin Q.C (Q.hcp i N j) m)),
        Sat13Rel.LabBd (atl D Wf) (K := Sat13Rel.K85 I.G) rfl Q.B85 q.1 q.2 :=
  (Q.ae_mem_pair i N j m).mono fun _ h => Q.labBd_of_mem i h.1 h.2

/-- matched labels lie on complete components and in one cell of the planes (tex 2898–2908, 4783) -/
theorem ae_cell (i : Fin Q.Kp) (N j : ℕ) (m : ℤ) :
    ∀ᵐ q ∂(lawP D Wf ν S Q.C (Q.Ap i) j ⊗ₘ matchKernel (lawP D Wf ν S Q.C (Q.Ap i) j)
      (measurable_cellBin Q.C (Q.hcp i N j) m)),
      (atl D Wf).cmp q.1.2 ∈ I.G.completeC ∧ (atl D Wf).cmp q.2.2 ∈ I.G.completeC ∧
        cellZ (Q.C.cr * Real.exp (-(j : ℝ))) (Q.C.gc q.1) =
          cellZ (Q.C.cr * Real.exp (-(j : ℝ))) (Q.C.gc q.2) := by
  filter_upwards [ae_matchKernel_fiber _ (measurable_cellBin Q.C (Q.hcp i N j) m),
      Q.ae_mem_pair i N j m] with q h1 h2
  exact ⟨(Q.hfull i h2.1).1, (Q.hfull i h2.2).1, cell_of_match (Q.hcpm i N j) h1⟩

lemma β_le : Q.B85.β ≤ 1 / 2 := by
  have := Q.B85.small.1
  nlinarith [mul_nonneg Q.B85.pos.1 Q.B85.pos.2.1]

/-- **the partner's plane is a graph with a small difference over the source plane** (tex 4783–4787:
"in the same cell of `D` of side `cd`"), for almost every matched pair -/
theorem ae_graph (i : Fin Q.Kp) (N j : ℕ) (m : ℤ) (hj : Q.Rc.j₀ ≤ j) :
    ∀ᵐ q ∂(lawP D Wf ν S Q.C (Q.Ap i) j ⊗ₘ matchKernel (lawP D Wf ν S Q.C (Q.Ap i) j)
      (measurable_cellBin Q.C (Q.hcp i N j) m)),
      ∀ v ∈ StageGraphObjs.colSp (StageGoodBlocks.coneMatK I.G (atl D Wf) (K := Sat13Rel.K85 I.G)
        rfl q.1), ‖Real.exp (-(j : ℝ)) • StageGraphObjs.mCLM (StageGraphObjs.relHm I.G (atl D Wf)
          (K := Sat13Rel.K85 I.G) rfl j q.1 q.2) v‖ ≤ Q.B85.β * ‖v‖ :=
  (Q.ae_cell i N j m).mono fun _ h => graph_of_cells Q.hr' Q.hgc Q.β_le hj Q.hcsm h.1 h.2.1 h.2.2

/-- the labels of the hits at the visit `j` have the time `j` -/
lemma ae_time_lawP (C : CodeIn (atl D Wf)) {Ap : Set (Code I.G)} (hAp : MeasurableSet Ap) (j : ℕ) :
    ∀ᵐ a ∂(lawP D Wf ν S C Ap j), a.1 = j := by
  have hι := PlaqueAtlasT.measurable_earlyPt (atl D Wf) j
  rw [lawP_eq C hAp j]
  refine (ae_map_iff (measurable_fst.comp hι).aemeasurable
    (measurable_fst (measurableSet_singleton j))).2 ?_
  exact (ae_restrict_mem (hι (measurableSet_hitD D Wf hAp (fun _ =>
    measurableSet_lblG0 ν _ C lab) j))).mono fun ω hω => hω.1

/-- **the equation of the corrected partner** (tex 4786–4788) on the retained source domain; a
field of the patches now read off the formula `Sat15Rel.matchZ` -/
theorem hΦeq (hPS : ∀ Y, 0 < gramDet (PS Y)) (hK : Q.SrcOK0 εunc) (i : Fin Q.Kp) (N j : ℕ) (m : ℤ)
    (hj : Q.Rc.j₀ ≤ j) :
    ∀ᵐ q ∂(lawP D Wf ν S Q.C (Q.Ap i) j ⊗ₘ matchKernel (lawP D Wf ν S Q.C (Q.Ap i) j)
      (measurable_cellBin Q.C (Q.hcp i N j) m)), ∀ x,
        (q.1, x) ∈ hitP D Wf ν Q.C (Q.Ap i) j ∩ Q.Rc.Rg →
        Sat11Rel.MatchEq (atl D Wf) s PS Q.Hc Q.Kc j (q.1, x) q.2
          (q.2, Q.Φc i N j ((q.1, x), q.2)) := by
  filter_upwards [Q.ae_cell i N j m, ae_snd_match (measurable_cellBin Q.C (Q.hcp i N j) m)
    (ae_time_lawP Q.C (Q.hAp i) j)] with q h1 h2 x hx
  have hs : 0 < Q.C.cr * Real.exp (-(j : ℝ)) := mul_pos Q.C.hcr (Real.exp_pos _)
  have h8 := close_of_cells Q.hr' Q.hgc hs h1.2.2
  have hδ : (I.G.V.dV : ℝ) * I.G.V.dV * (Q.C.cr * Real.exp (-(j : ℝ))) < 1 := by
    have h3 := Q.hcsm.trans Q.β_le
    have h5 : Real.exp (-(j : ℝ)) ≤ Real.exp (-(Q.Rc.j₀ : ℝ)) :=
      Real.exp_le_exp.2 (neg_le_neg (Nat.cast_le.2 hj))
    have h6 : (I.G.V.dV : ℝ) * I.G.V.dV * (Q.C.cr * Real.exp (-(j : ℝ))) ≤
        (I.G.V.dV : ℝ) * I.G.V.dV * (Q.C.cr * Real.exp (-(Q.Rc.j₀ : ℝ))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h5 Q.C.hcr.le) (by positivity)
    linarith
  have htr := Sat13Rel.trans_of_close (P := atl D Wf) (K := Sat13Rel.K85 I.G) (hd := rfl) h1.1
      h1.2.1 hδ h8
  have h9 := Sat15Rel.matchZ_spec (atl D Wf) PS Q.Hc Q.Kc h1.1 h1.2.1 h2 htr hPS
    (hK.dimQ i j (q.1, x) hx) x
  have h10 : Q.Φc i N j ((q.1, x), q.2) = Sat15Rel.matchZ (atl D Wf) PS Q.Hc Q.Kc j q.1 q.2
      ((atl D Wf).plaqueEv (q.1.2, x)) := by
    unfold Φc
    simp only [hK.mPS, ↓reduceIte]
  rw [h10]
  exact h9

/-- **The projective section map on the retained source domain** (tex 3224–3246): "It is
one-to-one, by the displayed inverse.  The images of the retained domains for distinct `T` are
disjoint."; and the partner is in the cube of its label.  **Proved** (before, a field) from the
equation of the corrected partner by linear algebra (`Sat13Rel.expands_pair`, `Sat13Rel.cube_pair`)
and from the continuation fact `hcont` -/
theorem hexp (hPS : ∀ Y, 0 < gramDet (PS Y)) (hrow : RowIn D Wf ν S) (hK : Q.SrcOK εunc) (i : Fin
    Q.Kp)
    (N j : ℕ)
    (m : ℤ) (hj : Q.Rc.j₀ ≤ j) :
    ∀ᵐ q ∂(lawP D Wf ν S Q.C (Q.Ap i) j ⊗ₘ matchKernel (lawP D Wf ν S Q.C (Q.Ap i) j)
      (measurable_cellBin Q.C (Q.hcp i N j) m)),
      ExpandsOn {x | (q.1, x) ∈ hitP D Wf ν Q.C (Q.Ap i) j ∩ Q.Rc.Rg}
          (fun x => Q.Φc i N j ((q.1, x), q.2)) 1 Q.B85.CT.toNNReal ∧
        ∀ x, (q.1, x) ∈ hitP D Wf ν Q.C (Q.Ap i) j ∩ Q.Rc.Rg →
          Q.Φc i N j ((q.1, x), q.2) ∈ Icc (0 : Fin p → ℝ) 1 := by
  have h0 : ∀ᵐ q ∂(lawP D Wf ν S Q.C (Q.Ap i) j ⊗ₘ matchKernel (lawP D Wf ν S Q.C (Q.Ap i) j)
      (measurable_cellBin Q.C (Q.hcp i N j) m)), Sat10Rel.cst I.G (K := Sat13Rel.K85 I.G) rfl
      (StageTestsV4.labRow I.G (atl D Wf) q.1) ∈ StageGraphObjs.colSp (StageGoodBlocks.coneMatK I.G
        (atl D Wf) (K := Sat13Rel.K85 I.G) rfl q.1) :=
    ae_fst_compProd (ae_row_lawP hrow Q.C (Q.hAp i) (Q.hfull i) j)
  filter_upwards [h0, Q.ae_graph i N j m hj, Q.hΦeq hPS hK.toSrcOK0 i N j m hj, Q.hlab i N j m,
    hK.cont i N j m hj] with q h0 hH h1 h2 h3
  have hc : ∀ x, (q.1, x) ∈ hitP D Wf ν Q.C (Q.Ap i) j ∩ Q.Rc.Rg →
      (atl D Wf).cmp q.1.2 ∈ I.G.completeC := fun x hx => (Q.hfull i hx.1.2.1).1
  letI : Encodable I.G.Γ := Encodable.ofCountable _
  refine ⟨⟨fun _ k => {x | (q.1, x) ∈ hitP D Wf ν Q.C (Q.Ap i) j ∩ Q.Rc.Rg} ∩
    ⋃ γ : I.G.Γ, ⋃ _ : Encodable.encode γ = k, {x | γ • I.G.sec (SL2.aSL (j : ℝ) •
      I.G.pr ((atl D Wf).plaqueEv (q.1.2, x))) = SL2.aSL (j : ℝ) • (atl D Wf).plaqueEv (q.1.2, x)},
    fun _ k => ?_, fun x hx => ?_, ?_, ?_⟩, fun x hx => ?_⟩
  · refine MeasurableSet.inter ?_ (MeasurableSet.iUnion fun γ => MeasurableSet.iUnion fun _ =>
      measurableSet_branch q.1 j γ)
    exact measurable_prodMk_left ((measurableSet_hitD D Wf (Q.hAp i)
      (fun _ => measurableSet_lblG0 ν _ Q.C lab) j).inter Q.Rc.hRg)
  · have hs := hK.srcBd i j _ hx
    have hg : I.G.pr (SL2.aSL (j : ℝ) • (atl D Wf).plaqueEv (q.1.2, x)) ∈ I.G.good := by
      rw [I.G.pr_smul]; exact (I.G.smul_mem_good_iff _ _).2 hs.good
    have h4 := Sat10Rel.mk_spec hg
    rw [I.G.pr_smul] at h4
    exact mem_iUnion.2 ⟨0, mem_iUnion.2 ⟨Encodable.encode (Sat13Rel.trMat I.G j
      ((atl D Wf).plaqueEv (q.1.2, x))), hx, mem_iUnion.2 ⟨_, mem_iUnion.2 ⟨rfl, h4⟩⟩⟩⟩
  all_goals
    have hT : ∀ {x : Fin p → ℝ} {k : ℕ}, (q.1, x) ∈ hitP D Wf ν Q.C (Q.Ap i) j ∩ Q.Rc.Rg →
        (x ∈ ⋃ γ : I.G.Γ, ⋃ _ : Encodable.encode γ = k, {x | γ • I.G.sec (SL2.aSL (j : ℝ) •
          I.G.pr ((atl D Wf).plaqueEv (q.1.2, x))) =
            SL2.aSL (j : ℝ) • (atl D Wf).plaqueEv (q.1.2, x)}) →
        Encodable.encode (Sat13Rel.trMat I.G j ((atl D Wf).plaqueEv (q.1.2, x))) = k := by
      intro x k hx hxk
      obtain ⟨γ, hγ⟩ := mem_iUnion.1 hxk
      obtain ⟨hk, hγ⟩ := mem_iUnion.1 hγ
      rw [← hk]
      refine congrArg _ (Sat10Rel.mk_unique ?_ ?_)
      · rw [I.G.pr_smul]; exact (I.G.smul_mem_good_iff _ _).2 (hK.srcBd i j _ hx).good
      · rw [I.G.pr_smul]; exact hγ
  · intro _ k k' x hx x' hx' he
    rw [← hT hx.1 hx.2, ← hT hx'.1 hx'.2, ← h3 x hx.1, ← h3 x' hx'.1]
    simp only at he
    rw [he]
  · intro _ k x hx x' hx'
    have h4 : Sat13Rel.trMat I.G j ((atl D Wf).plaqueEv (q.1.2, x)) =
        Sat13Rel.trMat I.G j ((atl D Wf).plaqueEv (q.1.2, x')) :=
      Encodable.encode_injective ((hT hx.1 hx.2).trans (hT hx'.1 hx'.2).symm)
    have h5 := Sat13Rel.expands_pair (hc x hx.1) h2 hH rfl h0 Q.hshear hPS (hK.srcBd i j _ hx.1)
      (hK.srcBd i j _ hx'.1) h4 (h1 x hx.1) (h1 x' hx'.1)
    exact h5.trans (mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal _) dist_nonneg)
  · exact Sat13Rel.cube_pair (hc x hx) h2 hH rfl
      ⟨fun k => (hx.1.2.2.1 k (mem_univ k)).1, fun k => (hx.1.2.2.1 k (mem_univ k)).2.le⟩
          (hK.srcBd i j _ hx) (h1 x hx)

/-- **the inputs of Lemma 8.5 on a patch** (tex 3209–3260), constructed -/
noncomputable def branch (I7 : Sec7Inputs I.G) (hL : LabelData ν lab) (hSm : MeasurableSet S)
    (hfacts : ∀ᵐ ζ ∂ν, lab ζ ∈ S → ∀ j : ℕ, LabFacts I lab Wst p (bwd j (lab ζ)))
    (hG1 : ∀ᵐ ω ∂(stageMeas ν lab S), ω ∈ lblG0 ν (atl D Wf) Q.C lab)
    (hPS : ∀ Y, 0 < gramDet (PS Y)) (hrow : RowIn D Wf ν S) (hK : Q.SrcOK εunc) (i : Fin Q.Kp) :
    DiscreteBuilder22.PatchBranch (𝒜 := ℕ × (atl D Wf).𝒜) (Xs := Fin p → ℝ)
      (Pt := ℕ × (atl D Wf).𝒜) (Y := (ℕ × (atl D Wf).𝒜) × (Fin p → ℝ))
      (stageMeas ν lab S) (W0 A) Q.Bst
      (fun j => PlaqueAtlasT.earlyPt (atl D Wf) j) (hitP D Wf ν Q.C (Q.Ap i))
      (fun j => PlaqueAtlasT.toZero (atl D Wf) j)
      (Q.kapP i) (Q.PhiP i) (stageCR (atl D Wf) ν hνM hνC lab S (Q.Rc.R hna Q.Bst)).ι
      (fun j => (stageCR (atl D Wf) ν hνM hνC lab S (Q.Rc.R hna Q.Bst)).ι j ⁻¹'
        (stageCR (atl D Wf) ν hνM hνC lab S (Q.Rc.R hna Q.Bst)).Rt)
      (fun j ω => (stageCR (atl D Wf) ν hνM hνC lab S (Q.Rc.R hna Q.Bst)).qn j
        ((stageCR (atl D Wf) ν hνM hνC lab S (Q.Rc.R hna Q.Bst)).θ j
          ((stageCR (atl D Wf) ν hνM hνC lab S (Q.Rc.R hna Q.Bst)).ι j ω)))
      (stageCR (atl D Wf) ν hνM hνC lab S (Q.Rc.R hna Q.Bst)).Cq
      (stageCR (atl D Wf) ν hνM hνC lab S (Q.Rc.R hna Q.Bst)).j₀ where
  Outer := hitP D Wf ν Q.C (Q.Ap i)
  hO := fun j => measurableSet_hitD D Wf (Q.hAp i) (fun _ => measurableSet_lblG0 ν _ Q.C lab) j
  hHO := fun _ => subset_rfl
  𝒲 := ℝ × ℤ × ℕ
  ψ := fun N j => cellBin Q.C (Q.cp i N j)
  hψ := fun N j m => measurable_cellBin Q.C (Q.hcp i N j) m
  gl := id
  hgl := measurable_id
  hκ := fun N j => by
    rw [Kernel.map_id]
    exact comap_cellKernel _ (fun m => measurable_cellBin Q.C (Q.hcp i N j) m) (fun _ _ => rfl) _
      fun _ _ => rfl
  Φc := Q.Φc i
  hΦc := Q.hΦc i
  Γ := fun _ y => y
  hΓ := fun _ => measurable_id
  hΓι := fun _ _ _ => rfl
  hΦ := fun _ _ _ _ _ => rfl
  𝒯 := Unit
  C₁ := ((1 : ℕ) : ℝ≥0∞) * (Q.B85.CT.toNNReal : ℝ≥0∞) ^ p
  hbranch := fun N j m hj => by
    have hf := flat_hitD D Wf (ν := ν) (S := S) I7 (Q.hAp i) (Q.hfull i) (fun _ => hG1) hL hSm
      hfacts j
    refine (branch_of_expandsOn (PlaqueAtlasT.measurable_earlyPt (atl D Wf) j)
      (measurableSet_hitD D Wf (Q.hAp i) (fun _ => measurableSet_lblG0 ν _ Q.C lab) j) hf
      (measurable_cellBin Q.C (Q.hcp i N j) m) (Q.hΦc i N j) (Q.hexp hPS hrow hK i N j m hj)).mono
          ?_
    rintro q ⟨Dom, Φb, Im, h1, h2, h3, h4, h5⟩
    refine ⟨Dom, Φb, Im, h1, h2, h3, h4, fun x hx hx' => h5 x ⟨hx, ?_⟩⟩
    have h6 := earlyPt_toZero D Wf (Q.hfull i) j hx
    set CR := stageCR (atl D Wf) ν hνM hνC lab S (Q.Rc.R hna Q.Bst) with hCR
    have h7 : (q.1, x) ∈ CR.Rt := by
      have h8 : CR.ι j (PlaqueAtlasT.toZero (atl D Wf) j (q.1, x)) ∈ CR.Rt := hx'
      rwa [show CR.ι j (PlaqueAtlasT.toZero (atl D Wf) j (q.1, x)) = (q.1, x) from h6] at h8
    exact ((CR.mem_Rt_iff (j := j) hx.1).1 h7).2
  β := fun _ _ _ => 0
  hβ := fun _ _ => measurable_const
  Nexc := fun _ _ => ∅
  hNexc := fun _ _ => measure_empty
  E₀ := ℝ
  E := ℝ
  depth := fun N j _ q _ _ _ _ => by
    refine ⟨trivialDepthPre 1, 1, rfl, ?_, one_pos, ?_, ?_⟩
    · show ‖(1 : ℝ)‖ ≤ 1
      rw [norm_one]
    · show (0 : ℝ) = -Real.log (1 * 1)
      simp
    · show (0 : ℝ) = Real.log (1 * 1)
      simp

variable (hdp : s + (I.G.V.N - 2) / 2 + 1 = p)

/-- **The patches of the relative stage from `PatchIn`** (tex 2937–2956, 3224–3260) -/
noncomputable def toPatch (I7 : Sec7Inputs I.G) (hL : LabelData ν lab) (hSm : MeasurableSet S)
    (hfacts : ∀ᵐ ζ ∂ν, lab ζ ∈ S → ∀ j : ℕ, LabFacts I lab Wst p (bwd j (lab ζ)))
    (hG1 : ∀ᵐ ω ∂(stageMeas ν lab S), ω ∈ lblG0 ν (atl D Wf) Q.C lab)
    (hCr : Sat13Rel.RegCpt I.G ν lab S εunc Cr) (hPS : ∀ Y, 0 < gramDet (PS Y))
    (hrow : RowIn D Wf ν S) (hK : Q.SrcOK εunc) : RelPatch I (atl D Wf) ν hνM hνC lab S s hna
        εunc where
  Bst := Q.Bst
  Rc := Q.Rc
  𝒞 := Q.C.Cell × ℕ
  cell := cellX Q.C (Q.layer.sel (W0 A) Q.Bst)
  hcell := fun N j m => measurable_cellX Q.C
    (Q.layer.measurable_sel Q.Bst fun _ => measurable_const) N j m
  M := relMsg ν hνM hνC lab S (Q.Rc.R hna Q.Bst) Q.C Q.layer
    (patchLayer_hits D Wf (fun _ => subset_rfl) Q.hfull)
  sb𝒜p := (inferInstance : StandardBorelSpace (ℕ × (atl D Wf).𝒜))
  θp := fun _ j => PlaqueAtlasT.toZero (atl D Wf) j
  hθpm := fun _ j => PlaqueAtlasT.measurable_toZero (atl D Wf) j
  hθp := fun i j _ hω => toZero_earlyPt_hitD D Wf
    (Gd := fun _ => lblG0 ν (atl D Wf) Q.C lab) (Q.hfull i) j hω
  PB := fun i => Q.branch hνM hνC hna I7 hL hSm hfacts hG1 hPS hrow hK i
  cubeP := fun _ j ω => castZ hdp (PlaqueAtlasT.earlyPt (atl D Wf) j ω).2
  hcubeP := fun _ j => measurable_cubeP D Wf hdp j
  hflatU := fun i j => flatU_castZ D Wf I7 (Q.hAp i) (Q.hfull i) (fun _ => hG1) hL hSm hfacts hdp j
  hglS := fun _ _ _ _ => rfl
  hunc := Sat13Rel.hunc_of_cov D Wf hνC hCr Q.hfull Q.hcov fun _ => hG1
  hRcl := hK.loss
  hCdom := fun i => ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
    (ENNReal.pow_ne_top ENNReal.coe_ne_top)) (ENNReal.natCast_ne_top _)

end PatchIn

/-! ## The ties -/

/-- the law with a given code (tex 3603: the message carries a code of the exact label); a point
mass
where the code is not that of a probability measure -/
noncomputable def lawOfCode (LC : LabelCode (unitAreaLocus A)) (x₀ : unitAreaLocus A) (r : ℝ) :
    ProbabilityMeasure (unitAreaLocus A) :=
  Sat10Rel.labPM (fun _ => LC.dec r) x₀

lemma measurable_lawOfCode (LC : LabelCode (unitAreaLocus A)) (x₀ : unitAreaLocus A) :
    Measurable (lawOfCode LC x₀) :=
  Measurable.subtype_mk (Measurable.ite
    ((Measure.measurable_coe MeasurableSet.univ).comp LC.hdec (measurableSet_singleton 1))
    LC.hdec measurable_const)

/-- **facts about matched pairs of labels hold for the drawn partner** (tex 2898–2908): from the
label measure to the experiment -/
lemma ae_ex_of_match {Ω 𝒜 𝒲 : Type} [MeasurableSpace Ω] [MeasurableSpace 𝒜] [Nonempty 𝒜]
    [StandardBorelSpace 𝒜] [MeasurableSpace 𝒲] [StandardBorelSpace 𝒲] (ρ : Measure Ω)
    [IsFiniteMeasure ρ] {lbl : Ω → 𝒜} (hlbl : Measurable lbl) {v : Ω → ℤ × 𝒜} (hv : Measurable v)
    (hvl : ∀ ω, (v ω).2 = lbl ω) {L : Measure 𝒜} [IsFiniteMeasure L] (hL : L = ρ.map lbl)
    {ψ : ℤ → 𝒜 → 𝒲} (hψ : ∀ m, Measurable (ψ m)) {Good : 𝒜 × 𝒜 → Prop}
    (hG : ∀ m, ∀ᵐ q ∂(L ⊗ₘ matchKernel L (hψ m)), Good q) {κ' : Kernel (ℤ × 𝒜) 𝒜}
    (hκ : κ' = expKernel L ψ hψ) : ∀ᵐ q ∂(ρ ⊗ₘ κ'.comap v hv), Good (lbl q.1, q.2) := by
  subst hκ
  set N : ℤ → Set (𝒜 × 𝒜) := fun m => toMeasurable (L ⊗ₘ matchKernel L (hψ m)) {q | ¬ Good q}
  have hNm : ∀ m, MeasurableSet (N m) := fun m => measurableSet_toMeasurable _ _
  have hN0 : ∀ m, (L ⊗ₘ matchKernel L (hψ m)) (N m) = 0 := fun m => by
    rw [measure_toMeasurable]; exact hG m
  have hN : ∀ᵐ a ∂L, ∀ m, ∀ᵐ b ∂(matchKernel L (hψ m) a), (a, b) ∉ N m :=
    ae_all_iff.2 fun m => Measure.ae_ae_of_ae_compProd (measure_eq_zero_iff_ae_notMem.1 (hN0 m))
  obtain ⟨E, hE⟩ : ∃ E, E = expKernel L ψ hψ := ⟨_, rfl⟩
  have : IsSFiniteKernel E := by rw [hE]; infer_instance
  rw [← hE]
  have h2 : ∀ᵐ ω ∂ρ, ∀ m, ∀ᵐ b ∂(matchKernel L (hψ m) (lbl ω)), (lbl ω, b) ∉ N m :=
    ae_of_ae_map hlbl.aemeasurable (by rw [← hL]; exact hN)
  have h3 : ∀ᵐ q ∂(ρ ⊗ₘ E.comap v hv), (lbl q.1, q.2) ∉ N (v q.1).1 := by
    refine Measure.ae_compProd_of_ae_ae ?_ ?_
    · have h4 : {q : Ω × 𝒜 | (lbl q.1, q.2) ∉ N (v q.1).1} =
          ⋃ m : ℤ, {q | (v q.1).1 = m} ∩ {q | (lbl q.1, q.2) ∉ N m} := by
        ext q; simp
      rw [h4]
      refine MeasurableSet.iUnion fun m => MeasurableSet.inter ?_ ?_
      · exact (measurable_fst.comp (hv.comp measurable_fst)) (measurableSet_singleton m)
      · exact ((hlbl.comp measurable_fst).prodMk measurable_snd) (hNm m).compl
    · filter_upwards [h2] with ω hω
      rw [Kernel.comap_apply, show v ω = ((v ω).1, lbl ω) from Prod.ext rfl (hvl ω), hE]
      exact hω (v ω).1
  exact h3.mono fun q hq => by_contra fun h => hq (subset_toMeasurable _ _ h)

/-- **the drawn partner has the code of the source** (abstract form of tex 2898–2908): the kernel is
the conditional law of the labels given a cell which determines the code -/
lemma ae_code_of_expKernel {Ω 𝒜 𝒲 : Type} [MeasurableSpace Ω] [MeasurableSpace 𝒜] [Nonempty 𝒜]
    [StandardBorelSpace 𝒜] [MeasurableSpace 𝒲] [StandardBorelSpace 𝒲] (ρ : Measure Ω)
    [IsFiniteMeasure ρ] {lbl : Ω → 𝒜} (hlbl : Measurable lbl) {v : Ω → ℤ × 𝒜} (hv : Measurable v)
    (hvl : ∀ ω, (v ω).2 = lbl ω) {L : Measure 𝒜} [IsFiniteMeasure L] (hL : L = ρ.map lbl)
    {ψ : ℤ → 𝒜 → 𝒲} (hψ : ∀ m, Measurable (ψ m)) {c : 𝒜 → ℝ} (hc : Measurable c)
    (hψc : ∀ m a a', ψ m a' = ψ m a → c a' = c a) {κ' : Kernel (ℤ × 𝒜) 𝒜}
    (hκ : κ' = expKernel L ψ hψ) :
    ∀ᵐ q ∂(ρ ⊗ₘ κ'.comap v hv), c q.2 = c (lbl q.1) := by
  subst hκ
  have h1 := Sat6Cell.ae_expKernel_fiber L ψ hψ
  obtain ⟨E, hE⟩ : ∃ E, E = expKernel L ψ hψ := ⟨_, rfl⟩
  have : IsSFiniteKernel E := by rw [hE]; infer_instance
  rw [← hE] at h1 ⊢
  rw [hL] at h1
  have h2 := ae_of_ae_map hlbl.aemeasurable h1
  refine Measure.ae_compProd_of_ae_ae (measurableSet_eq_fun (hc.comp measurable_snd)
    (hc.comp (hlbl.comp measurable_fst))) ?_
  filter_upwards [h2] with ω hω
  rw [Kernel.comap_apply, show v ω = ((v ω).1, lbl ω) from Prod.ext rfl (hvl ω)]
  exact (hω (v ω).1).mono fun b hb => hψc _ _ _ hb

section Ties

variable (Q : PatchIn D Wf ν S Cr P57 s Lo) {hνM : ν (μ.support)ᶜ = 0}
  {hνC : ∀ᵐ x ∂ν, ∀ q : I.G.Mt, I.G.pr q = x → I.G.comp q ∈ I.G.completeC}
  {hna : Sat7Rel.SecNoAtom (atl D Wf) (stageMeas ν lab S)}
  (hdp : s + (I.G.V.N - 2) / 2 + 1 = p)

/-- the drawn partner of the experiment of a patch has the label code of the source -/
lemma PatchIn.ae_code_ex {I7 : Sec7Inputs I.G} {hL : LabelData ν lab} {hSm : MeasurableSet S}
    {hfacts : ∀ᵐ ζ ∂ν, lab ζ ∈ S → ∀ j : ℕ, LabFacts I lab Wst p (bwd j (lab ζ))}
    {hG1 : ∀ᵐ ω ∂(stageMeas ν lab S), ω ∈ lblG0 ν (atl D Wf) Q.C lab}
    {hCr : Sat13Rel.RegCpt I.G ν lab S εunc Cr} {hPS : ∀ Y, 0 < gramDet (PS Y)}
    {hrow : RowIn D Wf ν S} {hK : Q.SrcOK εunc}
    (i : Fin Q.Kp) (N j : ℕ) :
    ∀ᵐ q ∂((Q.toPatch hνM hνC hna hdp I7 hL hSm hfacts hG1 hCr hPS hrow hK).Ex i N j),
      Q.C.LC.code (Q.C.lblR q.2) =
        Q.C.LC.code (Q.C.lblR (PlaqueAtlasT.earlyPt (atl D Wf) j q.1).1) := by
  have hψ := fun m => measurable_cellBin Q.C (Q.hcp i N j) m
  have hv := (measurable_mjOf (W := W0 A) (fun _ => measurable_const) Q.Bst
    (fun j => PlaqueAtlasT.measurable_earlyPt (atl D Wf) j (measurableSet_hitD D Wf (Q.hAp i)
      (fun _ => measurableSet_lblG0 ν _ Q.C lab) j)) N j).prodMk
      (measurable_fst.comp (PlaqueAtlasT.measurable_earlyPt (atl D Wf) j))
  exact ae_code_of_expKernel ((stageMeas ν lab S).restrict
      (patchHs (fun j => PlaqueAtlasT.earlyPt (atl D Wf) j) (hitP D Wf ν Q.C (Q.Ap i)) j))
    (measurable_fst.comp (PlaqueAtlasT.measurable_earlyPt (atl D Wf) j)) hv (fun _ => rfl)
    (lawP_eq Q.C (Q.hAp i) j) hψ (Q.C.LC.hcode.comp Q.C.hlblR)
    (fun _ _ _ h => congrArg Prod.fst h)
    (comap_cellKernel _ hψ (fun _ _ => rfl) _ fun _ _ => rfl)

/-- the equation of the corrected partner in the experiment of the patch -/
lemma PatchIn.hΦeq_ex {I7 : Sec7Inputs I.G} {hL : LabelData ν lab} {hSm : MeasurableSet S}
    {hfacts : ∀ᵐ ζ ∂ν, lab ζ ∈ S → ∀ j : ℕ, LabFacts I lab Wst p (bwd j (lab ζ))}
    {hG1 : ∀ᵐ ω ∂(stageMeas ν lab S), ω ∈ lblG0 ν (atl D Wf) Q.C lab}
    {hCr : Sat13Rel.RegCpt I.G ν lab S εunc Cr} {hPS : ∀ Y, 0 < gramDet (PS Y)}
    {hrow : RowIn D Wf ν S} {hK : Q.SrcOK εunc}
    (i : Fin Q.Kp) (N j : ℕ) (hj : Q.Rc.j₀ ≤ j) :
    ∀ᵐ q ∂((Q.toPatch hνM hνC hna hdp I7 hL hSm hfacts hG1 hCr hPS hrow hK).Ex i N j),
      PlaqueAtlasT.earlyPt (atl D Wf) j q.1 ∈ Q.Rc.Rg →
        Sat11Rel.MatchEq (atl D Wf) s PS Q.Hc Q.Kc j (PlaqueAtlasT.earlyPt (atl D Wf) j q.1) q.2
          (Q.layer.Φp i N j q) := by
  have hψ := fun m => measurable_cellBin Q.C (Q.hcp i N j) m
  have hHm := PlaqueAtlasT.measurable_earlyPt (atl D Wf) j (measurableSet_hitD D Wf (Q.hAp i)
      (fun _ => measurableSet_lblG0 ν _ Q.C lab) j)
  have hv := (measurable_mjOf (W := W0 A) (fun _ => measurable_const) Q.Bst
    (fun j => PlaqueAtlasT.measurable_earlyPt (atl D Wf) j (measurableSet_hitD D Wf (Q.hAp i)
      (fun _ => measurableSet_lblG0 ν _ Q.C lab) j)) N j).prodMk
      (measurable_fst.comp (PlaqueAtlasT.measurable_earlyPt (atl D Wf) j))
  have h : ∀ᵐ q ∂((Q.toPatch hνM hνC hna hdp I7 hL hSm hfacts hG1 hCr hPS hrow hK).Ex i N j),
      ∀ x, ((PlaqueAtlasT.earlyPt (atl D Wf) j q.1).1, x) ∈
        hitP D Wf ν Q.C (Q.Ap i) j ∩ Q.Rc.Rg →
        Sat11Rel.MatchEq (atl D Wf) s PS Q.Hc Q.Kc j ((PlaqueAtlasT.earlyPt (atl D Wf) j q.1).1, x)
          q.2 (q.2, Q.Φc i N j (((PlaqueAtlasT.earlyPt (atl D Wf) j q.1).1, x), q.2)) :=
    ae_ex_of_match (Good := fun q => ∀ x, (q.1, x) ∈ hitP D Wf ν Q.C (Q.Ap i) j ∩ Q.Rc.Rg →
        Sat11Rel.MatchEq (atl D Wf) s PS Q.Hc Q.Kc j (q.1, x) q.2 (q.2, Q.Φc i N j ((q.1, x), q.2)))
      ((stageMeas ν lab S).restrict
      (patchHs (fun j => PlaqueAtlasT.earlyPt (atl D Wf) j) (hitP D Wf ν Q.C (Q.Ap i)) j))
    (measurable_fst.comp (PlaqueAtlasT.measurable_earlyPt (atl D Wf) j)) hv (fun _ => rfl)
    (lawP_eq Q.C (Q.hAp i) j) hψ (fun m => Q.hΦeq hPS hK.toSrcOK0 i N j m hj)
    (comap_cellKernel _ hψ (fun _ _ => rfl) _ fun _ _ => rfl)
  have h2 : ∀ᵐ q ∂((Q.toPatch hνM hνC hna hdp I7 hL hSm hfacts hG1 hCr hPS hrow hK).Ex i N j),
      PlaqueAtlasT.earlyPt (atl D Wf) j q.1 ∈ hitP D Wf ν Q.C (Q.Ap i) j := by
    have h3 := ae_restrict_mem (μ := stageMeas ν lab S) hHm
    have hk : IsMarkovKernel (Q.kapP i N j) := Kernel.IsMarkovKernel.comap _ _
    have hk' := Kernel.IsMarkovKernel.comap (Q.kapP i N j) hv
    exact ae_of_ae_map measurable_fst.aemeasurable (by
      have := Measure.fst_compProd ((stageMeas ν lab S).restrict
        (patchHs (fun j => PlaqueAtlasT.earlyPt (atl D Wf) j) (hitP D Wf ν Q.C (Q.Ap i)) j))
        ((Q.kapP i N j).comap _ hv)
      exact (show Measure.map Prod.fst _ = _ from this) ▸ h3)
  filter_upwards [h, h2] with q h4 h5 h6
  exact h4 _ ⟨h5, h6⟩

variable (D Wf ν S) in
/-- **the first direction of the cubes is `y`** at almost every source and every earlier time (tex
4865–4871: "chords parallel to `y`"); proved for the constructed atlas (`Sat14Rel.firstY_atlas`) -/
def FirstY : Prop := ∀ᵐ ω ∂(stageMeas ν lab S), ∀ j : ℕ,
  PlaqueAtlasT.earlyPt (atl D Wf) j ω ∈ PlaqueAtlasT.hitReg (atl D Wf) j → ∃ r : ℝ, 0 < r ∧
    ∀ k : Fin p, k.1 = 0 → (cubeReadD D).wd (PlaqueAtlasT.earlyPt (atl D Wf) j ω).1.2 k =
      r • StageTestsV4.labRow I.G (atl D Wf) (PlaqueAtlasT.earlyPt (atl D Wf) j ω).1

/-- **the bounds of the rows and of the frames at the retained sources** (tex 2937–2950, 4783–4787),
from the bounds of the patches and of the retained sources (`Sat14Rel.rowBd_of_lab`) -/
lemma PatchIn.hbd_ex {I7 : Sec7Inputs I.G} {hL : LabelData ν lab} {hSm : MeasurableSet S}
    {hfacts : ∀ᵐ ζ ∂ν, lab ζ ∈ S → ∀ j : ℕ, LabFacts I lab Wst p (bwd j (lab ζ))}
    {hG1 : ∀ᵐ ω ∂(stageMeas ν lab S), ω ∈ lblG0 ν (atl D Wf) Q.C lab}
    {hCr : Sat13Rel.RegCpt I.G ν lab S εunc Cr} {hPS : ∀ Y, 0 < gramDet (PS Y)}
    {hrow : RowIn D Wf ν S} {hK : Q.SrcOK εunc} (hfst : FirstY D Wf ν S) (i : Fin Q.Kp) (N j : ℕ)
    (hj : Q.Rc.j₀ ≤ j) :
    ∀ᵐ q ∂((Q.toPatch hνM hνC hna hdp I7 hL hSm hfacts hG1 hCr hPS hrow hK).Ex i N j),
      PlaqueAtlasT.earlyPt (atl D Wf) j q.1 ∈ Q.Rc.Rg →
        ∀ (K : DiscreteConstants) (hd : K.d = I.G.V.dV),
          Sat14Rel.RowBd I.G (atl D Wf) hd (Sat14Rel.bdC Q.B85 p)
            (PlaqueAtlasT.earlyPt (atl D Wf) j q.1).1 q.2
            (Sat10Rel.cst I.G hd ((cubeReadD D).x₀ (PlaqueAtlasT.earlyPt (atl D Wf) j q.1).1.2))
            (fun k => Sat10Rel.cst I.G hd ((cubeReadD D).wd
              (PlaqueAtlasT.earlyPt (atl D Wf) j q.1).1.2 (Fin.cast hdp k)))
            (Sat10Rel.cst I.G hd
              (I.G.dev (Sat11Rel.ptOf (atl D Wf) (PlaqueAtlasT.earlyPt (atl D Wf) j q.1))).1) := by
  have hψ := fun m => measurable_cellBin Q.C (Q.hcp i N j) m
  have hHm := PlaqueAtlasT.measurable_earlyPt (atl D Wf) j (measurableSet_hitD D Wf (Q.hAp i)
      (fun _ => measurableSet_lblG0 ν _ Q.C lab) j)
  have hv := (measurable_mjOf (W := W0 A) (fun _ => measurable_const) Q.Bst
    (fun j => PlaqueAtlasT.measurable_earlyPt (atl D Wf) j (measurableSet_hitD D Wf (Q.hAp i)
      (fun _ => measurableSet_lblG0 ν _ Q.C lab) j)) N j).prodMk
      (measurable_fst.comp (PlaqueAtlasT.measurable_earlyPt (atl D Wf) j))
  have h : ∀ᵐ q ∂((Q.toPatch hνM hνC hna hdp I7 hL hSm hfacts hG1 hCr hPS hrow hK).Ex i N j),
      Sat13Rel.LabBd (atl D Wf) (K := Sat13Rel.K85 I.G) rfl Q.B85
        (PlaqueAtlasT.earlyPt (atl D Wf) j q.1).1 q.2 :=
    ae_ex_of_match (Good := fun q => Sat13Rel.LabBd (atl D Wf) (K := Sat13Rel.K85 I.G) rfl Q.B85
        q.1 q.2) ((stageMeas ν lab S).restrict
      (patchHs (fun j => PlaqueAtlasT.earlyPt (atl D Wf) j) (hitP D Wf ν Q.C (Q.Ap i)) j))
    (measurable_fst.comp (PlaqueAtlasT.measurable_earlyPt (atl D Wf) j)) hv (fun _ => rfl)
    (lawP_eq Q.C (Q.hAp i) j) hψ (fun m => Q.hlab i N j m)
    (comap_cellKernel _ hψ (fun _ _ => rfl) _ fun _ _ => rfl)
  have h2 : ∀ᵐ q ∂((Q.toPatch hνM hνC hna hdp I7 hL hSm hfacts hG1 hCr hPS hrow hK).Ex i N j),
      PlaqueAtlasT.earlyPt (atl D Wf) j q.1 ∈ hitP D Wf ν Q.C (Q.Ap i) j := by
    have h3 := ae_restrict_mem (μ := stageMeas ν lab S) hHm
    have hk : IsMarkovKernel (Q.kapP i N j) := Kernel.IsMarkovKernel.comap _ _
    have hk' := Kernel.IsMarkovKernel.comap (Q.kapP i N j) hv
    exact Sat10Rel.ae_compProd_fst ((Q.kapP i N j).comap _ hv) h3 |>.mono fun _ h => h
  have h3 : ∀ᵐ q ∂((Q.toPatch hνM hνC hna hdp I7 hL hSm hfacts hG1 hCr hPS hrow hK).Ex i N j),
      ∀ j : ℕ, PlaqueAtlasT.earlyPt (atl D Wf) j q.1 ∈ PlaqueAtlasT.hitReg (atl D Wf) j →
        ∃ r : ℝ, 0 < r ∧ ∀ k : Fin p, k.1 = 0 →
          (cubeReadD D).wd (PlaqueAtlasT.earlyPt (atl D Wf) j q.1).1.2 k =
            r • StageTestsV4.labRow I.G (atl D Wf) (PlaqueAtlasT.earlyPt (atl D Wf) j q.1).1 := by
    have hk : IsMarkovKernel (Q.kapP i N j) := Kernel.IsMarkovKernel.comap _ _
    have hk' := Kernel.IsMarkovKernel.comap (Q.kapP i N j) hv
    exact Sat10Rel.ae_compProd_fst ((Q.kapP i N j).comap _ hv) (ae_restrict_of_ae hfst)
  filter_upwards [h, h2, h3] with q h4 h5 hf h6 K hd
  have hc := (Q.hfull i h5.2.1).1
  have h7 := Sat14Rel.rowBd_of_lab hc h4 rfl ((cubeReadD D).row _ hc)
    (fun k hk => (hf j ⟨h5.1, hc⟩).imp fun r hr => ⟨hr.1, hr.2 k hk⟩)
    ⟨fun k => (h5.2.2.1 k (mem_univ k)).1, fun k => (h5.2.2.1 k (mem_univ k)).2.le⟩
    (hK.geo i j _ ⟨h5, h6⟩).xn
  have h8 := h7.cast hdp
  cases K
  simp only at hd
  subst hd
  exact ⟨h8.basis, h8.xn, h8.yn, h8.yn0, h8.chord⟩

/-- **the bounds of the period charts at the retained sources** (tex 812, 4497–4504): the marked
sources and the base points of the plaques of the patches lie in the compact set `Lc` -/
lemma PatchIn.hch_ex {I7 : Sec7Inputs I.G} {hL : LabelData ν lab} {hSm : MeasurableSet S}
    {hfacts : ∀ᵐ ζ ∂ν, lab ζ ∈ S → ∀ j : ℕ, LabFacts I lab Wst p (bwd j (lab ζ))}
    {hG1 : ∀ᵐ ω ∂(stageMeas ν lab S), ω ∈ lblG0 ν (atl D Wf) Q.C lab}
    {hCr : Sat13Rel.RegCpt I.G ν lab S εunc Cr} {hPS : ∀ Y, 0 < gramDet (PS Y)}
    {hrow : RowIn D Wf ν S} {hK : Q.SrcOK εunc} (i : Fin Q.Kp) (N j : ℕ) (_hj : Q.Rc.j₀ ≤ j) :
    ∀ᵐ q ∂((Q.toPatch hνM hνC hna hdp I7 hL hSm hfacts hG1 hCr hPS hrow hK).Ex i N j),
      PlaqueAtlasT.earlyPt (atl D Wf) j q.1 ∈ Q.Rc.Rg →
        ∀ (K : DiscreteConstants) (hd : K.d = I.G.V.dV),
          Sat14Rel.ChartBd I.G (atl D Wf) hd (Sat14Rel.bdC Q.B85 p)
            (PlaqueAtlasT.earlyPt (atl D Wf) j q.1).1
            (Sat11Rel.ptOf (atl D Wf) (PlaqueAtlasT.earlyPt (atl D Wf) j q.1)) := by
  have hHm := PlaqueAtlasT.measurable_earlyPt (atl D Wf) j (measurableSet_hitD D Wf (Q.hAp i)
      (fun _ => measurableSet_lblG0 ν _ Q.C lab) j)
  have hv := (measurable_mjOf (W := W0 A) (fun _ => measurable_const) Q.Bst
    (fun j => PlaqueAtlasT.measurable_earlyPt (atl D Wf) j (measurableSet_hitD D Wf (Q.hAp i)
      (fun _ => measurableSet_lblG0 ν _ Q.C lab) j)) N j).prodMk
      (measurable_fst.comp (PlaqueAtlasT.measurable_earlyPt (atl D Wf) j))
  have h2 : ∀ᵐ q ∂((Q.toPatch hνM hνC hna hdp I7 hL hSm hfacts hG1 hCr hPS hrow hK).Ex i N j),
      PlaqueAtlasT.earlyPt (atl D Wf) j q.1 ∈ hitP D Wf ν Q.C (Q.Ap i) j := by
    have h3 := ae_restrict_mem (μ := stageMeas ν lab S) hHm
    have hk : IsMarkovKernel (Q.kapP i N j) := Kernel.IsMarkovKernel.comap _ _
    have hk' := Kernel.IsMarkovKernel.comap (Q.kapP i N j) hv
    exact Sat10Rel.ae_compProd_fst ((Q.kapP i N j).comap _ hv) h3 |>.mono fun _ h => h
  filter_upwards [h2] with q h5 h6 K hd e
  set y := PlaqueAtlasT.earlyPt (atl D Wf) j q.1 with hy
  have hca : (atl D Wf).cmp y.1.2 ∈ I.G.completeC := (Q.hfull i h5.2.1).1
  have hqL : (atl D Wf).plaqueEv (y.1.2, y.2) ∈ Q.Lc := Q.hin i _ h5.2.1 _ h5.2.2.1
  have h0L : (atl D Wf).plaqueEv (y.1.2, 0) ∈ Q.Lc := Q.hin i _ h5.2.1 _
    (fun k _ => ⟨le_rfl, zero_lt_one⟩)
  have hx2 : I.G.V.Ωf (I.G.dev ((atl D Wf).plaqueEv (y.1.2, 0))).1
      (I.G.dev ((atl D Wf).plaqueEv (y.1.2, y.2))).2 = 1 := by
    have h1 : (I.G.dev ((atl D Wf).plaqueEv (y.1.2, y.2))).2 =
        (I.G.dev ((atl D Wf).plaqueEv (y.1.2, 0))).2 := by
      rw [StageTestsV4.labRow_eq I.G (atl D Wf) hca y.2,
        StageTestsV4.labRow_eq I.G (atl D Wf) hca 0]
    rw [h1]; exact I.G.dev_area _
  have hc := (Sat15Rel.cptC_spec Q.hLc).2.2 K hd e _ hqL (hK.good i j y ⟨h5, h6⟩) _ h0L hx2
  have hC : Sat15Rel.cptC I.G Q.hLc ≤ Sat14Rel.bdC Q.B85 p :=
    Q.hCx.trans (Sat15Rel.Cx_le_bdC Q.B85 p)
  exact ⟨fun v => (hc.1 v).trans (mul_le_mul_of_nonneg_right hC (eucl_nonneg _)),
    fun v => (hc.2 v).trans (mul_le_mul_of_nonneg_right hC (norm_nonneg _))⟩

/-- **the source and the partner's plaque lie in one conical period box** (tex 2187–2188,
4783–4785) at almost every pair of the experiment -/
lemma PatchIn.hbox_ex {I7 : Sec7Inputs I.G} {hL : LabelData ν lab} {hSm : MeasurableSet S}
    {hfacts : ∀ᵐ ζ ∂ν, lab ζ ∈ S → ∀ j : ℕ, LabFacts I lab Wst p (bwd j (lab ζ))}
    {hG1 : ∀ᵐ ω ∂(stageMeas ν lab S), ω ∈ lblG0 ν (atl D Wf) Q.C lab}
    {hCr : Sat13Rel.RegCpt I.G ν lab S εunc Cr} {hPS : ∀ Y, 0 < gramDet (PS Y)}
    {hrow : RowIn D Wf ν S} {hK : Q.SrcOK εunc} (i : Fin Q.Kp) (N j : ℕ) (_hj : Q.Rc.j₀ ≤ j) :
    ∀ᵐ q ∂((Q.toPatch hνM hνC hna hdp I7 hL hSm hfacts hG1 hCr hPS hrow hK).Ex i N j),
      Sat11Rel.PatchBox (atl D Wf) (Sat15Rel.boxNum Q.hLc Q.hρs).1
        (Sat11Rel.ptOf (atl D Wf) (PlaqueAtlasT.earlyPt (atl D Wf) j q.1)) q.2 := by
  have hψ := fun m => measurable_cellBin Q.C (Q.hcp i N j) m
  have hHm := PlaqueAtlasT.measurable_earlyPt (atl D Wf) j (measurableSet_hitD D Wf (Q.hAp i)
      (fun _ => measurableSet_lblG0 ν _ Q.C lab) j)
  have hv := (measurable_mjOf (W := W0 A) (fun _ => measurable_const) Q.Bst
    (fun j => PlaqueAtlasT.measurable_earlyPt (atl D Wf) j (measurableSet_hitD D Wf (Q.hAp i)
      (fun _ => measurableSet_lblG0 ν _ Q.C lab) j)) N j).prodMk
      (measurable_fst.comp (PlaqueAtlasT.measurable_earlyPt (atl D Wf) j))
  have h : ∀ᵐ q ∂((Q.toPatch hνM hνC hna hdp I7 hL hSm hfacts hG1 hCr hPS hrow hK).Ex i N j),
      (PlaqueAtlasT.earlyPt (atl D Wf) j q.1).1.2 ∈ Q.Ap i ∧ q.2.2 ∈ Q.Ap i :=
    ae_ex_of_match (Good := fun q => q.1.2 ∈ Q.Ap i ∧ q.2.2 ∈ Q.Ap i)
      ((stageMeas ν lab S).restrict
      (patchHs (fun j => PlaqueAtlasT.earlyPt (atl D Wf) j) (hitP D Wf ν Q.C (Q.Ap i)) j))
    (measurable_fst.comp (PlaqueAtlasT.measurable_earlyPt (atl D Wf) j)) hv (fun _ => rfl)
    (lawP_eq Q.C (Q.hAp i) j) hψ (fun m => Q.ae_mem_pair i N j m)
    (comap_cellKernel _ hψ (fun _ _ => rfl) _ fun _ _ => rfl)
  have h2 : ∀ᵐ q ∂((Q.toPatch hνM hνC hna hdp I7 hL hSm hfacts hG1 hCr hPS hrow hK).Ex i N j),
      PlaqueAtlasT.earlyPt (atl D Wf) j q.1 ∈ hitP D Wf ν Q.C (Q.Ap i) j := by
    have h3 := ae_restrict_mem (μ := stageMeas ν lab S) hHm
    have hk : IsMarkovKernel (Q.kapP i N j) := Kernel.IsMarkovKernel.comap _ _
    have hk' := Kernel.IsMarkovKernel.comap (Q.kapP i N j) hv
    exact Sat10Rel.ae_compProd_fst ((Q.kapP i N j).comap _ hv) h3 |>.mono fun _ h => h
  filter_upwards [h, h2] with q h4 h5
  exact Sat15Rel.patchBox_of_sheet Q.hLc Q.hρs (atl D Wf) (Q.hin i _ h4.1 _ h5.2.2.1)
    (Q.hfull i h4.2).1 Q.hrbox ((Q.hpair i _ h4.1 _ h4.2).near _
      ⟨fun k => (h5.2.2.1 k (mem_univ k)).1, fun k => (h5.2.2.1 k (mem_univ k)).2.le⟩)

/-- **The ties of the constructed patches** (tex 2894, 2898–2908, 2937–2942): the label of the
plaque
is that of the source, the drawn partner has the label of the source, and the cube coordinate is
the coordinate of the first row in the frame of the cube -/
noncomputable def PatchIn.ties {I7 : Sec7Inputs I.G} {hL : LabelData ν lab} {hSm : MeasurableSet S}
    {hfacts : ∀ᵐ ζ ∂ν, lab ζ ∈ S → ∀ j : ℕ, LabFacts I lab Wst p (bwd j (lab ζ))}
    {hG1 : ∀ᵐ ω ∂(stageMeas ν lab S), ω ∈ lblG0 ν (atl D Wf) Q.C lab}
    {hCr : Sat13Rel.RegCpt I.G ν lab S εunc Cr} {hPS : ∀ Y, 0 < gramDet (PS Y)}
    {hrow : RowIn D Wf ν S} {hK : Q.SrcOK εunc}
    (x₀ : unitAreaLocus A)
    (hprob : ∀ᵐ ω ∂ν, IsProbabilityMeasure (lab ω)) (hfst : FirstY D Wf ν S) :
    PatchTies (Q.toPatch hνM hνC hna hdp I7 hL hSm hfacts hG1 hCr hPS hrow hK) PS where
  Hc := Q.Hc
  Kc := Q.Kc
  Mt := Q.Mt
  hMt := Q.hMt
  hcorr := Q.hcorr
  Λb := fun a => lawOfCode Q.C.LC x₀ (Q.C.LC.code (Q.C.lblR a))
  hΛm := (measurable_lawOfCode Q.C.LC x₀).comp (Q.C.LC.hcode.comp Q.C.hlblR)
  hΛO := fun i j => by
    filter_upwards [ae_stageMeas_of_ae ν hprob] with ω hω h
    have h1 : PlaqueAtlasT.earlyPt (atl D Wf) j ω ∈ hitP D Wf ν Q.C (Q.Ap i) j := h
    have h2 := (earlyPt_mem_hitD D Wf (Q.hfull i) j ω).1 h1
    have h3 : Q.C.lblR (PlaqueAtlasT.earlyPt (atl D Wf) j ω).1 = lab ω :=
      lblR_of_mem_lblG0 h2.2 j ⟨rfl, (Q.hfull i h1.2.1).1⟩
    have h4 : Q.C.LC.dec (Q.C.LC.code (lab ω)) = lab ω := Q.C.LC.dec_code _ hω
    have h5 : ((lawOfCode Q.C.LC x₀ (Q.C.LC.code (lab ω)) : ProbabilityMeasure (unitAreaLocus A)) :
        Measure (unitAreaLocus A)) = lab ω := by
      rw [lawOfCode, Sat10Rel.labPM_coe (by rw [h4]; exact hω), h4]
    have h6 : lawOfCode Q.C.LC x₀ (Q.C.LC.code (lab ω)) = Sat10Rel.labPM lab ω :=
      Subtype.ext (h5.trans (Sat10Rel.labPM_coe hω).symm)
    change lawOfCode Q.C.LC x₀ (Q.C.LC.code (Q.C.lblR (PlaqueAtlasT.earlyPt (atl D Wf) j ω).1)) =
      Sat10Rel.labPM lab ω
    rw [h3, h6]
  hκΛ := fun i N j => (Q.ae_code_ex hdp i N j).mono fun _ hq =>
    congrArg (lawOfCode Q.C.LC x₀) hq
  xp := fun _ a => (cubeReadD D).x₀ a.2
  wp := fun _ a k => (cubeReadD D).wd a.2 (Fin.cast hdp k)
  hframe := fun i j => by
    have hm := (Q.toPatch hνM hνC hna hdp I7 hL hSm hfacts hG1 hCr hPS hrow hK).M.measurableSet_A j
        i
    filter_upwards [ae_restrict_mem hm] with ω hω
    have h1 : PlaqueAtlasT.earlyPt (atl D Wf) j ω ∈ hitP D Wf ν Q.C (Q.Ap i) j := hω
    have h2 := (cubeReadD D).row (PlaqueAtlasT.earlyPt (atl D Wf) j ω).1.2 (Q.hfull i h1.2.1).1
      (PlaqueAtlasT.earlyPt (atl D Wf) j ω).2
    refine Eq.trans h2 (congrArg _ ?_)
    exact (Equiv.sum_comp (finCongr hdp) fun k : Fin p =>
      (PlaqueAtlasT.earlyPt (atl D Wf) j ω).2 k •
        (cubeReadD D).wd (PlaqueAtlasT.earlyPt (atl D Wf) j ω).1.2 k).symm
  C₀ := Sat14Rel.bdC Q.B85 p
  hbd := fun i N j hj => Q.hbd_ex hdp hfst i N j hj
  hch := fun i N j hj => Q.hch_ex hdp i N j hj
  rp := fun _ => (Sat15Rel.boxNum Q.hLc Q.hρs).1
  hrp := fun _ => (Sat15Rel.exists_patchBox_num Q.hLc Q.hρs).choose_spec.1
  hbox := fun i N j hj => Q.hbox_ex hdp i N j hj
  hΦeq := fun i N j hj => Q.hΦeq_ex hdp i N j hj

end Ties

/-! ## The premises of the constructions, and the patches of the clause `hgeomRel` -/

variable (D Wf ν S PS) in
/-- **What the constructions of this file use of the stage**, all proved at the top
(`Thm18.hgeomRel_tail`): it is a premise of the clause `hgeomRel`, never asked -/
structure StageFacts (s : ℕ) (ε : ℝ≥0∞) (Cr : Set (unitAreaLocus A)) : Prop where
  /-- the dimension of the plaques (tex 2821) -/
  dim : s + (I.G.V.N - 2) / 2 + 1 = p
  /-- the dimensions of `D`, `C_j`, `Q` (tex 4783–4787) -/
  dimV : I.G.V.dV ≤ p + 1 + nP + (Module.finrank ℝ I.G.V.K - s)
  meas : MeasurableSet S
  /-- the earlier points of the source see the plane of the label (`Sat10Inc.ae_labFacts_stgPlane`)
  -/
  facts : ∀ᵐ ζ ∂ν, lab ζ ∈ S → ∀ j : ℕ, LabFacts I lab Wst p (bwd j (lab ζ))
  /-- the label of the plaque of an earlier point is that of the source
  (`Sat6Labels.hlblS_of_earlier`) -/
  label : ∀ C : CodeIn (atl D Wf), C.lblR = lblR_of_atlas D.toLabelAtlasL →
    ∀ᵐ ω ∂(stageMeas ν lab S), ω ∈ lblG0 ν (atl D Wf) C lab
  prob : ∀ᵐ ω ∂ν, IsProbabilityMeasure (lab ω)
  /-- the compact set that the patches cover (`Sat13Rel.exists_regCpt`) -/
  cov : Sat13Rel.RegCpt I.G ν lab S ε Cr
  /-- the frames of the projected flag are bases (`CocyclePinS.canonFrames_hPSi`) -/
  frames : ∀ Y, 0 < gramDet (PS Y)
  /-- the frames of the projected flag are Borel -/
  mPS : Measurable PS
  row : RowIn D Wf ν S
  good : ∀ᵐ ω ∂(stageMeas ν lab S), ω ∈ I.G.good
  first : FirstY D Wf ν S
  /-- the flag and the plane at the earlier points (`Sat8Rel.VisitPrem.flag`, `Sat14Rel.ae_plnSet`;
  tex 1884–1889, 4497, 4531–4533) -/
  src : ∀ᵐ ω ∂(stageMeas ν lab S), (∀ J : ℕ, Sat9Rel.FlagAt I.G PS J (SL2.aSL (-(J : ℝ)) • ω)) ∧
    ω ∈ Sat14Rel.PlnSet I.G PS univ s (atl D Wf)
  /-- the constants of the tails (`Sat15Rel.srcLo_of`; tex 4747–4749) -/
  lo : Sat15Rel.SrcLo I.G PS (stageMeas ν lab S)

/-! ## The retained sources whose kernels are carried by their cells -/

section Shr

variable (Q : PatchIn D Wf ν S Cr P57 s Lo)

/-- the kernel of a label is carried by the labels of its cell on complete components (tex
2898–2908: "Conditional support on the exact fiber") -/
def PatchIn.CellOK (i : Fin Q.Kp) (N j : ℕ) (a : ℕ × (atl D Wf).𝒜) : Prop :=
  ∀ᵐ a' ∂(matchKernel (lawP D Wf ν S Q.C (Q.Ap i) j) (measurable_cellBin Q.C (Q.hcp i N j) 0) a),
    cellBin Q.C (Q.cp i N j) 0 a' = cellBin Q.C (Q.cp i N j) 0 a ∧
      (atl D Wf).cmp a'.2 ∈ I.G.completeC

omit [IsFiniteMeasure ν] [Fact (ν (lab ⁻¹' S) ≠ 0)] in
/-- the labels of the hits lie on complete components -/
lemma ae_complete_lawP (C : CodeIn (atl D Wf)) {Ap : Set (Code I.G)} (hAp : MeasurableSet Ap)
    (hfull : Ap ⊆ (cubeReadD D).full) (j : ℕ) :
    ∀ᵐ a ∂(lawP D Wf ν S C Ap j), (atl D Wf).cmp a.2 ∈ I.G.completeC := by
  have hι := PlaqueAtlasT.measurable_earlyPt (atl D Wf) j
  rw [PatchIn.lawP_eq C hAp j]
  refine (ae_map_iff (measurable_fst.comp hι).aemeasurable
    (((atl D Wf).hcmp.comp measurable_snd) I.G.measurableSet_completeC)).2 ?_
  exact (ae_restrict_mem (hι (measurableSet_hitD D Wf hAp (fun _ =>
    measurableSet_lblG0 ν _ C lab) j))).mono fun ω hω => (hfull hω.2.1).1

/-- almost every label of the hits is of this kind -/
lemma PatchIn.ae_cellOK (i : Fin Q.Kp) (N j : ℕ) :
    ∀ᵐ a ∂(lawP D Wf ν S Q.C (Q.Ap i) j), Q.CellOK i N j a :=
  Measure.ae_ae_of_ae_compProd ((ae_matchKernel_fiber _
    (measurable_cellBin Q.C (Q.hcp i N j) 0)).and
      (PatchIn.ae_snd_match _ (ae_complete_lawP Q.C (Q.hAp i) (Q.hfull i) j)))

/-- the null set of the exceptional labels -/
noncomputable def PatchIn.excL (i : Fin Q.Kp) (N j : ℕ) : Set (ℕ × (atl D Wf).𝒜) :=
  toMeasurable (lawP D Wf ν S Q.C (Q.Ap i) j) {a | ¬ Q.CellOK i N j a}

/-- the bounds `C_S, C_l` of the patches (tex 4747–4749) -/
noncomputable def PatchIn.CT : ℝ × ℝ := Lo.C (2 * (Q.Cσ ^ 3) ^ 2) Q.εT

lemma PatchIn.CT_spec : 0 ≤ Q.CT.1 ∧ 0 ≤ Q.CT.2 ∧
    ∀ J : ℕ, stageMeas ν lab S (Sat11Com.SrcBd I.G PS Q.Hc Q.Kc Q.CT.1 Q.CT.2 J)ᶜ ≤ Q.εT := by
  obtain ⟨h1, h2, h3⟩ := Lo.tails.C_spec Q.hMt Q.hεT
  exact ⟨h1, h2, h3 Q.Hc Q.Kc Q.hcorr⟩

/-- the good terminal points of the visit `j`: good, retained, with bounded splitting and slope at
the earlier point, with the flag and the plane there, with the marked terminal point in `Lσ`, and at
the visits that count with the prefix bound -/
def PatchIn.srcG (j : ℕ) : Set (unitAreaLocus A) :=
  {ω | (ω ∈ I.G.good ∧ (∀ J : ℕ, Sat9Rel.FlagAt I.G PS J (SL2.aSL (-(J : ℝ)) • ω)) ∧
    ω ∈ Sat14Rel.PlnSet I.G PS univ s (atl D Wf)) ∧ ω ∈ Q.Tm ∧
      ω ∈ Sat11Com.SrcBd I.G PS Q.Hc Q.Kc Q.CT.1 Q.CT.2 j ∧ I.G.sec ω ∈ Q.Lσ ∧
        (Q.Rc.j₀ ≤ j → ω ∈ Sat9Rel.PrefixGood I.G PS Q.Hc Q.Kc 0 j)}

/-- the same up to a null set (a Borel set) -/
noncomputable def PatchIn.srcT (j : ℕ) : Set (unitAreaLocus A) :=
  (toMeasurable (stageMeas ν lab S) (Q.srcG j)ᶜ)ᶜ

lemma PatchIn.srcT_subset (j : ℕ) : Q.srcT j ⊆ Q.srcG j := fun ω hω => by
  by_contra h
  exact hω (subset_toMeasurable _ _ h)

/-- the plaque data of the hits whose cube coordinate is not in the margin -/
noncomputable def PatchIn.marN : Set ((ℕ × (atl D Wf).𝒜) × (Fin p → ℝ)) :=
  ⋃ i, ⋃ j, hitP D Wf ν Q.C (Q.Ap i) j ∩ Prod.snd ⁻¹' (Sat15Rel.marSet p Q.B85.ηm)ᶜ

lemma PatchIn.measurableSet_marN : MeasurableSet Q.marN :=
  MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun j =>
    (measurableSet_hitD D Wf (Q.hAp i) (fun _ => measurableSet_lblG0 ν _ Q.C lab) j).inter
      (measurable_snd (Sat15Rel.measurableSet_marSet _ _).compl)

/-- the plaque data whose source is good in the sense of `srcG`, with the margin -/
noncomputable def PatchIn.srcY : Set ((ℕ × (atl D Wf).𝒜) × (Fin p → ℝ)) :=
  {y | PlaqueAtlasT.toZero (atl D Wf) y.1.1 y ∈ Q.srcT y.1.1} ∩ Q.marNᶜ

lemma PatchIn.measurableSet_srcY : MeasurableSet Q.srcY := by
  refine MeasurableSet.inter ?_ Q.measurableSet_marN.compl
  have e : {y : (ℕ × (atl D Wf).𝒜) × (Fin p → ℝ) | PlaqueAtlasT.toZero (atl D Wf) y.1.1 y ∈
      Q.srcT y.1.1} = ⋃ j : ℕ, {y | y.1.1 = j} ∩
        PlaqueAtlasT.toZero (atl D Wf) j ⁻¹' Q.srcT j := by
    ext y; simp
  rw [e]
  exact MeasurableSet.iUnion fun j =>
    ((measurable_fst.comp measurable_fst) (measurableSet_singleton j)).inter
      (PlaqueAtlasT.measurable_toZero (atl D Wf) j (measurableSet_toMeasurable _ _).compl)

end Shr

section Shr2

variable (Q : PatchAsk D Wf ν S εunc Cr P57 s Lo) (F : StageFacts D Wf ν S PS s εunc Cr)
  (hνM : ν (μ.support)ᶜ = 0)
  (hνC : ∀ᵐ x ∂ν, ∀ q : I.G.Mt, I.G.pr q = x → I.G.comp q ∈ I.G.completeC)
  (I7 : Sec7Inputs I.G) (hL : LabelData ν lab)

include F hνM hνC I7 hL in
/-- **the loss of the smaller source domain** at one visit: the numbers of `PatchAsk.hRcl` -/
lemma PatchAsk.loss_shr (j : ℕ) :
    stageMeas ν lab S (PlaqueAtlasT.earlyPt (atl D Wf) j ⁻¹' ((Q.Rc.Rg ∩ Q.srcY) ∩ ⋂ i, ⋂ N, ⋂ j,
      (hitP D Wf ν Q.C (Q.Ap i) j ∩ Prod.fst ⁻¹' Q.excL i N j)ᶜ)ᶜ) ≤ εunc / 4 := by
  have hι := fun j => PlaqueAtlasT.measurable_earlyPt (atl D Wf) j
  have h0 : ∀ i N, stageMeas ν lab S (PlaqueAtlasT.earlyPt (atl D Wf) j ⁻¹'
      (hitP D Wf ν Q.C (Q.Ap i) j ∩ Prod.fst ⁻¹' Q.excL i N j)) = 0 := fun i N => by
    have h1 : lawP D Wf ν S Q.C (Q.Ap i) j (Q.excL i N j) = 0 := by
      rw [PatchIn.excL, measure_toMeasurable]
      exact Q.ae_cellOK i N j
    rw [PatchIn.lawP_eq Q.C (Q.hAp i) j] at h1
    have hm := measurable_fst.comp (hι j)
    have h2 := (Measure.map_apply hm (measurableSet_toMeasurable _ _)).symm.trans h1
    rw [Measure.restrict_apply (hm (measurableSet_toMeasurable _ _))] at h2
    refine measure_mono_null ?_ h2
    intro ω hω
    exact ⟨hω.2, hω.1⟩
  have h1 : stageMeas ν lab S (⋃ i, ⋃ N, PlaqueAtlasT.earlyPt (atl D Wf) j ⁻¹'
      (hitP D Wf ν Q.C (Q.Ap i) j ∩ Prod.fst ⁻¹' Q.excL i N j)) = 0 :=
    measure_iUnion_null fun i => measure_iUnion_null fun N => h0 i N
  have h2 : stageMeas ν lab S {ω | ω ∉ goodAt I.G j} = 0 :=
    ae_stageMeas_of_ae ν (LabelAtlas.ae_goodAt ν hνM hνC j)
  -- the margin
  have h5 : stageMeas ν lab S {ω | PlaqueAtlasT.earlyPt (atl D Wf) j ω ∈ Q.marN} ≤
      ENNReal.ofReal (2 * p * Q.B85.ηm) := by
    refine (measure_mono ?_).trans (Sat15Rel.margin_loss_le D Wf I7
      (Ap := ⋃ i, Q.Ap i) (Gd := fun _ => lblG0 ν (atl D Wf) Q.C lab) (MeasurableSet.iUnion Q.hAp)
      (iUnion_subset Q.hfull) (fun _ => F.label Q.C Q.hC)
      (fun _ => measurableSet_lblG0 ν (atl D Wf) Q.C lab) hL F.meas F.facts Q.B85.ηm j)
    intro ω hω
    obtain ⟨i, hi⟩ := mem_iUnion.1 (show PlaqueAtlasT.earlyPt (atl D Wf) j ω ∈ Q.marN from hω)
    obtain ⟨j', hj', hz⟩ := mem_iUnion.1 hi
    have h6 : j = j' := hj'.1
    subst h6
    exact ⟨⟨hj'.1, mem_iUnion.2 ⟨i, hj'.2.1⟩, hj'.2.2⟩, hz⟩
  -- the good terminal points
  have h7 : stageMeas ν lab S (toMeasurable (stageMeas ν lab S) (Q.srcG j)ᶜ) ≤
      stageMeas ν lab S (Sat14Rel.TmC PS P57 Q.Cσ)ᶜ + (Q.εT +
        (stageMeas ν lab S {Y | I.G.sec Y ∉ Q.Lσ} + Q.εT)) := by
    rw [measure_toMeasurable]
    have h8 : stageMeas ν lab S {ω | ¬ (ω ∈ I.G.good ∧
        (∀ J : ℕ, Sat9Rel.FlagAt I.G PS J (SL2.aSL (-(J : ℝ)) • ω)) ∧
          ω ∈ Sat14Rel.PlnSet I.G PS univ s (atl D Wf))} = 0 :=
      F.good.and F.src
    have h9 : (Q.srcG j)ᶜ ⊆ {ω | ¬ (ω ∈ I.G.good ∧
        (∀ J : ℕ, Sat9Rel.FlagAt I.G PS J (SL2.aSL (-(J : ℝ)) • ω)) ∧
          ω ∈ Sat14Rel.PlnSet I.G PS univ s (atl D Wf))} ∪ ((Sat14Rel.TmC PS P57 Q.Cσ)ᶜ ∪
            ((Sat11Com.SrcBd I.G PS Q.Hc Q.Kc Q.CT.1 Q.CT.2 j)ᶜ ∪ ({Y | I.G.sec Y ∉ Q.Lσ} ∪
              {ω | ¬ (Q.Rc.j₀ ≤ j → ω ∈ Sat9Rel.PrefixGood I.G PS Q.Hc Q.Kc 0 j)}))) := by
      intro ω hω
      by_contra hno
      simp only [mem_union, not_or] at hno
      exact hω ⟨not_not.1 hno.1, not_not.1 hno.2.1, not_not.1 hno.2.2.1, not_not.1 hno.2.2.2.1,
        not_not.1 hno.2.2.2.2⟩
    have h10 : stageMeas ν lab S {ω | ¬ (Q.Rc.j₀ ≤ j →
        ω ∈ Sat9Rel.PrefixGood I.G PS Q.Hc Q.Kc 0 j)} ≤ Q.εT := by
      by_cases hj : Q.Rc.j₀ ≤ j
      · refine (measure_mono fun ω hω => ?_).trans
          (Lo.J_spec Q.hMt Q.hεT Q.hcorr (Q.hJ₀.trans hj))
        exact fun h => hω fun _ => h
      · have he : {ω | ¬ (Q.Rc.j₀ ≤ j → ω ∈ Sat9Rel.PrefixGood I.G PS Q.Hc Q.Kc 0 j)} = ∅ :=
          eq_empty_of_forall_notMem fun ω hω => hω fun h => absurd h hj
        rw [he, measure_empty]; exact zero_le
    refine (measure_mono h9).trans ((measure_union_le _ _).trans ?_)
    rw [h8, zero_add]
    exact (measure_union_le _ _).trans (add_le_add le_rfl ((measure_union_le _ _).trans
      (add_le_add (Q.CT_spec.2.2 j) ((measure_union_le _ _).trans (add_le_add le_rfl h10)))))
  have h3 : PlaqueAtlasT.earlyPt (atl D Wf) j ⁻¹' ((Q.Rc.Rg ∩ Q.srcY) ∩ ⋂ i, ⋂ N, ⋂ j,
      (hitP D Wf ν Q.C (Q.Ap i) j ∩ Prod.fst ⁻¹' Q.excL i N j)ᶜ)ᶜ ⊆
      ((PlaqueAtlasT.earlyPt (atl D Wf) j ⁻¹' Q.Rc.Rgᶜ ∪
        toMeasurable (stageMeas ν lab S) (Q.srcG j)ᶜ) ∪
          {ω | PlaqueAtlasT.earlyPt (atl D Wf) j ω ∈ Q.marN}) ∪ ({ω | ω ∉ goodAt I.G j} ∪
          ⋃ i, ⋃ N, PlaqueAtlasT.earlyPt (atl D Wf) j ⁻¹'
            (hitP D Wf ν Q.C (Q.Ap i) j ∩ Prod.fst ⁻¹' Q.excL i N j)) := by
    intro ω hω
    by_contra hno
    simp only [mem_union, not_or] at hno
    obtain ⟨⟨⟨k1, k2⟩, k5⟩, k3, k4⟩ := hno
    have k3' : ω ∈ goodAt I.G j := not_not.1 k3
    refine hω ⟨⟨not_not.1 k1, ?_, k5⟩, mem_iInter.2 fun i => mem_iInter.2 fun N =>
      mem_iInter.2 fun j' h5 => ?_⟩
    · show PlaqueAtlasT.toZero (atl D Wf) j (PlaqueAtlasT.earlyPt (atl D Wf) j ω) ∈ Q.srcT j
      rw [PlaqueAtlasT.toZero_earlyPt _ j ω ((PlaqueAtlasT.earlyPt_mem_iff _ j ω).2
        (((atl D Wf).earlyPt_mem_iff j ω).2 k3'))]
      exact k2
    · have h6 : j = j' := h5.1.1
      subst h6
      exact k4 (mem_iUnion.2 ⟨i, mem_iUnion.2 ⟨N, h5⟩⟩)
  refine (measure_mono h3).trans ((measure_union_le _ _).trans ?_)
  rw [measure_union_null h2 h1, add_zero, ENNReal.le_div_iff_mul_le (Or.inl (by norm_num))
    (Or.inl (by norm_num)), mul_comm]
  refine le_trans (mul_le_mul' le_rfl ?_) Q.hRcl
  refine (measure_union_le _ _).trans ((add_le_add ((measure_union_le _ _).trans
    (add_le_add (Q.Rc.hεG j) h7)) h5).trans (le_of_eq ?_))
  ring

/-- **The same patches with a small set of plaque data left out of the retained source domain**:
a null set ("pulling the conull sets back to the sources before selecting witnesses", tex
3687–3689), the sources outside the retained terminal points (tex 4745–4749), those over which
`S^{[j]}` or the lift slope is large (tex 4747–4749) and those near the boundary of the cube (tex
3211–3212); the loss is that of `PatchAsk.hRcl` -/
noncomputable def PatchAsk.shr : PatchIn D Wf ν S Cr P57 s Lo :=
  { Q.toPatchIn with
    Rc :=
      { j₀ := Q.Rc.j₀
        Rg := (Q.Rc.Rg ∩ Q.srcY) ∩ ⋂ i, ⋂ N, ⋂ j,
          (hitP D Wf ν Q.C (Q.Ap i) j ∩ Prod.fst ⁻¹' Q.excL i N j)ᶜ
        hRg := (Q.Rc.hRg.inter Q.measurableSet_srcY).inter (MeasurableSet.iInter fun i =>
          MeasurableSet.iInter fun N => MeasurableSet.iInter fun j =>
            ((measurableSet_hitD D Wf (Q.hAp i)
              (fun _ => measurableSet_lblG0 ν _ Q.C lab) j).inter
                (measurable_fst (measurableSet_toMeasurable _ _))).compl)
        εG := εunc / 4
        hεG := fun j => Q.loss_shr F hνM hνC I7 hL j } }

/-- the terminal point of a retained source of `Q.shr` is good in the sense of `srcG` -/
theorem PatchAsk.shr_mem (i : Fin Q.Kp) (j : ℕ) (y : (ℕ × (atl D Wf).𝒜) × (Fin p → ℝ))
    (hy : y ∈ hitP D Wf ν Q.C (Q.Ap i) j ∩ (Q.shr F hνM hνC I7 hL).Rc.Rg) :
    PlaqueAtlasT.toZero (atl D Wf) j y ∈ Q.srcG j := by
  have h1 : y.1.1 = j := hy.1.1
  have h2 := Q.srcT_subset _ hy.2.1.2.1
  rwa [h1] at h2

/-- **the retained sources of `Q.shr` are good with retained terminal points and with the compact
bounds of `Sat13Rel.SrcGeo`** -/
theorem PatchAsk.shr_srcOK0 : (Q.shr F hνM hνC I7 hL).SrcOK0 εunc := by
  have h := Q.shr_mem F hνM hνC I7 hL
  have hgd : ∀ i j, ∀ y ∈ hitP D Wf ν Q.C (Q.Ap i) j ∩ (Q.shr F hνM hνC I7 hL).Rc.Rg,
      I.G.pr ((atl D Wf).plaqueEv (y.1.2, y.2)) ∈ I.G.good := fun i j y hy =>
    (I.G.smul_mem_good_iff _ _).1 (h i j y hy).1.1
  refine ⟨hgd, fun i j y hy => (h i j y hy).2.1, fun i j y hy => ?_, ENNReal.mul_div_le, F.dimV,
    F.mPS, fun i j y hy => ?_⟩
  rotate_left
  · obtain ⟨⟨-, -, hpl⟩, -, -, -⟩ := h i j y hy
    have e1 := earlyPt_toZero D Wf (Q.hfull i) j hy.1
    have hP := hpl j (by rw [e1]; exact ⟨hy.1.1, (Q.hfull i hy.1.2.1).1⟩)
    rw [e1] at hP
    have h1 := StageGraphObjs.finrank_relQnat I.G (atl D Wf) (K := Sat13Rel.K85 I.G) rfl y.1
    have h2 := hP.finrank_inf ((gramDet_pos_iff _).1 (F.frames _)) (K := Sat13Rel.K85 I.G) rfl
    omega
  obtain ⟨⟨hg, hfl, hpl⟩, -, hbd, -⟩ := h i j y hy
  set q := (atl D Wf).plaqueEv (y.1.2, y.2) with hq
  have hqL : q ∈ Q.Lc := Q.hin i _ hy.1.2.1 _ hy.1.2.2.1
  have hqg : I.G.pr q ∈ I.G.good := hgd i j y hy
  obtain ⟨hC1, hCb, hCc⟩ := Sat15Rel.cptC_spec Q.hLc
  -- the plane of the label at the marked source
  have e0 : SL2.aSL (-(j : ℝ)) • PlaqueAtlasT.toZero (atl D Wf) j y = I.G.pr q := by
    show SL2.aSL (-(j : ℝ)) • SL2.aSL (j : ℝ) • I.G.pr q = _
    rw [smul_smul, SL2.aSL_mul, neg_add_cancel, SL2.aSL_zero, one_smul]
  have e1 := earlyPt_toZero D Wf (Q.hfull i) j hy.1
  have hca : (atl D Wf).cmp y.1.2 ∈ I.G.completeC := (Q.hfull i hy.1.2.1).1
  have hP := hpl j (by rw [e1]; exact ⟨hy.1.1, hca⟩)
  rw [e1, e0, show I.G.sec (I.G.pr q) = q from hy.1.2.2.2.1] at hP
  have hfl' := hfl j
  rw [e0] at hfl'
  -- the axis `x_*`: the base point of the plaque
  have h0L : (atl D Wf).plaqueEv (y.1.2, 0) ∈ Q.Lc := Q.hin i _ hy.1.2.1 _
    (fun k _ => ⟨le_rfl, zero_lt_one⟩)
  have hx1 : (I.G.dev ((atl D Wf).plaqueEv (y.1.2, 0))).1 ∈
      LinearMap.range (StageIncV3.coneV I.G (atl D Wf) y.1.2) := by
    rw [StageIncV3.dev_plaqueEv_fst I.G (atl D Wf) hca]; exact ⟨_, rfl⟩
  have hx2 : I.G.V.Ωf (I.G.dev ((atl D Wf).plaqueEv (y.1.2, 0))).1 (I.G.dev q).2 = 1 := by
    have h1 : (I.G.dev q).2 = (I.G.dev ((atl D Wf).plaqueEv (y.1.2, 0))).2 := by
      rw [hq, StageTestsV4.labRow_eq I.G (atl D Wf) hca y.2,
        StageTestsV4.labRow_eq I.G (atl D Wf) hca 0]
    rw [h1]; exact I.G.dev_area _
  have hdim : (Sat13Rel.K85 I.G).d = I.G.V.N - 2 + I.G.V.r + 2 := by
    have h1 := I.dV_eq
    have h2 := I.two_le_N q
    change I.G.V.dV = _
    omega
  have hc := hCc (Sat13Rel.K85 I.G) rfl (finCongr hdim) q hqL hqg _ h0L hx2
  have hT := Sat15Rel.trb_of_srcBd (atl D Wf) (K := Sat13Rel.K85 I.G) rfl hP
    ((gramDet_pos_iff _).1 (F.frames _)) (finCongr hdim) hx1 hx2 hfl'
    (zero_le_one.trans hC1) Q.CT_spec.1 Q.CT_spec.2.1 hbd hc.1 hc.2
  refine ⟨?_, ?_, fun v hv c hc w hw => ?_⟩
  · show ‖Sat10Rel.cst I.G (K := Sat13Rel.K85 I.G) rfl (I.G.dev q).1‖ ≤ _
    exact (Sat15Rel.norm_cst (K := Sat13Rel.K85 I.G) rfl _).trans_le
      ((hCb q hqL).1.trans Q.hCx)
  · by_contra hm
    exact hy.2.1.2.2 (mem_iUnion.2 ⟨i, mem_iUnion.2 ⟨j, hy.1, hm⟩⟩)
  · have h1 := hT v hv c hc w hw
    have h2 := mul_le_mul_of_nonneg_right Q.hM (norm_nonneg (v + c + w))
    exact ⟨h1.1.trans h2, h1.2.trans h2⟩

/-- **the kernel of every retained source of `Q.shr` is carried by the cell of the source** -/
lemma PatchAsk.cellOK_of_mem {i : Fin Q.Kp} {N j : ℕ} {y : (ℕ × (atl D Wf).𝒜) × (Fin p → ℝ)}
    (h : y ∈ (Q.shr F hνM hνC I7 hL).Rc.Rg) (hy : y ∈ hitP D Wf ν Q.C (Q.Ap i) j) : Q.CellOK i N
        j y.1
        := by
  have h1 := mem_iInter.1 (mem_iInter.1 (mem_iInter.1 h.2 i) N) j
  by_contra h2
  exact h1 ⟨hy, subset_toMeasurable _ _ h2⟩

/-- **the corrected partner of a retained source has its transport matrix** (tex 3235–3243,
4799–4802) -/
theorem PatchAsk.shr_cont (i : Fin Q.Kp) (N j : ℕ) (m : ℤ) (hj : Q.Rc.j₀ ≤ j) :
    ∀ᵐ q ∂(lawP D Wf ν S Q.C (Q.Ap i) j ⊗ₘ matchKernel (lawP D Wf ν S Q.C (Q.Ap i) j)
      (measurable_cellBin Q.C (Q.hcp i N j) m)), ∀ x,
        (q.1, x) ∈ hitP D Wf ν Q.C (Q.Ap i) j ∩ (Q.shr F hνM hνC I7 hL).Rc.Rg →
        Sat13Rel.trMat I.G j ((atl D Wf).plaqueEv (q.2.2, Q.Φc i N j ((q.1, x), q.2))) =
          Sat13Rel.trMat I.G j ((atl D Wf).plaqueEv (q.1.2, x)) := by
  filter_upwards [Q.ae_mem_pair i N j m, Q.ae_cell i N j m, Q.ae_graph i N j m hj,
    (Q.shr F hνM hνC I7 hL).hΦeq F.frames (Q.shr_srcOK0 F hνM hνC I7 hL) i N j m hj] with
      q h1 h2 h3 h4 x hx
  have hs : Sat13Rel.SrcBd (atl D Wf) (K := Sat13Rel.K85 I.G) rfl Q.B85 s PS Q.Hc Q.Kc Q.Tm j q.1
      x :=
    (Q.shr_srcOK0 F hνM hνC I7 hL).srcBd i j (q.1, x) hx
  have hE := h4 x hx
  have hab := Q.hpair i _ h1.1 _ h1.2
  have hL' := Q.labBd_of_mem i h1.1 h1.2
  have h01 : x ∈ Icc (0 : Fin p → ℝ) 1 :=
    ⟨fun k => (hx.1.2.2.1 k (mem_univ k)).1, fun k => (hx.1.2.2.1 k (mem_univ k)).2.le⟩
  have hd := Sat13Rel.place_pair h2.1 hL' h3 rfl h01 hs hE
  obtain ⟨r', hsh⟩ := hab.sheet x h01 _ (by rw [dist_comm]; exact hd.trans Q.hδs)
  have hy2 : ‖(I.G.dev ((atl D Wf).plaqueEv (q.2.2, Q.Φc i N j ((q.1, x), q.2)))).2 -
      (I.G.dev ((atl D Wf).plaqueEv (q.1.2, x))).2‖ ≤ Q.rp := by
    rw [Sat15Com.snd_const hab.cmpl' _ x]
    exact Sat15Com.sheet_snd (hab.near x h01)
  -- the slope of the partner's plane is of the size of the cells
  have hbj : 2 * ((I.G.V.dV : ℝ) * I.G.V.dV * (Q.C.cr * Real.exp (-(j : ℝ)))) ≤ 1 / 2 := by
    refine le_trans ?_ (Q.hcsm.trans Q.β_le)
    have h5 : Real.exp (-(j : ℝ)) ≤ Real.exp (-(Q.Rc.j₀ : ℝ)) :=
      Real.exp_le_exp.2 (neg_le_neg (Nat.cast_le.2 hj))
    have h6 := Q.C.hcr.le
    gcongr
  have hβ' : ∀ v ∈ StageGraphObjs.colSp (StageGoodBlocks.coneMatK I.G (atl D Wf)
      (K := Sat13Rel.K85 I.G) rfl q.1), ‖Real.exp (-(j : ℝ)) • StageGraphObjs.mCLM
        (StageGraphObjs.relHm I.G (atl D Wf) (K := Sat13Rel.K85 I.G) rfl j q.1 q.2) v‖ ≤
          (Lo.cont.num Q.Lc Q.Lσ Q.ρs Q.B85.M Q.B85.Cx (max Q.Cσ 0)).2 * Real.exp (-(j : ℝ)) *
            ‖v‖ := fun v hv => by
    refine (PatchIn.graph_of_cells Q.hr' Q.hgc hbj le_rfl le_rfl h2.1 h2.2.1 h2.2.2 v hv).trans ?_
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    calc _ = 2 * ((I.G.V.dV : ℝ) * I.G.V.dV * Q.C.cr) * Real.exp (-(j : ℝ)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right Q.hβ₁ (Real.exp_pos _).le
  -- the terminal point
  obtain ⟨⟨hg, -, -⟩, hTm, -, hσ, hpre⟩ := Q.shr_mem F hνM hνC I7 hL i j (q.1, x) hx
  have hpr := Sat15Rel.bounds_of_good hTm.1.2.1 hTm.2
  have hnum := Lo.cont.num_spec Q.hLc Q.hLσ Q.hLσf Q.hρs Q.B85.pos.1 Q.B85.pos.2.2.1
    (le_max_right Q.Cσ 0)
  exact hnum.2.2 (atl D Wf) (K := Sat13Rel.K85 I.G) rfl Q.B85 PS Q.Hc Q.Kc Q.Tm j q.1 q.2 x _ 0 r'
    h2.1 hL' rfl le_rfl le_rfl Q.hη₁ h3 hβ' hs hE (Q.hin i _ h1.1 _ hx.1.2.2.1) hσ hsh
    (hy2.trans Q.hrη) le_rfl hTm.1.2.2.2.1 hTm.1.2.2.2.2.1 hTm.1.2.2.2.2.2
    (fun u => (hpr.2.1 u).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (eucl_nonneg _)))
    (hpre hj)

/-- the retained sources of `Q.shr` have the compact bounds and the continuation fact -/
theorem PatchAsk.shr_srcOK : (Q.shr F hνM hνC I7 hL).SrcOK εunc :=
  { Q.shr_srcOK0 F hνM hνC I7 hL with
    cont := fun i N j m hj => Q.shr_cont F hνM hνC I7 hL i N j m hj }

end Shr2

/-- the patches of the clause `hgeomRel`: those of `Q.shr`, so that a statement for almost every
matched pair holds at every retained source -/
noncomputable abbrev PatchAsk.pt (Q : PatchAsk D Wf ν S εunc Cr P57 s Lo)
    (F : StageFacts D Wf ν S PS s εunc Cr)
    (hνM : ν (μ.support)ᶜ = 0)
    (hνC : ∀ᵐ x ∂ν, ∀ q : I.G.Mt, I.G.pr q = x → I.G.comp q ∈ I.G.completeC)
    (hna : Sat7Rel.SecNoAtom (atl D Wf) (stageMeas ν lab S)) (I7 : Sec7Inputs I.G)
    (hL : LabelData ν lab) : RelPatch I (atl D Wf) ν hνM hνC lab S s hna εunc :=
  (Q.shr F hνM hνC I7 hL).toPatch hνM hνC hna F.dim I7 hL F.meas F.facts (F.label Q.C Q.hC) F.cov
    F.frames F.row (Q.shr_srcOK F hνM hνC I7 hL)

/-- the ties of the patches of the clause `hgeomRel` -/
noncomputable abbrev PatchAsk.pts (Q : PatchAsk D Wf ν S εunc Cr P57 s Lo)
    (F : StageFacts D Wf ν S PS s εunc Cr)
    {hνM : ν (μ.support)ᶜ = 0}
    {hνC : ∀ᵐ x ∂ν, ∀ q : I.G.Mt, I.G.pr q = x → I.G.comp q ∈ I.G.completeC}
    {hna : Sat7Rel.SecNoAtom (atl D Wf) (stageMeas ν lab S)} {I7 : Sec7Inputs I.G}
    {hL : LabelData ν lab}
    (x₀ : unitAreaLocus A) :
    PatchTies (Q.pt F hνM hνC hna I7 hL) PS :=
  PatchIn.ties (Q.shr F hνM hνC I7 hL) F.dim x₀ F.prob F.first

end In

end Rel24
end RationalBilliards
