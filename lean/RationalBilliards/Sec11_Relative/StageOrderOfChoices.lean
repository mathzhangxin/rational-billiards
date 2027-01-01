/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec11_Relative.PropositionAtLabelling
import RationalBilliards.Sec11_Relative.PartnerLabel
import RationalBilliards.Sec11_Relative.MatchedPointsRetained
import RationalBilliards.Sec11_Relative.RowFramesFromCells
import RationalBilliards.Sec11_Relative.RadicalFrame
import RationalBilliards.Sec11_Relative.RowFrameNumbers
import RationalBilliards.Sec11_Relative.RowDisplacements

/-!
# The relative stage, in the order of the choices

A relative stage of Proposition 11.1 from the compact terminal graph and the compact restriction of
the partners (`exists_stageGraph`, `exists_cptRet`), the patches (`Rel24.RelPatch`) and the
constants after them (`Rel24.RelRest`): `Rel24.exists_relStage`. The order is that of tex 4056 and
4890–4905.
-/

open MeasureTheory Set Filter Matrix ProbabilityTheory
open scoped ENNReal NNReal MatrixGroups CompactlySupported Topology BoundedContinuousFunction

namespace RationalBilliards
namespace Rel24

section RelStage24

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open Dynamics Moduli StratumCharts StageChartsV2 StageCodingV3 StageIncV3 StageLossV4
  StratumSkel StratumDisc StratumDisc2 ExperimentCore DiscreteAssembly StratumExp Thm18
  Thm18.StratumInputs Meas77 StageTestsV4 StageMixedV6 StageGoodBlocks StageDiscV7 StratumRel
  RelForecastTests RelAssembly RelDirections StageGraphObjs LabelMeas StageRelV6 StageRelV7
  StageMixRelV9
open RelFlat
open RelPrefix58
open RelPins
open RelCocyclePin CocyclePinS
open DiscreteLoss PatchCharts DiscreteBuilder21 GridAtStage MixRel21
open Thm18.CanonData

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)} {𝔐 : SurfaceModel g κ A}
open MixRel22
open Rel23 (relObjS_Qd_pos)

/-- **The patches of a relative stage** (the fields `M … hunc` of `StageRelIn24`, classes and quotes
there): geometry of the box patches and the inputs of Lemma 8.5; `εunc` is the share of the hits
outside them -/
structure RelPatch (I : StratumInputs 𝔐 μ)
    {Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)} {p : ℕ} (P : PlaqueAtlas I.G Wf p)
    (ν : Measure (unitAreaLocus A)) [IsFiniteMeasure ν] (hνM : ν (μ.support)ᶜ = 0)
    (hνC : ∀ᵐ x ∂ν, ∀ q : I.G.Mt, I.G.pr q = x → I.G.comp q ∈ I.G.completeC)
    (lab : unitAreaLocus A → Measure (unitAreaLocus A))
    (S : Set (Measure (unitAreaLocus A))) [Fact (ν (lab ⁻¹' S) ≠ 0)] (s : ℕ)
    (hna : Sat7Rel.SecNoAtom P (stageMeas ν lab S)) (εunc : ℝ≥0∞) where
  /-- the common bound of the depths (D) -/
  Bst : ℝ
  /-- (C) the first visit and **the retained source domain** (tex 3245: "the retained source domain
  on this branch"; tex 3211–3212: "impose the compact, margin and operator bounds") -/
  Rc : Sat7Rel.RelRet P (stageMeas ν lab S)
  /-- (C) the cells of the plaque data (tex 3597-3606) -/
  𝒞 : Type
  [c𝒞 : Countable 𝒞]
  [m𝒞 : MeasurableSpace 𝒞]
  [s𝒞 : MeasurableSingletonClass 𝒞]
  cell : ℕ → ℕ → ℤ → (ℕ × P.𝒜) × (Fin p → ℝ) → 𝒞
  hcell : ∀ N j m, Measurable (cell N j m)
  /-- (D/G) the patches and their messages (tex 2952-2956, 3680-3690) -/
  M : PatchMsg (Pt := ℕ × P.𝒜) (W0 A) Bst (stageCR P ν hνM hνC lab S (Rc.R hna Bst)).Hs
    (msgS (stageCR P ν hνM hνC lab S (Rc.R hna Bst))
      cell) lab p ((ℕ × P.𝒜) × (Fin p → ℝ))
  [sb𝒜p : StandardBorelSpace M.𝒜p]
  /-- (D/G) the transport back to the source -/
  θp : Fin M.Kp → ℕ → M.𝒜p × (Fin p → ℝ) → unitAreaLocus A
  hθpm : ∀ i j, Measurable (θp i j)
  hθp : ∀ i j, ∀ ω ∈ M.ιp i j ⁻¹' M.Hcp i j, θp i j (M.ιp i j ω) = ω
  /-- The inputs of Lemma 8.5 on each patch -/
  PB : ∀ i : Fin M.Kp, DiscreteBuilder22.PatchBranch (stageMeas ν lab S) (W0 A) Bst (M.ιp i)
    (M.Hcp i) (θp i) (M.κp i) (M.Φp i) (stageCR P ν hνM hνC lab S (Rc.R hna Bst)).ι
    (fun j => (stageCR P ν hνM hνC lab S (Rc.R hna
      Bst)).ι j ⁻¹' (stageCR P ν hνM hνC lab S (Rc.R
        hna Bst)).Rt)
    (fun j ω => (stageCR P ν hνM hνC lab S (Rc.R hna
      Bst)).qn j
      ((stageCR P ν hνM hνC lab S (Rc.R hna Bst)).θ
        j ((stageCR P ν hνM hνC lab S (Rc.R hna
          Bst)).ι
          j ω)))
    (stageCR P ν hνM hνC lab S (Rc.R hna Bst)).Cq
      (stageCR P ν hνM hνC lab S (Rc.R hna Bst)).j₀
  /-- (D/G) the section cube of each patch (tex 2939) -/
  cubeP : Fin M.Kp → ℕ → unitAreaLocus A → Fin (s + (I.G.V.N - 2) / 2 + 1) → ℝ
  hcubeP : ∀ i j, Measurable (cubeP i j)
  /-- (G) given the label the section coordinate is uniform (tex 2937-2945) -/
  hflatU : ∀ (i : Fin M.Kp) j, GeomAtlas.FlatLaw
    ((stageMeas ν lab S).restrict (patchHs (M.ιp i) (M.Hcp i) j))
    (fun ω => (M.ιp i j ω).1) (cubeP i j)
  /-- (G) the label read in a patch is the global one (tex 2894) -/
  hglS : ∀ (i : Fin M.Kp) j ω, ω ∈ patchHs (M.ιp i) (M.Hcp i) j →
    (PB i).gl (M.ιp i j ω).1 = ((stageCR P ν hνM hνC lab S (Rc.R hna Bst)).ι j ω).1
  /-- (G) the share of the hits outside all patches (tex 2954) -/
  hunc : ∀ᶠ N : ℕ in atTop, ∑ j ∈ Finset.Icc 1 N,
    stageMeas ν lab S (⋃ i, patchHs (M.ιp i) (M.Hcp i) j)ᶜ ≤ N * εunc
  /-- (C) **the loss of the retained source domain is small after the number of patches is fixed**
  (tex 4056–4057, Convention 8.1).  The domain is discarded once in the budget; in the forecast of
  a patch the partner carries the mark whether its source is retained (`PhiR`, `BadR`), so that
  this loss costs nothing there -/
  hRcl : 4 * Rc.εG ≤ εunc
  /-- (G) the constants of Lemma 8.5 are finite -/
  hCdom : ∀ i, (PB i).Cdom ≠ ⊤

attribute [instance] RelPatch.c𝒞 RelPatch.m𝒞 RelPatch.s𝒞 RelPatch.sb𝒜p

/-- the hit experiment of the patch `i` at the visit `j` (tex 2911–2917): the source on the hits of
the
patch, the partner's label drawn from the patch kernel at the revealed data -/
noncomputable abbrev RelPatch.Ex {I : StratumInputs 𝔐 μ}
    {Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)} {p : ℕ} {P : PlaqueAtlas I.G Wf p}
    {ν : Measure (unitAreaLocus A)} [IsFiniteMeasure ν] {hνM : ν (μ.support)ᶜ = 0}
    {hνC : ∀ᵐ x ∂ν, ∀ q : I.G.Mt, I.G.pr q = x → I.G.comp q ∈ I.G.completeC}
    {lab : unitAreaLocus A → Measure (unitAreaLocus A)}
    {S : Set (Measure (unitAreaLocus A))} [Fact (ν (lab ⁻¹' S) ≠ 0)] {s : ℕ}
    {hna : Sat7Rel.SecNoAtom P (stageMeas ν lab S)} {εunc : ℝ≥0∞}
    (Pt : RelPatch I P ν hνM hνC lab S s hna εunc) (i : Fin Pt.M.Kp) (N j : ℕ) :
    Measure (unitAreaLocus A × (stageCR P ν hνM hνC lab S (Pt.Rc.R hna Pt.Bst)).𝒜) :=
  ((stageMeas ν lab S).restrict (patchHs (Pt.M.ιp i) (Pt.M.Hcp i) j)) ⊗ₘ
    (Pt.M.κp i N j).comap (Pt.M.v i N j) (Pt.M.measurable_v (fun _ => measurable_const) i N j)

/-- **The ties of the patches to the objects of the paper**, which `RelPatch` does not contain;
`PS` the frame of `Ê_n`:
* `Hc, Kc, Mt, hMt, hcorr` (C): the terminal correction of the splitting `S^{[j]}` ("a terminal
  right
  inverse `σ_*` of norm at most `M`", tex 1995; "the fixed terminal cutoff", tex 4746–4747), one for
  all visits and patches (`0` is allowed);
* `Λb, hΛm` (D): the ergodic label of the terminal points of a plaque label ("the plaque label
  consists of … its label `η`", tex 2518–2520, 2886), `hΛO`: on the outer sections of a patch it is
  the label of the source; `hκΛ`: the partner drawn at a hit has the same label ("`ψ_m(a)` the tuple
  consisting of `η`, …"; "Conditional support on the exact fiber", tex 2898–2908);
* `xp, wp` (D): base point and frame of the section of a patch label, with `hframe` "`x = x_*(a) +
  L 𝖴(a) z`" (tex 2937–2942): the cube coordinate of a hit is its coordinate in this frame;
* `C₀, hbd` (G): the bounds of the rows and of the frame at almost every pair with retained source
  (`Sat14Rel.RowBd`);
* `rp, hrp, hbox` (G): the radius of the boxes; almost every pair (hit, drawn label) lies in one
  conical period box (`Sat11Rel.PatchBox`; "Fix the earlier and terminal marked charts throughout",
  tex 3222; "Choose compact transverse bounds", tex 4784);
* `hΦeq` (D): on the retained source domain the corrected partner `Φp` of the experiment is the
  projection of `x` to `D'` along `C_j ⊕ Q`, divided by the pairing with `y'`, wherever that is
  defined (`Sat11Rel.MatchEq`; tex 4786–4788) -/
structure PatchTies {I : StratumInputs 𝔐 μ}
    {Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)} {p : ℕ} {P : PlaqueAtlas I.G Wf p}
    {ν : Measure (unitAreaLocus A)} [IsFiniteMeasure ν] {hνM : ν (μ.support)ᶜ = 0}
    {hνC : ∀ᵐ x ∂ν, ∀ q : I.G.Mt, I.G.pr q = x → I.G.comp q ∈ I.G.completeC}
    {lab : unitAreaLocus A → Measure (unitAreaLocus A)}
    {S : Set (Measure (unitAreaLocus A))} [Fact (ν (lab ⁻¹' S) ≠ 0)] {s : ℕ}
    {hna : Sat7Rel.SecNoAtom P (stageMeas ν lab S)} {εunc : ℝ≥0∞}
    (Pt : RelPatch I P ν hνM hνC lab S s hna εunc) {nP : ℕ}
    (PS : unitAreaLocus A → Matrix (Fin (I.G.V.N - 2)) (Fin nP) ℝ) where
  Hc : unitAreaLocus A → Matrix (Fin nP) (Fin nP) ℝ
  Kc : unitAreaLocus A → Matrix (Fin I.G.V.r) (Fin nP) ℝ
  Mt : ℝ
  hMt : 0 ≤ Mt
  hcorr : ∀ Y b, eucl (PS Y *ᵥ (Hc Y *ᵥ b)) ≤ Mt * RelPrefix58.qY I.G PS 0 Y b ∧
    eucl (Kc Y *ᵥ b) ≤ Mt * RelPrefix58.qY I.G PS 0 Y b
  Λb : ℕ × P.𝒜 → ProbabilityMeasure (unitAreaLocus A)
  hΛm : Measurable Λb
  hΛO : ∀ i j, ∀ᵐ ω ∂(stageMeas ν lab S), Pt.M.ιp i j ω ∈ (Pt.PB i).Outer j →
    Λb ((Pt.PB i).gl (Pt.M.ιp i j ω).1) = Sat10Rel.labPM lab ω
  hκΛ : ∀ i N j, ∀ᵐ q ∂(Pt.Ex i N j), Λb q.2 = Λb ((Pt.PB i).gl (Pt.M.v i N j q.1).2)
  xp : Fin Pt.M.Kp → Pt.M.𝒜p → Fin I.G.V.dV → ℝ
  wp : Fin Pt.M.Kp → Pt.M.𝒜p → Fin (s + (I.G.V.N - 2) / 2 + 1) → Fin I.G.V.dV → ℝ
  hframe : ∀ i j, ∀ᵐ ω ∂((stageMeas ν lab S).restrict (patchHs (Pt.M.ιp i) (Pt.M.Hcp i) j)),
    (I.G.dev (Sat11Rel.ptOf P (PlaqueAtlasT.earlyPt P j ω))).1 =
      xp i (Pt.M.ιp i j ω).1 + ∑ k, Pt.cubeP i j ω k • wp i (Pt.M.ιp i j ω).1 k
  C₀ : ℝ
  hbd : ∀ i N j, Pt.Rc.j₀ ≤ j → ∀ᵐ q ∂(Pt.Ex i N j), PlaqueAtlasT.earlyPt P j q.1 ∈ Pt.Rc.Rg →
    ∀ (K : DiscreteConstants) (hd : K.d = I.G.V.dV),
      Sat14Rel.RowBd I.G P hd C₀ (PlaqueAtlasT.earlyPt P j q.1).1 q.2
        (Sat10Rel.cst I.G hd (xp i (Pt.M.v i N j q.1).2))
        (fun k => Sat10Rel.cst I.G hd (wp i (Pt.M.v i N j q.1).2 k))
        (Sat10Rel.cst I.G hd (I.G.dev (Sat11Rel.ptOf P (PlaqueAtlasT.earlyPt P j q.1))).1)
  hch : ∀ i N j, Pt.Rc.j₀ ≤ j → ∀ᵐ q ∂(Pt.Ex i N j), PlaqueAtlasT.earlyPt P j q.1 ∈ Pt.Rc.Rg →
    ∀ (K : DiscreteConstants) (hd : K.d = I.G.V.dV),
      Sat14Rel.ChartBd I.G P hd C₀ (PlaqueAtlasT.earlyPt P j q.1).1
        (Sat11Rel.ptOf P (PlaqueAtlasT.earlyPt P j q.1))
  rp : Fin Pt.M.Kp → ℝ
  hrp : ∀ i, 0 < rp i
  hbox : ∀ i N j, Pt.Rc.j₀ ≤ j → ∀ᵐ q ∂(Pt.Ex i N j),
    Sat11Rel.PatchBox P (rp i) (Sat11Rel.ptOf P (PlaqueAtlasT.earlyPt P j q.1)) q.2
  hΦeq : ∀ i N j, Pt.Rc.j₀ ≤ j → ∀ᵐ q ∂(Pt.Ex i N j), PlaqueAtlasT.earlyPt P j q.1 ∈ Pt.Rc.Rg →
    Sat11Rel.MatchEq P s PS Hc Kc j (PlaqueAtlasT.earlyPt P j q.1) q.2 (Pt.M.Φp i N j q)

/-- **The sources to which the source restrictions of the rows are confined** (C): earlier point in
the retained source domain, terminal point over the compact graph -/
def RelPatch.srcSet {I : StratumInputs 𝔐 μ}
    {Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)} {p : ℕ} {P : PlaqueAtlas I.G Wf p}
    {ν : Measure (unitAreaLocus A)} [IsFiniteMeasure ν] {hνM : ν (μ.support)ᶜ = 0}
    {hνC : ∀ᵐ x ∂ν, ∀ q : I.G.Mt, I.G.pr q = x → I.G.comp q ∈ I.G.completeC}
    {lab : unitAreaLocus A → Measure (unitAreaLocus A)}
    {S : Set (Measure (unitAreaLocus A))} [Fact (ν (lab ⁻¹' S) ≠ 0)] {s : ℕ}
    {hna : Sat7Rel.SecNoAtom P (stageMeas ν lab S)} {εunc : ℝ≥0∞}
    (Pt : RelPatch I P ν hνM hνC lab S s hna εunc) {Fm : I.RelModelIn} {εg : ℝ≥0∞}
    (Gr : Sat10Rel.StageGraph Fm ν lab S εg) (j : ℕ) : Set (unitAreaLocus A) :=
  {ω | PlaqueAtlasT.earlyPt P j ω ∈ Pt.Rc.Rg ∧ Sat10Rel.labPM lab ω ∈ Gr.C ∧
    (Sat10Rel.labPM lab ω, ω) ∈ Gr.Γg}

/-- (C) the share of the partners: `(bud - ε_b) / 6` divided by the sum of the constants of Lemma
8.5 of
the patches (plus one) -/
noncomputable def RelPatch.shareR {I : StratumInputs 𝔐 μ}
    {Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)} {p : ℕ} {P : PlaqueAtlas I.G Wf p}
    {ν : Measure (unitAreaLocus A)} [IsFiniteMeasure ν] {hνM : ν (μ.support)ᶜ = 0}
    {hνC : ∀ᵐ x ∂ν, ∀ q : I.G.Mt, I.G.pr q = x → I.G.comp q ∈ I.G.completeC}
    {lab : unitAreaLocus A → Measure (unitAreaLocus A)}
    {S : Set (Measure (unitAreaLocus A))} [Fact (ν (lab ⁻¹' S) ≠ 0)] {s : ℕ}
    {hna : Sat7Rel.SecNoAtom P (stageMeas ν lab S)} {εunc : ℝ≥0∞}
    (Pt : RelPatch I P ν hνM hνC lab S s hna εunc) (bud : ℝ) (εb : ℝ≥0∞) : ℝ≥0∞ :=
  (ENNReal.ofReal bud - εb) / 6 / (∑ i, (Pt.PB i).Cdom + 1)

/-- (C) the share of the forecasts of all patches together: `(bud - ε_b) / 6`. -/
noncomputable def RelPatch.shareF {I : StratumInputs 𝔐 μ}
    {Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)} {p : ℕ} {P : PlaqueAtlas I.G Wf p}
    {ν : Measure (unitAreaLocus A)} [IsFiniteMeasure ν] {hνM : ν (μ.support)ᶜ = 0}
    {hνC : ∀ᵐ x ∂ν, ∀ q : I.G.Mt, I.G.pr q = x → I.G.comp q ∈ I.G.completeC}
    {lab : unitAreaLocus A → Measure (unitAreaLocus A)}
    {S : Set (Measure (unitAreaLocus A))} [Fact (ν (lab ⁻¹' S) ≠ 0)] {s : ℕ}
    {hna : Sat7Rel.SecNoAtom P (stageMeas ν lab S)} {εunc : ℝ≥0∞}
    (_Pt : RelPatch I P ν hνM hνC lab S s hna εunc) (bud : ℝ) (εb : ℝ≥0∞) : ℝ≥0∞ :=
  (ENNReal.ofReal bud - εb) / 6

/-- **the partners that are discarded** (tex 4788–4789, 4826–4827): those outside the compact
restriction `Kr₂`, off the complete plaques, or whose terminal point is not over the compact graph
(`Sat10Rel.badSet`), and the further ones `Bx` -/
def partBad {I : StratumInputs 𝔐 μ} {Fm : I.RelModelIn}
    {Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)} {p : ℕ} (P : PlaqueAtlas I.G Wf p)
    {ν : Measure (unitAreaLocus A)} {lab : unitAreaLocus A → Measure (unitAreaLocus A)}
    {S : Set (Measure (unitAreaLocus A))} {εg : ℝ≥0∞} (Gr : Sat10Rel.StageGraph Fm ν lab S εg)
    (Kr₂ Bx : Set ((ℕ × P.𝒜) × (Fin p → ℝ))) : Set ((ℕ × P.𝒜) × (Fin p → ℝ)) :=
  Sat10Rel.badSet P Kr₂
    {ω | Sat10Rel.labPM lab ω ∈ Gr.C ∧ (Sat10Rel.labPM lab ω, ω) ∈ Gr.Γg} ∪ Bx

theorem measurableSet_partBad {I : StratumInputs 𝔐 μ} {Fm : I.RelModelIn}
    {Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)} {p : ℕ} {P : PlaqueAtlas I.G Wf p}
    {ν : Measure (unitAreaLocus A)} {lab : unitAreaLocus A → Measure (unitAreaLocus A)}
    (hL : LabelData ν lab)
    {S : Set (Measure (unitAreaLocus A))} {εg : ℝ≥0∞} (Gr : Sat10Rel.StageGraph Fm ν lab S εg)
    {Kr₂ Bx : Set ((ℕ × P.𝒜) × (Fin p → ℝ))} (hKr₂ : MeasurableSet Kr₂)
    (hBx : MeasurableSet Bx) : MeasurableSet (partBad P Gr Kr₂ Bx) :=
  (Sat10Rel.measurableSet_badSet P hKr₂ (Gr.measurableSet hL.meas)).union hBx

/-- a countable family of measurable maps, evaluated along a measurable index -/
theorem measurable_diag {Y Z : Type*} [MeasurableSpace Y] [MeasurableSpace Z] {F : ℕ → Y → Z}
    (hF : ∀ n, Measurable (F n)) {τ : Y → ℕ} (hτ : Measurable τ) :
    Measurable fun y => F (τ y) y := by
  have h1 : Measurable (Function.uncurry F) := measurable_from_prod_countable_right hF
  exact h1.comp (hτ.prodMk measurable_id)

/-- the terminal point of a timed plaque datum at its own time is measurable in the datum -/
theorem measurable_toZero_self {G : Cover (g := g) (κ := κ) μ}
    {Wf : G.Cmp → Submodule ℝ (Fin (G.V.dV - 1) → ℝ)} {p : ℕ} (P : PlaqueAtlas G Wf p) :
    Measurable fun y : (ℕ × P.𝒜) × (Fin p → ℝ) => PlaqueAtlasT.toZero P y.1.1 y := by
  exact measurable_diag (F := PlaqueAtlasT.toZero P) (fun n => PlaqueAtlasT.measurable_toZero P n)
    (measurable_fst.comp measurable_fst)

set_option maxHeartbeats 800000 in
/-- **What holds at almost every hit of a patch** (tex 4785–4812): the plaque label of the patch is
the
global one, the first row of the marked source, and **the terminal point of the corrected partner
has
the label of the source**: its label is that of the drawn plaque by Lemma 8.5
(`Sat11Rel.ae_partner_pair`), and the drawn plaque has the label of the source -/
theorem PatchTies.events {I : StratumInputs 𝔐 μ}
    {Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)} {p : ℕ} {P : PlaqueAtlas I.G Wf p}
    {ν : Measure (unitAreaLocus A)} [IsFiniteMeasure ν] {hνM : ν (μ.support)ᶜ = 0}
    {hνC : ∀ᵐ x ∂ν, ∀ q : I.G.Mt, I.G.pr q = x → I.G.comp q ∈ I.G.completeC}
    {lab : unitAreaLocus A → Measure (unitAreaLocus A)}
    {S : Set (Measure (unitAreaLocus A))} [Fact (ν (lab ⁻¹' S) ≠ 0)] {s : ℕ}
    {hna : Sat7Rel.SecNoAtom P (stageMeas ν lab S)} {εunc : ℝ≥0∞}
    (Pt : RelPatch I P ν hνM hνC lab S s hna εunc) {nP : ℕ}
    {PS : unitAreaLocus A → Matrix (Fin (I.G.V.N - 2)) (Fin nP) ℝ} (Ti : PatchTies Pt PS)
    (hlab : Measurable lab) {Fm : I.RelModelIn} {εg : ℝ≥0∞}
    (Gr : Sat10Rel.StageGraph Fm ν lab S εg) (Kr₂ Bx : Set ((ℕ × P.𝒜) × (Fin p → ℝ)))
    (i : Fin Pt.M.Kp) (N j : ℕ) (hj : Pt.Rc.j₀ ≤ j) :
    ∀ᵐ q ∂(Pt.Ex i N j),
      (PlaqueAtlasT.earlyPt P j q.1 ∈ PlaqueAtlasT.hitReg P j ∧
        (PlaqueAtlasT.earlyPt P j q.1).1 = (Pt.PB i).gl (Pt.M.v i N j q.1).2) ∧
      (I.G.dev (Sat11Rel.ptOf P (PlaqueAtlasT.earlyPt P j q.1))).1 =
        Ti.xp i (Pt.M.v i N j q.1).2 + ∑ k, Pt.cubeP i j q.1 k • Ti.wp i (Pt.M.v i N j q.1).2 k ∧
      (q.1 ∈ Pt.srcSet Gr j → (Ti.Λb ((Pt.PB i).gl (Pt.M.v i N j q.1).2), q.1) ∈ Gr.Γg) ∧
      (q.1 ∈ Pt.srcSet Gr j → Pt.M.Φp i N j q ∉ partBad P Gr Kr₂ Bx →
        (Ti.Λb ((Pt.PB i).gl (Pt.M.v i N j q.1).2),
            PlaqueAtlasT.toZero P (Pt.M.Φp i N j q).1.1 (Pt.M.Φp i N j q)) ∈ Gr.Γg ∧
          P.cmp (Pt.M.Φp i N j q).1.2 ∈ I.G.completeC) := by
  have := Labels.polishSpace_unitAreaLocus (g := g) (κ := κ) (A := A)
  set D := stageCR P ν hνM hνC lab S (Pt.Rc.R hna Pt.Bst) with hD
  have hhit : ∀ᵐ ω ∂((stageMeas ν lab S).restrict (patchHs (Pt.M.ιp i) (Pt.M.Hcp i) j)),
      ω ∈ patchHs (Pt.M.ιp i) (Pt.M.Hcp i) j := ae_restrict_mem (Pt.M.measurableSet_A j i)
  have hreg : ∀ᵐ ω ∂(stageMeas ν lab S),
      PlaqueAtlasT.earlyPt P j ω ∈ PlaqueAtlasT.hitReg P j := by
    have h0 := PlaqueAtlasT.earlyPt_mem_ae P (stageMeas ν lab S) (stageMeas_ac ν hνM)
      (ae_stageMeas_of_ae ν hνC) j
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0] with ω hω
    exact not_not.1 hω
  -- facts about the source
  have hs : ∀ᵐ ω ∂((stageMeas ν lab S).restrict (patchHs (Pt.M.ιp i) (Pt.M.Hcp i) j)),
      (PlaqueAtlasT.earlyPt P j ω ∈ PlaqueAtlasT.hitReg P j ∧
        (PlaqueAtlasT.earlyPt P j ω).1 = (Pt.PB i).gl (Pt.M.ιp i j ω).1) ∧
      (I.G.dev (Sat11Rel.ptOf P (PlaqueAtlasT.earlyPt P j ω))).1 =
        Ti.xp i (Pt.M.ιp i j ω).1 + ∑ k, Pt.cubeP i j ω k • Ti.wp i (Pt.M.ιp i j ω).1 k ∧
      (ω ∈ Pt.srcSet Gr j → (Ti.Λb ((Pt.PB i).gl (Pt.M.ιp i j ω).1), ω) ∈ Gr.Γg) := by
    filter_upwards [hhit, ae_restrict_of_ae hreg, Ti.hframe i j, ae_restrict_of_ae (Ti.hΛO i j)]
      with ω h1 h2 h3 h4
    refine ⟨⟨h2, (Pt.hglS i j ω h1).symm⟩, h3, fun h5 => ?_⟩
    rw [h4 ((Pt.PB i).hHO j h1)]
    exact h5.2.2
  have hs' := Sat10Rel.ae_compProd_fst ((Pt.M.κp i N j).comap (Pt.M.v i N j)
    (Pt.M.measurable_v (fun _ => measurable_const) i N j)) hs
  -- the label of the partner, from Lemma 8.5
  have hT : MeasurableSet {z : ((ℕ × P.𝒜) × (Fin p → ℝ)) × D.𝒜 |
      Sat10Rel.labPM lab (PlaqueAtlasT.toZero P z.1.1.1 z.1) = Ti.Λb z.2} := by
    refine Sat11Rel.measurableSet_eq_laws ((Sat10Rel.measurable_labPM hlab).comp ?_)
      (Ti.hΛm.comp measurable_snd)
    exact (measurable_toZero_self P).comp measurable_fst
  have hp := Sat11Rel.ae_partner_pair (Pt.PB i) (Pt.M.hιp i) (Pt.M.hHcp i) (Pt.hθpm i) (Pt.hθp i)
    (fun _ => measurable_const) (fun j => D.hι j D.measurableSet_Rt)
    (fun j ω hω => ((D.mem_Rt_iff (D.htmι j ω)).1 hω).1) D.hι (Pt.M.hΦp i) (N := N) hj
    (Pt.M.measurable_v (fun _ => measurable_const) i N j) hT (by
      filter_upwards [hreg, Ti.hΛO i j] with ω h1 h2 h3
      change Sat10Rel.labPM lab (PlaqueAtlasT.toZero P j (PlaqueAtlasT.earlyPt P j ω)) = _
      rw [PlaqueAtlasT.toZero_earlyPt P j ω h1]
      exact (h2 h3).symm)
  filter_upwards [hs', hp, Ti.hκΛ i N j] with q ⟨h1, h2, h3⟩ h4 h5
  refine ⟨h1, h2, h3, fun h6 h7 => ?_⟩
  have h8 : q.1 ∈ D.ι j ⁻¹' D.Rt := (D.mem_Rt_iff (D.htmι j q.1)).2 ⟨le_rfl, h6.1⟩
  have h9 := h4 h8
  change Sat10Rel.labPM lab (PlaqueAtlasT.toZero P (Pt.M.Φp i N j q).1.1 (Pt.M.Φp i N j q)) =
    Ti.Λb q.2 at h9
  have h10 : Pt.M.Φp i N j q ∉ Sat10Rel.badSet P Kr₂
      {ω | Sat10Rel.labPM lab ω ∈ Gr.C ∧ (Sat10Rel.labPM lab ω, ω) ∈ Gr.Γg} := fun h =>
    h7 (Or.inl h)
  obtain ⟨-, h11, -, h12⟩ := not_not.1 h10
  refine ⟨?_, h11.2⟩
  rw [h9, h5] at h12
  exact h12

/-- **The drawn partners lie in the cell of their source** (tex 2898–2908, 4783–4788), for the
kernel of the message of every retained hit: they are on complete components and their planes are
graphs over the plane of the source; the corrected partner lies on the drawn plaque.  A premise of
`RelRest.toStage`, **proved** for the patches of the clause -/
def RelPatch.PartOk {I : StratumInputs 𝔐 μ}
    {Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)} {p : ℕ} {P : PlaqueAtlas I.G Wf p}
    {ν : Measure (unitAreaLocus A)} [IsFiniteMeasure ν] {hνM : ν (μ.support)ᶜ = 0}
    {hνC : ∀ᵐ x ∂ν, ∀ q : I.G.Mt, I.G.pr q = x → I.G.comp q ∈ I.G.completeC}
    {lab : unitAreaLocus A → Measure (unitAreaLocus A)}
    {S : Set (Measure (unitAreaLocus A))} [Fact (ν (lab ⁻¹' S) ≠ 0)] {s : ℕ}
    {hna : Sat7Rel.SecNoAtom P (stageMeas ν lab S)} {εunc : ℝ≥0∞}
    (Pt : RelPatch I P ν hνM hνC lab S s hna εunc) : Prop :=
  (∀ i N j q, (Pt.M.Φp i N j q).1 = q.2) ∧
    ∀ N ζ j c, Pt.Rc.j₀ ≤ j → ∀ᵐ a ∂(Pt.M.κm N ζ j c), ∀ ω, lab ω = lab ζ →
      PlaqueAtlasT.earlyPt P j ω ∈ PlaqueAtlasT.hitReg P j →
      PlaqueAtlasT.earlyPt P j ω ∈ Pt.Rc.Rg → (∃ i, ω ∈ Pt.M.A j i) →
      msgS (stageCR P ν hνM hνC lab S (Pt.Rc.R hna Pt.Bst)) Pt.cell N j ω = c →
      P.cmp a.2 ∈ I.G.completeC ∧ IsUnit ((labFrame I.G P (PlaqueAtlasT.earlyPt P j ω).1).transpose
          *
        labFrame I.G P a).det

/-- **The pairs of the experiments of the patches are matched rows** (tex 4497, 4783–4785,
4872–4874, 4911–4917; `Sat14Rel.RowReal`): the plane of the label of the source is
`span(x, y, Ê_n, S)` at the earlier point, a regular point of Lemma 5.7, the form has rank two on
it, and the drawn partner lies in the cell of the source; the cube coordinate of a patch is the
coordinate that its reading gives.  A premise of `RelRest.toStage`, **proved** for the patches of
the clause (`PatchIn.realOk`)-/
def RelPatch.RealOk {I : StratumInputs 𝔐 μ}
    {Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)} {p : ℕ} {P : PlaqueAtlas I.G Wf p}
    {ν : Measure (unitAreaLocus A)} [IsFiniteMeasure ν] {hνM : ν (μ.support)ᶜ = 0}
    {hνC : ∀ᵐ x ∂ν, ∀ q : I.G.Mt, I.G.pr q = x → I.G.comp q ∈ I.G.completeC}
    {lab : unitAreaLocus A → Measure (unitAreaLocus A)}
    {S : Set (Measure (unitAreaLocus A))} [Fact (ν (lab ⁻¹' S) ≠ 0)] {s : ℕ}
    {hna : Sat7Rel.SecNoAtom P (stageMeas ν lab S)} {εunc : ℝ≥0∞}
    (Pt : RelPatch I P ν hνM hνC lab S s hna εunc) {nP : ℕ}
    (PS : unitAreaLocus A → Matrix (Fin (I.G.V.N - 2)) (Fin nP) ℝ) (Rr : Set (unitAreaLocus A))
    (cW : ℝ) : Prop :=
  (∃ u : (Fin (s + (I.G.V.N - 2) / 2 + 1) → ℝ) → (Fin p → ℝ), Measurable u ∧
    ∀ i j ω, u (Pt.cubeP i j ω) = (Pt.M.ιp i j ω).2) ∧
  ∀ i N j, Pt.Rc.j₀ ≤ j → ∀ᵐ q ∂(Pt.Ex i N j), PlaqueAtlasT.earlyPt P j q.1 ∈ Pt.Rc.Rg →
    Pt.cubeP i j q.1 ∈ Icc (0 : Fin (s + (I.G.V.N - 2) / 2 + 1) → ℝ) 1 ∧
    ∀ (K : DiscreteConstants) (hd : K.d = I.G.V.dV), p + 1 = K.m + 2 → Sat14Rel.RowReal PS Rr s P
        hd (Sat14Rel.radF I.G P hd) cW j
      (PlaqueAtlasT.earlyPt P j q.1).1 q.2 (I.G.sec (SL2.aSL (-(j : ℝ)) • q.1))
      (Sat10Rel.cst I.G hd (I.G.dev (I.G.sec (SL2.aSL (-(j : ℝ)) • q.1))).1)

/-- **What the displacement of a retained row needs** (tex 1936-1940, 4497, 4745-4749, 4783-4788,
4799-4801): the terminal correction is Borel; at almost every pair of the experiment with a
retained source the stabilizer of the label lies in the plane of the plaque, the flag is
transported, the pairing with the partner's row is close to one, `V = D ⊕ C_j ⊕ Q` with one bound
`M`, and the first row is bounded.  A premise of `RelRest.toStage`, **proved** for the patches of
the clause -/
def RelPatch.DecOk {I : StratumInputs 𝔐 μ}
    {Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)} {p : ℕ} {P : PlaqueAtlas I.G Wf p}
    {ν : Measure (unitAreaLocus A)} [IsFiniteMeasure ν] {hνM : ν (μ.support)ᶜ = 0}
    {hνC : ∀ᵐ x ∂ν, ∀ q : I.G.Mt, I.G.pr q = x → I.G.comp q ∈ I.G.completeC}
    {lab : unitAreaLocus A → Measure (unitAreaLocus A)}
    {S : Set (Measure (unitAreaLocus A))} [Fact (ν (lab ⁻¹' S) ≠ 0)] {s : ℕ}
    {hna : Sat7Rel.SecNoAtom P (stageMeas ν lab S)} {εunc : ℝ≥0∞}
    (Pt : RelPatch I P ν hνM hνC lab S s hna εunc) {nP : ℕ}
    (PS : unitAreaLocus A → Matrix (Fin (I.G.V.N - 2)) (Fin nP) ℝ)
    (Hc : unitAreaLocus A → Matrix (Fin nP) (Fin nP) ℝ)
    (Kc : unitAreaLocus A → Matrix (Fin I.G.V.r) (Fin nP) ℝ) : Prop :=
  Measurable Hc ∧ Measurable Kc ∧ ∃ M Cx : ℝ, 0 ≤ M ∧ 0 ≤ Cx ∧
  ∀ i N j, Pt.Rc.j₀ ≤ j → ∀ᵐ q ∂(Pt.Ex i N j), PlaqueAtlasT.earlyPt P j q.1 ∈ Pt.Rc.Rg →
    I.relStab (Sat10Rel.labPM lab q.1 : Measure (unitAreaLocus A)) ≤
      LinearMap.range (coneV I.G P (PlaqueAtlasT.earlyPt P j q.1).1.2) ∧
    Sat9Rel.FlagAt I.G PS j (SL2.aSL (-(j : ℝ)) • q.1) ∧
    |I.G.V.Ωf (I.G.dev (I.G.sec (SL2.aSL (-(j : ℝ)) • q.1))).1 (labRow I.G P q.2) - 1| ≤ 1 / 2 ∧
    ∀ (K : DiscreteConstants) (hd : K.d = I.G.V.dV),
      Sat13Rel.Transv
        (StageGraphObjs.colSp (coneMatK I.G P hd (PlaqueAtlasT.earlyPt P j q.1).1))
        ((LinearMap.range (Sat11Rel.splitV I.G PS Hc Kc j
          (I.G.sec (SL2.aSL (-(j : ℝ)) • q.1)))).map (Sat10Rel.cst I.G hd).toLinearMap)
        (StageGraphObjs.relQ I.G P hd s (PlaqueAtlasT.earlyPt P j q.1).1) M ∧
      ‖Sat10Rel.cst I.G hd (I.G.dev (I.G.sec (SL2.aSL (-(j : ℝ)) • q.1))).1‖ ≤ Cx

/-- a source of positive retained density lies in the growth restriction and its plaque datum in the
retained set -/
lemma mem_of_uOf {Xb : Type} [MeasurableSpace Xb]
    {ρ : Measure Xb} [IsFiniteMeasure ρ]
    {W : ℕ → Xb → ℝ} {Bst : ℝ} (D : ChartsR ρ W Bst) {Kc : Set (D.𝒜 × D.Xs)}
    {Gs : Set Xb} {N j : ℕ} {ω : Xb} (h : 0 < D.uOf Kc Gs N j ω) : ω ∈ Gs ∧ D.ι j ω ∈ D.Rt := by
  by_contra hn
  unfold ChartsR.uOf at h
  rw [indicator_of_notMem (by
    rintro ⟨⟨⟨-, h1⟩, h2⟩, -⟩
    exact hn ⟨h2, h1⟩)] at h
  exact lt_irrefl _ h

/-- **the partners of the skeleton of the stage**: transversality, completeness and the bound of the
second row (the partner is not discarded, so its plaque datum lies in the compact restriction of the
partners) at every retained source -/
theorem RelPatch.partner {I : StratumInputs 𝔐 μ}
    {Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)} {p : ℕ} {P : PlaqueAtlas I.G Wf p}
    {ν : Measure (unitAreaLocus A)} [IsFiniteMeasure ν] {hνM : ν (μ.support)ᶜ = 0}
    {hνC : ∀ᵐ x ∂ν, ∀ q : I.G.Mt, I.G.pr q = x → I.G.comp q ∈ I.G.completeC}
    {lab : unitAreaLocus A → Measure (unitAreaLocus A)} {hL : LabelData ν lab}
    {S : Set (Measure (unitAreaLocus A))} {hSm : MeasurableSet S} [Fact (ν (lab ⁻¹' S) ≠ 0)] {s : ℕ}
    {hna : Sat7Rel.SecNoAtom P (stageMeas ν lab S)} {εunc : ℝ≥0∞}
    {Pt : RelPatch I P ν hνM hνC lab S s hna εunc} (hPt : Pt.PartOk)
    {hbin : ∀ N j (ζ : unitAreaLocus A),
      ∀ ω ∈ {w | lab w = lab ζ} ∩ (stageCR P ν hνM hνC lab S (Pt.Rc.R hna Pt.Bst)).Hs j,
        (fun (_ _ : ℕ) (_ : unitAreaLocus A) (_ : ℤ × Pt.𝒞) => ()) N j ζ
          (msgS (stageCR P ν hνM hνC lab S (Pt.Rc.R hna Pt.Bst)) Pt.cell N j ω) =
          (stageCR P ν hνM hνC lab S (Pt.Rc.R hna Pt.Bst)).ψ N j
            ((stageCR P ν hνM hνC lab S (Pt.Rc.R hna Pt.Bst)).mj N j ω)
            ((stageCR P ν hνM hνC lab S (Pt.Rc.R hna Pt.Bst)).ι j ω).1}
    {K : DiscreteConstants} {hd : K.d = I.G.V.dV} {E : Set (unitAreaLocus A)}
    {hE : MeasurableSet E}
    {O : RelTestObj (stageCR P ν hνM hνC lab S (Pt.Rc.R hna Pt.Bst)) K.d K.m} {h : ℕ}
    {hOK : ∀ j, MeasurableSet {w | O.OK h j w}}
    {KJ lam γ lamI εI C₁ : ℝ} {jl : ℕ}
    {hGbm : ∀ j, MeasurableSet (Gb7 I.G P hd KJ lam γ lamI εI C₁ h jl j)}
    {Kr : Set ((ℕ × P.𝒜) × (Fin p → ℝ))} {hKr : MeasurableSet Kr}
    {Gs : Set (unitAreaLocus A)} {hGs : MeasurableSet Gs}
    {Bad : Set ((ℕ × P.𝒜) × (Fin p → ℝ))} {hBad : MeasurableSet Bad}
    {OKp : Fin Pt.M.Kp → ℕ → (ℤ × Pt.M.𝒜p) × (ℕ × P.𝒜) → Prop}
    {hOKp : ∀ i j, MeasurableSet {l | OKp i j l}} (hjl : Pt.Rc.j₀ ≤ jl) (N : ℕ)
    (ζ : unitAreaLocus A) (j : ℕ) (msg : ℤ × Pt.𝒞) :
    ∀ᵐ a ∂((relSkel21 I P ν hνM hνC lab hL S hSm (Pt.Rc.R hna Pt.Bst) Pt.cell Pt.hcell
        (fun _ _ _ _ => ()) hbin hd hE O h hOK hGbm jl hKr hGs hBad Pt.M OKp hOKp).κ N ζ j msg),
      ∀ ω, (ω ∈ (relSkel21 I P ν hνM hνC lab hL S hSm (Pt.Rc.R hna Pt.Bst) Pt.cell Pt.hcell
          (fun _ _ _ _ => ()) hbin hd hE O h hOK hGbm jl hKr hGs hBad Pt.M OKp hOKp).Lab ζ ∩
        (relSkel21 I P ν hνM hνC lab hL S hSm (Pt.Rc.R hna Pt.Bst) Pt.cell Pt.hcell
          (fun _ _ _ _ => ()) hbin hd hE O h hOK hGbm jl hKr hGs hBad Pt.M OKp hOKp).Ret N j ∩
        (relSkel21 I P ν hνM hνC lab hL S hSm (Pt.Rc.R hna Pt.Bst) Pt.cell Pt.hcell
          (fun _ _ _ _ => ()) hbin hd hE O h hOK hGbm jl hKr hGs hBad Pt.M OKp hOKp).Ret N (j + h) ∧
        (relSkel21 I P ν hνM hνC lab hL S hSm (Pt.Rc.R hna Pt.Bst) Pt.cell Pt.hcell
          (fun _ _ _ _ => ()) hbin hd hE O h hOK hGbm jl hKr hGs hBad Pt.M OKp hOKp).msg N j ω =
            msg) →
        a ∈ (relSkel21 I P ν hνM hνC lab hL S hSm (Pt.Rc.R hna Pt.Bst) Pt.cell Pt.hcell
          (fun _ _ _ _ => ()) hbin hd hE O h hOK hGbm jl hKr hGs hBad Pt.M OKp hOKp).Suc N j ω →
        (P.cmp a.2 ∈ I.G.completeC ∧ IsUnit ((labFrame I.G P
          (PlaqueAtlasT.earlyPt P j ω).1).transpose * labFrame I.G P a).det) ∧
            ∃ y, y ∉ Bad ∧ y.1 = a := by
  by_cases hj : jl ≤ j
  · filter_upwards [hPt.2 N ζ j msg (hjl.trans hj)] with a ha ω h1 h2
    obtain ⟨i, hi⟩ := mem_iUnion.1 h2
    have h3 : (ω, a) ∈ Pt.M.sucI OKp Bad i N j := hi
    have h4 := (mem_of_uOf (N := N) _ h1.1.1.2.2).2
    exact ⟨ha ω h1.1.1.1 h1.1.1.2.1 h4.2 ⟨i, h3.1.1⟩ h1.2, _, h3.2, hPt.1 i N j (ω, a)⟩
  · refine Eventually.of_forall fun a ω h1 _ => absurd ?_ hj
    exact (Sat10Rel.relSkel21_ret I P ν hνM hνC lab hL S hSm _ _ Pt.hcell _ hbin hd hE O h hOK jl
        hGbm
      hKr hGs hBad Pt.M OKp hOKp h1.1.1.2).2.1

set_option maxHeartbeats 800000 in
-- the skeleton of the stage is a large term
/-- **The row frames of the stage** (tex 4911–4929), constructed: the frame of the radical
`Sat14Rel.radF`, the bound of the partners' rows, the closeness of the planes, the numbers -/
theorem RelPatch.rowFrames {I : StratumInputs 𝔐 μ}
    {Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)} {p : ℕ} {P : PlaqueAtlas I.G Wf p}
    {ν : Measure (unitAreaLocus A)} [IsFiniteMeasure ν] {hνM : ν (μ.support)ᶜ = 0}
    {hνC : ∀ᵐ x ∂ν, ∀ q : I.G.Mt, I.G.pr q = x → I.G.comp q ∈ I.G.completeC}
    {lab : unitAreaLocus A → Measure (unitAreaLocus A)} {hL : LabelData ν lab}
    {S : Set (Measure (unitAreaLocus A))} {hSm : MeasurableSet S} [Fact (ν (lab ⁻¹' S) ≠ 0)] {s : ℕ}
    {hna : Sat7Rel.SecNoAtom P (stageMeas ν lab S)} {εunc : ℝ≥0∞}
    {Pt : RelPatch I P ν hνM hνC lab S s hna εunc} (hPt : Pt.PartOk)
    {hbin : ∀ N j (ζ : unitAreaLocus A),
      ∀ ω ∈ {w | lab w = lab ζ} ∩ (stageCR P ν hνM hνC lab S (Pt.Rc.R hna Pt.Bst)).Hs j,
        (fun (_ _ : ℕ) (_ : unitAreaLocus A) (_ : ℤ × Pt.𝒞) => ()) N j ζ
          (msgS (stageCR P ν hνM hνC lab S (Pt.Rc.R hna Pt.Bst)) Pt.cell N j ω) =
          (stageCR P ν hνM hνC lab S (Pt.Rc.R hna Pt.Bst)).ψ N j
            ((stageCR P ν hνM hνC lab S (Pt.Rc.R hna Pt.Bst)).mj N j ω)
            ((stageCR P ν hνM hνC lab S (Pt.Rc.R hna Pt.Bst)).ι j ω).1}
    {K : DiscreteConstants} {hd : K.d = I.G.V.dV} {E : Set (unitAreaLocus A)}
    {hE : MeasurableSet E}
    {O : RelTestObj (stageCR P ν hνM hνC lab S (Pt.Rc.R hna Pt.Bst)) K.d K.m} {h : ℕ}
    {hOK : ∀ j, MeasurableSet {w | O.OK h j w}}
    {KJ lam γ lamI εI C₁ : ℝ} {jl : ℕ}
    {hGbm : ∀ j, MeasurableSet (Gb7 I.G P hd KJ lam γ lamI εI C₁ h jl j)}
    {Kr : Set ((ℕ × P.𝒜) × (Fin p → ℝ))} {hKr : MeasurableSet Kr}
    {Gs : Set (unitAreaLocus A)} {hGs : MeasurableSet Gs}
    {Bad : Set ((ℕ × P.𝒜) × (Fin p → ℝ))} {hBad : MeasurableSet Bad}
    {OKp : Fin Pt.M.Kp → ℕ → (ℤ × Pt.M.𝒜p) × (ℕ × P.𝒜) → Prop}
    {hOKp : ∀ i j, MeasurableSet {l | OKp i j l}}
    (hjl : Pt.Rc.j₀ ≤ jl) {Cx Cy Cy₂ Cm cW : ℝ} (hcW : 0 < cW) (_hCy : 0 ≤ Cy)
    (hCb : ∀ j ω, PlaqueAtlasT.earlyPt P j ω ∈ Kr →
        eucl (coneMatK I.G P hd (PlaqueAtlasT.earlyPt P j ω).1 *ᵥ srcCone I.G P j ω) ≤ Cx ∧
        eucl (rowCast I.G hd (labRow I.G P (PlaqueAtlasT.earlyPt P j ω).1)) ≤ Cy)
    (hB : ∀ y ∉ Bad, eucl (rowCast I.G hd (labRow I.G P y.1)) ≤ Cy₂)
    (hRad : ∀ ω ∈ Gs, Sat14Rel.RadOk I.G P hd ω) (hmd : K.m ≤ K.d)
    (hnum : Sat14Rel.RowNum K (max Cy Cy₂) h)
    (hlate : |1 + 4 * entrySum (omK I.G hd) * Cx * max Cy Cy₂| *
      (K.d * K.d * Sat13Rel.side cW jl) ≤
        Sat14Rel.clR K (max Cy Cy₂) * K.ρb * Real.exp (-(4 * h)))
    (hCm : entrySum (omK I.G hd) * Cx * max Cy Cy₂ ≤ Real.exp Cm)
    (hN : Sat11Com.GridNorm (relSkel21 I P ν hνM hνC lab hL S hSm (Pt.Rc.R hna Pt.Bst) Pt.cell
        Pt.hcell
        (fun _ _ _ _ => ()) hbin hd hE O h hOK hGbm jl hKr hGs hBad Pt.M OKp hOKp) K.C) (hR :
            Sat13Rel.RowOk (relSkel21 I P ν hνM hνC lab hL S hSm (Pt.Rc.R hna Pt.Bst) Pt.cell
            Pt.hcell
        (fun _ _ _ _ => ()) hbin hd hE O h hOK hGbm jl hKr hGs hBad Pt.M OKp hOKp) cW (EplS I.G P
            hd)) :
    Nonempty (Sat9Rel.RelRowFramesG (relSkel21 I P ν hνM hνC lab hL S hSm (Pt.Rc.R hna Pt.Bst)
        Pt.cell Pt.hcell
        (fun _ _ _ _ => ()) hbin hd hE O h hOK hGbm jl hKr hGs hBad Pt.M OKp hOKp) h (tauRel h)
            (fun a => rowCast I.G hd (labRow I.G P a))
      (fun _ j ω => Sat14Rel.radF I.G P hd
        ((stageCR P ν hνM hνC lab S (Pt.Rc.R hna Pt.Bst)).ι j ω).1)
      (retGood (relSkel21 I P ν hνM hνC lab hL S hSm (Pt.Rc.R hna Pt.Bst) Pt.cell Pt.hcell
        (fun _ _ _ _ => ()) hbin hd hE O h hOK hGbm jl hKr hGs hBad Pt.M OKp hOKp) h (fun _ j ω =>
            ω ∈ (stageCR P ν hνM hνC lab S (Pt.Rc.R hna Pt.Bst)).Hs j ∧
        ω ∈ Gb7 I.G P hd KJ lam γ lamI εI C₁ h jl j ∧ jl ≤ j)) Cm (omK I.G hd) (EplS I.G P hd)
      (fun _ j ω => coneMatK I.G P hd (PlaqueAtlasT.earlyPt P j ω).1 *ᵥ srcCone I.G P j ω)) := by
  obtain ⟨Q₀, hQ₀⟩ := Sat11Row.exists_orth_frame hmd
  have hr := fun N j ω => Sat10Rel.relSkel21_ret I P ν hνM hνC lab hL S hSm _ _ Pt.hcell
    (fun _ _ _ _ => ()) hbin hd hE O h hOK jl hGbm hKr hGs hBad Pt.M OKp hOKp (N := N) (j := j) (ω
        := ω)
  have hG : ∀ {N j ω}, ω ∈ (relSkel21 I P ν hνM hνC lab hL S hSm (Pt.Rc.R hna Pt.Bst) Pt.cell
      Pt.hcell
        (fun _ _ _ _ => ()) hbin hd hE O h hOK hGbm jl hKr hGs hBad Pt.M OKp hOKp).Ret N j → ω ∈ Gs
            ∧
      PlaqueAtlasT.earlyPt P j ω ∈ PlaqueAtlasT.hitReg P j := fun {N j ω} hω =>
    ⟨(mem_of_uOf (N := N) _ hω.2).1, hω.1⟩
  have hP := fun N ζ j msg => Pt.partner hPt (hL := hL) (hSm := hSm) (hbin := hbin) (hE := hE) (O
      := O)
    (hOK := hOK) (hGbm := hGbm) (hKr := hKr) (hGs := hGs) (hBad := hBad) (hOKp := hOKp) hjl N ζ j
        msg
  have F : Sat13Rel.RowGridL (relSkel21 I P ν hνM hνC lab hL S hSm (Pt.Rc.R hna Pt.Bst) Pt.cell
      Pt.hcell
        (fun _ _ _ _ => ()) hbin hd hE O h hOK hGbm jl hKr hGs hBad Pt.M OKp hOKp) h jl (tauRel h)
            cW (fun a => rowCast I.G hd (labRow I.G P a))
      (fun _ j ω => Sat14Rel.radF I.G P hd
        ((stageCR P ν hνM hνC lab S (Pt.Rc.R hna Pt.Bst)).ι j ω).1)
      (retGood (relSkel21 I P ν hνM hνC lab hL S hSm (Pt.Rc.R hna Pt.Bst) Pt.cell Pt.hcell
        (fun _ _ _ _ => ()) hbin hd hE O h hOK hGbm jl hKr hGs hBad Pt.M OKp hOKp) h (fun _ j ω =>
            ω ∈ (stageCR P ν hνM hνC lab S (Pt.Rc.R hna Pt.Bst)).Hs j ∧
        ω ∈ Gb7 I.G P hd KJ lam γ lamI εI C₁ h jl j ∧ jl ≤ j)) Cm (omK I.G hd) (EplS I.G P hd)
      (fun _ j ω => coneMatK I.G P hd (PlaqueAtlasT.earlyPt P j ω).1 *ᵥ srcCone I.G P j ω) Cx Cy :=
    { Q₀ := Q₀
      hQ₀ := hQ₀
      hRf := fun N j ω hg => (hRad ω (hG hg.2.1).1 j N (hG hg.2.1).2).1
      Crad := max Cy Cy₂
      hCr := le_max_left _ _
      hradA := fun N ζ j msg => (hP N ζ j msg).mono fun a ha ω h1 h2 => by
        obtain ⟨-, y, hy, rfl⟩ := ha ω h1 h2
        exact (hB y hy).trans (le_max_right _ _)
      hperp := fun N j ω hg => (hRad ω (hG hg.2.1).1 j N (hG hg.2.1).2).2.1
      hrank := fun N j ω hg => by
        rw [(hr N j ω hg.2.1).2.2]
        exact (hRad ω (hG hg.2.1).1 j N (hG hg.2.1).2).2.2
      cl := Sat14Rel.clR K (max Cy Cy₂)
      hlate := hlate
      hτ0 := (Real.exp_pos _).le
      hrowC := hnum.1
      hh1 := hnum.2.1
      hh2 := hnum.2.2
      hCm := hCm }
  exact ⟨(F.toRow hcW hN hR fun N j ω hg => ⟨hg.1.2.2, hg.2⟩).toG
    (fun N j ω hg => (congrArg eucl (hr N j ω hg.2.1).2.2).trans_le (hCb j ω (hr N j ω hg.2.1).1).2)
    fun N j ω hg => (hCb j ω (hr N j ω hg.2.1).1).1⟩

/-- **The rest of a relative stage after its restriction and its patches** (fields of
`StageRelIn24`, classes and quotes there), for the compact terminal graph `Gr` of the stage and
the compact restriction `Kr₂` of the partners: the constants (tex 4670–4870).

Classes: `hεγ, hcI, hcG, haG, hRG, hcpos, hBK, hCgap, hCrest, hC₀, hCm` (C): eleven inequalities
between the constants of the discrete count, no step; they are chosen after the compact
restrictions (tex 3624–3630, 3721–3771, 3927–3947, 4783–4785, 4921–4936).  the constants of Lemmas
11.5, 11.6 (tex 4804–4840), the rates (tex 4856), the shares and the rows of the patches (tex
4783–4957) are constructed (`Sat15Rel.exists_fcL1`, `Sat15Rel.exists_fc1`) and are not asked -/
structure RelRest (I : StratumInputs 𝔐 μ) (Fm : I.RelModelIn)
    {Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)} {p : ℕ} (P : PlaqueAtlas I.G Wf p)
    (ν : Measure (unitAreaLocus A)) [IsFiniteMeasure ν] (hνM : ν (μ.support)ᶜ = 0)
    (hνC : ∀ᵐ x ∂ν, ∀ q : I.G.Mt, I.G.pr q = x → I.G.comp q ∈ I.G.completeC)
    (lab : unitAreaLocus A → Measure (unitAreaLocus A)) (hL : LabelData ν lab)
    (S : Set (Measure (unitAreaLocus A))) (hS : MeasurableSet S) [Fact (ν (lab ⁻¹' S) ≠ 0)]
    (E : Set (unitAreaLocus A)) (K : DiscreteConstants) (Irt lamI lamJ γ bud : ℝ) (h s : ℕ)
    (εb : ℝ≥0∞) (εI Cret lamB Cm : ℝ) (RW : RelWalk I.G) (ΛR : ℝ) (HL : L114 RW ΛR)
    (BL : BaseLaw RW) (HA : RelTailsUp I.G.relCocycle (backwardClass BL.ρ) ΛR)
    (HU : ShearTailU I.G BL.ρ) {nP : ℕ}
    (PS : unitAreaLocus A → Matrix (Fin (I.G.V.N - 2)) (Fin nP) ℝ) (χ : ℝ)
    (HS : RelPrefixTail I.G PS BL.ρ χ)
    (hSK : S ⊆ {η | ¬ I.relStab η = I.G.V.K})
    (hSs : ∀ η ∈ S, Module.finrank ℝ (I.relStab η) = s)
    (hnP : nP = (I.G.V.N - 2) / 2) (hPSm : Measurable PS)
    (hPSi : ∀ x, Function.Injective (PS x).mulVec) (VP : Sat8Rel.VisitPrem RW BL PS)
    (hna : Sat7Rel.SecNoAtom P (stageMeas ν lab S)) (hp : p = 1 + s + (I.G.V.N - 2) / 2)
    (hd : K.d = I.G.V.dV) (hE : MeasurableSet E) {Kr : Set ((ℕ × P.𝒜) × (Fin p → ℝ))}
    (hKr : MeasurableSet Kr) {Gs : Set (unitAreaLocus A)} (hGs : MeasurableSet Gs) {εunc : ℝ≥0∞}
    (Pt : RelPatch I P ν hνM hνC lab S s hna εunc) (Ti : PatchTies Pt PS)
    (P57 : Sat11Rel.Plane57 I.G PS) (εR εF : ℝ≥0∞)
    {εg : ℝ≥0∞} (Gr : Sat10Rel.StageGraph Fm ν lab S εg) {Kr₂ : Set ((ℕ × P.𝒜) × (Fin p → ℝ))}
    (hKr₂ : MeasurableSet Kr₂) (Cx Cy Cy₂ : ℝ) (cI : ℝ≥0∞) (cG aG RG : ℝ)
    (εS : ℝ≥0∞) (CS₀ Cl₀ : ℝ) (cW : ℝ) (Nk : ℕ) where
  /-- (C) the slack of the good visits is at most the rate slack of the count (tex 3624–3630) -/
  hεγ : εI ≤ γ
  /-- (C) **the constant of Lemma 9.2** (tex 3624–3674) dominates the density constant `c_I` of the
  retained sources (it depends on the compact restrictions only) times the constant of the good
  visits.  with it the incidence inputs `Sat6Inc.IncPinnedJ` are **proved**
  (`Sat10Inc.incPinnedJ_relSkel21`; `Sec11_Relative/StagesLargeBlocks.lean`) -/
  hcI : cI * ENNReal.ofReal Cret ≤ ENNReal.ofReal K.Cinc
  /-- (C) the constants `C`, `a₀`, `ρ_b`, `C₀` after the constants `c_G, a_G, R_G` of the chart
  norms and of the continuation over the compact restriction (tex 3721–3723, 3763–3771, 3795). With
  them the fields `hinv, hup, hjac, hrad, hcont` of the chart grid are **proved** -/
  hcG : cG ≤ K.C
  haG : K.a₀ * K.ρb ≤ aG
  hRG : |RG| ≤ K.C₀ * K.ρb
  /-- (C) the side `cW` of the cells of the planes ("the same cell of `D` of side `cd`", tex 4783)
  is positive.  the width `c` of the rows **is** this side (`RelRest.c`), and the constant `C_z` of
  the displacement is the explicit number `Sat15Rel.CzMin` of the bounds `C₀, C_S⁰, C_l⁰` over the
  compact restriction (`RelRest.Cz`; tex 4783-4785) -/
  hcpos : 0 < cW
  /-- (C) the constants `B`, `C_gap`, `C_rest` after the dimension, the number `N_k` of keys at a
  visit and the chart norms (tex 3943–3947, 3927–3937, 4927–4936) -/
  hBK : 4 * ((K.d * K.d : ℕ) : ℝ) + 2 * K.d ≤ K.B
  /-- (C) see `hBK` (tex 3927–3937) -/
  hCgap : (Nk : ℝ) * (2 * Sat13Rel.MsgCells.Rgap K + 2) ^ (K.d * K.d) *
    (2 ^ K.d * (2 * (K.C₀ + K.C * K.a₀) / K.a₀) ^ K.d * (K.C + 1) ^ K.d) ≤ K.Cgap
  /-- (C) see `hBK` (tex 4927–4936) -/
  hCrest : (Nk : ℝ) * (2 * (Sat13Rel.Rnear K Cx Cy (Sat15Rel.CzMin
    (Module.finrank ℝ I.G.V.K - s) K.d Ti.C₀ CS₀ Cl₀ ‖Sat6RelRankOne.formCLM (omK I.G hd)‖) + 1)
        + 2) ^ (K.d * K.d) ≤ K.Crest
  /-- (C) the constants of the row packing after the compact bounds: `C₀ > 0`, and the constant
  `C_m` of the good blocks dominates `|Ω| C_x C_y` (tex 4921–4924) -/
  hC₀ : 0 < K.C₀
  hCm : entrySum (omK I.G hd) * Cx * max Cy Cy₂ ≤ Real.exp Cm

/-- the width of the cells of the planes is the side of the cells of the message code (tex 4783) -/
def RelRest.c {I : StratumInputs 𝔐 μ} {Fm : I.RelModelIn}
    {Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)} {p : ℕ} {P : PlaqueAtlas I.G Wf p}
    {ν : Measure (unitAreaLocus A)} [IsFiniteMeasure ν] {hνM : ν (μ.support)ᶜ = 0}
    {hνC : ∀ᵐ x ∂ν, ∀ q : I.G.Mt, I.G.pr q = x → I.G.comp q ∈ I.G.completeC}
    {lab : unitAreaLocus A → Measure (unitAreaLocus A)} {hL : LabelData ν lab}
    {S : Set (Measure (unitAreaLocus A))} {hS : MeasurableSet S} [Fact (ν (lab ⁻¹' S) ≠ 0)]
    {E : Set (unitAreaLocus A)} {K : DiscreteConstants} {Irt lamI lamJ γ bud : ℝ} {h s : ℕ}
    {εb : ℝ≥0∞} {εI Cret lamB Cm : ℝ} {RW : RelWalk I.G} {ΛR : ℝ} {HL : L114 RW ΛR}
    {BL : BaseLaw RW} {HA : RelTailsUp I.G.relCocycle (backwardClass BL.ρ) ΛR}
    {HU : ShearTailU I.G BL.ρ} {nP : ℕ}
    {PS : unitAreaLocus A → Matrix (Fin (I.G.V.N - 2)) (Fin nP) ℝ} {χ : ℝ}
    {HS : RelPrefixTail I.G PS BL.ρ χ}
    {hSK : S ⊆ {η | ¬ I.relStab η = I.G.V.K}}
    {hSs : ∀ η ∈ S, Module.finrank ℝ (I.relStab η) = s}
    {hnP : nP = (I.G.V.N - 2) / 2} {hPSm : Measurable PS}
    {hPSi : ∀ x, Function.Injective (PS x).mulVec} {VP : Sat8Rel.VisitPrem RW BL PS}
    {hna : Sat7Rel.SecNoAtom P (stageMeas ν lab S)} {hp : p = 1 + s + (I.G.V.N - 2) / 2}
    {hd : K.d = I.G.V.dV} {hE : MeasurableSet E}
    {Kr : Set ((ℕ × P.𝒜) × (Fin p → ℝ))} {Gs : Set (unitAreaLocus A)}
    {hKr : MeasurableSet Kr} {hGs : MeasurableSet Gs}
    {Cx Cy Cy₂ : ℝ}
    {εunc εR εF : ℝ≥0∞}
    {Pt : RelPatch I P ν hνM hνC lab S s hna εunc} {Ti : PatchTies Pt PS}
    {P57 : Sat11Rel.Plane57 I.G PS} {εg : ℝ≥0∞} {Gr : Sat10Rel.StageGraph Fm ν lab S εg}
    {Kr₂ : Set ((ℕ × P.𝒜) × (Fin p → ℝ))} {hKr₂ : MeasurableSet Kr₂} {cI : ℝ≥0∞} {cG aG RG : ℝ}
    {εS : ℝ≥0∞} {CS₀ Cl₀ : ℝ} {cW : ℝ} {Nk : ℕ}
    (_R : RelRest I Fm P ν hνM hνC lab hL S hS E K Irt lamI lamJ γ bud h s εb εI Cret lamB Cm
      RW ΛR HL BL HA HU PS χ HS hSK hSs hnP hPSm hPSi VP hna hp hd hE hKr hGs Pt Ti P57
      εR εF Gr hKr₂ Cx Cy Cy₂ cI cG aG RG εS CS₀ Cl₀ cW Nk) : ℝ := cW

/-- (C) the bound of the displacement (tex 4783-4785), an explicit number, see `Sat15Rel.CzMin` -/
noncomputable def RelRest.Cz {I : StratumInputs 𝔐 μ} {Fm : I.RelModelIn}
    {Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)} {p : ℕ} {P : PlaqueAtlas I.G Wf p}
    {ν : Measure (unitAreaLocus A)} [IsFiniteMeasure ν] {hνM : ν (μ.support)ᶜ = 0}
    {hνC : ∀ᵐ x ∂ν, ∀ q : I.G.Mt, I.G.pr q = x → I.G.comp q ∈ I.G.completeC}
    {lab : unitAreaLocus A → Measure (unitAreaLocus A)} {hL : LabelData ν lab}
    {S : Set (Measure (unitAreaLocus A))} {hS : MeasurableSet S} [Fact (ν (lab ⁻¹' S) ≠ 0)]
    {E : Set (unitAreaLocus A)} {K : DiscreteConstants} {Irt lamI lamJ γ bud : ℝ} {h s : ℕ}
    {εb : ℝ≥0∞} {εI Cret lamB Cm : ℝ} {RW : RelWalk I.G} {ΛR : ℝ} {HL : L114 RW ΛR}
    {BL : BaseLaw RW} {HA : RelTailsUp I.G.relCocycle (backwardClass BL.ρ) ΛR}
    {HU : ShearTailU I.G BL.ρ} {nP : ℕ}
    {PS : unitAreaLocus A → Matrix (Fin (I.G.V.N - 2)) (Fin nP) ℝ} {χ : ℝ}
    {HS : RelPrefixTail I.G PS BL.ρ χ}
    {hSK : S ⊆ {η | ¬ I.relStab η = I.G.V.K}}
    {hSs : ∀ η ∈ S, Module.finrank ℝ (I.relStab η) = s}
    {hnP : nP = (I.G.V.N - 2) / 2} {hPSm : Measurable PS}
    {hPSi : ∀ x, Function.Injective (PS x).mulVec} {VP : Sat8Rel.VisitPrem RW BL PS}
    {hna : Sat7Rel.SecNoAtom P (stageMeas ν lab S)} {hp : p = 1 + s + (I.G.V.N - 2) / 2}
    {hd : K.d = I.G.V.dV} {hE : MeasurableSet E}
    {Kr : Set ((ℕ × P.𝒜) × (Fin p → ℝ))} {Gs : Set (unitAreaLocus A)}
    {hKr : MeasurableSet Kr} {hGs : MeasurableSet Gs}
    {Cx Cy Cy₂ : ℝ}
    {εunc εR εF : ℝ≥0∞}
    {Pt : RelPatch I P ν hνM hνC lab S s hna εunc} {Ti : PatchTies Pt PS}
    {P57 : Sat11Rel.Plane57 I.G PS} {εg : ℝ≥0∞} {Gr : Sat10Rel.StageGraph Fm ν lab S εg}
    {Kr₂ : Set ((ℕ × P.𝒜) × (Fin p → ℝ))} {hKr₂ : MeasurableSet Kr₂} {cI : ℝ≥0∞} {cG aG RG : ℝ}
    {εS : ℝ≥0∞} {CS₀ Cl₀ : ℝ} {cW : ℝ} {Nk : ℕ}
    (_R : RelRest I Fm P ν hνM hνC lab hL S hS E K Irt lamI lamJ γ bud h s εb εI Cret lamB Cm
      RW ΛR HL BL HA HU PS χ HS hSK hSs hnP hPSm hPSi VP hna hp hd hE hKr hGs Pt Ti P57
      εR εF Gr hKr₂ Cx Cy Cy₂ cI cG aG RG εS CS₀ Cl₀ cW Nk) : ℝ :=
  Sat15Rel.CzMin (Module.finrank ℝ I.G.V.K - s) K.d Ti.C₀ CS₀ Cl₀
    ‖Sat6RelRankOne.formCLM (omK I.G hd)‖

/-- further partners that the prover may discard: none -/
def RelRest.Bx {I : StratumInputs 𝔐 μ} {Fm : I.RelModelIn}
    {Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)} {p : ℕ} {P : PlaqueAtlas I.G Wf p}
    {ν : Measure (unitAreaLocus A)} [IsFiniteMeasure ν] {hνM : ν (μ.support)ᶜ = 0}
    {hνC : ∀ᵐ x ∂ν, ∀ q : I.G.Mt, I.G.pr q = x → I.G.comp q ∈ I.G.completeC}
    {lab : unitAreaLocus A → Measure (unitAreaLocus A)} {hL : LabelData ν lab}
    {S : Set (Measure (unitAreaLocus A))} {hS : MeasurableSet S} [Fact (ν (lab ⁻¹' S) ≠ 0)]
    {E : Set (unitAreaLocus A)} {K : DiscreteConstants} {Irt lamI lamJ γ bud : ℝ} {h s : ℕ}
    {εb : ℝ≥0∞} {εI Cret lamB Cm : ℝ} {RW : RelWalk I.G} {ΛR : ℝ} {HL : L114 RW ΛR}
    {BL : BaseLaw RW} {HA : RelTailsUp I.G.relCocycle (backwardClass BL.ρ) ΛR}
    {HU : ShearTailU I.G BL.ρ} {nP : ℕ}
    {PS : unitAreaLocus A → Matrix (Fin (I.G.V.N - 2)) (Fin nP) ℝ} {χ : ℝ}
    {HS : RelPrefixTail I.G PS BL.ρ χ}
    {hSK : S ⊆ {η | ¬ I.relStab η = I.G.V.K}}
    {hSs : ∀ η ∈ S, Module.finrank ℝ (I.relStab η) = s}
    {hnP : nP = (I.G.V.N - 2) / 2} {hPSm : Measurable PS}
    {hPSi : ∀ x, Function.Injective (PS x).mulVec} {VP : Sat8Rel.VisitPrem RW BL PS}
    {hna : Sat7Rel.SecNoAtom P (stageMeas ν lab S)} {hp : p = 1 + s + (I.G.V.N - 2) / 2}
    {hd : K.d = I.G.V.dV} {hE : MeasurableSet E}
    {Kr : Set ((ℕ × P.𝒜) × (Fin p → ℝ))} {Gs : Set (unitAreaLocus A)}
    {hKr : MeasurableSet Kr} {hGs : MeasurableSet Gs}
    {Cx Cy Cy₂ : ℝ}
    {εunc εR εF : ℝ≥0∞}
    {Pt : RelPatch I P ν hνM hνC lab S s hna εunc} {Ti : PatchTies Pt PS}
    {P57 : Sat11Rel.Plane57 I.G PS} {εg : ℝ≥0∞} {Gr : Sat10Rel.StageGraph Fm ν lab S εg}
    {Kr₂ : Set ((ℕ × P.𝒜) × (Fin p → ℝ))} {hKr₂ : MeasurableSet Kr₂} {cI : ℝ≥0∞} {cG aG RG : ℝ}
    {εS : ℝ≥0∞} {CS₀ Cl₀ : ℝ} {cW : ℝ} {Nk : ℕ}
    (_R : RelRest I Fm P ν hνM hνC lab hL S hS E K Irt lamI lamJ γ bud h s εb εI Cret lamB Cm
      RW ΛR HL BL HA HU PS χ HS hSK hSs hnP hPSm hPSi VP hna hp hd hE hKr hGs Pt Ti P57
      εR εF Gr hKr₂ Cx Cy Cy₂ cI cG aG RG εS CS₀ Cl₀ cW Nk) : Set ((ℕ × P.𝒜) × (Fin p → ℝ)) := ∅

lemma RelRest.hc {I : StratumInputs 𝔐 μ} {Fm : I.RelModelIn}
    {Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)} {p : ℕ} {P : PlaqueAtlas I.G Wf p}
    {ν : Measure (unitAreaLocus A)} [IsFiniteMeasure ν] {hνM : ν (μ.support)ᶜ = 0}
    {hνC : ∀ᵐ x ∂ν, ∀ q : I.G.Mt, I.G.pr q = x → I.G.comp q ∈ I.G.completeC}
    {lab : unitAreaLocus A → Measure (unitAreaLocus A)} {hL : LabelData ν lab}
    {S : Set (Measure (unitAreaLocus A))} {hS : MeasurableSet S} [Fact (ν (lab ⁻¹' S) ≠ 0)]
    {E : Set (unitAreaLocus A)} {K : DiscreteConstants} {Irt lamI lamJ γ bud : ℝ} {h s : ℕ}
    {εb : ℝ≥0∞} {εI Cret lamB Cm : ℝ} {RW : RelWalk I.G} {ΛR : ℝ} {HL : L114 RW ΛR}
    {BL : BaseLaw RW} {HA : RelTailsUp I.G.relCocycle (backwardClass BL.ρ) ΛR}
    {HU : ShearTailU I.G BL.ρ} {nP : ℕ}
    {PS : unitAreaLocus A → Matrix (Fin (I.G.V.N - 2)) (Fin nP) ℝ} {χ : ℝ}
    {HS : RelPrefixTail I.G PS BL.ρ χ}
    {hSK : S ⊆ {η | ¬ I.relStab η = I.G.V.K}}
    {hSs : ∀ η ∈ S, Module.finrank ℝ (I.relStab η) = s}
    {hnP : nP = (I.G.V.N - 2) / 2} {hPSm : Measurable PS}
    {hPSi : ∀ x, Function.Injective (PS x).mulVec} {VP : Sat8Rel.VisitPrem RW BL PS}
    {hna : Sat7Rel.SecNoAtom P (stageMeas ν lab S)} {hp : p = 1 + s + (I.G.V.N - 2) / 2}
    {hd : K.d = I.G.V.dV} {hE : MeasurableSet E}
    {Kr : Set ((ℕ × P.𝒜) × (Fin p → ℝ))} {Gs : Set (unitAreaLocus A)}
    {hKr : MeasurableSet Kr} {hGs : MeasurableSet Gs}
    {Cx Cy Cy₂ : ℝ}
    {εunc εR εF : ℝ≥0∞}
    {Pt : RelPatch I P ν hνM hνC lab S s hna εunc} {Ti : PatchTies Pt PS}
    {P57 : Sat11Rel.Plane57 I.G PS} {εg : ℝ≥0∞} {Gr : Sat10Rel.StageGraph Fm ν lab S εg}
    {Kr₂ : Set ((ℕ × P.𝒜) × (Fin p → ℝ))} {hKr₂ : MeasurableSet Kr₂} {cI : ℝ≥0∞} {cG aG RG : ℝ}
    {εS : ℝ≥0∞} {CS₀ Cl₀ : ℝ} {cW : ℝ} {Nk : ℕ}
    (R : RelRest I Fm P ν hνM hνC lab hL S hS E K Irt lamI lamJ γ bud h s εb εI Cret lamB Cm
      RW ΛR HL BL HA HU PS χ HS hSK hSs hnP hPSm hPSi VP hna hp hd hE hKr hGs Pt Ti P57
      εR εF Gr hKr₂ Cx Cy Cy₂ cI cG aG RG εS CS₀ Cl₀ cW Nk) : 0 < R.c := R.hcpos

lemma RelRest.hcW {I : StratumInputs 𝔐 μ} {Fm : I.RelModelIn}
    {Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)} {p : ℕ} {P : PlaqueAtlas I.G Wf p}
    {ν : Measure (unitAreaLocus A)} [IsFiniteMeasure ν] {hνM : ν (μ.support)ᶜ = 0}
    {hνC : ∀ᵐ x ∂ν, ∀ q : I.G.Mt, I.G.pr q = x → I.G.comp q ∈ I.G.completeC}
    {lab : unitAreaLocus A → Measure (unitAreaLocus A)} {hL : LabelData ν lab}
    {S : Set (Measure (unitAreaLocus A))} {hS : MeasurableSet S} [Fact (ν (lab ⁻¹' S) ≠ 0)]
    {E : Set (unitAreaLocus A)} {K : DiscreteConstants} {Irt lamI lamJ γ bud : ℝ} {h s : ℕ}
    {εb : ℝ≥0∞} {εI Cret lamB Cm : ℝ} {RW : RelWalk I.G} {ΛR : ℝ} {HL : L114 RW ΛR}
    {BL : BaseLaw RW} {HA : RelTailsUp I.G.relCocycle (backwardClass BL.ρ) ΛR}
    {HU : ShearTailU I.G BL.ρ} {nP : ℕ}
    {PS : unitAreaLocus A → Matrix (Fin (I.G.V.N - 2)) (Fin nP) ℝ} {χ : ℝ}
    {HS : RelPrefixTail I.G PS BL.ρ χ}
    {hSK : S ⊆ {η | ¬ I.relStab η = I.G.V.K}}
    {hSs : ∀ η ∈ S, Module.finrank ℝ (I.relStab η) = s}
    {hnP : nP = (I.G.V.N - 2) / 2} {hPSm : Measurable PS}
    {hPSi : ∀ x, Function.Injective (PS x).mulVec} {VP : Sat8Rel.VisitPrem RW BL PS}
    {hna : Sat7Rel.SecNoAtom P (stageMeas ν lab S)} {hp : p = 1 + s + (I.G.V.N - 2) / 2}
    {hd : K.d = I.G.V.dV} {hE : MeasurableSet E}
    {Kr : Set ((ℕ × P.𝒜) × (Fin p → ℝ))} {Gs : Set (unitAreaLocus A)}
    {hKr : MeasurableSet Kr} {hGs : MeasurableSet Gs}
    {Cx Cy Cy₂ : ℝ}
    {εunc εR εF : ℝ≥0∞}
    {Pt : RelPatch I P ν hνM hνC lab S s hna εunc} {Ti : PatchTies Pt PS}
    {P57 : Sat11Rel.Plane57 I.G PS} {εg : ℝ≥0∞} {Gr : Sat10Rel.StageGraph Fm ν lab S εg}
    {Kr₂ : Set ((ℕ × P.𝒜) × (Fin p → ℝ))} {hKr₂ : MeasurableSet Kr₂} {cI : ℝ≥0∞} {cG aG RG : ℝ}
    {εS : ℝ≥0∞} {CS₀ Cl₀ : ℝ} {cW : ℝ} {Nk : ℕ}
    (R : RelRest I Fm P ν hνM hνC lab hL S hS E K Irt lamI lamJ γ bud h s εb εI Cret lamB Cm
      RW ΛR HL BL HA HU PS χ HS hSK hSs hnP hPSm hPSi VP hna hp hd hE hKr hGs Pt Ti P57
      εR εF Gr hKr₂ Cx Cy Cy₂ cI cG aG RG εS CS₀ Cl₀ cW Nk) : R.c = cW := rfl

lemma RelRest.hCzM {I : StratumInputs 𝔐 μ} {Fm : I.RelModelIn}
    {Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)} {p : ℕ} {P : PlaqueAtlas I.G Wf p}
    {ν : Measure (unitAreaLocus A)} [IsFiniteMeasure ν] {hνM : ν (μ.support)ᶜ = 0}
    {hνC : ∀ᵐ x ∂ν, ∀ q : I.G.Mt, I.G.pr q = x → I.G.comp q ∈ I.G.completeC}
    {lab : unitAreaLocus A → Measure (unitAreaLocus A)} {hL : LabelData ν lab}
    {S : Set (Measure (unitAreaLocus A))} {hS : MeasurableSet S} [Fact (ν (lab ⁻¹' S) ≠ 0)]
    {E : Set (unitAreaLocus A)} {K : DiscreteConstants} {Irt lamI lamJ γ bud : ℝ} {h s : ℕ}
    {εb : ℝ≥0∞} {εI Cret lamB Cm : ℝ} {RW : RelWalk I.G} {ΛR : ℝ} {HL : L114 RW ΛR}
    {BL : BaseLaw RW} {HA : RelTailsUp I.G.relCocycle (backwardClass BL.ρ) ΛR}
    {HU : ShearTailU I.G BL.ρ} {nP : ℕ}
    {PS : unitAreaLocus A → Matrix (Fin (I.G.V.N - 2)) (Fin nP) ℝ} {χ : ℝ}
    {HS : RelPrefixTail I.G PS BL.ρ χ}
    {hSK : S ⊆ {η | ¬ I.relStab η = I.G.V.K}}
    {hSs : ∀ η ∈ S, Module.finrank ℝ (I.relStab η) = s}
    {hnP : nP = (I.G.V.N - 2) / 2} {hPSm : Measurable PS}
    {hPSi : ∀ x, Function.Injective (PS x).mulVec} {VP : Sat8Rel.VisitPrem RW BL PS}
    {hna : Sat7Rel.SecNoAtom P (stageMeas ν lab S)} {hp : p = 1 + s + (I.G.V.N - 2) / 2}
    {hd : K.d = I.G.V.dV} {hE : MeasurableSet E}
    {Kr : Set ((ℕ × P.𝒜) × (Fin p → ℝ))} {Gs : Set (unitAreaLocus A)}
    {hKr : MeasurableSet Kr} {hGs : MeasurableSet Gs}
    {Cx Cy Cy₂ : ℝ}
    {εunc εR εF : ℝ≥0∞}
    {Pt : RelPatch I P ν hνM hνC lab S s hna εunc} {Ti : PatchTies Pt PS}
    {P57 : Sat11Rel.Plane57 I.G PS} {εg : ℝ≥0∞} {Gr : Sat10Rel.StageGraph Fm ν lab S εg}
    {Kr₂ : Set ((ℕ × P.𝒜) × (Fin p → ℝ))} {hKr₂ : MeasurableSet Kr₂} {cI : ℝ≥0∞} {cG aG RG : ℝ}
    {εS : ℝ≥0∞} {CS₀ Cl₀ : ℝ} {cW : ℝ} {Nk : ℕ}
    (R : RelRest I Fm P ν hνM hνC lab hL S hS E K Irt lamI lamJ γ bud h s εb εI Cret lamB Cm
      RW ΛR HL BL HA HU PS χ HS hSK hSs hnP hPSm hPSi VP hna hp hd hE hKr hGs Pt Ti P57
      εR εF Gr hKr₂ Cx Cy Cy₂ cI cG aG RG εS CS₀ Cl₀ cW Nk) :
    Sat15Rel.CzMin (Module.finrank ℝ I.G.V.K - s) K.d Ti.C₀ CS₀ Cl₀
      ‖Sat6RelRankOne.formCLM (omK I.G hd)‖ ≤ R.Cz := le_rfl

lemma RelRest.hCz {I : StratumInputs 𝔐 μ} {Fm : I.RelModelIn}
    {Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)} {p : ℕ} {P : PlaqueAtlas I.G Wf p}
    {ν : Measure (unitAreaLocus A)} [IsFiniteMeasure ν] {hνM : ν (μ.support)ᶜ = 0}
    {hνC : ∀ᵐ x ∂ν, ∀ q : I.G.Mt, I.G.pr q = x → I.G.comp q ∈ I.G.completeC}
    {lab : unitAreaLocus A → Measure (unitAreaLocus A)} {hL : LabelData ν lab}
    {S : Set (Measure (unitAreaLocus A))} {hS : MeasurableSet S} [Fact (ν (lab ⁻¹' S) ≠ 0)]
    {E : Set (unitAreaLocus A)} {K : DiscreteConstants} {Irt lamI lamJ γ bud : ℝ} {h s : ℕ}
    {εb : ℝ≥0∞} {εI Cret lamB Cm : ℝ} {RW : RelWalk I.G} {ΛR : ℝ} {HL : L114 RW ΛR}
    {BL : BaseLaw RW} {HA : RelTailsUp I.G.relCocycle (backwardClass BL.ρ) ΛR}
    {HU : ShearTailU I.G BL.ρ} {nP : ℕ}
    {PS : unitAreaLocus A → Matrix (Fin (I.G.V.N - 2)) (Fin nP) ℝ} {χ : ℝ}
    {HS : RelPrefixTail I.G PS BL.ρ χ}
    {hSK : S ⊆ {η | ¬ I.relStab η = I.G.V.K}}
    {hSs : ∀ η ∈ S, Module.finrank ℝ (I.relStab η) = s}
    {hnP : nP = (I.G.V.N - 2) / 2} {hPSm : Measurable PS}
    {hPSi : ∀ x, Function.Injective (PS x).mulVec} {VP : Sat8Rel.VisitPrem RW BL PS}
    {hna : Sat7Rel.SecNoAtom P (stageMeas ν lab S)} {hp : p = 1 + s + (I.G.V.N - 2) / 2}
    {hd : K.d = I.G.V.dV} {hE : MeasurableSet E}
    {Kr : Set ((ℕ × P.𝒜) × (Fin p → ℝ))} {Gs : Set (unitAreaLocus A)}
    {hKr : MeasurableSet Kr} {hGs : MeasurableSet Gs}
    {Cx Cy Cy₂ : ℝ}
    {εunc εR εF : ℝ≥0∞}
    {Pt : RelPatch I P ν hνM hνC lab S s hna εunc} {Ti : PatchTies Pt PS}
    {P57 : Sat11Rel.Plane57 I.G PS} {εg : ℝ≥0∞} {Gr : Sat10Rel.StageGraph Fm ν lab S εg}
    {Kr₂ : Set ((ℕ × P.𝒜) × (Fin p → ℝ))} {hKr₂ : MeasurableSet Kr₂} {cI : ℝ≥0∞} {cG aG RG : ℝ}
    {εS : ℝ≥0∞} {CS₀ Cl₀ : ℝ} {cW : ℝ} {Nk : ℕ}
    (R : RelRest I Fm P ν hνM hνC lab hL S hS E K Irt lamI lamJ γ bud h s εb εI Cret lamB Cm
      RW ΛR HL BL HA HU PS χ HS hSK hSs hnP hPSm hPSi VP hna hp hd hE hKr hGs Pt Ti P57
      εR εF Gr hKr₂ Cx Cy Cy₂ cI cG aG RG εS CS₀ Cl₀ cW Nk) : 0 ≤ R.Cz := by
  refine le_trans ?_ (le_max_right _ _)
  have h1 := Sat15Rel.cPi0_pos Ti.C₀ (ContinuousLinearMap.opNorm_nonneg
    (Sat6RelRankOne.formCLM (omK I.G hd)))
  have h2 := Sat15Rel.cB_pos Ti.C₀
  have h3 := Sat15Rel.cG_nonneg K.d
  positivity

lemma RelRest.hBxm {I : StratumInputs 𝔐 μ} {Fm : I.RelModelIn}
    {Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)} {p : ℕ} {P : PlaqueAtlas I.G Wf p}
    {ν : Measure (unitAreaLocus A)} [IsFiniteMeasure ν] {hνM : ν (μ.support)ᶜ = 0}
    {hνC : ∀ᵐ x ∂ν, ∀ q : I.G.Mt, I.G.pr q = x → I.G.comp q ∈ I.G.completeC}
    {lab : unitAreaLocus A → Measure (unitAreaLocus A)} {hL : LabelData ν lab}
    {S : Set (Measure (unitAreaLocus A))} {hS : MeasurableSet S} [Fact (ν (lab ⁻¹' S) ≠ 0)]
    {E : Set (unitAreaLocus A)} {K : DiscreteConstants} {Irt lamI lamJ γ bud : ℝ} {h s : ℕ}
    {εb : ℝ≥0∞} {εI Cret lamB Cm : ℝ} {RW : RelWalk I.G} {ΛR : ℝ} {HL : L114 RW ΛR}
    {BL : BaseLaw RW} {HA : RelTailsUp I.G.relCocycle (backwardClass BL.ρ) ΛR}
    {HU : ShearTailU I.G BL.ρ} {nP : ℕ}
    {PS : unitAreaLocus A → Matrix (Fin (I.G.V.N - 2)) (Fin nP) ℝ} {χ : ℝ}
    {HS : RelPrefixTail I.G PS BL.ρ χ}
    {hSK : S ⊆ {η | ¬ I.relStab η = I.G.V.K}}
    {hSs : ∀ η ∈ S, Module.finrank ℝ (I.relStab η) = s}
    {hnP : nP = (I.G.V.N - 2) / 2} {hPSm : Measurable PS}
    {hPSi : ∀ x, Function.Injective (PS x).mulVec} {VP : Sat8Rel.VisitPrem RW BL PS}
    {hna : Sat7Rel.SecNoAtom P (stageMeas ν lab S)} {hp : p = 1 + s + (I.G.V.N - 2) / 2}
    {hd : K.d = I.G.V.dV} {hE : MeasurableSet E}
    {Kr : Set ((ℕ × P.𝒜) × (Fin p → ℝ))} {Gs : Set (unitAreaLocus A)}
    {hKr : MeasurableSet Kr} {hGs : MeasurableSet Gs}
    {Cx Cy Cy₂ : ℝ}
    {εunc εR εF : ℝ≥0∞}
    {Pt : RelPatch I P ν hνM hνC lab S s hna εunc} {Ti : PatchTies Pt PS}
    {P57 : Sat11Rel.Plane57 I.G PS} {εg : ℝ≥0∞} {Gr : Sat10Rel.StageGraph Fm ν lab S εg}
    {Kr₂ : Set ((ℕ × P.𝒜) × (Fin p → ℝ))} {hKr₂ : MeasurableSet Kr₂} {cI : ℝ≥0∞} {cG aG RG : ℝ}
    {εS : ℝ≥0∞} {CS₀ Cl₀ : ℝ} {cW : ℝ} {Nk : ℕ}
    (R : RelRest I Fm P ν hνM hνC lab hL S hS E K Irt lamI lamJ γ bud h s εb εI Cret lamB Cm
      RW ΛR HL BL HA HU PS χ HS hSK hSs hnP hPSm hPSi VP hna hp hd hE hKr hGs Pt Ti P57
      εR εF Gr hKr₂ Cx Cy Cy₂ cI cG aG RG εS CS₀ Cl₀ cW Nk) : MeasurableSet R.Bx :=
          MeasurableSet.empty

lemma RelRest.hBxj {I : StratumInputs 𝔐 μ} {Fm : I.RelModelIn}
    {Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)} {p : ℕ} {P : PlaqueAtlas I.G Wf p}
    {ν : Measure (unitAreaLocus A)} [IsFiniteMeasure ν] {hνM : ν (μ.support)ᶜ = 0}
    {hνC : ∀ᵐ x ∂ν, ∀ q : I.G.Mt, I.G.pr q = x → I.G.comp q ∈ I.G.completeC}
    {lab : unitAreaLocus A → Measure (unitAreaLocus A)} {hL : LabelData ν lab}
    {S : Set (Measure (unitAreaLocus A))} {hS : MeasurableSet S} [Fact (ν (lab ⁻¹' S) ≠ 0)]
    {E : Set (unitAreaLocus A)} {K : DiscreteConstants} {Irt lamI lamJ γ bud : ℝ} {h s : ℕ}
    {εb : ℝ≥0∞} {εI Cret lamB Cm : ℝ} {RW : RelWalk I.G} {ΛR : ℝ} {HL : L114 RW ΛR}
    {BL : BaseLaw RW} {HA : RelTailsUp I.G.relCocycle (backwardClass BL.ρ) ΛR}
    {HU : ShearTailU I.G BL.ρ} {nP : ℕ}
    {PS : unitAreaLocus A → Matrix (Fin (I.G.V.N - 2)) (Fin nP) ℝ} {χ : ℝ}
    {HS : RelPrefixTail I.G PS BL.ρ χ}
    {hSK : S ⊆ {η | ¬ I.relStab η = I.G.V.K}}
    {hSs : ∀ η ∈ S, Module.finrank ℝ (I.relStab η) = s}
    {hnP : nP = (I.G.V.N - 2) / 2} {hPSm : Measurable PS}
    {hPSi : ∀ x, Function.Injective (PS x).mulVec} {VP : Sat8Rel.VisitPrem RW BL PS}
    {hna : Sat7Rel.SecNoAtom P (stageMeas ν lab S)} {hp : p = 1 + s + (I.G.V.N - 2) / 2}
    {hd : K.d = I.G.V.dV} {hE : MeasurableSet E}
    {Kr : Set ((ℕ × P.𝒜) × (Fin p → ℝ))} {Gs : Set (unitAreaLocus A)}
    {hKr : MeasurableSet Kr} {hGs : MeasurableSet Gs}
    {Cx Cy Cy₂ : ℝ}
    {εunc εR εF : ℝ≥0∞}
    {Pt : RelPatch I P ν hνM hνC lab S s hna εunc} {Ti : PatchTies Pt PS}
    {P57 : Sat11Rel.Plane57 I.G PS} {εg : ℝ≥0∞} {Gr : Sat10Rel.StageGraph Fm ν lab S εg}
    {Kr₂ : Set ((ℕ × P.𝒜) × (Fin p → ℝ))} {hKr₂ : MeasurableSet Kr₂} {cI : ℝ≥0∞} {cG aG RG : ℝ}
    {εS : ℝ≥0∞} {CS₀ Cl₀ : ℝ} {cW : ℝ} {Nk : ℕ}
    (R : RelRest I Fm P ν hνM hνC lab hL S hS E K Irt lamI lamJ γ bud h s εb εI Cret lamB Cm
      RW ΛR HL BL HA HU PS χ HS hSK hSs hnP hPSm hPSi VP hna hp hd hE hKr hGs Pt Ti P57
      εR εF Gr hKr₂ Cx Cy Cy₂ cI cG aG RG εS CS₀ Cl₀ cW Nk) : ∀ᶠ N : ℕ in atTop, ∑ j ∈ Finset.Icc
          1 N,
    (stageMeas ν lab S).map ((stageCR P ν hνM hνC lab S (Pt.Rc.R hna Pt.Bst)).ι j) R.Bx ≤
      N * (εR / 3) :=
  Eventually.of_forall fun N => by
    refine (Finset.sum_eq_zero fun j _ => ?_).trans_le bot_le
    exact measure_empty

set_option maxHeartbeats 800000 in
/-- **The incidence inputs of Lemma 9.2 for the stage** (tex 3624–3674) at a late start `jl`: what
`RelRest.toStage` takes as a premise; proved in `Sec11_Relative/StagesLargeBlocks.lean` from a
density constant -/
def RelRest.Inc {I : StratumInputs 𝔐 μ} {Fm : I.RelModelIn}
    {Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)} {p : ℕ} {P : PlaqueAtlas I.G Wf p}
    {ν : Measure (unitAreaLocus A)} [IsFiniteMeasure ν] {hνM : ν (μ.support)ᶜ = 0}
    {hνC : ∀ᵐ x ∂ν, ∀ q : I.G.Mt, I.G.pr q = x → I.G.comp q ∈ I.G.completeC}
    {lab : unitAreaLocus A → Measure (unitAreaLocus A)} {hL : LabelData ν lab}
    {S : Set (Measure (unitAreaLocus A))} {hS : MeasurableSet S} [Fact (ν (lab ⁻¹' S) ≠ 0)]
    {E : Set (unitAreaLocus A)} {K : DiscreteConstants} {Irt lamI lamJ γ bud : ℝ} {h s : ℕ}
    {εb : ℝ≥0∞} {εI Cret lamB Cm : ℝ} {RW : RelWalk I.G} {ΛR : ℝ} {HL : L114 RW ΛR}
    {BL : BaseLaw RW} {HA : RelTailsUp I.G.relCocycle (backwardClass BL.ρ) ΛR}
    {HU : ShearTailU I.G BL.ρ} {nP : ℕ}
    {PS : unitAreaLocus A → Matrix (Fin (I.G.V.N - 2)) (Fin nP) ℝ} {χ : ℝ}
    {HS : RelPrefixTail I.G PS BL.ρ χ}
    {hSK : S ⊆ {η | ¬ I.relStab η = I.G.V.K}}
    {hSs : ∀ η ∈ S, Module.finrank ℝ (I.relStab η) = s}
    {hnP : nP = (I.G.V.N - 2) / 2} {hPSm : Measurable PS}
    {hPSi : ∀ x, Function.Injective (PS x).mulVec} {VP : Sat8Rel.VisitPrem RW BL PS}
    {hna : Sat7Rel.SecNoAtom P (stageMeas ν lab S)} {hp : p = 1 + s + (I.G.V.N - 2) / 2}
    {hd : K.d = I.G.V.dV} {hE : MeasurableSet E}
    {Kr : Set ((ℕ × P.𝒜) × (Fin p → ℝ))} {Gs : Set (unitAreaLocus A)}
    {hKr : MeasurableSet Kr} {hGs : MeasurableSet Gs}
    {Cx Cy Cy₂ : ℝ}
    {εunc εR εF : ℝ≥0∞}
    {Pt : RelPatch I P ν hνM hνC lab S s hna εunc} {Ti : PatchTies Pt PS}
    {P57 : Sat11Rel.Plane57 I.G PS} {εg : ℝ≥0∞} {Gr : Sat10Rel.StageGraph Fm ν lab S εg}
    {Kr₂ : Set ((ℕ × P.𝒜) × (Fin p → ℝ))} {hKr₂ : MeasurableSet Kr₂} {cI : ℝ≥0∞} {cG aG RG : ℝ}
    {εS : ℝ≥0∞} {CS₀ Cl₀ : ℝ} {cW : ℝ} {Nk : ℕ}
    (R : RelRest I Fm P ν hνM hνC lab hL S hS E K Irt lamI lamJ γ bud h s εb εI Cret lamB Cm
      RW ΛR HL BL HA HU PS χ HS hSK hSs hnP hPSm hPSi VP hna hp hd hE hKr hGs Pt Ti P57
      εR εF Gr hKr₂ Cx Cy Cy₂ cI cG aG RG εS CS₀ Cl₀ cW Nk) (jl N : ℕ) : Prop :=
  Nonempty (Sat6Inc.IncPinnedJ
          (relSkel21 I P ν hνM hνC lab hL S hS (Pt.Rc.R hna Pt.Bst) Pt.cell Pt.hcell (fun _ _ _ _
            => ())
          (fun _ _ _ _ _ => Pt.Rc.bin_eq hna Pt.Bst _ _) hd
          hE (relObjS I P ν hνM hνC lab S (Pt.Rc.R hna Pt.Bst) hd s (Sat14Rel.radF I.G P hd) R.c
              R.Cz) h
              (relObjS_hOK I P ν
            hνM hνC
              lab S (Pt.Rc.R hna Pt.Bst) hd s
          (Sat14Rel.radF I.G P hd) R.c R.Cz (Sat14Rel.measurable_radF I.G P hd) h) (mGb7 I.G P hd
              (K.KJ * Real.exp
              (-Cm)) lamB γ lamI εI Cret h jl) jl hKr
            hGs (measurableSet_partBad hL Gr hKr₂ R.hBxm) Pt.M (okRel I P ν hνM hνC lab S (Pt.Rc.R
              hna Pt.Bst) hd s (Sat14Rel.radF I.G P hd) R.c R.Cz h fun i => (Pt.PB i).gl)
              (hokRel I P ν
              hνM hνC lab S (Pt.Rc.R hna Pt.Bst) hd s (Sat14Rel.radF I.G P hd) R.c R.Cz
                  (Sat14Rel.measurable_radF I.G P hd) h fun i =>
                  (Pt.PB i).hgl)) N Irt
                γ lamI
                (PlaqueAtlasT.earlyPt P)
          (Fstr I.G P) εI Cret)

set_option maxHeartbeats 800000 in
/-- **The metric fields of the chart grid of the stage** (tex 3719–3727, 3758–3772, 3795) at a late
start `jl`: what `RelRest.toStage` takes as a premise; proved in `Sec11_Relative/Grid.lean` over
regular
points (`Sat12Rel.RegRet`) -/
def RelRest.Grid {I : StratumInputs 𝔐 μ} {Fm : I.RelModelIn}
    {Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)} {p : ℕ} {P : PlaqueAtlas I.G Wf p}
    {ν : Measure (unitAreaLocus A)} [IsFiniteMeasure ν] {hνM : ν (μ.support)ᶜ = 0}
    {hνC : ∀ᵐ x ∂ν, ∀ q : I.G.Mt, I.G.pr q = x → I.G.comp q ∈ I.G.completeC}
    {lab : unitAreaLocus A → Measure (unitAreaLocus A)} {hL : LabelData ν lab}
    {S : Set (Measure (unitAreaLocus A))} {hS : MeasurableSet S} [Fact (ν (lab ⁻¹' S) ≠ 0)]
    {E : Set (unitAreaLocus A)} {K : DiscreteConstants} {Irt lamI lamJ γ bud : ℝ} {h s : ℕ}
    {εb : ℝ≥0∞} {εI Cret lamB Cm : ℝ} {RW : RelWalk I.G} {ΛR : ℝ} {HL : L114 RW ΛR}
    {BL : BaseLaw RW} {HA : RelTailsUp I.G.relCocycle (backwardClass BL.ρ) ΛR}
    {HU : ShearTailU I.G BL.ρ} {nP : ℕ}
    {PS : unitAreaLocus A → Matrix (Fin (I.G.V.N - 2)) (Fin nP) ℝ} {χ : ℝ}
    {HS : RelPrefixTail I.G PS BL.ρ χ}
    {hSK : S ⊆ {η | ¬ I.relStab η = I.G.V.K}}
    {hSs : ∀ η ∈ S, Module.finrank ℝ (I.relStab η) = s}
    {hnP : nP = (I.G.V.N - 2) / 2} {hPSm : Measurable PS}
    {hPSi : ∀ x, Function.Injective (PS x).mulVec} {VP : Sat8Rel.VisitPrem RW BL PS}
    {hna : Sat7Rel.SecNoAtom P (stageMeas ν lab S)} {hp : p = 1 + s + (I.G.V.N - 2) / 2}
    {hd : K.d = I.G.V.dV} {hE : MeasurableSet E}
    {Kr : Set ((ℕ × P.𝒜) × (Fin p → ℝ))} {Gs : Set (unitAreaLocus A)}
    {hKr : MeasurableSet Kr} {hGs : MeasurableSet Gs}
    {Cx Cy Cy₂ : ℝ}
    {εunc εR εF : ℝ≥0∞}
    {Pt : RelPatch I P ν hνM hνC lab S s hna εunc} {Ti : PatchTies Pt PS}
    {P57 : Sat11Rel.Plane57 I.G PS} {εg : ℝ≥0∞} {Gr : Sat10Rel.StageGraph Fm ν lab S εg}
    {Kr₂ : Set ((ℕ × P.𝒜) × (Fin p → ℝ))} {hKr₂ : MeasurableSet Kr₂} {cI : ℝ≥0∞} {cG aG RG : ℝ}
    {εS : ℝ≥0∞} {CS₀ Cl₀ : ℝ} {cW : ℝ} {Nk : ℕ}
    (R : RelRest I Fm P ν hνM hνC lab hL S hS E K Irt lamI lamJ γ bud h s εb εI Cret lamB Cm
      RW ΛR HL BL HA HU PS χ HS hSK hSs hnP hPSm hPSi VP hna hp hd hE hKr hGs Pt Ti P57
      εR εF Gr hKr₂ Cx Cy Cy₂ cI cG aG RG εS CS₀ Cl₀ cW Nk) (jl : ℕ) : Prop :=
  Sat11Com.GridNorm (relSkel21 I P ν hνM hνC lab hL S hS (Pt.Rc.R hna Pt.Bst) Pt.cell Pt.hcell (fun
    _ _ _ _
            => ())
          (fun _ _ _ _ _ => Pt.Rc.bin_eq hna Pt.Bst _ _) hd
          hE (relObjS I P ν hνM hνC lab S (Pt.Rc.R hna Pt.Bst) hd s (Sat14Rel.radF I.G P hd) R.c
              R.Cz) h
              (relObjS_hOK I P ν
            hνM hνC
              lab S (Pt.Rc.R hna Pt.Bst) hd s
          (Sat14Rel.radF I.G P hd) R.c R.Cz (Sat14Rel.measurable_radF I.G P hd) h) (mGb7 I.G P hd
              (K.KJ * Real.exp
              (-Cm)) lamB γ lamI εI Cret h jl) jl hKr
            hGs (measurableSet_partBad hL Gr hKr₂ R.hBxm) Pt.M (okRel I P ν hνM hνC lab S (Pt.Rc.R
              hna Pt.Bst) hd s (Sat14Rel.radF I.G P hd) R.c R.Cz h fun i => (Pt.PB i).gl)
              (hokRel I P ν
              hνM hνC lab S (Pt.Rc.R hna Pt.Bst) hd s (Sat14Rel.radF I.G P hd) R.c R.Cz
                  (Sat14Rel.measurable_radF I.G P hd) h fun i => (Pt.PB i).hgl))
                K.C ∧
    Sat11Com.GridCont (relSkel21 I P ν hνM hνC lab hL S hS (Pt.Rc.R hna Pt.Bst) Pt.cell Pt.hcell
      (fun _ _ _ _
            => ())
          (fun _ _ _ _ _ => Pt.Rc.bin_eq hna Pt.Bst _ _) hd
          hE (relObjS I P ν hνM hνC lab S (Pt.Rc.R hna Pt.Bst) hd s (Sat14Rel.radF I.G P hd) R.c
              R.Cz) h
              (relObjS_hOK I P ν
            hνM hνC
              lab S (Pt.Rc.R hna Pt.Bst) hd s
          (Sat14Rel.radF I.G P hd) R.c R.Cz (Sat14Rel.measurable_radF I.G P hd) h) (mGb7 I.G P hd
              (K.KJ * Real.exp
              (-Cm)) lamB γ lamI εI Cret h jl) jl hKr
            hGs (measurableSet_partBad hL Gr hKr₂ R.hBxm) Pt.M (okRel I P ν hνM hνC lab S (Pt.Rc.R
              hna Pt.Bst) hd s (Sat14Rel.radF I.G P hd) R.c R.Cz h fun i => (Pt.PB i).gl)
              (hokRel I P ν
              hνM hνC lab S (Pt.Rc.R hna Pt.Bst) hd s (Sat14Rel.radF I.G P hd) R.c R.Cz
                  (Sat14Rel.measurable_radF I.G P hd) h fun i => (Pt.PB i).hgl))
                aG RG ∧
    Sat13Rel.KeysOk (relSkel21 I P ν hνM hνC lab hL S hS (Pt.Rc.R hna Pt.Bst) Pt.cell Pt.hcell
      (fun _ _ _ _
            => ())
          (fun _ _ _ _ _ => Pt.Rc.bin_eq hna Pt.Bst _ _) hd
          hE (relObjS I P ν hνM hνC lab S (Pt.Rc.R hna Pt.Bst) hd s (Sat14Rel.radF I.G P hd) R.c
              R.Cz) h
              (relObjS_hOK I P ν
            hνM hνC
              lab S (Pt.Rc.R hna Pt.Bst) hd s
          (Sat14Rel.radF I.G P hd) R.c R.Cz (Sat14Rel.measurable_radF I.G P hd) h) (mGb7 I.G P hd
              (K.KJ * Real.exp
              (-Cm)) lamB γ lamI εI Cret h jl) jl hKr
            hGs (measurableSet_partBad hL Gr hKr₂ R.hBxm) Pt.M (okRel I P ν hνM hνC lab S (Pt.Rc.R
              hna Pt.Bst) hd s (Sat14Rel.radF I.G P hd) R.c R.Cz h fun i => (Pt.PB i).gl)
              (hokRel I P ν
              hνM hνC lab S (Pt.Rc.R hna Pt.Bst) hd s (Sat14Rel.radF I.G P hd) R.c R.Cz
                  (Sat14Rel.measurable_radF I.G P hd) h fun i => (Pt.PB i).hgl))
                h cW Nk (EplS I.G P hd) ∧
    Sat13Rel.RowOk (relSkel21 I P ν hνM hνC lab hL S hS (Pt.Rc.R hna Pt.Bst) Pt.cell Pt.hcell
      (fun _ _ _ _
            => ())
          (fun _ _ _ _ _ => Pt.Rc.bin_eq hna Pt.Bst _ _) hd
          hE (relObjS I P ν hνM hνC lab S (Pt.Rc.R hna Pt.Bst) hd s (Sat14Rel.radF I.G P hd) R.c
              R.Cz) h
              (relObjS_hOK I P ν
            hνM hνC
              lab S (Pt.Rc.R hna Pt.Bst) hd s
          (Sat14Rel.radF I.G P hd) R.c R.Cz (Sat14Rel.measurable_radF I.G P hd) h) (mGb7 I.G P hd
              (K.KJ * Real.exp
              (-Cm)) lamB γ lamI εI Cret h jl) jl hKr
            hGs (measurableSet_partBad hL Gr hKr₂ R.hBxm) Pt.M (okRel I P ν hνM hνC lab S (Pt.Rc.R
              hna Pt.Bst) hd s (Sat14Rel.radF I.G P hd) R.c R.Cz h fun i => (Pt.PB i).gl)
              (hokRel I P ν
              hνM hνC lab S (Pt.Rc.R hna Pt.Bst) hd s (Sat14Rel.radF I.G P hd) R.c R.Cz
                  (Sat14Rel.measurable_radF I.G P hd) h fun i => (Pt.PB i).hgl))
                cW (EplS I.G P hd)

set_option maxHeartbeats 1600000 in
-- the terms of the grid are large
/-- **`StageRelIn24` from its remaining part** at fixed constants `K` and one block length `h`: the
budget, the partners, the late visits and the bounds of the source rows are proved -/
theorem RelRest.toStage (I : StratumInputs 𝔐 μ) (Fm : I.RelModelIn)
    {Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)} {p : ℕ} (P : PlaqueAtlas I.G Wf p)
    (ν : Measure (unitAreaLocus A)) [IsFiniteMeasure ν] (hνM : ν (μ.support)ᶜ = 0)
    (hνC : ∀ᵐ x ∂ν, ∀ q : I.G.Mt, I.G.pr q = x → I.G.comp q ∈ I.G.completeC)
    (lab : unitAreaLocus A → Measure (unitAreaLocus A)) (hL : LabelData ν lab)
    (S : Set (Measure (unitAreaLocus A))) (hS : MeasurableSet S) [Fact (ν (lab ⁻¹' S) ≠ 0)]
    (E : Set (unitAreaLocus A)) (K : DiscreteConstants) (Irt lamI lamJ γ bud : ℝ) (h s : ℕ)
    (εb : ℝ≥0∞) (εI Cret lamB Cm : ℝ) (RW : RelWalk I.G) (ΛR : ℝ) (HL : L114 RW ΛR)
    (BL : BaseLaw RW) (HA : RelTailsUp I.G.relCocycle (backwardClass BL.ρ) ΛR)
    (HU : ShearTailU I.G BL.ρ) {nP : ℕ}
    (PS : unitAreaLocus A → Matrix (Fin (I.G.V.N - 2)) (Fin nP) ℝ) (χ : ℝ)
    (HS : RelPrefixTail I.G PS BL.ρ χ)
    (hSK : S ⊆ {η | ¬ I.relStab η = I.G.V.K})
    (hSs : ∀ η ∈ S, Module.finrank ℝ (I.relStab η) = s)
    (hnP : nP = (I.G.V.N - 2) / 2) (hPSm : Measurable PS)
    (hPSi : ∀ x, Function.Injective (PS x).mulVec) (VP : Sat8Rel.VisitPrem RW BL PS)
    (hna : Sat7Rel.SecNoAtom P (stageMeas ν lab S)) (hp : p = 1 + s + (I.G.V.N - 2) / 2)
    (hd : K.d = I.G.V.dV) (hE : MeasurableSet E) (hq : 1 ≤ K.q) (hεb : εb < ENNReal.ofReal bud)
    {Kr : Set ((ℕ × P.𝒜) × (Fin p → ℝ))} {Gs : Set (unitAreaLocus A)}
    (hKr : MeasurableSet Kr) (hGs : MeasurableSet Gs) (hGsg : Gs ⊆ I.G.good)
    (hKl : ∀ᶠ N : ℕ in atTop, ∑ j ∈ Finset.Icc 1 N, stageMeas ν lab S
      (PlaqueAtlasT.earlyPt P j ⁻¹' Kr ∩ Gs)ᶜ ≤ N * ((ENNReal.ofReal bud - εb) / 6))
    {Cx Cy : ℝ} (hCx : 0 ≤ Cx) (hCy : 0 ≤ Cy) (hCb : ∀ j ω, PlaqueAtlasT.earlyPt P j ω ∈ Kr →
        eucl (coneMatK I.G P hd (PlaqueAtlasT.earlyPt P j ω).1 *ᵥ srcCone I.G P j ω) ≤ Cx ∧
        eucl (omK I.G hd *ᵥ rowCast I.G hd (labRow I.G P (PlaqueAtlasT.earlyPt P j ω).1)) ≤ Cy ∧
        eucl (rowCast I.G hd (labRow I.G P (PlaqueAtlasT.earlyPt P j ω).1)) ≤ Cy)
    (Pt : RelPatch I P ν hνM hνC lab S s hna ((ENNReal.ofReal bud - εb) / 6)) (Ti : PatchTies Pt PS)
    (P57 : Sat11Rel.Plane57 I.G PS) {εg : ℝ≥0∞} (Gr : Sat10Rel.StageGraph Fm ν lab S εg)
    (hGrl : stageMeas ν lab S
      {ω | Sat10Rel.labPM lab ω ∈ Gr.C ∧ (Sat10Rel.labPM lab ω, ω) ∈ Gr.Γg}ᶜ ≤ Pt.shareR bud εb / 3)
    {Kr₂ : Set ((ℕ × P.𝒜) × (Fin p → ℝ))} (hKr₂ : MeasurableSet Kr₂)
    (hK₂l : ∀ N : ℕ, ∑ j ∈ Finset.Icc 1 N, stageMeas ν lab S (PlaqueAtlasT.earlyPt P j ⁻¹' Kr₂)ᶜ ≤
      N * (Pt.shareR bud εb / 3))
    {cI : ℝ≥0∞} {cG aG RG : ℝ}
    {εS : ℝ≥0∞} {CS₀ Cl₀ : ℝ} {cW : ℝ} {Nk : ℕ} {Cy₂ : ℝ}
    (hCb₂ : ∀ y ∈ Kr₂, eucl (rowCast I.G hd (labRow I.G P y.1)) ≤ Cy₂) (hPt : Pt.PartOk)
    (hRO : Pt.RealOk PS P57.R cW) (hKm : p + 1 = K.m + 2)
    (hRad : ∀ ω ∈ Gs, Sat14Rel.RadOk I.G P hd ω) (hmd : K.m ≤ K.d)
    (hnum : Sat14Rel.RowNum K (max Cy Cy₂) h)
    (R : RelRest I Fm P ν hνM hνC lab hL S hS E K Irt lamI lamJ γ bud h s εb εI Cret lamB Cm
      RW ΛR HL BL HA HU PS χ HS hSK hSs hnP hPSm hPSi VP hna hp hd hE hKr hGs Pt Ti P57
      (Pt.shareR bud εb) (Pt.shareF bud εb) Gr hKr₂ Cx Cy Cy₂ cI cG aG RG εS CS₀ Cl₀ cW Nk)
    (hInc : ∀ jl N : ℕ, R.Inc jl N) (hGrid : ∀ jl : ℕ, R.Grid jl)
    (hCl₀ : 0 ≤ Cl₀) (hBLρ : BL.ρ = ν) (hχ : 2 ≤ I.G.V.N - 2 → χ < 0) (hgn : I.G.good.Nonempty)
    {εSb : ℝ≥0∞} (hεSb : (ν (lab ⁻¹' S))⁻¹ * εSb ≤ Pt.shareF bud εb / (Pt.M.Kp + 1) / 12)
    (hGrF : stageMeas ν lab S
      {ω | Sat10Rel.labPM lab ω ∈ Gr.C ∧ (Sat10Rel.labPM lab ω, ω) ∈ Gr.Γg}ᶜ ≤
        Pt.shareF bud εb / (Pt.M.Kp + 1) / 12)
    (hDec : Pt.DecOk PS Ti.Hc Ti.Kc)
    (hSrc : ∀ J : ℕ, BL.ρ (Sat11Com.SrcBd I.G PS Ti.Hc Ti.Kc CS₀ Cl₀ J)ᶜ ≤ εSb) :
    Nonempty (StageRelIn24 I Fm P ν hνM hνC lab hL S hS E K Irt lamI lamJ γ bud h s εb εI Cret lamB
      Cm
      RW ΛR HL BL HA HU PS χ HS hSK hSs hnP hPSm hPSi VP hna hp) := by
  -- the shares of the budget
  have hgap0 : (ENNReal.ofReal bud - εb) ≠ 0 := (tsub_pos_of_lt hεb).ne'
  have hgapt : (ENNReal.ofReal bud - εb) ≠ ⊤ := ENNReal.sub_ne_top ENNReal.ofReal_ne_top
  have h50 : (ENNReal.ofReal bud - εb) / 6 ≠ 0 := (ENNReal.div_pos hgap0 (by norm_num)).ne'
  have h5t : (ENNReal.ofReal bud - εb) / 6 ≠ ⊤ := ENNReal.div_ne_top hgapt (by norm_num)
  have hCDt : (∑ i, (Pt.PB i).Cdom) + 1 ≠ ⊤ := ENNReal.add_ne_top.2
    ⟨ENNReal.sum_ne_top.2 fun i _ => Pt.hCdom i, ENNReal.one_ne_top⟩
  have hεR : Pt.shareR bud εb ≠ 0 := (ENNReal.div_pos h50 hCDt).ne'
  have hRg : ∀ j ω, ω ∈ (stageCR P ν hνM hνC lab S (Pt.Rc.R hna Pt.Bst)).ι j ⁻¹'
      (stageCR P ν hνM hνC lab S (Pt.Rc.R hna Pt.Bst)).Rt →
      PlaqueAtlasT.earlyPt P j ω ∈ Pt.Rc.Rg := fun j ω h => h.2
  -- the late visits
  obtain ⟨jl₁, hjl₁⟩ := Sat10Rel.exists_late K h Cy R.Cz R.c
  obtain ⟨jl₂, hjl₂⟩ := Sat14Rel.exists_late_row K R.hC₀ (Crad := max Cy Cy₂)
    (hCy.trans (le_max_left _ _)) h (|1 + 4 * entrySum (omK I.G hd) * Cx * max Cy Cy₂|) cW
  -- the share of a patch
  obtain ⟨eF, heF⟩ : ∃ eF, eF = Pt.shareF bud εb / (Pt.M.Kp + 1) := ⟨_, rfl⟩
  have hKp1 : ((Pt.M.Kp : ℝ≥0∞) + 1) ≠ ⊤ := by finiteness
  have heF0 : eF ≠ 0 := heF ▸ (ENNReal.div_pos h50 hKp1).ne'
  have heFt : eF ≠ ⊤ := heF ▸ ENNReal.div_ne_top h5t (by simp)
  rw [← heF] at hεSb hGrF
  -- the constants of Lemma 11.6
  obtain ⟨k, hk⟩ : ∃ k : ℕ, k = Module.finrank ℝ I.G.V.K - s := ⟨_, rfl⟩
  have hB := Sat15Rel.cB_pos Ti.C₀
  obtain ⟨w, hw⟩ : ∃ w, w = ‖Sat6RelRankOne.formCLM (omK I.G hd)‖ := ⟨_, rfl⟩
  have hw0 : 0 ≤ w := hw ▸ ContinuousLinearMap.opNorm_nonneg _
  have hp0 := Sat15Rel.cPi_nonneg Ti.C₀ Cl₀
  have hp1 := Sat15Rel.cPi0_pos Ti.C₀ hw0
  obtain ⟨lamG, hlG0, hlamG⟩ : ∃ lamG : ℝ, 0 < lamG ∧ (2 ≤ I.G.V.N - 2 → lamG = -χ) := by
    by_cases h2 : 2 ≤ I.G.V.N - 2
    · exact ⟨-χ, neg_pos.2 (hχ h2), fun _ => rfl⟩
    · exact ⟨1, one_pos, fun h => absurd h h2⟩
  obtain ⟨L, hL2, hLl⟩ : ∃ L : ℕ, 2 ≤ L ∧ (3 / 2 : ℝ) + 2 < L * lamG := by
    obtain ⟨n, hn⟩ := exists_nat_gt ((3 / 2 + 2) / lamG)
    refine ⟨max 2 n, le_max_left _ _, (div_lt_iff₀ hlG0).1 (hn.trans_le ?_)⟩
    exact_mod_cast le_max_right 2 n
  obtain ⟨ε, hε0, hεl, hεL⟩ : ∃ ε : ℝ, 0 < ε ∧ ε / 2 < lamG ∧ 2 * ε * L < 1 := by
    have hL0 : (0 : ℝ) < 4 * ((L : ℝ) + 1) := by positivity
    refine ⟨min (1 / (4 * ((L : ℝ) + 1))) lamG, lt_min (by positivity) hlG0, ?_, ?_⟩
    · have := min_le_right (1 / (4 * ((L : ℝ) + 1))) lamG
      linarith
    · have h1 := (le_div_iff₀ hL0).1 (min_le_left (1 / (4 * ((L : ℝ) + 1))) lamG)
      have h2 : (0 : ℝ) < min (1 / (4 * ((L : ℝ) + 1))) lamG := lt_min (by positivity) hlG0
      nlinarith
  obtain ⟨c₂, hc₂, hc₂B⟩ : ∃ c₂ : ℝ, 0 < c₂ ∧ c₂ * Sat15Rel.cB Ti.C₀ ≤ 1 :=
    ⟨(Sat15Rel.cB Ti.C₀)⁻¹, inv_pos.2 hB, (inv_mul_cancel₀ hB.ne').le⟩
  obtain ⟨C₁, hC₁0, hC₁⟩ : ∃ C₁ : ℝ, 0 < C₁ ∧ 6 * c₂ * (k : ℝ) ≤ C₁ :=
    ⟨6 * c₂ * k + 1, by positivity, by linarith⟩
  obtain ⟨Ck, hCk0, hCk1, hCk2⟩ : ∃ Ck : ℝ, 0 < Ck ∧
      ((k : ℝ) + 1) * (1 + Sat15Rel.cPi Ti.C₀ Cl₀) ≤ Ck ∧
      ((k : ℝ) + 1) * max 1 (Sat15Rel.cPi0 Ti.C₀ w) ≤ Ck := by
    refine ⟨((k : ℝ) + 1) * (1 + Sat15Rel.cPi Ti.C₀ Cl₀ + Sat15Rel.cPi0 Ti.C₀ w), by positivity,
      ?_, ?_⟩
    · exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    · exact mul_le_mul_of_nonneg_left (max_le (by linarith) (by linarith)) (by positivity)
  have hCzM := R.hCzM
  have hCz1 := (le_max_left _ _).trans hCzM
  have hCz2 := (le_max_right _ _).trans hCzM
  have hStl : stageMeas ν lab S ≤ (ν (lab ⁻¹' S))⁻¹ • BL.ρ := hBLρ ▸ stageMeas_le ν
  have hCdt : (ν (lab ⁻¹' S))⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.2 (Fact.out : ν (lab ⁻¹' S) ≠ 0)
  obtain ⟨⟨u, hum, hu⟩, hRO₂⟩ := hRO
  have hκM : ∀ i N j, IsMarkovKernel (Pt.M.κp i N j) := fun i N j => inferInstance
  have hθu : ∀ i N j, ∀ᵐ ω ∂((stageMeas ν lab S).restrict (patchHs (Pt.M.ιp i) (Pt.M.Hcp i) j)),
      Pt.θp i j ((Pt.M.v i N j ω).2, u (Pt.cubeP i j ω)) = ω := fun i N j => by
    filter_upwards [ae_restrict_mem (Pt.M.measurableSet_A j i)] with ω hω
    have h1 : ((Pt.M.v i N j ω).2, u (Pt.cubeP i j ω)) = Pt.M.ιp i j ω :=
      Prod.ext rfl (hu i j ω)
    rw [h1]
    exact Pt.hθp i j ω hω
  have hθm : ∀ i j, Measurable fun x : Pt.M.𝒜p × (Fin (s + (I.G.V.N - 2) / 2 + 1) → ℝ) =>
      Pt.θp i j (x.1, u x.2) := fun i j =>
    (Pt.hθpm i j).comp (measurable_fst.prodMk (hum.comp measurable_snd))
  have hgdω : ∀ᵐ ω ∂(stageMeas ν lab S), ω ∈ I.G.good :=
    ae_stageMeas_of_ae ν (hBLρ ▸ VP.good)
  have hregω : ∀ j : ℕ, ∀ᵐ ω ∂(stageMeas ν lab S), SL2.aSL (-(j : ℝ)) • ω ∈ I.G.good := fun j =>
    hgdω.mono fun ω hω => (I.G.smul_mem_good_iff _ _).2 hω
  have hΦRm : ∀ i N j, Measurable (Rel24.PhiR
      (fun j => (stageCR P ν hνM hνC lab S (Pt.Rc.R hna Pt.Bst)).ι j ⁻¹'
        (stageCR P ν hνM hνC lab S (Pt.Rc.R hna Pt.Bst)).Rt) (Pt.M.Φp i) N j) := fun i =>
    Rel24.measurable_PhiR (fun j => (stageCR P ν hνM hνC lab S (Pt.Rc.R hna Pt.Bst)).hι j
      (stageCR P ν hνM hνC lab S (Pt.Rc.R hna Pt.Bst)).measurableSet_Rt) (Pt.M.hΦp i)
  have hBdm := Rel24.measurableSet_BadR (measurableSet_partBad (Kr₂ := Kr₂) (Bx := R.Bx) hL Gr hKr₂
    R.hBxm)
  set Tg : Set (unitAreaLocus A) :=
    {ω | Sat10Rel.labPM lab ω ∈ Gr.C ∧ (Sat10Rel.labPM lab ω, ω) ∈ Gr.Γg} with hTg
  have hTgm : MeasurableSet Tg := Gr.measurableSet hL.meas
  -- the parameter maps of the rows
  obtain ⟨hHm, hKm', M, Cx', hM0, hCx0, hDc⟩ := hDec
  have hgw : 0 ≤ 2 * ((K.d : ℝ) * K.d) * cW * Cx' := by
    have := R.hcW ▸ R.hc.le; positivity
  let bi : ∀ a, OrthonormalBasis (Fin (Module.finrank ℝ I.G.V.K - s)) ℝ
      (StageGraphObjs.relQ I.G P hd s a) := fun a =>
    (stdOrthonormalBasis ℝ (StageGraphObjs.relQ I.G P hd s a)).reindex
      (finCongr (StageGraphObjs.finrank_relQ I.G P hd s a))
  have hRP := fun i => Sat15Rel.exists_rowPar (pc := s + (I.G.V.N - 2) / 2) Fm P hd PS Ti.Hc Ti.Kc
    hPSm hHm hKm' (Pt.PB i).hgl (hθm i) Ti.hΛm M (2 * ((K.d : ℝ) * K.d) * cW * Cx') hM0 bi
  choose GMi hlbi hrwi using hRP
  -- the rows in the coordinates of the patch
  have hrows : ∀ i N j, Pt.Rc.j₀ ≤ j → ∀ᵐ q ∂(Pt.Ex i N j), q.1 ∈ Tg →
      Rel24.PhiR (fun j => (stageCR P ν hνM hνC lab S (Pt.Rc.R hna Pt.Bst)).ι j ⁻¹'
        (stageCR P ν hνM hνC lab S (Pt.Rc.R hna Pt.Bst)).Rt) (Pt.M.Φp i) N j q ∉
          Rel24.BadR (partBad P Gr Kr₂ R.Bx) →
      Sat15Rel.RowKnown I P Gr.C j ((Pt.PB i).gl (Pt.M.v i N j q.1).2) q.1
        ((Gr.model (GMi i)).lbl (Pt.M.v i N j q.1, q.2)) (Pt.cubeP i j q.1) ∧
      Sat15Rel.RowAsk I Fm s P hd PS Ti.Hc Ti.Kc (Gr.model (GMi i)) j
        ((Pt.PB i).gl (Pt.M.v i N j q.1).2) q.2 (bi _)
        (I.G.sec (SL2.aSL (-(j : ℝ)) • q.1))
        (Sat10Rel.cst I.G hd (Ti.xp i (Pt.M.v i N j q.1).2) + ∑ k, Pt.cubeP i j q.1 k •
          Sat10Rel.cst I.G hd (Ti.wp i (Pt.M.v i N j q.1).2 k))
        (Pt.M.v i N j q.1, q.2) (Pt.cubeP i j q.1) := by
    intro i N j hj
    have hlC : ∀ᵐ ω ∂((stageMeas ν lab S).restrict (patchHs (Pt.M.ιp i) (Pt.M.Hcp i) j)),
        Ti.Λb ((Pt.PB i).gl (Pt.M.ιp i j ω).1) = Sat10Rel.labPM lab ω := by
      filter_upwards [ae_restrict_mem (Pt.M.measurableSet_A j i),
        ae_restrict_of_ae (Ti.hΛO i j)] with ω h1 h2
      exact h2 ((Pt.PB i).hHO j h1)
    have hlC' := Sat10Rel.ae_compProd_fst ((Pt.M.κp i N j).comap (Pt.M.v i N j)
      (Pt.M.measurable_v (fun _ => measurable_const) i N j)) hlC
    have hgC' := Sat10Rel.ae_compProd_fst ((Pt.M.κp i N j).comap (Pt.M.v i N j)
      (Pt.M.measurable_v (fun _ => measurable_const) i N j)) (ae_restrict_of_ae
        (s := patchHs (Pt.M.ιp i) (Pt.M.Hcp i) j) (hregω j))
    have hθC' := Sat10Rel.ae_compProd_fst ((Pt.M.κp i N j).comap (Pt.M.v i N j)
      (Pt.M.measurable_v (fun _ => measurable_const) i N j)) (hθu i N j)
    filter_upwards [hDc i N j hj, hRO₂ i N j hj, hlC', hgC', hθC',
      Ti.events Pt hL.meas Gr Kr₂ R.Bx i N j hj] with q h1 h2 h3 hgd hθq h4 h5 h6
    have hRg' := hRg j q.1 (Rel24.notMem_BadR.1 h6).2
    obtain ⟨hcu, hreal⟩ := h2 hRg'
    obtain ⟨d1, d2, d3, d4⟩ := h1 hRg'
    have hg : q.1 ∈ goodAt I.G j := (P.earlyPt_mem_iff j q.1).1 h4.1.1.2
    have h8 : Sat11Rel.ptOf P (PlaqueAtlasT.earlyPt P j q.1) =
        I.G.sec (SL2.aSL (-(j : ℝ)) • q.1) := P.plaqueEv_earlyPt hg
    have hrr := hreal K hd hKm
    have hrl := hrr.pln
    have h9 := h4.2.1
    rw [h8] at h9
    have hx : ‖StageGraphObjs.mCLM (StageGraphObjs.relHm I.G P hd j
        (PlaqueAtlasT.earlyPt P j q.1).1 q.2) (Sat10Rel.cst I.G hd
          (I.G.dev (I.G.sec (SL2.aSL (-(j : ℝ)) • q.1))).1)‖ ≤
        2 * ((K.d : ℝ) * K.d) * cW * Cx' := by
      refine (hrr.gr _ ?_).trans (mul_le_mul_of_nonneg_left (d4 K hd).2 ?_)
      · rw [Sat14Rel.colSp_eq_map]
        exact ⟨_, hrl.fst_mem, rfl⟩
      · have := R.hcW ▸ R.hc.le; positivity
    have hfr : Module.finrank ℝ (StageGraphObjs.relQnat I.G P hd
        (PlaqueAtlasT.earlyPt P j q.1).1) = Module.finrank ℝ I.G.V.K - s := by
      have k1 := StageGraphObjs.finrank_relQnat I.G P hd (PlaqueAtlasT.earlyPt P j q.1).1
      have k2 := hrl.finrank_inf (hPSi _) hd
      omega
    have h7 := hrwi i (Gr.model (GMi i)) rfl rfl rfl rfl j (Pt.M.v i N j q.1, q.2)
      (Pt.cubeP i j q.1)
    simp only [hθq] at h7
    have hj1 : ((Pt.PB i).gl (Pt.M.v i N j q.1).2).1 = j := by rw [← h4.1.2]; rfl
    have hΛq : Ti.Λb ((Pt.PB i).gl (Pt.M.v i N j q.1).2) = Sat10Rel.labPM lab q.1 := h3
    rw [h4.1.2] at d1 hx hfr hrl
    have d4' := (d4 K hd).1
    rw [h4.1.2] at d4'
    have h7 := h7 hj1 hgd d2 hfr (by rw [hΛq]; exact d1) d4' hx
      (by
        refine le_trans (le_of_eq ?_) d3
        congr 2
        exact StageDiscV7.omK_apply I.G hd _ _)
    change Sat15Rel.RowAsk I Fm s P hd PS Ti.Hc Ti.Kc (Gr.model (GMi i)) j
      ((Pt.PB i).gl (Pt.M.v i N j q.1).2) q.2 (bi _) (I.G.sec (SL2.aSL (-(j : ℝ)) • q.1))
      (Sat10Rel.cst I.G hd (I.G.dev (I.G.sec (SL2.aSL (-(j : ℝ)) • q.1))).1)
      (Pt.M.v i N j q.1, q.2) (Pt.cubeP i j q.1) at h7
    refine ⟨⟨?_, hcu, hgd, hrl.2.2.2.1, hrl.row⟩, ?_⟩
    · show (GMi i).lbl _ ∈ Gr.C
      rw [hlbi]
      show Ti.Λb ((Pt.PB i).gl (Pt.M.ιp i j q.1).1) ∈ Gr.C
      rw [h3]; exact h5.1
    · rw [h9, map_add, map_sum] at h7
      simp only [map_smul] at h7
      exact h7
  -- Lemma 11.6 on each patch, rank at least two
  have hFc : ∀ h2 : 2 ≤ I.G.V.N - 2, ∀ i : Fin Pt.M.Kp, ∃ (mm : ℕ)
      (_ : relGraphM₀Q (StageRelV6.En K.d) (StageRelV6.En K.d)
        (StageRelV6.En (K.d - RelPins.iPpin (I.G.V.N - 2) I.G.V.r)) (Λn := ΛR) hc₂ hCk0 hC₁0.le hLl
          hε0.le hεL ≤ mm) (ζ : ℝ) (_ : 0 < ζ), ∃ J : ℕ, ∀ jl : ℕ, J ≤ jl →
      ∃ F : Sat14Rel.RelFcGeoL1 I Fm RW BL s P hd
        (stageMeas_ac ν hνM) (ae_stageMeas_of_ae ν hνC) (Pt.Rc.R hna Pt.Bst) (Sat14Rel.radF I.G P
            hd) R.c R.Cz h ΛR lamG ε (3 / 2)
        C₁ c₂ Ck L mm (max Pt.Rc.j₀ jl) (patchHs (Pt.M.ιp i) (Pt.M.Hcp i)) (Pt.M.v i)
        (Pt.M.measurable_v (fun _ => measurable_const) i) (Pt.M.κp i) (Pt.cubeP i) (Pt.PB i).gl
            eF
        (Rel24.PhiR (fun j => (stageCR P ν hνM hνC lab S (Pt.Rc.R hna Pt.Bst)).ι j ⁻¹'
          (stageCR P ν hνM hνC lab S (Pt.Rc.R hna Pt.Bst)).Rt)
          (Pt.M.Φp i)) (Rel24.BadR (partBad P Gr Kr₂ R.Bx)) (Gr.model (GMi i)) ζ (HL.ofEq rfl)
        (HA.ofEq rfl) HU PS χ HS
        (one_le_r_of_relStab_ne I ν lab S hSK Fact.out) hnP hPSm hPSi VP εSb CS₀ Cl₀
        Ti.C₀,
        F.P57 = P57 ∧ F.Vd.Hc = Ti.Hc ∧ F.Vd.Kc = Ti.Kc ∧ (∀ l, F.xr l = Sat10Rel.cst I.G hd
            (Ti.xp i l.1.2)) ∧
        (∀ l k, F.wr l k = Sat10Rel.cst I.G hd (Ti.wp i l.1.2 k)) ∧
        ∀ N j, F.Gsr N j ∩ {ω | PlaqueAtlasT.earlyPt P j ω ∈ Pt.Rc.Rg} ⊆ Pt.srcSet Gr j := by
    intro h2 i
    obtain rfl := hlamG h2
    obtain ⟨mm, hmm, ζ, hζ, J, hJ⟩ := Sat15Rel.exists_fcL1 (hκ := hκM i) (I := I) (Fm := Fm)
      (RW := RW) (BL := BL) (s := s) (P := P) (hd := hd) (ρ := stageMeas ν lab S)
      (hρM := stageMeas_ac ν hνM) (hρC := ae_stageMeas_of_ae ν hνC) (R := Pt.Rc.R hna Pt.Bst)
      (Rf := Sat14Rel.radF I.G P hd) (h := h) (H := patchHs (Pt.M.ιp i) (Pt.M.Hcp i))
      (labp := Pt.M.v i) (hlab := Pt.M.measurable_v (fun _ => measurable_const) i)
      (κp := Pt.M.κp i) (cube := Pt.cubeP i) (gl := (Pt.PB i).gl) (GM := Gr.model (GMi i))
      (HL := HL.ofEq rfl) (HA := HA.ofEq rfl) (HU := HU) (HS := HS)
      (hr := one_le_r_of_relStab_ne I ν lab S hSK Fact.out) (hnP := hnP) (hPSm := hPSm)
      (hPSi := hPSi) (VP := VP) (CS₀ := CS₀) h2 P57 hgn R.hc (hχ h2) hε0 hεl (by norm_num)
      (by norm_num : (3 / 2 : ℝ) < 2) hL2 hC₁0 hc₂B (hk ▸ hCk1) hCz1 heF0 heFt hCdt hStl hεSb
      Ti.hMt Ti.hcorr bi (fun l => Sat10Rel.cst I.G hd (Ti.xp i l.1.2))
      (fun l k => Sat10Rel.cst I.G hd (Ti.wp i l.1.2 k)) (fun j => Pt.hcubeP i j)
      (fun j x => Pt.θp i j (x.1, u x.2)) (hθm i) (hθu i)
      (fun j => ae_restrict_of_ae (hregω j)) (fun _ => Tg) (fun _ => hTgm) (fun _ => hGrF)
      (hΦRm i) hBdm (relGraphM₀Q (StageRelV6.En K.d) (StageRelV6.En K.d)
        (StageRelV6.En (K.d - RelPins.iPpin (I.G.V.N - 2) I.G.V.r)) (Λn := ΛR) hc₂ hCk0 hC₁0.le hLl
          hε0.le hεL)
    refine ⟨mm, hmm, ζ, hζ, J, fun jl hjl => ?_⟩
    obtain ⟨F, f1, f2, f3, f4, f5, f6⟩ := hJ (max Pt.Rc.j₀ jl) (hjl.trans (le_max_right _ _))
      fun N j hj => hrows i N j ((le_max_left _ _).trans hj)
    exact ⟨F, f1, f2, f3, fun l => congrFun f4 l, fun l k => congrFun (congrFun f5 l) k,
      fun N j ω hω => ⟨hω.2, by have := hω.1; rw [f6] at this; exact this⟩⟩
  -- rank one
  have hFc0 : ∀ hN : I.G.V.N = 2, ∀ i : Fin Pt.M.Kp, ∃ (mm : ℕ)
      (_ : relGraphM₀Q (StageRelV6.En K.d) (StageRelV6.En K.d)
        (StageRelV6.En (K.d - RelPins.iPpin (I.G.V.N - 2) I.G.V.r)) (Λn := ΛR) hc₂ hCk0 hC₁0.le hLl
          hε0.le hεL ≤ mm) (ζ : ℝ) (_ : 0 < ζ), ∃ J : ℕ, ∀ jl : ℕ, J ≤ jl →
      ∃ F : Sat14Rel.RelFcGeo1 I Fm P hd hN
        (Sat7Rel.dim_rankOne hp hN)
        (stageMeas_ac ν hνM) (ae_stageMeas_of_ae ν hνC) (Pt.Rc.R hna Pt.Bst) (Sat14Rel.radF I.G P
            hd) R.c R.Cz h (3 / 2)
        C₁ c₂ Ck mm (max Pt.Rc.j₀ jl) (patchHs (Pt.M.ιp i) (Pt.M.Hcp i)) (Pt.M.v i)
        (Pt.M.measurable_v (fun _ => measurable_const) i) (Pt.M.κp i) (Pt.cubeP i) (Pt.PB i).gl
            eF
        (Rel24.PhiR (fun j => (stageCR P ν hνM hνC lab S (Pt.Rc.R hna Pt.Bst)).ι j ⁻¹'
          (stageCR P ν hνM hνC lab S (Pt.Rc.R hna Pt.Bst)).Rt)
          (Pt.M.Φp i)) (Rel24.BadR (partBad P Gr Kr₂ R.Bx)) (Gr.model (GMi i)) ζ Ti.C₀,
        (∀ l, F.x₀ l = Sat10Rel.cst I.G hd (Ti.xp i l.1.2)) ∧
        (∀ l k, F.w l k = Sat10Rel.cst I.G hd (Ti.wp i l.1.2 k)) ∧
        ∀ N j, F.Gsr N j ∩ {ω | PlaqueAtlasT.earlyPt P j ω ∈ Pt.Rc.Rg} ⊆ Pt.srcSet Gr j := by
    intro hN i
    obtain ⟨mm, hmm, ζ, hζ, J, hJ⟩ := Sat15Rel.exists_fc1 (hκ := hκM i) (I := I) (Fm := Fm)
      (s := s) (P := P) (hd := hd) (hN := hN) (hp := Sat7Rel.dim_rankOne hp hN)
      (ρ := stageMeas ν lab S)
      (hρM := stageMeas_ac ν hνM) (hρC := ae_stageMeas_of_ae ν hνC) (R := Pt.Rc.R hna Pt.Bst)
      (Rf := Sat14Rel.radF I.G P hd) (h := h) (Dl := 3 / 2)
      (H := patchHs (Pt.M.ιp i) (Pt.M.Hcp i))
      (labp := Pt.M.v i) (hlab := Pt.M.measurable_v (fun _ => measurable_const) i)
      (κp := Pt.M.κp i) (cube := Pt.cubeP i) (gl := (Pt.PB i).gl) (GM := Gr.model (GMi i))
      (PS := PS) (C₁ := C₁) (c₂ := c₂) (Ck := Ck) hnP R.hc (hk ▸ hC₁) (by rw [← hk, ← hw]; exact
          hCk2) hCz2 heF0 heFt
      Ti.Hc Ti.Kc bi (fun l => Sat10Rel.cst I.G hd (Ti.xp i l.1.2))
      (fun l k => Sat10Rel.cst I.G hd (Ti.wp i l.1.2 k)) (fun j => Pt.hcubeP i j)
      (fun j x => Pt.θp i j (x.1, u x.2)) (hθm i) (hθu i)
      (fun _ => Tg) (fun _ => hTgm) (fun _ => hGrF)
      (hΦRm i) hBdm (relGraphM₀Q (StageRelV6.En K.d) (StageRelV6.En K.d)
        (StageRelV6.En (K.d - RelPins.iPpin (I.G.V.N - 2) I.G.V.r)) (Λn := ΛR) hc₂ hCk0 hC₁0.le hLl
          hε0.le hεL)
    refine ⟨mm, hmm, ζ, hζ, J, fun jl hjl => ?_⟩
    obtain ⟨F, f4, f5, f6⟩ := hJ (max Pt.Rc.j₀ jl) (hjl.trans (le_max_right _ _))
      fun N j hj => hrows i N j ((le_max_left _ _).trans hj)
    exact ⟨F, fun l => congrFun f4 l, fun l k => congrFun (congrFun f5 l) k,
      fun N j ω hω => ⟨hω.2, by have := hω.1; rw [f6] at this; exact this⟩⟩
  -- one late start for all patches
  choose mmL hmmL ζL hζL JL hJL using hFc
  choose mm0 hmm0 ζ0 hζ0 J0 hJ0 using hFc0
  obtain ⟨jF, hjF1, hjF0⟩ : ∃ jF, (∀ h2 i, JL h2 i ≤ jF) ∧
      ∀ hN i, J0 hN i ≤ jF := by
    by_cases h2 : 2 ≤ I.G.V.N - 2
    · refine ⟨Finset.univ.sup (JL h2), fun _ i => Finset.le_sup (Finset.mem_univ i),
        fun hN => by omega⟩
    · by_cases hN : I.G.V.N = 2
      · exact ⟨Finset.univ.sup (J0 hN), fun h => absurd h h2,
          fun _ i => Finset.le_sup (Finset.mem_univ i)⟩
      · exact ⟨0, fun h => absurd h h2, fun h => absurd h hN⟩
  refine ⟨{
      Bst := Pt.Bst
      𝒞 := Pt.𝒞
      c𝒞 := Pt.c𝒞
      m𝒞 := Pt.m𝒞
      s𝒞 := Pt.s𝒞
      cell := Pt.cell
      hcell := Pt.hcell
      M := Pt.M
      sb𝒜p := Pt.sb𝒜p
      θp := Pt.θp
      hθpm := Pt.hθpm
      hθp := Pt.hθp
      PB := Pt.PB
      cubeP := Pt.cubeP
      hcubeP := Pt.hcubeP
      hflatU := Pt.hflatU
      hglS := Pt.hglS
      Rc := Pt.Rc
      hd := hd
      hE := hE
      Kr := Kr
      hKr := hKr
      Gs := Gs
      hGs := hGs
      hGsg := hGsg
      εK := (ENNReal.ofReal bud - εb) / 6
      hKrL := hKl
      hq := hq
      εR := (ENNReal.ofReal bud - εb) / 6 / ((∑ i, (Pt.PB i).Cdom) + 1)
      hεR := pos_iff_ne_zero.2 hεR
      εunc := (ENNReal.ofReal bud - εb) / 6
      hunc := Pt.hunc
      εFp := fun _ => eF
      hbud := ?_
      Rf := (Sat14Rel.radF I.G P hd)
      hRf := (Sat14Rel.measurable_radF I.G P hd)
      c := R.c
      Cz := R.Cz
      hc := R.hc
      hCz := R.hCz
      Λn := ΛR
      hΛn := rfl
      ε := ε
      Dl := 3 / 2
      C₁ := C₁
      c₂ := c₂
      Ck := Ck
      L := L
      hc₂ := hc₂
      hCk := hCk0
      hC₁ := hC₁0.le
      lamG := lamG
      hlamG := hlamG
      hLl := hLl
      hε := hε0.le
      hεL := hεL
      hDl0 := fun _ => by norm_num
      Bad := partBad P Gr Kr₂ R.Bx
      hBadm := measurableSet_partBad hL Gr hKr₂ R.hBxm
      hBadj := ?_
      jl₀ := max jF (max jl₁ (max jl₂ Pt.Rc.j₀))
      FcP := fun h2 i => by
        have hlb := hlbi i
        refine ⟨Gr.model (GMi i), fun jl hjl => ?_⟩
        have hjl' := (le_max_left _ _).trans hjl
        obtain ⟨F₂, hP₂, hH₂, hK₂, hx₂, hw₂, hG₂⟩ := hJL h2 i jl ((hjF1 h2 i).trans hjl')
        have hκ : ∀ N j, IsMarkovKernel (Pt.M.κp i N j) := fun N j => inferInstance
        -- the pairs of the experiment are matched rows
        obtain ⟨F₀, -, hH₃, hK₃, hx₃, hw₃, hG₃⟩ := F₂.exists_geoL0 (hκ := hκ) R.hc.le
          (fun j => Pt.hcubeP i j) (fun j x => Pt.θp i j (x.1, u x.2))
          (fun j => (Pt.hθpm i j).comp (measurable_fst.prodMk (hum.comp measurable_snd)))
          (fun N j hj => by
            filter_upwards [ae_restrict_mem (Pt.M.measurableSet_A j i)] with ω hω
            have h1 : ((Pt.M.v i N j ω).2, u (Pt.cubeP i j ω)) = Pt.M.ιp i j ω :=
              Prod.ext rfl (hu i j ω)
            show Pt.θp i j ((Pt.M.v i N j ω).2, u (Pt.cubeP i j ω)) = ω
            rw [h1]
            exact Pt.hθp i j ω hω)
          (fun j => {ω | PlaqueAtlasT.earlyPt P j ω ∈ Pt.Rc.Rg})
          (fun j => PlaqueAtlasT.measurable_earlyPt P j Pt.Rc.hRg)
          (fun N j q _ hb => hRg j q.1 (Rel24.notMem_BadR.1 hb).2)
          (fun N j hj => by
            filter_upwards [hRO₂ i N j ((le_max_left _ _).trans hj),
              Ti.events Pt hL.meas Gr Kr₂ R.Bx i N j ((le_max_left _ _).trans hj),
              Ti.hbd i N j ((le_max_left _ _).trans hj),
              Ti.hch i N j ((le_max_left _ _).trans hj)] with q h1 h2 hb hc hq
            have h7 := hc hq K hd
            have h6 := hb hq K hd
            rw [h2.1.2, h2.2.1, map_add, map_sum] at h6
            simp only [map_smul] at h6
            have h3 := (h1 hq).2 K hd hKm
            have hg : q.1 ∈ goodAt I.G j := (P.earlyPt_mem_iff j q.1).1 h2.1.1.2
            have h4 : Sat11Rel.ptOf P (PlaqueAtlasT.earlyPt P j q.1) =
                I.G.sec (SL2.aSL (-(j : ℝ)) • q.1) := P.plaqueEv_earlyPt hg
            have h5 := h2.2.1
            rw [h4] at h5 h7
            rw [h2.1.2] at h7
            rw [h2.1.2, h5, map_add, map_sum] at h3
            rw [hP₂, hx₂, show F₂.wr ((Pt.M.v i N j q.1), q.2) = fun k =>
              Sat10Rel.cst I.G hd (Ti.wp i (Pt.M.v i N j q.1).2 k) from funext (hw₂ _)]
            simp only [map_smul] at h3
            rw [R.hcW]
            exact ⟨h3, h6, h7⟩)
        have hH₀ := hH₃.trans hH₂
        have hK₀ := hK₃.trans hK₂
        have hx₀ := fun l => (congrFun hx₃ l).trans (hx₂ l)
        have hw₀ := fun l k => (congrFun (congrFun hw₃ l) k).trans (hw₂ l k)
        have hG₀ := fun N j => (inter_subset_inter_left _ (congrFun (congrFun hG₃ N)
            j).subset).trans
          (hG₂ N j)
        obtain ⟨F, -, hH₁, hK₁, hx₁, hw₁, hG₁⟩ :=
          F₀.exists_geoL (hκ := hκ) hCl₀ (by rw [hH₀, hK₀]; exact hSrc)
        have hH := hH₁.trans hH₀
        have hK := hK₁.trans hK₀
        have hx := fun l => (congrFun hx₁ l).trans (hx₀ l)
        have hw := fun l k => (congrFun (congrFun hw₁ l) k).trans (hw₀ l k)
        have hG := fun N j => (inter_subset_inter_left _ (hG₁ N j)).trans (hG₀ N j)
        have ev := fun N j (hj : max Pt.Rc.j₀ jl ≤ j) =>
          Ti.events Pt hL.meas Gr Kr₂ R.Bx i N j ((le_max_left _ _).trans hj)
        refine ⟨mmL h2 i, hmmL h2 i, ζL h2 i, hζL h2 i, F, Sat11Rel.term_of_ties (hκ := hκ) F
            (Pt.M.Φp i) R.hc.le (Ti.hrp i)
          (fun N j hj => (ev N j hj).mono fun q hq => hq.1)
          (fun N j hj => (ev N j hj).mono fun q hq => ?_)
          (fun N j hj => Ti.hbox i N j ((le_max_left _ _).trans hj))
          (fun N j hj => (Ti.hΦeq i N j ((le_max_left _ _).trans hj)).mono fun q hq hs hb => ?_)
          (fun N j hj => (ev N j hj).mono fun q hq hs hb => ?_)
          (fun N j hj => (ev N j hj).mono fun q hq hs hb => ?_)⟩
        · rw [hq.2.1, map_add, map_sum, hx]
          simp only [map_smul, hw]
        · rw [hH, hK]; exact hq (hRg j q.1 (Rel24.notMem_BadR.1 hb).2)
        · have h1 := hq.2.2.1 (hG N j ⟨hs, hRg j q.1 (Rel24.notMem_BadR.1 hb).2⟩)
          rwa [← hlb (Pt.M.v i N j q.1, q.2)] at h1
        · have h1 := hq.2.2.2 (hG N j ⟨hs, hRg j q.1 (Rel24.notMem_BadR.1 hb).2⟩)
            (Rel24.notMem_BadR.1 hb).1
          rwa [← hlb (Pt.M.v i N j q.1, q.2)] at h1
      FcP0 := fun h2 i => by
        have hlb := hlbi i
        refine ⟨Gr.model (GMi i), fun jl hjl => ?_⟩
        have hjl' := (le_max_left _ _).trans hjl
        obtain ⟨F₂, hx₂, hw₂, hG₂⟩ := hJ0 h2 i jl ((hjF0 h2 i).trans hjl')
        have hκ : ∀ N j, IsMarkovKernel (Pt.M.κp i N j) := fun N j => inferInstance
        -- the pairs of the experiment are matched rows
        obtain ⟨F, hx₃, hw₃, hG₃⟩ := F₂.exists_geo0 (hκ := hκ) R.hc.le
          (fun j => Pt.hcubeP i j) hPSi (Rr := P57.R) (fun j x => Pt.θp i j (x.1, u x.2))
          (fun j => (Pt.hθpm i j).comp (measurable_fst.prodMk (hum.comp measurable_snd)))
          (fun N j hj => by
            filter_upwards [ae_restrict_mem (Pt.M.measurableSet_A j i)] with ω hω
            have h1 : ((Pt.M.v i N j ω).2, u (Pt.cubeP i j ω)) = Pt.M.ιp i j ω :=
              Prod.ext rfl (hu i j ω)
            show Pt.θp i j ((Pt.M.v i N j ω).2, u (Pt.cubeP i j ω)) = ω
            rw [h1]
            exact Pt.hθp i j ω hω)
          (fun j => {ω | PlaqueAtlasT.earlyPt P j ω ∈ Pt.Rc.Rg})
          (fun j => PlaqueAtlasT.measurable_earlyPt P j Pt.Rc.hRg)
          (fun N j q _ hb => hRg j q.1 (Rel24.notMem_BadR.1 hb).2)
          (fun N j hj => by
            filter_upwards [hRO₂ i N j ((le_max_left _ _).trans hj),
              Ti.events Pt hL.meas Gr Kr₂ R.Bx i N j ((le_max_left _ _).trans hj),
              Ti.hbd i N j ((le_max_left _ _).trans hj)] with q h1 h2 hb hq
            have h6 := hb hq K hd
            rw [h2.1.2, h2.2.1, map_add, map_sum] at h6
            simp only [map_smul] at h6
            have h3 := (h1 hq).2 K hd hKm
            have hg : q.1 ∈ goodAt I.G j := (P.earlyPt_mem_iff j q.1).1 h2.1.1.2
            have h4 : Sat11Rel.ptOf P (PlaqueAtlasT.earlyPt P j q.1) =
                I.G.sec (SL2.aSL (-(j : ℝ)) • q.1) := P.plaqueEv_earlyPt hg
            have h5 := h2.2.1
            rw [h4] at h5
            rw [h2.1.2, h5, map_add, map_sum] at h3
            rw [hx₂, show F₂.w ((Pt.M.v i N j q.1), q.2) = fun k =>
              Sat10Rel.cst I.G hd (Ti.wp i (Pt.M.v i N j q.1).2 k) from funext (hw₂ _)]
            simp only [map_smul] at h3
            rw [R.hcW]
            exact ⟨h3, h6⟩)
        have hx := fun l => (congrFun hx₃ l).trans (hx₂ l)
        have hw := fun l k => (congrFun (congrFun hw₃ l) k).trans (hw₂ l k)
        have hG := fun N j => (inter_subset_inter_left _ (congrFun (congrFun hG₃ N) j).subset).trans
          (hG₂ N j)
        have ev := fun N j (hj : max Pt.Rc.j₀ jl ≤ j) =>
          Ti.events Pt hL.meas Gr Kr₂ R.Bx i N j ((le_max_left _ _).trans hj)
        refine ⟨mm0 h2 i, hmm0 h2 i, ζ0 h2 i, hζ0 h2 i, F, Sat11Rel.term_of_ties0 F (Pt.M.Φp i)
            R.hc.le hnP PS Ti.Hc Ti.Kc (Ti.hrp i)
          (fun N j hj => (ev N j hj).mono fun q hq => hq.1)
          (fun N j hj => (ev N j hj).mono fun q hq => ?_)
          (fun N j hj => Ti.hbox i N j ((le_max_left _ _).trans hj))
          (fun N j hj => (Ti.hΦeq i N j ((le_max_left _ _).trans hj)).mono fun q hq hs hb =>
            hq (hRg j q.1 (Rel24.notMem_BadR.1 hb).2))
          (fun N j hj => (ev N j hj).mono fun q hq hs hb => ?_)
          (fun N j hj => (ev N j hj).mono fun q hq hs hb => ?_)⟩
        · rw [hq.2.1, map_add, map_sum, hx]
          simp only [map_smul, hw]
        · have h1 := hq.2.2.1 (hG N j ⟨hs, hRg j q.1 (Rel24.notMem_BadR.1 hb).2⟩)
          rwa [← hlb (Pt.M.v i N j q.1, q.2)] at h1
        · have h1 := hq.2.2.2 (hG N j ⟨hs, hRg j q.1 (Rel24.notMem_BadR.1 hb).2⟩)
            (Rel24.notMem_BadR.1 hb).1
          rwa [← hlb (Pt.M.v i N j q.1, q.2)] at h1
      hgrid := fun jl hjl =>
        have hj1 : jl₁ ≤ jl := (le_max_left _ _).trans ((le_max_right _ _).trans hjl)
        have hj2 : jl₂ ≤ jl := (le_max_left _ _).trans ((le_max_right _ _).trans
          ((le_max_right _ _).trans hjl))
        have hj3 : Pt.Rc.j₀ ≤ jl := (le_max_right _ _).trans ((le_max_right _ _).trans
          ((le_max_right _ _).trans hjl))
        let ⟨Kg, hn, hkC, hkR, hkB, hkI, hkz⟩ := (hGrid jl).2.2.1
        ⟨Kg.toPin (hGrid jl).1 (hGrid jl).2.1 R.haG R.hRG, hn, Sat13Rel.Rnear K Cx Cy R.Cz, Kg.Cp,
          Sat13Rel.Rnear_nonneg K hCx hCy R.hCz,
          fun N j T h6 h7 => Kg.hkeyc N j T h6 h7, Sat10Rel.nearSrc_of_grid I P ν hνM hνC lab hL S
            hS _ _ _ _ _ hd hE
          _ h _ jl _ hKr hGs _ _ _ _ hCx hCy hCb
          (fun j hj => hjl₁ j (hj1.trans hj))
          { hz := fun N j ω hω => (hkz N j ω hω).1
            Cnx := 1
            hCnx := zero_le_one
            hnx := fun N j ω h6 h7 => by
              show R.c * _ ≤ 1 * _ * Kg.r (Kg.key _)
              rw [(hkz N j ω ⟨h6, h7⟩).2, R.hcW, Sat13Rel.side, one_mul, Nat.cast_add, neg_add,
                Real.exp_add]
              refine le_of_eq ?_
              have e : Real.exp (h : ℝ) * Real.exp (-(h : ℝ)) = 1 := by
                rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
              calc _ = cW * Real.exp (-(j : ℝ)) * 1 := by rw [mul_one]
                _ = cW * Real.exp (-(j : ℝ)) * (Real.exp (h : ℝ) * Real.exp (-(h : ℝ))) := by rw [e]
                _ = _ := by ring
            hRn := le_rfl },
          fun N ζ j msg => (Pt.partner hPt hj3 N ζ j msg).mono fun a ha ω h1 h2 => (ha ω h1 h2).1,
          hInc jl,
          Pt.rowFrames hPt hj3 (R.hcW ▸ R.hc) hCy (fun j ω h1 => ⟨(hCb j ω h1).1, (hCb j ω h1).2.2⟩)
            (fun y hy => hCb₂ y (by
              by_contra hn
              exact hy (Or.inl fun h4 => hn h4.1))) hRad hmd hnum (hjl₂ jl hj2) R.hCm
            (hGrid jl).1 (hGrid jl).2.2.2, by
          have k1 := R.hBK
          have k2 := R.hCgap
          have k3 := R.hCrest
          have k4 : Sat13Rel.MsgCells.Brate K ≤ K.B := by
            unfold Sat13Rel.MsgCells.Brate
            linarith [(Nat.cast_nonneg (K.d * K.d) : (0 : ℝ) ≤ ((K.d * K.d : ℕ) : ℝ))]
          rw [← hkC, ← hkR, ← hn] at k2
          rw [← hkC, ← hn] at k3
          rw [← hn] at k1
          refine ⟨k1, ?_, k2, k3⟩
          show Kg.Bk + 2 * (Kg.nI : ℝ) ≤ K.B
          rw [hkB, hkI, Nat.cast_zero, mul_zero, add_zero]
          exact k4⟩
      }⟩
  · -- the loss of the partners
    filter_upwards [R.hBxj] with N hN
    set T := {ω | Sat10Rel.labPM lab ω ∈ Gr.C ∧ (Sat10Rel.labPM lab ω, ω) ∈ Gr.Γg} with hT
    have hTl : stageMeas ν lab S Tᶜ ≤ Pt.shareR bud εb / 3 := hGrl
    have hj : ∀ j, (stageMeas ν lab S).map (PlaqueAtlasT.earlyPt P j) (partBad P Gr Kr₂ R.Bx) ≤
        (stageMeas ν lab S (PlaqueAtlasT.earlyPt P j ⁻¹' Kr₂)ᶜ + Pt.shareR bud εb / 3) +
          (stageMeas ν lab S).map (PlaqueAtlasT.earlyPt P j) R.Bx := fun j =>
      (measure_union_le _ _).trans (add_le_add ((Sat10Rel.map_badSet_le P _
        (stageMeas_ac ν hνM) (ae_stageMeas_of_ae ν hνC) hKr₂ (Gr.measurableSet hL.meas) j).trans
          (by gcongr)) le_rfl)
    refine (Finset.sum_le_sum fun j _ => hj j).trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc,
      nsmul_eq_mul, Nat.add_sub_cancel]
    have h7 : (N : ℝ≥0∞) * Pt.shareR bud εb = N * (Pt.shareR bud εb / 3) + N * (Pt.shareR bud εb /
      3) + N * (Pt.shareR bud εb / 3) := by
      rw [← mul_add, ← mul_add, ENNReal.add_thirds]
    refine le_trans ?_ (le_of_eq h7.symm)
    exact add_le_add (add_le_add (hK₂l N) le_rfl) hN
  have h1 : (∑ i, (Pt.PB i).Cdom) * ((ENNReal.ofReal bud - εb) / 6 / ((∑ i, (Pt.PB i).Cdom) + 1)) ≤
    (ENNReal.ofReal bud - εb) / 6 := by
    calc (∑ i, (Pt.PB i).Cdom) * ((ENNReal.ofReal bud - εb) / 6 / ((∑ i, (Pt.PB i).Cdom) + 1)) ≤
      ((∑ i, (Pt.PB i).Cdom) + 1) * ((ENNReal.ofReal bud - εb) / 6 / ((∑ i, (Pt.PB i).Cdom) + 1))
        := by
          gcongr; exact le_self_add
      _ = (ENNReal.ofReal bud - εb) / 6 := ENNReal.mul_div_cancel (by simp) hCDt
  have h2 : ∑ _i : Fin Pt.M.Kp, eF ≤ (ENNReal.ofReal bud - εb) / 6 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, heF]
    calc (Pt.M.Kp : ℝ≥0∞) * (Pt.shareF bud εb / (Pt.M.Kp + 1)) ≤
        ((Pt.M.Kp : ℝ≥0∞) + 1) * (Pt.shareF bud εb / (Pt.M.Kp + 1)) := by
          gcongr; exact le_self_add
      _ = Pt.shareF bud εb := ENNReal.mul_div_cancel (by simp) hKp1
  obtain ⟨σ, hσ⟩ : ∃ σ, σ = (ENNReal.ofReal bud - εb) / 6 := ⟨_, rfl⟩
  have h0 : Pt.Rc.εG ≤ σ := by
    refine le_trans ?_ (Pt.hRcl.trans_eq hσ.symm)
    calc Pt.Rc.εG = 1 * Pt.Rc.εG := (one_mul _).symm
      _ ≤ 4 * Pt.Rc.εG := by gcongr; norm_num
  have h3 : εb + (σ + σ + σ + σ + σ) < ENNReal.ofReal bud := by
    have h4 : σ + σ + σ + σ + σ < ENNReal.ofReal bud - εb := by
      have h5 : σ + σ + σ + σ + σ + σ = ENNReal.ofReal bud - εb := by
        have : σ + σ + σ + σ + σ + σ = 6 * σ := by ring
        rw [this, hσ, ENNReal.mul_div_cancel (by norm_num) (by norm_num)]
      conv_rhs => rw [← h5]
      exact ENNReal.lt_add_right (by simp [hσ, h5t]) (hσ ▸ h50)
    calc εb + (σ + σ + σ + σ + σ) < εb + (ENNReal.ofReal bud - εb) :=
          (ENNReal.add_lt_add_iff_left (ne_top_of_lt hεb)).2 h4
      _ = ENNReal.ofReal bud := add_tsub_cancel_of_le hεb.le
  refine lt_of_le_of_lt ?_ h3
  change ((0 : ℝ≥0∞) + Pt.Rc.εG) + εb + (ENNReal.ofReal bud - εb) / 6 +
    (ENNReal.ofReal bud - εb) / 6 + (∑ i, (Pt.PB i).Cdom) *
    ((ENNReal.ofReal bud - εb) / 6 / ((∑ i, (Pt.PB i).Cdom) + 1)) +
    ∑ _i : Fin Pt.M.Kp, eF ≤ _
  have h0' := h0.trans_eq hσ
  calc _ ≤ ((0 : ℝ≥0∞) + (ENNReal.ofReal bud - εb) / 6) + εb + (ENNReal.ofReal bud - εb) / 6 +
        (ENNReal.ofReal bud - εb) / 6 + (ENNReal.ofReal bud - εb) / 6 +
            (ENNReal.ofReal bud - εb) / 6 := by gcongr
    _ = _ := by rw [hσ]; ring

/-- **The relative stage exists, in the order of the paper**, see the module docstring.  The loss
`ε_b < bud` of the good blocks is fixed first; `Φ` carries the conditions on the constants `K` and
the good blocks (in the clause `hgeomRel`: `K.m`, `K.B`, `K.q`, the bridge `Bg`) -/
theorem exists_relStage (I : StratumInputs 𝔐 μ) (Fm : I.RelModelIn)
    {Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)} {p : ℕ} (P : PlaqueAtlas I.G Wf p)
    (ν : Measure (unitAreaLocus A)) [IsFiniteMeasure ν] (hνM : ν (μ.support)ᶜ = 0)
    (hνC : ∀ᵐ x ∂ν, ∀ q : I.G.Mt, I.G.pr q = x → I.G.comp q ∈ I.G.completeC)
    (lab : unitAreaLocus A → Measure (unitAreaLocus A)) (hL : LabelData ν lab)
    (S : Set (Measure (unitAreaLocus A))) (hS : MeasurableSet S) [Fact (ν (lab ⁻¹' S) ≠ 0)]
    (E : Set (unitAreaLocus A)) (Irt lamI lamJ γ bud : ℝ) (s : ℕ)
    (εb : ℝ≥0∞) (lamB : ℝ) (RW : RelWalk I.G) (ΛR : ℝ) (HL : L114 RW ΛR)
    (BL : BaseLaw RW) (HA : RelTailsUp I.G.relCocycle (backwardClass BL.ρ) ΛR)
    (HU : ShearTailU I.G BL.ρ) {nP : ℕ}
    (PS : unitAreaLocus A → Matrix (Fin (I.G.V.N - 2)) (Fin nP) ℝ) (χ : ℝ)
    (HS : RelPrefixTail I.G PS BL.ρ χ)
    (hSK : S ⊆ {η | ¬ I.relStab η = I.G.V.K})
    (hSs : ∀ η ∈ S, Module.finrank ℝ (I.relStab η) = s)
    (hnP : nP = (I.G.V.N - 2) / 2) (hPSm : Measurable PS)
    (hPSi : ∀ x, Function.Injective (PS x).mulVec) (VP : Sat8Rel.VisitPrem RW BL PS)
    (hna : Sat7Rel.SecNoAtom P (stageMeas ν lab S)) (hp : p = 1 + s + (I.G.V.N - 2) / 2)
    [𝔐.CoverFacts] (hg : 2 ≤ g) (hκ : ∀ i, 1 ≤ κ i) (x₀ : unitAreaLocus A)
    [IsProbabilityMeasure ν] (hU : ∀ s : ℝ, ν.map (fun y => SL2.uSL s • y) = ν)
    (hlab : IsLabelling ν lab)
    (hret : ∀ ε : ℝ≥0∞, ε ≠ 0 → ∃ (Kr : Set ((ℕ × P.𝒜) × (Fin p → ℝ))) (L : Set I.G.Mt)
      (Gs : Set (unitAreaLocus A)), Sat10Rel.CptRet P Kr L ∧ L ⊆ interior (GeomAtlas.fdom I.G) ∧
      MeasurableSet Gs ∧ Gs ⊆ I.G.good ∧ (∃ C₀, IsCompact C₀ ∧ Gs ⊆ C₀) ∧
      ∀ᶠ N : ℕ in atTop, ∑ j ∈ Finset.Icc 1 N,
        stageMeas ν lab S (PlaqueAtlasT.earlyPt P j ⁻¹' Kr ∩ Gs)ᶜ ≤ N * ε)
    (hgen : ∀ᵐ z ∂ν, ∀ f : unitAreaLocus A →ᵇ ℝ, Tendsto (fun T : ℝ =>
      (∫ t in (0 : ℝ)..T, ∫ x, f (SL2.aSL (-t) • x) ∂(lab z)) / T) atTop (𝓝 (∫ x, f x ∂μ)))
    (hSe : ∀ η ∈ S, BackwardMoments.IsExceptional id μ η)
    (hsec : ∀ C : Set (unitAreaLocus A), IsCompact C → ∃ L : Set I.G.Mt, IsCompact L ∧
      ∀ x ∈ C, x ∈ μ.support → I.G.sec x ∈ L)
    (hpp : DiscreteBuilder.PlaqueProper P) (hνg : ∀ᵐ x ∂ν, x ∈ I.G.good)
    (hheight : ∀ N ∈ 𝔐.excludedLoci x₀, ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ j : ℕ,
      ∫⁻ y, 𝔐.height hg hκ N y ∂(ν.map fun y => SL2.aSL (-(j : ℝ)) • y) ≤ C)
    (hE : MeasurableSet E) (hεb : εb < ENNReal.ofReal bud) (P57 : Sat11Rel.Plane57 I.G PS)
    (Tr : Set (unitAreaLocus A)) (hTr : ∀ᵐ ω ∂(stageMeas ν lab S), ω ∈ Tr)
    (Tie : RelPatch I P ν hνM hνC lab S s hna ((ENNReal.ofReal bud - εb) / 6) → (P.𝒜 → ℕ) → ℝ →
      ℝ → ℕ → Prop)
    (Φ : (K : DiscreteConstants) → K.d = I.G.V.dV → (εI Cret Cm : ℝ) → Prop)
    (hΦm : ∀ K hd εI Cret Cm, Φ K hd εI Cret Cm → K.m = (I.G.V.N - 2) / 2 + s)
    (hdim : 1 + s + (I.G.V.N - 2) / 2 ≤ I.G.V.dV - 1)
    (hPO : ∀ Pt pidx δ cW Nk, Tie Pt pidx δ cW Nk → Pt.PartOk)
    (hRO : ∀ Pt pidx δ cW Nk, Tie Pt pidx δ cW Nk → Pt.RealOk PS P57.R cW)
    (hRad : ∀ (K : DiscreteConstants) (hd : K.d = I.G.V.dV), p + 1 = K.m + 2 → ∀ ω ∈ Tr,
      Sat14Rel.RadOk I.G P hd ω)
    (hBLρ : BL.ρ = ν) (hχ : 2 ≤ I.G.V.N - 2 → χ < 0)
    (hInc : ∀ (Kr : Set ((ℕ × P.𝒜) × (Fin p → ℝ))) (L : Set I.G.Mt) (Gs C₀ : Set (unitAreaLocus A))
      (hKr : Sat10Rel.CptRet P Kr L) (hGs : MeasurableSet Gs) (_ : Gs ⊆ I.G.good) (_ : Gs ⊆ C₀),
      IsCompact C₀ → ∃ cI : ℝ≥0∞, cI ≠ ⊤ ∧ ∀ (K : DiscreteConstants) (hd : K.d = I.G.V.dV) (h : ℕ)
        (εI Cret Cm : ℝ) (Pt : RelPatch I P ν hνM hνC lab S s hna ((ENNReal.ofReal bud - εb) / 6))
        (Ti : PatchTies Pt PS) (εR εF εg : ℝ≥0∞) (Gr : Sat10Rel.StageGraph Fm ν lab S εg)
        (Kr₂ : Set ((ℕ × P.𝒜) × (Fin p → ℝ))) (hKr₂ : MeasurableSet Kr₂) (Cx Cy Cy₂ cG aG RG : ℝ)
        (εS : ℝ≥0∞) (CS₀ Cl₀ : ℝ) (cW : ℝ) (Nk : ℕ)
        (R : RelRest I Fm P ν hνM hνC lab hL S hS E K Irt lamI lamJ γ bud h s εb εI Cret lamB Cm RW
            ΛR HL BL HA HU PS χ HS
        hSK hSs hnP hPSm hPSi VP hna hp hd hE hKr.meas hGs Pt Ti P57 εR εF Gr hKr₂ Cx Cy Cy₂ cI cG
            aG RG
          εS CS₀ Cl₀ cW Nk) (jl N : ℕ), R.Inc jl N)
    (hGrid : ∀ (Kr : Set ((ℕ × P.𝒜) × (Fin p → ℝ))) (L : Set I.G.Mt) (Gs C₀ : Set (unitAreaLocus A))
      (hKr : Sat12Rel.RegRet P Kr L) (hGs : MeasurableSet Gs) (_ : Gs ⊆ I.G.good) (_ : Gs ⊆ C₀),
      IsCompact C₀ → Gs ⊆ Tr → ∃ (cG aG RG δ : ℝ) (pidx : P.𝒜 → ℕ), 0 < aG ∧ 0 ≤
          RG ∧ 0 < δ ∧ Measurable pidx ∧
        (Set.range pidx).Finite ∧ ∀ (K : DiscreteConstants) (hd : K.d = I.G.V.dV) (h : ℕ)
        (εI Cret Cm : ℝ) (Pt : RelPatch I P ν hνM hνC lab S s hna ((ENNReal.ofReal bud - εb) / 6))
        (Ti : PatchTies Pt PS) (εR εF εg : ℝ≥0∞) (Gr : Sat10Rel.StageGraph Fm ν lab S εg)
        (Kr₂ : Set ((ℕ × P.𝒜) × (Fin p → ℝ))) (hKr₂ : MeasurableSet Kr₂) (Cx Cy Cy₂ : ℝ) (cI : ℝ≥0∞)
        (εS : ℝ≥0∞) (CS₀ Cl₀ : ℝ) (cW : ℝ) (Nk : ℕ)
        (R : RelRest I Fm P ν hνM hνC lab hL S hS E K Irt lamI lamJ γ bud h s εb εI Cret lamB Cm RW
          ΛR HL BL HA HU PS χ HS hSK hSs hnP hPSm hPSi VP hna hp hd hE hKr.cptRet.meas hGs Pt Ti P57
          εR εF Gr hKr₂ Cx Cy Cy₂ cI cG aG RG εS CS₀ Cl₀ cW Nk) (jl : ℕ), Tie Pt pidx δ cW Nk →
              R.Grid jl)
    (Hr : ∀ (Kr : Set ((ℕ × P.𝒜) × (Fin p → ℝ))) (L : Set I.G.Mt) (Gs : Set (unitAreaLocus A))
      (hKr : Sat12Rel.RegRet P Kr L) (hGs : MeasurableSet Gs) (_ : Gs ⊆ I.G.good) (Cx Cy : ℝ),
      0 ≤ Cx → 0 ≤ Cy →
      (∀ (K : DiscreteConstants) (hd : K.d = I.G.V.dV) (j : ℕ) ω,
        PlaqueAtlasT.earlyPt P j ω ∈ Kr →
        eucl (coneMatK I.G P hd (PlaqueAtlasT.earlyPt P j ω).1 *ᵥ srcCone I.G P j ω) ≤ Cx ∧
        eucl (omK I.G hd *ᵥ rowCast I.G hd (labRow I.G P (PlaqueAtlasT.earlyPt P j ω).1)) ≤ Cy ∧
        eucl (rowCast I.G hd (labRow I.G P (PlaqueAtlasT.earlyPt P j ω).1)) ≤ Cy) →
      ∀ cI : ℝ≥0∞, cI ≠ ⊤ → ∀ (cG aG RG δ : ℝ) (pidx : P.𝒜 → ℕ), 0 < aG → 0 ≤ RG → 0 < δ →
      Measurable pidx → (Set.range pidx).Finite →
      ∃ (Pt : RelPatch I P ν hνM hνC lab S s hna ((ENNReal.ofReal bud - εb) / 6))
        (cW : ℝ) (Nk : ℕ) (_ : Tie Pt pidx δ cW Nk) (Ti : PatchTies Pt PS)
        (_ : Pt.DecOk PS Ti.Hc Ti.Kc), ∃ εg εS : ℝ≥0∞,
            εg ≠ 0 ∧ εS ≠
          0 ∧
      ∀ (CS₀ Cl₀ : ℝ), 0 ≤ CS₀ → 0 ≤ Cl₀ → ∀ (Gr : Sat10Rel.StageGraph Fm ν lab S εg)
        (Kr₂ : Set ((ℕ × P.𝒜) × (Fin p → ℝ))) (L₂ : Set I.G.Mt)
        (hKr₂ : Sat10Rel.CptRet P Kr₂ L₂), (∀ N : ℕ, ∑ j ∈ Finset.Icc 1 N,
          stageMeas ν lab S (PlaqueAtlasT.earlyPt P j ⁻¹' Kr₂)ᶜ ≤ N * εg) →
      ∀ Cy₂ : ℝ, 0 ≤ Cy₂ → (∀ (K : DiscreteConstants) (hd : K.d = I.G.V.dV), ∀ y ∈ Kr₂,
        eucl (rowCast I.G hd (labRow I.G P y.1)) ≤ Cy₂) →
      ∃ (K : DiscreteConstants) (hd : K.d = I.G.V.dV) (εI Cret Cm : ℝ), 1 ≤ K.q ∧
        Φ K hd εI Cret Cm ∧ ∀ᶠ h : ℕ in atTop,
        Nonempty (RelRest I Fm P ν hνM hνC lab hL S hS E K Irt lamI lamJ γ bud h s εb εI Cret lamB
          Cm
      RW ΛR HL BL HA HU PS χ HS hSK hSs hnP hPSm hPSi VP hna hp hd hE hKr.cptRet.meas hGs Pt Ti P57
          (Pt.shareR bud εb) (Pt.shareF bud εb) Gr hKr₂.meas Cx Cy Cy₂ cI cG aG RG εS CS₀ Cl₀ cW
              Nk)) :
    ∃ (K : DiscreteConstants) (hd : K.d = I.G.V.dV) (εI Cret Cm : ℝ), Φ K hd εI Cret Cm ∧
      ∀ᶠ h : ℕ in atTop,
      Nonempty (StageRelIn24 I Fm P ν hνM hνC lab hL S hS E K Irt lamI lamJ γ bud h s εb εI Cret
        lamB Cm
      RW ΛR HL BL HA HU PS χ HS hSK hSs hnP hPSm hPSi VP hna hp) := by
  have hgap0 : ENNReal.ofReal bud - εb ≠ 0 := (tsub_pos_of_lt hεb).ne'
  have h50 : (ENNReal.ofReal bud - εb) / 6 ≠ 0 := (ENNReal.div_pos hgap0 (by norm_num)).ne'
  obtain ⟨Kr, L₁, Gs₀, hKc₀, hL₁f, hGs₀, hGsg₀, ⟨C₀, hC₀, hGsC₀⟩, hKl₀⟩ := hret _ h50
  have hKc := Sat12Rel.regRet_of_common hKc₀ hL₁f
  -- the sources with transported planes
  obtain ⟨Gs, hGs, hGsg, hGsC, hGsT, hKl⟩ : ∃ Gs, MeasurableSet Gs ∧ Gs ⊆ I.G.good ∧ Gs ⊆ C₀ ∧
      Gs ⊆ Tr ∧ ∀ᶠ N : ℕ in atTop, ∑ j ∈ Finset.Icc 1 N, stageMeas ν lab S
        (PlaqueAtlasT.earlyPt P j ⁻¹' Kr ∩ Gs)ᶜ ≤ N * ((ENNReal.ofReal bud - εb) / 6) := by
    set T₀ := toMeasurable (stageMeas ν lab S) Trᶜ with hT₀
    have h0 : stageMeas ν lab S T₀ = 0 := by
      rw [hT₀, measure_toMeasurable]; exact hTr
    refine ⟨Gs₀ \ T₀, hGs₀.diff (measurableSet_toMeasurable _ _), sdiff_subset.trans hGsg₀,
      sdiff_subset.trans hGsC₀, fun ω hω => by_contra fun h => hω.2 (subset_toMeasurable _ _ h),
      hKl₀.mono fun N hN => le_trans (Finset.sum_le_sum fun j _ => ?_) hN⟩
    have h1 : (PlaqueAtlasT.earlyPt P j ⁻¹' Kr ∩ (Gs₀ \ T₀))ᶜ ⊆
        (PlaqueAtlasT.earlyPt P j ⁻¹' Kr ∩ Gs₀)ᶜ ∪ T₀ := by
      intro ω hω
      by_cases h : ω ∈ T₀
      · exact Or.inr h
      · exact Or.inl fun h' => hω ⟨h'.1, h'.2, h⟩
    refine (measure_mono h1).trans ((measure_union_le _ _).trans ?_)
    rw [h0, add_zero]
  obtain ⟨Cx, Cy, hCx, hCy, hCb⟩ := hKc.cptRet.exists_bounds
  obtain ⟨cI, hcI, hI⟩ := hInc Kr L₁ Gs C₀ hKc.cptRet hGs hGsg hGsC hC₀
  obtain ⟨cG, aG, RG, δ, pidx, g1, g2, g3, g4, g5,
      hG⟩ := hGrid Kr L₁ Gs C₀ hKc hGs hGsg hGsC hC₀ hGsT
  obtain ⟨Pt, cW, Nk, hPc, Ti, hDec, εg, εS, hεg, hεS,
      HR⟩ := Hr Kr L₁ Gs hKc hGs hGsg Cx Cy hCx hCy hCb cI hcI cG
    aG RG δ
    pidx g1 g2 g3 g4 g5
  -- the constants of the splitting and of the lift slopes (tex 4747–4749, 4861)
  have hBLf : IsFiniteMeasure BL.ρ := by have := VP.prob; infer_instance
  have hKp1 : ((Pt.M.Kp : ℝ≥0∞) + 1) ≠ ⊤ := by finiteness
  have heF0 : Pt.shareF bud εb / (Pt.M.Kp + 1) / 12 ≠ 0 :=
    (ENNReal.div_pos (ENNReal.div_pos h50 hKp1).ne' (by norm_num)).ne'
  have hCdt : (ν (lab ⁻¹' S))⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.2 (Fact.out : ν (lab ⁻¹' S) ≠ 0)
  have hεS' : min εS (Pt.shareF bud εb / (Pt.M.Kp + 1) / 12 / (ν (lab ⁻¹' S))⁻¹) ≠ 0 :=
    (lt_min (pos_iff_ne_zero.2 hεS) (ENNReal.div_pos heF0 hCdt)).ne'
  obtain ⟨CS₀, Cl₀, hCS₀, hCl₀, hSrc⟩ := Sat11Com.exists_srcBd HS VP.HI VP.LT Ti.hMt hεS'
  have hεR : Pt.shareR bud εb ≠ 0 := (ENNReal.div_pos h50 (ENNReal.add_ne_top.2
    ⟨ENNReal.sum_ne_top.2 fun i _ => Pt.hCdom i, ENNReal.one_ne_top⟩)).ne'
  have hεR3 : Pt.shareR bud εb / 3 ≠ 0 := (ENNReal.div_pos hεR (by norm_num)).ne'
  have hεm : min εg (min (Pt.shareR bud εb / 3) (Pt.shareF bud εb / (Pt.M.Kp + 1) / 12)) ≠ 0 :=
    (lt_min (pos_iff_ne_zero.2 hεg) (lt_min (pos_iff_ne_zero.2 hεR3) (pos_iff_ne_zero.2 heF0))).ne'
  obtain ⟨Gr₀⟩ := Sat10Rel.exists_stageGraph Fm ν hU hνg hνC hlab hgen hS s hSe hSs hεm
  obtain ⟨Kr₂, L₂, hK₂c, hK₂l⟩ :=
    Sat10Rel.exists_cptRet hg hκ 𝔐 x₀ P hpp hsec ν hνM hνC hheight lab S hεm
  let Gr : Sat10Rel.StageGraph Fm ν lab S εg :=
    { Gr₀ with hloss := Gr₀.hloss.trans (min_le_left _ _) }
  obtain ⟨Cy₂, hCy₂, hCb₂⟩ := Sat14Rel.CptRet.exists_row_bound hK₂c
  obtain ⟨K, hd, εI, Cret, Cm, hq, hΦ, hev⟩ := HR CS₀ Cl₀ hCS₀ hCl₀ Gr Kr₂ L₂ hK₂c (fun N =>
    (hK₂l N).trans (by gcongr; exact min_le_left _ _)) Cy₂ hCy₂ hCb₂
  have hKm := hΦm _ _ _ _ _ hΦ
  have hC₀K : 0 < K.C₀ := by
    obtain ⟨h, ⟨R⟩⟩ := hev.exists
    exact R.hC₀
  refine ⟨K, hd, εI, Cret, Cm, hΦ, (hev.and (Sat14Rel.eventually_rowNum hC₀K
    (hCy.trans (le_max_left Cy Cy₂)))).mono ?_⟩
  rintro h ⟨⟨R⟩, hnum⟩
  exact RelRest.toStage I Fm P ν hνM hνC lab hL S hS E K Irt lamI lamJ γ bud h s εb εI Cret lamB Cm
      RW ΛR HL BL HA HU PS χ HS hSK hSs hnP hPSm hPSi VP hna hp
      hd hE hq hεb hKc.cptRet.meas hGs hGsg hKl hCx hCy (hCb K hd) Pt Ti P57 Gr
      (Gr₀.hloss.trans ((min_le_right _ _).trans (min_le_left _ _))) hK₂c.meas
      (fun N => (hK₂l N).trans (by gcongr; exact (min_le_right _ _).trans (min_le_left _ _)))
          (hCb₂ K hd)
      (hPO _ _ _ _ _ hPc) (hRO _ _ _ _ _ hPc) (by omega) (fun ω hω => hRad K hd (by omega) ω (hGsT
          hω)) (by omega) hnum R
      (fun jl N => hI _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ R jl N)
      (fun jl => hG _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ R jl hPc) hCl₀ hBLρ hχ
      (by
        obtain ⟨x, hx⟩ := hνg.exists
        exact ⟨x, hx⟩)
      ((mul_le_mul_right (min_le_right _ _) _).trans ENNReal.mul_div_le)
      (Gr₀.hloss.trans ((min_le_right _ _).trans (min_le_right _ _)))
      hDec
      (hSrc Ti.Hc Ti.Kc Ti.hcorr)

end RelStage24
end Rel24
end RationalBilliards
