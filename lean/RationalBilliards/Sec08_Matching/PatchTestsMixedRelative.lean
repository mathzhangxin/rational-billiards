/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec09_Counting.DiscreteSkeleton
import RationalBilliards.Sec07_Leaves.AtlasOfStage
import RationalBilliards.Sec05_Flags.PrefixRelativeRow
import RationalBilliards.Sec10_Mixed.GraphTestObjects

/-!
# The tests of the patches in the mixed and the relative case

The graph tests (10.4), (11.6) and the row test (10.5) of a patch, computed at the source ("All
spaces in these tests are computed at the source", tex 3331) and evaluated at the data of the patch
read with global labels (`MixRel22.patchTests`, `MixRel22.okRel`); the row of a good source is its
actual second row (`MixRel22.labRow_earlyPt_of_good`). Used for Propositions 10.3 and 11.1 (tex
4300–4960).
-/

open MeasureTheory Set Filter Matrix ProbabilityTheory
open scoped ENNReal NNReal MatrixGroups CompactlySupported Topology BoundedContinuousFunction

namespace RationalBilliards
namespace MixRel22
/-! ## 1. The tests of a patch, read through the global plaque label -/

section PatchTests

variable {𝒜p 𝒜 Pt ι : Type}

/-- **The data value of a patch read with global labels**: `(m, a_patch, a') ↦ (m, gl a_patch,
a')` ("Denote by `𝒜` the standard Borel space of plaque data `a`", tex 2894: the plaque datum is
intrinsic; `gl` identifies the label read in a patch with the global plaque label). -/
def lwP (gl : 𝒜p → 𝒜) (l : (ℤ × 𝒜p) × Pt) : (ℤ × 𝒜) × Pt := ((l.1.1, gl l.1.2), l.2)

lemma measurable_lwP [MeasurableSpace 𝒜p] [MeasurableSpace 𝒜] [MeasurableSpace Pt]
    {gl : 𝒜p → 𝒜} (hgl : Measurable gl) : Measurable (lwP (Pt := Pt) gl) :=
  ((measurable_fst.comp measurable_fst).prodMk
    (hgl.comp (measurable_snd.comp measurable_fst))).prodMk measurable_snd

/-- **The tests of the patch `i`** (D): the tests `OK` of the stage (Section 10.4, resp. the
forecasts (11.6)), computed at the source with the label read in the patch, transported to
global labels by `gl i` ("All spaces in these tests are computed at the source", tex 3331).  All
patches share one success set on their hits: where the label read in the patch is the global
label of the source (`hglS`), the test of the patch is the test of the stage. -/
def patchTests (OK : ℕ → (ℤ × 𝒜) × Pt → Prop) (gl : ι → 𝒜p → 𝒜) (i : ι) (j : ℕ)
    (l : (ℤ × 𝒜p) × Pt) : Prop :=
  OK j (lwP (gl i) l)

lemma measurableSet_patchTests [MeasurableSpace 𝒜p] [MeasurableSpace 𝒜] [MeasurableSpace Pt]
    {OK : ℕ → (ℤ × 𝒜) × Pt → Prop} {gl : ι → 𝒜p → 𝒜} (hOK : ∀ j, MeasurableSet {w | OK j w})
    (hgl : ∀ i, Measurable (gl i)) (i : ι) (j : ℕ) :
    MeasurableSet {l | patchTests OK gl i j l} :=
  measurable_lwP (hgl i) (hOK j)

end PatchTests

/-! ## 4. Flatness of the box patches, and the rows at good sources -/

section FlatV

open GeomAtlas PatchCharts DiscreteBuilder21 StratumSkel StageMixedV6

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} {A : X → ℝ}
  {Msg : Type} [MeasurableSpace (Dynamics.unitAreaLocus A)] {Pt : Type} [MeasurableSpace Pt]

/-- **At the zero depth the data revealed in a patch are its plaque label** (the matching integer
(8.4) of the patch vanishes, as `StageMixedV6.mj_W0` globally). -/
theorem v_W0 {Bst : ℝ} {Hs : ℕ → Set (Dynamics.unitAreaLocus A)}
    {msg : ℕ → ℕ → Dynamics.unitAreaLocus A → Msg}
    {lab : Dynamics.unitAreaLocus A → Measure (Dynamics.unitAreaLocus A)} {p : ℕ} {Y : Type}
    [MeasurableSpace Y] (M : PatchMsg (Pt := Pt) (W0 A) Bst Hs msg lab p Y) (i : Fin M.Kp)
    (N j : ℕ) : M.v i N j = fun ω => ((0 : ℤ), (M.ιp i j ω).1) := by
  funext ω
  simp [PatchMsg.v, patchV, mjOf, matchIdx, W0]

/-- **`FlatLaw` passes to a revealed datum enlarged by a constant** (`v ↦ (0, v)`). -/
theorem flatLaw_zero {Ω 𝒱 : Type} [MeasurableSpace Ω] [MeasurableSpace 𝒱] {d : ℕ}
    {ρ : Measure Ω} [SFinite ρ] {V : Ω → 𝒱} {Zc : Ω → Fin d → ℝ} (hV : Measurable V)
    (hZ : Measurable Zc) (h : FlatLaw ρ V Zc) :
    ρ.map (fun ω => (((0 : ℤ), V ω), Zc ω)) =
      (ρ.map fun ω => ((0 : ℤ), V ω)).prod (volume.restrict (Icc (0 : Fin d → ℝ) 1)) := by
  have hf : Measurable fun v : 𝒱 => ((0 : ℤ), v) := measurable_const.prodMk measurable_id
  have e1 : ρ.map (fun ω => (((0 : ℤ), V ω), Zc ω)) =
      (ρ.map fun ω => (V ω, Zc ω)).map (Prod.map (fun v : 𝒱 => ((0 : ℤ), v)) id) := by
    rw [Measure.map_map (hf.prodMap measurable_id) (hV.prodMk hZ)]; rfl
  have e2 : (ρ.map fun ω => ((0 : ℤ), V ω)) = (ρ.map V).map fun v : 𝒱 => ((0 : ℤ), v) := by
    rw [Measure.map_map hf hV]; rfl
  unfold FlatLaw at h
  rw [e1, h, e2, ← Measure.map_prod_map _ _ hf measurable_id, Measure.map_id]

end FlatV

/-! ## 5. The mixed stages -/

section MixStage

open StageChartsV2 StageForecastV3
open StageMixedV7 StageGraphObjs LabelMeas
open MixedForecast MixedCase StratumMixed MixedAssembly StageMixedV6
open Dynamics Moduli StratumCharts StageCodingV3 StageIncV3 StageLossV4
open StratumSkel StratumDisc StratumDisc2 ExperimentCore DiscreteAssembly StratumExp Thm18
  Thm18.StratumInputs Meas77 StageTestsV4 StageGoodBlocks StageDiscV7
open DiscreteBuilder
open DiscreteLoss PatchCharts DiscreteBuilder21

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)} {𝔐 : SurfaceModel g κ A}

/-- **The plaque row of a good source is its actual second row** (`stratum_rows`, with the
completeness of the plaque component read from the good locus: `PlaqueAtlas.hrd_ev`). -/
theorem labRow_earlyPt_of_good (G : Cover (g := g) (κ := κ) μ)
    {Wf : G.Cmp → Submodule ℝ (Fin (G.V.dV - 1) → ℝ)} {p : ℕ} (P : PlaqueAtlas G Wf p) {j : ℕ}
    {ω : unitAreaLocus A} (hg : ω ∈ goodAt G j) :
    labRow G P (PlaqueAtlasT.earlyPt P j ω).1 = (rows G j ω).2 := by
  have hc : P.cmp (PlaqueAtlasT.earlyPt P j ω).1.2 ∈ G.completeC := by
    have e : P.earlyPt j ω = P.rd (G.sec (SL2.aSL (-(j : ℝ)) • ω)) := by
      simp [StratumCharts.PlaqueAtlas.earlyPt, hg]
    show P.cmp (P.earlyPt j ω).1 ∈ G.completeC
    rw [e, (P.hrd_ev _ hg.2).1]
    exact hg.2
  exact (stratum_rows G P hg hc).2

end MixStage

/-! ## 6. The relative stages -/

section RelStage

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open Dynamics Moduli StratumCharts StageChartsV2 StageCodingV3 StageIncV3 StageLossV4
  StratumSkel StratumDisc StratumDisc2 ExperimentCore DiscreteAssembly StratumExp Thm18
  Thm18.StratumInputs Meas77 StageTestsV4 StageMixedV6 StageGoodBlocks StageDiscV7 StratumRel
  RelForecastTests RelDirections StageGraphObjs LabelMeas StageRelV6 StageRelV7
open RelFlat
open RelPrefix58
open RelCocyclePin CocyclePinS
open DiscreteLoss PatchCharts DiscreteBuilder21

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)} {𝔐 : SurfaceModel g κ A}

/-- the plaque component of the earlier point of a good source is complete
(`PlaqueAtlas.hrd_ev`) -/
theorem cmp_earlyPt_of_good (G : Cover (g := g) (κ := κ) μ)
    {Wf : G.Cmp → Submodule ℝ (Fin (G.V.dV - 1) → ℝ)} {p : ℕ} (P : PlaqueAtlas G Wf p) {j : ℕ}
    {ω : unitAreaLocus A} (hg : ω ∈ goodAt G j) :
    P.cmp (PlaqueAtlasT.earlyPt P j ω).1.2 ∈ G.completeC := by
  have e : P.earlyPt j ω = P.rd (G.sec (SL2.aSL (-(j : ℝ)) • ω)) := by
    simp [StratumCharts.PlaqueAtlas.earlyPt, hg]
  show P.cmp (P.earlyPt j ω).1 ∈ G.completeC
  rw [e, (P.hrd_ev _ hg.2).1]
  exact hg.2

/-- **The forecasts of the patches of a relative stage** (D): `patchTests` for the defined
forecasts (11.6) of `relObjS` (graph forecast and row forecast at the source), read through the
patch label maps `gl` ("All spaces in these tests are computed at the source", tex 3331). -/
noncomputable abbrev okRel (I : StratumInputs 𝔐 μ)
    {Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)} {p : ℕ} (P : PlaqueAtlas I.G Wf p)
    (ν : Measure (unitAreaLocus A)) [IsFiniteMeasure ν] (hνM : ν (μ.support)ᶜ = 0)
    (hνC : ∀ᵐ x ∂ν, ∀ q : I.G.Mt, I.G.pr q = x → I.G.comp q ∈ I.G.completeC)
    (lab : unitAreaLocus A → Measure (unitAreaLocus A)) (S : Set (Measure (unitAreaLocus A)))
    [Fact (ν (lab ⁻¹' S) ≠ 0)] {Bst : ℝ} (R : ChartRestV2 P (stageMeas ν lab S) (W0 A) Bst)
    {K : DiscreteConstants} (hd : K.d = I.G.V.dV) (s : ℕ)
    (Rf : ℕ × P.𝒜 → Matrix (Fin K.d) (Fin K.m) ℝ) (c Cz : ℝ) (h : ℕ) {Kp : ℕ} {𝒜p : Type}
    (gl : Fin Kp → 𝒜p → ℕ × P.𝒜) : Fin Kp → ℕ → (ℤ × 𝒜p) × (ℕ × P.𝒜) → Prop :=
  patchTests ((relObjS I P ν hνM hνC lab S R hd s Rf c Cz).OK h) gl

/-- measurability of the forecasts of the patches (`relObjS_hOK`, `gl` measurable) -/
theorem hokRel (I : StratumInputs 𝔐 μ)
    {Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)} {p : ℕ} (P : PlaqueAtlas I.G Wf p)
    (ν : Measure (unitAreaLocus A)) [IsFiniteMeasure ν] (hνM : ν (μ.support)ᶜ = 0)
    (hνC : ∀ᵐ x ∂ν, ∀ q : I.G.Mt, I.G.pr q = x → I.G.comp q ∈ I.G.completeC)
    (lab : unitAreaLocus A → Measure (unitAreaLocus A)) (S : Set (Measure (unitAreaLocus A)))
    [Fact (ν (lab ⁻¹' S) ≠ 0)] {Bst : ℝ} (R : ChartRestV2 P (stageMeas ν lab S) (W0 A) Bst)
    {K : DiscreteConstants} (hd : K.d = I.G.V.dV) (s : ℕ)
    (Rf : ℕ × P.𝒜 → Matrix (Fin K.d) (Fin K.m) ℝ) (c Cz : ℝ) (hRf : Measurable Rf) (h : ℕ)
    {Kp : ℕ} {𝒜p : Type} [MeasurableSpace 𝒜p] {gl : Fin Kp → 𝒜p → ℕ × P.𝒜}
    (hgl : ∀ i, Measurable (gl i)) :
    ∀ i j, MeasurableSet {l | okRel I P ν hνM hνC lab S R hd s Rf c Cz h gl i j l} :=
  measurableSet_patchTests (relObjS_hOK I P ν hνM hνC lab S R hd s Rf c Cz hRf h) hgl

end RelStage

end MixRel22
end RationalBilliards
