/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec07_Leaves.JointDisintegration
import RationalBilliards.Sec09_Counting.AbsoluteGraphTest
import RationalBilliards.Sec08_Matching.ExpansionOnPatch
import RationalBilliards.Sec08_Matching.LabelCode
import RationalBilliards.Sec09_Counting.RelativeTestTrivialQ
import RationalBilliards.Sec07_Leaves.EnlargedMeasuresNullSets
import RationalBilliards.Sec09_Counting.IncidencePerVisit
import RationalBilliards.Sec09_Counting.RowFramesTopDegree
import RationalBilliards.Sec09_Counting.MessageOfPatch
import RationalBilliards.Sec07_Leaves.L717_CentredCoordinates

/-!
# The discrete experiment of a stage

The experiment of Proposition 9.8 at a stage from the charts, cells and bins of Sections 8.1 and
8.4 (tex 2845–2925, 3157–3300), Definition 9.1 (tex 3593–3618) and the counting paragraph (tex
3680–3691): the patch experiments combined (`StageRestGB24.exists_patchCore`), the experiment
(`StageRestGB24.experiment`), and experiments for all large block lengths `h` in the order of
choices of tex 4053–4066 (`eventually_experiment24`).
-/

open MeasureTheory Set Filter Matrix ProbabilityTheory Metric
open scoped ENNReal NNReal MatrixGroups CompactlySupported Topology BoundedContinuousFunction

namespace RationalBilliards
namespace DiscreteBuilder24

open ExperimentCore DiscreteAssembly DiscreteLoss StratumDisc StratumSkel PatchCharts
  StageChartsV2

/-! ## 1. The coding with the label side information restricted to a conull set -/

section CodingAE

open Dynamics Moduli Thm18 StratumSkel StratumDisc StratumDisc2 StratumCharts ExperimentCore
  DiscreteAssembly StageChartsV2 StageCodingV3

variable {Z : Type} [MeasurableSpace Z]

/-- **the label kernel, cut down to the labels that do not charge `G₀ᶜ`** (`labC` with the labels
charging the exceptional set removed; equal to `lab` almost surely when `ν(G₀ᶜ) = 0`) -/
noncomputable def labCG (lab : Z → Measure Z) (G₀ : Set Z) (z : Z) : Measure Z := by
  classical
  exact if lab z G₀ᶜ = 0 then labC lab z else 0

lemma labC_le (lab : Z → Measure Z) (z : Z) : labC lab z ≤ lab z := by
  classical
  unfold labC
  split_ifs
  · exact le_rfl
  · exact Measure.zero_le _

/-- the cut-down label of `z` is carried by the points with label `lab z` in `G₀` -/
lemma ae_labCG_mem (lab : Z → Measure Z) (G₀ : Set Z) (z : Z) :
    ∀ᵐ w ∂(labCG lab G₀ z), w ∈ {w | lab w = lab z} ∩ G₀ := by
  classical
  unfold labCG
  split_ifs with h
  · have h0 : labC lab z G₀ᶜ = 0 := le_antisymm ((labC_le lab z G₀ᶜ).trans h.le) zero_le
    filter_upwards [ae_labC_mem lab z, measure_eq_zero_iff_ae_notMem.1 h0] with w h1 h2
    exact ⟨h1, not_not.1 h2⟩
  · simp

/-- if `ν(G₀ᶜ) = 0` then almost every label does not charge `G₀ᶜ` (`ν = ∫ lab dν`) -/
lemma ae_lab_compl_eq_zero {ν : Measure Z} {lab : Z → Measure Z} (hL : LabelData ν lab)
    {G₀ : Set Z} (hG₀ : MeasurableSet G₀) (hν : ν G₀ᶜ = 0) : ∀ᵐ z ∂ν, lab z G₀ᶜ = 0 := by
  have h := hν
  rw [hL.bind, Measure.bind_apply hG₀.compl hL.meas.aemeasurable] at h
  exact (lintegral_eq_zero_iff ((Measure.measurable_coe hG₀.compl).comp hL.meas)).1 h

lemma labC_ae_eq_labCG (ν : Measure Z) {lab : Z → Measure Z} (hL : LabelData ν lab)
    {S : Set (Measure Z)} {G₀ : Set Z} (hG₀ : MeasurableSet G₀) (hν : ν G₀ᶜ = 0) :
    labC lab =ᵐ[stageMeas ν lab S] labCG lab G₀ := by
  classical
  refine ae_stageMeas_of_ae ν ?_
  filter_upwards [ae_lab_compl_eq_zero hL hG₀ hν] with z hz
  simp only [labCG, hz, ↓reduceIte]

lemma aemeasurable_labCG (ν : Measure Z) {lab : Z → Measure Z} (hL : LabelData ν lab)
    {S : Set (Measure Z)} {G₀ : Set Z} (hG₀ : MeasurableSet G₀) (hν : ν G₀ᶜ = 0) :
    AEMeasurable (labCG lab G₀) (stageMeas ν lab S) :=
  (aemeasurable_labC ν hL.meas hL.atom).congr (labC_ae_eq_labCG ν hL hG₀ hν)

/-- **the ergodic decomposition with the cut-down labels** (as `stageMeas_eq_bind`) -/
theorem stageMeas_eq_bind_labCG (ν : Measure Z) {lab : Z → Measure Z} (hL : LabelData ν lab)
    {S : Set (Measure Z)} (hS : MeasurableSet S) {G₀ : Set Z} (hG₀ : MeasurableSet G₀)
    (hν : ν G₀ᶜ = 0) : stageMeas ν lab S = (stageMeas ν lab S).bind (labCG lab G₀) :=
  (stageMeas_eq_bind ν hL.meas hL.bind hL.atom hS).trans
    (Measure.bind_congr_right (labC_ae_eq_labCG ν hL hG₀ hν))

end CodingAE

section CodingAEStage

open Dynamics Moduli Thm18 StratumSkel StratumDisc StratumDisc2 StratumCharts ExperimentCore
  DiscreteAssembly StageChartsV2 StageCodingV3

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)}

variable (G : Cover (g := g) (κ := κ) μ) {W : ℕ → unitAreaLocus A → ℝ} {Bst : ℝ}
  {𝒞 : Type} [Countable 𝒞] [MeasurableSpace 𝒞] [MeasurableSingletonClass 𝒞]
  {K : DiscreteConstants} (hd : K.d = G.V.dV)
  (ν : Measure (unitAreaLocus A)) [IsFiniteMeasure ν]
  {lab : unitAreaLocus A → Measure (unitAreaLocus A)} (hL : LabelData ν lab)
  {S : Set (Measure (unitAreaLocus A))} (hS : MeasurableSet S) [Fact (ν (lab ⁻¹' S) ≠ 0)]
  (D : ChartsR (stageMeas ν lab S) W Bst)
  (cell : ℕ → ℕ → ℤ → D.𝒜 × D.Xs → 𝒞) (hcell : ∀ N j m, Measurable (cell N j m))
  {G₀ : Set (unitAreaLocus A)} (hG₀ : MeasurableSet G₀) (hνG₀ : ν G₀ᶜ = 0)
  {E : Set (unitAreaLocus A)} (hE : MeasurableSet E)

variable {Kc : Set (D.𝒜 × D.Xs)} (hKc : MeasurableSet Kc) {Gs : Set (unitAreaLocus A)}
  (hGs : MeasurableSet Gs)

/-- **The pinned coding of Definition 9.1, without a kernel of the global labels**: the messages,
outcomes, matrices and rows of `StageCodingV3.codingOf`, with the label side information
`Lab ζ = {w | lab w = lab ζ} ∩ G₀` and the conditional measures `labCG lab G₀` (the labels cut down
to `G₀`, equal to the labels almost surely since `ν(G₀ᶜ) = 0`), and the retained sources
`Ret = H_j ∩ {u > 0}` of `ChartsR.toSkeleton`.  Success indicator and kernel are zero: the skeleton
of the stage takes them from the patches (`skel24`, `DiscreteBuilder21.PatchMsg`; "Fix `j`, `N` and
one chart patch", tex 2887), and the bins are decoded there from the message (tex 3687–3689).
`hρ`, `hρc`, `hLab` are proved (`stageMeas_eq_bind_labCG`, `aemeasurable_labCG`, `ae_labCG_mem`).
-/
noncomputable def skelBase : Skeleton K (stageMeas ν lab S E).toReal where
  X := unitAreaLocus A
  ρ := stageMeas ν lab S
  Ξ := unitAreaLocus A
  P := stageMeas ν lab S
  hP := prob_le_one
  ρc := labCG lab G₀
  hρc := aemeasurable_labCG ν hL hG₀ hνG₀
  hρ := stageMeas_eq_bind_labCG ν hL hS hG₀ hνG₀
  Lab ζ := {w | lab w = lab ζ} ∩ G₀
  hLab ζ := ae_labCG_mem lab G₀ ζ
  E := E
  hE := hE
  hpE := rfl
  s := fun _ _ _ => 0
  hs := fun _ _ => measurable_const
  hs01 := fun _ _ _ => ⟨le_rfl, zero_le_one⟩
  Ret := fun N j => D.Hs j ∩ {ω | 0 < D.uOf Kc Gs N j ω}
  hRet := fun N j => (D.measurableSet_Hs j).inter
    (measurableSet_lt measurable_const (D.measurable_uOf hKc hGs N j))
  hsRet := fun _ _ _ h => absurd h (lt_irrefl _)
  Msg := ℤ × 𝒞
  O := FlatT G × (ℤ × 𝒞)
  𝒯 := FlatT G
  msg := msgS D cell
  out N j j' ω := (flatOf G (γint G j j' ω)⁻¹, msgS D cell N j' ω)
  init N j ω := (flatOf G (γret G j ω)⁻¹, msgS D cell N j ω)
  msgOf := Prod.snd
  mat := Prod.fst
  retMat j ω := flatOf G (γret G j ω)⁻¹
  hout N _ j' := (measurable_flat_deck G _ _ fun γ => flatOf G γ⁻¹).prodMk
    (measurable_msgS D cell hcell N j')
  hinit N j := (measurable_flat_deck G _ _ fun γ => flatOf G γ⁻¹).prodMk
    (measurable_msgS D cell hcell N j)
  hretm _ := measurable_flat_deck G _ _ fun γ => flatOf G γ⁻¹
  hmsg_out _ _ _ _ _ := rfl
  hmsg_init _ _ _ _ := rfl
  hret_init _ _ _ _ := rfl
  Pt := D.𝒜
  κ := fun _ _ _ _ => 0
  hκ := fun _ _ _ _ => by simp
  Suc := fun _ _ _ => ∅
  hSuc := fun _ _ _ => MeasurableSet.empty
  hs_le := fun _ _ _ _ _ => by simp
  A o := flatCast G hd o.1
  y _ j ω := rowCast G hd (rows G j ω).2

/-- the field `hret_out` of `ChartGrid` for `skelBase` (deck cocycle, as `pinnedSkel_hret_out`) -/
theorem skelBase_hret_out : ∀ N j j', ∀ ω ∈
    (skelBase G hd ν hL hS D cell hcell hG₀ hνG₀ hE hKc hGs).Ret N j ∩
      (skelBase G hd ν hL hS D cell hcell hG₀ hνG₀ hE hKc hGs).Ret N j',
    (skelBase G hd ν hL hS D cell hcell hG₀ hνG₀ hE hKc hGs).retMat j' ω =
      (skelBase G hd ν hL hS D cell hcell hG₀ hνG₀ hE hKc hGs).retMat j ω *
        (skelBase G hd ν hL hS D cell hcell hG₀ hνG₀ hE hKc hGs).mat
          ((skelBase G hd ν hL hS D cell hcell hG₀ hνG₀ hE hKc hGs).out N j j' ω) := by
  intro N j j' ω _
  show flatOf G (γret G j' ω)⁻¹ = flatOf G (γret G j ω)⁻¹ * flatOf G (γint G j j' ω)⁻¹
  rw [← map_mul, ← _root_.mul_inv_rev, γret_cocycle G j j' ω]

/-- the field `hout_code` of `ChartGrid` for `skelBase` (as `codingOf_hout_code`) -/
theorem skelBase_hout_code
    (o o' : (skelBase G hd ν hL hS D cell hcell hG₀ hνG₀ hE hKc hGs).O)
    (hA : (skelBase G hd ν hL hS D cell hcell hG₀ hνG₀ hE hKc hGs).A o =
      (skelBase G hd ν hL hS D cell hcell hG₀ hνG₀ hE hKc hGs).A o')
    (hm : (skelBase G hd ν hL hS D cell hcell hG₀ hνG₀ hE hKc hGs).msgOf o =
      (skelBase G hd ν hL hS D cell hcell hG₀ hνG₀ hE hKc hGs).msgOf o') : o = o' := by
  obtain ⟨t, μ₁⟩ := o
  obtain ⟨t', μ₂⟩ := o'
  have h1 : t.mat⁻¹ = t'.mat⁻¹ := (Matrix.reindex _ _).injective hA
  have h2 : t = t' := FlatT.ext_mat G (by rw [← FlatT.mat_inv_inv G t, h1, FlatT.mat_inv_inv])
  change μ₁ = μ₂ at hm
  rw [h2, hm]

end CodingAEStage

/-! ## 2. The stage: labels carried by the plaque data, the skeleton and the grid -/

section Stage

open Dynamics Moduli StratumCharts StageChartsV2 StageCodingV3 StageIncV3
open StratumDisc2 StratumExp Thm18 Thm18.StratumInputs Meas77 StageLossV4 StageForecastV3
  StageTestsV4 StageGoodBlocks StageDiscV7 WitnessLimits DiscreteBuilder GridAtStage
open Thm18.CanonData DiscreteBuilder21 DiscreteBuilder22 DiscreteBuilder23 ChartRestStage Sat10Len

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)} {𝔐 : SurfaceModel g κ A}

section Labels

variable {G : Cover (g := g) (κ := κ) μ} {Wf : G.Cmp → Submodule ℝ (Fin (G.V.dV - 1) → ℝ)}
  {p : ℕ}

/-- the sources at which, at some hit, the label carried by the plaque datum is not the label of
the source -/
def lblBad (P : PlaqueAtlas G Wf p) (C : CodeIn P)
    (lab : unitAreaLocus A → Measure (unitAreaLocus A)) : Set (unitAreaLocus A) :=
  {ω | ¬ ∀ j, PlaqueAtlasT.earlyPt P j ω ∈ PlaqueAtlasT.hitReg P j →
    C.lblR (PlaqueAtlasT.earlyPt P j ω).1 = lab ω}

/-- **the conull measurable set of sources at which the carried labels are the labels of the
source** (the complement of a measurable hull of `lblBad`) -/
noncomputable def lblG0 (ν : Measure (unitAreaLocus A)) (P : PlaqueAtlas G Wf p) (C : CodeIn P)
    (lab : unitAreaLocus A → Measure (unitAreaLocus A)) : Set (unitAreaLocus A) :=
  (toMeasurable ν (lblBad P C lab))ᶜ

lemma measurableSet_lblG0 (ν : Measure (unitAreaLocus A)) (P : PlaqueAtlas G Wf p)
    (C : CodeIn P) (lab : unitAreaLocus A → Measure (unitAreaLocus A)) :
    MeasurableSet (lblG0 ν P C lab) :=
  (measurableSet_toMeasurable _ _).compl

lemma lblG0_compl_null {ν : Measure (unitAreaLocus A)} {P : PlaqueAtlas G Wf p} {C : CodeIn P}
    {lab : unitAreaLocus A → Measure (unitAreaLocus A)}
    (hlblS : ∀ᵐ ω ∂ν, ∀ j, PlaqueAtlasT.earlyPt P j ω ∈ PlaqueAtlasT.hitReg P j →
      C.lblR (PlaqueAtlasT.earlyPt P j ω).1 = lab ω) :
    ν (lblG0 ν P C lab)ᶜ = 0 := by
  rw [lblG0, compl_compl, measure_toMeasurable]
  exact ae_iff.1 hlblS

lemma lblR_of_mem_lblG0 {ν : Measure (unitAreaLocus A)} {P : PlaqueAtlas G Wf p}
    {C : CodeIn P} {lab : unitAreaLocus A → Measure (unitAreaLocus A)} {ω : unitAreaLocus A}
    (hω : ω ∈ lblG0 ν P C lab) (j : ℕ)
    (hj : PlaqueAtlasT.earlyPt P j ω ∈ PlaqueAtlasT.hitReg P j) :
    C.lblR (PlaqueAtlasT.earlyPt P j ω).1 = lab ω := by
  by_contra h
  exact hω (subset_toMeasurable ν _ fun h' => h (h' j hj))

/-- **`hlblS` almost surely for an atlas with labels**, from the equivariance of the labelling
almost surely (`hlabEq`, D: "the old label is identical, including the original ergodic label", tex
3023–3025; for an arbitrary labelling it holds where both sides are labels, i.e. almost surely) -/
theorem hlblS_ae_of_atlas {ν : Measure (unitAreaLocus A)}
    {lab : unitAreaLocus A → Measure (unitAreaLocus A)}
    {Wst : Measure (unitAreaLocus A) → G.Cmp → Submodule ℝ (Fin (G.V.dV - 1) → ℝ)}
    (LA : PlaqueLabel.LabelAtlasL G lab Wst p)
    (hlabEq : ∀ᵐ ω ∂ν, ∀ (j : ℕ), ω ∈ goodAt G j →
      (lab (SL2.aSL (-(j : ℝ)) • ω)).map (fun y => SL2.aSL (j : ℝ) • y) = lab ω) :
    ∀ᵐ ω ∂ν, ∀ j, PlaqueAtlasT.earlyPt (LA.toPlaqueAtlas Wf) j ω ∈
        PlaqueAtlasT.hitReg (LA.toPlaqueAtlas Wf) j →
      lblR_of_atlas LA (PlaqueAtlasT.earlyPt (LA.toPlaqueAtlas Wf) j ω).1 = lab ω := by
  classical
  filter_upwards [hlabEq] with ω hω j h
  have hg : ω ∈ goodAt G j := by
    by_contra hng
    have h2 := h.2
    simp only [PlaqueAtlasT.untime, PlaqueAtlasT.earlyPt, PlaqueAtlas.hitReg, mem_ofPred_eq]
      at h2
    have e : (LA.toPlaqueAtlas Wf).earlyPt j ω = LA.out := by
      rw [LA.toPlaqueAtlas_earlyPt]
      simp only [PlaqueLabel.LabelAtlasL.earlyPt, hng, ↓reduceIte]
      rfl
    rw [e] at h2
    exact LA.hout h2
  show (LA.lbl ((LA.toPlaqueAtlas Wf).earlyPt j ω).1).map (fun y => SL2.aSL (j : ℝ) • y) = lab ω
  rw [LA.toPlaqueAtlas_earlyPt, LA.lbl_earlyPt hg]
  exact hω j hg

/-- **the message cell with the chart patch selected among overlaps** (Definition 9.1(c)(1):
"the chart and frame patches, including the choice among overlaps, and a coarse first-row cell";
tex 3600–3602): the cell `C.cellS` (frame patch index, plane and graph cells, coarse first-row
cell) together with the index `sel N j y` of the selected chart patch of the datum `y` -/
noncomputable def cellX {P : PlaqueAtlas G Wf p} (C : CodeIn P) (sel : ℕ → ℕ → (ℕ × P.𝒜) × (Fin p →
  ℝ) → ℕ) (N j : ℕ)
    (m : ℤ) (y : (ℕ × P.𝒜) × (Fin p → ℝ)) : C.Cell × ℕ :=
  (C.cellS N j m y, sel N j y)

theorem measurable_cellX {P : PlaqueAtlas G Wf p} (C : CodeIn P) {sel : ℕ → ℕ → (ℕ × P.𝒜) × (Fin p
  → ℝ) → ℕ}
    (hsel : ∀ N j, Measurable (sel N j)) (N j : ℕ) (m : ℤ) : Measurable (cellX C sel N j m) :=
  (C.measurable_cellS N j m).prodMk (hsel N j)

/-- the bin decoded from a message with the selected chart patch and the side information (the
selected patch does not enter the bin: `C.binOfS`) -/
noncomputable def binOfX {P : PlaqueAtlas G Wf p} (C : CodeIn P) (lab : unitAreaLocus A → Measure
  (unitAreaLocus A))
    (N j : ℕ) (ζ : unitAreaLocus A) (mc : ℤ × (C.Cell × ℕ)) : C.Bin :=
  C.binOfS lab N j ζ (mc.1, mc.2.1)

/-- **The matching cell of a message** at a label `ζ` (tex 2864–2872: "the same exact `η`, the same
working patches", the same plane cell of side `c e^{-m}` and the same graph cell of side
`c_r e^{-j}`): the partner labels whose matching bin `ψ_m` at the integer `m` of the message is the
bin decoded from the message and the side information -/
def sameCell {P : PlaqueAtlas G Wf p} (C : CodeIn P) (lab : unitAreaLocus A → Measure
    (unitAreaLocus A)) (N j : ℕ) (ζ : unitAreaLocus A) (mc : ℤ × (C.Cell × ℕ)) :
    Set (ℕ × P.𝒜) :=
  {a | C.ψS N j mc.1 a = binOfX C lab N j ζ mc}

end Labels

/-- **the bin decoded from the message and the side information is the matching bin of the source**
(`CodeIn.binOfS_cellS`), on the sources of `lblG0` with label `lab ζ` (the carried label is the
label of the source only almost surely, `hlblS`), for the bins `C.ψS` of the paper (tex 2866–2872,
3687–3689) at the integer of the message -/
theorem hbin24 {I : StratumInputs 𝔐 μ} {Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)}
    {p : ℕ} (P : PlaqueAtlas I.G Wf p) (ν : Measure (unitAreaLocus A)) [IsFiniteMeasure ν]
    (hνM : ν (μ.support)ᶜ = 0)
    (hνC : ∀ᵐ x ∂ν, ∀ q : I.G.Mt, I.G.pr q = x → I.G.comp q ∈ I.G.completeC)
    (lab : unitAreaLocus A → Measure (unitAreaLocus A)) (S : Set (Measure (unitAreaLocus A)))
    [Fact (ν (lab ⁻¹' S) ≠ 0)] {W : ℕ → unitAreaLocus A → ℝ} {Bst : ℝ} {C : CodeIn P}
    (CI : ChartRestIn P (stageMeas ν lab S) W Bst C)
    (sel : ℕ → ℕ → (ℕ × P.𝒜) × (Fin p → ℝ) → ℕ) :
    ∀ N j (ζ : unitAreaLocus A),
      ∀ ω ∈ ({w | lab w = lab ζ} ∩ lblG0 ν P C lab) ∩ (stageCR P ν hνM hνC lab S CI.toV2).Hs j,
        binOfX C lab N j ζ (msgS (stageCR P ν hνM hνC lab S CI.toV2) (cellX C sel) N j ω) =
          C.ψS N j ((stageCR P ν hνM hνC lab S CI.toV2).mj N j ω)
            ((stageCR P ν hνM hνC lab S CI.toV2).ι j ω).1 := by
  intro N j ζ ω hω
  have hl : C.lblR (PlaqueAtlasT.earlyPt P j ω).1 = lab ζ :=
    (lblR_of_mem_lblG0 hω.1.2 j hω.2).trans hω.1.1
  exact C.binOfS_cellS lab N j ζ _ (PlaqueAtlasT.earlyPt P j ω) hl

/-- **The skeleton of a stage with the constructed charts and cells** (cells `C.cellS`, and the
coding `skelBase` on the conull set `lblG0` where the carried labels are the labels of the
sources): the pinned skeleton with the selected patch in the message, the success set `sucDN` of
the joint tests at the actual depth, and the kernels of the patches (`PatchMsg.κm`). -/
noncomputable abbrev skel24 (I : StratumInputs 𝔐 μ)
    {Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)} {p : ℕ} (P : PlaqueAtlas I.G Wf p)
    (ν : Measure (unitAreaLocus A)) [IsFiniteMeasure ν] (hνM : ν (μ.support)ᶜ = 0)
    (hνC : ∀ᵐ x ∂ν, ∀ q : I.G.Mt, I.G.pr q = x → I.G.comp q ∈ I.G.completeC)
    (lab : unitAreaLocus A → Measure (unitAreaLocus A)) (hL : LabelData ν lab)
    (S : Set (Measure (unitAreaLocus A))) (hS : MeasurableSet S) [Fact (ν (lab ⁻¹' S) ≠ 0)]
    {W : ℕ → unitAreaLocus A → ℝ} {Bst : ℝ} {C : CodeIn P}
    (CI : ChartRestIn P (stageMeas ν lab S) W Bst C)
    (sel : ℕ → ℕ → (ℕ × P.𝒜) × (Fin p → ℝ) → ℕ) (hsel : ∀ N j, Measurable (sel N j))
    (hlblS : ∀ᵐ ω ∂ν, ∀ j, PlaqueAtlasT.earlyPt P j ω ∈ PlaqueAtlasT.hitReg P j →
      C.lblR (PlaqueAtlasT.earlyPt P j ω).1 = lab ω)
    {K : DiscreteConstants} (hd : K.d = I.G.V.dV) {E : Set (unitAreaLocus A)}
    (hE : MeasurableSet E) {gq : ℕ} (Cg : ℕ × P.𝒜 → Matrix (Fin I.G.V.dV) (Fin gq) ℝ)
    (hCg : Measurable Cg) (Tp : TestPar) {Kc : Set ((ℕ × P.𝒜) × (Fin p → ℝ))}
    (hKc : MeasurableSet Kc) {Gs : Set (unitAreaLocus A)} (hGs : MeasurableSet Gs)
    {Bad : Set ((ℕ × P.𝒜) × (Fin p → ℝ))} (hBad : MeasurableSet Bad)
    (M : PatchMsg (Pt := ℕ × P.𝒜) W Bst
      (fun j => (stageCR P ν hνM hνC lab S CI.toV2).Hs j ∩ lblG0 ν P C lab)
      (msgS (stageCR P ν hνM hνC lab S CI.toV2) (cellX C sel)) lab p ((ℕ × P.𝒜) × (Fin p → ℝ))) :
    Skeleton K (stageMeas ν lab S E).toReal :=
  skelWith (skelBase I.G hd ν hL hS (stageCR P ν hνM hνC lab S CI.toV2) (cellX C sel)
      (measurable_cellX C hsel) (measurableSet_lblG0 ν P C lab) (lblG0_compl_null hlblS) hE hKc hGs)
    M.κm (hκf := fun N ζ j m => M.isFinite_κm N ζ j m) M.κm_univ_le
    (fun N j ω => ⋃ i, Prod.mk ω ⁻¹'
      M.SucP (sucDN I P ν hνM hνC lab S CI.toV2 Cg hCg Tp) Bad i N j)
    (fun N j _ => MeasurableSet.iUnion fun i => measurable_prodMk_left
      ((measurableSet_sucDN I P ν hνM hνC lab S CI.toV2 Cg hCg Tp N j).inter
        ((M.hΦp i N j) hBad).compl))
    (M.sP (skelBase I.G hd ν hL hS (stageCR P ν hνM hνC lab S CI.toV2) (cellX C sel)
      (measurable_cellX C hsel) (measurableSet_lblG0 ν P C lab) (lblG0_compl_null hlblS) hE
        hKc hGs).Ret
      (sucDN I P ν hνM hνC lab S CI.toV2 Cg hCg Tp) Bad)
    (M.measurable_sP (stageCR P ν hνM hνC lab S CI.toV2).hW
      (skelBase I.G hd ν hL hS (stageCR P ν hνM hνC lab S CI.toV2) (cellX C sel)
        (measurable_cellX C hsel) (measurableSet_lblG0 ν P C lab) (lblG0_compl_null hlblS) hE
        hKc hGs).hRet
      (measurableSet_sucDN I P ν hνM hνC lab S CI.toV2 Cg hCg Tp) hBad)
    (M.sP_mem _ _ _) (fun _ _ _ h => M.mem_of_sP_pos h)
    (fun N ζ j ω hω => Sat7DiscMsg.sP_le_at M _ _ Bad N ζ j ω hω.1 fun h => ⟨h.1, hω.2⟩)

/-- the chart grid of `skel24` from the pinned grid inputs -/
noncomputable def grid24 (I : StratumInputs 𝔐 μ)
    {Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)} {p : ℕ} (P : PlaqueAtlas I.G Wf p)
    (ν : Measure (unitAreaLocus A)) [IsFiniteMeasure ν] (hνM : ν (μ.support)ᶜ = 0)
    (hνC : ∀ᵐ x ∂ν, ∀ q : I.G.Mt, I.G.pr q = x → I.G.comp q ∈ I.G.completeC)
    (lab : unitAreaLocus A → Measure (unitAreaLocus A)) (hL : LabelData ν lab)
    (S : Set (Measure (unitAreaLocus A))) (hS : MeasurableSet S) [Fact (ν (lab ⁻¹' S) ≠ 0)]
    {W : ℕ → unitAreaLocus A → ℝ} {Bst : ℝ} {C : CodeIn P}
    (CI : ChartRestIn P (stageMeas ν lab S) W Bst C)
    (sel : ℕ → ℕ → (ℕ × P.𝒜) × (Fin p → ℝ) → ℕ) (hsel : ∀ N j, Measurable (sel N j))
    (hlblS : ∀ᵐ ω ∂ν, ∀ j, PlaqueAtlasT.earlyPt P j ω ∈ PlaqueAtlasT.hitReg P j →
      C.lblR (PlaqueAtlasT.earlyPt P j ω).1 = lab ω)
    {K : DiscreteConstants} (hd : K.d = I.G.V.dV) {E : Set (unitAreaLocus A)}
    (hE : MeasurableSet E) {gq : ℕ} (Cg : ℕ × P.𝒜 → Matrix (Fin I.G.V.dV) (Fin gq) ℝ)
    (hCg : Measurable Cg) (Tp : TestPar) {Kc : Set ((ℕ × P.𝒜) × (Fin p → ℝ))}
    (hKc : MeasurableSet Kc) {Gs : Set (unitAreaLocus A)} (hGs : MeasurableSet Gs)
    {Bad : Set ((ℕ × P.𝒜) × (Fin p → ℝ))} (hBad : MeasurableSet Bad)
    (M : PatchMsg (Pt := ℕ × P.𝒜) W Bst
      (fun j => (stageCR P ν hνM hνC lab S CI.toV2).Hs j ∩ lblG0 ν P C lab)
      (msgS (stageCR P ν hνM hνC lab S CI.toV2) (cellX C sel)) lab p ((ℕ × P.𝒜) × (Fin p → ℝ)))
    {h : ℕ} (Gp : ChartGridPin (skel24 I P ν hνM hνC lab hL S hS CI sel hsel hlblS hd hE Cg hCg Tp
      hKc hGs hBad M) h) :
    ChartGrid (skel24 I P ν hνM hνC lab hL S hS CI sel hsel hlblS hd hE Cg hCg Tp hKc hGs hBad M) h
      :=
  Gp.toChartGrid (skelBase_hret_out I.G hd ν hL hS (stageCR P ν hνM hνC lab S CI.toV2) (cellX C sel)
      (measurable_cellX C hsel) (measurableSet_lblG0 ν P C lab) (lblG0_compl_null hlblS) hE hKc hGs)
    (skelBase_hout_code I.G hd ν hL hS (stageCR P ν hνM hνC lab S CI.toV2) (cellX C sel)
      (measurable_cellX C hsel) (measurableSet_lblG0 ν P C lab) (lblG0_compl_null hlblS) hE hKc hGs)

end Stage

/-! ## 3. The compact restriction chosen before the constants -/

section CompactFirst

variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]

/-- **The source loss of a compact restriction chosen in advance**: if the Cesàro mean of the mass
of `K^c` along the earlier points is at most `ε'` for all large `N` ("the upper limit as `N → ∞`",
tex 2926–2933), then for some growth level `J` the source loss of the compact and growth
restrictions is at most `2 ε'` per visit ("Choose the compact bounds and coarse patches to meet
their share of this budget", tex 4056–4057) -/
theorem exists_hsrc_of_cpt (ρ : Measure X) [IsFiniteMeasure ρ] (E : Set X) (τ : ℕ → X → Y)
    (hτ : ∀ j, Measurable (τ j)) {K : Set Y} (hK : MeasurableSet K) {ε' : ℝ≥0∞} (hε : ε' ≠ 0)
    (hKl : ∀ᶠ N : ℕ in atTop, ∑ j ∈ Finset.Icc 1 N, ρ.map (τ j) Kᶜ ≤ N * ε')
    (Gr : ℕ → Set X) (hGrm : ∀ J, MeasurableSet (Gr J)) (hGr : Monotone Gr)
    (hGr_ae : ∀ᵐ ω ∂ρ, ω ∈ ⋃ J, Gr J) :
    ∃ J : ℕ, ∀ᶠ N : ℕ in atTop,
      ∑ j ∈ Finset.Icc 1 N, ∫⁻ ω in E,
        ENNReal.ofReal (1 - (τ j ⁻¹' K ∩ Gr J).indicator (fun _ => (1 : ℝ)) ω) ∂ρ ≤
          N * (2 * ε') := by
  have hlim : Tendsto (fun J => ρ (Gr J)ᶜ) atTop (𝓝 (ρ (⋂ J, (Gr J)ᶜ))) :=
    tendsto_measure_iInter_atTop (fun J => (hGrm J).compl.nullMeasurableSet)
      (fun J J' hJ => compl_subset_compl.2 (hGr hJ)) ⟨0, measure_ne_top ρ _⟩
  have h0 : ρ (⋂ J, (Gr J)ᶜ) = 0 := by
    rw [← compl_iUnion]
    exact measure_eq_zero_iff_ae_notMem.2 (hGr_ae.mono fun ω hω h => h hω)
  rw [h0] at hlim
  obtain ⟨J, hJ⟩ := ((hlim.eventually (gt_mem_nhds (pos_iff_ne_zero.2 hε)))).exists
  refine ⟨J, hKl.mono fun N hKN => ?_⟩
  calc ∑ j ∈ Finset.Icc 1 N, ∫⁻ ω in E,
        ENNReal.ofReal (1 - (τ j ⁻¹' K ∩ Gr J).indicator (fun _ => (1 : ℝ)) ω) ∂ρ
      ≤ ∑ j ∈ Finset.Icc 1 N, (ρ.map (τ j) Kᶜ + ε') := by
        gcongr with j
        have hm : MeasurableSet (τ j ⁻¹' K ∩ Gr J) := (hτ j hK).inter (hGrm J)
        have hpt : ∀ ω, ENNReal.ofReal (1 - (τ j ⁻¹' K ∩ Gr J).indicator (fun _ => (1 : ℝ)) ω) =
            (τ j ⁻¹' K ∩ Gr J)ᶜ.indicator 1 ω := by
          intro ω
          by_cases hω : ω ∈ τ j ⁻¹' K ∩ Gr J
          · rw [indicator_of_mem hω, indicator_of_notMem (by simpa using hω)]; simp
          · rw [indicator_of_notMem hω, indicator_of_mem (show ω ∈ _ᶜ from hω)]; simp
        simp_rw [hpt]
        rw [lintegral_indicator_one hm.compl]
        calc (ρ.restrict E) (τ j ⁻¹' K ∩ Gr J)ᶜ ≤ ρ (τ j ⁻¹' K ∩ Gr J)ᶜ :=
              Measure.restrict_apply_le _ _
          _ ≤ ρ (τ j ⁻¹' Kᶜ) + ρ (Gr J)ᶜ := by
              rw [compl_inter]; exact measure_union_le _ _
          _ ≤ ρ.map (τ j) Kᶜ + ε' := by
              rw [Measure.map_apply (hτ j) hK.compl]
              exact add_le_add le_rfl hJ.le
    _ = ∑ j ∈ Finset.Icc 1 N, ρ.map (τ j) Kᶜ + N * ε' := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]; simp
    _ ≤ N * ε' + N * ε' := add_le_add hKN le_rfl
    _ = N * (2 * ε') := by ring

/-- where the retained density is positive the earlier point is in the retained set -/
lemma mem_K_of_uOf_pos {Z : Type} [MeasurableSpace Z] {ρ : Measure Z} [IsFiniteMeasure ρ]
    {W : ℕ → Z → ℝ} {Bst : ℝ} (D : ChartsR ρ W Bst) {K : Set (D.𝒜 × D.Xs)} {G : Set Z} {N j : ℕ}
    {ω : Z} (h : 0 < D.uOf K G N j ω) : D.ι j ω ∈ K := by
  by_contra hω
  have h0 : D.uOf K G N j ω = 0 := by
    unfold ChartsR.uOf
    exact indicator_of_notMem (show ω ∉ D.ι j ⁻¹' (K ∩ D.Rt) ∩ G ∩ D.Hs j from
      fun h' => hω h'.1.1.1) _
  exact lt_irrefl _ (h0 ▸ h)

/-- **The source loss of the selection charges only retained sources without a patch** (the sharp
form of `DiscreteBuilder21.lintegral_one_sub_sum_selInd_le_base`): a source that is not retained is
charged once, in `1 - u`.  So the patches have to cover the retained compact set, not every source
(tex 2954–2955, 3679–3680), and the averaged loss of the retained set is not charged twice -/
theorem lintegral_one_sub_sum_selInd_le_ret (ρ : Measure X) (E : Set X) {K : ℕ}
    {A : Fin K → Set X} {G : Set X} (hA : ∀ i, MeasurableSet (A i)) (u : X → ℝ)
    (hu : Measurable u) (huG : ∀ ω, u ω ≤ G.indicator (fun _ => (1 : ℝ)) ω) :
    ∫⁻ ω in E, ENNReal.ofReal (1 - ∑ i, PatchCharts.selInd A G i ω) ∂ρ ≤
      ∫⁻ ω in E, ENNReal.ofReal (1 - u ω) ∂ρ + ρ ({ω | 0 < u ω} \ ⋃ i, A i) := by
  have hU : MeasurableSet ({ω | 0 < u ω} \ ⋃ i, A i) :=
    (measurableSet_lt measurable_const hu).diff (MeasurableSet.iUnion hA)
  have hpt : ∀ ω, ENNReal.ofReal (1 - ∑ i, PatchCharts.selInd A G i ω) ≤
      ENNReal.ofReal (1 - u ω) + ({ω | 0 < u ω} \ ⋃ i, A i).indicator 1 ω := by
    intro ω
    rw [PatchCharts.sum_selInd]
    by_cases hω : ω ∈ {ω | 0 < u ω} \ ⋃ i, A i
    · rw [indicator_of_mem hω, Pi.one_apply]
      refine le_trans ?_ le_add_self
      rw [ENNReal.ofReal_le_one, sub_le_self_iff]
      exact indicator_nonneg (fun _ _ => zero_le_one) ω
    · refine le_add_right (ENNReal.ofReal_le_ofReal (sub_le_sub_left ?_ _))
      by_cases h0 : 0 < u ω
      · have h1 : ω ∈ ⋃ i, A i := by_contra fun h => hω ⟨h0, h⟩
        have h2 : ω ∈ G := by
          by_contra h
          have := huG ω
          rw [indicator_of_notMem h] at this
          linarith
        have h3 := huG ω
        rw [indicator_of_mem h2] at h3
        rwa [indicator_of_mem (show ω ∈ G ∩ ⋃ i, A i from ⟨h2, h1⟩), Pi.one_apply]
      · exact (not_lt.1 h0).trans (indicator_nonneg (fun _ _ => zero_le_one) ω)
  calc _ ≤ ∫⁻ ω in E, (ENNReal.ofReal (1 - u ω) +
          ({ω | 0 < u ω} \ ⋃ i, A i).indicator 1 ω) ∂ρ := lintegral_mono hpt
    _ = ∫⁻ ω in E, ENNReal.ofReal (1 - u ω) ∂ρ +
          ∫⁻ ω in E, ({ω | 0 < u ω} \ ⋃ i, A i).indicator 1 ω ∂ρ :=
        lintegral_add_left (ENNReal.measurable_ofReal.comp (measurable_const.sub hu)) _
    _ ≤ _ := by
        gcongr
        rw [lintegral_indicator_one hU]
        exact Measure.restrict_apply_le _ _

/-- **the split of the budget**: the compact restrictions get `bud/2` (`2 · (2 · bud/8)`), the
rest of the experiment the other half -/
theorem budget_split {bud : ℝ} {r : ℝ≥0∞} (h : r < ENNReal.ofReal (bud / 2)) :
    2 * ENNReal.ofReal (bud / 8) * 2 + r < ENNReal.ofReal bud := by
  have hb : 0 < bud := by
    have h1 := ENNReal.ofReal_pos.1 (zero_le.trans_lt h)
    linarith
  have e1 : 2 * ENNReal.ofReal (bud / 8) * 2 = ENNReal.ofReal (bud / 2) := by
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    ring
  have e2 : ENNReal.ofReal (bud / 2) + ENNReal.ofReal (bud / 2) = ENNReal.ofReal bud := by
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    ring
  rw [e1, ← e2]
  exact ENNReal.add_lt_add_left ENNReal.ofReal_ne_top h

lemma pos_of_budget {bud : ℝ} {r : ℝ≥0∞} (h : r < ENNReal.ofReal (bud / 2)) : 0 < bud := by
  have h1 := ENNReal.ofReal_pos.1 (zero_le.trans_lt h)
  linarith

end CompactFirst

/-! ## 4. The partner exponent of a patch, pinned -/

section PatchPin

open DiscreteBuilder22

section Beta

variable {X 𝒜 Xs : Type} [MeasurableSpace X] [MeasurableSpace 𝒜] [MeasurableSpace Xs]

/-- **the partner exponent of a patch** `β_j(y) = -W_j(θ_j y)`: the actual depth `log D_j` at the
point `θ_j y` of the patch datum `y` transported back ("Here `b_j'` is computed on the actual
partner orbit in the fixed frames", tex 3264; "Let `W_j = -log D_j`", tex 2862) -/
def betaP (W : ℕ → X → ℝ) (θ : ℕ → 𝒜 × Xs → X) (_N j : ℕ) (y : 𝒜 × Xs) : ℝ := -W j (θ j y)

theorem measurable_betaP {W : ℕ → X → ℝ} {θ : ℕ → 𝒜 × Xs → X} (hW : ∀ i, Measurable (W i))
    (hθ : ∀ j, Measurable (θ j)) (N j : ℕ) : Measurable (betaP W θ N j) :=
  ((hW j).comp (hθ j)).neg

end Beta

variable {X 𝒜 Xs Pt Y : Type} [MeasurableSpace X] [MeasurableSpace 𝒜] [StandardBorelSpace 𝒜]
  [Nonempty 𝒜] [MeasurableSpace Xs] [StandardBorelSpace Xs] [Nonempty Xs] [MeasurableSpace Pt]
  [MeasurableSpace Y]

/-- **The inputs of Lemma 8.5 on one patch with the partner exponent pinned** (the fields of
`DiscreteBuilder22.PatchBranch` other than `β, hβ, depth`, same classification and quotes); the
configuration of Lemma 8.4, in the form `D_j = d b_j` at both ends, is added in `PatchBranchIn`
(`hdepthC`).  The partner exponent of the patch is `β_j(y) = -W_j(θ_j y)`, the actual depth at the
point of the partner reached by transport (`betaP`, the patch version of `ChartRestStage.betaS`).

`DiscreteBuilder22.PatchBranch.hbranch` asked it for all retained hits of the section at every
prescribed `m`, i.e. it asked the corrected partner `Φc` to have bounded density also at sources
matched at another depth, where the correction (8.v0) is not controlled. Lemma 8.5 of the patch is
`PatchBranchIn.hdom` (`Disc38Repair.partner_law_le_of_charts_at`); there is no conversion to
`PatchBranch`. -/
structure PatchBranchPre (ρ : Measure X) [IsFiniteMeasure ρ] (W : ℕ → X → ℝ) (Bst : ℝ)
    (ι : ℕ → X → 𝒜 × Xs) (Hc : ℕ → Set (𝒜 × Xs)) (θ : ℕ → 𝒜 × Xs → X)
    (κ : ℕ → ℕ → Kernel (ℤ × 𝒜) Pt) (Φ : ℕ → ℕ → X × Pt → Y) (τ : ℕ → X → Y)
    (Rs : ℕ → Set X) (qd : ℕ → X → ℝ) (Cq : ℝ) (j₀ : ℕ) where
  /-- (D) the outer sections of the patch: "the restriction of `ρ_j` to the outer sections"
  (tex 2894), containing the hit region -/
  Outer : ℕ → Set (𝒜 × Xs)
  hO : ∀ j, MeasurableSet (Outer j)
  hHO : ∀ j, Hc j ⊆ Outer j
  /-- (D) the matching bins of the patch: "`ψ_m(a)` the tuple consisting of `η`, the common patch
  indices and the matching bins at the prescribed integer `m`" -/
  𝒲 : Type
  [m𝒲 : MeasurableSpace 𝒲]
  [s𝒲 : StandardBorelSpace 𝒲]
  ψ : ℕ → ℕ → ℤ → 𝒜 → 𝒲
  hψ : ∀ N j m, Measurable (ψ N j m)
  /-- (D) the partner label of a patch label (the partner labels of all patches are global
  plaque labels, `DiscreteBuilder21.PatchMsg`) -/
  gl : 𝒜 → Pt
  hgl : Measurable gl
  /-- (D) **the patch kernel is the outer label measure of the patch**: "Use the associated outer
  label measure in each one" (tex 3684), `K_m(a, ·) = κ_{m, ψ_m(a)}` (`expKernel`), labels
  transported by `gl` -/
  hκ : ∀ N j, κ N j = (expKernel (outerLaw ρ (ι j) (Outer j)).fst (ψ N j) (hψ N j)).map gl
  /-- (D) the first row of the corrected partner in the patch (Section 8.3) -/
  Φc : ℕ → ℕ → (𝒜 × Xs) × 𝒜 → Xs
  hΦc : ∀ N j, Measurable (Φc N j)
  /-- (G) the change of charts from the patch to the global earlier points, on the outer region
  of the patch (`hΓι`) -/
  Γ : ℕ → 𝒜 × Xs → Y
  hΓ : ∀ j, Measurable (Γ j)
  hΓι : ∀ j, ∀ ω ∈ ι j ⁻¹' Outer j, Γ j (ι j ω) = τ j ω
  /-- (D) the corrected earlier point of the experiment is the corrected partner of the patch,
  transported to the global earlier points ("the corrected partner's earlier point read in patch
  `i`", `PatchMsg.Φp`) -/
  hΦ : ∀ N j, ∀ ω ∈ ι j ⁻¹' Hc j, ∀ a', Φ N j (ω, gl a') = Γ j (a', Φc N j (ι j ω, a'))
  𝒯 : Type
  [c𝒯 : Countable 𝒯]
  C₁ : ℝ≥0∞
  /-- (G; the stated form, with the outer law and the matching kernel of the stage measure, is not
  purely geometric: G for the pointwise change of variables, D for the measures) **the branch cover
  of Lemma 8.5 at the retained sources of the patch whose selected integer is the prescribed one**
  ("Fix `a, a', m`.  For the sources in the branch `T` let `Φ_T` be the projective section map
  above … Write `𝖣_{m,T}(a,a')` for the retained source domain on this branch, including the hit
  and the chosen depth … The change of variables at fixed `a, a', m` gives a density relative to
  `ℓ_{a'}` bounded by `C₁ ∑_T 1_{Φ_T(𝖣_{m,T}(a,a'))}(x')`", tex 3235–3253): for `L_j ⊗ K_m`-almost
  every pair of labels, countably many branches with disjoint measurable images and Jacobian bound
  `C₁`, covering the retained hits `x` of the section of `a` **with `m_j(a, x) = m`** (the last
  premise) -/
  hbranch : ∀ N j m, j₀ ≤ j →
    ∀ᵐ p ∂((outerLaw ρ (ι j) (Outer j)).fst ⊗ₘ
      matchKernel (outerLaw ρ (ι j) (Outer j)).fst (hψ N j m)),
    ∃ (Dom : 𝒯 → Set Xs) (Φb : 𝒯 → Xs → Xs) (Im : 𝒯 → Set Xs), (∀ T, MeasurableSet (Im T)) ∧
      Pairwise (Function.onFun Disjoint Im) ∧ (∀ T, MapsTo (Φb T) (Dom T) (Im T)) ∧
      (∀ T (E : Set Xs), MeasurableSet E →
        (outerLaw ρ (ι j) (Outer j)).condKernel p.1 (Dom T ∩ Φb T ⁻¹' E) ≤
          C₁ * (outerLaw ρ (ι j) (Outer j)).condKernel p.2 E) ∧
      ∀ x, (p.1, x) ∈ Hc j → θ j (p.1, x) ∈ Rs j →
        mjOf W Bst (patchHs ι Hc) N j (θ j (p.1, x)) = m →
        ∃ T, x ∈ Dom T ∧ Φc N j ((p.1, x), p.2) = Φb T x
  Nexc : ℕ → ℕ → Set (𝒜 × Xs)
  hNexc : ∀ N j, outerLaw ρ (ι j) (Outer j) (Nexc N j) = 0

attribute [instance] PatchBranchPre.m𝒲 PatchBranchPre.s𝒲 PatchBranchPre.c𝒯

/-- **The inputs of Lemma 8.5 on one patch**: `PatchBranchPre` with the configuration of
Lemma 8.4 at the matched pairs -/
structure PatchBranchIn (ρ : Measure X) [IsFiniteMeasure ρ] (W : ℕ → X → ℝ) (Bst : ℝ)
    (ι : ℕ → X → 𝒜 × Xs) (Hc : ℕ → Set (𝒜 × Xs)) (θ : ℕ → 𝒜 × Xs → X)
    (κ : ℕ → ℕ → Kernel (ℤ × 𝒜) Pt) (Φ : ℕ → ℕ → X × Pt → Y) (τ : ℕ → X → Y)
    (Rs : ℕ → Set X) (qd : ℕ → X → ℝ) (Cq : ℝ) (j₀ : ℕ) extends
    PatchBranchPre ρ W Bst ι Hc θ κ Φ τ Rs qd Cq j₀ where
  E₀ : Type
  [nE₀ : NormedAddCommGroup E₀]
  [sE₀ : NormedSpace ℝ E₀]
  E : Type
  [nE : NormedAddCommGroup E]
  [sE : NormedSpace ℝ E]
  /-- (G) **the configuration of Lemma 8.4** at matched pairs with a retained source, with the
matching integer (8.4) of this patch, stated with `D_j = d b_j`, `d = e^{-j}` (eq:bj, tex 1956; tex
1633) at the source and at the corrected partner, whose depth is computed at the point
`θ_j (a', x')` reached by transport of the partner's patch datum ("Here `b_j'` is computed on the
actual partner orbit in the fixed frames", tex 3264; for the depth of the form of the paper: a
computation). the bound of `q_j` is a constant of the configuration (`C_q` times the constant
comparing the flat and the Hodge norms of the patch) -/
  hdepthC : ∀ N j, j₀ ≤ j → ∀ p : (𝒜 × Xs) × 𝒜, p.1 ∈ Hc j → θ j p.1 ∈ Rs j →
    ψ N j (mjOf W Bst (patchHs ι Hc) N j (θ j p.1)) p.2 =
      ψ N j (mjOf W Bst (patchHs ι Hc) N j (θ j p.1)) p.1.1 →
    (p.2, Φc N j p) ∉ Nexc N j →
    ∃ c : DepthPre E₀ E, ‖c.q‖ ≤ c.Cq ∧
      Real.exp (-(j : ℝ)) * c.b = Real.exp (-W j (θ j p.1)) ∧
      Real.exp (-(j : ℝ)) * c.b' = Real.exp (-W j (θ j (p.2, Φc N j p)))

attribute [instance] PatchBranchIn.nE₀ PatchBranchIn.sE₀ PatchBranchIn.nE PatchBranchIn.sE

namespace PatchBranchIn

variable {ρ : Measure X} [IsFiniteMeasure ρ] {W : ℕ → X → ℝ} {Bst : ℝ} {ι : ℕ → X → 𝒜 × Xs}
  {Hc : ℕ → Set (𝒜 × Xs)} {θ : ℕ → 𝒜 × Xs → X} {κ : ℕ → ℕ → Kernel (ℤ × 𝒜) Pt}
  {Φ : ℕ → ℕ → X × Pt → Y} {τ : ℕ → X → Y} {Rs : ℕ → Set X} {qd : ℕ → X → ℝ} {Cq : ℝ}
  {j₀ : ℕ}

/-- the constant of Lemma 8.5 on the patch: `C₁ (2⌈C₂⌉ + 1)`, `C₂ = 2 + log 2` -/
noncomputable def _root_.RationalBilliards.DiscreteBuilder24.PatchBranchPre.Cdom
    (B : PatchBranchPre ρ W Bst ι Hc θ κ Φ τ Rs qd Cq j₀) : ℝ≥0∞ :=
  B.C₁ * ((2 * ⌈(2 + Real.log 2 : ℝ)⌉₊ + 1 : ℕ) : ℝ≥0∞)

/-- **Lemma 8.5 on one patch, from the branch cover at the selected integer** (as
`DiscreteBuilder22.PatchBranch.hdom`, same statement, hypotheses and proof, with
`Disc38Repair.partner_law_le_of_charts_at` in place of `partner_law_le_of_charts`): for a
retained density supported in the retained hits of the patch, the law of the corrected earlier
point of the partner drawn from the patch kernel is at most `C₁ (2⌈C₂⌉ + 1)` times the law
`ρ_j` of the (global) earlier point.  The partner exponent is `betaP W θ` and the depth
comparison comes from `hdepthC` (Lemma 8.4, `DepthConfig.abs_depth_add_le`). -/
theorem hdom (B : PatchBranchIn ρ W Bst ι Hc θ κ Φ τ Rs qd Cq j₀)
    (hι : ∀ j, Measurable (ι j)) (hHc : ∀ j, MeasurableSet (Hc j))
    (hθm : ∀ j, Measurable (θ j)) (hθ : ∀ j, ∀ ω ∈ ι j ⁻¹' Hc j, θ j (ι j ω) = ω)
    (hW : ∀ i, Measurable (W i)) (hRs : ∀ j, MeasurableSet (Rs j))
    (_hqd : ∀ j ω, ω ∈ Rs j → qd j ω ≤ Cq) (hτ : ∀ j, Measurable (τ j))
    (hΦm : ∀ N j, Measurable (Φ N j)) {N j : ℕ} (hj : j₀ ≤ j) {u : X → ℝ} (hu : Measurable u)
    (hu01 : ∀ ω, u ω ∈ Icc (0 : ℝ) 1)
    (huH : ∀ ω, u ω ≤ (patchHs ι Hc j ∩ Rs j).indicator 1 ω)
    (hv : Measurable (patchV W Bst ι Hc N j)) :
    (experiment ρ u (patchV W Bst ι Hc N j) hv (κ N j)).map (Φ N j) ≤
      B.Cdom • ρ.map (τ j) := by
  set O := B.Outer j with hOdef
  set L := (outerLaw ρ (ι j) O).fst with hLdef
  set ℓ := (outerLaw ρ (ι j) O).condKernel with hℓdef
  set K := expKernel L (B.ψ N j) (B.hψ N j) with hKdef
  have hOm : MeasurableSet (ι j ⁻¹' O) := hι j (B.hO j)
  have hHR : MeasurableSet (Hc j ∩ θ j ⁻¹' Rs j) := (hHc j).inter (hθm j (hRs j))
  -- the retained density vanishes off the retained hits of the patch
  have hu0 : ∀ ω, ω ∉ ι j ⁻¹' (Hc j ∩ θ j ⁻¹' Rs j) → u ω = 0 := by
    intro ω hω
    have h1 := huH ω
    rw [indicator_of_notMem] at h1
    · exact le_antisymm h1 (hu01 ω).1
    · rintro ⟨hH, hR⟩
      refine hω ⟨hH, ?_⟩
      show θ j (ι j ω) ∈ Rs j
      rw [hθ j ω hH]; exact hR
  have hu0O : ∀ ω, ω ∉ ι j ⁻¹' O → u ω = 0 := fun ω hω => hu0 ω fun h => hω (B.hHO j h.1)
  have hu0H : ∀ ω, ω ∉ ι j ⁻¹' Hc j → u ω = 0 := fun ω hω => hu0 ω fun h => hω h.1
  -- the outer law of the restricted source measure is the outer law
  have hρ' : (ρ.restrict (ι j ⁻¹' O)).map (ι j) = (ρ.map (ι j)).restrict O :=
    (Measure.restrict_map (hι j) (B.hO j)).symm
  have hdis : L ⊗ₘ ℓ = ((ρ.restrict (ι j ⁻¹' O)).map (ι j)).restrict O := by
    rw [hρ', Measure.restrict_restrict (B.hO j), inter_self]
    exact Measure.disintegrate _ _
  have hN0 : (L ⊗ₘ ℓ) (B.Nexc N j) = 0 := by
    rw [Measure.disintegrate]; exact B.hNexc N j
  have hbr : ∀ m, ∀ᵐ p ∂(L ⊗ₘ matchKernel L (B.hψ N j m)), ∃ (Dom : B.𝒯 → Set Xs)
      (Φb : B.𝒯 → Xs → Xs) (Im : B.𝒯 → Set Xs), (∀ T, MeasurableSet (Im T)) ∧
      Pairwise (Function.onFun Disjoint Im) ∧ (∀ T, MapsTo (Φb T) (Dom T) (Im T)) ∧
      (∀ T (E : Set Xs), MeasurableSet E → ℓ p.1 (Dom T ∩ Φb T ⁻¹' E) ≤ B.C₁ * ℓ p.2 E) ∧
      ∀ x, (p.1, x) ∈ Hc j ∩ θ j ⁻¹' Rs j →
        mjOf W Bst (patchHs ι Hc) N j (θ j (p.1, x)) = m →
        ∃ T, x ∈ Dom T ∧ B.Φc N j ((p.1, x), p.2) = Φb T x := by
    intro m
    filter_upwards [B.hbranch N j m hj] with p ⟨Dom, Φb, Im, h1, h2, h3, h4, h5⟩
    exact ⟨Dom, Φb, Im, h1, h2, h3, h4, fun x hx hm => h5 x hx.1 hx.2 hm⟩
  have hdep : ∀ p : (𝒜 × Xs) × 𝒜, p.1 ∈ Hc j ∩ θ j ⁻¹' Rs j →
      B.ψ N j (mjOf W Bst (patchHs ι Hc) N j (θ j p.1)) p.2 =
        B.ψ N j (mjOf W Bst (patchHs ι Hc) N j (θ j p.1)) p.1.1 →
      (p.2, B.Φc N j p) ∉ B.Nexc N j →
      |W j (θ j p.1) + betaP W θ N j (p.2, B.Φc N j p)| ≤ (2 + Real.log 2) - 2 := by
    intro p hp hm hN
    obtain ⟨c, hCq, hb, hb'⟩ := B.hdepthC N j hj p hp.1 hp.2 hm hN
    obtain ⟨d, hd, hde⟩ : ∃ d : ℝ, 0 < d ∧ Real.exp (-(j : ℝ)) = d := ⟨_, Real.exp_pos _, rfl⟩
    rw [hde] at hb hb'
    have hWd : W j (θ j p.1) = -Real.log (d * c.b) := by rw [hb, Real.log_exp, neg_neg]
    have hβd : betaP W θ N j (p.2, B.Φc N j p) = Real.log (d * c.b') := by
      show -W j (θ j (p.2, B.Φc N j p)) = Real.log (d * c.b')
      rw [hb', Real.log_exp]
    rw [hWd, hβd]
    have := (c.toDepthConfig hCq).abs_depth_add_le hd
    simp only [DepthPre.toDepthConfig] at this
    linarith
  have key := Disc38Repair.partner_law_le_of_charts_at (ρ.restrict (ι j ⁻¹' O)) hu hu01 (hι j)
    (hθm j) hHR (B.hO j) (fun y hy => B.hHO j hy.1) (fun ω hω => hθ j ω hω.1) hu0 L ℓ hdis (W j)
    (measurable_mjOf hW Bst (fun i => hι i (hHc i)) N j)
    (fun ω => mjOf_spec W Bst (patchHs ι Hc) N j ω) (B.ψ N j) (B.hψ N j) (B.Φc N j)
    (B.hΦc N j) B.C₁ hbr (betaP W θ N j) (measurable_betaP hW hθm N j) (B.Nexc N j) hN0
    (2 + Real.log 2) hdep
  change (experiment (ρ.restrict (ι j ⁻¹' O)) u (patchV W Bst ι Hc N j) hv K).map
      (fun q => (q.2, B.Φc N j (ι j q.1, q.2))) ≤
    B.Cdom • (ρ.restrict (ι j ⁻¹' O)).map (ι j) at key
  rw [experiment_restrict ρ hOm hu0O] at key
  have hF : Measurable fun q : X × 𝒜 => (q.2, B.Φc N j (ι j q.1, q.2)) :=
    measurable_snd.prodMk ((B.hΦc N j).comp (((hι j).comp measurable_fst).prodMk measurable_snd))
  have hgl2 : Measurable fun q : X × 𝒜 => (q.1, B.gl q.2) :=
    measurable_fst.prodMk (B.hgl.comp measurable_snd)
  have hae : ∀ᵐ q ∂(experiment ρ u (patchV W Bst ι Hc N j) hv K),
      Φ N j (q.1, B.gl q.2) = B.Γ j (q.2, B.Φc N j (ι j q.1, q.2)) := by
    filter_upwards [ae_fst_mem_experiment ρ (hι j (hHc j)) hu0H _ hv K] with q hq
    exact B.hΦ N j q.1 hq q.2
  have hτae : ∀ᵐ ω ∂(ρ.restrict (ι j ⁻¹' O)), B.Γ j (ι j ω) = τ j ω := by
    filter_upwards [ae_restrict_mem hOm] with ω hω
    exact B.hΓι j ω hω
  calc (experiment ρ u (patchV W Bst ι Hc N j) hv (κ N j)).map (Φ N j)
      = ((experiment ρ u (patchV W Bst ι Hc N j) hv K).map fun q => (q.1, B.gl q.2)).map
          (Φ N j) := by rw [B.hκ N j, experiment_kernel_map ρ hu _ hv K B.hgl]
    _ = (experiment ρ u (patchV W Bst ι Hc N j) hv K).map
          (fun q => Φ N j (q.1, B.gl q.2)) := by
        rw [Measure.map_map (hΦm N j) hgl2]; rfl
    _ = (experiment ρ u (patchV W Bst ι Hc N j) hv K).map
          (fun q => B.Γ j (q.2, B.Φc N j (ι j q.1, q.2))) := Measure.map_congr hae
    _ = ((experiment ρ u (patchV W Bst ι Hc N j) hv K).map
          (fun q => (q.2, B.Φc N j (ι j q.1, q.2)))).map (B.Γ j) := by
        rw [Measure.map_map (B.hΓ j) hF]; rfl
    _ ≤ (B.Cdom • (ρ.restrict (ι j ⁻¹' O)).map (ι j)).map (B.Γ j) :=
        Measure.map_mono key (B.hΓ j)
    _ = B.Cdom • (ρ.restrict (ι j ⁻¹' O)).map (τ j) := by
        rw [Measure.map_smul _ (B.hΓ j).aemeasurable, Measure.map_map (B.hΓ j) (hι j)]
        congr 1
        exact Measure.map_congr hτae
    _ ≤ B.Cdom • ρ.map (τ j) := by
        refine Measure.le_iff.2 fun s hs => ?_
        rw [smul_apply, smul_apply, smul_eq_mul, smul_eq_mul]
        exact mul_le_mul_right (Measure.le_iff'.1
          (Measure.map_mono Measure.restrict_le_self (hτ j)) s) _

end PatchBranchIn

end PatchPin

section BuilderGB24

open Dynamics Moduli StratumCharts StageChartsV2 StageCodingV3 StageIncV3
open StratumDisc2 StratumExp Thm18 Thm18.StratumInputs Meas77 StageLossV4 StageForecastV3
  StageTestsV4 StageGoodBlocks StageDiscV7 WitnessLimits DiscreteBuilder GridAtStage
open Thm18.CanonData DiscreteBuilder21 DiscreteBuilder22 DiscreteBuilder23 ChartRestStage Sat10Len

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)} {𝔐 : SurfaceModel g κ A}

/-- **The discrete builder with the global charts, cells and bins constructed** (all other fields
are kept with their classification and quotes, in particular `hgridG`, `pkP`, `hglS`, the patch
layer `M`, `FRp`, `huniP`). Changes:
* the fields `R, 𝒞, cell, hcell, binOf, hbin` are replaced by `C : CodeIn P`, `CI : ChartRestIn …`
  (so `R := CI.toV2`), the selected chart patch `sel` (sent in the message, `cellX`) and `hlblS`
  (the carried labels are the labels of the sources **almost surely**, `skelBase`);
* the inputs of Lemma 8.5 of the patches are `PBI : PatchBranchIn …` (partner exponent pinned,
  `betaP`; branch cover at the selected integer; Lemma 8.5 of the patch is `PatchBranchIn.hdom`);
* `in717` asks the faithful `Stage717.In717F`;
* **order of choices** (tex 4053–4060): the compact restriction `Kc` is a parameter of the stage
  (chosen before the constants `K`, and the plaque charts `P` after the budget); `hgridG` is asked
  only at `Kc`. -/
structure StageRestGB24 (I : StratumInputs 𝔐 μ)
    {Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)}
    {p : ℕ} (P : PlaqueAtlas I.G Wf p) (ν : Measure (unitAreaLocus A))
    [IsFiniteMeasure ν] (hνM : ν (μ.support)ᶜ = 0)
    (hνC : ∀ᵐ x ∂ν, ∀ q : I.G.Mt, I.G.pr q = x → I.G.comp q ∈ I.G.completeC)
    (lab : unitAreaLocus A → Measure (unitAreaLocus A)) (hL : LabelData ν lab)
    (S : Set (Measure (unitAreaLocus A))) (hS : MeasurableSet S) [Fact (ν (lab ⁻¹' S) ≠ 0)]
    (E : Set (unitAreaLocus A)) (W : ℕ → unitAreaLocus A → ℝ) (K : DiscreteConstants)
    (Irt lamI lamJ γ bud : ℝ) (h : ℕ) {dw dq : ℕ}
    (Dl : Measure (unitAreaLocus A) → I.CoordData dw dq) (UseFr : Prop)
    (εb : ℝ≥0∞) (εI C₁ lamB : ℝ)
    (Wst : Measure (unitAreaLocus A) → I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ))
    (Kc : Set ((ℕ × P.𝒜) × (Fin p → ℝ))) (hKc : MeasurableSet Kc) where
  Bst : ℝ
  hBst : 0 < Bst
  /-- (D) the codes of the plaque labels, the patch indices, the cell coordinates and widths
  (`ChartRestStage.CodeIn`, classified there): the matching bins `ψ_m(a)` and the message cells
  are constructed from them (`CodeIn.ψS`, `CodeIn.cellS`, `CodeIn.binOfS`) -/
  C : CodeIn P
  /-- **The used part of the global charts** (`ChartRestStage.ChartRestIn`, classified there;
  constructed on a real plaque atlas by `Sat6Charts.exists_chartRestIn`): the retained set `Rg`,
  the bound on `q_j`, their losses, the first visit `j₀`; `R := CI.toV2`, partner exponent
  `β = betaS`.  `CI.hεG` (the loss of the retained set, uniform in `j`) is of class E, stronger in
  form than the paper's averaged loss (Convention 8.1, tex 2926–2933).  The matching, the branch
  cover of Lemma 8.5 and the depth configuration of Lemma 8.4 are asked patch by patch in `PBI` -/
  CI : ChartRestIn P (stageMeas ν lab S) W Bst C
  /-- (D/G) **the chart patch selected among overlaps, as a function of the plaque datum**
(Definition 9.1(c)(1): the message carries "the chart and frame patches, including the choice among
overlaps", tex 3600–3601; "Use one box at each retained visit … Any further choice of patch among
hits is a restriction", tex 2954–2956): it is sent in the message (`cellX`), so that the patch
named in the message can be decoded (the field `hbinP` of the patch layer `M`). The message also
has to determine the matching integer computed from the hits of that patch, and its bins at this
integer (tex 3603–3604, 3682–3684), whereas `msgS` sends the integer of the global hits; the entry
`Sat7DiscMsg.PatchLayer.sel` codes these data and `hbinP` is then proved
(`Sat7DiscMsg.PatchLayer.toMsg`, used by `StageRestGB24F.toGB24`). -/
  sel : ℕ → ℕ → (ℕ × P.𝒜) × (Fin p → ℝ) → ℕ
  hsel : ∀ N j, Measurable (sel N j)
  /-- (D) **the label carried by the plaque datum is the label of the source, almost surely** ("the
  old label is identical, including the original ergodic label and all transported data constant on
  that section", tex 3023–3025; "The time, the terminal chart and the ergodic label are common side
  information", tex 3687–3689).  The plaque datum carries the label of the earlier point `a_{-j} ω`
  transported by `a_j`, the side information is the label of `ω`; they agree wherever both are
  labels (uniqueness of labels), hence almost surely, not pointwise (for an atlas with labels,
  `hlblS_ae_of_atlas`).  From it the set `lblG0` of the sources with this property is conull; it is
  the side information of `skelBase` -/
  hlblS : ∀ᵐ ω ∂ν, ∀ j, PlaqueAtlasT.earlyPt P j ω ∈ PlaqueAtlasT.hitReg P j →
    C.lblR (PlaqueAtlasT.earlyPt P j ω).1 = lab ω
  hd : K.d = I.G.V.dV
  hE : MeasurableSet E
  w : ℕ
  B : Type
  [mB : MeasurableSpace B]
  [eB : MeasurableEq B]
  /-- (D) the index space is countably generated (needed for the joint leaves `lcJ`) -/
  [cgB : MeasurableSpace.CountablyGenerated B]
  qc : I.G.Mt → B
  hqc : Measurable qc
  φ : (Fin w → ℝ) → ℝ≥0∞
  Ψ : I.G.Mt → (ℝ × ℝ × (Fin dq → ℝ)) × (Fin w → ℝ) → I.G.Mt
  hΨ : ∀ q, Measurable (Ψ q)
  I7 : Sec7Inputs I.G
  /-- (D) one version of the measures `Θ` of (7.7) ("Use one version on each fiber", tex 2705);
  constructed in `Sat13Disc.rayVersion` -/
  hV : Sat13Disc.RayVersion ν lab S (ThetaM I.G φ Ψ qc (lcJ I I7 hqc) lab)
  hLκ : AEMeasurable (fun z => I.G.lift (lab z)) ν
  hfinS : ∀ᵐ z ∂ν, lab z ∈ S → IsFiniteMeasure (lab z)
  /-- (D) the subspaces along which the translations of (7.7) move, at every complete component (the
  frame of `W`, `Sat13Disc.Wfr`; contained in the stage subspace at almost every center) -/
  Wc : Measure (unitAreaLocus A) → I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)
  /-- The section hypothesis of the stage along them (`Sat13Disc.secAt_of_ae_le`) -/
  hWc : ∀ᵐ z ∂ν, lab z ∈ S → I.SecAt (Wc (lab z)) (lab z)
  /-- (D/G) the coordinate facts of (7.7) -/
  C77 : F77.Coord77 I ν lab S Wc qc φ Ψ
  hslS : ∀ᵐ z ∂ν, lab z ∈ S →
    SliceLink (Dl (lab z)) (lab z) qc (lcOf I qc (lab z)) φ Ψ
  /-- (G/D) **the inputs of Lemma 7.17 for the infinite counting lift, in the faithful form**
`Stage717.In717F` (the sheets need only cover the returns, "any event of positive mass at index
zero has images with mass bounded below in some inner sheet along a subsequence of late returns",
tex 2783–2785; classified in `Stage717`) -/
  in717 : ∀ᵐ z ∂ν, lab z ∈ S → Nonempty (Thm18.Stage717.In717F I (lab z) qc φ Ψ)
  Gr : ℕ → Set (unitAreaLocus A)
  hGrm : ∀ J, MeasurableSet (Gr J)
  hGr : Monotone Gr
  hGr_ae' : ∀ᵐ ω ∂(stageMeas ν lab S), ω ∈ ⋃ J, Gr J
  hq : 1 ≤ K.q
  /-- (G) frame of the image space `G^⊥/P` of the allowed maps -/
  gq : ℕ
  Cg : ℕ × P.𝒜 → Matrix (Fin I.G.V.dV) (Fin gq) ℝ
  hCg : Measurable Cg
  /-- (D) the test parameters (fixed at the block length `h`) -/
  Tp : TestPar
  /-- (D) the test parameters of the estimate of Lemma 8.8: those of the tests, with a positive
  relative width where the relative test is omitted (`Q = 0`; `Sat13Disc.relPar`) -/
  Tt : TestPar
  htop : ¬ UseFr → Tp.top = true
  hτr : ¬ UseFr → Tp.τr ≤ Real.exp (-(6 * h))
  /-- (D) the graph-test tolerance is pinned (tex 3874, 3887–3888) -/
  hτ : Tp.τ = Real.exp (-(10 * (h : ℝ)))
  /-- (D) the widths are nonnegative ("fixed admissible widths `c, c_r`", tex 3336; the depth
  of the tests is the actual depth, no depth scale of a bin) -/
  hTp : 0 ≤ Tp.c ∧ 0 ≤ Tp.cr
  /-- (D) the retention share, fixed first ("with arbitrarily small loss", tex 3356) -/
  εR : ℝ≥0∞
  hεR : 0 < εR
  /-- (D) the packing dimension is the dimension of the plaque planes when the frames are used -/
  hm : UseFr → K.m = p + 1
  /-- (D) the first late visit allowed ("the starting index can depend on the widths", tex 4068) -/
  jl₀ : ℕ
  /-- (D/G) **the patch layer**: the patches, their readings and kernels, the selected patch in the
  message (`PatchMsg`, classified there), chosen after the budget -/
  M : PatchMsg (Pt := ℕ × P.𝒜) W Bst
      (fun j => (stageCR P ν hνM hνC lab S CI.toV2).Hs j ∩ lblG0 ν P C lab)
    (msgS (stageCR P ν hνM hνC lab S CI.toV2) (cellX C sel)) lab p ((ℕ × P.𝒜) × (Fin p → ℝ))
  /-- (D) the dimension of the first-row cells of the patches -/
  dP : ℕ
  /-- **The first-row inputs of each patch** (`PatchCharts.PatchFirstRow`, classified there).  Its
  component `hdiff` (`Pr(H_j, f_j ≠ f̃_j) ≪ N^{-2}`, tex 3038–3041) is the first step of the proof
  of Lemma 8.2 for the stage measure, of class E, not G -/
  FRp : ∀ i : Fin M.Kp, PatchFirstRow (stageMeas ν lab S) W Bst (M.ιp i) (M.Hcp i) (dP + 1)
  /-- (D + G) **the uniformity of the hit coordinate of each patch given the label** ("Use one fixed
patch at a time … Given the label at a hit, `z` is uniform on `I`", tex 2937–2945) -/
  huniP : ∀ (i : Fin M.Kp) N j,
    ∀ᵐ a ∂(hitLaw (stageMeas ν lab S) (M.ιp i j) (M.Hcp i j)).fst, ∀ c,
      (hitLaw (stageMeas ν lab S) (M.ιp i j) (M.Hcp i j)).condKernel a
        ((FRp i).cc N j ⁻¹' {c}) = (Fintype.card (Fin (dP + 1) → Fin (N + 1)) : ℝ≥0∞)⁻¹
  /-- (D) "Denote by `𝒜` the standard Borel space of plaque data" (tex 2894): the plaque labels of
  the patches form a standard Borel space (needed for the outer label measure of each patch) -/
  [sb𝒜p : StandardBorelSpace M.𝒜p]
  /-- **The inputs of Lemma 8.5 for each patch** (`PatchBranch`, the fields of `ChartsR` entering
  `ChartsR.hdom`, read in the patch `i`): the outer sections of the patch, its matching bins, the
  identification of the patch kernel with the outer label measure of the patch ("Use the associated
  outer label measure in each one", tex 3684), the corrected partner in the patch and its transport
  to the global earlier points, the branch cover of Lemma 8.5 and the configuration of Lemma 8.4 at
  the **retained** sources (`ι j ω ∈ Rt`), with **the partner exponent pinned** to the actual
  partner depth (`PatchBranchIn`, `betaP`), the branch cover being asked at the selected integer
  only (Lemma 8.5 of the patch is `PatchBranchIn.hdom`) -/
  PBI : ∀ i : Fin M.Kp, PatchBranchIn (stageMeas ν lab S) W Bst (M.ιp i) (M.Hcp i) (FRp i).θ
    (M.κp i) (M.Φp i) (stageCR P ν hνM hνC lab S CI.toV2).ι
    (fun j => (stageCR P ν hνM hνC lab S CI.toV2).ι j ⁻¹' (stageCR P ν hνM hνC lab S CI.toV2).Rt)
    (fun j ω => (stageCR P ν hνM hνC lab S CI.toV2).qn j
      ((stageCR P ν hνM hνC lab S CI.toV2).θ j ((stageCR P ν hνM hνC lab S CI.toV2).ι j ω)))
    (stageCR P ν hνM hνC lab S CI.toV2).Cq (stageCR P ν hνM hνC lab S CI.toV2).j₀
  /-- **The mass hit by no patch** ("A finite family suffices on the retained compact sets", tex
2954; "Choose a positive terminal inner patch first, then compact earlier boxes and the retained
bounds, losing arbitrarily little mass in the average", tex 3678–3679). This is a tightness,
uniform in `j`, of the earlier plaque data of the stage measure: a statement about the earlier laws
`ρ_j` of `ν`, to be derived from the moment bound `hsys` (base points, by Markov's inequality) and
the earlier-law estimates of the frame data, not a stage-independent geometric fact. A finite
family chosen for a dominating measure invariant under `a_{-j}` does **not** give it: `ν` is only
`U`-invariant. asked in the paper's **averaged** form (Convention 8.1, "make the upper limit as
`N → ∞` of the mean discarded mass at most that budget", tex 2926–2933): for all large `N` the
masses hit by no patch at the visits `1 ≤ j ≤ N` sum to at most `N ε_unc`. -/
  εunc : ℝ≥0∞
  hunc : ∀ᶠ N : ℕ in Filter.atTop, ∑ j ∈ Finset.Icc 1 N,
    stageMeas ν lab S ({ω | PlaqueAtlasT.earlyPt P j ω ∈ Kc ∧ PlaqueAtlasT.earlyPt P j ω ∈ CI.Rg} \
      ⋃ i, patchHs (M.ιp i) (M.Hcp i) j) ≤ N * εunc
  /-- (D) the forecast shares of the patches -/
  εFp : Fin M.Kp → ℝ≥0∞
  /-- (D) the forecast shares of the patches are positive -/
  hεFp : ∀ i, 0 < εFp i
  /-- (G) **the plaque label read in a patch is the global plaque label of the source**: on the
  hits of the patch `i`, the global label of the patch label (through `(PBI i).gl`, the map by
  which the partner labels of the patch kernel are global plaque labels, `PatchBranch.hκ`) is the
  global label of the source ("Denote by `𝒜` the standard Borel space of plaque data `a`",
  tex 2894: the plaque datum is intrinsic, the patches differ by their cube coordinates).  With
  it the test objects "computed at the source" (tex 3331) are functions of the data revealed in
  the patch -/
  hglS : ∀ (i : Fin M.Kp) j ω, ω ∈ patchHs (M.ιp i) (M.Hcp i) j →
    (PBI i).gl (M.ιp i j ω).1 = ((stageCR P ν hνM hνC lab S CI.toV2).ι j ω).1
  /-- (D) **the kernel of a realized message is carried by the matching cell** (tex 2864–2872,
  2897–2901: `κ_{m,v}` is the conditional measure on the fibre `ψ_m = v`; "Conditional support on
  the exact fiber follows by a countable separating class of the target", tex 2903–2904).  Asked
  at the sources of `lblG0` (where the carried label is the label of the source).  The fibre
  statement holds off a null, section-saturated set of plaque labels, which is removed from the hit
  regions of the patches ("pulling the conull sets back to the sources before selecting
  witnesses", tex 3687–3689); at a message read in no patch the kernel is zero -/
  hκcell : ∀ N j (ζ ω : unitAreaLocus A), lab ω = lab ζ → ω ∈ lblG0 ν P C lab →
    ω ∈ (stageCR P ν hνM hνC lab S CI.toV2).Hs j →
    ∀ᵐ a ∂(M.κm N ζ j (msgS (stageCR P ν hνM hνC lab S CI.toV2) (cellX C sel) N j ω)),
      a ∈ sameCell C lab N j ζ (msgS (stageCR P ν hνM hνC lab S CI.toV2) (cellX C sel) N j ω)
  /-- (E7 + G) **the inputs of Lemma 8.8 on each patch at every retention, in the paper's order of
  choices and with the paper's exceptional sets** (classification in
  `Disc38Repair.DiscFcInputsLSzE`, `Disc38Repair.AltModelSE`, `Disc38Repair.TestsInRE`). For every
  late start `jl ≥ jl₀`, growth level `J` and retention `Bad₀` of loss `≤ ε_R/2`, **a larger bad
  set `Bad` of loss `≤ ε_R` named by the prover** and, for every patch `i`: a displacement model of
  the patch (data `V_j = (m, a, a')` revealed in the patch: "form the hit processes and the
  integers (8.4) separately in a finite family of cube patches", tex 3683), whose failing retained
  pairs are witnesses **off the pairs violating the small-error requirements**, these having
  vanishing averaged mass in the hit experiment of the patch on the retained sources (tex
  3408–3413; the retained sources are those of the skeleton at `jl, J`: the support of the retained
  density `uOf`), and **off the pairs whose source fails one of the estimates imposed at the
  source** at the scale `u`, of averaged mass `≤ M e^{-cu}` (tex 3502–3505; `AltModelSE.Thr.SL`);
  then packages for every large `u`, every sufficiently small `ζ` and every large `N₀`, with the
  stage's own bump `φ`, coordinates `Ψ` and leaves, the source coordinates `srcCone` and the joint
  tests at the actual depth. Include the terminal points, … flags, kernel frames and quotient
  representatives. Their simultaneous retention costs arbitrarily little" (tex 3359–3364). So the
  prover names the complement `Bad ⊇ Bad₀` of that compact set, inside the retained set `Bad₀ᶜ` of
  the locally symmetric rays, at the cost of the second half of the share `ε_R`. The loss of `Bad`
  is asked in the averaged form of Convention 8.1 (tex 2926–2933). `r` is fixed before the model,
  whose partner rays, limits at late times included, are dilations of rays of retained terminal
  centres (`Disc38Repair.AltModelSE`). -/
  pkP : ∀ jl : ℕ, jl₀ ≤ jl → ∀ (J : ℕ) (Bad₀ : Set ((ℕ × P.𝒜) × (Fin p → ℝ)))
      (_hBad₀ : MeasurableSet Bad₀),
    (∀ j, (stageMeas ν lab S).map ((stageCR P ν hνM hνC lab S CI.toV2).ι j) Bad₀ ≤
      εR / 2) →
    ∀ (r : ℝ) (hr : 0 < r), (∀ y, y ∉ Bad₀ →
      LocSymBall (ThetaM I.G φ Ψ qc (lcJ I I7 hqc) lab
        (I.G.sec (PlaqueAtlasT.toZero P y.1.1 y))) r) →
    ∃ Bad : Set ((ℕ × P.𝒜) × (Fin p → ℝ)), Bad₀ ⊆ Bad ∧ MeasurableSet Bad ∧
      (∀ᶠ N : ℕ in Filter.atTop, ∑ j ∈ Finset.Icc 1 N,
        (stageMeas ν lab S).map ((stageCR P ν hνM hνC lab S CI.toV2).ι j) Bad ≤
          N * εR) ∧
    ∀ i : Fin M.Kp, Disc38Repair.DiscFcInputsLSzE (D := stageCR P ν hνM hνC lab S CI.toV2)
      (fun j => patchHs (M.ιp i) (M.Hcp i) j) (patchV W Bst (M.ιp i) (M.Hcp i)) dP (FRp i).cell
      (M.Φp i) Bad r
      (objN I P ν hνM hνC lab S CI.toV2 Cg hCg) Tt (srcCone I.G P) φ
      (fun q => lcJ I I7 hqc (lab (I.G.pr q)) (qc q)) Ψ C77.hφ C77.hφ1 hr
      (fun N j => {ω | 0 < (stageCR P ν hνM hνC lab S CI.toV2).uOf
        (Kc ∩ StageLossV4.ChartsR.Kg (stageCR P ν hνM hνC lab S CI.toV2)
          (Gb7 I.G P hd K.KJ lamB γ lamI εI C₁ h jl) jl) (Gr J) N j ω})
      (FRp i).measurable_patchV (M.κp i) (PBI i).gl
  /-- (proved: `Sat13Disc.okd_relPar_iff`) at the hits of a patch the two sets of tests succeed for
  the same partners ("Omit the relative test if `Q = 0`", tex 3343) -/
  hTt : ∀ (i : Fin M.Kp) (j : ℕ), ∀ ω ∈ patchHs (M.ιp i) (M.Hcp i) j,
    ω ∈ (stageCR P ν hνM hνC lab S CI.toV2).Hs j → ∀ a,
      (OKd (objN I P ν hνM hνC lab S CI.toV2 Cg hCg) Tt j ω a ↔
        OKd (objN I P ν hνM hνC lab S CI.toV2 Cg hCg) Tp j ω a)
  /-- (order of choices) the shares of the source restrictions, the uncovered mass, the partner
retention of all patches and the forecasts of all patches are below half the budget (the other half
is the share of the compact and growth restrictions: "Choose the compact bounds and coarse patches
to meet their share of this budget", tex 4056–4057). the factor `∑ C_dom` multiplies `ε_R` only.
`ε_R` is chosen after all patches -/
  hbud : (CI.toV2.ηq + CI.toV2.εG) + εb + εunc +
    (∑ i, (PBI i).Cdom) * εR +
    ∑ i, εFp i < ENNReal.ofReal (bud / 2)
  /-- **The grid on the skeleton with the selected patch**, with the frames on the retained good
  candidates only (`PlaneFramesIn` on `retGood`), at the compact restriction `Kc` chosen before the
  constants ("Only the charts, frame bounds and coarse partition enter the per-step constant", tex
  4062–4063) and every growth level `J` and retention `Bad`. At `k = 2n` (`¬ UseFr`) the row frames
  are given for each ergodic label `ζ`, on the good candidates of that label (`Sk.Lab ζ`): the
  frame `Sf` spans the relative stabilizer `S(η)` of the label ("conditional on one original
  ergodic label", tex 3591; "`R = ℝy' + S`", tex 3814), of which only the dimension is fixed on a
  stage. The tests of Lemma 9.6 are made for two groups of coordinates, each with its own mesh
  (`NearTwoMesh.NearTwo`): the full plane of the plaque, and a second space, for the paper the
  absolute plane ("The absolute plane", "The full plane", tex 3871–3894); the grid coordinates
  `Gp.z` are the coordinates of the planes in units of the mesh of their group. The objects of
  group 2 are those of the plaque (`Disc38AbsTest`: the absolute plane `P = πD` in the image of the
  absolute projector, frame `absProj · F · L`, increment `absProj · gIncL · L`, induced map
  `Π B Π + (1 − Π)`, pairing `Ω`, second row of the plaque, test scale `κ₂ c D_j`), given by
  `Disc38AbsTest.AbsData` (the coordinates `L` of a complement of `S = D ∩ K` in `D`, its left
  inverse modulo `K`, the lower bound of `π` on it, "`P'` is the graph of `H` over `P`", tex 3069)
  and `Disc38AbsTest.NearTwoP` (for each group: coordinates, mesh, test inputs `NearTestsGrp`). The
  partners are those of the success sets of the skeleton (`Suc`: "the partners for which the
  correction of Section 8.3 and all joint tests succeed", tex 3610–3612) in the matching cell of
  the message (`sameCell`; "match to an independent draw … with the same exact `η`, the same
  working patches and the same cell", tex 2864–2872). The restriction to the cell is needed: a
  partner on an exact rank-one perturbation of the plane of any size, or on the same plane with a
  small second row, passes all joint tests. The field `hκcell` carries the kernels to the cell. The
  incidence inputs are `Sat6Inc.IncPinnedJ`, with an outer label measure for each visit: with one
  measure for all visits the retained masses would be summable over the visits -/
  hgridG : ∀ jl : ℕ, jl₀ ≤ jl → ∀ (J : ℕ)
      (Bad : Set ((ℕ × P.𝒜) × (Fin p → ℝ))) (hBad : MeasurableSet Bad),
      ∃ (Gp : ChartGridPin (skel24 I P ν hνM hνC lab hL S hS CI sel hsel hlblS hd hE Cg hCg
          Tp (hKc.inter (ChartsR.measurableSet_Kg (stageCR P ν hνM hνC lab S CI.toV2)
            (mGb7 I.G P hd K.KJ lamB γ lamI εI C₁ h jl) jl)) (hGrm J) hBad M) h)
        (Rn : ℝ),
        0 ≤ Rn ∧
        (∀ N, Nonempty (Sat6Inc.IncPinnedJ (skel24 I P ν hνM hνC lab hL S hS CI sel hsel hlblS hd hE Cg hCg
          Tp (hKc.inter (ChartsR.measurableSet_Kg (stageCR P ν hνM hνC lab S CI.toV2)
            (mGb7 I.G P hd K.KJ lamB γ lamI εI C₁ h jl) jl)) (hGrm J) hBad M)
          N Irt γ lamI (PlaqueAtlasT.earlyPt P) (Fstr I.G P) εI C₁)) ∧
        (∃ Ab : Disc38AbsTest.AbsData I.G P hd W
            (fun N j => (skel24 I P ν hνM hνC lab hL S hS CI sel hsel hlblS hd hE Cg
              hCg Tp (hKc.inter (ChartsR.measurableSet_Kg (stageCR P ν hνM hνC lab S CI.toV2)
                (mGb7 I.G P hd K.KJ lamB γ lamI εI C₁ h jl) jl)) (hGrm J) hBad M).Ret N j) h
            (fun N j ω => (skel24 I P ν hνM hνC lab hL S hS CI sel hsel hlblS hd hE Cg
              hCg Tp (hKc.inter (ChartsR.measurableSet_Kg (stageCR P ν hνM hνC lab S CI.toV2)
                (mGb7 I.G P hd K.KJ lamB γ lamI εI C₁ h jl) jl)) (hGrm J) hBad M).Suc N j ω ∩
              sameCell C lab N j ω (msgS (stageCR P ν hνM hνC lab S CI.toV2) (cellX C sel) N j ω)),
          Nonempty (Disc38AbsTest.NearTwoP (skel24 I P ν hνM hνC lab hL S hS CI sel hsel hlblS
            hd hE Cg
          hCg Tp (hKc.inter (ChartsR.measurableSet_Kg (stageCR P ν hνM hνC lab S CI.toV2)
            (mGb7 I.G P hd K.KJ lamB γ lamI εI C₁ h jl) jl)) (hGrm J) hBad M)
          (grid24 I P ν hνM hνC lab hL S hS CI sel hsel hlblS hd hE Cg hCg Tp
            (hKc.inter (ChartsR.measurableSet_Kg (stageCR P ν hνM hνC lab S CI.toV2)
              (mGb7 I.G P hd K.KJ lamB γ lamI εI C₁ h jl) jl)) (hGrm J) hBad M Gp) Rn
          (EplS I.G P hd) (planeOf I.G P hd)
          (fun N j ω => (skel24 I P ν hνM hνC lab hL S hS CI sel hsel hlblS hd hE Cg
              hCg Tp (hKc.inter (ChartsR.measurableSet_Kg (stageCR P ν hνM hνC lab S CI.toV2)
                (mGb7 I.G P hd K.KJ lamB γ lamI εI C₁ h jl) jl)) (hGrm J) hBad M).Suc N j ω ∩
              sameCell C lab N j ω (msgS (stageCR P ν hνM hνC lab S CI.toV2) (cellX C sel) N j ω))
          (fun _ j ω => coneMatK I.G P hd (PlaqueAtlasT.earlyPt P j ω).1)
          (fun _ j ω a => gIncLK I.G P hd (PlaqueAtlasT.earlyPt P j ω).1 a)
          (fun _ j ω => srcCone I.G P j ω) (omK I.G hd)
          (testScaleD W Tp)
          (Disc38AbsTest.amAbs I.G hd)
          (fun _ j ω => Disc38AbsTest.eplAbs I.G P hd Ab.L (PlaqueAtlasT.earlyPt P j ω).1)
          (Disc38AbsTest.pplAbs I.G P hd)
          (fun _ j ω => Disc38AbsTest.frAbs I.G P hd Ab.L (PlaqueAtlasT.earlyPt P j ω).1)
          (fun _ j ω a => Disc38AbsTest.giAbs I.G P hd Ab.L (PlaqueAtlasT.earlyPt P j ω).1 a)
          (fun _ j ω => Ab.Lr (PlaqueAtlasT.earlyPt P j ω).1 *ᵥ srcCone I.G P j ω)
          (omK I.G hd)
          (fun _ j ω => rowCast I.G hd (labRow I.G P (PlaqueAtlasT.earlyPt P j ω).1))
          (Disc38AbsTest.ρsAbs W Tp Ab.κ₂))) ∧
        (∀ N j ω, ω ∈ (skel24 I P ν hνM hνC lab hL S hS CI sel hsel hlblS hd hE Cg hCg Tp
            (hKc.inter (ChartsR.measurableSet_Kg (stageCR P ν hνM hνC lab S CI.toV2)
              (mGb7 I.G P hd K.KJ lamB γ lamI εI C₁ h jl) jl)) (hGrm J) hBad M).Ret N j →
          ω ∈ (skel24 I P ν hνM hνC lab hL S hS CI sel hsel hlblS hd hE Cg hCg Tp
            (hKc.inter (ChartsR.measurableSet_Kg (stageCR P ν hνM hνC lab S CI.toV2)
              (mGb7 I.G P hd K.KJ lamB γ lamI εI C₁ h jl) jl)) (hGrm J) hBad M).Ret N (j + h) →
          ∀ a ∈ Prod.mk ω ⁻¹' sucDN I P ν hνM hνC lab S CI.toV2 Cg hCg Tp N j
            ∩ sameCell C lab N j ω (msgS (stageCR P ν hνM hνC lab S CI.toV2) (cellX C sel) N j ω),
          IsUnit (annL I.G.V (labFrame I.G P (PlaqueAtlasT.earlyPt P j ω).1)
            (labFrame I.G P a)).det) ∧
        (UseFr → Nonempty (PlaneFramesIn (skel24 I P ν hνM hνC lab hL S hS CI sel hsel hlblS hd hE
          Cg hCg Tp (hKc.inter (ChartsR.measurableSet_Kg (stageCR P ν hνM hνC lab S CI.toV2)
            (mGb7 I.G P hd K.KJ lamB γ lamI εI C₁ h jl) jl)) (hGrm J) hBad M) h
          (retGood (skel24 I P ν hνM hνC lab hL S hS CI sel hsel hlblS hd hE Cg hCg Tp
            (hKc.inter (ChartsR.measurableSet_Kg (stageCR P ν hνM hνC lab S CI.toV2)
              (mGb7 I.G P hd K.KJ lamB γ lamI εI C₁ h jl) jl)) (hGrm J) hBad M) h
            (fun _ j ω => ω ∈ (stageCR P ν hνM hνC lab S CI.toV2).Hs j ∧
              ω ∈ Gb7 I.G P hd K.KJ lamB γ lamI εI C₁ h jl j ∧ jl ≤ j))
          (EplS I.G P hd))) ∧
        (¬ UseFr → ∀ ζ : unitAreaLocus A,
          ∃ Fr : Sat6Row.RowFramesSc (skel24 I P ν hνM hνC lab hL S hS CI sel hsel hlblS hd hE Cg
          hCg Tp (hKc.inter (ChartsR.measurableSet_Kg (stageCR P ν hνM hνC lab S CI.toV2)
            (mGb7 I.G P hd K.KJ lamB γ lamI εI C₁ h jl) jl)) (hGrm J) hBad M) h lamJ γ
          (fun a : ℕ × P.𝒜 => rowCast I.G hd (labRow I.G P a))
          (fun N j ω => ω ∈ (skel24 I P ν hνM hνC lab hL S hS CI sel hsel hlblS hd hE Cg hCg Tp
            (hKc.inter (ChartsR.measurableSet_Kg (stageCR P ν hνM hνC lab S CI.toV2)
              (mGb7 I.G P hd K.KJ lamB γ lamI εI C₁ h jl) jl)) (hGrm J) hBad M).Lab ζ ∧
            retGood (skel24 I P ν hνM hνC lab hL S hS CI sel hsel hlblS hd hE Cg hCg Tp
            (hKc.inter (ChartsR.measurableSet_Kg (stageCR P ν hνM hνC lab S CI.toV2)
              (mGb7 I.G P hd K.KJ lamB γ lamI εI C₁ h jl) jl)) (hGrm J) hBad M) h
            (fun _ j ω => ω ∈ (stageCR P ν hνM hνC lab S CI.toV2).Hs j ∧
              ω ∈ Gb7 I.G P hd K.KJ lamB γ lamI εI C₁ h jl j ∧ jl ≤ j) N j ω)
          (fun N j ω => (skel24 I P ν hνM hνC lab hL S hS CI sel hsel hlblS hd hE Cg hCg Tp
            (hKc.inter (ChartsR.measurableSet_Kg (stageCR P ν hνM hνC lab S CI.toV2)
              (mGb7 I.G P hd K.KJ lamB γ lamI εI C₁ h jl) jl)) (hGrm J) hBad M).Suc N j ω ∩
              sameCell C lab N j ω (msgS (stageCR P ν hνM hνC lab S CI.toV2) (cellX C sel) N j ω)),
          ∀ N j ω, ω ∈ (skel24 I P ν hνM hνC lab hL S hS CI sel hsel hlblS hd hE Cg hCg Tp
            (hKc.inter (ChartsR.measurableSet_Kg (stageCR P ν hνM hνC lab S CI.toV2)
              (mGb7 I.G P hd K.KJ lamB γ lamI εI C₁ h jl) jl)) (hGrm J) hBad M).Lab ζ →
            retGood (skel24 I P ν hνM hνC lab hL S hS CI sel hsel hlblS hd hE Cg
            hCg Tp (hKc.inter (ChartsR.measurableSet_Kg (stageCR P ν hνM hνC lab S CI.toV2)
              (mGb7 I.G P hd K.KJ lamB γ lamI εI C₁ h jl) jl)) (hGrm J) hBad M) h
            (fun _ j ω => ω ∈ (stageCR P ν hνM hνC lab S CI.toV2).Hs j ∧
              ω ∈ Gb7 I.G P hd K.KJ lamB γ lamI εI C₁ h jl j ∧ jl ≤ j) N j ω →
            ∀ c, I.G.V.absP (labFrame I.G P (PlaqueAtlasT.earlyPt P j ω).1 *ᵥ c) = 0 →
              ∃ c', rowCast I.G hd (labFrame I.G P (PlaqueAtlasT.earlyPt P j ω).1 *ᵥ c) =
                Fr.Sf *ᵥ c') ∧
        4 * Gp.n + 2 * K.d ≤ K.B ∧ Gp.Bk + 2 * Gp.nI ≤ K.B ∧
        Gp.Ckl * (2 * Gp.Rg + 2) ^ Gp.n *
          (2 ^ K.d * (2 * (K.C₀ + K.C * K.a₀) / K.a₀) ^ K.d * Gp.Cj ^ K.d) ≤ K.Cgap ∧
        Gp.Cks * (2 * (Rn + 1) + 2) ^ Gp.n ≤ K.Crest

attribute [instance] StageRestGB24.mB
  StageRestGB24.eB StageRestGB24.cgB StageRestGB24.sb𝒜p

end BuilderGB24

section ConvGB24

open Dynamics Moduli StratumCharts StageChartsV2 StageCodingV3 StageIncV3
open StratumDisc2 StratumExp Thm18 Thm18.StratumInputs Meas77 StageLossV4 StageForecastV3
  StageTestsV4 StageGoodBlocks StageDiscV7 WitnessLimits DiscreteBuilder GridAtStage
open Thm18.CanonData DiscreteBuilder21 DiscreteBuilder22 DiscreteBuilder23 ChartRestStage Sat10Len

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)} {𝔐 : SurfaceModel g κ A}

variable {I : StratumInputs 𝔐 μ} {Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)} {p : ℕ}
  {P : PlaqueAtlas I.G Wf p} {ν : Measure (unitAreaLocus A)} [IsFiniteMeasure ν]
  {hνM : ν (μ.support)ᶜ = 0}
  {hνC : ∀ᵐ x ∂ν, ∀ q : I.G.Mt, I.G.pr q = x → I.G.comp q ∈ I.G.completeC}
  {lab : unitAreaLocus A → Measure (unitAreaLocus A)} {hL : LabelData ν lab}
  {S : Set (Measure (unitAreaLocus A))} {hS : MeasurableSet S} [Fact (ν (lab ⁻¹' S) ≠ 0)]
  {E : Set (unitAreaLocus A)} {W : ℕ → unitAreaLocus A → ℝ} {K : DiscreteConstants}
  {Irt lamI lamJ γ bud : ℝ} {h : ℕ} {dw dq : ℕ} {Dl : Measure (unitAreaLocus A) → I.CoordData dw dq}
  {UseFr : Prop} {εb : ℝ≥0∞} {εI C₁ lamB : ℝ}
  {Wst : Measure (unitAreaLocus A) → I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)}
  {Kc : Set ((ℕ × P.𝒜) × (Fin p → ℝ))} {hKc : MeasurableSet Kc}

/-- **Lemma 8.5 for each patch, derived**: `PatchBranchIn.hdom` with the reading, hit region and
transport of the first-row inputs `FRp i` and the retained sources `ι j ω ∈ Rt` (whose bound
`q_j ≤ C_q` is `ChartsR.mem_Rt_iff`). -/
theorem StageRestGB24.hdomP
    (T : StageRestGB24 I P ν hνM hνC lab hL S hS E W K Irt lamI lamJ γ bud h Dl UseFr εb εI C₁
      lamB Wst Kc hKc) (i : Fin T.M.Kp) (N j : ℕ) (hj : (stageCR P ν hνM hνC lab S T.CI.toV2).j₀ ≤
        j)
    (u : unitAreaLocus A → ℝ) (hu : Measurable u) (hu01 : ∀ ω, u ω ∈ Icc (0 : ℝ) 1)
    (huH : ∀ ω, u ω ≤ (patchHs (T.M.ιp i) (T.M.Hcp i) j ∩
      (stageCR P ν hνM hνC lab S T.CI.toV2).ι j ⁻¹' (stageCR P ν hνM hνC lab S
        T.CI.toV2).Rt).indicator 1 ω) :
    (experiment (stageMeas ν lab S) u (patchV W T.Bst (T.M.ιp i) (T.M.Hcp i) N j)
      ((T.FRp i).measurable_patchV N j) (T.M.κp i N j)).map (T.M.Φp i N j) ≤
      (T.PBI i).Cdom • (stageMeas ν lab S).map ((stageCR P ν hνM hνC lab S T.CI.toV2).ι j) :=
  (T.PBI i).hdom (T.FRp i).hι (T.FRp i).hHc (T.FRp i).hθm (T.FRp i).hθ (T.FRp i).hW
    (fun j => (stageCR P ν hνM hνC lab S T.CI.toV2).hι j
      (stageCR P ν hνM hνC lab S T.CI.toV2).measurableSet_Rt)
    (fun j ω hω => (((stageCR P ν hνM hνC lab S T.CI.toV2).mem_Rt_iff
      ((stageCR P ν hνM hνC lab S T.CI.toV2).htmι j ω)).1 hω).1)
    (stageCR P ν hνM hνC lab S T.CI.toV2).hι (T.M.hΦp i) hj hu hu01 huH _

/-- the forecast shares of the patches are finite (from the budget) -/
lemma StageRestGB24.εFp_ne_top
    (T : StageRestGB24 I P ν hνM hνC lab hL S hS E W K Irt lamI lamJ γ bud h Dl UseFr εb εI C₁
      lamB Wst Kc hKc) (i : Fin T.M.Kp) : T.εFp i ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    ((Finset.single_le_sum (f := T.εFp) (fun _ _ => zero_le) (Finset.mem_univ i)).trans
      (le_add_self.trans T.hbud.le))

/-- the retained sources of the skeleton at the late start `jl` and the growth level `J`: the
support of the retained density (`ChartsR.uOf` with the compact restriction `Kc`, the good
blocks and late visits `Kg`, the retained bounds `Rt` and the growth restriction `Gr J`) -/
def StageRestGB24.retSrc
    (T : StageRestGB24 I P ν hνM hνC lab hL S hS E W K Irt lamI lamJ γ bud h Dl UseFr εb εI C₁
      lamB Wst Kc hKc) (jl J : ℕ) (N j : ℕ) : Set (unitAreaLocus A) :=
  {ω | 0 < (stageCR P ν hνM hνC lab S T.CI.toV2).uOf
    (Kc ∩ StageLossV4.ChartsR.Kg (stageCR P ν hνM hνC lab S T.CI.toV2)
      (Gb7 I.G P T.hd K.KJ lamB γ lamI εI C₁ h jl) jl) (T.Gr J) N j ω}

/-- **Lemma 8.8 for each patch, derived, off an exceptional set of averaged mass at most
`ε_F / 2`**: for every late start, growth level and retention `Bad₀` of loss `≤ ε_R/2` with a
common radius of the locally symmetric rays there is a larger retention `Bad` of averaged loss
`≤ ε_R` (the compact retention of the prover, field `pkP`, tex 3353–3364) and for every patch `i`
measurable sets `Exc N j` of pairs whose averaged mass in the hit experiment of the patch on the
retained sources is at most `ε_F,i / 2` for large `N`, and a forecast of the patch for the failing
retained pairs off `Exc` whose test field holds (the strip estimates on the patch,
`TestsInP.tests`) and with `(M₀ + 1) s_F ≤ ε_F,i / 2` (`Disc38Repair.exists_shareE` from `pkP`).
The frame injectivity and the section identity are `stratum_hF`, `stratum_hsec` at global hits; the
label identification is `hglS`; the scale relation `e^m D_j ≥ e^{-2}` is the matching rule of the
patch (`mjOf_spec`). -/
theorem StageRestGB24.FGp
    (T : StageRestGB24 I P ν hνM hνC lab hL S hS E W K Irt lamI lamJ γ bud h Dl UseFr εb εI C₁
      lamB Wst Kc hKc) (jl : ℕ) (hjl : T.jl₀ ≤ jl) (J : ℕ)
    (Bad₀ : Set ((ℕ × P.𝒜) × (Fin p → ℝ))) (hBad₀ : MeasurableSet Bad₀)
    (hBadj₀ : ∀ j, (stageMeas ν lab S).map ((stageCR P ν hνM hνC lab S T.CI.toV2).ι j) Bad₀ ≤
      T.εR / 2)
    {r : ℝ} (hr : 0 < r) (hl₀ : ∀ y, y ∉ Bad₀ →
      LocSymBall (ThetaM I.G T.φ T.Ψ T.qc (lcJ I T.I7 T.hqc) lab
        (I.G.sec (PlaqueAtlasT.toZero P y.1.1 y))) r) :
    ∃ Bad : Set ((ℕ × P.𝒜) × (Fin p → ℝ)), MeasurableSet Bad ∧
      (∀ᶠ N : ℕ in Filter.atTop, ∑ j ∈ Finset.Icc 1 N,
        (stageMeas ν lab S).map ((stageCR P ν hνM hνC lab S T.CI.toV2).ι j) Bad ≤
          N * T.εR) ∧
    ∀ i : Fin T.M.Kp, ∃ Exc : ℕ → ℕ → Set (unitAreaLocus A × (ℕ × P.𝒜)),
      (∀ N j, MeasurableSet (Exc N j)) ∧
      (∀ᶠ N : ℕ in atTop,
        ∑ j ∈ (Finset.Icc 1 N).filter
            (fun j => (stageCR P ν hνM hνC lab S T.CI.toV2).j₀ ≤ j),
          hitE (stageMeas ν lab S)
            (fun N j => patchHs (T.M.ιp i) (T.M.Hcp i) j ∩ T.retSrc jl J N j)
            (patchV W T.Bst (T.M.ιp i) (T.M.Hcp i)) (T.FRp i).measurable_patchV (T.M.κp i) N j
            (Exc N j) ≤ N * (T.εFp i / 2)) ∧
      ∃ F : PatchForecast (stageMeas ν lab S) (fun _ j => patchHs (T.M.ιp i) (T.M.Hcp i) j)
        (patchV W T.Bst (T.M.ιp i) (T.M.Hcp i)) (T.FRp i).measurable_patchV (T.M.κp i) T.dP
        (T.FRp i).cell
        (fun N j => sucDN I P ν hνM hνC lab S T.CI.toV2 T.Cg T.hCg T.Tp N j ∪ Exc N j ∪
          T.M.Φp i N j ⁻¹' Bad ∪ ((stageCR P ν hνM hνC lab S T.CI.toV2).Hs j)ᶜ ×ˢ univ)
        (stageCR P ν hνM hνC lab S T.CI.toV2).j₀,
        F.Tests ∧ ((F.M₀ : ℝ≥0∞) + 1) * F.sF ≤ T.εFp i / 2 := by
  obtain ⟨Bad, -, hBad, hBadj, hpk⟩ := T.pkP jl hjl J Bad₀ hBad₀ hBadj₀ r hr hl₀
  refine ⟨Bad, hBad, hBadj, fun i => ?_⟩
  have : StandardBorelSpace (unitAreaLocus A) :=
    GeomAtlas.standardBorelSpace_unitAreaLocus (g := g) (κ := κ)
  obtain ⟨Exc, e1, e2, F, e3, e4⟩ := Disc38Repair.exists_shareE
    (fun N j => (inferInstance : IsMarkovKernel (T.M.κp i N j)))
    (hpk i)
    (fun j ω hω c hc => stratum_hF I.G P (stageMeas_ac ν hνM) (ae_stageMeas_of_ae ν hνC) T.CI.toV2
      T.Cg T.hCg j ω hω c hc)
    (fun j ω hω => stratum_hsec I.G P (stageMeas_ac ν hνM) (ae_stageMeas_of_ae ν hνC) T.CI.toV2
      T.Cg T.hCg j ω hω)
    (fun _ j ω hω => T.hglS i j ω hω)
    (fun N j ω _ => mjOf_spec W T.Bst _ N j ω) (T.M.hΦp i) hBad
    (fun j => T.M.hιp i j (T.M.hHcp i j)) (T.FRp i).hcell (T.hεFp i) (T.εFp_ne_top i)
  refine ⟨Exc, e1, e2, Sat13Disc.congrSuc F fun N j q hq => ?_, e3, e4⟩
  have h1 : q.1 ∈ (stageCR P ν hνM hνC lab S T.CI.toV2).Hs j →
      (q ∈ testSucD (objN I P ν hνM hνC lab S T.CI.toV2 T.Cg T.hCg) T.Tt N j ↔
        q ∈ testSucD (objN I P ν hνM hνC lab S T.CI.toV2 T.Cg T.hCg) T.Tp N j) := fun h =>
    T.hTt i j q.1 hq h q.2
  by_cases h : q.1 ∈ (stageCR P ν hνM hνC lab S T.CI.toV2).Hs j
  · exact or_congr (or_congr (or_congr (h1 h) Iff.rfl) Iff.rfl) Iff.rfl
  · exact iff_of_true (Or.inr ⟨h, mem_univ _⟩) (Or.inr ⟨h, mem_univ _⟩)

end ConvGB24

section ConsumerGB24

open Dynamics Moduli StratumCharts StageChartsV2 StageCodingV3 StageIncV3
open StratumDisc2 StratumExp Thm18 Thm18.StratumInputs Meas77 StageLossV4 StageForecastV3
  StageTestsV4 StageGoodBlocks StageDiscV7 WitnessLimits DiscreteBuilder GridAtStage
open Thm18.CanonData DiscreteBuilder21 DiscreteBuilder22 DiscreteBuilder23 ChartRestStage Sat10Len

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)} {𝔐 : SurfaceModel g κ A}

variable {I : StratumInputs 𝔐 μ} {Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)} {p : ℕ}
  {P : PlaqueAtlas I.G Wf p} {ν : Measure (unitAreaLocus A)} [IsFiniteMeasure ν]
  {hνM : ν (μ.support)ᶜ = 0}
  {hνC : ∀ᵐ x ∂ν, ∀ q : I.G.Mt, I.G.pr q = x → I.G.comp q ∈ I.G.completeC}
  {lab : unitAreaLocus A → Measure (unitAreaLocus A)} {hL : LabelData ν lab}
  {S : Set (Measure (unitAreaLocus A))} {hS : MeasurableSet S} [Fact (ν (lab ⁻¹' S) ≠ 0)]
  {E : Set (unitAreaLocus A)} {W : ℕ → unitAreaLocus A → ℝ} {K : DiscreteConstants}
  {Irt lamI lamJ γ bud : ℝ} {h : ℕ} {dw dq : ℕ} {Dl : Measure (unitAreaLocus A) → I.CoordData dw dq}
  {UseFr : Prop} {εb : ℝ≥0∞} {εI C₁ lamB : ℝ}
  {Wst : Measure (unitAreaLocus A) → I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)}
  {Kc : Set ((ℕ × P.𝒜) × (Fin p → ℝ))} {hKc : MeasurableSet Kc}

/-- **Lemma 7.17 at the terminal points with label in `S`**: `h77S` from `C77`, `h717S` from
`in717`. -/
theorem StageRestGB24.hlocS
    (T : StageRestGB24 I P ν hνM hνC lab hL S hS E W K Irt lamI lamJ γ bud h Dl
      UseFr εb εI C₁ lamB Wst Kc hKc)
    (hR : ∀ z ∈ I.G.V.K, Nonempty (I.G.RelTransDomain z)) (hdeck : I.G.DeckPermutesComponents)
    (hμ : IsAffineInvariantMeasure (abelianPeriodDim g m) A μ)
    (herg : ErgodicSMul SL(2, ℝ) (unitAreaLocus A) μ)
    (hsec : ∀ᵐ z ∂ν, lab z ∈ S → I.SecAt (Wst (lab z)) (lab z))
    (hc : ∀ᵐ z ∂ν, lab z ∈ S → ∀ᵐ q ∂(I.G.lift (lab z)), I.G.comp q ∈ I.G.completeC)
    (hlf : ∀ᵐ z ∂ν, lab z ∈ S → StageRelV7.RelLabelFacts I (lab z))
    (hgen : ∀ᵐ z ∂ν, ∀ f : unitAreaLocus A →ᵇ ℝ, Filter.Tendsto (fun T : ℝ =>
      (∫ t in (0 : ℝ)..T, ∫ x, f (SL2.aSL (-t) • x) ∂(lab z)) / T) Filter.atTop
      (nhds (∫ x, f x ∂μ)))
    (halt : ∀ η ∈ S, I.CaseAt (I.DiscC ((Dl η).zetaU η)) η) :
    ∀ᵐ x ∂ν, lab x ∈ S →
      LocSym (ThetaM I.G T.φ T.Ψ T.qc (lcJ I T.I7 T.hqc) lab (I.G.sec x)) := by
  refine Sat13Disc.ae_locSym_sec_of_version ν hνM hL hS T.φ T.Ψ T.qc (lcJ I T.I7 T.hqc) T.hV
    T.hLκ ?_
  filter_upwards [T.hfinS, T.C77.h77S T.I7 T.hqc T.hfinS T.hWc hc, T.hslS, hc,
    Stage717.h717S_of_in717F hR hdeck hμ herg T.hqc T.hΨ T.C77 T.I7 T.hfinS T.hWc hc hlf hgen
      T.in717] with z h1 h2 h3 h4 h5 hzS
  have := h1 hzS
  filter_upwards [ae_locSym_lcOf (Dl (lab z)) (lab z) T.I7 T.hqc T.φ T.Ψ T.hΨ (h2 hzS) (h3 hzS)
    (h4 hzS) (h5 hzS) (halt _ hzS), ae_locSym_lcJ_iff T.I7 T.hqc (lab z) T.φ T.Ψ] with q hq hiff
  exact hiff.2 hq

private lemma eucl_rowCast24 (G : Cover (g := g) (κ := κ) μ) {K : DiscreteConstants}
    (hd : K.d = G.V.dV) (v : Fin G.V.dV → ℝ) : eucl (rowCast G hd v) = eucl v := by
  unfold eucl dotProduct rowCast
  congr 1
  exact Equiv.sum_comp (finCongr hd) (fun i => v i * v i)

private lemma rowCast_comb24 (G : Cover (g := g) (κ := κ) μ) {K : DiscreteConstants}
    (hd : K.d = G.V.dV) (u v w : Fin G.V.dV → ℝ) (t : ℝ) :
    rowCast G hd u - t • rowCast G hd v - rowCast G hd w = rowCast G hd (u - t • v - w) := by
  funext i
  simp [rowCast]

end ConsumerGB24
section ExperimentGB24

open Dynamics Moduli StratumCharts StageChartsV2 StageCodingV3 StageIncV3
open StratumDisc2 StratumExp Thm18 Thm18.StratumInputs Meas77 StageLossV4 StageForecastV3
  StageTestsV4 StageGoodBlocks StageDiscV7 WitnessLimits DiscreteBuilder GridAtStage
open Thm18.CanonData DiscreteBuilder21 DiscreteBuilder22 DiscreteBuilder23 ChartRestStage Sat10Len

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)} {𝔐 : SurfaceModel g κ A}

variable {I : StratumInputs 𝔐 μ} {Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)} {p : ℕ}
  {P : PlaqueAtlas I.G Wf p} {ν : Measure (unitAreaLocus A)} [IsFiniteMeasure ν]
  {hνM : ν (μ.support)ᶜ = 0}
  {hνC : ∀ᵐ x ∂ν, ∀ q : I.G.Mt, I.G.pr q = x → I.G.comp q ∈ I.G.completeC}
  {lab : unitAreaLocus A → Measure (unitAreaLocus A)} {hL : LabelData ν lab}
  {S : Set (Measure (unitAreaLocus A))} {hS : MeasurableSet S} [Fact (ν (lab ⁻¹' S) ≠ 0)]
  {E : Set (unitAreaLocus A)} {W : ℕ → unitAreaLocus A → ℝ} {K : DiscreteConstants}
  {Irt lamI lamJ γ bud : ℝ} {h : ℕ} {dw dq : ℕ} {Dl : Measure (unitAreaLocus A) → I.CoordData dw dq}
  {UseFr : Prop} {εb : ℝ≥0∞} {εI C₁ lamB : ℝ}
  {Wst : Measure (unitAreaLocus A) → I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)}
  {Kc : Set ((ℕ × P.𝒜) × (Fin p → ℝ))} {hKc : MeasurableSet Kc}

/-- the retained visits of `skel24` are hits at good blocks and late visits -/
theorem StageRestGB24.ret24
    (T : StageRestGB24 I P ν hνM hνC lab hL S hS E W K Irt lamI lamJ γ bud h Dl
      UseFr εb εI C₁ lamB Wst Kc hKc) (jl : ℕ) (J : ℕ) {Bad : Set ((ℕ × P.𝒜) × (Fin p → ℝ))}
    (hBad : MeasurableSet Bad) {N j : ℕ} {ω : unitAreaLocus A}
    (hω : ω ∈ (skel24 I P ν hνM hνC lab hL S hS T.CI T.sel T.hsel T.hlblS T.hd T.hE T.Cg
      T.hCg T.Tp (hKc.inter (ChartsR.measurableSet_Kg (stageCR P ν hνM hνC lab S T.CI.toV2)
        (mGb7 I.G P T.hd K.KJ lamB γ lamI εI C₁ h jl) jl)) (T.hGrm J) hBad T.M).Ret N j) :
    ω ∈ (stageCR P ν hνM hνC lab S T.CI.toV2).Hs j ∧ jl ≤ j ∧
      ω ∈ Gb7 I.G P T.hd K.KJ lamB γ lamI εI C₁ h jl j :=
  ChartsR.good_of_uOf_pos (stageCR P ν hνM hνC lab S T.CI.toV2) (N := N) hω.2

end ExperimentGB24
section LossGB24

open Dynamics Moduli StratumCharts StageChartsV2 StageCodingV3 StageIncV3
open StratumDisc2 StratumExp Thm18 Thm18.StratumInputs Meas77 StageLossV4 StageForecastV3
  StageTestsV4 StageGoodBlocks StageDiscV7 WitnessLimits DiscreteBuilder GridAtStage
open Thm18.CanonData DiscreteBuilder21 DiscreteBuilder22 DiscreteBuilder23 ChartRestStage Sat10Len

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)} {𝔐 : SurfaceModel g κ A}

variable {I : StratumInputs 𝔐 μ} {Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)} {p : ℕ}
  {P : PlaqueAtlas I.G Wf p} {ν : Measure (unitAreaLocus A)} [IsProbabilityMeasure ν]
  {hνM : ν (μ.support)ᶜ = 0}
  {hνC : ∀ᵐ x ∂ν, ∀ q : I.G.Mt, I.G.pr q = x → I.G.comp q ∈ I.G.completeC}
  {lab : unitAreaLocus A → Measure (unitAreaLocus A)} {hL : LabelData ν lab}
  {S : Set (Measure (unitAreaLocus A))} {hS : MeasurableSet S} [Fact (ν (lab ⁻¹' S) ≠ 0)]
  {E : Set (unitAreaLocus A)} {W : ℕ → unitAreaLocus A → ℝ} {K : DiscreteConstants}
  {Irt lamI lamJ γ bud : ℝ} {h : ℕ} {dw dq : ℕ} {Dl : Measure (unitAreaLocus A) → I.CoordData dw dq}
  {UseFr : Prop} {εb : ℝ≥0∞} {εI C₁ lamB : ℝ}
  {Wst : Measure (unitAreaLocus A) → I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)}
  {Kc : Set ((ℕ × P.𝒜) × (Fin p → ℝ))} {hKc : MeasurableSet Kc}

/-- the pinned skeleton of a retention at the late start `jl` -/
noncomputable abbrev StageRestGB24.Sk0
    (T : StageRestGB24 I P ν hνM hνC lab hL S hS E W K Irt lamI lamJ γ bud h Dl
      UseFr εb εI C₁ lamB Wst Kc hKc) (jl : ℕ) (J : ℕ) {Bad : Set ((ℕ × P.𝒜) × (Fin p → ℝ))}
    (_hBad : MeasurableSet Bad) : Skeleton K (stageMeas ν lab S E).toReal :=
  skelBase I.G T.hd ν hL hS (stageCR P ν hνM hνC lab S T.CI.toV2) (cellX T.C T.sel)
    (measurable_cellX T.C T.hsel) (measurableSet_lblG0 ν P T.C lab) (lblG0_compl_null T.hlblS) T.hE
    (hKc.inter (ChartsR.measurableSet_Kg (stageCR P ν hνM hνC lab S T.CI.toV2)
      (mGb7 I.G P T.hd K.KJ lamB γ lamI εI C₁ h jl) jl)) (T.hGrm J)

/-- the skeleton `skel24` of a retention at the late start `jl` -/
noncomputable abbrev StageRestGB24.Sk
    (T : StageRestGB24 I P ν hνM hνC lab hL S hS E W K Irt lamI lamJ γ bud h Dl
      UseFr εb εI C₁ lamB Wst Kc hKc) (jl : ℕ) (J : ℕ) {Bad : Set ((ℕ × P.𝒜) × (Fin p → ℝ))}
    (hBad : MeasurableSet Bad) : Skeleton K (stageMeas ν lab S E).toReal :=
  skel24 I P ν hνM hνC lab hL S hS T.CI T.sel T.hsel T.hlblS T.hd T.hE T.Cg T.hCg T.Tp
    (hKc.inter (ChartsR.measurableSet_Kg (stageCR P ν hνM hνC lab S T.CI.toV2)
      (mGb7 I.G P T.hd K.KJ lamB γ lamI εI C₁ h jl) jl)) (T.hGrm J) hBad T.M

/-- **The patch experiments of a stage, combined** (`PatchCharts.PatchCore` for the success
indicator `s = ∑ᵢ uᵢ qᵢ` of `skel24`, through `Disc38Repair.patchCoreOfExc`): one experiment per
patch (`patchVisitOf23`: Lemma 8.2 on the hits of the patch from `FRp i` and `huniP i`, Lemma 8.5
from `hdomP i`, Lemma 8.7 proved, Lemma 8.8 from the forecast `FGp … i` of the failing retained
pairs **off the exceptional set** of the patch, the retention of the earlier points from the
partner retention `hBadj`), the exceptional sets charged by their averaged mass (`≤ ε_F,i / 2`)
(`FGp`, `experiment_le_hit`: the retained density is supported on the retained sources), the
selection among overlaps (`hsel`, `sum_selInd_le_one`), `hs_ge` by the definition of `s`, the
source loss (compact and growth restrictions `hsrc0`, good blocks `hGb`, early visits, retained
bounds, the mass hit by no patch `hunc`, in its averaged form) and the budget (`hgap`). -/
theorem StageRestGB24.exists_patchCore
    (T : StageRestGB24 I P ν hνM hνC lab hL S hS E W K Irt lamI lamJ γ bud h Dl
      UseFr εb εI C₁ lamB Wst Kc hKc) (jl : ℕ) (hjl : T.jl₀ ≤ jl) (J : ℕ)
    {Bad₀ : Set ((ℕ × P.𝒜) × (Fin p → ℝ))}
    (hBadm₀ : MeasurableSet Bad₀)
    (hBadj₀ : ∀ j, (stageMeas ν lab S).map ((stageCR P ν hνM hνC lab S T.CI.toV2).ι j) Bad₀ ≤
      T.εR / 2)
    {r : ℝ} (hr : 0 < r) (hl₀ : ∀ y, y ∉ Bad₀ →
      LocSymBall (ThetaM I.G T.φ T.Ψ T.qc (lcJ I T.I7 T.hqc) lab
        (I.G.sec (PlaqueAtlasT.toZero P y.1.1 y))) r)
    {ε : ℝ≥0∞} (hε0 : 0 < ε)
    (hsrc0 : ∀ᶠ N : ℕ in atTop, ∑ j ∈ Finset.Icc 1 N, ∫⁻ ω in E, ENNReal.ofReal
      (1 - ((stageCR P ν hνM hνC lab S T.CI.toV2).ι j ⁻¹' Kc ∩ T.Gr J).indicator
        (fun _ => (1 : ℝ)) ω) ∂(stageMeas ν lab S) ≤ N * ε)
    (hgap : ε * 2 + ((T.CI.toV2.ηq + T.CI.toV2.εG) + εb + T.εunc +
      (∑ i, (T.PBI i).Cdom) * T.εR + ∑ i, T.εFp i) <
        ENNReal.ofReal bud)
    (hGb : ∀ j, stageMeas ν lab S (Gb7 I.G P T.hd K.KJ lamB γ lamI εI C₁ h jl j)ᶜ ≤ εb) :
    ∃ (Bad : Set ((ℕ × P.𝒜) × (Fin p → ℝ))) (hBadm : MeasurableSet Bad),
    Nonempty (PatchCore (stageMeas ν lab S) E
      (T.M.sP (T.Sk0 jl J hBadm).Ret (sucDN I P ν hνM hνC lab S T.CI.toV2 T.Cg T.hCg T.Tp)
        Bad) bud) := by
  classical
  obtain ⟨Bad, hBadm, hBadj, hFG⟩ := T.FGp jl hjl J Bad₀ hBadm₀ hBadj₀ hr hl₀
  refine ⟨Bad, hBadm, ?_⟩
  choose Exc hExcm hExcmass F hFt hFs using hFG
  have hKc' : MeasurableSet (Kc ∩ StageLossV4.ChartsR.Kg (stageCR P ν hνM hνC lab S T.CI.toV2)
      (Gb7 I.G P T.hd K.KJ lamB γ lamI εI C₁ h jl) jl) :=
    hKc.inter (ChartsR.measurableSet_Kg (stageCR P ν hνM hνC lab S T.CI.toV2)
      (mGb7 I.G P T.hd K.KJ lamB γ lamI εI C₁ h jl) jl)
  have hRetRt : ∀ N j, (T.Sk0 jl J hBadm).Ret N j ⊆
      (stageCR P ν hνM hνC lab S T.CI.toV2).ι j ⁻¹' (stageCR P ν hνM hνC lab S T.CI.toV2).Rt :=
    fun N j ω hω => mem_Rt_of_uOf_pos (stageCR P ν hνM hνC lab S T.CI.toV2) (N := N) (j := j)
      (K := Kc ∩ StageLossV4.ChartsR.Kg (stageCR P ν hνM hνC lab S T.CI.toV2)
        (Gb7 I.G P T.hd K.KJ lamB γ lamI εI C₁ h jl) jl) (G := T.Gr J) hω.2
  -- the retained visits of the skeleton are retained sources
  have hRetSrc : ∀ N j, (T.Sk0 jl J hBadm).Ret N j ⊆ T.retSrc jl J N j := fun N j ω hω => hω.2
  have hSrcm : ∀ N j, MeasurableSet (T.retSrc jl J N j) := fun N j =>
    measurableSet_lt measurable_const
      ((stageCR P ν hνM hνC lab S T.CI.toV2).measurable_uOf hKc' (T.hGrm J) N j)
  -- one experiment per patch, with the success set enlarged by the exceptional set
  let PV : Fin T.M.Kp → PatchVisit (stageMeas ν lab S)
      (stageCR P ν hνM hνC lab S T.CI.toV2).j₀ (Finset.univ.sup fun i => (F i).N₀) := fun i =>
    patchVisitOf23 (stageMeas ν lab S) W T.Bst T.hBst (T.M.ιp i) (T.M.Hcp i)
      (T.FRp i) (T.huniP i) (T.M.κp i)
      (fun N j => selInd (T.M.A j) ((T.Sk0 jl J hBadm).Ret N j) i)
      (fun N j => measurable_selInd (T.M.measurableSet_A j) ((T.Sk0 jl J hBadm).hRet N j) i)
      (fun N j ω => selInd_mem_Icc _ _ i ω) (fun N j ω => selInd_le_indicator _ _ i ω)
      (fun N j => sucDN I P ν hνM hνC lab S T.CI.toV2 T.Cg T.hCg T.Tp N j ∪ Exc i N j)
      (fun N j => (measurableSet_sucDN I P ν hνM hνC lab S T.CI.toV2 T.Cg T.hCg T.Tp N j).union
        (hExcm i N j))
      (fun _ j => (stageCR P ν hνM hνC lab S T.CI.toV2).Hs j)
      (fun _ j => (stageCR P ν hνM hνC lab S T.CI.toV2).measurableSet_Hs j)
      (fun N j ω hω => (T.ret24 jl J hBadm (T.M.mem_of_selInd_pos hω).1).1)
      (stageCR P ν hνM hνC lab S T.CI.toV2).ι (stageCR P ν hνM hνC lab S T.CI.toV2).hι (T.M.Φp i)
      (T.M.hΦp i) Bad hBadm _ _ ((T.PBI i).Cdom)
      (fun N j hj => T.hdomP i N j hj _
        (measurable_selInd (T.M.measurableSet_A j) ((T.Sk0 jl J hBadm).hRet N j) i)
        (fun ω => selInd_mem_Icc _ _ i ω)
        (fun ω => selInd_le_inter _ _ _ (hRetRt N j) i ω))
      (F i) (hFt i) (Finset.le_sup (f := fun i => (F i).N₀) (Finset.mem_univ i))
      T.εR
      hBadj
  refine ⟨Disc38Repair.patchCoreOfExc prob_le_one PV (fun N j ω => sum_selInd_le_one _ _ ω)
    (fun i N j => T.M.SucP (sucDN I P ν hνM hνC lab S T.CI.toV2 T.Cg T.hCg T.Tp) Bad i N j)
    (fun i N j => Exc i N j)
    (fun i N j => (measurableSet_sucDN I P ν hνM hνC lab S T.CI.toV2 T.Cg T.hCg T.Tp N j).inter
      ((T.M.hΦp i N j) hBadm).compl)
    hExcm (fun i N j q hq => hq.1.elim (fun h' => Or.inl ⟨h', hq.2⟩) Or.inr)
    (fun N j ω _ => le_rfl) (fun i => T.εFp i / 2) ?_
    (ε * 2 + ((T.CI.toV2.ηq + T.CI.toV2.εG) + εb) + T.εunc) ?_ ?_⟩
  · -- the exceptional sets: their experiment mass is at most their mass in the hit experiment of
    -- the patch on the retained sources
    intro i
    filter_upwards [hExcmass i] with N hN
    refine (Finset.sum_le_sum fun j _ => ?_).trans hN
    exact MixedRelLoss.experiment_le_hit (stageMeas ν lab S)
      ((T.M.measurableSet_A j i).inter (hSrcm N j))
      (measurable_selInd (T.M.measurableSet_A j) ((T.Sk0 jl J hBadm).hRet N j) i)
      (fun ω => selInd_mem_Icc _ _ i ω)
      (fun ω => selInd_le_inter _ _ _ (hRetSrc N j) i ω) _ _ _ (hExcm i N j)
  · -- the source loss: compact and growth restrictions, good blocks, early visits, retained
    -- set, and the mass hit by no patch
    obtain ⟨n₀, hn₀⟩ := ENNReal.exists_nat_mul_gt hε0.ne' (ENNReal.natCast_ne_top jl)
    filter_upwards [eventually_ge_atTop n₀, T.hunc, hsrc0] with N hN huncN hsrcN
    have hjlN : (jl : ℝ≥0∞) ≤ N * ε := hn₀.le.trans (by gcongr)
    have hKgj : ∀ j, stageMeas ν lab S ((stageCR P ν hνM hνC lab S T.CI.toV2).ι j ⁻¹'
        (StageLossV4.ChartsR.Kg (stageCR P ν hνM hνC lab S T.CI.toV2)
          (Gb7 I.G P T.hd K.KJ lamB γ lamI εI C₁ h jl) jl)ᶜ) ≤
        εb + (if j < jl then 1 else 0) := fun j => by
      split_ifs with hj
      · exact (prob_le_one).trans le_add_self
      · rw [add_zero]
        exact (StageLossV4.ChartsR.measure_not_Kg_le (stageCR P ν hνM hνC lab S T.CI.toV2) _
          (not_lt.1 hj)).trans (hGb j)
    have hcard : ∑ j ∈ Finset.Icc 1 N, (if j < jl then (1 : ℝ≥0∞) else 0) ≤ jl := by
      rw [Finset.sum_boole]
      have hsub : (Finset.Icc 1 N).filter (fun j => j < jl) ⊆ Finset.range jl := fun j hj =>
        Finset.mem_range.2 (Finset.mem_filter.1 hj).2
      simpa using Finset.card_le_card hsub
    calc ∑ j ∈ (Finset.Icc 1 N).filter (fun j => (stageCR P ν hνM hνC lab S T.CI.toV2).j₀ ≤ j),
          ∫⁻ ω in E, ENNReal.ofReal
            (1 - ∑ i, selInd (T.M.A j) ((T.Sk0 jl J hBadm).Ret N j) i ω) ∂(stageMeas ν lab S)
        ≤ ∑ j ∈ Finset.Icc 1 N, ∫⁻ ω in E, ENNReal.ofReal
            (1 - ∑ i, selInd (T.M.A j) ((T.Sk0 jl J hBadm).Ret N j) i ω)
              ∂(stageMeas ν lab S) :=
          Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
      _ ≤ ∑ j ∈ Finset.Icc 1 N, ((((∫⁻ ω in E, ENNReal.ofReal
            (1 - ((stageCR P ν hνM hνC lab S T.CI.toV2).ι j ⁻¹' Kc ∩ T.Gr J).indicator
              (fun _ => (1 : ℝ)) ω) ∂(stageMeas ν lab S)) +
            (εb + (if j < jl then 1 else 0))) + (T.CI.toV2.ηq + T.CI.toV2.εG)) +
            stageMeas ν lab S ({ω | PlaqueAtlasT.earlyPt P j ω ∈ Kc ∧
              PlaqueAtlasT.earlyPt P j ω ∈ T.CI.Rg} \ ⋃ i, patchHs (T.M.ιp i) (T.M.Hcp i) j)) := by
          refine Finset.sum_le_sum fun j _ => ?_
          refine (lintegral_one_sub_sum_selInd_le_ret (stageMeas ν lab S) E
            (T.M.measurableSet_A j) _
            ((stageCR P ν hνM hνC lab S T.CI.toV2).measurable_uOf hKc' (T.hGrm J) N j)
            (uOf_le_indicator (stageCR P ν hνM hνC lab S T.CI.toV2) _ _ N j)).trans ?_
          refine add_le_add ?_ (measure_mono (diff_subset_diff_left fun ω hω =>
            ⟨(mem_K_of_uOf_pos (stageCR P ν hνM hνC lab S T.CI.toV2) (N := N) hω).1,
                (mem_Rt_of_uOf_pos (stageCR P ν hνM hνC lab S T.CI.toV2)
              (N := N) hω).2⟩))
          refine (StageLossV4.ChartsR.lintegral_one_sub_uOfG_le (stageCR P ν hνM hνC lab S
            T.CI.toV2) E
            Kc (T.Gr J) _ (mGb7 I.G P T.hd K.KJ lamB γ lamI εI C₁ h jl) jl N j).trans ?_
          gcongr
          all_goals first | exact hKgj j | exact le_rfl
      _ = ∑ j ∈ Finset.Icc 1 N, ∫⁻ ω in E, ENNReal.ofReal
            (1 - ((stageCR P ν hνM hνC lab S T.CI.toV2).ι j ⁻¹' Kc ∩ T.Gr J).indicator
              (fun _ => (1 : ℝ)) ω) ∂(stageMeas ν lab S) +
            (N * εb + ∑ j ∈ Finset.Icc 1 N, (if j < jl then (1 : ℝ≥0∞) else 0)) +
            N * (T.CI.toV2.ηq + T.CI.toV2.εG) + ∑ j ∈ Finset.Icc 1 N,
              stageMeas ν lab S ({ω | PlaqueAtlasT.earlyPt P j ω ∈ Kc ∧
                PlaqueAtlasT.earlyPt P j ω ∈ T.CI.Rg} \ ⋃ i, patchHs (T.M.ιp i) (T.M.Hcp i) j) := by
          simp only [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul,
            Nat.add_sub_cancel]
          ring
      _ ≤ N * ε + (N * εb + N * ε) + N * (T.CI.toV2.ηq + T.CI.toV2.εG) + N * T.εunc :=
          add_le_add (add_le_add (add_le_add hsrcN
            (add_le_add le_rfl (hcard.trans hjlN))) le_rfl) huncN
      _ = N * (ε * 2 + ((T.CI.toV2.ηq + T.CI.toV2.εG) + εb) + T.εunc) := by ring
  · -- the budget: the shares of all patches together
    have hsum : ∑ i, ((T.PBI i).Cdom * T.εR + T.εFp i / 2 + (((F i).M₀ : ℝ≥0∞) + 1) *
        (F i).sF) ≤ (∑ i, (T.PBI i).Cdom) * T.εR + ∑ i, T.εFp i := by
      rw [Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [add_assoc]
      exact add_le_add le_rfl ((add_le_add le_rfl (hFs i)).trans_eq (ENNReal.add_halves _))
    refine lt_of_le_of_lt ?_ hgap
    calc ε * 2 + ((T.CI.toV2.ηq + T.CI.toV2.εG) + εb) + T.εunc +
          ∑ i, ((T.PBI i).Cdom * T.εR + T.εFp i / 2 + (((F i).M₀ : ℝ≥0∞) + 1) *
            (F i).sF)
        ≤ ε * 2 + ((T.CI.toV2.ηq + T.CI.toV2.εG) + εb) + T.εunc +
          ((∑ i, (T.PBI i).Cdom) * T.εR + ∑ i, T.εFp i) := by
            gcongr
      _ = _ := by ring

end LossGB24
section MainGB24

open Dynamics Moduli StratumCharts StageChartsV2 StageCodingV3 StageIncV3
open StratumDisc2 StratumExp Thm18 Thm18.StratumInputs Meas77 StageLossV4 StageForecastV3
  StageTestsV4 StageGoodBlocks StageDiscV7 WitnessLimits DiscreteBuilder GridAtStage
open Thm18.CanonData DiscreteBuilder21 DiscreteBuilder22 DiscreteBuilder23 ChartRestStage Sat10Len

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)} {𝔐 : SurfaceModel g κ A}

variable {I : StratumInputs 𝔐 μ} {Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)} {p : ℕ}
  {P : PlaqueAtlas I.G Wf p} {ν : Measure (unitAreaLocus A)} [IsProbabilityMeasure ν]
  {hνM : ν (μ.support)ᶜ = 0}
  {hνC : ∀ᵐ x ∂ν, ∀ q : I.G.Mt, I.G.pr q = x → I.G.comp q ∈ I.G.completeC}
  {lab : unitAreaLocus A → Measure (unitAreaLocus A)} {hL : LabelData ν lab}
  {S : Set (Measure (unitAreaLocus A))} {hS : MeasurableSet S} [Fact (ν (lab ⁻¹' S) ≠ 0)]
  {E : Set (unitAreaLocus A)} {W : ℕ → unitAreaLocus A → ℝ} {K : DiscreteConstants}
  {Irt lamI lamJ γ bud : ℝ} {h : ℕ} {dw dq : ℕ} {Dl : Measure (unitAreaLocus A) → I.CoordData dw dq}
  {UseFr : Prop} {εb : ℝ≥0∞} {εI C₁ lamB : ℝ}
  {Wst : Measure (unitAreaLocus A) → I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)}
  {Kc : Set ((ℕ × P.𝒜) × (Fin p → ℝ))} {hKc : MeasurableSet Kc}

/-- **The discrete experiment of a stage from `StageRestGB24`**, at a late start `jl ≥ jl₀` with
good-block loss `≤ ε_b` (`hGb`). Steps, in the paper's order of choices: Lemma 7.17 at the terminal
points (`hlocS`); **first** the partner retention at the share `ε_R/2`, enlarged to the compact
retention of the prover and its bounded lists (`alternatives_of_locSymBall`); the compact and
growth restrictions (the compact set `Kc` is **chosen before the constants `K`**, with Cesàro loss
`hKcl` at most its share `bud/8`; only the growth level `J` is chosen here, `exists_hsrc_of_cpt`;
"Choose the compact bounds and coarse patches to meet their share of this budget", tex 4056; the
budget is split by `budget_split`); **the patch experiments** combined by submeasures
(`exists_patchCore`, with the forecasts `FGp` of this retention off their exceptional sets); the
grid inputs on `skel24`; `NearPinned` from the near tests (Lemma 9.6 through success); `PlaneData`
from the frames on `retGood` (`planeData_of_framesIn`, resp. the row frames of each ergodic label);
the experiment `toExperimentB` with the averaged loss `PatchCore.frequently_meanLossN_lt`.
Hypotheses `hR … hgen, hC₁, hlam`: the setting of the stage; `halt` (the alternative: the discrete
case at every label of `S`). -/
theorem StageRestGB24.experiment
    (T : StageRestGB24 I P ν hνM hνC lab hL S hS E W K Irt lamI lamJ γ bud h Dl
      UseFr εb εI C₁ lamB Wst Kc hKc)
    (hKcl : ∀ᶠ N : ℕ in atTop, ∑ j ∈ Finset.Icc 1 N,
      (stageMeas ν lab S).map (PlaqueAtlasT.earlyPt P j) Kcᶜ ≤ N * ENNReal.ofReal (bud / 8))
    (hR : ∀ z ∈ I.G.V.K, Nonempty (I.G.RelTransDomain z)) (hdeck : I.G.DeckPermutesComponents)
    (hμ : IsAffineInvariantMeasure (abelianPeriodDim g m) A μ)
    (herg : ErgodicSMul SL(2, ℝ) (unitAreaLocus A) μ)
    (hsec : ∀ᵐ z ∂ν, lab z ∈ S → I.SecAt (Wst (lab z)) (lab z))
    (hc : ∀ᵐ z ∂ν, lab z ∈ S → ∀ᵐ q ∂(I.G.lift (lab z)), I.G.comp q ∈ I.G.completeC)
    (hlf : ∀ᵐ z ∂ν, lab z ∈ S → StageRelV7.RelLabelFacts I (lab z))
    (hgen : ∀ᵐ z ∂ν, ∀ f : unitAreaLocus A →ᵇ ℝ, Filter.Tendsto (fun T : ℝ =>
      (∫ t in (0 : ℝ)..T, ∫ x, f (SL2.aSL (-t) • x) ∂(lab z)) / T) Filter.atTop
      (nhds (∫ x, f x ∂μ)))
    (hC₁ : 0 < C₁) (hlam : UseFr → lamB = lamJ) (jl : ℕ) (hjl : T.jl₀ ≤ jl)
    (hGb : ∀ j, stageMeas ν lab S (Gb7 I.G P T.hd K.KJ lamB γ lamI εI C₁ h jl j)ᶜ ≤ εb)
    (halt : ∀ η ∈ S, I.CaseAt (I.DiscC ((Dl η).zetaU η)) η) :
    Nonempty (DiscreteExperiment K Irt lamJ γ (stageMeas ν lab S E).toReal bud h) := by
  classical
  have hloc : ∀ᵐ x ∂(stageMeas ν lab S), ∃ U ∈ 𝓝 (gOne : ℝ × ℝ × ℝ × (Fin dq → ℝ)), ∀ p ∈ U,
      p.2.1 ≠ 0 → PreservesRay (ThetaM I.G T.φ T.Ψ T.qc (lcJ I T.I7 T.hqc) lab (I.G.sec x))
        (gAct p) → gAct p 0 = 0 := by
    filter_upwards [ae_stageMeas_of_ae ν (T.hlocS hR hdeck hμ herg hsec hc hlf hgen halt),
      ae_stageMeas_lab_mem ν hL.meas hS] with x h1 h2
    exact h1 h2
  -- first: the retained partners (Lemma 7.17 at the terminal points), at the share `εR`
  obtain ⟨Θ', hΘc, hΘm, -, hΘe⟩ := T.hV
  obtain ⟨r, hr0, Bad₀, hBadm₀, hBadloc, hBadj₀⟩ :=
    Sat13Disc.exists_partner_retention_ae (stageCR P ν hνM hνC lab S T.CI.toV2)
    (fun x => ThetaM I.G T.φ T.Ψ T.qc (lcJ I T.I7 T.hqc) lab (I.G.sec x))
    (fun x => Θ' (I.G.sec x)) (fun f => (hΘm f).comp I.G.sec_meas) (by
      filter_upwards [ae_stageMeas_of_ae ν hΘe, ae_stageMeas_lab_mem ν hL.meas hS] with x h1 h2
      exact h1 h2) hloc (ENNReal.half_pos T.hεR.ne')
  -- the budget: half for the compact and growth restrictions, half for the rest
  have hbud0 : 0 < bud := pos_of_budget T.hbud
  have hε' : ENNReal.ofReal (bud / 8) ≠ 0 := (ENNReal.ofReal_pos.2 (by positivity)).ne'
  have hε0 : 0 < 2 * ENNReal.ofReal (bud / 8) := by positivity
  have hgap := budget_split T.hbud
  -- the growth restriction (the compact restriction `Kc` is chosen before the constants)
  obtain ⟨J, hsrc0⟩ := exists_hsrc_of_cpt (stageMeas ν lab S) E
    (stageCR P ν hνM hνC lab S T.CI.toV2).ι (stageCR P ν hνM hνC lab S T.CI.toV2).hι hKc hε'
    hKcl T.Gr T.hGrm T.hGr T.hGr_ae'
  -- the patch experiments
  obtain ⟨Bad, hBadm, ⟨PL⟩⟩ := T.exists_patchCore jl hjl J hBadm₀ hBadj₀ hr0 hBadloc hε0 hsrc0 hgap
    hGb
  -- the grid inputs on the skeleton with the selected patch
  obtain ⟨Gp, Rn, hRn, hI, ⟨Ab, ⟨Np⟩⟩, htr, hF, hRF, hBg, hBi, hCgap, hCrest⟩ :=
    T.hgridG jl hjl J Bad hBadm
  have hgd : ∀ N j ω, ω ∈ (T.Sk jl J hBadm).Ret N j →
      ω ∈ (stageCR P ν hνM hνC lab S T.CI.toV2).Hs j ∧ ω ∈ goodAt I.G j := fun N j ω h1 =>
    ⟨(T.ret24 jl J hBadm h1).1, (T.ret24 jl J hBadm h1).2.2.2⟩
  have hgood : ∀ N j ω, ω ∈ (T.Sk jl J hBadm).Ret N j →
      ω ∈ (T.Sk jl J hBadm).Ret N (j + h) →
      ω ∈ (stageCR P ν hνM hνC lab S T.CI.toV2).Hs j ∧
        ω ∈ Gb7 I.G P T.hd K.KJ lamB γ lamI εI C₁ h jl j ∧ jl ≤ j := fun N j ω h1 _ => by
    obtain ⟨a, b, c⟩ := T.ret24 jl J hBadm h1
    exact ⟨a, c, b⟩
  -- the partners of the success sets of the skeleton pass the joint tests
  have hsuc : ∀ N j ω, ∀ a ∈ (T.Sk jl J hBadm).Suc N j ω,
      a ∈ Prod.mk ω ⁻¹' sucDN I P ν hνM hνC lab S T.CI.toV2 T.Cg T.hCg T.Tp N j :=
    fun N j ω a ha => by
      obtain ⟨i, hi⟩ := mem_iUnion.1 ha
      exact hi.1
  -- the partners drawn from the kernel of a realized message lie in its matching cell (`hκcell`)
  have hcellS : ∀ N ζ j m, ∀ᵐ a ∂((T.Sk jl J hBadm).κ N ζ j m), ∀ ω,
      (ω ∈ (T.Sk jl J hBadm).Lab ζ ∩ (T.Sk jl J hBadm).Ret N j ∩ (T.Sk jl J hBadm).Ret N (j + h) ∧
        (T.Sk jl J hBadm).msg N j ω = m) → a ∈ (T.Sk jl J hBadm).Suc N j ω →
      a ∈ (T.Sk jl J hBadm).Suc N j ω ∩ sameCell T.C lab N j ω
        (msgS (stageCR P ν hνM hνC lab S T.CI.toV2) (cellX T.C T.sel) N j ω) := by
    intro N ζ j m
    by_cases hex : ∃ ω₀, ω₀ ∈ (T.Sk jl J hBadm).Lab ζ ∩ (T.Sk jl J hBadm).Ret N j ∩
        (T.Sk jl J hBadm).Ret N (j + h) ∧ (T.Sk jl J hBadm).msg N j ω₀ = m
    · obtain ⟨ω₀, hω₀, rfl⟩ := hex
      filter_upwards [T.hκcell N j ζ ω₀ hω₀.1.1.1 hω₀.1.1.2
        (T.ret24 jl J hBadm hω₀.1.2).1] with a ha ω hω hs
      refine ⟨hs, ?_⟩
      have e1 : msgS (stageCR P ν hνM hνC lab S T.CI.toV2) (cellX T.C T.sel) N j ω =
          msgS (stageCR P ν hνM hνC lab S T.CI.toV2) (cellX T.C T.sel) N j ω₀ := hω.2
      have e2 : lab ω = lab ζ := hω.1.1.1.1
      rw [e1]
      simp only [sameCell, binOfX, CodeIn.binOfS, mem_ofPred_eq, e2] at ha ⊢
      exact ha
    · exact Eventually.of_forall fun a ω hω => absurd ⟨ω, hω⟩ hex
  -- group 2 (the absolute plane, pinned to the plaque): its six statements on the stratum
  -- (`htest₂` from the first graph test through success, `Disc38AbsTest.stratum_rankOneAbsK`)
  have Nt := Np.toNearTwo T.Tp.τ
      (fun N j ω _ _ => mul_nonneg Ab.hκ₂ (mul_nonneg T.hTp.1 (Real.exp_pos _).le))
      (fun N j ω _ _ v => Disc38AbsTest.mem_eplAbs_iff I.G P T.hd Ab.L _ v)
      (fun N j ω h1 h2 => Ab.hFi N j ω h1 h2)
      (fun N j ω h1 h2 a ha => Ab.hPg N j ω h1 h2 a ha)
      (fun N j ω h1 h2 a ha => Disc38AbsTest.stratum_rankOneAbsK I.G P T.hd (stageMeas_ac ν hνM)
        (ae_stageMeas_of_ae ν hνC) T.CI.toV2 T.Cg T.hCg T.Tp (T.hτ ▸ (Real.exp_pos _).le)
        T.hTp.1 (hsuc N j ω a ha.1) (Ab.L _) (Ab.hκ N j ω h1 h2))
      (fun N j ω h1 h2 => Disc38AbsTest.stratum_hsecAbs I.G P T.hd (stageMeas_ac ν hνM)
        (ae_stageMeas_of_ae ν hνC) T.CI.toV2 T.Cg T.hCg j ω (hgd N j ω h1).1 (Ab.L _) _
        (Ab.hLF N j ω h1 h2 (srcCone I.G P j ω)))
  -- Lemma 9.6 through success, in the two groups of coordinates (`NearTwoMesh.NearTwo.hnear`;
  -- the six statements for the full plane are proved on the stratum, as before)
  have hNP := Nt.hnear (T.hτ ▸ (Real.exp_pos _).le) T.hτ.le
      (fun N j ω _ _ => testScaleD_nonneg W T.hTp.1 T.hTp.2 N j ω)
      (fun N j ω _ _ v => mem_planeOf_iff I.G P T.hd _ v)
      (fun N j ω h1 _ => isUnit_gram_coneMatK I.G P T.hd (hgd N j ω h1).1.2)
      (fun N j ω h1 h2 a ha => planeOf_graphN I.G P T.hd (hgd N j ω h1).1.2
        (htr N j ω h1 h2 a ⟨hsuc N j ω a ha.1, ha.2⟩))
      (fun N j ω h1 _ a ha => by
        obtain ⟨hH, hG⟩ := hgd N j ω h1
        have hy : (T.Sk jl J hBadm).y N j ω =
            rowCast I.G T.hd (labRow I.G P (PlaqueAtlasT.earlyPt P j ω).1) := by
          show rowCast I.G T.hd (rows I.G j ω).2 = _
          rw [(stratum_rows I.G P hG hH.2).2]
        rw [hy]
        exact stratum_rankOneN I.G P (stageMeas_ac ν hνM) (ae_stageMeas_of_ae ν hνC) T.CI.toV2 T.hd
          T.Cg T.hCg T.Tp hH (hsuc N j ω a ha.1))
      (fun N j ω h1 _ => by
        obtain ⟨hH, hG⟩ := hgd N j ω h1
        have hy : (T.Sk jl J hBadm).y N j ω =
            rowCast I.G T.hd (labRow I.G P (PlaqueAtlasT.earlyPt P j ω).1) := by
          show rowCast I.G T.hd (rows I.G j ω).2 = _
          rw [(stratum_rows I.G P hG hH.2).2]
        have hc : P.cmp (PlaqueAtlasT.earlyPt P j ω).1.2 ∈ I.G.completeC := hH.2
        rw [hy, coneMatK_eq_labFrame I.G P T.hd hc (srcCone I.G P j ω), omK_apply]
        exact stratum_hsec I.G P (stageMeas_ac ν hνM) (ae_stageMeas_of_ae ν hνC) T.CI.toV2 T.Cg
          T.hCg
          j ω hH)
      hcellS
  -- the plane data from the frames on the retained good candidates
  have hplane : PlaneData (T.Sk jl J hBadm) h lamJ γ := by
    by_cases hU : UseFr
    · obtain ⟨Fr⟩ := hF hU
      refine planeData_of_framesIn Gp Fr (fun N j ω hg => ?_) hgood
      have hgood' := hg.1
      have hblk := hgood'.2.1.1.1 hgood'.1
      have hth : K.KJ * Real.exp ((-lamB + γ) * h) = K.KJ * Real.exp ((-lamJ + γ) * h) := by
        rw [hlam hU]
      have hcomp : P.cmp (PlaqueAtlasT.earlyPt P j ω).1.2 ∈ I.G.completeC := hgood'.1.2
      have hM : gramDet (coneMatK I.G P T.hd (PlaqueAtlasT.earlyPt P j ω).1) ≠ 0 := by
        rw [gramDet_coneMatK]; exact (gramDet_coneMat_pos I.G P hcomp).ne'
      have hcol : ∀ c, (fun r => coneMatK I.G P T.hd (PlaqueAtlasT.earlyPt P j ω).1 r c) ∈
          LinearMap.range (Fr.Pf N j ω).mulVecLin :=
        fun c => Fr.hPfD N j ω hg (coneMatK_col_mem I.G P T.hd _ c)
      have e := sqrt_gramDet_orth_eq (blockMat I.G T.hd h j ω) (Fr.Pf N j ω)
        (Fr.hPf N j ω hg) _ (finCongr (T.hm hU)) hM hcol
      exact e.trans_le (hblk.trans_eq hth)
    · choose Fr hSk using hRF hU
      refine Sat6Row.planeData_of_rowFramesSc Gp Fr hcellS hgood
        (fun ζ N j ω a hLab hg ha => ?_)
      obtain ⟨hH, hG, -⟩ := hg.1
      have hok : OKd (objN I P ν hνM hνC lab S T.CI.toV2 T.Cg T.hCg) T.Tp j ω a := by
        obtain ⟨i, hi⟩ := mem_iUnion.1 ha
        exact hi.1
      obtain ⟨t, c, -, -, hκ, hτ⟩ := hok.2.2 (T.htop hU)
      obtain ⟨c', hc'⟩ := hSk ζ N j ω hLab hg c hκ
      have hy : (T.Sk jl J hBadm).y N j ω =
          rowCast I.G T.hd (labRow I.G P (PlaqueAtlasT.earlyPt P j ω).1) := by
        show rowCast I.G T.hd (rows I.G j ω).2 = _
        rw [(stratum_rows I.G P hG.2 hH.2).2]
      refine ⟨t, c', ?_⟩
      erw [hy]
      have hc'' : rowCast I.G T.hd (labFrame I.G P (PlaqueAtlasT.earlyPt P j ω).1 *ᵥ c) =
          (Fr ζ).Sf *ᵥ c' := hc'
      rw [← hc'', rowCast_comb24, eucl_rowCast24]
      exact hτ.trans (T.hτr hU)
  exact ⟨toExperimentB (I := Irt)
    (grid24 I P ν hνM hνC lab hL S hS T.CI T.sel T.hsel T.hlblS T.hd T.hE T.Cg T.hCg
      T.Tp (hKc.inter (ChartsR.measurableSet_Kg (stageCR P ν hνM hνC lab S T.CI.toV2)
        (mGb7 I.G P T.hd K.KJ lamB γ lamI εI C₁ h jl) jl)) (T.hGrm J) hBadm T.M Gp)
    (fun N => (Classical.choice (hI N)).hinc hC₁ fun j ω hω => by
      obtain ⟨h1, h2, h3⟩ := T.ret24 jl J hBadm hω
      exact h3.1.2 h2 h1)
    (by linarith : (0 : ℝ) ≤ Rn + 1) hNP
    (planeInput_of_planeData hplane) hBg hBi T.hq hCgap hCrest
    (PL.frequently_meanLossN_lt prob_le_one T.hE
      (T.M.measurable_sP (stageCR P ν hνM hνC lab S T.CI.toV2).hW (T.Sk0 jl J hBadm).hRet
        (measurableSet_sucDN I P ν hνM hνC lab S T.CI.toV2 T.Cg T.hCg T.Tp) hBadm)
      (T.M.sP_mem _ _ _))⟩

end MainGB24
section ClosingGB24

open Dynamics Moduli StratumCharts StageChartsV2 StageCodingV3 StageIncV3
open StratumDisc2 StratumExp Thm18 Thm18.StratumInputs Meas77 StageLossV4 StageForecastV3
  StageTestsV4 StageGoodBlocks StageDiscV7 WitnessLimits DiscreteBuilder GridAtStage
open Thm18.CanonData DiscreteBuilder21 DiscreteBuilder22 DiscreteBuilder23 ChartRestStage Sat10Len

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)} {𝔐 : SurfaceModel g κ A}

section Eventually

variable {I : StratumInputs 𝔐 μ} {Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)} {p : ℕ}
  {P : PlaqueAtlas I.G Wf p} {ν : Measure (unitAreaLocus A)} [IsProbabilityMeasure ν]
  {hνM : ν (μ.support)ᶜ = 0}
  {hνC : ∀ᵐ x ∂ν, ∀ q : I.G.Mt, I.G.pr q = x → I.G.comp q ∈ I.G.completeC}
  {lab : unitAreaLocus A → Measure (unitAreaLocus A)} {hL : LabelData ν lab}
  {S : Set (Measure (unitAreaLocus A))} {hS : MeasurableSet S} [Fact (ν (lab ⁻¹' S) ≠ 0)]
  {E : Set (unitAreaLocus A)} {W : ℕ → unitAreaLocus A → ℝ} {K : DiscreteConstants}
  {Irt lamI lamJ γ bud : ℝ} {dw dq : ℕ} {Dl : Measure (unitAreaLocus A) → I.CoordData dw dq}
  {UseFr : Prop} {εb : ℝ≥0∞} {εI C₁ lamB : ℝ}
  {Wst : Measure (unitAreaLocus A) → I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)}
  {Kc : Set ((ℕ × P.𝒜) × (Fin p → ℝ))} {hKc : MeasurableSet Kc}

/-- **The builders `StageRestGB24` for all large `h` give the experiments**: given the geometric
bridge `B` of Lemma 4.2 on the stage measure (classified in `GoodBridge`), the rates
`lamB = Λ_{k_b}`, `lamI = Λ_{k_r}`, `C₁ = e^{C_r}` (D) and `hlam` (D), every `StageRestGB24` for
all large `h` yields a discrete experiment (`StageRestGB24.experiment` at the late start
`max jl₀ j₀`, whose good-block loss comes from `GoodBridge.eventually_loss`). `hKcl`: the Cesàro
loss of the compact restriction chosen before the constants (from the tightness of the plaque
charts), for all large `N` (tex 2926–2933); `hR … hgen`: the setting of the stage; `halt` (the
alternative). -/
theorem eventually_experiment24 [𝔐.CoverFacts] {FI : FlatInputs I.G} {R : RateSetting I FI}
    {hd : K.d = I.G.V.dV} (B : GoodBridge R P hd (stageMeas ν lab S)) (hlamB : lamB = I.Λ B.kb)
    (hlamI : lamI = I.Λ B.kr) (hC₁ : C₁ = Real.exp B.Cr) (hlam : UseFr → lamB = lamJ)
    (hγ : 0 < γ) (hεI : 0 < εI) (hεb : 2 * B.δK < εb)
    (hKcl : ∀ᶠ N : ℕ in atTop, ∑ j ∈ Finset.Icc 1 N,
      (stageMeas ν lab S).map (PlaqueAtlasT.earlyPt P j) Kcᶜ ≤ N * ENNReal.ofReal (bud / 8))
    (hR : ∀ z ∈ I.G.V.K, Nonempty (I.G.RelTransDomain z)) (hdeck : I.G.DeckPermutesComponents)
    (hμ : IsAffineInvariantMeasure (abelianPeriodDim g m) A μ)
    (herg : ErgodicSMul SL(2, ℝ) (unitAreaLocus A) μ)
    (hsec : ∀ᵐ z ∂ν, lab z ∈ S → I.SecAt (Wst (lab z)) (lab z))
    (hc : ∀ᵐ z ∂ν, lab z ∈ S → ∀ᵐ q ∂(I.G.lift (lab z)), I.G.comp q ∈ I.G.completeC)
    (hlf : ∀ᵐ z ∂ν, lab z ∈ S → StageRelV7.RelLabelFacts I (lab z))
    (hgen : ∀ᵐ z ∂ν, ∀ f : unitAreaLocus A →ᵇ ℝ, Filter.Tendsto (fun T : ℝ =>
      (∫ t in (0 : ℝ)..T, ∫ x, f (SL2.aSL (-t) • x) ∂(lab z)) / T) Filter.atTop
      (nhds (∫ x, f x ∂μ)))
    (halt : ∀ η ∈ S, I.CaseAt (I.DiscC ((Dl η).zetaU η)) η)
    (hV : ∀ᶠ hh : ℕ in atTop,
      Nonempty (StageRestGB24 I P ν hνM hνC lab hL S hS E W K Irt lamI lamJ γ bud hh Dl UseFr εb εI
        C₁ lamB Wst Kc hKc)) :
    ∀ᶠ hh : ℕ in atTop,
      Nonempty (DiscreteExperiment K Irt lamJ γ (stageMeas ν lab S E).toReal bud hh) := by
  subst hlamB hlamI hC₁
  obtain ⟨h₀, j₀, hl⟩ := B.eventually_loss (KJ := K.KJ) K.hKJ hγ hεI hεb
  filter_upwards [hV, eventually_ge_atTop h₀] with hh ⟨T⟩ hhh
  have hGb : ∀ j, stageMeas ν lab S (Gb7 I.G P T.hd K.KJ (I.Λ B.kb) γ (I.Λ B.kr) εI
      (Real.exp B.Cr) hh (max T.jl₀ j₀) j)ᶜ ≤ εb := fun j => by
    have h1 := hl hh hhh (max T.jl₀ j₀) (le_max_right _ _) j
    have h2 := stageMeas_goodAt_compl I.G P ν hνM hνC lab S j
    calc stageMeas ν lab S (Gb7 I.G P T.hd K.KJ (I.Λ B.kb) γ (I.Λ B.kr) εI (Real.exp B.Cr) hh
          (max T.jl₀ j₀) j)ᶜ
        ≤ stageMeas ν lab S (GbS I.G P T.hd K.KJ (I.Λ B.kb) γ (I.Λ B.kr) εI (Real.exp B.Cr) hh
            (max T.jl₀ j₀) j)ᶜ + stageMeas ν lab S (goodAt I.G j)ᶜ := by
          rw [Gb7, compl_inter]; exact measure_union_le _ _
      _ ≤ εb := by rw [h2, add_zero]; exact h1
  exact T.experiment hKcl hR hdeck hμ herg hsec hc hlf hgen (Real.exp_pos _) hlam
    (max T.jl₀ j₀) (le_max_left _ _) hGb halt

end Eventually

end ClosingGB24

end DiscreteBuilder24
end RationalBilliards
