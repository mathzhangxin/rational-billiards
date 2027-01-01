/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec07_Leaves.DiscreteGenuineCentres
import RationalBilliards.Sec08_Matching.StageWitnesses
import RationalBilliards.Sec07_Leaves.DiscreteStageCoordinates
import RationalBilliards.Sec08_Matching.TerminalEnds
import RationalBilliards.Sec09_Counting.DiscreteInitialCells
import RationalBilliards.Sec08_Matching.DepthTerminalNorm
import RationalBilliards.Sec09_Counting.DiscreteMessages
import RationalBilliards.Sec08_Matching.SecondRowTest
import RationalBilliards.Sec09_Counting.IncidenceOfPlaqueData

/-!
# The discrete stage of Proposition 9.8

`StageRestGB24F`: the choices, constants and patches of a discrete stage, with the length test of
Lemma 8.8 supplied by the good rows of the stage; given the label the hit coordinate of each patch
is uniform (`huniP`); `toGB24` gives the form from which the experiment of
`Sec09_Counting/DiscreteExperiment.lean`
is made.
-/

open MeasureTheory Set Filter Matrix ProbabilityTheory
open scoped ENNReal NNReal MatrixGroups CompactlySupported Topology BoundedContinuousFunction

namespace RationalBilliards
namespace DiscreteBuilder24

section DiscStageF

open Dynamics Moduli StratumCharts StageChartsV2 StageCodingV3 StageIncV3
open StratumDisc2 StratumExp Thm18 Thm18.StratumInputs Meas77 StageLossV4 StageForecastV3
  StageTestsV4 StageGoodBlocks StageDiscV7 WitnessLimits DiscreteBuilder GridAtStage
open Thm18.CanonData DiscreteBuilder21 DiscreteBuilder22 DiscreteBuilder23 ChartRestStage Sat10Len
open ExperimentCore DiscreteAssembly DiscreteLoss StratumDisc StratumSkel PatchCharts
open Thm18.GeomCoords Thm18.Stage717 Sheets717 GeomIn717

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)} {𝔐 : SurfaceModel g κ A}

section BuilderGB24F

/-- a retained source has its earlier point in the compact restriction -/
lemma mem_of_uOf_pos {Z : Type} [MeasurableSpace Z] {ρ : Measure Z} [IsFiniteMeasure ρ]
    {W : ℕ → Z → ℝ} {Bst : ℝ} {D : ChartsR ρ W Bst} {K K' : Set (D.𝒜 × D.Xs)} {G : Set Z} (N : ℕ)
        {j : ℕ}
    {ω : Z} (h : 0 < D.uOf (K ∩ K') G N j ω) : D.ι j ω ∈ K := by
  by_contra hcon
  have h0 : ω ∉ D.ι j ⁻¹' ((K ∩ K') ∩ D.Rt) ∩ G ∩ D.Hs j := fun h' => hcon h'.1.1.1.1
  rw [ChartsR.uOf, Set.indicator_of_notMem h0] at h
  exact lt_irrefl _ h

/-- a retained source is in the growth level -/
lemma gr_of_uOf_pos {Z : Type} [MeasurableSpace Z] {ρ : Measure Z} [IsFiniteMeasure ρ]
    {W : ℕ → Z → ℝ} {Bst : ℝ} {D : ChartsR ρ W Bst} {K : Set (D.𝒜 × D.Xs)} {G : Set Z} (N : ℕ)
    {j : ℕ} {ω : Z} (h : 0 < D.uOf K G N j ω) : ω ∈ G := by
  by_contra hcon
  have h0 : ω ∉ D.ι j ⁻¹' (K ∩ D.Rt) ∩ G ∩ D.Hs j := fun h' => hcon h'.1.2
  rw [ChartsR.uOf, Set.indicator_of_notMem h0] at h
  exact lt_irrefl _ h

/-- **The frame of the allowed maps** of the first graph test at a plaque label (tex 3320–3321:
"with image in `G^⊥/P`"; `Sat10Len.CgL`). -/
noncomputable def CgA {I : StratumInputs 𝔐 μ} {FI : FlatInputs I.G} {rF : ℕ}
    {Fg : Cover.FlatBundle FI 0 → Cover.FlatBundle.bSub FI rF}
    {Fk : Cover.FlatBundle FI 0 → Cover.FlatBundle.bSub FI (rF + 1)}
    {Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)} {p : ℕ} {P : PlaqueAtlas I.G Wf p}
    {Kc : Set ((ℕ × P.𝒜) × (Fin p → ℝ))} (DL : Sat8Depth.FlagLabelIn I FI Fg Fk P Kc) :
    ℕ × P.𝒜 → Matrix (Fin I.G.V.dV) (Fin 1) ℝ := fun a => CgL I.G.V (DL.ln a)

lemma measurable_CgA {I : StratumInputs 𝔐 μ} {FI : FlatInputs I.G} {rF : ℕ}
    {Fg : Cover.FlatBundle FI 0 → Cover.FlatBundle.bSub FI rF}
    {Fk : Cover.FlatBundle FI 0 → Cover.FlatBundle.bSub FI (rF + 1)}
    {Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)} {p : ℕ} {P : PlaqueAtlas I.G Wf p}
    {Kc : Set ((ℕ × P.𝒜) × (Fin p → ℝ))} (DL : Sat8Depth.FlagLabelIn I FI Fg Fk P Kc) :
    Measurable (CgA DL) := measurable_CgL I.G.V DL.hln

/-- **The patch layer of the messages and kernels at a stage** (`DiscreteBuilder21.PatchMsg`), from
the patches `L` with the entry `L.sel` of the selected patch in the message: at the global hits in
`lblG0`, where the label carried by the plaque datum is the label of the source, the message
determines the patch and its matching data (`Sat7DiscMsg.PatchLayer.binP_sel`; tex 3687–3691) -/
noncomputable def stageMsg {I : StratumInputs 𝔐 μ}
    {Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)} {p : ℕ} {P : PlaqueAtlas I.G Wf p}
    (ν : Measure (unitAreaLocus A)) [IsFiniteMeasure ν] (hνM : ν (μ.support)ᶜ = 0)
    (hνC : ∀ᵐ x ∂ν, ∀ q : I.G.Mt, I.G.pr q = x → I.G.comp q ∈ I.G.completeC)
    (lab : unitAreaLocus A → Measure (unitAreaLocus A)) (S : Set (Measure (unitAreaLocus A)))
    [Fact (ν (lab ⁻¹' S) ≠ 0)] {W : ℕ → unitAreaLocus A → ℝ} {Bst : ℝ} {C : CodeIn P}
    (CI : ChartRestIn P (stageMeas ν lab S) W Bst C) (L : Sat7DiscMsg.PatchLayer P) :
    PatchMsg (Pt := ℕ × P.𝒜) W Bst
      (fun j => (stageCR P ν hνM hνC lab S CI.toV2).Hs j ∩ lblG0 ν P C lab)
      (msgS (stageCR P ν hνM hνC lab S CI.toV2) (cellX C (L.sel W Bst))) lab p
      ((ℕ × P.𝒜) × (Fin p → ℝ)) :=
  L.toMsg Bst C lab (fun mc => mc.2.2) (fun _ _ _ => rfl)
    (fun j _ hω => ⟨hω.1, lblR_of_mem_lblG0 hω.2 j hω.1⟩)

/-- **the first-row record of the patch `i`** (`PatchCharts.PatchFirstRow`) from its data `R` and
the
 depth of the stage (`Sat8Depth.PatchRowIn.toRow`): the histories, the finite record
`⌊W_J⌋` and the revealed data are constructed (tex 2975–3004, 3043–3058) -/
noncomputable def stageRow {I : StratumInputs 𝔐 μ}
    {Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)} {p : ℕ} {P : PlaqueAtlas I.G Wf p}
    {ν : Measure (unitAreaLocus A)} [IsFiniteMeasure ν] (hνM : ν (μ.support)ᶜ = 0)
    (hνC : ∀ᵐ x ∂ν, ∀ q : I.G.Mt, I.G.pr q = x → I.G.comp q ∈ I.G.completeC)
    {lab : unitAreaLocus A → Measure (unitAreaLocus A)} {S : Set (Measure (unitAreaLocus A))}
    [Fact (ν (lab ⁻¹' S) ≠ 0)] {W : ℕ → unitAreaLocus A → ℝ} {Bst : ℝ} {C : CodeIn P}
    (CI : ChartRestIn P (stageMeas ν lab S) W Bst C) (L : Sat7DiscMsg.PatchLayer P) {nF : ℕ}
    {Ln : Sat8Depth.FlatLineIn (unitAreaLocus A) (ℕ × P.𝒜) nF} {hod : ℕ → unitAreaLocus A → ℝ}
    (hWD : Sat8Depth.FlatDepth Ln hod W)
    (hLnl : ∀ j, ∀ x ∈ Ln.H j, Ln.lbl j x = (PlaqueAtlasT.earlyPt P j x).1) (i : Fin L.Kp) {d : ℕ}
    (R : Sat8Depth.PatchRowIn (stageMeas ν lab S) Bst (L.ιp i) (L.hιp i) (L.Hcp i) Ln hod d) :
    PatchFirstRow (stageMeas ν lab S) W Bst ((stageMsg ν hνM hνC lab S CI L).ιp i)
      ((stageMsg ν hνM hνC lab S CI L).Hcp i) d :=
  R.toRow (L.hHcp i) hWD (L.glp i) (L.hglp i) fun j x hx hH =>
    (L.hgl i j x hx).trans (hLnl j x hH).symm

/-- **The patches of the stage** (tex 2894–2957, 3224–3260, 3597–3606, 3677–3691). The family is a
parameter of the stage; the one that is used is constructed from `Sat14Disc.DiscPatchIn`
(`Sat14Disc.fam`) -/
structure PatchFam {I : StratumInputs 𝔐 μ} {Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)}
    {p : ℕ} (P : PlaqueAtlas I.G Wf p) (ν : Measure (unitAreaLocus A))
    [IsFiniteMeasure ν] (hνM : ν (μ.support)ᶜ = 0)
    (hνC : ∀ᵐ x ∂ν, ∀ q : I.G.Mt, I.G.pr q = x → I.G.comp q ∈ I.G.completeC)
    (lab : unitAreaLocus A → Measure (unitAreaLocus A))
    (S : Set (Measure (unitAreaLocus A))) [Fact (ν (lab ⁻¹' S) ≠ 0)]
    {W : ℕ → unitAreaLocus A → ℝ} {Bst : ℝ} {C : CodeIn P}
    (CI : ChartRestIn P (stageMeas ν lab S) W Bst C) (Kc : Set ((ℕ × P.𝒜) × (Fin p → ℝ)))
    {Ln : Sat8Depth.FlatLineIn (unitAreaLocus A) (ℕ × P.𝒜) I.G.V.N}
    {hod : ℕ → unitAreaLocus A → ℝ} (hWD : Sat8Depth.FlatDepth Ln hod W)
    (hLnl : ∀ j, ∀ x ∈ Ln.H j, Ln.lbl j x = (PlaqueAtlasT.earlyPt P j x).1) where
  /-- (D/G) **the patches** (`Sat7DiscMsg.PatchLayer`, classified there), chosen after the budget:
  their readings, the global plaque label read in a patch, the discrete matching cells and the
  kernels.  The entry of the message of the selected patch (`PatchLayer.sel`: the patch first hit,
  its integer and its cell at this integer, tex 3600–3605, 3682–3684) and the patch layer of the
  messages (`stageMsg`) are defined from them; **that the message determines the kernel is proved**
-/
  L : Sat7DiscMsg.PatchLayer P
  /-- (D) the dimension of the first-row cells of the patches -/
  dP : ℕ
  /-- **The data of the first-row estimate on each patch** (`Sat8Depth.PatchRowIn`,
  classified there): the inverse of the reading, complete visits, comparable norms, the uniform
  cube coordinate and the contraction of the section between two visits (`Sat10Res.SecContr`).
  `Pr(H_j, f_j ≠ f̃_j) ≪ N^{-2}` (tex 3038–3041) and the uniform cells are theorems -/
  PR : ∀ i : Fin L.Kp, Sat8Depth.PatchRowIn (stageMeas ν lab S) Bst (L.ιp i) (L.hιp i) (L.Hcp i)
    Ln hod (dP + 1)
  /-- (D) "Denote by `𝒜` the standard Borel space of plaque data" (tex 2894): the plaque labels of
  the patches form a standard Borel space (needed for the outer label measure of each patch) -/
  [sb𝒜p : StandardBorelSpace (stageMsg ν hνM hνC lab S CI L).𝒜p]
  /-- **The inputs of Lemma 8.5 for each patch** (`PatchBranch`, the fields of `ChartsR` entering
  `ChartsR.hdom`, read in the patch `i`): the outer sections of the patch, its matching bins, the
  identification of the patch kernel with the outer label measure of the patch ("Use the associated
  outer label measure in each one", tex 3684), the corrected partner in the patch and its transport
  to the global earlier points, the branch cover of Lemma 8.5 and the configuration of Lemma 8.4 at
  the **retained** sources (`ι j ω ∈ Rt`), with **the partner exponent pinned** to the actual
  partner depth (`PatchBranchIn`, `betaP`), the branch cover being asked at the selected integer
  only (Lemma 8.5 of the patch is `PatchBranchIn.hdom`) -/
  PBI : ∀ i : Fin (stageMsg ν hνM hνC lab S CI L).Kp, PatchBranchPre (stageMeas ν lab S) W Bst
    ((stageMsg ν hνM hνC lab S CI L).ιp i) ((stageMsg ν hνM hνC lab S CI L).Hcp i)
      (stageRow hνM hνC CI L hWD hLnl i (PR i)).θ
    ((stageMsg ν hνM hνC lab S CI L).κp i) ((stageMsg ν hνM hνC lab S CI L).Φp i) (stageCR P ν hνM
      hνC lab S CI.toV2).ι
    (fun j => (stageCR P ν hνM hνC lab S CI.toV2).ι j ⁻¹' (stageCR P ν hνM hνC lab S CI.toV2).Rt)
    (fun j ω => (stageCR P ν hνM hνC lab S CI.toV2).qn j
      ((stageCR P ν hνM hνC lab S CI.toV2).θ j ((stageCR P ν hνM hνC lab S CI.toV2).ι j ω)))
    (stageCR P ν hνM hνC lab S CI.toV2).Cq (stageCR P ν hνM hνC lab S CI.toV2).j₀
  /-- (G) **the cubes of the patches cover the retained compact set**: "any inner point is covered …
A finite family suffices on the retained compact sets, using frame patches of compact closure …
Neither a good-growth test, nor a condition on the terminal point, nor a matching cell enters the
hit rule" (tex 2952–2957); "The earlier boxes can be taken from a fixed finite cover of the
retained compact set" (tex 3679–3680). Almost every source, since a conull set is taken out of the
hit regions (tex 3687–3689). asked for the sources with earlier point in the retained set of the
chart record (`CI.Rg`) **and in the compact restriction `Kc`**, whose points lie over a compact set
of regular points of the section (`Sat11Com.RetReg`). -/
  hcovP : ∀ j, ∀ᵐ ω ∂(stageMeas ν lab S), PlaqueAtlasT.earlyPt P j ω ∈ Kc →
    PlaqueAtlasT.earlyPt P j ω ∈ CI.Rg →
    ω ∈ ⋃ i, patchHs ((stageMsg ν hνM hνC lab S CI L).ιp i) ((stageMsg ν hνM hνC lab S CI L).Hcp i)
        j
  /-- (D) **the partner labels of a patch are global plaque labels through the same map as the
  source label** (`PatchLayer.glp`, the global plaque label read in the patch; `PatchLayer.hgl`):
  "Denote by `𝒜` the standard Borel space of plaque data `a`" (tex 2894: the plaque datum is
  intrinsic, the patches differ by their cube coordinates).  With it the test objects "computed at
  the source" (tex 3331) are functions of the data revealed in the patch -/
  hPgl : ∀ i : Fin L.Kp, (PBI i).gl = L.glp i
  /-- (D) **the matching bins of a patch refine those of the stage** at the integers within one of
  the prescribed one: the bins of the patch are read off the global plaque datum ("the matching bins
  at the prescribed integer `m`", tex 2897–2899); the integers (8.4) computed from the hits of the
  patch and from all hits differ by at most one (`Sat6Cell.abs_mjOf_sub_le`), so the prover records
  in
  the patch the stage bins at `m - 1, m, m + 1` -/
  href : ∀ (i : Fin L.Kp) N j (m₁ m₂ : ℤ) a a', |m₂ - m₁| ≤ 1 →
    (PBI i).ψ N j m₁ a' = (PBI i).ψ N j m₁ a → C.ψS N j m₂ (L.glp i a') = C.ψS N j m₂ (L.glp i a)
  /-- (D) **"Conditional support on the exact fiber"** (tex 2903–2904) at the hits: the statement
  holds for almost every plaque label and all integers (`Sat6Cell.ae_expKernel_fiber`); the
  exceptional null set of labels is taken out of the hit regions of the patches ("pulling the
  conull sets back to the sources before selecting witnesses", tex 3687–3689). -/
  hfib : ∀ i : Fin (stageMsg ν hνM hνC lab S CI L).Kp, (PBI i).HitFibre
  /-- (D) the hits of the patches have a genuine flag at the present (the exceptional null set is
  taken out of the hit regions, tex 3687–3689) -/
  hH0 : ∀ i j ω, ω ∈ patchHs (L.ιp i) (L.Hcp i) j → ω ∈ Ln.H 0
  /-- (D) the partners off the exceptional null set of a patch lie in its hit region ("pulling the
  conull sets back to the sources before selecting witnesses", tex 3687–3689) -/
  hNx : ∀ i N j y, y ∉ (PBI i).Nexc N j → y ∈ L.Hcp i j
  /-- (D) the hits of the patches are complete hits of the stage atlas (tex 2943–2945) -/
  hhit : ∀ (i : Fin L.Kp) j ω, ω ∈ patchHs (L.ιp i) (L.Hcp i) j →
    PlaqueAtlasT.earlyPt P j ω ∈ PlaqueAtlasT.hitReg P j

attribute [instance] PatchFam.sb𝒜p

/-- **`StageRestGB24` with the index and the coordinates of Lemma 7.17 fixed**. All fields of
`DiscreteBuilder24.StageRestGB24` are kept with their classification and quotes (there), except:
the index space `B` is `Cmp × ℝ^dV`, the index is `qc = qcP Pf` (fields `Pf, hPm, hPc`); the
coordinates are `Ψ = PsiCL Dl lab`, the centred coordinates (7.7)–(7.8) of the stage coordinate
data `Dl` (`w = dw + 1`); the fields `C77`, `hslS` are asked for the uncentred coordinates
`PsiL Dl lab` (`C77L`, `hslSL`: the construction `SlicePL.sliceLink0_lcOf` is for these) and
transferred to `PsiCL Dl lab` by the recentering (7.8) (`toGB24`); the field `in717`
(`Nonempty (In717F …)` at a.e. label, the faithful package `Stage717.In717F`) is replaced by
`in717S3` (the inputs `Sat6L717.In717StageIn3`: no conclusion of a step of the lemma among them),
with the global inputs `hP`, `hcf`, `pol` (G) and the instances `eB`, `cgB` (constructed from
`GD`). `toGB24` rebuilds the `StageRestGB24`.

The top theorem asks the prover for the choices `Sat7DiscChart.ChartChoice` only and supplies the
record (`Sat7DiscChart.exists_isRec`). The label statement `hlblS` ("the old label is identical,
including the original ergodic label", tex 3023–3025: the label carried by the plaque datum is the
label of the source, almost surely) is a parameter as well, proved by the top theorem
(`Sat6Labels.hlblS_of_earlier`) for the label `lblR_of_atlas` of an atlas with labels.

`hd` and `I7` are parameters; `hm` (packing dimension) is an argument of `toGB24`, supplied by the
pins of the top theorem; `hLκ`, `hfinS` are proved in `toGB24`. -/
structure StageRestGB24F (I : StratumInputs 𝔐 μ) (GD : GeomData I)
    (hdeck : I.G.DeckPermutesComponents)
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
    (Kc : Set ((ℕ × P.𝒜) × (Fin p → ℝ))) (hKc : MeasurableSet Kc)
    {Bst : ℝ} {C : CodeIn P} (CI : ChartRestIn P (stageMeas ν lab S) W Bst C)
    (hd : K.d = I.G.V.dV)
    (hlblS : ∀ᵐ ω ∂ν, ∀ j, PlaqueAtlasT.earlyPt P j ω ∈ PlaqueAtlasT.hitReg P j →
      C.lblR (PlaqueAtlasT.earlyPt P j ω).1 = lab ω)
    (I7 : Sec7Inputs I.G) (Ln : Sat8Depth.FlatLineIn (unitAreaLocus A) (ℕ × P.𝒜) I.G.V.N)
    (hod : ℕ → unitAreaLocus A → ℝ) (hWD : Sat8Depth.FlatDepth Ln hod W)
    (hLnl : ∀ j, ∀ x ∈ Ln.H j, Ln.lbl j x = (PlaqueAtlasT.earlyPt P j x).1)
    {FI : FlatInputs I.G} {rF : ℕ} {Fg : Cover.FlatBundle FI 0 → Cover.FlatBundle.bSub FI rF}
    {Fk : Cover.FlatBundle FI 0 → Cover.FlatBundle.bSub FI (rF + 1)}
    (DL : Sat8Depth.FlagLabelIn I FI Fg Fk P Kc) (cW Rb : ℝ)
    (Pf : I.G.Mt → Matrix (Fin I.G.V.dV) (Fin I.G.V.dV) ℝ) (hPm : Measurable Pf)
    (hPc : ∀ q q', I.G.comp q = I.G.comp q' → Pf q = Pf q') (Wlate : ℝ) (jL : ℕ)
    (Fm : PatchFam P ν hνM hνC lab S CI Kc hWD hLnl) (γL : ℝ)
    (CN CE : ℝ≥0) (Ct : Set (unitAreaLocus A)) (𝒢 : Set (ℕ × P.𝒜)) (Np Nt : ℕ) (κ₂ ρ : ℝ)
    (Gs : {s : Set (unitAreaLocus A) // MeasurableSet s}) where
  /-- (C) the constant `B` of the subsequences and of the integers (8.4) -/
  hBst : 0 < Bst
  /-- (D) the terminal set of the stage is measurable (the prover names it, `Ech`) -/
  hE : MeasurableSet E
  /-- (G) **the sheet atlas** (`Sheets717Atlas.SheetAtlas`; tex 2783–2800, 2943–2955); it exists
  for every marked cover (`Sat14.nonempty_sheetAtlas`). -/
  𝒜S : Thm18.Sheets717Atlas.SheetAtlas I.G
  /-- (D) the levels of the growth restriction ("Compact and growth restrictions", tex 2858–2859).
The builder works on `Gr J ∩ Gs`, with the conull set `Gs` of sources handed to the prover
("pulling the conull sets back to the sources before selecting witnesses", tex 3687–3689). `hGrH`
(the levels consist of single-branch sources, with transported stage planes, labels in the used set
and genuine flags along the visits) are the properties of `Gs` (`Sat15Disc.exists_srcSet`) -/
  Gr : ℕ → Set (unitAreaLocus A)
  /-- (D) -/
  hGrm : ∀ J, MeasurableSet (Gr J)
  /-- (D) -/
  hGr : Monotone Gr
  /-- (C) the levels exhaust the sources: the loss of a high level is small ("losing arbitrarily
little mass", tex 3678–3679). almost every source **of the stage** (`stageMeas ν lab S`). -/
  hGr_ae' : ∀ᵐ ω ∂(stageMeas ν lab S), ω ∈ ⋃ J, Gr J
  /-- (C) the exponent of the polynomial overhead, fixed first (tex 4053) -/
  hq : 1 ≤ K.q
  /-- (D) the test parameters (fixed at the block length `h`) -/
  Tp : TestPar
  /-- (D) the row test (eq:rowtest) is among the joint tests exactly at `k = 2n` ("At `k = 2n` the
  same is true of", tex 3339–3345).  an equivalence; the row test is proved at `k = 2n` only -/
  htop : Tp.top = true ↔ ¬ UseFr
  /-- (D) "(eq:rowtest) with `τ = e^{-6h}`" (tex 3813).  an equality, as in the paper (a tolerance
  `0` cannot be met) -/
  hτr : ¬ UseFr → Tp.τr = Real.exp (-(6 * h))
  /-- (D) the graph-test tolerance is pinned (tex 3874, 3887–3888) -/
  hτ : Tp.τ = Real.exp (-(10 * (h : ℝ)))
  /-- (D) the widths of the tests are those of the cells: "fixed admissible widths `c, c_r`" (tex
  3336,
  2877–2880; the depth of the tests is the actual depth, no depth scale of a bin) -/
  hTpc : Tp.c = C.c
  /-- (D) the same for the graph test; "Omit the relative test if `Q = 0`" (tex 3343). "`Q ≠ 0`" is
  `d_q ≠ 0`, `d_q = r - s` the dimension of `Q` in the stage data (`Sat13Disc.qB`); it was a free
  Boolean field -/
  hTpcr : Tp.cr = Sat12Disc.κQ (Sat13Disc.qB dq) * C.cr
  /-- (D) the retention share, fixed first ("with arbitrarily small loss", tex 3356) -/
  εR : ℝ≥0∞
  /-- (C) -/
  hεR : 0 < εR
  /-- (D) the first late visit allowed ("the starting index can depend on the widths", tex 4068) -/
  jl₀ : ℕ
  /-- (C) visits are counted from `1` -/
  hjl₀ : 1 ≤ jl₀
  /-- (C) the first late visit is after the one handed to the prover: from `jL` on the depth is at
  least `Wlate` and, if `Q ≠ 0`, `e^{h+2} c e^{-W_j} ≤ c_r e^{-j}` at the retained visits over `Kc`
  (`Sat13Disc.LateSet`; tex 3080–3081, 3887–3888, 4068).  these two limits were the fields
  `hWlate`, `hWr`; they are theorems (`Sat13Disc.exists_lateSet`) and arguments of `toGB24` -/
  hjL : jL ≤ jl₀
  /-- **The depth comparison on each patch** (`Sat11Depth.PatchDepthIn`; Lemma 8.4, tex 1940–1968,
  3146–3211), for the planes, transports and representatives of the flat line data `Ln` of the
  depth, the terminal norm `DL.tF`, the second rows `πy_j` in the flat absolute coordinates and the
  coordinates of `P` in the message code. The correction `H_*` and its bounds (`DepthLow`) and
  (eq:bj) are theorems (`PatchDepthIn.hdepthC`, `hbj`), and eq:FYGY at the retained late visits is
  proved in Hodge norms for the number `γL` (`Sat14Disc.exists_GYset`; the premise `hGY` of
  `toGB24`). `CN` is the constant of the comparisons of the flat and the Hodge norms at the hits of
  the patches (tex 1950–1951, 2955, 3162–3163; `Sat14Disc.exists_normBd`; the premise `hNB` of
  `toGB24`). The bounds at the terminal ends over the terminal set `Ct` (`‖T‖ ≪ d⁻¹`, the angle of
  `G_Y` with the line of `πY₂`, the second row, the terminal representative; tex 3154–3165, 3188)
  are proved with the constant `CE` (`Sat14Disc.exists_endC`; the premises `hEB`, `hTB`, `hRt`) -/
  PD : ∀ i : Fin (stageMsg ν hνM hνC lab S CI Fm.L).Kp, Sat11Depth.PatchDepthLow (Fm.PBI i) Ln DL.tF
    (fun j ω => I.G.V.absP (rows I.G j ω).2) C.pc C.c
    (Real.exp (DL.Ct + CN) * γL) CN CE Ct
  /-- (D) the forecast shares of the patches -/
  εFp : Fin (stageMsg ν hνM hνC lab S CI Fm.L).Kp → ℝ≥0∞
  /-- (D) the forecast shares of the patches are positive -/
  hεFp : ∀ i, 0 < εFp i
  /-- (E7 + G) **the inputs of Lemma 8.8 on each patch at every retention, in the paper's order of
  choices and with the paper's exceptional sets** (classification in `Sat10Geom.TermPairs` (the
  model `AltModelSE` is built from it) and `Sat10Len.PatchTests`). Include the terminal points, …
  flags, kernel frames and quotient representatives. Their simultaneous retention costs arbitrarily
  little" (tex 3359–3364). So the prover names the complement `Bad ⊇ Bad₀` of that compact set,
  inside the retained set `Bad₀ᶜ` of the locally symmetric rays, at the cost of the second half of
  the share `ε_R`. The loss of `Bad` is asked in the averaged form of Convention 8.1 (tex
  2926–2933). `r` is fixed before the model, whose partner rays, limits at late times included, are
  dilations of rays of retained terminal centres (`Disc38Repair.AltModelSE`). -/
  pkP : haveI := countablyGenerated_idx GD; haveI := measurableEq_idx GD
    ∀ jl : ℕ, jl₀ ≤ jl → ∀ (J : ℕ) (Bad₀ : Set ((ℕ × P.𝒜) × (Fin p → ℝ)))
      (_hBad₀ : MeasurableSet Bad₀),
    (∀ j, (stageMeas ν lab S).map ((stageCR P ν hνM hνC lab S CI.toV2).ι j) Bad₀ ≤
      εR / 2) →
    ∀ (r : ℝ) (hr : 0 < r)
      -- the sets from which the prover takes the compact family of terminal centres
      -- (inner regularity, tex 3359–3364): the genuine centres are conull
      -- (`Sat10Geom.ae_centerOK`), and the centres of the points outside `Bad₀` have the common
      -- identity neighbourhood (Lemma 7.17). The set of the genuine centres itself.
      (Gok : Set I.G.Mt)
      (hGok : ∀ q ∈ Gok, LocSymBall (ThetaM I.G (GeomCoords.bump (dw + 1)) (PsiCL Dl lab) (qcP Pf)
        (lcJ I I7 (measurable_qcP hPm)) lab q) r),
      (∀ᵐ z ∂ν, lab z ∈ S → ∀ᵐ q ∂(I.G.lift (lab z)), Sat10Geom.CenterOK Pf Dl lab
        (GeomCoords.bump (dw + 1)) (lcJ I I7 (measurable_qcP hPm)) q) →
      (∀ y, y ∉ Bad₀ → I.G.sec (PlaqueAtlasT.toZero P y.1.1 y) ∈ Gok) →
    ∃ Bad : Set ((ℕ × P.𝒜) × (Fin p → ℝ)), Bad₀ ⊆ Bad ∧ MeasurableSet Bad ∧
      (∀ᶠ N : ℕ in Filter.atTop, ∑ j ∈ Finset.Icc 1 N,
        (stageMeas ν lab S).map ((stageCR P ν hνM hνC lab S CI.toV2).ι j) Bad ≤
          N * εR) ∧
    ∀ (i : Fin (stageMsg ν hνM hνC lab S CI Fm.L).Kp)
      -- a null set of pairs of the hit experiment, given: the partners off the matching
      -- cell of the source (`PatchBranchPre.HitFibre.null`; tex 2903–2904, 3687–3689)
      (Nlg : ℕ → ℕ → Set (unitAreaLocus A × (ℕ × P.𝒜)))
      (hNlg : ∀ N j, hitE (stageMeas ν lab S) (fun N j => patchHs
          ((stageMsg ν hνM hνC lab S CI Fm.L).ιp i) ((stageMsg ν hνM hνC lab S CI Fm.L).Hcp i) j ∩
          {ω | 0 < (stageCR P ν hνM hνC lab S CI.toV2).uOf
            (Kc ∩ StageLossV4.ChartsR.Kg (stageCR P ν hνM hνC lab S CI.toV2)
              (Gb7 I.G P hd K.KJ lamB γ lamI εI C₁ h jl) jl) (Gr J ∩ Gs.1) N j ω})
        (patchV W Bst ((stageMsg ν hνM hνC lab S CI Fm.L).ιp i)
          ((stageMsg ν hνM hνC lab S CI Fm.L).Hcp i))
        (stageRow hνM hνC CI Fm.L hWD hLnl i (Fm.PR i)).measurable_patchV
        ((stageMsg ν hνM hνC lab S CI Fm.L).κp i) N j (Nlg N j) = 0),
      Sat10Geom.DiscFcInputsS DL (stageMeas_ac ν hνM)
      (ae_stageMeas_of_ae ν hνC) CI.toV2
      (fun j => patchHs ((stageMsg ν hνM hνC lab S CI Fm.L).ιp i) ((stageMsg ν hνM hνC lab S CI
          Fm.L).Hcp
        i) j) (patchV W Bst ((stageMsg ν hνM hνC lab S CI Fm.L).ιp i) ((stageMsg ν hνM hνC lab S CI
        Fm.L).Hcp i)) Fm.dP (stageRow hνM hνC CI Fm.L hWD hLnl i (Fm.PR i)).cell
      ((stageMsg ν hνM hνC lab S CI Fm.L).Φp i) Bad r
      (Sat13Disc.relPar Tp (Sat13Disc.qB dq)) I7 hPc Dl lab (GeomCoords.bump (dw + 1))
      (lcJ I I7 (measurable_qcP hPm))
      (Cok := {q | Sat10Geom.CenterOK Pf Dl lab (GeomCoords.bump (dw + 1))
        (lcJ I I7 (measurable_qcP hPm)) q}) (fun _ h => h) hGok
      (fun N j => {ω | 0 < (stageCR P ν hνM hνC lab S CI.toV2).uOf
        (Kc ∩ StageLossV4.ChartsR.Kg (stageCR P ν hνM hνC lab S CI.toV2)
          (Gb7 I.G P hd K.KJ lamB γ lamI εI C₁ h jl) jl) (Gr J ∩ Gs.1) N j ω})
      (stageRow hνM hνC CI Fm.L hWD hLnl i (Fm.PR i)).measurable_patchV
        ((stageMsg ν hνM hνC lab S CI Fm.L).κp i) (Fm.PBI i).gl C.lblR
        (Sat15Disc.cΔ K I.G.V κ₂ C.c C.cr (C.cr / C.c) (Sat13Disc.qB dq))
        (Sat15Disc.cHH K I.G.V κ₂ C.c) (Sat16Disc.cBst I.G Rb ρ) Rb Nlg hNlg
  /-- (C) (order of choices) the shares of the source restrictions, the partner retention of all
patches and the forecasts of all patches are below half the budget (the other half is the share of
the compact and growth restrictions: "Choose the compact bounds and coarse patches to meet their
share of this budget", tex 4056–4057). the factor `∑ C_dom` multiplies `ε_R` only. `ε_R` is chosen
after all patches -/
  hbud : (CI.toV2.ηq + CI.toV2.εG) + εb +
    (∑ i, (Fm.PBI i).Cdom) * εR +
    ∑ i, εFp i < ENNReal.ofReal (bud / 2)
  /-- (C) **the numbers of the grid** (`Sat15Disc.GridNum`): explicit inequalities, met in the
  order of tex 4053–4070 (`Sat15Disc.exists_gridNum`). They are the only choices in the grid
  (Definition 9.1(c), Lemma 9.6, Convention 7.1; tex 3063–3083, 3600–3610, 3778–3947). The
  message code is constructed now (`Sat15Disc.stdCode`, from the premise `hC` of `toGB24`), and
  these records are theorems for it (`Sat15Disc.std_all`) -/
  num : Sat15Disc.GridNum I hd (Sat13Disc.qB dq) UseFr p h jl₀ Np Fm.L.Kp Nt cW Rb κ₂ ρ Wlate C.c
    C.cr C.δ γ

end BuilderGB24F

section DerivedGB24F

variable {I : StratumInputs 𝔐 μ} {GD : GeomData I} {hdeck : I.G.DeckPermutesComponents}
  {Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)} {p : ℕ}
  {P : PlaqueAtlas I.G Wf p} {ν : Measure (unitAreaLocus A)} [IsFiniteMeasure ν]
  {hνM : ν (μ.support)ᶜ = 0}
  {hνC : ∀ᵐ x ∂ν, ∀ q : I.G.Mt, I.G.pr q = x → I.G.comp q ∈ I.G.completeC}
  {lab : unitAreaLocus A → Measure (unitAreaLocus A)} {hL : LabelData ν lab}
  {S : Set (Measure (unitAreaLocus A))} {hS : MeasurableSet S} [Fact (ν (lab ⁻¹' S) ≠ 0)]
  {E : Set (unitAreaLocus A)} {W : ℕ → unitAreaLocus A → ℝ} {K : DiscreteConstants}
  {Irt lamI lamJ γ bud : ℝ} {h : ℕ} {dw dq : ℕ}
  {Dl : Measure (unitAreaLocus A) → I.CoordData dw dq} {UseFr : Prop}
  {εb : ℝ≥0∞} {εI C₁ lamB : ℝ}
  {Wst : Measure (unitAreaLocus A) → I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)}
  {Kc : Set ((ℕ × P.𝒜) × (Fin p → ℝ))} {hKc : MeasurableSet Kc}
  {Bst : ℝ} {C : CodeIn P} {CI : ChartRestIn P (stageMeas ν lab S) W Bst C}
  {hd : K.d = I.G.V.dV}
  {hlblS : ∀ᵐ ω ∂ν, ∀ j, PlaqueAtlasT.earlyPt P j ω ∈ PlaqueAtlasT.hitReg P j →
    C.lblR (PlaqueAtlasT.earlyPt P j ω).1 = lab ω}
  {I7 : Sec7Inputs I.G}
  {Ln : Sat8Depth.FlatLineIn (unitAreaLocus A) (ℕ × P.𝒜) I.G.V.N} {hod : ℕ → unitAreaLocus A → ℝ}
  {hWD : Sat8Depth.FlatDepth Ln hod W}
  {hLnl : ∀ j, ∀ x ∈ Ln.H j, Ln.lbl j x = (PlaqueAtlasT.earlyPt P j x).1}
  {FI : FlatInputs I.G} {rF : ℕ} {Fg : Cover.FlatBundle FI 0 → Cover.FlatBundle.bSub FI rF}
  {Fk : Cover.FlatBundle FI 0 → Cover.FlatBundle.bSub FI (rF + 1)}
  {DL : Sat8Depth.FlagLabelIn I FI Fg Fk P Kc} {cW Rb : ℝ}
  {Pf : I.G.Mt → Matrix (Fin I.G.V.dV) (Fin I.G.V.dV) ℝ} {hPm : Measurable Pf}
  {hPc : ∀ q q', I.G.comp q = I.G.comp q' → Pf q = Pf q'} {Wlate : ℝ} {jL : ℕ}
  {Fm : PatchFam P ν hνM hνC lab S CI Kc hWD hLnl} {γL : ℝ} {CN CE : ℝ≥0}
  {Ct : Set (unitAreaLocus A)} {𝒢 : Set (ℕ × P.𝒜)} {Np Nt : ℕ} {κ₂ ρ : ℝ}
  {Gs : {s : Set (unitAreaLocus A) // MeasurableSet s}}

/-- **the uniformity of the hit coordinate of each patch given the label** ("Given the label at a
hit, `z` is uniform on `I`", tex 2937–2945) -/
theorem StageRestGB24F.huniP
    (_T : StageRestGB24F I GD hdeck P ν hνM hνC lab hL S hS E W K Irt lamI lamJ γ bud h Dl UseFr
      εb εI C₁ lamB Wst Kc hKc CI hd hlblS I7 Ln hod hWD hLnl DL cW Rb Pf hPm hPc Wlate jL Fm γL CN
          CE Ct 𝒢 Np Nt κ₂ ρ Gs) :
    ∀ (i : Fin (stageMsg ν hνM hνC lab S CI Fm.L).Kp) N j,
    ∀ᵐ a ∂(hitLaw (stageMeas ν lab S) ((stageMsg ν hνM hνC lab S CI Fm.L).ιp i j)
      ((stageMsg ν hνM hνC lab S CI Fm.L).Hcp i j)).fst, ∀ c,
      (hitLaw (stageMeas ν lab S) ((stageMsg ν hνM hνC lab S CI Fm.L).ιp i j)
        ((stageMsg ν hνM hνC lab S CI Fm.L).Hcp i j)).condKernel a
        ((stageRow hνM hνC CI Fm.L hWD hLnl i (Fm.PR i)).cc N j ⁻¹' {c}) =
          (Fintype.card (Fin (Fm.dP + 1) → Fin (N + 1)) : ℝ≥0∞)⁻¹ :=
  fun i N j => (Fm.PR i).huni N j

omit [IsFiniteMeasure ν] [Fact (ν (lab ⁻¹' S) ≠ 0)] in
/-- `Sat15Disc.close_of_ψS` for a code equal to the constructed one -/
lemma close_of_code {q : Bool} {LC : GeomAtlas.LabelCode (unitAreaLocus A)}
    {lbl : ℕ × P.𝒜 → Measure (unitAreaLocus A)} {hlbl : Measurable lbl} {pix : ℕ × P.𝒜 → ℕ}
    {hpix : Measurable pix} {c cr δ : ℝ} {hc₀ : 0 < c} {hcr₀ : 0 < cr} {hδ₀ : 0 < δ}
    (hC : C = Sat15Disc.stdCode I.G P hd q LC hlbl hpix hc₀ hcr₀ hδ₀) {N j : ℕ} {mz : ℤ}
    {a a' : ℕ × P.𝒜} (h : C.ψS N j mz a' = C.ψS N j mz a) :
    pix a = pix a' ∧
    (∀ k, |(Sat15Disc.stdCode I.G P hd q LC hlbl hpix hc₀ hcr₀ hδ₀).pc a' k -
      (Sat15Disc.stdCode I.G P hd q LC hlbl hpix hc₀ hcr₀ hδ₀).pc a k| ≤
        c * Real.exp (-(mz : ℝ))) ∧
    ∀ k, |(Sat15Disc.stdCode I.G P hd q LC hlbl hpix hc₀ hcr₀ hδ₀).gc a' k -
      (Sat15Disc.stdCode I.G P hd q LC hlbl hpix hc₀ hcr₀ hδ₀).gc a k| ≤
        cr * Real.exp (-(j : ℝ)) := by
  subst hC
  exact Sat15Disc.close_of_ψS h

/-- **the bounds of the matched pairs at the retained sources** (tex 3063–3067, 3399, 3471–3473;
`Sat10Len.PairOK` with the constants `cΔ, cHH` of the constructed code) -/
theorem StageRestGB24F.pairOK
    (T : StageRestGB24F I GD hdeck P ν hνM hνC lab hL S hS E W K Irt lamI lamJ γ bud h Dl UseFr
      εb εI C₁ lamB Wst Kc hKc CI hd hlblS I7 Ln hod hWD hLnl DL cW Rb Pf hPm hPc Wlate jL Fm γL CN
          CE Ct 𝒢 Np Nt κ₂ ρ Gs)
    (hGsg : Gs.1 ⊆ I.G.good ∩ (Sat13Disc.StageReads I P lab UseFr (K.m - 1) ∩
      Sat15Disc.VisOK I P C.lblR lab 𝒢))
    {LC : GeomAtlas.LabelCode (unitAreaLocus A)} {lbl : ℕ × P.𝒜 → Measure (unitAreaLocus A)}
    {hlbl : Measurable lbl} {pix : ℕ × P.𝒜 → ℕ} {hpix : Measurable pix} {c cr δ : ℝ} {hc₀ : 0 < c}
    {hcr₀ : 0 < cr} {hδ₀ : 0 < δ}
    (hC : C = Sat15Disc.stdCode I.G P hd (Sat13Disc.qB dq) LC hlbl hpix hc₀ hcr₀ hδ₀)
    {pG : P.𝒜 → ℕ} (hPix : Sat15Disc.PixOK I.G P hd pG 𝒢 Rb ρ pix)
    (hUsed : Sat15Disc.IsUsed I P C.lblR 𝒢)
    (hlow : ∀ j ω, PlaqueAtlasT.earlyPt P j ω ∈ PlaqueAtlasT.hitReg P j →
      PlaqueAtlasT.earlyPt P j ω ∈ Kc → PlaqueAtlasT.earlyPt P j ω ∈ CI.Rg →
        Sat15Disc.LowBd I.G.V (labFrame I.G P (PlaqueAtlasT.earlyPt P j ω).1) κ₂)
    (hRb : ∀ (j : ℕ) (ω : unitAreaLocus A), PlaqueAtlasT.earlyPt P j ω ∈ PlaqueAtlasT.hitReg P j →
      PlaqueAtlasT.earlyPt P j ω ∈ Kc → eucl (rows I.G j ω).1 ≤ Rb ∧ eucl (rows I.G j ω).2 ≤ Rb)
    (hLH : ∀ j, Ln.H j ⊆ DL.H j) (hQK : dq = 0 → p + 1 + (rF + 1) = I.G.V.N + I.G.V.r)
    (hWr : Sat13Disc.qB dq = true → ∀ j ω, jL ≤ j →
      PlaqueAtlasT.earlyPt P j ω ∈ PlaqueAtlasT.hitReg P j → PlaqueAtlasT.earlyPt P j ω ∈ Kc →
        PlaqueAtlasT.earlyPt P j ω ∈ CI.Rg →
          Real.exp (h + 2) * (C.c * Real.exp (-W j ω)) ≤ C.cr * Real.exp (-(j : ℝ)))
    {jl : ℕ} (hjl : T.jl₀ ≤ jl) (J : ℕ) (i : Fin (stageMsg ν hνM hνC lab S CI Fm.L).Kp)
    (c₁ : (stageMsg ν hνM hνC lab S CI Fm.L).𝒜p → Fin (p + 1) → ℝ)
    (cw : (stageMsg ν hνM hνC lab S CI Fm.L).𝒜p → Fin (Fm.dP + 1) → Fin (p + 1) → ℝ)
    (Cb Mc : ℝ) (N j : ℕ) (q : unitAreaLocus A × (ℕ × P.𝒜))
    (hHi : q.1 ∈ patchHs ((stageMsg ν hνM hνC lab S CI Fm.L).ιp i)
      ((stageMsg ν hνM hνC lab S CI Fm.L).Hcp i) j)
    (_hHs : q.1 ∈ (stageCR P ν hνM hνC lab S CI.toV2).Hs j)
    (hu : q.1 ∈ {ω | 0 < (stageCR P ν hνM hνC lab S CI.toV2).uOf
      (Kc ∩ StageLossV4.ChartsR.Kg (stageCR P ν hνM hνC lab S CI.toV2)
        (Gb7 I.G P hd K.KJ lamB γ lamI εI C₁ h jl) jl) (T.Gr J ∩ Gs.1) N j ω})
    (hNl : q ∉ {q : unitAreaLocus A × (ℕ × P.𝒜) |
      C.ψS N j (patchV W Bst ((stageMsg ν hνM hνC lab S CI Fm.L).ιp i)
        ((stageMsg ν hνM hνC lab S CI Fm.L).Hcp i) N j q.1).1 q.2 ≠
      C.ψS N j (patchV W Bst ((stageMsg ν hνM hνC lab S CI Fm.L).ιp i)
        ((stageMsg ν hνM hνC lab S CI Fm.L).Hcp i) N j q.1).1
          ((Fm.PBI i).gl (patchV W Bst ((stageMsg ν hνM hνC lab S CI Fm.L).ιp i)
            ((stageMsg ν hνM hνC lab S CI Fm.L).Hcp i) N j q.1).2)})
    (h0 : eucl (labFrame I.G P ((Fm.PBI i).gl (patchV W Bst
      ((stageMsg ν hνM hνC lab S CI Fm.L).ιp i) ((stageMsg ν hνM hνC lab S CI Fm.L).Hcp i)
        N j q.1).2) *ᵥ c₁ (patchV W Bst ((stageMsg ν hνM hνC lab S CI Fm.L).ιp i)
          ((stageMsg ν hνM hνC lab S CI Fm.L).Hcp i) N j q.1).2) ≤ Mc)
    (hw : ∀ k, eucl (labFrame I.G P ((Fm.PBI i).gl (patchV W Bst
      ((stageMsg ν hνM hνC lab S CI Fm.L).ιp i) ((stageMsg ν hνM hνC lab S CI Fm.L).Hcp i)
        N j q.1).2) *ᵥ cw (patchV W Bst ((stageMsg ν hνM hνC lab S CI Fm.L).ιp i)
          ((stageMsg ν hνM hνC lab S CI Fm.L).Hcp i) N j q.1).2 k) ≤ Mc)
    (hb : ∀ e, eucl (labFrame I.G P ((Fm.PBI i).gl (patchV W Bst
      ((stageMsg ν hνM hνC lab S CI Fm.L).ιp i) ((stageMsg ν hνM hνC lab S CI Fm.L).Hcp i)
        N j q.1).2) *ᵥ e) ≤ 1 → ∃ (a₀ : ℝ) (al : Fin (Fm.dP + 1) → ℝ),
          e = a₀ • c₁ (patchV W Bst ((stageMsg ν hνM hνC lab S CI Fm.L).ιp i)
            ((stageMsg ν hνM hνC lab S CI Fm.L).Hcp i) N j q.1).2 +
              ∑ k, al k • cw (patchV W Bst ((stageMsg ν hνM hνC lab S CI Fm.L).ιp i)
                ((stageMsg ν hνM hνC lab S CI Fm.L).Hcp i) N j q.1).2 k ∧
                  |a₀| + ∑ k, |al k| ≤ Cb) :
    Sat10Len.PairOK P Kc (patchV W Bst ((stageMsg ν hνM hνC lab S CI Fm.L).ιp i)
      ((stageMsg ν hνM hνC lab S CI Fm.L).Hcp i)) (Fm.PBI i).gl c₁ cw Cb
      (Sat15Disc.cΔ K I.G.V κ₂ C.c C.cr (C.cr / C.c) (Sat13Disc.qB dq) Rb)
      (Sat15Disc.cΔ K I.G.V κ₂ C.c C.cr (C.cr / C.c) (Sat13Disc.qB dq) Mc)
      (Sat15Disc.cHH K I.G.V κ₂ C.c Mc) N j q := by
  obtain ⟨ω, a'⟩ := q
  have hh := Fm.hhit i j ω hHi
  have hk := (mem_K_of_uOf_pos (stageCR P ν hνM hνC lab S CI.toV2) (N := N) hu).1
  have hrg := (mem_Rt_of_uOf_pos (stageCR P ν hνM hνC lab S CI.toV2) (N := N) hu).2
  have hg := ChartsR.good_of_uOf_pos (stageCR P ν hνM hνC lab S CI.toV2) (N := N) hu
  obtain ⟨v1, v2, v3⟩ := (hGsg (gr_of_uOf_pos N hu).2).2.2 j hh
  have hst := stratum_rows I.G P hg.2.2.2 hh.2
  have hgl : (Fm.PBI i).gl (patchV W Bst ((stageMsg ν hνM hνC lab S CI Fm.L).ιp i)
      ((stageMsg ν hνM hνC lab S CI Fm.L).Hcp i) N j ω).2 = (PlaqueAtlasT.earlyPt P j ω).1 := by
    rw [Fm.hPgl i]; exact Fm.L.hgl i j ω hHi
  have hψ := not_not.1 hNl
  have hR1 := hRb j ω hh hk
  have hmj := StratumSkel.mjOf_spec W Bst (patchHs ((stageMsg ν hνM hνC lab S CI Fm.L).ιp i)
    ((stageMsg ν hνM hνC lab S CI Fm.L).Hcp i)) N j ω
  have hBm : Sat13Disc.qB dq = true → Real.exp ((j : ℝ) -
      (patchV W Bst ((stageMsg ν hνM hνC lab S CI Fm.L).ιp i)
        ((stageMsg ν hνM hνC lab S CI Fm.L).Hcp i) N j ω).1) ≤ C.cr / C.c := fun hq => by
    have h1 := (Sat12Disc.ratio_le C hmj.2
      (hWr hq j ω (T.hjL.trans <| hjl.trans hg.2.1) hh hk hrg)).1
    unfold Sat12Disc.sideA at h1
    rw [le_div_iff₀ C.hc, sub_eq_add_neg, Real.exp_add]
    have h2 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (j : ℝ)).le
    have h3 : Real.exp (j : ℝ) * Real.exp (-(j : ℝ)) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    calc _ = Real.exp (j : ℝ) * (C.c * Real.exp (-((mjOf W Bst
          (patchHs ((stageMsg ν hνM hνC lab S CI Fm.L).ιp i)
            ((stageMsg ν hνM hνC lab S CI Fm.L).Hcp i)) N j ω : ℤ) : ℝ))) := by
          simp only [patchV]; ring
      _ ≤ _ := h2
      _ = C.cr * (Real.exp (j : ℝ) * Real.exp (-(j : ℝ))) := by ring
      _ = C.cr := by rw [h3, mul_one]
  have hSr : Sat15Disc.SrcOK I.G P 𝒢 C.lblR I.relStab Rb κ₂ (PlaqueAtlasT.earlyPt P j ω).1 :=
    ⟨v1, by rw [hst.2]; exact hR1.2, v3, hlow j ω hh hk hrg⟩
  have hx : eucl (labFrame I.G P (PlaqueAtlasT.earlyPt P j ω).1 *ᵥ srcCone I.G P j ω) ≤ Rb := by
    rw [hst.1]; exact hR1.1
  have hκ0 : 0 ≤ κ₂ := zero_le_one.trans T.num.hκ
  have hs := T.num.hs
  have hρ' := T.num.hρ
  have hB0 : 0 ≤ C.cr / C.c := (div_pos C.hcr C.hc).le
  have hKz : Sat13Disc.qB dq = false → ∀ k ∈ I.G.V.K,
      ∃ e, k = labFrame I.G P (PlaqueAtlasT.earlyPt P j ω).1 *ᵥ e := fun hq k hk =>
    Sat13Disc.K_le_plane DL (hLH j ((Fm.PR i).hHL j hHi)) hh.2
      (hQK (Sat13Disc.qB_false.1 hq)) hk
  simp only [hgl] at h0 hw hb hψ
  have e1 : C.c = c := by rw [hC]; rfl
  have e2 : C.cr = cr := by rw [hC]; rfl
  have e3 : C.lblR = lbl := by rw [hC]; rfl
  have hG := hUsed.2
  rw [e3] at hG hSr
  have key := fun h1 h2 h3 => Sat15Disc.std_pairOK (K := K) (hd := hd) (q := Sat13Disc.qB dq)
    (LC := LC) (hlbl := hlbl) (hpix := hpix) (hc := hc₀) (hcr := hcr₀) (hδ := hδ₀)
    (Kr := Kc) (c₀ := c₁) (cw := cw) (a' := a') hPix hG hκ0 hs hgl
    hSr hx h1 h2 h3 (Bm := C.cr / C.c) hB0 hBm hKz hρ' h0 hw hb
  have hcl := close_of_code hC hψ
  have := key hcl.1 hcl.2.1 hcl.2.2
  rw [e1, e2] at this ⊢
  exact this

/-- **the row core at the retained sources** (tex 3480–3490; `StripStage.RowCore`), for a cube
frame with bounded coefficients, at the visits with `e^{-j}, e^{-m} ≤ e`, `e` small.  the field
`PatchTests.hrow` asked its consequence -/
theorem StageRestGB24F.rowCore
    (T : StageRestGB24F I GD hdeck P ν hνM hνC lab hL S hS E W K Irt lamI lamJ γ bud h Dl UseFr
      εb εI C₁ lamB Wst Kc hKc CI hd hlblS I7 Ln hod hWD hLnl DL cW Rb Pf hPm hPc Wlate jL Fm γL CN
          CE Ct 𝒢 Np Nt κ₂ ρ Gs)
    (hGsg : Gs.1 ⊆ I.G.good ∩ (Sat13Disc.StageReads I P lab UseFr (K.m - 1) ∩
      Sat15Disc.VisOK I P C.lblR lab 𝒢))
    {LC : GeomAtlas.LabelCode (unitAreaLocus A)} {lbl : ℕ × P.𝒜 → Measure (unitAreaLocus A)}
    {hlbl : Measurable lbl} {pix : ℕ × P.𝒜 → ℕ} {hpix : Measurable pix} {c cr δ : ℝ} {hc₀ : 0 < c}
    {hcr₀ : 0 < cr} {hδ₀ : 0 < δ}
    (hC : C = Sat15Disc.stdCode I.G P hd (Sat13Disc.qB dq) LC hlbl hpix hc₀ hcr₀ hδ₀)
    {pG : P.𝒜 → ℕ} (hPix : Sat15Disc.PixOK I.G P hd pG 𝒢 Rb ρ pix)
    (hUsed : Sat15Disc.IsUsed I P C.lblR 𝒢)
    (hlow : ∀ j ω, PlaqueAtlasT.earlyPt P j ω ∈ PlaqueAtlasT.hitReg P j →
      PlaqueAtlasT.earlyPt P j ω ∈ Kc → PlaqueAtlasT.earlyPt P j ω ∈ CI.Rg →
        Sat15Disc.LowBd I.G.V (labFrame I.G P (PlaqueAtlasT.earlyPt P j ω).1) κ₂)
    (hRb : ∀ (j : ℕ) (ω : unitAreaLocus A), PlaqueAtlasT.earlyPt P j ω ∈ PlaqueAtlasT.hitReg P j →
      PlaqueAtlasT.earlyPt P j ω ∈ Kc → eucl (rows I.G j ω).1 ≤ Rb ∧ eucl (rows I.G j ω).2 ≤ Rb)
    (hLH : ∀ j, Ln.H j ⊆ DL.H j) (hRF : ¬ UseFr → rF + 1 + 2 = I.G.V.N)
    {jl : ℕ} (J : ℕ) (i : Fin (stageMsg ν hνM hνC lab S CI Fm.L).Kp)
    (c₁ : (stageMsg ν hνM hνC lab S CI Fm.L).𝒜p → Fin (p + 1) → ℝ)
    (cw : (stageMsg ν hνM hνC lab S CI Fm.L).𝒜p → Fin (Fm.dP + 1) → Fin (p + 1) → ℝ)
    (Cb Mc Mf L : ℝ) (hCb : 0 < Cb) (hMf0 : 0 ≤ Mf)
    (ht : (Sat13Disc.relPar T.Tp (Sat13Disc.qB dq)).top = true)
    (hBr : Sat16Disc.cBst I.G Rb ρ (Cb * Mf) ≤ (Sat13Disc.relPar T.Tp (Sat13Disc.qB dq)).Brow) :
    ∃ CR d₀ Cw : ℝ, 0 < d₀ ∧ ∀ᶠ e in 𝓝[>] (0 : ℝ),
      ∀ (N j : ℕ) (q : unitAreaLocus A × (ℕ × P.𝒜)),
      q.1 ∈ patchHs ((stageMsg ν hνM hνC lab S CI Fm.L).ιp i)
        ((stageMsg ν hνM hνC lab S CI Fm.L).Hcp i) j →
      q.1 ∈ (stageCR P ν hνM hνC lab S CI.toV2).Hs j →
      q.1 ∈ {ω | 0 < (stageCR P ν hνM hνC lab S CI.toV2).uOf
        (Kc ∩ StageLossV4.ChartsR.Kg (stageCR P ν hνM hνC lab S CI.toV2)
          (Gb7 I.G P hd K.KJ lamB γ lamI εI C₁ h jl) jl) (T.Gr J ∩ Gs.1) N j ω} →
      q ∉ {q : unitAreaLocus A × (ℕ × P.𝒜) |
        C.ψS N j (patchV W Bst ((stageMsg ν hνM hνC lab S CI Fm.L).ιp i)
          ((stageMsg ν hνM hνC lab S CI Fm.L).Hcp i) N j q.1).1 q.2 ≠
        C.ψS N j (patchV W Bst ((stageMsg ν hνM hνC lab S CI Fm.L).ιp i)
          ((stageMsg ν hνM hνC lab S CI Fm.L).Hcp i) N j q.1).1
            ((Fm.PBI i).gl (patchV W Bst ((stageMsg ν hνM hνC lab S CI Fm.L).ιp i)
              ((stageMsg ν hνM hνC lab S CI Fm.L).Hcp i) N j q.1).2)} →
      Real.exp (-((patchV W Bst ((stageMsg ν hνM hνC lab S CI Fm.L).ιp i)
        ((stageMsg ν hνM hνC lab S CI Fm.L).Hcp i) N j q.1).1 : ℝ)) ≤ e →
      Real.exp (-(j : ℝ)) ≤ e →
      (∀ k, eucl (labFrame I.G P ((Fm.PBI i).gl (patchV W Bst
        ((stageMsg ν hνM hνC lab S CI Fm.L).ιp i) ((stageMsg ν hνM hνC lab S CI Fm.L).Hcp i)
          N j q.1).2) *ᵥ cw (patchV W Bst ((stageMsg ν hνM hνC lab S CI Fm.L).ιp i)
            ((stageMsg ν hνM hνC lab S CI Fm.L).Hcp i) N j q.1).2 k) ≤ Mc) →
      (‖c₁ (patchV W Bst ((stageMsg ν hνM hνC lab S CI Fm.L).ιp i)
          ((stageMsg ν hνM hνC lab S CI Fm.L).Hcp i) N j q.1).2‖ ≤ Mf ∧
        ∀ k, ‖cw (patchV W Bst ((stageMsg ν hνM hνC lab S CI Fm.L).ιp i)
          ((stageMsg ν hνM hνC lab S CI Fm.L).Hcp i) N j q.1).2 k‖ ≤ Mf) →
      (∀ e, eucl (labFrame I.G P ((Fm.PBI i).gl (patchV W Bst
        ((stageMsg ν hνM hνC lab S CI Fm.L).ιp i) ((stageMsg ν hνM hνC lab S CI Fm.L).Hcp i)
          N j q.1).2) *ᵥ e) ≤ 1 → ∃ (a₀ : ℝ) (al : Fin (Fm.dP + 1) → ℝ),
            e = a₀ • c₁ (patchV W Bst ((stageMsg ν hνM hνC lab S CI Fm.L).ιp i)
              ((stageMsg ν hνM hνC lab S CI Fm.L).Hcp i) N j q.1).2 +
                ∑ k, al k • cw (patchV W Bst ((stageMsg ν hνM hνC lab S CI Fm.L).ιp i)
                  ((stageMsg ν hνM hνC lab S CI Fm.L).Hcp i) N j q.1).2 k ∧
                    |a₀| + ∑ k, |al k| ≤ Cb) →
      StripStage.RowCore (objD DL (stageMeas_ac ν hνM) (ae_stageMeas_of_ae ν hνC) CI.toV2)
        (Sat13Disc.relPar T.Tp (Sat13Disc.qB dq)).Brow
        (Sat13Disc.relPar T.Tp (Sat13Disc.qB dq)).τr L CR d₀ Cw (Fm.dP + 1)
        (c₁ (patchV W Bst ((stageMsg ν hνM hνC lab S CI Fm.L).ιp i)
          ((stageMsg ν hνM hνC lab S CI Fm.L).Hcp i) N j q.1).2)
        (cw (patchV W Bst ((stageMsg ν hνM hνC lab S CI Fm.L).ιp i)
          ((stageMsg ν hνM hνC lab S CI Fm.L).Hcp i) N j q.1).2)
        ((Fm.PBI i).gl (patchV W Bst ((stageMsg ν hνM hνC lab S CI Fm.L).ιp i)
          ((stageMsg ν hνM hνC lab S CI Fm.L).Hcp i) N j q.1).2) q.2 := by
  rw [Sat13Disc.relPar_top] at ht
  have hU := T.htop.1 ht
  have hN2 := hRF hU
  simp only [Sat13Disc.relPar_τr, Sat13Disc.relPar_Brow] at hBr ⊢
  rw [T.hτr hU]
  have hdV : (0 : ℝ) < I.G.V.dV := by
    have h1 := LinearEquiv.finrank_eq I.G.V.adapt
    simp only [Module.finrank_prod, Module.finrank_fin_fun] at h1
    exact_mod_cast (by omega : 0 < I.G.V.dV)
  set τr := Real.exp (-(6 * (h : ℝ))) with hτr
  have hτ0 : 0 < τr := Real.exp_pos _
  have hτ1 : τr ≤ 1 := Real.exp_le_one_iff.2 (by simp)
  have ht0 : 0 < τr / Real.sqrt I.G.V.dV := div_pos hτ0 (Real.sqrt_pos.2 hdV)
  have hR1 : (1 : ℝ) ≤ max 1 Rb := le_max_left _ _
  refine ⟨Real.sqrt I.G.V.dV * Cb, Sat16Disc.dR (max 1 Rb) (τr / Real.sqrt I.G.V.dV),
    Sat16Disc.CwR (Fm.dP + 1) (max 1 Rb) (Sat16Disc.Ryp I.G.V Rb ρ) ‖ΩL I.G‖ Mc L,
    Sat16Disc.dR_pos hR1 ht0, ?_⟩
  -- the meshes are small at the late visits
  have hsm := Sat16Disc.ev_mesh (Sat15Disc.Ldd K) c (Sat12Disc.κQ (Sat13Disc.qB dq)) cr
    (Sat16Disc.Ryp I.G.V Rb ρ) (Sat16Disc.delR_pos hR1 (norm_nonneg (ΩL I.G)) ht0)
  filter_upwards [hsm, self_mem_nhdsWithin] with e hsm he0
  rintro N j ⟨ω, a'⟩ hHi _hHs hu hNl hem hej hw hMf hb
  have he0' : 0 < e := he0
  have hh := Fm.hhit i j ω hHi
  have hk := (mem_K_of_uOf_pos (stageCR P ν hνM hνC lab S CI.toV2) (N := N) hu).1
  have hrg := (mem_Rt_of_uOf_pos (stageCR P ν hνM hνC lab S CI.toV2) (N := N) hu).2
  have hg := ChartsR.good_of_uOf_pos (stageCR P ν hνM hνC lab S CI.toV2) (N := N) hu
  obtain ⟨v1, v2, v3⟩ := (hGsg (gr_of_uOf_pos N hu).2).2.2 j hh
  have hst := stratum_rows I.G P hg.2.2.2 hh.2
  have hgl : (Fm.PBI i).gl (patchV W Bst ((stageMsg ν hνM hνC lab S CI Fm.L).ιp i)
      ((stageMsg ν hνM hνC lab S CI Fm.L).Hcp i) N j ω).2 = (PlaqueAtlasT.earlyPt P j ω).1 := by
    rw [Fm.hPgl i]; exact Fm.L.hgl i j ω hHi
  have hψ := not_not.1 hNl
  have hR1' := hRb j ω hh hk
  have hSr : Sat15Disc.SrcOK I.G P 𝒢 C.lblR I.relStab Rb κ₂ (PlaqueAtlasT.earlyPt P j ω).1 :=
    ⟨v1, by rw [hst.2]; exact hR1'.2, v3, hlow j ω hh hk hrg⟩
  have hx : eucl (labFrame I.G P (PlaqueAtlasT.earlyPt P j ω).1 *ᵥ srcCone I.G P j ω) ≤ Rb := by
    rw [hst.1]; exact hR1'.1
  have hrk := Sat13Disc.finrank_absPlane DL (hLH j ((Fm.PR i).hHL j hHi))
  simp only [hgl] at hw hb hψ ⊢
  have e3 : C.lblR = lbl := by rw [hC]; rfl
  have hG := hUsed.2
  rw [e3] at hG hSr
  obtain ⟨p1, p2, p3⟩ := close_of_code hC hψ
  refine Sat16Disc.std_rowCore (hCg := measurable_CgA DL) hPix hG hSr p1
    (mul_nonneg hc₀.le he0'.le) (mul_nonneg hcr₀.le he0'.le)
    (fun k => (p2 k).trans (mul_le_mul_of_nonneg_left hem hc₀.le))
    (fun k => (p3 k).trans (mul_le_mul_of_nonneg_left hej hcr₀.le)) rfl hx ?_ hτ0 hτ1 hsm
    hw hCb hb hMf0 hMf hBr
  have hrk2 : Module.finrank ℝ (LinearMap.ker (I.G.V.absP ∘ₗ
      (labFrame I.G P (PlaqueAtlasT.earlyPt P j ω).1).mulVecLin)) + I.G.V.N =
        p + 1 + (rF + 1) := hrk
  omega

/-- **`StageRestGB24` from `StageRestGB24F`**: `w = dw + 1`, `B = Cmp × ℝ^dV`, `qc = qcP Pf`,
`Ψ = PsiCL Dl lab`, and the field `in717` built at almost every label of the stage by
`Sat6L717.in717_of_stageIn3` from `in717S3`, the global inputs `I7, GD, hdeck, hP, hcf, Pf`, the
label facts `hprob, herg` (ergodic probability labels, Definition 2.4), `hgood`, `hgen` (Corollary
4.5 for the labels), the discrete case at the labels of the stage (`hdisc`: it gives the
injectivity of tex 2729–2732, `Sat6L717.hkerS_of_disc`), Lemma 7.3 at these labels (`h73S`), (5.4)
with one rate (`hY`), the ergodicity of `μ` and `hLL` (G: `μ` is Lebesgue on the flat leaves,
`Sat6L717.LeafLebesgue`); the coordinate facts `C77`, `hslS` for the centred coordinates are
transferred from `C77L`, `hslSL` by the recentering (7.8).  All other fields are copied. -/
noncomputable def StageRestGB24F.toGB24 [IsProbabilityMeasure μ]
    (T : StageRestGB24F I GD hdeck P ν hνM hνC lab hL S hS E W K Irt lamI lamJ γ bud h Dl UseFr
      εb εI C₁ lamB Wst Kc hKc CI hd hlblS I7 Ln hod hWD hLnl DL cW Rb Pf hPm hPc Wlate jL Fm γL CN
          CE Ct 𝒢 Np Nt κ₂ ρ Gs)
    -- the properties of the conull set of sources
    (hGsg : Gs.1 ⊆ I.G.good ∩ (Sat13Disc.StageReads I P lab UseFr (K.m - 1) ∩
      Sat15Disc.VisOK I P C.lblR lab 𝒢))
    (hGsH : ∀ j ω, ω ∈ Gs.1 → PlaqueAtlasT.earlyPt P j ω ∈ PlaqueAtlasT.hitReg P j → ω ∈ DL.H j)
    (hGse : ∀ᵐ ω ∂(stageMeas ν lab S), ω ∈ Gs.1)
    (hGF : ∀ (jl J : ℕ) (Bad : Set ((ℕ × P.𝒜) × (Fin p → ℝ))) (hBad : MeasurableSet Bad),
      Sat12Disc.GridFacts (skel24 I P ν hνM hνC lab hL S hS CI (Fm.L.sel W Bst) (Fm.L.measurable_sel
          Bst
        CI.hW) hlblS hd T.hE (CgA DL) (measurable_CgA DL)
          T.Tp (hKc.inter (ChartsR.measurableSet_Kg (stageCR P ν hνM hνC lab S CI.toV2)
            (mGb7 I.G P hd K.KJ lamB γ lamI εI C₁ h jl) jl)) ((T.hGrm J).inter Gs.2) hBad
              (stageMsg ν hνM hνC lab
              S CI Fm.L)) C Fm.L.Kp (fun c => c) cW)
    (hIn : ∀ (jl J : ℕ) (Bad : Set ((ℕ × P.𝒜) × (Fin p → ℝ))) (hBad : MeasurableSet Bad) (N : ℕ),
      Nonempty (Sat7DiscInc.IncLawJ (skel24 I P ν hνM hνC lab hL S hS CI (Fm.L.sel W Bst)
          (Fm.L.measurable_sel Bst
        CI.hW) hlblS hd T.hE (CgA DL) (measurable_CgA DL)
          T.Tp (hKc.inter (ChartsR.measurableSet_Kg (stageCR P ν hνM hνC lab S CI.toV2)
            (mGb7 I.G P hd K.KJ lamB γ lamI εI C₁ h jl) jl)) ((T.hGrm J).inter Gs.2) hBad
              (stageMsg ν hνM hνC lab
              S CI Fm.L)) N γ (PlaqueAtlasT.earlyPt P) (Fstr I.G P) εI C₁))
    -- the message code is the constructed one, for a patch index with finitely many
    -- values, the used labels are used, the lifts at the retained visits are bounded, the cells of
    -- the patches are those of the code
    {LC : GeomAtlas.LabelCode (unitAreaLocus A)} {lbl : ℕ × P.𝒜 → Measure (unitAreaLocus A)}
    {hlbl : Measurable lbl} {pix : ℕ × P.𝒜 → ℕ} {hpix : Measurable pix} {c cr δ : ℝ} {hc₀ : 0 < c}
    {hcr₀ : 0 < cr} {hδ₀ : 0 < δ}
    (hC : C = Sat15Disc.stdCode I.G P hd (Sat13Disc.qB dq) LC hlbl hpix hc₀ hcr₀ hδ₀)
    {pG : P.𝒜 → ℕ} (hPix : Sat15Disc.PixOK I.G P hd pG 𝒢 Rb ρ pix) (hNp : ∀ a, pix a < Np)
    (hUsed : Sat15Disc.IsUsed I P C.lblR 𝒢)
    (hlow : ∀ j ω, PlaqueAtlasT.earlyPt P j ω ∈ PlaqueAtlasT.hitReg P j →
      PlaqueAtlasT.earlyPt P j ω ∈ Kc → PlaqueAtlasT.earlyPt P j ω ∈ CI.Rg →
        Sat15Disc.LowBd I.G.V (labFrame I.G P (PlaqueAtlasT.earlyPt P j ω).1) κ₂)
    (hNt : 0 < Nt) (hcell : Sat15Disc.CellsOf Fm.L C Nt)
    (hRb0 : 0 ≤ Rb)
    (hRb : ∀ (j : ℕ) (ω : unitAreaLocus A), PlaqueAtlasT.earlyPt P j ω ∈ PlaqueAtlasT.hitReg P j →
      PlaqueAtlasT.earlyPt P j ω ∈ Kc → eucl (rows I.G j ω).1 ≤ Rb ∧ eucl (rows I.G j ω).2 ≤ Rb)
    (hbg : ∀ ω, Cover.FlatBundle.piB FI rF (Fg ω).1 = ω)
    (hbk : ∀ ω, Cover.FlatBundle.piB FI (rF + 1) (Fk ω).1 = ω)
    (hGR : Sat10Len.GoodRowsAt I FI Fg Fk (stageMeas ν lab S)) (hLH : ∀ j, Ln.H j ⊆ DL.H j)
    (hWs : ∀ J j, 1 ≤ j → j ≤ J → ∀ ω ∈ DL.H j, ω ∈ DL.H J → W j ω - W J ω = (j : ℝ) - (J : ℝ) +
      Real.log |DL.ln (PlaqueAtlasT.earlyPt P j ω).1 ⬝ᵥ
        Sat8Depth.flatTr I.G J j ω *ᵥ DL.ln (PlaqueAtlasT.earlyPt P J ω).1|)
    (hWt : ∀ j, 1 ≤ j → ∀ ω ∈ Ln.H j, W j ω = (j : ℝ) - DL.tF ω + Ln.flatLog j ω)
    (hLT : ∀ J j, Ln.Tm J j = Sat8Depth.flatTr I.G J j)
    (hLr : ∀ j, ∀ ω ∈ Ln.H j, Module.finrank ℝ (Ln.Gp (Ln.lbl j ω)) = rF)
    (hIB : Sat12Disc.InitBd P Kc DL.H CI.Rg W) (hγL : 0 ≤ γL)
    (hGY : ∀ j ω, CI.j₀ ≤ j → ω ∈ Ln.H j → PlaqueAtlasT.earlyPt P j ω ∈ PlaqueAtlasT.hitReg P j →
      PlaqueAtlasT.earlyPt P j ω ∈ CI.Rg → ∀ u ∈ Ln.Gp (Ln.lbl j ω),
        Real.exp (DL.tF ω - DL.Ct - hod j ω) * Sat8Depth.nHod I.G j ω u ≤
          γL * Sat8Depth.nHod I.G 0 ω (Ln.Tm j 0 ω *ᵥ u))
    (hNB : ∀ i j ω, ω ∈ patchHs (Fm.L.ιp i) (Fm.L.Hcp i) j → |Ln.flatLog j ω - hod j ω| ≤ CN ∧
      (∀ u : Fin I.G.V.N → ℝ,
        ‖(WithLp.toLp 2 u : Sat11Depth.EN I.G.V.N)‖ ≤ CN * Sat8Depth.nHod I.G j ω u) ∧
      ‖Sat11Depth.qE Ln j ω‖ ≤ CN * CI.qn j ω)
    (hEB : Sat11Depth.EndBd Ln DL.tF (fun j ω => I.G.V.absP (rows I.G j ω).2) (Sat8Depth.nHod I.G)
      Ct CE)
    (hTB : ∀ i j ω, ω ∈ patchHs (Fm.L.ιp i) (Fm.L.Hcp i) j → ω ∈ Ct → ∀ u,
      eucl (Ln.Tm j 0 ω *ᵥ u) ≤ CE * Real.exp j * eucl u)
    (hRt : ∀ j ω, PlaqueAtlasT.earlyPt P j ω ∈ PlaqueAtlasT.hitReg P j →
      PlaqueAtlasT.earlyPt P j ω ∈ CI.Rg → ω ∈ Ct)
    (hQK : dq = 0 → p + 1 + (rF + 1) = I.G.V.N + I.G.V.r)
    -- at `k = 2n` the plane `F` is `B` (tex 2465: `k = 2n - ℓ`), so `dim P = 2`
    (hRF : ¬ UseFr → rF + 1 + 2 = I.G.V.N)
    (hm : UseFr → K.m = p + 1)
    (hSd : ¬ UseFr → ∃ η, Module.finrank ℝ (I.relStab η) = K.m - 1) (hm1 : ¬ UseFr → 1 ≤ K.m)
        (hlamJ : ¬ UseFr → lamJ = 1) (hrate : Irt ≤ ((p + 1 : ℕ) : ℝ) + lamI)
    (hprob : ∀ᵐ z ∂ν, lab z ∈ S → IsProbabilityMeasure (lab z))
    (herg : ∀ᵐ z ∂ν, lab z ∈ S → ErgodicSMul horocycleSubgroup (unitAreaLocus A) (lab z))
    (hgood : ∀ᵐ z ∂ν, lab z ∈ S → ∀ᵐ x ∂(lab z), x ∈ I.G.good)
    (hgen : ∀ᵐ z ∂ν, lab z ∈ S → ∀ f : unitAreaLocus A →ᵇ ℝ, Filter.Tendsto (fun T : ℝ =>
      (∫ t in (0 : ℝ)..T, ∫ x, f (SL2.aSL (-t) • x) ∂(lab z)) / T) Filter.atTop
      (nhds (∫ x, f x ∂μ)))
    (RF : Sat13Disc.RayFacts I7 GD ν lab S Dl Pf hPm)
    (hWlate : ∀ j ω, jL ≤ j → PlaqueAtlasT.earlyPt P j ω ∈ PlaqueAtlasT.hitReg P j →
      PlaqueAtlasT.earlyPt P j ω ∈ Kc → PlaqueAtlasT.earlyPt P j ω ∈ CI.Rg → Wlate ≤ W j ω)
    (hWr : Sat13Disc.qB dq = true → ∀ j ω, jL ≤ j →
      PlaqueAtlasT.earlyPt P j ω ∈ PlaqueAtlasT.hitReg P j → PlaqueAtlasT.earlyPt P j ω ∈ Kc →
        PlaqueAtlasT.earlyPt P j ω ∈ CI.Rg →
          Real.exp (h + 2) * (C.c * Real.exp (-W j ω)) ≤ C.cr * Real.exp (-(j : ℝ)))
    (hc : ∀ᵐ z ∂ν, lab z ∈ S → ∀ᵐ q ∂(I.G.lift (lab z)), I.G.comp q ∈ I.G.completeC)
    (hdisc : ∀ᵐ z ∂ν, lab z ∈ S → I.CaseAt (I.DiscC ((Dl (lab z)).zetaU (lab z))) (lab z))
    (hR : ∀ z ∈ I.G.V.K, Nonempty (I.G.RelTransDomain z))
    (h73S : ∀ᵐ z ∂ν, lab z ∈ S → ∀ s : ℝ, s ≠ 0 → ∀ w ∈ I.G.V.K, ∀ R : I.G.RelTransDomain w,
      (lab z).map (fun x => SL2.aSL s • R.map x) ≠ lab z)
    {κr : ℝ} (hκ : 0 < κr) (hY : ∀ᵐ z ∂ν, Thm18.Sat6L717.YperpUnif I (lab z) κr)
    (hμerg : ErgodicSMul SL(2, ℝ) (unitAreaLocus A) μ) (hcf : CocycleFloor I.G) (hLL :
        Thm18.Sat6L717.LeafLebesgue I) :
    StageRestGB24 I P ν hνM hνC lab hL S hS E W K Irt lamI lamJ γ bud h Dl UseFr εb εI C₁ lamB
      Wst Kc hKc :=
  have hfinS : ∀ᵐ z ∂ν, lab z ∈ S → IsFiniteMeasure (lab z) := hprob.mono fun z h hz => by
    have := h hz
    infer_instance
  have eB : MeasurableEq (I.G.Cmp × (Fin I.G.V.dV → ℝ)) := measurableEq_idx GD
  have cgB : MeasurableSpace.CountablyGenerated (I.G.Cmp × (Fin I.G.V.dV → ℝ)) :=
    countablyGenerated_idx GD
  have : LocallyCompactSpace I.G.Mt := I.G.locallyCompactSpace_Mt
  have pol : PolishSpace I.G.Mt := Labels.polishSpace_of_locallyCompact _
  have hP : ProperModDeck I.G := FI.proper
  have hTp : 0 ≤ T.Tp.c ∧ 0 ≤ T.Tp.cr :=
    ⟨T.hTpc ▸ C.hc.le, T.hTpcr ▸ mul_nonneg (Sat12Disc.κQ_nonneg _) C.hcr.le⟩
  { T with
    Gr := fun J => T.Gr J ∩ Gs.1
    hGrm := fun J => (T.hGrm J).inter Gs.2
    hGr := fun _ _ h => inter_subset_inter_left _ (T.hGr h)
    hGr_ae' := by
      filter_upwards [T.hGr_ae', hGse] with ω h1 h2
      obtain ⟨J, hJ⟩ := mem_iUnion.1 h1
      exact mem_iUnion.2 ⟨J, hJ, h2⟩
    hTp := hTp
    htop := fun h0 => T.htop.2 h0
    hτr := fun h0 => (T.hτr h0).le
    hd := hd
    hlblS := hlblS
    eB := eB
    cgB := cgB
    I7 := I7
    hm := hm
    hfinS := hfinS
    hLκ := ((measurable_lift I7).comp hL.meas).aemeasurable
    gq := 1
    Cg := CgA DL
    hCg := measurable_CgA DL
    Bst := Bst
    C := C
    CI := CI
    sel := Fm.L.sel W Bst
    hsel := Fm.L.measurable_sel Bst CI.hW
    M := stageMsg ν hνM hνC lab S CI Fm.L
    dP := Fm.dP
    pkP := fun jl hjl J Bad₀ hB hBj r hr hl => by
      obtain ⟨Bad, h1, h2, h3, h4⟩ := T.pkP jl hjl J Bad₀ hB hBj r hr
        {q | LocSymBall
        (ThetaM I.G (GeomCoords.bump (dw + 1)) (PsiCL Dl lab) (qcP Pf)
          (lcJ I I7 (measurable_qcP hPm)) lab q) r} (fun q h => h)
        (Sat10Geom.ae_centerOK hPm hL GD I7 RF.in717S3 (Top38.coord77_toPsiCL RF.C77L) hfinS RF.hWc
          hc) hl
      refine ⟨Bad, h1, h2, h3, fun i => ((h4 i _ (fun N j => (Fm.hfib i).null N j
          (fun m a => C.ψS N j m a) (fun m => C.measurable_ψS N j m)
          (fun m₁ m₂ a a' => by rw [Fm.hPgl i]; exact Fm.href i N j m₁ m₂ a a') _ ?_
          (stageRow hνM hνC CI Fm.L hWD hLnl i (Fm.PR i)).measurable_patchV)).toW hbg hbk hGR
        (fun N j ω hω => by rw [Fm.hPgl i]; exact Fm.L.hgl i j ω hω)
        (fun j => ((Fm.PR i).hHL j).trans (hLH j)) (fun N j ω hω => mem_of_uOf_pos N hω)
        ?_ ?_).toE⟩
      · exact fun N j => ((stageRow hνM hνC CI Fm.L hWD hLnl i (Fm.PR i)).hι j
          ((stageRow hνM hνC CI Fm.L hWD hLnl i (Fm.PR i)).hHc j)).inter
            (measurableSet_lt measurable_const ((stageCR P ν hνM hνC lab S CI.toV2).measurable_uOf
              (hKc.inter (ChartsR.measurableSet_Kg (stageCR P ν hνM hνC lab S CI.toV2)
                (mGb7 I.G P hd K.KJ lamB γ lamI εI C₁ h jl) jl)) ((T.hGrm J).inter Gs.2) N j))
      · exact T.pairOK hGsg hC hPix hUsed hlow hRb hLH hQK hWr hjl J i
      · exact T.rowCore hGsg hC hPix hUsed hlow hRb hLH hRF J i
    Tt := Sat13Disc.relPar T.Tp (Sat13Disc.qB dq)
    hTt := fun i j ω hω hHs a => by
      rcases hq : Sat13Disc.qB dq with _ | _
      · refine Sat13Disc.okd_relPar_iff (T.hτ ▸ (Real.exp_pos _).le)
          (T.hτ ▸ Real.exp_le_one_iff.2 (by simp)) (by rw [T.hTpcr, hq]; simp [Sat12Disc.κQ])
          (fun k hk => Sat13Disc.K_le_plane DL (hLH j ((Fm.PR i).hHL j hω)) hHs.2
            (hQK (Sat13Disc.qB_false.1 hq)) hk) a
      · exact Iff.rfl
    FRp := fun i => stageRow hνM hνC CI Fm.L hWD hLnl i (Fm.PR i)
    huniP := T.huniP
    εunc := 0
    hbud := by
      rw [add_zero]
      exact T.hbud
    hunc := Eventually.of_forall fun N => by
      refine (Finset.sum_eq_zero fun j _ => ?_).le.trans bot_le
      rw [measure_eq_zero_iff_ae_notMem]
      filter_upwards [Fm.hcovP j] with ω h hω
      exact hω.2 (h hω.1.1 hω.1.2)
    PBI := fun i =>
      have hθH : ∀ j, ∀ y ∈ Fm.L.Hcp i j, (Fm.PR i).θ j y ∈ patchHs (Fm.L.ιp i) (Fm.L.Hcp i) j :=
        fun j y hy => by
          show (Fm.L.ιp i) j ((Fm.PR i).θ j y) ∈ Fm.L.Hcp i j
          rw [(Fm.PR i).hιθ j y hy]; exact hy
      have hCt : ∀ j, ∀ y ∈ Fm.L.Hcp i j, (Fm.PR i).θ j y ∈
          (stageCR P ν hνM hνC lab S CI.toV2).ι j ⁻¹' (stageCR P ν hνM hνC lab S CI.toV2).Rt →
          (Fm.PR i).θ j y ∈ Ct := fun j y hy hR =>
        hRt j _ (Fm.hhit i j _ (hθH j y hy)) (((stageCR P ν hνM hνC lab S CI.toV2).mem_Rt_iff
          ((stageCR P ν hνM hνC lab S CI.toV2).htmι j _)).1 hR).2
      have hsl : ∀ j, ∀ y ∈ Fm.L.Hcp i j, Ln.lbl j ((Fm.PR i).θ j y) = (Fm.PBI i).gl y.1 :=
        fun j y hy => by
          have h3 := Fm.L.hgl i j _ (hθH j y hy)
          have h1 : (Fm.L.ιp i) j ((Fm.PR i).θ j y) = y := (Fm.PR i).hιθ j y hy
          rw [h1] at h3
          exact (hLnl j _ ((Fm.PR i).hHL j (hθH j y hy))).trans (h3.symm.trans
            (congrFun (Fm.hPgl i).symm y.1))
      ((T.PD i).toFull hEB
        (fun N j y h => ⟨(Fm.PR i).hHL j (hθH j y (Fm.hNx i N j y h)),
          Fm.hH0 i j _ (hθH j y (Fm.hNx i N j y h)), hsl j y (Fm.hNx i N j y h)⟩)
        (fun j y hy hR => ⟨Fm.hH0 i j _ (hθH j y hy), hCt j y hy hR⟩)
        (fun j y hy hR u => hTB i j _ (hθH j y hy) (hCt j y hy hR) u)).toIn hWD.hW0
      (fun j y hy => (Fm.PR i).hHL j (by
        show (Fm.L.ιp i) j ((Fm.PR i).θ j y) ∈ Fm.L.Hcp i j
        rw [(Fm.PR i).hιθ j y hy]; exact hy))
      (fun j y hy hR => by
        have h2 : (Fm.PR i).θ j y ∈ patchHs (Fm.L.ιp i) (Fm.L.Hcp i) j := by
          show (Fm.L.ιp i) j ((Fm.PR i).θ j y) ∈ Fm.L.Hcp i j
          rw [(Fm.PR i).hιθ j y hy]; exact hy
        have h4 := (((stageCR P ν hνM hνC lab S CI.toV2).mem_Rt_iff
          ((stageCR P ν hνM hνC lab S CI.toV2).htmι j _)).1 hR).1
        have e : (stageCR P ν hνM hνC lab S CI.toV2).θ j
            ((stageCR P ν hνM hνC lab S CI.toV2).ι j ((Fm.PR i).θ j y)) = (Fm.PR i).θ j y :=
          PlaqueAtlasT.toZero_earlyPt P j _ (Fm.hhit i j _ h2)
        have h5 : CI.qn j ((Fm.PR i).θ j y) ≤ (stageCR P ν hνM hνC lab S CI.toV2).Cq :=
          (congrArg ((stageCR P ν hνM hνC lab S CI.toV2).qn j) e).symm.trans_le h4
        exact (hNB i j _ h2).2.2.trans (mul_le_mul_of_nonneg_left h5 CN.2))
      (fun j y hy => (hNB i j _ (by
        show (Fm.L.ιp i) j ((Fm.PR i).θ j y) ∈ Fm.L.Hcp i j
        rw [(Fm.PR i).hιθ j y hy]; exact hy)).2.1)
      hLr (fun j ω _ _ => by rw [hLT]; exact Sat8Depth.flatTr_isUnit I.G j 0 ω) hWt
      (fun j ω h => by
        rw [hLT]; exact Sat8Depth.rows_abs_transport I.G j (DL.hHg j (hLH j h)))
      (mul_nonneg (Real.exp_pos _).le hγL)
      (fun j hj hj₀ y hy hR u hu => by
        have h2 : (Fm.PR i).θ j y ∈ patchHs (Fm.L.ιp i) (Fm.L.Hcp i) j := by
          show (Fm.L.ιp i) j ((Fm.PR i).θ j y) ∈ Fm.L.Hcp i j
          rw [(Fm.PR i).hιθ j y hy]; exact hy
        have h3 := (Fm.PR i).hHL j h2
        have h4 := ((stageCR P ν hνM hνC lab S CI.toV2).mem_Rt_iff
          ((stageCR P ν hνM hνC lab S CI.toV2).htmι j _)).1 hR
        have h5 := hGY j _ hj₀ h3 (Fm.hhit i j _ h2) h4.2 u hu
        have h6 := (abs_le.1 (hNB i j _ h2).1).1
        have h7 : Real.exp ((j : ℝ) - W j ((Fm.PR i).θ j y)) ≤ Real.exp (DL.Ct + CN) *
            Real.exp (DL.tF ((Fm.PR i).θ j y) - DL.Ct - hod j ((Fm.PR i).θ j y)) := by
          rw [← Real.exp_add, hWt j hj _ h3]
          refine Real.exp_le_exp.2 ?_
          linarith
        calc _ ≤ _ := mul_le_mul_of_nonneg_right h7 (Sat8Depth.nHod_nonneg _ _ _ _)
          _ ≤ _ := by
            rw [mul_assoc, mul_assoc]
            exact mul_le_mul_of_nonneg_left h5 (Real.exp_pos _).le)
      C.hc.le
      (fun j y hy => by
        have h1 : (Fm.L.ιp i) j ((Fm.PR i).θ j y) = y := (Fm.PR i).hιθ j y hy
        have h2 : (Fm.PR i).θ j y ∈ patchHs (Fm.L.ιp i) (Fm.L.Hcp i) j := by
          show (Fm.L.ιp i) j ((Fm.PR i).θ j y) ∈ Fm.L.Hcp i j
          rw [h1]; exact hy
        have h3 := Fm.L.hgl i j _ h2
        rw [h1] at h3
        exact (hLnl j _ ((Fm.PR i).hHL j h2)).trans (h3.symm.trans
          (congrFun (Fm.hPgl i).symm y.1)))
      (fun N j m a a' h k => by
        have h1 := Fm.href i N j m m a a' (by simp) h
        rw [← Fm.hPgl i] at h1
        exact Sat12Disc.abs_sub_le_of_cellZ (mul_pos C.hc (Real.exp_pos _))
          (congrArg (fun q => q.2.2.1) h1) k)
    hgridG := fun jl hjl J Bad hBad => by
      have hF := hGF jl J Bad hBad
      -- the grid inputs are theorems for the constructed message code
      have hRS : ∀ N j ω, ω ∈ (skel24 I P ν hνM hνC lab hL S hS CI (Fm.L.sel W Bst)
          (Fm.L.measurable_sel Bst
          CI.hW) hlblS hd T.hE (CgA DL) (measurable_CgA DL) T.Tp
            (hKc.inter (ChartsR.measurableSet_Kg (stageCR P ν hνM hνC lab S CI.toV2)
              (mGb7 I.G P hd K.KJ lamB γ lamI εI C₁ h jl) jl)) ((T.hGrm J).inter Gs.2) hBad
                (stageMsg ν hνM hνC lab S CI Fm.L)).Ret N j →
          Sat15Disc.SrcOK I.G P 𝒢 C.lblR I.relStab Rb κ₂ (PlaqueAtlasT.earlyPt P j ω).1 ∧
            C.lblR (PlaqueAtlasT.earlyPt P j ω).1 = lab ω := fun N j ω hω => by
        obtain ⟨v1, v2, v3⟩ := (hGsg (gr_of_uOf_pos N hω.2).2).2.2 j hω.1
        have hg := ChartsR.good_of_uOf_pos (stageCR P ν hνM hνC lab S CI.toV2) (N := N) hω.2
        refine ⟨⟨v1, ?_, v3, hlow j ω hω.1
          (mem_K_of_uOf_pos (stageCR P ν hνM hνC lab S CI.toV2) (N := N) hω.2).1
          (mem_Rt_of_uOf_pos (stageCR P ν hνM hνC lab S CI.toV2) (N := N) hω.2).2⟩, v2⟩
        rw [(stratum_rows I.G P hg.2.2.2 hω.1.2).2]
        exact (hRb j ω hω.1
          (mem_K_of_uOf_pos (stageCR P ν hνM hνC lab S CI.toV2) (N := N) hω.2).1).2
      have hScS : ∀ N j ω, ω ∈ (skel24 I P ν hνM hνC lab hL S hS CI (Fm.L.sel W Bst)
          (Fm.L.measurable_sel Bst
          CI.hW) hlblS hd T.hE (CgA DL) (measurable_CgA DL) T.Tp
            (hKc.inter (ChartsR.measurableSet_Kg (stageCR P ν hνM hνC lab S CI.toV2)
              (mGb7 I.G P hd K.KJ lamB γ lamI εI C₁ h jl) jl)) ((T.hGrm J).inter Gs.2) hBad
                (stageMsg ν hνM hνC lab S CI Fm.L)).Ret N j →
          ∀ a ∈ sameCell C lab N j ω
            (msgS (stageCR P ν hνM hνC lab S CI.toV2) (cellX C (Fm.L.sel W Bst)) N j ω),
            C.pidx a = C.pidx (PlaqueAtlasT.earlyPt P j ω).1 ∧
              C.lblR a = C.lblR (PlaqueAtlasT.earlyPt P j ω).1 := fun N j ω hω a ha => by
        have h1 : C.ψS N j _ a = binOfX C lab N j ω _ := ha
        have h2 : C.pidx a = C.pidx (PlaqueAtlasT.earlyPt P j ω).1 :=
          congrArg (fun q => q.2.1) h1
        have h3 : C.LC.code (C.lblR a) = C.LC.code (lab ω) := congrArg Prod.fst h1
        obtain ⟨h4, h5⟩ := hRS N j ω hω
        have h6 : a ∈ 𝒢 := (hPix.hcl _ a (by subst hC; exact h2.symm) h4.mem h4.row).1
        have h7 := (hUsed.2 a h6).2.2.1
        have h8 := (hUsed.2 _ h4.mem).2.2.1
        rw [← h5] at h3
        exact ⟨h2, by rw [← C.LC.dec_code _ h7, ← C.LC.dec_code _ h8, h3]⟩
      have hAll := Sat15Disc.std_all hC T.num hPix hNp hNt hUsed.2 hRb0
        (skel24 I P ν hνM hνC lab hL S hS CI (Fm.L.sel W Bst)
          (Fm.L.measurable_sel Bst
          CI.hW) hlblS hd T.hE (CgA DL) (measurable_CgA DL) T.Tp
            (hKc.inter (ChartsR.measurableSet_Kg (stageCR P ν hνM hνC lab S CI.toV2)
              (mGb7 I.G P hd K.KJ lamB γ lamI εI C₁ h jl) jl)) ((T.hGrm J).inter Gs.2) hBad
                (stageMsg ν hνM hνC lab S CI Fm.L))
        (fun c => c)
        (fun N j ω hω => ⟨(PlaqueAtlasT.earlyPt P j ω).1,
          Sat15Disc.msgForm_sel hcell W Bst (stageCR P ν hνM hνC lab S CI.toV2).Hs N j hω.1⟩)
        (Ret := fun N j => (skel24 I P ν hνM hνC lab hL S hS CI (Fm.L.sel W Bst)
          (Fm.L.measurable_sel Bst
          CI.hW) hlblS hd T.hE (CgA DL) (measurable_CgA DL) T.Tp
            (hKc.inter (ChartsR.measurableSet_Kg (stageCR P ν hνM hνC lab S CI.toV2)
              (mGb7 I.G P hd K.KJ lamB γ lamI εI C₁ h jl) jl)) ((T.hGrm J).inter Gs.2) hBad
                (stageMsg ν hνM hνC lab S CI Fm.L)).Ret N j)
        (Sc := fun N j ω => (skel24 I P ν hνM hνC lab hL S hS CI (Fm.L.sel W Bst)
          (Fm.L.measurable_sel Bst
          CI.hW) hlblS hd T.hE (CgA DL) (measurable_CgA DL) T.Tp
            (hKc.inter (ChartsR.measurableSet_Kg (stageCR P ν hνM hνC lab S CI.toV2)
              (mGb7 I.G P hd K.KJ lamB γ lamI εI C₁ h jl) jl)) ((T.hGrm J).inter Gs.2) hBad
                (stageMsg ν hνM hνC lab S CI Fm.L)).Suc N j ω ∩
          sameCell C lab N j ω
            (msgS (stageCR P ν hνM hνC lab S CI.toV2) (cellX C (Fm.L.sel W Bst)) N j ω))
        (M := fun N j ω => (skel24 I P ν hνM hνC lab hL S hS CI (Fm.L.sel W Bst)
          (Fm.L.measurable_sel Bst
          CI.hW) hlblS hd T.hE (CgA DL) (measurable_CgA DL) T.Tp
            (hKc.inter (ChartsR.measurableSet_Kg (stageCR P ν hνM hνC lab S CI.toV2)
              (mGb7 I.G P hd K.KJ lamB γ lamI εI C₁ h jl) jl)) ((T.hGrm J).inter Gs.2) hBad
                (stageMsg ν hνM hνC lab S CI Fm.L)).msg N j ω)
        (fun N j ω hω => Sat15Disc.msgForm_sel hcell W Bst
          (stageCR P ν hνM hνC lab S CI.toV2).Hs N j hω.1)
        (fun N j ω hω => (hRS N j ω hω).1) (fun N j ω hω a ha => hScS N j ω hω a ha.2)
        (Sat13Disc.kAbs I rF) T.hTpc T.hTpcr hjl
        (Good := retGood (skel24 I P ν hνM hνC lab hL S hS CI (Fm.L.sel W Bst)
          (Fm.L.measurable_sel Bst
          CI.hW) hlblS hd T.hE (CgA DL) (measurable_CgA DL) T.Tp
            (hKc.inter (ChartsR.measurableSet_Kg (stageCR P ν hνM hνC lab S CI.toV2)
              (mGb7 I.G P hd K.KJ lamB γ lamI εI C₁ h jl) jl)) ((T.hGrm J).inter Gs.2) hBad
                (stageMsg ν hνM hνC lab S CI Fm.L)) h
            (fun _ j ω => ω ∈ (stageCR P ν hνM hνC lab S CI.toV2).Hs j ∧
              ω ∈ Gb7 I.G P hd K.KJ lamB γ lamI εI C₁ h jl j ∧ jl ≤ j))
        (GoodR := fun (ζ : unitAreaLocus A) N j ω => ω ∈
          (skel24 I P ν hνM hνC lab hL S hS CI (Fm.L.sel W Bst)
          (Fm.L.measurable_sel Bst
          CI.hW) hlblS hd T.hE (CgA DL) (measurable_CgA DL) T.Tp
            (hKc.inter (ChartsR.measurableSet_Kg (stageCR P ν hνM hνC lab S CI.toV2)
              (mGb7 I.G P hd K.KJ lamB γ lamI εI C₁ h jl) jl)) ((T.hGrm J).inter Gs.2) hBad
                (stageMsg ν hνM hνC lab S CI Fm.L)).Lab ζ ∧
            retGood (skel24 I P ν hνM hνC lab hL S hS CI (Fm.L.sel W Bst)
          (Fm.L.measurable_sel Bst
          CI.hW) hlblS hd T.hE (CgA DL) (measurable_CgA DL) T.Tp
            (hKc.inter (ChartsR.measurableSet_Kg (stageCR P ν hνM hνC lab S CI.toV2)
              (mGb7 I.G P hd K.KJ lamB γ lamI εI C₁ h jl) jl)) ((T.hGrm J).inter Gs.2) hBad
                (stageMsg ν hνM hνC lab S CI Fm.L)) h
            (fun _ j ω => ω ∈ (stageCR P ν hνM hνC lab S CI.toV2).Hs j ∧
              ω ∈ Gb7 I.G P hd K.KJ lamB γ lamI εI C₁ h jl j ∧ jl ≤ j) N j ω)
        (fun ζ N j ω hG => hG.2.2.1)
      obtain ⟨Gl, Rn, h0, ⟨Ab, Li, Pc, Ns, hPl, hgn⟩, htr₀, hRow, hn1, hn4⟩ := hAll
      have htr : ∀ N j ω, ω ∈ (skel24 I P ν hνM hνC lab hL S hS CI (Fm.L.sel W Bst)
          (Fm.L.measurable_sel Bst
          CI.hW) hlblS hd T.hE (CgA DL) (measurable_CgA DL) T.Tp
            (hKc.inter (ChartsR.measurableSet_Kg (stageCR P ν hνM hνC lab S CI.toV2)
              (mGb7 I.G P hd K.KJ lamB γ lamI εI C₁ h jl) jl)) ((T.hGrm J).inter Gs.2) hBad
                (stageMsg ν hνM hνC lab S CI Fm.L)).Ret N j →
          ω ∈ (skel24 I P ν hνM hνC lab hL S hS CI (Fm.L.sel W Bst)
          (Fm.L.measurable_sel Bst
          CI.hW) hlblS hd T.hE (CgA DL) (measurable_CgA DL) T.Tp
            (hKc.inter (ChartsR.measurableSet_Kg (stageCR P ν hνM hνC lab S CI.toV2)
              (mGb7 I.G P hd K.KJ lamB γ lamI εI C₁ h jl) jl)) ((T.hGrm J).inter Gs.2) hBad
                (stageMsg ν hνM hνC lab S CI Fm.L)).Ret N (j + h) →
          ∀ a ∈ Prod.mk ω ⁻¹' sucDN I P ν hνM hνC lab S CI.toV2 (CgA DL) (measurable_CgA DL) T.Tp N
            j
            ∩ sameCell C lab N j ω
            (msgS (stageCR P ν hνM hνC lab S CI.toV2) (cellX C (Fm.L.sel W Bst)) N j ω),
          IsUnit (annL I.G.V (labFrame I.G P (PlaqueAtlasT.earlyPt P j ω).1)
            (labFrame I.G P a)).det := fun N j ω h1 _ a ha =>
        htr₀ N j ω h1 a (hScS N j ω h1 a ha.2).1
      -- a retained source is a visit of the flag data, and its planes are transported
      have hDH : ∀ N j ω, ω ∈ (skel24 I P ν hνM hνC lab hL S hS CI (Fm.L.sel W Bst)
          (Fm.L.measurable_sel Bst
          CI.hW) hlblS hd T.hE (CgA DL) (measurable_CgA DL) T.Tp
            (hKc.inter (ChartsR.measurableSet_Kg (stageCR P ν hνM hνC lab S CI.toV2)
              (mGb7 I.G P hd K.KJ lamB γ lamI εI C₁ h jl) jl)) ((T.hGrm J).inter Gs.2) hBad
                (stageMsg ν hνM hνC lab S CI Fm.L)).Ret N j → ω ∈ DL.H j := fun N j ω hω =>
        hGsH j ω (gr_of_uOf_pos N hω.2).2 hω.1
      have hEt : ∀ N j l ω, ω ∈ (skel24 I P ν hνM hνC lab hL S hS CI (Fm.L.sel W Bst)
          (Fm.L.measurable_sel Bst
          CI.hW) hlblS hd T.hE (CgA DL) (measurable_CgA DL) T.Tp
            (hKc.inter (ChartsR.measurableSet_Kg (stageCR P ν hνM hνC lab S CI.toV2)
              (mGb7 I.G P hd K.KJ lamB γ lamI εI C₁ h jl) jl)) ((T.hGrm J).inter Gs.2) hBad
                (stageMsg ν hνM hνC lab S CI Fm.L)).Ret N j → ω ∈ (skel24 I P ν hνM hνC lab hL S hS
                    CI (Fm.L.sel W Bst)
          (Fm.L.measurable_sel Bst
          CI.hW) hlblS hd T.hE (CgA DL) (measurable_CgA DL) T.Tp
            (hKc.inter (ChartsR.measurableSet_Kg (stageCR P ν hνM hνC lab S CI.toV2)
              (mGb7 I.G P hd K.KJ lamB γ lamI εI C₁ h jl) jl)) ((T.hGrm J).inter Gs.2) hBad
                (stageMsg ν hνM hνC lab S CI Fm.L)).Ret N (j + l) →
          EplS I.G P hd N (j + l) ω = (EplS I.G P hd N j ω).map (blockMat I.G hd l j ω).mulVecLin :=
        fun N j l ω h1 h2 => Sat13Disc.PlaneMoves.epl hd (hGsg (gr_of_uOf_pos N h1.2).2).2.1.1 j l
            h1.1.2
          h2.1.2
      let hAD := Ab.toAbsData hd W (fun N j ω h1 _ => Sat13Disc.finrank_ker_abs DL (hDH N j ω h1))
        (fun N j ω h1 _ => h1.1.2) (fun N j ω h1 h2 a ha =>
          htr N j ω h1 h2 a ⟨by
            obtain ⟨i, hi⟩ := mem_iUnion.1 ha.1
            exact hi.1, ha.2⟩)
      -- what is known at a retained source
      have hR : ∀ N j ω, ω ∈ (skel24 I P ν hνM hνC lab hL S hS CI (Fm.L.sel W Bst)
          (Fm.L.measurable_sel Bst
          CI.hW) hlblS hd T.hE (CgA DL) (measurable_CgA DL) T.Tp
            (hKc.inter (ChartsR.measurableSet_Kg (stageCR P ν hνM hνC lab S CI.toV2)
              (mGb7 I.G P hd K.KJ lamB γ lamI εI C₁ h jl) jl)) ((T.hGrm J).inter Gs.2) hBad
                (stageMsg ν hνM hνC lab S CI Fm.L)).Ret N j →
          PlaqueAtlasT.earlyPt P j ω ∈ PlaqueAtlasT.hitReg P j ∧
          P.cmp (PlaqueAtlasT.earlyPt P j ω).1.2 ∈ I.G.completeC ∧ ω ∈ goodAt I.G j ∧ ω ∈ I.G.good ∧
          jl ≤ j ∧ Wlate ≤ W j ω ∧ eucl (rows I.G j ω).1 ≤ Rb ∧ eucl (rows I.G j ω).2 ≤ Rb :=
        fun N j ω hω => by
          have hg := ChartsR.good_of_uOf_pos (stageCR P ν hνM hνC lab S CI.toV2) (N := N) hω.2
          exact ⟨hω.1, hω.1.2, hg.2.2.2, (hGsg (gr_of_uOf_pos N hω.2).2).1, hg.2.1,
            hWlate j ω (T.hjL.trans <| hjl.trans hg.2.1) hω.1
              (mem_K_of_uOf_pos (stageCR P ν hνM hνC lab S CI.toV2) (N := N) hω.2).1
              (mem_Rt_of_uOf_pos (stageCR P ν hνM hνC lab S CI.toV2) (N := N) hω.2).2,
            hRb j ω hω.1 (mem_K_of_uOf_pos (stageCR P ν hνM hνC lab S CI.toV2) (N := N) hω.2).1⟩
      -- what the matching cell says of a partner in it
      have hSm : ∀ N j ω a, a ∈ sameCell C lab N j ω
          (msgS (stageCR P ν hνM hνC lab S CI.toV2) (cellX C (Fm.L.sel W Bst)) N j ω) →
          ∃ m : ℤ, W j ω - m < 2 ∧ cellZ (C.c * Real.exp (-(m : ℝ))) (C.pc a) =
              cellZ (C.c * Real.exp (-(m : ℝ))) (C.pc (PlaqueAtlasT.earlyPt P j ω).1) ∧
            cellZ (C.cr * Real.exp (-(j : ℝ))) (C.gc a) =
              cellZ (C.cr * Real.exp (-(j : ℝ))) (C.gc (PlaqueAtlasT.earlyPt P j ω).1) :=
        fun N j ω a ha => by
          have h1 : C.ψS N j _ a = binOfX C lab N j ω _ := ha
          have h2 := congrArg (fun q => q.2.2) h1
          exact ⟨_, (StratumSkel.mjOf_spec W Bst (stageCR P ν hνM hνC lab S CI.toV2).Hs N j ω).2,
            congrArg Prod.fst h2, congrArg Prod.snd h2⟩
      have hmj := fun N j ω => StratumSkel.mjOf_spec W Bst (stageCR P ν hνM hνC lab S CI.toV2).Hs N
          j ω
      have hWr : ∀ N j ω, ω ∈ (skel24 I P ν hνM hνC lab hL S hS CI (Fm.L.sel W Bst)
          (Fm.L.measurable_sel Bst
          CI.hW) hlblS hd T.hE (CgA DL) (measurable_CgA DL) T.Tp
            (hKc.inter (ChartsR.measurableSet_Kg (stageCR P ν hνM hνC lab S CI.toV2)
              (mGb7 I.G P hd K.KJ lamB γ lamI εI C₁ h jl) jl)) ((T.hGrm J).inter Gs.2) hBad
                (stageMsg ν hνM hνC lab S CI Fm.L)).Ret N j → Sat13Disc.qB dq = true →
          Real.exp (h + 2) * (C.c * Real.exp (-W j ω)) ≤ C.cr * Real.exp (-(j : ℝ)) :=
        fun N j ω hω hq => hWr hq j ω (T.hjL.trans <| hjl.trans (hR N j ω hω).2.2.2.2.1) (hR N j ω
            hω).1
          (mem_K_of_uOf_pos (stageCR P ν hνM hνC lab S CI.toV2) (N := N) hω.2).1
          (mem_Rt_of_uOf_pos (stageCR P ν hνM hνC lab S CI.toV2) (N := N) hω.2).2
      have hNm := fun N j l ω (h1 : ω ∈ (skel24 I P ν hνM hνC lab hL S hS CI (Fm.L.sel W Bst)
          (Fm.L.measurable_sel Bst
          CI.hW) hlblS hd T.hE (CgA DL) (measurable_CgA DL) T.Tp
            (hKc.inter (ChartsR.measurableSet_Kg (stageCR P ν hνM hνC lab S CI.toV2)
              (mGb7 I.G P hd K.KJ lamB γ lamI εI C₁ h jl) jl)) ((T.hGrm J).inter Gs.2) hBad
                (stageMsg ν hνM hνC lab S CI Fm.L)).Ret N j) (h2 : ω ∈ (skel24 I P ν hνM hνC lab hL
                    S
                    hS CI (Fm.L.sel W Bst) (Fm.L.measurable_sel Bst
          CI.hW) hlblS hd T.hE (CgA DL) (measurable_CgA DL) T.Tp
            (hKc.inter (ChartsR.measurableSet_Kg (stageCR P ν hνM hνC lab S CI.toV2)
              (mGb7 I.G P hd K.KJ lamB γ lamI εI C₁ h jl) jl)) ((T.hGrm J).inter Gs.2) hBad
                (stageMsg ν hνM hνC lab S CI Fm.L)).Ret N (j + l)) =>
        Sat12Disc.eucl_of_norm (B := blockMat I.G hd l j ω) (hF.norm N j l ω h1 h2)
      have hj1 : ∀ N j ω, ω ∈ (skel24 I P ν hνM hνC lab hL S hS CI (Fm.L.sel W Bst)
          (Fm.L.measurable_sel Bst
          CI.hW) hlblS hd T.hE (CgA DL) (measurable_CgA DL) T.Tp
            (hKc.inter (ChartsR.measurableSet_Kg (stageCR P ν hνM hνC lab S CI.toV2)
              (mGb7 I.G P hd K.KJ lamB γ lamI εI C₁ h jl) jl)) ((T.hGrm J).inter Gs.2) hBad
                (stageMsg ν hνM hνC lab S CI Fm.L)).Ret N j → 1 ≤ j :=
        fun N j ω hω => T.hjl₀.trans (hjl.trans (hR N j ω hω).2.2.2.2.1)
      have hcw : 0 ≤ cW + 2 := by have := hF.hcW; linarith
      -- the bound of the occupied cells across a gap (tex 3924–3937)
      have hng : ∀ N j l (T' : Finset (unitAreaLocus A)), h < l →
          (∀ ω ∈ T', ω ∈ (skel24 I P ν hνM hνC lab hL S hS CI (Fm.L.sel W Bst) (Fm.L.measurable_sel
              Bst
          CI.hW) hlblS hd T.hE (CgA DL) (measurable_CgA DL) T.Tp
            (hKc.inter (ChartsR.measurableSet_Kg (stageCR P ν hνM hνC lab S CI.toV2)
              (mGb7 I.G P hd K.KJ lamB γ lamI εI C₁ h jl) jl)) ((T.hGrm J).inter Gs.2) hBad
                (stageMsg ν hνM hνC lab S CI Fm.L)).Ret N j ∩ (skel24 I P ν hνM hνC lab hL S hS CI
                    (Fm.L.sel W Bst) (Fm.L.measurable_sel Bst
          CI.hW) hlblS hd T.hE (CgA DL) (measurable_CgA DL) T.Tp
            (hKc.inter (ChartsR.measurableSet_Kg (stageCR P ν hνM hνC lab S CI.toV2)
              (mGb7 I.G P hd K.KJ lamB γ lamI εI C₁ h jl) jl)) ((T.hGrm J).inter Gs.2) hBad
                (stageMsg ν hνM hνC lab S CI Fm.L)).Ret N (j + l)) →
          (∀ ω ∈ T', ∀ ω' ∈ T', (skel24 I P ν hνM hνC lab hL S hS CI (Fm.L.sel W Bst)
              (Fm.L.measurable_sel Bst
          CI.hW) hlblS hd T.hE (CgA DL) (measurable_CgA DL) T.Tp
            (hKc.inter (ChartsR.measurableSet_Kg (stageCR P ν hνM hνC lab S CI.toV2)
              (mGb7 I.G P hd K.KJ lamB γ lamI εI C₁ h jl) jl)) ((T.hGrm J).inter Gs.2) hBad
                (stageMsg ν hνM hνC lab S CI Fm.L)).msg N j ω = (skel24 I P ν hνM hνC lab hL S hS CI
                    (Fm.L.sel W Bst) (Fm.L.measurable_sel Bst
          CI.hW) hlblS hd T.hE (CgA DL) (measurable_CgA DL) T.Tp
            (hKc.inter (ChartsR.measurableSet_Kg (stageCR P ν hνM hνC lab S CI.toV2)
              (mGb7 I.G P hd K.KJ lamB γ lamI εI C₁ h jl) jl)) ((T.hGrm J).inter Gs.2) hBad
                (stageMsg ν hνM hνC lab S CI Fm.L)).msg N j ω') →
          (∀ ω ∈ T', ∀ ω' ∈ T', blockMat I.G hd l j ω = blockMat I.G hd l j ω') →
          ∀ k : Sat12Disc.Key0 p × ℕ, ∃ ctr : Fin Gl.n → ℝ, ∀ ω ∈ T',
            (Sat12Disc.key0 C Fm.L.Kp ((skel24 I P ν hνM hνC lab hL S hS CI (Fm.L.sel W Bst)
                (Fm.L.measurable_sel Bst
          CI.hW) hlblS hd T.hE (CgA DL) (measurable_CgA DL) T.Tp
            (hKc.inter (ChartsR.measurableSet_Kg (stageCR P ν hνM hνC lab S CI.toV2)
              (mGb7 I.G P hd K.KJ lamB γ lamI εI C₁ h jl) jl)) ((T.hGrm J).inter Gs.2) hBad
                (stageMsg ν hνM hνC lab S CI Fm.L)).msg N (j + l) ω),
              Gl.kc ((skel24 I P ν hνM hνC lab hL S hS CI (Fm.L.sel W Bst) (Fm.L.measurable_sel Bst
          CI.hW) hlblS hd T.hE (CgA DL) (measurable_CgA DL) T.Tp
            (hKc.inter (ChartsR.measurableSet_Kg (stageCR P ν hνM hνC lab S CI.toV2)
              (mGb7 I.G P hd K.KJ lamB γ lamI εI C₁ h jl) jl)) ((T.hGrm J).inter Gs.2) hBad
                (stageMsg ν hνM hνC lab S CI Fm.L)).msg N (j + l) ω)) = k →
            ∀ i, |Gl.z ((skel24 I P ν hνM hνC lab hL S hS CI (Fm.L.sel W Bst) (Fm.L.measurable_sel
                Bst
          CI.hW) hlblS hd T.hE (CgA DL) (measurable_CgA DL) T.Tp
            (hKc.inter (ChartsR.measurableSet_Kg (stageCR P ν hνM hνC lab S CI.toV2)
              (mGb7 I.G P hd K.KJ lamB γ lamI εI C₁ h jl) jl)) ((T.hGrm J).inter Gs.2) hBad
                (stageMsg ν hνM hνC lab S CI Fm.L)).msg N (j + l) ω) i - ctr i| ≤
              Pc.Rg (cW + 2) * Real.exp (4 * l) := fun N j l T' _ g1 g2 g3 k => by
        by_cases hex : ∃ ω₀ ∈ T', (Sat12Disc.key0 C Fm.L.Kp ((skel24 I P ν hνM hνC lab hL S hS CI
            (Fm.L.sel W Bst) (Fm.L.measurable_sel Bst
          CI.hW) hlblS hd T.hE (CgA DL) (measurable_CgA DL) T.Tp
            (hKc.inter (ChartsR.measurableSet_Kg (stageCR P ν hνM hνC lab S CI.toV2)
              (mGb7 I.G P hd K.KJ lamB γ lamI εI C₁ h jl) jl)) ((T.hGrm J).inter Gs.2) hBad
                (stageMsg ν hνM hνC lab S CI Fm.L)).msg N (j + l) ω₀),
              Gl.kc ((skel24 I P ν hνM hνC lab hL S hS CI (Fm.L.sel W Bst) (Fm.L.measurable_sel Bst
          CI.hW) hlblS hd T.hE (CgA DL) (measurable_CgA DL) T.Tp
            (hKc.inter (ChartsR.measurableSet_Kg (stageCR P ν hνM hνC lab S CI.toV2)
              (mGb7 I.G P hd K.KJ lamB γ lamI εI C₁ h jl) jl)) ((T.hGrm J).inter Gs.2) hBad
                (stageMsg ν hνM hνC lab S CI Fm.L)).msg N (j + l) ω₀)) = k
        · obtain ⟨ω₀, hT₀, hk₀⟩ := hex
          refine ⟨Gl.z ((skel24 I P ν hνM hνC lab hL S hS CI (Fm.L.sel W Bst) (Fm.L.measurable_sel
              Bst
          CI.hW) hlblS hd T.hE (CgA DL) (measurable_CgA DL) T.Tp
            (hKc.inter (ChartsR.measurableSet_Kg (stageCR P ν hνM hνC lab S CI.toV2)
              (mGb7 I.G P hd K.KJ lamB γ lamI εI C₁ h jl) jl)) ((T.hGrm J).inter Gs.2) hBad
                (stageMsg ν hνM hνC lab S CI Fm.L)).msg N (j + l) ω₀), fun ω hω hk i => ?_⟩
          have hm := g2 ω hω ω₀ hT₀
          have hm1 : (stageCR P ν hνM hνC lab S CI.toV2).mj N j ω =
            (stageCR P ν hνM hνC lab S CI.toV2).mj N j ω₀ := congrArg Prod.fst hm
          have hm2 : cellX C (Fm.L.sel W Bst) N j ((stageCR P ν hνM hνC lab S CI.toV2).mj N j ω) _ =
            cellX C (Fm.L.sel W Bst) N j _ _ := congrArg Prod.snd hm
          have hm3 := congrArg (fun q => (q.1.1, q.1.2.1, q.1.2.2.1)) hm2
          have hp : C.pidx _ = C.pidx _ := congrArg Prod.fst hm3
          have hpc := congrArg (fun q => q.2.1) hm3
          have hgc : cellZ _ (C.gc _) = cellZ _ (C.gc _) := congrArg (fun q => q.2.2) hm3
          exact Pc.near_gap (fun N j ω hω => (hR N j ω hω).2.1)
            (fun N j ω hω => Sat13Disc.finrank_absPl hd DL (hDH N j ω hω) (hR N j ω hω).2.1) hEt
                (g1 ω hω).1 (g1 ω hω).2
            (g1 ω₀ hT₀).1 (g1 ω₀ hT₀).2 (g3 ω hω ω₀ hT₀) (hNm N j l ω (g1 ω hω).1 (g1 ω hω).2).1
            (hNm N j l ω (g1 ω hω).1 (g1 ω hω).2).2
            (congrArg (fun q => q.1.1) (hk.trans hk₀.symm)) hp
            (hpc.trans (congrArg (fun z : ℤ => cellZ (C.c * Real.exp (-(z : ℝ)))
              (C.pc (PlaqueAtlasT.earlyPt P j ω₀).1)) hm1.symm)) hgc
            (fun hq => (Sat12Disc.ratio_le C (hmj N j ω).2 (hWr N j ω (g1 ω hω).1 hq)).1)
            hcw (hF.step2 N j l ω (hj1 N j ω (g1 ω hω).1) (g1 ω hω)) i
        · exact ⟨0, fun ω hω hk => absurd ⟨ω, hω, hk⟩ hex⟩
      -- the number of initial outcomes of a visit (tex 3943–3947)
      obtain ⟨cU, Cm, hcU, hCm, hU, hM⟩ := hIB
      set Rz : ℝ := 1 + Real.exp cU / C.c + 1 / C.cr with hRz
      have hRz0 : 0 ≤ Rz := by have := C.hc; have := C.hcr; positivity
      set Gp := Gl.toPin hF (fun _ _ h => h) (Pc.Rg_nonneg (cW + 2)) hng
        (Cst := Cm * Gl.Cmsg (cU + 2) Rz) (Bk := 2 * Gl.n + 2 * K.d) (fun _ N l T' hT' => by
          have h := Gl.card_init_le hF (fun _ _ h => h) (cU := cU + 2) (R := Rz) (Cm := Cm)
            (b := 2 * K.d) (by linarith) hRz0 hCm
            (fun N l ω hω => by
              have h1 := (hU l ω (hDH N l ω hω)
                (mem_K_of_uOf_pos (stageCR P ν hνM hνC lab S CI.toV2) (N := N) hω.2).1).1
              have h2 := hmj N l ω
              have h3 := abs_le.1 h1
              have h4 : (0 : ℝ) ≤ l := Nat.cast_nonneg l
              show |((StratumSkel.mjOf W Bst (stageCR P ν hνM hνC lab S CI.toV2).Hs N l ω : ℤ) :
                ℝ)| ≤ _
              rw [abs_le]
              constructor <;> nlinarith [h2.1, h2.2, h3.1, h3.2])
            (fun N l ω hω i => Pc.abs_z_le hω (by
              have h1 := (hU l ω (hDH N l ω hω)
                (mem_K_of_uOf_pos (stageCR P ν hνM hνC lab S CI.toV2) (N := N) hω.2).1).2
              have h2 := (hmj N l ω).1
              show ((StratumSkel.mjOf W Bst (stageCR P ν hνM hνC lab S CI.toV2).Hs N l ω : ℤ) :
                ℝ) ≤ _
              linarith) i)
            (fun o o' h1 h2 => Prod.ext h1 h2)
            (fun N l T' hT' => by
              have h := hM l T' fun ω hω => ⟨(hT' ω hω).1,
                (mem_K_of_uOf_pos (stageCR P ν hνM hνC lab S CI.toV2) (N := N) (hT' ω hω).2).1,
                (mem_Rt_of_uOf_pos (stageCR P ν hνM hνC lab S CI.toV2) (N := N) (hT' ω hω).2).2⟩
              rw [← hd] at h
              exact h)
            N l T' hT'
          convert h) with hGp
      have hst : ∀ N j ω, ω ∈ (skel24 I P ν hνM hνC lab hL S hS CI (Fm.L.sel W Bst)
          (Fm.L.measurable_sel Bst
          CI.hW) hlblS hd T.hE (CgA DL) (measurable_CgA DL) T.Tp
            (hKc.inter (ChartsR.measurableSet_Kg (stageCR P ν hνM hνC lab S CI.toV2)
              (mGb7 I.G P hd K.KJ lamB γ lamI εI C₁ h jl) jl)) ((T.hGrm J).inter Gs.2) hBad
                (stageMsg ν hνM hνC lab S CI Fm.L)).Ret N j → ω ∈ (skel24 I P ν hνM hνC lab hL S hS
                    CI (Fm.L.sel W Bst) (Fm.L.measurable_sel Bst
          CI.hW) hlblS hd T.hE (CgA DL) (measurable_CgA DL) T.Tp
            (hKc.inter (ChartsR.measurableSet_Kg (stageCR P ν hνM hνC lab S CI.toV2)
              (mGb7 I.G P hd K.KJ lamB γ lamI εI C₁ h jl) jl)) ((T.hGrm J).inter Gs.2) hBad
                (stageMsg ν hνM hνC lab S CI Fm.L)).Ret N (j + h) →
          (((stageCR P ν hνM hνC lab S CI.toV2).mj N (j + h) ω : ℤ) : ℝ) ≤ W j ω + 2 * h + (cW + 2)
              :=
        fun N j ω h1 h2 => by
          have h3 := hF.step2 N j h ω (hj1 N j ω h1) ⟨h1, h2⟩
          have h4 := (hmj N j ω).1
          have h5 : (((stageCR P ν hνM hνC lab S CI.toV2).mj N (j + h) ω : ℤ) : ℝ) -
            ((StratumSkel.mjOf W Bst (stageCR P ν hνM hνC lab S CI.toV2).Hs N j ω : ℤ) : ℝ) ≤
              2 * h + (cW + 2) := h3
          linarith
      have hEa : ∀ N j ω, ω ∈ (skel24 I P ν hνM hνC lab hL S hS CI (Fm.L.sel W Bst)
          (Fm.L.measurable_sel Bst
          CI.hW) hlblS hd T.hE (CgA DL) (measurable_CgA DL) T.Tp
            (hKc.inter (ChartsR.measurableSet_Kg (stageCR P ν hνM hνC lab S CI.toV2)
              (mGb7 I.G P hd K.KJ lamB γ lamI εI C₁ h jl) jl)) ((T.hGrm J).inter Gs.2) hBad
                (stageMsg ν hνM hνC lab S CI Fm.L)).Ret N j → ω ∈ (skel24 I P ν hνM hνC lab hL S hS
                    CI (Fm.L.sel W Bst) (Fm.L.measurable_sel Bst
          CI.hW) hlblS hd T.hE (CgA DL) (measurable_CgA DL) T.Tp
            (hKc.inter (ChartsR.measurableSet_Kg (stageCR P ν hνM hνC lab S CI.toV2)
              (mGb7 I.G P hd K.KJ lamB γ lamI εI C₁ h jl) jl)) ((T.hGrm J).inter Gs.2) hBad
                (stageMsg ν hνM hνC lab S CI Fm.L)).Ret N (j + h) →
          Disc38AbsTest.eplAbs I.G P hd (Sat6Abs.cplL I.G P (Sat13Disc.kAbs I rF))
              (PlaqueAtlasT.earlyPt P j ω).1 =
            (EplS I.G P hd N j ω).map (Disc38AbsTest.absK I.G hd).mulVecLin :=
        fun N j ω h1 h2 => Sat12Disc.eplAbs_eq hd (hR N j ω h1).2.1 (Sat6Abs.cplL I.G P
            (Sat13Disc.kAbs I rF))
          ((Sat6Abs.cplL I.G P (Sat13Disc.kAbs I rF) (PlaqueAtlasT.earlyPt P j ω).1).transpose)
              (hAD.hLF N j ω h1 h2)
      -- the main term of the comparison planes (tex 3873–3883)
      have hS1 : ∀ N j ω, ω ∈ (skel24 I P ν hνM hνC lab hL S hS CI (Fm.L.sel W Bst)
          (Fm.L.measurable_sel Bst
          CI.hW) hlblS hd T.hE (CgA DL) (measurable_CgA DL) T.Tp
            (hKc.inter (ChartsR.measurableSet_Kg (stageCR P ν hνM hνC lab S CI.toV2)
              (mGb7 I.G P hd K.KJ lamB γ lamI εI C₁ h jl) jl)) ((T.hGrm J).inter Gs.2) hBad
                (stageMsg ν hνM hνC lab S CI Fm.L)).Ret N j →
          I.G.V.Ωf (labFrame I.G P (PlaqueAtlasT.earlyPt P j ω).1 *ᵥ srcCone I.G P j ω)
            (labRow I.G P (PlaqueAtlasT.earlyPt P j ω).1) = 1 := fun N j ω hω =>
        stratum_hsec I.G P (stageMeas_ac ν hνM) (ae_stageMeas_of_ae ν hνC) CI.toV2 (CgA DL)
          (measurable_CgA DL) j ω hω.1
      have hU : ∀ N j ω, ω ∈ (skel24 I P ν hνM hνC lab hL S hS CI (Fm.L.sel W Bst)
          (Fm.L.measurable_sel Bst
          CI.hW) hlblS hd T.hE (CgA DL) (measurable_CgA DL) T.Tp
            (hKc.inter (ChartsR.measurableSet_Kg (stageCR P ν hνM hνC lab S CI.toV2)
              (mGb7 I.G P hd K.KJ lamB γ lamI εI C₁ h jl) jl)) ((T.hGrm J).inter Gs.2) hBad
                (stageMsg ν hνM hνC lab S CI Fm.L)).Ret N j → ω ∈ (skel24 I P ν hνM hνC lab hL S hS
                    CI (Fm.L.sel W Bst)
          (Fm.L.measurable_sel Bst
          CI.hW) hlblS hd T.hE (CgA DL) (measurable_CgA DL) T.Tp
            (hKc.inter (ChartsR.measurableSet_Kg (stageCR P ν hνM hνC lab S CI.toV2)
              (mGb7 I.G P hd K.KJ lamB γ lamI εI C₁ h jl) jl)) ((T.hGrm J).inter Gs.2) hBad
                (stageMsg ν hνM hνC lab S CI Fm.L)).Ret N (j + h) →
          ∀ a ∈ (skel24 I P ν hνM hνC lab hL S hS CI (Fm.L.sel W Bst)
          (Fm.L.measurable_sel Bst
          CI.hW) hlblS hd T.hE (CgA DL) (measurable_CgA DL) T.Tp
            (hKc.inter (ChartsR.measurableSet_Kg (stageCR P ν hνM hνC lab S CI.toV2)
              (mGb7 I.G P hd K.KJ lamB γ lamI εI C₁ h jl) jl)) ((T.hGrm J).inter Gs.2) hBad
                (stageMsg ν hνM hνC lab S CI Fm.L)).Suc N j ω ∩ sameCell C lab N j ω
            (msgS (stageCR P ν hνM hνC lab S CI.toV2) (cellX C (Fm.L.sel W Bst)) N j ω),
          ∃ (c' : Fin (p + 1) → ℝ) (u : Fin I.G.V.dV → ℝ),
            absProj I.G *ᵥ I.G.ρ (γint I.G j (j + h) ω) ((absProj I.G *
                gIncL I.G P (PlaqueAtlasT.earlyPt P j ω).1 a) *ᵥ srcCone I.G P j ω) =
              absProj I.G *ᵥ (labFrame I.G P (PlaqueAtlasT.earlyPt P (j + h) ω).1 *ᵥ c') + u ∧
            Real.exp (-(h : ℝ)) * Sat12Disc.cRow I.G hd Rb * eucl u ≤
              Sat13Disc.cMain (I := I) hd Rb Li.CL (cW + 2) * Sat12Disc.sideA C
                ((stageCR P ν hνM hνC lab S CI.toV2).mj N (j + h) ω) :=
        fun N j ω h1 h2 a ha => by
          obtain ⟨i, hi⟩ := mem_iUnion.1 ha.1
          have hok : OKd (objN I P ν hνM hνC lab S CI.toV2 (CgA DL) (measurable_CgA DL)) T.Tp j ω a
              :=
            hi.1
          obtain ⟨a₁, -, hT1⟩ := hok.1
          obtain ⟨m, hm, hp, -⟩ := hSm N j ω a ha.2
          exact Sat13Disc.main_units hd DL (hDH N j ω h1) (hDH N (j + h) ω h2)
            (hWs (j + h) j (hj1 N j ω h1) (Nat.le_add_right j h) ω (hDH N j ω h1) (hDH N (j + h) ω
                h2))
            (hR N j ω h1).2.1 (hR N j ω h1).2.2.1 (hS1 N j ω h1) T.hTpc T.hτ ⟨a₁, hT1⟩ h1 h2 ha Li
                hm
            hp hRb0 (hR N j ω h1).2.2.2.2.2.2.1 (hNm N j h ω h1 h2).1 hcw (hmj N (j + h) ω).1
            (hst N j ω h1 h2)
      have hLG : ∀ N j ω, ω ∈ (skel24 I P ν hνM hνC lab hL S hS CI (Fm.L.sel W Bst)
          (Fm.L.measurable_sel Bst
          CI.hW) hlblS hd T.hE (CgA DL) (measurable_CgA DL) T.Tp
            (hKc.inter (ChartsR.measurableSet_Kg (stageCR P ν hνM hνC lab S CI.toV2)
              (mGb7 I.G P hd K.KJ lamB γ lamI εI C₁ h jl) jl)) ((T.hGrm J).inter Gs.2) hBad
                (stageMsg ν hνM hνC lab S CI Fm.L)).Ret N j → ω ∈ (skel24 I P ν hνM hνC lab hL S hS
                    CI (Fm.L.sel W Bst)
          (Fm.L.measurable_sel Bst
          CI.hW) hlblS hd T.hE (CgA DL) (measurable_CgA DL) T.Tp
            (hKc.inter (ChartsR.measurableSet_Kg (stageCR P ν hνM hνC lab S CI.toV2)
              (mGb7 I.G P hd K.KJ lamB γ lamI εI C₁ h jl) jl)) ((T.hGrm J).inter Gs.2) hBad
                (stageMsg ν hνM hνC lab S CI Fm.L)).Ret N (j + h) →
          ∀ a ∈ (skel24 I P ν hνM hνC lab hL S hS CI (Fm.L.sel W Bst)
          (Fm.L.measurable_sel Bst
          CI.hW) hlblS hd T.hE (CgA DL) (measurable_CgA DL) T.Tp
            (hKc.inter (ChartsR.measurableSet_Kg (stageCR P ν hνM hνC lab S CI.toV2)
              (mGb7 I.G P hd K.KJ lamB γ lamI εI C₁ h jl) jl)) ((T.hGrm J).inter Gs.2) hBad
                (stageMsg ν hνM hνC lab S CI Fm.L)).Suc N j ω ∩ sameCell C lab N j ω
            (msgS (stageCR P ν hνM hνC lab S CI.toV2) (cellX C (Fm.L.sel W Bst)) N j ω),
          IsUnit (annL I.G.V (labFrame I.G P (PlaqueAtlasT.earlyPt P j ω).1) (labFrame I.G P
              a)).det ∧
          ∀ c : Fin (p + 1) → ℝ, (absProj I.G * gIncL I.G P (PlaqueAtlasT.earlyPt P j ω).1 a) *ᵥ
            (c - Sat6Abs.cplL I.G P (Sat13Disc.kAbs I rF) (PlaqueAtlasT.earlyPt P j ω).1 *ᵥ
              ((Sat6Abs.cplL I.G P (Sat13Disc.kAbs I rF)
                (PlaqueAtlasT.earlyPt P j ω).1).transpose *ᵥ c)) = 0 := fun N j ω h1 h2 a ha => by
        have h3 := htr N j ω h1 h2 a ⟨by
            obtain ⟨i, hi⟩ := mem_iUnion.1 ha.1
            exact hi.1, ha.2⟩
        refine ⟨h3, fun c => ?_⟩
        obtain ⟨z', hz'⟩ := Ab.hSD N j ω h1 h2 a ha _
          ((Sat6Abs.cplL_spec I.G P (Sat13Disc.finrank_ker_abs DL (hDH N j ω h1))).1 c)
        exact (Matrix.mulVec_mulVec _ _ _).symm.trans
          ((congrArg (absProj I.G *ᵥ ·) (gIncN_kill I.G.V h3 hz')).trans (Matrix.mulVec_zero _))
      -- the inputs of the two groups of coordinates
      have hN' := Sat12Disc.NearTwoLow.toP (S := (skel24 I P ν hνM hνC lab hL S hS CI (Fm.L.sel W
          Bst) (Fm.L.measurable_sel Bst
          CI.hW) hlblS hd T.hE (CgA DL) (measurable_CgA DL) T.Tp
            (hKc.inter (ChartsR.measurableSet_Kg (stageCR P ν hνM hνC lab S CI.toV2)
              (mGb7 I.G P hd K.KJ lamB γ lamI εI C₁ h jl) jl)) ((T.hGrm J).inter Gs.2) hBad
                (stageMsg ν hνM hνC lab S CI Fm.L)))
        (G := grid24 I P ν hνM hνC lab hL S hS CI _ _ hlblS hd T.hE
            (CgA DL) (measurable_CgA DL) T.Tp _ ((T.hGrm J).inter Gs.2) hBad _ Gp) (Rn := Rn)
        (Epl := EplS I.G P hd) (Ppl := planeOf I.G P hd)
        (Sc := fun N j ω => (skel24 I P ν hνM hνC lab hL S hS CI (Fm.L.sel W Bst)
            (Fm.L.measurable_sel
            Bst
          CI.hW) hlblS hd T.hE (CgA DL) (measurable_CgA DL) T.Tp
            (hKc.inter (ChartsR.measurableSet_Kg (stageCR P ν hνM hνC lab S CI.toV2)
              (mGb7 I.G P hd K.KJ lamB γ lamI εI C₁ h jl) jl)) ((T.hGrm J).inter Gs.2) hBad
                (stageMsg ν hνM hνC lab S CI Fm.L)).Suc N j ω ∩ sameCell C lab N j ω
          (msgS (stageCR P ν hνM hνC lab S CI.toV2) (cellX C (Fm.L.sel W Bst)) N j ω))
        (Fr := fun _ j ω => coneMatK I.G P hd (PlaqueAtlasT.earlyPt P j ω).1)
        (Gi := fun _ j ω a => gIncLK I.G P hd (PlaqueAtlasT.earlyPt P j ω).1 a)
        (cx := fun _ j ω => srcCone I.G P j ω) (ρs := testScaleD W T.Tp)
        (Am := Disc38AbsTest.amAbs I.G hd)
        (Epl₂ := fun _ j ω => Disc38AbsTest.eplAbs I.G P hd (Sat6Abs.cplL I.G P (Sat13Disc.kAbs I
            rF)) (PlaqueAtlasT.earlyPt P j ω).1)
        (Ppl₂ := Disc38AbsTest.pplAbs I.G P hd)
        (Fr₂ := fun _ j ω => Disc38AbsTest.frAbs I.G P hd (Sat6Abs.cplL I.G P (Sat13Disc.kAbs I
            rF)) (PlaqueAtlasT.earlyPt P j ω).1)
        (Gi₂ := fun _ j ω a => Disc38AbsTest.giAbs I.G P hd (Sat6Abs.cplL I.G P (Sat13Disc.kAbs I
            rF)) (PlaqueAtlasT.earlyPt P j ω).1 a)
        (cx₂ := fun _ j ω => (Sat6Abs.cplL I.G P (Sat13Disc.kAbs I rF) (PlaqueAtlasT.earlyPt P j
            ω).1).transpose *ᵥ srcCone I.G P j ω)
        (ρs₂ := Disc38AbsTest.ρsAbs W T.Tp Ab.κ₂)
        (Ca := K.C) (c₁ := Sat12Disc.cRow I.G hd Rb) (Cx := Rb)
        (ρm := T.Tp.c * Real.exp (-Wlate) + T.Tp.cr * Real.exp (-(jl : ℝ)))
        (CH := Li.CL * Real.exp 2) (Ca₂ := Sat12Disc.cAbs I.G hd K.C)
        (c₂ := Sat12Disc.cRow I.G hd Rb) (Cx₂ := entrySum (Disc38AbsTest.absK I.G hd) * Rb)
        (ρm₂ := Ab.κ₂ * (T.Tp.c * Real.exp (-Wlate))) (CH₂ := Li.CL * Real.exp 2)
        { e₁ := Pc.e₁
          ms₁ := fun j k => Pc.Cz * Sat12Disc.sideF C (Sat13Disc.qB dq) k.1.1 (j + h)
          T₁ :=
            { hms := fun j k => mul_pos (one_pos.trans_le Pc.hCz) (Sat12Disc.sideF_pos C _ _ _)
              hz := fun N j ω hω i => by
                have h3 := Pc.hz₁ N (j + h) ω hω.2 i
                rw [hEt N j h ω hω.1 hω.2] at h3
                exact h3.trans_eq (mul_one _).symm
              Cm := (Sat13Disc.cMainF (I := I) hd (Sat13Disc.qB dq) Rb Li.CL (cW + 2))
              hmain := fun N j ω h1 h2 a ha => by
                have hgoal : Real.exp (-(h : ℝ)) * Sat12Disc.cRow I.G hd Rb *
                    distTo ((EplS I.G P hd N j ω).map (blockMat I.G hd h j ω).mulVecLin)
                      (blockMat I.G hd h j ω *ᵥ (gIncLK I.G P hd (PlaqueAtlasT.earlyPt P j ω).1 a *ᵥ
                        srcCone I.G P j ω)) ≤ (Sat13Disc.cMainF (I := I) hd (Sat13Disc.qB dq) Rb
                            Li.CL (cW + 2)) * (Pc.Cz * Sat12Disc.sideF C (Sat13Disc.qB dq)
                          ((stageCR P ν hνM hνC lab S CI.toV2).mj N (j + h) ω) (j + h)) := by
                  by_cases hq : Sat13Disc.qB dq = true
                  · obtain ⟨m, hm, hp, hg⟩ := hSm N j ω a ha.2
                    have h3 := Sat12Disc.main_full Li hq T.hTpc T.hTpcr h1 h2 ha hm hp hg
                      (hNm N j h ω h1 h2).1
                      (Sat12Disc.ratio_le C hm (hWr N j ω h1 hq)).2.1
                      (Sat12Disc.cRow_nonneg I.G hd hRb0)
                      (Sat12Disc.eucl_src_le I.G hd P (hR N j ω h1).2.2.1 (hR N j ω h1).2.1
                        (hR N j ω h1).2.2.2.2.2.2.1)
                      ((EplS I.G P hd N j ω).map (blockMat I.G hd h j ω).mulVecLin)
                    have h4 : Sat12Disc.sideF C (Sat13Disc.qB dq) ((stageCR P ν hνM hνC lab S
                        CI.toV2).mj N (j +
                        h) ω)
                        (j + h) = C.cr * Real.exp (-((j + h : ℕ) : ℝ)) := by
                      simp [Sat12Disc.sideF, hq]
                    have h5 := (mul_pos C.hcr (Real.exp_pos (-((j + h : ℕ) : ℝ)))).le
                    have h6 : 0 ≤ Sat12Disc.cRow I.G hd Rb * (Li.CL * Real.exp 2 * Rb *
                        (2 + (1 + K.C) * entrySum (Disc38AbsTest.absK I.G hd))) := by
                      have := Li.hCL
                      have := K.hC
                      have := Sat11Row.entrySum_nonneg' (Disc38AbsTest.absK I.G hd)
                      have := Sat12Disc.cRow_nonneg I.G hd hRb0
                      positivity
                    rw [h4]
                    rw [Sat13Disc.cMainF, ite_eq_left hq]
                    exact h3.trans (mul_le_mul le_rfl (le_mul_of_one_le_left h5 Pc.hCz) h5 h6)
                  · have hq' : Sat13Disc.qB dq = false := by simpa using hq
                    obtain ⟨c', u, e, hu⟩ := hU N j ω h1 h2 a ha
                    have h3 := Sat13Disc.hmain₁_of hd h (hR N (j + h) ω h2).2.1
                      (fun k hk => Sat13Disc.K_le_plane DL (hDH N (j + h) ω h2) (hR N (j + h) ω
                          h2).2.1
                        (hQK (Sat13Disc.qB_false.1 hq')) hk) (hEt N j h ω h1 h2) e
                    have h4 := (Sat12Disc.sideA_pos C
                      ((stageCR P ν hνM hνC lab S CI.toV2).mj N (j + h) ω)).le
                    have h5 : Sat12Disc.sideF C (Sat13Disc.qB dq)
                        ((stageCR P ν hνM hνC lab S CI.toV2).mj N (j + h) ω) (j + h) =
                        Sat12Disc.sideA C ((stageCR P ν hνM hνC lab S CI.toV2).mj N (j + h) ω) := by
                      simp [Sat12Disc.sideF, hq']
                    rw [h5, Sat13Disc.cMainF, ite_eq_right hq]
                    refine (mul_le_mul_of_nonneg_left h3 (mul_nonneg (Real.exp_pos _).le
                      (Sat12Disc.cRow_nonneg I.G hd hRb0))).trans (hu.trans ?_)
                    exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left h4 Pc.hCz)
                      (Sat13Disc.cMain_nonneg hd hRb0 Li.hCL)
                exact hgoal.trans_eq (congrArg ((Sat13Disc.cMainF (I := I) hd (Sat13Disc.qB dq) Rb
                    Li.CL (cW + 2)) * ·) (mul_one _).symm)
              Cnx := 2 * Real.exp (cW + 2)
              hCnx := by positivity
              hnx := fun N j ω h1 h2 => (Sat12Disc.scale_le_full T.hTpc T.hTpcr hcw Pc.hCz
                (hst N j ω h1 h2) (fun hq => (Sat12Disc.ratio_le C (hmj N j ω).2
                  (hWr N j ω h1 hq)).2.2)).trans_eq
                (congrArg (2 * Real.exp (cW + 2) * Real.exp (2 * h) * ·) (mul_one _).symm)
              hdim := fun N j ω h1 h2 a ha => by
                rw [finrank_planeOf I.G P hd (Ns.hcP N j ω h1 h2 a ha)]
                exact ⟨finrank_planeOf I.G P hd (hR N j ω h1).2.1, Nat.succ_pos p⟩
              hlate := Ns.hlate₁
              hRn := Ns.hRn₁ }
          e₂ := Pc.e₂
          ms₂ := fun j k => Pc.Cz * Sat12Disc.sideA C k.1.1
          T₂ :=
            { hms := fun j k => mul_pos (one_pos.trans_le Pc.hCz) (Sat12Disc.sideA_pos C _)
              hz := fun N j ω hω i => by
                have h3 := Pc.hz₂ N (j + h) ω hω.2 i
                have e : (EplS I.G P hd N (j + h) ω).map (Disc38AbsTest.absK I.G hd).mulVecLin =
                    (Disc38AbsTest.eplAbs I.G P hd (Sat6Abs.cplL I.G P (Sat13Disc.kAbs I rF))
                        (PlaqueAtlasT.earlyPt P j ω).1).map
                      (Disc38AbsTest.amAbs I.G hd (blockMat I.G hd h j ω)).mulVecLin := by
                  rw [hEa N j ω hω.1 hω.2, hEt N j h ω hω.1 hω.2]
                  exact Sat12Disc.map_absK hd h j ω _
                rw [e] at h3
                exact h3.trans_eq (mul_one _).symm
              Cm := Sat13Disc.cMain (I := I) hd Rb Li.CL (cW + 2)
              hmain := fun N j ω h1 h2 a ha => by
                obtain ⟨c', u, e, hu⟩ := hU N j ω h1 h2 a ha
                have h3 := Sat13Disc.hmain₂_of hd h (Sat6Abs.cplL I.G P (Sat13Disc.kAbs I rF)) _
                  (hR N j ω h1).2.1 (hR N (j + h) ω h2).2.1 (hAD.hLF N j ω h1 h2)
                  (hLG N j ω h1 h2 a ha).2 (hEt N j h ω h1 h2) e
                have h4 := (Sat12Disc.sideA_pos C
                  ((stageCR P ν hνM hνC lab S CI.toV2).mj N (j + h) ω)).le
                refine (mul_le_mul_of_nonneg_left h3 (mul_nonneg (Real.exp_pos _).le
                  (Sat12Disc.cRow_nonneg I.G hd hRb0))).trans (hu.trans ?_)
                refine (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left h4 Pc.hCz)
                  (Sat13Disc.cMain_nonneg hd hRb0 Li.hCL)).trans_eq
                  (congrArg (Sat13Disc.cMain (I := I) hd Rb Li.CL (cW + 2) * ·) (mul_one _).symm)
              Cnx := Ab.κ₂ * Real.exp (cW + 2)
              hCnx := mul_nonneg Ab.hκ₂ (Real.exp_pos _).le
              hnx := fun N j ω h1 h2 => (Sat12Disc.scale_le_abs T.hTpc Ab.hκ₂ Pc.hCz
                (hst N j ω h1 h2)).trans_eq
                (congrArg (Ab.κ₂ * Real.exp (cW + 2) * Real.exp (2 * h) * ·) (mul_one _).symm)
              hdim := fun N j ω h1 h2 a ha => by
                have hka := Sat13Disc.kAbs_pos DL (hDH N j ω h1) (hS1 N j ω h1)
                have hd2 : Module.finrank ℝ (Disc38AbsTest.pplAbs I.G P hd a) =
                    Sat13Disc.kAbs I rF := by
                  obtain ⟨m, hm, hp, -⟩ := hSm N j ω a ha.2
                  refine Sat13Disc.finrank_pplAbs hd (hR N j ω h1).2.1 (Ns.hcP N j ω h1 h2 a ha)
                    (hLG N j ω h1 h2 a ha).1 (Sat6Abs.cplL I.G P (Sat13Disc.kAbs I rF))
                    (hAD.hPg N j ω h1 h2 a ha) (hAD.hFi N j ω h1 h2) (θ := 1 / 2) (by norm_num)
                    fun c => ?_
                  refine (Li.hHabs T.hTpc.ge h1 h2 ha hm hp (hR N j ω h1).2.1 _ c).trans
                    (mul_le_mul_of_nonneg_right ?_ (eucl_nonneg _))
                  exact Sat13Disc.small_of_late hd (mul_nonneg Li.hCL (Real.exp_pos _).le)
                    (Sat12Disc.rhoAbs_le hTp.1 Ab.hκ₂ (hR N j ω h1).2.2.2.2.2.1)
                    (mul_nonneg Ab.hκ₂ (mul_nonneg hTp.1 (Real.exp_pos _).le)) Ns.hlate₂
                rw [hd2]
                refine ⟨?_, hka⟩
                rw [hEa N j ω h1 h2]
                exact Sat13Disc.finrank_absPl hd DL (hDH N j ω h1) (hR N j ω h1).2.1
              hlate := Ns.hlate₂
              hRn := Ns.hRn₂ }
          hcov := Pc.hcov }
        (J := omK I.G hd) (J₂ := omK I.G hd)
        (yv₂ := fun _ j ω => rowCast I.G hd (labRow I.G P (PlaqueAtlasT.earlyPt P j ω).1))
        (fun T₁ => T₁.toGrp (mul_nonneg Li.hCL (Real.exp_pos _).le)
          (fun N j ω h1 h2 a ha c => by
            obtain ⟨m, hm, hp, hg⟩ := hSm N j ω a ha.2
            exact Li.hH (Sat12Disc.κQ_nonneg _) T.hTpc.ge T.hTpcr.ge h1 h2 ha hm hp hg c) K.hC
                (Sat12Disc.cRow_nonneg I.G hd hRb0) hRb0
          (fun N j ω h1 h2 v => grid_eucl_A_le (grid24 I P ν hνM hνC lab hL S hS CI _ _ hlblS hd
              T.hE
            (CgA DL) (measurable_CgA DL) T.Tp _ ((T.hGrm J).inter Gs.2) hBad _ Gp) ⟨h1, h2⟩ v)
          (fun N j ω h1 h2 v => grid_eucl_le_A (grid24 I P ν hνM hνC lab hL S hS CI _ _ hlblS hd
              T.hE
            (CgA DL) (measurable_CgA DL) T.Tp _ ((T.hGrm J).inter Gs.2) hBad _ Gp) ⟨h1, h2⟩ v)
          (fun N j ω h1 h2 => Sat7Rel.flatCast_symp I.G hd _)
          (fun N j ω h1 h2 v₁ => Sat12Disc.abs_next_le I.G hd (hR N j ω h1).2.2.2.1
            (hR N (j + h) ω h2).2.2.2.2.2.2.2 v₁)
          (fun N j ω h1 h2 => Sat12Disc.eucl_src_le I.G hd P (hR N j ω h1).2.2.1 (hR N j ω h1).2.1
            (hR N j ω h1).2.2.2.2.2.2.1)
          (fun N j ω h1 h2 => Sat12Disc.testScaleD_le hTp.1 hTp.2 (hR N j ω h1).2.2.2.2.1
            (hR N j ω h1).2.2.2.2.2.1))
        (fun T₂ => T₂.toGrp (mul_nonneg Li.hCL (Real.exp_pos _).le)
          (fun N j ω h1 h2 a ha c => by
            obtain ⟨m, hm, hp, -⟩ := hSm N j ω a ha.2
            exact Li.hHabs T.hTpc.ge h1 h2 ha hm hp (hR N j ω h1).2.1 (Sat6Abs.cplL I.G P
                (Sat13Disc.kAbs I rF)) c) (Sat12Disc.cAbs_nonneg
                I.G hd K.hC) (Sat12Disc.cRow_nonneg I.G hd hRb0)
          (mul_nonneg (Sat11Row.entrySum_nonneg' _) hRb0)
          (fun N j ω h1 h2 v => Sat12Disc.eucl_amAbs_le I.G hd K.hC h (fun v => grid_eucl_A_le
            (grid24 I P ν hνM hνC lab hL S hS CI _ _ hlblS hd T.hE
              (CgA DL) (measurable_CgA DL) T.Tp _ ((T.hGrm J).inter Gs.2) hBad _ Gp) ⟨h1, h2⟩ v) v)
          (fun N j ω h1 h2 v => Sat12Disc.eucl_le_amAbs I.G hd K.hC h j ω (fun v => grid_eucl_le_A
            (grid24 I P ν hνM hνC lab hL S hS CI _ _ hlblS hd T.hE
              (CgA DL) (measurable_CgA DL) T.Tp _ ((T.hGrm J).inter Gs.2) hBad _ Gp) ⟨h1, h2⟩ v) v)
          (fun N j ω h1 h2 => Disc38AbsTest.amAbs_symp I.G hd (Sat7Rel.flatCast_symp I.G hd _))
          (fun N j ω h1 h2 v₁ => by
            show |v₁ ⬝ᵥ omK I.G hd *ᵥ (Real.exp h • (_ *ᵥ rowCast I.G hd
              (labRow I.G P (PlaqueAtlasT.earlyPt P j ω).1)))| ≤ _
            rw [(stratum_rows I.G P (hR N j ω h1).2.2.1 (hR N j ω h1).2.1).2]
            exact Sat12Disc.abs_next_le_abs I.G hd (hR N j ω h1).2.2.2.1
              (hR N (j + h) ω h2).2.2.2.2.2.2.2 v₁)
          (fun N j ω h1 h2 => Sat12Disc.eucl_srcAbs_le I.G hd P (hR N j ω h1).2.2.1
            (hR N j ω h1).2.1 (hR N j ω h1).2.2.2.2.2.2.1 (Sat6Abs.cplL I.G P (Sat13Disc.kAbs I
                rF)) _ (hAD.hLF N j ω h1 h2 _))
          (fun N j ω h1 h2 => Sat12Disc.rhoAbs_le hTp.1 Ab.hκ₂ (hR N j ω h1).2.2.2.2.2.1))
      refine ⟨Gp, Rn, h0,
        fun N => (hIn jl J Bad hBad N).elim fun D => D.toIncJ hrate,
        ⟨hAD, ⟨hN'⟩⟩, htr, fun hU => ?_, fun hU ζ => ?_, hn1, (by
          show 2 * (Gl.n : ℝ) + 2 * K.d + 2 * ((0 : ℕ) : ℝ) ≤ K.B
          rw [Nat.cast_zero, mul_zero, add_zero]
          have : (0 : ℝ) ≤ Gl.n := Nat.cast_nonneg _
          linarith [hn1]), hgn, hn4⟩
      · obtain ⟨F₀⟩ := hPl hU
        have F := F₀.toPlaneLow (Rb := Rb) (skel24 I P ν hνM hνC lab hL S hS CI (Fm.L.sel W Bst)
          (Fm.L.measurable_sel Bst CI.hW) hlblS hd T.hE (CgA DL) (measurable_CgA DL)
            T.Tp (hKc.inter (ChartsR.measurableSet_Kg (stageCR P ν hνM hνC lab S CI.toV2)
              (mGb7 I.G P hd K.KJ lamB γ lamI εI C₁ h jl) jl)) ((T.hGrm J).inter Gs.2) hBad
                (stageMsg ν hνM hνC lab S CI Fm.L)).msg
          Pc.hLp (Sat12Disc.κQ_nonneg _)
          (fun N j ω ω' hG hG' hp => Pc.hF N j ω ω' hG.2.1 hG'.2.1 hp)
          (fun N j ω hG => by
            rw [(stratum_rows I.G P hG.1.2.1.2 hG.1.1.2).2]
            exact (hRb j ω (hG.2.1.1) (mem_K_of_uOf_pos (stageCR P ν hνM hνC lab S CI.toV2)
              (N := N) hG.2.1.2).1).2)
          (fun N j ω hG => hG.1.2.2)
          (fun N j ω hG => by
            obtain ⟨c, hc⟩ := (hGsg (gr_of_uOf_pos N hG.2.1.2).2).2.1.2.1 j hG.2.1.1
            exact ⟨c, hc.symm⟩)
          (fun N j ω ω' hG hG' hm => by
            have h1 : cellX C (Fm.L.sel W Bst) N j _ _ = cellX C (Fm.L.sel W Bst) N j _ _ :=
              congrArg Prod.snd hm
            have h2 : (stageCR P ν hνM hνC lab S CI.toV2).mj N j ω =
              (stageCR P ν hνM hνC lab S CI.toV2).mj N j ω' := congrArg Prod.fst hm
            have h3 := congrArg (fun q => (q.1.1, q.1.2.1, q.1.2.2.1)) h1
            have h4 : C.pidx _ = C.pidx _ := congrArg Prod.fst h3
            have h5 := congrArg (fun q => q.2.1) h3
            have h6 : cellZ _ (C.gc _) = cellZ _ (C.gc _) := congrArg (fun q => q.2.2) h3
            refine ⟨h4, h6, (stageCR P ν hνM hνC lab S CI.toV2).mj N j ω, ?_, ?_⟩
            · have h7 := hWlate j ω (T.hjL.trans <| hjl.trans hG.1.2.2) (hG.2.1.1)
                (mem_K_of_uOf_pos (stageCR P ν hνM hνC lab S CI.toV2) (N := N) hG.2.1.2).1
                (mem_Rt_of_uOf_pos (stageCR P ν hνM hνC lab S CI.toV2) (N := N) hG.2.1.2).2
              have h8 := (StratumSkel.mjOf_spec W Bst
                (stageCR P ν hνM hνC lab S CI.toV2).Hs N j ω).2
              exact (sub_le_sub_right h7 _).trans_lt h8
            · refine h5.trans ?_
              rw [h2]
              rfl)
        obtain ⟨Pf, hPf⟩ := F.exists_frames (hm hU) (fun N j ω hG => hG.1.1.2)
        have hν : ν ≠ 0 := fun h0 => (Fact.out : ν (lab ⁻¹' S) ≠ 0) (by rw [h0]; rfl)
        have : (ae ν).NeBot := ae_neBot.2 hν
        have hsp : ∀ᵐ x ∂ν, x ∈ μ.support := hνM
        obtain ⟨x, hx, hxs⟩ := (hνC.and hsp).exists
        obtain ⟨Q₀, hQ₀⟩ := Sat11Row.exists_orth_frame (d := K.d) (k := K.m)
          ((hm hU).le.trans (Sat11Row.succ_le_dim I.G P hd (hx _ (I.G.pr_sec x hxs))))
        exact ⟨{ Q₀ := Q₀
                 hQ₀ := hQ₀
                 Pf := Pf
                 hPf := fun N j ω hG => (hPf N j ω hG).1
                 hPfD := fun N j ω hG => (hPf N j ω hG).2.1.ge
                 hyD := fun N j ω hG => by
                   have h1 := (hPf N j ω hG).2.2
                   rw [(stratum_rows I.G P hG.1.2.1.2 hG.1.1.2).2] at h1
                   exact h1
                 Crad := F.Rb
                 hrad := fun N j ω hG => F.eucl_row hG hG.1.2.1.2 hG.1.1.2
                 gm := fun _ _ _ => F.cl * K.ρb * Real.exp (-(4 * h))
                 hgm0 := fun _ _ _ => mul_nonneg (mul_nonneg F.hcl0 K.hρb.le) (Real.exp_pos _).le
                 hgap := fun N j ω ω' hG hG' hm' v hv => by
                   rw [(hPf N j ω hG).2.1] at hv
                   rw [(hPf N j ω' hG').2.1]
                   exact F.hgap N j ω ω' hG hG' hm' v hv
                 cl := F.cl
                 hlate := fun _ _ _ _ => le_rfl
                 hcl := F.hcl
                 hh1 := F.num.1
                 hh2 := F.num.2 }⟩
      · obtain ⟨F₁⟩ := hRow hU ζ
        obtain ⟨F⟩ := F₁.exists_rowLow (lab := lab) (ζ := lab ζ)
          (Sc := fun N j ω => (skel24 I P ν hνM hνC lab hL S hS CI (Fm.L.sel W Bst)
            (Fm.L.measurable_sel Bst CI.hW) hlblS hd T.hE (CgA DL) (measurable_CgA DL) T.Tp
            (hKc.inter (ChartsR.measurableSet_Kg (stageCR P ν hνM hνC lab S CI.toV2)
              (mGb7 I.G P hd K.KJ lamB γ lamI εI C₁ h jl) jl)) ((T.hGrm J).inter Gs.2) hBad
                (stageMsg ν hνM hνC
                lab S CI Fm.L)).Suc N j ω ∩
              sameCell C lab N j ω (msgS (stageCR P ν hνM hνC lab S CI.toV2) (cellX C (Fm.L.sel W
                Bst)) N j ω))
          (fun N j ω hG => ⟨hG.2.1.2.1.2, hG.2.1.1.2, (hRb j ω hG.2.2.1.1 (mem_K_of_uOf_pos
            (stageCR P ν hνM hνC lab S CI.toV2) (N := N) hG.2.2.1.2).1).1⟩)
          (fun N j ω _ a ha => by
            have h1 : C.ψS N j _ a = binOfX C lab N j ω _ := ha.2
            exact congrArg (fun q => q.2.1) h1)
          hU (hSd hU) (fun N j ω hG =>
          ⟨hG.1.1, (hGsg (gr_of_uOf_pos N hG.2.2.1.2).2).2.1, hG.2.2.1.1⟩)
        obtain ⟨Q₀, φ, f1, f2, f3, f4, f5, f6, f7⟩ := F.exists_frames
          (F.m_le (hm1 hU) (I.G.sec ζ)) (fun _ j ω => rowCast I.G hd (rows I.G j ω).2)
          (fun _ j ω => blockMat I.G hd h j ω) (fun _ _ _ _ => rfl) (fun _ _ _ => rfl)
          (fun N j ω hG => hG.2.1.1.2) (fun N j ω hG => hG.2.1.2.1.2)
          (fun N j ω hG => (hGsg (gr_of_uOf_pos N hG.2.2.1.2).2).1)
          (fun N j ω hG => (hRb j ω hG.2.2.1.1 (mem_K_of_uOf_pos
            (stageCR P ν hνM hνC lab S CI.toV2) (N := N) hG.2.2.1.2).1).1)
          (fun N j ω hG => (hRb (j + h) ω hG.2.2.2.1 (mem_K_of_uOf_pos
            (stageCR P ν hνM hνC lab S CI.toV2) (N := N) hG.2.2.2.2).1).2)
        have hκ1 : min 1 F.κ₀ ≤ 1 := min_le_left _ _
        exact ⟨{ hlam := hlamJ hU
                 s := K.m - 1
                 hm := (Nat.sub_add_cancel (hm1 hU)).symm
                 Sf := Sat11Row.SfK I.G hd F.Sf
                 hSf := Sat11Row.SfK_orth I.G hd F.hSf
                 Q₀ := Q₀
                 hQ₀ := f1
                 φ := φ
                 Cx := Sat11Row.CxR I.G hd Rb
                 κ₀ := F.κ₀
                 d₀ := Sat11Row.d0R I.G hd Rb F.κ₀
                 Crad := Rb
                 hφy := f2
                 hφS := fun N j ω _ => f3 N j ω
                 hCx := Sat11Row.CxR_nonneg _
                 hφb := f4
                 hκ := f5
                 hd₀ := F.d0_pos
                 htrP := fun N j ω a hG ha => F.d0_le (f3 N j ω) (f4 N j ω hG)
                   ((min_le_right _ _).trans (f5 N j ω a hG ha))
                 htr := fun N j ω hG => F.d0_le (f3 N j ω) (f4 N j ω hG)
                   (hκ1.trans (f2 N j ω hG).ge)
                 hfix := fun N j ω _ => f6 N j ω
                 hAy := f7
                 hκ₀ := F.hκ₀
                 hκτ := F.num'
                 hrowC := F.hrowC
                 hg1 := F.num.1
                 hg2 := F.num.2
                 hJ := F.hJ }, fun N j ω h1 h2 c hc => by
          obtain ⟨c', hc'⟩ := F.hSD N j ω ⟨h1, h2⟩ c hc
          exact ⟨c', by rw [hc', Sat11Row.SfK_mulVec]⟩⟩
    hκcell := Sat6Cell.hκcell_of_patches P ν hνM hνC lab S CI (Fm.L.sel W Bst)
      (stageMsg ν hνM hνC lab S CI Fm.L) Fm.L.glp (fun i j ω hω => Fm.L.hgl i j ω hω)
      (fun i N j ω hω => by
        have := Fm.sb𝒜p
        have h := (Fm.hfib i).stage N j (fun m' => C.ψS N j m') (fun m' => C.measurable_ψS N j m')
          (fun m₁ m₂ a a' => by rw [Fm.hPgl i]; exact Fm.href i N j m₁ m₂ a a') hω
        rw [Fm.hPgl i] at h
        exact h)
      (fun N j ζ ω _ _ _ hH hb => Sat7DiscCell.first_of_binP Fm.L W Bst C lab N j ζ ω hH hb)
    hglS := fun i j ω hω => by
      have h := Fm.L.hgl i j ω hω
      rw [← Fm.hPgl i] at h
      exact h
    w := dw + 1
    B := I.G.Cmp × (Fin I.G.V.dV → ℝ)
    qc := qcP Pf
    hV := RF.hV
    Wc := RF.Wc
    hWc := RF.hWc
    φ := GeomCoords.bump (dw + 1)
    hqc := measurable_qcP hPm
    Ψ := PsiCL Dl lab
    hΨ := Top37.measurable_PsiCL GD Dl lab
    C77 := Top38.coord77_toPsiCL RF.C77L
    hslS := by
      filter_upwards [RF.hslSL, RF.C77L.hΨe,
        RF.C77L.h77S I7 (measurable_qcP hPm) hfinS RF.hWc hc] with z h1 h2 h3 hz
      exact Top38.sliceLink_PsiCL Dl lab (Dl (lab z)) (lab z) (qcP Pf)
        (lcOf I (qcP Pf) (lab z)) (GeomCoords.bump (dw + 1)) RF.C77L.hφ RF.C77L.hφ1 (h2 hz) (h3 hz)
            (h1 hz)
    in717 := by
      have C := Top38.coord77_toPsiCL RF.C77L
      refine Thm18.Sat6L717.in717_of_stageIn3 hP hL hνM hνC RF.in717S3 C I7 GD hdeck hPm hPc
        hcf hfinS RF.hWc hc hprob herg hgood hgen hR h73S ?_ hκ hY hμerg hLL
      refine Thm18.Sat6L717.hkerS_of_disc I7 GD hPm hfinS
        (C.h77S I7 (measurable_qcP hPm) hfinS RF.hWc hc) ?_ hc hdisc
      filter_upwards [RF.hslSL, RF.C77L.hΨe,
        RF.C77L.h77S I7 (measurable_qcP hPm) hfinS RF.hWc hc] with z h1 h2 h3 hz
      exact Top38.sliceLink_PsiCL Dl lab (Dl (lab z)) (lab z) (qcP Pf)
        (lcOf I (qcP Pf) (lab z)) (GeomCoords.bump (dw + 1)) RF.C77L.hφ RF.C77L.hφ1 (h2 hz) (h3 hz)
            (h1 hz) }

end DerivedGB24F

end DiscStageF

end DiscreteBuilder24
end RationalBilliards
