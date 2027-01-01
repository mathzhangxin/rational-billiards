/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec08_Matching.TerminalPairsAssembly
import RationalBilliards.Sec08_Matching.RelativeDisplacementFrame
import RationalBilliards.Sec08_Matching.ComparableDepth

/-!
# The terminal pairs of a discrete stage from the limiting position

`pairAll_of_close`: the errors of the terminal pairs of all patches vanish on average (tex
3366–3413) when the pairs are close to the limiting position. The growth levels `lev` are compact
sets of genuine sources with bounded terminal norm, pairing and frame (tex 3359–3364, 3395–3396).
-/

open MeasureTheory Set Filter Matrix ProbabilityTheory
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

namespace RationalBilliards
namespace Sat17Disc

open Dynamics Moduli StratumCharts StageChartsV2 StageCodingV3 StageIncV3
open StratumDisc2 StratumExp Thm18 Thm18.StratumInputs Meas77 StageLossV4 StageForecastV3
  StageTestsV4 StageGoodBlocks StageDiscV7 WitnessLimits DiscreteBuilder GridAtStage
open Thm18.CanonData DiscreteBuilder21 DiscreteBuilder22 DiscreteBuilder23 ChartRestStage Sat10Len
open ExperimentCore DiscreteAssembly DiscreteLoss StratumDisc StratumSkel PatchCharts
open Thm18.GeomCoords Thm18.Stage717 Sheets717 GeomIn717
open DiscreteBuilder24 Sat14Disc Sat10Inc GeomAtlas Sat10Geom Sat8Limit Sat8OrigLimit
  SheetInputs Sat16Disc Sat8Depth

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)} {𝔐 : SurfaceModel g κ A}
  {I : StratumInputs 𝔐 μ} {dw dq : ℕ}

/-- fewer sources, less mass -/
lemma hitE_mono {Ω 𝒱 Pt : Type} [MeasurableSpace Ω] [MeasurableSpace 𝒱] [MeasurableSpace Pt]
    (ρ : Measure Ω) [IsFiniteMeasure ρ] {H H' : ℕ → ℕ → Set Ω} {v : ℕ → ℕ → Ω → 𝒱}
    (hv : ∀ N j, Measurable (v N j)) (κ' : ℕ → ℕ → Kernel 𝒱 Pt) [∀ N j, IsMarkovKernel (κ' N j)]
    {N j : ℕ} (hm : MeasurableSet (H N j)) (h : H N j ⊆ H' N j) (E : Set (Ω × Pt)) :
    hitE ρ H v hv κ' N j E ≤ hitE ρ H' v hv κ' N j E := by
  have e : ρ.restrict (H' N j) = ρ.restrict (H N j) + ρ.restrict (H' N j \ H N j) := by
    rw [← Measure.restrict_inter_add_sdiff (H' N j) hm, inter_eq_self_of_subset_right h]
  have h1 : hitE ρ H v hv κ' N j ≤ hitE ρ H' v hv κ' N j := by
    unfold hitE
    rw [e, Measure.compProd_add_left]
    exact Measure.le_add_right le_rfl
  exact h1 E

section Level

variable {FI : FlatInputs I.G} {r : ℕ}
  {Fg : Cover.FlatBundle FI 0 → Cover.FlatBundle.bSub FI r}
  {Fk : Cover.FlatBundle FI 0 → Cover.FlatBundle.bSub FI (r + 1)}
  {Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)} {p : ℕ}
  {P : PlaqueAtlas I.G Wf p} {Kr : Set ((ℕ × P.𝒜) × (Fin p → ℝ))}
  (Pc : CaseParam.PCoord I (Measure (unitAreaLocus A)) dw dq)
  (lab : unitAreaLocus A → Measure (unitAreaLocus A)) (DL : FlagLabelIn I FI Fg Fk P Kr)

/-- **the growth levels of the terminal pairs** (D; tex 3359–3364, 3395–3396): genuine sources with
terminal norm, pairing `Ω(π e, v_Y)`, frame of `Q` and marked lift in the `J`-th compact range -/
def lev (SP : Set (unitAreaLocus A)) (Kx : ℕ → Set I.G.Mt) (J : ℕ) : Set (unitAreaLocus A) :=
  SP ∩ {ω | |DL.tF ω| ≤ (J : ℝ) + 1 ∧ ((J : ℝ) + 1)⁻¹ ≤ |pairE I FI Fg Fk Pc lab ω| ∧
    |pairE I FI Fg Fk Pc lab ω| ≤ (J : ℝ) + 1 ∧ esum (Pc.D (lab ω)).ιQ ≤ (J : ℝ) + 1 ∧
    I.G.sec ω ∈ Kx J}

variable {Pc lab DL}

lemma measurable_pairE (hlab : Measurable lab) (hFg : Measurable Fg) (hFk : Measurable Fk) :
    Measurable (pairE I FI Fg Fk Pc lab) := by
  have h1 : Measurable (eT I Pc lab) :=
    Pc.measurable_e.comp (hlab.prodMk (measurable_Z0.comp I.G.sec_meas))
  have h2 : Measurable fun ω => I.G.V.absP (eT I Pc lab ω) :=
    I.G.V.absP.continuous_of_finiteDimensional.measurable.comp h1
  have h3 : Measurable fun ω => I.G.V.J *ᵥ flatRep I FI Fg Fk 0 ω :=
    CoordData.measurable_mulVec_gen measurable_const (FlagLabelIn.measurable_flatRep hFg hFk 0)
  exact FlatLineIn.measurable_dot h2 h3

lemma measurableSet_lev (hlab : Measurable lab) (hFg : Measurable Fg) (hFk : Measurable Fk)
    {SP : Set (unitAreaLocus A)} (hSP : MeasurableSet SP) {Kx : ℕ → Set I.G.Mt}
    (hKx : ∀ n, IsCompact (Kx n)) (J : ℕ) : MeasurableSet (lev Pc lab DL SP Kx J) := by
  have h1 : Measurable fun ω => |pairE I FI Fg Fk Pc lab ω| :=
    continuous_abs.measurable.comp (measurable_pairE (Pc := Pc) (FI := FI) hlab hFg hFk)
  have h2 : Measurable fun ω => esum (Pc.D (lab ω)).ιQ := by
    have h3 := Pc.measurable_ιQ.comp hlab
    unfold esum
    exact Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ =>
      continuous_abs.measurable.comp (h3.eval_matrix (i := i) (j := j))
  exact hSP.inter ((measurableSet_le (continuous_abs.measurable.comp DL.htF) measurable_const).inter
    ((measurableSet_le measurable_const h1).inter ((measurableSet_le h1 measurable_const).inter
      ((measurableSet_le h2 measurable_const).inter (I.G.sec_meas (hKx J).measurableSet)))))

lemma lev_mono {SP : Set (unitAreaLocus A)} {Kx : ℕ → Set I.G.Mt} (hKx : Monotone Kx) :
    Monotone (lev Pc lab DL SP Kx) := fun a b hab ω ⟨h0, h1, h2, h3, h4, h5⟩ => by
  have h : (a : ℝ) + 1 ≤ b + 1 := by have : (a : ℝ) ≤ b := by exact_mod_cast hab
                                     linarith
  exact ⟨h0, h1.trans h, (inv_anti₀ (by positivity) h).trans h2, h3.trans h, h4.trans h, hKx hab h5⟩

lemma lev_exhausts {SP : Set (unitAreaLocus A)} {Kx : ℕ → Set I.G.Mt} (hKx : Monotone Kx)
    (hKu : ⋃ n, Kx n = univ) (hne : ∀ ω ∈ SP, pairE I FI Fg Fk Pc lab ω ≠ 0) {ω : unitAreaLocus A}
    (hω : ω ∈ SP) : ω ∈ ⋃ J, lev Pc lab DL SP Kx J := by
  obtain ⟨n, hn⟩ := mem_iUnion.1 (hKu.symm ▸ mem_univ (I.G.sec ω) : I.G.sec ω ∈ ⋃ n, Kx n)
  have hp := abs_pos.2 (hne ω hω)
  obtain ⟨J, hJ⟩ := exists_nat_ge (max (max |DL.tF ω| |pairE I FI Fg Fk Pc lab ω|⁻¹)
    (max (max |pairE I FI Fg Fk Pc lab ω| (esum (Pc.D (lab ω)).ιQ)) n))
  simp only [max_le_iff] at hJ
  obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩, h5⟩ := hJ
  refine mem_iUnion.2 ⟨J, hω, by linarith, ?_, by linarith, by linarith,
    hKx (by exact_mod_cast h5) hn⟩
  rw [inv_le_comm₀ (by positivity) hp]
  linarith

/-- a monotone exhaustion leaves small mass at a late level -/
lemma exists_level {Ω : Type*} [MeasurableSpace Ω] {ρ : Measure Ω} [IsFiniteMeasure ρ]
    {G : ℕ → Set Ω} (hm : ∀ J, MeasurableSet (G J)) (hG : Monotone G)
    (hae : ∀ᵐ ω ∂ρ, ω ∈ ⋃ J, G J) {ε : ℝ≥0∞} (hε : 0 < ε) : ∃ J, ρ (G J)ᶜ ≤ ε := by
  have h1 : Tendsto (fun J => ρ (G J)ᶜ) atTop (𝓝 (ρ (⋂ J, (G J)ᶜ))) :=
    tendsto_measure_iInter_atTop (fun J => (hm J).compl.nullMeasurableSet)
      (fun a b h => compl_subset_compl.2 (hG h)) ⟨0, measure_ne_top _ _⟩
  have h2 : ρ (⋂ J, (G J)ᶜ) = 0 := by rw [← compl_iUnion]; exact ae_iff.1 hae
  rw [h2] at h1
  obtain ⟨J, hJ⟩ := (h1.eventually (ge_mem_nhds hε)).exists
  exact ⟨J, hJ⟩

end Level

section Stage

variable {GD : GeomData I} {Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)} {p : ℕ}
  {P : PlaqueAtlas I.G Wf p} {ν : Measure (unitAreaLocus A)} [IsFiniteMeasure ν]
  {hνM : ν (μ.support)ᶜ = 0}
  {hνC : ∀ᵐ x ∂ν, ∀ q : I.G.Mt, I.G.pr q = x → I.G.comp q ∈ I.G.completeC}
  {lab : unitAreaLocus A → Measure (unitAreaLocus A)}
  {S : Set (Measure (unitAreaLocus A))} [hF : Fact (ν (lab ⁻¹' S) ≠ 0)]
  {W : ℕ → unitAreaLocus A → ℝ}
  {Pc : CaseParam.PCoord I (Measure (unitAreaLocus A)) dw dq}
  {Kc : Set ((ℕ × P.𝒜) × (Fin p → ℝ))} {Bst : ℝ} {C : CodeIn P}
  {CI : ChartRestIn P (stageMeas ν lab S) W Bst C} {I7 : Sec7Inputs I.G}
  {Ln : Sat8Depth.FlatLineIn (unitAreaLocus A) (ℕ × P.𝒜) I.G.V.N}
  {hod : ℕ → unitAreaLocus A → ℝ} {hWD : Sat8Depth.FlatDepth Ln hod W}
  {hLnl : ∀ j, ∀ x ∈ Ln.H j, Ln.lbl j x = (PlaqueAtlasT.earlyPt P j x).1}
  {FI : FlatInputs I.G} {rF : ℕ} {Fg : Cover.FlatBundle FI 0 → Cover.FlatBundle.bSub FI rF}
  {Fk : Cover.FlatBundle FI 0 → Cover.FlatBundle.bSub FI (rF + 1)}
  {DL : Sat8Depth.FlagLabelIn I FI Fg Fk P Kc}
  {Pf : I.G.Mt → Matrix (Fin I.G.V.dV) (Fin I.G.V.dV) ℝ} {hPm : Measurable Pf}
  {Fm : PatchFam P ν hνM hνC lab S CI Kc hWD hLnl}
  {Gs : {s : Set (unitAreaLocus A) // MeasurableSet s}}

/-- the data revealed at a visit of the patch `i` -/
noncomputable abbrev vP (Fm : PatchFam P ν hνM hνC lab S CI Kc hWD hLnl)
    (i : Fin (stageMsg ν hνM hνC lab S CI Fm.L).Kp) (N j : ℕ) (ω : unitAreaLocus A) :
    ℤ × (stageMsg ν hνM hνC lab S CI Fm.L).𝒜p :=
  patchV W Bst ((stageMsg ν hνM hνC lab S CI Fm.L).ιp i)
    ((stageMsg ν hνM hνC lab S CI Fm.L).Hcp i) N j ω

variable (Fm Gs) in
/-- **the depth configuration of every patch** (Lemma 8.4 on the patch): the record `PatchBranchIn`
over the constructed patches -/
def DepthsOK : Prop :=
  ∀ i : Fin (stageMsg ν hνM hνC lab S CI Fm.L).Kp, ∃ B : PatchBranchIn (stageMeas ν lab S) W Bst
    ((stageMsg ν hνM hνC lab S CI Fm.L).ιp i) ((stageMsg ν hνM hνC lab S CI Fm.L).Hcp i)
      (stageRow hνM hνC CI Fm.L hWD hLnl i (Fm.PR i)).θ
    ((stageMsg ν hνM hνC lab S CI Fm.L).κp i) ((stageMsg ν hνM hνC lab S CI Fm.L).Φp i) (stageCR P ν
      hνM hνC lab S CI.toV2).ι
    (fun j => (stageCR P ν hνM hνC lab S CI.toV2).ι j ⁻¹' (stageCR P ν hνM hνC lab S CI.toV2).Rt)
    (fun j ω => (stageCR P ν hνM hνC lab S CI.toV2).qn j
      ((stageCR P ν hνM hνC lab S CI.toV2).θ j ((stageCR P ν hνM hνC lab S CI.toV2).ι j ω)))
    (stageCR P ν hνM hνC lab S CI.toV2).Cq (stageCR P ν hνM hνC lab S CI.toV2).j₀,
    B.toPatchBranchPre = Fm.PBI i

variable (Fm Gs) in
/-- **the planes of a matched pair are transversal** (tex 3063–3067) at the retained hits -/
def TransOK : Prop :=
  ∀ (i : Fin (stageMsg ν hνM hνC lab S CI Fm.L).Kp) (N j : ℕ) (ω : unitAreaLocus A)
    (a' : ℕ × P.𝒜), (stageCR P ν hνM hνC lab S CI.toV2).j₀ ≤ j →
    ω ∈ patchHs ((stageMsg ν hνM hνC lab S CI Fm.L).ιp i)
      ((stageMsg ν hνM hνC lab S CI Fm.L).Hcp i) j →
    PlaqueAtlasT.earlyPt P j ω ∈ (stageCR P ν hνM hνC lab S CI.toV2).Rt → ω ∈ Gs.1 →
    C.ψS N j (vP Fm i N j ω).1 a' = C.ψS N j (vP Fm i N j ω).1 (PlaqueAtlasT.earlyPt P j ω).1 →
    IsUnit (annL I.G.V (labFrame I.G P (PlaqueAtlasT.earlyPt P j ω).1) (labFrame I.G P a')).det

set_option maxHeartbeats 1600000 in
/-- **what is known of almost every retained pair of a patch** (tex 2903–2904, 3224–3254): the
corrected partner is the visit of a source `ω'` with the partner label, in the matching cell, and
the two depths differ by at most `log 2` -/
theorem ae_partner (hB : DepthsOK Fm) (i : Fin (stageMsg ν hνM hνC lab S CI Fm.L).Kp)
    {Ret : ℕ → ℕ → Set (unitAreaLocus A)} (hRm : ∀ N j, MeasurableSet (Ret N j)) {N j : ℕ}
    (hj : (stageCR P ν hνM hνC lab S CI.toV2).j₀ ≤ j)
    (hRR : Ret N j ⊆ (stageCR P ν hνM hνC lab S CI.toV2).ι j ⁻¹'
      (stageCR P ν hνM hνC lab S CI.toV2).Rt) :
    ∀ᵐ q ∂(hitE (stageMeas ν lab S)
      (fun N j => patchHs ((stageMsg ν hνM hνC lab S CI Fm.L).ιp i)
        ((stageMsg ν hνM hνC lab S CI Fm.L).Hcp i) j ∩ Ret N j)
      (patchV W Bst ((stageMsg ν hνM hνC lab S CI Fm.L).ιp i)
        ((stageMsg ν hνM hνC lab S CI Fm.L).Hcp i))
      (stageRow hνM hνC CI Fm.L hWD hLnl i (Fm.PR i)).measurable_patchV
      ((stageMsg ν hνM hνC lab S CI Fm.L).κp i) N j),
      (q.1 ∈ patchHs ((stageMsg ν hνM hνC lab S CI Fm.L).ιp i)
        ((stageMsg ν hνM hνC lab S CI Fm.L).Hcp i) j ∩ Ret N j) ∧
      C.ψS N j (vP Fm i N j q.1).1 q.2 =
        C.ψS N j (vP Fm i N j q.1).1 (PlaqueAtlasT.earlyPt P j q.1).1 ∧
      PlaqueAtlasT.earlyPt P j (PlaqueAtlasT.toZero P j
        ((stageMsg ν hνM hνC lab S CI Fm.L).Φp i N j q)) =
          (stageMsg ν hνM hνC lab S CI Fm.L).Φp i N j q ∧
      ((stageMsg ν hνM hνC lab S CI Fm.L).Φp i N j q).1 = q.2 ∧
      |W j q.1 - W j (PlaqueAtlasT.toZero P j ((stageMsg ν hνM hνC lab S CI Fm.L).Φp i N j q))| ≤
        Real.log 2 := by
  obtain ⟨B, hBe⟩ := hB i
  have hFR := stageRow hνM hνC CI Fm.L hWD hLnl i (Fm.PR i)
  have hvm := (stageRow hνM hνC CI Fm.L hWD hLnl i (Fm.PR i)).measurable_patchV
  have hHR : ∀ N j, MeasurableSet (patchHs ((stageMsg ν hνM hνC lab S CI Fm.L).ιp i)
      ((stageMsg ν hνM hνC lab S CI Fm.L).Hcp i) j ∩ Ret N j) := fun N j =>
    (hFR.hι j (hFR.hHc j)).inter (hRm N j)
  have hΦm : Measurable ((stageMsg ν hνM hνC lab S CI Fm.L).Φp i N j) := Fm.L.hΦp i N j
  have hzm := (PlaqueAtlasT.measurable_toZero P j).comp hΦm
  have hWm : Measurable (W j) := hWD.hW j
  have h1 : ∀ᵐ q ∂(hitE (stageMeas ν lab S)
      (fun N j => patchHs ((stageMsg ν hνM hνC lab S CI Fm.L).ιp i)
        ((stageMsg ν hνM hνC lab S CI Fm.L).Hcp i) j ∩ Ret N j)
      (patchV W Bst ((stageMsg ν hνM hνC lab S CI Fm.L).ιp i)
        ((stageMsg ν hνM hνC lab S CI Fm.L).Hcp i)) hvm
      ((stageMsg ν hνM hνC lab S CI Fm.L).κp i) N j),
      q ∈ {q : unitAreaLocus A × (ℕ × P.𝒜) | q.1 ∈ patchHs ((stageMsg ν hνM hνC lab S CI Fm.L).ιp i)
        ((stageMsg ν hνM hνC lab S CI Fm.L).Hcp i) j ∩ Ret N j} ∩
      ({q | PlaqueAtlasT.earlyPt P j (PlaqueAtlasT.toZero P j
        ((stageMsg ν hνM hνC lab S CI Fm.L).Φp i N j q)) =
          (stageMsg ν hνM hνC lab S CI Fm.L).Φp i N j q} ∩
      ({q | ((stageMsg ν hνM hνC lab S CI Fm.L).Φp i N j q).1 = q.2} ∩
      {q | |W j q.1 - W j (PlaqueAtlasT.toZero P j
        ((stageMsg ν hνM hνC lab S CI Fm.L).Φp i N j q))| ≤ Real.log 2})) := by
    refine B.ae_pair (by rw [hBe]; exact Fm.hfib i) hFR.hι hFR.hHc
      (stageRow hνM hνC CI Fm.L hWD hLnl i (Fm.PR i)).hθm
      (stageRow hνM hνC CI Fm.L hWD hLnl i (Fm.PR i)).hθ hWD.hW
      (fun j => (stageCR P ν hνM hνC lab S CI.toV2).hι j
        (stageCR P ν hνM hνC lab S CI.toV2).measurableSet_Rt) hvm hRm hj hRR ?_ ?_
    · exact (measurable_fst (hHR N j)).inter
        ((measurableSet_eq_fun ((PlaqueAtlasT.measurable_earlyPt P j).comp hzm) hΦm).inter
        ((measurableSet_eq_fun hΦm.fst measurable_snd).inter
          (measurableSet_le (continuous_abs.measurable.comp
            ((hWm.comp measurable_fst).sub (hWm.comp hzm))) measurable_const)))
    · intro ω hω a' _ hN hΦ hd
      obtain ⟨x', hx'⟩ : ∃ x', x' = B.Φc N j ((stageMsg ν hνM hνC lab S CI Fm.L).ιp i j ω, a') :=
        ⟨_, rfl⟩
      rw [← hx'] at hN hΦ hd
      generalize hθe : (stageRow hνM hνC CI Fm.L hWD hLnl i (Fm.PR i)).θ j (a', x') = ω' at hd
      have k1 : (a', x') ∈ (stageMsg ν hνM hνC lab S CI Fm.L).Hcp i j :=
        Fm.hNx i N j _ (by rw [← hBe]; exact hN)
      have k2 : (stageMsg ν hνM hνC lab S CI Fm.L).ιp i j (ω') = (a', x') :=
        by
        rw [← hθe]; exact (stageRow hνM hνC CI Fm.L hWD hLnl i (Fm.PR i)).hιθ j _ k1
      have k3 : ω' ∈ patchHs ((stageMsg ν hνM hνC lab S CI Fm.L).ιp i)
          ((stageMsg ν hνM hνC lab S CI Fm.L).Hcp i) j := by
        show (stageMsg ν hνM hνC lab S CI Fm.L).ιp i j (ω') ∈
          (stageMsg ν hνM hνC lab S CI Fm.L).Hcp i j
        rw [k2]; exact k1
      have k4 := B.hΓι j (ω') (B.hHO j k3)
      rw [k2] at k4
      have k5 : (stageMsg ν hνM hνC lab S CI Fm.L).Φp i N j (ω, B.gl a') =
          PlaqueAtlasT.earlyPt P j (ω') := hΦ.trans k4
      have k6 : PlaqueAtlasT.toZero P j ((stageMsg ν hνM hνC lab S CI Fm.L).Φp i N j (ω, B.gl a')) =
          ω' := by
        rw [k5]; exact PlaqueAtlasT.toZero_earlyPt P j _ (Fm.hhit i j _ k3)
      have k7 : B.gl a' = Fm.L.glp i a' := by rw [← Fm.hPgl i, ← hBe]
      refine ⟨hω, ?_, ?_, ?_⟩
      · show PlaqueAtlasT.earlyPt P j (PlaqueAtlasT.toZero P j _) = _
        rw [k6, k5]
      · show ((stageMsg ν hνM hνC lab S CI Fm.L).Φp i N j (ω, B.gl a')).1 = B.gl a'
        rw [k5, k7, ← Fm.L.hgl i j _ k3]
        exact congrArg (fun y => Fm.L.glp i y.1) k2
      · show |W j ω - W j (PlaqueAtlasT.toZero P j _)| ≤ _
        rw [k6]; exact hd
  have h2 := (Fm.hfib i).null N j (fun m a => C.ψS N j m a) (fun m => C.measurable_ψS N j m)
    (fun m₁ m₂ a a' => by rw [Fm.hPgl i]; exact Fm.href i N j m₁ m₂ a a') Ret hHR hvm
  filter_upwards [h1, measure_eq_zero_iff_ae_notMem.1 h2] with q a1 a2
  have a3 := not_not.1 a2
  have a4 : (Fm.PBI i).gl (patchV W Bst ((stageMsg ν hνM hνC lab S CI Fm.L).ιp i)
      ((stageMsg ν hνM hνC lab S CI Fm.L).Hcp i) N j q.1).2 =
        (PlaqueAtlasT.earlyPt P j q.1).1 := by
    rw [Fm.hPgl i]; exact Fm.L.hgl i j q.1 a1.1.1
  rw [a4] at a3
  exact ⟨a1.1, a3, a1.2.1, a1.2.2.1, a1.2.2.2⟩

set_option maxHeartbeats 3200000 in
/-- **`PairMass` for one patch from the limiting position** (tex 3366–3413) -/
theorem pairMass_patch (hB : DepthsOK Fm) (htr : TransOK Fm Gs) (hdeck : I.G.DeckPermutesComponents)
    (hPc : ∀ q q', I.G.comp q = I.G.comp q' → Pf q = Pf q')
    (hbg : ∀ ω, Cover.FlatBundle.piB FI rF (Fg ω).1 = ω)
    (hbk : ∀ ω, Cover.FlatBundle.piB FI (rF + 1) (Fk ω).1 = ω) {SP : Set (unitAreaLocus A)}
    (hSP : haveI := countablyGenerated_idx GD; haveI := measurableEq_idx GD
      ∀ ω ∈ SP, SrcPt Pf Pc lab (bump (dw + 1)) (lcJ I I7 (measurable_qcP hPm)) DL ω)
    (hlb : ∀ ω ∈ SP, ∀ j, C.lblR (PlaqueAtlasT.earlyPt P j ω).1 = lab ω)
    (hWt : ∀ j, 1 ≤ j → ∀ ω ∈ DL.H j, W j ω = (j : ℝ) - DL.tF ω +
      Real.log |DL.ln (PlaqueAtlasT.earlyPt P j ω).1 ⬝ᵥ flatRep I FI Fg Fk j ω|)
    {Kx : ℕ → Set I.G.Mt} {T Gd : Set I.G.Mt} (hT : IsCompact T)
    (hcr : ContinuousOn (fun q => (coordsN (Pc.D (lab (I.G.pr q))) q).1) T) (hGT : Gd ⊆ T)
    {Gr : Set (unitAreaLocus A)} {J J₂ : ℕ} (hGr : Gr ⊆ lev Pc lab DL SP Kx J)
    (hGrT : ∀ ω ∈ Gr, I.G.sec ω ∈ T) {Bad : Set ((ℕ × P.𝒜) × (Fin p → ℝ))}
    (hBad : ∀ y, y ∉ Bad → I.G.sec (PlaqueAtlasT.toZero P y.1.1 y) ∈ Gd ∧
      PlaqueAtlasT.toZero P y.1.1 y ∈ lev Pc lab DL SP Kx J₂)
    {Ret : ℕ → ℕ → Set (unitAreaLocus A)} (hRm : ∀ N j, MeasurableSet (Ret N j))
    (hRR : ∀ N j, Ret N j ⊆ (stageCR P ν hνM hνC lab S CI.toV2).ι j ⁻¹'
      (stageCR P ν hνM hνC lab S CI.toV2).Rt) (hRG : ∀ N j, Ret N j ⊆ Gr ∩ Gs.1)
    (i : Fin (stageMsg ν hνM hνC lab S CI Fm.L).Kp)
    (hsm : ∀ e : ℝ, 0 < e → ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop,
      ∑ j ∈ (Finset.Icc 1 N).filter (fun j => (stageCR P ν hνM hνC lab S CI.toV2).j₀ ≤ j),
        hitE (stageMeas ν lab S)
          (fun N j => patchHs ((stageMsg ν hνM hνC lab S CI Fm.L).ιp i)
            ((stageMsg ν hνM hνC lab S CI Fm.L).Hcp i) j ∩ Ret N j)
          (patchV W Bst ((stageMsg ν hνM hνC lab S CI Fm.L).ιp i)
            ((stageMsg ν hνM hνC lab S CI Fm.L).Hcp i))
          (stageRow hνM hνC CI Fm.L hWD hLnl i (Fm.PR i)).measurable_patchV
          ((stageMsg ν hνM hνC lab S CI Fm.L).κp i) N j
          {q | (stageMsg ν hνM hνC lab S CI Fm.L).Φp i N j q ∉ Bad ∧
            ¬ PairClose P FI Fg Fk Pc lab DL.ln GD Pf e (vP Fm i N j q.1).1 j q.1 q.2
              (PlaqueAtlasT.toZero P j ((stageMsg ν hνM hνC lab S CI Fm.L).Φp i N j q))} ≤
        ENNReal.ofReal (ε * N)) :
    haveI := countablyGenerated_idx GD; haveI := measurableEq_idx GD
    PairMass Pf Pc.D lab (bump (dw + 1)) (lcJ I I7 (measurable_qcP hPm))
      (cenCode I GD Pf lab) T Gd (PlaqueAtlasT.toZero P) Bad
      (objD DL (stageMeas_ac ν hνM) (ae_stageMeas_of_ae ν hνC) CI.toV2) (srcCone I.G P)
      (fun j => patchHs ((stageMsg ν hνM hνC lab S CI Fm.L).ιp i)
        ((stageMsg ν hνM hνC lab S CI Fm.L).Hcp i) j)
      (patchV W Bst ((stageMsg ν hνM hνC lab S CI Fm.L).ιp i)
        ((stageMsg ν hνM hνC lab S CI Fm.L).Hcp i))
      ((stageMsg ν hνM hνC lab S CI Fm.L).Φp i) Ret
      (stageRow hνM hνC CI Fm.L hWD hLnl i (Fm.PR i)).measurable_patchV
      ((stageMsg ν hνM hνC lab S CI Fm.L).κp i)
      (fun d => Sat10Geom.qEmb I.G.V (labFrame I.G P ((Fm.PBI i).gl d.1.2))
        (Pc.D (C.lblR ((Fm.PBI i).gl d.1.2))).ιQ)
      (fun N j q => xi2 I FI Fg Fk P DL.ln (vP Fm i N j q.1).1 j q.1 q.2) := by
  have := countablyGenerated_idx GD
  have := measurableEq_idx GD
  obtain ⟨Cq, hCq0, hCq⟩ := exists_qEmb_bound (dq := dq) I.G.V
  set M : ℝ := max (J : ℝ) J₂ + 1 with hM
  have hJM : (J : ℝ) + 1 ≤ M := by have := le_max_left (J : ℝ) J₂; linarith
  have hJM₂ : (J₂ : ℝ) + 1 ≤ M := by have := le_max_right (J : ℝ) J₂; linarith
  have hM1 : 1 ≤ M := by have h1 : (0 : ℝ) ≤ J := Nat.cast_nonneg _; linarith
  have hM0 : 0 < M := by linarith
  set g₀ : ℝ := Real.exp (-(3 + M)) / M with hg
  have hg₀ : 0 < g₀ := by positivity
  have hg₁ : g₀ ≤ 1 := by
    rw [hg, div_le_one hM0]
    exact (Real.exp_le_one_iff.2 (by linarith)).trans hM1
  obtain ⟨B, hB0, hBx⟩ := exists_box hT hcr hg₀
  set φ := bump (dw + 1) with hφ
  set lc := lcJ I I7 (measurable_qcP hPm) with hlc
  have hlv : ∀ {J' : ℕ}, (J' : ℝ) + 1 ≤ M → ∀ ω ∈ lev Pc lab DL SP Kx J', ω ∈ SP ∧
      |DL.tF ω| ≤ M ∧ M⁻¹ ≤ |pairE I FI Fg Fk Pc lab ω| ∧ |pairE I FI Fg Fk Pc lab ω| ≤ M ∧
        esum (Pc.D (lab ω)).ιQ ≤ M := fun {J'} h ω ⟨h0, h1, h2, h3, h4, _⟩ =>
    ⟨h0, h1.trans h, (inv_anti₀ (by positivity) h).trans h2, h3.trans h, h4.trans h⟩
  refine pairMass_of hB0 hg₀ hg₁ (le_max_left 1 (Cq * M))
    (fun d => thL Pf Pc lab φ lc DL SP d.1.1 ((Fm.PBI i).gl d.1.2))
    (fun d => thL Pf Pc lab φ lc DL SP d.1.1 d.2) _ hsm ?_
  intro e he he1 N j hj1 hj0
  filter_upwards [ae_partner hB i hRm hj0 (hRR N j)] with q hq hb hx
  obtain ⟨⟨hq1, hq2⟩, hq3, hq4, hq5, hq6⟩ := hq
  have hcl : PairClose P FI Fg Fk Pc lab DL.ln GD Pf e (vP Fm i N j q.1).1 j q.1 q.2
      (PlaqueAtlasT.toZero P j ((stageMsg ν hνM hνC lab S CI Fm.L).Φp i N j q)) := by
    by_contra hn; exact hx ⟨hb, hn⟩
  set y := (stageMsg ν hνM hνC lab S CI Fm.L).Φp i N j q with hy
  set ω' := PlaqueAtlasT.toZero P j y with hω'
  have hyj : y.1.1 = j := by rw [← hq4]; rfl
  obtain ⟨hs2, hs2'⟩ := hBad y hb
  rw [hyj] at hs2 hs2'
  obtain ⟨hGr1, hGs1⟩ := hRG N j hq2
  obtain ⟨a0, a1, a2, a3, a4⟩ := hlv hJM q.1 (hGr hGr1)
  obtain ⟨b0, b1, b2, b3, -⟩ := hlv hJM₂ ω' hs2'
  have p1 : I.G.pr (I.G.sec q.1) = q.1 := I.G.pr_sec _ (hSP _ a0).hgood.2
  have p2 : I.G.pr (I.G.sec ω') = ω' := I.G.pr_sec _ (hSP _ b0).hgood.2
  have hgl : (Fm.PBI i).gl (vP Fm i N j q.1).2 = (PlaqueAtlasT.earlyPt P j q.1).1 := by
    rw [Fm.hPgl i]; exact Fm.L.hgl i j q.1 hq1
  have hlab2 : (PlaqueAtlasT.earlyPt P j ω').1 = q.2 := by rw [hω', hq4]; exact hq5
  obtain ⟨g1, r1⟩ := ray_eq_thL I7 hdeck hPc (measurable_bump _) (lintegral_bump _) DL hbg hbk
    hSP hlb a0 j (vP Fm i N j q.1).1
  obtain ⟨g2, r2⟩ := ray_eq_thL I7 hdeck hPc (measurable_bump _) (lintegral_bump _) DL hbg hbk
    hSP hlb b0 j (vP Fm i N j q.1).1
  have hmj := StratumSkel.mjOf_spec W Bst (patchHs ((stageMsg ν hνM hνC lab S CI Fm.L).ιp i)
    ((stageMsg ν hνM hνC lab S CI Fm.L).Hcp i)) N j q.1
  have w1 : |W j q.1 - (vP Fm i N j q.1).1| ≤ 3 := by
    change |W j q.1 - (StratumSkel.mjOf W Bst _ N j q.1 : ℝ)| ≤ 3
    rw [abs_le]; constructor <;> linarith [hmj.1, hmj.2]
  have w2 : |W j ω' - (vP Fm i N j q.1).1| ≤ 3 := by
    change |W j ω' - (StratumSkel.mjOf W Bst _ N j q.1 : ℝ)| ≤ 3
    have h1 := abs_le.1 hq6
    have h2 := Real.log_two_lt_d9
    rw [abs_le]; constructor <;> linarith [hmj.1, hmj.2]
  have k1 := gam_mem_band (hWt j hj1 _ ((hSP _ a0).hH j)) g1 hM1 a1 a2 a3 w1
  have k2 := gam_mem_band (hWt j hj1 _ ((hSP _ b0).hH j)) g2 hM1 b1 b2 b3 w2
  refine ⟨I.G.sec q.1, hGrT _ hGr1, I.G.sec ω', hs2, _, _, g1, g2,
    xiD P FI Fg Fk Pc lab DL.ln (vP Fm i N j q.1).1 j q.1 q.2, k1, k2, ?_, p1, p2, ?_, ?_, ?_, hcl⟩
  · refine hBx _ (hGrT _ hGr1) _ (hGT hs2) _ k1.1 _ ?_
    exact (le_add_of_nonneg_left dist_nonneg).trans (hcl.trans he1)
  · show ray (Th Pf Pc.D lab φ lc (I.G.sec q.1)) = _ • thL Pf Pc lab φ lc DL SP
      (vP Fm i N j q.1).1 ((Fm.PBI i).gl (vP Fm i N j q.1).2)
    rw [hgl]; exact r1
  · show ray (Th Pf Pc.D lab φ lc (I.G.sec ω')) = _ • thL Pf Pc lab φ lc DL SP
      (vP Fm i N j q.1).1 q.2
    rw [← hlab2]; exact r2
  · refine Prod.ext rfl (Prod.ext rfl ?_)
    show cutL _ (Sat10Geom.qEmb I.G.V (labFrame I.G P ((Fm.PBI i).gl (vP Fm i N j q.1).2))
      (Pc.D (C.lblR ((Fm.PBI i).gl (vP Fm i N j q.1).2))).ιQ) _ = _
    rw [hgl, hlb _ a0 j, cutL, ite_eq_left ((hCq _ _).trans
      ((mul_le_mul_of_nonneg_left a4 hCq0).trans (le_max_right _ _)))]
    exact (hSP _ a0).disp_eq j (htr i N j q.1 q.2 hj0 hq1 (hRR N j hq2) hGs1 hq3) _ _

set_option maxHeartbeats 3200000 in
/-- **The terminal pairs of a discrete stage from the limiting position** (tex 3353–3413): scales,
box, displacement and retention of the partners are constructed; `hclose` is the statement of tex
3404–3413 that the pairs are close to the limiting position on average. -/
theorem pairAll_of_close {K : DiscreteConstants} {lamI γ : ℝ} {h : ℕ} {εI C₁ lamB : ℝ}
    {hd : K.d = I.G.V.dV} {εR : ℝ≥0∞} (hB : DepthsOK Fm) (htr : TransOK Fm Gs)
    (hdeck : I.G.DeckPermutesComponents)
    (hPc : ∀ q q', I.G.comp q = I.G.comp q' → Pf q = Pf q')
    (hbg : ∀ ω, Cover.FlatBundle.piB FI rF (Fg ω).1 = ω)
    (hbk : ∀ ω, Cover.FlatBundle.piB FI (rF + 1) (Fk ω).1 = ω) (hlab : Measurable lab)
    (hFg : Measurable Fg) (hFk : Measurable Fk)
    (hsp : haveI := countablyGenerated_idx GD; haveI := measurableEq_idx GD
      ∀ᵐ ω ∂(stageMeas ν lab S), SrcPt Pf Pc lab (bump (dw + 1))
        (lcJ I I7 (measurable_qcP hPm)) DL ω)
    (hlb : ∀ᵐ ω ∂(stageMeas ν lab S), ∀ j, C.lblR (PlaqueAtlasT.earlyPt P j ω).1 = lab ω)
    (hWt : ∀ j, 1 ≤ j → ∀ ω ∈ DL.H j, W j ω = (j : ℝ) - DL.tF ω +
      Real.log |DL.ln (PlaqueAtlasT.earlyPt P j ω).1 ⬝ᵥ flatRep I FI Fg Fk j ω|)
    (hKc : MeasurableSet Kc) (hεR : 0 < εR)
    (hclose : CloseAll GD P ν hνM hνC lab S Pc Kc CI I7 hWD hLnl DL hPm Fm Gs) :
    PairAll GD P ν hνM hνC lab S K lamI γ h Pc εI C₁ lamB Kc CI hd I7 hWD hLnl DL hPm Fm Gs
      εR := by
  classical
  have := countablyGenerated_idx GD
  have := measurableEq_idx GD
  have := isProbabilityMeasure_stageMeas ν (lab := lab) (S := S) hF.out
  have := I.G.locallyCompactSpace_Mt
  set ρ := stageMeas ν lab S with hρ
  obtain ⟨k, fx, hfx, hcl⟩ := hclose
  -- the genuine sources
  have hae := hsp.and hlb
  obtain ⟨Nn, hNs, hNm, hN0⟩ := exists_measurable_superset_of_null (ae_iff.1 hae)
  set SP : Set (unitAreaLocus A) := Nnᶜ with hSPd
  have hSPm : MeasurableSet SP := hNm.compl
  have hSP2 : ∀ ω ∈ SP, SrcPt Pf Pc lab (bump (dw + 1)) (lcJ I I7 (measurable_qcP hPm)) DL ω ∧
      ∀ j, C.lblR (PlaqueAtlasT.earlyPt P j ω).1 = lab ω := fun ω hω => by
    by_contra hn; exact hω (hNs hn)
  have hSPae : ∀ᵐ ω ∂ρ, ω ∈ SP := measure_eq_zero_iff_ae_notMem.1 hN0
  let Kx : CompactExhaustion I.G.Mt := default
  have hKm : Monotone fun n => Kx n := fun a b hab => Kx.subset hab
  set Gr₀ : ℕ → Set (unitAreaLocus A) := lev Pc lab DL SP fun n => Kx n with hGr₀
  have g1 : ∀ J, MeasurableSet (Gr₀ J) :=
    measurableSet_lev hlab hFg hFk hSPm fun n => Kx.isCompact n
  have g2 : Monotone Gr₀ := lev_mono hKm
  have g3 : ∀ᵐ ω ∂ρ, ω ∈ ⋃ J, Gr₀ J := hSPae.mono fun ω hω =>
    lev_exhausts hKm Kx.iUnion_eq (fun ω hω => (hSP2 ω hω).1.pair) hω
  refine ⟨k, fx, hfx, Gr₀, 0, g1, g2, g3, ?_⟩
  intro R T Gr hIn hfT hGrs jl _ J
  obtain ⟨n₀, hn₀⟩ := hcl R T Gr hIn hfT
  obtain ⟨⟨hRc, hRm', hRe, hTc, -⟩, ⟨-, hcr, -⟩, hGm, -, -, hGT⟩ := hIn
  obtain ⟨nJ, hnJ⟩ := hRe _ (Kx.isCompact J)
  refine ⟨max n₀ (max J nJ), fun n hn Gd hGd hGdc Bad₁ hBm hloss hbd => ?_⟩
  simp only [max_le_iff] at hn
  obtain ⟨hn1, hn2, hn3⟩ := hn
  -- the retention of the partners
  have hε4 : 0 < εR / 4 := ENNReal.div_pos hεR.ne' (by norm_num)
  obtain ⟨J₂, hJ₂⟩ := exists_level g1 g2 g3 hε4
  have hιm : ∀ j, Measurable (PlaqueAtlasT.earlyPt P j) := PlaqueAtlasT.measurable_earlyPt P
  set Bad : Set ((ℕ × P.𝒜) × (Fin p → ℝ)) :=
    Bad₁ ∪ {y | PlaqueAtlasT.toZero P y.1.1 y ∉ Gr₀ J₂} with hBad
  have hBadm : MeasurableSet Bad :=
    hBm.union ((Rel24.measurable_toZero_self P) (g1 J₂).compl)
  have hlossj : ∀ j, ρ.map (PlaqueAtlasT.earlyPt P j) Bad ≤ εR := by
    intro j
    have h0 : ρ (PlaqueAtlasT.earlyPt P j ⁻¹' (PlaqueAtlasT.hitReg P j)ᶜ) = 0 :=
      PlaqueAtlasT.earlyPt_mem_ae P ρ (stageMeas_ac ν hνM) (ae_stageMeas_of_ae ν hνC) j
    have hl' : ρ (PlaqueAtlasT.earlyPt P j ⁻¹' Bad₁) ≤ εR / 2 + εR / 4 := by
      rw [← Measure.map_apply (hιm j) hBm]; exact hloss j
    rw [Measure.map_apply (hιm j) hBadm]
    calc ρ (PlaqueAtlasT.earlyPt P j ⁻¹' Bad)
        ≤ ρ ((PlaqueAtlasT.earlyPt P j ⁻¹' Bad₁ ∪
            PlaqueAtlasT.earlyPt P j ⁻¹' (PlaqueAtlasT.hitReg P j)ᶜ) ∪ (Gr₀ J₂)ᶜ) := by
          refine measure_mono fun x hx => ?_
          by_cases a1 : PlaqueAtlasT.earlyPt P j x ∈ Bad₁
          · exact Or.inl (Or.inl a1)
          · by_cases a2 : PlaqueAtlasT.earlyPt P j x ∈ PlaqueAtlasT.hitReg P j
            · refine Or.inr ?_
              have a3 := hx.resolve_left a1
              rw [mem_ofPred_eq, show (PlaqueAtlasT.earlyPt P j x).1.1 = j from rfl,
                PlaqueAtlasT.toZero_earlyPt P j x a2] at a3
              exact a3
            · exact Or.inl (Or.inr a2)
      _ ≤ ((εR / 2 + εR / 4) + 0) + εR / 4 :=
          (measure_union_le _ _).trans (add_le_add ((measure_union_le _ _).trans
            (add_le_add hl' h0.le)) hJ₂)
      _ = εR := by
          rw [add_zero, add_assoc, show εR / 4 + εR / 4 = εR / 2 by
            rw [← two_mul, show (4 : ℝ≥0∞) = 2 * 2 by norm_num, div_eq_mul_inv, div_eq_mul_inv,
              ENNReal.mul_inv (by simp) (by simp), mul_left_comm, ← mul_assoc 2,
              ENNReal.mul_inv_cancel (by simp) (by simp), one_mul], ENNReal.add_halves]
  refine ⟨Bad, subset_union_left, hBadm, .of_forall fun N => ?_, fun i => ?_⟩
  · refine (Finset.sum_le_sum fun j _ => hlossj j).trans ?_
    rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
  have hGrT : ∀ ω ∈ Gr J, I.G.sec ω ∈ T n := fun ω hω => by
    have h1 := hGrs J hω
    refine hGT J n hn2 _ (hRm' hn3 (hnJ h1.2.2.2.2.2)) ?_
    rw [I.G.pr_sec _ (hSP2 ω h1.1).1.hgood.2]; exact hω
  have hRetm : ∀ N j, MeasurableSet {ω | 0 < (stageCR P ν hνM hνC lab S CI.toV2).uOf
      (Kc ∩ StageLossV4.ChartsR.Kg (stageCR P ν hνM hνC lab S CI.toV2)
        (Gb7 I.G P hd K.KJ lamB γ lamI εI C₁ h jl) jl) (Gr J ∩ Gs.1) N j ω} := fun N j =>
    measurableSet_lt measurable_const (ChartsR.measurable_uOf _ (hKc.inter
      (StageLossV4.ChartsR.measurableSet_Kg (stageCR P ν hνM hνC lab S CI.toV2)
        (mGb7 I.G P hd K.KJ lamB γ lamI εI C₁ h jl) jl)) ((hGm J).inter Gs.2) N j)
  refine pairMass_patch (hPm := hPm) (Kx := fun n => Kx n) (SP := SP) (J := J) (J₂ := J₂)
    hB htr hdeck hPc hbg hbk (fun ω hω => (hSP2 ω hω).1) (fun ω hω => (hSP2 ω hω).2) hWt
    (hTc n) (hcr n) hGd (hGrs J) hGrT (fun y hy => ⟨hbd y fun h1 => hy (Or.inl h1), ?_⟩) hRetm
    (fun N j ω hω => mem_Rt_of_uOf_pos (stageCR P ν hνM hνC lab S CI.toV2) (N := N) hω)
    (fun N j ω hω => gr_of_uOf_pos N hω) i ?_
  · by_contra h1; exact hy (Or.inr h1)
  intro e he ε hε
  filter_upwards [hn₀ J n hn2 hn1 Gd hGd hGdc Bad₁ hBm hbd i e he ε hε] with N hN
  refine (Finset.sum_le_sum fun j _ => ?_).trans hN
  have hFR := stageRow hνM hνC CI Fm.L hWD hLnl i (Fm.PR i)
  refine (hitE_mono _ _ _ ((hFR.hι j (hFR.hHc j)).inter (hRetm N j)) ?_ _).trans
    (measure_mono fun q hq => ⟨fun h1 => hq.1 (Or.inl h1), hq.2⟩)
  rintro ω ⟨hω1, hω2⟩
  exact ⟨hω1, ⟨mem_of_uOf_pos (D := stageCR P ν hνM hνC lab S CI.toV2) N hω2,
    mem_Rt_of_uOf_pos (stageCR P ν hνM hνC lab S CI.toV2) (N := N) hω2⟩, gr_of_uOf_pos N hω2⟩

end Stage

end Sat17Disc
end RationalBilliards
