/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec10_Mixed.MixedStageOrdered
import RationalBilliards.Sec09_Counting.PatchLossDiscrete

/-!
# The averaged loss of the patch experiments of a mixed stage (Lemma 10.2)

* `Sat22.loss_splitI`: the sources retained in no patch and the pairs that fail the tests;
* `Sat22.mixLoss_ev`: the averaged loss is below the budget for all large `N`
  (`StageMixV25L.exists_loss`, with "for all large `N`").

No `sorry`, no axiom.
-/

open MeasureTheory Set Filter Matrix ProbabilityTheory
open scoped ENNReal NNReal MatrixGroups CompactlySupported Topology BoundedContinuousFunction

namespace RationalBilliards
namespace Sat22

section Split

open DiscreteBuilder21 PatchCharts DiscreteLoss

/-- **the loss of the patch experiments with the tests of the patches** (as `loss_split`) -/
theorem loss_splitI {X Msg Pt : Type} [MeasurableSpace X] [MeasurableSpace Pt] {W : ℕ → X → ℝ}
    {Bst : ℝ} {Hs : ℕ → Set X} {msg : ℕ → ℕ → X → Msg} {lab : X → Measure X} {p : ℕ} {Y : Type}
    [MeasurableSpace Y] (M : PatchMsg (Pt := Pt) W Bst Hs msg lab p Y) (hW : ∀ i, Measurable (W i))
    (ρ : Measure X) [IsFiniteMeasure ρ] {G : ℕ → ℕ → Set X} (hG : ∀ N j, MeasurableSet (G N j))
    {OKp : Fin M.Kp → ℕ → (ℤ × M.𝒜p) × Pt → Prop} (hOKp : ∀ i j, MeasurableSet {l | OKp i j l})
    {Bad : Set Y} (hBad : MeasurableSet Bad) (N j : ℕ) (hv : ∀ i, Measurable (M.v i N j)) :
    ∫⁻ ω, ENNReal.ofReal (1 - ∑ i, selInd (M.A j) (G N j) i ω) ∂ρ +
      ∑ i, experiment ρ (selInd (M.A j) (G N j) i) (M.v i N j) (hv i) (M.κp i N j)
        {w | ¬ OKp i j (M.v i N j w.1, w.2)} ≤
        ∫⁻ ω, ENNReal.ofReal (1 - M.sI G OKp Bad N j ω) ∂ρ := by
  have hu : ∀ i, Measurable (selInd (M.A j) (G N j) i) := fun i =>
    measurable_selInd (M.measurableSet_A j) (hG N j) i
  have hq : ∀ i, Measurable (M.qI OKp Bad i N j) := fun i => M.measurable_qI hW hOKp hBad i N j
  have hF : ∀ i, MeasurableSet {w : X × Pt | ¬ OKp i j (M.v i N j w.1, w.2)} := fun i =>
    ((((hv i).comp measurable_fst).prodMk measurable_snd) (hOKp i j)).compl
  have h1 : ∀ i, experiment ρ (selInd (M.A j) (G N j) i) (M.v i N j) (hv i) (M.κp i N j)
      {w | ¬ OKp i j (M.v i N j w.1, w.2)} ≤ ∫⁻ ω, ENNReal.ofReal (selInd (M.A j) (G N j) i ω *
        (1 - M.qI OKp Bad i N j ω)) ∂ρ := by
    intro i
    rw [experiment_apply ρ (hu i) _ (hv i) _ (hF i)]
    refine lintegral_mono fun ω => ?_
    rw [ENNReal.ofReal_mul (selInd_mem_Icc _ _ i ω).1]
    gcongr
    have hSm : MeasurableSet (Prod.mk ω ⁻¹' M.sucI OKp Bad i N j) :=
      measurable_prodMk_left (M.measurableSet_sucI hW hOKp hBad i N j)
    have h2 : ENNReal.ofReal (1 - M.qI OKp Bad i N j ω) =
        (M.κp i N j) (M.v i N j ω) (Prod.mk ω ⁻¹' M.sucI OKp Bad i N j)ᶜ := by
      rw [prob_compl_eq_one_sub hSm, PatchMsg.qI, ENNReal.ofReal_sub _ ENNReal.toReal_nonneg,
        ENNReal.ofReal_one, ENNReal.ofReal_toReal
          (ne_top_of_le_ne_top ENNReal.one_ne_top prob_le_one)]
    rw [h2]
    exact measure_mono fun a ha h => ha h.1.2
  calc _ ≤ ∫⁻ ω, ENNReal.ofReal (1 - ∑ i, selInd (M.A j) (G N j) i ω) ∂ρ +
        ∑ i, ∫⁻ ω, ENNReal.ofReal (selInd (M.A j) (G N j) i ω *
          (1 - M.qI OKp Bad i N j ω)) ∂ρ :=
        add_le_add le_rfl (Finset.sum_le_sum fun i _ => h1 i)
    _ = ∫⁻ ω, (ENNReal.ofReal (1 - ∑ i, selInd (M.A j) (G N j) i ω) +
        ∑ i, ENNReal.ofReal (selInd (M.A j) (G N j) i ω * (1 - M.qI OKp Bad i N j ω))) ∂ρ := by
        rw [lintegral_add_left, lintegral_finsetSum]
        · exact fun i _ => ENNReal.measurable_ofReal.comp ((hu i).mul (measurable_const.sub (hq i)))
        · exact ENNReal.measurable_ofReal.comp (measurable_const.sub
            (Finset.measurable_sum (s := Finset.univ)
              (f := fun i ω => selInd (M.A j) (G N j) i ω) fun i _ => hu i))
    _ = _ := by
        refine lintegral_congr fun ω => ?_
        have h3 : ∀ i, 0 ≤ selInd (M.A j) (G N j) i ω * (1 - M.qI OKp Bad i N j ω) := fun i =>
          mul_nonneg (selInd_mem_Icc _ _ i ω).1 (by linarith [(M.qI_mem OKp Bad i N j ω).2])
        rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => h3 i, ← ENNReal.ofReal_add
          (by linarith [sum_selInd_le_one (M.A j) (G N j) ω]) (Finset.sum_nonneg fun i _ => h3 i)]
        congr 1
        rw [PatchMsg.sI]
        simp only [mul_sub, mul_one, Finset.sum_sub_distrib]
        ring

end Split

section MixLoss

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

open MixRel22

/-- **The averaged loss of a mixed stage for all large `N`**: `StageMixV25L.exists_loss` (Lemma 10.2
for the patches, the combined patch experiments) before the choice of a frequent `N` -/
theorem mixLoss_ev
    (T : StageMixV25L I Fm GD FI Fl hl D Wf ν hνM hνC hL S hS univ K Irt lamI lamJ γ bud h Pc lq hlq
      Bq hBq UseFr εb εI Cret lamB Cm Is7 hdw Gd HS Gr)
    (hLen : ∀ {K : DiscreteConstants} (hd : K.d = I.G.V.dV) (Ch : LenChart I l),
      Nonempty (LenConst I FI Fl hl hd ν Ch))
    (hGrow : Nonempty (GrowC I FI Fl hl ν)) (hιs : Sat11Mix.SecIso I.G) (hFA : FirstAt D)
    (hAl : SmallAl I ν lab S Pc.D (DmL Pc.D lq hlq Bq)) (hGd : T.GdOK) (hp : p = dw + 1) (jl : ℕ)
    (hjl : T.jl₀ ≤ jl)
    (hGb : ∀ j, stageMeas ν lab S
      (Gb7 I.G (atl D Wf) T.hd (K.KJ * Real.exp (-Cm)) lamB γ lamI εI Cret h jl j)ᶜ ≤ εb) :
    ∀ᶠ N : ℕ in atTop, ∑ j ∈ Finset.Icc 1 N, ∫⁻ ω, ENNReal.ofReal
      (1 - T.M.sI (T.Sk0 jl T.hBadm).Ret T.OKp T.Bad N j ω) ∂(stageMeas ν lab S) ≤
        N * ENNReal.ofReal bud := by
  classical
  obtain ⟨ε, hε0, hεlt⟩ := exists_between (tsub_pos_iff_lt.2 T.hbud)
  have hgap := lt_tsub_iff_right.1 hεlt
  choose F hFs using fun i => T.exists_flatFc hLen hGrow hιs hFA hAl hGd hp jl hjl i
  obtain ⟨PL⟩ := T.exists_patchFlatLoss jl F hFs hε0 hgap hGb
  have h := sum_le_bud (PL.toCore prob_le_one).hbud fun δ hδ =>
    (PL.toCore prob_le_one).eventually_sum_loss_le prob_le_one T.hE (T.M.sI_mem _ _ _) hδ
  simpa only [Measure.restrict_univ] using h

end MixLoss

end Sat22
end RationalBilliards
