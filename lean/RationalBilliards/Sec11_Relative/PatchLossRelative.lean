/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec10_Mixed.PatchLossMixed
import RationalBilliards.Sec11_Relative.StageOrderOfChoices

/-!
# The averaged loss of a relative stage, on the patches of the clause `hgeomRel` (Lemma 11.6)

* `Sat22.LossM`: the averaged loss of the patch experiments of a patch layer;
* `Sat22.relLoss_ev`: it is below the budget for all large `N` (from `StageRelIn24`);
* `Sat22.toStageW`, `Sat22.exists_relStageW`: `Rel24.RelRest.toStage`, `Rel24.exists_relStage` (their
  texts, by script), with the averaged loss of the patches as conclusion, in place of the existence
  of the builder.

No `sorry`, no axiom.
-/

open MeasureTheory Set Filter Matrix ProbabilityTheory
open scoped ENNReal NNReal MatrixGroups CompactlySupported Topology BoundedContinuousFunction

namespace RationalBilliards
namespace Sat22

section RelStageW

open Rel24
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

/-- (D) **the averaged loss of the patch experiments of a patch layer** with the tests `OKp`, for some
retained sources in `Gs` and some restriction of the partners -/
def LossM {Z Msg Pt : Type} [MeasurableSpace Z] [MeasurableSpace Pt] {W : ℕ → Z → ℝ}
    {Bst : ℝ} {Hs : ℕ → Set Z} {msg : ℕ → ℕ → Z → Msg} {lab : Z → Measure Z} {p : ℕ} {Y : Type}
    [MeasurableSpace Y] (M : PatchMsg (Pt := Pt) W Bst Hs msg lab p Y) (ρ : Measure Z) (E : Set Z)
    (OKp : Fin M.Kp → ℕ → (ℤ × M.𝒜p) × Pt → Prop) (Gs : Set Z) (bud : ℝ) : Prop :=
  ∃ (G : ℕ → ℕ → Set Z) (Bad : Set Y), (∀ N j, MeasurableSet (G N j)) ∧ MeasurableSet Bad ∧
    (∀ N j, G N j ⊆ Gs) ∧ ∀ᶠ N : ℕ in atTop, ∑ j ∈ Finset.Icc 1 N, ∫⁻ ω in E, ENNReal.ofReal
      (1 - M.sI G OKp Bad N j ω) ∂ρ ≤ N * ENNReal.ofReal bud

section Ev

variable {I : StratumInputs 𝔐 μ} {Fm : I.RelModelIn}
  {Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)} {p : ℕ}
  {P : PlaqueAtlas I.G Wf p} {ν : Measure (unitAreaLocus A)} [IsFiniteMeasure ν]
  {hνM : ν (μ.support)ᶜ = 0}
  {hνC : ∀ᵐ x ∂ν, ∀ q : I.G.Mt, I.G.pr q = x → I.G.comp q ∈ I.G.completeC}
  {lab : unitAreaLocus A → Measure (unitAreaLocus A)} {hL : LabelData ν lab}
  {S : Set (Measure (unitAreaLocus A))} {hS : MeasurableSet S} [Fact (ν (lab ⁻¹' S) ≠ 0)]
  {E : Set (unitAreaLocus A)} {K : DiscreteConstants} {Irt lamI lamJ γ bud : ℝ} {h s : ℕ}
  {εb : ℝ≥0∞} {εI Cret lamB Cm : ℝ}
  {RW : RelWalk I.G} {ΛR : ℝ} {HL : L114 RW ΛR}
  {BL : BaseLaw RW} {HA : RelTailsUp I.G.relCocycle (backwardClass BL.ρ) ΛR}
  {HU : ShearTailU I.G BL.ρ} {nP : ℕ}
  {PS : unitAreaLocus A → Matrix (Fin (I.G.V.N - 2)) (Fin nP) ℝ} {χ : ℝ}
  {HS : RelPrefixTail I.G PS BL.ρ χ} {hSK : S ⊆ {η | ¬ I.relStab η = I.G.V.K}}
  {hSs : ∀ η ∈ S, Module.finrank ℝ (I.relStab η) = s}
  {hnP : nP = (I.G.V.N - 2) / 2}
  {hPSm : Measurable PS} {hPSi : ∀ x, Function.Injective (PS x).mulVec}
  {VP : Sat8Rel.VisitPrem RW BL PS}
  {hna : Sat7Rel.SecNoAtom P (stageMeas ν lab S)} {hp : p = 1 + s + (I.G.V.N - 2) / 2}

/-- **The averaged loss of a relative stage for all large `N`**: Lemma 11.6 for the patches, the
combined patch experiments (`StageRelIn24.exists_patchFlatLoss`) -/
theorem relLoss_ev
    (T : StageRelIn24 I Fm P ν hνM hνC lab hL S hS E K Irt lamI lamJ γ bud h s εb εI Cret lamB Cm
      RW ΛR HL BL HA HU PS χ HS hSK hSs hnP hPSm hPSi VP hna hp)
    (hG : Sat7.ProperMod I.G) (jl : ℕ) (hjl : T.jl₀ ≤ jl)
    (hGb : ∀ j, stageMeas ν lab S
      (Gb7 I.G P T.hd (K.KJ * Real.exp (-Cm)) lamB γ lamI εI Cret h jl j)ᶜ ≤ εb) :
    LossM T.M (stageMeas ν lab S) E T.OKp T.Gs bud := by
  classical
  have hgap0 : ENNReal.ofReal bud - ((T.R.ηq + T.R.εG) + εb + T.εK + T.εunc +
      (∑ i, (T.PB i).Cdom) * T.εR + ∑ i, T.εFp i) ≠ 0 :=
    (tsub_pos_iff_lt.2 T.hbud).ne'
  obtain ⟨ε, hε0, hεlt⟩ := exists_between (pos_iff_ne_zero.2 hgap0)
  have hgap := lt_tsub_iff_left.1 hεlt
  obtain ⟨PL⟩ := T.exists_patchFlatLoss hG jl hjl hε0
    (by rw [add_comm]; exact hgap) hGb
  exact ⟨_, _, (T.Sk0 jl T.hBadm).hRet, T.hBadm, fun N j ω hω => T.mem_Gs_of_mem_Ret jl hω,
    sum_le_bud (PL.toCore prob_le_one).hbud fun δ hδ =>
      (PL.toCore prob_le_one).eventually_sum_loss_le prob_le_one T.hE (T.M.sI_mem _ _ _) hδ⟩

end Ev

set_option maxHeartbeats 1600000 in
-- the terms of the grid are large
/-- **The averaged loss of the patches from the remaining part of the builder**, at one block length
`h` (the text of `RelRest.toStage`) -/
theorem toStageW (I : StratumInputs 𝔐 μ) (Fm : I.RelModelIn)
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
    (hGP : Sat7.ProperMod I.G) {j₀ : ℕ} (hGb : ∀ jl, j₀ ≤ jl → ∀ j, stageMeas ν lab S
      (Gb7 I.G P hd (K.KJ * Real.exp (-Cm)) lamB γ lamI εI Cret h jl j)ᶜ ≤ εb)
    (hDec : Pt.DecOk PS Ti.Hc Ti.Kc)
    (hSrc : ∀ J : ℕ, BL.ρ (Sat11Com.SrcBd I.G PS Ti.Hc Ti.Kc CS₀ Cl₀ J)ᶜ ≤ εSb) :
    LossM Pt.M (stageMeas ν lab S) E (okRel I P ν hνM hνC lab S (Pt.Rc.R hna Pt.Bst) hd s
      (Sat14Rel.radF I.G P hd) cW (Sat15Rel.CzMin (Module.finrank ℝ I.G.V.K - s) K.d Ti.C₀ CS₀ Cl₀
        ‖Sat6RelRankOne.formCLM (omK I.G hd)‖) h fun i => (Pt.PB i).gl) Gs bud := by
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
  obtain ⟨T, hT⟩ : ∃ T : StageRelIn24 I Fm P ν hνM hνC lab hL S hS E K Irt lamI lamJ γ bud h s εb εI Cret lamB
      Cm
      RW ΛR HL BL HA HU PS χ HS hSK hSs hnP hPSm hPSi VP hna hp,
      (LossM T.M (stageMeas ν lab S) E T.OKp T.Gs bud → LossM Pt.M (stageMeas ν lab S) E
        (okRel I P ν hνM hνC lab S (Pt.Rc.R hna Pt.Bst) hd s
      (Sat14Rel.radF I.G P hd) cW (Sat15Rel.CzMin (Module.finrank ℝ I.G.V.K - s) K.d Ti.C₀ CS₀ Cl₀
        ‖Sat6RelRankOne.formCLM (omK I.G hd)‖) h fun i => (Pt.PB i).gl) Gs bud) := by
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
       }, id⟩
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
  exact hT (relLoss_ev T hGP (max T.jl₀ j₀) (le_max_left _ _) (hGb _ (le_max_right _ _)))

/-- **The averaged loss of the patches of a relative stage, in the order of the paper** (the text of
`Rel24.exists_relStage`): the patches, the width `cW` and the constant `Cz` before `h` -/
theorem exists_relStageW (I : StratumInputs 𝔐 μ) (Fm : I.RelModelIn)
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
    (hGP : Sat7.ProperMod I.G)
    (hΦg : ∀ K hd εI Cret Cm, Φ K hd εI Cret Cm → ∃ h₀ j₀ : ℕ, ∀ h, h₀ ≤ h → ∀ jl, j₀ ≤ jl → ∀ j,
      stageMeas ν lab S (Gb7 I.G P hd (K.KJ * Real.exp (-Cm)) lamB γ lamI εI Cret h jl j)ᶜ ≤ εb)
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
    ∃ (Pt : RelPatch I P ν hνM hνC lab S s hna ((ENNReal.ofReal bud - εb) / 6)) (pidx : P.𝒜 → ℕ)
      (δ cW : ℝ) (Nk : ℕ), 0 < cW ∧ (Set.range pidx).Finite ∧ Tie Pt pidx δ cW Nk ∧
      ∃ (K : DiscreteConstants) (hd : K.d = I.G.V.dV) (Cz : ℝ) (Gs : Set (unitAreaLocus A)),
        (∀ ω ∈ Gs, Sat14Rel.RadOk I.G P hd ω) ∧ ∀ᶠ h : ℕ in atTop,
        LossM Pt.M (stageMeas ν lab S) E (okRel I P ν hνM hνC lab S (Pt.Rc.R hna Pt.Bst) hd s
          (Sat14Rel.radF I.G P hd) cW Cz h fun i => (Pt.PB i).gl) Gs bud := by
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
  have hcW : 0 < cW := by
    obtain ⟨h, ⟨R⟩⟩ := hev.exists
    exact R.hcpos
  obtain ⟨h₀, j₀, hgb⟩ := hΦg _ _ _ _ _ hΦ
  refine ⟨Pt, pidx, δ, cW, Nk, hcW, g5, hPc, K, hd, Sat15Rel.CzMin
    (Module.finrank ℝ I.G.V.K - s) K.d Ti.C₀ CS₀ Cl₀ ‖Sat6RelRankOne.formCLM (omK I.G hd)‖, Gs,
    fun ω hω => hRad K hd (by omega) ω
    (hGsT hω), ((hev.and (Sat14Rel.eventually_rowNum hC₀K
    (hCy.trans (le_max_left Cy Cy₂)))).and (eventually_ge_atTop h₀)).mono ?_⟩
  rintro h ⟨⟨⟨R⟩, hnum⟩, hh₀⟩
  exact toStageW I Fm P ν hνM hνC lab hL S hS E K Irt lamI lamJ γ bud h s εb εI Cret lamB Cm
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
      hGP (hgb h hh₀) hDec
      (hSrc Ti.Hc Ti.Kc Ti.hcorr)

end RelStageW

end Sat22
end RationalBilliards
