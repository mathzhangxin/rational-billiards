/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec10_Mixed.VectorAtVisits
import RationalBilliards.Sec07_Leaves.GenuineCentresBorel
import RationalBilliards.Sec08_Matching.RayLawAtLifts

/-!
# The transport by the deck group at every lift of almost every source

Paper, tex 2186–2192, 2543–2558, 2675–2705.

`DeckAt` (what the scale law uses at a centre) is a conclusion of a Borel condition `deckSet` that
holds at almost every centre of almost every label (`ae_deckSet`), so it holds at every lift of
almost every source of the stage (`ae_deckAt`).
-/

open MeasureTheory Set Filter Matrix ProbabilityTheory
open scoped ENNReal NNReal MatrixGroups Topology

namespace RationalBilliards
namespace Sat17Disc

open Dynamics Moduli Thm18 Thm18.StratumInputs Meas77 StageForecastV3 StageChartsV2 WitnessLimits
open Thm18.CanonData Thm18.GeomCoords Thm18.Stage717 Thm18.MixedLine SheetInputs Sat10Geom
  Sat8Limit Sat16Disc StratumDisc2 LabelNullMeas JointDis StratumCharts

section Weight

variable {Ω M : Type*} [MeasurableSpace Ω] [TopologicalSpace M] [SecondCountableTopology M]
  [MeasurableSpace M] [BorelSpace M]

/-- "the first family is a finite multiple of the second" is a measurable condition when the
second integrates a positive weight -/
theorem measurableSet_smul_eq_weight {a b : Ω → Measure M} (ha : Measurable a) (hb : Measurable b)
    {w : M → ℝ≥0∞} (hw : Measurable w) (hw0 : ∀ x, w x ≠ 0) (hwt : ∀ x, w x ≠ ∞)
    (hfin : ∀ q, ∫⁻ x, w x ∂(b q) ≠ ∞) :
    MeasurableSet {q | ∃ c : ℝ≥0∞, c ≠ ⊤ ∧ a q = c • b q} := by
  have hinv : ∀ ν : Measure M, (ν.withDensity w).withDensity w⁻¹ = ν := fun ν => by
    rw [← withDensity_mul _ hw hw.inv]
    have : w * w⁻¹ = 1 := funext fun x => by
      simp [ENNReal.mul_inv_cancel (hw0 x) (hwt x)]
    rw [this, withDensity_one]
  have he : {q | ∃ c : ℝ≥0∞, c ≠ ⊤ ∧ a q = c • b q} =
      {q | ∃ c : ℝ≥0∞, c ≠ ⊤ ∧ (a q).withDensity w = c • (b q).withDensity w} := by
    ext q
    refine exists_congr fun c => and_congr_right fun _ => ⟨fun h => ?_, fun h => ?_⟩
    · rw [h, withDensity_smul_measure]
    · rw [← hinv (a q), h, withDensity_smul_measure, hinv]
  have hm : ∀ {a : Ω → Measure M}, Measurable a → ∀ s, MeasurableSet s →
      Measurable fun q => (a q).withDensity w s := fun {a} ha s hs => by
    have : (fun q => (a q).withDensity w s) = fun q => ∫⁻ x, s.indicator w x ∂(a q) := by
      funext q
      rw [withDensity_apply _ hs, lintegral_indicator hs]
    rw [this]
    exact (Measure.measurable_lintegral (hw.indicator hs)).comp ha
  rw [he]
  refine measurableSet_smul_eq (C := piBasis M) (countable_piBasis M) (isPiSystem_piBasis M)
    (measurableSpace_eq_generateFrom_piBasis M) (B := fun _ => univ) (iUnion_const _)
    (fun s hs _ => ?_) (fun s hs _ => ?_) (fun _ => hm ha _ MeasurableSet.univ)
    (fun _ => hm hb _ MeasurableSet.univ) fun q _ => ?_
  · simpa using hm ha s (isOpen_of_mem_piBasis M hs).measurableSet
  · simpa using hm hb s (isOpen_of_mem_piBasis M hs).measurableSet
  · rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]; exact hfin q

end Weight

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)} {𝔐 : SurfaceModel g κ A}
  {I : StratumInputs 𝔐 μ} {dw dq : ℕ}

/-- every leaf integrates the weight of the counting lift -/
lemma lintegral_wJ_lcJ_le {B : Type} [MeasurableSpace B] [MeasurableSpace.CountablyGenerated B]
    [MeasurableEq B] {qc : I.G.Mt → B} (I7 : Sec7Inputs I.G) (hqc : Measurable qc)
    (η : Measure (unitAreaLocus A)) (b : B) : ∫⁻ x, wJ I I7 x ∂(lcJ I I7 hqc η b) ≤ 1 := by
  by_cases h : Nonempty I.G.Mt
  · have := I7.standardBorel
    have e : lcJ I I7 hqc η b = leafK (measurable_lift I7) (measurable_wJ I7) hqc (η, b) := by
      simp only [lcJ, lcJK, h, ↓reduceDIte]
    rw [e]
    by_cases hp : (η, b) ∈ badSet (measurable_lift I7) (measurable_wJ I7) hqc
    · rw [leafK_apply_of_bad _ _ _ hp, lintegral_zero_measure]; exact zero_le
    · have h1 := cK_eq_withDensity_leafK _ _ _ (wJ_ne_zero I7) (wJ_ne_top I7) hp
      have h2 : cK (measurable_lift I7) (measurable_wJ I7) hqc (η, b) univ = 1 := measure_univ
      rw [h1, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at h2
      exact h2.le
  · have : IsEmpty I.G.Mt := not_nonempty_iff.1 h
    rw [Measure.eq_zero_of_isEmpty (lcJ I I7 hqc η b), lintegral_zero_measure]
    exact zero_le

section Set

variable {Pf : I.G.Mt → Matrix (Fin I.G.V.dV) (Fin I.G.V.dV) ℝ}
  {lab : unitAreaLocus A → Measure (unitAreaLocus A)} {φ : (Fin (dw + 1) → ℝ) → ℝ≥0∞}
  [MeasurableSpace.CountablyGenerated (I.G.Cmp × (Fin I.G.V.dV → ℝ))]
  [MeasurableEq (I.G.Cmp × (Fin I.G.V.dV → ℝ))]

omit [MeasurableSpace.CountablyGenerated (I.G.Cmp × (Fin I.G.V.dV → ℝ))]
  [MeasurableEq (I.G.Cmp × (Fin I.G.V.dV → ℝ))] in
/-- the frames are jointly measurable in label and centre -/
lemma measurable_Mw_param {L : Type*} [MeasurableSpace L] (P : CaseParam.PCoord I L dw dq) :
    Measurable fun x : L × I.G.Mt => Mw (P.D x.1) x.2 := by
  refine Measurable.of_eval_matrix _ fun i k => ?_
  refine Fin.cases ?_ (fun k => ?_) k
  · exact (measurable_pi_apply i).comp
      (measurable_snd.comp (I.G.dev_cont.measurable.comp measurable_snd))
  · exact P.measurable_A.eval_matrix

variable (I) in
/-- the leaves at the lift `δ q` are those at `q` moved by `δ`, up to a finite factor, and are not
zero -/
def leafAt (I7 : Sec7Inputs I.G) (hPm : Measurable Pf)
    (lab : unitAreaLocus A → Measure (unitAreaLocus A)) (δ : I.G.Γ) : Set I.G.Mt :=
  {q | (∃ c : ℝ≥0∞, c ≠ ⊤ ∧ (lcJ I I7 (measurable_qcP hPm) (lab (I.G.pr q))
      (qcP Pf (δ • q))).map (fun x => δ⁻¹ • x) =
      c • lcJ I I7 (measurable_qcP hPm) (lab (I.G.pr q)) (qcP Pf q)) ∧
    lcJ I I7 (measurable_qcP hPm) (lab (I.G.pr q)) (qcP Pf (δ • q)) univ ≠ 0}

lemma measurableSet_leafAt (I7 : Sec7Inputs I.G) (hPm : Measurable Pf) (hlab : Measurable lab)
    (δ : I.G.Γ) : MeasurableSet (leafAt I I7 hPm lab δ) := by
  have hqm := measurable_qcP hPm
  have h1 : Measurable fun q : I.G.Mt => lcJ I I7 hqm (lab (I.G.pr q)) (qcP Pf (δ • q)) :=
    (measurable_lcJ I7 hqm).comp ((hlab.comp I.G.pr_cont.measurable).prodMk
      (hqm.comp (I.G.deck_cont δ).measurable))
  have h2 := measurableSet_smul_eq_weight
    ((Measure.measurable_map _ (I.G.deck_cont δ⁻¹).measurable).comp h1)
    (measurable_lcJ_lab I7 hqm hlab) (measurable_wJ I7) (wJ_ne_zero I7) (wJ_ne_top I7) (fun q =>
      ne_top_of_le_ne_top ENNReal.one_ne_top (lintegral_wJ_lcJ_le I7 hqm _ _))
  simp only [Function.comp_def] at h2
  exact h2.inter (((Measure.measurable_coe MeasurableSet.univ).comp h1)
    (measurableSet_singleton 0).compl)

variable (I) in
/-- the frames at the lift `δ q` are compatible with those at `q` (tex 2543–2551) -/
def frameAt (P : CaseParam.PCoord I (Measure (unitAreaLocus A)) dw dq)
    (lab : unitAreaLocus A → Measure (unitAreaLocus A)) (δ : I.G.Γ) : Set I.G.Mt :=
  {q | (∀ k : Fin (dw + 1), I.G.ρ δ (Mw (P.D (lab (I.G.pr q))) (Z0 I q) *ᵥ Pi.single k 1) ∈
      LinearMap.range (Mw (P.D (lab (I.G.pr q))) (Z0 I (δ • q))).mulVecLin) ∧
    I.G.ρ δ ((P.D (lab (I.G.pr q))).e (Z0 I q)) ∈ LinearMap.range
      (MixedCase.snocCol (Mw (P.D (lab (I.G.pr q))) (Z0 I (δ • q)))
        ((P.D (lab (I.G.pr q))).e (Z0 I (δ • q)))).mulVecLin ∧
    I.G.ρ δ ((P.D (lab (I.G.pr q))).e (Z0 I q)) ∉
      LinearMap.range (Mw (P.D (lab (I.G.pr q))) (Z0 I (δ • q))).mulVecLin}

omit [MeasurableSpace.CountablyGenerated (I.G.Cmp × (Fin I.G.V.dV → ℝ))]
  [MeasurableEq (I.G.Cmp × (Fin I.G.V.dV → ℝ))] in
lemma measurableSet_frameAt (P : CaseParam.PCoord I (Measure (unitAreaLocus A)) dw dq)
    (hlab : Measurable lab) (δ : I.G.Γ) : MeasurableSet (frameAt I P lab δ) := by
  have hρ : Continuous fun v => I.G.ρ δ v :=
    (I.G.ρ δ).toLinearMap.continuous_of_finiteDimensional
  have g1 : Measurable fun q : I.G.Mt => (lab (I.G.pr q), Z0 I q) :=
    (hlab.comp I.G.pr_cont.measurable).prodMk measurable_Z0
  have g2 : Measurable fun q : I.G.Mt => (lab (I.G.pr q), Z0 I (δ • q)) :=
    (hlab.comp I.G.pr_cont.measurable).prodMk
      (measurable_Z0.comp (I.G.deck_cont δ).measurable)
  have m1 := (measurable_Mw_param P).comp g1
  have m2 := (measurable_Mw_param P).comp g2
  have e1 := P.measurable_e.comp g1
  have e2 := P.measurable_e.comp g2
  have hs : Measurable fun q : I.G.Mt => MixedCase.snocCol
      (Mw (P.D (lab (I.G.pr q))) (Z0 I (δ • q))) ((P.D (lab (I.G.pr q))).e (Z0 I (δ • q))) := by
    refine Measurable.of_eval_matrix _ fun i j => ?_
    refine Fin.lastCases ?_ (fun j => ?_) j
    · simp only [MixedCase.snocCol_last]
      exact (measurable_pi_apply i).comp e2
    · simp only [MixedCase.snocCol_castSucc]
      exact m2.eval_matrix
  have he := hρ.measurable.comp e1
  have a1 : MeasurableSet {q : I.G.Mt | ∀ k : Fin (dw + 1),
      I.G.ρ δ (Mw (P.D (lab (I.G.pr q))) (Z0 I q) *ᵥ Pi.single k 1) ∈
        LinearMap.range (Mw (P.D (lab (I.G.pr q))) (Z0 I (δ • q))).mulVecLin} := by
    have e : {q : I.G.Mt | ∀ k : Fin (dw + 1),
        I.G.ρ δ (Mw (P.D (lab (I.G.pr q))) (Z0 I q) *ᵥ Pi.single k 1) ∈
          LinearMap.range (Mw (P.D (lab (I.G.pr q))) (Z0 I (δ • q))).mulVecLin} =
        ⋂ k : Fin (dw + 1), (fun q : I.G.Mt =>
          (I.G.ρ δ (Mw (P.D (lab (I.G.pr q))) (Z0 I q) *ᵥ Pi.single k 1),
            Mw (P.D (lab (I.G.pr q))) (Z0 I (δ • q)))) ⁻¹'
          {x | x.1 ∈ LinearMap.range x.2.mulVecLin} := by
      ext q; simp only [mem_ofPred_eq, mem_iInter, mem_preimage]
    rw [e]
    refine MeasurableSet.iInter fun k => Sat12Mix.measurableSet_mem_range.preimage ?_
    exact (hρ.measurable.comp (CoordData.measurable_mulVec_gen m1 measurable_const)).prodMk m2
  exact a1.inter ((Sat12Mix.measurableSet_mem_range.preimage (he.prodMk hs)).inter
    (Sat12Mix.measurableSet_mem_range.preimage (he.prodMk m2)).compl)

variable (I) in
/-- the Borel condition behind `DeckAt` -/
noncomputable def deckSet (P : CaseParam.PCoord I (Measure (unitAreaLocus A)) dw dq)
    (I7 : Sec7Inputs I.G) (hPm : Measurable Pf)
    (lab : unitAreaLocus A → Measure (unitAreaLocus A))
    (φ : (Fin (dw + 1) → ℝ) → ℝ≥0∞) : Set I.G.Mt :=
  ⋂ δ : I.G.Γ, ((fun q => δ • q) ⁻¹' cenSet P Pf lab φ (lcJ I I7 (measurable_qcP hPm))) ∩
    (leafAt I I7 hPm lab δ ∩ frameAt I P lab δ)

theorem deckAt_of_mem {P : CaseParam.PCoord I (Measure (unitAreaLocus A)) dw dq}
    {I7 : Sec7Inputs I.G} {hPm : Measurable Pf} {q : I.G.Mt} (h : q ∈ deckSet I P I7 hPm lab φ)
    (hQK : ∀ v, (P.D (lab (I.G.pr q))).ιQ *ᵥ v ∈ I.G.V.K) :
    DeckAt Pf P.D lab φ (lcJ I I7 (measurable_qcP hPm)) q := by
  have h' := fun δ => mem_iInter.1 h δ
  refine ⟨fun δ => (h' δ).1.1, fun δ => ?_, hQK, fun δ u => ?_, fun δ => ?_⟩
  · obtain ⟨⟨c, hc, he⟩, h0⟩ := (h' δ).2.1
    have e : lcJ I I7 (measurable_qcP hPm) (lab (I.G.pr q)) (qcP Pf (δ • q)) =
        c • (lcJ I I7 (measurable_qcP hPm) (lab (I.G.pr q)) (qcP Pf q)).map fun x => δ • x := by
      have h1 := congrArg (Measure.map fun x => δ • x) he
      rw [Measure.map_map (I.G.deck_cont δ).measurable (I.G.deck_cont δ⁻¹).measurable,
        show ((fun x : I.G.Mt => δ • x) ∘ fun x => δ⁻¹ • x) = id from
          funext fun x => smul_inv_smul δ x, Measure.map_id,
        Measure.map_smul _ (I.G.deck_cont δ).measurable.aemeasurable] at h1
      exact h1
    refine ⟨c, fun hc0 => h0 ?_, hc, e⟩
    rw [e, hc0, zero_smul]; rfl
  · have h1 := (h' δ).2.2.1
    set M := Mw (P.D (lab (I.G.pr q))) (Z0 I q)
    have h2 : I.G.ρ δ (M *ᵥ u) = ∑ k, u k • I.G.ρ δ (M *ᵥ Pi.single k 1) := by
      conv_lhs => rw [pi_eq_sum_univ' u]
      rw [mulVec_sum, map_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [mulVec_smul, map_smul]
    have h3 : I.G.ρ δ (M *ᵥ u) ∈
        LinearMap.range (Mw (P.D (lab (I.G.pr q))) (Z0 I (δ • q))).mulVecLin := by
      rw [h2]
      exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (h1 k)
    obtain ⟨u', hu'⟩ := h3
    exact ⟨u', hu'.symm⟩
  · obtain ⟨c, hc⟩ := (h' δ).2.2.2.1
    have h2 := (h' δ).2.2.2.2
    rw [mulVecLin_apply, CD2.snocCol_mulVec] at hc
    refine ⟨c (Fin.last _), fun h0 => h2 ?_, fun k => c k.castSucc, by rw [← hc, add_comm]⟩
    rw [h0, zero_smul, add_zero] at hc
    exact ⟨_, hc⟩

theorem measurableSet_deckSet (P : CaseParam.PCoord I (Measure (unitAreaLocus A)) dw dq)
    (I7 : Sec7Inputs I.G) (GD : GeomData I) (hlab : Measurable lab) (hPm : Measurable Pf)
    (hφ : Measurable φ) : MeasurableSet (deckSet I P I7 hPm lab φ) :=
  MeasurableSet.iInter fun δ =>
    ((measurableSet_cenSet P I7 GD hlab hPm hφ).preimage (I.G.deck_cont δ).measurable).inter
      ((measurableSet_leafAt I7 hPm hlab δ).inter (measurableSet_frameAt P hlab δ))

/-- **`deckSet` holds at almost every centre of almost every label of the stage** -/
theorem ae_deckSet (P : CaseParam.PCoord I (Measure (unitAreaLocus A)) dw dq)
    (I7 : Sec7Inputs I.G) (GD : GeomData I) (hdeck : I.G.DeckPermutesComponents)
    (hPm : Measurable Pf) (hPc : ∀ q q', I.G.comp q = I.G.comp q' → Pf q = Pf q')
    {ν : Measure (unitAreaLocus A)} (hL : LabelData ν lab) {S : Set (Measure (unitAreaLocus A))}
    (hP : ∀ᵐ x ∂ν, IsProbabilityMeasure (lab x))
    (hc : ∀ᵐ z ∂ν, lab z ∈ S → ∀ᵐ q ∂(I.G.lift (lab z)), I.G.comp q ∈ I.G.completeC)
    (h3 : ∀ᵐ z ∂ν, lab z ∈ S → Nonempty (Sat6L717.In717StageIn3 Pf P.D lab (lab z) φ))
    (hcen : ∀ᵐ z ∂ν, lab z ∈ S → ∀ᵐ q ∂(I.G.lift (lab z)),
      q ∈ cenSet P Pf lab φ (lcJ I I7 (measurable_qcP hPm))) :
    ∀ᵐ z ∂ν, lab z ∈ S → ∀ᵐ q ∂(I.G.lift (lab z)), q ∈ deckSet I P I7 hPm lab φ := by
  filter_upwards [hP, hc, h3, hcen, hL.atom] with z a1 a2 a3 a4 a5 hz
  obtain ⟨H⟩ := a3 hz
  have hqm := measurable_qcP hPm
  have hmv : ∀ δ : I.G.Γ, ∀ {p : I.G.Mt → Prop}, (∀ᵐ q ∂(I.G.lift (lab z)), p q) →
      ∀ᵐ q ∂(I.G.lift (lab z)), p (δ • q) := fun δ p h => by
    rw [← map_lift_deckEquiv (lab z) δ] at h
    exact ae_of_ae_map (deckEquiv I δ).measurable.aemeasurable h
  have hall : ∀ δ : I.G.Γ, ∀ᵐ q ∂(I.G.lift (lab z)), q ∈ (fun q => δ • q) ⁻¹'
      cenSet P Pf lab φ (lcJ I I7 hqm) ∩ (leafAt I I7 hPm lab δ ∩ frameAt I P lab δ) := by
    intro δ
    have hlf := MixedLeaf.ae_hleaf_qcP I7 GD hdeck hPm hPc (lab z) (lab z) δ 0
      (by simp only [SL2.aSL_zero, one_smul]; exact Measure.map_id) (a2 hz) H.hPidem H.hPeq
    filter_upwards [hmv δ (a4 hz), hlf, H.hG, hmv δ H.hG, H.hW δ, H.he δ,
      ae_lift_lab_eq I.G lab a5, CaseMeas.ae_leaf_ne_zero
        (isFiberDisintegration_lcJ I7 hqm (lab z))] with q b1 b2 b3 b4 b5 b6 b7 b8
    obtain ⟨r, hr0, hr, he⟩ := b2
    simp only [SL2.aSL_zero, one_smul] at he
    refine ⟨b1, ⟨⟨r, hr, ?_⟩, ?_⟩, ?_, ?_, ?_⟩
    · rw [b7, he, Measure.map_smul _ (I.G.deck_cont δ⁻¹).measurable.aemeasurable,
        Measure.map_map (I.G.deck_cont δ⁻¹).measurable
        (I.G.deck_cont δ).measurable, show ((fun x : I.G.Mt => δ⁻¹ • x) ∘ fun x => δ • x) = id from
          funext fun x => inv_smul_smul δ x, Measure.map_id]
    · rw [b7, he, smul_apply, Measure.map_apply (I.G.deck_cont δ).measurable
        MeasurableSet.univ, preimage_univ, smul_eq_mul]
      exact mul_ne_zero hr0 fun h => b8 (Measure.measure_univ_eq_zero.1 h)
    all_goals
      rw [b7]
    · intro k
      obtain ⟨u', hu'⟩ := b5 (Pi.single k 1)
      rw [Mw_eq_of_comp _ b3.1.comp_Zs, Mw_eq_of_comp _ b4.1.comp_Zs] at hu'
      exact ⟨u', hu'.symm⟩
    · obtain ⟨a, ha, ue, he⟩ := b6
      rw [Mw_eq_of_comp _ b4.1.comp_Zs, (P.D (lab z)).const_e _ _ b3.1.comp_Zs,
        (P.D (lab z)).const_e _ _ b4.1.comp_Zs] at he
      refine ⟨Fin.snoc (α := fun _ => ℝ) ue a, ?_⟩
      rw [mulVecLin_apply, CD2.snocCol_mulVec, he]
      simp only [Fin.snoc_castSucc, Fin.snoc_last]
      rw [add_comm]
    · obtain ⟨a, ha, ue, he⟩ := b6
      rw [Mw_eq_of_comp _ b4.1.comp_Zs, (P.D (lab z)).const_e _ _ b3.1.comp_Zs,
        (P.D (lab z)).const_e _ _ b4.1.comp_Zs] at he
      rintro ⟨v, hv⟩
      rw [mulVecLin_apply, he] at hv
      have h1 : (P.D (lab z)).Z (Z0 I (δ • q)) *ᵥ cz a 0 (ue - v) = 0 := by
        rw [Z_cz, mulVec_zero, add_zero, mulVec_sub, hv]; abel
      have h2 := (P.D (lab z)).Lm_Z_mulVec b4.1.2.1 (cz a 0 (ue - v))
      rw [h1, mulVec_zero] at h2
      exact ha (congrFun h2.symm (Sum.inr (Sum.inl ())))
  filter_upwards [ae_all_iff.2 hall] with q hq
  exact mem_iInter.2 hq

end Set

end Sat17Disc
end RationalBilliards
