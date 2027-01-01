/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec07_Leaves.JointLeavesIndex
import RationalBilliards.Sec07_Leaves.EnlargedMeasuresNullSets
import RationalBilliards.Sec07_Leaves.L717_NegativeStage

/-!
# The coordinates (7.7) and the data of Lemma 7.17 at the discrete stages

The larger cosets, the coordinates and the measures `Θ` of tex 2662–2707, and the facts that Lemma
7.17 (tex 2708–2826) uses, at a positive stage (`rayFacts_pos`) and at a negative stage
(`rayFacts_neg`), with the orthonormal frame of the stage plane itself.
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups Matrix CompactlySupported BoundedContinuousFunction

set_option linter.unusedSectionVars false

namespace RationalBilliards
namespace Sat13Disc

open Dynamics Moduli Thm18 StratumInputs StratumInputs.CoordData CanonStage CanonData GeomCoords
open FlatGr CanonFr CanonStageData CaseQFree CD2 CanonPlanes
open LabelMeas hiding GPar
open StratumCharts StratumDisc2
open Glue18 Meas77 RaysV3 Stage717 GeomIn717 Thm18.Sheets717Atlas Sheets717
open Thm18.Sat6L717 SheetInputs

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {𝔐 : SurfaceModel g κ A} {μ : Measure (unitAreaLocus A)}
  {I : StratumInputs 𝔐 μ} {dw dq : ℕ}

/-! ### Joint measurability in the parameter and the center -/

section Param

variable {Λ : Type*} [MeasurableSpace Λ] (P : CaseParam.PCoord I Λ dw dq)

lemma measurable_cOf_param : Measurable fun x : Λ × I.G.Mt => cOf (P.D x.1) x.2 := by
  have h0 : Measurable fun x : Λ × I.G.Mt => (x.1, Z0 I x.2) :=
    measurable_fst.prodMk (measurable_Z0.comp measurable_snd)
  have h1 := P.measurable_Lm.comp h0
  simp only [Function.comp_def] at h1
  have h2 : Measurable fun x : Λ × I.G.Mt => (I.G.dev (Z0 I x.2)).1 :=
    measurable_fst.comp (I.G.dev_cont.measurable.comp (measurable_Z0.comp measurable_snd))
  simp only [cOf]
  exact StratumInputs.CoordData.measurable_mulVec_gen h1 h2

lemma measurable_coordsN_param : Measurable fun x : Λ × I.G.Mt => coordsN (P.D x.1) x.2 := by
  have hc := measurable_cOf_param P
  refine (((measurable_nrm.comp measurable_snd).neg).prodMk ((measurable_pi_apply _).comp hc
    |>.prodMk (measurable_pi_iff.2 fun k => (measurable_pi_apply _).comp hc))).prodMk ?_
  refine measurable_pi_iff.2 fun k => ?_
  refine Fin.cases ?_ (fun k => ?_) k
  · exact (measurable_pi_apply (Sum.inl (Sum.inl ()))).comp hc
  · exact (measurable_pi_apply (Sum.inl (Sum.inr k))).comp hc

lemma measurable_Zs_param (GD : GeomData I) :
    Measurable fun x : Λ × I.G.Mt => Zs (P.D x.1) x.2 := by
  have h0 : Measurable fun x : Λ × I.G.Mt => (x.1, Z0 I x.2) :=
    measurable_fst.prodMk (measurable_Z0.comp measurable_snd)
  have h : Measurable fun x : Λ × I.G.Mt =>
      (Z0 I x.2, -((P.D x.1).Z (Z0 I x.2) *ᵥ
        ((P.D x.1).Lm (Z0 I x.2) *ᵥ (I.G.dev (Z0 I x.2)).1))) :=
    (measurable_Z0.comp measurable_snd).prodMk
      (StratumInputs.CoordData.measurable_mulVec_gen (P.measurable_Z.comp h0)
        (measurable_cOf_param P)).neg
  exact (measurable_shift GD).comp h

/-- the coordinates (7.7) are jointly measurable in the parameter, the center and the point -/
lemma measurable_PsiN_param (GD : GeomData I) :
    Measurable fun x : (Λ × I.G.Mt) × ((ℝ × ℝ × (Fin dq → ℝ)) × (Fin (dw + 1) → ℝ)) =>
      PsiN (P.D x.1.1) x.1.2 x.2 := by
  have hcz : Measurable fun x : (Λ × I.G.Mt) × ((ℝ × ℝ × (Fin dq → ℝ)) × (Fin (dw + 1) → ℝ)) =>
      (cz x.2.1.2.1 x.2.1.2.2 x.2.2 : StratumInputs.IZ dw dq → ℝ) := by
    refine measurable_pi_iff.2 fun j => ?_
    rcases j with (u | k) | (u | k)
    · exact (measurable_pi_apply 0).comp (measurable_snd.comp measurable_snd)
    · exact (measurable_pi_apply k.succ).comp (measurable_snd.comp measurable_snd)
    · exact measurable_fst.comp (measurable_snd.comp (measurable_fst.comp measurable_snd))
    · exact (measurable_pi_apply k).comp
        (measurable_snd.comp (measurable_snd.comp (measurable_fst.comp measurable_snd)))
  have hZs : Measurable fun x : (Λ × I.G.Mt) ×
      ((ℝ × ℝ × (Fin dq → ℝ)) × (Fin (dw + 1) → ℝ)) => Zs (P.D x.1.1) x.1.2 :=
    (measurable_Zs_param P GD).comp measurable_fst
  have hT := StratumInputs.CoordData.measurable_mulVec_gen
    (P.measurable_Z.comp ((measurable_fst.comp measurable_fst).prodMk hZs)) hcz
  have hs := (measurable_shift GD).comp (hZs.prodMk hT)
  exact I.G.act_cont.measurable.comp
    ((SL2.continuous_aSL.measurable.comp
      (measurable_fst.comp (measurable_fst.comp measurable_snd))).prodMk hs)

/-- the centred coordinates (7.8) are jointly measurable in the parameter, the center and the
point -/
lemma measurable_PsiC_param (GD : GeomData I) :
    Measurable fun x : (Λ × I.G.Mt) × ((ℝ × ℝ × (Fin dq → ℝ)) × (Fin (dw + 1) → ℝ)) =>
      PsiC (P.D x.1.1) x.1.2 x.2 := by
  have h0 : Measurable fun x : (Λ × I.G.Mt) ×
      ((ℝ × ℝ × (Fin dq → ℝ)) × (Fin (dw + 1) → ℝ)) => coordsN (P.D x.1.1) x.1.2 :=
    (measurable_coordsN_param P).comp measurable_fst
  have h1 : Measurable fun x : (Λ × I.G.Mt) ×
      ((ℝ × ℝ × (Fin dq → ℝ)) × (Fin (dw + 1) → ℝ)) => x.2 := measurable_snd
  have h3 : Measurable fun x : (Λ × I.G.Mt) ×
      ((ℝ × ℝ × (Fin dq → ℝ)) × (Fin (dw + 1) → ℝ)) => x.1 := measurable_fst
  have h2 := measurable_recenter h0 h1
  have h := (measurable_PsiN_param P GD).comp (h3.prodMk h2)
  simp only [Function.comp_def] at h
  simp only [PsiC]
  exact h

private lemma measurable_Ωfp : Measurable fun q : (Fin I.G.V.dV → ℝ) × (Fin I.G.V.dV → ℝ) =>
    I.G.V.Ωf q.1 q.2 := by
  simp only [VModel.Ωf_apply]
  have h1 : Continuous fun q : (Fin I.G.V.dV → ℝ) × (Fin I.G.V.dV → ℝ) => I.G.V.absP q.1 :=
    I.G.V.absP.continuous_of_finiteDimensional.comp continuous_fst
  have h2 : Continuous fun q : (Fin I.G.V.dV → ℝ) × (Fin I.G.V.dV → ℝ) =>
      I.G.V.J *ᵥ I.G.V.absP q.2 :=
    ((Matrix.mulVecLin I.G.V.J).continuous_of_finiteDimensional.comp
      I.G.V.absP.continuous_of_finiteDimensional).comp continuous_snd
  exact (h1.dotProduct h2).measurable

/-- **the centers with the frame conditions form a measurable set, jointly in the parameter** -/
lemma measurableSet_nframe_param : MeasurableSet {x : Λ × I.G.Mt | NFrame (P.D x.1) x.2} := by
  have h0 : Measurable fun x : Λ × I.G.Mt => (x.1, Z0 I x.2) :=
    measurable_fst.prodMk (measurable_Z0.comp measurable_snd)
  have hZ := P.measurable_Z.comp h0
  have h1 : MeasurableSet {x : Λ × I.G.Mt | I.G.comp x.2 ∈ I.G.completeC} :=
    (I.G.measurable_comp.comp measurable_snd) I.G.measurableSet_completeC
  have h2 : MeasurableSet {x : Λ × I.G.Mt | (P.D x.1).Full (Z0 I x.2)} :=
    (measurableSet_singleton (0 : ℝ)).compl.preimage (measurable_matrix_det
      (measurable_matrix_mul (measurable_matrix_transpose hZ) hZ))
  have hf : ∀ i : StratumInputs.IZ dw dq, Measurable fun x : Λ × I.G.Mt =>
      I.G.V.Ωf ((P.D x.1).Z (Z0 I x.2) *ᵥ Pi.single i 1) (I.G.dev (Z0 I x.2)).2 := fun i => by
    have ha : Measurable fun x : Λ × I.G.Mt => (P.D x.1).Z (Z0 I x.2) *ᵥ Pi.single i 1 :=
      StratumInputs.CoordData.measurable_mulVec_gen hZ measurable_const
    have hb : Measurable fun x : Λ × I.G.Mt => (I.G.dev (Z0 I x.2)).2 :=
      measurable_snd.comp (I.G.dev_cont.measurable.comp (measurable_Z0.comp measurable_snd))
    have h := (measurable_Ωfp (I := I)).comp (ha.prodMk hb)
    simp only [Function.comp_def] at h
    exact h
  have e3 : {x : Λ × I.G.Mt | ∀ c, I.G.V.Ωf ((P.D x.1).Z (Z0 I x.2) *ᵥ c)
      (I.G.dev (Z0 I x.2)).2 = 0} =
      ⋂ i, {x : Λ × I.G.Mt | I.G.V.Ωf ((P.D x.1).Z (Z0 I x.2) *ᵥ Pi.single i 1)
        (I.G.dev (Z0 I x.2)).2 = 0} := by
    ext x
    simp only [mem_iInter, mem_ofPred_eq]
    refine ⟨fun h i => h _, fun h c => ?_⟩
    have e : ((I.G.V.Ωf.flip (I.G.dev (Z0 I x.2)).2) ∘ₗ
        ((P.D x.1).Z (Z0 I x.2)).mulVecLin) = 0 :=
      (Pi.basisFun ℝ (StratumInputs.IZ dw dq)).ext fun i => by
        simpa [Pi.basisFun_apply] using h i
    simpa using LinearMap.congr_fun e c
  have h3 : MeasurableSet {x : Λ × I.G.Mt | ∀ c, I.G.V.Ωf ((P.D x.1).Z (Z0 I x.2) *ᵥ c)
      (I.G.dev (Z0 I x.2)).2 = 0} := by
    rw [e3]
    exact MeasurableSet.iInter fun i => measurableSet_eq_fun (hf i) measurable_const
  exact h1.inter (h2.inter h3)

end Param

/-! ### One version of the measures `Θ` -/

section Version

variable {Pf : I.G.Mt → Matrix (Fin I.G.V.dV) (Fin I.G.V.dV) ℝ}
  {ν : Measure (unitAreaLocus A)} {lab : unitAreaLocus A → Measure (unitAreaLocus A)}
  {S : Set (Measure (unitAreaLocus A))} {φ : (Fin (dw + 1) → ℝ) → ℝ≥0∞}

/-- **One version of the measures `Θ` of the stage** (tex 2680–2705): for coordinate data jointly
Borel in the label and the center (`PCoord`), with the frame conditions at almost every center of
the labels of the stage. -/
theorem rayVersion (P : CaseParam.PCoord I (Measure (unitAreaLocus A)) dw dq)
    (I7 : Sec7Inputs I.G) (GD : GeomData I) (hνM : ν (μ.support)ᶜ = 0) (hL : LabelData ν lab)
    (hSm : MeasurableSet S) (hPm : Measurable Pf) (hφ : Measurable φ)
    (hF : ∀ᵐ z ∂ν, lab z ∈ S → ∀ᵐ p ∂(I.G.lift (lab z)), NFrame (P.D (lab z)) p) :
    haveI := countablyGenerated_idx GD; haveI := measurableEq_idx GD
    RayVersion ν lab S (ThetaM I.G φ (PsiCL P.D lab) (qcP Pf)
      (lcJ I I7 (measurable_qcP hPm)) lab) := by
  classical
  have := countablyGenerated_idx GD
  have := measurableEq_idx GD
  have := I7.standardBorel
  have := GD.stdCmp
  have hqm := measurable_qcP hPm
  have hLκ : AEMeasurable (fun z => I.G.lift (lab z)) ν :=
    ((measurable_lift I7).comp hL.meas).aemeasurable
  have hgl : Measurable fun q : I.G.Mt => (lab (I.G.pr q), q) :=
    (hL.meas.comp I.G.pr_cont.measurable).prodMk measurable_id
  set T : Set I.G.Mt := {q | NFrame (P.D (lab (I.G.pr q))) q} with hT
  have hTm : MeasurableSet T := (measurableSet_nframe_param P).preimage hgl
  have h1 : ∀ᵐ z ∂ν, lab z ∈ S → ∀ᵐ q ∂(I.G.lift (lab z)), q ∈ T := by
    filter_upwards [hL.atom, hF] with z hz h hzS
    filter_upwards [ae_lift_lab_eq I.G lab hz, h hzS] with q hq hq'
    simp only [hT, mem_ofPred_eq]
    rw [hq]
    exact hq'
  have h2 := ae_sec_of_ae_lift ν hνM hL hSm hLκ hTm h1
  by_cases hne : T.Nonempty
  swap
  · have h0 : T = ∅ := not_nonempty_iff_eq_empty.1 hne
    rw [h0] at h1 h2
    refine ⟨fun _ => 0, fun _ => inferInstance, fun f => by simp, ?_, ?_⟩
    · exact h1.mono fun z h hz => (h hz).mono fun q hq => absurd hq (notMem_empty _)
    · exact h2.mono fun x h hx => absurd (h hx) (notMem_empty _)
  obtain ⟨q₀, hq₀⟩ := hne
  set s : I.G.Mt → Measure (unitAreaLocus A) × I.G.Mt := fun q =>
    if q ∈ T then (lab (I.G.pr q), q) else (lab (I.G.pr q₀), q₀) with hs
  have hsm : Measurable s := Measurable.ite hTm hgl measurable_const
  have hsg : ∀ q, NFrame (P.D (s q).1) (s q).2 := fun q => by
    simp only [hs]
    split_ifs with h
    exacts [h, hq₀]
  have := isSFiniteKernel_lcJK I7 hqm
  have hgm : Measurable fun q : I.G.Mt => (lab (I.G.pr q), qcP Pf q) :=
    (hL.meas.comp I.G.pr_cont.measurable).prodMk hqm
  have hΨm : Measurable fun x : I.G.Mt × ((ℝ × ℝ × (Fin dq → ℝ)) × (Fin (dw + 1) → ℝ)) =>
      PsiC (P.D (s x.1).1) (s x.1).2 x.2 := by
    have h3 : Measurable fun x : I.G.Mt × ((ℝ × ℝ × (Fin dq → ℝ)) × (Fin (dw + 1) → ℝ)) =>
        (s x.1, x.2) := (hsm.comp measurable_fst).prodMk measurable_snd
    have h4 := (measurable_PsiC_param P GD).comp h3
    simp only [Function.comp_def] at h4
    exact h4
  have he : ∀ q ∈ T, ThetaM I.G φ (PsiCL P.D lab) (qcP Pf) (lcJ I I7 hqm) lab q =
      theta77 φ (PsiC (P.D (s q).1) (s q).2) (lcJ I I7 hqm (lab (I.G.pr q)) (qcP Pf q)) := by
    intro q hq
    simp only [hs, hq, ite_true]
    rfl
  exact ⟨fun q => theta77 φ (PsiC (P.D (s q).1) (s q).2)
      (lcJ I I7 hqm (lab (I.G.pr q)) (qcP Pf q)), fun q => inferInstance,
    fun f => ThetaMeas.measurable_integral_theta77 ((lcJK I I7 hqm).comap _ hgm)
      (fun q => PsiC (P.D (s q).1) (s q).2) hΨm (fun q => injective_PsiC (hsg q)) hφ f,
    h1.mono fun z h hz => (h hz).mono fun q hq => he q hq, h2.mono fun x h hx => he _ (h hx)⟩

end Version

/-! ### The subspace of the frame of `W` and the section hypothesis -/

section Frame

/-- **the subspace of the frame of `W`** at a component, in section coordinates: the frame `(y, A)`
of `W` (tex 2683: "`M ℝ^{dim W} = W`") read at the normalized component -/
noncomputable def Wfr (D : I.CoordData dw dq) (b : I.G.Cmp) :
    Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ) :=
  LinearMap.range (secInv I b * Mw D (Z0 I (I.G.Φ b 0))).mulVecLin

/-- the translations `tauW` act on every complete component by a constant translation along
`Wfr` -/
theorem tauW_Φ_fr (D : I.CoordData dw dq) {b : I.G.Cmp} (hb : b ∈ I.G.completeC) (i : ℕ) :
    ∃ a : (Fin (I.G.V.dV - 1) → ℝ) → (Fin (I.G.V.dV - 1) → ℝ), Measurable a ∧
      (∀ s, a s ∈ Wfr D b) ∧ (∀ s, ∀ v ∈ Wfr D b, a (s + v) = a s) ∧
      ∀ s, tauW D i (I.G.Φ b s) = I.G.Φ b (s + a s) := by
  set c := Real.exp (-nrm I (I.G.Φ b 0))
  set w := (secInv I b * Mw D (Z0 I (I.G.Φ b 0))) *ᵥ vd (dw + 1) i with hw
  have hwW : w ∈ Wfr D b := ⟨_, rfl⟩
  refine ⟨fun _ => c • w, measurable_const, fun _ => (Wfr D b).smul_mem c hwW, fun _ _ _ => rfl,
    fun s => ?_⟩
  obtain ⟨-, -, -, hd⟩ := I.G.sec_spec hb
  have hcs : I.G.comp (I.G.Φ b s) = I.G.comp (I.G.Φ b 0) := by
    rw [I.G.comp_Φ b hb, I.G.comp_Φ b hb]
  have hn : nrm I (I.G.Φ b s) = nrm I (I.G.Φ b 0) := by
    simp only [nrm, I.G.comp_fiber _ _ hcs]
  have hM : Mw D (Z0 I (I.G.Φ b s)) = Mw D (Z0 I (I.G.Φ b 0)) := by
    refine Mw_eq_of_comp D ?_
    rw [Z0, Z0, hn, comp_smul_eq hcs]
  have hb' : I.G.comp (I.G.Φ b s) = b := I.G.comp_Φ b hb s
  simp only [tauW, GeomCoords.shift]
  rw [hn, hM, hb', hd, hd, map_zero, add_zero, add_sub_cancel_left, Matrix.mulVec_add,
    Matrix.mulVec_smul, ← secMat_mulVec hb, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
    secInv_mul hb, Matrix.one_mulVec]

/-- **`Wfr` lies in the stage subspace where the `W` directions do**, for data read at the
normalized component (`hZ0`, D: `DposC_Z0`, `DnegC_Z0`) -/
theorem Wfr_le (D : I.CoordData dw dq) (hZ0 : ∀ q, D.A (Z0 I q) = D.A q) {p : I.G.Mt}
    (hp : I.G.comp p ∈ I.G.completeC) {Wb : Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)}
    (h : ∀ w : Ew dw, ∃ v ∈ Wb, I.G.secι (I.G.comp p) v =
      D.Z p *ᵥ StratumInputs.CoordData.cW (dq := dq) w) : Wfr D (I.G.comp p) ≤ Wb := by
  rintro _ ⟨v, rfl⟩
  set b := I.G.comp p with hb
  set q := I.G.Φ b 0 with hq
  have hcq : I.G.comp p = I.G.comp q := (I.G.comp_Φ b hp 0).symm
  have hZ : D.Z p = D.Z q := D.Z_eq_of_comp hcq
  obtain ⟨w, hw, he⟩ := h (Sum.elim (fun _ => v 0 * Real.exp (-nrm I q)) fun k => v k.succ)
  have e : Mw D (Z0 I q) *ᵥ v = I.G.secι b w := by
    rw [he, hZ, D.Z_cW, Mw_mulVec, hZ0, dev_Z0]
    simp only [Sum.elim_inl, Sum.elim_inr, smul_smul]
  have e2 : (secInv I b * Mw D (Z0 I q)).mulVecLin v = w := by
    rw [Matrix.mulVecLin_apply, ← Matrix.mulVec_mulVec, e, ← secMat_mulVec hp,
      Matrix.mulVec_mulVec, secInv_mul hp, Matrix.one_mulVec]
  rw [e2]
  exact hw

/-- rescale the coordinate of `y` -/
private def resc (r : ℝ) (c : StratumInputs.IZ dw dq → ℝ) : StratumInputs.IZ dw dq → ℝ :=
  Sum.elim (Sum.elim (fun _ => r * c (Sum.inl (Sum.inl ()))) fun k => c (Sum.inl (Sum.inr k)))
    fun j => c (Sum.inr j)

private lemma resc_inj {r : ℝ} (hr : r ≠ 0) {c c' : StratumInputs.IZ dw dq → ℝ}
    (h : resc r c = resc r c') : c = c' := by
  funext j
  rcases j with (u | k) | j
  · have := congrFun h (Sum.inl (Sum.inl u))
    simpa [resc, hr] using this
  · simpa [resc] using congrFun h (Sum.inl (Sum.inr k))
  · simpa [resc] using congrFun h (Sum.inr j)

/-- **the frames are common to the time orbit of a center** (`SlicePL.FrameConst`; tex 2675–2677),
for data read at the normalized component -/
theorem frameConst_of_Z0 (D : I.CoordData dw dq)
    (hZ0 : ∀ q, D.A (Z0 I q) = D.A q ∧ D.e (Z0 I q) = D.e q) {p : I.G.Mt} (hp : NFrame D p) :
    SlicePL.FrameConst D p := by
  intro t
  set q := Zs D p
  have hA : D.A (SL2.aSL t • q) = D.A q := by
    rw [← (hZ0 (SL2.aSL t • q)).1, Z0_aSL, (hZ0 q).1]
  have he : D.e (SL2.aSL t • q) = D.e q := by
    rw [← (hZ0 (SL2.aSL t • q)).2, Z0_aSL, (hZ0 q).2]
  have hy : (I.G.dev (SL2.aSL t • q)).2 = Real.exp (-t) • (I.G.dev q).2 := by rw [I.G.dev_aSL]
  have hZ : ∀ c, D.Z (SL2.aSL t • q) *ᵥ c = D.Z q *ᵥ resc (Real.exp (-t)) c := fun c => by
    rw [D.Z_mulVec, D.Z_mulVec, hA, he, hy, smul_smul]
    simp only [resc, Sum.elim_inl, Sum.elim_inr, mul_comm (Real.exp (-t))]
  have hr : ∀ c : StratumInputs.IZ dw dq → ℝ,
      resc (Real.exp (-t)) (resc (Real.exp t) c) = c := fun c => by
    funext j
    rcases j with (u | k) | j
    · simp [resc, ← mul_assoc, ← Real.exp_add]
    · simp [resc]
    · simp [resc]
  have hM : ∀ u, Mw D (SL2.aSL t • q) *ᵥ u =
      Mw D q *ᵥ Fin.cons (Real.exp (-t) * u 0) fun k => u k.succ := fun u => by
    rw [Mw_mulVec, Mw_mulVec, hA, hy, smul_smul]
    simp only [Fin.cons_zero, Fin.cons_succ, mul_comm (Real.exp (-t))]
  refine ⟨?_, fun c => ⟨resc (Real.exp t) c, by rw [hZ, hr]⟩, fun c => ⟨_, hZ c⟩,
    fun u => ⟨Fin.cons (Real.exp t * u 0) fun k => u k.succ, ?_⟩, fun u => ⟨_, hM u⟩⟩
  · rw [MixedLine714.full_iff_injective]
    intro c c' h
    have h' : D.Z q *ᵥ resc (Real.exp (-t)) c = D.Z q *ᵥ resc (Real.exp (-t)) c' := by
      rw [← hZ, ← hZ]; exact h
    exact resc_inj (Real.exp_pos _).ne' ((MixedLine714.full_iff_injective D q).1 hp.full_Zs h')
  · rw [hM]
    congr 1
    funext k
    refine Fin.cases ?_ (fun k => ?_) k
    · simp [← mul_assoc, ← Real.exp_add]
    · simp

/-- directness at a center from directness at its normalized center -/
theorem full_of_Z0 (D : I.CoordData dw dq)
    (hZ0 : ∀ q, D.A (Z0 I q) = D.A q ∧ D.e (Z0 I q) = D.e q) {p : I.G.Mt}
    (hp : D.Full (Z0 I p)) : D.Full p := by
  rw [MixedLine714.full_iff_injective] at hp ⊢
  have hy : (I.G.dev p).2 = Real.exp (nrm I p) • (I.G.dev (Z0 I p)).2 := by
    rw [dev_Z0, smul_smul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_smul]
  have hZ : ∀ c, D.Z p *ᵥ c = D.Z (Z0 I p) *ᵥ resc (Real.exp (nrm I p)) c := fun c => by
    rw [D.Z_mulVec, D.Z_mulVec, (hZ0 p).1, (hZ0 p).2, hy, smul_smul]
    simp only [resc, Sum.elim_inl, Sum.elim_inr, mul_comm (Real.exp (nrm I p))]
  intro c c' h
  refine resc_inj (Real.exp_pos (nrm I p)).ne' (hp ?_)
  change _ *ᵥ _ = _ *ᵥ _
  rw [← hZ, ← hZ]
  exact h

/-- **The section hypothesis passes to a family of subspaces which is smaller at almost every
center** (tex 2462–2466; flat volume along `W` is invariance along `W`). -/
theorem secAt_of_ae_le (I7 : Sec7Inputs I.G) {η : Measure (unitAreaLocus A)} [IsFiniteMeasure η]
    {Wf Wf' : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)} (hsec : I.SecAt Wf η)
    (hle : ∀ᵐ p ∂(I.G.lift η), I.G.comp p ∈ I.G.completeC → Wf' (I.G.comp p) ≤ Wf (I.G.comp p)) :
    I.SecAt Wf' η := by
  have := I7.standardBorel
  have := I7.measurableEq
  intro β κ₀ hβ h0
  obtain ⟨Mb, hMsub, hMm, hM0⟩ := exists_measurable_superset_of_null (ae_iff.1 hle)
  have hb0 : ∀ᵐ b ∂β, κ₀ b Mb = 0 := by
    have h1 := h0.measure_eq Mb hMm
    rw [hM0] at h1
    exact (lintegral_eq_zero_iff (h0.measurable_leaf _ hMm)).1 h1.symm
  filter_upwards [hb0, hsec β κ₀ hβ h0, Cover.ae_isLocallyFiniteMeasure_leaf I7 η h0]
    with b hbM hbsec hbloc hbc
  by_cases hκ0 : κ₀ b = 0
  · rw [Cover.secLeaf, hκ0, Measure.comap_zero]
    exact flatAlong_zero _
  have hfib := h0.fiber b {b}ᶜ (measurableSet_singleton b).compl (by simp)
  have hex : ∃ p, I.G.comp p = b ∧ p ∉ Mb := by
    by_contra hcon
    push Not at hcon
    apply hκ0
    have hsub : univ ⊆ Mb ∪ I.G.comp ⁻¹' ({b}ᶜ : Set _) := fun p _ => by
      by_cases hp : I.G.comp p = b
      · exact Or.inl (hcon p hp)
      · exact Or.inr (by simpa using hp)
    exact Measure.measure_univ_eq_zero.1 (measure_mono_null hsub (measure_union_null hbM hfib))
  obtain ⟨p₁, hp₁b, hp₁M⟩ := hex
  have hp₁ : I.G.comp p₁ ∈ I.G.completeC → Wf' (I.G.comp p₁) ≤ Wf (I.G.comp p₁) := by
    by_contra h
    exact hp₁M (hMsub h)
  have hl := hp₁ (hp₁b ▸ hbc)
  rw [hp₁b] at hl
  have : IsLocallyFiniteMeasure (I.G.secLeaf κ₀ b) := Cover.secLeaf_isLocallyFiniteMeasure I7 hbc
  exact flatAlong_of_map_add_eq _ _ fun v hv => (hbsec hbc).map_add_eq (hl hv)

end Frame

/-! ### The facts of the builder -/

section Facts

variable {Pf : I.G.Mt → Matrix (Fin I.G.V.dV) (Fin I.G.V.dV) ℝ}
  {ν : Measure (unitAreaLocus A)} {lab : unitAreaLocus A → Measure (unitAreaLocus A)}
  {S : Set (Measure (unitAreaLocus A))}

/-- **The coordinate facts of (7.7)** (`F77.Coord77`) for the subspace of the frame of `W` at
every complete component. -/
noncomputable def coord77Fr {D : Measure (unitAreaLocus A) → I.CoordData dw dq}
    (H : StageFrames ν lab S D Pf) (GD : GeomData I) (I7 : Sec7Inputs I.G) :
    F77.Coord77 I ν lab S (fun η => Wfr (D η)) (qcP Pf) (bump (dw + 1)) (PsiL D lab) where
  hφ := measurable_bump _
  hφ1 := lintegral_bump _
  hΨe := H.hΨe I7
  hΨc := H.hΨc I7
  hrange := H.hrange GD I7
  τ := fun η i => tauW (D η) i
  hτ := fun η i => measurable_tauW GD (D η) i
  hτqc := by
    filter_upwards [H.hF, H.hP] with z hF hP hS i
    filter_upwards [hF hS, hP hS] with x hx hxP
    exact hx.qcP_tauW H.hPc (hxP.1.trans hxP.2.symm) i
  hτΦ := Eventually.of_forall fun z _ i _ hb => tauW_Φ_fr (D (lab z)) hb i
  hτΨ := by
    filter_upwards [H.hF, H.ae_PsiL_eq] with z hF hE hS
    filter_upwards [hF hS, hE hS] with p hp he
    refine ⟨vd (dw + 1), denseRange_vd _, fun i e u => ?_⟩
    rw [he]
    exact hp.tauW_PsiN i e u

/-- **The facts of (7.7) and of Lemma 7.17 used by the discrete stage**: the projection family
(`hPm`, `hPc`), one version of the measures `Θ`, the coordinate facts for the uncentred coordinates
with the section hypothesis along the subspaces `Wc` they use, the slicing identity and the inputs
of Lemma 7.17 at almost every label of the stage.  It is a conclusion (`rayFacts_pos`,
`rayFacts_neg`), not an input. -/
structure RayFacts (I7 : Sec7Inputs I.G) (GD : GeomData I) (ν : Measure (unitAreaLocus A))
    (lab : unitAreaLocus A → Measure (unitAreaLocus A)) (S : Set (Measure (unitAreaLocus A)))
    (D : Measure (unitAreaLocus A) → I.CoordData dw dq)
    (Pf : I.G.Mt → Matrix (Fin I.G.V.dV) (Fin I.G.V.dV) ℝ) (hPm : Measurable Pf) where
  hPc : ∀ q q', I.G.comp q = I.G.comp q' → Pf q = Pf q'
  hV : haveI := countablyGenerated_idx GD; haveI := measurableEq_idx GD
    RayVersion ν lab S (ThetaM I.G (bump (dw + 1)) (PsiCL D lab) (qcP Pf)
      (lcJ I I7 (measurable_qcP hPm)) lab)
  Wc : Measure (unitAreaLocus A) → I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)
  hWc : ∀ᵐ z ∂ν, lab z ∈ S → I.SecAt (Wc (lab z)) (lab z)
  C77L : F77.Coord77 I ν lab S Wc (qcP Pf) (bump (dw + 1)) (PsiL D lab)
  hslSL : ∀ᵐ z ∂ν, lab z ∈ S →
    I.SliceLink (D (lab z)) (lab z) (qcP Pf) (lcOf I (qcP Pf) (lab z)) (bump (dw + 1)) (PsiL D lab)
  in717S3 : ∀ᵐ z ∂ν, lab z ∈ S → Nonempty (In717StageIn3 Pf D lab (lab z) (bump (dw + 1)))

/-- `RayFacts` from the frames of a stage. -/
noncomputable def rayFacts_of_frames {P : CaseParam.PCoord I (Measure (unitAreaLocus A)) dw dq}
    (I7 : Sec7Inputs I.G) (GD : GeomData I) (hνM : ν (μ.support)ᶜ = 0) (hL : LabelData ν lab)
    (hSm : MeasurableSet S) (H : StageFrames ν lab S P.D Pf)
    (hZ0 : ∀ η q, (P.D η).A (Z0 I q) = (P.D η).A q ∧ (P.D η).e (Z0 I q) = (P.D η).e q)
    {Wst : Measure (unitAreaLocus A) → I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)}
    (hsec : ∀ᵐ z ∂ν, lab z ∈ S → I.SecAt (Wst (lab z)) (lab z))
    (hlk : ∀ᵐ z ∂ν, lab z ∈ S → ∀ᵐ p ∂(I.G.lift (lab z)), I.G.comp p ∈ I.G.completeC →
      ∀ w : Ew dw, ∃ v ∈ Wst (lab z) (I.G.comp p),
        I.G.secι (I.G.comp p) v = (P.D (lab z)).Z p *ᵥ StratumInputs.CoordData.cW (dq := dq) w)
    (h3 : ∀ᵐ z ∂ν, lab z ∈ S → Nonempty (In717StageIn3 Pf P.D lab (lab z) (bump (dw + 1)))) :
    RayFacts I7 GD ν lab S P.D Pf H.hPm :=
  have hWc : ∀ᵐ z ∂ν, lab z ∈ S → I.SecAt (Wfr (P.D (lab z))) (lab z) := by
    filter_upwards [hsec, hlk, H.hfin] with z h1 h2 h4 hz
    have := h4 hz
    exact secAt_of_ae_le I7 (h1 hz) ((h2 hz).mono fun p hp hc => Wfr_le _ (fun q => (hZ0 _ q).1) hc
        (hp hc))
  { hPc := H.hPc
    hV := rayVersion P I7 GD hνM hL hSm H.hPm (measurable_bump _) H.hF
    Wc := fun η => Wfr (P.D η)
    hWc := hWc
    C77L := coord77Fr H GD I7
    hslSL := by
      have := measurableEq_idx GD
      have hc : ∀ᵐ z ∂ν, lab z ∈ S → ∀ᵐ q ∂(I.G.lift (lab z)), I.G.comp q ∈ I.G.completeC :=
        H.hF.mono fun z h hz => (h hz).mono fun q hq => hq.1
      filter_upwards [H.hF, H.hP, H.ae_PsiL_eq, H.hfin, hsec, hlk,
        (coord77Fr H GD I7).h77S I7 (measurable_qcP H.hPm) H.hfin hWc hc]
        with z h1 h2 h4 h5 h6 h7 h8 hz
      have := h5 hz
      have hc0 : I.G.lift (lab z) (I.G.comp ⁻¹' I.G.completeCᶜ) = 0 :=
        measure_mono_null (fun q hq => fun hN : NFrame (P.D (lab z)) q => hq hN.1)
          (ae_iff.1 (h1 hz))
      have hgd := (P.D (lab z)).ae_good_of_secAt (lab z) I7 (Wst (lab z)) (h6 hz) hc0 (by
        filter_upwards [h1 hz, h7 hz] with p hp hp' hc
        exact ⟨full_of_Z0 _ (hZ0 _) hp.2.1, hp' hc⟩)
      obtain ⟨β, hdis⟩ := I.lcOf_spec (I.exists_fiberDis I7 (lab z) (measurable_qcP H.hPm))
      have hconst : ∀ᵐ p ∂(I.G.lift (lab z)), SlicePL.FrameConst (P.D (lab z)) p :=
        (h1 hz).mono fun p hp => frameConst_of_Z0 _ (hZ0 _) hp
      exact MixedLine714.sliceLink_of_retained (P.D (lab z)) (lab z) hdis (bump (dw + 1))
        (PsiL P.D lab) (fun p => measurable_PsiL GD P.D lab p) (h8 hz)
        (SlicePL.sliceLink0_lcOf I7 GD (P.D (lab z)) (lab z) H.hPm
          ((h2 hz).mono fun p hp => hp.1) (h1 hz) hconst (bump (dw + 1)) (PsiL P.D lab) (h4 hz)
          (h8 hz)) ((P.D (lab z)).ae_mem_GsetU (lab z) hgd)
    in717S3 := h3 }

end Facts

/-! ### The stages of the paper -/

section Stages

variable (I7 : Sec7Inputs I.G) (GD : GeomData I) (FI : FlatInputs I.G)
  (Fl : ∀ k, k ≤ I.G.V.N - 2 → Cover.FlatBundle FI 0 → Cover.FlatBundle.bSub FI k)
  (hFl : ∀ k hk, Measurable (Fl k hk))

include I7 in
/-- the `W` directions of frame-free positive data lie in the stage subspace at almost every center
(as `StratumInputs.ae_linkW_pos`; the frame of `Q` is not used) -/
theorem ae_linkW_posQ (Kc : ℕ → Set (unitAreaLocus A)) (Γm Γp : ℕ → ℝ)
    (hR : ∀ p p' : I.G.Mt, I.Good57 FI Fl Kc Γm Γp p → I.Good57 FI Fl Kc Γm Γp p' →
      I.G.comp p = I.G.comp p' → ∃ R : I.G.RelSecondRowCharts p p', ∃ n,
        ∀ j, R.l j ∈ I.retK Kc n p ∧ R.l j ∈ I.retK Kc n p')
    (hgap : ∀ i ≤ (I.G.V.N - 2) / 2, Γm i + Γp i < 2 * (I.Λ i + 1))
    (η : Measure (unitAreaLocus A)) [IsFiniteMeasure η]
    (hRd : ∀ᵐ x ∂η, I.RdGood FI Fl (I.Gd57 FI Kc Γm Γp Fl) x) {s ℓ : ℕ}
    (hs : Module.finrank ℝ (I.relStab η) = s) (hℓ : ℓ < (I.G.V.N - 2) / 2)
    {D : I.CoordData (s + ℓ) (I.G.V.r - s)} (hD : PosDataQ FI Fl Kc Γm Γp s ℓ η D) :
    ∀ᵐ p ∂(I.G.lift η), I.G.comp p ∈ I.G.completeC → ∀ w : Ew (s + ℓ),
      ∃ v ∈ I.gWpos FI Fl (I.Gd57 FI Kc Γm Γp Fl) ℓ η (I.G.comp p),
        I.G.secι (I.G.comp p) v =
          D.Z p *ᵥ StratumInputs.CoordData.cW (dq := I.G.V.r - s) w := by
  have := I7.standardBorel
  have := I7.measurableEq
  have := I.isLocallyFiniteMeasure_lift I7 η
  obtain ⟨β, κ', -, -, hκ'⟩ :=
    Centered.exists_kernel_disintegration (I.G.lift η) I.G.measurable_comp
  filter_upwards [I.ae_of_reading_rdC I7 Fl η hκ' hR hgap hRd (i := ℓ) (by omega)
      (fun b U => ∀ u ∈ I.relStab η ⊔ U, ∃ v ∈ I.gWpos FI Fl (I.Gd57 FI Kc Γm Γp Fl) ℓ η b,
        I.G.secι b v = u)
      (fun b hb hg u hu => by
        rw [← I.map_gWpos_eq FI Fl _ hb hg.1 η (j := ℓ) (by omega)] at hu
        obtain ⟨v, hv, rfl⟩ := Submodule.mem_map.1 hu
        exact ⟨v, hv, rfl⟩), hD.2] with p hp hpD hc w
  obtain ⟨⟨hA1, -, -, -, -⟩, -⟩ := hpD
  refine hp hc _ ?_
  rw [← I.range_WposF FI Fl hs, D.Z_cW]
  refine Submodule.add_mem _ (Submodule.smul_mem _ _ ?_) (hA1 _)
  rw [I.range_WposF FI Fl hs, relPl, range_snocCol]
  exact Submodule.mem_sup_right (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _))

/-- **the projection family of a positive stage** (tex 2674–2675): the complement of the projection
onto `W⁺ = span(y, S, Ê_{ℓ+1}, Q)`, read at the component -/
noncomputable abbrev PfPos (ν : Measure (unitAreaLocus A)) (ℓ : ℕ) :
    I.G.Mt → Matrix (Fin I.G.V.dV) (Fin I.G.V.dV) ℝ :=
  pfOfCn fun b => 1 - PplusC I7 GD FI Fl ν ℓ b

/-- **the projection family of a negative stage** -/
noncomputable abbrev PfNeg (ν : Measure (unitAreaLocus A)) (k : ℕ) :
    I.G.Mt → Matrix (Fin I.G.V.dV) (Fin I.G.V.dV) ℝ :=
  pfOfCn fun b => 1 - Thm18.Sat6L717.PnegC I7 GD FI Fl ν k b

include hFl in
lemma measurable_PfPos (ν : Measure (unitAreaLocus A)) [IsFiniteMeasure ν] (ℓ : ℕ) :
    Measurable (PfPos I7 GD FI Fl ν ℓ) :=
  haveI := Labels.polishSpace_unitAreaLocus (g := g) (κ := κ) (A := A)
  measurable_pfOfCn (measurable_const.sub (measurable_PplusC I7 GD FI Fl hFl ν ℓ))

include hFl in
lemma measurable_PfNeg (ν : Measure (unitAreaLocus A)) [IsFiniteMeasure ν] (k : ℕ) :
    Measurable (PfNeg I7 GD FI Fl ν k) :=
  haveI := Labels.polishSpace_unitAreaLocus (g := g) (κ := κ) (A := A)
  measurable_pfOfCn (measurable_const.sub (Thm18.Sat6L717.measurable_PnegC I7 GD FI Fl hFl ν k))

/-- the family is constant on components ("common to the regular centers over the normalized
component", tex 2675–2677) -/
lemma PfPos_const (ν : Measure (unitAreaLocus A)) (ℓ : ℕ) (q q' : I.G.Mt)
    (h : I.G.comp q = I.G.comp q') : PfPos I7 GD FI Fl ν ℓ q = PfPos I7 GD FI Fl ν ℓ q' :=
  pfOfCn_const _ h

/-- the family is constant on components -/
lemma PfNeg_const (ν : Measure (unitAreaLocus A)) (k : ℕ) (q q' : I.G.Mt)
    (h : I.G.comp q = I.G.comp q') : PfNeg I7 GD FI Fl ν k q = PfNeg I7 GD FI Fl ν k q' :=
  pfOfCn_const _ h

/-- **the coordinate data of the positive stage `ℓ`** for the labels of `ν` (`CanonPlanes.DposC`, at
the law of the codes of the labels) -/
noncomputable abbrev DlPos (ν : Measure (unitAreaLocus A)) [IsFiniteMeasure ν]
    (lab : unitAreaLocus A → Measure (unitAreaLocus A)) (s ℓ : ℕ) :
    CaseParam.PCoord I (Measure (unitAreaLocus A)) (s + ℓ) (I.G.V.r - s) :=
  haveI := Labels.polishSpace_unitAreaLocus (g := g) (κ := κ) (A := A)
  DposC I7 (ν.map fun z => codeL I (lab z)) GD FI Fl hFl s ℓ

/-- **the coordinate data of the negative stage `k`** (`Top38D.DnegC`) -/
noncomputable abbrev DlNeg (k : ℕ) :
    CaseParam.PCoord I (Measure (unitAreaLocus A)) (I.dwn k) 0 :=
  haveI := Labels.polishSpace_unitAreaLocus (g := g) (κ := κ) (A := A)
  Top38D.DnegC I7 GD FI Fl hFl k

/-- **The facts of (7.7) and the inputs of Lemma 7.17 at a positive stage `ℓ < n`** (tex 2458–2488)
for the canonical data.  Hypotheses: (G) `hRd`, `𝒜`; `hgap` (Theorem 3.1), `hνC` (Lemma 7.2), `hRν`
(Lemma 5.7), `hsec` (the section hypothesis of the stage); (D) labels, `hSs`. -/
theorem rayFacts_pos (Kc : ℕ → Set (unitAreaLocus A)) (Γm Γp : ℕ → ℝ)
    (hRd : FlagFlow.DiagCharts I FI Fl Kc Γm Γp)
    (hgap : ∀ i ≤ (I.G.V.N - 2) / 2, Γm i + Γp i < 2 * (I.Λ i + 1))
    {ν : Measure (unitAreaLocus A)} [IsFiniteMeasure ν] (hνM : ν (μ.support)ᶜ = 0)
    {lab : unitAreaLocus A → Measure (unitAreaLocus A)} (hL : LabelData ν lab)
    (hP : ∀ᵐ z ∂ν, IsProbabilityMeasure (lab z))
    (hRν : ∀ᵐ x ∂ν, I.RdGood FI Fl (I.Gd57 FI Kc Γm Γp Fl) x)
    (hνC : ∀ᵐ x ∂ν, ∀ p : I.G.Mt, I.G.pr p = x → I.G.comp p ∈ I.G.completeC)
    {s ℓ : ℕ} (hℓ : ℓ < (I.G.V.N - 2) / 2) {S : Set (Measure (unitAreaLocus A))}
    (hSm : MeasurableSet S) (hSs : ∀ η ∈ S, Module.finrank ℝ (I.relStab η) = s)
    (hsec : ∀ η ∈ S, I.SecAt (I.gWpos FI Fl (I.Gd57 FI Kc Γm Γp Fl) ℓ η) η)
    (𝒜 : SheetAtlas I.G) :
    Nonempty (RayFacts I7 GD ν lab S (DlPos I7 GD FI Fl hFl ν lab s ℓ).D (PfPos I7 GD FI Fl ν ℓ)
      (measurable_PfPos I7 GD FI Fl hFl ν ℓ)) := by
  have := Labels.polishSpace_unitAreaLocus (g := g) (κ := κ) (A := A)
  have hatom : ∀ᵐ z ∂ν, lab z ∈ S → ∀ᵐ x ∂(lab z), lab x = lab z := hL.atom.mono fun _ h _ => h
  have H := stageFrames_DposC I7 _ GD FI Fl hFl Kc Γm Γp hRd hgap hL.meas hL.bind hP rfl hRν hνC
    (s := s) hℓ hSs hatom
  have hRl := ae_ae_of_bind ν lab hL.meas hL.bind hRν
  have hcl := ae_ae_of_bind ν lab hL.meas hL.bind hνC
  exact ⟨rayFacts_of_frames (P := DlPos I7 GD FI Fl hFl ν lab s ℓ) I7 GD hνM hL hSm H
    (fun η q => DposC_Z0 FI Fl I7 _ GD hFl s ℓ η q) (Eventually.of_forall fun z hz => hsec _ hz)
    (by
      filter_upwards [hRl, hP, posDataQ_DposC I7 _ GD FI Fl hFl Kc Γm Γp hRd hgap hL.meas rfl hP
        hRl hcl (s := s) hℓ] with z h1 h2 h3 hz
      exact ae_linkW_posQ I7 FI Fl Kc Γm Γp (FlagFlow.hR_of_hRd I hRd) hgap (lab z) h1 (hSs _ hz)
        hℓ (h3 (hSs _ hz)))
    (ae_stageIn3_DposC I7 _ GD FI Fl hFl Kc Γm Γp hRd hgap hL.meas hL.bind hP rfl hRν hνC hℓ
      hSs hatom 𝒜 _)⟩

/-- **The facts of (7.7) and the inputs of Lemma 7.17 at a negative stage `k`, `1 ≤ k ≤ n`** (tex
2494–2499) for the canonical data.  Hypotheses as in `rayFacts_pos`. -/
theorem rayFacts_neg (Kc : ℕ → Set (unitAreaLocus A)) (Γm Γp : ℕ → ℝ)
    (hRd : FlagFlow.DiagCharts I FI Fl Kc Γm Γp)
    (hgap : ∀ i ≤ (I.G.V.N - 2) / 2, Γm i + Γp i < 2 * (I.Λ i + 1))
    {ν : Measure (unitAreaLocus A)} [IsFiniteMeasure ν] (hνM : ν (μ.support)ᶜ = 0)
    {lab : unitAreaLocus A → Measure (unitAreaLocus A)} (hL : LabelData ν lab)
    (hP : ∀ᵐ z ∂ν, IsProbabilityMeasure (lab z))
    (hRν : ∀ᵐ x ∂ν, I.RdGood FI Fl (I.Gd57 FI Kc Γm Γp Fl) x)
    (hνC : ∀ᵐ x ∂ν, ∀ p : I.G.Mt, I.G.pr p = x → I.G.comp p ∈ I.G.completeC)
    {k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ (I.G.V.N - 2) / 2) {S : Set (Measure (unitAreaLocus A))}
    (hSm : MeasurableSet S)
    (hsec : ∀ η ∈ S, I.SecAt (I.gWneg FI Fl (I.Gd57 FI Kc Γm Γp Fl) k η) η)
    (𝒜 : SheetAtlas I.G) :
    Nonempty (RayFacts I7 GD ν lab S (DlNeg I7 GD FI Fl hFl k).D (PfNeg I7 GD FI Fl ν k)
      (measurable_PfNeg I7 GD FI Fl hFl ν k)) := by
  have := Labels.polishSpace_unitAreaLocus (g := g) (κ := κ) (A := A)
  have hatom : ∀ᵐ z ∂ν, lab z ∈ S → ∀ᵐ x ∂(lab z), lab x = lab z := hL.atom.mono fun _ h _ => h
  have hfin : ∀ᵐ z ∂ν, IsFiniteMeasure (lab z) := hP.mono fun _ _ => inferInstance
  have hgoodL := Top38D.ae_map_goodLabels hL.meas hL.bind hfin (hRν.and hνC)
  have hD : ∀ᵐ z ∂ν, I.NegData FI Kc Γm Γp Fl k (lab z)
      ((Top38D.DnegC I7 GD FI Fl hFl k).D (lab z)) :=
    ae_of_ae_map hL.meas.aemeasurable
      (Top38D.negStageData_DnegC I7 GD FI Fl hFl Kc Γm Γp hRd hgap hgoodL hk1 hkn)
  have H := Thm18.Sat6L717.stageFrames_DnegC I7 GD FI Fl hFl Kc Γm Γp hRd hgap hL.meas hL.bind hfin
      hRν hνC
    hk1 hkn hatom hD
  have hRl := ae_ae_of_bind ν lab hL.meas hL.bind hRν
  exact ⟨rayFacts_of_frames (P := DlNeg I7 GD FI Fl hFl k) I7 GD hνM hL hSm H
    (fun η q => DnegC_Z0 FI Fl I7 GD hFl k η q) (Eventually.of_forall fun z hz => hsec _ hz)
    (by
      filter_upwards [hRl, hfin, hD] with z h1 h2 h3 hz
      exact I.ae_linkW_neg I7 FI Fl Kc Γm Γp (FlagFlow.hR_of_hRd I hRd) hgap (lab z) h1 hkn h3)
    (Thm18.Sat6L717.ae_stageIn3_DnegC I7 GD FI Fl hFl Kc Γm Γp hRd hgap hL.meas hL.bind hP hRν hνC
        hk1 hkn
      hatom 𝒜 _)⟩

end Stages

end Sat13Disc
end RationalBilliards
