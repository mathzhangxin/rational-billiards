/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec10_Mixed.PairSetting

/-!
# The labels of the enlarged plaques of a mixed stage

The point of the enlarged section with given cube coordinates (`evB`); the plaque label of the
stage plane through the corner of an enlarged cube is on the enlarged section of the source
(`sameEnl_src`), and the cube of a good source is a cube of this section (`cubeAt_src`). Tex
4117–4132, 4279–4288.
-/

open MeasureTheory Set Filter Matrix ProbabilityTheory
open scoped ENNReal NNReal MatrixGroups Topology InnerProductSpace

namespace RationalBilliards
namespace Sat15Mix

open StageChartsV2 StageForecastV3 StageMixedV7 StageMixedV8 StageGraphObjs LabelMeas
open MixedForecast MixedCase StratumMixed MixedAssembly StageMixedV6 Dynamics Moduli StratumCharts
  StageCodingV3 StageIncV3 StageLossV4 StratumSkel StratumDisc StratumDisc2 ExperimentCore
  DiscreteAssembly StratumExp Thm18 Thm18.StratumInputs StageTestsV4 StageGoodBlocks StageDiscV7
  StageMixRelV9 DiscreteLoss PatchCharts DiscreteBuilder21 MixRel21 Sat9Mix Sat10Mix Sat11Mix
  Sat14Mix Sat10Inc GeomAtlas GeomCoords CaseQFree CoordData Sat12Mix GeomCharts Sat10Inc.EnlIn

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ} [hS : IsAbelianStratum g κ A]
  {𝔐 : SurfaceModel g κ A} {μ : Measure (unitAreaLocus A)} {I : StratumInputs 𝔐 μ} {dw dq : ℕ}
  {lab : unitAreaLocus A → Measure (unitAreaLocus A)}
  {Wst : Measure (unitAreaLocus A) → I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)} {p : ℕ}

section Defs

variable (D : AtlasData I.G lab Wst p) (Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ))
  (Dl : Lbl I → I.CoordData dw dq) {dq' : ℕ} (Dq : ∀ η, CDQ.CoordDataQ (Dl η) dq')

/-- the section coordinates of the vector `v̂ + z₀` of a plaque label (D; tex 4111–4117) -/
noncomputable def eB (b : ℕ × (atl D Wf).𝒜) : Fin (I.G.V.dV - 1) → ℝ :=
  secInv I (D.cmpOf b.2) *ᵥ vecU I (atl D Wf) D.lbl Dl Dq b

/-- **the point of the enlarged section of a plaque label** with coordinates `(z, s)`: base point
plus `z` in the frame of the stage plane plus `s (v̂ + z₀)` (D; tex 4117, 4131–4132) -/
noncomputable def evB (b : ℕ × (atl D Wf).𝒜) (t : Fin (p + 1) → ℝ) : I.G.Mt :=
  I.G.Φ (D.cmpOf b.2) ((atl D Wf).w₀ b.2 + (atl D Wf).Lsec b.2 (fun k => t k.castSucc) +
    t (Fin.last p) • eB D Wf Dl Dq b)

/-- the plaque label through the corner of an enlarged cube -/
noncomputable def al0 (a : ℕ × ELab I p) : ℕ × (atl D Wf).𝒜 := (a.1, alC (D := D) a.2)

/-- **the genuine labels of enlarged cubes** (D): complete component, the frame is that of the stage
plane of the label completed by the direction, the direction is `v̂ + z₀` of the label and is not in
the stage plane -/
def GenE : Set (ℕ × ELab I p) :=
  {a | cmpL (D := D) a.2 ∈ I.G.completeC ∧ a.2.2.2.1 = frPlus (frL a.2) a.2.2.2.2.2 ∧
    D.frm (alC (D := D) a.2) = frL a.2 ∧ eB D Wf Dl Dq (al0 D Wf a) = a.2.2.2.2.2 ∧
    0 < Real.sqrt (resid (frL a.2) a.2.2.2.2.2 ⬝ᵥ resid (frL a.2) a.2.2.2.2.2)}

open Classical in
/-- **the global plaque label of an enlarged cube** (D; tex 4281–4288) -/
noncomputable def glE (a : ℕ × ELab I p) : ℕ × (atl D Wf).𝒜 :=
  if a ∈ GenE D Wf Dl Dq then al0 D Wf a else (a.1, D.out.1)

variable {D Wf Dl Dq}

lemma glE_of {a : ℕ × ELab I p} (h : a ∈ GenE D Wf Dl Dq) :
    glE D Wf Dl Dq a = al0 D Wf a := by classical exact ite_eq_left_of_eq_true _ _ (eq_true h)

lemma glE_not {a : ℕ × ELab I p} (h : a ∉ GenE D Wf Dl Dq) :
    glE D Wf Dl Dq a = (a.1, D.out.1) := by
  classical exact ite_eq_right_of_eq_false _ _ (eq_false h)

/-- the genuine labels are those whose global label is on a complete component -/
lemma cmp_glE (a : ℕ × ELab I p) :
    D.cmpOf (glE D Wf Dl Dq a).2 ∈ I.G.completeC ↔ a ∈ GenE D Wf Dl Dq := by
  by_cases h : a ∈ GenE D Wf Dl Dq
  · rw [glE_of h]; exact ⟨fun _ => h, fun _ => h.1⟩
  · rw [glE_not h]
    refine ⟨fun h1 => absurd ?_ D.hb₀, fun h1 => absurd h1 h⟩
    have h2 : D.cmpOf D.out.1 ∈ I.G.completeC := h1
    rwa [D.cmpOf_out] at h2

/-- **the points of an enlarged cube are points of the enlarged section of its plaque label** -/
theorem ev_eq_evB (E : EnlIn D) {a : ℕ × ELab I p} (h : a ∈ GenE D Wf Dl Dq)
    (z : Fin (p + 1) → ℝ) : E.ev (a.2, z) = evB D Wf Dl Dq (al0 D Wf a) (E.zcC (a.2, z)) := by
  obtain ⟨-, h2, h3, h4, -⟩ := h
  have h5 := E.section_eq a.2 h2 z
  show I.G.Φ (cmpL (D := D) a.2) (a.2.2.1 + sh a.2.2.2.1 E.L z) =
    I.G.Φ (D.cmpOf (alC (D := D) a.2)) (w0f (frL a.2) D.L a.2.2.1 +
      D.Lsec (alC (D := D) a.2) (fun k => E.zcC (a.2, z) k.castSucc) +
        E.zcC (a.2, z) (Fin.last p) • eB D Wf Dl Dq (al0 D Wf a))
  rw [h5, h4, D.Lsec_apply, h3]
  rfl

/-- the change of coordinates of a genuine label is invertible -/
lemma det_zcM (E : EnlIn D) {a : ℕ × ELab I p} (h : a ∈ GenE D Wf Dl Dq) :
    IsUnit (E.zcM a.2).det := by
  have h1 := h.2.2.2.2
  rw [zcM, det_colM, isUnit_iff_ne_zero]
  exact mul_ne_zero (pow_ne_zero _ (div_ne_zero E.hL.ne' D.hL.ne'))
    (mul_ne_zero E.hL.ne' (inv_ne_zero h1.ne'))

variable (D Wf Dl Dq) in
/-- the coordinates in the enlarged cube `a` of a point of the enlarged section of its plaque label
(D): the inverse of `EnlIn.zcC` -/
noncomputable def czI (E : EnlIn D) (a : ELab I p) (t : Fin (p + 1) → ℝ) : Fin (p + 1) → ℝ :=
  (E.zcM a)⁻¹ *ᵥ (t - zcT (D := D) a)

lemma zcC_czI (E : EnlIn D) {a : ℕ × ELab I p} (h : a ∈ GenE D Wf Dl Dq) (t : Fin (p + 1) → ℝ) :
    E.zcC (a.2, czI D E a.2 t) = t := by
  show zcT (D := D) a.2 + E.zcM a.2 *ᵥ ((E.zcM a.2)⁻¹ *ᵥ (t - zcT (D := D) a.2)) = t
  rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (det_zcM E h), Matrix.one_mulVec,
    add_sub_cancel]

end Defs

section Meas

variable (D : AtlasData I.G lab Wst p) (Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ))
  (Pc : CaseParam.PCoord I (Lbl I) dw dq) {lq : Lbl I → I.G.Cmp × (Fin I.G.V.dV → ℝ) → Fin dq → ℝ}
  (hlq : Measurable fun x : Lbl I × (I.G.Cmp × (Fin I.G.V.dV → ℝ)) => lq x.1 x.2)
  (Bq : Lbl I → Matrix (Fin dq) (Fin (dq - 1)) ℝ) (GD : GeomData I)

lemma measurable_vecU_lbl :
    Measurable (vecU I (atl D Wf) D.lbl Pc.D (DmL Pc.D lq hlq Bq)) := by
  have hl : Measurable fun a : ℕ × (atl D Wf).𝒜 => D.lbl a.2 := D.measurable_lbl.comp measurable_snd
  have hp : Measurable fun a : ℕ × (atl D Wf).𝒜 =>
      (atl D Wf).plaqueEv (a.2, (0 : Fin p → ℝ)) :=
    (atl D Wf).measurable_plaqueEv.comp (measurable_snd.prodMk measurable_const)
  have h1 : Measurable fun a : ℕ × (atl D Wf).𝒜 =>
      (D.lbl a.2, (atl D Wf).plaqueEv (a.2, (0 : Fin p → ℝ))) := hl.prodMk hp
  have h2 : Measurable fun a : ℕ × (atl D Wf).𝒜 => (Pc.D (D.lbl a.2)).ιQ *ᵥ
      lq (D.lbl a.2) ((Pc.D (D.lbl a.2)).qc ((atl D Wf).plaqueEv (a.2, (0 : Fin p → ℝ)))) :=
    CoordData.measurable_mulVec_gen (Pc.measurable_ιQ.comp hl)
      (hlq.comp (hl.prodMk (Pc.measurable_qcP.comp h1)))
  exact (Sat11Mix.measurable_unitS.comp h2).smul ((Pc.measurable_e.comp h1).add h2)

include GD in
lemma measurable_eB : Measurable (eB D Wf Pc.D (DmL Pc.D lq hlq Bq)) :=
  CoordData.measurable_mulVec_gen ((measurable_secInv GD).comp
    (D.measurable_cmpOf.comp measurable_snd)) (measurable_vecU_lbl D Wf Pc hlq Bq)

lemma measurable_al0 : Measurable (al0 (p := p) D Wf) :=
  measurable_fst.prodMk (measurable_alC.comp measurable_snd)

include GD in
lemma measurable_evB : Measurable fun y : (ℕ × (atl D Wf).𝒜) × (Fin (p + 1) → ℝ) =>
    evB D Wf Pc.D (DmL Pc.D lq hlq Bq) y.1 y.2 := by
  have ha : Measurable fun y : (ℕ × (atl D Wf).𝒜) × (Fin (p + 1) → ℝ) => y.1.2 :=
    measurable_snd.comp measurable_fst
  have hz : Measurable fun y : (ℕ × (atl D Wf).𝒜) × (Fin (p + 1) → ℝ) =>
      fun k : Fin p => y.2 k.castSucc :=
    measurable_pi_iff.2 fun k => (measurable_pi_apply _).comp measurable_snd
  have hs : Measurable fun y : (ℕ × (atl D Wf).𝒜) × (Fin (p + 1) → ℝ) => y.2 (Fin.last p) :=
    (measurable_pi_apply _).comp measurable_snd
  have hL : Measurable fun y : (ℕ × (atl D Wf).𝒜) × (Fin (p + 1) → ℝ) =>
      (atl D Wf).Lsec y.1.2 (fun k => y.2 k.castSucc) :=
    (measurable_sh_joint (D.measurable_frm.comp ha) hz D.L)
  exact D.hj.comp ((D.measurable_cmpOf.comp ha).prodMk
    (((measurable_fst.comp (measurable_snd.comp ha)).add hL).add
      (hs.smul ((measurable_eB D Wf Pc hlq Bq GD).comp measurable_fst))))

include GD in
lemma measurableSet_GenE :
    MeasurableSet (GenE D Wf Pc.D (DmL Pc.D lq hlq Bq) : Set (ℕ × ELab I p)) := by
  have hs : Measurable fun a : ℕ × ELab I p => a.2 := measurable_snd
  have hc : Measurable fun a : ℕ × ELab I p => cmpL (D := D) a.2 :=
    (measurable_cmpDec I.G D.hstd D.b₀).comp (measurable_fst.comp hs)
  have hf : Measurable fun a : ℕ × ELab I p => frL a.2 := measurable_frL.comp hs
  have he : Measurable fun a : ℕ × ELab I p => a.2.2.2.2.2 := measurable_eL.comp hs
  have hF : Measurable fun a : ℕ × ELab I p => a.2.2.2.1 :=
    measurable_fst.comp (measurable_snd.comp (measurable_snd.comp hs))
  have hr := measurable_resid hf he
  refine (hc I.G.measurableSet_completeC).inter
    ((measurableSet_eq_fun hF (measurable_frPlus hf he)).inter
      ((measurableSet_eq_fun (D.measurable_frm.comp (measurable_alC.comp hs)) hf).inter
        ((measurableSet_eq_fun ((measurable_eB D Wf Pc hlq Bq GD).comp
          (measurable_al0 D Wf)) he).inter
          (measurableSet_lt (measurable_const (a := (0 : ℝ)))
            (Real.continuous_sqrt.measurable.comp (Sat8Rel.measurable_dotP hr hr))))))

include GD in
lemma measurable_glE : Measurable (glE D Wf Pc.D (DmL Pc.D lq hlq Bq)) := by
  classical
  exact Measurable.ite (measurableSet_GenE D Wf Pc hlq Bq GD) (measurable_al0 D Wf)
    (measurable_fst.prodMk measurable_const)

lemma measurable_czI (E : EnlIn D) :
    Measurable fun y : ELab I p × (Fin (p + 1) → ℝ) => czI D E y.1 y.2 := by
  have h0 : Measurable fun v : ELab I p => E.zcM v := by
    refine Measurable.of_eval_matrix _ fun i k => ?_
    have h1 : Measurable fun v : ELab I p =>
        (E.zcC (v, Pi.single k 1) - E.zcC (v, 0)) i :=
      (measurable_pi_apply i).comp ((E.measurable_zcC.comp
        (measurable_id.prodMk measurable_const)).sub
          (E.measurable_zcC.comp (measurable_id.prodMk measurable_const)))
    have e : (fun v : ELab I p => (E.zcC (v, Pi.single k 1) - E.zcC (v, 0)) i) =
        fun v => E.zcM v i k := by
      funext v
      show (zcT (D := D) v + E.zcM v *ᵥ Pi.single k 1 - (zcT (D := D) v + E.zcM v *ᵥ 0)) i = _
      simp
    rwa [e] at h1
  have h2 : Measurable fun v : ELab I p => zcT (D := D) v := by
    have h : Measurable fun v : ELab I p => E.zcC (v, 0) :=
      E.measurable_zcC.comp (measurable_id.prodMk measurable_const)
    have e : (fun v : ELab I p => E.zcC (v, 0)) = fun v => zcT (D := D) v := by
      funext v
      show zcT (D := D) v + E.zcM v *ᵥ 0 = _
      simp
    rwa [e] at h
  exact CoordData.measurable_mulVec_gen ((measurable_matrix_inv h0).comp measurable_fst)
    (measurable_snd.sub (h2.comp measurable_fst))

end Meas

section Src

variable {D : AtlasData I.G lab Wst p} {Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)}
  {Dl : Lbl I → I.CoordData dw dq} {dq' : ℕ} {Dq : ∀ η, CDQ.CoordDataQ (Dl η) dq'} {top : Prop}
  {hme : Measurable (eMix lab Dl Dq)} {L : ℝ} {hL : 0 < L}

/-- the ergodic label of the plaque through the corner of the cube of a point -/
lemma lbl_alC (E : EnlIn D) {q : I.G.Mt} (hP : lab (I.G.pr q) univ = 1) :
    D.lbl (alC (D := D) (E.rd q).1) = lab (I.G.pr q) := by
  classical
  have : IsProbabilityMeasure (lab (I.G.pr q)) := ⟨hP⟩
  simp only [AtlasData.lbl, alC, ↓reduceIte]
  exact D.LC.dec_code _ this

/-- the direction of a point with the facts is not in the span of the stage frame -/
lemma resid_ne_src {j : ℕ} {ω : unitAreaLocus A} (h : ω ∈ SrcGood Dl Dq top Wst lab j)
    (hp : p = dw + 1) :
    resid (D.frq (secAtJ I.G j ω)) ((enlMix D Dl Dq hme hL).e (secAtJ I.G j ω)) ≠ 0 := by
  have hfr := h.2.2.2.1.fr
  refine resid_ne_zero ?_
  have h1 := D.F.span _ _ ((hfr.finrank h.1.2).trans hp.symm)
  show _ ∉ Submodule.span ℝ (range (D.F.fr _ _))
  rw [h1]
  exact hfr.emixU_notMem h.1.2 _

/-- **the label of the enlarged cube of a good source is genuine** -/
theorem genE_src {j : ℕ} {ω : unitAreaLocus A} (h : ω ∈ SrcGood Dl Dq top Wst lab j)
    (hp : p = dw + 1) :
    ((j, ((enlMix D Dl Dq hme hL).rd (secAtJ I.G j ω)).1) : ℕ × ELab I p) ∈ GenE D Wf Dl Dq := by
  set E := enlMix D Dl Dq hme hL with hE
  set q := secAtJ I.G j ω with hq
  have hc : I.G.comp q ∈ I.G.completeC := h.1.2
  have hcL : cmpL (D := D) (E.rd q).1 = I.G.comp q := cmpDec_cmpCode I.G D.hstd D.b₀ _
  have hfL := E.frL_rd q
  have hres := resid_ne_src (hme := hme) (hL := hL) (D := D) h hp
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · show cmpL (D := D) (E.rd q).1 ∈ _; rw [hcL]; exact hc
  · show (E.rd q).1.2.2.1 = frPlus (frL (E.rd q).1) _
    rw [hfL]; rfl
  · show D.F.fr (D.lbl (alC (D := D) (E.rd q).1)) (cmpL (D := D) (E.rd q).1) = frL (E.rd q).1
    rw [hfL, lbl_alC E h.2.2.1, hcL]; rfl
  · show secInv I (cmpL (D := D) (E.rd q).1) *ᵥ
      vecU I (atl D Wf) D.lbl Dl Dq (j, alC (D := D) (E.rd q).1) = E.e q
    have h1 := vecL_alC (D := D) (hme := hme) (hL := hL) Wf hc h.2.2.1 hp h.2.2.2.1.fr j
    rw [vecU_atl, hcL]
    refine (congrArg (fun v => secInv I (I.G.comp q) *ᵥ v) h1).trans ?_
    rw [← secMat_mulVec hc, Matrix.mulVec_mulVec, secInv_mul hc, Matrix.one_mulVec]
    rfl
  · show 0 < Real.sqrt (resid (frL (E.rd q).1) (E.e q) ⬝ᵥ resid (frL (E.rd q).1) (E.e q))
    rw [hfL]; exact sqrt_resid_pos hres

/-- the range of the enlarged chart -/
lemma range_vecCone_eq (vec : ℕ × (atl D Wf).𝒜 → Fin I.G.V.dV → ℝ) (a : ℕ × (atl D Wf).𝒜) :
    LinearMap.range (vecCone (atl D Wf) vec a) =
      LinearMap.range (coneV I.G (atl D Wf) a.2) ⊔ Submodule.span ℝ {vec a} := by
  refine le_antisymm ?_ (sup_le ?_ ?_)
  · rintro _ ⟨u, rfl⟩
    exact Submodule.add_mem_sup ⟨headL p u, rfl⟩
      (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))
  · rintro _ ⟨u, rfl⟩
    refine ⟨WithLp.toLp 2 (Fin.snoc (α := fun _ => ℝ) (WithLp.ofLp u) 0), ?_⟩
    have h1 : headL p (WithLp.toLp 2 (Fin.snoc (α := fun _ => ℝ) (WithLp.ofLp u) 0)) = u := by
      ext i; simp [headL_apply]
    show coneV I.G (atl D Wf) a.2 (headL p _) + (Fin.snoc (α := fun _ => ℝ) (WithLp.ofLp u) 0 :
      Fin (p + 2) → ℝ) (Fin.last (p + 1)) • vec a = _
    rw [h1]; simp
  · rw [Submodule.span_singleton_le_iff_mem]
    refine ⟨WithLp.toLp 2 (Pi.single (Fin.last (p + 1)) 1), ?_⟩
    have h1 : headL p (WithLp.toLp 2 (Pi.single (Fin.last (p + 1)) 1)) = 0 := by
      ext i; simp [headL_apply, (Fin.castSucc_lt_last i).ne]
    show coneV I.G (atl D Wf) a.2 (headL p _) + (Pi.single (Fin.last (p + 1)) (1 : ℝ) :
      Fin (p + 2) → ℝ) (Fin.last (p + 1)) • vec a = _
    rw [h1]; simp

/-- **the label of the cube of a good source is on the enlarged section of the source** (field
`hglS`; tex 4281–4288) -/
theorem sameEnl_src {j : ℕ} {ω : unitAreaLocus A} (h : ω ∈ SrcGood Dl Dq top Wst lab j)
    (hp : p = dw + 1) :
    SameEnl D Wf Dl Dq (j, alC (D := D) ((enlMix D Dl Dq hme hL).rd (secAtJ I.G j ω)).1)
      (PlaqueAtlasT.earlyPt (atl D Wf) j ω).1 := by
  rw [early_eq h.1]
  have hc : I.G.comp (secAtJ I.G j ω) ∈ I.G.completeC := h.1.2
  refine ⟨?_, ?_, ?_⟩
  · exact (lbl_alC _ h.2.2.1).trans (D.lbl_codeOf hc).symm
  · exact (cmpDec_cmpCode I.G D.hstd D.b₀ _).trans (D.cmpOf_codeOf _).symm
  · have h1 := (enlMix D Dl Dq hme hL).range_cone_al Wf (vec := vecL D Dl Dq) j hc h.2.2.1
      (vecL_alC Wf hc h.2.2.1 hp h.2.2.2.1.fr j) (vecL_codeOf hc hp h.2.2.2.1.fr j)
    unfold dtL
    rw [vecU_atl]
    exact ((range_vecCone_eq (Wf := Wf) (vecL D Dl Dq) _).symm.trans h1).trans
      (range_vecCone_eq (Wf := Wf) (vecL D Dl Dq) _)

/-- **the cube of a good source is a cube of its enlarged section** (field `hspan`; tex 4111–4132)
-/
theorem cubeAt_src {K : DiscreteConstants} (hd : K.d = I.G.V.dV) {j : ℕ} {ω : unitAreaLocus A}
    (h : ω ∈ SrcGood Dl Dq top Wst lab j) (hp : p = dw + 1) :
    CubeAt D Wf Dl Dq hd (j, alC (D := D) ((enlMix D Dl Dq hme hL).rd (secAtJ I.G j ω)).1)
      (toEn I.G hd ((enlMix D Dl Dq hme hL).X₀
        ((enlMix D Dl Dq hme hL).rd (secAtJ I.G j ω)).1))
      (fun k => toEn I.G hd ((enlMix D Dl Dq hme hL).Wr
        ((enlMix D Dl Dq hme hL).rd (secAtJ I.G j ω)).1 k)) := by
  set E := enlMix D Dl Dq hme hL with hE
  set q := secAtJ I.G j ω with hq
  have hc : I.G.comp q ∈ I.G.completeC := h.1.2
  have hcL : cmpL (D := D) (E.rd q).1 = I.G.comp q := cmpDec_cmpCode I.G D.hstd D.b₀ _
  have h1 := E.span_cube Wf (vec := vecL D Dl Dq) j hc h.2.2.1
    (resid_ne_src (hme := hme) (hL := hL) (D := D) h hp)
    (vecL_alC Wf hc h.2.2.1 hp h.2.2.2.1.fr j)
  have h1' : Submodule.span ℝ (insert (E.X₀ (E.rd q).1) (range (E.Wr (E.rd q).1))) =
      dtL D Wf Dl Dq (j, alC (D := D) (E.rd q).1) := by
    unfold dtL
    rw [vecU_atl]
    exact h1.trans (range_vecCone_eq (Wf := Wf) (vecL D Dl Dq) _)
  constructor
  · rw [colS_mixFt hd, ← h1', Submodule.map_span, image_insert_eq, ← range_comp]
    rfl
  · intro k
    have h2 : labRow I.G (atl D Wf) (j, alC (D := D) (E.rd q).1) = I.G.secY (I.G.comp q) := by
      have h3 : (atl D Wf).cmp (alC (D := D) (E.rd q).1) = I.G.comp q := E.cmp_alC Wf q
      show (I.G.dev (I.G.Φ (D.cmpOf (alC (D := D) (E.rd q).1)) _)).2 = _
      have h4 : D.cmpOf (alC (D := D) (E.rd q).1) = I.G.comp q := hcL
      rw [h4, (I.G.sec_spec hc).2.2.2]
    rw [h2]
    refine (omK_apply I.G hd (E.Wr (E.rd q).1 k) (I.G.secY (I.G.comp q))).trans ?_
    rw [Wr, hcL, map_smul, LinearMap.smul_apply, (I.G.sec_spec hc).2.2.1, smul_zero]

end Src

end Sat15Mix
end RationalBilliards
