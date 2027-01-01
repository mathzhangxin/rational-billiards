/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec10_Mixed.ChordLengthData
import RationalBilliards.Sec10_Mixed.RowSteps

/-!
# The first direction of the enlarged cube

`first_dir_pos`: the first direction of the enlarged cube of a good source is a positive multiple
of the second row, with a bound for its size; so the chords of the length test of the mixed case
are orbits of the horocycle flow (tex 4377–4404).
-/

open MeasureTheory Set Filter Matrix
open scoped ENNReal NNReal MatrixGroups Topology InnerProductSpace

namespace RationalBilliards
namespace Sat17Com

section First

open Sat16Mix Dynamics Moduli Thm18 Thm18.StratumInputs LabelMeas Sat10Mix GeomCoords StageCodingV3
  Sat10Inc StratumCharts MixedCase Sat12Mix CaseQFree CoordData Sat11Mix GeomAtlas
  Sat8Rel Centered StratumDisc2 CD2 Cor59Alg Thm18.Cover Thm18.Cover.FlatBundle
  DiscreteAssembly Sat13Disc Sat14Mix Thm18.Sat9Len MixedForecast StageMixedV6 Sat9Mix Sat15Mix
  StageGraphObjs StageTestsV4 StageDiscV7 StageIncV3 StageGoodBlocks StageChartsV2 Sat14Rel CanonFr
  CanonPlanes CanonData

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ} [hS : IsAbelianStratum g κ A]
  {𝔐 : SurfaceModel g κ A} {μ : Measure (unitAreaLocus A)}
  {I : StratumInputs 𝔐 μ} {FI : FlatInputs I.G}
  {Fl : ∀ k, k ≤ I.G.V.N - 2 → FlatBundle FI 0 → bSub FI k} {l : ℕ} {hl : l + 2 ≤ I.G.V.N - 2}
  {dw dq dq' : ℕ} {lab : unitAreaLocus A → Measure (unitAreaLocus A)}
  {Dl : Lbl I → I.CoordData dw dq} {j : ℕ} {ω : unitAreaLocus A}

variable {Wst : Measure (unitAreaLocus A) → I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)}
  {p : ℕ} {Dq : ∀ η, CDQ.CoordDataQ (Dl η) dq'} {top : Prop} {K : DiscreteConstants}

/-- **the first direction of the enlarged cube of a good source is a positive multiple of `y`** (tex
4377-4394, 4865) -/
theorem first_dir_pos {D : AtlasData I.G lab Wst p} (hFA : FirstAt D) (hd : K.d = I.G.V.dV) {k : ℕ}
    (h : ω ∈ srcV I FI Fl lab Wst Dl Dq top k j) (hp : p = dw + 1)
    {hme : Measurable (eMix lab Dl Dq)} {L : ℝ} {hL : 0 < L} :
    ∃ c : ℝ, 0 < c ∧ toEn I.G hd ((enlMix D Dl Dq hme hL).Wr
      ((enlMix D Dl Dq hme hL).rd (secAtJ I.G j ω)).1 0) = c • toEn I.G hd (rows I.G j ω).2 := by
  set E := enlMix D Dl Dq hme hL with hE
  set q := secAtJ I.G j ω with hq
  have hc : I.G.comp q ∈ I.G.completeC := h.1.1.2
  have hfr := h.1.2.2.2.1.fr
  have hcL : EnlIn.cmpL (D := D) (E.rd q).1 = I.G.comp q := cmpDec_cmpCode I.G D.hstd D.b₀ _
  have hy : (I.G.dev q).2 = I.G.secY (I.G.comp q) := by
    have h1 := (winv_spec I.G D.b₀ hc).2
    conv_lhs => rw [← h1]
    exact congrArg Prod.snd ((I.G.sec_spec hc).2.2.2 _)
  have hyW : (I.G.dev q).2 ∈ LinearMap.range (Mw (Dl (lab (I.G.pr q))) q).mulVecLin := by
    rw [h.2.2.eqW]
    refine Submodule.mem_sup_right ⟨Fin.snoc (α := fun _ => ℝ) 0 1, ?_⟩
    rw [mulVecLin_apply, relPl, CD2.snocCol_mulVec]
    simp only [Fin.snoc_castSucc, Fin.snoc_last, one_smul]
    rw [show (fun i : Fin (k - 1) => (0 : Fin (k - 1) → ℝ) i) = 0 from rfl, mulVec_zero, zero_add]
  have hv : I.G.vy (I.G.comp q) ∈ Wst (lab (I.G.pr q)) (I.G.comp q) := by
    rw [hfr.2.2, Submodule.mem_comap, I.G.secι_vy hc, ← hy]
    exact hyW
  have h1 := hFA (lab (I.G.pr q)) (I.G.comp q) hc ⟨0, by omega⟩ rfl
    ((hfr.finrank hc).trans hp.symm) hv
  refine ⟨L * (lenY (I := I) (I.G.comp q))⁻¹, mul_pos hL (inv_pos.2 (lenY_pos hc)), ?_⟩
  have h2 : E.Wr (E.rd q).1 0 = L • I.G.secι (I.G.comp q) (frPlus (D.frq q) (E.e q) 0) := by
    rw [EnlIn.Wr, hcL]; rfl
  have h3 : frPlus (D.frq q) (E.e q) 0 = D.frq q ⟨0, by omega⟩ := by
    have h4 : (0 : Fin (p + 1)) = Fin.castSucc ⟨0, by omega⟩ := rfl
    rw [h4, frPlus_castSucc]
  rw [h2, h3]
  have h5 : D.frq q ⟨0, by omega⟩ = _ := h1
  rw [h5, map_smul, map_smul (I.G.secι _), I.G.secι_vy hc, ← hy, map_smul, smul_smul]
  rfl

end First

end Sat17Com

namespace MixRel22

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
open Sat17Mix RelLists76
open Sat10Inc (ELab bwd)
open scoped InnerProductSpace

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)} {𝔐 : SurfaceModel g κ A}

section Steps

variable {I : StratumInputs 𝔐 μ} {Fm : I.RelModelIn} {GD : GeomData I}
    {FI : FlatInputs I.G}
    {Fl : ∀ k, k ≤ I.G.V.N - 2 → Cover.FlatBundle FI 0 → Cover.FlatBundle.bSub FI k} {l : ℕ}
    {hl : l + 2 ≤ I.G.V.N - 2}
    {lab : unitAreaLocus A → Measure (unitAreaLocus A)}
    {Wst : Measure (unitAreaLocus A) → I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)} {p : ℕ}
    {D : GeomAtlas.AtlasData I.G lab Wst p}
    {Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)}
    {ν : Measure (unitAreaLocus A)} [IsFiniteMeasure ν] {hνM : ν (μ.support)ᶜ = 0}
    {hνC : ∀ᵐ x ∂ν, ∀ q : I.G.Mt, I.G.pr q = x → I.G.comp q ∈ I.G.completeC}
    {hL : LabelData ν lab}
    {S : Set (Measure (unitAreaLocus A))} {hS : MeasurableSet S} [Fact (ν (lab ⁻¹' S) ≠ 0)]
    {E : Set (unitAreaLocus A)} {K : MixedConstants} {Irt lamI lamJ γ bud : ℝ} {h : ℕ}
    {dw dq : ℕ} {Pc : CaseParam.PCoord I (Lbl I) dw dq}
    {lq : Lbl I → I.G.Cmp × (Fin I.G.V.dV → ℝ) → Fin dq → ℝ}
    {hlq : Measurable fun x : Lbl I × (I.G.Cmp × (Fin I.G.V.dV → ℝ)) => lq x.1 x.2}
    {Bq : Lbl I → Matrix (Fin dq) (Fin (dq - 1)) ℝ} {hBq : Measurable Bq} {UseFr : Prop}
    {εb : ℝ≥0∞} {εI Cret lamB Cm : ℝ} {Is7 : Sec7Inputs I.G} {hdw : p = dw + 1}
    {Gd : Set (unitAreaLocus A)}
    {HS : StageSrc D GD hL.meas Pc lq hlq Bq (¬ UseFr) ν S Gd} {εg : ℝ≥0∞}
    {Gr : Sat10Rel.StageGraph Fm ν lab S εg}
    (T : StageMixPre I Fm GD FI Fl hl D Wf ν hνM hνC hL S hS E K Irt lamI lamJ γ bud h Pc lq hlq
      Bq hBq UseFr εb εI Cret lamB Cm Is7 hdw Gd HS Gr)

variable {T}

set_option maxHeartbeats 1600000 in
/-- **the first direction of the cube of a row is `c y`, `c > 0`, `c |y| = L_q`** (tex 4377-4394) -/
theorem StageMixPre.len_first {i : Fin T.Qp.Kp} {Eg : ℕ → Set ((ℕ × (atl D Wf).𝒜) × (Fin p → ℝ))}
    {Exc : ℕ → ℕ → Set ((ℕ × (atl D Wf).𝒜) × (Fin p → ℝ))} {N j : ℕ}
    {w : (ℤ × (ℕ × ELab I p)) × (ℕ × (atl D Wf).𝒜)} {t : Fin (p + 1) → ℝ}
    (hGV : ∀ ω ∈ Gd, ∀ j, ω ∈ srcV I FI Fl lab Wst Pc.D (DmL Pc.D lq hlq Bq) (¬ UseFr)
      (iM I.G.V.N l) j)
    (hFA : FirstAt D) (hιs : Sat11Mix.SecIso I.G) (hBon : BadOn (atl D Wf) Gr T.Bad)
    (h : (w, t) ∈ T.Rows i Eg Exc N j) :
    ∃ c : ℝ, 0 < c ∧ T.Qp.Wrp w.1.2 0 = c • toEn I.G T.hd (labRow I.G (atl D Wf)
      (glE D Wf Pc.D (DmL Pc.D lq hlq Bq) w.1.2)) ∧
      c * eucl (labRow I.G (atl D Wf) (glE D Wf Pc.D (DmL Pc.D lq hlq Bq) w.1.2)) = T.Qp.Lq := by
  obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11⟩ := StageMixPre.row_facts hBon h
  have h1 := h.1
  have h2 := h.2.1
  have h3 := h.2.2.1
  set ω := zrP T.Qp.R j (w.1.2, t) with hω
  have hgv := hGV ω h2 j
  have hv' : ((0 : ℤ), ((T.Qp.M (hνM := hνM) (hνC := hνC) HS hdw (T.Z.toV2 T.Bst)).ιp i j ω).1) =
      w.1 := (congrFun (v_W0 (T.Qp.M (hνM := hνM) (hνC := hνC) HS hdw (T.Z.toV2 T.Bst)) i N j)
        ω).symm.trans h3
  have ha : w.1.2 = (rdP T.Qp.R (T.Qp.Ap i) j ω).1 := (congrArg Prod.snd hv').symm
  have hrd : (rdP T.Qp.R (T.Qp.Ap i) j ω).1 = (j, (T.Qp.R.r (Sat10Inc.secAtJ I.G j ω)).1) :=
    T.Qp.rd_hit (T.Qp.mem_A.1 h1).1
  have hcmp : T.Qp.R.cmp (T.Qp.R.r (Sat10Inc.secAtJ I.G j ω)).1 ∈ I.G.completeC := by
    rw [T.Qp.R.hcmp (Sat10Inc.secAtJ I.G j ω) hgv.1.1.2]; exact hgv.1.1.2
  have h4 : T.Qp.Wrp w.1.2 0 = toEn I.G T.hd
      (T.Qp.R.wd (T.Qp.R.r (Sat10Inc.secAtJ I.G j ω)).1 0) := by
    rw [ha, hrd]; exact congrArg (toEn I.G T.hd) (T.Qp.R.dirc_eq hcmp 0)
  obtain ⟨c, hc0, hc⟩ := Sat17Com.first_dir_pos (D := D) hFA T.hd hgv hdw
    (hme := Sat10Inc.measurable_eMix GD hL.meas Pc (DmL Pc.D lq hlq Bq) hlq) (hL := T.Qp.hLq)
  have h5 : T.Qp.Wrp w.1.2 0 = c • toEn I.G T.hd (labRow I.G (atl D Wf)
      (glE D Wf Pc.D (DmL Pc.D lq hlq Bq) w.1.2)) := by
    rw [h4, f10]; exact hc
  refine ⟨c, hc0, h5, ?_⟩
  have h6 := Wr_inner (D := D) T.hd hιs hgv.1 hdw (hme := Sat10Inc.measurable_eMix GD hL.meas Pc
    (DmL Pc.D lq hlq Bq) hlq) (hL := T.Qp.hLq) 0 0
  have h7 : ⟪T.Qp.Wrp w.1.2 0, T.Qp.Wrp w.1.2 0⟫_ℝ = T.Qp.Lq ^ 2 := by
    rw [h4]; exact h6.trans (by simp)
  rw [real_inner_self_eq_norm_sq] at h7
  have h8 : ‖T.Qp.Wrp w.1.2 0‖ = T.Qp.Lq :=
    (pow_left_inj₀ (norm_nonneg _) T.Qp.hLq.le two_ne_zero).1 h7
  rw [← h8, h5, norm_smul, Sat14Mix.norm_toEn, Real.norm_eq_abs, abs_of_pos hc0]

set_option maxHeartbeats 1600000 in
/-- **the displacement of a row is bounded** (tex 4256-4258, 4330-4332: "choosing centers from
actual displacements"), by the compact sets of the two ends -/
theorem StageMixPre.exists_disp_bd {L : Set I.G.Mt} (hLc : IsCompact L) {Ct : TermNum}
    (hLift : ∀ j, T.jl₀ ≤ j → ∀ ω,
      (stageCR (atl D Wf) ν hνM hνC lab S (T.Z.toV2 T.Bst)).ι j ω ∈
        PlaqueAtlasT.hitReg (atl D Wf) j →
      (stageCR (atl D Wf) ν hνM hνC lab S (T.Z.toV2 T.Bst)).ι j ω ∈
        (stageCR (atl D Wf) ν hνM hνC lab S (T.Z.toV2 T.Bst)).Rt →
      (stageCR (atl D Wf) ν hνM hνC lab S (T.Z.toV2 T.Bst)).ι j ω ∉ T.Bad →
        LiftBd I FI Fl hl T.hd lab Pc.D (DmL Pc.D lq hlq Bq) L Ct j ω)
    (hBon : BadOn (atl D Wf) Gr T.Bad) : ∃ B BL : ℝ, 0 ≤ B ∧ 0 ≤ BL ∧
      (∀ q ∈ L, eucl (I.G.dev q).1 ≤ BL ∧ eucl (I.G.dev q).2 ≤ BL) ∧
      ∀ (i : Fin T.Qp.Kp) (Eg : ℕ → Set ((ℕ × (atl D Wf).𝒜) × (Fin p → ℝ)))
        (Exc : ℕ → ℕ → Set ((ℕ × (atl D Wf).𝒜) × (Fin p → ℝ))) (N j : ℕ)
        (w : (ℤ × (ℕ × ELab I p)) × (ℕ × (atl D Wf).𝒜)) (t : Fin (p + 1) → ℝ), T.jl₀ ≤ j →
        (∀ i N N' j, T.Qp.Φg i N j = T.Qp.Φg i N' j) →
        (w, t) ∈ T.Rows i Eg Exc N j → ‖rowD T.Qp i w.1.2 w.2 t‖ ≤ B := by
  obtain ⟨BX, hBX0, hBX⟩ : ∃ BX : ℝ, 0 ≤ BX ∧ ∀ ω ∈ Prod.snd '' Gr.Γg, ω ∈ I.G.good →
      ‖toEn I.G T.hd (rows I.G 0 ω).1‖ ≤ BX := by
    obtain ⟨Lk, hLk, hs⟩ := GD.sec_bdd _ (Gr.hΓ.image continuous_snd)
    obtain ⟨B, hB⟩ := hLk.exists_bound_of_continuousOn (f := fun q => eucl (I.G.dev q).1)
      ((Pencils115.continuous_eucl.comp (continuous_fst.comp I.G.dev_cont))).continuousOn
    refine ⟨max B 0, le_max_right _ _, fun ω hω hg => ?_⟩
    rw [Sat14Mix.norm_toEn, Sat12Mix.rows_zero]
    exact ((le_abs_self _).trans (hB _ (hs ω hω hg.2))).trans (le_max_left _ _)
  obtain ⟨B₁, hB₁⟩ := hLc.exists_bound_of_continuousOn (f := fun q => eucl (I.G.dev q).1)
    ((Pencils115.continuous_eucl.comp (continuous_fst.comp I.G.dev_cont))).continuousOn
  obtain ⟨B₂, hB₂⟩ := hLc.exists_bound_of_continuousOn (f := fun q => eucl (I.G.dev q).2)
    ((Pencils115.continuous_eucl.comp (continuous_snd.comp I.G.dev_cont))).continuousOn
  set BL := max (max B₁ B₂) 0 with hBL
  have hBL0 : 0 ≤ BL := le_max_right _ _
  have hL1 : ∀ q ∈ L, eucl (I.G.dev q).1 ≤ BL ∧ eucl (I.G.dev q).2 ≤ BL := fun q hq =>
    ⟨((le_abs_self _).trans (hB₁ q hq)).trans ((le_max_left _ _).trans (le_max_left _ _)),
      ((le_abs_self _).trans (hB₂ q hq)).trans ((le_max_right _ _).trans (le_max_left _ _))⟩
  refine ⟨‖omCLM (omK (K := K.dc) I.G T.hd)‖ * BL * |T.y'B| * BX + BL, BL, by positivity, hBL0,
    hL1, ?_⟩
  intro i Eg Exc N j w t hj hφ h
  obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11⟩ := StageMixPre.row_facts hBon h
  have hz : (zrP T.Qp.R j (w.1.2, t), w.2) ∈ prSet T.Qp i N j := h.2.2.2.2.2.2.2.2.2.2
  have hω : rowSrc T.Qp w.1.2 t = zrP T.Qp.R j (w.1.2, t) := by
    show zrP T.Qp.R w.1.2.1 (w.1.2, t) = _
    rw [f1]
  have hh : (stageCR (atl D Wf) ν hνM hνC lab S (T.Z.toV2 T.Bst)).ι j (zrP T.Qp.R j (w.1.2, t)) ∈
      PlaqueAtlasT.hitReg (atl D Wf) j :=
    (PlaqueAtlasT.earlyPt_mem_iff (atl D Wf) j _).2 (((atl D Wf).earlyPt_mem_iff j _).2
      (HS.hGd2 _ h.2.1 j).1)
  have hLB := hLift j hj _ hh h.2.2.2.2.2.1 h.2.2.2.2.1
  have hpos : 0 < omCLM (omK I.G T.hd) (cubeRow (T.Qp.X₀p w.1.2) (T.Qp.Wrp w.1.2) t)
      (toEn I.G T.hd (labRow I.G (atl D Wf) w.2)) := by
    rw [f3, form_toEn, labRow_eq_prQ hz]; exact hz.2.2.2.1
  have hlog : Real.exp (-rowB T.Qp w.1.2 w.2 t) = omCLM (omK I.G T.hd)
      (cubeRow (T.Qp.X₀p w.1.2) (T.Qp.Wrp w.1.2) t) (toEn I.G T.hd (labRow I.G (atl D Wf) w.2)) :=
    (congrArg Real.exp (neg_neg _)).trans (Real.exp_log hpos)
  have hP : prP T.Qp i 0 w.1.2.1 (rowSrc T.Qp w.1.2 t, w.2) =
      prP T.Qp i N j (zrP T.Qp.R j (w.1.2, t), w.2) := by
    rw [hω, f1, prP_congr (hφ i 0 N j)]
  have g1 : ‖cubeRow (T.Qp.X₀p w.1.2) (T.Qp.Wrp w.1.2) t‖ ≤ BL := by
    rw [f3, Sat14Mix.norm_toEn]; exact (hL1 _ hLB.hj).1
  have g2 : ‖toEn I.G T.hd (labRow I.G (atl D Wf) w.2)‖ ≤ |T.y'B| := by
    rw [Sat14Mix.norm_toEn]; exact f11.trans (le_abs_self _)
  have g3 := hBX _ f6 f5
  have g4 : ‖toEn I.G T.hd (rows I.G 0 (zrP T.Qp.R j (w.1.2, t))).1‖ ≤ BL := by
    rw [Sat14Mix.norm_toEn, Sat12Mix.rows_zero]; exact (hL1 _ hLB.h0).1
  rw [rowD, hlog, hP, hω]
  refine (norm_sub_le _ _).trans (add_le_add ?_ g4)
  rw [norm_smul]
  refine mul_le_mul ?_ g3 (norm_nonneg _) (by positivity)
  refine ((omCLM (omK I.G T.hd)).le_opNorm₂ _ _).trans ?_
  gcongr

set_option maxHeartbeats 1600000 in
/-- the coefficient `a` of `z₀` in the displacement of a row is bounded by the displacement -/
theorem StageMixPre.ar_le {i : Fin T.Qp.Kp} {j : ℕ}
    {w : (ℤ × (ℕ × ELab I p)) × (ℕ × (atl D Wf).𝒜)} {t : Fin (p + 1) → ℝ} {B : ℝ}
    (hLG : LabGeo D Wf Pc.D (DmL Pc.D lq hlq Bq) (¬ UseFr)
      (glE D Wf Pc.D (DmL Pc.D lq hlq Bq) w.1.2))
    (hB : ‖rowD T.Qp i w.1.2 w.2 t‖ ≤ B) :
    |⟪(T.Geo j ((w.1.1, glE D Wf Pc.D (DmL Pc.D lq hlq Bq) w.1.2), w.2)).z₀,
      qInc D Wf Pc.D (DmL Pc.D lq hlq Bq) T.hd (glE D Wf Pc.D (DmL Pc.D lq hlq Bq) w.1.2)
        (qCrd D Wf Pc.D (DmL Pc.D lq hlq Bq) T.hd Fm (glE D Wf Pc.D (DmL Pc.D lq hlq Bq) w.1.2)
          (mixPr T.Qp Fm i w t).2)⟫_ℝ| ≤ dq * (‖Sat15Rel.prL Fm T.hd‖ * B) := by
  have h1 : ‖(T.Geo j ((w.1.1, glE D Wf Pc.D (DmL Pc.D lq hlq Bq) w.1.2), w.2)).z₀‖ = 1 := by
    show ‖(WithLp.toLp 2 (zL D Wf Pc.D (DmL Pc.D lq hlq Bq) T.hd
      (glE D Wf Pc.D (DmL Pc.D lq hlq Bq) w.1.2)) : En K.d)‖ = 1
    rw [← eucl_eq_norm, zL, eucl_rowCast7]
    exact MixGeo.eucl_zU hLG
  have h2 : ‖rowZq T.Qp i w.1.2 w.2 t‖ ≤ B := by
    rw [rowZq_eq]
    exact (Submodule.norm_starProjection_apply_le _ _).trans hB
  refine (abs_real_inner_le_norm _ _).trans ?_
  rw [h1, one_mul]
  refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
  refine mul_le_mul (norm_qInc_le D Wf Pc.D (DmL Pc.D lq hlq Bq) T.hd _) ?_ (norm_nonneg _)
    (Nat.cast_nonneg _)
  refine (norm_qCrd_le D Wf Pc.D (DmL Pc.D lq hlq Bq) T.hd Fm _ _).trans ?_
  show ‖Sat15Rel.prL Fm T.hd (rowZq T.Qp i w.1.2 w.2 t)‖ ≤ _
  refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
  gcongr

set_option maxHeartbeats 3200000 in
/-- **The step `len` of the rows of a mixed stage** (tex 4377-4404; the length test with the
objects of the stage). Order of the constants: the compact set `L`, the bound `C_c`; then the
constants `Λ` of Lemma 9.7; then the numbers. `hLift, hBon` as in `steps_of_rowSteps`; `hGV`
(proved at the top), `hFA`: the frame of the atlas starts with `y` (`Sat16Mix.firstAt_atlas`);
`hιs`: isometric section coordinates; `hGN` (proved: `size_row`, `Sat16Mix.GeoNum`): the bounds of
`H₀`, `p̂` and of the bracket -/
theorem StageMixPre.exists_len {L : Set I.G.Mt} (hLc : IsCompact L) {Ct : TermNum}
    (hLift : ∀ j, T.jl₀ ≤ j → ∀ ω,
      (stageCR (atl D Wf) ν hνM hνC lab S (T.Z.toV2 T.Bst)).ι j ω ∈
        PlaqueAtlasT.hitReg (atl D Wf) j →
      (stageCR (atl D Wf) ν hνM hνC lab S (T.Z.toV2 T.Bst)).ι j ω ∈
        (stageCR (atl D Wf) ν hνM hνC lab S (T.Z.toV2 T.Bst)).Rt →
      (stageCR (atl D Wf) ν hνM hνC lab S (T.Z.toV2 T.Bst)).ι j ω ∉ T.Bad →
        LiftBd I FI Fl hl T.hd lab Pc.D (DmL Pc.D lq hlq Bq) L Ct j ω)
    (hBon : BadOn (atl D Wf) Gr T.Bad)
    (hGV : ∀ ω ∈ Gd, ∀ j, ω ∈ srcV I FI Fl lab Wst Pc.D (DmL Pc.D lq hlq Bq) (¬ UseFr)
      (iM I.G.V.N l) j)
    (hFA : FirstAt D) (hιs : Sat11Mix.SecIso I.G)
    (hφ : ∀ i N N' j, T.Qp.Φg i N j = T.Qp.Φg i N' j) {BH Bp : ℝ}
    {Cel : ℕ → (ℤ × (ℕ × ELab I p)) × (ℕ × (atl D Wf).𝒜) → Prop}
    (hGN : ∀ (i : Fin T.Qp.Kp) (Eg : ℕ → Set ((ℕ × (atl D Wf).𝒜) × (Fin p → ℝ)))
      (Exc : ℕ → ℕ → Set ((ℕ × (atl D Wf).𝒜) × (Fin p → ℝ))) (N j : ℕ)
      (w : (ℤ × (ℕ × ELab I p)) × (ℕ × (atl D Wf).𝒜)) (t : Fin (p + 1) → ℝ), T.jl₀ ≤ j →
      (w, t) ∈ T.Rows i Eg Exc N j → Cel j w →
      ‖(T.Geo j ((w.1.1, glE D Wf Pc.D (DmL Pc.D lq hlq Bq) w.1.2), w.2)).H₀‖ ≤ BH ∧
      ‖(T.Geo j ((w.1.1, glE D Wf Pc.D (DmL Pc.D lq hlq Bq) w.1.2), w.2)).pv‖ ≤ Bp ∧
      ‖(T.Geo j ((w.1.1, glE D Wf Pc.D (DmL Pc.D lq hlq Bq) w.1.2), w.2)).Br‖ ≤ 2) :
    ∃ Cc : ℝ, ∀ Λ : LenConst I FI Fl hl T.hd ν ((T.chN hLc 1 Cc one_pos).chart l),
      ∃ Kκ Kδ cl Kz Dz : ℝ, 0 < Kκ ∧ 0 ≤ Kδ ∧ 0 < cl ∧ 0 < Kz ∧
      ∀ (i : Fin T.Qp.Kp) (Eg : ℕ → Set ((ℕ × (atl D Wf).𝒜) × (Fin p → ℝ)))
        (Exc : ℕ → ℕ → Set ((ℕ × (atl D Wf).𝒜) × (Fin p → ℝ))) (N j u : ℕ), T.jl₀ ≤ j →
        Λ.u₁ ≤ u → ∀ w, Cel j w → ∀ (Eh : Submodule ℝ (En K.d)) (A₀ : Set (Fin (p + 1) → ℝ)),
        A₀ ⊆ {t | (w, t) ∈ T.Rows i Eg Exc N j} →
        (∀ t ∈ A₀, (mixSpec I FI Fl hl T.hd Λ lab Pc.D (DmL Pc.D lq hlq Bq) p u).IsE j
          (zrP T.Qp.R j (w.1.2, t)) Eh) →
        ∀ t₀, (w, t₀) ∈ T.Rows i Eg Exc N j → ∀ ζ' : ℝ, 0 ≤ ζ' →
          ζ' ≤ Kz * Real.exp (-(Dz * u)) →
        Nonempty (LenRows0 Λ u j
          (T.Geo j ((w.1.1, glE D Wf Pc.D (DmL Pc.D lq hlq Bq) w.1.2), w.2))
          (T.Qp.X₀p w.1.2) (T.Qp.Wrp w.1.2) A₀ (fun t => zrP T.Qp.R j (w.1.2, t))
          ⟪(T.Geo j ((w.1.1, glE D Wf Pc.D (DmL Pc.D lq hlq Bq) w.1.2), w.2)).z₀,
            qInc D Wf Pc.D (DmL Pc.D lq hlq Bq) T.hd (glE D Wf Pc.D (DmL Pc.D lq hlq Bq) w.1.2)
              (qCrd D Wf Pc.D (DmL Pc.D lq hlq Bq) T.hd Fm
                (glE D Wf Pc.D (DmL Pc.D lq hlq Bq) w.1.2) (mixPr T.Qp Fm i w t₀).2)⟫_ℝ
          (Kκ * Real.exp (-(cl * u))) (Kδ * Real.exp (-(cl * u))) ζ') := by
  obtain ⟨B, BL, hB0, hBL0, hL1, hD⟩ := StageMixPre.exists_disp_bd (T := T) hLc hLift hBon
  set aB : ℝ := dq * (‖Sat15Rel.prL Fm T.hd‖ * B) with haB
  have haB0 : 0 ≤ aB := by positivity
  refine ⟨Sat17Com.covK I l (K := K.dc) T.hd * (|BH| * BL + aB * |Bp|), fun Λ => ?_⟩
  set Cq : ℝ := 1 + |pinC I T.C1 * T.C1| + |pairB I * pinC I T.C1 * (absB I * T.C1 * T.Z.Cq)|
    with hCq
  have hCq0 : 0 < Cq := by positivity
  refine ⟨2 * Λ.Cs, (1 + BL / T.Qp.Lq) * |Λ.C|, min Λ.c 1, Cq⁻¹, Λ.D₁ + 2,
    mul_pos two_pos Λ.hCs, ?_, lt_min Λ.hc one_pos, inv_pos.2 hCq0, ?_⟩
  · have := T.Qp.hLq
    positivity
  intro i Eg Exc N j u hj hu w hc Eh A₀ hA hE t₀ ht₀ ζ' hz0 hz
  have hu0 : (0 : ℝ) ≤ u := Nat.cast_nonneg u
  -- the facts of one row
  have hrow : ∀ t, (w, t) ∈ T.Rows i Eg Exc N j → zrP T.Qp.R j (w.1.2, t) ∈ I.G.good ∧
      earlierLift I j (zrP T.Qp.R j (w.1.2, t)) ∈ L ∧
      I.G.comp (earlierLift I j (zrP T.Qp.R j (w.1.2, t))) =
        D.cmpOf (glE D Wf Pc.D (DmL Pc.D lq hlq Bq) w.1.2).2 ∧
      D.cmpOf (glE D Wf Pc.D (DmL Pc.D lq hlq Bq) w.1.2).2 ∈ I.G.completeC ∧
      cubeRow (T.Qp.X₀p w.1.2) (T.Qp.Wrp w.1.2) t = toEn I.G T.hd
        (I.G.dev (earlierLift I j (zrP T.Qp.R j (w.1.2, t)))).1 ∧
      labRow I.G (atl D Wf) (glE D Wf Pc.D (DmL Pc.D lq hlq Bq) w.1.2) =
        (I.G.dev (earlierLift I j (zrP T.Qp.R j (w.1.2, t)))).2 := fun t h => by
    obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11⟩ := StageMixPre.row_facts hBon h
    have hsg := HS.hGd2 _ h.2.1 j
    have hh : (stageCR (atl D Wf) ν hνM hνC lab S (T.Z.toV2 T.Bst)).ι j
        (zrP T.Qp.R j (w.1.2, t)) ∈ PlaqueAtlasT.hitReg (atl D Wf) j :=
      (PlaqueAtlasT.earlyPt_mem_iff (atl D Wf) j _).2 (((atl D Wf).earlyPt_mem_iff j _).2 hsg.1)
    have hLB := hLift j hj _ hh h.2.2.2.2.2.1 h.2.2.2.2.1
    have hv' : ((0 : ℤ), ((T.Qp.M (hνM := hνM) (hνC := hνC) HS hdw (T.Z.toV2 T.Bst)).ιp i j
        (zrP T.Qp.R j (w.1.2, t))).1) = w.1 :=
      (congrFun (v_W0 (T.Qp.M (hνM := hνM) (hνC := hνC) HS hdw (T.Z.toV2 T.Bst)) i N j)
        _).symm.trans h.2.2.1
    have ha : w.1.2 = (rdP T.Qp.R (T.Qp.Ap i) j (zrP T.Qp.R j (w.1.2, t))).1 :=
      (congrArg Prod.snd hv').symm
    have hs : SameEnl D Wf Pc.D (DmL Pc.D lq hlq Bq) (glE D Wf Pc.D (DmL Pc.D lq hlq Bq) w.1.2)
        (PlaqueAtlasT.earlyPt (atl D Wf) j (zrP T.Qp.R j (w.1.2, t))).1 := by
      have := T.Qp.hglS HS hdw h.1
      rwa [← ha] at this
    obtain ⟨k1, k2⟩ := labGeo_early (D := D) (Wf := Wf) hsg hdw
    have hcl : D.cmpOf (glE D Wf Pc.D (DmL Pc.D lq hlq Bq) w.1.2).2 ∈ I.G.completeC := hs.cmp ▸ k2
    refine ⟨f4, hLB.hj, ?_, hcl, f3, f10⟩
    have e : Sat10Inc.secAtJ I.G j (zrP T.Qp.R j (w.1.2, t)) = (atl D Wf).plaqueEv
        ((atl D Wf).earlyPt j (zrP T.Qp.R j (w.1.2, t))) :=
      ((atl D Wf).plaqueEv_earlyPt hsg.1).symm
    show I.G.comp (Sat10Inc.secAtJ I.G j _) = _
    rw [e]
    exact ((atl D Wf).comp_plaqueEv k2).trans hs.cmp.symm
  obtain ⟨r1, r2, r3, r4, r5, r6⟩ := hrow t₀ ht₀
  obtain ⟨g1, g2, g3⟩ := hGN i Eg Exc N j w t₀ hj ht₀ hc
  obtain ⟨c, hc0, hc1, hc2⟩ := StageMixPre.len_first hGV hFA hιs hBon ht₀
  have f7 := (StageMixPre.row_facts hBon ht₀).2.2.2.2.2.2.1
  have hak := StageMixPre.ar_le (T := T) (i := i) (j := j) (w := w) (t := t₀) f7
    (hD i Eg Exc N j w t₀ hj hφ ht₀)
  have hyL : eucl (labRow I.G (atl D Wf) (glE D Wf Pc.D (DmL Pc.D lq hlq Bq) w.1.2)) ≤ BL := by
    rw [r6]; exact (hL1 _ r2).2
  have hLq := T.Qp.hLq
  have hh1 : c⁻¹ ≤ BL / T.Qp.Lq := by
    rw [le_div_iff₀ hLq, inv_mul_le_iff₀ hc0, ← hc2]
    exact mul_le_mul_of_nonneg_left hyL hc0.le
  have hcl1 : Real.exp (-(Λ.c * u)) ≤ Real.exp (-(min Λ.c 1 * u)) :=
    Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right (min_le_left _ _) hu0))
  have hcl2 : Real.exp (-(u : ℝ)) ≤ Real.exp (-(min Λ.c 1 * u)) :=
    Real.exp_le_exp.2 (neg_le_neg (by
      have := mul_le_mul_of_nonneg_right (min_le_right Λ.c 1) hu0
      rwa [one_mul] at this))
  have hci : 0 < c⁻¹ := inv_pos.2 hc0
  refine Sat17Com.lenRows0_mk (K := K.dc) (hd := T.hd) (hLc := hLc) (hδE := one_pos) (hCq := hCq0)
    le_rfl le_rfl Λ hu ⟨_, r2⟩ (Eh := Eh) r4 (fun t ht => ?_) hci (mm := ⌈c⌉₊)
    (by rw [inv_inv]; exact hc1) ?_ ?_ ?_ hz0 ?_ (fun t ht => ?_)
  · obtain ⟨s1, s2, s3, s4, s5, s6⟩ := hrow t (hA ht)
    exact ⟨s1, s2, s3, s5, congrArg (toEn I.G T.hd) s6, (hE t ht).1, (hE t ht).2⟩
  · rw [← div_eq_mul_inv, le_div_iff₀ hc0, one_mul]; exact Nat.le_ceil c
  · have h1 : (⌈c⌉₊ : ℝ) * c⁻¹ ≤ 1 + BL / T.Qp.Lq := by
      have h2 := (Nat.ceil_lt_add_one hc0.le).le
      calc (⌈c⌉₊ : ℝ) * c⁻¹ ≤ (c + 1) * c⁻¹ := mul_le_mul_of_nonneg_right h2 hci.le
        _ = 1 + c⁻¹ := by rw [add_mul, mul_inv_cancel₀ hc0.ne', one_mul]
        _ ≤ _ := by linarith
    have h3 : 0 ≤ (⌈c⌉₊ : ℝ) * c⁻¹ := by positivity
    calc (⌈c⌉₊ : ℝ) * (c⁻¹ * (Λ.C * Real.exp (-Λ.c * u)))
        = ((⌈c⌉₊ : ℝ) * c⁻¹) * (Λ.C * Real.exp (-(Λ.c * u))) := by rw [neg_mul]; ring
      _ ≤ ((⌈c⌉₊ : ℝ) * c⁻¹) * (|Λ.C| * Real.exp (-(min Λ.c 1 * u))) := by
          refine mul_le_mul_of_nonneg_left ?_ h3
          exact (mul_le_mul_of_nonneg_right (le_abs_self _) (Real.exp_pos _).le).trans
            (mul_le_mul_of_nonneg_left hcl1 (abs_nonneg _))
      _ ≤ (1 + BL / T.Qp.Lq) * (|Λ.C| * Real.exp (-(min Λ.c 1 * u))) := by gcongr
      _ = _ := by ring
  · have := Λ.hCs
    gcongr
  · have h1 := mul_le_mul_of_nonneg_left hz hCq0.le
    rwa [← mul_assoc, mul_inv_cancel₀ hCq0.ne', one_mul] at h1
  · obtain ⟨s1, s2, s3, s4, s5, s6⟩ := hrow t (hA ht)
    refine mul_le_mul_of_nonneg_left ?_ Sat17Com.covK_nonneg
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · refine (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul (g1.trans (le_abs_self _)) ?_
        (norm_nonneg _) (abs_nonneg _))
      rw [s5, Sat14Mix.norm_toEn]; exact (hL1 _ s2).1
    · rw [norm_smul]
      exact mul_le_mul hak (g2.trans (le_abs_self _)) (norm_nonneg _) haB0

end Steps

end MixRel22
end RationalBilliards
