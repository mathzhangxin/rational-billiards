/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec10_Mixed.EnlargedCubeFirstDirection

/-!
# The bounds of the objects of a pair at a row, before the forecast

The bounds of tex 4136–4168 for the objects of a pair of labels at a row, and the constants of the
length test of the mixed case, chosen before the forecast.
-/

open MeasureTheory Set Filter Matrix ProbabilityTheory
open scoped ENNReal NNReal MatrixGroups CompactlySupported Topology BoundedContinuousFunction

namespace RationalBilliards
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

set_option maxHeartbeats 1600000 in
/-- **the bounds of the objects of a pair of labels in one cell** (tex 4136-4150, 4166-4184, 4230):
`StageMixPre.size_row` for the data before the forecast -/
theorem StageMixPre.size_rowP
    (T : StageMixPre I Fm GD FI Fl hl D Wf ν hνM hνC hL S hS E K Irt lamI lamJ γ bud h Pc lq hlq
      Bq hBq UseFr εb εI Cret lamB Cm Is7 hdw Gd HS Gr) (hιs : Sat11Mix.SecIso I.G)
    (hp : p = dw + 1) (i : Fin T.M.Kp) {j : ℕ}
    (hj : T.jl₀ ≤ j) {ω : unitAreaLocus A} (h : ω ∈ patchHs (T.M.ιp i) (T.M.Hcp i) j)
    (hgv : ω ∈ srcV I FI Fl lab Wst Pc.D (DmL Pc.D lq hlq Bq) (¬ UseFr) (iM I.G.V.N l) j)
    (hB : T.CR.ι j ω ∉ T.Bad) (hR : T.CR.ι j ω ∈ T.CR.Rt) {N : ℕ}
    {w : (ℤ × T.M.𝒜p) × T.CR.𝒜} (hv : T.M.v i N j ω = w.1)
    (hc : T.Cd.lcode w.2 = T.Cd.lcode ((T.PB i).gl w.1.2)) :
    GeoNum (geoN I K T.hd T.C₁ T.cz T.ct T.δα T.Qp.Lq (p + 1) (p * D.L))
      (mixGeo I (atl D Wf) ν hνM hνC lab S (T.Z.toV2 T.Bst) T.hd
        (mvU I (atl D Wf) D.lbl Pc.D (DmL Pc.D lq hlq Bq) T.hd)
        (ZqF D Wf Pc.D (DmL Pc.D lq hlq Bq) T.hd) T.Nf T.ph T.αf T.z0f j
        (lwP (T.PB i).gl w))
      ((mixObjP I (atl D Wf) ν hνM hνC lab S (T.Z.toV2 T.Bst) T.hd
        (mvU I (atl D Wf) D.lbl Pc.D (DmL Pc.D lq hlq Bq) T.hd)
        (ZqF D Wf Pc.D (DmL Pc.D lq hlq Bq) T.hd) T.Nf T.ph T.αf T.SZ).Δ₀ j
        (lwP (T.PB i).gl w))
      ((mixObjP I (atl D Wf) ν hνM hνC lab S (T.Z.toV2 T.Bst) T.hd
        (mvU I (atl D Wf) D.lbl Pc.D (DmL Pc.D lq hlq Bq) T.hd)
        (ZqF D Wf Pc.D (DmL Pc.D lq hlq Bq) T.hd) T.Nf T.ph T.αf T.SZ).φ j
        (lwP (T.PB i).gl w))
      ((mixObjP I (atl D Wf) ν hνM hνC lab S (T.Z.toV2 T.Bst) T.hd
        (mvU I (atl D Wf) D.lbl Pc.D (DmL Pc.D lq hlq Bq) T.hd)
        (ZqF D Wf Pc.D (DmL Pc.D lq hlq Bq) T.hd) T.Nf T.ph T.αf T.SZ).x j
        (lwP (T.PB i).gl w))
      (T.Qp.X₀p w.1.2) (T.Qp.Wrp w.1.2) (T.αf j ((T.PB i).gl w.1.2)) := by
  obtain ⟨⟨m, a'⟩, b⟩ := w
  have hv' : ((0 : ℤ), (T.M.ιp i j ω).1) = (m, a') :=
    (congrFun (v_W0 T.M i N j) ω).symm.trans hv
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hv'
  have hc' := hc.trans (T.lcode_gl hp i j ω h)
  have hg := hgv.1
  have hh : T.CR.ι j ω ∈ PlaqueAtlasT.hitReg (atl D Wf) j :=
    (PlaqueAtlasT.earlyPt_mem_iff (atl D Wf) j ω).2 (((atl D Wf).earlyPt_mem_iff j ω).2 hg.1)
  have L := T.lowPt hj hg.2.1 hh hR (Or.inl hB)
  have hs := T.splLab hp hj hgv hh hR (Or.inl hB)
  have F := srcFr (K := K) (Wf := Wf) T.hd hg hp (αE := T.αE)
    (pin_src (hd := T.hd) hg hp (T.hpinL j _)).1
  obtain ⟨g1, g2, g3, g4, g5⟩ := sameLab (K := K.dc) T.hd hg hp (T.hglS i j ω h)
  have e2 : T.Cd.al (T.CR.ι j ω).1 = T.αf j ((T.PB i).gl (T.M.ιp i j ω).1) := (g4 (T.αE j)).symm
  have e3 : T.Nf ((T.PB i).gl (T.M.ιp i j ω).1) = T.Nf (T.CR.ι j ω).1 := g5 T.NfE
  have e4 : ZqF D Wf Pc.D (DmL Pc.D lq hlq Bq) T.hd ((T.PB i).gl (T.M.ιp i j ω).1) =
    ZqF D Wf Pc.D (DmL Pc.D lq hlq Bq) T.hd (T.CR.ι j ω).1 := g3
  have e5 : T.ph ((T.PB i).gl (T.M.ιp i j ω).1) = T.ph (T.CR.ι j ω).1 := g4 T.phE
  have hj1 : (T.CR.ι j ω).1.1 = j := congrArg Prod.fst (early_eq (D := D) (Wf := Wf) hg.1)
  have key := size_of_lcode (C := T.Cd) (a := (T.CR.ι j ω).1) T.hcz T.hct (fun _ _ => rfl)
    (fun _ _ => rfl) (fun hq => not_not.1 (of_decide_eq_false hq)) T.hna F T.hCsp hs hc' g1 g2
  have hal := T.al_le hp hj hg hh hR (Or.inl hB)
  have hCs := zero_le_one.trans T.hCsp
  have hcz := T.hcz
  rw [hj1, e2, ← e3, ← e4] at key
  rw [e2] at hal
  obtain ⟨-, h2⟩ := pairFacts_src (hd := T.hd) hg hp (T.hglS i j ω h) (T.hpinL j _)
    (T.hspan i j ω h) (T.hrowC i j ω h)
    (mixFt I.G (atl D Wf) T.hd (mvU I (atl D Wf) D.lbl Pc.D (DmL Pc.D lq hlq Bq) T.hd) b)
    (T.Nf ((T.PB i).gl (T.M.ιp i j ω).1)) (dj j * T.αf j ((T.PB i).gl (T.M.ιp i j ω).1))
  have hy : eucl (rowCast I.G T.hd (labRow I.G (atl D Wf) ((T.PB i).gl (T.M.ιp i j ω).1))) ≤
      T.C₁ := by
    rw [h2, eucl_rowCast7]; exact L.rowy
  have hhit := (T.Qp.mem_A.1 h).1
  have hrd : (T.M.ιp i j ω).1 = (j, (T.Qp.R.r (Sat10Inc.secAtJ I.G j ω)).1) := T.Qp.rd_hit hhit
  have hcmp : T.Qp.R.cmp (T.Qp.R.r (Sat10Inc.secAtJ I.G j ω)).1 ∈ I.G.completeC := by
    rw [T.Qp.R.hcmp (Sat10Inc.secAtJ I.G j ω) hg.1.2]; exact hg.1.2
  have hwn : ∀ k, ‖T.Qp.Wrp (T.M.ιp i j ω).1 k‖ = T.Qp.Lq := fun k => by
    have h3 := Wr_inner (D := D) T.hd hιs hg hp (hme := Sat10Inc.measurable_eMix GD hL.meas Pc
      (DmL Pc.D lq hlq Bq) hlq) (hL := T.Qp.hLq) k k
    have h4 : T.Qp.Wrp (T.M.ιp i j ω).1 k = toEn I.G T.hd
        (T.Qp.R.wd (T.Qp.R.r (Sat10Inc.secAtJ I.G j ω)).1 k) := by
      rw [hrd]; exact congrArg (toEn I.G T.hd) (T.Qp.R.dirc_eq hcmp k)
    have h5 : ‖T.Qp.Wrp (T.M.ιp i j ω).1 k‖ ^ 2 = T.Qp.Lq ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, h4]
      exact h3.trans (ite_eq_left rfl)
    exact (sq_eq_sq₀ (norm_nonneg _) T.Qp.hLq.le).1 h5
  have hrow := rowB_le (C := T.C₁) (by rw [← toEn_apply, Sat14Mix.norm_toEn]; exact L.rowx) hwn
    (T.cubeP_mem i j ω h) (T.hrowC i j ω h)
  refine ⟨hal, key.1, key.2.1.trans ?_, hrow, ?_, ?_, ?_, ?_, ?_, key.2.2⟩
  · exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (add_le_add
      (mul_le_mul_of_nonneg_left hal hcz.le) le_rfl) (Nat.cast_nonneg _)) (by positivity)
  · have h6 := (pinBd_src (D := D) (Wf := Wf) T.hd Pc hlq Bq hg hp hgv.2.1 L).up
    rw [← eucl_rowCast7 I.G T.hd] at h6
    refine le_trans (le_of_eq ?_) h6
    show ‖(WithLp.toLp 2 (T.ph ((T.PB i).gl (T.M.ιp i j ω).1)) : En K.d)‖ = _
    rw [e5, ← eucl_eq_norm]
    exact congrArg eucl ((rowCastL I.G T.hd).apply_symm_apply _).symm
  · show ‖(WithLp.toLp 2 (rowCast I.G T.hd _) : En K.d)‖ ≤ _
    rw [← eucl_eq_norm]; exact hy
  · refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (matN_nonneg _)
      ((eucl_nonneg _).trans hy)) fun v => ?_
    exact phi_le g1 hy v
  · refine norm_barM_le (gram_unit (inj_of_colS_sum (inj_of_gram_unit F.gFZ) ?_))
    rw [colS_fromCols, colS_fromCols]
    exact congrArg₂ (· ⊔ ·) g2 (congrArg colS e4)
  · have h7 := base_le (D := D) (Wf := Wf) (Dq := DmL Pc.D lq hlq Bq) T.hd hιs hg
      (hme := Sat10Inc.measurable_eMix GD hL.meas Pc (DmL Pc.D lq hlq Bq) hlq) (hL := T.Qp.hLq)
    have h8 : (T.PB i).gl (T.M.ιp i j ω).1 =
        (j, Sat10Inc.EnlIn.alC (D := D) (T.Qp.R.r (Sat10Inc.secAtJ I.G j ω)).1) :=
      T.Qp.gl_hit HS hp h
    have h9 : T.Qp.X₀p (T.M.ιp i j ω).1 =
        toEn I.G T.hd (T.Qp.R.x₀ (T.Qp.R.r (Sat10Inc.secAtJ I.G j ω)).1) := by
      rw [hrd]; exact congrArg (toEn I.G T.hd) (T.Qp.R.org_eq hcmp)
    have h10 : ‖T.Qp.X₀p (T.M.ιp i j ω).1‖ ≤ T.C₁ + 2 * ((p + 1 : ℕ) * T.Qp.Lq) :=
      le_trans (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => norm_nonneg _)) hrow
    show ‖(WithLp.toLp 2 (coneMatK I.G (atl D Wf) T.hd ((T.PB i).gl (T.M.ιp i j ω).1) *ᵥ
      Fin.cons 1 0) : En K.d)‖ ≤ T.C₁ + 2 * ((p + 1 : ℕ) * T.Qp.Lq) + p * D.L
    rw [h8]
    refine h7.trans (add_le_add_left ?_ _)
    rw [h9] at h10; exact h10

variable {T}

set_option maxHeartbeats 1600000 in
/-- the bounds of `H₀, p̂` and of the bracket at the rows of one cell (hypothesis `hGN` of
`StageMixPre.exists_len`) -/
theorem StageMixPre.geoNum_rows
    (hGV : ∀ ω ∈ Gd, ∀ j, ω ∈ srcV I FI Fl lab Wst Pc.D (DmL Pc.D lq hlq Bq) (¬ UseFr)
      (iM I.G.V.N l) j) (hιs : Sat11Mix.SecIso I.G)
    (i : Fin T.Qp.Kp) (Eg : ℕ → Set ((ℕ × (atl D Wf).𝒜) × (Fin p → ℝ)))
    (Exc : ℕ → ℕ → Set ((ℕ × (atl D Wf).𝒜) × (Fin p → ℝ))) (N j : ℕ)
    (w : (ℤ × (ℕ × ELab I p)) × (ℕ × (atl D Wf).𝒜)) (t : Fin (p + 1) → ℝ) (hj : T.jl₀ ≤ j)
    (h : (w, t) ∈ T.Rows i Eg Exc N j)
    (hc : (mixDat D Wf Pc.D (DmL Pc.D lq hlq Bq) T.hd T.Qp.px (αS Pc lq) UseFr T.ρb T.cz T.ct).lcode
      w.2 = (mixDat D Wf Pc.D (DmL Pc.D lq hlq Bq) T.hd T.Qp.px (αS Pc lq) UseFr T.ρb T.cz
        T.ct).lcode (glE D Wf Pc.D (DmL Pc.D lq hlq Bq) w.1.2)) :
    ‖(T.Geo j ((w.1.1, glE D Wf Pc.D (DmL Pc.D lq hlq Bq) w.1.2), w.2)).H₀‖ ≤
        (geoN I K T.hd T.C1 T.cz T.ct T.δα T.Qp.Lq (p + 1) (p * D.L)).sz ∧
      ‖(T.Geo j ((w.1.1, glE D Wf Pc.D (DmL Pc.D lq hlq Bq) w.1.2), w.2)).pv‖ ≤
        (geoN I K T.hd T.C1 T.cz T.ct T.δα T.Qp.Lq (p + 1) (p * D.L)).pB ∧
      ‖(T.Geo j ((w.1.1, glE D Wf Pc.D (DmL Pc.D lq hlq Bq) w.1.2), w.2)).Br‖ ≤ 2 := by
  have hz := T.size_rowP hιs hdw i hj (N := N) (w := w) h.1 (hGV _ h.2.1 j) h.2.2.2.2.1
    h.2.2.2.2.2.1 h.2.2.1 hc
  exact ⟨hz.hH, hz.pv, hz.br⟩

/-- **The step `len` of the rows of a mixed stage** (tex 4377-4404), `StageMixPre.exists_len` at
equal cells with the bounds of the objects proved -/
theorem StageMixPre.exists_len' {L : Set I.G.Mt} (hLc : IsCompact L) {Ct : TermNum}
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
    (hφ : ∀ i N N' j, T.Qp.Φg i N j = T.Qp.Φg i N' j) :
    ∃ Cc : ℝ, ∀ Λ : LenConst I FI Fl hl T.hd ν ((T.chN hLc 1 Cc one_pos).chart l),
      ∃ Kκ Kδ cl Kz Dz : ℝ, 0 < Kκ ∧ 0 ≤ Kδ ∧ 0 < cl ∧ 0 < Kz ∧
      ∀ (i : Fin T.Qp.Kp) (Eg : ℕ → Set ((ℕ × (atl D Wf).𝒜) × (Fin p → ℝ)))
        (Exc : ℕ → ℕ → Set ((ℕ × (atl D Wf).𝒜) × (Fin p → ℝ))) (N j u : ℕ), T.jl₀ ≤ j →
        Λ.u₁ ≤ u → ∀ w : (ℤ × (ℕ × ELab I p)) × (ℕ × (atl D Wf).𝒜),
        (mixDat D Wf Pc.D (DmL Pc.D lq hlq Bq) T.hd T.Qp.px (αS Pc lq) UseFr
          T.ρb T.cz T.ct).lcode w.2 = (mixDat D Wf Pc.D (DmL Pc.D lq hlq Bq) T.hd T.Qp.px
            (αS Pc lq) UseFr T.ρb T.cz T.ct).lcode (glE D Wf Pc.D (DmL Pc.D lq hlq Bq) w.1.2) →
        ∀ (Eh : Submodule ℝ (En K.d)) (A₀ : Set (Fin (p + 1) → ℝ)),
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
          (Kκ * Real.exp (-(cl * u))) (Kδ * Real.exp (-(cl * u))) ζ') :=
  StageMixPre.exists_len (T := T) hLc hLift hBon hGV hFA hιs hφ
    (Cel := fun _ w => (mixDat D Wf Pc.D (DmL Pc.D lq hlq Bq) T.hd T.Qp.px (αS Pc lq) UseFr
      T.ρb T.cz T.ct).lcode w.2 = (mixDat D Wf Pc.D (DmL Pc.D lq hlq Bq) T.hd T.Qp.px
        (αS Pc lq) UseFr T.ρb T.cz T.ct).lcode (glE D Wf Pc.D (DmL Pc.D lq hlq Bq) w.1.2))
    (StageMixPre.geoNum_rows hGV hιs)

end Steps

end MixRel22
end RationalBilliards
