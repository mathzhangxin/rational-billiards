/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Strata.C23_AreaQuadratic
import RationalBilliards.Strata.C11_LSurface

/-!
# Construction of a stratum, 24: the area at the surface of the L

* `IsPC.homog`: the area polynomial of a period chart is homogeneous of degree two;
* **`Dims.area_near`**: near the L, with `v` the change of the periods, the area is
  `Σ_i Im (conj (w_i + V_i) (i h_i + H_i))` over the three rectangles, `V_i`, `H_i` the changes of
  the horizontal and vertical sides (tex 5656–5658 at `v = 0`);
* **`Dims.rb_chart`**: so in the period charts at the L the area is the Riemann bilinear form of an
  integral basis, `P = Dims.Pm`.

No `sorry`, no axiom.
-/

open Set Filter Topology Metric MeasureTheory Dynamics
open scoped Manifold MatrixGroups ENNReal

namespace RationalBilliards
namespace Sat19

open Sec13 Sat12Com Sat13

set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

section Homog

variable {S₀ : Type} [TopologicalSpace S₀] [T2Space S₀] [CompactSpace S₀] [ConnectedSpace S₀]
  [bc : ChartedSpace ℂ S₀] [IsManifold 𝓘(ℝ, ℂ) ((⊤ : ℕ∞) : WithTop ℕ∞) S₀] {m : ℕ}
  {p₀ : Fin m → S₀} {κ : Fin m → ℕ} {d : ℕ} {γ : Fin d → ℝ → S₀} {θ : Fin d → FF S₀}

/-- **the area polynomial is homogeneous of degree two** -/
theorem IsPC.homog (C : Coord p₀ γ θ) {e : OpenPartialHomeomorph (Sp p₀ κ) (Fin d → ℂ)}
    (he : IsPC γ θ e) {x₀ : Sp p₀ κ} (hx₀ : x₀ ∈ e.source) {f : (Fin d → ℂ) → ℝ} (hf : QP f)
    (hfa : ∀ x ∈ e.source, ar x = f (e x)) (r : ℝ) (w : Fin d → ℂ) :
    f (r • w) = r ^ 2 * f w := by
  have hsq : ∀ w, QP fun r : ℝ => r ^ 2 * f w := fun w =>
    ⟨0, 0, LinearMap.mk₂ ℝ (fun r s : ℝ => r * s * f w) (fun _ _ _ => by ring)
      (fun _ _ _ => by simp only [smul_eq_mul]; ring) (fun _ _ _ => by ring)
      (fun _ _ _ => by simp only [smul_eq_mul]; ring), fun r => by
        simp only [LinearMap.zero_apply, zero_add, LinearMap.mk₂_apply]; ring⟩
  -- on the chart
  have h1 : ∀ x ∈ e.source, ∀ r : ℝ, f (r • e x) = r ^ 2 * f (e x) := by
    intro x hx
    have h2 : QP fun r : ℝ => f (r • e x) :=
      hf.comp_linear (LinearMap.toSpanSingleton ℝ (Fin d → ℂ) (e x))
    refine h2.eq_of_eventually (v₀ := (1 : ℝ)) (hsq (e x)) ?_
    have h3 := he.rsm_linear C hx
    rw [nhds_subtype_eq_comap, eventually_comap] at h3
    filter_upwards [h3, lt_mem_nhds (zero_lt_one' ℝ)] with r a1 a2
    obtain ⟨b1, b2⟩ := a1 ⟨r, a2⟩ rfl
    have b3 := hfa _ b1
    rw [ar_rsm, b2, hfa x hx] at b3
    exact b3.symm
  have h2 : QP fun w => r ^ 2 * f w := by
    obtain ⟨c, l, q, h⟩ := hf
    exact ⟨r ^ 2 * c, r ^ 2 • l, r ^ 2 • q, fun v => by
      simp only [h, LinearMap.smul_apply, smul_eq_mul]; ring⟩
  refine (hf.comp_linear (r • LinearMap.id)).eq_of_eventually (v₀ := e x₀) h2 ?_ w
  filter_upwards [e.open_target.mem_nhds (e.map_source hx₀)] with w hw
  have h3 := h1 (e.symm w) (e.map_target hw) r
  rwa [e.right_inv hw] at h3

end Homog

end Sat19

namespace PolySystem.Dims

open Sec13 Sat12Com Sat13 Sat18 Sat19 Three

set_option linter.style.haveILetI false

/-- (D) the change of the horizontal sides -/
def Vh (v : Fin 4 → ℂ) (i : Fin 3) : ℂ := ∑ k, v k * Ad k i
/-- (D) the change of the vertical sides -/
def Hh (v : Fin 4 → ℂ) (i : Fin 3) : ℂ := ∑ k, v k * Bd k i

variable (D : Dims)

/-- (D) the map of a rectangle to the plane of the changed structure -/
noncomputable def Ph (v : Fin 4 → ℂ) (i : Fin 3) (z : ℂ) : ℂ :=
  z + ∑ k, v k * D.qf (Ad k) (Bd k) i z

/-- (D) the derivative in the horizontal direction -/
noncomputable def dX (v : Fin 4 → ℂ) (i : Fin 3) (x : ℝ) : ℂ :=
  1 + Vh v i * ((deriv bmp (x / D.wd i) / D.wd i : ℝ) : ℂ)
/-- (D) the derivative in the vertical direction -/
noncomputable def dY (v : Fin 4 → ℂ) (i : Fin 3) (y : ℝ) : ℂ :=
  Complex.I + Hh v i * ((deriv bmp (y / D.hg i) / D.hg i : ℝ) : ℂ)

lemma hasDerivAt_bmp (t : ℝ) : HasDerivAt bmp (deriv bmp t) t :=
  (contDiff_bmp.differentiable one_ne_zero t).hasDerivAt

lemma hasFDerivAt_ph (v : Fin 4 → ℂ) (i : Fin 3) (z : ℂ) : HasFDerivAt (D.Ph v i)
    (Complex.reCLM.smulRight (D.dX v i z.re) + Complex.imCLM.smulRight (D.dY v i z.im)) z := by
  have e : D.Ph v i = fun z => (((z.re : ℝ) : ℂ) + Vh v i * ((bmp (z.re / D.wd i) : ℝ) : ℂ)) +
      (Complex.I * ((z.im : ℝ) : ℂ) + Hh v i * ((bmp (z.im / D.hg i) : ℝ) : ℂ)) := by
    funext z
    simp only [Ph, qf, Vh, Hh, Finset.sum_mul, mul_add, Finset.sum_add_distrib]
    have h1 : z = ((z.re : ℝ) : ℂ) + Complex.I * ((z.im : ℝ) : ℂ) := by
      rw [mul_comm]; exact (Complex.re_add_im z).symm
    conv_lhs => rw [show z + _ = (((z.re : ℝ) : ℂ) + Complex.I * ((z.im : ℝ) : ℂ)) + _ from
      congrArg (· + _) h1]
    simp only [mul_assoc]
    ring
  have hx : HasDerivAt (fun x : ℝ => ((x : ℝ) : ℂ) + Vh v i * ((bmp (x / D.wd i) : ℝ) : ℂ))
      (D.dX v i z.re) z.re := by
    have h1 := ((hasDerivAt_bmp (z.re / D.wd i)).comp z.re
      ((hasDerivAt_id z.re).div_const (D.wd i))).ofReal_comp.const_mul (Vh v i)
    refine ((hasDerivAt_id z.re).ofReal_comp.add h1).congr_deriv ?_
    simp [dX, div_eq_mul_inv]
  have hy : HasDerivAt (fun y : ℝ => Complex.I * ((y : ℝ) : ℂ) +
      Hh v i * ((bmp (y / D.hg i) : ℝ) : ℂ)) (D.dY v i z.im) z.im := by
    have h1 := ((hasDerivAt_bmp (z.im / D.hg i)).comp z.im
      ((hasDerivAt_id z.im).div_const (D.hg i))).ofReal_comp.const_mul (Hh v i)
    refine (((hasDerivAt_id z.im).ofReal_comp.const_mul Complex.I).add h1).congr_deriv ?_
    simp [dY, div_eq_mul_inv]
  rw [e]
  refine ((hx.hasFDerivAt.comp z Complex.reCLM.hasFDerivAt).add
    (hy.hasFDerivAt.comp z Complex.imCLM.hasFDerivAt)).congr_fderiv ?_
  ext u
  simp

/-- the integrals of the derivatives over the sides -/
lemma integral_dX (v : Fin 4 → ℂ) (i : Fin 3) :
    ∫ x in Ioo 0 (D.wd i), D.dX v i x = D.wd i + Vh v i := by
  have hw := D.wd_pos i
  have hd : ∀ x : ℝ, HasDerivAt (fun x : ℝ => ((x : ℝ) : ℂ) +
      Vh v i * ((bmp (x / D.wd i) : ℝ) : ℂ)) (D.dX v i x) x := fun x => by
    have h1 := ((hasDerivAt_bmp (x / D.wd i)).comp x
      ((hasDerivAt_id x).div_const (D.wd i))).ofReal_comp.const_mul (Vh v i)
    refine ((hasDerivAt_id x).ofReal_comp.add h1).congr_deriv ?_
    simp [dX, div_eq_mul_inv]
  have hc : Continuous (D.dX v i) := by
    have h1 : Continuous (deriv bmp) := contDiff_bmp.continuous_deriv le_rfl
    unfold dX; fun_prop
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hw.le,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x) (hc.intervalIntegrable _ _),
    div_self hw.ne', bmp_one (by norm_num), zero_div, bmp_zero (by norm_num)]
  simp

lemma integral_dY (v : Fin 4 → ℂ) (i : Fin 3) :
    ∫ y in Ioo 0 (D.hg i), D.dY v i y = Complex.I * D.hg i + Hh v i := by
  have hw := D.hg_pos i
  have hd : ∀ x : ℝ, HasDerivAt (fun x : ℝ => Complex.I * ((x : ℝ) : ℂ) +
      Hh v i * ((bmp (x / D.hg i) : ℝ) : ℂ)) (D.dY v i x) x := fun x => by
    have h1 := ((hasDerivAt_bmp (x / D.hg i)).comp x
      ((hasDerivAt_id x).div_const (D.hg i))).ofReal_comp.const_mul (Hh v i)
    refine (((hasDerivAt_id x).ofReal_comp.const_mul Complex.I).add h1).congr_deriv ?_
    simp [dY, div_eq_mul_inv]
  have hc : Continuous (D.dY v i) := by
    have h1 : Continuous (deriv bmp) := contDiff_bmp.continuous_deriv le_rfl
    unfold dY; fun_prop
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hw.le,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x) (hc.intervalIntegrable _ _),
    div_self hw.ne', bmp_one (by norm_num), zero_div, bmp_zero (by norm_num)]
  simp

lemma cont_dX (v : Fin 4 → ℂ) (i : Fin 3) : Continuous (D.dX v i) := by
  have h1 : Continuous (deriv bmp) := contDiff_bmp.continuous_deriv le_rfl
  unfold dX; fun_prop

lemma cont_dY (v : Fin 4 → ℂ) (i : Fin 3) : Continuous (D.dY v i) := by
  have h1 : Continuous (deriv bmp) := contDiff_bmp.continuous_deriv le_rfl
  unfold dY; fun_prop

/-- **the area of a changed rectangle** -/
lemma integral_rect (v : Fin 4 → ℂ) (i : Fin 3) :
    ∫ z in D.surf.piece i, ((starRingEnd ℂ) (D.dX v i z.re) * D.dY v i z.im).im =
      ((starRingEnd ℂ) (D.wd i + Vh v i) * (Complex.I * D.hg i + Hh v i)).im := by
  have hiX : IntegrableOn (D.dX v i) (Ioo 0 (D.wd i)) :=
    ((D.cont_dX v i).integrableOn_Icc (a := 0) (b := D.wd i)).mono_set Ioo_subset_Icc_self
  have hiY : IntegrableOn (D.dY v i) (Ioo 0 (D.hg i)) :=
    ((D.cont_dY v i).integrableOn_Icc (a := 0) (b := D.hg i)).mono_set Ioo_subset_Icc_self
  have hpre : D.surf.piece i =
      Complex.measurableEquivRealProd ⁻¹' (Ioo 0 (D.wd i) ×ˢ Ioo 0 (D.hg i)) := rfl
  have h1 : ∫ z in D.surf.piece i, ((starRingEnd ℂ) (D.dX v i z.re) * D.dY v i z.im) =
      ∫ q in Ioo 0 (D.wd i) ×ˢ Ioo 0 (D.hg i), (starRingEnd ℂ) (D.dX v i q.1) * D.dY v i q.2 := by
    rw [hpre]
    exact Complex.volume_preserving_equiv_real_prod.setIntegral_preimage_emb
      Complex.measurableEquivRealProd.measurableEmbedding
      (fun q : ℝ × ℝ => (starRingEnd ℂ) (D.dX v i q.1) * D.dY v i q.2) _
  have hc : IntegrableOn (fun z : ℂ => (starRingEnd ℂ) (D.dX v i z.re) * D.dY v i z.im)
      (D.surf.piece i) := by
    have h2 : Continuous fun z : ℂ => (starRingEnd ℂ) (D.dX v i z.re) * D.dY v i z.im :=
      (Complex.continuous_conj.comp ((D.cont_dX v i).comp Complex.continuous_re)).mul
        ((D.cont_dY v i).comp Complex.continuous_im)
    have h3 : IsCompact (closure (D.surf.piece i)) :=
      (D.geoSys.surf.wellFormed.isBounded i).isCompact_closure
    exact (h2.continuousOn.integrableOn_compact h3).mono_set subset_closure
  have h4 : ∫ z in D.surf.piece i, ((starRingEnd ℂ) (D.dX v i z.re) * D.dY v i z.im).im =
      (∫ z in D.surf.piece i, ((starRingEnd ℂ) (D.dX v i z.re) * D.dY v i z.im)).im :=
    Complex.imCLM.integral_comp_comm hc
  rw [h4, h1, Measure.volume_eq_prod, setIntegral_prod_mul
    (fun x => (starRingEnd ℂ) (D.dX v i x)) (D.dY v i), integral_conj, D.integral_dX,
    D.integral_dY]

variable {γ : Fin 4 → ℝ → D.Sf} {θ : Fin 4 → FF D.Sf} {ε : ℝ}
  {F : (Fin 4 → ℂ) → TranslationStructure D.Sf D.zero (![2] : Fin 1 → ℕ)}

/-- the inverse of the chart of a rectangle -/
lemma pc_symm {i : Fin 3} {z : ℂ} (hz : z ∈ D.surf.piece i) :
    (D.geoSys.pieceChart i).symm z = Jm D.geoSys D.zero i z := by
  rw [jm_eq (subset_closure hz)]
  have h1 := D.geoSys.pieceChart_pt hz
  have h2 : D.geoSys.pt i z (subset_closure hz) ∈ (D.geoSys.pieceChart i).source :=
    D.geoSys.mem_pieceChart_source.2 ⟨z, hz, rfl⟩
  conv_lhs => rw [← h1]
  exact (D.geoSys.pieceChart i).left_inv h2

lemma pc_c1 (i : Fin 3) {z : ℂ} (hz : z ∈ (D.geoSys.pieceChart i).target) :
    ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 (D.geoSys.pieceChart i).symm z :=
  contMDiffAt_nat_symm D.trans (D.geoSys.pieceChart_mem i) hz

/-- the form of a changed structure in a rectangle -/
lemma cvL_piece (hF : LinFam D.trans θ ε F)
    (hθ : ∀ a i, ∀ w ∈ Vc D.surf i, ∀ w' ∈ Vc D.surf i,
      fP (θ a) (fun t => Jm D.geoSys D.zero i (sg w w' t)) =
        D.qf (Ad a) (Bd a) i w' - D.qf (Ad a) (Bd a) i w)
    {v : Fin 4 → ℂ} (hv : ‖v‖ < ε) {i : Fin 3} {z : ℂ} (hz : z ∈ D.surf.piece i) :
    cvL (F v) (D.geoSys.pieceChart i) z = Complex.reCLM.smulRight (D.dX v i z.re) +
      Complex.imCLM.smulRight (D.dY v i z.im) := by
  set c := D.geoSys.pieceChart i with hcd
  have hzt : z ∈ c.target := by rw [hcd, D.geoSys.pieceChart_target]; exact hz
  have hzV : z ∈ Vc D.surf i := piece_sub_vc D.geoSys i hz
  have hOp := (D.geoSys.surf.wellFormed.isOpen i).mem_nhds hz
  have hs := HD.of_contMDiffAt (D.pc_c1 i hzt)
  have hsJ : ∀ᶠ w in 𝓝 z, c.symm w = Jm D.geoSys D.zero i w := by
    filter_upwards [hOp] with w hw using D.pc_symm hw
  -- the position is a primitive of the form
  have h1 : ch (cv D.trans) c z = ContinuousLinearMap.id ℝ ℂ := by
    have hx : c.symm z ∈ (D.geoSys.pieceFlat D.zero i).source := by
      rw [D.pc_symm hz, jm_eq (subset_closure hz)]
      refine D.geoSys.mem_pieceFlat hz ?_
      rw [← jm_eq (p₀ := D.zero) (subset_closure hz)]; exact D.one.notMem hzV
    have h2 : HD c (cv D.trans (c.symm z)) (c.symm z) := isPrimAt_iff.1
      ((D.geoSys.flatChart_piece D.zero_spec.1 D.zero_order.1 D.zero_order.2 i).prim _ hx)
    have h3 := h2.comp hs
    have h4 : HD (fun w => c (c.symm w)) (ContinuousLinearMap.id ℝ ℂ) z :=
      (HD.id z).congr (by
        filter_upwards [c.open_target.mem_nhds hzt] with w hw using c.right_inv hw)
    exact h3.unique h4
  -- the dual forms
  have h2 : ∀ k, HD (D.qf (Ad k) (Bd k) i) (ch (θ k) c z) z := fun k => by
    obtain ⟨f, -, hf⟩ := (hF.mem k).1 (c.symm z)
    have h3 := hf.self_of_nhds.comp hs
    have h4 : ∀ᶠ w in 𝓝 z, D.qf (Ad k) (Bd k) i w =
        f (c.symm w) + (D.qf (Ad k) (Bd k) i z - f (c.symm z)) := by
      have h5 := (D.one.good i).near (hF.mem k).1 hzV (f := f) (by rwa [← D.pc_symm hz])
      rw [eventually_nhdsWithin_iff] at h5
      filter_upwards [h5, hOp, hsJ] with w a1 a2 a3
      have a4 := a1 (piece_sub_vc D.geoSys i a2)
      rw [hθ k i z hzV w (piece_sub_vc D.geoSys i a2), ← a3, ← D.pc_symm hz] at a4
      linear_combination a4
    have h6 := h3.add (HD.const (D.qf (Ad k) (Bd k) i z - f (c.symm z)) z)
    rw [add_zero] at h6
    exact h6.congr h4
  have h3 : HasFDerivAt (D.Ph v i) (cvL (F v) c z) z := by
    have h4 : cvL (F v) c z = ContinuousLinearMap.id ℝ ℂ + ∑ k, v k • ch (θ k) c z := by
      rw [← ch_cv, hF.cv_eq v hv, ← h1]
      ext u
      change cv D.trans (c.symm z) (dm c.symm z u) + Sec13.lin θ v (c.symm z) (dm c.symm z u) = _
      rw [lin_apply]
      simp [ch]
    rw [h4]
    refine (hasFDerivAt_id z).add (HasFDerivAt.fun_sum fun k _ => ?_)
    exact hd_iff.1 ((h2 k).const_smul (v k))
  exact h3.unique (D.hasFDerivAt_ph v i z)

/-- **the density of the area of a changed structure in a rectangle** -/
lemma abs_det_piece (hF : LinFam D.trans θ ε F)
    (hθ : ∀ a i, ∀ w ∈ Vc D.surf i, ∀ w' ∈ Vc D.surf i,
      fP (θ a) (fun t => Jm D.geoSys D.zero i (sg w w' t)) =
        D.qf (Ad a) (Bd a) i w' - D.qf (Ad a) (Bd a) i w)
    {v : Fin 4 → ℂ} (hv : ‖v‖ < ε) {i : Fin 3} {z : ℂ} (hz : z ∈ D.surf.piece i) :
    |(cvL (F v) (D.geoSys.pieceChart i) z).det| =
      ((starRingEnd ℂ) (D.dX v i z.re) * D.dY v i z.im).im := by
  set c := D.geoSys.pieceChart i with hc
  have h1 := abs_det_add (L₀ := cvL D.trans c z) (η := ch (Sec13.lin θ v) c z)
    fun u => hF.small v hv (c.symm z) (dm c.symm z u)
  have h0 : ‖(0 : Fin 4 → ℂ)‖ < ε := by rw [norm_zero]; exact hF.pos
  have h2 : cvL D.trans c z = ContinuousLinearMap.id ℝ ℂ := by
    have h3 := D.cvL_piece hF hθ h0 hz
    rw [← hc, ← ch_cv, hF.cv_zero, ch_cv] at h3
    rw [h3]
    ext u
    simp [dX, dY, Vh, Hh]
  have h3 : cvL D.trans c z + ch (Sec13.lin θ v) c z = cvL (F v) c z := by
    rw [← ch_cv, ← ch_cv, hF.cv_eq v hv]; rfl
  have h4 : (ContinuousLinearMap.id ℝ ℂ).det = 1 := by rw [det_plane]; simp
  rw [h3, h2, h4, show sgn 1 = 1 by simp [sgn], one_mul] at h1
  rw [h1, D.cvL_piece hF hθ hv hz]
  simp [bd, Complex.mul_im]
  ring

/-- **the area near the L** -/
theorem area_near (hF : LinFam D.trans θ ε F)
    (hθ : ∀ a i, ∀ w ∈ Vc D.surf i, ∀ w' ∈ Vc D.surf i,
      fP (θ a) (fun t => Jm D.geoSys D.zero i (sg w w' t)) =
        D.qf (Ad a) (Bd a) i w' - D.qf (Ad a) (Bd a) i w)
    {v : Fin 4 → ℂ} (hv : ‖v‖ < ε) : (flatArea (F v)).toReal =
      ∑ i, ((starRingEnd ℂ) (D.wd i + Vh v i) * (Complex.I * D.hg i + Hh v i)).im := by
  letI : MeasurableSpace D.Sf := borel D.Sf
  haveI : BorelSpace D.Sf := ⟨rfl⟩
  set μ := energyMeas (F v) (F v).ω with hμ
  have hnull : μ D.geoSys.bdry = 0 := by
    have h1 : energyMeas D.trans D.trans.ω D.geoSys.bdry = 0 :=
      D.geoSys.null_bdry (energyMeas_spec D.trans D.trans.ω)
    have h2 := meas_le (a := D.trans) (b := F v) (M := 3 / 2) (fun x u => by
      rw [hF.cv_eq v hv]
      refine (norm_add_le (cv D.trans x u) (Sec13.lin θ v x u)).trans ?_
      have := hF.small v hv x u
      linarith) D.geoSys.isClosed_bdry.measurableSet
    rw [h1, mul_zero] at h2
    exact le_antisymm h2 bot_le
  have hpiece : ∀ i, μ (D.geoSys.pieceChart i).source = ENNReal.ofReal
      (((starRingEnd ℂ) (D.wd i + Vh v i) * (Complex.I * D.hg i + Hh v i)).im) := fun i => by
    have hO := D.geoSys.surf.wellFormed.isOpen i
    rw [hμ, meas_chart' (F v) (fun z hz => D.pc_c1 i hz) subset_rfl
      (D.geoSys.pieceChart i).open_source.measurableSet,
      (D.geoSys.pieceChart i).image_source_eq_target, D.geoSys.pieceChart_target,
      ← D.integral_rect v i]
    have hval : ∀ z ∈ D.surf.piece i, |(cvL (F v) (D.geoSys.pieceChart i) z).det| =
        ((starRingEnd ℂ) (D.dX v i z.re) * D.dY v i z.im).im := fun z hz =>
      D.abs_det_piece hF hθ hv hz
    have h5 : ContinuousOn (fun z : ℂ => ((starRingEnd ℂ) (D.dX v i z.re) * D.dY v i z.im).im)
        (closure (D.surf.piece i)) := by
      refine Continuous.continuousOn ?_
      exact Complex.continuous_im.comp
        ((Complex.continuous_conj.comp ((D.cont_dX v i).comp Complex.continuous_re)).mul
          ((D.cont_dY v i).comp Complex.continuous_im))
    rw [ofReal_integral_eq_lintegral_ofReal
      ((h5.integrableOn_compact
        (D.geoSys.surf.wellFormed.isBounded i).isCompact_closure).mono_set subset_closure)
      ((ae_restrict_iff' hO.measurableSet).2 (Eventually.of_forall fun z hz => by
        exact (abs_nonneg _).trans_eq (hval z hz)))]
    exact setLIntegral_congr_fun hO.measurableSet fun z hz => by
      rw [hval z hz]
  have hnn' : ∀ i, 0 ≤ ((starRingEnd ℂ) (D.wd i + Vh v i) * (Complex.I * D.hg i + Hh v i)).im :=
    fun i => by
      rw [← D.integral_rect v i]
      refine setIntegral_nonneg (D.geoSys.surf.wellFormed.isOpen i).measurableSet fun z hz => ?_
      rw [← D.abs_det_piece hF hθ hv hz]; exact abs_nonneg _
  have hsum : flatArea (F v) = ∑ i, μ (D.geoSys.pieceChart i).source := by
    have h2 : μ univ = μ (⋃ i, (D.geoSys.pieceChart i).source) := by
      refine le_antisymm ?_ (measure_mono (subset_univ _))
      rw [← D.geoSys.cover]
      refine (measure_union_le _ _).trans ?_
      rw [hnull, zero_add]
    change μ univ = _
    rw [h2, measure_iUnion (fun i j hij => D.geoSys.disjoint_source hij)
      (fun i => (D.geoSys.pieceChart i).open_source.measurableSet), tsum_fintype]
  rw [hsum, ENNReal.toReal_sum fun i _ => by rw [hpiece]; exact ENNReal.ofReal_ne_top]
  exact Finset.sum_congr rfl fun i _ => by rw [hpiece, ENNReal.toReal_ofReal (hnn' i)]

/-- (D) the integral basis: `a₁` the bottom of the rectangle `0`, `a₂` that of `1`, `b₁` the two
heights of the first column together, `b₂` the height of the rectangle `0` (the periods along the
loops `2`, `3` are minus the heights) -/
def Pm : Matrix (Fin 4) (Fin 4) ℤ := !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, -1, -1; 0, 0, -1, 0]

/-- its inverse -/
def Pi' : Matrix (Fin 4) (Fin 4) ℤ := !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 0, -1; 0, 0, -1, 1]

/-- (D) the integral basis as an invertible matrix -/
def Pg : Matrix.GeneralLinearGroup (Fin 4) ℤ := ⟨Pm, Pi', by decide, by decide⟩

lemma vh_eq (v : Fin 4 → ℂ) : Vh v 0 = v 0 ∧ Vh v 1 = v 1 ∧ Vh v 2 = v 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [Vh, Fin.sum_univ_four, Ad]

lemma hh_eq (v : Fin 4 → ℂ) : Hh v 0 = -v 2 ∧ Hh v 1 = -v 2 ∧ Hh v 2 = -v 3 := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [Hh, Fin.sum_univ_four, Bd]

/-- the bilinear form of the basis is the sum over the rectangles -/
lemma rb_eq (w : Fin 4 → ℂ) :
    rb 2 Pm (by norm_num) w = ∑ i, ((starRingEnd ℂ) (Vh w i) * Hh w i).im := by
  obtain ⟨a1, a2, a3⟩ := vh_eq w
  obtain ⟨b1, b2, b3⟩ := hh_eq w
  rw [Fin.sum_univ_three, a1, a2, a3, b1, b2, b3, rb, riemannBilinearArea_def, Fin.sum_univ_two]
  simp [Fin.sum_univ_four, Pm, Complex.mul_im]
  ring

/-- **in a period chart at the L the area is the Riemann bilinear form of an integral basis** -/
theorem rb_chart (C : Coord D.zero γ θ)
    (hθ : ∀ a i, ∀ w ∈ Vc D.surf i, ∀ w' ∈ Vc D.surf i,
      fP (θ a) (fun t => Jm D.geoSys D.zero i (sg w w' t)) =
        D.qf (Ad a) (Bd a) i w' - D.qf (Ad a) (Bd a) i w)
    {e : OpenPartialHomeomorph (Sp D.zero (![2] : Fin 1 → ℕ)) (Fin 4 → ℂ)} (he : IsPC γ θ e)
    (hx : mkS D.trans ∈ e.source) : Rb 2 (by norm_num) e := by
  -- it is enough to treat the chart centred at the L
  obtain ⟨e₀, ε, ρ, F, hF, hρ, hρε, hs, hx₀, hp⟩ := exists_chart C D.trans
  have he₀ : IsPC γ θ e₀ := ⟨D.trans, ε, ρ, F, hF, hρ, hρε, hs, hp⟩
  refine he.rb_transfer C he₀ ?_ hx hx₀
  obtain ⟨f, hf, hfa⟩ := he₀.area C
  let per : Fin 4 → ℂ := fun j => D.trans.pathPeriod (γ j)
  let R : (Fin 4 → ℂ) → ℝ := rb 2 Pm (by norm_num)
  have hR : QP R := qp_rb 2 Pm _
  have hRh : ∀ (r : ℝ) w, R (r • w) = r ^ 2 * R w := fun r w => by
    have h1 : ∀ w i, Vh (r • w) i = (r : ℂ) * Vh w i := fun w i => by
      simp only [Vh, Finset.mul_sum, Pi.smul_apply, Complex.real_smul, mul_assoc]
    have h2 : ∀ w i, Hh (r • w) i = (r : ℂ) * Hh w i := fun w i => by
      simp only [Hh, Finset.mul_sum, Pi.smul_apply, Complex.real_smul, mul_assoc]
    simp only [R, rb_eq, h1, h2, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [Complex.mul_im, Complex.mul_re]
    ring
  -- the vector of the sides of the L
  let w₀ : Fin 4 → ℂ := ![D.wd 0, D.wd 1, -(Complex.I * D.hg 0), -(Complex.I * D.hg 2)]
  have hG : ∀ v, ∑ i, ((starRingEnd ℂ) (D.wd i + Vh v i) * (Complex.I * D.hg i + Hh v i)).im =
      R (v + w₀) := fun v => by
    have k1 : ∀ i, Vh (v + w₀) i = D.wd i + Vh v i := fun i => by
      obtain ⟨a1, a2, a3⟩ := vh_eq v
      obtain ⟨b1, b2, b3⟩ := vh_eq (v + w₀)
      fin_cases i
      · change Vh (v + w₀) 0 = D.wd 0 + Vh v 0
        rw [b1, a1]; simp [w₀]; ring
      · change Vh (v + w₀) 1 = D.wd 1 + Vh v 1
        rw [b2, a2]; simp [w₀]; ring
      · change Vh (v + w₀) 2 = D.wd 0 + Vh v 2
        rw [b3, a3]; simp [w₀]; ring
    have k2 : ∀ i, Hh (v + w₀) i = Complex.I * D.hg i + Hh v i := fun i => by
      obtain ⟨a1, a2, a3⟩ := hh_eq v
      obtain ⟨b1, b2, b3⟩ := hh_eq (v + w₀)
      fin_cases i
      · change Hh (v + w₀) 0 = Complex.I * D.hg 0 + Hh v 0
        rw [b1, a1]; simp [w₀]
      · change Hh (v + w₀) 1 = Complex.I * D.hg 0 + Hh v 1
        rw [b2, a2]; simp [w₀]
      · change Hh (v + w₀) 2 = Complex.I * D.hg 2 + Hh v 2
        rw [b3, a3]; simp [w₀]
    simp only [R, rb_eq, k1, k2]
  -- the polynomial of the chart near the L, so everywhere
  have h1 : ∀ v, f (v + per) = R (v + w₀) := by
    refine (hf.comp_add per).eq_of_eventually (v₀ := 0) (hR.comp_add w₀) ?_
    filter_upwards [ball_mem_nhds (0 : Fin 4 → ℂ) hρ] with v hv
    have hvε : ‖v‖ < ε := (mem_ball_zero_iff.1 hv).trans_le hρε
    have h2 := hfa (mkS (F v)) (by rw [hs]; exact ⟨v, hv, rfl⟩)
    rw [ar_mk, hp v hv, D.area_near hF hθ hvε, hG] at h2
    rw [h2]
    congr 1
    funext j
    rw [Pi.add_apply, C.dual.period C.gens hF hvε j, add_comm]
  -- both sides are homogeneous of degree two, so the translation does not matter
  set u := w₀ - per with hu
  have h2 : ∀ w, f w = R (w + u) := fun w => by
    have := h1 (w - per)
    rw [sub_add_cancel] at this
    rw [this, hu]; congr 1; abel
  have hhom := he₀.homog C hx₀ hf hfa
  have h3 : ∀ y, R (y + u) = R y := fun y => by
    -- `R (2 w + u) = f (2 w) = 4 f w = 4 R (w + u) = R (2 w + 2 u)`
    set w := (2 : ℝ)⁻¹ • (y - u) with hw
    have k1 := hhom 2 w
    rw [h2, h2, ← hRh] at k1
    have k2 : (2 : ℝ) • w = y - u := by rw [hw, smul_smul]; norm_num
    rw [smul_add, k2, sub_add_cancel] at k1
    have k3 : y - u + (2 : ℝ) • u = y + u := by rw [two_smul]; abel
    rw [k3] at k1
    exact k1.symm
  exact ⟨Pg, fun x hx => by rw [hfa x hx, h2, h3]; rfl⟩

end PolySystem.Dims
end RationalBilliards
