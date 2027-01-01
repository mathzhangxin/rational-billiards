/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec15_LShape.PolynomialZeroSets

/-!
# The mean of the cylinder measure is a multiple of area

For a family of vectors `w` put `ξ = ½ Σ (δ_{w i} + δ_{-w i})` (`xiM`, tex 5289–5292).  Let `ν` be
an `SL(2, ℝ)`-invariant probability measure and let `z ↦ ξ_z` be equivariant and measurable on an
invariant conull set.  If the mean of `ξ_z(W)` is finite for the window `W` of the exact squeeze
(tex 5441–5442), then the mean measure `∫ ξ_z dν` is `c · area`, with `c = ∫ ξ_z(W) dν`
(`lintegral_xiM_eq`), and in particular `∫ N_z(L) dν = π c L²` for every `L > 0`
(`lintegral_encard_eq`).

The paper obtains local finiteness of the mean measure from the moment bound for arbitrarily large
squares (tex 5432–5433).  Here it follows from the one window and the invariance: finitely many
images `g⁻¹ W` cover a punctured disk (`exists_finite_cover`).
-/

open MeasureTheory Filter Topology Set Real
open scoped ENNReal MatrixGroups

namespace RationalBilliards
namespace Sat18Cnt

open Squeeze

/-- (D) `ξ = ½ Σ (δ_v + δ_{-v})` (tex 5289–5292) -/
noncomputable def xiM {ι : Type*} (w : ι → ℂ) : Measure ℂ :=
  (2⁻¹ : ℝ≥0∞) • Measure.sum fun i => Measure.dirac (w i) + Measure.dirac (-w i)

section XiM

variable {ι ι' : Type*}

lemma xiM_apply (w : ι → ℂ) {E : Set ℂ} (hE : MeasurableSet E) :
    xiM w E = 2⁻¹ * ∑' i, (E.indicator 1 (w i) + E.indicator 1 (-w i)) := by
  rw [xiM, smul_apply, Measure.sum_apply _ hE, smul_eq_mul]
  congr 1
  refine tsum_congr fun i => ?_
  rw [add_apply, Measure.dirac_apply' _ hE, Measure.dirac_apply' _ hE]

lemma xiM_window (w : ι → ℂ) (hfin : ∀ L : ℝ, {i | ‖w i‖ ≤ L}.Finite) :
    xiM w window = ENNReal.ofReal (xi w) := by
  rw [xiM_apply w measurableSet_window, ofReal_xi_eq_tsum w hfin, ENNReal.div_eq_inv_mul]
  rfl

/-- **`ξ(B̄(0, L)) = N(L)`** (tex 5295–5297) -/
lemma xiM_closedBall (w : ι → ℂ) (L : ℝ) :
    xiM w (Metric.closedBall 0 L) = ({i | ‖w i‖ ≤ L}.encard : ℝ≥0∞) := by
  rw [xiM_apply w Metric.isClosed_closedBall.measurableSet]
  have h : ∀ i, (Metric.closedBall (0 : ℂ) L).indicator (1 : ℂ → ℝ≥0∞) (w i) +
      (Metric.closedBall (0 : ℂ) L).indicator 1 (-w i) =
      2 * {i | ‖w i‖ ≤ L}.indicator 1 i := by
    intro i
    by_cases hi : ‖w i‖ ≤ L
    · have h1 : w i ∈ Metric.closedBall (0 : ℂ) L := by simpa using hi
      have h2 : -w i ∈ Metric.closedBall (0 : ℂ) L := by simpa using hi
      rw [indicator_of_mem h1, indicator_of_mem h2, indicator_of_mem (by exact hi)]
      simp [one_add_one_eq_two]
    · have h1 : w i ∉ Metric.closedBall (0 : ℂ) L := by simpa using hi
      have h2 : -w i ∉ Metric.closedBall (0 : ℂ) L := by simpa using hi
      rw [indicator_of_notMem h1, indicator_of_notMem h2, indicator_of_notMem (by exact hi)]
      simp
  simp_rw [h]
  rw [ENNReal.tsum_mul_left, ← mul_assoc, ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top,
    one_mul, ← tsum_subtype {i | ‖w i‖ ≤ L} (1 : ι → ℝ≥0∞)]
  simp only [Pi.one_apply]
  exact ENNReal.tsum_set_one _

/-- `ξ` does not see the labels and the signs -/
lemma xiM_congr (w : ι → ℂ) (w' : ι' → ℂ) (e : ι ≃ ι') (h : ∀ i, w i = w' (e i) ∨ w i = -w' (e i)) :
    xiM w = xiM w' := by
  ext E hE
  rw [xiM_apply w hE, xiM_apply w' hE]
  congr 1
  rw [← e.tsum_eq]
  refine tsum_congr fun i => ?_
  rcases h i with h | h <;> rw [h]
  rw [neg_neg, add_comm]

lemma xiM_map (w : ι → ℂ) {f : ℂ → ℂ} (hf : Measurable f) (hodd : ∀ u, f (-u) = -f u) :
    (xiM w).map f = xiM fun i => f (w i) := by
  ext E hE
  rw [Measure.map_apply hf hE, xiM_apply _ (hf hE), xiM_apply _ hE]
  simp only [← hodd]
  rfl

lemma xiM_singleton_zero (w : ι → ℂ) (hw : ∀ i, w i ≠ 0) : xiM w {0} = 0 := by
  rw [xiM_apply w (measurableSet_singleton _)]
  have : ∀ i, ({0} : Set ℂ).indicator (1 : ℂ → ℝ≥0∞) (w i) +
      ({0} : Set ℂ).indicator 1 (-w i) = 0 := fun i => by
    rw [indicator_of_notMem (by simpa using hw i), indicator_of_notMem (by simpa using hw i),
      add_zero]
  simp_rw [this, tsum_zero, mul_zero]

end XiM

/-! ### The window -/

/-- **the window has area one** (tex 5441–5442) -/
lemma volume_window : volume window = 1 := by
  have h1 : volume window = volume (Complex.measurableEquivRealProd.symm ⁻¹' window) :=
    (Complex.volume_preserving_equiv_real_prod.symm _).measure_preimage
      measurableSet_window.nullMeasurableSet |>.symm
  have hm : MeasurableSet (Complex.measurableEquivRealProd.symm ⁻¹' window) :=
    Complex.measurableEquivRealProd.symm.measurable measurableSet_window
  rw [h1, Measure.volume_eq_prod, Measure.prod_apply_symm hm]
  have h2 : ∀ y : ℝ, volume ((fun x : ℝ => (x, y)) ⁻¹'
      (Complex.measurableEquivRealProd.symm ⁻¹' window)) =
      (Ioc (0 : ℝ) 1).indicator (fun y => ENNReal.ofReal (2 * y)) y := by
    intro y
    have : ((fun x : ℝ => (x, y)) ⁻¹' (Complex.measurableEquivRealProd.symm ⁻¹' window)) =
        {x : ℝ | 0 < y ∧ y ≤ 1 ∧ |x| ≤ y} := by
      ext x
      simp [window, Complex.measurableEquivRealProd_symm_apply]
    rw [this]
    by_cases hy : y ∈ Ioc (0 : ℝ) 1
    · rw [indicator_of_mem hy]
      have : {x : ℝ | 0 < y ∧ y ≤ 1 ∧ |x| ≤ y} = Icc (-y) y := by
        ext x; simp [hy.1, hy.2, abs_le]
      rw [this, Real.volume_Icc]
      congr 1; ring
    · rw [indicator_of_notMem hy]
      have : {x : ℝ | 0 < y ∧ y ≤ 1 ∧ |x| ≤ y} = ∅ := by
        ext x
        simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
        exact fun h => hy ⟨h.1, h.2.1⟩
      rw [this, measure_empty]
  simp_rw [h2]
  rw [lintegral_indicator measurableSet_Ioc, ← ofReal_integral_eq_lintegral_ofReal]
  · rw [← intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_const_mul,
      integral_id]
    norm_num
  · exact (continuous_const.mul continuous_id).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  · refine (ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ fun y hy => ?_)
    have := hy.1
    simp only [Pi.zero_apply]
    positivity

lemma matAct_neg (g : SL(2, ℝ)) (u : ℂ) : matAct g (-u) = -matAct g u := by
  apply Complex.ext <;> simp [matAct] <;> ring

lemma continuous_matAct_right (g : SL(2, ℝ)) : Continuous fun u : ℂ => matAct g u := by
  simp_rw [matAct_eq]
  fun_prop

lemma matAct_smul (g : SL(2, ℝ)) (r : ℝ) (u : ℂ) : matAct g ((r : ℂ) * u) = r * matAct g u := by
  apply Complex.ext <;> simp [matAct] <;> ring

/-- in every direction some element of the group sends the whole segment of length `R` into the
interior of the cone of the window -/
lemma exists_matAct_cone {R : ℝ} (hR : 0 < R) {u : ℂ} (hu : ‖u‖ = 1) :
    ∃ g : SL(2, ℝ), |(matAct g u).re| < (matAct g u).im ∧ R * (matAct g u).im < 1 := by
  obtain ⟨g₁, hg₁⟩ := exists_matAct_eq (w := u) (by intro h; simp [h] at hu)
  refine ⟨SL2.aSL (Real.log (R + 1)) * g₁, ?_⟩
  rw [matAct_mul, hg₁, matAct_aSL]
  have hR1 : (0 : ℝ) < R + 1 := by linarith
  have e : Real.exp (-Real.log (R + 1)) = (R + 1)⁻¹ := by
    rw [Real.exp_neg, Real.exp_log hR1]
  simp only [aAct, mul_zero, e, abs_zero]
  refine ⟨by positivity, ?_⟩
  rw [mul_comm, mul_assoc, inv_mul_lt_iff₀ hR1]
  linarith

/-- **finitely many images of the window cover a punctured disk** -/
lemma exists_finite_cover {R : ℝ} (hR : 0 < R) :
    ∃ t : Finset (SL(2, ℝ)), Metric.closedBall (0 : ℂ) R ⊆
      {0} ∪ ⋃ g ∈ t, (fun u => matAct g u) ⁻¹' window := by
  choose! g hg using fun u (hu : ‖u‖ = 1) => exists_matAct_cone hR hu
  let O : ℂ → Set ℂ := fun u => {w | |(matAct (g u) w).re| < (matAct (g u) w).im ∧
    R * (matAct (g u) w).im < 1}
  have hO : ∀ u, IsOpen (O u) := fun u => by
    have h1 := continuous_matAct_right (g u)
    exact (isOpen_lt (continuous_abs.comp (Complex.continuous_re.comp h1))
      (Complex.continuous_im.comp h1)).inter
      (isOpen_lt (continuous_const.mul (Complex.continuous_im.comp h1)) continuous_const)
  obtain ⟨t, ht, hc⟩ := (isCompact_sphere (0 : ℂ) 1).elim_nhds_subcover O
    fun u hu => (hO u).mem_nhds (hg u (by simpa using hu))
  classical
  refine ⟨t.image g, fun v hv => ?_⟩
  by_cases h0 : v = 0
  · exact Or.inl h0
  right
  have hn : 0 < ‖v‖ := norm_pos_iff.2 h0
  have hv' : ‖v‖ ≤ R := by simpa using hv
  set u : ℂ := ((‖v‖⁻¹ : ℝ) : ℂ) * v with hu
  have hu1 : u ∈ Metric.sphere (0 : ℂ) 1 := by
    rw [mem_sphere_zero_iff_norm, hu, norm_mul, Complex.norm_real, norm_inv, norm_norm,
      inv_mul_cancel₀ hn.ne']
  obtain ⟨p, hp, h1, h2⟩ := mem_iUnion₂.1 (hc hu1)
  have hv2 : v = ((‖v‖ : ℝ) : ℂ) * u := by
    rw [hu, ← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hn.ne', Complex.ofReal_one, one_mul]
  refine mem_iUnion₂.2 ⟨g p, Finset.mem_image_of_mem _ hp, ?_⟩
  change matAct (g p) v ∈ window
  rw [hv2, matAct_smul]
  have h3 : 0 < (matAct (g p) u).im := (abs_nonneg _).trans_lt h1
  refine ⟨?_, ?_, ?_⟩
  · simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
    positivity
  · simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
    calc ‖v‖ * (matAct (g p) u).im ≤ R * (matAct (g p) u).im := by gcongr
      _ ≤ 1 := h2.le
  · simp only [Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      add_zero, sub_zero]
    rw [abs_mul, abs_of_pos hn]
    gcongr

/-! ### The mean measure -/

section Mean

variable {Y : Type*} [MeasurableSpace Y] [MulAction SL(2, ℝ) Y]

/-- (D) `ξ_z` on the set `M`, zero off `M` -/
noncomputable def xiOn (M : Set Y) {Cyl : Y → Type*} (vec : ∀ z, Cyl z → ℂ) (z : Y) : Measure ℂ :=
  open Classical in if z ∈ M then xiM (vec z) else 0

/-- **The mean of `ξ` is `c · area`** (tex 5432–5436), with `c` the mean of `ξ(W)` -/
theorem lintegral_xiM_eq (ν : Measure Y) [IsProbabilityMeasure ν]
    (hsm : ∀ g : SL(2, ℝ), MeasurePreserving (fun z : Y => g • z) ν ν)
    {M : Set Y} (hMinv : ∀ (g : SL(2, ℝ)) z, g • z ∈ M ↔ z ∈ M)
    {Cyl : Y → Type*} (vec : ∀ z, Cyl z → ℂ) (hvec0 : ∀ z i, vec z i ≠ 0)
    (hsmul : ∀ z ∈ M, ∀ g : SL(2, ℝ), ∃ e : Cyl (g • z) ≃ Cyl z, ∀ i,
      vec (g • z) i = matAct g (vec z (e i)) ∨ vec (g • z) i = -matAct g (vec z (e i)))
    (hmeas : ∀ E, MeasurableSet E → Measurable fun z => xiOn M vec z E)
    (hW : ∫⁻ z, xiOn M vec z window ∂ν ≠ ⊤) :
    ∀ E, MeasurableSet E →
      ∫⁻ z, xiOn M vec z E ∂ν = (∫⁻ z, xiOn M vec z window ∂ν) * volume E := by
  -- equivariance
  have heq : ∀ (g : SL(2, ℝ)) z, xiOn M vec (g • z) = (xiOn M vec z).map fun u => matAct g u := by
    intro g z
    by_cases hz : z ∈ M
    · rw [xiOn, xiOn, ite_eq_left hz, ite_eq_left ((hMinv g z).2 hz),
        xiM_map _ (continuous_matAct_right g).measurable (matAct_neg g)]
      obtain ⟨e, he⟩ := hsmul z hz g
      exact xiM_congr _ _ e he
    · rw [xiOn, xiOn, ite_eq_right hz, ite_eq_right (fun h => hz ((hMinv g z).1 h)),
          Measure.map_zero]
  -- the mean of the images of the window
  have hWg : ∀ g : SL(2, ℝ), ∫⁻ z, xiOn M vec z ((fun u => matAct g u) ⁻¹' window) ∂ν =
      ∫⁻ z, xiOn M vec z window ∂ν := by
    intro g
    conv_rhs => rw [← (hsm g).map_eq, lintegral_map (hmeas _ measurableSet_window)
        (hsm g).measurable]
    refine lintegral_congr fun z => ?_
    rw [heq, Measure.map_apply (continuous_matAct_right g).measurable measurableSet_window]
  have h0 : ∀ z, xiOn M vec z {0} = 0 := by
    intro z
    by_cases hz : z ∈ M
    · rw [xiOn, ite_eq_left hz, xiM_singleton_zero _ (hvec0 z)]
    · rw [xiOn, ite_eq_right hz]; rfl
  have hball : ∀ R : ℝ, 0 < R → ∫⁻ z, xiOn M vec z (Metric.closedBall 0 R) ∂ν ≠ ⊤ := by
    intro R hR
    obtain ⟨t, ht⟩ := exists_finite_cover hR
    have hle : ∀ z, xiOn M vec z (Metric.closedBall 0 R) ≤
        ∑ g ∈ t, xiOn M vec z ((fun u => matAct g u) ⁻¹' window) := fun z =>
      calc _ ≤ xiOn M vec z ({0} ∪ ⋃ g ∈ t, (fun u => matAct g u) ⁻¹' window) := measure_mono ht
        _ ≤ xiOn M vec z {0} + xiOn M vec z (⋃ g ∈ t, (fun u => matAct g u) ⁻¹' window) :=
            measure_union_le _ _
        _ ≤ _ := by rw [h0, zero_add]; exact measure_biUnion_finset_le _ _
    refine ne_top_of_le_ne_top ?_ (lintegral_mono hle)
    rw [lintegral_finsetSum _ fun g _ =>
      hmeas _ ((continuous_matAct_right g).measurable measurableSet_window)]
    exact ENNReal.sum_ne_top.2 fun g _ => by rw [hWg]; exact hW
  -- the same on `ℝ × ℝ`
  set φ := Complex.measurableEquivRealProd with hφ
  have hφv := Complex.volume_preserving_equiv_real_prod
  obtain ⟨c, hc, hcE, -⟩ := mean_measure_eq_smul_volume ν (fun z => (xiOn M vec z).map φ)
    (fun E hE => by
      have : (fun z => (xiOn M vec z).map φ E) = fun z => xiOn M vec z (φ ⁻¹' E) := by
        ext z; rw [Measure.map_apply φ.measurable hE]
      rw [this]; exact hmeas _ (φ.measurable hE))
    (fun s => (hsm _).measurable) (fun s => (hsm _).measurable)
    (fun s => (hsm _).map_eq) (fun s => (hsm _).map_eq)
    (fun s z => by
      rw [heq, Measure.map_map φ.measurable (continuous_matAct_right _).measurable,
        Measure.map_map (by fun_prop) φ.measurable]
      congr 1
      ext u <;> simp [hφ, matAct, SL2.uSL, SL2.u, Complex.measurableEquivRealProd_apply])
    (fun s z => by
      rw [heq, Measure.map_map φ.measurable (continuous_matAct_right _).measurable,
        Measure.map_map (by fun_prop) φ.measurable]
      congr 1
      ext u <;> simp [hφ, matAct, SL2.ubarSL, SL2.ubar, Complex.measurableEquivRealProd_apply]
      ring)
    (fun K hK => by
      have hK' : IsCompact (φ ⁻¹' K) := by
        have : φ ⁻¹' K = Complex.equivRealProdCLM.toHomeomorph ⁻¹' K := rfl
        rw [this, Homeomorph.isCompact_preimage]; exact hK
      obtain ⟨R, hR⟩ := hK'.isBounded.subset_closedBall 0
      refine ne_top_of_le_ne_top (hball (max R 1) (by positivity)) (lintegral_mono fun z => ?_)
      rw [Measure.map_apply φ.measurable hK.isClosed.measurableSet]
      exact measure_mono (hR.trans (Metric.closedBall_subset_closedBall (le_max_left _ _))))
    (fun z => by
      rw [Measure.map_apply φ.measurable (measurableSet_singleton _)]
      have : φ ⁻¹' {((0 : ℝ), (0 : ℝ))} = {0} := by
        ext u; simp [hφ, Complex.ext_iff, Complex.measurableEquivRealProd_apply]
      rw [this, h0])
  have key : ∀ E, MeasurableSet E → ∫⁻ z, xiOn M vec z E ∂ν = c * volume E := by
    intro E hE
    have h1 := hcE (φ.symm ⁻¹' E) (φ.symm.measurable hE)
    have h2 : volume (φ.symm ⁻¹' E) = volume E :=
      (hφv.symm _).measure_preimage hE.nullMeasurableSet
    rw [h2] at h1
    rw [← h1]
    refine lintegral_congr fun z => ?_
    rw [Measure.map_apply φ.measurable (φ.symm.measurable hE), ← preimage_comp]
    simp
  intro E hE
  rw [key E hE, key _ measurableSet_window, volume_window, mul_one]

/-- **The mean of the counting function is exactly quadratic** (tex 300–302, (1.2)) -/
theorem lintegral_encard_eq (ν : Measure Y) [IsProbabilityMeasure ν]
    (hsm : ∀ g : SL(2, ℝ), MeasurePreserving (fun z : Y => g • z) ν ν)
    {M : Set Y} (hMinv : ∀ (g : SL(2, ℝ)) z, g • z ∈ M ↔ z ∈ M) (hM : ν Mᶜ = 0)
    {Cyl : Y → Type*} (vec : ∀ z, Cyl z → ℂ) (hvec0 : ∀ z i, vec z i ≠ 0)
    (hsmul : ∀ z ∈ M, ∀ g : SL(2, ℝ), ∃ e : Cyl (g • z) ≃ Cyl z, ∀ i,
      vec (g • z) i = matAct g (vec z (e i)) ∨ vec (g • z) i = -matAct g (vec z (e i)))
    (hmeas : ∀ E, MeasurableSet E → Measurable fun z => xiOn M vec z E)
    (hW : ∫⁻ z, xiOn M vec z window ∂ν ≠ ⊤) {L : ℝ} (hL : 0 < L) :
    ∫⁻ z, ({i | ‖vec z i‖ ≤ L}.encard : ℝ≥0∞) ∂ν =
      (∫⁻ z, xiOn M vec z window ∂ν) * ENNReal.ofReal (π * L ^ 2) := by
  have h := lintegral_xiM_eq ν hsm hMinv vec hvec0 hsmul hmeas hW (Metric.closedBall 0 L)
    Metric.isClosed_closedBall.measurableSet
  have h1 : volume (Metric.closedBall (0 : ℂ) L) = ENNReal.ofReal (π * L ^ 2) := by
    rw [Complex.volume_closedBall, ENNReal.ofReal_mul Real.pi_pos.le, ENNReal.ofReal_pow hL.le,
      mul_comm]
    congr 1
    rw [← ENNReal.ofReal_coe_nnreal]
    rfl
  rw [h1] at h
  rw [← h]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_iff.2 hM] with z hz
  rw [xiOn, ite_eq_left hz, xiM_closedBall]

end Mean

end Sat18Cnt
end RationalBilliards
