/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Hodge.InteriorEstimates
import RationalBilliards.Hodge.StokesChart
import RationalBilliards.Hodge.StokesSurface
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Covering.DensityTheorem
import Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace

/-!
# Weyl's lemma for the Cauchy–Riemann operator

Used for the Hodge theorem (paper v14, tex 1645–1646).  `weyl`: an integrable function `g` on the
plane with `∫ g conj (cg φ) = 0` for every real `C¹` function `φ` with compact support in the disk
`ball c R` (here `conj (cg φ) = ∂₁φ + i ∂₂φ`; so `∂̄ g = 0` weakly) agrees almost everywhere on the
disk of radius `R / 2` with a holomorphic function.

Proof by mollification with the radial kernels `ker d`: `mol d g` is holomorphic (`mol_holo`); by
the mean value property and `mol d (mol e g) = mol e (mol d g)` the functions `mol e g / c e` do not
depend on `e`; and they converge to `g` almost everywhere.
-/

open MeasureTheory Set Filter Topology Metric Complex
open scoped ENNReal Real ComplexConjugate

namespace RationalBilliards
namespace Sat19Com

/-- (D) the radial kernel of radius `d` -/
noncomputable def ker (d : ℝ) (w : ℂ) : ℝ := Real.smoothTransition (1 - ‖w‖ ^ 2 / d ^ 2)

lemma ker_contDiff (d : ℝ) : ContDiff ℝ 1 (ker d) :=
  Real.smoothTransition.contDiff.comp (contDiff_const.sub ((contDiff_norm_sq ℝ).div_const _))

lemma ker_nonneg (d : ℝ) (w : ℂ) : 0 ≤ ker d w := Real.smoothTransition.nonneg _
lemma ker_le (d : ℝ) (w : ℂ) : ker d w ≤ 1 := Real.smoothTransition.le_one _

lemma ker_zero {d : ℝ} (hd : 0 < d) {w : ℂ} (h : d ≤ ‖w‖) : ker d w = 0 :=
  Real.smoothTransition.zero_of_nonpos (by
    have : 1 ≤ ‖w‖ ^ 2 / d ^ 2 := by
      rw [le_div_iff₀ (by positivity), one_mul]
      exact pow_le_pow_left₀ hd.le h 2
    linarith)

lemma ker_pos {d : ℝ} (hd : 0 < d) {w : ℂ} (h : ‖w‖ < d) : 0 < ker d w :=
  Real.smoothTransition.pos_of_pos (by
    have : ‖w‖ ^ 2 / d ^ 2 < 1 := by
      rw [div_lt_iff₀ (by positivity), one_mul]
      exact pow_lt_pow_left₀ h (norm_nonneg _) two_ne_zero
    linarith)

lemma ker_congr (d : ℝ) {w w' : ℂ} (h : ‖w‖ = ‖w'‖) : ker d w = ker d w' := by
  rw [ker, ker, h]

lemma ker_supp {d : ℝ} (hd : 0 < d) : HasCompactSupport (ker d) :=
  HasCompactSupport.intro (isCompact_closedBall (0 : ℂ) d) fun _ hw =>
    ker_zero hd (not_le.1 fun h => hw (mem_closedBall_zero_iff.2 h)).le

/-- (D) the total mass -/
noncomputable def kc (d : ℝ) : ℝ := ∫ w : ℂ, ker d w

lemma ker_integrable {d : ℝ} (hd : 0 < d) : Integrable (ker d) :=
  (ker_contDiff d).continuous.integrable_of_hasCompactSupport (ker_supp hd)

lemma kc_pos {d : ℝ} (hd : 0 < d) : 0 < kc d := by
  refine (integral_pos_iff_support_of_nonneg (ker_nonneg d) (ker_integrable hd)).2 ?_
  refine lt_of_lt_of_le (isOpen_ball.measure_pos volume ⟨0, mem_ball_self hd⟩)
    (measure_mono fun _ hw => (ker_pos hd (mem_ball_zero_iff.1 hw)).ne')

/-- the scaling of the mass -/
lemma kc_scale {d : ℝ} (hd : 0 < d) : kc d = d ^ 2 * kc 1 := by
  have h1 := Measure.integral_comp_inv_smul (μ := (volume : Measure ℂ)) (ker 1) d
  have h2 : ∀ w : ℂ, ker 1 (d⁻¹ • w) = ker d w := fun w => by
    rw [ker, ker, norm_smul, norm_inv, Real.norm_of_nonneg hd.le]
    congr 2
    field_simp
  simp only [h2] at h1
  rw [kc, h1, Complex.finrank_real_complex, abs_of_nonneg (by positivity), smul_eq_mul]; rfl

/-- **the mean value property against a radial kernel** -/
theorem radial_mean {f : ℂ → ℂ} {z : ℂ} {r d : ℝ} (hf : DifferentiableOn ℂ f (ball z r))
    (hd : 0 < d)
    (hdr : d < r) : ∫ w, (ker d (z - w) : ℂ) * f w = kc d * f z := by
  -- a continuous function on the plane
  let F : ℂ → ℂ := fun u => (ker d u : ℂ) * f (z + u)
  have hmem : ∀ u : ℂ, ‖u‖ < r → z + u ∈ ball z r := fun u hu => by
    rw [mem_ball_iff_norm, add_sub_cancel_left]; exact hu
  have hF : Continuous F := continuous_iff_continuousAt.2 fun u => by
    rcases lt_or_ge ‖u‖ r with h | h
    · have h1 : ContinuousAt f (z + u) :=
        (hf.differentiableAt (isOpen_ball.mem_nhds (hmem u h))).continuousAt
      exact (continuous_ofReal.continuousAt.comp (ker_contDiff d).continuous.continuousAt).mul
        (ContinuousAt.comp (g := f) h1 (by fun_prop))
    · have h1 : F =ᶠ[𝓝 u] fun _ => 0 := by
        filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds
          (show u ∈ {u : ℂ | d < ‖u‖} from hdr.trans_le h)] with v hv
        have hv : d < ‖v‖ := hv
        simp only [F, ker_zero hd hv.le, ofReal_zero, zero_mul]
      exact continuousAt_const.congr h1.symm
  have h1 : ∫ w, (ker d (z - w) : ℂ) * f w = ∫ u, F u := by
    rw [← integral_add_left_eq_self (fun w => (ker d (z - w) : ℂ) * f w) z]
    refine integral_congr_ae (Eventually.of_forall fun u => ?_)
    simp only [F]
    rw [ker_congr d (show ‖z - (z + u)‖ = ‖u‖ by rw [sub_add_cancel_left, norm_neg])]
  -- polar coordinates
  have hP : Continuous fun p : ℝ × ℝ => Complex.polarCoord.symm p := by
    simp only [Complex.polarCoord_symm_apply]; fun_prop
  have hn : ∀ p : ℝ × ℝ, ‖Complex.polarCoord.symm p‖ = |p.1| := fun p =>
    Complex.norm_polarCoord_symm p
  have key : ∀ H : ℂ → ℂ, Continuous H → (∀ u, d ≤ ‖u‖ → H u = 0) →
      ∫ u, H u = ∫ ρ in Ioi (0 : ℝ), ∫ θ in Ioo (-π) π, ρ • H (Complex.polarCoord.symm (ρ, θ)) := by
    intro H hH h0
    rw [← Complex.integral_comp_polarCoord_symm H]
    have h2 : IntegrableOn (fun p : ℝ × ℝ => p.1 • H (Complex.polarCoord.symm p))
        polarCoord.target := by
      have h3 : Continuous fun p : ℝ × ℝ => p.1 • H (Complex.polarCoord.symm p) :=
        continuous_fst.smul (hH.comp hP)
      have h4 : IntegrableOn (fun p : ℝ × ℝ => p.1 • H (Complex.polarCoord.symm p))
          (Icc 0 d ×ˢ Icc (-π) π) := h3.continuousOn.integrableOn_compact
            (isCompact_Icc.prod isCompact_Icc)
      refine IntegrableOn.of_forall_sdiff_eq_zero h4 polarCoord.open_target.measurableSet
        fun p hp => ?_
      obtain ⟨⟨hp1, hp2⟩, hp3⟩ := hp
      have hp1 : 0 < p.1 := hp1
      have h5 : d ≤ ‖Complex.polarCoord.symm p‖ := by
        rw [hn, abs_of_pos hp1]
        by_contra hlt
        exact hp3 ⟨⟨hp1.le, (not_le.1 hlt).le⟩, hp2.1.le, hp2.2.le⟩
      rw [h0 _ h5, smul_zero]
    rw [show polarCoord.target = Ioi (0 : ℝ) ×ˢ Ioo (-π) π from rfl] at h2 ⊢
    rw [Measure.volume_eq_prod] at h2 ⊢
    exact setIntegral_prod _ h2
  have hG : Continuous fun u : ℂ => (ker d u : ℂ) * f z :=
    (continuous_ofReal.comp (ker_contDiff d).continuous).mul continuous_const
  have h2 : ∫ u, F u = ∫ u, (ker d u : ℂ) * f z := by
    rw [key F hF fun u hu => by simp only [F, ker_zero hd hu, ofReal_zero, zero_mul],
      key _ hG fun u hu => by simp only [ker_zero hd hu, ofReal_zero, zero_mul]]
    refine setIntegral_congr_fun measurableSet_Ioi fun ρ hρ => ?_
    have hρ : 0 < ρ := hρ
    rw [integral_smul, integral_smul]
    congr 1
    have h3 : ∀ θ, ker d (Complex.polarCoord.symm (ρ, θ)) = ker d ρ := fun θ =>
      ker_congr d (by rw [hn, Complex.norm_real, Real.norm_eq_abs])
    simp only [F, h3]
    rw [integral_const_mul, integral_const_mul]
    rcases lt_or_ge ρ d with hρd | hρd
    · congr 1
      -- the mean value on the circle
      have h4 := (hf.mono (closedBall_subset_ball (hρd.trans hdr))).circleIntegral_sub_inv_smul
        (mem_ball_self hρ)
      let E : ℝ → ℂ := fun θ => f (circleMap z ρ θ)
      have h5 : (∮ w in C(z, ρ), (w - z)⁻¹ • f w) = ∫ θ in (0 : ℝ)..2 * π, I * E θ := by
        unfold circleIntegral
        refine intervalIntegral.integral_congr fun θ _ => ?_
        have h6 : circleMap 0 ρ θ ≠ 0 := circleMap_ne_center hρ.ne'
        have h7 : circleMap z ρ θ - z = circleMap 0 ρ θ := by simp [circleMap]
        simp only [deriv_circleMap, smul_eq_mul, E, h7]
        field_simp
      rw [h5, intervalIntegral.integral_const_mul, smul_eq_mul, mul_comm (2 * ↑π : ℂ) I,
        mul_assoc] at h4
      have h6 := mul_left_cancel₀ I_ne_zero h4
      have hper : Function.Periodic E (2 * π) := fun θ => by simp only [E, periodic_circleMap z ρ θ]
      have h7 : ∫ θ in (-π)..π, E θ = (2 * π : ℂ) * f z := by
        have := hper.intervalIntegral_add_eq 0 (-π)
        rw [zero_add, h6, show -π + 2 * π = π by ring] at this
        exact this.symm
      rw [intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),
        integral_Ioc_eq_integral_Ioo] at h7
      have h8 : ∀ θ, f (z + Complex.polarCoord.symm (ρ, θ)) = E θ := fun θ => by
        simp only [E]
        congr 1
        rw [Complex.polarCoord_symm_apply, circleMap, Complex.exp_mul_I]
        push_cast; ring
      simp only [h8]
      rw [h7, setIntegral_const]
      simp [Measure.real, Real.volume_Ioo, Real.pi_pos.le]
      left; ring
    · rw [ker_zero hd (w := (ρ : ℂ)) (by rwa [Complex.norm_real, Real.norm_of_nonneg hρ.le])]
      simp
  rw [h1, h2, integral_mul_const, integral_complex_ofReal]; rfl

/-! ### Mollification -/

/-- (D) the mollified function (not normalized) -/
noncomputable def mol (d : ℝ) (g : ℂ → ℂ) (z : ℂ) : ℂ := ∫ w, (ker d (z - w) : ℂ) * g w

lemma mol_int {g : ℂ → ℂ} (hg : Integrable g) (d : ℝ) (z : ℂ) :
    Integrable fun w => (ker d (z - w) : ℂ) * g w := by
  refine hg.bdd_mul (c := 1) (Continuous.aestronglyMeasurable ?_)
    (Eventually.of_forall fun w => ?_)
  · exact continuous_ofReal.comp ((ker_contDiff d).continuous.comp (by fun_prop))
  · rw [norm_real, Real.norm_of_nonneg (ker_nonneg _ _)]; exact ker_le _ _

/-- the derivative of the mollified function -/
theorem mol_hasFDerivAt {g : ℂ → ℂ} (hg : Integrable g) {d : ℝ} (hd : 0 < d) (z : ℂ) :
    ∃ L : ℂ →L[ℝ] ℂ, HasFDerivAt (mol d g) L z ∧
      ∀ v, L v = ∫ w, g w * (fderiv ℝ (ker d) (z - w) v : ℝ) := by
  obtain ⟨M, hM⟩ := ((ker_supp hd).fderiv (𝕜 := ℝ)).exists_bound_of_continuous
    ((ker_contDiff d).continuous_fderiv one_ne_zero)
  let F' : ℂ → ℂ → ℂ →L[ℝ] ℂ := fun x w =>
    g w • Complex.ofRealCLM.comp (fderiv ℝ (ker d) (x - w))
  have hcont : Continuous fun w => Complex.ofRealCLM.comp (fderiv ℝ (ker d) (z - w)) :=
    (ContinuousLinearMap.compL ℝ ℂ ℝ ℂ Complex.ofRealCLM).continuous.comp
      (((ker_contDiff d).continuous_fderiv one_ne_zero).comp (by fun_prop))
  have hbd : ∀ x w, ‖F' x w‖ ≤ M * ‖g w‖ := fun x w => by
    rw [norm_smul, mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    rw [Complex.ofRealCLM_norm, one_mul]
    exact hM _
  have hm : AEStronglyMeasurable (F' z) volume := hg.1.smul hcont.aestronglyMeasurable
  have hi : Integrable (F' z) := (hg.norm.const_mul M).mono' hm (Eventually.of_forall (hbd z))
  have h1 := hasFDerivAt_integral_of_dominated_of_fderiv_le (𝕜 := ℝ) (μ := (volume : Measure ℂ))
    (F := fun x w => (ker d (x - w) : ℂ) * g w) (F' := F') (x₀ := z) (s := univ)
    (bound := fun w => M * ‖g w‖) univ_mem
    (Eventually.of_forall fun x => (mol_int hg d x).1) (mol_int hg d z) hm
    (Eventually.of_forall fun w x _ => hbd x w) (hg.norm.const_mul M)
    (Eventually.of_forall fun w x _ => by
      have h2 : HasFDerivAt (fun x => ker d (x - w)) (fderiv ℝ (ker d) (x - w)) x := by
        have h3 := ((ker_contDiff d).differentiable one_ne_zero (x - w)).hasFDerivAt
        have h5 := h3.comp x ((hasFDerivAt_id (𝕜 := ℝ) x).sub_const w)
        rwa [ContinuousLinearMap.comp_id] at h5
      have h4 := (Complex.ofRealCLM.hasFDerivAt.comp x h2).mul_const (g w)
      exact h4)
  refine ⟨∫ w, F' z w, h1, fun v => ?_⟩
  rw [ContinuousLinearMap.integral_apply hi]
  rfl

/-- **the mollified function is holomorphic** where the test function fits in -/
theorem mol_holo {g : ℂ → ℂ} (hg : Integrable g) {c : ℂ} {R : ℝ}
    (hw : ∀ φ : ℂ → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ ball c R →
      ∫ w, g w * conj (Sat17.cg φ w) = 0) {d : ℝ} (hd : 0 < d) {z : ℂ} (hz : ‖z - c‖ + d < R) :
    DifferentiableAt ℂ (mol d g) z := by
  obtain ⟨L, hL, hLv⟩ := mol_hasFDerivAt hg hd z
  let φ : ℂ → ℝ := fun w => ker d (z - w)
  have hφ : ContDiff ℝ 1 φ := (ker_contDiff d).comp (by fun_prop)
  have h0 : ∀ w ∉ closedBall z d, φ w = 0 := fun w hw => ker_zero hd (by
    rw [mem_closedBall, dist_comm, dist_eq_norm] at hw; exact (not_le.1 hw).le)
  have hsub : tsupport φ ⊆ closedBall z d := closure_minimal (fun w hw => by
    by_contra h; exact hw (h0 w h)) isClosed_closedBall
  have hb : closedBall z d ⊆ ball c R := closedBall_subset_ball' (by rwa [dist_eq_norm, add_comm])
  have h1 := hw φ hφ (HasCompactSupport.intro (isCompact_closedBall z d) h0) (hsub.trans hb)
  have hfd : ∀ w v, fderiv ℝ φ w v = -fderiv ℝ (ker d) (z - w) v := fun w v => by
    have h3 := ((ker_contDiff d).differentiable one_ne_zero (z - w)).hasFDerivAt.comp w
      ((hasFDerivAt_id (𝕜 := ℝ) w).const_sub z)
    have h4 : fderiv ℝ φ w = _ := h3.fderiv
    rw [h4]; simp
  have h2 : ∀ w, g w * conj (Sat17.cg φ w) = -(g w * (fderiv ℝ (ker d) (z - w) 1 : ℝ) +
      I * (g w * (fderiv ℝ (ker d) (z - w) I : ℝ))) := fun w => by
    unfold Sat17.cg
    rw [hfd, hfd, map_sub, map_mul, conj_I, conj_ofReal, conj_ofReal]
    push_cast; ring
  simp_rw [h2] at h1
  have hint : ∀ v, Integrable fun w => g w * (fderiv ℝ (ker d) (z - w) v : ℝ) := fun v => by
    obtain ⟨M, hM⟩ := ((ker_supp hd).fderiv (𝕜 := ℝ)).exists_bound_of_continuous
      ((ker_contDiff d).continuous_fderiv one_ne_zero)
    refine hg.mul_bdd (c := M * ‖v‖) (Continuous.aestronglyMeasurable ?_)
      (Eventually.of_forall fun w => ?_)
    · exact continuous_ofReal.comp ((((ker_contDiff d).continuous_fderiv one_ne_zero).comp
        (by fun_prop)).clm_apply continuous_const)
    · rw [norm_real]; exact (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right (hM _) (norm_nonneg _))
  rw [integral_neg, integral_add (hint 1) ((hint I).const_mul I), integral_const_mul, ← hLv, ← hLv,
    neg_eq_zero] at h1
  have h3 : L I = I * L 1 := by linear_combination (-I) * h1 + (L I) * I_mul_I
  have h4 : ∀ v, L v = v * L 1 := fun v => by
    have h : v = v.re • (1 : ℂ) + v.im • I := by apply Complex.ext <;> simp
    conv_lhs => rw [h]
    rw [map_add, map_smul, map_smul, h3, real_smul, real_smul]
    conv_rhs => rw [← re_add_im v]
    ring
  refine (hasFDerivAt_of_restrictScalars ℝ hL
    (f' := ContinuousLinearMap.toSpanSingleton ℂ (L 1)) ?_).differentiableAt
  exact ContinuousLinearMap.ext fun v => (h4 v).symm

/-- the mollifications commute -/
theorem mol_comm {g : ℂ → ℂ} (hg : Integrable g) {d e : ℝ} (hd : 0 < d) (he : 0 < e) (z : ℂ) :
    mol d (mol e g) z = mol e (mol d g) z := by
  have key : ∀ d e : ℝ, 0 < d → mol d (mol e g) z =
      ∫ u, (∫ w, ((ker d (z - w) * ker e (w - u) : ℝ) : ℂ)) * g u := fun d e hd => by
    have h1 : mol d (mol e g) z =
        ∫ w, ∫ u, ((ker d (z - w) * ker e (w - u) : ℝ) : ℂ) * g u := by
      refine integral_congr_ae (Eventually.of_forall fun w => ?_)
      show (ker d (z - w) : ℂ) * ∫ u, (ker e (w - u) : ℂ) * g u = _
      rw [← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun u => ?_)
      beta_reduce; push_cast; ring
    rw [h1, integral_integral_swap]
    · refine integral_congr_ae (Eventually.of_forall fun u => ?_)
      exact integral_mul_const _ _
    · have h2 : Integrable fun w => ker d (z - w) := (ker_integrable hd).comp_sub_left z
      refine (h2.mul_prod hg.norm).mono' ?_ (Eventually.of_forall fun p => ?_)
      · refine AEStronglyMeasurable.mul (Continuous.aestronglyMeasurable ?_) hg.1.comp_snd
        have c1 := (ker_contDiff d).continuous
        have c2 := (ker_contDiff e).continuous
        exact continuous_ofReal.comp ((c1.comp (by fun_prop)).mul (c2.comp (by fun_prop)))
      · show ‖((ker d (z - p.1) * ker e (p.1 - p.2) : ℝ) : ℂ) * g p.2‖ ≤ _
        rw [norm_mul, norm_real, Real.norm_of_nonneg (mul_nonneg (ker_nonneg _ _) (ker_nonneg _ _))]
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        exact mul_le_of_le_one_right (ker_nonneg _ _) (ker_le _ _)
  rw [key d e hd, key e d he]
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  beta_reduce
  congr 1
  rw [← integral_sub_left_eq_self _ volume (z + u)]
  refine integral_congr_ae (Eventually.of_forall fun w => ?_)
  beta_reduce
  rw [mul_comm, show z - (z + u - w) = w - u by ring, show z + u - w - u = z - w by ring]

/-- the mollifications converge almost everywhere -/
theorem mol_tendsto {g : ℂ → ℂ} (hg : Integrable g) :
    ∀ᵐ z, Tendsto (fun e : ℝ => (kc e : ℂ)⁻¹ * mol e g z) (𝓝[>] 0) (𝓝 (g z)) := by
  filter_upwards [IsUnifLocDoublingMeasure.ae_tendsto_average_norm_sub (μ := (volume : Measure ℂ))
    hg.locallyIntegrable 1] with z hz
  have h1 := hz (l := 𝓝[>] (0 : ℝ)) (fun _ => z) (fun e => e) tendsto_id (by
    filter_upwards [self_mem_nhdsWithin] with e he
    have he : 0 < e := he
    exact mem_closedBall_self (by linarith))
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h2 := h1.const_mul (π / kc 1)
  rw [mul_zero] at h2
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h2
  filter_upwards [self_mem_nhdsWithin] with e he
  have he : 0 < e := he
  have hkc := kc_pos he
  have h3 : (kc e : ℂ) * g z = ∫ w, (ker e (z - w) : ℂ) * g z := by
    rw [integral_mul_const]
    congr 1
    rw [integral_complex_ofReal, integral_sub_left_eq_self (fun w => ker e w)]; rfl
  have hI : Integrable fun w => (ker e (z - w) : ℂ) * g z :=
    (((ker_integrable he).comp_sub_left z).ofReal).mul_const _
  have h4 : (kc e : ℂ)⁻¹ * mol e g z - g z =
      (kc e : ℂ)⁻¹ * ∫ w, (ker e (z - w) : ℂ) * (g w - g z) := by
    have h5 : ∫ w, (ker e (z - w) : ℂ) * (g w - g z) = mol e g z - kc e * g z := by
      rw [h3, mol, ← integral_sub (mol_int hg e z) hI]
      exact integral_congr_ae (Eventually.of_forall fun w => mul_sub _ _ _)
    rw [h5, mul_sub, inv_mul_cancel_left₀ (ofReal_ne_zero.2 hkc.ne')]
  have hIB : IntegrableOn (fun w => ‖g w - g z‖) (closedBall z e) :=
    ((hg.integrableOn).sub (integrableOn_const (by
      exact (isCompact_closedBall z e).measure_lt_top.ne))).norm
  have h6 : ‖∫ w, (ker e (z - w) : ℂ) * (g w - g z)‖ ≤ ∫ w in closedBall z e, ‖g w - g z‖ := by
    rw [← integral_indicator measurableSet_closedBall]
    refine norm_integral_le_of_norm_le (hIB.integrable_indicator measurableSet_closedBall)
      (Eventually.of_forall fun w => ?_)
    by_cases hw : w ∈ closedBall z e
    · rw [indicator_of_mem hw, norm_mul, norm_real, Real.norm_of_nonneg (ker_nonneg _ _)]
      exact mul_le_of_le_one_left (norm_nonneg _) (ker_le _ _)
    · rw [indicator_of_notMem hw, ker_zero he (by
        rw [mem_closedBall, dist_comm, dist_eq_norm] at hw; exact (not_le.1 hw).le)]
      simp
  rw [h4, norm_mul, norm_inv, norm_real, Real.norm_of_nonneg hkc.le]
  refine (mul_le_mul_of_nonneg_left h6 (inv_nonneg.2 hkc.le)).trans (le_of_eq ?_)
  rw [setAverage_eq, smul_eq_mul]
  have h7 : volume.real (closedBall z e) = π * e ^ 2 := by
    rw [Measure.real, Complex.volume_closedBall]
    simp [ENNReal.toReal_ofReal he.le, mul_comm]
  rw [h7, kc_scale he]
  have h8 := (kc_pos one_pos).ne'
  field_simp

/-- **Weyl's lemma for `∂̄`** -/
theorem weyl {g : ℂ → ℂ} (hg : Integrable g) {c : ℂ} {R : ℝ} (hR : 0 < R)
    (hw : ∀ φ : ℂ → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ ball c R →
      ∫ w, g w * conj (Sat17.cg φ w) = 0) :
    ∃ G : ℂ → ℂ, DifferentiableOn ℂ G (ball c (R / 2)) ∧ ∀ᵐ z, z ∈ ball c (R / 2) → g z = G z := by
  set d := R / 8 with hd8
  have hd : 0 < d := by positivity
  have hho : ∀ e, 0 < e → e ≤ d → ∀ z, ‖z - c‖ < 3 * R / 4 → DifferentiableAt ℂ (mol e g) z :=
    fun e he hed z hz => mol_holo hg hw he (by linarith)
  have hconst : ∀ e, 0 < e → e ≤ d → ∀ z ∈ ball c (R / 2),
      (kc e : ℂ)⁻¹ * mol e g z = (kc d : ℂ)⁻¹ * mol d g z := fun e he hed z hz => by
    have hz' : ‖z - c‖ < R / 2 := mem_ball_iff_norm.1 hz
    have h1 : ∀ e, 0 < e → e ≤ d → DifferentiableOn ℂ (mol e g) (ball z (R / 4)) :=
      fun e he hed w hw => by
        refine (hho e he hed w ?_).differentiableWithinAt
        have h2 : ‖w - z‖ < R / 4 := mem_ball_iff_norm.1 hw
        have h3 : ‖w - c‖ ≤ ‖w - z‖ + ‖z - c‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
        linarith
    have h2 := radial_mean (h1 e he hed) hd (by linarith)
    have h3 := radial_mean (h1 d hd le_rfl) he (by linarith)
    have h4 := mol_comm hg hd he z
    have h5 : (kc d : ℂ) * mol e g z = kc e * mol d g z := h2.symm.trans (h4.trans h3)
    have h6 : (kc d : ℂ) ≠ 0 := ofReal_ne_zero.2 (kc_pos hd).ne'
    have h7 : (kc e : ℂ) ≠ 0 := ofReal_ne_zero.2 (kc_pos he).ne'
    field_simp
    linear_combination h5
  refine ⟨fun z => (kc d : ℂ)⁻¹ * mol d g z, fun z hz => ?_, ?_⟩
  · have hz' : ‖z - c‖ < R / 2 := mem_ball_iff_norm.1 hz
    exact ((hho d hd le_rfl z (by linarith)).const_mul _).differentiableWithinAt
  · filter_upwards [mol_tendsto hg] with z hz hzb
    refine tendsto_nhds_unique hz (tendsto_const_nhds.congr' ?_)
    filter_upwards [Ioc_mem_nhdsGT hd] with e he using (hconst e he.1 he.2 z hzb).symm

end Sat19Com
end RationalBilliards
