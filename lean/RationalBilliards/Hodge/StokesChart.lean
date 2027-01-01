/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import Mathlib.Analysis.Complex.CauchyIntegral

/-!
# Stokes' formula in one chart

`Sat17.plane_stokes`: for a real function `P` with compact support in an open set `V` of the plane,
continuous, differentiable off a countable set, and a holomorphic function `g` on `V`,
`∫ g (i ∂₁P - ∂₂P) = 0`, that is, `∫ dP ∧ g dw = 0`.  From Mathlib's divergence theorem with
countably many exceptional points.
-/

open MeasureTheory Set Filter Topology Metric
open scoped Real

namespace RationalBilliards
namespace Sat17

/-- **Stokes in the plane**: `∫ dP ∧ g dw = 0` for compact support -/
theorem plane_stokes {V K E : Set ℂ} (hV : IsOpen V) (hK : IsCompact K) (hKV : K ⊆ V)
    (hE : E.Countable) {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g V) {P : ℂ → ℝ} (hP : Continuous P)
    (hPK : ∀ w ∉ K, P w = 0) (hPd : ∀ w ∈ V, w ∉ E → DifferentiableAt ℝ P w)
    (hi : Integrable fun w => g w * (Complex.I * (fderiv ℝ P w 1 : ℝ) -
      (fderiv ℝ P w Complex.I : ℝ))) :
    ∫ w, g w * (Complex.I * (fderiv ℝ P w 1 : ℝ) - (fderiv ℝ P w Complex.I : ℝ)) = 0 := by
  classical
  set F : ℂ → ℂ := fun w => g w * (Complex.I * (fderiv ℝ P w 1 : ℝ) - (fderiv ℝ P w Complex.I : ℝ))
    with hF
  have hloc : ∀ w ∉ K, P =ᶠ[𝓝 w] fun _ => 0 := fun w hw => by
    filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hw] with y hy using hPK y hy
  have hF0 : ∀ w ∉ K, F w = 0 := fun w hw => by
    simp only [hF]
    rw [(hloc w hw).fderiv_eq]
    simp
  let f : ℂ → ℂ := fun w => g w * (P w : ℂ)
  have hf0 : ∀ w ∉ K, f w = 0 := fun w hw => by simp [f, hPK w hw]
  have hfc : Continuous f := by
    refine continuous_iff_continuousAt.2 fun w => ?_
    by_cases hw : w ∈ K
    · exact ((hg.differentiableAt (hV.mem_nhds (hKV hw))).continuousAt).mul
        (Complex.continuous_ofReal.comp hP).continuousAt
    · refine (continuousAt_const (y := (0 : ℂ))).congr ?_
      filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hw] with y hy using (hf0 y hy).symm
  let f' : ℂ → ℂ →L[ℝ] ℂ := fun w => fderiv ℝ f w
  have hfd : ∀ w ∉ E, DifferentiableAt ℝ f w ∧ Complex.I • f' w 1 - f' w Complex.I = F w := by
    intro w hwE
    by_cases hw : w ∈ K
    · have h1 : HasFDerivAt g
          ((ContinuousLinearMap.toSpanSingleton ℂ (deriv g w)).restrictScalars ℝ :
          ℂ →L[ℝ] ℂ) w :=
        ((hg.differentiableAt (hV.mem_nhds (hKV hw))).hasDerivAt.hasFDerivAt).restrictScalars ℝ
      have h2 : HasFDerivAt (fun w => (P w : ℂ)) (Complex.ofRealCLM.comp (fderiv ℝ P w)) w :=
        Complex.ofRealCLM.hasFDerivAt.comp w (hPd w (hKV hw) hwE).hasFDerivAt
      have h3 := h1.mul h2
      refine ⟨h3.differentiableAt, ?_⟩
      have h4 : f' w = _ := h3.fderiv
      rw [h4]
      simp only [hF, add_apply, smul_apply, smul_eq_mul,
        ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply,
        ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.toSpanSingleton_apply]
      ring
    · have h1 : f =ᶠ[𝓝 w] fun _ => 0 := by
        filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hw] with y hy using hf0 y hy
      refine ⟨(differentiableAt_const (0 : ℂ)).congr_of_eventuallyEq h1, ?_⟩
      have h2 : f' w = 0 := by
        simp only [f']; rw [h1.fderiv_eq]; simp
      rw [h2, hF0 w hw]; simp
  -- a large square
  obtain ⟨R, hR0, hR⟩ := hK.isBounded.subset_ball_lt 0 (0 : ℂ)
  have hout : ∀ w : ℂ, R ≤ |w.re| ∨ R ≤ |w.im| → w ∉ K := fun w hw hwK => by
    have h1 : ‖w‖ < R := mem_ball_zero_iff.1 (hR hwK)
    rcases hw with h | h
    · exact absurd h1 (not_lt.2 (h.trans (Complex.abs_re_le_norm w)))
    · exact absurd h1 (not_lt.2 (h.trans (Complex.abs_im_le_norm w)))
  have hRR : (0 : ℝ) < R := hR0
  have key := Complex.integral_boundary_rect_of_hasFDerivAt_real_off_countable f f' ⟨-R, -R⟩ ⟨R, R⟩
    E hE hfc.continuousOn (fun x hx => (hfd x hx.2).1.hasFDerivAt) (by
      have h1 : (fun z => Complex.I • f' z 1 - f' z Complex.I) =ᵐ[volume] F := by
        have : ∀ᵐ z : ℂ, z ∉ E := by
          rw [ae_iff]; simpa using hE.measure_zero volume
        filter_upwards [this] with z hz using (hfd z hz).2
      exact (hi.congr h1.symm).integrableOn)
  have b1 : ∀ x : ℝ, f (x + ((-R : ℝ) : ℂ) * Complex.I) = 0 := fun x =>
    hf0 _ (hout _ (Or.inr (by simp [abs_of_pos hRR])))
  have b2 : ∀ x : ℝ, f (x + ((R : ℝ) : ℂ) * Complex.I) = 0 := fun x =>
    hf0 _ (hout _ (Or.inr (by simp [abs_of_pos hRR])))
  have b3 : ∀ y : ℝ, f (((R : ℝ) : ℂ) + y * Complex.I) = 0 := fun x =>
    hf0 _ (hout _ (Or.inl (by simp [abs_of_pos hRR])))
  have b4 : ∀ y : ℝ, f (((-R : ℝ) : ℂ) + y * Complex.I) = 0 := fun x =>
    hf0 _ (hout _ (Or.inl (by simp [abs_of_pos hRR])))
  simp only [b1, b2, b3, b4, intervalIntegral.integral_zero, smul_zero, sub_zero, add_zero] at key
  -- the double integral is the integral over the plane
  have hvol := Complex.volume_preserving_equiv_real_prod
  have e1 : ∫ w, F w = ∫ q : ℝ × ℝ, F (q.1 + q.2 * Complex.I) := by
    rw [← hvol.symm.integral_comp' (g := F)]
    refine integral_congr_ae (Eventually.of_forall fun q => ?_)
    simp only [Complex.measurableEquivRealProd_symm_apply]
    congr 1
    exact Complex.ext (by simp) (by simp)
  have hi' : Integrable (fun q : ℝ × ℝ => F (q.1 + q.2 * Complex.I)) (volume.prod volume) := by
    have h1 := (hvol.symm.integrable_comp_emb
      (Complex.measurableEquivRealProd.symm.measurableEmbedding) (g := F)).2 hi
    refine h1.congr (Eventually.of_forall fun q => ?_)
    simp only [Function.comp_apply, Complex.measurableEquivRealProd_symm_apply]
    congr 1
    exact Complex.ext (by simp) (by simp)
  change ∫ w, F w = 0
  rw [e1, show (volume : Measure (ℝ × ℝ)) = volume.prod volume from rfl, integral_prod _ hi']
  have hae : ∀ᵐ q : ℝ × ℝ ∂(volume.prod volume), (q.1 + q.2 * Complex.I : ℂ) ∉ E := by
    have h1 : ∀ᵐ z : ℂ, z ∉ E := by
      rw [ae_iff]; simpa using hE.measure_zero volume
    have h2 := hvol.symm.quasiMeasurePreserving.ae h1
    refine h2.mono fun q hq => ?_
    simp only [Complex.measurableEquivRealProd_symm_apply] at hq
    rwa [show (q.1 + q.2 * Complex.I : ℂ) = ⟨q.1, q.2⟩ from Complex.ext (by simp) (by simp)]
  have e2 : ∫ x : ℝ, ∫ y : ℝ, F (x + y * Complex.I) =
      ∫ x in (-R)..R, ∫ y in (-R)..R, Complex.I • f' (x + y * Complex.I) 1 -
        f' (x + y * Complex.I) Complex.I := by
    have c1 : ∀ x : ℝ, ∫ y : ℝ, F (x + y * Complex.I) =
        ∫ y in (-R)..R, F (x + y * Complex.I) := fun x => by
      rw [intervalIntegral.integral_of_le (by linarith),
          setIntegral_eq_integral_of_forall_compl_eq_zero]
      intro y hy
      refine hF0 _ (hout _ (Or.inr ?_))
      simp only [mem_Ioc, not_and_or, not_lt, not_le] at hy
      simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
        Complex.I_im, mul_one, Complex.I_re, mul_zero, add_zero, zero_add]
      rcases hy with h | h
      · exact le_abs.2 (Or.inr (by linarith))
      · exact le_abs.2 (Or.inl h.le)
    simp_rw [c1]
    rw [intervalIntegral.integral_of_le (by linarith : -R ≤ R),
      ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioc (-R) R)]
    · refine setIntegral_congr_ae measurableSet_Ioc ?_
      filter_upwards [Measure.ae_ae_of_ae_prod hae] with x hx _
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [hx] with y hy _ using ((hfd _ hy).2).symm
    · intro x hx
      refine intervalIntegral.integral_zero_ae (Eventually.of_forall fun y _ => ?_)
      refine hF0 _ (hout _ (Or.inl ?_))
      simp only [mem_Ioc, not_and_or, not_lt, not_le] at hx
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
        Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero]
      rcases hx with h | h
      · exact le_abs.2 (Or.inr (by linarith))
      · exact le_abs.2 (Or.inl h.le)
  exact e2.trans key.symm

end Sat17
end RationalBilliards
