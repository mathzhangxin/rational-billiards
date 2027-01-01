/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import PaperLib.Dynamics.HomogeneousTeichmullerRigidity.EskinMirzakhaniMohammadi

/-!
# The interior estimates of Lemma 5.2 in one coordinate disk

Paper, proof of Lemma 5.2 (tex 1673–1685): "A harmonic form of unit Hodge norm has flat sup norm
`O(r_Z^{-1})` outside the disks of radius `2 r_Z`, by the mean value estimate.  In a cone disk of
radius `10 r_Z` use the conformal root coordinate.  The primitive of the form normalized at the zero
is bounded on the concentric disk of radius `5 r_Z` by interior harmonic estimates, since energy is
conformally invariant in dimension two."

* `mean_value_L1`, `mean_value_L2`: `π R² |h(z)|² ≤ ∫_{|w - z| < R} |h|²` for `h` holomorphic.
* `norm_le_of_energy`: the pointwise bound `|h(w)| ≤ E / (√π (R - |w|))` for energy `≤ E²`.
* `prim_le_of_energy`: the primitive with value `0` at the centre is at most
  `E |w| / (√π (R - |w|))`; `prim_root_le`: on the disk of half the **flat** radius
  (`|w|^{k+1} ≤ R^{k+1} / 2`, `w` the root coordinate of a zero of order `k`) it is at most
  `E / (√π (2^{1/(k+1)} - 1))`: a bound that depends on `k` only.

These are facts of one complex variable; the surface does not occur.
-/

open MeasureTheory Set Filter Topology Metric Complex
open scoped ENNReal Real

namespace RationalBilliards
namespace Sat12Com

/-- the mean value inequality on one circle -/
theorem circle_le {h : ℂ → ℂ} {R ρ : ℝ} (hh : DifferentiableOn ℂ h (ball 0 R)) (hρ : 0 < ρ)
    (hρR : ρ < R) : ENNReal.ofReal (2 * π) * ‖h 0‖ₑ ≤
      ∫⁻ θ in Ioo (-π) π, ‖h (Complex.polarCoord.symm (ρ, θ))‖ₑ := by
  have h1 := (hh.mono (closedBall_subset_ball hρR)).circleIntegral_sub_inv_smul
    (mem_ball_self hρ)
  let F : ℝ → ℂ := fun θ => h (circleMap 0 ρ θ)
  have h2 : (∮ z in C(0, ρ), (z - 0)⁻¹ • h z) = ∫ θ in (0 : ℝ)..2 * π, I * F θ := by
    unfold circleIntegral
    refine intervalIntegral.integral_congr fun θ _ => ?_
    have h3 : circleMap 0 ρ θ ≠ 0 := circleMap_ne_center hρ.ne'
    simp only [deriv_circleMap, sub_zero, smul_eq_mul, F]
    field_simp
  rw [h2, intervalIntegral.integral_const_mul] at h1
  have h4 : ∫ θ in (0 : ℝ)..2 * π, F θ = (2 * π : ℂ) * h 0 := by
    have h5 : I * ∫ θ in (0 : ℝ)..2 * π, F θ = I * ((2 * π : ℂ) * h 0) := by
      rw [h1, smul_eq_mul]; ring
    exact mul_left_cancel₀ I_ne_zero h5
  have hper : Function.Periodic F (2 * π) := fun θ => by simp only [F, periodic_circleMap 0 ρ θ]
  have h6 : ∫ θ in (-π)..π, F θ = (2 * π : ℂ) * h 0 := by
    have := hper.intervalIntegral_add_eq 0 (-π)
    rw [zero_add, h4, show -π + 2 * π = π by ring] at this
    exact this.symm
  have e : ENNReal.ofReal (2 * π) * ‖h 0‖ₑ = ‖∫ θ in (-π)..π, F θ‖ₑ := by
    rw [h6, eNorm_mul]
    congr 1
    rw [← ofReal_norm]
    congr 1
    rw [norm_mul, Complex.norm_real, Complex.norm_ofNat, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
  rw [e, intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
  refine (eNorm_integral_le_lintegral_eNorm _).trans (le_of_eq ?_)
  rw [← restrict_Ioo_eq_restrict_Ioc]
  refine lintegral_congr fun θ => ?_
  have h7 : circleMap 0 ρ θ = Complex.polarCoord.symm (ρ, θ) := by
    rw [Complex.polarCoord_symm_apply, circleMap, zero_add, Complex.exp_mul_I]
    push_cast; ring
  simp only [F, h7]

/-- **the mean value inequality** for the area: `π R² |h(0)| ≤ ∫_{|w| < R} |h|` -/
theorem mean_value_L1 {h : ℂ → ℂ} {R : ℝ} (hh : DifferentiableOn ℂ h (ball 0 R)) (hR : 0 < R) :
    ENNReal.ofReal (π * R ^ 2) * ‖h 0‖ₑ ≤ ∫⁻ w in ball (0 : ℂ) R, ‖h w‖ₑ := by
  have h1 := Complex.lintegral_comp_polarCoord_symm ((ball (0 : ℂ) R).indicator fun w => ‖h w‖ₑ)
  rw [lintegral_indicator measurableSet_ball] at h1
  rw [← h1]
  have hm : Measurable fun p : ℝ × ℝ => ENNReal.ofReal p.1 *
      (ball (0 : ℂ) R).indicator (fun w => ‖h w‖ₑ) (Complex.polarCoord.symm p) := by
    have h2 : Measurable ((ball (0 : ℂ) R).indicator fun w => ‖h w‖ₑ) := by
      have h3 : ContinuousOn (fun w => ‖h w‖ₑ) (ball (0 : ℂ) R) := hh.continuousOn.eNorm
      classical
      have h4 := h3.measurable_piecewise (g := 0) continuousOn_const measurableSet_ball
      rwa [piecewise_eq_indicator] at h4
    refine (ENNReal.measurable_ofReal.comp measurable_fst).mul (h2.comp ?_)
    change Measurable fun p : ℝ × ℝ => Complex.polarCoord.symm p
    simp only [Complex.polarCoord_symm_apply]
    fun_prop
  have hI : ∫⁻ ρ in Ioo 0 R, ENNReal.ofReal ρ = ENNReal.ofReal (R ^ 2 / 2) := by
    rw [← ofReal_integral_eq_lintegral_ofReal, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le hR.le, integral_id]
    · congr 1; ring
    · exact (continuous_id.integrableOn_Icc (a := 0) (b := R)).mono_set Ioo_subset_Icc_self
    · exact (ae_restrict_mem measurableSet_Ioo).mono fun ρ hρ => hρ.1.le
  calc ENNReal.ofReal (π * R ^ 2) * ‖h 0‖ₑ
      = ∫⁻ ρ in Ioo 0 R, ENNReal.ofReal ρ * (ENNReal.ofReal (2 * π) * ‖h 0‖ₑ) := by
        rw [lintegral_mul_const _ ENNReal.measurable_ofReal, hI, ← mul_assoc,
          ← ENNReal.ofReal_mul (by positivity)]
        congr 2; ring
    _ ≤ ∫⁻ ρ in Ioo 0 R, ∫⁻ θ in Ioo (-π) π, ENNReal.ofReal ρ *
          (ball (0 : ℂ) R).indicator (fun w => ‖h w‖ₑ) (Complex.polarCoord.symm (ρ, θ)) := by
        refine setLIntegral_mono' measurableSet_Ioo fun ρ hρ => ?_
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        gcongr
        refine (circle_le hh hρ.1 hρ.2).trans (lintegral_mono fun θ => ?_)
        rw [indicator_of_mem]
        rw [mem_ball_zero_iff, Complex.norm_polarCoord_symm]
        exact (abs_of_pos hρ.1).trans_lt hρ.2
    _ ≤ ∫⁻ ρ in Ioi (0 : ℝ), ∫⁻ θ in Ioo (-π) π, ENNReal.ofReal ρ *
          (ball (0 : ℂ) R).indicator (fun w => ‖h w‖ₑ) (Complex.polarCoord.symm (ρ, θ)) :=
        lintegral_mono_set Ioo_subset_Ioi_self
    _ = _ := by
        simp only [smul_eq_mul]
        rw [show polarCoord.target = Ioi (0 : ℝ) ×ˢ Ioo (-π) π from rfl, Measure.volume_eq_prod,
          ← Measure.prod_restrict, lintegral_prod _ hm.aemeasurable]

/-- **the mean value estimate for the energy** (tex 1673–1675): `π R² |h(z)|² ≤ ∫ |h|²` over the
disk of radius `R` around `z` -/
theorem mean_value_L2 {h : ℂ → ℂ} {z : ℂ} {R : ℝ} (hh : DifferentiableOn ℂ h (ball z R))
    (hR : 0 < R) : ENNReal.ofReal (π * R ^ 2) * ‖h z‖ₑ ^ 2 ≤ ∫⁻ w in ball z R, ‖h w‖ₑ ^ 2 := by
  have h1 : DifferentiableOn ℂ (fun w => h (z + w) ^ 2) (ball 0 R) := by
    refine DifferentiableOn.pow ?_ 2
    refine hh.comp (by fun_prop) fun w hw => ?_
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left]
    exact mem_ball_zero_iff.1 hw
  have h2 := mean_value_L1 h1 hR
  simp only [add_zero, eNorm_pow] at h2
  refine h2.trans (le_of_eq ?_)
  have h3 := (measurePreserving_add_left (volume : Measure ℂ) z).setLIntegral_comp_preimage_emb
    (MeasurableEquiv.addLeft z).measurableEmbedding (fun w => ‖h w‖ₑ ^ 2) (ball z R)
  rw [← h3]
  congr 2
  ext w
  simp [dist_eq_norm]

/-- **the pointwise bound from the energy** (tex 1676–1679) -/
theorem norm_le_of_energy {h : ℂ → ℂ} {R E : ℝ} (hh : DifferentiableOn ℂ h (ball 0 R)) (hE : 0 ≤ E)
    (hen : ∫⁻ w in ball (0 : ℂ) R, ‖h w‖ₑ ^ 2 ≤ ENNReal.ofReal (E ^ 2)) {w : ℂ} (hw : ‖w‖ < R) :
    ‖h w‖ ≤ E / (√π * (R - ‖w‖)) := by
  have hr : 0 < R - ‖w‖ := sub_pos.2 hw
  have hsub : ball w (R - ‖w‖) ⊆ ball 0 R := ball_subset_ball' (by rw [dist_zero_right]; linarith)
  have h1 := ((mean_value_L2 (hh.mono hsub) hr).trans (lintegral_mono_set hsub)).trans hen
  rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_le_ofReal_iff (sq_nonneg _)] at h1
  rw [le_div_iff₀ (by positivity)]
  refine le_of_sq_le_sq ?_ hE
  calc (‖h w‖ * (√π * (R - ‖w‖))) ^ 2 = π * (R - ‖w‖) ^ 2 * ‖h w‖ ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt Real.pi_pos.le]; ring
    _ ≤ E ^ 2 := h1

/-- **the primitive normalized at the centre** (tex 1676–1679) -/
theorem prim_le_of_energy {h F : ℂ → ℂ} {R E : ℝ} (hh : DifferentiableOn ℂ h (ball 0 R))
    (hE : 0 ≤ E) (hen : ∫⁻ w in ball (0 : ℂ) R, ‖h w‖ₑ ^ 2 ≤ ENNReal.ofReal (E ^ 2))
    (hF : ∀ w ∈ ball (0 : ℂ) R, HasDerivAt F (h w) w) (hF0 : F 0 = 0) {w : ℂ} (hw : ‖w‖ < R) :
    ‖F w‖ ≤ E / (√π * (R - ‖w‖)) * ‖w‖ := by
  have h0 : (0 : ℂ) ∈ closedBall (0 : ℂ) ‖w‖ := mem_closedBall_self (norm_nonneg _)
  have h1 := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (𝕜 := ℂ) (f := F) (f' := h)
    (s := closedBall 0 ‖w‖) (C := E / (√π * (R - ‖w‖)))
    (fun x hx => (hF x (closedBall_subset_ball hw hx)).hasDerivWithinAt) (fun x hx => ?_)
    (convex_closedBall _ _) h0 (y := w) (by simp)
  · simpa [hF0] using h1
  · have hx' : ‖x‖ ≤ ‖w‖ := mem_closedBall_zero_iff.1 hx
    refine (norm_le_of_energy hh hE hen (hx'.trans_lt hw)).trans ?_
    have : 0 < R - ‖w‖ := sub_pos.2 hw
    gcongr

/-- **on the disk of half the flat radius** (tex 1676–1679: radii `10 r_Z`, `5 r_Z`): in the root
coordinate `w` at a zero of order `k`, where the flat distance to the zero is `|w|^{k+1}`, the
normalized primitive is bounded by a constant that depends on `k` and the energy only -/
theorem prim_root_le {h F : ℂ → ℂ} {R E : ℝ} (k : ℕ) (hR : 0 < R)
    (hh : DifferentiableOn ℂ h (ball 0 R)) (hE : 0 ≤ E)
    (hen : ∫⁻ w in ball (0 : ℂ) R, ‖h w‖ₑ ^ 2 ≤ ENNReal.ofReal (E ^ 2))
    (hF : ∀ w ∈ ball (0 : ℂ) R, HasDerivAt F (h w) w) (hF0 : F 0 = 0) {w : ℂ}
    (hw : ‖w‖ ^ (k + 1) ≤ R ^ (k + 1) / 2) :
    ‖F w‖ ≤ E / (√π * (2 ^ ((k + 1 : ℝ)⁻¹) - 1)) := by
  set t : ℝ := 2 ^ ((k + 1 : ℝ)⁻¹) with ht
  have hk : (0 : ℝ) < (k + 1 : ℝ)⁻¹ := by positivity
  have ht1 : 1 < t := Real.one_lt_rpow (by norm_num) hk
  have htk : t ^ (k + 1) = 2 := by
    rw [ht, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    push_cast
    rw [inv_mul_cancel₀ (by positivity), Real.rpow_one]
  have h1 : t * ‖w‖ ≤ R := by
    refine le_of_pow_le_pow_left₀ (n := k + 1) (by omega) hR.le ?_
    rw [mul_pow, htk]; linarith
  have hw0 := norm_nonneg w
  have hlt : ‖w‖ < R := by
    rcases hw0.eq_or_lt with h0 | h0
    · rwa [← h0]
    · nlinarith
  refine (prim_le_of_energy hh hE hen hF hF0 hlt).trans ?_
  have h2 : (t - 1) * ‖w‖ ≤ R - ‖w‖ := by linarith
  have h3 : 0 < R - ‖w‖ := sub_pos.2 hlt
  have h4 : 0 < t - 1 := by linarith
  have hπ : 0 < √π := Real.sqrt_pos.2 Real.pi_pos
  rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
  calc E * ‖w‖ * (√π * (t - 1)) = E * √π * ((t - 1) * ‖w‖) := by ring
    _ ≤ E * √π * (R - ‖w‖) := by gcongr
    _ = _ := by ring

end Sat12Com
end RationalBilliards
