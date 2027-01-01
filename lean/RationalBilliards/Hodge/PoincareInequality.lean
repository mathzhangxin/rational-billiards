/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Hodge.Regularity

/-!
# The values at the zeros of a function with small energy

Used for the continuous dependence of the harmonic representatives (paper v14, tex 812, 1647–1649).
`a` is a translation structure, `ν` its area measure.  `zero_osc`: for a real `C¹` function `G` that
is the real part of a holomorphic function in a fixed disk about each zero, the differences
`G (p_i) - G (p_j)` tend to `0` with the energy `∫ |dG|²`.

Proof: `plane_poin` is Poincaré's inequality on a disk (the fundamental theorem of calculus along
segments and translation invariance); `chain` passes from disk to disk (the surface is connected);
at the zeros the mean value property.
-/

open Set Filter Topology Metric MeasureTheory Dynamics
open scoped ENNReal Manifold ComplexConjugate Real

namespace RationalBilliards
namespace Sat19Com

open Sec13 Sat11Top Sat12Com Cx Sat13 TauCeti.RiemannSurface

set_option linter.unusedSectionVars false

/-- **Poincaré's inequality on a disk** -/
theorem plane_poin {φ : ℂ → ℝ} {c : ℂ} {r : ℝ}
    (hφ : ∀ z ∈ ball c (3 * r), DifferentiableAt ℝ φ z)
    (hc : ContinuousOn (fderiv ℝ φ) (ball c (3 * r))) :
    ∫⁻ x in ball c r, ∫⁻ y in ball c r, ‖φ y - φ x‖ₑ ≤
      ENNReal.ofReal (2 * r) * volume (ball (0 : ℂ) (2 * r)) *
        ∫⁻ z in ball c (3 * r), ‖fderiv ℝ φ z‖ₑ := by
  let D : ℂ → ℝ≥0∞ := (ball c (3 * r)).indicator fun z => ‖fderiv ℝ φ z‖ₑ
  have hD : Measurable D := (measurable_fderiv ℝ φ).eNorm.indicator measurableSet_ball
  -- along a segment
  have h1 : ∀ x ∈ ball c r, ∀ w ∈ ball (0 : ℂ) (2 * r),
      ‖φ (x + w) - φ x‖ₑ ≤ ENNReal.ofReal (2 * r) * ∫⁻ t in Ioc (0 : ℝ) 1, D (x + (t : ℂ) * w) := by
    intro x hx w hw
    have hw' : ‖w‖ < 2 * r := mem_ball_zero_iff.1 hw
    have hin : ∀ t ∈ Icc (0 : ℝ) 1, x + (t : ℂ) * w ∈ ball c (3 * r) := fun t ht => by
      have h2 : ‖x - c‖ < r := mem_ball_iff_norm.1 hx
      have h3 : ‖(t : ℂ) * w‖ ≤ ‖w‖ := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1]
        exact mul_le_of_le_one_left (norm_nonneg _) ht.2
      refine mem_ball_iff_norm.2 ?_
      calc ‖x + (t : ℂ) * w - c‖ = ‖(x - c) + (t : ℂ) * w‖ := by congr 1; ring
        _ ≤ ‖x - c‖ + ‖(t : ℂ) * w‖ := norm_add_le _ _
        _ < _ := by linarith
    have hl : Continuous fun t : ℝ => x + (t : ℂ) * w := by fun_prop
    have hd : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun t : ℝ => φ (x + (t : ℂ) * w))
        (fderiv ℝ φ (x + (t : ℂ) * w) w) t := fun t ht => by
      rw [uIcc_of_le zero_le_one] at ht
      have h3 : HasDerivAt (fun t : ℝ => x + (t : ℂ) * w) w t := by
        have h4 := ((hasDerivAt_id t).ofReal_comp.mul_const w).const_add x
        simpa using h4
      exact (hφ _ (hin t ht)).hasFDerivAt.comp_hasDerivAt t h3
    have hcn : ContinuousOn (fun t : ℝ => fderiv ℝ φ (x + (t : ℂ) * w) w) (uIcc 0 1) := by
      rw [uIcc_of_le zero_le_one]
      exact (hc.comp hl.continuousOn hin).clm_apply continuousOn_const
    have h2 := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hcn.intervalIntegrable
    have h3 : φ (x + w) - φ x = ∫ t in Ioc (0 : ℝ) 1, fderiv ℝ φ (x + (t : ℂ) * w) w := by
      rw [← intervalIntegral.integral_of_le zero_le_one, h2]; simp
    rw [h3]
    refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_mono' measurableSet_Ioc fun t ht => ?_
    have h4 : D (x + (t : ℂ) * w) = ‖fderiv ℝ φ (x + (t : ℂ) * w)‖ₑ :=
      indicator_of_mem (hin t ⟨ht.1.le, ht.2⟩) _
    rw [h4]
    refine (ContinuousLinearMap.le_opENorm _ _).trans
      ((mul_comm _ _).le.trans (mul_le_mul_left ?_ _))
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal hw'.le
  -- the translation of the inner variable
  have h2 : ∀ x ∈ ball c r, ∫⁻ y in ball c r, ‖φ y - φ x‖ₑ ≤
      ∫⁻ w in ball (0 : ℂ) (2 * r), ENNReal.ofReal (2 * r) *
        ∫⁻ t in Ioc (0 : ℝ) 1, D (x + (t : ℂ) * w) := by
    intro x hx
    rw [← lintegral_indicator measurableSet_ball, ← lintegral_indicator measurableSet_ball,
      ← lintegral_add_left_eq_self _ x]
    refine lintegral_mono fun w => ?_
    by_cases hw : x + w ∈ ball c r
    · have h3 : w ∈ ball (0 : ℂ) (2 * r) := by
        have h4 : ‖x + w - c‖ < r := mem_ball_iff_norm.1 hw
        have h5 : ‖x - c‖ < r := mem_ball_iff_norm.1 hx
        refine mem_ball_zero_iff.2 ?_
        calc ‖w‖ = ‖(x + w - c) - (x - c)‖ := by congr 1; ring
          _ ≤ ‖x + w - c‖ + ‖x - c‖ := norm_sub_le _ _
          _ < _ := by linarith
      rw [indicator_of_mem hw, indicator_of_mem h3]
      exact h1 x hx w h3
    · rw [indicator_of_notMem hw]; exact zero_le
  have hm : Measurable fun q : (ℂ × ℂ) × ℝ => D (q.1.1 + (q.2 : ℂ) * q.1.2) :=
    hD.comp (by fun_prop)
  have hm2 : Measurable fun q : ℂ × ℂ => ∫⁻ t in Ioc (0 : ℝ) 1, D (q.1 + (t : ℂ) * q.2) :=
    hm.lintegral_prod_right'
  have hm3 : ∀ w : ℂ, Measurable fun q : ℂ × ℝ => D (q.1 + (q.2 : ℂ) * w) := fun w =>
    hD.comp (by fun_prop)
  calc ∫⁻ x in ball c r, ∫⁻ y in ball c r, ‖φ y - φ x‖ₑ
      ≤ ∫⁻ x in ball c r, ∫⁻ w in ball (0 : ℂ) (2 * r), ENNReal.ofReal (2 * r) *
        ∫⁻ t in Ioc (0 : ℝ) 1, D (x + (t : ℂ) * w) := setLIntegral_mono' measurableSet_ball h2
    _ ≤ ∫⁻ x, ∫⁻ w in ball (0 : ℂ) (2 * r), ENNReal.ofReal (2 * r) *
        ∫⁻ t in Ioc (0 : ℝ) 1, D (x + (t : ℂ) * w) := setLIntegral_le_lintegral _ _
    _ = ∫⁻ w in ball (0 : ℂ) (2 * r), ∫⁻ x, ENNReal.ofReal (2 * r) *
        ∫⁻ t in Ioc (0 : ℝ) 1, D (x + (t : ℂ) * w) :=
      lintegral_lintegral_swap (hm2.const_mul _).aemeasurable
    _ = ∫⁻ _w in ball (0 : ℂ) (2 * r), ENNReal.ofReal (2 * r) * ∫⁻ z, D z := by
      refine lintegral_congr fun w => ?_
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        lintegral_lintegral_swap (hm3 w).aemeasurable]
      congr 1
      have h3 : ∀ t : ℝ, ∫⁻ x, D (x + (t : ℂ) * w) = ∫⁻ z, D z := fun t =>
        lintegral_add_right_eq_self _ _
      simp only [h3]
      rw [setLIntegral_const, Real.volume_Ioc]; simp
    _ = _ := by
      rw [setLIntegral_const, lintegral_indicator measurableSet_ball]; ring

/-- `a ≤ s a² + 1 / s` -/
lemma le_sq_add (a : ℝ≥0∞) {s : ℝ≥0∞} (hs : s ≠ 0) (hs' : s ≠ ⊤) : a ≤ s * a ^ 2 + s⁻¹ := by
  rcases le_or_gt a s⁻¹ with h | h
  · exact h.trans le_add_self
  · refine le_trans ?_ le_self_add
    have h1 : 1 ≤ s * a := by
      rw [← ENNReal.mul_inv_cancel hs hs']
      exact mul_le_mul_right h.le s
    calc a = 1 * a := (one_mul a).symm
      _ ≤ s * a * a := mul_le_mul_left h1 a
      _ = _ := by ring

/-- the constants -/
lemma exists_eps {C V : ℝ≥0∞} (hC : C ≠ ⊤) (hV : V ≠ ⊤) {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ s δ : ℝ≥0∞, s ≠ 0 ∧ s ≠ ⊤ ∧ δ ≠ 0 ∧ C * (s * δ + s⁻¹ * V) ≤ ε := by
  have h1 : Tendsto (fun n : ℕ => C * V * (n : ℝ≥0∞)⁻¹) atTop (𝓝 (C * V * 0)) :=
    ENNReal.Tendsto.const_mul ENNReal.tendsto_inv_nat_nhds_zero
      (Or.inr (ENNReal.mul_ne_top hC hV))
  rw [mul_zero] at h1
  have hε2 : (0 : ℝ≥0∞) < ε / 2 := ENNReal.half_pos hε
  obtain ⟨n, hn, hn0⟩ := ((h1.eventually (gt_mem_nhds hε2)).and (eventually_gt_atTop 0)).exists
  have h2 : Tendsto (fun k : ℕ => C * n * (k : ℝ≥0∞)⁻¹) atTop (𝓝 (C * n * 0)) :=
    ENNReal.Tendsto.const_mul ENNReal.tendsto_inv_nat_nhds_zero
      (Or.inr (ENNReal.mul_ne_top hC (ENNReal.natCast_ne_top n)))
  rw [mul_zero] at h2
  obtain ⟨k, hk⟩ := (h2.eventually (gt_mem_nhds hε2)).exists
  refine ⟨n, (k : ℝ≥0∞)⁻¹, by exact_mod_cast hn0.ne', ENNReal.natCast_ne_top n,
    ENNReal.inv_ne_zero.2 (ENNReal.natCast_ne_top k), ?_⟩
  calc C * (n * (k : ℝ≥0∞)⁻¹ + (n : ℝ≥0∞)⁻¹ * V)
      = C * n * (k : ℝ≥0∞)⁻¹ + C * V * (n : ℝ≥0∞)⁻¹ := by ring
    _ ≤ ε / 2 + ε / 2 := add_le_add hk.le hn.le
    _ = ε := ENNReal.add_halves ε

/-- the mean value inequality for a real part -/
lemma mean_real {F : ℂ → ℂ} {c : ℂ} {r R : ℝ} (hF : DifferentiableOn ℂ F (ball c R)) (hr : 0 < r)
    (hrR : r < R) (s : ℝ) :
    ENNReal.ofReal (kc r) * ‖(F c).re - s‖ₑ ≤ ∫⁻ w in ball c r, ‖(F w).re - s‖ₑ := by
  have h1 := radial_mean (f := fun w => F w - s) (hF.sub_const _) hr hrR
  by_cases hi : Integrable fun w => (ker r (c - w) : ℂ) * (F w - s)
  swap
  · rw [integral_undef hi, eq_comm, mul_eq_zero, sub_eq_zero] at h1
    rw [h1.resolve_left (Complex.ofReal_ne_zero.2 (kc_pos hr).ne')]
    simp
  have h2 := integral_re hi
  have h3 : ∫ w, ker r (c - w) * ((F w).re - s) = kc r * ((F c).re - s) := by
    refine Eq.trans ?_ (h2.trans ?_)
    · refine integral_congr_ae (Eventually.of_forall fun w => ?_)
      show _ = ((ker r (c - w) : ℂ) * (F w - s)).re
      rw [Complex.re_ofReal_mul]; simp
    · rw [h1]
      show ((kc r : ℂ) * (F c - s)).re = _
      rw [Complex.re_ofReal_mul]; simp
  have h4 : ENNReal.ofReal (kc r) * ‖(F c).re - s‖ₑ = ‖kc r * ((F c).re - s)‖ₑ := by
    rw [eNorm_mul, Real.eNorm_of_nonneg (kc_pos hr).le]
  rw [h4, ← h3]
  refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
  rw [← lintegral_indicator measurableSet_ball]
  refine lintegral_mono fun w => ?_
  by_cases hw : w ∈ ball c r
  · rw [indicator_of_mem hw, eNorm_mul]
    refine mul_le_of_le_one_left zero_le ?_
    rw [Real.eNorm_of_nonneg (ker_nonneg _ _)]
    exact ENNReal.ofReal_le_one.2 (ker_le _ _)
  · have h5 : r ≤ ‖c - w‖ := by
      rw [mem_ball_iff_norm, not_lt, norm_sub_rev] at hw; exact hw
    simp only
    rw [ker_zero hr h5]; simp

section Surface

variable {S₀ : Type} [TopologicalSpace S₀] [T2Space S₀] [CompactSpace S₀] [ConnectedSpace S₀]
  [bc : ChartedSpace ℂ S₀] [IsManifold 𝓘(ℝ, ℂ) ((⊤ : ℕ∞) : WithTop ℕ∞) S₀] {m : ℕ}
  {p₀ : Fin m → S₀} {κ : Fin m → ℕ} {a : TranslationStructure S₀ p₀ κ} {ν : Measure (Cx a)}

/-- (D) a real `C¹` function, in the charts -/
def C1 (ψ : Cx a → ℝ) : Prop :=
  Continuous ψ ∧ ∀ x, ContDiffOn ℝ 1 (fun w => ψ ((chartAt ℂ x).symm w)) (chartAt ℂ x).target

lemma C1.of {G : S₀ → ℂ} (hG : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 G) :
    C1 (a := a) fun y : Cx a => (G y).re := by
  refine ⟨Complex.continuous_re.comp hG.continuous, fun x w hw => ?_⟩
  have hz : chartAt ℂ x ∈ atlas ℂ (Cx a) := chart_mem_atlas ℂ _
  have h2 : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 (fun w => G (Zs a (chartAt ℂ x) w)) w :=
    ContMDiffAt.comp (I' := 𝓘(ℝ, ℂ)) (g := G) (f := Zs a (chartAt ℂ x)) w (hG _)
      (contMDiffAt_Zs hz hw)
  exact (Complex.reCLM.contDiff.contDiffAt.comp _
      (contMDiffAt_iff_contDiffAt.1 h2)).contDiffWithinAt

/-- (D) the energy of a real function -/
noncomputable def En (ν : Measure (Cx a)) (ψ : Cx a → ℝ) : ℝ≥0∞ :=
  ∫⁻ x, ‖Sat17.gr (om a) ψ x‖ₑ ^ 2 ∂ν

/-- the energy in a chart -/
lemma en_chart (hν : IsEnergy (om a) ν) {ψ : Cx a → ℝ} (hψ : C1 ψ) (x : Cx a) {B : Set ℂ}
    (hB : IsOpen B) (hBt : B ⊆ (chartAt ℂ x).target) :
    ∫⁻ w in B, ‖Sat17.cg (fun w => ψ ((chartAt ℂ x).symm w)) w‖ₑ ^ 2 ≤ En ν ψ := by
  let P : Set (Cx a) := range p₀
  set c := chartAt ℂ x with hc
  have hcm : c ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 (Cx a) := IsManifold.chart_mem_maximalAtlas _
  set N := c.source ∩ c ⁻¹' B with hN
  have hNo : IsOpen N := c.isOpen_inter_preimage hB
  have h2 := Sat17.lintegral_chart (Sat17.om_holo a) hν hcm (s := N) inter_subset_left
    hNo.measurableSet fun y => ‖Sat17.gr (om a) ψ y‖ₑ ^ 2
  have h3 : c '' N = B := by
    ext w
    constructor
    · rintro ⟨y, hy, rfl⟩; exact hy.2
    · intro hw
      exact ⟨c.symm w, ⟨c.map_target (hBt hw), by
        rw [mem_preimage, c.right_inv (hBt hw)]; exact hw⟩, c.right_inv (hBt hw)⟩
  rw [h3] at h2
  refine le_trans (le_of_eq ?_) (setLIntegral_le_lintegral N _)
  rw [h2]
  have hfin : (c '' (c.source ∩ P)).Finite := ((finite_range p₀).subset inter_subset_right).image c
  refine setLIntegral_congr_fun_ae hB.measurableSet ?_
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 (hfin.measure_zero volume)] with w hw hwB
  have hwt := hBt hwB
  have hs := c.map_target hwt
  have hP : c.symm w ∉ P := fun h => hw ⟨c.symm w, ⟨hs, h⟩, c.right_inv hwt⟩
  have h4 := Sat17.gr_spec (η := om a) (f := ψ) hcm hs (Sat17.om_ne_zero a _ hP) (by
    rw [c.right_inv hwt]
    exact ((hψ.2 x).contDiffAt (c.open_target.mem_nhds hwt)).differentiableAt one_ne_zero)
  rw [c.right_inv hwt] at h4
  rw [h4, eNorm_mul, mul_pow, mul_comm]

/-- **the local inequality** in a chart, for the measure of the chart -/
theorem osc_chart (hν : IsEnergy (om a) ν) (x : Cx a) {r : ℝ}
    (hr : ball (chartAt ℂ x x) (3 * r) ⊆ (chartAt ℂ x).target) {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ δ ≠ 0, ∀ ψ : Cx a → ℝ, C1 ψ → En ν ψ ≤ δ →
      ∫⁻ u in ball (chartAt ℂ x x) r, ∫⁻ v in ball (chartAt ℂ x x) r,
        ‖ψ ((chartAt ℂ x).symm v) - ψ ((chartAt ℂ x).symm u)‖ₑ ≤ ε := by
  set c := chartAt ℂ x with hc
  obtain ⟨s, δ, hs, hs', hδ, h1⟩ := exists_eps
    (C := ENNReal.ofReal (2 * r) * volume (ball (0 : ℂ) (2 * r)))
    (V := volume (ball (c x) (3 * r)))
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top measure_ball_lt_top.ne) measure_ball_lt_top.ne hε
  refine ⟨δ, hδ, fun ψ hψ he => ?_⟩
  have hd := (hψ.2 x).mono hr
  have h2 := plane_poin (φ := fun w => ψ (c.symm w)) (c := c x) (r := r)
    (fun z hz => (hd.contDiffAt (isOpen_ball.mem_nhds hz)).differentiableAt one_ne_zero)
    (hd.continuousOn_fderiv_of_isOpen isOpen_ball le_rfl)
  refine h2.trans (le_trans (mul_le_mul_right ?_ _) h1)
  have h3 : ∀ w, ‖fderiv ℝ (fun w => ψ (c.symm w)) w‖ₑ ≤
      s * ‖Sat17.cg (fun w => ψ (c.symm w)) w‖ₑ ^ 2 + s⁻¹ := fun w => by
    refine le_trans ?_ (le_sq_add _ hs hs')
    rw [← ofReal_norm, ← ofReal_norm]
    refine ENNReal.ofReal_le_ofReal (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v =>
        ?_)
    rw [Sat17.fderiv_eq_cg, ← norm_mul]
    exact Complex.abs_re_le_norm _
  refine (lintegral_mono h3).trans ?_
  rw [lintegral_add_right _ measurable_const, lintegral_const_mul' _ _ hs', setLIntegral_const]
  gcongr
  exact (en_chart hν hψ x isOpen_ball hr).trans he

/-- the area is at most a multiple of the measure of the chart -/
lemma area_chart (hν : IsEnergy (om a) ν) (x : Cx a) {r : ℝ}
    (hr : closedBall (chartAt ℂ x x) r ⊆ (chartAt ℂ x).target) :
    ∃ M : ℝ≥0∞, M ≠ ⊤ ∧ ∀ f : Cx a → ℝ≥0∞,
      ∫⁻ y in (chartAt ℂ x).source ∩ chartAt ℂ x ⁻¹' ball (chartAt ℂ x x) r, f y ∂ν ≤
        M * ∫⁻ w in ball (chartAt ℂ x x) r, f ((chartAt ℂ x).symm w) := by
  set c := chartAt ℂ x with hc
  have hcm : c ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 (Cx a) := IsManifold.chart_mem_maximalAtlas _
  obtain ⟨K, hK⟩ := (isCompact_closedBall (c x) r).exists_bound_of_continuousOn
    ((Sat17.continuousOn_coeff (Sat17.om_holo a) hcm).continuousOn.mono hr)
  refine ⟨ENNReal.ofReal K ^ 2, ENNReal.pow_ne_top ENNReal.ofReal_ne_top, fun f => ?_⟩
  set N := c.source ∩ c ⁻¹' ball (c x) r with hN
  have hNo : IsOpen N := c.isOpen_inter_preimage isOpen_ball
  rw [Sat17.lintegral_chart (Sat17.om_holo a) hν hcm (s := N) inter_subset_left hNo.measurableSet f,
    ← lintegral_const_mul' _ _ (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)]
  have h3 : c '' N ⊆ ball (c x) r := by rintro _ ⟨y, hy, rfl⟩; exact hy.2
  refine (lintegral_mono_set h3).trans (setLIntegral_mono' measurableSet_ball fun w hw => ?_)
  gcongr
  rw [← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal (hK w (ball_subset_closedBall hw))

/-- (D) the oscillation between two sets tends to `0` with the energy -/
def Osc (ν : Measure (Cx a)) (U V : Set (Cx a)) : Prop :=
  ∀ ε : ℝ≥0∞, ε ≠ 0 → ∃ δ : ℝ≥0∞, δ ≠ 0 ∧ ∀ ψ : Cx a → ℝ, C1 ψ → En ν ψ ≤ δ →
    ∫⁻ u in U, ∫⁻ v in V, ‖ψ v - ψ u‖ₑ ∂ν ∂ν ≤ ε

lemma Osc.mono {U U' V V' : Set (Cx a)} (h : Osc ν U V) (hU : U' ⊆ U) (hV : V' ⊆ V) :
    Osc ν U' V' := fun ε hε => by
  obtain ⟨δ, hδ, h1⟩ := h ε hε
  exact ⟨δ, hδ, fun ψ hψ he => ((lintegral_mono_set hU).trans
    (lintegral_mono fun u => lintegral_mono_set hV)).trans (h1 ψ hψ he)⟩

/-- division of the constants -/
lemma exists_div {M ε : ℝ≥0∞} (hM : M ≠ ⊤) (hε : ε ≠ 0) : ∃ ε' : ℝ≥0∞, ε' ≠ 0 ∧ M * ε' ≤ ε := by
  rcases eq_or_ne M 0 with rfl | h0
  · exact ⟨1, one_ne_zero, by rw [zero_mul]; exact zero_le⟩
  · exact ⟨ε / M, (ENNReal.div_pos hε hM).ne', ENNReal.mul_div_le⟩

/-- **the local inequality** for the area -/
theorem osc_local (hν : IsEnergy (om a) ν) (x : Cx a) : ∃ U : Set (Cx a), IsOpen U ∧ x ∈ U ∧
    Osc ν U U := by
  set c := chartAt ℂ x with hc
  have hcx : x ∈ c.source := mem_chart_source ℂ _
  obtain ⟨R, hR, hRt⟩ := Metric.nhds_basis_closedBall.mem_iff.1
    (c.open_target.mem_nhds (c.map_source hcx))
  have hr3 : ball (c x) (3 * (R / 3)) ⊆ c.target := by
    rw [mul_div_cancel₀ _ (by norm_num : (3 : ℝ) ≠ 0)]
    exact ball_subset_closedBall.trans hRt
  have hr1 : closedBall (c x) (R / 3) ⊆ c.target :=
    (closedBall_subset_closedBall (by linarith)).trans hRt
  obtain ⟨M, hM, hMf⟩ := area_chart hν x hr1
  refine ⟨c.source ∩ c ⁻¹' ball (c x) (R / 3), c.isOpen_inter_preimage isOpen_ball,
    ⟨hcx, mem_ball_self (x := c x) (div_pos hR three_pos)⟩, fun ε hε => ?_⟩
  obtain ⟨ε', hε', hle⟩ := exists_div (M := M * M) (ENNReal.mul_ne_top hM hM) hε
  obtain ⟨δ, hδ, h1⟩ := osc_chart hν x hr3 hε'
  refine ⟨δ, hδ, fun ψ hψ he => ?_⟩
  have e1 := hMf fun u => ∫⁻ v in c.source ∩ c ⁻¹' ball (c x) (R / 3), ‖ψ v - ψ u‖ₑ ∂ν
  have e2 : ∫⁻ w in ball (c x) (R / 3), ∫⁻ v in c.source ∩ c ⁻¹' ball (c x) (R / 3),
      ‖ψ v - ψ (c.symm w)‖ₑ ∂ν ≤ ∫⁻ w in ball (c x) (R / 3), M * ∫⁻ v in ball (c x) (R / 3),
        ‖ψ (c.symm v) - ψ (c.symm w)‖ₑ :=
    lintegral_mono fun w => hMf fun v => ‖ψ v - ψ (c.symm w)‖ₑ
  rw [lintegral_const_mul' _ _ hM] at e2
  refine e1.trans ((mul_le_mul_right e2 M).trans ?_)
  rw [← mul_assoc]
  exact (mul_le_mul_right (h1 ψ hψ he) _).trans hle

/-- every nonempty open set has positive area -/
lemma area_pos' (hν : IsEnergy (om a) ν) {O : Set (Cx a)} (hO : IsOpen O) {x : Cx a} (hx : x ∈ O) :
    ν O ≠ 0 := by
  let P : Set (Cx a) := range p₀
  have h1 : ∃ y ∈ O, y ∉ P := by
    by_contra h
    push Not at h
    set c := chartAt ℂ x
    have hcx : x ∈ c.source := mem_chart_source ℂ _
    have h2 : IsOpen (c '' (O ∩ c.source)) :=
      c.isOpen_image_of_subset_source (hO.inter c.open_source) inter_subset_right
    have h3 : (c '' (O ∩ c.source)).Finite :=
      ((show P.Finite from finite_range p₀).subset fun y (hy : y ∈ O ∩ c.source) =>
        h y hy.1).image c
    exact h2.measure_pos volume ⟨_, x, ⟨hx, hcx⟩, rfl⟩ |>.ne' (h3.measure_zero volume)
  obtain ⟨y, hy, hyP⟩ := h1
  exact area_pos hν hO hy hyP

lemma C1.meas {ψ : Cx a → ℝ} (h : C1 ψ) : Measurable fun q : Cx a × Cx a => ‖ψ q.2 - ψ q.1‖ₑ := by
  have hsc : SecondCountableTopology (Cx a) := ChartedSpace.secondCountable_of_sigmaCompact ℂ (Cx a)
  exact ((h.1.comp continuous_snd).sub (h.1.comp continuous_fst)).measurable.eNorm

/-- **from set to set** -/
theorem Osc.trans (hν : IsEnergy (om a) ν) {U V V' W : Set (Cx a)} (h1 : Osc ν U V)
    (h2 : Osc ν V' W) (hV : IsOpen V) (hV' : IsOpen V') {y : Cx a} (hy : y ∈ V) (hy' : y ∈ V') :
    Osc ν U W := fun ε hε => by
  have := finite_energy hν
  set O := V ∩ V' with hO
  have hO0 : ν O ≠ 0 := area_pos' hν (hV.inter hV') ⟨hy, hy'⟩
  have hf : ∀ s : Set (Cx a), ν s ≠ ⊤ := fun s => measure_ne_top ν s
  obtain ⟨ε', hε', hle⟩ := exists_div (M := (ν O)⁻¹ * (ν W + ν U))
    (ENNReal.mul_ne_top (ENNReal.inv_ne_top.2 hO0) (ENNReal.add_ne_top.2 ⟨hf _, hf _⟩)) hε
  obtain ⟨δ, hδ, k1⟩ := (h1.mono subset_rfl inter_subset_left) ε' hε'
  obtain ⟨δ', hδ', k2⟩ := (h2.mono (inter_subset_right (s := V)) subset_rfl) ε' hε'
  refine ⟨min δ δ', by simp [hδ, hδ'], fun ψ hψ he => ?_⟩
  have e1 := k1 ψ hψ (he.trans (min_le_left _ _))
  have e2 := k2 ψ hψ (he.trans (min_le_right _ _))
  have m1 : ∀ u, Measurable fun v => ‖ψ v - ψ u‖ₑ := fun u =>
    (hψ.1.measurable.sub_const _).eNorm
  have m2 : ∀ w, Measurable fun v => ‖ψ w - ψ v‖ₑ := fun w =>
    (measurable_const.sub hψ.1.measurable).eNorm
  have m3 : Measurable fun v => ∫⁻ w in W, ‖ψ w - ψ v‖ₑ ∂ν := hψ.meas.lintegral_prod_right'
  have key : ν O * ∫⁻ u in U, ∫⁻ w in W, ‖ψ w - ψ u‖ₑ ∂ν ∂ν ≤ ν W * ε' + ν U * ε' := by
    calc ν O * ∫⁻ u in U, ∫⁻ w in W, ‖ψ w - ψ u‖ₑ ∂ν ∂ν
        = ∫⁻ u in U, ∫⁻ w in W, ∫⁻ _v in O, ‖ψ w - ψ u‖ₑ ∂ν ∂ν ∂ν := by
          rw [← lintegral_const_mul' _ _ (hf O)]
          refine lintegral_congr fun u => ?_
          rw [← lintegral_const_mul' _ _ (hf O)]
          refine lintegral_congr fun w => ?_
          rw [setLIntegral_const, mul_comm]
      _ ≤ ∫⁻ u in U, ∫⁻ w in W, (∫⁻ v in O, ‖ψ v - ψ u‖ₑ ∂ν + ∫⁻ v in O, ‖ψ w - ψ v‖ₑ ∂ν)
            ∂ν ∂ν := by
          refine lintegral_mono fun u => lintegral_mono fun w => ?_
          rw [← lintegral_add_left (m1 u)]
          refine lintegral_mono fun v => ?_
          have : ψ w - ψ u = (ψ v - ψ u) + (ψ w - ψ v) := by ring
          rw [this]; exact eNorm_add_le _ _
      _ = ∫⁻ u in U, (ν W * ∫⁻ v in O, ‖ψ v - ψ u‖ₑ ∂ν + ∫⁻ v in O, ∫⁻ w in W, ‖ψ w - ψ v‖ₑ
            ∂ν ∂ν) ∂ν := by
          refine lintegral_congr fun u => ?_
          rw [lintegral_add_left measurable_const, setLIntegral_const, mul_comm]
          congr 1
          exact lintegral_lintegral_swap (hψ.meas.comp measurable_swap).aemeasurable
      _ = ν W * ∫⁻ u in U, ∫⁻ v in O, ‖ψ v - ψ u‖ₑ ∂ν ∂ν + ν U * ∫⁻ v in O, ∫⁻ w in W,
            ‖ψ w - ψ v‖ₑ ∂ν ∂ν := by
          rw [lintegral_add_right _ measurable_const, lintegral_const_mul' _ _ (hf W),
            setLIntegral_const]
          ring
      _ ≤ _ := add_le_add (mul_le_mul_right e1 _) (mul_le_mul_right e2 _)
  calc ∫⁻ u in U, ∫⁻ w in W, ‖ψ w - ψ u‖ₑ ∂ν ∂ν
      = (ν O)⁻¹ * (ν O * ∫⁻ u in U, ∫⁻ w in W, ‖ψ w - ψ u‖ₑ ∂ν ∂ν) := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel hO0 (hf O), one_mul]
    _ ≤ (ν O)⁻¹ * (ν W * ε' + ν U * ε') := mul_le_mul_right key _
    _ = (ν O)⁻¹ * (ν W + ν U) * ε' := by ring
    _ ≤ ε := hle

/-- **the oscillation between neighbourhoods of any two points**: the surface is connected -/
theorem chain (hν : IsEnergy (om a) ν) (x y : Cx a) : ∃ U V : Set (Cx a), IsOpen U ∧ IsOpen V ∧
    x ∈ U ∧ y ∈ V ∧ Osc ν U V := by
  obtain ⟨U, hU, hxU, hUU⟩ := osc_local hν x
  let A : Set (Cx a) := {y | ∃ V : Set (Cx a), IsOpen V ∧ y ∈ V ∧ Osc ν U V}
  have hop : IsOpen A := isOpen_iff_forall_mem_open.2 fun y ⟨V, hV, hy, h⟩ =>
    ⟨V, fun z hz => ⟨V, hV, hz, h⟩, hV, hy⟩
  have hcl : IsClosed A := by
    rw [← isOpen_compl_iff]
    refine isOpen_iff_forall_mem_open.2 fun y hy => ?_
    obtain ⟨W, hW, hyW, hWW⟩ := osc_local hν y
    exact ⟨W, fun z hz ⟨V, hV, hzV, h⟩ => hy ⟨W, hW, hyW, h.trans hν hWW hV hW hzV hz⟩, hW, hyW⟩
  have : ConnectedSpace (Cx a) := inferInstanceAs (ConnectedSpace S₀)
  have hA : A = univ := IsClopen.eq_univ ⟨hcl, hop⟩ ⟨x, U, hU, hxU, hUU⟩
  obtain ⟨V, hV, hy, h⟩ : y ∈ A := hA ▸ mem_univ y
  exact ⟨U, V, hU, hV, hxU, hy, h⟩

/-- **the value at a point where the function is harmonic** -/
theorem osc_point (hν : IsEnergy (om a) ν) (x : Cx a) {R : ℝ} (hR : 0 < R)
    (hRt : ball (chartAt ℂ x x) R ⊆ (chartAt ℂ x).target) :
    ∃ U : Set (Cx a), IsOpen U ∧ x ∈ U ∧ ∀ ε : ℝ≥0∞, ε ≠ 0 → ∃ δ : ℝ≥0∞, δ ≠ 0 ∧
      ∀ ψ : Cx a → ℝ, C1 ψ → (∃ F : ℂ → ℂ, DifferentiableOn ℂ F (ball (chartAt ℂ x x) R) ∧
        ∀ w ∈ ball (chartAt ℂ x x) R, ψ ((chartAt ℂ x).symm w) = (F w).re) → En ν ψ ≤ δ →
        ∫⁻ v in U, ‖ψ x - ψ v‖ₑ ∂ν ≤ ε := by
  set c := chartAt ℂ x with hc
  have hcx : x ∈ c.source := mem_chart_source ℂ _
  have hr3 : ball (c x) (3 * (R / 3)) ⊆ c.target := by
    rwa [mul_div_cancel₀ _ (by norm_num : (3 : ℝ) ≠ 0)]
  have hr1 : closedBall (c x) (R / 3) ⊆ c.target :=
    (closedBall_subset_ball (by linarith)).trans hRt
  have hr0 : 0 < R / 3 := by positivity
  obtain ⟨M, hM, hMf⟩ := area_chart hν x hr1
  refine ⟨c.source ∩ c ⁻¹' ball (c x) (R / 3), c.isOpen_inter_preimage isOpen_ball,
    ⟨hcx, mem_ball_self (x := c x) hr0⟩, fun ε hε => ?_⟩
  have hk0 : ENNReal.ofReal (kc (R / 3)) ≠ 0 := (ENNReal.ofReal_pos.2 (kc_pos hr0)).ne'
  obtain ⟨ε', hε', hle⟩ := exists_div (M := M * (ENNReal.ofReal (kc (R / 3)))⁻¹)
    (ENNReal.mul_ne_top hM (ENNReal.inv_ne_top.2 hk0)) hε
  obtain ⟨δ, hδ, h1⟩ := osc_chart hν x hr3 hε'
  refine ⟨δ, hδ, fun ψ hψ ⟨F, hF, hFψ⟩ he => ?_⟩
  have h2 := h1 ψ hψ he
  have h3 : ENNReal.ofReal (kc (R / 3)) * ∫⁻ u in ball (c x) (R / 3), ‖ψ x - ψ (c.symm u)‖ₑ ≤
      ε' := by
    refine le_trans ?_ h2
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun u => ?_
    have h4 := mean_real hF hr0 (by linarith) (ψ (c.symm u))
    have h5 : ψ x = (F (c x)).re := by
      rw [← hFψ _ (mem_ball_self hR), c.left_inv hcx]
    rw [← h5] at h4
    refine h4.trans (le_of_eq (setLIntegral_congr_fun measurableSet_ball fun w hw => ?_))
    show _ = ‖ψ (c.symm w) - _‖ₑ
    rw [hFψ w (ball_subset_ball (by linarith) hw)]
  refine (hMf _).trans ?_
  have h4 : ∫⁻ u in ball (c x) (R / 3), ‖ψ x - ψ (c.symm u)‖ₑ ≤
      (ENNReal.ofReal (kc (R / 3)))⁻¹ * ε' := by
    calc _ = (ENNReal.ofReal (kc (R / 3)))⁻¹ * (ENNReal.ofReal (kc (R / 3)) *
          ∫⁻ u in ball (c x) (R / 3), ‖ψ x - ψ (c.symm u)‖ₑ) := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel hk0 ENNReal.ofReal_ne_top, one_mul]
      _ ≤ _ := mul_le_mul_right h3 _
  refine (mul_le_mul_right h4 M).trans ?_
  rw [← mul_assoc]; exact hle

/-- **the difference of the values at two points where the function is harmonic** tends to `0` with
the energy -/
theorem zero_osc (hν : IsEnergy (om a) ν) (x y : Cx a) {R R' : ℝ} (hR : 0 < R) (hR' : 0 < R')
    (hRt : ball (chartAt ℂ x x) R ⊆ (chartAt ℂ x).target)
    (hRt' : ball (chartAt ℂ y y) R' ⊆ (chartAt ℂ y).target) {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ δ : ℝ≥0∞, δ ≠ 0 ∧ ∀ ψ : Cx a → ℝ, C1 ψ →
      (∃ F : ℂ → ℂ, DifferentiableOn ℂ F (ball (chartAt ℂ x x) R) ∧
        ∀ w ∈ ball (chartAt ℂ x x) R, ψ ((chartAt ℂ x).symm w) = (F w).re) →
      (∃ F : ℂ → ℂ, DifferentiableOn ℂ F (ball (chartAt ℂ y y) R') ∧
        ∀ w ∈ ball (chartAt ℂ y y) R', ψ ((chartAt ℂ y).symm w) = (F w).re) →
      En ν ψ ≤ δ → ‖ψ y - ψ x‖ₑ ≤ ε := by
  have := finite_energy hν
  have hf : ∀ s : Set (Cx a), ν s ≠ ⊤ := fun s => measure_ne_top ν s
  obtain ⟨U, V, hU, hV, hxU, hyV, hUV⟩ := chain hν x y
  obtain ⟨U', hU', hxU', k1⟩ := osc_point hν x hR hRt
  obtain ⟨V', hV', hyV', k2⟩ := osc_point hν y hR' hRt'
  set O := U ∩ U' with hO
  set Q := V ∩ V' with hQ
  have hO0 : ν O ≠ 0 := area_pos' hν (hU.inter hU') ⟨hxU, hxU'⟩
  have hQ0 : ν Q ≠ 0 := area_pos' hν (hV.inter hV') ⟨hyV, hyV'⟩
  have hOQ : ν O * ν Q ≠ 0 := mul_ne_zero hO0 hQ0
  have hOQ' : ν O * ν Q ≠ ⊤ := ENNReal.mul_ne_top (hf _) (hf _)
  obtain ⟨ε', hε', hle⟩ := exists_div (M := (ν O * ν Q)⁻¹ * (ν Q + 1 + ν O))
    (ENNReal.mul_ne_top (ENNReal.inv_ne_top.2 hOQ) (ENNReal.add_ne_top.2
      ⟨ENNReal.add_ne_top.2 ⟨hf _, ENNReal.one_ne_top⟩, hf _⟩)) hε
  obtain ⟨δ₁, hδ₁, e1⟩ := k1 ε' hε'
  obtain ⟨δ₂, hδ₂, e2⟩ := k2 ε' hε'
  obtain ⟨δ₃, hδ₃, e3⟩ := (hUV.mono (inter_subset_left (t := U')) (inter_subset_left (t := V')))
    ε' hε'
  refine ⟨min δ₁ (min δ₂ δ₃), by simp [hδ₁, hδ₂, hδ₃], fun ψ hψ hF hF' he => ?_⟩
  have b1 := (lintegral_mono_set (inter_subset_right (s := U))).trans
    (e1 ψ hψ hF (he.trans (min_le_left _ _)))
  have b2 := (lintegral_mono_set (inter_subset_right (s := V))).trans
    (e2 ψ hψ hF' (he.trans ((min_le_right _ _).trans (min_le_left _ _))))
  have b3 := e3 ψ hψ (he.trans ((min_le_right _ _).trans (min_le_right _ _)))
  have m1 : Measurable fun u => ‖ψ x - ψ u‖ₑ := (measurable_const.sub hψ.1.measurable).eNorm
  have m2 : ∀ u, Measurable fun v => ‖ψ v - ψ u‖ₑ := fun u =>
    (hψ.1.measurable.sub_const _).eNorm
  have key : ν O * ν Q * ‖ψ y - ψ x‖ₑ ≤ ν Q * ε' + ε' + ν O * ε' := by
    calc ν O * ν Q * ‖ψ y - ψ x‖ₑ = ∫⁻ _u in O, ∫⁻ _v in Q, ‖ψ y - ψ x‖ₑ ∂ν ∂ν := by
          rw [setLIntegral_const, setLIntegral_const]; ring
      _ ≤ ∫⁻ u in O, ∫⁻ v in Q, (‖ψ x - ψ u‖ₑ + (‖ψ v - ψ u‖ₑ + ‖ψ y - ψ v‖ₑ)) ∂ν ∂ν := by
          refine lintegral_mono fun u => lintegral_mono fun v => ?_
          have h1 : ψ y - ψ x = -(ψ x - ψ u) + ((ψ v - ψ u) + (ψ y - ψ v)) := by ring
          rw [h1]
          refine (eNorm_add_le _ _).trans ?_
          rw [eNorm_neg]
          exact add_le_add le_rfl (eNorm_add_le _ _)
      _ = ∫⁻ u in O, (ν Q * ‖ψ x - ψ u‖ₑ + (∫⁻ v in Q, ‖ψ v - ψ u‖ₑ ∂ν +
            ∫⁻ v in Q, ‖ψ y - ψ v‖ₑ ∂ν)) ∂ν := by
          refine lintegral_congr fun u => ?_
          rw [lintegral_add_left measurable_const, setLIntegral_const,
            lintegral_add_left (m2 u), mul_comm]
      _ = ν Q * ∫⁻ u in O, ‖ψ x - ψ u‖ₑ ∂ν + (∫⁻ u in O, ∫⁻ v in Q, ‖ψ v - ψ u‖ₑ ∂ν ∂ν +
            ν O * ∫⁻ v in Q, ‖ψ y - ψ v‖ₑ ∂ν) := by
          rw [lintegral_add_left (m1.const_mul _), lintegral_const_mul' _ _ (hf Q),
            lintegral_add_right _ measurable_const, setLIntegral_const]
          ring
      _ ≤ ν Q * ε' + (ε' + ν O * ε') := add_le_add (mul_le_mul_right b1 _)
          (add_le_add b3 (mul_le_mul_right b2 _))
      _ = _ := by ring
  calc ‖ψ y - ψ x‖ₑ = (ν O * ν Q)⁻¹ * (ν O * ν Q * ‖ψ y - ψ x‖ₑ) := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel hOQ hOQ', one_mul]
    _ ≤ (ν O * ν Q)⁻¹ * (ν Q * ε' + ε' + ν O * ε') := mul_le_mul_right key _
    _ = (ν O * ν Q)⁻¹ * (ν Q + 1 + ν O) * ε' := by ring
    _ ≤ ε := hle

end Surface

end Sat19Com
end RationalBilliards
