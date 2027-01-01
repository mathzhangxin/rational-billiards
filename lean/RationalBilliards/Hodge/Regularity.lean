/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Hodge.WeylLemma
import RationalBilliards.Hodge.RiemannBilinear

/-!
# Regularity: a weakly closed and coclosed square integrable form is holomorphic

Used for the Hodge theorem (paper v14, tex 1645–1646).  `a` is a translation structure, `ω` its
form,
`ν` its area measure.  `weak_holo`: if `h` is square integrable and `∫ h conj (gr G) dν = 0` for all
real `C¹` functions `G` that are locally constant near the zeros, then `h ω` is, almost everywhere,
a holomorphic one-form.  Off the zeros by Weyl's lemma (`weyl`) in charts; at the zeros the
singularity is removable, because the form is square integrable (`small_o`).
-/

open Set Filter Topology Metric MeasureTheory Dynamics
open scoped ENNReal Manifold ComplexConjugate Real

namespace RationalBilliards
namespace Sat19Com

open Sec13 Sat11Top Sat12Com Cx Sat13 TauCeti.RiemannSurface

set_option linter.unusedSectionVars false

/-- **a square integrable isolated singularity is removable** -/
theorem small_o {f : ℂ → ℂ} {c : ℂ} {r : ℝ} (hr : 0 < r) (hf : DifferentiableOn ℂ f
    (ball c r \ {c}))
    (hi : ∫⁻ w in ball c r, ‖f w‖ₑ ^ 2 ≠ ⊤) :
    (fun z => f z - f c) =o[𝓝[≠] c] fun z => (z - c)⁻¹ := by
  -- the energy of small disks
  have hE : Tendsto (fun w => ∫⁻ u in ball c (2 * ‖w - c‖), (ball c r).indicator
      (fun w => ‖f w‖ₑ ^ 2) u) (𝓝 c) (𝓝 0) := by
    refine tendsto_setLIntegral_zero (by rwa [lintegral_indicator measurableSet_ball]) ?_
    have h1 : Tendsto (fun w : ℂ => ENNReal.ofReal (2 * ‖w - c‖) ^ 2 * (NNReal.pi : ℝ≥0∞))
        (𝓝 c) (𝓝 (ENNReal.ofReal (2 * ‖c - c‖) ^ 2 * (NNReal.pi : ℝ≥0∞))) := by
      refine ENNReal.Tendsto.mul_const ?_ (Or.inr ENNReal.coe_ne_top)
      have : Continuous fun w : ℂ => 2 * ‖w - c‖ := by fun_prop
      exact ENNReal.Tendsto.pow (ENNReal.tendsto_ofReal (this.tendsto c))
    simp only [sub_self, norm_zero, mul_zero, ENNReal.ofReal_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, zero_mul] at h1
    refine h1.congr fun w => ?_
    simp [Complex.volume_ball]
  refine Asymptotics.isLittleO_iff.2 fun C hC => ?_
  have h2 := hE.eventually (gt_mem_nhds (show (0 : ℝ≥0∞) < ENNReal.ofReal (π * (C / 2) ^ 2) from
    ENNReal.ofReal_pos.2 (by positivity)))
  have h3 : ∀ᶠ w in 𝓝 c, ‖f c‖ * ‖w - c‖ < C / 2 := by
    have : Continuous fun w : ℂ => ‖f c‖ * ‖w - c‖ := by fun_prop
    refine this.tendsto c (Iio_mem_nhds ?_)
    rw [sub_self, norm_zero, mul_zero]; exact half_pos hC
  filter_upwards [h2.filter_mono nhdsWithin_le_nhds, h3.filter_mono nhdsWithin_le_nhds,
    nhdsWithin_le_nhds (ball_mem_nhds c (half_pos hr)), self_mem_nhdsWithin] with w a1 a2 a3 a4
  have hs : 0 < ‖w - c‖ := norm_pos_iff.2 (sub_ne_zero.2 a4)
  have hs2 : ‖w - c‖ < r / 2 := mem_ball_iff_norm.1 a3
  have hsub : ball w ‖w - c‖ ⊆ ball c r \ {c} := fun u hu => by
    have h4 : ‖u - w‖ < ‖w - c‖ := mem_ball_iff_norm.1 hu
    refine ⟨mem_ball_iff_norm.2 ?_, fun h => ?_⟩
    · have := norm_sub_le_norm_sub_add_norm_sub u w c
      linarith
    · rw [mem_singleton_iff] at h
      rw [h, norm_sub_rev] at h4
      exact lt_irrefl _ h4
  have hsub2 : ball w ‖w - c‖ ⊆ ball c (2 * ‖w - c‖) := fun u hu => by
    have h4 : ‖u - w‖ < ‖w - c‖ := mem_ball_iff_norm.1 hu
    refine mem_ball_iff_norm.2 ?_
    have := norm_sub_le_norm_sub_add_norm_sub u w c
    linarith
  have h5 := mean_value_L2 (hf.mono hsub) hs
  have h6 : ∫⁻ u in ball w ‖w - c‖, ‖f u‖ₑ ^ 2 ≤ ∫⁻ u in ball c (2 * ‖w - c‖),
      (ball c r).indicator (fun w => ‖f w‖ₑ ^ 2) u := by
    refine le_trans (le_of_eq ?_) (lintegral_mono_set hsub2)
    refine setLIntegral_congr_fun measurableSet_ball fun u hu => ?_
    rw [indicator_of_mem (hsub hu).1]
  have h7 := (h5.trans h6).trans a1.le
  rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at h7
  have h8 : (‖w - c‖ * ‖f w‖) ^ 2 ≤ (C / 2) ^ 2 := by
    have : π * (‖w - c‖ * ‖f w‖) ^ 2 ≤ π * (C / 2) ^ 2 := by
      calc π * (‖w - c‖ * ‖f w‖) ^ 2 = π * ‖w - c‖ ^ 2 * ‖f w‖ ^ 2 := by ring
        _ ≤ _ := h7
    exact le_of_mul_le_mul_left this Real.pi_pos
  have h9 : ‖w - c‖ * ‖f w‖ ≤ C / 2 := le_of_sq_le_sq h8 (by positivity)
  rw [norm_inv, ← div_eq_mul_inv, le_div_iff₀ hs]
  calc ‖f w - f c‖ * ‖w - c‖ ≤ (‖f w‖ + ‖f c‖) * ‖w - c‖ :=
        mul_le_mul_of_nonneg_right (norm_sub_le _ _) hs.le
    _ ≤ C := by linarith [mul_comm ‖w - c‖ ‖f w‖]

section Surface

variable {S₀ : Type} [TopologicalSpace S₀] [T2Space S₀] [CompactSpace S₀] [ConnectedSpace S₀]
  [bc : ChartedSpace ℂ S₀] [IsManifold 𝓘(ℝ, ℂ) ((⊤ : ℕ∞) : WithTop ℕ∞) S₀] {m : ℕ}
  {p₀ : Fin m → S₀} {κ : Fin m → ℕ} {a : TranslationStructure S₀ p₀ κ} {ν : Measure (Cx a)}

/-- properties that hold almost everywhere in a chart -/
lemma ae_chart (hν : IsEnergy (om a) ν) {c : OpenPartialHomeomorph (Cx a) ℂ}
    (hc : c ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 (Cx a)) {Q : ℂ → Prop} (h : ∀ᵐ w, Q w) :
    ∀ᵐ x ∂ν, x ∈ c.source → Q (c x) := by
  set N := toMeasurable volume {w | ¬ Q w} with hN
  have hN0 : volume N = 0 := by rw [hN, measure_toMeasurable]; exact h
  have hm : MeasurableSet (c.source ∩ c ⁻¹' N) := by
    have h1 : c.source ∩ c ⁻¹' N = c.source ∩ (fun x => c x) ⁻¹' N := rfl
    have h2 : Measurable (c.source.domRestrict c) := (c.continuousOn.domRestrict).measurable
    have h3 := (MeasurableEmbedding.subtypeVal c.open_source.measurableSet).measurableSet_image.2
      (h2 (measurableSet_toMeasurable volume {w | ¬ Q w}))
    convert h3 using 1
    ext x
    simp only [mem_inter_iff, mem_preimage, mem_image, Subtype.exists, exists_and_right,
      exists_eq_right]
    exact ⟨fun ⟨h, h'⟩ => ⟨h, h'⟩, fun ⟨h, h'⟩ => ⟨h, h'⟩⟩
  have h1 := hν c hc _ inter_subset_left hm
  have h2 : ν (c.source ∩ c ⁻¹' N) = 0 := by
    rw [h1]
    refine setLIntegral_measure_zero _ _ (measure_mono_null ?_ hN0)
    rintro _ ⟨x, hx, rfl⟩; exact hx.2
  refine measure_mono_null (fun x hx => ?_) h2
  have hx : ¬ (x ∈ c.source → Q (c x)) := hx
  push Not at hx
  exact ⟨hx.1, subset_toMeasurable _ _ hx.2⟩

/-- open sets have positive area -/
lemma area_pos (hν : IsEnergy (om a) ν) {O : Set (Cx a)} (hO : IsOpen O) {x : Cx a} (hx : x ∈ O)
    (hxp : x ∉ (range p₀ : Set S₀)) : ν O ≠ 0 := fun h0 => by
  let P : Set (Cx a) := range p₀
  have hPc : IsClosed P := (finite_range p₀).isClosed
  set c := chartAt ℂ x
  have hcm : c ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 (Cx a) := IsManifold.chart_mem_maximalAtlas _
  have hcx : x ∈ c.source := mem_chart_source ℂ _
  let U : Set (Cx a) := (O ∩ c.source) ∩ Pᶜ
  have hU : IsOpen U := (hO.inter c.open_source).inter hPc.isOpen_compl
  have hUs : U ⊆ c.source := fun y hy => hy.1.2
  have h3 : ν U = 0 := measure_mono_null (fun y hy => hy.1.1) h0
  rw [hν c hcm U hUs hU.measurableSet] at h3
  have hcO : IsOpen (c '' U) := c.isOpen_image_of_subset_source hU hUs
  have hcOt : c '' U ⊆ c.target := by rintro _ ⟨y, hy, rfl⟩; exact c.map_source (hUs hy)
  have h4 : AEMeasurable (fun w => ‖(om a).coeff c w‖ₑ ^ 2) (volume.restrict (c '' U)) :=
    (Sat17.aemeasurable_density (Sat17.om_holo a) hcm).mono_measure
      (Measure.restrict_mono hcOt le_rfl)
  rw [lintegral_eq_zero_iff' h4] at h3
  have h5 : (volume.restrict (c '' U)) ≠ 0 := by
    rw [Ne, Measure.restrict_eq_zero]
    exact (hcO.measure_pos volume ⟨_, _, ⟨⟨hx, hcx⟩, hxp⟩, rfl⟩).ne'
  have : NeZero (volume.restrict (c '' U)) := ⟨h5⟩
  obtain ⟨w, hw, hwO⟩ := (h3.and (ae_restrict_mem hcO.measurableSet)).exists
  obtain ⟨y, hy, rfl⟩ := hwO
  have h6 : (om a).coeff c (c y) = 0 := by simpa using hw
  exact Sat17.coeff_ne_zero hcm (hUs hy) (Sat17.om_ne_zero a y hy.2) h6

/-- two functions that are equal almost everywhere near a point and continuous there are equal -/
lemma eq_of_ae (hν : IsEnergy (om a) ν) {A B : Cx a → ℂ} {x : Cx a}
    (hxp : x ∉ (range p₀ : Set S₀)) (hA : ContinuousAt A x) (hB : ContinuousAt B x) {N : Set (Cx a)}
    (hN : N ∈ 𝓝 x) (h : ∀ᵐ y ∂ν, y ∈ N → A y = B y) : A x = B x := by
  by_contra hne
  have h1 : ∀ᶠ y in 𝓝 x, A y - B y ≠ 0 := (hA.sub hB).eventually_ne (sub_ne_zero.2 hne)
  obtain ⟨O, hO, hOo, hxO⟩ := _root_.mem_nhds_iff.1 (inter_mem h1 hN)
  refine area_pos hν hOo hxO hxp (measure_mono_null (fun y hy => ?_) h)
  show ¬ (y ∈ N → A y = B y)
  exact fun h2 => (hO hy).1 (sub_eq_zero.2 (h2 (hO hy).2))

/-- **the form is holomorphic near a regular point** -/
theorem weak_local (hν : IsEnergy (om a) ν) {h : Cx a → ℂ} (hh : MemLp h 2 ν)
    (ho : ∀ G : S₀ → ℂ, ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 G → (∀ x, (G x).im = 0) → dm G ∈ VF p₀ →
      ∫ x : Cx a, h x * conj (Sat17.gr (om a) (fun y : Cx a => (G y).re) x) ∂ν = 0)
    (x : Cx a) (hx : x ∉ (range p₀ : Set S₀)) : ∃ r > 0, ball (chartAt ℂ x x) r ⊆
      (chartAt ℂ x).target ∧ (∀ w ∈ ball (chartAt ℂ x x) r, (chartAt ℂ x).symm w ∉
        (range p₀ : Set S₀)) ∧ ∃ g : ℂ → ℂ, DifferentiableOn ℂ g (ball (chartAt ℂ x x) r) ∧
      ∀ᵐ w, w ∈ ball (chartAt ℂ x x) r → h ((chartAt ℂ x).symm w) * (om a).coeff (chartAt ℂ x) w =
        g w := by
  classical
  let P : Set (Cx a) := range p₀
  have hPc : IsClosed P := (finite_range p₀).isClosed
  set c := chartAt ℂ x with hcd
  have hca : c ∈ atlas ℂ (Cx a) := chart_mem_atlas ℂ _
  have hcm : c ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 (Cx a) := IsManifold.chart_mem_maximalAtlas _
  have hcx : x ∈ c.source := mem_chart_source ℂ _
  have hct := c.map_source hcx
  -- a closed disk without zeros
  have hO : IsOpen (c.target ∩ c.symm ⁻¹' Pᶜ) := c.symm.isOpen_inter_preimage hPc.isOpen_compl
  obtain ⟨r, hr, hrb⟩ := Metric.nhds_basis_closedBall.mem_iff.1
    (hO.mem_nhds ⟨hct, by rw [mem_preimage, c.left_inv hcx]; exact hx⟩)
  have hrt : closedBall (c x) r ⊆ c.target := fun w hw => (hrb hw).1
  have hrP : ∀ w ∈ closedBall (c x) r, c.symm w ∉ P := fun w hw => (hrb hw).2
  have hcf : ContinuousOn ((om a).coeff c) c.target :=
    (Sat17.continuousOn_coeff (Sat17.om_holo a) hcm).continuousOn
  have hc0 : ∀ w ∈ closedBall (c x) r, (om a).coeff c w ≠ 0 := fun w hw => by
    have h1 := Sat17.coeff_ne_zero hcm (c.map_target (hrt hw))
      (Sat17.om_ne_zero a _ (hrP w hw))
    rwa [c.right_inv (hrt hw)] at h1
  let g₀ : ℂ → ℂ := (ball (c x) r).indicator fun w => h (c.symm w) * (om a).coeff c w
  -- integrability
  have hg₀ : Integrable g₀ := by
    let q : Cx a → ℂ := fun y => if y ∈ c.source ∩ c ⁻¹' ball (c x) r then
      (conj ((om a).coeff c (c y)))⁻¹ else 0
    obtain ⟨K, hK⟩ := (isCompact_closedBall (c x) r).exists_bound_of_continuousOn
      (f := fun w => (conj ((om a).coeff c w))⁻¹)
      ((Complex.continuous_conj.comp_continuousOn (hcf.mono hrt)).inv₀ fun w hw => by
        exact (map_ne_zero (starRingEnd ℂ)).2 (hc0 w hw))
    have hqm : AEStronglyMeasurable (fun y : Cx a => q y) ν := by
      have hB : IsOpen (c.source ∩ c ⁻¹' ball (c x) r) := c.isOpen_inter_preimage isOpen_ball
      have h1 : ContinuousOn (fun y : Cx a => (conj ((om a).coeff c (c y)))⁻¹)
          (c.source ∩ c ⁻¹' ball (c x) r) :=
        (Complex.continuous_conj.comp_continuousOn (hcf.comp (c.continuousOn.mono
          inter_subset_left) fun y hy => c.map_source hy.1)).inv₀ fun y hy => by
            exact (map_ne_zero (starRingEnd ℂ)).2 (hc0 _ (ball_subset_closedBall hy.2))
      have h2 := (aestronglyMeasurable_indicator_iff hB.measurableSet).2
        (h1.aestronglyMeasurable (μ := ν) hB.measurableSet)
      refine h2.congr (Eventually.of_forall fun y => ?_)
      by_cases hy : y ∈ c.source ∩ c ⁻¹' ball (c x) r
      · show indicator _ _ y = q y
        rw [indicator_of_mem hy]; simp only [q]; rw [ite_eq_left hy]
      · show indicator _ _ y = q y
        rw [indicator_of_notMem hy]; simp only [q]; rw [ite_eq_right hy]
    have hfin := finite_energy hν
    have h1 : Integrable (fun y : Cx a => h y * q y) ν := by
      refine (hh.integrable (by norm_num)).mul_bdd (c := max K 0) hqm
        (Eventually.of_forall fun y => ?_)
      simp only [q]
      split_ifs with hy
      · exact (hK _ (ball_subset_closedBall hy.2)).trans (le_max_left _ _)
      · rw [norm_zero]; exact le_max_right _ _
    have h2 := (Sat17.integrable_chart (Sat17.om_holo a) hν hcm (f := fun y : Cx a => h y * q y)
      fun y hy => by
        have : q y = 0 := ite_eq_right fun h => hy h.1
        show h y * q y = 0
        rw [this, mul_zero]).1 h1
    have h3 : IntegrableOn g₀ c.target := by
      refine h2.congr_fun (fun w hw => ?_) c.open_target.measurableSet
      by_cases hwb : w ∈ ball (c x) r
      · have h4 : q (c.symm w) = (conj ((om a).coeff c w))⁻¹ := by
          simp only [q]
          rw [ite_eq_left (show c.symm w ∈ c.source ∩ c ⁻¹' ball (c x) r from
            ⟨c.map_target hw, by rw [mem_preimage, c.right_inv hw]; exact hwb⟩), c.right_inv hw]
        have h5 := hc0 w (ball_subset_closedBall hwb)
        have h6 : conj ((om a).coeff c w) ≠ 0 := (map_ne_zero (starRingEnd ℂ)).2 h5
        show ((‖(om a).coeff c w‖ ^ 2 : ℝ) : ℝ) • (h (c.symm w) * q (c.symm w)) = _
        rw [h4]
        simp only [g₀]
        rw [indicator_of_mem hwb, Complex.real_smul, Complex.ofReal_pow, ← Complex.mul_conj']
        field_simp
      · have h4 : q (c.symm w) = 0 := by
          simp only [q]
          refine ite_eq_right fun h => hwb ?_
          have := h.2
          rwa [mem_preimage, c.right_inv hw] at this
        show ((‖(om a).coeff c w‖ ^ 2 : ℝ) : ℝ) • (h (c.symm w) * q (c.symm w)) = _
        rw [h4, mul_zero, smul_zero]
        simp only [g₀]; rw [indicator_of_notMem hwb]
    refine (integrableOn_iff_integrable_of_support_subset fun w hw => ?_).1 h3
    by_contra h'
    refine hw ?_
    simp only [g₀]
    exact indicator_of_notMem (fun h => h' (hrt (ball_subset_closedBall h))) _
  -- the weak equation
  have hw : ∀ φ : ℂ → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ ball (c x) r →
      ∫ w, g₀ w * conj (Sat17.cg φ w) = 0 := fun φ hφ hφc hφs => by
    let G : S₀ → ℂ := fun y => if toC a y ∈ c.source then ((φ (Z a c y) : ℝ) : ℂ) else 0
    have hG1 : ∀ y : S₀, toC a y ∈ c.source → G y = ((φ (Z a c y) : ℝ) : ℂ) := fun y hy =>
      ite_eq_left hy
    have hG0 : ∀ y : S₀, toC a y ∉ c.source → G y = 0 := fun y hy => ite_eq_right hy
    set K : Set (Cx a) := c.symm '' tsupport φ with hK
    have hφt : tsupport φ ⊆ c.target := hφs.trans (ball_subset_closedBall.trans hrt)
    have hKc : IsClosed K := (hφc.isCompact.image_of_continuousOn
      (c.continuousOn_symm.mono hφt)).isClosed
    have hKs : K ⊆ c.source := by rintro _ ⟨w, hw, rfl⟩; exact c.map_target (hφt hw)
    have hout : ∀ y ∉ K, G =ᶠ[𝓝 (y : S₀)] fun _ => 0 := fun y hy => by
      have h1 : ∀ᶠ z : Cx a in 𝓝 y, z ∉ K := hKc.isOpen_compl.mem_nhds hy
      refine Filter.Eventually.mono h1 fun z hz => ?_
      by_cases hzs : z ∈ c.source
      · show G z = 0
        rw [hG1 z hzs]
        have : φ (Z a c z) = 0 := image_eq_zero_of_notMem_tsupport fun h =>
          hz ⟨_, h, c.left_inv hzs⟩
        rw [this, Complex.ofReal_zero]
      · exact hG0 z hzs
    have hin : ∀ y ∈ c.source, G =ᶠ[𝓝 (y : S₀)] fun y => ((φ (Z a c y) : ℝ) : ℂ) := fun y hy => by
      have h1 : ∀ᶠ z : Cx a in 𝓝 y, z ∈ c.source := c.open_source.mem_nhds hy
      exact Filter.Eventually.mono h1 fun z hz => hG1 z hz
    have hG : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 G := fun y => by
      by_cases hy : toC a y ∈ c.source
      · refine ContMDiffAt.congr_of_eventuallyEq ?_ (hin y hy)
        have h1 : ContDiff ℝ 1 fun w : ℂ => ((φ w : ℝ) : ℂ) := Complex.ofRealCLM.contDiff.comp hφ
        exact ContMDiffAt.comp (I' := 𝓘(ℝ, ℂ)) (g := fun w : ℂ => ((φ w : ℝ) : ℂ)) (f := Z a c) y
          h1.contMDiff.contMDiffAt (contMDiffAt_Z hca hy)
      · exact contMDiffAt_const.congr_of_eventuallyEq (hout y fun h => hy (hKs h))
    have hGr : ∀ y, (G y).im = 0 := fun y => by
      simp only [G]; split_ifs <;> simp
    have hGV : dm G ∈ VF p₀ := ⟨isCl_dm hG, fun i => by
      have h1 : (p₀ i : Cx a) ∉ K := by
        rintro ⟨w, hw, hwi⟩
        exact hrP w (ball_subset_closedBall (hφs hw)) (by rw [hwi]; exact mem_range_self i)
      filter_upwards [(hout _ h1).eventually_nhds] with y hy
      exact ((HD.const 0 y).congr hy).dm_eq⟩
    have h1 := ho G hG hGr hGV
    -- the function in the chart
    have hGw : ∀ w ∈ c.target, (fun w => (G (c.symm w)).re) =ᶠ[𝓝 w] φ := fun w hw => by
      filter_upwards [c.open_target.mem_nhds hw] with u hu
      exact (congrArg Complex.re (hG1 (c.symm u) (c.map_target hu))).trans
        ((Complex.ofReal_re _).trans (congrArg φ (c.right_inv hu)))
    have hgr0 : ∀ y ∉ c.source, h y * conj (Sat17.gr (om a) (fun y : Cx a => (G y).re) y) = 0 :=
      fun y hy => by
        have h2 : (fun y : Cx a => (G y).re) =ᶠ[𝓝 y] fun _ => 0 :=
          (hout y fun h => hy (hKs h)).mono fun z hz => by
            show (G z).re = 0
            rw [show G z = 0 from hz, Complex.zero_re]
        rw [Sat17.gr_eq_zero h2, map_zero, mul_zero]
    rw [Sat17.integral_chart (Sat17.om_holo a) hν hcm hgr0] at h1
    rw [← h1, ← integral_indicator c.open_target.measurableSet]
    refine integral_congr_ae (Eventually.of_forall fun w => ?_)
    beta_reduce
    by_cases hwt : w ∈ c.target
    · rw [indicator_of_mem hwt]
      by_cases hwb : w ∈ ball (c x) r
      · have h2 := Sat17.gr_spec (η := om a) (f := fun y : Cx a => (G y).re) hcm (c.map_target hwt)
          (Sat17.om_ne_zero a _ (hrP w (ball_subset_closedBall hwb))) (by
            rw [c.right_inv hwt]
            exact ((hφ.differentiable one_ne_zero) w).congr_of_eventuallyEq (hGw w hwt))
        rw [c.right_inv hwt, Sat17.cg_congr (hGw w hwt)] at h2
        simp only [g₀]
        rw [indicator_of_mem hwb, h2, map_mul, Complex.real_smul, Complex.ofReal_pow,
          ← Complex.mul_conj']
        ring
      · have h2 : φ =ᶠ[𝓝 w] fun _ => 0 :=
          notMem_tsupport_iff_eventuallyEq.1 fun h => hwb (hφs h)
        have h3 : (fun y : Cx a => (G y).re) =ᶠ[𝓝 (c.symm w)] fun _ => 0 := by
          refine (hout (c.symm w) ?_).mono fun z hz => ?_
          · rintro ⟨u, hu, hu'⟩
            have : u = w := c.symm.injOn (hφt hu) hwt hu'
            exact hwb (this ▸ hφs hu)
          · show (G z).re = 0
            rw [show G z = 0 from hz, Complex.zero_re]
        simp only [g₀]
        rw [indicator_of_notMem hwb, Sat17.gr_eq_zero h3, zero_mul, map_zero, mul_zero, smul_zero]
    · rw [indicator_of_notMem hwt]
      simp only [g₀]
      rw [indicator_of_notMem fun h => hwt (hrt (ball_subset_closedBall h)), zero_mul]
  obtain ⟨g, hg, hgw⟩ := weyl hg₀ hr hw
  have hsub : ball (c x) (r / 2) ⊆ ball (c x) r := ball_subset_ball (by linarith)
  refine ⟨r / 2, half_pos hr, hsub.trans (ball_subset_closedBall.trans hrt),
    fun w hw => hrP w (ball_subset_closedBall (hsub hw)), g, hg, ?_⟩
  filter_upwards [hgw] with w hw hwb
  rw [← hw hwb]
  simp only [g₀]
  rw [indicator_of_mem (hsub hwb)]

/-- **a weakly closed and coclosed square integrable form is holomorphic** -/
theorem weak_holo (hν : IsEnergy (om a) ν) {h : Cx a → ℂ} (hh : MemLp h 2 ν)
    (ho : ∀ G : S₀ → ℂ, ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 G → (∀ x, (G x).im = 0) → dm G ∈ VF p₀ →
      ∫ x : Cx a, h x * conj (Sat17.gr (om a) (fun y : Cx a => (G y).re) x) ∂ν = 0) :
    ∃ ϑ : OneForm (Cx a), (∀ x, ϑ.HolomorphicAt x) ∧ ∀ᵐ x ∂ν, Sat17.rat ϑ (om a) x = h x := by
  classical
  let P : Set (Cx a) := range p₀
  have hPf : P.Finite := finite_range p₀
  have hPc : IsClosed P := hPf.isClosed
  let z : ∀ x : Cx a, OpenPartialHomeomorph (Cx a) ℂ := fun x => chartAt ℂ x
  have hzm : ∀ x, z x ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 (Cx a) := fun x =>
    IsManifold.chart_mem_maximalAtlas _
  have hzx : ∀ x, x ∈ (z x).source := fun x => mem_chart_source ℂ _
  have hcz : ∀ x, ∀ w ∈ (z x).target, (z x).symm w ∉ P → (om a).coeff (z x) w ≠ 0 :=
    fun x w hw hwP => by
      have h1 := Sat17.coeff_ne_zero (hzm x) ((z x).map_target hw) (Sat17.om_ne_zero a _ hwP)
      rwa [(z x).right_inv hw] at h1
  have hca : ∀ x, DifferentiableOn ℂ ((om a).coeff (z x)) (z x).target := fun x =>
    Sat17.continuousOn_coeff (Sat17.om_holo a) (hzm x)
  choose r hr hrt hrP g hg hgw using fun x : {x : Cx a // x ∉ P} =>
    weak_local hν hh ho x.1 x.2
  let H : Cx a → ℂ := fun x => if hx : x ∉ P then
    g ⟨x, hx⟩ (z x x) / (om a).coeff (z x) (z x x) else 0
  -- the local quotient
  let Q : ∀ _x : {x : Cx a // x ∉ P}, Cx a → ℂ := fun x y =>
    g x (z x.1 y) / (om a).coeff (z x.1) (z x.1 y)
  have hQae : ∀ x : {x : Cx a // x ∉ P}, ∀ᵐ y ∂ν,
      y ∈ (z x.1).source ∩ z x.1 ⁻¹' ball (z x.1 x.1) (r x) → Q x y = h y := fun x => by
    filter_upwards [ae_chart hν (hzm x.1) (hgw x)] with y hy hyN
    have h1 := hy hyN.1 hyN.2
    have h2 := hcz x.1 _ (hrt x hyN.2) (hrP x _ hyN.2)
    show g x (z x.1 y) / (om a).coeff (z x.1) (z x.1 y) = h y
    have h3 : h y * (om a).coeff (z x.1) (z x.1 y) = g x (z x.1 y) := by
      rw [← h1]
      show _ = h ((z x.1).symm (z x.1 y)) * _
      rw [(z x.1).left_inv hyN.1]
    rw [← h3, mul_div_cancel_right₀ _ h2]
  have hNo : ∀ x : {x : Cx a // x ∉ P},
      IsOpen ((z x.1).source ∩ z x.1 ⁻¹' ball (z x.1 x.1) (r x)) := fun x =>
    (z x.1).isOpen_inter_preimage isOpen_ball
  have hNx : ∀ x : {x : Cx a // x ∉ P},
      x.1 ∈ (z x.1).source ∩ z x.1 ⁻¹' ball (z x.1 x.1) (r x) := fun x =>
    ⟨hzx _, mem_ball_self (x := z x.1 x.1) (hr x)⟩
  have hQc : ∀ x : {x : Cx a // x ∉ P}, ∀ y ∈ (z x.1).source ∩ z x.1 ⁻¹' ball (z x.1 x.1) (r x),
      ContinuousAt (Q x) y := fun x y hy => by
    have h1 : ContinuousAt (g x) (z x.1 y) :=
      ((hg x).differentiableAt (isOpen_ball.mem_nhds hy.2)).continuousAt
    have h2 : ContinuousAt ((om a).coeff (z x.1)) (z x.1 y) :=
      ((hca x.1).differentiableAt ((z x.1).open_target.mem_nhds (hrt x hy.2))).continuousAt
    exact (ContinuousAt.comp (g := g x) h1 ((z x.1).continuousAt hy.1)).div
      (ContinuousAt.comp (g := (om a).coeff (z x.1)) h2 ((z x.1).continuousAt hy.1))
      (hcz x.1 _ (hrt x hy.2) (hrP x _ hy.2))
  have hNP : ∀ x : {x : Cx a // x ∉ P}, ∀ y ∈ (z x.1).source ∩ z x.1 ⁻¹' ball (z x.1 x.1) (r x),
      y ∉ P := fun x y hy => by
    have h1 := hrP x _ hy.2
    rwa [show (chartAt ℂ x.1).symm (z x.1 y) = y from (z x.1).left_inv hy.1] at h1
  have hHQ : ∀ x : {x : Cx a // x ∉ P}, ∀ y ∈ (z x.1).source ∩ z x.1 ⁻¹' ball (z x.1 x.1) (r x),
      H y = Q x y := fun x y hy => by
    have hyP := hNP x y hy
    have h1 : H y = Q ⟨y, hyP⟩ y := dite_eq_left hyP
    rw [h1]
    refine eq_of_ae hν hyP (hQc ⟨y, hyP⟩ y (hNx ⟨y, hyP⟩)) (hQc x y hy)
      (((hNo x).inter (hNo ⟨y, hyP⟩)).mem_nhds ⟨hy, hNx ⟨y, hyP⟩⟩) ?_
    filter_upwards [hQae x, hQae ⟨y, hyP⟩] with u h2 h3 hu
    rw [h2 hu.1, h3 hu.2]
  -- the function is `h` almost everywhere
  have hsc : SecondCountableTopology (Cx a) := ChartedSpace.secondCountable_of_sigmaCompact ℂ (Cx a)
  have hHh : ∀ᵐ x ∂ν, H x = h x := by
    have h1 : ν {x | x ∉ P ∧ H x ≠ h x} = 0 := by
      refine measure_null_of_locally_null _ fun x hx => ?_
      have h2 : ν ({x | x ∉ P ∧ H x ≠ h x} ∩
          ((z x).source ∩ z x ⁻¹' ball (z x x) (r ⟨x, hx.1⟩))) = 0 := by
        refine measure_mono_null (fun y hy => ?_) (hQae ⟨x, hx.1⟩)
        show ¬ (_ → _)
        exact fun h3 => hy.1.2 ((hHQ ⟨x, hx.1⟩ y hy.2).trans (h3 hy.2))
      exact ⟨_, inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds
        ((hNo ⟨x, hx.1⟩).mem_nhds (hNx ⟨x, hx.1⟩))), h2⟩
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 h1, Sat17.ae_notMem hν hPf] with x h2 h3
    by_contra h4
    exact h2 ⟨h3, h4⟩
  -- the coefficient in a chart
  let f : ∀ _x : Cx a, ℂ → ℂ := fun x w => H ((z x).symm w) * (om a).coeff (z x) w
  have hfd : ∀ x, ∀ w ∈ (z x).target, (z x).symm w ∉ P → DifferentiableAt ℂ (f x) w :=
    fun x w hw hwP => by
      set y := (z x).symm w with hy
      have hyx : y ∈ (z x).source := (z x).map_target hw
      have hzy : z x y = w := (z x).right_inv hw
      have hτ : AnalyticAt ℂ (z y ∘ (z x).symm) w := by
        have := TauCeti.analyticAt_symm_trans (hzm x) (hzm y) hyx (hzx y)
        rwa [hzy] at this
      have hτw : (z y ∘ (z x).symm) w = z y y := rfl
      have h1 : DifferentiableAt ℂ (g ⟨y, hwP⟩) (z y y) :=
        (hg ⟨y, hwP⟩).differentiableAt (isOpen_ball.mem_nhds (mem_ball_self (hr ⟨y, hwP⟩)))
      have h2 : DifferentiableAt ℂ ((om a).coeff (z y)) (z y y) :=
        (hca y).differentiableAt ((z y).open_target.mem_nhds ((z y).map_source (hzx y)))
      have h3 := hcz y _ ((z y).map_source (hzx y)) (by rw [(z y).left_inv (hzx y)]; exact hwP)
      have h4 : DifferentiableAt ℂ (fun u => g ⟨y, hwP⟩ ((z y ∘ (z x).symm) u) /
          (om a).coeff (z y) ((z y ∘ (z x).symm) u) * (om a).coeff (z x) u) w :=
        ((DifferentiableAt.comp (g := g ⟨y, hwP⟩) w h1 hτ.differentiableAt).div
          (DifferentiableAt.comp (g := (om a).coeff (z y)) w h2 hτ.differentiableAt) h3).mul
          ((hca x).differentiableAt ((z x).open_target.mem_nhds hw))
      refine h4.congr_of_eventuallyEq ?_
      have h5 : ∀ᶠ u in 𝓝 w, (z x).symm u ∈ (z y).source ∩ z y ⁻¹' ball (z y y) (r ⟨y, hwP⟩) :=
        ((z x).continuousAt_symm hw).eventually ((hNo ⟨y, hwP⟩).mem_nhds (hNx ⟨y, hwP⟩))
      filter_upwards [h5] with u hu
      show H _ * _ = _
      rw [hHQ ⟨y, hwP⟩ _ hu]; rfl
  -- the form
  let ϑ : OneForm (Cx a) := fun x => if x ∉ P then H x • om a x else
    (limUnder (𝓝[≠] (z x x)) (f x)) • mvfderiv 𝓘(ℂ) (z x) x
  have hϑ1 : ∀ x ∉ P, ϑ x = H x • om a x := fun x hx => ite_eq_left hx
  have hϑ0 : ∀ x ∈ P, ϑ x = (limUnder (𝓝[≠] (z x x)) (f x)) • mvfderiv 𝓘(ℂ) (z x) x :=
    fun x hx => ite_eq_right (not_not.2 hx)
  have hcoef : ∀ x, ∀ w ∈ (z x).target, (z x).symm w ∉ P → ϑ.coeff (z x) w = f x w :=
    fun x w hw hwP => by
      have h1 := (ϑ.coeff_eq_iff (hzm x) ((z x).map_target hw) (c := f x w)).2 (by
        rw [hϑ1 _ hwP]
        have h2 := ((om a).coeff_eq_iff (hzm x) ((z x).map_target hw)).1 rfl
        rw [(z x).right_inv hw] at h2
        rw [← h2, smul_smul])
      rwa [(z x).right_inv hw] at h1
  refine ⟨ϑ, fun x => ?_, ?_⟩
  · refine (OneForm.holomorphicAt_iff_of_mem_maximalAtlas (hzm x) (hzx x)).2 ?_
    have hxt := (z x).map_source (hzx x)
    by_cases hx : x ∈ P
    · -- a zero
      have h1 : IsOpen ((z x).target ∩ (z x).symm ⁻¹' (P \ {x})ᶜ) :=
        (z x).symm.isOpen_inter_preimage (hPf.subset sdiff_subset).isClosed.isOpen_compl
      obtain ⟨R, hR, hRb⟩ := Metric.isOpen_iff.1 h1 (z x x)
        ⟨hxt, by rw [mem_preimage, (z x).left_inv (hzx x)]; exact fun h => h.2 rfl⟩
      have hRt : ball (z x x) R ⊆ (z x).target := fun w hw => (hRb hw).1
      have hRP : ∀ w ∈ ball (z x x) R \ {z x x}, (z x).symm w ∉ P := fun w hw hwP => by
        refine (hRb hw.1).2 ⟨hwP, fun h2 => hw.2 ?_⟩
        rw [mem_singleton_iff] at h2
        rw [mem_singleton_iff, ← (z x).right_inv (hRt hw.1), h2]
      have hfD : DifferentiableOn ℂ (f x) (ball (z x x) R \ {z x x}) := fun w hw =>
        (hfd x w (hRt hw.1) (hRP w hw)).differentiableWithinAt
      have hfE : ∫⁻ w in ball (z x x) R, ‖f x w‖ₑ ^ 2 ≠ ⊤ := by
        set N := (z x).source ∩ z x ⁻¹' ball (z x x) R with hN
        have hNo' : IsOpen N := (z x).isOpen_inter_preimage isOpen_ball
        have h2 := Sat17.lintegral_chart (Sat17.om_holo a) hν (hzm x) (s := N) inter_subset_left
          hNo'.measurableSet fun y => ‖H y‖ₑ ^ 2
        have h3 : z x '' N = ball (z x x) R := by
          ext w
          constructor
          · rintro ⟨y, hy, rfl⟩; exact hy.2
          · intro hw
            exact ⟨(z x).symm w, ⟨(z x).map_target (hRt hw), by
              rw [mem_preimage, (z x).right_inv (hRt hw)]; exact hw⟩, (z x).right_inv (hRt hw)⟩
        rw [h3] at h2
        have h4 : ∫⁻ w in ball (z x x) R, ‖f x w‖ₑ ^ 2 = ∫⁻ y in N, ‖H y‖ₑ ^ 2 ∂ν := by
          rw [h2]
          refine lintegral_congr fun w => ?_
          show ‖H ((z x).symm w) * (om a).coeff (z x) w‖ₑ ^ 2 = _
          rw [eNorm_mul, mul_pow, mul_comm]
        rw [h4]
        refine ne_top_of_le_ne_top ?_ (setLIntegral_le_lintegral N _)
        have h5 : ∫⁻ y, ‖H y‖ₑ ^ 2 ∂ν = ∫⁻ y, ‖h y‖ₑ ^ 2 ∂ν := by
          refine lintegral_congr_ae ?_
          filter_upwards [hHh] with y hy
          rw [hy]
        rw [h5]
        have h6 := ((memLp_two_iff_integrable_sq_norm hh.aestronglyMeasurable).1 hh).2
        rw [hasFiniteIntegral_iff_norm] at h6
        refine ne_top_of_le_ne_top h6.ne (le_of_eq (lintegral_congr fun y => ?_))
        rw [Real.norm_of_nonneg (sq_nonneg _), ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
      have h2 := Complex.differentiableOn_update_limUnder_of_isLittleO (ball_mem_nhds _ hR) hfD
        (small_o hR hfD hfE)
      refine (h2.analyticAt (ball_mem_nhds _ hR)).congr ?_
      filter_upwards [ball_mem_nhds _ hR] with w hw
      by_cases hwx : w = z x x
      · subst hwx
        rw [Function.update_self]
        exact ((ϑ.coeff_eq_iff (hzm x) (hzx x)).2 (hϑ0 x hx).symm).symm
      · rw [Function.update_of_ne hwx]
        exact (hcoef x w (hRt hw) (hRP w ⟨hw, hwx⟩)).symm
    · have h1 : IsOpen ((z x).target ∩ (z x).symm ⁻¹' Pᶜ) :=
        (z x).symm.isOpen_inter_preimage hPc.isOpen_compl
      have h2 : (z x).target ∩ (z x).symm ⁻¹' Pᶜ ∈ 𝓝 (z x x) :=
        h1.mem_nhds ⟨hxt, by rw [mem_preimage, (z x).left_inv (hzx x)]; exact hx⟩
      have h3 : DifferentiableOn ℂ (f x) ((z x).target ∩ (z x).symm ⁻¹' Pᶜ) := fun w hw =>
        (hfd x w hw.1 hw.2).differentiableWithinAt
      refine (h3.analyticAt h2).congr ?_
      filter_upwards [h2] with w hw using (hcoef x w hw.1 hw.2).symm
  · filter_upwards [hHh, Sat17.ae_notMem hν hPf] with x h1 h2
    rw [← h1]
    have h3 := hcoef x (z x x) ((z x).map_source (hzx x))
      (by rw [(z x).left_inv (hzx x)]; exact h2)
    have h4 := hcz x (z x x) ((z x).map_source (hzx x))
      (by rw [(z x).left_inv (hzx x)]; exact h2)
    show ϑ.coeff (z x) (z x x) / (om a).coeff (z x) (z x x) = H x
    rw [h3]
    show H ((z x).symm (z x x)) * _ / _ = _
    rw [(z x).left_inv (hzx x), mul_div_cancel_right₀ _ h4]

end Surface

end Sat19Com
end RationalBilliards
