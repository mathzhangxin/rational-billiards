/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Strata.C19_Scaling

/-!
# Construction of a stratum, 20: the area is continuous

* `meas_chart`: the area measure of a structure in a smooth chart of `S₀` is `|det ω|`;
* `flatArea_le`: a structure whose form is at most `M` times that of `a` has at most `M²` times its
  area; `flatArea_lt_top`, `flatArea_pos`;
* **`continuous_ar`**, `ar_pos`: the area is continuous and positive on the space.

No `sorry`, no axiom.
-/

open Set Filter Topology Metric MeasureTheory Dynamics
open scoped Manifold MatrixGroups ENNReal

namespace RationalBilliards
namespace Sat19

open Sec13 Sat12Com Sat13 Cx TauCeti.RiemannSurface

set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

/-! ### Determinants of real-linear maps of the plane -/

lemma det_plane (L : ℂ →L[ℝ] ℂ) :
    L.det = (L 1).re * (L Complex.I).im - (L Complex.I).re * (L 1).im := by
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, Complex.coe_basisOneI_repr, Complex.coe_basisOneI]

lemma abs_det_le (L : ℂ →L[ℝ] ℂ) : |L.det| ≤ ‖L 1‖ * ‖L Complex.I‖ := by
  rw [det_plane]
  have h : (L 1).re * (L Complex.I).im - (L Complex.I).re * (L 1).im =
      ((starRingEnd ℂ) (L 1) * L Complex.I).im := by
    simp [Complex.mul_im]; ring
  rw [h]
  refine (Complex.abs_im_le_norm _).trans ?_
  rw [norm_mul, Complex.norm_conj]

/-- a map that is at most `M` times another one has at most `M²` times its determinant -/
lemma det_le_of_le {L L₀ : ℂ →L[ℝ] ℂ} {M : ℝ} (h : ∀ v, ‖L v‖ ≤ M * ‖L₀ v‖) :
    |L.det| ≤ M ^ 2 * |L₀.det| := by
  by_cases h0 : L₀.det = 0
  · -- the kernel of `L₀` is in the kernel of `L`
    have h1 : ∃ v ≠ 0, L₀ v = 0 := by
      by_contra hcon
      push Not at hcon
      have h2 : LinearMap.ker (L₀ : ℂ →ₗ[ℝ] ℂ) = ⊥ := LinearMap.ker_eq_bot'.2 fun v hv => by
        by_contra h3; exact hcon v h3 hv
      exact (LinearMap.isUnit_iff_ker_eq_bot _ |>.2 h2 |>.map LinearMap.det).ne_zero h0
    obtain ⟨v, hv, hv0⟩ := h1
    have h2 : L v = 0 := norm_le_zero_iff.1 ((h v).trans (by rw [hv0, norm_zero, mul_zero]))
    have h3 : L.det = 0 := by
      by_contra h4
      have h5 : IsUnit (L : ℂ →ₗ[ℝ] ℂ) := LinearMap.isUnit_iff_isUnit_det _ |>.2 (Ne.isUnit h4)
      have h6 := (LinearMap.isUnit_iff_ker_eq_bot _).1 h5
      exact hv ((LinearMap.ker_eq_bot'.1 h6) v h2)
    rw [h3, abs_zero]; positivity
  · have h5 : IsUnit (L₀ : ℂ →ₗ[ℝ] ℂ) := LinearMap.isUnit_iff_isUnit_det _ |>.2 (Ne.isUnit h0)
    obtain ⟨T, hT⟩ := h5.exists_right_inv
    have hT' : ∀ v, L₀ (T v) = v := fun v => congrArg (fun L : ℂ →ₗ[ℝ] ℂ => L v) hT
    let S : ℂ →L[ℝ] ℂ := L.comp (LinearMap.toContinuousLinearMap T)
    have hS : ∀ v, ‖S v‖ ≤ M * ‖v‖ := fun v => by
      have := h (T v); rwa [hT'] at this
    have hM : 0 ≤ M := by
      have := (norm_nonneg _).trans (hS 1); simpa using this
    have h6 : S.det * L₀.det = L.det := by
      have h7 : T * (L₀ : ℂ →ₗ[ℝ] ℂ) = 1 := by
        obtain ⟨u, hu⟩ := h5
        rw [← hu] at hT ⊢
        rw [← Units.inv_eq_of_mul_eq_one_right hT, Units.inv_mul]
      have h8 : ((L : ℂ →ₗ[ℝ] ℂ) * T) * (L₀ : ℂ →ₗ[ℝ] ℂ) = L := by rw [mul_assoc, h7, mul_one]
      have h9 := congrArg LinearMap.det h8
      rw [map_mul] at h9
      exact h9
    have h7 : |S.det| ≤ M ^ 2 := by
      refine (abs_det_le S).trans ?_
      have a1 := hS 1
      have a2 := hS Complex.I
      rw [norm_one, mul_one] at a1
      rw [Complex.norm_I, mul_one] at a2
      rw [pow_two]
      exact mul_le_mul a1 a2 (norm_nonneg _) hM
    rw [← h6, abs_mul]
    exact mul_le_mul_of_nonneg_right h7 (abs_nonneg _)

variable {S₀ : Type} [TopologicalSpace S₀] [T2Space S₀] [CompactSpace S₀] [ConnectedSpace S₀]
  [bc : ChartedSpace ℂ S₀] [IsManifold 𝓘(ℝ, ℂ) ((⊤ : ℕ∞) : WithTop ℕ∞) S₀] {m : ℕ}
  {p₀ : Fin m → S₀} {κ : Fin m → ℕ}

/-! ### The area measure in smooth charts -/

/-- **the area measure in a chart** with `C¹` inverse -/
theorem meas_chart' (a : TranslationStructure S₀ p₀ κ) {c : OpenPartialHomeomorph S₀ ℂ}
    (hcs : ∀ z ∈ c.target, ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 c.symm z) {s : Set S₀}
    (hs : s ⊆ c.source) (hm : @MeasurableSet S₀ (borel S₀) s) :
    energyMeas a a.ω s = ∫⁻ z in c '' s, ENNReal.ofReal |(cvL a c z).det| := by
  classical
  letI : MeasurableSpace S₀ := borel S₀
  haveI : BorelSpace S₀ := ⟨rfl⟩
  have hE : IsEnergy (X := Cx a) (om a) (energyMeas (S₀ := S₀) a a.ω) := energyMeas_spec a a.ω
  obtain ⟨w, D', hw, hDs, hDm', hDd', hDu'⟩ := exists_atlas_cover (X := Cx a)
  let D : ℕ → Set S₀ := D'
  have hDm : ∀ n, MeasurableSet (D n) := hDm'
  have hDd : Pairwise (Function.onFun Disjoint D) := hDd'
  have hDu : ⋃ n, D n = univ := hDu'
  have hpiece : ∀ k, ∀ t ⊆ s ∩ D k, MeasurableSet t →
      energyMeas a a.ω t = ∫⁻ z in c '' t, ENNReal.ofReal |(cvL a c z).det| := by
    intro k t ht htm
    have h1 : t ⊆ c.source := fun x hx => hs (ht hx).1
    have h2 : ∀ x ∈ t, toC a x ∈ (w k).source := fun x hx => hDs k (ht hx).2
    refine (hE (w k) (IsManifold.subset_maximalAtlas (hw k)) t h2 htm).trans ?_
    let G : ℂ → ℂ := fun z => Z a (w k) (c.symm z)
    have h3 : w k '' t = G '' (c '' t) := by
      rw [image_image]
      refine image_congr fun y hy => ?_
      simp only [G]; rw [c.left_inv (h1 hy)]; rfl
    have h4 : InjOn G (c '' t) := by
      rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ e
      simp only [G, c.left_inv (h1 hx), c.left_inv (h1 hy)] at e
      have : x = y := (w k).injOn (h2 x hx) (h2 y hy) e
      rw [this]
    have h5 : ∀ z ∈ c '' t, HasFDerivAt G ((dm (Z a (w k)) (c.symm z)).comp (dm c.symm z)) z ∧
        ∀ v, cvL a c z v = (om a).coeff (w k) (G z) *
          (dm (Z a (w k)) (c.symm z)).comp (dm c.symm z) v := by
      rintro _ ⟨x, hx, rfl⟩
      have e := c.left_inv (h1 hx)
      have k1 := HD.of_contMDiffAt (hcs _ (c.map_source (h1 hx)))
      have k2 : HD (Z a (w k)) (dm (Z a (w k)) (c.symm (c x))) (c.symm (c x)) :=
        HD.of_contMDiffAt (contMDiffAt_Z (hw k) (by rw [e]; exact h2 x hx))
      refine ⟨hd_iff.1 (k2.comp k1), fun v => ?_⟩
      exact cov_coeff (α := a) (hw k) (y := c.symm (c x)) (by rw [e]; exact h2 x hx)
        (dm c.symm (c x) v)
    have h6 := @measurableSet_image S₀ _ _ _ c t h1 htm
    rw [h3, lintegral_image_eq_lintegral_abs_det_fderiv_mul volume h6
      (fun z hz => (h5 z hz).1.hasFDerivWithinAt) h4]
    refine setLIntegral_congr_fun h6 fun z hz => ?_
    have h7 : cvL a c z = ((ContinuousLinearMap.toSpanSingleton ℂ
        ((om a).coeff (w k) (G z))).restrictScalars ℝ : ℂ →L[ℝ] ℂ).comp
          ((dm (Z a (w k)) (c.symm z)).comp (dm c.symm z)) := ContinuousLinearMap.ext fun v => by
      rw [(h5 z hz).2 v]
      simp [mul_comm]
    have h8 : (cvL a c z).det = ‖(om a).coeff (w k) (G z)‖ ^ 2 *
        ((dm (Z a (w k)) (c.symm z)).comp (dm c.symm z)).det := by
      rw [h7, ← det_mul_complex]
      exact LinearMap.det_comp _ _
    rw [h8, abs_mul, abs_of_nonneg (sq_nonneg ‖(om a).coeff (w k) (G z)‖),
      ENNReal.ofReal_mul (sq_nonneg _), mul_comm,
      ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  have h1 : s = ⋃ k, s ∩ D k := by rw [← inter_iUnion, hDu]; exact (inter_univ s).symm
  have h2 : Pairwise (Function.onFun Disjoint fun k => s ∩ D k) := fun i j hij =>
    (hDd hij).mono inter_subset_right inter_subset_right
  have hDi : ∀ k, MeasurableSet (s ∩ D k) := fun k => hm.inter (hDm k)
  conv_lhs => rw [h1, measure_iUnion h2 hDi]
  conv_rhs => rw [h1, image_iUnion]
  rw [lintegral_iUnion (fun k => @measurableSet_image S₀ _ _ _ c _
    (inter_subset_left.trans hs) (hDi k)) (fun i j hij => by
      refine disjoint_left.2 ?_
      rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, e⟩
      have : y = x := c.injOn (hs hy.1) (hs hx.1) e
      subst this
      exact disjoint_left.1 (h2 hij) hx hy)]
  exact tsum_congr fun k => hpiece k _ subset_rfl (hDi k)

/-- **the area measure in a smooth chart** -/
theorem meas_chart (a : TranslationStructure S₀ p₀ κ) {c : OpenPartialHomeomorph S₀ ℂ}
    (hc : c ∈ atlas ℂ S₀) {s : Set S₀} (hs : s ⊆ c.source) (hm : @MeasurableSet S₀ (borel S₀) s) :
    energyMeas a a.ω s = ∫⁻ z in c '' s, ENNReal.ofReal |(cvL a c z).det| :=
  meas_chart' a (fun _ hz => contMDiffAt_cs hc hz) hs hm

/-- the same for the area measure of a set -/
theorem meas_le {a b : TranslationStructure S₀ p₀ κ} {M : ℝ}
    (h : ∀ x v, ‖cv b x v‖ ≤ M * ‖cv a x v‖) {s : Set S₀} (hm : @MeasurableSet S₀ (borel S₀) s) :
    energyMeas b b.ω s ≤ ENNReal.ofReal (M ^ 2) * energyMeas a a.ω s := by
  letI : MeasurableSpace S₀ := borel S₀
  haveI : BorelSpace S₀ := ⟨rfl⟩
  have : Nonempty S₀ := inferInstance
  obtain ⟨c, D, hc, hDs, hDm, hDd, hDu⟩ := exists_atlas_cover (X := S₀)
  have hd : Pairwise (Function.onFun Disjoint fun n => s ∩ D n) := fun i j hij =>
    (hDd hij).mono inter_subset_right inter_subset_right
  have h1 : ∀ a : TranslationStructure S₀ p₀ κ,
      energyMeas a a.ω s = ∑' n, energyMeas a a.ω (s ∩ D n) := fun a => by
    rw [← measure_iUnion hd fun n => hm.inter (hDm n), ← inter_iUnion, hDu, inter_univ]
  rw [h1, h1, ← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun n => ?_
  have hs : s ∩ D n ⊆ (c n).source := inter_subset_right.trans (hDs n)
  rw [meas_chart b (hc n) hs (hm.inter (hDm n)), meas_chart a (hc n) hs (hm.inter (hDm n)),
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun z => ?_
  rw [← ENNReal.ofReal_mul (sq_nonneg M)]
  exact ENNReal.ofReal_le_ofReal (det_le_of_le fun v => h _ _)

/-- a structure whose form is at most `M` times that of `a` has at most `M²` times its area -/
theorem flatArea_le {a b : TranslationStructure S₀ p₀ κ} {M : ℝ}
    (h : ∀ x v, ‖cv b x v‖ ≤ M * ‖cv a x v‖) :
    flatArea b ≤ ENNReal.ofReal (M ^ 2) * flatArea a :=
  meas_le h (@MeasurableSet.univ S₀ (borel S₀))

/-- the area is finite -/
theorem flatArea_lt_top (a : TranslationStructure S₀ p₀ κ) : flatArea a < ⊤ := by
  letI : MeasurableSpace S₀ := borel S₀
  haveI : BorelSpace S₀ := ⟨rfl⟩
  have h1 : ∀ x : S₀, ∃ O ∈ 𝓝 x, energyMeas a a.ω O < ⊤ := fun x => by
    set c := chartAt ℂ x with hcd
    have hc : c ∈ atlas ℂ S₀ := chart_mem_atlas ℂ x
    have hx : x ∈ c.source := mem_chart_source ℂ x
    obtain ⟨r, hr, hb⟩ := Metric.nhds_basis_closedBall.mem_iff.1
      (c.open_target.mem_nhds (c.map_source hx))
    have ho := c.isOpen_inter_preimage (isOpen_ball (x := c x) (ε := r))
    refine ⟨_, ho.mem_nhds ⟨hx, mem_ball_self (x := c x) hr⟩, ?_⟩
    rw [meas_chart a hc inter_subset_left ho.measurableSet]
    obtain ⟨K, hK⟩ := (isCompact_closedBall (c x) r).exists_bound_of_continuousOn
      ((continuousOn_cvL a hc).mono hb)
    have h2 : c '' (c.source ∩ c ⁻¹' ball (c x) r) ⊆ closedBall (c x) r := by
      rintro _ ⟨y, hy, rfl⟩; exact ball_subset_closedBall hy.2
    have h3 : ∀ z ∈ closedBall (c x) r, ENNReal.ofReal |(cvL a c z).det| ≤
        ENNReal.ofReal (K ^ 2) := fun z hz => by
      refine ENNReal.ofReal_le_ofReal ((abs_det_le _).trans ?_)
      have k1 := (cvL a c z).le_opNorm 1
      have k2 := (cvL a c z).le_opNorm Complex.I
      have k3 := hK z hz
      rw [norm_one, mul_one] at k1
      rw [Complex.norm_I, mul_one] at k2
      rw [pow_two]
      exact mul_le_mul (k1.trans k3) (k2.trans k3) (norm_nonneg _) ((norm_nonneg _).trans k3)
    calc _ ≤ ∫⁻ z in closedBall (c x) r, ENNReal.ofReal |(cvL a c z).det| :=
          lintegral_mono_set h2
      _ ≤ ∫⁻ _ in closedBall (c x) r, ENNReal.ofReal (K ^ 2) :=
          setLIntegral_mono' measurableSet_closedBall h3
      _ < ⊤ := by
          rw [setLIntegral_const]
          exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
            (isCompact_closedBall _ _).measure_lt_top
  choose O hO hlt using h1
  obtain ⟨t, ht⟩ := isCompact_univ.elim_nhds_subcover O fun x _ => hO x
  change energyMeas a a.ω univ < ⊤
  refine (measure_mono ht.2).trans_lt ((measure_biUnion_finset_le t O).trans_lt ?_)
  exact ENNReal.sum_lt_top.2 fun x _ => hlt x

/-- the area is positive -/
theorem flatArea_pos (a : TranslationStructure S₀ p₀ κ) : 0 < flatArea a := by
  letI : MeasurableSpace S₀ := borel S₀
  haveI : BorelSpace S₀ := ⟨rfl⟩
  obtain ⟨x, hx0⟩ := exists_regular p₀
  set c := chartAt ℂ x with hcd
  have hc : c ∈ atlas ℂ S₀ := chart_mem_atlas ℂ x
  have hx : x ∈ c.source := mem_chart_source ℂ x
  have ho : IsOpen (c.source ∩ (range p₀)ᶜ) := c.open_source.inter (isOpen_unmarked p₀)
  have h1 : 0 < energyMeas a a.ω (c.source ∩ (range p₀)ᶜ) := by
    rw [meas_chart a hc inter_subset_left ho.measurableSet]
    have h2 : IsOpen (c '' (c.source ∩ (range p₀)ᶜ)) :=
      c.isOpen_image_of_subset_source ho inter_subset_left
    have h3 : ContinuousOn (fun z => ENNReal.ofReal |(cvL a c z).det|)
        (c '' (c.source ∩ (range p₀)ᶜ)) := by
      have k1 : ContinuousOn (fun z => (cvL a c z).det) (c '' (c.source ∩ (range p₀)ᶜ)) := by
        simp only [det_plane]
        have k2 : ∀ v, ContinuousOn (fun z => cvL a c z v) (c '' (c.source ∩ (range p₀)ᶜ)) :=
          fun v => ((continuousOn_cvL a hc).mono (by
            rintro _ ⟨y, hy, rfl⟩; exact c.map_source hy.1)).clm_apply continuousOn_const
        exact ((Complex.continuous_re.comp_continuousOn (k2 1)).mul
          (Complex.continuous_im.comp_continuousOn (k2 Complex.I))).sub
            ((Complex.continuous_re.comp_continuousOn (k2 Complex.I)).mul
              (Complex.continuous_im.comp_continuousOn (k2 1)))
      exact ENNReal.continuous_ofReal.comp_continuousOn k1.abs
    refine (pos_iff_ne_zero.2 fun h4 => ?_)
    rw [lintegral_eq_zero_iff' (h3.aemeasurable h2.measurableSet)] at h4
    have h5 : ∀ z ∈ c '' (c.source ∩ (range p₀)ᶜ), ENNReal.ofReal |(cvL a c z).det| ≠ 0 := by
      rintro _ ⟨y, hy, rfl⟩ h6
      rw [ENNReal.ofReal_eq_zero, abs_nonpos_iff] at h6
      have h7 : IsUnit (cvL a c (c y) : ℂ →ₗ[ℝ] ℂ) := (LinearMap.isUnit_iff_ker_eq_bot _).2
        (LinearMap.ker_eq_bot'.2 fun v hv => cvL_inj a hc (c.map_source hy.1)
          (by rw [c.left_inv hy.1]; exact hy.2) hv)
      exact (h7.map LinearMap.det).ne_zero h6
    have h6 : volume (c '' (c.source ∩ (range p₀)ᶜ)) = 0 := by
      have h7 := (ae_restrict_iff' h2.measurableSet).1 h4
      refine measure_mono_null (fun z hz => ?_) (ae_iff.1 h7)
      exact fun hzz => h5 z hz (hzz hz)
    exact (h2.measure_pos volume ⟨_, x, ⟨hx, hx0⟩, rfl⟩).ne' h6
  exact h1.trans_le (measure_mono (subset_univ _))

/-! ### The area on the space -/

theorem ar_pos (x : Sp p₀ κ) : 0 < ar x := by
  obtain ⟨a, rfl⟩ := mkS_surj x
  rw [ar_mk]
  exact ENNReal.toReal_pos (flatArea_pos a).ne' (flatArea_lt_top a).ne

variable {d : ℕ} {γ : Fin d → ℝ → S₀} {θ : Fin d → FF S₀}

/-- **the area is continuous** -/
theorem continuous_ar (C : Coord p₀ γ θ) : Continuous (ar : Sp p₀ κ → ℝ) := by
  refine continuous_iff_continuousAt.2 fun x => ?_
  obtain ⟨a, rfl⟩ := mkS_surj x
  obtain ⟨ε, F, hF⟩ := exists_linFam C.inj a C.dual.1
  choose K hK0 hK using fun i => exists_bound a (C.dual.1 i)
  set K' := ∑ i, K i with hK'
  have hK'0 : 0 ≤ K' := Finset.sum_nonneg fun i _ => hK0 i
  have hlin : ∀ (v : Fin d → ℂ) x u, ‖lin θ v x u‖ ≤ ‖v‖ * K' * ‖cv a x u‖ := fun v x u => by
    rw [lin_apply]
    calc ‖∑ i, v i * θ i x u‖ ≤ ∑ i, ‖v‖ * (K i * ‖cv a x u‖) := by
          refine norm_sum_le_of_le _ fun i _ => ?_
          rw [norm_mul]
          exact mul_le_mul (norm_le_pi_norm v i) (hK i x u) (norm_nonneg _) (norm_nonneg _)
      _ = ‖v‖ * K' * ‖cv a x u‖ := by rw [← Finset.mul_sum, ← Finset.sum_mul, ← hK']; ring
  set A := (flatArea a).toReal with hA
  have hApos : 0 < A := ENNReal.toReal_pos (flatArea_pos a).ne' (flatArea_lt_top a).ne
  -- the two bounds
  have hub : ∀ v : Fin d → ℂ, ‖v‖ < ε → (flatArea (F v)).toReal ≤ (1 + ‖v‖ * K') ^ 2 * A := by
    intro v hv
    have h1 : flatArea (F v) ≤ ENNReal.ofReal ((1 + ‖v‖ * K') ^ 2) * flatArea a :=
      flatArea_le fun x u => by
        rw [hF.cv_eq v hv]
        change ‖cv a x u + lin θ v x u‖ ≤ _
        refine (norm_add_le _ _).trans ?_
        have := hlin v x u
        linarith
    have h2 := ENNReal.toReal_mono (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (flatArea_lt_top a)).ne h1
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg _)] at h2
  have hlb : ∀ v : Fin d → ℂ, ‖v‖ < ε → ‖v‖ * K' ≤ 1 / 2 →
      A ≤ (1 + 2 * (‖v‖ * K')) ^ 2 * (flatArea (F v)).toReal := by
    intro v hv hv2
    have h0 : 0 ≤ ‖v‖ * K' := mul_nonneg (norm_nonneg _) hK'0
    have h1 : flatArea a ≤ ENNReal.ofReal ((1 + 2 * (‖v‖ * K')) ^ 2) * flatArea (F v) :=
      flatArea_le fun x u => by
        rw [hF.cv_eq v hv]
        change _ ≤ _ * ‖cv a x u + lin θ v x u‖
        have h2 := hlin v x u
        have h3 : ‖cv a x u‖ ≤ ‖cv a x u + lin θ v x u‖ + ‖lin θ v x u‖ := by
          have := norm_sub_le (cv a x u + lin θ v x u) (lin θ v x u)
          rwa [add_sub_cancel_right] at this
        have h4 := norm_nonneg (cv a x u)
        have h5 := norm_nonneg (cv a x u + lin θ v x u)
        set t := ‖v‖ * K'
        set p := ‖cv a x u‖
        set q := ‖cv a x u + lin θ v x u‖
        have h6 : (1 - t) * p ≤ q := by linarith
        have h7 : 1 ≤ (1 + 2 * t) * (1 - t) := by nlinarith
        calc p = 1 * p := (one_mul p).symm
          _ ≤ (1 + 2 * t) * (1 - t) * p := mul_le_mul_of_nonneg_right h7 h4
          _ = (1 + 2 * t) * ((1 - t) * p) := by ring
          _ ≤ (1 + 2 * t) * q := mul_le_mul_of_nonneg_left h6 (by linarith)
    have h2 := ENNReal.toReal_mono (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (flatArea_lt_top _)).ne h1
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg _)] at h2
  -- the limit along the family
  have hlim : Tendsto (fun v => (flatArea (F v)).toReal) (𝓝 0) (𝓝 A) := by
    have h1 : Tendsto (fun v : Fin d → ℂ => (1 + ‖v‖ * K') ^ 2 * A) (𝓝 0) (𝓝 A) := by
      have : Continuous fun v : Fin d → ℂ => (1 + ‖v‖ * K') ^ 2 * A := by fun_prop
      simpa using this.tendsto 0
    have h2 : Tendsto (fun v : Fin d → ℂ => A / (1 + 2 * (‖v‖ * K')) ^ 2) (𝓝 0) (𝓝 A) := by
      have hc : Continuous fun v : Fin d → ℂ => (1 + 2 * (‖v‖ * K')) ^ 2 := by fun_prop
      have h3 : (1 + 2 * (‖(0 : Fin d → ℂ)‖ * K')) ^ 2 = 1 := by simp
      have h4 := (tendsto_const_nhds (x := A)).div (hc.tendsto 0) (by rw [h3]; exact one_ne_zero)
      rw [h3, div_one] at h4
      exact h4
    have h3 : ∀ᶠ v : Fin d → ℂ in 𝓝 0, ‖v‖ < ε ∧ ‖v‖ * K' ≤ 1 / 2 := by
      have k1 : Continuous fun v : Fin d → ℂ => ‖v‖ * K' := by fun_prop
      have k2 := (k1.tendsto 0).eventually (gt_mem_nhds (by simp : ‖(0 : Fin d → ℂ)‖ * K' < 1 / 2))
      filter_upwards [k2, ball_mem_nhds (0 : Fin d → ℂ) hF.pos] with v a1 a2
      exact ⟨mem_ball_zero_iff.1 a2, a1.le⟩
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h2 h1 ?_ ?_
    · filter_upwards [h3] with v ⟨a1, a2⟩
      have h0 : 0 ≤ ‖v‖ * K' := mul_nonneg (norm_nonneg _) hK'0
      rw [div_le_iff₀ (by positivity), mul_comm]
      exact hlb v a1 a2
    · filter_upwards [h3] with v ⟨a1, a2⟩ using hub v a1
  -- to the space
  have h0 : (mkS (F 0) : Sp p₀ κ) = mkS a := mkS_eq.2 ((Iso₀.of_cv hF.cv_zero).isoL C.inj)
  change Tendsto _ _ (𝓝 A)
  rw [tendsto_def]
  intro U hU
  obtain ⟨O, hO, hOo, h0O⟩ := _root_.mem_nhds_iff.1 (inter_mem (hlim hU)
    (ball_mem_nhds (0 : Fin d → ℂ) hF.pos))
  filter_upwards [(isOpen_lin C hF hOo fun v hv => mem_ball_zero_iff.1 (hO hv).2).mem_nhds
    ⟨0, h0O, h0⟩] with y ⟨v, hv, hvy⟩
  rw [mem_preimage, ← hvy]
  exact (hO hv).1

end Sat19
end RationalBilliards
