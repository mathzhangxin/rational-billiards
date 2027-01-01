/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# The exact squeeze of Proposition 14.1

The last step of the proof of Proposition 14.1: for a locally finite family of nonzero vectors with
counting function `N` the circular means satisfy `(α_L / π) N(L) ≤ I(L) ≤ …` (`circleMean_bounds`),
so convergence of `I(L)` gives `N(R) ~ π c R²` (`tendsto_count_of_circleMean`).
-/

open Set Filter Topology MeasureTheory Real

namespace RationalBilliards.Squeeze

/-- The window `W = {0 < v₂ ≤ 1, |v₁| ≤ v₂}` of the proof of Proposition 14.1. -/
def window : Set ℂ := {z | 0 < z.im ∧ z.im ≤ 1 ∧ |z.re| ≤ z.im}

/-- The action of `a_t = diag(e^t, e^{-t})` on the plane. -/
noncomputable def aAct (t : ℝ) (z : ℂ) : ℂ := ⟨Real.exp t * z.re, Real.exp (-t) * z.im⟩

lemma aAct_neg (t : ℝ) (z : ℂ) : aAct t (-z) = -aAct t z := by
  apply Complex.ext <;> simp [aAct]

/-- `ξ(W)` for the family of vectors `w`: each vector and its opposite have weight `1/2`. -/
noncomputable def xi {ι : Type*} (w : ι → ℂ) : ℝ :=
  ((Set.ncard {i | w i ∈ window} : ℝ) + Set.ncard {i | -w i ∈ window}) / 2

/-- The circular mean `I(L)` of `ξ_{a_t r_θ X}(W)` at time `t = log L`. -/
noncomputable def circleMean {ι : Type*} (v : ι → ℂ) (L : ℝ) : ℝ :=
  (1 / (2 * π)) * ∫ θ in (0 : ℝ)..2 * π,
    xi fun i => aAct (Real.log L) (Complex.exp (θ * Complex.I) * v i)

/-- The counting function `N(L)`. -/
noncomputable def count {ι : Type*} (v : ι → ℂ) (L : ℝ) : ℝ := (Set.ncard {i | ‖v i‖ ≤ L} : ℝ)

/-- `α_L = arctan (L⁻²)`. -/
noncomputable def alpha (L : ℝ) : ℝ := Real.arctan (1 / L ^ 2)

lemma alpha_pos {L : ℝ} (hL : 0 < L) : 0 < alpha L := by
  rw [alpha, ← Real.arctan_zero]
  exact Real.arctan_strictMono (by positivity)

lemma alpha_lt {L : ℝ} : alpha L < π / 2 := Real.arctan_lt_pi_div_two _

lemma tan_alpha (L : ℝ) : Real.tan (alpha L) = 1 / L ^ 2 := Real.tan_arctan _

lemma cos_alpha_pos {L : ℝ} (hL : 0 < L) : 0 < Real.cos (alpha L) :=
  Real.cos_pos_of_mem_Ioo ⟨by linarith [alpha_pos hL, Real.pi_pos], alpha_lt⟩

/-- The set of angles `ψ` such that `a_{log L}` maps the vector of length `s` and argument `ψ`
into the window. -/
def angles (L s : ℝ) : Set ℝ :=
  {ψ | 0 < L⁻¹ * (s * Real.sin ψ) ∧ L⁻¹ * (s * Real.sin ψ) ≤ 1 ∧
    |L * (s * Real.cos ψ)| ≤ L⁻¹ * (s * Real.sin ψ)}

lemma measurableSet_angles (L s : ℝ) : MeasurableSet (angles L s) := by
  have h1 : Measurable fun ψ : ℝ => L⁻¹ * (s * Real.sin ψ) :=
    (Real.measurable_sin.const_mul s).const_mul _
  have h2 : Measurable fun ψ : ℝ => |L * (s * Real.cos ψ)| :=
    continuous_abs.measurable.comp ((Real.measurable_cos.const_mul s).const_mul L)
  have h := (measurableSet_lt (measurable_const (a := (0 : ℝ))) h1).inter
    ((measurableSet_le h1 (measurable_const (a := (1 : ℝ)))).inter (measurableSet_le h2 h1))
  have e : angles L s = {ψ | 0 < L⁻¹ * (s * Real.sin ψ)} ∩
      ({ψ | L⁻¹ * (s * Real.sin ψ) ≤ 1} ∩ {ψ | |L * (s * Real.cos ψ)| ≤ L⁻¹ * (s * Real.sin ψ)}) := by
    ext ψ
    simp only [angles, mem_inter_iff, mem_ofPred_eq]
  rw [e]
  exact h

lemma mem_window_iff {L : ℝ} (hL : 0 < L) (s φ θ : ℝ) :
    aAct (Real.log L) (Complex.exp (θ * Complex.I) * (s * Complex.exp (φ * Complex.I))) ∈ window ↔
      θ + φ ∈ angles L s := by
  have h : Complex.exp (θ * Complex.I) * (s * Complex.exp (φ * Complex.I)) =
      (s : ℂ) * Complex.exp ((θ + φ : ℝ) * Complex.I) := by
    push_cast
    rw [add_mul, Complex.exp_add]
    ring
  rw [h]
  simp only [window, aAct, angles, mem_ofPred_eq, Real.exp_log hL, Real.exp_neg,
    Complex.re_ofReal_mul, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im]

lemma mem_window_iff' {L : ℝ} (hL : 0 < L) (z : ℂ) (θ : ℝ) :
    aAct (Real.log L) (Complex.exp (θ * Complex.I) * z) ∈ window ↔
      θ + Complex.arg z ∈ angles L ‖z‖ := by
  rw [← mem_window_iff hL, Complex.norm_mul_exp_arg_mul_I]

/-- A simpler description of `angles`. -/
lemma mem_angles_iff {L s : ℝ} (hL : 0 < L) (hs : 0 < s) (ψ : ℝ) :
    ψ ∈ angles L s ↔ 0 < Real.sin ψ ∧ s * Real.sin ψ ≤ L ∧
      |Real.cos ψ| ≤ Real.sin ψ * (1 / L ^ 2) := by
  have hL' : 0 < L⁻¹ := inv_pos.2 hL
  simp only [angles, mem_ofPred_eq]
  have e1 : (0 < L⁻¹ * (s * Real.sin ψ)) ↔ 0 < Real.sin ψ := by
    rw [mul_pos_iff_of_pos_left hL', mul_pos_iff_of_pos_left hs]
  have e2 : (L⁻¹ * (s * Real.sin ψ) ≤ 1) ↔ s * Real.sin ψ ≤ L := by
    rw [inv_mul_le_iff₀ hL, mul_one]
  have e3 : (|L * (s * Real.cos ψ)| ≤ L⁻¹ * (s * Real.sin ψ)) ↔
      |Real.cos ψ| ≤ Real.sin ψ * (1 / L ^ 2) := by
    rw [abs_mul, abs_mul, abs_of_pos hL, abs_of_pos hs]
    have h3 : L⁻¹ * (s * Real.sin ψ) = L * s * (Real.sin ψ * (1 / L ^ 2)) := by
      field_simp
    rw [h3, ← mul_assoc, mul_le_mul_iff_of_pos_left (mul_pos hL hs)]
  rw [e1, e2, e3]

/-- On one period, the angles are those within `α_L` of the vertical with `s sin ψ ≤ L`. -/
lemma mem_angles_period {L s : ℝ} (hL : 0 < L) (hs : 0 < s) {ψ : ℝ}
    (hψ : ψ ∈ Ioc (-(π / 2)) (3 * π / 2)) :
    ψ ∈ angles L s ↔ ψ ∈ Icc (π / 2 - alpha L) (π / 2 + alpha L) ∧ s * Real.sin ψ ≤ L := by
  have hα := alpha_pos hL
  have hα2 : alpha L < π / 2 := alpha_lt
  have hπ := Real.pi_pos
  rw [mem_angles_iff hL hs, ← tan_alpha]
  have hsin : Real.sin ψ = Real.cos (ψ - π / 2) := by
    rw [Real.cos_sub, Real.cos_pi_div_two, Real.sin_pi_div_two]; ring
  have hcos : Real.cos ψ = -Real.sin (ψ - π / 2) := by
    rw [Real.sin_sub, Real.cos_pi_div_two, Real.sin_pi_div_two]; ring
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨?_, h2⟩
    -- `ψ ∈ (0, π)`
    have hψ0 : 0 < ψ := by
      by_contra hcon
      push Not at hcon
      have := Real.sin_nonpos_of_nonpos_of_neg_pi_le hcon (by linarith [hψ.1])
      linarith
    have hψπ : ψ < π := by
      by_contra hcon
      push Not at hcon
      have h4 : Real.sin ψ = -Real.sin (ψ - π) := by
        rw [Real.sin_sub, Real.cos_pi, Real.sin_pi]; ring
      have := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith : 0 ≤ ψ - π)
        (by linarith [hψ.2])
      linarith
    obtain ⟨η, hη⟩ : ∃ η, η = ψ - π / 2 := ⟨_, rfl⟩
    rw [← hη] at hsin hcos
    have hη1 : -(π / 2) < η := by linarith
    have hη2 : η < π / 2 := by linarith
    have hcη : 0 < Real.cos η := hsin ▸ h1
    have htan : |Real.tan η| ≤ Real.tan (alpha L) := by
      rw [Real.tan_eq_sin_div_cos, abs_div, abs_of_pos hcη, div_le_iff₀ hcη]
      rw [hcos, abs_neg, hsin] at h3
      linarith
    have h5 := abs_le.1 htan
    have h6 : η ≤ alpha L := by
      have := Real.arctan_strictMono.monotone h5.2
      rwa [Real.arctan_tan hη1 hη2, Real.arctan_tan (by linarith) hα2] at this
    have h7 : -alpha L ≤ η := by
      have := Real.arctan_strictMono.monotone h5.1
      rwa [Real.arctan_tan hη1 hη2, ← Real.tan_neg,
        Real.arctan_tan (by linarith) (by linarith)] at this
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨⟨h1, h2⟩, h3⟩
    obtain ⟨η, hη⟩ : ∃ η, η = ψ - π / 2 := ⟨_, rfl⟩
    rw [← hη] at hsin hcos
    have hη1 : -alpha L ≤ η := by linarith
    have hη2 : η ≤ alpha L := by linarith
    have hcη : 0 < Real.cos η := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
    refine ⟨hsin ▸ hcη, h3, ?_⟩
    have hmono := Real.strictMonoOn_tan.monotoneOn
    have t1 : Real.tan η ≤ Real.tan (alpha L) :=
      hmono ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ hη2
    have t2 : Real.tan (-alpha L) ≤ Real.tan η :=
      hmono ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ hη1
    rw [Real.tan_neg] at t2
    have htan : |Real.tan η| ≤ Real.tan (alpha L) := abs_le.2 ⟨t2, t1⟩
    rw [Real.tan_eq_sin_div_cos η, abs_div, abs_of_pos hcη, div_le_iff₀ hcη] at htan
    rw [hcos, abs_neg, hsin]
    linarith

/-- A vector longer than `L / cos α_L` is never mapped into the window. -/
lemma not_mem_angles {L s : ℝ} (hL : 0 < L) (hs : 0 < s)
    (h : L < s * Real.cos (alpha L)) (ψ : ℝ) : ψ ∉ angles L s := by
  rw [mem_angles_iff hL hs, ← tan_alpha]
  rintro ⟨h1, h2, h3⟩
  have hc := cos_alpha_pos hL
  -- `sin ψ ≥ cos α`
  have h4 : Real.cos (alpha L) ≤ Real.sin ψ := by
    rw [Real.tan_eq_sin_div_cos, mul_div_assoc', le_div_iff₀ hc] at h3
    by_contra hcon
    push Not at hcon
    have hs2 := Real.sin_sq_add_cos_sq ψ
    have hs3 := Real.sin_sq_add_cos_sq (alpha L)
    have hsa : 0 ≤ Real.sin (alpha L) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (alpha_pos hL).le (by linarith [alpha_lt (L := L), Real.pi_pos])
    -- `|cos ψ| cos α ≤ sin ψ sin α` and `sin ψ < cos α`
    have h6 : (Real.cos ψ * Real.cos (alpha L)) ^ 2 ≤ (Real.sin ψ * Real.sin (alpha L)) ^ 2 := by
      have := pow_le_pow_left₀ (by positivity) h3 2
      rwa [mul_pow, sq_abs, ← mul_pow] at this
    have h7 : Real.sin ψ ^ 2 < Real.cos (alpha L) ^ 2 := by
      apply sq_lt_sq' (by linarith) hcon
    have e1 : Real.cos ψ ^ 2 = 1 - Real.sin ψ ^ 2 := by linarith
    have e2 : Real.sin (alpha L) ^ 2 = 1 - Real.cos (alpha L) ^ 2 := by linarith
    rw [mul_pow, mul_pow, e1, e2] at h6
    nlinarith
  nlinarith

/-- The measure of the set of angles in one period is at most `2 α_L`. -/
lemma measure_angles_le {L s : ℝ} (hL : 0 < L) (hs : 0 < s) :
    volume.real (Ioc (-(π / 2)) (3 * π / 2) ∩ angles L s) ≤ 2 * alpha L := by
  have hsub : Ioc (-(π / 2)) (3 * π / 2) ∩ angles L s ⊆
      Icc (π / 2 - alpha L) (π / 2 + alpha L) :=
    fun ψ hψ => ((mem_angles_period hL hs hψ.1).1 hψ.2).1
  calc volume.real (Ioc (-(π / 2)) (3 * π / 2) ∩ angles L s)
      ≤ volume.real (Icc (π / 2 - alpha L) (π / 2 + alpha L)) :=
        measureReal_mono hsub (by simp)
    _ = 2 * alpha L := by
        rw [Real.volume_real_Icc_of_le (by linarith [alpha_pos hL])]
        ring

/-- For a vector of length at most `L` the measure is exactly `2 α_L`. -/
lemma measure_angles_eq {L s : ℝ} (hL : 0 < L) (hs : 0 < s) (hsL : s ≤ L) :
    volume.real (Ioc (-(π / 2)) (3 * π / 2) ∩ angles L s) = 2 * alpha L := by
  have hα := alpha_pos hL
  have hα2 : alpha L < π / 2 := alpha_lt
  have hπ := Real.pi_pos
  have heq : Ioc (-(π / 2)) (3 * π / 2) ∩ angles L s =
      Icc (π / 2 - alpha L) (π / 2 + alpha L) := by
    ext ψ
    constructor
    · exact fun hψ => ((mem_angles_period hL hs hψ.1).1 hψ.2).1
    · intro hψ
      have hmem : ψ ∈ Ioc (-(π / 2)) (3 * π / 2) := ⟨by linarith [hψ.1], by linarith [hψ.2]⟩
      refine ⟨hmem, (mem_angles_period hL hs hmem).2 ⟨hψ, ?_⟩⟩
      have := Real.sin_le_one ψ
      nlinarith
  rw [heq, Real.volume_real_Icc_of_le (by linarith)]
  ring

lemma periodic_indicator_angles (L s : ℝ) :
    Function.Periodic ((angles L s).indicator (1 : ℝ → ℝ)) (2 * π) := by
  intro ψ
  have : ψ + 2 * π ∈ angles L s ↔ ψ ∈ angles L s := by
    simp only [angles, mem_ofPred_eq, Real.sin_add_two_pi, Real.cos_add_two_pi]
  by_cases h : ψ ∈ angles L s
  · rw [indicator_of_mem (this.2 h), indicator_of_mem h]
    simp only [Pi.one_apply]
  · rw [indicator_of_notMem (fun h' => h (this.1 h')), indicator_of_notMem h]

/-- The integral over a period of the indicator of the angles of one vector. -/
lemma integral_indicator_angles (L s φ : ℝ) :
    ∫ θ in (0 : ℝ)..2 * π, (angles L s).indicator (1 : ℝ → ℝ) (θ + φ) =
      volume.real (Ioc (-(π / 2)) (3 * π / 2) ∩ angles L s) := by
  have hπ := Real.pi_pos
  rw [intervalIntegral.integral_comp_add_right (fun ψ => (angles L s).indicator (1 : ℝ → ℝ) ψ) φ]
  have h1 := (periodic_indicator_angles L s).intervalIntegral_add_eq (0 + φ) (-(π / 2))
  rw [show 2 * π + φ = 0 + φ + 2 * π by ring, h1, show -(π / 2) + 2 * π = 3 * π / 2 by ring,
    intervalIntegral.integral_of_le (by linarith), setIntegral_indicator (measurableSet_angles L s)]
  simp

lemma intervalIntegrable_indicator_angles (L s φ : ℝ) :
    IntervalIntegrable (fun θ : ℝ => (angles L s).indicator (1 : ℝ → ℝ) (θ + φ)) volume 0
      (2 * π) := by
  have hmeas : MeasurableSet {θ : ℝ | θ + φ ∈ angles L s} :=
    (measurable_id.add_const φ) (measurableSet_angles L s)
  have heq : (fun θ : ℝ => (angles L s).indicator (1 : ℝ → ℝ) (θ + φ)) =
      {θ : ℝ | θ + φ ∈ angles L s}.indicator (1 : ℝ → ℝ) := by
    funext θ
    by_cases h : θ + φ ∈ angles L s
    · rw [indicator_of_mem h, indicator_of_mem (show θ ∈ {θ : ℝ | θ + φ ∈ angles L s} from h)]
      simp only [Pi.one_apply]
    · rw [indicator_of_notMem h,
        indicator_of_notMem (show θ ∉ {θ : ℝ | θ + φ ∈ angles L s} from h)]
  rw [heq, intervalIntegrable_iff_integrableOn_Ioc_of_le (by positivity)]
  exact (integrableOn_const measure_Ioc_lt_top.ne).indicator hmeas

/-- **The exact squeeze** (proof of Proposition 14.1):
`(α_L / π) N(L) ≤ I(L) ≤ (α_L / π) N(L / cos α_L)`. -/
theorem circleMean_bounds {ι : Type*} (v : ι → ℂ) (hv0 : ∀ i, v i ≠ 0)
    (hfin : ∀ L : ℝ, {i | ‖v i‖ ≤ L}.Finite) {L : ℝ} (hL : 0 < L) :
    alpha L / π * count v L ≤ circleMean v L ∧
      circleMean v L ≤ alpha L / π * count v (L / Real.cos (alpha L)) := by
  classical
  have hα := alpha_pos hL
  have hc := cos_alpha_pos hL
  have hπ := Real.pi_pos
  have hc1 : Real.cos (alpha L) ≤ 1 := Real.cos_le_one _
  obtain ⟨F, hF⟩ : ∃ F : Finset ι, F = (hfin (L / Real.cos (alpha L))).toFinset := ⟨_, rfl⟩
  obtain ⟨F₀, hF₀⟩ : ∃ F₀ : Finset ι, F₀ = (hfin L).toFinset := ⟨_, rfl⟩
  have hmemF : ∀ i, i ∈ F ↔ ‖v i‖ ≤ L / Real.cos (alpha L) := fun i => by
    rw [hF, Set.Finite.mem_toFinset, mem_ofPred_eq]
  have hmemF₀ : ∀ i, i ∈ F₀ ↔ ‖v i‖ ≤ L := fun i => by
    rw [hF₀, Set.Finite.mem_toFinset, mem_ofPred_eq]
  have hsub : F₀ ⊆ F := fun i hi => by
    rw [hmemF, le_div_iff₀ hc]
    have h1 := (hmemF₀ i).1 hi
    nlinarith [norm_nonneg (v i)]
  -- the indicator of one vector
  obtain ⟨g, hg⟩ : ∃ g : ℂ → ℝ → ℝ, g = fun z θ =>
      (angles L ‖z‖).indicator (1 : ℝ → ℝ) (θ + Complex.arg z) := ⟨_, rfl⟩
  have hg01 : ∀ z θ, g z θ = if aAct (Real.log L) (Complex.exp (θ * Complex.I) * z) ∈ window
      then 1 else 0 := by
    intro z θ
    rw [hg]
    simp only [indicator, mem_window_iff' hL, Pi.one_apply]
  have hvan : ∀ z : ℂ, z ≠ 0 → L / Real.cos (alpha L) < ‖z‖ → ∀ θ, g z θ = 0 := by
    intro z hz hlt θ
    rw [hg]
    refine indicator_of_notMem (not_mem_angles hL (norm_pos_iff.2 hz) ?_ _) _
    rwa [div_lt_iff₀ hc] at hlt
  have hcard : ∀ (z : ι → ℂ), (∀ i, z i ≠ 0) → (∀ i, ‖z i‖ = ‖v i‖) → ∀ θ : ℝ,
      (Set.ncard {i | aAct (Real.log L) (Complex.exp (θ * Complex.I) * z i) ∈ window} : ℝ) =
        ∑ i ∈ F, g (z i) θ := by
    intro z hz hzv θ
    have hset : {i | aAct (Real.log L) (Complex.exp (θ * Complex.I) * z i) ∈ window} =
        ↑(F.filter fun i => aAct (Real.log L) (Complex.exp (θ * Complex.I) * z i) ∈ window) := by
      ext i
      simp only [mem_ofPred_eq, Finset.coe_filter, hmemF]
      refine ⟨fun h => ⟨?_, h⟩, fun h => h.2⟩
      by_contra hcon
      push Not at hcon
      have := hvan (z i) (hz i) (by rw [hzv]; exact hcon) θ
      rw [hg01] at this
      simp only [h, ↓reduceIte] at this
      exact one_ne_zero this
    rw [hset, Set.ncard_coe_finset, Finset.card_filter]
    push_cast
    exact Finset.sum_congr rfl fun i _ => by rw [hg01]
  have hxi : ∀ θ : ℝ, xi (fun i => aAct (Real.log L) (Complex.exp (θ * Complex.I) * v i)) =
      (∑ i ∈ F, (g (v i) θ + g (-v i) θ)) / 2 := by
    intro θ
    have h1 := hcard v hv0 (fun _ => rfl) θ
    have h2 := hcard (fun i => -v i) (fun i => neg_ne_zero.2 (hv0 i)) (fun i => norm_neg _) θ
    simp only [mul_neg, aAct_neg] at h2
    rw [xi, h1, h2, Finset.sum_add_distrib]
  have hint : ∀ z : ℂ, IntervalIntegrable (g z) volume 0 (2 * π) := fun z => by
    rw [hg]
    exact intervalIntegrable_indicator_angles L ‖z‖ (Complex.arg z)
  have hm : ∀ z : ℂ, ∫ θ in (0 : ℝ)..2 * π, g z θ =
      volume.real (Ioc (-(π / 2)) (3 * π / 2) ∩ angles L ‖z‖) := fun z => by
    rw [hg]
    exact integral_indicator_angles L ‖z‖ (Complex.arg z)
  have hI : circleMean v L = 1 / (2 * π) * ((∑ i ∈ F,
      ((∫ θ in (0 : ℝ)..2 * π, g (v i) θ) + ∫ θ in (0 : ℝ)..2 * π, g (-v i) θ)) / 2) := by
    rw [circleMean]
    congr 1
    simp_rw [hxi]
    rw [intervalIntegral.integral_div, intervalIntegral.integral_finsetSum
      fun i _ => (hint (v i)).add (hint (-v i))]
    congr 1
    exact Finset.sum_congr rfl fun i _ => intervalIntegral.integral_add (hint _) (hint _)
  have hup : ∀ i, (∫ θ in (0 : ℝ)..2 * π, g (v i) θ) + ∫ θ in (0 : ℝ)..2 * π, g (-v i) θ ≤
      4 * alpha L := by
    intro i
    rw [hm, hm, norm_neg]
    have := measure_angles_le hL (norm_pos_iff.2 (hv0 i))
    linarith
  have hlow : ∀ i ∈ F₀, 4 * alpha L =
      (∫ θ in (0 : ℝ)..2 * π, g (v i) θ) + ∫ θ in (0 : ℝ)..2 * π, g (-v i) θ := by
    intro i hi
    rw [hm, hm, norm_neg, measure_angles_eq hL (norm_pos_iff.2 (hv0 i)) ((hmemF₀ i).1 hi)]
    ring
  have hnn : ∀ i, 0 ≤ (∫ θ in (0 : ℝ)..2 * π, g (v i) θ) + ∫ θ in (0 : ℝ)..2 * π, g (-v i) θ := by
    intro i
    rw [hm, hm]
    positivity
  have hcount : count v L = F₀.card := by
    rw [count, hF₀, Set.ncard_eq_toFinset_card _ (hfin L)]
  have hcount' : count v (L / Real.cos (alpha L)) = F.card := by
    rw [count, hF, Set.ncard_eq_toFinset_card _ (hfin _)]
  have hpos : (0 : ℝ) < 1 / (2 * π) := by positivity
  constructor
  · rw [hI, hcount]
    have h1 : ∑ i ∈ F₀, (4 * alpha L) ≤ ∑ i ∈ F,
        ((∫ θ in (0 : ℝ)..2 * π, g (v i) θ) + ∫ θ in (0 : ℝ)..2 * π, g (-v i) θ) := by
      rw [Finset.sum_congr rfl hlow]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun i _ _ => hnn i
    rw [Finset.sum_const, nsmul_eq_mul] at h1
    have h2 : alpha L / π * F₀.card = 1 / (2 * π) * ((F₀.card * (4 * alpha L)) / 2) := by
      field_simp
      ring
    rw [h2]
    gcongr
  · rw [hI, hcount']
    have h1 : ∑ i ∈ F, ((∫ θ in (0 : ℝ)..2 * π, g (v i) θ) + ∫ θ in (0 : ℝ)..2 * π, g (-v i) θ) ≤
        ∑ _i ∈ F, (4 * alpha L) := Finset.sum_le_sum fun i _ => hup i
    rw [Finset.sum_const, nsmul_eq_mul] at h1
    have h2 : alpha L / π * F.card = 1 / (2 * π) * ((F.card * (4 * alpha L)) / 2) := by
      field_simp
      ring
    rw [h2]
    gcongr

/-! ### From the squeeze to the asymptotic count -/

lemma count_nonneg {ι : Type*} (v : ι → ℂ) (L : ℝ) : 0 ≤ count v L := Nat.cast_nonneg _

lemma count_mono {ι : Type*} (v : ι → ℂ) (hfin : ∀ L : ℝ, {i | ‖v i‖ ≤ L}.Finite) {L L' : ℝ}
    (h : L ≤ L') : count v L ≤ count v L' := by
  have hsub : {i | ‖v i‖ ≤ L} ⊆ {i | ‖v i‖ ≤ L'} := fun i hi =>
    le_trans (show ‖v i‖ ≤ L from hi) h
  unfold count
  exact_mod_cast Set.ncard_le_ncard hsub (hfin L')

lemma tendsto_inv_sq : Tendsto (fun L : ℝ => 1 / L ^ 2) atTop (𝓝 0) := by
  have := tendsto_inv_atTop_zero.comp (tendsto_pow_atTop (α := ℝ) (n := 2) two_ne_zero)
  exact this.congr fun L => by simp [Function.comp]

lemma tendsto_alpha : Tendsto alpha atTop (𝓝 0) := by
  have := (Real.continuous_arctan.tendsto 0).comp tendsto_inv_sq
  rw [Real.arctan_zero] at this
  exact this

/-- `L² α_L → 1`. -/
lemma tendsto_sq_mul_alpha : Tendsto (fun L : ℝ => L ^ 2 * alpha L) atTop (𝓝 1) := by
  have h0 : Tendsto (fun L : ℝ => 1 / L ^ 2) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ tendsto_inv_sq ?_
    filter_upwards [eventually_gt_atTop 0] with L hL
    exact (by positivity : (0 : ℝ) < 1 / L ^ 2)
  have h2 := (Real.hasDerivAt_arctan 0).tendsto_slope_zero_right.comp h0
  have e : (1 : ℝ) / (1 + 0 ^ 2) = 1 := by norm_num
  rw [e] at h2
  exact Tendsto.congr (fun L => by simp [alpha]) h2

/-- **Proposition 14.1, the exact squeeze.** If the circular means `I(L)` of `ξ(W)` tend to `c`,
then `N(L) / L² → π c`. -/
theorem tendsto_count_of_circleMean {ι : Type*} (v : ι → ℂ) (hv0 : ∀ i, v i ≠ 0)
    (hfin : ∀ L : ℝ, {i | ‖v i‖ ≤ L}.Finite) {c : ℝ}
    (hI : Tendsto (circleMean v) atTop (𝓝 c)) :
    Tendsto (fun L => count v L / L ^ 2) atTop (𝓝 (π * c)) := by
  have hπ := Real.pi_pos
  obtain ⟨G, hG⟩ : ∃ G : ℝ → ℝ, G = fun L => π * circleMean v L / (L ^ 2 * alpha L) := ⟨_, rfl⟩
  have hGlim : Tendsto G atTop (𝓝 (π * c)) := by
    have := (hI.const_mul π).div tendsto_sq_mul_alpha one_ne_zero
    rw [div_one] at this
    rw [hG]
    exact this
  -- upper bound
  have hupper : ∀ L : ℝ, 0 < L → count v L / L ^ 2 ≤ G L := by
    intro L hL
    have hα := alpha_pos hL
    have h1 := (circleMean_bounds v hv0 hfin hL).1
    rw [hG]
    simp only
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h2 : count v L * alpha L ≤ π * circleMean v L := by
      have := mul_le_mul_of_nonneg_left h1 hπ.le
      rw [← mul_assoc, mul_div_cancel₀ _ hπ.ne'] at this
      linarith
    nlinarith [sq_nonneg L, mul_le_mul_of_nonneg_left h2 (sq_nonneg L)]
  -- lower bound
  have hlower : ∀ ε : ℝ, 0 < ε → ε < 1 →
      ∀ᶠ L in atTop, (1 - ε) ^ 2 * G ((1 - ε) * L) ≤ count v L / L ^ 2 := by
    intro ε hε hε1
    have hscale : Tendsto (fun L : ℝ => (1 - ε) * L) atTop atTop :=
      Tendsto.const_mul_atTop (by linarith) tendsto_id
    have hcos : Tendsto (fun L : ℝ => Real.cos (alpha ((1 - ε) * L))) atTop (𝓝 1) := by
      have := (Real.continuous_cos.tendsto 0).comp (tendsto_alpha.comp hscale)
      rw [Real.cos_zero] at this
      exact this
    filter_upwards [hcos.eventually (lt_mem_nhds (by linarith : 1 - ε < 1)),
      eventually_gt_atTop 0] with L hc hL
    obtain ⟨L', hL'⟩ : ∃ L', L' = (1 - ε) * L := ⟨_, rfl⟩
    rw [← hL'] at hc ⊢
    have hL'pos : 0 < L' := by rw [hL']; exact mul_pos (by linarith) hL
    have hα := alpha_pos hL'pos
    have hcpos := cos_alpha_pos hL'pos
    have h1 := (circleMean_bounds v hv0 hfin hL'pos).2
    have h2 : L' / Real.cos (alpha L') ≤ L := by
      rw [div_le_iff₀ hcpos]
      nlinarith [mul_lt_mul_of_pos_left hc hL]
    have h3 := count_mono v hfin h2
    have h4 : π * circleMean v L' ≤ alpha L' * count v L := by
      have := mul_le_mul_of_nonneg_left h1 hπ.le
      rw [← mul_assoc, mul_div_cancel₀ _ hπ.ne'] at this
      nlinarith
    rw [hG]
    simp only
    have hL2 : L' ^ 2 = (1 - ε) ^ 2 * L ^ 2 := by rw [hL']; ring
    rw [le_div_iff₀ (by positivity), hL2]
    have h5 : (1 - ε) ^ 2 * (π * circleMean v L' / ((1 - ε) ^ 2 * L ^ 2 * alpha L')) * L ^ 2 =
        π * circleMean v L' / alpha L' := by
      have h6 : (1 - ε) ≠ 0 := by linarith
      field_simp
    rw [h5, div_le_iff₀ hα]
    linarith
  rw [tendsto_order]
  constructor
  · intro a ha
    by_cases ha0 : a < 0
    · filter_upwards [eventually_gt_atTop 0] with L hL
      exact lt_of_lt_of_le ha0 (div_nonneg (count_nonneg v L) (by positivity))
    · push Not at ha0
      have hpc : 0 < π * c := lt_of_le_of_lt ha0 ha
      obtain ⟨ε, hεdef⟩ : ∃ ε, ε = (1 - a / (π * c)) / 3 := ⟨_, rfl⟩
      have hq : a / (π * c) < 1 := by rwa [div_lt_one hpc]
      have hq0 : 0 ≤ a / (π * c) := div_nonneg ha0 hpc.le
      have hε : 0 < ε := by rw [hεdef]; linarith
      have hε1 : ε < 1 := by rw [hεdef]; linarith
      have hgt : a < (1 - ε) ^ 2 * (π * c) := by
        have h1 : a = a / (π * c) * (π * c) := (div_mul_cancel₀ a hpc.ne').symm
        have h2 : a / (π * c) < (1 - ε) ^ 2 := by
          have : (1 - ε) ^ 2 ≥ 1 - 2 * ε := by nlinarith [sq_nonneg ε]
          rw [hεdef] at this ⊢
          linarith
        calc a = a / (π * c) * (π * c) := h1
          _ < (1 - ε) ^ 2 * (π * c) := mul_lt_mul_of_pos_right h2 hpc
      have hscale : Tendsto (fun L : ℝ => (1 - ε) * L) atTop atTop :=
        Tendsto.const_mul_atTop (by linarith) tendsto_id
      have hlim : Tendsto (fun L : ℝ => (1 - ε) ^ 2 * G ((1 - ε) * L)) atTop
          (𝓝 ((1 - ε) ^ 2 * (π * c))) := (hGlim.comp hscale).const_mul _
      filter_upwards [hlim.eventually (lt_mem_nhds hgt), hlower ε hε hε1] with L h1 h2
      exact lt_of_lt_of_le h1 h2
  · intro a ha
    filter_upwards [hGlim.eventually (gt_mem_nhds ha), eventually_gt_atTop 0] with L h1 hL
    exact lt_of_le_of_lt (hupper L hL) h1

end RationalBilliards.Squeeze
