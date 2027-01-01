/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec15_LShape.EulerMaclaurin
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.ExpDecay

/-!
# Sums over a progression at a root of unity

The functions `R₀ = -log (1 - v)`, …, `R₄`, `v = ζ e^{-x}`, satisfy `R_i' = R_{i+1}` and decay like
`e^{-x}` on `[0, ∞)`. The first-order Euler–Maclaurin bound gives their sums over a progression
`a, a + h, a + 2h, …` (`Lambert.sum_R2`, `Lambert.sum_R0`), used for the asymptotics of Section
15.2.
-/

open Set Filter Topology MeasureTheory

namespace RationalBilliards

namespace Lambert

variable {ζ : ℂ}

/-- `v(x) = ζ e^{-x}`. -/
noncomputable def vv (ζ : ℂ) (x : ℝ) : ℂ := ζ * Complex.exp (-(x : ℂ))

lemma norm_vv (hζ : ‖ζ‖ = 1) (x : ℝ) : ‖vv ζ x‖ = Real.exp (-x) := by
  unfold vv
  rw [norm_mul, hζ, one_mul, ← Complex.ofReal_neg, ← Complex.ofReal_exp, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]

lemma vv_zero (ζ : ℂ) : vv ζ 0 = ζ := by simp [vv]

lemma hasDerivAt_vv (ζ : ℂ) (x : ℝ) : HasDerivAt (vv ζ) (-vv ζ x) x := by
  have h0 : HasDerivAt (fun y : ℝ => ((y : ℝ) : ℂ)) 1 x := by
    simpa using (hasDerivAt_id x).ofReal_comp
  have h1 : HasDerivAt (fun y : ℝ => -((y : ℝ) : ℂ)) (-1) x := h0.fun_neg
  have h3 : HasDerivAt (vv ζ) (ζ * (Complex.exp (-(x : ℂ)) * -1)) x := (h1.cexp).const_mul ζ
  refine h3.congr_deriv ?_
  unfold vv
  ring

lemma continuous_vv (ζ : ℂ) : Continuous (vv ζ) :=
  continuous_iff_continuousAt.2 fun x => (hasDerivAt_vv ζ x).continuousAt

lemma exp_neg_le_one {x : ℝ} (hx : 0 ≤ x) : Real.exp (-x) ≤ 1 :=
  Real.exp_le_one_iff.2 (by linarith)

lemma norm_sub_vv (hζ : ‖ζ‖ = 1) {x : ℝ} (hx : 0 ≤ x) : ‖ζ - vv ζ x‖ = 1 - Real.exp (-x) := by
  have : ζ - vv ζ x = ζ * (((1 - Real.exp (-x) : ℝ)) : ℂ) := by
    unfold vv
    push_cast
    ring
  rw [this, norm_mul, hζ, one_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (by linarith [exp_neg_le_one hx])]

/-- `|1 - ζ e^{-x}| ≥ |1 - ζ|/2` for `x ≥ 0`. -/
lemma half_le_norm_one_sub (hζ : ‖ζ‖ = 1) {x : ℝ} (hx : 0 ≤ x) :
    ‖1 - ζ‖ / 2 ≤ ‖1 - vv ζ x‖ := by
  have h1 : 1 - Real.exp (-x) ≤ ‖1 - vv ζ x‖ := by
    have := norm_sub_norm_le (1 : ℂ) (vv ζ x)
    rwa [norm_one, norm_vv hζ] at this
  have h2 : ‖1 - ζ‖ ≤ ‖1 - vv ζ x‖ + (1 - Real.exp (-x)) := by
    have : (1 : ℂ) - ζ = (1 - vv ζ x) - (ζ - vv ζ x) := by ring
    rw [this, ← norm_sub_vv hζ hx]
    exact norm_sub_le _ _
  linarith

lemma norm_one_sub_pos (hζ1 : ζ ≠ 1) : 0 < ‖1 - ζ‖ :=
  norm_pos_iff.2 (sub_ne_zero.2 (Ne.symm hζ1))

lemma one_sub_vv_ne_zero (hζ : ‖ζ‖ = 1) (hζ1 : ζ ≠ 1) {x : ℝ} (hx : 0 ≤ x) :
    1 - vv ζ x ≠ 0 := by
  have := half_le_norm_one_sub hζ hx
  have h2 := norm_one_sub_pos hζ1
  exact norm_pos_iff.1 (by linarith)

lemma one_sub_vv_mem_slitPlane (hζ : ‖ζ‖ = 1) (hζ1 : ζ ≠ 1) {x : ℝ} (hx : 0 ≤ x) :
    1 - vv ζ x ∈ Complex.slitPlane := by
  rcases hx.eq_or_lt with rfl | hx'
  · rw [vv_zero, Complex.mem_slitPlane_iff]
    left
    rw [Complex.sub_re, Complex.one_re]
    have h1 : ζ.re ≤ ‖ζ‖ := Complex.re_le_norm ζ
    rcases h1.eq_or_lt with h | h
    · exfalso
      have h0 := Complex.re_eq_norm.1 h
      have := Complex.eq_coe_norm_of_nonneg h0
      rw [hζ] at this
      exact hζ1 (by simpa using this)
    · rw [hζ] at h; linarith
  · have h : ‖-vv ζ x‖ < 1 := by
      rw [norm_neg, norm_vv hζ]
      calc Real.exp (-x) < Real.exp 0 := Real.exp_lt_exp.2 (by linarith)
        _ = 1 := Real.exp_zero
    have := Complex.mem_slitPlane_of_norm_lt_one h
    rwa [← sub_eq_add_neg] at this

/-! ### The functions `R₀, …, R₄` -/

/-- `R₀ = -log (1 - v)`. -/
noncomputable def R0 (ζ : ℂ) (x : ℝ) : ℂ := -Complex.log (1 - vv ζ x)

/-- `R₁ = -v/(1 - v)`. -/
noncomputable def R1 (ζ : ℂ) (x : ℝ) : ℂ := -vv ζ x / (1 - vv ζ x)

/-- `R₂ = v/(1 - v)²`. -/
noncomputable def R2 (ζ : ℂ) (x : ℝ) : ℂ := vv ζ x / (1 - vv ζ x) ^ 2

/-- `R₃ = -v(1 + v)/(1 - v)³`. -/
noncomputable def R3 (ζ : ℂ) (x : ℝ) : ℂ := -(vv ζ x * (1 + vv ζ x)) / (1 - vv ζ x) ^ 3

/-- `R₄ = v(1 + 4v + v²)/(1 - v)⁴`. -/
noncomputable def R4 (ζ : ℂ) (x : ℝ) : ℂ :=
  vv ζ x * (1 + 4 * vv ζ x + vv ζ x ^ 2) / (1 - vv ζ x) ^ 4

lemma hasDerivAt_R0 (hζ : ‖ζ‖ = 1) (hζ1 : ζ ≠ 1) {x : ℝ} (hx : 0 ≤ x) :
    HasDerivAt (R0 ζ) (R1 ζ x) x := by
  have hne := one_sub_vv_ne_zero hζ hζ1 hx
  have h1 : HasDerivAt (fun y : ℝ => 1 - vv ζ y) (- -vv ζ x) x := (hasDerivAt_vv ζ x).const_sub 1
  have h2 : HasDerivAt (R0 ζ) (-(- -vv ζ x / (1 - vv ζ x))) x :=
    (h1.clog_real (one_sub_vv_mem_slitPlane hζ hζ1 hx)).fun_neg
  refine h2.congr_deriv ?_
  unfold R1
  field_simp

lemma hasDerivAt_R1 (hζ : ‖ζ‖ = 1) (hζ1 : ζ ≠ 1) {x : ℝ} (hx : 0 ≤ x) :
    HasDerivAt (R1 ζ) (R2 ζ x) x := by
  have hne := one_sub_vv_ne_zero hζ hζ1 hx
  have h1 : HasDerivAt (fun y : ℝ => 1 - vv ζ y) (- -vv ζ x) x := (hasDerivAt_vv ζ x).const_sub 1
  have h2 : HasDerivAt (R1 ζ) _ x := ((hasDerivAt_vv ζ x).fun_neg).fun_div h1 hne
  refine h2.congr_deriv ?_
  unfold R2
  field_simp
  ring

lemma hasDerivAt_R2 (hζ : ‖ζ‖ = 1) (hζ1 : ζ ≠ 1) {x : ℝ} (hx : 0 ≤ x) :
    HasDerivAt (R2 ζ) (R3 ζ x) x := by
  have hne := one_sub_vv_ne_zero hζ hζ1 hx
  have h1 : HasDerivAt (fun y : ℝ => 1 - vv ζ y) (- -vv ζ x) x := (hasDerivAt_vv ζ x).const_sub 1
  have h2 : HasDerivAt (R2 ζ) _ x :=
    (hasDerivAt_vv ζ x).fun_div (h1.fun_pow 2) (pow_ne_zero 2 hne)
  refine h2.congr_deriv ?_
  unfold R3
  field_simp
  ring

lemma hasDerivAt_R3 (hζ : ‖ζ‖ = 1) (hζ1 : ζ ≠ 1) {x : ℝ} (hx : 0 ≤ x) :
    HasDerivAt (R3 ζ) (R4 ζ x) x := by
  have hne := one_sub_vv_ne_zero hζ hζ1 hx
  have h1 : HasDerivAt (fun y : ℝ => 1 - vv ζ y) (- -vv ζ x) x := (hasDerivAt_vv ζ x).const_sub 1
  have h0 : HasDerivAt (fun y : ℝ => 1 + vv ζ y) (-vv ζ x) x := (hasDerivAt_vv ζ x).const_add 1
  have h2 : HasDerivAt (R3 ζ) _ x :=
    (((hasDerivAt_vv ζ x).fun_mul h0).fun_neg).fun_div (h1.fun_pow 3) (pow_ne_zero 3 hne)
  refine h2.congr_deriv ?_
  unfold R4
  field_simp
  ring

/-! ### Bounds -/

lemma norm_R1_le (hζ : ‖ζ‖ = 1) (hζ1 : ζ ≠ 1) {x : ℝ} (hx : 0 ≤ x) :
    ‖R1 ζ x‖ ≤ Real.exp (-x) / (‖1 - ζ‖ / 2) := by
  have hδ := norm_one_sub_pos hζ1
  unfold R1
  rw [norm_div, norm_neg, norm_vv hζ]
  exact div_le_div_of_nonneg_left (Real.exp_pos _).le (by positivity) (half_le_norm_one_sub hζ hx)

lemma norm_R2_le (hζ : ‖ζ‖ = 1) (hζ1 : ζ ≠ 1) {x : ℝ} (hx : 0 ≤ x) :
    ‖R2 ζ x‖ ≤ Real.exp (-x) / (‖1 - ζ‖ / 2) ^ 2 := by
  have hδ := norm_one_sub_pos hζ1
  unfold R2
  rw [norm_div, norm_pow, norm_vv hζ]
  exact div_le_div_of_nonneg_left (Real.exp_pos _).le (by positivity)
    (pow_le_pow_left₀ (by positivity) (half_le_norm_one_sub hζ hx) 2)

lemma norm_R4_le (hζ : ‖ζ‖ = 1) (hζ1 : ζ ≠ 1) {x : ℝ} (hx : 0 ≤ x) :
    ‖R4 ζ x‖ ≤ 6 * Real.exp (-x) / (‖1 - ζ‖ / 2) ^ 4 := by
  have hδ := norm_one_sub_pos hζ1
  have hr1 := exp_neg_le_one hx
  have hr0 := Real.exp_pos (-x)
  unfold R4
  rw [norm_div, norm_pow, norm_mul, norm_vv hζ]
  have hnum : ‖1 + 4 * vv ζ x + vv ζ x ^ 2‖ ≤ 6 := by
    calc ‖1 + 4 * vv ζ x + vv ζ x ^ 2‖ ≤ ‖(1 : ℂ)‖ + ‖4 * vv ζ x‖ + ‖vv ζ x ^ 2‖ :=
          norm_add₃_le
      _ = 1 + 4 * Real.exp (-x) + Real.exp (-x) ^ 2 := by
          rw [norm_one, norm_mul, norm_pow, norm_vv hζ]; norm_num
      _ ≤ 6 := by nlinarith
  have hhalf : 0 < ‖1 - ζ‖ / 2 := half_pos hδ
  have hden : (‖1 - ζ‖ / 2) ^ 4 ≤ ‖1 - vv ζ x‖ ^ 4 :=
    pow_le_pow_left₀ hhalf.le (half_le_norm_one_sub hζ hx) 4
  have hnum' : Real.exp (-x) * ‖1 + 4 * vv ζ x + vv ζ x ^ 2‖ ≤ 6 * Real.exp (-x) := by
    have := mul_le_mul_of_nonneg_left hnum hr0.le
    linarith
  exact div_le_div₀ (mul_nonneg (by norm_num) hr0.le) hnum' (pow_pos hhalf 4) hden

lemma continuousOn_of_hasDerivAt {F F' : ℝ → ℂ} {a : ℝ}
    (h : ∀ x, a ≤ x → HasDerivAt F (F' x) x) : ContinuousOn F (Ici a) :=
  fun x hx => (h x hx).continuousAt.continuousWithinAt

lemma continuousOn_R4 (hζ : ‖ζ‖ = 1) (hζ1 : ζ ≠ 1) : ContinuousOn (R4 ζ) (Ici 0) := by
  have hv := continuous_vv ζ
  have h1 : Continuous fun x : ℝ => vv ζ x * (1 + 4 * vv ζ x + vv ζ x ^ 2) := by fun_prop
  have h2 : Continuous fun x : ℝ => (1 - vv ζ x) ^ 4 := by fun_prop
  exact h1.continuousOn.div h2.continuousOn
    fun x hx => pow_ne_zero 4 (one_sub_vv_ne_zero hζ hζ1 hx)

/-! ### Functions with exponential decay -/

/-- The consequences of a bound `‖G x‖ ≤ C e^{-x}` on `[a, ∞)` used below. -/
lemma expDecay {G : ℝ → ℂ} {C a : ℝ} (ha : 0 ≤ a) (hG : ContinuousOn G (Ici a))
    (hb : ∀ x, a ≤ x → ‖G x‖ ≤ C * Real.exp (-x)) :
    IntegrableOn G (Ioi a) ∧ (∫ x in Ioi a, ‖G x‖) ≤ C * Real.exp (-a) ∧
      Tendsto G atTop (𝓝 0) ∧ ∀ h : ℝ, 0 < h → Summable fun j : ℕ => G (a + j * h) := by
  have hC : 0 ≤ C := by
    have := (norm_nonneg _).trans (hb a le_rfl)
    exact nonneg_of_mul_nonneg_left this (Real.exp_pos _)
  have hexp : IntegrableOn (fun x : ℝ => C * Real.exp (-x)) (Ioi a) := by
    have h1 : IntegrableOn (fun x : ℝ => Real.exp (-1 * x)) (Ioi a) :=
      exp_neg_integrableOn_Ioi a one_pos
    have h2 : (fun x : ℝ => C * Real.exp (-x)) = fun x => C * Real.exp (-1 * x) := by
      funext x; rw [neg_one_mul]
    rw [h2]
    exact Integrable.const_mul h1 C
  have hmeas : AEStronglyMeasurable G (volume.restrict (Ioi a)) :=
    (hG.mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi
  have hae : ∀ᵐ x ∂(volume.restrict (Ioi a)), ‖G x‖ ≤ C * Real.exp (-x) :=
    (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun x hx => hb x (le_of_lt hx))
  have hint : IntegrableOn G (Ioi a) := Integrable.mono' hexp hmeas hae
  refine ⟨hint, ?_, ?_, ?_⟩
  · calc (∫ x in Ioi a, ‖G x‖) ≤ ∫ x in Ioi a, C * Real.exp (-x) :=
          integral_mono_of_nonneg (Eventually.of_forall fun x => norm_nonneg _) hexp hae
      _ = C * Real.exp (-a) := by rw [integral_const_mul, integral_exp_neg_Ioi]
  · refine squeeze_zero_norm' (a := fun x => C * Real.exp (-x)) ?_ ?_
    · filter_upwards [eventually_ge_atTop a] with x hx using hb x hx
    · simpa using Real.tendsto_exp_neg_atTop_nhds_zero.const_mul C
  · intro h hh
    have hr0 : 0 < Real.exp (-h) := Real.exp_pos _
    have hr1 : Real.exp (-h) < 1 := by
      calc Real.exp (-h) < Real.exp 0 := Real.exp_lt_exp.2 (by linarith)
        _ = 1 := Real.exp_zero
    have hgeo := (summable_geometric_of_lt_one hr0.le hr1).mul_left C
    refine Summable.of_norm_bounded hgeo fun j => ?_
    have hj : a ≤ a + j * h := by have : (0 : ℝ) ≤ j * h := by positivity
                                  linarith
    refine (hb _ hj).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ hC
    rw [← Real.exp_natCast_mul]
    exact Real.exp_le_exp.2 (by linarith)

/-! ### The sum of `R₂` over a progression -/

/-- `v/(1 - v)` at `x` differs from `ζ/(1 - ζ)` by at most `x/(2 δ²)`, `δ = |1 - ζ|/2`. -/
lemma norm_neg_R1_sub_le (hζ : ‖ζ‖ = 1) (hζ1 : ζ ≠ 1) {x : ℝ} (hx : 0 ≤ x) :
    ‖-R1 ζ x - ζ / (1 - ζ)‖ ≤ x / (2 * (‖1 - ζ‖ / 2) ^ 2) := by
  have hne := one_sub_vv_ne_zero hζ hζ1 hx
  have hne1 : (1 - ζ) ≠ 0 := sub_ne_zero.2 (Ne.symm hζ1)
  have heq : -R1 ζ x - ζ / (1 - ζ) = (vv ζ x - ζ) / ((1 - vv ζ x) * (1 - ζ)) := by
    unfold R1
    field_simp
    ring
  rw [heq, norm_div, norm_mul, norm_sub_rev, norm_sub_vv hζ hx]
  have hδ := norm_one_sub_pos hζ1
  have h1 : 1 - Real.exp (-x) ≤ x := by linarith [Real.one_sub_le_exp_neg x]
  have h2 := half_le_norm_one_sub hζ hx
  have hden : 2 * (‖1 - ζ‖ / 2) ^ 2 ≤ ‖1 - vv ζ x‖ * ‖1 - ζ‖ := by nlinarith
  exact div_le_div₀ hx h1 (by positivity) hden

lemma norm_ofReal_inv {h : ℝ} (hh : 0 < h) : ‖(1 / (h : ℂ))‖ = 1 / h := by
  rw [norm_div, norm_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hh]

lemma norm_ofReal_half {h : ℝ} (hh : 0 < h) : ‖((h : ℂ) / 2)‖ = h / 2 := by
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hh]
  norm_num

/-- **The sum of `R₂` over a progression**:
`∑_j R₂(a + j h) = (ζ/(1 - ζ))/h + O(1)`. -/
theorem sum_R2 (hζ : ‖ζ‖ = 1) (hζ1 : ζ ≠ 1) {a h : ℝ} (ha : 0 ≤ a) (hh : 0 < h) (hah : a ≤ h) :
    ‖∑' j : ℕ, R2 ζ (a + j * h) - ζ / (1 - ζ) / h‖ ≤
      1 / (‖1 - ζ‖ / 2) ^ 2 + h / (‖1 - ζ‖ / 2) ^ 4 := by
  have hδ : 0 < ‖1 - ζ‖ / 2 := half_pos (norm_one_sub_pos hζ1)
  obtain ⟨P, hPdef⟩ : ∃ P : ℝ, P = 1 / (‖1 - ζ‖ / 2) ^ 2 := ⟨_, rfl⟩
  obtain ⟨Q, hQdef⟩ : ∃ Q : ℝ, Q = 1 / (‖1 - ζ‖ / 2) ^ 4 := ⟨_, rfl⟩
  have hP : 0 < P := by rw [hPdef]; positivity
  have hQ : 0 < Q := by rw [hQdef]; positivity
  have hsub : Ici a ⊆ Ici (0 : ℝ) := Ici_subset_Ici.2 ha
  have hc4 : ContinuousOn (R4 ζ) (Ici a) := (continuousOn_R4 hζ hζ1).mono hsub
  have hc2 : ContinuousOn (R2 ζ) (Ici a) :=
    continuousOn_of_hasDerivAt fun x hx => hasDerivAt_R2 hζ hζ1 (ha.trans hx)
  have hc1 : ContinuousOn (R1 ζ) (Ici a) :=
    continuousOn_of_hasDerivAt fun x hx => hasDerivAt_R1 hζ hζ1 (ha.trans hx)
  have hb1 : ∀ x, a ≤ x → ‖R1 ζ x‖ ≤ (1 / (‖1 - ζ‖ / 2)) * Real.exp (-x) := fun x hx => by
    have := norm_R1_le hζ hζ1 (ha.trans hx)
    rwa [div_eq_inv_mul, ← one_div] at this
  have hb2 : ∀ x, a ≤ x → ‖R2 ζ x‖ ≤ P * Real.exp (-x) := fun x hx => by
    have := norm_R2_le hζ hζ1 (ha.trans hx)
    rwa [div_eq_inv_mul, ← one_div, ← hPdef] at this
  have hb4 : ∀ x, a ≤ x → ‖R4 ζ x‖ ≤ (6 * Q) * Real.exp (-x) := fun x hx => by
    have := norm_R4_le hζ hζ1 (ha.trans hx)
    rw [hQdef]
    calc ‖R4 ζ x‖ ≤ 6 * Real.exp (-x) / (‖1 - ζ‖ / 2) ^ 4 := this
      _ = 6 * (1 / (‖1 - ζ‖ / 2) ^ 4) * Real.exp (-x) := by ring
  obtain ⟨-, -, hlim1, -⟩ := expDecay ha hc1 hb1
  obtain ⟨hint2, -, hlim2, hsum2⟩ := expDecay ha hc2 hb2
  obtain ⟨hint4, hI4, -, -⟩ := expDecay ha hc4 hb4
  have hEM := euler_maclaurin_bound hh (fun x hx => hasDerivAt_R2 hζ hζ1 (ha.trans hx))
    (fun x hx => hasDerivAt_R3 hζ hζ1 (ha.trans hx)) hc4 hint2 hint4 (hsum2 h hh) hlim2
  have hint : ∫ x in Ioi a, R2 ζ x = 0 - R1 ζ a :=
    integral_Ioi_of_hasDerivAt_of_tendsto'
      (fun x hx => hasDerivAt_R1 hζ hζ1 (ha.trans hx)) hint2 hlim1
  rw [hint] at hEM
  generalize (∑' j : ℕ, R2 ζ (a + j * h)) = S at hEM ⊢
  have hI4' : (∫ x in Ioi a, ‖R4 ζ x‖) ≤ 6 * Q := by
    have := exp_neg_le_one ha
    nlinarith
  have hE1 : ‖(h : ℂ) * S - (0 - R1 ζ a) - h / 2 * R2 ζ a‖ ≤
      h ^ 2 / 8 * (6 * Q) :=
    hEM.trans (mul_le_mul_of_nonneg_left hI4' (by positivity))
  have hE2 : ‖-R1 ζ a - ζ / (1 - ζ)‖ ≤ a * P / 2 := by
    have := norm_neg_R1_sub_le hζ hζ1 ha
    rw [hPdef]
    calc _ ≤ a / (2 * (‖1 - ζ‖ / 2) ^ 2) := this
      _ = a * (1 / (‖1 - ζ‖ / 2) ^ 2) / 2 := by ring
  have hE3 : ‖(h : ℂ) / 2 * R2 ζ a‖ ≤ h / 2 * P := by
    rw [norm_mul, norm_ofReal_half hh]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have := hb2 a le_rfl
    have h1 := exp_neg_le_one ha
    nlinarith
  have hhc : (h : ℂ) ≠ 0 := by exact_mod_cast hh.ne'
  have e : S - ζ / (1 - ζ) / h = (1 / (h : ℂ)) *
      (((h : ℂ) * S - (0 - R1 ζ a) - h / 2 * R2 ζ a) +
        (-R1 ζ a - ζ / (1 - ζ)) + (h : ℂ) / 2 * R2 ζ a) := by
    field_simp
    ring
  rw [e, norm_mul, norm_ofReal_inv hh, ← hPdef]
  have hsum3 := (norm_add₃_le (a := (h : ℂ) * S - (0 - R1 ζ a) -
    h / 2 * R2 ζ a) (b := -R1 ζ a - ζ / (1 - ζ)) (c := (h : ℂ) / 2 * R2 ζ a))
  have hB : ‖((h : ℂ) * S - (0 - R1 ζ a) - h / 2 * R2 ζ a) +
      (-R1 ζ a - ζ / (1 - ζ)) + (h : ℂ) / 2 * R2 ζ a‖ ≤ h * (P + h * Q) := by
    have h1 : 0 ≤ (h - a) * P := mul_nonneg (by linarith) hP.le
    have h2 : 0 ≤ h ^ 2 * Q := by positivity
    nlinarith
  have hfin : 1 / h * (h * (P + h * Q)) = P + h / (‖1 - ζ‖ / 2) ^ 4 := by
    rw [hQdef]
    field_simp
  calc 1 / h * ‖_‖ ≤ 1 / h * (h * (P + h * Q)) :=
        mul_le_mul_of_nonneg_left hB (by positivity)
    _ = P + h / (‖1 - ζ‖ / 2) ^ 4 := hfin

/-! ### The sum of `R₀` over a progression -/

/-- `Li₂(ζ) = ∫_0^∞ -log (1 - ζ e^{-x}) dx`. -/
noncomputable def li2 (ζ : ℂ) : ℂ := ∫ x in Ioi (0 : ℝ), R0 ζ x

lemma exists_R0_bound (hζ : ‖ζ‖ = 1) (hζ1 : ζ ≠ 1) :
    ∃ C : ℝ, ∀ x, 0 ≤ x → ‖R0 ζ x‖ ≤ C * Real.exp (-x) := by
  have hcont : ContinuousOn (R0 ζ) (Icc 0 1) :=
    (continuousOn_of_hasDerivAt fun x hx => hasDerivAt_R0 hζ hζ1 hx).mono Icc_subset_Ici_self
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
  refine ⟨|M| * Real.exp 1 + 3 / 2, fun x hx => ?_⟩
  have hexp : 0 < Real.exp (-x) := Real.exp_pos _
  rcases le_total x 1 with h1 | h1
  · have hMx := hM x ⟨hx, h1⟩
    have h2 : 1 ≤ Real.exp 1 * Real.exp (-x) := by
      rw [← Real.exp_add]
      have : (0 : ℝ) ≤ 1 + -x := by linarith
      calc (1 : ℝ) = Real.exp 0 := Real.exp_zero.symm
        _ ≤ Real.exp (1 + -x) := Real.exp_le_exp.2 this
    have h3 : ‖R0 ζ x‖ ≤ |M| := hMx.trans (le_abs_self M)
    have h4 : |M| ≤ |M| * (Real.exp 1 * Real.exp (-x)) := le_mul_of_one_le_right (abs_nonneg _) h2
    nlinarith
  · have hv : ‖-vv ζ x‖ ≤ 1 / 2 := by
      rw [norm_neg, norm_vv hζ]
      have h2 : Real.exp (-x) ≤ Real.exp (-1) := Real.exp_le_exp.2 (by linarith)
      have h3 : Real.exp (-1) ≤ 1 / 2 := by
        rw [Real.exp_neg, one_div]
        have := Real.add_one_le_exp 1
        exact inv_anti₀ (by norm_num) (by linarith)
      linarith
    have := Complex.norm_log_one_add_half_le_self hv
    rw [norm_neg, norm_vv hζ, ← sub_eq_add_neg] at this
    unfold R0
    rw [norm_neg]
    have h5 : 0 ≤ |M| * Real.exp 1 * Real.exp (-x) := by positivity
    linarith

lemma norm_R0_sub_le (hζ : ‖ζ‖ = 1) (hζ1 : ζ ≠ 1) {x : ℝ} (hx : 0 ≤ x) :
    ‖R0 ζ x - R0 ζ 0‖ ≤ 1 / (‖1 - ζ‖ / 2) * x := by
  have hδ : 0 < ‖1 - ζ‖ / 2 := half_pos (norm_one_sub_pos hζ1)
  have h := norm_image_sub_le_of_norm_deriv_le_segment' (f := R0 ζ) (f' := R1 ζ) (a := 0) (b := x)
    (C := 1 / (‖1 - ζ‖ / 2))
    (fun y hy => (hasDerivAt_R0 hζ hζ1 hy.1).hasDerivWithinAt)
    (fun y hy => by
      have h1 := norm_R1_le hζ hζ1 hy.1
      have h2 := exp_neg_le_one hy.1
      calc ‖R1 ζ y‖ ≤ Real.exp (-y) / (‖1 - ζ‖ / 2) := h1
        _ ≤ 1 / (‖1 - ζ‖ / 2) := div_le_div_of_nonneg_right h2 hδ.le)
    x ⟨hx, le_rfl⟩
  simpa using h

/-- **The sum of `R₀` over a progression**:
`∑_j R₀(a + j h) = Li₂(ζ)/h + (1/2 - a/h) R₀(0) + O(h)`. -/
theorem sum_R0 (hζ : ‖ζ‖ = 1) (hζ1 : ζ ≠ 1) {a h : ℝ} (ha : 0 ≤ a) (hh : 0 < h) (hah : a ≤ h) :
    ‖∑' j : ℕ, R0 ζ (a + j * h) - li2 ζ / h - (1 / 2 - a / h) * R0 ζ 0‖ ≤
      h * (1 / (8 * (‖1 - ζ‖ / 2) ^ 2) + 3 / (2 * (‖1 - ζ‖ / 2))) := by
  have hδ : 0 < ‖1 - ζ‖ / 2 := half_pos (norm_one_sub_pos hζ1)
  obtain ⟨P, hPdef⟩ : ∃ P : ℝ, P = 1 / (‖1 - ζ‖ / 2) ^ 2 := ⟨_, rfl⟩
  obtain ⟨D, hDdef⟩ : ∃ D : ℝ, D = 1 / (‖1 - ζ‖ / 2) := ⟨_, rfl⟩
  have hP : 0 < P := by rw [hPdef]; positivity
  have hD : 0 < D := by rw [hDdef]; positivity
  obtain ⟨C0, hC0⟩ := exists_R0_bound hζ hζ1
  have hc2 : ContinuousOn (R2 ζ) (Ici a) :=
    continuousOn_of_hasDerivAt fun x hx => hasDerivAt_R2 hζ hζ1 (ha.trans hx)
  have hc0 : ContinuousOn (R0 ζ) (Ici a) :=
    continuousOn_of_hasDerivAt fun x hx => hasDerivAt_R0 hζ hζ1 (ha.trans hx)
  have hc00 : ContinuousOn (R0 ζ) (Ici 0) :=
    continuousOn_of_hasDerivAt fun x hx => hasDerivAt_R0 hζ hζ1 hx
  have hb2 : ∀ x, a ≤ x → ‖R2 ζ x‖ ≤ P * Real.exp (-x) := fun x hx => by
    have := norm_R2_le hζ hζ1 (ha.trans hx)
    rwa [div_eq_inv_mul, ← one_div, ← hPdef] at this
  obtain ⟨hint0, -, hlim0, hsum0⟩ := expDecay ha hc0 fun x hx => hC0 x (ha.trans hx)
  obtain ⟨hint00, -, -, -⟩ := expDecay le_rfl hc00 fun x hx => hC0 x hx
  obtain ⟨hint2, hI2, -, -⟩ := expDecay ha hc2 hb2
  have hEM := euler_maclaurin_bound hh (fun x hx => hasDerivAt_R0 hζ hζ1 (ha.trans hx))
    (fun x hx => hasDerivAt_R1 hζ hζ1 (ha.trans hx)) hc2 hint0 hint2 (hsum0 h hh) hlim0
  generalize (∑' j : ℕ, R0 ζ (a + j * h)) = S at hEM ⊢
  have hI2' : (∫ x in Ioi a, ‖R2 ζ x‖) ≤ P := by
    have := exp_neg_le_one ha
    nlinarith
  have hE1 : ‖(h : ℂ) * S - (∫ x in Ioi a, R0 ζ x) - h / 2 * R0 ζ a‖ ≤
      h ^ 2 / 8 * P :=
    hEM.trans (mul_le_mul_of_nonneg_left hI2' (by positivity))
  have hsplit : (∫ x in (0 : ℝ)..a, R0 ζ x) + ∫ x in Ioi a, R0 ζ x = li2 ζ :=
    intervalIntegral.integral_interval_add_Ioi hint00 hint0
  have hE2 : ‖(∫ x in (0 : ℝ)..a, R0 ζ x) - a * R0 ζ 0‖ ≤ a * D * a := by
    have hii : IntervalIntegrable (R0 ζ) volume 0 a := by
      apply ContinuousOn.intervalIntegrable
      rw [uIcc_of_le ha]
      exact hc00.mono Icc_subset_Ici_self
    have h1 : (∫ x in (0 : ℝ)..a, R0 ζ x) - a * R0 ζ 0 = ∫ x in (0 : ℝ)..a, (R0 ζ x - R0 ζ 0) := by
      rw [intervalIntegral.integral_sub hii intervalIntegrable_const,
        intervalIntegral.integral_const]
      simp
    rw [h1]
    have h2 := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := a)
      (C := D * a) (f := fun x => R0 ζ x - R0 ζ 0) (fun x hx => by
        rw [uIoc_of_le ha] at hx
        have := norm_R0_sub_le hζ hζ1 hx.1.le
        rw [← hDdef] at this
        exact this.trans (mul_le_mul_of_nonneg_left hx.2 hD.le))
    rw [sub_zero, abs_of_nonneg ha] at h2
    linarith
  have hE3 : ‖(h : ℂ) / 2 * (R0 ζ a - R0 ζ 0)‖ ≤ h / 2 * (D * a) := by
    rw [norm_mul, norm_ofReal_half hh]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have := norm_R0_sub_le hζ hζ1 ha
    rwa [← hDdef] at this
  have hhc : (h : ℂ) ≠ 0 := by exact_mod_cast hh.ne'
  have e : S - li2 ζ / h - (1 / 2 - a / h) * R0 ζ 0 = (1 / (h : ℂ)) *
      (((h : ℂ) * S - (∫ x in Ioi a, R0 ζ x) - h / 2 * R0 ζ a) -
        ((∫ x in (0 : ℝ)..a, R0 ζ x) - a * R0 ζ 0) + (h : ℂ) / 2 * (R0 ζ a - R0 ζ 0)) := by
    rw [← hsplit]
    field_simp
    ring
  rw [e, norm_mul, norm_ofReal_inv hh]
  have hB : ‖((h : ℂ) * S - (∫ x in Ioi a, R0 ζ x) - h / 2 * R0 ζ a) -
      ((∫ x in (0 : ℝ)..a, R0 ζ x) - a * R0 ζ 0) + (h : ℂ) / 2 * (R0 ζ a - R0 ζ 0)‖ ≤
      h * (h * (P / 8 + 3 * D / 2)) := by
    have hn := norm_add_le (((h : ℂ) * S - (∫ x in Ioi a, R0 ζ x) -
      h / 2 * R0 ζ a) - ((∫ x in (0 : ℝ)..a, R0 ζ x) - a * R0 ζ 0))
      ((h : ℂ) / 2 * (R0 ζ a - R0 ζ 0))
    have hn2 := norm_sub_le ((h : ℂ) * S - (∫ x in Ioi a, R0 ζ x) -
      h / 2 * R0 ζ a) ((∫ x in (0 : ℝ)..a, R0 ζ x) - a * R0 ζ 0)
    have h1 : a * D * a ≤ h * D * h := by
      have : a * a ≤ h * h := mul_self_le_mul_self ha hah
      nlinarith
    have h2 : h / 2 * (D * a) ≤ h / 2 * (D * h) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hah hD.le) (by positivity)
    nlinarith
  have hfin : 1 / h * (h * (h * (P / 8 + 3 * D / 2))) =
      h * (1 / (8 * (‖1 - ζ‖ / 2) ^ 2) + 3 / (2 * (‖1 - ζ‖ / 2))) := by
    rw [hPdef, hDdef]
    field_simp
  calc 1 / h * ‖_‖ ≤ 1 / h * (h * (h * (P / 8 + 3 * D / 2))) :=
        mul_le_mul_of_nonneg_left hB (by positivity)
    _ = _ := hfin

end Lambert

end RationalBilliards
