/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec02_Criterion.CircleMeasure
import RationalBilliards.Sec03_Simplicity.Basic
import RationalBilliards.Sec04_Walks.WalkBasic

/-!
# Stationary measures of the bounded walk are invariant under `U` and `a_1`

The bounded walk on a space `Z` with an action of `SL(2, ℝ)` makes the steps
`z ↦ a_1 u_s z`, where `s` is uniformly distributed on `[-2, 2]` (`unifStep`).  This file
proves that a probability measure `ν` on `Z` which is stationary for this walk is invariant
under the unipotent group `u_t` and under `a_1` (`stationary_invariant`).

The idea is that the product of the first `j` steps is `a_j u_{R_j}` (`stepProd_eq`), where
`R_j = s_0 + e^{-2} s_1 + ⋯ + e^{-2(j-1)} s_{j-1}` (`shearSum`) is a sum of independent terms
whose first term is uniform on `[-2, 2]`.  Hence

* the law of `R_j` has density at most `1/4` (`lintegral_shearSum_le`), equal to `1/4` on
  `[-1, 1]` (`lintegral_shearSum_eq`);
* translating `R_j` by `η` changes its law by at most `|η| / 4` in total variation
  (`abs_shearSum_translate_le`).

Since `u_t a_j u_R = a_j u_{R + e^{-2j} t}`, the measures `ν = ∫ (a_j u_{R_j})_* ν` and
`(u_t)_* ν` differ by at most `e^{-2j} |t| / 4` on every set, for every `j`; so they are equal.
Invariance under `a_1` then follows from stationarity.
-/

open MeasureTheory Filter Topology
open scoped ENNReal MatrixGroups

namespace RationalBilliards

/-! ### The steps of the walk -/

/-- the uniform probability measure on `[-2, 2]` -/
noncomputable def unifStep : Measure ℝ := (4 : ℝ≥0∞)⁻¹ • (volume.restrict (Set.Icc (-2 : ℝ) 2))

instance : IsProbabilityMeasure unifStep := by
  refine ⟨?_⟩
  have h4 : ENNReal.ofReal (2 - (-2)) = 4 := by
    rw [show (2 : ℝ) - (-2) = 4 by norm_num]
    simp
  rw [unifStep, smul_apply, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter,
    Real.volume_Icc, h4, smul_eq_mul]
  exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)

/-- `unifStep` is carried by `[-2, 2]`. -/
lemma ae_unifStep_mem : ∀ᵐ a ∂unifStep, a ∈ Set.Icc (-2 : ℝ) 2 :=
  Measure.ae_smul_measure (ae_restrict_mem measurableSet_Icc) _

/-- the shear after `j` steps: `R_j = s_0 + e^{-2} s_1 + ⋯ + e^{-2(j-1)} s_{j-1}` -/
noncomputable def shearSum (j : ℕ) (s : ℕ → ℝ) : ℝ :=
  ∑ i ∈ Finset.range j, Real.exp (-2 * i) * s i

/-- the product of the first `j` steps of the walk; the step `s 0` is made first -/
noncomputable def stepProd : ℕ → (ℕ → ℝ) → SL(2, ℝ)
  | 0, _ => 1
  | j + 1, s => SL2.aSL 1 * SL2.uSL (s j) * stepProd j s

lemma shearSum_succ (j : ℕ) (s : ℕ → ℝ) :
    shearSum (j + 1) s = shearSum j s + Real.exp (-2 * j) * s j :=
  Finset.sum_range_succ _ j

/-- `u_s a_t = a_t u_{e^{-2t} s}` -/
lemma SL2.uSL_mul_aSL (s t : ℝ) :
    SL2.uSL s * SL2.aSL t = SL2.aSL t * SL2.uSL (Real.exp (-2 * t) * s) := by
  rw [SL2.aSL_mul_uSL_comm, ← mul_assoc, ← Real.exp_add]
  have h : 2 * t + -2 * t = 0 := by ring
  rw [h, Real.exp_zero, one_mul]

/-- the product of the first `j` steps is `a_j u_{R_j}` -/
theorem stepProd_eq (j : ℕ) (s : ℕ → ℝ) :
    stepProd j s = SL2.aSL j * SL2.uSL (shearSum j s) := by
  induction j with
  | zero => simp [stepProd, shearSum, SL2.aSL_zero, SL2.uSL_zero]
  | succ j ih =>
    rw [stepProd, ih, mul_assoc, ← mul_assoc (SL2.uSL (s j)), SL2.uSL_mul_aSL, mul_assoc,
      SL2.uSL_mul, ← mul_assoc, SL2.aSL_mul, shearSum_succ, add_comm (Real.exp _ * _),
      Nat.cast_succ, add_comm (1 : ℝ)]

/-- the product of `j + 1` steps, in terms of the first step and the `j` later ones -/
lemma stepProd_consSeq (j : ℕ) (a : ℝ) (s : ℕ → ℝ) :
    stepProd (j + 1) (consSeq a s) = stepProd j s * (SL2.aSL 1 * SL2.uSL a) := by
  induction j with
  | zero => simp [stepProd]
  | succ j ih => rw [stepProd, ih, consSeq_succ, ← mul_assoc, ← stepProd]

lemma measurable_shearSum (j : ℕ) : Measurable (shearSum j) :=
  Finset.measurable_sum _ fun i _ => (measurable_pi_apply i).const_mul _

/-- `R_{j+1}` in terms of the first step and the later ones -/
lemma shearSum_consSeq (j : ℕ) (a : ℝ) (s : ℕ → ℝ) :
    shearSum (j + 1) (consSeq a s) = a + Real.exp (-2) * shearSum j s := by
  rw [shearSum, Finset.sum_range_succ', shearSum, Finset.mul_sum, add_comm]
  congr 1
  · simp
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [consSeq_succ, ← mul_assoc, ← Real.exp_add]
    congr 2
    push_cast
    ring

/-! ### The shear is bounded -/

private lemma exp_neg_two_le : Real.exp (-2) ≤ 1 / 4 := by
  have h1 : (2 : ℝ) ≤ Real.exp 1 := by
    have := Real.add_one_le_exp 1
    linarith
  have h2 : (4 : ℝ) ≤ Real.exp 2 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
    nlinarith
  rw [Real.exp_neg, one_div]
  exact inv_anti₀ (by norm_num) h2

private lemma exp_neg_two_mul_le (i : ℕ) : Real.exp (-2 * i) ≤ (1 / 2) ^ i := by
  rw [mul_comm, Real.exp_natCast_mul]
  exact pow_le_pow_left₀ (Real.exp_pos _).le (exp_neg_two_le.trans (by norm_num)) i

private lemma abs_shearSum_le (j : ℕ) {s : ℕ → ℝ} (hs : ∀ i, |s i| ≤ 2) :
    |shearSum j s| ≤ 4 * (1 - (1 / 2) ^ j) := by
  induction j with
  | zero => simp [shearSum]
  | succ j ih =>
    rw [shearSum_succ]
    have h1 : |Real.exp (-2 * j) * s j| ≤ (1 / 2) ^ j * 2 := by
      rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul (exp_neg_two_mul_le j) (hs j) (abs_nonneg _) (by positivity)
    calc |shearSum j s + Real.exp (-2 * j) * s j|
        ≤ |shearSum j s| + |Real.exp (-2 * j) * s j| := abs_add_le _ _
      _ ≤ 4 * (1 - (1 / 2) ^ j) + (1 / 2) ^ j * 2 := add_le_add ih h1
      _ = 4 * (1 - (1 / 2) ^ (j + 1)) := by ring

/-- almost every sequence of steps has all its terms in `[-2, 2]` -/
private lemma ae_forall_abs_le :
    ∀ᵐ s ∂(Measure.infinitePi fun _ : ℕ => unifStep), ∀ i, |s i| ≤ 2 := by
  rw [ae_all_iff]
  intro i
  have h := ae_unifStep_mem
  rw [← Measure.infinitePi_map_eval (fun _ : ℕ => unifStep) i] at h
  have hm : AEMeasurable (fun s : ℕ → ℝ => s i) (Measure.infinitePi fun _ : ℕ => unifStep) :=
    (measurable_pi_apply i).aemeasurable
  have h' := (ae_map_iff hm (p := fun a : ℝ => a ∈ Set.Icc (-2 : ℝ) 2) measurableSet_Icc).1 h
  filter_upwards [h'] with s hs
  exact abs_le.2 hs

private lemma ae_abs_exp_mul_shearSum_le (j : ℕ) :
    ∀ᵐ s ∂(Measure.infinitePi fun _ : ℕ => unifStep), |Real.exp (-2) * shearSum j s| ≤ 1 := by
  filter_upwards [ae_forall_abs_le] with s hs
  have h1 := abs_shearSum_le j hs
  have h2 : (0 : ℝ) ≤ (1 / 2) ^ j := by positivity
  rw [abs_mul, abs_of_pos (Real.exp_pos _)]
  calc Real.exp (-2) * |shearSum j s| ≤ 1 / 4 * 4 :=
        mul_le_mul exp_neg_two_le (h1.trans (by linarith)) (abs_nonneg _) (by norm_num)
    _ = 1 := by norm_num

/-! ### The law of the shear -/

/-- one step, translated by `r`, is uniform on `[-2 + r, 2 + r]` -/
private lemma lintegral_unifStep_add (r : ℝ) {F : ℝ → ℝ≥0∞} :
    ∫⁻ a, F (a + r) ∂unifStep = (4 : ℝ≥0∞)⁻¹ * ∫⁻ x in Set.Icc (-2 + r) (2 + r), F x := by
  rw [unifStep, lintegral_smul_measure, smul_eq_mul, ← lintegral_indicator measurableSet_Icc,
    ← lintegral_indicator measurableSet_Icc,
    ← lintegral_add_right_eq_self (fun x => (Set.Icc (-2 + r) (2 + r)).indicator F x) r]
  congr 1
  refine lintegral_congr fun a => ?_
  by_cases ha : a ∈ Set.Icc (-2 : ℝ) 2
  · have ha' : a + r ∈ Set.Icc (-2 + r) (2 + r) := ⟨by linarith [ha.1], by linarith [ha.2]⟩
    rw [Set.indicator_of_mem ha, Set.indicator_of_mem ha']
  · have ha' : a + r ∉ Set.Icc (-2 + r) (2 + r) := fun h =>
      ha ⟨by linarith [h.1], by linarith [h.2]⟩
    rw [Set.indicator_of_notMem ha, Set.indicator_of_notMem ha']

/-- the law of `R_{j+1}`, by integrating over the first step first -/
private lemma lintegral_shearSum_succ (j : ℕ) {F : ℝ → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ s, F (shearSum (j + 1) s) ∂(Measure.infinitePi fun _ : ℕ => unifStep) =
      ∫⁻ s, ∫⁻ a, F (a + Real.exp (-2) * shearSum j s) ∂unifStep
        ∂(Measure.infinitePi fun _ : ℕ => unifStep) := by
  have hG : Measurable fun s : ℕ → ℝ => F (shearSum (j + 1) s) :=
    hF.comp (measurable_shearSum _)
  conv_lhs => rw [← map_consSeq_infinitePi unifStep]
  rw [lintegral_map hG measurable_consSeq,
    lintegral_prod_symm (fun p : ℝ × (ℕ → ℝ) => F (shearSum (j + 1) (consSeq p.1 p.2)))
      (hG.comp measurable_consSeq).aemeasurable]
  simp only [shearSum_consSeq]

/-- the law of `R_j` (`j ≥ 1`) has density at most `1/4` -/
theorem lintegral_shearSum_le (j : ℕ) (hj : 1 ≤ j) {F : ℝ → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ s, F (shearSum j s) ∂(Measure.infinitePi fun _ : ℕ => unifStep) ≤
      (4 : ℝ≥0∞)⁻¹ * ∫⁻ x, F x := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hj
  rw [lintegral_shearSum_succ j hF]
  calc ∫⁻ s, ∫⁻ a, F (a + Real.exp (-2) * shearSum j s) ∂unifStep
        ∂(Measure.infinitePi fun _ : ℕ => unifStep)
      ≤ ∫⁻ _s, ((4 : ℝ≥0∞)⁻¹ * ∫⁻ x, F x) ∂(Measure.infinitePi fun _ : ℕ => unifStep) := by
        refine lintegral_mono fun s => ?_
        rw [lintegral_unifStep_add]
        gcongr
        exact Measure.restrict_le_self
    _ = (4 : ℝ≥0∞)⁻¹ * ∫⁻ x, F x := by simp

/-- … and equal to `1/4` on `[-1, 1]` -/
theorem lintegral_shearSum_eq (j : ℕ) (hj : 1 ≤ j) {F : ℝ → ℝ≥0∞} (hF : Measurable F)
    (hsupp : ∀ x, x ∉ Set.Icc (-1 : ℝ) 1 → F x = 0) :
    ∫⁻ s, F (shearSum j s) ∂(Measure.infinitePi fun _ : ℕ => unifStep) =
      (4 : ℝ≥0∞)⁻¹ * ∫⁻ x, F x := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hj
  rw [lintegral_shearSum_succ j hF]
  calc ∫⁻ s, ∫⁻ a, F (a + Real.exp (-2) * shearSum j s) ∂unifStep
        ∂(Measure.infinitePi fun _ : ℕ => unifStep)
      = ∫⁻ _s, ((4 : ℝ≥0∞)⁻¹ * ∫⁻ x, F x) ∂(Measure.infinitePi fun _ : ℕ => unifStep) := by
        refine lintegral_congr_ae ?_
        filter_upwards [ae_abs_exp_mul_shearSum_le j] with s hs
        rw [lintegral_unifStep_add, ← lintegral_indicator measurableSet_Icc]
        congr 2
        funext x
        by_cases hx : x ∈ Set.Icc (-2 + Real.exp (-2) * shearSum j s)
            (2 + Real.exp (-2) * shearSum j s)
        · rw [Set.indicator_of_mem hx]
        · rw [Set.indicator_of_notMem hx]
          refine (hsupp x fun hx1 => hx ?_).symm
          have := abs_le.1 hs
          exact ⟨by linarith [hx1.1], by linarith [hx1.2]⟩
    _ = (4 : ℝ≥0∞)⁻¹ * ∫⁻ x, F x := by simp

/-! ### Translating the shear -/

section Translate

variable {F : ℝ → ℝ}

/-- measurable functions with values in `[0, 1]` are interval integrable -/
private lemma intervalIntegrable_of_mem_Icc (hF : Measurable F)
    (hF01 : ∀ x, 0 ≤ F x ∧ F x ≤ 1) (a b : ℝ) : IntervalIntegrable F volume a b := by
  rw [intervalIntegrable_iff]
  refine Measure.integrableOn_of_bounded (M := 1) measure_Ioc_lt_top.ne
    hF.aestronglyMeasurable (ae_of_all _ fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (hF01 x).1]
  exact (hF01 x).2

/-- the integral of a function with values in `[0, 1]` over the interval from `a` to `a + η`
lies between `0` and `η` -/
private lemma integral_shift_mem (hF01 : ∀ x, 0 ≤ F x ∧ F x ≤ 1) (a η : ℝ) :
    min 0 η ≤ ∫ x in a..a + η, F x ∧ ∫ x in a..a + η, F x ≤ max 0 η := by
  have hnorm : ∀ u v : ℝ, |∫ x in u..v, F x| ≤ |v - u| := fun u v => by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := u) (b := v) (C := 1)
      (f := F) (fun x _ => by rw [Real.norm_eq_abs, abs_of_nonneg (hF01 x).1]; exact (hF01 x).2)
    rwa [one_mul, Real.norm_eq_abs] at h
  rcases le_total 0 η with h | h
  · have h1 : 0 ≤ ∫ x in a..a + η, F x :=
      intervalIntegral.integral_nonneg (by linarith) fun u _ => (hF01 u).1
    have h2 := hnorm a (a + η)
    rw [abs_of_nonneg h1, add_sub_cancel_left, abs_of_nonneg h] at h2
    rw [min_eq_left h, max_eq_right h]
    exact ⟨h1, h2⟩
  · have h1 : 0 ≤ ∫ x in a + η..a, F x :=
      intervalIntegral.integral_nonneg (by linarith) fun u _ => (hF01 u).1
    have h2 := hnorm (a + η) a
    rw [abs_of_nonneg h1, sub_add_cancel_left, abs_neg, abs_of_nonpos h] at h2
    rw [intervalIntegral.integral_symm, min_eq_right h, max_eq_left h]
    constructor <;> linarith

/-- one step, translated by `r`, is uniform on `[-2 + r, 2 + r]` (Bochner integral) -/
private lemma integral_unifStep_add (r : ℝ) :
    ∫ a, F (a + r) ∂unifStep = 4⁻¹ * ∫ x in (-2 + r)..(2 + r), F x := by
  rw [unifStep, integral_smul_measure, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num),
    intervalIntegral.integral_comp_add_right (fun x => F x) r, smul_eq_mul]
  simp

/-- translating one step by `η` changes its law by at most `|η| / 4` -/
private lemma abs_integral_unifStep_translate_le (hF : Measurable F)
    (hF01 : ∀ x, 0 ≤ F x ∧ F x ≤ 1) (r η : ℝ) :
    |∫ a, F (a + r + η) ∂unifStep - ∫ a, F (a + r) ∂unifStep| ≤ |η| / 4 := by
  have hint := intervalIntegrable_of_mem_Icc hF hF01
  simp only [add_assoc]
  rw [integral_unifStep_add, integral_unifStep_add, ← mul_sub,
    intervalIntegral.integral_interval_sub_interval_comm (hint _ _) (hint _ _) (hint _ _)]
  have e1 : -2 + (r + η) = -2 + r + η := by ring
  have e2 : 2 + (r + η) = 2 + r + η := by ring
  rw [e1, e2, intervalIntegral.integral_symm (-2 + r), intervalIntegral.integral_symm (2 + r)]
  have h1 := integral_shift_mem hF01 (-2 + r) η
  have h2 := integral_shift_mem hF01 (2 + r) η
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4⁻¹)]
  have h3 : |(-∫ x in (-2 + r)..(-2 + r + η), F x) - -∫ x in (2 + r)..(2 + r + η), F x| ≤
      |η| := by
    rw [abs_le]
    rcases le_total 0 η with h | h
    · rw [min_eq_left h, max_eq_right h] at h1 h2
      rw [abs_of_nonneg h]
      constructor <;> linarith
    · rw [min_eq_right h, max_eq_left h] at h1 h2
      rw [abs_of_nonpos h]
      constructor <;> linarith
  linarith

/-- the law of `R_{j+1}`, by integrating over the first step first (Bochner integral) -/
private lemma integral_shearSum_succ (j : ℕ) (hF : Measurable F)
    (hF01 : ∀ x, 0 ≤ F x ∧ F x ≤ 1) :
    Integrable (fun s : ℕ → ℝ => ∫ a, F (a + Real.exp (-2) * shearSum j s) ∂unifStep)
        (Measure.infinitePi fun _ : ℕ => unifStep) ∧
      ∫ s, F (shearSum (j + 1) s) ∂(Measure.infinitePi fun _ : ℕ => unifStep) =
        ∫ s, ∫ a, F (a + Real.exp (-2) * shearSum j s) ∂unifStep
          ∂(Measure.infinitePi fun _ : ℕ => unifStep) := by
  have hm : Measurable fun s : ℕ → ℝ => F (shearSum (j + 1) s) :=
    hF.comp (measurable_shearSum _)
  have hint : Integrable (fun p : ℝ × (ℕ → ℝ) => F (shearSum (j + 1) (consSeq p.1 p.2)))
      (unifStep.prod (Measure.infinitePi fun _ : ℕ => unifStep)) :=
    Integrable.of_mem_Icc 0 1 (hm.comp measurable_consSeq).aemeasurable
      (ae_of_all _ fun p => hF01 _)
  have h2 := integral_prod_symm _ hint
  have h1 := hint.integral_prod_right
  simp only [shearSum_consSeq] at h1
  refine ⟨h1, ?_⟩
  conv_lhs => rw [← map_consSeq_infinitePi unifStep]
  rw [integral_map measurable_consSeq.aemeasurable hm.aestronglyMeasurable, h2]
  simp only [shearSum_consSeq]

/-- translation changes the law of `R_j` by at most `|η|/4` in total variation -/
theorem abs_shearSum_translate_le (j : ℕ) (hj : 1 ≤ j) (η : ℝ) {F : ℝ → ℝ} (hF : Measurable F)
    (hF01 : ∀ x, 0 ≤ F x ∧ F x ≤ 1) :
    |∫ s, F (shearSum j s + η) ∂(Measure.infinitePi fun _ : ℕ => unifStep) -
      ∫ s, F (shearSum j s) ∂(Measure.infinitePi fun _ : ℕ => unifStep)| ≤ |η| / 4 := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hj
  have hF' : Measurable fun x => F (x + η) := hF.comp (measurable_id.add_const η)
  obtain ⟨hi1, he1⟩ := integral_shearSum_succ j hF' (fun x => hF01 _)
  obtain ⟨hi2, he2⟩ := integral_shearSum_succ j hF hF01
  rw [he1, he2, ← integral_sub hi1 hi2]
  have h := norm_integral_le_of_norm_le_const
    (μ := Measure.infinitePi fun _ : ℕ => unifStep) (C := |η| / 4)
    (f := fun s : ℕ → ℝ => ∫ a, F (a + Real.exp (-2) * shearSum j s + η) ∂unifStep -
      ∫ a, F (a + Real.exp (-2) * shearSum j s) ∂unifStep)
    (ae_of_all _ fun s => abs_integral_unifStep_translate_le hF hF01 _ η)
  simpa using h

/-- translation changes the law of `R_j` by at most `|η|/4` on every measurable set -/
lemma measure_shearSum_translate_le (j : ℕ) (hj : 1 ≤ j) (η : ℝ) {B : Set ℝ}
    (hB : MeasurableSet B) :
    (Measure.infinitePi fun _ : ℕ => unifStep) ((fun s => shearSum j s + η) ⁻¹' B) ≤
      (Measure.infinitePi fun _ : ℕ => unifStep) (shearSum j ⁻¹' B) +
        ENNReal.ofReal (|η| / 4) := by
  have h01 : ∀ x, 0 ≤ B.indicator (1 : ℝ → ℝ) x ∧ B.indicator (1 : ℝ → ℝ) x ≤ 1 := fun x => by
    by_cases hx : x ∈ B <;> simp [hx]
  have h := abs_shearSum_translate_le j hj η (F := B.indicator 1)
    (measurable_one.indicator hB) h01
  have hp1 : MeasurableSet ((fun s => shearSum j s + η) ⁻¹' B) :=
    ((measurable_shearSum j).add_const η) hB
  have hp2 : MeasurableSet (shearSum j ⁻¹' B) := measurable_shearSum j hB
  have e1 : ∫ s, B.indicator (1 : ℝ → ℝ) (shearSum j s + η)
      ∂(Measure.infinitePi fun _ : ℕ => unifStep) =
        (Measure.infinitePi fun _ : ℕ => unifStep).real ((fun s => shearSum j s + η) ⁻¹' B) :=
    integral_indicator_one hp1
  have e2 : ∫ s, B.indicator (1 : ℝ → ℝ) (shearSum j s)
      ∂(Measure.infinitePi fun _ : ℕ => unifStep) =
        (Measure.infinitePi fun _ : ℕ => unifStep).real (shearSum j ⁻¹' B) :=
    integral_indicator_one hp2
  rw [e1, e2] at h
  have h' := (abs_le.1 h).2
  simp only [Measure.real] at h'
  rw [← ENNReal.ofReal_toReal (measure_ne_top _ ((fun s => shearSum j s + η) ⁻¹' B)),
    ← ENNReal.ofReal_toReal (measure_ne_top _ (shearSum j ⁻¹' B)),
    ← ENNReal.ofReal_add ENNReal.toReal_nonneg (by positivity)]
  exact ENNReal.ofReal_le_ofReal (by linarith)

end Translate

/-! ### Stationary measures -/

/-- `u_t a_j u_{R_j} = a_j u_{R_j + e^{-2j} t}` -/
private lemma uSL_smul_stepProd_smul {Z : Type*} [MulAction SL(2, ℝ) Z] (t : ℝ) (j : ℕ)
    (s : ℕ → ℝ) (z : Z) :
    SL2.uSL t • stepProd j s • z =
      (SL2.aSL j * SL2.uSL (shearSum j s + Real.exp (-2 * j) * t)) • z := by
  rw [stepProd_eq, ← mul_smul, ← mul_assoc, SL2.uSL_mul_aSL, mul_assoc, SL2.uSL_mul, add_comm]

section Stationary

variable {Z : Type*} [MeasurableSpace Z] [MulAction SL(2, ℝ) Z]

private lemma lintegral_indicator_one_comp {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] (μ : Measure α) {g : α → β} (hg : Measurable g) {U : Set β}
    (hU : MeasurableSet U) : ∫⁻ a, U.indicator 1 (g a) ∂μ = μ (g ⁻¹' U) :=
  lintegral_indicator_one (hg hU)

private lemma measurable_step (hmeas : ∀ g : SL(2, ℝ), Measurable fun z : Z => g • z)
    (hmeas_u : Measurable fun p : ℝ × Z => SL2.uSL p.1 • p.2) :
    Measurable fun p : ℝ × Z => (SL2.aSL 1 * SL2.uSL p.1) • p.2 := by
  simp only [mul_smul]
  exact (hmeas _).comp hmeas_u

private lemma measurable_aSL_uSL_smul (hmeas : ∀ g : SL(2, ℝ), Measurable fun z : Z => g • z)
    (hmeas_u : Measurable fun p : ℝ × Z => SL2.uSL p.1 • p.2) (t : ℝ) :
    Measurable fun p : ℝ × Z => (SL2.aSL t * SL2.uSL p.1) • p.2 := by
  simp only [mul_smul]
  exact (hmeas _).comp hmeas_u

private lemma measurable_stepProd_smul
    (hmeas : ∀ g : SL(2, ℝ), Measurable fun z : Z => g • z)
    (hmeas_u : Measurable fun p : ℝ × Z => SL2.uSL p.1 • p.2) (j : ℕ) :
    Measurable fun p : (ℕ → ℝ) × Z => stepProd j p.1 • p.2 := by
  simp only [stepProd_eq]
  have h : Measurable fun p : (ℕ → ℝ) × Z => (shearSum j p.1, p.2) :=
    ((measurable_shearSum j).comp measurable_fst).prodMk measurable_snd
  have h2 := (measurable_aSL_uSL_smul hmeas hmeas_u j).comp h
  simp only [Function.comp_def] at h2
  exact h2

private lemma measurable_stepProd_smul_left
    (hmeas : ∀ g : SL(2, ℝ), Measurable fun z : Z => g • z)
    (hmeas_u : Measurable fun p : ℝ × Z => SL2.uSL p.1 • p.2) (j : ℕ) (z : Z) :
    Measurable fun s : ℕ → ℝ => stepProd j s • z := by
  have h : Measurable fun s : ℕ → ℝ => (s, z) := measurable_id.prodMk measurable_const
  have h2 := (measurable_stepProd_smul hmeas hmeas_u j).comp h
  simp only [Function.comp_def] at h2
  exact h2

variable (hmeas : ∀ g : SL(2, ℝ), Measurable fun z : Z => g • z)
  (hmeas_u : Measurable fun p : ℝ × Z => SL2.uSL p.1 • p.2)
  (ν : Measure Z) [IsProbabilityMeasure ν]
  (hstat : (unifStep.prod ν).map (fun p : ℝ × Z => (SL2.aSL 1 * SL2.uSL p.1) • p.2) = ν)

include hmeas hmeas_u hstat

/-- a stationary measure is stationary for the walk after `j` steps -/
private lemma lintegral_stepProd (j : ℕ) {h : Z → ℝ≥0∞} (hh : Measurable h) :
    ∫⁻ z, ∫⁻ s, h (stepProd j s • z) ∂(Measure.infinitePi fun _ : ℕ => unifStep) ∂ν =
      ∫⁻ z, h z ∂ν := by
  induction j with
  | zero => simp [stepProd]
  | succ j ih =>
    have hT := measurable_step hmeas hmeas_u
    have hΦ : Measurable fun p : (ℕ → ℝ) × Z => h (stepProd j p.1 • p.2) :=
      hh.comp (measurable_stepProd_smul hmeas hmeas_u j)
    have hH : Measurable fun y : Z =>
        ∫⁻ s, h (stepProd j s • y) ∂(Measure.infinitePi fun _ : ℕ => unifStep) :=
      hΦ.lintegral_prod_left'
    have hz : ∀ z : Z,
        ∫⁻ s, h (stepProd (j + 1) s • z) ∂(Measure.infinitePi fun _ : ℕ => unifStep) =
          ∫⁻ a, ∫⁻ s, h (stepProd j s • (SL2.aSL 1 * SL2.uSL a) • z)
            ∂(Measure.infinitePi fun _ : ℕ => unifStep) ∂unifStep := by
      intro z
      have hm : Measurable fun s : ℕ → ℝ => h (stepProd (j + 1) s • z) :=
        hh.comp (measurable_stepProd_smul_left hmeas hmeas_u (j + 1) z)
      conv_lhs => rw [← map_consSeq_infinitePi unifStep]
      rw [lintegral_map hm measurable_consSeq,
        lintegral_prod (fun p : ℝ × (ℕ → ℝ) => h (stepProd (j + 1) (consSeq p.1 p.2) • z))
          (hm.comp measurable_consSeq).aemeasurable]
      refine lintegral_congr fun a => lintegral_congr fun s => ?_
      rw [stepProd_consSeq, mul_smul]
    calc ∫⁻ z, ∫⁻ s, h (stepProd (j + 1) s • z) ∂(Measure.infinitePi fun _ : ℕ => unifStep) ∂ν
        = ∫⁻ z, ∫⁻ a, ∫⁻ s, h (stepProd j s • (SL2.aSL 1 * SL2.uSL a) • z)
            ∂(Measure.infinitePi fun _ : ℕ => unifStep) ∂unifStep ∂ν :=
          lintegral_congr hz
      _ = ∫⁻ p, ∫⁻ s, h (stepProd j s • (SL2.aSL 1 * SL2.uSL p.1) • p.2)
            ∂(Measure.infinitePi fun _ : ℕ => unifStep) ∂(unifStep.prod ν) :=
          (lintegral_prod_symm _ (hH.comp hT).aemeasurable).symm
      _ = ∫⁻ y, ∫⁻ s, h (stepProd j s • y) ∂(Measure.infinitePi fun _ : ℕ => unifStep)
            ∂((unifStep.prod ν).map (fun p : ℝ × Z => (SL2.aSL 1 * SL2.uSL p.1) • p.2)) :=
          (lintegral_map hH hT).symm
      _ = ∫⁻ y, ∫⁻ s, h (stepProd j s • y) ∂(Measure.infinitePi fun _ : ℕ => unifStep) ∂ν := by
          rw [hstat]
      _ = ∫⁻ z, h z ∂ν := ih

/-- a stationary measure of a set, after `j` steps -/
private lemma lintegral_measure_stepProd (j : ℕ) {A : Set Z} (hA : MeasurableSet A) :
    ∫⁻ z, (Measure.infinitePi fun _ : ℕ => unifStep) ((fun s => stepProd j s • z) ⁻¹' A) ∂ν =
      ν A := by
  have h := lintegral_stepProd hmeas hmeas_u ν hstat j (measurable_one.indicator hA)
  rw [lintegral_indicator_one hA] at h
  rw [← h]
  refine lintegral_congr fun z => ?_
  exact (lintegral_indicator_one_comp _ (measurable_stepProd_smul_left hmeas hmeas_u j z)
    hA).symm

/-- the unipotent group does not increase a stationary measure -/
private lemma measure_uSL_preimage_le (t : ℝ) {A : Set Z} (hA : MeasurableSet A) :
    ν ((fun z => SL2.uSL t • z) ⁻¹' A) ≤ ν A := by
  have key : ∀ j : ℕ, 1 ≤ j → ν ((fun z => SL2.uSL t • z) ⁻¹' A) ≤
      ν A + ENNReal.ofReal (|Real.exp (-2 * j) * t| / 4) := by
    intro j hj
    have hA' : MeasurableSet ((fun z : Z => SL2.uSL t • z) ⁻¹' A) := hmeas _ hA
    have hB : ∀ z : Z, MeasurableSet {x : ℝ | (SL2.aSL j * SL2.uSL x) • z ∈ A} := fun z =>
      ((measurable_aSL_uSL_smul hmeas hmeas_u j).comp
        (measurable_id.prodMk measurable_const)) hA
    have e1 : ∀ z : Z, (fun s : ℕ → ℝ => stepProd j s • z) ⁻¹'
        ((fun z : Z => SL2.uSL t • z) ⁻¹' A) =
          (fun s => shearSum j s + Real.exp (-2 * j) * t) ⁻¹'
            {x : ℝ | (SL2.aSL j * SL2.uSL x) • z ∈ A} := fun z => by
      ext s
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, uSL_smul_stepProd_smul]
    have e2 : ∀ z : Z, (fun s : ℕ → ℝ => stepProd j s • z) ⁻¹' A =
        shearSum j ⁻¹' {x : ℝ | (SL2.aSL j * SL2.uSL x) • z ∈ A} := fun z => by
      ext s
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, stepProd_eq]
    calc ν ((fun z => SL2.uSL t • z) ⁻¹' A)
        = ∫⁻ z, (Measure.infinitePi fun _ : ℕ => unifStep)
            ((fun s => stepProd j s • z) ⁻¹' ((fun z : Z => SL2.uSL t • z) ⁻¹' A)) ∂ν :=
          (lintegral_measure_stepProd hmeas hmeas_u ν hstat j hA').symm
      _ ≤ ∫⁻ z, ((Measure.infinitePi fun _ : ℕ => unifStep)
            ((fun s => stepProd j s • z) ⁻¹' A) +
              ENNReal.ofReal (|Real.exp (-2 * j) * t| / 4)) ∂ν := by
          refine lintegral_mono fun z => ?_
          rw [e1 z, e2 z]
          exact measure_shearSum_translate_le j hj _ (hB z)
      _ = ν A + ENNReal.ofReal (|Real.exp (-2 * j) * t| / 4) := by
          rw [lintegral_add_right _ measurable_const,
            lintegral_measure_stepProd hmeas hmeas_u ν hstat j hA, lintegral_const, measure_univ,
            mul_one]
  have hlim : Tendsto (fun j : ℕ => ν A + ENNReal.ofReal (|Real.exp (-2 * j) * t| / 4)) atTop
      (𝓝 (ν A)) := by
    have h0 : Tendsto (fun j : ℕ => |Real.exp (-2 * j) * t| / 4) atTop (𝓝 0) := by
      have h1 : Tendsto (fun j : ℕ => Real.exp (-2) ^ j) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (Real.exp_pos _).le
          (by rw [Real.exp_lt_one_iff]; norm_num)
      have h2 := ((h1.mul_const t).abs).div_const 4
      simp only [zero_mul, abs_zero, zero_div] at h2
      refine h2.congr fun j => ?_
      rw [mul_comm (-2 : ℝ), Real.exp_natCast_mul]
    have h3 := (ENNReal.tendsto_ofReal h0).const_add (ν A)
    simpa using h3
  exact ge_of_tendsto hlim (eventually_atTop.2 ⟨1, key⟩)

end Stationary

/-- **Stationary measures of the bounded walk are invariant under `U` and under `a_1`.** -/
theorem stationary_invariant {Z : Type*} [MeasurableSpace Z] [MulAction SL(2, ℝ) Z]
    (hmeas : ∀ g : SL(2, ℝ), Measurable fun z : Z => g • z)
    (hmeas_u : Measurable fun p : ℝ × Z => SL2.uSL p.1 • p.2)
    (ν : Measure Z) [IsProbabilityMeasure ν]
    (hstat : (unifStep.prod ν).map (fun p : ℝ × Z => (SL2.aSL 1 * SL2.uSL p.1) • p.2) = ν) :
    (∀ t : ℝ, ν.map (fun z => SL2.uSL t • z) = ν) ∧ ν.map (fun z => SL2.aSL 1 • z) = ν := by
  have hU : ∀ t : ℝ, ν.map (fun z => SL2.uSL t • z) = ν := by
    intro t
    ext A hA
    rw [Measure.map_apply (hmeas _) hA]
    refine le_antisymm (measure_uSL_preimage_le hmeas hmeas_u ν hstat t hA) ?_
    have h := measure_uSL_preimage_le hmeas hmeas_u ν hstat (-t) (hmeas (SL2.uSL t) hA)
    have e : (fun z : Z => SL2.uSL (-t) • z) ⁻¹' ((fun z : Z => SL2.uSL t • z) ⁻¹' A) = A := by
      ext z
      simp only [Set.mem_preimage, ← mul_smul, SL2.uSL_mul]
      rw [add_neg_cancel, SL2.uSL_zero, one_smul]
    rwa [e] at h
  refine ⟨hU, ?_⟩
  ext A hA
  have hT := measurable_step hmeas hmeas_u
  have e0 : ν A =
      ((unifStep.prod ν).map (fun p : ℝ × Z => (SL2.aSL 1 * SL2.uSL p.1) • p.2)) A := by
    rw [hstat]
  have hb : ∀ b : ℝ,
      ν (Prod.mk b ⁻¹' ((fun p : ℝ × Z => (SL2.aSL 1 * SL2.uSL p.1) • p.2) ⁻¹' A)) =
        ν ((fun z => SL2.aSL 1 • z) ⁻¹' A) := by
    intro b
    have h : (ν.map (fun z => SL2.uSL b • z)) ((fun z => SL2.aSL 1 • z) ⁻¹' A) =
        ν ((fun z => SL2.aSL 1 • z) ⁻¹' A) := by rw [hU b]
    rw [Measure.map_apply (hmeas _) (hmeas _ hA)] at h
    rw [← h]
    congr 1
    ext z
    simp only [Set.mem_preimage, mul_smul]
  rw [Measure.map_apply (hmeas _) hA, e0, Measure.map_apply hT hA, Measure.prod_apply (hT hA)]
  simp only [hb, lintegral_const, measure_univ, mul_one]

end RationalBilliards
