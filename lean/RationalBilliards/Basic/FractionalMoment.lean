/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

/-!
# Fractional moments from exponential tails

This file proves the general probabilistic step in the proof of the prefix estimate
(Lemma 5.8 of the paper).  Let `Δ_l ≥ 0` (`l < j`) be random variables on a probability space with

* an exponential tail: `μ {Δ_l > K e^{-al}} ≤ K e^{-bl}`, and
* a crude moment bound: `∫ Δ_l^{p₀} ≤ K e^{Al}`.

Then for a suitable `p ∈ (0, 1]`, `p < p₀`, depending only on `A`, `b`, `p₀`, the `p`-th moment of
`∑_{l<j} Δ_l` is bounded by a constant independent of `j`, of the probability space and of the
`Δ_l` (`exists_fractional_moment`).

The proof follows the paper.  On the good event `{Δ_l ≤ K e^{-al}}` the `p`-th moment is at most
`K e^{-apl}`.  On the bad event Hölder's inequality with exponents `p₀/p` and its conjugate bounds
it by `(K e^{Al})^r (K e^{-bl})^{1-r} = K e^{(Ar - b(1-r)) l}` with `r = p/p₀`, and `p` is chosen
so that `Ar - b(1-r) ≤ -b/2`.  Subadditivity of `x ↦ x^p` (`p ≤ 1`) and summation of two geometric
series finish the proof.  The explicit version is `lintegral_sum_rpow_le_of_tail`.

`measure_gt_le_of_fractional_moment` is Markov's inequality in the form used afterwards.
-/

open MeasureTheory
open scoped ENNReal

namespace RationalBilliards

/-- The choice of the exponent: `p = min (min 1 (p₀/2)) (p₀ θ)` with `θ = b / (2 (A + b))`
satisfies `0 < p ≤ 1`, `p < p₀` and `A r - b (1 - r) ≤ -b/2` for `r = p / p₀`. -/
private lemma exponent_choice {A b p₀ : ℝ} (hb : 0 < b) (hA : 0 ≤ A) (hp₀ : 0 < p₀) :
    0 < min (min 1 (p₀ / 2)) (p₀ * (b / (2 * (A + b)))) ∧
      min (min 1 (p₀ / 2)) (p₀ * (b / (2 * (A + b)))) ≤ 1 ∧
      min (min 1 (p₀ / 2)) (p₀ * (b / (2 * (A + b)))) < p₀ ∧
      A * (min (min 1 (p₀ / 2)) (p₀ * (b / (2 * (A + b)))) / p₀) -
        b * (1 - min (min 1 (p₀ / 2)) (p₀ * (b / (2 * (A + b)))) / p₀) ≤ -(b / 2) := by
  obtain ⟨p, hpdef⟩ : ∃ p, p = min (min 1 (p₀ / 2)) (p₀ * (b / (2 * (A + b)))) := ⟨_, rfl⟩
  rw [← hpdef]
  have hAb : 0 < A + b := by linarith
  have hθ : 0 < b / (2 * (A + b)) := by positivity
  have hp : 0 < p := by
    rw [hpdef]
    exact lt_min (lt_min one_pos (by positivity)) (by positivity)
  have hp1 : p ≤ 1 := by
    rw [hpdef]
    exact (min_le_left _ _).trans (min_le_left _ _)
  have hpp : p < p₀ := by
    rw [hpdef]
    exact lt_of_le_of_lt ((min_le_left _ _).trans (min_le_right _ _)) (by linarith)
  refine ⟨hp, hp1, hpp, ?_⟩
  have hr : p / p₀ ≤ b / (2 * (A + b)) := by
    rw [div_le_iff₀ hp₀, mul_comm, hpdef]
    exact min_le_right _ _
  have h1 : (A + b) * (p / p₀) ≤ (A + b) * (b / (2 * (A + b))) :=
    mul_le_mul_of_nonneg_left hr hAb.le
  have h2 : (A + b) * (b / (2 * (A + b))) = b / 2 := by
    field_simp
  linarith

/-- A partial sum of a geometric series with ratio `e^{-c}`, `c > 0`. -/
private lemma sum_exp_le {K c : ℝ} (hK : 0 ≤ K) (hc : 0 < c) (j : ℕ) :
    ∑ l ∈ Finset.range j, K * Real.exp (-c * l) ≤ K / (1 - Real.exp (-c)) := by
  have h0 : 0 ≤ Real.exp (-c) := (Real.exp_pos _).le
  have h1 : Real.exp (-c) < 1 := by
    rw [Real.exp_lt_one_iff]
    linarith
  have hgeom : ∑ l ∈ Finset.range j, Real.exp (-c) ^ l ≤ (1 - Real.exp (-c))⁻¹ :=
    sum_le_hasSum (Finset.range j) (fun i _ => pow_nonneg h0 i) (hasSum_geometric_of_lt_one h0 h1)
  have hterm : ∀ l : ℕ, K * Real.exp (-c * l) = K * Real.exp (-c) ^ l := by
    intro l
    rw [mul_comm (-c) (l : ℝ), Real.exp_natCast_mul]
  simp_rw [hterm]
  rw [← Finset.mul_sum, div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_left hgeom hK

/-- **The `p`-th moment of one term.**  If `f ≥ 0` has the tail bound
`μ {f > K e^{-al}} ≤ K e^{-bl}` and the moment bound `∫ f^{p₀} ≤ K e^{Al}`, and `0 < p ≤ 1`,
`p < p₀` satisfy `A r - b (1 - r) ≤ -b/2` with `r = p / p₀`, then
`∫ f^p ≤ K e^{-apl} + K e^{-(b/2) l}`.  The first term bounds the contribution of the good event
`{f ≤ K e^{-al}}`, the second one (by Hölder's inequality) that of the bad event. -/
theorem lintegral_rpow_le_of_tail {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {K a b A p₀ p : ℝ} (hK : 1 ≤ K) (hp : 0 < p) (hp1 : p ≤ 1)
    (hpp : p < p₀) (hexp : A * (p / p₀) - b * (1 - p / p₀) ≤ -(b / 2))
    {f : Ω → ℝ≥0∞} (hf : Measurable f) (l : ℕ)
    (htail : μ {ω | ENNReal.ofReal (K * Real.exp (-a * l)) < f ω} ≤
      ENNReal.ofReal (K * Real.exp (-b * l)))
    (hmom : ∫⁻ ω, f ω ^ p₀ ∂μ ≤ ENNReal.ofReal (K * Real.exp (A * l))) :
    ∫⁻ ω, f ω ^ p ∂μ ≤ ENNReal.ofReal (K * Real.exp (-(a * p) * l)) +
      ENNReal.ofReal (K * Real.exp (-(b / 2) * l)) := by
  have hp₀ : 0 < p₀ := hp.trans hpp
  have hK0 : 0 < K := by linarith
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = K * Real.exp (-a * l) := ⟨_, rfl⟩
  rw [← hc] at htail
  have hc0 : 0 < c := by
    rw [hc]
    positivity
  obtain ⟨B, hB⟩ : ∃ B : Set Ω, B = {ω | ENNReal.ofReal c < f ω} := ⟨_, rfl⟩
  rw [← hB] at htail
  have hBm : MeasurableSet B := by
    rw [hB]
    exact measurableSet_lt measurable_const hf
  rw [← lintegral_add_compl (fun ω => f ω ^ p) hBm.compl, compl_compl]
  refine add_le_add ?_ ?_
  · -- the good event
    calc ∫⁻ ω in Bᶜ, f ω ^ p ∂μ ≤ ∫⁻ _ω in Bᶜ, ENNReal.ofReal c ^ p ∂μ := by
          refine setLIntegral_mono measurable_const fun ω hω => ?_
          have hω' : ¬ ENNReal.ofReal c < f ω := by
            intro h
            exact hω (by rw [hB]; exact h)
          exact ENNReal.rpow_le_rpow (not_lt.1 hω') hp.le
      _ ≤ ENNReal.ofReal c ^ p := by
          rw [setLIntegral_const]
          calc ENNReal.ofReal c ^ p * μ Bᶜ ≤ ENNReal.ofReal c ^ p * 1 := by
                gcongr
                exact prob_le_one
            _ = ENNReal.ofReal c ^ p := mul_one _
      _ = ENNReal.ofReal (c ^ p) := ENNReal.ofReal_rpow_of_pos hc0
      _ ≤ ENNReal.ofReal (K * Real.exp (-(a * p) * l)) := by
          refine ENNReal.ofReal_le_ofReal ?_
          rw [hc, Real.mul_rpow hK0.le (Real.exp_pos _).le, ← Real.exp_mul]
          have h1 : K ^ p ≤ K := by
            simpa using Real.rpow_le_rpow_of_exponent_le hK hp1
          have h2 : -a * l * p = -(a * p) * l := by ring
          rw [h2]
          exact mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
  · -- the bad event: Hölder's inequality
    obtain ⟨r, hr⟩ : ∃ r : ℝ, r = p / p₀ := ⟨_, rfl⟩
    rw [← hr] at hexp
    have hr0 : 0 < r := by
      rw [hr]
      exact div_pos hp hp₀
    have hr1 : r < 1 := by
      rw [hr]
      exact (div_lt_one hp₀).2 hpp
    have hconj : (1 / r).HolderConjugate (1 / (1 - r)) := by
      rw [Real.holderConjugate_iff]
      refine ⟨?_, by simp⟩
      rw [lt_div_iff₀ hr0]
      linarith
    have hH := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hconj (hf.pow_const p).aemeasurable
      ((measurable_const (a := (1 : ℝ≥0∞))).indicator hBm).aemeasurable
    have e1 : ∫⁻ ω in B, f ω ^ p ∂μ =
        ∫⁻ ω, ((fun ω => f ω ^ p) * B.indicator (fun _ => (1 : ℝ≥0∞))) ω ∂μ := by
      rw [← lintegral_indicator hBm]
      refine lintegral_congr fun ω => ?_
      by_cases h : ω ∈ B <;> simp [h]
    have e2 : ∫⁻ ω, (f ω ^ p) ^ (1 / r) ∂μ = ∫⁻ ω, f ω ^ p₀ ∂μ := by
      refine lintegral_congr fun ω => ?_
      rw [← ENNReal.rpow_mul]
      congr 1
      rw [hr]
      field_simp
    have e3 : ∫⁻ ω, B.indicator (fun _ => (1 : ℝ≥0∞)) ω ^ (1 / (1 - r)) ∂μ = μ B := by
      rw [← lintegral_indicator_one hBm]
      refine lintegral_congr fun ω => ?_
      by_cases h : ω ∈ B
      · simp [h]
      · simp [h, hr1]
    rw [e1]
    refine hH.trans ?_
    rw [e2, e3, one_div_one_div, one_div_one_div]
    have h1r : 0 < 1 - r := by linarith
    calc (∫⁻ ω, f ω ^ p₀ ∂μ) ^ r * μ B ^ (1 - r)
        ≤ ENNReal.ofReal (K * Real.exp (A * l)) ^ r *
            ENNReal.ofReal (K * Real.exp (-b * l)) ^ (1 - r) :=
          mul_le_mul' (ENNReal.rpow_le_rpow hmom hr0.le) (ENNReal.rpow_le_rpow htail h1r.le)
      _ = ENNReal.ofReal ((K * Real.exp (A * l)) ^ r * (K * Real.exp (-b * l)) ^ (1 - r)) := by
          rw [ENNReal.ofReal_rpow_of_pos (by positivity),
            ENNReal.ofReal_rpow_of_pos (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      _ ≤ ENNReal.ofReal (K * Real.exp (-(b / 2) * l)) := by
          refine ENNReal.ofReal_le_ofReal ?_
          rw [Real.mul_rpow hK0.le (Real.exp_pos _).le, Real.mul_rpow hK0.le (Real.exp_pos _).le,
            ← Real.exp_mul, ← Real.exp_mul]
          have hKK : K ^ r * K ^ (1 - r) = K := by
            rw [← Real.rpow_add hK0]
            simp
          have heq : K ^ r * Real.exp (A * l * r) * (K ^ (1 - r) * Real.exp (-b * l * (1 - r))) =
              K * Real.exp ((A * r - b * (1 - r)) * l) := by
            rw [mul_mul_mul_comm, hKK, ← Real.exp_add]
            congr 2
            ring
          rw [heq]
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hK0.le
          have hl : (0 : ℝ) ≤ l := Nat.cast_nonneg l
          nlinarith

/-- **Explicit fractional moment bound.**  If `0 < p ≤ 1`, `p < p₀` and
`A r - b (1 - r) ≤ -b/2` with `r = p / p₀`, then under the tail and moment hypotheses of
`exists_fractional_moment` one has
`∫ (∑_{l<j} Δ_l)^p ≤ K / (1 - e^{-ap}) + K / (1 - e^{-b/2})`. -/
theorem lintegral_sum_rpow_le_of_tail {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {K a b A p₀ p : ℝ} (hK : 1 ≤ K) (ha : 0 < a) (hb : 0 < b)
    (hp : 0 < p) (hp1 : p ≤ 1) (hpp : p < p₀)
    (hexp : A * (p / p₀) - b * (1 - p / p₀) ≤ -(b / 2)) (j : ℕ)
    (Δ : ℕ → Ω → ℝ≥0∞) (hΔ : ∀ l, Measurable (Δ l))
    (htail : ∀ l, l < j → μ {ω | ENNReal.ofReal (K * Real.exp (-a * l)) < Δ l ω} ≤
      ENNReal.ofReal (K * Real.exp (-b * l)))
    (hmom : ∀ l, l < j → ∫⁻ ω, Δ l ω ^ p₀ ∂μ ≤ ENNReal.ofReal (K * Real.exp (A * l))) :
    ∫⁻ ω, (∑ l ∈ Finset.range j, Δ l ω) ^ p ∂μ ≤
      ENNReal.ofReal (K / (1 - Real.exp (-(a * p))) + K / (1 - Real.exp (-(b / 2)))) := by
  have hK0 : 0 < K := by linarith
  calc ∫⁻ ω, (∑ l ∈ Finset.range j, Δ l ω) ^ p ∂μ
      ≤ ∫⁻ ω, ∑ l ∈ Finset.range j, Δ l ω ^ p ∂μ :=
        lintegral_mono fun ω => ENNReal.rpow_sum_le_sum_rpow _ _ hp hp1
    _ = ∑ l ∈ Finset.range j, ∫⁻ ω, Δ l ω ^ p ∂μ :=
        lintegral_finsetSum _ fun l _ => (hΔ l).pow_const p
    _ ≤ ∑ l ∈ Finset.range j, (ENNReal.ofReal (K * Real.exp (-(a * p) * l)) +
          ENNReal.ofReal (K * Real.exp (-(b / 2) * l))) := by
        refine Finset.sum_le_sum fun l hl => ?_
        have hl' : l < j := Finset.mem_range.1 hl
        exact lintegral_rpow_le_of_tail μ hK hp hp1 hpp hexp (hΔ l) l (htail l hl') (hmom l hl')
    _ = ENNReal.ofReal (∑ l ∈ Finset.range j, K * Real.exp (-(a * p) * l) +
          ∑ l ∈ Finset.range j, K * Real.exp (-(b / 2) * l)) := by
        rw [Finset.sum_add_distrib, ENNReal.ofReal_add
          (Finset.sum_nonneg fun l _ => by positivity)
          (Finset.sum_nonneg fun l _ => by positivity),
          ENNReal.ofReal_sum_of_nonneg fun l _ => by positivity,
          ENNReal.ofReal_sum_of_nonneg fun l _ => by positivity]
    _ ≤ ENNReal.ofReal (K / (1 - Real.exp (-(a * p))) + K / (1 - Real.exp (-(b / 2)))) :=
        ENNReal.ofReal_le_ofReal (add_le_add (sum_exp_le hK0.le (mul_pos ha hp) j)
          (sum_exp_le hK0.le (half_pos hb) j))

/-- **Fractional moments from exponential tails and a crude moment bound.**  Given constants
`K ≥ 1`, `a, b > 0`, `A ≥ 0`, `p₀ > 0` there are `p ∈ (0, 1]`, `p < p₀`, and `C` such that: for any
probability space and nonnegative measurable `Δ_l` (`l < j`) with
`μ {Δ_l > K e^{-al}} ≤ K e^{-bl}` and `∫ Δ_l^{p₀} ≤ K e^{Al}`, one has
`∫ (∑_{l<j} Δ_l)^p ≤ C`. -/
theorem exists_fractional_moment {K a b A p₀ : ℝ} (hK : 1 ≤ K) (ha : 0 < a) (hb : 0 < b)
    (hA : 0 ≤ A) (hp₀ : 0 < p₀) :
    ∃ p C : ℝ, 0 < p ∧ p ≤ 1 ∧ p < p₀ ∧ 0 ≤ C ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (j : ℕ)
        (Δ : ℕ → Ω → ℝ≥0∞), (∀ l, Measurable (Δ l)) →
        (∀ l, l < j → μ {ω | ENNReal.ofReal (K * Real.exp (-a * l)) < Δ l ω} ≤
          ENNReal.ofReal (K * Real.exp (-b * l))) →
        (∀ l, l < j → ∫⁻ ω, Δ l ω ^ p₀ ∂μ ≤ ENNReal.ofReal (K * Real.exp (A * l))) →
        ∫⁻ ω, (∑ l ∈ Finset.range j, Δ l ω) ^ p ∂μ ≤ ENNReal.ofReal C := by
  obtain ⟨hp, hp1, hpp, hexp⟩ := exponent_choice hb hA hp₀
  obtain ⟨p, hpdef⟩ : ∃ p, p = min (min 1 (p₀ / 2)) (p₀ * (b / (2 * (A + b)))) := ⟨_, rfl⟩
  rw [← hpdef] at hp hp1 hpp hexp
  have hK0 : 0 < K := by linarith
  have hpos : ∀ {c : ℝ}, 0 < c → 0 ≤ K / (1 - Real.exp (-c)) := by
    intro c hc
    have : Real.exp (-c) < 1 := by
      rw [Real.exp_lt_one_iff]
      linarith
    exact div_nonneg hK0.le (by linarith)
  refine ⟨p, K / (1 - Real.exp (-(a * p))) + K / (1 - Real.exp (-(b / 2))), hp, hp1, hpp,
    add_nonneg (hpos (mul_pos ha hp)) (hpos (half_pos hb)), ?_⟩
  intro Ω _ μ _ j Δ hΔ htail hmom
  exact lintegral_sum_rpow_le_of_tail μ hK ha hb hp hp1 hpp hexp j Δ hΔ htail hmom

/-- Markov's inequality in the form used after the moment bound: if `∫ f^p ≤ C` then
`μ {f > t} ≤ C / t^p`. -/
theorem measure_gt_le_of_fractional_moment {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {f : Ω → ℝ≥0∞} (hf : Measurable f) {p C : ℝ} (hp : 0 < p)
    (hmom : ∫⁻ ω, f ω ^ p ∂μ ≤ ENNReal.ofReal C) {t : ℝ} (ht : 0 < t) :
    μ {ω | ENNReal.ofReal t < f ω} ≤ ENNReal.ofReal (C / t ^ p) := by
  have htp : 0 < t ^ p := Real.rpow_pos_of_pos ht p
  have hε0 : ENNReal.ofReal (t ^ p) ≠ 0 := by
    rw [Ne, ENNReal.ofReal_eq_zero, not_le]
    exact htp
  have hsub : {ω | ENNReal.ofReal t < f ω} ⊆ {ω | ENNReal.ofReal (t ^ p) ≤ f ω ^ p} := by
    intro ω hω
    have hω' : ENNReal.ofReal t < f ω := hω
    have : ENNReal.ofReal t ^ p ≤ f ω ^ p := ENNReal.rpow_le_rpow hω'.le hp.le
    rw [ENNReal.ofReal_rpow_of_pos ht] at this
    exact this
  calc μ {ω | ENNReal.ofReal t < f ω} ≤ μ {ω | ENNReal.ofReal (t ^ p) ≤ f ω ^ p} :=
        measure_mono hsub
    _ ≤ (∫⁻ ω, f ω ^ p ∂μ) / ENNReal.ofReal (t ^ p) :=
        meas_ge_le_lintegral_div (hf.pow_const p).aemeasurable hε0 ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal C / ENNReal.ofReal (t ^ p) := ENNReal.div_le_div_right hmom _
    _ = ENNReal.ofReal (C / t ^ p) := (ENNReal.ofReal_div_of_pos htp).symm

end RationalBilliards
