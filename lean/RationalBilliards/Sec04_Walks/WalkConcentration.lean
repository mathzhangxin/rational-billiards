/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec04_Walks.WalkMartingale
import RationalBilliards.Sec04_Walks.WalkOccupation
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.MeasureTheory.Measure.Prokhorov

/-!
# Section 4.2: uniform exponential concentration of the additive functional

This file contains the large deviation argument behind the growth lemma (Lemma 4.2), for the
abstract walk of `WalkDefs`.

* `WalkSetup.exists_stationary_limit`: let `E k` be events for the walk started from admissible
  distributions `ν k`, of probability `π k` with `log (1 / π k) = o (N k)`.  The occupation
  measures of the first `N k` steps conditioned on `E k`,
  `ρ k = (π k N k)⁻¹ ∑_{j < N k} law (Z_j ; E k)`, have a limit point `ν'` which is a stationary
  probability measure, gives no mass to the sets `{f a = ∞}`, and such that the conditional
  means of `S_{N k} / N k` on `E k` come arbitrarily close to `∫ D₁ dν'`.
* `WalkSetup.concentration`: if all such stationary measures have mean increment `Λ`, the
  additive functional concentrates exponentially around `N Λ`, uniformly in `N` and in the
  admissible starting distribution.

The ingredients are the occupation estimate (`WalkSetup.occupation`), which gives tightness of
the measures `ρ k` (one of the height functions is proper) and the avoidance of the sets
`{f a = ∞}` (the height functions are lower semicontinuous), Prokhorov's theorem, and the
martingale estimate `WalkSetup.abs_setIntegral_centredSum_le`, which shows that on an event of
probability `π` the mean of a centred sum of `N` bounded terms is at most
`N (4 t c² + log (1 / π) / (N t))` for every `t > 0`; applied to `h ∘ T` it gives
stationarity of the limit and applied to `φ` it identifies the conditional mean.
-/

open MeasureTheory Filter Topology
open scoped ENNReal BoundedContinuousFunction

namespace RationalBilliards

namespace WalkSetup

variable {Z S ι : Type*} [MetricSpace Z] [SecondCountableTopology Z]
  [MeasurableSpace Z] [BorelSpace Z] [TopologicalSpace S] [SecondCountableTopology S]
  [MeasurableSpace S] [BorelSpace S] (W : WalkSetup Z S ι)

/-! ### The occupation measure of the walk on an event -/

/-- The occupation measure of the first `N` steps of the walk on the event `E`, normalized by
`P (E) N`: the measure `(P (E) N)⁻¹ ∑_{j<N} law (Z_j ; E)`. -/
noncomputable def occMeasure (ν : Measure Z) (E : Set ((ℕ → S) × Z)) (N : ℕ) : Measure Z :=
  ((W.law ν) E * N)⁻¹ •
    ∑ j ∈ Finset.range N, ((W.law ν).restrict E).map fun p => walk W.T j p.1 p.2

lemma occMeasure_apply (ν : Measure Z) (E : Set ((ℕ → S) × Z)) (N : ℕ) {A : Set Z}
    (hA : MeasurableSet A) :
    W.occMeasure ν E N A = ((W.law ν) E * N)⁻¹ *
      ∑ j ∈ Finset.range N, (W.law ν).restrict E ((fun p => walk W.T j p.1 p.2) ⁻¹' A) := by
  unfold occMeasure
  rw [smul_apply, sum_apply, smul_eq_mul]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Measure.map_apply (W.measurable_walk j) hA]

lemma isProbabilityMeasure_occMeasure (ν : Measure Z) [IsProbabilityMeasure ν]
    {E : Set ((ℕ → S) × Z)} (hpos : 0 < (W.law ν).real E) {N : ℕ} (hN : 1 ≤ N) :
    IsProbabilityMeasure (W.occMeasure ν E N) := by
  refine ⟨?_⟩
  rw [W.occMeasure_apply ν E N MeasurableSet.univ]
  simp only [Set.preimage_univ, Measure.restrict_apply_univ, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul]
  have h0 : (W.law ν) E ≠ 0 := fun h => by
    rw [Measure.real, h] at hpos
    simp at hpos
  rw [mul_comm ((N : ℝ≥0∞)) _]
  refine ENNReal.inv_mul_cancel (mul_ne_zero h0 ?_) (ENNReal.mul_ne_top (measure_ne_top _ _) ?_)
  · exact_mod_cast (Nat.one_le_iff_ne_zero.1 hN)
  · exact ENNReal.natCast_ne_top N

/-- Integrals against the occupation measure. -/
lemma integral_occMeasure (ν : Measure Z) [IsProbabilityMeasure ν] (E : Set ((ℕ → S) × Z))
    (N : ℕ) {h : Z → ℝ} (hh : Measurable h) {c : ℝ} (hc : ∀ z, |h z| ≤ c) :
    ∫ z, h z ∂(W.occMeasure ν E N) =
      (∫ p in E, ∑ j ∈ Finset.range N, h (walk W.T j p.1 p.2) ∂(W.law ν)) /
        ((W.law ν).real E * N) := by
  have hint : ∀ j, Integrable (fun p : (ℕ → S) × Z => h (walk W.T j p.1 p.2))
      ((W.law ν).restrict E) := fun j =>
    (integrable_const c).mono' (hh.comp (W.measurable_walk j)).aestronglyMeasurable
      (ae_of_all _ fun p => by simpa [Real.norm_eq_abs] using hc _)
  unfold occMeasure
  rw [integral_smul_measure, integral_finsetSum_measure, integral_finsetSum _ fun j _ => hint j]
  · have hsc : (((W.law ν) E * N)⁻¹).toReal = ((W.law ν).real E * N)⁻¹ := by
      rw [ENNReal.toReal_inv, ENNReal.toReal_mul, ENNReal.toReal_natCast]
      rfl
    rw [hsc, smul_eq_mul, div_eq_inv_mul]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    exact integral_map (W.measurable_walk j).aemeasurable hh.aestronglyMeasurable
  · intro j _
    exact (integrable_map_measure hh.aestronglyMeasurable
      (W.measurable_walk j).aemeasurable).2 (hint j)

/-- A bounded measurable function is integrable on every set, for a finite measure. -/
private lemma integrableOn_of_abs_le {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsFiniteMeasure P] (E : Set Ω) {g : Ω → ℝ} (hg : Measurable g) {c : ℝ}
    (hc : ∀ ω, |g ω| ≤ c) : IntegrableOn g E P :=
  (integrable_const c).mono' hg.aestronglyMeasurable
    (ae_of_all _ fun ω => by simpa [Real.norm_eq_abs] using hc ω)

/-- The occupation measure of a set is at most `δ` plus the conditional probability that the
walk spends more than a proportion `δ` of its first `N` steps in the set. -/
lemma occMeasure_real_le (ν : Measure Z) [IsProbabilityMeasure ν] {E : Set ((ℕ → S) × Z)}
    (hE : MeasurableSet E) (hpos : 0 < (W.law ν).real E) {N : ℕ} (hN : 1 ≤ N) {Q : Z → Prop}
    [DecidablePred Q] (hQ : MeasurableSet {z | Q z}) {δ : ℝ} (hδ : 0 ≤ δ) :
    (W.occMeasure ν E N).real {z | Q z} ≤ δ + (W.law ν).real {p | δ * N <
      (((Finset.range N).filter fun j => Q (walk W.T j p.1 p.2)).card : ℝ)} /
        (W.law ν).real E := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  set g : (ℕ → S) × Z → ℝ := fun p =>
    ∑ j ∈ Finset.range N, ({z | Q z}).indicator (fun _ => (1 : ℝ)) (walk W.T j p.1 p.2) with hg
  have hgcard : ∀ p, g p =
      (((Finset.range N).filter fun j => Q (walk W.T j p.1 p.2)).card : ℝ) := by
    intro p
    simp only [hg, Set.indicator_apply, Set.mem_ofPred_eq]
    rw [Finset.sum_boole]
  have hgm : Measurable g := Finset.measurable_sum _ fun j _ =>
    (measurable_const.indicator hQ).comp (W.measurable_walk j)
  have hg0 : ∀ p, 0 ≤ g p := fun p => by rw [hgcard]; positivity
  have hgN : ∀ p, g p ≤ N := fun p => by
    rw [hgcard]
    exact_mod_cast (Finset.card_filter_le _ _).trans_eq (Finset.card_range N)
  set Bad : Set ((ℕ → S) × Z) := {p | δ * N <
    (((Finset.range N).filter fun j => Q (walk W.T j p.1 p.2)).card : ℝ)} with hBaddef
  have hBadg : Bad = {p | δ * N < g p} := by
    ext p
    simp only [hBaddef, Set.mem_ofPred_eq, hgcard]
  have hBad : MeasurableSet Bad := by
    rw [hBadg]
    exact measurableSet_lt measurable_const hgm
  have h1 : (W.occMeasure ν E N).real {z | Q z} =
      (∫ p in E, g p ∂(W.law ν)) / ((W.law ν).real E * N) := by
    rw [← integral_indicator_one hQ]
    refine W.integral_occMeasure ν E N (h := ({z | Q z}).indicator 1)
      (measurable_one.indicator hQ) (c := 1) fun z => ?_
    by_cases hz : z ∈ {z | Q z} <;> simp [hz]
  have h2 : ∫ p in E, g p ∂(W.law ν) ≤
      δ * N * (W.law ν).real E + N * (W.law ν).real Bad := by
    have hi2 : IntegrableOn (Bad.indicator fun _ => (N : ℝ)) E (W.law ν) :=
      integrableOn_of_abs_le _ E (measurable_const.indicator hBad) (c := N) fun p => by
        by_cases hp : p ∈ Bad <;> simp [hp]
    calc ∫ p in E, g p ∂(W.law ν)
        ≤ ∫ p in E, (δ * N + Bad.indicator (fun _ => (N : ℝ)) p) ∂(W.law ν) := by
          refine setIntegral_mono_on ?_ ((integrable_const _).add hi2) hE fun p _ => ?_
          · exact integrableOn_of_abs_le _ E hgm (c := N) fun p => by
              rw [abs_of_nonneg (hg0 p)]
              exact hgN p
          · by_cases hp : p ∈ Bad
            · rw [Set.indicator_of_mem hp]
              nlinarith [hgN p]
            · rw [Set.indicator_of_notMem hp, add_zero]
              rw [hBadg] at hp
              exact not_lt.1 hp
      _ = δ * N * (W.law ν).real E + N * (W.law ν).real (E ∩ Bad) := by
          rw [integral_add (integrable_const _) hi2, setIntegral_const,
            setIntegral_indicator hBad, setIntegral_const, smul_eq_mul, smul_eq_mul]
          ring
      _ ≤ δ * N * (W.law ν).real E + N * (W.law ν).real Bad := by
          have hm : (W.law ν).real (E ∩ Bad) ≤ (W.law ν).real Bad :=
            measureReal_mono Set.inter_subset_right
          have := mul_le_mul_of_nonneg_left hm hN'.le
          linarith
  rw [h1, div_le_iff₀ (mul_pos hpos hN')]
  have h3 : (δ + (W.law ν).real Bad / (W.law ν).real E) * ((W.law ν).real E * N) =
      δ * N * (W.law ν).real E + N * (W.law ν).real Bad := by
    field_simp
  rw [h3]
  exact h2

/-- For an admissible starting distribution the occupation measure gives no mass to the sets
`{f a = ∞}`. -/
lemma occMeasure_f_eq_top (ν : Measure Z) [IsProbabilityMeasure ν] (E : Set ((ℕ → S) × Z))
    {N : ℕ} {Cb : ι → ℝ≥0∞} (hCb : ∀ a, Cb a ≠ ∞) (hadm : W.Admissible Cb N ν) (a : ι) :
    W.occMeasure ν E N {z | W.f a z = ∞} = 0 := by
  have hA : MeasurableSet {z | W.f a z = ∞} := W.measurable_f a (measurableSet_singleton ∞)
  rw [W.occMeasure_apply ν E N hA, Finset.sum_eq_zero, mul_zero]
  intro j hj
  have hfin : ∫⁻ p, W.f a (walk W.T j p.1 p.2) ∂(W.law ν) ≠ ∞ :=
    ((hadm j (Finset.mem_range.1 hj).le a).trans_lt (hCb a).lt_top).ne
  have hae := ae_lt_top ((W.measurable_f a).comp (W.measurable_walk j)) hfin
  have hnull : (W.law ν) ((fun p => walk W.T j p.1 p.2) ⁻¹' {z | W.f a z = ∞}) = 0 := by
    refine measure_mono_null (fun p hp => ?_) (ae_iff.1 hae)
    show ¬ (W.f a (walk W.T j p.1 p.2) < ∞)
    rw [not_lt_top_iff]
    exact hp
  exact nonpos_iff_eq_zero.1 ((Measure.restrict_apply_le _ _).trans_eq hnull)

/-- The mean of a centred sum on an event `E`, normalized by `P (E) N`. -/
lemma abs_setIntegral_centredSum_div_le (ν : Measure Z) [IsProbabilityMeasure ν] {G : S → Z → ℝ}
    (hG : Measurable fun q : S × Z => G q.1 q.2) {c : ℝ} (hc : ∀ s z, |G s z| ≤ c) {t : ℝ}
    (ht : 0 < t) {N : ℕ} (hN : 1 ≤ N) {E : Set ((ℕ → S) × Z)} (hE : MeasurableSet E)
    (hpos : 0 < (W.law ν).real E) :
    |(∫ p in E, W.centredSum G N p ∂(W.law ν)) / ((W.law ν).real E * N)| ≤
      4 * t * c ^ 2 + Real.log (1 / (W.law ν).real E) / N / t := by
  have h := W.abs_setIntegral_centredSum_le ν hG hc ht N hE hpos
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  rw [abs_div, abs_of_pos (mul_pos hpos hN'), div_le_iff₀ (mul_pos hpos hN')]
  refine h.trans_eq ?_
  field_simp

/-- The occupation measure on an event of not too small probability is almost stationary. -/
lemma abs_integral_occMeasure_sub_le (ν : Measure Z) [IsProbabilityMeasure ν] (h : Z →ᵇ ℝ)
    {t : ℝ} (ht : 0 < t) {N : ℕ} (hN : 1 ≤ N) {E : Set ((ℕ → S) × Z)} (hE : MeasurableSet E)
    (hpos : 0 < (W.law ν).real E) :
    |∫ z, h z ∂(W.occMeasure ν E N) - ∫ z, (∫ s, h (W.T s z) ∂W.σ) ∂(W.occMeasure ν E N)| ≤
      2 * ‖h‖ / N + (4 * t * ‖h‖ ^ 2 + Real.log (1 / (W.law ν).real E) / N / t) := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hπN : 0 < (W.law ν).real E * N := mul_pos hpos hN'
  set G : S → Z → ℝ := fun s z => h (W.T s z) with hGdef
  have hG : Measurable fun q : S × Z => G q.1 q.2 :=
    h.continuous.measurable.comp W.measurable_T
  have hc : ∀ s z, |G s z| ≤ ‖h‖ := fun s z => by
    rw [← Real.norm_eq_abs]
    exact h.norm_coe_le_norm _
  have hhz : ∀ z, |h z| ≤ ‖h‖ := fun z => by
    rw [← Real.norm_eq_abs]
    exact h.norm_coe_le_norm _
  have hhm : Measurable h := h.continuous.measurable
  have hPm : Measurable fun z => ∫ s, h (W.T s z) ∂W.σ := W.measurable_integral_σ hG
  have hPb : ∀ z, |∫ s, h (W.T s z) ∂W.σ| ≤ ‖h‖ := W.abs_integral_σ_le hc
  have hsum1 : Measurable fun p : (ℕ → S) × Z =>
      ∑ j ∈ Finset.range N, h (walk W.T j p.1 p.2) :=
    Finset.measurable_sum _ fun j _ => hhm.comp (W.measurable_walk j)
  have hsum2 : Measurable fun p : (ℕ → S) × Z =>
      ∑ j ∈ Finset.range N, ∫ s, h (W.T s (walk W.T j p.1 p.2)) ∂W.σ :=
    Finset.measurable_sum _ fun j _ => hPm.comp (W.measurable_walk j)
  have hb : ∀ (u : Z → ℝ), (∀ z, |u z| ≤ ‖h‖) → ∀ p : (ℕ → S) × Z,
      |∑ j ∈ Finset.range N, u (walk W.T j p.1 p.2)| ≤ N * ‖h‖ := fun u hu p =>
    (Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_sum fun j _ => hu _).trans_eq (by simp))
  have hi1 := integrableOn_of_abs_le (W.law ν) E hsum1 (hb _ hhz)
  have hi2 := integrableOn_of_abs_le (W.law ν) E hsum2 (hb _ hPb)
  have hbd : Measurable fun p : (ℕ → S) × Z => h (walk W.T 0 p.1 p.2) - h (walk W.T N p.1 p.2) :=
    (hhm.comp (W.measurable_walk 0)).sub (hhm.comp (W.measurable_walk N))
  have hbdb : ∀ p : (ℕ → S) × Z,
      |h (walk W.T 0 p.1 p.2) - h (walk W.T N p.1 p.2)| ≤ 2 * ‖h‖ := fun p => by
    have h1 := abs_le.1 (hhz (walk W.T 0 p.1 p.2))
    have h2 := abs_le.1 (hhz (walk W.T N p.1 p.2))
    exact abs_le.2 ⟨by linarith [h1.1, h2.2], by linarith [h1.2, h2.1]⟩
  have hi3 := integrableOn_of_abs_le (W.law ν) E hbd hbdb
  have hi4 : IntegrableOn (W.centredSum G N) E (W.law ν) :=
    integrableOn_of_abs_le (W.law ν) E (W.measurable_centredSum hG N) (W.abs_centredSum_le hc N)
  have hpt : ∀ p : (ℕ → S) × Z,
      ∑ j ∈ Finset.range N, h (walk W.T j p.1 p.2) -
        ∑ j ∈ Finset.range N, ∫ s, h (W.T s (walk W.T j p.1 p.2)) ∂W.σ =
      W.centredSum G N p + (h (walk W.T 0 p.1 p.2) - h (walk W.T N p.1 p.2)) := by
    intro p
    have e1 : W.centredSum G N p = ∑ j ∈ Finset.range N, h (walk W.T (j + 1) p.1 p.2) -
        ∑ j ∈ Finset.range N, ∫ s, h (W.T s (walk W.T j p.1 p.2)) ∂W.σ := by
      unfold centredSum
      rw [Finset.sum_sub_distrib]
      rfl
    have e2 := Finset.sum_range_succ (fun j => h (walk W.T j p.1 p.2)) N
    have e3 := Finset.sum_range_succ' (fun j => h (walk W.T j p.1 p.2)) N
    rw [e1]
    linarith
  rw [W.integral_occMeasure ν E N hhm hhz, W.integral_occMeasure ν E N hPm hPb, ← sub_div,
    ← integral_sub hi1 hi2]
  simp only [hpt]
  rw [integral_add hi4 hi3, add_div]
  have hA := W.abs_setIntegral_centredSum_div_le ν hG hc ht hN hE hpos
  have hB : |(∫ p in E, (h (walk W.T 0 p.1 p.2) - h (walk W.T N p.1 p.2)) ∂(W.law ν)) /
      ((W.law ν).real E * N)| ≤ 2 * ‖h‖ / N := by
    have h5 := norm_setIntegral_le_of_norm_le_const (μ := W.law ν) (s := E)
      (measure_lt_top _ _) (C := 2 * ‖h‖)
      (f := fun p : (ℕ → S) × Z => h (walk W.T 0 p.1 p.2) - h (walk W.T N p.1 p.2))
      fun p _ => by
        rw [Real.norm_eq_abs]
        exact hbdb p
    rw [Real.norm_eq_abs] at h5
    rw [abs_div, abs_of_pos hπN, div_le_iff₀ hπN]
    refine h5.trans_eq ?_
    field_simp
  exact (abs_add_le _ _).trans (by linarith)

/-- The conditional mean of the additive functional on an event of not too small probability
is close to the mean of `D₁` for the occupation measure. -/
lemma abs_mean_sub_integral_D₁_le (ν : Measure Z) [IsProbabilityMeasure ν]
    {t : ℝ} (ht : 0 < t) {N : ℕ} (hN : 1 ≤ N) {E : Set ((ℕ → S) × Z)} (hE : MeasurableSet E)
    (hpos : 0 < (W.law ν).real E) :
    |(∫ p in E, walkSum W.T W.φ N p.1 p.2 ∂(W.law ν)) / ((W.law ν).real E * N) -
        ∫ z, W.D₁ z ∂(W.occMeasure ν E N)| ≤
      4 * t * W.Cφ ^ 2 + Real.log (1 / (W.law ν).real E) / N / t := by
  have hi1 : IntegrableOn (fun p : (ℕ → S) × Z => walkSum W.T W.φ N p.1 p.2) E (W.law ν) :=
    integrableOn_of_abs_le (W.law ν) E (W.measurable_walkSum N) fun p => W.abs_walkSum_le N _ _
  have hsum2 : Measurable fun p : (ℕ → S) × Z =>
      ∑ j ∈ Finset.range N, W.D₁ (walk W.T j p.1 p.2) :=
    Finset.measurable_sum _ fun j _ => W.continuous_D₁.measurable.comp (W.measurable_walk j)
  have hi2 := integrableOn_of_abs_le (W.law ν) E hsum2 (c := N * W.Cφ) fun p =>
    (Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_sum fun j _ => W.abs_D₁_le _).trans_eq (by simp))
  have hpt : ∀ p : (ℕ → S) × Z, walkSum W.T W.φ N p.1 p.2 -
      ∑ j ∈ Finset.range N, W.D₁ (walk W.T j p.1 p.2) = W.centredSum W.φ N p := by
    intro p
    unfold centredSum walkSum
    rw [Finset.sum_sub_distrib]
    rfl
  rw [W.integral_occMeasure ν E N W.continuous_D₁.measurable W.abs_D₁_le, ← sub_div,
    ← integral_sub hi1 hi2]
  simp only [hpt]
  exact W.abs_setIntegral_centredSum_div_le ν W.measurable_φ W.φ_bdd ht hN hE hpos

/-! ### Auxiliary limits -/

/-- If `log (1 / π k) = o (N k)`, then `C exp (-c N k) / π k` is eventually small. -/
private lemma eventually_mul_exp_div_le {N : ℕ → ℕ} (hN : Tendsto N atTop atTop) {π : ℕ → ℝ}
    (hπ : ∀ k, 0 < π k) (hsub : Tendsto (fun k => Real.log (1 / π k) / N k) atTop (𝓝 0))
    (C : ℝ) {c : ℝ} (hc : 0 < c) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ k in atTop, C * Real.exp (-c * N k) / π k ≤ δ := by
  have hNR : Tendsto (fun k => (N k : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hN
  have h1 : Tendsto (fun k => |C| * Real.exp (-(c / 2 * N k))) atTop (𝓝 0) := by
    have h := (Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (hNR.const_mul_atTop (half_pos hc))).const_mul |C|
    simpa [Function.comp_def] using h
  filter_upwards [(tendsto_order.1 hsub).2 (c / 2) (half_pos hc), hN.eventually_ge_atTop 1,
    (tendsto_order.1 h1).2 δ hδ] with k hk1 hk2 hk3
  have hNk : (0 : ℝ) < N k := by exact_mod_cast hk2
  have hlog : Real.log (1 / π k) < c / 2 * N k := by rwa [div_lt_iff₀ hNk] at hk1
  have hinv : 1 / π k = Real.exp (Real.log (1 / π k)) :=
    (Real.exp_log (one_div_pos.2 (hπ k))).symm
  calc C * Real.exp (-c * N k) / π k = C * (Real.exp (-c * N k) * (1 / π k)) := by ring
    _ = C * Real.exp (-c * N k + Real.log (1 / π k)) := by rw [Real.exp_add, ← hinv]
    _ ≤ |C| * Real.exp (-c * N k + Real.log (1 / π k)) :=
        mul_le_mul_of_nonneg_right (le_abs_self C) (Real.exp_pos _).le
    _ ≤ |C| * Real.exp (-(c / 2 * N k)) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) (abs_nonneg C)
    _ ≤ δ := hk3.le

/-- The error terms of the martingale estimate tend to `b = 4 t c²`. -/
private lemma tendsto_bound {N : ℕ → ℕ} (hN : Tendsto N atTop atTop) {π : ℕ → ℝ}
    (hsub : Tendsto (fun k => Real.log (1 / π k) / N k) atTop (𝓝 0)) (a b t : ℝ) :
    Tendsto (fun k => a / N k + (b + Real.log (1 / π k) / N k / t)) atTop (𝓝 b) := by
  have h1 : Tendsto (fun k => a / (N k : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hN)
  simpa using h1.add (tendsto_const_nhds.add (hsub.div_const t))

private lemma eq_zero_of_forall_abs_le {x b : ℝ} (h : ∀ t : ℝ, 0 < t → |x| ≤ b * t) :
    x = 0 := by
  have h1 : Tendsto (fun t : ℝ => b * t) (𝓝[>] 0) (𝓝 0) := by
    have h0 : Tendsto (fun t : ℝ => b * t) (𝓝 0) (𝓝 (b * 0)) :=
      (continuous_const.mul continuous_id).tendsto 0
    rw [mul_zero] at h0
    exact h0.mono_left nhdsWithin_le_nhds
  have h2 : |x| ≤ 0 := ge_of_tendsto h1 (eventually_mem_nhdsWithin.mono fun t ht => h t ht)
  exact abs_nonpos_iff.1 h2

/-- A finite measure giving no mass to `{f = ∞}` gives little mass to `{L < f}` for a large
finite `L`. -/
private lemma exists_measure_lt_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {f : Ω → ℝ≥0∞} (hf : Measurable f) (h0 : μ {z | f z = ∞} = 0)
    {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ L : ℝ≥0∞, L ≠ ∞ ∧ μ {z | L < f z} ≤ ε := by
  have hinter : ⋂ n : ℕ, {z | (n : ℝ≥0∞) < f z} = {z | f z = ∞} := by
    ext z
    simp only [Set.mem_iInter, Set.mem_ofPred_eq]
    constructor
    · intro h
      by_contra hz
      obtain ⟨n, hn⟩ := ENNReal.exists_nat_gt hz
      exact lt_asymm hn (h n)
    · intro h n
      rw [h]
      exact ENNReal.natCast_lt_top n
  have hlim := tendsto_measure_iInter_atTop (μ := μ) (s := fun n : ℕ => {z | (n : ℝ≥0∞) < f z})
    (fun n => (measurableSet_lt measurable_const hf).nullMeasurableSet)
    (fun m n hmn z hz => by
      have hz' : (n : ℝ≥0∞) < f z := hz
      have hmn' : (m : ℝ≥0∞) ≤ n := by exact_mod_cast hmn
      exact lt_of_le_of_lt hmn' hz')
    ⟨0, measure_ne_top _ _⟩
  rw [hinter, h0] at hlim
  obtain ⟨n, hn⟩ := ((tendsto_order.1 hlim).2 ε hε).exists
  exact ⟨n, ENNReal.natCast_ne_top n, hn.le⟩

/-! ### Tightness of the conditioned occupation measures -/

/-- By the occupation estimate, the conditioned occupation measures eventually give mass at
most `2 δ` to `{L < f a}`. -/
private lemma eventually_occMeasure_le (Cb : ι → ℝ≥0∞) (hCb : ∀ a, Cb a ≠ ∞)
    (N : ℕ → ℕ) (hN : Tendsto N atTop atTop)
    (ν : ℕ → Measure Z) (hν : ∀ k, IsProbabilityMeasure (ν k))
    (hadm : ∀ k, W.Admissible Cb (N k) (ν k))
    (E : ℕ → Set ((ℕ → S) × Z)) (hE : ∀ k, MeasurableSet (E k))
    (hpos : ∀ k, 0 < (W.law (ν k)).real (E k))
    (hsub : Tendsto (fun k => Real.log (1 / (W.law (ν k)).real (E k)) / N k) atTop (𝓝 0))
    (a : ι) {δ : ℝ} (hδ : 0 < δ) :
    ∃ L : ℝ≥0∞, L ≠ ∞ ∧ ∀ᶠ k in atTop,
      (W.occMeasure (ν k) (E k) (N k)).real {z | L < W.f a z} ≤ 2 * δ := by
  obtain ⟨L, hL, C, c, hc, hocc⟩ := W.occupation a hδ Cb hCb
  refine ⟨L, hL, ?_⟩
  filter_upwards [eventually_mul_exp_div_le hN hpos hsub C hc hδ,
    hN.eventually_ge_atTop 1] with k hk1 hk2
  have := hν k
  have h1 := W.occMeasure_real_le (ν k) (hE k) (hpos k) hk2 (Q := fun z => L < W.f a z)
    (W.f_lsc a L).measurableSet hδ.le
  have h2 := div_le_div_of_nonneg_right (hocc (N k) (ν k) (hν k) (hadm k)) (hpos k).le
  linarith

/-- The conditioned occupation measures are tight. -/
private lemma exists_isCompact_occMeasure_compl_le (Cb : ι → ℝ≥0∞) (hCb : ∀ a, Cb a ≠ ∞)
    (N : ℕ → ℕ) (hN : Tendsto N atTop atTop) (hN1 : ∀ k, 1 ≤ N k)
    (ν : ℕ → Measure Z) (hν : ∀ k, IsProbabilityMeasure (ν k))
    (hadm : ∀ k, W.Admissible Cb (N k) (ν k))
    (E : ℕ → Set ((ℕ → S) × Z)) (hE : ∀ k, MeasurableSet (E k))
    (hpos : ∀ k, 0 < (W.law (ν k)).real (E k))
    (hsub : Tendsto (fun k => Real.log (1 / (W.law (ν k)).real (E k)) / N k) atTop (𝓝 0))
    {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ K : Set Z, IsCompact K ∧ ∀ k, W.occMeasure (ν k) (E k) (N k) Kᶜ ≤ ε := by
  rcases eq_or_ne ε ∞ with rfl | hεtop
  · exact ⟨∅, isCompact_empty, fun k => le_top⟩
  have hprob : ∀ k, IsProbabilityMeasure (W.occMeasure (ν k) (E k) (N k)) := fun k =>
    have := hν k
    W.isProbabilityMeasure_occMeasure (ν k) (hpos k) (hN1 k)
  have hδ : 0 < ε.toReal / 2 := half_pos (ENNReal.toReal_pos hε.ne' hεtop)
  obtain ⟨L, hL, hev⟩ :=
    W.eventually_occMeasure_le Cb hCb N hN ν hν hadm E hE hpos hsub W.a₀ hδ
  obtain ⟨k₀, hk₀⟩ := eventually_atTop.1 hev
  have hex : ∀ k, ∃ L' : ℝ≥0∞, L' ≠ ∞ ∧
      W.occMeasure (ν k) (E k) (N k) {z | L' < W.f W.a₀ z} ≤ ε := fun k =>
    have := hν k
    have := hprob k
    exists_measure_lt_le (W.measurable_f W.a₀)
      (W.occMeasure_f_eq_top (ν k) (E k) hCb (hadm k) W.a₀) hε
  choose Lk hLk hLkle using hex
  set Ls : ℝ≥0∞ := max L ((Finset.range k₀).sup Lk) with hLs
  have hLs_top : Ls ≠ ∞ := by
    refine (max_lt hL.lt_top ?_).ne
    rw [Finset.sup_lt_iff ENNReal.zero_lt_top]
    exact fun k _ => (hLk k).lt_top
  refine ⟨{z | W.f W.a₀ z ≤ Ls}, W.f_proper Ls hLs_top, fun k => ?_⟩
  have hcompl : {z | W.f W.a₀ z ≤ Ls}ᶜ = {z | Ls < W.f W.a₀ z} := by
    ext z
    simp
  rw [hcompl]
  rcases lt_or_ge k k₀ with hk | hk
  · refine (measure_mono fun z hz => ?_).trans (hLkle k)
    have hz' : Ls < W.f W.a₀ z := hz
    have hle : Lk k ≤ Ls := (Finset.le_sup (Finset.mem_range.2 hk)).trans (le_max_right _ _)
    exact lt_of_le_of_lt hle hz'
  · have := hprob k
    have h1 : W.occMeasure (ν k) (E k) (N k) {z | L < W.f W.a₀ z} ≤ ε := by
      refine (ENNReal.toReal_le_toReal (measure_ne_top _ _) hεtop).1 ?_
      exact (hk₀ k hk).trans_eq (by ring)
    refine (measure_mono fun z hz => ?_).trans h1
    have hz' : Ls < W.f W.a₀ z := hz
    exact lt_of_le_of_lt (le_max_left _ _) hz'

/-! ### Properties of a limit of the conditioned occupation measures -/

/-- A limit of the conditioned occupation measures gives no mass to the sets `{f a = ∞}`. -/
private lemma limit_f_eq_top (Cb : ι → ℝ≥0∞) (hCb : ∀ a, Cb a ≠ ∞)
    (N : ℕ → ℕ) (hN : Tendsto N atTop atTop)
    (ν : ℕ → Measure Z) (hν : ∀ k, IsProbabilityMeasure (ν k))
    (hadm : ∀ k, W.Admissible Cb (N k) (ν k))
    (E : ℕ → Set ((ℕ → S) × Z)) (hE : ∀ k, MeasurableSet (E k))
    (hpos : ∀ k, 0 < (W.law (ν k)).real (E k))
    (hsub : Tendsto (fun k => Real.log (1 / (W.law (ν k)).real (E k)) / N k) atTop (𝓝 0))
    (μs : ℕ → ProbabilityMeasure Z)
    (hμs : ∀ k, (μs k : Measure Z) = W.occMeasure (ν k) (E k) (N k))
    (μlim : ProbabilityMeasure Z) (F : Filter ℕ) [F.NeBot] (hF : F ≤ atTop)
    (hlim : Tendsto μs F (𝓝 μlim)) (a : ι) : (μlim : Measure Z) {z | W.f a z = ∞} = 0 := by
  rw [← measureReal_eq_zero_iff]
  refine le_antisymm (le_of_forall_pos_le_add fun η hη => ?_) measureReal_nonneg
  obtain ⟨L, hL, hev⟩ := W.eventually_occMeasure_le Cb hCb N hN ν hν hadm E hE hpos hsub a
    (half_pos (half_pos hη))
  have hopen := ProbabilityMeasure.le_liminf_measure_open_of_tendsto hlim (W.f_lsc a L)
  have hlim_le : F.liminf (fun k => (μs k : Measure Z) {z | L < W.f a z}) ≤
      ENNReal.ofReal η := by
    refine liminf_le_of_frequently_le' (Eventually.frequently ?_)
    filter_upwards [hF hev] with k hk
    rw [ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) hη.le, hμs k]
    exact hk.trans (by linarith)
  have h1 : (μlim : Measure Z) {z | W.f a z = ∞} ≤ ENNReal.ofReal η := by
    refine (measure_mono fun z hz => ?_).trans (hopen.trans hlim_le)
    have hz' : W.f a z = ∞ := hz
    show L < W.f a z
    rw [hz']
    exact hL.lt_top
  rw [zero_add]
  exact ENNReal.toReal_le_of_le_ofReal hη.le h1

/-- A limit of the conditioned occupation measures is stationary. -/
private lemma isStationary_of_tendsto (N : ℕ → ℕ) (hN : Tendsto N atTop atTop)
    (hN1 : ∀ k, 1 ≤ N k) (ν : ℕ → Measure Z) (hν : ∀ k, IsProbabilityMeasure (ν k))
    (E : ℕ → Set ((ℕ → S) × Z)) (hE : ∀ k, MeasurableSet (E k))
    (hpos : ∀ k, 0 < (W.law (ν k)).real (E k))
    (hsub : Tendsto (fun k => Real.log (1 / (W.law (ν k)).real (E k)) / N k) atTop (𝓝 0))
    (μs : ℕ → ProbabilityMeasure Z)
    (hμs : ∀ k, (μs k : Measure Z) = W.occMeasure (ν k) (E k) (N k))
    (μlim : ProbabilityMeasure Z) (F : Filter ℕ) [F.NeBot] (hF : F ≤ atTop)
    (hlim : Tendsto μs F (𝓝 μlim)) : W.IsStationary (μlim : Measure Z) := by
  unfold IsStationary
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun h => ?_
  have hhb : ∀ s z, |h (W.T s z)| ≤ ‖h‖ := fun s z => by
    rw [← Real.norm_eq_abs]
    exact h.norm_coe_le_norm _
  set Ph : Z →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun z => ∫ s, h (W.T s z) ∂W.σ) (W.continuous_P h) ‖h‖ (fun z => by
      rw [Real.norm_eq_abs]
      exact W.abs_integral_σ_le (G := fun s z => h (W.T s z)) hhb z) with hPh
  have hPhcoe : ∀ z, Ph z = ∫ s, h (W.T s z) ∂W.σ := fun _ => rfl
  have hlimh := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hlim) h
  have hlimP := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hlim) Ph
  have hzero : ∫ z, h z ∂(μlim : Measure Z) - ∫ z, Ph z ∂(μlim : Measure Z) = 0 := by
    refine eq_zero_of_forall_abs_le (b := 4 * ‖h‖ ^ 2) fun t ht => ?_
    have hb := (tendsto_bound hN hsub (2 * ‖h‖) (4 * t * ‖h‖ ^ 2) t).mono_left hF
    have e : 4 * ‖h‖ ^ 2 * t = 4 * t * ‖h‖ ^ 2 := by ring
    rw [e]
    refine le_of_tendsto_of_tendsto' (hlimh.sub hlimP).abs hb fun k => ?_
    have := hν k
    rw [hμs k]
    simp only [hPhcoe]
    exact W.abs_integral_occMeasure_sub_le (ν k) h ht (hN1 k) (hE k) (hpos k)
  have hmap : ∫ y, h y ∂((W.σ.prod (μlim : Measure Z)).map fun p : S × Z => W.T p.1 p.2) =
      ∫ z, Ph z ∂(μlim : Measure Z) := by
    rw [integral_map W.measurable_T.aemeasurable h.continuous.aestronglyMeasurable]
    have hint : Integrable (fun p : S × Z => h (W.T p.1 p.2)) (W.σ.prod (μlim : Measure Z)) :=
      (integrable_const ‖h‖).mono'
        (h.continuous.measurable.comp W.measurable_T).aestronglyMeasurable
        (ae_of_all _ fun p => h.norm_coe_le_norm _)
    rw [integral_prod_symm _ hint]
    rfl
  rw [hmap]
  linarith

/-- The conditional means of the additive functional come arbitrarily close to the mean of
`D₁` for a limit of the conditioned occupation measures. -/
private lemma frequently_abs_mean_lt (N : ℕ → ℕ) (hN : Tendsto N atTop atTop)
    (hN1 : ∀ k, 1 ≤ N k) (ν : ℕ → Measure Z) (hν : ∀ k, IsProbabilityMeasure (ν k))
    (E : ℕ → Set ((ℕ → S) × Z)) (hE : ∀ k, MeasurableSet (E k))
    (hpos : ∀ k, 0 < (W.law (ν k)).real (E k))
    (hsub : Tendsto (fun k => Real.log (1 / (W.law (ν k)).real (E k)) / N k) atTop (𝓝 0))
    (μs : ℕ → ProbabilityMeasure Z)
    (hμs : ∀ k, (μs k : Measure Z) = W.occMeasure (ν k) (E k) (N k))
    (μlim : ProbabilityMeasure Z) (F : Filter ℕ) [F.NeBot] (hF : F ≤ atTop)
    (hlim : Tendsto μs F (𝓝 μlim)) {η : ℝ} (hη : 0 < η) :
    ∃ᶠ k in atTop,
      |(∫ p in E k, walkSum W.T W.φ (N k) p.1 p.2 ∂(W.law (ν k))) /
          ((W.law (ν k)).real (E k) * N k) - ∫ z, W.D₁ z ∂(μlim : Measure Z)| < η := by
  set D : Z →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup W.D₁ W.continuous_D₁ W.Cφ
    (fun z => by
      rw [Real.norm_eq_abs]
      exact W.abs_D₁_le z) with hD
  have hDcoe : ∀ z, D z = W.D₁ z := fun _ => rfl
  have hlimD := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hlim) D
  simp only [hDcoe] at hlimD
  set B : ℝ := 4 * W.Cφ ^ 2 with hB
  have hB0 : 0 ≤ B := by positivity
  set t : ℝ := η / (2 * (B + 1)) with ht
  have htpos : 0 < t := by positivity
  have htB : 4 * t * W.Cφ ^ 2 < η / 2 := by
    have e : 4 * t * W.Cφ ^ 2 = η * B / (2 * (B + 1)) := by
      rw [ht, hB]
      ring
    rw [e, div_lt_iff₀ (by positivity)]
    nlinarith
  have hb := (tendsto_bound hN hsub 0 (4 * t * W.Cφ ^ 2) t).mono_left hF
  have hev1 := (tendsto_order.1 hb).2 (η / 2) htB
  have hev2 := Metric.tendsto_nhds.1 hlimD (η / 2) (half_pos hη)
  refine Frequently.filter_mono (Eventually.frequently ?_) hF
  filter_upwards [hev1, hev2] with k hk1 hk2
  have := hν k
  have h3 := W.abs_mean_sub_integral_D₁_le (ν k) htpos (hN1 k) (hE k) (hpos k)
  rw [Real.dist_eq, hμs k] at hk2
  simp only [zero_div, zero_add] at hk1
  calc |(∫ p in E k, walkSum W.T W.φ (N k) p.1 p.2 ∂(W.law (ν k))) /
          ((W.law (ν k)).real (E k) * N k) - ∫ z, W.D₁ z ∂(μlim : Measure Z)|
      ≤ |(∫ p in E k, walkSum W.T W.φ (N k) p.1 p.2 ∂(W.law (ν k))) /
          ((W.law (ν k)).real (E k) * N k) - ∫ z, W.D₁ z ∂(W.occMeasure (ν k) (E k) (N k))| +
        |∫ z, W.D₁ z ∂(W.occMeasure (ν k) (E k) (N k)) - ∫ z, W.D₁ z ∂(μlim : Measure Z)| :=
        abs_sub_le _ _ _
    _ < η := by linarith

/-! ### The stationary limit -/

/-- **Stationary limits of conditioned occupation measures.** -/
theorem exists_stationary_limit (Cb : ι → ℝ≥0∞) (hCb : ∀ a, Cb a ≠ ∞)
    (N : ℕ → ℕ) (hN : Tendsto N atTop atTop) (hN1 : ∀ k, 1 ≤ N k)
    (ν : ℕ → Measure Z) (hν : ∀ k, IsProbabilityMeasure (ν k))
    (hadm : ∀ k, W.Admissible Cb (N k) (ν k))
    (E : ℕ → Set ((ℕ → S) × Z)) (hE : ∀ k, MeasurableSet (E k))
    (hpos : ∀ k, 0 < (W.law (ν k)).real (E k))
    (hsub : Tendsto (fun k => Real.log (1 / (W.law (ν k)).real (E k)) / N k) atTop (𝓝 0)) :
    ∃ ν' : Measure Z, IsProbabilityMeasure ν' ∧ W.IsStationary ν' ∧
      (∀ a, ν' {z | W.f a z = ∞} = 0) ∧
      ∀ η > 0, ∃ᶠ k in atTop,
        |(∫ p in E k, walkSum W.T W.φ (N k) p.1 p.2 ∂(W.law (ν k))) /
            ((W.law (ν k)).real (E k) * N k) - ∫ z, W.D₁ z ∂ν'| < η := by
  have hprob : ∀ k, IsProbabilityMeasure (W.occMeasure (ν k) (E k) (N k)) := fun k =>
    have := hν k
    W.isProbabilityMeasure_occMeasure (ν k) (hpos k) (hN1 k)
  set μs : ℕ → ProbabilityMeasure Z := fun k => ⟨W.occMeasure (ν k) (E k) (N k), hprob k⟩
    with hμsdef
  have hμs : ∀ k, (μs k : Measure Z) = W.occMeasure (ν k) (E k) (N k) := fun _ => rfl
  have htight : IsTightMeasureSet
      {((μ : ProbabilityMeasure Z) : Measure Z) | μ ∈ Set.range μs} := by
    rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
    intro ε hε
    obtain ⟨K, hK, hle⟩ :=
      W.exists_isCompact_occMeasure_compl_le Cb hCb N hN hN1 ν hν hadm E hE hpos hsub hε
    refine ⟨K, hK, ?_⟩
    rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩
    exact hle k
  have hcomp := isCompact_closure_of_isTightMeasureSet htight
  let 𝒰 : Ultrafilter ℕ := Ultrafilter.of atTop
  have h𝒰 : (𝒰 : Filter ℕ) ≤ atTop := Ultrafilter.of_le atTop
  have hmem : closure (Set.range μs) ∈ 𝒰.map μs := by
    rw [Ultrafilter.mem_map]
    exact Filter.mem_of_superset Filter.univ_mem fun k _ =>
      subset_closure (Set.mem_range_self k)
  obtain ⟨μlim, -, hlim'⟩ := hcomp.ultrafilter_le_nhds' (𝒰.map μs) hmem
  have hlim : Tendsto μs (𝒰 : Filter ℕ) (𝓝 μlim) := hlim'
  exact ⟨(μlim : Measure Z), inferInstance,
    W.isStationary_of_tendsto N hN hN1 ν hν E hE hpos hsub μs hμs μlim _ h𝒰 hlim,
    W.limit_f_eq_top Cb hCb N hN ν hν hadm E hE hpos hsub μs hμs μlim _ h𝒰 hlim,
    fun η hη => W.frequently_abs_mean_lt N hN hN1 ν hν E hE hpos hsub μs hμs μlim _ h𝒰 hlim hη⟩

/-! ### Exponential concentration -/

/-- The setup with the increment `φ` replaced by `-φ`. -/
private def negφ : WalkSetup Z S ι where
  σ := W.σ
  prob := W.prob
  T := W.T
  T_cont := W.T_cont
  φ := fun s z => -W.φ s z
  φ_cont := W.φ_cont.neg
  Cφ := W.Cφ
  φ_bdd := fun s z => by
    rw [abs_neg]
    exact W.φ_bdd s z
  f := W.f
  f_lsc := W.f_lsc
  a₀ := W.a₀
  f_proper := W.f_proper
  drift := W.drift

/-- The upper half of the concentration estimate. -/
private theorem concentration_upper (Λ : ℝ)
    (hstat : ∀ ν : Measure Z, IsProbabilityMeasure ν → W.IsStationary ν →
      (∀ a, ν {z | W.f a z = ∞} = 0) → ∫ z, W.D₁ z ∂ν = Λ)
    {ε : ℝ} (hε : 0 < ε) (Cb : ι → ℝ≥0∞) (hCb : ∀ a, Cb a ≠ ∞) :
    ∃ C c : ℝ, 0 < c ∧ ∀ (N : ℕ) (ν : Measure Z), IsProbabilityMeasure ν →
      W.Admissible Cb N ν →
      (W.law ν).real {p | ε * N < walkSum W.T W.φ N p.1 p.2 - N * Λ} ≤
        C * Real.exp (-c * N) := by
  by_contra hcon
  push Not at hcon
  have hcon' : ∀ k : ℕ, ∃ (N : ℕ) (ν : Measure Z), IsProbabilityMeasure ν ∧
      W.Admissible Cb N ν ∧ Real.exp k * Real.exp (-(1 / ((k : ℝ) + 1)) * N) <
        (W.law ν).real {p | ε * N < walkSum W.T W.φ N p.1 p.2 - N * Λ} := fun k =>
    hcon (Real.exp k) (1 / ((k : ℝ) + 1)) (by positivity)
  choose N ν hν hadm hbig using hcon'
  set E : ℕ → Set ((ℕ → S) × Z) := fun k =>
    {p | ε * N k < walkSum W.T W.φ (N k) p.1 p.2 - N k * Λ} with hEdef
  have hE : ∀ k, MeasurableSet (E k) := fun k =>
    measurableSet_lt measurable_const ((W.measurable_walkSum (N k)).sub measurable_const)
  have hπ1 : ∀ k, (W.law (ν k)).real (E k) ≤ 1 := fun k =>
    have := hν k
    measureReal_le_one
  have hexp : ∀ k : ℕ, Real.exp (k - N k / ((k : ℝ) + 1)) < (W.law (ν k)).real (E k) := fun k => by
    have h := hbig k
    rw [← Real.exp_add] at h
    have e : (k : ℝ) + -(1 / ((k : ℝ) + 1)) * N k = k - N k / ((k : ℝ) + 1) := by ring
    rw [e] at h
    exact h
  have hpos : ∀ k, 0 < (W.law (ν k)).real (E k) := fun k => (Real.exp_pos _).trans (hexp k)
  have hNk : ∀ k : ℕ, (k : ℝ) * (k + 1) < N k := fun k => by
    have h1 : Real.exp (k - N k / ((k : ℝ) + 1)) < 1 := (hexp k).trans_le (hπ1 k)
    have h2 : (k : ℝ) - N k / ((k : ℝ) + 1) < 0 := Real.exp_lt_one_iff.1 h1
    have h3 : (0 : ℝ) < k + 1 := by positivity
    rw [sub_neg, lt_div_iff₀ h3] at h2
    exact h2
  have hkN : ∀ k, k ≤ N k := fun k => by
    have h := hNk k
    have h' : (k : ℝ) ≤ k * (k + 1) := by nlinarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
    exact_mod_cast h'.trans h.le
  have hN1 : ∀ k, 1 ≤ N k := fun k => by
    have h := hNk k
    have h' : (0 : ℝ) < N k := lt_of_le_of_lt (by positivity) h
    exact_mod_cast h'
  have hN : Tendsto N atTop atTop := tendsto_atTop_mono hkN tendsto_id
  have hsub : Tendsto (fun k => Real.log (1 / (W.law (ν k)).real (E k)) / N k) atTop
      (𝓝 0) := by
    refine squeeze_zero (g := fun k : ℕ => 1 / ((k : ℝ) + 1)) (fun k => ?_) (fun k => ?_)
      tendsto_one_div_add_atTop_nhds_zero_nat
    · refine div_nonneg (Real.log_nonneg ?_) (Nat.cast_nonneg _)
      rw [le_div_iff₀ (hpos k), one_mul]
      exact hπ1 k
    · have hNpos : (0 : ℝ) < N k := by exact_mod_cast hN1 k
      rw [div_le_iff₀ hNpos]
      have h1 : (k : ℝ) - N k / ((k : ℝ) + 1) < Real.log ((W.law (ν k)).real (E k)) := by
        rw [Real.lt_log_iff_exp_lt (hpos k)]
        exact hexp k
      have e : (1 : ℝ) / (k + 1) * N k = N k / ((k : ℝ) + 1) := by ring
      rw [one_div, Real.log_inv, e]
      linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  obtain ⟨ν', hν', hst, havoid, hfreq⟩ :=
    W.exists_stationary_limit Cb hCb N hN hN1 ν hν hadm E hE hpos hsub
  have hΛ := hstat ν' hν' hst havoid
  obtain ⟨k, hk⟩ := (hfreq (ε / 2) (half_pos hε)).exists
  rw [hΛ] at hk
  have := hν k
  have hNpos : (0 : ℝ) < N k := by exact_mod_cast hN1 k
  have hmean : Λ + ε ≤ (∫ p in E k, walkSum W.T W.φ (N k) p.1 p.2 ∂(W.law (ν k))) /
      ((W.law (ν k)).real (E k) * N k) := by
    rw [le_div_iff₀ (mul_pos (hpos k) hNpos)]
    have h1 : ∫ _ in E k, (N k * Λ + ε * N k : ℝ) ∂(W.law (ν k)) ≤
        ∫ p in E k, walkSum W.T W.φ (N k) p.1 p.2 ∂(W.law (ν k)) := by
      refine setIntegral_mono_on (integrable_const _).integrableOn ?_ (hE k) fun p hp => ?_
      · exact integrableOn_of_abs_le _ _ (W.measurable_walkSum (N k)) fun p =>
          W.abs_walkSum_le _ _ _
      · have hp' : ε * N k < walkSum W.T W.φ (N k) p.1 p.2 - N k * Λ := hp
        linarith
    rw [setIntegral_const, smul_eq_mul] at h1
    have e : (Λ + ε) * ((W.law (ν k)).real (E k) * N k) =
        (W.law (ν k)).real (E k) * (N k * Λ + ε * N k) := by ring
    rw [e]
    exact h1
  have h2 := (abs_lt.1 hk).2
  linarith

/-- **Uniform exponential concentration.**  If every stationary probability measure that gives
no mass to the sets `{f a = ∞}` has mean increment `Λ`, then the additive functional
concentrates exponentially around `N Λ`, uniformly in `N` and in the admissible starting
distribution. -/
theorem concentration (Λ : ℝ)
    (hstat : ∀ ν : Measure Z, IsProbabilityMeasure ν → W.IsStationary ν →
      (∀ a, ν {z | W.f a z = ∞} = 0) → ∫ z, W.D₁ z ∂ν = Λ)
    {ε : ℝ} (hε : 0 < ε) (Cb : ι → ℝ≥0∞) (hCb : ∀ a, Cb a ≠ ∞) :
    ∃ C c : ℝ, 0 < c ∧ ∀ (N : ℕ) (ν : Measure Z), IsProbabilityMeasure ν →
      W.Admissible Cb N ν →
      (W.law ν).real {p | ε * N < |walkSum W.T W.φ N p.1 p.2 - N * Λ|} ≤
        C * Real.exp (-c * N) := by
  obtain ⟨C₁, c₁, hc₁, h₁⟩ := W.concentration_upper Λ hstat hε Cb hCb
  have hstat' : ∀ ν : Measure Z, IsProbabilityMeasure ν → W.negφ.IsStationary ν →
      (∀ a, ν {z | W.negφ.f a z = ∞} = 0) → ∫ z, W.negφ.D₁ z ∂ν = -Λ := by
    intro ν hν hst havoid
    have h := hstat ν hν hst havoid
    have e : ∀ z, W.negφ.D₁ z = -W.D₁ z := fun z => integral_neg _
    simp only [e]
    rw [integral_neg, h]
  obtain ⟨C₂, c₂, hc₂, h₂⟩ := W.negφ.concentration_upper (-Λ) hstat' hε Cb hCb
  refine ⟨max C₁ 0 + max C₂ 0, min c₁ c₂, lt_min hc₁ hc₂, fun N ν hν hadm => ?_⟩
  have hneg : ∀ p : (ℕ → S) × Z, walkSum W.negφ.T W.negφ.φ N p.1 p.2 =
      -walkSum W.T W.φ N p.1 p.2 := fun p => by
    simp [walkSum, negφ]
  have hsubset : {p : (ℕ → S) × Z | ε * N < |walkSum W.T W.φ N p.1 p.2 - N * Λ|} ⊆
      {p | ε * N < walkSum W.T W.φ N p.1 p.2 - N * Λ} ∪
        {p | ε * N < walkSum W.negφ.T W.negφ.φ N p.1 p.2 - N * -Λ} := by
    intro p hp
    have hp' : ε * N < |walkSum W.T W.φ N p.1 p.2 - N * Λ| := hp
    rcases lt_abs.1 hp' with h | h
    · exact Or.inl h
    · refine Or.inr ?_
      show ε * N < walkSum W.negφ.T W.negφ.φ N p.1 p.2 - N * -Λ
      rw [hneg]
      linarith
  have hb₁ := h₁ N ν hν hadm
  have hb₂ : (W.law ν).real {p | ε * N < walkSum W.negφ.T W.negφ.φ N p.1 p.2 - N * -Λ} ≤
      C₂ * Real.exp (-c₂ * N) := h₂ N ν hν hadm
  have hexp₁ : C₁ * Real.exp (-c₁ * N) ≤ max C₁ 0 * Real.exp (-min c₁ c₂ * N) :=
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le).trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by
        have := mul_le_mul_of_nonneg_right (min_le_left c₁ c₂) (Nat.cast_nonneg (α := ℝ) N)
        linarith)) (le_max_right _ _))
  have hexp₂ : C₂ * Real.exp (-c₂ * N) ≤ max C₂ 0 * Real.exp (-min c₁ c₂ * N) :=
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le).trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by
        have := mul_le_mul_of_nonneg_right (min_le_right c₁ c₂) (Nat.cast_nonneg (α := ℝ) N)
        linarith)) (le_max_right _ _))
  calc (W.law ν).real {p | ε * N < |walkSum W.T W.φ N p.1 p.2 - N * Λ|}
      ≤ (W.law ν).real ({p | ε * N < walkSum W.T W.φ N p.1 p.2 - N * Λ} ∪
          {p | ε * N < walkSum W.negφ.T W.negφ.φ N p.1 p.2 - N * -Λ}) :=
        measureReal_mono hsubset
    _ ≤ (W.law ν).real {p | ε * N < walkSum W.T W.φ N p.1 p.2 - N * Λ} +
          (W.law ν).real {p | ε * N < walkSum W.negφ.T W.negφ.φ N p.1 p.2 - N * -Λ} :=
        measureReal_union_le _ _
    _ ≤ (max C₁ 0 + max C₂ 0) * Real.exp (-min c₁ c₂ * N) := by
        rw [add_mul]
        linarith

end WalkSetup

end RationalBilliards
