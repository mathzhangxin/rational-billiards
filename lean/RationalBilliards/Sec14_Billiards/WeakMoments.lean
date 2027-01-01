/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import Mathlib.MeasureTheory.Measure.Portmanteau

/-!
# Weak convergence, almost everywhere continuity and convergence of first moments

Two general facts about weak convergence of probability measures, used in Proposition 14.1
("Counting from circle limits") to pass from the circle averages to the limit measure. Let
probability measures `ν i` converge weakly to `m` along a filter `l` (no countability assumption
on `l`), on a space `X` with `HasOuterApproxClosed X` (e.g. a pseudo-emetrizable space).

* `tendsto_integral_of_ae_continuousAt` (and `tendsto_lintegral_of_ae_continuousAt` for
  `ℝ≥0∞`-valued functions): if `g` is bounded, measurable and continuous at `m`-almost every
  point, then `∫ g dν_i → ∫ g dm`.
* `tendsto_lintegral_of_moment_bound`: if `F ≥ 0` is measurable, continuous at `m`-almost every
  point, and `∫ F ^ p dν_i ≤ C < ∞` for all `i` with `p > 1`, then `∫ F ^ p dm ≤ C` and
  `∫ F dν_i → ∫ F dm`.

## Idea

For the first statement it suffices to prove, for `0 ≤ g ≤ K` and `ε > 0`, that eventually
`∫ g dm - ε < ∫ g dν_i`, and to apply this to `g + K` and `K - g`. With `δ = K / N` the lower
Riemann sum `h = δ ∑_{k < N} 1_{g > (k + 1) δ}` satisfies `g - δ ≤ h ≤ g`. The interior `U_k` of
`{g > (k + 1) δ}` contains every continuity point of `g` in this set, so it has the same
`m`-measure, and the portmanteau theorem for open sets gives `ν_i (U_k) > m (U_k) - η`
eventually. Hence `∫ g dν_i ≥ δ ∑ ν_i (U_k) > δ ∑ m (U_k) - K η ≥ ∫ g dm - δ - K η`.

For the second statement apply the first to the truncations `min F n` and `(min F n) ^ p`: the
bound `∫ (min F n) ^ p dm ≤ C` passes to `F` by monotone convergence, and for every measure `μ`
with `∫ F ^ p dμ ≤ C` the pointwise inequality `F ≤ min F n + F ^ p / n ^ (p - 1)` bounds the
tail `∫ F dμ - ∫ min F n dμ` by `C / n ^ (p - 1)`, uniformly in `μ`.
-/

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace RationalBilliards

variable {X : Type*} [MeasurableSpace X]

/-- Pointwise bounds for the lower Riemann sum of the layer-cake decomposition with step `δ`. -/
private lemma step_sum_bounds {δ : ℝ} (hδ : 0 ≤ δ) {y : ℝ} (hy : 0 ≤ y) (N : ℕ) :
    min (y - δ) (N * δ) ≤ ∑ k ∈ Finset.range N, (if ((k : ℝ) + 1) * δ < y then δ else 0) ∧
      ∑ k ∈ Finset.range N, (if ((k : ℝ) + 1) * δ < y then δ else 0) ≤ min y (N * δ) := by
  induction N with
  | zero => simp [hy]
  | succ N ih =>
    obtain ⟨ih1, ih2⟩ := ih
    rw [Finset.sum_range_succ]
    push_cast
    simp only [min_le_iff, le_min_iff] at ih1 ih2 ⊢
    split_ifs with h
    · refine ⟨Or.inr ?_, by nlinarith [ih2.2], by nlinarith [ih2.2]⟩
      rcases ih1 with h1 | h1 <;> nlinarith
    · push Not at h
      refine ⟨Or.inl ?_, by linarith [ih2.1], by nlinarith [ih2.2]⟩
      rcases ih1 with h1 | h1 <;> nlinarith

/-- The integral of a finite sum of constant multiples of indicators. -/
private lemma integral_sum_indicator (μ : Measure X) [IsFiniteMeasure μ] (δ : ℝ) (N : ℕ)
    {U : ℕ → Set X} (hU : ∀ k, MeasurableSet (U k)) :
    ∫ x, ∑ k ∈ Finset.range N, (U k).indicator (fun _ => δ) x ∂μ =
      ∑ k ∈ Finset.range N, μ.real (U k) * δ := by
  rw [integral_finsetSum _ (fun k _ => (integrable_const δ).indicator (hU k))]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [integral_indicator_const δ (hU k), smul_eq_mul]

private lemma integrable_sum_indicator (μ : Measure X) [IsFiniteMeasure μ] (δ : ℝ) (N : ℕ)
    {U : ℕ → Set X} (hU : ∀ k, MeasurableSet (U k)) :
    Integrable (fun x => ∑ k ∈ Finset.range N, (U k).indicator (fun _ => δ) x) μ :=
  integrable_finsetSum _ (fun k _ => (integrable_const δ).indicator (hU k))

/-- A strict superlevel set of a function that is continuous almost everywhere has the same
measure as its interior. -/
private lemma measure_interior_superlevel [TopologicalSpace X] {μ : Measure X} {g : X → ℝ}
    (hcont : ∀ᵐ x ∂μ, ContinuousAt g x) (t : ℝ) :
    μ (interior (g ⁻¹' Ioi t)) = μ (g ⁻¹' Ioi t) := by
  refine le_antisymm (measure_mono interior_subset) ?_
  have hsub : g ⁻¹' Ioi t ⊆ interior (g ⁻¹' Ioi t) ∪ {x | ¬ ContinuousAt g x} := by
    intro x hx
    by_cases hc : ContinuousAt g x
    · exact Or.inl (mem_interior_iff_mem_nhds.2 (hc.preimage_mem_nhds (Ioi_mem_nhds hx)))
    · exact Or.inr hc
  calc μ (g ⁻¹' Ioi t) ≤ μ (interior (g ⁻¹' Ioi t) ∪ {x | ¬ ContinuousAt g x}) :=
        measure_mono hsub
    _ ≤ μ (interior (g ⁻¹' Ioi t)) + μ {x | ¬ ContinuousAt g x} := measure_union_le _ _
    _ = μ (interior (g ⁻¹' Ioi t)) := by rw [ae_iff.1 hcont, add_zero]

/-- Weak convergence gives a lower bound, eventually, for the real measures of an open set. -/
private lemma eventually_lt_measureReal_of_isOpen [TopologicalSpace X]
    [OpensMeasurableSpace X] [HasOuterApproxClosed X] {ι : Type*} {l : Filter ι}
    {ν : ι → ProbabilityMeasure X} {m : ProbabilityMeasure X}
    (hν : Tendsto ν l (𝓝 m)) {G : Set X} (hG : IsOpen G) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ i in l, (m : Measure X).real G - η < (ν i : Measure X).real G := by
  by_cases hneg : (m : Measure X).real G - η < 0
  · exact Eventually.of_forall fun i => hneg.trans_le measureReal_nonneg
  · push Not at hneg
    have hlt : ENNReal.ofReal ((m : Measure X).real G - η) < (m : Measure X) G := by
      rw [← ofReal_measureReal (μ := (m : Measure X)) (s := G)]
      exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 (by linarith)
    have hev := eventually_lt_of_lt_liminf
      (hlt.trans_le (ProbabilityMeasure.le_liminf_measure_open_of_tendsto hν hG))
    filter_upwards [hev] with i hi
    exact (ENNReal.ofReal_lt_iff_lt_toReal hneg (measure_ne_top _ _)).1 hi

/-- The one-sided estimate behind `tendsto_integral_of_ae_continuousAt`, for functions with
values in `[0, K]`. -/
private lemma eventually_lt_integral_of_mem_Icc [TopologicalSpace X]
    [OpensMeasurableSpace X] [HasOuterApproxClosed X] {ι : Type*} {l : Filter ι}
    {ν : ι → ProbabilityMeasure X} {m : ProbabilityMeasure X}
    (hν : Tendsto ν l (𝓝 m)) {g : X → ℝ} (hg : Measurable g) {K : ℝ} (h0 : ∀ x, 0 ≤ g x)
    (hK : ∀ x, g x ≤ K) (hcont : ∀ᵐ x ∂(m : Measure X), ContinuousAt g x) {ε : ℝ}
    (hε : 0 < ε) :
    ∀ᶠ i in l, ∫ x, g x ∂(m : Measure X) - ε < ∫ x, g x ∂(ν i : Measure X) := by
  have hK0 : 0 ≤ K := by
    obtain ⟨x⟩ := m.nonempty
    exact (h0 x).trans (hK x)
  obtain ⟨N, hN0, hN⟩ : ∃ N : ℕ, 0 < N ∧ K / N < ε / 2 := by
    obtain ⟨N, hN⟩ := exists_nat_gt (max 1 (2 * K / ε))
    have h1 : (1 : ℝ) < N := (le_max_left _ _).trans_lt hN
    have h2 : 2 * K / ε < N := (le_max_right _ _).trans_lt hN
    refine ⟨N, by exact_mod_cast (zero_lt_one.trans h1), ?_⟩
    rw [div_lt_iff₀ (by linarith)]
    rw [div_lt_iff₀ hε] at h2
    linarith
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN0
  obtain ⟨δ, hδdef⟩ : ∃ δ : ℝ, δ = K / N := ⟨_, rfl⟩
  have hδ0 : 0 ≤ δ := hδdef ▸ div_nonneg hK0 hNpos.le
  have hNδ : (N : ℝ) * δ = K := by rw [hδdef]; field_simp
  have hδε : δ < ε / 2 := hδdef ▸ hN
  obtain ⟨η, hηdef⟩ : ∃ η : ℝ, η = ε / (2 * (K + 1)) := ⟨_, rfl⟩
  have hη0 : 0 < η := hηdef ▸ by positivity
  have hKη : K * η < ε / 2 := by
    rw [hηdef, ← mul_div_assoc, div_lt_iff₀ (by positivity)]
    nlinarith
  -- the superlevel sets and their interiors
  have hS : ∀ k : ℕ, MeasurableSet (g ⁻¹' Ioi (((k : ℝ) + 1) * δ)) := fun k =>
    hg measurableSet_Ioi
  have hU : ∀ k : ℕ, MeasurableSet (interior (g ⁻¹' Ioi (((k : ℝ) + 1) * δ))) := fun k =>
    isOpen_interior.measurableSet
  have hUS : ∀ k : ℕ, (m : Measure X).real (interior (g ⁻¹' Ioi (((k : ℝ) + 1) * δ))) =
      (m : Measure X).real (g ⁻¹' Ioi (((k : ℝ) + 1) * δ)) := fun k => by
    rw [measureReal_def, measureReal_def, measure_interior_superlevel hcont]
  -- pointwise bounds
  have hpt : ∀ x, g x - δ ≤
      ∑ k ∈ Finset.range N, (g ⁻¹' Ioi (((k : ℝ) + 1) * δ)).indicator (fun _ => δ) x ∧
      ∑ k ∈ Finset.range N, (g ⁻¹' Ioi (((k : ℝ) + 1) * δ)).indicator (fun _ => δ) x ≤ g x := by
    intro x
    have h := step_sum_bounds hδ0 (h0 x) N
    rw [hNδ, min_eq_left (by linarith [hK x]), min_eq_left (hK x)] at h
    have hind : ∀ k : ℕ, (g ⁻¹' Ioi (((k : ℝ) + 1) * δ)).indicator (fun _ => δ) x =
        if ((k : ℝ) + 1) * δ < g x then δ else 0 := fun k => by
      simp [indicator]
    simpa only [hind] using h
  have hpt' : ∀ x,
      ∑ k ∈ Finset.range N, (interior (g ⁻¹' Ioi (((k : ℝ) + 1) * δ))).indicator (fun _ => δ) x ≤
        g x := fun x =>
    (Finset.sum_le_sum fun k _ =>
      indicator_le_indicator_of_subset interior_subset (fun _ => hδ0) x).trans (hpt x).2
  have hint : ∀ μ : Measure X, IsProbabilityMeasure μ → Integrable g μ := fun μ _ =>
    Integrable.of_mem_Icc 0 K hg.aemeasurable (ae_of_all _ fun x => ⟨h0 x, hK x⟩)
  -- the lower bound for the limit measure
  have hA : ∫ x, g x ∂(m : Measure X) - δ ≤
      ∑ k ∈ Finset.range N,
        (m : Measure X).real (interior (g ⁻¹' Ioi (((k : ℝ) + 1) * δ))) * δ := by
    simp only [hUS]
    rw [← integral_sum_indicator _ δ N hS]
    have h1 : ∫ x, g x ∂(m : Measure X) - δ = ∫ x, (g x - δ) ∂(m : Measure X) := by
      rw [integral_sub (hint _ inferInstance) (integrable_const δ)]
      simp
    rw [h1]
    exact integral_mono ((hint _ inferInstance).sub (integrable_const δ))
      (integrable_sum_indicator _ δ N hS) fun x => (hpt x).1
  have hev : ∀ᶠ i in l, ∀ k ∈ Finset.range N,
      (m : Measure X).real (interior (g ⁻¹' Ioi (((k : ℝ) + 1) * δ))) - η <
        (ν i : Measure X).real (interior (g ⁻¹' Ioi (((k : ℝ) + 1) * δ))) :=
    (eventually_all_finset _).2 fun k _ =>
      eventually_lt_measureReal_of_isOpen hν isOpen_interior hη0
  filter_upwards [hev] with i hi
  have hB : ∑ k ∈ Finset.range N,
      (ν i : Measure X).real (interior (g ⁻¹' Ioi (((k : ℝ) + 1) * δ))) * δ ≤
        ∫ x, g x ∂(ν i : Measure X) := by
    rw [← integral_sum_indicator _ δ N hU]
    exact integral_mono (integrable_sum_indicator _ δ N hU) (hint _ inferInstance) hpt'
  have hAB : ∑ k ∈ Finset.range N,
      (m : Measure X).real (interior (g ⁻¹' Ioi (((k : ℝ) + 1) * δ))) * δ - K * η ≤
      ∑ k ∈ Finset.range N,
        (ν i : Measure X).real (interior (g ⁻¹' Ioi (((k : ℝ) + 1) * δ))) * δ := by
    have h1 : ∑ k ∈ Finset.range N,
        (m : Measure X).real (interior (g ⁻¹' Ioi (((k : ℝ) + 1) * δ))) * δ - K * η =
        ∑ k ∈ Finset.range N,
          ((m : Measure X).real (interior (g ⁻¹' Ioi (((k : ℝ) + 1) * δ))) - η) * δ := by
      simp only [sub_mul, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
        nsmul_eq_mul]
      rw [← hNδ]
      ring
    rw [h1]
    exact Finset.sum_le_sum fun k hk => mul_le_mul_of_nonneg_right (hi k hk).le hδ0
  linarith

/-- The one-sided estimate behind `tendsto_integral_of_ae_continuousAt`. -/
private lemma eventually_lt_integral_of_bounded [TopologicalSpace X]
    [OpensMeasurableSpace X] [HasOuterApproxClosed X] {ι : Type*} {l : Filter ι}
    {ν : ι → ProbabilityMeasure X} {m : ProbabilityMeasure X}
    (hν : Tendsto ν l (𝓝 m)) {g : X → ℝ} (hg : Measurable g) {K : ℝ} (hK : ∀ x, |g x| ≤ K)
    (hcont : ∀ᵐ x ∂(m : Measure X), ContinuousAt g x) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in l, ∫ x, g x ∂(m : Measure X) - ε < ∫ x, g x ∂(ν i : Measure X) := by
  have hint : ∀ μ : Measure X, IsProbabilityMeasure μ → Integrable g μ := fun μ _ =>
    Integrable.of_mem_Icc (-K) K hg.aemeasurable (ae_of_all _ fun x => abs_le.1 (hK x))
  have hshift : ∀ μ : Measure X, IsProbabilityMeasure μ →
      ∫ x, (g x + K) ∂μ = ∫ x, g x ∂μ + K := fun μ hμ => by
    rw [integral_add (hint μ hμ) (integrable_const K)]
    simp
  have h := eventually_lt_integral_of_mem_Icc hν (g := fun x => g x + K) (hg.add_const K)
    (K := 2 * K) (fun x => by linarith [(abs_le.1 (hK x)).1])
    (fun x => by linarith [(abs_le.1 (hK x)).2])
    (hcont.mono fun x hx => hx.add continuousAt_const) hε
  filter_upwards [h] with i hi
  rw [hshift _ inferInstance, hshift _ inferInstance] at hi
  linarith

/-- **Weak convergence tests bounded functions that are continuous almost everywhere for the
limit**: if probability measures `ν i` converge weakly to `m` and `g` is a bounded measurable
function which is continuous at `m`-almost every point, then `∫ g dν_i → ∫ g dm`. -/
theorem tendsto_integral_of_ae_continuousAt [TopologicalSpace X] [OpensMeasurableSpace X]
    [HasOuterApproxClosed X] {ι : Type*} {l : Filter ι} {ν : ι → ProbabilityMeasure X}
    {m : ProbabilityMeasure X} (hν : Tendsto ν l (𝓝 m)) (g : X → ℝ) (hg : Measurable g)
    (hbdd : ∃ K, ∀ x, |g x| ≤ K) (hcont : ∀ᵐ x ∂(m : Measure X), ContinuousAt g x) :
    Tendsto (fun i => ∫ x, g x ∂(ν i : Measure X)) l (𝓝 (∫ x, g x ∂(m : Measure X))) := by
  obtain ⟨K, hK⟩ := hbdd
  refine tendsto_order.2 ⟨fun a ha => ?_, fun a ha => ?_⟩
  · filter_upwards [eventually_lt_integral_of_bounded hν hg hK hcont (sub_pos.2 ha)] with i hi
    linarith
  · have h := eventually_lt_integral_of_bounded hν (g := fun x => -g x) hg.neg (K := K)
      (fun x => by rw [abs_neg]; exact hK x) (hcont.mono fun x hx => hx.neg) (sub_pos.2 ha)
    filter_upwards [h] with i hi
    simp only [integral_neg] at hi
    linarith

/-- The version of `tendsto_integral_of_ae_continuousAt` for bounded `ℝ≥0∞`-valued functions and
Lebesgue integrals. -/
theorem tendsto_lintegral_of_ae_continuousAt [TopologicalSpace X] [OpensMeasurableSpace X]
    [HasOuterApproxClosed X] {ι : Type*} {l : Filter ι} {ν : ι → ProbabilityMeasure X}
    {m : ProbabilityMeasure X} (hν : Tendsto ν l (𝓝 m)) (G : X → ℝ≥0∞) (hG : Measurable G)
    (hbdd : ∃ K : ℝ≥0∞, K ≠ ∞ ∧ ∀ x, G x ≤ K)
    (hcont : ∀ᵐ x ∂(m : Measure X), ContinuousAt G x) :
    Tendsto (fun i => ∫⁻ x, G x ∂(ν i : Measure X)) l (𝓝 (∫⁻ x, G x ∂(m : Measure X))) := by
  obtain ⟨K, hKtop, hK⟩ := hbdd
  have hfin : ∀ x, G x ≠ ∞ := fun x => ne_top_of_le_ne_top hKtop (hK x)
  have hrepr : ∀ μ : Measure X, IsProbabilityMeasure μ →
      ∫⁻ x, G x ∂μ = ENNReal.ofReal (∫ x, (G x).toReal ∂μ) := fun μ _ => by
    rw [integral_toReal hG.aemeasurable (ae_of_all _ fun x => (hfin x).lt_top),
      ENNReal.ofReal_toReal]
    exact ne_top_of_le_ne_top hKtop ((lintegral_mono hK).trans (by simp))
  have h := tendsto_integral_of_ae_continuousAt hν (fun x => (G x).toReal) hG.ennreal_toReal
    ⟨K.toReal, fun x => by
      rw [abs_of_nonneg ENNReal.toReal_nonneg]
      exact ENNReal.toReal_mono hKtop (hK x)⟩
    (hcont.mono fun x hx => (ENNReal.tendsto_toReal (hfin x)).comp hx)
  simp only [hrepr _ inferInstance]
  exact (ENNReal.continuous_ofReal.tendsto _).comp h

/-- The pointwise tail estimate `a ≤ min a K + a ^ p / K ^ (p - 1)`. -/
private lemma le_min_add_rpow_mul_inv {p : ℝ} (hp : 1 < p) {K : ℝ≥0∞} (hK0 : K ≠ 0)
    (hKtop : K ≠ ∞) (a : ℝ≥0∞) : a ≤ min a K + a ^ p * (K ^ (p - 1))⁻¹ := by
  rcases le_or_gt a K with h | h
  · rw [min_eq_left h]
    exact le_self_add
  · refine le_add_left ?_
    have hKp0 : K ^ (p - 1) ≠ 0 := (ENNReal.rpow_pos (pos_iff_ne_zero.2 hK0) hKtop).ne'
    have hKptop : K ^ (p - 1) ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg (by linarith) hKtop
    have hpow : a * a ^ (p - 1) = a ^ p := by
      have h1 := ENNReal.rpow_add_of_nonneg (x := a) 1 (p - 1) zero_le_one (by linarith)
      rw [ENNReal.rpow_one, show (1 : ℝ) + (p - 1) = p by ring] at h1
      exact h1.symm
    have h1 : a * K ^ (p - 1) ≤ a ^ p := by
      rw [← hpow]
      gcongr
    calc a = a * K ^ (p - 1) * (K ^ (p - 1))⁻¹ := by
          rw [mul_assoc, ENNReal.mul_inv_cancel hKp0 hKptop, mul_one]
      _ ≤ a ^ p * (K ^ (p - 1))⁻¹ := by gcongr

/-- **Convergence of first moments under a uniform higher moment bound**: let probability
measures `ν i` converge weakly to `m`, and let `F ≥ 0` be measurable and continuous at
`m`-almost every point, with `∫ F ^ p dν_i ≤ C < ∞` for all `i`, where `p > 1`. Then
`∫ F ^ p dm ≤ C` and `∫ F dν_i → ∫ F dm`. (`F` may take the value `∞`; continuity at a point
refers to the order topology of `ℝ≥0∞`.) -/
theorem tendsto_lintegral_of_moment_bound [TopologicalSpace X] [OpensMeasurableSpace X]
    [HasOuterApproxClosed X] {ι : Type*} {l : Filter ι} [l.NeBot]
    {ν : ι → ProbabilityMeasure X} {m : ProbabilityMeasure X} (hν : Tendsto ν l (𝓝 m))
    (F : X → ℝ≥0∞) (hF : Measurable F) (hcont : ∀ᵐ x ∂(m : Measure X), ContinuousAt F x)
    {p : ℝ} (hp : 1 < p) {C : ℝ≥0∞} (hC : C ≠ ⊤)
    (hmom : ∀ i, ∫⁻ x, F x ^ p ∂(ν i : Measure X) ≤ C) :
    ∫⁻ x, F x ^ p ∂(m : Measure X) ≤ C ∧
      Tendsto (fun i => ∫⁻ x, F x ∂(ν i : Measure X)) l
        (𝓝 (∫⁻ x, F x ∂(m : Measure X))) := by
  have hp0 : 0 < p := by linarith
  -- weak convergence tests the truncations `min F n` and their `p`-th powers
  have htr : ∀ n : ℕ, Tendsto (fun i => ∫⁻ x, min (F x) n ∂(ν i : Measure X)) l
      (𝓝 (∫⁻ x, min (F x) n ∂(m : Measure X))) := fun n =>
    tendsto_lintegral_of_ae_continuousAt hν _ (hF.min measurable_const)
      ⟨n, ENNReal.natCast_ne_top n, fun x => min_le_right _ _⟩
      (hcont.mono fun x hx => hx.min continuousAt_const)
  have htrp : ∀ n : ℕ, Tendsto (fun i => ∫⁻ x, min (F x) n ^ p ∂(ν i : Measure X)) l
      (𝓝 (∫⁻ x, min (F x) n ^ p ∂(m : Measure X))) := fun n =>
    tendsto_lintegral_of_ae_continuousAt hν _ ((hF.min measurable_const).pow_const p)
      ⟨(n : ℝ≥0∞) ^ p, ENNReal.rpow_ne_top_of_nonneg hp0.le (ENNReal.natCast_ne_top n),
        fun x => ENNReal.rpow_le_rpow (min_le_right _ _) hp0.le⟩
      (hcont.mono fun x hx =>
        ENNReal.continuous_rpow_const.continuousAt.comp (hx.min continuousAt_const))
  -- the truncations increase to `F`
  have hlim : ∀ x, Tendsto (fun n : ℕ => min (F x) (n : ℝ≥0∞)) atTop (𝓝 (F x)) := fun x => by
    have h : Tendsto (fun b : ℝ≥0∞ => min (F x) b) (𝓝 ∞) (𝓝 (min (F x) ∞)) :=
      (continuous_const.min continuous_id).tendsto _
    rw [min_eq_left le_top] at h
    exact h.comp ENNReal.tendsto_nat_nhds_top
  have hmono : ∀ x, Monotone fun n : ℕ => min (F x) (n : ℝ≥0∞) := fun x a b hab =>
    min_le_min le_rfl (by exact_mod_cast hab)
  -- the moment bound passes to the limit
  have hmomm : ∫⁻ x, F x ^ p ∂(m : Measure X) ≤ C := by
    have h1 : Tendsto (fun n : ℕ => ∫⁻ x, min (F x) n ^ p ∂(m : Measure X)) atTop
        (𝓝 (∫⁻ x, F x ^ p ∂(m : Measure X))) :=
      lintegral_tendsto_of_tendsto_of_monotone
        (fun n => ((hF.min measurable_const).pow_const p).aemeasurable)
        (ae_of_all _ fun x a b hab => ENNReal.rpow_le_rpow (hmono x hab) hp0.le)
        (ae_of_all _ fun x => (ENNReal.continuous_rpow_const.tendsto _).comp (hlim x))
    refine le_of_tendsto' h1 fun n => le_of_tendsto' (htrp n) fun i => ?_
    exact (lintegral_mono fun x => ENNReal.rpow_le_rpow (min_le_left _ _) hp0.le).trans
      (hmom i)
  refine ⟨hmomm, ?_⟩
  have hup : Tendsto (fun n : ℕ => ∫⁻ x, min (F x) n ∂(m : Measure X)) atTop
      (𝓝 (∫⁻ x, F x ∂(m : Measure X))) :=
    lintegral_tendsto_of_tendsto_of_monotone
      (fun n => (hF.min measurable_const).aemeasurable) (ae_of_all _ hmono) (ae_of_all _ hlim)
  -- the uniform tail estimate
  have htail : ∀ (μ : Measure X) (n : ℕ), 0 < n → ∫⁻ x, F x ^ p ∂μ ≤ C →
      ∫⁻ x, F x ∂μ ≤ ∫⁻ x, min (F x) n ∂μ + C * ((n : ℝ≥0∞) ^ (p - 1))⁻¹ := by
    intro μ n hn hμ
    calc ∫⁻ x, F x ∂μ
        ≤ ∫⁻ x, (min (F x) n + F x ^ p * ((n : ℝ≥0∞) ^ (p - 1))⁻¹) ∂μ :=
          lintegral_mono fun x => le_min_add_rpow_mul_inv hp
            (by exact_mod_cast hn.ne') (ENNReal.natCast_ne_top n) (F x)
      _ = ∫⁻ x, min (F x) n ∂μ + (∫⁻ x, F x ^ p ∂μ) * ((n : ℝ≥0∞) ^ (p - 1))⁻¹ := by
          rw [lintegral_add_right _ ((hF.pow_const p).mul_const _),
            lintegral_mul_const _ (hF.pow_const p)]
      _ ≤ ∫⁻ x, min (F x) n ∂μ + C * ((n : ℝ≥0∞) ^ (p - 1))⁻¹ := by gcongr
  have he : Tendsto (fun n : ℕ => C * ((n : ℝ≥0∞) ^ (p - 1))⁻¹) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => ((n : ℝ≥0∞) ^ (p - 1))⁻¹) atTop (𝓝 0) := by
      have h0 := (continuous_inv.comp
        (ENNReal.continuous_rpow_const (y := p - 1))).tendsto ∞
      simp only [Function.comp_def, ENNReal.top_rpow_of_pos (sub_pos.2 hp),
        ENNReal.inv_top] at h0
      exact h0.comp ENNReal.tendsto_nat_nhds_top
    have h2 := ENNReal.Tendsto.const_mul (a := C) h1 (Or.inr hC)
    rwa [mul_zero] at h2
  refine tendsto_order.2 ⟨fun c hc => ?_, fun c hc => ?_⟩
  · obtain ⟨n, hn⟩ := (hup.eventually_const_lt hc).exists
    filter_upwards [(htr n).eventually_const_lt hn] with i hi
    exact hi.trans_le (lintegral_mono fun x => min_le_left _ _)
  · have h3 : Tendsto (fun n : ℕ => ∫⁻ x, F x ∂(m : Measure X) +
        C * ((n : ℝ≥0∞) ^ (p - 1))⁻¹) atTop (𝓝 (∫⁻ x, F x ∂(m : Measure X) + 0)) :=
      tendsto_const_nhds.add he
    rw [add_zero] at h3
    obtain ⟨n, hn0, hn⟩ := ((eventually_gt_atTop 0).and (h3.eventually_lt_const hc)).exists
    have h4 : Tendsto (fun i => ∫⁻ x, min (F x) n ∂(ν i : Measure X) +
        C * ((n : ℝ≥0∞) ^ (p - 1))⁻¹) l
        (𝓝 (∫⁻ x, min (F x) n ∂(m : Measure X) + C * ((n : ℝ≥0∞) ^ (p - 1))⁻¹)) :=
      (htr n).add tendsto_const_nhds
    have h5 : ∫⁻ x, min (F x) n ∂(m : Measure X) + C * ((n : ℝ≥0∞) ^ (p - 1))⁻¹ < c :=
      lt_of_le_of_lt (by gcongr; exact min_le_left _ _) hn
    filter_upwards [h4.eventually_lt_const h5] with i hi
    exact (htail _ n hn0 (hmom i)).trans_lt hi

end RationalBilliards
