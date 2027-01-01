/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec04_Walks.IndividualAverages
import RationalBilliards.Sec04_Walks.GrowthBackward

/-!
# Proposition 4.4 at the endpoint, and backward genericity

`GrowthSetup.backward_averages` controls the backward averages `N⁻¹ ∑_{j=1}^N h (a_{-j} Y)` of
the endpoint `Y` of the bounded walk started from an admissible distribution.  This file
transfers the estimate to an arbitrary `U`-invariant measure `ν` whose push-back
`(a_{-N})_* ν` is admissible, and deduces the almost sure convergence of the backward averages.

* `GrowthSetup.backward_averages_endpoint`: as `(a_{-N})_* ν` is `U`-invariant, the endpoint of
  the walk started from it has law `ν` (`GrowthSetup.map_endpoint_of_invariant`), so the
  exceptional event of `backward_averages` has the same probability as the event
  `{z | εN ≤ |∑_{j=1}^N h (a_{-j} z) - N m|}` under `ν`.
* `GrowthSetup.ae_tendsto_backward_averages`: the bounds `C e^{-cN}` are summable, so by the
  Borel–Cantelli lemma, for each `k` almost every point lies in only finitely many of the
  exceptional events for `ε = 1 / (k + 1)`; hence the backward averages converge to `m` almost
  surely.
* `GrowthSetup.ae_tendsto_backward_averages_real`: the same along real times, for
  `T⁻¹ ∫_0^T h (a_{-t} z) dt`, deduced from the integer statement for the time-averaged function
  `h₁ z = ∫_0^1 h (a_{-t} z) dt`.
-/

open MeasureTheory Filter Topology
open scoped ENNReal MatrixGroups

namespace RationalBilliards

/-- the push-back by `a_{-N}` of a `U`-invariant measure is `U`-invariant -/
private lemma GrowthSetup.map_aSL_neg_invariant {Z ι : Type*} [MetricSpace Z]
    [SecondCountableTopology Z] [MeasurableSpace Z] [BorelSpace Z] [MulAction SL(2, ℝ) Z]
    (G : GrowthSetup Z ι) (ν : Measure Z)
    (hU : ∀ t : ℝ, ν.map (fun z => SL2.uSL t • z) = ν) (N : ℕ) (t : ℝ) :
    (ν.map (fun z => SL2.aSL (-(N : ℝ)) • z)).map (fun z => SL2.uSL t • z) =
      ν.map (fun z => SL2.aSL (-(N : ℝ)) • z) := by
  have hmeas : ∀ g : SL(2, ℝ), Measurable fun z : Z => g • z := fun g =>
    (G.act_cont g).measurable
  rw [Measure.map_map (hmeas _) (hmeas _)]
  have e : ((fun z : Z => SL2.uSL t • z) ∘ fun z : Z => SL2.aSL (-(N : ℝ)) • z) =
      (fun z : Z => SL2.aSL (-(N : ℝ)) • z) ∘
        fun z : Z => SL2.uSL (Real.exp (-2 * -(N : ℝ)) * t) • z := by
    funext z
    simp only [Function.comp_apply, ← mul_smul, SL2.uSL_mul_aSL]
  rw [e, ← Measure.map_map (hmeas _) (hmeas _), hU]

/-- the endpoint of the walk started from the push-back `(a_{-N})_* ν` of a `U`-invariant
measure `ν` has law `ν` -/
private lemma GrowthSetup.map_endpoint_pushback {Z ι : Type*} [MetricSpace Z]
    [SecondCountableTopology Z] [MeasurableSpace Z] [BorelSpace Z] [MulAction SL(2, ℝ) Z]
    (G : GrowthSetup Z ι) (ν : Measure Z) [IsProbabilityMeasure ν]
    (hU : ∀ t : ℝ, ν.map (fun z => SL2.uSL t • z) = ν) (N : ℕ) :
    (G.toWalkSetup.law (ν.map (fun z => SL2.aSL (-(N : ℝ)) • z))).map
      (fun p => stepProd N (fun i => clamp2 (p.1 i)) • p.2) = ν := by
  have hmeas : ∀ g : SL(2, ℝ), Measurable fun z : Z => g • z := fun g =>
    (G.act_cont g).measurable
  have hprob : IsProbabilityMeasure (ν.map (fun z => SL2.aSL (-(N : ℝ)) • z)) :=
    (Measure.isProbabilityMeasure_map_iff (hmeas _).aemeasurable).2 inferInstance
  rw [G.map_endpoint_of_invariant _ (G.map_aSL_neg_invariant ν hU N) N,
    Measure.map_map (hmeas _) (hmeas _)]
  have e : ((fun z : Z => SL2.aSL (N : ℝ) • z) ∘ fun z : Z => SL2.aSL (-(N : ℝ)) • z) = id := by
    funext z
    simp only [Function.comp_apply, ← mul_smul, SL2.aSL_mul, add_neg_cancel, SL2.aSL_zero,
      one_smul, id]
  rw [e, Measure.map_id]

/-- **Proposition 4.4 at the endpoint.**  For a `U`-invariant distribution `ν` whose push-back
by `a_{-N}` is admissible, the backward average `N⁻¹ ∑_{j=1}^N h (a_{-j} z)` is within `ε` of
`m` outside a set of `ν`-probability `C e^{-cN}`. -/
theorem GrowthSetup.backward_averages_endpoint {Z ι : Type*} [MetricSpace Z]
    [SecondCountableTopology Z] [MeasurableSpace Z] [BorelSpace Z] [MulAction SL(2, ℝ) Z]
    (G : GrowthSetup Z ι)
    (h : Z → ℝ) (hh : Continuous h) {b : ℝ} (hb : ∀ z, |h z| ≤ b)
    (hunif : ∀ ε > 0, ∃ δ > 0, ∀ t : ℝ, |t| < δ → ∀ z, |h (SL2.uSL t • z) - h z| ≤ ε)
    (m : ℝ)
    (hmean : ∀ ν : Measure Z, IsProbabilityMeasure ν →
      (∀ t : ℝ, ν.map (fun z => SL2.uSL t • z) = ν) → ν.map (fun z => SL2.aSL 1 • z) = ν →
      (∀ a, ν {z | G.f a z = ∞} = 0) → ∫ z, h z ∂ν = m)
    {ε : ℝ} (hε : 0 < ε) (Cb : ι → ℝ≥0∞) (hCb : ∀ a, Cb a ≠ ∞) :
    ∃ C c : ℝ, 0 < c ∧ ∀ (N : ℕ) (ν : Measure Z), IsProbabilityMeasure ν →
      (∀ t : ℝ, ν.map (fun z => SL2.uSL t • z) = ν) →
      G.toWalkSetup.Admissible Cb N (ν.map fun z => SL2.aSL (-(N : ℝ)) • z) →
      ν.real {z | ε * N ≤ |∑ j ∈ Finset.Icc 1 N, h (SL2.aSL (-(j : ℝ)) • z) - N * m|} ≤
        C * Real.exp (-c * N) := by
  obtain ⟨C, c, hc, H⟩ := G.backward_averages h hh hb hunif m hmean hε Cb hCb
  have hmeas : ∀ g : SL(2, ℝ), Measurable fun z : Z => g • z := fun g =>
    (G.act_cont g).measurable
  refine ⟨C, c, hc, fun N ν hν hU hadm => ?_⟩
  have hprob : IsProbabilityMeasure (ν.map (fun z => SL2.aSL (-(N : ℝ)) • z)) :=
    (Measure.isProbabilityMeasure_map_iff (hmeas _).aemeasurable).2 hν
  have hend := G.map_endpoint_pushback ν hU N
  have hcont : Continuous fun z : Z =>
      ∑ j ∈ Finset.Icc 1 N, h (SL2.aSL (-(j : ℝ)) • z) :=
    continuous_finsetSum _ fun j _ => hh.comp (G.act_cont _)
  have hS : MeasurableSet
      {z : Z | ε * N ≤ |∑ j ∈ Finset.Icc 1 N, h (SL2.aSL (-(j : ℝ)) • z) - N * m|} :=
    measurableSet_le measurable_const
      (continuous_abs.measurable.comp (hcont.measurable.sub_const _))
  calc ν.real {z | ε * N ≤ |∑ j ∈ Finset.Icc 1 N, h (SL2.aSL (-(j : ℝ)) • z) - N * m|}
      = (G.toWalkSetup.law (ν.map (fun z => SL2.aSL (-(N : ℝ)) • z))).real
          ((fun p : (ℕ → ℝ) × Z => stepProd N (fun i => clamp2 (p.1 i)) • p.2) ⁻¹'
            {z | ε * N ≤ |∑ j ∈ Finset.Icc 1 N, h (SL2.aSL (-(j : ℝ)) • z) - N * m|}) := by
        rw [← map_measureReal_apply (G.measurable_endpoint N) hS, hend]
    _ ≤ C * Real.exp (-c * N) := H N _ hprob hadm

/-- **Proposition 4.4, almost sure form**: almost every point of a `U`-invariant measure all of
whose push-backs are admissible is backward generic for `h`. -/
theorem GrowthSetup.ae_tendsto_backward_averages {Z ι : Type*} [MetricSpace Z]
    [SecondCountableTopology Z] [MeasurableSpace Z] [BorelSpace Z] [MulAction SL(2, ℝ) Z]
    (G : GrowthSetup Z ι)
    (h : Z → ℝ) (hh : Continuous h) {b : ℝ} (hb : ∀ z, |h z| ≤ b)
    (hunif : ∀ ε > 0, ∃ δ > 0, ∀ t : ℝ, |t| < δ → ∀ z, |h (SL2.uSL t • z) - h z| ≤ ε)
    (m : ℝ)
    (hmean : ∀ ν : Measure Z, IsProbabilityMeasure ν →
      (∀ t : ℝ, ν.map (fun z => SL2.uSL t • z) = ν) → ν.map (fun z => SL2.aSL 1 • z) = ν →
      (∀ a, ν {z | G.f a z = ∞} = 0) → ∫ z, h z ∂ν = m)
    (Cb : ι → ℝ≥0∞) (hCb : ∀ a, Cb a ≠ ∞) (ν : Measure Z) [IsProbabilityMeasure ν]
    (hν : ∀ t : ℝ, ν.map (fun z => SL2.uSL t • z) = ν)
    (hadm : ∀ N : ℕ, G.toWalkSetup.Admissible Cb N (ν.map fun z => SL2.aSL (-(N : ℝ)) • z)) :
    ∀ᵐ z ∂ν, Filter.Tendsto
      (fun N : ℕ => (∑ j ∈ Finset.Icc 1 N, h (SL2.aSL (-(j : ℝ)) • z)) / N) Filter.atTop
      (nhds m) := by
  -- Borel–Cantelli for each tolerance `1 / (k + 1)`
  have key : ∀ k : ℕ, ∀ᵐ z ∂ν, ∀ᶠ N : ℕ in atTop,
      |∑ j ∈ Finset.Icc 1 N, h (SL2.aSL (-(j : ℝ)) • z) - N * m| < 1 / ((k : ℝ) + 1) * N := by
    intro k
    have hεk : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    obtain ⟨C, c, hc, H⟩ := G.backward_averages_endpoint h hh hb hunif m hmean hεk Cb hCb
    have hsum : Summable fun N : ℕ => max C 0 * Real.exp (-c * N) := by
      have hgeo : Summable fun N : ℕ => Real.exp (-c) ^ N :=
        summable_geometric_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.2 (by linarith))
      refine (hgeo.mul_left (max C 0)).congr fun N => ?_
      rw [mul_comm (-c) (N : ℝ), Real.exp_natCast_mul]
    have hle : ∀ N : ℕ,
        ν {z | 1 / ((k : ℝ) + 1) * N ≤
          |∑ j ∈ Finset.Icc 1 N, h (SL2.aSL (-(j : ℝ)) • z) - N * m|} ≤
        ENNReal.ofReal (max C 0 * Real.exp (-c * N)) := by
      intro N
      have h1 := H N ν inferInstance hν (hadm N)
      have h2 := h1.trans
        (mul_le_mul_of_nonneg_right (le_max_left C 0) (Real.exp_pos (-c * N)).le)
      rw [← ofReal_measureReal (measure_ne_top ν _)]
      exact ENNReal.ofReal_le_ofReal h2
    have hfin : ∑' N : ℕ, ν {z | 1 / ((k : ℝ) + 1) * N ≤
        |∑ j ∈ Finset.Icc 1 N, h (SL2.aSL (-(j : ℝ)) • z) - N * m|} ≠ ∞ :=
      ne_top_of_le_ne_top hsum.tsum_ofReal_ne_top (tsum_le_tsum hle)
    filter_upwards [ae_eventually_notMem hfin] with z hz
    filter_upwards [hz] with N hN
    exact not_le.1 hN
  filter_upwards [ae_all_iff.2 key] with z hz
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 (hz k)
  refine ⟨max N₀ 1, fun N hN => ?_⟩
  have hN1 : (0 : ℝ) < N := by
    exact_mod_cast lt_of_lt_of_le Nat.one_pos ((le_max_right N₀ 1).trans hN)
  have h1 := hN₀ N ((le_max_left _ _).trans hN)
  have e : (∑ j ∈ Finset.Icc 1 N, h (SL2.aSL (-(j : ℝ)) • z)) / N - m =
      (∑ j ∈ Finset.Icc 1 N, h (SL2.aSL (-(j : ℝ)) • z) - N * m) / N := by
    field_simp
  rw [Real.dist_eq, e, abs_div, abs_of_pos hN1, div_lt_iff₀ hN1]
  exact h1.trans_le (mul_le_mul_of_nonneg_right hk.le hN1.le)

/-! ### Real times -/

/-- shifting the index: `∑_{j<N} F j + F N = F 0 + ∑_{j=1}^N F j` -/
private lemma sum_range_add_eq (F : ℕ → ℝ) (N : ℕ) :
    ∑ j ∈ Finset.range N, F j + F N = F 0 + ∑ j ∈ Finset.Icc 1 N, F j := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_Icc_succ_top (Nat.le_add_left 1 N)]
    ring

/-- `∫_0^N h (a_{-t} z) dt = ∑_{j<N} h₁ (a_{-j} z)` for `h₁ w = ∫_0^1 h (a_{-t} w) dt` -/
private lemma integral_backward_nat {Z : Type*} [MulAction SL(2, ℝ) Z] (h : Z → ℝ) (z : Z)
    (hint : ∀ a c : ℝ, IntervalIntegrable (fun t : ℝ => h (SL2.aSL (-t) • z)) volume a c)
    (N : ℕ) :
    ∫ t in (0 : ℝ)..N, h (SL2.aSL (-t) • z) =
      ∑ j ∈ Finset.range N, ∫ t in (0 : ℝ)..1, h (SL2.aSL (-t) • SL2.aSL (-(j : ℝ)) • z) := by
  have hadj := intervalIntegral.sum_integral_adjacent_intervals (μ := volume)
    (f := fun t : ℝ => h (SL2.aSL (-t) • z)) (a := fun k : ℕ => (k : ℝ)) (n := N)
    (fun k _ => hint _ _)
  simp only [Nat.cast_zero] at hadj
  rw [← hadj]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hshift := intervalIntegral.integral_comp_add_right
    (fun t : ℝ => h (SL2.aSL (-t) • z)) (a := 0) (b := 1) (j : ℝ)
  have e : ∀ t : ℝ, SL2.aSL (-t) • SL2.aSL (-(j : ℝ)) • z = SL2.aSL (-(t + j)) • z := by
    intro t
    rw [← mul_smul, SL2.aSL_mul, neg_add]
  simp only [e]
  rw [hshift, zero_add, Nat.cast_succ, add_comm (1 : ℝ) (j : ℝ)]

/-- **Proposition 4.4 along real times**: `T⁻¹ ∫_0^T h (a_{-t} z) dt → m` for almost every `z`,
deduced from the integer statement applied to the time-averaged test function
`h₁ z = ∫_0^1 h (a_{-t} z) dt`, on which the hypotheses are put. -/
theorem GrowthSetup.ae_tendsto_backward_averages_real {Z ι : Type*} [MetricSpace Z]
    [SecondCountableTopology Z] [MeasurableSpace Z] [BorelSpace Z] [MulAction SL(2, ℝ) Z]
    (G : GrowthSetup Z ι)
    (h : Z → ℝ) {b : ℝ} (hb : ∀ z, |h z| ≤ b)
    (hint : ∀ (z : Z) (a c : ℝ),
      IntervalIntegrable (fun t : ℝ => h (SL2.aSL (-t) • z)) volume a c)
    (hh : Continuous fun z : Z => ∫ t in (0 : ℝ)..1, h (SL2.aSL (-t) • z))
    (hunif : ∀ ε > 0, ∃ δ > 0, ∀ s : ℝ, |s| < δ → ∀ z,
      |(∫ t in (0 : ℝ)..1, h (SL2.aSL (-t) • SL2.uSL s • z)) -
        ∫ t in (0 : ℝ)..1, h (SL2.aSL (-t) • z)| ≤ ε)
    (m : ℝ)
    (hmean : ∀ ν : Measure Z, IsProbabilityMeasure ν →
      (∀ t : ℝ, ν.map (fun z => SL2.uSL t • z) = ν) → ν.map (fun z => SL2.aSL 1 • z) = ν →
      (∀ a, ν {z | G.f a z = ∞} = 0) →
      ∫ z, (∫ t in (0 : ℝ)..1, h (SL2.aSL (-t) • z)) ∂ν = m)
    (Cb : ι → ℝ≥0∞) (hCb : ∀ a, Cb a ≠ ∞) (ν : Measure Z) [IsProbabilityMeasure ν]
    (hν : ∀ t : ℝ, ν.map (fun z => SL2.uSL t • z) = ν)
    (hadm : ∀ N : ℕ, G.toWalkSetup.Admissible Cb N (ν.map fun z => SL2.aSL (-(N : ℝ)) • z)) :
    ∀ᵐ z ∂ν, Filter.Tendsto
      (fun T : ℝ => (∫ t in (0 : ℝ)..T, h (SL2.aSL (-t) • z)) / T) Filter.atTop (nhds m) := by
  -- the time-averaged function is bounded by `b`
  have hb₁ : ∀ z : Z, |∫ t in (0 : ℝ)..1, h (SL2.aSL (-t) • z)| ≤ b := by
    intro z
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
      (f := fun t : ℝ => h (SL2.aSL (-t) • z)) (C := b) fun t _ => hb _
    simpa using this
  have hae := G.ae_tendsto_backward_averages
    (fun z : Z => ∫ t in (0 : ℝ)..1, h (SL2.aSL (-t) • z)) hh hb₁ hunif m hmean Cb hCb ν hν hadm
  filter_upwards [hae] with z hz
  have hb0 : 0 ≤ b := (abs_nonneg _).trans (hb z)
  obtain ⟨S, hS⟩ : ∃ S : ℕ → ℝ, S = fun N : ℕ => ∑ j ∈ Finset.Icc 1 N,
      ∫ t in (0 : ℝ)..1, h (SL2.aSL (-t) • SL2.aSL (-(j : ℝ)) • z) := ⟨_, rfl⟩
  have hz' : Tendsto (fun N : ℕ => S N / N) atTop (𝓝 m) := by
    rw [hS]
    exact hz
  -- the error between the integral up to `T` and the sum up to `⌊T⌋`
  have herr : ∀ T : ℝ, 0 ≤ T →
      |(∫ t in (0 : ℝ)..T, h (SL2.aSL (-t) • z)) - S ⌊T⌋₊| ≤ 3 * b := by
    intro T hT
    have h1 := integral_backward_nat h z (hint z) ⌊T⌋₊
    have h2 := sum_range_add_eq
      (fun j : ℕ => ∫ t in (0 : ℝ)..1, h (SL2.aSL (-t) • SL2.aSL (-(j : ℝ)) • z)) ⌊T⌋₊
    have h3 := intervalIntegral.integral_interval_sub_left (hint z 0 T) (hint z 0 (⌊T⌋₊ : ℝ))
    have h4 : |∫ t in (⌊T⌋₊ : ℝ)..T, h (SL2.aSL (-t) • z)| ≤ b := by
      have := intervalIntegral.norm_integral_le_of_norm_le_const (a := (⌊T⌋₊ : ℝ)) (b := T)
        (f := fun t : ℝ => h (SL2.aSL (-t) • z)) (C := b) fun t _ => hb _
      rw [Real.norm_eq_abs] at this
      have hfl : |T - (⌊T⌋₊ : ℝ)| ≤ 1 := by
        have h5 := Nat.floor_le hT
        have h6 := Nat.lt_floor_add_one T
        rw [abs_le]
        constructor <;> linarith
      exact this.trans (by nlinarith)
    have h5 := hb₁ (SL2.aSL (-((0 : ℕ) : ℝ)) • z)
    have h6 := hb₁ (SL2.aSL (-((⌊T⌋₊ : ℕ) : ℝ)) • z)
    have e : (∫ t in (0 : ℝ)..T, h (SL2.aSL (-t) • z)) - S ⌊T⌋₊ =
        (∫ t in (⌊T⌋₊ : ℝ)..T, h (SL2.aSL (-t) • z)) +
        (∫ t in (0 : ℝ)..1, h (SL2.aSL (-t) • SL2.aSL (-((0 : ℕ) : ℝ)) • z)) -
        ∫ t in (0 : ℝ)..1, h (SL2.aSL (-t) • SL2.aSL (-((⌊T⌋₊ : ℕ) : ℝ)) • z) := by
      rw [hS]
      simp only at h2 ⊢
      linarith
    rw [e]
    rw [abs_le] at h4 h5 h6 ⊢
    constructor <;> linarith [h4.1, h4.2, h5.1, h5.2, h6.1, h6.2]
  -- the main term
  have hmain : Tendsto (fun T : ℝ => S ⌊T⌋₊ / (⌊T⌋₊ : ℝ) * ((⌊T⌋₊ : ℝ) / T)) atTop
      (𝓝 (m * 1)) :=
    (hz'.comp tendsto_nat_floor_atTop).mul tendsto_nat_floor_div_atTop
  -- the error term
  have herr0 : Tendsto
      (fun T : ℝ => ((∫ t in (0 : ℝ)..T, h (SL2.aSL (-t) • z)) - S ⌊T⌋₊) / T) atTop (𝓝 0) := by
    have hlim : Tendsto (fun T : ℝ => 3 * b / T) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    refine squeeze_zero_norm' ?_ hlim
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with T hT
    have hT0 : 0 < T := by linarith
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hT0]
    exact div_le_div_of_nonneg_right (herr T hT0.le) hT0.le
  have hsum := hmain.add herr0
  rw [mul_one, add_zero] at hsum
  refine hsum.congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with T hT
  have hT0 : 0 < T := by linarith
  have hfl : (0 : ℝ) < (⌊T⌋₊ : ℝ) := by
    exact_mod_cast Nat.floor_pos.2 hT
  field_simp
  ring

end RationalBilliards
