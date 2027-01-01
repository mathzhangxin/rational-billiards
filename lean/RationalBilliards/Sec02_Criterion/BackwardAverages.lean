/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec01_Theorems.Arcs

/-!
# Lemma 2.3 (backward averages) and the setup of Section 2.4

For a measure `ρ` on a space with an `SL(2, ℝ)` action write `ρ_s = (a_{-s})_* ρ` (`bwd`), and
`contAvg`, `discAvg` for its backward averages in real and in integer times. On the stratum: the
bound `sup_{s ≥ 0} ∫ sys^{-3/2} dρ_s < ∞` for `ρ ≤ c ν` (`sysmoment`), the same for the heights
`f_N` (`height_moment`), and Lemma 2.3: the backward averages converge to `μ`. Labels are
Definition 2.4, exceptional labels as in Section 2.4 (tex 896–1012).
-/

open MeasureTheory Filter Topology Set Real BoundedContinuousFunction
open scoped Dynamics ENNReal Manifold MatrixGroups

namespace RationalBilliards
namespace BackwardMoments

section General

variable {Y : Type*} [TopologicalSpace Y] [MulAction SL(2, ℝ) Y] [ContinuousSMul SL(2, ℝ) Y]
  [MeasurableSpace Y] [BorelSpace Y] [SecondCountableTopology Y]

omit [SecondCountableTopology Y] in
lemma measurable_smul_const (h : SL(2, ℝ)) : Measurable fun y : Y => h • y :=
  (continuous_const_smul h).measurable

omit [MeasurableSpace Y] [BorelSpace Y] [SecondCountableTopology Y] in
lemma continuous_bwdAct : Continuous fun p : ℝ × Y => SL2.aSL (-p.1) • p.2 :=
  (SL2.continuous_aSL.comp continuous_fst.neg).smul continuous_snd

lemma measurable_bwdAct : Measurable fun p : ℝ × Y => SL2.aSL (-p.1) • p.2 :=
  continuous_bwdAct.measurable

/-- The backward translate `ρ_s = (a_{-s})_* ρ`. -/
noncomputable def bwd (ρ : Measure Y) (s : ℝ) : Measure Y := ρ.map fun y => SL2.aSL (-s) • y

/-- The unnormalized average `∫_a^b ρ_s ds`, as the push-forward of `ds ⊗ ρ` on `(a, b] × Y`
under `(s, y) ↦ a_{-s} y`. -/
noncomputable def segAvg (ρ : Measure Y) (a b : ℝ) : Measure Y :=
  ((volume.restrict (Ioc a b)).prod ρ).map fun p : ℝ × Y => SL2.aSL (-p.1) • p.2

/-- The continuous backward average `S⁻¹ ∫_0^S ρ_s ds`. -/
noncomputable def contAvg (ρ : Measure Y) (S : ℝ) : Measure Y :=
  (ENNReal.ofReal S)⁻¹ • segAvg ρ 0 S

/-- The discrete backward average `N⁻¹ ∑_{j=1}^N ρ_j`. -/
noncomputable def discAvg (ρ : Measure Y) (N : ℕ) : Measure Y :=
  (N : ℝ≥0∞)⁻¹ • ∑ j ∈ Finset.range N, bwd ρ ((j : ℝ) + 1)

omit [SecondCountableTopology Y] in
lemma bwd_apply (ρ : Measure Y) (s : ℝ) {E : Set Y} (hE : MeasurableSet E) :
    bwd ρ s E = ρ ((fun y => SL2.aSL (-s) • y) ⁻¹' E) :=
  Measure.map_apply (measurable_smul_const _) hE

omit [SecondCountableTopology Y] in
lemma lintegral_bwd (ρ : Measure Y) (s : ℝ) {f : Y → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ y, f y ∂(bwd ρ s) = ∫⁻ y, f (SL2.aSL (-s) • y) ∂ρ :=
  lintegral_map hf (measurable_smul_const _)

omit [SecondCountableTopology Y] in
instance (ρ : Measure Y) [IsProbabilityMeasure ρ] (s : ℝ) : IsProbabilityMeasure (bwd ρ s) :=
  by unfold bwd; infer_instance

omit [SecondCountableTopology Y] in
instance (ρ : Measure Y) [IsFiniteMeasure ρ] (s : ℝ) : IsFiniteMeasure (bwd ρ s) :=
  by unfold bwd; infer_instance

lemma segAvg_apply (ρ : Measure Y) [SFinite ρ] (a b : ℝ) {E : Set Y} (hE : MeasurableSet E) :
    segAvg ρ a b E = ∫⁻ s in Ioc a b, bwd ρ s E := by
  rw [segAvg, Measure.map_apply measurable_bwdAct hE, Measure.prod_apply (measurable_bwdAct hE)]
  refine lintegral_congr fun s => ?_
  rw [bwd_apply ρ s hE]
  rfl

lemma lintegral_segAvg (ρ : Measure Y) [SFinite ρ] (a b : ℝ) {f : Y → ℝ≥0∞}
    (hf : Measurable f) :
    ∫⁻ y, f y ∂(segAvg ρ a b) = ∫⁻ s in Ioc a b, ∫⁻ y, f y ∂(bwd ρ s) := by
  rw [segAvg, lintegral_map hf measurable_bwdAct,
    lintegral_prod (f := fun p : ℝ × Y => f (SL2.aSL (-p.1) • p.2))
      (hf.comp measurable_bwdAct).aemeasurable]
  refine lintegral_congr fun s => ?_
  rw [lintegral_bwd ρ s hf]

lemma segAvg_univ (ρ : Measure Y) [IsProbabilityMeasure ρ] {a b : ℝ} :
    segAvg ρ a b univ = ENNReal.ofReal (b - a) := by
  rw [segAvg_apply ρ a b MeasurableSet.univ]
  simp

instance (ρ : Measure Y) [IsFiniteMeasure ρ] (a b : ℝ) : IsFiniteMeasure (segAvg ρ a b) := by
  have : IsFiniteMeasure (volume.restrict (Ioc a b)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
  rw [segAvg]
  infer_instance

lemma isProbabilityMeasure_contAvg (ρ : Measure Y) [IsProbabilityMeasure ρ] {S : ℝ}
    (hS : 0 < S) : IsProbabilityMeasure (contAvg ρ S) := by
  constructor
  rw [contAvg, smul_apply, segAvg_univ, sub_zero, smul_eq_mul]
  exact ENNReal.inv_mul_cancel (by simpa using hS) ENNReal.ofReal_ne_top

omit [TopologicalSpace Y] [ContinuousSMul SL(2, ℝ) Y] [BorelSpace Y]
  [SecondCountableTopology Y] in
lemma isProbabilityMeasure_discAvg (ρ : Measure Y) [IsProbabilityMeasure ρ] {N : ℕ}
    (hN : 0 < N) : IsProbabilityMeasure (discAvg ρ N) := by
  constructor
  rw [discAvg, smul_apply, sum_apply]
  simp only [measure_univ, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
    smul_eq_mul]
  exact ENNReal.inv_mul_cancel (by simpa using hN.ne') (ENNReal.natCast_ne_top N)

/-! ### Integrals of bounded continuous functions -/

/-- `g_φ(s) = ∫ φ dρ_s`. -/
noncomputable def gφ (ρ : Measure Y) (φ : Y →ᵇ ℝ) (s : ℝ) : ℝ :=
  ∫ y, φ (SL2.aSL (-s) • y) ∂ρ

omit [MeasurableSpace Y] [BorelSpace Y] [SecondCountableTopology Y] in
lemma continuous_smul_aSL (φ : Y →ᵇ ℝ) (y : Y) : Continuous fun s : ℝ => φ (SL2.aSL (-s) • y) :=
  φ.continuous.comp ((SL2.continuous_aSL.comp continuous_neg).smul continuous_const)

omit [ContinuousSMul SL(2, ℝ) Y] [BorelSpace Y] [SecondCountableTopology Y] in
lemma abs_gφ_le (ρ : Measure Y) [IsProbabilityMeasure ρ] (φ : Y →ᵇ ℝ) (s : ℝ) :
    |gφ ρ φ s| ≤ ‖φ‖ := by
  have h := norm_integral_le_of_norm_le_const (μ := ρ) (C := ‖φ‖)
    (f := fun y => φ (SL2.aSL (-s) • y)) (Eventually.of_forall fun y => φ.norm_coe_le_norm _)
  simpa [gφ, Real.norm_eq_abs] using h

omit [SecondCountableTopology Y] in
lemma continuous_gφ (ρ : Measure Y) [IsFiniteMeasure ρ] (φ : Y →ᵇ ℝ) :
    Continuous (gφ ρ φ) := by
  refine continuous_of_dominated (bound := fun _ => ‖φ‖) (fun s => ?_)
    (fun s => Eventually.of_forall fun y => φ.norm_coe_le_norm _) (integrable_const _)
    (Eventually.of_forall fun y => continuous_smul_aSL φ y)
  exact (φ.continuous.comp (continuous_const_smul _)).aestronglyMeasurable

lemma integral_segAvg (ρ : Measure Y) [IsFiniteMeasure ρ] (φ : Y →ᵇ ℝ) {a b : ℝ} (hab : a ≤ b) :
    ∫ y, φ y ∂(segAvg ρ a b) = ∫ s in a..b, gφ ρ φ s := by
  have : IsFiniteMeasure (volume.restrict (Ioc a b)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
  rw [segAvg, integral_map measurable_bwdAct.aemeasurable φ.continuous.aestronglyMeasurable,
    intervalIntegral.integral_of_le hab]
  have hint : Integrable (fun p : ℝ × Y => φ (SL2.aSL (-p.1) • p.2))
      ((volume.restrict (Ioc a b)).prod ρ) :=
    Integrable.of_bound (C := ‖φ‖)
      (φ.continuous.comp continuous_bwdAct).aestronglyMeasurable
      (Eventually.of_forall fun p => φ.norm_coe_le_norm _)
  rw [integral_prod _ hint]
  rfl

lemma integral_contAvg (ρ : Measure Y) [IsFiniteMeasure ρ] (φ : Y →ᵇ ℝ) {S : ℝ} (hS : 0 < S) :
    ∫ y, φ y ∂(contAvg ρ S) = S⁻¹ * ∫ s in (0 : ℝ)..S, gφ ρ φ s := by
  rw [contAvg, integral_smul_measure, integral_segAvg ρ φ hS.le, ENNReal.toReal_inv,
    ENNReal.toReal_ofReal hS.le, smul_eq_mul]

/-- Translating the test function by `a_t` shifts the time interval. -/
lemma integral_smul_contAvg (ρ : Measure Y) [IsFiniteMeasure ρ] (φ : Y →ᵇ ℝ) {S : ℝ}
    (hS : 0 < S) (t : ℝ) :
    ∫ y, φ (SL2.aSL t • y) ∂(contAvg ρ S) = S⁻¹ * ∫ s in -t..S - t, gφ ρ φ s := by
  let ψ : Y →ᵇ ℝ := φ.compContinuous ⟨fun y => SL2.aSL t • y, continuous_const_smul _⟩
  have h1 : ∫ y, φ (SL2.aSL t • y) ∂(contAvg ρ S) = ∫ y, ψ y ∂(contAvg ρ S) := rfl
  rw [h1, integral_contAvg ρ ψ hS]
  congr 1
  have h2 : ∀ s, gφ ρ ψ s = gφ ρ φ (s - t) := by
    intro s
    unfold gφ
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    change φ (SL2.aSL t • SL2.aSL (-s) • y) = φ (SL2.aSL (-(s - t)) • y)
    rw [← mul_smul, SL2.aSL_mul]
    ring_nf
  simp_rw [h2]
  rw [intervalIntegral.integral_comp_sub_right (fun s => gφ ρ φ s) t]
  simp

/-- The averaged measures are asymptotically invariant under `a_t`. -/
lemma tendsto_integral_smul_contAvg_sub (ρ : Measure Y) [IsProbabilityMeasure ρ] (φ : Y →ᵇ ℝ)
    (t : ℝ) :
    Tendsto (fun S : ℝ => ∫ y, φ (SL2.aSL t • y) ∂(contAvg ρ S) - ∫ y, φ y ∂(contAvg ρ S))
      atTop (𝓝 0) := by
  have hg := continuous_gφ ρ φ
  have hii : ∀ a b : ℝ, IntervalIntegrable (gφ ρ φ) volume a b :=
    fun a b => hg.intervalIntegrable a b
  have hbd : ∀ a b : ℝ, |∫ s in a..b, gφ ρ φ s| ≤ ‖φ‖ * |b - a| := fun a b => by
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := b)
      (C := ‖φ‖) (f := gφ ρ φ) fun s _ => by
        rw [Real.norm_eq_abs]; exact abs_gφ_le ρ φ s
    simpa [Real.norm_eq_abs] using this
  have key : ∀ S : ℝ, 0 < S →
      |∫ y, φ (SL2.aSL t • y) ∂(contAvg ρ S) - ∫ y, φ y ∂(contAvg ρ S)| ≤
        S⁻¹ * (2 * ‖φ‖ * |t|) := by
    intro S hS
    rw [integral_smul_contAvg ρ φ hS, integral_contAvg ρ φ hS, ← mul_sub, abs_mul,
      abs_of_pos (inv_pos.2 hS)]
    refine mul_le_mul_of_nonneg_left ?_ (inv_pos.2 hS).le
    have e1 := intervalIntegral.integral_add_adjacent_intervals (hii (-t) 0) (hii 0 (S - t))
    have e2 := intervalIntegral.integral_add_adjacent_intervals (hii 0 (S - t)) (hii (S - t) S)
    have hd : (∫ s in -t..S - t, gφ ρ φ s) - ∫ s in (0 : ℝ)..S, gφ ρ φ s =
        (∫ s in -t..0, gφ ρ φ s) - ∫ s in S - t..S, gφ ρ φ s := by
      linarith
    rw [hd]
    calc |(∫ s in -t..0, gφ ρ φ s) - ∫ s in S - t..S, gφ ρ φ s|
        ≤ |∫ s in -t..0, gφ ρ φ s| + |∫ s in S - t..S, gφ ρ φ s| := abs_sub _ _
      _ ≤ ‖φ‖ * |0 - -t| + ‖φ‖ * |S - (S - t)| := add_le_add (hbd _ _) (hbd _ _)
      _ = 2 * ‖φ‖ * |t| := by
          rw [zero_sub, neg_neg, sub_sub_cancel]; ring
  have hlim : Tendsto (fun S : ℝ => S⁻¹ * (2 * ‖φ‖ * |t|)) atTop (𝓝 0) := by
    simpa using tendsto_inv_atTop_zero.mul_const (2 * ‖φ‖ * |t|)
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [eventually_gt_atTop 0] with S hS
  rw [Real.norm_eq_abs]
  exact key S hS

/-! ### Moments over real times -/

omit [SecondCountableTopology Y] in
/-- **Bounded distortion over one unit of time**: bounds at integer times give bounds at all real
times `s ≥ 0`. -/
theorem lintegral_bwd_le_of_nat (ρ : Measure Y) {F : Y → ℝ≥0∞} (hF : Measurable F)
    {K C : ℝ≥0∞} (hK : ∀ r ∈ Icc (0 : ℝ) 1, ∀ x, F (SL2.aSL (-r) • x) ≤ K * F x)
    (hC : ∀ j : ℕ, ∫⁻ y, F y ∂(bwd ρ j) ≤ C) {s : ℝ} (hs : 0 ≤ s) :
    ∫⁻ y, F y ∂(bwd ρ s) ≤ K * C := by
  set j := ⌊s⌋₊ with hj
  set r : ℝ := s - j with hr_def
  have hr : r ∈ Icc (0 : ℝ) 1 :=
    ⟨sub_nonneg.2 (Nat.floor_le hs), by have := Nat.lt_floor_add_one s; linarith⟩
  rw [lintegral_bwd ρ s hF]
  have hsplit : ∀ y : Y, SL2.aSL (-s) • y = SL2.aSL (-r) • SL2.aSL (-(j : ℝ)) • y := by
    intro y
    rw [← mul_smul, SL2.aSL_mul]
    congr 2
    rw [hr_def]
    ring
  calc ∫⁻ y, F (SL2.aSL (-s) • y) ∂ρ ≤ ∫⁻ y, K * F (SL2.aSL (-(j : ℝ)) • y) ∂ρ :=
        lintegral_mono fun y => by rw [hsplit]; exact hK r hr _
    _ = K * ∫⁻ y, F y ∂(bwd ρ j) := by
        rw [lintegral_bwd ρ _ hF]
        exact lintegral_const_mul K (hF.comp (measurable_smul_const _))
    _ ≤ K * C := by gcongr; exact hC j

omit [SecondCountableTopology Y] in
/-- Domination by a multiple of `ν` passes to all backward translates. -/
theorem lintegral_bwd_le_of_le_smul {ρ ν : Measure Y} {c : ℝ≥0∞} (hρν : ρ ≤ c • ν) {F : Y → ℝ≥0∞}
    (hF : Measurable F) (s : ℝ) :
    ∫⁻ y, F y ∂(bwd ρ s) ≤ c * ∫⁻ y, F y ∂(bwd ν s) := by
  rw [lintegral_bwd ρ s hF, lintegral_bwd ν s hF]
  calc ∫⁻ y, F (SL2.aSL (-s) • y) ∂ρ ≤ ∫⁻ y, F (SL2.aSL (-s) • y) ∂(c • ν) :=
        lintegral_mono' hρν le_rfl
    _ = c * ∫⁻ y, F (SL2.aSL (-s) • y) ∂ν := lintegral_smul_measure c _

/-- Bounds at all times `s ≥ 0` pass to the continuous averages. -/
theorem lintegral_contAvg_le (ρ : Measure Y) [SFinite ρ] {F : Y → ℝ≥0∞} (hF : Measurable F)
    {B : ℝ≥0∞} (hB : ∀ s : ℝ, 0 ≤ s → ∫⁻ y, F y ∂(bwd ρ s) ≤ B) {S : ℝ} (hS : 0 < S) :
    ∫⁻ y, F y ∂(contAvg ρ S) ≤ B := by
  rw [contAvg, lintegral_smul_measure, lintegral_segAvg ρ 0 S hF]
  have h1 : ∫⁻ s in Ioc 0 S, ∫⁻ y, F y ∂(bwd ρ s) ≤ ∫⁻ _s in Ioc 0 S, B :=
    setLIntegral_mono' measurableSet_Ioc fun s hs => hB s hs.1.le
  rw [setLIntegral_const, Real.volume_Ioc, sub_zero] at h1
  have hS' : ENNReal.ofReal S ≠ 0 := by simpa using hS
  calc (ENNReal.ofReal S)⁻¹ * ∫⁻ s in Ioc 0 S, ∫⁻ y, F y ∂(bwd ρ s)
      ≤ (ENNReal.ofReal S)⁻¹ * (B * ENNReal.ofReal S) := by gcongr
    _ = B := by
        rw [mul_comm B, ← mul_assoc, ENNReal.inv_mul_cancel hS' ENNReal.ofReal_ne_top, one_mul]

omit [TopologicalSpace Y] [ContinuousSMul SL(2, ℝ) Y] [BorelSpace Y]
  [SecondCountableTopology Y] in
/-- Bounds at integer times pass to the discrete averages. -/
theorem lintegral_discAvg_le (ρ : Measure Y) {F : Y → ℝ≥0∞} {B : ℝ≥0∞}
    (hB : ∀ j : ℕ, ∫⁻ y, F y ∂(bwd ρ j) ≤ B) {N : ℕ} (hN : 0 < N) :
    ∫⁻ y, F y ∂(discAvg ρ N) ≤ B := by
  rw [discAvg, lintegral_smul_measure, lintegral_finsetSum_measure]
  have h1 : ∑ j ∈ Finset.range N, ∫⁻ y, F y ∂(bwd ρ ((j : ℝ) + 1)) ≤ ∑ _j ∈ Finset.range N, B :=
    Finset.sum_le_sum fun j _ => by
      have := hB (j + 1)
      rwa [Nat.cast_succ] at this
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h1
  have hN' : (N : ℝ≥0∞) ≠ 0 := by simpa using hN.ne'
  calc (N : ℝ≥0∞)⁻¹ * ∑ j ∈ Finset.range N, ∫⁻ y, F y ∂(bwd ρ ((j : ℝ) + 1))
      ≤ (N : ℝ≥0∞)⁻¹ * (N * B) := by gcongr
    _ = B := by rw [← mul_assoc, ENNReal.inv_mul_cancel hN' (ENNReal.natCast_ne_top N), one_mul]

omit [TopologicalSpace Y] [ContinuousSMul SL(2, ℝ) Y] [MeasurableSpace Y] [BorelSpace Y]
  [SecondCountableTopology Y] in
/-- **Finitely many applications of the local comparison**: a distortion bound for group elements
near the identity gives a distortion bound for `a_{-r}`, `0 ≤ r ≤ 1`. -/
theorem exists_pow_distortion {F : Y → ℝ≥0∞} {σ : ℝ≥0∞}
    (h : ∀ᶠ g : SL(2, ℝ) in 𝓝 1, ∀ x : Y, F (g • x) ≤ σ * F x) :
    ∃ n : ℕ, ∀ r ∈ Icc (0 : ℝ) 1, ∀ x : Y, F (SL2.aSL (-r) • x) ≤ σ ^ n * F x := by
  have hc : Tendsto SL2.aSL (𝓝 0) (𝓝 1) := by
    have := SL2.continuous_aSL.tendsto 0
    rwa [SL2.aSL_zero] at this
  obtain ⟨δ, hδ, hδV⟩ := Metric.eventually_nhds_iff.1 (hc.eventually h)
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / δ)
  have hn0 : (0 : ℝ) < n := lt_trans (by positivity) hn
  refine ⟨n, fun r hr x => ?_⟩
  set t : ℝ := -r / n with ht_def
  have ht : dist t 0 < δ := by
    rw [dist_zero_right, Real.norm_eq_abs, ht_def, abs_div, abs_neg, abs_of_nonneg hr.1,
      abs_of_pos hn0, div_lt_iff₀ hn0]
    rw [div_lt_iff₀ hδ] at hn
    linarith [hr.2]
  have key : ∀ k : ℕ, F (SL2.aSL (k * t) • x) ≤ σ ^ k * F x := by
    intro k
    induction k with
    | zero => simp [SL2.aSL_zero]
    | succ k ih =>
      have e : SL2.aSL (((k + 1 : ℕ) : ℝ) * t) • x = SL2.aSL t • SL2.aSL (k * t) • x := by
        rw [← mul_smul, SL2.aSL_mul]
        congr 2
        push_cast
        ring
      rw [e, pow_succ]
      calc F (SL2.aSL t • SL2.aSL (↑k * t) • x) ≤ σ * F (SL2.aSL (↑k * t) • x) := hδV ht _
        _ ≤ σ * (σ ^ k * F x) := by gcongr
        _ = σ ^ k * σ * F x := by ring
  have := key n
  rwa [show (n : ℝ) * t = -r by rw [ht_def]; field_simp] at this

omit [MulAction SL(2, ℝ) Y] [ContinuousSMul SL(2, ℝ) Y] [BorelSpace Y]
  [SecondCountableTopology Y] in
/-- **Tightness from a proper function with bounded integrals** (Markov's inequality). -/
theorem isTightMeasureSet_of_lintegral_le {F₀ : Y → ℝ≥0∞} (hF₀m : Measurable F₀)
    (hcomp : ∀ ℓ : ℝ≥0∞, ℓ ≠ ∞ → IsCompact {x | F₀ x ≤ ℓ}) {B : ℝ≥0∞} (hB : B ≠ ∞)
    (S : Set (Measure Y)) (hS : ∀ m ∈ S, ∫⁻ y, F₀ y ∂m ≤ B) : IsTightMeasureSet S := by
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
  intro ε hε
  by_cases hε' : ε = ∞
  · exact ⟨∅, isCompact_empty, fun m _ => hε' ▸ le_top⟩
  set L : ℝ≥0∞ := B / ε + 1 with hL
  have hLtop : L ≠ ∞ :=
    ENNReal.add_ne_top.2 ⟨ENNReal.div_ne_top hB hε.ne', ENNReal.one_ne_top⟩
  have hL0 : L ≠ 0 := (lt_of_lt_of_le zero_lt_one le_add_self).ne'
  refine ⟨{x | F₀ x ≤ L}, hcomp L hLtop, fun m hm => ?_⟩
  calc m {x | F₀ x ≤ L}ᶜ ≤ m {x | L ≤ F₀ x} :=
        measure_mono (fun x (hx : ¬ F₀ x ≤ L) => (not_le.1 hx).le)
    _ ≤ (∫⁻ y, F₀ y ∂m) / L := meas_ge_le_lintegral_div hF₀m.aemeasurable hL0 hLtop
    _ ≤ B / L := ENNReal.div_le_div_right (hS m hm) L
    _ ≤ ε := by
        apply ENNReal.div_le_of_le_mul
        calc B = ε * (B / ε) := (ENNReal.mul_div_cancel hε.ne' hε').symm
          _ ≤ ε * L := by gcongr; exact le_self_add

/-! ### Invariance of the averaged measures -/

lemma uSL_mul_aSL' (s t : ℝ) :
    SL2.uSL s * SL2.aSL t = SL2.aSL t * SL2.uSL (Real.exp (-2 * t) * s) := by
  apply Subtype.ext
  change SL2.u s * SL2.a t = SL2.a t * SL2.u (Real.exp (-2 * t) * s)
  ext i j
  fin_cases i <;> fin_cases j <;> simp [SL2.u, SL2.a, Matrix.mul_apply, Fin.sum_univ_two]
  rw [← mul_assoc, ← Real.exp_add]
  ring_nf

omit [SecondCountableTopology Y] in
/-- **Normalization of `U`**: the backward translates of a `U`-invariant measure are
`U`-invariant. -/
lemma map_uSL_bwd (ρ : Measure Y) (hU : ∀ σ : ℝ, ρ.map (fun y => SL2.uSL σ • y) = ρ) (s σ : ℝ) :
    (bwd ρ s).map (fun y => SL2.uSL σ • y) = bwd ρ s := by
  rw [bwd, Measure.map_map (measurable_smul_const _) (measurable_smul_const _)]
  have e : ((fun y : Y => SL2.uSL σ • y) ∘ fun y => SL2.aSL (-s) • y) =
      (fun y => SL2.aSL (-s) • y) ∘ fun y => SL2.uSL (Real.exp (-2 * -s) * σ) • y := by
    funext y
    simp only [Function.comp_apply, ← mul_smul, uSL_mul_aSL']
  rw [e, ← Measure.map_map (measurable_smul_const _) (measurable_smul_const _), hU]

lemma map_segAvg_of_forall (ρ : Measure Y) [SFinite ρ] (a b : ℝ) (h : SL(2, ℝ))
    (hh : ∀ s, (bwd ρ s).map (fun y => h • y) = bwd ρ s) :
    (segAvg ρ a b).map (fun y => h • y) = segAvg ρ a b := by
  ext E hE
  rw [Measure.map_apply (measurable_smul_const h) hE,
    segAvg_apply _ _ _ (measurable_smul_const h hE), segAvg_apply _ _ _ hE]
  refine lintegral_congr fun s => ?_
  rw [← Measure.map_apply (measurable_smul_const h) hE, hh]

lemma map_contAvg_of_forall (ρ : Measure Y) [SFinite ρ] (S : ℝ) (h : SL(2, ℝ))
    (hh : ∀ s, (bwd ρ s).map (fun y => h • y) = bwd ρ s) :
    (contAvg ρ S).map (fun y => h • y) = contAvg ρ S := by
  rw [contAvg, Measure.map_smul, map_segAvg_of_forall ρ 0 S h hh]
  exact (measurable_smul_const h).aemeasurable

omit [SecondCountableTopology Y] in
lemma map_discAvg_of_forall (ρ : Measure Y) (N : ℕ) (h : SL(2, ℝ))
    (hh : ∀ s, (bwd ρ s).map (fun y => h • y) = bwd ρ s) :
    (discAvg ρ N).map (fun y => h • y) = discAvg ρ N := by
  ext E hE
  rw [Measure.map_apply (measurable_smul_const h) hE, discAvg, smul_apply, smul_apply,
    sum_apply, sum_apply]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Measure.map_apply (measurable_smul_const h) hE, hh]

end General

/-! ### Convergence of the backward averages (abstract form) -/

section Convergence

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [TopologicalSpace.PseudoMetrizableSpace Y]
  [SecondCountableTopology Y] [MulAction SL(2, ℝ) Y] [ContinuousSMul SL(2, ℝ) Y]
  [MeasurableSpace Y] [BorelSpace Y]

/-- The continuous average as a probability measure (for `S ≤ 0` it is `ρ`, a junk value). -/
noncomputable def contAvgP (ρ : Measure Y) [IsProbabilityMeasure ρ] (S : ℝ) :
    ProbabilityMeasure Y :=
  if hS : 0 < S then ⟨contAvg ρ S, isProbabilityMeasure_contAvg ρ hS⟩ else ⟨ρ, inferInstance⟩

omit [T2Space Y] [TopologicalSpace.PseudoMetrizableSpace Y] in
lemma coe_contAvgP (ρ : Measure Y) [IsProbabilityMeasure ρ] {S : ℝ} (hS : 0 < S) :
    (contAvgP ρ S : Measure Y) = contAvg ρ S := by
  simp [contAvgP, hS]

/-- The discrete average as a probability measure (for `N = 0` it is `ρ`, a junk value). -/
noncomputable def discAvgP (ρ : Measure Y) [IsProbabilityMeasure ρ] (N : ℕ) :
    ProbabilityMeasure Y :=
  if hN : 0 < N then ⟨discAvg ρ N, isProbabilityMeasure_discAvg ρ hN⟩ else ⟨ρ, inferInstance⟩

omit [TopologicalSpace Y] [T2Space Y] [TopologicalSpace.PseudoMetrizableSpace Y]
  [SecondCountableTopology Y] [ContinuousSMul SL(2, ℝ) Y] [BorelSpace Y] in
lemma coe_discAvgP (ρ : Measure Y) [IsProbabilityMeasure ρ] {N : ℕ} (hN : 0 < N) :
    (discAvgP ρ N : Measure Y) = discAvg ρ N := by
  simp [discAvgP, hN]

omit [T2Space Y] [SecondCountableTopology Y] [MulAction SL(2, ℝ) Y]
  [ContinuousSMul SL(2, ℝ) Y] in
/-- A weak limit of measures invariant under a continuous map is invariant. -/
lemma map_eq_of_tendsto {ζs : ℕ → ProbabilityMeasure Y} {ζ : ProbabilityMeasure Y}
    (hlim : Tendsto ζs atTop (𝓝 ζ)) {f : Y → Y} (hf : Continuous f)
    (hinv : ∀ n, (ζs n : Measure Y).map f = ζs n) : (ζ : Measure Y).map f = ζ := by
  have h1 := ((ProbabilityMeasure.continuous_map hf).tendsto ζ).comp hlim
  have h2 : ((fun ν : ProbabilityMeasure Y => ν.map f) ∘ ζs) = ζs :=
    funext fun n => Subtype.ext (hinv n)
  rw [h2] at h1
  exact congrArg Subtype.val (tendsto_nhds_unique hlim h1).symm

omit [T2Space Y] [TopologicalSpace.PseudoMetrizableSpace Y] [SecondCountableTopology Y] in
lemma bwd_compl_eq_zero (ρ : Measure Y) {M : Set Y} (hM : IsClosed M) (hρM : ρ Mᶜ = 0)
    (hMinv : ∀ (h : SL(2, ℝ)) (y : Y), y ∈ M → h • y ∈ M) (s : ℝ) : bwd ρ s Mᶜ = 0 := by
  rw [bwd_apply ρ s hM.measurableSet.compl]
  refine measure_mono_null (fun y hy => ?_) hρM
  intro hyM
  exact hy (hMinv _ _ hyM)

omit [T2Space Y] [TopologicalSpace.PseudoMetrizableSpace Y] in
lemma contAvg_compl_eq_zero (ρ : Measure Y) [SFinite ρ] {M : Set Y} (hM : IsClosed M)
    (hρM : ρ Mᶜ = 0) (hMinv : ∀ (h : SL(2, ℝ)) (y : Y), y ∈ M → h • y ∈ M) (S : ℝ) :
    contAvg ρ S Mᶜ = 0 := by
  rw [contAvg, smul_apply, segAvg_apply ρ 0 S hM.measurableSet.compl]
  simp [bwd_compl_eq_zero ρ hM hρM hMinv]

/-- **Lemma 2.3, continuous averages, abstract form.**  Let `ρ` be a `U`-invariant probability
measure on a closed invariant set `M`, with uniformly bounded integrals along `ρ_s`, `s ≥ 0`, of a
proper function `F₀` (tightness) and of lower semicontinuous functions `Φ i`.  Suppose that every
probability measure on `M` invariant under `U` and under the diagonal group, with finite
integrals of all `Φ i`, equals `μ` (`hclass`, the classification step; on the stratum it is
proved in `classification` below from [EMM15, Thm 1.3]).  Then `S⁻¹ ∫_0^S ρ_s ds → μ`. -/
theorem tendsto_contAvgP (ρ : Measure Y) [IsProbabilityMeasure ρ]
    (hU : ∀ σ : ℝ, ρ.map (fun y => SL2.uSL σ • y) = ρ)
    {M : Set Y} (hM : IsClosed M) (hρM : ρ Mᶜ = 0)
    (hMinv : ∀ (h : SL(2, ℝ)) (y : Y), y ∈ M → h • y ∈ M)
    {F₀ : Y → ℝ≥0∞} (hF₀m : Measurable F₀) (hF₀c : ∀ ℓ : ℝ≥0∞, ℓ ≠ ∞ → IsCompact {x | F₀ x ≤ ℓ})
    {B₀ : ℝ≥0∞} (hB₀ : B₀ ≠ ∞) (hF₀b : ∀ s : ℝ, 0 ≤ s → ∫⁻ y, F₀ y ∂(bwd ρ s) ≤ B₀)
    {ι : Type*} (Φ : ι → Y → ℝ≥0∞) (hΦ : ∀ i, LowerSemicontinuous (Φ i))
    (hΦb : ∀ i, ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ s : ℝ, 0 ≤ s → ∫⁻ y, Φ i y ∂(bwd ρ s) ≤ C)
    (μ : ProbabilityMeasure Y)
    (hclass : ∀ ζ : Measure Y, IsProbabilityMeasure ζ → ζ Mᶜ = 0 →
      (∀ σ : ℝ, ζ.map (fun y => SL2.uSL σ • y) = ζ) →
      (∀ t : ℝ, ζ.map (fun y => SL2.aSL t • y) = ζ) →
      (∀ i, ∫⁻ y, Φ i y ∂ζ ≠ ∞) → ζ = μ) :
    Tendsto (contAvgP ρ) atTop (𝓝 μ) := by
  classical
  apply tendsto_of_subseq_tendsto
  intro ns hns
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hns.eventually (eventually_gt_atTop 0))
  set ts : ℕ → ℝ := fun n => ns (n + N) with hts_def
  have hts : ∀ n, 0 < ts n := fun n => hN (n + N) (Nat.le_add_left N n)
  have htsTop : Tendsto ts atTop atTop := hns.comp (tendsto_add_atTop_nat N)
  have hSt : IsTightMeasureSet
      {((ρ' : ProbabilityMeasure Y) : Measure Y) | ρ' ∈ range fun n => contAvgP ρ (ts n)} := by
    refine isTightMeasureSet_of_lintegral_le hF₀m hF₀c hB₀ _ ?_
    rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩
    rw [coe_contAvgP ρ (hts n)]
    exact lintegral_contAvg_le ρ hF₀m hF₀b (hts n)
  have hcomp := isCompact_closure_of_isTightMeasureSet hSt
  obtain ⟨ζ, -, φ', hφ', hlim⟩ :=
    hcomp.tendsto_subseq (fun n => subset_closure (mem_range_self n))
  suffices hζ : ζ = μ by
    refine ⟨fun n => φ' n + N, ?_⟩
    rw [← hζ]
    exact hlim
  set τ : ℕ → ℝ := fun n => ts (φ' n) with hτdef
  have hτ : ∀ n, 0 < τ n := fun n => hts _
  have hτTop : Tendsto τ atTop atTop := htsTop.comp hφ'.tendsto_atTop
  have hlim' : Tendsto (fun n => contAvgP ρ (τ n)) atTop (𝓝 ζ) := hlim
  have hcoe : ∀ n, (contAvgP ρ (τ n) : Measure Y) = contAvg ρ (τ n) :=
    fun n => coe_contAvgP ρ (hτ n)
  refine Subtype.ext (hclass ζ inferInstance ?_ ?_ ?_ ?_)
  · -- the limit is carried by `M`
    have h1 := ProbabilityMeasure.le_liminf_measure_open_of_tendsto hlim' hM.isOpen_compl
    have h2 : ∀ n, (contAvgP ρ (τ n) : Measure Y) Mᶜ = 0 := fun n => by
      rw [hcoe]
      exact contAvg_compl_eq_zero ρ hM hρM hMinv _
    simp only [h2, liminf_const] at h1
    exact le_antisymm h1 bot_le
  · -- invariance under `U` (normalization of `U`)
    intro σ
    refine map_eq_of_tendsto hlim' (continuous_const_smul (SL2.uSL σ)) fun n => ?_
    rw [hcoe]
    exact map_contAvg_of_forall ρ _ _ fun s => map_uSL_bwd ρ hU s σ
  · -- invariance under the diagonal group (translation of the averaging interval)
    intro t
    apply ext_of_forall_integral_eq_of_IsFiniteMeasure
    intro φ
    rw [integral_map (continuous_const_smul _).measurable.aemeasurable
      φ.continuous.aestronglyMeasurable]
    let φt : Y →ᵇ ℝ := φ.compContinuous ⟨fun y => SL2.aSL t • y, continuous_const_smul _⟩
    have hw := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hlim'
    have L1 : Tendsto (fun n => ∫ y, φ (SL2.aSL t • y) ∂(contAvg ρ (τ n))) atTop
        (𝓝 (∫ y, φ (SL2.aSL t • y) ∂(ζ : Measure Y))) := by
      have := hw φt
      simp only [hcoe] at this
      exact this
    have L2 : Tendsto (fun n => ∫ y, φ y ∂(contAvg ρ (τ n))) atTop
        (𝓝 (∫ y, φ y ∂(ζ : Measure Y))) := by
      have := hw φ
      simp only [hcoe] at this
      exact this
    have L3 := (tendsto_integral_smul_contAvg_sub ρ φ t).comp hτTop
    have L4 := L1.sub L2
    have := tendsto_nhds_unique L4 L3
    linarith
  · -- finite integrals of the lower semicontinuous functions
    intro i
    obtain ⟨C, hC, hCb⟩ := hΦb i
    have hA := lintegral_le_liminf_of_lowerSemicontinuous hlim' (hΦ i)
    refine ne_top_of_le_ne_top hC (hA.trans ?_)
    refine liminf_le_of_frequently_le' (Eventually.frequently (Eventually.of_forall fun n => ?_))
    rw [hcoe]
    exact lintegral_contAvg_le ρ (hΦ i).measurable hCb (hτ n)

/-! ### The discrete averages -/

omit [T2Space Y] [TopologicalSpace.PseudoMetrizableSpace Y] [SecondCountableTopology Y] in
lemma gφ_bwd (ρ : Measure Y) (φ : Y →ᵇ ℝ) (s c : ℝ) :
    gφ (bwd ρ c) φ s = gφ ρ φ (s + c) := by
  unfold gφ bwd
  rw [integral_map (f := fun y => φ (SL2.aSL (-s) • y)) (measurable_smul_const _).aemeasurable
    (φ.continuous.comp (continuous_const_smul _)).aestronglyMeasurable]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  change φ (SL2.aSL (-s) • SL2.aSL (-c) • y) = φ (SL2.aSL (-(s + c)) • y)
  rw [← mul_smul, SL2.aSL_mul, neg_add]

omit [T2Space Y] [TopologicalSpace.PseudoMetrizableSpace Y] [SecondCountableTopology Y] in
lemma gφ_discAvg (ρ : Measure Y) [IsFiniteMeasure ρ] (φ : Y →ᵇ ℝ) (N : ℕ) (s : ℝ) :
    gφ (discAvg ρ N) φ s = (N : ℝ)⁻¹ * ∑ j ∈ Finset.range N, gφ ρ φ (s + ((j : ℝ) + 1)) := by
  have hint : ∀ j ∈ Finset.range N, Integrable (fun y => φ (SL2.aSL (-s) • y))
      (bwd ρ ((j : ℝ) + 1)) := fun j _ =>
    Integrable.of_bound (C := ‖φ‖)
      (φ.continuous.comp (continuous_const_smul _)).aestronglyMeasurable
      (Eventually.of_forall fun y => φ.norm_coe_le_norm _)
  have h1 : gφ (discAvg ρ N) φ s =
      (N : ℝ)⁻¹ * ∑ j ∈ Finset.range N, gφ (bwd ρ ((j : ℝ) + 1)) φ s := by
    unfold gφ
    rw [discAvg, integral_smul_measure, integral_finsetSum_measure hint, ENNReal.toReal_inv,
      ENNReal.toReal_natCast, smul_eq_mul]
  rw [h1]
  simp only [gφ_bwd]

omit [T2Space Y] [TopologicalSpace.PseudoMetrizableSpace Y] [SecondCountableTopology Y] in
/-- **Interpolation**:
`∫_0^1 ∫ φ d(a_{-s})_* (N⁻¹ ∑_{j=1}^N ρ_j) ds = N⁻¹ ∫_1^{N+1} ∫ φ dρ_s ds`. -/
lemma integral_gφ_discAvg (ρ : Measure Y) [IsProbabilityMeasure ρ] (φ : Y →ᵇ ℝ) (N : ℕ) :
    ∫ s in (0 : ℝ)..1, gφ (discAvg ρ N) φ s = (N : ℝ)⁻¹ * ∫ s in (1 : ℝ)..N + 1, gφ ρ φ s := by
  have hg := continuous_gφ ρ φ
  simp only [gφ_discAvg]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_finsetSum
    (f := fun (j : ℕ) (x : ℝ) => gφ ρ φ (x + ((j : ℝ) + 1)))
    (fun j _ => (hg.comp (continuous_id.add continuous_const)).intervalIntegrable _ _)]
  congr 1
  have h2 : ∀ j : ℕ, ∫ s in (0 : ℝ)..1, gφ ρ φ (s + ((j : ℝ) + 1)) =
      ∫ s in ((j : ℝ) + 1)..((j + 1 : ℕ) : ℝ) + 1, gφ ρ φ s := by
    intro j
    rw [intervalIntegral.integral_comp_add_right (gφ ρ φ)]
    congr 1 <;> push_cast <;> ring
  simp only [h2]
  rw [intervalIntegral.sum_integral_adjacent_intervals (a := fun k : ℕ => (k : ℝ) + 1)
    (fun k _ => hg.intervalIntegrable _ _)]
  simp

/-- **Lemma 2.3, discrete averages, abstract form.**  If the continuous averages
`S⁻¹ ∫_0^S ρ_s ds` converge to `μ`, the integrals of a proper function `F₀` along the integer
translates are bounded (tightness), and `μ` is extremal among `U`-invariant probability measures
(`hext`: a `U`-invariant probability measure absolutely continuous with respect to `μ` equals
`μ`; on the stratum this is `U`-ergodicity, from the Mautner phenomenon), then
`N⁻¹ ∑_{j=1}^N ρ_j → μ`.

The proof is the paper's: a limit `τ` of the discrete averages satisfies `∫_0^1 (a_{-s})_* τ ds = μ`
by interpolation with a vanishing endpoint error; every partial average
`δ⁻¹ ∫_0^δ (a_{-s})_* τ ds` is `U`-invariant and at most `δ⁻¹ μ`, hence equal to `μ` by
extremality; and letting `δ → 0` (continuity in `s`) gives `τ = μ`. -/
theorem tendsto_discAvgP (ρ : Measure Y) [IsProbabilityMeasure ρ]
    (hU : ∀ σ : ℝ, ρ.map (fun y => SL2.uSL σ • y) = ρ)
    {F₀ : Y → ℝ≥0∞} (hF₀m : Measurable F₀) (hF₀c : ∀ ℓ : ℝ≥0∞, ℓ ≠ ∞ → IsCompact {x | F₀ x ≤ ℓ})
    {B₀ : ℝ≥0∞} (hB₀ : B₀ ≠ ∞) (hF₀b : ∀ j : ℕ, ∫⁻ y, F₀ y ∂(bwd ρ j) ≤ B₀)
    (μ : ProbabilityMeasure Y) (hcont : Tendsto (contAvgP ρ) atTop (𝓝 μ))
    (hext : ∀ τ : Measure Y, IsProbabilityMeasure τ → τ ≪ (μ : Measure Y) →
      (∀ σ : ℝ, τ.map (fun y => SL2.uSL σ • y) = τ) → τ = μ) :
    Tendsto (discAvgP ρ) atTop (𝓝 μ) := by
  classical
  -- the integrals along the full sequence of interpolated averages
  have hfull : ∀ φ : Y →ᵇ ℝ, Tendsto (fun N : ℕ => (N : ℝ)⁻¹ * ∫ s in (1 : ℝ)..N + 1, gφ ρ φ s)
      atTop (𝓝 (∫ y, φ y ∂(μ : Measure Y))) := by
    intro φ
    have hg := continuous_gφ ρ φ
    have hw := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hcont φ
    have h1 : Tendsto (fun N : ℕ => ((N : ℝ) + 1)⁻¹ * ∫ s in (0 : ℝ)..N + 1, gφ ρ φ s) atTop
        (𝓝 (∫ y, φ y ∂(μ : Measure Y))) := by
      have hT : Tendsto (fun N : ℕ => (N : ℝ) + 1) atTop atTop :=
        tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
      refine (hw.comp hT).congr fun N => ?_
      simp only [Function.comp_apply]
      rw [coe_contAvgP ρ (by positivity), integral_contAvg ρ φ (by positivity)]
    have h2 : Tendsto (fun N : ℕ => ((N : ℝ) + 1) / N) atTop (𝓝 1) := by
      have : Tendsto (fun N : ℕ => 1 + 1 / (N : ℝ)) atTop (𝓝 (1 + 0)) :=
        tendsto_const_nhds.add tendsto_one_div_atTop_nhds_zero_nat
      rw [add_zero] at this
      refine this.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with N hN
      have : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
      field_simp
    have h3 : Tendsto (fun N : ℕ => (N : ℝ)⁻¹ * ∫ s in (0 : ℝ)..1, gφ ρ φ s) atTop (𝓝 0) := by
      simpa using tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop |>.mul_const
        (∫ s in (0 : ℝ)..1, gφ ρ φ s)
    have h4 := (h2.mul h1).sub h3
    rw [one_mul, sub_zero] at h4
    refine h4.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with N hN
    have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
    have hN1 : (N : ℝ) + 1 ≠ 0 := by positivity
    have e := intervalIntegral.integral_add_adjacent_intervals
      (hg.intervalIntegrable (μ := volume) 0 1)
      (hg.intervalIntegrable (μ := volume) 1 ((N : ℝ) + 1))
    rw [← e]
    field_simp
    ring
  -- subsequences
  apply tendsto_of_subseq_tendsto
  intro ns hns
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 (hns.eventually (eventually_gt_atTop 0))
  set ts : ℕ → ℕ := fun n => ns (n + N₀) with hts_def
  have hts : ∀ n, 0 < ts n := fun n => hN₀ (n + N₀) (Nat.le_add_left N₀ n)
  have htsTop : Tendsto ts atTop atTop := hns.comp (tendsto_add_atTop_nat N₀)
  have hSt : IsTightMeasureSet
      {((ρ' : ProbabilityMeasure Y) : Measure Y) | ρ' ∈ range fun n => discAvgP ρ (ts n)} := by
    refine isTightMeasureSet_of_lintegral_le hF₀m hF₀c hB₀ _ ?_
    rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩
    rw [coe_discAvgP ρ (hts n)]
    exact lintegral_discAvg_le ρ hF₀b (hts n)
  have hcomp := isCompact_closure_of_isTightMeasureSet hSt
  obtain ⟨τ, -, φ', hφ', hlim⟩ :=
    hcomp.tendsto_subseq (fun n => subset_closure (mem_range_self n))
  suffices hτμ : τ = μ by
    refine ⟨fun n => φ' n + N₀, ?_⟩
    rw [← hτμ]
    exact hlim
  set ks : ℕ → ℕ := fun n => ts (φ' n) with hks_def
  have hks : ∀ n, 0 < ks n := fun n => hts _
  have hksTop : Tendsto ks atTop atTop := htsTop.comp hφ'.tendsto_atTop
  have hlim' : Tendsto (fun n => discAvgP ρ (ks n)) atTop (𝓝 τ) := hlim
  have hcoe : ∀ n, (discAvgP ρ (ks n) : Measure Y) = discAvg ρ (ks n) :=
    fun n => coe_discAvgP ρ (hks n)
  have hw := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hlim'
  -- `τ` is `U`-invariant
  have hUτ : ∀ σ : ℝ, (τ : Measure Y).map (fun y => SL2.uSL σ • y) = τ := by
    intro σ
    refine map_eq_of_tendsto hlim' (continuous_const_smul (SL2.uSL σ)) fun n => ?_
    rw [hcoe]
    exact map_discAvg_of_forall ρ _ _ fun s => map_uSL_bwd ρ hU s σ
  -- step 1: `∫_0^1 (a_{-s})_* τ ds = μ`
  have hseg : segAvg (τ : Measure Y) 0 1 = μ := by
    have : IsProbabilityMeasure (segAvg (τ : Measure Y) 0 1) :=
      ⟨by rw [segAvg_univ]; simp⟩
    apply ext_of_forall_integral_eq_of_IsFiniteMeasure
    intro φ
    rw [integral_segAvg _ φ zero_le_one]
    have hpt : ∀ s : ℝ, Tendsto (fun n => gφ (discAvg ρ (ks n)) φ s) atTop
        (𝓝 (gφ (τ : Measure Y) φ s)) := by
      intro s
      have := hw (φ.compContinuous ⟨fun y => SL2.aSL (-s) • y, continuous_const_smul _⟩)
      simp only [hcoe] at this
      exact this
    have hDCT : Tendsto (fun n => ∫ s in (0 : ℝ)..1, gφ (discAvg ρ (ks n)) φ s) atTop
        (𝓝 (∫ s in (0 : ℝ)..1, gφ (τ : Measure Y) φ s)) := by
      refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => ‖φ‖)
        (Eventually.of_forall fun n => ?_) (Eventually.of_forall fun n => ?_)
        intervalIntegrable_const (Eventually.of_forall fun s _ => hpt s)
      · have : IsProbabilityMeasure (discAvg ρ (ks n)) := isProbabilityMeasure_discAvg ρ (hks n)
        exact (continuous_gφ _ φ).aestronglyMeasurable
      · have : IsProbabilityMeasure (discAvg ρ (ks n)) := isProbabilityMeasure_discAvg ρ (hks n)
        exact Eventually.of_forall fun s _ => by
          rw [Real.norm_eq_abs]
          exact abs_gφ_le _ φ s
    have h2 := (hfull φ).comp hksTop
    have h3 : (fun n => ∫ s in (0 : ℝ)..1, gφ (discAvg ρ (ks n)) φ s) =
        (fun N : ℕ => (N : ℝ)⁻¹ * ∫ s in (1 : ℝ)..N + 1, gφ ρ φ s) ∘ ks := by
      funext n
      simp only [Function.comp_apply, integral_gφ_discAvg]
    rw [h3] at hDCT
    exact tendsto_nhds_unique hDCT h2
  -- step 2: every partial average `δ⁻¹ ∫_0^δ (a_{-s})_* τ ds`, `0 < δ ≤ 1`, equals `μ`
  have hpart : ∀ δ : ℝ, 0 < δ → δ ≤ 1 → contAvg (τ : Measure Y) δ = μ := by
    intro δ hδ hδ1
    have : IsProbabilityMeasure (contAvg (τ : Measure Y) δ) := isProbabilityMeasure_contAvg _ hδ
    refine hext _ this ?_ fun σ =>
      map_contAvg_of_forall _ δ _ fun s => map_uSL_bwd _ hUτ s σ
    refine Measure.AbsolutelyContinuous.mk fun E hE hE0 => ?_
    have hle : segAvg (τ : Measure Y) 0 δ E ≤ segAvg (τ : Measure Y) 0 1 E := by
      rw [segAvg_apply _ 0 δ hE, segAvg_apply _ 0 1 hE]
      exact lintegral_mono_set (Ioc_subset_Ioc_right hδ1)
    rw [hseg, hE0] at hle
    rw [contAvg, smul_apply, smul_eq_mul, nonpos_iff_eq_zero.1 hle, mul_zero]
  -- step 3: let `δ → 0`
  suffices key : (τ : Measure Y) = (μ : Measure Y) from Subtype.ext key
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun φ => ?_
  have hg := continuous_gφ (τ : Measure Y) φ
  have hderiv := (intervalIntegral.integral_hasStrictDerivAt_right (a := 0) (b := 0)
    (hg.intervalIntegrable 0 0) (hg.stronglyMeasurableAtFilter _ _) hg.continuousAt).hasDerivAt
  have hslope := hderiv.tendsto_slope_zero_right
  have hconst : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      t⁻¹ • ((∫ x in (0 : ℝ)..0 + t, gφ (τ : Measure Y) φ x) -
        ∫ x in (0 : ℝ)..0, gφ (τ : Measure Y) φ x) = ∫ y, φ y ∂(μ : Measure Y) := by
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with t ht
    rw [zero_add, intervalIntegral.integral_same, sub_zero, smul_eq_mul,
      ← integral_contAvg _ φ ht.1, hpart t ht.1 ht.2.le]
  have hlimc := tendsto_nhds_unique hslope (tendsto_const_nhds.congr' (EventuallyEq.symm hconst))
  have h0 : gφ (τ : Measure Y) φ 0 = ∫ y, φ y ∂(τ : Measure Y) := by
    unfold gφ
    simp [SL2.aSL_zero]
  rw [← h0, hlimc]

end Convergence

/-! ### The central element and the triangular group -/

section Triangular

/-- The central element `-I` of `SL(2, ℝ)`. -/
def negOneSL : SL(2, ℝ) := ⟨-1, by simp [Matrix.det_fin_two]⟩

lemma negOneSL_mul_self : negOneSL * negOneSL = 1 := by
  apply Subtype.ext
  change (-1 : Matrix (Fin 2) (Fin 2) ℝ) * -1 = 1
  simp

lemma negOneSL_comm (h : SL(2, ℝ)) : negOneSL * h = h * negOneSL := by
  apply Subtype.ext
  change (-1 : Matrix (Fin 2) (Fin 2) ℝ) * h = h * -1
  simp

/-- Every upper triangular element of `SL(2, ℝ)` is `a_t u_s` or `-a_t u_s`. -/
lemma exists_of_upper (p : SL(2, ℝ)) (hp : (p : Matrix (Fin 2) (Fin 2) ℝ) 1 0 = 0) :
    ∃ t s : ℝ, p = SL2.aSL t * SL2.uSL s ∨ p = negOneSL * (SL2.aSL t * SL2.uSL s) := by
  have hdet : (p : Matrix (Fin 2) (Fin 2) ℝ) 0 0 * (p : Matrix (Fin 2) (Fin 2) ℝ) 1 1 = 1 := by
    have h := p.det_coe
    rwa [Matrix.det_fin_two, hp, mul_zero, sub_zero] at h
  set a := (p : Matrix (Fin 2) (Fin 2) ℝ) 0 0 with ha
  set b := (p : Matrix (Fin 2) (Fin 2) ℝ) 0 1 with hb
  set d := (p : Matrix (Fin 2) (Fin 2) ℝ) 1 1 with hd
  have ha0 : a ≠ 0 := left_ne_zero_of_mul_eq_one hdet
  have hd' : d = a⁻¹ := eq_inv_of_mul_eq_one_right hdet
  rcases lt_or_gt_of_ne ha0 with hneg | hpos
  · refine ⟨Real.log (-a), b / a, Or.inr ?_⟩
    apply Subtype.ext
    change (p : Matrix (Fin 2) (Fin 2) ℝ) = -1 * (SL2.a (Real.log (-a)) * SL2.u (b / a))
    have e1 : Real.exp (Real.log a) = -a := by rw [Real.exp_log_eq_abs ha0, abs_of_neg hneg]
    have e2 : Real.exp (-Real.log a) = -a⁻¹ := by rw [Real.exp_neg, e1, inv_neg]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [SL2.a, SL2.u, Matrix.mul_apply, Fin.sum_univ_two, e1, e2, ← ha, ← hb, ← hd, hp, hd']
    field_simp
  · refine ⟨Real.log a, b / a, Or.inl ?_⟩
    apply Subtype.ext
    change (p : Matrix (Fin 2) (Fin 2) ℝ) = SL2.a (Real.log a) * SL2.u (b / a)
    have e1 : Real.exp (Real.log a) = a := Real.exp_log hpos
    have e2 : Real.exp (-Real.log a) = a⁻¹ := by rw [Real.exp_neg, e1]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [SL2.a, SL2.u, Matrix.mul_apply, Fin.sum_univ_two, e1, e2, ← ha, ← hb, ← hd, hp, hd']
    field_simp

variable {Y : Type*} [TopologicalSpace Y] [MulAction SL(2, ℝ) Y] [ContinuousSMul SL(2, ℝ) Y]
  [MeasurableSpace Y] [BorelSpace Y]

lemma map_smul_mul_eq {ζ : Measure Y} {g h : SL(2, ℝ)} (hg : ζ.map (fun y => g • y) = ζ)
    (hh : ζ.map (fun y => h • y) = ζ) : ζ.map (fun y => (g * h) • y) = ζ := by
  have e : (fun y : Y => (g * h) • y) = (fun y => g • y) ∘ (fun y => h • y) :=
    funext fun y => mul_smul g h y
  rw [e, ← Measure.map_map (measurable_smul_const g) (measurable_smul_const h), hh, hg]

/-- The symmetrization `ζ⁺ = (ζ + (-I)_* ζ)/2` of the proof of Lemma 2.3. -/
noncomputable def symmNeg (ζ : Measure Y) : Measure Y :=
  (2 : ℝ≥0∞)⁻¹ • (ζ + ζ.map fun y => negOneSL • y)

lemma map_symmNeg_of_map_eq (ζ : Measure Y) (h : SL(2, ℝ)) (hh : ζ.map (fun y => h • y) = ζ) :
    (symmNeg ζ).map (fun y => h • y) = symmNeg ζ := by
  rw [symmNeg, Measure.map_smul, Measure.map_add _ _ (measurable_smul_const h), hh,
    Measure.map_map (measurable_smul_const h) (measurable_smul_const _)]
  · have e : ((fun y : Y => h • y) ∘ fun y => negOneSL • y) =
        (fun y => negOneSL • y) ∘ fun y => h • y := by
      funext y
      simp only [Function.comp_apply, ← mul_smul, negOneSL_comm h]
    rw [e, ← Measure.map_map (measurable_smul_const _) (measurable_smul_const h), hh]
  · exact (measurable_smul_const h).aemeasurable

lemma map_symmNeg_neg (ζ : Measure Y) :
    (symmNeg ζ).map (fun y => negOneSL • y) = symmNeg ζ := by
  rw [symmNeg, Measure.map_smul, Measure.map_add _ _ (measurable_smul_const _),
    Measure.map_map (measurable_smul_const _) (measurable_smul_const _)]
  · have e : ((fun y : Y => negOneSL • y) ∘ fun y => negOneSL • y) = id := by
      funext y
      simp [← mul_smul, negOneSL_mul_self]
    rw [e, Measure.map_id, add_comm]
  · exact (measurable_smul_const _).aemeasurable

lemma isProbabilityMeasure_symmNeg (ζ : Measure Y) [IsProbabilityMeasure ζ] :
    IsProbabilityMeasure (symmNeg ζ) := by
  constructor
  rw [symmNeg, smul_apply, add_apply, Measure.map_apply (measurable_smul_const _)
    MeasurableSet.univ, preimage_univ, measure_univ, smul_eq_mul, one_add_one_eq_two]
  exact ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top

omit [TopologicalSpace Y] [ContinuousSMul SL(2, ℝ) Y] [BorelSpace Y] in
lemma le_two_smul_symmNeg (ζ : Measure Y) : ζ ≤ (2 : ℝ≥0∞) • symmNeg ζ := by
  rw [symmNeg, smul_smul, ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_smul]
  exact Measure.le_add_right le_rfl

lemma symmNeg_apply_of_invariant (ζ : Measure Y) {E : Set Y} (hE : MeasurableSet E)
    (hinv : ∀ y, negOneSL • y ∈ E ↔ y ∈ E) : symmNeg ζ E = ζ E := by
  rw [symmNeg, smul_apply, add_apply, Measure.map_apply (measurable_smul_const _) hE]
  have : (fun y : Y => negOneSL • y) ⁻¹' E = E := by
    ext y
    exact hinv y
  rw [this, ← two_mul, smul_eq_mul, ← mul_assoc, ENNReal.inv_mul_cancel two_ne_zero
    ENNReal.ofNat_ne_top, one_mul]

/-- A measure invariant under `U`, the diagonal group and `-I` is invariant under every upper
triangular element. -/
lemma map_eq_of_upper {ζ : Measure Y} (hU : ∀ σ : ℝ, ζ.map (fun y => SL2.uSL σ • y) = ζ)
    (hA : ∀ t : ℝ, ζ.map (fun y => SL2.aSL t • y) = ζ)
    (hN : ζ.map (fun y => negOneSL • y) = ζ) (p : SL(2, ℝ))
    (hp : (p : Matrix (Fin 2) (Fin 2) ℝ) 1 0 = 0) : ζ.map (fun y => p • y) = ζ := by
  obtain ⟨t, s, rfl | rfl⟩ := exists_of_upper p hp
  · exact map_smul_mul_eq (hA t) (hU s)
  · exact map_smul_mul_eq hN (map_smul_mul_eq (hA t) (hU s))

lemma smulInvariantMeasure_of_map {G : Subgroup SL(2, ℝ)} {ζ : Measure Y}
    (h : ∀ g ∈ G, ζ.map (fun y => g • y) = ζ) : SMulInvariantMeasure G Y ζ := by
  refine ⟨fun c E hE => ?_⟩
  change ζ ((fun x => (c : SL(2, ℝ)) • x) ⁻¹' E) = ζ E
  rw [← Measure.map_apply (measurable_smul_const (c : SL(2, ℝ))) hE, h c c.2]

omit [TopologicalSpace Y] [ContinuousSMul SL(2, ℝ) Y] [BorelSpace Y] in
/-- A measure ergodic under a subgroup and invariant under the whole group is ergodic. -/
lemma ergodicSMul_of_subgroup {G : Subgroup SL(2, ℝ)} {ζ : Measure Y}
    (hG : ErgodicSMul G Y ζ) (hinv : SMulInvariantMeasure SL(2, ℝ) Y ζ) :
    ErgodicSMul SL(2, ℝ) Y ζ :=
  { hinv with
    aeconst_of_forall_preimage_smul_ae_eq := fun hE h =>
      hG.aeconst_of_forall_preimage_smul_ae_eq hE fun c => h (c : SL(2, ℝ)) }

end Triangular

/-! ### Lemma 2.3 on the stratum -/

section Stratum

open Dynamics Moduli

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type*} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A]

/-! #### The external results, as statements -/

variable (g κ A) in
/-- **[EMM15, Theorem 1.3]** (= [EM18, Theorem 1.4]), transported to the cover `X`, for a
subgroup `P` of the upper triangular group (either convention: with or without `-I`):
every `P`-ergodic `P`-invariant probability measure on the unit-area locus is
`SL(2, ℝ)`-invariant and affine (PaperLib's `IsAffineInvariantMeasure`, which includes
`SL(2, ℝ)`-invariance). -/
def EMM15Thm13 (P : Subgroup SL(2, ℝ)) : Prop :=
  ∀ η : Measure (unitAreaLocus A), IsProbabilityMeasure η → ErgodicSMul P (unitAreaLocus A) η →
    IsAffineInvariantMeasure (abelianPeriodDim g m) A η

variable (g κ A) in
/-- **Ergodic decomposition** (standard; not in Mathlib) for the action of a subgroup `P`:
every `P`-invariant probability measure `ζ` is the barycentre `∫ η dQ(η)` (`Measure.join`) of a
probability measure `Q` on the space of measures that is carried by `P`-ergodic `P`-invariant
probability measures. -/
def HasErgodicDecomposition (P : Subgroup SL(2, ℝ)) : Prop :=
  ∀ ζ : Measure (unitAreaLocus A), IsProbabilityMeasure ζ →
    SMulInvariantMeasure P (unitAreaLocus A) ζ →
    ∃ Q : Measure (Measure (unitAreaLocus A)), IsProbabilityMeasure Q ∧ ζ = Q.join ∧
      ∀ᵐ η ∂Q, IsProbabilityMeasure η ∧ ErgodicSMul P (unitAreaLocus A) η

/-- **[EMM15, Proposition 2.16]** (countability), as used here: the preimages in `X` of the
affine invariant submanifolds of the stratum form a countable family. -/
def LociCountable (𝔐 : SurfaceModel g κ A) : Prop := {N | 𝔐.IsLocus N}.Countable

variable (g κ A) in
/-- The **support dichotomy** for an ergodic affine measure `η` carried by
`M = closure (SL(2, ℝ) • x₀)` (geometric/definitional input, see the notes): either its support
is `M`, or it gives full mass to a locus of `𝒜_M` (the saturation of its support, which is an
affine invariant submanifold of the stratum not containing `M`). -/
def SupportDichotomy (𝔐 : SurfaceModel g κ A) (x₀ : unitAreaLocus A) : Prop :=
  ∀ η : Measure (unitAreaLocus A), IsAffineInvariantMeasure (abelianPeriodDim g m) A η →
    ErgodicSMul SL(2, ℝ) (unitAreaLocus A) η →
    η (closure (MulAction.orbit SL(2, ℝ) x₀))ᶜ = 0 →
    η.support = closure (MulAction.orbit SL(2, ℝ) x₀) ∨
      ∃ N ∈ 𝔐.excludedLoci x₀, η Nᶜ = 0

variable (g κ A) in
/-- **Uniqueness of the affine measure of `M`** ([EMM15, Definitions 1.1–1.2]: the affine measure
on an affine invariant manifold is determined up to normalization). Note: if this uniqueness is
derived from Theorem 1.1, hence from Theorem 1.10, it cannot be used here. -/
def AffineUnique (x₀ : unitAreaLocus A) (μ : Measure (unitAreaLocus A)) : Prop :=
  ∀ η : Measure (unitAreaLocus A), IsAffineInvariantMeasure (abelianPeriodDim g m) A η →
    ErgodicSMul SL(2, ℝ) (unitAreaLocus A) η →
    η.support = closure (MulAction.orbit SL(2, ℝ) x₀) → η = μ

/-! #### The classification step -/

/-- **Lemma 2.3, the classification step.**  Let `ζ` be a probability measure carried by
`M = closure (SL(2, ℝ) • x₀)`, invariant under `U` and the diagonal group, giving no mass to the
loci of `𝒜_M`.  Then `ζ = μ`.

Proof (the paper's): `ζ⁺ = (ζ + (-I)_* ζ)/2` is invariant under the triangular group `P` and
avoids the same loci; by the ergodic decomposition and [EMM15, Theorem 1.3] almost every ergodic
component is affine and carried by `M`; a component whose support is not `M` gives full mass to
the countable union of the excluded loci, which is `ζ⁺`-null; so almost every component is `μ`,
and `ζ⁺ = μ`.  Finally `ζ ≤ 2μ` and `μ` is `U`-ergodic (Mautner), so `ζ = μ`. -/
theorem classification (𝔐 : SurfaceModel g κ A) (x₀ : unitAreaLocus A)
    (μ : Measure (unitAreaLocus A)) (hμ : IsAffineInvariantMeasure (abelianPeriodDim g m) A μ)
    (herg : ErgodicSMul SL(2, ℝ) (unitAreaLocus A) μ)
    (P : Subgroup SL(2, ℝ)) (hP : ∀ p ∈ P, (p : Matrix (Fin 2) (Fin 2) ℝ) 1 0 = 0)
    (hEMM : EMM15Thm13 g κ A P) (hdec : HasErgodicDecomposition g κ A P)
    (hcount : LociCountable 𝔐) (hdich : SupportDichotomy g κ A 𝔐 x₀)
    (huniq : AffineUnique g κ A x₀ μ)
    (ζ : Measure (unitAreaLocus A)) [IsProbabilityMeasure ζ]
    (hζM : ζ (closure (MulAction.orbit SL(2, ℝ) x₀))ᶜ = 0)
    (hζU : ∀ σ : ℝ, ζ.map (fun y => SL2.uSL σ • y) = ζ)
    (hζA : ∀ t : ℝ, ζ.map (fun y => SL2.aSL t • y) = ζ)
    (hζN : ∀ N ∈ 𝔐.excludedLoci x₀, ζ N = 0) : ζ = μ := by
  classical
  set M := closure (MulAction.orbit SL(2, ℝ) x₀) with hMdef
  have hμprob := hμ.isProbabilityMeasure
  -- the symmetrization
  set ζp := symmNeg ζ with hζp
  have hζpprob : IsProbabilityMeasure ζp := isProbabilityMeasure_symmNeg ζ
  have hNmem : ∀ N ∈ 𝔐.excludedLoci x₀, ∀ y : unitAreaLocus A, negOneSL • y ∈ N ↔ y ∈ N := by
    intro N hN y
    rcases hN with rfl | ⟨hN, -⟩
    · simp
    · refine ⟨fun h => ?_, fun h => hN.smul_mem _ h⟩
      have := hN.smul_mem negOneSL h
      rwa [← mul_smul, negOneSL_mul_self, one_smul] at this
  have hMmem : ∀ (h : SL(2, ℝ)) (y : unitAreaLocus A), y ∈ M → h • y ∈ M := by
    intro h y hy
    have hcont : Continuous fun w : unitAreaLocus A => h • w := continuous_const_smul h
    have hmaps : MapsTo (fun w : unitAreaLocus A => h • w) (MulAction.orbit SL(2, ℝ) x₀)
        (MulAction.orbit SL(2, ℝ) x₀) := by
      rintro _ ⟨k, rfl⟩
      exact ⟨h * k, by simp [mul_smul]⟩
    exact hmaps.closure hcont hy
  have hNclosed : ∀ N ∈ 𝔐.excludedLoci x₀, MeasurableSet N := by
    intro N hN
    rcases hN with rfl | ⟨hN, -⟩
    · exact MeasurableSet.empty
    · exact hN.isClosed.measurableSet
  have hζpN : ∀ N ∈ 𝔐.excludedLoci x₀, ζp N = 0 := fun N hN => by
    rw [hζp, symmNeg_apply_of_invariant ζ (hNclosed N hN) (hNmem N hN), hζN N hN]
  have hζpM : ζp Mᶜ = 0 := by
    rw [hζp, symmNeg_apply_of_invariant ζ isClosed_closure.measurableSet.compl, hζM]
    intro y
    simp only [mem_compl_iff]
    refine not_congr ⟨fun h => ?_, fun h => hMmem _ _ h⟩
    have := hMmem negOneSL _ h
    rwa [← mul_smul, negOneSL_mul_self, one_smul] at this
  -- invariance under `P`
  have hζpP : SMulInvariantMeasure P (unitAreaLocus A) ζp := by
    refine smulInvariantMeasure_of_map fun p hp => ?_
    exact map_eq_of_upper (fun σ => map_symmNeg_of_map_eq ζ _ (hζU σ))
      (fun t => map_symmNeg_of_map_eq ζ _ (hζA t)) (map_symmNeg_neg ζ) p (hP p hp)
  -- the ergodic decomposition
  obtain ⟨Q, hQ, hζQ, hQerg⟩ := hdec ζp hζpprob hζpP
  -- the excluded union is countable and `ζ⁺`-null
  have hcountE : (𝔐.excludedLoci x₀).Countable := by
    refine (hcount.insert ∅).mono fun N hN => ?_
    rcases hN with rfl | ⟨hN, -⟩
    · exact mem_insert _ _
    · exact mem_insert_of_mem _ hN
  set E := ⋃ N ∈ 𝔐.excludedLoci x₀, N with hE
  have hEm : MeasurableSet E := MeasurableSet.biUnion hcountE hNclosed
  have hζpE : ζp E = 0 := (measure_biUnion_null_iff hcountE).2 hζpN
  have hae_null : ∀ {F : Set (unitAreaLocus A)}, MeasurableSet F → ζp F = 0 →
      ∀ᵐ η ∂Q, η F = 0 := by
    intro F hF h0
    rw [hζQ, Measure.join_apply hF] at h0
    exact (lintegral_eq_zero_iff (Measure.measurable_coe hF)).1 h0
  have hQE := hae_null hEm hζpE
  have hQM := hae_null isClosed_closure.measurableSet.compl hζpM
  -- almost every component is `μ`
  have hQμ : ∀ᵐ η ∂Q, η = μ := by
    filter_upwards [hQerg, hQE, hQM] with η ⟨hηprob, hηerg⟩ hηE hηM
    have hηaff := hEMM η hηprob hηerg
    have hηerg' : ErgodicSMul SL(2, ℝ) (unitAreaLocus A) η :=
      ergodicSMul_of_subgroup hηerg hηaff.smulInvariantMeasure_sl2
    rcases hdich η hηaff hηerg' hηM with hsupp | ⟨N, hN, hNc⟩
    · exact huniq η hηaff hηerg' hsupp
    · exfalso
      have h1 : η N = 1 := by
        rw [← prob_compl_eq_zero_iff (hNclosed N hN)]
        exact hNc
      have h2 : η N ≤ η E := measure_mono (subset_biUnion_of_mem (u := fun N => N) hN)
      rw [h1, hηE] at h2
      exact absurd h2 (by simp)
  -- hence `ζ⁺ = μ`
  have hζpμ : ζp = μ := by
    ext F hF
    rw [hζQ, Measure.join_apply hF]
    calc ∫⁻ η, η F ∂Q = ∫⁻ _η, μ F ∂Q := lintegral_congr_ae (hQμ.mono fun η hη => by rw [hη])
      _ = μ F := by rw [lintegral_const, measure_univ, mul_one]
  -- `ζ ≤ 2 μ`, and `μ` is `U`-ergodic
  have hac : ζ ≪ μ := by
    refine Measure.AbsolutelyContinuous.mk fun F _ hF0 => ?_
    have := le_two_smul_symmNeg ζ F
    rw [← hζp, hζpμ, smul_apply, hF0, smul_zero] at this
    exact nonpos_iff_eq_zero.1 this
  exact eq_of_horocycle_invariant μ hμ herg ζ hac hζU

/-! #### The moment bounds (2.2) over real times -/

lemma smul_mem_orbitClosure (x₀ : unitAreaLocus A) (h : SL(2, ℝ)) (y : unitAreaLocus A)
    (hy : y ∈ closure (MulAction.orbit SL(2, ℝ) x₀)) :
    h • y ∈ closure (MulAction.orbit SL(2, ℝ) x₀) := by
  have hcont : Continuous fun w : unitAreaLocus A => h • w := continuous_const_smul h
  have hmaps : MapsTo (fun w : unitAreaLocus A => h • w) (MulAction.orbit SL(2, ℝ) x₀)
      (MulAction.orbit SL(2, ℝ) x₀) := by
    rintro _ ⟨k, rfl⟩
    exact ⟨h * k, by simp [mul_smul]⟩
  exact hmaps.closure hcont hy

/-- Linear distortion of lengths, for `sys^{-3/2}`. -/
lemma sysInv_smul_le (𝔐 : SurfaceModel g κ A)
    (hlen : ∀ x : unitAreaLocus A, ∀ r ∈ Icc (0 : ℝ) 1,
      Real.exp (-1) * 𝔐.sys (x : X) ≤ 𝔐.sys ((SL2.aSL (-r) • x : unitAreaLocus A) : X))
    (r : ℝ) (hr : r ∈ Icc (0 : ℝ) 1) (x : unitAreaLocus A) :
    𝔐.sysInv (3 / 2) (SL2.aSL (-r) • x) ≤
      ((ENNReal.ofReal (Real.exp (-1)))⁻¹) ^ (3 / 2 : ℝ) * 𝔐.sysInv (3 / 2) x := by
  unfold SurfaceModel.sysInv
  have he0 : ENNReal.ofReal (Real.exp (-1)) ≠ 0 := by simpa using Real.exp_pos (-1)
  have h1 : ENNReal.ofReal (Real.exp (-1)) * ENNReal.ofReal (𝔐.sys (x : X)) ≤
      ENNReal.ofReal (𝔐.sys ((SL2.aSL (-r) • x : unitAreaLocus A) : X)) := by
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
    exact ENNReal.ofReal_le_ofReal (hlen x r hr)
  have h2 : (ENNReal.ofReal (𝔐.sys ((SL2.aSL (-r) • x : unitAreaLocus A) : X)))⁻¹ ≤
      (ENNReal.ofReal (Real.exp (-1)))⁻¹ * (ENNReal.ofReal (𝔐.sys (x : X)))⁻¹ := by
    rw [← ENNReal.mul_inv (Or.inl he0) (Or.inl ENNReal.ofReal_ne_top)]
    exact ENNReal.inv_le_inv.2 h1
  calc (ENNReal.ofReal (𝔐.sys ((SL2.aSL (-r) • x : unitAreaLocus A) : X)))⁻¹ ^ (3 / 2 : ℝ)
      ≤ ((ENNReal.ofReal (Real.exp (-1)))⁻¹ * (ENNReal.ofReal (𝔐.sys (x : X)))⁻¹) ^
          (3 / 2 : ℝ) := ENNReal.rpow_le_rpow h2 (by norm_num)
    _ = _ := ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)

/-- **Lemma 2.3, estimate (2.2)**: `sup_{s ≥ 0} ∫ sys^{-3/2} dρ_s < ∞`, for every measure `ρ`
dominated by a constant multiple of `ν`, from the bound of Theorem 1.10 at integer times. -/
theorem sysmoment (hg : 2 ≤ g) (hκ : ∀ i, 1 ≤ κ i) (𝔐 : SurfaceModel g κ A)
    (hlen : ∀ x : unitAreaLocus A, ∀ r ∈ Icc (0 : ℝ) 1,
      Real.exp (-1) * 𝔐.sys (x : X) ≤ 𝔐.sys ((SL2.aSL (-r) • x : unitAreaLocus A) : X))
    (ν : Measure (unitAreaLocus A))
    (hsys : ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ j : ℕ,
      ∫⁻ y, 𝔐.sysInv (3 / 2) y ∂(ν.map fun y => SL2.aSL (-(j : ℝ)) • y) ≤ C)
    (ρ : Measure (unitAreaLocus A)) {c : ℝ≥0∞} (hc : c ≠ ∞) (hρν : ρ ≤ c • ν) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ s : ℝ, 0 ≤ s →
      ∫⁻ y, 𝔐.sysInv (3 / 2) y ∂(ρ.map fun y => SL2.aSL (-s) • y) ≤ C := by
  obtain ⟨C, hC, hCj⟩ := hsys
  have hm : Measurable (𝔐.sysInv (3 / 2)) :=
    (𝔐.lowerSemicontinuous_sysInv hg hκ (by norm_num)).measurable
  set K : ℝ≥0∞ := ((ENNReal.ofReal (Real.exp (-1)))⁻¹) ^ (3 / 2 : ℝ) with hK
  have hKne : K ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg (by norm_num)
    (ENNReal.inv_ne_top.2 (by simpa using Real.exp_pos (-1)))
  refine ⟨K * (c * C), ENNReal.mul_ne_top hKne (ENNReal.mul_ne_top hc hC), fun s hs => ?_⟩
  exact lintegral_bwd_le_of_nat ρ hm (sysInv_smul_le 𝔐 hlen)
    (fun j => (lintegral_bwd_le_of_le_smul hρν hm j).trans (by gcongr; exact hCj j)) hs

/-- **Lemma 2.3, the height bounds over real times**: for every `N ∈ 𝒜_M`,
`sup_{s ≥ 0} ∫ f_N dρ_s < ∞`, for every measure `ρ` dominated by a constant multiple of `ν`.
The distortion over one unit of time comes from the local comparison of Lemma 2.1 (c),
applied finitely many times. -/
theorem height_moment (hg : 2 ≤ g) (hκ : ∀ i, 1 ≤ κ i) (𝔐 : SurfaceModel g κ A) [𝔐.CoverFacts]
    (x₀ : unitAreaLocus A) (ν : Measure (unitAreaLocus A))
    (hheight : ∀ N ∈ 𝔐.excludedLoci x₀, ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ j : ℕ,
      ∫⁻ y, 𝔐.height hg hκ N y ∂(ν.map fun y => SL2.aSL (-(j : ℝ)) • y) ≤ C)
    (ρ : Measure (unitAreaLocus A)) {c : ℝ≥0∞} (hc : c ≠ ∞) (hρν : ρ ≤ c • ν) :
    ∀ N ∈ 𝔐.excludedLoci x₀, ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ s : ℝ, 0 ≤ s →
      ∫⁻ y, 𝔐.height hg hκ N y ∂(ρ.map fun y => SL2.aSL (-s) • y) ≤ C := by
  intro N hN
  obtain ⟨C, hC, hCj⟩ := hheight N hN
  have hreg := 𝔐.isRegularHeight_height hg hκ (hN.imp id And.left)
  have hm : Measurable (𝔐.height hg hκ N) := hreg.lsc.measurable
  obtain ⟨σ, -, hσ, hdist⟩ := hreg.distortion
  obtain ⟨n, hn⟩ := exists_pow_distortion (hdist.mono fun h hh x => (hh x).2)
  refine ⟨σ ^ n * (c * C), ENNReal.mul_ne_top (ENNReal.pow_ne_top hσ)
    (ENNReal.mul_ne_top hc hC), fun s hs => ?_⟩
  exact lintegral_bwd_le_of_nat ρ hm hn
    (fun j => (lintegral_bwd_le_of_le_smul hρν hm j).trans (by gcongr; exact hCj j)) hs

/-! #### Convergence of the backward averages -/

/-- **Lemma 2.3, convergence (2.3)**: under the hypotheses of Theorem 1.10 on `ν` (the bounds on
the heights; the systole bound is not needed here), for every `U`-invariant probability measure
`ρ` dominated by a constant multiple of `ν`,
`N⁻¹ ∑_{j=1}^N ρ_j → μ` and `S⁻¹ ∫_0^S ρ_s ds → μ` weakly.  The external inputs are the
statements `EMM15Thm13`, `HasErgodicDecomposition`, `LociCountable`, `SupportDichotomy` and
`AffineUnique` (see `classification`). -/
theorem tendsto_backward_averages (hg : 2 ≤ g) (hκ : ∀ i, 1 ≤ κ i) (𝔐 : SurfaceModel g κ A)
    [𝔐.CoverFacts]
    (x₀ : unitAreaLocus A) (μ : Measure (unitAreaLocus A))
    (hμ : IsAffineInvariantMeasure (abelianPeriodDim g m) A μ)
    (herg : ErgodicSMul SL(2, ℝ) (unitAreaLocus A) μ)
    (P : Subgroup SL(2, ℝ)) (hP : ∀ p ∈ P, (p : Matrix (Fin 2) (Fin 2) ℝ) 1 0 = 0)
    (hEMM : EMM15Thm13 g κ A P) (hdec : HasErgodicDecomposition g κ A P)
    (hcount : LociCountable 𝔐) (hdich : SupportDichotomy g κ A 𝔐 x₀)
    (huniq : AffineUnique g κ A x₀ μ)
    (ν : Measure (unitAreaLocus A)) (hνM : ν (closure (MulAction.orbit SL(2, ℝ) x₀))ᶜ = 0)
    (hheight : ∀ N ∈ 𝔐.excludedLoci x₀, ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ j : ℕ,
      ∫⁻ y, 𝔐.height hg hκ N y ∂(ν.map fun y => SL2.aSL (-(j : ℝ)) • y) ≤ C)
    (ρ : Measure (unitAreaLocus A)) [IsProbabilityMeasure ρ]
    (hρU : ∀ σ : ℝ, ρ.map (fun y => SL2.uSL σ • y) = ρ)
    {c : ℝ≥0∞} (hc : c ≠ ∞) (hρν : ρ ≤ c • ν) :
    Tendsto (discAvgP ρ) atTop (𝓝 ⟨μ, hμ.isProbabilityMeasure⟩) ∧
      Tendsto (contAvgP ρ) atTop (𝓝 ⟨μ, hμ.isProbabilityMeasure⟩) := by
  have : IsQuadraticConeScaling A := hS.periodManifold.isQuadraticConeScaling
  have : LocallyCompactSpace (unitAreaLocus A) :=
    (isClosed_unitAreaLocus A).isClosedEmbedding_subtypeVal.locallyCompactSpace
  have : TopologicalSpace.MetrizableSpace (unitAreaLocus A) :=
    TopologicalSpace.metrizableSpace_of_t3_secondCountable (unitAreaLocus A)
  set M := closure (MulAction.orbit SL(2, ℝ) x₀) with hMdef
  have hρM : ρ Mᶜ = 0 := by
    have := hρν Mᶜ
    rw [smul_apply, hνM, smul_zero] at this
    exact nonpos_iff_eq_zero.1 this
  have hmom := height_moment hg hκ 𝔐 x₀ ν hheight ρ hc hρν
  have hempty : (∅ : Set (unitAreaLocus A)) ∈ 𝔐.excludedLoci x₀ := Or.inl rfl
  have hreg0 := 𝔐.isRegularHeight_height hg hκ (Or.inl rfl : (∅ : Set (unitAreaLocus A)) = ∅ ∨ _)
  obtain ⟨B₀, hB₀, hB₀s⟩ := hmom ∅ hempty
  have hF₀c : ∀ ℓ : ℝ≥0∞, ℓ ≠ ∞ → IsCompact {x | 𝔐.height hg hκ ∅ x ≤ ℓ} :=
    fun ℓ hℓ => (hreg0.compact_sublevel ℓ hℓ).1
  have hloc : ∀ N : 𝔐.excludedLoci x₀, (N : Set (unitAreaLocus A)) = ∅ ∨ 𝔐.IsLocus N.1 :=
    fun N => N.2.imp id And.left
  let Φ : 𝔐.excludedLoci x₀ → unitAreaLocus A → ℝ≥0∞ := fun N => 𝔐.height hg hκ N.1
  have hΦ : ∀ N, LowerSemicontinuous (Φ N) := fun N => (𝔐.isRegularHeight_height hg hκ (hloc N)).lsc
  have hcont : Tendsto (contAvgP ρ) atTop (𝓝 ⟨μ, hμ.isProbabilityMeasure⟩) := by
    refine tendsto_contAvgP ρ hρU isClosed_closure hρM (smul_mem_orbitClosure x₀)
      hreg0.lsc.measurable hF₀c hB₀ hB₀s Φ hΦ (fun N => hmom N.1 N.2) _ ?_
    intro ζ hζ hζM hζU hζA hζΦ
    refine classification 𝔐 x₀ μ hμ herg P hP hEMM hdec hcount hdich huniq ζ hζM hζU hζA ?_
    intro N hN
    have hreg := 𝔐.isRegularHeight_height hg hκ (hN.imp id And.left)
    by_contra hpos
    apply hζΦ ⟨N, hN⟩
    refine lintegral_eq_top_of_measure_eq_top_ne_zero hreg.lsc.measurable.aemeasurable ?_
    have : {x | 𝔐.height hg hκ N x = ∞} = N := by
      ext x
      exact hreg.eq_top_iff x
    rw [this]
    exact hpos
  refine ⟨?_, hcont⟩
  refine tendsto_discAvgP ρ hρU hreg0.lsc.measurable hF₀c hB₀
    (fun j => hB₀s j (Nat.cast_nonneg j)) _ hcont ?_
  intro τ hτ hac hτU
  exact eq_of_horocycle_invariant μ hμ herg τ hac hτU

end Stratum

/-! ### Section 2.4: the uniform lift, invariant restrictions and labels (abstract form) -/

section Lift

variable {Z Y : Type*} [TopologicalSpace Z] [MulAction SL(2, ℝ) Z] [ContinuousSMul SL(2, ℝ) Z]
  [MeasurableSpace Z] [BorelSpace Z]
  [TopologicalSpace Y] [MulAction SL(2, ℝ) Y] [ContinuousSMul SL(2, ℝ) Y]
  [MeasurableSpace Y] [BorelSpace Y]

/-- Positive-time genericity along `U`: `T⁻¹ ∫_0^T φ(u_t z) dt → ∫ φ dη` for every bounded
continuous `φ`. -/
def IsPositiveGeneric (η : Measure Z) (z : Z) : Prop :=
  ∀ φ : Z →ᵇ ℝ, Tendsto (fun T : ℝ => T⁻¹ * ∫ t in (0 : ℝ)..T, φ (SL2.uSL t • z)) atTop
    (𝓝 (∫ y, φ y ∂η))

/-- **Definition 2.4 (Labels).**  `η` is the *label* of the point `z` of the cover: a
`U`-ergodic probability measure for which `z` is generic in positive time. -/
def IsLabel (η : Measure Z) (z : Z) : Prop :=
  IsProbabilityMeasure η ∧ ErgodicSMul horocycleSubgroup Z η ∧ IsPositiveGeneric η z

/-- **Definition 2.4**: a label is *exceptional* if its projection differs from `μ`. -/
def IsExceptional (pr : Z → Y) (μ : Measure Y) (η : Measure Z) : Prop := η.map pr ≠ μ

omit [MulAction SL(2, ℝ) Z] [ContinuousSMul SL(2, ℝ) Z] [TopologicalSpace Y]
  [MulAction SL(2, ℝ) Y] [ContinuousSMul SL(2, ℝ) Y] [MeasurableSpace Y] [BorelSpace Y] in
/-- A point has at most one label (the label is well defined). -/
lemma IsPositiveGeneric.unique [TopologicalSpace.PseudoMetrizableSpace Z]
    [MulAction SL(2, ℝ) Z] {η η' : Measure Z} [IsFiniteMeasure η] [IsFiniteMeasure η']
    {z : Z} (h : IsPositiveGeneric η z) (h' : IsPositiveGeneric η' z) : η = η' :=
  ext_of_forall_integral_eq_of_IsFiniteMeasure fun φ => tendsto_nhds_unique (h φ) (h' φ)

end Lift

end BackwardMoments
end RationalBilliards
