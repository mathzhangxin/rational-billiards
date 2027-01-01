/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec02_Criterion.Heights
import RationalBilliards.Sec02_Criterion.WeakLimits
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric

/-!
# Circle measures and the reduction of Theorem 1.1 to the backward moment criterion

For a space `Y` with a continuous action of `SL(2, ℝ)` we define the circle measures
`circleMeasure t x` (the push-forward of normalized angular measure under `θ ↦ a_t r_θ x`) and
prove the abstract form of the argument of Section 2.3 of the paper
(`tendsto_circleMeasure_of_criterion`): if

* there is a regularized height for the empty locus (this gives tightness),
* a family of lower semicontinuous functions `Φ i` has bounded circle averages at `x₀` for large
  times, and
* every `U`-invariant probability measure on a closed set `M` containing the orbit of `x₀` whose
  backward translates `(a_{-j})_* ν` have uniformly bounded `Φ i`-moments equals `μ`,

then the circle measures of `x₀` converge weakly to `μ`.
-/

open MeasureTheory Filter Topology Set Real BoundedContinuousFunction
open scoped Dynamics ENNReal MatrixGroups

namespace RationalBilliards

open Moduli

/-! ### Algebra of the one-parameter subgroups -/

namespace SL2

lemma aSL_mul (s t : ℝ) : aSL s * aSL t = aSL (s + t) := by
  apply Subtype.ext
  change a s * a t = a (s + t)
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [a, Matrix.mul_apply, Fin.sum_univ_two, exp_add]
  ring

lemma rSL_mul (α β : ℝ) : rSL α * rSL β = rSL (α + β) := by
  apply Subtype.ext
  change r α * r β = r (α + β)
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [r, Matrix.mul_apply, Fin.sum_univ_two, cos_add, sin_add] <;> ring

lemma aSL_zero : aSL 0 = 1 := by
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;> simp [aSL, a]

lemma rSL_periodic : Function.Periodic rSL (2 * π) := by
  intro θ
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rSL, r]

lemma aSL_neg_mul_aSL (t : ℝ) : aSL (-t) * aSL t = 1 := by
  rw [aSL_mul, neg_add_cancel, aSL_zero]

/-- `a_t r_{-s e^{-2t}} a_{-t} → u_s` in `SL(2, ℝ)`. -/
lemma tendsto_aSL_rSL_aSL (s : ℝ) :
    Tendsto (fun t : ℝ => aSL t * rSL (-s * exp (-2 * t)) * aSL (-t)) atTop (𝓝 (uSL s)) := by
  exact tendsto_subtype_rng.2 (aConj_rot_tendsto s)

end SL2

/-! ### Circle measures -/

section CircleMeasure

variable {Y : Type*} [TopologicalSpace Y] [MulAction SL(2, ℝ) Y] [ContinuousSMul SL(2, ℝ) Y]
  [MeasurableSpace Y] [BorelSpace Y]

omit [MeasurableSpace Y] [BorelSpace Y] in
lemma continuous_circle (t : ℝ) (x : Y) :
    Continuous fun θ : ℝ => (SL2.aSL t * SL2.rSL θ) • x :=
  (continuous_const.mul SL2.continuous_rSL).smul continuous_const

/-- The **circle measure** of radius `t` through `x`: the push-forward of normalized Lebesgue
measure on `(0, 2π]` under `θ ↦ a_t r_θ x`. -/
noncomputable def circleMeasure (t : ℝ) (x : Y) : Measure Y :=
  (ENNReal.ofReal (2 * π))⁻¹ •
    (volume.restrict (Ioc 0 (2 * π))).map (fun θ : ℝ => (SL2.aSL t * SL2.rSL θ) • x)

lemma two_pi_ne_zero' : ENNReal.ofReal (2 * π) ≠ 0 := by simpa using Real.pi_pos

instance (t : ℝ) (x : Y) : IsProbabilityMeasure (circleMeasure t x : Measure Y) := by
  constructor
  rw [circleMeasure, smul_apply, Measure.map_apply (continuous_circle t x).measurable
    MeasurableSet.univ, preimage_univ, Measure.restrict_apply MeasurableSet.univ, univ_inter,
    Real.volume_Ioc, sub_zero, smul_eq_mul]
  exact ENNReal.inv_mul_cancel two_pi_ne_zero' ENNReal.ofReal_ne_top

lemma lintegral_circleMeasure {F : Y → ℝ≥0∞} (hF : Measurable F) (t : ℝ) (x : Y) :
    ∫⁻ y, F y ∂(circleMeasure t x) = circleAvg t F x := by
  rw [circleMeasure, lintegral_smul_measure, lintegral_map hF (continuous_circle t x).measurable]
  rfl

lemma integral_circleMeasure (φ : Y →ᵇ ℝ) (t : ℝ) (x : Y) :
    ∫ y, φ y ∂(circleMeasure t x) =
      (2 * π)⁻¹ * ∫ θ in (0 : ℝ)..2 * π, φ ((SL2.aSL t * SL2.rSL θ) • x) := by
  rw [circleMeasure, integral_smul_measure,
    integral_map (continuous_circle t x).aemeasurable φ.continuous.aestronglyMeasurable,
    intervalIntegral.integral_of_le (by positivity), ENNReal.toReal_inv,
    ENNReal.toReal_ofReal (by positivity), smul_eq_mul]

lemma circleMeasure_compl_eq_zero {M : Set Y} (hM : MeasurableSet M) {x : Y}
    (hx : ∀ h : SL(2, ℝ), h • x ∈ M) (t : ℝ) : circleMeasure t x Mᶜ = 0 := by
  rw [circleMeasure, smul_apply, Measure.map_apply (continuous_circle t x).measurable
    hM.compl]
  have : (fun θ : ℝ => (SL2.aSL t * SL2.rSL θ) • x) ⁻¹' Mᶜ = ∅ := by
    ext θ
    simp [hx]
  rw [this]
  simp

/-- The backward (or forward) translate of a circle measure is a circle measure. -/
lemma map_aSL_circleMeasure (j t : ℝ) (x : Y) :
    (circleMeasure t x).map (fun y => SL2.aSL j • y) = circleMeasure (j + t) x := by
  have hm : Measurable fun y : Y => SL2.aSL j • y := (continuous_const_smul _).measurable
  rw [circleMeasure, circleMeasure, Measure.map_smul]
  · rw [Measure.map_map hm (continuous_circle t x).measurable]
    congr 2
    ext θ
    simp only [Function.comp_apply, ← mul_smul, ← mul_assoc, SL2.aSL_mul]
  · exact hm.aemeasurable

/-- Rotation invariance of the circle measure, in the form used for `U`-invariance: the element
`a_t r_β a_{-t}` preserves the circle measure of radius `t`. -/
lemma integral_rot_circleMeasure (φ : Y →ᵇ ℝ) (t β : ℝ) (x : Y) :
    ∫ y, φ ((SL2.aSL t * SL2.rSL β * SL2.aSL (-t)) • y) ∂(circleMeasure t x) =
      ∫ y, φ y ∂(circleMeasure t x) := by
  let ψ : Y →ᵇ ℝ := φ.compContinuous
    ⟨fun y => (SL2.aSL t * SL2.rSL β * SL2.aSL (-t)) • y, continuous_const_smul _⟩
  have h1 : ∫ y, φ ((SL2.aSL t * SL2.rSL β * SL2.aSL (-t)) • y) ∂(circleMeasure t x) =
      ∫ y, ψ y ∂(circleMeasure t x) := rfl
  rw [h1, integral_circleMeasure, integral_circleMeasure]
  congr 1
  set f : ℝ → ℝ := fun θ => φ ((SL2.aSL t * SL2.rSL θ) • x) with hf
  have hper : Function.Periodic f (2 * π) := fun θ => by
    simp only [hf, SL2.rSL_periodic θ]
  have h2 : ∀ θ, ψ ((SL2.aSL t * SL2.rSL θ) • x) = f (β + θ) := by
    intro θ
    change φ ((SL2.aSL t * SL2.rSL β * SL2.aSL (-t)) • (SL2.aSL t * SL2.rSL θ) • x) = _
    rw [← mul_smul]
    have : SL2.aSL t * SL2.rSL β * SL2.aSL (-t) * (SL2.aSL t * SL2.rSL θ) =
        SL2.aSL t * SL2.rSL (β + θ) := by
      rw [← SL2.rSL_mul]
      calc SL2.aSL t * SL2.rSL β * SL2.aSL (-t) * (SL2.aSL t * SL2.rSL θ)
          = SL2.aSL t * SL2.rSL β * (SL2.aSL (-t) * SL2.aSL t) * SL2.rSL θ := by group
        _ = SL2.aSL t * (SL2.rSL β * SL2.rSL θ) := by rw [SL2.aSL_neg_mul_aSL]; group
    rw [this]
  simp_rw [h2]
  rw [intervalIntegral.integral_comp_add_left f β]
  have := hper.intervalIntegral_add_eq (β + 0) 0
  simpa [add_assoc] using this

end CircleMeasure

/-! ### From the criterion to the circle limit -/

section Criterion

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [TopologicalSpace.PseudoMetrizableSpace Y]
  [SecondCountableTopology Y] [MulAction SL(2, ℝ) Y] [ContinuousSMul SL(2, ℝ) Y]
  [MeasurableSpace Y] [BorelSpace Y]

/-- The circle measure as a probability measure. -/
noncomputable def circleProb (t : ℝ) (x : Y) : ProbabilityMeasure Y :=
  ⟨circleMeasure t x, inferInstance⟩

omit [T2Space Y] [TopologicalSpace.PseudoMetrizableSpace Y] [SecondCountableTopology Y] in
/-- Tightness of the circle measures of `x₀` for large times, from a regularized height for the
empty locus (Markov's inequality and the contraction estimate). -/
theorem exists_tight_circleMeasure {F₀ : Y → ℝ≥0∞} (hF₀ : IsRegularHeight (∅ : Set Y) F₀)
    (x₀ : Y) : ∃ t₀ : ℝ, ∀ ε : ℝ≥0∞, 0 < ε →
      ∃ K : Set Y, IsCompact K ∧ ∀ t, t₀ < t → circleMeasure t x₀ Kᶜ ≤ ε := by
  obtain ⟨b, hb, hcontr⟩ := hF₀.contraction
  obtain ⟨t₀, -, hc⟩ := hcontr (1 / 2) (by norm_num) (by norm_num)
  have hx₀ : F₀ x₀ ≠ ∞ := fun h => (hF₀.eq_top_iff x₀).1 h
  set B : ℝ≥0∞ := ENNReal.ofReal (1 / 2) * F₀ x₀ + b with hBdef
  have hB : B ≠ ∞ := ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top hx₀, hb⟩
  have hF₀m : Measurable F₀ := hF₀.lsc.measurable
  have hBt : ∀ t, t₀ < t → ∫⁻ y, F₀ y ∂(circleMeasure t x₀) ≤ B := fun t ht => by
    rw [lintegral_circleMeasure hF₀m]
    exact hc x₀ (notMem_empty _) t ht
  refine ⟨t₀, fun ε hε => ?_⟩
  by_cases hε' : ε = ∞
  · exact ⟨∅, isCompact_empty, fun t _ => hε' ▸ le_top⟩
  set L : ℝ≥0∞ := B / ε + 1 with hL
  have hLtop : L ≠ ∞ :=
    ENNReal.add_ne_top.2 ⟨ENNReal.div_ne_top hB hε.ne', ENNReal.one_ne_top⟩
  have hL0 : L ≠ 0 := (lt_of_lt_of_le zero_lt_one le_add_self).ne'
  refine ⟨{x | F₀ x ≤ L}, (hF₀.compact_sublevel L hLtop).1, fun t ht => ?_⟩
  calc circleMeasure t x₀ {x | F₀ x ≤ L}ᶜ ≤ circleMeasure t x₀ {x | L ≤ F₀ x} :=
        measure_mono (fun x (hx : ¬ F₀ x ≤ L) => (not_le.1 hx).le)
    _ ≤ (∫⁻ y, F₀ y ∂(circleMeasure t x₀)) / L :=
        meas_ge_le_lintegral_div hF₀m.aemeasurable hL0 hLtop
    _ ≤ B / L := ENNReal.div_le_div_right (hBt t ht) L
    _ ≤ ε := by
        apply ENNReal.div_le_of_le_mul
        calc B = ε * (B / ε) := (ENNReal.mul_div_cancel hε.ne' hε').symm
          _ ≤ ε * L := by gcongr; exact le_self_add

/-- **The argument of Section 2.3 of the paper, in abstract form.**  Tightness comes from a
regularized height for the empty locus; every weak limit `ν` of circle measures along
`t_i → ∞` is supported on `M`, is `U`-invariant (because `a_t r_{-s e^{-2t}} a_{-t} → u_s` and
the angle shift preserves the circle measure), and its backward translates `(a_{-j})_* ν` are
again circle limits (at the times `t_i - j`), so they inherit the bounds on the circle averages
of the lower semicontinuous functions `Φ i`.  The criterion then identifies `ν` with `μ`. -/
theorem tendsto_circleMeasure_of_criterion (x₀ : Y) (μ : ProbabilityMeasure Y) {M : Set Y}
    (hM : IsClosed M) (hMorb : ∀ h : SL(2, ℝ), h • x₀ ∈ M)
    {F₀ : Y → ℝ≥0∞} (hF₀ : IsRegularHeight (∅ : Set Y) F₀)
    {ι : Type*} (Φ : ι → Y → ℝ≥0∞) (hΦ : ∀ i, LowerSemicontinuous (Φ i))
    (hbound : ∀ i, ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∃ T : ℝ, ∀ t : ℝ, T < t → circleAvg t (Φ i) x₀ ≤ C)
    (criterion : ∀ ν : Measure Y, IsProbabilityMeasure ν → ν Mᶜ = 0 →
      (∀ s : ℝ, ν.map (fun y => SL2.uSL s • y) = ν) →
      (∀ i, ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ j : ℕ,
        ∫⁻ y, Φ i y ∂(ν.map fun y => SL2.aSL (-(j : ℝ)) • y) ≤ C) →
      ν = (μ : Measure Y)) :
    Tendsto (fun t : ℝ => circleProb t x₀) atTop (𝓝 μ) := by
  classical
  obtain ⟨t₀, htight⟩ := exists_tight_circleMeasure hF₀ x₀
  -- reduce to subsequences
  apply tendsto_of_subseq_tendsto
  intro ns hns
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hns.eventually (eventually_gt_atTop t₀))
  set ts : ℕ → ℝ := fun n => ns (n + N) with hts_def
  have hts : ∀ n, t₀ < ts n := fun n => hN (n + N) (Nat.le_add_left N n)
  have htsTop : Tendsto ts atTop atTop := hns.comp (tendsto_add_atTop_nat N)
  have hSt : IsTightMeasureSet
      {((ρ : ProbabilityMeasure Y) : Measure Y) | ρ ∈ range fun n => circleProb (ts n) x₀} := by
    rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
    intro ε hε
    obtain ⟨K, hK, h⟩ := htight ε hε
    refine ⟨K, hK, ?_⟩
    rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩
    exact h _ (hts n)
  have hcomp := isCompact_closure_of_isTightMeasureSet hSt
  obtain ⟨ν, -, φ', hφ', hlim⟩ :=
    hcomp.tendsto_subseq (fun n => subset_closure (mem_range_self n))
  suffices hνμ : ν = μ by
    refine ⟨fun n => φ' n + N, ?_⟩
    rw [← hνμ]
    exact hlim
  set τ : ℕ → ℝ := fun n => ts (φ' n) with hτdef
  have hτ : ∀ n, t₀ < τ n := fun n => hts _
  have hτTop : Tendsto τ atTop atTop := htsTop.comp hφ'.tendsto_atTop
  have hlim' : Tendsto (fun n => circleProb (τ n) x₀) atTop (𝓝 ν) := hlim
  refine Subtype.ext (criterion (ν : Measure Y) inferInstance ?_ ?_ ?_)
  · -- the limit is supported on `M`
    have h1 := ProbabilityMeasure.le_liminf_measure_open_of_tendsto hlim' hM.isOpen_compl
    have h2 : ∀ n, ((circleProb (τ n) x₀ : ProbabilityMeasure Y) : Measure Y) Mᶜ = 0 :=
      fun n => circleMeasure_compl_eq_zero hM.measurableSet hMorb _
    simp only [h2, liminf_const] at h1
    exact le_antisymm h1 bot_le
  · -- the limit is `U`-invariant
    intro s
    apply ext_of_forall_integral_eq_of_IsFiniteMeasure
    intro φ
    have hmeas : AEMeasurable (fun y : Y => SL2.uSL s • y) (ν : Measure Y) :=
      (continuous_const_smul _).measurable.aemeasurable
    rw [integral_map hmeas φ.continuous.aestronglyMeasurable]
    let φu : Y →ᵇ ℝ := φ.compContinuous ⟨fun y => SL2.uSL s • y, continuous_const_smul _⟩
    have hw := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hlim'
    have L1 : Tendsto (fun n => ∫ y, φ (SL2.uSL s • y) ∂(circleMeasure (τ n) x₀)) atTop
        (𝓝 (∫ y, φ (SL2.uSL s • y) ∂(ν : Measure Y))) := hw φu
    have L2 : Tendsto (fun n => ∫ y, φ y ∂(circleMeasure (τ n) x₀)) atTop
        (𝓝 (∫ y, φ y ∂(ν : Measure Y))) := hw φ
    set hseq : ℕ → SL(2, ℝ) := fun n =>
      SL2.aSL (τ n) * SL2.rSL (-s * exp (-2 * τ n)) * SL2.aSL (-(τ n)) with hseq_def
    have hh : Tendsto hseq atTop (𝓝 (SL2.uSL s)) := (SL2.tendsto_aSL_rSL_aSL s).comp hτTop
    have L4 := tendsto_integral_smul_sub (ρs := fun n => circleMeasure (τ n) x₀)
      (fun ε hε => by
        obtain ⟨K, hK, h⟩ := htight ε hε
        exact ⟨K, hK, fun n => h _ (hτ n)⟩) hh φ
    have L3 : ∀ n, ∫ y, φ (hseq n • y) ∂(circleMeasure (τ n) x₀) =
        ∫ y, φ y ∂(circleMeasure (τ n) x₀) := fun n => integral_rot_circleMeasure φ _ _ _
    simp only [L3] at L4
    have L5 : Tendsto (fun n => ∫ y, φ (SL2.uSL s • y) ∂(circleMeasure (τ n) x₀)) atTop
        (𝓝 (∫ y, φ y ∂(ν : Measure Y))) := by
      have := L2.sub L4
      simpa using this
    exact tendsto_nhds_unique L1 L5
  · -- the backward translates inherit the moment bounds
    intro i
    obtain ⟨C, hC, T, hT⟩ := hbound i
    refine ⟨C, hC, fun j => ?_⟩
    have hcont : Continuous fun y : Y => SL2.aSL (-(j : ℝ)) • y := continuous_const_smul _
    have hmap := ((ProbabilityMeasure.continuous_map hcont).tendsto ν).comp hlim'
    have hA := lintegral_le_liminf_of_lowerSemicontinuous hmap (hΦ i)
    refine le_trans hA (liminf_le_of_frequently_le' (Eventually.frequently ?_))
    have : ∀ᶠ n in atTop, T + j < τ n := hτTop.eventually (eventually_gt_atTop _)
    filter_upwards [this] with n hn
    have key := hT (-(j : ℝ) + τ n) (by linarith)
    rw [← lintegral_circleMeasure (hΦ i).measurable, ← map_aSL_circleMeasure] at key
    exact key

end Criterion

end RationalBilliards
