/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.MeasureTheory.Measure.Prokhorov

/-!
# Two general facts about weak limits of probability measures

* `lintegral_le_liminf_of_lowerSemicontinuous`: the integral of a lower semicontinuous
  `[0, ∞]`-valued function is lower semicontinuous under weak convergence (the "passage to the
  limit" for heights and for the inverse systole moment in Section 2.3 of the paper).
* `tendsto_integral_smul_sub`: for a tight sequence of probability measures and group elements
  `h_n → h₀`, the integrals of `φ(h_n y)` and of `φ(h₀ y)` have the same asymptotics.
-/

open MeasureTheory Filter Topology Set BoundedContinuousFunction
open scoped ENNReal

namespace RationalBilliards

section Lsc

variable {Ω : Type*} [MeasurableSpace Ω] [TopologicalSpace Ω]

/-- Layer-cake form of the portmanteau inequality for a non-negative real function with open
strict superlevel sets. -/
lemma lintegral_ofReal_le_liminf_of_isOpen {μ : Measure Ω} {μs : ℕ → Measure Ω} {g : Ω → ℝ}
    (g_meas : Measurable g) (g_nn : 0 ≤ g) (hopen : ∀ t : ℝ, 0 < t → IsOpen {a | t < g a})
    (h_opens : ∀ G, IsOpen G → μ G ≤ atTop.liminf (fun i ↦ μs i G)) :
    ∫⁻ x, ENNReal.ofReal (g x) ∂μ ≤
      atTop.liminf (fun i ↦ ∫⁻ x, ENNReal.ofReal (g x) ∂(μs i)) := by
  simp_rw [lintegral_eq_lintegral_meas_lt _ (Eventually.of_forall g_nn) g_meas.aemeasurable]
  calc ∫⁻ (t : ℝ) in Set.Ioi 0, μ {a | t < g a}
      ≤ ∫⁻ (t : ℝ) in Set.Ioi 0, atTop.liminf (fun i ↦ (μs i) {a | t < g a}) :=
        setLIntegral_mono' measurableSet_Ioi fun t ht => h_opens _ (hopen t ht)
    _ ≤ atTop.liminf (fun i ↦ ∫⁻ (t : ℝ) in Set.Ioi 0, (μs i) {a | t < g a}) :=
        lintegral_liminf_le (fun n ↦ Antitone.measurable (fun s t hst ↦
            measure_mono (fun ω hω ↦ lt_of_le_of_lt hst hω)))

variable [OpensMeasurableSpace Ω] [HasOuterApproxClosed Ω]

/-- **Portmanteau for lower semicontinuous functions.**  If `ρ_n → ρ` weakly and `Φ ≥ 0` is
lower semicontinuous, then `∫ Φ dρ ≤ liminf ∫ Φ dρ_n`. -/
theorem lintegral_le_liminf_of_lowerSemicontinuous {ρ : ProbabilityMeasure Ω}
    {ρs : ℕ → ProbabilityMeasure Ω} (h : Tendsto ρs atTop (𝓝 ρ)) {Φ : Ω → ℝ≥0∞}
    (hΦ : LowerSemicontinuous Φ) :
    ∫⁻ x, Φ x ∂(ρ : Measure Ω) ≤ liminf (fun n => ∫⁻ x, Φ x ∂(ρs n : Measure Ω)) atTop := by
  have hΦm : Measurable Φ := hΦ.measurable
  have h_opens : ∀ G, IsOpen G →
      (ρ : Measure Ω) G ≤ atTop.liminf (fun i ↦ (ρs i : Measure Ω) G) := fun G hG =>
    ProbabilityMeasure.le_liminf_measure_open_of_tendsto h hG
  -- truncations
  have htrunc : ∀ k : ℕ, ∫⁻ x, min (Φ x) k ∂(ρ : Measure Ω) ≤
      liminf (fun n => ∫⁻ x, Φ x ∂(ρs n : Measure Ω)) atTop := by
    intro k
    set g : Ω → ℝ := fun a => (min (Φ a) k).toReal with hg
    have hne : ∀ a, min (Φ a) (k : ℝ≥0∞) ≠ ∞ := fun a =>
      ne_top_of_le_ne_top (ENNReal.natCast_ne_top k) (min_le_right _ _)
    have hofReal : ∀ a, ENNReal.ofReal (g a) = min (Φ a) k := fun a =>
      ENNReal.ofReal_toReal (hne a)
    have g_meas : Measurable g := (hΦm.min measurable_const).ennreal_toReal
    have g_nn : 0 ≤ g := fun a => ENNReal.toReal_nonneg
    have hopen : ∀ t : ℝ, 0 < t → IsOpen {a | t < g a} := by
      intro t ht
      have hset : {a | t < g a} = {a | ENNReal.ofReal t < Φ a ∧ ENNReal.ofReal t < (k : ℝ≥0∞)} := by
        ext a
        simp only [mem_ofPred_eq, hg]
        rw [← ENNReal.ofReal_lt_iff_lt_toReal ht.le (hne a), lt_min_iff]
      rw [hset]
      by_cases hk : ENNReal.ofReal t < (k : ℝ≥0∞)
      · simp only [hk, and_true]
        exact hΦ.isOpen_preimage _
      · simp only [hk, and_false, ofPred_false, isOpen_empty]
    have key := lintegral_ofReal_le_liminf_of_isOpen g_meas g_nn hopen h_opens
    simp only [hofReal] at key
    refine key.trans (liminf_le_liminf (Eventually.of_forall fun n => ?_))
    exact lintegral_mono fun x => min_le_left _ _
  have hsup : ∀ x, Φ x = ⨆ k : ℕ, min (Φ x) (k : ℝ≥0∞) := by
    intro x
    rw [← inf_iSup_eq, ENNReal.iSup_natCast, inf_top_eq]
  calc ∫⁻ x, Φ x ∂(ρ : Measure Ω) = ∫⁻ x, ⨆ k : ℕ, min (Φ x) (k : ℝ≥0∞) ∂(ρ : Measure Ω) := by
        simp_rw [← hsup]
    _ = ⨆ k : ℕ, ∫⁻ x, min (Φ x) (k : ℝ≥0∞) ∂(ρ : Measure Ω) := by
        refine lintegral_iSup (fun k => hΦm.min measurable_const) ?_
        intro i j hij x
        exact min_le_min le_rfl (by exact_mod_cast hij)
    _ ≤ liminf (fun n => ∫⁻ x, Φ x ∂(ρs n : Measure Ω)) atTop := iSup_le htrunc

end Lsc

section Tight

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [MeasurableSpace Y] [BorelSpace Y]
  {G : Type*} [TopologicalSpace G] [SMul G Y] [ContinuousSMul G Y]

/-- For a tight sequence of probability measures `ρ_n` and elements `h_n → h₀` acting
continuously, `∫ φ(h_n y) dρ_n - ∫ φ(h₀ y) dρ_n → 0` for every bounded continuous `φ`. -/
theorem tendsto_integral_smul_sub {ρs : ℕ → Measure Y} [∀ n, IsProbabilityMeasure (ρs n)]
    (htight : ∀ ε : ℝ≥0∞, 0 < ε → ∃ K : Set Y, IsCompact K ∧ ∀ n, ρs n Kᶜ ≤ ε)
    {h : ℕ → G} {h₀ : G} (hh : Tendsto h atTop (𝓝 h₀)) (φ : Y →ᵇ ℝ) :
    Tendsto (fun n => ∫ y, φ (h n • y) ∂(ρs n) - ∫ y, φ (h₀ • y) ∂(ρs n)) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  set C : ℝ := ‖φ‖ with hC
  have hC0 : 0 ≤ C := norm_nonneg _
  set δ : ℝ := ε / (2 * (1 + 2 * C)) with hδ
  have hδ0 : 0 < δ := by positivity
  have hδε : δ + 2 * C * δ < ε := by
    have : δ + 2 * C * δ = ε / 2 := by rw [hδ]; field_simp
    rw [this]; linarith
  obtain ⟨K, hK, hKm⟩ := htight (ENNReal.ofReal δ) (ENNReal.ofReal_pos.2 hδ0)
  have hKc : CompactSpace K := isCompact_iff_compactSpace.1 hK
  -- uniform convergence on `K`
  let F : C(G × K, ℝ) := ⟨fun p => φ (p.1 • (p.2 : Y)),
    φ.continuous.comp (continuous_fst.smul (continuous_subtypeVal.comp continuous_snd))⟩
  have hF : Tendsto (fun n => F.curry (h n)) atTop (𝓝 (F.curry h₀)) :=
    (F.curry.continuous.tendsto h₀).comp hh
  obtain ⟨n₀, hn₀⟩ := Metric.tendsto_atTop.1 hF δ hδ0
  refine ⟨n₀, fun n hn => ?_⟩
  have hunif : ∀ y ∈ K, |φ (h n • y) - φ (h₀ • y)| ≤ δ := by
    intro y hy
    have h1 := ContinuousMap.dist_apply_le_dist (f := F.curry (h n)) (g := F.curry h₀)
      (⟨y, hy⟩ : K)
    have h2 := (h1.trans (hn₀ n hn).le)
    simpa [F, Real.dist_eq] using h2
  have hbound : ∀ y, |φ (h n • y) - φ (h₀ • y)| ≤ δ + 2 * C * Kᶜ.indicator (fun _ => (1 : ℝ)) y := by
    intro y
    by_cases hy : y ∈ K
    · simpa [hy] using hunif y hy
    · have h1 : |φ (h n • y)| ≤ C := φ.norm_coe_le_norm _
      have h2 : |φ (h₀ • y)| ≤ C := φ.norm_coe_le_norm _
      have h3 : |φ (h n • y) - φ (h₀ • y)| ≤ 2 * C := by
        calc |φ (h n • y) - φ (h₀ • y)| ≤ |φ (h n • y)| + |φ (h₀ • y)| := abs_sub _ _
          _ ≤ 2 * C := by linarith
      simp only [mem_compl_iff, hy, not_false_eq_true, indicator_of_mem, mul_one]
      linarith
  let ψ₁ : Y →ᵇ ℝ := φ.compContinuous ⟨fun y => h n • y, continuous_const_smul (h n)⟩
  let ψ₂ : Y →ᵇ ℝ := φ.compContinuous ⟨fun y => h₀ • y, continuous_const_smul h₀⟩
  have hi₁ : Integrable (fun y => φ (h n • y)) (ρs n) := ψ₁.integrable _
  have hi₂ : Integrable (fun y => φ (h₀ • y)) (ρs n) := ψ₂.integrable _
  have hKmeas : MeasurableSet Kᶜ := hK.isClosed.measurableSet.compl
  have hib : Integrable (fun y => δ + 2 * C * Kᶜ.indicator (fun _ => (1 : ℝ)) y) (ρs n) :=
    (integrable_const _).add (((integrable_const (1 : ℝ)).indicator hKmeas).const_mul _)
  rw [Real.dist_eq, sub_zero, ← integral_sub hi₁ hi₂]
  calc |∫ y, (φ (h n • y) - φ (h₀ • y)) ∂(ρs n)|
      ≤ ∫ y, |φ (h n • y) - φ (h₀ • y)| ∂(ρs n) := abs_integral_le_integral_abs
    _ ≤ ∫ y, (δ + 2 * C * Kᶜ.indicator (fun _ => (1 : ℝ)) y) ∂(ρs n) :=
        integral_mono (hi₁.sub hi₂).abs hib hbound
    _ = δ + 2 * C * (ρs n).real Kᶜ := by
        rw [integral_add (integrable_const _) (((integrable_const (1 : ℝ)).indicator hKmeas).const_mul _),
          integral_const_mul, integral_indicator_const _ hKmeas]
        simp
    _ ≤ δ + 2 * C * δ := by
        have : (ρs n).real Kᶜ ≤ δ := by
          rw [Measure.real]
          exact ENNReal.toReal_le_of_le_ofReal hδ0.le (hKm n)
        nlinarith
    _ < ε := hδε

end Tight

end RationalBilliards
