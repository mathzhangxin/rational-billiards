/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec04_Walks.GrowthWalk

/-!
# The growth lemma: forward estimate with a single uniform shear

This file proves the last assertion of the growth lemma.  Choose the point `z` with an admissible
law `ν` and, independently, a shear `s` uniformly in `[-1, 1]`.  Then the cocycle
`c (a_N u_s) z` is within `εN` of `NΛ` outside a set of exponentially small probability
(`GrowthSetup.growth_single_shear`).

The idea: by `GrowthSetup.growth_walk` the same holds for `c (a_N u_{R_N}) z`, where `R_N` is the
accumulated shear of the bounded walk.  The law of `R_N` (`N ≥ 1`) has density exactly `1/4` on
`[-1, 1]` (`lintegral_shearSum_eq`), while the uniform law on `[-1, 1]` has density `1/2`.  So the
law of a single uniform shear is dominated by twice the law of `R_N`, jointly with the
independent point `z` (`unifShear_prod_le`).
-/

open MeasureTheory Filter Topology
open scoped ENNReal MatrixGroups

namespace RationalBilliards

/-- the uniform probability measure on `[-1, 1]` -/
noncomputable def unifShear : Measure ℝ := (2 : ℝ≥0∞)⁻¹ • (volume.restrict (Set.Icc (-1 : ℝ) 1))

instance : IsProbabilityMeasure unifShear := by
  refine ⟨?_⟩
  have h2 : ENNReal.ofReal (1 - (-1)) = 2 := by
    rw [show (1 : ℝ) - (-1) = 2 by norm_num]
    simp
  rw [unifShear, smul_apply, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter,
    Real.volume_Icc, h2, smul_eq_mul]
  exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)

/-- `2⁻¹ = 2 * 4⁻¹` in `ℝ≥0∞` -/
private lemma two_inv_eq : (2 : ℝ≥0∞)⁻¹ = 2 * (4 : ℝ≥0∞)⁻¹ := by
  have h4 : (4 : ℝ≥0∞) = 2 * 2 := by norm_num
  rw [h4, ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)), ← mul_assoc,
    ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]

/-- domination of the uniform law on `[-1, 1]` by twice the law of the accumulated shear -/
private lemma unifShear_le (N : ℕ) (hN : 1 ≤ N) {A : Set ℝ} (hA : MeasurableSet A) :
    unifShear A ≤ 2 * (Measure.infinitePi fun _ : ℕ => unifStep) (shearSum N ⁻¹' A) := by
  have hIA : MeasurableSet (Set.Icc (-1 : ℝ) 1 ∩ A) := measurableSet_Icc.inter hA
  have hF : Measurable ((Set.Icc (-1 : ℝ) 1 ∩ A).indicator (1 : ℝ → ℝ≥0∞)) :=
    measurable_one.indicator hIA
  have hsupp : ∀ x, x ∉ Set.Icc (-1 : ℝ) 1 →
      (Set.Icc (-1 : ℝ) 1 ∩ A).indicator (1 : ℝ → ℝ≥0∞) x = 0 := fun x hx =>
    Set.indicator_of_notMem (fun h => hx (Set.mem_of_mem_inter_left h)) _
  have key := lintegral_shearSum_eq N hN hF hsupp
  rw [lintegral_indicator_one hIA] at key
  have hcomp : (fun s : ℕ → ℝ => (Set.Icc (-1 : ℝ) 1 ∩ A).indicator (1 : ℝ → ℝ≥0∞)
      (shearSum N s)) = (shearSum N ⁻¹' (Set.Icc (-1 : ℝ) 1 ∩ A)).indicator 1 := by
    funext s
    by_cases hs : shearSum N s ∈ Set.Icc (-1 : ℝ) 1 ∩ A
    · rw [Set.indicator_of_mem hs, Set.indicator_of_mem (Set.mem_preimage.2 hs)]
      rfl
    · rw [Set.indicator_of_notMem hs,
        Set.indicator_of_notMem (fun h => hs (Set.mem_preimage.1 h))]
  rw [hcomp, lintegral_indicator_one (measurable_shearSum N hIA)] at key
  calc unifShear A = (2 : ℝ≥0∞)⁻¹ * volume (Set.Icc (-1 : ℝ) 1 ∩ A) := by
        rw [unifShear, smul_apply, Measure.restrict_apply hA, smul_eq_mul, Set.inter_comm]
    _ = 2 * (Measure.infinitePi fun _ : ℕ => unifStep)
          (shearSum N ⁻¹' (Set.Icc (-1 : ℝ) 1 ∩ A)) := by
        rw [key, two_inv_eq, mul_assoc]
    _ ≤ 2 * (Measure.infinitePi fun _ : ℕ => unifStep) (shearSum N ⁻¹' A) := by
        gcongr
        exact Set.inter_subset_right

/-- domination: a single uniform shear on `[-1,1]` is dominated by twice the law of the
accumulated shear of the walk (jointly with an independent point) -/
theorem unifShear_prod_le {Z : Type*} [MeasurableSpace Z] (ν : Measure Z) [SFinite ν]
    (N : ℕ) (hN : 1 ≤ N) {B : Set (ℝ × Z)} (hB : MeasurableSet B) :
    (unifShear.prod ν) B ≤
      2 * ((Measure.infinitePi fun _ : ℕ => unifStep).prod ν)
        {p | (shearSum N p.1, p.2) ∈ B} := by
  have hmap : Measurable fun p : (ℕ → ℝ) × Z => (shearSum N p.1, p.2) :=
    ((measurable_shearSum N).comp measurable_fst).prodMk measurable_snd
  have hB' : MeasurableSet {p : (ℕ → ℝ) × Z | (shearSum N p.1, p.2) ∈ B} := hmap hB
  rw [Measure.prod_apply_symm hB, Measure.prod_apply_symm hB',
    ← lintegral_const_mul' _ _ (by norm_num)]
  refine lintegral_mono fun z => ?_
  exact unifShear_le N hN (measurable_prodMk_right hB)

namespace GrowthSetup

variable {Z ι : Type*} [MetricSpace Z] [SecondCountableTopology Z] [MeasurableSpace Z]
  [BorelSpace Z] [MulAction SL(2, ℝ) Z] (G : GrowthSetup Z ι)

/-- joint continuity of `(s, z) ↦ c (g u_s) z` -/
private lemma continuous_c_mul_uSL (g : SL(2, ℝ)) :
    Continuous fun p : ℝ × Z => G.c (g * SL2.uSL p.1) p.2 := by
  simp only [G.c_mul]
  have h1 := (G.c_cont g).comp G.act_cont_u
  simp only [Function.comp_def] at h1
  exact h1.add G.c_cont_u

/-- **Growth lemma, single shear form.**  Under the hypotheses of `growth_walk`, if `z` has an
admissible law `ν` and `s` is independent and uniform in `[-1, 1]`, then `c (a_N u_s) z` is
within `εN` of `NΛ` outside a set of probability `C e^{-cN}`, uniformly in `N` and `ν`. -/
theorem growth_single_shear (Λ : ℝ)
    (hrate : ∀ ν : Measure Z, IsProbabilityMeasure ν →
      (∀ t : ℝ, ν.map (fun z => SL2.uSL t • z) = ν) → ν.map (fun z => SL2.aSL 1 • z) = ν →
      (∀ a, ν {z | G.f a z = ∞} = 0) →
      ∀ᵐ z ∂ν, Tendsto (fun n : ℕ => G.c (SL2.aSL n) z / n) atTop (𝓝 Λ))
    {ε : ℝ} (hε : 0 < ε) (Cb : ι → ℝ≥0∞) (hCb : ∀ a, Cb a ≠ ∞) :
    ∃ C c : ℝ, 0 < c ∧ ∀ (N : ℕ) (ν : Measure Z), IsProbabilityMeasure ν →
      G.toWalkSetup.Admissible Cb N ν →
      (unifShear.prod ν).real
        {p : ℝ × Z | ε * N < |G.c (SL2.aSL N * SL2.uSL p.1) p.2 - N * Λ|} ≤
          C * Real.exp (-c * N) := by
  obtain ⟨C, c, hc, h⟩ := G.growth_walk Λ hrate hε Cb hCb
  refine ⟨max (2 * C) 1, c, hc, fun N ν hν hadm => ?_⟩
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · -- `N = 0`: the trivial bound
    calc (unifShear.prod ν).real _ ≤ 1 := measureReal_le_one
      _ ≤ max (2 * C) 1 * Real.exp (-c * (0 : ℕ)) := by
        simp
  · have hmeasB : MeasurableSet
        {p : ℝ × Z | ε * N < |G.c (SL2.aSL N * SL2.uSL p.1) p.2 - N * Λ|} := by
      have hcont : Continuous fun p : ℝ × Z =>
          |G.c (SL2.aSL N * SL2.uSL p.1) p.2 - N * Λ| :=
        continuous_abs.comp ((G.continuous_c_mul_uSL (SL2.aSL N)).sub continuous_const)
      exact measurableSet_lt measurable_const hcont.measurable
    have hdom := unifShear_prod_le ν N hN hmeasB
    -- the truncation of the steps is invisible almost surely
    have hae : ∀ᵐ p ∂((Measure.infinitePi fun _ : ℕ => unifStep).prod ν),
        (fun i => clamp2 (p.1 i)) = p.1 :=
      (Measure.quasiMeasurePreserving_fst
        (μ := Measure.infinitePi fun _ : ℕ => unifStep) (ν := ν)).ae ae_clamp2_seq_eq
    have hcongr : ((Measure.infinitePi fun _ : ℕ => unifStep).prod ν)
        {p | (shearSum N p.1, p.2) ∈
          {p : ℝ × Z | ε * N < |G.c (SL2.aSL N * SL2.uSL p.1) p.2 - N * Λ|}} =
        (G.toWalkSetup.law ν)
          {p | ε * N < |G.c (SL2.aSL N * SL2.uSL (shearSum N (fun i => clamp2 (p.1 i)))) p.2
            - N * Λ|} := by
      refine measure_congr (Filter.Eventually.set_eq ?_)
      filter_upwards [hae] with p hp
      rw [hp]
    rw [hcongr] at hdom
    have hw := h N ν hν hadm
    have hreal : (unifShear.prod ν).real
        {p : ℝ × Z | ε * N < |G.c (SL2.aSL N * SL2.uSL p.1) p.2 - N * Λ|} ≤
        2 * (G.toWalkSetup.law ν).real
          {p | ε * N < |G.c (SL2.aSL N * SL2.uSL (shearSum N (fun i => clamp2 (p.1 i)))) p.2
            - N * Λ|} := by
      rw [measureReal_def, measureReal_def]
      have h2 := ENNReal.toReal_mono
        (ENNReal.mul_ne_top (by norm_num) (measure_ne_top _ _)) hdom
      rwa [ENNReal.toReal_mul, ENNReal.toReal_ofNat] at h2
    have hexp : 0 ≤ Real.exp (-c * N) := (Real.exp_pos _).le
    calc (unifShear.prod ν).real
          {p : ℝ × Z | ε * N < |G.c (SL2.aSL N * SL2.uSL p.1) p.2 - N * Λ|}
        ≤ 2 * (C * Real.exp (-c * N)) := hreal.trans (by linarith)
      _ = 2 * C * Real.exp (-c * N) := by ring
      _ ≤ max (2 * C) 1 * Real.exp (-c * N) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) hexp

end GrowthSetup

end RationalBilliards
