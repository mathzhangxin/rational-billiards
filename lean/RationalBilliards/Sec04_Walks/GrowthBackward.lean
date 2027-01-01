/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec04_Walks.GrowthWalk

/-!
# The growth lemma: the backward estimate (4.2)

Let `G : GrowthSetup Z ι` be the data of the growth lemma: an action of `SL(2, ℝ)` on `Z` (the
bundle of `l`-planes) and an additive cocycle `c` (the logarithmic volume of the transported
plane).  The forward walk form `GrowthSetup.growth_walk` says that `c (a_N u_{R_N}) z` is within
`εN` of `NΛ` outside a set of probability `C e^{-cN}`, where `R_N` is the accumulated shear of
the bounded walk and `z` has an admissible law.

This file deduces the backward estimate `GrowthSetup.growth_backward`: for a `U`-invariant
distribution `ν` of planes whose push-back `ν₀ = (a_{-N})_* ν` is admissible,
`c (a_{-N}) z` is within `εN` of `-NΛ` outside a set of `ν`-probability `C e^{-cN}`.

The idea:

* the shear `R_N` of the (truncated) walk is bounded by `4` (`abs_shearSum_clamp_le`), so the
  cocycle on `u_{R_N}` is bounded by `2 Cc` (`abs_c_uSL_le`);
* as `ν₀` is `U`-invariant, the endpoint `a_N u_{R_N} z₀` of the walk started from `ν₀` has law
  `(a_N)_* ν₀ = ν` (`map_endpoint_of_invariant`);
* by the cocycle identity for `a_{-N} · a_N u_R = u_R`,
  `c (a_{-N}) (a_N u_R z₀) + NΛ = c (u_R) z₀ - (c (a_N u_R) z₀ - NΛ)`,
  so a deviation `> εN` of the left side forces a deviation `> εN / 2` in `growth_walk` as soon
  as `2 Cc ≤ εN / 2`; the finitely many smaller `N` are absorbed in the constant.
-/

open MeasureTheory Filter Topology
open scoped ENNReal MatrixGroups

namespace RationalBilliards

/-! ### The shear of the truncated walk -/

private lemma exp_neg_two_mul_le_half_pow (i : ℕ) : Real.exp (-2 * i) ≤ (1 / 2) ^ i := by
  have h2 : (2 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
  have h3 : Real.exp (-2) ≤ 1 / 2 := by
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ (by norm_num) h2
  rw [mul_comm, Real.exp_natCast_mul]
  exact pow_le_pow_left₀ (Real.exp_pos _).le h3 i

private lemma abs_clamp2_le (s : ℝ) : |clamp2 s| ≤ 2 :=
  abs_le.2 (clamp2_mem s)

private lemma abs_shearSum_clamp_le_aux (j : ℕ) (s : ℕ → ℝ) :
    |shearSum j (fun i => clamp2 (s i))| ≤ 4 * (1 - (1 / 2) ^ j) := by
  induction j with
  | zero => simp [shearSum]
  | succ j ih =>
    rw [shearSum_succ]
    have h1 : |Real.exp (-2 * j) * clamp2 (s j)| ≤ (1 / 2) ^ j * 2 := by
      rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul (exp_neg_two_mul_le_half_pow j) (abs_clamp2_le _) (abs_nonneg _)
        (by positivity)
    calc |shearSum j (fun i => clamp2 (s i)) + Real.exp (-2 * j) * clamp2 (s j)|
        ≤ |shearSum j (fun i => clamp2 (s i))| + |Real.exp (-2 * j) * clamp2 (s j)| :=
          abs_add_le _ _
      _ ≤ 4 * (1 - (1 / 2) ^ j) + (1 / 2) ^ j * 2 := add_le_add ih h1
      _ = 4 * (1 - (1 / 2) ^ (j + 1)) := by ring

namespace GrowthSetup

/-- the accumulated shear of the clamped walk is bounded by `4` -/
lemma abs_shearSum_clamp_le (N : ℕ) (s : ℕ → ℝ) :
    |shearSum N (fun i => clamp2 (s i))| ≤ 4 := by
  have h := abs_shearSum_clamp_le_aux N s
  have h2 : (0 : ℝ) ≤ (1 / 2) ^ N := by positivity
  linarith

variable {Z ι : Type*} [MetricSpace Z] [SecondCountableTopology Z] [MeasurableSpace Z]
  [BorelSpace Z] [MulAction SL(2, ℝ) Z] (G : GrowthSetup Z ι)

/-- bound for the cocycle on `u_r`, `|r| ≤ 4` -/
lemma abs_c_uSL_le {r : ℝ} (hr : |r| ≤ 4) (z : Z) : |G.c (SL2.uSL r) z| ≤ 2 * G.Cc := by
  have hmem : r / 2 ∈ Set.Icc (-2 : ℝ) 2 := by
    obtain ⟨h1, h2⟩ := abs_le.1 hr
    exact ⟨by linarith, by linarith⟩
  have e : SL2.uSL r = SL2.uSL (r / 2) * SL2.uSL (r / 2) := by
    rw [SL2.uSL_mul, add_halves]
  rw [e, G.c_mul]
  have h1 := G.c_bdd_u (r / 2) hmem (SL2.uSL (r / 2) • z)
  have h2 := G.c_bdd_u (r / 2) hmem z
  calc |G.c (SL2.uSL (r / 2)) (SL2.uSL (r / 2) • z) + G.c (SL2.uSL (r / 2)) z|
      ≤ |G.c (SL2.uSL (r / 2)) (SL2.uSL (r / 2) • z)| + |G.c (SL2.uSL (r / 2)) z| :=
        abs_add_le _ _
    _ ≤ 2 * G.Cc := by linarith

/-! ### The endpoint of the walk started from a `U`-invariant measure -/

include G in
/-- the endpoint of the truncated walk is a measurable function of the steps and the start -/
lemma measurable_endpoint (N : ℕ) :
    Measurable fun p : (ℕ → ℝ) × Z => stepProd N (fun i => clamp2 (p.1 i)) • p.2 := by
  have h := G.toWalkSetup.measurable_walk N
  simp only [walk_toWalkSetup] at h
  exact h

/-- the endpoint of the walk started from a `U`-invariant measure `ν₀` has law `(a_N)_* ν₀` -/
theorem map_endpoint_of_invariant (ν₀ : Measure Z) [IsProbabilityMeasure ν₀]
    (hν₀ : ∀ t : ℝ, ν₀.map (fun z => SL2.uSL t • z) = ν₀) (N : ℕ) :
    (G.toWalkSetup.law ν₀).map
      (fun p => stepProd N (fun i => clamp2 (p.1 i)) • p.2) = ν₀.map (fun z => SL2.aSL N • z) := by
  have hmeas : ∀ g : SL(2, ℝ), Measurable fun z : Z => g • z := fun g =>
    (G.act_cont g).measurable
  have hY := G.measurable_endpoint N
  ext B hB
  have hs : ∀ s : ℕ → ℝ,
      ν₀ (Prod.mk s ⁻¹' ((fun p : (ℕ → ℝ) × Z =>
        stepProd N (fun i => clamp2 (p.1 i)) • p.2) ⁻¹' B)) =
        ν₀ ((fun z => SL2.aSL N • z) ⁻¹' B) := by
    intro s
    have h : (ν₀.map (fun z => SL2.uSL (shearSum N fun i => clamp2 (s i)) • z))
        ((fun z => SL2.aSL N • z) ⁻¹' B) = ν₀ ((fun z => SL2.aSL N • z) ⁻¹' B) := by
      rw [hν₀]
    rw [Measure.map_apply (hmeas _) (hmeas _ hB)] at h
    rw [← h]
    congr 1
    ext z
    simp only [Set.mem_preimage, stepProd_eq, mul_smul]
  rw [Measure.map_apply hY hB, Measure.map_apply (hmeas _) hB, WalkSetup.law,
    Measure.prod_apply (hY hB)]
  simp only [hs, lintegral_const, measure_univ, mul_one]

/-! ### The backward estimate -/

/-- **Growth lemma, estimate (4.2)**: for a `U`-invariant distribution `ν` of planes whose
push-back by `a_{-N}` is admissible, the backward logarithmic Jacobian over time `N` is within
`εN` of `-NΛ` outside a set of probability `C e^{-cN}`. -/
theorem growth_backward (Λ : ℝ)
    (hrate : ∀ ν : Measure Z, IsProbabilityMeasure ν →
      (∀ t : ℝ, ν.map (fun z => SL2.uSL t • z) = ν) → ν.map (fun z => SL2.aSL 1 • z) = ν →
      (∀ a, ν {z | G.f a z = ∞} = 0) →
      ∀ᵐ z ∂ν, Tendsto (fun n : ℕ => G.c (SL2.aSL n) z / n) atTop (𝓝 Λ))
    {ε : ℝ} (hε : 0 < ε) (Cb : ι → ℝ≥0∞) (hCb : ∀ a, Cb a ≠ ∞) :
    ∃ C c : ℝ, 0 < c ∧ ∀ (N : ℕ) (ν : Measure Z), IsProbabilityMeasure ν →
      (∀ t : ℝ, ν.map (fun z => SL2.uSL t • z) = ν) →
      G.toWalkSetup.Admissible Cb N (ν.map (fun z => SL2.aSL (-(N : ℝ)) • z)) →
      ν.real {z | ε * N < |G.c (SL2.aSL (-(N : ℝ))) z + N * Λ|} ≤ C * Real.exp (-c * N) := by
  obtain ⟨C₀, c₀, hc₀, h₀⟩ := G.growth_walk Λ hrate (half_pos hε) Cb hCb
  have hmeas : ∀ g : SL(2, ℝ), Measurable fun z : Z => g • z := fun g =>
    (G.act_cont g).measurable
  refine ⟨max C₀ 0 + Real.exp (c₀ * (4 * |G.Cc| / ε)), c₀, hc₀, fun N ν hν hU hadm => ?_⟩
  have hexp : 0 < Real.exp (-c₀ * N) := Real.exp_pos _
  rcases lt_or_ge (N : ℝ) (4 * |G.Cc| / ε) with hN | hN
  · -- small `N`: the trivial bound
    have h1 : ν.real {z | ε * N < |G.c (SL2.aSL (-(N : ℝ))) z + N * Λ|} ≤ 1 := measureReal_le_one
    have h2 : 1 ≤ Real.exp (c₀ * (4 * |G.Cc| / ε)) * Real.exp (-c₀ * N) := by
      rw [← Real.exp_add]
      refine Real.one_le_exp ?_
      nlinarith
    have h3 : 0 ≤ max C₀ 0 * Real.exp (-c₀ * N) :=
      mul_nonneg (le_max_right _ _) hexp.le
    rw [add_mul]
    linarith
  · -- large `N`: reduce to the forward walk started from `(a_{-N})_* ν`
    have hCc : 2 * G.Cc ≤ ε / 2 * N := by
      have h1 : 4 * |G.Cc| ≤ ε * N := by
        have h := (div_le_iff₀ hε).1 hN
        linarith
      have h2 := le_abs_self G.Cc
      linarith
    have hprob : IsProbabilityMeasure (ν.map (fun z => SL2.aSL (-(N : ℝ)) • z)) :=
      (Measure.isProbabilityMeasure_map_iff (hmeas _).aemeasurable).2 hν
    -- the push-back is `U`-invariant
    have hU₀ : ∀ t : ℝ, (ν.map (fun z => SL2.aSL (-(N : ℝ)) • z)).map
        (fun z => SL2.uSL t • z) = ν.map (fun z => SL2.aSL (-(N : ℝ)) • z) := by
      intro t
      rw [Measure.map_map (hmeas _) (hmeas _)]
      have e : ((fun z : Z => SL2.uSL t • z) ∘ fun z : Z => SL2.aSL (-(N : ℝ)) • z) =
          (fun z : Z => SL2.aSL (-(N : ℝ)) • z) ∘
            fun z : Z => SL2.uSL (Real.exp (-2 * -(N : ℝ)) * t) • z := by
        funext z
        simp only [Function.comp_apply, ← mul_smul, SL2.uSL_mul_aSL]
      rw [e, ← Measure.map_map (hmeas _) (hmeas _), hU]
    -- the endpoint of the walk has law `ν`
    have hend : (G.toWalkSetup.law (ν.map (fun z => SL2.aSL (-(N : ℝ)) • z))).map
        (fun p => stepProd N (fun i => clamp2 (p.1 i)) • p.2) = ν := by
      rw [G.map_endpoint_of_invariant _ hU₀ N, Measure.map_map (hmeas _) (hmeas _)]
      have e : ((fun z : Z => SL2.aSL (N : ℝ) • z) ∘ fun z : Z => SL2.aSL (-(N : ℝ)) • z) =
          id := by
        funext z
        simp only [Function.comp_apply, ← mul_smul, SL2.aSL_mul, add_neg_cancel, SL2.aSL_zero,
          one_smul, id]
      rw [e, Measure.map_id]
    have hS : MeasurableSet {z : Z | ε * N < |G.c (SL2.aSL (-(N : ℝ))) z + N * Λ|} :=
      measurableSet_lt measurable_const
        (continuous_abs.measurable.comp ((G.c_cont _).measurable.add_const _))
    have h₁ := h₀ N _ hprob hadm
    calc ν.real {z | ε * N < |G.c (SL2.aSL (-(N : ℝ))) z + N * Λ|}
        = (G.toWalkSetup.law (ν.map (fun z => SL2.aSL (-(N : ℝ)) • z))).real
            ((fun p : (ℕ → ℝ) × Z => stepProd N (fun i => clamp2 (p.1 i)) • p.2) ⁻¹'
              {z | ε * N < |G.c (SL2.aSL (-(N : ℝ))) z + N * Λ|}) := by
          rw [← map_measureReal_apply (G.measurable_endpoint N) hS, hend]
      _ ≤ (G.toWalkSetup.law (ν.map (fun z => SL2.aSL (-(N : ℝ)) • z))).real
            {p | ε / 2 * N < |G.c (SL2.aSL N * SL2.uSL (shearSum N (fun i => clamp2 (p.1 i))))
              p.2 - N * Λ|} := by
          refine measureReal_mono (fun p hp => ?_) (measure_ne_top _ _)
          have hp' : ε * N < |G.c (SL2.aSL (-(N : ℝ)))
              (stepProd N (fun i => clamp2 (p.1 i)) • p.2) + N * Λ| := hp
          rw [stepProd_eq] at hp'
          have hcoc := G.c_mul (SL2.aSL (-(N : ℝ)))
            (SL2.aSL N * SL2.uSL (shearSum N (fun i => clamp2 (p.1 i)))) p.2
          rw [← mul_assoc, SL2.aSL_neg_mul_aSL, one_mul] at hcoc
          have hu := G.abs_c_uSL_le (abs_shearSum_clamp_le N p.1) p.2
          have key : |G.c (SL2.aSL (-(N : ℝ)))
              ((SL2.aSL N * SL2.uSL (shearSum N (fun i => clamp2 (p.1 i)))) • p.2) + N * Λ| ≤
              |G.c (SL2.uSL (shearSum N (fun i => clamp2 (p.1 i)))) p.2| +
              |G.c (SL2.aSL N * SL2.uSL (shearSum N (fun i => clamp2 (p.1 i)))) p.2
                - N * Λ| := by
            have e : G.c (SL2.aSL (-(N : ℝ)))
                ((SL2.aSL N * SL2.uSL (shearSum N (fun i => clamp2 (p.1 i)))) • p.2) + N * Λ =
                G.c (SL2.uSL (shearSum N (fun i => clamp2 (p.1 i)))) p.2 -
                (G.c (SL2.aSL N * SL2.uSL (shearSum N (fun i => clamp2 (p.1 i)))) p.2
                  - N * Λ) := by
              rw [hcoc]
              ring
            rw [e]
            exact abs_sub _ _
          change ε / 2 * N < |G.c (SL2.aSL N * SL2.uSL (shearSum N (fun i => clamp2 (p.1 i))))
              p.2 - N * Λ|
          linarith
      _ ≤ C₀ * Real.exp (-c₀ * N) := h₁
      _ ≤ (max C₀ 0 + Real.exp (c₀ * (4 * |G.Cc| / ε))) * Real.exp (-c₀ * N) := by
          refine mul_le_mul_of_nonneg_right ?_ hexp.le
          have := le_max_left C₀ 0
          have := Real.exp_pos (c₀ * (4 * |G.Cc| / ε))
          linarith

end GrowthSetup

end RationalBilliards
