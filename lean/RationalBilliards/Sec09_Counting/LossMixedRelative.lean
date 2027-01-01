/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec09_Counting.DiscreteLoss
import RationalBilliards.Sec10_Mixed.Assembly

/-!
# The averaged loss of the mixed and relative experiments (Sections 10–11)

In Sections 10 and 11 the partner kernel depends on the labels only: "Resample from the unweighted
outer labels in these cells. The kernel depends on the labels only, so it preserves their outer
distribution, without any depth selection by `x`". `eventually_meanLossN_lt_of_sum`: the mean loss
is below the budget for all large `N` once the sum of the losses of the visits is.
-/

open MeasureTheory Set Filter ProbabilityTheory
open scoped ENNReal Topology

namespace RationalBilliards

namespace MixedRelLoss

open DiscreteLoss

/-! ### The hit experiment and the flat cube coordinate -/

section Visit

variable {X 𝓛 Pt : Type*} [MeasurableSpace X] [MeasurableSpace 𝓛] [MeasurableSpace Pt]

/-- the retained experiment is dominated by the unrestricted hit experiment ("`u(ω)` the density
of the retained source within the hit event `H_j`") -/
theorem experiment_le_hit (ρ : Measure X) [IsFiniteMeasure ρ] {H : Set X} (hH : MeasurableSet H)
    {u : X → ℝ} (hu : Measurable u) (hu01 : ∀ ω, u ω ∈ Icc (0 : ℝ) 1)
    (huH : ∀ ω, u ω ≤ H.indicator 1 ω) (v : X → 𝓛) (hv : Measurable v) (κ : Kernel 𝓛 Pt)
    [IsMarkovKernel κ] {F : Set (X × Pt)} (hF : MeasurableSet F) :
    experiment ρ u v hv κ F ≤ ((ρ.restrict H) ⊗ₘ κ.comap v hv) F := by
  rw [experiment_apply ρ hu v hv κ hF, Measure.compProd_apply hF, ← lintegral_indicator hH]
  refine lintegral_mono fun ω => ?_
  by_cases hω : ω ∈ H
  · rw [indicator_of_mem hω]
    have : ENNReal.ofReal (u ω) ≤ 1 := ENNReal.ofReal_le_one.2 (hu01 ω).2
    calc ENNReal.ofReal (u ω) * κ (v ω) (Prod.mk ω ⁻¹' F) ≤ 1 * κ (v ω) (Prod.mk ω ⁻¹' F) := by
          gcongr
      _ = _ := one_mul _
  · have h0 : u ω = 0 := le_antisymm (by simpa [indicator_of_notMem hω] using huH ω) (hu01 ω).1
    rw [h0, ENNReal.ofReal_zero, zero_mul]
    exact zero_le

end Visit

/-! ### The mean loss from the summed loss -/

/-- **the mean loss is below the budget for all large `N`** once, for all large `N`, the summed
loss is at most `j₀ + N · share` with `share < bud` (Convention 8.1: "make the upper limit as
`N → ∞` of the mean discarded mass at most that budget") -/
theorem eventually_meanLossN_lt_of_sum {X : Type*} [MeasurableSpace X] (ρ : Measure X)
    [IsFiniteMeasure ρ] {E : Set X} (s : ℕ → ℕ → X → ℝ) (hs : ∀ N j, Measurable (s N j))
    (hs01 : ∀ N j ω, s N j ω ∈ Icc (0 : ℝ) 1) {bud : ℝ} {share : ℝ≥0∞}
    (hA : share < ENNReal.ofReal bud) (j₀ : ℕ)
    (hsum : ∀ᶠ N : ℕ in atTop, ∑ j ∈ Finset.Icc 1 N, ∫⁻ ω in E, ENNReal.ofReal (1 - s N j ω) ∂ρ ≤
      j₀ + N * share) :
    ∀ᶠ N : ℕ in atTop, DiscreteAssembly.meanLossN ρ E s N < bud := by
  have hAtop : share ≠ ∞ := ne_top_of_lt hA
  have hlt : share.toReal < bud := ENNReal.toReal_lt_of_lt_ofReal hA
  set g : ℝ := bud - share.toReal with hgdef
  have hg : 0 < g := by rw [hgdef]; linarith
  have ev2 : ∀ᶠ N : ℕ in atTop, (j₀ : ℝ) ≤ g / 2 * N := by
    obtain ⟨n, hn⟩ := exists_nat_ge (2 * j₀ / g)
    refine eventually_atTop.2 ⟨n, fun N hN => ?_⟩
    have : 2 * (j₀ : ℝ) / g ≤ N := hn.trans (by exact_mod_cast hN)
    rw [div_le_iff₀ hg] at this
    linarith
  filter_upwards [hsum, ev2, eventually_ge_atTop 1] with N h1 h2 hN1
  have hN : (0 : ℝ) < N := by exact_mod_cast hN1
  have hint : ∀ j, ∫ ω in E, (1 - s N j ω) ∂ρ =
      (∫⁻ ω in E, ENNReal.ofReal (1 - s N j ω) ∂ρ).toReal := fun j =>
    integral_eq_lintegral_of_nonneg_ae
      (Filter.Eventually.of_forall fun ω => by
        simp only [Pi.zero_apply]; linarith [(hs01 N j ω).2])
      (measurable_const.sub (hs N j)).aestronglyMeasurable
  have hfin : ∀ j, ∫⁻ ω in E, ENNReal.ofReal (1 - s N j ω) ∂ρ ≠ ∞ := by
    intro j
    refine ne_top_of_le_ne_top (b := ∫⁻ _ω in E, 1 ∂ρ) ?_ (lintegral_mono fun ω => ?_)
    · rw [setLIntegral_const, one_mul]; exact measure_ne_top ρ E
    · rw [ENNReal.ofReal_le_one]; linarith [(hs01 N j ω).1]
  unfold DiscreteAssembly.meanLossN
  rw [div_lt_iff₀ hN, Finset.sum_congr rfl fun j _ => hint j,
    ← ENNReal.toReal_sum fun j _ => hfin j]
  have hR : (j₀ : ℝ≥0∞) + N * share = ENNReal.ofReal (j₀ + N * share.toReal) := by
    have h3 : ENNReal.ofReal (N * share.toReal) = N * share := by
      rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast,
        ENNReal.ofReal_toReal hAtop]
    rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_natCast, h3]
  calc (∑ j ∈ Finset.Icc 1 N, ∫⁻ ω in E, ENNReal.ofReal (1 - s N j ω) ∂ρ).toReal
      ≤ ((j₀ : ℝ≥0∞) + N * share).toReal :=
        ENNReal.toReal_mono (by rw [hR]; exact ENNReal.ofReal_ne_top) h1
    _ = j₀ + N * share.toReal := by rw [hR, ENNReal.toReal_ofReal (by positivity)]
    _ < bud * N := by
        have key : bud * N = N * share.toReal + g * N := by rw [hgdef]; ring
        nlinarith [mul_pos hg hN]

end MixedRelLoss

end RationalBilliards
