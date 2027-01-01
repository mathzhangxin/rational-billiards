/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Strata.AbelianStratum
import Mathlib.MeasureTheory.Measure.Portmanteau

/-!
# Boxes inside the fundamental domain of a regular section

For a regular section (`Sat9Sec.SecReg`) the plaque boxes of the paper can be taken inside the
fundamental domain:

* `exists_thickening_avg_le`: laws `ρ_j` whose averages tend weakly to `μ` charge a small closed
  neighbourhood of the complement of the regular set only little, on average.  This is what "Cover
  almost all mass by countably many inner patches" (tex 2937–2955), in the averaged form of
  Convention 8.1 (tex 2926–2933), needs for patches inside the regular set.
-/

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal MatrixGroups BoundedContinuousFunction

namespace RationalBilliards
namespace Sat9Sec

/-- **Little averaged mass near a closed null set.** -/
theorem exists_thickening_avg_le {Z : Type*} [PseudoMetricSpace Z] [MeasurableSpace Z]
    [BorelSpace Z] (μ : ProbabilityMeasure Z) (ρ : ℕ → ProbabilityMeasure Z)
    (havg : ∀ f : Z →ᵇ ℝ, Tendsto (fun N : ℕ => (N : ℝ)⁻¹ * ∑ j ∈ Finset.Icc 1 N, ∫ z, f z ∂(ρ j))
      atTop (𝓝 (∫ z, f z ∂μ))) {U : Set Z} (hU : IsOpen U) (hμ : (μ : Measure Z) Uᶜ = 0)
    {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ δ > 0, ∀ᶠ N : ℕ in atTop,
      ∑ j ∈ Finset.Icc 1 N, (ρ j : Measure Z) (cthickening δ Uᶜ) ≤ N * ε := by
  -- a closed neighbourhood of small `μ`-mass
  have h1 : Tendsto (fun δ => (μ : Measure Z) (cthickening δ Uᶜ)) (𝓝[>] 0) (𝓝 0) := by
    have := tendsto_measure_cthickening_of_isClosed (μ := (μ : Measure Z))
      ⟨1, one_pos, measure_ne_top _ _⟩ hU.isClosed_compl
    rw [hμ] at this
    exact this.mono_left nhdsWithin_le_nhds
  obtain ⟨δ, hδε, hδ⟩ := ((h1.eventually_lt_const hε).and self_mem_nhdsWithin).exists
  refine ⟨δ, hδ, ?_⟩
  set F := cthickening δ (Uᶜ : Set Z) with hF
  have hFc : IsClosed F := isClosed_cthickening
  -- the averages as probability measures
  let av : ℕ → Measure Z := fun N => ((N + 1 : ℕ) : ℝ≥0∞)⁻¹ • ∑ j ∈ Finset.Icc 1 (N + 1),
    (ρ j : Measure Z)
  have hav1 : ∀ N, IsProbabilityMeasure (av N) := fun N => ⟨by
    simp only [av, _root_.smul_apply, _root_.sum_apply, measure_univ, Finset.sum_const,
      Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, mul_one, smul_eq_mul]
    exact ENNReal.inv_mul_cancel (by simp) (ENNReal.natCast_ne_top _)⟩
  let avP : ℕ → ProbabilityMeasure Z := fun N => ⟨av N, hav1 N⟩
  have hlim : Tendsto avP atTop (𝓝 μ) := by
    rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
    intro f
    refine ((tendsto_add_atTop_iff_nat 1).2 (havg f)).congr fun N => ?_
    show _ = ∫ z, f z ∂(av N)
    simp only [av]
    rw [integral_smul_measure, integral_finsetSum_measure fun j _ => f.integrable _,
      ENNReal.toReal_inv, ENNReal.toReal_natCast, smul_eq_mul]
  have h2 := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hlim hFc
  have h3 : ∀ᶠ N in atTop, (avP N : Measure Z) F < ε :=
    eventually_lt_of_limsup_lt (h2.trans_lt hδε)
  have h4 : ∀ᶠ N in atTop, ∑ j ∈ Finset.Icc 1 (N + 1), (ρ j : Measure Z) F ≤
      ((N + 1 : ℕ) : ℝ≥0∞) * ε := by
    filter_upwards [h3] with N hN
    have h5 : (avP N : Measure Z) F =
        ((N + 1 : ℕ) : ℝ≥0∞)⁻¹ * ∑ j ∈ Finset.Icc 1 (N + 1), (ρ j : Measure Z) F := by
      show av N F = _
      simp only [av, _root_.smul_apply, _root_.sum_apply, smul_eq_mul]
    rw [h5, ← ENNReal.div_eq_inv_mul] at hN
    rw [mul_comm]
    exact (ENNReal.div_le_iff (by simp) (ENNReal.natCast_ne_top _)).1 hN.le
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 h4
  refine eventually_atTop.2 ⟨N₀ + 1, fun N hN => ?_⟩
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  exact hN₀ n (by omega)

end Sat9Sec
end RationalBilliards
