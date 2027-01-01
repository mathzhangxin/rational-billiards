/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Basic.OccupiedCells

/-!
# Displacement and row forecasts (Lemma 8.8 of the paper): the non-geometric steps

Abstract forms of two steps of the proof of Lemma 8.8 (`lem:forecast`).  The linear strip
estimate of the same proof is `strip_measure_le` in `Sec08_Matching/LinearStrips.lean`.

* `exists_dist_lt_mem_of_continuous`: for a continuous map `L` from a compact metric space to a
  topological group and a neighbourhood `𝒩` of the identity, parameters at distance `< δ` have
  `L x' (L x)⁻¹ ∈ 𝒩` ("Subdivide the compact parameter range of `(ξ, γ₁, γ₂)` into finitely many
  sets of sufficiently small diameter ...  For two limits in the same closed piece ...
  `𝖫'𝖫⁻¹` is in that neighborhood").
* `failure_mass_le` (**step "Returning to the experiment"**, counting part): if on every data
  fiber the failing cells are charged to at most `M₀ + 1` alternatives, each occupying a
  proportion at most `s` of the cells, then by Lemma 8.7 (`measure_le_lintegral_card_fiber`)
  the failure mass is at most `(M₀ + 1) s + e`, `e` the total variation error of the cell
  distribution ("Lemma 8.7 bounds the averaged failure mass by `C_τ(1+M₀)e^{-c'u}+e_N+o_N(1)`").

Not covered (flat geometry, Hodge norms and exterior-power estimates, see the notes): the
retained set, the scales (`eq:scales`, line 3385), the identification of the limiting pair,
the lower bound for the second-row functional, and the transported length estimates for the
graph increments.
-/

open Filter Topology Set MeasureTheory
open scoped ENNReal

namespace RationalBilliards

section DisplacementList

variable {X Ξ Θ 𝒢 : Type*} [PseudoMetricSpace X] [CompactSpace X] [PseudoMetricSpace Ξ]
  [TopologicalSpace Θ] [FirstCountableTopology Θ]
  [Group 𝒢] [TopologicalSpace 𝒢] [IsTopologicalGroup 𝒢] [MulAction 𝒢 Θ] [MulAction 𝒢 Ξ]

/-- **Uniform smallness of `𝖫' 𝖫⁻¹` on small pieces.**  For a continuous map `L` from a compact
pseudo-metric space to a topological group and a neighbourhood `𝒩` of the identity there is
`δ > 0` with `L x' (L x)⁻¹ ∈ 𝒩` whenever `dist x x' < δ`. -/
theorem exists_dist_lt_mem_of_continuous {L : X → 𝒢} (hL : Continuous L) {𝒩 : Set 𝒢}
    (h𝒩 : 𝒩 ∈ 𝓝 (1 : 𝒢)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x x' : X, dist x x' < δ → L x' * (L x)⁻¹ ∈ 𝒩 := by
  by_contra hcon
  have hex : ∀ n : ℕ, ∃ x x' : X, dist x x' < 1 / ((n : ℝ) + 1) ∧ L x' * (L x)⁻¹ ∉ 𝒩 := by
    intro n
    by_contra h
    refine hcon ⟨1 / ((n : ℝ) + 1), by positivity, fun x x' hxx' => ?_⟩
    by_contra hn
    exact h ⟨x, x', hxx', hn⟩
  choose x x' hd hn using hex
  obtain ⟨x₀, -, φ, hφ, hlim⟩ := isCompact_univ.tendsto_subseq (x := x) (fun n => mem_univ _)
  have hlim' : Tendsto (x' ∘ φ) atTop (𝓝 x₀) := by
    have h0 := (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop).add
      (tendsto_iff_dist_tendsto_zero.1 hlim)
    rw [add_zero] at h0
    refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) h0)
    have h1 := dist_triangle_left (x' (φ n)) x₀ (x (φ n))
    simp only [Function.comp_apply]
    linarith [hd (φ n)]
  have hF : Tendsto (fun n => L (x' (φ n)) * (L (x (φ n)))⁻¹) atTop (𝓝 (L x₀ * (L x₀)⁻¹)) :=
    ((hL.tendsto x₀).comp hlim').mul ((hL.tendsto x₀).comp hlim).inv
  rw [mul_inv_cancel] at hF
  obtain ⟨n, hn'⟩ := (hF.eventually h𝒩).exists
  exact hn (φ n) hn'

end DisplacementList

section Assembly

/-- **Lemma 8.8, step "Returning to the experiment", counting part.**  `ν` is the joint law of
the cell `C_j` and the data `V_j`, within `e` of `Unif ⊗ lam` in total variation (Lemma 8.2,
`first_row_estimate`), `lam` of mass at most one ("subprobability measures"), and `R` the
relation of occupied failing cells.

Hypotheses:
* `hcover` (D): "at each exact data value assign one retained failing witness per occupied cell to
  one ball"; the alternatives are the `M₀` balls of the list of displacements and the second-row
  test.
* `hstrip`: on each fiber the cells charged to one alternative form a proportion at most
  `s = C_τ e^{-c'u}` (plus cell-diameter errors) — the strip estimate (`strip_measure_le`) and the
  transported length estimates of the steps "Testing the second row" and "Testing the graph
  increments". Conclusion: the failure mass is at most `(M₀ + 1) s + e` (Lemma 8.7). -/
theorem failure_mass_le {𝒞 𝒱 : Type*} [Fintype 𝒞] [Nonempty 𝒞] [DecidableEq 𝒞]
    [MeasurableSpace 𝒞] [MeasurableSingletonClass 𝒞] [MeasurableSpace 𝒱]
    (ν : Measure (𝒞 × 𝒱)) (lam : Measure 𝒱) [SFinite lam] (hlam : lam univ ≤ 1)
    {e : ℝ≥0∞} (h : TVLe ν ((unifFin 𝒞).prod lam) e) {R : Set (𝒞 × 𝒱)} (hR : MeasurableSet R)
    [∀ v, DecidablePred fun c : 𝒞 => (c, v) ∈ R]
    (M₀ : ℕ) (A : Fin (M₀ + 1) → 𝒱 → Finset 𝒞)
    (hcover : ∀ v c, (c, v) ∈ R → ∃ i, c ∈ A i v) {s : ℝ≥0∞}
    (hstrip : ∀ i v, ((A i v).card : ℝ≥0∞) / (Fintype.card 𝒞 : ℝ≥0∞) ≤ s) :
    ν R ≤ (M₀ + 1) * s + e := by
  refine (measure_le_lintegral_card_fiber ν lam h hR).trans (add_le_add_left ?_ e)
  have hpt : ∀ v, ((Finset.univ.filter fun c : 𝒞 => (c, v) ∈ R).card : ℝ≥0∞) /
      (Fintype.card 𝒞 : ℝ≥0∞) ≤ (M₀ + 1) * s := by
    intro v
    have hsub : (Finset.univ.filter fun c : 𝒞 => (c, v) ∈ R) ⊆
        Finset.univ.biUnion fun i => A i v := by
      intro c hc
      obtain ⟨i, hi⟩ := hcover v c (Finset.mem_filter.1 hc).2
      exact Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, hi⟩
    have hcard : ((Finset.univ.filter fun c : 𝒞 => (c, v) ∈ R).card : ℝ≥0∞) ≤
        ∑ i, ((A i v).card : ℝ≥0∞) := by
      calc ((Finset.univ.filter fun c : 𝒞 => (c, v) ∈ R).card : ℝ≥0∞)
          ≤ ((Finset.univ.biUnion fun i => A i v).card : ℝ≥0∞) := by
            exact_mod_cast Finset.card_le_card hsub
        _ ≤ ((∑ i, (A i v).card : ℕ) : ℝ≥0∞) := by
            exact_mod_cast Finset.card_biUnion_le
        _ = ∑ i, ((A i v).card : ℝ≥0∞) := by push_cast; rfl
    calc ((Finset.univ.filter fun c : 𝒞 => (c, v) ∈ R).card : ℝ≥0∞) /
          (Fintype.card 𝒞 : ℝ≥0∞)
        ≤ (∑ i, ((A i v).card : ℝ≥0∞)) / (Fintype.card 𝒞 : ℝ≥0∞) := by gcongr
      _ = ∑ i, ((A i v).card : ℝ≥0∞) / (Fintype.card 𝒞 : ℝ≥0∞) := by
          rw [ENNReal.div_eq_inv_mul, Finset.mul_sum]
          simp only [ENNReal.div_eq_inv_mul]
      _ ≤ ∑ _i : Fin (M₀ + 1), s := Finset.sum_le_sum fun i _ => hstrip i v
      _ = (M₀ + 1) * s := by simp
  calc ∫⁻ v, ((Finset.univ.filter fun c : 𝒞 => (c, v) ∈ R).card : ℝ≥0∞) /
        (Fintype.card 𝒞 : ℝ≥0∞) ∂lam
      ≤ ∫⁻ _v, (M₀ + 1) * s ∂lam := lintegral_mono hpt
    _ = (M₀ + 1) * s * lam univ := lintegral_const _
    _ ≤ (M₀ + 1) * s * 1 := by gcongr
    _ = (M₀ + 1) * s := mul_one _

end Assembly

end RationalBilliards
