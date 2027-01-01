/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec07_Leaves.GenericSets

/-!
# The violation series and measurable fields of Lemma 7.17

A countable determining family of test functions (`exists_determining_seq`) makes the invariance of
a ray measurable (tex 2736–2745); a field over a given projected vector can be chosen measurably
(`exists_measurable_field`), so "no field at almost every centre" follows from "no measurable
field" (`ae_forall_not_mem_of_measurable_field`).
-/

open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal CompactlySupported MatrixGroups

namespace RationalBilliards
namespace StratumExp

section Determining

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- the bounded open pieces: finite intersections of basic open sets, cut by a ball -/
def piece (s : Finset (TopologicalSpace.countableBasis E)) (n : ℕ) : Set E :=
  (⋂ U ∈ s, (U : Set E)) ∩ ball 0 n

lemma isOpen_piece (s : Finset (TopologicalSpace.countableBasis E)) (n : ℕ) :
    IsOpen (piece s n) :=
  (isOpen_biInter_finset fun U _ =>
    TopologicalSpace.isOpen_of_mem_countableBasis U.2).inter isOpen_ball

lemma piece_subset (s : Finset (TopologicalSpace.countableBasis E)) (n : ℕ) :
    piece s n ⊆ closedBall 0 n := fun _ hx => ball_subset_closedBall hx.2

variable [Nontrivial E]

lemma compl_piece_nonempty (s : Finset (TopologicalSpace.countableBasis E)) (n : ℕ) :
    (piece s n)ᶜ.Nonempty := by
  obtain ⟨x, hx⟩ := exists_norm_eq E (show (0 : ℝ) ≤ n + 1 by positivity)
  refine ⟨x, fun h => ?_⟩
  have := (piece_subset s n h)
  rw [mem_closedBall, dist_zero_right, hx] at this
  linarith

/-- the increasing approximations of the indicator of a piece -/
noncomputable def approxFn (W : Set E) (k : ℕ) (x : E) : ℝ := min 1 (k * infDist x Wᶜ)

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E] in
lemma continuous_approxFn (W : Set E) (k : ℕ) : Continuous (approxFn W k) :=
  continuous_const.min (continuous_const.mul (continuous_infDist_pt _))

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E] in
lemma approxFn_nonneg (W : Set E) (k : ℕ) (x : E) : 0 ≤ approxFn W k x :=
  le_min zero_le_one (mul_nonneg (Nat.cast_nonneg k) infDist_nonneg)

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E] in
lemma approxFn_le_one (W : Set E) (k : ℕ) (x : E) : approxFn W k x ≤ 1 := min_le_left _ _

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E] in
lemma approxFn_of_notMem {W : Set E} {x : E} (hx : x ∉ W) (k : ℕ) : approxFn W k x = 0 := by
  simp [approxFn, infDist_zero_of_mem (show x ∈ Wᶜ from hx)]

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E] in
lemma tendsto_approxFn {W : Set E} (hW : IsOpen W) (hW' : Wᶜ.Nonempty) (x : E) :
    Tendsto (fun k => approxFn W k x) atTop (𝓝 (W.indicator 1 x)) := by
  by_cases hx : x ∈ W
  · rw [indicator_of_mem hx]
    have hpos : 0 < infDist x Wᶜ :=
      (hW.isClosed_compl.notMem_iff_infDist_pos hW').1 (by simpa using hx)
    refine tendsto_const_nhds.congr' ?_
    obtain ⟨k₀, hk₀⟩ := exists_nat_gt (1 / infDist x Wᶜ)
    filter_upwards [eventually_ge_atTop k₀] with k hk
    have : 1 ≤ (k : ℝ) * infDist x Wᶜ := by
      have h1 : (k₀ : ℝ) ≤ k := Nat.cast_le.2 hk
      rw [div_lt_iff₀ hpos] at hk₀
      nlinarith
    simp [approxFn, min_eq_left this]
  · rw [indicator_of_notMem hx]
    exact tendsto_const_nhds.congr fun k => (approxFn_of_notMem hx k).symm

variable [MeasurableSpace E] [BorelSpace E]

/-- the approximation of a piece as a compactly supported continuous function -/
noncomputable def approxCc (s : Finset (TopologicalSpace.countableBasis E)) (n k : ℕ) :
    C_c(E, ℝ) :=
  ⟨⟨approxFn (piece s n) k, continuous_approxFn _ _⟩,
    HasCompactSupport.intro (isCompact_closedBall (0 : E) n) fun _ hx =>
      approxFn_of_notMem (fun h => hx (piece_subset s n h)) k⟩

/-- the integrals of the approximations converge to the measure of the piece -/
lemma tendsto_integral_approxCc (μ : Measure E) [IsFiniteMeasureOnCompacts μ]
    (s : Finset (TopologicalSpace.countableBasis E)) (n : ℕ) :
    Tendsto (fun k => ∫ x, approxCc s n k x ∂μ) atTop (𝓝 (μ.real (piece s n))) := by
  have hK : μ (closedBall (0 : E) n) < ∞ := (isCompact_closedBall _ _).measure_lt_top
  have hint : Integrable ((closedBall (0 : E) n).indicator (1 : E → ℝ)) μ :=
    (integrableOn_const (C := (1 : ℝ)) hK.ne).integrable_indicator measurableSet_closedBall
  have hlim := tendsto_integral_of_dominated_convergence ((closedBall (0 : E) n).indicator 1)
    (fun k => (approxCc s n k).continuous.aestronglyMeasurable) hint
    (fun k => ae_of_all _ fun x => by
      change ‖approxFn (piece s n) k x‖ ≤ _
      rw [Real.norm_eq_abs, abs_of_nonneg (approxFn_nonneg _ _ _)]
      by_cases hx : x ∈ closedBall (0 : E) n
      · rw [indicator_of_mem hx]; exact approxFn_le_one _ _ _
      · rw [indicator_of_notMem hx,
          approxFn_of_notMem (fun h => hx (piece_subset s n h))])
    (ae_of_all _ fun x => tendsto_approxFn (isOpen_piece s n) (compl_piece_nonempty s n) x)
  rwa [integral_indicator_one (isOpen_piece s n).measurableSet] at hlim

/-- **A countable determining family of nonnegative compactly supported test functions**
("a countable determining family of compactly supported test functions", tex 2735–2736): two
measures finite on compact sets with the same integrals against every member are equal.  The
family consists of the approximations `min 1 (k d(x, Wᶜ))` of the indicators of the bounded
pieces `W = U_1 ∩ ... ∩ U_m ∩ B(0, n)`, `U_i` in a countable basis; these pieces form a
π-system generating the Borel sets, with a cover by balls of finite measure. -/
theorem exists_determining_seq :
    ∃ φ : ℕ → C_c(E, ℝ), (∀ n x, 0 ≤ φ n x) ∧
      ∀ (μ ν : Measure E) [IsFiniteMeasureOnCompacts μ] [IsFiniteMeasureOnCompacts ν],
        (∀ n, ∫ x, φ n x ∂μ = ∫ x, φ n x ∂ν) → μ = ν := by
  classical
  have hc : Countable (TopologicalSpace.countableBasis E) :=
    (TopologicalSpace.countable_countableBasis E).to_subtype
  obtain ⟨e, he⟩ := exists_surjective_nat
    (Finset (TopologicalSpace.countableBasis E) × ℕ × ℕ)
  refine ⟨fun i => approxCc (e i).1 (e i).2.1 (e i).2.2, fun i x => approxFn_nonneg _ _ _,
    fun μ ν _ _ h => ?_⟩
  -- the measures agree on pieces
  have hW : ∀ s n, μ (piece s n) = ν (piece s n) := by
    intro s n
    have h1 : ∀ k, ∫ x, approxCc s n k x ∂μ = ∫ x, approxCc s n k x ∂ν := by
      intro k
      obtain ⟨i, hi⟩ := he (s, n, k)
      have := h i
      simp only [hi] at this
      exact this
    have t1 := tendsto_integral_approxCc μ s n
    simp_rw [h1] at t1
    have hr := tendsto_nhds_unique t1 (tendsto_integral_approxCc ν s n)
    have hμ : μ (piece s n) ≠ ∞ :=
      (measure_mono (piece_subset s n)).trans_lt (isCompact_closedBall _ _).measure_lt_top |>.ne
    have hν : ν (piece s n) ≠ ∞ :=
      (measure_mono (piece_subset s n)).trans_lt (isCompact_closedBall _ _).measure_lt_top |>.ne
    exact (ENNReal.toReal_eq_toReal_iff' hμ hν).1 hr
  set C : Set (Set E) := range fun q : Finset (TopologicalSpace.countableBasis E) × ℕ =>
    piece q.1 q.2 with hC
  have hpi : IsPiSystem C := by
    rintro _ ⟨⟨s, n⟩, rfl⟩ _ ⟨⟨s', n'⟩, rfl⟩ -
    refine ⟨⟨s ∪ s', min n n'⟩, ?_⟩
    ext x
    simp only [piece, mem_inter_iff, mem_iInter, Finset.mem_union, mem_ball, dist_zero_right,
      Nat.cast_min, lt_min_iff]
    constructor
    · rintro ⟨h1, h2, h4⟩
      exact ⟨⟨fun U hU => h1 U (Or.inl hU), h2⟩, fun U hU => h1 U (Or.inr hU), h4⟩
    · rintro ⟨⟨h1, h2⟩, h3, h4⟩
      exact ⟨fun U hU => hU.elim (h1 U) (h3 U), h2, h4⟩
  have hgen : (‹MeasurableSpace E›) = MeasurableSpace.generateFrom C := by
    rw [BorelSpace.measurable_eq (α := E)]
    refine le_antisymm ?_ ?_
    · rw [(TopologicalSpace.isBasis_countableBasis E).borel_eq_generateFrom]
      refine MeasurableSpace.generateFrom_le fun U hU => ?_
      have e1 : U = ⋃ n : ℕ, piece {⟨U, hU⟩} n := by
        ext x
        simp only [piece, Finset.mem_singleton, iInter_iInter_eq_left, mem_iUnion, mem_inter_iff,
          mem_ball, dist_zero_right]
        constructor
        · intro hx
          obtain ⟨n, hn⟩ := exists_nat_gt ‖x‖
          exact ⟨n, hx, hn⟩
        · rintro ⟨n, hx, -⟩; exact hx
      rw [e1]
      exact MeasurableSet.iUnion fun n =>
        MeasurableSpace.measurableSet_generateFrom ⟨({⟨U, hU⟩}, n), rfl⟩
    · refine MeasurableSpace.generateFrom_le ?_
      rintro _ ⟨⟨s, n⟩, rfl⟩
      exact MeasurableSpace.measurableSet_generateFrom (isOpen_piece s n)
  refine Measure.ext_of_generateFrom_of_iUnion C (fun n => piece ∅ n) hgen hpi ?_
    (fun n => ⟨(∅, n), rfl⟩)
    (fun n => ((measure_mono (piece_subset ∅ n)).trans_lt
      (isCompact_closedBall _ _).measure_lt_top).ne) ?_
  · ext x
    simp only [piece, Finset.notMem_empty, iInter_of_empty, iInter_univ, univ_inter, mem_iUnion,
      mem_ball, dist_zero_right, mem_univ, iff_true]
    exact exists_nat_gt ‖x‖
  · rintro _ ⟨⟨s, n⟩, rfl⟩
    exact hW s n

end Determining

section Violation

variable {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]
  [MeasurableSpace Q] [BorelSpace Q]

/-- `f ∘ g` for an element `g = gAct p` of `𝒢` (`a ≠ 0`), compactly supported. -/
noncomputable def compG (f : C_c(ℝ × ℝ × Q, ℝ)) (p : ℝ × ℝ × ℝ × Q) (ha : p.2.1 ≠ 0) :
    C_c(ℝ × ℝ × Q, ℝ) :=
  ⟨⟨fun x => f (gAct p x), f.continuous.comp (continuous_gAct p)⟩,
    f.hasCompactSupport.comp_homeomorph (gHomeo p ha)⟩

/-- the test integral `∫ f ∘ g_p dΘ` -/
noncomputable def tInt (Θ : Measure (ℝ × ℝ × Q)) (f : C_c(ℝ × ℝ × Q, ℝ))
    (p : ℝ × ℝ × ℝ × Q) : ℝ :=
  ∫ x, f (gAct p x) ∂Θ

/-- **Continuity of push-forward on `a ≠ 0`** ("each such test is closed on nonzero rays, by
compactness and continuity of push-forward", tex 3357–3358): the test integral is continuous in
the element of `𝒢`, on the open set `a ≠ 0` (dominated convergence, the supports of `f ∘ g_p`
staying in a fixed compact set for `p` near `p₀`). -/
theorem continuousOn_tInt (Θ : Measure (ℝ × ℝ × Q)) [IsFiniteMeasureOnCompacts Θ]
    (f : C_c(ℝ × ℝ × Q, ℝ)) : ContinuousOn (tInt Θ f) {p | p.2.1 ≠ 0} := by
  intro p₀ hp₀
  have hopen : IsOpen {p : ℝ × ℝ × ℝ × Q | p.2.1 ≠ 0} :=
    isOpen_ne_fun (continuous_fst.comp continuous_snd) continuous_const
  refine ContinuousAt.continuousWithinAt ?_
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hopen p₀ hp₀
  have hNsub : closedBall p₀ (δ / 2) ⊆ {p : ℝ × ℝ × ℝ × Q | p.2.1 ≠ 0} :=
    (closedBall_subset_ball (half_lt_self hδ)).trans hball
  have hNc : IsCompact (gInv '' closedBall p₀ (δ / 2)) :=
    (isCompact_closedBall _ _).image_of_continuousOn
      (fun p hp => (continuousAt_gInv (hNsub hp)).continuousWithinAt)
  obtain ⟨K, hK⟩ : ∃ K : Set (ℝ × ℝ × Q),
      K = (fun y : (ℝ × ℝ × ℝ × Q) × (ℝ × ℝ × Q) => gAct y.1 y.2) ''
        ((gInv '' closedBall p₀ (δ / 2)) ×ˢ tsupport f) := ⟨_, rfl⟩
  have hKc : IsCompact K := by
    rw [hK]; exact (hNc.prod f.hasCompactSupport).image continuous_gAct_uncurry
  obtain ⟨C, hC⟩ := f.continuous.bounded_above_of_compact_support f.hasCompactSupport
  refine continuousAt_of_dominated (bound := K.indicator fun _ => C) ?_ ?_ ?_ ?_
  · exact Eventually.of_forall fun p =>
      (f.continuous.comp (continuous_gAct p)).aestronglyMeasurable
  · filter_upwards [closedBall_mem_nhds p₀ (half_pos hδ)] with p hp
    refine ae_of_all _ fun x => ?_
    by_cases hx : x ∈ K
    · rw [indicator_of_mem hx]; exact hC _
    · rw [indicator_of_notMem hx]
      have h0 : f (gAct p x) = 0 := by
        by_contra hne
        apply hx
        rw [hK]
        exact ⟨(gInv p, gAct p x), ⟨⟨p, hp, rfl⟩, subset_tsupport _ hne⟩,
          gAct_gInv (hNsub hp) x⟩
      simp [h0]
  · exact (integrableOn_const hKc.measure_lt_top.ne).integrable_indicator hKc.measurableSet
  · exact ae_of_all _ fun x => (f.continuous.comp
      (continuous_gAct_uncurry.comp (continuous_id.prodMk continuous_const))).continuousAt

/-- one cross-multiplication test, truncated at `1` -/
noncomputable def crossV (Θ : Measure (ℝ × ℝ × Q)) (φ : ℕ → C_c(ℝ × ℝ × Q, ℝ))
    (p : ℝ × ℝ × ℝ × Q) (i j : ℕ) : ℝ :=
  min 1 |tInt Θ (φ i) p * ∫ x, φ j x ∂Θ - tInt Θ (φ j) p * ∫ x, φ i x ∂Θ|

/-- **The violation series of an element `g_p` of `𝒢`** for the ray of `Θ` (tex 2735–2738: "Test
invariance ... by cross multiplication on a countable determining family of compactly supported
test functions"): `∑_k 2^{-k} min(1, |∫φ_i∘g dΘ ∫φ_j dΘ - ∫φ_j∘g dΘ ∫φ_i dΘ|)`, `k ↔ (i, j)`. -/
noncomputable def violation (Θ : Measure (ℝ × ℝ × Q)) (φ : ℕ → C_c(ℝ × ℝ × Q, ℝ))
    (p : ℝ × ℝ × ℝ × Q) : ℝ :=
  ∑' k : ℕ, (1 / 2 : ℝ) ^ k * crossV Θ φ p (Nat.unpair k).1 (Nat.unpair k).2

omit [FiniteDimensional ℝ Q] [BorelSpace Q] in
lemma crossV_nonneg (Θ : Measure (ℝ × ℝ × Q)) (φ : ℕ → C_c(ℝ × ℝ × Q, ℝ))
    (p : ℝ × ℝ × ℝ × Q) (i j : ℕ) : 0 ≤ crossV Θ φ p i j :=
  le_min zero_le_one (abs_nonneg _)

omit [FiniteDimensional ℝ Q] [BorelSpace Q] in
lemma crossV_le_one (Θ : Measure (ℝ × ℝ × Q)) (φ : ℕ → C_c(ℝ × ℝ × Q, ℝ))
    (p : ℝ × ℝ × ℝ × Q) (i j : ℕ) : crossV Θ φ p i j ≤ 1 := min_le_left _ _

lemma min_one_eq_zero_iff {a : ℝ} : min 1 a = 0 ↔ a = 0 := by
  constructor
  · intro h
    rcases le_total 1 a with h1 | h1
    · rw [min_eq_left h1] at h; exact absurd h one_ne_zero
    · rwa [min_eq_right h1] at h
  · intro h; rw [h, min_eq_right zero_le_one]

lemma tsum_geom_eq_zero_iff {f : ℕ → ℝ} (h0 : ∀ k, 0 ≤ f k) (h1 : ∀ k, f k ≤ 1) :
    ∑' k, (1 / 2 : ℝ) ^ k * f k = 0 ↔ ∀ k, f k = 0 := by
  have hs : Summable fun k => (1 / 2 : ℝ) ^ k * f k :=
    Summable.of_nonneg_of_le (fun k => mul_nonneg (by positivity) (h0 k))
      (fun k => mul_le_of_le_one_right (by positivity) (h1 k))
      (summable_geometric_of_lt_one (by norm_num) (by norm_num))
  constructor
  · intro h k
    have hk : (1 / 2 : ℝ) ^ k * f k ≤ 0 := by
      rw [← h]
      exact hs.le_tsum k fun j _ => mul_nonneg (by positivity) (h0 j)
    have hk0 : 0 ≤ (1 / 2 : ℝ) ^ k * f k := mul_nonneg (by positivity) (h0 k)
    have : (1 / 2 : ℝ) ^ k * f k = 0 := le_antisymm hk hk0
    exact (mul_eq_zero.1 this).resolve_left (by positivity)
  · intro h
    simp [h]

omit [FiniteDimensional ℝ Q] [BorelSpace Q] in
lemma violation_nonneg (Θ : Measure (ℝ × ℝ × Q)) (φ : ℕ → C_c(ℝ × ℝ × Q, ℝ))
    (p : ℝ × ℝ × ℝ × Q) : 0 ≤ violation Θ φ p :=
  tsum_nonneg fun k => mul_nonneg (by positivity) (crossV_nonneg _ _ _ _ _)

omit [FiniteDimensional ℝ Q] [BorelSpace Q] in
/-- the violation vanishes exactly when all cross multiplications agree -/
theorem violation_eq_zero_iff (Θ : Measure (ℝ × ℝ × Q)) (φ : ℕ → C_c(ℝ × ℝ × Q, ℝ))
    (p : ℝ × ℝ × ℝ × Q) : violation Θ φ p = 0 ↔
      ∀ i j, tInt Θ (φ i) p * ∫ x, φ j x ∂Θ = tInt Θ (φ j) p * ∫ x, φ i x ∂Θ := by
  rw [violation, tsum_geom_eq_zero_iff (fun k => crossV_nonneg _ _ _ _ _)
    (fun k => crossV_le_one _ _ _ _ _)]
  constructor
  · intro h i j
    have := h (Nat.pair i j)
    rw [crossV, Nat.unpair_pair, min_one_eq_zero_iff, abs_eq_zero,
      sub_eq_zero] at this
    exact this
  · intro h k
    rw [crossV, min_one_eq_zero_iff, abs_eq_zero, sub_eq_zero]
    exact h _ _

/-- the violation series is continuous on `a ≠ 0` -/
theorem continuousOn_violation (Θ : Measure (ℝ × ℝ × Q)) [IsFiniteMeasureOnCompacts Θ]
    (φ : ℕ → C_c(ℝ × ℝ × Q, ℝ)) : ContinuousOn (violation Θ φ) {p | p.2.1 ≠ 0} := by
  refine continuousOn_tsum (u := fun k => (1 / 2 : ℝ) ^ k) (fun k => ?_)
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)) (fun k p _ => ?_)
  · refine continuousOn_const.mul ?_
    exact (continuous_const.min continuous_abs :
      Continuous fun a : ℝ => min 1 |a|).comp_continuousOn
      (((continuousOn_tInt Θ _).mul continuousOn_const).sub
        ((continuousOn_tInt Θ _).mul continuousOn_const))
  · rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by positivity) (crossV_nonneg _ _ _ _ _))]
    exact mul_le_of_le_one_right (by positivity) (crossV_le_one _ _ _ _ _)

/-- **The zero set of the violation series is the ray stabilizer** (on `a ≠ 0`): for a
nonnegative determining family `φ` and `Θ` finite on compact sets, `g_p` preserves the ray of
`Θ` iff all cross multiplications agree. -/
theorem preservesRay_iff_cross (Θ : Measure (ℝ × ℝ × Q)) [IsFiniteMeasureOnCompacts Θ]
    (φ : ℕ → C_c(ℝ × ℝ × Q, ℝ)) (hφ0 : ∀ n x, 0 ≤ φ n x)
    (hdet : ∀ (μ ν : Measure (ℝ × ℝ × Q)) [IsFiniteMeasureOnCompacts μ]
      [IsFiniteMeasureOnCompacts ν], (∀ n, ∫ x, φ n x ∂μ = ∫ x, φ n x ∂ν) → μ = ν)
    {p : ℝ × ℝ × ℝ × Q} (ha : p.2.1 ≠ 0) :
    PreservesRay Θ (gAct p) ↔
      ∀ i j, tInt Θ (φ i) p * ∫ x, φ j x ∂Θ = tInt Θ (φ j) p * ∫ x, φ i x ∂Θ := by
  have hmap : ∀ f : C_c(ℝ × ℝ × Q, ℝ), tInt Θ f p = ∫ x, f x ∂(Θ.map (gAct p)) := fun f =>
    (integral_map (measurable_gAct p).aemeasurable f.continuous.aestronglyMeasurable).symm
  have hfin : IsFiniteMeasureOnCompacts (Θ.map (gAct p)) := by
    refine ⟨fun K hK => ?_⟩
    rw [Measure.map_apply (measurable_gAct p) hK.measurableSet]
    have e : gAct p ⁻¹' K = gAct (gInv p) '' K := by
      ext x
      constructor
      · intro hx; exact ⟨gAct p x, hx, gAct_gInv ha x⟩
      · rintro ⟨y, hy, rfl⟩; simpa [gAct_gAct_gInv ha] using hy
    rw [e]
    exact (hK.image (continuous_gAct _)).measure_lt_top
  constructor
  · rintro ⟨c, -, hct, hc⟩ i j
    rw [hmap, hmap, hc, integral_smul_measure, integral_smul_measure, smul_eq_mul, smul_eq_mul]
    ring
  · intro h
    by_cases hΘ : Θ = 0
    · subst hΘ
      exact ⟨1, one_ne_zero, ENNReal.one_ne_top, by simp⟩
    obtain ⟨j, hj⟩ : ∃ j, ∫ x, φ j x ∂Θ ≠ 0 := by
      by_contra hcon
      push Not at hcon
      exact hΘ (hdet Θ 0 fun n => by simp [hcon n])
    have hj0 : 0 < ∫ x, φ j x ∂Θ :=
      lt_of_le_of_ne (integral_nonneg (hφ0 j)) (Ne.symm hj)
    set c₀ : ℝ := tInt Θ (φ j) p / ∫ x, φ j x ∂Θ with hc₀
    have hc0 : 0 ≤ c₀ :=
      div_nonneg (integral_nonneg fun x => hφ0 j _) hj0.le
    have heq : Θ.map (gAct p) = c₀.toNNReal • Θ := by
      refine hdet _ _ fun i => ?_
      rw [← hmap, integral_smul_nnreal_measure, NNReal.smul_def, Real.coe_toNNReal _ hc0,
        smul_eq_mul, hc₀, div_mul_eq_mul_div, ← h i j, mul_div_assoc, div_self hj, mul_one]
    refine ⟨(c₀.toNNReal : ℝ≥0∞), ?_, ENNReal.coe_ne_top, heq⟩
    intro h0
    have h0' : c₀.toNNReal = 0 := by exact_mod_cast h0
    rw [h0', zero_smul, Measure.map_eq_zero_iff (measurable_gAct _).aemeasurable] at heq
    exact hΘ heq

end Violation

section FieldSeries

variable {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]
  [MeasurableSpace Q] [BorelSpace Q]

lemma summable_geom_mul {f : ℕ → ℝ} (h0 : ∀ k, 0 ≤ f k) (h1 : ∀ k, f k ≤ 1) :
    Summable fun k => (1 / 2 : ℝ) ^ k * f k :=
  Summable.of_nonneg_of_le (fun k => mul_nonneg (by positivity) (h0 k))
    (fun k => mul_le_of_le_one_right (by positivity) (h1 k))
    (summable_geometric_of_lt_one (by norm_num) (by norm_num))

/-- a real series of measurable terms, summable at every point, is measurable -/
theorem measurable_tsum_of_summable {Ω : Type*} [MeasurableSpace Ω] {f : ℕ → Ω → ℝ}
    (hf : ∀ k, Measurable (f k)) (hs : ∀ x, Summable fun k => f k x) :
    Measurable fun x => ∑' k, f k x :=
  measurable_of_tendsto_metrizable (f := fun n x => ∑ k ∈ Finset.range n, f k x)
    (fun _ => Finset.measurable_sum _ fun k _ => hf k)
    (tendsto_pi_nhds.2 fun x => (hs x).hasSum.tendsto_sum_nat)

omit [FiniteDimensional ℝ Q] [BorelSpace Q] in
/-- **The violation series is measurable in the center** (tex 2735–2740), at every element with
`a ≠ 0`, when the centered measures form a measurable family (D: `hΘm`, "The algebra is
measurable in the ray"). -/
theorem measurable_violation {Ω : Type*} [MeasurableSpace Ω] (Θ : Ω → Measure (ℝ × ℝ × Q))
    (hΘm : ∀ f : C_c(ℝ × ℝ × Q, ℝ), Measurable fun x => ∫ y, f y ∂(Θ x))
    (φ : ℕ → C_c(ℝ × ℝ × Q, ℝ)) {p : ℝ × ℝ × ℝ × Q} (ha : p.2.1 ≠ 0) :
    Measurable fun x => violation (Θ x) φ p := by
  refine measurable_tsum_of_summable (fun k => ?_)
    (fun x => summable_geom_mul (fun k => crossV_nonneg _ _ _ _ _)
      (fun k => crossV_le_one _ _ _ _ _))
  have hT : ∀ i, Measurable fun x => tInt (Θ x) (φ i) p := fun i => hΘm (compG (φ i) p ha)
  exact measurable_const.mul ((continuous_const.min continuous_abs :
    Continuous fun a : ℝ => min 1 |a|).measurable.comp
      (((hT _).mul (hΘm _)).sub ((hT _).mul (hΘm _))))

lemma continuous_fInt_left (L : ℝ) : Continuous fun p : ℝ => fInt p L :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ := volume)
    (f := fun p v => Real.exp (p * v)) (by fun_prop) 0 L

lemma continuous_fInt_right (p : ℝ) : Continuous (fInt p) :=
  continuous_iff_continuousAt.2 fun L => (hasDerivAt_fInt p L).continuousAt

omit [FiniteDimensional ℝ Q] [MeasurableSpace Q] [BorelSpace Q] in
lemma continuous_fieldFlow_left (L : ℝ) :
    Continuous fun F : ℝ × ℝ × ℝ × Q => fieldFlow F L := by
  unfold fieldFlow
  have c1 : Continuous fun F : ℝ × ℝ × ℝ × Q => F.2.1 := continuous_fst.comp continuous_snd
  have c2 : Continuous fun F : ℝ × ℝ × ℝ × Q => F.2.2.1 :=
    continuous_fst.comp (continuous_snd.comp continuous_snd)
  have c3 : Continuous fun F : ℝ × ℝ × ℝ × Q => F.2.2.2 :=
    continuous_snd.comp (continuous_snd.comp continuous_snd)
  exact (continuous_fst.mul continuous_const).prodMk
    ((Real.continuous_exp.comp (c1.mul continuous_const)).prodMk
      ((((continuous_fInt_left L).comp c1).mul c2).prodMk
        (((continuous_fInt_left L).comp continuous_fst.neg).smul c3)))

omit [FiniteDimensional ℝ Q] [MeasurableSpace Q] [BorelSpace Q] in
lemma continuous_fieldFlow_right (F : ℝ × ℝ × ℝ × Q) : Continuous (fieldFlow F) := by
  unfold fieldFlow
  exact (continuous_const.mul continuous_id).prodMk
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).prodMk
      (((continuous_fInt_right _).mul continuous_const).prodMk
        ((continuous_fInt_right _).smul continuous_const)))

/-- **The violation series of a vector field** `F = (r, α, B, D)`: the violations of its flow maps
`g_L` at the rational times `L = qe k` ("Test invariance of the flows at rational parameters",
tex 2735–2736). -/
noncomputable def fieldViol (Θ : Measure (ℝ × ℝ × Q)) (φ : ℕ → C_c(ℝ × ℝ × Q, ℝ)) (qe : ℕ → ℚ)
    (F : ℝ × ℝ × ℝ × Q) : ℝ :=
  ∑' k, (1 / 2 : ℝ) ^ k * min 1 (violation Θ φ (fieldFlow F (qe k)))

omit [FiniteDimensional ℝ Q] [BorelSpace Q] in
lemma fieldViol_nonneg (Θ : Measure (ℝ × ℝ × Q)) (φ : ℕ → C_c(ℝ × ℝ × Q, ℝ)) (qe : ℕ → ℚ)
    (F : ℝ × ℝ × ℝ × Q) : 0 ≤ fieldViol Θ φ qe F :=
  tsum_nonneg fun k => mul_nonneg (by positivity) (le_min zero_le_one (violation_nonneg _ _ _))

/-- "The resulting equations are continuous in the coefficients" (tex 2737–2738): the violation
series of a field is continuous in the field (every flow map has `a = e^{αL} ≠ 0`). -/
theorem continuous_fieldViol (Θ : Measure (ℝ × ℝ × Q)) [IsFiniteMeasureOnCompacts Θ]
    (φ : ℕ → C_c(ℝ × ℝ × Q, ℝ)) (qe : ℕ → ℚ) : Continuous (fieldViol Θ φ qe) := by
  refine continuous_tsum (u := fun k => (1 / 2 : ℝ) ^ k) (fun k => ?_)
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)) (fun k F => ?_)
  · have h1 : Continuous fun F => violation Θ φ (fieldFlow F (qe k)) :=
      (continuousOn_violation Θ φ).comp_continuous (continuous_fieldFlow_left _)
        (fun F => fieldFlow_snd_fst_ne_zero F _)
    have h2 : Continuous fun F => min (1 : ℝ) (violation Θ φ (fieldFlow F (qe k))) :=
      continuous_const.min h1
    exact continuous_const.mul h2
  · rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by positivity)
      (le_min zero_le_one (violation_nonneg _ _ _)))]
    exact mul_le_of_le_one_right (by positivity) (min_le_left _ _)

omit [FiniteDimensional ℝ Q] [BorelSpace Q] in
/-- measurability of the violation series of a fixed field in the center -/
theorem measurable_fieldViol {Ω : Type*} [MeasurableSpace Ω] (Θ : Ω → Measure (ℝ × ℝ × Q))
    (hΘm : ∀ f : C_c(ℝ × ℝ × Q, ℝ), Measurable fun x => ∫ y, f y ∂(Θ x))
    (φ : ℕ → C_c(ℝ × ℝ × Q, ℝ)) (qe : ℕ → ℚ) (F : ℝ × ℝ × ℝ × Q) :
    Measurable fun x => fieldViol (Θ x) φ qe F :=
  measurable_tsum_of_summable (fun k => measurable_const.mul
      (show Measurable fun x => min (1 : ℝ) (violation (Θ x) φ (fieldFlow F (qe k))) from
        measurable_const.min (measurable_violation Θ hΘm φ (fieldFlow_snd_fst_ne_zero F _))))
    (fun _ => summable_geom_mul (fun _ => le_min zero_le_one (violation_nonneg _ _ _))
      (fun _ => min_le_left _ _))

/-- **The zero set of the field violation series is the ray algebra** (tex 2735–2738): a field
whose flow maps preserve the ray at all rational times preserves it at all times (closedness of
the ray stabilizer, `preservesRay_gAct_of_tendsto`). -/
theorem fieldViol_eq_zero_iff (Θ : Measure (ℝ × ℝ × Q)) [IsFiniteMeasureOnCompacts Θ]
    (φ : ℕ → C_c(ℝ × ℝ × Q, ℝ)) (hφ0 : ∀ n x, 0 ≤ φ n x)
    (hdet : ∀ (μ ν : Measure (ℝ × ℝ × Q)) [IsFiniteMeasureOnCompacts μ]
      [IsFiniteMeasureOnCompacts ν], (∀ n, ∫ x, φ n x ∂μ = ∫ x, φ n x ∂ν) → μ = ν)
    {qe : ℕ → ℚ} (hqe : Function.Surjective qe) (F : ℝ × ℝ × ℝ × Q) :
    fieldViol Θ φ qe F = 0 ↔ F ∈ rayAlgebra Θ := by
  rw [fieldViol, tsum_geom_eq_zero_iff (fun k => le_min zero_le_one (violation_nonneg _ _ _))
    (fun k => min_le_left _ _)]
  simp only [min_one_eq_zero_iff]
  have hq : ∀ L : ℝ, violation Θ φ (fieldFlow F L) = 0 ↔
      PreservesRay Θ (gAct (fieldFlow F L)) := fun L =>
    (violation_eq_zero_iff _ _ _).trans
      (preservesRay_iff_cross Θ φ hφ0 hdet (fieldFlow_snd_fst_ne_zero F L)).symm
  constructor
  · intro h L
    by_cases hΘ : Θ = 0
    · subst hΘ; exact ⟨1, one_ne_zero, ENNReal.one_ne_top, by simp⟩
    have hrat : ∀ r : ℚ, PreservesRay Θ (gAct (fieldFlow F r)) := fun r => by
      obtain ⟨k, rfl⟩ := hqe r
      exact (hq _).1 (h k)
    obtain ⟨u, hu, hlim⟩ := mem_closure_iff_seq_limit.1
      (show L ∈ closure (range ((↑) : ℚ → ℝ)) by
        rw [Rat.denseRange_cast.closure_eq]; trivial)
    choose r hr using hu
    refine preservesRay_gAct_of_tendsto Θ hΘ (p := fun n => fieldFlow F (u n))
      ((continuous_fieldFlow_right F).continuousAt.tendsto.comp hlim)
      (fieldFlow_snd_fst_ne_zero F L) (fun n => fieldFlow_snd_fst_ne_zero F _) (fun n => ?_)
    show PreservesRay Θ (gAct (fieldFlow F (u n)))
    rw [← hr n]; exact hrat _
  · intro h k
    exact (hq _).2 (h _)

omit [FiniteDimensional ℝ Q] [MeasurableSpace Q] [BorelSpace Q] in
lemma fieldLin_add (F G : ℝ × ℝ × ℝ × Q) : fieldLin (F + G) = fieldLin F + fieldLin G := by
  refine ContinuousLinearMap.ext fun v => ?_
  change fieldLin (F + G) v = fieldLin F v + fieldLin G v
  simp only [fieldLin_apply, Prod.fst_add, Prod.snd_add, Prod.mk_add_mk, add_mul, neg_add,
    add_smul, smul_add, add_zero]
  refine Prod.ext rfl (Prod.ext (by ring) (Prod.ext (by abel_nf) rfl))

omit [FiniteDimensional ℝ Q] [MeasurableSpace Q] [BorelSpace Q] in
lemma fieldLin_injective : Function.Injective (fieldLin : ℝ × ℝ × ℝ × Q → _) := by
  rintro ⟨r, α, B, D⟩ ⟨r', α', B', D'⟩ h
  have h1 := congrArg (fun M => M (0, 0, 0, 1)) h
  have h2 := congrArg (fun M => M (0, 1, 0, 0)) h
  simp only [fieldLin_apply, Prod.mk.injEq] at h1 h2
  simp only [mul_one, mul_zero, add_zero, zero_add, smul_zero, one_smul] at h1 h2
  obtain ⟨e1, e2, e3, -⟩ := h1
  obtain ⟨-, e4, -⟩ := h2
  rw [e1, e2, e3, e4]

omit [BorelSpace Q] in
/-- a field is in the ray algebra iff its matrix is in the Lie algebra of the ray stabilizer -/
theorem mem_rayAlgebra_iff_lieAux (Θ : Measure (ℝ × ℝ × Q)) (F : ℝ × ℝ × ℝ × Q) :
    F ∈ rayAlgebra Θ ↔ fieldLin F ∈ ClosedSubgroup.lieAux (rayGroup Θ) := by
  have hQ : CompleteSpace Q := FiniteDimensional.completeSpace ℝ Q
  constructor
  · intro hF t
    let +nondep : NormedAlgebra ℚ ((ℝ × ℝ × Q × ℝ) →L[ℝ] (ℝ × ℝ × Q × ℝ)) :=
      .restrictScalars ℚ ℝ _
    refine ⟨fieldFlow F t, fieldFlow_snd_fst_ne_zero F t, hF t, ?_⟩
    rw [exp_smul_fieldLin]
  · intro h
    obtain ⟨F', hF', he⟩ := exists_field_of_mem_lieAux Θ h
    rwa [fieldLin_injective he]

/-- **The ray algebra is a linear subspace** (the Lie algebra of the closed ray stabilizer,
`ClosedSubgroup.add_mem_lieAux`). -/
noncomputable def rayAlgSub (Θ : Measure (ℝ × ℝ × Q)) [IsFiniteMeasureOnCompacts Θ] :
    Submodule ℝ (ℝ × ℝ × ℝ × Q) where
  carrier := rayAlgebra Θ
  add_mem' := by
    intro F G hF hG
    by_cases hΘ : Θ = 0
    · subst hΘ; intro L; exact ⟨1, one_ne_zero, ENNReal.one_ne_top, by simp⟩
    refine (mem_rayAlgebra_iff_lieAux Θ _).2 ?_
    rw [fieldLin_add]
    exact ClosedSubgroup.add_mem_lieAux (isClosedGroup_rayGroup Θ hΘ)
      ((mem_rayAlgebra_iff_lieAux Θ F).1 hF) ((mem_rayAlgebra_iff_lieAux Θ G).1 hG)
  zero_mem' := by
    intro L
    have e : gAct (fieldFlow (0 : ℝ × ℝ × ℝ × Q) L) = fun x => x := by
      funext x
      simp [gAct_fieldFlow]
    rw [e]
    exact preservesRay_id Θ
  smul_mem' := fun c F hF => smul_mem_rayAlgebra hF c

@[simp] lemma coe_rayAlgSub (Θ : Measure (ℝ × ℝ × Q)) [IsFiniteMeasureOnCompacts Θ] :
    (rayAlgSub Θ : Set (ℝ × ℝ × ℝ × Q)) = rayAlgebra Θ := rfl

end FieldSeries

section CommonNhds

/-- **Minimizing violations over a compact set is measurable**, for a series continuous only on
a set `S ⊇ K` (here `S = {a ≠ 0}`); same proof as `ExperimentCore.measurableSet_exists_zero`. -/
theorem measurableSet_exists_zero_on {Ω P : Type*} [MeasurableSpace Ω] [PseudoMetricSpace P]
    [SecondCountableTopology P] (G : Ω → P → ℝ) {S K : Set P} (hKS : K ⊆ S)
    (hGm : ∀ F ∈ S, Measurable fun x => G x F) (hGc : ∀ x, ContinuousOn (G x) S)
    (hG0 : ∀ x, ∀ F ∈ S, 0 ≤ G x F) (hK : IsCompact K) :
    MeasurableSet {x | ∃ F ∈ K, G x F = 0} := by
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense K
  have he : {x | ∃ F ∈ K, G x F = 0} =
      ⋂ n : ℕ, ⋃ d ∈ D, {x | G x (d : P) < 1 / ((n : ℝ) + 1)} := by
    ext x
    simp only [mem_ofPred_eq, mem_iInter, mem_iUnion, exists_prop]
    have hcK : Continuous fun F' : K => G x F' := ((hGc x).mono hKS).domRestrict
    constructor
    · rintro ⟨F, hFK, hF0⟩ n
      have hopen : IsOpen ((fun F' : K => G x F') ⁻¹' Iio (1 / ((n : ℝ) + 1))) :=
        isOpen_Iio.preimage hcK
      obtain ⟨d, hdD, hdU⟩ := hDd.exists_mem_open hopen ⟨⟨F, hFK⟩, by
        show G x F < 1 / ((n : ℝ) + 1); rw [hF0]; exact Nat.one_div_pos_of_nat⟩
      exact ⟨d, hdD, hdU⟩
    · intro h
      choose d hdD hd using h
      obtain ⟨F, hFK, ψ, hψ, hlim⟩ := hK.tendsto_subseq (x := fun n => ((d n : K) : P))
        (fun n => (d n).2)
      refine ⟨F, hFK, ?_⟩
      have h1 : Tendsto (fun n => G x (d (ψ n))) atTop (𝓝 (G x F)) :=
        ((hGc x).mono hKS F hFK).tendsto.comp
          (tendsto_nhdsWithin_iff.2 ⟨hlim, Eventually.of_forall fun n => (d (ψ n)).2⟩)
      have h2 : Tendsto (fun n => G x (d (ψ n))) atTop (𝓝 0) := by
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
          (tendsto_one_div_add_atTop_nhds_zero_nat.comp hψ.tendsto_atTop)
          (fun n => hG0 x _ (hKS (d (ψ n)).2)) (fun n => (hd (ψ n)).le)
      exact tendsto_nhds_unique h1 h2
  rw [he]
  exact MeasurableSet.iInter fun n => MeasurableSet.biUnion hDc fun d _ =>
    measurableSet_lt (hGm _ (hKS d.2)) measurable_const

variable {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q]

omit [NormedSpace ℝ Q] in
/-- elements of a closed ball of radius `< 1` about the identity have `a ≠ 0` -/
lemma snd_fst_ne_zero_of_mem_closedBall {p : ℝ × ℝ × ℝ × Q} {r : ℝ} (hr : r < 1)
    (hp : p ∈ closedBall (gOne : ℝ × ℝ × ℝ × Q) r) : p.2.1 ≠ 0 := by
  have h1 : dist p.2.1 (1 : ℝ) ≤ dist p (gOne : ℝ × ℝ × ℝ × Q) := by
    have e1 : dist p (gOne : ℝ × ℝ × ℝ × Q) =
        max (dist p.1 (gOne : ℝ × ℝ × ℝ × Q).1) (dist p.2 (gOne : ℝ × ℝ × ℝ × Q).2) :=
      Prod.dist_eq
    have e2 : dist p.2 (gOne : ℝ × ℝ × ℝ × Q).2 =
        max (dist p.2.1 (1 : ℝ)) (dist p.2.2 (gOne : ℝ × ℝ × ℝ × Q).2.2) := Prod.dist_eq
    rw [e1, e2]
    exact (le_max_left _ _).trans (le_max_right _ _)
  have h2 := (h1.trans (mem_closedBall.1 hp)).trans_lt hr
  intro h0
  rw [h0, dist_zero_left, norm_one] at h2
  exact lt_irrefl _ h2

variable [FiniteDimensional ℝ Q] [MeasurableSpace Q]

/-- **A common identity neighbourhood with arbitrarily small loss, with the violation series
restricted to `a ≠ 0`** (proof of Lemma 8.7, "The retained set", tex 3354–3360).  the violation
series `Gv x` is only required to be measurable in the center, continuous and nonnegative on the
open set `{a ≠ 0}` of genuine elements of `𝒢`, and to vanish exactly on the ray-preserving ones
there (`hGz`).  This is what the constructed series `violation` satisfies
(`continuousOn_violation`, `measurable_violation`, `preservesRay_iff_cross`): at `a = 0` the map
`g_p` is not injective and `φ ∘ g_p` is not compactly supported.  The closed balls used have radius
`< 1`, so they lie in `{a ≠ 0}`. `hloc`: **Lemma 7.17** at almost every center. -/
theorem exists_common_identity_nhds_ne {Ω : Type*} [MeasurableSpace Ω] (ρ : Measure Ω)
    [IsFiniteMeasure ρ] (Θ : Ω → Measure (ℝ × ℝ × Q)) (Gv : Ω → ℝ × ℝ × ℝ × Q → ℝ)
    (hGm : ∀ p : ℝ × ℝ × ℝ × Q, p.2.1 ≠ 0 → Measurable fun x => Gv x p)
    (hGc : ∀ x, ContinuousOn (Gv x) {p | p.2.1 ≠ 0})
    (hG0 : ∀ x (p : ℝ × ℝ × ℝ × Q), p.2.1 ≠ 0 → 0 ≤ Gv x p)
    (hGz : ∀ x (p : ℝ × ℝ × ℝ × Q), p.2.1 ≠ 0 → (Gv x p = 0 ↔ PreservesRay (Θ x) (gAct p)))
    (hloc : ∀ᵐ x ∂ρ, ∃ U ∈ 𝓝 (gOne : ℝ × ℝ × ℝ × Q), ∀ p ∈ U, p.2.1 ≠ 0 →
      PreservesRay (Θ x) (gAct p) → gAct p 0 = 0)
    {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧ ∃ Bad : Set Ω, MeasurableSet Bad ∧ ρ Bad < ε ∧ ∀ x ∉ Bad,
      ∀ p ∈ closedBall (gOne : ℝ × ℝ × ℝ × Q) r, PreservesRay (Θ x) (gAct p) →
        gAct p 0 = 0 := by
  set o : ℝ × ℝ × ℝ × Q → ℝ × ℝ × Q := fun p => (p.1, p.2.2.1, p.2.2.2) with ho
  have hoc : Continuous o :=
    continuous_fst.prodMk ((continuous_fst.comp (continuous_snd.comp continuous_snd)).prodMk
      (continuous_snd.comp (continuous_snd.comp continuous_snd)))
  set rad : ℕ → ℝ := fun k => 1 / ((k : ℝ) + 2) with hrad
  have hrad0 : ∀ k, 0 < rad k := fun k => by positivity
  have hrad1 : ∀ k, rad k < 1 := fun k => by
    rw [hrad, div_lt_one (by positivity)]; linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  set Bad : ℕ → Set Ω := fun k =>
    {x | ∃ p ∈ closedBall (gOne : ℝ × ℝ × ℝ × Q) (rad k), o p ≠ 0 ∧ Gv x p = 0} with hBad
  have hBadm : ∀ k, MeasurableSet (Bad k) := by
    intro k
    have he : Bad k = ⋃ i : ℕ, {x | ∃ p ∈ closedBall (gOne : ℝ × ℝ × ℝ × Q) (rad k) ∩
        {p | 1 / ((i : ℝ) + 1) ≤ ‖o p‖}, Gv x p = 0} := by
      ext x
      simp only [hBad, mem_ofPred_eq, mem_iUnion, mem_inter_iff]
      constructor
      · rintro ⟨p, hp, hp0, hpG⟩
        obtain ⟨i, hi⟩ := exists_nat_one_div_lt (norm_pos_iff.2 hp0)
        exact ⟨i, p, ⟨hp, hi.le⟩, hpG⟩
      · rintro ⟨i, p, ⟨hp, hi⟩, hpG⟩
        refine ⟨p, hp, fun h => ?_, hpG⟩
        rw [h, norm_zero] at hi
        exact absurd hi (not_le.2 Nat.one_div_pos_of_nat)
    rw [he]
    refine MeasurableSet.iUnion fun i => measurableSet_exists_zero_on Gv
      (S := {p | p.2.1 ≠ 0}) (fun p hp => snd_fst_ne_zero_of_mem_closedBall (hrad1 k) hp.1)
      hGm hGc hG0 ?_
    exact (isCompact_closedBall _ _).inter_right
      (isClosed_le continuous_const (continuous_norm.comp hoc))
  have hanti : Antitone Bad := by
    intro k k' hkk' x ⟨p, hp, h1, h2⟩
    refine ⟨p, closedBall_subset_closedBall ?_ hp, h1, h2⟩
    exact one_div_le_one_div_of_le (by positivity) (by
      have : (k : ℝ) ≤ k' := Nat.cast_le.2 hkk'
      linarith)
  have hnull : ρ (⋂ k, Bad k) = 0 := by
    refine measure_mono_null (t := {x | ¬ ∃ U ∈ 𝓝 (gOne : ℝ × ℝ × ℝ × Q), ∀ p ∈ U,
      p.2.1 ≠ 0 → PreservesRay (Θ x) (gAct p) → gAct p 0 = 0}) ?_ (ae_iff.1 hloc)
    intro x hx hxU
    obtain ⟨U, hU, hUx⟩ := hxU
    obtain ⟨δ, hδ, hδU⟩ := Metric.mem_nhds_iff.1 hU
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hδ
    obtain ⟨p, hp, hp0, hpG⟩ := mem_iInter.1 hx k
    have hpδ : p ∈ ball (gOne : ℝ × ℝ × ℝ × Q) δ := by
      rw [mem_ball]
      refine (mem_closedBall.1 hp).trans_lt (lt_of_le_of_lt ?_ hk)
      exact one_div_le_one_div_of_le (by positivity) (by linarith)
    have ha : p.2.1 ≠ 0 := snd_fst_ne_zero_of_mem_closedBall (hrad1 k) hp
    have := hUx p (hδU hpδ) ha ((hGz x p ha).1 hpG)
    rw [StratumSym.gAct_zero] at this
    exact hp0 this
  have hlim := tendsto_measure_iInter_atTop (μ := ρ) (fun k => (hBadm k).nullMeasurableSet)
    hanti ⟨0, measure_ne_top ρ _⟩
  rw [hnull] at hlim
  obtain ⟨k, hk⟩ := (hlim.eventually (gt_mem_nhds hε)).exists
  refine ⟨rad k, hrad0 k, hrad1 k, Bad k, hBadm k, hk, fun x hx p hp hpr => ?_⟩
  rw [StratumSym.gAct_zero]
  by_contra h
  have ha : p.2.1 ≠ 0 := snd_fst_ne_zero_of_mem_closedBall (hrad1 k) hp
  exact hx ⟨p, hp, h, (hGz x p ha).2 hpr⟩

variable [BorelSpace Q]

/-- **The common identity neighbourhood from Lemma 7.17, with the violation series constructed.**
For a measurable family `x ↦ Θ_x` of measures finite on compact sets (D: "this gives a Radon
measure up to scale"; "The algebra is measurable in the ray") and Lemma 7.17 at `ρ`-a.e. center,
for every `ε > 0` there are a radius `r ∈ (0, 1)` and a measurable set of centers of mass `< ε`
outside which every ray symmetry in the closed `r`-ball about the identity fixes the origin.  No
violation series is assumed: it is `violation` on a countable determining family
(`exists_determining_seq`). -/
theorem exists_common_identity_nhds_of_family {Ω : Type*} [MeasurableSpace Ω]
    (ρ : Measure Ω) [IsFiniteMeasure ρ] (Θ : Ω → Measure (ℝ × ℝ × Q))
    [hΘ : ∀ x, IsFiniteMeasureOnCompacts (Θ x)]
    (hΘm : ∀ f : C_c(ℝ × ℝ × Q, ℝ), Measurable fun x => ∫ y, f y ∂(Θ x))
    (hloc : ∀ᵐ x ∂ρ, ∃ U ∈ 𝓝 (gOne : ℝ × ℝ × ℝ × Q), ∀ p ∈ U, p.2.1 ≠ 0 →
      PreservesRay (Θ x) (gAct p) → gAct p 0 = 0)
    {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧ ∃ Bad : Set Ω, MeasurableSet Bad ∧ ρ Bad < ε ∧ ∀ x ∉ Bad,
      ∀ p ∈ closedBall (gOne : ℝ × ℝ × ℝ × Q) r, PreservesRay (Θ x) (gAct p) →
        gAct p 0 = 0 := by
  obtain ⟨φ, hφ0, hdet⟩ := exists_determining_seq (E := ℝ × ℝ × Q)
  exact exists_common_identity_nhds_ne ρ Θ (fun x p => violation (Θ x) φ p)
    (fun p ha => measurable_violation Θ hΘm φ ha) (fun x => continuousOn_violation (Θ x) φ)
    (fun x p _ => violation_nonneg _ _ _)
    (fun x p ha => (violation_eq_zero_iff _ _ _).trans
      (preservesRay_iff_cross (Θ x) φ hφ0 hdet ha).symm) hloc hε

end CommonNhds

section FieldChoice

open ExperimentCore

variable {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]
  [MeasurableSpace Q] [BorelSpace Q]

/-- **Measurable choice of the field over a projected vector** (tex 2739–2745: "giving a
measurable basis by nested balls and linear algebra. The projection of the algebra to `(r, α)` is
injective. Each vector has a unique lift"). The algebra at the center `x` is the zero set of a
series `G x` measurable in `x` and continuous in the field (D, constructed as `fieldViol`); its
projection is a.e. the fixed space `W₀` (`ae_eq_projAlg`); `hker` (S: step "Structure of the
algebra") holds at a.e. center only. Conclusion: a measurable field `Fv` which at a.e. center is
the unique field of the algebra over `v ∈ W₀`. The centers where the projection fails to be
injective form a measurable null set, on which the algebra is replaced by `0` before
`exists_measurable_lift` is applied. -/
theorem exists_measurable_field {Ω : Type*} [MeasurableSpace Ω] (m : Measure Ω)
    (G : Ω → (ℝ × ℝ × ℝ × Q) → ℝ) (hGm : ∀ F, Measurable fun x => G x F)
    (hGc : ∀ x, Continuous (G x)) (hG0 : ∀ x F, 0 ≤ G x F)
    (alg : Ω → Submodule ℝ (ℝ × ℝ × ℝ × Q)) (halg : ∀ x, (alg x : Set _) = {F | G x F = 0})
    (hker : ∀ᵐ x ∂m, ∀ (B : ℝ) (D : Q), ((0 : ℝ), (0 : ℝ), B, D) ∈ alg x → B = 0 ∧ D = 0)
    {W₀ : Submodule ℝ (ℝ × ℝ)} (hW : ∀ᵐ x ∂m, (alg x).map prRA = W₀) {v : ℝ × ℝ}
    (hv : v ∈ W₀) :
    ∃ Fv : Ω → ℝ × ℝ × ℝ × Q, Measurable Fv ∧ ∀ᵐ x ∂m, Fv x ∈ alg x ∧ prRA (Fv x) = v ∧
      ∀ F ∈ alg x, prRA F = v → F = Fv x := by
  classical
  have hmem : ∀ x F, F ∈ alg x ↔ G x F = 0 := fun x F => by
    rw [← SetLike.mem_coe, halg]; rfl
  set Bk : Set Ω := {x | ∃ F ∈ alg x, prRA F = 0 ∧ F ≠ 0} with hBk
  have hBkm : MeasurableSet Bk := by
    have e : Bk = ⋃ n : ℕ, {x | ∃ F ∈ prRA ⁻¹' {0} ∩ {F | 1 / ((n : ℝ) + 1) ≤ ‖F‖},
        G x F = 0} := by
      ext x
      simp only [hBk, mem_ofPred_eq, mem_iUnion, mem_inter_iff, mem_preimage,
        mem_singleton_iff]
      constructor
      · rintro ⟨F, hF, h0, hne⟩
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt (norm_pos_iff.2 hne)
        exact ⟨n, F, ⟨h0, hn.le⟩, (hmem x F).1 hF⟩
      · rintro ⟨n, F, ⟨h0, hn⟩, hG⟩
        refine ⟨F, (hmem x F).2 hG, h0, fun h => ?_⟩
        rw [h, norm_zero] at hn
        exact absurd hn (not_le.2 Nat.one_div_pos_of_nat)
    rw [e]
    exact MeasurableSet.iUnion fun n => measurableSet_exists_zero_of_isClosed G hGm hGc hG0
      ((isClosed_singleton.preimage continuous_prRA).inter
        (isClosed_le continuous_const continuous_norm))
  set alg' : Ω → Submodule ℝ (ℝ × ℝ × ℝ × Q) := fun x => if x ∈ Bk then ⊥ else alg x
    with halg'def
  set G' : Ω → (ℝ × ℝ × ℝ × Q) → ℝ := fun x F => if x ∈ Bk then ‖F‖ else G x F with hG'def
  have hG'm : ∀ F, Measurable fun x => G' x F := fun F =>
    Measurable.ite hBkm measurable_const (hGm F)
  have hG'c : ∀ x, Continuous (G' x) := fun x => by
    by_cases hx : x ∈ Bk
    · have e : G' x = fun F => ‖F‖ := funext fun F => by simp [hG'def, hx]
      rw [e]; exact continuous_norm
    · have e : G' x = G x := funext fun F => by simp [hG'def, hx]
      rw [e]; exact hGc x
  have hG'0 : ∀ x F, 0 ≤ G' x F := fun x F => by
    by_cases hx : x ∈ Bk
    · simp [hG'def, hx]
    · simp only [hG'def, hx]; simpa using hG0 x F
  have halg' : ∀ x, (alg' x : Set _) = {F | G' x F = 0} := fun x => by
    by_cases hx : x ∈ Bk
    · ext F; simp [halg'def, hG'def, hx]
    · simp only [halg'def, hG'def, hx]; simpa using halg x
  have hinj : ∀ x, Set.InjOn prRA (alg' x : Set (ℝ × ℝ × ℝ × Q)) := fun x => by
    by_cases hx : x ∈ Bk
    · intro F hF F' hF' _
      simp only [halg'def, hx, ↓reduceIte, SetLike.mem_coe, Submodule.mem_bot] at hF hF'
      rw [hF, hF']
    · intro F hF F' hF' he
      simp only [halg'def, hx, ↓reduceIte, SetLike.mem_coe] at hF hF'
      by_contra hne
      exact hx ⟨F - F', sub_mem hF hF', by rw [map_sub, he, sub_self], sub_ne_zero.2 hne⟩
  obtain ⟨Fv, hFvm, hFv⟩ := exists_measurable_lift G' hG'm hG'c hG'0 alg' halg' hinj v
  refine ⟨Fv, hFvm, ?_⟩
  have hnBk : ∀ᵐ x ∂m, x ∉ Bk := by
    filter_upwards [hker] with x hx
    rintro ⟨F, hF, h0, hne⟩
    have e : F = ((0 : ℝ), (0 : ℝ), F.2.2.1, F.2.2.2) := by
      have h1 : F.1 = 0 := congrArg Prod.fst h0
      have h2 : F.2.1 = 0 := congrArg Prod.snd h0
      ext <;> simp [h1, h2]
    rw [e] at hF
    obtain ⟨hB, hD⟩ := hx _ _ hF
    exact hne (by rw [e, hB, hD]; rfl)
  filter_upwards [hnBk, hW] with x hx hWx
  have e : alg' x = alg x := by simp [halg'def, hx]
  have hvx : v ∈ (alg' x).map prRA := by rw [e, hWx]; exact hv
  obtain ⟨h1, h2⟩ := hFv x hvx
  rw [e] at h1
  refine ⟨h1, h2, fun F hF hFv' => ?_⟩
  by_contra hne
  exact hx ⟨F - Fv x, sub_mem hF h1, by rw [map_sub, hFv', h2, sub_self], sub_ne_zero.2 hne⟩

/-- **From "no measurable field present almost everywhere" to "no field at almost every center"**
(tex 2741–2745: "it is constant almost surely, by ergodicity of `η`.  Choose a basis ...  Each
vector has a unique lift, hence its field is equivariant").  If for every `v` in a set `S` of
`(r, α)`-values no measurable field over `v` is (the unique field) in the algebra at a.e. center
(`hS`: the conclusion of a step of Lemma 7.17 for one fixed field), then at a.e. center no field of
the algebra projects into `S`.  `hW`: the projected algebra is a.e. constant (`ae_eq_projAlg`). -/
theorem ae_forall_not_mem_of_measurable_field {Ω : Type*} [MeasurableSpace Ω] (m : Measure Ω)
    (G : Ω → (ℝ × ℝ × ℝ × Q) → ℝ) (hGm : ∀ F, Measurable fun x => G x F)
    (hGc : ∀ x, Continuous (G x)) (hG0 : ∀ x F, 0 ≤ G x F)
    (alg : Ω → Submodule ℝ (ℝ × ℝ × ℝ × Q)) (halg : ∀ x, (alg x : Set _) = {F | G x F = 0})
    (hker : ∀ᵐ x ∂m, ∀ (B : ℝ) (D : Q), ((0 : ℝ), (0 : ℝ), B, D) ∈ alg x → B = 0 ∧ D = 0)
    {W₀ : Submodule ℝ (ℝ × ℝ)} (hW : ∀ᵐ x ∂m, (alg x).map prRA = W₀) (S : Set (ℝ × ℝ))
    (hS : ∀ v ∈ S, ∀ Fv : Ω → ℝ × ℝ × ℝ × Q, Measurable Fv →
      (∀ᵐ x ∂m, Fv x ∈ alg x ∧ prRA (Fv x) = v ∧ ∀ F ∈ alg x, prRA F = v → F = Fv x) →
        False) :
    ∀ᵐ x ∂m, ∀ F ∈ alg x, prRA F ∉ S := by
  filter_upwards [hW] with x hx F hF hFS
  have hv : prRA F ∈ W₀ := by rw [← hx]; exact Submodule.mem_map_of_mem hF
  obtain ⟨Fv, hFvm, hFv⟩ := exists_measurable_field m G hGm hGc hG0 alg halg hker hW hv
  exact hS _ hFS Fv hFvm hFv

end FieldChoice

end StratumExp

end RationalBilliards
