/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec07_Leaves.LocalSymmetries

/-!
# Measurability in the label of stabilizers, their identity components and the trichotomy

Section 7 of the paper repeatedly restricts to positive sets of labels defined through closed
groups attached to the label.  The paper asserts that these sets are measurable:

* after Definition 7.3 (tex 2306–2310): "The closed group is measurable in the label, by testing
  translations on a countable convergence-determining family and minimizing on compact sets. Its
  vector part is obtained by requiring all rational multiples to belong. We may always restrict
  to one positive set of labels of fixed `s`."
* after Definition 7.12 (tex 2568–2570): "The group `J_x` is measurable".
* proof of Lemma 7.17 (tex 2736–2745): "The algebra is measurable in the ray. Test invariance of
  the flows at rational parameters by cross multiplication on a countable determining family of
  compactly supported test functions. The resulting equations are continuous in the coefficients.
  Minimizing a summable series of bounded violations on closed rational balls detects
  intersection with these balls, giving a measurable basis by nested balls and linear algebra."

This file proves these statements in abstract form (no geometry): a measurable family
`η ↦ θ η` of measures on a separable metric space `X` (finite measures, or measures finite on
compact sets of a proper space), translations by a group `K` acting continuously on `X`.

## Main results

* `ZeroRep Z`: the sets `Z η ⊆ K` are cut out by countably many equations `H n η w = 0`, continuous
  in `w` and measurable in `η`. The proof is "minimizing on compact sets"
  (`measurableSet_exists_mem_eq_zero`) and nested compact sets.
* `ZeroRep.lineal`: the largest subspace `lineal J` of closed subgroups (the identity component)
  again has a countable test description: `v ∈ lineal J ↔ ∀ q : ℚ, q v ∈ J`
  (`mem_lineal_iff_rat`).  `ZeroRep.measurable_finrank`: its dimension is measurable (linearly
  independent tuples form an open set).  `ZeroRep.measurableSet_eq_bot`,
  `measurableSet_eq_span_scalar`, `measurableSet_eq_span_mixed`: the three cases of
  `trichotomy_cases` (Corollary 7.15) are measurable.
* `TestBasis.ext`: a countable convergence-determining family `min (1, k d(x, Uᶜ))`, `U` in a
  countable π-system of bounded open sets. `continuous_testVal`: the test values are continuous in
  the translation (dominated convergence).
* `stab K θ`, `rayStab K θ`: the stabilizer and the ray stabilizer, as additive subgroups.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace RationalBilliards

namespace LabelMeas

section ZeroRep

variable {Lb : Type*} [MeasurableSpace Lb] {K : Type*} [TopologicalSpace K]

/-- `Z η` is cut out by countably many test equations `H n η w = 0`, each continuous in the
point `w` and measurable in the label `η` -/
def ZeroRep (Z : Lb → Set K) : Prop :=
  ∃ H : ℕ → Lb → K → ℝ, (∀ n η, Continuous (H n η)) ∧ (∀ n w, Measurable fun η => H n η w) ∧
    ∀ η w, w ∈ Z η ↔ ∀ n, H n η w = 0

/-- reindexing a countable family of test equations by `ℕ` -/
theorem ZeroRep.of_countable {ι : Type*} [Countable ι] {Z : Lb → Set K} (H : ι → Lb → K → ℝ)
    (hc : ∀ i η, Continuous (H i η)) (hm : ∀ i w, Measurable fun η => H i η w)
    (hZ : ∀ η w, w ∈ Z η ↔ ∀ i, H i η w = 0) : ZeroRep Z := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · refine ⟨fun _ _ _ => 0, fun _ _ => continuous_const, fun _ _ => measurable_const,
      fun η w => ?_⟩
    rw [hZ]
    simp only [IsEmpty.forall_iff, implies_true]
  · obtain ⟨e, he⟩ := exists_surjective_nat ι
    refine ⟨fun n => H (e n), fun n => hc (e n), fun n => hm (e n), fun η w => ?_⟩
    rw [hZ]
    exact ⟨fun h n => h (e n), fun h i => by obtain ⟨n, rfl⟩ := he i; exact h n⟩

theorem ZeroRep.isClosed {Z : Lb → Set K} (h : ZeroRep Z) (η : Lb) : IsClosed (Z η) := by
  obtain ⟨H, hc, -, hZ⟩ := h
  have e : Z η = ⋂ n, H n η ⁻¹' {0} := by
    ext w
    simp only [hZ, mem_iInter, mem_preimage, mem_singleton_iff]
  rw [e]
  exact isClosed_iInter fun n => isClosed_singleton.preimage (hc n η)

/-- countable intersections -/
theorem ZeroRep.iInter {ι : Type*} [Countable ι] {Z : ι → Lb → Set K}
    (h : ∀ i, ZeroRep (Z i)) : ZeroRep fun η => ⋂ i, Z i η := by
  choose H hc hm hZ using h
  refine ZeroRep.of_countable (ι := ι × ℕ) (fun p => H p.1 p.2) (fun p => hc p.1 p.2)
    (fun p => hm p.1 p.2) fun η w => ?_
  simp only [mem_iInter, hZ, Prod.forall]

theorem ZeroRep.inter {Z Z' : Lb → Set K} (h : ZeroRep Z) (h' : ZeroRep Z') :
    ZeroRep fun η => Z η ∩ Z' η := by
  have e : (fun η => Z η ∩ Z' η) = fun η => ⋂ b : Bool, (if b then Z η else Z' η) := by
    funext η
    ext w
    simp [Bool.forall_bool, and_comm]
  rw [e]
  exact ZeroRep.iInter fun b => by cases b <;> simpa

/-- preimages under a continuous map -/
theorem ZeroRep.preimage {K' : Type*} [TopologicalSpace K'] {Z : Lb → Set K} (h : ZeroRep Z)
    {φ : K' → K} (hφ : Continuous φ) : ZeroRep fun η => φ ⁻¹' Z η := by
  obtain ⟨H, hc, hm, hZ⟩ := h
  exact ⟨fun n η v => H n η (φ v), fun n η => (hc n η).comp hφ, fun n v => hm n (φ v),
    fun η v => hZ η (φ v)⟩

/-- the zero set of one nonnegative function, continuous in the point and measurable in the
label, meets a compact set in a measurable set of labels: "minimizing on compact sets" -/
theorem measurableSet_exists_mem_eq_zero [SecondCountableTopology K] (F : Lb → K → ℝ)
    (hc : ∀ η, Continuous (F η)) (hm : ∀ w, Measurable fun η => F η w) (hpos : ∀ η w, 0 ≤ F η w)
    {C : Set K} (hC : IsCompact C) : MeasurableSet {η | ∃ w ∈ C, F η w = 0} := by
  obtain ⟨D, hDc, hDC, hCD⟩ := TopologicalSpace.exists_countable_dense_subset C
  have e : {η | ∃ w ∈ C, F η w = 0} =
      ⋂ n : ℕ, ⋃ d ∈ D, {η | F η d < 1 / ((n : ℝ) + 1)} := by
    ext η
    simp only [mem_ofPred_eq, mem_iInter, mem_iUnion, exists_prop]
    constructor
    · rintro ⟨w, hwC, hw⟩ n
      have hopen : IsOpen {v | F η v < 1 / ((n : ℝ) + 1)} :=
        isOpen_lt (hc η) continuous_const
      obtain ⟨d, hd, hdD⟩ := mem_closure_iff.1 (hCD hwC) _ hopen
        (by simp only [mem_ofPred_eq, hw]; positivity)
      exact ⟨d, hdD, hd⟩
    · intro h
      obtain ⟨d₀, hd₀, -⟩ := h 0
      obtain ⟨w, hwC, hmin⟩ := hC.exists_isMinOn ⟨d₀, hDC hd₀⟩ (hc η).continuousOn
      refine ⟨w, hwC, le_antisymm ?_ (hpos η w)⟩
      refine le_of_forall_pos_lt_add fun ε hε => ?_
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
      obtain ⟨d, hdD, hd⟩ := h n
      have := hmin (hDC hdD)
      simp only [mem_ofPred_eq] at this
      linarith
  rw [e]
  exact MeasurableSet.iInter fun n => MeasurableSet.biUnion hDc fun d _ =>
    measurableSet_lt (hm d) measurable_const

/-- membership of a fixed point is measurable in the label -/
theorem ZeroRep.measurableSet_mem {Z : Lb → Set K} (h : ZeroRep Z) (w : K) :
    MeasurableSet {η | w ∈ Z η} := by
  obtain ⟨H, -, hm, hZ⟩ := h
  have e : {η | w ∈ Z η} = ⋂ n, {η | H n η w = 0} := by
    ext η
    simp only [mem_ofPred_eq, mem_iInter, hZ]
  rw [e]
  exact MeasurableSet.iInter fun n => measurableSet_eq_fun (hm n w) measurable_const

/-- **Effros measurability, compact sets**: if `Z η` is cut out by countably many test
equations, then `{η | Z η ∩ C ≠ ∅}` is measurable for every compact `C` -/
theorem ZeroRep.measurableSet_inter_nonempty [SecondCountableTopology K] [T2Space K]
    {Z : Lb → Set K} (h : ZeroRep Z) {C : Set K} (hC : IsCompact C) :
    MeasurableSet {η | (Z η ∩ C).Nonempty} := by
  obtain ⟨H, hc, hm, hZ⟩ := h
  set F : ℕ → Lb → K → ℝ := fun N η w => ∑ n ∈ Finset.range N, |H n η w| with hF
  have hF0 : ∀ N η w, F N η w = 0 ↔ ∀ n < N, H n η w = 0 := by
    intro N η w
    rw [hF, Finset.sum_eq_zero_iff_of_nonneg fun n _ => abs_nonneg _]
    simp only [Finset.mem_range, abs_eq_zero]
  have hFc : ∀ N η, Continuous (F N η) := fun N η =>
    continuous_finsetSum _ fun n _ => (hc n η).abs
  have hFm : ∀ N w, Measurable fun η => F N η w := fun N w =>
    Finset.measurable_fun_sum _ fun n _ => continuous_abs.measurable.comp (hm n w)
  have e : {η | (Z η ∩ C).Nonempty} = ⋂ N, {η | ∃ w ∈ C, F N η w = 0} := by
    ext η
    simp only [mem_ofPred_eq, mem_iInter]
    constructor
    · rintro ⟨w, hwZ, hwC⟩ N
      exact ⟨w, hwC, (hF0 N η w).2 fun n _ => (hZ η w).1 hwZ n⟩
    · intro hN
      set t : ℕ → Set K := fun N => C ∩ {w | F N η w = 0} with ht
      have htd : ∀ N, t (N + 1) ⊆ t N := by
        rintro N w ⟨hwC, hw⟩
        refine ⟨hwC, ?_⟩
        simp only [mem_ofPred_eq, hF0] at hw ⊢
        exact fun n hn => hw n (Nat.lt_succ_of_lt hn)
      have htn : ∀ N, (t N).Nonempty := fun N => by
        obtain ⟨w, hwC, hw⟩ := hN N
        exact ⟨w, hwC, hw⟩
      have htc : IsCompact (t 0) := by
        have : t 0 = C := by
          ext w
          simp only [ht, mem_inter_iff, mem_ofPred_eq, hF0, Nat.not_lt_zero,
            IsEmpty.forall_iff, implies_true, and_true]
        rw [this]
        exact hC
      have htcl : ∀ N, IsClosed (t N) := fun N =>
        hC.isClosed.inter (isClosed_eq (hFc N η) continuous_const)
      obtain ⟨w, hw⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed t htd
        htn htc htcl
      rw [mem_iInter] at hw
      refine ⟨w, (hZ η w).2 fun n => ?_, (hw 0).1⟩
      have := (hw (n + 1)).2
      simp only [mem_ofPred_eq, hF0] at this
      exact this n (Nat.lt_succ_self n)
  rw [e]
  exact MeasurableSet.iInter fun N => measurableSet_exists_mem_eq_zero (F N) (hFc N) (hFm N)
    (fun η w => Finset.sum_nonneg fun n _ => abs_nonneg _) hC

/-- **Effros measurability, open sets** (in a proper separable metric space, an open set is a
countable union of closed balls) -/
theorem ZeroRep.measurableSet_inter_nonempty_of_isOpen {K : Type*} [PseudoMetricSpace K]
    [ProperSpace K] [SecondCountableTopology K] [T2Space K] {Z : Lb → Set K} (h : ZeroRep Z)
    {U : Set K} (hU : IsOpen U) : MeasurableSet {η | (Z η ∩ U).Nonempty} := by
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense K
  set T : Set (K × ℕ) := {p | p.1 ∈ D ∧ Metric.closedBall p.1 (1 / ((p.2 : ℝ) + 1)) ⊆ U}
  have hTc : T.Countable :=
    (hDc.prod (countable_univ (α := ℕ))).mono fun p hp => mem_prod.2 ⟨hp.1, mem_univ _⟩
  have e : {η | (Z η ∩ U).Nonempty} =
      ⋃ p ∈ T, {η | (Z η ∩ Metric.closedBall p.1 (1 / ((p.2 : ℝ) + 1))).Nonempty} := by
    ext η
    simp only [mem_ofPred_eq, mem_iUnion, exists_prop]
    constructor
    · rintro ⟨w, hwZ, hwU⟩
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hU w hwU
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (half_pos hε)
      obtain ⟨d, hd, hdD⟩ := Metric.dense_iff.1 hDd w (1 / ((n : ℝ) + 1)) (by positivity)
      refine ⟨(d, n), ⟨hdD, fun v hv => hball ?_⟩, w, hwZ, ?_⟩
      · rw [Metric.mem_closedBall] at hv
        rw [Metric.mem_ball] at hd ⊢
        calc dist v w ≤ dist v d + dist d w := dist_triangle _ _ _
          _ < ε / 2 + ε / 2 := by
            exact add_lt_add_of_le_of_lt (hv.trans hn.le) (hd.trans hn)
          _ = ε := add_halves ε
      · rw [Metric.mem_closedBall, dist_comm]
        exact (Metric.mem_ball.1 hd).le
    · rintro ⟨p, ⟨-, hpU⟩, w, hwZ, hw⟩
      exact ⟨w, hwZ, hpU hw⟩
  rw [e]
  exact MeasurableSet.biUnion hTc fun p _ =>
    h.measurableSet_inter_nonempty (isCompact_closedBall _ _)

/-- **Effros measurability, closed sets** (in a proper metric space a closed set is a countable
union of compact sets) -/
theorem ZeroRep.measurableSet_inter_nonempty_of_isClosed {K : Type*} [PseudoMetricSpace K]
    [ProperSpace K] [SecondCountableTopology K] [T2Space K] {Z : Lb → Set K} (h : ZeroRep Z)
    {F : Set K} (hF : IsClosed F) : MeasurableSet {η | (Z η ∩ F).Nonempty} := by
  rcases isEmpty_or_nonempty K with hK | ⟨⟨x₀⟩⟩
  · have e : {η | (Z η ∩ F).Nonempty} = ∅ := by
      ext η
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_nonempty_iff_eq_empty]
      exact eq_empty_of_isEmpty _
    rw [e]
    exact MeasurableSet.empty
  have e : {η | (Z η ∩ F).Nonempty} =
      ⋃ n : ℕ, {η | (Z η ∩ (F ∩ Metric.closedBall x₀ n)).Nonempty} := by
    ext η
    simp only [mem_ofPred_eq, mem_iUnion]
    constructor
    · rintro ⟨w, hwZ, hwF⟩
      obtain ⟨n, hn⟩ := exists_nat_ge (dist w x₀)
      exact ⟨n, w, hwZ, hwF, Metric.mem_closedBall.2 hn⟩
    · rintro ⟨n, w, hwZ, hwF, -⟩
      exact ⟨w, hwZ, hwF⟩
  rw [e]
  exact MeasurableSet.iUnion fun n => h.measurableSet_inter_nonempty
    ((isCompact_closedBall x₀ n).inter_left hF)

end ZeroRep

section Subspace

variable {Lb : Type*} [MeasurableSpace Lb]
variable {K : Type*} [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K]

omit [FiniteDimensional ℝ K] in
/-- the largest subspace contained in a closed subgroup consists of the vectors all of whose
rational multiples belong to it: "Its vector part is obtained by requiring all rational multiples
to belong" -/
theorem mem_lineal_iff_rat {J : AddSubgroup K} (hJ : IsClosed (J : Set K)) {v : K} :
    v ∈ lineal J ↔ ∀ q : ℚ, (q : ℝ) • v ∈ J := by
  refine ⟨fun h q => mem_lineal.1 h q, fun h => mem_lineal.2 fun t => ?_⟩
  have hcl : IsClosed {s : ℝ | s • v ∈ J} := hJ.preimage (continuous_id.smul continuous_const)
  have hd : Dense (range ((↑) : ℚ → ℝ)) := Rat.denseRange_cast
  have hsub : range ((↑) : ℚ → ℝ) ⊆ {s : ℝ | s • v ∈ J} := by
    rintro _ ⟨q, rfl⟩
    exact h q
  exact hcl.closure_subset_iff.2 hsub (hd t)

omit [FiniteDimensional ℝ K] in
/-- the largest subspace of a family of closed subgroups cut out by countably many test
equations is again cut out by countably many test equations -/
theorem ZeroRep.lineal {J : Lb → AddSubgroup K} (h : ZeroRep fun η => (J η : Set K)) :
    ZeroRep fun η => (RationalBilliards.lineal (J η) : Set K) := by
  have e : (fun η => (RationalBilliards.lineal (J η) : Set K)) =
      fun η => ⋂ q : ℚ, (fun v : K => (q : ℝ) • v) ⁻¹' (J η : Set K) := by
    funext η
    ext v
    simp only [SetLike.mem_coe, mem_iInter, mem_preimage]
    exact mem_lineal_iff_rat (h.isClosed η)
  rw [e]
  exact ZeroRep.iInter fun q => h.preimage (continuous_const.smul continuous_id)

/-- a subspace contains `d` linearly independent vectors iff its dimension is at least `d` -/
theorem exists_linearIndependent_iff_le_finrank (L : Submodule ℝ K) (d : ℕ) :
    (∃ v : Fin d → K, LinearIndependent ℝ v ∧ ∀ j, v j ∈ L) ↔ d ≤ Module.finrank ℝ L := by
  constructor
  · rintro ⟨v, hv, hvL⟩
    have hv' : LinearIndependent ℝ (fun j => (⟨v j, hvL j⟩ : L)) :=
      LinearIndependent.of_comp L.subtype hv
    simpa using hv'.fintype_card_le_finrank
  · intro hd
    set b := Module.finBasis ℝ L
    refine ⟨fun j => (b (Fin.castLE hd j) : K), ?_, fun j => (b _).2⟩
    exact (b.linearIndependent.comp _ (Fin.castLE_injective hd)).map' L.subtype L.ker_subtype

/-- **the dimension is measurable**: `{η | d ≤ dim L η}` is measurable when `L η` is cut out by
countably many test equations (linearly independent tuples form an open set) -/
theorem ZeroRep.measurableSet_le_finrank {L : Lb → Submodule ℝ K}
    (h : ZeroRep fun η => (L η : Set K)) (d : ℕ) :
    MeasurableSet {η | d ≤ Module.finrank ℝ (L η)} := by
  have hZ : ZeroRep fun η => ⋂ j : Fin d, (fun v : Fin d → K => v j) ⁻¹' (L η : Set K) :=
    ZeroRep.iInter fun j => h.preimage (continuous_apply j)
  have e : {η | d ≤ Module.finrank ℝ (L η)} = {η | ((⋂ j : Fin d,
      (fun v : Fin d → K => v j) ⁻¹' (L η : Set K)) ∩ {v | LinearIndependent ℝ v}).Nonempty} := by
    ext η
    simp only [mem_ofPred_eq, ← exists_linearIndependent_iff_le_finrank]
    constructor
    · rintro ⟨v, hv, hvL⟩
      exact ⟨v, mem_iInter.2 hvL, hv⟩
    · rintro ⟨v, hvL, hv⟩
      exact ⟨v, hv, mem_iInter.1 hvL⟩
  rw [e]
  exact hZ.measurableSet_inter_nonempty_of_isOpen isOpen_setOfPred_linearIndependent

theorem ZeroRep.measurable_finrank {L : Lb → Submodule ℝ K}
    (h : ZeroRep fun η => (L η : Set K)) : Measurable fun η => Module.finrank ℝ (L η) := by
  refine measurable_to_countable' fun d => ?_
  have e : (fun η => Module.finrank ℝ (L η)) ⁻¹' {d} =
      {η | d ≤ Module.finrank ℝ (L η)} \ {η | d + 1 ≤ Module.finrank ℝ (L η)} := by
    ext η
    simp only [mem_preimage, mem_singleton_iff, Set.mem_sdiff, mem_ofPred_eq, not_le]
    omega
  rw [e]
  exact (h.measurableSet_le_finrank d).diff (h.measurableSet_le_finrank (d + 1))

end Subspace

section Cases

variable {Lb : Type*} [MeasurableSpace Lb]
variable {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]

/-- the nonzero vectors of the space `Q`, normalized: a compact set -/
private theorem isCompact_unit_snd :
    IsCompact {p : ℝ × Q | p.1 = 0 ∧ ‖p‖ = 1} := by
  refine (isCompact_sphere (0 : ℝ × Q) 1).of_isClosed_subset ?_ fun p hp => ?_
  · exact (isClosed_eq continuous_fst continuous_const).inter
      (isClosed_eq continuous_norm continuous_const)
  · rw [mem_sphere_zero_iff_norm]
    exact hp.2

/-- **The trichotomy of Corollary 7.15 is measurable, case "discrete"**: `{η | L η = 0}` -/
theorem ZeroRep.measurableSet_eq_bot {K : Type*} [NormedAddCommGroup K] [NormedSpace ℝ K]
    [FiniteDimensional ℝ K] {L : Lb → Submodule ℝ K} (h : ZeroRep fun η => (L η : Set K)) :
    MeasurableSet {η | L η = ⊥} := by
  have e : {η | L η = ⊥} = (fun η => Module.finrank ℝ (L η)) ⁻¹' {0} := by
    ext η
    simp only [mem_ofPred_eq, mem_preimage, mem_singleton_iff, Submodule.finrank_eq_zero]
  rw [e]
  exact h.measurable_finrank (measurableSet_singleton 0)

/-- **The trichotomy of Corollary 7.15 is measurable, case "scalar line"** -/
theorem ZeroRep.measurableSet_eq_span_scalar {L : Lb → Submodule ℝ (ℝ × Q)}
    (h : ZeroRep fun η => (L η : Set (ℝ × Q))) :
    MeasurableSet {η | L η = Submodule.span ℝ {((1 : ℝ), (0 : Q))}} := by
  have hne : ((1 : ℝ), (0 : Q)) ≠ 0 := by simp
  have hrk := finrank_span_singleton (K := ℝ) hne
  have e : {η | L η = Submodule.span ℝ {((1 : ℝ), (0 : Q))}} =
      {η | ((1 : ℝ), (0 : Q)) ∈ L η} \ {η | 2 ≤ Module.finrank ℝ (L η)} := by
    ext η
    simp only [mem_ofPred_eq, Set.mem_sdiff, not_le]
    constructor
    · intro hL
      rw [hL, hrk]
      exact ⟨Submodule.mem_span_singleton_self _, by norm_num⟩
    · rintro ⟨hmem, hle⟩
      refine (Submodule.eq_of_le_of_finrank_le ((Submodule.span_singleton_le_iff_mem _ _).2 hmem)
        ?_).symm
      rw [hrk]
      omega
  rw [e]
  exact (h.measurableSet_mem _).diff (h.measurableSet_le_finrank 2)

/-- **The trichotomy of Corollary 7.15 is measurable, case "line with nonzero projections"** -/
theorem ZeroRep.measurableSet_eq_span_mixed {L : Lb → Submodule ℝ (ℝ × Q)}
    (h : ZeroRep fun η => (L η : Set (ℝ × Q))) :
    MeasurableSet {η | ∃ q : Q, q ≠ 0 ∧ L η = Submodule.span ℝ {((1 : ℝ), q)}} := by
  set S0 : Set (ℝ × Q) := {p | p.1 = 0 ∧ ‖p‖ = 1}
  have e : {η | ∃ q : Q, q ≠ 0 ∧ L η = Submodule.span ℝ {((1 : ℝ), q)}} =
      (((fun η => Module.finrank ℝ (L η)) ⁻¹' {1}) \ {η | ((1 : ℝ), (0 : Q)) ∈ L η}) \
        {η | ((L η : Set (ℝ × Q)) ∩ S0).Nonempty} := by
    ext η
    simp only [mem_ofPred_eq, Set.mem_sdiff, mem_preimage, mem_singleton_iff]
    constructor
    · rintro ⟨q, hq, hL⟩
      have hne : ((1 : ℝ), q) ≠ 0 := by simp
      refine ⟨⟨by rw [hL, finrank_span_singleton hne], fun hmem => ?_⟩, ?_⟩
      · rw [hL, Submodule.mem_span_singleton] at hmem
        obtain ⟨t, ht⟩ := hmem
        have h1 : t = 1 := by simpa using congrArg Prod.fst ht
        have h2 : t • q = 0 := by simpa using congrArg Prod.snd ht
        rw [h1, one_smul] at h2
        exact hq h2
      · rintro ⟨p, hpL, hp1, hpn⟩
        rw [SetLike.mem_coe, hL, Submodule.mem_span_singleton] at hpL
        obtain ⟨t, rfl⟩ := hpL
        have ht : t = 0 := by simpa using hp1
        rw [ht, zero_smul, norm_zero] at hpn
        exact zero_ne_one hpn
    · rintro ⟨⟨hrk, hno⟩, hS⟩
      have hbot : L η ≠ ⊥ := by
        intro hb
        rw [hb, finrank_bot] at hrk
        exact zero_ne_one hrk
      obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
      have hLv : L η = Submodule.span ℝ {v} := by
        refine (Submodule.eq_of_le_of_finrank_le ((Submodule.span_singleton_le_iff_mem _ _).2 hv)
          ?_).symm
        rw [finrank_span_singleton hv0, hrk]
      have hv1 : v.1 ≠ 0 := by
        intro h0
        apply hS
        have hn : ‖v‖ ≠ 0 := norm_ne_zero_iff.2 hv0
        refine ⟨‖v‖⁻¹ • v, (L η).smul_mem _ hv, ?_, ?_⟩
        · simp [h0]
        · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn]
      have hsm : v.1⁻¹ • v = ((1 : ℝ), v.1⁻¹ • v.2) := by
        ext
        · simp [hv1]
        · simp
      refine ⟨v.1⁻¹ • v.2, fun hq => ?_, ?_⟩
      · apply hno
        have := (L η).smul_mem v.1⁻¹ hv
        rwa [hsm, hq] at this
      · rw [hLv, ← hsm, Submodule.span_singleton_smul_eq (IsUnit.mk0 _ (inv_ne_zero hv1))]
  rw [e]
  exact ((h.measurable_finrank (measurableSet_singleton 1)).diff (h.measurableSet_mem _)).diff
    (h.measurableSet_inter_nonempty isCompact_unit_snd)

end Cases

section TestFunctions

variable {X : Type*} [PseudoMetricSpace X]

/-- the test functions `min (1, k · d(x, Uᶜ))`, increasing to the indicator of the open set `U` -/
noncomputable def testFn (U : Set X) (k : ℕ) (x : X) : ℝ≥0∞ :=
  min 1 ((k : ℝ≥0∞) * Metric.infEDist x Uᶜ)

theorem continuous_testFn (U : Set X) (k : ℕ) : Continuous (testFn U k) :=
  continuous_const.min ((ENNReal.continuous_const_mul (ENNReal.natCast_ne_top k)).comp
    Metric.continuous_infEDist)

theorem testFn_le_one (U : Set X) (k : ℕ) (x : X) : testFn U k x ≤ 1 := min_le_left _ _

theorem testFn_le_indicator (U : Set X) (k : ℕ) (x : X) :
    testFn U k x ≤ U.indicator 1 x := by
  by_cases hx : x ∈ U
  · rw [indicator_of_mem hx]
    exact testFn_le_one U k x
  · rw [indicator_of_notMem hx, testFn, Metric.infEDist_zero_of_mem (show x ∈ Uᶜ from hx),
      mul_zero]
    exact min_le_right _ _

theorem monotone_testFn (U : Set X) : Monotone (testFn U) := fun k l hkl x =>
  min_le_min le_rfl (mul_le_mul_left (by exact_mod_cast hkl) _)

theorem iSup_testFn {U : Set X} (hU : IsOpen U) (x : X) :
    ⨆ k, testFn U k x = U.indicator 1 x := by
  refine le_antisymm (iSup_le fun k => testFn_le_indicator U k x) ?_
  by_cases hx : x ∈ U
  · rw [indicator_of_mem hx, Pi.one_apply]
    have hd : 0 < Metric.infEDist x Uᶜ := by
      rw [Metric.infEDist_pos_iff_notMem_closure, hU.isClosed_compl.closure_eq]
      exact fun h => h hx
    obtain ⟨k, hk⟩ : ∃ k : ℕ, 1 ≤ (k : ℝ≥0∞) * Metric.infEDist x Uᶜ := by
      by_cases htop : Metric.infEDist x Uᶜ = ∞
      · exact ⟨1, by rw [htop, Nat.cast_one, one_mul]; exact le_top⟩
      · obtain ⟨k, hk⟩ := ENNReal.exists_nat_gt (ENNReal.inv_ne_top.2 hd.ne')
        refine ⟨k, ?_⟩
        calc (1 : ℝ≥0∞) = (Metric.infEDist x Uᶜ)⁻¹ * Metric.infEDist x Uᶜ :=
              (ENNReal.inv_mul_cancel hd.ne' htop).symm
          _ ≤ (k : ℝ≥0∞) * Metric.infEDist x Uᶜ := mul_le_mul_left hk.le _
    refine le_iSup_of_le k ?_
    rw [testFn, min_eq_left hk]
  · rw [indicator_of_notMem hx]
    exact zero_le

variable [MeasurableSpace X] [BorelSpace X]

theorem lintegral_testFn_tendsto {U : Set X} (hU : IsOpen U) (μ : Measure X) :
    ⨆ k, ∫⁻ x, testFn U k x ∂μ = μ U := by
  rw [← lintegral_iSup (fun k => (continuous_testFn U k).measurable) (monotone_testFn U)]
  simp_rw [iSup_testFn hU]
  exact lintegral_indicator_one hU.measurableSet

/-- a countable `π`-system of bounded open sets generating the Borel sets and covering the
space, with a covering sequence -/
structure TestBasis (X : Type*) [PseudoMetricSpace X] [MeasurableSpace X] where
  /-- the basic sets -/
  S : Set (Set X)
  countable : S.Countable
  isOpen : ∀ U ∈ S, IsOpen U
  isBounded : ∀ U ∈ S, Bornology.IsBounded U
  isPiSystem : IsPiSystem S
  generate : ‹MeasurableSpace X› = MeasurableSpace.generateFrom S
  /-- a covering sequence -/
  B : ℕ → Set X
  B_mem : ∀ n, B n ∈ S
  iUnion_B : ⋃ n, B n = univ

/-- **a countable convergence-determining family**: measures finite on the covering sequence of a
test basis are determined by their integrals of the test functions -/
theorem TestBasis.ext (T : TestBasis X) {μ ν : Measure X} (hμ : ∀ n, μ (T.B n) ≠ ∞)
    (h : ∀ U ∈ T.S, ∀ k, ∫⁻ x, testFn U k x ∂μ = ∫⁻ x, testFn U k x ∂ν) : μ = ν := by
  refine Measure.ext_of_generateFrom_of_iUnion T.S T.B T.generate T.isPiSystem T.iUnion_B
    T.B_mem hμ fun U hU => ?_
  rw [← lintegral_testFn_tendsto (T.isOpen U hU), ← lintegral_testFn_tendsto (T.isOpen U hU)]
  exact iSup_congr fun k => h U hU k

/-- every separable (pseudo)metric space has a test basis -/
theorem TestBasis.nonempty [SecondCountableTopology X] : Nonempty (TestBasis X) := by
  obtain ⟨b₀, hb₀c, -, hb₀⟩ := TopologicalSpace.exists_countable_basis X
  set b : Set (Set X) := {u ∈ b₀ | Bornology.IsBounded u}
  have hbc : b.Countable := hb₀c.mono fun u hu => hu.1
  have hb : TopologicalSpace.IsTopologicalBasis b := by
    refine TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds
      (fun u hu => hb₀.isOpen hu.1) fun a u hau hu => ?_
    obtain ⟨v, hv, hav, hvu⟩ := hb₀.exists_subset_of_mem_open
      (show a ∈ u ∩ Metric.ball a 1 from ⟨hau, Metric.mem_ball_self one_pos⟩)
      (hu.inter Metric.isOpen_ball)
    exact ⟨v, ⟨hv, Metric.isBounded_ball.subset (hvu.trans inter_subset_right)⟩, hav,
      hvu.trans inter_subset_left⟩
  set S : Set (Set X) :=
    insert ∅ ((fun t => ⋂₀ t) '' {t : Set (Set X) | t.Finite ∧ t.Nonempty ∧ t ⊆ b})
  have hbS : b ⊆ S := fun u hu =>
    Or.inr ⟨{u}, ⟨finite_singleton u, singleton_nonempty u, singleton_subset_iff.2 hu⟩,
      sInter_singleton u⟩
  have hSo : ∀ U ∈ S, IsOpen U := by
    rintro U (rfl | ⟨t, ⟨htf, -, htb⟩, rfl⟩)
    · exact isOpen_empty
    · exact htf.isOpen_sInter fun u hu => hb.isOpen (htb hu)
  obtain ⟨B, hB⟩ : ∃ B : ℕ → Set X, insert ∅ b = range B :=
    (hbc.insert ∅).exists_eq_range (insert_nonempty _ _)
  refine ⟨⟨S, ?_, hSo, ?_, ?_, ?_, B, ?_, ?_⟩⟩
  · refine Countable.insert _ (Countable.image ?_ _)
    refine (countable_ofPred_finite_subset hbc).mono fun t ht => ?_
    exact (show t.Finite ∧ t ⊆ b from ⟨ht.1, ht.2.2⟩)
  · rintro U (rfl | ⟨t, ⟨-, ⟨u, hu⟩, htb⟩, rfl⟩)
    · exact Bornology.isBounded_empty
    · exact (htb hu).2.subset (sInter_subset_of_mem hu)
  · rintro U (rfl | ⟨t, ⟨htf, htn, htb⟩, rfl⟩) V (rfl | ⟨t', ⟨htf', htn', htb'⟩, rfl⟩) hne
    · simp at hne
    · simp at hne
    · simp at hne
    · refine Or.inr ⟨t ∪ t', ⟨htf.union htf', htn.mono subset_union_left,
        union_subset htb htb'⟩, sInter_union t t'⟩
  · rw [BorelSpace.measurable_eq (α := X), hb.borel_eq_generateFrom]
    refine le_antisymm (MeasurableSpace.generateFrom_mono hbS)
      (MeasurableSpace.generateFrom_le fun U hU => ?_)
    rw [← hb.borel_eq_generateFrom]
    exact MeasurableSpace.measurableSet_generateFrom (hSo U hU)
  · intro n
    have : B n ∈ insert ∅ b := hB ▸ mem_range_self n
    rcases this with h | h
    · rw [h]; exact mem_insert _ _
    · exact hbS h
  · rw [← sUnion_range, ← hB, sUnion_insert, empty_union, hb.sUnion_eq]

end TestFunctions

section TestValues

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [BorelSpace X]
variable {P : Type*} [TopologicalSpace P]

/-- **local domination**: the measure `θ` is finite on the basic sets, and locally in the
parameter `p` the preimages of a basic set under the maps `act p` lie in one set of finite
measure (so that the test integrals depend continuously on `p`, by dominated convergence) -/
structure LocDom (T : TestBasis X) (act : P → X → X) (θ : Measure X) : Prop where
  fin : ∀ U ∈ T.S, θ U ≠ ∞
  dom : ∀ U ∈ T.S, ∀ p₀ : P, ∃ N ∈ 𝓝 p₀, ∃ A, MeasurableSet A ∧ θ A ≠ ∞ ∧
    ∀ p ∈ N, act p ⁻¹' U ⊆ A

/-- the test value of the translate `(act p)_* θ` on the test function indexed by `i` -/
noncomputable def testVal (T : TestBasis X) (act : P → X → X) (θ : Measure X) (i : T.S × ℕ)
    (p : P) : ℝ :=
  (∫⁻ x, testFn (i.1 : Set X) i.2 (act p x) ∂θ).toReal

/-- the test value of `θ` itself -/
noncomputable def testVal₀ (T : TestBasis X) (θ : Measure X) (i : T.S × ℕ) : ℝ :=
  (∫⁻ x, testFn (i.1 : Set X) i.2 x ∂θ).toReal

omit [MeasurableSpace X] [BorelSpace X] [TopologicalSpace P] in
private theorem testFn_comp_le_indicator {act : P → X → X} {U A : Set X} {p : P}
    (h : act p ⁻¹' U ⊆ A) (k : ℕ) (x : X) : testFn U k (act p x) ≤ A.indicator 1 x := by
  refine (testFn_le_indicator U k (act p x)).trans ?_
  by_cases hx : act p x ∈ U
  · rw [indicator_of_mem hx, indicator_of_mem (h hx)]
    exact le_rfl
  · rw [indicator_of_notMem hx]
    exact zero_le

omit [BorelSpace X] [TopologicalSpace P] in
private theorem lintegral_comp_le {act : P → X → X} {U A : Set X} {p : P} (θ : Measure X)
    (hA : MeasurableSet A) (h : act p ⁻¹' U ⊆ A) (k : ℕ) :
    ∫⁻ x, testFn U k (act p x) ∂θ ≤ θ A := by
  rw [← lintegral_indicator_one hA]
  exact lintegral_mono fun x => testFn_comp_le_indicator h k x

omit [BorelSpace X] in
theorem LocDom.lintegral_ne_top {T : TestBasis X} {act : P → X → X} {θ : Measure X}
    (h : LocDom T act θ) (i : T.S × ℕ) (p : P) :
    ∫⁻ x, testFn (i.1 : Set X) i.2 (act p x) ∂θ ≠ ∞ := by
  obtain ⟨N, hN, A, hA, hθA, hsub⟩ := h.dom i.1 i.1.2 p
  exact ne_top_of_le_ne_top hθA (lintegral_comp_le θ hA (hsub p (mem_of_mem_nhds hN)) i.2)

theorem LocDom.lintegral₀_ne_top {T : TestBasis X} {act : P → X → X} {θ : Measure X}
    (h : LocDom T act θ) (i : T.S × ℕ) : ∫⁻ x, testFn (i.1 : Set X) i.2 x ∂θ ≠ ∞ := by
  refine ne_top_of_le_ne_top (h.fin i.1 i.1.2) ?_
  rw [← lintegral_indicator_one (T.isOpen i.1 i.1.2).measurableSet]
  exact lintegral_mono fun x => testFn_le_indicator _ _ x

/-- the test values are continuous in the parameter (dominated convergence) -/
theorem continuous_testVal [FirstCountableTopology P] {T : TestBasis X} {act : P → X → X}
    (hact : Continuous fun q : P × X => act q.1 q.2) {θ : Measure X} (h : LocDom T act θ)
    (i : T.S × ℕ) : Continuous (testVal T act θ i) := by
  refine continuous_iff_continuousAt.2 fun p₀ => ?_
  obtain ⟨N, hN, A, hA, hθA, hsub⟩ := h.dom i.1 i.1.2 p₀
  have hc : ∀ x, Continuous fun p => testFn (i.1 : Set X) i.2 (act p x) := fun x =>
    (continuous_testFn _ _).comp (hact.comp (continuous_id.prodMk continuous_const))
  have hlim : Tendsto (fun p => ∫⁻ x, testFn (i.1 : Set X) i.2 (act p x) ∂θ) (𝓝 p₀)
      (𝓝 (∫⁻ x, testFn (i.1 : Set X) i.2 (act p₀ x) ∂θ)) := by
    refine tendsto_lintegral_filter_of_dominated_convergence (A.indicator 1)
      (Eventually.of_forall fun p => ((continuous_testFn _ _).comp
        (hact.comp (continuous_const.prodMk continuous_id))).measurable) ?_ ?_
      (ae_of_all _ fun x => (hc x).tendsto p₀)
    · filter_upwards [hN] with p hp
      exact ae_of_all _ fun x => testFn_comp_le_indicator (hsub p hp) i.2 x
    · rw [lintegral_indicator_one hA]
      exact hθA
  exact (ENNReal.tendsto_toReal (h.lintegral_ne_top i p₀)).comp hlim

theorem measurable_testVal {Lb : Type*} [MeasurableSpace Lb] (T : TestBasis X)
    {act : P → X → X} (hact : Continuous fun q : P × X => act q.1 q.2) {θ : Lb → Measure X}
    (hθ : Measurable θ) (i : T.S × ℕ) (p : P) :
    Measurable fun η => testVal T act (θ η) i p :=
  ((Measure.measurable_lintegral ((continuous_testFn _ _).comp
    (hact.comp (continuous_const.prodMk continuous_id))).measurable).comp hθ).ennreal_toReal

theorem measurable_testVal₀ {Lb : Type*} [MeasurableSpace Lb] (T : TestBasis X)
    {θ : Lb → Measure X} (hθ : Measurable θ) (i : T.S × ℕ) :
    Measurable fun η => testVal₀ T (θ η) i :=
  ((Measure.measurable_lintegral (continuous_testFn _ _).measurable).comp hθ).ennreal_toReal

private theorem map_B_ne_top {T : TestBasis X} {act : P → X → X} {θ : Measure X}
    (h : LocDom T act θ) {p : P} (hm : Measurable (act p)) (n : ℕ) :
    θ.map (act p) (T.B n) ≠ ∞ := by
  obtain ⟨N, hN, A, hA, hθA, hsub⟩ := h.dom (T.B n) (T.B_mem n) p
  rw [Measure.map_apply hm (T.isOpen _ (T.B_mem n)).measurableSet]
  exact ne_top_of_le_ne_top hθA (measure_mono (hsub p (mem_of_mem_nhds hN)))

/-- **testing invariance up to a positive scalar, by cross multiplication** -/
theorem preservesRay_iff_testVal {T : TestBasis X} {act : P → X → X} {θ : Measure X}
    (h : LocDom T act θ) {p : P} (hm : Measurable (act p)) :
    PreservesRay θ (act p) ↔ ∀ i j, testVal T act θ i p * testVal₀ T θ j =
      testVal T act θ j p * testVal₀ T θ i := by
  have hmap : ∀ i : T.S × ℕ, ∫⁻ x, testFn (i.1 : Set X) i.2 x ∂(θ.map (act p)) =
      ∫⁻ x, testFn (i.1 : Set X) i.2 (act p x) ∂θ := fun i =>
    lintegral_map (continuous_testFn _ _).measurable hm
  constructor
  · rintro ⟨c, -, -, hc⟩ i j
    have hval : ∀ i, testVal T act θ i p = c.toReal * testVal₀ T θ i := fun i => by
      rw [testVal, testVal₀, ← hmap i, hc, lintegral_smul_measure, smul_eq_mul,
        ENNReal.toReal_mul]
    rw [hval i, hval j]
    ring
  · intro he
    by_cases h0 : ∀ j, testVal₀ T θ j = 0
    · have hθ0 : θ = 0 := by
        refine T.ext (fun n => h.fin _ (T.B_mem n)) fun U hU k => ?_
        have := h0 (⟨U, hU⟩, k)
        rw [testVal₀, ENNReal.toReal_eq_zero_iff] at this
        rw [lintegral_zero_measure]
        exact this.resolve_right (h.lintegral₀_ne_top _)
      subst hθ0
      exact ⟨1, one_ne_zero, ENNReal.one_ne_top, by rw [Measure.map_zero, smul_zero]⟩
    push Not at h0
    obtain ⟨j, hj⟩ := h0
    have hj0 : 0 ≤ testVal₀ T θ j := ENNReal.toReal_nonneg
    have hjpos : 0 < testVal₀ T θ j := lt_of_le_of_ne hj0 (Ne.symm hj)
    set c : ℝ := testVal T act θ j p / testVal₀ T θ j with hcdef
    have hc0 : 0 ≤ c := div_nonneg ENNReal.toReal_nonneg hj0
    have hval : ∀ i, testVal T act θ i p = c * testVal₀ T θ i := fun i => by
      rw [hcdef, div_mul_eq_mul_div, ← he i j, mul_div_assoc, div_self hj, mul_one]
    have heq : θ.map (act p) = ENNReal.ofReal c • θ := by
      refine T.ext (map_B_ne_top h hm) fun U hU k => ?_
      have := hval (⟨U, hU⟩, k)
      rw [testVal, testVal₀] at this
      rw [hmap (⟨U, hU⟩, k), lintegral_smul_measure, smul_eq_mul]
      have h1 := h.lintegral_ne_top (⟨U, hU⟩, k) p
      have h2 := h.lintegral₀_ne_top (⟨U, hU⟩, k)
      refine (ENNReal.toReal_eq_toReal_iff' h1
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top h2)).1 ?_
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hc0]
      exact this
    refine ⟨ENNReal.ofReal c, fun hc => ?_, ENNReal.ofReal_ne_top, heq⟩
    rw [hc, zero_smul, Measure.map_eq_zero_iff hm.aemeasurable] at heq
    apply hj
    rw [testVal₀, heq, lintegral_zero_measure, ENNReal.toReal_zero]

/-- the cross-multiplied test equations of ray preservation -/
noncomputable def crossVal (T : TestBasis X) (act : P → X → X) (θ : Measure X)
    (ij : (T.S × ℕ) × (T.S × ℕ)) (p : P) : ℝ :=
  testVal T act θ ij.1 p * testVal₀ T θ ij.2 - testVal T act θ ij.2 p * testVal₀ T θ ij.1

theorem continuous_crossVal [FirstCountableTopology P] {T : TestBasis X} {act : P → X → X}
    (hact : Continuous fun q : P × X => act q.1 q.2) {θ : Measure X} (h : LocDom T act θ)
    (ij : (T.S × ℕ) × (T.S × ℕ)) : Continuous (crossVal T act θ ij) :=
  ((continuous_testVal hact h ij.1).mul continuous_const).sub
    ((continuous_testVal hact h ij.2).mul continuous_const)

theorem measurable_crossVal {Lb : Type*} [MeasurableSpace Lb] (T : TestBasis X)
    {act : P → X → X} (hact : Continuous fun q : P × X => act q.1 q.2) {θ : Lb → Measure X}
    (hθ : Measurable θ) (ij : (T.S × ℕ) × (T.S × ℕ)) (p : P) :
    Measurable fun η => crossVal T act (θ η) ij p :=
  ((measurable_testVal T hact hθ ij.1 p).mul (measurable_testVal₀ T hθ ij.2)).sub
    ((measurable_testVal T hact hθ ij.2 p).mul (measurable_testVal₀ T hθ ij.1))

theorem preservesRay_iff_crossVal {T : TestBasis X} {act : P → X → X} {θ : Measure X}
    (h : LocDom T act θ) {p : P} (hm : Measurable (act p)) :
    PreservesRay θ (act p) ↔ ∀ ij, crossVal T act θ ij p = 0 := by
  rw [preservesRay_iff_testVal h hm]
  simp only [crossVal, sub_eq_zero]
  exact ⟨fun h ij => h ij.1 ij.2, fun h i j => h (i, j)⟩

end TestValues

section Action

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [BorelSpace X]
variable {K : Type*} [AddGroup K] [TopologicalSpace K] [AddAction K X] [ContinuousVAdd K X]

private theorem measurable_const_vadd' (a : K) : Measurable fun x : X => a +ᵥ x :=
  (continuous_const_vadd a).measurable

variable (K) in
/-- the closed group of translations preserving the ray of `θ`: "the closed subgroup of
translations of `W⁺/W` preserving the centered measure `θ_x` up to a positive scalar"
(Definition 7.12) -/
def rayStab (θ : Measure X) : AddSubgroup K where
  carrier := {w | PreservesRay θ (fun x => w +ᵥ x)}
  zero_mem' := by
    change PreservesRay θ (fun x => (0 : K) +ᵥ x)
    simp only [zero_vadd]
    exact preservesRay_id θ
  add_mem' := by
    intro a b ha hb
    change PreservesRay θ (fun x => (a + b) +ᵥ x)
    simp only [add_vadd]
    exact PreservesRay.comp ha hb (measurable_const_vadd' a) (measurable_const_vadd' b)
  neg_mem' := by
    intro a ha
    exact PreservesRay.of_leftInverse ha (measurable_const_vadd' a) (measurable_const_vadd' (-a))
      fun x => neg_vadd_vadd a x

theorem mem_rayStab {θ : Measure X} {w : K} :
    w ∈ rayStab K θ ↔ PreservesRay θ (fun x => w +ᵥ x) := Iff.rfl

/-- the two kinds of measures treated: finite measures (the labels, which are probability
measures), and measures finite on compact sets on a proper space (the centered measures
`θ_x` on `W⁺/W`) -/
def Testable (θ : Measure X) : Prop :=
  IsFiniteMeasure θ ∨ (ProperSpace X ∧ IsFiniteMeasureOnCompacts θ)

omit [BorelSpace X] in
/-- finite measures are locally dominated for any family of maps -/
theorem locDom_of_isFiniteMeasure {P : Type*} [TopologicalSpace P] (T : TestBasis X)
    (act : P → X → X) (θ : Measure X) [IsFiniteMeasure θ] : LocDom T act θ :=
  ⟨fun _ _ => measure_ne_top _ _, fun _ _ _ => ⟨univ, univ_mem, univ, MeasurableSet.univ,
    measure_ne_top _ _, fun _ _ => subset_univ _⟩⟩

/-- measures finite on compact sets of a proper space are locally dominated for translations by
a locally compact group -/
theorem locDom_vadd_of_proper [ProperSpace X] [IsTopologicalAddGroup K] [LocallyCompactSpace K]
    (T : TestBasis X) (θ : Measure X) [IsFiniteMeasureOnCompacts θ] :
    LocDom T (fun (w : K) (x : X) => w +ᵥ x) θ := by
  have hclC : ∀ U ∈ T.S, IsCompact (closure U) := fun U hU =>
    Metric.isCompact_of_isClosed_isBounded isClosed_closure (T.isBounded U hU).closure
  refine ⟨fun U hU => ne_top_of_le_ne_top (hclC U hU).measure_lt_top.ne
    (measure_mono subset_closure), fun U hU w₀ => ?_⟩
  obtain ⟨N, hNc, hN⟩ := exists_compact_mem_nhds w₀
  set A := closure ((fun q : K × X => -q.1 +ᵥ q.2) '' (N ×ˢ closure U))
  have hAc : IsCompact A :=
    ((hNc.prod (hclC U hU)).image (continuous_vadd.comp
      (continuous_fst.neg.prodMk continuous_snd))).closure
  refine ⟨N, hN, A, isClosed_closure.measurableSet, hAc.measure_lt_top.ne, fun w hw x hx => ?_⟩
  refine subset_closure ⟨(w, w +ᵥ x), ⟨hw, subset_closure hx⟩, ?_⟩
  exact neg_vadd_vadd w x

theorem Testable.locDom [IsTopologicalAddGroup K] [LocallyCompactSpace K] (T : TestBasis X)
    {θ : Measure X} (h : Testable θ) : LocDom T (fun (w : K) (x : X) => w +ᵥ x) θ := by
  rcases h with h | ⟨h1, h2⟩
  · exact locDom_of_isFiniteMeasure T _ θ
  · exact locDom_vadd_of_proper T θ

variable [IsTopologicalAddGroup K] [LocallyCompactSpace K] [FirstCountableTopology K]
  [SecondCountableTopology X]
variable {Lb : Type*} [MeasurableSpace Lb]

/-- **the ray stabilizer is cut out by countably many test equations** ("cross multiplication on
a countable determining family") -/
theorem zeroRep_rayStab {θ : Lb → Measure X} (hθ : Measurable θ) (hT : ∀ η, Testable (θ η)) :
    ZeroRep fun η => (rayStab K (θ η) : Set K) := by
  obtain ⟨T⟩ := TestBasis.nonempty (X := X)
  have := T.countable.to_subtype
  exact ZeroRep.of_countable (ι := (T.S × ℕ) × (T.S × ℕ))
    (fun ij η w => crossVal T (fun (w : K) (x : X) => w +ᵥ x) (θ η) ij w)
    (fun ij η => continuous_crossVal continuous_vadd ((hT η).locDom T) ij)
    (fun ij w => measurable_crossVal T continuous_vadd hθ ij w)
    fun η w => preservesRay_iff_crossVal ((hT η).locDom T) (measurable_const_vadd' w)

end Action

section Main

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X]
variable {Lb : Type*} [MeasurableSpace Lb]

section General

variable {K : Type*} [AddGroup K] [TopologicalSpace K] [IsTopologicalAddGroup K]
  [LocallyCompactSpace K] [SecondCountableTopology K] [AddAction K X] [ContinuousVAdd K X]

/-- **the ray stabilizer is closed** -/
theorem isClosed_rayStab {θ : Measure X} (h : Testable θ) : IsClosed (rayStab K θ : Set K) :=
  (zeroRep_rayStab (Lb := Unit) (θ := fun _ => θ) measurable_const fun _ => h).isClosed ()

variable [T2Space K]

/-- **the ray stabilizer is measurable in the label** (Effros form) -/
theorem measurableSet_rayStab_inter_nonempty {θ : Lb → Measure X} (hθ : Measurable θ)
    (hT : ∀ η, Testable (θ η)) {C : Set K} (hC : IsCompact C) :
    MeasurableSet {η | ((rayStab K (θ η) : Set K) ∩ C).Nonempty} :=
  (zeroRep_rayStab hθ hT).measurableSet_inter_nonempty hC

end General

section Trich

variable {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]
  [AddAction (ℝ × Q) X] [ContinuousVAdd (ℝ × Q) X]

/-- **the three cases of the trichotomy (Corollary 7.15) are measurable in the label**: for the
ray stabilizer `J` in `ℝ × Q` of a measurable family of measures, the sets where `lineal J` is
zero (discrete case), the scalar line (scalar case), or a line `ℝ (1, q)` with `q ≠ 0` (mixed
case), are measurable -/
theorem measurableSet_trichotomy_cases {θ : Lb → Measure X} (hθ : Measurable θ)
    (hT : ∀ η, Testable (θ η)) :
    MeasurableSet {η | lineal (rayStab (ℝ × Q) (θ η)) = ⊥} ∧
    MeasurableSet {η | lineal (rayStab (ℝ × Q) (θ η)) =
      Submodule.span ℝ {((1 : ℝ), (0 : Q))}} ∧
    MeasurableSet {η | ∃ q : Q, q ≠ 0 ∧
      lineal (rayStab (ℝ × Q) (θ η)) = Submodule.span ℝ {((1 : ℝ), q)}} :=
  have h := (zeroRep_rayStab hθ hT).lineal
  ⟨h.measurableSet_eq_bot, h.measurableSet_eq_span_scalar, h.measurableSet_eq_span_mixed⟩

end Trich

end Main

section Centered

/-- for translations of a vector space on itself, `rayStab` is the set studied in
`Sec07_Leaves/TranslationInvariant.lean` -/
theorem mem_rayStab_self {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    {θ : Measure E} {w : E} :
    w ∈ rayStab E θ ↔ ∃ c : ℝ≥0∞, c ≠ 0 ∧ c ≠ ∞ ∧ θ.map (fun x => x + w) = c • θ := by
  rw [mem_rayStab]
  have e : (fun x : E => w +ᵥ x) = fun x => x + w := funext fun x => by
    rw [vadd_eq_add, add_comm]
  rw [e]
  rfl

variable {Lb : Type*} [MeasurableSpace Lb]
variable {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]
  [MeasurableSpace Q] [BorelSpace Q]

/-- **the group `J_x` and its trichotomy are measurable** (Definition 7.12: "The group `J_x` is
measurable"): for a measurable family `x ↦ θ_x` of measures on `W⁺/W = ℝ × Q`, finite on compact
sets, the ray stabilizers under translation have Effros-measurable graphs, and the three cases
of Corollary 7.15 are measurable sets of `x` -/
theorem measurable_rayStab_translations {θ : Lb → Measure (ℝ × Q)} (hθ : Measurable θ)
    (hfin : ∀ x, IsFiniteMeasureOnCompacts (θ x)) :
    (∀ C : Set (ℝ × Q), IsCompact C →
      MeasurableSet {x | ((rayStab (ℝ × Q) (θ x) : Set (ℝ × Q)) ∩ C).Nonempty}) ∧
    MeasurableSet {x | lineal (rayStab (ℝ × Q) (θ x)) = ⊥} ∧
    MeasurableSet {x | lineal (rayStab (ℝ × Q) (θ x)) =
      Submodule.span ℝ {((1 : ℝ), (0 : Q))}} ∧
    MeasurableSet {x | ∃ q : Q, q ≠ 0 ∧
      lineal (rayStab (ℝ × Q) (θ x)) = Submodule.span ℝ {((1 : ℝ), q)}} := by
  have hT : ∀ x, Testable (θ x) := fun x => Or.inr ⟨inferInstance, hfin x⟩
  exact ⟨fun C hC => measurableSet_rayStab_inter_nonempty hθ hT hC,
    measurableSet_trichotomy_cases hθ hT⟩

end Centered

section Algebra

variable {Lb : Type*} [MeasurableSpace Lb]
variable {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]
  [MeasurableSpace Q] [BorelSpace Q]

/-- the parameters of the elements of the group `𝒢` -/
abbrev GPar (Q : Type*) [NormedAddCommGroup Q] := {p : ℝ × ℝ × ℝ × Q // p.2.1 ≠ 0}

end Algebra

end LabelMeas

end RationalBilliards
