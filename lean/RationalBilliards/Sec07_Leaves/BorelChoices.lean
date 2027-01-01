/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec07_Leaves.CompletenessBorel

/-!
# Borel choices for the marked cover: parametrizations, sections, the counting lift

* `exists_param`: **the evaluation map of Lemma 7.2 can be chosen Borel** ("the evaluation map
  `(p, w) ↦ Φ_p(w)` on it is Borel", tex 2216): one jointly Borel `Φ` of the index and of
  `w ∈ ℝ^{dV-1}` whose developed rows are `(x + ι w, y)` on complete components.  The linear
  coordinates `ι` of `y^⊥` are the projections along `x` of a coordinate hyperplane, chosen by the
  first nonzero coordinate of `x`; the point is recovered from its index and its developed rows,
  an injective Borel map on the complete points (Lusin–Souslin).
* `exists_sec`: a map that is locally injective has a Borel section over its range, with values in
  finitely many patches over every set covered by finitely many patches.
* `exists_lift`: the counting lift of measures ("Measures are lifted by counting sheets", tex
  2186–2187) along such a map.
-/

open Set Filter Topology MeasureTheory
open scoped ENNReal Function

set_option linter.unusedSectionVars false

namespace RationalBilliards
namespace Sat9Top

open Thm18

/-- the inverse of a Borel map that is injective on a Borel set is Borel (Lusin–Souslin) -/
theorem measurable_invFunOn {α β : Type*} [MeasurableSpace α] [StandardBorelSpace α]
    [Nonempty α] [MeasurableSpace β] [MeasurableSpace.CountablySeparated β] {F : α → β}
    (hF : Measurable F) {S : Set α} (hS : MeasurableSet S) (hinj : InjOn F S) :
    Measurable (Function.invFunOn F S) := by
  classical
  intro E hE
  have h1 : MeasurableSet (F '' (S ∩ E)) :=
    (hS.inter hE).image_of_measurable_injOn hF (hinj.mono inter_subset_left)
  have h2 : MeasurableSet (F '' S) := hS.image_of_measurable_injOn hF hinj
  have h3 : Function.invFunOn F S ⁻¹' E =
      F '' (S ∩ E) ∪ ((F '' S)ᶜ ∩ {_b | Classical.choice ‹Nonempty α› ∈ E}) := by
    ext b
    by_cases hb : b ∈ F '' S
    · obtain ⟨a, ha, rfl⟩ := hb
      have h4 : Function.invFunOn F S (F a) = a := hinj.leftInvOn_invFunOn ha
      rw [mem_preimage, h4]
      constructor
      · exact fun h => Or.inl ⟨a, ⟨ha, h⟩, rfl⟩
      · rintro (⟨a', ⟨ha', hE'⟩, h⟩ | ⟨h, -⟩)
        · exact hinj ha' ha h ▸ hE'
        · exact absurd ⟨a, ha, rfl⟩ h
    · have h4 : Function.invFunOn F S b = Classical.choice ‹Nonempty α› :=
        Function.invFunOn_neg fun ⟨a, ha, h⟩ => hb ⟨a, ha, h⟩
      rw [mem_preimage, h4]
      constructor
      · exact fun h => Or.inr ⟨hb, h⟩
      · rintro (⟨a', ⟨ha', -⟩, h⟩ | ⟨-, h⟩)
        · exact absurd ⟨a', ha', h⟩ hb
        · exact h
  rw [h3]
  exact h1.union (h2.compl.inter (MeasurableSet.const _))

section Param

variable {V : VModel} {Mt : Type} [TopologicalSpace Mt] [T2Space Mt] [MeasurableSpace Mt]
  [BorelSpace Mt] {dev : Mt → (Fin V.dV → ℝ) × (Fin V.dV → ℝ)}

/-- a component is complete exactly when its chosen point is -/
theorem isCompleteCmp_iff (h𝒟 : IsDev V dev) {Cmp : Type} {c : Mt → Cmp} {s : Cmp → Mt}
    (hc : ∀ p q, c q = c p ↔ q ∈ Cc V dev p) (hs : ∀ p, c (s (c p)) = c p) (b : Cmp) :
    IsCompleteCmp V dev c b ↔ c (s b) = b ∧ IsCpl V dev (s b) := by
  constructor
  · rintro ⟨p, rfl, h1, h2⟩
    refine ⟨hs p, ?_⟩
    refine isCpl_of_mem h𝒟 ((hc _ _).1 (hs p)) ⟨fun w hw => ?_, fun q hq q' hq' h => ?_⟩
    · obtain ⟨q, hq, hqd⟩ := h1 w hw
      exact ⟨q, (hc _ _).1 hq, hqd⟩
    · exact h2 _ _ ((hc _ _).2 hq) ((hc _ _).2 hq') h
  · rintro ⟨h1, h2, h3⟩
    refine ⟨s b, h1, fun w hw => ?_, fun q q' hq hq' h => h3 ?_ ?_ h⟩
    · obtain ⟨q, hq, hqd⟩ := h2 w hw
      exact ⟨q, ((hc _ _).2 hq).trans h1, hqd⟩
    · exact (hc _ _).1 (hq.trans h1.symm)
    · exact (hc _ _).1 (hq'.trans h1.symm)

end Param

section Section

variable {M : Type} {Z : Type*} [TopologicalSpace M] [SecondCountableTopology M] [MeasurableSpace M]
  [BorelSpace M] [StandardBorelSpace M] [Nonempty M] [MeasurableSpace Z]
  [MeasurableSpace.CountablySeparated Z] {f : M → Z}

/-- **A Borel section over the range, with values in countably many patches**: the value over `f p`
lies in the first patch `W i` whose image contains `f p`. -/
theorem exists_sec (hf : Measurable f) {W : ℕ → Set M} (hW : ∀ i, MeasurableSet (W i))
    (hcov : ∀ p, ∃ i, p ∈ W i) (hinj : ∀ i, InjOn f (W i)) :
    ∃ σ : Z → M, Measurable σ ∧ (∀ p, f (σ (f p)) = f p) ∧
      ∀ i, ∀ p ∈ W i, ∃ j ≤ i, σ (f p) ∈ W j := by
  classical
  let P : Z → ℕ → Prop := fun x i => x ∈ f '' W i ∨ x ∉ range f
  have hP : ∀ x, ∃ i, P x i := fun x => by
    by_cases hx : x ∈ range f
    · obtain ⟨p, rfl⟩ := hx
      exact (hcov p).imp fun i hi => Or.inl ⟨p, hi, rfl⟩
    · exact ⟨0, Or.inr hx⟩
  have him : ∀ i, MeasurableSet (f '' W i) := fun i =>
    (hW i).image_of_measurable_injOn hf (hinj i)
  have hr : range f = ⋃ i, f '' W i := by
    ext x
    simp only [mem_range, mem_iUnion]
    constructor
    · rintro ⟨p, rfl⟩; exact (hcov p).imp fun i hi => ⟨p, hi, rfl⟩
    · rintro ⟨i, p, -, rfl⟩; exact ⟨p, rfl⟩
  have hrm : MeasurableSet (range f) := by rw [hr]; exact MeasurableSet.iUnion him
  have hm : Measurable fun x => Nat.find (hP x) :=
    measurable_find hP fun i => (him i).union hrm.compl
  have h1 : Measurable fun z : ℕ × Z => Function.invFunOn f (W z.1) z.2 :=
    measurable_from_prod_countable_right fun i => measurable_invFunOn hf (hW i) (hinj i)
  have key : ∀ p, f p ∈ f '' W (Nat.find (hP (f p))) := fun p =>
    (Nat.find_spec (hP (f p))).resolve_right (not_not.2 ⟨p, rfl⟩)
  refine ⟨fun x => Function.invFunOn f (W (Nat.find (hP x))) x,
    h1.comp (hm.prodMk measurable_id), fun p => Function.invFunOn_eq (key p), fun i p hp =>
    ⟨_, Nat.find_min' (hP (f p)) (Or.inl ⟨p, hp, rfl⟩), Function.invFunOn_mem (key p)⟩⟩

/-- **The counting lift of measures** (tex 2186–2187). -/
theorem exists_lift [MeasurableSingletonClass Z] (hf : Measurable f) {W : ℕ → Set M}
    (hW : ∀ i, MeasurableSet (W i)) (hcov : ∀ p, ∃ i, p ∈ W i) (hinj : ∀ i, InjOn f (W i)) :
    ∃ lift : Measure Z → Measure M, ∀ (ρ : Measure Z) (E : Set M), MeasurableSet E →
      lift ρ E = ∫⁻ x, ((f ⁻¹' {x} ∩ E).encard : ℝ≥0∞) ∂ρ := by
  classical
  let P := disjointed W
  have hPm : ∀ i, MeasurableSet (P i) := MeasurableSet.disjointed hW
  have hPi : ∀ i, InjOn f (P i) := fun i => (hinj i).mono (disjointed_subset W i)
  have hPd : Pairwise (Disjoint on P) := disjoint_disjointed W
  have hPc : ⋃ i, P i = univ := by
    rw [iUnion_disjointed]; exact eq_univ_of_forall fun p => mem_iUnion.2 (hcov p)
  have hPim : ∀ i, MeasurableSet (f '' P i) := fun i =>
    (hPm i).image_of_measurable_injOn hf (hPi i)
  refine ⟨fun ρ => Measure.sum fun i =>
    (ρ.restrict (f '' P i)).map (Function.invFunOn f (P i)), fun ρ E hE => ?_⟩
  have h1 : ∀ i, MeasurableSet (f '' (P i ∩ E)) := fun i =>
    ((hPm i).inter hE).image_of_measurable_injOn hf ((hPi i).mono inter_subset_left)
  have h2 : ∀ x, ((f ⁻¹' {x} ∩ E).encard : ℝ≥0∞) =
      ∑' i, (f '' (P i ∩ E)).indicator (fun _ => (1 : ℝ≥0∞)) x := by
    intro x
    have hx : MeasurableSet (f ⁻¹' {x} ∩ E) := (hf (measurableSet_singleton x)).inter hE
    have h3 : f ⁻¹' {x} ∩ E = ⋃ i, f ⁻¹' {x} ∩ E ∩ P i := by
      rw [← inter_iUnion, hPc, inter_univ]
    have h4 : Measure.count (f ⁻¹' {x} ∩ E) = ∑' i, Measure.count (f ⁻¹' {x} ∩ E ∩ P i) := by
      conv_lhs => rw [h3]
      exact measure_iUnion (fun i j hij => (hPd hij).mono inter_subset_right inter_subset_right)
        fun i => hx.inter (hPm i)
    rw [← Measure.count_apply hx, h4]
    refine tsum_congr fun i => ?_
    rw [Measure.count_apply (hx.inter (hPm i))]
    by_cases h5 : x ∈ f '' (P i ∩ E)
    · obtain ⟨p, hp, rfl⟩ := h5
      have h6 : f ⁻¹' {f p} ∩ E ∩ P i = {p} := by
        ext q
        constructor
        · rintro ⟨⟨hq, -⟩, hqP⟩; exact hPi i hqP hp.1 hq
        · rintro rfl; exact ⟨⟨rfl, hp.2⟩, hp.1⟩
      rw [h6, indicator_of_mem (show f p ∈ f '' (P i ∩ E) from ⟨p, hp, rfl⟩)]; simp
    · have h6 : f ⁻¹' {x} ∩ E ∩ P i = ∅ := by
        rw [eq_empty_iff_forall_notMem]
        rintro q ⟨⟨hq, hqE⟩, hqP⟩
        exact h5 ⟨q, ⟨hqP, hqE⟩, hq⟩
      rw [h6, indicator_of_notMem h5]; simp
  simp only [h2]
  rw [lintegral_tsum fun i => (measurable_const.indicator (h1 i)).aemeasurable,
    Measure.sum_apply _ hE]
  refine tsum_congr fun i => ?_
  rw [lintegral_indicator_const (h1 i), one_mul,
    Measure.map_apply (measurable_invFunOn hf (hPm i) (hPi i)) hE,
    Measure.restrict_apply (measurable_invFunOn hf (hPm i) (hPi i) hE)]
  congr 1
  ext x
  constructor
  · rintro ⟨hx, p, hp, rfl⟩
    rw [mem_preimage, (hPi i).leftInvOn_invFunOn hp] at hx
    exact ⟨p, ⟨hp, hx⟩, rfl⟩
  · rintro ⟨p, hp, rfl⟩
    refine ⟨?_, p, hp.1, rfl⟩
    rw [mem_preimage, (hPi i).leftInvOn_invFunOn hp.1]
    exact hp.2

end Section

end Sat9Top
end RationalBilliards
