/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec04_Walks.WalkDefs
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Section 4.2: basic facts about the walk driven by independent steps

This file collects the elementary facts about the walk of `WalkDefs`, in particular its Markov
property in a form that can be combined with Fubini's theorem.

The steps are a sequence `s : ℕ → S` distributed according to the product measure
`Measure.infinitePi fun _ => σ`.  The Markov property at time `j` is the statement that the
steps before time `j` and the steps from time `j` on are independent and that the latter are
again distributed according to the product measure.  We express it with the map
`splice j s s'`, the sequence that follows `s` for the first `j` steps and `s'` afterwards:

* `map_splice_infinitePi`: the image of the product of two copies of the product measure
  under `splice j` is the product measure (checked on boxes with `Measure.eq_infinitePi`);
* `map_consSeq_infinitePi`: the same for the map that puts one step in front;
* `walk_splice_le`, `walk_splice_add`: the walk driven by `splice j s s'` follows `s` up to
  time `j` and then is the walk driven by `s'` started at the position at time `j`;
* `WalkSetup.lintegral_law_splice`, `WalkSetup.integral_law_splice`: a function of the steps
  and the starting point is integrated by integrating first over the steps after time `j`.

We also record measurability of the walk and of its additive functional, the bounds
`|walkSum| ≤ N * Cφ`, `|D₁| ≤ Cφ`, continuity of `D₁` and the Feller property.
-/

open MeasureTheory
open scoped ENNReal

namespace RationalBilliards

/-! ### Splicing sequences -/

section Splice

variable {S : Type*}

/-- The sequence that follows `s` for the first `j` steps and `s'` afterwards. -/
def splice (j : ℕ) (s s' : ℕ → S) : ℕ → S := fun n => if n < j then s n else s' (n - j)

lemma splice_apply_lt {j n : ℕ} (h : n < j) (s s' : ℕ → S) : splice j s s' n = s n := by
  simp [splice, h]

lemma splice_apply_ge {j n : ℕ} (h : j ≤ n) (s s' : ℕ → S) :
    splice j s s' n = s' (n - j) := by
  simp [splice, Nat.not_lt.2 h]

@[simp]
lemma splice_apply_add (j m : ℕ) (s s' : ℕ → S) : splice j s s' (j + m) = s' m := by
  rw [splice_apply_ge (Nat.le_add_right j m), Nat.add_sub_cancel_left]

@[simp]
lemma splice_zero (s s' : ℕ → S) : splice 0 s s' = s' := by
  funext n
  simp [splice]

/-- The sequence with `a` put in front. -/
def consSeq (a : S) (s : ℕ → S) : ℕ → S := fun n => Nat.casesOn n a s

@[simp]
lemma consSeq_zero (a : S) (s : ℕ → S) : consSeq a s 0 = a := rfl

@[simp]
lemma consSeq_succ (a : S) (s : ℕ → S) (n : ℕ) : consSeq a s (n + 1) = s n := rfl

lemma consSeq_eq_splice (a : S) (s : ℕ → S) : consSeq a s = splice 1 (fun _ => a) s := by
  funext n
  cases n with
  | zero => simp [splice]
  | succ n => simp [splice]

/-- The preimage of a box under `splice j` is a product of two boxes. -/
private lemma splice_preimage_pi (j : ℕ) (s : Finset ℕ) (t : ℕ → Set S) :
    (fun p : (ℕ → S) × (ℕ → S) => splice j p.1 p.2) ⁻¹' Set.pi s t =
      Set.pi (s.filter (· < j)) t ×ˢ
        Set.pi ((s.filter (¬ · < j)).image (· - j)) (fun i => t (i + j)) := by
  ext ⟨x, y⟩
  simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, Set.mem_prod, Finset.mem_filter,
    Finset.mem_image]
  constructor
  · intro h
    refine ⟨fun n hn => ?_, ?_⟩
    · have := h n hn.1
      rwa [splice_apply_lt hn.2] at this
    · rintro i ⟨n, ⟨hns, hnj⟩, rfl⟩
      have hjn : j ≤ n := Nat.not_lt.1 hnj
      have := h n hns
      rwa [splice_apply_ge hjn, ← Nat.sub_add_cancel hjn, Nat.add_sub_cancel] at this
  · rintro ⟨h1, h2⟩ n hn
    by_cases hnj : n < j
    · rw [splice_apply_lt hnj]
      exact h1 n ⟨hn, hnj⟩
    · have hjn : j ≤ n := Nat.not_lt.1 hnj
      have := h2 (n - j) ⟨n, ⟨hn, hnj⟩, rfl⟩
      rw [splice_apply_ge hjn]
      rwa [Nat.sub_add_cancel hjn] at this

variable [MeasurableSpace S]

lemma measurable_splice (j : ℕ) :
    Measurable fun p : (ℕ → S) × (ℕ → S) => splice j p.1 p.2 := by
  refine measurable_pi_iff.2 fun n => ?_
  by_cases h : n < j
  · simp only [splice, h, ↓reduceIte]
    exact (measurable_pi_apply n).comp measurable_fst
  · simp only [splice, h, ↓reduceIte]
    exact (measurable_pi_apply (n - j)).comp measurable_snd

lemma measurable_consSeq : Measurable fun p : S × (ℕ → S) => consSeq p.1 p.2 := by
  refine measurable_pi_iff.2 fun n => ?_
  cases n with
  | zero => exact measurable_fst
  | succ n => exact (measurable_pi_apply n).comp measurable_snd

/-- **Markov property, measure form**: splicing two independent i.i.d. sequences gives an
i.i.d. sequence. -/
theorem map_splice_infinitePi (σ : Measure S) [IsProbabilityMeasure σ] (j : ℕ) :
    ((Measure.infinitePi fun _ : ℕ => σ).prod (Measure.infinitePi fun _ : ℕ => σ)).map
      (fun p : (ℕ → S) × (ℕ → S) => splice j p.1 p.2) = Measure.infinitePi fun _ : ℕ => σ := by
  refine Measure.eq_infinitePi (fun _ : ℕ => σ) fun s t ht => ?_
  rw [Measure.map_apply (measurable_splice j) (MeasurableSet.pi s.countable_toSet ht),
    splice_preimage_pi, Measure.prod_prod,
    Measure.infinitePi_pi _ (fun i hi => ht i (Finset.mem_filter.1 hi).1),
    Measure.infinitePi_pi]
  · rw [Finset.prod_image]
    · rw [← Finset.prod_filter_mul_prod_filter_not s (· < j) (fun i => σ (t i))]
      congr 1
      refine Finset.prod_congr rfl fun n hn => ?_
      rw [Nat.sub_add_cancel (Nat.not_lt.1 (Finset.mem_filter.1 hn).2)]
    · intro a ha b hb hab
      have ha' : j ≤ a := Nat.not_lt.1 (Finset.mem_filter.1 ha).2
      have hb' : j ≤ b := Nat.not_lt.1 (Finset.mem_filter.1 hb).2
      simp only at hab
      omega
  · intro i hi
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.1 hi
    have hn' := Finset.mem_filter.1 hn
    rw [Nat.sub_add_cancel (Nat.not_lt.1 hn'.2)]
    exact ht n hn'.1

/-- **Markov property, one step**: putting an independent step in front of an i.i.d. sequence
gives an i.i.d. sequence. -/
theorem map_consSeq_infinitePi (σ : Measure S) [IsProbabilityMeasure σ] :
    (σ.prod (Measure.infinitePi fun _ : ℕ => σ)).map (fun p : S × (ℕ → S) => consSeq p.1 p.2) =
      Measure.infinitePi fun _ : ℕ => σ := by
  have h0 : (Measure.infinitePi fun _ : ℕ => σ).map (fun s : ℕ → S => s 0) = σ :=
    Measure.infinitePi_map_eval (fun _ : ℕ => σ) 0
  have h1 : ((Measure.infinitePi fun _ : ℕ => σ).prod (Measure.infinitePi fun _ : ℕ => σ)).map
      (Prod.map (fun s : ℕ → S => s 0) id) = σ.prod (Measure.infinitePi fun _ : ℕ => σ) := by
    rw [← Measure.map_prod_map _ _ (measurable_pi_apply 0) measurable_id, h0, Measure.map_id]
  calc (σ.prod (Measure.infinitePi fun _ : ℕ => σ)).map (fun p : S × (ℕ → S) => consSeq p.1 p.2)
      = (((Measure.infinitePi fun _ : ℕ => σ).prod (Measure.infinitePi fun _ : ℕ => σ)).map
          (Prod.map (fun s : ℕ → S => s 0) id)).map
            (fun p : S × (ℕ → S) => consSeq p.1 p.2) := by rw [h1]
    _ = ((Measure.infinitePi fun _ : ℕ => σ).prod (Measure.infinitePi fun _ : ℕ => σ)).map
          ((fun p : S × (ℕ → S) => consSeq p.1 p.2) ∘ Prod.map (fun s : ℕ → S => s 0) id) :=
        Measure.map_map measurable_consSeq ((measurable_pi_apply 0).prodMap measurable_id)
    _ = ((Measure.infinitePi fun _ : ℕ => σ).prod (Measure.infinitePi fun _ : ℕ => σ)).map
          (fun p : (ℕ → S) × (ℕ → S) => splice 1 p.1 p.2) := by
        congr 1
        funext p
        simp only [Function.comp_apply, Prod.map_fst, Prod.map_snd, id_eq, consSeq_eq_splice]
        funext n
        by_cases hn : n < 1
        · rw [splice_apply_lt hn, splice_apply_lt hn, Nat.lt_one_iff.1 hn]
        · rw [splice_apply_ge (Nat.not_lt.1 hn), splice_apply_ge (Nat.not_lt.1 hn)]
    _ = Measure.infinitePi fun _ : ℕ => σ := map_splice_infinitePi σ 1

end Splice

/-! ### The walk depends only on the past -/

section Walk

variable {Z S : Type*}

@[simp]
lemma walk_zero (T : S → Z → Z) (s : ℕ → S) (z : Z) : walk T 0 s z = z := rfl

lemma walk_succ (T : S → Z → Z) (j : ℕ) (s : ℕ → S) (z : Z) :
    walk T (j + 1) s z = T (s j) (walk T j s z) := rfl

/-- The walk depends only on the steps before the current time. -/
lemma walk_congr (T : S → Z → Z) (j : ℕ) {s s' : ℕ → S} (h : ∀ i < j, s i = s' i) (z : Z) :
    walk T j s z = walk T j s' z := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [walk_succ, walk_succ, h j (Nat.lt_succ_self j),
      ih fun i hi => h i (Nat.lt_succ_of_lt hi)]

lemma walk_splice_le (T : S → Z → Z) {i j : ℕ} (hij : i ≤ j) (s s' : ℕ → S) (z : Z) :
    walk T i (splice j s s') z = walk T i s z :=
  walk_congr T i (fun _ hk => splice_apply_lt (lt_of_lt_of_le hk hij) s s') z

lemma walk_splice_add (T : S → Z → Z) (j m : ℕ) (s s' : ℕ → S) (z : Z) :
    walk T (j + m) (splice j s s') z = walk T m s' (walk T j s z) := by
  induction m with
  | zero => exact walk_splice_le T le_rfl s s' z
  | succ m ih => rw [← Nat.add_assoc, walk_succ, walk_succ, ih, splice_apply_add]

@[simp]
lemma walkSum_zero (T : S → Z → Z) (φ : S → Z → ℝ) (s : ℕ → S) (z : Z) :
    walkSum T φ 0 s z = 0 := by
  simp [walkSum]

lemma walkSum_succ (T : S → Z → Z) (φ : S → Z → ℝ) (N : ℕ) (s : ℕ → S) (z : Z) :
    walkSum T φ (N + 1) s z = walkSum T φ N s z + φ (s N) (walk T N s z) :=
  Finset.sum_range_succ _ N

end Walk

/-! ### Measurability, bounds and the Markov property for a `WalkSetup` -/

namespace WalkSetup

variable {Z S ι : Type*} [MetricSpace Z] [SecondCountableTopology Z]
  [MeasurableSpace Z] [BorelSpace Z] [TopologicalSpace S] [SecondCountableTopology S]
  [MeasurableSpace S] [BorelSpace S] (W : WalkSetup Z S ι)

lemma measurable_T : Measurable fun p : S × Z => W.T p.1 p.2 := W.T_cont.measurable

lemma measurable_φ : Measurable fun p : S × Z => W.φ p.1 p.2 := W.φ_cont.measurable

lemma measurable_walk (j : ℕ) : Measurable fun p : (ℕ → S) × Z => walk W.T j p.1 p.2 := by
  induction j with
  | zero => exact measurable_snd
  | succ j ih =>
    have h := W.measurable_T.comp
      (((measurable_pi_apply j).comp measurable_fst).prodMk ih)
    simp only [Function.comp_def] at h
    exact h

lemma measurable_walkSum (N : ℕ) :
    Measurable fun p : (ℕ → S) × Z => walkSum W.T W.φ N p.1 p.2 := by
  unfold walkSum
  refine Finset.measurable_sum _ fun j _ => ?_
  have h := W.measurable_φ.comp
    (((measurable_pi_apply j).comp measurable_fst).prodMk (W.measurable_walk j))
  simp only [Function.comp_def] at h
  exact h

/-- The height functions are measurable, being lower semicontinuous. -/
lemma measurable_f (a : ι) : Measurable (W.f a) :=
  measurable_of_Ioi fun L => (W.f_lsc a L).measurableSet

lemma abs_walkSum_le (N : ℕ) (s : ℕ → S) (z : Z) : |walkSum W.T W.φ N s z| ≤ N * W.Cφ := by
  unfold walkSum
  calc |∑ j ∈ Finset.range N, W.φ (s j) (walk W.T j s z)|
      ≤ ∑ j ∈ Finset.range N, |W.φ (s j) (walk W.T j s z)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j ∈ Finset.range N, W.Cφ := Finset.sum_le_sum fun j _ => W.φ_bdd _ _
    _ = N * W.Cφ := by simp

lemma abs_D₁_le (z : Z) : |W.D₁ z| ≤ W.Cφ := by
  have h := norm_integral_le_of_norm_le_const (μ := W.σ) (f := fun s => W.φ s z) (C := W.Cφ)
    (Filter.Eventually.of_forall fun s => by simpa [Real.norm_eq_abs] using W.φ_bdd s z)
  simpa [D₁, Real.norm_eq_abs] using h

lemma continuous_D₁ : Continuous W.D₁ := by
  unfold D₁
  refine continuous_of_dominated (F := fun z s => W.φ s z) (bound := fun _ => W.Cφ)
    (fun z => ?_) (fun z => Filter.Eventually.of_forall fun s => ?_) (integrable_const _)
    (Filter.Eventually.of_forall fun s => ?_)
  · have h : Continuous fun s => W.φ s z :=
      W.φ_cont.comp (continuous_id.prodMk continuous_const)
    exact h.aestronglyMeasurable
  · simpa [Real.norm_eq_abs] using W.φ_bdd s z
  · exact W.φ_cont.comp (continuous_const.prodMk continuous_id)

/-- The Feller property: the transition operator preserves bounded continuous functions. -/
lemma continuous_P (h : BoundedContinuousFunction Z ℝ) :
    Continuous fun z => ∫ s, h (W.T s z) ∂W.σ := by
  refine continuous_of_dominated (F := fun z s => h (W.T s z)) (bound := fun _ => ‖h‖)
    (fun z => ?_) (fun z => Filter.Eventually.of_forall fun s => ?_) (integrable_const _)
    (Filter.Eventually.of_forall fun s => ?_)
  · have hc : Continuous fun s => h (W.T s z) :=
      h.continuous.comp (W.T_cont.comp (continuous_id.prodMk continuous_const))
    exact hc.aestronglyMeasurable
  · exact h.norm_coe_le_norm _
  · exact h.continuous.comp (W.T_cont.comp (continuous_const.prodMk continuous_id))

instance (ν : Measure Z) [IsProbabilityMeasure ν] : IsProbabilityMeasure (W.law ν) := by
  unfold law; infer_instance

/-- **General Markov property at time `j`**: a function of the steps and the starting point is
integrated by integrating first over the steps after time `j`. -/
theorem lintegral_law_splice (ν : Measure Z) [IsProbabilityMeasure ν] (j : ℕ)
    {G : (ℕ → S) × Z → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ p, G p ∂(W.law ν) =
      ∫⁻ p, (∫⁻ s', G (splice j p.1 s', p.2) ∂W.seqMeasure) ∂(W.law ν) := by
  have hΨ : Measurable fun q : ((ℕ → S) × Z) × (ℕ → S) => G (splice j q.1.1 q.2, q.1.2) := by
    refine hG.comp (Measurable.prodMk ?_ (measurable_snd.comp measurable_fst))
    exact (measurable_splice j).comp
      ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
  have hin : Measurable fun p : (ℕ → S) × Z =>
      ∫⁻ s', G (splice j p.1 s', p.2) ∂W.seqMeasure := hΨ.lintegral_prod_right'
  unfold law
  rw [lintegral_prod_symm _ hG.aemeasurable, lintegral_prod_symm _ hin.aemeasurable]
  refine lintegral_congr fun z => ?_
  have hz : Measurable fun s : ℕ → S => G (s, z) := hG.comp (measurable_id.prodMk measurable_const)
  have hmap := map_splice_infinitePi W.σ j
  calc ∫⁻ s, G (s, z) ∂W.seqMeasure
      = ∫⁻ s, G (s, z) ∂((W.seqMeasure.prod W.seqMeasure).map
          (fun p : (ℕ → S) × (ℕ → S) => splice j p.1 p.2)) := by
        unfold seqMeasure; rw [hmap]
    _ = ∫⁻ q, G (splice j q.1 q.2, z) ∂(W.seqMeasure.prod W.seqMeasure) :=
        lintegral_map hz (measurable_splice j)
    _ = ∫⁻ s, ∫⁻ s', G (splice j s s', z) ∂W.seqMeasure ∂W.seqMeasure :=
        lintegral_prod _ (hz.comp (measurable_splice j)).aemeasurable

/-- The Markov property at time `j` as an identity of measures: the map
`((s, z), s') ↦ (splice j s s', z)` sends the product of the law and the law of the steps to
the law. -/
theorem map_splice_law (ν : Measure Z) [IsProbabilityMeasure ν] (j : ℕ) :
    ((W.law ν).prod W.seqMeasure).map
      (fun q : ((ℕ → S) × Z) × (ℕ → S) => (splice j q.1.1 q.2, q.1.2)) = W.law ν := by
  have hΨ : Measurable fun q : ((ℕ → S) × Z) × (ℕ → S) => (splice j q.1.1 q.2, q.1.2) := by
    refine Measurable.prodMk ?_ (measurable_snd.comp measurable_fst)
    exact (measurable_splice j).comp
      ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
  ext A hA
  rw [Measure.map_apply hΨ hA, ← lintegral_indicator_one (hΨ hA), ← lintegral_indicator_one hA,
    W.lintegral_law_splice ν j (measurable_one.indicator hA),
    lintegral_prod _ ((measurable_one.indicator (hΨ hA)).aemeasurable)]
  rfl

/-- **General Markov property at time `j`**, for integrable functions. -/
theorem integral_law_splice (ν : Measure Z) [IsProbabilityMeasure ν] (j : ℕ)
    {G : (ℕ → S) × Z → ℝ} (hG : Integrable G (W.law ν)) :
    ∫ p, G p ∂(W.law ν) =
      ∫ p, (∫ s', G (splice j p.1 s', p.2) ∂W.seqMeasure) ∂(W.law ν) := by
  have hΨ : Measurable fun q : ((ℕ → S) × Z) × (ℕ → S) => (splice j q.1.1 q.2, q.1.2) := by
    refine Measurable.prodMk ?_ (measurable_snd.comp measurable_fst)
    exact (measurable_splice j).comp
      ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
  have hmap := W.map_splice_law ν j
  have hG' : Integrable G (((W.law ν).prod W.seqMeasure).map
      (fun q : ((ℕ → S) × Z) × (ℕ → S) => (splice j q.1.1 q.2, q.1.2))) := by rwa [hmap]
  have hint : Integrable (fun q : ((ℕ → S) × Z) × (ℕ → S) => G (splice j q.1.1 q.2, q.1.2))
      ((W.law ν).prod W.seqMeasure) := hG'.comp_measurable hΨ
  calc ∫ p, G p ∂(W.law ν)
      = ∫ p, G p ∂(((W.law ν).prod W.seqMeasure).map
          (fun q : ((ℕ → S) × Z) × (ℕ → S) => (splice j q.1.1 q.2, q.1.2))) := by rw [hmap]
    _ = ∫ q, G (splice j q.1.1 q.2, q.1.2) ∂((W.law ν).prod W.seqMeasure) :=
        integral_map hΨ.aemeasurable hG'.aestronglyMeasurable
    _ = ∫ p, (∫ s', G (splice j p.1 s', p.2) ∂W.seqMeasure) ∂(W.law ν) :=
        integral_prod _ hint

end WalkSetup

end RationalBilliards
