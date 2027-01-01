/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec07_Leaves.Trichotomy
import RationalBilliards.Sec14_Billiards.WeakMoments
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric

/-!
# A finite list of relative displacements (Lemma 7.6 of the paper)

Abstract form of Lemma 7.6 (`lem:finite-list`).  Labels are probability measures `η` on a
separable pseudo-metric space `Z` (the marked cover); `R w`, `w ∈ K`, are the relative
translations, extended measurably outside their open domain and jointly continuous at
`(w, p)` for `η`-almost every `p` (complete points).  `St η` is the closed subgroup of `K`
stabilizing `η`, `S η` its identity component (Definition 7.4) and `Q η = (S η)ᗮ`.

* `map_eq_of_tendsto_of_map_eq` (the mapping theorem step): if `η n → η₀`, `w n → w₀` and
  `(R (w n))_* η n = η n`, then `(R w₀)_* η₀ = η₀`.  The laws of `(w n, p)`, `p ∼ η n`,
  converge weakly to that of `(w₀, p)` (`tendsto_map_prodMk`, tested on bounded Lipschitz
  functions), and the mapping theorem `tendsto_integral_of_ae_continuousAt` applies to
  `f ∘ R`, which is continuous at almost every point of the limit law.
* `stabilizer_separation` ("the stabilizers in `Q` have a uniform positive separation on the
  compact set of labels and planes"): otherwise nonzero stabilizers `v n ∈ Q (η n)` tend to
  zero; pass to convergent labels and unit directions `u`; the integer multiples
  `⌊t / ‖v n‖⌋ • v n` tend to `t • u` (`exists_zsmul_tendsto`) and stabilize `η n`, hence `t • u`
  stabilizes the limiting label; so `ℝ u` lies in the identity component `S η₀`, while
  `u ∈ Q η₀ = (S η₀)ᗮ`, a contradiction with `‖u‖ = 1`.
* `exists_card_bound_of_separated` ("a fixed compact ball contains at most `M₀` such periods per
  label"): packing in a finite-dimensional ball.
* `exists_separated_of_not_covered`: the greedy choice of `M₀ + 1` parameters at mutual distances
  at least `ζ / 2` when no list of `M₀` sampled displacements covers.
* `finite_list_of_displacements` (**Lemma 7.6**): there is `M₀` such that for every `ζ > 0`, at
  sufficiently small errors and for each label of the compact set, all possible parameters are
  within `ζ` of a list of at most `M₀` pairs `(0, z_i)`, `z_i ∈ Q`, the `z_i` being sampled
  displacements.  The proof is the paper's: first the diagonal parameters become smaller than
  `ζ / 2` (compactness), then `M₀ + 1` separated parameters at a common label would pass to
  `M₀ + 1` distinct limiting periods in `Q` in a fixed ball, contradicting the packing bound.

The errors are encoded by a countably generated filter `l` on an index type `E` ("as the
comparison errors tend to zero"), and the possible parameters at error `e` and label `η` by a
set `W e η ⊆ ℝ × K` (the parameter `(q, z)` of `a_q R_z`).
-/

open MeasureTheory Filter Topology Set

namespace RationalBilliards

section Basic

variable {Z K : Type*} [PseudoMetricSpace Z] [MeasurableSpace Z] [BorelSpace Z]
  [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K]
  [MeasurableSpace K] [BorelSpace K]

/-- the law of `(v, p)` for `p` distributed by `μ` -/
noncomputable def withParam (μ : ProbabilityMeasure Z) (v : K) : ProbabilityMeasure (K × Z) :=
  μ.map fun p => (v, p)

omit [PseudoMetricSpace Z] [BorelSpace Z] [NormedAddCommGroup K] [NormedSpace ℝ K]
  [FiniteDimensional ℝ K] [BorelSpace K] in
lemma integral_withParam (μ : ProbabilityMeasure Z) (v : K) {f : K × Z → ℝ}
    (hf : Measurable f) :
    ∫ x, f x ∂(withParam μ v : Measure (K × Z)) = ∫ p, f (v, p) ∂(μ : Measure Z) := by
  rw [withParam, ProbabilityMeasure.toMeasure_map,
    integral_map measurable_prodMk_left.aemeasurable hf.aestronglyMeasurable]

/-- if `η n → η₀` weakly and `w n → w₀`, then the laws of `(w n, p)`, `p ∼ η n`, converge weakly
to the law of `(w₀, p)`, `p ∼ η₀` ("the distributions of the point and parameter") -/
theorem tendsto_map_prodMk {η : ℕ → ProbabilityMeasure Z} {η₀ : ProbabilityMeasure Z}
    (hη : Tendsto η atTop (𝓝 η₀)) {w : ℕ → K} {w₀ : K} (hw : Tendsto w atTop (𝓝 w₀)) :
    Tendsto (fun n => withParam (η n) (w n)) atTop (𝓝 (withParam η₀ w₀)) := by
  rw [tendsto_iff_forall_lipschitz_integral_tendsto]
  rintro f ⟨C, hC⟩ ⟨L, hL⟩
  have hfc : Continuous f := hL.continuous
  have hfm : Measurable f := hfc.measurable
  simp only [integral_withParam _ _ hfm]
  -- bounded continuous functions `p ↦ f (v, p)`
  obtain ⟨G, hG⟩ : ∃ G : K → BoundedContinuousFunction Z ℝ, ∀ v p, G v p = f (v, p) :=
    ⟨fun v => BoundedContinuousFunction.mkOfBound ⟨fun p => f (v, p), by fun_prop⟩ C
      (fun x y => hC _ _), fun _ _ => rfl⟩
  have h1 : Tendsto (fun n => ∫ p, f (w₀, p) ∂(η n : Measure Z)) atTop
      (𝓝 (∫ p, f (w₀, p) ∂(η₀ : Measure Z))) := by
    have := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hη) (G w₀)
    simpa only [hG] using this
  have hbd : ∀ n, ∀ p, |f (w n, p) - f (w₀, p)| ≤ L * dist (w n) w₀ := by
    intro n p
    have := hL.dist_le_mul (w n, p) (w₀, p)
    rw [Real.dist_eq, Prod.dist_eq, dist_self, max_eq_left dist_nonneg] at this
    exact this
  have hint2 : ∀ v n, Integrable (fun p => f (v, p)) (η n : Measure Z) := by
    intro v n
    have h := (G v).integrable (η n : Measure Z)
    have he : (G v : Z → ℝ) = fun p => f (v, p) := funext (hG v)
    rwa [he] at h
  have h2 : Tendsto (fun n => ∫ p, f (w n, p) ∂(η n : Measure Z) -
      ∫ p, f (w₀, p) ∂(η n : Measure Z)) atTop (𝓝 0) := by
    have hd : Tendsto (fun n => (L : ℝ) * dist (w n) w₀) atTop (𝓝 0) := by
      have := (tendsto_iff_dist_tendsto_zero.1 hw).const_mul (L : ℝ)
      simpa using this
    refine squeeze_zero_norm (fun n => ?_) hd
    rw [← integral_sub (hint2 _ _) (hint2 _ _), Real.norm_eq_abs]
    calc |∫ p, (f (w n, p) - f (w₀, p)) ∂(η n : Measure Z)|
        ≤ ∫ p, |f (w n, p) - f (w₀, p)| ∂(η n : Measure Z) := abs_integral_le_integral_abs
      _ ≤ ∫ _p, (L : ℝ) * dist (w n) w₀ ∂(η n : Measure Z) :=
          integral_mono_of_nonneg (Eventually.of_forall fun _ => abs_nonneg _)
            (integrable_const _) (Eventually.of_forall (hbd n))
      _ = (L : ℝ) * dist (w n) w₀ := by simp
  have := h2.add h1
  simpa using this

/-- **Closedness of the stabilizing relation** (Lemma 7.6, "These multiples stabilize the
limiting label, by joint continuity at its complete points, which form a set of full measure.
More explicitly, apply the mapping theorem to the distributions of the point and parameter,
extending the action measurably outside its open domain").  If `η n → η₀` weakly, `w n → w₀`,
`R (w n)` preserves `η n`, the extended action `(w, p) ↦ R w p` is measurable and it is jointly
continuous at `(w₀, p)` for `η₀`-almost every `p`, then `R w₀` preserves `η₀`. -/
theorem map_eq_of_tendsto_of_map_eq {R : K → Z → Z}
    (hRm : Measurable (fun x : K × Z => R x.1 x.2))
    {η : ℕ → ProbabilityMeasure Z} {η₀ : ProbabilityMeasure Z} (hη : Tendsto η atTop (𝓝 η₀))
    {w : ℕ → K} {w₀ : K} (hw : Tendsto w atTop (𝓝 w₀))
    (hstab : ∀ n, (η n : Measure Z).map (R (w n)) = η n)
    (hcont : ∀ᵐ p ∂(η₀ : Measure Z), ContinuousAt (fun x : K × Z => R x.1 x.2) (w₀, p)) :
    (η₀ : Measure Z).map (R w₀) = η₀ := by
  have hRw : ∀ v, Measurable (R v) := fun v => hRm.comp measurable_prodMk_left
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun f => ?_
  set g : K × Z → ℝ := fun x => f (R x.1 x.2) with hgdef
  have hgm : Measurable g := f.continuous.measurable.comp hRm
  have hcg : ∀ᵐ x ∂(withParam η₀ w₀ : Measure (K × Z)), ContinuousAt g x := by
    have hmeas : MeasurableSet {x : K × Z | ContinuousAt g x} :=
      (IsGδ.setOfPred_continuousAt g).measurableSet
    rw [withParam, ProbabilityMeasure.toMeasure_map,
      ae_map_iff measurable_prodMk_left.aemeasurable hmeas]
    filter_upwards [hcont] with p hp
    exact f.continuous.continuousAt.comp hp
  have hlim := tendsto_integral_of_ae_continuousAt (tendsto_map_prodMk hη hw) g hgm
    ⟨‖f‖, fun x => by simpa [Real.norm_eq_abs] using f.norm_coe_le_norm _⟩ hcg
  rw [integral_withParam _ _ hgm] at hlim
  simp only [integral_withParam _ _ hgm] at hlim
  have hlim' : Tendsto (fun n => ∫ p, f (R (w n) p) ∂(η n : Measure Z)) atTop
      (𝓝 (∫ p, f p ∂(η₀ : Measure Z))) := by
    refine ((ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hη) f).congr fun n => ?_
    have h := congrArg (fun m : Measure Z => ∫ p, f p ∂m) (hstab n)
    rw [← h, integral_map (hRw _).aemeasurable f.continuous.aestronglyMeasurable]
  rw [integral_map (hRw _).aemeasurable f.continuous.aestronglyMeasurable]
  exact tendsto_nhds_unique hlim hlim'

/-! ### Packing and greedy selection -/

omit [MeasurableSpace K] [BorelSpace K] in
/-- packing: a ball contains a bounded number of `δ`-separated points -/
theorem exists_card_bound_of_separated (ρ : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ M : ℕ, ∀ (k : ℕ) (z : Fin k → K), (∀ i, ‖z i‖ ≤ ρ) →
      (∀ i j, i ≠ j → δ ≤ ‖z i - z j‖) → k ≤ M := by
  obtain ⟨t, -, ht, hcov⟩ := (isCompact_closedBall (0 : K) ρ).finite_cover_balls (half_pos hδ)
  refine ⟨ht.toFinset.card, fun k z hz hsep => ?_⟩
  have hc : ∀ i, ∃ c ∈ t, z i ∈ Metric.ball c (δ / 2) := by
    intro i
    have hm : z i ∈ Metric.closedBall (0 : K) ρ := by simpa using hz i
    simpa using hcov hm
  choose c hct hcb using hc
  let F : Fin k → ht.toFinset := fun i => ⟨c i, by simpa using hct i⟩
  have hF : Function.Injective F := by
    intro i j hij
    by_contra hne
    have h1 : c i = c j := congrArg Subtype.val hij
    have h2 := hsep i j hne
    have h3 : dist (z i) (z j) < δ := by
      calc dist (z i) (z j) ≤ dist (z i) (c i) + dist (z j) (c i) := dist_triangle_right _ _ _
        _ < δ / 2 + δ / 2 := by
          refine add_lt_add (hcb i) ?_
          rw [h1]
          exact hcb j
        _ = δ := add_halves δ
    rw [dist_eq_norm] at h3
    linarith
  simpa using Fintype.card_le_of_injective F hF

omit [NormedSpace ℝ K] [FiniteDimensional ℝ K] [MeasurableSpace K] [BorelSpace K] in
/-- greedy selection: if no list of at most `M` sampled displacements approximates a set of
parameters with small first coordinates, there are `M + 1` parameters at mutual distances
at least `ζ / 2` -/
theorem exists_separated_of_not_covered {P : Set (ℝ × K)} {ζ : ℝ} (M : ℕ)
    (hq : ∀ p ∈ P, |p.1| < ζ / 2)
    (hfail : ∀ L : Finset K, L.card ≤ M → (∀ z ∈ L, ∃ q : ℝ, (q, z) ∈ P) →
      ∃ p ∈ P, ∀ z ∈ L, ζ ≤ dist p ((0 : ℝ), z)) :
    ∃ f : Fin (M + 1) → ℝ × K, (∀ i, f i ∈ P) ∧ ∀ i j, i ≠ j → ζ / 2 ≤ dist (f i) (f j) := by
  classical
  suffices h : ∀ k, k ≤ M + 1 → ∃ f : Fin k → ℝ × K, (∀ i, f i ∈ P) ∧
      ∀ i j, i ≠ j → ζ / 2 ≤ dist (f i) (f j) from h (M + 1) le_rfl
  intro k
  induction k with
  | zero => exact fun _ => ⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0⟩
  | succ k ih =>
    intro hk
    obtain ⟨f, hfP, hfs⟩ := ih (by omega)
    obtain ⟨p, hpP, hp⟩ := hfail (Finset.univ.image fun i => (f i).2)
      (Finset.card_image_le.trans (by simp; omega))
      (by
        intro z hz
        obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hz
        exact ⟨(f i).1, hfP i⟩)
    have hfar : ∀ i, ζ / 2 ≤ dist p (f i) := by
      intro i
      have h1 := hp (f i).2 (Finset.mem_image.2 ⟨i, Finset.mem_univ _, rfl⟩)
      have h2 : dist (f i) ((0 : ℝ), (f i).2) = |(f i).1| := by
        rw [Prod.dist_eq, dist_self, Real.dist_eq, sub_zero, max_eq_left (abs_nonneg _)]
      have h3 := hq _ (hfP i)
      have h4 := dist_triangle p (f i) ((0 : ℝ), (f i).2)
      linarith
    refine ⟨Fin.cons p f, fun i => ?_, fun i j hij => ?_⟩
    · induction i using Fin.cases with
      | zero => simpa using hpP
      | succ i => simpa using hfP i
    · induction i using Fin.cases with
      | zero =>
        induction j using Fin.cases with
        | zero => exact absurd rfl hij
        | succ j => simpa using hfar j
      | succ i =>
        induction j using Fin.cases with
        | zero => simpa [dist_comm] using hfar i
        | succ j =>
          simpa using hfs i j (fun h => hij (by rw [h]))

omit [FiniteDimensional ℝ K] [MeasurableSpace K] [BorelSpace K] in
/-- integer multiples of small vectors approach every multiple of their limiting direction -/
theorem exists_zsmul_tendsto {v : ℕ → K} (hv0 : ∀ n, v n ≠ 0)
    (hlim : Tendsto v atTop (𝓝 0)) {u : K}
    (hu : Tendsto (fun n => (‖v n‖)⁻¹ • v n) atTop (𝓝 u)) (t : ℝ) :
    Tendsto (fun n => (⌊t / ‖v n‖⌋ : ℤ) • v n) atTop (𝓝 (t • u)) := by
  have hnorm : Tendsto (fun n => ‖v n‖) atTop (𝓝 0) := by
    simpa using hlim.norm
  have hpos : ∀ n, 0 < ‖v n‖ := fun n => norm_pos_iff.2 (hv0 n)
  have hc : Tendsto (fun n => (⌊t / ‖v n‖⌋ : ℝ) * ‖v n‖) atTop (𝓝 t) := by
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) hnorm
    have hr := hpos n
    have h1 := Int.floor_le (t / ‖v n‖)
    have h2 := Int.lt_floor_add_one (t / ‖v n‖)
    have h3 : t / ‖v n‖ * ‖v n‖ = t := div_mul_cancel₀ t hr.ne'
    have h4 := mul_nonneg (sub_nonneg.2 h1) hr.le
    have h5 := mul_nonneg (sub_nonneg.2 h2.le) hr.le
    rw [Real.dist_eq, abs_le]
    constructor <;> nlinarith
  refine (hc.smul hu).congr fun n => ?_
  rw [smul_smul, mul_assoc, mul_inv_cancel₀ (hpos n).ne', mul_one, Int.cast_smul_eq_zsmul]

end Basic

/-! ### Lemma 7.6 -/

section FiniteList

variable {Z K : Type*} [PseudoMetricSpace Z] [TopologicalSpace.SeparableSpace Z] [MeasurableSpace Z]
  [BorelSpace Z]
  [NormedAddCommGroup K] [InnerProductSpace ℝ K] [FiniteDimensional ℝ K]
  [MeasurableSpace K] [BorelSpace K]

/-- **Uniform separation of the stabilizers in `Q`** (Lemma 7.6, first paragraph of the proof):
there is `δ > 0` such that every nonzero stabilizer `v ∈ St η ∩ Q η`, `η ∈ C`, has `‖v‖ ≥ δ`.

Hypotheses:
* `hRm` (D): "extending the action measurably outside its open domain".
* `hC` (D): "Take a compact set of generic points with their exceptional labels `η`".
* `hSt` (D, Definition 7.4): `St η` is "the closed subgroup of `K` stabilizing `η` by relative
  translation".
* `hRc` (G, Section 7.2 and Lemma 7.2): "The action is continuous in the parameter, and locally
  continuous in the surface for each finite path on its domain"; "joint continuity at its complete
  points, which form a set of full measure".
* `hS` (D, Definition 7.4): "`S = S(η)` [is] the identity component of the closed subgroup".
* `hQ` (D): the compact set is one "of labels and planes": limits of vectors of `Q(η n)` lie in `Q`
  of the limiting label ("pass to convergent labels, planes and unit directions"; "the limiting
  direction in the limiting `Q`"). -/
theorem stabilizer_separation {R : K → Z → Z} (hRm : Measurable (fun x : K × Z => R x.1 x.2))
    {C : Set (ProbabilityMeasure Z)} (hC : IsCompact C)
    (St : ProbabilityMeasure Z → AddSubgroup K)
    (hSt : ∀ η ∈ C, ∀ w, w ∈ St η ↔ (η : Measure Z).map (R w) = η)
    (hRc : ∀ η ∈ C, ∀ w, ∀ᵐ p ∂(η : Measure Z),
      ContinuousAt (fun x : K × Z => R x.1 x.2) (w, p))
    (S : ProbabilityMeasure Z → Submodule ℝ K)
    (hS : ∀ η ∈ C, (S η : Set K) = connectedComponentIn (St η : Set K) 0)
    (hQ : ∀ (η : ℕ → ProbabilityMeasure Z) (η₀ : ProbabilityMeasure Z) (v : ℕ → K) (v₀ : K),
      (∀ n, η n ∈ C) → η₀ ∈ C → Tendsto η atTop (𝓝 η₀) → Tendsto v atTop (𝓝 v₀) →
      (∀ n, v n ∈ (S (η n))ᗮ) → v₀ ∈ (S η₀)ᗮ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ η ∈ C, ∀ v ∈ St η, v ∈ (S η)ᗮ → v ≠ 0 → δ ≤ ‖v‖ := by
  by_contra hcon
  have hex : ∀ n : ℕ, ∃ η ∈ C, ∃ v ∈ St η, v ∈ (S η)ᗮ ∧ v ≠ 0 ∧ ‖v‖ < 1 / ((n : ℝ) + 1) := by
    intro n
    by_contra h
    refine hcon ⟨1 / ((n : ℝ) + 1), by positivity, fun η hη v hv hvQ hv0 => ?_⟩
    by_contra hlt
    exact h ⟨η, hη, v, hv, hvQ, hv0, lt_of_not_ge hlt⟩
  choose η hηC v hvS hvQ hv0 hvlt using hex
  have hvlim : Tendsto v atTop (𝓝 0) :=
    squeeze_zero_norm (fun n => (hvlt n).le) tendsto_one_div_add_atTop_nhds_zero_nat
  have hsph : ∀ n, (η n, (‖v n‖)⁻¹ • v n) ∈ C ×ˢ Metric.sphere (0 : K) 1 := by
    intro n
    refine ⟨hηC n, ?_⟩
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.2 (hv0 n))]
  obtain ⟨⟨η₀, u⟩, ⟨hη₀, hu⟩, φ, hφ, hlim⟩ :=
    (hC.prod (isCompact_sphere (0 : K) 1)).tendsto_subseq hsph
  have hηlim : Tendsto (η ∘ φ) atTop (𝓝 η₀) := (continuous_fst.tendsto _).comp hlim
  have hulim : Tendsto (fun n => (‖v (φ n)‖)⁻¹ • v (φ n)) atTop (𝓝 u) :=
    (continuous_snd.tendsto _).comp hlim
  -- the limiting direction lies in the stabilizer's lineal part
  have hlin : u ∈ lineal (St η₀) := by
    intro t
    have h := exists_zsmul_tendsto (v := v ∘ φ) (fun n => hv0 _)
      (hvlim.comp hφ.tendsto_atTop) hulim t
    refine (hSt η₀ hη₀ _).2 (map_eq_of_tendsto_of_map_eq hRm hηlim h (fun n => ?_)
      (hRc η₀ hη₀ _))
    exact (hSt _ (hηC _) _).1 ((St _).zsmul_mem (hvS _) _)
  have hlinS : u ∈ S η₀ := by
    have hsub : ((lineal (St η₀) : Submodule ℝ K) : Set K) ⊆
        connectedComponentIn (St η₀ : Set K) 0 :=
      (Submodule.convex _).isPreconnected.subset_connectedComponentIn
        (lineal (St η₀)).zero_mem (lineal_le _)
    have := hsub hlin
    rwa [← hS η₀ hη₀] at this
  have huQ : u ∈ (S η₀)ᗮ := hQ (η ∘ φ) η₀ _ u (fun n => hηC _) hη₀ hηlim hulim
    (fun n => (S (η (φ n)))ᗮ.smul_mem _ (hvQ _))
  have h0 : u = 0 := by
    have := Submodule.inner_right_of_mem_orthogonal hlinS huQ
    exact inner_self_eq_zero.1 this
  rw [mem_sphere_zero_iff_norm, h0, norm_zero] at hu
  exact zero_ne_one hu

/-- **Lemma 7.6 (a finite list of relative displacements), abstract form.**  There is `M₀` such
that for every `ζ > 0`, at sufficiently small errors (eventually along `l`) and for each label
`η ∈ C`, all possible parameters `(q, z) ∈ W e η` are within `ζ` of a list of at most `M₀`
pairs `(0, z_i)` with `z_i ∈ Q η`; the `z_i` are actual sampled displacements.  `M₀` does not
depend on `ζ`.

Hypotheses besides those of `stabilizer_separation`:
* `l` (D): the comparison errors tending to zero.
* `hB`, `hWB` (D): "a parameter `(q, z)` lies in a fixed compact set".
* `hWQ` (D): "with `z ∈ Q`".
* `hlim` (hypothesis of the lemma, with Lemmas 7.5 and 7.3): "Assume that, as the comparison errors
  tend to zero, every limiting pair satisfies `Y' = a_q R_z Y` in limiting coordinates"; "paired
  points have the same label".  By Lemma 7.5 (generic pairs) such an element stabilizes the label,
  and by Lemma 7.3 (no diagonal stabilizer) `q = 0`: "Every limiting pair has `q = 0` and a
  stabilizing translation, by Lemma 7.5".  The limiting label is the label of the limiting points,
  the labels being continuous on the compact set of generic points. -/
theorem finite_list_of_displacements {R : K → Z → Z} (hRm : Measurable (fun x : K × Z => R x.1 x.2))
    {C : Set (ProbabilityMeasure Z)} (hC : IsCompact C)
    (St : ProbabilityMeasure Z → AddSubgroup K)
    (hSt : ∀ η ∈ C, ∀ w, w ∈ St η ↔ (η : Measure Z).map (R w) = η)
    (hRc : ∀ η ∈ C, ∀ w, ∀ᵐ p ∂(η : Measure Z),
      ContinuousAt (fun x : K × Z => R x.1 x.2) (w, p))
    (S : ProbabilityMeasure Z → Submodule ℝ K)
    (hS : ∀ η ∈ C, (S η : Set K) = connectedComponentIn (St η : Set K) 0)
    (hQ : ∀ (η : ℕ → ProbabilityMeasure Z) (η₀ : ProbabilityMeasure Z) (v : ℕ → K) (v₀ : K),
      (∀ n, η n ∈ C) → η₀ ∈ C → Tendsto η atTop (𝓝 η₀) → Tendsto v atTop (𝓝 v₀) →
      (∀ n, v n ∈ (S (η n))ᗮ) → v₀ ∈ (S η₀)ᗮ)
    {E : Type*} (l : Filter E) [l.IsCountablyGenerated]
    (W : E → ProbabilityMeasure Z → Set (ℝ × K))
    {B : Set (ℝ × K)} (hB : IsCompact B) (hWB : ∀ e, ∀ η ∈ C, W e η ⊆ B)
    (hWQ : ∀ e, ∀ η ∈ C, ∀ p ∈ W e η, p.2 ∈ (S η)ᗮ)
    (hlim : ∀ (e : ℕ → E) (η : ℕ → ProbabilityMeasure Z) (p : ℕ → ℝ × K)
      (η₀ : ProbabilityMeasure Z) (p₀ : ℝ × K), Tendsto e atTop l → (∀ n, η n ∈ C) →
      (∀ n, p n ∈ W (e n) (η n)) → Tendsto η atTop (𝓝 η₀) → Tendsto p atTop (𝓝 p₀) →
      p₀.1 = 0 ∧ p₀.2 ∈ St η₀) :
    ∃ M₀ : ℕ, ∀ ζ : ℝ, 0 < ζ → ∀ᶠ e in l, ∀ η ∈ C, ∃ L : Finset K, L.card ≤ M₀ ∧
      (∀ z ∈ L, z ∈ (S η)ᗮ ∧ ∃ q : ℝ, (q, z) ∈ W e η) ∧
      ∀ p ∈ W e η, ∃ z ∈ L, dist p ((0 : ℝ), z) < ζ := by
  classical
  obtain ⟨δ, hδ, hsep⟩ := stabilizer_separation hRm hC St hSt hRc S hS hQ
  obtain ⟨ρ, hρ⟩ := hB.isBounded.exists_norm_le
  obtain ⟨M₀, hM₀⟩ := exists_card_bound_of_separated (K := K) ρ hδ
  refine ⟨M₀, fun ζ hζ => ?_⟩
  -- limits of sampled parameters lie in the stabilizer of the limiting label, inside `Q`
  have hlimC : ∀ (e : ℕ → E) (η : ℕ → ProbabilityMeasure Z) (p : ℕ → ℝ × K)
      (η₀ : ProbabilityMeasure Z) (p₀ : ℝ × K), Tendsto e atTop l → (∀ n, η n ∈ C) →
      η₀ ∈ C → (∀ n, p n ∈ W (e n) (η n)) → Tendsto η atTop (𝓝 η₀) →
      Tendsto p atTop (𝓝 p₀) → p₀.1 = 0 ∧ p₀.2 ∈ St η₀ ∧ p₀.2 ∈ (S η₀)ᗮ := by
    intro e η p η₀ p₀ he hηC hη₀ hpW hη hp
    obtain ⟨h1, h2⟩ := hlim e η p η₀ p₀ he hηC hpW hη hp
    exact ⟨h1, h2, hQ η η₀ (fun n => (p n).2) p₀.2 hηC hη₀ hη
      ((continuous_snd.tendsto _).comp hp) (fun n => hWQ _ _ (hηC n) _ (hpW n))⟩
  -- Step 1: the diagonal parameters become small
  have hsmall : ∀ᶠ e in l, ∀ η ∈ C, ∀ p ∈ W e η, |p.1| < ζ / 2 := by
    by_contra hcon
    rw [Filter.not_eventually] at hcon
    obtain ⟨e, he, hfail⟩ := exists_seq_forall_of_frequently hcon
    have hex : ∀ n, ∃ η ∈ C, ∃ p ∈ W (e n) η, ζ / 2 ≤ |p.1| := by
      intro n
      have h := hfail n
      push Not at h
      exact h
    choose η hηC p hpW hpq using hex
    have hmem : ∀ n, (η n, p n) ∈ C ×ˢ B := fun n => ⟨hηC n, hWB _ _ (hηC n) (hpW n)⟩
    obtain ⟨⟨η₀, p₀⟩, ⟨hη₀, -⟩, φ, hφ, hlim'⟩ := (hC.prod hB).tendsto_subseq hmem
    have hη' : Tendsto (η ∘ φ) atTop (𝓝 η₀) := (continuous_fst.tendsto _).comp hlim'
    have hp' : Tendsto (p ∘ φ) atTop (𝓝 p₀) := (continuous_snd.tendsto _).comp hlim'
    have h0 := (hlimC (e ∘ φ) (η ∘ φ) (p ∘ φ) η₀ p₀ (he.comp hφ.tendsto_atTop)
      (fun n => hηC _) hη₀ (fun n => hpW _) hη' hp').1
    have hge : ζ / 2 ≤ |p₀.1| :=
      ge_of_tendsto (((continuous_abs.comp continuous_fst).tendsto _).comp hp')
        (Eventually.of_forall fun n => hpq (φ n))
    rw [h0, abs_zero] at hge
    linarith
  -- Step 2: otherwise `M₀ + 1` separated parameters at a common label
  by_contra hcon
  rw [Filter.not_eventually] at hcon
  obtain ⟨e, he, hfail⟩ := exists_seq_forall_of_frequently (hcon.and_eventually hsmall)
  have hex : ∀ n, ∃ η ∈ C, ∃ f : Fin (M₀ + 1) → ℝ × K, (∀ i, f i ∈ W (e n) η) ∧
      ∀ i j, i ≠ j → ζ / 2 ≤ dist (f i) (f j) := by
    intro n
    obtain ⟨hnot, hq⟩ := hfail n
    push Not at hnot
    obtain ⟨η, hη, hη'⟩ := hnot
    refine ⟨η, hη, exists_separated_of_not_covered M₀ (hq η hη) fun L hL hLW => ?_⟩
    obtain ⟨p, hpW, hp⟩ := hη' L hL (fun z hz => ⟨by
      obtain ⟨q, hq'⟩ := hLW z hz
      exact hWQ _ _ hη _ hq', hLW z hz⟩)
    exact ⟨p, hpW, hp⟩
  choose η hηC f hfW hfsep using hex
  have hmem : ∀ n, (η n, f n) ∈ C ×ˢ Set.pi Set.univ (fun _ : Fin (M₀ + 1) => B) :=
    fun n => ⟨hηC n, fun i _ => hWB _ _ (hηC n) (hfW n i)⟩
  obtain ⟨⟨η₀, f₀⟩, ⟨hη₀, hf₀B⟩, φ, hφ, hlim'⟩ :=
    (hC.prod (isCompact_univ_pi fun _ => hB)).tendsto_subseq hmem
  have hη' : Tendsto (η ∘ φ) atTop (𝓝 η₀) := (continuous_fst.tendsto _).comp hlim'
  have hf' : ∀ i, Tendsto (fun n => f (φ n) i) atTop (𝓝 (f₀ i)) := fun i =>
    ((continuous_apply i).tendsto _).comp ((continuous_snd.tendsto _).comp hlim')
  have hlimi : ∀ i, (f₀ i).1 = 0 ∧ (f₀ i).2 ∈ St η₀ ∧ (f₀ i).2 ∈ (S η₀)ᗮ := fun i =>
    hlimC (e ∘ φ) (η ∘ φ) (fun n => f (φ n) i) η₀ (f₀ i) (he.comp hφ.tendsto_atTop)
      (fun n => hηC _) hη₀ (fun n => hfW _ i) hη' (hf' i)
  have hcard := hM₀ (M₀ + 1) (fun i => (f₀ i).2)
    (fun i => (norm_snd_le _).trans (hρ _ (hf₀B i (Set.mem_univ _))))
    (fun i j hij => by
      have hd : ζ / 2 ≤ dist (f₀ i) (f₀ j) :=
        ge_of_tendsto (((hf' i).dist (hf' j))) (Eventually.of_forall fun n => hfsep _ i j hij)
      have hne : (f₀ i).2 - (f₀ j).2 ≠ 0 := by
        intro h0
        have : f₀ i = f₀ j := Prod.ext ((hlimi i).1.trans (hlimi j).1.symm) (sub_eq_zero.1 h0)
        rw [this, dist_self] at hd
        linarith
      exact hsep η₀ hη₀ _ ((St η₀).sub_mem (hlimi i).2.1 (hlimi j).2.1)
        ((S η₀)ᗮ.sub_mem (hlimi i).2.2 (hlimi j).2.2) hne)
  omega

end FiniteList

end RationalBilliards
