/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec04_Walks.WalkBasic

/-!
# Section 4.2: occupation away from the proper loci

For the walk of `WalkDefs` we prove the large deviation estimate `WalkSetup.occupation`: for a
height function `f = W.f a` and `δ > 0` there is a level `L` such that, with exponentially small
exceptional probability, the walk spends at most a proportion `δ` of the first `N` steps in
`{f > L}`.  The estimate is uniform in `N` and in the starting distribution, as long as the mean
heights at the first `N` steps are bounded (`WalkSetup.Admissible`).

The proof is the standard supermartingale argument.  Let `P^m f ≤ f / 4 + B` be the drift
inequality, `θ = δ log 2 / 4`, `D = 1 + B / (e^θ - 1)`, `J = f + D` and `L = 4 B + 2 D`.  Then
`P^m J ≤ e^θ J` everywhere and `P^m J ≤ J / 2` on `{f > L}`, that is `ω · P^m J ≤ J` for the
weight `ω` equal to `2` on `{f > L}` and to `e^{-θ}` elsewhere.

* `lintegral_prod_weight_le`: by the Markov property, along the times `r, r + m, r + 2 m, …`
  the products `(∏_{i<b} ω (Z_{r+im})) J (Z_{r+bm})` have nonincreasing means.
* `mul_measure_class_le`: if `K` of the `b` times `r + i m` (`i < b`) are in `{f > L}`, the
  product of the weights is `2^K e^{-θ(b-K)}`, which is at least `e^{θ b}` when
  `K > (δ/2) b`; Markov's inequality bounds the probability of the latter event by
  `(Cb a + D) e^{-θ b}`.
* `card_filter_le_sum`: the number of times `j < N` in `{f > L}` is at most the sum over the
  residues `r < m` of the numbers of `i < N / m + 1` with `Z_{r+im}` in `{f > L}`; so if it
  exceeds `δ N` and `N ≥ m`, then one of these numbers exceeds `(δ/2) (N / m + 1)`.
-/

open MeasureTheory
open scoped ENNReal

namespace RationalBilliards

namespace WalkSetup

variable {Z S ι : Type*} [MetricSpace Z] [SecondCountableTopology Z]
  [MeasurableSpace Z] [BorelSpace Z] [TopologicalSpace S] [SecondCountableTopology S]
  [MeasurableSpace S] [BorelSpace S] (W : WalkSetup Z S ι)

/-! ### The weight inequality -/

/-- Above the level `4 B + 2 D` the function `x + D` is halved by `x ↦ x / 4 + B`. -/
private lemma two_mul_drift_le {x B D : ℝ≥0∞} (hx : 4 * B + 2 * D ≤ x) :
    2 * (x / 4 + B + D) ≤ x + D := by
  rcases eq_or_ne x ∞ with rfl | hx'
  · simp
  have hB : B ≠ ∞ := by
    intro h
    rw [h] at hx
    simp at hx
    exact hx' hx
  have hD : D ≠ ∞ := by
    intro h
    rw [h] at hx
    simp at hx
    exact hx' hx
  have h4 : x / 4 = ENNReal.ofReal (x.toReal / 4) := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_toReal hx']
    simp
  rw [← ENNReal.toReal_le_toReal (by finiteness) (by finiteness)] at hx ⊢
  rw [ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_mul,
    ENNReal.toReal_mul] at hx
  rw [ENNReal.toReal_mul, ENNReal.toReal_add (by finiteness) (by finiteness),
    ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_add hx' hD,
    ENNReal.toReal_div]
  simp only [ENNReal.toReal_ofNat] at hx ⊢
  linarith

/-- Everywhere, `x ↦ x / 4 + B` increases `x + D` at most by the factor `q`, if
`B ≤ (q - 1) D`. -/
private lemma drift_le_mul {x B D q : ℝ≥0∞} (hq : 1 ≤ q) (hBD : B ≤ (q - 1) * D) :
    x / 4 + B + D ≤ q * (x + D) := by
  have h1 : x / 4 ≤ q * x := by
    calc x / 4 ≤ x := ENNReal.div_le_of_le_mul (le_mul_of_one_le_right' (by norm_num))
      _ = 1 * x := (one_mul x).symm
      _ ≤ q * x := mul_le_mul_left hq x
  have h2 : (q - 1) * D + D = q * D := by
    nth_rewrite 2 [← one_mul D]
    rw [← add_mul, tsub_add_cancel_of_le hq]
  calc x / 4 + B + D ≤ q * x + (q - 1) * D + D := by gcongr
    _ = q * (x + D) := by rw [add_assoc, h2, mul_add]

/-! ### The supermartingale along an arithmetic progression of times -/

/-- If `ω · P^m J ≤ J`, then along the times `r, r + m, r + 2 m, …` the means of the products
`(∏_{i<b} ω (Z_{r+im})) J (Z_{r+bm})` are bounded by the mean of `J (Z_r)`. -/
private lemma lintegral_prod_weight_le {J ω : Z → ℝ≥0∞} (hJ : Measurable J)
    (hω : Measurable ω) {m : ℕ}
    (h : ∀ z, ω z * ∫⁻ s, J (walk W.T m s z) ∂W.seqMeasure ≤ J z)
    (ν : Measure Z) [IsProbabilityMeasure ν] (r b : ℕ) :
    ∫⁻ p, (∏ i ∈ Finset.range b, ω (walk W.T (r + i * m) p.1 p.2)) *
        J (walk W.T (r + b * m) p.1 p.2) ∂(W.law ν) ≤
      ∫⁻ p, J (walk W.T r p.1 p.2) ∂(W.law ν) := by
  induction b with
  | zero => simp
  | succ b ih =>
    refine le_trans ?_ ih
    have hG : Measurable fun p : (ℕ → S) × Z =>
        (∏ i ∈ Finset.range (b + 1), ω (walk W.T (r + i * m) p.1 p.2)) *
          J (walk W.T (r + (b + 1) * m) p.1 p.2) :=
      (Finset.measurable_prod _ fun i _ => hω.comp (W.measurable_walk _)).mul
        (hJ.comp (W.measurable_walk _))
    rw [W.lintegral_law_splice ν (r + b * m) hG]
    refine lintegral_mono fun p => ?_
    have h1 : ∀ s' : ℕ → S,
        (∏ i ∈ Finset.range (b + 1),
            ω (walk W.T (r + i * m) (splice (r + b * m) p.1 s') p.2)) *
          J (walk W.T (r + (b + 1) * m) (splice (r + b * m) p.1 s') p.2) =
        (∏ i ∈ Finset.range (b + 1), ω (walk W.T (r + i * m) p.1 p.2)) *
          J (walk W.T m s' (walk W.T (r + b * m) p.1 p.2)) := by
      intro s'
      congr 1
      · refine Finset.prod_congr rfl fun i hi => ?_
        have hi' : i ≤ b := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
        rw [walk_splice_le W.T (Nat.add_le_add_left (Nat.mul_le_mul_right m hi') r)]
      · rw [show r + (b + 1) * m = r + b * m + m by ring, walk_splice_add]
    have hm : Measurable fun s' : ℕ → S => J (walk W.T m s' (walk W.T (r + b * m) p.1 p.2)) :=
      hJ.comp ((W.measurable_walk m).comp (measurable_id.prodMk measurable_const))
    simp only [h1]
    rw [lintegral_const_mul _ hm, Finset.prod_range_succ, mul_assoc]
    gcongr
    exact h _

/-! ### One residue class -/

/-- If more than `δ b` of `b` weights are `2` and the others are `e^{-θ}`, `θ = δ log 2 / 2`,
then the product of the weights is at least `e^{θ b}`. -/
private lemma exp_le_two_pow_mul {δ : ℝ} (hδ : 0 < δ) {b K : ℕ} (hKb : K ≤ b)
    (hK : δ * b < K) :
    Real.exp (δ * Real.log 2 / 2 * b) ≤
      2 ^ K * Real.exp (-(δ * Real.log 2 / 2)) ^ (b - K) := by
  have hlog : 0 < Real.log 2 := Real.log_pos one_lt_two
  have h2 : (2 : ℝ) ^ K = Real.exp (K * Real.log 2) := by
    rw [Real.exp_natCast_mul, Real.exp_log two_pos]
  rw [h2, ← Real.exp_natCast_mul, ← Real.exp_add, Real.exp_le_exp, Nat.cast_sub hKb]
  have h3 := mul_pos (sub_pos.2 hK) hlog
  have h4 := mul_nonneg (mul_nonneg (Nat.cast_nonneg (α := ℝ) K) hδ.le) hlog.le
  linarith

/-- **One residue class**: the probability that more than a proportion `δ` of the `b` times
`r, r + m, …, r + (b - 1) m` are in `{f > L}`, `L = 4 B + 2 D`, is exponentially small in
`b`. -/
private lemma mul_measure_class_le (a : ι) {m : ℕ} {B D : ℝ≥0∞} (hD : 1 ≤ D) {δ : ℝ}
    (hδ : 0 < δ) (hBD : B ≤ (ENNReal.ofReal (Real.exp (δ * Real.log 2 / 2)) - 1) * D)
    (hdrift : ∀ z, ∫⁻ s, W.f a (walk W.T m s z) ∂W.seqMeasure ≤ W.f a z / 4 + B)
    (ν : Measure Z) [IsProbabilityMeasure ν] (r b : ℕ) :
    ENNReal.ofReal (Real.exp (δ * Real.log 2 / 2 * b)) *
        (W.law ν) {p | δ * b < (((Finset.range b).filter fun i =>
          4 * B + 2 * D < W.f a (walk W.T (r + i * m) p.1 p.2)).card : ℝ)} ≤
      ∫⁻ p, W.f a (walk W.T r p.1 p.2) ∂(W.law ν) + D := by
  have hlog : 0 < Real.log 2 := Real.log_pos one_lt_two
  set θ : ℝ := δ * Real.log 2 / 2 with hθdef
  have hθ : 0 < θ := by positivity
  set L : ℝ≥0∞ := 4 * B + 2 * D with hL
  set q : ℝ≥0∞ := ENNReal.ofReal (Real.exp θ) with hq
  set w : ℝ≥0∞ := ENNReal.ofReal (Real.exp (-θ)) with hw
  let ω : Z → ℝ≥0∞ := fun z => if L < W.f a z then 2 else w
  let J : Z → ℝ≥0∞ := fun z => W.f a z + D
  have hJ : Measurable J := (W.measurable_f a).add_const D
  have hω : Measurable ω :=
    Measurable.ite (measurableSet_lt measurable_const (W.measurable_f a)) measurable_const
      measurable_const
  have hq1 : 1 ≤ q := by
    rw [hq, ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (Real.one_le_exp hθ.le)
  have hq0 : q ≠ 0 := (zero_lt_one.trans_le hq1).ne'
  have hqtop : q ≠ ∞ := ENNReal.ofReal_ne_top
  have hwq : w = q⁻¹ := by
    rw [hw, hq, Real.exp_neg, ENNReal.ofReal_inv_of_pos (Real.exp_pos θ)]
  -- the weight inequality `ω · P^m J ≤ J`
  have key : ∀ z, ω z * ∫⁻ s, J (walk W.T m s z) ∂W.seqMeasure ≤ J z := by
    intro z
    have hI : ∫⁻ s, J (walk W.T m s z) ∂W.seqMeasure =
        ∫⁻ s, W.f a (walk W.T m s z) ∂W.seqMeasure + D := by
      simp only [J]
      rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one]
    have hI' : ∫⁻ s, W.f a (walk W.T m s z) ∂W.seqMeasure + D ≤ W.f a z / 4 + B + D := by
      gcongr
      exact hdrift z
    rw [hI]
    by_cases hz : L < W.f a z
    · simp only [ω, hz, ↓reduceIte]
      calc 2 * (∫⁻ s, W.f a (walk W.T m s z) ∂W.seqMeasure + D)
          ≤ 2 * (W.f a z / 4 + B + D) := by gcongr
        _ ≤ W.f a z + D := two_mul_drift_le hz.le
    · simp only [ω, hz, ↓reduceIte]
      rw [hwq, ENNReal.inv_mul_le_iff hq0 hqtop]
      exact hI'.trans (drift_le_mul hq1 hBD)
  have hsm := W.lintegral_prod_weight_le hJ hω key ν r b
  have hprod : Measurable fun p : (ℕ → S) × Z =>
      ∏ i ∈ Finset.range b, ω (walk W.T (r + i * m) p.1 p.2) :=
    Finset.measurable_prod _ fun i _ => hω.comp (W.measurable_walk _)
  have hmarkov := mul_meas_ge_le_lintegral (μ := W.law ν) hprod (ENNReal.ofReal (Real.exp (θ * b)))
  -- on the event, the product of the weights is large
  have hsub : {p : (ℕ → S) × Z | δ * b < (((Finset.range b).filter fun i =>
        L < W.f a (walk W.T (r + i * m) p.1 p.2)).card : ℝ)} ⊆
      {p | ENNReal.ofReal (Real.exp (θ * b)) ≤
        ∏ i ∈ Finset.range b, ω (walk W.T (r + i * m) p.1 p.2)} := by
    intro p hp
    simp only [Set.mem_ofPred_eq] at hp ⊢
    have hKb : ((Finset.range b).filter fun i =>
        L < W.f a (walk W.T (r + i * m) p.1 p.2)).card ≤ b :=
      (Finset.card_filter_le _ _).trans_eq (Finset.card_range b)
    have hcard : ((Finset.range b).filter fun i =>
        ¬ L < W.f a (walk W.T (r + i * m) p.1 p.2)).card =
        b - ((Finset.range b).filter fun i =>
          L < W.f a (walk W.T (r + i * m) p.1 p.2)).card := by
      rw [Finset.filter_not, Finset.card_sdiff_of_subset (Finset.filter_subset _ _),
        Finset.card_range]
    simp only [ω]
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const, hcard, hw,
      ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_pow two_pos.le,
      ← ENNReal.ofReal_pow (Real.exp_pos _).le, ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal (exp_le_two_pow_mul hδ hKb hp)
  calc ENNReal.ofReal (Real.exp (θ * b)) *
        (W.law ν) {p | δ * b < (((Finset.range b).filter fun i =>
          L < W.f a (walk W.T (r + i * m) p.1 p.2)).card : ℝ)}
      ≤ ENNReal.ofReal (Real.exp (θ * b)) * (W.law ν) {p | ENNReal.ofReal (Real.exp (θ * b)) ≤
          ∏ i ∈ Finset.range b, ω (walk W.T (r + i * m) p.1 p.2)} := by
        gcongr
    _ ≤ ∫⁻ p, ∏ i ∈ Finset.range b, ω (walk W.T (r + i * m) p.1 p.2) ∂(W.law ν) := hmarkov
    _ ≤ ∫⁻ p, (∏ i ∈ Finset.range b, ω (walk W.T (r + i * m) p.1 p.2)) *
          J (walk W.T (r + b * m) p.1 p.2) ∂(W.law ν) :=
        lintegral_mono fun p => le_mul_of_one_le_right' (hD.trans le_add_self)
    _ ≤ ∫⁻ p, J (walk W.T r p.1 p.2) ∂(W.law ν) := hsm
    _ = ∫⁻ p, W.f a (walk W.T r p.1 p.2) ∂(W.law ν) + D := by
        simp only [J]
        rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one]

/-! ### Counting over the residue classes -/

/-- The number of `j < N` with `P j` is at most the sum over the residues `r < m` of the
numbers of `i < N / m + 1` with `P (r + i * m)`. -/
private lemma card_filter_le_sum {m : ℕ} (hm : 0 < m) (N : ℕ) (P : ℕ → Prop)
    [DecidablePred P] :
    ((Finset.range N).filter P).card ≤ ∑ r ∈ Finset.range m,
      ((Finset.range (N / m + 1)).filter fun i => P (r + i * m)).card := by
  rw [Finset.card_eq_sum_card_fiberwise (f := fun j => j % m) (t := Finset.range m)
    (fun j _ => Finset.mem_coe.2 (Finset.mem_range.2 (Nat.mod_lt j hm)))]
  refine Finset.sum_le_sum fun r _ => ?_
  refine Finset.card_le_card_of_injOn (fun j => j / m) ?_ ?_
  · intro j hj
    simp only [Finset.coe_filter, Finset.mem_filter, Finset.mem_range, Set.mem_ofPred_eq]
      at hj ⊢
    obtain ⟨⟨hjN, hPj⟩, hjr⟩ := hj
    refine ⟨Nat.lt_succ_of_le (Nat.div_le_div_right hjN.le), ?_⟩
    have : r + j / m * m = j := by rw [← hjr, Nat.mul_comm]; exact Nat.mod_add_div j m
    rwa [this]
  · intro j hj j' hj' h
    simp only [Finset.coe_filter, Finset.mem_filter, Finset.mem_range, Set.mem_ofPred_eq]
      at hj hj'
    simp only at h
    rw [← Nat.mod_add_div j m, ← Nat.mod_add_div j' m, hj.2, hj'.2, h]

/-! ### The occupation estimate -/

/-- **Occupation estimate**: with exponentially small exceptional probability, the walk spends
at most a proportion `δ` of the first `N` steps in `{f a > L}`; uniformly in `N` and in the
admissible starting distribution. -/
theorem occupation (a : ι) {δ : ℝ} (hδ : 0 < δ) (Cb : ι → ℝ≥0∞) (hCb : ∀ a, Cb a ≠ ∞) :
    ∃ L : ℝ≥0∞, L ≠ ∞ ∧ ∃ C c : ℝ, 0 < c ∧ ∀ (N : ℕ) (ν : Measure Z), IsProbabilityMeasure ν →
      W.Admissible Cb N ν →
      (W.law ν).real {p | δ * N <
        (((Finset.range N).filter fun j => L < W.f a (walk W.T j p.1 p.2)).card : ℝ)} ≤
        C * Real.exp (-c * N) := by
  obtain ⟨m, hm, B, hB, hdrift⟩ := W.drift a
  have hm0 : 0 < m := hm
  have hmR : (0 : ℝ) < m := Nat.cast_pos.2 hm0
  have hlog : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hδ' : 0 < δ / 2 := half_pos hδ
  set θ : ℝ := δ / 2 * Real.log 2 / 2 with hθdef
  have hθ : 0 < θ := by positivity
  set q : ℝ≥0∞ := ENNReal.ofReal (Real.exp θ) with hq
  have hq1 : 1 < q := by
    rw [hq, ← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff (Real.exp_pos θ)).2 (Real.one_lt_exp_iff.2 hθ)
  have hq0 : q - 1 ≠ 0 := (tsub_pos_of_lt hq1).ne'
  have hqtop : q - 1 ≠ ∞ := ENNReal.sub_ne_top ENNReal.ofReal_ne_top
  set D : ℝ≥0∞ := 1 + B / (q - 1) with hDdef
  have hD1 : 1 ≤ D := le_self_add
  have hD : D ≠ ∞ := ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top, ENNReal.div_ne_top hB hq0⟩
  have hBD : B ≤ (q - 1) * D := by
    rw [hDdef, mul_add, ENNReal.mul_div_cancel hq0 hqtop]
    exact le_add_self
  have hX : Cb a + D ≠ ∞ := ENNReal.add_ne_top.2 ⟨hCb a, hD⟩
  refine ⟨4 * B + 2 * D, by finiteness, Real.exp θ + m * (Cb a + D).toReal, θ / m,
    by positivity, ?_⟩
  intro N ν hν hadm
  have hX0 : 0 ≤ (m : ℝ) * (Cb a + D).toReal := by positivity
  rcases lt_or_ge N m with hN | hN
  · -- few steps: the trivial bound
    have hNR : (N : ℝ) ≤ m := Nat.cast_le.2 hN.le
    have h1 : (1 : ℝ) ≤ Real.exp θ * Real.exp (-(θ / m) * N) := by
      rw [← Real.exp_add]
      refine Real.one_le_exp ?_
      have : θ / m * N ≤ θ := by
        rw [div_mul_eq_mul_div, div_le_iff₀ hmR]
        exact mul_le_mul_of_nonneg_left hNR hθ.le
      linarith
    calc (W.law ν).real _ ≤ 1 := measureReal_le_one
      _ ≤ Real.exp θ * Real.exp (-(θ / m) * N) := h1
      _ ≤ (Real.exp θ + m * (Cb a + D).toReal) * Real.exp (-(θ / m) * N) := by
          gcongr
          linarith
  · -- many steps: union bound over the residue classes
    set b : ℕ := N / m + 1 with hb
    have hbN : (N : ℝ) < m * b := by
      have := Nat.lt_mul_div_succ N hm0
      exact_mod_cast this
    have hbN' : (m : ℝ) * b ≤ 2 * N := by
      have h1 : m * (N / m) ≤ N := Nat.mul_div_le N m
      have h2 : m * b ≤ 2 * N := by rw [hb]; nlinarith
      exact_mod_cast h2
    set A : ℕ → Set ((ℕ → S) × Z) := fun r => {p | δ / 2 * b < (((Finset.range b).filter fun i =>
      4 * B + 2 * D < W.f a (walk W.T (r + i * m) p.1 p.2)).card : ℝ)} with hA
    have hsub : {p : (ℕ → S) × Z | δ * N < (((Finset.range N).filter fun j =>
        4 * B + 2 * D < W.f a (walk W.T j p.1 p.2)).card : ℝ)} ⊆ ⋃ r ∈ Finset.range m, A r := by
      intro p hp
      simp only [Set.mem_ofPred_eq] at hp
      by_contra hcon
      simp only [Set.mem_iUnion, exists_prop, not_exists, not_and, hA, Set.mem_ofPred_eq,
        not_lt] at hcon
      have hle := card_filter_le_sum hm0 N
        (fun j => 4 * B + 2 * D < W.f a (walk W.T j p.1 p.2))
      have hle' : (((Finset.range N).filter fun j =>
          4 * B + 2 * D < W.f a (walk W.T j p.1 p.2)).card : ℝ) ≤
          ∑ r ∈ Finset.range m, (((Finset.range b).filter fun i =>
            4 * B + 2 * D < W.f a (walk W.T (r + i * m) p.1 p.2)).card : ℝ) := by
        exact_mod_cast hle
      have hsum : ∑ r ∈ Finset.range m, (((Finset.range b).filter fun i =>
            4 * B + 2 * D < W.f a (walk W.T (r + i * m) p.1 p.2)).card : ℝ) ≤
          ∑ _r ∈ Finset.range m, δ / 2 * b := Finset.sum_le_sum fun r hr => hcon r hr
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
      have h5 : (m : ℝ) * (δ / 2 * b) ≤ δ * N := by
        have := mul_le_mul_of_nonneg_left hbN' hδ'.le
        linarith
      linarith
    have hclass : ∀ r ∈ Finset.range m,
        (W.law ν).real (A r) ≤ (Cb a + D).toReal * Real.exp (-(θ / m) * N) := by
      intro r hr
      have hrN : r ≤ N := (Finset.mem_range.1 hr).le.trans hN
      have h1 := W.mul_measure_class_le a hD1 hδ' hBD (fun z => hdrift z) ν r b
      have h2 : ENNReal.ofReal (Real.exp (θ * b)) * (W.law ν) (A r) ≤ Cb a + D :=
        h1.trans (add_le_add_left (hadm r hrN a) D)
      have h3 := ENNReal.toReal_mono hX h2
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le] at h3
      have h4 : Real.exp (-(θ * b)) ≤ Real.exp (-(θ / m) * N) := by
        rw [Real.exp_le_exp]
        have : θ / m * N ≤ θ * b := by
          rw [div_mul_eq_mul_div, div_le_iff₀ hmR, mul_assoc]
          exact mul_le_mul_of_nonneg_left (by linarith) hθ.le
        linarith
      have h5 : (W.law ν).real (A r) = Real.exp (-(θ * b)) *
          (Real.exp (θ * b) * ((W.law ν) (A r)).toReal) := by
        rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
        rfl
      rw [h5]
      calc Real.exp (-(θ * b)) * (Real.exp (θ * b) * ((W.law ν) (A r)).toReal)
          ≤ Real.exp (-(θ * b)) * (Cb a + D).toReal := by gcongr
        _ ≤ Real.exp (-(θ / m) * N) * (Cb a + D).toReal := by gcongr
        _ = (Cb a + D).toReal * Real.exp (-(θ / m) * N) := mul_comm _ _
    calc (W.law ν).real _ ≤ (W.law ν).real (⋃ r ∈ Finset.range m, A r) :=
          measureReal_mono hsub (measure_ne_top _ _)
      _ ≤ ∑ r ∈ Finset.range m, (W.law ν).real (A r) := measureReal_biUnion_finset_le _ _
      _ ≤ ∑ _r ∈ Finset.range m, (Cb a + D).toReal * Real.exp (-(θ / m) * N) :=
          Finset.sum_le_sum hclass
      _ = m * (Cb a + D).toReal * Real.exp (-(θ / m) * N) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_assoc]
      _ ≤ (Real.exp θ + m * (Cb a + D).toReal) * Real.exp (-(θ / m) * N) := by
          gcongr
          linarith [Real.exp_pos θ]

end WalkSetup

end RationalBilliards
