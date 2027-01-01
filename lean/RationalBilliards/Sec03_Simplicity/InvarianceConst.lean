/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec03_Simplicity.InvarianceRescale
import Mathlib.MeasureTheory.Measure.Portmanteau

/-!
# The invariance lemma (Lemma 3.2): from independence to constancy

In the setting of `RationalBilliards.InvarianceDefs`, `S.mker (x, s)` is the conditional law of `v`
given `(X, s) = (x, s)` and `S.kap x` is the joint law of `(s, v)` given `X = x`, with `s` uniform
on `[0, 1)`.  The main result, `InvarianceSetup.ae_const_of_indep`, says: if for every block length
`b` and every Borel set `A` whose boundary is null for the law `S.mbar` of `v`, the digit block
`⌊2^b s⌋` is independent of the event `v ∈ A` given `X = x` for almost every `x`, then
`S.mker (x, s)` does not depend on `s`, almost everywhere.

The idea:

* a compact metric space carries a countable π-system of open sets generating the Borel
  σ-algebra, all of whose members have `S.mbar`-null boundary
  (`exists_countable_piSystem_null_frontier`): finite intersections of balls around the points of
  a dense sequence, with radii chosen outside the countable set of radii whose sphere is charged;
* for such a set `A` and almost every `x`, the function `f s = S.mker (x, s) A` has integral
  `2^{-b} ∫ f` over each dyadic interval `[i/2^b, (i+1)/2^b)`; since the intervals with dyadic
  endpoints form a π-system generating the Borel σ-algebra of `ℝ`, the measures `f · lam` and
  `(∫ f) · lam` coincide, so `f` is almost everywhere constant (`ae_eq_const_of_dyadic`);
* two probability measures which agree on a generating π-system are equal, and by countability
  the exceptional null sets can be chosen independently of `A`.
-/

open MeasureTheory ProbabilityTheory Filter Topology Set TopologicalSpace
open scoped NNReal ENNReal

namespace RationalBilliards

/-! ### Functions with prescribed integrals over dyadic intervals -/

/-- The dyadic rationals. -/
private def dyadic : Set ℝ := {x | ∃ (b : ℕ) (k : ℤ), x = k / 2 ^ b}

private lemma dense_dyadic : Dense dyadic := by
  refine dense_of_exists_between fun x y hxy => ?_
  obtain ⟨b, hb⟩ := exists_pow_lt_of_lt_one (sub_pos.2 hxy) (by norm_num : (1 / 2 : ℝ) < 1)
  have h2 : (0 : ℝ) < 2 ^ b := by positivity
  refine ⟨((⌊(2 : ℝ) ^ b * x⌋ + 1 : ℤ) : ℝ) / 2 ^ b, ⟨b, ⌊(2 : ℝ) ^ b * x⌋ + 1, rfl⟩, ?_, ?_⟩
  · rw [lt_div_iff₀ h2, mul_comm]
    push_cast
    exact Int.lt_floor_add_one _
  · rw [div_lt_iff₀ h2]
    push_cast
    have h1 := Int.floor_le ((2 : ℝ) ^ b * x)
    have h3 : (1 / 2 : ℝ) ^ b * 2 ^ b = 1 := by
      rw [← mul_pow]
      norm_num
    nlinarith

/-- Two measures which agree on the dyadic intervals of level `b` agree on the unions of
consecutive dyadic intervals of level `b`. -/
private lemma measure_Ico_dyadic {μ₁ μ₂ : Measure ℝ} (b : ℕ)
    (h : ∀ k : ℤ, μ₁ (Ico ((k : ℝ) / 2 ^ b) (((k : ℝ) + 1) / 2 ^ b)) =
      μ₂ (Ico ((k : ℝ) / 2 ^ b) (((k : ℝ) + 1) / 2 ^ b))) (a : ℤ) (n : ℕ) :
    μ₁ (Ico ((a : ℝ) / 2 ^ b) (((a : ℝ) + n) / 2 ^ b)) =
      μ₂ (Ico ((a : ℝ) / 2 ^ b) (((a : ℝ) + n) / 2 ^ b)) := by
  have h2 : (0 : ℝ) < 2 ^ b := by positivity
  induction n with
  | zero => simp
  | succ n ih =>
    have hsplit : Ico ((a : ℝ) / 2 ^ b) (((a : ℝ) + (n + 1 : ℕ)) / 2 ^ b) =
        Ico ((a : ℝ) / 2 ^ b) (((a : ℝ) + n) / 2 ^ b) ∪
          Ico (((a + n : ℤ) : ℝ) / 2 ^ b) ((((a + n : ℤ) : ℝ) + 1) / 2 ^ b) := by
      push_cast
      rw [Ico_union_Ico_eq_Ico, add_assoc]
      · exact div_le_div_of_nonneg_right (by linarith [n.cast_nonneg (α := ℝ)]) h2.le
      · exact div_le_div_of_nonneg_right (by linarith) h2.le
    have hdisj : Disjoint (Ico ((a : ℝ) / 2 ^ b) (((a : ℝ) + n) / 2 ^ b))
        (Ico (((a + n : ℤ) : ℝ) / 2 ^ b) ((((a + n : ℤ) : ℝ) + 1) / 2 ^ b)) := by
      push_cast
      rw [Ico_disjoint_Ico]
      exact le_trans (min_le_left _ _) (le_max_right _ _)
    rw [hsplit, measure_union hdisj measurableSet_Ico, measure_union hdisj measurableSet_Ico, ih,
      h (a + n)]

/-- A function on `[0, 1)` whose integral over every dyadic interval `[i/2^b, (i+1)/2^b)` is
`2^{-b} c` is almost everywhere equal to `c`. -/
private lemma ae_eq_const_of_dyadic {f : ℝ → ℝ≥0∞} (hf : Measurable f) {c : ℝ≥0∞} (hc : c ≠ ∞)
    (hfc : ∫⁻ s, f s ∂lam = c)
    (h : ∀ (b i : ℕ), i < 2 ^ b →
      ∫⁻ s in Ico ((i : ℝ) / 2 ^ b) (((i : ℝ) + 1) / 2 ^ b), f s = ((2 : ℝ≥0∞) ^ b)⁻¹ * c) :
    f =ᵐ[lam] fun _ => c := by
  have hfi : ∫⁻ s, f s ∂lam ≠ ∞ := by
    rw [hfc]
    exact hc
  have : IsFiniteMeasure (lam.withDensity f) := isFiniteMeasure_withDensity hfi
  refine (withDensity_eq_iff hf.aemeasurable aemeasurable_const hfi).1 ?_
  -- the two measures agree on the dyadic intervals of each level
  have key : ∀ (b : ℕ) (k : ℤ),
      lam.withDensity f (Ico ((k : ℝ) / 2 ^ b) (((k : ℝ) + 1) / 2 ^ b)) =
        lam.withDensity (fun _ => c) (Ico ((k : ℝ) / 2 ^ b) (((k : ℝ) + 1) / 2 ^ b)) := by
    intro b k
    have h2 : (0 : ℝ) < 2 ^ b := by positivity
    rw [withDensity_const, smul_apply, smul_eq_mul]
    by_cases hk : 0 ≤ k ∧ k < 2 ^ b
    · obtain ⟨hk0, hk1⟩ := hk
      lift k to ℕ using hk0
      have hk2 : k < 2 ^ b := by exact_mod_cast hk1
      have hk3 : ((k : ℝ) + 1) ≤ 2 ^ b := by exact_mod_cast hk2
      have hsub : Ico ((k : ℝ) / 2 ^ b) (((k : ℝ) + 1) / 2 ^ b) ∩ Ico 0 1 =
          Ico ((k : ℝ) / 2 ^ b) (((k : ℝ) + 1) / 2 ^ b) :=
        inter_eq_left.2 (Ico_subset_Ico (by positivity) ((div_le_one h2).2 hk3))
      simp only [Int.cast_natCast]
      rw [withDensity_apply _ measurableSet_Ico, lam, Measure.restrict_restrict measurableSet_Ico,
        Measure.restrict_apply measurableSet_Ico, hsub, h b k hk2, Real.volume_Ico]
      have : ((k : ℝ) + 1) / 2 ^ b - (k : ℝ) / 2 ^ b = ((2 : ℝ) ^ b)⁻¹ := by ring
      rw [this, ENNReal.ofReal_inv_of_pos h2, ENNReal.ofReal_pow (by norm_num), mul_comm]
      simp
    · have hlam : lam (Ico ((k : ℝ) / 2 ^ b) (((k : ℝ) + 1) / 2 ^ b)) = 0 := by
        have hempty : Ico ((k : ℝ) / 2 ^ b) (((k : ℝ) + 1) / 2 ^ b) ∩ Ico 0 1 = ∅ := by
          ext s
          simp only [mem_inter_iff, mem_Ico, mem_empty_iff_false, iff_false, not_and, not_lt,
            and_imp, div_le_iff₀ h2, lt_div_iff₀ h2]
          intro h1 h3 h4
          by_contra h5
          rw [not_le] at h5
          apply hk
          constructor
          · by_contra h6
            have h7 : k + 1 ≤ 0 := by omega
            have h8 : (k : ℝ) + 1 ≤ 0 := by exact_mod_cast h7
            nlinarith
          · have h8 : (k : ℝ) < 2 ^ b := by nlinarith
            exact_mod_cast h8
        rw [lam, Measure.restrict_apply measurableSet_Ico, hempty, measure_empty]
      rw [withDensity_absolutelyContinuous _ _ hlam, hlam, mul_zero]
  -- hence on the π-system of intervals with dyadic endpoints, which generates the Borel sets
  refine ext_of_generate_finite _
    (BorelSpace.measurable_eq.trans dense_dyadic.borel_eq_generateFrom_Ico_mem)
    (isPiSystem_Ico_mem dyadic dyadic) ?_ ?_
  · rintro _ ⟨l, ⟨b, k, rfl⟩, u, ⟨b', k', rfl⟩, hlu, rfl⟩
    have h2 : (0 : ℝ) < 2 ^ b := by positivity
    have h2' : (0 : ℝ) < 2 ^ b' := by positivity
    have e1 : (k : ℝ) / 2 ^ b = ((k * 2 ^ b' : ℤ) : ℝ) / 2 ^ (b + b') := by
      push_cast
      rw [pow_add]
      field_simp
    have hlt : k * 2 ^ b' < k' * 2 ^ b := by
      rw [div_lt_div_iff₀ h2 h2'] at hlu
      exact_mod_cast hlu
    have e2 : (k' : ℝ) / 2 ^ b' =
        (((k * 2 ^ b' : ℤ) : ℝ) + ((k' * 2 ^ b - k * 2 ^ b').toNat : ℕ)) / 2 ^ (b + b') := by
      have h3 : (((k' * 2 ^ b - k * 2 ^ b').toNat : ℕ) : ℤ) = k' * 2 ^ b - k * 2 ^ b' :=
        Int.toNat_of_nonneg (by omega)
      have h4 : (((k' * 2 ^ b - k * 2 ^ b').toNat : ℕ) : ℝ) =
          (k' : ℝ) * 2 ^ b - (k : ℝ) * 2 ^ b' := by
        exact_mod_cast congrArg (Int.cast (R := ℝ)) h3
      rw [h4]
      push_cast
      rw [pow_add]
      field_simp
      ring
    rw [e1, e2]
    exact measure_Ico_dyadic _ (key _) _ _
  · rw [withDensity_apply _ MeasurableSet.univ, withDensity_apply _ MeasurableSet.univ,
      Measure.restrict_univ, hfc, lintegral_const, measure_univ, mul_one]

/-! ### A countable π-system of sets with null boundary -/

/-- A finite measure on a separable metric space admits a countable π-system of open sets with
null boundary which generates the Borel σ-algebra. -/
private lemma exists_countable_piSystem_null_frontier {Y : Type*} [PseudoMetricSpace Y]
    [SecondCountableTopology Y] [Nonempty Y] [MeasurableSpace Y] [BorelSpace Y] (m : Measure Y)
    [IsFiniteMeasure m] :
    ∃ C : Set (Set Y), C.Countable ∧ IsPiSystem C ∧ ‹MeasurableSpace Y› = .generateFrom C ∧
      ∀ A ∈ C, IsOpen A ∧ m (frontier A) = 0 := by
  -- radii in `(1/(k+2), 1/(k+1))` whose spheres around the points of a dense sequence are null
  have hr : ∀ n k : ℕ, ∃ r ∈ Ioo (1 / ((k : ℝ) + 2)) (1 / ((k : ℝ) + 1)),
      m (frontier (Metric.ball (denseSeq Y n) r)) = 0 := by
    intro n k
    have hlt : 1 / ((k : ℝ) + 2) < 1 / ((k : ℝ) + 1) :=
      one_div_lt_one_div_of_lt (by positivity) (by linarith)
    simpa only [Metric.thickening_singleton] using
      exists_null_frontier_thickening m {denseSeq Y n} hlt
  choose r hr1 hr2 using hr
  let B : ℕ × ℕ → Set Y := fun a => Metric.ball (denseSeq Y a.1) (r a.1 a.2)
  have hBopen : ∀ a, IsOpen (B a) := fun a => Metric.isOpen_ball
  -- these balls form a basis of the topology
  have hbasis : IsTopologicalBasis (range B) := by
    refine isTopologicalBasis_of_isOpen_of_nhds ?_ ?_
    · rintro _ ⟨a, rfl⟩
      exact hBopen a
    · intro y u hyu hu
      obtain ⟨ε, hε, hεu⟩ := Metric.isOpen_iff.1 hu y hyu
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt (half_pos hε)
      have hk2 : 1 / ((k : ℝ) + 2) < 1 / ((k : ℝ) + 1) :=
        one_div_lt_one_div_of_lt (by positivity) (by linarith)
      obtain ⟨n, hn⟩ := (denseRange_denseSeq Y).exists_dist_lt y
        (show 0 < 1 / ((k : ℝ) + 2) by positivity)
      refine ⟨B (n, k), ⟨(n, k), rfl⟩, Metric.mem_ball.2 (hn.trans (hr1 n k).1), fun z hz => ?_⟩
      apply hεu
      have hz' : dist z (denseSeq Y n) < r n k := hz
      rw [Metric.mem_ball]
      have h1 := dist_triangle z (denseSeq Y n) y
      have h2 : dist (denseSeq Y n) y < 1 / ((k : ℝ) + 2) := by
        rw [dist_comm]
        exact hn
      have h3 := (hr1 n k).2
      linarith
  have hgenB : ‹MeasurableSpace Y› = .generateFrom (range B) :=
    BorelSpace.measurable_eq.trans hbasis.borel_eq_generateFrom
  -- pass to finite intersections
  refine ⟨range fun F : Finset (ℕ × ℕ) => ⋂ a ∈ F, B a, countable_range _, ?_, ?_, ?_⟩
  · rintro _ ⟨F, rfl⟩ _ ⟨F', rfl⟩ -
    exact ⟨F ∪ F', Finset.set_biInter_inter F F' B⟩
  · refine le_antisymm ?_ (MeasurableSpace.generateFrom_le ?_)
    · rw [hgenB]
      refine MeasurableSpace.generateFrom_mono ?_
      rintro _ ⟨a, rfl⟩
      exact ⟨{a}, Finset.set_biInter_singleton a B⟩
    · rintro _ ⟨F, rfl⟩
      exact (isOpen_biInter_finset fun a _ => hBopen a).measurableSet
  · rintro _ ⟨F, rfl⟩
    have hnull : ∀ F : Finset (ℕ × ℕ), m (frontier (⋂ a ∈ F, B a)) = 0 := by
      intro F
      induction F using Finset.induction_on with
      | empty => simp
      | insert a F _ ih =>
        rw [Finset.set_biInter_insert]
        refine measure_mono_null ((frontier_inter_subset _ _).trans ?_)
          (measure_union_null (hr2 a.1 a.2) ih)
        exact union_subset_union inter_subset_left inter_subset_right
    exact ⟨isOpen_biInter_finset fun a _ => hBopen a, hnull F⟩

namespace InvarianceSetup

variable {Ω Y : Type*} [MeasurableSpace Ω] [MetricSpace Y] [MeasurableSpace Y]
  (S : InvarianceSetup Ω Y)

/-! ### The conditional law of `v` on a set with null boundary -/

private lemma dig_zero (b : ℕ) (s : ℝ) : dig b 0 s = pref b s := by
  apply Fin.ext
  change ⌊(2 : ℝ) ^ (0 + b) * s⌋₊ % 2 ^ b = ⌊(2 : ℝ) ^ b * s⌋₊ % 2 ^ b
  rw [Nat.zero_add]

/-- Under `S.kap x`, the probability of `v ∈ A` is the average of `S.mker (x, s) A` over `s`. -/
lemma kap_snd (x : Ω) {A : Set Y} (hA : MeasurableSet A) :
    S.kap x {p : ℝ × Y | p.2 ∈ A} = ∫⁻ s, S.mker (x, s) A ∂lam := by
  have hA' : MeasurableSet {p : ℝ × Y | p.2 ∈ A} := measurable_snd hA
  rw [S.kap_apply x hA']
  rfl

/-- Under `S.kap x`, the probability that `s` has prefix `i` and `v ∈ A` is the integral of
`S.mker (x, s) A` over the dyadic interval `[i/2^b, (i+1)/2^b)`. -/
lemma kap_pref_inter (x : Ω) (b : ℕ) (i : Fin (2 ^ b)) {A : Set Y} (hA : MeasurableSet A) :
    S.kap x ({p : ℝ × Y | pref b p.1 = i} ∩ {p | p.2 ∈ A}) =
      ∫⁻ s in Ico (((i : ℕ) : ℝ) / 2 ^ b) ((((i : ℕ) : ℝ) + 1) / 2 ^ b), S.mker (x, s) A := by
  have hA' : MeasurableSet {p : ℝ × Y | p.2 ∈ A} := measurable_snd hA
  rw [S.kap_apply x ((measurableSet_pref_fst b i).inter hA'), ← pref_inter_Ico,
    ← Measure.restrict_restrict (measurableSet_pref b i), ← lam,
    ← lintegral_indicator (measurableSet_pref b i)]
  refine lintegral_congr fun s => ?_
  by_cases hs : pref b s = i
  · rw [indicator_of_mem (show s ∈ {s : ℝ | pref b s = i} from hs)]
    congr 1
    ext v
    simp [hs]
  · rw [indicator_of_notMem (show s ∉ {s : ℝ | pref b s = i} from hs)]
    have : Prod.mk s ⁻¹' ({p : ℝ × Y | pref b p.1 = i} ∩ {p | p.2 ∈ A}) = ∅ := by
      ext v
      simp [hs]
    rw [this, measure_empty]

/-- If the digit blocks `⌊2^b s⌋` are independent of the event `v ∈ A` given `X = x`, then
`S.mker (x, s) A` does not depend on `s`. -/
private lemma ae_ae_mker_eq {A : Set Y} (hA : MeasurableSet A)
    (hindep : ∀ (b : ℕ) (i : Fin (2 ^ b)), ∀ᵐ x ∂S.μ,
      S.kap x ({p : ℝ × Y | dig b 0 p.1 = i} ∩ {p | p.2 ∈ A}) =
        S.kap x {p : ℝ × Y | dig b 0 p.1 = i} * S.kap x {p : ℝ × Y | p.2 ∈ A}) :
    ∀ᵐ x ∂S.μ, ∀ᵐ s ∂lam, S.mker (x, s) A = S.kap x {p : ℝ × Y | p.2 ∈ A} := by
  have h1 : ∀ᵐ x ∂S.μ, ∀ (b : ℕ) (i : Fin (2 ^ b)),
      S.kap x ({p : ℝ × Y | dig b 0 p.1 = i} ∩ {p | p.2 ∈ A}) =
        S.kap x {p : ℝ × Y | dig b 0 p.1 = i} * S.kap x {p : ℝ × Y | p.2 ∈ A} :=
    ae_all_iff.2 fun b => ae_all_iff.2 fun i => hindep b i
  filter_upwards [h1] with x hx
  have hf : Measurable fun s : ℝ => S.mker (x, s) A :=
    (S.mker.measurable_coe hA).comp measurable_prodMk_left
  refine ae_eq_const_of_dyadic hf (measure_ne_top _ _) (S.kap_snd x hA).symm fun b i hi => ?_
  have h := hx b ⟨i, hi⟩
  simp only [dig_zero] at h
  rw [S.kap_pref_inter x b ⟨i, hi⟩ hA, S.kap_pref] at h
  exact h

/-! ### The main result -/

/-- If, for every block length `b` and every Borel set `A ⊆ Y` whose boundary is null for the law
`S.mbar` of `v`, the digit block `⌊2^b s⌋` and the event `v ∈ A` are independent given `X = x`
for almost every `x`, then the conditional law `S.mker (x, s)` of `v` given `(x, s)` does not
depend on `s`, almost everywhere. -/
theorem ae_const_of_indep {Ω Y : Type*} [MeasurableSpace Ω] [MetricSpace Y] [CompactSpace Y]
    [MeasurableSpace Y] [BorelSpace Y] (S : InvarianceSetup Ω Y)
    (hindep : ∀ (b : ℕ) (A : Set Y), MeasurableSet A → S.mbar (frontier A) = 0 →
      ∀ i : Fin (2 ^ b), ∀ᵐ x ∂S.μ,
        S.kap x ({p : ℝ × Y | dig b 0 p.1 = i} ∩ {p | p.2 ∈ A}) =
          S.kap x {p : ℝ × Y | dig b 0 p.1 = i} * S.kap x {p : ℝ × Y | p.2 ∈ A}) :
    ∃ M : Ω → MeasureTheory.Measure Y, ∀ᵐ p ∂(S.μ.prod lam), S.mker p = M p.1 := by
  refine ⟨fun x => (S.kap x).map Prod.snd, ?_⟩
  rcases isEmpty_or_nonempty Y with hY | hY
  · exact Eventually.of_forall fun p => Subsingleton.elim _ _
  have hfin : IsFiniteMeasure S.mbar := by
    unfold mbar
    infer_instance
  obtain ⟨C, hCc, hCpi, hCgen, hC⟩ := exists_countable_piSystem_null_frontier S.mbar
  have hCm : ∀ A ∈ C, MeasurableSet A := fun A hA => (hC A hA).1.measurableSet
  -- the set of `(x, s)` at which the two measures agree on the π-system is measurable
  have hset : MeasurableSet
      {p : Ω × ℝ | ∀ A ∈ C, S.mker p A = S.kap p.1 {q : ℝ × Y | q.2 ∈ A}} := by
    have : {p : Ω × ℝ | ∀ A ∈ C, S.mker p A = S.kap p.1 {q : ℝ × Y | q.2 ∈ A}} =
        ⋂ A ∈ C, {p : Ω × ℝ | S.mker p A = S.kap p.1 {q : ℝ × Y | q.2 ∈ A}} := by
      ext p
      simp
    rw [this]
    exact MeasurableSet.biInter hCc fun A hA => measurableSet_eq_fun
      (S.mker.measurable_coe (hCm A hA))
      ((S.kap.measurable_coe (measurable_snd (hCm A hA))).comp measurable_fst)
  have hae : ∀ᵐ p ∂(S.μ.prod lam),
      ∀ A ∈ C, S.mker p A = S.kap p.1 {q : ℝ × Y | q.2 ∈ A} := by
    rw [Measure.ae_prod_iff_ae_ae hset]
    have h1 : ∀ᵐ x ∂S.μ, ∀ A ∈ C, ∀ᵐ s ∂lam,
        S.mker (x, s) A = S.kap x {q : ℝ × Y | q.2 ∈ A} :=
      (ae_ball_iff hCc).2 fun A hA =>
        S.ae_ae_mker_eq (hCm A hA) fun b i => hindep b A (hCm A hA) (hC A hA).2 i
    filter_upwards [h1] with x hx
    exact (ae_ball_iff hCc).2 hx
  filter_upwards [hae] with p hp
  refine ext_of_generate_finite C hCgen hCpi (fun A hA => ?_) (by rw [measure_univ, measure_univ])
  rw [Measure.map_apply measurable_snd (hCm A hA)]
  exact hp A hA

end InvarianceSetup

end RationalBilliards
