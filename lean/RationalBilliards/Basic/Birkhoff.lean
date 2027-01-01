/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec01_Theorems.HorocycleErgodicity
import RationalBilliards.Sec03_Simplicity.Basic
import Mathlib.Dynamics.BirkhoffSum.Average
import Mathlib.Dynamics.Ergodic.Function
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.MeasureTheory.MeasurableSpace.Invariants
import Mathlib.MeasureTheory.Measure.Portmanteau

/-!
# Birkhoff's pointwise ergodic theorem

The maximal ergodic theorem (`setIntegral_birkhoffSum_pos_nonneg`, Garsia's proof) and the
pointwise ergodic theorem for measure-preserving maps and for jointly measurable measure-preserving
flows (`ae_tendsto_flowLimit`, `ae_tendsto_flowAverage_integral`), with the case of the horocycle
flow of an ergodic probability measure (`ae_tendsto_horocycleAverage_integral`).
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal BoundedContinuousFunction MatrixGroups

namespace RationalBilliards

variable {α : Type*} {T : α → α}

/-- `birkhoffMaxSum T g n x = max_{0 ≤ k ≤ n} birkhoffSum T g k x`, defined by recursion. -/
noncomputable def birkhoffMaxSum (T : α → α) (g : α → ℝ) : ℕ → α → ℝ
  | 0 => fun _ => 0
  | n + 1 => fun x => max 0 (g x + birkhoffMaxSum T g n (T x))

variable {g : α → ℝ}

lemma birkhoffMaxSum_nonneg (n : ℕ) (x : α) : 0 ≤ birkhoffMaxSum T g n x := by
  cases n with
  | zero => exact le_rfl
  | succ n => exact le_max_left _ _

lemma birkhoffMaxSum_le_succ (n : ℕ) (x : α) :
    birkhoffMaxSum T g n x ≤ birkhoffMaxSum T g (n + 1) x := by
  induction n generalizing x with
  | zero => exact le_max_left _ _
  | succ n ih =>
    show max 0 (g x + birkhoffMaxSum T g n (T x)) ≤ max 0 (g x + birkhoffMaxSum T g (n + 1) (T x))
    gcongr
    exact ih _

lemma birkhoffSum_le_birkhoffMaxSum {k n : ℕ} (h : k ≤ n) (x : α) :
    birkhoffSum T g k x ≤ birkhoffMaxSum T g n x := by
  induction n generalizing k x with
  | zero =>
    obtain rfl : k = 0 := by omega
    simp [birkhoffMaxSum]
  | succ n ih =>
    rcases k with _ | k
    · simpa using birkhoffMaxSum_nonneg (T := T) (g := g) (n + 1) x
    · rw [birkhoffSum_succ']
      exact (add_le_add_right (ih (by omega) (T x)) _).trans (le_max_right _ _)

lemma exists_birkhoffMaxSum_eq (n : ℕ) (x : α) :
    ∃ k ≤ n, birkhoffMaxSum T g n x = birkhoffSum T g k x := by
  induction n generalizing x with
  | zero => exact ⟨0, le_rfl, by simp [birkhoffMaxSum]⟩
  | succ n ih =>
    obtain ⟨k, hk, hkx⟩ := ih (T x)
    show ∃ k ≤ n + 1, max 0 (g x + birkhoffMaxSum T g n (T x)) = birkhoffSum T g k x
    rcases le_total 0 (g x + birkhoffMaxSum T g n (T x)) with h | h
    · refine ⟨k + 1, by omega, ?_⟩
      rw [max_eq_right h, birkhoffSum_succ', hkx]
      rfl
    · exact ⟨0, by omega, by simp [max_eq_left h]⟩

lemma birkhoffMaxSum_le_indicator_add (n : ℕ) (x : α) :
    birkhoffMaxSum T g n x ≤
      {y | 0 < birkhoffMaxSum T g n y}.indicator g x + birkhoffMaxSum T g n (T x) := by
  by_cases hx : 0 < birkhoffMaxSum T g n x
  · rw [indicator_of_mem (show x ∈ {y | 0 < birkhoffMaxSum T g n y} from hx)]
    have h1 := birkhoffMaxSum_le_succ (T := T) (g := g) n x
    have h2 : birkhoffMaxSum T g (n + 1) x = max 0 (g x + birkhoffMaxSum T g n (T x)) := rfl
    rw [h2] at h1
    rcases le_total 0 (g x + birkhoffMaxSum T g n (T x)) with h | h
    · rwa [max_eq_right h] at h1
    · rw [max_eq_left h] at h1; linarith
  · rw [indicator_of_notMem (show x ∉ {y | 0 < birkhoffMaxSum T g n y} from hx)]
    have := birkhoffMaxSum_nonneg (T := T) (g := g) n (T x)
    linarith

variable [MeasurableSpace α] {μ : Measure α}

lemma measurable_birkhoffMaxSum (hT : Measurable T) (hg : Measurable g) (n : ℕ) :
    Measurable (birkhoffMaxSum T g n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih => exact measurable_const.max (hg.add (ih.comp hT))

lemma integrable_birkhoffMaxSum (hT : MeasurePreserving T μ μ) (hg : Measurable g)
    (hgi : Integrable g μ) (n : ℕ) : Integrable (birkhoffMaxSum T g n) μ := by
  induction n with
  | zero => exact integrable_zero _ _ _
  | succ n ih =>
    have h2 : Integrable (fun x => g x + birkhoffMaxSum T g n (T x)) μ :=
      hgi.add (hT.integrable_comp_of_integrable ih)
    refine Integrable.mono' h2.abs
      (measurable_birkhoffMaxSum hT.measurable hg (n + 1)).aestronglyMeasurable
      (ae_of_all _ fun x => ?_)
    show ‖max 0 (g x + birkhoffMaxSum T g n (T x))‖ ≤ |g x + birkhoffMaxSum T g n (T x)|
    rw [Real.norm_eq_abs]
    rcases le_total 0 (g x + birkhoffMaxSum T g n (T x)) with h | h
    · rw [max_eq_right h]
    · rw [max_eq_left h]; simp

lemma setIntegral_birkhoffMaxSum_nonneg (hT : MeasurePreserving T μ μ) (hg : Measurable g)
    (hgi : Integrable g μ) (n : ℕ) :
    0 ≤ ∫ x in {y | 0 < birkhoffMaxSum T g n y}, g x ∂μ := by
  have hM := measurable_birkhoffMaxSum hT.measurable hg n
  have hMi := integrable_birkhoffMaxSum hT hg hgi n
  have hs : MeasurableSet {y | 0 < birkhoffMaxSum T g n y} := measurableSet_lt measurable_const hM
  have hcomp : ∫ x, birkhoffMaxSum T g n (T x) ∂μ = ∫ x, birkhoffMaxSum T g n x ∂μ := by
    rw [← integral_map hT.measurable.aemeasurable hM.aestronglyMeasurable, hT.map_eq]
  have hle : ∫ x, birkhoffMaxSum T g n x ∂μ ≤
      ∫ x, ({y | 0 < birkhoffMaxSum T g n y}.indicator g x + birkhoffMaxSum T g n (T x)) ∂μ :=
    integral_mono hMi ((hgi.indicator hs).add (hT.integrable_comp_of_integrable hMi))
      (fun x => birkhoffMaxSum_le_indicator_add n x)
  rw [integral_add (f := fun x => {y | 0 < birkhoffMaxSum T g n y}.indicator g x)
    (g := fun x => birkhoffMaxSum T g n (T x)) (hgi.indicator hs)
    (hT.integrable_comp_of_integrable hMi), hcomp,
    integral_indicator hs] at hle
  linarith

/-- **Maximal ergodic theorem** (Garsia's proof).  For a measure-preserving map `T` and an
integrable measurable `g`, the integral of `g` over the set of points where some Birkhoff sum
of `g` is positive is nonnegative.  No finiteness of `μ` is needed. -/
theorem setIntegral_birkhoffSum_pos_nonneg (hT : MeasurePreserving T μ μ) (hg : Measurable g)
    (hgi : Integrable g μ) :
    0 ≤ ∫ x in {x | ∃ n, 0 < birkhoffSum T g n x}, g x ∂μ := by
  have hset : {x | ∃ n, 0 < birkhoffSum T g n x} = ⋃ n, {y | 0 < birkhoffMaxSum T g n y} := by
    ext x
    simp only [mem_ofPred_eq, mem_iUnion]
    constructor
    · rintro ⟨n, hn⟩
      exact ⟨n, hn.trans_le (birkhoffSum_le_birkhoffMaxSum le_rfl x)⟩
    · rintro ⟨n, hn⟩
      obtain ⟨k, -, hk⟩ := exists_birkhoffMaxSum_eq (T := T) (g := g) n x
      exact ⟨k, hk ▸ hn⟩
  rw [hset]
  have hlim := tendsto_setIntegral_of_monotone (μ := μ) (f := g)
    (s := fun n => {y | 0 < birkhoffMaxSum T g n y})
    (fun n => measurableSet_lt measurable_const (measurable_birkhoffMaxSum hT.measurable hg n))
    (monotone_nat_of_le_succ fun n x hx => lt_of_lt_of_le
      (show (0 : ℝ) < birkhoffMaxSum T g n x from hx) (birkhoffMaxSum_le_succ n x))
    hgi.integrableOn
  exact ge_of_tendsto' hlim fun n => setIntegral_birkhoffMaxSum_nonneg hT hg hgi n

/-! ### Consequences on invariant sets -/

omit [MeasurableSpace α] in
lemma birkhoffSum_indicator {A : Set α} (hA : T ⁻¹' A = A) (h : α → ℝ) (n : ℕ) (x : α) :
    birkhoffSum T (A.indicator h) n x = A.indicator (birkhoffSum T h n) x := by
  have hk : ∀ k, T^[k] ⁻¹' A = A := fun k => Function.IsFixedPt.preimage_iterate hA k
  by_cases hx : x ∈ A
  · rw [indicator_of_mem hx, birkhoffSum, birkhoffSum]
    refine Finset.sum_congr rfl fun k _ => indicator_of_mem ?_ _
    have : x ∈ T^[k] ⁻¹' A := by rw [hk k]; exact hx
    exact this
  · rw [indicator_of_notMem hx, birkhoffSum]
    refine Finset.sum_eq_zero fun k _ => indicator_of_notMem ?_ _
    have : x ∉ T^[k] ⁻¹' A := by rw [hk k]; exact hx
    exact this

omit [MeasurableSpace α] in
lemma birkhoffSum_sub_const (b : ℝ) (n : ℕ) (x : α) :
    birkhoffSum T (fun y => g y - b) n x = birkhoffSum T g n x - n * b := by
  simp [birkhoffSum, Finset.sum_sub_distrib]

omit [MeasurableSpace α] in
lemma birkhoffAverage_eq_div (n : ℕ) (x : α) :
    birkhoffAverage ℝ T g n x = birkhoffSum T g n x / n := by
  simp [birkhoffAverage, div_eq_inv_mul]

omit [MeasurableSpace α] in
lemma lt_birkhoffAverage_iff {n : ℕ} (hn : 0 < n) (q : ℝ) (x : α) :
    q < birkhoffAverage ℝ T g n x ↔ n * q < birkhoffSum T g n x := by
  rw [birkhoffAverage_eq_div, lt_div_iff₀ (Nat.cast_pos.2 hn), mul_comm]

lemma measurable_birkhoffSum' (hT : Measurable T) (hg : Measurable g) (n : ℕ) :
    Measurable (birkhoffSum T g n) := by
  have : birkhoffSum T g n = fun x => ∑ k ∈ Finset.range n, g (T^[k] x) := rfl
  rw [this]
  exact Finset.measurable_sum _ fun k _ => hg.comp (hT.iterate k)

lemma measurable_birkhoffAverage' (hT : Measurable T) (hg : Measurable g) (n : ℕ) :
    Measurable (birkhoffAverage ℝ T g n) := by
  have : birkhoffAverage ℝ T g n = fun x => (n : ℝ)⁻¹ * birkhoffSum T g n x := rfl
  rw [this]
  exact (measurable_birkhoffSum' hT hg n).const_mul _

/-- **Maximal inequality on invariant sets.**  If `A` is a measurable `T`-invariant set and at
every point of `A` some Birkhoff sum of `g - b` is positive, then `b μ(A) ≤ ∫_A g`. -/
theorem mul_measureReal_le_setIntegral [IsFiniteMeasure μ] (hT : MeasurePreserving T μ μ)
    (hg : Measurable g) (hgi : Integrable g μ) {A : Set α} (hAm : MeasurableSet A)
    (hA : T ⁻¹' A = A) (b : ℝ)
    (hpos : ∀ x ∈ A, ∃ n, 0 < birkhoffSum T (fun y => g y - b) n x) :
    b * μ.real A ≤ ∫ x in A, g x ∂μ := by
  set h := A.indicator (fun y => g y - b) with hh
  have hhm : Measurable h := (hg.sub measurable_const).indicator hAm
  have hhi : Integrable h μ := (hgi.sub (integrable_const b)).indicator hAm
  have key := setIntegral_birkhoffSum_pos_nonneg hT hhm hhi
  have hset : {x | ∃ n, 0 < birkhoffSum T h n x} = A := by
    ext x
    simp only [mem_ofPred_eq, hh, birkhoffSum_indicator hA]
    constructor
    · rintro ⟨n, hn⟩
      by_contra hx
      rw [indicator_of_notMem hx] at hn
      exact lt_irrefl _ hn
    · intro hx
      obtain ⟨n, hn⟩ := hpos x hx
      exact ⟨n, by rwa [indicator_of_mem hx]⟩
  rw [hset, hh, setIntegral_indicator hAm, inter_self,
    integral_sub hgi.integrableOn (integrable_const b), setIntegral_const, smul_eq_mul] at key
  linarith

/-! ### Upper oscillation sets -/

/-- `UpFreq u b`: the sequence `u` is frequently above some rational number `q > b`
(i.e. `limsup u > b`). -/
def UpFreq (u : ℕ → ℝ) (b : ℝ) : Prop :=
  ∃ q : ℚ, b < q ∧ ∀ N : ℕ, ∃ n ≥ N, (q : ℝ) < u n

/-- The set of points where the Birkhoff averages of `g` have `limsup > b`. -/
def birkhoffUpper (T : α → α) (g : α → ℝ) (b : ℝ) : Set α :=
  {x | UpFreq (fun n => birkhoffAverage ℝ T g n x) b}

lemma measurableSet_birkhoffUpper (hT : Measurable T) (hg : Measurable g) (b : ℝ) :
    MeasurableSet (birkhoffUpper T g b) := by
  have : birkhoffUpper T g b = ⋃ q : ℚ, ⋃ (_ : b < q), ⋂ N : ℕ, ⋃ n : ℕ, ⋃ (_ : n ≥ N),
      {x | (q : ℝ) < birkhoffAverage ℝ T g n x} := by
    ext x; simp [birkhoffUpper, UpFreq]
  rw [this]
  exact MeasurableSet.iUnion fun q => MeasurableSet.iUnion fun _ => MeasurableSet.iInter fun N =>
    MeasurableSet.iUnion fun n => MeasurableSet.iUnion fun _ =>
      measurableSet_lt measurable_const (measurable_birkhoffAverage' hT hg n)

omit [MeasurableSpace α] in
lemma birkhoffSum_succ_apply (n : ℕ) (x : α) :
    birkhoffSum T g (n + 1) x = g x + birkhoffSum T g n (T x) := by
  rw [birkhoffSum_succ']; rfl

omit [MeasurableSpace α] in
lemma preimage_birkhoffUpper (b : ℝ) : T ⁻¹' birkhoffUpper T g b = birkhoffUpper T g b := by
  ext x
  simp only [mem_preimage, birkhoffUpper, mem_ofPred_eq, UpFreq]
  constructor
  · rintro ⟨q, hbq, hq⟩
    obtain ⟨r, hbr, hrq⟩ := exists_rat_btwn hbq
    have hqr : (0 : ℝ) < q - r := by exact_mod_cast sub_pos.2 hrq
    obtain ⟨K, hK⟩ := exists_nat_gt ((r - g x) / (q - r))
    refine ⟨r, hbr, fun N => ?_⟩
    obtain ⟨n, hn, hqn⟩ := hq (max N (K + 1))
    have hn0 : 0 < n := by omega
    refine ⟨n + 1, by omega, ?_⟩
    rw [lt_birkhoffAverage_iff hn0] at hqn
    rw [lt_birkhoffAverage_iff (Nat.succ_pos n), birkhoffSum_succ_apply]
    have hnK : (r - g x) / (q - r) < n := hK.trans_le (by exact_mod_cast (by omega : K ≤ n))
    rw [div_lt_iff₀ hqr] at hnK
    push_cast
    nlinarith
  · rintro ⟨q, hbq, hq⟩
    obtain ⟨r, hbr, hrq⟩ := exists_rat_btwn hbq
    have hqr : (0 : ℝ) < q - r := by exact_mod_cast sub_pos.2 hrq
    obtain ⟨K, hK⟩ := exists_nat_gt ((g x - q) / (q - r))
    refine ⟨r, hbr, fun N => ?_⟩
    obtain ⟨n, hn, hqn⟩ := hq (max (N + 1) (K + 2))
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have hm0 : 0 < m := by omega
    refine ⟨m, by omega, ?_⟩
    rw [lt_birkhoffAverage_iff (Nat.succ_pos m), birkhoffSum_succ_apply] at hqn
    rw [lt_birkhoffAverage_iff hm0]
    have hmK : (g x - q) / (q - r) < m := hK.trans_le (by exact_mod_cast (by omega : K ≤ m))
    rw [div_lt_iff₀ hqr] at hmK
    push_cast at hqn
    nlinarith

omit [MeasurableSpace α] in
lemma exists_birkhoffSum_pos_of_mem_birkhoffUpper {b : ℝ} {x : α}
    (hx : x ∈ birkhoffUpper T g b) : ∃ n, 0 < birkhoffSum T (fun y => g y - b) n x := by
  obtain ⟨q, hbq, hq⟩ := hx
  obtain ⟨n, hn, hqn⟩ := hq 1
  refine ⟨n, ?_⟩
  rw [lt_birkhoffAverage_iff (by omega)] at hqn
  rw [birkhoffSum_sub_const]
  have : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  nlinarith

/-- On a measurable invariant set contained in `birkhoffUpper T g b`, `b μ(A) ≤ ∫_A g`. -/
lemma mul_measureReal_le_of_subset_birkhoffUpper [IsFiniteMeasure μ]
    (hT : MeasurePreserving T μ μ) (hg : Measurable g) (hgi : Integrable g μ) {A : Set α}
    (hAm : MeasurableSet A) (hA : T ⁻¹' A = A) {b : ℝ} (hAU : A ⊆ birkhoffUpper T g b) :
    b * μ.real A ≤ ∫ x in A, g x ∂μ :=
  mul_measureReal_le_setIntegral hT hg hgi hAm hA b fun _ hx =>
    exists_birkhoffSum_pos_of_mem_birkhoffUpper (hAU hx)

lemma measure_birkhoffUpper_inter_null [IsFiniteMeasure μ] (hT : MeasurePreserving T μ μ)
    (hg : Measurable g) (hgi : Integrable g μ) {a b : ℝ} (hab : a < b) :
    μ (birkhoffUpper T g b ∩ birkhoffUpper T (-g) (-a)) = 0 := by
  set D := birkhoffUpper T g b ∩ birkhoffUpper T (-g) (-a)
  have hDm : MeasurableSet D := (measurableSet_birkhoffUpper hT.measurable hg b).inter
    (measurableSet_birkhoffUpper hT.measurable hg.neg (-a))
  have hD : T ⁻¹' D = D := by
    simp only [D, preimage_inter, preimage_birkhoffUpper]
  have h1 := mul_measureReal_le_of_subset_birkhoffUpper hT hg hgi hDm hD inter_subset_left
  have h2 := mul_measureReal_le_of_subset_birkhoffUpper hT hg.neg hgi.neg hDm hD
    inter_subset_right
  have h3 : ∫ x in D, (-g) x ∂μ = -∫ x in D, g x ∂μ := integral_neg _
  rw [h3] at h2
  have h4 : (b - a) * μ.real D ≤ 0 := by linarith
  have h5 : μ.real D ≤ 0 := by
    by_contra h; push Not at h; nlinarith
  exact (measureReal_eq_zero_iff).1 (le_antisymm h5 measureReal_nonneg)

lemma measure_iInter_birkhoffUpper_null [IsFiniteMeasure μ] (hT : MeasurePreserving T μ μ)
    (hg : Measurable g) (hgi : Integrable g μ) :
    μ (⋂ k : ℕ, birkhoffUpper T g k) = 0 := by
  set E := ⋂ k : ℕ, birkhoffUpper T g k
  have hEm : MeasurableSet E :=
    MeasurableSet.iInter fun k => measurableSet_birkhoffUpper hT.measurable hg k
  have hE : T ⁻¹' E = E := by
    simp only [E, preimage_iInter, preimage_birkhoffUpper]
  have hbd : ∀ k : ℕ, (k : ℝ) * μ.real E ≤ ∫ x, |g x| ∂μ := fun k => calc
    (k : ℝ) * μ.real E ≤ ∫ x in E, g x ∂μ :=
      mul_measureReal_le_of_subset_birkhoffUpper hT hg hgi hEm hE (iInter_subset _ k)
    _ ≤ ∫ x in E, |g x| ∂μ :=
      setIntegral_mono hgi.integrableOn hgi.abs.integrableOn fun x => le_abs_self _
    _ ≤ ∫ x, |g x| ∂μ := setIntegral_le_integral hgi.abs (ae_of_all _ fun x => abs_nonneg _)
  have h5 : μ.real E ≤ 0 := by
    by_contra h
    push Not at h
    obtain ⟨k, hk⟩ := exists_nat_gt ((∫ x, |g x| ∂μ) / μ.real E)
    rw [div_lt_iff₀ h] at hk
    linarith [hbd k]
  exact (measureReal_eq_zero_iff).1 (le_antisymm h5 measureReal_nonneg)

/-! ### Almost everywhere convergence -/

lemma isBoundedUnder_le_of_not_upFreq {u : ℕ → ℝ} {b : ℝ} (h : ¬ UpFreq u b) :
    IsBoundedUnder (· ≤ ·) atTop u := by
  obtain ⟨q, hq⟩ := exists_rat_gt b
  have h' : ¬ ∀ N : ℕ, ∃ n ≥ N, (q : ℝ) < u n := fun h' => h ⟨q, hq, h'⟩
  push Not at h'
  obtain ⟨N, hN⟩ := h'
  exact isBoundedUnder_of_eventually_le (eventually_atTop.2 ⟨N, hN⟩)

lemma isBoundedUnder_ge_of_not_upFreq_neg {u : ℕ → ℝ} {b : ℝ} (h : ¬ UpFreq (-u) b) :
    IsBoundedUnder (· ≥ ·) atTop u := by
  obtain ⟨q, hq⟩ := exists_rat_gt b
  have h' : ¬ ∀ N : ℕ, ∃ n ≥ N, (q : ℝ) < (-u) n := fun h' => h ⟨q, hq, h'⟩
  push Not at h'
  obtain ⟨N, hN⟩ := h'
  refine isBoundedUnder_of_eventually_ge (a := -(q : ℝ)) (eventually_atTop.2 ⟨N, fun n hn => ?_⟩)
  have := hN n hn
  simp only [Pi.neg_apply] at this
  linarith

/-- A real sequence that is bounded above and below eventually and has no rational oscillation
`liminf < a < b < limsup` converges. -/
lemma exists_tendsto_of_not_upFreq {u : ℕ → ℝ} {b₀ b₁ : ℝ} (hup : ¬ UpFreq u b₀)
    (hlow : ¬ UpFreq (-u) b₁) (hosc : ∀ a b : ℚ, a < b → ¬ (UpFreq u b ∧ UpFreq (-u) (-a))) :
    ∃ c, Tendsto u atTop (𝓝 c) := by
  have hb := isBoundedUnder_le_of_not_upFreq hup
  have hb' := isBoundedUnder_ge_of_not_upFreq_neg hlow
  refine ⟨limsup u atTop, tendsto_of_liminf_eq_limsup ?_ rfl hb hb'⟩
  refine le_antisymm (liminf_le_limsup hb hb') ?_
  by_contra hlt
  push Not at hlt
  obtain ⟨p1, h1, h1'⟩ := exists_rat_btwn hlt
  obtain ⟨p2, h2, h2'⟩ := exists_rat_btwn h1'
  obtain ⟨p3, h3, h3'⟩ := exists_rat_btwn h2'
  obtain ⟨p4, h4, h4'⟩ := exists_rat_btwn h3'
  have hfreqlow := frequently_lt_of_liminf_lt hb.isCoboundedUnder_ge h1
  have hfrequp := frequently_lt_of_lt_limsup hb'.isCoboundedUnder_le h4'
  apply hosc p2 p3 (by exact_mod_cast h3)
  refine ⟨⟨p4, h4, frequently_atTop.1 hfrequp⟩, ⟨-p1, by push_cast; linarith, fun N => ?_⟩⟩
  obtain ⟨n, hn, hn'⟩ := frequently_atTop.1 hfreqlow N
  exact ⟨n, hn, by simp only [Pi.neg_apply]; push_cast; linarith⟩

omit [MeasurableSpace α] in
lemma birkhoffAverage_neg' (n : ℕ) (x : α) :
    birkhoffAverage ℝ T (-g) n x = -birkhoffAverage ℝ T g n x := by
  rw [birkhoffAverage_neg]; rfl

omit [MeasurableSpace α] in
lemma birkhoffAverage_neg_fun (x : α) :
    (fun n => birkhoffAverage ℝ T (-g) n x) = -(fun n => birkhoffAverage ℝ T g n x) := by
  funext n; simp [birkhoffAverage_neg']

/-- Birkhoff averages of a measurable integrable function converge almost everywhere. -/
theorem ae_exists_tendsto_birkhoffAverage_of_measurable [IsFiniteMeasure μ]
    (hT : MeasurePreserving T μ μ) (hg : Measurable g) (hgi : Integrable g μ) :
    ∀ᵐ x ∂μ, ∃ c, Tendsto (fun n => birkhoffAverage ℝ T g n x) atTop (𝓝 c) := by
  have h1 : ∀ᵐ x ∂μ, ∀ p : ℚ × ℚ, p.1 < p.2 →
      x ∉ birkhoffUpper T g p.2 ∩ birkhoffUpper T (-g) (-(p.1 : ℝ)) := by
    rw [ae_all_iff]; intro p
    by_cases hp : p.1 < p.2
    · filter_upwards [measure_eq_zero_iff_ae_notMem.1 (measure_birkhoffUpper_inter_null hT hg hgi
        (a := p.1) (b := p.2) (by exact_mod_cast hp))] with x hx _ using hx
    · exact ae_of_all _ fun x h => absurd h hp
  have h2 := measure_eq_zero_iff_ae_notMem.1 (measure_iInter_birkhoffUpper_null hT hg hgi)
  have h3 := measure_eq_zero_iff_ae_notMem.1 (measure_iInter_birkhoffUpper_null hT hg.neg hgi.neg)
  filter_upwards [h1, h2, h3] with x hx1 hx2 hx3
  simp only [mem_iInter, not_forall] at hx2 hx3
  obtain ⟨k, hk⟩ := hx2
  obtain ⟨k', hk'⟩ := hx3
  refine exists_tendsto_of_not_upFreq (b₀ := k) (b₁ := k') hk ?_ ?_
  · intro h; apply hk'
    show UpFreq _ _
    rw [birkhoffAverage_neg_fun]; exact h
  · rintro a b hab ⟨hu, hl⟩
    refine hx1 (a, b) hab ⟨hu, ?_⟩
    show UpFreq _ _
    rw [birkhoffAverage_neg_fun]; exact hl

/-! ### The limit function -/

open Classical in
/-- The limit of the Birkhoff averages `birkhoffAverage ℝ T g n x` when it exists, and `0`
otherwise. -/
noncomputable def birkhoffLimit (T : α → α) (g : α → ℝ) (x : α) : ℝ :=
  if h : ∃ c, Tendsto (fun n => birkhoffAverage ℝ T g n x) atTop (𝓝 c) then h.choose else 0

omit [MeasurableSpace α] in
lemma tendsto_birkhoffLimit {x : α}
    (h : ∃ c, Tendsto (fun n => birkhoffAverage ℝ T g n x) atTop (𝓝 c)) :
    Tendsto (fun n => birkhoffAverage ℝ T g n x) atTop (𝓝 (birkhoffLimit T g x)) := by
  rw [birkhoffLimit, dite_eq_left h]; exact h.choose_spec

omit [MeasurableSpace α] in
lemma birkhoffAverage_succ_eq (n : ℕ) (x : α) : birkhoffAverage ℝ T g (n + 1) x =
    g x * (1 / ((n : ℝ) + 1)) + ((n : ℝ) / (n + 1)) * birkhoffAverage ℝ T g n (T x) := by
  rw [birkhoffAverage_eq_div, birkhoffAverage_eq_div, birkhoffSum_succ_apply]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have : (0 : ℝ) < n := by exact_mod_cast hn
    push_cast; field_simp

omit [MeasurableSpace α] in
lemma tendsto_birkhoffAverage_comp_iff (x : α) (c : ℝ) :
    Tendsto (fun n => birkhoffAverage ℝ T g n (T x)) atTop (𝓝 c) ↔
      Tendsto (fun n => birkhoffAverage ℝ T g n x) atTop (𝓝 c) := by
  rw [← tendsto_add_atTop_iff_nat 1 (f := fun n => birkhoffAverage ℝ T g n x)]
  simp_rw [birkhoffAverage_succ_eq]
  have h1 : Tendsto (fun n : ℕ => g x * (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
    simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (g x)
  have h2 : Tendsto (fun n : ℕ => (n : ℝ) / (n + 1)) atTop (𝓝 1) :=
    tendsto_natCast_div_add_atTop 1
  constructor
  · intro h
    simpa using h1.add (h2.mul h)
  · intro h
    have h3 : Tendsto (fun n : ℕ => (1 + 1 / (n : ℝ))) atTop (𝓝 1) := by
      simpa using (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add 1
    have h4 : Tendsto (fun n : ℕ => g x / (n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_div_atTop_nhds_zero_nat (g x)
    have h5 := (h3.mul h).sub h4
    rw [one_mul, sub_zero] at h5
    refine h5.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have : (0 : ℝ) < n := by exact_mod_cast hn
    field_simp
    ring

omit [MeasurableSpace α] in
/-- The limit function is invariant: `birkhoffLimit T g (T x) = birkhoffLimit T g x` for every
`x`. -/
theorem birkhoffLimit_comp (x : α) : birkhoffLimit T g (T x) = birkhoffLimit T g x := by
  by_cases h : ∃ c, Tendsto (fun n => birkhoffAverage ℝ T g n x) atTop (𝓝 c)
  · have h' : ∃ c, Tendsto (fun n => birkhoffAverage ℝ T g n (T x)) atTop (𝓝 c) :=
      let ⟨c, hc⟩ := h; ⟨c, (tendsto_birkhoffAverage_comp_iff x c).2 hc⟩
    exact tendsto_nhds_unique ((tendsto_birkhoffAverage_comp_iff x _).1 (tendsto_birkhoffLimit h'))
      (tendsto_birkhoffLimit h)
  · have h' : ¬ ∃ c, Tendsto (fun n => birkhoffAverage ℝ T g n (T x)) atTop (𝓝 c) :=
      fun ⟨c, hc⟩ => h ⟨c, (tendsto_birkhoffAverage_comp_iff x c).1 hc⟩
    rw [birkhoffLimit, dite_eq_right h', birkhoffLimit, dite_eq_right h]

open Classical in
lemma measurable_birkhoffLimit (hT : Measurable T) (hg : Measurable g) :
    Measurable (birkhoffLimit T g) := by
  set C := {x | ∃ c, Tendsto (fun n => birkhoffAverage ℝ T g n x) atTop (𝓝 c)}
  have hC : MeasurableSet C := measurableSet_exists_tendsto
    fun n => measurable_birkhoffAverage' hT hg n
  have : birkhoffLimit T g = C.piecewise (fun x => limsup (fun n => birkhoffAverage ℝ T g n x)
      atTop) (fun _ => 0) := by
    funext x
    by_cases hx : x ∈ C
    · rw [piecewise_eq_of_mem _ _ _ hx, (tendsto_birkhoffLimit hx).limsup_eq]
    · have hx' : ¬ ∃ c, Tendsto (fun n => birkhoffAverage ℝ T g n x) atTop (𝓝 c) := hx
      rw [piecewise_eq_of_notMem _ _ _ hx, birkhoffLimit, dite_eq_right hx']
  rw [this]
  exact (Measurable.limsup fun n => measurable_birkhoffAverage' hT hg n).piecewise hC
    measurable_const

/-! ### Integrability and integrals of the limit -/

lemma ae_tendsto_birkhoffLimit_of_measurable [IsFiniteMeasure μ] (hT : MeasurePreserving T μ μ)
    (hg : Measurable g) (hgi : Integrable g μ) :
    ∀ᵐ x ∂μ, Tendsto (fun n => birkhoffAverage ℝ T g n x) atTop (𝓝 (birkhoffLimit T g x)) :=
  (ae_exists_tendsto_birkhoffAverage_of_measurable hT hg hgi).mono fun _ hx =>
    tendsto_birkhoffLimit hx

lemma eLpNorm_birkhoffAverage_le (hT : MeasurePreserving T μ μ) (hg : Measurable g) (n : ℕ) :
    eLpNorm (birkhoffAverage ℝ T g n) 1 μ ≤ eLpNorm g 1 μ := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [birkhoffAverage_zero]; simp
  have hsum : birkhoffSum T g n = ∑ k ∈ Finset.range n, g ∘ T^[k] := by
    funext x; simp [birkhoffSum, Finset.sum_apply]
  have h1 : birkhoffAverage ℝ T g n = (n : ℝ)⁻¹ • birkhoffSum T g n := rfl
  rw [h1, eLpNorm_const_smul, hsum]
  have h2 : eLpNorm (∑ k ∈ Finset.range n, g ∘ T^[k]) 1 μ ≤ n * eLpNorm g 1 μ := by
    refine (eLpNorm_sum_le le_rfl).trans ?_
    rw [Finset.sum_congr rfl fun k _ => eLpNorm_comp_measurePreserving hg.aestronglyMeasurable
      (hT.iterate k)]
    simp
  have h3 : ‖(n : ℝ)⁻¹‖ₑ = (n : ℝ≥0∞)⁻¹ := by
    rw [eNorm_inv (by exact_mod_cast hn.ne'), Real.eNorm_natCast]
  rw [h3]
  calc (n : ℝ≥0∞)⁻¹ * eLpNorm (∑ k ∈ Finset.range n, g ∘ T^[k]) 1 μ
      ≤ (n : ℝ≥0∞)⁻¹ * (n * eLpNorm g 1 μ) := by gcongr
    _ = eLpNorm g 1 μ := ENNReal.inv_mul_cancel_left (by exact_mod_cast hn.ne')
        (ENNReal.natCast_ne_top n)

lemma eLpNorm_birkhoffLimit_le [IsFiniteMeasure μ] (hT : MeasurePreserving T μ μ)
    (hg : Measurable g) (hgi : Integrable g μ) :
    eLpNorm (birkhoffLimit T g) 1 μ ≤ eLpNorm g 1 μ := by
  refine (Lp.eLpNorm_lim_le_liminf_eLpNorm (fun n => (measurable_birkhoffAverage' hT.measurable hg
    n).aestronglyMeasurable) (birkhoffLimit T g)
    (measurable_birkhoffLimit hT.measurable hg).aestronglyMeasurable
    (ae_tendsto_birkhoffLimit_of_measurable hT hg hgi)).trans ?_
  exact liminf_le_of_frequently_le'
    (Frequently.of_forall fun n => eLpNorm_birkhoffAverage_le hT hg n)

lemma integrable_birkhoffLimit_of_measurable [IsFiniteMeasure μ] (hT : MeasurePreserving T μ μ)
    (hg : Measurable g) (hgi : Integrable g μ) : Integrable (birkhoffLimit T g) μ :=
  memLp_one_iff_integrable.1 ((memLp_iff_eLpNorm_of_pos one_pos).2
    ((eLpNorm_birkhoffLimit_le hT hg hgi).trans_lt (memLp_one_iff_integrable.2 hgi).eLpNorm_lt_top))

lemma integral_abs_birkhoffLimit_le [IsFiniteMeasure μ] (hT : MeasurePreserving T μ μ)
    (hg : Measurable g) (hgi : Integrable g μ) :
    ∫ x, |birkhoffLimit T g x| ∂μ ≤ ∫ x, |g x| ∂μ := by
  have hm := (measurable_birkhoffLimit hT.measurable hg).aestronglyMeasurable (μ := μ)
  have e1 := integral_norm_eq_lintegral_eNorm hm
  have e2 := integral_norm_eq_lintegral_eNorm hgi.aestronglyMeasurable
  simp only [Real.norm_eq_abs] at e1 e2
  rw [e1, e2, ← eLpNorm_one_eq_lintegral_eNorm hm,
    ← eLpNorm_one_eq_lintegral_eNorm hgi.aestronglyMeasurable]
  exact ENNReal.toReal_mono (memLp_one_iff_integrable.2 hgi).eLpNorm_lt_top.ne
    (eLpNorm_birkhoffLimit_le hT hg hgi)

lemma birkhoffLimit_sub_ae_eq [IsFiniteMeasure μ] (hT : MeasurePreserving T μ μ) {h : α → ℝ}
    (hg : Measurable g) (hgi : Integrable g μ) (hh : Measurable h) (hhi : Integrable h μ) :
    birkhoffLimit T (g - h) =ᵐ[μ] birkhoffLimit T g - birkhoffLimit T h := by
  filter_upwards [ae_tendsto_birkhoffLimit_of_measurable hT (hg.sub hh) (hgi.sub hhi),
    ae_tendsto_birkhoffLimit_of_measurable hT hg hgi,
    ae_tendsto_birkhoffLimit_of_measurable hT hh hhi] with x h1 h2 h3
  refine tendsto_nhds_unique h1 ?_
  have := h2.sub h3
  simp only [← birkhoffAverage_sub_apply] at this
  exact this

omit [MeasurableSpace α] in
lemma abs_birkhoffAverage_le {C : ℝ} (hC : ∀ x, |g x| ≤ C) (n : ℕ) (x : α) :
    |birkhoffAverage ℝ T g n x| ≤ C := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simpa using (abs_nonneg (g x)).trans (hC x)
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [birkhoffAverage_eq_div, abs_div, Nat.abs_cast, div_le_iff₀ hn']
  calc |birkhoffSum T g n x| ≤ ∑ k ∈ Finset.range n, |g (T^[k] x)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k ∈ Finset.range n, C := Finset.sum_le_sum fun k _ => hC _
    _ = C * n := by simp [mul_comm]

lemma setIntegral_comp_iterate (hT : MeasurePreserving T μ μ) (hg : Measurable g) {A : Set α}
    (hAm : MeasurableSet A) (hA : T ⁻¹' A = A) (k : ℕ) :
    ∫ x in A, g (T^[k] x) ∂μ = ∫ x in A, g x ∂μ := by
  have hk : T^[k] ⁻¹' A = A := Function.IsFixedPt.preimage_iterate hA k
  have h1 : A.indicator (fun x => g (T^[k] x)) = (A.indicator g) ∘ T^[k] := by
    funext x
    by_cases hx : x ∈ A
    · have : T^[k] x ∈ A := by rw [← mem_preimage, hk]; exact hx
      simp [indicator_of_mem hx, indicator_of_mem this]
    · have : T^[k] x ∉ A := by rw [← mem_preimage, hk]; exact hx
      simp [indicator_of_notMem hx, indicator_of_notMem this]
  rw [← integral_indicator hAm, ← integral_indicator hAm, h1]
  have hTk := hT.iterate k
  have := integral_map (μ := μ) hTk.measurable.aemeasurable
    (hg.indicator hAm).aestronglyMeasurable
  rw [hTk.map_eq] at this
  exact this.symm

lemma setIntegral_birkhoffAverage (hT : MeasurePreserving T μ μ) (hg : Measurable g)
    (hgi : Integrable g μ) {A : Set α} (hAm : MeasurableSet A) (hA : T ⁻¹' A = A) {n : ℕ}
    (hn : 0 < n) : ∫ x in A, birkhoffAverage ℝ T g n x ∂μ = ∫ x in A, g x ∂μ := by
  have h1 : (fun x => birkhoffAverage ℝ T g n x) =
      fun x => (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, g (T^[k] x) := rfl
  rw [h1, integral_const_mul, integral_finsetSum (f := fun k x => g (T^[k] x)) _ fun k _ =>
    ((hT.iterate k).integrable_comp_of_integrable hgi).integrableOn]
  rw [Finset.sum_congr rfl fun k _ => setIntegral_comp_iterate hT hg hAm hA k]
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  simp [hn']

lemma setIntegral_birkhoffLimit_of_bounded [IsFiniteMeasure μ] (hT : MeasurePreserving T μ μ)
    (hg : Measurable g) {C : ℝ} (hC : ∀ x, |g x| ≤ C) {A : Set α} (hAm : MeasurableSet A)
    (hA : T ⁻¹' A = A) : ∫ x in A, birkhoffLimit T g x ∂μ = ∫ x in A, g x ∂μ := by
  have hgi : Integrable g μ := Integrable.of_bound hg.aestronglyMeasurable C
    (ae_of_all _ fun x => (Real.norm_eq_abs _).le.trans (hC x))
  have hlim := tendsto_integral_of_dominated_convergence (μ := μ.restrict A)
    (F := fun n x => birkhoffAverage ℝ T g n x) (f := birkhoffLimit T g) (fun _ => C)
    (fun n => (measurable_birkhoffAverage' hT.measurable hg n).aestronglyMeasurable)
    (integrable_const C) (fun n => ae_of_all _ fun x => by
      rw [Real.norm_eq_abs]; exact abs_birkhoffAverage_le hC n x)
    (ae_restrict_of_ae (ae_tendsto_birkhoffLimit_of_measurable hT hg hgi))
  refine tendsto_nhds_unique hlim (tendsto_const_nhds.congr' ?_)
  filter_upwards [eventually_gt_atTop 0] with n hn
  exact (setIntegral_birkhoffAverage hT hg hgi hAm hA hn).symm

lemma setIntegral_birkhoffLimit_of_measurable [IsFiniteMeasure μ] (hT : MeasurePreserving T μ μ)
    (hg : Measurable g) (hgi : Integrable g μ) {A : Set α} (hAm : MeasurableSet A)
    (hA : T ⁻¹' A = A) : ∫ x in A, birkhoffLimit T g x ∂μ = ∫ x in A, g x ∂μ := by
  set h : ℕ → α → ℝ := fun k x => max (-(k : ℝ)) (min (g x) k) with hh
  have hhm : ∀ k, Measurable (h k) := fun k => measurable_const.max (hg.min measurable_const)
  have hhb : ∀ k x, |h k x| ≤ k := fun k x => abs_le.2 ⟨le_max_left _ _,
    max_le (by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]) (min_le_right _ _)⟩
  have hhg : ∀ k x, |h k x| ≤ |g x| := fun k x => abs_le.2
    ⟨le_max_of_le_right (le_min (neg_abs_le _) (by linarith [abs_nonneg (g x),
      (Nat.cast_nonneg k : (0 : ℝ) ≤ k)])),
     max_le (by linarith [abs_nonneg (g x), (Nat.cast_nonneg k : (0 : ℝ) ≤ k)])
      ((min_le_left _ _).trans (le_abs_self _))⟩
  have hhi : ∀ k, Integrable (h k) μ := fun k => hgi.abs.mono' (hhm k).aestronglyMeasurable
    (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact hhg k x)
  have he : Tendsto (fun k => ∫ x, |g x - h k x| ∂μ) atTop (𝓝 0) := by
    have := tendsto_integral_of_dominated_convergence (μ := μ)
      (F := fun k x => |g x - h k x|) (f := fun _ => 0) (fun x => 2 * |g x|)
      (fun k => (continuous_abs.measurable.comp (hg.sub (hhm k))).aestronglyMeasurable)
      (hgi.abs.const_mul 2)
      (fun k => ae_of_all _ fun x => by
        rw [Real.norm_eq_abs, abs_abs]
        linarith [abs_sub (g x) (h k x), hhg k x])
      (ae_of_all _ fun x => by
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [eventually_ge_atTop ⌈|g x|⌉₊] with k hk
        have hk' : |g x| ≤ k := (Nat.le_ceil _).trans (by exact_mod_cast hk)
        have h1 : min (g x) k = g x := min_eq_left ((le_abs_self _).trans hk')
        have h2 : max (-(k : ℝ)) (g x) = g x := max_eq_right (by linarith [neg_abs_le (g x)])
        simp only [hh, h1, h2, sub_self, abs_zero])
    simpa using this
  have hX : ∀ k, |∫ x in A, birkhoffLimit T g x ∂μ - ∫ x in A, g x ∂μ| ≤
      2 * ∫ x, |g x - h k x| ∂μ := by
    intro k
    have hd : Integrable (g - h k) μ := hgi.sub (hhi k)
    have hdm : Measurable (g - h k) := hg.sub (hhm k)
    have e1 := setIntegral_birkhoffLimit_of_bounded hT (hhm k) (hhb k) hAm hA
    have e2 : ∫ x in A, birkhoffLimit T (g - h k) x ∂μ = ∫ x in A, birkhoffLimit T g x ∂μ -
        ∫ x in A, birkhoffLimit T (h k) x ∂μ := by
      rw [integral_congr_ae (ae_restrict_of_ae
        (birkhoffLimit_sub_ae_eq hT hg hgi (hhm k) (hhi k)))]
      exact integral_sub (integrable_birkhoffLimit_of_measurable hT hg hgi).integrableOn
        (integrable_birkhoffLimit_of_measurable hT (hhm k) (hhi k)).integrableOn
    have e3 : |∫ x in A, birkhoffLimit T (g - h k) x ∂μ| ≤ ∫ x, |g x - h k x| ∂μ := by
      calc _ ≤ ∫ x in A, |birkhoffLimit T (g - h k) x| ∂μ := abs_integral_le_integral_abs
        _ ≤ ∫ x, |birkhoffLimit T (g - h k) x| ∂μ :=
          setIntegral_le_integral (integrable_birkhoffLimit_of_measurable hT hdm hd).abs
            (ae_of_all _ fun _ => abs_nonneg _)
        _ ≤ ∫ x, |(g - h k) x| ∂μ := integral_abs_birkhoffLimit_le hT hdm hd
        _ = _ := rfl
    have e4 : |∫ x in A, h k x ∂μ - ∫ x in A, g x ∂μ| ≤ ∫ x, |g x - h k x| ∂μ := by
      rw [← integral_sub (hhi k).integrableOn hgi.integrableOn]
      calc _ ≤ ∫ x in A, |h k x - g x| ∂μ := abs_integral_le_integral_abs
        _ ≤ ∫ x, |h k x - g x| ∂μ := setIntegral_le_integral ((hhi k).sub hgi).abs
            (ae_of_all _ fun _ => abs_nonneg _)
        _ = _ := by congr 1; funext x; rw [abs_sub_comm]
    have : ∫ x in A, birkhoffLimit T g x ∂μ - ∫ x in A, g x ∂μ =
        ∫ x in A, birkhoffLimit T (g - h k) x ∂μ + (∫ x in A, h k x ∂μ - ∫ x in A, g x ∂μ) := by
      rw [e2, ← e1]; ring
    rw [this]
    linarith [abs_add_le (∫ x in A, birkhoffLimit T (g - h k) x ∂μ)
      (∫ x in A, h k x ∂μ - ∫ x in A, g x ∂μ)]
  have hlim : Tendsto (fun k => 2 * ∫ x, |g x - h k x| ∂μ) atTop (𝓝 0) := by
    simpa using he.const_mul 2
  have := abs_nonpos_iff.1 (ge_of_tendsto' hlim hX)
  linarith

/-! ### Removing the measurability assumption -/

lemma ae_birkhoffAverage_eq (hT : MeasurePreserving T μ μ) {g' : α → ℝ} (h : g =ᵐ[μ] g') :
    ∀ᵐ x ∂μ, (fun n => birkhoffAverage ℝ T g n x) = fun n => birkhoffAverage ℝ T g' n x := by
  have : ∀ k : ℕ, ∀ᵐ x ∂μ, g (T^[k] x) = g' (T^[k] x) := fun k =>
    (hT.iterate k).quasiMeasurePreserving.ae_eq_comp h
  filter_upwards [ae_all_iff.2 this] with x hx
  funext n
  simp only [birkhoffAverage, birkhoffSum, hx]

lemma birkhoffLimit_ae_eq (hT : MeasurePreserving T μ μ) {g' : α → ℝ} (h : g =ᵐ[μ] g') :
    birkhoffLimit T g =ᵐ[μ] birkhoffLimit T g' := by
  filter_upwards [ae_birkhoffAverage_eq hT h] with x hx
  rw [birkhoffLimit, birkhoffLimit, hx]

/-! ### Birkhoff's pointwise ergodic theorem -/

section Main

variable [IsFiniteMeasure μ]

/-- **Birkhoff's pointwise ergodic theorem**: for a measure-preserving map `T` of a finite
measure space and an integrable `g : α → ℝ`, the Birkhoff averages `(1/n) ∑_{k<n} g (T^k x)`
converge for almost every `x`, to `birkhoffLimit T g x`. -/
theorem ae_tendsto_birkhoffLimit (hT : MeasurePreserving T μ μ) (hgi : Integrable g μ) :
    ∀ᵐ x ∂μ, Tendsto (fun n => birkhoffAverage ℝ T g n x) atTop (𝓝 (birkhoffLimit T g x)) := by
  have hgg' := hgi.aestronglyMeasurable.ae_eq_mk
  have hg'm := hgi.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  filter_upwards [ae_birkhoffAverage_eq hT hgg',
    ae_tendsto_birkhoffLimit_of_measurable hT hg'm (hgi.congr hgg'),
    birkhoffLimit_ae_eq hT hgg'] with x h1 h2 h3
  rw [h1, h3]; exact h2

/-- The Birkhoff limit of an integrable function is integrable. -/
theorem integrable_birkhoffLimit (hT : MeasurePreserving T μ μ) (hgi : Integrable g μ) :
    Integrable (birkhoffLimit T g) μ := by
  have hgg' := hgi.aestronglyMeasurable.ae_eq_mk
  have hg'm := hgi.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  exact (integrable_birkhoffLimit_of_measurable hT hg'm (hgi.congr hgg')).congr
    (birkhoffLimit_ae_eq hT hgg').symm

/-- `∫_A g* = ∫_A g` for every measurable `T`-invariant set `A`. -/
theorem setIntegral_birkhoffLimit (hT : MeasurePreserving T μ μ) (hgi : Integrable g μ)
    {A : Set α} (hAm : MeasurableSet A) (hA : T ⁻¹' A = A) :
    ∫ x in A, birkhoffLimit T g x ∂μ = ∫ x in A, g x ∂μ := by
  have hgg' := hgi.aestronglyMeasurable.ae_eq_mk
  have hg'm := hgi.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  rw [integral_congr_ae (ae_restrict_of_ae (birkhoffLimit_ae_eq hT hgg')),
    integral_congr_ae (ae_restrict_of_ae hgg')]
  exact setIntegral_birkhoffLimit_of_measurable hT hg'm (hgi.congr hgg') hAm hA

/-- `∫ g* = ∫ g`. -/
theorem integral_birkhoffLimit (hT : MeasurePreserving T μ μ) (hgi : Integrable g μ) :
    ∫ x, birkhoffLimit T g x ∂μ = ∫ x, g x ∂μ := by
  simpa using setIntegral_birkhoffLimit hT hgi MeasurableSet.univ (preimage_univ)

end Main

/-- **Birkhoff's ergodic theorem, ergodic case**: if `T` is ergodic for the probability measure
`μ` and `g` is integrable, then the Birkhoff averages of `g` converge to `∫ g dμ` almost
everywhere. -/
theorem ae_tendsto_birkhoffAverage_integral [IsProbabilityMeasure μ] (hT : Ergodic T μ)
    (hgi : Integrable g μ) :
    ∀ᵐ x ∂μ, Tendsto (fun n => birkhoffAverage ℝ T g n x) atTop (𝓝 (∫ y, g y ∂μ)) := by
  have hgg' := hgi.aestronglyMeasurable.ae_eq_mk
  have hg'm := hgi.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  set g' := hgi.aestronglyMeasurable.mk g
  obtain ⟨c, hc⟩ := hT.toPreErgodic.ae_eq_const_of_ae_eq_comp
    (measurable_birkhoffLimit hT.measurable hg'm) (funext birkhoffLimit_comp)
  have hint := integral_birkhoffLimit hT.toMeasurePreserving hgi
  rw [integral_congr_ae ((birkhoffLimit_ae_eq hT.toMeasurePreserving hgg').trans hc)] at hint
  simp only [Function.const_apply, integral_const, probReal_univ, one_smul] at hint
  filter_upwards [ae_tendsto_birkhoffLimit hT.toMeasurePreserving hgi,
    birkhoffLimit_ae_eq hT.toMeasurePreserving hgg', hc] with x h1 h2 h3
  rw [h2, h3, Function.const_apply, hint] at h1
  exact h1

/-! ### Continuous time -/

omit [MeasurableSpace α] in
lemma birkhoffLimit_eq_of_tendsto_iff {S : α → α} {h : α → ℝ} {x y : α}
    (H : ∀ c, Tendsto (fun n => birkhoffAverage ℝ S h n x) atTop (𝓝 c) ↔
      Tendsto (fun n => birkhoffAverage ℝ S h n y) atTop (𝓝 c)) :
    birkhoffLimit S h x = birkhoffLimit S h y := by
  by_cases hx : ∃ c, Tendsto (fun n => birkhoffAverage ℝ S h n x) atTop (𝓝 c)
  · have hy : ∃ c, Tendsto (fun n => birkhoffAverage ℝ S h n y) atTop (𝓝 c) :=
      let ⟨c, hc⟩ := hx; ⟨c, (H c).1 hc⟩
    exact tendsto_nhds_unique ((H _).2 (tendsto_birkhoffLimit hy)) (tendsto_birkhoffLimit hx)
      |>.symm
  · have hy : ¬ ∃ c, Tendsto (fun n => birkhoffAverage ℝ S h n y) atTop (𝓝 c) :=
      fun ⟨c, hc⟩ => hx ⟨c, (H c).2 hc⟩
    rw [birkhoffLimit, dite_eq_right hx, birkhoffLimit, dite_eq_right hy]

lemma tendsto_iff_of_abs_sub_le {u v : ℕ → ℝ} {K c : ℝ}
    (h : ∀ᶠ n in atTop, |u n - v n| ≤ K / n) :
    Tendsto u atTop (𝓝 c) ↔ Tendsto v atTop (𝓝 c) := by
  have h0 : Tendsto (fun n => u n - v n) atTop (𝓝 0) :=
    squeeze_zero_norm' (h.mono fun n hn => by rwa [Real.norm_eq_abs])
      (tendsto_const_div_atTop_nhds_zero_nat K)
  constructor
  · intro hu; simpa using hu.sub h0
  · intro hv; simpa using hv.add h0

/-- If `n⁻¹ I(n) → L` along the integers and `I` moves by at most `C` on each interval
`[⌊τ⌋, τ]`, then `τ⁻¹ I(τ) → L` as `τ → ∞`. -/
lemma tendsto_real_of_tendsto_nat {I : ℝ → ℝ} {C L : ℝ}
    (hI : ∀ τ, 0 ≤ τ → |I τ - I ⌊τ⌋₊| ≤ C)
    (h : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * I n) atTop (𝓝 L)) :
    Tendsto (fun τ : ℝ => τ⁻¹ * I τ) atTop (𝓝 L) := by
  have h1 : Tendsto (fun τ : ℝ => ((⌊τ⌋₊ : ℝ) / τ) * (((⌊τ⌋₊ : ℕ) : ℝ)⁻¹ * I ⌊τ⌋₊)) atTop
      (𝓝 (1 * L)) := (tendsto_nat_floor_div_atTop).mul (h.comp tendsto_nat_floor_atTop)
  have h2 : Tendsto (fun τ : ℝ => τ⁻¹ * (I τ - I ⌊τ⌋₊)) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_
      ((tendsto_const_nhds : Tendsto (fun _ : ℝ => C) atTop (𝓝 C)).div_atTop tendsto_id)
    filter_upwards [eventually_gt_atTop 0] with τ hτ
    rw [Real.norm_eq_abs, abs_mul, abs_inv, abs_of_pos hτ, inv_mul_eq_div, id]
    exact div_le_div_of_nonneg_right (hI τ hτ.le) hτ.le
  rw [one_mul] at h1
  have := h1.add h2
  rw [add_zero] at this
  refine this.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with τ hτ
  have hfl : (0 : ℝ) < ⌊τ⌋₊ := by
    exact_mod_cast Nat.floor_pos.2 hτ
  have hτ0 : (0 : ℝ) < τ := by linarith
  field_simp
  ring

section Flow

variable {φ : ℝ → α → α} {f : α → ℝ} {C : ℝ}

/-- The time-one Birkhoff observable of a flow: `x ↦ ∫_0^1 f (φ s x) ds`. -/
noncomputable def flowUnit (φ : ℝ → α → α) (f : α → ℝ) (x : α) : ℝ :=
  ∫ s in (0 : ℝ)..1, f (φ s x)

/-- The limit of the time averages of `f` along the flow `φ` (defined as the Birkhoff limit
of `flowUnit φ f` under the time-one map `φ 1`). -/
noncomputable def flowLimit (φ : ℝ → α → α) (f : α → ℝ) : α → ℝ :=
  birkhoffLimit (φ 1) (flowUnit φ f)

lemma measurable_flow_apply (hφ : Measurable fun p : ℝ × α => φ p.1 p.2) (x : α) :
    Measurable fun t => φ t x :=
  hφ.comp (measurable_id.prodMk measurable_const)

lemma intervalIntegrable_flow (hφ : Measurable fun p : ℝ × α => φ p.1 p.2) (hf : Measurable f)
    (hC : ∀ x, |f x| ≤ C) (x : α) (a b : ℝ) :
    IntervalIntegrable (fun t => f (φ t x)) volume a b :=
  (intervalIntegrable_const (c := C)).mono_fun'
    (hf.comp (measurable_flow_apply hφ x)).aestronglyMeasurable
    (ae_of_all _ fun t => show ‖f (φ t x)‖ ≤ C by rw [Real.norm_eq_abs]; exact hC _)

omit [MeasurableSpace α] in
lemma abs_integral_flow_le (hC : ∀ x, |f x| ≤ C) (x : α) (a b : ℝ) :
    |∫ t in a..b, f (φ t x)| ≤ C * |b - a| := by
  rw [← Real.norm_eq_abs]
  exact intervalIntegral.norm_integral_le_of_norm_le_const fun t _ => by
    rw [Real.norm_eq_abs]; exact hC _

lemma measurable_flowUnit (hφ : Measurable fun p : ℝ × α => φ p.1 p.2) (hf : Measurable f) :
    Measurable (flowUnit φ f) := by
  have h : flowUnit φ f = fun x => ∫ s, f (φ s x) ∂(volume.restrict (Ioc (0 : ℝ) 1)) := by
    funext x; rw [flowUnit, intervalIntegral.integral_of_le zero_le_one]
  rw [h]
  have hm : StronglyMeasurable fun p : α × ℝ => f (φ p.2 p.1) :=
    (hf.comp (hφ.comp measurable_swap)).stronglyMeasurable
  exact (hm.integral_prod_right' (ν := volume.restrict (Ioc (0 : ℝ) 1))).measurable

omit [MeasurableSpace α] in
lemma abs_flowUnit_le (hC : ∀ x, |f x| ≤ C) (x : α) : |flowUnit φ f x| ≤ C := by
  simpa [flowUnit] using abs_integral_flow_le (φ := φ) hC x 0 1

omit [MeasurableSpace α] in
lemma flowUnit_iterate_aux (hadd : ∀ s t x, φ (s + t) x = φ s (φ t x)) (k : ℕ) (x : α) :
    flowUnit φ f ((φ 1)^[k] x) = ∫ s in (0 : ℝ)..1, f (φ (s + k) x) := by
  induction k generalizing x with
  | zero => simp [flowUnit]
  | succ k ih =>
    rw [Function.iterate_succ_apply, ih (φ 1 x)]
    congr 1; funext s
    rw [← hadd]; push_cast; ring_nf

omit [MeasurableSpace α] in
lemma flowUnit_iterate (hadd : ∀ s t x, φ (s + t) x = φ s (φ t x)) (k : ℕ) (x : α) :
    flowUnit φ f ((φ 1)^[k] x) = ∫ t in (k : ℝ)..(k + 1), f (φ t x) := by
  rw [flowUnit_iterate_aux hadd, intervalIntegral.integral_comp_add_right
    (f := fun t => f (φ t x)), zero_add, add_comm]

lemma birkhoffSum_flowUnit (hφ : Measurable fun p : ℝ × α => φ p.1 p.2) (hf : Measurable f)
    (hC : ∀ x, |f x| ≤ C) (hadd : ∀ s t x, φ (s + t) x = φ s (φ t x)) (n : ℕ) (x : α) :
    birkhoffSum (φ 1) (flowUnit φ f) n x = ∫ t in (0 : ℝ)..n, f (φ t x) := by
  rw [birkhoffSum]
  simp_rw [flowUnit_iterate hadd]
  have := intervalIntegral.sum_integral_adjacent_intervals (μ := volume)
    (f := fun t => f (φ t x)) (a := fun k : ℕ => (k : ℝ)) (n := n)
    (fun k _ => intervalIntegrable_flow hφ hf hC x _ _)
  simpa using this

lemma birkhoffAverage_flowUnit (hφ : Measurable fun p : ℝ × α => φ p.1 p.2) (hf : Measurable f)
    (hC : ∀ x, |f x| ≤ C) (hadd : ∀ s t x, φ (s + t) x = φ s (φ t x)) (n : ℕ) (x : α) :
    birkhoffAverage ℝ (φ 1) (flowUnit φ f) n x = (n : ℝ)⁻¹ * ∫ t in (0 : ℝ)..n, f (φ t x) := by
  rw [birkhoffAverage_eq_div, birkhoffSum_flowUnit hφ hf hC hadd, div_eq_inv_mul]

lemma integrable_flowUnit [IsFiniteMeasure μ] (hφ : Measurable fun p : ℝ × α => φ p.1 p.2)
    (hf : Measurable f) (hC : ∀ x, |f x| ≤ C) : Integrable (flowUnit φ f) μ :=
  Integrable.of_bound (measurable_flowUnit hφ hf).aestronglyMeasurable C
    (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact abs_flowUnit_le hC x)

/-- **Pointwise ergodic theorem for flows.**  For a jointly measurable measure-preserving flow `φ`
of a finite measure space and a bounded measurable `f`, the time averages
`τ⁻¹ ∫_0^τ f (φ t x) dt` converge, as `τ → ∞`, for almost every `x`, to `flowLimit φ f x`. -/
theorem ae_tendsto_flowLimit [IsFiniteMeasure μ] (hφ : Measurable fun p : ℝ × α => φ p.1 p.2)
    (hadd : ∀ s t x, φ (s + t) x = φ s (φ t x)) (hpres : ∀ t, MeasurePreserving (φ t) μ μ)
    (hf : Measurable f) (hC : ∀ x, |f x| ≤ C) :
    ∀ᵐ x ∂μ, Tendsto (fun τ : ℝ => τ⁻¹ * ∫ t in (0 : ℝ)..τ, f (φ t x)) atTop
      (𝓝 (flowLimit φ f x)) := by
  filter_upwards [ae_tendsto_birkhoffLimit_of_measurable (hpres 1) (measurable_flowUnit hφ hf)
    (integrable_flowUnit hφ hf hC)] with x hx
  simp_rw [birkhoffAverage_flowUnit hφ hf hC hadd] at hx
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC x)
  refine tendsto_real_of_tendsto_nat (I := fun τ => ∫ t in (0 : ℝ)..τ, f (φ t x)) (C := C)
    (fun τ hτ => ?_) hx
  rw [intervalIntegral.integral_interval_sub_left (intervalIntegrable_flow hφ hf hC x _ _)
    (intervalIntegrable_flow hφ hf hC x _ _)]
  refine (abs_integral_flow_le hC x _ _).trans ?_
  have h1 := Nat.floor_le hτ
  have h2 := Nat.lt_floor_add_one τ
  rw [abs_of_nonneg (by linarith)]
  nlinarith

/-- The limit of the time averages is invariant under the flow, at every point. -/
theorem flowLimit_apply (hφ : Measurable fun p : ℝ × α => φ p.1 p.2) (hf : Measurable f)
    (hC : ∀ x, |f x| ≤ C) (hadd : ∀ s t x, φ (s + t) x = φ s (φ t x)) (s : ℝ) (x : α) :
    flowLimit φ f (φ s x) = flowLimit φ f x := by
  apply birkhoffLimit_eq_of_tendsto_iff
  intro c
  apply tendsto_iff_of_abs_sub_le (K := 2 * C * |s|)
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [birkhoffAverage_flowUnit hφ hf hC hadd, birkhoffAverage_flowUnit hφ hf hC hadd]
  have hii := intervalIntegrable_flow hφ hf hC x
  have key : |(∫ t in (0 : ℝ)..n, f (φ t (φ s x))) - ∫ t in (0 : ℝ)..n, f (φ t x)| ≤
      2 * C * |s| := by
    have e : ∫ t in (0 : ℝ)..n, f (φ t (φ s x)) = ∫ t in s..n + s, f (φ t x) := by
      simp_rw [← hadd]
      rw [intervalIntegral.integral_comp_add_right (f := fun t => f (φ t x)), zero_add]
    rw [e, intervalIntegral.integral_interval_sub_interval_comm' (hii _ _) (hii _ _) (hii _ _)]
    have b1 := abs_integral_flow_le (φ := φ) hC x n (n + s)
    have b2 := abs_integral_flow_le (φ := φ) hC x 0 s
    rw [add_sub_cancel_left] at b1
    rw [sub_zero] at b2
    linarith [abs_sub (∫ t in (n : ℝ)..n + s, f (φ t x)) (∫ t in (0 : ℝ)..s, f (φ t x))]
  rw [← mul_sub, abs_mul, abs_inv, Nat.abs_cast, inv_mul_eq_div]
  exact div_le_div_of_nonneg_right key (Nat.cast_nonneg n)

lemma integral_flowUnit [IsFiniteMeasure μ] (hφ : Measurable fun p : ℝ × α => φ p.1 p.2)
    (hpres : ∀ t, MeasurePreserving (φ t) μ μ) (hf : Measurable f) (hC : ∀ x, |f x| ≤ C) :
    ∫ x, flowUnit φ f x ∂μ = ∫ x, f x ∂μ := by
  set ν := volume.restrict (Ioc (0 : ℝ) 1) with hν
  have : IsFiniteMeasure ν := ⟨by simp [ν]⟩
  have h1 : ∀ x, flowUnit φ f x = ∫ s, f (φ s x) ∂ν := fun x => by
    rw [flowUnit, intervalIntegral.integral_of_le zero_le_one]
  simp_rw [h1]
  have hint : Integrable (Function.uncurry fun x s => f (φ s x)) (μ.prod ν) :=
    Integrable.of_bound (hf.comp (hφ.comp measurable_swap)).aestronglyMeasurable C
      (ae_of_all _ fun p => by rw [Real.norm_eq_abs]; exact hC _)
  rw [integral_integral_swap hint]
  have h2 : ∀ s, ∫ x, f (φ s x) ∂μ = ∫ x, f x ∂μ := fun s => by
    rw [← integral_map (hpres s).measurable.aemeasurable hf.aestronglyMeasurable,
      (hpres s).map_eq]
  simp_rw [h2]
  simp [ν]

/-- `∫ flowLimit φ f = ∫ f`. -/
theorem integral_flowLimit [IsFiniteMeasure μ] (hφ : Measurable fun p : ℝ × α => φ p.1 p.2)
    (hpres : ∀ t, MeasurePreserving (φ t) μ μ) (hf : Measurable f) (hC : ∀ x, |f x| ≤ C) :
    ∫ x, flowLimit φ f x ∂μ = ∫ x, f x ∂μ := by
  rw [flowLimit, integral_birkhoffLimit (hpres 1) (integrable_flowUnit hφ hf hC),
    integral_flowUnit hφ hpres hf hC]

/-- **Pointwise ergodic theorem for ergodic flows.**  Let `φ` be a jointly measurable flow
(`φ (s + t) = φ s ∘ φ t`) preserving the probability measure `μ`, ergodic in the sense that
every measurable set `A` with `φ t ⁻¹' A = A` for all `t` is null or conull.  Then for every
bounded measurable `f`, for almost every `x`, `τ⁻¹ ∫_0^τ f (φ t x) dt → ∫ f dμ`. -/
theorem ae_tendsto_flowAverage_integral [IsProbabilityMeasure μ]
    (hφ : Measurable fun p : ℝ × α => φ p.1 p.2) (hadd : ∀ s t x, φ (s + t) x = φ s (φ t x))
    (hpres : ∀ t, MeasurePreserving (φ t) μ μ)
    (herg : ∀ A : Set α, MeasurableSet A → (∀ t, φ t ⁻¹' A = A) → μ A = 0 ∨ μ Aᶜ = 0)
    (hf : Measurable f) (hC : ∀ x, |f x| ≤ C) :
    ∀ᵐ x ∂μ, Tendsto (fun τ : ℝ => τ⁻¹ * ∫ t in (0 : ℝ)..τ, f (φ t x)) atTop
      (𝓝 (∫ x, f x ∂μ)) := by
  have hLm : Measurable (flowLimit φ f) :=
    measurable_birkhoffLimit (hpres 1).measurable (measurable_flowUnit hφ hf)
  obtain ⟨c, hc⟩ : ∃ c, flowLimit φ f =ᵐ[μ] Function.const α c := by
    refine exists_eventuallyEq_const_of_forall_separating MeasurableSet (fun U hU => ?_)
    have hA : MeasurableSet (flowLimit φ f ⁻¹' U) := hLm hU
    have hinv : ∀ t, φ t ⁻¹' (flowLimit φ f ⁻¹' U) = flowLimit φ f ⁻¹' U := fun t => by
      ext x; simp only [mem_preimage, flowLimit_apply hφ hf hC hadd]
    rcases herg _ hA hinv with h | h
    · right; exact measure_eq_zero_iff_ae_notMem.1 h
    · left
      filter_upwards [measure_eq_zero_iff_ae_notMem.1 h] with x hx
      simpa using hx
  have hint := integral_flowLimit hφ hpres hf hC
  rw [integral_congr_ae hc] at hint
  simp only [Function.const_apply, integral_const, probReal_univ, one_smul] at hint
  filter_upwards [ae_tendsto_flowLimit hφ hadd hpres hf hC, hc] with x h1 h2
  rwa [h2, Function.const_apply, hint] at h1

end Flow

/-! ### Generic points -/

section Generic

variable {Y : Type*} [PseudoMetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
  {φ : ℝ → Y → Y} {ν : Measure Y}

/-- The empirical measure `τ⁻¹ ∫_0^τ δ_{φ t y} dt` of the orbit segment `{φ t y : 0 < t ≤ τ}`. -/
noncomputable def flowEmpirical (φ : ℝ → Y → Y) (τ : ℝ) (y : Y) : Measure Y :=
  (ENNReal.ofReal τ)⁻¹ • (volume.restrict (Ioc (0 : ℝ) τ)).map (fun t => φ t y)

omit [PseudoMetricSpace Y] [BorelSpace Y] in
lemma isProbabilityMeasure_flowEmpirical {y : Y} (hφy : Measurable fun t => φ t y) {τ : ℝ}
    (hτ : 0 < τ) : IsProbabilityMeasure (flowEmpirical φ τ y) := by
  constructor
  rw [flowEmpirical, FunLike.coe_smul, Pi.smul_apply, Measure.map_apply hφy MeasurableSet.univ,
    preimage_univ, Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero, smul_eq_mul,
    ENNReal.inv_mul_cancel (by simpa using hτ) ENNReal.ofReal_ne_top]

omit [PseudoMetricSpace Y] [BorelSpace Y] in
lemma integral_flowEmpirical {y : Y} (hφy : Measurable fun t => φ t y) {τ : ℝ} (hτ : 0 < τ)
    {f : Y → ℝ} (hf : Measurable f) :
    ∫ x, f x ∂(flowEmpirical φ τ y) = τ⁻¹ * ∫ t in (0 : ℝ)..τ, f (φ t y) := by
  rw [flowEmpirical, integral_smul_measure, integral_map hφy.aemeasurable hf.aestronglyMeasurable,
    intervalIntegral.integral_of_le hτ.le, ENNReal.toReal_inv, ENNReal.toReal_ofReal hτ.le,
    smul_eq_mul]

/-- The continuous approximation `min 1 (j · dist(y, Vᶜ))` of the indicator of `V` from below. -/
noncomputable def approxIndicator (V : Set Y) (j : ℕ) (y : Y) : ℝ :=
  min 1 (j * Metric.infDist y Vᶜ)

omit [MeasurableSpace Y] [BorelSpace Y] in
lemma continuous_approxIndicator (V : Set Y) (j : ℕ) : Continuous (approxIndicator V j) :=
  continuous_const.min (continuous_const.mul (Metric.continuous_infDist_pt _))

omit [MeasurableSpace Y] [BorelSpace Y] in
lemma approxIndicator_nonneg (V : Set Y) (j : ℕ) (y : Y) : 0 ≤ approxIndicator V j y :=
  le_min zero_le_one (mul_nonneg (Nat.cast_nonneg _) Metric.infDist_nonneg)

omit [MeasurableSpace Y] [BorelSpace Y] in
lemma approxIndicator_le_one (V : Set Y) (j : ℕ) (y : Y) : approxIndicator V j y ≤ 1 :=
  min_le_left _ _

omit [MeasurableSpace Y] [BorelSpace Y] in
lemma abs_approxIndicator_le (V : Set Y) (j : ℕ) (y : Y) : |approxIndicator V j y| ≤ 1 := by
  rw [abs_of_nonneg (approxIndicator_nonneg V j y)]; exact approxIndicator_le_one V j y

omit [MeasurableSpace Y] [BorelSpace Y] in
lemma approxIndicator_of_notMem {V : Set Y} (j : ℕ) {y : Y} (hy : y ∉ V) :
    approxIndicator V j y = 0 := by
  rw [approxIndicator, Metric.infDist_zero_of_mem (show y ∈ Vᶜ from hy), mul_zero,
    min_eq_right zero_le_one]

omit [MeasurableSpace Y] [BorelSpace Y] in
lemma tendsto_approxIndicator {V : Set Y} (hV : IsOpen V) (hVc : Vᶜ.Nonempty) (y : Y) :
    Tendsto (fun j : ℕ => approxIndicator V j y) atTop (𝓝 (V.indicator 1 y)) := by
  by_cases hy : y ∈ V
  · have hd : 0 < Metric.infDist y Vᶜ :=
      (hV.isClosed_compl.notMem_iff_infDist_pos hVc).1 (by simpa using hy)
    rw [indicator_of_mem hy, Pi.one_apply]
    refine tendsto_const_nhds.congr' ?_
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / Metric.infDist y Vᶜ)
    filter_upwards [eventually_ge_atTop N] with j hj
    have hNj : (N : ℝ) ≤ j := by exact_mod_cast hj
    rw [div_lt_iff₀ hd] at hN
    rw [approxIndicator, min_eq_left (by nlinarith)]
  · rw [indicator_of_notMem hy]
    simp only [approxIndicator_of_notMem _ hy]
    exact tendsto_const_nhds

lemma tendsto_integral_approxIndicator [IsFiniteMeasure ν] {V : Set Y} (hV : IsOpen V)
    (hVc : Vᶜ.Nonempty) :
    Tendsto (fun j : ℕ => ∫ y, approxIndicator V j y ∂ν) atTop (𝓝 (ν.real V)) := by
  have := tendsto_integral_of_dominated_convergence (μ := ν)
    (F := fun j y => approxIndicator V j y) (f := V.indicator 1) (fun _ => 1)
    (fun j => (continuous_approxIndicator V j).measurable.aestronglyMeasurable)
    (integrable_const 1) (fun j => ae_of_all _ fun y => by
      rw [Real.norm_eq_abs]; exact abs_approxIndicator_le V j y)
    (ae_of_all _ (tendsto_approxIndicator hV hVc))
  rwa [integral_indicator_one hV.measurableSet] at this

lemma ofReal_integral_approxIndicator_le (ρ : Measure Y) [IsFiniteMeasure ρ] {V : Set Y}
    (hV : MeasurableSet V) (j : ℕ) :
    ENNReal.ofReal (∫ y, approxIndicator V j y ∂ρ) ≤ ρ V := by
  rw [ofReal_integral_eq_lintegral_ofReal
    (Integrable.of_bound (continuous_approxIndicator V j).measurable.aestronglyMeasurable 1
      (ae_of_all _ fun y => by rw [Real.norm_eq_abs]; exact abs_approxIndicator_le V j y))
    (ae_of_all _ fun y => approxIndicator_nonneg V j y)]
  calc ∫⁻ y, ENNReal.ofReal (approxIndicator V j y) ∂ρ ≤ ∫⁻ y, V.indicator 1 y ∂ρ :=
        lintegral_mono fun y => by
          by_cases hy : y ∈ V
          · rw [indicator_of_mem hy, Pi.one_apply]
            exact ENNReal.ofReal_le_one.2 (approxIndicator_le_one V j y)
          · rw [approxIndicator_of_notMem j hy, ENNReal.ofReal_zero]; exact zero_le
    _ = ρ V := lintegral_indicator_one hV

omit [PseudoMetricSpace Y] [BorelSpace Y] in
/-- Inner approximation of open sets by finite unions from a countable family. -/
lemma exists_finset_approx [TopologicalSpace Y] (ν : Measure Y) {e : ℕ → Set Y} {B : Set (Set Y)}
    (hB : TopologicalSpace.IsTopologicalBasis B) (he : B ⊆ range e) {G : Set Y} (hG : IsOpen G)
    {b : ℝ≥0∞} (hb : b < ν G) : ∃ s : Finset ℕ, (⋃ n ∈ s, e n) ⊆ G ∧ b < ν (⋃ n ∈ s, e n) := by
  classical
  let W : ℕ → Set Y := fun n => ⋃ k ∈ (Finset.range n).filter (fun k => e k ⊆ G), e k
  have hWmono : Monotone W := fun m n hmn y hy => by
    simp only [W, mem_iUnion, Finset.mem_filter, Finset.mem_range] at hy ⊢
    obtain ⟨k, ⟨hk1, hk2⟩, hk3⟩ := hy
    exact ⟨k, ⟨by omega, hk2⟩, hk3⟩
  have hWU : ⋃ n, W n = G := by
    ext y
    simp only [W, mem_iUnion, Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨n, k, ⟨-, hk⟩, hy⟩; exact hk hy
    · intro hy
      obtain ⟨U, hU, hyU, hUG⟩ := hB.exists_subset_of_mem_open hy hG
      obtain ⟨k, rfl⟩ := he hU
      exact ⟨k + 1, k, ⟨by omega, hUG⟩, hyU⟩
  have := tendsto_measure_iUnion_atTop (μ := ν) hWmono
  rw [hWU] at this
  obtain ⟨n, hn⟩ := (this.eventually (lt_mem_nhds hb)).exists
  exact ⟨_, iUnion₂_subset fun k hk => (Finset.mem_filter.1 hk).2, hn⟩

end Generic

/-! ### The horocycle flow on an `SL(2, ℝ)`-space -/

section Horocycle

private lemma continuous_uSL' : Continuous SL2.uSL := by
  refine Continuous.subtype_mk (continuous_matrix fun i j => ?_) _
  fin_cases i <;> fin_cases j <;> simp [SL2.u] <;> fun_prop

variable {Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y]
  [MulAction SL(2, ℝ) Y] [ContinuousSMul SL(2, ℝ) Y]

lemma measurable_horocycleFlow :
    Measurable fun p : ℝ × Y => SL2.uSL p.1 • p.2 :=
  (continuous_smul.comp ((continuous_uSL'.comp continuous_fst).prodMk continuous_snd)).measurable

omit [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y]
  [ContinuousSMul SL(2, ℝ) Y] in
lemma horocycleFlow_add (s t : ℝ) (y : Y) :
    SL2.uSL (s + t) • y = SL2.uSL s • (SL2.uSL t • y) := by
  rw [← SL2.uSL_mul, mul_smul]

lemma measurePreserving_horocycleFlow (ν : Measure Y)
    [SMulInvariantMeasure horocycleSubgroup Y ν] (t : ℝ) :
    MeasurePreserving (fun y : Y => SL2.uSL t • y) ν ν := by
  have hm : Measurable (fun y : Y => SL2.uSL t • y) := (continuous_const_smul _).measurable
  refine ⟨hm, Measure.ext fun s hs => ?_⟩
  rw [Measure.map_apply hm hs]
  exact SMulInvariantMeasure.measure_preimage_smul
    (⟨SL2.uSL t, uSL_mem_horocycleSubgroup t⟩ : horocycleSubgroup) hs

omit [TopologicalSpace Y] [BorelSpace Y] [ContinuousSMul SL(2, ℝ) Y] in
/-- A measurable set invariant under every `u_t` is null or conull for a
`horocycleSubgroup`-ergodic measure. -/
lemma horocycleFlow_ergodic (ν : Measure Y) [ErgodicSMul horocycleSubgroup Y ν] {A : Set Y}
    (hA : MeasurableSet A) (hinv : ∀ t, (fun y : Y => SL2.uSL t • y) ⁻¹' A = A) :
    ν A = 0 ∨ ν Aᶜ = 0 := by
  let S : Subgroup SL(2, ℝ) :=
    { carrier := {g | (fun y : Y => g • y) ⁻¹' A = A}
      one_mem' := by ext y; simp
      mul_mem' := fun {a b} ha hb => by
        ext y
        have ha' := Set.ext_iff.1 ha (b • y)
        have hb' := Set.ext_iff.1 hb y
        simp only [mem_preimage] at ha' hb' ⊢
        rw [mul_smul, ha', hb']
      inv_mem' := fun {a} ha => by
        ext y
        have ha' := Set.ext_iff.1 ha (a⁻¹ • y)
        simp only [mem_preimage, smul_inv_smul] at ha' ⊢
        exact ha'.symm }
  have hle : horocycleSubgroup ≤ S := (Subgroup.closure_le S).2 (range_subset_iff.2 hinv)
  have h := ErgodicSMul.aeconst_of_forall_preimage_smul_ae_eq (G := horocycleSubgroup) (μ := ν) hA
    fun g => by
      have h1 : (fun y : Y => (g : SL(2, ℝ)) • y) ⁻¹' A = A := hle g.2
      change (fun y : Y => (g : SL(2, ℝ)) • y) ⁻¹' A =ᵐ[ν] A
      rw [h1]
  rcases eventuallyEmptyOrUniv_iff'.1 h with h | h
  · exact Or.inl (ae_eq_empty.1 h)
  · exact Or.inr (ae_eq_univ.1 h)

/-- **Pointwise ergodic theorem for the horocycle flow.**  If `ν` is a probability measure on an
`SL(2, ℝ)`-space that is ergodic for the horocycle group `U = {u_t}`, then for every bounded
measurable `f`, for `ν`-almost every `y`, `τ⁻¹ ∫_0^τ f (u_t • y) dt → ∫ f dν`. -/
theorem ae_tendsto_horocycleAverage_integral (ν : Measure Y) [IsProbabilityMeasure ν]
    [ErgodicSMul horocycleSubgroup Y ν] {f : Y → ℝ} {C : ℝ} (hf : Measurable f)
    (hC : ∀ y, |f y| ≤ C) :
    ∀ᵐ y ∂ν, Tendsto (fun τ : ℝ => τ⁻¹ * ∫ t in (0 : ℝ)..τ, f (SL2.uSL t • y)) atTop
      (𝓝 (∫ y, f y ∂ν)) :=
  ae_tendsto_flowAverage_integral (φ := fun t y => SL2.uSL t • y) measurable_horocycleFlow
    horocycleFlow_add (measurePreserving_horocycleFlow ν)
    (fun _ hA hinv => horocycleFlow_ergodic ν hA hinv) hf hC

end Horocycle

end RationalBilliards
