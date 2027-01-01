/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Occupied cells, total variation and domination

General measure-theoretic facts used in Section 8 of the paper.

* `unifFin 𝒞`: the uniform probability measure on a finite nonempty type.
* `TVLe μ ν e`: "the total variation distance of `μ` and `ν` is at most `e`", phrased as a
  two-sided bound on all measurable events; it is symmetric, satisfies the triangle inequality
  and does not increase under measurable maps.
* `measure_le_lintegral_card_fiber` (Lemma 8.7): if the joint law `ν` of a cell and some data
  is within `e` of `Unif ⊗ lam`, then a measurable relation `R` has `ν`-mass at most the
  `lam`-average of the proportion of cells in the fiber of `R`, plus `e`.  The proof evaluates
  the product measure of `R` fiberwise; the uniform measure of a fiber is its cardinality
  divided by the number of cells.
* `average_le_of_dominated` (Remark 8.6): domination of measures passes to averages of
  integrals of images.
* `sum_restrict_le_of_bounded_overlap` (counting step of Lemma 8.5): a sum of measures
  dominated by restrictions of `μ` to sets of bounded overlap is dominated by a multiple of `μ`.
-/

open MeasureTheory Set
open scoped ENNReal

namespace RationalBilliards

/-- the uniform probability measure on a finite nonempty type -/
noncomputable def unifFin (𝒞 : Type*) [Fintype 𝒞] [MeasurableSpace 𝒞] : Measure 𝒞 :=
  (Fintype.card 𝒞 : ℝ≥0∞)⁻¹ • Measure.count

/-- the uniform measure of a finite set of cells is its cardinality divided by the number of
cells -/
lemma unifFin_apply_finset (𝒞 : Type*) [Fintype 𝒞] [MeasurableSpace 𝒞]
    [MeasurableSingletonClass 𝒞] (s : Finset 𝒞) :
    unifFin 𝒞 (s : Set 𝒞) = (s.card : ℝ≥0∞) / (Fintype.card 𝒞 : ℝ≥0∞) := by
  rw [unifFin, smul_apply, Measure.count_apply_finset, smul_eq_mul, div_eq_mul_inv,
    mul_comm]

instance (𝒞 : Type*) [Fintype 𝒞] [Nonempty 𝒞] [MeasurableSpace 𝒞] [MeasurableSingletonClass 𝒞] :
    IsProbabilityMeasure (unifFin 𝒞) := by
  refine ⟨?_⟩
  have h := unifFin_apply_finset 𝒞 (Finset.univ : Finset 𝒞)
  rw [Finset.coe_univ, Finset.card_univ] at h
  rw [h]
  exact ENNReal.div_self (by exact_mod_cast Fintype.card_ne_zero) (ENNReal.natCast_ne_top _)

/-- total variation "defined by a supremum over events" as a hypothesis: `TVLe μ ν e` -/
def TVLe {X : Type*} [MeasurableSpace X] (μ ν : Measure X) (e : ℝ≥0∞) : Prop :=
  ∀ E : Set X, MeasurableSet E → μ E ≤ ν E + e ∧ ν E ≤ μ E + e

lemma TVLe.symm {X : Type*} [MeasurableSpace X] {μ ν : Measure X} {e : ℝ≥0∞}
    (h : TVLe μ ν e) : TVLe ν μ e :=
  fun E hE => ⟨(h E hE).2, (h E hE).1⟩

/-- total variation does not increase under measurable maps -/
lemma TVLe.map {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {μ ν : Measure X}
    {e : ℝ≥0∞} (h : TVLe μ ν e) {f : X → Y} (hf : Measurable f) :
    TVLe (μ.map f) (ν.map f) e := by
  intro E hE
  rw [Measure.map_apply hf hE, Measure.map_apply hf hE]
  exact h _ (hf hE)

/-- **Lemma 8.7 (occupied cells on a fixed fiber).**  Let `ν` be the joint law of a cell
`C ∈ 𝒞` (finite) and data `V ∈ 𝒱`, `lam` its marginal on `𝒱`, and suppose `ν` is within `e` of
`Unif ⊗ lam` in total variation.  Then for a measurable relation `R ⊆ 𝒞 × 𝒱` (the cells having
positive conditional mass of an event), `ν R ≤ ∫ #R_v / #𝒞 dlam(v) + e`. -/
theorem measure_le_lintegral_card_fiber {𝒞 𝒱 : Type*} [Fintype 𝒞] [Nonempty 𝒞]
    [MeasurableSpace 𝒞] [MeasurableSingletonClass 𝒞] [MeasurableSpace 𝒱]
    (ν : Measure (𝒞 × 𝒱)) (lam : Measure 𝒱) [SFinite lam] {e : ℝ≥0∞}
    (h : TVLe ν ((unifFin 𝒞).prod lam) e) {R : Set (𝒞 × 𝒱)} (hR : MeasurableSet R)
    [∀ v, DecidablePred fun c : 𝒞 => (c, v) ∈ R] :
    ν R ≤ (∫⁻ v, ((Finset.univ.filter fun c : 𝒞 => (c, v) ∈ R).card : ℝ≥0∞) /
      (Fintype.card 𝒞 : ℝ≥0∞) ∂lam) + e := by
  refine (h R hR).1.trans_eq ?_
  rw [Measure.prod_apply_symm hR]
  congr 1
  refine lintegral_congr fun v => ?_
  rw [← unifFin_apply_finset]
  congr 1
  ext c
  simp

/-- **Remark 8.6 (transferring exceptional sets)**: domination passes to averages and images -/
theorem average_le_of_dominated {X Y : Type*} [MeasurableSpace X] (N : ℕ)
    (ξ ρ : ℕ → Measure X) (Cdom : ℝ≥0∞) (hdom : ∀ j, j < N → ξ j ≤ Cdom • ρ j)
    (Ψ : ℕ → X → Y) (f : Y → ℝ≥0∞) :
    ∑ j ∈ Finset.range N, ∫⁻ x, f (Ψ j x) ∂(ξ j) ≤
      Cdom * ∑ j ∈ Finset.range N, ∫⁻ x, f (Ψ j x) ∂(ρ j) := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j hj => ?_
  calc ∫⁻ x, f (Ψ j x) ∂(ξ j) ≤ ∫⁻ x, f (Ψ j x) ∂(Cdom • ρ j) :=
        lintegral_mono' (hdom j (Finset.mem_range.1 hj)) le_rfl
    _ = Cdom * ∫⁻ x, f (Ψ j x) ∂(ρ j) := by rw [lintegral_smul_measure, smul_eq_mul]

/-- the number of sets of a family containing a point, as a sum of indicators -/
private lemma tsum_indicator_eq_encard {X ι : Type*} (G : ι → Set X) (x : X) :
    ∑' m, (G m).indicator (fun _ => (1 : ℝ≥0∞)) x = ({m : ι | x ∈ G m}.encard : ℝ≥0∞) := by
  classical
  rw [← ENNReal.tsum_set_one, tsum_subtype {m : ι | x ∈ G m} (fun _ => (1 : ℝ≥0∞))]
  refine tsum_congr fun m => ?_
  by_cases hm : x ∈ G m <;> simp [indicator, hm]

/-- **the counting step of Lemma 8.5 (domination of the corrected partner)**: if a measure `λ'`
on `X` is a sum over integers `m` of measures `λ'_m`, each dominated by `C₁ • (μ.restrict (G m))`,
and every point lies in at most `M` of the sets `G m`, then `λ' ≤ (C₁ * M) • μ`. -/
theorem sum_restrict_le_of_bounded_overlap {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (lam' : ℤ → Measure X) (G : ℤ → Set X) (hG : ∀ m, MeasurableSet (G m)) (C₁ : ℝ≥0∞) (M : ℕ)
    (hdom : ∀ m, lam' m ≤ C₁ • μ.restrict (G m))
    (hoverlap : ∀ x, {m : ℤ | x ∈ G m}.encard ≤ M) :
    Measure.sum lam' ≤ (C₁ * M) • μ := by
  refine Measure.le_iff.2 fun E hE => ?_
  have hpt : ∀ x, ∑' m, (G m).indicator (fun _ => (1 : ℝ≥0∞)) x ≤ (M : ℝ≥0∞) := by
    intro x
    rw [tsum_indicator_eq_encard]
    have := ENat.toENNReal_le.2 (hoverlap x)
    simpa using this
  have hsum : ∑' m, μ (G m ∩ E) ≤ (M : ℝ≥0∞) * μ E := by
    calc ∑' m, μ (G m ∩ E)
        = ∑' m, ∫⁻ x in E, (G m).indicator (fun _ => (1 : ℝ≥0∞)) x ∂μ := by
          refine tsum_congr fun m => ?_
          rw [lintegral_indicator (hG m), setLIntegral_one, Measure.restrict_apply' hE]
      _ = ∫⁻ x in E, ∑' m, (G m).indicator (fun _ => (1 : ℝ≥0∞)) x ∂μ :=
          (lintegral_tsum fun m => (measurable_const.indicator (hG m)).aemeasurable).symm
      _ ≤ ∫⁻ _ in E, (M : ℝ≥0∞) ∂μ := lintegral_mono hpt
      _ = (M : ℝ≥0∞) * μ E := by rw [setLIntegral_const]
  calc Measure.sum lam' E = ∑' m, lam' m E := Measure.sum_apply _ hE
    _ ≤ ∑' m, C₁ * μ (G m ∩ E) := by
        refine tsum_le_tsum fun m => ?_
        have := Measure.le_iff'.1 (hdom m) E
        rwa [smul_apply, smul_eq_mul, Measure.restrict_apply' (hG m), inter_comm] at this
    _ = C₁ * ∑' m, μ (G m ∩ E) := ENNReal.tsum_mul_left
    _ ≤ C₁ * ((M : ℝ≥0∞) * μ E) := by gcongr
    _ = ((C₁ * M) • μ) E := by rw [smul_apply, smul_eq_mul, mul_assoc]

end RationalBilliards
