/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec03_Simplicity.SphereAction
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.MeasureTheory.Measure.Decomposition.IntegralRNDeriv
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
import Mathlib.Probability.Kernel.MeasurableIntegral

/-!
# Equivariant families of probability measures over a measure-preserving flow

Let `φ` be a measurable flow on a probability space `(Ω, μ)` preserving `μ` (`Ω` an arbitrary
measurable space), and let `M` be a measurable cocycle of invertible `k × k` matrices over `φ`.
We prove that there is a Markov kernel `κ : Ω → Sph k` such that, for every `t`,
`(sphAct (M t x))_* κ x = κ (φ t x)` for `μ`-a.e. `x` (`exists_flow_equivariant_kernel`), and
that `κ` can moreover be chosen equivariant under a commuting measure-preserving involution
with its cocycle map and symmetric under the antipodal map (`exists_equivariant_kernel`).

This is the Krylov–Bogolyubov theorem for the skew product
`Φ t (x, u) = (φ t x, sphAct (M t x) u)` on `Ω × Sph k` with prescribed marginal `μ`.  Since
`Ω` carries no topology, the proof avoids weak-* compactness of measures on `Ω × Sph k`:

* `exists_invariant_mean`: the time averages of `G ∘ Φ t` over `[0, n]` along the section
  `x ↦ (x, u₀)` converge along a non-principal ultrafilter on `ℕ`; the limit is a *mean*
  (`IsMeanOver`: a positive linear functional on bounded measurable functions with marginal `μ`)
  which is invariant under every `Φ s`;
* `exists_kernel_of_mean`: a mean `Λ` is represented on the functions `1_A ⊗ f` (`indMul`),
  `f` continuous on a compact metric space `K`, by a Markov kernel: `A ↦ Λ (1_A ⊗ f)` is
  countably additive and dominated by `‖f‖ μ`, the Radon–Nikodym densities for `f` in a
  countable dense set extend, off a null set, to a state of `C(K, ℝ)`, and the
  Riesz–Markov–Kakutani theorem gives the measure `κ x`;
* `IsMeanOver.eq_of_indMul`: two means with marginal `μ` agreeing on the `1_A ⊗ f` agree on
  bounded measurable functions which are continuous in the second variable;
* `ae_map_eq_of_invariant`: invariance of the mean under one skew map gives the a.e.
  equivariance of the kernel;
* the two symmetrisations are the averages `½ (κ x + (κ (ι x)).map _)` and
  `½ (κ x + (κ x).map (sphAct (-1)))`.
-/

open MeasureTheory Filter Set TopologicalSpace
open scoped Topology ENNReal

namespace RationalBilliards

/-- A bounded measurable real function. -/
def BddMeas {α : Type*} [MeasurableSpace α] (G : α → ℝ) : Prop :=
  Measurable G ∧ ∃ C, ∀ p, |G p| ≤ C

namespace BddMeas

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {G G' : α → ℝ}

lemma add (h : BddMeas G) (h' : BddMeas G') : BddMeas fun p => G p + G' p := by
  obtain ⟨hm, C, hC⟩ := h
  obtain ⟨hm', C', hC'⟩ := h'
  exact ⟨hm.add hm', C + C', fun p => (abs_add_le _ _).trans (add_le_add (hC p) (hC' p))⟩

lemma const_mul (c : ℝ) (h : BddMeas G) : BddMeas fun p => c * G p := by
  obtain ⟨hm, C, hC⟩ := h
  refine ⟨hm.const_mul c, |c| * C, fun p => ?_⟩
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (hC p) (abs_nonneg c)

lemma sub (h : BddMeas G) (h' : BddMeas G') : BddMeas fun p => G p - G' p := by
  have := h.add (h'.const_mul (-1))
  simpa [sub_eq_add_neg] using this

lemma comp (h : BddMeas G) {F : β → α} (hF : Measurable F) : BddMeas fun q => G (F q) :=
  ⟨h.1.comp hF, h.2.imp fun _ hC q => hC (F q)⟩

lemma const (c : ℝ) : BddMeas fun _ : α => c := ⟨measurable_const, |c|, fun _ => le_rfl⟩

lemma sum {ι : Type*} (s : Finset ι) {F : ι → α → ℝ} (h : ∀ i ∈ s, BddMeas (F i)) :
    BddMeas fun p => ∑ i ∈ s, F i p := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using BddMeas.const (α := α) 0
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

lemma integrable (h : BddMeas G) (ν : Measure α) [IsFiniteMeasure ν] : Integrable G ν := by
  obtain ⟨hm, C, hC⟩ := h
  exact Integrable.of_bound hm.aestronglyMeasurable C (Eventually.of_forall fun p => hC p)

end BddMeas

/-- A mean on the bounded measurable functions on `Ω × K` whose marginal on `Ω` is `μ`:
a positive linear functional `Λ` with `Λ (h ∘ fst) = ∫ h ∂μ`. -/
structure IsMeanOver {Ω K : Type*} [MeasurableSpace Ω] [MeasurableSpace K] (μ : Measure Ω)
    (Λ : (Ω × K → ℝ) → ℝ) : Prop where
  add : ∀ {G G'}, BddMeas G → BddMeas G' → Λ (fun p => G p + G' p) = Λ G + Λ G'
  const_mul : ∀ (c : ℝ) {G}, BddMeas G → Λ (fun p => c * G p) = c * Λ G
  mono : ∀ {G G'}, BddMeas G → BddMeas G' → (∀ p, G p ≤ G' p) → Λ G ≤ Λ G'
  fst : ∀ {h : Ω → ℝ}, BddMeas h → Λ (fun p => h p.1) = ∫ x, h x ∂μ

section Mean

variable {Ω K : Type*} [MeasurableSpace Ω] [MeasurableSpace K] {μ : Measure Ω}
  {Φ : ℝ → Ω × K → Ω × K} {u₀ : K} {G G' : Ω × K → ℝ}

/-- The integral of `G` over the time-`t` image of the section `x ↦ (x, u₀)`. -/
private noncomputable def orbInt (μ : Measure Ω) (Φ : ℝ → Ω × K → Ω × K) (u₀ : K)
    (G : Ω × K → ℝ) (t : ℝ) : ℝ := ∫ x, G (Φ t (x, u₀)) ∂μ

/-- The time average of `orbInt` over `[0, n]`. -/
private noncomputable def orbAvg (μ : Measure Ω) (Φ : ℝ → Ω × K → Ω × K) (u₀ : K)
    (G : Ω × K → ℝ) (n : ℕ) : ℝ := (n : ℝ)⁻¹ * ∫ t in (0 : ℝ)..n, orbInt μ Φ u₀ G t

private lemma measurable_section (hΦ : Measurable fun q : ℝ × (Ω × K) => Φ q.1 q.2) (t : ℝ) :
    Measurable fun x : Ω => Φ t (x, u₀) :=
  hΦ.comp (measurable_const.prodMk (measurable_id.prodMk measurable_const))

private lemma orbInt_stronglyMeasurable [SFinite μ]
    (hΦ : Measurable fun q : ℝ × (Ω × K) => Φ q.1 q.2) (hG : Measurable G) :
    StronglyMeasurable (orbInt μ Φ u₀ G) := by
  have h : Measurable fun q : ℝ × Ω => G (Φ q.1 (q.2, u₀)) :=
    hG.comp (hΦ.comp (measurable_fst.prodMk (measurable_snd.prodMk measurable_const)))
  exact MeasureTheory.StronglyMeasurable.integral_prod_right' (ν := μ)
    (f := fun q : ℝ × Ω => G (Φ q.1 (q.2, u₀))) h.stronglyMeasurable

omit [MeasurableSpace K] in
private lemma abs_orbInt_le [IsProbabilityMeasure μ] {C : ℝ} (hC : ∀ p, |G p| ≤ C) (t : ℝ) :
    |orbInt μ Φ u₀ G t| ≤ C := by
  have := norm_integral_le_of_norm_le_const (μ := μ) (f := fun x => G (Φ t (x, u₀))) (C := C)
    (Eventually.of_forall fun x => hC _)
  simpa [orbInt] using this

private lemma orbInt_intervalIntegrable [IsProbabilityMeasure μ]
    (hΦ : Measurable fun q : ℝ × (Ω × K) => Φ q.1 q.2) (hG : BddMeas G) (a b : ℝ) :
    IntervalIntegrable (orbInt μ Φ u₀ G) volume a b := by
  obtain ⟨hm, C, hC⟩ := hG
  refine (intervalIntegrable_const (c := C)).mono_fun'
    (orbInt_stronglyMeasurable hΦ hm).aestronglyMeasurable (Eventually.of_forall fun t => ?_)
  change ‖orbInt μ Φ u₀ G t‖ ≤ C
  rw [Real.norm_eq_abs]
  exact abs_orbInt_le hC t

private lemma orbInt_add [IsProbabilityMeasure μ]
    (hΦ : Measurable fun q : ℝ × (Ω × K) => Φ q.1 q.2) (hG : BddMeas G) (hG' : BddMeas G')
    (t : ℝ) : orbInt μ Φ u₀ (fun p => G p + G' p) t = orbInt μ Φ u₀ G t + orbInt μ Φ u₀ G' t :=
  integral_add ((hG.comp (measurable_section hΦ t)).integrable μ)
    ((hG'.comp (measurable_section hΦ t)).integrable μ)

omit [MeasurableSpace K] in
private lemma orbInt_const_mul (c : ℝ) (t : ℝ) :
    orbInt μ Φ u₀ (fun p => c * G p) t = c * orbInt μ Φ u₀ G t :=
  integral_const_mul c _

private lemma orbInt_mono [IsProbabilityMeasure μ]
    (hΦ : Measurable fun q : ℝ × (Ω × K) => Φ q.1 q.2) (hG : BddMeas G) (hG' : BddMeas G')
    (h : ∀ p, G p ≤ G' p) (t : ℝ) : orbInt μ Φ u₀ G t ≤ orbInt μ Φ u₀ G' t :=
  integral_mono ((hG.comp (measurable_section hΦ t)).integrable μ)
    ((hG'.comp (measurable_section hΦ t)).integrable μ) fun _ => h _

omit [MeasurableSpace K] in
private lemma orbInt_fst {φ : ℝ → Ω → Ω} (hfst : ∀ t p, (Φ t p).1 = φ t p.1)
    (hφ : ∀ t, MeasurePreserving (φ t) μ μ) {h : Ω → ℝ} (hh : Measurable h) (t : ℝ) :
    orbInt μ Φ u₀ (fun p => h p.1) t = ∫ x, h x ∂μ := by
  have e := integral_map (μ := μ) (hφ t).measurable.aemeasurable (f := h)
    (hh.aestronglyMeasurable)
  rw [(hφ t).map_eq] at e
  rw [e]
  simp [orbInt, hfst]

omit [MeasurableSpace K] in
private lemma orbInt_comp (hadd : ∀ s t p, Φ (s + t) p = Φ s (Φ t p)) (s t : ℝ) :
    orbInt μ Φ u₀ (fun p => G (Φ s p)) t = orbInt μ Φ u₀ G (t + s) := by
  simp [orbInt, hadd, add_comm t s]

omit [MeasurableSpace K] in
private lemma abs_orbAvg_le [IsProbabilityMeasure μ] {C : ℝ} (hC : ∀ p, |G p| ≤ C) (n : ℕ) :
    |orbAvg μ Φ u₀ G n| ≤ C := by
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (abs_orbInt_le (μ := μ) (Φ := Φ) (u₀ := u₀) hC 0)
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := (n : ℝ))
    (f := orbInt μ Φ u₀ G) (C := C) fun t _ => by
      rw [Real.norm_eq_abs]; exact abs_orbInt_le hC t
  rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ n)] at h
  rw [orbAvg, abs_mul, abs_inv, abs_of_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simpa using hC0
  · have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
    calc (n : ℝ)⁻¹ * |∫ t in (0 : ℝ)..n, orbInt μ Φ u₀ G t| ≤ (n : ℝ)⁻¹ * (C * n) :=
          mul_le_mul_of_nonneg_left h (inv_nonneg.2 hn'.le)
      _ = C := by field_simp

private lemma orbAvg_add [IsProbabilityMeasure μ]
    (hΦ : Measurable fun q : ℝ × (Ω × K) => Φ q.1 q.2) (hG : BddMeas G) (hG' : BddMeas G')
    (n : ℕ) : orbAvg μ Φ u₀ (fun p => G p + G' p) n = orbAvg μ Φ u₀ G n + orbAvg μ Φ u₀ G' n := by
  simp only [orbAvg, orbInt_add hΦ hG hG']
  rw [intervalIntegral.integral_add (orbInt_intervalIntegrable hΦ hG _ _)
    (orbInt_intervalIntegrable hΦ hG' _ _), mul_add]

omit [MeasurableSpace K] in
private lemma orbAvg_const_mul (c : ℝ) (n : ℕ) :
    orbAvg μ Φ u₀ (fun p => c * G p) n = c * orbAvg μ Φ u₀ G n := by
  simp only [orbAvg, orbInt_const_mul, intervalIntegral.integral_const_mul]
  ring

private lemma orbAvg_mono [IsProbabilityMeasure μ]
    (hΦ : Measurable fun q : ℝ × (Ω × K) => Φ q.1 q.2) (hG : BddMeas G) (hG' : BddMeas G')
    (h : ∀ p, G p ≤ G' p) (n : ℕ) : orbAvg μ Φ u₀ G n ≤ orbAvg μ Φ u₀ G' n :=
  mul_le_mul_of_nonneg_left
    (intervalIntegral.integral_mono_on (Nat.cast_nonneg n) (orbInt_intervalIntegrable hΦ hG _ _)
      (orbInt_intervalIntegrable hΦ hG' _ _) fun t _ => orbInt_mono hΦ hG hG' h t)
    (inv_nonneg.2 (Nat.cast_nonneg n))

omit [MeasurableSpace K] in
private lemma orbAvg_fst {φ : ℝ → Ω → Ω} (hfst : ∀ t p, (Φ t p).1 = φ t p.1)
    (hφ : ∀ t, MeasurePreserving (φ t) μ μ) {h : Ω → ℝ} (hh : Measurable h) {n : ℕ}
    (hn : 0 < n) : orbAvg μ Φ u₀ (fun p => h p.1) n = ∫ x, h x ∂μ := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  simp only [orbAvg, orbInt_fst hfst hφ hh, intervalIntegral.integral_const, sub_zero,
    smul_eq_mul]
  field_simp

private lemma abs_orbAvg_comp_sub_le [IsProbabilityMeasure μ]
    (hΦ : Measurable fun q : ℝ × (Ω × K) => Φ q.1 q.2)
    (hadd : ∀ s t p, Φ (s + t) p = Φ s (Φ t p)) (hG : Measurable G) {C : ℝ}
    (hC : ∀ p, |G p| ≤ C) (s : ℝ) (n : ℕ) :
    |orbAvg μ Φ u₀ (fun p => G (Φ s p)) n - orbAvg μ Φ u₀ G n| ≤ (n : ℝ)⁻¹ * (2 * C * |s|) := by
  have hBM : BddMeas G := ⟨hG, C, hC⟩
  have hi := fun a b : ℝ => orbInt_intervalIntegrable (μ := μ) (u₀ := u₀) hΦ hBM a b
  have hb : ∀ a b : ℝ, |∫ t in a..b, orbInt μ Φ u₀ G t| ≤ C * |b - a| := fun a b => by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := b)
      (f := orbInt μ Φ u₀ G) (C := C) fun t _ => by
        rw [Real.norm_eq_abs]; exact abs_orbInt_le hC t
    rwa [Real.norm_eq_abs] at h
  have e : (∫ t in (0 : ℝ)..n, orbInt μ Φ u₀ (fun p => G (Φ s p)) t)
      - ∫ t in (0 : ℝ)..n, orbInt μ Φ u₀ G t
      = (∫ t in (0 + s)..0, orbInt μ Φ u₀ G t) - ∫ t in ((n : ℝ) + s)..n, orbInt μ Φ u₀ G t := by
    simp only [orbInt_comp hadd]
    rw [intervalIntegral.integral_comp_add_right (fun t => orbInt μ Φ u₀ G t) s]
    exact intervalIntegral.integral_interval_sub_interval_comm (hi _ _) (hi _ _) (hi _ _)
  rw [orbAvg, orbAvg, ← mul_sub, e, abs_mul, abs_inv,
    abs_of_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 (Nat.cast_nonneg n))
  have h1 := hb (0 + s) 0
  have h2 := hb ((n : ℝ) + s) n
  have e1 : |0 - (0 + s)| = |s| := by rw [zero_add, zero_sub, abs_neg]
  have e2 : |(n : ℝ) - ((n : ℝ) + s)| = |s| := by rw [sub_add_cancel_left, abs_neg]
  rw [e1] at h1
  rw [e2] at h2
  calc _ ≤ |∫ t in (0 + s)..0, orbInt μ Φ u₀ G t|
        + |∫ t in ((n : ℝ) + s)..n, orbInt μ Φ u₀ G t| := abs_sub _ _
    _ ≤ 2 * C * |s| := by linarith

/-- The limit of a real sequence along a fixed non-principal ultrafilter on `ℕ`. -/
private noncomputable def ulim (a : ℕ → ℝ) : ℝ := limUnder (hyperfilter ℕ : Filter ℕ) a

private lemma tendsto_ulim {a : ℕ → ℝ} {C : ℝ} (h : ∀ n, |a n| ≤ C) :
    Tendsto a (hyperfilter ℕ : Filter ℕ) (𝓝 (ulim a)) := by
  have : ∃ x, Tendsto a (hyperfilter ℕ : Filter ℕ) (𝓝 x) := by
    obtain ⟨x, -, hx⟩ := (isCompact_Icc (a := -C) (b := C)).ultrafilter_le_nhds
      ((hyperfilter ℕ).map a) (by
        simp only [Ultrafilter.coe_map, le_principal_iff, mem_map]
        exact Eventually.of_forall fun n => abs_le.1 (h n))
    exact ⟨x, hx⟩
  exact tendsto_nhds_limUnder this

private lemma ulim_eq {a : ℕ → ℝ} {l : ℝ} (h : Tendsto a (hyperfilter ℕ : Filter ℕ) (𝓝 l)) :
    ulim a = l := h.limUnder_eq

/-- **Krylov–Bogolyubov for means.** A jointly measurable semiflow `Φ` on `Ω × K` covering a
measure-preserving semiflow `φ` on `(Ω, μ)` has an invariant mean with marginal `μ`. -/
theorem exists_invariant_mean [IsProbabilityMeasure μ] {φ : ℝ → Ω → Ω}
    (hΦ : Measurable fun q : ℝ × (Ω × K) => Φ q.1 q.2)
    (hadd : ∀ s t p, Φ (s + t) p = Φ s (Φ t p)) (hfst : ∀ t p, (Φ t p).1 = φ t p.1)
    (hφ : ∀ t, MeasurePreserving (φ t) μ μ) (u₀ : K) :
    ∃ Λ : (Ω × K → ℝ) → ℝ, IsMeanOver μ Λ ∧
      ∀ (s : ℝ) {G : Ω × K → ℝ}, BddMeas G → Λ (fun p => G (Φ s p)) = Λ G := by
  have ht : ∀ {G : Ω × K → ℝ}, BddMeas G →
      Tendsto (orbAvg μ Φ u₀ G) (hyperfilter ℕ : Filter ℕ) (𝓝 (ulim (orbAvg μ Φ u₀ G))) :=
    fun hG => by
      obtain ⟨-, C, hC⟩ := hG
      exact tendsto_ulim (abs_orbAvg_le hC)
  refine ⟨fun G => ulim (orbAvg μ Φ u₀ G), ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · intro G G' hG hG'
    refine ulim_eq ?_
    have := (ht hG).add (ht hG')
    refine this.congr fun n => (orbAvg_add hΦ hG hG' n).symm
  · intro c G hG
    refine ulim_eq ?_
    exact ((ht hG).const_mul c).congr fun n => (orbAvg_const_mul c n).symm
  · intro G G' hG hG' h
    exact le_of_tendsto_of_tendsto' (ht hG) (ht hG') fun n => orbAvg_mono hΦ hG hG' h n
  · intro h hh
    refine ulim_eq ?_
    refine Tendsto.congr' ?_ tendsto_const_nhds
    have : ∀ᶠ n : ℕ in atTop, ∫ x, h x ∂μ = orbAvg μ Φ u₀ (fun p => h p.1) n :=
      (eventually_gt_atTop 0).mono fun n hn => (orbAvg_fst hfst hφ hh.1 hn).symm
    exact Nat.hyperfilter_le_atTop this
  · intro s G hG
    have hG' : BddMeas fun p => G (Φ s p) :=
      hG.comp (hΦ.comp (measurable_const.prodMk measurable_id))
    obtain ⟨hm, C, hC⟩ := hG
    have h0 : Tendsto (fun n : ℕ => orbAvg μ Φ u₀ (fun p => G (Φ s p)) n - orbAvg μ Φ u₀ G n)
        atTop (𝓝 0) := by
      refine squeeze_zero_norm (fun n => ?_)
        (a := fun n : ℕ => (n : ℝ)⁻¹ * (2 * C * |s|)) ?_
      · rw [Real.norm_eq_abs]
        exact abs_orbAvg_comp_sub_le hΦ hadd hm hC s n
      · simpa using (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).mul_const (2 * C * |s|)
    have h1 := (ht hG').sub (ht ⟨hm, C, hC⟩)
    have h2 := tendsto_nhds_unique h1 (h0.mono_left Nat.hyperfilter_le_atTop)
    exact sub_eq_zero.1 h2

end Mean

section Density

variable {Ω K : Type*} [MeasurableSpace Ω] [MeasurableSpace K] {μ : Measure Ω}
  {Λ : (Ω × K → ℝ) → ℝ} {G G' : Ω × K → ℝ}

namespace IsMeanOver

lemma sub (hΛ : IsMeanOver μ Λ) (hG : BddMeas G) (hG' : BddMeas G') :
    Λ (fun p => G p - G' p) = Λ G - Λ G' := by
  have h1 := hΛ.add hG (hG'.const_mul (-1))
  rw [hΛ.const_mul (-1) hG'] at h1
  simp only [neg_one_mul] at h1
  simpa [sub_eq_add_neg] using h1

lemma zero (hΛ : IsMeanOver μ Λ) : Λ (fun _ => 0) = 0 := by
  simpa using hΛ.const_mul 0 (BddMeas.const (α := Ω × K) 0)

lemma sum (hΛ : IsMeanOver μ Λ) {ι : Type*} (s : Finset ι) {F : ι → Ω × K → ℝ}
    (h : ∀ i ∈ s, BddMeas (F i)) : Λ (fun p => ∑ i ∈ s, F i p) = ∑ i ∈ s, Λ (F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hΛ.zero
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    rw [hΛ.add (h a (Finset.mem_insert_self a s))
      (BddMeas.sum s fun i hi => h i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => h i (Finset.mem_insert_of_mem hi)]

lemma abs_le (hΛ : IsMeanOver μ Λ) (hG : BddMeas G) {h : Ω → ℝ} (hh : BddMeas h)
    (hGh : ∀ p, |G p| ≤ h p.1) : |Λ G| ≤ ∫ x, h x ∂μ := by
  have hh' : BddMeas fun p : Ω × K => h p.1 := hh.comp measurable_fst
  rw [_root_.abs_le]
  constructor
  · have := hΛ.mono (hh'.const_mul (-1)) hG fun p => by
      have := (_root_.abs_le.1 (hGh p)).1
      simpa using this
    rw [hΛ.const_mul (-1) hh', hΛ.fst hh] at this
    linarith
  · have := hΛ.mono hG hh' fun p => (_root_.abs_le.1 (hGh p)).2
    rwa [hΛ.fst hh] at this

end IsMeanOver

/-- A finitely additive nonnegative set function dominated by a multiple of a finite measure
has a density with respect to it. -/
private lemma exists_density_of_additive [IsFiniteMeasure μ] (lam : Set Ω → ℝ) {c : ℝ}
    (hc : 0 ≤ c) (h0 : ∀ A, MeasurableSet A → 0 ≤ lam A)
    (hle : ∀ A, MeasurableSet A → lam A ≤ c * μ.real A)
    (hadd : ∀ A B, MeasurableSet A → MeasurableSet B → Disjoint A B →
      lam (A ∪ B) = lam A + lam B) :
    ∃ g : Ω → ℝ, Measurable g ∧ Integrable g μ ∧
      ∀ A, MeasurableSet A → ∫ x in A, g x ∂μ = lam A := by
  have hempty : lam ∅ = 0 := le_antisymm (by simpa using hle ∅ .empty) (h0 ∅ .empty)
  -- countable additivity
  have hsum : ∀ A : ℕ → Set Ω, (∀ i, MeasurableSet (A i)) → Pairwise (Function.onFun Disjoint A) →
      HasSum (fun i => lam (A i)) (lam (⋃ i, A i)) := by
    intro A hA hdisj
    rw [hasSum_iff_tendsto_nat_of_nonneg (fun i => h0 _ (hA i))]
    set B : ℕ → Set Ω := fun n => ⋃ i ∈ Finset.range n, A i with hB
    have hBm : ∀ n, MeasurableSet (B n) := fun n =>
      Finset.measurableSet_biUnion _ fun i _ => hA i
    have hBsucc : ∀ n, B (n + 1) = B n ∪ A n := fun n => by
      simp only [hB, Finset.range_add_one, Finset.set_biUnion_insert]
      exact union_comm _ _
    have hBdisj : ∀ n, Disjoint (B n) (A n) := fun n => by
      simp only [hB, disjoint_iUnion_left]
      intro i hi
      exact hdisj (Finset.mem_range.1 hi).ne
    have hBsum : ∀ n, ∑ i ∈ Finset.range n, lam (A i) = lam (B n) := by
      intro n
      induction n with
      | zero => simp [hB, hempty]
      | succ n ih =>
        rw [Finset.sum_range_succ, ih, hBsucc, hadd _ _ (hBm n) (hA n) (hBdisj n)]
    have hBU : ∀ n, B n ⊆ ⋃ i, A i := fun n =>
      iUnion₂_subset fun i _ => subset_iUnion A i
    have hU : MeasurableSet (⋃ i, A i) := .iUnion hA
    have hdiff : ∀ n, lam (⋃ i, A i) = lam (B n) + lam ((⋃ i, A i) \ B n) := fun n => by
      rw [← hadd _ _ (hBm n) (hU.diff (hBm n)) disjoint_sdiff_right,
        union_sdiff_cancel (hBU n)]
    have hanti : Antitone fun n => (⋃ i, A i) \ B n := fun m n hmn =>
      sdiff_subset_sdiff_right (biUnion_subset_biUnion_left fun i hi =>
        Finset.mem_range.2 ((Finset.mem_range.1 hi).trans_le hmn))
    have hinter : ⋂ n, (⋃ i, A i) \ B n = ∅ := by
      refine eq_empty_of_forall_notMem fun x hx => ?_
      rw [mem_iInter] at hx
      obtain ⟨i, hi⟩ := mem_iUnion.1 (hx 0).1
      exact (hx (i + 1)).2 (mem_biUnion (Finset.mem_range.2 i.lt_succ_self) hi)
    have hμ0 : Tendsto (fun n => μ.real ((⋃ i, A i) \ B n)) atTop (𝓝 0) := by
      have h := tendsto_measure_iInter_atTop (μ := μ)
        (fun n => (hU.diff (hBm n)).nullMeasurableSet) hanti ⟨0, measure_ne_top _ _⟩
      rw [hinter, measure_empty] at h
      exact (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h
    have h1 : Tendsto (fun n => lam ((⋃ i, A i) \ B n)) atTop (𝓝 0) :=
      squeeze_zero (fun n => h0 _ (hU.diff (hBm n))) (fun n => hle _ (hU.diff (hBm n)))
        (by simpa using hμ0.const_mul c)
    have h2 : Tendsto (fun n => lam (⋃ i, A i) - lam ((⋃ i, A i) \ B n)) atTop
        (𝓝 (lam (⋃ i, A i))) := by simpa using tendsto_const_nhds.sub h1
    refine h2.congr fun n => ?_
    rw [hBsum, hdiff n]
    ring
  let ν : Measure Ω := Measure.ofMeasurable (fun A _ => ENNReal.ofReal (lam A))
    (by simp [hempty]) (fun A hA hdisj => by
      have h := hsum A hA hdisj
      rw [← h.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun i => h0 _ (hA i)) h.summable])
  have hν : ∀ A, MeasurableSet A → ν A = ENNReal.ofReal (lam A) := fun A hA =>
    Measure.ofMeasurable_apply A hA
  have hνle : ν ≤ ENNReal.ofReal c • μ := by
    refine Measure.le_iff.2 fun A hA => ?_
    rw [hν A hA, smul_apply, smul_eq_mul]
    calc ENNReal.ofReal (lam A) ≤ ENNReal.ofReal (c * μ.real A) :=
          ENNReal.ofReal_le_ofReal (hle A hA)
      _ = ENNReal.ofReal c * μ A := by
          rw [ENNReal.ofReal_mul hc, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  have hνfin : IsFiniteMeasure ν := ⟨by rw [hν _ .univ]; exact ENNReal.ofReal_lt_top⟩
  have hac : ν ≪ μ := Measure.absolutelyContinuous_of_le_smul hνle
  refine ⟨fun x => (ν.rnDeriv μ x).toReal, (Measure.measurable_rnDeriv ν μ).ennreal_toReal,
    Measure.integrable_toReal_rnDeriv, fun A hA => ?_⟩
  rw [Measure.setIntegral_toReal_rnDeriv hac, measureReal_def, hν A hA,
    ENNReal.toReal_ofReal (h0 A hA)]

end Density

section Rect

variable {Ω K : Type*} [MeasurableSpace Ω] [TopologicalSpace K] [CompactSpace K]
  [MeasurableSpace K] [BorelSpace K] {μ : Measure Ω} {Λ : (Ω × K → ℝ) → ℝ}

/-- The function `(x, u) ↦ 1_A(x) f(u)` on `Ω × K`. -/
noncomputable def indMul (A : Set Ω) (f : K → ℝ) (p : Ω × K) : ℝ :=
  A.indicator (fun _ => (1 : ℝ)) p.1 * f p.2

omit [MeasurableSpace Ω] [MeasurableSpace K] [BorelSpace K] in
private lemma abs_indMul_le (A : Set Ω) (f : C(K, ℝ)) (p : Ω × K) :
    |indMul A f p| ≤ A.indicator (fun _ => ‖f‖) p.1 := by
  by_cases h : p.1 ∈ A
  · simpa [indMul, h] using f.norm_coe_le_norm p.2
  · simp [indMul, h]

private lemma bddMeas_indicator_const {A : Set Ω} (hA : MeasurableSet A) (c : ℝ) :
    BddMeas (A.indicator fun _ : Ω => c) :=
  ⟨measurable_const.indicator hA, |c|, fun x => by by_cases h : x ∈ A <;> simp [h]⟩

omit [MeasurableSpace Ω] [MeasurableSpace K] [BorelSpace K] in
private lemma abs_indMul_le_norm (A : Set Ω) (f : C(K, ℝ)) (p : Ω × K) : |indMul A f p| ≤ ‖f‖ :=
  (abs_indMul_le A f p).trans (by by_cases h : p.1 ∈ A <;> simp [h])

/-- `1_A ⊗ f` is bounded and measurable for measurable `A` and continuous `f`. -/
lemma bddMeas_indMul {A : Set Ω} (hA : MeasurableSet A) (f : C(K, ℝ)) : BddMeas (indMul A f) :=
  ⟨((measurable_const.indicator hA).comp measurable_fst).mul
    (f.continuous.measurable.comp measurable_snd), ‖f‖, abs_indMul_le_norm A f⟩

private lemma abs_mean_indMul_le (hΛ : IsMeanOver μ Λ) {A : Set Ω} (hA : MeasurableSet A)
    (f : C(K, ℝ)) : |Λ (indMul A f)| ≤ ‖f‖ * μ.real A := by
  have := hΛ.abs_le (bddMeas_indMul hA f) (bddMeas_indicator_const hA ‖f‖) (abs_indMul_le A f)
  rwa [integral_indicator_const _ hA, smul_eq_mul, mul_comm] at this

omit [CompactSpace K] [BorelSpace K] in
private lemma mean_indMul_one (hΛ : IsMeanOver μ Λ) {A : Set Ω} (hA : MeasurableSet A) :
    Λ (indMul A (1 : C(K, ℝ))) = μ.real A := by
  have := hΛ.fst (bddMeas_indicator_const hA 1)
  rw [integral_indicator_const _ hA, smul_eq_mul, mul_one] at this
  rw [← this]
  congr 1
  funext p
  simp [indMul]

private lemma mean_indMul_union (hΛ : IsMeanOver μ Λ) {A B : Set Ω} (hA : MeasurableSet A)
    (hB : MeasurableSet B) (hAB : Disjoint A B) (f : C(K, ℝ)) :
    Λ (indMul (A ∪ B) f) = Λ (indMul A f) + Λ (indMul B f) := by
  rw [← hΛ.add (bddMeas_indMul hA f) (bddMeas_indMul hB f)]
  congr 1
  funext p
  simp only [indMul, indicator_union_of_disjoint hAB]
  ring

private lemma mean_indMul_add (hΛ : IsMeanOver μ Λ) {A : Set Ω} (hA : MeasurableSet A)
    (f f' : C(K, ℝ)) : Λ (indMul A (f + f' : C(K, ℝ))) = Λ (indMul A f) + Λ (indMul A f') := by
  rw [← hΛ.add (bddMeas_indMul hA f) (bddMeas_indMul hA f')]
  congr 1
  funext p
  simp only [indMul, add_apply]
  ring

private lemma mean_indMul_sub (hΛ : IsMeanOver μ Λ) {A : Set Ω} (hA : MeasurableSet A)
    (f f' : C(K, ℝ)) : Λ (indMul A (f - f' : C(K, ℝ))) = Λ (indMul A f) - Λ (indMul A f') := by
  rw [← hΛ.sub (bddMeas_indMul hA f) (bddMeas_indMul hA f')]
  congr 1
  funext p
  simp only [indMul, sub_apply]
  ring

/-- The mean of `1_A ⊗ f` has a density in `A`. -/
private lemma exists_density [IsProbabilityMeasure μ] (hΛ : IsMeanOver μ Λ) (f : C(K, ℝ)) :
    ∃ g : Ω → ℝ, Measurable g ∧ Integrable g μ ∧
      ∀ A, MeasurableSet A → ∫ x in A, g x ∂μ = Λ (indMul A f) := by
  obtain ⟨g', hm, hi, hg'⟩ := exists_density_of_additive (μ := μ)
    (fun A => Λ (indMul A f) + ‖f‖ * μ.real A) (c := 2 * ‖f‖) (by positivity)
    (fun A hA => by have := abs_le.1 (abs_mean_indMul_le hΛ hA f); linarith)
    (fun A hA => by have := abs_le.1 (abs_mean_indMul_le hΛ hA f); linarith)
    (fun A B hA hB hAB => by
      rw [mean_indMul_union hΛ hA hB hAB, measureReal_union hAB hB]; ring)
  refine ⟨fun x => g' x - ‖f‖, hm.sub_const _, hi.sub (integrable_const _), fun A hA => ?_⟩
  rw [integral_sub hi.integrableOn (integrable_const _), hg' A hA, setIntegral_const,
    smul_eq_mul]
  ring

/-- A function whose set integrals are the means of `1_A ⊗ h` is a.e. bounded by `‖h‖`. -/
private lemma ae_abs_le_of_setIntegral_eq [IsProbabilityMeasure μ] (hΛ : IsMeanOver μ Λ)
    {w : Ω → ℝ} (hw : Integrable w μ) (h : C(K, ℝ))
    (H : ∀ A, MeasurableSet A → ∫ x in A, w x ∂μ = Λ (indMul A h)) :
    ∀ᵐ x ∂μ, |w x| ≤ ‖h‖ := by
  have h1 : 0 ≤ᵐ[μ] fun x => ‖h‖ - w x :=
    ae_nonneg_of_forall_setIntegral_nonneg ((integrable_const _).sub hw) fun A hA _ => by
      rw [integral_sub (integrable_const _) hw.integrableOn, setIntegral_const, H A hA,
        smul_eq_mul]
      have := abs_le.1 (abs_mean_indMul_le hΛ hA h)
      linarith
  have h2 : 0 ≤ᵐ[μ] fun x => ‖h‖ + w x :=
    ae_nonneg_of_forall_setIntegral_nonneg ((integrable_const _).add hw) fun A hA _ => by
      rw [integral_add (integrable_const _) hw.integrableOn, setIntegral_const, H A hA,
        smul_eq_mul]
      have := abs_le.1 (abs_mean_indMul_le hΛ hA h)
      linarith
  filter_upwards [h1, h2] with x hx1 hx2
  simp only [Pi.zero_apply] at hx1 hx2
  rw [abs_le]
  constructor <;> linarith

private lemma integrable_continuousMap (f : C(K, ℝ)) (ν : Measure K) [IsFiniteMeasure ν] :
    Integrable (fun u => f u) ν :=
  Integrable.of_bound f.continuous.aestronglyMeasurable ‖f‖
    (Eventually.of_forall f.norm_coe_le_norm)

/-- A functional on `C(K, ℝ)` satisfying the inequalities characterising states (positive
normalised linear functionals). -/
private structure IsState (L : C(K, ℝ) → ℝ) : Prop where
  add_le : ∀ f₁ f₂ f₃ : C(K, ℝ), |L f₁ + L f₂ - L f₃| ≤ ‖f₁ + f₂ - f₃‖
  one_le : ∀ f : C(K, ℝ), |L f - 1| ≤ ‖f - 1‖

/-- Riesz–Markov–Kakutani for states on a compact space. -/
private lemma IsState.exists_measure [T2Space K] {L : C(K, ℝ) → ℝ} (hL : IsState L) :
    ∃ ν : Measure K, IsProbabilityMeasure ν ∧ ∀ f : C(K, ℝ), ∫ u, f u ∂ν = L f := by
  have h0 : L 0 = 0 := by simpa using hL.add_le 0 0 0
  have hadd : ∀ f g, L (f + g) = L f + L g := fun f g => by
    have := hL.add_le f g (f + g)
    rw [sub_self, norm_zero] at this
    linarith [abs_nonpos_iff.1 this]
  have hlip : ∀ f g, |L f - L g| ≤ ‖f - g‖ := fun f g => by
    simpa [h0] using hL.add_le f 0 g
  have h1 : L 1 = 1 := by
    have := hL.one_le 1
    rw [sub_self, norm_zero] at this
    linarith [abs_nonpos_iff.1 this]
  let A : C(K, ℝ) →+ ℝ := ⟨⟨L, h0⟩, hadd⟩
  have hcont : Continuous A := by
    refine (LipschitzWith.of_dist_le_mul (K := 1) fun f g => ?_).continuous
    rw [NNReal.coe_one, one_mul, Real.dist_eq, dist_eq_norm]
    exact hlip f g
  have hsmul : ∀ (c : ℝ) (f : C(K, ℝ)), L (c • f) = c * L f := fun c f =>
    (A.toRealLinearMap hcont).map_smul c f
  have hpos : ∀ f : C(K, ℝ), 0 ≤ f → 0 ≤ L f := fun f hf => by
    have e : L (‖f‖ • (1 : C(K, ℝ)) - f) = ‖f‖ - L f := by
      have := hadd (‖f‖ • (1 : C(K, ℝ)) - f) f
      rw [sub_add_cancel, hsmul, h1, mul_one] at this
      linarith
    have hb := hlip (‖f‖ • (1 : C(K, ℝ)) - f) 0
    rw [h0, sub_zero, sub_zero, e] at hb
    have hn : ‖‖f‖ • (1 : C(K, ℝ)) - f‖ ≤ ‖f‖ := by
      rw [ContinuousMap.norm_le _ (norm_nonneg f)]
      intro u
      have h1 : 0 ≤ f u := hf u
      have h2 : f u ≤ ‖f‖ := (le_abs_self _).trans (f.norm_coe_le_norm u)
      simp only [sub_apply, smul_apply, one_apply,
        smul_eq_mul, mul_one, Real.norm_eq_abs]
      rw [abs_le]
      constructor <;> linarith
    linarith [(abs_le.1 (hb.trans hn)).2]
  let Λc : CompactlySupportedContinuousMap K ℝ →ₚ[ℝ] ℝ :=
    { toFun := fun g => L g.toContinuousMap
      map_add' := fun g g' => hadd _ _
      map_smul' := fun c g => hsmul c _
      monotone' := fun g g' hgg' => by
        have := hpos (g'.toContinuousMap - g.toContinuousMap) (fun u => sub_nonneg.2 (hgg' u))
        have e := hadd (g'.toContinuousMap - g.toContinuousMap) g.toContinuousMap
        rw [sub_add_cancel] at e
        change L g.toContinuousMap ≤ L g'.toContinuousMap
        linarith }
  have hint : ∀ f : C(K, ℝ), ∫ u, f u ∂(RealRMK.rieszMeasure Λc) = L f := fun f => by
    let g' : CompactlySupportedContinuousMap K ℝ :=
      { toFun := f
        hasCompactSupport' := HasCompactSupport.of_compactSpace _ }
    exact RealRMK.integral_rieszMeasure Λc g'
  refine ⟨RealRMK.rieszMeasure Λc, ⟨?_⟩, hint⟩
  have := hint 1
  simp only [one_apply, integral_const, smul_eq_mul, mul_one, h1] at this
  rw [measureReal_def] at this
  have hfin : RealRMK.rieszMeasure Λc univ ≠ ⊤ := measure_ne_top _ _
  rw [← ENNReal.ofReal_toReal hfin, this, ENNReal.ofReal_one]

omit [MeasurableSpace K] [BorelSpace K] in
/-- Extension of a compatible family of values on a dense sequence to a state. -/
private lemma isState_limUnder {d : ℕ → C(K, ℝ)} {σ : C(K, ℝ) → ℕ → ℕ}
    (hσ : ∀ f, Tendsto (fun n => d (σ f n)) atTop (𝓝 f)) {ψ : ℕ → ℝ}
    (ha : ∀ i j l, |ψ i + ψ j - ψ l| ≤ ‖d i + d j - d l‖)
    (hb : ∀ i l, |ψ i - ψ l| ≤ ‖d i - d l‖) (hc : ∀ i, |ψ i - 1| ≤ ‖d i - 1‖) :
    (∀ f, Tendsto (fun n => ψ (σ f n)) atTop (𝓝 (limUnder atTop fun n => ψ (σ f n)))) ∧
      IsState (fun f => limUnder atTop fun n => ψ (σ f n)) := by
  have ht : ∀ f, Tendsto (fun n => ψ (σ f n)) atTop (𝓝 (limUnder atTop fun n => ψ (σ f n))) := by
    intro f
    have hcau : CauchySeq fun n => ψ (σ f n) := by
      rw [Metric.cauchySeq_iff]
      intro ε hε
      obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 (hσ f).cauchySeq ε hε
      refine ⟨N, fun m hm n hn => lt_of_le_of_lt ?_ (hN m hm n hn)⟩
      rw [Real.dist_eq, dist_eq_norm]
      exact hb _ _
    exact tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete hcau)
  refine ⟨ht, ⟨fun f₁ f₂ f₃ => ?_, fun f => ?_⟩⟩
  · exact le_of_tendsto_of_tendsto' (((ht f₁).add (ht f₂)).sub (ht f₃)).abs
      (((hσ f₁).add (hσ f₂)).sub (hσ f₃)).norm fun n => ha _ _ _
  · exact le_of_tendsto_of_tendsto' ((ht f).sub_const 1).abs
      ((hσ f).sub_const 1).norm fun n => hc _

/-- A family of probability measures on a compact metric space is measurable as soon as the
integrals of continuous functions are. -/
private lemma measurable_of_measurable_integral [HasOuterApproxClosed K] {κ : Ω → Measure K}
    [∀ x, IsProbabilityMeasure (κ x)]
    (h : ∀ f : C(K, ℝ), Measurable fun x => ∫ u, f u ∂κ x) : Measurable κ := by
  refine Measurable.measure_of_isPiSystem_of_isProbabilityMeasure (S := {s | IsClosed s}) ?_
    isPiSystem_isClosed fun F (hF : IsClosed F) => ?_
  · rw [← borel_eq_generateFrom_isClosed]
    exact BorelSpace.measurable_eq
  · refine measurable_of_tendsto_metrizable
      (f := fun n x => ∫⁻ u, (hF.apprSeq n u : ℝ≥0∞) ∂κ x) (fun n => ?_) ?_
    · let fn : C(K, ℝ) := ⟨fun u => (hF.apprSeq n u : ℝ),
        NNReal.continuous_coe.comp (hF.apprSeq n).continuous⟩
      have e : ∀ x, ∫⁻ u, (hF.apprSeq n u : ℝ≥0∞) ∂κ x = ENNReal.ofReal (∫ u, fn u ∂κ x) := by
        intro x
        rw [ofReal_integral_eq_lintegral_ofReal (integrable_continuousMap fn (κ x))
          (Eventually.of_forall fun u => NNReal.coe_nonneg _)]
        refine lintegral_congr fun u => ?_
        exact (ENNReal.ofReal_coe_nnreal).symm
      simp only [e]
      exact ENNReal.measurable_ofReal.comp (h fn)
    · rw [tendsto_pi_nhds]
      exact fun x => HasOuterApproxClosed.tendsto_lintegral_apprSeq hF (κ x)

end Rect

section Kernel

open ProbabilityTheory

variable {Ω K : Type*} [MeasurableSpace Ω] [MetricSpace K] [CompactSpace K]
  [MeasurableSpace K] [BorelSpace K] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {Λ Λ' : (Ω × K → ℝ) → ℝ}

/-- **Disintegration of a mean.** A mean on `Ω × K` with marginal `μ` (`K` compact metric with
separable `C(K, ℝ)`) is represented on the functions `1_A ⊗ f`, `f` continuous, by a Markov
kernel. -/
theorem exists_kernel_of_mean (hΛ : IsMeanOver μ Λ) {d : ℕ → C(K, ℝ)} (hd : DenseRange d)
    (u₀ : K) :
    ∃ κ : Kernel Ω K, IsMarkovKernel κ ∧ ∀ (f : C(K, ℝ)) (A : Set Ω), MeasurableSet A →
      ∫ x in A, ∫ u, f u ∂(κ x) ∂μ = Λ (indMul A f) := by
  choose g hgm hgi hg using fun f : C(K, ℝ) => exists_density hΛ f
  have hA1 : ∀ f₁ f₂ f₃ : C(K, ℝ), ∀ᵐ x ∂μ,
      |g f₁ x + g f₂ x - g f₃ x| ≤ ‖f₁ + f₂ - f₃‖ := fun f₁ f₂ f₃ =>
    ae_abs_le_of_setIntegral_eq hΛ (w := fun x => g f₁ x + g f₂ x - g f₃ x)
      (((hgi f₁).add (hgi f₂)).sub (hgi f₃)) _ fun A hA => by
      rw [integral_sub (f := fun x => g f₁ x + g f₂ x) ((hgi f₁).add (hgi f₂)).integrableOn
        (hgi f₃).integrableOn,
        integral_add (hgi f₁).integrableOn (hgi f₂).integrableOn, hg _ A hA, hg _ A hA,
        hg _ A hA, mean_indMul_sub hΛ hA, mean_indMul_add hΛ hA]
  have hA2 : ∀ f₁ f₃ : C(K, ℝ), ∀ᵐ x ∂μ, |g f₁ x - g f₃ x| ≤ ‖f₁ - f₃‖ := fun f₁ f₃ =>
    ae_abs_le_of_setIntegral_eq hΛ (w := fun x => g f₁ x - g f₃ x)
      ((hgi f₁).sub (hgi f₃)) _ fun A hA => by
      rw [integral_sub (hgi f₁).integrableOn (hgi f₃).integrableOn, hg _ A hA, hg _ A hA,
        mean_indMul_sub hΛ hA]
  have hA3 : ∀ f : C(K, ℝ), ∀ᵐ x ∂μ, |g f x - 1| ≤ ‖f - 1‖ := fun f =>
    ae_abs_le_of_setIntegral_eq hΛ (w := fun x => g f x - 1)
      ((hgi f).sub (integrable_const 1)) _ fun A hA => by
      rw [integral_sub (hgi f).integrableOn (integrable_const 1), hg _ A hA,
        mean_indMul_sub hΛ hA, mean_indMul_one hΛ hA, setIntegral_const, smul_eq_mul, mul_one]
  -- the conull set on which the values on the dense sequence are compatible
  obtain ⟨Ω₀, hΩ₀m, hΩ₀ae, hΩ₀⟩ : ∃ Ω₀ : Set Ω, MeasurableSet Ω₀ ∧ (∀ᵐ x ∂μ, x ∈ Ω₀) ∧
      ∀ x ∈ Ω₀, (∀ i j l, |g (d i) x + g (d j) x - g (d l) x| ≤ ‖d i + d j - d l‖) ∧
        (∀ i l, |g (d i) x - g (d l) x| ≤ ‖d i - d l‖) ∧ ∀ i, |g (d i) x - 1| ≤ ‖d i - 1‖ := by
    refine ⟨(⋂ i, ⋂ j, ⋂ l, {x | |g (d i) x + g (d j) x - g (d l) x| ≤ ‖d i + d j - d l‖}) ∩
      ((⋂ i, ⋂ l, {x | |g (d i) x - g (d l) x| ≤ ‖d i - d l‖}) ∩
        ⋂ i, {x | |g (d i) x - 1| ≤ ‖d i - 1‖}), ?_, ?_, ?_⟩
    · refine MeasurableSet.inter ?_ (MeasurableSet.inter ?_ ?_)
      · exact .iInter fun i => .iInter fun j => .iInter fun l => measurableSet_le
          (continuous_abs.measurable.comp (((hgm _).add (hgm _)).sub (hgm _))) measurable_const
      · exact .iInter fun i => .iInter fun l => measurableSet_le
          (continuous_abs.measurable.comp ((hgm _).sub (hgm _))) measurable_const
      · exact .iInter fun i => measurableSet_le
          (continuous_abs.measurable.comp ((hgm _).sub measurable_const)) measurable_const
    · have h1 : ∀ᵐ x ∂μ, ∀ i j l, |g (d i) x + g (d j) x - g (d l) x| ≤ ‖d i + d j - d l‖ :=
        ae_all_iff.2 fun i => ae_all_iff.2 fun j => ae_all_iff.2 fun l => hA1 _ _ _
      have h2 : ∀ᵐ x ∂μ, ∀ i l, |g (d i) x - g (d l) x| ≤ ‖d i - d l‖ :=
        ae_all_iff.2 fun i => ae_all_iff.2 fun l => hA2 _ _
      have h3 : ∀ᵐ x ∂μ, ∀ i, |g (d i) x - 1| ≤ ‖d i - 1‖ := ae_all_iff.2 fun i => hA3 _
      filter_upwards [h1, h2, h3] with x hx1 hx2 hx3
      simp only [mem_inter_iff, mem_iInter]
      exact ⟨hx1, hx2, hx3⟩
    · intro x hx
      simp only [mem_inter_iff, mem_iInter] at hx
      exact hx
  -- everywhere-defined compatible values
  obtain ⟨ψ, hψm, hψ₀, hψa, hψb, hψc⟩ : ∃ ψ : ℕ → Ω → ℝ, (∀ i, Measurable (ψ i)) ∧
      (∀ i, ∀ x ∈ Ω₀, ψ i x = g (d i) x) ∧
      (∀ x i j l, |ψ i x + ψ j x - ψ l x| ≤ ‖d i + d j - d l‖) ∧
      (∀ x i l, |ψ i x - ψ l x| ≤ ‖d i - d l‖) ∧ (∀ x i, |ψ i x - 1| ≤ ‖d i - 1‖) := by
    classical
    refine ⟨fun i x => if x ∈ Ω₀ then g (d i) x else d i u₀,
      fun i => Measurable.ite hΩ₀m (hgm _) measurable_const, fun i x hx => by simp [hx],
      fun x i j l => ?_, fun x i l => ?_, fun x i => ?_⟩
    · by_cases hx : x ∈ Ω₀
      · simpa [hx] using (hΩ₀ x hx).1 i j l
      · simpa [hx] using (d i + d j - d l).norm_coe_le_norm u₀
    · by_cases hx : x ∈ Ω₀
      · simpa [hx] using (hΩ₀ x hx).2.1 i l
      · simpa [hx] using (d i - d l).norm_coe_le_norm u₀
    · by_cases hx : x ∈ Ω₀
      · simpa [hx] using (hΩ₀ x hx).2.2 i
      · simpa [hx] using (d i - 1).norm_coe_le_norm u₀
  -- approximating indices
  choose σ hσ using fun (f : C(K, ℝ)) (n : ℕ) =>
    hd.exists_dist_lt f (show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity)
  have hσt : ∀ f, Tendsto (fun n => d (σ f n)) atTop (𝓝 f) := fun f => by
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero (fun n => dist_nonneg) (fun n => ?_)
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    rw [dist_comm]
    exact (hσ f n).le
  have hS := fun x => isState_limUnder hσt (ψ := fun i => ψ i x) (hψa x) (hψb x) (hψc x)
  choose κ₀ hκp hκi using fun x => (hS x).2.exists_measure
  have hmeas : Measurable κ₀ := measurable_of_measurable_integral fun f => by
    simp only [hκi]
    exact measurable_of_tendsto_metrizable (fun n => hψm (σ f n))
      (tendsto_pi_nhds.2 fun x => (hS x).1 f)
  refine ⟨⟨κ₀, hmeas⟩, ⟨fun x => hκp x⟩, fun f A hA => ?_⟩
  rw [← hg f A hA]
  have hf : ∀ᵐ x ∂μ, ∀ i, |g (d i) x - g f x| ≤ ‖d i - f‖ := ae_all_iff.2 fun i => hA2 _ _
  refine integral_congr_ae (ae_restrict_of_ae ?_)
  filter_upwards [hΩ₀ae, hf] with x hx hxf
  change ∫ u, f u ∂κ₀ x = g f x
  rw [hκi]
  refine tendsto_nhds_unique ((hS x).1 f) ?_
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero (fun n => dist_nonneg) (fun n => ?_)
    (tendsto_iff_dist_tendsto_zero.1 (hσt f))
  rw [hψ₀ _ x hx, Real.dist_eq, dist_eq_norm]
  exact hxf _

omit [MetricSpace K] [CompactSpace K] [BorelSpace K] in
/-- Fibrewise integration of a bounded measurable function against a Markov kernel. -/
private lemma bddMeas_integral_kernel (κ : Kernel Ω K) [IsMarkovKernel κ] {G : Ω × K → ℝ}
    (hG : BddMeas G) : BddMeas fun x => ∫ u, G (x, u) ∂κ x := by
  obtain ⟨hm, C, hC⟩ := hG
  refine ⟨(MeasureTheory.StronglyMeasurable.integral_kernel_prod_right' (κ := κ)
    hm.stronglyMeasurable).measurable, C, fun x => ?_⟩
  have := norm_integral_le_of_norm_le_const (μ := κ x) (f := fun u => G (x, u)) (C := C)
    (Eventually.of_forall fun u => hC _)
  simpa using this

omit [MetricSpace K] [CompactSpace K] [BorelSpace K] in
/-- Integration against `μ ⊗ κ` is a mean with marginal `μ`. -/
lemma isMeanOver_kernel (κ : Kernel Ω K) [IsMarkovKernel κ] :
    IsMeanOver μ fun G : Ω × K → ℝ => ∫ x, ∫ u, G (x, u) ∂κ x ∂μ := by
  have hsec : ∀ {G : Ω × K → ℝ}, BddMeas G → ∀ x, Integrable (fun u => G (x, u)) (κ x) :=
    fun hG x => (hG.comp measurable_prodMk_left).integrable (κ x)
  refine ⟨fun {G G'} hG hG' => ?_, fun c {G} hG => ?_, fun {G G'} hG hG' h => ?_,
    fun {h} hh => ?_⟩
  · simp only [fun x => integral_add (hsec hG x) (hsec hG' x)]
    exact integral_add ((bddMeas_integral_kernel κ hG).integrable μ)
      ((bddMeas_integral_kernel κ hG').integrable μ)
  · simp only [integral_const_mul]
  · exact integral_mono ((bddMeas_integral_kernel κ hG).integrable μ)
      ((bddMeas_integral_kernel κ hG').integrable μ) fun x =>
        integral_mono (hsec hG x) (hsec hG' x) fun u => h _
  · simp

omit [CompactSpace K] [BorelSpace K] [IsProbabilityMeasure μ] in
/-- The integral of `1_A ⊗ f` against `μ ⊗ κ`. -/
lemma integral_kernel_indMul (κ : Kernel Ω K) [IsMarkovKernel κ] {A : Set Ω}
    (hA : MeasurableSet A) (f : C(K, ℝ)) :
    ∫ x, ∫ u, indMul A f (x, u) ∂κ x ∂μ = ∫ x in A, ∫ u, f u ∂κ x ∂μ := by
  rw [← integral_indicator hA]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  by_cases hx : x ∈ A <;> simp [indMul, hx]

/-- Two means with the same marginal which agree on the functions `1_A ⊗ f` (`f` continuous)
agree on all bounded Carathéodory functions. -/
theorem IsMeanOver.eq_of_indMul [Nonempty K] (hΛ : IsMeanOver μ Λ) (hΛ' : IsMeanOver μ Λ')
    {d : ℕ → C(K, ℝ)} (hd : DenseRange d)
    (h : ∀ (f : C(K, ℝ)) (A : Set Ω), MeasurableSet A → Λ (indMul A f) = Λ' (indMul A f))
    {G : Ω × K → ℝ} (hG : Measurable G) {C : ℝ} (hC : ∀ p, |G p| ≤ C)
    (hcont : ∀ x, Continuous fun u => G (x, u)) : Λ G = Λ' G := by
  have hGB : BddMeas G := ⟨hG, C, hC⟩
  have : Nonempty Ω := nonempty_of_isProbabilityMeasure μ
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC (Classical.arbitrary Ω, Classical.arbitrary K))
  -- the sections of `G` as continuous maps
  let Gc : Ω → C(K, ℝ) := fun x => ⟨fun u => G (x, u), hcont x⟩
  have hGc : ∀ x (f : C(K, ℝ)) u, (Gc x - f) u = G (x, u) - f u := fun x f u => rfl
  have hBm : ∀ (f : C(K, ℝ)) (r : ℝ), 0 ≤ r → MeasurableSet {x | ‖Gc x - f‖ ≤ r} := by
    intro f r hr
    have e : {x | ‖Gc x - f‖ ≤ r} =
        ⋂ j : ℕ, {x | |G (x, denseSeq K j) - f (denseSeq K j)| ≤ r} := by
      ext x
      simp only [mem_ofPred_eq, mem_iInter]
      rw [ContinuousMap.norm_le _ hr]
      constructor
      · intro hx j
        simpa [hGc] using hx (denseSeq K j)
      · intro hx u
        refine (denseRange_denseSeq K).induction_on u ?_ fun j => by simpa [hGc] using hx j
        exact isClosed_le (continuous_norm.comp (Gc x - f).continuous) continuous_const
    rw [e]
    exact .iInter fun j => measurableSet_le (continuous_abs.measurable.comp
      ((hG.comp measurable_prodMk_right).sub measurable_const)) measurable_const
  -- approximation by finite sums of functions `1_A ⊗ f`
  have claim : ∀ ε > 0, ∀ δ > 0, ∃ (F : Ω × K → ℝ) (h : Ω → ℝ), BddMeas F ∧ BddMeas h ∧
      (∀ p, |G p - F p| ≤ h p.1) ∧ ∫ x, h x ∂μ ≤ ε + δ ∧ Λ F = Λ' F := by
    intro ε hε δ hδ
    set B : ℕ → Set Ω := fun i => {x | ‖Gc x - d i‖ ≤ ε} with hB
    have hBmeas : ∀ i, MeasurableSet (B i) := fun i => hBm (d i) ε hε.le
    set E : ℕ → Set Ω := disjointed B with hE
    have hEm : ∀ i, MeasurableSet (E i) := fun i => MeasurableSet.disjointed hBmeas i
    have hEB : ∀ i, E i ⊆ B i := fun i => disjointed_subset B i
    have hEcov : ∀ x, ∃ i, x ∈ E i := fun x => by
      obtain ⟨i, hi⟩ := hd.exists_dist_lt (Gc x) hε
      have hx : x ∈ ⋃ i, B i := mem_iUnion.2 ⟨i, by
        change ‖Gc x - d i‖ ≤ ε
        rw [← dist_eq_norm]; exact hi.le⟩
      rw [← iUnion_disjointed] at hx
      exact mem_iUnion.1 hx
    have hEdisj : ∀ x i j, x ∈ E i → x ∈ E j → i = j := fun x i j hi hj => by
      by_contra hij
      exact Set.disjoint_left.1 (disjoint_disjointed B hij) hi hj
    set T : ℕ → Set Ω := fun N => ⋂ i ∈ Finset.range N, (E i)ᶜ with hT
    have hTm : ∀ N, MeasurableSet (T N) := fun N =>
      Finset.measurableSet_biInter _ fun i _ => (hEm i).compl
    have hTanti : Antitone T := fun m n hmn =>
      biInter_subset_biInter_left fun i hi =>
        Finset.mem_range.2 ((Finset.mem_range.1 hi).trans_le hmn)
    have hTinter : ⋂ N, T N = ∅ := by
      refine eq_empty_of_forall_notMem fun x hx => ?_
      rw [mem_iInter] at hx
      obtain ⟨i, hi⟩ := hEcov x
      have := hx (i + 1)
      simp only [hT, mem_iInter, Finset.mem_range] at this
      exact this i i.lt_succ_self hi
    have hμT : Tendsto (fun N => μ.real (T N)) atTop (𝓝 0) := by
      have h := tendsto_measure_iInter_atTop (μ := μ)
        (fun N => (hTm N).nullMeasurableSet) hTanti ⟨0, measure_ne_top _ _⟩
      rw [hTinter, measure_empty] at h
      exact (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h
    obtain ⟨N, hN⟩ : ∃ N, C * μ.real (T N) ≤ δ := by
      have h2 : Tendsto (fun N => C * μ.real (T N)) atTop (𝓝 0) := by
        simpa using hμT.const_mul C
      exact ((h2.eventually (eventually_le_nhds hδ)).exists)
    refine ⟨fun p => ∑ i ∈ Finset.range N, indMul (E i) (d i) p,
      fun x => ε + (T N).indicator (fun _ => C) x,
      BddMeas.sum _ fun i _ => bddMeas_indMul (hEm i) (d i),
      (BddMeas.const ε).add (bddMeas_indicator_const (hTm N) C), ?_, ?_, ?_⟩
    · rintro ⟨x, u⟩
      obtain ⟨i, hi⟩ := hEcov x
      have hne : ∀ j, j ≠ i → indMul (E j) (d j) (x, u) = 0 := fun j hj => by
        have : x ∉ E j := fun hxj => hj (hEdisj x j i hxj hi)
        simp [indMul, this]
      by_cases hiN : i < N
      · have hF : ∑ j ∈ Finset.range N, indMul (E j) (d j) (x, u) = d i u := by
          rw [Finset.sum_eq_single i (fun j _ hj => hne j hj)
            (fun h => absurd (Finset.mem_range.2 hiN) h)]
          simp [indMul, hi]
        have h1 : |G (x, u) - d i u| ≤ ε := by
          have := (Gc x - d i).norm_coe_le_norm u
          rw [Real.norm_eq_abs, hGc] at this
          exact this.trans (hEB i hi)
        have h2 : 0 ≤ (T N).indicator (fun _ => C) x := indicator_nonneg (fun _ _ => hC0) x
        change |G (x, u) - ∑ j ∈ Finset.range N, indMul (E j) (d j) (x, u)| ≤
          ε + (T N).indicator (fun _ => C) x
        rw [hF]
        linarith
      · have hF : ∑ j ∈ Finset.range N, indMul (E j) (d j) (x, u) = 0 :=
          Finset.sum_eq_zero fun j hj => hne j fun h => hiN (h ▸ Finset.mem_range.1 hj)
        have hxT : x ∈ T N := by
          simp only [hT, mem_iInter, Finset.mem_range]
          exact fun j hj hxj => hiN (hEdisj x j i hxj hi ▸ hj)
        change |G (x, u) - ∑ j ∈ Finset.range N, indMul (E j) (d j) (x, u)| ≤
          ε + (T N).indicator (fun _ => C) x
        rw [hF, sub_zero, indicator_of_mem hxT]
        linarith [hC (x, u)]
    · rw [integral_add (integrable_const _)
        ((bddMeas_indicator_const (hTm N) C).integrable μ), integral_indicator_const _ (hTm N)]
      simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
      linarith [mul_comm C (μ.real (T N))]
    · rw [hΛ.sum _ fun i _ => bddMeas_indMul (hEm i) (d i),
        hΛ'.sum _ fun i _ => bddMeas_indMul (hEm i) (d i)]
      exact Finset.sum_congr rfl fun i _ => h (d i) (E i) (hEm i)
  -- conclusion
  have hle : ∀ ε > 0, |Λ G - Λ' G| ≤ 0 + ε := by
    intro ε hε
    obtain ⟨F, h, hF, hh, hGF, hint, hFF⟩ := claim (ε / 4) (by positivity) (ε / 4) (by positivity)
    have h1 := hΛ.abs_le (hGB.sub hF) hh hGF
    have h2 := hΛ'.abs_le (hGB.sub hF) hh hGF
    rw [hΛ.sub hGB hF] at h1
    rw [hΛ'.sub hGB hF] at h2
    have h3 : Λ G - Λ' G = (Λ G - Λ F) - (Λ' G - Λ' F) := by rw [hFF]; ring
    rw [h3]
    calc |(Λ G - Λ F) - (Λ' G - Λ' F)| ≤ |Λ G - Λ F| + |Λ' G - Λ' F| := abs_sub _ _
      _ ≤ 0 + ε := by linarith
  exact sub_eq_zero.1 (abs_nonpos_iff.1 (le_of_forall_pos_le_add hle))

/-- A probability measure on `K` is determined by the integrals of a dense sequence of
continuous functions. -/
private lemma measure_eq_of_integral_denseRange {ν₁ ν₂ : Measure K} [IsProbabilityMeasure ν₁]
    [IsProbabilityMeasure ν₂] {d : ℕ → C(K, ℝ)} (hd : DenseRange d)
    (h : ∀ i, ∫ u, d i u ∂ν₁ = ∫ u, d i u ∂ν₂) : ν₁ = ν₂ := by
  have hcont : ∀ (ν : Measure K) [IsProbabilityMeasure ν],
      Continuous fun f : C(K, ℝ) => ∫ u, f u ∂ν := by
    intro ν _
    refine (LipschitzWith.of_dist_le_mul (K := 1) fun f g => ?_).continuous
    rw [NNReal.coe_one, one_mul, Real.dist_eq, dist_eq_norm,
      ← integral_sub (integrable_continuousMap f ν) (integrable_continuousMap g ν)]
    have := norm_integral_le_of_norm_le_const (μ := ν) (f := fun u => f u - g u)
      (C := ‖f - g‖) (Eventually.of_forall fun u => (f - g).norm_coe_le_norm u)
    simpa using this
  have hall : ∀ f : C(K, ℝ), ∫ u, f u ∂ν₁ = ∫ u, f u ∂ν₂ := fun f =>
    hd.induction_on f (isClosed_eq (hcont ν₁) (hcont ν₂)) h
  exact ext_of_forall_integral_eq_of_IsFiniteMeasure fun f => hall f.toContinuousMap

/-- **Equivariance of the disintegration.** If the mean `Λ` is invariant under the skew map
`(x, u) ↦ (φ x, a x u)` over an invertible measure-preserving `φ`, with `a x` continuous, then
the kernel representing `Λ` is equivariant: `(a x)_* κ_x = κ_{φ x}` for a.e. `x`. -/
theorem ae_map_eq_of_invariant [Nonempty K] (hΛ : IsMeanOver μ Λ) {d : ℕ → C(K, ℝ)}
    (hd : DenseRange d) {κ : Kernel Ω K} [IsMarkovKernel κ]
    (hκ : ∀ (f : C(K, ℝ)) (A : Set Ω), MeasurableSet A →
      ∫ x in A, ∫ u, f u ∂(κ x) ∂μ = Λ (indMul A f))
    {φ ψ : Ω → Ω} (hφ : MeasurePreserving φ μ μ) (hψ : Measurable ψ) (hψφ : ∀ x, ψ (φ x) = x)
    {a : Ω → K → K} (ha : Measurable fun p : Ω × K => a p.1 p.2) (hac : ∀ x, Continuous (a x))
    (hinv : ∀ {G : Ω × K → ℝ}, BddMeas G → Λ (fun p => G (φ p.1, a p.1 p.2)) = Λ G) :
    ∀ᵐ x ∂μ, (κ x).map (a x) = κ (φ x) := by
  have hΛκ : ∀ (f : C(K, ℝ)) (A : Set Ω), MeasurableSet A →
      Λ (indMul A f) = ∫ x, ∫ u, indMul A f (x, u) ∂κ x ∂μ := fun f A hA => by
    rw [integral_kernel_indMul κ hA f, hκ f A hA]
  have hΦm : Measurable fun p : Ω × K => (φ p.1, a p.1 p.2) :=
    (hφ.measurable.comp measurable_fst).prodMk ha
  have key : ∀ f : C(K, ℝ), ∀ᵐ x ∂μ, ∫ u, f (a x u) ∂κ x = ∫ u, f u ∂κ (φ x) := by
    intro f
    have hG₁ : BddMeas fun p : Ω × K => f (a p.1 p.2) :=
      ⟨f.continuous.measurable.comp ha, ‖f‖, fun p => f.norm_coe_le_norm _⟩
    have hL := bddMeas_integral_kernel κ hG₁
    have hr : BddMeas fun y => ∫ u, f u ∂κ y :=
      bddMeas_integral_kernel κ (G := fun p => f p.2)
        ⟨f.continuous.measurable.comp measurable_snd, ‖f‖, fun p => f.norm_coe_le_norm _⟩
    refine Integrable.ae_eq_of_forall_setIntegral_eq _ _ (hL.integrable μ)
      ((hr.comp hφ.measurable).integrable μ) fun B hB _ => ?_
    have hAm : MeasurableSet (ψ ⁻¹' B) := hψ hB
    have hBA : ∀ x, φ x ∈ ψ ⁻¹' B ↔ x ∈ B := fun x => by simp [hψφ]
    have e2 : ∫ x in B, ∫ u, f u ∂κ (φ x) ∂μ = Λ (indMul (ψ ⁻¹' B) f) := by
      rw [← hκ f _ hAm, ← integral_indicator hB, ← integral_indicator hAm]
      have e := integral_map (μ := μ) hφ.measurable.aemeasurable
        (f := (ψ ⁻¹' B).indicator fun y => ∫ u, f u ∂κ y)
        ((hr.1.indicator hAm).aestronglyMeasurable)
      rw [hφ.map_eq] at e
      rw [e]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      change B.indicator (fun x => ∫ u, f u ∂κ (φ x)) x =
        (ψ ⁻¹' B).indicator (fun y => ∫ u, f u ∂κ y) (φ x)
      by_cases hx : x ∈ B
      · rw [indicator_of_mem hx, indicator_of_mem ((hBA x).2 hx)]
      · rw [indicator_of_notMem hx, indicator_of_notMem fun h => hx ((hBA x).1 h)]
    have e1 : ∫ x in B, ∫ u, f (a x u) ∂κ x ∂μ = Λ (indMul (ψ ⁻¹' B) f) := by
      rw [← hinv (bddMeas_indMul hAm f)]
      have hG₂ : Measurable fun p : Ω × K => indMul (ψ ⁻¹' B) f (φ p.1, a p.1 p.2) :=
        (bddMeas_indMul hAm f).1.comp hΦm
      rw [IsMeanOver.eq_of_indMul hΛ (isMeanOver_kernel κ) hd hΛκ hG₂ (C := ‖f‖)
        (fun p => abs_indMul_le_norm _ f _)
        (fun x => by
          simp only [indMul]
          exact continuous_const.mul (f.continuous.comp (hac x))),
        ← integral_indicator hB]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      by_cases hx : x ∈ B
      · simp [indMul, hx, hψφ]
      · simp [indMul, hx, hψφ]
    rw [e1, e2]
  have hall : ∀ᵐ x ∂μ, ∀ i, ∫ u, d i (a x u) ∂κ x = ∫ u, d i u ∂κ (φ x) :=
    ae_all_iff.2 fun i => key (d i)
  filter_upwards [hall] with x hx
  refine measure_eq_of_integral_denseRange hd fun i => ?_
  rw [integral_map (hac x).measurable.aemeasurable (d i).continuous.aestronglyMeasurable]
  exact hx i

end Kernel

section Separable

/-! ### Second countability of `C(X, Y)` (copied from Mathlib, see the module docstring) -/

open Function
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

private theorem compactOpen_eq_generateFrom' {S : Set (Set X)} {T : Set (Set Y)}
    (hS₁ : ∀ K ∈ S, IsCompact K) (hT : IsTopologicalBasis T)
    (hS₂ : ∀ f : C(X, Y), ∀ x, ∀ V ∈ T, f x ∈ V → ∃ K ∈ S, K ∈ 𝓝 x ∧ MapsTo f K V) :
    ContinuousMap.compactOpen = .generateFrom (.image2 (fun K t ↦
      {f : C(X, Y) | MapsTo f K (⋃₀ t)}) S {t : Set (Set Y) | t.Finite ∧ t ⊆ T}) := by
  apply le_antisymm
  · apply_rules [generateFrom_anti, image2_subset_iff.mpr]
    intro K hK t ht
    exact mem_image2_of_mem (hS₁ K hK) (isOpen_sUnion fun _ h ↦ hT.isOpen <| ht.2 h)
  · refine le_of_nhds_le_nhds fun f ↦ ?_
    simp only [ContinuousMap.nhds_compactOpen, le_iInf_iff, le_principal_iff]
    intro K (hK : IsCompact K) U (hU : IsOpen U) hfKU
    simp only [TopologicalSpace.nhds_generateFrom]
    obtain ⟨t, htT, htf, hTU, hKT⟩ : ∃ t ⊆ T, t.Finite ∧ (∀ V ∈ t, V ⊆ U) ∧ f '' K ⊆ ⋃₀ t := by
      rw [hT.open_eq_sUnion' hU, mapsTo_iff_image_subset, sUnion_eq_biUnion] at hfKU
      obtain ⟨t, ht, hfin, htK⟩ :=
        (hK.image (map_continuous f)).elim_finite_subcover_image
          (b := {V | V ∈ T ∧ V ⊆ U}) (fun V hV ↦ hT.isOpen hV.1) hfKU
      replace ht : ∀ V ∈ t, V ∈ T ∧ V ⊆ U := ht
      refine ⟨t, fun _ h ↦ (ht _ h).1, hfin, fun _ h ↦ (ht _ h).2, ?_⟩
      rwa [sUnion_eq_biUnion]
    rw [image_subset_iff] at hKT
    obtain ⟨s, hsS, hsf, hKs, hst⟩ : ∃ s ⊆ S, s.Finite ∧ K ⊆ ⋃₀ s ∧ MapsTo f (⋃₀ s) (⋃₀ t) := by
      have : ∀ x ∈ K, ∃ L ∈ S, L ∈ 𝓝 x ∧ MapsTo f L (⋃₀ t) := by
        intro x hx
        rcases hKT hx with ⟨V, hVt, hxV⟩
        rcases hS₂ f x V (htT hVt) hxV with ⟨L, hLS, hLx, hLV⟩
        exact ⟨L, hLS, hLx, hLV.mono_right <| subset_sUnion_of_mem hVt⟩
      choose! L hLS hLmem hLt using this
      rcases hK.elim_nhds_subcover L hLmem with ⟨s, hsK, hs⟩
      refine ⟨L '' s, image_subset_iff.2 fun x hx ↦ hLS x <| hsK x hx, s.finite_toSet.image _,
        by rwa [sUnion_image], ?_⟩
      rw [mapsTo_sUnion, forall_mem_image]
      exact fun x hx ↦ hLt x <| hsK x hx
    have hsub : (⋂ L ∈ s, {g : C(X, Y) | MapsTo g L (⋃₀ t)}) ⊆ {g | MapsTo g K U} := by
      simp only [← ofPred_forall, ← mapsTo_iUnion, ← sUnion_eq_biUnion]
      exact fun g hg ↦ hg.mono hKs (sUnion_subset hTU)
    refine mem_of_superset ((biInter_mem hsf).2 fun L hL ↦ ?_) hsub
    refine mem_iInf_of_mem _ <| mem_iInf_of_mem ?_ <| mem_principal_self _
    exact ⟨hst.mono_left (subset_sUnion_of_mem hL), mem_image2_of_mem (hsS hL) ⟨htf, htT⟩⟩

private theorem secondCountableTopology' [SecondCountableTopology Y]
    (hX : ∃ S : Set (Set X), S.Countable ∧ (∀ K ∈ S, IsCompact K) ∧
      ∀ f : C(X, Y), ∀ V, IsOpen V → ∀ x ∈ f ⁻¹' V, ∃ K ∈ S, K ∈ 𝓝 x ∧ MapsTo f K V) :
    SecondCountableTopology C(X, Y) where
  is_open_generated_countable := by
    rcases hX with ⟨S, hScount, hScomp, hS⟩
    refine ⟨_, ?_, compactOpen_eq_generateFrom' (S := S) hScomp (isBasis_countableBasis _) ?_⟩
    · exact .image2 hScount (countable_ofPred_finite_subset (countable_countableBasis Y)) _
    · intro f x V hV hx
      apply hS
      exacts [isOpen_of_mem_countableBasis hV, hx]

private theorem secondCountableTopology_continuousMap [SecondCountableTopology X]
    [LocallyCompactSpace X] [SecondCountableTopology Y] : SecondCountableTopology C(X, Y) := by
  apply secondCountableTopology'
  have (U : countableBasis X) : LocallyCompactSpace U.val :=
    (isOpen_of_mem_countableBasis U.property).locallyCompactSpace
  set K := fun U : countableBasis X ↦ CompactExhaustion.choice U.val
  use ⋃ U : countableBasis X, Set.range fun n ↦ K U n
  refine ⟨countable_iUnion fun _ ↦ countable_range _, ?_, ?_⟩
  · simp only [mem_iUnion, mem_range]
    rintro K ⟨U, n, rfl⟩
    exact ((K U).isCompact _).image continuous_subtypeVal
  · intro f V hVo x hxV
    obtain ⟨U, hU, hxU, hUV⟩ : ∃ U ∈ countableBasis X, x ∈ U ∧ U ⊆ f ⁻¹' V := by
      rw [← (isBasis_countableBasis _).mem_nhds_iff]
      exact (hVo.preimage (map_continuous f)).mem_nhds hxV
    lift x to U using hxU
    lift U to countableBasis X using hU
    rcases (K U).exists_mem_nhds x with ⟨n, hn⟩
    refine ⟨K U n, mem_iUnion.2 ⟨U, mem_range_self _⟩, ?_, ?_⟩
    · rw [← map_nhds_subtypeVal_eq_nhds x.property]
      exacts [image_mem_map hn, (isOpen_of_mem_countableBasis U.property).mem_nhds x.property]
    · rw [mapsTo_image_iff]
      exact fun y _ ↦ hUV y.property
end Separable

section Sphere

open ProbabilityTheory

variable {k : ℕ}

private lemma sph_nonempty (hk : 0 < k) : Nonempty (Sph k) := by
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  refine ⟨⟨fun _ => 1, ?_⟩⟩
  rw [mem_sphere_zero_iff_norm]
  simp

private lemma exists_denseRange_continuousMap : ∃ d : ℕ → C(Sph k, ℝ), DenseRange d := by
  have : SecondCountableTopology C(Sph k, ℝ) := secondCountableTopology_continuousMap
  exact exists_dense_seq _

private lemma measurable_sphAct_left (M : Matrix (Fin k) (Fin k) ℝ) : Measurable (sphAct M) :=
  measurable_sphAct.comp (measurable_const.prodMk measurable_id)

private lemma continuous_sphAct {M : Matrix (Fin k) (Fin k) ℝ} (hM : IsUnit M.det) :
    Continuous (sphAct M) :=
  (lipschitzWith_sphAct (Matrix.nonsing_inv_mul M hM)).continuous

private lemma map_sphAct_map (ν : Measure (Sph k)) {M N : Matrix (Fin k) (Fin k) ℝ}
    (hM : IsUnit M.det) (hN : IsUnit N.det) :
    (ν.map (sphAct N)).map (sphAct M) = ν.map (sphAct (M * N)) := by
  rw [Measure.map_map (measurable_sphAct_left M) (measurable_sphAct_left N)]
  congr 1
  funext u
  exact (sphAct_mul hM hN u).symm

private lemma map_sphAct_one (ν : Measure (Sph k)) :
    ν.map (sphAct (1 : Matrix (Fin k) (Fin k) ℝ)) = ν := by
  have : sphAct (1 : Matrix (Fin k) (Fin k) ℝ) = id := funext sphAct_one
  rw [this, Measure.map_id]

/-- Existence of a family of probability measures on the sphere, equivariant under a
measurable cocycle of invertible matrices over a measure-preserving flow. -/
theorem exists_flow_equivariant_kernel {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {k : ℕ} (hk : 0 < k)
    (φ : ℝ → Ω → Ω) (hφ_meas : Measurable fun p : ℝ × Ω => φ p.1 p.2)
    (hφ_zero : ∀ x, φ 0 x = x) (hφ_add : ∀ s t x, φ (s + t) x = φ s (φ t x))
    (hφ_mp : ∀ t, MeasurePreserving (φ t) μ μ)
    (M : ℝ → Ω → Matrix (Fin k) (Fin k) ℝ) (hM_meas : Measurable fun p : ℝ × Ω => M p.1 p.2)
    (hM_det : ∀ t x, IsUnit (M t x).det)
    (hM_mul : ∀ s t x, M (s + t) x = M s (φ t x) * M t x) :
    ∃ κ : Kernel Ω (Sph k), IsMarkovKernel κ ∧
      ∀ t : ℝ, ∀ᵐ x ∂μ, (κ x).map (sphAct (M t x)) = κ (φ t x) := by
  have := sph_nonempty hk
  obtain ⟨d, hd⟩ := exists_denseRange_continuousMap (k := k)
  obtain ⟨u₀⟩ := sph_nonempty hk
  obtain ⟨Φ, hΦdef⟩ : ∃ Φ : ℝ → Ω × Sph k → Ω × Sph k,
      ∀ t p, Φ t p = (φ t p.1, sphAct (M t p.1) p.2) := ⟨_, fun _ _ => rfl⟩
  have hΦ : Measurable fun q : ℝ × (Ω × Sph k) => Φ q.1 q.2 := by
    have h1 : Measurable fun q : ℝ × (Ω × Sph k) => (q.1, q.2.1) :=
      measurable_fst.prodMk (measurable_fst.comp measurable_snd)
    simp only [hΦdef]
    exact (hφ_meas.comp h1).prodMk
      (measurable_sphAct.comp ((hM_meas.comp h1).prodMk (measurable_snd.comp measurable_snd)))
  have hadd : ∀ s t p, Φ (s + t) p = Φ s (Φ t p) := fun s t p => by
    simp only [hΦdef]
    rw [hφ_add, hM_mul, sphAct_mul (hM_det _ _) (hM_det _ _)]
  obtain ⟨Λ, hΛ, hΛinv⟩ := exists_invariant_mean (μ := μ) (Φ := Φ) (φ := φ) hΦ hadd
    (fun t p => by rw [hΦdef]) hφ_mp u₀
  obtain ⟨κ, hκM, hκ⟩ := exists_kernel_of_mean hΛ hd u₀
  refine ⟨κ, hκM, fun t => ?_⟩
  refine ae_map_eq_of_invariant hΛ hd hκ (φ := φ t) (ψ := φ (-t)) (hφ_mp t) ?_ ?_
    (a := fun x => sphAct (M t x)) ?_ (fun x => continuous_sphAct (hM_det t x))
    (fun {G} hG => ?_)
  · exact hφ_meas.comp (measurable_const.prodMk measurable_id)
  · intro x
    rw [← hφ_add, neg_add_cancel, hφ_zero]
  · exact measurable_sphAct.comp (((hM_meas.comp
      (measurable_const.prodMk measurable_id)).comp measurable_fst).prodMk measurable_snd)
  · have := hΛinv t hG
    simp only [hΦdef] at this
    exact this

section Symmetrize

variable {Ω K : Type*} [MeasurableSpace Ω] [MeasurableSpace K]

private lemma isProbabilityMeasure_half (ν₁ ν₂ : Measure K) [IsProbabilityMeasure ν₁]
    [IsProbabilityMeasure ν₂] : IsProbabilityMeasure ((2⁻¹ : ℝ≥0∞) • (ν₁ + ν₂)) := by
  refine ⟨?_⟩
  rw [smul_apply, add_apply, measure_univ, measure_univ, smul_eq_mul, mul_add, mul_one,
    ENNReal.inv_two_add_inv_two]

private lemma map_half (ν₁ ν₂ : Measure K) {f : K → K} (hf : Measurable f) :
    ((2⁻¹ : ℝ≥0∞) • (ν₁ + ν₂)).map f = (2⁻¹ : ℝ≥0∞) • (ν₁.map f + ν₂.map f) := by
  rw [Measure.map_smul _ hf.aemeasurable, Measure.map_add _ _ hf]

private lemma measurable_half {ν₁ ν₂ : Ω → Measure K} (h₁ : Measurable ν₁)
    (h₂ : Measurable ν₂) : Measurable fun x => (2⁻¹ : ℝ≥0∞) • (ν₁ x + ν₂ x) := by
  refine Measure.measurable_of_measurable_coe _ fun B hB => ?_
  simp only [smul_apply, add_apply, smul_eq_mul]
  exact (((Measure.measurable_coe hB).comp h₁).add
    ((Measure.measurable_coe hB).comp h₂)).const_mul _

private lemma measurable_map_fibre (κ : Kernel Ω K) [IsMarkovKernel κ] {F : Ω × K → K}
    (hF : Measurable F) : Measurable fun x => (κ x).map (fun u => F (x, u)) := by
  refine Measure.measurable_of_measurable_coe _ fun B hB => ?_
  have e : ∀ x, (κ x).map (fun u => F (x, u)) B = κ x (Prod.mk x ⁻¹' (F ⁻¹' B)) := fun x =>
    Measure.map_apply (hF.comp measurable_prodMk_left) hB
  simp only [e]
  exact Kernel.measurable_kernel_prodMk_left (hF hB)

end Symmetrize

/-- Symmetrisation of a flow-equivariant kernel under a commuting involution. -/
private lemma exists_involution_symm {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {φ : ℝ → Ω → Ω} {M : ℝ → Ω → Matrix (Fin k) (Fin k) ℝ} (hM_det : ∀ t x, IsUnit (M t x).det)
    {ι : Ω → Ω} (hι_meas : Measurable ι) (hι_inv : ∀ x, ι (ι x) = x)
    (hι_mp : MeasurePreserving ι μ μ) (hι_comm : ∀ t x, ι (φ t x) = φ t (ι x))
    {Nm : Ω → Matrix (Fin k) (Fin k) ℝ} (hN_meas : Measurable Nm)
    (hN_det : ∀ x, IsUnit (Nm x).det) (hN_inv : ∀ x, Nm (ι x) * Nm x = 1)
    (hN_comm : ∀ t x, M t (ι x) * Nm x = Nm (φ t x) * M t x)
    (κ : Kernel Ω (Sph k)) [IsMarkovKernel κ]
    (hκ : ∀ t : ℝ, ∀ᵐ x ∂μ, (κ x).map (sphAct (M t x)) = κ (φ t x)) :
    ∃ κ' : Kernel Ω (Sph k), IsMarkovKernel κ' ∧
      (∀ t : ℝ, ∀ᵐ x ∂μ, (κ' x).map (sphAct (M t x)) = κ' (φ t x)) ∧
      ∀ x, (κ' x).map (sphAct (Nm x)) = κ' (ι x) := by
  let κι : Kernel Ω (Sph k) := ⟨fun x => κ (ι x), κ.measurable.comp hι_meas⟩
  have hκι : IsMarkovKernel κι := ⟨fun x => inferInstanceAs (IsProbabilityMeasure (κ (ι x)))⟩
  have hF : Measurable fun p : Ω × Sph k => sphAct (Nm (ι p.1)) p.2 :=
    measurable_sphAct.comp (((hN_meas.comp hι_meas).comp measurable_fst).prodMk measurable_snd)
  have h2 : Measurable fun x => (κ (ι x)).map (sphAct (Nm (ι x))) := measurable_map_fibre κι hF
  refine ⟨⟨fun x => (2⁻¹ : ℝ≥0∞) • (κ x + (κ (ι x)).map (sphAct (Nm (ι x)))),
    measurable_half κ.measurable h2⟩, ⟨fun x => ?_⟩, fun t => ?_, fun x => ?_⟩
  · exact isProbabilityMeasure_half _ _
  · filter_upwards [hκ t, hι_mp.quasiMeasurePreserving.ae (hκ t)] with x hx hιx
    change ((2⁻¹ : ℝ≥0∞) • (κ x + (κ (ι x)).map (sphAct (Nm (ι x))))).map (sphAct (M t x)) =
      (2⁻¹ : ℝ≥0∞) • (κ (φ t x) + (κ (ι (φ t x))).map (sphAct (Nm (ι (φ t x)))))
    have hmat : M t x * Nm (ι x) = Nm (φ t (ι x)) * M t (ι x) := by
      have := hN_comm t (ι x)
      rwa [hι_inv] at this
    rw [map_half _ _ (measurable_sphAct_left _), hx,
      map_sphAct_map _ (hM_det t x) (hN_det (ι x)), hι_comm, ← hιx,
      map_sphAct_map _ (hN_det _) (hM_det _ _), hmat]
  · change ((2⁻¹ : ℝ≥0∞) • (κ x + (κ (ι x)).map (sphAct (Nm (ι x))))).map (sphAct (Nm x)) =
      (2⁻¹ : ℝ≥0∞) • (κ (ι x) + (κ (ι (ι x))).map (sphAct (Nm (ι (ι x)))))
    have hmat : Nm x * Nm (ι x) = 1 := by
      have := hN_inv (ι x)
      rwa [hι_inv] at this
    rw [map_half _ _ (measurable_sphAct_left _), map_sphAct_map _ (hN_det x) (hN_det (ι x)),
      hmat, map_sphAct_one, hι_inv, add_comm]

/-- Symmetrisation of a kernel on the sphere under the antipodal map; equivariance under
invertible matrices is preserved. -/
private lemma exists_antipode_symm {Ω : Type*} [MeasurableSpace Ω] (κ : Kernel Ω (Sph k))
    [IsMarkovKernel κ] :
    ∃ κ' : Kernel Ω (Sph k), IsMarkovKernel κ' ∧
      (∀ x, (κ' x).map (sphAct (-1 : Matrix (Fin k) (Fin k) ℝ)) = κ' x) ∧
      ∀ N : Matrix (Fin k) (Fin k) ℝ, IsUnit N.det → ∀ x y,
        (κ x).map (sphAct N) = κ y → (κ' x).map (sphAct N) = κ' y := by
  have hneg : IsUnit (-1 : Matrix (Fin k) (Fin k) ℝ).det :=
    Matrix.isUnit_det_of_left_inverse (B := -1) (by simp)
  have h2 : Measurable fun x => (κ x).map (sphAct (-1 : Matrix (Fin k) (Fin k) ℝ)) :=
    measurable_map_fibre κ (F := fun p => sphAct (-1 : Matrix (Fin k) (Fin k) ℝ) p.2)
      ((measurable_sphAct_left _).comp measurable_snd)
  refine ⟨⟨fun x => (2⁻¹ : ℝ≥0∞) • (κ x + (κ x).map (sphAct (-1 : Matrix (Fin k) (Fin k) ℝ))),
    measurable_half κ.measurable h2⟩, ⟨fun x => ?_⟩, fun x => ?_, fun N hN x y h => ?_⟩
  · exact isProbabilityMeasure_half _ _
  · change ((2⁻¹ : ℝ≥0∞) • (κ x + (κ x).map (sphAct (-1 : Matrix (Fin k) (Fin k) ℝ)))).map
      (sphAct (-1 : Matrix (Fin k) (Fin k) ℝ)) =
      (2⁻¹ : ℝ≥0∞) • (κ x + (κ x).map (sphAct (-1 : Matrix (Fin k) (Fin k) ℝ)))
    rw [map_half _ _ (measurable_sphAct_left _), map_sphAct_map _ hneg hneg, neg_mul_neg,
      one_mul, map_sphAct_one, add_comm]
  · change ((2⁻¹ : ℝ≥0∞) • (κ x + (κ x).map (sphAct (-1 : Matrix (Fin k) (Fin k) ℝ)))).map
      (sphAct N) = (2⁻¹ : ℝ≥0∞) • (κ y + (κ y).map (sphAct (-1 : Matrix (Fin k) (Fin k) ℝ)))
    rw [← h, map_half _ _ (measurable_sphAct_left _), map_sphAct_map _ hN hneg,
      map_sphAct_map _ hneg hN, mul_neg_one, neg_one_mul]

/-- **Existence of an equivariant family of probability measures** on the sphere over a
measure-preserving flow with a commuting involution: the family is equivariant under the
matrix cocycle of the flow and that of the involution, and antipodally symmetric. -/
theorem exists_equivariant_kernel {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {k : ℕ} (hk : 0 < k)
    -- a measurable measure-preserving flow
    (φ : ℝ → Ω → Ω) (hφ_meas : Measurable fun p : ℝ × Ω => φ p.1 p.2)
    (hφ_zero : ∀ x, φ 0 x = x) (hφ_add : ∀ s t x, φ (s + t) x = φ s (φ t x))
    (hφ_mp : ∀ t, MeasurePreserving (φ t) μ μ)
    -- a measurable cocycle of invertible matrices over the flow
    (M : ℝ → Ω → Matrix (Fin k) (Fin k) ℝ) (hM_meas : Measurable fun p : ℝ × Ω => M p.1 p.2)
    (hM_det : ∀ t x, IsUnit (M t x).det)
    (hM_mul : ∀ s t x, M (s + t) x = M s (φ t x) * M t x)
    -- a commuting measure-preserving involution with its cocycle map
    (ι : Ω → Ω) (hι_meas : Measurable ι) (hι_inv : ∀ x, ι (ι x) = x)
    (hι_mp : MeasurePreserving ι μ μ) (hι_comm : ∀ t x, ι (φ t x) = φ t (ι x))
    (Nm : Ω → Matrix (Fin k) (Fin k) ℝ) (hN_meas : Measurable Nm)
    (hN_det : ∀ x, IsUnit (Nm x).det) (hN_inv : ∀ x, Nm (ι x) * Nm x = 1)
    (hN_comm : ∀ t x, M t (ι x) * Nm x = Nm (φ t x) * M t x) :
    ∃ κ : ProbabilityTheory.Kernel Ω (Sph k), ProbabilityTheory.IsMarkovKernel κ ∧
      (∀ t : ℝ, ∀ᵐ x ∂μ, (κ x).map (sphAct (M t x)) = κ (φ t x)) ∧
      (∀ᵐ x ∂μ, (κ x).map (sphAct (Nm x)) = κ (ι x)) ∧
      (∀ x, (κ x).map (sphAct (-1 : Matrix (Fin k) (Fin k) ℝ)) = κ x) := by
  obtain ⟨κ, hκM, hκ⟩ := exists_flow_equivariant_kernel μ hk φ hφ_meas hφ_zero hφ_add hφ_mp
    M hM_meas hM_det hM_mul
  obtain ⟨κ', hκ'M, hκ'flow, hκ'ι⟩ := exists_involution_symm hM_det hι_meas hι_inv hι_mp
    hι_comm hN_meas hN_det hN_inv hN_comm κ hκ
  obtain ⟨κ'', hκ''M, hanti, hequiv⟩ := exists_antipode_symm κ'
  refine ⟨κ'', hκ''M, fun t => ?_, Eventually.of_forall fun x => ?_, hanti⟩
  · filter_upwards [hκ'flow t] with x hx
    exact hequiv _ (hM_det t x) _ _ hx
  · exact hequiv _ (hN_det x) _ _ (hκ'ι x)

end Sphere

end RationalBilliards
