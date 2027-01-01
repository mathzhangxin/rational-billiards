/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec07_Leaves.LeafMeasures
import Mathlib.Probability.Kernel.Disintegration.StandardBorel

/-!
# Existence of fiber disintegrations

Section 7.3 (tex 2369–2378): "Let `m` be the counting lift of the measure, and choose a strictly
positive Borel weight `w` with `∫ w dm = 1` … Disintegrate `wm` over `b`, with transverse
probability measure `β` and conditional probability measures `p_b`".
`exists_isFiberDisintegration`: a σ-finite measure on a standard Borel space has such a
disintegration over every measurable map, formula (7.1).
-/

open MeasureTheory Measure Set ProbabilityTheory
open scoped ENNReal NNReal

namespace RationalBilliards

variable {X B : Type*} [MeasurableSpace X] [MeasurableSpace B]

/-- A fiber disintegration in which every leaf is `0`, for a space with no points. -/
private lemma isFiberDisintegration_of_isEmpty [IsEmpty X] (m : Measure X) {π : X → B}
    (hπ : Measurable π) (β : Measure B) : IsFiberDisintegration m π β fun _ => 0 :=
  ⟨hπ, fun _ _ => measurable_const, fun E _ => by simp [Subsingleton.elim E ∅],
    fun _ _ _ _ => rfl⟩

/-- **Disintegration of a weighted measure** (Section 7.3, formula (7.1), tex 2369–2378).  Let
`π : X → B` be measurable, `X` standard Borel, `B` with measurable diagonal, and let `w` be a
measurable weight with `0 < w < ∞` everywhere and `wm` finite ((D): "choose a strictly positive
Borel weight `w` with `∫ w dm = 1`"; finiteness is what the normalization gives).  Then with
`β := π_*(wm)` there are leaf measures `κ b` with

* `IsFiberDisintegration m π β κ` ("`m = ∫ m_b dβ(b)`", the leaf `m_b` carried by the fiber of
  `b`, for every `b`);
* every `κ b` is σ-finite;
* `w κ_b` is a probability measure for almost every `b` ("`m_b = w⁻¹ p_b`" with `p_b` the
  conditional probability measures of `wm`). -/
theorem exists_isFiberDisintegration_of_weight [StandardBorelSpace X] [MeasurableEq B]
    (m : Measure X) {π : X → B} (hπ : Measurable π) {w : X → ℝ≥0∞} (hw : Measurable w)
    (hw0 : ∀ x, w x ≠ 0) (hwtop : ∀ x, w x ≠ ∞) [IsFiniteMeasure (m.withDensity w)] :
    ∃ κ : B → Measure X, IsFiberDisintegration m π ((m.withDensity w).map π) κ ∧
      (∀ b, SigmaFinite (κ b)) ∧
      ∀ᵐ b ∂((m.withDensity w).map π), IsProbabilityMeasure ((κ b).withDensity w) := by
  rcases isEmpty_or_nonempty X with hX | hX
  · refine ⟨fun _ => 0, isFiberDisintegration_of_isEmpty m hπ _, fun _ => inferInstance, ?_⟩
    have : m.withDensity w = 0 := Subsingleton.elim _ _
    simp [this]
  set p := m.withDensity w with hp
  set β := p.map π with hβ
  set ρ : Measure (B × X) := p.map fun x => (π x, x) with hρ
  have hgr : Measurable fun x => (π x, x) := hπ.prodMk measurable_id
  set K := ρ.condKernel with hK
  have hfst : ρ.fst = β := by
    rw [hρ, hβ]
    exact Measure.fst_map_prodMk hπ measurable_id
  have hdis : β ⊗ₘ K = ρ := by
    rw [← hfst, hK]
    exact ρ.disintegrate ρ.condKernel
  -- the conditional probability measures are carried by the fibers, almost surely
  set G : Set (B × X) := {q | π q.2 = q.1} with hG
  have hGm : MeasurableSet G := measurableSet_eq_fun (hπ.comp measurable_snd) measurable_fst
  have hρG : ρ Gᶜ = 0 := by
    rw [hρ, Measure.map_apply hgr hGm.compl]
    have : (fun x => (π x, x)) ⁻¹' Gᶜ = ∅ := by
      ext x
      simp [hG]
    rw [this, measure_empty]
  have hae : ∀ᵐ b ∂β, K b {x | π x ≠ b} = 0 := by
    rw [← hdis, Measure.compProd_apply hGm.compl,
      lintegral_eq_zero_iff (Kernel.measurable_kernel_prodMk_left hGm.compl)] at hρG
    filter_upwards [hρG] with b hb
    have : Prod.mk b ⁻¹' Gᶜ = {x | π x ≠ b} := by
      ext x
      simp [hG]
    simpa [this] using hb
  -- a measurable null set of labels off which the fiber property holds
  set N := toMeasurable β {b | K b {x | π x ≠ b} ≠ 0} with hN
  have hNm : MeasurableSet N := measurableSet_toMeasurable _ _
  have hN0 : β N = 0 := by
    rw [hN, measure_toMeasurable]
    exact ae_iff.1 hae
  have hgood : ∀ b ∉ N, K b {x | π x ≠ b} = 0 := fun b hb => by
    by_contra h
    exact hb (subset_toMeasurable _ _ h)
  set winv : X → ℝ≥0∞ := fun x => (w x)⁻¹ with hwinv
  have hwinvm : Measurable winv := hw.inv
  classical
  set κ : B → Measure X := fun b => if b ∈ N then 0 else (K b).withDensity winv with hκ
  have hκN : ∀ᵐ b ∂β, κ b = (K b).withDensity winv := by
    refine (measure_eq_zero_iff_ae_notMem.1 hN0).mono fun b hb => ?_
    simp [hκ, hb]
  have hκm : ∀ E, MeasurableSet E → Measurable fun b => κ b E := fun E hE => by
    have h1 : (fun b => κ b E) = fun b => if b ∈ N then 0 else ∫⁻ x in E, winv x ∂(K b) := by
      funext b
      by_cases hb : b ∈ N <;> simp [hκ, hb, withDensity_apply _ hE]
    rw [h1]
    exact Measurable.ite hNm measurable_const (hwinvm.setLIntegral_kernel hE)
  refine ⟨κ, ⟨hπ, hκm, fun E hE => ?_, fun b A hA hb => ?_⟩, fun b => ?_, ?_⟩
  · -- `m = ∫ m_b dβ`
    have hf : Measurable fun q : B × X => E.indicator winv q.2 :=
      (hwinvm.indicator hE).comp measurable_snd
    calc m E = ∫⁻ x, w x * E.indicator winv x ∂m := by
          rw [← lintegral_indicator_one hE]
          refine lintegral_congr fun x => ?_
          by_cases hx : x ∈ E
          · simp [hx, hwinv, ENNReal.mul_inv_cancel (hw0 x) (hwtop x)]
          · simp [hx]
      _ = ∫⁻ x, E.indicator winv x ∂p := by
          rw [hp, lintegral_withDensity_eq_lintegral_mul m hw (hwinvm.indicator hE)]
          rfl
      _ = ∫⁻ q, E.indicator winv q.2 ∂ρ := by
          rw [hρ, lintegral_map hf hgr]
      _ = ∫⁻ b, ∫⁻ x, E.indicator winv x ∂(K b) ∂β := by
          rw [← hdis, Measure.lintegral_compProd hf]
      _ = ∫⁻ b, κ b E ∂β := by
          refine lintegral_congr_ae (hκN.mono fun b hb => ?_)
          show ∫⁻ x, E.indicator winv x ∂(K b) = κ b E
          rw [hb, withDensity_apply _ hE, lintegral_indicator hE]
  · -- the fiber property, for every label
    by_cases hbN : b ∈ N
    · simp [hκ, hbN]
    · simp only [hκ, hbN, ite_false]
      refine withDensity_absolutelyContinuous _ _ (measure_mono_null (fun x hx => ?_)
        (hgood b hbN))
      intro hxb
      exact hb (hxb ▸ hx)
  · by_cases hbN : b ∈ N
    · simp only [hκ, hbN, ite_true]
      infer_instance
    · simp only [hκ, hbN, ite_false]
      exact SigmaFinite.withDensity_of_ne_top' fun x => ENNReal.inv_ne_top.2 (hw0 x)
  · -- the weighted leaves are the conditional probability measures
    filter_upwards [hκN] with b hb
    refine ⟨?_⟩
    rw [hb, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      lintegral_withDensity_eq_lintegral_mul _ hwinvm hw]
    have : (winv * w) = fun _ => 1 := by
      funext x
      simp [hwinv, ENNReal.inv_mul_cancel (hw0 x) (hwtop x)]
    rw [this, lintegral_const, measure_univ, one_mul]

/-- **Existence of fiber disintegrations** (Section 7.3, formula (7.1), tex 2369–2378).  For a
σ-finite measure `m` on a standard Borel space `X` and a measurable label map `π : X → B` (`B`
with measurable diagonal, e.g. standard Borel) there are a finite transverse measure `β`
(a probability measure if `m ≠ 0`) and σ-finite leaf measures `κ b` with
`IsFiberDisintegration m π β κ`, together with a measurable weight `0 < w < ∞` for which the
weighted leaves `w κ_b` are probability measures for almost every `b`.

The weight is the paper's: "choose a strictly positive Borel weight `w` with `∫ w dm = 1`; this
is possible by a countable partition into sets of finite mass" (Mathlib's
`exists_pos_lintegral_lt_of_sigmaFinite`), normalized when `m ≠ 0`; then
`exists_isFiberDisintegration_of_weight`.  Hypotheses: (D) `m` σ-finite ("a countable partition
into sets of finite mass"), `X`, `B` Borel subsets of Polish spaces, `π` Borel ("the component
index is Borel"). -/
theorem exists_isFiberDisintegration [StandardBorelSpace X] [MeasurableEq B]
    (m : Measure X) [SigmaFinite m] {π : X → B} (hπ : Measurable π) :
    ∃ (β : Measure B) (κ : B → Measure X), IsFiniteMeasure β ∧
      (m ≠ 0 → IsProbabilityMeasure β) ∧ IsFiberDisintegration m π β κ ∧
      (∀ b, SigmaFinite (κ b)) ∧
      ∃ w : X → ℝ≥0∞, Measurable w ∧ (∀ x, w x ≠ 0) ∧ (∀ x, w x ≠ ∞) ∧
        ∀ᵐ b ∂β, IsProbabilityMeasure ((κ b).withDensity w) := by
  obtain ⟨g, hg0, hgm, hglt⟩ := exists_pos_lintegral_lt_of_sigmaFinite m one_ne_zero
  have hgm' : Measurable fun x => (g x : ℝ≥0∞) := hgm.coe_nnreal_ennreal
  set c := ∫⁻ x, (g x : ℝ≥0∞) ∂m with hc
  have hctop : c ≠ ∞ := (hglt.trans ENNReal.one_lt_top).ne
  classical
  set a : ℝ≥0∞ := if c = 0 then 1 else c⁻¹ with ha
  have ha0 : a ≠ 0 := by
    by_cases hc0 : c = 0 <;> simp [ha, hc0, hctop]
  have hatop : a ≠ ∞ := by
    by_cases hc0 : c = 0 <;> simp [ha, hc0]
  set w : X → ℝ≥0∞ := fun x => a * g x with hw
  have hwm : Measurable w := measurable_const.mul hgm'
  have hw0 : ∀ x, w x ≠ 0 := fun x =>
    mul_ne_zero ha0 (by simpa using (hg0 x).ne')
  have hwtop : ∀ x, w x ≠ ∞ := fun x => ENNReal.mul_ne_top hatop ENNReal.coe_ne_top
  have hint : ∫⁻ x, w x ∂m = a * c := lintegral_const_mul _ hgm'
  have : IsFiniteMeasure (m.withDensity w) :=
    isFiniteMeasure_withDensity (by rw [hint]; exact ENNReal.mul_ne_top hatop hctop)
  obtain ⟨κ, hdis, hσ, hprob⟩ := exists_isFiberDisintegration_of_weight m hπ hwm hw0 hwtop
  refine ⟨_, κ, inferInstance, fun hm => ⟨?_⟩, hdis, hσ, w, hwm, hw0, hwtop, hprob⟩
  rw [Measure.map_apply hπ MeasurableSet.univ, preimage_univ,
    withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, hint]
  have hc0 : c ≠ 0 := by
    intro hc0
    rw [hc, lintegral_eq_zero_iff hgm'] at hc0
    have h1 : ∀ᵐ x ∂m, False := hc0.mono fun x hx => (hg0 x).ne' (by simpa using hx)
    exact hm (by simpa using ae_iff.1 h1)
  simp [ha, hc0, ENNReal.inv_mul_cancel hc0 hctop]

end RationalBilliards
