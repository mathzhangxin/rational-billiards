/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Real

/-!
# From tested parameters to simultaneous parameters

The paper's Proposition 6.1 passes from a bound on the exceptional set for every *measurably
chosen* ("tested") parameter to a bound which is *simultaneous* in all parameters.  This file
proves the underlying measure-theoretic principle, `simultaneous_of_tested`, and its
specialisation `simultaneous_of_tested_Icc` to Lebesgue measure on `[-1, 1]`.

The idea, following the paper: take a countable dense family `p 0, p 1, …` of parameters.  At a
fixed point `z` the exceptional length `τ {s | h z s p < thr}` is lower semicontinuous in the
parameter `p`, by the strict inequality (`measure_setOf_lt_le_iSup_of_tendsto`), so its supremum
over all parameters equals the supremum over the dense family.  For a finite initial list
`p 0, …, p n` the maximising index, with ties decided in order, is a measurable choice
(`runArg`), so the tested bound applies to it and, by Tonelli, bounds the integral of the running
maximum, uniformly in `n`.  Monotone convergence and Markov's inequality give the simultaneous
bound.
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal

namespace RationalBilliards

/-! ### Lower semicontinuity of the measure of a strict sublevel set -/

/-- **Lower semicontinuity in the parameter.**  If `f s` is continuous in the parameter for every
`s` and `u j → q`, then the measure of `{s | f s q < thr}` is at most the supremum of the measures
of `{s | f s (u j) < thr}`.  No measurability is needed. -/
theorem measure_setOf_lt_le_iSup_of_tendsto {T V : Type*} [MeasurableSpace T]
    [TopologicalSpace V] (τ : Measure T) (f : T → V → ℝ) (hf : ∀ s, Continuous (f s)) (thr : ℝ)
    {u : ℕ → V} {q : V} (hu : Tendsto u atTop (𝓝 q)) :
    τ {s | f s q < thr} ≤ ⨆ j, τ {s | f s (u j) < thr} := by
  have hsub : {s | f s q < thr} ⊆ ⋃ J : ℕ, ⋂ j, ⋂ (_ : J ≤ j), {s | f s (u j) < thr} := by
    intro s hs
    have hs' : f s q < thr := hs
    have hev : ∀ᶠ j in atTop, f s (u j) < thr :=
      (((hf s).tendsto q).comp hu).eventually_lt_const hs'
    obtain ⟨J, hJ⟩ := eventually_atTop.1 hev
    exact mem_iUnion.2 ⟨J, mem_iInter₂.2 fun j hj => hJ j hj⟩
  have hmono : Monotone fun J : ℕ => ⋂ j, ⋂ (_ : J ≤ j), {s | f s (u j) < thr} := by
    intro J J' hJJ' s hs
    exact mem_iInter₂.2 fun j hj => mem_iInter₂.1 hs j (hJJ'.trans hj)
  calc τ {s | f s q < thr}
      ≤ τ (⋃ J : ℕ, ⋂ j, ⋂ (_ : J ≤ j), {s | f s (u j) < thr}) := measure_mono hsub
    _ = ⨆ J : ℕ, τ (⋂ j, ⋂ (_ : J ≤ j), {s | f s (u j) < thr}) := hmono.measure_iUnion
    _ ≤ ⨆ j, τ {s | f s (u j) < thr} :=
        iSup_mono fun J => measure_mono (iInter₂_subset J le_rfl)

/-! ### Running maximum and measurable argmax of a sequence of functions -/

section Argmax

variable {Z : Type*}

/-- The running maximum `max (g 0) … (g n)` of a sequence of `ℝ≥0∞`-valued functions. -/
private def runMax (g : ℕ → Z → ℝ≥0∞) : ℕ → Z → ℝ≥0∞
  | 0 => g 0
  | n + 1 => fun z => max (runMax g n z) (g (n + 1) z)

/-- The least index `i ≤ n` at which `g i z` equals the running maximum `runMax g n z`
(ties are decided in order). -/
private noncomputable def runArg (g : ℕ → Z → ℝ≥0∞) : ℕ → Z → ℕ
  | 0 => fun _ => 0
  | n + 1 => fun z => if runMax g n z < g (n + 1) z then n + 1 else runArg g n z

private theorem runArg_spec (g : ℕ → Z → ℝ≥0∞) (n : ℕ) (z : Z) :
    g (runArg g n z) z = runMax g n z := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [runArg, runMax]
    split_ifs with hlt
    · exact (max_eq_right hlt.le).symm
    · rw [ih]
      exact (max_eq_left (not_lt.1 hlt)).symm

private theorem measurable_runMax [MeasurableSpace Z] {g : ℕ → Z → ℝ≥0∞}
    (hg : ∀ i, Measurable (g i)) (n : ℕ) : Measurable (runMax g n) := by
  induction n with
  | zero => exact hg 0
  | succ n ih => exact ih.max (hg (n + 1))

private theorem measurable_runArg [MeasurableSpace Z] {g : ℕ → Z → ℝ≥0∞}
    (hg : ∀ i, Measurable (g i)) (n : ℕ) : Measurable (runArg g n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    exact Measurable.ite (measurableSet_lt (measurable_runMax hg n) (hg (n + 1)))
      measurable_const ih

private theorem monotone_runMax (g : ℕ → Z → ℝ≥0∞) : Monotone (runMax g) :=
  monotone_nat_of_le_succ fun _ _ => le_max_left _ _

private theorem le_runMax (g : ℕ → Z → ℝ≥0∞) (i : ℕ) (z : Z) : g i z ≤ runMax g i z := by
  cases i with
  | zero => exact le_rfl
  | succ n => exact le_max_right _ _

private theorem iSup_runMax (g : ℕ → Z → ℝ≥0∞) (z : Z) :
    ⨆ n, runMax g n z = ⨆ i, g i z := by
  refine le_antisymm (iSup_le fun n => ?_) (iSup_mono fun i => le_runMax g i z)
  rw [← runArg_spec g n z]
  exact le_iSup (fun i => g i z) _

end Argmax

/-! ### The simultaneity principle -/

/-- **Simultaneity principle.**  `h z s p` is a real quantity depending on a point `z`, a
parameter `s ∈ T` (with an s-finite measure `τ`) and a parameter `p` in a separable metric space
`V`, restricted to a set `S`; it is jointly measurable in `(z, s)` for each `p` and continuous in
`p`.  If for every measurable choice `Θ : Z → V` with values in `S` the set
`{(z, s) | h z s (Θ z) < thr}` has `(ν ⊗ τ)`-measure at most `δ`, then for every `η > 0` the set
of `z` for which SOME `p ∈ S` has `τ {s | h z s p < thr} > η` has `ν`-measure at most `δ / η`.

The conclusion is phrased with a measurable superset `B`, since the set of `z` in question is not
obviously measurable. -/
theorem simultaneous_of_tested {Z T V : Type*} [MeasurableSpace Z] [MeasurableSpace T]
    [MetricSpace V] [MeasurableSpace V] [BorelSpace V] [SecondCountableTopology V]
    (ν : Measure Z) [SFinite ν] (τ : Measure T) [SFinite τ]
    (S : Set V) (hS : S.Nonempty)
    (h : Z → T → V → ℝ) (hmeas : ∀ p : V, Measurable fun q : Z × T => h q.1 q.2 p)
    (hcont : ∀ z s, Continuous (h z s)) (thr : ℝ) (δ : ℝ≥0∞)
    (htest : ∀ Θ : Z → V, Measurable Θ → (∀ z, Θ z ∈ S) →
      (ν.prod τ) {q : Z × T | h q.1 q.2 (Θ q.1) < thr} ≤ δ)
    (η : ℝ≥0∞) (hη : η ≠ 0) :
    ∃ B : Set Z, MeasurableSet B ∧ ν B ≤ δ / η ∧
      ∀ z, (∃ p ∈ S, η < τ {s | h z s p < thr}) → z ∈ B := by
  classical
  have hSne : Nonempty S := hS.to_subtype
  -- a sequence with values in `S`, dense in `S`
  let p : ℕ → V := fun i => (TopologicalSpace.denseSeq S i : V)
  have hpS : ∀ i, p i ∈ S := fun i => (TopologicalSpace.denseSeq S i).2
  have hdense : ∀ q ∈ S, ∃ u : ℕ → ℕ, Tendsto (fun j => p (u j)) atTop (𝓝 q) := by
    intro q hq
    have hcl : (⟨q, hq⟩ : S) ∈ closure (range (TopologicalSpace.denseSeq S)) :=
      TopologicalSpace.denseRange_denseSeq S ⟨q, hq⟩
    obtain ⟨x, hx, hxlim⟩ := mem_closure_iff_seq_limit.1 hcl
    choose u hu using hx
    refine ⟨u, ?_⟩
    have hlim := (continuous_subtypeVal.tendsto (⟨q, hq⟩ : S)).comp hxlim
    refine hlim.congr fun j => ?_
    simp only [Function.comp_apply, p, hu j]
  -- the exceptional sets and their section measures along the dense sequence
  let A : V → Set (Z × T) := fun v => {q | h q.1 q.2 v < thr}
  have hA : ∀ v, MeasurableSet (A v) := fun v => measurableSet_lt (hmeas v) measurable_const
  let g : ℕ → Z → ℝ≥0∞ := fun i z => τ (Prod.mk z ⁻¹' A (p i))
  have hg : ∀ i, Measurable (g i) := fun i => measurable_measure_prodMk_left (hA (p i))
  -- the tested bound for the measurable argmax over a finite initial list
  have hint : ∀ n, ∫⁻ z, runMax g n z ∂ν ≤ δ := by
    intro n
    let Θ : Z → V := fun z => p (runArg g n z)
    have hΘ : Measurable Θ := (measurable_from_nat (f := p)).comp (measurable_runArg hg n)
    have hset : MeasurableSet {q : Z × T | h q.1 q.2 (Θ q.1) < thr} := by
      have heq : {q : Z × T | h q.1 q.2 (Θ q.1) < thr} =
          ⋃ i, ((fun q : Z × T => runArg g n q.1) ⁻¹' {i} ∩ A (p i)) := by
        ext q
        constructor
        · intro hq
          exact mem_iUnion.2 ⟨runArg g n q.1, rfl, hq⟩
        · intro hq
          obtain ⟨i, hi, hq'⟩ := mem_iUnion.1 hq
          have hi' : runArg g n q.1 = i := hi
          have hq'' : h q.1 q.2 (p i) < thr := hq'
          change h q.1 q.2 (p (runArg g n q.1)) < thr
          rw [hi']
          exact hq''
      rw [heq]
      exact MeasurableSet.iUnion fun i =>
        (((measurable_runArg hg n).comp measurable_fst) (measurableSet_singleton i)).inter
          (hA (p i))
    have hle := htest Θ hΘ (fun z => hpS _)
    rw [Measure.prod_apply hset] at hle
    refine le_of_eq_of_le (lintegral_congr fun z => ?_) hle
    exact (runArg_spec g n z).symm
  -- monotone convergence
  have hintG : ∫⁻ z, ⨆ i, g i z ∂ν ≤ δ := by
    have h1 : ∫⁻ z, ⨆ i, g i z ∂ν = ∫⁻ z, ⨆ n, runMax g n z ∂ν :=
      lintegral_congr fun z => (iSup_runMax g z).symm
    rw [h1, lintegral_iSup (measurable_runMax hg) (monotone_runMax g)]
    exact iSup_le hint
  have hGmeas : Measurable fun z => ⨆ i, g i z := Measurable.iSup hg
  -- Markov's inequality
  refine ⟨{z | η < ⨆ i, g i z}, measurableSet_lt measurable_const hGmeas, ?_, ?_⟩
  · by_cases hη' : η = ∞
    · have hempty : {z | η < ⨆ i, g i z} = ∅ := by
        ext z
        simp [hη']
      rw [hempty, measure_empty]
      exact zero_le
    · calc ν {z | η < ⨆ i, g i z}
          ≤ ν {z | η ≤ ⨆ i, g i z} :=
            measure_mono fun z (hz : η < ⨆ i, g i z) => (le_of_lt hz : η ≤ ⨆ i, g i z)
        _ ≤ (∫⁻ z, ⨆ i, g i z ∂ν) / η := meas_ge_le_lintegral_div hGmeas.aemeasurable hη hη'
        _ ≤ δ / η := ENNReal.div_le_div_right hintG η
  · rintro z ⟨q, hq, hlt⟩
    obtain ⟨u, hu⟩ := hdense q hq
    have hle : τ {s | h z s q < thr} ≤ ⨆ i, g i z :=
      (measure_setOf_lt_le_iSup_of_tendsto τ (h z) (hcont z) thr hu).trans
        (iSup_le fun j => le_iSup (fun i => g i z) (u j))
    exact lt_of_lt_of_le hlt hle

/-- Version of `simultaneous_of_tested` with `τ = volume.restrict (Set.Icc (-1) 1)` on `ℝ`, a
probability measure `ν`, and real-valued bounds. -/
theorem simultaneous_of_tested_Icc {Z V : Type*} [MeasurableSpace Z]
    [MetricSpace V] [MeasurableSpace V] [BorelSpace V] [SecondCountableTopology V]
    (ν : Measure Z) [IsProbabilityMeasure ν] (S : Set V) (hS : S.Nonempty)
    (h : Z → ℝ → V → ℝ) (hmeas : ∀ p : V, Measurable fun q : Z × ℝ => h q.1 q.2 p)
    (hcont : ∀ z s, Continuous (h z s)) (thr : ℝ) {δ η : ℝ} (hδ : 0 ≤ δ) (hη : 0 < η)
    (htest : ∀ Θ : Z → V, Measurable Θ → (∀ z, Θ z ∈ S) →
      (ν.prod (volume.restrict (Set.Icc (-1 : ℝ) 1))).real
        {q : Z × ℝ | h q.1 q.2 (Θ q.1) < thr} ≤ δ) :
    ∃ B : Set Z, MeasurableSet B ∧ ν.real B ≤ δ / η ∧
      ∀ z, (∃ p ∈ S, η < (volume {s : ℝ | s ∈ Set.Icc (-1 : ℝ) 1 ∧ h z s p < thr}).toReal) →
        z ∈ B := by
  obtain ⟨B, hB, hνB, hBz⟩ := simultaneous_of_tested ν (volume.restrict (Set.Icc (-1 : ℝ) 1))
    S hS h hmeas hcont thr (ENNReal.ofReal δ)
    (fun Θ hΘ hΘS => (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) hδ).2
      (htest Θ hΘ hΘS))
    (ENNReal.ofReal η) (by simpa using hη)
  refine ⟨B, hB, ?_, ?_⟩
  · rw [← ENNReal.ofReal_div_of_pos hη] at hνB
    exact ENNReal.toReal_le_of_le_ofReal (div_nonneg hδ hη.le) hνB
  · rintro z ⟨p, hp, hlt⟩
    refine hBz z ⟨p, hp, ?_⟩
    have heq : (volume.restrict (Set.Icc (-1 : ℝ) 1)) {s | h z s p < thr} =
        volume {s : ℝ | s ∈ Set.Icc (-1 : ℝ) 1 ∧ h z s p < thr} := by
      rw [Measure.restrict_apply' measurableSet_Icc]
      congr 1
      ext s
      exact and_comm
    rw [heq]
    refine (ENNReal.ofReal_lt_iff_lt_toReal hη.le ?_).2 hlt
    rw [← heq]
    exact measure_ne_top _ _

end RationalBilliards
