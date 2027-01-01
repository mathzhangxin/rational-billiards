/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec12_Closing.OneBox

/-!
# Closing the induction

This file formalizes, in abstract form, the logic of Section 12 of the paper.

* `closing_induction` (Section 12.1): over the measure space of exceptional ergodic labels, the
  section hypothesis passes through the positive stages `ℓ = 0, …, n` (the discrete group and the
  mixed line being excluded almost everywhere, only the scalar line remains and it gives the next
  section hypothesis), then through the negative stages `k = n, …, 1` (the discrete group being
  excluded), and gives the final conclusion at almost every label.  The proof is two inductions
  on the stage, intersecting finitely many sets of full measure at each step.
* `integral_ge_of_box` (Section 12.2): the lower bound `c₀ * c ≤ ∫ f dρ` for one test function,
  from one box: `∫ f dρ = ∫ f ∘ a_j dρ_j ≥ ∫_{I₀} F_j dβ_j ≥ (c - ε) β_j(I₀) ≥ (c - ε) c₀` along
  the integers `j` with `β_j(I₀) ≥ c₀`.
* `smul_le_of_box`: hence `ρ` dominates `c₀ • μ`, when the leaf averages of every nonnegative
  compactly supported continuous `f` converge to `∫ f dμ` uniformly on `I₀` (Lemma 12.1).
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal

namespace RationalBilliards

/-! ### Section 12.1: the induction -/

/-- **Section 12.1, the induction.**  `Λ` is the space of exceptional ergodic labels with the
measure `P`.  `Sec ℓ η`: the section hypothesis at the positive stage `ℓ ≤ n`; `Neg k η`: the
section hypothesis at the negative stage `k ≤ n` (`Neg 0 η` is the final conclusion: flat volume
on the whole section).  The three types at a positive stage (`Disc`, `Scal`, `Mix`) and the two
types at a negative stage (`Disc'`, `Scal'`). -/
theorem closing_induction {Λ : Type*} [MeasurableSpace Λ] (P : Measure Λ) (n : ℕ)
    (Sec Disc Scal Mix Neg Disc' Scal' : ℕ → Λ → Prop) (SK : Λ → Prop)
    -- Lemma 7.8
    (h0 : ∀ᵐ η ∂P, Sec 0 η)
    -- Corollary 7.15 at the positive stages
    (htri : ∀ ℓ < n, ∀ᵐ η ∂P, Sec ℓ η → Disc ℓ η ∨ Scal ℓ η ∨ Mix ℓ η)
    -- Proposition 9.8 and Proposition 10.3: not on a set of labels of positive mass
    (hdisc : ∀ ℓ < n, ∀ᵐ η ∂P, Sec ℓ η → ¬ Disc ℓ η)
    (hmix : ∀ ℓ < n, ∀ᵐ η ∂P, Sec ℓ η → ¬ Mix ℓ η)
    -- Lemmas 7.16 and 7.14
    (hstep : ∀ ℓ < n, ∀ᵐ η ∂P, Sec ℓ η → Scal ℓ η → Sec (ℓ + 1) η)
    -- Proposition 11.1 and the passage to the negative stages
    (hrel : ∀ᵐ η ∂P, Sec n η → SK η)
    (hneg0 : ∀ᵐ η ∂P, Sec n η → SK η → Neg n η)
    -- the negative stages `k = n, …, 1`
    (hdi : ∀ k, 1 ≤ k → k ≤ n → ∀ᵐ η ∂P, Neg k η → Disc' k η ∨ Scal' k η)
    (hdisc' : ∀ k, 1 ≤ k → k ≤ n → ∀ᵐ η ∂P, Neg k η → ¬ Disc' k η)
    (hstep' : ∀ k, 1 ≤ k → k ≤ n → ∀ᵐ η ∂P, Neg k η → Scal' k η → Neg (k - 1) η) :
    ∀ᵐ η ∂P, Neg 0 η := by
  -- the positive stages
  have hpos : ∀ ℓ, ℓ ≤ n → ∀ᵐ η ∂P, Sec ℓ η := by
    intro ℓ
    induction ℓ with
    | zero => exact fun _ => h0
    | succ ℓ ih =>
      intro hℓ
      have hlt : ℓ < n := hℓ
      filter_upwards [ih hlt.le, htri ℓ hlt, hdisc ℓ hlt, hmix ℓ hlt, hstep ℓ hlt]
        with η h1 h2 h3 h4 h5
      rcases h2 h1 with hd | hs | hm
      · exact absurd hd (h3 h1)
      · exact h5 h1 hs
      · exact absurd hm (h4 h1)
  -- the negative stages, counted downwards from `n`
  have hneg : ∀ m, m ≤ n → ∀ᵐ η ∂P, Neg (n - m) η := by
    intro m
    induction m with
    | zero =>
      intro _
      filter_upwards [hpos n le_rfl, hrel, hneg0] with η h1 h2 h3
      exact h3 h1 (h2 h1)
    | succ m ih =>
      intro hm
      have h1k : 1 ≤ n - m := by omega
      have hkn : n - m ≤ n := Nat.sub_le n m
      have hk : n - (m + 1) = n - m - 1 := by omega
      filter_upwards [ih (Nat.le_of_succ_le hm), hdi (n - m) h1k hkn, hdisc' (n - m) h1k hkn,
        hstep' (n - m) h1k hkn] with η h1 h2 h3 h4
      rw [hk]
      rcases h2 h1 with hd | hs
      · exact absurd hd (h3 h1)
      · exact h4 h1 hs
  simpa using hneg n le_rfl

/-! ### Section 12.2: the conclusion from one box -/

/-- The lower bound for one test function: `ρj j` are the backward translates of `ρ`
(`ρ (f) = ρj j (f ∘ a j)`); on the box the measure `ρj j` dominates `∫ L_y dβ_j(y)` over the
transverse set `I₀` (in fact it equals it there); the leaf averages
`F j y = ∫ f (a j z) dL_y(z)` are eventually at least `c - ε` on `I₀`, for every `ε > 0`; and
`β j I₀ ≥ c₀` for arbitrarily large `j`.  Then `c₀ * c ≤ ∫ f dρ`. -/
theorem integral_ge_of_box {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (ρ : Measure X) (ρj : ℕ → Measure X) (a : ℕ → X → X) (ha : ∀ j, Measurable (a j))
    (hρ : ∀ j, (ρj j).map (a j) = ρ)
    (L : Y → Measure X) (β : ℕ → Measure Y) {I₀ : Set Y} (hI₀ : MeasurableSet I₀)
    (hbox : ∀ j, ∀ g : X → ℝ≥0∞, Measurable g →
      ∫⁻ y in I₀, ∫⁻ z, g z ∂(L y) ∂(β j) ≤ ∫⁻ z, g z ∂(ρj j))
    (f : X → ℝ≥0∞) (hf : Measurable f) {c c₀ : ℝ≥0∞}
    (hunif : ∀ ε > 0, ∀ᶠ j : ℕ in Filter.atTop, ∀ y ∈ I₀, c ≤ ∫⁻ z, f (a j z) ∂(L y) + ε)
    (hmass : ∃ᶠ j : ℕ in Filter.atTop, c₀ ≤ β j I₀) (hc : c ≠ ⊤) :
    c₀ * c ≤ ∫⁻ z, f z ∂ρ := by
  -- the bound with `c - ε` in place of `c`
  have key : ∀ ε > 0, c₀ * (c - ε) ≤ ∫⁻ z, f z ∂ρ := by
    intro ε hε
    obtain ⟨j, hj, hy⟩ := (hmass.and_eventually (hunif ε hε)).exists
    calc c₀ * (c - ε) ≤ β j I₀ * (c - ε) := by gcongr
      _ = ∫⁻ _ in I₀, (c - ε) ∂(β j) := by rw [setLIntegral_const, mul_comm]
      _ ≤ ∫⁻ y in I₀, ∫⁻ z, f (a j z) ∂(L y) ∂(β j) :=
        setLIntegral_mono' hI₀ fun y hyI => tsub_le_iff_right.2 (hy y hyI)
      _ ≤ ∫⁻ z, f (a j z) ∂(ρj j) := hbox j (fun z => f (a j z)) (hf.comp (ha j))
      _ = ∫⁻ z, f z ∂ρ := by rw [← hρ j, lintegral_map hf (ha j)]
  -- let `ε → 0`
  refine ENNReal.mul_le_of_forall_lt fun a' ha' b' hb' => ?_
  have hsub : c - (c - b') = b' := ENNReal.sub_sub_cancel hc hb'.le
  calc a' * b' ≤ c₀ * (c - (c - b')) := by rw [hsub]; gcongr
    _ ≤ ∫⁻ z, f z ∂ρ := key (c - b') (tsub_pos_of_lt hb')

/-- The hypothesis of `integral_ge_of_box` on the leaf averages, from the uniform convergence
of the real leaf averages `F j y = ∫ f (a j z) dL_y(z)` to `∫ f dμ` on `I₀`. -/
private lemma eventually_ofReal_le_of_tendstoUniformlyOn {X Y : Type*} [MeasurableSpace X]
    (a : ℕ → X → X) (L : Y → Measure X) {I₀ : Set Y} (f : X → ℝ) (hf0 : ∀ x, 0 ≤ f x) (c : ℝ)
    (hunif : TendstoUniformlyOn (fun (j : ℕ) y => ∫ z, f (a j z) ∂(L y)) (fun _ => c)
      Filter.atTop I₀) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∀ᶠ j : ℕ in Filter.atTop, ∀ y ∈ I₀,
      ENNReal.ofReal c ≤ ∫⁻ z, ENNReal.ofReal (f (a j z)) ∂(L y) + ε := by
  -- the real integral is at most the lower integral
  have hle : ∀ (j : ℕ) (y : Y),
      ENNReal.ofReal (∫ z, f (a j z) ∂(L y)) ≤ ∫⁻ z, ENNReal.ofReal (f (a j z)) ∂(L y) := by
    intro j y
    by_cases hint : Integrable (fun z => f (a j z)) (L y)
    · exact (ofReal_integral_eq_lintegral_ofReal hint
        (Eventually.of_forall fun z => hf0 (a j z))).le
    · rw [integral_undef hint, ENNReal.ofReal_zero]
      exact zero_le
  rcases eq_or_ne ε ⊤ with rfl | hεtop
  · exact Eventually.of_forall fun j y _ => by simp
  have hε' : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' hεtop
  filter_upwards [Metric.tendstoUniformlyOn_iff.1 hunif ε.toReal hε'] with j hj y hy
  have h1 : c ≤ (∫ z, f (a j z) ∂(L y)) + ε.toReal := by
    have := hj y hy
    rw [Real.dist_eq] at this
    linarith [(abs_lt.1 this).2]
  calc ENNReal.ofReal c ≤ ENNReal.ofReal ((∫ z, f (a j z) ∂(L y)) + ε.toReal) :=
        ENNReal.ofReal_le_ofReal h1
    _ ≤ ENNReal.ofReal (∫ z, f (a j z) ∂(L y)) + ENNReal.ofReal ε.toReal :=
        ENNReal.ofReal_add_le
    _ ≤ ∫⁻ z, ENNReal.ofReal (f (a j z)) ∂(L y) + ε := by
        rw [ENNReal.ofReal_toReal hεtop]
        gcongr
        exact hle j y

/-- **`ρ̄` dominates `c₀ μ`** (proof of Theorem 1.10).  `ρj j` are the backward translates of `ρ`,
which dominate `∫ L_y dβ_j(y)` over `I₀` on the box; `hunif` is Lemma 12.1 on `I₀`: the leaf
averages of every nonnegative compactly supported continuous function converge to its
`μ`-integral uniformly on `I₀`; and `β j I₀ ≥ c₀` for arbitrarily large `j`. -/
theorem smul_le_of_box {X Y : Type*} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
    [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y]
    (μ ρ : Measure X) [IsProbabilityMeasure μ] [IsFiniteMeasure ρ]
    (ρj : ℕ → Measure X) (a : ℕ → X → X) (ha : ∀ j, Measurable (a j))
    (hρ : ∀ j, (ρj j).map (a j) = ρ)
    (L : Y → Measure X) (β : ℕ → Measure Y) {I₀ : Set Y} (hI₀ : MeasurableSet I₀)
    (hbox : ∀ j, ∀ g : X → ℝ≥0∞, Measurable g →
      ∫⁻ y in I₀, ∫⁻ z, g z ∂(L y) ∂(β j) ≤ ∫⁻ z, g z ∂(ρj j))
    (hunif : ∀ f : X → ℝ, Continuous f → HasCompactSupport f → (∀ x, 0 ≤ f x) →
      TendstoUniformlyOn (fun (j : ℕ) y => ∫ z, f (a j z) ∂(L y)) (fun _ => ∫ x, f x ∂μ)
        Filter.atTop I₀)
    {c₀ : ℝ≥0∞} (hmass : ∃ᶠ j : ℕ in Filter.atTop, c₀ ≤ β j I₀) :
    c₀ • μ ≤ ρ := by
  -- the case of a finite constant
  have hfin : ∀ c : ℝ≥0∞, c ≠ ⊤ → c ≤ c₀ → c • μ ≤ ρ := by
    intro c hc hcc₀
    refine smul_le_of_forall_integral_le μ ρ c hc fun f hfc hfs hf0 => ?_
    have hfρ : Integrable f ρ := hfc.integrable_of_hasCompactSupport hfs
    have hb := integral_ge_of_box ρ ρj a ha hρ L β hI₀ hbox (fun x => ENNReal.ofReal (f x))
      (ENNReal.measurable_ofReal.comp hfc.measurable) (c := ENNReal.ofReal (∫ x, f x ∂μ))
      (c₀ := c)
      (fun ε hε => eventually_ofReal_le_of_tendstoUniformlyOn a L f hf0 _
        (hunif f hfc hfs hf0) hε)
      (hmass.mono fun j hj => hcc₀.trans hj) ENNReal.ofReal_ne_top
    rw [← ofReal_integral_eq_lintegral_ofReal hfρ (Eventually.of_forall hf0)] at hb
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hb
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (integral_nonneg hf0),
      ENNReal.toReal_ofReal (integral_nonneg hf0)] at h
  rcases eq_or_ne c₀ ⊤ with rfl | hc₀
  · -- an infinite constant is impossible, since `ρ` is finite
    exfalso
    have h := hfin (ρ univ + 1) (ENNReal.add_ne_top.2 ⟨measure_ne_top ρ univ, ENNReal.one_ne_top⟩)
      le_top univ
    rw [smul_apply, smul_eq_mul, (measure_univ : μ univ = 1), mul_one] at h
    exact (ENNReal.lt_add_right (measure_ne_top ρ univ) one_ne_zero).not_ge h
  · exact hfin c₀ hc₀ le_rfl

end RationalBilliards
