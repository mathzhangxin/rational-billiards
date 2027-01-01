/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec04_Walks.WalkShear

/-!
# Identification on the Grassmannian: a Mautner-type lemma and mean increments of cocycles

This file collects three self-contained facts used in the step "identification on the
Grassmannian" of the proof of the growth lemma.

* `ae_eq_comp_of_expanding` (a Mautner-type lemma): if a finite Borel measure `ν` on a metric
  space is invariant under maps `u s` (`s ∈ ℝ`) and under a map `a` which expands the parameter,
  `a ∘ u s = u (θ s) ∘ a` with `θ > 1`, then a bounded measurable function which is
  `a`-invariant mod `ν` is `u s`-invariant mod `ν`.  The idea: `g s = ∫ |H ∘ u s - H| dν`
  satisfies `g (θ s) = g s` and `g s → 0` as `s → 0` (approximate `H` in `L¹` by a bounded
  continuous function), so `g s = g (θ⁻ⁿ s) → 0`.
* `integral_integral_odd_eq_zero`: the mean of a cocycle `c s z` which is odd along a
  measure-preserving flow (`c (-s) (u s z) = -c s z`) against a symmetric measure in `s`
  vanishes.
* `integral_eq_of_tendsto_birkhoff`: the mean of the one-step increment of an additive cocycle
  over a measure-preserving map equals its almost sure growth rate (the mean of `c n / n` does
  not depend on `n`, and tends to the growth rate by dominated convergence).

They are combined in `integral_step_cocycle_eq`: under a probability measure invariant under
`u_t` and `a_1`, the mean increment of an additive cocycle along one step `a_1 u_s` of the
bounded walk (`s` uniform on `[-2, 2]`) equals the growth rate of the cocycle along `a_n`.
-/

open MeasureTheory Filter Topology
open scoped ENNReal MatrixGroups BoundedContinuousFunction

namespace RationalBilliards

/-- a bounded measurable real function is integrable for a finite measure -/
private lemma integrable_of_abs_le {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsFiniteMeasure μ] {f : α → ℝ} (hf : Measurable f) {b : ℝ} (hb : ∀ x, |f x| ≤ b) :
    Integrable f μ :=
  Integrable.of_bound hf.aestronglyMeasurable b (ae_of_all _ fun x => by
    rw [Real.norm_eq_abs]; exact hb x)

/-- change of variables under a measure-preserving map, for measurable integrands -/
private lemma integral_comp_of_measurePreserving {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {φ : α → α} (hφ : MeasurePreserving φ μ μ) {f : α → ℝ} (hf : Measurable f) :
    ∫ x, f (φ x) ∂μ = ∫ x, f x ∂μ := by
  have h := integral_map (μ := μ) hφ.measurable.aemeasurable (f := f) hf.aestronglyMeasurable
  rw [hφ.map_eq] at h
  exact h.symm

/-! ### A Mautner-type lemma -/

section Mautner

variable {Z : Type*} [MetricSpace Z] [MeasurableSpace Z] [BorelSpace Z]

/-- `∫ |h ∘ u s - h| dν → 0` as `s → 0` for bounded continuous `h` -/
private lemma tendsto_integral_abs_comp_sub (ν : Measure Z) [IsFiniteMeasure ν] (u : ℝ → Z → Z)
    (hu0 : ∀ z, u 0 z = z) (hu_cont : ∀ z, ContinuousAt (fun s => u s z) 0)
    (hu_meas : ∀ s, Measurable (u s)) (h : Z →ᵇ ℝ) :
    Tendsto (fun s => ∫ z, |h (u s z) - h z| ∂ν) (𝓝 0) (𝓝 0) := by
  have hmeas : Measurable h := h.continuous.measurable
  have key := tendsto_integral_filter_of_dominated_convergence (μ := ν) (l := 𝓝 (0 : ℝ))
    (F := fun s z => |h (u s z) - h z|) (f := fun _ => (0 : ℝ)) (fun _ => 2 * ‖h‖)
    (Eventually.of_forall fun s =>
      (continuous_abs.measurable.comp ((hmeas.comp (hu_meas s)).sub hmeas)).aestronglyMeasurable)
    (Eventually.of_forall fun s => ae_of_all _ fun z => by
      rw [Real.norm_eq_abs, abs_abs]
      have h1 := h.norm_coe_le_norm (u s z)
      have h2 := h.norm_coe_le_norm z
      rw [Real.norm_eq_abs] at h1 h2
      calc |h (u s z) - h z| ≤ |h (u s z)| + |h z| := abs_sub _ _
        _ ≤ 2 * ‖h‖ := by linarith)
    (integrable_const _)
    (ae_of_all _ fun z => by
      have hc : ContinuousAt (fun s => h (u s z)) 0 :=
        ContinuousAt.comp (g := h) h.continuous.continuousAt (hu_cont z)
      have ht : Tendsto (fun s => h (u s z)) (𝓝 0) (𝓝 (h z)) := by
        have := hc.tendsto
        simpa only [hu0] using this
      have ht2 := (ht.sub_const (h z)).abs
      simpa using ht2)
  simpa using key

/-- **A Mautner-type lemma.**  Let `ν` be a finite Borel measure on a metric space, invariant
under a one-parameter family of maps `u s` (continuous in `s` at `0` pointwise, `u 0 = id`) and
under a map `a` with `a ∘ u s = u (θ s) ∘ a`, `θ > 1`.  Then every bounded measurable function
that is `a`-invariant mod `ν` is `u s`-invariant mod `ν` for all `s`. -/
theorem ae_eq_comp_of_expanding
    (ν : Measure Z) [IsFiniteMeasure ν] (u : ℝ → Z → Z) (hu0 : ∀ z, u 0 z = z)
    (hu_cont : ∀ z, ContinuousAt (fun s => u s z) 0) (hu_meas : ∀ s, Measurable (u s))
    (hu_pres : ∀ s, MeasurePreserving (u s) ν ν) (a : Z → Z) (ha : MeasurePreserving a ν ν)
    {θ : ℝ} (hθ : 1 < θ) (hcomm : ∀ s z, a (u s z) = u (θ * s) (a z))
    (H : Z → ℝ) (hH : Measurable H) {b : ℝ} (hb : ∀ z, |H z| ≤ b) (hinv : H ∘ a =ᵐ[ν] H) :
    ∀ s, H ∘ u s =ᵐ[ν] H := by
  set g : ℝ → ℝ := fun s => ∫ z, |H (u s z) - H z| ∂ν with hg
  have hθ0 : 0 < θ := by linarith
  have hHint : Integrable H ν := integrable_of_abs_le ν hH hb
  -- measurability and integrability of the integrands
  have hm : ∀ s, Measurable fun z => |H (u s z) - H z| := fun s =>
    continuous_abs.measurable.comp ((hH.comp (hu_meas s)).sub hH)
  have hi : ∀ s, Integrable (fun z => |H (u s z) - H z|) ν := fun s =>
    integrable_of_abs_le ν (hm s) (b := 2 * b) fun z => by
      rw [abs_abs]
      calc |H (u s z) - H z| ≤ |H (u s z)| + |H z| := abs_sub _ _
        _ ≤ 2 * b := by linarith [hb (u s z), hb z]
  -- (i) `g (θ s) = g s`
  have hscale : ∀ s, g (θ * s) = g s := by
    intro s
    have h1 : (fun z => H (u s z)) =ᵐ[ν] fun z => H (u (θ * s) (a z)) := by
      have h := (hu_pres s).quasiMeasurePreserving.ae_eq_comp hinv
      filter_upwards [h] with z hz
      simp only [Function.comp_apply] at hz
      rw [← hz, hcomm]
    have h2 : g s = ∫ z, |H (u (θ * s) (a z)) - H (a z)| ∂ν := by
      apply integral_congr_ae
      filter_upwards [h1, hinv] with z hz1 hz2
      simp only [Function.comp_apply] at hz2
      simp only [hz1, hz2]
    rw [h2]
    exact (integral_comp_of_measurePreserving ha (hm (θ * s))).symm
  -- (ii) `g` is eventually small near `0`
  have hsmall : ∀ ε : ℝ, 0 < ε → ∀ᶠ s in 𝓝 (0 : ℝ), g s < ε := by
    intro ε hε
    obtain ⟨h, hh, hhint⟩ := hHint.exists_boundedContinuous_integral_sub_le
      (show (0 : ℝ) < ε / 4 by positivity)
    simp only [Real.norm_eq_abs] at hh
    have hhm : Measurable h := h.continuous.measurable
    have ht := tendsto_integral_abs_comp_sub ν u hu0 hu_cont hu_meas h
    have hev : ∀ᶠ s in 𝓝 (0 : ℝ), ∫ z, |h (u s z) - h z| ∂ν < ε / 4 :=
      ht.eventually (gt_mem_nhds (by positivity))
    filter_upwards [hev] with s hs
    have hd : Measurable fun z => |H z - h z| := continuous_abs.measurable.comp (hH.sub hhm)
    have hdi : Integrable (fun z => |H z - h z|) ν := (hHint.sub hhint).abs
    have hdi' : Integrable (fun z => |H (u s z) - h (u s z)|) ν :=
      (hu_pres s).integrable_comp_of_integrable hdi
    have hci : Integrable (fun z => |h (u s z) - h z|) ν :=
      ((hu_pres s).integrable_comp_of_integrable hhint |>.sub hhint).abs
    have hEq : ∫ z, |H (u s z) - h (u s z)| ∂ν = ∫ z, |H z - h z| ∂ν :=
      integral_comp_of_measurePreserving (hu_pres s) hd
    have hle : g s ≤ ∫ z, (|H (u s z) - h (u s z)| + |h (u s z) - h z| + |H z - h z|) ∂ν := by
      have hsum : Integrable (fun z => |H (u s z) - h (u s z)| + |h (u s z) - h z|) ν :=
        hdi'.add hci
      refine integral_mono (hi s) (hsum.add hdi) fun z => ?_
      have e : H (u s z) - H z =
          (H (u s z) - h (u s z)) + (h (u s z) - h z) + -(H z - h z) := by ring
      show |H (u s z) - H z| ≤ _
      rw [e]
      calc |(H (u s z) - h (u s z)) + (h (u s z) - h z) + -(H z - h z)|
          ≤ |(H (u s z) - h (u s z)) + (h (u s z) - h z)| + |-(H z - h z)| := abs_add_le _ _
        _ ≤ |H (u s z) - h (u s z)| + |h (u s z) - h z| + |H z - h z| := by
          rw [abs_neg]
          gcongr
          exact abs_add_le _ _
    have hsum : Integrable (fun z => |H (u s z) - h (u s z)| + |h (u s z) - h z|) ν :=
      hdi'.add hci
    rw [integral_add hsum hdi, integral_add hdi' hci, hEq] at hle
    linarith
  -- (iii) `g s = g (θ⁻ⁿ s)`, and `θ⁻ⁿ s → 0`
  intro s
  have hiter : ∀ n : ℕ, g (θ⁻¹ ^ n * s) = g s := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [← ih, ← hscale (θ⁻¹ ^ (n + 1) * s)]
      congr 1
      rw [pow_succ]
      field_simp
  have hlim : Tendsto (fun n : ℕ => θ⁻¹ ^ n * s) atTop (𝓝 0) := by
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.2 hθ0.le)
      (inv_lt_one_of_one_lt₀ hθ)).mul_const s
    simpa using this
  have hg0 : 0 ≤ g s := integral_nonneg fun z => abs_nonneg _
  have hgs : g s = 0 := by
    refine le_antisymm (le_of_forall_pos_lt_add fun ε hε => ?_) hg0
    obtain ⟨n, hn⟩ := (hlim.eventually (hsmall ε hε)).exists
    rw [hiter n] at hn
    linarith
  have hz := (integral_eq_zero_iff_of_nonneg (fun z => abs_nonneg _) (hi s)).1 hgs
  filter_upwards [hz] with z hz
  simp only [Pi.zero_apply, abs_eq_zero] at hz
  simp only [Function.comp_apply]
  linarith

end Mautner

/-! ### Mean increments of cocycles -/

-- the joint measurability `hu_meas` of the flow is not needed for the proof
set_option linter.unusedVariables false in
/-- the mean of an odd cocycle along a measure-preserving flow, against a symmetric measure in
the time parameter, vanishes -/
theorem integral_integral_odd_eq_zero {Z : Type*} [MeasurableSpace Z] (ν : Measure Z)
    [IsFiniteMeasure ν] (σ : Measure ℝ) [IsFiniteMeasure σ] (hσ : σ.map Neg.neg = σ)
    (u : ℝ → Z → Z) (hu_meas : Measurable fun p : ℝ × Z => u p.1 p.2)
    (hu_pres : ∀ s, MeasurePreserving (u s) ν ν)
    (c : ℝ → Z → ℝ) (hc_meas : Measurable fun p : ℝ × Z => c p.1 p.2) {b : ℝ}
    (hb : ∀ s z, |c s z| ≤ b) (hodd : ∀ s z, c (-s) (u s z) = -c s z) :
    ∫ z, ∫ s, c s z ∂σ ∂ν = 0 := by
  have hint : Integrable (Function.uncurry c) (σ.prod ν) :=
    integrable_of_abs_le _ hc_meas fun p => hb p.1 p.2
  have hswap : ∫ z, ∫ s, c s z ∂σ ∂ν = ∫ s, ∫ z, c s z ∂ν ∂σ := (integral_integral_swap hint).symm
  set φ : ℝ → ℝ := fun s => ∫ z, c s z ∂ν with hφ
  have hφodd : ∀ s, φ (-s) = -φ s := by
    intro s
    have hm : Measurable fun z => c (-s) z := hc_meas.comp measurable_prodMk_left
    have h := integral_comp_of_measurePreserving (hu_pres s) hm
    simp only [hodd, integral_neg] at h
    exact h.symm
  have hneg : ∫ s, φ s ∂σ = ∫ s, φ (-s) ∂σ := by
    have h : ∫ y, φ y ∂(σ.map Neg.neg) = ∫ x, φ (-x) ∂σ :=
      (MeasurableEquiv.neg ℝ).measurableEmbedding.integral_map (μ := σ) φ
    rw [hσ] at h
    exact h
  rw [hswap]
  have h2 : ∫ s, φ s ∂σ = -∫ s, φ s ∂σ := by
    conv_lhs => rw [hneg]
    simp only [hφodd, integral_neg]
  linarith

/-- the mean one-step increment of an additive cocycle over a measure-preserving map equals its
almost sure growth rate -/
theorem integral_eq_of_tendsto_birkhoff {Z : Type*} [MeasurableSpace Z] (ν : Measure Z)
    [IsProbabilityMeasure ν] (a : Z → Z) (ha : MeasurePreserving a ν ν)
    (c : ℕ → Z → ℝ) (hc_meas : ∀ n, Measurable (c n)) {b : ℝ} (hb : ∀ z, |c 1 z| ≤ b)
    (hc0 : ∀ z, c 0 z = 0) (hadd : ∀ n z, c (n + 1) z = c n z + c 1 (a^[n] z)) {Λ : ℝ}
    (hrate : ∀ᵐ z ∂ν, Tendsto (fun n : ℕ => c n z / n) atTop (𝓝 Λ)) :
    ∫ z, c 1 z ∂ν = Λ := by
  -- `|c n| ≤ n b`
  have hbound : ∀ (n : ℕ) (z : Z), |c n z| ≤ n * b := by
    intro n
    induction n with
    | zero => intro z; simp [hc0]
    | succ n ih =>
      intro z
      rw [hadd, Nat.cast_succ, add_mul, one_mul]
      exact (abs_add_le _ _).trans (add_le_add (ih z) (hb _))
  have hcint : ∀ n, Integrable (c n) ν := fun n => integrable_of_abs_le ν (hc_meas n) (hbound n)
  -- `∫ c n = n ∫ c 1`
  have hsum : ∀ n : ℕ, ∫ z, c n z ∂ν = n * ∫ z, c 1 z ∂ν := by
    intro n
    induction n with
    | zero => simp only [hc0, integral_zero, Nat.cast_zero, zero_mul]
    | succ n ih =>
      have h1 : ∫ z, c 1 (a^[n] z) ∂ν = ∫ z, c 1 z ∂ν :=
        integral_comp_of_measurePreserving (ha.iterate n) (hc_meas 1)
      have hi1 : Integrable (fun z => c 1 (a^[n] z)) ν :=
        (ha.iterate n).integrable_comp_of_integrable (hcint 1)
      rw [integral_congr_ae (ae_of_all ν (hadd n)), integral_add (hcint n) hi1, ih, h1,
        Nat.cast_succ]
      ring
  -- dominated convergence for `c n / n`
  have hlim : Tendsto (fun n : ℕ => ∫ z, c n z / n ∂ν) atTop (𝓝 (∫ _, Λ ∂ν)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => |b|)
      (fun n => ((hc_meas n).div_const _).aestronglyMeasurable) (integrable_const _)
      (fun n => ae_of_all _ fun z => ?_) hrate
    rw [Real.norm_eq_abs, abs_div, Nat.abs_cast]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · have hn' : (0 : ℝ) < n := by exact_mod_cast hn
      rw [div_le_iff₀ hn', mul_comm]
      exact (hbound n z).trans (mul_le_mul_of_nonneg_left (le_abs_self b) hn'.le)
  have hconst : (fun n : ℕ => ∫ z, c n z / n ∂ν) =ᶠ[atTop] fun _ => ∫ z, c 1 z ∂ν := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn' : (n : ℝ) ≠ 0 := by positivity
    rw [integral_div, hsum n]
    field_simp
  have h := tendsto_nhds_unique (tendsto_const_nhds.congr' hconst.symm) hlim
  simpa using h

/-! ### The mean increment of the bounded walk -/

/-- `unifStep` is symmetric. -/
lemma map_neg_unifStep : unifStep.map Neg.neg = unifStep := by
  have hpre : (Neg.neg : ℝ → ℝ) ⁻¹' Set.Icc (-2 : ℝ) 2 = Set.Icc (-2 : ℝ) 2 := by
    ext x
    simp only [Set.mem_preimage, Set.mem_Icc]
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  have h := Measure.restrict_map (μ := (volume : Measure ℝ)) measurable_neg
    (measurableSet_Icc (a := (-2 : ℝ)) (b := 2))
  rw [hpre, Measure.map_neg_eq_self (volume : Measure ℝ)] at h
  rw [unifStep, Measure.map_smul _ measurable_neg.aemeasurable, ← h]

/-- **The mean increment of the bounded walk under a `U`- and `a_1`-invariant measure.**
`c` is an additive cocycle over an `SL(2, ℝ)`-action (in the application: the logarithmic
volume of a transported plane). -/
theorem integral_step_cocycle_eq {Z : Type*} [MeasurableSpace Z] [MulAction SL(2, ℝ) Z]
    (hmeas : ∀ g : SL(2, ℝ), Measurable fun z : Z => g • z)
    (hmeas_u : Measurable fun p : ℝ × Z => SL2.uSL p.1 • p.2)
    (ν : Measure Z) [IsProbabilityMeasure ν]
    (hν_u : ∀ t : ℝ, ν.map (fun z => SL2.uSL t • z) = ν)
    (hν_a : ν.map (fun z => SL2.aSL 1 • z) = ν)
    (c : SL(2, ℝ) → Z → ℝ) (hc_mul : ∀ g h z, c (g * h) z = c g (h • z) + c h z)
    (hc_meas : ∀ g, Measurable (c g))
    (hc_meas_u : Measurable fun p : ℝ × Z => c (SL2.uSL p.1) p.2)
    {b : ℝ} (hb_u : ∀ s ∈ Set.Icc (-2 : ℝ) 2, ∀ z, |c (SL2.uSL s) z| ≤ b)
    (hb_a : ∀ z, |c (SL2.aSL 1) z| ≤ b) {Λ : ℝ}
    (hrate : ∀ᵐ z ∂ν, Tendsto (fun n : ℕ => c (SL2.aSL n) z / n) atTop (𝓝 Λ)) :
    ∫ z, ∫ s, c (SL2.aSL 1 * SL2.uSL s) z ∂unifStep ∂ν = Λ := by
  classical
  have hb0 : 0 ≤ b := by
    obtain ⟨z⟩ := ν.nonempty_of_neZero
    exact (abs_nonneg _).trans (hb_a z)
  have hc1 : ∀ z, c 1 z = 0 := by
    intro z
    have h := hc_mul 1 1 z
    rw [one_mul, one_smul] at h
    linarith
  have hu_pres : ∀ s, MeasurePreserving (fun z : Z => SL2.uSL s • z) ν ν := fun s =>
    ⟨hmeas _, hν_u s⟩
  have ha_pres : MeasurePreserving (fun z : Z => SL2.aSL 1 • z) ν ν := ⟨hmeas _, hν_a⟩
  -- the two parts of the increment
  set G1 : ℝ → Z → ℝ := fun s z => c (SL2.aSL 1) (SL2.uSL s • z) with hG1
  set G2 : ℝ → Z → ℝ := fun s z => if s ∈ Set.Icc (-2 : ℝ) 2 then c (SL2.uSL s) z else 0
    with hG2
  have hG1m : Measurable fun p : ℝ × Z => G1 p.1 p.2 := (hc_meas _).comp hmeas_u
  have hG2m : Measurable fun p : ℝ × Z => G2 p.1 p.2 :=
    Measurable.ite (measurable_fst measurableSet_Icc) hc_meas_u measurable_const
  have hG1b : ∀ s z, |G1 s z| ≤ b := fun s z => hb_a _
  have hG2b : ∀ s z, |G2 s z| ≤ b := by
    intro s z
    simp only [hG2]
    split_ifs with hs
    · exact hb_u s hs z
    · simpa using hb0
  have hG1i : Integrable (Function.uncurry G1) (unifStep.prod ν) :=
    integrable_of_abs_le _ hG1m fun p => hG1b p.1 p.2
  have hG2i : Integrable (Function.uncurry G2) (unifStep.prod ν) :=
    integrable_of_abs_le _ hG2m fun p => hG2b p.1 p.2
  -- decomposition of the inner integral
  have hsplit : ∀ z, ∫ s, c (SL2.aSL 1 * SL2.uSL s) z ∂unifStep =
      ∫ s, G1 s z ∂unifStep + ∫ s, G2 s z ∂unifStep := by
    intro z
    have h1 : Integrable (fun s => G1 s z) unifStep :=
      integrable_of_abs_le _ (hG1m.comp measurable_prodMk_right) fun s => hG1b s z
    have h2 : Integrable (fun s => G2 s z) unifStep :=
      integrable_of_abs_le _ (hG2m.comp measurable_prodMk_right) fun s => hG2b s z
    rw [← integral_add h1 h2]
    apply integral_congr_ae
    filter_upwards [ae_unifStep_mem] with s hs
    simp only [hG1, hG2, hs, ↓reduceIte, hc_mul]
  simp only [hsplit]
  have hF1 : Integrable (fun z => ∫ s, G1 s z ∂unifStep) ν := hG1i.integral_prod_right
  have hF2 : Integrable (fun z => ∫ s, G2 s z ∂unifStep) ν := hG2i.integral_prod_right
  rw [integral_add hF1 hF2]
  -- the first part: the mean increment along `a_1`
  have hfirst : ∫ z, ∫ s, G1 s z ∂unifStep ∂ν = Λ := by
    have hswap : ∫ z, ∫ s, G1 s z ∂unifStep ∂ν = ∫ s, ∫ z, G1 s z ∂ν ∂unifStep :=
      (integral_integral_swap hG1i).symm
    have hinner : ∀ s, ∫ z, G1 s z ∂ν = ∫ z, c (SL2.aSL 1) z ∂ν := fun s =>
      integral_comp_of_measurePreserving (hu_pres s) (hc_meas _)
    rw [hswap]
    simp only [hinner, integral_const, probReal_univ, one_smul]
    have hiter : ∀ (n : ℕ) (z : Z), (fun z : Z => SL2.aSL 1 • z)^[n] z = SL2.aSL n • z := by
      intro n z
      induction n with
      | zero => simp [SL2.aSL_zero]
      | succ n ih =>
        rw [Function.iterate_succ_apply', ih, ← mul_smul, SL2.aSL_mul, Nat.cast_succ,
          add_comm]
    have h := integral_eq_of_tendsto_birkhoff ν (fun z : Z => SL2.aSL 1 • z) ha_pres
      (fun n z => c (SL2.aSL n) z) (fun n => hc_meas _) (b := b)
      (fun z => by simpa using hb_a z) (fun z => by simp [SL2.aSL_zero, hc1])
      (fun n z => by
        rw [hiter, Nat.cast_succ, Nat.cast_one, add_comm (n : ℝ) 1, ← SL2.aSL_mul, hc_mul,
          add_comm])
      hrate
    simpa using h
  -- the second part vanishes by symmetry
  have hsecond : ∫ z, ∫ s, G2 s z ∂unifStep ∂ν = 0 := by
    refine integral_integral_odd_eq_zero ν unifStep map_neg_unifStep
      (fun s z => SL2.uSL s • z) hmeas_u hu_pres G2 hG2m hG2b fun s z => ?_
    have hmem : -s ∈ Set.Icc (-2 : ℝ) 2 ↔ s ∈ Set.Icc (-2 : ℝ) 2 := by
      simp only [Set.mem_Icc]
      constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
    simp only [hG2, hmem]
    split_ifs with hs
    · have h := hc_mul (SL2.uSL (-s)) (SL2.uSL s) z
      rw [SL2.uSL_mul, neg_add_cancel, SL2.uSL_zero, hc1] at h
      linarith
    · simp
  rw [hfirst, hsecond, add_zero]

end RationalBilliards
