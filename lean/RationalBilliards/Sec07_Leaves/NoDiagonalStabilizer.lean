/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec05_Flags.RelativeCocycleOnStratum
import RationalBilliards.Sec07_Leaves.GenericSets

/-!
# Section 7 on the stratum: Lemma 7.3 (no diagonal stabilizer)

`StratumInputs.h73_of_inputs`: no label is invariant under `a_t R_w` with `t ≠ 0` (tex 2275–2278).
The relative translations are defined almost everywhere only, so the lemma is proved for an action
on a conull set, by averages over a period.
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups BoundedContinuousFunction

namespace RationalBilliards

namespace Sec7c

section Abstract

variable {X Z K : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
  [MulAction SL(2, ℝ) X] [ContinuousSMul SL(2, ℝ) X]
  [MeasurableSpace Z] [MulAction SL(2, ℝ) Z]
  [AddCommGroup K] [Module ℝ K]

/-- A measure invariant under `a_{-p}` is invariant under `a_{-k p}` (measurable action). -/
private lemma map_aSL_neg_nat_mul' (hZm : ∀ g : SL(2, ℝ), Measurable fun z : Z => g • z)
    (η₀ : Measure Z) {p : ℝ}
    (hper : η₀.map (fun z => SL2.aSL (-p) • z) = η₀) (k : ℕ) :
    η₀.map (fun z => SL2.aSL (-((k : ℝ) * p)) • z) = η₀ := by
  induction k with
  | zero => simp [SL2.aSL_zero]
  | succ k ih =>
    have hfun : (fun z : Z => SL2.aSL (-(((k + 1 : ℕ) : ℝ) * p)) • z) =
        (fun z => SL2.aSL (-((k : ℝ) * p)) • z) ∘ fun z => SL2.aSL (-p) • z := by
      funext z
      simp only [Function.comp_apply, ← mul_smul, SL2.aSL_mul]
      congr 2
      push_cast
      ring
    rw [hfun, ← Measure.map_map (hZm _) (hZm _), hper, ih]

omit [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Z] in
/-- `t ↦ f (π (a_{-t} z))` is continuous, for an equivariant `π`. -/
private lemma continuous_backward (π : Z → X) (hπe : ∀ (g : SL(2, ℝ)) (z : Z), π (g • z) = g • π z)
    (f : X →ᵇ ℝ) (z : Z) : Continuous fun t : ℝ => f (π (SL2.aSL (-t) • z)) := by
  simp only [hπe]
  exact f.continuous.comp ((SL2.continuous_aSL.comp continuous_neg).smul continuous_const)

/-- `t ↦ ∫ f (π (a_{-t} z)) dθ` is continuous. -/
private lemma continuous_backward_integral (hZm : ∀ g : SL(2, ℝ), Measurable fun z : Z => g • z)
    (π : Z → X) (hπ : Measurable π) (hπe : ∀ (g : SL(2, ℝ)) (z : Z), π (g • z) = g • π z)
    (f : X →ᵇ ℝ) (θ : Measure Z) [IsFiniteMeasure θ] :
    Continuous fun t : ℝ => ∫ z, f (π (SL2.aSL (-t) • z)) ∂θ :=
  continuous_of_dominated (bound := fun _ => ‖f‖)
    (fun _ => (f.continuous.measurable.comp (hπ.comp (hZm _))).aestronglyMeasurable)
    (fun _ => Eventually.of_forall fun _ => f.norm_coe_le_norm _) (integrable_const _)
    (Eventually.of_forall fun z => continuous_backward π hπe f z)

/-- **Period averages, almost everywhere version** (the step "write times modulo the period and
apply dominated convergence along any convergent sequence of remainders, since the relative
translation shrinks", tex 2282–2285).  Let `η₀` be a probability measure invariant under
`a_{-p}` and carried by a set `E`, invariant under `a_t`, on which `a_t R_w = R_{e^t w} a_t` and
`ε ↦ π (R_{ε v} z)` is continuous at `0` (with `R_0 = id`).  If the backward averages of
`f ∘ π` along `(a_{-t} R_v)_* η₀` tend to `m`, then the average over one period of the backward
orbit of `η₀` is `p m`. -/
private lemma integral_period_eq_of_tendsto_ae
    (hZm : ∀ g : SL(2, ℝ), Measurable fun z : Z => g • z)
    (π : Z → X) (hπ : Measurable π) (hπe : ∀ (g : SL(2, ℝ)) (z : Z), π (g • z) = g • π z)
    (R : K → Z → Z) (hRm : ∀ v, Measurable (R v)) (E : Set Z)
    (hEa : ∀ t : ℝ, ∀ z ∈ E, SL2.aSL t • z ∈ E)
    (hRa : ∀ (t : ℝ) (w : K), ∀ z ∈ E, SL2.aSL t • R w z = R (Real.exp t • w) (SL2.aSL t • z))
    (hRc : ∀ v : K, ∀ z ∈ E, Tendsto (fun ε : ℝ => π (R (ε • v) z)) (𝓝 0) (𝓝 (π z)))
    (η₀ : Measure Z) [IsProbabilityMeasure η₀] (hη₀E : ∀ᵐ z ∂η₀, z ∈ E) {p : ℝ} (hp : 0 < p)
    (hper : η₀.map (fun z => SL2.aSL (-p) • z) = η₀) (v : K) (f : X →ᵇ ℝ) {m : ℝ}
    (hlim : Tendsto (fun T : ℝ => (∫ t in (0 : ℝ)..T,
      ∫ z, f (π (SL2.aSL (-t) • R v z)) ∂η₀) / T) atTop (𝓝 m)) :
    ∫ t in (0 : ℝ)..p, ∫ z, f (π (SL2.aSL (-t) • z)) ∂η₀ = p * m := by
  obtain ⟨φ, hφ⟩ : ∃ φ : ℝ → ℝ, ∀ t, φ t = ∫ z, f (π (SL2.aSL (-t) • R v z)) ∂η₀ :=
    ⟨_, fun _ => rfl⟩
  have hφc : Continuous φ := by
    have h1 : Continuous fun t : ℝ => ∫ z, f (π (SL2.aSL (-t) • R v z)) ∂η₀ :=
      continuous_of_dominated (bound := fun _ => ‖f‖)
        (fun t => (f.continuous.measurable.comp ((hπ.comp (hZm _)).comp
          (hRm v))).aestronglyMeasurable)
        (fun t => Eventually.of_forall fun z => f.norm_coe_le_norm _) (integrable_const _)
        (Eventually.of_forall fun z => continuous_backward π hπe f (R v z))
    exact h1.congr fun t => (hφ t).symm
  have hφ0c := continuous_backward_integral hZm π hπ hπe f η₀
  have hφb : ∀ t, ‖φ t‖ ≤ ‖f‖ := by
    intro t
    rw [hφ]
    have := norm_integral_le_of_norm_le_const (μ := η₀) (C := ‖f‖)
      (f := fun z => f (π (SL2.aSL (-t) • R v z)))
      (Eventually.of_forall fun z => f.norm_coe_le_norm _)
    simpa using this
  -- the `k`-th period, rewritten on the backward orbit of `η₀`
  have hshift : ∀ (k : ℕ) (t : ℝ), φ (t + k * p) =
      ∫ z, f (π (R (Real.exp (-(t + k * p)) • v) (SL2.aSL (-t) • z))) ∂η₀ := by
    intro k t
    have hk := map_aSL_neg_nat_mul' hZm η₀ hper k
    have hF : Measurable fun z : Z =>
        f (π (R (Real.exp (-(t + k * p)) • v) (SL2.aSL (-t) • z))) :=
      f.continuous.measurable.comp ((hπ.comp (hRm _)).comp (hZm _))
    calc φ (t + k * p)
        = ∫ z, (fun z => f (π (R (Real.exp (-(t + k * p)) • v) (SL2.aSL (-t) • z))))
            (SL2.aSL (-((k : ℝ) * p)) • z) ∂η₀ := by
          rw [hφ]
          refine integral_congr_ae (hη₀E.mono fun z hz => ?_)
          simp only
          rw [hRa _ _ _ hz, ← mul_smul, SL2.aSL_mul]
          congr 4
          ring_nf
      _ = ∫ z, f (π (R (Real.exp (-(t + k * p)) • v) (SL2.aSL (-t) • z)))
            ∂(η₀.map (fun z => SL2.aSL (-((k : ℝ) * p)) • z)) :=
          (integral_map (hZm _).aemeasurable hF.aestronglyMeasurable).symm
      _ = _ := by rw [hk]
  have hsum : ∀ n : ℕ, ∫ t in (0 : ℝ)..n * p, φ t =
      ∑ k ∈ Finset.range n, ∫ t in (0 : ℝ)..p, φ (t + k * p) := by
    intro n
    have h1 := intervalIntegral.sum_integral_adjacent_intervals (f := φ) (μ := volume)
      (a := fun k : ℕ => (k : ℝ) * p) (n := n) (fun k _ => hφc.intervalIntegrable _ _)
    simp only [Nat.cast_zero, zero_mul] at h1
    rw [← h1]
    refine Finset.sum_congr rfl fun k _ => ?_
    have h2 := intervalIntegral.integral_comp_add_right (f := φ) (a := 0) (b := p) ((k : ℝ) * p)
    rw [zero_add] at h2
    rw [show ((k + 1 : ℕ) : ℝ) * p = p + k * p by push_cast; ring, ← h2]
  -- convergence of the successive periods
  have hpt : ∀ t, Tendsto (fun k : ℕ => φ (t + k * p)) atTop
      (𝓝 (∫ z, f (π (SL2.aSL (-t) • z)) ∂η₀)) := by
    intro t
    have he : Tendsto (fun k : ℕ => Real.exp (-(t + k * p))) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
        (tendsto_atTop_add_const_left _ t (tendsto_natCast_atTop_atTop.atTop_mul_const hp)))
    have h1 : Tendsto (fun k : ℕ =>
        ∫ z, f (π (R (Real.exp (-(t + k * p)) • v) (SL2.aSL (-t) • z))) ∂η₀) atTop
        (𝓝 (∫ z, f (π (SL2.aSL (-t) • z)) ∂η₀)) := by
      refine tendsto_integral_of_dominated_convergence (fun _ => ‖f‖)
        (fun k => (f.continuous.measurable.comp ((hπ.comp (hRm _)).comp
          (hZm _))).aestronglyMeasurable) (integrable_const _)
        (fun k => Eventually.of_forall fun z => f.norm_coe_le_norm _)
        (hη₀E.mono fun z hz => ?_)
      exact (f.continuous.tendsto _).comp ((hRc v _ (hEa _ z hz)).comp he)
    exact h1.congr fun k => (hshift k t).symm
  have hd : Tendsto (fun k : ℕ => ∫ t in (0 : ℝ)..p, φ (t + k * p)) atTop
      (𝓝 (∫ t in (0 : ℝ)..p, ∫ z, f (π (SL2.aSL (-t) • z)) ∂η₀)) :=
    intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => ‖f‖)
      (Eventually.of_forall fun k =>
        (hφc.comp (continuous_id.add continuous_const)).aestronglyMeasurable)
      (Eventually.of_forall fun k => Eventually.of_forall fun t _ => hφb _)
      intervalIntegrable_const (Eventually.of_forall fun t _ => hpt t)
  -- Cesàro summation
  have hces := hd.cesaro
  have hnp : Tendsto (fun n : ℕ => (n : ℝ) * p) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_const hp
  have h3 := (hlim.comp hnp).const_mul p
  refine tendsto_nhds_unique hces (h3.congr' ?_)
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h4 : ∫ t in (0 : ℝ)..n * p, ∫ z, f (π (SL2.aSL (-t) • R v z)) ∂η₀ =
      ∫ t in (0 : ℝ)..n * p, φ t :=
    intervalIntegral.integral_congr fun t _ => (hφ t).symm
  simp only [Function.comp_apply]
  rw [h4, hsum n]
  field_simp

/-- **Every phase of a periodic family projects to `μ`** (measurable version: `Z` carries only a
measurable structure). "All its phases are `U`-invariant, so extremality and continuity give this
projection at each phase, including that of `η₀`" (tex 2286–2287). -/
private lemma map_proj_eq_of_period_average_meas [HasOuterApproxClosed X]
    [SecondCountableTopology X]
    (hZm : ∀ g : SL(2, ℝ), Measurable fun z : Z => g • z)
    (π : Z → X) (hπ : Measurable π) (hπe : ∀ (g : SL(2, ℝ)) (z : Z), π (g • z) = g • π z)
    (μ : Measure X) [IsProbabilityMeasure μ]
    (hext : ∀ ν : Measure X, IsProbabilityMeasure ν →
      (∀ s, ν.map (fun x => SL2.uSL s • x) = ν) → ν ≪ μ → ν = μ)
    (η₀ : Measure Z) [IsProbabilityMeasure η₀]
    (hU : ∀ s, η₀.map (fun z => SL2.uSL s • z) = η₀) {p : ℝ} (hp : 0 < p)
    (havg : ∀ f : X →ᵇ ℝ,
      ∫ t in (0 : ℝ)..p, ∫ z, f (π (SL2.aSL (-t) • z)) ∂η₀ = p * ∫ x, f x ∂μ) :
    η₀.map π = μ := by
  have hΨc : Continuous fun q : ℝ × X => SL2.aSL (-q.1) • q.2 :=
    (SL2.continuous_aSL.comp (continuous_neg.comp continuous_fst)).smul continuous_snd
  have hΦm : Measurable fun q : ℝ × Z => π (SL2.aSL (-q.1) • q.2) := by
    have h1 : Measurable fun q : ℝ × Z => ((q.1, π q.2) : ℝ × X) :=
      measurable_fst.prodMk (hπ.comp measurable_snd)
    have h2 := hΨc.measurable.comp h1
    have e : (fun q : ℝ × Z => π (SL2.aSL (-q.1) • q.2)) =
        (fun q : ℝ × X => SL2.aSL (-q.1) • q.2) ∘ fun q : ℝ × Z => ((q.1, π q.2) : ℝ × X) := by
      funext q
      simp [hπe]
    rw [e]
    exact h2
  obtain ⟨ν, hν⟩ : ∃ ν : ℝ → Measure X, ∀ b, ν b = (ENNReal.ofReal b)⁻¹ •
      (((volume : Measure ℝ).restrict (Ioc 0 b)).prod η₀).map
        (fun q : ℝ × Z => π (SL2.aSL (-q.1) • q.2)) := ⟨_, fun _ => rfl⟩
  have hνprob : ∀ b, 0 < b → IsProbabilityMeasure (ν b) := by
    intro b hb
    refine ⟨?_⟩
    rw [hν, smul_apply, Measure.map_apply hΦm MeasurableSet.univ, preimage_univ,
      ← univ_prod_univ, Measure.prod_prod, Measure.restrict_apply_univ, Real.volume_Ioc,
      sub_zero, measure_univ, mul_one, smul_eq_mul]
    exact ENNReal.inv_mul_cancel (by simpa using hb) ENNReal.ofReal_ne_top
  have hνint : ∀ b, 0 < b → ∀ f : X →ᵇ ℝ,
      ∫ x, f x ∂(ν b) = b⁻¹ * ∫ t in (0 : ℝ)..b, ∫ z, f (π (SL2.aSL (-t) • z)) ∂η₀ := by
    intro b hb f
    rw [hν, integral_smul_measure, integral_map hΦm.aemeasurable
      f.continuous.aestronglyMeasurable, integral_prod, intervalIntegral.integral_of_le hb.le,
      ENNReal.toReal_inv, ENNReal.toReal_ofReal hb.le, smul_eq_mul]
    exact Integrable.of_bound (C := ‖f‖) (f.continuous.measurable.comp hΦm).aestronglyMeasurable
      (Eventually.of_forall fun q => f.norm_coe_le_norm _)
  have hνp : ν p = μ := by
    have := hνprob p hp
    refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun f => ?_
    rw [hνint p hp f, havg f]
    field_simp
  have hνac : ∀ b, 0 < b → b ≤ p → ν b ≪ μ := by
    intro b hb hbp
    rw [← hνp, hν b, hν p]
    refine Measure.AbsolutelyContinuous.trans Measure.smul_absolutelyContinuous ?_
    refine Measure.AbsolutelyContinuous.smul_right ?_
      (ENNReal.inv_ne_zero.2 ENNReal.ofReal_ne_top)
    exact ((Measure.absolutelyContinuous_of_le
      (Measure.restrict_mono (Ioc_subset_Ioc_right hbp) le_rfl)).prod
        Measure.AbsolutelyContinuous.rfl).map hΦm
  have hνU : ∀ b, 0 < b → ∀ s, (ν b).map (fun x => SL2.uSL s • x) = ν b := by
    intro b hb s
    have := hνprob b hb
    refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun f => ?_
    rw [integral_map (continuous_const_smul _).measurable.aemeasurable
      f.continuous.aestronglyMeasurable]
    have h1 := hνint b hb (f.compContinuous ⟨fun x => SL2.uSL s • x, continuous_const_smul _⟩)
    simp only [BoundedContinuousFunction.compContinuous_apply, ContinuousMap.coe_mk] at h1
    rw [h1, hνint b hb f]
    congr 1
    refine intervalIntegral.integral_congr fun t _ => ?_
    have hcomm : ∀ z : Z, SL2.uSL s • π (SL2.aSL (-t) • z) =
        π (SL2.aSL (-t) • SL2.uSL (Real.exp (2 * t) * s) • z) := by
      intro z
      rw [← hπe, ← mul_smul, ← mul_smul, SL2.aSL_mul_uSL_comm]
      congr 4
      rw [← mul_assoc, ← Real.exp_add]
      simp
    simp only [hcomm]
    have h2 := integral_map (μ := η₀) (φ := fun z => SL2.uSL (Real.exp (2 * t) * s) • z)
      (f := fun z => f (π (SL2.aSL (-t) • z))) (hZm _).aemeasurable
      (f.continuous.measurable.comp (hπ.comp (hZm _))).aestronglyMeasurable
    rw [← h2, hU]
  have hνeq : ∀ b, 0 < b → b ≤ p → ν b = μ := fun b hb hbp =>
    hext (ν b) (hνprob b hb) (hνU b hb) (hνac b hb hbp)
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun f => ?_
  rw [integral_map hπ.aemeasurable f.continuous.aestronglyMeasurable]
  have hφc := continuous_backward_integral hZm π hπ hπe f η₀
  have hs := ((hφc.integral_hasStrictDerivAt 0 0).hasDerivAt).tendsto_slope_zero_right
  have hconst : Tendsto (fun b : ℝ => b⁻¹ • ((∫ t in (0 : ℝ)..0 + b,
      ∫ z, f (π (SL2.aSL (-t) • z)) ∂η₀) - ∫ t in (0 : ℝ)..0,
      ∫ z, f (π (SL2.aSL (-t) • z)) ∂η₀)) (𝓝[>] 0) (𝓝 (∫ x, f x ∂μ)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioc_mem_nhdsGT hp] with b hb
    rw [zero_add, intervalIntegral.integral_same, sub_zero, smul_eq_mul, ← hνint b hb.1 f,
      hνeq b hb.1 hb.2]
  have := tendsto_nhds_unique hs hconst
  simpa [SL2.aSL_zero] using this

/-- **No diagonal stabilizer, almost everywhere version (abstract form of Lemma 7.3).** The
relative translations `R_w` need only be a genuine action on a measurable set `E` carrying `η` and
invariant under `a_t` and `R_w` ("On complete fibers this is a genuine action, commuting with `U`
and satisfying `a_s R_w a_{-s} = R_{e^s w}`", tex 2261–2264); `Z` carries only a measurable
structure; continuity of the action is needed only in the parameter at the points of `E`, after
projection ("The action is continuous in the parameter", tex 2265); and the domination step ("Hence
`η₀` is dominated by the degree times the uniform lift of `μ`. Invariance of the lift under `R_v`
gives the same domination for `η`. Its projection is absolutely continuous with respect to `μ`",
tex 2288–2291) is the hypothesis `hdom`: for a probability measure carried by `E` and projecting to
`μ`, its `R_v`-translates project to measures absolutely continuous with respect to `μ`.

Hypotheses (abstract; classification on the stratum in `h73_of_inputs`): `π` equivariant (D), `R`,
`E` and the identities (G: tex 2261–2265), `μ` extremal (Mautner), `hdom` (G + D: the uniform lift
and its `R`-invariance, tex 2266–2271), `η` a `U`-invariant probability carried by `E` with
backward averages projecting to `μ` (Corollary 4.5), stabilized by `a_q R_w` with `q ≠ 0`. -/
theorem map_proj_eq_of_stabilizer_ae [HasOuterApproxClosed X] [SecondCountableTopology X]
    (hZm : ∀ g : SL(2, ℝ), Measurable fun z : Z => g • z)
    (π : Z → X) (hπ : Measurable π) (hπe : ∀ (g : SL(2, ℝ)) (z : Z), π (g • z) = g • π z)
    (R : K → Z → Z) (hRm : ∀ v, Measurable (R v)) (E : Set Z) (hEm : MeasurableSet E)
    (hEa : ∀ t : ℝ, ∀ z ∈ E, SL2.aSL t • z ∈ E) (hER : ∀ v, ∀ z ∈ E, R v z ∈ E)
    (hR0 : ∀ z ∈ E, R 0 z = z) (hRadd : ∀ (v w : K), ∀ z ∈ E, R (v + w) z = R v (R w z))
    (hRa : ∀ (t : ℝ) (w : K), ∀ z ∈ E, SL2.aSL t • R w z = R (Real.exp t • w) (SL2.aSL t • z))
    (hRu : ∀ (s : ℝ) (w : K), ∀ z ∈ E, SL2.uSL s • R w z = R w (SL2.uSL s • z))
    (hRc : ∀ v : K, ∀ z ∈ E, Tendsto (fun ε : ℝ => π (R (ε • v) z)) (𝓝 0) (𝓝 (π z)))
    (μ : Measure X) [IsProbabilityMeasure μ]
    (hext : ∀ ν : Measure X, IsProbabilityMeasure ν →
      (∀ s, ν.map (fun x => SL2.uSL s • x) = ν) → ν ≪ μ → ν = μ)
    (hdom : ∀ ν : Measure Z, IsProbabilityMeasure ν → (∀ᵐ z ∂ν, z ∈ E) → ν.map π = μ →
      ∀ v : K, (ν.map (R v)).map π ≪ μ)
    (η : Measure Z) [IsProbabilityMeasure η] (hηE : ∀ᵐ z ∂η, z ∈ E)
    (hηU : ∀ s, η.map (fun z => SL2.uSL s • z) = η)
    (hgen : ∀ f : X →ᵇ ℝ,
      Tendsto (fun T : ℝ => (∫ t in (0 : ℝ)..T, ∫ z, f (π (SL2.aSL (-t) • z)) ∂η) / T) atTop
        (𝓝 (∫ x, f x ∂μ)))
    {q : ℝ} (hq : q ≠ 0) (w : K)
    (hstab : η.map (fun z => SL2.aSL q • R w z) = η) :
    η.map π = μ := by
  have hexp : 1 - Real.exp q ≠ 0 := by
    intro h0
    exact hq (Real.exp_eq_one_iff q |>.1 (by linarith))
  obtain ⟨v, hv⟩ : ∃ v : K, v = (Real.exp q / (1 - Real.exp q)) • w := ⟨_, rfl⟩
  obtain ⟨η₀, hη₀⟩ : ∃ η₀ : Measure Z, η₀ = η.map (R (-v)) := ⟨_, rfl⟩
  have hη₀prob : IsProbabilityMeasure η₀ := by
    rw [hη₀]
    infer_instance
  have hη₀E : ∀ᵐ z ∂η₀, z ∈ E := by
    rw [hη₀]
    exact ae_map_iff (hRm _).aemeasurable hEm |>.2 (hηE.mono fun z hz => hER _ z hz)
  have hηη₀ : η = η₀.map (R v) := by
    rw [hη₀, Measure.map_map (hRm _) (hRm _)]
    have : R v ∘ R (-v) =ᵐ[η] id := by
      filter_upwards [hηE] with z hz
      simp only [Function.comp_apply, id]
      rw [← hRadd _ _ z hz, add_neg_cancel, hR0 z hz]
    rw [Measure.map_congr this, Measure.map_id]
  have hη₀q : η₀.map (fun z => SL2.aSL q • z) = η₀ := by
    have h1 : η₀.map (fun z => SL2.aSL q • z) = η.map (fun z => SL2.aSL q • R (-v) z) := by
      rw [hη₀, Measure.map_map (hZm _) (hRm _)]
      rfl
    have h2 : η₀ = η.map (fun z => R (-v) (SL2.aSL q • R w z)) := by
      conv_lhs => rw [hη₀, ← hstab]
      exact Measure.map_map (μ := η) (g := R (-v)) (f := fun z => SL2.aSL q • R w z) (hRm _)
        ((hZm _).comp (hRm _))
    rw [h1]
    conv_rhs => rw [h2]
    refine Measure.map_congr ?_
    filter_upwards [hηE] with z hz
    rw [hRa _ _ z hz, hRa _ _ z hz, ← hRadd _ _ _ (hEa q z hz)]
    congr 1
    rw [hv, smul_neg, smul_smul, ← neg_smul, ← neg_smul, ← add_smul]
    congr 1
    field_simp
    ring
  have hη₀U : ∀ s, η₀.map (fun z => SL2.uSL s • z) = η₀ := by
    intro s
    rw [hη₀, Measure.map_map (hZm _) (hRm _)]
    have : (fun z : Z => SL2.uSL s • z) ∘ R (-v) =ᵐ[η] R (-v) ∘ fun z => SL2.uSL s • z := by
      filter_upwards [hηE] with z hz
      simp only [Function.comp_apply, hRu _ _ z hz]
    rw [Measure.map_congr this, ← Measure.map_map (hRm _) (hZm _), hηU]
  have hp : 0 < |q| := abs_pos.2 hq
  have hper : η₀.map (fun z => SL2.aSL (-|q|) • z) = η₀ := by
    rcases lt_or_gt_of_ne hq with hneg | hpos
    · rw [abs_of_neg hneg, neg_neg, hη₀q]
    · rw [abs_of_pos hpos]
      conv_lhs => rw [← hη₀q]
      rw [Measure.map_map (hZm _) (hZm _)]
      have : ((fun z : Z => SL2.aSL (-q) • z) ∘ fun z => SL2.aSL q • z) = fun z => z := by
        funext z
        simp only [Function.comp_apply, ← mul_smul, SL2.aSL_mul, neg_add_cancel, SL2.aSL_zero,
          one_smul]
      rw [this, Measure.map_id']
  have havg : ∀ f : X →ᵇ ℝ,
      ∫ t in (0 : ℝ)..|q|, ∫ z, f (π (SL2.aSL (-t) • z)) ∂η₀ = |q| * ∫ x, f x ∂μ := by
    intro f
    refine integral_period_eq_of_tendsto_ae hZm π hπ hπe R hRm E hEa hRa hRc η₀ hη₀E hp hper v
      f ?_
    refine (hgen f).congr fun T => ?_
    congr 1
    refine intervalIntegral.integral_congr fun t _ => ?_
    have h1 : ∫ z, f (π (SL2.aSL (-t) • z)) ∂η =
        ∫ z, f (π (SL2.aSL (-t) • z)) ∂(η₀.map (R v)) := by rw [← hηη₀]
    have h2 := integral_map (μ := η₀) (φ := R v) (f := fun z => f (π (SL2.aSL (-t) • z)))
      (hRm _).aemeasurable
      (f.continuous.measurable.comp (hπ.comp (hZm _))).aestronglyMeasurable
    rw [h1, h2]
  have hη₀π : η₀.map π = μ :=
    map_proj_eq_of_period_average_meas hZm π hπ hπe μ hext η₀ hη₀U hp havg
  have hac : η.map π ≪ μ := by
    have := hdom η₀ hη₀prob hη₀E hη₀π v
    rwa [← hηη₀] at this
  refine hext _ inferInstance (fun s => ?_) hac
  have hux : Measurable fun x : X => SL2.uSL s • x := (continuous_const_smul _).measurable
  rw [Measure.map_map hux hπ]
  have : (fun x : X => SL2.uSL s • x) ∘ π = π ∘ fun z => SL2.uSL s • z := by
    funext z
    simp only [Function.comp_apply, hπe]
  rw [this, ← Measure.map_map hπ (hZm _), hηU]

end Abstract

/-! ### Measurability of the decaying lift in the point (part of item 2) -/

section LiftMeasurable

/-- A real series of measurable functions is measurable (its value is `0` off the measurable set
of summability, where it is the limit of the partial sums). -/
theorem measurable_tsum_real {Ω : Type*} [MeasurableSpace Ω] (f : ℕ → Ω → ℝ)
    (hf : ∀ l, Measurable (f l)) : Measurable fun x => ∑' l, f l x := by
  set S : Set Ω := {x | Summable fun l => f l x} with hSdef
  have hS : MeasurableSet S := by
    have e : S = (fun x => ∑' l, (‖f l x‖₊ : ℝ≥0∞)) ⁻¹' Iio ∞ := by
      ext x
      simp only [hSdef, mem_ofPred_eq, mem_preimage, mem_Iio, lt_top_iff_ne_top]
      rw [ENNReal.tsum_coe_ne_top_iff_summable, ← NNReal.summable_coe]
      simp only [coe_nnNorm]
      exact (summable_norm_iff (E := ℝ)).symm
    rw [e]
    exact (Measurable.tsum fun l => (hf l).nnNorm.coe_nnreal_ennreal) measurableSet_Iio
  refine measurable_of_tendsto_metrizable
    (f := fun n x => S.indicator (fun x => ∑ l ∈ Finset.range n, f l x) x)
    (fun n => (Finset.measurable_sum _ fun l _ => hf l).indicator hS) ?_
  refine tendsto_pi_nhds.2 fun x => ?_
  by_cases hx : x ∈ S
  · simp only [indicator_of_mem hx]
    exact (show Summable fun l => f l x from hx).hasSum.tendsto_sum_nat
  · simp only [indicator_of_notMem hx]
    rw [tsum_eq_zero_of_not_summable (show ¬ Summable fun l => f l x from hx)]
    exact tendsto_const_nhds

/-- **The decaying lift (5.3) is measurable in the point** when the steps and the frame are:
the entries of `kerLift` are series of measurable functions. -/
theorem measurable_kerLift {Ω : Type*} [MeasurableSpace Ω] {d r n : ℕ}
    (As : Ω → ℕ → Matrix (Fin d) (Fin d) ℝ) (Cs : Ω → ℕ → Matrix (Fin r) (Fin d) ℝ)
    (P : Ω → Matrix (Fin d) (Fin n) ℝ) (hA : ∀ l, Measurable fun x => As x l)
    (hC : ∀ l, Measurable fun x => Cs x l) (hP : Measurable P) :
    Measurable fun x => kerLift (As x) (Cs x) (P x) := by
  have hseg : ∀ l, Measurable fun x => segProd (As x) 0 l := by
    intro l
    induction l with
    | zero => exact measurable_const
    | succ l ih =>
      have e : (fun x => segProd (As x) 0 (l + 1)) = fun x => As x (0 + l) * segProd (As x) 0 l :=
        rfl
      rw [e]
      exact measurable_matrix_mul (hA _) ih
  refine Measurable.of_eval_matrix _ fun i j => ?_
  simp only [kerLift, Matrix.neg_apply, Matrix.of_apply]
  refine (measurable_tsum_real (fun l x => (Cs x l * segProd (As x) 0 l * P x) i j)
    fun l => ?_).neg
  exact (measurable_matrix_mul (measurable_matrix_mul (hC l) (hseg l)) hP).eval_matrix

end LiftMeasurable

/-! ### A measurable reflection-canonical choice (first step of item 4) -/

end Sec7c

namespace Thm18

open Dynamics Moduli SectionToBox

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type*} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}

namespace Cover

variable [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)}
  (G : Cover (g := g) (κ := κ) μ)

/-- **The marked cover modulo deck transformations, as a measurable space**: the points of `M̃`
with the σ-algebra of deck-invariant Borel sets.  Measures on it are measures on the intrinsic
branch `M̃/Γ` of `M` (the "smooth finite cover" on which the paper works, tex 2184–2187), without
constructing the quotient: relative translations, which commute with deck maps on complete
components, act on it, and over the single-branch locus it is in bijection with `M`. -/
def MtI : Type := G.Mt

instance : MulAction SL(2, ℝ) G.MtI := inferInstanceAs (MulAction SL(2, ℝ) G.Mt)

/-- Deck-invariant Borel sets. -/
def IsInvSet (S : Set G.Mt) : Prop :=
  MeasurableSet S ∧ ∀ γ : G.Γ, (fun p : G.Mt => γ • p) ⁻¹' S = S

lemma isInvSet_compl {S : Set G.Mt} (h : G.IsInvSet S) : G.IsInvSet Sᶜ :=
  ⟨h.1.compl, fun γ => by rw [preimage_compl, h.2 γ]⟩

lemma isInvSet_iUnion {f : ℕ → Set G.Mt} (h : ∀ i, G.IsInvSet (f i)) :
    G.IsInvSet (⋃ i, f i) :=
  ⟨MeasurableSet.iUnion fun i => (h i).1, fun γ => by
    rw [preimage_iUnion]; simp only [(h _).2 γ]⟩

/-- The deck-invariant Borel σ-algebra. -/
instance measMtI : MeasurableSpace G.MtI where
  MeasurableSet' S := G.IsInvSet S
  measurableSet_empty := ⟨MeasurableSet.empty, fun _ => rfl⟩
  measurableSet_compl S h := G.isInvSet_compl (S := S) h
  measurableSet_iUnion f h := G.isInvSet_iUnion (f := f) h

/-- The identity `M̃ → M̃` into the deck-invariant σ-algebra. -/
def toI : G.Mt → G.MtI := id

lemma measurable_toI : Measurable G.toI := fun _ hS => hS.1

/-- A measurable deck-invariant function is measurable on `M̃/Γ`. -/
lemma measurable_of_inv {β : Type*} [MeasurableSpace β] (F : G.Mt → β) (hF : Measurable F)
    (hinv : ∀ (γ : G.Γ) (p : G.Mt), F (γ • p) = F p) :
    @Measurable G.MtI β G.measMtI _ F := by
  intro B hB
  change G.IsInvSet (F ⁻¹' B)
  refine ⟨hF hB, fun γ => ?_⟩
  ext p
  simp only [mem_preimage, hinv]

/-- A measurable self-map commuting with deck maps (up to deck maps) is measurable on `M̃/Γ`. -/
lemma measurable_self_of_comm (F : G.Mt → G.Mt) (hF : Measurable F)
    (hc : ∀ (γ : G.Γ) (p : G.Mt), ∃ γ' : G.Γ, F (γ • p) = γ' • F p) :
    @Measurable G.MtI G.MtI G.measMtI G.measMtI F := by
  intro S hS
  change G.IsInvSet S at hS
  change G.IsInvSet (F ⁻¹' S)
  refine ⟨hF hS.1, fun γ => ?_⟩
  ext p
  obtain ⟨γ', h⟩ := hc γ p
  show F (γ • p) ∈ S ↔ F p ∈ S
  rw [h]
  exact Iff.of_eq (congrArg (fun T : Set G.Mt => F p ∈ T) (hS.2 γ'))

/-- A deck-invariant set contains a point iff it contains every point of the same fiber over
the single-branch locus. -/
lemma mem_iff_of_pr_eq {S : Set G.Mt} (hS : G.IsInvSet S) {p q : G.Mt}
    (hpq : G.pr p = G.pr q) (hΩ : G.pr p ∈ G.Ωs) : p ∈ S ↔ q ∈ S := by
  obtain ⟨γ, rfl⟩ := G.fiber p q hpq hΩ
  exact (Iff.of_eq (congrArg (fun T : Set G.Mt => p ∈ T) (hS.2 γ))).symm

/-- The projection is measurable on `M̃/Γ`. -/
lemma measurable_prI : @Measurable G.MtI _ G.measMtI _ G.pr :=
  G.measurable_of_inv _ G.pr_cont.measurable G.pr_deck

/-- The action of `SL(2, ℝ)` is measurable on `M̃/Γ` (deck maps commute with it). -/
lemma measurable_smulI (h : SL(2, ℝ)) : Measurable fun p : G.MtI => h • p :=
  G.measurable_self_of_comm (fun p => h • p)
    (G.act_cont.comp (continuous_const.prodMk continuous_id)).measurable
    fun γ p => ⟨γ, (G.deck_comm γ h p).symm⟩

/-- **The deck-saturated complete locus** `E = {p : every deck translate of p lies on a complete
component}`. -/
def Ecs : Set G.Mt := {p | ∀ γ : G.Γ, G.comp (γ • p) ∈ G.completeC}

lemma mem_complete_of_Ecs {p : G.Mt} (hp : p ∈ G.Ecs) : G.comp p ∈ G.completeC := by
  simpa using hp 1

lemma isInvSet_Ecs : G.IsInvSet G.Ecs := by
  refine ⟨?_, fun γ => ?_⟩
  · have : G.Ecs = ⋂ γ : G.Γ, (fun p : G.Mt => γ • p) ⁻¹' (G.comp ⁻¹' G.completeC) := by
      ext p; simp [Ecs]
    rw [this]
    exact MeasurableSet.iInter fun γ => (G.deck_cont γ).measurable
      (G.measurable_comp G.measurableSet_completeC)
  · ext p
    simp only [Ecs, mem_preimage, mem_ofPred_eq]
    constructor
    · intro h γ'
      have := h (γ' * γ⁻¹)
      rwa [mul_smul, inv_smul_smul] at this
    · intro h γ'
      rw [← mul_smul]
      exact h _

lemma smul_mem_Ecs (h : SL(2, ℝ)) (hh : ∀ (p : G.Mt), G.comp p ∈ G.completeC →
    G.comp (h • p) ∈ G.completeC) {p : G.Mt} (hp : p ∈ G.Ecs) : h • p ∈ G.Ecs := by
  intro γ
  rw [G.deck_comm]
  exact hh _ (hp γ)

lemma aSL_mem_Ecs (t : ℝ) {p : G.Mt} (hp : p ∈ G.Ecs) : SL2.aSL t • p ∈ G.Ecs :=
  G.smul_mem_Ecs _ (fun q hq => by rw [G.comp_a]; exact G.complete_τa t _ hq) hp

lemma uSL_mem_Ecs (s : ℝ) {p : G.Mt} (hp : p ∈ G.Ecs) : SL2.uSL s • p ∈ G.Ecs :=
  G.smul_mem_Ecs _ (fun q hq => by rw [G.comp_u]; exact hq) hp

open Classical in
/-- **The relative translation `R_w` on `M̃/Γ`**: `R_w` on the deck-saturated complete locus,
the identity elsewhere (parameter `w ∈ K`). -/
noncomputable def RwI (w : G.V.K) : G.Mt → G.Mt := G.Ecs.piecewise (G.Rw w) id

lemma RwI_of_mem (w : G.V.K) {p : G.Mt} (hp : p ∈ G.Ecs) : G.RwI w p = G.Rw w p := by
  classical
  exact Set.piecewise_eq_of_mem _ _ _ hp

lemma RwI_of_not_mem (w : G.V.K) {p : G.Mt} (hp : p ∉ G.Ecs) : G.RwI w p = p := by
  classical
  exact Set.piecewise_eq_of_notMem _ _ _ hp

lemma Rw_mem_Ecs (hdeck : G.DeckPermutesComponents) (w : G.V.K) {p : G.Mt} (hp : p ∈ G.Ecs) :
    G.Rw w p ∈ G.Ecs := by
  intro γ
  rw [← G.Rw_deck hdeck (G.mem_complete_of_Ecs hp) (hp γ) w.2, G.comp_Rw]
  exact hp γ

/-- **The decaying lift of a measurable frame field is measurable in the point**. -/
theorem measurable_relLift {n : ℕ}
    (P : unitAreaLocus A → Matrix (Fin (G.V.N - 2)) (Fin n) ℝ) (hP : Measurable P) :
    Measurable fun x => G.relCocycle.lift x (P x) := by
  have hsm : ∀ h : SL(2, ℝ), Measurable fun x : unitAreaLocus A => h • x := fun h =>
    (continuous_const_smul h).measurable
  exact Sec7c.measurable_kerLift _ _ P
    (fun l => (G.relCocycle.A_meas _).comp (hsm _))
    (fun l => (G.relCocycle.C_meas _).comp (hsm _)) hP

/-- The projection, read on `M̃/Γ`. -/
def prI : G.MtI → unitAreaLocus A := G.pr

lemma measurable_prI' : Measurable G.prI := G.measurable_prI

/-- `R_w` read on `M̃/Γ`. -/
noncomputable def RI (w : G.V.K) : G.MtI → G.MtI := G.RwI w

end Cover

namespace StratumInputs

variable [hS : IsAbelianStratum g κ A] {𝔐 : SurfaceModel g κ A} {μ : Measure (unitAreaLocus A)}
  (I : StratumInputs 𝔐 μ)

/-- `R_w` commutes with deck maps on `M̃` (identity off the saturated complete locus). -/
lemma RwI_deck (hdeck : I.G.DeckPermutesComponents) (w : I.G.V.K) (γ : I.G.Γ) (p : I.G.Mt) :
    I.G.RwI w (γ • p) = γ • I.G.RwI w p := by
  by_cases hp : p ∈ I.G.Ecs
  · have hγp : γ • p ∈ I.G.Ecs := by
      have := congrArg (fun T => p ∈ T) (I.G.isInvSet_Ecs.2 γ)
      exact (Iff.of_eq this).2 hp
    rw [I.G.RwI_of_mem w hp, I.G.RwI_of_mem w hγp,
      I.G.Rw_deck hdeck (I.G.mem_complete_of_Ecs hp) (I.G.mem_complete_of_Ecs hγp) w.2]
  · have hγp : γ • p ∉ I.G.Ecs := by
      intro h
      have := congrArg (fun T => p ∈ T) (I.G.isInvSet_Ecs.2 γ)
      exact hp ((Iff.of_eq this).1 h)
    rw [I.G.RwI_of_not_mem w hp, I.G.RwI_of_not_mem w hγp]

/-- `R_w` (identity off the saturated complete locus) is Borel measurable on `M̃`. -/
lemma measurable_RwI_Mt (w : I.G.V.K) : @Measurable I.G.Mt I.G.Mt _ _ (I.G.RwI w) := by
  classical
  have hc : ContinuousOn (I.G.Rw w) I.G.Ecs :=
    (I.R_cont.comp (continuousOn_const.prodMk continuousOn_id)
      fun p hp => ⟨w.2, I.G.mem_complete_of_Ecs hp⟩)
  exact hc.measurable_piecewise continuous_id.continuousOn I.G.isInvSet_Ecs.1

/-- `R_w` on `M̃/Γ` is measurable (continuity on the complete locus, `R_cont`, and commutation
with deck maps, `Rw_deck`). -/
lemma measurable_RwI (hdeck : I.G.DeckPermutesComponents) (w : I.G.V.K) :
    @Measurable I.G.MtI I.G.MtI I.G.measMtI I.G.measMtI (I.G.RwI w) :=
  I.G.measurable_self_of_comm _ (I.measurable_RwI_Mt w) fun γ p => ⟨γ, I.RwI_deck hdeck w γ p⟩

/-- `R_w` read on `M̃/Γ` is measurable. -/
lemma measurable_RI (hdeck : I.G.DeckPermutesComponents) (w : I.G.V.K) :
    Measurable (I.G.RI w) :=
  I.measurable_RwI hdeck w

/-- **Lemma 7.3 on the stratum ("No diagonal stabilizer")** (the hypothesis `h73` of
`false_of_genericPair_diag`): for a label `η` that does not project to the affine measure, no
realization downstairs of `a_s R_z`, `s ≠ 0`, `z ∈ K`, preserves `η`.

Proof: the label is lifted to the measurable space `M̃/Γ` (`MtI`, deck-invariant Borel sets)
through the Borel section; there the relative translations are a genuine action on the
deck-saturated complete locus `Ecs`, continuous in the parameter (`R_cont`), and the abstract
statement `Sec7c.map_proj_eq_of_stabilizer_ae` applies.  The domination step is proved from
`lift_R` by counting sheets: over a `μ`-null set `B`, the counting lift of `μ` of
`R_v⁻¹(pr⁻¹ B) ∩ complete` vanishes, so `pr (R_v (sec x)) ∉ B` for `μ`-a.e. `x`.

Hypotheses:
* `I` (G), in particular `R_cont` ("The action is continuous in the parameter", tex 2265–2266)
  and `lift_R` ("preserves affine volume in marked charts, with inverse `R_{-w}`", tex
  2269–2271); `hdeck` (G: `DeckPermutesComponents`, as in Lemma 7.5 on the stratum).
* `hμ`, `herg` (D: the statement of Theorem 1.10; they give extremality of `μ` among
  `U`-invariant measures by the Mautner phenomenon, `eq_of_horocycle_invariant`).
* `η` (D: a label is a `U`-invariant probability measure, Definition 2.4); `hU` (D).
* `hgood` (Section 7b, the good locus is conull for labels); `hC` (Lemma 7.2 a.s.: "This holds also
  for … the complete leaves", the points over `η`-a.e. point lie on complete components).
* `hgen` (E: **Corollary 4.5**, "By Corollary 4.5 the projected period average is `μ`", tex
  2285–2286: the backward averages of the label tend to `μ`).
* `hexc` (D: "From now on we discard the labels that project to the affine measure", tex
  2273). -/
theorem h73_of_inputs (hdeck : I.G.DeckPermutesComponents)
    (hμ : IsAffineInvariantMeasure (abelianPeriodDim g m) A μ)
    (herg : ErgodicSMul SL(2, ℝ) (unitAreaLocus A) μ)
    (η : Measure (unitAreaLocus A)) [IsProbabilityMeasure η]
    (hU : ∀ s : ℝ, η.map (fun y => SL2.uSL s • y) = η)
    (hgood : ∀ᵐ x ∂η, x ∈ I.G.good)
    (hC : ∀ᵐ x ∂η, ∀ p : I.G.Mt, I.G.pr p = x → I.G.comp p ∈ I.G.completeC)
    (hgen : ∀ f : unitAreaLocus A →ᵇ ℝ, Tendsto (fun T : ℝ =>
      (∫ t in (0 : ℝ)..T, ∫ x, f (SL2.aSL (-t) • x) ∂η) / T) atTop (𝓝 (∫ x, f x ∂μ)))
    (hexc : BackwardMoments.IsExceptional id μ η) :
    ∀ s : ℝ, s ≠ 0 → ∀ z ∈ I.G.V.K, ∀ R : I.G.RelTransDomain z,
      η.map (fun x => SL2.aSL s • R.map x) ≠ η := by
  intro s hs z hz R hstab
  have hμp : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
  have : TopologicalSpace.PseudoMetrizableSpace (unitAreaLocus A) := by
    have := Labels.polishSpace_unitAreaLocus (g := g) (κ := κ) (A := A)
    infer_instance
  have hgoodm : MeasurableSet I.G.good :=
    I.G.measurableSet_Ωs.inter Measure.isClosed_support.measurableSet
  have hμgood : ∀ᵐ x ∂μ, x ∈ I.G.good := I.G.ae_Ωs.and (Measure.support_mem_ae (μ := μ))
  have hsmulX : ∀ h : SL(2, ℝ), Measurable fun x : unitAreaLocus A => h • x := fun h =>
    (continuous_const_smul h).measurable
  -- the lift through the Borel section
  obtain ⟨F, hF⟩ : ∃ F : unitAreaLocus A → I.G.MtI, F = fun x => I.G.toI (I.G.sec x) :=
    ⟨_, rfl⟩
  have hFm : Measurable F := hF ▸ I.G.measurable_toI.comp I.G.sec_meas
  have hEm : @MeasurableSet I.G.MtI I.G.measMtI I.G.Ecs := I.G.isInvSet_Ecs
  have hsecE : ∀ x ∈ I.G.good, (∀ p : I.G.Mt, I.G.pr p = x → I.G.comp p ∈ I.G.completeC) →
      I.G.sec x ∈ I.G.Ecs := fun x hx hxC γ =>
    hxC _ (by rw [I.G.pr_deck, I.G.pr_sec _ hx.2])
  -- transfer of measures projecting to a measure carried by the good locus
  have htr : ∀ (ν : Measure I.G.MtI) (ρ : Measure (unitAreaLocus A)),
      ν.map I.G.prI = ρ → (∀ᵐ x ∂ρ, x ∈ I.G.good) → ∀ S : Set I.G.MtI, MeasurableSet S →
        ν S = ρ (F ⁻¹' S) := by
    intro ν ρ hνρ hρg S hS
    have hνgood : ∀ᵐ p ∂ν, I.G.prI p ∈ I.G.good := by
      rw [← hνρ] at hρg
      exact ae_of_ae_map I.G.measurable_prI'.aemeasurable hρg
    have hSet : S =ᵐ[ν] I.G.prI ⁻¹' (F ⁻¹' S) := by
      filter_upwards [hνgood] with p hp
      rw [hF]
      exact I.G.mem_iff_of_pr_eq hS (I.G.pr_sec _ hp.2).symm hp.1
    rw [measure_congr hSet, ← Measure.map_apply I.G.measurable_prI' (hFm hS), hνρ]
  -- the domination step, from `lift_R` by counting sheets
  have hdom : ∀ ν : Measure I.G.MtI, IsProbabilityMeasure ν → (∀ᵐ p ∂ν, p ∈ I.G.Ecs) →
      ν.map I.G.prI = μ → ∀ v : I.G.V.K, (ν.map (I.G.RI v)).map I.G.prI ≪ μ := by
    intro ν hν hνE hνπ v
    refine Measure.AbsolutelyContinuous.mk fun B hB hB0 => ?_
    have hBm : MeasurableSet (I.G.prI ⁻¹' B) := I.G.measurable_prI' hB
    rw [Measure.map_apply I.G.measurable_prI' hB,
      Measure.map_apply (I.measurable_RI hdeck v) hBm,
      htr ν μ hνπ hμgood _ (I.measurable_RI hdeck v hBm)]
    -- `μ`-a.e. point has its section point in `Ecs`
    have hμE : ∀ᵐ x ∂μ, I.G.sec x ∈ I.G.Ecs := by
      have h0 : ν (I.G.Ecs : Set I.G.MtI)ᶜ = 0 := hνE
      rw [htr ν μ hνπ hμgood _ hEm.compl] at h0
      refine (measure_eq_zero_iff_ae_notMem.1 h0).mono fun x hx => ?_
      rw [hF] at hx
      by_contra h
      exact hx h
    -- the counting lift
    set C' : Set I.G.Mt := I.G.comp ⁻¹' I.G.completeC with hC'
    have hC'm : MeasurableSet C' := I.G.measurable_comp I.G.measurableSet_completeC
    have hRwc := I.measurable_Rwc v.2
    have hBt : MeasurableSet (I.G.pr ⁻¹' B) := I.G.pr_cont.measurable hB
    have hlR : ((I.G.lift μ).restrict C').map (I.G.Rwc v) = (I.G.lift μ).restrict C' := by
      calc ((I.G.lift μ).restrict C').map (I.G.Rwc v)
          = ((I.G.lift μ).restrict C').map (I.G.Rw v) := by
            refine Measure.map_congr ?_
            filter_upwards [ae_restrict_mem hC'm] with p hp
            exact I.G.Rwc_of_complete hp
        _ = (I.G.lift μ).restrict C' := I.lift_R v v.2
    set Aset : Set I.G.Mt := I.G.Rwc v ⁻¹' (I.G.pr ⁻¹' B) ∩ C' with hAset
    have hAm : MeasurableSet Aset := (hRwc hBt).inter hC'm
    have hA0 : I.G.lift μ Aset = 0 := by
      have h1 : ((I.G.lift μ).restrict C').map (I.G.Rwc v) (I.G.pr ⁻¹' B) =
          ((I.G.lift μ).restrict C') (I.G.pr ⁻¹' B) := by rw [hlR]
      rw [Measure.map_apply hRwc hBt, Measure.restrict_apply (hRwc hBt),
        Measure.restrict_apply hBt] at h1
      rw [hAset, h1]
      refine measure_mono_null inter_subset_left ?_
      rw [I.G.lift_apply μ _ hBt]
      have hnot : ∀ᵐ x ∂μ, x ∉ B := measure_eq_zero_iff_ae_notMem.1 hB0
      refine (lintegral_congr_ae (hnot.mono fun x hx => ?_)).trans lintegral_zero
      have he : I.G.pr ⁻¹' {x} ∩ I.G.pr ⁻¹' B = ∅ := by
        ext p
        simp only [mem_inter_iff, mem_preimage, mem_singleton_iff, mem_empty_iff_false,
          iff_false, not_and]
        intro h
        rw [h]
        exact hx
      simp only [he, Set.encard_empty]
      rfl
    set D : Set (unitAreaLocus A) := μ.support ∩ (I.G.sec ⁻¹' Aset) with hD
    have hDm : MeasurableSet D :=
      Measure.isClosed_support.measurableSet.inter (I.G.sec_meas hAm)
    have hD0 : μ D = 0 := by
      refine le_antisymm ?_ zero_le
      rw [← lintegral_indicator_one hDm, ← hA0, I.G.lift_apply μ _ hAm]
      refine lintegral_mono fun x => ?_
      by_cases hx : x ∈ D
      · rw [indicator_of_mem hx, Pi.one_apply]
        have hne : (I.G.pr ⁻¹' {x} ∩ Aset).Nonempty :=
          ⟨I.G.sec x, by simpa using I.G.pr_sec _ hx.1, hx.2⟩
        have h1 : (1 : ℕ∞) ≤ (I.G.pr ⁻¹' {x} ∩ Aset).encard :=
          Set.one_le_encard_iff_nonempty.2 hne
        calc (1 : ℝ≥0∞) = ((1 : ℕ∞) : ℝ≥0∞) := by simp
          _ ≤ _ := ENat.toENNReal_le.2 h1
      · rw [indicator_of_notMem hx]
        exact zero_le
    refine measure_mono_null (t := D ∪ (μ.supportᶜ ∪ {x | I.G.sec x ∉ I.G.Ecs})) ?_ ?_
    · intro x hx
      by_cases h1 : x ∈ μ.support
      · by_cases h2 : I.G.sec x ∈ I.G.Ecs
        · left
          refine ⟨h1, ?_, I.G.mem_complete_of_Ecs h2⟩
          have hx' : I.G.pr (I.G.RwI v (I.G.sec x)) ∈ B := by
            rw [hF] at hx; exact hx
          rw [I.G.RwI_of_mem v h2] at hx'
          show I.G.pr (I.G.Rwc v (I.G.sec x)) ∈ B
          rw [I.G.Rwc_of_complete (I.G.mem_complete_of_Ecs h2)]
          exact hx'
        · exact Or.inr (Or.inr h2)
      · exact Or.inr (Or.inl h1)
    · refine measure_union_null hD0 (measure_union_null Measure.measure_compl_support ?_)
      exact measure_eq_zero_iff_ae_notMem.2 (hμE.mono fun x hx h => h hx)
  -- the lifted label
  obtain ⟨ηI, hηI⟩ : ∃ ηI : Measure I.G.MtI, ηI = η.map F := ⟨_, rfl⟩
  have hηIp : IsProbabilityMeasure ηI := by rw [hηI]; infer_instance
  have hηE : ∀ᵐ p ∂ηI, p ∈ (I.G.Ecs : Set I.G.MtI) := by
    rw [hηI]
    refine (ae_map_iff hFm.aemeasurable hEm).2 ?_
    filter_upwards [hgood, hC] with x hx hxC
    rw [hF]
    exact hsecE x hx hxC
  have hηU : ∀ t : ℝ, ηI.map (fun p => SL2.uSL t • p) = ηI := by
    intro t
    ext S hS
    rw [Measure.map_apply (I.G.measurable_smulI _) hS, hηI,
      Measure.map_apply hFm (I.G.measurable_smulI _ hS), Measure.map_apply hFm hS]
    conv_rhs => rw [← hU t, Measure.map_apply (hsmulX _) (hFm hS)]
    refine measure_congr ?_
    filter_upwards [hgood] with x hx
    have hx' : SL2.uSL t • x ∈ I.G.good := (I.G.smul_mem_good_iff _ x).2 hx
    rw [hF]
    show SL2.uSL t • I.G.sec x ∈ S ↔ I.G.sec (SL2.uSL t • x) ∈ S
    refine I.G.mem_iff_of_pr_eq hS ?_ ?_
    · rw [I.G.pr_smul, I.G.pr_sec _ hx.2, I.G.pr_sec _ hx'.2]
    · rw [I.G.pr_smul, I.G.pr_sec _ hx.2]; exact hx'.1
  set w : I.G.V.K := ⟨z, hz⟩ with hw
  have hstabI : ηI.map (fun p => SL2.aSL s • I.G.RI w p) = ηI := by
    have hFd : Measurable fun x : unitAreaLocus A => SL2.aSL s • R.map x :=
      (hsmulX _).comp R.measurable_map
    have hgood2 : ∀ᵐ x ∂η, SL2.aSL s • R.map x ∈ I.G.good := by
      have h1 : ∀ᵐ y ∂(η.map fun x => SL2.aSL s • R.map x), y ∈ I.G.good := by
        rw [hstab]; exact hgood
      exact ae_of_ae_map hFd.aemeasurable h1
    have hm : Measurable fun p : I.G.MtI => SL2.aSL s • I.G.RI w p :=
      (I.G.measurable_smulI _).comp (I.measurable_RI hdeck w)
    ext S hS
    rw [Measure.map_apply hm hS, hηI, Measure.map_apply hFm (hm hS), Measure.map_apply hFm hS]
    conv_rhs => rw [← hstab, Measure.map_apply hFd (hFm hS)]
    refine measure_congr ?_
    filter_upwards [hgood, hC, hgood2] with x hx hxC hx2
    have hsx := hsecE x hx hxC
    have hRd : R.map x = I.G.pr (I.G.Rw z (I.G.sec x)) := by
      have := R.map_pr (I.G.mem_complete_of_Ecs hsx) (by rw [I.G.pr_sec _ hx.2]; exact hx.1)
      rwa [I.G.pr_sec _ hx.2] at this
    rw [hF]
    show SL2.aSL s • I.G.RwI w (I.G.sec x) ∈ S ↔ I.G.sec (SL2.aSL s • R.map x) ∈ S
    rw [I.G.RwI_of_mem w hsx]
    refine I.G.mem_iff_of_pr_eq hS ?_ ?_
    · rw [I.G.pr_smul, I.G.pr_sec _ hx2.2, hRd]
    · rw [I.G.pr_smul, ← hRd]; exact hx2.1
  have hgenI : ∀ f : unitAreaLocus A →ᵇ ℝ, Tendsto (fun T : ℝ => (∫ t in (0 : ℝ)..T,
      ∫ p, f (I.G.prI (SL2.aSL (-t) • p)) ∂ηI) / T) atTop (𝓝 (∫ x, f x ∂μ)) := by
    intro f
    refine (hgen f).congr fun T => ?_
    congr 1
    refine intervalIntegral.integral_congr fun t _ => ?_
    have hmeas : Measurable fun p : I.G.MtI => f (I.G.prI (SL2.aSL (-t) • p)) :=
      f.continuous.measurable.comp (I.G.measurable_prI'.comp (I.G.measurable_smulI _))
    rw [hηI, integral_map hFm.aemeasurable hmeas.aestronglyMeasurable]
    refine integral_congr_ae (hgood.mono fun x hx => ?_)
    rw [hF]
    show f (SL2.aSL (-t) • x) = f (I.G.pr (SL2.aSL (-t) • I.G.sec x))
    rw [I.G.pr_smul, I.G.pr_sec _ hx.2]
  -- the identities of the relative translations on `Ecs`
  have hRw0 : ∀ p : I.G.Mt, I.G.comp p ∈ I.G.completeC → I.G.Rw 0 p = p := by
    intro p hp
    have := congrFun I.G.Rwc_zero p
    rwa [I.G.Rwc_of_complete hp] at this
  have hEa : ∀ t : ℝ, ∀ p ∈ (I.G.Ecs : Set I.G.MtI), SL2.aSL t • p ∈ (I.G.Ecs : Set I.G.MtI) :=
    fun t p hp => I.G.aSL_mem_Ecs t hp
  have hER : ∀ v : I.G.V.K, ∀ p ∈ (I.G.Ecs : Set I.G.MtI),
      I.G.RI v p ∈ (I.G.Ecs : Set I.G.MtI) := by
    intro v p hp
    show I.G.RwI v p ∈ I.G.Ecs
    rw [I.G.RwI_of_mem v hp]
    exact I.G.Rw_mem_Ecs hdeck v hp
  have hR0 : ∀ p ∈ (I.G.Ecs : Set I.G.MtI), I.G.RI 0 p = p := by
    intro p hp
    show I.G.RwI 0 p = p
    rw [I.G.RwI_of_mem 0 hp]
    exact hRw0 p (I.G.mem_complete_of_Ecs hp)
  have hRadd : ∀ (v v' : I.G.V.K), ∀ p ∈ (I.G.Ecs : Set I.G.MtI),
      I.G.RI (v + v') p = I.G.RI v (I.G.RI v' p) := by
    intro v v' p hp
    show I.G.RwI (v + v') p = I.G.RwI v (I.G.RwI v' p)
    have hp' := I.G.Rw_mem_Ecs hdeck v' hp
    rw [I.G.RwI_of_mem _ hp, I.G.RwI_of_mem _ hp, I.G.RwI_of_mem _ hp']
    have h := congrFun (I.G.Rwc_add v.2 v'.2) p
    simp only [Function.comp_apply] at h
    rw [I.G.Rwc_of_complete (I.G.mem_complete_of_Ecs hp),
      I.G.Rwc_of_complete (I.G.mem_complete_of_Ecs hp),
      I.G.Rwc_of_complete (I.G.mem_complete_of_Ecs hp')] at h
    simpa using h
  have hRa : ∀ (t : ℝ) (v : I.G.V.K), ∀ p ∈ (I.G.Ecs : Set I.G.MtI),
      SL2.aSL t • I.G.RI v p = I.G.RI (Real.exp t • v) (SL2.aSL t • p) := by
    intro t v p hp
    show SL2.aSL t • I.G.RwI v p = I.G.RwI (Real.exp t • v) (SL2.aSL t • p)
    rw [I.G.RwI_of_mem _ hp, I.G.RwI_of_mem _ (I.G.aSL_mem_Ecs t hp)]
    exact (I.G.Rw_aSL (I.G.mem_complete_of_Ecs hp) v.2 t).symm
  have hRu : ∀ (t : ℝ) (v : I.G.V.K), ∀ p ∈ (I.G.Ecs : Set I.G.MtI),
      SL2.uSL t • I.G.RI v p = I.G.RI v (SL2.uSL t • p) := by
    intro t v p hp
    show SL2.uSL t • I.G.RwI v p = I.G.RwI v (SL2.uSL t • p)
    rw [I.G.RwI_of_mem _ hp, I.G.RwI_of_mem _ (I.G.uSL_mem_Ecs t hp)]
    exact (I.G.Rw_uSL (I.G.mem_complete_of_Ecs hp) v.2 t).symm
  have hRc : ∀ v : I.G.V.K, ∀ p ∈ (I.G.Ecs : Set I.G.MtI),
      Tendsto (fun ε : ℝ => I.G.prI (I.G.RI (ε • v) p)) (𝓝 0) (𝓝 (I.G.prI p)) := by
    intro v p hp
    have hc : Continuous fun ε : ℝ => I.G.Rw (ε • (v : Fin I.G.V.dV → ℝ)) p :=
      I.R_cont.comp_continuous ((continuous_id.smul continuous_const).prodMk continuous_const)
        fun ε => ⟨I.G.V.K.smul_mem ε v.2, I.G.mem_complete_of_Ecs hp⟩
    have h1 := (I.G.pr_cont.tendsto _).comp (hc.tendsto 0)
    rw [zero_smul, hRw0 p (I.G.mem_complete_of_Ecs hp)] at h1
    refine h1.congr fun ε => ?_
    show I.G.pr (I.G.Rw (ε • (v : Fin I.G.V.dV → ℝ)) p) = I.G.pr (I.G.RwI (ε • v) p)
    rw [I.G.RwI_of_mem _ hp]
    rfl
  have hext : ∀ ν : Measure (unitAreaLocus A), IsProbabilityMeasure ν →
      (∀ t, ν.map (fun x => SL2.uSL t • x) = ν) → ν ≪ μ → ν = μ :=
    fun ν _ hνU hac => eq_of_horocycle_invariant μ hμ herg ν hac hνU
  have key := Sec7c.map_proj_eq_of_stabilizer_ae (X := unitAreaLocus A) (Z := I.G.MtI)
    (K := I.G.V.K) I.G.measurable_smulI I.G.prI I.G.measurable_prI'
    (fun h p => I.G.pr_smul h p) I.G.RI (I.measurable_RI hdeck) (I.G.Ecs : Set I.G.MtI) hEm
    hEa hER hR0 hRadd hRa hRu hRc μ hext hdom ηI hηE hηU hgenI hs w hstabI
  apply hexc
  rw [← key, hηI, Measure.map_map I.G.measurable_prI' hFm]
  refine Measure.map_congr (hgood.mono fun x hx => ?_)
  rw [hF]
  show x = I.G.pr (I.G.sec x)
  rw [I.G.pr_sec _ hx.2]

end StratumInputs

end Thm18

end RationalBilliards
