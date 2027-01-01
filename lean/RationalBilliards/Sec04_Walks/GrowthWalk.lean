/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec04_Walks.WalkConcentration
import RationalBilliards.Sec04_Walks.WalkIdentify

/-!
# The growth lemma: forward walk form

Let `SL(2, ℝ)` act on a separable metric space `Z` (in the paper: the bundle of `l`-planes over
an affine invariant manifold), and let `c` be a continuous additive cocycle over the action (the
logarithmic volume of the transported plane) which is bounded on the steps `a_1` and `u_s`,
`|s| ≤ 2`.  The data are collected in the structure `GrowthSetup`, together with height
functions satisfying a drift inequality.

The bounded walk makes the steps `z ↦ a_1 u_s z` with `s` uniform on `[-2, 2]`; after `N` steps
the state is `a_N u_{R_N} z` (`stepProd_eq`), and the additive functional of the walk with
increment `c (a_1 u_s)` is `c (a_N u_{R_N}) z` (`GrowthSetup.walkSum_toWalkSetup`), by the
cocycle identity.

The main result `GrowthSetup.growth_walk` assembles three earlier results:

* `WalkSetup.concentration`: the additive functional concentrates exponentially around `NΛ`
  as soon as every stationary measure avoiding `{f a = ∞}` has mean increment `Λ`;
* `stationary_invariant`: stationary measures are invariant under `U` and `a_1`;
* `integral_step_cocycle_eq`: for such measures the mean increment is the almost sure growth
  rate of `c` along `a_n`.

A technical point: `WalkSetup` wants a walk which is continuous and bounded for *all* steps
`s ∈ ℝ`, while the cocycle is only bounded for `|s| ≤ 2`.  So the step `s` is truncated to
`[-2, 2]` (`clamp2`); this changes nothing almost surely, as `unifStep` is carried by
`[-2, 2]` (`ae_clamp2_seq_eq`, `lintegral_clamp2_seq`).
-/

open MeasureTheory Filter Topology
open scoped ENNReal MatrixGroups

namespace RationalBilliards

/-! ### Truncation of the steps -/

/-- truncation to `[-2, 2]` -/
noncomputable def clamp2 (s : ℝ) : ℝ := max (-2) (min 2 s)

lemma clamp2_mem (s : ℝ) : clamp2 s ∈ Set.Icc (-2 : ℝ) 2 :=
  ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

lemma clamp2_of_mem {s : ℝ} (hs : s ∈ Set.Icc (-2 : ℝ) 2) : clamp2 s = s := by
  rw [clamp2, min_eq_right hs.2, max_eq_right hs.1]

lemma continuous_clamp2 : Continuous clamp2 :=
  continuous_const.max (continuous_const.min continuous_id)

/-- almost every sequence of steps is unchanged by the truncation -/
lemma ae_clamp2_seq_eq :
    ∀ᵐ s ∂(Measure.infinitePi fun _ : ℕ => unifStep), (fun i => clamp2 (s i)) = s := by
  have h : ∀ᵐ s ∂(Measure.infinitePi fun _ : ℕ => unifStep),
      ∀ i : ℕ, s i ∈ Set.Icc (-2 : ℝ) 2 := by
    rw [ae_all_iff]
    intro i
    have h := ae_unifStep_mem
    rw [← Measure.infinitePi_map_eval (fun _ : ℕ => unifStep) i] at h
    have hm : AEMeasurable (fun s : ℕ → ℝ => s i) (Measure.infinitePi fun _ : ℕ => unifStep) :=
      (measurable_pi_apply i).aemeasurable
    exact (ae_map_iff hm (p := fun a : ℝ => a ∈ Set.Icc (-2 : ℝ) 2) measurableSet_Icc).1 h
  filter_upwards [h] with s hs
  funext i
  exact clamp2_of_mem (hs i)

/-- The truncation of the steps does not change integrals over the sequence of steps.  (With
`F s = f (stepProd m s • z)` this reduces the field `GrowthSetup.drift` to the drift inequality
for the untruncated walk.) -/
lemma lintegral_clamp2_seq (F : (ℕ → ℝ) → ℝ≥0∞) :
    ∫⁻ s, F (fun i => clamp2 (s i)) ∂(Measure.infinitePi fun _ : ℕ => unifStep) =
      ∫⁻ s, F s ∂(Measure.infinitePi fun _ : ℕ => unifStep) := by
  refine lintegral_congr_ae ?_
  filter_upwards [ae_clamp2_seq_eq] with s hs
  rw [hs]

/-! ### The setup -/

/-- The data for the growth lemma: an action of `SL(2, ℝ)` on a separable metric space `Z`
(in the paper: the bundle of `l`-planes), an additive cocycle `c` (the logarithmic volume of the
transported plane), and height functions. -/
structure GrowthSetup (Z ι : Type*) [MetricSpace Z] [SecondCountableTopology Z]
    [MeasurableSpace Z] [BorelSpace Z] [MulAction SL(2, ℝ) Z] where
  /-- every group element acts continuously -/
  act_cont : ∀ g : SL(2, ℝ), Continuous fun z : Z => g • z
  /-- the unipotent flow is jointly continuous -/
  act_cont_u : Continuous fun p : ℝ × Z => SL2.uSL p.1 • p.2
  /-- the additive cocycle -/
  c : SL(2, ℝ) → Z → ℝ
  c_mul : ∀ g h z, c (g * h) z = c g (h • z) + c h z
  c_cont : ∀ g : SL(2, ℝ), Continuous (c g)
  c_cont_u : Continuous fun p : ℝ × Z => c (SL2.uSL p.1) p.2
  /-- a bound for the cocycle on the steps of the walk -/
  Cc : ℝ
  c_bdd_u : ∀ s ∈ Set.Icc (-2 : ℝ) 2, ∀ z, |c (SL2.uSL s) z| ≤ Cc
  c_bdd_a : ∀ z, |c (SL2.aSL 1) z| ≤ Cc
  /-- the height functions -/
  f : ι → Z → ℝ≥0∞
  f_lsc : ∀ (a : ι) (L : ℝ≥0∞), IsOpen {z | L < f a z}
  /-- the index of a proper height function -/
  a₀ : ι
  f_proper : ∀ L : ℝ≥0∞, L ≠ ∞ → IsCompact {z | f a₀ z ≤ L}
  /-- the drift inequality for `m` steps of the walk `z ↦ a_1 u_s z`, `s` uniform on `[-2, 2]` -/
  drift : ∀ a : ι, ∃ m : ℕ, 1 ≤ m ∧ ∃ B : ℝ≥0∞, B ≠ ∞ ∧ ∀ z : Z,
    ∫⁻ s, f a (stepProd m (fun i => clamp2 (s i)) • z)
      ∂(Measure.infinitePi fun _ : ℕ => unifStep) ≤ f a z / 4 + B

/-- the walk with steps `z ↦ a_1 u_{clamp2 s} z` is the action of `stepProd` -/
private lemma walk_step {Z : Type*} [MulAction SL(2, ℝ) Z] (j : ℕ) (s : ℕ → ℝ) (z : Z) :
    walk (fun (s : ℝ) (z : Z) => (SL2.aSL 1 * SL2.uSL (clamp2 s)) • z) j s z =
      stepProd j (fun i => clamp2 (s i)) • z := by
  induction j with
  | zero => simp [stepProd]
  | succ j ih => rw [walk_succ, ih, stepProd, mul_smul _ (stepProd j _)]

/-- the truncated step, as a continuous map of the pair -/
private lemma continuous_clamp_pair {Z : Type*} [TopologicalSpace Z] :
    Continuous fun p : ℝ × Z => (clamp2 p.1, p.2) :=
  (continuous_clamp2.comp continuous_fst).prodMk continuous_snd

namespace GrowthSetup

variable {Z ι : Type*} [MetricSpace Z] [SecondCountableTopology Z] [MeasurableSpace Z]
  [BorelSpace Z] [MulAction SL(2, ℝ) Z] (G : GrowthSetup Z ι)

/-- the associated walk: steps `s ∈ ℝ` with law `unifStep`, `T s z = (a_1 u_{clamp2 s}) • z`,
increment `φ s z = c (a_1 u_{clamp2 s}) z` -/
noncomputable def toWalkSetup : WalkSetup Z ℝ ι where
  σ := unifStep
  prob := inferInstance
  T := fun s z => (SL2.aSL 1 * SL2.uSL (clamp2 s)) • z
  T_cont := by
    simp only [mul_smul]
    have h := (G.act_cont (SL2.aSL 1)).comp (G.act_cont_u.comp (continuous_clamp_pair (Z := Z)))
    simp only [Function.comp_def] at h
    exact h
  φ := fun s z => G.c (SL2.aSL 1 * SL2.uSL (clamp2 s)) z
  φ_cont := by
    simp only [G.c_mul]
    have h1 := (G.c_cont (SL2.aSL 1)).comp (G.act_cont_u.comp (continuous_clamp_pair (Z := Z)))
    have h2 := G.c_cont_u.comp (continuous_clamp_pair (Z := Z))
    simp only [Function.comp_def] at h1 h2
    exact h1.add h2
  Cφ := 2 * G.Cc
  φ_bdd := fun s z => by
    rw [G.c_mul]
    have h1 := G.c_bdd_a (SL2.uSL (clamp2 s) • z)
    have h2 := G.c_bdd_u (clamp2 s) (clamp2_mem s) z
    calc |G.c (SL2.aSL 1) (SL2.uSL (clamp2 s) • z) + G.c (SL2.uSL (clamp2 s)) z|
        ≤ |G.c (SL2.aSL 1) (SL2.uSL (clamp2 s) • z)| + |G.c (SL2.uSL (clamp2 s)) z| :=
          abs_add_le _ _
      _ ≤ 2 * G.Cc := by linarith
  f := G.f
  f_lsc := G.f_lsc
  a₀ := G.a₀
  f_proper := G.f_proper
  drift := fun a => by
    simp only [walk_step]
    exact G.drift a

lemma walk_toWalkSetup (j : ℕ) (s : ℕ → ℝ) (z : Z) :
    walk G.toWalkSetup.T j s z = stepProd j (fun i => clamp2 (s i)) • z :=
  walk_step j s z

/-- the cocycle vanishes at the identity -/
lemma c_one (z : Z) : G.c 1 z = 0 := by
  have h := G.c_mul 1 1 z
  rw [one_mul, one_smul] at h
  linarith

/-- the additive functional of the walk is the cocycle along the product of the steps -/
lemma walkSum_toWalkSetup (N : ℕ) (s : ℕ → ℝ) (z : Z) :
    walkSum G.toWalkSetup.T G.toWalkSetup.φ N s z =
      G.c (stepProd N (fun i => clamp2 (s i))) z := by
  induction N with
  | zero => simp [stepProd, G.c_one]
  | succ N ih =>
    rw [walkSum_succ, ih, walk_toWalkSetup, stepProd, G.c_mul _ (stepProd N _), add_comm]
    rfl

/-- **Growth lemma, forward walk form.**  Suppose that every probability measure on `Z` that is
invariant under `U` and `a_1` and gives no mass to the sets `{f a = ∞}` has almost sure diagonal
growth rate `Λ`.  Then `c (a_N u_{R_N}) z` is within `εN` of `NΛ` outside a set of probability
`C e^{-cN}`, uniformly in `N` and in the admissible starting distribution. -/
theorem growth_walk (Λ : ℝ)
    (hrate : ∀ ν : Measure Z, IsProbabilityMeasure ν →
      (∀ t : ℝ, ν.map (fun z => SL2.uSL t • z) = ν) → ν.map (fun z => SL2.aSL 1 • z) = ν →
      (∀ a, ν {z | G.f a z = ∞} = 0) →
      ∀ᵐ z ∂ν, Tendsto (fun n : ℕ => G.c (SL2.aSL n) z / n) atTop (𝓝 Λ))
    {ε : ℝ} (hε : 0 < ε) (Cb : ι → ℝ≥0∞) (hCb : ∀ a, Cb a ≠ ∞) :
    ∃ C c : ℝ, 0 < c ∧ ∀ (N : ℕ) (ν : Measure Z), IsProbabilityMeasure ν →
      G.toWalkSetup.Admissible Cb N ν →
      (G.toWalkSetup.law ν).real
        {p | ε * N < |G.c (SL2.aSL N * SL2.uSL (shearSum N (fun i => clamp2 (p.1 i)))) p.2
          - N * Λ|} ≤ C * Real.exp (-c * N) := by
  have hmeas : ∀ g : SL(2, ℝ), Measurable fun z : Z => g • z := fun g =>
    (G.act_cont g).measurable
  have hmeas_u : Measurable fun p : ℝ × Z => SL2.uSL p.1 • p.2 := G.act_cont_u.measurable
  have hstat : ∀ ν : Measure Z, IsProbabilityMeasure ν → G.toWalkSetup.IsStationary ν →
      (∀ a, ν {z | G.toWalkSetup.f a z = ∞} = 0) → ∫ z, G.toWalkSetup.D₁ z ∂ν = Λ := by
    intro ν hν hst havoid
    -- the truncation is invisible to the stationarity equation
    have hmem : ∀ᵐ p ∂(unifStep.prod ν), p.1 ∈ Set.Icc (-2 : ℝ) 2 :=
      (Measure.quasiMeasurePreserving_fst (μ := unifStep) (ν := ν)).ae ae_unifStep_mem
    have hae : (fun p : ℝ × Z => (SL2.aSL 1 * SL2.uSL p.1) • p.2) =ᵐ[unifStep.prod ν]
        fun p : ℝ × Z => (SL2.aSL 1 * SL2.uSL (clamp2 p.1)) • p.2 := by
      filter_upwards [hmem] with p hp
      rw [clamp2_of_mem hp]
    have hst' : (unifStep.prod ν).map (fun p : ℝ × Z => (SL2.aSL 1 * SL2.uSL p.1) • p.2) = ν := by
      rw [Measure.map_congr hae]
      exact hst
    obtain ⟨hU, hA⟩ := stationary_invariant hmeas hmeas_u ν hst'
    have hr := hrate ν hν hU hA havoid
    have key := integral_step_cocycle_eq hmeas hmeas_u ν hU hA G.c G.c_mul
      (fun g => (G.c_cont g).measurable) G.c_cont_u.measurable G.c_bdd_u G.c_bdd_a hr
    rw [← key]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    change ∫ s, G.c (SL2.aSL 1 * SL2.uSL (clamp2 s)) z ∂unifStep =
      ∫ s, G.c (SL2.aSL 1 * SL2.uSL s) z ∂unifStep
    refine integral_congr_ae ?_
    filter_upwards [ae_unifStep_mem] with s hs
    rw [clamp2_of_mem hs]
  obtain ⟨C, c, hc, h⟩ := G.toWalkSetup.concentration Λ hstat hε Cb hCb
  refine ⟨C, c, hc, fun N ν hν hadm => ?_⟩
  have h' := h N ν hν hadm
  simp only [walkSum_toWalkSetup, stepProd_eq] at h'
  exact h'

end GrowthSetup

end RationalBilliards
