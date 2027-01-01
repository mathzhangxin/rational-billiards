/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec04_Walks.GrowthBackward
import RationalBilliards.Sec04_Walks.GrowthNorm
import RationalBilliards.Sec05_Flags.PlaneBundle

/-!
# Section 5: backward rates of volumes and of exterior norms (Proposition 5.3 (ii))

Let `B : PlaneBundle Ω Z ι d k` be the bundle of `k`-planes over the base `Ω`, with growth rate
`Λ` (`PlaneBundle.HasRate`), and let `ρ` be a probability measure on the base whose push-backs
`(a_{-s})_* ρ` have uniformly bounded mean heights (`PlaneBundle.HeightBound`, equation (4.4) of
the paper).  This file proves part (ii) of Proposition 5.3:

* `backward_volume_bound`, `ae_tendsto_backward_volume`: on every `U`-invariant lift `ν` of `ρ`
  to the bundle of planes, the backward logarithmic volume `c (a_{-N}) z` is within `εN` of
  `-NΛ` outside a set of probability `C e^{-cN}`, hence it is `-NΛ + o(N)` almost surely;
* `backward_norm_bound`, `ae_tendsto_backward_norm`: if `ρ` is `U`-invariant, the logarithm of
  the norm of `∧^k A (a_{-N}, x)` is within `εN` of `NΛ` outside a set of probability
  `C e^{-cN}`, hence it is `NΛ + o(N)` almost surely.

Everything is bookkeeping around the growth lemma (`GrowthSetup.growth_backward`,
`GrowthSetup.growth_norm`):

* the push-back `(a_{-N})_* ν` of a `U`-invariant measure is `U`-invariant
  (`map_aSL_invariant`), so the state of the bounded walk started from it has, at step `j`, the
  law `(a_{-(N-j)})_* ν` (`GrowthSetup.map_endpoint_of_invariant`); its mean heights are those
  of `(a_{-(N-j)})_* ρ`, which gives admissibility (`admissible_of_heightBound`,
  `lintegral_base_walk`);
* the exponential bounds are summable, so the almost sure statements follow from the
  Borel–Cantelli lemma.

The events for the exterior norms are not known to be measurable (the norm is a supremum over
all frames), so the bounds are for the outer measure; Borel–Cantelli needs no measurability.
-/

open MeasureTheory Filter Topology
open scoped ENNReal MatrixGroups

namespace RationalBilliards

/-! ### Measures and the diagonal flow -/

section Flow

variable {X : Type*} [MeasurableSpace X] [MulAction SL(2, ℝ) X]

/-- two successive push-forwards by diagonal elements -/
private lemma map_aSL_map_aSL (hX : ∀ g : SL(2, ℝ), Measurable fun x : X => g • x)
    (ν : Measure X) (r s : ℝ) :
    (ν.map fun x => SL2.aSL r • x).map (fun x => SL2.aSL s • x) =
      ν.map fun x => SL2.aSL (s + r) • x := by
  rw [Measure.map_map (hX _) (hX _)]
  congr 1
  funext x
  simp only [Function.comp_apply, ← mul_smul, SL2.aSL_mul]

/-- the push-forward by a diagonal element, on a set which need not be measurable -/
private lemma map_aSL_apply (hX : ∀ g : SL(2, ℝ), Measurable fun x : X => g • x)
    (ν : Measure X) (r : ℝ) (S : Set X) :
    (ν.map fun x => SL2.aSL r • x) S = ν ((fun x => SL2.aSL r • x) ⁻¹' S) := by
  let φ : X ≃ᵐ X :=
    { toFun := fun x => SL2.aSL r • x
      invFun := fun x => SL2.aSL (-r) • x
      left_inv := fun x => by
        change SL2.aSL (-r) • SL2.aSL r • x = x
        rw [← mul_smul, SL2.aSL_mul, neg_add_cancel, SL2.aSL_zero, one_smul]
      right_inv := fun x => by
        change SL2.aSL r • SL2.aSL (-r) • x = x
        rw [← mul_smul, SL2.aSL_mul, add_neg_cancel, SL2.aSL_zero, one_smul]
      measurable_toFun := hX _
      measurable_invFun := hX _ }
  exact φ.map_apply (μ := ν) S

private lemma cast_sub_eq {j N : ℕ} (hj : j ≤ N) :
    (j : ℝ) + -(N : ℝ) = -(((N - j : ℕ) : ℝ)) := by
  rw [Nat.cast_sub hj]
  ring

end Flow

/-! ### Borel–Cantelli -/

/-- If, for every `ε > 0`, the deviation `|F N x - N L| > ε N` has exponentially small (outer)
probability, then `F N x / N → L` almost surely. -/
private lemma ae_tendsto_div_of_exp_bound {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsFiniteMeasure μ] (F : ℕ → X → ℝ) (L : ℝ)
    (h : ∀ ε : ℝ, 0 < ε → ∃ C c : ℝ, 0 < c ∧ ∀ N : ℕ,
      μ.real {x | ε * N < |F N x - N * L|} ≤ C * Real.exp (-c * N)) :
    ∀ᵐ x ∂μ, Tendsto (fun N : ℕ => F N x / N) atTop (𝓝 L) := by
  have hm : ∀ m : ℕ, ∀ᵐ x ∂μ, ∀ᶠ N : ℕ in atTop,
      ¬ (1 / ((m : ℝ) + 1) * N < |F N x - N * L|) := by
    intro m
    obtain ⟨C, c, hc, hb⟩ := h (1 / ((m : ℝ) + 1)) (by positivity)
    have hr0 : 0 ≤ Real.exp (-c) := (Real.exp_pos _).le
    have hr1 : Real.exp (-c) < 1 := by
      rw [Real.exp_lt_one_iff]
      linarith
    have hsum : Summable fun N : ℕ => |C| * Real.exp (-c) ^ N :=
      (summable_geometric_of_lt_one hr0 hr1).mul_left _
    have hle : ∀ N : ℕ, μ {x | 1 / ((m : ℝ) + 1) * N < |F N x - N * L|} ≤
        ENNReal.ofReal (|C| * Real.exp (-c) ^ N) := by
      intro N
      rw [← ofReal_measureReal (measure_ne_top _ _)]
      refine ENNReal.ofReal_le_ofReal ((hb N).trans ?_)
      rw [← Real.exp_natCast_mul, mul_comm (N : ℝ)]
      exact mul_le_mul_of_nonneg_right (le_abs_self C) (Real.exp_pos _).le
    have hfin : ∑' N : ℕ, μ {x | 1 / ((m : ℝ) + 1) * N < |F N x - N * L|} ≠ ∞ := by
      refine ne_top_of_le_ne_top ?_ (tsum_le_tsum hle)
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun N => by positivity) hsum]
      exact ENNReal.ofReal_ne_top
    exact ae_eventually_notMem hfin
  rw [← ae_all_iff] at hm
  filter_upwards [hm] with x hx
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨m, hmε⟩ := exists_nat_one_div_lt hε
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 (hx m)
  refine ⟨max N₀ 1, fun n hn => ?_⟩
  have hn0 : (0 : ℝ) < n := by
    have : 1 ≤ n := (le_max_right _ _).trans hn
    exact_mod_cast this
  have h1 := not_lt.1 (hN₀ n ((le_max_left _ _).trans hn))
  rw [Real.dist_eq]
  have e : F n x / n - L = (F n x - n * L) / n := by
    field_simp
  rw [e, abs_div, abs_of_pos hn0, div_lt_iff₀ hn0]
  nlinarith

namespace PlaneBundle

variable {Ω Z ι : Type*} [MetricSpace Ω] [MeasurableSpace Ω] [BorelSpace Ω]
  [MulAction SL(2, ℝ) Ω] [MetricSpace Z] [SecondCountableTopology Z] [MeasurableSpace Z]
  [BorelSpace Z] [MulAction SL(2, ℝ) Z] {d k : ℕ} (B : PlaneBundle Ω Z ι d k)

/-! ### The cocycle -/

lemma A_isUnit_det (g : SL(2, ℝ)) (x : Ω) : IsUnit (B.A g x).det :=
  cocycle_isUnit_det B.A_mul B.A_one g x

/-- the cocycle on a coordinate section -/
lemma c_sec (S : {S : Finset (Fin d) // S.card = k}) (g : SL(2, ℝ)) (x : Ω) :
    B.c g (B.sec S x) =
      logJac (B.A g x) ((1 : Matrix (Fin d) (Fin d) ℝ).submatrix id (subsetEmb S)) := by
  obtain ⟨c, hc, hf⟩ := B.frame_sec S x
  rw [B.c_eq, B.π_sec, hf, logJac_mul_right (B.A_isUnit_det g x) _ hc]

/-! ### Invariance and heights -/

/-- the push-forward of a `U`-invariant measure by a diagonal element is `U`-invariant -/
lemma map_aSL_invariant {X : Type*} [MeasurableSpace X] [MulAction SL(2, ℝ) X]
    (hX : ∀ g : SL(2, ℝ), Measurable fun x : X => g • x) (ν : Measure X)
    (hν : ∀ t : ℝ, ν.map (fun x => SL2.uSL t • x) = ν) (r : ℝ) (t : ℝ) :
    (ν.map fun x => SL2.aSL r • x).map (fun x => SL2.uSL t • x) =
      ν.map fun x => SL2.aSL r • x := by
  rw [Measure.map_map (hX _) (hX _)]
  have e : ((fun x : X => SL2.uSL t • x) ∘ fun x : X => SL2.aSL r • x) =
      (fun x : X => SL2.aSL r • x) ∘ fun x : X => SL2.uSL (Real.exp (-2 * r) * t) • x := by
    funext x
    simp only [Function.comp_apply, ← mul_smul, SL2.uSL_mul_aSL]
  rw [e, ← Measure.map_map (hX _) (hX _), hν]

/-- the walk on the base started from a `U`-invariant law `ρ₀`: the mean of a height at step `j`
is its mean under `(a_j)_* ρ₀` -/
theorem lintegral_base_walk (ρ₀ : Measure Ω) [IsProbabilityMeasure ρ₀]
    (hρ₀ : ∀ t : ℝ, ρ₀.map (fun x => SL2.uSL t • x) = ρ₀) (j : ℕ) (a : ι) :
    ∫⁻ p, B.fΩ a (stepProd j (fun i => clamp2 (p.1 i)) • p.2)
      ∂((Measure.infinitePi fun _ : ℕ => unifStep).prod ρ₀) =
    ∫⁻ x, B.fΩ a x ∂(ρ₀.map fun x => SL2.aSL j • x) := by
  have hR : Measurable fun s : ℕ → ℝ => shearSum j fun i => clamp2 (s i) :=
    (measurable_shearSum j).comp
      (Measurable.of_eval fun i => continuous_clamp2.measurable.comp (measurable_pi_apply i))
  have hpair : Measurable fun q : (ℕ → ℝ) × Ω => ((shearSum j fun i => clamp2 (q.1 i)), q.2) :=
    (hR.comp measurable_fst).prodMk measurable_snd
  have hmeas : Measurable fun p : (ℕ → ℝ) × Ω =>
      B.fΩ a (SL2.aSL j • SL2.uSL (shearSum j fun i => clamp2 (p.1 i)) • p.2) := by
    have h := (B.fΩ_meas a).comp ((B.actΩ_meas (SL2.aSL j)).comp (B.actΩ_meas_u.comp hpair))
    simp only [Function.comp_def] at h
    exact h
  have hs : ∀ s : ℕ → ℝ,
      ∫⁻ x, B.fΩ a (SL2.aSL j • SL2.uSL (shearSum j fun i => clamp2 (s i)) • x) ∂ρ₀ =
        ∫⁻ x, B.fΩ a x ∂(ρ₀.map fun x => SL2.aSL j • x) := by
    intro s
    rw [lintegral_map (B.fΩ_meas a) (B.actΩ_meas _)]
    conv_rhs => rw [← hρ₀ (shearSum j fun i => clamp2 (s i))]
    exact (lintegral_map (μ := ρ₀) ((B.fΩ_meas a).comp (B.actΩ_meas (SL2.aSL j)))
      (B.actΩ_meas (SL2.uSL (shearSum j fun i => clamp2 (s i))))).symm
  simp only [stepProd_eq, mul_smul]
  rw [lintegral_prod _ hmeas.aemeasurable]
  simp only [hs, lintegral_const, measure_univ, mul_one]

/-- the projection of the push-forward of a measure on the bundle -/
private lemma map_smul_map_π (ν : Measure Z) (g : SL(2, ℝ)) :
    (ν.map fun z => g • z).map B.π = (ν.map B.π).map fun x => g • x := by
  rw [Measure.map_map B.π_cont.measurable (B.act_cont g).measurable,
    Measure.map_map (B.actΩ_meas g) B.π_cont.measurable]
  congr 1
  funext z
  exact B.π_eq g z

/-- admissibility of the push-backs of a `U`-invariant lift, from the height bound -/
theorem admissible_of_heightBound (Cb : ι → ℝ≥0∞) (ρ : Measure Ω) [IsProbabilityMeasure ρ]
    (hH : B.HeightBound Cb ρ) (ν : Measure Z) [IsProbabilityMeasure ν]
    (hν : ∀ t : ℝ, ν.map (fun z => SL2.uSL t • z) = ν) (hνρ : ν.map B.π = ρ) (N : ℕ) :
    B.toGrowthSetup.toWalkSetup.Admissible Cb N (ν.map fun z => SL2.aSL (-(N : ℝ)) • z) := by
  intro j hj a
  have hZ : ∀ g : SL(2, ℝ), Measurable fun z : Z => g • z := fun g =>
    (B.act_cont g).measurable
  have hprob : IsProbabilityMeasure (ν.map fun z => SL2.aSL (-(N : ℝ)) • z) :=
    (Measure.isProbabilityMeasure_map_iff (hZ _).aemeasurable).2 inferInstance
  have hend := B.toGrowthSetup.map_endpoint_of_invariant _
    (fun t => map_aSL_invariant hZ ν hν (-(N : ℝ)) t) j
  have hfπ : Measurable fun z : Z => B.fΩ a (B.π z) :=
    (B.fΩ_meas a).comp B.π_cont.measurable
  calc ∫⁻ p, B.toGrowthSetup.toWalkSetup.f a (walk B.toGrowthSetup.toWalkSetup.T j p.1 p.2)
        ∂(B.toGrowthSetup.toWalkSetup.law (ν.map fun z => SL2.aSL (-(N : ℝ)) • z))
      = ∫⁻ p, B.fΩ a (B.π (stepProd j (fun i => clamp2 (p.1 i)) • p.2))
        ∂(B.toGrowthSetup.toWalkSetup.law (ν.map fun z => SL2.aSL (-(N : ℝ)) • z)) := by
        refine lintegral_congr fun p => ?_
        rw [B.toGrowthSetup.walk_toWalkSetup]
        exact B.f_eq a _
    _ = ∫⁻ z, B.fΩ a (B.π z) ∂(ν.map fun z => SL2.aSL (-(((N - j : ℕ) : ℝ))) • z) := by
        rw [← lintegral_map hfπ (B.toGrowthSetup.measurable_endpoint j), hend,
          map_aSL_map_aSL hZ, cast_sub_eq hj]
    _ = ∫⁻ x, B.fΩ a x ∂(ρ.map fun x => SL2.aSL (-(((N - j : ℕ) : ℝ))) • x) := by
        rw [← lintegral_map (B.fΩ_meas a) B.π_cont.measurable, B.map_smul_map_π, hνρ]
    _ ≤ Cb a := hH (N - j) a

/-! ### Volumes -/

/-- **Proposition 5.3 (ii), volumes, with exponential exceptions.** -/
theorem backward_volume_bound (Λ : ℝ) (hrate : B.HasRate Λ) {ε : ℝ} (hε : 0 < ε)
    (Cb : ι → ℝ≥0∞) (hCb : ∀ a, Cb a ≠ ∞) :
    ∃ C c : ℝ, 0 < c ∧ ∀ (N : ℕ) (ρ : Measure Ω), IsProbabilityMeasure ρ → B.HeightBound Cb ρ →
      ∀ ν : Measure Z, IsProbabilityMeasure ν →
      (∀ t : ℝ, ν.map (fun z => SL2.uSL t • z) = ν) → ν.map B.π = ρ →
      ν.real {z | ε * N < |B.c (SL2.aSL (-(N : ℝ))) z + N * Λ|} ≤ C * Real.exp (-c * N) := by
  obtain ⟨C, c, hc, h⟩ := B.toGrowthSetup.growth_backward Λ hrate hε Cb hCb
  exact ⟨C, c, hc, fun N ρ _ hH ν hν hU hνρ =>
    h N ν hν hU (B.admissible_of_heightBound Cb ρ hH ν hU hνρ N)⟩

/-- **Proposition 5.3 (ii), volumes, almost surely**: on every `U`-invariant lift of `ρ` the
backward logarithmic volume over time `N` is `-NΛ + o(N)`. -/
theorem ae_tendsto_backward_volume (Λ : ℝ) (hrate : B.HasRate Λ) (Cb : ι → ℝ≥0∞)
    (hCb : ∀ a, Cb a ≠ ∞) (ρ : Measure Ω) [IsProbabilityMeasure ρ] (hH : B.HeightBound Cb ρ)
    (ν : Measure Z) [IsProbabilityMeasure ν]
    (hν : ∀ t : ℝ, ν.map (fun z => SL2.uSL t • z) = ν) (hνρ : ν.map B.π = ρ) :
    ∀ᵐ z ∂ν, Filter.Tendsto (fun N : ℕ => B.c (SL2.aSL (-(N : ℝ))) z / N) Filter.atTop
      (nhds (-Λ)) := by
  refine ae_tendsto_div_of_exp_bound ν (fun N z => B.c (SL2.aSL (-(N : ℝ))) z) (-Λ)
    fun ε hε => ?_
  obtain ⟨C, c, hc, h⟩ := B.backward_volume_bound Λ hrate hε Cb hCb
  refine ⟨C, c, hc, fun N => ?_⟩
  have h1 := h N ρ inferInstance hH ν inferInstance hν hνρ
  have e : ∀ z : Z, B.c (SL2.aSL (-(N : ℝ))) z - N * -Λ =
      B.c (SL2.aSL (-(N : ℝ))) z + N * Λ := fun z => by ring
  simp only [e]
  exact h1

/-! ### Exterior norms -/

/-- **backward exterior norms on the base, with exponential exceptions** -/
theorem backward_norm_bound (hk : k ≤ d) (Λ : ℝ) (hrate : B.HasRate Λ) {ε : ℝ} (hε : 0 < ε)
    (Cb : ι → ℝ≥0∞) (hCb : ∀ a, Cb a ≠ ∞) :
    ∃ C c : ℝ, 0 < c ∧ ∀ (N : ℕ) (ρ : Measure Ω), IsProbabilityMeasure ρ →
      (∀ t : ℝ, ρ.map (fun x => SL2.uSL t • x) = ρ) → B.HeightBound Cb ρ →
      ρ.real {x | ε * N <
        |Real.log (extNormSq k (B.A (SL2.aSL (-(N : ℝ))) x)) / 2 - N * Λ|} ≤
        C * Real.exp (-c * N) := by
  obtain ⟨C, c, hc, h⟩ := B.toGrowthSetup.growth_norm hk B.actΩ_meas B.actΩ_meas_u B.π
    B.π_cont.measurable B.π_eq B.fΩ B.fΩ_meas B.f_eq B.A B.A_mul B.A_one B.A_meas B.J B.J_orth
    B.A_symp B.Cu (B.A_bdd_u k) B.sec B.sec_meas B.π_sec B.c_sec Λ hrate hε Cb hCb
  refine ⟨C, c, hc, fun N ρ hρ hU hH => ?_⟩
  have hprob : IsProbabilityMeasure (ρ.map fun x => SL2.aSL (-(N : ℝ)) • x) :=
    (Measure.isProbabilityMeasure_map_iff (B.actΩ_meas _).aemeasurable).2 hρ
  have hU₀ : ∀ t : ℝ, (ρ.map fun x => SL2.aSL (-(N : ℝ)) • x).map (fun x => SL2.uSL t • x) =
      ρ.map fun x => SL2.aSL (-(N : ℝ)) • x := fun t =>
    map_aSL_invariant B.actΩ_meas ρ hU (-(N : ℝ)) t
  have hadm : ∀ j ≤ N, ∀ a, ∫⁻ p, B.fΩ a (stepProd j (fun i => clamp2 (p.1 i)) • p.2)
      ∂((Measure.infinitePi fun _ : ℕ => unifStep).prod
        (ρ.map fun x => SL2.aSL (-(N : ℝ)) • x)) ≤ Cb a := by
    intro j hj a
    rw [B.lintegral_base_walk _ hU₀ j a, map_aSL_map_aSL B.actΩ_meas, cast_sub_eq hj]
    exact hH (N - j) a
  have h₁ := h N _ hprob hU₀ hadm
  have key : (ρ.map fun x => SL2.aSL (-(N : ℝ)) • x) {x | ε * N <
      |Real.log (extNormSq k (B.A (SL2.aSL (-(N : ℝ))) (SL2.aSL N • x))) / 2 - N * Λ|} =
      ρ {x | ε * N < |Real.log (extNormSq k (B.A (SL2.aSL (-(N : ℝ))) x)) / 2 - N * Λ|} := by
    rw [map_aSL_apply B.actΩ_meas]
    congr 1
    ext x
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, ← mul_smul, SL2.aSL_mul, add_neg_cancel,
      SL2.aSL_zero, one_smul]
  rw [measureReal_def, ← key]
  exact h₁

/-- **backward exterior norms on the base, almost surely** -/
theorem ae_tendsto_backward_norm (hk : k ≤ d) (Λ : ℝ) (hrate : B.HasRate Λ) (Cb : ι → ℝ≥0∞)
    (hCb : ∀ a, Cb a ≠ ∞) (ρ : Measure Ω) [IsProbabilityMeasure ρ]
    (hρ : ∀ t : ℝ, ρ.map (fun x => SL2.uSL t • x) = ρ) (hH : B.HeightBound Cb ρ) :
    ∀ᵐ x ∂ρ, Filter.Tendsto
      (fun N : ℕ => Real.log (extNormSq k (B.A (SL2.aSL (-(N : ℝ))) x)) / (2 * N)) Filter.atTop
      (nhds Λ) := by
  have h := ae_tendsto_div_of_exp_bound ρ
    (fun N x => Real.log (extNormSq k (B.A (SL2.aSL (-(N : ℝ))) x)) / 2) Λ fun ε hε => by
      obtain ⟨C, c, hc, h⟩ := B.backward_norm_bound hk Λ hrate hε Cb hCb
      exact ⟨C, c, hc, fun N => h N ρ inferInstance hρ hH⟩
  simp only [div_div] at h
  exact h

end PlaneBundle

end RationalBilliards
