/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec04_Walks.GrowthShear

/-!
# Lemma 11.4: forward growth in degree `d₀`

`RelDirections.rel_forward_growth`: Lemma 11.4 in the form with one shear and the star norm. An
invariant measure over the affine measure gives no mass to the lower space
(`ae_tendsto_of_invariant_rel`), hence has rate `Λ_n` almost everywhere (`tendsto_rate_rel`).
-/

open MeasureTheory Filter Topology
open scoped ENNReal MatrixGroups

namespace RationalBilliards

namespace RelDirections

/-! ### Step 0: the rate is invariant under bounded commuting elements -/

section Rate

variable {Z ι : Type*} [MetricSpace Z] [SecondCountableTopology Z] [MeasurableSpace Z]
  [BorelSpace Z] [MulAction SL(2, ℝ) Z]

/-- If the cocycle is bounded on `a_t`, the growth rates at `z` and at `a_t z` coincide. -/
private lemma tendsto_rate_of_smul (G : GrowthSetup Z ι) {t b : ℝ}
    (hb : ∀ z, |G.c (SL2.aSL t) z| ≤ b) {Λ : ℝ} {z : Z}
    (h : Tendsto (fun n : ℕ => G.c (SL2.aSL n) (SL2.aSL t • z) / n) atTop (𝓝 Λ)) :
    Tendsto (fun n : ℕ => G.c (SL2.aSL n) z / n) atTop (𝓝 Λ) := by
  have key : ∀ n : ℕ, G.c (SL2.aSL n) (SL2.aSL t • z) - G.c (SL2.aSL n) z =
      G.c (SL2.aSL t) (SL2.aSL n • z) - G.c (SL2.aSL t) z := by
    intro n
    have h1 := G.c_mul (SL2.aSL n) (SL2.aSL t) z
    have h2 := G.c_mul (SL2.aSL t) (SL2.aSL n) z
    rw [SL2.aSL_mul] at h1 h2
    rw [add_comm (n : ℝ) t] at h1
    linarith
  refine h.congr_dist ?_
  refine squeeze_zero (fun n => dist_nonneg) (g := fun n : ℕ => (2 * b) / n) ?_
    (tendsto_const_div_atTop_nhds_zero_nat _)
  intro n
  rw [Real.dist_eq, ← sub_div, key, abs_div, Nat.abs_cast]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg n)
  calc |G.c (SL2.aSL t) (SL2.aSL n • z) - G.c (SL2.aSL t) z|
      ≤ |G.c (SL2.aSL t) (SL2.aSL n • z)| + |G.c (SL2.aSL t) z| := abs_sub _ _
    _ ≤ 2 * b := by linarith [hb (SL2.aSL n • z), hb z]

end Rate

/-! ### Step 1: averaging over the diagonal and the centre -/

section Average

variable {Z : Type*} [MeasurableSpace Z] [MulAction SL(2, ℝ) Z]

/-- the average `∫₀¹ (a_t)_* ν dt` -/
private noncomputable def avgA (ν : Measure Z) : Measure Z :=
  ((volume.restrict (Set.Ioc (0 : ℝ) 1)).prod ν).map (fun p : ℝ × Z => SL2.aSL p.1 • p.2)

private lemma isProbabilityMeasure_Ioc :
    IsProbabilityMeasure (volume.restrict (Set.Ioc (0 : ℝ) 1)) :=
  ⟨by simp⟩

private lemma avgA_apply (hact : Measurable fun p : ℝ × Z => SL2.aSL p.1 • p.2)
    (ν : Measure Z) [SFinite ν] {B : Set Z} (hB : MeasurableSet B) :
    avgA ν B = ∫⁻ t in Set.Ioc (0 : ℝ) 1, ν ((fun z => SL2.aSL t • z) ⁻¹' B) := by
  rw [avgA, Measure.map_apply hact hB, Measure.prod_apply (hact hB)]
  rfl

private lemma isProbabilityMeasure_avgA (ν : Measure Z) [IsProbabilityMeasure ν] :
    IsProbabilityMeasure (avgA ν) := by
  have := isProbabilityMeasure_Ioc
  unfold avgA
  infer_instance

/-- `ν₁` is `U`-invariant -/
private lemma avgA_map_u (hact : Measurable fun p : ℝ × Z => SL2.aSL p.1 • p.2)
    (hmeas : ∀ g : SL(2, ℝ), Measurable fun z : Z => g • z) (ν : Measure Z) [SFinite ν]
    (hν_u : ∀ t : ℝ, ν.map (fun z => SL2.uSL t • z) = ν) (s : ℝ) :
    (avgA ν).map (fun z => SL2.uSL s • z) = avgA ν := by
  ext B hB
  rw [Measure.map_apply (hmeas _) hB, avgA_apply hact ν (hmeas _ hB), avgA_apply hact ν hB]
  refine lintegral_congr fun t => ?_
  have h : (fun z : Z => SL2.aSL t • z) ⁻¹' ((fun z => SL2.uSL s • z) ⁻¹' B) =
      (fun z : Z => SL2.uSL (Real.exp (-2 * t) * s) • z) ⁻¹'
        ((fun z => SL2.aSL t • z) ⁻¹' B) := by
    ext z
    simp only [Set.mem_preimage, ← mul_smul, SL2.uSL_mul_aSL]
  rw [h, ← Measure.map_apply (hmeas _) (hmeas _ hB), hν_u]

/-- `ν₁` is invariant under the whole diagonal group -/
private lemma avgA_map_a (hact : Measurable fun p : ℝ × Z => SL2.aSL p.1 • p.2)
    (hmeas : ∀ g : SL(2, ℝ), Measurable fun z : Z => g • z) (ν : Measure Z) [SFinite ν]
    (hν_a : ν.map (fun z => SL2.aSL 1 • z) = ν) (τ : ℝ) :
    (avgA ν).map (fun z => SL2.aSL τ • z) = avgA ν := by
  ext B hB
  rw [Measure.map_apply (hmeas _) hB, avgA_apply hact ν (hmeas _ hB), avgA_apply hact ν hB]
  obtain ⟨φ, hφ⟩ : ∃ φ : ℝ → ℝ≥0∞, φ = fun t => ν ((fun z => SL2.aSL t • z) ⁻¹' B) := ⟨_, rfl⟩
  have hφm : Measurable φ := by
    rw [hφ]
    exact measurable_measure_prodMk_left (hact hB)
  have hper : Function.Periodic φ 1 := by
    intro t
    have h : (fun z : Z => SL2.aSL (t + 1) • z) ⁻¹' B =
        (fun z : Z => SL2.aSL 1 • z) ⁻¹' ((fun z => SL2.aSL t • z) ⁻¹' B) := by
      ext z
      simp only [Set.mem_preimage, ← mul_smul, SL2.aSL_mul]
    rw [hφ]
    change ν ((fun z : Z => SL2.aSL (t + 1) • z) ⁻¹' B) = ν ((fun z => SL2.aSL t • z) ⁻¹' B)
    rw [h, ← Measure.map_apply (hmeas _) (hmeas _ hB), hν_a]
  have h1 : ∀ t : ℝ, ν ((fun z : Z => SL2.aSL t • z) ⁻¹' ((fun z => SL2.aSL τ • z) ⁻¹' B)) =
      φ (t + τ) := by
    intro t
    rw [hφ]
    change _ = ν ((fun z : Z => SL2.aSL (t + τ) • z) ⁻¹' B)
    congr 1
    ext z
    simp only [Set.mem_preimage, ← mul_smul, SL2.aSL_mul, add_comm τ t]
  have h2 : ∫⁻ t in Set.Ioc (0 : ℝ) 1, φ (t + τ) = ∫⁻ t in Set.Ioc τ (τ + 1), φ t := by
    have h := (measurePreserving_add_right (volume : Measure ℝ) τ).setLIntegral_comp_preimage
      (measurableSet_Ioc (a := τ) (b := τ + 1)) hφm
    simpa [Set.preimage_add_const_Ioc] using h
  have h3 := (isAddFundamentalDomain_Ioc one_pos τ).setLIntegral_eq
    (isAddFundamentalDomain_Ioc one_pos 0) φ (by
      rintro ⟨g, n, rfl⟩ x
      change φ (n • (1 : ℝ) + x) = φ x
      rw [add_comm]
      exact hper.zsmul n x)
  simp only [h1, h2, ← hφ]
  simpa using h3

/-- the average of `ν₁` over the centre `{1, -1}` -/
private noncomputable def avgS (ν : Measure Z) : Measure Z :=
  (2⁻¹ : ℝ≥0∞) • (avgA ν + (avgA ν).map (fun z => (-1 : SL(2, ℝ)) • z))

private lemma avgS_apply (ν : Measure Z) (B : Set Z) :
    avgS ν B = 2⁻¹ * (avgA ν B + (avgA ν).map (fun z => (-1 : SL(2, ℝ)) • z) B) := by
  rw [avgS, FunLike.coe_smul, Pi.smul_apply, add_apply, smul_eq_mul]

private lemma isProbabilityMeasure_avgS (ν : Measure Z) [IsProbabilityMeasure ν] :
    IsProbabilityMeasure (avgS ν) := by
  have := isProbabilityMeasure_avgA ν
  refine ⟨?_⟩
  rw [avgS_apply, measure_univ, measure_univ, one_add_one_eq_two]
  exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)

/-- an invariance of `ν₁` passes to `ν'`, the centre being central -/
private lemma avgS_map (hmeas : ∀ g : SL(2, ℝ), Measurable fun z : Z => g • z) (ν : Measure Z)
    (g : SL(2, ℝ)) (h : (avgA ν).map (fun z => g • z) = avgA ν) :
    (avgS ν).map (fun z => g • z) = avgS ν := by
  have hc : ((fun z : Z => g • z) ∘ fun z => (-1 : SL(2, ℝ)) • z) =
      (fun z : Z => (-1 : SL(2, ℝ)) • z) ∘ fun z => g • z := by
    funext z
    simp only [Function.comp_apply, ← mul_smul, SL2.neg_one_mul_comm]
  rw [avgS, Measure.map_smul _ (hmeas g).aemeasurable, Measure.map_add _ _ (hmeas g), h,
    Measure.map_map (hmeas g) (hmeas _), hc, ← Measure.map_map (hmeas _) (hmeas g), h]

/-- `ν'` is invariant under the centre -/
private lemma avgS_map_neg (hmeas : ∀ g : SL(2, ℝ), Measurable fun z : Z => g • z)
    (ν : Measure Z) : (avgS ν).map (fun z => (-1 : SL(2, ℝ)) • z) = avgS ν := by
  have hc : ((fun z : Z => (-1 : SL(2, ℝ)) • z) ∘ fun z => (-1 : SL(2, ℝ)) • z) = id := by
    funext z
    simp only [Function.comp_apply, ← mul_smul, neg_mul_neg, one_mul, one_smul, id]
  rw [avgS, Measure.map_smul _ (hmeas _).aemeasurable, Measure.map_add _ _ (hmeas _),
    Measure.map_map (hmeas _) (hmeas _), hc, Measure.map_id, add_comm]

private lemma avgA_null_of_avgS_null {ν : Measure Z} {B : Set Z} (h : avgS ν B = 0) :
    avgA ν B = 0 := by
  rw [avgS_apply, mul_eq_zero] at h
  rcases h with h | h
  · simp at h
  · exact (add_eq_zero.1 h).1

private lemma avgS_null (hmeas : ∀ g : SL(2, ℝ), Measurable fun z : Z => g • z)
    {ν : Measure Z} {B : Set Z} (hB : MeasurableSet B) (h1 : avgA ν B = 0)
    (h2 : avgA ν ((fun z => (-1 : SL(2, ℝ)) • z) ⁻¹' B) = 0) : avgS ν B = 0 := by
  rw [avgS_apply, Measure.map_apply (hmeas _) hB, h1, h2, add_zero, mul_zero]

/-- a `ν₁`-null set is null for some `(a_t)_* ν`, `t ∈ (0, 1]` -/
private lemma exists_null_of_avgA_null (hact : Measurable fun p : ℝ × Z => SL2.aSL p.1 • p.2)
    (ν : Measure Z) [SFinite ν] {B : Set Z} (hB : MeasurableSet B) (h : avgA ν B = 0) :
    ∃ t ∈ Set.Ioc (0 : ℝ) 1, ν ((fun z => SL2.aSL t • z) ⁻¹' B) = 0 := by
  have := isProbabilityMeasure_Ioc
  have hm : Measurable fun t : ℝ => ν ((fun z => SL2.aSL t • z) ⁻¹' B) :=
    measurable_measure_prodMk_left (hact hB)
  rw [avgA_apply hact ν hB, lintegral_eq_zero_iff hm] at h
  have h' := (ae_restrict_mem (μ := (volume : Measure ℝ)) (measurableSet_Ioc (a := 0) (b := 1))).and
    h
  obtain ⟨t, ht, ht'⟩ := h'.exists
  exact ⟨t, ht, ht'⟩

end Average

/-! ### Lemma 11.4: the rate of invariant measures on the bundle of `d₀`-planes -/

section Main

variable {Z ι : Type*} [MetricSpace Z] [SecondCountableTopology Z] [MeasurableSpace Z]
  [BorelSpace Z] [MulAction SL(2, ℝ) Z]

/-- **The lower space carries no mass** (proof of Lemma 11.4): a probability measure `ν'` on the
bundle `Z` of `d₀`-planes in `𝓑`, invariant under `U` and `a_1` and projecting to the affine
measure `μ`, gives no mass to the lower space `Bad`; hence almost every plane has rate `Λ`.

* `hBad_a` (D/G): "The indicator of the lower space is `a_1`-invariant" (the decaying space `N`
  is equivariant under the lower triangular group).
* `hgood`: at almost every affine base point `x`, every plane `z` over `x` outside the lower space
  has forward rate `Λ = Λ_n` (first assertion of Lemma 11.2: the fastest `d₀`-wedge has exponent
  `Λ_n` and the lower space is the set of wedges killed by the volume line of `N`; Oseledets), and
  no plane over `x` stays in the lower space along almost every point of its horocycle (main
  assertion of Lemma 11.2, `rel_transversality`, after transporting the plane back to `x`).

The argument is the one of Lemma 4.2, with Lemma 11.2 in place of Lemma 4.1: `Bad` is `U`-invariant
mod `ν'` by the Mautner-type lemma ("and therefore `U`-invariant modulo this limit, by the `L²`
argument"), so by Fubini a plane in `Bad` would stay in `Bad` along almost all of its horocycle
("Positive lower mass would contradict Lemma 11.2"). -/
theorem ae_tendsto_of_invariant_rel (G : GrowthSetup Z ι)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (π : Z → Ω) (hπ : Measurable π)
    (Bad : Set Z) (hBadm : MeasurableSet Bad)
    (hBad_a : ∀ z, SL2.aSL 1 • z ∈ Bad ↔ z ∈ Bad) (Λ : ℝ)
    (hgood : ∀ᵐ x ∂μ, ∀ z : Z, π z = x →
      (z ∉ Bad → Tendsto (fun n : ℕ => G.c (SL2.aSL n) z / n) atTop (𝓝 Λ)) ∧
      ¬ ∀ᵐ s ∂(volume : Measure ℝ), SL2.uSL s • z ∈ Bad)
    (ν' : Measure Z) [IsProbabilityMeasure ν']
    (hu : ∀ t : ℝ, ν'.map (fun z => SL2.uSL t • z) = ν')
    (ha : ν'.map (fun z => SL2.aSL 1 • z) = ν') (hproj : ν'.map π = μ) :
    ∀ᵐ z ∂ν', Tendsto (fun n : ℕ => G.c (SL2.aSL n) z / n) atTop (𝓝 Λ) := by
  have hmeas : ∀ g : SL(2, ℝ), Measurable fun z : Z => g • z := fun g =>
    (G.act_cont g).measurable
  -- `Bad` is invariant under `U` mod `ν'`, by the Mautner-type lemma
  have hcont : ∀ z : Z, ContinuousAt (fun s : ℝ => SL2.uSL s • z) 0 := by
    intro z
    have h := G.act_cont_u.comp (continuous_id.prodMk (continuous_const (y := z)))
    simp only [Function.comp_def] at h
    exact h.continuousAt
  have hMaut := ae_eq_comp_of_expanding ν' (fun s z => SL2.uSL s • z)
    (fun z => by rw [SL2.uSL_zero, one_smul]) hcont (fun s => hmeas _)
    (fun s => ⟨hmeas _, hu s⟩) (fun z => SL2.aSL 1 • z) ⟨hmeas _, ha⟩ (θ := Real.exp 2)
    (Real.one_lt_exp_iff.2 (by norm_num))
    (fun s z => by rw [← mul_smul, ← mul_smul, SL2.aSL_mul_uSL_comm, mul_one])
    (Bad.indicator fun _ => (1 : ℝ)) (measurable_const.indicator hBadm) (b := 1)
    (fun z => by by_cases h : z ∈ Bad <;> simp [Set.indicator, h])
    (ae_of_all _ fun z => by
      by_cases h : z ∈ Bad
      · have h' := (hBad_a z).2 h
        simp [Set.indicator, h, h']
      · have h' := mt (hBad_a z).1 h
        simp [Set.indicator, h, h'])
  have hMaut' : ∀ s : ℝ, ∀ᵐ z ∂ν', (SL2.uSL s • z ∈ Bad ↔ z ∈ Bad) := by
    intro s
    filter_upwards [hMaut s] with z hz
    simp only [Function.comp_apply] at hz
    by_cases h1 : SL2.uSL s • z ∈ Bad <;> by_cases h2 : z ∈ Bad <;>
      simp [Set.indicator, h1, h2] at hz ⊢
  -- Fubini
  have hset : MeasurableSet {x : ℝ × Z | (SL2.uSL x.1 • x.2 ∈ Bad ↔ x.2 ∈ Bad)} :=
    MeasurableSet.iff (G.act_cont_u.measurable hBadm) (measurable_snd hBadm)
  have hfub : ∀ᵐ z ∂ν', ∀ᵐ s ∂(volume : Measure ℝ), (SL2.uSL s • z ∈ Bad ↔ z ∈ Bad) :=
    (Measure.ae_ae_comm (μ := (volume : Measure ℝ)) (ν := ν')
      (p := fun s z => SL2.uSL s • z ∈ Bad ↔ z ∈ Bad) hset).1 (ae_of_all _ hMaut')
  -- good base points
  have hgood' : ∀ᵐ z ∂ν', ∀ z' : Z, π z' = π z →
      (z' ∉ Bad → Tendsto (fun n : ℕ => G.c (SL2.aSL n) z' / n) atTop (𝓝 Λ)) ∧
      ¬ ∀ᵐ s ∂(volume : Measure ℝ), SL2.uSL s • z' ∈ Bad := by
    rw [← hproj] at hgood
    exact ae_of_ae_map hπ.aemeasurable hgood
  filter_upwards [hfub, hgood'] with z hz hz'
  obtain ⟨h1, h2⟩ := hz' z rfl
  refine h1 fun hzB => h2 ?_
  filter_upwards [hz] with s hs
  exact hs.2 hzB

/-- **Identification of the rate for Lemma 11.4.**  Every probability measure `ν` on the bundle
of `d₀`-planes in `𝓑` which is invariant under `U` and `a_1` and gives no mass to the proper
loci has almost sure diagonal growth rate `Λ_n` (the hypothesis `hrate` of
`GrowthSetup.growth_walk` and `growth_single_shear`).  Paper: "Any stationary limit obtained from
a subexponential deviation projects to the affine measure downstairs and is invariant under `U`
and `a_1` … Positive lower mass would contradict Lemma 11.2.  The mean diagonal increment is
consequently `Λ_n`".

Hypotheses as in Lemma 4.2, with `hgood` of `ae_tendsto_of_invariant_rel` (Lemma 11.2) in place of
the hull and bottom-space data, and the classification `hclass` (invariant measures avoiding the
loci project to the affine measure, "projects to the affine measure downstairs"). -/
theorem tendsto_rate_rel (G : GrowthSetup Z ι)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (π : Z → Ω) (hπ : Measurable π)
    (Bad : Set Z) (hBadm : MeasurableSet Bad)
    (hBad_a : ∀ z, SL2.aSL 1 • z ∈ Bad ↔ z ∈ Bad) (Λ : ℝ)
    (hgood : ∀ᵐ x ∂μ, ∀ z : Z, π z = x →
      (z ∉ Bad → Tendsto (fun n : ℕ => G.c (SL2.aSL n) z / n) atTop (𝓝 Λ)) ∧
      ¬ ∀ᵐ s ∂(volume : Measure ℝ), SL2.uSL s • z ∈ Bad)
    (hc_diag : ∃ b : ℝ, ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ z, |G.c (SL2.aSL t) z| ≤ b)
    (hact_a : Measurable fun p : ℝ × Z => SL2.aSL p.1 • p.2)
    (hf_inv : ∀ (a : ι) (g : SL(2, ℝ)) (z : Z), G.f a (g • z) = ∞ ↔ G.f a z = ∞)
    (hclass : ∀ ν' : Measure Z, IsProbabilityMeasure ν' →
      (∀ t : ℝ, ν'.map (fun z => SL2.uSL t • z) = ν') →
      (∀ t : ℝ, ν'.map (fun z => SL2.aSL t • z) = ν') →
      ν'.map (fun z => (-1 : SL(2, ℝ)) • z) = ν' →
      (∀ a, ν' {z | G.f a z = ∞} = 0) → ν'.map π = μ)
    (ν : Measure Z) (hν : IsProbabilityMeasure ν)
    (hν_u : ∀ t : ℝ, ν.map (fun z => SL2.uSL t • z) = ν)
    (hν_a : ν.map (fun z => SL2.aSL 1 • z) = ν)
    (hν_f : ∀ a, ν {z | G.f a z = ∞} = 0) :
    ∀ᵐ z ∂ν, Tendsto (fun n : ℕ => G.c (SL2.aSL n) z / n) atTop (𝓝 Λ) := by
  have hmeas : ∀ g : SL(2, ℝ), Measurable fun z : Z => g • z := fun g =>
    (G.act_cont g).measurable
  have hprob : IsProbabilityMeasure (avgS ν) := isProbabilityMeasure_avgS ν
  have hu' : ∀ t : ℝ, (avgS ν).map (fun z => SL2.uSL t • z) = avgS ν := fun t =>
    avgS_map hmeas ν _ (avgA_map_u hact_a hmeas ν hν_u t)
  have ha' : ∀ t : ℝ, (avgS ν).map (fun z => SL2.aSL t • z) = avgS ν := fun t =>
    avgS_map hmeas ν _ (avgA_map_a hact_a hmeas ν hν_a t)
  have hneg' : (avgS ν).map (fun z => (-1 : SL(2, ℝ)) • z) = avgS ν := avgS_map_neg hmeas ν
  have hf_meas : ∀ a, MeasurableSet {z | G.f a z = ∞} := by
    intro a
    have hfm : Measurable (G.f a) := measurable_of_Ioi fun L => (G.f_lsc a L).measurableSet
    exact hfm (measurableSet_singleton ∞)
  have hf' : ∀ a, avgS ν {z | G.f a z = ∞} = 0 := by
    intro a
    have hpre : ∀ g : SL(2, ℝ),
        (fun z : Z => g • z) ⁻¹' {z | G.f a z = ∞} = {z | G.f a z = ∞} := by
      intro g
      ext z
      exact hf_inv a g z
    have hA : avgA ν {z | G.f a z = ∞} = 0 := by
      rw [avgA_apply hact_a ν (hf_meas a)]
      simp only [hpre, hν_f a, lintegral_zero]
    refine avgS_null hmeas (hf_meas a) hA ?_
    rw [hpre]
    exact hA
  have hproj := hclass (avgS ν) hprob hu' ha' hneg' hf'
  have hrate := ae_tendsto_of_invariant_rel G μ π hπ Bad hBadm hBad_a Λ hgood (avgS ν) hu'
    (ha' 1) hproj
  obtain ⟨T, hT, hTm, hT0⟩ := exists_measurable_superset_of_null (ae_iff.1 hrate)
  obtain ⟨t, ht, ht0⟩ :=
    exists_null_of_avgA_null hact_a ν hTm (avgA_null_of_avgS_null hT0)
  obtain ⟨b, hb⟩ := hc_diag
  have hae : ∀ᵐ z ∂ν, SL2.aSL t • z ∉ T := by
    rw [ae_iff]
    simp only [not_not]
    exact ht0
  filter_upwards [hae] with z hz
  refine tendsto_rate_of_smul G (hb t ⟨ht.1.le, ht.2⟩) ?_
  by_contra hcon
  exact hz (hT hcon)

/-- **Lemma 11.4 (forward growth in degree `d₀`), single shear form, star norm.** `G` is the walk
on `d₀`-planes in `𝓑` whose cocycle `c` is the logarithmic increment of the star norm on the
determinant line (bounded on the steps by `abs_log_starNorm_cocycle_le`,
`Sec11_Relative/StarNorm.lean`: the
fields `c_bdd_u`, `c_bdd_a`). For every admissible initial distribution `ν` of planes and an
independent shear `s` uniform on `[-1, 1]`, `|c(a_N u_s, z) - Λ_n N| ≤ ε N` off mass
`C_ε e^{-c_ε N}`. The switch to the `J` norm is a comparison of norms
(`Sec11_Relative/StarNorm.lean`). -/
theorem rel_forward_growth (G : GrowthSetup Z ι)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (π : Z → Ω) (hπ : Measurable π)
    (Bad : Set Z) (hBadm : MeasurableSet Bad)
    (hBad_a : ∀ z, SL2.aSL 1 • z ∈ Bad ↔ z ∈ Bad) (Λ : ℝ)
    (hgood : ∀ᵐ x ∂μ, ∀ z : Z, π z = x →
      (z ∉ Bad → Tendsto (fun n : ℕ => G.c (SL2.aSL n) z / n) atTop (𝓝 Λ)) ∧
      ¬ ∀ᵐ s ∂(volume : Measure ℝ), SL2.uSL s • z ∈ Bad)
    (hc_diag : ∃ b : ℝ, ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ z, |G.c (SL2.aSL t) z| ≤ b)
    (hact_a : Measurable fun p : ℝ × Z => SL2.aSL p.1 • p.2)
    (hf_inv : ∀ (a : ι) (g : SL(2, ℝ)) (z : Z), G.f a (g • z) = ∞ ↔ G.f a z = ∞)
    (hclass : ∀ ν' : Measure Z, IsProbabilityMeasure ν' →
      (∀ t : ℝ, ν'.map (fun z => SL2.uSL t • z) = ν') →
      (∀ t : ℝ, ν'.map (fun z => SL2.aSL t • z) = ν') →
      ν'.map (fun z => (-1 : SL(2, ℝ)) • z) = ν' →
      (∀ a, ν' {z | G.f a z = ∞} = 0) → ν'.map π = μ)
    {ε : ℝ} (hε : 0 < ε) (Cb : ι → ℝ≥0∞) (hCb : ∀ a, Cb a ≠ ∞) :
    ∃ C c : ℝ, 0 < c ∧ ∀ (N : ℕ) (ν : Measure Z), IsProbabilityMeasure ν →
      G.toWalkSetup.Admissible Cb N ν →
      (unifShear.prod ν).real
        {p : ℝ × Z | ε * N < |G.c (SL2.aSL N * SL2.uSL p.1) p.2 - N * Λ|} ≤
          C * Real.exp (-c * N) :=
  G.growth_single_shear Λ
    (fun ν hν hν_u hν_a hν_f => tendsto_rate_rel G μ π hπ Bad hBadm hBad_a Λ hgood hc_diag
      hact_a hf_inv hclass ν hν hν_u hν_a hν_f) hε Cb hCb

end Main

end RelDirections

end RationalBilliards
