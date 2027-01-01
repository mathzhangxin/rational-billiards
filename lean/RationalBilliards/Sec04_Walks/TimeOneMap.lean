/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec07_Leaves.LabelsGeneric
import RationalBilliards.Sec04_Walks.BackwardGeneric

/-!
# Invariant measures under the time-one map, for Proposition 4.4

* `integral_eq_of_avgBack_eq`, `integral_proj_eq` (tex 1500–1505, 1576–1600): a measure invariant
  under `U` and `a_1` alone, which avoids the proper loci, gives a continuous function of the base
  point the mean `μ(h)` ("The original base measure also projects to `μ`, by `a_1`-ergodicity and
  continuity").
* `tendsto_of_approx`: weak convergence of probability measures from the convergence on a countable
  family of functions, when the limit is a probability measure.

No `sorry`, no axiom.
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups BoundedContinuousFunction

namespace RationalBilliards

namespace Sat21

section Ext

variable {Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y]
  [MulAction SL(2, ℝ) Y] [ContinuousSMul SL(2, ℝ) Y]

/-- **Extremality of the `a_1`-ergodic measure, at a continuous test function** (Proposition 4.4,
tex 1503–1505: "The original base measure also projects to `μ`, by `a_1`-ergodicity and
continuity").  If `ν` is `a_1`-invariant and its average `∫₀¹ (a_{-t})_* ν dt` is the
`a_1`-ergodic measure `μ`, then `ν` and `μ` give the same mean to every bounded continuous `h`.

Proof: by Birkhoff's theorem the `a_1`-averages of `h` converge to `μ(h)` off a `μ`-null set; for
almost every `t ∈ (0, 1]` this set is also `(a_{-t})_* ν`-null, so `(a_{-t})_* ν` (which is
`a_1`-invariant) gives `h` the mean `μ(h)` (dominated convergence).  The mean of
`h ∘ a_{-t}` under `ν` is continuous in `t`, hence equal to `μ(h)` also at `t = 0`. -/
theorem integral_eq_of_avgBack_eq {μ ν : Measure Y} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (herg : Ergodic (fun y : Y => SL2.aSL 1 • y) μ)
    (hν : ν.map (fun y => SL2.aSL 1 • y) = ν) (havg : avgBack ν = μ)
    (h : Y → ℝ) (hh : Continuous h) {b : ℝ} (hb : ∀ y, |h y| ≤ b) :
    ∫ y, h y ∂ν = ∫ y, h y ∂μ := by
  set T : Y → Y := fun y => SL2.aSL 1 • y with hT
  set c := ∫ y, h y ∂μ with hc
  have hmeas : ∀ g : SL(2, ℝ), Measurable fun y : Y => g • y := fun g =>
    (continuous_const_smul g).measurable
  have hactc : Continuous fun p : ℝ × Y => SL2.aSL (-p.1) • p.2 :=
    (SL2.continuous_aSL.comp continuous_fst.neg).smul continuous_snd
  have hact := hactc.measurable
  have hhm : Measurable h := hh.measurable
  have hint : Integrable h μ :=
    Integrable.of_bound hhm.aestronglyMeasurable b (ae_of_all _ fun y => by
      rw [Real.norm_eq_abs]; exact hb y)
  -- the Birkhoff set
  have hbirk := ae_tendsto_birkhoffAverage_integral herg hint
  set Nset := toMeasurable μ {y | ¬ Tendsto (fun n => birkhoffAverage ℝ T h n y) atTop (𝓝 c)}
  have hN0 : μ Nset = 0 := by
    rw [measure_toMeasurable]
    exact ae_iff.1 hbirk
  have hNm : MeasurableSet Nset := measurableSet_toMeasurable _ _
  have hNsub : ∀ y, y ∉ Nset → Tendsto (fun n => birkhoffAverage ℝ T h n y) atTop (𝓝 c) := by
    intro y hy
    by_contra hcon
    exact hy (subset_toMeasurable _ _ hcon)
  -- almost every time `t ∈ (0, 1]` sees the Birkhoff set as null
  have hlint : ∫⁻ t in Set.Ioc (0 : ℝ) 1, ν ((fun y => SL2.aSL (-t) • y) ⁻¹' Nset) = 0 := by
    rw [← avgBack_apply hact ν hNm, havg, hN0]
  have hφm : Measurable fun t : ℝ => ν ((fun y => SL2.aSL (-t) • y) ⁻¹' Nset) :=
    measurable_measure_prodMk_left (hact hNm)
  have hae0 : ∀ᵐ t ∂(volume.restrict (Set.Ioc (0 : ℝ) 1)),
      ν ((fun y => SL2.aSL (-t) • y) ⁻¹' Nset) = 0 :=
    (lintegral_eq_zero_iff hφm).1 hlint
  -- the mean of `h ∘ a_{-t}`
  set φ : ℝ → ℝ := fun t => ∫ y, h (SL2.aSL (-t) • y) ∂ν with hφ
  have hφt : ∀ᵐ t ∂(volume.restrict (Set.Ioc (0 : ℝ) 1)), φ t = c := by
    filter_upwards [hae0] with t ht
    set ρ := ν.map (fun y => SL2.aSL (-t) • y) with hρ
    have hρp : IsProbabilityMeasure ρ := by rw [hρ]; infer_instance
    have hρT : MeasurePreserving T ρ ρ := by
      refine ⟨hmeas _, ?_⟩
      rw [hρ, Measure.map_map (hmeas _) (hmeas _)]
      have e : T ∘ (fun y => SL2.aSL (-t) • y) = (fun y => SL2.aSL (-t) • y) ∘ T := by
        funext y
        simp only [hT, Function.comp_apply, ← mul_smul, SL2.aSL_mul, add_comm]
      rw [e, ← Measure.map_map (hmeas _) (hmeas _), hν]
    have hρN : ∀ᵐ y ∂ρ, y ∉ Nset := by
      rw [ae_iff, hρ, Measure.map_apply (hmeas _) (by simpa using hNm)]
      simpa using ht
    have hφρ : φ t = ∫ y, h y ∂ρ := by
      rw [hρ, integral_map (hmeas _).aemeasurable hhm.aestronglyMeasurable]
    rw [hφρ]
    have hintρ : Integrable h ρ :=
      Integrable.of_bound hhm.aestronglyMeasurable b (ae_of_all _ fun y => by
        rw [Real.norm_eq_abs]; exact hb y)
    have hlim : Tendsto (fun n : ℕ => ∫ y, birkhoffAverage ℝ T h n y ∂ρ) atTop
        (𝓝 (∫ _y, c ∂ρ)) := by
      refine tendsto_integral_of_dominated_convergence (fun _ => b) (fun n => ?_)
        (integrable_const b) (fun n => ae_of_all _ fun y => ?_) ?_
      · exact (measurable_birkhoffAverage' (hmeas _) hhm n).aestronglyMeasurable
      · rw [Real.norm_eq_abs]
        exact abs_birkhoffAverage_le hb n y
      · filter_upwards [hρN] with y hy
        exact hNsub y hy
    have heq : ∀ n : ℕ, 0 < n → ∫ y, birkhoffAverage ℝ T h n y ∂ρ = ∫ y, h y ∂ρ := by
      intro n hn
      have := setIntegral_birkhoffAverage hρT hhm hintρ MeasurableSet.univ
        (Set.preimage_univ) hn
      simpa only [Measure.restrict_univ] using this
    rw [integral_const, probReal_univ, one_smul] at hlim
    refine tendsto_nhds_unique (tendsto_const_nhds.congr' ?_) hlim
    filter_upwards [eventually_gt_atTop 0] with n hn
    exact (heq n hn).symm
  -- continuity of `φ`
  have hφc : Continuous φ := by
    refine continuous_of_dominated (bound := fun _ => b) (fun t => ?_) (fun t => ?_)
      (integrable_const b) ?_
    · exact (hhm.comp (hmeas _)).aestronglyMeasurable
    · exact ae_of_all _ fun y => by rw [Real.norm_eq_abs]; exact hb _
    · exact ae_of_all _ fun y => hh.comp
        ((SL2.continuous_aSL.comp continuous_neg).smul continuous_const)
  -- conclusion at `t = 0`
  have hφ0 : φ 0 = ∫ y, h y ∂ν := by
    simp only [hφ, neg_zero, SL2.aSL_zero, one_smul]
  rw [← hφ0]
  by_contra hne
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1
    ((isOpen_ne_fun hφc continuous_const).preimage continuous_id) 0 hne
  set δ' := min δ 1
  have hδ' : 0 < δ' := lt_min hδ one_pos
  have hsub : Set.Ioo (0 : ℝ) δ' ⊆ Set.Ioc 0 1 := fun t ht =>
    ⟨ht.1, ht.2.le.trans (min_le_right _ _)⟩
  have hae' : ∀ᵐ t ∂(volume.restrict (Set.Ioo (0 : ℝ) δ')), φ t = c :=
    ae_restrict_of_ae_restrict_of_subset hsub hφt
  have hne' : (ae (volume.restrict (Set.Ioo (0 : ℝ) δ'))).NeBot := by
    rw [ae_restrict_neBot]
    simp [hδ']
  obtain ⟨t, ht1, ht2⟩ := (hae'.and (ae_restrict_mem measurableSet_Ioo)).exists
  have hball' : t ∈ Metric.ball (0 : ℝ) δ := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht2.1]
    exact ht2.2.trans_le (min_le_left _ _)
  exact hball hball' ht1


omit [TopologicalSpace Y] [BorelSpace Y] [ContinuousSMul SL(2, ℝ) Y] in
/-- the one-unit backward average commutes with equivariant maps -/
lemma avgBack_map {Z : Type*} [MeasurableSpace Z] [MulAction SL(2, ℝ) Z] (f : Z → Y)
    (hf : Measurable f) (hfeq : ∀ (g : SL(2, ℝ)) (z : Z), f (g • z) = g • f z)
    (hactZ : Measurable fun p : ℝ × Z => SL2.aSL (-p.1) • p.2)
    (hactY : Measurable fun p : ℝ × Y => SL2.aSL (-p.1) • p.2)
    (ν : Measure Z) [IsFiniteMeasure ν] : avgBack (ν.map f) = (avgBack ν).map f := by
  ext B hB
  rw [avgBack_apply hactY _ hB, Measure.map_apply hf hB, avgBack_apply hactZ ν (hf hB)]
  refine lintegral_congr fun t => ?_
  have hmY : Measurable fun y : Y => SL2.aSL (-t) • y := by
    have h := hactY.comp (measurable_const.prodMk measurable_id (f := fun _ : Y => t))
    exact h
  rw [Measure.map_apply hf (hmY hB)]
  congr 1
  ext z
  simp only [mem_preimage, hfeq]


end Ext

/-- **Weak convergence from a countable family**: if `P N` are probability measures and
`∫ f dP N → ∫ f dρ` for the countable family `f = approxIndicator (V s) j`, `V` an approximating
family of open sets, and `ρ` is a probability measure, then `P N → ρ` weakly (no tightness is
needed, since the limit has mass one). -/
theorem tendsto_of_approx {Z : Type*} [PseudoMetricSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    {V : Finset ℕ → Set Z} (hV : Labels.IsApproxFamily V) (ρ : ProbabilityMeasure Z)
    (P : ℕ → ProbabilityMeasure Z)
    (hy : ∀ (s : Finset ℕ) (j : ℕ),
      Tendsto (fun N => ∫ x, approxIndicator (V s) j x ∂(P N : Measure Z)) atTop
        (𝓝 (∫ x, approxIndicator (V s) j x ∂(ρ : Measure Z)))) :
    Tendsto P atTop (𝓝 ρ) := by
  refine MeasureTheory.tendsto_of_forall_isOpen_le_liminf' fun G hG => ?_
  refine le_of_forall_lt fun b hb => ?_
  obtain ⟨b', hbb', hb'⟩ := exists_between hb
  refine hbb'.trans_le (le_liminf_of_le (by isBoundedDefault) ?_)
  obtain ⟨s, hsG, hs⟩ := hV.2 (ρ : Measure Z) G hG b' hb'
  by_cases hc : (V s)ᶜ.Nonempty
  · have h1 := (ENNReal.tendsto_ofReal (tendsto_integral_approxIndicator (ν := (ρ : Measure Z))
      (hV.1 s) hc)).eventually (lt_mem_nhds
      (show b' < ENNReal.ofReal ((ρ : Measure Z).real (V s)) by
        rwa [ofReal_measureReal (measure_ne_top _ _)]))
    obtain ⟨j, hj⟩ := h1.exists
    have h2 := (ENNReal.tendsto_ofReal (hy s j)).eventually (lt_mem_nhds hj)
    filter_upwards [h2] with N hN
    calc b' ≤ ENNReal.ofReal (∫ x, approxIndicator (V s) j x ∂(P N : Measure Z)) := hN.le
      _ ≤ (P N : Measure Z) (V s) :=
          ofReal_integral_approxIndicator_le _ (hV.1 s).measurableSet j
      _ ≤ (P N : Measure Z) G := measure_mono hsG
  · have hVs : V s = univ := by
      simpa [not_nonempty_iff_eq_empty] using hc
    have hG' : G = univ := eq_univ_of_univ_subset (hVs ▸ hsG)
    refine Eventually.of_forall fun N => ?_
    rw [hG', measure_univ]
    exact (hb'.trans_le prob_le_one).le

open Dynamics Moduli Thm18 Thm18.Cover Thm18.Cover.FlatBundle

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type*} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)} {G : Cover (g := g) (κ := κ) μ}
  (k : ℕ)

/-- **The mean of a continuous test function under an invariant measure on the bundle**
(the hypothesis `hmean` of Proposition 4.4 at integer times, tex 1500–1505: "this average
projects to `μ`.  The original base measure also projects to `μ`, by `a_1`-ergodicity and
continuity").  For a probability measure `ν` on the bundle invariant under `U` and `a_1` and
avoiding the loci, and `h₀` bounded continuous on `M`, `∫ h₀ ∘ proj dν = μ(h₀)`. -/
theorem integral_proj_eq (FI : FlatInputs G)
    (hg : 2 ≤ g) (hκ : ∀ i, 1 ≤ κ i) (𝔐 : SurfaceModel g κ A) [𝔐.CoverFacts]
    (x₀ : unitAreaLocus A) (hμ : IsAffineInvariantMeasure (abelianPeriodDim g m) A μ)
    (herg : ErgodicSMul SL(2, ℝ) (unitAreaLocus A) μ)
    (hsupp : μ.support = closure (MulAction.orbit SL(2, ℝ) x₀))
    (hdec : BackwardMoments.HasErgodicDecomposition g κ A SL2.upperTriangular)
    (hdich : BackwardMoments.SupportDichotomy g κ A 𝔐 x₀)
    (huniq : BackwardMoments.AffineUnique g κ A x₀ μ)
    (F : 𝔐.excludedLoci x₀ → unitAreaLocus A → ℝ≥0∞)
    (hF : ∀ a, IsRegularHeight a.1 (F a))
    (h₀ : unitAreaLocus A → ℝ) (hh₀ : Continuous h₀) {b : ℝ} (hb : ∀ y, |h₀ y| ≤ b)
    (ν : Measure (FlatBundle FI k)) [IsProbabilityMeasure ν]
    (hU : ∀ t : ℝ, ν.map (fun z => SL2.uSL t • z) = ν)
    (hA : ν.map (fun z => SL2.aSL 1 • z) = ν)
    (hN : ∀ a, ν {z | F a (proj FI k z) = ∞} = 0) :
    ∫ z, h₀ (proj FI k z) ∂ν = ∫ y, h₀ y ∂μ := by
  have hprobμ : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
  have : IsQuadraticConeScaling A := hS.periodManifold.isQuadraticConeScaling
  have : LocallyCompactSpace (unitAreaLocus A) :=
    (isClosed_unitAreaLocus A).isClosedEmbedding_subtypeVal.locallyCompactSpace
  have : TopologicalSpace.MetrizableSpace (unitAreaLocus A) :=
    TopologicalSpace.metrizableSpace_of_t3_secondCountable (unitAreaLocus A)
  have : μ.InnerRegularCompactLTTop := inferInstance
  have : SMulInvariantMeasure SL(2, ℝ) (unitAreaLocus A) μ := hμ.smulInvariantMeasure_sl2
  have := herg
  have hmeas : ∀ g : SL(2, ℝ), Measurable fun z : FlatBundle FI k => g • z := fun g =>
    (continuous_const_smul g).measurable
  have hmeas' : ∀ g : SL(2, ℝ), Measurable fun y : unitAreaLocus A => g • y := fun g =>
    (continuous_const_smul g).measurable
  have hactc : Continuous fun p : ℝ × FlatBundle FI k => SL2.aSL (-p.1) • p.2 :=
    (SL2.continuous_aSL.comp continuous_fst.neg).smul continuous_snd
  have hact := hactc.measurable
  have hact' : Measurable fun p : ℝ × unitAreaLocus A => SL2.aSL (-p.1) • p.2 :=
    ((SL2.continuous_aSL.comp continuous_fst.neg).smul continuous_snd).measurable
  have hpm : Measurable (proj FI k) := (continuous_proj FI k).measurable
  have hprob := isProbabilityMeasure_avgBack ν
  -- the average over one unit of time avoids the loci and projects to `μ`
  have hNb : ∀ a, avgBack ν {z | F a (proj FI k z) = ∞} = 0 := by
    intro a
    have hFm : Measurable fun z : FlatBundle FI k => F a (proj FI k z) :=
      (hF a).lsc.measurable.comp hpm
    have hme : MeasurableSet {z : FlatBundle FI k | F a (proj FI k z) = ∞} :=
      hFm (measurableSet_singleton ∞)
    rw [avgBack_apply hact ν hme]
    have e : ∀ t : ℝ, (fun z : FlatBundle FI k => SL2.aSL (-t) • z) ⁻¹'
        {z | F a (proj FI k z) = ∞} = {z | F a (proj FI k z) = ∞} := by
      intro t
      ext z
      simp only [mem_preimage, mem_ofPred_eq, proj_smul, (hF a).eq_top_iff]
      exact excludedLoci_smul_iff a _ _
    simp only [e, hN a, lintegral_zero]
  have hproj := map_proj_eq FI k hg hκ 𝔐 x₀ hμ herg hsupp hdec hdich huniq F hF (avgBack ν)
    (avgBack_map_u hact hmeas ν hU) (avgBack_map_a hact hmeas ν hA) hNb
  -- the projected measure
  have hν'a : (ν.map (proj FI k)).map (fun y => SL2.aSL 1 • y) = ν.map (proj FI k) := by
    rw [Measure.map_map (hmeas' _) hpm]
    have e : ((fun y : unitAreaLocus A => SL2.aSL 1 • y) ∘ proj FI k) =
        proj FI k ∘ fun z => SL2.aSL 1 • z := funext fun z => (proj_smul FI k _ z).symm
    rw [e, ← Measure.map_map hpm (hmeas _), hA]
  have havg : avgBack (ν.map (proj FI k)) = μ := by
    rw [avgBack_map (proj FI k) hpm (proj_smul FI k) hact hact' ν, hproj]
  have h1 := integral_eq_of_avgBack_eq (ergodic_aSL_one μ) hν'a havg h₀ hh₀ hb
  rwa [integral_map hpm.aemeasurable hh₀.measurable.aestronglyMeasurable] at h1


end Sat21
end RationalBilliards
