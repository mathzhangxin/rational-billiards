/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec07_Leaves.InvariantLift
import RationalBilliards.Sec02_Criterion.Labels

/-!
# An invariant measure lifts along a proper map

Used for Theorem 1.10 on the source `M` of the immersion of an orbit closure into the stratum (paper
v14, tex 227–228, 471–480): a `U`-invariant probability measure on `M` is lifted to a finite cover
of `M` ("measures on `M` are lifted", tex 752–756, 983–990).  The paper lifts by counting sheets;
here no group and no finite fibre is needed.  Let `π : E → N` be a proper continuous map, `E`
locally compact with countable basis, `N` Hausdorff.

* `exists_borel_section`: `π` has a Borel section over its image;
* `exists_uSL_lift`: if `SL(2, ℝ)` acts and `π` is equivariant, a `U`-invariant probability measure
  on the image of `π` is the image of a `U`-invariant probability measure on `E` (averages over
  `[0, n]` of any lift, and compactness).
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal MatrixGroups

namespace RationalBilliards
namespace Sat21

variable {E : Type*} [TopologicalSpace E] [T2Space E] [LocallyCompactSpace E]
  [SecondCountableTopology E]

omit [LocallyCompactSpace E] in
variable (E) in
/-- an injective lower semicontinuous function on a space with countable basis -/
theorem exists_lsc_injective : ∃ ι : E → ℝ≥0∞, LowerSemicontinuous ι ∧ Function.Injective ι := by
  classical
  obtain ⟨B, hB⟩ : ∃ B : ℕ → Set E, TopologicalSpace.IsTopologicalBasis (range B) := by
    obtain ⟨b, hc, -, hb⟩ := TopologicalSpace.exists_countable_basis E
    rcases isEmpty_or_nonempty E with hE | ⟨⟨x⟩⟩
    · refine ⟨fun _ => ∅, ?_⟩
      refine TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds
        (by rintro _ ⟨-, rfl⟩; exact isOpen_empty)
        fun a => (hE.false a).elim
    · obtain ⟨u, hu, -⟩ := hb.exists_subset_of_mem_open (mem_univ x) isOpen_univ
      obtain ⟨f, hf⟩ := hc.exists_eq_range ⟨u, hu⟩
      exact ⟨f, hf ▸ hb⟩
  let c : ℝ := 1 / 3
  have hc0 : 0 < c := by norm_num [c]
  have hc1 : c < 1 / 2 := by norm_num [c]
  let f : E → ℕ → Bool := fun x n => decide (x ∈ B n)
  refine ⟨fun x => ∑' n, ENNReal.ofReal (Cardinal.cantorFunctionAux c (f x) n), ?_, ?_⟩
  · refine lowerSemicontinuous_tsum fun n => ?_
    have h1 : (fun x => ENNReal.ofReal (Cardinal.cantorFunctionAux c (f x) n)) =
        (B n).indicator fun _ => ENNReal.ofReal (c ^ n) := by
      funext x
      by_cases hx : x ∈ B n <;> simp [f, Cardinal.cantorFunctionAux, hx]
    rw [h1]
    exact (hB.isOpen ⟨n, rfl⟩).lowerSemicontinuous_indicator zero_le
  · intro x y hxy
    have h1 : ∀ x, ∑' n, ENNReal.ofReal (Cardinal.cantorFunctionAux c (f x) n) =
        ENNReal.ofReal (Cardinal.cantorFunction c (f x)) := fun x =>
      (ENNReal.ofReal_tsum_of_nonneg (fun n => Cardinal.cantorFunctionAux_nonneg hc0.le)
        (Cardinal.summable_cantor_function _ hc0.le (hc1.trans (by norm_num)))).symm
    simp only [h1] at hxy
    have h0 : ∀ x, 0 ≤ Cardinal.cantorFunction c (f x) := fun x =>
      tsum_nonneg fun n => Cardinal.cantorFunctionAux_nonneg hc0.le
    have h2 := Cardinal.cantorFunction_injective hc0 hc1
      ((ENNReal.ofReal_eq_ofReal_iff (h0 x) (h0 y)).1 hxy)
    by_contra hne
    obtain ⟨u, v, hu, hv, hxu, hyv, huv⟩ := t2_separation hne
    obtain ⟨_, ⟨n, rfl⟩, hxn, hnu⟩ := hB.exists_subset_of_mem_open hxu hu
    have h3 := congrFun h2 n
    simp only [f, decide_eq_decide] at h3
    exact disjoint_left.1 huv (hnu (h3.1 hxn)) hyv |>.elim

variable [MeasurableSpace E] [BorelSpace E] {N : Type*} [TopologicalSpace N] [T2Space N]
  [MeasurableSpace N] [BorelSpace N] {π : E → N}

/-- **a proper continuous map has a Borel section over its image** -/
theorem exists_borel_section (hπ : IsProperMap π) [hne : Nonempty E] :
    ∃ s : N → E, Measurable s ∧ ∀ n ∈ range π, π (s n) = n := by
  have : PolishSpace E := Labels.polishSpace_of_locallyCompact E
  obtain ⟨ι, hι, hinj⟩ := exists_lsc_injective E
  let W : Set E := {e | ∀ e', π e' = π e → ι e ≤ ι e'}
  have hWc : Wᶜ = ⋃ q : ℚ, ι ⁻¹' Ioi (Real.toNNReal q : ℝ≥0∞) ∩
      π ⁻¹' (π '' (ι ⁻¹' Iic (Real.toNNReal q : ℝ≥0∞))) := by
    ext e
    simp only [W, mem_compl_iff, mem_ofPred_eq, not_forall, not_le, mem_iUnion, mem_inter_iff,
      mem_preimage, mem_Ioi, mem_image, mem_Iic]
    constructor
    · rintro ⟨e', h1, h2⟩
      obtain ⟨q, -, h3, h4⟩ := ENNReal.lt_iff_exists_rat_btwn.1 h2
      exact ⟨q, h4, e', h3.le, h1⟩
    · rintro ⟨q, h1, e', h2, h3⟩
      exact ⟨e', h3, h2.trans_lt h1⟩
  have hW : MeasurableSet W := by
    rw [← MeasurableSet.compl_iff, hWc]
    refine MeasurableSet.iUnion fun q => ((hι.isOpen_preimage _).measurableSet).inter ?_
    exact ((hπ.isClosedMap _ (hι.isClosed_preimage _)).preimage hπ.continuous).measurableSet
  have hWi : InjOn π W := fun x hx y hy hxy =>
    hinj (le_antisymm (hx y hxy.symm) (hy x hxy))
  have hemb := (hπ.continuous.continuousOn (s := W)).measurableEmbedding hW hWi
  obtain ⟨s, hs, hsp⟩ := hemb.exists_measurable_extend measurable_subtypeVal fun _ => hne
  refine ⟨s, hs, ?_⟩
  rintro _ ⟨e, rfl⟩
  have hK : IsCompact (π ⁻¹' {π e}) := hπ.isCompact_preimage isCompact_singleton
  obtain ⟨w, hw, hmin⟩ := (hι.lowerSemicontinuousOn _).exists_isMinOn ⟨e, rfl⟩ hK
  have hw' : π w = π e := hw
  have h1 : w ∈ W := fun e' he' => hmin (show π e' = π e by rw [he', hw'])
  have h2 : s (π w) = w := congrFun hsp ⟨w, h1⟩
  rw [← hw', h2]

section Lift

variable [MulAction SL(2, ℝ) E] [MulAction SL(2, ℝ) N]

/-- the uniform probability measure on `(0, n]` -/
private noncomputable def unif (n : ℕ) : Measure ℝ :=
  (n : ℝ≥0∞)⁻¹ • volume.restrict (Set.Ioc (0 : ℝ) n)

private lemma prob_unif {n : ℕ} (hn : 1 ≤ n) : IsProbabilityMeasure (unif n) := by
  constructor
  rw [unif, smul_apply, Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero,
    smul_eq_mul, ENNReal.ofReal_natCast]
  refine ENNReal.inv_mul_cancel ?_ (ENNReal.natCast_ne_top n)
  exact_mod_cast (Nat.pos_of_ne_zero (by omega)).ne'

/-- the average of `ν₀` along the horocycle flow over `(0, n]` -/
private noncomputable def avgU (ν₀ : Measure E) (n : ℕ) : Measure E :=
  ((unif n).prod ν₀).map fun p : ℝ × E => SL2.uSL p.1 • p.2

variable (hc : Continuous fun p : ℝ × E => SL2.uSL p.1 • p.2)
include hc

omit [T2Space E] [LocallyCompactSpace E] in
private lemma prob_avgU (ν₀ : Measure E) [IsProbabilityMeasure ν₀] {n : ℕ} (hn : 1 ≤ n) :
    IsProbabilityMeasure (avgU ν₀ n) := by
  have := prob_unif hn
  exact (Measure.isProbabilityMeasure_map_iff hc.measurable.aemeasurable).2 inferInstance

omit [T2Space E] [LocallyCompactSpace E] in
private lemma integral_avgU (ν₀ : Measure E) [IsProbabilityMeasure ν₀] {n : ℕ} (hn : 1 ≤ n)
    (h : BoundedContinuousFunction E ℝ) :
    ∫ z, h z ∂(avgU ν₀ n) = (n : ℝ)⁻¹ * ∫ s in (0 : ℝ)..n, ∫ z, h (SL2.uSL s • z) ∂ν₀ := by
  have := prob_unif hn
  rw [avgU, integral_map hc.measurable.aemeasurable h.continuous.measurable.aestronglyMeasurable]
  have hint : Integrable (fun p : ℝ × E => h (SL2.uSL p.1 • p.2)) ((unif n).prod ν₀) :=
    (integrable_const ‖h‖).mono' (h.continuous.measurable.comp hc.measurable).aestronglyMeasurable
      (ae_of_all _ fun p => h.norm_coe_le_norm _)
  rw [integral_prod _ hint, unif, integral_smul_measure,
    intervalIntegral.integral_of_le (Nat.cast_nonneg n)]
  simp [ENNReal.toReal_inv]

omit [T2Space E] [LocallyCompactSpace E] in
private lemma abs_avgU_sub_le (ν₀ : Measure E) [IsProbabilityMeasure ν₀] {n : ℕ} (hn : 1 ≤ n)
    (h : BoundedContinuousFunction E ℝ) (t : ℝ) :
    |∫ z, h (SL2.uSL t • z) ∂(avgU ν₀ n) - ∫ z, h z ∂(avgU ν₀ n)| ≤ 2 * |t| * ‖h‖ / n := by
  have hct : Continuous fun z : E => SL2.uSL t • z :=
    hc.comp (continuous_const.prodMk continuous_id)
  set φ : ℝ → ℝ := fun s => ∫ z, h (SL2.uSL s • z) ∂ν₀ with hφ
  have hφb : ∀ s, ‖φ s‖ ≤ ‖h‖ := fun s => by
    refine (norm_integral_le_of_norm_le_const (C := ‖h‖)
      (ae_of_all _ fun z => h.norm_coe_le_norm _)).trans ?_
    simp
  have hφm : StronglyMeasurable φ :=
    StronglyMeasurable.integral_prod_right (f := fun (s : ℝ) (z : E) => h (SL2.uSL s • z))
      (h.continuous.measurable.comp hc.measurable).stronglyMeasurable
  have hφi : ∀ a b : ℝ, IntervalIntegrable φ volume a b := fun a b => by
    rw [intervalIntegrable_iff]
    exact Measure.integrableOn_of_bounded (M := ‖h‖) measure_Ioc_lt_top.ne
      hφm.aestronglyMeasurable (ae_of_all _ hφb)
  have h1 := integral_avgU hc ν₀ hn h
  have h2 := integral_avgU hc ν₀ hn (h.compContinuous ⟨fun z => SL2.uSL t • z, hct⟩)
  have h2' : ∫ z, h (SL2.uSL t • z) ∂(avgU ν₀ n) = (n : ℝ)⁻¹ * ∫ s in t..(t + n), φ s := by
    have e := intervalIntegral.integral_comp_add_left (a := 0) (b := (n : ℝ)) φ t
    rw [add_zero] at e
    rw [← e]
    refine h2.trans ?_
    congr 1
    refine intervalIntegral.integral_congr fun s _ => ?_
    simp only [BoundedContinuousFunction.compContinuous_apply, ContinuousMap.coe_mk, hφ,
      ← mul_smul, SL2.uSL_mul]
  rw [h2', h1, ← mul_sub,
    intervalIntegral.integral_interval_sub_interval_comm (hφi _ _) (hφi _ _) (hφi _ _)]
  have e1 : |∫ s in t..0, φ s| ≤ ‖h‖ * |t| := by
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := t) (b := 0)
      (f := φ) (C := ‖h‖) (fun s _ => hφb s)
    simpa using this
  have e2 : |∫ s in (t + n)..n, φ s| ≤ ‖h‖ * |t| := by
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := t + n) (b := n)
      (f := φ) (C := ‖h‖) (fun s _ => hφb s)
    simpa using this
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  rw [abs_mul, abs_inv, Nat.abs_cast, div_eq_inv_mul]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 hn0.le)
  calc |(∫ s in t..0, φ s) - ∫ s in (t + n)..n, φ s|
      ≤ |∫ s in t..0, φ s| + |∫ s in (t + n)..n, φ s| := abs_sub _ _
    _ ≤ 2 * |t| * ‖h‖ := by linarith

omit [T2Space E] [LocallyCompactSpace E] [T2Space N] in
private lemma map_avgU (hπ : Continuous π) (hπe : ∀ (h : SL(2, ℝ)) (e : E), π (h • e) = h • π e)
    (hN : ∀ s : ℝ, Measurable fun n : N => SL2.uSL s • n) {ν : Measure N}
    (hU : ∀ s : ℝ, ν.map (fun n => SL2.uSL s • n) = ν) (ν₀ : Measure E) [IsProbabilityMeasure ν₀]
    (h0 : ν₀.map π = ν) {n : ℕ} (hn : 1 ≤ n) : (avgU ν₀ n).map π = ν := by
  have := prob_unif hn
  ext B hB
  rw [Measure.map_apply hπ.measurable hB, avgU,
    Measure.map_apply hc.measurable (hπ.measurable hB),
    Measure.prod_apply (hc.measurable (hπ.measurable hB))]
  have key : ∀ s : ℝ, ν₀ (Prod.mk s ⁻¹'
      ((fun p : ℝ × E => SL2.uSL p.1 • p.2) ⁻¹' (π ⁻¹' B))) = ν B := fun s => by
    have e : Prod.mk s ⁻¹' ((fun p : ℝ × E => SL2.uSL p.1 • p.2) ⁻¹' (π ⁻¹' B)) =
        π ⁻¹' ((fun x : N => SL2.uSL s • x) ⁻¹' B) := by
      ext z
      simp [hπe]
    rw [e, ← Measure.map_apply hπ.measurable (hN _ hB), h0, ← Measure.map_apply (hN _) hB, hU]
  simp [key]

/-- **a `U`-invariant probability measure lifts along a proper equivariant map** -/
theorem exists_uSL_lift (hπ : IsProperMap π)
    (hπe : ∀ (h : SL(2, ℝ)) (e : E), π (h • e) = h • π e)
    (hN : ∀ s : ℝ, Measurable fun n : N => SL2.uSL s • n) {ν : Measure N} [IsProbabilityMeasure ν]
    (hν : ν (range π)ᶜ = 0) (hU : ∀ s : ℝ, ν.map (fun n => SL2.uSL s • n) = ν) :
    ∃ ρ : Measure E, IsProbabilityMeasure ρ ∧ (∀ s : ℝ, ρ.map (fun e => SL2.uSL s • e) = ρ) ∧
      ρ.map π = ν := by
  have : PolishSpace E := Labels.polishSpace_of_locallyCompact E
  let _ := TopologicalSpace.upgradeIsCompletelyMetrizable E
  have hne : Nonempty E := by
    by_contra h
    have h1 : range π = ∅ := range_eq_empty_iff.2 (not_nonempty_iff.1 h)
    rw [h1, compl_empty, measure_univ] at hν
    exact one_ne_zero hν
  -- any lift
  obtain ⟨s, hs, hsπ⟩ := exists_borel_section hπ
  have hπm := hπ.continuous.measurable
  let ν₀ : Measure E := ν.map s
  have hν₀ : IsProbabilityMeasure ν₀ :=
    (Measure.isProbabilityMeasure_map_iff hs.aemeasurable).2 inferInstance
  have h0 : ν₀.map π = ν := by
    rw [Measure.map_map hπm hs]
    conv_rhs => rw [← Measure.map_id (μ := ν)]
    refine Measure.map_congr ((measure_eq_zero_iff_ae_notMem.1 hν).mono fun n hn => ?_)
    exact hsπ n (notMem_compl_iff.1 hn)
  -- its averages
  have h1 : ∀ k : ℕ, 1 ≤ k + 1 := fun k => Nat.le_add_left 1 k
  let μs : ℕ → ProbabilityMeasure E := fun k => ⟨avgU ν₀ (k + 1), prob_avgU hc ν₀ (h1 k)⟩
  have hμs : ∀ k, (μs k : Measure E) = avgU ν₀ (k + 1) := fun _ => rfl
  have hmap : ∀ k, (μs k : Measure E).map π = ν := fun k =>
    map_avgU hc hπ.continuous hπe hN hU ν₀ h0 (h1 k)
  -- compact sets of `E` seen from `N`
  have hcomp : ∀ K : Set E, IsCompact K → ∀ k,
      (μs k : Measure E) (π ⁻¹' (π '' K)) = ν₀ (π ⁻¹' (π '' K)) := fun K hK k => by
    have hm : MeasurableSet (π '' K) := (hK.image hπ.continuous).isClosed.measurableSet
    rw [← Measure.map_apply hπm hm, ← Measure.map_apply hπm hm, hmap, h0]
  have htight : IsTightMeasureSet {((μ : ProbabilityMeasure E) : Measure E) | μ ∈ range μs} := by
    rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
    intro ε hε
    obtain ⟨K, hK, hKε⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.1
      (isTightMeasureSet_singleton (μ := ν₀)) ε hε
    have hK' : IsCompact (π ⁻¹' (π '' K)) := hπ.isCompact_preimage (hK.image hπ.continuous)
    refine ⟨_, hK', ?_⟩
    rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩
    rw [prob_compl_eq_one_sub hK'.isClosed.measurableSet, hcomp K hK k,
      ← prob_compl_eq_one_sub hK'.isClosed.measurableSet]
    exact (measure_mono (compl_subset_compl.2 (subset_preimage_image π K))).trans (hKε ν₀ rfl)
  -- a limit along an ultrafilter
  let 𝒰 : Ultrafilter ℕ := Ultrafilter.of atTop
  have h𝒰 : (𝒰 : Filter ℕ) ≤ atTop := Ultrafilter.of_le atTop
  have hmem : closure (range μs) ∈ 𝒰.map μs := by
    rw [Ultrafilter.mem_map]
    exact Filter.mem_of_superset Filter.univ_mem fun k _ => subset_closure (mem_range_self k)
  obtain ⟨ρ, -, hlim'⟩ := (isCompact_closure_of_isTightMeasureSet htight).ultrafilter_le_nhds'
    (𝒰.map μs) hmem
  have hlim : Tendsto μs (𝒰 : Filter ℕ) (𝓝 ρ) := hlim'
  have hcs : ∀ t : ℝ, Continuous fun z : E => SL2.uSL t • z := fun t =>
    hc.comp (continuous_const.prodMk continuous_id)
  refine ⟨(ρ : Measure E), inferInstance, fun t => ?_, ?_⟩
  · refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun h => ?_
    rw [integral_map (hcs t).measurable.aemeasurable h.continuous.aestronglyMeasurable]
    let ht : BoundedContinuousFunction E ℝ := h.compContinuous ⟨fun z => SL2.uSL t • z, hcs t⟩
    have hhtcoe : ∀ z, ht z = h (SL2.uSL t • z) := fun _ => rfl
    have hlimh := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hlim) h
    have hlimt := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hlim) ht
    have hzero : Tendsto (fun k : ℕ => 2 * |t| * ‖h‖ / ((k + 1 : ℕ) : ℝ)) (𝒰 : Filter ℕ)
        (𝓝 0) :=
      ((tendsto_const_div_atTop_nhds_zero_nat (2 * |t| * ‖h‖)).comp
        (tendsto_add_atTop_nat 1)).mono_left h𝒰
    have hdiff : ∫ z, ht z ∂(ρ : Measure E) - ∫ z, h z ∂(ρ : Measure E) = 0 := by
      refine abs_eq_zero.1 (le_antisymm
        (le_of_tendsto_of_tendsto' (hlimt.sub hlimh).abs hzero fun k => ?_) (abs_nonneg _))
      rw [hμs k]
      simp only [hhtcoe]
      exact abs_avgU_sub_le hc ν₀ (h1 k) h t
    simp only [hhtcoe] at hdiff
    linarith
  · -- the image of the limit
    have hle : ∀ B : Set N, MeasurableSet B → ν B ≤ (ρ : Measure E).map π B := fun B hB => by
      rw [← h0, Measure.map_apply hπm hB, Measure.map_apply hπm hB,
        (hπm hB).measure_eq_iSup_isCompact]
      refine iSup₂_le fun K hKB => iSup_le fun hK => ?_
      have hK' : IsClosed (π ⁻¹' (π '' K)) :=
        (hK.image hπ.continuous).isClosed.preimage hπ.continuous
      have h2 := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hlim hK'
      simp only [hcomp K hK, limsup_const] at h2
      refine (measure_mono (subset_preimage_image π K)).trans (h2.trans (measure_mono ?_))
      rintro x ⟨y, hy, hxy⟩
      have h3 : π y ∈ B := hKB hy
      rwa [hxy] at h3
    have hp : IsProbabilityMeasure ((ρ : Measure E).map π) :=
      (Measure.isProbabilityMeasure_map_iff hπm.aemeasurable).2 inferInstance
    exact (Measure.eq_of_le_of_measure_univ_eq (Measure.le_iff.2 hle)
      (by rw [measure_univ, measure_univ])).symm

end Lift

end Sat21
end RationalBilliards
