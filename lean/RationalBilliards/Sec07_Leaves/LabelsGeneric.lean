/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec02_Criterion.ErgodicDecomposition
import RationalBilliards.Sec04_Walks.LabelGeneric
import RationalBilliards.Sec07_Leaves.CoordinateData
import RationalBilliards.Sec07_Leaves.CommonUnits

/-!
# Backward genericity of labels and Lemma 7.3 for almost every label

A criterion for backward genericity by approximation with countably many functions
(`Top2Gen.tendsto_backward_of_approx`); Lemma 7.3 for almost every exceptional label
(`ae_label_h73`); the scalar case is impossible when no scalar direction is left
(`not_caseAt_scal_trivData`).
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups BoundedContinuousFunction

namespace RationalBilliards
namespace Top2Gen

section Generic

variable {Z : Type*} [PseudoMetricSpace Z] [MeasurableSpace Z] [BorelSpace Z]
  [MulAction SL(2, ℝ) Z] [ContinuousSMul SL(2, ℝ) Z]

/-- **Portmanteau criterion for backward genericity** (the backward analogue of
`Labels.isPositiveGeneric_of_approx`): if the backward time averages `τ⁻¹ ∫_0^τ φ(a_{-t} y) dt` of
the functions `φ = approxIndicator (V s) j` (`V` an approximating family of open sets) converge to
their `ρ`-integrals, `ρ` a probability measure, then they converge for every bounded continuous
function.  No tightness is needed: the limit is a probability measure. -/
theorem tendsto_backward_of_approx {V : Finset ℕ → Set Z} (hV : Labels.IsApproxFamily V)
    (ρ : Measure Z) [IsProbabilityMeasure ρ] (y : Z)
    (hy : ∀ s : Finset ℕ, ∀ j : ℕ, Tendsto (fun τ : ℝ =>
      (∫ t in (0 : ℝ)..τ, approxIndicator (V s) j (SL2.aSL (-t) • y)) / τ) atTop
      (𝓝 (∫ x, approxIndicator (V s) j x ∂ρ)))
    (f : Z →ᵇ ℝ) :
    Tendsto (fun τ : ℝ => (∫ t in (0 : ℝ)..τ, f (SL2.aSL (-t) • y)) / τ) atTop
      (𝓝 (∫ x, f x ∂ρ)) := by
  set φ : ℝ → Z → Z := fun t z => SL2.aSL (-t) • z with hφdef
  have hφy : Measurable fun t => φ t y :=
    ((SL2.continuous_aSL.comp continuous_neg).smul continuous_const).measurable
  have hy' : ∀ s j, Tendsto (fun τ : ℝ =>
      τ⁻¹ * ∫ t in (0 : ℝ)..τ, approxIndicator (V s) j (φ t y)) atTop
      (𝓝 (∫ x, approxIndicator (V s) j x ∂ρ)) := fun s j =>
    (hy s j).congr fun τ => div_eq_inv_mul _ _
  let P : ℝ → ProbabilityMeasure Z := fun τ =>
    if hτ : 0 < τ then ⟨flowEmpirical φ τ y, isProbabilityMeasure_flowEmpirical hφy hτ⟩
    else ⟨ρ, inferInstance⟩
  have hP : ∀ τ, 0 < τ → (P τ : Measure Z) = flowEmpirical φ τ y := fun τ hτ => by
    simp [P, hτ]
  let ρ' : ProbabilityMeasure Z := ⟨ρ, inferInstance⟩
  have hconv : Tendsto P atTop (𝓝 ρ') := by
    refine MeasureTheory.tendsto_of_forall_isOpen_le_liminf' fun G hG => ?_
    refine le_of_forall_lt fun b hb => ?_
    obtain ⟨b', hbb', hb'⟩ := exists_between hb
    refine hbb'.trans_le (le_liminf_of_le (by isBoundedDefault) ?_)
    obtain ⟨s, hsG, hs⟩ := hV.2 ρ G hG b' hb'
    by_cases hc : (V s)ᶜ.Nonempty
    · have h1 := (ENNReal.tendsto_ofReal (tendsto_integral_approxIndicator (ν := ρ) (hV.1 s)
        hc)).eventually (lt_mem_nhds (show b' < ENNReal.ofReal (ρ.real (V s)) by
          rwa [ofReal_measureReal (measure_ne_top ρ _)]))
      obtain ⟨j, hj⟩ := h1.exists
      have h2 := (ENNReal.tendsto_ofReal (hy' s j)).eventually (lt_mem_nhds hj)
      filter_upwards [h2, eventually_gt_atTop 0] with τ hτ hτ0
      have := isProbabilityMeasure_flowEmpirical hφy hτ0
      rw [hP τ hτ0]
      calc b' ≤ ENNReal.ofReal (τ⁻¹ * ∫ t in (0 : ℝ)..τ, approxIndicator (V s) j (φ t y)) :=
            hτ.le
        _ = ENNReal.ofReal (∫ x, approxIndicator (V s) j x ∂(flowEmpirical φ τ y)) := by
            rw [integral_flowEmpirical hφy hτ0 (continuous_approxIndicator _ j).measurable]
        _ ≤ flowEmpirical φ τ y (V s) :=
            ofReal_integral_approxIndicator_le _ (hV.1 s).measurableSet j
        _ ≤ flowEmpirical φ τ y G := measure_mono hsG
    · have hVs : V s = univ := by
        simpa [not_nonempty_iff_eq_empty] using hc
      have hG' : G = univ := eq_univ_of_univ_subset (hVs ▸ hsG)
      refine Eventually.of_forall fun τ => ?_
      rw [hG', measure_univ]
      exact (hb'.trans_le prob_le_one).le
  have := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hconv) f
  refine this.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with τ hτ
  rw [hP τ hτ, integral_flowEmpirical hφy hτ f.continuous.measurable, div_eq_inv_mul]

end Generic

/-- **A countable approximating family of relatively compact open sets** on a locally compact,
second countable Hausdorff space (finite unions of relatively compact basic open sets). -/
lemma exists_approx_relcompact {Z : Type*} [TopologicalSpace Z] [MeasurableSpace Z] [T2Space Z]
    [LocallyCompactSpace Z] [SecondCountableTopology Z] :
    ∃ V : Finset ℕ → Set Z, Labels.IsApproxFamily V ∧ ∀ s, IsCompact (closure (V s)) := by
  obtain ⟨B, hBc, -, hB⟩ := TopologicalSpace.exists_countable_basis Z
  set B' : Set (Set Z) := {b | b ∈ B ∧ IsCompact (closure b)} with hB'def
  have hB' : TopologicalSpace.IsTopologicalBasis B' := by
    refine TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds (fun u hu => hB.isOpen hu.1) ?_
    intro a u hau hu
    obtain ⟨K, hK, haK, hKu⟩ := exists_compact_subset hu hau
    obtain ⟨v, hvB, hav, hvK⟩ := hB.exists_subset_of_mem_open haK isOpen_interior
    refine ⟨v, ⟨hvB, ?_⟩, hav, hvK.trans (interior_subset.trans hKu)⟩
    exact hK.of_isClosed_subset isClosed_closure
      (closure_minimal (hvK.trans interior_subset) hK.isClosed)
  have hB'c : B'.Countable := hBc.mono fun b hb => hb.1
  obtain ⟨e, he⟩ : ∃ e : ℕ → Set Z, insert ∅ B' = range e :=
    (hB'c.insert ∅).exists_eq_range (insert_nonempty _ _)
  have he_mem : ∀ n, e n ∈ insert ∅ B' := fun n => he.symm ▸ mem_range_self n
  have he_open : ∀ n, IsOpen (e n) := fun n => by
    rcases he_mem n with h | h
    · rw [h]; exact isOpen_empty
    · exact hB.isOpen h.1
  have he_cpt : ∀ n, IsCompact (closure (e n)) := fun n => by
    rcases he_mem n with h | h
    · rw [h, closure_empty]; exact isCompact_empty
    · exact h.2
  have hBe : B' ⊆ range e := he ▸ subset_insert _ _
  refine ⟨fun s => ⋃ n ∈ s, e n, ⟨fun s => isOpen_biUnion fun n _ => he_open n,
    fun ρ G hG b hb => exists_finset_approx ρ hB' hBe hG hb⟩, fun s => ?_⟩
  exact (s.finite_toSet.isCompact_biUnion fun n _ => he_cpt n).of_isClosed_subset
    isClosed_closure (closure_minimal (iUnion₂_mono fun n _ => subset_closure)
      (isClosed_biUnion_finset fun n _ => isClosed_closure))

/-- **Uniform continuity along `U` of a continuous function vanishing off a compact set**
(as for `h ∈ C_c(M)` in the paper): tube lemma on `{0} × u_{[-1,1]} K`. -/
lemma unif_uSL_of_compact {Y : Type*} [TopologicalSpace Y] [MulAction SL(2, ℝ) Y]
    [ContinuousSMul SL(2, ℝ) Y] {h : Y → ℝ} (hh : Continuous h) {K : Set Y} (hK : IsCompact K)
    (h0 : ∀ y ∉ K, h y = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ s : ℝ, |s| < δ → ∀ y, |h (SL2.uSL s • y) - h y| ≤ ε := by
  have hact : Continuous fun p : ℝ × Y => SL2.uSL p.1 • p.2 :=
    (SL2.continuous_uSL.comp continuous_fst).smul continuous_snd
  set K' := (fun p : ℝ × Y => SL2.uSL p.1 • p.2) '' (Icc (-1 : ℝ) 1 ×ˢ K) with hK'def
  have hK' : IsCompact K' := (isCompact_Icc.prod hK).image hact
  have hg : Continuous fun p : ℝ × Y => |h (SL2.uSL p.1 • p.2) - h p.2| :=
    continuous_abs.comp ((hh.comp hact).sub (hh.comp continuous_snd))
  have hn : IsOpen {p : ℝ × Y | |h (SL2.uSL p.1 • p.2) - h p.2| < ε} :=
    isOpen_lt hg continuous_const
  have hsub : ({0} : Set ℝ) ×ˢ K' ⊆ {p : ℝ × Y | |h (SL2.uSL p.1 • p.2) - h p.2| < ε} := by
    rintro ⟨s, y⟩ ⟨hs, -⟩
    simp only [mem_singleton_iff] at hs
    subst hs
    simp [SL2.uSL_zero, hε]
  obtain ⟨u, v, hu, -, h0u, hK'v, huv⟩ := generalized_tube_lemma isCompact_singleton hK' hn hsub
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hu 0 (h0u rfl)
  refine ⟨min δ 1, lt_min hδ one_pos, fun s hs y => ?_⟩
  by_cases hy : y ∈ K'
  · have hsu : s ∈ u := hball (by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero]; exact hs.trans_le (min_le_left _ _))
    have hmem := huv (show (s, y) ∈ u ×ˢ v from ⟨hsu, hK'v hy⟩)
    exact (show |h (SL2.uSL s • y) - h y| < ε from hmem).le
  · have hs1 : |s| ≤ 1 := (hs.trans_le (min_le_right _ _)).le
    have hyK : y ∉ K := fun h' => hy (by
      refine ⟨(0, y), ⟨⟨by norm_num, by norm_num⟩, h'⟩, ?_⟩
      show SL2.uSL 0 • y = y
      rw [SL2.uSL_zero, one_smul])
    have hsyK : SL2.uSL s • y ∉ K := fun h' => hy (by
      refine ⟨(-s, SL2.uSL s • y), ⟨⟨by linarith [neg_abs_le s, le_abs_self s],
        by linarith [neg_abs_le s]⟩, h'⟩, ?_⟩
      show SL2.uSL (-s) • SL2.uSL s • y = y
      rw [← mul_smul, SL2.uSL_mul, neg_add_cancel, SL2.uSL_zero, one_smul])
    rw [h0 _ hsyK, h0 _ hyK, sub_zero, abs_zero]
    exact hε.le

end Top2Gen

namespace Thm18

open Dynamics Moduli

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type*} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}

namespace Cover.FlatBundle

variable [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)}
  {G : Cover (g := g) (κ := κ) μ} (FI : FlatInputs G)

/-- the lift `ν ↦ τ_*ν` of a `U`-invariant measure carried by the good locus to the base `M̃/Γ` of
the flat bundle is `U`-invariant (`τB_smul`) -/
lemma map_τB_uSL (ν : Measure (unitAreaLocus A))
    (hU : ∀ t : ℝ, ν.map (fun y => SL2.uSL t • y) = ν) (hgood : ∀ᵐ x ∂ν, x ∈ G.good) (t : ℝ) :
    (ν.map (τB FI)).map (fun z => SL2.uSL t • z) = ν.map (τB FI) := by
  rw [Measure.map_map (continuous_const_smul _).measurable (measurable_τB FI)]
  conv_rhs => rw [← hU t]
  rw [Measure.map_map (measurable_τB FI) (continuous_const_smul _).measurable]
  exact Measure.map_congr (hgood.mono fun x hx => (τB_smul FI _ hx).symm)

/-- **Admissibility (4.4) on the base of the flat bundle** for the lift `τ_*ν`: the walk of
Proposition 4.4 started from `(a_{-N})_* τ_*ν` has its heights at step `j ≤ N` given by the
heights of `(a_{-(N-j)})_* ν` downstairs (`map_endpoint_of_invariant`; `proj ∘ τB = id` on the
good locus).  Hypothesis `hH`: the height bounds (4.4) of the statement of Theorem 1.10. -/
lemma admissible_τB {ι : Type*} (Nset : ι → Set (unitAreaLocus A))
    (F : ι → unitAreaLocus A → ℝ≥0∞) (hF : ∀ a, IsRegularHeight (Nset a) (F a)) (a₀ : ι)
    (Cb : ι → ℝ≥0∞) (ν : Measure (unitAreaLocus A)) [IsProbabilityMeasure ν]
    (hU : ∀ t : ℝ, ν.map (fun y => SL2.uSL t • y) = ν) (hgood : ∀ᵐ x ∂ν, x ∈ G.good)
    (hH : ∀ (j : ℕ) a, ∫⁻ y, F a y ∂(ν.map fun y => SL2.aSL (-(j : ℝ)) • y) ≤ Cb a) (N : ℕ) :
    (growthSetup FI 0 Nset F hF a₀).toWalkSetup.Admissible Cb N
      ((ν.map (τB FI)).map fun z => SL2.aSL (-(N : ℝ)) • z) := by
  intro j hj a
  set GS := growthSetup FI 0 Nset F hF a₀ with hGS
  have hZ : ∀ g : SL(2, ℝ), Measurable fun z : FlatBundle FI 0 => g • z := fun g =>
    (continuous_const_smul g).measurable
  have hX : ∀ g : SL(2, ℝ), Measurable fun x : unitAreaLocus A => g • x := fun g =>
    (continuous_const_smul g).measurable
  have hρU := map_τB_uSL FI ν hU hgood
  have hinv := PlaneBundle.map_aSL_invariant hZ (ν.map (τB FI)) hρU (-(N : ℝ))
  have hend := GS.map_endpoint_of_invariant _ hinv j
  have hFm : Measurable (F a) := (hF a).lsc.measurable
  have hfπ : Measurable fun z : FlatBundle FI 0 => F a (proj FI 0 z) :=
    hFm.comp (continuous_proj FI 0).measurable
  have e : (j : ℝ) + -(N : ℝ) = -(((N - j : ℕ) : ℝ)) := by
    rw [Nat.cast_sub hj]; ring
  calc ∫⁻ p, GS.toWalkSetup.f a (walk GS.toWalkSetup.T j p.1 p.2)
        ∂(GS.toWalkSetup.law ((ν.map (τB FI)).map fun z => SL2.aSL (-(N : ℝ)) • z))
      = ∫⁻ p, F a (proj FI 0 (stepProd j (fun i => clamp2 (p.1 i)) • p.2))
        ∂(GS.toWalkSetup.law ((ν.map (τB FI)).map fun z => SL2.aSL (-(N : ℝ)) • z)) := by
        refine lintegral_congr fun p => ?_
        rw [GS.walk_toWalkSetup]
        rfl
    _ = ∫⁻ z, F a (proj FI 0 z) ∂(((ν.map (τB FI)).map fun z => SL2.aSL (-(N : ℝ)) • z).map
          fun z => SL2.aSL (j : ℝ) • z) := by
        rw [← hend, lintegral_map hfπ (GS.measurable_endpoint j)]
    _ = ∫⁻ x, F a (SL2.aSL (-(((N - j : ℕ) : ℝ))) • x) ∂ν := by
        rw [Measure.map_map (hZ _) (hZ _), Measure.map_map ((hZ _).comp (hZ _)) (measurable_τB FI),
          lintegral_map hfπ (((hZ _).comp (hZ _)).comp (measurable_τB FI))]
        refine lintegral_congr_ae (hgood.mono fun x hx => ?_)
        simp only [Function.comp_apply]
        rw [← mul_smul, SL2.aSL_mul, proj_smul, proj_τB FI hx, e]
    _ = ∫⁻ y, F a y ∂(ν.map fun y => SL2.aSL (-(((N - j : ℕ) : ℝ))) • y) :=
        (lintegral_map hFm (hX _)).symm
    _ ≤ Cb a := hH (N - j) a

/-- the regularity hypotheses `hint`, `hh`, `hunif` of `ae_tendsto_backward_averages_real` for a
continuous function vanishing off a compact set of `M` (the paper's `h ∈ C_c(M)`) -/
lemma testFun_reg {h₀ : unitAreaLocus A → ℝ} (hh₀ : Continuous h₀) {K : Set (unitAreaLocus A)}
    (hK : IsCompact K) (h0 : ∀ y ∉ K, h₀ y = 0) :
    (∀ (z : FlatBundle FI 0) (a c : ℝ),
      IntervalIntegrable (fun t : ℝ => h₀ (proj FI 0 (SL2.aSL (-t) • z))) volume a c) ∧
    (Continuous fun z : FlatBundle FI 0 =>
      ∫ t in (0 : ℝ)..1, h₀ (proj FI 0 (SL2.aSL (-t) • z))) ∧
    (∀ ε > 0, ∃ δ > 0, ∀ s : ℝ, |s| < δ → ∀ z : FlatBundle FI 0,
      |(∫ t in (0 : ℝ)..1, h₀ (proj FI 0 (SL2.aSL (-t) • SL2.uSL s • z))) -
        ∫ t in (0 : ℝ)..1, h₀ (proj FI 0 (SL2.aSL (-t) • z))| ≤ ε) := by
  have hjoint : Continuous fun p : FlatBundle FI 0 × ℝ => h₀ (proj FI 0 (SL2.aSL (-p.2) • p.1)) :=
    hh₀.comp ((continuous_proj FI 0).comp
      ((SL2.continuous_aSL.comp continuous_snd.neg).smul continuous_fst))
  have hcont : ∀ z : FlatBundle FI 0, Continuous fun t : ℝ => h₀ (proj FI 0 (SL2.aSL (-t) • z)) :=
    fun z => by
      have h := hjoint.comp ((continuous_const : Continuous fun _ : ℝ => z).prodMk continuous_id)
      simp only [Function.comp_def] at h
      exact h
  refine ⟨fun z a c => (hcont z).intervalIntegrable a c, ?_, fun ε hε => ?_⟩
  · exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      (f := fun z t => h₀ (proj FI 0 (SL2.aSL (-t) • z))) hjoint continuous_const
  · obtain ⟨δ, hδ, hu⟩ := Top2Gen.unif_uSL_of_compact hh₀ hK h0 hε
    refine ⟨δ, hδ, fun s hs z => ?_⟩
    rw [← intervalIntegral.integral_sub ((hcont _).intervalIntegrable 0 1)
      ((hcont z).intervalIntegrable 0 1)]
    have hb := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 1)
      (C := ε) (f := fun t => h₀ (proj FI 0 (SL2.aSL (-t) • SL2.uSL s • z)) -
        h₀ (proj FI 0 (SL2.aSL (-t) • z))) (fun t ht => by
        have ht0 : 0 ≤ t := by
          rw [Set.uIoc_of_le zero_le_one] at ht; exact ht.1.le
        have e1 : SL2.aSL (-t) • SL2.uSL s • z =
            SL2.uSL (Real.exp (2 * -t) * s) • SL2.aSL (-t) • z := by
          rw [← mul_smul, ← mul_smul, SL2.aSL_mul_uSL_comm]
        rw [Real.norm_eq_abs, e1, proj_smul]
        refine hu _ ?_ _
        rw [abs_mul, abs_of_pos (Real.exp_pos _)]
        calc Real.exp (2 * -t) * |s| ≤ 1 * |s| := by
              gcongr; exact Real.exp_le_one_iff.2 (by linarith)
          _ < δ := by rw [one_mul]; exact hs)
    rw [sub_zero, abs_one, mul_one, Real.norm_eq_abs] at hb
    exact hb

end Cover.FlatBundle

namespace StratumInputs

variable [hS : IsAbelianStratum g κ A] {𝔐 : SurfaceModel g κ A} {μ : Measure (unitAreaLocus A)}

open Cover.FlatBundle LabelMeas in
/-- **Corollary 4.5 for the downstairs labels, for all bounded continuous test functions** (the
hypothesis `hgen` of `h73_of_inputs`).  For a labelling `lab` of `ν` (measurable,
`IsLabel (lab z) z` a.e.), for `ν`-almost every `z` and every `f ∈ C_b(M)`:
`T⁻¹ ∫_0^T ∫ f(a_{-t} x) d(lab z)(x) dt → μ(f)`. Proof: `ν` is lifted to the base `M̃/Γ` of the
flat bundle by the Borel section (`τB`); the lift is `U`-invariant and its push-backs are
admissible (`admissible_τB`, from the height bounds `hheight`).  Proposition 4.4 along real times
(`ae_tendsto_backward_averages_real`, `k = 0`) applies to the countable family
`approxIndicator (V s) j` of continuous functions vanishing off compact sets
(`exists_approx_relcompact`, `testFun_reg`: `hint`, `hh`, `hunif` hold for them), and is read
downstairs (`proj ∘ τB = id` on the good locus).  The portmanteau argument
(`tendsto_backward_of_approx`; the limit `μ` is a probability measure, so no mass escapes) gives
backward genericity of `ν`-a.e. point for all `f ∈ C_b`; this passes to `lab z`-a.e. point
(`ae_ae_of_bind`) and to the averaged measures by dominated convergence
(`tendsto_average_integral_real`).  So the two labellings need not be identified: the argument
works for any labelling of `ν`. Hypotheses: statement of Theorem 1.10
(`hμ, herg, hsupp, ν, hνM, hU, hheight`); `hdich`, `huniq` (Lemma 2.3, through
`ae_tendsto_backward_averages_real`), `hmb` (G: multiple branches lie in the loci, for the good
locus), `FI` (G); (D) `lab`, `hlab`. -/
theorem ae_label_backward_generic_Cb [𝔐.CoverFacts] (I : StratumInputs 𝔐 μ) (FI : FlatInputs I.G)
    (hg : 2 ≤ g) (hκ : ∀ i, 1 ≤ κ i) (x₀ : unitAreaLocus A)
    (hμ : IsAffineInvariantMeasure (abelianPeriodDim g m) A μ)
    (herg : ErgodicSMul SL(2, ℝ) (unitAreaLocus A) μ)
    (hsupp : μ.support = closure (MulAction.orbit SL(2, ℝ) x₀))
    (hdich : BackwardMoments.SupportDichotomy g κ A 𝔐 x₀)
    (huniq : BackwardMoments.AffineUnique g κ A x₀ μ) (hmb : MultBranchInLoci 𝔐 x₀ I.G)
    (ν : Measure (unitAreaLocus A)) [IsProbabilityMeasure ν]
    (hνM : ν (closure (MulAction.orbit SL(2, ℝ) x₀))ᶜ = 0)
    (hU : ∀ s : ℝ, ν.map (fun y => SL2.uSL s • y) = ν)
    (hheight : ∀ N ∈ 𝔐.excludedLoci x₀, ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ j : ℕ,
      ∫⁻ y, 𝔐.height hg hκ N y ∂(ν.map fun y => SL2.aSL (-(j : ℝ)) • y) ≤ C)
    (lab : unitAreaLocus A → Measure (unitAreaLocus A)) (hlab : IsLabelling ν lab) :
    ∀ᵐ z ∂ν, ∀ f : unitAreaLocus A →ᵇ ℝ, Tendsto (fun T : ℝ =>
      (∫ t in (0 : ℝ)..T, ∫ x, f (SL2.aSL (-t) • x) ∂(lab z)) / T) atTop
      (𝓝 (∫ x, f x ∂μ)) := by
  have : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
  have hdec := ErgodicDecompositionP.hasErgodicDecomposition_upperTriangular (A := A) hg hκ 𝔐
  have hgoodν := ae_good_of_heights hg hκ 𝔐 x₀ hsupp I.G hmb
    (BackwardMoments.lociCountable hg hκ 𝔐) ν hνM hheight
  let F : 𝔐.excludedLoci x₀ → unitAreaLocus A → ℝ≥0∞ := fun a => 𝔐.height hg hκ a.1
  have hF : ∀ a : 𝔐.excludedLoci x₀, IsRegularHeight a.1 (F a) := fun a =>
    𝔐.isRegularHeight_height hg hκ (a.2.imp id And.left)
  choose Cb hCb hH using fun a : 𝔐.excludedLoci x₀ => hheight a.1 a.2
  have hadm := fun N => admissible_τB FI (fun a => a.1) F hF ⟨∅, Or.inl rfl⟩ Cb ν hU hgoodν
    (fun j a => hH a j) N
  have hρU := map_τB_uSL FI ν hU hgoodν
  -- a compatible metric and a countable approximating family of relatively compact open sets
  have := Labels.polishSpace_unitAreaLocus (g := g) (κ := κ) (A := A)
  have : IsQuadraticConeScaling A := hS.periodManifold.isQuadraticConeScaling
  have : LocallyCompactSpace (unitAreaLocus A) :=
    (isClosed_unitAreaLocus A).isClosedEmbedding_subtypeVal.locallyCompactSpace
  let : PseudoMetricSpace (unitAreaLocus A) :=
    TopologicalSpace.pseudoMetrizableSpacePseudoMetric _
  obtain ⟨V, hV, hVc⟩ := Top2Gen.exists_approx_relcompact (Z := unitAreaLocus A)
  -- Proposition 4.4 along real times for each test function, on the base of the flat bundle
  have hρ : ∀ s : Finset ℕ, ∀ j : ℕ, ∀ᵐ ω ∂(ν.map (τB FI)), Tendsto (fun T : ℝ =>
      (∫ t in (0 : ℝ)..T, approxIndicator (V s) j (proj FI 0 (SL2.aSL (-t) • ω))) / T) atTop
      (𝓝 (∫ y, approxIndicator (V s) j y ∂μ)) := by
    intro s j
    obtain ⟨hint, hh, hunif⟩ := testFun_reg FI (continuous_approxIndicator (V s) j) (hVc s)
      (fun y hy => approxIndicator_of_notMem j fun h => hy (subset_closure h))
    exact ae_tendsto_backward_averages_real 0 FI hg hκ 𝔐 x₀ hμ herg hsupp hdec hdich huniq F hF
      ⟨∅, Or.inl rfl⟩ (approxIndicator (V s) j) (continuous_approxIndicator (V s) j).measurable
      (abs_approxIndicator_le (V s) j) hint hh hunif Cb hCb (ν.map (τB FI)) hρU hadm
  have hρall := ae_all_iff.2 fun s => ae_all_iff.2 (hρ s)
  have hνall := ae_of_ae_map (measurable_τB FI).aemeasurable hρall
  -- backward genericity of `ν`-almost every point for all bounded continuous functions
  have hgenν : ∀ᵐ x ∂ν, ∀ f : unitAreaLocus A →ᵇ ℝ, Tendsto (fun T : ℝ =>
      (∫ t in (0 : ℝ)..T, f (SL2.aSL (-t) • x)) / T) atTop (𝓝 (∫ y, f y ∂μ)) := by
    filter_upwards [hνall, hgoodν] with x hx hxg f
    refine Top2Gen.tendsto_backward_of_approx hV μ x (fun s j => ?_) f
    refine (hx s j).congr fun T => ?_
    congr 1
    refine intervalIntegral.integral_congr fun t _ => ?_
    rw [proj_smul, proj_τB FI hxg]
  -- disintegration over the labels and dominated convergence
  have hbind := eq_bind_of_isLabel ν hU lab hlab.2
  have hlabgen := ae_ae_of_bind ν lab hlab.1 hbind hgenν
  have hact : Measurable fun p : ℝ × unitAreaLocus A => SL2.aSL p.1 • p.2 :=
    ((SL2.continuous_aSL.comp continuous_fst).smul continuous_snd).measurable
  filter_upwards [hlabgen, hlab.2] with z hz hzl f
  have := hzl.1
  exact tendsto_average_integral_real hact (lab z) f f.continuous.measurable (b := ‖f‖)
    (fun w => by rw [← Real.norm_eq_abs]; exact f.norm_coe_le_norm w) _
    (hz.mono fun x hx => hx f)

open LabelMeas in
/-- **Lemma 7.3 on the stratum for almost every exceptional label**, with the hypothesis `hgen` of
`h73_of_inputs` (Corollary 4.5 for the label, all `f ∈ C_b`) discharged by
`ae_label_backward_generic_Cb`, and `hgood`, `hC` by `ae_good_of_heights`, `ae_complete_of_inputs`
through the barycentre formula. `hdich`, `huniq`, `hlen`, `hmb`, `hdeck`, `FI`, `O`, `hrow`; (D)
`lab`. -/
theorem ae_label_h73 [𝔐.CoverFacts] (I : StratumInputs 𝔐 μ) (FI : FlatInputs I.G)
    (hg : 2 ≤ g) (hκ : ∀ i, 1 ≤ κ i) (x₀ : unitAreaLocus A)
    (hμ : IsAffineInvariantMeasure (abelianPeriodDim g m) A μ)
    (herg : ErgodicSMul SL(2, ℝ) (unitAreaLocus A) μ)
    (hsupp : μ.support = closure (MulAction.orbit SL(2, ℝ) x₀))
    (hdich : BackwardMoments.SupportDichotomy g κ A 𝔐 x₀)
    (huniq : BackwardMoments.AffineUnique g κ A x₀ μ) (hmb : MultBranchInLoci 𝔐 x₀ I.G)
    (hlen : ∀ x : unitAreaLocus A, ∀ r ∈ Icc (0 : ℝ) 1,
      Real.exp (-1) * 𝔐.sys (x : X) ≤ 𝔐.sys ((SL2.aSL (-r) • x : unitAreaLocus A) : X))
    (O : ∀ b, 2 * b ≤ I.G.V.N - 2 → OseledetsInput I b)
    (hrow : ∀ q : I.G.Mt, I.G.harmQ q (I.G.dev q).2 ≤ 1)
    (hdeck : I.G.DeckPermutesComponents)
    (ν : Measure (unitAreaLocus A)) [IsProbabilityMeasure ν]
    (hνM : ν (closure (MulAction.orbit SL(2, ℝ) x₀))ᶜ = 0)
    (hU : ∀ s : ℝ, ν.map (fun y => SL2.uSL s • y) = ν)
    (hsys : ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ j : ℕ,
      ∫⁻ y, 𝔐.sysInv (3 / 2) y ∂(ν.map fun y => SL2.aSL (-(j : ℝ)) • y) ≤ C)
    (hheight : ∀ N ∈ 𝔐.excludedLoci x₀, ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ j : ℕ,
      ∫⁻ y, 𝔐.height hg hκ N y ∂(ν.map fun y => SL2.aSL (-(j : ℝ)) • y) ≤ C)
    (lab : unitAreaLocus A → Measure (unitAreaLocus A)) (hlab : IsLabelling ν lab) :
    ∀ᵐ z ∂ν, BackwardMoments.IsExceptional id μ (lab z) →
      ∀ s : ℝ, s ≠ 0 → ∀ w ∈ I.G.V.K, ∀ R : I.G.RelTransDomain w,
        (lab z).map (fun x => SL2.aSL s • R.map x) ≠ lab z := by
  have hdec := ErgodicDecompositionP.hasErgodicDecomposition_upperTriangular (A := A) hg hκ 𝔐
  have hgoodν := ae_good_of_heights hg hκ 𝔐 x₀ hsupp I.G hmb
    (BackwardMoments.lociCountable hg hκ 𝔐) ν hνM hheight
  have hcomplν := I.ae_complete_of_inputs hg hκ x₀ hμ herg hsupp hdec hdich huniq hlen FI O hrow
    ν hU hsys hheight hgoodν
  have hbind := eq_bind_of_isLabel ν hU lab hlab.2
  filter_upwards [I.ae_label_backward_generic_Cb FI hg hκ x₀ hμ herg hsupp hdich huniq hmb ν hνM
      hU hheight lab hlab, hlab.2, ae_ae_of_bind ν lab hlab.1 hbind hgoodν,
      ae_ae_of_bind ν lab hlab.1 hbind hcomplν] with z hgen hz hzg hzc hexc
  obtain ⟨hprob, herg', -⟩ := hz
  exact I.h73_of_inputs hdeck hμ herg (lab z) (map_uSL_of_ergodic (lab z)) hzg hzc hgen hexc

end StratumInputs

end Thm18
end RationalBilliards

namespace RationalBilliards
namespace Thm18

open Dynamics Moduli SectionToBox LabelMeas Centered Units2

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type*} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}

namespace StratumInputs

variable [hS : IsAbelianStratum g κ A] {𝔐 : SurfaceModel g κ A} {μ : Measure (unitAreaLocus A)}
  (I : StratumInputs 𝔐 μ)

/-- the frame of trivial coordinate data has a zero column (`e = 0`), so the sum (7.3) is not
direct -/
lemma trivData_not_full {dw dq : ℕ} (ιQ : Matrix (Fin I.G.V.dV) (Fin dq) ℝ) (p : I.G.Mt) :
    ¬ (I.trivData dw dq ιQ).Full p := by
  intro h
  apply h
  refine Matrix.det_eq_zero_of_row_eq_zero (Sum.inr (Sum.inl ())) fun j => ?_
  simp [Matrix.mul_apply, CoordData.Z, trivData, Function.swap]

/-- the centered measures of trivial coordinate data are the point mass at `0` everywhere -/
lemma trivData_zetaU {dw dq : ℕ} (ιQ : Matrix (Fin I.G.V.dV) (Fin dq) ℝ)
    (η : Measure (unitAreaLocus A)) (p : I.G.Mt) :
    (I.trivData dw dq ιQ).zetaU η p = Measure.dirac 0 :=
  (I.trivData dw dq ιQ).zetaU_of_not_mem η fun hp =>
    I.trivData_not_full ιQ p ((I.trivData dw dq ιQ).GoodU_one η hp).1

/-- the point mass at `0` is not in the scalar case (its ray is preserved by no translation) -/
lemma not_scalC_dirac {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]
    [MeasurableSpace Q] [BorelSpace Q] (p : I.G.Mt) :
    ¬ I.ScalC (fun _ => (Measure.dirac 0 : Measure (ℝ × Q))) p := by
  intro h
  have hv : ((1 : ℝ), (0 : Q)) ∈ lineal (rayStab (ℝ × Q) (Measure.dirac (0 : ℝ × Q))) := by
    have : ((1 : ℝ), (0 : Q)) ∈ Submodule.span ℝ {((1 : ℝ), (0 : Q))} :=
      Submodule.subset_span rfl
    unfold ScalC at h
    rw [h]
    exact this
  have h1 := mem_lineal.1 hv 1
  rw [one_smul] at h1
  obtain ⟨c, -, -, hc⟩ := mem_rayStab.1 h1
  have hc' : (Measure.dirac (0 : ℝ × Q)).map (fun x => ((1 : ℝ), (0 : Q)) + x) =
      c • Measure.dirac 0 := hc
  rw [Measure.map_dirac' (measurable_const_add _)] at hc'
  have h2 := congrArg (fun ρ : Measure (ℝ × Q) => ρ {((1 : ℝ), (0 : Q))}) hc'
  simp only [add_zero] at h2
  rw [Measure.dirac_apply_of_mem (mem_singleton _), _root_.smul_apply, smul_eq_mul,
    Measure.dirac_apply' _ (measurableSet_singleton _)] at h2
  have h0 : (0 : ℝ × Q) ∉ ({((1 : ℝ), (0 : Q))} : Set (ℝ × Q)) := by
    intro h
    have := congrArg Prod.fst (mem_singleton_iff.1 h)
    norm_num at this
  rw [indicator_of_notMem h0, mul_zero] at h2
  exact one_ne_zero h2

/-- **The scalar case fails for trivial coordinate data**, for a probability measure carried by
the good locus whose lifts lie on complete components. -/
lemma not_caseAt_scal_trivData {dw dq : ℕ} (ιQ : Matrix (Fin I.G.V.dV) (Fin dq) ℝ)
    (η : Measure (unitAreaLocus A)) [IsProbabilityMeasure η]
    (hgood : ∀ᵐ x ∂η, x ∈ I.G.good)
    (hcompl : ∀ᵐ x ∂η, ∀ p : I.G.Mt, I.G.pr p = x → I.G.comp p ∈ I.G.completeC) :
    ¬ I.CaseAt (I.ScalC ((I.trivData dw dq ιQ).zetaU η)) η := by
  intro hcase
  have h := I.ae_scal_sec (I.trivData dw dq ιQ) η hcase hgood hcompl
  have h' : ∀ᵐ x ∂η, False := h.mono fun x hx => by
    have e : (I.trivData dw dq ιQ).zetaU η = fun _ => Measure.dirac 0 :=
      funext fun p => I.trivData_zetaU ιQ η p
    rw [e] at hx
    exact I.not_scalC_dirac _ hx
  have := measure_univ (μ := η)
  rw [ae_iff] at h'
  simp at h'

variable {Kc : ℕ → Set (unitAreaLocus A)} {Γm Γp : ℕ → ℝ} {FI : FlatInputs I.G}

lemma Dpos_of_not {Fl : ∀ k, k ≤ I.G.V.N - 2 → Cover.FlatBundle FI 0 → Cover.FlatBundle.bSub FI k}
    {s ℓ : ℕ} {η : Measure (unitAreaLocus A)} (h : ¬ ∃ D, I.PosData FI Kc Γm Γp Fl s ℓ η D) :
    I.Dpos FI Kc Γm Γp Fl s ℓ η = I.trivData _ _ (I.ιQr η s) := by
  unfold Dpos
  simp only [h, ↓reduceDIte]

lemma Dneg_of_not {Fl : ∀ k, k ≤ I.G.V.N - 2 → Cover.FlatBundle FI 0 → Cover.FlatBundle.bSub FI k}
    {k : ℕ} {η : Measure (unitAreaLocus A)} (h : ¬ ∃ D, I.NegData FI Kc Γm Γp Fl k η D) :
    I.Dneg FI Kc Γm Γp Fl k η = I.trivData _ _ 0 := by
  unfold Dneg
  simp only [h, ↓reduceDIte]

/-- the stage link `LinkE` of the constructed positive data, wherever the scalar case holds: the
paper's data exist there (otherwise the data are trivial and the scalar case fails,
`not_caseAt_scal_trivData`), and `PosData` contains the link (`CoordProps`) -/
lemma linkE_Dpos_of_case
    (Fl : ∀ k, k ≤ I.G.V.N - 2 → Cover.FlatBundle FI 0 → Cover.FlatBundle.bSub FI k)
    (s ℓ : ℕ) (η : Measure (unitAreaLocus A)) [IsProbabilityMeasure η]
    (hgood : ∀ᵐ x ∂η, x ∈ I.G.good)
    (hcompl : ∀ᵐ x ∂η, ∀ p : I.G.Mt, I.G.pr p = x → I.G.comp p ∈ I.G.completeC)
    (hcase : I.CaseAt (I.ScalC ((I.Dpos FI Kc Γm Γp Fl s ℓ η).zetaU η)) η) :
    I.LinkE (I.Dpos FI Kc Γm Γp Fl s ℓ η) η (I.gEpos FI Fl (I.Gd57 FI Kc Γm Γp Fl) ℓ η) := by
  by_cases h : ∃ D, I.PosData FI Kc Γm Γp Fl s ℓ η D
  · exact (I.Dpos_spec FI Kc Γm Γp h).2.mono fun p hp => hp.2
  · rw [I.Dpos_of_not h] at hcase
    exact absurd hcase (I.not_caseAt_scal_trivData _ η hgood hcompl)

/-- the stage link of the constructed negative data, wherever the scalar case holds -/
lemma linkE_Dneg_of_case
    (Fl : ∀ k, k ≤ I.G.V.N - 2 → Cover.FlatBundle FI 0 → Cover.FlatBundle.bSub FI k)
    (k : ℕ) (η : Measure (unitAreaLocus A)) [IsProbabilityMeasure η]
    (hgood : ∀ᵐ x ∂η, x ∈ I.G.good)
    (hcompl : ∀ᵐ x ∂η, ∀ p : I.G.Mt, I.G.pr p = x → I.G.comp p ∈ I.G.completeC)
    (hcase : I.CaseAt (I.ScalC ((I.Dneg FI Kc Γm Γp Fl k η).zetaU η)) η) :
    I.LinkE (I.Dneg FI Kc Γm Γp Fl k η) η (I.gEneg FI Fl (I.Gd57 FI Kc Γm Γp Fl) k η) := by
  by_cases h : ∃ D, I.NegData FI Kc Γm Γp Fl k η D
  · exact (I.Dneg_spec FI Kc Γm Γp h).mono fun p hp => hp.2
  · rw [I.Dneg_of_not h] at hcase
    exact absurd hcase (I.not_caseAt_scal_trivData _ η hgood hcompl)

/-- deck equivariance up to the unit of the constructed positive data: from `hdeckθ` where the
paper's data exist, trivially (constant point mass) elsewhere -/
lemma ae_sameUnits_Dpos
    (Fl : ∀ k, k ≤ I.G.V.N - 2 → Cover.FlatBundle FI 0 → Cover.FlatBundle.bSub FI k)
    (s ℓ : ℕ) (η : Measure (unitAreaLocus A))
    (hdeckθ : (∃ D, I.PosData FI Kc Γm Γp Fl s ℓ η D) → ∀ γ : I.G.Γ,
      ∀ᵐ p ∂(I.G.lift η), p ∈ (I.Dpos FI Kc Γm Γp Fl s ℓ η).GsetU η →
      ∃ (r : ℝ≥0∞) (N₁ : Ew (s + ℓ) ≃ₗ[ℝ] Ew (s + ℓ))
        (N₂ : Tq (I.G.V.r - s) →ₗ[ℝ] Ew (s + ℓ)) (c : ℝ),
        r ≠ 0 ∧ r ≠ ∞ ∧ c ≠ 0 ∧ (I.Dpos FI Kc Γm Γp Fl s ℓ η).θc η (γ • p) =
          r • ((I.Dpos FI Kc Γm Γp Fl s ℓ η).θc η p).map
            (fun z => (N₁ z.1 + N₂ z.2, dilS c z.2)))
    (γ : I.G.Γ) : ∀ᵐ p ∂(I.G.lift η), SameUnits ((I.Dpos FI Kc Γm Γp Fl s ℓ η).zetaU η p)
      ((I.Dpos FI Kc Γm Γp Fl s ℓ η).zetaU η (γ • p)) := by
  by_cases h : ∃ D, I.PosData FI Kc Γm Γp Fl s ℓ η D
  · exact (I.Dpos FI Kc Γm Γp Fl s ℓ η).ae_sameUnits_deck η (hdeckθ h) γ
  · rw [I.Dpos_of_not h]
    refine ae_of_all _ fun p => ?_
    rw [I.trivData_zetaU, I.trivData_zetaU]
    exact SameUnits.refl _

/-- deck equivariance up to the unit of the constructed negative data -/
lemma ae_sameUnits_Dneg
    (Fl : ∀ k, k ≤ I.G.V.N - 2 → Cover.FlatBundle FI 0 → Cover.FlatBundle.bSub FI k)
    (k : ℕ) (η : Measure (unitAreaLocus A))
    (hdeckθ : (∃ D, I.NegData FI Kc Γm Γp Fl k η D) → ∀ γ : I.G.Γ,
      ∀ᵐ p ∂(I.G.lift η), p ∈ (I.Dneg FI Kc Γm Γp Fl k η).GsetU η →
      ∃ (r : ℝ≥0∞) (N₁ : Ew (I.dwn k) ≃ₗ[ℝ] Ew (I.dwn k)) (N₂ : Tq 0 →ₗ[ℝ] Ew (I.dwn k))
        (c : ℝ), r ≠ 0 ∧ r ≠ ∞ ∧ c ≠ 0 ∧ (I.Dneg FI Kc Γm Γp Fl k η).θc η (γ • p) =
          r • ((I.Dneg FI Kc Γm Γp Fl k η).θc η p).map
            (fun z => (N₁ z.1 + N₂ z.2, dilS c z.2)))
    (γ : I.G.Γ) : ∀ᵐ p ∂(I.G.lift η), SameUnits ((I.Dneg FI Kc Γm Γp Fl k η).zetaU η p)
      ((I.Dneg FI Kc Γm Γp Fl k η).zetaU η (γ • p)) := by
  by_cases h : ∃ D, I.NegData FI Kc Γm Γp Fl k η D
  · exact (I.Dneg FI Kc Γm Γp Fl k η).ae_sameUnits_deck η (hdeckθ h) γ
  · rw [I.Dneg_of_not h]
    refine ae_of_all _ fun p => ?_
    rw [I.trivData_zetaU, I.trivData_zetaU]
    exact SameUnits.refl _

end StratumInputs

variable [hS : IsAbelianStratum g κ A]

end Thm18
end RationalBilliards
