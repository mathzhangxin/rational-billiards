/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Statements.Sec05_Lemma58_Corollary59
import RationalBilliards.Statements.Sec04_Proposition44
import RationalBilliards.Sec07_Leaves.LabelsGeneric

/-!
# Corollary 4.5 for the points of a stratum

* `Setting.ae_backward_generic`: almost every point is backward generic, along the integers and
  along the real times (tex 1562–1564 with 1614–1616);
* `Setting.corollary_4_5_lift` (tex 1607–1613): **both assertions** of the corollary, for the labels
  of any `U`-invariant lift of `ν` to a cover;
* `Setting.corollary_4_5`: the case of the labels on the level cover itself.

No `sorry`, no axiom of its own.
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups BoundedContinuousFunction

namespace RationalBilliards
namespace Sat21

open Dynamics Moduli Sat19 Sec13 Thm18 Thm18.Cover Thm18.Cover.FlatBundle Top2Gen

namespace Setting

variable {g m : ℕ} {κ : Fin m → ℕ} (S : Setting g κ) {ν : Measure (unitAreaLocus S.P.A)}

/-- (D) `x` is **backward generic for `μ`**: its backward empirical measures converge weakly to `μ`,
along the integers, `N⁻¹ ∑_{j=1}^N φ(a_{-j} x) → μ(φ)`, and along the real times,
`T⁻¹ ∫_0^T φ(a_{-t} x) dt → μ(φ)`, for all bounded continuous `φ` -/
def BackwardGeneric (x : unitAreaLocus S.P.A) : Prop :=
  ∀ φ : unitAreaLocus S.P.A →ᵇ ℝ,
    Tendsto (fun N : ℕ => (N : ℝ)⁻¹ * ∑ j ∈ Finset.Icc 1 N, φ (SL2.aSL (-(j : ℝ)) • x)) atTop
      (𝓝 (∫ y, φ y ∂S.μ)) ∧
    Tendsto (fun T : ℝ => T⁻¹ * ∫ t in (0 : ℝ)..T, φ (SL2.aSL (-t) • x)) atTop
      (𝓝 (∫ y, φ y ∂S.μ))

/-- `ν`-almost every point is backward generic for `μ` (Proposition 4.4, last assertion, and its
form for continuous time) -/
theorem ae_backward_generic (h : S.Initial ν) : ∀ᵐ x ∂ν, S.BackwardGeneric x := by
  have := S.coverFacts
  have := S.isProb
  have := h.prob
  have hs : IsQuadraticConeScaling S.P.A := S.P.str.periodManifold.isQuadraticConeScaling
  have hlc : LocallyCompactSpace (unitAreaLocus S.P.A) :=
    (isClosed_unitAreaLocus S.P.A).isClosedEmbedding_subtypeVal.locallyCompactSpace
  obtain ⟨Cb, hCb, hL⟩ := h.exists_law
  -- the integers
  have h1 : ∀ᵐ x ∂ν, ∀ φ : unitAreaLocus S.P.A →ᵇ ℝ, Tendsto (fun N : ℕ => (N : ℝ)⁻¹ *
      ∑ j ∈ Finset.Icc 1 N, φ (SL2.aSL (-(j : ℝ)) • x)) atTop (𝓝 (∫ y, φ y ∂S.μ)) := by
    have h0 := (S.prop_4_4 Cb hCb).2 _ hL 0
    simp only [Nat.cast_zero, neg_zero, SL2.aSL_zero, one_smul, Measure.map_id'] at h0
    filter_upwards [ae_of_ae_map (measurable_τB S.FI).aemeasurable h0, h.ae_good] with x hx hxg φ
    have h2 := hx (φ.compContinuous ⟨_, continuous_proj S.FI 0⟩)
    have e : ∫ y, (φ.compContinuous ⟨_, continuous_proj S.FI 0⟩) y ∂S.μM = ∫ y, φ y ∂S.μ :=
      S.integral_comp_pr φ.continuous
    rw [e] at h2
    refine h2.congr fun N => ?_
    congr 1
    refine Finset.sum_congr rfl fun j _ => congrArg φ ?_
    change proj S.FI 0 (SL2.aSL (-(j : ℝ)) • τB S.FI x) = _
    rw [proj_smul, proj_τB S.FI hxg]
  -- the real times
  have h2 : ∀ᵐ x ∂ν, ∀ φ : unitAreaLocus S.P.A →ᵇ ℝ, Tendsto (fun T : ℝ =>
      (∫ t in (0 : ℝ)..T, φ (SL2.aSL (-t) • x)) / T) atTop (𝓝 (∫ y, φ y ∂S.μ)) := by
    let F : S.P.𝔐.excludedLoci S.x₀ → unitAreaLocus S.P.A → ℝ≥0∞ := fun a =>
      S.P.𝔐.height S.hg S.hκ a.1
    choose Cb hCb hH using fun a : S.P.𝔐.excludedLoci S.x₀ => h.height a.1 a.2
    have hadm := fun N => admissible_τB S.FI (fun a => a.1) F S.ht_reg ⟨∅, Or.inl rfl⟩ Cb ν
      h.uInv h.ae_good (fun j a => hH a j) N
    have hρU := map_τB_uSL S.FI ν h.uInv h.ae_good
    let : PseudoMetricSpace (unitAreaLocus S.P.A) :=
      TopologicalSpace.pseudoMetrizableSpacePseudoMetric _
    obtain ⟨V, hV, hVc⟩ := Top2Gen.exists_approx_relcompact (Z := unitAreaLocus S.P.A)
    have hρ : ∀ s : Finset ℕ, ∀ j : ℕ, ∀ᵐ ω ∂(ν.map (τB S.FI)), Tendsto (fun T : ℝ =>
        (∫ t in (0 : ℝ)..T, approxIndicator (V s) j (proj S.FI 0 (SL2.aSL (-t) • ω))) / T) atTop
        (𝓝 (∫ y, approxIndicator (V s) j y ∂S.μ)) := by
      intro s j
      obtain ⟨hint, hh, hunif⟩ := testFun_reg S.FI (continuous_approxIndicator (V s) j) (hVc s)
        (fun y hy => approxIndicator_of_notMem j fun h => hy (subset_closure h))
      exact ae_tendsto_backward_averages_real 0 S.FI S.hg S.hκ S.P.𝔐 S.x₀ S.hμ.affine
        S.hμ.ergodic S.hμ.support S.hdec S.hdich S.huniq F S.ht_reg ⟨∅, Or.inl rfl⟩
        (approxIndicator (V s) j) (continuous_approxIndicator (V s) j).measurable
        (abs_approxIndicator_le (V s) j) hint hh hunif Cb hCb (ν.map (τB S.FI)) hρU hadm
    have hνall := ae_of_ae_map (measurable_τB S.FI).aemeasurable
      (ae_all_iff.2 fun s => ae_all_iff.2 (hρ s))
    filter_upwards [hνall, h.ae_good] with x hx hxg f
    refine Top2Gen.tendsto_backward_of_approx hV S.μ x (fun s j => ?_) f
    refine (hx s j).congr fun T => ?_
    congr 1
    refine intervalIntegral.integral_congr fun t _ => ?_
    rw [proj_smul, proj_τB S.FI hxg]
  filter_upwards [h1, h2] with x hx hx' φ
  exact ⟨hx φ, (hx' φ).congr fun T => div_eq_inv_mul _ _⟩

/-- **Corollary 4.5 (Backward genericity of labels)** (tex 1607–1613), for the labels on a cover.

`ν` satisfies the hypotheses of Theorem 1.10.  `q : Z → H₁` is an equivariant continuous map from a
Polish space with a continuous action of `SL(2, ℝ)` (the finite cover of Section 2.4), `νl` a
`U`-invariant probability measure on `Z` over `ν` (the uniform lift), and `lab` its labels
(Definition 2.4): `lab z` is the `U`-ergodic probability measure for which `z` is generic in
positive time, for almost every `z`.  Then for `νl`-almost every `z`:

1. "almost every point of almost every label is backward generic downstairs": for `lab z`-almost
   every `w`, the point `q w` is backward generic for `μ`;
2. "Consequently the projected backward averages of almost every label converge to `μ` along all
   real times": `T⁻¹ ∫_0^T q_* (a_{-t})_* (lab z) dt → μ` weakly as `T → ∞`. -/
theorem corollary_4_5_lift (h : S.Initial ν) {Z : Type*} [TopologicalSpace Z] [PolishSpace Z]
    [MeasurableSpace Z] [BorelSpace Z] [MulAction SL(2, ℝ) Z] [ContinuousSMul SL(2, ℝ) Z]
    {q : Z → unitAreaLocus S.P.A} (hq : Continuous q)
    (hqe : ∀ (b : SL(2, ℝ)) (z : Z), q (b • z) = b • q z)
    {νl : Measure Z} [IsProbabilityMeasure νl] (hνl : νl.map q = ν)
    (hU : ∀ s : ℝ, νl.map (fun z => SL2.uSL s • z) = νl)
    {lab : Z → Measure Z} (hlab : IsLabelling νl lab) :
    ∀ᵐ z ∂νl, (∀ᵐ w ∂(lab z), S.BackwardGeneric (q w)) ∧
      ∀ φ : unitAreaLocus S.P.A →ᵇ ℝ, Tendsto (fun T : ℝ => T⁻¹ * ∫ t in (0 : ℝ)..T,
        ∫ y, φ y ∂(((lab z).map fun w => SL2.aSL (-t) • w).map q)) atTop
          (𝓝 (∫ y, φ y ∂S.μ)) := by
  have hbind : νl = νl.bind lab := by
    obtain ⟨lab', -, hlab', hb⟩ := Labels.exists_label νl hU
    have heq : lab =ᵐ[νl] lab' := by
      filter_upwards [hlab.2, hlab'] with z h1 h2
      have := h1.1
      have := h2.1
      exact BackwardMoments.IsPositiveGeneric.unique h1.2.2 h2.2.2
    rw [Measure.bind, Measure.map_congr heq]
    exact hb
  have hg := ae_of_ae_map hq.measurable.aemeasurable (hνl ▸ S.ae_backward_generic h)
  have hact : Measurable fun p : ℝ × Z => SL2.aSL p.1 • p.2 :=
    ((SL2.continuous_aSL.comp continuous_fst).smul continuous_snd).measurable
  filter_upwards [ae_ae_of_bind νl lab hlab.1 hbind hg, hlab.2] with z hz hzl
  refine ⟨hz, fun φ => ?_⟩
  have := hzl.1
  have h1 := tendsto_average_integral_real hact (lab z) (fun w => φ (q w))
    (φ.continuous.comp hq).measurable (b := ‖φ‖)
    (fun w => by rw [← Real.norm_eq_abs]; exact φ.norm_coe_le_norm _) (∫ y, φ y ∂S.μ)
    (hz.mono fun w hw => (hw φ).2.congr fun T => by
      rw [div_eq_inv_mul]
      congr 1
      exact intervalIntegral.integral_congr fun t _ => by simp only [hqe])
  refine h1.congr fun T => ?_
  rw [div_eq_inv_mul]
  congr 1
  refine intervalIntegral.integral_congr fun t _ => ?_
  have hm : Measurable fun w : Z => SL2.aSL (-t) • w := (continuous_const_smul _).measurable
  rw [Measure.map_map hq.measurable hm, integral_map (hq.measurable.comp hm).aemeasurable
    φ.continuous.aestronglyMeasurable]
  rfl

/-- **Corollary 4.5** (tex 1607–1613) for the labels of `ν` on the level cover: both assertions of
`corollary_4_5_lift` with `Z` the level cover and `q` the identity -/
theorem corollary_4_5 (h : S.Initial ν) {lab : unitAreaLocus S.P.A → Measure (unitAreaLocus S.P.A)}
    (hlab : IsLabelling ν lab) :
    ∀ᵐ z ∂ν, (∀ᵐ x ∂(lab z), S.BackwardGeneric x) ∧
      ∀ φ : unitAreaLocus S.P.A →ᵇ ℝ, Tendsto (fun T : ℝ => T⁻¹ * ∫ t in (0 : ℝ)..T,
        ∫ y, φ y ∂((lab z).map fun x => SL2.aSL (-t) • x)) atTop (𝓝 (∫ y, φ y ∂S.μ)) := by
  have := h.prob
  have := Labels.polishSpace_unitAreaLocus (g := g) (κ := κ) (A := S.P.A)
  filter_upwards [S.corollary_4_5_lift h (q := id) continuous_id (fun _ _ => rfl) (νl := ν)
    Measure.map_id h.uInv hlab] with z hz
  refine ⟨hz.1, fun φ => (hz.2 φ).congr fun T => ?_⟩
  congr 1
  exact intervalIntegral.integral_congr fun t _ => by simp only [Measure.map_id]

end Setting

end Sat21
end RationalBilliards
