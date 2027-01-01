/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec12_Closing.BackwardCriterion

/-!
# Theorem 1.1 for functions on the source of the orbit closure

`circle_limit` tests bounded continuous functions on the stratum. A function on the source of the
immersion of the orbit closure (tex 227–229) need not come from the stratum where branches cross.
`tendsto_of_isClosedMap`: weak convergence lifts along a continuous closed map that is injective
over almost every point of the limit. The theorem follows for the space `M̃/Γ` over the finite
level cover, which is a finite cover of the paper's `M`.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal MatrixGroups BoundedContinuousFunction

namespace RationalBilliards
namespace Sat8

/-- **Weak convergence lifts along a closed map that is injective over almost every point of the
limit.** -/
theorem tendsto_of_isClosedMap {N Y ι : Type*} [TopologicalSpace N] [MeasurableSpace N]
    [BorelSpace N] [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y] [HasOuterApproxClosed Y]
    {L : Filter ι} [L.IsCountablyGenerated] {j : N → Y} (hj : Continuous j) (hcl : IsClosedMap j)
    {m : ProbabilityMeasure N} {ms : ι → ProbabilityMeasure N}
    (hinj : ∀ᵐ y ∂((m : Measure N).map j), ∀ n n', j n = y → j n' = y → n = n')
    (h : Tendsto (fun i => (ms i).map j) L
      (𝓝 (m.map j))) : Tendsto ms L (𝓝 m) := by
  refine tendsto_of_forall_isClosed_limsup_le' fun F hF => ?_
  have hjF : IsClosed (j '' F) := hcl F hF
  have h1 := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto h hjF
  simp only [ProbabilityMeasure.toMeasure_map,
    Measure.map_apply hj.measurable hjF.measurableSet] at h1
  refine (limsup_le_limsup (Eventually.of_forall fun i =>
    measure_mono (subset_preimage_image j F)) (by isBoundedDefault) (by isBoundedDefault)).trans
      (h1.trans ?_)
  refine measure_mono_ae ?_
  filter_upwards [ae_of_ae_map hj.measurable.aemeasurable hinj] with n hn hnF
  obtain ⟨n', hn', he⟩ := hnF
  rwa [← hn n' n he rfl]

section Circle

variable {Y : Type*} [TopologicalSpace Y] [TopologicalSpace.PseudoMetrizableSpace Y]
  [MulAction SL(2, ℝ) Y] [ContinuousSMul SL(2, ℝ) Y]
  [MeasurableSpace Y] [BorelSpace Y]

/-- **The circle limit for functions on the source of a closed map** `j : N → Y` that is injective
over almost every point of the limit measure: `c t θ` is the lifted circle, `s` a Borel section. -/
theorem circle_limit_lift {N : Type*} [TopologicalSpace N] [MeasurableSpace N] [BorelSpace N]
    {j : N → Y} (hj : Continuous j) (hcl : IsClosedMap j) {x₀ : Y} {μ : ProbabilityMeasure Y}
    (c : ℝ → ℝ → N) (hc : ∀ t, Continuous (c t))
    (hjc : ∀ t θ, j (c t θ) = (SL2.aSL t * SL2.rSL θ) • x₀)
    (s : Y → N) (hs : Measurable s) (hjs : ∀ᵐ y ∂(μ : Measure Y), j (s y) = y)
    (hinj : ∀ᵐ y ∂(μ : Measure Y), ∀ n n', j n = y → j n' = y → n = n')
    (h : Tendsto (fun t : ℝ => circleProb t x₀) atTop (𝓝 μ)) (φ : N →ᵇ ℝ) :
    Tendsto (fun t : ℝ => (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..2 * Real.pi, φ (c t θ)) atTop
      (𝓝 (∫ y, φ (s y) ∂(μ : Measure Y))) := by
  let U : Measure ℝ := (ENNReal.ofReal (2 * Real.pi))⁻¹ •
    (volume.restrict (Ioc 0 (2 * Real.pi)))
  have hU : IsProbabilityMeasure U := by
    constructor
    simp only [U, smul_apply, Measure.restrict_apply MeasurableSet.univ, univ_inter,
      Real.volume_Ioc, sub_zero, smul_eq_mul]
    exact ENNReal.inv_mul_cancel (by simpa using Real.pi_pos) ENNReal.ofReal_ne_top
  let Up : ProbabilityMeasure ℝ := ⟨U, hU⟩
  let ms : ℝ → ProbabilityMeasure N := fun t => Up.map (c t)
  let m : ProbabilityMeasure N := μ.map s
  have hmj : (m : Measure N).map j = μ := by
    show ((μ : Measure Y).map s).map j = μ
    rw [Measure.map_map hj.measurable hs]
    conv_rhs => rw [← Measure.map_id (μ := (μ : Measure Y))]
    exact Measure.map_congr hjs
  have hms : ∀ t, (ms t).map j = circleProb t x₀ := fun t => by
    refine Subtype.ext ?_
    show (U.map (c t)).map j = circleMeasure t x₀
    rw [Measure.map_map hj.measurable (hc t).measurable, circleMeasure, Measure.map_smul]
    · congr 2
      ext θ
      exact hjc t θ
    · exact (hj.comp (hc t)).measurable.aemeasurable
  have h1 : Tendsto ms atTop (𝓝 m) := by
    refine tendsto_of_isClosedMap hj hcl (by rw [hmj]; exact hinj) ?_
    have h2 : m.map j = μ := Subtype.ext hmj
    rw [h2]
    simpa only [hms] using h
  have h2 := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 h1 φ
  have h3 : ∫ n, φ n ∂(m : Measure N) = ∫ y, φ (s y) ∂(μ : Measure Y) :=
    integral_map hs.aemeasurable φ.continuous.aestronglyMeasurable
  have h4 : ∀ t, ∫ n, φ n ∂(ms t : Measure N) =
      (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..2 * Real.pi, φ (c t θ) := fun t => by
    show ∫ n, φ n ∂(U.map (c t)) = _
    rw [integral_map (hc t).measurable.aemeasurable φ.continuous.aestronglyMeasurable,
      integral_smul_measure, intervalIntegral.integral_of_le (by positivity), ENNReal.toReal_inv,
      ENNReal.toReal_ofReal (by positivity), smul_eq_mul]
  rw [h3] at h2
  simpa only [h4] using h2

end Circle

open Dynamics Moduli Thm18 CoverProper

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)}

/-- the immersion `M̃/Γ → M` is a closed map when it is proper -/
theorem isClosedMap_prQ (G : Cover (g := g) (κ := κ) μ) (hG : Sat7.ProperMod G) :
    IsClosedMap (prQ G) := by
  have h1 : OrbitProper G := orbitProper_of_properModDeck G hG
  exact (isProperMap_iff_isCompact_preimage.2 ⟨continuous_prQ G, fun K hK => h1 K hK⟩).isClosedMap

/-- **Theorem 1.1 on `M̃/Γ`, a finite cover of the source of the orbit closure** (tex 231–238): for every bounded continuous
function `φ` on `M̃/Γ` the circle averages of `φ` through a lift `p₀` of `x₀` converge to the
integral of `φ` against the affine measure, read on `M̃/Γ` through the Borel section of the cover
(over almost every point the fibre of `M̃/Γ → M` is one point, so the section does not matter). -/
theorem circle_limit_intrinsic (G : Cover (g := g) (κ := κ) μ) (hG : Sat7.ProperMod G)
    [hμ : IsProbabilityMeasure μ] (p₀ : G.Mt)
    (h : Tendsto (fun t : ℝ => circleProb t (G.pr p₀)) atTop
      (𝓝 (⟨μ, hμ⟩ : ProbabilityMeasure (unitAreaLocus A))))
    (φ : OrbitSp G →ᵇ ℝ) :
    Tendsto (fun t : ℝ => (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..2 * Real.pi,
        φ (Quotient.mk _ ((SL2.aSL t * SL2.rSL θ) • p₀)))
      atTop (𝓝 (∫ x, φ (Quotient.mk _ (G.sec x)) ∂μ)) := by
  letI : MeasurableSpace (OrbitSp G) := borel _
  haveI : BorelSpace (OrbitSp G) := ⟨rfl⟩
  have hmk : Continuous (Quotient.mk (MulAction.orbitRel G.Γ G.Mt)) := continuous_quotient_mk'
  refine circle_limit_lift (μ := ⟨μ, hμ⟩) (continuous_prQ G) (isClosedMap_prQ G hG)
    (fun t θ => Quotient.mk _ ((SL2.aSL t * SL2.rSL θ) • p₀)) (fun t => ?_) (fun t θ => ?_)
    (fun x => Quotient.mk _ (G.sec x)) (hmk.measurable.comp G.sec_meas) ?_ ?_ h φ
  · exact hmk.comp (G.act_cont.comp
      ((continuous_const.mul SL2.continuous_rSL).prodMk continuous_const))
  · exact G.pr_smul _ _
  · filter_upwards [Measure.support_mem_ae (μ := μ)] with x hx
    exact G.pr_sec x hx
  · filter_upwards [G.ae_single] with x hx n n'
    induction n using Quotient.inductionOn with
    | h p =>
      induction n' using Quotient.inductionOn with
      | h p' =>
        intro h1 h2
        obtain ⟨γ, hγ⟩ := hx p p' h1 h2
        exact Quotient.sound (MulAction.orbitRel_apply.2 ⟨γ⁻¹, by
          show γ⁻¹ • p' = p
          rw [← hγ, inv_smul_smul]⟩)

/-- **Theorem 1.1 on `M̃/Γ`, a finite cover of the source of the orbit closure, from the inputs of
Theorem 1.10** (a reduction, like `theorem_1_1_X38`): `G` is any marked cover of the orbit closure
that is proper modulo its deck group. -/
theorem theorem_1_1_intrinsic_X38 (hg : 2 ≤ g) (hκ : ∀ i, 1 ≤ κ i)
    (hμ : IsAffineInvariantMeasure (abelianPeriodDim g m) A μ)
    (herg : ErgodicSMul SL(2, ℝ) (unitAreaLocus A) μ) (G : Cover (g := g) (κ := κ) μ)
    (hG : Sat7.ProperMod G) (p₀ : G.Mt)
    (hsupp : μ.support = closure (MulAction.orbit SL(2, ℝ) (G.pr p₀)))
    (H : Thm11.Inputs38X hg hκ (G.pr p₀) μ) (φ : OrbitSp G →ᵇ ℝ) :
    Tendsto (fun t : ℝ => (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..2 * Real.pi,
        φ (Quotient.mk _ ((SL2.aSL t * SL2.rSL θ) • p₀)))
      atTop (𝓝 (∫ x, φ (Quotient.mk _ (G.sec x)) ∂μ)) :=
  circle_limit_intrinsic (hμ := hμ.isProbabilityMeasure) G hG p₀
    (theorem_1_1_weak_X38 hg hκ (G.pr p₀) μ hμ herg hsupp H) φ

end Sat8
end RationalBilliards
