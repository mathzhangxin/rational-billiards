/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Hodge.SmallRepresentative

/-!
# A holomorphic form of energy zero has zero periods

`Sat15.formPeriod_eq_zero_of_energy`.  Used in `Hodge/ShearBound.lean`: the Hodge norm, the energy
of
the harmonic representative, is a norm (tex 799–800).
-/

open MeasureTheory Set Filter Topology Metric Dynamics
open scoped ENNReal Manifold

namespace RationalBilliards
namespace Sat15

open TauCeti.RiemannSurface Sat13

section Local

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X]
  [MeasurableSpace X] [BorelSpace X]

/-- a holomorphic form of energy zero vanishes, in the preferred chart at each point -/
theorem coeff_eq_zero {η : OneForm X} {ν : Measure X} (h : IsEnergy η ν) (h0 : ν univ = 0) {x : X}
    (hx : OneForm.HolomorphicAt η x) : η.coeff (chartAt ℂ x) (chartAt ℂ x x) = 0 := by
  by_contra hne
  set c := chartAt ℂ x with hc
  have hcc : ContinuousAt (η.coeff c) (c x) := AnalyticAt.continuousAt hx
  have hpos : 0 < ‖η.coeff c (c x)‖ₑ ^ 2 := by
    rw [sq]; exact ENNReal.mul_pos (eNorm_ne_zero.2 hne) (eNorm_ne_zero.2 hne)
  obtain ⟨δ, hδ, hδ'⟩ := exists_between hpos
  have h1 : ∀ᶠ w in 𝓝 (c x), δ < ‖η.coeff c w‖ₑ ^ 2 ∧ w ∈ c.target := by
    have h2 : ContinuousAt (fun w => ‖η.coeff c w‖ₑ ^ 2) (c x) :=
      (ENNReal.continuous_pow 2).continuousAt.comp hcc.eNorm
    filter_upwards [h2.eventually (lt_mem_nhds hδ'),
      c.open_target.mem_nhds (c.map_source (mem_chart_source ℂ x))] with w a b
    exact ⟨a, b⟩
  obtain ⟨O, hO, hOo, hxO⟩ := _root_.mem_nhds_iff.1 h1
  have hOt : O ⊆ c.target := fun w hw => (hO hw).2
  have h3 : c.symm '' O ⊆ c.source := by
    rintro _ ⟨w, hw, rfl⟩; exact c.map_target (hOt hw)
  have h4 : c '' (c.symm '' O) = O := by
    rw [image_image]
    exact (image_congr fun w hw => c.right_inv (hOt hw)).trans (image_id' _)
  have h5 := h c (IsManifold.chart_mem_maximalAtlas x) _ h3
    (c.symm.isOpen_image_of_subset_source hOo hOt).measurableSet
  rw [h4, measure_mono_null (subset_univ _) h0] at h5
  have h6 : δ * volume O ≤ ∫⁻ w in O, ‖η.coeff c w‖ₑ ^ 2 := by
    rw [← setLIntegral_const]
    exact setLIntegral_mono' hOo.measurableSet fun w hw => (hO hw).1.le
  rw [← h5, nonpos_iff_eq_zero, mul_eq_zero] at h6
  exact h6.elim hδ.ne' (hOo.measure_pos volume ⟨_, hxO⟩).ne'

end Local

section Surface

open Sat11Top Sat12Com

variable {S₀ : Type} [TopologicalSpace S₀] [T2Space S₀] [CompactSpace S₀] [ConnectedSpace S₀]
  [bc : ChartedSpace ℂ S₀] [IsManifold 𝓘(ℝ, ℂ) ((⊤ : ℕ∞) : WithTop ℕ∞) S₀] {m : ℕ}
  {p₀ : Fin m → S₀} {κ : Fin m → ℕ}

/-- **a holomorphic form of energy zero has zero periods** -/
theorem formPeriod_eq_zero_of_energy {α : TranslationStructure S₀ p₀ κ}
    {ϑ : @OneForm S₀ _ α.complexCharts}
    (hϑ : ∀ x, @OneForm.HolomorphicAt S₀ _ α.complexCharts ϑ x) (h : energy α ϑ = 0)
    {i j : Fin m} {γ : ℝ → S₀} (hγ : IsRelPath p₀ κ i j γ) : formPeriod α ϑ γ = 0 := by
  rw [formPeriod_eq, intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
  refine setIntegral_eq_zero_of_forall_eq_zero fun t ht => ?_
  have hc := @IsManifold.chart_mem_maximalAtlas ℂ _ ℂ _ _ ℂ _ 𝓘(ℂ) 1 S₀ _ α.complexCharts
    α.isRiemannSurface (γ t)
  obtain ⟨w', -, hw⟩ := exists_vel_chart α hc
    ((hγ.contMDiffAt t ht).mdifferentiableAt one_ne_zero)
    (@mem_chart_source ℂ S₀ _ _ α.complexCharts (γ t))
  rw [hw ϑ, @coeff_eq_zero S₀ _ α.complexCharts α.isRiemannSurface (borel S₀)
    (@BorelSpace.mk S₀ _ (borel S₀) rfl) ϑ _ (energyMeas_spec α ϑ) h (γ t) (hϑ (γ t)), zero_mul]

end Surface

end Sat15
end RationalBilliards
