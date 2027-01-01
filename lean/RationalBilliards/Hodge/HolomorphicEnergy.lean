/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Hodge.EnergyZero
import RationalBilliards.Hodge.DirichletAffine

/-!
# The energy of a holomorphic form is finite, and an exact harmonic form is zero

Paper, tex 1645–1646: "the harmonic representative of a class" is unique.  On a compact surface
with a translation structure `α`:

* `energy_ne_top`: the energy `(i/2) ∫ ϑ ∧ ϑ̄` of a holomorphic form is finite;
* **`energy_eq_zero_of_periods`**: if the real part of `ϑ` has the period zero on every relative
  path from one zero to itself, then `ϑ` has energy zero (Dirichlet's principle,
  `Sat17.dirichlet`, for the identity map and the form zero);
* `formPeriod_eq_zero_of_periods`: then all periods of `ϑ` vanish.
-/

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal Manifold MatrixGroups

namespace RationalBilliards
namespace Sat18Com

open Dynamics Moduli TauCeti.RiemannSurface Sat11Top Sat12Com Sat13 Sat17

section General

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X]
  [MeasurableSpace X] [BorelSpace X] {η : OneForm X} {ν : Measure X}

omit [IsManifold 𝓘(ℂ) 1 X] [MeasurableSpace X] [BorelSpace X] in
lemma rat_zero_smul (ϑ η : OneForm X) (x : X) : rat ((0 : ℂ) • ϑ) η x = 0 := by
  unfold rat
  rw [OneForm.coeff_const_smul]
  simp

/-- a holomorphic form has finite energy near every point -/
lemma finiteAt_of_isEnergy (hη : ∀ x, η.HolomorphicAt x) (h : IsEnergy η ν) (x : X) :
    ν.FiniteAtFilter (𝓝 x) := by
  set c := chartAt ℂ x with hcd
  have hc := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ)) (n := 1) x
  have hs := mem_chart_source ℂ x
  have hct := c.map_source hs
  obtain ⟨r, hr, hb⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (c.open_target.mem_nhds hct)
  obtain ⟨M, hM⟩ := (isCompact_closedBall (c x) r).exists_bound_of_continuousOn
    ((continuousOn_coeff hη hc).continuousOn.mono hb)
  have hbt : ball (c x) r ⊆ c.target := ball_subset_closedBall.trans hb
  refine ⟨c.symm '' ball (c x) r, ?_, ?_⟩
  · refine (c.symm.isOpen_image_of_subset_source isOpen_ball hbt).mem_nhds ?_
    exact ⟨c x, mem_ball_self hr, c.left_inv hs⟩
  · have h1 : c.symm '' ball (c x) r ⊆ c.source := by
      rintro _ ⟨w, hw, rfl⟩; exact c.map_target (hbt hw)
    have h2 : c '' (c.symm '' ball (c x) r) = ball (c x) r := by
      rw [image_image]
      refine (image_congr fun w hw => c.right_inv (hbt hw)).trans (image_id' _)
    rw [h c hc _ h1 (c.symm.isOpen_image_of_subset_source isOpen_ball hbt).measurableSet, h2]
    calc ∫⁻ w in ball (c x) r, ‖η.coeff c w‖ₑ ^ 2
        ≤ ∫⁻ _ in ball (c x) r, (ENNReal.ofReal M) ^ 2 := by
          refine setLIntegral_mono' measurableSet_ball fun w hw => ?_
          gcongr
          rw [← ofReal_norm]
          exact ENNReal.ofReal_le_ofReal (hM w (ball_subset_closedBall hw))
      _ < ⊤ := by
          rw [setLIntegral_const]
          exact ENNReal.mul_lt_top (by finiteness) measure_ball_lt_top

/-- **the energy of a holomorphic form on a compact surface is finite** -/
theorem isEnergy_lt_top [CompactSpace X] (hη : ∀ x, η.HolomorphicAt x) (h : IsEnergy η ν) :
    ν univ < ⊤ :=
  isCompact_univ.measure_lt_top_of_nhdsWithin fun x _ =>
    (finiteAt_of_isEnergy hη h x).filter_mono nhdsWithin_le_nhds

end General

variable {S₀ : Type} [TopologicalSpace S₀] [T2Space S₀] [CompactSpace S₀] [ConnectedSpace S₀]
  [bc : ChartedSpace ℂ S₀] [IsManifold 𝓘(ℝ, ℂ) ((⊤ : ℕ∞) : WithTop ℕ∞) S₀] {m : ℕ}
  {p₀ : Fin m → S₀} {κ : Fin m → ℕ}

/-- **the energy of a holomorphic form is finite** -/
theorem energy_ne_top (α : TranslationStructure S₀ p₀ κ) {ϑ : @OneForm S₀ _ α.complexCharts}
    (hϑ : ∀ x, @OneForm.HolomorphicAt S₀ _ α.complexCharts ϑ x) : energy α ϑ ≠ ⊤ :=
  (@isEnergy_lt_top S₀ _ α.complexCharts α.isRiemannSurface (borel S₀)
    (@BorelSpace.mk S₀ _ (borel S₀) rfl) ϑ _ _ hϑ (energyMeas_spec α ϑ)).ne

/-- **An exact harmonic form is zero** (the Hodge theorem, uniqueness; tex 1645–1646) -/
theorem energy_eq_zero_of_periods (α : TranslationStructure S₀ p₀ κ)
    {ϑ : @OneForm S₀ _ α.complexCharts}
    (hϑ : ∀ x, @OneForm.HolomorphicAt S₀ _ α.complexCharts ϑ x) (i : Fin m)
    (hper : ∀ γ, IsRelPath p₀ κ i i γ → (formPeriod α ϑ γ).re = 0) : energy α ϑ = 0 := by
  have h0 : ∀ x, @OneForm.HolomorphicAt S₀ _ α.complexCharts ((0 : ℂ) • ϑ) x := fun x =>
    @OneForm.HolomorphicAt.const_smul S₀ _ α.complexCharts _ _ (hϑ x) _
  have hφ : IsAffineHomeo α α (1 : SL(2, ℝ)).val (Homeomorph.refl S₀) := IsAffineHomeo.refl α
  have hp0 : ∀ γ, formPeriod α ((0 : ℂ) • ϑ) γ = 0 := fun γ => by
    have : formPeriod α ((0 : ℂ) • ϑ) γ = (0 : ℂ) * formPeriod α ϑ γ := by
      unfold formPeriod
      rw [← intervalIntegral.integral_const_mul]
      rfl
    rw [this, zero_mul]
  obtain ⟨-, -, h1, h2⟩ := dirichlet (B := 1) hφ
    (ϑ := ((0 : ℂ) • ϑ : @OneForm S₀ _ α.complexCharts)) (ϑ' := ϑ) h0 hϑ i (fun γ hγ => by rw [hp0, hper γ hγ]; simp) (energyMeas_spec α α.ω)
    (energy_ne_top α h0) (energy_ne_top α hϑ)
  have h3 : ∀ x : Cx α, ratφ (β := α) (Homeomorph.refl S₀)
      ((0 : ℂ) • ϑ : @OneForm S₀ _ α.complexCharts) x = 0 := fun x => by
    exact rat_zero_smul _ _ _
  have h4 : ∀ x : Cx α, ‖tw (1 : SL(2, ℝ)).val (ratφ (β := α) (Homeomorph.refl S₀)
      ((0 : ℂ) • ϑ : @OneForm S₀ _ α.complexCharts) x)‖ ^ 2 = 0 := fun x => by
    rw [h3 x]; simp [tw]
  refine le_antisymm (h2.trans (le_of_eq ?_)) zero_le
  refine (congrArg ENNReal.ofReal ?_).trans ENNReal.ofReal_zero
  exact integral_eq_zero_of_ae (Eventually.of_forall h4)

/-- all periods of an exact harmonic form vanish -/
theorem formPeriod_eq_zero_of_periods (α : TranslationStructure S₀ p₀ κ)
    {ϑ : @OneForm S₀ _ α.complexCharts}
    (hϑ : ∀ x, @OneForm.HolomorphicAt S₀ _ α.complexCharts ϑ x) (i : Fin m)
    (hper : ∀ γ, IsRelPath p₀ κ i i γ → (formPeriod α ϑ γ).re = 0) {j l : Fin m} {γ : ℝ → S₀}
    (hγ : IsRelPath p₀ κ j l γ) : formPeriod α ϑ γ = 0 :=
  Sat15.formPeriod_eq_zero_of_energy hϑ (energy_eq_zero_of_periods α hϑ i hper) hγ

end Sat18Com
end RationalBilliards
