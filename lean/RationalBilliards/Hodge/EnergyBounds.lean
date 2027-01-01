/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Hodge.DisksFromCharts
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Bounds on one surface from the energy of its forms

The energy measure `(i/2) η ∧ η̄` and the flat area are in `Strata/FlatArea.lean`, below the class
of
strata.  Here:

* `energyLe_of_energy`: `EnergyLe` from the total energy;
* `flatArea_of_energy`: `FlatArea` from `energy α ω ≤ 1`: the flat area is the energy of `ω`.
-/

open MeasureTheory Set Filter Topology Metric Dynamics
open scoped ENNReal Manifold Real

namespace RationalBilliards
namespace Sat13

open TauCeti.RiemannSurface

/-! ## Translation surfaces -/

section Surface

open Sat11Top Sat12Com

variable {S₀ : Type} [TopologicalSpace S₀] [T2Space S₀] [CompactSpace S₀] [ConnectedSpace S₀]
  [bc : ChartedSpace ℂ S₀] [IsManifold 𝓘(ℝ, ℂ) ((⊤ : ℕ∞) : WithTop ℕ∞) S₀] {m : ℕ}
  {p₀ : Fin m → S₀} {κ : Fin m → ℕ}

/-- the energy in a chart disk is at most the total energy -/
theorem energyLe_of_energy {α : TranslationStructure S₀ p₀ κ} {η : @OneForm S₀ _ α.complexCharts}
    {E : ℝ} (h : energy α η ≤ ENNReal.ofReal (E ^ 2)) : EnergyLe α η E := fun c hc R hR => by
  have h1 := @IsEnergy.on_disk S₀ _ α.complexCharts (borel S₀) (@BorelSpace.mk S₀ _ (borel S₀) rfl)
    η _ (energyMeas_spec α η) c hc R hR
  rw [← h1]
  let _ := borel S₀
  exact (measure_mono (μ := energyMeas α η) (subset_univ _)).trans h

/-- **the flat area**: `FlatArea` when the energy of `ω`, the area of the surface, is at most one
(tex 1661–1671: the surface has area one) -/
theorem flatArea_of_energy {α : TranslationStructure S₀ p₀ κ} (h : energy α α.ω ≤ 1) {r : ℝ}
    (hr : 0 ≤ r) : FlatArea α r := by
  refine ⟨borel S₀, @BorelSpace.mk S₀ _ (borel S₀) rfl, energyMeas α α.ω, h, fun c hc hR hω => ?_⟩
  have h1 := @IsEnergy.on_disk S₀ _ α.complexCharts (borel S₀) (@BorelSpace.mk S₀ _ (borel S₀) rfl)
    α.ω _ (energyMeas_spec α α.ω) c hc r hR
  rw [h1]
  have h2 : ∫⁻ w in ball (0 : ℂ) r, ‖@OneForm.coeff S₀ _ α.complexCharts α.ω c w‖ₑ ^ 2 =
      ∫⁻ _w in ball (0 : ℂ) r, 1 :=
    setLIntegral_congr_fun measurableSet_ball fun w hw => by simp [hω w hw]
  rw [h2, setLIntegral_one, Complex.volume_ball]
  rw [mul_comm, ENNReal.ofReal_mul (sq_nonneg _), ENNReal.ofReal_pow hr]
  refine le_of_eq ?_
  congr 1
  exact ENNReal.ofReal_eq_coe_nnreal _

end Surface

end Sat13
end RationalBilliards
