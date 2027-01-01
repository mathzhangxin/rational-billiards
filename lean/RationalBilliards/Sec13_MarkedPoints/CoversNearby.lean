/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec13_MarkedPoints.QuotientMapCharts
import RationalBilliards.Sec13_MarkedPoints.TripleCoverArea

/-!
# The triple covers of the surfaces near a given one

Paper v14, tex 5095–5102, 5177–5185.  If the surface `z₀` is a cyclic triple cover of `y₀`, then the
surfaces near `y₀` have cyclic triple covers near `z₀`, in the same level cover of the stratum
upstairs: in period charts the cover is the inverse of the linear isomorphism of Lemma 13.2 (i).

* **`exists_covers_near`**, and `exists_covers_near_unit` for surfaces of area one.
-/

open Set Filter Topology Metric MeasureTheory Dynamics
open scoped ENNReal Manifold MatrixGroups

namespace RationalBilliards
namespace Sec13

open Sat11Top Sat12Com Cx Sat13 Moduli

set_option linter.unusedSectionVars false

variable {g m : ℕ} {κ : Fin m → ℕ}
  {X : Type} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X] [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ} [hS : IsAbelianStratum g κ A]
  {X' : Type} [TopologicalSpace X'] [T2Space X'] [LocallyCompactSpace X']
  [SecondCountableTopology X'] [MeasurableSpace X'] [BorelSpace X']
  [ChartedSpace (PeriodSpace (abelianPeriodDim (upGenus g m) m)) X']
  [MulAction SL(2, ℝ) X'] [MulAction {r : ℝ // 0 < r} X'] {A' : X' → ℝ}
  [hS' : IsAbelianStratum (upGenus g m) (upOrder κ) A']
  {𝔐 : SurfaceModel g κ A} {𝔐' : SurfaceModel (upGenus g m) (upOrder κ) A'}

/-- **the surfaces near a surface with a cyclic triple cover `z₀` have cyclic triple covers in the
same level cover** -/
theorem exists_covers_near {z₀ : X'} {y₀ : X} (hcov : CovX 𝔐 𝔐' z₀ y₀) :
    ∀ᶠ w in 𝓝 y₀, ∃ z, CovX 𝔐 𝔐' z w := by
  obtain ⟨C', -⟩ := exists_pCh 𝔐' (chart_mem_atlas (PeriodSpace (abelianPeriodDim (upGenus g m) m))
    z₀) (mem_chart_source (PeriodSpace (abelianPeriodDim (upGenus g m) m)) z₀)
  obtain ⟨C, -⟩ := exists_pCh 𝔐 (chart_mem_atlas (PeriodSpace (abelianPeriodDim g m)) y₀)
    (mem_chart_source (PeriodSpace (abelianPeriodDim g m)) y₀)
  obtain ⟨S, T, hTS, hE₀, -, h2⟩ := quot_chart hcov C' C
  have hTS' : ∀ v, cx T (cx S v) = v := fun v => by rw [cx_comp, hTS, cx_id]
  let ζ : X → X' := fun w => C'.Z (cx S (C.E w) - C'.E z₀)
  have hv : Tendsto (fun w => cx S (C.E w) - C'.E z₀) (𝓝 y₀) (𝓝 0) := by
    have := (((cx_cont S).continuousAt.tendsto).comp (C.E_cont C.mem)).sub_const (C'.E z₀)
    rwa [← hE₀, sub_self] at this
  have hζ : Tendsto ζ (𝓝 y₀) (𝓝 z₀) := by
    have h4 := (C'.Z_near.self_of_nhds.1.tendsto).comp hv
    rwa [C'.Z_zero] at h4
  filter_upwards [hv.eventually C'.Z_near, hζ.eventually h2, C.Z_E] with w a1 a2 a3
  have hE : C'.E (ζ w) = cx S (C.E w) := a1.2.2.trans (add_sub_cancel _ _)
  obtain ⟨b1, -⟩ := a2 (by rw [hE, hTS'])
  rw [hE, hTS', a3] at b1
  exact ⟨ζ w, b1⟩

/-- the same for surfaces of area one -/
theorem exists_covers_near_unit {z₀ : unitAreaLocus A'} {y₀ : unitAreaLocus A}
    (hcov : Covers 𝔐 𝔐' z₀ y₀) : ∀ᶠ w in 𝓝 y₀, ∃ z : unitAreaLocus A', Covers 𝔐 𝔐' z w := by
  filter_upwards [(continuous_subtypeVal.tendsto y₀).eventually (exists_covers_near hcov)]
    with w ⟨z, π, τ, h⟩
  have h1 := h.flatArea_eq
  rw [flatArea_eq, flatArea_eq, show A (w : X) = 1 from w.2, ENNReal.ofReal_one,
    ENNReal.ofReal_eq_one] at h1
  exact ⟨⟨z, h1⟩, π, τ, h⟩

end Sec13
end RationalBilliards
