/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec14_Billiards.Continuity
import RationalBilliards.Sec13_MarkedPoints.RelativePeriods

/-!
# The periods of all arcs are linear in a period chart

Tex 758–760: "In a marked chart, a surface is determined by its period class in `H¹(S, Σ; ℂ)`".

`periodsLinear`: **`PeriodsLinear 𝔐` holds for every surface model**: in a chart with the paths
`γ_j` of the class of strata there are closed forms `θ_j` with real periods, dual to the `γ_j`
(`Sec13.exists_dual`), and a closed form with zero integrals along the `γ_j` has zero relative
periods (`Sec13.dep`).  So `∫_δ ω = Σ_j (∫_δ θ_j) ∫_{γ_j} ω` for every arc `δ` and every structure.
-/

open Set Filter Topology Metric Dynamics
open scoped Manifold MatrixGroups

namespace RationalBilliards
namespace Sat18Cnt

open Moduli Sec13

variable {g m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X] [MulAction SL(2, ℝ) X]
  [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ} [hS : IsAbelianStratum g κ A]

/-- **the periods of all arcs are real-linear combinations of the periods of a chart** -/
theorem periodsLinear (𝔐 : SurfaceModel g κ A) : PeriodsLinear 𝔐 := by
  classical
  intro e he U β γ hU ⟨x₀, hx₀⟩ hUe hfam hβ hγ hper δ hδ
  let C : PCh 𝔐 x₀ :=
    { e := e, he := he, U := U
      β := fun y => if h : y ∈ U then β ⟨y, h⟩ else 𝔐.α y
      γ := γ, isOpen := hU, mem := hx₀, sub := hUe
      fam := by
        have : (fun y : U => if h : (y : X) ∈ U then β ⟨y, h⟩ else 𝔐.α y) = β :=
          funext fun y => by simp only [y.2, ↓reduceDIte]
        rw [this]; exact hfam
      eqv := fun y hy => by simp only [hy, ↓reduceDIte]; exact hβ ⟨y, hy⟩
      adm := fun j => ⟨(hγ j).smooth, (hγ j).left, (hγ j).right⟩
      per := fun y hy j => by simp only [hy, ↓reduceDIte]; exact hper ⟨y, hy⟩ j }
  have hδ' : Adm 𝔐.p₀ δ := ⟨hδ.smooth, hδ.left, hδ.right⟩
  obtain ⟨θ, hθ, hdual, hre⟩ := exists_dual C
  refine ⟨fun j => (fP (θ j) δ).re, fun y => ?_⟩
  obtain ⟨ξ, hξ, hξP⟩ := exists_cut 𝔐.spec.1 (isCl_cv (β y))
  -- the combination of the dual forms with the same integrals along the paths of the chart
  have hsum : ∀ (s : Finset (Fin (abelianPeriodDim g m))) (w : Fin (abelianPeriodDim g m) → ℂ),
      ∑ j ∈ s, w j • θ j ∈ VF 𝔐.p₀ ∧ ∀ δ, Adm 𝔐.p₀ δ →
        fP (∑ j ∈ s, w j • θ j) δ = ∑ j ∈ s, w j * fP (θ j) δ := by
    intro s w
    induction s using Finset.induction_on with
    | empty => exact ⟨by simp, fun δ _ => by simp [fP_zero]⟩
    | insert a s ha ih =>
      refine ⟨Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (hθ j), fun δ hδ => ?_⟩
      rw [Finset.sum_insert ha, Finset.sum_insert ha,
        fP_add (Submodule.smul_mem _ _ (hθ a)).1 ih.1.1 hδ.1, fP_smul, ih.2 δ hδ]
  obtain ⟨h1, h2⟩ := hsum Finset.univ fun j => (β y).pathPeriod (γ j)
  have h3 := dep_eq C hξ h1 (fun j => by
    rw [hξP _ (C.adm j), fP_cv, h2 _ (C.adm j)]
    simp only [hdual]
    simp [C]) hδ'
  rw [hξP _ hδ', fP_cv, h2 _ hδ'] at h3
  rw [h3]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h4 : ((fP (θ j) δ).re : ℂ) = fP (θ j) δ := by
    apply Complex.ext
    · simp
    · simp [hre j δ hδ']
  rw [h4, mul_comm]

end Sat18Cnt
end RationalBilliards
