/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.MarkedCover.IntegralPeriodMaps

/-!
# Check: the charts determine the actions on a stratum

Paper v14, tex 219–222, 762–776.  No theorem of the project depends on this file.

A stratum is given in the project as a space with period charts, an action of `SL(2, ℝ)`, an action
of the scalings and an area function, with the clauses of the class `IsIntegralPeriodManifold` of
PaperLib.  In a chart the action of `SL(2, ℝ)` is asked to be linear only for matrices near the
identity.  Here:

* **`action_unique`**: two actions of `SL(2, ℝ)` with the clauses of the class for the same charts
  are equal;
* `scaling_unique`: the same for the two actions of the scalings.

So there is no other action that satisfies the clauses, and a theorem about "the" action is about
the action of the paper.  Both follow from `eq_of_local`: two continuous actions of a connected
group that agree near the identity at every point are equal.

No `sorry`, no axiom.
-/

open Set Filter Topology Dynamics Function
open scoped MatrixGroups

namespace RationalBilliards
namespace Chk

/-- two continuous actions of a connected group on a Hausdorff space that agree, at every point, for
the elements near `1` are equal -/
theorem eq_of_local {G X : Type*} [Group G] [TopologicalSpace G] [ContinuousMul G]
    [PreconnectedSpace G] [TopologicalSpace X] [T2Space X] (i j : MulAction G X)
    (ci : ∀ x, Continuous fun g => i.smul g x) (cj : ∀ x, Continuous fun g => j.smul g x)
    (h : ∀ y, ∀ᶠ g in 𝓝 (1 : G), i.smul g y = j.smul g y) : i = j := by
  have key : ∀ x : X, {g : G | i.smul g x = j.smul g x} = univ := by
    intro x
    refine IsClopen.eq_univ ⟨isClosed_eq (ci x) (cj x), ?_⟩
      ⟨1, (i.one_smul x).trans (j.one_smul x).symm⟩
    rw [isOpen_iff_mem_nhds]
    intro g₀ hg
    have hg' : i.smul g₀ x = j.smul g₀ x := hg
    have ht : Tendsto (fun g : G => g * g₀⁻¹) (𝓝 g₀) (𝓝 1) := by
      simpa using (continuous_mul_const g₀⁻¹).tendsto g₀
    filter_upwards [ht.eventually (h (i.smul g₀ x))] with g b
    have c1 : i.smul (g * g₀⁻¹) (i.smul g₀ x) = i.smul g x := by
      have := i.mul_smul (g * g₀⁻¹) g₀ x
      rw [inv_mul_cancel_right] at this; exact this.symm
    have c2 : j.smul (g * g₀⁻¹) (i.smul g₀ x) = j.smul g x := by
      have := j.mul_smul (g * g₀⁻¹) g₀ x
      rw [inv_mul_cancel_right] at this
      rw [hg']; exact this.symm
    exact (c1.symm.trans b).trans c2
  refine MulAction.ext ?_
  funext g x
  exact (key x).ge (mem_univ g)

/-- **the action of `SL(2, ℝ)` is determined by the charts**: two actions that satisfy the clauses
of the class on the same charted space are equal (also if the area functions and the actions of the
scalings differ) -/
theorem action_unique {d : ℕ} {X : Type*} [TopologicalSpace X] [T2Space X]
    [ChartedSpace (PeriodSpace d) X] (i j : MulAction SL(2, ℝ) X)
    (r r' : MulAction {r : ℝ // 0 < r} X) {A A' : X → ℝ}
    (hi : @IsIntegralPeriodManifold d X _ _ i r A)
    (hj : @IsIntegralPeriodManifold d X _ _ j r' A') : i = j := by
  have : ConnectedSpace SL(2, ℝ) := Sat19Com.connectedSpace_sl2
  have ci := @IsIntegralPeriodManifold.continuousSMul_sl2 d X _ _ i r A hi
  have cj := @IsIntegralPeriodManifold.continuousSMul_sl2 d X _ _ j r' A' hj
  refine eq_of_local i j
    (fun x => (@ContinuousSMul.continuous_smul _ _ i.toSMul _ _ ci).comp (Continuous.prodMk_left x))
    (fun x => (@ContinuousSMul.continuous_smul _ _ j.toSMul _ _ cj).comp (Continuous.prodMk_left x))
    fun y => ?_
  let e := chartAt (PeriodSpace d) y
  have he := chart_mem_atlas (PeriodSpace d) y
  have hy := mem_chart_source (PeriodSpace d) y
  filter_upwards [@IsIntegralPeriodManifold.local_sl2_linear d X _ _ i r A hi e he y hy,
    @IsIntegralPeriodManifold.local_sl2_linear d X _ _ j r' A' hj e he y hy] with g a1 a2
  exact e.injOn a1.1 a2.1 (a1.2.trans a2.2.symm)

/-- **the action of the scalings is determined by the charts** -/
theorem scaling_unique {d : ℕ} {X : Type*} [TopologicalSpace X] [T2Space X]
    [ChartedSpace (PeriodSpace d) X] (i j : MulAction SL(2, ℝ) X)
    (r r' : MulAction {r : ℝ // 0 < r} X) {A A' : X → ℝ}
    (hi : @IsIntegralPeriodManifold d X _ _ i r A)
    (hj : @IsIntegralPeriodManifold d X _ _ j r' A') : r = r' := by
  have : PreconnectedSpace {r : ℝ // 0 < r} := 
    Subtype.preconnectedSpace (isPreconnected_Ioi (a := (0 : ℝ)))
  have ci := (@IsIntegralPeriodManifold.isQuadraticConeScaling d X _ _ i r A hi).continuousSMul
  have cj := (@IsIntegralPeriodManifold.isQuadraticConeScaling d X _ _ j r' A' hj).continuousSMul
  refine eq_of_local r r'
    (fun x => (@ContinuousSMul.continuous_smul _ _ r.toSMul _ _ ci).comp (Continuous.prodMk_left x))
    (fun x => (@ContinuousSMul.continuous_smul _ _ r'.toSMul _ _ cj).comp
      (Continuous.prodMk_left x))
    fun y => ?_
  let e := chartAt (PeriodSpace d) y
  have he := chart_mem_atlas (PeriodSpace d) y
  have hy := mem_chart_source (PeriodSpace d) y
  filter_upwards [@IsIntegralPeriodManifold.local_posReal_linear d X _ _ i r A hi e he y hy,
    @IsIntegralPeriodManifold.local_posReal_linear d X _ _ j r' A' hj e he y hy] with g a1 a2
  exact e.injOn a1.1 a2.1 (a1.2.trans a2.2.symm)

end Chk
end RationalBilliards
