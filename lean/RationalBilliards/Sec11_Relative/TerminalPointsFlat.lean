/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import PaperLib.Dynamics.HomogeneousTeichmullerRigidity.EskinMirzakhaniMohammadi

/-!
# The terminal points of a matched pair, in flat coordinates (Section 11.4)

Paper, tex 4785–4815.  "With `C_j` as above, project `x` to `D'` along `C_j ⊕ Q` and divide by
the pairing with `y'`.  Before that division the correction is `v₀ = v_C + v_Q` … both `O(cd)`, and
`v_Q = Γ_j(Hx) + O((cd)²)` … Also `d⁻¹ T v_C = o(1)` and `T v_Q = v_Q` … the terminal points are
related by the limit of `a_{-log Ω(x,y')} R_{Γ_j(Hx/d)}`."

* `exists_match`: the matched point.  For a graph `D' = {u + H u : u ∈ D}` with `‖H‖ ≤ β` on `D` and
  the projection `P_D` along `W = C_j ⊕ Q`, `‖P_D‖ β ≤ 1/2`, some `w ∈ W` has `x + w ∈ D'`, with
  `‖w‖ ≤ 2(1 + ‖P_D‖) β ‖x‖`, and `Γ w = Γ(Hx) + O(β²)` for every `Γ` that vanishes on `D` (tex
  4787–4799).

This is the flat part of the statement "a hit with small errors has a possible parameter at the
level `e`" inside `Sat9Rel.LateSrc.hcov`; the rest of that statement is geometric (the terminal
points belong to a common chart, in which the distance is comparable with the flat norm).
-/

open Module

namespace RationalBilliards
namespace Sat9Rel

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- **The matched point** (tex 4787–4799): project `x ∈ D` to the graph `D'` of `H` along `W` -/
theorem exists_match {D W : Submodule ℝ V} {PD H Γ : V →L[ℝ] V} (hPm : ∀ v, PD v ∈ D)
    (hP1 : ∀ v ∈ D, PD v = v) (hPW : ∀ v, PD v = 0 → v ∈ W) {CP β CΓ : ℝ} (hCP : ‖PD‖ ≤ CP)
    (hβ0 : 0 ≤ β) (hβ : ∀ v ∈ D, ‖H v‖ ≤ β * ‖v‖) (hs : CP * β ≤ 1 / 2)
    (hΓD : ∀ v ∈ D, Γ v = 0) (hΓ : ‖Γ‖ ≤ CΓ) {x : V} (hx : x ∈ D) :
    ∃ w ∈ W, (∃ u ∈ D, x + w = u + H u) ∧ ‖w‖ ≤ 2 * (1 + CP) * β * ‖x‖ ∧
      ‖Γ w - Γ (H x)‖ ≤ 2 * CΓ * CP * β ^ 2 * ‖x‖ := by
  have hCP0 : 0 ≤ CP := (norm_nonneg _).trans hCP
  have hCΓ0 : 0 ≤ CΓ := (norm_nonneg _).trans hΓ
  have hPH : ∀ u ∈ D, ‖PD (H u)‖ ≤ CP * β * ‖u‖ := fun u hu =>
    (PD.le_of_opNorm_le hCP _).trans (by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hβ u hu) hCP0)
  let L : D →ₗ[ℝ] D :=
    LinearMap.codRestrict D (PD.toLinearMap ∘ₗ (LinearMap.id + H.toLinearMap) ∘ₗ D.subtype)
      fun v => hPm _
  have hL : ∀ u : D, ((L u : D) : V) = u + PD (H u) := fun u => by
    change PD ((u : V) + H u) = _
    rw [map_add, hP1 _ u.2]
  have hinj : Function.Injective L := by
    rw [injective_iff_map_eq_zero]
    intro u hu
    have h1 : (u : V) = -PD (H u) := by
      have := hL u
      rw [hu, ZeroMemClass.coe_zero] at this
      exact eq_neg_of_add_eq_zero_left this.symm
    have h2 : ‖(u : V)‖ ≤ 1 / 2 * ‖(u : V)‖ := by
      calc ‖(u : V)‖ = ‖PD (H u)‖ := by conv_lhs => rw [h1, norm_neg]
        _ ≤ CP * β * ‖(u : V)‖ := hPH u u.2
        _ ≤ 1 / 2 * ‖(u : V)‖ := mul_le_mul_of_nonneg_right hs (norm_nonneg _)
    have h3 : ‖(u : V)‖ = 0 := le_antisymm (by linarith) (norm_nonneg _)
    exact Subtype.ext (norm_eq_zero.1 h3)
  obtain ⟨u, hu⟩ := LinearMap.injective_iff_surjective.1 hinj ⟨x, hx⟩
  have hux : (x : V) = u + PD (H u) := by rw [← hL u, hu]
  have hun : ‖(u : V)‖ ≤ 2 * ‖x‖ := by
    have h1 : (u : V) = x - PD (H u) := by rw [hux]; abel
    have h2 : ‖(u : V)‖ ≤ ‖x‖ + 1 / 2 * ‖(u : V)‖ := by
      calc ‖(u : V)‖ = ‖x - PD (H u)‖ := by conv_lhs => rw [h1]
        _ ≤ ‖x‖ + ‖PD (H u)‖ := norm_sub_le _ _
        _ ≤ _ := add_le_add le_rfl ((hPH u u.2).trans
          (mul_le_mul_of_nonneg_right hs (norm_nonneg _)))
    linarith
  refine ⟨H u - PD (H u), hPW _ ?_, ⟨u, u.2, by rw [hux]; abel⟩, ?_, ?_⟩
  · rw [map_sub, hP1 _ (hPm _), sub_self]
  · calc ‖H u - PD (H u)‖ ≤ β * ‖(u : V)‖ + CP * β * ‖(u : V)‖ :=
          (norm_sub_le _ _).trans (add_le_add (hβ u u.2) (hPH u u.2))
      _ = (1 + CP) * β * ‖(u : V)‖ := by ring
      _ ≤ (1 + CP) * β * (2 * ‖x‖) := mul_le_mul_of_nonneg_left hun (by positivity)
      _ = _ := by ring
  · have h1 : Γ (H u - PD (H u)) - Γ (H x) = -Γ (H (PD (H u))) := by
      have h0 : Γ (PD (H u)) = 0 := hΓD _ (hPm _)
      have h2 : Γ (H x) = Γ (H u) + Γ (H (PD (H u))) := by
        conv_lhs => rw [hux]
        rw [map_add, map_add]
      rw [map_sub, h0, h2]; abel
    rw [h1, norm_neg]
    calc ‖Γ (H (PD (H u)))‖ ≤ CΓ * (β * (CP * β * (2 * ‖x‖))) := by
          refine (Γ.le_of_opNorm_le hΓ _).trans (mul_le_mul_of_nonneg_left
            ((hβ _ (hPm _)).trans (mul_le_mul_of_nonneg_left ((hPH u u.2).trans ?_) hβ0)) hCΓ0)
          exact mul_le_mul_of_nonneg_left hun (mul_nonneg hCP0 hβ0)
      _ = _ := by ring

end Sat9Rel
end RationalBilliards
