/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec08_Matching.GraphIncrementSplit

/-!
# Isometric kernel coordinates of the model

Paper, tex 766–782, 1645–1649, 4103–4110, 4155. The coordinates `VModel.adapt : V ≅ 𝒱_a × K` of the
model are any linear coordinates adapted to `K` and `Ω`; the paper takes orthogonal complements in
`K` in one Euclidean metric (`Q = K ⊖ S`). This is a normalization of the model, not a fact about
surfaces.

* `RelIso V`: the kernel coordinates are isometric on `K`;
* `isoR V`, `isoV V`: the kernel coordinates are changed by a matrix `R⁻¹` that makes a frame of `K`
  orthonormal; `N`, `r`, `dV`, `π`, `K`, `Ω` and the matrices `J`, `Jb` do not change;
* `relIso_iso`: `RelIso (isoV V)`.
-/

open Matrix

namespace RationalBilliards
namespace Sat18Com

open Thm18 Sat10Len RelPrefix58

/-- **the coordinates of the relative kernel are isometric** (D; tex 4103–4110, 4155) -/
def RelIso (V : VModel) : Prop :=
  ∀ v ∈ V.K, ∀ w ∈ V.K, relP V v ⬝ᵥ relP V w = v ⬝ᵥ w

section Model

variable (V : VModel)

/-- the frame `z ↦ (0, z)` of `K` in the flat coordinates of `V` -/
noncomputable def isoM : Matrix (Fin V.dV) (Fin V.r) ℝ :=
  LinearMap.toMatrix' (V.adapt.symm.toLinearMap ∘ₗ LinearMap.inr ℝ (Fin V.N → ℝ) (Fin V.r → ℝ))

lemma isoM_mulVec (z : Fin V.r → ℝ) : isoM V *ᵥ z = V.adapt.symm (0, z) := by
  rw [isoM, LinearMap.toMatrix'_mulVec]; rfl

/-- the change of the kernel coordinates: `M R` is an orthonormal frame of `K` -/
noncomputable def isoR : Matrix (Fin V.r) (Fin V.r) ℝ := onz ((isoM V)ᵀ * isoM V)

lemma isoR_spec : (isoR V)ᵀ * ((isoM V)ᵀ * isoM V) * isoR V = 1 := by
  refine onz_spec ((gramDet_pos_iff (isoM V)).2 fun u v h => ?_)
  have h1 : V.adapt.symm (0, u) = V.adapt.symm (0, v) := by
    rw [← isoM_mulVec, ← isoM_mulVec]; exact h
  exact congrArg Prod.snd (V.adapt.symm.injective h1)

lemma isUnit_isoR : IsUnit (isoR V).det :=
  (Matrix.isUnit_iff_isUnit_det _).1 (IsUnit.of_mul_eq_one_right _ (isoR_spec V))

/-- `z ↦ R⁻¹ z` as an equivalence -/
noncomputable def isoE : (Fin V.r → ℝ) ≃ₗ[ℝ] (Fin V.r → ℝ) where
  toFun z := (isoR V)⁻¹ *ᵥ z
  map_add' _ _ := mulVec_add _ _ _
  map_smul' _ _ := mulVec_smul _ _ _
  invFun z := isoR V *ᵥ z
  left_inv z := by
    show isoR V *ᵥ ((isoR V)⁻¹ *ᵥ z) = z
    rw [mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_isoR V), one_mulVec]
  right_inv z := by
    show (isoR V)⁻¹ *ᵥ (isoR V *ᵥ z) = z
    rw [mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_isoR V), one_mulVec]

/-- **the model with orthonormal kernel coordinates** (D): only `adapt` changes, by `R⁻¹` on `K` -/
noncomputable def isoV : VModel :=
  { V with adapt := V.adapt.trans ((LinearEquiv.refl ℝ _).prodCongr (isoE V)) }

/-- **The kernel coordinates of `isoV` are isometric** (tex 4103–4110) -/
theorem relIso_iso : RelIso (isoV V) := fun v hv w hw => by
  have h1 : ∀ v ∈ V.K, v = isoM V *ᵥ (V.adapt v).2 := fun v hv => by
    have h2 : (V.adapt v).1 = 0 := hv
    rw [isoM_mulVec, ← h2, Prod.mk.eta, LinearEquiv.symm_apply_apply]
  have h3 : ∀ z, isoR V *ᵥ ((isoR V)⁻¹ *ᵥ z) = z := (isoE V).left_inv
  show ((isoR V)⁻¹ *ᵥ (V.adapt v).2) ⬝ᵥ ((isoR V)⁻¹ *ᵥ (V.adapt w).2) = _
  set a := (isoR V)⁻¹ *ᵥ (V.adapt v).2 with ha
  set b := (isoR V)⁻¹ *ᵥ (V.adapt w).2 with hb
  have ev : v = isoM V *ᵥ (isoR V *ᵥ a) := by rw [ha, h3]; exact h1 v hv
  have ew : w = isoM V *ᵥ (isoR V *ᵥ b) := by rw [hb, h3]; exact h1 w hw
  have key : ∀ a b, (isoM V *ᵥ (isoR V *ᵥ a)) ⬝ᵥ (isoM V *ᵥ (isoR V *ᵥ b)) = a ⬝ᵥ b := fun a b => by
    have h4 : (isoM V * isoR V)ᵀ * (isoM V * isoR V) = 1 := by
      rw [← isoR_spec V, Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
    rw [mulVec_mulVec, mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
      mulVec_mulVec, h4, one_mulVec]
  conv_rhs => rw [ev, ew]
  exact (key a b).symm

end Model

end Sat18Com
end RationalBilliards
