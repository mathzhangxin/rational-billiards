/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec11_Relative.RelativeProjection

/-!
# A bounded terminal correction with a given image: linear algebra

Paper, tex 1984–1996 (the reference inverse `σ` and the terminal right inverses `σ_*` of norm at
most `M`), 1936–1940, 4745–4749.

`σ_* = σ + (P Hc, Kc)` is a right inverse of the pairing with `E_n`.  Given an isomorphism `T` of
the tangent spaces at two terminal points that maps `Ê_n + K` into `Ê_n + K`, the image under `T` of
the reference splitting at the second point is the image of one such `σ_*` at the first point, and
its correction is bounded by the norms of `T` and `T⁻¹` (`exists_corr`).
-/

open Set Matrix

namespace RationalBilliards
namespace Sat14Rel

open StageRelV6 StageRelV7 StratumRel RelForecastTests MixedCase RelPins StageMixRelV9 StageChartsV2
  RelCocyclePin CocyclePinS Pencils115 RelPrefix58 Sat6RelGraph Cor59Alg Sat9Rel

variable {nB r n : ℕ}

/-- the kernel part of a vector of `𝓑 = B ⊕ K` -/
def kP : (Fin (nB + r) → ℝ) →ₗ[ℝ] (Fin r → ℝ) := LinearMap.funLeft ℝ ℝ (Fin.natAdd nB)

lemma append_bP_kP (u : Fin (nB + r) → ℝ) : Fin.append (bP u) (kP u) = u :=
  Fin.append_castAdd_natAdd (f := u)

lemma eucl_kP_le (u : Fin (nB + r) → ℝ) : eucl (kP u) ≤ eucl u := by
  rw [eucl, eucl]
  refine Real.sqrt_le_sqrt ?_
  simp only [dotProduct, kP, LinearMap.funLeft_apply]
  rw [Fin.sum_univ_add]
  exact le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ => mul_self_nonneg _)

/-- the reference splitting `σ` of the class with pairing `b` (tex 1991–1994) -/
noncomputable def refL (J : Matrix (Fin nB) (Fin nB) ℝ) (P : Matrix (Fin nB) (Fin n) ℝ) :
    (Fin n → ℝ) →ₗ[ℝ] (Fin (nB + r) → ℝ) where
  toFun b := Fin.append (yv J P b) 0
  map_add' b b' := by
    funext i
    simp only [yv, Matrix.mulVec_add, Pi.add_apply]
    refine Fin.addCases (fun a => ?_) (fun a => ?_) i <;> simp
  map_smul' t b := by
    funext i
    simp only [yv, Matrix.mulVec_smul, Pi.smul_apply, RingHom.id_apply]
    refine Fin.addCases (fun a => ?_) (fun a => ?_) i <;> simp

lemma eucl_refL {J : Matrix (Fin nB) (Fin nB) ℝ} (hJo : Jᵀ * J = 1)
    {P : Matrix (Fin nB) (Fin n) ℝ} (hP : 0 < gramDet P) (b : Fin n → ℝ) :
    eucl (refL (r := r) J P b) = Real.sqrt (qf (Pᵀ * P) b) := by
  rw [← yv_dot_self hJo hP, eucl]
  congr 1
  simp only [dotProduct]
  rw [Fin.sum_univ_add]
  simp [refL]

end Sat14Rel
end RationalBilliards
