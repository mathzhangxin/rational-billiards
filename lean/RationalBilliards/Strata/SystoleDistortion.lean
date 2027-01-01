/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec02_Criterion.CircleMeasure

/-!
# Linear distortion of the systole

`Sat6.hlen`: `e^{-|t|} sys(x) ≤ sys(a_t x)` (tex 912–914). An affine homeomorphism maps saddle
connections to saddle connections and multiplies the holonomy by its matrix
(`IsSaddleConnection.affine`).
-/

open Set Real Dynamics
open scoped Manifold MatrixGroups

namespace RationalBilliards
namespace Sat6

section Surface

variable {S₀ : Type} [TopologicalSpace S₀] [T2Space S₀] [CompactSpace S₀] [ConnectedSpace S₀]
  [ChartedSpace ℂ S₀] [IsManifold 𝓘(ℝ, ℂ) ((⊤ : ℕ∞) : WithTop ℕ∞) S₀] {m : ℕ}
  {p₀ : Fin m → S₀} {κ : Fin m → ℕ}

/-- **an affine homeomorphism maps saddle connections to saddle connections**, and multiplies the
holonomy by its linear part.  The interior of a saddle connection avoids the marked points, so the
derivative at the zeros does not matter. -/
theorem _root_.RationalBilliards.IsSaddleConnection.affine {α β : TranslationStructure S₀ p₀ κ}
    {B : Matrix (Fin 2) (Fin 2) ℝ} {f : S₀ ≃ₜ S₀} (h : IsAffineHomeo α β B f)
    (hB : IsUnit B.det) {γ : ℝ → S₀} {c : ℂ} (hγ : IsSaddleConnection α γ c) :
    IsSaddleConnection β (f ∘ γ) ⟨B 0 0 * c.re + B 0 1 * c.im, B 1 0 * c.re + B 1 1 * c.im⟩ := by
  refine ⟨f.continuous.comp_continuousOn hγ.continuousOn, ?_, ?_,
    fun t ht => h.notMem (hγ.interior t ht), fun h0 => hγ.ne_zero ?_,
    fun t ht => (h.mdifferentiableAt (hγ.interior t ht)).comp t (hγ.mdifferentiableAt t ht),
    fun t ht => ?_⟩
  · obtain ⟨i, hi⟩ := hγ.left
    exact ⟨i, by rw [Function.comp_apply, ← hi, h.map_marked]⟩
  · obtain ⟨i, hi⟩ := hγ.right
    exact ⟨i, by rw [Function.comp_apply, ← hi, h.map_marked]⟩
  · have h1 : B 0 0 * c.re + B 0 1 * c.im = 0 := congrArg Complex.re h0
    have h2 : B 1 0 * c.re + B 1 1 * c.im = 0 := congrArg Complex.im h0
    rw [Matrix.det_fin_two] at hB
    refine Complex.ext ((mul_eq_zero.1 ?_).resolve_left hB.ne_zero)
      ((mul_eq_zero.1 ?_).resolve_left hB.ne_zero)
    · linear_combination B 1 1 * h1 - B 0 1 * h2
    · linear_combination B 0 0 * h2 - B 1 0 * h1
  · have hv := hγ.velocity t ht
    have hd := hγ.mdifferentiableAt t ht
    have hdf := h.mdifferentiableAt (hγ.interior t ht)
    have h1 := h.form (γ t) (hγ.interior t ht)
      (mfderiv 𝓘(ℝ) 𝓘(ℝ, ℂ) γ t ((NormedSpace.fromTangentSpace t).symm 1))
    have e0 := congrFun h1 0
    have e1 := congrFun h1 1
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at e0 e1
    have hβ : pathVelocity β (f ∘ γ) t = β.complexCovector (f (γ t))
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f (γ t)
          (mfderiv 𝓘(ℝ) 𝓘(ℝ, ℂ) γ t ((NormedSpace.fromTangentSpace t).symm 1))) := by
      simp only [pathVelocity]
      rw [mfderiv_comp t hdf hd]
      rfl
    rw [← hv, hβ]
    exact Complex.ext e0 e1

end Surface

open Moduli

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type*} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A]

/-- every saddle connection of `a_t x` comes from one of `x` which is at most `e^{|t|}` longer -/
theorem exists_length_le (𝔐 : SurfaceModel g κ A) (t : ℝ) (x : X) {ℓ : ℝ}
    (hℓ : ℓ ∈ saddleLengths (𝔐.α (SL2.aSL t • x))) :
    ∃ ℓ' ∈ saddleLengths (𝔐.α x), ℓ' ≤ exp |t| * ℓ := by
  obtain ⟨γ, c, hγ, rfl⟩ := hℓ
  obtain ⟨f, hf⟩ := 𝔐.spec.2.2.1 (SL2.aSL (-t)) (SL2.aSL t • x)
  have h1 : SL2.aSL (-t) • SL2.aSL t • x = x := by
    rw [← mul_smul, SL2.aSL_mul, neg_add_cancel, SL2.aSL_zero, one_smul]
  rw [h1] at hf
  have hu : IsUnit (SL2.aSL (-t)).val.det := by rw [(SL2.aSL (-t)).2]; exact isUnit_one
  have hB : (SL2.aSL (-t)).val = !![(exp t)⁻¹, 0; 0, (exp (-t))⁻¹] := by
    rw [← exp_neg, ← exp_neg]; rfl
  have hs := hγ.affine hf hu
  rw [hB] at hs
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, zero_mul, add_zero, zero_add] at hs
  refine ⟨_, ⟨_, _, hs, rfl⟩, ?_⟩
  rw [Complex.norm_eq_sqrt_sq_add_sq, Complex.norm_eq_sqrt_sq_add_sq]
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  change ((exp t)⁻¹ * c.re) ^ 2 + ((exp (-t))⁻¹ * c.im) ^ 2 ≤ _
  rw [mul_pow (exp |t|), Real.sq_sqrt (by positivity), ← Real.exp_neg, ← Real.exp_neg, neg_neg,
    mul_pow, mul_pow, mul_add]
  have h1 : exp (-t) ^ 2 ≤ exp |t| ^ 2 :=
    pow_le_pow_left₀ (exp_pos _).le (exp_le_exp.2 (neg_le_abs t)) 2
  have h2 : exp t ^ 2 ≤ exp |t| ^ 2 :=
    pow_le_pow_left₀ (exp_pos _).le (exp_le_exp.2 (le_abs_self t)) 2
  exact add_le_add (mul_le_mul_of_nonneg_right h1 (sq_nonneg _))
    (mul_le_mul_of_nonneg_right h2 (sq_nonneg _))

/-- **Linear distortion of the systole**: `e^{-|t|} sys(x) ≤ sys(a_t x)`. -/
theorem exp_mul_sys_le (𝔐 : SurfaceModel g κ A) (t : ℝ) (x : X) :
    exp (-|t|) * 𝔐.sys x ≤ 𝔐.sys (SL2.aSL t • x) := by
  have hbdd : ∀ y : X, BddBelow (saddleLengths (𝔐.α y)) := fun y =>
    ⟨0, by rintro ℓ ⟨γ, c, -, rfl⟩; exact norm_nonneg c⟩
  rcases (saddleLengths (𝔐.α (SL2.aSL t • x))).eq_empty_or_nonempty with he | hne
  · -- no saddle connection at `a_t x`: none at `x`
    have hx : saddleLengths (𝔐.α x) = ∅ := by
      by_contra h
      obtain ⟨ℓ, hℓ⟩ := ne_empty_iff_nonempty.1 h
      have h1 : SL2.aSL (-t) • SL2.aSL t • x = x := by
        rw [← mul_smul, SL2.aSL_mul, neg_add_cancel, SL2.aSL_zero, one_smul]
      rw [← h1] at hℓ
      obtain ⟨ℓ', hℓ', -⟩ := exists_length_le 𝔐 (-t) _ hℓ
      rw [he] at hℓ'
      exact hℓ'
    simp [SurfaceModel.sys, systole, he, hx]
  · refine le_csInf hne fun ℓ hℓ => ?_
    obtain ⟨ℓ', hℓ', hle⟩ := exists_length_le 𝔐 t x hℓ
    have h1 : 𝔐.sys x ≤ exp |t| * ℓ := (csInf_le (hbdd x) hℓ').trans hle
    calc exp (-|t|) * 𝔐.sys x ≤ exp (-|t|) * (exp |t| * ℓ) :=
          mul_le_mul_of_nonneg_left h1 (exp_pos _).le
      _ = ℓ := by rw [← mul_assoc, ← exp_add, neg_add_cancel, exp_zero, one_mul]

/-- **The hypothesis `hlen` of Theorem 1.10** (tex 912–914), proved. -/
theorem hlen (𝔐 : SurfaceModel g κ A) (x : unitAreaLocus A) (r : ℝ) (hr : r ∈ Icc (0 : ℝ) 1) :
    exp (-1) * 𝔐.sys (x : X) ≤ 𝔐.sys ((SL2.aSL (-r) • x : unitAreaLocus A) : X) := by
  rw [coe_smul]
  refine le_trans (mul_le_mul_of_nonneg_right ?_ (𝔐.sys_nonneg _)) (exp_mul_sys_le 𝔐 (-r) x)
  rw [abs_neg, abs_of_nonneg hr.1]
  exact exp_le_exp.2 (neg_le_neg hr.2)

end Sat6
end RationalBilliards
