/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec03_Simplicity.Basic

/-!
# Lemma 4.1: equivariant families of isotropic subspaces have no bad plane

`Sec03_Simplicity/Dense.lean` proves the Zariski density of the flags of `SimplicitySetup` along a
group
orbit.  Lemma 4.1 of the paper needs the same statement for another equivariant family of
isotropic subspaces (the bottom Oseledets spaces).  This file proves it for the lighter structure
`HullSetup`, which only contains the measure-preserving action, the symplectic cocycle and the
hull property.

* `HullSetup.orb Ψ η x` — the frame `Ψ (u_η x)` transported to the fibre at `x`.

The density is proved as in `Sec03_Simplicity/Dense.lean`: `u_η g = p u_η'` with `p` lower
triangular and
`η'` a Möbius function of `η`, so the spaces of polynomials vanishing along the orbit families are
equivariant under the cocycle; they are the kernels of the measurable forms `frameForm`, so by the
hull property they are invariant under the symplectic group, and
`frameDense_of_symplectic_invariant` applies.
-/

open MeasureTheory
open scoped MatrixGroups

namespace RationalBilliards

/-! ### The setup -/

/-- A measure-preserving action of `SL(2, ℝ)` with a strict symplectic matrix cocycle having the
hull property. -/
structure HullSetup (Ω : Type*) [MeasurableSpace Ω] [MulAction SL(2, ℝ) Ω] (N : ℕ) where
  /-- the invariant probability measure -/
  μ : Measure Ω
  prob : IsProbabilityMeasure μ
  pres : ∀ g : SL(2, ℝ), MeasurePreserving (fun x : Ω => g • x) μ μ
  meas_u : Measurable fun p : ℝ × Ω => SL2.uSL p.1 • p.2
  /-- the alternating form -/
  J : Matrix (Fin N) (Fin N) ℝ
  J_anti : J.transpose = -J
  J_det : IsUnit J.det
  /-- the cocycle -/
  A : SL(2, ℝ) → Ω → Matrix (Fin N) (Fin N) ℝ
  A_one : ∀ x, A 1 x = 1
  A_mul : ∀ g h x, A (g * h) x = A g (h • x) * A h x
  A_symp : ∀ g x, (A g x).transpose * J * A g x = J
  A_meas_u : Measurable fun p : ℝ × Ω => A (SL2.uSL p.1) p.2
  /-- the hull property, for flags of all types -/
  hull : ∀ m k : ℕ, HullSymplectic μ J A m k

attribute [instance] HullSetup.prob

namespace HullSetup

variable {Ω : Type*} [MeasurableSpace Ω] [MulAction SL(2, ℝ) Ω] {N m k : ℕ} (H : HullSetup Ω N)

/-! ### Basic properties of the cocycle -/

lemma A_inv_mul (g : SL(2, ℝ)) (x : Ω) : H.A g⁻¹ (g • x) * H.A g x = 1 := by
  rw [← H.A_mul, inv_mul_cancel, H.A_one]

lemma A_mul_inv (g : SL(2, ℝ)) (x : Ω) : H.A g x * H.A g⁻¹ (g • x) = 1 := by
  have h := H.A_inv_mul g⁻¹ (g • x)
  rwa [inv_inv, inv_smul_smul] at h

lemma A_det (g : SL(2, ℝ)) (x : Ω) : IsUnit (H.A g x).det := by
  have h := congrArg Matrix.det (H.A_mul_inv g x)
  rw [Matrix.det_mul, Matrix.det_one] at h
  exact IsUnit.of_mul_eq_one _ h

lemma A_inv (g : SL(2, ℝ)) (x : Ω) : (H.A g x)⁻¹ = H.A g⁻¹ (g • x) :=
  Matrix.inv_eq_left_inv (H.A_inv_mul g x)

lemma gram_A (g : SL(2, ℝ)) (x : Ω) (Ψ Ψ' : Matrix (Fin N) (Fin m ⊕ Fin k) ℝ) :
    gram H.J (H.A g x * Ψ) (H.A g x * Ψ') = gram H.J Ψ Ψ' := by
  unfold gram
  rw [Matrix.transpose_mul]
  calc Ψ.transpose * (H.A g x).transpose * H.J * (H.A g x * Ψ')
      = Ψ.transpose * ((H.A g x).transpose * H.J * H.A g x) * Ψ' := by
        simp only [Matrix.mul_assoc]
    _ = Ψ.transpose * H.J * Ψ' := by rw [H.A_symp]

/-! ### The orbit family -/

/-- A family of frames transported along the `u`-orbit of `x` to the fibre at `x`. -/
noncomputable def orb (Ψ : Ω → Matrix (Fin N) (Fin m ⊕ Fin k) ℝ) (η : ℝ) (x : Ω) :
    Matrix (Fin N) (Fin m ⊕ Fin k) ℝ :=
  (H.A (SL2.uSL η) x)⁻¹ * Ψ (SL2.uSL η • x)

lemma measurable_orb {Ψ : Ω → Matrix (Fin N) (Fin m ⊕ Fin k) ℝ} (hΨ : Measurable Ψ) :
    Measurable fun p : ℝ × Ω => H.orb Ψ p.1 p.2 :=
  measurable_matrix_mul (measurable_matrix_inv H.A_meas_u) (hΨ.comp H.meas_u)

/-- The inverse of the cocycle maps isotropic frames to isotropic frames. -/
private lemma isotropic_A_inv_mul (g : SL(2, ℝ)) (x : Ω)
    {Ψ : Matrix (Fin N) (Fin m ⊕ Fin k) ℝ} (hΨ : Isotropic H.J Ψ) :
    Isotropic H.J ((H.A g x)⁻¹ * Ψ) := by
  have h := H.gram_A g⁻¹ (g • x) Ψ Ψ
  rw [← H.A_inv] at h
  exact h.trans hΨ

/-- The inverse of the cocycle maps frames with independent columns to such frames. -/
private lemma injective_A_inv_mul (g : SL(2, ℝ)) (x : Ω)
    {Ψ : Matrix (Fin N) (Fin m ⊕ Fin k) ℝ} (hΨ : Function.Injective Ψ.mulVec) :
    Function.Injective ((H.A g x)⁻¹ * Ψ).mulVec := by
  intro v w hvw
  apply hΨ
  have h := congrArg (H.A g x).mulVec hvw
  simpa only [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ (H.A_det g x),
    Matrix.one_mul] using h

lemma orb_iso {Ψ : Ω → Matrix (Fin N) (Fin m ⊕ Fin k) ℝ} (hiso : ∀ x, Isotropic H.J (Ψ x))
    (η : ℝ) (x : Ω) : Isotropic H.J (H.orb Ψ η x) :=
  H.isotropic_A_inv_mul _ x (hiso _)

lemma orb_inj {Ψ : Ω → Matrix (Fin N) (Fin m ⊕ Fin k) ℝ}
    (hinj : ∀ x, Function.Injective (Ψ x).mulVec) (η : ℝ) (x : Ω) :
    Function.Injective (H.orb Ψ η x).mulVec :=
  H.injective_A_inv_mul _ x (hinj _)

end HullSetup

end RationalBilliards
