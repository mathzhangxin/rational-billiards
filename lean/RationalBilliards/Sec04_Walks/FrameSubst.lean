/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec03_Simplicity.FourFlags

/-!
# Polynomials on frames: substitution and vanishing sets

* `frameSubst σ f` — the polynomial `Ψ ↦ f (σ * Ψ)` on frames, for an `N × N` matrix `σ`.
* `vanishSet lam Φ` — the polynomials on frames that vanish at every adapted frame of almost every
  flag of the family `Φ : Ξ → frames` (the premise in the definition of `FrameDense`).
-/

open MeasureTheory MvPolynomial

namespace RationalBilliards

variable {N m k : ℕ}

/-- The polynomial `Ψ ↦ f (σ * Ψ)` on frames. -/
noncomputable def frameSubst (σ : Matrix (Fin N) (Fin N) ℝ)
    (f : MvPolynomial (Fin N × (Fin m ⊕ Fin k)) ℝ) :
    MvPolynomial (Fin N × (Fin m ⊕ Fin k)) ℝ :=
  MvPolynomial.aeval
    (fun p : Fin N × (Fin m ⊕ Fin k) => ∑ i : Fin N, C (σ p.1 i) * X (i, p.2)) f

/-- The polynomials on frames that vanish at all adapted frames of almost every flag of the
family `Φ`. -/
def vanishSet {Ξ : Type*} [MeasurableSpace Ξ] (lam : Measure Ξ)
    (Φ : Ξ → Matrix (Fin N) (Fin m ⊕ Fin k) ℝ) :
    Set (MvPolynomial (Fin N × (Fin m ⊕ Fin k)) ℝ) :=
  {f | ∀ᵐ ξ ∂lam, ∀ (gh : Matrix (Fin m) (Fin m) ℝ) (x : Matrix (Fin m) (Fin k) ℝ)
    (gl : Matrix (Fin k) (Fin k) ℝ), IsUnit gh.det → IsUnit gl.det →
      frameEval (Φ ξ * frameChange gh x gl) f = 0}

end RationalBilliards
