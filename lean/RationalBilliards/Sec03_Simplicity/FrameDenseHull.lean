/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec04_Walks.FrameSubst
import RationalBilliards.Sec03_Simplicity.SymplecticWitt
import Mathlib.Topology.Algebra.MvPolynomial

/-!
# Zariski density of a family of flags with a symplectically invariant vanishing ideal

The algebraic part of Lemma 3.4 of the paper.

* `mem_vanishSet_of_reparam`: if the frames of two families are related by
  `Φ₁ ξ = σ * Φ₂ (ρ ξ) * c`, `c` a change of adapted frame and `ρ` a nonsingular
  reparametrisation, then `frameSubst σ f ∈ vanishSet lam Φ₂` implies `f ∈ vanishSet lam Φ₁`.
* `frameDense_of_symplectic_invariant` (**Lemma Z**): a family of isotropic flags (given by frames
  with independent columns), over a nonzero measure, whose vanishing set is invariant under
  `frameSubst σ` for all `σ` in the symplectic group, is Zariski dense (`FrameDense`).

## Idea of the proof of Lemma Z

Let `f` vanish at all adapted frames of almost every flag of the family.  The symplectic group
`{σ | σᵀ J σ = J}` is a subset of a second countable space, so it has a countable dense subset
`D`.  For each `σ ∈ D` the polynomial `frameSubst σ f` vanishes at the frames `Φ ξ` for almost
every `ξ`; `D` being countable, there is one `ξ₀` with `f (σ * Φ ξ₀) = 0` for all `σ ∈ D`, and
then for all symplectic `σ` by continuity.  By Witt's theorem every isotropic frame with
independent columns is `σ * Φ ξ₀` for a symplectic `σ`.
-/

open MeasureTheory MvPolynomial Matrix

namespace RationalBilliards

variable {N m k : ℕ}

/-! ### The substitution `frameSubst` -/

/-- The defining property of `frameSubst`: `(frameSubst σ f) (Ψ) = f (σ * Ψ)`. -/
lemma frameEval_frameSubst (σ : Matrix (Fin N) (Fin N) ℝ) (Ψ : Matrix (Fin N) (Fin m ⊕ Fin k) ℝ)
    (f : MvPolynomial (Fin N × (Fin m ⊕ Fin k)) ℝ) :
    frameEval Ψ (frameSubst σ f) = frameEval (σ * Ψ) f := by
  induction f using MvPolynomial.induction_on with
  | C a => simp [frameEval, frameSubst]
  | add p q hp hq =>
    simp only [frameEval, frameSubst, map_add] at hp hq ⊢
    rw [hp, hq]
  | mul_X p i hp =>
    simp only [frameEval, frameSubst, map_mul, aeval_X, eval_X] at hp ⊢
    rw [hp]
    congr 1
    simp [Matrix.mul_apply]

/-- A polynomial on frames is determined by its values. -/
private lemma frame_ext {f g : MvPolynomial (Fin N × (Fin m ⊕ Fin k)) ℝ}
    (h : ∀ Ψ : Matrix (Fin N) (Fin m ⊕ Fin k) ℝ, frameEval Ψ f = frameEval Ψ g) : f = g :=
  MvPolynomial.funext fun x => h (Matrix.of fun i j => x (i, j))

lemma frameSubst_one (f : MvPolynomial (Fin N × (Fin m ⊕ Fin k)) ℝ) :
    frameSubst (1 : Matrix (Fin N) (Fin N) ℝ) f = f :=
  frame_ext fun Ψ => by rw [frameEval_frameSubst, Matrix.one_mul]

/-- `frameSubst` is a right action: `frameSubst τ (frameSubst σ f)` is `Ψ ↦ f (σ * τ * Ψ)`. -/
lemma frameSubst_frameSubst (σ τ : Matrix (Fin N) (Fin N) ℝ)
    (f : MvPolynomial (Fin N × (Fin m ⊕ Fin k)) ℝ) :
    frameSubst τ (frameSubst σ f) = frameSubst (σ * τ) f :=
  frame_ext fun Ψ => by simp only [frameEval_frameSubst, Matrix.mul_assoc]

/-! ### Reparametrisation of a family -/

/-- The composition of two changes of adapted frame. -/
lemma frameChange_mul_frameChange {R : Type*} [CommRing R]
    (gh : Matrix (Fin m) (Fin m) R) (y : Matrix (Fin m) (Fin k) R) (gl : Matrix (Fin k) (Fin k) R)
    (gh' : Matrix (Fin m) (Fin m) R) (y' : Matrix (Fin m) (Fin k) R)
    (gl' : Matrix (Fin k) (Fin k) R) :
    frameChange gh y gl * frameChange gh' y' gl' =
      frameChange (gh * gh') (gh * y' + y * gl') (gl * gl') := by
  simp [frameChange, Matrix.fromBlocks_multiply]

/-- Transformation of `vanishSet` under a change of the family: if `Φ₁ ξ` is, up to a change of
adapted frame, the image under `σ` of `Φ₂ (ρ ξ)`, where the reparametrisation `ρ` pulls null sets
back to null sets, and `Ψ ↦ f (σ * Ψ)` vanishes along `Φ₂`, then `f` vanishes along `Φ₁`. -/
theorem mem_vanishSet_of_reparam {Ξ : Type*} [MeasurableSpace Ξ] (lam : Measure Ξ)
    (Φ₁ Φ₂ : Ξ → Matrix (Fin N) (Fin m ⊕ Fin k) ℝ) (σ : Matrix (Fin N) (Fin N) ℝ) (ρ : Ξ → Ξ)
    (hρ : ∀ S : Set Ξ, lam S = 0 → lam (ρ ⁻¹' S) = 0)
    (h : ∀ᵐ ξ ∂lam, ∃ (gh : Matrix (Fin m) (Fin m) ℝ) (y : Matrix (Fin m) (Fin k) ℝ)
      (gl : Matrix (Fin k) (Fin k) ℝ), IsUnit gh.det ∧ IsUnit gl.det ∧
        Φ₁ ξ = σ * Φ₂ (ρ ξ) * frameChange gh y gl)
    {f : MvPolynomial (Fin N × (Fin m ⊕ Fin k)) ℝ} (hf : frameSubst σ f ∈ vanishSet lam Φ₂) :
    f ∈ vanishSet lam Φ₁ := by
  have hρ' : ∀ᵐ ξ ∂lam, ∀ (gh : Matrix (Fin m) (Fin m) ℝ) (x : Matrix (Fin m) (Fin k) ℝ)
      (gl : Matrix (Fin k) (Fin k) ℝ), IsUnit gh.det → IsUnit gl.det →
        frameEval (Φ₂ (ρ ξ) * frameChange gh x gl) (frameSubst σ f) = 0 := by
    rw [ae_iff]
    exact hρ _ (ae_iff.1 hf)
  show ∀ᵐ ξ ∂lam, ∀ (gh : Matrix (Fin m) (Fin m) ℝ) (x : Matrix (Fin m) (Fin k) ℝ)
      (gl : Matrix (Fin k) (Fin k) ℝ), IsUnit gh.det → IsUnit gl.det →
        frameEval (Φ₁ ξ * frameChange gh x gl) f = 0
  filter_upwards [h, hρ'] with ξ ⟨gh, y, gl, hgh, hgl, hΦ⟩ hξ gh' x' gl' hgh' hgl'
  rw [hΦ, Matrix.mul_assoc, frameChange_mul_frameChange, Matrix.mul_assoc,
    ← frameEval_frameSubst]
  refine hξ _ _ _ ?_ ?_
  · rw [det_mul]
    exact hgh.mul hgh'
  · rw [det_mul]
    exact hgl.mul hgl'

/-! ### Lemma Z -/

/-- The value of a polynomial at `σ * Ψ` is continuous in `σ`. -/
private lemma continuous_frameEval_mul (Ψ : Matrix (Fin N) (Fin m ⊕ Fin k) ℝ)
    (f : MvPolynomial (Fin N × (Fin m ⊕ Fin k)) ℝ) :
    Continuous fun σ : Matrix (Fin N) (Fin N) ℝ => frameEval (σ * Ψ) f := by
  have h1 : Continuous fun σ : Matrix (Fin N) (Fin N) ℝ =>
      (fun p : Fin N × (Fin m ⊕ Fin k) => (σ * Ψ) p.1 p.2) :=
    continuous_pi fun p => (continuous_id.matrix_mul continuous_const).matrix_elem p.1 p.2
  have h2 := (MvPolynomial.continuous_eval f).comp h1
  simp only [Function.comp_def] at h2
  exact h2

/-- A subset of the space of real matrices has a countable subset which is dense in it. -/
private lemma exists_countable_dense_subset_matrix (S : Set (Matrix (Fin N) (Fin N) ℝ)) :
    ∃ D : Set (Matrix (Fin N) (Fin N) ℝ), D ⊆ S ∧ D.Countable ∧ S ⊆ closure D := by
  have : SecondCountableTopology (Matrix (Fin N) (Fin N) ℝ) :=
    inferInstanceAs (SecondCountableTopology (Fin N → Fin N → ℝ))
  obtain ⟨D₀, hD₀c, hD₀d⟩ := TopologicalSpace.exists_countable_dense S
  refine ⟨Subtype.val '' D₀, ?_, hD₀c.image _, ?_⟩
  · rintro _ ⟨x, -, rfl⟩
    exact x.2
  · intro σ hσ
    have h1 : (⟨σ, hσ⟩ : S) ∈ closure D₀ := hD₀d _
    exact image_closure_subset_closure_image continuous_subtypeVal ⟨_, h1, rfl⟩

/-- **Lemma Z** (the algebraic part of Lemma 3.4).  Let `Φ ξ`, `ξ ∈ (Ξ, lam)`, `lam ≠ 0`, be a
family of isotropic frames with independent columns in the symplectic space `(ℝ^N, J)`.  If the
set of the polynomials vanishing along the family is invariant under the substitutions
`f ↦ (Ψ ↦ f (σ * Ψ))`, `σ` symplectic, then the family is Zariski dense in the variety of
isotropic flags. -/
theorem frameDense_of_symplectic_invariant {J : Matrix (Fin N) (Fin N) ℝ}
    (hJ : J.transpose = -J) (hdet : IsUnit J.det)
    {Ξ : Type*} [MeasurableSpace Ξ] (lam : Measure Ξ) (hne : lam ≠ 0)
    (Φ : Ξ → Matrix (Fin N) (Fin m ⊕ Fin k) ℝ)
    (hiso : ∀ᵐ ξ ∂lam, Isotropic J (Φ ξ))
    (hinj : ∀ᵐ ξ ∂lam, Function.Injective (Φ ξ).mulVec)
    (hinv : ∀ σ : Matrix (Fin N) (Fin N) ℝ, σ.transpose * J * σ = J →
      ∀ f ∈ vanishSet lam Φ, frameSubst σ f ∈ vanishSet lam Φ) :
    FrameDense J lam Φ := by
  intro f hf Ψ hΨ hΨinj
  have hf' : f ∈ vanishSet lam Φ := hf
  -- a countable dense subset of the symplectic group
  obtain ⟨D, hDsub, hDc, hDd⟩ := exists_countable_dense_subset_matrix
    {σ : Matrix (Fin N) (Fin N) ℝ | σ.transpose * J * σ = J}
  -- a point `ξ₀` which is good for all `σ ∈ D`
  have hD : ∀ᵐ ξ ∂lam, ∀ σ ∈ D, ∀ (gh : Matrix (Fin m) (Fin m) ℝ) (x : Matrix (Fin m) (Fin k) ℝ)
      (gl : Matrix (Fin k) (Fin k) ℝ), IsUnit gh.det → IsUnit gl.det →
        frameEval (Φ ξ * frameChange gh x gl) (frameSubst σ f) = 0 :=
    (ae_ball_iff hDc).2 fun σ hσ => hinv σ (hDsub hσ) f hf'
  have : (ae lam).NeBot := ae_neBot.2 hne
  obtain ⟨ξ₀, hiso₀, hinj₀, h₀⟩ := (hiso.and (hinj.and hD)).exists
  have hzero : ∀ σ ∈ D, frameEval (σ * Φ ξ₀) f = 0 := by
    intro σ hσ
    have h := h₀ σ hσ 1 0 1 (by simp) (by simp)
    rwa [frameChange, Matrix.fromBlocks_one, Matrix.mul_one, frameEval_frameSubst] at h
  -- extend to the closure by continuity
  have hclosed : IsClosed {σ : Matrix (Fin N) (Fin N) ℝ | frameEval (σ * Φ ξ₀) f = 0} :=
    isClosed_eq (continuous_frameEval_mul (Φ ξ₀) f) continuous_const
  have hall : ∀ σ : Matrix (Fin N) (Fin N) ℝ, σ.transpose * J * σ = J →
      frameEval (σ * Φ ξ₀) f = 0 := fun σ hσ =>
    closure_minimal (fun τ hτ => hzero τ hτ) hclosed (hDd hσ)
  -- Witt's theorem
  obtain ⟨g, hg, hgΨ⟩ := exists_symplectic_map_of_isotropic hJ hdet hiso₀ hΨ hinj₀ hΨinj
  rw [← hgΨ]
  exact hall g hg

end RationalBilliards
