/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Strata.AbelianStratum

/-!
# Isomorphisms that may permute the zeros

Paper v14, tex 219–224.  The zeros of a surface of the stratum `H(κ)` have orders and no names: an
isomorphism of two surfaces is a `C¹` diffeomorphism that carries one form to the other and may
permute the zeros.

* (D) `PermHomeo σ α β B f`: `IsAffineHomeo` with a permutation `σ` of the zeros;
* (D) `PIso σ α β`: the two structures differ by a `C¹` diffeomorphism that permutes the zeros by
  `σ`; written out in `Sat20U.pIso_iff`.
-/

open Set Filter Topology Metric MeasureTheory Dynamics
open scoped ENNReal Manifold MatrixGroups Matrix Dynamics

namespace RationalBilliards
namespace Sat20U

set_option linter.unusedSectionVars false

variable {S₀ : Type} [TopologicalSpace S₀] [T2Space S₀] [CompactSpace S₀] [ConnectedSpace S₀]
  [bc : ChartedSpace ℂ S₀] [IsManifold 𝓘(ℝ, ℂ) ((⊤ : ℕ∞) : WithTop ℕ∞) S₀] {m : ℕ}
  {p₀ : Fin m → S₀} {κ : Fin m → ℕ}

/-- (D) `IsAffineHomeo` with a permutation `σ` of the zeros: `f` takes the zero `i` to the zero
`σ i`, it is a `C¹` diffeomorphism off the zeros and has the linear part `B` there -/
structure PermHomeo (σ : Equiv.Perm (Fin m)) (α β : TranslationStructure S₀ p₀ κ)
    (B : Matrix (Fin 2) (Fin 2) ℝ) (f : S₀ ≃ₜ S₀) : Prop where
  map_marked : ∀ i, f (p₀ i) = p₀ (σ i)
  smooth : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 f (range p₀)ᶜ
  smooth_symm : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 f.symm (range p₀)ᶜ
  form : ∀ x, x ∉ range p₀ → ∀ v : TangentSpace 𝓘(ℝ, ℂ) x,
    β.realCovector (f x) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f x v) = B.mulVec (α.realCovector x v)

namespace PermHomeo

variable {σ τ : Equiv.Perm (Fin m)} {α β δ : TranslationStructure S₀ p₀ κ}
  {B C : Matrix (Fin 2) (Fin 2) ℝ} {f g : S₀ ≃ₜ S₀}

lemma symm_marked (h : PermHomeo σ α β B f) (i : Fin m) : f.symm (p₀ i) = p₀ (σ⁻¹ i) := by
  rw [Homeomorph.symm_apply_eq, h.map_marked]
  exact congrArg p₀ (σ.apply_symm_apply i).symm

lemma notMem (h : PermHomeo σ α β B f) {x : S₀} (hx : x ∉ range p₀) : f x ∉ range p₀ := by
  rintro ⟨i, hi⟩
  exact hx ⟨σ⁻¹ i, by rw [← h.symm_marked, hi, f.symm_apply_apply]⟩

lemma symm_notMem (h : PermHomeo σ α β B f) {x : S₀} (hx : x ∉ range p₀) :
    f.symm x ∉ range p₀ := by
  rintro ⟨i, hi⟩
  exact hx ⟨σ i, by rw [← h.map_marked, hi, f.apply_symm_apply]⟩

lemma mdifferentiableAt (h : PermHomeo σ α β B f) {x : S₀} (hx : x ∉ range p₀) :
    MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f x :=
  (h.smooth.contMDiffAt ((isOpen_unmarked p₀).mem_nhds hx)).mdifferentiableAt one_ne_zero

lemma symm_mdifferentiableAt (h : PermHomeo σ α β B f) {x : S₀} (hx : x ∉ range p₀) :
    MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f.symm x :=
  (h.smooth_symm.contMDiffAt ((isOpen_unmarked p₀).mem_nhds hx)).mdifferentiableAt one_ne_zero

lemma of_affine (h : IsAffineHomeo α β B f) : PermHomeo 1 α β B f :=
  ⟨h.map_marked, h.smooth, h.smooth_symm, h.form⟩

lemma to_affine (h : PermHomeo 1 α β B f) : IsAffineHomeo α β B f :=
  ⟨h.map_marked, h.smooth, h.smooth_symm, h.form⟩

theorem trans (h : PermHomeo σ α β B f) (h' : PermHomeo τ β δ C g) :
    PermHomeo (τ * σ) α δ (C * B) (f.trans g) where
  map_marked i := by
    rw [Homeomorph.trans_apply, h.map_marked, h'.map_marked, Equiv.Perm.mul_apply]
  smooth := h'.smooth.comp h.smooth fun _ hx => h.notMem hx
  smooth_symm := h.smooth_symm.comp h'.smooth_symm fun _ hx => h'.symm_notMem hx
  form x hx v := by
    have e : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (f.trans g) x =
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) g (f x)).comp (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f x) :=
      mfderiv_comp x (h'.mdifferentiableAt (h.notMem hx)) (h.mdifferentiableAt hx)
    rw [e, ← Matrix.mulVec_mulVec, ← h.form x hx v]
    exact h'.form (f x) (h.notMem hx) _

theorem symm (h : PermHomeo σ α β B f) (hB : IsUnit B.det) :
    PermHomeo σ⁻¹ β α B⁻¹ f.symm where
  map_marked := h.symm_marked
  smooth := h.smooth_symm
  smooth_symm := h.smooth
  form x hx v := by
    have hy := h.symm_notMem hx
    have e : (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f (f.symm x)).comp
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f.symm x) = mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (id : S₀ → S₀) x := by
      rw [← mfderiv_comp x (h.mdifferentiableAt hy) (h.symm_mdifferentiableAt hx)]
      congr 1
      exact funext f.apply_symm_apply
    have e1 := h.form _ hy (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f.symm x v)
    have e2 : ∀ y, y = x → ∀ w : ℂ, β.realCovector y w = β.realCovector x w := by
      rintro y rfl w; rfl
    have e3 : (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f (f.symm x) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f.symm x v) : ℂ) =
        v := by
      have := congrArg (fun L : ℂ →L[ℝ] ℂ => L v) e
      rw [mfderiv_id] at this
      exact this
    have e4 : β.realCovector x v = B.mulVec (α.realCovector (f.symm x)
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f.symm x v)) := by
      rw [← e1]
      refine Eq.trans ?_ (e2 _ (f.apply_symm_apply x) _).symm
      exact congrArg (fun w : ℂ => β.realCovector x w) e3.symm
    rw [e4, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hB, Matrix.one_mulVec]

lemma symm_one (h : PermHomeo σ α β 1 f) : PermHomeo σ⁻¹ β α 1 f.symm := by
  have := h.symm (by simp)
  rwa [inv_one] at this

lemma trans_one (h : PermHomeo σ α β 1 f) (h' : PermHomeo τ β δ 1 g) :
    PermHomeo (τ * σ) α δ 1 (f.trans g) := by
  have := h.trans h'
  rwa [one_mul] at this

end PermHomeo

/-- (D) the two structures differ by a `C¹` diffeomorphism that permutes the zeros by `σ` -/
def PIso (σ : Equiv.Perm (Fin m)) (α β : TranslationStructure S₀ p₀ κ) : Prop :=
  ∃ f, PermHomeo σ α β 1 f

section PIso

variable {σ τ : Equiv.Perm (Fin m)} {α β δ : TranslationStructure S₀ p₀ κ}

lemma pIso_one : PIso 1 α β ↔ α.IsMarkedDiffeoEquiv β := by
  rw [isMarkedDiffeoEquiv_iff]
  exact ⟨fun ⟨f, h⟩ => ⟨f, h.to_affine⟩, fun ⟨f, h⟩ => ⟨f, .of_affine h⟩⟩

lemma PIso.symm (h : PIso σ α β) : PIso σ⁻¹ β α := by
  obtain ⟨f, h⟩ := h; exact ⟨_, h.symm_one⟩

lemma PIso.trans (h : PIso σ α β) (h' : PIso τ β δ) : PIso (τ * σ) α δ := by
  obtain ⟨f, h⟩ := h; obtain ⟨g, h'⟩ := h'; exact ⟨_, h.trans_one h'⟩

lemma PIso.congr_left (h : PIso σ α β) (h' : α.IsMarkedDiffeoEquiv δ) : PIso σ δ β := by
  simpa using (pIso_one.2 h'.symm).trans h

lemma PIso.congr_right (h : PIso σ α β) (h' : β.IsMarkedDiffeoEquiv δ) : PIso σ α δ := by
  simpa using h.trans (pIso_one.2 h')

/-- two partners under the same permutation are the same surface -/
lemma PIso.unique (h : PIso σ α β) (h' : PIso σ α δ) : β.IsMarkedDiffeoEquiv δ := by
  have := h.symm.trans h'
  rw [mul_inv_cancel] at this
  exact pIso_one.1 this

end PIso

end Sat20U
end RationalBilliards
