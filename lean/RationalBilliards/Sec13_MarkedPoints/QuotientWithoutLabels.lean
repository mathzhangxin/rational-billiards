/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec13_MarkedPoints.QuotientDetermined
import RationalBilliards.Sec01_Theorems.CylinderCountingUnlabelled

/-!
# The quotient of a triple cover does not depend on the names of the zeros

Paper v14, tex 5117–5128: "The quotient of `Ỹ` by this group … is a marked surface `q(Ỹ)`."  The
zeros of the paper have no names.  If two triple covers are isomorphic by a map that permutes the
zeros by `σ`, the two surfaces below are isomorphic by a map that permutes the obstacles by `σ`:

* `IsTripleCover.pIso`; `Covers.uproj_eq`: the point of the stratum without names below a surface
  depends only on the point of the stratum without names above;
* `exists_cyl_perm`: such an isomorphism carries cylinders to cylinders with the same core vectors.

No `sorry`, no axiom.
-/

open Set Filter Topology Dynamics
open scoped Manifold MatrixGroups

namespace RationalBilliards
namespace Sec13

open Sat20U Sat21

section Cover

variable {T₀ S₀ : Type} [TopologicalSpace T₀] [T2Space T₀] [CompactSpace T₀] [ConnectedSpace T₀]
  [ChartedSpace ℂ T₀] [IsManifold 𝓘(ℝ, ℂ) ((⊤ : ℕ∞) : WithTop ℕ∞) T₀]
  [TopologicalSpace S₀] [T2Space S₀] [CompactSpace S₀] [ConnectedSpace S₀]
  [ChartedSpace ℂ S₀] [IsManifold 𝓘(ℝ, ℂ) ((⊤ : ℕ∞) : WithTop ℕ∞) S₀] {m : ℕ}
  {q₀ : Fin m → T₀} {p₀ : Fin m → S₀} {κ : Fin m → ℕ}
  {α' β' : TranslationStructure T₀ q₀ (upOrder κ)} {α₁ α₂ : TranslationStructure S₀ p₀ κ}
  {π₁ π₂ : T₀ → S₀} {τ₁ τ₂ : T₀ ≃ₜ T₀} {σ : Equiv.Perm (Fin m)} {f : T₀ ≃ₜ T₀}

/-- a map of the quotient is `C¹` where its composition with the cover is -/
lemma IsTripleCover.contMDiffAt_of_comp (h : IsTripleCover α' α₁ π₁ τ₁) {φ : S₀ → S₀} {F : T₀ → S₀}
    (hφ : ∀ x, φ (π₁ x) = F x) {x : T₀} (hx : x ∉ range q₀)
    (hF : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 F x) : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 φ (π₁ x) := by
  have hloc := h.isLocalDiffeomorphAt hx
  have hinv : hloc.localInverse (π₁ x) = x :=
    hloc.localInverse_left_inv hloc.localInverse_mem_target
  have h1 : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 hloc.localInverse (π₁ x) :=
    hloc.contMDiffOn_localInverse.contMDiffAt
      (hloc.localInverse_open_source.mem_nhds hloc.localInverse_mem_source)
  have h2 : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 (F ∘ hloc.localInverse) (π₁ x) :=
    ContMDiffAt.comp (I' := 𝓘(ℝ, ℂ)) (π₁ x) (by rw [hinv]; exact hF) h1
  refine h2.congr_of_eventuallyEq ?_
  filter_upwards [hloc.localInverse_open_source.mem_nhds hloc.localInverse_mem_source] with y hy
  rw [Function.comp_apply, ← hφ, hloc.localInverse_right_inv hy]

/-- the deck group of the second cover, carried to the first -/
lemma IsDeckThree.conj_perm (h : IsDeckThree β' τ₂) (hf : PermHomeo σ α' β' 1 f) :
    IsDeckThree α' ((f.trans τ₂).trans f.symm) where
  aut := by
    have h1 := (hf.trans_one (PermHomeo.of_affine h.aut)).trans_one hf.symm_one
    rw [one_mul, inv_mul_cancel] at h1
    exact h1.to_affine
  cube x := by simp [h.cube]
  ne := by
    obtain ⟨x, hx⟩ := h.ne
    exact ⟨f.symm x, by simpa using hx⟩

/-- **isomorphic triple covers have isomorphic quotients, with the same permutation of the names**
(tex 5117–5128) -/
theorem IsTripleCover.pIso [Nonempty (Fin m)] (h₁ : IsTripleCover α' α₁ π₁ τ₁)
    (h₂ : IsTripleCover β' α₂ π₂ τ₂) (hf : PermHomeo σ α' β' 1 f) : PIso σ α₁ α₂ := by
  -- the deck groups agree, so the fibres do
  wlog hτ : (f.trans τ₂).trans f.symm = τ₁ generalizing τ₂
  · refine this h₂.symm ?_
    rcases h₁.deck.eq_or_eq (h₂.deck.conj_perm hf) with e | e
    · exact absurd e hτ
    · have e2 := congrArg Homeomorph.symm e
      rw [Homeomorph.symm_symm] at e2
      rw [← e2]; rfl
  have hc : ∀ x, f (τ₁ x) = τ₂ (f x) := fun x => by
    rw [← hτ]; simp
  have hfib : ∀ x y, π₁ x = π₁ y ↔ π₂ (f x) = π₂ (f y) := fun x y => by
    rw [h₁.fibre, h₂.fibre, ← hc, ← hc, f.injective.eq_iff, f.injective.eq_iff,
      f.injective.eq_iff]
  let φ : S₀ → S₀ := fun z => π₂ (f (Function.surjInv h₁.surjective z))
  let ψ : S₀ → S₀ := fun z => π₁ (f.symm (Function.surjInv h₂.surjective z))
  have hφ : ∀ x, φ (π₁ x) = (π₂ ∘ f) x := fun x =>
    (hfib _ _).1 (Function.surjInv_eq h₁.surjective (π₁ x))
  have hψ : ∀ x, ψ (π₂ x) = (π₁ ∘ f.symm) x := fun x => (hfib _ _).2 (by
    rw [f.apply_symm_apply, f.apply_symm_apply]
    exact Function.surjInv_eq h₂.surjective (π₂ x))
  have hφc : Continuous φ := h₁.isQuotientMap.continuous_iff.2 (by
    rw [show φ ∘ π₁ = π₂ ∘ f from funext hφ]; exact h₂.continuous.comp f.continuous)
  have hψc : Continuous ψ := h₂.isQuotientMap.continuous_iff.2 (by
    rw [show ψ ∘ π₂ = π₁ ∘ f.symm from funext hψ]; exact h₁.continuous.comp f.symm.continuous)
  let Φ : S₀ ≃ₜ S₀ :=
    { toFun := φ
      invFun := ψ
      left_inv := fun z => by
        obtain ⟨x, rfl⟩ := h₁.surjective z
        rw [hφ, Function.comp_apply, hψ, Function.comp_apply, f.symm_apply_apply]
      right_inv := fun z => by
        obtain ⟨x, rfl⟩ := h₂.surjective z
        rw [hψ, Function.comp_apply, hφ, Function.comp_apply, f.apply_symm_apply]
      continuous_toFun := hφc
      continuous_invFun := hψc }
  have hreg₁ : ∀ x, π₁ x ∉ range p₀ → x ∉ range q₀ := by
    rintro _ hx ⟨i, rfl⟩; exact hx ⟨i, (h₁.map_marked i).symm⟩
  have hreg₂ : ∀ x, π₂ x ∉ range p₀ → x ∉ range q₀ := by
    rintro _ hx ⟨i, rfl⟩; exact hx ⟨i, (h₂.map_marked i).symm⟩
  have cf : ∀ x, x ∉ range q₀ → ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 (π₂ ∘ f) x := fun x hx =>
    ContMDiffAt.comp (I' := 𝓘(ℝ, ℂ)) x (h₂.contMDiffAt (hf.notMem hx)) hf.c1.1.contMDiffAt
  refine ⟨Φ, fun i => ?_, ?_, ?_, ?_⟩
  · show φ (p₀ i) = p₀ (σ i)
    rw [← h₁.map_marked i, hφ, Function.comp_apply, hf.map_marked, h₂.map_marked]
  · intro z hz
    obtain ⟨x, rfl⟩ := h₁.surjective z
    exact (h₁.contMDiffAt_of_comp hφ (hreg₁ x hz) (cf x (hreg₁ x hz))).contMDiffWithinAt
  · intro z hz
    obtain ⟨x, rfl⟩ := h₂.surjective z
    have hx := hreg₂ x hz
    exact (h₂.contMDiffAt_of_comp hψ hx (ContMDiffAt.comp (I' := 𝓘(ℝ, ℂ)) x
      (h₁.contMDiffAt (hf.symm_notMem hx)) hf.symm_one.c1.1.contMDiffAt)).contMDiffWithinAt
  · intro z hz v
    obtain ⟨x, rfl⟩ := h₁.surjective z
    have hx := hreg₁ x hz
    -- write `v = Dπ₁ w`
    have hsurj : Function.Surjective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) π₁ x) := by
      let _ : FiniteDimensional ℝ (TangentSpace 𝓘(ℝ, ℂ) x) :=
        inferInstanceAs (FiniteDimensional ℝ ℂ)
      let _ : FiniteDimensional ℝ (TangentSpace 𝓘(ℝ, ℂ) (π₁ x)) :=
        inferInstanceAs (FiniteDimensional ℝ ℂ)
      exact ((mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) π₁ x).toLinearMap.linearEquivOfInjective
        (h₁.mfderiv_inj hx) rfl).surjective
    obtain ⟨w, rfl⟩ := hsurj v
    have d1 := (h₁.contMDiffAt hx).mdifferentiableAt one_ne_zero
    have d2 := (h₁.contMDiffAt_of_comp hφ hx (cf x hx)).mdifferentiableAt one_ne_zero
    have d3 := hf.mdifferentiableAt hx
    have d4 := (h₂.contMDiffAt (hf.notMem hx)).mdifferentiableAt one_ne_zero
    have e : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (φ ∘ π₁) x =
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ (π₁ x)).comp (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) π₁ x) :=
      mfderiv_comp x d2 d1
    have e' : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (π₂ ∘ f) x =
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) π₂ (f x)).comp (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f x) :=
      mfderiv_comp x d4 d3
    have key : ∀ (g : T₀ → S₀), g = φ ∘ π₁ → ∀ w : ℂ,
        α₂.realCovector (g x) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) g x w) = α₂.realCovector (φ (π₁ x))
          (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ (π₁ x) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) π₁ x w)) := by
      rintro g rfl w; rw [e]; rfl
    refine (key (π₂ ∘ f) (funext fun x => (hφ x).symm) w).symm.trans ?_
    have a1 := h₂.form _ (hf.notMem hx) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f x w)
    have a2 := hf.form x hx w
    rw [Matrix.one_mulVec] at a2 ⊢
    rw [h₁.form x hx, ← a2, ← a1, e']
    rfl

end Cover

section Setting

open Moduli

variable {g m : ℕ} {κ : Fin m → ℕ}
  {X : Type} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X] [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ} [hS : IsAbelianStratum g κ A]
  {X' : Type} [TopologicalSpace X'] [T2Space X'] [LocallyCompactSpace X']
  [SecondCountableTopology X'] [MeasurableSpace X'] [BorelSpace X']
  [ChartedSpace (PeriodSpace (abelianPeriodDim (upGenus g m) m)) X']
  [MulAction SL(2, ℝ) X'] [MulAction {r : ℝ // 0 < r} X'] {A' : X' → ℝ}
  [hS' : IsAbelianStratum (upGenus g m) (upOrder κ) A']
  {𝔐 : SurfaceModel g κ A} {𝔐' : SurfaceModel (upGenus g m) (upOrder κ) A'}

/-- **the surface below depends only on the surface above, without names of the zeros** -/
theorem Covers.uproj_eq {y y' : unitAreaLocus A'} {z z' : unitAreaLocus A} (h : Covers 𝔐 𝔐' y z)
    (h' : Covers 𝔐 𝔐' y' z') (e : uproj 𝔐' y = uproj 𝔐' y') : uproj 𝔐 z = uproj 𝔐 z' := by
  have : Nonempty (Fin m) := ⟨⟨0, hS.admissible.2.1⟩⟩
  obtain ⟨σ, f, hf⟩ := (uproj_eq_iff 𝔐').1 e
  obtain ⟨π, τ, hc⟩ := h
  obtain ⟨π', τ', hc'⟩ := h'
  exact (uproj_eq_iff 𝔐).2 ⟨σ, hc.pIso hc' hf⟩

end Setting

end Sec13

namespace Sat21

open Sat18Cnt Sat20U Sat19 Sat18

variable {S₀ : Type} [TopologicalSpace S₀] [T2Space S₀] [CompactSpace S₀] [ConnectedSpace S₀]
  [ChartedSpace ℂ S₀] [IsManifold 𝓘(ℝ, ℂ) ((⊤ : ℕ∞) : WithTop ℕ∞) S₀] {m : ℕ}
  {p₀ : Fin m → S₀} {κ : Fin m → ℕ} {α β : TranslationStructure S₀ p₀ κ} {σ : Equiv.Perm (Fin m)}

/-- the core vector of a cylinder, for the two descriptions of cylinders -/
lemma cylEquiv_vec (α : TranslationStructure S₀ p₀ κ) (C : Sat18.Cyl α) :
    (cylEquiv α C).vec = Sat18.cvec C ∨ (cylEquiv α C).vec = -Sat18.cvec C := by
  obtain ⟨q, rfl⟩ := Sat18.cyl_surjective C
  have h1 : (cylEquiv α (Sat18.cyl q)).vec = q.c ∨ (cylEquiv α (Sat18.cyl q)).vec = -q.c :=
    mkCyl_vec q.ne (mem_core_of q)
  rcases h1 with h1 | h1 <;> rcases Sat18.cvec_cyl q with h2 | h2 <;> rw [h1, h2] <;> simp

/-- **an isomorphism that permutes the marked points carries cylinders to cylinders with the same
core vectors, up to sign** -/
theorem exists_cyl_perm (h : PIso σ α β) : ∃ e : Cylinder α ≃ Cylinder β,
    ∀ c, c.vec = (e c).vec ∨ c.vec = -(e c).vec := by
  obtain ⟨f, h⟩ := h
  have h1 : GeoEquiv α β f (LinearEquiv.refl ℝ ℂ) :=
    ⟨fun _ _ hγ => geo_perm h hγ, fun _ _ hγ => geo_perm h.symm_one hγ⟩
  refine ⟨((cylEquiv α).symm.trans h1.cylEquiv).trans (cylEquiv β), fun c => ?_⟩
  obtain ⟨C, rfl⟩ := (cylEquiv α).surjective c
  simp only [Equiv.trans_apply, Equiv.symm_apply_apply]
  have h2 : cvec (h1.cylEquiv C) = cvec C ∨ cvec (h1.cylEquiv C) = -cvec C := h1.cvec_cylEquiv C
  rcases cylEquiv_vec α C with a | a <;> rcases cylEquiv_vec β (h1.cylEquiv C) with b | b <;>
    rcases h2 with c | c <;> rw [a, b, c] <;> simp

end Sat21
end RationalBilliards
