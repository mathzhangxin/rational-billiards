/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec13_MarkedPoints.TripleCoverArea

/-!
# Section 13: a point of the stratum with the surface `X̃` covers `X`

`section13` (`Sat18TopProp`) starts from `Covers`: a point `x'` of an ordinary stratum whose surface
is a cyclic triple cover of that of `x`.  Here this is reduced to "`X̃` belongs to an ordinary
stratum" (tex 5104–5105): a surface `X̃` of area one is constructed for every `x`
(`exists_tripleCover`, `IsTripleCover.flatArea_eq`), and if a point `z` of a stratum has this
surface
(`Realizes`), then `z` covers `x` (`covers_of_realizes`).

That every translation surface occurs in the stratum of its genus and its orders is a property of a
stratum that the class `IsAbelianStratum` does not state (it describes the surfaces of `X` near each
of its points, and `X` may be one component).  So the results of this file take a point `z` with
`Realizes`.  For every marked translation surface of area one there is such a point, in a
constructed component of its stratum: `Sat19.strataFacts` in `Sec01_Theorems/SurfacesInStrata.lean`.

No `sorry`, no axiom.
-/

open MeasureTheory Set Filter Topology Dynamics
open scoped MatrixGroups BoundedContinuousFunction ENNReal Manifold

namespace RationalBilliards
namespace Sec13

open Sat11Top Sat12Com Cx Sat13 Moduli

set_option linter.unusedSectionVars false

/-- (D) the translation surface `(T₀, q₀, β)` is the surface of the point `z` of the stratum: a
homeomorphism that matches the marked points in their order, is a `C¹` diffeomorphism off them, and
carries one form to the other -/
def Realizes {g m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
    [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X] [MulAction SL(2, ℝ) X]
    [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ} [IsAbelianStratum g κ A] (𝔐 : SurfaceModel g κ A)
    (z : X) {T₀ : Type} [TopologicalSpace T₀] [T2Space T₀] [CompactSpace T₀] [ConnectedSpace T₀]
    [ChartedSpace ℂ T₀] [IsManifold 𝓘(ℝ, ℂ) ((⊤ : ℕ∞) : WithTop ℕ∞) T₀] {q₀ : Fin m → T₀}
    (β : TranslationStructure T₀ q₀ κ) : Prop :=
  ∃ Φ : 𝔐.S₀ ≃ₜ T₀, (∀ i, Φ (𝔐.p₀ i) = q₀ i) ∧
    ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 Φ (range 𝔐.p₀)ᶜ ∧
    ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 Φ.symm (range q₀)ᶜ ∧
    ∀ x, x ∉ range 𝔐.p₀ → ∀ v : TangentSpace 𝓘(ℝ, ℂ) x,
      β.realCovector (Φ x) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Φ x v) = (𝔐.α z).realCovector x v

section Transport

variable {T₀ T₁ S₀ : Type} [TopologicalSpace T₀] [T2Space T₀] [CompactSpace T₀] [ConnectedSpace T₀]
  [ChartedSpace ℂ T₀] [IsManifold 𝓘(ℝ, ℂ) ((⊤ : ℕ∞) : WithTop ℕ∞) T₀]
  [TopologicalSpace T₁] [T2Space T₁] [CompactSpace T₁] [ConnectedSpace T₁]
  [ChartedSpace ℂ T₁] [IsManifold 𝓘(ℝ, ℂ) ((⊤ : ℕ∞) : WithTop ℕ∞) T₁]
  [TopologicalSpace S₀] [T2Space S₀] [CompactSpace S₀] [ConnectedSpace S₀]
  [ChartedSpace ℂ S₀] [IsManifold 𝓘(ℝ, ℂ) ((⊤ : ℕ∞) : WithTop ℕ∞) S₀] {m : ℕ}
  {q₀ : Fin m → T₀} {q₁ : Fin m → T₁} {p₀ : Fin m → S₀} {κ : Fin m → ℕ}
  {β : TranslationStructure T₀ q₀ (upOrder κ)} {γ : TranslationStructure T₁ q₁ (upOrder κ)}
  {α : TranslationStructure S₀ p₀ κ} {π : T₀ → S₀} {τ : T₀ ≃ₜ T₀}

/-- a triple cover seen on an isomorphic surface -/
theorem IsTripleCover.transport (h : IsTripleCover β α π τ) (Φ : T₁ ≃ₜ T₀)
    (h1 : ∀ i, Φ (q₁ i) = q₀ i) (h2 : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 Φ (range q₁)ᶜ)
    (h3 : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 Φ.symm (range q₀)ᶜ)
    (h4 : ∀ x, x ∉ range q₁ → ∀ v : TangentSpace 𝓘(ℝ, ℂ) x,
      β.realCovector (Φ x) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Φ x v) = γ.realCovector x v) :
    IsTripleCover γ α (fun x => π (Φ x)) ((Φ.trans τ).trans Φ.symm) := by
  have hn : ∀ x, x ∉ range q₁ → Φ x ∉ range q₀ := fun x hx ⟨i, hi⟩ =>
    hx ⟨i, Φ.injective ((h1 i).trans hi)⟩
  have hn' : ∀ y, y ∉ range q₀ → Φ.symm y ∉ range q₁ := fun y hy ⟨i, hi⟩ =>
    hy ⟨i, by rw [← h1, hi, Φ.apply_symm_apply]⟩
  have c2 : ∀ x, x ∉ range q₁ → ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 Φ x := fun x hx =>
    h2.contMDiffAt ((isOpen_unmarked q₁).mem_nhds hx)
  have c3 : ∀ y, y ∉ range q₀ → ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 Φ.symm y := fun y hy =>
    h3.contMDiffAt ((isOpen_unmarked q₀).mem_nhds hy)
  -- the conjugate of an automorphism
  have hc : ∀ g : T₀ ≃ₜ T₀, IsAffineHomeo β β 1 g → ∀ x, x ∉ range q₁ →
      ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 (fun x => Φ.symm (g (Φ x))) x := fun g hg x hx =>
    ContMDiffAt.comp (g := Φ.symm) (f := fun x => g (Φ x)) x (c3 _ (hg.notMem (hn x hx)))
      (ContMDiffAt.comp (g := g) (f := Φ) x (hg.smooth.contMDiffAt
        ((isOpen_unmarked q₀).mem_nhds (hn x hx))) (c2 x hx))
  exact
    { continuous := h.continuous.comp Φ.continuous
      surjective := h.surjective.comp Φ.surjective
      map_marked := fun i => by rw [h1, h.map_marked]
      deck :=
        { aut :=
            { map_marked := fun i => by
                change Φ.symm (τ (Φ (q₁ i))) = _
                rw [h1, h.deck.aut.map_marked, ← h1, Φ.symm_apply_apply]
              smooth := fun x hx => (hc τ h.deck.aut x hx).contMDiffWithinAt
              smooth_symm := fun x hx => (hc τ.symm h.deck.symm.aut x hx).contMDiffWithinAt
              form := fun x hx v => by
                have hy := h.deck.aut.notMem (hn x hx)
                have hz := hn' _ hy
                set z := Φ.symm (τ (Φ x)) with hzd
                have e0 : Φ z = τ (Φ x) := Φ.apply_symm_apply _
                have d1 := HD.comp (g := Φ) (f := fun x => Φ.symm (τ (Φ x))) (x := x)
                  (HD.of_contMDiffAt (c2 z hz)) (HD.of_contMDiffAt (hc τ h.deck.aut x hx))
                have d2 := (HD.of_contMDiffAt (h.deck.aut.smooth.contMDiffAt
                  ((isOpen_unmarked q₀).mem_nhds (hn x hx)))).comp (HD.of_contMDiffAt (c2 x hx))
                have d3 := d1.unique (d2.congr (Eventually.of_forall fun u =>
                  Φ.apply_symm_apply (τ (Φ u))))
                have e1 := h4 z hz (dm (fun x => Φ.symm (τ (Φ x))) x v)
                have e2 := h.deck.aut.form (Φ x) (hn x hx) (dm Φ x v)
                rw [Matrix.one_mulVec] at e2 ⊢
                refine e1.symm.trans ?_
                have e3 : (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Φ z : ℂ →L[ℝ] ℂ)
                    (dm (fun x => Φ.symm (τ (Φ x))) x v) = dm τ (Φ x) (dm Φ x v) :=
                  congrArg (fun L : ℂ →L[ℝ] ℂ => L v) d3
                refine Eq.trans ?_ (e2.trans (h4 x hx v))
                have e4 : ∀ (y y' : T₀) (a a' : ℂ), y = y' → a = a' →
                    β.realCovector y a = β.realCovector y' a' := by
                  rintro y _ a _ rfl rfl; rfl
                exact e4 _ _ _ _ e0 e3 }
          cube := fun x => by
            change Φ.symm (τ (Φ (Φ.symm (τ (Φ (Φ.symm (τ (Φ x)))))))) = x
            rw [Φ.apply_symm_apply, Φ.apply_symm_apply, h.deck.cube, Φ.symm_apply_apply]
          ne := by
            obtain ⟨y, hy⟩ := h.deck.ne
            refine ⟨Φ.symm y, fun e => hy ?_⟩
            change Φ.symm (τ (Φ (Φ.symm y))) = _ at e
            rw [Φ.apply_symm_apply] at e
            exact Φ.symm.injective e }
      fibre := fun x y => by
        rw [h.fibre]
        have e1 : ∀ u, y = Φ.symm u ↔ Φ y = u := fun u =>
          ⟨fun e => by rw [e, Φ.apply_symm_apply], fun e => by rw [← e, Φ.symm_apply_apply]⟩
        change _ ↔ y = x ∨ y = Φ.symm (τ (Φ x)) ∨ y = Φ.symm (τ (Φ (Φ.symm (τ (Φ x)))))
        rw [Φ.apply_symm_apply, e1, e1, Φ.injective.eq_iff]
      free := fun x hx e => h.free _ (hn x hx) (by
        change Φ.symm (τ (Φ x)) = x at e
        rw [← Φ.apply_symm_apply (τ (Φ x)), e])
      smooth := fun x hx => (ContMDiffAt.comp (g := π) (f := Φ) x (h.smooth.contMDiffAt
        ((isOpen_unmarked q₀).mem_nhds (hn x hx))) (c2 x hx)).contMDiffWithinAt
      form := fun x hx v => by
        have d1 := (HD.of_contMDiffAt (h.smooth.contMDiffAt
          ((isOpen_unmarked q₀).mem_nhds (hn x hx)))).comp (HD.of_contMDiffAt (c2 x hx))
        rw [← h4 x hx v, ← h.form _ (hn x hx)]
        exact congrArg (fun L : ℂ →L[ℝ] ℂ => α.realCovector (π (Φ x)) (L v)) d1.dm_eq }

end Transport

section Stratum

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
  {T₀ : Type} [TopologicalSpace T₀] [T2Space T₀] [CompactSpace T₀] [ConnectedSpace T₀]
  [ChartedSpace ℂ T₀] [IsManifold 𝓘(ℝ, ℂ) ((⊤ : ℕ∞) : WithTop ℕ∞) T₀] {q₀ : Fin m → T₀}
  {β : TranslationStructure T₀ q₀ (upOrder κ)} {τ : T₀ ≃ₜ T₀}

/-- **a point of a stratum whose surface is a triple cover of `X` covers `X`**, and has area one -/
theorem covers_of_realizes {x : unitAreaLocus A} {π : T₀ → 𝔐.S₀}
    (h : IsTripleCover β (𝔐.α (x : X)) π τ) {z : X'} (hz : Realizes 𝔐' z β) :
    ∃ x' : unitAreaLocus A', (x' : X') = z ∧ Covers 𝔐 𝔐' x' x := by
  obtain ⟨Φ, h1, h2, h3, h4⟩ := hz
  have hc := h.transport (γ := 𝔐'.α z) Φ h1 h2 h3 h4
  have h5 := hc.flatArea_eq
  rw [Sat13.flatArea_eq, Sat13.flatArea_eq, show A x = 1 from x.2, ENNReal.ofReal_one,
    ENNReal.ofReal_eq_one] at h5
  exact ⟨⟨z, h5⟩, rfl, _, _, hc⟩

end Stratum

end Sec13
end RationalBilliards
