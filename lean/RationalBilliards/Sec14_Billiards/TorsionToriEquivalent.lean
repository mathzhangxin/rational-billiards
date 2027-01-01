/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec14_Billiards.TorusTorsionPoints
import RationalBilliards.Sec14_Billiards.CylinderDescriptions

/-!
# Two tori of one lattice, marked at the points of order dividing `n`

Two marked surfaces that are both the torus `ℝ²/Λ` marked at its points of order dividing `n`
(`IsTorusN`) have the same cylinders: the map induced by the identity of the plane carries closed
geodesics to closed geodesics (`IsTorusN.exists_geoEquiv`), so the numbers `N_X(L)` agree
(`IsTorusN.cylCount_congr`).

No `sorry`, no axiom.
-/

open Set Filter Topology Function Dynamics
open scoped Manifold

namespace RationalBilliards
namespace Sat18Cnt

open Sat13 Sat18

variable {v₁ v₂ : EuclideanSpace ℝ (Fin 2)}
  {S₀ : Type} [TopologicalSpace S₀] [T2Space S₀] [CompactSpace S₀] [ConnectedSpace S₀]
  [ChartedSpace ℂ S₀] [IsManifold 𝓘(ℝ, ℂ) ((⊤ : ℕ∞) : WithTop ℕ∞) S₀] {m : ℕ}
  {p₀ : Fin m → S₀} {κ : Fin m → ℕ}
  {T₀ : Type} [TopologicalSpace T₀] [T2Space T₀] [CompactSpace T₀] [ConnectedSpace T₀]
  [ChartedSpace ℂ T₀] [IsManifold 𝓘(ℝ, ℂ) ((⊤ : ℕ∞) : WithTop ℕ∞) T₀] {m' : ℕ}
  {q₀ : Fin m' → T₀} {κ' : Fin m' → ℕ}
  {α : TranslationStructure S₀ p₀ κ} {β : TranslationStructure T₀ q₀ κ'}
  {P : ℂ → S₀} {P' : ℂ → T₀} {n : ℕ}

/-- the map induced by the identity of the plane -/
lemma IsTorusN.exists_homeo (h : IsTorusN α v₁ v₂ P n) (h' : IsTorusN β v₁ v₂ P' n) :
    ∃ f : S₀ ≃ₜ T₀, (∀ z, f (P z) = P' z) ∧ ∀ z, f.symm (P' z) = P z := by
  have e1 : ∀ z, P' (surjInv h.surj (P z)) = P' z := fun z =>
    (h'.fiber _ _).2 ((h.fiber _ _).1 (surjInv_eq h.surj (P z)))
  have e2 : ∀ z, P (surjInv h'.surj (P' z)) = P z := fun z =>
    (h.fiber _ _).2 ((h'.fiber _ _).1 (surjInv_eq h'.surj (P' z)))
  have q1 := h.opn.isQuotientMap h.cont h.surj
  have q2 := h'.opn.isQuotientMap h'.cont h'.surj
  refine ⟨⟨⟨fun x => P' (surjInv h.surj x), fun y => P (surjInv h'.surj y), fun x => ?_,
    fun y => ?_⟩, ?_, ?_⟩, e1, e2⟩
  · obtain ⟨z, rfl⟩ := h.surj x
    show P (surjInv h'.surj (P' (surjInv h.surj (P z)))) = P z
    rw [e1, e2]
  · obtain ⟨z, rfl⟩ := h'.surj y
    show P' (surjInv h.surj (P (surjInv h'.surj (P' z)))) = P' z
    rw [e2, e1]
  · exact q1.continuous_iff.2 (h'.cont.congr fun z => (e1 z).symm)
  · exact q2.continuous_iff.2 (h.cont.congr fun z => (e2 z).symm)

/-- geodesics are images of straight lines, for both tori -/
lemma IsTorusN.map_geo (h : IsTorusN α v₁ v₂ P n) (h' : IsTorusN β v₁ v₂ P' n) {f : S₀ → T₀}
    (hf : ∀ z, f (P z) = P' z) {γ : ℝ → S₀} {v : ℂ} (hg : Sat18.IsGeo α γ v) :
    Sat18.IsGeo β (fun t => f (γ t)) v := by
  have hγ : IsGeo α γ v := ⟨continuous_iff_continuousAt.2 fun t => (hg t).diff.continuousAt,
    fun t => (hg t).avoid, fun t => (hg t).diff, fun t => (hg t).vel⟩
  obtain ⟨z, hz⟩ := h.surj (γ 0)
  have e : (fun t => f (γ t)) = fun t : ℝ => P' (z + t * v) := funext fun t => by
    rw [h.geo_eq hγ hz.symm t, hf]
  rw [e]
  refine fun t => ⟨fun ht => ?_, h'.mdiff z v t, h'.vel z v t⟩
  refine hγ.notMem t ?_
  rw [h.geo_eq hγ hz.symm t]
  exact (h.marked _).2 ((h'.marked _).1 ht)

/-- **two tori of one lattice, marked at their points of order dividing `n`, have the same
geodesics** -/
theorem IsTorusN.exists_geoEquiv (h : IsTorusN α v₁ v₂ P n) (h' : IsTorusN β v₁ v₂ P' n) :
    ∃ f : S₀ ≃ₜ T₀, GeoEquiv α β f (LinearEquiv.refl ℝ ℂ) := by
  obtain ⟨f, h1, h2⟩ := h.exists_homeo h'
  exact ⟨f, fun _ _ hγ => h.map_geo h' h1 hγ, fun _ _ hγ => h'.map_geo h h2 hγ⟩

/-- **they have the same number of cylinders of circumference at most `L`** -/
theorem IsTorusN.cylCount_congr (h : IsTorusN α v₁ v₂ P n) (h' : IsTorusN β v₁ v₂ P' n) (L : ℝ) :
    cylCount α L = cylCount β L := by
  obtain ⟨f, h1⟩ := h.exists_geoEquiv h'
  rw [Sat18Cnt.cylCount_eq, Sat18Cnt.cylCount_eq, ← h1.cylEquiv.injective.encard_image]
  have hn : ∀ C, ‖cvec (h1.cylEquiv C)‖ = ‖cvec C‖ := fun C => by
    rcases h1.cvec_cylEquiv C with h2 | h2
    · exact congrArg _ h2
    · exact (congrArg _ h2).trans (norm_neg _)
  congr 1
  ext C
  constructor
  · rintro ⟨C, hC, rfl⟩
    rw [mem_ofPred_eq, hn]; exact hC
  · intro hC
    refine ⟨h1.cylEquiv.symm C, ?_, Equiv.apply_symm_apply _ _⟩
    have h3 := hn (h1.cylEquiv.symm C)
    rw [Equiv.apply_symm_apply] at h3
    rw [mem_ofPred_eq, ← h3]; exact hC

end Sat18Cnt
end RationalBilliards
