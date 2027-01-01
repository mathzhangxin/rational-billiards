/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Axioms.External

/-!
# Section 13.1: the cyclic cover of a marked surface

Section 13 (tex 5070–5275) reduces surfaces with regular marked points to surfaces in ordinary
strata.  A marked surface with `m` obstacles of orders `κ : Fin m → ℕ`, a regular marked point
having order zero, is a point of a stratum of the class `IsAbelianStratum g κ A`, which allows
`κ i = 0`.  This file has the definitions of Section 13.1 (tex 5094–5113):

* `exists_monodromy`: "send … the puncture loops to `1, -1` in pairs, with one triple `1, 1, 1` if
  `|Σ|` is odd.  The relation holds and the homomorphism is surjective" (tex 5097–5100), proved;
* `IsDeckThree α τ`: `τ` generates a "group of order three of translation automorphisms … fixing
  each zero" (tex 5118–5120);
* `IsTripleCover α̃ α π τ`: `π : (S̃₀, α̃) → (S₀, α)` is "a cyclic cover … of degree three, totally
  ramified at each obstacle and unramified elsewhere", with "the lengths divided by `√3`" upstairs,
  and `τ` generates its deck group.

The zeros upstairs are labelled by the obstacles downstairs (the fibre over an obstacle is one
point).  The paper has unordered obstacles; here they are labelled, as in the rest of the project
(tex 753); forgetting the labels is a further finite quotient.
-/

open Set Dynamics
open scoped Manifold MatrixGroups

namespace RationalBilliards
namespace Sec13

/-! ## The numbers -/

/-- the order of the zero above an obstacle of order `a` is `3a + 2` (tex 5102) -/
def upOrder {m : ℕ} (κ : Fin m → ℕ) : Fin m → ℕ := fun i => 3 * κ i + 2

/-- the genus of the cover, `3 g(X) - 2 + |Σ|` (tex 5104–5108) -/
def upGenus (g m : ℕ) : ℕ := 3 * g + m - 2

/-- "all the marked points of `X̃` are genuine zeros" (tex 5103–5104) -/
theorem one_le_upOrder {m : ℕ} (κ : Fin m → ℕ) (i : Fin m) : 1 ≤ upOrder κ i := by
  unfold upOrder; omega

/-- `3 g(X) - 2 + |Σ| ≥ 3` for `g(X) ≥ 1`, `|Σ| ≥ 2` (tex 5107–5109) -/
theorem three_le_upGenus {g m : ℕ} (hg : 1 ≤ g) (hm : 2 ≤ m) : 3 ≤ upGenus g m := by
  unfold upGenus; omega

/-- **the Riemann–Hurwitz count** (tex 5104–5108): if `∑ κ = 2g - 2`, then
`∑ (3κ + 2) = 2 g̃ - 2` -/
theorem isAdmissible_up {g m : ℕ} {κ : Fin m → ℕ} (h : IsAdmissibleAbelianStratum g κ) :
    IsAdmissibleAbelianStratum (upGenus g m) (upOrder κ) := by
  obtain ⟨hg, hm, hs⟩ := h
  refine ⟨by unfold upGenus; omega, hm, ?_⟩
  unfold upOrder upGenus
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, hs]
  simp
  omega

/-- **The monodromy of the cover** (tex 5097–5100): for at least two punctures there are values
`± 1 ∈ ℤ/3` at the puncture loops with sum zero (the relation of the punctured surface, when the
handle generators go to zero) -/
theorem exists_monodromy : ∀ {m : ℕ}, 2 ≤ m → ∃ c : Fin m → ZMod 3, (∀ i, c i ≠ 0) ∧ ∑ i, c i = 0
  | 0, h => by omega
  | 1, h => by omega
  | 2, _ => ⟨![1, -1], by decide, by decide⟩
  | 3, _ => ⟨![1, 1, 1], by decide, by decide⟩
  | m + 4, _ => by
    obtain ⟨c, hc, hs⟩ := exists_monodromy (m := m + 2) (by omega)
    refine ⟨Fin.cons 1 (Fin.cons (-1) c), fun i => ?_, ?_⟩
    · refine Fin.cases ?_ (fun i => ?_) i
      · simp
      · refine Fin.cases ?_ (fun i => ?_) i
        · simp only [Fin.cons_succ, Fin.cons_zero]; decide
        · simp only [Fin.cons_succ]; exact hc i
    · rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ, hs]
      decide

/-! ## Translation automorphisms of order three -/

section Deck

variable {S₀ : Type} [TopologicalSpace S₀] [T2Space S₀] [CompactSpace S₀] [ConnectedSpace S₀]
  [ChartedSpace ℂ S₀] [IsManifold 𝓘(ℝ, ℂ) ((⊤ : ℕ∞) : WithTop ℕ∞) S₀] {m : ℕ}
  {p₀ : Fin m → S₀} {κ : Fin m → ℕ}

/-- (D) **`τ` generates a group of order three of translation automorphisms of `(S₀, α)` fixing each
zero** (tex 5118–5120): an affine homeomorphism of the translation surface with linear part `1`
that fixes every marked point, of order exactly three -/
structure IsDeckThree (α : TranslationStructure S₀ p₀ κ) (τ : S₀ ≃ₜ S₀) : Prop where
  aut : IsAffineHomeo α α 1 τ
  cube : ∀ x, τ (τ (τ x)) = x
  ne : ∃ x, τ x ≠ x

/-- the other generator of the group -/
theorem IsDeckThree.symm {α : TranslationStructure S₀ p₀ κ} {τ : S₀ ≃ₜ S₀} (h : IsDeckThree α τ) :
    IsDeckThree α τ.symm where
  aut := by
    have := h.aut.symm (by simp)
    rwa [inv_one] at this
  cube x := by
    have h1 := h.cube (τ.symm (τ.symm (τ.symm x)))
    simp only [Homeomorph.apply_symm_apply] at h1
    exact h1.symm
  ne := by
    obtain ⟨x, hx⟩ := h.ne
    exact ⟨τ x, by rw [Homeomorph.symm_apply_apply]; exact fun e => hx e.symm⟩

lemma IsDeckThree.symm_apply {α : TranslationStructure S₀ p₀ κ} {τ : S₀ ≃ₜ S₀}
    (h : IsDeckThree α τ) (x : S₀) : τ.symm x = τ (τ x) := by
  rw [Homeomorph.symm_apply_eq, h.cube]

/-- (D) **the uniqueness of Lemma 13.1** (tex 5118–5120): "the unique group of order three of
translation automorphisms … fixing each zero": every generator of such a group is `τ` or `τ⁻¹` -/
def UniqueDeckThree (α : TranslationStructure S₀ p₀ κ) : Prop :=
  ∃ τ, IsDeckThree α τ ∧ ∀ τ', IsDeckThree α τ' → τ' = τ ∨ τ' = τ.symm

end Deck

/-! ## The cyclic triple cover -/

section Cover

variable {T₀ S₀ : Type} [TopologicalSpace T₀] [T2Space T₀] [CompactSpace T₀] [ConnectedSpace T₀]
  [ChartedSpace ℂ T₀] [IsManifold 𝓘(ℝ, ℂ) ((⊤ : ℕ∞) : WithTop ℕ∞) T₀]
  [TopologicalSpace S₀] [T2Space S₀] [CompactSpace S₀] [ConnectedSpace S₀]
  [ChartedSpace ℂ S₀] [IsManifold 𝓘(ℝ, ℂ) ((⊤ : ℕ∞) : WithTop ℕ∞) S₀] {m : ℕ}
  {q₀ : Fin m → T₀} {p₀ : Fin m → S₀} {κ : Fin m → ℕ}

/-- (D) **`π : (T₀, α̃) → (S₀, α)` is a cyclic cover of degree three, totally ramified at each
obstacle and unramified elsewhere, with lengths divided by `√3` upstairs, and `τ` generates the
deck group** (tex 5096–5102).  Off the zeros `π` is `C¹` and carries the form of `α` to `√3` times
that of `α̃` ("pull back the differential and divide lengths by `√3`, so that `X̃` has area
one"). -/
structure IsTripleCover (α' : TranslationStructure T₀ q₀ (upOrder κ))
    (α : TranslationStructure S₀ p₀ κ) (π : T₀ → S₀) (τ : T₀ ≃ₜ T₀) : Prop where
  continuous : Continuous π
  surjective : Function.Surjective π
  /-- the point above the obstacle `p₀ i` is the zero `q₀ i` -/
  map_marked : ∀ i, π (q₀ i) = p₀ i
  deck : IsDeckThree α' τ
  /-- the fibres are the orbits of the deck group -/
  fibre : ∀ x y, π x = π y ↔ y = x ∨ y = τ x ∨ y = τ (τ x)
  /-- the cover is unramified off the obstacles: "No nontrivial translation automorphism fixes a
  regular point" (tex 5152–5153) -/
  free : ∀ x, x ∉ range q₀ → τ x ≠ x
  smooth : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 π (range q₀)ᶜ
  form : ∀ x, x ∉ range q₀ → ∀ v : TangentSpace 𝓘(ℝ, ℂ) x,
    α.realCovector (π x) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) π x v) = √3 • α'.realCovector x v

variable {α' : TranslationStructure T₀ q₀ (upOrder κ)} {α : TranslationStructure S₀ p₀ κ}
  {π : T₀ → S₀} {τ : T₀ ≃ₜ T₀}

/-- totally ramified: the fibre over an obstacle is one point -/
theorem IsTripleCover.fibre_marked (h : IsTripleCover α' α π τ) (i : Fin m) {x : T₀}
    (hx : π x = p₀ i) : x = q₀ i := by
  rw [← h.map_marked i, eq_comm, h.fibre] at hx
  have h1 := h.deck.aut.map_marked i
  rcases hx with h2 | h2 | h2
  · exact h2
  · rw [h2, h1]
  · rw [h2, h1, h1]

/-- a point over a regular point is regular -/
theorem IsTripleCover.notMem (h : IsTripleCover α' α π τ) {x : T₀} (hx : x ∉ range q₀) :
    π x ∉ range p₀ := by
  rintro ⟨i, hi⟩
  exact hx ⟨i, (h.fibre_marked i hi.symm).symm⟩

/-- the projection is a quotient map: `X` is the quotient of `X̃` by the deck group (tex
5120–5122) -/
theorem IsTripleCover.isQuotientMap (h : IsTripleCover α' α π τ) : Topology.IsQuotientMap π :=
  h.continuous.isClosedMap.isQuotientMap h.continuous h.surjective

/-- the deck transformations are over the identity -/
theorem IsTripleCover.map_deck (h : IsTripleCover α' α π τ) (x : T₀) : π (τ x) = π x :=
  ((h.fibre x (τ x)).2 (Or.inr (Or.inl rfl))).symm

/-- the same cover with the other generator -/
theorem IsTripleCover.symm (h : IsTripleCover α' α π τ) : IsTripleCover α' α π τ.symm :=
  { h with
    deck := h.deck.symm
    fibre := fun x y => by
      rw [h.fibre, h.deck.symm_apply, h.deck.symm_apply, h.deck.cube]
      tauto
    free := fun x hx e => h.free x hx (by
      have := congrArg τ e
      rwa [Homeomorph.apply_symm_apply, eq_comm] at this) }

end Cover

/-- **"Such a cover exists", statement** (tex 5096–5109): every marked translation surface with at
least two obstacles has a cyclic triple cover.  Class (G)/(E): the cover of the punctured surface
for the monodromy `exists_monodromy`, completed at the punctures.  Proved in
`Sec13_MarkedPoints/TripleCoverExists.lean`
(`exists_tripleCover`). -/
def ExistsTripleCover : Prop :=
  ∀ (S₀ : Type) [TopologicalSpace S₀] [T2Space S₀] [CompactSpace S₀] [ConnectedSpace S₀]
    [ChartedSpace ℂ S₀] [IsManifold 𝓘(ℝ, ℂ) ((⊤ : ℕ∞) : WithTop ℕ∞) S₀] (m : ℕ) (p₀ : Fin m → S₀)
    (κ : Fin m → ℕ) (α : TranslationStructure S₀ p₀ κ), Function.Injective p₀ → 2 ≤ m →
    ∃ (T₀ : Type) (_ : TopologicalSpace T₀) (_ : T2Space T₀) (_ : CompactSpace T₀)
      (_ : ConnectedSpace T₀) (_ : ChartedSpace ℂ T₀)
      (_ : IsManifold 𝓘(ℝ, ℂ) ((⊤ : ℕ∞) : WithTop ℕ∞) T₀) (q₀ : Fin m → T₀)
      (α' : TranslationStructure T₀ q₀ (upOrder κ)) (π : T₀ → S₀) (τ : T₀ ≃ₜ T₀),
      Function.Injective q₀ ∧ IsTripleCover α' α π τ

end Sec13
end RationalBilliards
