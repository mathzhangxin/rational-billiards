/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec15_LShape.AugmentedCount

/-!
# Lemma 15.4: the two sides of a lattice line in a square-tiled surface

A square-tiled surface is a pair `(r, u)` of permutations. After a word in the shear and the
quarter turn a primitive direction `(a, b)` is horizontal, and the surface is another pair
`(r', u')`. `Sq.master`: the steps along the two sides of the rows of the new pair, expressed in
the squares of `(r, u)` (proof of Lemma 15.4, tex 5711–5761).
-/

namespace RationalBilliards
namespace Sq

variable {G : Type*} [Group G]

/-- (D) the steps `A` (above) and `B` (below) along the direction `(a, b)`, `a, b > 0` coprime -/
inductive IsAB : G → G → ℕ → ℕ → G → G → Prop
  | one (r u : G) : IsAB r u 1 1 (r * u) (u * r)
  | big {r u A B : G} {a b c : ℕ} (h : IsAB r (u * r) a b A B) (hc : c = a + b) : IsAB r u c b A B
  | small {r u A B : G} {a b c : ℕ} (h : IsAB (r * u) u a b A B) (hc : c = a + b) :
      IsAB r u a c A B

namespace IsAB

variable {r u A B : G} {a b : ℕ}

lemma pos (h : IsAB r u a b A B) : 0 < a ∧ 0 < b := by
  induction h with
  | one => exact ⟨one_pos, one_pos⟩
  | big _ hc ih => exact ⟨by omega, ih.2⟩
  | small _ hc ih => exact ⟨ih.1, by omega⟩

lemma swap (h : IsAB r u a b A B) : IsAB u r b a B A := by
  induction h with
  | one r u => exact .one u r
  | big _ hc ih => exact .small ih (by omega)
  | small _ hc ih => exact .big ih (by omega)

lemma map {H : Type*} [Group H] (φ : G →* H) (h : IsAB r u a b A B) :
    IsAB (φ r) (φ u) a b (φ A) (φ B) := by
  induction h with
  | one r u => rw [map_mul, map_mul]; exact .one _ _
  | big _ hc ih => rw [map_mul] at ih; exact .big ih hc
  | small _ hc ih => rw [map_mul] at ih; exact .small ih hc

lemma conj (g : G) (h : IsAB r u a b A B) :
    IsAB (g * r * g⁻¹) (g * u * g⁻¹) a b (g * A * g⁻¹) (g * B * g⁻¹) :=
  h.map (MulAut.conj g).toMonoidHom

lemma of_gt (h : IsAB r u a b A B) (hab : b < a) : IsAB r (u * r) (a - b) b A B := by
  cases h with
  | one => omega
  | big h hc => subst hc; rwa [Nat.add_sub_cancel]
  | small h hc => have := h.pos; omega

lemma of_lt (h : IsAB r u a b A B) (hab : a < b) : IsAB (r * u) u a (b - a) A B := by
  cases h with
  | one => omega
  | big h hc => have := h.pos; omega
  | small h hc => subst hc; rwa [Nat.add_sub_cancel_left]

lemma of_eq (h : IsAB r u a b A B) (hab : a = b) : a = 1 ∧ b = 1 ∧ A = r * u ∧ B = u * r := by
  cases h with
  | one => exact ⟨rfl, rfl, rfl, rfl⟩
  | big h hc => have := h.pos; omega
  | small h hc => have := h.pos; omega

end IsAB

/-- (D) the same for a direction in the upper half plane -/
def Half (r u : G) (x y : ℤ) (A B : G) : Prop :=
  (x = 1 ∧ y = 0 ∧ A = r ∧ B = u * r * u⁻¹) ∨
  (∃ a b : ℕ, x = a ∧ y = b ∧ IsAB r u a b A B) ∨
  (x = 0 ∧ y = 1 ∧ A = u ∧ B = r⁻¹ * u * r) ∨
  ∃ a b : ℕ, x = -a ∧ y = b ∧ IsAB u r⁻¹ b a A B

lemma Half.conj {r u : G} {x y : ℤ} {A B : G} (g : G) (h : Half r u x y A B) :
    Half (g * r * g⁻¹) (g * u * g⁻¹) x y (g * A * g⁻¹) (g * B * g⁻¹) := by
  rcases h with ⟨h1, h2, h3, h4⟩ | ⟨a, b, h1, h2, h3⟩ | ⟨h1, h2, h3, h4⟩ | ⟨a, b, h1, h2, h3⟩
  · exact Or.inl ⟨h1, h2, by rw [h3], by rw [h4]; group⟩
  · exact Or.inr (Or.inl ⟨a, b, h1, h2, h3.conj g⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨h1, h2, by rw [h3], by rw [h4]; group⟩))
  · refine Or.inr (Or.inr (Or.inr ⟨a, b, h1, h2, ?_⟩))
    have := h3.conj g
    rwa [show g * r⁻¹ * g⁻¹ = (g * r * g⁻¹)⁻¹ by group] at this

/-- the shear -/
lemma Half.shear {r u : G} {x y : ℤ} {A B : G} (h : Half r (u * r⁻¹) x y A B) :
    ∃ g, (g = 1 ∨ g = r ∨ g = r⁻¹) ∧ Half r u (x - y) y (g * A * g⁻¹) (g * B * g⁻¹) := by
  rcases h with ⟨rfl, rfl, h3, h4⟩ | ⟨a, b, rfl, rfl, h3⟩ | ⟨rfl, rfl, h3, h4⟩ | ⟨a, b, rfl, rfl,
      h3⟩
  · refine ⟨1, Or.inl rfl, Or.inl ⟨by simp, rfl, by rw [h3]; group, by rw [h4]; group⟩⟩
  · obtain ⟨ha, hb⟩ := h3.pos
    rcases lt_trichotomy a b with hab | hab | hab
    · refine ⟨r⁻¹, Or.inr (Or.inr rfl), Or.inr (Or.inr (Or.inr ⟨b - a, b, by omega, rfl, ?_⟩))⟩
      have h5 := (h3.of_lt hab).conj r⁻¹
      refine .big ?_ (show b = a + (b - a) by omega)
      convert h5 using 1 <;> group
    · obtain ⟨rfl, rfl, h5, h6⟩ := h3.of_eq hab
      refine ⟨r⁻¹, Or.inr (Or.inr rfl), Or.inr (Or.inr (Or.inl ⟨by simp, by simp, ?_, ?_⟩))⟩
      · rw [h5]; group
      · rw [h6]; group
    · refine ⟨1, Or.inl rfl, Or.inr (Or.inl ⟨a - b, b, by omega, rfl, ?_⟩)⟩
      have h5 := h3.of_gt hab
      rw [inv_mul_cancel_right] at h5
      simpa using h5
  · refine ⟨1, Or.inl rfl, Or.inr (Or.inr (Or.inr ⟨1, 1, by simp, by simp, ?_⟩))⟩
    have h5 : IsAB u r⁻¹ 1 1 (u * r⁻¹) (r⁻¹ * u) := .one _ _
    convert h5 using 1
    · rw [h3]; group
    · rw [h4]; group
  · refine ⟨1, Or.inl rfl, Or.inr (Or.inr (Or.inr ⟨a + b, b, by push_cast; ring, rfl, ?_⟩))⟩
    refine .small (a := b) (b := a) ?_ (by omega)
    simpa using h3

/-- (D) the same for every direction -/
def Can (r u : G) (x y : ℤ) (A B : G) : Prop :=
  Half r u x y A B ∨ Half r⁻¹ u⁻¹ (-x) (-y) A B

lemma Can.shear {r u : G} {x y : ℤ} {A B : G} (h : Can r (u * r⁻¹) x y A B) :
    ∃ g ∈ Subgroup.closure {r, u}, Can r u (x - y) y (g * A * g⁻¹) (g * B * g⁻¹) := by
  have hr : r ∈ Subgroup.closure {r, u} := Subgroup.subset_closure (Or.inl rfl)
  rcases h with h | h
  · obtain ⟨g, hg, h1⟩ := h.shear
    refine ⟨g, ?_, Or.inl h1⟩
    rcases hg with rfl | rfl | rfl
    exacts [one_mem _, hr, inv_mem hr]
  · have h1 := h.conj r⁻¹
    rw [show r⁻¹ * r⁻¹ * r⁻¹⁻¹ = r⁻¹ by group,
      show r⁻¹ * (u * r⁻¹)⁻¹ * r⁻¹⁻¹ = u⁻¹ * r⁻¹⁻¹ by group] at h1
    obtain ⟨g, hg, h2⟩ := h1.shear
    refine ⟨g * r⁻¹, mul_mem ?_ (inv_mem hr), Or.inr ?_⟩
    · rcases hg with rfl | rfl | rfl
      exacts [one_mem _, inv_mem hr, inv_mem (inv_mem hr)]
    · convert h2 using 1
      · ring
      · group
      · group

lemma Half.turn {r u : G} {x y : ℤ} {A B : G} (h : Half u⁻¹ r x y A B) :
    Can r u y (-x) A B := by
  rcases h with ⟨rfl, rfl, h3, h4⟩ | ⟨a, b, rfl, rfl, h3⟩ | ⟨rfl, rfl, h3, h4⟩ | ⟨a, b, rfl, rfl,
      h3⟩
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by simp, by simp, h3, by rw [h4, inv_inv]⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨b, a, by simp, by simp, by rwa [inv_inv]⟩)))
  · exact Or.inl (Or.inl ⟨by simp, by simp, h3, by rw [h4, inv_inv]⟩)
  · exact Or.inl (Or.inr (Or.inl ⟨b, a, by simp, by simp, by rwa [inv_inv] at h3⟩))

lemma Can.turn {r u : G} {x y : ℤ} {A B : G} (h : Can u⁻¹ r x y A B) : Can r u y (-x) A B := by
  rcases h with h | h
  · exact h.turn
  · have h1 : Can r⁻¹ u⁻¹ (-y) (- -x) A B := h.turn
    rcases h1 with h1 | h1
    · exact Or.inr (by simpa using h1)
    · exact Or.inl (by simpa using h1)

/-- the pair after a word in the shear (`true`) and the quarter turn (`false`) -/
def actP : List Bool → G × G → G × G
  | [], p => p
  | true :: l, p => ((actP l p).1, (actP l p).2 * (actP l p).1⁻¹)
  | false :: l, p => ((actP l p).2⁻¹, (actP l p).1)

lemma actP_append (l : List Bool) (b : Bool) (p : G × G) :
    actP (l ++ [b]) p = actP l (actP [b] p) := by
  induction l with
  | nil => rfl
  | cons c l ih => cases c <;> rw [List.cons_append, actP, ih, actP]

lemma closure_shear (r u : G) :
    Subgroup.closure {r, u * r⁻¹} = Subgroup.closure ({r, u} : Set G) := by
  apply le_antisymm <;> rw [Subgroup.closure_le] <;> rintro g (rfl | rfl)
  · exact Subgroup.subset_closure (Or.inl rfl)
  · exact mul_mem (Subgroup.subset_closure (Or.inr rfl))
      (inv_mem (Subgroup.subset_closure (Or.inl rfl)))
  · exact Subgroup.subset_closure (Or.inl rfl)
  · have h1 : g * r⁻¹ ∈ Subgroup.closure {r, g * r⁻¹} := Subgroup.subset_closure (Or.inr rfl)
    have h2 : r ∈ Subgroup.closure {r, g * r⁻¹} := Subgroup.subset_closure (Or.inl rfl)
    have := mul_mem h1 h2
    rwa [inv_mul_cancel_right] at this

lemma closure_turn (r u : G) :
    Subgroup.closure {u⁻¹, r} = Subgroup.closure ({r, u} : Set G) := by
  apply le_antisymm <;> rw [Subgroup.closure_le] <;> rintro g (rfl | rfl)
  · exact inv_mem (Subgroup.subset_closure (Or.inr rfl))
  · exact Subgroup.subset_closure (Or.inl rfl)
  · exact Subgroup.subset_closure (Or.inr rfl)
  · have h1 : g⁻¹ ∈ Subgroup.closure {g⁻¹, r} := Subgroup.subset_closure (Or.inl rfl)
    have := inv_mem h1
    rwa [inv_inv] at this

lemma closure_actP (l : List Bool) (p : G × G) :
    Subgroup.closure {(actP l p).1, (actP l p).2} = Subgroup.closure ({p.1, p.2} : Set G) := by
  induction l with
  | nil => rfl
  | cons c l ih =>
    cases c
    · exact (closure_turn _ _).trans ih
    · exact (closure_shear _ _).trans ih

/-- **the steps along the two sides of the rows, in the old tiles** -/
theorem master (l : List Bool) : ∀ r u : G, ∃ g ∈ Subgroup.closure ({r, u} : Set G),
    Can r u (dirs l).1.1 (dirs l).1.2 (g * (actP l (r, u)).1 * g⁻¹)
      (g * ((actP l (r, u)).2 * (actP l (r, u)).1 * (actP l (r, u)).2⁻¹) * g⁻¹) := by
  induction l using List.reverseRecOn with
  | nil => exact fun r u => ⟨1, one_mem _, Or.inl (Or.inl ⟨rfl, rfl, by simp [actP],
      by simp [actP]⟩)⟩
  | append_singleton l b ih =>
    intro r u
    rw [actP_append]
    cases b
    · obtain ⟨g, hg, h⟩ := ih u⁻¹ r
      rw [closure_turn] at hg
      rw [dirs_append_false]
      exact ⟨g, hg, h.turn⟩
    · obtain ⟨g, hg, h⟩ := ih r (u * r⁻¹)
      rw [closure_shear] at hg
      rw [dirs_append_true]
      obtain ⟨g', hg', h'⟩ := h.shear
      refine ⟨g' * g, mul_mem hg' hg, ?_⟩
      convert h' using 1 <;> · simp only [actP]; group

/-- for a direction `(a, b)` in the first quadrant -/
theorem master_pos {l : List Bool} {a b : ℕ} (hb : 0 < b) (hl : (dirs l).1 = ((a : ℤ), (b : ℤ)))
    (ha : 0 < a) (r u : G) : ∃ g ∈ Subgroup.closure ({r, u} : Set G),
      IsAB r u a b (g * (actP l (r, u)).1 * g⁻¹)
        (g * ((actP l (r, u)).2 * (actP l (r, u)).1 * (actP l (r, u)).2⁻¹) * g⁻¹) := by
  obtain ⟨g, hg, h⟩ := master l r u
  rw [hl] at h
  refine ⟨g, hg, ?_⟩
  dsimp only at h
  rcases h with (⟨h1, h2, -⟩ | ⟨a', b', h1, h2, h3⟩ | ⟨h1, -⟩ | ⟨a', b', h1, h2, h3⟩) |
    (⟨h1, h2, -⟩ | ⟨a', b', h1, h2, h3⟩ | ⟨h1, -⟩ | ⟨a', b', h1, h2, h3⟩)
  · omega
  · obtain rfl : a = a' := by omega
    obtain rfl : b = b' := by omega
    exact h3
  all_goals omega

/-- for a direction `(-a, b)` in the second quadrant: `A` and `B` change their places -/
theorem master_neg {l : List Bool} {a b : ℕ} (hb : 0 < b) (hl : (dirs l).1 = (-(a : ℤ), (b : ℤ)))
    (ha : 0 < a) (r u : G) : ∃ g ∈ Subgroup.closure ({r, u} : Set G),
      IsAB r⁻¹ u a b
        (g * ((actP l (r, u)).2 * (actP l (r, u)).1 * (actP l (r, u)).2⁻¹) * g⁻¹)
        (g * (actP l (r, u)).1 * g⁻¹) := by
  obtain ⟨g, hg, h⟩ := master l r u
  rw [hl] at h
  refine ⟨g, hg, ?_⟩
  dsimp only at h
  rcases h with (⟨h1, h2, -⟩ | ⟨a', b', h1, h2, h3⟩ | ⟨h1, -⟩ | ⟨a', b', h1, h2, h3⟩) |
    (⟨h1, h2, -⟩ | ⟨a', b', h1, h2, h3⟩ | ⟨h1, -⟩ | ⟨a', b', h1, h2, h3⟩)
  · omega
  · have := h3.pos; omega
  · omega
  · obtain rfl : a = a' := by omega
    obtain rfl : b = b' := by omega
    exact h3.swap
  all_goals omega

end Sq
end RationalBilliards
