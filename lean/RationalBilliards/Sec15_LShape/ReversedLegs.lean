/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import Mathlib.Analysis.Complex.Basic

/-!
# The legs of a closed trajectory in reversed order

"The half-turn of the unfolding ... preserves each cylinder" (tex 5674–5680).  The combinatorial
part, for a closed trajectory in a surface made of rectangles.  The legs of the trajectory in one
rectangle are ordered by their distance from a corner; the legs that leave through the vertical
sides are the lower ones, and they come in as the upper ones.  So the map to the next leg is an
exchange of two blocks in each rectangle, and reversing the order in every rectangle conjugates it
to its inverse (`dual_step`).
-/

open Finset

namespace RationalBilliards
namespace Exchange

variable {L κ : Type*} [Fintype L]

open Classical in
/-- the number of legs of the same rectangle above `p` -/
noncomputable def above (k : L → κ) (ξ : L → ℝ) (p : L) : ℕ :=
  #{q | k q = k p ∧ ξ p < ξ q}

open Classical in
/-- the number of legs of the same rectangle below `p` -/
noncomputable def below (k : L → κ) (ξ : L → ℝ) (p : L) : ℕ :=
  #{q | k q = k p ∧ ξ q < ξ p}

open Classical in
/-- the number of legs of the rectangle `i` that satisfy `H` -/
noncomputable def cnt (k : L → κ) (H : L → Prop) (i : κ) : ℕ := #{q | k q = i ∧ H q}

/-- (D) `p'` is the leg with the reversed position of `p` -/
structure Dual (k : L → κ) (ξ : L → ℝ) (p p' : L) : Prop where
  piece : k p' = k p
  below_eq : below k ξ p' = above k ξ p
  above_eq : above k ξ p' = below k ξ p

variable {k : L → κ} {ξ : L → ℝ}

lemma above_neg (p : L) : above k (fun q => -ξ q) p = below k ξ p := by
  classical
  unfold above below
  congr 1; ext q; simp

lemma below_neg (p : L) : below k (fun q => -ξ q) p = above k ξ p := by
  classical
  unfold above below
  congr 1; ext q; simp

lemma Dual.neg {p p' : L} (h : Dual k ξ p p') : Dual k (fun q => -ξ q) p p' :=
  ⟨h.piece, by rw [below_neg, above_neg, h.above_eq], by rw [below_neg, above_neg, h.below_eq]⟩

lemma total (hinj : ∀ p q, k p = k q → ξ p = ξ q → p = q) (p : L) :
    above k ξ p + below k ξ p + 1 = cnt k (fun _ => True) (k p) := by
  classical
  unfold above below cnt
  rw [← card_union_of_disjoint, ← card_singleton p, ← card_union_of_disjoint]
  · congr 1
    ext q
    simp only [mem_union, mem_filter, mem_univ, true_and, mem_singleton, and_true]
    constructor
    · rintro ((h | h) | rfl)
      exacts [h.1, h.1, rfl]
    · intro h
      rcases lt_trichotomy (ξ q) (ξ p) with h1 | h1 | h1
      exacts [Or.inl (Or.inr ⟨h, h1⟩), Or.inr (hinj _ _ h h1), Or.inl (Or.inl ⟨h, h1⟩)]
  · rw [disjoint_left]
    intro q hq hq'
    simp only [mem_union, mem_filter, mem_univ, true_and, mem_singleton] at hq hq'
    subst hq'
    rcases hq with h | h <;> exact lt_irrefl _ h.2
  · rw [disjoint_left]
    intro q hq hq'
    simp only [mem_filter, mem_univ, true_and] at hq hq'
    exact lt_asymm hq.2 hq'.2

/-- the reversed leg exists -/
lemma exists_dual (hinj : ∀ p q, k p = k q → ξ p = ξ q → p = q) (p : L) :
    ∃ p', Dual k ξ p p' := by
  classical
  have h1 := total hinj p
  let F : Finset L := {q | k q = k p ∧ True}
  have hF : #F = cnt k (fun _ => True) (k p) := by unfold cnt; congr 1; ext q; simp [F]
  have hmem : ∀ q, q ∈ F ↔ k q = k p := fun q => by simp [F]
  have h2 : ∀ q ∈ F, below k ξ q ∈ range #F := fun q hq => by
    have := total hinj q
    rw [(hmem q).1 hq] at this
    rw [mem_range, hF]; omega
  have hmono : ∀ q q', k q = k q' → ξ q < ξ q' → below k ξ q < below k ξ q' := fun q q' h h' => by
    unfold below
    refine card_lt_card ⟨fun x hx => ?_, fun hsub => ?_⟩
    · simp only [mem_filter, mem_univ, true_and] at hx ⊢
      exact ⟨hx.1.trans h, hx.2.trans h'⟩
    · have := hsub (show q ∈ _ by simp [h, h'])
      simp at this
  have h3 : ∀ q ∈ F, ∀ q' ∈ F, below k ξ q = below k ξ q' → q = q' := fun q hq q' hq' h => by
    have h4 : k q = k q' := ((hmem q).1 hq).trans ((hmem q').1 hq').symm
    rcases lt_trichotomy (ξ q) (ξ q') with h5 | h5 | h5
    · exact absurd h (hmono q q' h4 h5).ne
    · exact hinj _ _ h4 h5
    · exact absurd h (hmono q' q h4.symm h5).ne'
  obtain ⟨p', hp', h4⟩ := surj_on_of_inj_on_of_card_le (s := F) (t := range #F)
    (fun q _ => below k ξ q) h2 (fun q q' hq hq' h => h3 q hq q' hq' h) (by rw [card_range])
    (above k ξ p) (by rw [mem_range, hF]; omega)
  have h5 := total hinj p'
  rw [(hmem p').1 hp'] at h5
  exact ⟨p', (hmem p').1 hp', h4.symm, by omega⟩

variable {E : L ≃ L} {H : L → Prop} {r : κ → κ}

/-- (D) the rules of the exchange for the legs that leave through one kind `H` of sides: they come
into the rectangle `r i`; they are the lower ones when they leave and the upper ones when they
come in; the order among them is kept -/
structure Rules (k : L → κ) (ξ : L → ℝ) (E : L ≃ L) (H : L → Prop) (r : κ → κ) : Prop where
  inj : ∀ p q, k p = k q → ξ p = ξ q → p = q
  piece : ∀ p, H p → k (E p) = r (k p)
  invol : ∀ i, r (r i) = i
  lower : ∀ p q, H p → ¬ H q → k p = k q → ξ p < ξ q
  upper : ∀ p q, H p → ¬ H q → k (E p) = k (E q) → ξ (E q) < ξ (E p)
  mono : ∀ p q, H p → H q → k p = k q → ξ p < ξ q → ξ (E p) < ξ (E q)

lemma Rules.count (R : Rules k ξ E H r) {p : L} (hp : H p) :
    above k ξ (E p) + below k ξ p + 1 = cnt k H (k p) := by
  classical
  have h1 : above k ξ (E p) = #{q | (k q = k p ∧ H q) ∧ ξ p < ξ q} := by
    unfold above
    symm
    refine card_bij (fun q _ => E q) (fun q hq => ?_) (fun q _ q' _ h => E.injective h)
      fun q hq => ?_
    · simp only [mem_filter, mem_univ, true_and] at hq ⊢
      exact ⟨by rw [R.piece q hq.1.2, R.piece p hp, hq.1.1],
        R.mono p q hp hq.1.2 hq.1.1.symm hq.2⟩
    · simp only [mem_filter, mem_univ, true_and] at hq
      refine ⟨E.symm q, ?_, E.apply_symm_apply q⟩
      obtain ⟨q', rfl⟩ := E.surjective q
      rw [E.symm_apply_apply]
      simp only [mem_filter, mem_univ, true_and]
      have hH : H q' := by
        by_contra hn
        exact lt_asymm hq.2 (R.upper p q' hp hn hq.1.symm)
      have hk : k q' = k p := by
        rw [← R.invol (k q'), ← R.piece q' hH, hq.1, R.piece p hp, R.invol]
      refine ⟨⟨hk, hH⟩, ?_⟩
      rcases lt_trichotomy (ξ p) (ξ q') with h | h | h
      · exact h
      · rw [R.inj _ _ hk.symm h] at hq; exact absurd hq.2 (lt_irrefl _)
      · exact absurd hq.2 (lt_asymm (R.mono q' p hH hp hk h))
  have h2 : below k ξ p = #{q | (k q = k p ∧ H q) ∧ ξ q < ξ p} := by
    unfold below
    congr 1; ext q
    simp only [mem_filter, mem_univ, true_and]
    refine ⟨fun h => ⟨⟨h.1, ?_⟩, h.2⟩, fun h => ⟨h.1.1, h.2⟩⟩
    by_contra hn
    exact lt_asymm h.2 (R.lower p q hp hn h.1.symm)
  rw [h1, h2]
  unfold cnt
  rw [← card_union_of_disjoint, ← card_singleton p, ← card_union_of_disjoint]
  · congr 1
    ext q
    simp only [mem_union, mem_filter, mem_univ, true_and, mem_singleton]
    constructor
    · rintro ((h | h) | rfl)
      exacts [h.1, h.1, ⟨rfl, hp⟩]
    · intro h
      rcases lt_trichotomy (ξ q) (ξ p) with h3 | h3 | h3
      exacts [Or.inl (Or.inr ⟨h, h3⟩), Or.inr (R.inj _ _ h.1 h3), Or.inl (Or.inl ⟨h, h3⟩)]
  · rw [disjoint_left]
    intro q hq hq'
    simp only [mem_union, mem_filter, mem_univ, true_and, mem_singleton] at hq hq'
    subst hq'
    rcases hq with h | h <;> exact lt_irrefl _ h.2
  · rw [disjoint_left]
    intro q hq hq'
    simp only [mem_filter, mem_univ, true_and] at hq hq'
    exact lt_asymm hq.2 hq'.2

/-- **reversing the order conjugates the exchange to its inverse**, for a leg that leaves through a
side of kind `H` -/
theorem Rules.dual_step (R : Rules k ξ E H r) (hcons : ∀ i, cnt k H (r i) = cnt k H i) {p p' : L}
    (hp : H p) (h : Dual k ξ p p') : H (E.symm p') ∧ Dual k ξ (E p) (E.symm p') := by
  classical
  obtain ⟨p'', rfl⟩ := E.surjective p'
  rw [E.symm_apply_apply]
  have h1 := R.count hp
  have hH : H p'' := by
    by_contra hn
    -- all the legs that come in by `H` are above `E p''`
    have h2 : cnt k H (r (k p)) ≤ above k ξ (E p'') := by
      unfold cnt above
      refine card_le_card_of_injOn (fun q => E q) (fun q hq => ?_) E.injective.injOn
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hq ⊢
      have h3 : k (E q) = k (E p'') := by rw [R.piece q hq.2, hq.1, R.invol, h.piece]
      exact ⟨h3, R.upper q p'' hq.2 hn h3⟩
    rw [hcons, h.above_eq] at h2
    omega
  have h2 := R.count hH
  have hk : k p'' = r (k p) := by rw [← h.piece, R.piece p'' hH, R.invol]
  rw [h.above_eq, hk, hcons] at h2
  have hk' : k p'' = k (E p) := by rw [hk, R.piece p hp]
  have h3 := total R.inj p''
  have h4 := total R.inj (E p)
  rw [hk'] at h3
  exact ⟨hH, hk', by omega, by omega⟩

/-- the legs that come into a rectangle are as many as those that leave it -/
lemma flow {r u : κ → κ} (hr : ∀ i, r (r i) = i) (hu : ∀ i, u (u i) = i)
    (h1 : ∀ p, H p → k (E p) = r (k p)) (h2 : ∀ p, ¬ H p → k (E p) = u (k p)) (i : κ) :
    cnt k H i + cnt k (fun p => ¬ H p) i = cnt k H (r i) + cnt k (fun p => ¬ H p) (u i) := by
  classical
  unfold cnt
  rw [← card_union_of_disjoint, ← card_union_of_disjoint]
  · refine card_bij (fun q _ => E.symm q) (fun q hq => ?_)
      (fun q _ q' _ h => E.symm.injective h) fun q hq => ⟨E q, ?_, E.symm_apply_apply q⟩
    · obtain ⟨q', rfl⟩ := E.surjective q
      rw [E.symm_apply_apply]
      simp only [mem_union, mem_filter, mem_univ, true_and, ← and_or_left] at hq ⊢
      by_cases h : H q'
      · exact Or.inl ⟨by rw [← hq.1, h1 q' h, hr], h⟩
      · exact Or.inr ⟨by rw [← hq.1, h2 q' h, hu], h⟩
    · simp only [mem_union, mem_filter, mem_univ, true_and, ← and_or_left] at hq ⊢
      refine ⟨?_, em _⟩
      rcases hq with h | h
      · rw [h1 q h.2, h.1, hr]
      · rw [h2 q h.2, h.1, hu]
  · rw [disjoint_left]
    intro q hq hq'
    simp only [mem_filter, mem_univ, true_and] at hq hq'
    exact hq'.2 hq.2
  · rw [disjoint_left]
    intro q hq hq'
    simp only [mem_filter, mem_univ, true_and] at hq hq'
    exact hq'.2 hq.2

end Exchange
end RationalBilliards
