/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Convex.Segment

/-!
# Horizontal and vertical segments in the plane

Membership in a horizontal or vertical (open) segment of `ℂ`, in terms of real and imaginary
parts. Used to check that the concrete tables are polygonal domains.
-/

open Set

namespace RationalBilliards

lemma mem_segment_horiz {x₁ x₂ y : ℝ} {z : ℂ} :
    z ∈ segment ℝ (⟨x₁, y⟩ : ℂ) ⟨x₂, y⟩ ↔ z.im = y ∧ z.re ∈ segment ℝ x₁ x₂ := by
  simp only [segment_eq_image_lineMap, mem_image, AffineMap.lineMap_apply_module]
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact ⟨by simp; ring, t, ht, by simp⟩
  · rintro ⟨hy, t, ht, hx⟩
    refine ⟨t, ht, ?_⟩
    apply Complex.ext <;> simp [← hx, ← hy]
    ring

lemma mem_segment_vert {x y₁ y₂ : ℝ} {z : ℂ} :
    z ∈ segment ℝ (⟨x, y₁⟩ : ℂ) ⟨x, y₂⟩ ↔ z.re = x ∧ z.im ∈ segment ℝ y₁ y₂ := by
  simp only [segment_eq_image_lineMap, mem_image, AffineMap.lineMap_apply_module]
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact ⟨by simp; ring, t, ht, by simp⟩
  · rintro ⟨hx, t, ht, hy⟩
    refine ⟨t, ht, ?_⟩
    apply Complex.ext <;> simp [← hx, ← hy]
    ring

lemma mem_openSegment_horiz {x₁ x₂ y : ℝ} {z : ℂ} :
    z ∈ openSegment ℝ (⟨x₁, y⟩ : ℂ) ⟨x₂, y⟩ ↔ z.im = y ∧ z.re ∈ openSegment ℝ x₁ x₂ := by
  simp only [openSegment_eq_image_lineMap, mem_image, AffineMap.lineMap_apply_module]
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact ⟨by simp; ring, t, ht, by simp⟩
  · rintro ⟨hy, t, ht, hx⟩
    refine ⟨t, ht, ?_⟩
    apply Complex.ext <;> simp [← hx, ← hy]
    ring

lemma mem_openSegment_vert {x y₁ y₂ : ℝ} {z : ℂ} :
    z ∈ openSegment ℝ (⟨x, y₁⟩ : ℂ) ⟨x, y₂⟩ ↔ z.re = x ∧ z.im ∈ openSegment ℝ y₁ y₂ := by
  simp only [openSegment_eq_image_lineMap, mem_image, AffineMap.lineMap_apply_module]
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact ⟨by simp; ring, t, ht, by simp⟩
  · rintro ⟨hx, t, ht, hy⟩
    refine ⟨t, ht, ?_⟩
    apply Complex.ext <;> simp [← hx, ← hy]
    ring

/-- Membership in a real segment, without knowing the order of the endpoints. -/
lemma mem_segment_real {a b x : ℝ} :
    x ∈ segment ℝ a b ↔ (a ≤ x ∧ x ≤ b) ∨ (b ≤ x ∧ x ≤ a) := by
  rw [segment_eq_uIcc, mem_uIcc]

/-- Membership in a real open segment, without knowing the order of the endpoints. -/
lemma mem_openSegment_real {a b x : ℝ} (hab : a ≠ b) :
    x ∈ openSegment ℝ a b ↔ (a < x ∧ x < b) ∨ (b < x ∧ x < a) := by
  rcases lt_or_gt_of_ne hab with h | h
  · rw [openSegment_eq_Ioo h, mem_Ioo]
    constructor
    · exact Or.inl
    · rintro (h' | h') <;> [exact h'; exact absurd (h'.1.trans h'.2) (not_lt.2 h.le)]
  · rw [openSegment_symm, openSegment_eq_Ioo h, mem_Ioo]
    constructor
    · exact Or.inr
    · rintro (h' | h') <;> [exact absurd (h'.1.trans h'.2) (not_lt.2 h.le); exact h']

end RationalBilliards
