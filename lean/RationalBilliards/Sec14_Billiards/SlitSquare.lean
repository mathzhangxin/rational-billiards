/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec14_Billiards.SlitUnfolding
import RationalBilliards.Sec14_Billiards.Domains
import RationalBilliards.Sec14_Billiards.Rationality

/-!
# A square with a slit

`Table.slitSquare`: the square `(0, 2)²` with the slit `[1, 2) × {1}`, a rational polygonal domain
in the sense of Theorem 1.4 with both banks of the slit in the domain (Remark 1.5 (1)).
-/

open Set Complex

namespace RationalBilliards

namespace Table

/-- (D) the square `(0, 2)²` with the slit `[1, 2) × {1}`; the slit is the last side -/
noncomputable def slitSquare : Table where
  carrier := (Ioo 0 1 ×ℂ Ioo 0 2) ∪ ((Ioo 0 2 ×ℂ Ioo 0 1) ∪ (Ioo 0 2 ×ℂ Ioo 1 2))
  sides := {(⟨0, 0⟩, ⟨2, 0⟩), (⟨2, 0⟩, ⟨2, 1⟩), (⟨2, 1⟩, ⟨2, 2⟩), (⟨2, 2⟩, ⟨0, 2⟩),
    (⟨0, 2⟩, ⟨0, 0⟩), (⟨1, 1⟩, ⟨2, 1⟩)}

theorem slitSquare_isPolygonalDomain : slitSquare.IsPolygonalDomain := by
  have h1 : IsOpen (Ioo (0 : ℝ) 1 ×ℂ Ioo (0 : ℝ) 2) := isOpen_Ioo.reProdIm isOpen_Ioo
  have h2 : IsOpen (Ioo (0 : ℝ) 2 ×ℂ Ioo (0 : ℝ) 1) := isOpen_Ioo.reProdIm isOpen_Ioo
  have h3 : IsOpen (Ioo (0 : ℝ) 2 ×ℂ Ioo (1 : ℝ) 2) := isOpen_Ioo.reProdIm isOpen_Ioo
  have hb : ∀ a b c d : ℝ, Bornology.IsBounded (Ioo a b ×ℂ Ioo c d) := fun a b c d =>
    (Metric.isBounded_Ioo _ _).reProdIm (Metric.isBounded_Ioo _ _)
  have hc : ∀ {a b c d : ℝ}, a < b → c < d → IsConnected (Ioo a b ×ℂ Ioo c d) := fun h h' =>
    isConnected_reProdIm (isConnected_Ioo h) (isConnected_Ioo h')
  have n01 : (0 : ℝ) ≠ 1 := by norm_num
  have n02 : (0 : ℝ) ≠ 2 := by norm_num
  have n12 : (1 : ℝ) ≠ 2 := by norm_num
  simp only [slitSquare]
  constructor
  · exact h1.union (h2.union h3)
  · exact (hb _ _ _ _).union ((hb _ _ _ _).union (hb _ _ _ _))
  · have e : (Ioo (0 : ℝ) 1 ×ℂ Ioo (0 : ℝ) 2) ∪
        ((Ioo (0 : ℝ) 2 ×ℂ Ioo (0 : ℝ) 1) ∪ (Ioo (0 : ℝ) 2 ×ℂ Ioo (1 : ℝ) 2)) =
        ((Ioo (0 : ℝ) 1 ×ℂ Ioo (0 : ℝ) 2) ∪ (Ioo (0 : ℝ) 2 ×ℂ Ioo (0 : ℝ) 1)) ∪
          (Ioo (0 : ℝ) 2 ×ℂ Ioo (1 : ℝ) 2) := (union_assoc _ _ _).symm
    rw [e]
    refine IsConnected.union ⟨⟨1 / 2, 3 / 2⟩, Or.inl ?_, ?_⟩
      (IsConnected.union ⟨⟨1 / 2, 1 / 2⟩, ?_, ?_⟩ (hc (by norm_num) (by norm_num))
        (hc (by norm_num) (by norm_num))) (hc (by norm_num) (by norm_num)) <;>
    simp only [Complex.mem_reProdIm, mem_Ioo] <;>
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> norm_num
  · ext z
    simp only [(h1.union (h2.union h3)).frontier_eq, closure_union, Complex.closure_reProdIm,
      closure_Ioo n01, closure_Ioo n02, closure_Ioo n12, mem_sdiff, mem_union,
      Complex.mem_reProdIm, mem_Icc, mem_Ioo, mem_iUnion, exists_prop, Finset.mem_insert,
      Finset.mem_singleton, exists_eq_or_imp, exists_eq_left, mem_segment_horiz,
      mem_segment_vert, mem_segment_real, not_or]
    constructor
    · rintro ⟨hcl, n1, n2, n3⟩
      have hx : 0 ≤ z.re ∧ z.re ≤ 2 := by
        rcases hcl with ⟨⟨_, _⟩, _, _⟩ | ⟨⟨_, _⟩, _, _⟩ | ⟨⟨_, _⟩, _, _⟩ <;>
          constructor <;> linarith
      have hy : 0 ≤ z.im ∧ z.im ≤ 2 := by
        rcases hcl with ⟨⟨_, _⟩, _, _⟩ | ⟨⟨_, _⟩, _, _⟩ | ⟨⟨_, _⟩, _, _⟩ <;>
          constructor <;> linarith
      by_cases hy0 : z.im = 0
      · exact Or.inl ⟨hy0, Or.inl hx⟩
      by_cases hy2 : z.im = 2
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hy2, Or.inr hx⟩)))
      by_cases hx0 : z.re = 0
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hx0, Or.inr hy⟩))))
      have hy0' := lt_of_le_of_ne hy.1 (Ne.symm hy0)
      have hy2' := lt_of_le_of_ne hy.2 hy2
      have hx0' := lt_of_le_of_ne hx.1 (Ne.symm hx0)
      by_cases hx2 : z.re = 2
      · rcases le_total z.im 1 with h | h
        · exact Or.inr (Or.inl ⟨hx2, Or.inl ⟨hy.1, h⟩⟩)
        · exact Or.inr (Or.inr (Or.inl ⟨hx2, Or.inl ⟨h, hy.2⟩⟩))
      have hx2' := lt_of_le_of_ne hx.2 hx2
      have hy1 : z.im = 1 := by
        rcases lt_trichotomy z.im 1 with h | h | h
        · exact absurd ⟨⟨hx0', hx2'⟩, hy0', h⟩ n2
        · exact h
        · exact absurd ⟨⟨hx0', hx2'⟩, h, hy2'⟩ n3
      have hx1 : 1 ≤ z.re := by
        by_contra h
        exact n1 ⟨⟨hx0', not_le.1 h⟩, hy0', hy2'⟩
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hy1, Or.inl ⟨hx1, hx.2⟩⟩))))
    · intro h
      rcases le_total z.im 1 with hyb | hyb <;>
      rcases h with ⟨hy, h⟩ | ⟨hx, h⟩ | ⟨hx, h⟩ | ⟨hy, h⟩ | ⟨hx, h⟩ | ⟨hy, h⟩ <;>
        rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        refine ⟨?_, ?_, ?_, ?_⟩ <;>
        first
        | (rintro ⟨⟨_, _⟩, _, _⟩; linarith)
        | (right; left; refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith)
        | (right; right; refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith)
  · intro e he
    simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [Complex.ext_iff]
  · intro e he e' he' hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at he he'
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases he' with rfl | rfl | rfl | rfl | rfl | rfl <;>
      first
      | exact absurd rfl hne
      | (rw [Set.disjoint_left]
         intro z h1 h2
         simp only [mem_openSegment_horiz, mem_openSegment_vert, mem_segment_horiz,
           mem_segment_vert, mem_segment_real, mem_openSegment_real n01, mem_openSegment_real n02,
           mem_openSegment_real n12, mem_openSegment_real n02.symm] at h1 h2
         obtain ⟨h1a, h1b⟩ := h1
         obtain ⟨h2a, h2b⟩ := h2
         rcases h1b with ⟨_, _⟩ | ⟨_, _⟩ <;> rcases h2b with ⟨_, _⟩ | ⟨_, _⟩ <;> linarith)

theorem slitSquare_isRational : slitSquare.IsRational := by
  apply Table.isRational_of_axisParallel
  intro e he
  simp only [slitSquare, Finset.mem_insert, Finset.mem_singleton] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl
  · left; exact ⟨2, by norm_num, by apply Complex.ext <;> simp⟩
  · right; exact ⟨1, by norm_num, by apply Complex.ext <;> simp⟩
  · right; exact ⟨1, by norm_num, by apply Complex.ext <;> norm_num⟩
  · left; exact ⟨-2, by norm_num, by apply Complex.ext <;> simp⟩
  · right; exact ⟨-2, by norm_num, by apply Complex.ext <;> simp⟩
  · left; exact ⟨1, by norm_num, by apply Complex.ext <;> norm_num⟩

end Table

end RationalBilliards
