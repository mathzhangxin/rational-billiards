/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec14_Billiards.Examples
import RationalBilliards.Sec14_Billiards.PlaneSegments
import Mathlib.Analysis.Complex.ReImTopology

/-!
# The rectangle and the L-shaped tables are polygonal domains
-/

open Set Complex

namespace RationalBilliards

/-- A product of two intervals is connected. -/
lemma isConnected_reProdIm {s t : Set ℝ} (hs : IsConnected s) (ht : IsConnected t) :
    IsConnected (s ×ℂ t) := by
  have h : s ×ℂ t = Complex.equivRealProdCLM.toHomeomorph ⁻¹' (s ×ˢ t) := by
    ext z; simp [Complex.mem_reProdIm]
  rw [h, Homeomorph.isConnected_preimage]
  exact hs.prod ht

theorem Table.rect_isPolygonalDomain (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    (Table.rect a b).IsPolygonalDomain where
  isOpen := isOpen_Ioo.reProdIm isOpen_Ioo
  isBounded := (Metric.isBounded_Ioo 0 a).reProdIm (Metric.isBounded_Ioo 0 b)
  isConnected := isConnected_reProdIm (isConnected_Ioo ha) (isConnected_Ioo hb)
  frontier_eq := by
    ext z
    simp only [Table.rect, (isOpen_Ioo.reProdIm isOpen_Ioo).frontier_eq, Complex.closure_reProdIm,
      closure_Ioo ha.ne, closure_Ioo hb.ne, mem_sdiff, Complex.mem_reProdIm, mem_Icc, mem_Ioo,
      mem_iUnion, exists_prop, Finset.mem_insert, Finset.mem_singleton, exists_eq_or_imp,
      exists_eq_left, mem_segment_horiz, mem_segment_vert, mem_segment_real]
    constructor
    · rintro ⟨⟨⟨h1, h2⟩, h3, h4⟩, hn⟩
      by_cases hy0 : z.im = 0
      · exact Or.inl ⟨hy0, Or.inl ⟨h1, h2⟩⟩
      by_cases hxa : z.re = a
      · exact Or.inr (Or.inl ⟨hxa, Or.inl ⟨h3, h4⟩⟩)
      by_cases hyb : z.im = b
      · exact Or.inr (Or.inr (Or.inl ⟨hyb, Or.inr ⟨h1, h2⟩⟩))
      by_cases hx0 : z.re = 0
      · exact Or.inr (Or.inr (Or.inr ⟨hx0, Or.inr ⟨h3, h4⟩⟩))
      exact absurd ⟨⟨lt_of_le_of_ne h1 (Ne.symm hx0), lt_of_le_of_ne h2 hxa⟩,
        lt_of_le_of_ne h3 (Ne.symm hy0), lt_of_le_of_ne h4 hyb⟩ hn
    · intro h
      rcases h with ⟨hy, h⟩ | ⟨hx, h⟩ | ⟨hy, h⟩ | ⟨hx, h⟩ <;>
        rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        refine ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, ?_⟩ <;>
        first | linarith | (rintro ⟨⟨_, _⟩, _, _⟩; linarith)
  side_ne := by
    intro e he
    simp only [Table.rect, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl | rfl <;> simp [Complex.ext_iff, ha.ne', hb.ne', ha.ne, hb.ne]
  sides_disjoint := by
    intro e he e' he' hne
    simp only [Table.rect, Finset.mem_insert, Finset.mem_singleton] at he he'
    rcases he with rfl | rfl | rfl | rfl <;> rcases he' with rfl | rfl | rfl | rfl <;>
      first
      | exact absurd rfl hne
      | (rw [Set.disjoint_left]
         intro z h1 h2
         simp only [mem_openSegment_horiz, mem_openSegment_vert, mem_segment_horiz,
           mem_segment_vert, mem_segment_real, mem_openSegment_real ha.ne, mem_openSegment_real
           ha.ne', mem_openSegment_real hb.ne, mem_openSegment_real hb.ne'] at h1 h2
         obtain ⟨h1a, h1b⟩ := h1
         obtain ⟨h2a, h2b⟩ := h2
         rcases h1b with ⟨_, _⟩ | ⟨_, _⟩ <;> rcases h2b with ⟨_, _⟩ | ⟨_, _⟩ <;> linarith)

theorem Table.LShape_isPolygonalDomain (a b : ℝ) (ha : 0 < a) (ha1 : a < 1) (hb : 0 < b)
    (hb1 : b < 1) : (Table.LShape a b).IsPolygonalDomain := by
  have hA : 0 < b + a * (1 - b) := by nlinarith
  have hs : 0 < Table.lScale a b := by
    unfold Table.lScale; exact div_pos one_pos (Real.sqrt_pos.2 hA)
  simp only [Table.LShape]
  set s := Table.lScale a b with hsdef
  have hsa : 0 < s * a := mul_pos hs ha
  have hsb : 0 < s * b := mul_pos hs hb
  have hsa1 : s * a < s := by nlinarith
  have hsb1 : s * b < s := by nlinarith
  have hoA : IsOpen (Ioo 0 s ×ℂ Ioo 0 (s * b)) := isOpen_Ioo.reProdIm isOpen_Ioo
  have hoB : IsOpen (Ioo 0 (s * a) ×ℂ Ioo 0 s) := isOpen_Ioo.reProdIm isOpen_Ioo
  constructor
  · exact hoA.union hoB
  · exact ((Metric.isBounded_Ioo _ _).reProdIm (Metric.isBounded_Ioo _ _)).union
      ((Metric.isBounded_Ioo _ _).reProdIm (Metric.isBounded_Ioo _ _))
  · refine IsConnected.union ⟨⟨s * a / 2, s * b / 2⟩, ?_, ?_⟩
      (isConnected_reProdIm (isConnected_Ioo hs) (isConnected_Ioo hsb))
      (isConnected_reProdIm (isConnected_Ioo hsa) (isConnected_Ioo hs)) <;>
    simp only [Complex.mem_reProdIm, mem_Ioo] <;>
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
  · ext z
    simp only [(hoA.union hoB).frontier_eq, closure_union, Complex.closure_reProdIm,
      closure_Ioo hs.ne, closure_Ioo hsb.ne, closure_Ioo hsa.ne, mem_sdiff, mem_union,
      Complex.mem_reProdIm, mem_Icc, mem_Ioo, mem_iUnion, exists_prop, Finset.mem_insert,
      Finset.mem_singleton, exists_eq_or_imp, exists_eq_left, mem_segment_horiz,
      mem_segment_vert, mem_segment_real, not_or]
    constructor
    · rintro ⟨hcl, hnA, hnB⟩
      rcases hcl with ⟨⟨h1, h2⟩, h3, h4⟩ | ⟨⟨h1, h2⟩, h3, h4⟩
      · by_cases hy0 : z.im = 0
        · exact Or.inl ⟨hy0, Or.inl ⟨h1, h2⟩⟩
        by_cases hxs : z.re = s
        · exact Or.inr (Or.inl ⟨hxs, Or.inl ⟨h3, h4⟩⟩)
        by_cases hx0 : z.re = 0
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hx0, Or.inr ⟨h3, by linarith⟩⟩))))
        have hy : z.im = s * b := by
          by_contra hyb
          exact hnA ⟨⟨lt_of_le_of_ne h1 (Ne.symm hx0), lt_of_le_of_ne h2 hxs⟩,
            lt_of_le_of_ne h3 (Ne.symm hy0), lt_of_le_of_ne h4 hyb⟩
        have hxa : s * a ≤ z.re := by
          rw [← not_lt]; intro hlt
          exact hnB ⟨⟨lt_of_le_of_ne h1 (Ne.symm hx0), hlt⟩, by linarith, by linarith⟩
        exact Or.inr (Or.inr (Or.inl ⟨hy, Or.inr ⟨hxa, h2⟩⟩))
      · by_cases hy0 : z.im = 0
        · exact Or.inl ⟨hy0, Or.inl ⟨h1, by linarith⟩⟩
        by_cases hx0 : z.re = 0
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hx0, Or.inr ⟨h3, h4⟩⟩))))
        by_cases hys : z.im = s
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hys, Or.inr ⟨h1, h2⟩⟩))))
        have hx : z.re = s * a := by
          by_contra hxa
          exact hnB ⟨⟨lt_of_le_of_ne h1 (Ne.symm hx0), lt_of_le_of_ne h2 hxa⟩,
            lt_of_le_of_ne h3 (Ne.symm hy0), lt_of_le_of_ne h4 hys⟩
        have hyb : s * b ≤ z.im := by
          rw [← not_lt]; intro hlt
          exact hnA ⟨⟨by linarith, by linarith⟩, lt_of_le_of_ne h3 (Ne.symm hy0), hlt⟩
        exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hx, Or.inl ⟨hyb, h4⟩⟩)))
    · intro h
      rcases le_total z.im (s * b) with hyb | hyb <;>
      rcases h with ⟨hy, h⟩ | ⟨hx, h⟩ | ⟨hy, h⟩ | ⟨hx, h⟩ | ⟨hy, h⟩ | ⟨hx, h⟩ <;>
        rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        refine ⟨?_, ?_, ?_⟩ <;>
        first
        | (rintro ⟨⟨_, _⟩, _, _⟩; linarith)
        | (left; refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith)
        | (right; refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith)
  · intro e he
    simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [Complex.ext_iff, hs.ne', hs.ne, hsa.ne', hsb.ne, hsa1.ne', hsb1.ne]
  · intro e he e' he' hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at he he'
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases he' with rfl | rfl | rfl | rfl | rfl | rfl <;>
      first
      | exact absurd rfl hne
      | (rw [Set.disjoint_left]
         intro z h1 h2
         simp only [mem_openSegment_horiz, mem_openSegment_vert, mem_segment_horiz,
           mem_segment_vert, mem_segment_real, mem_openSegment_real hs.ne,
           mem_openSegment_real hsb.ne, mem_openSegment_real hsa1.ne',
           mem_openSegment_real hsb1.ne, mem_openSegment_real hsa.ne',
           mem_openSegment_real hs.ne'] at h1 h2
         obtain ⟨h1a, h1b⟩ := h1
         obtain ⟨h2a, h2b⟩ := h2
         rcases h1b with ⟨_, _⟩ | ⟨_, _⟩ <;> rcases h2b with ⟨_, _⟩ | ⟨_, _⟩ <;> linarith)

/-! ### Orientation of the sides -/

lemma Table.leftOriented_of_local (Q : Table)
    (h : ∀ e ∈ Q.sides, ∀ p ∈ openSegment ℝ e.1 e.2, ∃ δ > 0, ∀ w : ℂ, ‖w‖ < δ →
      (p + w ∈ Q.carrier ↔ 0 < (w / (e.2 - e.1)).im)) : Q.LeftOriented := by
  intro e he p hp
  obtain ⟨δ, hδ, h'⟩ := h e he p hp
  exact ⟨δ, hδ, fun w hw => ⟨fun h1 => (h' w hw).2 h1,
    fun h1 h2 => absurd ((h' w hw).1 h2) (not_lt.2 h1.le)⟩⟩

lemma im_div_real {c : ℝ} (hc : 0 < c) (w : ℂ) (d : ℂ) (hd : d = c) :
    0 < (w / d).im ↔ 0 < w.im := by
  subst hd; rw [Complex.div_ofReal_im]; exact div_pos_iff_of_pos_right hc

lemma im_div_negReal {c : ℝ} (hc : 0 < c) (w : ℂ) (d : ℂ) (hd : d = -c) :
    0 < (w / d).im ↔ w.im < 0 := by
  subst hd; rw [← Complex.ofReal_neg, Complex.div_ofReal_im, div_pos_iff]
  constructor
  · rintro (⟨_, h⟩ | ⟨h, _⟩) <;> [linarith; exact h]
  · intro h; exact Or.inr ⟨h, by linarith⟩

lemma im_div_imag {c : ℝ} (hc : 0 < c) (w : ℂ) (d : ℂ) (hd : d = c * I) :
    0 < (w / d).im ↔ w.re < 0 := by
  subst hd
  have : w / ((c : ℂ) * I) = (-(w * I)) / c := by
    field_simp; rw [I_sq]; ring
  rw [this, Complex.div_ofReal_im, div_pos_iff_of_pos_right hc]
  simp

lemma im_div_negImag {c : ℝ} (hc : 0 < c) (w : ℂ) (d : ℂ) (hd : d = -(c * I)) :
    0 < (w / d).im ↔ 0 < w.re := by
  subst hd
  have : w / (-((c : ℂ) * I)) = (w * I) / c := by
    field_simp; rw [I_sq]; ring
  rw [this, Complex.div_ofReal_im, div_pos_iff_of_pos_right hc]
  simp

/-- The sides of the rectangle are oriented counterclockwise. -/
theorem Table.rect_leftOriented (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    (Table.rect a b).LeftOriented := by
  apply Table.leftOriented_of_local
  intro e he p hp
  simp only [Table.rect, Finset.mem_insert, Finset.mem_singleton] at he
  rcases he with rfl | rfl | rfl | rfl <;>
    simp only [mem_openSegment_horiz, mem_openSegment_vert, mem_openSegment_real ha.ne,
      mem_openSegment_real ha.ne', mem_openSegment_real hb.ne, mem_openSegment_real hb.ne']
      at hp <;>
    obtain ⟨hp1, hp2⟩ := hp
  · -- bottom side, from `0` to `a`
    obtain ⟨hx0, hxa⟩ : 0 < p.re ∧ p.re < a := by
      rcases hp2 with h | h; · exact h
      · exact absurd h.1 (by linarith)
    refine ⟨min (min p.re (a - p.re)) b, by positivity, fun w hw => ?_⟩
    have h1 := lt_of_le_of_lt (Complex.abs_re_le_norm w) hw
    have h2 := lt_of_le_of_lt (Complex.abs_im_le_norm w) hw
    rw [abs_lt] at h1 h2
    have := min_le_left (min p.re (a - p.re)) b
    have := min_le_right (min p.re (a - p.re)) b
    have := min_le_left p.re (a - p.re)
    have := min_le_right p.re (a - p.re)
    rw [im_div_real ha w _ (by apply Complex.ext <;> simp)]
    simp only [Table.rect, Complex.mem_reProdIm, mem_Ioo, Complex.add_re, Complex.add_im]
    constructor
    · rintro ⟨_, h, _⟩; linarith
    · intro h; refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
  · -- right side, from `a` to `a + b i`
    obtain ⟨hy0, hyb⟩ : 0 < p.im ∧ p.im < b := by
      rcases hp2 with h | h; · exact h
      · exact absurd h.1 (by linarith)
    refine ⟨min (min p.im (b - p.im)) a, by positivity, fun w hw => ?_⟩
    have h1 := lt_of_le_of_lt (Complex.abs_re_le_norm w) hw
    have h2 := lt_of_le_of_lt (Complex.abs_im_le_norm w) hw
    rw [abs_lt] at h1 h2
    have := min_le_left (min p.im (b - p.im)) a
    have := min_le_right (min p.im (b - p.im)) a
    have := min_le_left p.im (b - p.im)
    have := min_le_right p.im (b - p.im)
    rw [im_div_imag hb w _ (by apply Complex.ext <;> simp)]
    simp only [Table.rect, Complex.mem_reProdIm, mem_Ioo, Complex.add_re, Complex.add_im]
    constructor
    · rintro ⟨⟨_, h⟩, _⟩; linarith
    · intro h; refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
  · -- top side, from `a + b i` to `b i`
    obtain ⟨hx0, hxa⟩ : 0 < p.re ∧ p.re < a := by
      rcases hp2 with h | h
      · exact absurd h.1 (by linarith)
      · exact ⟨h.1, h.2⟩
    refine ⟨min (min p.re (a - p.re)) b, by positivity, fun w hw => ?_⟩
    have h1 := lt_of_le_of_lt (Complex.abs_re_le_norm w) hw
    have h2 := lt_of_le_of_lt (Complex.abs_im_le_norm w) hw
    rw [abs_lt] at h1 h2
    have := min_le_left (min p.re (a - p.re)) b
    have := min_le_right (min p.re (a - p.re)) b
    have := min_le_left p.re (a - p.re)
    have := min_le_right p.re (a - p.re)
    rw [im_div_negReal ha w _ (by apply Complex.ext <;> simp)]
    simp only [Table.rect, Complex.mem_reProdIm, mem_Ioo, Complex.add_re, Complex.add_im]
    constructor
    · rintro ⟨_, _, h⟩; linarith
    · intro h; refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
  · -- left side, from `b i` to `0`
    obtain ⟨hy0, hyb⟩ : 0 < p.im ∧ p.im < b := by
      rcases hp2 with h | h
      · exact absurd h.1 (by linarith)
      · exact ⟨h.1, h.2⟩
    refine ⟨min (min p.im (b - p.im)) a, by positivity, fun w hw => ?_⟩
    have h1 := lt_of_le_of_lt (Complex.abs_re_le_norm w) hw
    have h2 := lt_of_le_of_lt (Complex.abs_im_le_norm w) hw
    rw [abs_lt] at h1 h2
    have := min_le_left (min p.im (b - p.im)) a
    have := min_le_right (min p.im (b - p.im)) a
    have := min_le_left p.im (b - p.im)
    have := min_le_right p.im (b - p.im)
    rw [im_div_negImag hb w _ (by apply Complex.ext <;> simp)]
    simp only [Table.rect, Complex.mem_reProdIm, mem_Ioo, Complex.add_re, Complex.add_im]
    constructor
    · rintro ⟨⟨h, _⟩, _⟩; linarith
    · intro h; refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith

/-- The sides of the L-shaped table are oriented counterclockwise. -/
theorem Table.LShape_leftOriented (a b : ℝ) (ha : 0 < a) (ha1 : a < 1) (hb : 0 < b)
    (hb1 : b < 1) : (Table.LShape a b).LeftOriented := by
  have hA : 0 < b + a * (1 - b) := by nlinarith
  have hs : 0 < Table.lScale a b := by
    unfold Table.lScale; exact div_pos one_pos (Real.sqrt_pos.2 hA)
  apply Table.leftOriented_of_local
  simp only [Table.LShape]
  set s := Table.lScale a b with hsdef
  have hsa : 0 < s * a := mul_pos hs ha
  have hsb : 0 < s * b := mul_pos hs hb
  have hsa1 : s * a < s := by nlinarith
  have hsb1 : s * b < s := by nlinarith
  intro e he p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [mem_openSegment_horiz, mem_openSegment_vert, mem_openSegment_real hs.ne,
      mem_openSegment_real hsb.ne, mem_openSegment_real hsa1.ne', mem_openSegment_real hsb1.ne,
      mem_openSegment_real hsa.ne', mem_openSegment_real hs.ne'] at hp <;>
    obtain ⟨hp1, hp2⟩ := hp
  · obtain ⟨hx0, hx1⟩ : 0 < p.re ∧ p.re < s := by
      rcases hp2 with h | h; · exact h
      · exact absurd h.1 (by linarith)
    refine ⟨min (min p.re (s - p.re)) (s * b), by positivity, fun w hw => ?_⟩
    have h1 := lt_of_le_of_lt (Complex.abs_re_le_norm w) hw
    have h2 := lt_of_le_of_lt (Complex.abs_im_le_norm w) hw
    rw [abs_lt] at h1 h2
    have := min_le_left (min p.re (s - p.re)) (s * b)
    have := min_le_right (min p.re (s - p.re)) (s * b)
    have := min_le_left p.re (s - p.re)
    have := min_le_right p.re (s - p.re)
    rw [im_div_real hs w _ (by apply Complex.ext <;> simp)]
    simp only [mem_union, Complex.mem_reProdIm, mem_Ioo, Complex.add_re, Complex.add_im]
    constructor
    · rintro (⟨⟨_, _⟩, _, _⟩ | ⟨⟨_, _⟩, _, _⟩) <;> linarith
    · intro h
      first
      | (left; refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith)
      | (right; refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith)
  · obtain ⟨hy0, hy1⟩ : 0 < p.im ∧ p.im < s * b := by
      rcases hp2 with h | h; · exact h
      · exact absurd h.1 (by linarith)
    refine ⟨min (min p.im (s * b - p.im)) (s - s * a), by
      have : 0 < s - s * a := by linarith
      positivity, fun w hw => ?_⟩
    have h1 := lt_of_le_of_lt (Complex.abs_re_le_norm w) hw
    have h2 := lt_of_le_of_lt (Complex.abs_im_le_norm w) hw
    rw [abs_lt] at h1 h2
    have := min_le_left (min p.im (s * b - p.im)) (s - s * a)
    have := min_le_right (min p.im (s * b - p.im)) (s - s * a)
    have := min_le_left p.im (s * b - p.im)
    have := min_le_right p.im (s * b - p.im)
    rw [im_div_imag hsb w _ (by apply Complex.ext <;> simp)]
    simp only [mem_union, Complex.mem_reProdIm, mem_Ioo, Complex.add_re, Complex.add_im]
    constructor
    · rintro (⟨⟨_, _⟩, _, _⟩ | ⟨⟨_, _⟩, _, _⟩) <;> linarith
    · intro h
      first
      | (left; refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith)
      | (right; refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith)
  · obtain ⟨hx0, hx1⟩ : s * a < p.re ∧ p.re < s := by
      rcases hp2 with h | h
      · exact absurd h.1 (by linarith)
      · exact h
    refine ⟨min (min (p.re - s * a) (s - p.re)) (s * b), by
      have : 0 < p.re - s * a := by linarith
      have : 0 < s - p.re := by linarith
      positivity, fun w hw => ?_⟩
    have h1 := lt_of_le_of_lt (Complex.abs_re_le_norm w) hw
    have h2 := lt_of_le_of_lt (Complex.abs_im_le_norm w) hw
    rw [abs_lt] at h1 h2
    have := min_le_left (min (p.re - s * a) (s - p.re)) (s * b)
    have := min_le_right (min (p.re - s * a) (s - p.re)) (s * b)
    have := min_le_left (p.re - s * a) (s - p.re)
    have := min_le_right (p.re - s * a) (s - p.re)
    have hc : 0 < s - s * a := by linarith
    rw [im_div_negReal hc w _ (by apply Complex.ext <;> simp)]
    simp only [mem_union, Complex.mem_reProdIm, mem_Ioo, Complex.add_re, Complex.add_im]
    constructor
    · rintro (⟨⟨_, _⟩, _, _⟩ | ⟨⟨_, _⟩, _, _⟩) <;> linarith
    · intro h
      first
      | (left; refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith)
      | (right; refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith)
  · obtain ⟨hy0, hy1⟩ : s * b < p.im ∧ p.im < s := by
      rcases hp2 with h | h; · exact h
      · exact absurd h.1 (by linarith)
    refine ⟨min (min (p.im - s * b) (s - p.im)) (s * a), by
      have : 0 < p.im - s * b := by linarith
      have : 0 < s - p.im := by linarith
      positivity, fun w hw => ?_⟩
    have h1 := lt_of_le_of_lt (Complex.abs_re_le_norm w) hw
    have h2 := lt_of_le_of_lt (Complex.abs_im_le_norm w) hw
    rw [abs_lt] at h1 h2
    have := min_le_left (min (p.im - s * b) (s - p.im)) (s * a)
    have := min_le_right (min (p.im - s * b) (s - p.im)) (s * a)
    have := min_le_left (p.im - s * b) (s - p.im)
    have := min_le_right (p.im - s * b) (s - p.im)
    have hc : 0 < s - s * b := by linarith
    rw [im_div_imag hc w _ (by apply Complex.ext <;> simp)]
    simp only [mem_union, Complex.mem_reProdIm, mem_Ioo, Complex.add_re, Complex.add_im]
    constructor
    · rintro (⟨⟨_, _⟩, _, _⟩ | ⟨⟨_, _⟩, _, _⟩) <;> linarith
    · intro h
      first
      | (left; refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith)
      | (right; refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith)
  · obtain ⟨hx0, hx1⟩ : 0 < p.re ∧ p.re < s * a := by
      rcases hp2 with h | h
      · exact absurd h.1 (by linarith)
      · exact ⟨h.1, h.2⟩
    refine ⟨min (min p.re (s * a - p.re)) (s - s * b), by
      have : 0 < s * a - p.re := by linarith
      have : 0 < s - s * b := by linarith
      positivity, fun w hw => ?_⟩
    have h1 := lt_of_le_of_lt (Complex.abs_re_le_norm w) hw
    have h2 := lt_of_le_of_lt (Complex.abs_im_le_norm w) hw
    rw [abs_lt] at h1 h2
    have := min_le_left (min p.re (s * a - p.re)) (s - s * b)
    have := min_le_right (min p.re (s * a - p.re)) (s - s * b)
    have := min_le_left p.re (s * a - p.re)
    have := min_le_right p.re (s * a - p.re)
    rw [im_div_negReal hsa w _ (by apply Complex.ext <;> simp)]
    simp only [mem_union, Complex.mem_reProdIm, mem_Ioo, Complex.add_re, Complex.add_im]
    constructor
    · rintro (⟨⟨_, _⟩, _, _⟩ | ⟨⟨_, _⟩, _, _⟩) <;> linarith
    · intro h
      first
      | (left; refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith)
      | (right; refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith)
  · obtain ⟨hy0, hy1⟩ : 0 < p.im ∧ p.im < s := by
      rcases hp2 with h | h
      · exact absurd h.1 (by linarith)
      · exact ⟨h.1, h.2⟩
    refine ⟨min (min p.im (s - p.im)) (s * a), by
      have : 0 < s - p.im := by linarith
      positivity, fun w hw => ?_⟩
    have h1 := lt_of_le_of_lt (Complex.abs_re_le_norm w) hw
    have h2 := lt_of_le_of_lt (Complex.abs_im_le_norm w) hw
    rw [abs_lt] at h1 h2
    have := min_le_left (min p.im (s - p.im)) (s * a)
    have := min_le_right (min p.im (s - p.im)) (s * a)
    have := min_le_left p.im (s - p.im)
    have := min_le_right p.im (s - p.im)
    rw [im_div_negImag hs w _ (by apply Complex.ext <;> simp)]
    simp only [mem_union, Complex.mem_reProdIm, mem_Ioo, Complex.add_re, Complex.add_im]
    constructor
    · rintro (⟨⟨_, _⟩, _, _⟩ | ⟨⟨_, _⟩, _, _⟩) <;> linarith
    · intro h
      first
      | (left; refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith)
      | (right; refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith)

end RationalBilliards
