/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Strata.PiecewiseSimilarities
import RationalBilliards.Sec15_LShape.CrossToL
import RationalBilliards.Sec14_Billiards.PolygonConstant
import RationalBilliards.Sec14_Billiards.RectangleConstant

/-!
# The unfolding of the L-shaped table, divided by two, is the L with opposite sides glued

Paper v14, tex 5656–5658: "Unfold the area-one billiard in four copies, forget the five regular
vertex marks and divide lengths by two."

The four copies `g Q(a, b)` lie in the plane as a cross.  `ofUnfolding` takes the point of the
unfolding at the position `ζ` of the copy `g Q` to `Dims.cross ζ`, the point `ζ/2` of the cross of
half size, seen in the L with opposite sides glued.  It respects the gluing of the unfolding (`x` in
`g Q` is glued to the same point of `g r Q` for `x` on a side with reflection `r`).

* `similar`: it is put together from similarities `z ↦ z/2 + const`;
* `injective_ofUnfolding`: it is injective, hence a homeomorphism (`Similar.homeo`).
-/

open Set Filter Topology Metric Function
open scoped ComplexConjugate

namespace RationalBilliards
namespace LUnfold

open Sat18 Sat18Cnt GeoSys PolySystem Table

variable {a b : ℝ}

/-! ### The four copies in the plane -/

/-- (D) `g` changes the signs of the coordinates -/
def Signs (g : ℂ ≃ₗᵢ[ℝ] ℂ) (σ τ : ℝ) : Prop :=
  (σ = 1 ∨ σ = -1) ∧ (τ = 1 ∨ τ = -1) ∧ ∀ z, g z = ⟨σ * z.re, τ * z.im⟩

lemma refl_hor {d : ℂ} (h : d.im = 0) (h0 : d.re ≠ 0) (z : ℂ) : linRefl d z = conj z := by
  have : d = (d.re : ℂ) := Complex.ext rfl (by simpa using h)
  rw [this]; exact linRefl_real h0 z

lemma refl_ver {d : ℂ} (h : d.re = 0) (h0 : d.im ≠ 0) (z : ℂ) : linRefl d z = -conj z := by
  have : d = (d.im : ℂ) * Complex.I := Complex.ext (by simpa using h) (by simp)
  rw [this]; exact linRefl_imag h0 z

section Table

variable (ha : 0 < a) (ha1 : a < 1) (hb : 0 < b) (hb1 : b < 1)

/-- the numbers of the table and of the L -/
lemma dims_eq : (lDims ha ha1 hb hb1).a₀ = lScale a b * a ∧
    (lDims ha ha1 hb hb1).b₀ = lScale a b * b ∧
    (lDims ha ha1 hb hb1).a₀ + (lDims ha ha1 hb hb1).a₁ = lScale a b ∧
    (lDims ha ha1 hb hb1).b₀ + (lDims ha ha1 hb hb1).b₁ = lScale a b := by
  refine ⟨rfl, rfl, ?_, ?_⟩
  · change lScale a b * a + lScale a b * (1 - a) = _; ring
  · change lScale a b * b + lScale a b * (1 - b) = _; ring

/-- the sides: horizontal or vertical -/
lemma side_cases {m : ℂ × ℂ} (hm : m ∈ (Table.LShape a b).sides) :
    m = (⟨0, 0⟩, ⟨lScale a b, 0⟩) ∨ m = (⟨lScale a b, 0⟩, ⟨lScale a b, lScale a b * b⟩) ∨
    m = (⟨lScale a b, lScale a b * b⟩, ⟨lScale a b * a, lScale a b * b⟩) ∨
    m = (⟨lScale a b * a, lScale a b * b⟩, ⟨lScale a b * a, lScale a b⟩) ∨
    m = (⟨lScale a b * a, lScale a b⟩, ⟨0, lScale a b⟩) ∨
    m = (⟨0, lScale a b⟩, ⟨0, 0⟩) := by
  simpa only [Table.LShape, Finset.mem_insert, Finset.mem_singleton] using hm

/-- the points of a segment lie between the ends -/
lemma mem_seg_re {p q z : ℂ} (hz : z ∈ segment ℝ p q) :
    ∃ t, 0 ≤ t ∧ t ≤ 1 ∧ z.re = p.re + t * (q.re - p.re) ∧ z.im = p.im + t * (q.im - p.im) := by
  obtain ⟨t, h0, h1, rfl⟩ := mem_seg_iff.1 hz
  exact ⟨t, h0, h1, by rw [Complex.add_re, Complex.re_ofReal_mul, Complex.sub_re],
    by rw [Complex.add_im, Complex.im_ofReal_mul, Complex.sub_im]⟩

include ha ha1 hb hb1

/-- the group consists of changes of signs -/
lemma exists_signs {g : ℂ ≃ₗᵢ[ℝ] ℂ} (hg : g ∈ (Table.LShape a b).reflGroup) :
    ∃ σ τ, Signs g σ τ := by
  have := (lDims ha ha1 hb hb1).ha₀; have := (lDims ha ha1 hb hb1).ha₁
  have := (lDims ha ha1 hb hb1).hb₀; have := (lDims ha ha1 hb hb1).hb₁
  obtain ⟨e1, e2, e3, e4⟩ := dims_eq ha ha1 hb hb1
  have h1 : ∀ σ : ℝ, σ = 1 ∨ σ = -1 → ∀ σ' : ℝ, σ' = 1 ∨ σ' = -1 →
      (σ * σ' = 1 ∨ σ * σ' = -1) ∧ σ * σ = 1 := by
    rintro σ (rfl | rfl) σ' (rfl | rfl) <;> norm_num
  unfold reflGroup at hg
  induction hg using Subgroup.closure_induction with
  | mem x hx =>
    obtain ⟨m, hm, rfl⟩ := hx
    have key : (m.2 - m.1).im = 0 ∧ (m.2 - m.1).re ≠ 0 ∨
        (m.2 - m.1).re = 0 ∧ (m.2 - m.1).im ≠ 0 := by
      rcases side_cases hm with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp only [Complex.sub_re, Complex.sub_im]
      · left; constructor <;> [ring; (apply ne_of_gt; linarith)]
      · right; constructor <;> [ring; (apply ne_of_gt; linarith)]
      · left; constructor <;> [ring; (apply ne_of_lt; linarith)]
      · right; constructor <;> [ring; (apply ne_of_gt; linarith)]
      · left; constructor <;> [ring; (apply ne_of_lt; linarith)]
      · right; constructor <;> [ring; (apply ne_of_lt; linarith)]
    rcases key with ⟨h, h0⟩ | ⟨h, h0⟩
    · exact ⟨1, -1, Or.inl rfl, Or.inr rfl, fun z => by
        rw [refl_hor h h0]; apply Complex.ext <;> simp⟩
    · exact ⟨-1, 1, Or.inr rfl, Or.inl rfl, fun z => by
        rw [refl_ver h h0]; apply Complex.ext <;> simp⟩
  | one => exact ⟨1, 1, Or.inl rfl, Or.inl rfl, fun z => by apply Complex.ext <;> simp⟩
  | mul x y _ _ hx hy =>
    obtain ⟨σ, τ, h2, h3, h4⟩ := hx
    obtain ⟨σ', τ', h2', h3', h4'⟩ := hy
    refine ⟨σ * σ', τ * τ', (h1 σ h2 σ' h2').1, (h1 τ h3 τ' h3').1, fun z => ?_⟩
    rw [LinearIsometryEquiv.coe_mul, comp_apply, h4', h4]
    apply Complex.ext <;> simp only <;> ring
  | inv x _ hx =>
    obtain ⟨σ, τ, h2, h3, h4⟩ := hx
    refine ⟨σ, τ, h2, h3, fun z => ?_⟩
    refine x.injective ?_
    rw [show x (x⁻¹ z) = z from x.apply_symm_apply z, h4]
    apply Complex.ext <;> simp only
    · rw [← mul_assoc, (h1 σ h2 σ h2).2, one_mul]
    · rw [← mul_assoc, (h1 τ h3 τ h3).2, one_mul]

omit ha ha1 hb hb1 in
lemma Signs.abs {g : ℂ ≃ₗᵢ[ℝ] ℂ} {σ τ : ℝ} (h : Signs g σ τ) (z : ℂ) :
    |(g z).re| = |z.re| ∧ |(g z).im| = |z.im| := by
  obtain ⟨h1, h2, h3⟩ := h
  rw [h3]
  rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;> simp

omit ha ha1 hb hb1 in
/-- the closed table -/
lemma closure_carrier {z : ℂ} (hz : z ∈ closure (Table.LShape a b).carrier) :
    0 ≤ z.re ∧ 0 ≤ z.im ∧ (z.re ≤ lScale a b ∧ z.im ≤ lScale a b * b ∨
      z.re ≤ lScale a b * a ∧ z.im ≤ lScale a b) := by
  have h : closure (Table.LShape a b).carrier ⊆
      (Icc 0 (lScale a b) ×ℂ Icc 0 (lScale a b * b)) ∪
        (Icc 0 (lScale a b * a) ×ℂ Icc 0 (lScale a b)) := by
    refine closure_minimal (union_subset_union ?_ ?_) ?_
    · exact fun w hw => ⟨Ioo_subset_Icc_self hw.1, Ioo_subset_Icc_self hw.2⟩
    · exact fun w hw => ⟨Ioo_subset_Icc_self hw.1, Ioo_subset_Icc_self hw.2⟩
    · exact (isClosed_Icc.reProdIm isClosed_Icc).union (isClosed_Icc.reProdIm isClosed_Icc)
  rcases h hz with ⟨⟨h1, h2⟩, h3, h4⟩ | ⟨⟨h1, h2⟩, h3, h4⟩
  · exact ⟨h1, h3, Or.inl ⟨h2, h4⟩⟩
  · exact ⟨h1, h3, Or.inr ⟨h2, h4⟩⟩

/-- a copy of the closed table is in the cross -/
lemma mem_cross {g : ℂ ≃ₗᵢ[ℝ] ℂ} (hg : g ∈ (Table.LShape a b).reflGroup) {z : ℂ}
    (hz : z ∈ closure (Table.LShape a b).carrier) : g z ∈ (lDims ha ha1 hb hb1).Cross := by
  obtain ⟨σ, τ, h⟩ := exists_signs ha ha1 hb hb1 hg
  obtain ⟨e1, e2, e3, e4⟩ := dims_eq ha ha1 hb hb1
  obtain ⟨h1, h2, h3⟩ := closure_carrier hz
  change _ ∨ _
  rw [(h.abs z).1, (h.abs z).2, e3, e4, e1, e2, abs_of_nonneg h1, abs_of_nonneg h2]
  exact h3

/-- **the map respects the gluing**: a point `z` of a side with the reflection `r` has the same
image in the copy `g Q` and in the copy `g r Q` -/
lemma cross_mirror {g : ℂ ≃ₗᵢ[ℝ] ℂ} (hg : g ∈ (Table.LShape a b).reflGroup) {m : ℂ × ℂ}
    (hm : m ∈ (Table.LShape a b).sides) {z : ℂ} (hz : z ∈ segment ℝ m.1 m.2) :
    (lDims ha ha1 hb hb1).cross (g z) =
      (lDims ha ha1 hb hb1).cross (g (linRefl (m.2 - m.1) z)) := by
  have := (lDims ha ha1 hb hb1).ha₀; have := (lDims ha ha1 hb hb1).ha₁
  have := (lDims ha ha1 hb hb1).hb₀; have := (lDims ha ha1 hb hb1).hb₁
  obtain ⟨e1, e2, e3, e4⟩ := dims_eq ha ha1 hb hb1
  obtain ⟨σ, τ, h⟩ := exists_signs ha ha1 hb hb1 hg
  obtain ⟨k1, k2⟩ := h.abs z
  obtain ⟨-, -, h3⟩ := h
  -- a horizontal side changes the sign of the second coordinate, a vertical one of the first
  have hor : ∀ d : ℂ, d.im = 0 → d.re ≠ 0 → (g (linRefl d z)).re = (g z).re ∧
      (g (linRefl d z)).im = -(g z).im := fun d h h0 => by
    rw [refl_hor h h0, h3, h3]; simp
  have ver : ∀ d : ℂ, d.re = 0 → d.im ≠ 0 → (g (linRefl d z)).re = -(g z).re ∧
      (g (linRefl d z)).im = (g z).im := fun d h h0 => by
    rw [refl_ver h h0, h3, h3]; simp
  obtain ⟨t, t0, t1, h4, h5⟩ := mem_seg_re hz
  rcases side_cases hm with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only at h4 h5 ⊢
  · obtain ⟨a1, a2⟩ := hor ((⟨lScale a b, 0⟩ : ℂ) - ⟨0, 0⟩) (by simp) (by
      simp only [Complex.sub_re]; apply ne_of_gt; linarith)
    refine congrArg _ (Complex.ext a1.symm ?_)
    have : (g z).im = 0 := by
      rw [← abs_eq_zero, k2, h5]; simp
    rw [a2, this, neg_zero]
  · obtain ⟨a1, a2⟩ := ver ((⟨lScale a b, lScale a b * b⟩ : ℂ) - ⟨lScale a b, 0⟩) (by simp) (by
      simp only [Complex.sub_im]; apply ne_of_gt; linarith)
    refine Dims.cross_re _ a2 a1 (Or.inl ?_)
    have h6 : z.re = lScale a b := by rw [h4]; ring
    have h7 : 0 ≤ z.im ∧ z.im ≤ lScale a b * b := by rw [h5]; constructor <;> nlinarith
    rw [k1, k2, e3, e2, h6, abs_of_nonneg h7.1, abs_of_nonneg (by linarith)]
    exact ⟨rfl, h7.2⟩
  · obtain ⟨a1, a2⟩ := hor
      ((⟨lScale a b * a, lScale a b * b⟩ : ℂ) - ⟨lScale a b, lScale a b * b⟩) (by simp) (by
      simp only [Complex.sub_re]; apply ne_of_lt; linarith)
    refine Dims.cross_im _ a1 a2 (Or.inr ?_)
    have h6 : z.im = lScale a b * b := by rw [h5]; ring
    have h7 : lScale a b * a ≤ z.re ∧ z.re ≤ lScale a b := by rw [h4]; constructor <;> nlinarith
    rw [k1, k2, e3, e2, e1, h6, abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
    exact ⟨rfl, h7⟩
  · obtain ⟨a1, a2⟩ := ver
      ((⟨lScale a b * a, lScale a b⟩ : ℂ) - ⟨lScale a b * a, lScale a b * b⟩) (by simp) (by
      simp only [Complex.sub_im]; apply ne_of_gt; linarith)
    refine Dims.cross_re _ a2 a1 (Or.inr ?_)
    have h6 : z.re = lScale a b * a := by rw [h4]; ring
    have h7 : lScale a b * b ≤ z.im ∧ z.im ≤ lScale a b := by rw [h5]; constructor <;> nlinarith
    rw [k1, k2, e4, e2, e1, h6, abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
    exact ⟨rfl, h7⟩
  · obtain ⟨a1, a2⟩ := hor ((⟨0, lScale a b⟩ : ℂ) - ⟨lScale a b * a, lScale a b⟩) (by simp) (by
      simp only [Complex.sub_re]; apply ne_of_lt; linarith)
    refine Dims.cross_im _ a1 a2 (Or.inl ?_)
    have h6 : z.im = lScale a b := by rw [h5]; ring
    have h7 : 0 ≤ z.re ∧ z.re ≤ lScale a b * a := by rw [h4]; constructor <;> nlinarith
    rw [k1, k2, e4, e1, h6, abs_of_nonneg h7.1, abs_of_nonneg (by linarith)]
    exact ⟨rfl, h7.2⟩
  · obtain ⟨a1, a2⟩ := ver ((⟨0, 0⟩ : ℂ) - ⟨0, lScale a b⟩) (by simp) (by
      simp only [Complex.sub_im]; apply ne_of_lt; linarith)
    refine congrArg _ (Complex.ext ?_ a2.symm)
    have : (g z).re = 0 := by
      rw [← abs_eq_zero, k1, h4]; simp
    rw [a1, this, neg_zero]

/-- a point of an open cell is an inner point of the table, not on the lines of the sides -/
lemma cel_generic (hQ : (Table.LShape a b).IsPolygonalDomain) {σ : CellIx (Table.LShape a b)}
    {z : ℂ} (hz : z ∈ cel σ) : 0 < z.re ∧ 0 < z.im ∧ z.re < lScale a b ∧ z.im < lScale a b ∧
      z.re ≠ lScale a b * a ∧ z.im ≠ lScale a b * b := by
  have := (lDims ha ha1 hb hb1).ha₀; have := (lDims ha ha1 hb hb1).ha₁
  have := (lDims ha ha1 hb hb1).hb₀; have := (lDims ha ha1 hb hb1).hb₁
  obtain ⟨e1, e2, e3, e4⟩ := dims_eq ha ha1 hb hb1
  have h1 := cell_subset hQ σ hz
  have h2 : ∀ m (hm : m ∈ (Table.LShape a b).sides), hh (lnOf hm 0) z ≠ 0 := fun m hm h0 => by
    have := mem_cellQ.1 hz (lnOf hm 0)
    rw [h0, mul_zero] at this; exact lt_irrefl _ this
  have m3 : ((⟨lScale a b * a, lScale a b * b⟩, ⟨lScale a b * a, lScale a b⟩) : ℂ × ℂ) ∈
      (Table.LShape a b).sides := by simp [Table.LShape]
  have m4 : ((⟨lScale a b, lScale a b * b⟩, ⟨lScale a b * a, lScale a b * b⟩) : ℂ × ℂ) ∈
      (Table.LShape a b).sides := by simp [Table.LShape]
  have h3 := h2 _ m3
  have h4 := h2 _ m4
  have h5 : z.re ≠ lScale a b * a := fun h => h3 (by
    rw [hh_zero]
    have hd : lScale a b - lScale a b * b ≠ 0 := by apply ne_of_gt; linarith
    have : z = (⟨lScale a b * a, lScale a b * b⟩ : ℂ) +
        (((z.im - lScale a b * b) / (lScale a b - lScale a b * b) : ℝ) : ℂ) *
          ((⟨lScale a b * a, lScale a b⟩ : ℂ) - ⟨lScale a b * a, lScale a b * b⟩) := by
      apply Complex.ext
      · rw [Complex.add_re, Complex.re_ofReal_mul, Complex.sub_re, h]; ring
      · rw [Complex.add_im, Complex.im_ofReal_mul, Complex.sub_im, div_mul_cancel₀ _ hd]; ring
    rw [this]
    refine ht_on _ (fun h0 => hd ?_) _
    have := congrArg Complex.im h0; simpa using this)
  have h6 : z.im ≠ lScale a b * b := fun h => h4 (by
    rw [hh_zero]
    have hd : lScale a b * a - lScale a b ≠ 0 := by apply ne_of_lt; linarith
    have : z = (⟨lScale a b, lScale a b * b⟩ : ℂ) +
        (((z.re - lScale a b) / (lScale a b * a - lScale a b) : ℝ) : ℂ) *
          ((⟨lScale a b * a, lScale a b * b⟩ : ℂ) - ⟨lScale a b, lScale a b * b⟩) := by
      apply Complex.ext
      · rw [Complex.add_re, Complex.re_ofReal_mul, Complex.sub_re, div_mul_cancel₀ _ hd]; ring
      · rw [Complex.add_im, Complex.im_ofReal_mul, Complex.sub_im, h]; ring
    rw [this]
    refine ht_on _ (fun h0 => hd ?_) _
    have := congrArg Complex.re h0; simpa using this)
  rcases h1 with ⟨⟨a1, a2⟩, a3, a4⟩ | ⟨⟨a1, a2⟩, a3, a4⟩
  · exact ⟨a1, a3, a2, by linarith, h5, h6⟩
  · exact ⟨a1, a3, by linarith, a4, h5, h6⟩

/-! ### The map -/

variable (hQ : (Table.LShape a b).IsPolygonalDomain)

omit ha ha1 hb hb1 in
include hQ in
lemma closure_cel (σ : CellIx (Table.LShape a b)) :
    closure (cel σ) ⊆ closure (Table.LShape a b).carrier := closure_mono (cell_subset hQ σ)

omit ha ha1 hb hb1 in
/-- a point of a closed piece of the unfolding is a point of a copy of the closed cell -/
lemma exists_preimage {i : (Table.LShape a b).reflGroup × CellIx (Table.LShape a b)} {z : ℂ}
    (hz : z ∈ closure ((cutSys hQ).piece i)) :
    ∃ w ∈ closure (cel i.2), (i.1 : ℂ ≃ₗᵢ[ℝ] ℂ) w = z := by
  obtain ⟨w, rfl⟩ := (i.1 : ℂ ≃ₗᵢ[ℝ] ℂ).surjective z
  exact ⟨w, mem_closure_piece.1 hz, rfl⟩

lemma piece_cross {i : (Table.LShape a b).reflGroup × CellIx (Table.LShape a b)} {z : ℂ}
    (hz : z ∈ closure ((cutSys hQ).piece i)) : z ∈ (lDims ha ha1 hb hb1).Cross := by
  obtain ⟨w, hw, rfl⟩ := exists_preimage hQ hz
  exact mem_cross ha ha1 hb hb1 i.1.2 (closure_cel hQ _ hw)

/-- points glued in the unfolding have the same image -/
lemma cross_gstep {p q : (Table.LShape a b).reflGroup × CellIx (Table.LShape a b) × ℂ}
    (h : GStep (cutSys hQ) ((p.1, p.2.1), p.2.2) ((q.1, q.2.1), q.2.2)) :
    (lDims ha ha1 hb hb1).cross p.2.2 = (lDims ha ha1 hb hb1).cross q.2.2 := by
  obtain ⟨g, σ, z⟩ := p
  obtain ⟨g', σ', z'⟩ := q
  obtain ⟨e', he', hz, h⟩ := h
  obtain ⟨e, he, rfl⟩ := (mem_cutSides hQ).1 he'
  have h1 : z' = z + (cutSys hQ).shift (g, σ) (orientSide (g : ℂ ≃ₗᵢ[ℝ] ℂ) e) := congrArg Prod.snd h
  simp only at h1 hz ⊢
  rw [segment_orientSide] at hz
  obtain ⟨w, hw, rfl⟩ := hz
  by_cases hin : openSegment ℝ e.1 e.2 ⊆ (Table.LShape a b).carrier
  · have h2 := shift_in hQ (g, σ) hin
    simp only at h2
    rw [h1, h2, add_zero]
  · obtain ⟨m, hm, -, hem, hpar⟩ := (edge_cases hQ he).resolve_left hin
    have h2 := shift_mir hQ (g, σ) hin
    simp only at h2
    have h3 : linRefl (e.2 - e.1) = linRefl (m.2 - m.1) :=
      linRefl_eq_of_parallel he.dir_ne (sub_ne_zero.2 (hQ.side_ne m hm).symm) hpar
    have h4 : z' = (g : ℂ ≃ₗᵢ[ℝ] ℂ) (linRefl (m.2 - m.1) w) := by
      rw [h1, h2, ← h3, ← map_add]
      congr 1
      obtain ⟨t, -, -, rfl⟩ := mem_seg_iff.1 hw
      rw [map_add, ← Complex.real_smul, LinearIsometryEquiv.map_smul, linRefl_self]; ring
    rw [h4]
    exact cross_mirror ha ha1 hb hb1 g.2 hm (hem hw)

variable (H : GeoSys (cutSys hQ))

/-- (D) **the map from the unfolding of the table to the surface of the L** -/
noncomputable def ofUnfolding : H.Space → (lDims ha ha1 hb hb1).Sf :=
  Quot.lift (fun p : Sat18.Pt (cutSys hQ) => (lDims ha ha1 hb hb1).cross p.2.1) fun p q h =>
    cross_gstep ha ha1 hb hb1 hQ (p := (p.1.1, p.1.2, p.2.1)) (q := (q.1.1, q.1.2, q.2.1)) h

/-- the position in the plane decides -/
lemma ofUnfolding_pt (i : (Table.LShape a b).reflGroup × CellIx (Table.LShape a b)) (z : ℂ)
    (hz : z ∈ closure ((cutSys hQ).piece i)) :
    ofUnfolding ha ha1 hb hb1 hQ H (H.pt i z hz) = (lDims ha ha1 hb hb1).cross z := rfl

/-- **lengths are divided by two** -/
noncomputable def similar : Similar H (lDims ha ha1 hb hb1).geoSys (1 / 2)
    (ofUnfolding ha ha1 hb hb1 hQ H) where
  pos := by norm_num
  J := Fin 5
  A _ j := (lDims ha ha1 hb hb1).Part j
  closed _ j := Dims.isClosed_part _ j
  k _ j := Dims.armPiece j
  q _ j := (lDims ha ha1 hb hb1).armShift j
  cover _ _ hz := Dims.exists_part _ (piece_cross ha ha1 hb hb1 hQ hz)
  eq i j z hz hj := by
    have h := Dims.part_mem _ (piece_cross ha ha1 hb hb1 hQ hz) hj
    refine ⟨h, ?_⟩
    rw [ofUnfolding_pt, Dims.cross_eq _ hj, Dims.ptAt_eq _ h]

/-- **the map is injective** -/
theorem injective_ofUnfolding : Injective (ofUnfolding ha ha1 hb hb1 hQ H) := by
  refine (similar ha ha1 hb hb1 hQ H).injective fun i z hz x hx => ?_
  obtain ⟨e1, e2, e3, e4⟩ := dims_eq ha ha1 hb hb1
  obtain ⟨⟨⟨g', σ'⟩, z', hz'⟩, rfl⟩ := mk_surjective x
  obtain ⟨g, σ⟩ := i
  have hx' : (lDims ha ha1 hb hb1).cross z' = (lDims ha ha1 hb hb1).cross z := hx
  have hc := piece_cross ha ha1 hb hb1 hQ (subset_closure hz)
  obtain ⟨w, hw, rfl⟩ := hz
  obtain ⟨w1, w2, w3, w4, w5, w6⟩ := cel_generic ha ha1 hb hb1 hQ hw
  obtain ⟨s, t, hs⟩ := exists_signs ha ha1 hb hb1 g.2
  obtain ⟨k1, k2⟩ := hs.abs w
  rw [abs_of_pos w1] at k1
  rw [abs_of_pos w2] at k2
  have h1 : (g : ℂ ≃ₗᵢ[ℝ] ℂ) w = z' := by
    refine Dims.cross_inj _ hc (piece_cross ha ha1 hb hb1 hQ hz') ?_ ?_ hx'.symm
    · rw [k1, k2, e3, e4]; exact ⟨w3, w4⟩
    · rw [k1, k2, e1, e2]; exact ⟨w5, w6⟩
  subst h1
  obtain ⟨w', hw', h2⟩ := exists_preimage hQ hz'
  simp only at hw' h2
  obtain ⟨s', t', hs'⟩ := exists_signs ha ha1 hb hb1 g'.2
  obtain ⟨k3, k4⟩ := hs'.abs w'
  obtain ⟨c1, c2, -⟩ := closure_carrier (closure_cel hQ _ hw')
  rw [h2, k1, abs_of_nonneg c1] at k3
  rw [h2, k2, abs_of_nonneg c2] at k4
  obtain rfl : w = w' := Complex.ext k3 k4
  -- the copies are the same
  have h3 := h2
  rw [hs.2.2, hs'.2.2] at h3
  have h4 : s' = s := mul_right_cancel₀ w1.ne' (congrArg Complex.re h3)
  have h5 : t' = t := mul_right_cancel₀ w2.ne' (congrArg Complex.im h3)
  obtain rfl : g' = g := Subtype.ext (LinearIsometryEquiv.ext fun y => by
    rw [hs.2.2, hs'.2.2, h4, h5])
  have h6 := Pt_indep H (g := g') (cell_subset hQ _ hw) hw' (subset_closure hw)
  rw [Pt_eq H hw', Pt_eq H (subset_closure hw)] at h6
  exact h6

end Table

end LUnfold
end RationalBilliards
