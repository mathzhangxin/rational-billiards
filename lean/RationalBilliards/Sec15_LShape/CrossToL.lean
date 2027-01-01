/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Strata.TrajectoriesAreGeodesics
import RationalBilliards.Sec15_LShape.LSurfaceInStratum

/-!
# From the cross to the L

The four reflected copies of the L-shaped table form a cross in the plane, twice as wide and twice
as high as the table.  The cross, divided by two and with opposite sides glued, is the L with
opposite sides glued: the right half arm and the left half arm of the cross are the right and the
left half of the second column of the L, and the same for the rows.  `cross D` is this map
from the plane to the surface of the L with the dimensions `D`; it is `z ↦ z/2 + const` on each of
five closed parts (`cross_eq`), and it takes the same value at the points of opposite sides of the
cross (`cross_re`, `cross_im`).
-/

open Set Filter Topology Metric Function

namespace RationalBilliards
namespace PolySystem.Dims

open Sat18 GeoSys PolySystem
open PolySystem.Three (nx)

variable (D : Dims)

/-- the closed pieces -/
lemma mem_closedPiece {i : Fin 3} {z : ℂ} : z ∈ closure (D.surf.piece i) ↔
    (0 ≤ z.re ∧ z.re ≤ D.wd i) ∧ 0 ≤ z.im ∧ z.im ≤ D.hg i := by
  change z ∈ closure (Ioo 0 (D.wd i) ×ℂ Ioo 0 (D.hg i)) ↔ _
  rw [Complex.closure_reProdIm, closure_Ioo (D.wd_pos i).ne, closure_Ioo (D.hg_pos i).ne]
  rfl

lemma mem_openPiece {i : Fin 3} {z : ℂ} : z ∈ D.surf.piece i ↔
    (0 < z.re ∧ z.re < D.wd i) ∧ 0 < z.im ∧ z.im < D.hg i := Iff.rfl

open Classical in
/-- (D) the point of the surface at the position `z` of the piece `i` -/
noncomputable def ptAt (i : Fin 3) (z : ℂ) : D.Sf :=
  if h : z ∈ closure (D.surf.piece i) then D.geoSys.pt i z h else Classical.arbitrary _

lemma ptAt_eq {i : Fin 3} {z : ℂ} (h : z ∈ closure (D.surf.piece i)) :
    D.ptAt i z = D.geoSys.pt i z h := by simp only [ptAt, h, ↓reduceDIte]

/-- the gluing of the L -/
lemma ptAt_glue (i : Fin 3) (j : Fin 4) {z z' : ℂ} (hz : z ∈ segment ℝ (D.s i j).1 (D.s i j).2)
    (hz' : z' = z + D.shd i j) : D.ptAt i z = D.ptAt (nx i j) z' := by
  subst hz'
  have h1 : z ∈ closure (D.surf.piece i) :=
    frontier_subset_closure (D.geoSys.side_mem_closure (D.s_mem i j) hz)
  have h2 : GStep D.surf (i, z) (nx i j, z + D.shd i j) :=
    ⟨_, D.s_mem i j, hz, by rw [next_s, shift_s]⟩
  have h3 : z + D.shd i j ∈ closure (D.surf.piece (nx i j)) :=
    frontier_subset_closure (mem_frontier_of_gstep D.isTranslationSurface h2).2
  rw [ptAt_eq D h1, ptAt_eq D h3]
  exact mk_eq_of_gstep (p := ⟨i, z, h1⟩) (q := ⟨nx i j, _, h3⟩) h2

lemma mem_seg_hor {p q z : ℂ} (h : p.im = q.im) (hz : z.im = p.im) (hne : p.re ≠ q.re)
    (h1 : p.re ≤ z.re ∧ z.re ≤ q.re ∨ q.re ≤ z.re ∧ z.re ≤ p.re) : z ∈ segment ℝ p q := by
  rw [segment_eq_image_lineMap]
  have hd : q.re - p.re ≠ 0 := sub_ne_zero.2 hne.symm
  refine ⟨(z.re - p.re) / (q.re - p.re), ?_, ?_⟩
  · rcases h1 with h1 | h1
    · have : 0 < q.re - p.re := lt_of_le_of_ne (by linarith) hd.symm
      exact ⟨div_nonneg (by linarith) this.le, (div_le_one this).2 (by linarith)⟩
    · have : q.re - p.re < 0 := lt_of_le_of_ne (by linarith) hd
      exact ⟨div_nonneg_of_nonpos (by linarith) this.le, (div_le_one_of_neg this).2 (by linarith)⟩
  · apply Complex.ext
    · rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, Complex.add_re, Complex.real_smul,
        Complex.re_ofReal_mul, Complex.sub_re, div_mul_cancel₀ _ hd, sub_add_cancel]
    · rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, Complex.add_im, Complex.real_smul,
        Complex.im_ofReal_mul, Complex.sub_im, ← h, hz]
      ring

lemma mem_seg_ver {p q z : ℂ} (h : p.re = q.re) (hz : z.re = p.re) (hne : p.im ≠ q.im)
    (h1 : p.im ≤ z.im ∧ z.im ≤ q.im ∨ q.im ≤ z.im ∧ z.im ≤ p.im) : z ∈ segment ℝ p q := by
  rw [segment_eq_image_lineMap]
  have hd : q.im - p.im ≠ 0 := sub_ne_zero.2 hne.symm
  refine ⟨(z.im - p.im) / (q.im - p.im), ?_, ?_⟩
  · rcases h1 with h1 | h1
    · have : 0 < q.im - p.im := lt_of_le_of_ne (by linarith) hd.symm
      exact ⟨div_nonneg (by linarith) this.le, (div_le_one this).2 (by linarith)⟩
    · have : q.im - p.im < 0 := lt_of_le_of_ne (by linarith) hd
      exact ⟨div_nonneg_of_nonpos (by linarith) this.le, (div_le_one_of_neg this).2 (by linarith)⟩
  · apply Complex.ext
    · rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, Complex.add_re, Complex.real_smul,
        Complex.re_ofReal_mul, Complex.sub_re, ← h, hz]
      ring
    · rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, Complex.add_im, Complex.real_smul,
        Complex.im_ofReal_mul, Complex.sub_im, div_mul_cancel₀ _ hd, sub_add_cancel]

/-! ### The five parts -/

/-- (D) the piece of the L for a part of the cross: the middle, the right, left, upper and lower
arm -/
def armPiece : Fin 5 → Fin 3 := ![0, 1, 1, 2, 2]

/-- (D) the translation of a part, after the division by two -/
noncomputable def armShift : Fin 5 → ℂ := ![⟨D.a₀ / 2, D.b₀ / 2⟩, ⟨-D.a₀ / 2, D.b₀ / 2⟩,
  ⟨D.a₁ + D.a₀ / 2, D.b₀ / 2⟩, ⟨D.a₀ / 2, -D.b₀ / 2⟩, ⟨D.a₀ / 2, D.b₁ + D.b₀ / 2⟩]

/-- (D) the parts: the middle rectangle and four half strips -/
def Part : Fin 5 → Set ℂ := ![{z | |z.re| ≤ D.a₀ ∧ |z.im| ≤ D.b₀},
  {z | D.a₀ ≤ z.re ∧ |z.im| ≤ D.b₀}, {z | z.re ≤ -D.a₀ ∧ |z.im| ≤ D.b₀},
  {z | |z.re| ≤ D.a₀ ∧ D.b₀ ≤ z.im}, {z | |z.re| ≤ D.a₀ ∧ z.im ≤ -D.b₀}]

lemma isClosed_part (j : Fin 5) : IsClosed (D.Part j) := by
  have h1 := Complex.continuous_re
  have h2 := Complex.continuous_im
  fin_cases j
  · exact (isClosed_le h1.abs continuous_const).inter (isClosed_le h2.abs continuous_const)
  · exact (isClosed_le continuous_const h1).inter (isClosed_le h2.abs continuous_const)
  · exact (isClosed_le h1 continuous_const).inter (isClosed_le h2.abs continuous_const)
  · exact (isClosed_le h1.abs continuous_const).inter (isClosed_le continuous_const h2)
  · exact (isClosed_le h1.abs continuous_const).inter (isClosed_le h2 continuous_const)

/-- (D) the closed cross -/
def Cross : Set ℂ := {z | |z.re| ≤ D.a₀ + D.a₁ ∧ |z.im| ≤ D.b₀ ∨
  |z.re| ≤ D.a₀ ∧ |z.im| ≤ D.b₀ + D.b₁}

lemma exists_part {z : ℂ} (hz : z ∈ D.Cross) : ∃ j, z ∈ D.Part j := by
  rcases hz with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rcases le_total z.re D.a₀ with h3 | h3
    · rcases le_total (-D.a₀) z.re with h4 | h4
      · exact ⟨0, abs_le.2 ⟨h4, h3⟩, h2⟩
      · exact ⟨2, h4, h2⟩
    · exact ⟨1, h3, h2⟩
  · rcases le_total z.im D.b₀ with h3 | h3
    · rcases le_total (-D.b₀) z.im with h4 | h4
      · exact ⟨0, h1, abs_le.2 ⟨h4, h3⟩⟩
      · exact ⟨4, h1, h4⟩
    · exact ⟨3, h1, h3⟩

/-- the image of a point of a part -/
lemma part_re (j : Fin 5) (z : ℂ) :
    (D.armShift j + ((1 / 2 : ℝ) : ℂ) * z).re = (D.armShift j).re + z.re / 2 ∧
    (D.armShift j + ((1 / 2 : ℝ) : ℂ) * z).im = (D.armShift j).im + z.im / 2 := by
  constructor
  · rw [Complex.add_re, Complex.re_ofReal_mul]; ring
  · rw [Complex.add_im, Complex.im_ofReal_mul]; ring

lemma part_shift {j j' : Fin 5} {z z' d : ℂ}
    (h1 : (D.armShift j').re + z'.re / 2 = (D.armShift j).re + z.re / 2 + d.re)
    (h2 : (D.armShift j').im + z'.im / 2 = (D.armShift j).im + z.im / 2 + d.im) :
    D.armShift j' + ((1 / 2 : ℝ) : ℂ) * z' = D.armShift j + ((1 / 2 : ℝ) : ℂ) * z + d := by
  apply Complex.ext
  · rw [(D.part_re _ _).1, Complex.add_re _ d, (D.part_re _ _).1, h1]
  · rw [(D.part_re _ _).2, Complex.add_im _ d, (D.part_re _ _).2, h2]

/-- the parts of the cross go into the closed pieces -/
lemma part_mem {j : Fin 5} {z : ℂ} (hz : z ∈ D.Cross) (hj : z ∈ D.Part j) :
    D.armShift j + ((1 / 2 : ℝ) : ℂ) * z ∈ closure (D.surf.piece (armPiece j)) := by
  have := D.ha₀; have := D.ha₁; have := D.hb₀; have := D.hb₁
  rw [mem_closedPiece, (D.part_re j z).1, (D.part_re j z).2]
  have hz' : (|z.re| ≤ D.a₀ + D.a₁ ∧ |z.im| ≤ D.b₀ + D.b₁) := by
    rcases hz with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> constructor <;> linarith
  simp only [abs_le] at hz'
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hz'
  fin_cases j <;> obtain ⟨h5, h6⟩ := hj <;> simp only [abs_le] at h5 h6 <;>
    simp only [armPiece, armShift, wd, hg, Matrix.cons_val, Fin.reduceFinMk, Fin.zero_eta,
      Fin.mk_one] <;>
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith

open Classical in
/-- (D) **the map from the cross to the surface of the L** -/
noncomputable def cross (z : ℂ) : D.Sf :=
  if h : ∃ j, z ∈ D.Part j then
    D.ptAt (armPiece h.choose) (D.armShift h.choose + ((1 / 2 : ℝ) : ℂ) * z) else
    Classical.arbitrary _

/-- two parts other than the middle one meet in the middle one only -/
lemma part_zero {j j' : Fin 5} (hne : j ≠ j') {z : ℂ} (h : z ∈ D.Part j) (h' : z ∈ D.Part j') :
    z ∈ D.Part 0 := by
  have := D.ha₀; have := D.hb₀
  fin_cases j <;> fin_cases j' <;> first
    | exact absurd rfl hne
    | exact h
    | exact h'
    | (obtain ⟨h1, h2⟩ := h
       obtain ⟨h3, h4⟩ := h'
       simp only [abs_le] at h1 h2 h3 h4
       refine ⟨abs_le.2 ⟨?_, ?_⟩, abs_le.2 ⟨?_, ?_⟩⟩ <;> linarith)

/-- on the border of the middle rectangle the two parts agree -/
lemma part_agree {j : Fin 5} {z : ℂ} (h0 : z ∈ D.Part 0) (hj : z ∈ D.Part j) :
    D.ptAt (armPiece 0) (D.armShift 0 + ((1 / 2 : ℝ) : ℂ) * z) =
      D.ptAt (armPiece j) (D.armShift j + ((1 / 2 : ℝ) : ℂ) * z) := by
  have := D.ha₀; have := D.ha₁; have := D.hb₀; have := D.hb₁
  have e0 := D.part_re 0 z
  obtain ⟨h1, h2⟩ := h0
  simp only [abs_le] at h1 h2
  fin_cases j
  · rfl
  · obtain ⟨h3, -⟩ := hj
    have h4 : z.re = D.a₀ := le_antisymm h1.2 h3
    refine D.ptAt_glue 0 1 (mem_seg_ver rfl ?_ ?_ (Or.inl ⟨?_, ?_⟩)) ?_
    · rw [e0.1, h4]; simp only [armShift, s, wd, Matrix.cons_val]; ring
    · exact D.hb₀.ne
    · rw [e0.2]; simp only [armShift, s, Matrix.cons_val]; linarith
    · rw [e0.2]; simp only [armShift, s, hg, Matrix.cons_val]; linarith
    · refine D.part_shift ?_ ?_
      · simp only [armShift, shd, wd, Matrix.cons_val, Fin.mk_one]; ring
      · simp only [armShift, shd, wd, Matrix.cons_val, Fin.mk_one]; ring
  · obtain ⟨h3, -⟩ := hj
    have h4 : z.re = -D.a₀ := le_antisymm h3 h1.1
    refine D.ptAt_glue 0 3 (mem_seg_ver rfl ?_ ?_ (Or.inr ⟨?_, ?_⟩)) ?_
    · rw [e0.1, h4]; simp only [armShift, s, Matrix.cons_val]; ring
    · exact D.hb₀.ne'
    · rw [e0.2]; simp only [armShift, s, Matrix.cons_val]; linarith
    · rw [e0.2]; simp only [armShift, s, hg, Matrix.cons_val]; linarith
    · refine D.part_shift ?_ ?_
      · rw [h4]; simp only [armShift, shd, wd, nx, Matrix.cons_val, Fin.reduceFinMk]; ring
      · simp only [armShift, shd, Matrix.cons_val, Fin.reduceFinMk]; ring
  · obtain ⟨-, h3⟩ := hj
    have h4 : z.im = D.b₀ := le_antisymm h2.2 h3
    refine D.ptAt_glue 0 2 (mem_seg_hor rfl ?_ ?_ (Or.inr ⟨?_, ?_⟩)) ?_
    · rw [e0.2, h4]; simp only [armShift, s, hg, Matrix.cons_val]; ring
    · exact D.ha₀.ne'
    · rw [e0.1]; simp only [armShift, s, Matrix.cons_val]; linarith
    · rw [e0.1]; simp only [armShift, s, wd, Matrix.cons_val]; linarith
    · refine D.part_shift ?_ ?_
      · simp only [armShift, shd, Matrix.cons_val, Fin.reduceFinMk]; ring
      · simp only [armShift, shd, hg, Matrix.cons_val, Fin.reduceFinMk]; ring
  · obtain ⟨-, h3⟩ := hj
    have h4 : z.im = -D.b₀ := le_antisymm h3 h2.1
    refine D.ptAt_glue 0 0 (mem_seg_hor rfl ?_ ?_ (Or.inl ⟨?_, ?_⟩)) ?_
    · rw [e0.2, h4]; simp only [armShift, s, Matrix.cons_val]; ring
    · exact D.ha₀.ne
    · rw [e0.1]; simp only [armShift, s, Matrix.cons_val]; linarith
    · rw [e0.1]; simp only [armShift, s, wd, Matrix.cons_val]; linarith
    · refine D.part_shift ?_ ?_
      · simp only [armShift, shd, Matrix.cons_val, Fin.reduceFinMk]; ring
      · rw [h4]; simp only [armShift, shd, hg, nx, Matrix.cons_val, Fin.reduceFinMk]; ring

/-- **the map on a part** -/
lemma cross_eq {j : Fin 5} {z : ℂ} (hj : z ∈ D.Part j) :
    D.cross z = D.ptAt (armPiece j) (D.armShift j + ((1 / 2 : ℝ) : ℂ) * z) := by
  have h : ∃ j, z ∈ D.Part j := ⟨j, hj⟩
  simp only [cross, h, ↓reduceDIte]
  by_cases hne : h.choose = j
  · rw [hne]
  · have h0 := D.part_zero hne h.choose_spec hj
    rw [← D.part_agree h0 h.choose_spec, ← D.part_agree h0 hj]

/-! ### Opposite sides of the cross -/

/-- opposite vertical sides of the cross go to the same points -/
lemma cross_re {z z' : ℂ} (him : z'.im = z.im) (hre : z'.re = -z.re)
    (h : |z.re| = D.a₀ + D.a₁ ∧ |z.im| ≤ D.b₀ ∨
      |z.re| = D.a₀ ∧ D.b₀ ≤ |z.im| ∧ |z.im| ≤ D.b₀ + D.b₁) : D.cross z = D.cross z' := by
  have := D.ha₀; have := D.ha₁; have := D.hb₀; have := D.hb₁
  wlog hp : 0 ≤ z.re generalizing z z'
  · refine (this (z := z') (z' := z) him.symm (by rw [hre]; ring) ?_ (by linarith)).symm
    rw [him, hre, abs_neg]; exact h
  rw [abs_of_nonneg hp] at h
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
  · have a1 : z ∈ D.Part 1 := ⟨by linarith, h2⟩
    have a2 : z' ∈ D.Part 2 := ⟨by linarith, by rw [him]; exact h2⟩
    rw [D.cross_eq a1, D.cross_eq a2]
    refine congrArg (D.ptAt 1) (Complex.ext ?_ ?_)
    · rw [(D.part_re _ _).1, (D.part_re _ _).1, hre, h1]
      simp only [armShift, Matrix.cons_val]; ring
    · rw [(D.part_re _ _).2, (D.part_re _ _).2, him]; simp only [armShift, Matrix.cons_val]
  · have key : ∀ j : Fin 5, j = 3 ∨ j = 4 → z ∈ D.Part j → z' ∈ D.Part j →
        D.cross z = D.cross z' := fun j hj a1 a2 => by
      have a3 := (D.mem_closedPiece).1 (D.part_mem (Or.inr ⟨by rw [abs_of_nonneg hp, h1], h3⟩) a1)
      rw [(D.part_re _ _).1, (D.part_re _ _).2] at a3
      rw [D.cross_eq a1, D.cross_eq a2]
      rcases hj with rfl | rfl
      all_goals
        refine D.ptAt_glue 2 1 (mem_seg_ver rfl ?_ ?_ (Or.inl ⟨?_, ?_⟩)) ?_
        · rw [(D.part_re _ _).1, h1]; simp only [armShift, s, wd, Matrix.cons_val]; ring
        · exact D.hb₁.ne
        · rw [(D.part_re _ _).2]; exact a3.2.1
        · rw [(D.part_re _ _).2]; exact a3.2.2
        · refine D.part_shift ?_ ?_
          · rw [hre, h1]; simp only [armShift, shd, wd, Matrix.cons_val]; ring
          · rw [him]; simp only [armShift, shd, Matrix.cons_val]; ring
    have b1 : |z.re| ≤ D.a₀ := by rw [abs_of_nonneg hp, h1]
    have b2 : |z'.re| ≤ D.a₀ := by rw [hre, abs_neg]; exact b1
    rcases le_abs'.1 h2 with h4 | h4
    · exact key 4 (Or.inr rfl) ⟨b1, h4⟩ ⟨b2, by rw [him]; exact h4⟩
    · exact key 3 (Or.inl rfl) ⟨b1, h4⟩ ⟨b2, by rw [him]; exact h4⟩

/-- opposite horizontal sides of the cross go to the same points -/
lemma cross_im {z z' : ℂ} (hre : z'.re = z.re) (him : z'.im = -z.im)
    (h : |z.im| = D.b₀ + D.b₁ ∧ |z.re| ≤ D.a₀ ∨
      |z.im| = D.b₀ ∧ D.a₀ ≤ |z.re| ∧ |z.re| ≤ D.a₀ + D.a₁) : D.cross z = D.cross z' := by
  have := D.ha₀; have := D.ha₁; have := D.hb₀; have := D.hb₁
  wlog hp : 0 ≤ z.im generalizing z z'
  · refine (this (z := z') (z' := z) hre.symm (by rw [him]; ring) ?_ (by linarith)).symm
    rw [him, hre, abs_neg]; exact h
  rw [abs_of_nonneg hp] at h
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
  · have a1 : z ∈ D.Part 3 := ⟨h2, by linarith⟩
    have a2 : z' ∈ D.Part 4 := ⟨by rw [hre]; exact h2, by linarith⟩
    rw [D.cross_eq a1, D.cross_eq a2]
    refine congrArg (D.ptAt 2) (Complex.ext ?_ ?_)
    · rw [(D.part_re _ _).1, (D.part_re _ _).1, hre]; simp only [armShift, Matrix.cons_val]
    · rw [(D.part_re _ _).2, (D.part_re _ _).2, him, h1]
      simp only [armShift, Matrix.cons_val]; ring
  · have key : ∀ j : Fin 5, j = 1 ∨ j = 2 → z ∈ D.Part j → z' ∈ D.Part j →
        D.cross z = D.cross z' := fun j hj a1 a2 => by
      have a3 := (D.mem_closedPiece).1 (D.part_mem (Or.inl ⟨h3, by rw [abs_of_nonneg hp, h1]⟩) a1)
      rw [(D.part_re _ _).1, (D.part_re _ _).2] at a3
      rw [D.cross_eq a1, D.cross_eq a2]
      rcases hj with rfl | rfl
      all_goals
        refine D.ptAt_glue 1 2 (mem_seg_hor rfl ?_ ?_ (Or.inr ⟨?_, ?_⟩)) ?_
        · rw [(D.part_re _ _).2, h1]; simp only [armShift, s, hg, Matrix.cons_val]; ring
        · exact D.ha₁.ne'
        · rw [(D.part_re _ _).1]; exact a3.1.1
        · rw [(D.part_re _ _).1]; exact a3.1.2
        · refine D.part_shift ?_ ?_
          · rw [hre]; simp only [armShift, shd, Matrix.cons_val]; ring
          · rw [him, h1]; simp only [armShift, shd, hg, Matrix.cons_val]; ring
    have b1 : |z.im| ≤ D.b₀ := by rw [abs_of_nonneg hp, h1]
    have b2 : |z'.im| ≤ D.b₀ := by rw [him, abs_neg]; exact b1
    rcases le_abs'.1 h2 with h4 | h4
    · exact key 2 (Or.inr rfl) ⟨h4, b1⟩ ⟨by rw [hre]; exact h4, b2⟩
    · exact key 1 (Or.inl rfl) ⟨h4, b1⟩ ⟨by rw [hre]; exact h4, b2⟩

/-- **inside, the map is injective**: `z` is an inner point of the cross, not on the lines of the
sides at the inner corners -/
lemma cross_inj {z z' : ℂ} (hz : z ∈ D.Cross) (hz' : z' ∈ D.Cross)
    (h1 : |z.re| < D.a₀ + D.a₁ ∧ |z.im| < D.b₀ + D.b₁) (h2 : |z.re| ≠ D.a₀ ∧ |z.im| ≠ D.b₀)
    (h : D.cross z = D.cross z') : z = z' := by
  have := D.ha₀; have := D.ha₁; have := D.hb₀; have := D.hb₁
  obtain ⟨j, hj⟩ := D.exists_part hz
  obtain ⟨j', hj'⟩ := D.exists_part hz'
  have m' := D.part_mem hz' hj'
  -- the image is an inner point of the piece
  have m : D.armShift j + ((1 / 2 : ℝ) : ℂ) * z ∈ D.surf.piece (armPiece j) := by
    rw [mem_openPiece, (D.part_re j z).1, (D.part_re j z).2]
    obtain ⟨n1, n2⟩ := h2
    simp only [abs_lt] at h1
    obtain ⟨⟨x1, x2⟩, x3, x4⟩ := h1
    have w1 : ∀ {t x : ℝ}, |x| ≤ t → |x| ≠ t → -t < x ∧ x < t := fun a b =>
      abs_lt.1 (lt_of_le_of_ne a b)
    have w2 : ∀ {t x : ℝ}, 0 < t → t ≤ x → |x| ≠ t → t < x := fun t0 a b =>
      lt_of_le_of_ne a fun e => b (by rw [abs_of_nonneg (by linarith)]; exact e.symm)
    have w3 : ∀ {t x : ℝ}, 0 < t → x ≤ -t → |x| ≠ t → x < -t := fun t0 a b =>
      lt_of_le_of_ne a fun e => b (by rw [abs_of_nonpos (by linarith)]; linarith)
    fin_cases j <;> obtain ⟨h5, h6⟩ := hj
    · have c1 := w1 h5 n1; have c2 := w1 h6 n2
      simp only [armPiece, armShift, wd, hg, Matrix.cons_val, Fin.zero_eta]
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
    · have c1 := w2 D.ha₀ h5 n1; have c2 := w1 h6 n2
      simp only [armPiece, armShift, wd, hg, Matrix.cons_val, Fin.mk_one]
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
    · have c1 := w3 D.ha₀ h5 n1; have c2 := w1 h6 n2
      simp only [armPiece, armShift, wd, hg, Matrix.cons_val, Fin.reduceFinMk]
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
    · have c1 := w1 h5 n1; have c2 := w2 D.hb₀ h6 n2
      simp only [armPiece, armShift, wd, hg, Matrix.cons_val, Fin.reduceFinMk]
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
    · have c1 := w1 h5 n1; have c2 := w3 D.hb₀ h6 n2
      simp only [armPiece, armShift, wd, hg, Matrix.cons_val, Fin.reduceFinMk]
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
  rw [D.cross_eq hj, D.cross_eq hj', ptAt_eq D (subset_closure m), ptAt_eq D m'] at h
  obtain ⟨e1, e2⟩ := D.geoSys.pt_eq m m' h
  have e3 := congrArg Complex.re e2
  have e4 := congrArg Complex.im e2
  rw [(D.part_re _ _).1, (D.part_re _ _).1] at e3
  rw [(D.part_re _ _).2, (D.part_re _ _).2] at e4
  have hb : |z'.re| ≤ D.a₀ + D.a₁ ∧ |z'.im| ≤ D.b₀ + D.b₁ := by
    rcases hz' with ⟨a, b⟩ | ⟨a, b⟩ <;> constructor <;> linarith
  simp only [abs_le, abs_lt] at hb h1
  by_cases hjj : j = j'
  · subst hjj; apply Complex.ext <;> linarith
  · exfalso
    fin_cases j <;> fin_cases j' <;> first
      | exact hjj rfl
      | exact absurd e1 (by decide)
      | (simp only [armShift, Matrix.cons_val, Fin.reduceFinMk, Fin.mk_one] at e3 e4
         linarith [hb.1.1, hb.1.2, hb.2.1, hb.2.2, h1.1.1, h1.1.2, h1.2.1, h1.2.2])

end PolySystem.Dims
end RationalBilliards
