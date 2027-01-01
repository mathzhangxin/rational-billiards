/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec14_Billiards.Bands
import RationalBilliards.Sec14_Billiards.RectFold

/-!
# Three rectangles glued to an L with opposite sides identified: the translation surface

`Dims.surf`: the L-shape with given widths and heights, opposite sides glued by translations (tex
5656-5658: the surface `X` with only its zero marked); `Dims.isTranslationSurface`. Genus and
angle: `Sec15_LShape/LSurfaceGenus.lean`.
-/

open Set Module MeasureTheory Filter Asymptotics Topology

namespace RationalBilliards
namespace PolySystem

namespace Three

/-- (D) the neighbours: bottom, right, top, left -/
def nx : Fin 3 → Fin 4 → Fin 3 := ![![2, 1, 2, 1], ![1, 0, 1, 0], ![0, 2, 0, 2]]

end Three

open Three (nx)

/-- (D) the dimensions of an L: widths of the two columns, heights of the two rows -/
structure Dims where
  /-- the width of the first column -/
  a₀ : ℝ
  /-- the width of the second column -/
  a₁ : ℝ
  /-- the height of the first row -/
  b₀ : ℝ
  /-- the height of the second row -/
  b₁ : ℝ
  ha₀ : 0 < a₀
  ha₁ : 0 < a₁
  hb₀ : 0 < b₀
  hb₁ : 0 < b₁

namespace Dims

variable (D : Dims)

/-- (D) the widths of the rectangles -/
def wd : Fin 3 → ℝ := ![D.a₀, D.a₁, D.a₀]

/-- (D) the heights of the rectangles -/
def hg : Fin 3 → ℝ := ![D.b₀, D.b₀, D.b₁]

/-- (D) the sides of a rectangle: bottom, right, top, left -/
noncomputable def s (i : Fin 3) : Fin 4 → ℂ × ℂ :=
  ![(⟨0, 0⟩, ⟨D.wd i, 0⟩), (⟨D.wd i, 0⟩, ⟨D.wd i, D.hg i⟩), (⟨D.wd i, D.hg i⟩, ⟨0, D.hg i⟩),
    (⟨0, D.hg i⟩, ⟨0, 0⟩)]

/-- (D) the shifts -/
noncomputable def shd (i : Fin 3) : Fin 4 → ℂ :=
  ![⟨0, D.hg (nx i 0)⟩, ⟨-D.wd i, 0⟩, ⟨0, -D.hg i⟩, ⟨D.wd (nx i 3), 0⟩]

lemma wd_pos (i : Fin 3) : 0 < D.wd i := by
  fin_cases i
  exacts [D.ha₀, D.ha₁, D.ha₀]

lemma hg_pos (i : Fin 3) : 0 < D.hg i := by
  fin_cases i
  exacts [D.hb₀, D.hb₀, D.hb₁]

lemma wd_nx (i : Fin 3) : D.wd (nx i 0) = D.wd i ∧ D.wd (nx i 2) = D.wd i := by
  fin_cases i <;> exact ⟨rfl, rfl⟩

lemma hg_nx (i : Fin 3) : D.hg (nx i 1) = D.hg i ∧ D.hg (nx i 3) = D.hg i := by
  fin_cases i <;> exact ⟨rfl, rfl⟩

lemma fst_injective (i : Fin 3) : Function.Injective fun j => (D.s i j).1 := by
  intro j k h
  have h1 := (D.wd_pos i).ne'
  have h2 := (D.hg_pos i).ne'
  fin_cases j <;> fin_cases k <;> simp [s, Complex.ext_iff, h1, h2, h1.symm, h2.symm] at h ⊢

lemma s_injective (i : Fin 3) : Function.Injective (D.s i) := fun _ _ h =>
  D.fst_injective i (congrArg Prod.fst h)

lemma mem_sides {i : Fin 3} {e : ℂ × ℂ} :
    e ∈ (Table.rect (D.wd i) (D.hg i)).sides ↔ ∃ j, D.s i j = e := by
  simp only [Table.rect, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro (rfl | rfl | rfl | rfl)
    exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩, ⟨3, rfl⟩]
  · rintro ⟨j, rfl⟩
    fin_cases j
    exacts [Or.inl rfl, Or.inr (Or.inl rfl), Or.inr (Or.inr (Or.inl rfl)),
      Or.inr (Or.inr (Or.inr rfl))]

/-- (D) the index of a side -/
noncomputable def idx (i : Fin 3) : ℂ × ℂ → Fin 4 := Function.invFun (D.s i)

lemma idx_s (i : Fin 3) (j : Fin 4) : D.idx i (D.s i j) = j :=
  Function.leftInverse_invFun (D.s_injective i) j

/-- (D) **three rectangles glued to an L**: `0` in the corner, `1` to its right, `2` above it, with
opposite sides of the L glued by translations -/
noncomputable def surf : PolySystem (Fin 3) where
  piece i := (Table.rect (D.wd i) (D.hg i)).carrier
  sides i := (Table.rect (D.wd i) (D.hg i)).sides
  marked _ := ∅
  next i e := nx i (D.idx i e)
  lin _ _ := LinearIsometryEquiv.refl ℝ ℂ
  shift i e := D.shd i (D.idx i e)

lemma s_mem (i : Fin 3) (j : Fin 4) : D.s i j ∈ D.surf.sides i := D.mem_sides.2 ⟨j, rfl⟩

lemma next_s (i : Fin 3) (j : Fin 4) : D.surf.next i (D.s i j) = nx i j := by
  show nx i (D.idx i (D.s i j)) = _; rw [idx_s]

lemma shift_s (i : Fin 3) (j : Fin 4) : D.surf.shift i (D.s i j) = D.shd i j := by
  show D.shd i (D.idx i (D.s i j)) = _; rw [idx_s]

lemma glue_s (i : Fin 3) (j : Fin 4) :
    D.surf.glue i (D.s i j) = D.s (nx i j) (j + 2) := by
  show ((D.s i j).2 + D.surf.shift i (D.s i j), (D.s i j).1 + D.surf.shift i (D.s i j)) = _
  rw [shift_s]
  fin_cases i <;> fin_cases j <;>
    simp [s, shd, nx, wd, hg, Prod.ext_iff, Complex.ext_iff]

theorem isTranslationSurface : D.surf.IsTranslationSurface where
  wellFormed :=
    have h := fun i => (Table.rect_isPolygonalDomain _ _ (D.wd_pos i)
      (D.hg_pos i)).billiard_wellFormed
    { isOpen := fun i => (h i).isOpen ()
      isBounded := fun i => (h i).isBounded ()
      frontier_eq := fun i => (h i).frontier_eq ()
      side_ne := fun i => (h i).side_ne ()
      sides_disjoint := fun i => (h i).sides_disjoint ()
      marked_subset := fun i => (h i).marked_subset () }
  leftOriented i := Table.rect_leftOriented _ _ (D.wd_pos i) (D.hg_pos i)
  lin_eq _ _ _ := rfl
  glued_mem i e he := by
    obtain ⟨j, rfl⟩ := D.mem_sides.1 he
    show D.surf.glue i (D.s i j) ∈ _
    rw [glue_s, next_s]; exact D.s_mem _ _
  next_next i e he := by
    obtain ⟨j, rfl⟩ := D.mem_sides.1 he
    show D.surf.next (D.surf.next i (D.s i j)) (D.surf.glue i (D.s i j)) = i
    rw [glue_s, next_s, next_s]
    exact (by decide : ∀ (i : Fin 3) (j : Fin 4), nx (nx i j) (j + 2) = i) i j
  shift_glued i e he := by
    obtain ⟨j, rfl⟩ := D.mem_sides.1 he
    show D.surf.shift (D.surf.next i (D.s i j)) (D.surf.glue i (D.s i j)) =
      -D.surf.shift i (D.s i j)
    rw [glue_s, next_s, shift_s, shift_s]
    fin_cases i <;> fin_cases j <;> simp [shd, nx, wd, hg, Complex.ext_iff]

end Dims
end PolySystem
end RationalBilliards
