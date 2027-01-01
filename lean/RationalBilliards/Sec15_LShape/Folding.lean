/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec14_Billiards.CurvesRegular
import RationalBilliards.Sec15_LShape.FlowInCoordinates

/-!
# Folding the L-shaped surface to the L-shaped table

`X = D.surf` is the unfolding of the table `D.tab` with the marks at the regular vertices
forgotten and lengths divided by two (tex 5656–5658).  The folding sends the centred coordinates
`(y₁, y₂)` in the rectangle `k` of `X` to the point of the table at distances `|y₁|, |y₂|` from
the vertical and horizontal wall that meet at the corner `k`.

* `fold_isCurve`: a trajectory of `X` that does not meet the five regular vertices folds to a
  billiard trajectory of twice the length;
* `unfold_isCurve`: every billiard trajectory off the axes arises in this way.
-/

open Set

namespace RationalBilliards
namespace PolySystem
namespace Dims

variable (D : Dims)

/-- (D) the L-shaped table with these dimensions -/
noncomputable def tab : Table where
  carrier := (Ioo 0 (D.a₀ + D.a₁) ×ℂ Ioo 0 D.b₀) ∪ (Ioo 0 D.a₀ ×ℂ Ioo 0 (D.b₀ + D.b₁))
  sides := {(⟨0, 0⟩, ⟨D.a₀ + D.a₁, 0⟩), (⟨D.a₀ + D.a₁, 0⟩, ⟨D.a₀ + D.a₁, D.b₀⟩),
    (⟨D.a₀ + D.a₁, D.b₀⟩, ⟨D.a₀, D.b₀⟩), (⟨D.a₀, D.b₀⟩, ⟨D.a₀, D.b₀ + D.b₁⟩),
    (⟨D.a₀, D.b₀ + D.b₁⟩, ⟨0, D.b₀ + D.b₁⟩), (⟨0, D.b₀ + D.b₁⟩, ⟨0, 0⟩)}

lemma mem_tab (x y : ℝ) : (⟨x, y⟩ : ℂ) ∈ D.tab.carrier ↔
    ((0 < x ∧ x < D.a₀ + D.a₁) ∧ 0 < y ∧ y < D.b₀) ∨
      ((0 < x ∧ x < D.a₀) ∧ 0 < y ∧ y < D.b₀ + D.b₁) := Iff.rfl

/-- (D) the points inside the vertical walls -/
def OnV (x y : ℝ) : Prop :=
  (x = 0 ∧ 0 < y ∧ y < D.b₀ + D.b₁) ∨ (x = D.a₀ + D.a₁ ∧ 0 < y ∧ y < D.b₀) ∨
    (x = D.a₀ ∧ D.b₀ < y ∧ y < D.b₀ + D.b₁)

/-- (D) the points inside the horizontal walls -/
def OnH (x y : ℝ) : Prop :=
  (y = 0 ∧ 0 < x ∧ x < D.a₀ + D.a₁) ∨ (y = D.b₀ + D.b₁ ∧ 0 < x ∧ x < D.a₀) ∨
    (y = D.b₀ ∧ D.a₀ < x ∧ x < D.a₀ + D.a₁)

lemma linRefl_vert {x y y' : ℝ} (h : y ≠ y') (z : ℂ) :
    linRefl ((⟨x, y'⟩ : ℂ) - ⟨x, y⟩) z = ⟨-z.re, z.im⟩ := by
  have e : ((⟨x, y'⟩ : ℂ) - ⟨x, y⟩) = ((y' - y : ℝ) : ℂ) * Complex.I := by
    apply Complex.ext <;> simp
  rw [e, linRefl_ofReal_mul_I _ (sub_ne_zero.2 h.symm)]
  apply Complex.ext <;> simp

lemma linRefl_horiz {x x' y : ℝ} (h : x ≠ x') (z : ℂ) :
    linRefl ((⟨x', y⟩ : ℂ) - ⟨x, y⟩) z = ⟨z.re, -z.im⟩ := by
  have e : ((⟨x', y⟩ : ℂ) - ⟨x, y⟩) = ((x' - x : ℝ) : ℂ) := by
    apply Complex.ext <;> simp
  rw [e, linRefl_ofReal _ (sub_ne_zero.2 h.symm)]
  apply Complex.ext <;> simp

/-- the six walls -/
lemma mem_walls {e : ℂ × ℂ} : e ∈ D.tab.sides ↔ e = (⟨0, 0⟩, ⟨D.a₀ + D.a₁, 0⟩) ∨
    e = (⟨D.a₀ + D.a₁, 0⟩, ⟨D.a₀ + D.a₁, D.b₀⟩) ∨ e = (⟨D.a₀ + D.a₁, D.b₀⟩, ⟨D.a₀, D.b₀⟩) ∨
    e = (⟨D.a₀, D.b₀⟩, ⟨D.a₀, D.b₀ + D.b₁⟩) ∨
    e = (⟨D.a₀, D.b₀ + D.b₁⟩, ⟨0, D.b₀ + D.b₁⟩) ∨ e = (⟨0, D.b₀ + D.b₁⟩, ⟨0, 0⟩) := by
  simp only [tab, Finset.mem_insert, Finset.mem_singleton]

/-- the billiard state at a vertical wall -/
lemma wall_V {x y : ℝ} (h : D.OnV x y) (μ₁ μ₂ : ℝ) :
    ∃ e ∈ D.tab.sides, (⟨x, y⟩ : ℂ) ∈ openSegment ℝ e.1 e.2 ∧
      D.tab.billiard.crossed ⟨(), ⟨x, y⟩, ⟨μ₁, μ₂⟩⟩ e = ⟨(), ⟨x, y⟩, ⟨-μ₁, μ₂⟩⟩ := by
  have h1 := D.ha₀; have h2 := D.ha₁; have h3 := D.hb₀; have h4 := D.hb₁
  have n4 : D.b₀ + D.b₁ ≠ 0 := by linarith
  rcases h with ⟨rfl, h5⟩ | ⟨rfl, h5⟩ | ⟨rfl, h5⟩
  · have hp : (⟨0, y⟩ : ℂ) ∈ openSegment ℝ (⟨0, D.b₀ + D.b₁⟩ : ℂ) ⟨0, 0⟩ :=
      mem_openSegment_vert.2 ⟨rfl, (mem_openSegment_real n4).2 (Or.inr h5)⟩
    refine ⟨(⟨0, D.b₀ + D.b₁⟩, ⟨0, 0⟩), D.mem_walls.2 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        rfl))))), hp, ?_⟩
    rw [Table.billiard_crossed (e := (⟨0, D.b₀ + D.b₁⟩, ⟨0, 0⟩)) ⟨(), ⟨0, y⟩, ⟨μ₁, μ₂⟩⟩ hp]
    dsimp only
    rw [linRefl_vert n4]
  · have hp : (⟨D.a₀ + D.a₁, y⟩ : ℂ) ∈
        openSegment ℝ (⟨D.a₀ + D.a₁, 0⟩ : ℂ) ⟨D.a₀ + D.a₁, D.b₀⟩ :=
      mem_openSegment_vert.2 ⟨rfl, (mem_openSegment_real h3.ne).2 (Or.inl h5)⟩
    refine ⟨(⟨D.a₀ + D.a₁, 0⟩, ⟨D.a₀ + D.a₁, D.b₀⟩), D.mem_walls.2 (Or.inr (Or.inl rfl)), hp, ?_⟩
    rw [Table.billiard_crossed (e := (⟨D.a₀ + D.a₁, 0⟩, ⟨D.a₀ + D.a₁, D.b₀⟩)) ⟨(), ⟨D.a₀ + D.a₁,
        y⟩, ⟨μ₁, μ₂⟩⟩ hp]
    dsimp only
    rw [linRefl_vert h3.ne]
  · have hne : D.b₀ ≠ D.b₀ + D.b₁ := by linarith
    have hp : (⟨D.a₀, y⟩ : ℂ) ∈ openSegment ℝ (⟨D.a₀, D.b₀⟩ : ℂ) ⟨D.a₀, D.b₀ + D.b₁⟩ :=
      mem_openSegment_vert.2 ⟨rfl, (mem_openSegment_real hne).2 (Or.inl h5)⟩
    refine ⟨(⟨D.a₀, D.b₀⟩, ⟨D.a₀, D.b₀ + D.b₁⟩), D.mem_walls.2 (Or.inr (Or.inr (Or.inr (Or.inl
        rfl)))), hp, ?_⟩
    rw [Table.billiard_crossed (e := (⟨D.a₀, D.b₀⟩, ⟨D.a₀, D.b₀ + D.b₁⟩)) ⟨(), ⟨D.a₀, y⟩, ⟨μ₁,
        μ₂⟩⟩ hp]
    dsimp only
    rw [linRefl_vert hne]

/-- the billiard state at a horizontal wall -/
lemma wall_H {x y : ℝ} (h : D.OnH x y) (μ₁ μ₂ : ℝ) :
    ∃ e ∈ D.tab.sides, (⟨x, y⟩ : ℂ) ∈ openSegment ℝ e.1 e.2 ∧
      D.tab.billiard.crossed ⟨(), ⟨x, y⟩, ⟨μ₁, μ₂⟩⟩ e = ⟨(), ⟨x, y⟩, ⟨μ₁, -μ₂⟩⟩ := by
  have h1 := D.ha₀; have h2 := D.ha₁; have h3 := D.hb₀; have h4 := D.hb₁
  have n4 : D.b₀ + D.b₁ ≠ 0 := by linarith
  rcases h with ⟨rfl, h5⟩ | ⟨rfl, h5⟩ | ⟨rfl, h5⟩
  · have hne : (0 : ℝ) ≠ D.a₀ + D.a₁ := by linarith
    have hp : (⟨x, 0⟩ : ℂ) ∈ openSegment ℝ (⟨0, 0⟩ : ℂ) ⟨D.a₀ + D.a₁, 0⟩ :=
      mem_openSegment_horiz.2 ⟨rfl, (mem_openSegment_real hne).2 (Or.inl h5)⟩
    refine ⟨(⟨0, 0⟩, ⟨D.a₀ + D.a₁, 0⟩), D.mem_walls.2 (Or.inl rfl), hp, ?_⟩
    rw [Table.billiard_crossed (e := (⟨0, 0⟩, ⟨D.a₀ + D.a₁, 0⟩)) ⟨(), ⟨x, 0⟩, ⟨μ₁, μ₂⟩⟩ hp]
    dsimp only
    rw [linRefl_horiz hne]
  · have hp : (⟨x, D.b₀ + D.b₁⟩ : ℂ) ∈
        openSegment ℝ (⟨D.a₀, D.b₀ + D.b₁⟩ : ℂ) ⟨0, D.b₀ + D.b₁⟩ :=
      mem_openSegment_horiz.2 ⟨rfl, (mem_openSegment_real h1.ne').2 (Or.inr h5)⟩
    refine ⟨(⟨D.a₀, D.b₀ + D.b₁⟩, ⟨0, D.b₀ + D.b₁⟩), D.mem_walls.2 (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inl rfl))))), hp, ?_⟩
    rw [Table.billiard_crossed (e := (⟨D.a₀, D.b₀ + D.b₁⟩, ⟨0, D.b₀ + D.b₁⟩)) ⟨(), ⟨x,
        D.b₀ + D.b₁⟩, ⟨μ₁, μ₂⟩⟩ hp]
    dsimp only
    rw [linRefl_horiz h1.ne']
  · have hne : D.a₀ + D.a₁ ≠ D.a₀ := by linarith
    have hp : (⟨x, D.b₀⟩ : ℂ) ∈ openSegment ℝ (⟨D.a₀ + D.a₁, D.b₀⟩ : ℂ) ⟨D.a₀, D.b₀⟩ :=
      mem_openSegment_horiz.2 ⟨rfl, (mem_openSegment_real hne).2 (Or.inr h5)⟩
    refine ⟨(⟨D.a₀ + D.a₁, D.b₀⟩, ⟨D.a₀, D.b₀⟩), D.mem_walls.2 (Or.inr (Or.inr (Or.inl rfl))),
        hp, ?_⟩
    rw [Table.billiard_crossed (e := (⟨D.a₀ + D.a₁, D.b₀⟩, ⟨D.a₀, D.b₀⟩)) ⟨(), ⟨x, D.b₀⟩, ⟨μ₁,
        μ₂⟩⟩ hp]
    dsimp only
    rw [linRefl_horiz hne]

/-- every wall is vertical or horizontal -/
lemma wall_cases {b : State Unit} {e : ℂ × ℂ} (he : e ∈ D.tab.sides)
    (hp : b.pos ∈ openSegment ℝ e.1 e.2) :
    (D.OnV b.pos.re b.pos.im ∧ D.tab.billiard.crossed b e = ⟨(), b.pos, ⟨-b.vel.re, b.vel.im⟩⟩) ∨
    (D.OnH b.pos.re b.pos.im ∧ D.tab.billiard.crossed b e = ⟨(), b.pos, ⟨b.vel.re,
        -b.vel.im⟩⟩) := by
  have h1 := D.ha₀; have h2 := D.ha₁; have h3 := D.hb₀; have h4 := D.hb₁
  rw [Table.billiard_crossed b hp]
  rw [mem_walls] at he
  have n1 : (0 : ℝ) ≠ D.a₀ + D.a₁ := by linarith
  have n2 : D.a₀ + D.a₁ ≠ D.a₀ := by linarith
  have n3 : D.b₀ ≠ D.b₀ + D.b₁ := by linarith
  have n4 : D.b₀ + D.b₁ ≠ 0 := by linarith
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl
  · rw [mem_openSegment_horiz, mem_openSegment_real n1] at hp
    rw [linRefl_horiz n1]
    exact Or.inr ⟨Or.inl ⟨hp.1, hp.2.resolve_right fun h => by linarith [h.1, h.2]⟩, rfl⟩
  · rw [mem_openSegment_vert, mem_openSegment_real h3.ne] at hp
    rw [linRefl_vert h3.ne]
    exact Or.inl ⟨Or.inr (Or.inl ⟨hp.1, hp.2.resolve_right fun h => by linarith [h.1, h.2]⟩), rfl⟩
  · rw [mem_openSegment_horiz, mem_openSegment_real n2] at hp
    rw [linRefl_horiz n2]
    exact Or.inr ⟨Or.inr (Or.inr ⟨hp.1, hp.2.resolve_left fun h => by linarith [h.1, h.2]⟩), rfl⟩
  · rw [mem_openSegment_vert, mem_openSegment_real n3] at hp
    rw [linRefl_vert n3]
    exact Or.inl ⟨Or.inr (Or.inr ⟨hp.1, hp.2.resolve_right fun h => by linarith [h.1, h.2]⟩), rfl⟩
  · rw [mem_openSegment_horiz, mem_openSegment_real h1.ne'] at hp
    rw [linRefl_horiz h1.ne']
    exact Or.inr ⟨Or.inr (Or.inl ⟨hp.1, hp.2.resolve_left fun h => by linarith [h.1, h.2]⟩), rfl⟩
  · rw [mem_openSegment_vert, mem_openSegment_real n4] at hp
    rw [linRefl_vert n4]
    exact Or.inl ⟨Or.inl ⟨hp.1, hp.2.resolve_left fun h => by linarith [h.1, h.2]⟩, rfl⟩

/-! ### The folding -/

/-- (D) the orientation of the corner of the rectangle, first coordinate -/
def e₁ : Fin 3 → ℝ := ![1, -1, 1]
/-- (D) the orientation of the corner of the rectangle, second coordinate -/
def e₂ : Fin 3 → ℝ := ![1, 1, -1]
/-- (D) the corner of the rectangle, first coordinate -/
noncomputable def c₁ : Fin 3 → ℝ := ![0, D.a₀ + D.a₁, 0]
/-- (D) the corner of the rectangle, second coordinate -/
noncomputable def c₂ : Fin 3 → ℝ := ![0, 0, D.b₀ + D.b₁]

/-- (D) the folded state, in the centred coordinates; `α, β` are the absolute values of the
velocity -/
noncomputable def fo (α β : ℝ) (k : Fin 3) (y₁ y₂ : ℝ) : State Unit :=
  ⟨(), ⟨D.c₁ k + e₁ k * |y₁|, D.c₂ k + e₂ k * |y₂|⟩, ⟨e₁ k * sg y₁ * α, e₂ k * sg y₂ * β⟩⟩

/-- (D) **the folding** of the surface to the table -/
noncomputable def fold (A : State (Fin 3)) : State Unit :=
  D.fo |A.vel.re| |A.vel.im| A.piece (sg A.vel.re * (2 * A.pos.re - D.wd A.piece))
    (sg A.vel.im * (2 * A.pos.im - D.hg A.piece))

lemma fold_ct (v : ℂ) (k : Fin 3) (y₁ y₂ : ℝ) :
    D.fold (D.ct v k y₁ y₂) = D.fo |v.re| |v.im| k y₁ y₂ := by
  have h1 : sg v.re * (2 * ((D.wd k + sg v.re * y₁) / 2) - D.wd k) = y₁ := by
    linear_combination y₁ * sg_sq v.re
  have h2 : sg v.im * (2 * ((D.hg k + sg v.im * y₂) / 2) - D.hg k) = y₂ := by
    linear_combination y₂ * sg_sq v.im
  show D.fo _ _ k (sg v.re * (2 * ((D.wd k + sg v.re * y₁) / 2) - D.wd k))
    (sg v.im * (2 * ((D.hg k + sg v.im * y₂) / 2) - D.hg k)) = _
  rw [h1, h2]
  rfl

/-- the folded point of an interior point off the centre lines is in the table -/
lemma fo_mem {α β : ℝ} {k : Fin 3} {y₁ y₂ : ℝ} (h1 : |y₁| < D.wd k) (h2 : |y₂| < D.hg k)
    (h3 : y₁ ≠ 0) (h4 : y₂ ≠ 0) : (D.fo α β k y₁ y₂).pos ∈ D.tab.carrier := by
  have a1 := D.ha₀; have a2 := D.ha₁; have a3 := D.hb₀; have a4 := D.hb₁
  have p1 := abs_pos.2 h3
  have p2 := abs_pos.2 h4
  refine (D.mem_tab _ _).2 ?_
  fin_cases k
  · have h1 : |y₁| < D.a₀ := h1
    have h2 : |y₂| < D.b₀ := h2
    refine Or.inl ?_
    show (0 < 0 + 1 * |y₁| ∧ 0 + 1 * |y₁| < _) ∧ 0 < 0 + 1 * |y₂| ∧ 0 + 1 * |y₂| < _
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
  · have h1 : |y₁| < D.a₁ := h1
    have h2 : |y₂| < D.b₀ := h2
    refine Or.inl ?_
    show (0 < D.a₀ + D.a₁ + -1 * |y₁| ∧ D.a₀ + D.a₁ + -1 * |y₁| < _) ∧ 0 < 0 + 1 * |y₂| ∧
      0 + 1 * |y₂| < _
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
  · have h1 : |y₁| < D.a₀ := h1
    have h2 : |y₂| < D.b₁ := h2
    refine Or.inr ?_
    show (0 < 0 + 1 * |y₁| ∧ 0 + 1 * |y₁| < _) ∧ 0 < D.b₀ + D.b₁ + -1 * |y₂| ∧
      D.b₀ + D.b₁ + -1 * |y₂| < _
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith

/-! ### Trajectories of the surface near a time -/

section Curve

variable {D}

/-- the velocity of a trajectory of a translation surface does not change -/
lemma _root_.RationalBilliards.PolySystem.IsCurve.vel_eq {ι : Type*} {S : PolySystem ι}
    (hS : S.IsTranslationSurface) {c : ℝ → State ι} (h : S.IsCurve c) {t : ℝ} (ht : 0 ≤ t) :
    (c t).vel = (c 0).vel := by
  have hW := hS.wellFormed
  have h1 : ∀ n, (c (S.times c n)).vel = (c 0).vel := fun n => by
    induction n with
    | zero => rfl
    | succ n ih =>
      obtain ⟨h2, h3, h4, -⟩ := h.leg hW (h.times_nonneg hW n)
      obtain ⟨e, h5, -, h7⟩ := IsCurve.turns_eq (d := (c (S.times c n)).fwd _) h2
        (fun s hs hs' => by
          rw [add_sub_assoc, (h3 _ (by linarith) (by linarith)).1, State.fwd_fwd,
            sub_eq_add_neg]) h4
      show (c (S.times c n + _)).vel = _
      rw [h7, crossed_eq hS _ h5]
      exact ih
  obtain ⟨n, h2, h3⟩ := h.exists_index hW ht
  rw [h.eq_fwd hW h2 h3]
  exact h1 n

/-- (D) the shape of a trajectory just before and just after the time `t`: in the rectangle `k` at
the coordinates `y`, then in the rectangle `k'` at the coordinates `z` -/
structure Near (D : Dims) (v : ℂ) (c : ℝ → State (Fin 3)) (t : ℝ) (k k' : Fin 3)
    (y₁ y₂ z₁ z₂ : ℝ) : Prop where
  ex : ∃ ε > 0, (∀ s, 0 < s → s < ε → c (t - s) = D.ct v k (y₁ - 2 * |v.re| * s) (y₂ - 2 * |v.im|
      * s) ∧
      |y₁ - 2 * |v.re| * s| < D.wd k ∧ |y₂ - 2 * |v.im| * s| < D.hg k) ∧
    ∀ s, 0 ≤ s → s < ε → c (t + s) = D.ct v k' (z₁ + 2 * |v.re| * s) (z₂ + 2 * |v.im| * s) ∧
      (0 < s → |z₁ + 2 * |v.re| * s| < D.wd k' ∧ |z₂ + 2 * |v.im| * s| < D.hg k')

/-- the three shapes: inside a rectangle, through a vertical side, through a horizontal side -/
lemma near_cases {c : ℝ → State (Fin 3)} (h : D.surf.IsCurve c) {v : ℂ} (hv : (c 0).vel = v)
    (hv₁ : v.re ≠ 0) (hv₂ : v.im ≠ 0) {t : ℝ} (ht : 0 < t) :
    (∃ k y₁ y₂, c t = D.ct v k y₁ y₂ ∧ |y₁| < D.wd k ∧ |y₂| < D.hg k ∧
      D.Near v c t k k y₁ y₂ y₁ y₂) ∨
    (∃ k y₂, c t = D.ct v (r k) (-D.wd (r k)) y₂ ∧ |y₂| < D.hg k ∧
      D.Near v c t k (r k) (D.wd k) y₂ (-D.wd (r k)) y₂) ∨
    (∃ k y₁, c t = D.ct v (u k) y₁ (-D.hg (u k)) ∧ |y₁| < D.wd k ∧
      D.Near v c t k (u k) y₁ (D.hg k) y₁ (-D.hg (u k))) := by
  have hS := D.isTranslationSurface
  have a1 := abs_pos.2 hv₁
  have a2 := abs_pos.2 hv₂
  have hvt : (c t).vel = v := (h.vel_eq hS ht.le).trans hv
  have hafter : ∀ {ε : ℝ} {k' : Fin 3} {z₁ z₂ : ℝ}, c t = D.ct v k' z₁ z₂ →
      (∀ s, 0 < s → s < ε → c (t + s) = (c t).fwd s ∧ D.surf.Pt (c (t + s))) →
      ∀ s, 0 ≤ s → s < ε → c (t + s) = D.ct v k' (z₁ + 2 * |v.re| * s) (z₂ + 2 * |v.im| * s) ∧
        (0 < s → |z₁ + 2 * |v.re| * s| < D.wd k' ∧ |z₂ + 2 * |v.im| * s| < D.hg k') :=
    fun {ε k' z₁ z₂} h1 h2 s hs hs' => by
      rcases hs.eq_or_lt with rfl | hs
      · exact ⟨by simpa using h1, fun h => absurd h (lt_irrefl _)⟩
      · have h3 := h2 s hs hs'
        have h4 : c (t + s) = D.ct v k' (z₁ + 2 * |v.re| * s) (z₂ + 2 * |v.im| * s) := by
          rw [h3.1, h1, ct_fwd]
        exact ⟨h4, fun _ => by rw [h4] at h3; exact (D.pt_ct _ _ _ _).1 h3.2⟩
  rcases h.loc t ht with ⟨ε, h0, h1⟩ | ⟨ε, h0, b, e, h2, h3, h4, h5, h6⟩
  · obtain ⟨y₁, y₂, h2⟩ := D.exists_ct (c t)
    rw [hvt] at h2
    have h3 := (h1 0 (by simpa using h0)).2
    rw [add_zero, h2] at h3
    have h3 := (D.pt_ct _ _ _ _).1 h3
    refine Or.inl ⟨_, y₁, y₂, h2, h3.1, h3.2, ⟨ε, h0, fun s hs hs' => ?_,
      hafter h2 fun s hs hs' => h1 s (by rwa [abs_of_pos hs])⟩⟩
    have h4 := h1 (-s) (by rwa [abs_neg, abs_of_pos hs])
    have h5 : c (t - s) = D.ct v (c t).piece (y₁ - 2 * |v.re| * s) (y₂ - 2 * |v.im| * s) := by
      rw [sub_eq_add_neg, h4.1]
      conv_lhs => rw [h2]
      rw [ct_fwd]
      congr 1 <;> ring
    rw [← sub_eq_add_neg, h5] at h4
    exact ⟨h5, (D.pt_ct _ _ _ _).1 h4.2⟩
  · obtain ⟨y₁, y₂, h7⟩ := D.exists_ct b
    have hbv : b.vel = v := by
      rw [← hvt, h4, crossed_eq hS _ h2]
    rw [hbv] at h7
    have hbefore : ∀ s, 0 < s → s < ε →
        c (t - s) = D.ct v b.piece (y₁ - 2 * |v.re| * s) (y₂ - 2 * |v.im| * s) ∧
        |y₁ - 2 * |v.re| * s| < D.wd b.piece ∧ |y₂ - 2 * |v.im| * s| < D.hg b.piece :=
      fun s hs hs' => by
        have h8 := h5 s hs hs'
        have h9 : c (t - s) = D.ct v b.piece (y₁ - 2 * |v.re| * s) (y₂ - 2 * |v.im| * s) := by
          rw [h8.1]
          conv_lhs => rw [h7]
          rw [ct_fwd]
          congr 1 <;> ring
        rw [h9] at h8
        exact ⟨h9, (D.pt_ct _ _ _ _).1 h8.2⟩
    have hb1 := hbefore (ε / 2) (by linarith) (by linarith)
    have hw := D.wd_pos b.piece
    have hh := D.hg_pos b.piece
    have m1 : 0 < 2 * |v.re| * (ε / 2) := by positivity
    have m2 : 0 < 2 * |v.im| * (ε / 2) := by positivity
    rw [abs_lt, abs_lt] at hb1
    have hside := h3
    rw [h7] at hside
    rcases D.of_mem_side (k := b.piece) h2 hside with h8 | h8
    · have h9 : y₁ = D.wd b.piece := by
        rcases (abs_eq hw.le).1 h8.1 with h9 | h9
        · exact h9
        · linarith [hb1.2.1.1]
      subst h9
      obtain ⟨e', h10, h11, h12⟩ := D.cross_H (v := v) (k := b.piece) (ς := 1) (y₂ := y₂)
        (Or.inl rfl) h8.2
      rw [one_mul] at h11 h12
      have h13 : e = e' := side_unique hS.wellFormed h2 h10 hside h11
      subst h13
      rw [← h7, ← h4, neg_one_mul] at h12
      exact Or.inr (Or.inl ⟨b.piece, y₂, h12, h8.2, ⟨ε, h0, hbefore, hafter h12 h6⟩⟩)
    · have h9 : y₂ = D.hg b.piece := by
        rcases (abs_eq hh.le).1 h8.1 with h9 | h9
        · exact h9
        · linarith [hb1.2.2.1]
      subst h9
      obtain ⟨e', h10, h11, h12⟩ := D.cross_V (v := v) (k := b.piece) (ς := 1) (y₁ := y₁)
        (Or.inl rfl) h8.2
      rw [one_mul] at h11 h12
      have h13 : e = e' := side_unique hS.wellFormed h2 h10 hside h11
      subst h13
      rw [← h7, ← h4, neg_one_mul] at h12
      exact Or.inr (Or.inr ⟨b.piece, y₁, h12, h8.2, ⟨ε, h0, hbefore, hafter h12 h6⟩⟩)

end Curve

/-! ### Trajectories of the table near a time -/

/-- a billiard path near a time, from its shape before and after -/
lemma billiard_loc {C : ℝ → State Unit} {t x y μ₁ μ₂ ν₁ ν₂ ε : ℝ} (hε : 0 < ε)
    (hb : ∀ s, 0 < s → s < ε → C (t - s) = ⟨(), ⟨x - μ₁ * s, y - μ₂ * s⟩, ⟨μ₁, μ₂⟩⟩ ∧
      (C (t - s)).pos ∈ D.tab.carrier)
    (ha : ∀ s, 0 ≤ s → s < ε → C (t + s) = ⟨(), ⟨x + ν₁ * s, y + ν₂ * s⟩, ⟨ν₁, ν₂⟩⟩ ∧
      (0 < s → (C (t + s)).pos ∈ D.tab.carrier))
    (h : (ν₁ = μ₁ ∧ ν₂ = μ₂ ∧ (⟨x, y⟩ : ℂ) ∈ D.tab.carrier) ∨
      (ν₁ = -μ₁ ∧ ν₂ = μ₂ ∧ D.OnV x y) ∨ (ν₁ = μ₁ ∧ ν₂ = -μ₂ ∧ D.OnH x y)) :
    D.tab.billiard.Straight C t ∨ D.tab.billiard.Turns C t := by
  have hC : C t = ⟨(), ⟨x, y⟩, ⟨ν₁, ν₂⟩⟩ := by
    have := (ha 0 le_rfl hε).1
    simpa using this
  have ha' : ∀ s, 0 < s → s < ε → C (t + s) = (C t).fwd s ∧ D.tab.billiard.Pt (C (t + s)) :=
    fun s hs hs' => by
      have h1 := ha s hs.le hs'
      refine ⟨?_, h1.2 hs, Finset.notMem_empty _⟩
      rw [h1.1, hC]
      refine State.ext rfl (Complex.ext ?_ ?_) rfl
      · simp only [State.fwd, Complex.add_re, Complex.smul_re, smul_eq_mul]; ring
      · simp only [State.fwd, Complex.add_im, Complex.smul_im, smul_eq_mul]; ring
  have hb' : ∀ s, 0 < s → s < ε →
      C (t - s) = (⟨(), ⟨x, y⟩, ⟨μ₁, μ₂⟩⟩ : State Unit).fwd (-s) ∧
        D.tab.billiard.Pt (C (t - s)) :=
    fun s hs hs' => by
      have h1 := hb s hs hs'
      refine ⟨?_, h1.2, Finset.notMem_empty _⟩
      rw [h1.1]
      refine State.ext rfl (Complex.ext ?_ ?_) rfl
      · simp only [State.fwd, Complex.add_re, Complex.smul_re, smul_eq_mul]; ring
      · simp only [State.fwd, Complex.add_im, Complex.smul_im, smul_eq_mul]; ring
  rcases h with ⟨rfl, rfl, h⟩ | ⟨rfl, rfl, h⟩ | ⟨rfl, rfl, h⟩
  · refine Or.inl ⟨ε, hε, fun s hs => ?_⟩
    rcases lt_trichotomy s 0 with h0 | rfl | h0
    · have h1 := hb' (-s) (by linarith) (by rwa [abs_of_neg h0] at hs)
      rw [sub_neg_eq_add, neg_neg, ← hC] at h1
      exact h1
    · rw [add_zero, State.fwd_zero]
      refine ⟨rfl, ?_, Finset.notMem_empty _⟩
      rw [hC]; exact h
    · exact ha' s h0 (by rwa [abs_of_pos h0] at hs)
  · obtain ⟨e, h1, h2, h3⟩ := D.wall_V h μ₁ ν₂
    exact Or.inr ⟨ε, hε, _, e, h1, h2, by rw [hC, h3], hb', ha'⟩
  · obtain ⟨e, h1, h2, h3⟩ := D.wall_H h ν₁ μ₂
    exact Or.inr ⟨ε, hε, _, e, h1, h2, by rw [hC, h3], hb', ha'⟩

/-! ### Folding a trajectory -/

/-- (D) the sign just before -/
noncomputable def sb (y : ℝ) : ℝ := if y = 0 then -1 else sg y

lemma near_abs (y : ℝ) : ∃ ε > 0, (∀ q, 0 < q → q < ε → |y - q| = |y| - sb y * q ∧
      sg (y - q) = sb y ∧ y - q ≠ 0) ∧
    ∀ q, 0 ≤ q → q < ε → |y + q| = |y| + sg y * q ∧ sg (y + q) = sg y ∧ (0 < q → y + q ≠ 0) := by
  rcases lt_trichotomy y 0 with h | rfl | h
  · refine ⟨-y, by linarith, fun q hq hq' => ?_, fun q hq hq' => ?_⟩
    · have e1 : sb y = -1 := by unfold sb sg; simp [h.ne, h]
      have e2 : sg (y - q) = -1 := by unfold sg; simp [show y - q < 0 by linarith]
      rw [e1, e2, abs_of_neg h, abs_of_neg (show y - q < 0 by linarith)]
      exact ⟨by ring, rfl, by linarith⟩
    · have e1 : sg y = -1 := by unfold sg; simp [h]
      have e2 : sg (y + q) = -1 := by unfold sg; simp [show y + q < 0 by linarith]
      rw [e1, e2, abs_of_neg h, abs_of_neg (show y + q < 0 by linarith)]
      exact ⟨by ring, rfl, fun _ => by linarith⟩
  · refine ⟨1, one_pos, fun q hq _ => ?_, fun q hq _ => ?_⟩
    · have e1 : sb 0 = -1 := by unfold sb; simp
      have e2 : sg (0 - q) = -1 := by unfold sg; simp [hq]
      rw [e1, e2, zero_sub, abs_neg, abs_of_pos hq, abs_zero]
      exact ⟨by ring, rfl, by linarith⟩
    · have e1 : sg 0 = 1 := by unfold sg; simp
      have e2 : sg (0 + q) = 1 := by unfold sg; simp [not_lt.2 hq]
      rw [e1, e2, zero_add, abs_of_nonneg hq, abs_zero]
      exact ⟨by ring, rfl, fun h => h.ne'⟩
  · refine ⟨y, h, fun q hq hq' => ?_, fun q hq hq' => ?_⟩
    · have e1 : sb y = 1 := by unfold sb sg; simp [h.ne', not_lt.2 h.le]
      have e2 : sg (y - q) = 1 := by unfold sg; simp [hq'.le]
      rw [e1, e2, abs_of_pos h, abs_of_pos (show 0 < y - q by linarith)]
      exact ⟨by ring, rfl, by linarith⟩
    · have e1 : sg y = 1 := by unfold sg; simp [not_lt.2 h.le]
      have e2 : sg (y + q) = 1 := by unfold sg; simp [not_lt.2 (show 0 ≤ y + q by linarith)]
      rw [e1, e2, abs_of_pos h, abs_of_pos (show 0 < y + q by linarith)]
      exact ⟨by ring, rfl, fun _ => by linarith⟩

lemma sb_of_ne {y : ℝ} (h : y ≠ 0) : sb y = sg y := by unfold sb; simp [h]
lemma sb_zero : sb 0 = -1 := by unfold sb; simp
lemma sg_zero : sg 0 = 1 := by unfold sg; simp
lemma sg_of_pos {y : ℝ} (h : 0 < y) : sg y = 1 := by unfold sg; simp [h.le]
lemma sg_of_neg {y : ℝ} (h : y < 0) : sg y = -1 := by unfold sg; simp [h]

variable {D}

/-- the folded path near a time -/
lemma fold_loc {v : ℂ} (hv₁ : v.re ≠ 0) (hv₂ : v.im ≠ 0) {c : ℝ → State (Fin 3)} {t : ℝ}
    {k k' : Fin 3} {y₁ y₂ z₁ z₂ : ℝ} (hN : D.Near v c t k k' y₁ y₂ z₁ z₂)
    (hx : D.c₁ k' + e₁ k' * |z₁| = D.c₁ k + e₁ k * |y₁|)
    (hy : D.c₂ k' + e₂ k' * |z₂| = D.c₂ k + e₂ k * |y₂|)
    (h : (e₁ k' * sg z₁ = e₁ k * sb y₁ ∧ e₂ k' * sg z₂ = e₂ k * sb y₂ ∧
        (⟨D.c₁ k + e₁ k * |y₁|, D.c₂ k + e₂ k * |y₂|⟩ : ℂ) ∈ D.tab.carrier) ∨
      (e₁ k' * sg z₁ = -(e₁ k * sb y₁) ∧ e₂ k' * sg z₂ = e₂ k * sb y₂ ∧
        D.OnV (D.c₁ k + e₁ k * |y₁|) (D.c₂ k + e₂ k * |y₂|)) ∨
      (e₁ k' * sg z₁ = e₁ k * sb y₁ ∧ e₂ k' * sg z₂ = -(e₂ k * sb y₂) ∧
        D.OnH (D.c₁ k + e₁ k * |y₁|) (D.c₂ k + e₂ k * |y₂|))) :
    D.tab.billiard.Straight (fun s => D.fold (c (s / 2))) (2 * t) ∨
      D.tab.billiard.Turns (fun s => D.fold (c (s / 2))) (2 * t) := by
  have a1 := abs_pos.2 hv₁
  have a2 := abs_pos.2 hv₂
  obtain ⟨ε, h0, h1, h2⟩ := hN.ex
  obtain ⟨ε₁, h3, h4, -⟩ := near_abs y₁
  obtain ⟨ε₂, h5, h6, -⟩ := near_abs y₂
  obtain ⟨ε₃, h7, -, h8⟩ := near_abs z₁
  obtain ⟨ε₄, h9, -, h10⟩ := near_abs z₂
  let δ := min ε (min (min (ε₁ / |v.re|) (ε₂ / |v.im|)) (min (ε₃ / |v.re|) (ε₄ / |v.im|)))
  have hδ : 0 < δ := lt_min h0 (lt_min (lt_min (div_pos h3 a1) (div_pos h5 a2))
    (lt_min (div_pos h7 a1) (div_pos h9 a2)))
  have d0 : δ ≤ ε := min_le_left _ _
  have dr : δ ≤ min (min (ε₁ / |v.re|) (ε₂ / |v.im|)) (min (ε₃ / |v.re|) (ε₄ / |v.im|)) :=
    min_le_right _ _
  have d1 : δ ≤ ε₁ / |v.re| := (dr.trans (min_le_left _ _)).trans (min_le_left _ _)
  have d2 : δ ≤ ε₂ / |v.im| := (dr.trans (min_le_left _ _)).trans (min_le_right _ _)
  have d3 : δ ≤ ε₃ / |v.re| := (dr.trans (min_le_right _ _)).trans (min_le_left _ _)
  have d4 : δ ≤ ε₄ / |v.im| := (dr.trans (min_le_right _ _)).trans (min_le_right _ _)
  have hlt : ∀ {s a η : ℝ}, 0 < a → s < δ → δ ≤ η / a → a * s < η := fun ha hs hd => by
    have := (lt_div_iff₀ ha).1 (hs.trans_le hd)
    linarith
  refine D.billiard_loc (x := D.c₁ k + e₁ k * |y₁|) (y := D.c₂ k + e₂ k * |y₂|)
    (μ₁ := e₁ k * sb y₁ * |v.re|) (μ₂ := e₂ k * sb y₂ * |v.im|)
    (ν₁ := e₁ k' * sg z₁ * |v.re|) (ν₂ := e₂ k' * sg z₂ * |v.im|) hδ (fun s hs hs' => ?_)
    (fun s hs hs' => ?_) ?_
  · obtain ⟨g1, g2, g3⟩ := h1 (s / 2) (by linarith) (by linarith)
    have e1 : 2 * |v.re| * (s / 2) = |v.re| * s := by ring
    have e2 : 2 * |v.im| * (s / 2) = |v.im| * s := by ring
    rw [e1] at g1 g2
    rw [e2] at g1 g3
    obtain ⟨f1, f2, f3⟩ := h4 (|v.re| * s) (by positivity) (hlt a1 hs' d1)
    obtain ⟨f4, f5, f6⟩ := h6 (|v.im| * s) (by positivity) (hlt a2 hs' d2)
    have e3 : (2 * t - s) / 2 = t - s / 2 := by ring
    have hE : D.fold (c ((2 * t - s) / 2)) =
        D.fo |v.re| |v.im| k (y₁ - |v.re| * s) (y₂ - |v.im| * s) := by rw [e3, g1, fold_ct]
    rw [hE]
    refine ⟨?_, D.fo_mem g2 g3 f3 f6⟩
    unfold fo
    rw [f1, f2, f4, f5]
    refine State.ext rfl (Complex.ext ?_ ?_) rfl <;> dsimp only <;> ring
  · obtain ⟨g1, g2⟩ := h2 (s / 2) (by linarith) (by linarith)
    have e1 : 2 * |v.re| * (s / 2) = |v.re| * s := by ring
    have e2 : 2 * |v.im| * (s / 2) = |v.im| * s := by ring
    rw [e1] at g1 g2
    rw [e2] at g1 g2
    obtain ⟨f1, f2, f3⟩ := h8 (|v.re| * s) (by positivity) (hlt a1 hs' d3)
    obtain ⟨f4, f5, f6⟩ := h10 (|v.im| * s) (by positivity) (hlt a2 hs' d4)
    have e3 : (2 * t + s) / 2 = t + s / 2 := by ring
    have hE : D.fold (c ((2 * t + s) / 2)) =
        D.fo |v.re| |v.im| k' (z₁ + |v.re| * s) (z₂ + |v.im| * s) := by rw [e3, g1, fold_ct]
    rw [hE]
    refine ⟨?_, fun hs0 => D.fo_mem (g2 (by linarith)).1 (g2 (by linarith)).2
      (f3 (by positivity)) (f6 (by positivity))⟩
    unfold fo
    rw [f1, f2, f4, f5]
    refine State.ext rfl (Complex.ext ?_ ?_) rfl <;> dsimp only
    · linear_combination hx
    · linear_combination hy
  · rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · exact Or.inl ⟨by rw [h1], by rw [h2], h3⟩
    · exact Or.inr (Or.inl ⟨by rw [h1]; ring, by rw [h2], h3⟩)
    · exact Or.inr (Or.inr ⟨by rw [h1], by rw [h2]; ring, h3⟩)

/-- (D) the five regular vertices of the unfolding: the centres of the rectangles, the middle of the
vertical side of the rectangle above and the middle of the horizontal side of the rectangle on the
right -/
def Wp (D : Dims) (v : ℂ) (A : State (Fin 3)) : Prop :=
  ∃ k y₁ y₂, A = D.ct v k y₁ y₂ ∧ ((y₁ = 0 ∧ y₂ = 0) ∨ (k = 2 ∧ |y₁| = D.wd 2 ∧ y₂ = 0) ∨
    (k = 1 ∧ |y₂| = D.hg 1 ∧ y₁ = 0))

/-- folding a trajectory, at a time at which it does not meet a regular vertex -/
theorem fold_pt {c : ℝ → State (Fin 3)} (h : D.surf.IsCurve c) {v : ℂ} (hv : (c 0).vel = v)
    (hv₁ : v.re ≠ 0) (hv₂ : v.im ≠ 0) {t : ℝ} (ht : 0 < t) (hWt : ¬ D.Wp v (c t)) :
    D.tab.billiard.Straight (fun s => D.fold (c (s / 2))) (2 * t) ∨
      D.tab.billiard.Turns (fun s => D.fold (c (s / 2))) (2 * t) := by
  have b1 := D.ha₀; have b2 := D.ha₁; have b3 := D.hb₀; have b4 := D.hb₁
  rcases near_cases h hv hv₁ hv₂ ht with ⟨k, y₁, y₂, h1, h2, h3, h4⟩ | ⟨k, y₂, h1, h2, h4⟩ |
    ⟨k, y₁, h1, h2, h4⟩
  · refine fold_loc hv₁ hv₂ h4 rfl rfl ?_
    by_cases h5 : y₁ = 0
    · have h6 : y₂ ≠ 0 := fun h6 => hWt ⟨k, y₁, y₂, h1, Or.inl ⟨h5, h6⟩⟩
      have p2 := abs_pos.2 h6
      subst h5
      refine Or.inr (Or.inl ⟨by rw [sg_zero, sb_zero]; ring, by rw [sb_of_ne h6], ?_⟩)
      rw [abs_zero, mul_zero, add_zero]
      fin_cases k
      · have h3 : |y₂| < D.b₀ := h3
        exact Or.inl ⟨rfl, by show 0 < 0 + 1 * |y₂|; linarith,
          by show 0 + 1 * |y₂| < _; linarith⟩
      · have h3 : |y₂| < D.b₀ := h3
        exact Or.inr (Or.inl ⟨rfl, by show 0 < 0 + 1 * |y₂|; linarith,
          by show 0 + 1 * |y₂| < _; linarith⟩)
      · have h3 : |y₂| < D.b₁ := h3
        exact Or.inl ⟨rfl, by show 0 < D.b₀ + D.b₁ + -1 * |y₂|; linarith,
          by show D.b₀ + D.b₁ + -1 * |y₂| < _; linarith⟩
    · have p1 := abs_pos.2 h5
      by_cases h6 : y₂ = 0
      · subst h6
        refine Or.inr (Or.inr ⟨by rw [sb_of_ne h5], by rw [sg_zero, sb_zero]; ring, ?_⟩)
        rw [abs_zero, mul_zero, add_zero]
        fin_cases k
        · have h2 : |y₁| < D.a₀ := h2
          exact Or.inl ⟨rfl, by show 0 < 0 + 1 * |y₁|; linarith,
            by show 0 + 1 * |y₁| < _; linarith⟩
        · have h2 : |y₁| < D.a₁ := h2
          exact Or.inl ⟨rfl, by show 0 < D.a₀ + D.a₁ + -1 * |y₁|; linarith,
            by show D.a₀ + D.a₁ + -1 * |y₁| < _; linarith⟩
        · have h2 : |y₁| < D.a₀ := h2
          exact Or.inr (Or.inl ⟨rfl, by show 0 < 0 + 1 * |y₁|; linarith,
            by show 0 + 1 * |y₁| < _; linarith⟩)
      · exact Or.inl ⟨by rw [sb_of_ne h5], by rw [sb_of_ne h6],
          D.fo_mem (α := 0) (β := 0) h2 h3 h5 h6⟩
  · -- through a vertical side
    have hw := D.wd_pos k
    have hw' := D.wd_pos (r k)
    have s1 : sb (D.wd k) = 1 := by rw [sb_of_ne hw.ne', sg_of_pos hw]
    have s2 : sg (-D.wd (r k)) = -1 := sg_of_neg (by linarith)
    have hc2 : D.c₂ (r k) = D.c₂ k ∧ e₂ (r k) = e₂ k := by fin_cases k <;> exact ⟨rfl, rfl⟩
    refine fold_loc hv₁ hv₂ h4 ?_ (by rw [hc2.1, hc2.2]) ?_
    · rw [abs_neg, abs_of_pos hw, abs_of_pos hw']
      fin_cases k
      · show D.a₀ + D.a₁ + -1 * D.a₁ = 0 + 1 * D.a₀; ring
      · show 0 + 1 * D.a₀ = D.a₀ + D.a₁ + -1 * D.a₁; ring
      · rfl
    rw [s1, s2, hc2.2, abs_of_pos hw]
    by_cases h5 : y₂ = 0
    · subst h5
      rw [sg_zero, sb_zero, abs_zero, mul_zero, add_zero]
      fin_cases k
      · exact Or.inr (Or.inr ⟨by show (-1 : ℝ) * -1 = 1 * 1; ring, by ring, Or.inl ⟨rfl,
          by show 0 < 0 + 1 * D.a₀; linarith, by show 0 + 1 * D.a₀ < _; linarith⟩⟩)
      · exact Or.inr (Or.inr ⟨by show (1 : ℝ) * -1 = -1 * 1; ring, by ring, Or.inl ⟨rfl,
          by show 0 < D.a₀ + D.a₁ + -1 * D.a₁; linarith,
          by show D.a₀ + D.a₁ + -1 * D.a₁ < _; linarith⟩⟩)
      · exact absurd (⟨2, _, _, h1, Or.inr (Or.inl ⟨rfl, by
          rw [abs_neg]; exact abs_of_pos hw', rfl⟩)⟩ : D.Wp v (c t)) hWt
    · have p2 := abs_pos.2 h5
      rw [sb_of_ne h5]
      fin_cases k
      · have h2 : |y₂| < D.b₀ := h2
        refine Or.inl ⟨by show (-1 : ℝ) * -1 = 1 * 1; ring, rfl, (D.mem_tab _ _).2 (Or.inl ?_)⟩
        show (0 < 0 + 1 * D.a₀ ∧ 0 + 1 * D.a₀ < _) ∧ 0 < 0 + 1 * |y₂| ∧ 0 + 1 * |y₂| < _
        refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
      · have h2 : |y₂| < D.b₀ := h2
        refine Or.inl ⟨by show (1 : ℝ) * -1 = -1 * 1; ring, rfl, (D.mem_tab _ _).2 (Or.inl ?_)⟩
        show (0 < D.a₀ + D.a₁ + -1 * D.a₁ ∧ D.a₀ + D.a₁ + -1 * D.a₁ < _) ∧
          0 < 0 + 1 * |y₂| ∧ 0 + 1 * |y₂| < _
        refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
      · have h2 : |y₂| < D.b₁ := h2
        refine Or.inr (Or.inl ⟨by show (1 : ℝ) * -1 = -(1 * 1); ring, rfl,
          Or.inr (Or.inr ⟨?_, ?_, ?_⟩)⟩)
        · show 0 + 1 * D.a₀ = D.a₀; ring
        · show D.b₀ < D.b₀ + D.b₁ + -1 * |y₂|; linarith
        · show D.b₀ + D.b₁ + -1 * |y₂| < _; linarith
  · -- through a horizontal side
    have hw := D.hg_pos k
    have hw' := D.hg_pos (u k)
    have s1 : sb (D.hg k) = 1 := by rw [sb_of_ne hw.ne', sg_of_pos hw]
    have s2 : sg (-D.hg (u k)) = -1 := sg_of_neg (by linarith)
    have hc2 : D.c₁ (u k) = D.c₁ k ∧ e₁ (u k) = e₁ k := by fin_cases k <;> exact ⟨rfl, rfl⟩
    refine fold_loc hv₁ hv₂ h4 (by rw [hc2.1, hc2.2]) ?_ ?_
    · rw [abs_neg, abs_of_pos hw, abs_of_pos hw']
      fin_cases k
      · show D.b₀ + D.b₁ + -1 * D.b₁ = 0 + 1 * D.b₀; ring
      · rfl
      · show 0 + 1 * D.b₀ = D.b₀ + D.b₁ + -1 * D.b₁; ring
    rw [s1, s2, hc2.2, abs_of_pos hw]
    by_cases h5 : y₁ = 0
    · subst h5
      rw [sg_zero, sb_zero, abs_zero, mul_zero, add_zero]
      fin_cases k
      · exact Or.inr (Or.inl ⟨by ring, by show (-1 : ℝ) * -1 = 1 * 1; ring, Or.inl ⟨rfl,
          by show 0 < 0 + 1 * D.b₀; linarith, by show 0 + 1 * D.b₀ < _; linarith⟩⟩)
      · exact absurd (⟨1, _, _, h1, Or.inr (Or.inr ⟨rfl, by
          rw [abs_neg]; exact abs_of_pos hw', rfl⟩)⟩ : D.Wp v (c t)) hWt
      · exact Or.inr (Or.inl ⟨by ring, by show (1 : ℝ) * -1 = -1 * 1; ring, Or.inl ⟨rfl,
          by show 0 < D.b₀ + D.b₁ + -1 * D.b₁; linarith,
          by show D.b₀ + D.b₁ + -1 * D.b₁ < _; linarith⟩⟩)
    · have p2 := abs_pos.2 h5
      rw [sb_of_ne h5]
      fin_cases k
      · have h2 : |y₁| < D.a₀ := h2
        refine Or.inl ⟨rfl, by show (-1 : ℝ) * -1 = 1 * 1; ring, (D.mem_tab _ _).2 (Or.inr ?_)⟩
        show (0 < 0 + 1 * |y₁| ∧ 0 + 1 * |y₁| < _) ∧ 0 < 0 + 1 * D.b₀ ∧ 0 + 1 * D.b₀ < _
        refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
      · have h2 : |y₁| < D.a₁ := h2
        refine Or.inr (Or.inr ⟨rfl, by show (1 : ℝ) * -1 = -(1 * 1); ring,
          Or.inr (Or.inr ⟨?_, ?_, ?_⟩)⟩)
        · show 0 + 1 * D.b₀ = D.b₀; ring
        · show D.a₀ < D.a₀ + D.a₁ + -1 * |y₁|; linarith
        · show D.a₀ + D.a₁ + -1 * |y₁| < _; linarith
      · have h2 : |y₁| < D.a₀ := h2
        refine Or.inl ⟨rfl, by show (1 : ℝ) * -1 = -1 * 1; ring, (D.mem_tab _ _).2 (Or.inr ?_)⟩
        show (0 < 0 + 1 * |y₁| ∧ 0 + 1 * |y₁| < _) ∧ 0 < D.b₀ + D.b₁ + -1 * D.b₁ ∧
          D.b₀ + D.b₁ + -1 * D.b₁ < _
        refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith

/-- the start of the folded trajectory -/
theorem fold_start {c : ℝ → State (Fin 3)} (h : D.surf.IsCurve c) {v : ℂ} (hv : (c 0).vel = v)
    (hv₁ : v.re ≠ 0) (hv₂ : v.im ≠ 0) : ∃ ε > 0, ∀ s, 0 < s → s < ε →
      D.fold (c (s / 2)) = (D.fold (c (0 / 2))).fwd s ∧
        D.tab.billiard.Pt (D.fold (c (s / 2))) := by
  obtain ⟨ε, h0, h1⟩ := h.start
  obtain ⟨z₁, z₂, h2⟩ := D.exists_ct (c 0)
  rw [hv] at h2
  have a1 := abs_pos.2 hv₁
  have a2 := abs_pos.2 hv₂
  obtain ⟨ε₃, h7, -, h8⟩ := near_abs z₁
  obtain ⟨ε₄, h9, -, h10⟩ := near_abs z₂
  refine ⟨min ε (min (ε₃ / |v.re|) (ε₄ / |v.im|)),
    lt_min h0 (lt_min (div_pos h7 a1) (div_pos h9 a2)), fun s hs hs' => ?_⟩
  have d1 := hs'.trans_le (min_le_left _ _)
  have d2 := hs'.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have d3 := hs'.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  rw [lt_div_iff₀ a1, mul_comm] at d2
  rw [lt_div_iff₀ a2, mul_comm] at d3
  obtain ⟨f1, f2, f3⟩ := h8 (|v.re| * s) (by positivity) d2
  obtain ⟨f4, f5, f6⟩ := h10 (|v.im| * s) (by positivity) d3
  have g := h1 (s / 2) (by linarith) (by linarith)
  have e1 : 2 * |v.re| * (s / 2) = |v.re| * s := by ring
  have e2 : 2 * |v.im| * (s / 2) = |v.im| * s := by ring
  have g1 : c (s / 2) = D.ct v (c 0).piece (z₁ + |v.re| * s) (z₂ + |v.im| * s) := by
    rw [g.1]
    conv_lhs => rw [h2]
    rw [ct_fwd, e1, e2]
  rw [g1] at g
  have g2 := (D.pt_ct _ _ _ _).1 g.2
  have g3 : D.fold (c (0 / 2)) = D.fo |v.re| |v.im| (c 0).piece z₁ z₂ := by
    rw [zero_div]
    conv_lhs => rw [h2]
    rw [fold_ct]
  rw [g3, g1, fold_ct]
  refine ⟨?_, D.fo_mem g2.1 g2.2 (f3 (by positivity)) (f6 (by positivity)),
    Finset.notMem_empty _⟩
  unfold fo
  rw [f1, f2, f4, f5]
  refine State.ext rfl (Complex.ext ?_ ?_) rfl
  · simp only [State.fwd, Complex.add_re, Complex.smul_re, smul_eq_mul]; ring
  · simp only [State.fwd, Complex.add_im, Complex.smul_im, smul_eq_mul]; ring

/-- **folding a trajectory** that does not meet the regular vertices gives a billiard trajectory -/
theorem fold_isCurve {c : ℝ → State (Fin 3)} (h : D.surf.IsCurve c) {v : ℂ} (hv : (c 0).vel = v)
    (hv₁ : v.re ≠ 0) (hv₂ : v.im ≠ 0) (hW : ∀ t, 0 ≤ t → ¬ D.Wp v (c t)) :
    D.tab.billiard.IsCurve fun s => D.fold (c (s / 2)) := by
  have hS := D.isTranslationSurface
  have hvt : ∀ t, 0 ≤ t → (c t).vel = v := fun t ht => (h.vel_eq hS ht).trans hv
  have hv1 : ‖v‖ = 1 := by rw [← hv]; exact h.vel 0 le_rfl
  have hloc : ∀ t, 0 < t → D.tab.billiard.Straight (fun s => D.fold (c (s / 2))) (2 * t) ∨
      D.tab.billiard.Turns (fun s => D.fold (c (s / 2))) (2 * t) := fun t ht =>
    fold_pt h hv hv₁ hv₂ ht (hW t ht.le)
  refine ⟨fun t ht => ?_, ?_, fun t ht => ?_⟩
  · -- unit speed
    obtain ⟨y₁, y₂, h1⟩ := D.exists_ct (c (t / 2))
    rw [h1, fold_ct, hvt _ (by linarith)]
    show ‖(⟨_, _⟩ : ℂ)‖ = 1
    have h2 : ∀ x : ℝ, sg x * sg x = 1 := sg_sq
    have h3 : ∀ k, e₁ k * e₁ k = 1 ∧ e₂ k * e₂ k = 1 := fun k => by
      fin_cases k <;> constructor <;> norm_num [e₁, e₂]
    have h4 : Complex.normSq v = 1 := by rw [Complex.normSq_eq_norm_sq, hv1, one_pow]
    rw [Complex.norm_def, Real.sqrt_eq_one, ← h4, Complex.normSq_mk,
      Complex.normSq_apply]
    linear_combination (sg y₁ * sg y₁ * (|v.re| * |v.re|)) * (h3 (c (t / 2)).piece).1 +
      (|v.re| * |v.re|) * h2 y₁ + abs_mul_abs_self v.re +
      (sg y₂ * sg y₂ * (|v.im| * |v.im|)) * (h3 (c (t / 2)).piece).2 +
      (|v.im| * |v.im|) * h2 y₂ + abs_mul_abs_self v.im
  · exact fold_start h hv hv₁ hv₂
  · have := hloc (t / 2) (by linarith)
    rwa [mul_div_cancel₀ t (two_ne_zero)] at this

/-! ### Lifting a billiard trajectory -/

open Filter Topology

variable (D)

/-- (D) the rectangle over a point of the table, for a trajectory that goes on in the direction
`(u₁, u₂)` -/
noncomputable def ko (x y u₁ u₂ : ℝ) : Fin 3 :=
  if D.a₀ < x ∨ (x = D.a₀ ∧ 0 < u₁) then 1 else if D.b₀ < y ∨ (y = D.b₀ ∧ 0 < u₂) then 2 else 0

/-- (D) **the lift** of a billiard state to the surface, in the direction `v` -/
noncomputable def unf (v : ℂ) (b : State Unit) : State (Fin 3) :=
  D.ct v (D.ko b.pos.re b.pos.im b.vel.re b.vel.im)
    (sg b.vel.re * (b.pos.re - D.c₁ (D.ko b.pos.re b.pos.im b.vel.re b.vel.im)))
    (sg b.vel.im * (b.pos.im - D.c₂ (D.ko b.pos.re b.pos.im b.vel.re b.vel.im)))

/-- (D) the open quarter of the rectangle `k` in the table -/
def Sub (k : Fin 3) (x y : ℝ) : Prop :=
  (k = 0 ∧ (0 < x ∧ x < D.a₀) ∧ 0 < y ∧ y < D.b₀) ∨
  (k = 1 ∧ (D.a₀ < x ∧ x < D.a₀ + D.a₁) ∧ 0 < y ∧ y < D.b₀) ∨
  (k = 2 ∧ (0 < x ∧ x < D.a₀) ∧ D.b₀ < y ∧ y < D.b₀ + D.b₁)

variable {D}

lemma Sub.ko_eq {k : Fin 3} {x y : ℝ} (h : D.Sub k x y) (u₁ u₂ : ℝ) : D.ko x y u₁ u₂ = k := by
  unfold ko
  rcases h with ⟨rfl, h1, h2⟩ | ⟨rfl, h1, h2⟩ | ⟨rfl, h1, h2⟩
  · rw [ite_eq_right (by rintro (h | ⟨h, -⟩) <;> linarith [h1.2]),
      ite_eq_right (by rintro (h | ⟨h, -⟩) <;> linarith [h2.2])]
  · rw [ite_eq_left (Or.inl h1.1)]
  · rw [ite_eq_right (by rintro (h | ⟨h, -⟩) <;> linarith [h1.2]), ite_eq_left (Or.inl h2.1)]

lemma Sub.bound {k : Fin 3} {x y : ℝ} (h : D.Sub k x y) {ς ς' : ℝ} (h1 : ς = 1 ∨ ς = -1)
    (h2 : ς' = 1 ∨ ς' = -1) :
    |ς * (x - D.c₁ k)| < D.wd k ∧ |ς' * (y - D.c₂ k)| < D.hg k := by
  have b1 := D.ha₀; have b2 := D.ha₁; have b3 := D.hb₀; have b4 := D.hb₁
  have key : ∀ {ς z w : ℝ}, ς = 1 ∨ ς = -1 → -w < z → z < w → |ς * z| < w := fun h h3 h4 => by
    rw [abs_lt]; rcases h with rfl | rfl <;> constructor <;> linarith
  rcases h with ⟨rfl, h3, h4⟩ | ⟨rfl, h3, h4⟩ | ⟨rfl, h3, h4⟩
  · exact ⟨key h1 (show -D.a₀ < x - 0 by linarith) (show x - 0 < D.a₀ by linarith),
      key h2 (show -D.b₀ < y - 0 by linarith) (show y - 0 < D.b₀ by linarith)⟩
  · exact ⟨key h1 (show -D.a₁ < x - (D.a₀ + D.a₁) by linarith)
        (show x - (D.a₀ + D.a₁) < D.a₁ by linarith),
      key h2 (show -D.b₀ < y - 0 by linarith) (show y - 0 < D.b₀ by linarith)⟩
  · exact ⟨key h1 (show -D.a₀ < x - 0 by linarith) (show x - 0 < D.a₀ by linarith),
      key h2 (show -D.b₁ < y - (D.b₀ + D.b₁) by linarith)
        (show y - (D.b₀ + D.b₁) < D.b₁ by linarith)⟩

lemma exists_of_ev {P : ℝ → Prop} (h : ∀ᶠ s in 𝓝[>] (0 : ℝ), P s) :
    ∃ ε > 0, ∀ s, 0 < s → s < ε → P s := by
  obtain ⟨ε, h1, h2⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 h
  exact ⟨ε, h1, fun s hs hs' => h2 ⟨hs, hs'⟩⟩

lemma ev_of_lt {ε : ℝ} (h : 0 < ε) : ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 < s ∧ s < ε := Ioo_mem_nhdsGT h

/-- a trajectory of the surface near a time, from its shape before and after -/
lemma surf_loc {v : ℂ} {c : ℝ → State (Fin 3)} {t : ℝ} {k k' : Fin 3} {y₁ y₂ z₁ z₂ : ℝ}
    (hb : ∀ᶠ s in 𝓝[>] (0 : ℝ),
      c (t - s) = D.ct v k (y₁ - 2 * |v.re| * s) (y₂ - 2 * |v.im| * s) ∧ D.surf.Pt (c (t - s)))
    (ha : ∀ᶠ s in 𝓝[>] (0 : ℝ),
      c (t + s) = D.ct v k' (z₁ + 2 * |v.re| * s) (z₂ + 2 * |v.im| * s) ∧ D.surf.Pt (c (t + s)))
    (h0 : c t = D.ct v k' z₁ z₂)
    (h : (k' = k ∧ z₁ = y₁ ∧ z₂ = y₂ ∧ |y₁| < D.wd k ∧ |y₂| < D.hg k) ∨
      (k' = r k ∧ y₁ = D.wd k ∧ z₁ = -D.wd (r k) ∧ z₂ = y₂ ∧ |y₂| < D.hg k) ∨
      (k' = u k ∧ y₂ = D.hg k ∧ z₂ = -D.hg (u k) ∧ z₁ = y₁ ∧ |y₁| < D.wd k)) :
    D.surf.Straight c t ∨ D.surf.Turns c t := by
  obtain ⟨ε, h1, h2⟩ := exists_of_ev (hb.and ha)
  have hb' : ∀ s, 0 < s → s < ε → c (t - s) = (D.ct v k y₁ y₂).fwd (-s) ∧
      D.surf.Pt (c (t - s)) := fun s hs hs' => by
    refine ⟨?_, (h2 s hs hs').1.2⟩
    rw [(h2 s hs hs').1.1, ct_fwd]; congr 1 <;> ring
  have ha' : ∀ s, 0 < s → s < ε → c (t + s) = (c t).fwd s ∧ D.surf.Pt (c (t + s)) :=
    fun s hs hs' => by
      refine ⟨?_, (h2 s hs hs').2.2⟩
      rw [(h2 s hs hs').2.1, h0, ct_fwd]
  rcases h with ⟨rfl, rfl, rfl, h3, h4⟩ | ⟨g1, g2, g3, g4, h3⟩ |
    ⟨g1, g2, g3, g4, h3⟩
  · refine Or.inl ⟨ε, h1, fun s hs => ?_⟩
    rcases lt_trichotomy s 0 with h5 | rfl | h5
    · have h6 := hb' (-s) (by linarith) (by rwa [abs_of_neg h5] at hs)
      rw [sub_neg_eq_add, neg_neg, ← h0] at h6
      exact h6
    · rw [add_zero, State.fwd_zero, h0]
      exact ⟨rfl, (D.pt_ct _ _ _ _).2 ⟨h3, h4⟩⟩
    · exact ha' s h5 (by rwa [abs_of_pos h5] at hs)
  · obtain ⟨e, h5, h6, h7⟩ := D.cross_H (v := v) (k := k) (ς := 1) (y₂ := y₂) (Or.inl rfl) h3
    rw [one_mul, neg_one_mul, ← g2] at h7
    rw [one_mul, ← g2] at h6
    have h8 : c t = D.surf.crossed (D.ct v k y₁ y₂) e := by rw [h0, h7, g1, g3, g4]
    exact Or.inr ⟨ε, h1, D.ct v k y₁ y₂, e, h5, h6, h8, hb', ha'⟩
  · obtain ⟨e, h5, h6, h7⟩ := D.cross_V (v := v) (k := k) (ς := 1) (y₁ := y₁) (Or.inl rfl) h3
    rw [one_mul, neg_one_mul, ← g2] at h7
    rw [one_mul, ← g2] at h6
    have h8 : c t = D.surf.crossed (D.ct v k y₁ y₂) e := by rw [h0, h7, g1, g3, g4]
    exact Or.inr ⟨ε, h1, D.ct v k y₁ y₂, e, h5, h6, h8, hb', ha'⟩

lemma sg_pm (x : ℝ) : sg x = 1 ∨ sg x = -1 := by rcases sg_cases x with h | h <;> simp [h.1]

lemma unf_of_sub {v : ℂ} {k : Fin 3} {x y μ₁ μ₂ : ℝ} (h : D.Sub k x y) :
    D.unf v ⟨(), ⟨x, y⟩, ⟨μ₁, μ₂⟩⟩ = D.ct v k (sg μ₁ * (x - D.c₁ k)) (sg μ₂ * (y - D.c₂ k)) ∧
      D.surf.Pt (D.unf v ⟨(), ⟨x, y⟩, ⟨μ₁, μ₂⟩⟩) := by
  have h1 : D.unf v ⟨(), ⟨x, y⟩, ⟨μ₁, μ₂⟩⟩ =
      D.ct v k (sg μ₁ * (x - D.c₁ k)) (sg μ₂ * (y - D.c₂ k)) := by
    unfold unf; dsimp only; rw [h.ko_eq]
  exact ⟨h1, by rw [h1]; exact (D.pt_ct _ _ _ _).2 (h.bound (sg_pm _) (sg_pm _))⟩

/-- the lifted path near a time -/
lemma unf_loc {v : ℂ} {C : ℝ → State Unit} {t x y μ₁ μ₂ ν₁ ν₂ : ℝ} {k k' : Fin 3}
    (hμ₁ : |μ₁| = |v.re|) (hμ₂ : |μ₂| = |v.im|) (hν₁ : |ν₁| = |v.re|) (hν₂ : |ν₂| = |v.im|)
    (hb : ∀ᶠ s in 𝓝[>] (0 : ℝ), C (t - s) = ⟨(), ⟨x - μ₁ * s, y - μ₂ * s⟩, ⟨μ₁, μ₂⟩⟩)
    (ha : ∀ᶠ s in 𝓝[>] (0 : ℝ), C (t + s) = ⟨(), ⟨x + ν₁ * s, y + ν₂ * s⟩, ⟨ν₁, ν₂⟩⟩)
    (h0 : C t = ⟨(), ⟨x, y⟩, ⟨ν₁, ν₂⟩⟩)
    (hk : ∀ᶠ s in 𝓝[>] (0 : ℝ), D.Sub k (x - μ₁ * s) (y - μ₂ * s))
    (hk' : ∀ᶠ s in 𝓝[>] (0 : ℝ), D.Sub k' (x + ν₁ * s) (y + ν₂ * s))
    (hk0 : D.ko x y ν₁ ν₂ = k')
    (h : (k' = k ∧ sg ν₁ * (x - D.c₁ k) = sg μ₁ * (x - D.c₁ k) ∧
        sg ν₂ * (y - D.c₂ k) = sg μ₂ * (y - D.c₂ k) ∧ |x - D.c₁ k| < D.wd k ∧
        |y - D.c₂ k| < D.hg k) ∨
      (k' = r k ∧ sg μ₁ * (x - D.c₁ k) = D.wd k ∧ sg ν₁ * (x - D.c₁ k') = -D.wd (r k) ∧
        sg ν₂ * (y - D.c₂ k') = sg μ₂ * (y - D.c₂ k) ∧ |y - D.c₂ k| < D.hg k) ∨
      (k' = u k ∧ sg μ₂ * (y - D.c₂ k) = D.hg k ∧ sg ν₂ * (y - D.c₂ k') = -D.hg (u k) ∧
        sg ν₁ * (x - D.c₁ k') = sg μ₁ * (x - D.c₁ k) ∧ |x - D.c₁ k| < D.wd k)) :
    D.surf.Straight (fun s => D.unf v (C (2 * s))) (t / 2) ∨
      D.surf.Turns (fun s => D.unf v (C (2 * s))) (t / 2) := by
  have hsc : Tendsto (fun s : ℝ => 2 * s) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have : Tendsto (fun s : ℝ => 2 * s) (𝓝 0) (𝓝 (2 * 0)) :=
        (by fun_prop : Continuous fun s : ℝ => 2 * s).tendsto 0
      rw [mul_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with s hs
      exact mul_pos two_pos (show 0 < s from hs)
  have habs : ∀ {x ς w : ℝ}, (ς = 1 ∨ ς = -1) → |x| < w → |ς * x| < w := fun h h1 => by
    rcases h with rfl | rfl
    · rwa [one_mul]
    · rwa [neg_one_mul, abs_neg]
  refine surf_loc (v := v) (k := k) (k' := k') (y₁ := sg μ₁ * (x - D.c₁ k)) (y₂ := sg μ₂ * (y -
      D.c₂ k))
    (z₁ := sg ν₁ * (x - D.c₁ k')) (z₂ := sg ν₂ * (y - D.c₂ k')) ?_ ?_ ?_ ?_
  · filter_upwards [hsc.eventually hb, hsc.eventually hk] with s h1 h2
    have e : 2 * (t / 2 - s) = t - 2 * s := by ring
    rw [e, h1]
    have h3 := unf_of_sub (v := v) (μ₁ := μ₁) (μ₂ := μ₂) h2
    refine ⟨?_, h3.2⟩
    rw [h3.1, ← hμ₁, ← hμ₂]
    have e1 := sg_mul' μ₁
    have e2 := sg_mul' μ₂
    congr 1
    · linear_combination (-2 * s) * e1
    · linear_combination (-2 * s) * e2
  · filter_upwards [hsc.eventually ha, hsc.eventually hk'] with s h1 h2
    have e : 2 * (t / 2 + s) = t + 2 * s := by ring
    rw [e, h1]
    have h3 := unf_of_sub (v := v) (μ₁ := ν₁) (μ₂ := ν₂) h2
    refine ⟨?_, h3.2⟩
    rw [h3.1, ← hν₁, ← hν₂]
    have e1 := sg_mul' ν₁
    have e2 := sg_mul' ν₂
    congr 1
    · linear_combination (2 * s) * e1
    · linear_combination (2 * s) * e2
  · rw [mul_div_cancel₀ t (two_ne_zero), h0]
    unfold unf; dsimp only; rw [hk0]
  · rcases h with ⟨rfl, h1, h2, h3, h4⟩ | ⟨rfl, h1, h2, h3, h4⟩ | ⟨rfl, h1, h2, h3, h4⟩
    · exact Or.inl ⟨rfl, h1, h2, habs (sg_pm _) h3, habs (sg_pm _) h4⟩
    · exact Or.inr (Or.inl ⟨rfl, h1, h2, h3, habs (sg_pm _) h4⟩)
    · exact Or.inr (Or.inr ⟨rfl, h1, h2, h3, habs (sg_pm _) h4⟩)

lemma ev_lt {x c : ℝ} (h : x < c) (μ : ℝ) : ∀ᶠ s in 𝓝[>] (0 : ℝ), x + μ * s < c := by
  have h1 : Tendsto (fun s : ℝ => x + μ * s) (𝓝 0) (𝓝 (x + μ * 0)) :=
    (by fun_prop : Continuous fun s : ℝ => x + μ * s).tendsto 0
  rw [mul_zero, add_zero] at h1
  exact (h1.mono_left nhdsWithin_le_nhds).eventually_lt_const h

lemma ev_gt {x c : ℝ} (h : c < x) (μ : ℝ) : ∀ᶠ s in 𝓝[>] (0 : ℝ), c < x + μ * s := by
  have h1 : Tendsto (fun s : ℝ => x + μ * s) (𝓝 0) (𝓝 (x + μ * 0)) :=
    (by fun_prop : Continuous fun s : ℝ => x + μ * s).tendsto 0
  rw [mul_zero, add_zero] at h1
  exact (h1.mono_left nhdsWithin_le_nhds).eventually_const_lt h

lemma ev_pos {c μ : ℝ} (h : 0 < μ) : ∀ᶠ s in 𝓝[>] (0 : ℝ), c < c + μ * s := by
  filter_upwards [self_mem_nhdsWithin] with s hs
  have := mul_pos h (show 0 < s from hs)
  linarith

lemma ev_neg {c μ : ℝ} (h : μ < 0) : ∀ᶠ s in 𝓝[>] (0 : ℝ), c + μ * s < c := by
  filter_upwards [self_mem_nhdsWithin] with s hs
  have := mul_neg_of_neg_of_pos h (show 0 < s from hs)
  linarith

/-- the quarter in which a path goes on -/
lemma sub_after (k : Fin 3) {x y μ₁ μ₂ : ℝ}
    (h : (k = 0 ∧ ((0 < x ∨ x = 0 ∧ 0 < μ₁) ∧ (x < D.a₀ ∨ x = D.a₀ ∧ μ₁ < 0)) ∧
        (0 < y ∨ y = 0 ∧ 0 < μ₂) ∧ (y < D.b₀ ∨ y = D.b₀ ∧ μ₂ < 0)) ∨
      (k = 1 ∧ ((D.a₀ < x ∨ x = D.a₀ ∧ 0 < μ₁) ∧ (x < D.a₀ + D.a₁ ∨ x = D.a₀ + D.a₁ ∧ μ₁ < 0)) ∧
        (0 < y ∨ y = 0 ∧ 0 < μ₂) ∧ (y < D.b₀ ∨ y = D.b₀ ∧ μ₂ < 0)) ∨
      (k = 2 ∧ ((0 < x ∨ x = 0 ∧ 0 < μ₁) ∧ (x < D.a₀ ∨ x = D.a₀ ∧ μ₁ < 0)) ∧
        (D.b₀ < y ∨ y = D.b₀ ∧ 0 < μ₂) ∧ (y < D.b₀ + D.b₁ ∨ y = D.b₀ + D.b₁ ∧ μ₂ < 0))) :
    (∀ᶠ s in 𝓝[>] (0 : ℝ), D.Sub k (x + μ₁ * s) (y + μ₂ * s)) ∧ D.ko x y μ₁ μ₂ = k := by
  have g1 : ∀ {x c μ : ℝ}, (c < x ∨ x = c ∧ 0 < μ) → ∀ᶠ s in 𝓝[>] (0 : ℝ), c < x + μ * s := by
    rintro x c μ (h | ⟨rfl, h⟩)
    exacts [ev_gt h μ, ev_pos h]
  have g2 : ∀ {x c μ : ℝ}, (x < c ∨ x = c ∧ μ < 0) → ∀ᶠ s in 𝓝[>] (0 : ℝ), x + μ * s < c := by
    rintro x c μ (h | ⟨rfl, h⟩)
    exacts [ev_lt h μ, ev_neg h]
  have g3 : ∀ {x c μ : ℝ}, (x < c ∨ x = c ∧ μ < 0) → ¬ (c < x ∨ x = c ∧ 0 < μ) := by
    rintro x c μ (h | ⟨rfl, h⟩) (h' | ⟨h', h''⟩) <;> linarith
  rcases h with ⟨rfl, h1, h2⟩ | ⟨rfl, h1, h2⟩ | ⟨rfl, h1, h2⟩
  · refine ⟨?_, by unfold ko; rw [ite_eq_right (g3 h1.2), ite_eq_right (g3 h2.2)]⟩
    filter_upwards [g1 h1.1, g2 h1.2, g1 h2.1, g2 h2.2] with s a b c d
    exact Or.inl ⟨rfl, ⟨a, b⟩, c, d⟩
  · refine ⟨?_, by unfold ko; rw [ite_eq_left h1.1]⟩
    filter_upwards [g1 h1.1, g2 h1.2, g1 h2.1, g2 h2.2] with s a b c d
    exact Or.inr (Or.inl ⟨rfl, ⟨a, b⟩, c, d⟩)
  · refine ⟨?_, by unfold ko; rw [ite_eq_right (g3 h1.2), ite_eq_left h2.1]⟩
    filter_upwards [g1 h1.1, g2 h1.2, g1 h2.1, g2 h2.2] with s a b c d
    exact Or.inr (Or.inr ⟨rfl, ⟨a, b⟩, c, d⟩)

/-- the quarter from which a path comes -/
lemma sub_before (k : Fin 3) {x y μ₁ μ₂ : ℝ}
    (h : (k = 0 ∧ ((0 < x ∨ x = 0 ∧ μ₁ < 0) ∧ (x < D.a₀ ∨ x = D.a₀ ∧ 0 < μ₁)) ∧
        (0 < y ∨ y = 0 ∧ μ₂ < 0) ∧ (y < D.b₀ ∨ y = D.b₀ ∧ 0 < μ₂)) ∨
      (k = 1 ∧ ((D.a₀ < x ∨ x = D.a₀ ∧ μ₁ < 0) ∧ (x < D.a₀ + D.a₁ ∨ x = D.a₀ + D.a₁ ∧ 0 < μ₁)) ∧
        (0 < y ∨ y = 0 ∧ μ₂ < 0) ∧ (y < D.b₀ ∨ y = D.b₀ ∧ 0 < μ₂)) ∨
      (k = 2 ∧ ((0 < x ∨ x = 0 ∧ μ₁ < 0) ∧ (x < D.a₀ ∨ x = D.a₀ ∧ 0 < μ₁)) ∧
        (D.b₀ < y ∨ y = D.b₀ ∧ μ₂ < 0) ∧ (y < D.b₀ + D.b₁ ∨ y = D.b₀ + D.b₁ ∧ 0 < μ₂))) :
    ∀ᶠ s in 𝓝[>] (0 : ℝ), D.Sub k (x - μ₁ * s) (y - μ₂ * s) := by
  have h1 := (sub_after (D := D) k (x := x) (y := y) (μ₁ := -μ₁) (μ₂ := -μ₂)
    (by simpa only [Left.neg_pos_iff, Left.neg_neg_iff] using h)).1
  filter_upwards [h1] with s hs
  simpa only [neg_mul, ← sub_eq_add_neg] using hs

/-- the lifted path at a time where the billiard path runs straight -/
lemma shape_S {x y μ₁ μ₂ : ℝ} (h1 : μ₁ ≠ 0) (h2 : μ₂ ≠ 0) (h : (⟨x, y⟩ : ℂ) ∈ D.tab.carrier) :
    ∃ k k', (∀ᶠ s in 𝓝[>] (0 : ℝ), D.Sub k (x - μ₁ * s) (y - μ₂ * s)) ∧
      ((∀ᶠ s in 𝓝[>] (0 : ℝ), D.Sub k' (x + μ₁ * s) (y + μ₂ * s)) ∧ D.ko x y μ₁ μ₂ = k') ∧
      ((k' = k ∧ sg μ₁ * (x - D.c₁ k) = sg μ₁ * (x - D.c₁ k) ∧
        sg μ₂ * (y - D.c₂ k) = sg μ₂ * (y - D.c₂ k) ∧ |x - D.c₁ k| < D.wd k ∧
        |y - D.c₂ k| < D.hg k) ∨
      (k' = r k ∧ sg μ₁ * (x - D.c₁ k) = D.wd k ∧ sg μ₁ * (x - D.c₁ k') = -D.wd (r k) ∧
        sg μ₂ * (y - D.c₂ k') = sg μ₂ * (y - D.c₂ k) ∧ |y - D.c₂ k| < D.hg k) ∨
      (k' = u k ∧ sg μ₂ * (y - D.c₂ k) = D.hg k ∧ sg μ₂ * (y - D.c₂ k') = -D.hg (u k) ∧
        sg μ₁ * (x - D.c₁ k') = sg μ₁ * (x - D.c₁ k) ∧ |x - D.c₁ k| < D.wd k)) := by
  have b1 := D.ha₀; have b2 := D.ha₁; have b3 := D.hb₀; have b4 := D.hb₁
  rw [mem_tab] at h
  have hs1 : sg (1 : ℝ) = 1 := sg_of_pos one_pos
  rcases lt_trichotomy x D.a₀ with hx | rfl | hx
  · have hx0 : 0 < x := by rcases h with h | h <;> exact h.1.1
    rcases lt_trichotomy y D.b₀ with hy | rfl | hy
    · have hy0 : 0 < y := by rcases h with h | h <;> exact h.2.1
      have hh : D.Sub 0 x y := Or.inl ⟨rfl, ⟨hx0, hx⟩, hy0, hy⟩
      have h3 := hh.bound (Or.inl rfl) (Or.inl rfl)
      rw [one_mul, one_mul] at h3
      exact ⟨0, 0, sub_before 0 (Or.inl ⟨rfl, ⟨Or.inl hx0, Or.inl hx⟩, Or.inl hy0, Or.inl hy⟩),
        sub_after 0 (Or.inl ⟨rfl, ⟨Or.inl hx0, Or.inl hx⟩, Or.inl hy0, Or.inl hy⟩),
        Or.inl ⟨rfl, rfl, rfl, h3⟩⟩
    · have h3 : |x - 0| < D.a₀ := by rw [sub_zero, abs_of_pos hx0]; exact hx
      rcases lt_or_gt_of_ne h2 with hm | hm
      · refine ⟨2, 0, sub_before 2 (Or.inr (Or.inr ⟨rfl, ⟨Or.inl hx0, Or.inl hx⟩,
            Or.inr ⟨rfl, hm⟩, Or.inl (by linarith)⟩)),
          sub_after 0 (Or.inl ⟨rfl, ⟨Or.inl hx0, Or.inl hx⟩, Or.inl b3, Or.inr ⟨rfl, hm⟩⟩),
          Or.inr (Or.inr ⟨rfl, ?_, ?_, rfl, h3⟩)⟩ <;> rw [sg_of_neg hm]
        · show -1 * (D.b₀ - (D.b₀ + D.b₁)) = D.b₁; ring
        · show -1 * (D.b₀ - 0) = -D.b₀; ring
      · refine ⟨0, 2, sub_before 0 (Or.inl ⟨rfl, ⟨Or.inl hx0, Or.inl hx⟩, Or.inl b3,
            Or.inr ⟨rfl, hm⟩⟩),
          sub_after 2 (Or.inr (Or.inr ⟨rfl, ⟨Or.inl hx0, Or.inl hx⟩, Or.inr ⟨rfl, hm⟩,
            Or.inl (by linarith)⟩)),
          Or.inr (Or.inr ⟨rfl, ?_, ?_, rfl, h3⟩)⟩ <;> rw [sg_of_pos hm]
        · show 1 * (D.b₀ - 0) = D.b₀; ring
        · show 1 * (D.b₀ - (D.b₀ + D.b₁)) = -D.b₁; ring
    · have hy1 : y < D.b₀ + D.b₁ := by rcases h with h | h <;> linarith [h.2.2]
      have hh : D.Sub 2 x y := Or.inr (Or.inr ⟨rfl, ⟨hx0, hx⟩, hy, hy1⟩)
      have h3 := hh.bound (Or.inl rfl) (Or.inl rfl)
      rw [one_mul, one_mul] at h3
      exact ⟨2, 2, sub_before 2 (Or.inr (Or.inr ⟨rfl, ⟨Or.inl hx0, Or.inl hx⟩, Or.inl hy,
          Or.inl hy1⟩)),
        sub_after 2 (Or.inr (Or.inr ⟨rfl, ⟨Or.inl hx0, Or.inl hx⟩, Or.inl hy, Or.inl hy1⟩)),
        Or.inl ⟨rfl, rfl, rfl, h3⟩⟩
  · have hy : 0 < y ∧ y < D.b₀ := by
      rcases h with h | h
      · exact h.2
      · exact absurd h.1.2 (lt_irrefl _)
    have h3 : |y - 0| < D.b₀ := by rw [sub_zero, abs_of_pos hy.1]; exact hy.2
    rcases lt_or_gt_of_ne h1 with hm | hm
    · refine ⟨1, 0, sub_before 1 (Or.inr (Or.inl ⟨rfl, ⟨Or.inr ⟨rfl, hm⟩, Or.inl (by linarith)⟩,
          Or.inl hy.1, Or.inl hy.2⟩)),
        sub_after 0 (Or.inl ⟨rfl, ⟨Or.inl b1, Or.inr ⟨rfl, hm⟩⟩, Or.inl hy.1, Or.inl hy.2⟩),
        Or.inr (Or.inl ⟨rfl, ?_, ?_, rfl, h3⟩)⟩ <;> rw [sg_of_neg hm]
      · show -1 * (D.a₀ - (D.a₀ + D.a₁)) = D.a₁; ring
      · show -1 * (D.a₀ - 0) = -D.a₀; ring
    · refine ⟨0, 1, sub_before 0 (Or.inl ⟨rfl, ⟨Or.inl b1, Or.inr ⟨rfl, hm⟩⟩, Or.inl hy.1,
          Or.inl hy.2⟩),
        sub_after 1 (Or.inr (Or.inl ⟨rfl, ⟨Or.inr ⟨rfl, hm⟩, Or.inl (by linarith)⟩,
          Or.inl hy.1, Or.inl hy.2⟩)),
        Or.inr (Or.inl ⟨rfl, ?_, ?_, rfl, h3⟩)⟩ <;> rw [sg_of_pos hm]
      · show 1 * (D.a₀ - 0) = D.a₀; ring
      · show 1 * (D.a₀ - (D.a₀ + D.a₁)) = -D.a₁; ring
  · have hy : (0 < x ∧ x < D.a₀ + D.a₁) ∧ 0 < y ∧ y < D.b₀ := by
      rcases h with h | h
      · exact h
      · exact absurd h.1.2 (lt_asymm hx)
    have hh : D.Sub 1 x y := Or.inr (Or.inl ⟨rfl, ⟨hx, hy.1.2⟩, hy.2⟩)
    have h3 := hh.bound (Or.inl rfl) (Or.inl rfl)
    rw [one_mul, one_mul] at h3
    exact ⟨1, 1, sub_before 1 (Or.inr (Or.inl ⟨rfl, ⟨Or.inl hx, Or.inl hy.1.2⟩, Or.inl hy.2.1,
        Or.inl hy.2.2⟩)),
      sub_after 1 (Or.inr (Or.inl ⟨rfl, ⟨Or.inl hx, Or.inl hy.1.2⟩, Or.inl hy.2.1,
        Or.inl hy.2.2⟩)),
      Or.inl ⟨rfl, rfl, rfl, h3⟩⟩

/-- the lifted path at a time where the billiard path is reflected at a vertical wall -/
lemma shape_V {x y μ₁ μ₂ : ℝ} (h2 : μ₂ ≠ 0) (h : D.OnV x y)
    (hin : ∀ᶠ s in 𝓝[>] (0 : ℝ), (⟨x - μ₁ * s, y - μ₂ * s⟩ : ℂ) ∈ D.tab.carrier) :
    ∃ k k', (∀ᶠ s in 𝓝[>] (0 : ℝ), D.Sub k (x - μ₁ * s) (y - μ₂ * s)) ∧
      ((∀ᶠ s in 𝓝[>] (0 : ℝ), D.Sub k' (x + -μ₁ * s) (y + μ₂ * s)) ∧ D.ko x y (-μ₁) μ₂ = k') ∧
      ((k' = k ∧ sg (-μ₁) * (x - D.c₁ k) = sg μ₁ * (x - D.c₁ k) ∧
        sg μ₂ * (y - D.c₂ k) = sg μ₂ * (y - D.c₂ k) ∧ |x - D.c₁ k| < D.wd k ∧
        |y - D.c₂ k| < D.hg k) ∨
      (k' = r k ∧ sg μ₁ * (x - D.c₁ k) = D.wd k ∧ sg (-μ₁) * (x - D.c₁ k') = -D.wd (r k) ∧
        sg μ₂ * (y - D.c₂ k') = sg μ₂ * (y - D.c₂ k) ∧ |y - D.c₂ k| < D.hg k) ∨
      (k' = u k ∧ sg μ₂ * (y - D.c₂ k) = D.hg k ∧ sg μ₂ * (y - D.c₂ k') = -D.hg (u k) ∧
        sg (-μ₁) * (x - D.c₁ k') = sg μ₁ * (x - D.c₁ k) ∧ |x - D.c₁ k| < D.wd k)) := by
  have b1 := D.ha₀; have b2 := D.ha₁; have b3 := D.hb₀; have b4 := D.hb₁
  rcases h with ⟨rfl, hy0, hy1⟩ | ⟨rfl, hy0, hy1⟩ | ⟨rfl, hy0, hy1⟩
  · -- the wall on the left
    have hm : μ₁ < 0 := by
      obtain ⟨s, hs, hs0⟩ := (hin.and self_mem_nhdsWithin).exists
      have hs0 : 0 < s := hs0
      rw [mem_tab] at hs
      by_contra hn
      have := mul_nonneg (not_lt.1 hn) hs0.le
      rcases hs with hs | hs <;> linarith [hs.1.1]
    have hm' : 0 < -μ₁ := by linarith
    have h3 : |(0 : ℝ) - 0| < D.a₀ := by simpa using b1
    have h4 : sg (-μ₁) * ((0 : ℝ) - 0) = sg μ₁ * (0 - 0) := by ring
    rcases lt_trichotomy y D.b₀ with hy | rfl | hy
    · exact ⟨0, 0, sub_before 0 (Or.inl ⟨rfl, ⟨Or.inr ⟨rfl, hm⟩, Or.inl b1⟩, Or.inl hy0,
          Or.inl hy⟩),
        sub_after 0 (Or.inl ⟨rfl, ⟨Or.inr ⟨rfl, hm'⟩, Or.inl b1⟩, Or.inl hy0, Or.inl hy⟩),
        Or.inl ⟨rfl, h4, rfl, h3, by
          show |y - 0| < D.b₀; rw [sub_zero, abs_of_pos hy0]; exact hy⟩⟩
    · rcases lt_or_gt_of_ne h2 with hn | hn
      · refine ⟨2, 0, sub_before 2 (Or.inr (Or.inr ⟨rfl, ⟨Or.inr ⟨rfl, hm⟩, Or.inl b1⟩,
            Or.inr ⟨rfl, hn⟩, Or.inl (by linarith)⟩)),
          sub_after 0 (Or.inl ⟨rfl, ⟨Or.inr ⟨rfl, hm'⟩, Or.inl b1⟩, Or.inl b3,
            Or.inr ⟨rfl, hn⟩⟩),
          Or.inr (Or.inr ⟨rfl, ?_, ?_, h4, h3⟩)⟩ <;> rw [sg_of_neg hn]
        · show -1 * (D.b₀ - (D.b₀ + D.b₁)) = D.b₁; ring
        · show -1 * (D.b₀ - 0) = -D.b₀; ring
      · refine ⟨0, 2, sub_before 0 (Or.inl ⟨rfl, ⟨Or.inr ⟨rfl, hm⟩, Or.inl b1⟩, Or.inl b3,
            Or.inr ⟨rfl, hn⟩⟩),
          sub_after 2 (Or.inr (Or.inr ⟨rfl, ⟨Or.inr ⟨rfl, hm'⟩, Or.inl b1⟩, Or.inr ⟨rfl, hn⟩,
            Or.inl (by linarith)⟩)),
          Or.inr (Or.inr ⟨rfl, ?_, ?_, h4, h3⟩)⟩ <;> rw [sg_of_pos hn]
        · show 1 * (D.b₀ - 0) = D.b₀; ring
        · show 1 * (D.b₀ - (D.b₀ + D.b₁)) = -D.b₁; ring
    · exact ⟨2, 2, sub_before 2 (Or.inr (Or.inr ⟨rfl, ⟨Or.inr ⟨rfl, hm⟩, Or.inl b1⟩, Or.inl hy,
          Or.inl hy1⟩)),
        sub_after 2 (Or.inr (Or.inr ⟨rfl, ⟨Or.inr ⟨rfl, hm'⟩, Or.inl b1⟩, Or.inl hy,
          Or.inl hy1⟩)),
        Or.inl ⟨rfl, h4, rfl, h3, by
          show |y - (D.b₀ + D.b₁)| < D.b₁; rw [abs_lt]; constructor <;> linarith⟩⟩
  · -- the wall on the right
    have hm : 0 < μ₁ := by
      obtain ⟨s, hs, hs0⟩ := (hin.and self_mem_nhdsWithin).exists
      have hs0 : 0 < s := hs0
      rw [mem_tab] at hs
      by_contra hn
      have := mul_nonneg (neg_nonneg.2 (not_lt.1 hn)) hs0.le
      rcases hs with hs | hs <;> linarith [hs.1.2]
    have hm' : -μ₁ < 0 := by linarith
    refine ⟨1, 1, sub_before 1 (Or.inr (Or.inl ⟨rfl, ⟨Or.inl (by linarith), Or.inr ⟨rfl, hm⟩⟩,
          Or.inl hy0, Or.inl hy1⟩)),
        sub_after 1 (Or.inr (Or.inl ⟨rfl, ⟨Or.inl (by linarith), Or.inr ⟨rfl, hm'⟩⟩,
          Or.inl hy0, Or.inl hy1⟩)),
        Or.inl ⟨rfl, ?_, rfl, ?_, ?_⟩⟩
    · show sg (-μ₁) * (D.a₀ + D.a₁ - (D.a₀ + D.a₁)) = sg μ₁ * (D.a₀ + D.a₁ - (D.a₀ + D.a₁)); ring
    · show |D.a₀ + D.a₁ - (D.a₀ + D.a₁)| < D.a₁; simpa using b2
    · show |y - 0| < D.b₀; rw [sub_zero, abs_of_pos hy0]; exact hy1
  · -- the vertical side of the step
    have hm : 0 < μ₁ := by
      obtain ⟨s, ⟨hs, hs1⟩, hs0⟩ := ((hin.and (ev_gt hy0 (-μ₂))).and self_mem_nhdsWithin).exists
      have hs0 : 0 < s := hs0
      rw [mem_tab] at hs
      by_contra hn
      have := mul_nonneg (neg_nonneg.2 (not_lt.1 hn)) hs0.le
      rcases hs with hs | hs
      · linarith [hs.2.2]
      · linarith [hs.1.2]
    have hm' : -μ₁ < 0 := by linarith
    refine ⟨2, 2, sub_before 2 (Or.inr (Or.inr ⟨rfl, ⟨Or.inl b1, Or.inr ⟨rfl, hm⟩⟩, Or.inl hy0,
          Or.inl hy1⟩)),
        sub_after 2 (Or.inr (Or.inr ⟨rfl, ⟨Or.inl b1, Or.inr ⟨rfl, hm'⟩⟩, Or.inl hy0,
          Or.inl hy1⟩)),
        Or.inr (Or.inl ⟨rfl, ?_, ?_, rfl, ?_⟩)⟩
    · rw [sg_of_pos hm]; show 1 * (D.a₀ - 0) = D.a₀; ring
    · rw [sg_of_neg hm']; show -1 * (D.a₀ - 0) = -D.a₀; ring
    · show |y - (D.b₀ + D.b₁)| < D.b₁; rw [abs_lt]; constructor <;> linarith

/-- the lifted path at a time where the billiard path is reflected at a horizontal wall -/
lemma shape_H {x y μ₁ μ₂ : ℝ} (h1 : μ₁ ≠ 0) (h : D.OnH x y)
    (hin : ∀ᶠ s in 𝓝[>] (0 : ℝ), (⟨x - μ₁ * s, y - μ₂ * s⟩ : ℂ) ∈ D.tab.carrier) :
    ∃ k k', (∀ᶠ s in 𝓝[>] (0 : ℝ), D.Sub k (x - μ₁ * s) (y - μ₂ * s)) ∧
      ((∀ᶠ s in 𝓝[>] (0 : ℝ), D.Sub k' (x + μ₁ * s) (y + -μ₂ * s)) ∧ D.ko x y μ₁ (-μ₂) = k') ∧
      ((k' = k ∧ sg μ₁ * (x - D.c₁ k) = sg μ₁ * (x - D.c₁ k) ∧
        sg (-μ₂) * (y - D.c₂ k) = sg μ₂ * (y - D.c₂ k) ∧ |x - D.c₁ k| < D.wd k ∧
        |y - D.c₂ k| < D.hg k) ∨
      (k' = r k ∧ sg μ₁ * (x - D.c₁ k) = D.wd k ∧ sg μ₁ * (x - D.c₁ k') = -D.wd (r k) ∧
        sg (-μ₂) * (y - D.c₂ k') = sg μ₂ * (y - D.c₂ k) ∧ |y - D.c₂ k| < D.hg k) ∨
      (k' = u k ∧ sg μ₂ * (y - D.c₂ k) = D.hg k ∧ sg (-μ₂) * (y - D.c₂ k') = -D.hg (u k) ∧
        sg μ₁ * (x - D.c₁ k') = sg μ₁ * (x - D.c₁ k) ∧ |x - D.c₁ k| < D.wd k)) := by
  have b1 := D.ha₀; have b2 := D.ha₁; have b3 := D.hb₀; have b4 := D.hb₁
  rcases h with ⟨rfl, hx0, hx1⟩ | ⟨rfl, hx0, hx1⟩ | ⟨rfl, hx0, hx1⟩
  · -- the wall below
    have hm : μ₂ < 0 := by
      obtain ⟨s, hs, hs0⟩ := (hin.and self_mem_nhdsWithin).exists
      have hs0 : 0 < s := hs0
      rw [mem_tab] at hs
      by_contra hn
      have := mul_nonneg (not_lt.1 hn) hs0.le
      rcases hs with hs | hs <;> linarith [hs.2.1]
    have hm' : 0 < -μ₂ := by linarith
    have h3 : |(0 : ℝ) - 0| < D.b₀ := by simpa using b3
    have h4 : sg (-μ₂) * ((0 : ℝ) - 0) = sg μ₂ * (0 - 0) := by ring
    rcases lt_trichotomy x D.a₀ with hx | rfl | hx
    · exact ⟨0, 0, sub_before 0 (Or.inl ⟨rfl, ⟨Or.inl hx0, Or.inl hx⟩, Or.inr ⟨rfl, hm⟩,
          Or.inl b3⟩),
        sub_after 0 (Or.inl ⟨rfl, ⟨Or.inl hx0, Or.inl hx⟩, Or.inr ⟨rfl, hm'⟩, Or.inl b3⟩),
        Or.inl ⟨rfl, rfl, h4, by
          show |x - 0| < D.a₀; rw [sub_zero, abs_of_pos hx0]; exact hx, h3⟩⟩
    · rcases lt_or_gt_of_ne h1 with hn | hn
      · refine ⟨1, 0, sub_before 1 (Or.inr (Or.inl ⟨rfl, ⟨Or.inr ⟨rfl, hn⟩,
            Or.inl (by linarith)⟩, Or.inr ⟨rfl, hm⟩, Or.inl b3⟩)),
          sub_after 0 (Or.inl ⟨rfl, ⟨Or.inl b1, Or.inr ⟨rfl, hn⟩⟩, Or.inr ⟨rfl, hm'⟩,
            Or.inl b3⟩),
          Or.inr (Or.inl ⟨rfl, ?_, ?_, h4, h3⟩)⟩ <;> rw [sg_of_neg hn]
        · show -1 * (D.a₀ - (D.a₀ + D.a₁)) = D.a₁; ring
        · show -1 * (D.a₀ - 0) = -D.a₀; ring
      · refine ⟨0, 1, sub_before 0 (Or.inl ⟨rfl, ⟨Or.inl b1, Or.inr ⟨rfl, hn⟩⟩,
            Or.inr ⟨rfl, hm⟩, Or.inl b3⟩),
          sub_after 1 (Or.inr (Or.inl ⟨rfl, ⟨Or.inr ⟨rfl, hn⟩, Or.inl (by linarith)⟩,
            Or.inr ⟨rfl, hm'⟩, Or.inl b3⟩)),
          Or.inr (Or.inl ⟨rfl, ?_, ?_, h4, h3⟩)⟩ <;> rw [sg_of_pos hn]
        · show 1 * (D.a₀ - 0) = D.a₀; ring
        · show 1 * (D.a₀ - (D.a₀ + D.a₁)) = -D.a₁; ring
    · exact ⟨1, 1, sub_before 1 (Or.inr (Or.inl ⟨rfl, ⟨Or.inl hx, Or.inl hx1⟩,
          Or.inr ⟨rfl, hm⟩, Or.inl b3⟩)),
        sub_after 1 (Or.inr (Or.inl ⟨rfl, ⟨Or.inl hx, Or.inl hx1⟩, Or.inr ⟨rfl, hm'⟩,
          Or.inl b3⟩)),
        Or.inl ⟨rfl, rfl, h4, by
          show |x - (D.a₀ + D.a₁)| < D.a₁; rw [abs_lt]; constructor <;> linarith, h3⟩⟩
  · -- the wall above
    have hm : 0 < μ₂ := by
      obtain ⟨s, hs, hs0⟩ := (hin.and self_mem_nhdsWithin).exists
      have hs0 : 0 < s := hs0
      rw [mem_tab] at hs
      by_contra hn
      have := mul_nonneg (neg_nonneg.2 (not_lt.1 hn)) hs0.le
      rcases hs with hs | hs <;> linarith [hs.2.2]
    have hm' : -μ₂ < 0 := by linarith
    refine ⟨2, 2, sub_before 2 (Or.inr (Or.inr ⟨rfl, ⟨Or.inl hx0, Or.inl hx1⟩,
          Or.inl (by linarith), Or.inr ⟨rfl, hm⟩⟩)),
        sub_after 2 (Or.inr (Or.inr ⟨rfl, ⟨Or.inl hx0, Or.inl hx1⟩, Or.inl (by linarith),
          Or.inr ⟨rfl, hm'⟩⟩)),
        Or.inl ⟨rfl, rfl, ?_, ?_, ?_⟩⟩
    · show sg (-μ₂) * (D.b₀ + D.b₁ - (D.b₀ + D.b₁)) = sg μ₂ * (D.b₀ + D.b₁ - (D.b₀ + D.b₁)); ring
    · show |x - 0| < D.a₀; rw [sub_zero, abs_of_pos hx0]; exact hx1
    · show |D.b₀ + D.b₁ - (D.b₀ + D.b₁)| < D.b₁; simpa using b4
  · -- the horizontal side of the step
    have hm : 0 < μ₂ := by
      obtain ⟨s, ⟨hs, hs1⟩, hs0⟩ := ((hin.and (ev_gt hx0 (-μ₁))).and self_mem_nhdsWithin).exists
      have hs0 : 0 < s := hs0
      rw [mem_tab] at hs
      by_contra hn
      have := mul_nonneg (neg_nonneg.2 (not_lt.1 hn)) hs0.le
      rcases hs with hs | hs
      · linarith [hs.2.2]
      · linarith [hs.1.2]
    have hm' : -μ₂ < 0 := by linarith
    refine ⟨1, 1, sub_before 1 (Or.inr (Or.inl ⟨rfl, ⟨Or.inl hx0, Or.inl hx1⟩, Or.inl b3,
          Or.inr ⟨rfl, hm⟩⟩)),
        sub_after 1 (Or.inr (Or.inl ⟨rfl, ⟨Or.inl hx0, Or.inl hx1⟩, Or.inl b3,
          Or.inr ⟨rfl, hm'⟩⟩)),
        Or.inr (Or.inr ⟨rfl, ?_, ?_, rfl, ?_⟩)⟩
    · rw [sg_of_pos hm]; show 1 * (D.b₀ - 0) = D.b₀; ring
    · rw [sg_of_neg hm']; show -1 * (D.b₀ - 0) = -D.b₀; ring
    · show |x - (D.a₀ + D.a₁)| < D.a₁; rw [abs_lt]; constructor <;> linarith

/-- the speeds of a billiard path along the axes do not change -/
lemma abs_vel (hQ : D.tab.IsPolygonalDomain) {C : ℝ → State Unit} (h : D.tab.billiard.IsCurve C)
    {t : ℝ} (ht : 0 ≤ t) :
    |(C t).vel.re| = |(C 0).vel.re| ∧ |(C t).vel.im| = |(C 0).vel.im| := by
  have hW := hQ.billiard_wellFormed
  have h1 : ∀ n, |(C (D.tab.billiard.times C n)).vel.re| = |(C 0).vel.re| ∧
      |(C (D.tab.billiard.times C n)).vel.im| = |(C 0).vel.im| := fun n => by
    induction n with
    | zero => exact ⟨rfl, rfl⟩
    | succ n ih =>
      obtain ⟨h2, h3, h4, -⟩ := h.leg hW (h.times_nonneg hW n)
      obtain ⟨e, h5, h6, h7⟩ := IsCurve.turns_eq
        (d := (C (D.tab.billiard.times C n)).fwd _) h2 (fun s hs hs' => by
          rw [add_sub_assoc, (h3 _ (by linarith) (by linarith)).1, State.fwd_fwd,
            sub_eq_add_neg]) h4
      have h8 : C (D.tab.billiard.times C (n + 1)) = _ := h7
      rcases D.wall_cases h5 h6 with ⟨-, h9⟩ | ⟨-, h9⟩ <;> rw [h8, h9]
      · exact ⟨by rw [← ih.1]; exact abs_neg _, ih.2⟩
      · exact ⟨ih.1, by rw [← ih.2]; exact abs_neg _⟩
  obtain ⟨n, h2, h3⟩ := h.exists_index hW ht
  rw [h.eq_fwd hW h2 h3]
  exact h1 n

/-- lifting a billiard trajectory, near one time -/
theorem unf_pt {C : ℝ → State Unit} {v : ℂ} (hv₁ : v.re ≠ 0) (hv₂ : v.im ≠ 0) {t : ℝ} (ht : 0 < t)
    (hl : D.tab.billiard.Straight C (2 * t) ∨ D.tab.billiard.Turns C (2 * t))
    (ha : |(C (2 * t)).vel.re| = |v.re| ∧ |(C (2 * t)).vel.im| = |v.im|) :
    D.surf.Straight (fun s => D.unf v (C (2 * s))) t ∨
      D.surf.Turns (fun s => D.unf v (C (2 * s))) t := by
  have hne : ∀ {a : ℝ} {b : ℝ}, |a| = |b| → b ≠ 0 → a ≠ 0 := fun h h' => by
    rw [← abs_pos, h, abs_pos]; exact h'
  have hsub : ∀ (b : State Unit) (s : ℝ), b.fwd (-s) =
      ⟨(), ⟨b.pos.re - b.vel.re * s, b.pos.im - b.vel.im * s⟩, ⟨b.vel.re,
          b.vel.im⟩⟩ := fun b s => by
    refine State.ext rfl (Complex.ext ?_ ?_) rfl
    · simp only [State.fwd, Complex.add_re, Complex.smul_re, smul_eq_mul]; ring
    · simp only [State.fwd, Complex.add_im, Complex.smul_im, smul_eq_mul]; ring
  have hadd : ∀ (b : State Unit) (s : ℝ), b.fwd s =
      ⟨(), ⟨b.pos.re + b.vel.re * s, b.pos.im + b.vel.im * s⟩, ⟨b.vel.re,
          b.vel.im⟩⟩ := fun b s => by
    refine State.ext rfl (Complex.ext ?_ ?_) rfl
    · simp only [State.fwd, Complex.add_re, Complex.smul_re, smul_eq_mul]; ring
    · simp only [State.fwd, Complex.add_im, Complex.smul_im, smul_eq_mul]; ring
  have hev : ∀ {ε : ℝ} {P : ℝ → Prop}, 0 < ε → (∀ s, 0 < s → s < ε → P s) →
      ∀ᶠ s in 𝓝[>] (0 : ℝ), P s := fun h1 h2 => by
    filter_upwards [ev_of_lt h1] with s hs; exact h2 s hs.1 hs.2
  have hloc : D.surf.Straight (fun s => D.unf v (C (2 * s))) (2 * t / 2) ∨
      D.surf.Turns (fun s => D.unf v (C (2 * s))) (2 * t / 2) := by
    have ht2 : 0 < 2 * t := by linarith
    rcases hl with ⟨ε, h3, h4⟩ | ⟨ε, h3, b, e, h4, h5, h6, h7, h8⟩
    · have hin := (h4 0 (by simpa using h3)).2.1
      rw [add_zero] at hin
      obtain ⟨k, k', c1, ⟨c2, c3⟩, c4⟩ := shape_S (hne ha.1 hv₁) (hne ha.2 hv₂) hin
      refine unf_loc ha.1 ha.2 ha.1 ha.2 (hev h3 fun s hs hs' => ?_)
        (hev h3 fun s hs hs' => ?_) rfl c1 c2 c3 c4
      · rw [sub_eq_add_neg, (h4 (-s) (by rwa [abs_neg, abs_of_pos hs])).1, hsub]
      · rw [(h4 s (by rwa [abs_of_pos hs])).1, hadd]
    · have hbef : ∀ᶠ s in 𝓝[>] (0 : ℝ), C (2 * t - s) = ⟨(), ⟨b.pos.re - b.vel.re * s,
          b.pos.im - b.vel.im * s⟩, ⟨b.vel.re, b.vel.im⟩⟩ :=
        hev h3 fun s hs hs' => by rw [(h7 s hs hs').1, hsub]
      have hin : ∀ᶠ s in 𝓝[>] (0 : ℝ), (⟨b.pos.re - b.vel.re * s,
          b.pos.im - b.vel.im * s⟩ : ℂ) ∈ D.tab.carrier :=
        hev h3 fun s hs hs' => by
          have h9 := h7 s hs hs'
          rw [h9.1, hsub] at h9
          exact h9.2.1
      rcases D.wall_cases h4 h5 with ⟨h9, h10⟩ | ⟨h9, h10⟩ <;> rw [← h6] at h10
      · rw [h10] at ha
        have ha1 : |b.vel.re| = |v.re| := by rw [← ha.1]; exact (abs_neg _).symm
        obtain ⟨k, k', c1, ⟨c2, c3⟩, c4⟩ := shape_V (hne ha.2 hv₂) h9 hin
        exact unf_loc ha1 ha.2 ha.1 ha.2 hbef (hev h3 fun s hs hs' => by
          rw [(h8 s hs hs').1, h10, hadd]) h10 c1 c2 c3 c4
      · rw [h10] at ha
        have ha2 : |b.vel.im| = |v.im| := by rw [← ha.2]; exact (abs_neg _).symm
        obtain ⟨k, k', c1, ⟨c2, c3⟩, c4⟩ := shape_H (hne ha.1 hv₁) h9 hin
        exact unf_loc ha.1 ha2 ha.1 ha.2 hbef (hev h3 fun s hs hs' => by
          rw [(h8 s hs hs').1, h10, hadd]) h10 c1 c2 c3 c4
  rwa [mul_div_cancel_left₀ t (two_ne_zero)] at hloc

/-- **lifting a billiard trajectory** off the axes gives a trajectory of the surface that does not
meet the regular vertices -/
theorem unfold_isCurve (hQ : D.tab.IsPolygonalDomain) {C : ℝ → State Unit}
    (h : D.tab.billiard.IsCurve C) (h0 : (C 0).pos ∈ D.tab.carrier) {v : ℂ}
    (hv₁ : v.re ≠ 0) (hv₂ : v.im ≠ 0) (hv : ‖v‖ = 1) (h1 : |(C 0).vel.re| = |v.re|)
    (h2 : |(C 0).vel.im| = |v.im|) :
    D.surf.IsCurve (fun s => D.unf v (C (2 * s))) ∧
      ∀ t, 0 ≤ t → ¬ D.Wp v (D.unf v (C (2 * t))) := by
  have b1 := D.ha₀; have b2 := D.ha₁; have b3 := D.hb₀; have b4 := D.hb₁
  have hab : ∀ t, 0 ≤ t → |(C t).vel.re| = |v.re| ∧ |(C t).vel.im| = |v.im| := fun t ht =>
    ⟨(abs_vel hQ h ht).1.trans h1, (abs_vel hQ h ht).2.trans h2⟩
  have hne : ∀ {a : ℝ} {b : ℝ}, |a| = |b| → b ≠ 0 → a ≠ 0 := fun h h' => by
    rw [← abs_pos, h, abs_pos]; exact h'
  have hsub : ∀ (b : State Unit) (s : ℝ), b.fwd (-s) =
      ⟨(), ⟨b.pos.re - b.vel.re * s, b.pos.im - b.vel.im * s⟩, ⟨b.vel.re,
          b.vel.im⟩⟩ := fun b s => by
    refine State.ext rfl (Complex.ext ?_ ?_) rfl
    · simp only [State.fwd, Complex.add_re, Complex.smul_re, smul_eq_mul]; ring
    · simp only [State.fwd, Complex.add_im, Complex.smul_im, smul_eq_mul]; ring
  have hadd : ∀ (b : State Unit) (s : ℝ), b.fwd s =
      ⟨(), ⟨b.pos.re + b.vel.re * s, b.pos.im + b.vel.im * s⟩, ⟨b.vel.re,
          b.vel.im⟩⟩ := fun b s => by
    refine State.ext rfl (Complex.ext ?_ ?_) rfl
    · simp only [State.fwd, Complex.add_re, Complex.smul_re, smul_eq_mul]; ring
    · simp only [State.fwd, Complex.add_im, Complex.smul_im, smul_eq_mul]; ring
  have hev : ∀ {ε : ℝ} {P : ℝ → Prop}, 0 < ε → (∀ s, 0 < s → s < ε → P s) →
      ∀ᶠ s in 𝓝[>] (0 : ℝ), P s := fun h1 h2 => by
    filter_upwards [ev_of_lt h1] with s hs; exact h2 s hs.1 hs.2
  -- where the path is
  have hpos : ∀ t, 0 ≤ t → (C t).pos ∈ D.tab.carrier ∨ D.OnV (C t).pos.re (C t).pos.im ∨
      D.OnH (C t).pos.re (C t).pos.im := fun t ht => by
    rcases ht.eq_or_lt with rfl | ht
    · exact Or.inl h0
    · rcases h.loc t ht with ⟨ε, h3, h4⟩ | ⟨ε, h3, b, e, h4, h5, h6, -⟩
      · have := (h4 0 (by simpa using h3)).2.1
        rw [add_zero] at this
        exact Or.inl this
      · rcases D.wall_cases h4 h5 with ⟨h7, h8⟩ | ⟨h7, h8⟩ <;> rw [h6, h8]
        · exact Or.inr (Or.inl h7)
        · exact Or.inr (Or.inr h7)
  refine ⟨⟨fun t _ => hv, ?_, fun t ht => ?_⟩, fun t ht hW => ?_⟩
  · -- the start
    have hn1 := hne h1 hv₁
    have hn2 := hne h2 hv₂
    obtain ⟨-, k', -, ⟨h3, h4⟩, -⟩ := shape_S hn1 hn2 h0
    obtain ⟨ε, h5, h6⟩ := h.start
    obtain ⟨ε', h7, h8⟩ := exists_of_ev h3
    refine ⟨min (ε / 2) (ε' / 2), lt_min (half_pos h5) (half_pos h7), fun s hs hs' => ?_⟩
    have d1 := hs'.trans_le (min_le_left _ _)
    have d2 := hs'.trans_le (min_le_right _ _)
    have h9 := (h6 (2 * s) (by linarith) (by linarith)).1
    rw [hadd] at h9
    have h10 := unf_of_sub (v := v) (μ₁ := (C 0).vel.re) (μ₂ := (C 0).vel.im)
      (h8 (2 * s) (by linarith) (by linarith))
    rw [h9, mul_zero]
    refine ⟨?_, h10.2⟩
    rw [h10.1]
    unfold unf
    rw [h4, ct_fwd, ← h1, ← h2]
    have e1 := sg_mul' (C 0).vel.re
    have e2 := sg_mul' (C 0).vel.im
    congr 1
    · linear_combination (2 * s) * e1
    · linear_combination (2 * s) * e2
  · exact unf_pt hv₁ hv₂ ht (h.loc (2 * t) (by linarith)) (hab (2 * t) (by linarith))
  · -- the regular vertices
    have h3 := hpos (2 * t) (by linarith)
    obtain ⟨b, hb⟩ : ∃ b, b = C (2 * t) := ⟨_, rfl⟩
    rw [← hb] at h3 hW
    obtain ⟨k, y₁, y₂, h4, h5⟩ := hW
    unfold unf at h4
    obtain ⟨h6, h7, h8⟩ := D.ct_inj h4
    rw [h6] at h7 h8
    obtain ⟨x, y, hxy⟩ : ∃ x y, x = b.pos.re ∧ y = b.pos.im := ⟨_, _, rfl, rfl⟩
    have h9 : ((0 < x ∧ x < D.a₀ + D.a₁) ∧ 0 < y ∧ y < D.b₀) ∨
      ((0 < x ∧ x < D.a₀) ∧ 0 < y ∧ y < D.b₀ + D.b₁) ∨ D.OnV x y ∨ D.OnH x y := by
      rw [hxy.1, hxy.2]
      rcases h3 with (h3 | h3) | h3 | h3
      exacts [Or.inl h3, Or.inr (Or.inl h3), Or.inr (Or.inr (Or.inl h3)),
        Or.inr (Or.inr (Or.inr h3))]
    rw [← hxy.1] at h7
    rw [← hxy.2] at h8
    have hz : ∀ {a b : ℝ}, sg a * b = 0 → b = 0 := fun {a b} h => by
      rcases mul_eq_zero.1 h with h | h
      · rcases sg_pm a with h' | h' <;> rw [h'] at h <;> norm_num at h
      · exact h
    have hz' : ∀ {a b : ℝ}, |sg a * b| = |b| := fun {a b} => by
      rw [abs_mul]; rcases sg_pm a with h' | h' <;> rw [h'] <;> simp
    have hc : (x = D.c₁ k ∧ y = D.c₂ k) ∨ (x = D.a₀ ∧ y = D.b₀ + D.b₁) ∨
        (x = -D.a₀) ∨ (x = D.a₀ + D.a₁ ∧ y = D.b₀) ∨ y = -D.b₀ := by
      rcases h5 with ⟨h5, h5'⟩ | ⟨rfl, h5, h5'⟩ | ⟨rfl, h5, h5'⟩
      · rw [h5] at h7; rw [h5'] at h8
        exact Or.inl ⟨sub_eq_zero.1 (hz h7), sub_eq_zero.1 (hz h8)⟩
      · rw [h5'] at h8
        rw [← h7, hz'] at h5
        have e2 : y - (D.b₀ + D.b₁) = 0 := hz h8
        have e1 : |x - 0| = D.a₀ := h5
        rw [sub_zero, abs_eq b1.le] at e1
        rcases e1 with e1 | e1
        · exact Or.inr (Or.inl ⟨e1, by linarith⟩)
        · exact Or.inr (Or.inr (Or.inl e1))
      · rw [h5'] at h7
        rw [← h8, hz'] at h5
        have e2 : x - (D.a₀ + D.a₁) = 0 := hz h7
        have e1 : |y - 0| = D.b₀ := h5
        rw [sub_zero, abs_eq b3.le] at e1
        rcases e1 with e1 | e1
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by linarith, e1⟩)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr e1)))
    have hc' : (x = 0 ∧ y = 0) ∨ (x = D.a₀ + D.a₁ ∧ y = 0) ∨ (x = 0 ∧ y = D.b₀ + D.b₁) ∨
        (x = D.a₀ ∧ y = D.b₀ + D.b₁) ∨
        (x = -D.a₀) ∨ (x = D.a₀ + D.a₁ ∧ y = D.b₀) ∨ y = -D.b₀ := by
      rcases hc with ⟨h10, h11⟩ | hc
      · fin_cases k
        exacts [Or.inl ⟨h10, h11⟩, Or.inr (Or.inl ⟨h10, h11⟩), Or.inr (Or.inr (Or.inl ⟨h10, h11⟩))]
      · exact Or.inr (Or.inr (Or.inr hc))
    unfold OnV OnH at h9
    rcases h9 with ⟨⟨_, _⟩, _, _⟩ | ⟨⟨_, _⟩, _, _⟩ | (⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩) |
      (⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩) <;>
    rcases hc' with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | _ | ⟨_, _⟩ | _ <;> linarith

/-- lifting and folding back -/
lemma fold_unf {v : ℂ} {b : State Unit} (h : b.pos ∈ D.tab.carrier) (h1 : |b.vel.re| = |v.re|)
    (h2 : |b.vel.im| = |v.im|) : D.fold (D.unf v b) = b := by
  have b1 := D.ha₀; have b2 := D.ha₁; have b3 := D.hb₀; have b4 := D.hb₁
  unfold unf
  rw [fold_ct, ← h1, ← h2]
  obtain ⟨x, y, hx, hy⟩ : ∃ x y, x = b.pos.re ∧ y = b.pos.im := ⟨_, _, rfl, rfl⟩
  obtain ⟨k, hk⟩ : ∃ k, k = D.ko b.pos.re b.pos.im b.vel.re b.vel.im := ⟨_, rfl⟩
  rw [← hk, ← hx, ← hy]
  have h3 : ((0 < x ∧ x < D.a₀ + D.a₁) ∧ 0 < y ∧ y < D.b₀) ∨
      ((0 < x ∧ x < D.a₀) ∧ 0 < y ∧ y < D.b₀ + D.b₁) := by rw [hx, hy]; exact h
  have key : (0 < e₁ k * (x - D.c₁ k)) ∧ 0 < e₂ k * (y - D.c₂ k) := by
    fin_cases k
    · constructor
      · show 0 < 1 * (x - 0); rcases h3 with h | h <;> linarith [h.1.1]
      · show 0 < 1 * (y - 0); rcases h3 with h | h <;> linarith [h.2.1]
    · constructor
      · show 0 < -1 * (x - (D.a₀ + D.a₁)); rcases h3 with h | h <;> linarith [h.1.2]
      · show 0 < 1 * (y - 0); rcases h3 with h | h <;> linarith [h.2.1]
    · constructor
      · show 0 < 1 * (x - 0); rcases h3 with h | h <;> linarith [h.1.1]
      · show 0 < -1 * (y - (D.b₀ + D.b₁)); rcases h3 with h | h <;> linarith [h.2.2]
  have he : ∀ k, (e₁ k = 1 ∨ e₁ k = -1) ∧ (e₂ k = 1 ∨ e₂ k = -1) := fun k => by
    fin_cases k <;> simp [e₁, e₂]
  have gen : ∀ {ε z a : ℝ}, (ε = 1 ∨ ε = -1) → 0 < ε * z →
      ε * |sg a * z| = z ∧ ε * sg (sg a * z) * |a| = a := fun {ε z a} hε hz => by
    have e3 := sg_mul a
    rcases hε with rfl | rfl <;> rcases sg_pm a with h' | h' <;> rw [h'] at e3 ⊢
    · have : 0 < z := by linarith
      rw [one_mul, one_mul, abs_of_pos this, sg_of_pos this, one_mul, one_mul]
      exact ⟨rfl, by linarith⟩
    · have : -1 * z < 0 := by linarith
      rw [abs_of_neg this, sg_of_neg this]
      exact ⟨by ring, by linarith⟩
    · have : 1 * z < 0 := by linarith
      rw [abs_of_neg this, sg_of_neg this]
      exact ⟨by ring, by linarith⟩
    · have : 0 < -1 * z := by linarith
      rw [abs_of_pos this, sg_of_pos this]
      exact ⟨by ring, by linarith⟩
  have g1 := gen (a := b.vel.re) (he k).1 key.1
  have g2 := gen (a := b.vel.im) (he k).2 key.2
  refine State.ext rfl (Complex.ext ?_ ?_) (Complex.ext ?_ ?_)
  · show D.c₁ k + e₁ k * _ = _; rw [g1.1, ← hx]; ring
  · show D.c₂ k + e₂ k * _ = _; rw [g2.1, ← hy]; ring
  · exact g1.2
  · exact g2.2

end Dims
end PolySystem
end RationalBilliards
