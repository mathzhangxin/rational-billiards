/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec15_LShape.LSurface
import RationalBilliards.Sec14_Billiards.TrajectoriesAsCurves

/-!
# The flow on the L in coordinates centred at the rectangles

For a direction `v` that is not horizontal or vertical, a state of `Dims.surf` with velocity `v` is
written `ct v k y₁ y₂`: `y₁, y₂` are twice the coordinates relative to the centre of the rectangle
`k`, oriented so that the flow increases both.  The half-turn of the surface is
`(y₁, y₂) ↦ (-y₁, -y₂)`.  The next boundary state is given by an explicit rule
(`step_H`, `step_V`, `step_corner`).
-/

open Set

namespace RationalBilliards
namespace PolySystem

open Three (nx)

/-- (D) the sign of a real number, `1` at zero -/
noncomputable def sg (x : ℝ) : ℝ := if x < 0 then -1 else 1

lemma sg_cases (x : ℝ) : sg x = 1 ∧ 0 ≤ x ∨ sg x = -1 ∧ x < 0 := by
  unfold sg; split
  · exact Or.inr ⟨rfl, by assumption⟩
  · exact Or.inl ⟨rfl, not_lt.1 (by assumption)⟩

lemma sg_sq (x : ℝ) : sg x * sg x = 1 := by
  rcases sg_cases x with h | h <;> rw [h.1] <;> norm_num

lemma sg_mul (x : ℝ) : sg x * |x| = x := by
  rcases sg_cases x with h | h <;> rw [h.1]
  · rw [abs_of_nonneg h.2, one_mul]
  · rw [abs_of_neg h.2]; ring

lemma sg_mul' (x : ℝ) : sg x * x = |x| := by
  rcases sg_cases x with h | h <;> rw [h.1]
  · rw [abs_of_nonneg h.2, one_mul]
  · rw [abs_of_neg h.2]; ring

/-- the next boundary state, as a crossed state -/
lemma step_crossed {ι : Type*} {S : PolySystem ι} (hW : S.WellFormed) {a b : State ι}
    (hav : S.AvoidsMarked a) (hb : a.fwd (S.hitTime a) = b) {e : ℂ × ℂ} (he : e ∈ S.sides b.piece)
    (h : b.pos ∈ openSegment ℝ e.1 e.2) : S.step a = some (S.crossed b e) := by
  subst hb
  exact step_eq hW a hav he h

namespace Dims

variable (D : Dims)

/-- (D) the neighbour through the vertical sides -/
def r (i : Fin 3) : Fin 3 := nx i 1

/-- (D) the neighbour through the horizontal sides -/
def u (i : Fin 3) : Fin 3 := nx i 0

lemma r_r (i : Fin 3) : r (r i) = i := by revert i; decide
lemma u_u (i : Fin 3) : u (u i) = i := by revert i; decide
lemma nx_three (i : Fin 3) : nx i 3 = r i := by revert i; decide
lemma nx_two (i : Fin 3) : nx i 2 = u i := by revert i; decide

lemma hg_r (i : Fin 3) : D.hg (r i) = D.hg i := (D.hg_nx i).1
lemma wd_u (i : Fin 3) : D.wd (u i) = D.wd i := (D.wd_nx i).1

/-- (D) the state with velocity `v` at the centred coordinates `y₁, y₂` of the rectangle `k` -/
noncomputable def ct (v : ℂ) (k : Fin 3) (y₁ y₂ : ℝ) : State (Fin 3) :=
  ⟨k, ⟨(D.wd k + sg v.re * y₁) / 2, (D.hg k + sg v.im * y₂) / 2⟩, v⟩

/-- every state is of this form -/
lemma exists_ct (a : State (Fin 3)) : ∃ y₁ y₂, a = D.ct a.vel a.piece y₁ y₂ := by
  refine ⟨sg a.vel.re * (2 * a.pos.re - D.wd a.piece), sg a.vel.im * (2 * a.pos.im - D.hg a.piece),
    State.ext rfl (Complex.ext ?_ ?_) rfl⟩
  · show a.pos.re = (D.wd a.piece + sg a.vel.re * (sg a.vel.re * _)) / 2
    rw [← mul_assoc, sg_sq]; ring
  · show a.pos.im = (D.hg a.piece + sg a.vel.im * (sg a.vel.im * _)) / 2
    rw [← mul_assoc, sg_sq]; ring

lemma ct_inj {v : ℂ} {k k' : Fin 3} {y₁ y₂ z₁ z₂ : ℝ} (h : D.ct v k y₁ y₂ = D.ct v k' z₁ z₂) :
    k = k' ∧ y₁ = z₁ ∧ y₂ = z₂ := by
  obtain rfl : k = k' := congrArg State.piece h
  have h1 := congrArg (fun a => a.pos.re) h
  have h2 := congrArg (fun a => a.pos.im) h
  simp only [ct] at h1 h2
  have e1 := sg_sq v.re
  have e2 := sg_sq v.im
  refine ⟨rfl, ?_, ?_⟩
  · linear_combination (2 * sg v.re) * h1 - (y₁ - z₁) * e1
  · linear_combination (2 * sg v.im) * h2 - (y₂ - z₂) * e2

lemma ct_fwd (v : ℂ) (k : Fin 3) (y₁ y₂ s : ℝ) :
    (D.ct v k y₁ y₂).fwd s = D.ct v k (y₁ + 2 * |v.re| * s) (y₂ + 2 * |v.im| * s) := by
  have e1 := sg_mul v.re
  have e2 := sg_mul v.im
  refine State.ext rfl (Complex.ext ?_ ?_) rfl
  · simp only [State.fwd, ct, Complex.add_re, Complex.smul_re, smul_eq_mul]
    linear_combination (-s) * e1
  · simp only [State.fwd, ct, Complex.add_im, Complex.smul_im, smul_eq_mul]
    linear_combination (-s) * e2

lemma mem_piece (v : ℂ) (k : Fin 3) (y₁ y₂ : ℝ) :
    (D.ct v k y₁ y₂).pos ∈ D.surf.piece (D.ct v k y₁ y₂).piece ↔
      |y₁| < D.wd k ∧ |y₂| < D.hg k := by
  have h1 := D.wd_pos k
  have h2 := D.hg_pos k
  show (0 < (D.wd k + sg v.re * y₁) / 2 ∧ (D.wd k + sg v.re * y₁) / 2 < D.wd k) ∧
    (0 < (D.hg k + sg v.im * y₂) / 2 ∧ (D.hg k + sg v.im * y₂) / 2 < D.hg k) ↔ _
  rw [abs_lt, abs_lt]
  rcases sg_cases v.re with h | h <;> rcases sg_cases v.im with h' | h' <;> rw [h.1, h'.1] <;>
  constructor <;> rintro ⟨⟨h3, h4⟩, h5, h6⟩ <;> refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith

lemma pt_ct (v : ℂ) (k : Fin 3) (y₁ y₂ : ℝ) :
    D.surf.Pt (D.ct v k y₁ y₂) ↔ |y₁| < D.wd k ∧ |y₂| < D.hg k := by
  rw [← D.mem_piece v k y₁ y₂]
  exact ⟨fun h => h.1, fun h => ⟨h, Finset.notMem_empty _⟩⟩

/-! ### Sides -/

lemma mem_side (i : Fin 3) (z : ℂ) :
    (z ∈ openSegment ℝ (D.s i 0).1 (D.s i 0).2 ↔ z.im = 0 ∧ 0 < z.re ∧ z.re < D.wd i) ∧
    (z ∈ openSegment ℝ (D.s i 1).1 (D.s i 1).2 ↔ z.re = D.wd i ∧ 0 < z.im ∧ z.im < D.hg i) ∧
    (z ∈ openSegment ℝ (D.s i 2).1 (D.s i 2).2 ↔ z.im = D.hg i ∧ 0 < z.re ∧ z.re < D.wd i) ∧
    (z ∈ openSegment ℝ (D.s i 3).1 (D.s i 3).2 ↔ z.re = 0 ∧ 0 < z.im ∧ z.im < D.hg i) := by
  have h1 := D.wd_pos i
  have h2 := D.hg_pos i
  refine ⟨?_, ?_, ?_, ?_⟩
  · show z ∈ openSegment ℝ (⟨0, 0⟩ : ℂ) ⟨D.wd i, 0⟩ ↔ _
    rw [mem_openSegment_horiz, mem_openSegment_real h1.ne]
    exact and_congr_right fun _ => ⟨fun h => h.elim id fun h => by linarith [h.1, h.2], Or.inl⟩
  · show z ∈ openSegment ℝ (⟨D.wd i, 0⟩ : ℂ) ⟨D.wd i, D.hg i⟩ ↔ _
    rw [mem_openSegment_vert, mem_openSegment_real h2.ne]
    exact and_congr_right fun _ => ⟨fun h => h.elim id fun h => by linarith [h.1, h.2], Or.inl⟩
  · show z ∈ openSegment ℝ (⟨D.wd i, D.hg i⟩ : ℂ) ⟨0, D.hg i⟩ ↔ _
    rw [mem_openSegment_horiz, mem_openSegment_real h1.ne']
    exact and_congr_right fun _ => ⟨fun h => h.elim (fun h => by linarith [h.1, h.2]) id, Or.inr⟩
  · show z ∈ openSegment ℝ (⟨0, D.hg i⟩ : ℂ) ⟨0, 0⟩ ↔ _
    rw [mem_openSegment_vert, mem_openSegment_real h2.ne']
    exact and_congr_right fun _ => ⟨fun h => h.elim (fun h => by linarith [h.1, h.2]) id, Or.inr⟩

lemma crossed_s (b : State (Fin 3)) (j : Fin 4) :
    D.surf.crossed b (D.s b.piece j) = ⟨nx b.piece j, b.pos + D.shd b.piece j, b.vel⟩ := by
  show State.mk (D.surf.next _ _) (_ + D.surf.shift _ _) _ = _
  rw [next_s, shift_s]; rfl

/-- a point on a vertical side, on the way out (`ς = 1`) or in (`ς = -1`) -/
lemma cross_H {v : ℂ} {k : Fin 3} {ς y₂ : ℝ} (hς : ς = 1 ∨ ς = -1) (h : |y₂| < D.hg k) :
    ∃ e ∈ D.surf.sides k, (D.ct v k (ς * D.wd k) y₂).pos ∈ openSegment ℝ e.1 e.2 ∧
      D.surf.crossed (D.ct v k (ς * D.wd k) y₂) e = D.ct v (r k) (-ς * D.wd (r k)) y₂ := by
  have h1 := D.hg_r k
  have h2 := D.hg_pos k
  rw [abs_lt] at h
  have key : ∀ ε : ℝ, (ε = 1 ∨ ε = -1) → 0 < (D.hg k + ε * y₂) / 2 ∧
      (D.hg k + ε * y₂) / 2 < D.hg k := fun ε hε => by
    rcases hε with rfl | rfl <;> constructor <;> linarith
  have h3 := key (sg v.im) (by rcases sg_cases v.im with h | h <;> simp [h.1])
  have h4 : sg v.re * ς = 1 ∨ sg v.re * ς = -1 := by
    rcases sg_cases v.re with h | h <;> rcases hς with rfl | rfl <;> rw [h.1] <;> norm_num
  rcases h4 with h4 | h4
  · refine ⟨D.s k 1, D.s_mem k 1, (D.mem_side k _).2.1.2 ⟨?_, h3⟩, ?_⟩
    · show (D.wd k + sg v.re * (ς * D.wd k)) / 2 = _
      rw [← mul_assoc, h4]; ring
    · rw [show D.s k 1 = D.s (D.ct v k (ς * D.wd k) y₂).piece 1 from rfl, crossed_s]
      refine State.ext rfl (Complex.ext ?_ ?_) rfl
      · show (D.wd k + sg v.re * (ς * D.wd k)) / 2 + -D.wd k =
          (D.wd (r k) + sg v.re * (-ς * D.wd (r k))) / 2
        linear_combination (D.wd k / 2 + D.wd (r k) / 2) * h4
      · show (D.hg k + sg v.im * y₂) / 2 + 0 = (D.hg (r k) + sg v.im * y₂) / 2
        rw [h1, add_zero]
  · refine ⟨D.s k 3, D.s_mem k 3, (D.mem_side k _).2.2.2.2 ⟨?_, h3⟩, ?_⟩
    · show (D.wd k + sg v.re * (ς * D.wd k)) / 2 = _
      rw [← mul_assoc, h4]; ring
    · rw [show D.s k 3 = D.s (D.ct v k (ς * D.wd k) y₂).piece 3 from rfl, crossed_s]
      refine State.ext (nx_three k) (Complex.ext ?_ ?_) rfl
      · show (D.wd k + sg v.re * (ς * D.wd k)) / 2 + D.wd (nx k 3) =
          (D.wd (r k) + sg v.re * (-ς * D.wd (r k))) / 2
        rw [nx_three]
        linear_combination (D.wd k / 2 + D.wd (r k) / 2) * h4
      · show (D.hg k + sg v.im * y₂) / 2 + 0 = (D.hg (r k) + sg v.im * y₂) / 2
        rw [h1, add_zero]

/-- a point on a horizontal side -/
lemma cross_V {v : ℂ} {k : Fin 3} {ς y₁ : ℝ} (hς : ς = 1 ∨ ς = -1) (h : |y₁| < D.wd k) :
    ∃ e ∈ D.surf.sides k, (D.ct v k y₁ (ς * D.hg k)).pos ∈ openSegment ℝ e.1 e.2 ∧
      D.surf.crossed (D.ct v k y₁ (ς * D.hg k)) e = D.ct v (u k) y₁ (-ς * D.hg (u k)) := by
  have h1 := D.wd_u k
  have h2 := D.wd_pos k
  rw [abs_lt] at h
  have key : ∀ ε : ℝ, (ε = 1 ∨ ε = -1) → 0 < (D.wd k + ε * y₁) / 2 ∧
      (D.wd k + ε * y₁) / 2 < D.wd k := fun ε hε => by
    rcases hε with rfl | rfl <;> constructor <;> linarith
  have h3 := key (sg v.re) (by rcases sg_cases v.re with h | h <;> simp [h.1])
  have h4 : sg v.im * ς = 1 ∨ sg v.im * ς = -1 := by
    rcases sg_cases v.im with h | h <;> rcases hς with rfl | rfl <;> rw [h.1] <;> norm_num
  rcases h4 with h4 | h4
  · refine ⟨D.s k 2, D.s_mem k 2, (D.mem_side k _).2.2.1.2 ⟨?_, h3⟩, ?_⟩
    · show (D.hg k + sg v.im * (ς * D.hg k)) / 2 = _
      rw [← mul_assoc, h4]; ring
    · rw [show D.s k 2 = D.s (D.ct v k y₁ (ς * D.hg k)).piece 2 from rfl, crossed_s]
      refine State.ext (nx_two k) (Complex.ext ?_ ?_) rfl
      · show (D.wd k + sg v.re * y₁) / 2 + 0 = (D.wd (u k) + sg v.re * y₁) / 2
        rw [h1, add_zero]
      · show (D.hg k + sg v.im * (ς * D.hg k)) / 2 + -D.hg k =
          (D.hg (u k) + sg v.im * (-ς * D.hg (u k))) / 2
        linear_combination (D.hg k / 2 + D.hg (u k) / 2) * h4
  · refine ⟨D.s k 0, D.s_mem k 0, (D.mem_side k _).1.2 ⟨?_, h3⟩, ?_⟩
    · show (D.hg k + sg v.im * (ς * D.hg k)) / 2 = _
      rw [← mul_assoc, h4]; ring
    · rw [show D.s k 0 = D.s (D.ct v k y₁ (ς * D.hg k)).piece 0 from rfl, crossed_s]
      refine State.ext rfl (Complex.ext ?_ ?_) rfl
      · show (D.wd k + sg v.re * y₁) / 2 + 0 = (D.wd (u k) + sg v.re * y₁) / 2
        rw [h1, add_zero]
      · show (D.hg k + sg v.im * (ς * D.hg k)) / 2 + D.hg (nx k 0) =
          (D.hg (u k) + sg v.im * (-ς * D.hg (u k))) / 2
        show _ + D.hg (u k) = _
        linear_combination (D.hg k / 2 + D.hg (u k) / 2) * h4

/-- the sides in the coordinates -/
lemma of_mem_side {v : ℂ} {k : Fin 3} {y₁ y₂ : ℝ} {e : ℂ × ℂ} (he : e ∈ D.surf.sides k)
    (h : (D.ct v k y₁ y₂).pos ∈ openSegment ℝ e.1 e.2) :
    (|y₁| = D.wd k ∧ |y₂| < D.hg k) ∨ (|y₂| = D.hg k ∧ |y₁| < D.wd k) := by
  have h1 := D.wd_pos k
  have h2 := D.hg_pos k
  obtain ⟨j, rfl⟩ := D.mem_sides.1 he
  have h3 := D.mem_side k (D.ct v k y₁ y₂).pos
  have e1 : (D.ct v k y₁ y₂).pos.re = (D.wd k + sg v.re * y₁) / 2 := rfl
  have e2 : (D.ct v k y₁ y₂).pos.im = (D.hg k + sg v.im * y₂) / 2 := rfl
  rw [e1, e2] at h3
  have hA : ∀ {w y ε : ℝ}, 0 < w → (ε = 1 ∨ ε = -1) → 0 < (w + ε * y) / 2 →
      (w + ε * y) / 2 < w → |y| < w := fun hw hε h4 h5 => by
    rw [abs_lt]; rcases hε with rfl | rfl <;> constructor <;> linarith
  have hB : ∀ {w y ε : ℝ}, 0 < w → (ε = 1 ∨ ε = -1) → ((w + ε * y) / 2 = 0 ∨
      (w + ε * y) / 2 = w) → |y| = w := fun hw hε h4 => by
    rw [abs_eq hw.le]
    rcases hε with rfl | rfl <;> rcases h4 with h4 | h4
    exacts [Or.inr (by linarith), Or.inl (by linarith), Or.inl (by linarith), Or.inr (by linarith)]
  have s1 : sg v.re = 1 ∨ sg v.re = -1 := by rcases sg_cases v.re with h | h <;> simp [h.1]
  have s2 : sg v.im = 1 ∨ sg v.im = -1 := by rcases sg_cases v.im with h | h <;> simp [h.1]
  fin_cases j
  · obtain ⟨h4, h5, h6⟩ := h3.1.1 h
    exact Or.inr ⟨hB h2 s2 (Or.inl h4), hA h1 s1 h5 h6⟩
  · obtain ⟨h4, h5, h6⟩ := h3.2.1.1 h
    exact Or.inl ⟨hB h1 s1 (Or.inr h4), hA h2 s2 h5 h6⟩
  · obtain ⟨h4, h5, h6⟩ := h3.2.2.1.1 h
    exact Or.inr ⟨hB h2 s2 (Or.inr h4), hA h1 s1 h5 h6⟩
  · obtain ⟨h4, h5, h6⟩ := h3.2.2.2.1 h
    exact Or.inl ⟨hB h1 s1 (Or.inl h4), hA h2 s2 h5 h6⟩

/-! ### The next boundary state -/

variable {D}

section Step

variable {v : ℂ} (hv₁ : v.re ≠ 0) (hv₂ : v.im ≠ 0) {k : Fin 3} {y₁ y₂ : ℝ}
  (h1 : -D.wd k ≤ y₁) (h1' : y₁ < D.wd k) (h2 : -D.hg k ≤ y₂) (h2' : y₂ < D.hg k)
include hv₁ hv₂ h1 h1' h2 h2'

omit h1' h2' in
/-- the time to the boundary -/
lemma hitTime_ct {T : ℝ} (hT : 0 < T) (h3 : y₁ + 2 * |v.re| * T ≤ D.wd k)
    (h4 : y₂ + 2 * |v.im| * T ≤ D.hg k)
    (h5 : y₁ + 2 * |v.re| * T = D.wd k ∨ y₂ + 2 * |v.im| * T = D.hg k) :
    D.surf.hitTime (D.ct v k y₁ y₂) = T := by
  have a1 := abs_pos.2 hv₁
  have a2 := abs_pos.2 hv₂
  refine hitTime_eq_of D.isTranslationSurface.wellFormed _ (fun h => hv₁ ?_) hT
    (fun t ht ht' => ?_) ?_
  · have h : v = 0 := h
    rw [h]; rfl
  · have := (D.mem_piece v k (y₁ + 2 * |v.re| * t) (y₂ + 2 * |v.im| * t)).2 (by
      have e1 : 0 < 2 * |v.re| * t := by positivity
      have e2 : 0 < 2 * |v.im| * t := by positivity
      have e3 : 2 * |v.re| * t < 2 * |v.re| * T := by gcongr
      have e4 : 2 * |v.im| * t < 2 * |v.im| * T := by gcongr
      rw [abs_lt, abs_lt]
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith)
    rw [← ct_fwd] at this
    exact this
  · intro hmem
    have := (D.mem_piece v k (y₁ + 2 * |v.re| * T) (y₂ + 2 * |v.im| * T)).1 (by
      rw [← ct_fwd]; exact hmem)
    rw [abs_lt, abs_lt] at this
    rcases h5 with h5 | h5
    · linarith [this.1.2]
    · linarith [this.2.2]

omit h2' in
/-- the trajectory reaches a vertical side -/
theorem step_H (h : |v.re| * y₂ - |v.im| * y₁ < |v.re| * D.hg k - |v.im| * D.wd k) :
    D.surf.step (D.ct v k y₁ y₂) =
      some (D.ct v (r k) (-D.wd (r k)) (y₂ + |v.im| * (D.wd k - y₁) / |v.re|)) := by
  have a1 := abs_pos.2 hv₁
  have a2 := abs_pos.2 hv₂
  have hT : 0 < (D.wd k - y₁) / (2 * |v.re|) := div_pos (by linarith) (by positivity)
  have e1 : y₁ + 2 * |v.re| * ((D.wd k - y₁) / (2 * |v.re|)) = D.wd k := by field_simp; ring
  have e2 : y₂ + 2 * |v.im| * ((D.wd k - y₁) / (2 * |v.re|)) =
      y₂ + |v.im| * (D.wd k - y₁) / |v.re| := by field_simp
  have e3 : y₂ + |v.im| * (D.wd k - y₁) / |v.re| < D.hg k := by
    rw [← lt_sub_iff_add_lt', div_lt_iff₀ a1]; linarith
  have e4 : 0 < |v.im| * (D.wd k - y₁) / |v.re| := div_pos (mul_pos a2 (by linarith)) a1
  have hH := hitTime_ct hv₁ hv₂ h1 h2 hT e1.le (by rw [e2]; exact e3.le) (Or.inl e1)
  obtain ⟨e, h3, h4, h5⟩ := D.cross_H (v := v) (k := k) (ς := 1)
    (y₂ := y₂ + |v.im| * (D.wd k - y₁) / |v.re|) (Or.inl rfl)
    (by rw [abs_lt]; constructor <;> linarith)
  have h6 : (D.ct v k y₁ y₂).fwd (D.surf.hitTime (D.ct v k y₁ y₂)) =
      D.ct v k (1 * D.wd k) (y₂ + |v.im| * (D.wd k - y₁) / |v.re|) := by
    rw [hH, ct_fwd, e1, e2, one_mul]
  rw [step_crossed D.isTranslationSurface.wellFormed (fun m hm => absurd hm
    (Finset.notMem_empty _)) h6 h3 h4, h5, neg_one_mul]

omit h1' in
/-- the trajectory reaches a horizontal side -/
theorem step_V (h : |v.re| * D.hg k - |v.im| * D.wd k < |v.re| * y₂ - |v.im| * y₁) :
    D.surf.step (D.ct v k y₁ y₂) =
      some (D.ct v (u k) (y₁ + |v.re| * (D.hg k - y₂) / |v.im|) (-D.hg (u k))) := by
  have a1 := abs_pos.2 hv₁
  have a2 := abs_pos.2 hv₂
  have hT : 0 < (D.hg k - y₂) / (2 * |v.im|) := div_pos (by linarith) (by positivity)
  have e1 : y₂ + 2 * |v.im| * ((D.hg k - y₂) / (2 * |v.im|)) = D.hg k := by field_simp; ring
  have e2 : y₁ + 2 * |v.re| * ((D.hg k - y₂) / (2 * |v.im|)) =
      y₁ + |v.re| * (D.hg k - y₂) / |v.im| := by field_simp
  have e3 : y₁ + |v.re| * (D.hg k - y₂) / |v.im| < D.wd k := by
    rw [← lt_sub_iff_add_lt', div_lt_iff₀ a2]; linarith
  have e4 : 0 < |v.re| * (D.hg k - y₂) / |v.im| := div_pos (mul_pos a1 (by linarith)) a2
  have hH := hitTime_ct hv₁ hv₂ h1 h2 hT (by rw [e2]; exact e3.le) e1.le (Or.inr e1)
  obtain ⟨e, h3, h4, h5⟩ := D.cross_V (v := v) (k := k) (ς := 1)
    (y₁ := y₁ + |v.re| * (D.hg k - y₂) / |v.im|) (Or.inl rfl)
    (by rw [abs_lt]; constructor <;> linarith)
  have h6 : (D.ct v k y₁ y₂).fwd (D.surf.hitTime (D.ct v k y₁ y₂)) =
      D.ct v k (y₁ + |v.re| * (D.hg k - y₂) / |v.im|) (1 * D.hg k) := by
    rw [hH, ct_fwd, e1, e2, one_mul]
  rw [step_crossed D.isTranslationSurface.wellFormed (fun m hm => absurd hm
    (Finset.notMem_empty _)) h6 h3 h4, h5, neg_one_mul]

omit h2' in
/-- the trajectory reaches a corner -/
theorem step_corner (h : |v.re| * y₂ - |v.im| * y₁ = |v.re| * D.hg k - |v.im| * D.wd k) :
    D.surf.step (D.ct v k y₁ y₂) = none := by
  have a1 := abs_pos.2 hv₁
  have a2 := abs_pos.2 hv₂
  have hT : 0 < (D.wd k - y₁) / (2 * |v.re|) := div_pos (by linarith) (by positivity)
  have e1 : y₁ + 2 * |v.re| * ((D.wd k - y₁) / (2 * |v.re|)) = D.wd k := by field_simp; ring
  have e2 : y₂ + 2 * |v.im| * ((D.wd k - y₁) / (2 * |v.re|)) = D.hg k := by
    field_simp; linarith
  have hH := hitTime_ct hv₁ hv₂ h1 h2 hT e1.le e2.le (Or.inl e1)
  refine step_eq_none fun ⟨_, e, h3, h4⟩ => ?_
  have h6 : (D.ct v k y₁ y₂).fwd (D.surf.hitTime (D.ct v k y₁ y₂)) =
      D.ct v k (D.wd k) (D.hg k) := by
    rw [hH, ct_fwd, e1, e2]
  have h7 : (D.ct v k (D.wd k) (D.hg k)).pos ∈ openSegment ℝ e.1 e.2 := by rw [← h6]; exact h4
  rcases D.of_mem_side h3 h7 with h8 | h8
  · exact absurd h8.2 (by rw [abs_of_pos (D.hg_pos k)]; exact lt_irrefl _)
  · exact absurd h8.2 (by rw [abs_of_pos (D.wd_pos k)]; exact lt_irrefl _)

end Step

end Dims
end PolySystem
end RationalBilliards
