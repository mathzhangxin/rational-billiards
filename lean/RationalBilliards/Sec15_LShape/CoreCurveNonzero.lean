/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec15_LShape.CohomologyClasses

/-!
# The core curve of a cylinder is not zero in `H₁(Z; 𝔽_p)`

"The curve `γ` is simple and has nonzero period, hence is nonseparating. A closed curve crossing it
once shows that its class is nonzero in `H_1(Z;𝔽_p)`" (tex 6131–6134). Proved here for polygonal
surfaces with convex pieces, in the equivalent form that some closed cochain is not zero on `γ`
(`exists_closed_hol_ne`).

The proof is the discrete form of "nonzero period, hence nonseparating".  If all closed cochains
vanish on `γ`, the crossing numbers of `γ` with the sides are the differences of a function `α` on
the vertices (`Cells.exists_potential`).  `α` extends to a function `G` on the surface cut along `γ`
(`val`), which has one value `R` on the right side of `γ` and `R - 1` on the left.  The boundary of
`{G = R}` is `γ`, and the integral of `dz` over a boundary is zero, but the period of `γ` is not.
-/

open Set Module

namespace RationalBilliards
namespace PolySystem

variable {ι : Type*} {S : PolySystem ι}

/-! ### Heights -/

/-- (D) the height of a point over the direction `v` -/
noncomputable def ht (v z : ℂ) : ℝ := (z / v).im

lemma ht_add (v z w : ℂ) : ht v (z + w) = ht v z + ht v w := by
  unfold ht; rw [add_div, Complex.add_im]

lemma ht_sub (v z w : ℂ) : ht v (z - w) = ht v z - ht v w := by
  unfold ht; rw [sub_div, Complex.sub_im]

lemma ht_smul (v z : ℂ) (t : ℝ) : ht v (t • z) = t * ht v z := im_smul_div t z v

lemma ht_self {v : ℂ} (hv : v ≠ 0) : ht v v = 0 := by unfold ht; rw [div_self hv]; rfl

/-- a direction and its inverse turn in opposite ways -/
lemma ht_pos_iff {v d : ℂ} (hv : v ≠ 0) (hd : d ≠ 0) : 0 < ht v d ↔ (v / d).im < 0 := by
  have h1 : d / v = (v / d)⁻¹ := (inv_div v d).symm
  have h2 : 0 < Complex.normSq (v / d) := Complex.normSq_pos.2 (div_ne_zero hv hd)
  unfold ht
  rw [h1, Complex.inv_im, div_pos_iff_of_pos_right h2, neg_pos]

/-- the height is monotone along a segment -/
lemma ht_openSegment {v a b z : ℂ} (h : ht v a < ht v b) (hz : z ∈ openSegment ℝ a b) :
    ht v a < ht v z ∧ ht v z < ht v b := by
  obtain ⟨s, t, hs, ht', hst, rfl⟩ := hz
  obtain rfl : s = 1 - t := by linarith
  rw [ht_add, ht_smul, ht_smul]
  constructor <;> nlinarith [mul_pos ht' (sub_pos.2 h), mul_pos hs (sub_pos.2 h)]

/-- a height between the heights of two points of a segment is the height of a point of it -/
lemma exists_ht_eq {v a b z z' : ℂ} (hz : z ∈ segment ℝ a b) (hz' : z' ∈ segment ℝ a b) {c : ℝ}
    (h1 : ht v z ≤ c) (h2 : c ≤ ht v z') : ∃ w ∈ segment ℝ a b, ht v w = c := by
  rcases eq_or_lt_of_le (h1.trans h2) with h3 | h3
  · exact ⟨z, hz, le_antisymm h1 (h3 ▸ h2)⟩
  · have h4 : 0 < ht v z' - ht v z := sub_pos.2 h3
    refine ⟨(1 - (c - ht v z) / (ht v z' - ht v z)) • z +
      ((c - ht v z) / (ht v z' - ht v z)) • z', ?_, ?_⟩
    · refine (convex_segment a b) hz hz' ?_ (div_nonneg (sub_nonneg.2 h1) h4.le) (by ring)
      rw [sub_nonneg, div_le_one h4]; linarith
    · rw [ht_add, ht_smul, ht_smul]; field_simp; ring

/-- **a chord of a convex piece meets the boundary only at its ends** -/
lemma chord_ends (hW : S.WellFormed) (hC : ∀ i, Convex ℝ (S.piece i)) {γ : State ι}
    (hv : γ.vel ≠ 0) (hT : 0 < S.hitTime γ) (hP : γ.pos ∈ frontier (S.piece γ.piece)) {w : ℂ}
    (hw : w ∈ frontier (S.piece γ.piece)) (h : ht γ.vel w = ht γ.vel γ.pos) :
    w = γ.pos ∨ w = S.hitPoint γ := by
  have hO := hW.isOpen γ.piece
  have hQ := hitPoint_mem_frontier hW γ hv hT
  rw [hO.frontier_eq] at hP hw hQ
  obtain ⟨t, ht'⟩ : ∃ t : ℝ, w = γ.pos + t • γ.vel := by
    refine ⟨((w - γ.pos) / γ.vel).re, ?_⟩
    have h1 : ((w - γ.pos) / γ.vel).im = 0 := by
      have := ht_sub γ.vel w γ.pos
      rw [h, sub_self] at this; exact this
    have h2 : (((w - γ.pos) / γ.vel).re : ℂ) = (w - γ.pos) / γ.vel :=
      Complex.ext (Complex.ofReal_re _) (by rw [Complex.ofReal_im, h1])
    rw [Complex.real_smul, h2, div_mul_cancel₀ _ hv]; ring
  -- a point of the line between a point of the piece and a point of the closure is in the piece
  have key : ∀ s r u : ℝ, γ.pos + s • γ.vel ∈ S.piece γ.piece →
      γ.pos + r • γ.vel ∈ closure (S.piece γ.piece) → 0 < (u - s) * (r - u) →
      γ.pos + u • γ.vel ∈ S.piece γ.piece := by
    intro s r u hs hr hu
    have hrs : r ≠ s := by rintro rfl; nlinarith [sq_nonneg (u - r)]
    have h0 : r - s ≠ 0 := sub_ne_zero.2 hrs
    have h1 : 0 < (u - s) / (r - s) ∧ 0 < (r - u) / (r - s) := by
      rcases mul_pos_iff.1 hu with ⟨h2, h3⟩ | ⟨h2, h3⟩
      · have : 0 < r - s := by linarith
        exact ⟨div_pos h2 this, div_pos h3 this⟩
      · have : r - s < 0 := by linarith
        exact ⟨div_pos_of_neg_of_neg h2 this, div_pos_of_neg_of_neg h3 this⟩
    have h2 := (hC γ.piece).openSegment_interior_closure_subset_interior
      (by rwa [hO.interior_eq]) hr
      (show γ.pos + u • γ.vel ∈ openSegment ℝ (γ.pos + s • γ.vel) (γ.pos + r • γ.vel) from
        ⟨(r - u) / (r - s), (u - s) / (r - s), h1.2, h1.1, by field_simp; ring, by
          simp only [Complex.real_smul]
          have h3 : ((r : ℂ) - s) ≠ 0 := by exact_mod_cast h0
          push_cast
          field_simp
          ring⟩)
    rwa [hO.interior_eq] at h2
  have hmid : γ.pos + (S.hitTime γ / 2) • γ.vel ∈ S.piece γ.piece :=
    mem_piece_of_lt_hitTime γ (half_pos hT) (half_lt_self hT)
  rcases lt_trichotomy t 0 with h1 | h1 | h1
  · exact absurd (by simpa using key _ t 0 hmid (ht' ▸ hw.1) (by nlinarith)) hP.2
  · left; rw [ht', h1, zero_smul, add_zero]
  · rcases lt_trichotomy t (S.hitTime γ) with h2 | h2 | h2
    · exact absurd (ht' ▸ mem_piece_of_lt_hitTime γ h1 h2) hw.2
    · right; rw [ht', h2]; rfl
    · exact absurd (key _ t (S.hitTime γ) hmid (ht' ▸ hw.1) (by nlinarith)) hQ.2

/-! ### The closed trajectory -/

variable (S) in
/-- (D) a closed trajectory in the direction `v`: entry states `b k`, exit sides `L k`, period
`n` -/
structure Loop (n : ℕ) where
  /-- the direction -/
  v : ℂ
  /-- the entry states -/
  b : ℕ → State ι
  /-- the exit sides -/
  L : ℕ → S.Side
  piece : ∀ k, (b k).piece = (L k).1
  leg : ∀ k, ∃ e, S.IsLeg (b k) e (L k).2.1
  next : ∀ k, b (k + 1) = S.cross (b k) (L k).2.1
  vel : ∀ k, (b k).vel = v
  pos : 0 < n
  per : b n = b 0
  perL : L n = L 0
  inj : ∀ k < n, ∀ l < n, b (k + 1) = b (l + 1) → k = l

/-- two finite counts that agree modulo `p` -/
lemma card_le_one_of_count {p : ℕ} [Fact p.Prime] {T : Finset ℕ} {h : ℕ → ℝ}
    (hinj : ∀ k ∈ T, ∀ l ∈ T, h k = h l → k = l)
    (hc : ∀ k ∈ T, ∀ l ∈ T, ((T.filter fun j => h j < h k).card : ZMod p) =
      (T.filter fun j => h j < h l).card) : T.card ≤ 1 := by
  by_contra hT
  have h1 : T.Nonempty := Finset.card_pos.1 (by omega)
  obtain ⟨m, hm, hmin⟩ := T.exists_min_image h h1
  have h2 : (T.erase m).Nonempty := Finset.card_pos.1 (by rw [Finset.card_erase_of_mem hm]; omega)
  obtain ⟨m', hm', hmin'⟩ := (T.erase m).exists_min_image h h2
  obtain ⟨hne, hm'T⟩ := Finset.mem_erase.1 hm'
  have e1 : (T.filter fun j => h j < h m) = ∅ :=
    Finset.filter_eq_empty_iff.2 fun j hj => not_lt.2 (hmin j hj)
  have e2 : (T.filter fun j => h j < h m') = {m} := by
    ext j
    rw [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨hj, hlt⟩
      by_contra hjm
      exact hlt.not_ge (hmin' j (Finset.mem_erase.2 ⟨hjm, hj⟩))
    · rintro rfl
      exact ⟨hm, lt_of_le_of_ne (hmin m' hm'T) fun h3 => hne (hinj _ hm'T _ hm h3.symm)⟩
  have h3 := hc m hm m' hm'T
  rw [e1, e2, Finset.card_empty, Finset.card_singleton, Nat.cast_zero, Nat.cast_one] at h3
  exact zero_ne_one h3

/-- a sum over one period -/
lemma sum_shift {M : Type*} [AddCommMonoid M] {n : ℕ} (F : ℕ → M) (h : F n = F 0) :
    ∑ k ∈ Finset.range n, F (k + 1) = ∑ k ∈ Finset.range n, F k := by
  have h1 := Finset.sum_range_succ F n
  have h2 := Finset.sum_range_succ' F n
  rw [h1, h] at h2
  cases n with
  | zero => simp
  | succ n =>
    rw [Finset.sum_range_succ, h, Finset.sum_range_succ' F n]

namespace Loop

variable {n : ℕ} (γ : S.Loop n) (hS : S.IsTranslationSurface)

/-- (D) the exit point -/
noncomputable def Q (k : ℕ) : ℂ := S.hitPoint (γ.b k)

/-- (D) the height of the `k`-th chord -/
noncomputable def h (k : ℕ) : ℝ := ht γ.v (γ.b k).pos

/-- (D) the shift of a side -/
def sh (s : S.Side) : ℂ := S.shift s.1 s.2.1

include hS in
lemma sh_glueSide (s : S.Side) : sh (glueSide hS s) = -sh s := hS.shift_glued s.1 _ s.2.2

lemma v_ne : γ.v ≠ 0 := by
  obtain ⟨e, he⟩ := γ.leg 0
  rw [← γ.vel 0]; exact he.entry.vel_ne_zero

lemma pos_succ (k : ℕ) : (γ.b (k + 1)).pos = γ.Q k + sh (γ.L k) := by
  rw [γ.next k]
  show S.hitPoint (γ.b k) + S.shift (γ.b k).piece (γ.L k).2.1 = _
  rw [γ.piece k]; rfl

lemma ht_Q (k : ℕ) : ht γ.v (γ.Q k) = γ.h k := by
  unfold Q h
  rw [hitPoint_eq, ht_add, ht_smul, γ.vel k, ht_self γ.v_ne, mul_zero, add_zero]

lemma h_succ (k : ℕ) : γ.h (k + 1) = γ.h k + ht γ.v (sh (γ.L k)) := by
  show ht γ.v (γ.b (k + 1)).pos = _
  rw [pos_succ, ht_add, ht_Q]

lemma Q_mem (k : ℕ) : γ.Q k ∈ openSegment ℝ (γ.L k).2.1.1 (γ.L k).2.1.2 :=
  let ⟨_, h⟩ := γ.leg k; h.hit

include hS in
lemma up (k : ℕ) : ht γ.v (γ.L k).2.1.1 < ht γ.v (γ.L k).2.1.2 := by
  obtain ⟨e, he⟩ := γ.leg k
  have h1 := he.exit_im_neg hS
  rw [γ.vel k] at h1
  have h2 := (ht_pos_iff γ.v_ne (sub_ne_zero.2 (hS.wellFormed.side_ne _ _ (γ.L k).2.2).symm)).2 h1
  rw [ht_sub] at h2; linarith

lemma ends_glue (s : S.Side) : (glueSide hS s).2.1.1 = s.2.1.2 + sh s ∧
    (glueSide hS s).2.1.2 = s.2.1.1 + sh s := ⟨rfl, rfl⟩

/-- an exit side and an entry side are not the same -/
lemma not_both {k l : ℕ} {s : S.Side} (h1 : γ.L k = s) (h2 : glueSide hS (γ.L l) = s) : False := by
  have h3 := γ.up hS k
  have h4 := γ.up hS l
  rw [h1] at h3
  rw [← h2, (ends_glue hS _).1, (ends_glue hS _).2, ht_add, ht_add] at h3
  linarith

lemma pos_mem (k : ℕ) : (γ.b (k + 1)).pos ∈
    openSegment ℝ (glueSide hS (γ.L k)).2.1.1 (glueSide hS (γ.L k)).2.1.2 := by
  rw [γ.pos_succ k]
  exact mem_openSegment_glue (S := S) (i := (γ.L k).1) (γ.Q_mem k)

lemma piece_succ (k : ℕ) : (γ.L (k + 1)).1 = (glueSide hS (γ.L k)).1 := by
  rw [← γ.piece (k + 1), γ.next k]
  show S.next (γ.b k).piece (γ.L k).2.1 = _
  rw [γ.piece k]; rfl

variable (p : ℕ)

open Classical in
/-- (D) indicator -/
noncomputable def I (P : Prop) : ZMod p := if P then 1 else 0

variable {p}

lemma I_true {P : Prop} (h : P) : I p P = 1 := by unfold I; simp [h]
lemma I_false {P : Prop} (h : ¬ P) : I p P = 0 := by unfold I; simp [h]

variable (p) in
/-- (D) the number of chords of the piece `i` below the height `y`, modulo `p` -/
noncomputable def N (i : ι) (y : ℝ) : ZMod p :=
  ∑ k ∈ Finset.range n, I p ((γ.L k).1 = i ∧ γ.h k < y)

variable (p) in
/-- (D) the number of crossings of the side `s` below the height of `z`, modulo `p` -/
noncomputable def M (s : S.Side) (z : ℂ) : ZMod p :=
  ∑ k ∈ Finset.range n, I p (γ.L k = s ∧ γ.h k < ht γ.v z) +
    ∑ k ∈ Finset.range n, I p (glueSide hS (γ.L k) = s ∧ γ.h (k + 1) < ht γ.v z)

lemma h_per : γ.h n = γ.h 0 := by unfold h; rw [γ.per]

/-- **along a side the number of chords below changes with the crossings of the side** -/
lemma N_sub (hC : ∀ i, Convex ℝ (S.piece i)) {s : S.Side} {z z' : ℂ}
    (hz : z ∈ segment ℝ s.2.1.1 s.2.1.2) (hz' : z' ∈ segment ℝ s.2.1.1 s.2.1.2) :
    γ.N p s.1 (ht γ.v z) - γ.N p s.1 (ht γ.v z') = γ.M hS p s z - γ.M hS p s z' := by
  have e1 : ∀ y, γ.N p s.1 y =
      ∑ k ∈ Finset.range n, I p ((γ.L (k + 1)).1 = s.1 ∧ γ.h (k + 1) < y) := fun y =>
    (sum_shift (fun k => I p ((γ.L k).1 = s.1 ∧ γ.h k < y)) (by rw [γ.perL, γ.h_per])).symm
  have e2 : ∀ y, ∑ k ∈ Finset.range n, I p (γ.L k = s ∧ γ.h k < y) =
      ∑ k ∈ Finset.range n, I p (γ.L (k + 1) = s ∧ γ.h (k + 1) < y) := fun y =>
    (sum_shift (fun k => I p (γ.L k = s ∧ γ.h k < y)) (by rw [γ.perL, γ.h_per])).symm
  unfold M
  rw [e1, e1, e2, e2, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases hq : γ.h (k + 1) < ht γ.v z ↔ γ.h (k + 1) < ht γ.v z'
  · rw [propext hq, sub_self, sub_self]
  by_cases hpc : (γ.L (k + 1)).1 = s.1
  swap
  · have h1 : γ.L (k + 1) ≠ s := fun h => hpc (by rw [h])
    have h2 : glueSide hS (γ.L k) ≠ s := fun h => hpc (by rw [γ.piece_succ hS, h])
    have h0 : I p False = 0 := I_false id
    simp only [hpc, h1, h2, false_and, h0, add_zero]
  -- a point of the side at the height of the chord
  obtain ⟨w, hw, hwh⟩ : ∃ w ∈ segment ℝ s.2.1.1 s.2.1.2, ht γ.v w = γ.h (k + 1) := by
    rcases lt_or_ge (γ.h (k + 1)) (ht γ.v z) with h1 | h1
    · have h2 : ¬ γ.h (k + 1) < ht γ.v z' := fun h => hq ⟨fun _ => h, fun _ => h1⟩
      exact exists_ht_eq hz' hz (not_lt.1 h2) h1.le
    · have h2 : γ.h (k + 1) < ht γ.v z' := by
        by_contra h; exact hq ⟨fun h' => absurd h' h1.not_gt, fun h' => absurd h' h⟩
      exact exists_ht_eq hz hz' h1 h2.le
  have hfr : ∀ (t : S.Side) {u : ℂ}, u ∈ segment ℝ t.2.1.1 t.2.1.2 →
      t.1 = (γ.b (k + 1)).piece → u ∈ frontier (S.piece (γ.b (k + 1)).piece) := by
    intro t u hu ht1
    rw [← ht1, hS.wellFormed.frontier_eq]
    exact mem_iUnion₂.2 ⟨t.2.1, t.2.2, hu⟩
  have hpk := γ.piece (k + 1)
  obtain ⟨e, he⟩ := γ.leg (k + 1)
  have hP := γ.pos_mem hS k
  have h3 := chord_ends hS.wellFormed hC he.entry.vel_ne_zero (he.entry.hitTime_pos hS)
    (hfr _ (openSegment_subset_segment ℝ _ _ hP) (by rw [hpk, γ.piece_succ hS]))
    (hfr s hw (by rw [hpk, hpc])) (by rw [γ.vel]; exact hwh)
  -- the side is determined by a point of its open part
  have huniq : ∀ (t : S.Side), t.1 = s.1 → w ∈ openSegment ℝ t.2.1.1 t.2.1.2 → t = s := by
    rintro ⟨i, e, he⟩ h1 h2
    obtain ⟨j, e', he'⟩ := s
    obtain rfl : i = j := h1
    refine Side.ext' rfl ?_
    by_contra hne
    exact Set.disjoint_left.1 (hS.wellFormed.sides_disjoint i e he e' he' hne) h2 hw
  rcases h3 with h3 | h3
  · have h4 : glueSide hS (γ.L k) = s :=
      huniq _ (by rw [← γ.piece_succ hS, hpc]) (by rw [h3]; exact hP)
    have h5 : γ.L (k + 1) ≠ s := fun h => γ.not_both hS h h4
    rw [I_false (P := γ.L (k + 1) = s ∧ _) fun h => h5 h.1,
      I_false (P := γ.L (k + 1) = s ∧ _) fun h => h5 h.1]
    simp only [hpc, h4, true_and, zero_add]
  · have h4 : γ.L (k + 1) = s := huniq _ hpc (by rw [h3]; exact γ.Q_mem (k + 1))
    have h5 : glueSide hS (γ.L k) ≠ s := fun h => γ.not_both hS h4 h
    rw [I_false (P := glueSide hS (γ.L k) = s ∧ _) fun h => h5 h.1,
      I_false (P := glueSide hS (γ.L k) = s ∧ _) fun h => h5 h.1]
    simp only [h4, true_and, add_zero]

/-! ### The function `G` -/

variable (p) in
/-- (D) the number of exits through `s`, modulo `p` -/
noncomputable def cnt (s : S.Side) : ZMod p := ∑ k ∈ Finset.range n, I p (γ.L k = s)

lemma glueSide_glueSide (s : S.Side) : glueSide hS (glueSide hS s) = s :=
  Side.ext' (hS.next_next s.1 _ s.2.2) (by
    show S.glue (S.next s.1 s.2.1) (S.glue s.1 s.2.1) = s.2.1
    have h1 : S.shift (S.next s.1 s.2.1) (S.glue s.1 s.2.1) = -S.shift s.1 s.2.1 :=
      hS.shift_glued s.1 _ s.2.2
    unfold glue at h1 ⊢
    rw [h1]
    ext1 <;> simp)

lemma glueSide_eq_iff {s t : S.Side} : glueSide hS s = t ↔ s = glueSide hS t :=
  ⟨fun h => by rw [← h, glueSide_glueSide], fun h => by rw [h, glueSide_glueSide]⟩

include hS in
lemma h_between (k : ℕ) : ht γ.v (γ.L k).2.1.1 < γ.h k ∧ γ.h k < ht γ.v (γ.L k).2.1.2 := by
  rw [← ht_Q]; exact ht_openSegment (γ.up hS k) (γ.Q_mem k)

lemma h_between' (k : ℕ) : ht γ.v (glueSide hS (γ.L k)).2.1.2 < γ.h (k + 1) ∧
    γ.h (k + 1) < ht γ.v (glueSide hS (γ.L k)).2.1.1 := by
  have h1 := γ.h_between hS k
  rw [(ends_glue hS _).1, (ends_glue hS _).2, ht_add, ht_add, h_succ]
  constructor <;> linarith [h1.1, h1.2]

/-- the change along a whole side is the number of crossings -/
lemma M_ends (s : S.Side) :
    γ.M hS p s s.2.1.2 - γ.M hS p s s.2.1.1 = γ.cnt p s - γ.cnt p (glueSide hS s) := by
  unfold M cnt
  rw [add_sub_add_comm, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, sub_eq_add_neg,
    ← Finset.sum_neg_distrib]
  congr 1
  · refine Finset.sum_congr rfl fun k _ => ?_
    by_cases h1 : γ.L k = s
    · have h2 := γ.h_between hS k
      rw [h1] at h2
      rw [I_true ⟨h1, h2.2⟩, I_false fun h => h.2.not_gt h2.1, I_true h1, sub_zero]
    · rw [I_false fun h => h1 h.1, I_false fun h => h1 h.1, I_false h1, sub_zero]
  · refine Finset.sum_congr rfl fun k _ => ?_
    by_cases h1 : glueSide hS (γ.L k) = s
    · have h2 := γ.h_between' hS k
      rw [h1] at h2
      rw [I_true (P := _ ∧ γ.h (k + 1) < ht γ.v s.2.1.1) ⟨h1, h2.2⟩,
        I_false fun h => h.2.not_gt h2.1, I_true ((glueSide_eq_iff hS).1 h1), zero_sub]
    · have h3 : γ.L k ≠ glueSide hS s := fun h => h1 ((glueSide_eq_iff hS).2 h)
      rw [I_false fun h => h1 h.1, I_false fun h => h1 h.1, I_false h3, sub_zero, neg_zero]

/-- the count is the same on the two sides of a gluing -/
lemma M_glue (s : S.Side) (z : ℂ) :
    γ.M hS p (glueSide hS s) (z + sh s) = γ.M hS p s z := by
  unfold M
  rw [add_comm]
  congr 1
  · refine Finset.sum_congr rfl fun k _ => ?_
    by_cases h1 : γ.L k = s
    · have h2 : γ.h (k + 1) < ht γ.v (z + sh s) ↔ γ.h k < ht γ.v z := by
        rw [h_succ, ht_add, h1]; constructor <;> intro h <;> linarith
      simp only [h1, h2]
    · have h3 : glueSide hS (γ.L k) ≠ glueSide hS s := fun h => h1 (by
        rw [← glueSide_glueSide hS (γ.L k), h, glueSide_glueSide])
      rw [I_false fun h => h3 h.1, I_false fun h => h1 h.1]
  · refine Finset.sum_congr rfl fun k _ => ?_
    by_cases h1 : γ.L k = glueSide hS s
    · have h2 : γ.h k < ht γ.v (z + sh s) ↔ γ.h (k + 1) < ht γ.v z := by
        rw [h_succ, ht_add, h1, sh_glueSide hS]
        have : ht γ.v (-sh s) = -ht γ.v (sh s) := by
          have := ht_smul γ.v (sh s) (-1); simpa using this
        rw [this]; constructor <;> intro h <;> linarith
      rw [h1, glueSide_glueSide]
      simp only [h2, true_and]
    · have h3 : glueSide hS (γ.L k) ≠ s := fun h => h1 ((glueSide_eq_iff hS).1 h)
      rw [I_false fun h => h1 h.1, I_false fun h => h3 h.1]

section Val

variable (hP : S.IsPolygonal) (hL : S.IsLinked) (hC : ∀ i, Convex ℝ (S.piece i))
  {α : S.Vertex → ZMod p}
  (hα : ∀ s, γ.cnt p s - γ.cnt p (glueSide hS s) =
    α ((cells hS hP hL).start s) - α ((cells hS hP hL).start (glueSide hS s)))

variable (α) in
/-- (D) the constant of a piece -/
noncomputable def A (s : S.Side) : ZMod p :=
  α ((cells hS hP hL).start s) + γ.N p s.1 (ht γ.v s.2.1.1)

lemma rot_fst (s : S.Side) : ((cells hS hP hL).rot s).1 = s.1 := rfl

lemma rot_ends (s : S.Side) : ((cells hS hP hL).rot s).2.1.1 = s.2.1.2 :=
  (hP s.1).2.choose_spec.1 s.2

include hC hα in
lemma A_rot (s : S.Side) :
    γ.A hS hP hL α ((cells hS hP hL).rot s) = γ.A hS hP hL α s := by
  unfold A
  rw [rot_ends, (cells hS hP hL).start_rot, rot_fst]
  have h1 := γ.N_sub (p := p) hS hC (s := s) (right_mem_segment ℝ _ _) (left_mem_segment ℝ _ _)
  rw [M_ends, hα] at h1
  show α ((cells hS hP hL).start (glueSide hS s)) + _ = _
  linear_combination h1

include hC hα in
lemma A_const {s s' : S.Side} (h : s.1 = s'.1) :
    γ.A hS hP hL α s = γ.A hS hP hL α s' := by
  obtain ⟨i, e⟩ := s
  obtain ⟨j, e'⟩ := s'
  obtain rfl : i = j := h
  obtain ⟨k, rfl⟩ := (hP i).2.choose_spec.2 e e'
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [ih, ← γ.A_rot hS hP hL hC hα, pow_succ', Equiv.Perm.mul_apply]
    rfl

variable (α) in
/-- (D) **the function `G`** on the surface cut along `γ` -/
noncomputable def val (s : S.Side) (z : ℂ) : ZMod p := γ.A hS hP hL α s - γ.N p s.1 (ht γ.v z)

include hC hα in
lemma val_congr {s s' : S.Side} (h : s.1 = s'.1) {z z' : ℂ} (hz : ht γ.v z = ht γ.v z') :
    γ.val hS hP hL α s z = γ.val hS hP hL α s' z' := by
  unfold val; rw [γ.A_const hS hP hL hC hα h, h, hz]

include hC in
lemma val_eq {s : S.Side} {z : ℂ} (hz : z ∈ segment ℝ s.2.1.1 s.2.1.2) :
    γ.val hS hP hL α s z =
      α ((cells hS hP hL).start s) - (γ.M hS p s z - γ.M hS p s s.2.1.1) := by
  rw [← γ.N_sub hS hC hz (left_mem_segment ℝ _ _)]
  unfold val A; ring

include hC hα in
/-- `G` is the same on the two sides of a gluing -/
lemma val_glue {s : S.Side} {z : ℂ} (hz : z ∈ segment ℝ s.2.1.1 s.2.1.2) :
    γ.val hS hP hL α (glueSide hS s) (z + sh s) = γ.val hS hP hL α s z := by
  have h1 : z + sh s ∈ segment ℝ (glueSide hS s).2.1.1 (glueSide hS s).2.1.2 := by
    rw [(ends_glue hS s).1, (ends_glue hS s).2, segment_symm, add_comm z, add_comm s.2.1.1,
      add_comm s.2.1.2]
    exact (mem_segment_translate ℝ _).2 hz
  rw [γ.val_eq hS hP hL hC h1, γ.val_eq hS hP hL hC hz, M_glue, (ends_glue hS s).1, M_glue]
  have h2 := γ.M_ends (p := p) hS s
  rw [hα] at h2
  linear_combination h2

include hC hα in
/-- **`G` is constant along the right side of `γ`** -/
lemma val_Q (k : ℕ) : γ.val hS hP hL α (γ.L k) (γ.Q k) = γ.val hS hP hL α (γ.L 0) (γ.Q 0) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [← ih, ← γ.val_glue hS hP hL hC hα (openSegment_subset_segment ℝ _ _ (γ.Q_mem k))]
    refine γ.val_congr hS hP hL hC hα (γ.piece_succ hS k) ?_
    rw [ht_Q, ← pos_succ]; rfl

/-! ### Each side is crossed at most once -/

/-- two points of one height on a side that crosses the direction are equal -/
lemma eq_of_ht_eq {v a b z w : ℂ} (h : ht v a < ht v b) (hz : z ∈ segment ℝ a b)
    (hw : w ∈ segment ℝ a b) (hzw : ht v z = ht v w) : z = w := by
  obtain ⟨s, t, -, -, hst, rfl⟩ := hz
  obtain ⟨s', t', -, -, hst', rfl⟩ := hw
  obtain rfl : s = 1 - t := by linarith
  obtain rfl : s' = 1 - t' := by linarith
  simp only [ht_add, ht_smul] at hzw
  have h1 : (t - t') * (ht v b - ht v a) = 0 := by linear_combination hzw
  rcases mul_eq_zero.1 h1 with h2 | h2
  · rw [sub_eq_zero.1 h2]
  · exact absurd h (by linarith)

/-- the count along an exit side has no entries -/
lemma M_exit {s : S.Side} {k : ℕ} (hk : γ.L k = s) (z : ℂ) :
    γ.M hS p s z = ∑ j ∈ Finset.range n, I p (γ.L j = s ∧ γ.h j < ht γ.v z) := by
  unfold M
  rw [add_eq_left]
  exact Finset.sum_eq_zero fun j _ => I_false fun h => γ.not_both hS hk h.1

include hP hL hC hα in
lemma exit_inj [Fact p.Prime] {k l : ℕ} (hk : k < n) (hl : l < n) (h : γ.L k = γ.L l) :
    k = l := by
  classical
  let T := (Finset.range n).filter fun j => γ.L j = γ.L k
  have hmem : ∀ j, j ∈ T ↔ j < n ∧ γ.L j = γ.L k := fun j => by
    rw [Finset.mem_filter, Finset.mem_range]
  have h1 : ∀ j ∈ T, ((T.filter fun i => γ.h i < γ.h j).card : ZMod p) =
      α ((cells hS hP hL).start (γ.L k)) + γ.M hS p (γ.L k) (γ.L k).2.1.1 -
        γ.val hS hP hL α (γ.L 0) (γ.Q 0) := fun j hj => by
    have h2 := ((hmem j).1 hj).2
    have h3 := γ.val_Q hS hP hL hC hα j
    rw [h2, γ.val_eq hS hP hL hC
      (h2 ▸ openSegment_subset_segment ℝ _ _ (γ.Q_mem j)), γ.M_exit hS rfl (γ.Q j), ht_Q] at h3
    rw [← h3, Finset.filter_filter, Finset.card_filter]
    push_cast
    unfold I
    ring_nf
  have h2 : T.card ≤ 1 := card_le_one_of_count (p := p) (h := γ.h) (fun i hi j hj hij => by
    obtain ⟨hi1, hi2⟩ := (hmem i).1 hi
    obtain ⟨hj1, hj2⟩ := (hmem j).1 hj
    have h3 : γ.Q i = γ.Q j := eq_of_ht_eq (γ.up hS k)
      (hi2 ▸ openSegment_subset_segment ℝ _ _ (γ.Q_mem i))
      (hj2 ▸ openSegment_subset_segment ℝ _ _ (γ.Q_mem j)) (by rw [ht_Q, ht_Q, hij])
    refine γ.inj i hi1 j hj1 (State.ext ?_ ?_ ?_)
    · rw [γ.piece, γ.piece, γ.piece_succ hS, γ.piece_succ hS, hi2, hj2]
    · rw [pos_succ, pos_succ, h3, hi2, hj2]
    · rw [γ.vel, γ.vel]) fun i hi j hj => by rw [h1 i hi, h1 j hj]
  exact Finset.card_le_one.1 h2 _ ((hmem k).2 ⟨hk, rfl⟩) _ ((hmem l).2 ⟨hl, h.symm⟩)

open Classical in
/-- (D) the number of exits through `s` -/
noncomputable def cC (s : S.Side) : ℂ := ∑ k ∈ Finset.range n, if γ.L k = s then 1 else 0

variable (α) in
open Classical in
/-- (D) the indicator of `G = R` -/
noncomputable def ind (s : S.Side) (z : ℂ) : ℂ :=
  if γ.val hS hP hL α s z = γ.val hS hP hL α (γ.L 0) (γ.Q 0) then 1 else 0

include hC hα in
/-- at an exit side, `G = R` before the exit point and not after it -/
lemma jump_exit [Fact p.Prime] {k : ℕ} (hk : k < n) :
    γ.cC (γ.L k) = 1 ∧ γ.cC (glueSide hS (γ.L k)) = 0 ∧
      γ.ind hS hP hL α (γ.L k) (γ.L k).2.1.1 = 1 ∧
      γ.ind hS hP hL α (γ.L k) (γ.L k).2.1.2 = 0 := by
  classical
  have hu : ∀ j ∈ Finset.range n, j ≠ k → γ.L j ≠ γ.L k := fun j hj hjk h =>
    hjk (γ.exit_inj hS hP hL hC hα (Finset.mem_range.1 hj) hk h)
  have hM : ∀ z, γ.M hS p (γ.L k) z = I p (γ.h k < ht γ.v z) := fun z => by
    rw [γ.M_exit hS rfl, Finset.sum_eq_single k]
    · simp only [true_and]
    · exact fun j hj hjk => I_false fun h => hu j hj hjk h.1
    · exact fun h => absurd (Finset.mem_range.2 hk) h
  have hb := γ.h_between hS k
  have hQ := γ.val_Q hS hP hL hC hα k
  rw [γ.val_eq hS hP hL hC (openSegment_subset_segment ℝ _ _ (γ.Q_mem k)), hM, hM, ht_Q,
    I_false (lt_irrefl _), I_false hb.1.not_gt, sub_zero, sub_zero] at hQ
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold cC
    rw [Finset.sum_eq_single k]
    · simp
    · intro j hj hjk; simp [hu j hj hjk]
    · exact fun h => absurd (Finset.mem_range.2 hk) h
  · unfold cC
    refine Finset.sum_eq_zero fun j _ => ?_
    have : γ.L j ≠ glueSide hS (γ.L k) := fun h =>
      γ.not_both hS (k := k) (l := j) rfl ((glueSide_eq_iff hS).2 h)
    simp [this]
  · unfold ind
    rw [γ.val_eq hS hP hL hC (left_mem_segment ℝ _ _), ← hQ]
    simp
  · unfold ind
    rw [γ.val_eq hS hP hL hC (right_mem_segment ℝ _ _), ← hQ, hM, hM, I_true hb.2,
      I_false hb.1.not_gt]
    simp

include hC hα in
lemma ind_glue {s : S.Side} {z : ℂ} (hz : z ∈ segment ℝ s.2.1.1 s.2.1.2) :
    γ.ind hS hP hL α (glueSide hS s) (z + sh s) = γ.ind hS hP hL α s z := by
  unfold ind; rw [γ.val_glue hS hP hL hC hα hz]

include hC hα in
/-- **the boundary of `{G = R}` is `γ`** -/
lemma jump [Fact p.Prime] (s : S.Side) : γ.cC s - γ.cC (glueSide hS s) =
    γ.ind hS hP hL α s s.2.1.1 - γ.ind hS hP hL α s s.2.1.2 := by
  classical
  by_cases h1 : ∃ k < n, γ.L k = s
  · obtain ⟨k, hk, rfl⟩ := h1
    obtain ⟨e1, e2, e3, e4⟩ := γ.jump_exit hS hP hL hC hα hk
    rw [e1, e2, e3, e4]
  by_cases h2 : ∃ k < n, γ.L k = glueSide hS s
  · obtain ⟨k, hk, h2⟩ := h2
    obtain ⟨e1, e2, e3, e4⟩ := γ.jump_exit hS hP hL hC hα hk
    rw [h2, glueSide_glueSide] at e2
    rw [h2] at e1 e3 e4
    rw [(ends_glue hS s).1, γ.ind_glue hS hP hL hC hα (right_mem_segment ℝ _ _)] at e3
    rw [(ends_glue hS s).2, γ.ind_glue hS hP hL hC hα (left_mem_segment ℝ _ _)] at e4
    rw [e1, e2, e3, e4]
  · push Not at h1 h2
    have e1 : γ.cC s = 0 := Finset.sum_eq_zero fun j hj => by
      simp [h1 j (Finset.mem_range.1 hj)]
    have e2 : γ.cC (glueSide hS s) = 0 := Finset.sum_eq_zero fun j hj => by
      simp [h2 j (Finset.mem_range.1 hj)]
    have e3 : ∀ t, (∀ k < n, γ.L k ≠ t) → γ.cnt p t = 0 := fun t ht' =>
      Finset.sum_eq_zero fun j hj => I_false (ht' j (Finset.mem_range.1 hj))
    have e4 : γ.val hS hP hL α s s.2.1.1 = γ.val hS hP hL α s s.2.1.2 := by
      rw [γ.val_eq hS hP hL hC (left_mem_segment ℝ _ _),
        γ.val_eq hS hP hL hC (right_mem_segment ℝ _ _), M_ends, e3 s h1, e3 _ h2]
      ring
    unfold ind
    rw [e1, e2, e4]; ring

/-! ### The boundary sum -/

include hP hL hC hα in
/-- **the period of `γ` would be zero** -/
theorem false_of_potential [Finite ι] [Fact p.Prime] : False := by
  classical
  let τ := glueSide hS
  let ρ := (cells hS hP hL).rot
  let E1 : S.Side → ℂ := fun s => γ.ind hS hP hL α s s.2.1.1 * s.2.1.1
  let E2 : S.Side → ℂ := fun s => γ.ind hS hP hL α s s.2.1.2 * s.2.1.2
  let q : S.Side → ℂ := fun s => ∑ k ∈ Finset.range n, if γ.L k = s then γ.Q k else 0
  let r : S.Side → ℂ := fun s =>
    ∑ k ∈ Finset.range n, if τ (γ.L k) = s then (γ.b (k + 1)).pos else 0
  let Φ : S.Side → ℂ := fun s => q s - r s + E2 s - E1 s
  -- the entries
  have hr : ∀ s, r s = q (τ s) - γ.cC (τ s) * sh s := fun s => by
    show (∑ k ∈ Finset.range n, _) = (∑ k ∈ Finset.range n, _) - (∑ k ∈ Finset.range n, _) * _
    rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases h1 : γ.L k = τ s
    · have h2 : τ (γ.L k) = s := (glueSide_eq_iff hS).2 h1
      rw [ite_eq_left h2, ite_eq_left h1, ite_eq_left h1, pos_succ, h1, one_mul]
      show _ + sh (glueSide hS s) = _
      rw [sh_glueSide]; ring
    · have h2 : τ (γ.L k) ≠ s := fun h => h1 ((glueSide_eq_iff hS).1 h)
      simp [h1, h2]
  have hττ : ∀ s, τ (τ s) = s := glueSide_glueSide hS
  -- glued sides cancel
  have hcancel : ∀ s, Φ s + Φ (τ s) = 0 := fun s => by
    have h1 : E1 (τ s) = γ.ind hS hP hL α s s.2.1.2 * (s.2.1.2 + sh s) := by
      show γ.ind hS hP hL α (glueSide hS s) (s.2.1.2 + sh s) * (s.2.1.2 + sh s) = _
      rw [γ.ind_glue hS hP hL hC hα (right_mem_segment ℝ _ _)]
    have h2 : E2 (τ s) = γ.ind hS hP hL α s s.2.1.1 * (s.2.1.1 + sh s) := by
      show γ.ind hS hP hL α (glueSide hS s) (s.2.1.1 + sh s) * (s.2.1.1 + sh s) = _
      rw [γ.ind_glue hS hP hL hC hα (left_mem_segment ℝ _ _)]
    have h3 := γ.jump hS hP hL hC hα s
    have h4 : sh (τ s) = -sh s := sh_glueSide hS s
    show q s - r s + E2 s - E1 s + (q (τ s) - r (τ s) + E2 (τ s) - E1 (τ s)) = 0
    rw [hr, hr, hττ, h1, h2, h4]
    show _ + γ.ind hS hP hL α s s.2.1.2 * s.2.1.2 - γ.ind hS hP hL α s s.2.1.1 * s.2.1.1 + _ = _
    change γ.cC s - γ.cC (τ s) = _ at h3
    linear_combination (-sh s) * h3
  have hsum : ∑ s, Φ s = 0 := by
    have h1 : ∑ s, Φ (τ s) = ∑ s, Φ s :=
      Equiv.sum_comp (Function.Involutive.toPerm τ hττ) Φ
    have h2 : ∑ s, (Φ s + Φ (τ s)) = 0 := Finset.sum_eq_zero fun s _ => hcancel s
    rw [Finset.sum_add_distrib, h1] at h2
    linear_combination (1 / 2 : ℂ) * h2
  -- the ends of consecutive sides cancel
  have hE : ∑ s, E2 s = ∑ s, E1 s := by
    rw [← Equiv.sum_comp ρ E1]
    refine Finset.sum_congr rfl fun s _ => ?_
    show _ = γ.ind hS hP hL α (ρ s) (ρ s).2.1.1 * (ρ s).2.1.1
    have h1 : (ρ s).2.1.1 = s.2.1.2 := rot_ends hS hP hL s
    rw [h1]
    show γ.ind hS hP hL α s s.2.1.2 * s.2.1.2 = _
    congr 1
    unfold ind
    rw [γ.val_congr hS hP hL hC hα (s := ρ s) (s' := s) (rot_fst hS hP hL s) rfl]
  have hq : ∑ s, q s = ∑ k ∈ Finset.range n, γ.Q k := by
    show ∑ s, ∑ k ∈ Finset.range n, _ = _
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ => by simp
  have hr' : ∑ s, r s = ∑ k ∈ Finset.range n, (γ.b k).pos := by
    rw [← sum_shift (fun k => (γ.b k).pos) (by rw [γ.per])]
    show ∑ s, ∑ k ∈ Finset.range n, _ = _
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ => by simp
  have h1 : ∑ k ∈ Finset.range n, γ.Q k - ∑ k ∈ Finset.range n, (γ.b k).pos = 0 := by
    rw [← hsum]
    show _ = ∑ s, (q s - r s + E2 s - E1 s)
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_sub_distrib, hE, hq, hr']
    ring
  have h2 : ∀ k, γ.Q k - (γ.b k).pos = (S.hitTime (γ.b k) : ℂ) * γ.v := fun k => by
    unfold Q
    rw [hitPoint_eq, γ.vel, Complex.real_smul]; ring
  rw [← Finset.sum_sub_distrib, Finset.sum_congr rfl fun k _ => h2 k, ← Finset.sum_mul] at h1
  have h3 := (mul_eq_zero.1 h1).resolve_right γ.v_ne
  have h4 : ∑ k ∈ Finset.range n, S.hitTime (γ.b k) = 0 := by exact_mod_cast h3
  have h5 : 0 < ∑ k ∈ Finset.range n, S.hitTime (γ.b k) :=
    Finset.sum_pos (fun k _ => let ⟨_, he⟩ := γ.leg k; he.entry.hitTime_pos hS)
      (Finset.nonempty_range_iff.2 γ.pos.ne')
  exact h5.ne' h4

end Val

end Loop

/-! ### Conclusion -/

/-- the closed trajectory of a periodic state, once around, with the value of a cochain on it -/
theorem exists_loop (hS : S.IsTranslationSurface) {a : State ι} (ha : a ∈ S.periodicStates) :
    ∃ γ : S.Loop (S.period a), ∀ {p : ℕ} [Fact p.Prime] (χ : ι → ℂ × ℂ → ZMod p),
      S.hol χ a = ∑ k ∈ Finset.range (S.period a), χ (γ.L k).1 (γ.L k).2.1 := by
  obtain ⟨β, m, hc, -, s, hs0, hs, rfl⟩ := exists_cycle_of_periodic hS ha
  have hper := ha.2.2.2
  obtain ⟨hP, hsome, -⟩ := isPeriodicWith_period hper
  have hclose := (cycle_period (p := 2) (χ := fun _ _ => 0) hS hc hs0 hs hper).1
  obtain ⟨e₀, e₀', hl₀, -⟩ := hc.isLeg hS
  have hf : ∀ {k : ℕ}, 1 ≤ k → S.orbit (β.fwd s) k = S.orbit β k := fun hk =>
    orbit_fwd hS.wellFormed β hl₀.entry.vel_ne_zero hs0.le hs hl₀.regularHit hk
  have hdvd := fun {N : ℕ} (hN : 0 < N) => isPeriodicWith_iff_dvd hper hN
  set P := S.period (β.fwd s) with hPdef
  have hcP : S.IsCycle β P := ⟨hP, hc.entry, hclose⟩
  choose b hb using hcP.exists_orbit
  choose e e' hleg hnext using fun k => hcP.isLeg_of_orbit hS (hb k)
  have hper' : b P = b 0 := Option.some.inj
    ((hb P).symm.trans (hclose.trans (show some β = S.orbit β 0 from rfl) |>.trans (hb 0)))
  have hinj : ∀ k l, k < l → l < P → b (k + 1) ≠ b (l + 1) := fun k l hkl hl h => by
    have h1 : S.orbit β (k + 1 + (P - k)) = S.orbit β (l + 1 + (P - k)) := by
      rw [orbit_of_eq_some (hb (k + 1)), orbit_of_eq_some (hb (l + 1)), h]
    rw [show k + 1 + (P - k) = P + 1 by omega, show l + 1 + (P - k) = P + (l - k + 1) by omega,
      hcP.orbit_add, hcP.orbit_add] at h1
    have h2 : S.IsPeriodicWith (β.fwd s) (l - k) :=
      ⟨by omega, hsome, by rw [hf (by omega), hf le_rfl, h1]⟩
    exact absurd (Nat.le_of_dvd (by omega) ((hdvd (by omega)).1 h2)) (by omega)
  refine ⟨{ v := β.vel
            b := b
            L := fun k => ⟨(b k).piece, e' k, (hleg k).mem'⟩
            piece := fun _ => rfl
            leg := fun k => ⟨e k, hleg k⟩
            next := fun k => Option.some.inj ((hb (k + 1)).symm.trans (hnext k))
            vel := fun k => hcP.vel_of_orbit hS k _ (hb k)
            pos := hP
            per := hper'
            perL := Side.ext' (congrArg State.piece hper')
              (((hleg P).unique hS.wellFormed (hper' ▸ hleg 0)).2)
            inj := fun k hk l hl h => by
              rcases lt_trichotomy k l with h1 | h1 | h1
              · exact absurd h (hinj k l h1 hl)
              · exact h1
              · exact absurd h.symm (hinj l k h1 hk) }, fun {p} _ χ => ?_⟩
  rw [(cycle_period (χ := χ) hS hc hs0 hs hper).2]
  show S.mon χ β P = ∑ k ∈ Finset.range P, χ (b k).piece (e' k)
  have key : ∀ j, S.mon χ β j = ∑ k ∈ Finset.range j, χ (b k).piece (e' k) := fun j => by
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [Finset.sum_range_succ, ← ih]
      show S.mon χ β j + (S.orbit β j).elim 0 (S.stepχ χ) = _
      rw [hb j]
      exact congrArg _ (stepχ_eq hS.wellFormed (hleg j).avoids (hleg j).mem' (hleg j).hit)
  exact key P

variable {p : ℕ} [Finite ι] [hp : Fact p.Prime]

/-- **The core curve of a cylinder is not zero in `H₁(Z; 𝔽_p)`** (tex 6131–6134): some closed
cochain does not vanish on it.  The pieces are convex, as in `IsDoubleZeroSurface`. -/
theorem exists_closed_hol_ne (hS : S.IsTranslationSurface) (hP : S.IsPolygonal)
    (hL : S.IsLinked) (hC : ∀ i, Convex ℝ (S.piece i)) (a : S.periodicStates) :
    ∃ x ∈ closedCo p hS hP hL, S.hol (ofSide x) a.1 ≠ 0 := by
  classical
  by_contra hcon
  push Not at hcon
  have : Finite S.Vertex := Finite.of_surjective _ (cells hS hP hL).start_surj
  let := Fintype.ofFinite S.Vertex
  obtain ⟨α, hα⟩ := (cells hS hP hL).exists_potential (ZMod p) (holL p a.1) (fun χ hχ =>
    hcon χ (by unfold closedCo; convert hχ))
  obtain ⟨γ, hγ⟩ := exists_loop hS a.2
  have h1 : ∀ s, holL p a.1 (Pi.single s 1) = γ.cnt p s := fun s => by
    rw [holL_apply, hγ]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [ofSide_mem _ (γ.L k).2.2, Pi.single_apply]
    unfold Loop.I
    congr
  refine γ.false_of_potential hS hP hL hC (p := p) (α := α) fun s => ?_
  rw [← h1, ← h1]
  exact hα s

variable (hS : S.IsTranslationSurface) (hP : S.IsPolygonal) (hL : S.IsLinked)
  (hC : ∀ i, Convex ℝ (S.piece i))

/-- there are nonzero classes -/
theorem nonempty_class [Nonempty ι] {h : ℕ} (hh : 1 ≤ h) (hE : S.HasGenus h) :
    Nonempty (NonzeroClass p hS hP hL) := by
  classical
  by_contra hcon
  have : Finite S.Vertex := Finite.of_surjective _ (cells hS hP hL).start_surj
  let := Fintype.ofFinite S.Vertex
  let := Fintype.ofFinite ι
  have : Nonempty S.Side := by
    obtain ⟨i⟩ := ‹Nonempty ι›
    obtain ⟨e, he⟩ := (hP i).1
    exact ⟨⟨_, e, he⟩⟩
  have h1 := (cells hS hP hL).finrank_closed (ZMod p) (h := h) (by
    have h2 := hE
    unfold HasGenus at h2
    rw [← Nat.card_coe_set_eq] at h2
    simpa only [Nat.card_eq_fintype_card] using h2)
  have h2 : (cells hS hP hL).closed (ZMod p) ≤ (cells hS hP hL).exact (ZMod p) := fun x hx => by
    by_contra h3
    exact hcon ⟨⟨x, by unfold closedCo; convert hx, h3⟩⟩
  have h3 := Submodule.finrank_mono h2
  omega

include hC in
/-- **Lemma 15.14** (tex 6116–6128) for polygonal surfaces with convex pieces, the average (15.8)
over the nonzero classes `χ ∈ H¹(Z; 𝔽_p)`; no input -/
theorem lemma_15_14 {h : ℕ} (hh : 1 ≤ h) (hE : S.HasGenus h)
    [Fintype (NonzeroClass p hS hP hL)] [Nonempty ι] {R : ℝ} (hR : 0 < R) :
    (∑ j : NonzeroClass p hS hP hL, (S.cyclicCover (ofSide j.1)).rate R) /
        Fintype.card (NonzeroClass p hS hP hL) =
      p * (((p : ℝ) ^ (2 * h - 1) - 1) / ((p : ℝ) ^ (2 * h) - 1)) * S.rate R +
        (1 - ((p : ℝ) ^ (2 * h - 1) - 1) / ((p : ℝ) ^ (2 * h) - 1)) / (p : ℝ) ^ 2 *
          S.rate (R / p) :=
  have := nonempty_class (p := p) hS hP hL hh hE
  cyclic_average_classes hS hP hL hh hE (exists_closed_hol_ne hS hP hL hC) hR

include hC in
/-- **Lemma 15.14, "Consequently"** (tex 6126–6128), for polygonal surfaces with convex pieces: if
`Φ_{Z_χ}` converges at rate `r` for every nonzero class `χ`, so does `Φ_Z`; no input -/
theorem lemma_15_14_rate {h : ℕ} (hh : 2 ≤ h) (hE : S.HasGenus h)
    [Nonempty ι] {ρ : ℝ → ℝ}
    (hρ : ∀ t, 1 ≤ t → 0 < ρ t ∧ ρ t ≤ 1)
    (hc : ∀ j : NonzeroClass p hS hP hL,
      ConvergesAtRate (S.cyclicCover (ofSide j.1)).rate (majorant ρ)) :
    ConvergesAtRate S.rate (majorant ρ) :=
  let _ := Fintype.ofFinite (NonzeroClass p hS hP hL)
  have := nonempty_class (p := p) hS hP hL (one_le_two.trans hh) hE
  convergesAtRate_of_classes hS hP hL hh hE (exists_closed_hol_ne hS hP hL hC) hρ hc

end PolySystem
end RationalBilliards
