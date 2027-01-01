/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

/-!
# Construction of a stratum, 30: square-tiled surfaces, combinatorics

A square-tiled surface with marked points is a finite set `I` of squares with two permutations `r`
(the square to the right) and `u` (the square above) that commute at every square whose upper right
corner is not marked.  `E` is the set of the squares with a marked upper right corner, `c : E → I`
the inclusion.

* a row (cycle of `r`) is special if it contains a point of `E`; every square has a first special
  row above it (`exists_up`, `hgt`, `top`); in a special row it has a distance `dst` to the next point
  of `E` to the right, `nx`;
* `len e`: the length of the horizontal saddle connection that ends at `e`;
* **`Rel.iso`**: the lengths, the cyclic orders and the positions of the squares above the points of
  `E` determine the surface.

No `sorry`, no axiom.
-/

open Set Function

namespace RationalBilliards
namespace Sat20

lemma ap_inv {I : Type*} (f : Equiv.Perm I) (x : I) : f (f⁻¹ x) = x := f.apply_symm_apply x

lemma inv_ap {I : Type*} (f : Equiv.Perm I) (x : I) : f⁻¹ (f x) = x := f.symm_apply_apply x

/-- (D) a square-tiled surface whose squares with a marked upper right corner are labelled by `E` -/
structure Ori (E : Type) where
  /-- the squares -/
  I : Type
  [fin : Fintype I]
  /-- the square to the right -/
  r : Equiv.Perm I
  /-- the square above -/
  u : Equiv.Perm I
  /-- the squares with a marked upper right corner -/
  c : E → I
  inj : Injective c
  comm : ∀ x, x ∉ range c → u (r x) = r (u x)
  trans : ∀ P : Set I, P.Nonempty → (∀ x ∈ P, r x ∈ P ∧ u x ∈ P) → P = univ

attribute [instance] Ori.fin

namespace Ori

variable {E : Type} [Nonempty E] (O : Ori E)

/-! ### Special rows -/

/-- (D) the row of the square contains a marked corner -/
def Sp (z : O.I) : Prop := ∃ i : ℕ, (O.r ^ i) z ∈ range O.c

lemma sp_c (e : E) : O.Sp (O.c e) := ⟨0, e, rfl⟩

lemma sp_r {z : O.I} : O.Sp (O.r z) ↔ O.Sp z := by
  constructor
  · rintro ⟨i, hi⟩
    exact ⟨i + 1, by rwa [pow_succ, Equiv.Perm.mul_apply]⟩
  · rintro ⟨i, hi⟩
    have h0 : 0 < orderOf O.r := orderOf_pos O.r
    refine ⟨i + (orderOf O.r - 1), ?_⟩
    have h1 : (O.r ^ (i + (orderOf O.r - 1))) (O.r z) = (O.r ^ i) z := by
      rw [← Equiv.Perm.mul_apply, ← pow_succ, add_assoc, Nat.sub_add_cancel h0, pow_add,
        pow_orderOf_eq_one, mul_one]
    rwa [h1]

lemma sp_rinv {z : O.I} : O.Sp (O.r⁻¹ z) ↔ O.Sp z := by
  rw [← O.sp_r, ap_inv]

lemma comm_of_not_sp {z : O.I} (h : ¬ O.Sp z) : O.u (O.r z) = O.r (O.u z) :=
  O.comm z fun hz => h ⟨0, hz⟩

lemma exists_up (z : O.I) : ∃ h : ℕ, O.Sp ((O.u ^ h) z) := by
  by_contra hcon
  push Not at hcon
  have h1 : ∀ x : O.I, (∀ h : ℕ, ¬ O.Sp ((O.u ^ h) x)) → ∀ h : ℕ,
      (O.u ^ h) (O.r x) = O.r ((O.u ^ h) x) := by
    intro x hx h
    induction h with
    | zero => rfl
    | succ h ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, ih, O.comm_of_not_sp (hx h), Equiv.Perm.mul_apply]
  have h2 := O.trans {x | ∀ h : ℕ, ¬ O.Sp ((O.u ^ h) x)} ⟨z, hcon⟩ fun x hx => ⟨fun h => ?_,
    fun h => ?_⟩
  · obtain ⟨e⟩ := ‹Nonempty E›
    have h3 : O.c e ∈ {x | ∀ h : ℕ, ¬ O.Sp ((O.u ^ h) x)} := h2 ▸ mem_univ _
    exact h3 0 (O.sp_c e)
  · rw [h1 x hx, O.sp_r]; exact hx h
  · rw [← Equiv.Perm.mul_apply, ← pow_succ]; exact hx (h + 1)

open Classical in
/-- (D) the number of rows to the first special row above -/
noncomputable def hgt (z : O.I) : ℕ := Nat.find (O.exists_up z)

/-- (D) the square above in the first special row -/
noncomputable def top (z : O.I) : O.I := (O.u ^ O.hgt z) z

lemma sp_top (z : O.I) : O.Sp (O.top z) := by
  classical exact Nat.find_spec (O.exists_up z)

lemma not_sp_of_lt {z : O.I} {h : ℕ} (hh : h < O.hgt z) : ¬ O.Sp ((O.u ^ h) z) := by
  classical exact Nat.find_min (O.exists_up z) hh

lemma hgt_eq {z : O.I} {h : ℕ} (h1 : O.Sp ((O.u ^ h) z)) (h2 : ∀ k < h, ¬ O.Sp ((O.u ^ k) z)) :
    O.hgt z = h := by
  classical
  refine le_antisymm (Nat.find_min' _ h1) (not_lt.1 fun h3 => h2 _ h3 (O.sp_top z))

lemma hgt_zero {z : O.I} : O.hgt z = 0 ↔ O.Sp z :=
  ⟨fun h => by have := O.sp_top z; rwa [top, h] at this, fun h => O.hgt_eq h (by simp)⟩

lemma top_of_sp {z : O.I} (h : O.Sp z) : O.top z = z := by
  rw [top, O.hgt_zero.2 h]; rfl

lemma pow_u_r {z : O.I} {h : ℕ} (hh : h ≤ O.hgt z) :
    (O.u ^ h) (O.r z) = O.r ((O.u ^ h) z) := by
  induction h with
  | zero => rfl
  | succ h ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, ih (by omega), O.comm_of_not_sp (O.not_sp_of_lt hh),
      Equiv.Perm.mul_apply]

lemma hgt_r (z : O.I) : O.hgt (O.r z) = O.hgt z := by
  refine O.hgt_eq ?_ fun k hk => ?_
  · rw [O.pow_u_r le_rfl, O.sp_r]; exact O.sp_top z
  · rw [O.pow_u_r hk.le, O.sp_r]; exact O.not_sp_of_lt hk

lemma top_r (z : O.I) : O.top (O.r z) = O.r (O.top z) := by
  rw [top, O.hgt_r, O.pow_u_r le_rfl]; rfl

lemma top_rinv (z : O.I) : O.top (O.r⁻¹ z) = O.r⁻¹ (O.top z) := by
  rw [Equiv.Perm.eq_inv_iff_eq, ← O.top_r, ap_inv]

lemma hgt_rinv (z : O.I) : O.hgt (O.r⁻¹ z) = O.hgt z := by
  rw [← O.hgt_r, ap_inv]

lemma top_rinv_pow (z : O.I) (j : ℕ) : O.top ((O.r⁻¹ ^ j) z) = (O.r⁻¹ ^ j) (O.top z) := by
  induction j with
  | zero => rfl
  | succ j ih => rw [pow_succ', Equiv.Perm.mul_apply, O.top_rinv, ih, Equiv.Perm.mul_apply]

lemma hgt_rinv_pow (z : O.I) (j : ℕ) : O.hgt ((O.r⁻¹ ^ j) z) = O.hgt z := by
  induction j with
  | zero => rfl
  | succ j ih => rw [pow_succ', Equiv.Perm.mul_apply, O.hgt_rinv, ih]

/-- one step up, below a special row -/
lemma hgt_u {z : O.I} (h : ¬ O.Sp z) : O.hgt z = O.hgt (O.u z) + 1 := by
  refine O.hgt_eq ?_ fun k hk => ?_
  · rw [pow_succ, Equiv.Perm.mul_apply]; exact O.sp_top _
  · rcases k with _ | k
    · exact h
    · rw [pow_succ, Equiv.Perm.mul_apply]; exact O.not_sp_of_lt (by omega)

lemma top_u {z : O.I} (h : ¬ O.Sp z) : O.top (O.u z) = O.top z := by
  rw [top, top, O.hgt_u h, pow_succ, Equiv.Perm.mul_apply]

/-! ### Positions in a special row -/

open Classical in
/-- (D) the distance to the next marked corner on the right (`0` outside the special rows) -/
noncomputable def dst (z : O.I) : ℕ := if h : O.Sp z then Nat.find h else 0

lemma dst_mem {z : O.I} (h : O.Sp z) : (O.r ^ O.dst z) z ∈ range O.c := by
  classical rw [dst, dif_pos h]; exact Nat.find_spec h

lemma dst_min {z : O.I} (h : O.Sp z) {i : ℕ} (hi : i < O.dst z) : (O.r ^ i) z ∉ range O.c := by
  classical rw [dst, dif_pos h] at hi; exact Nat.find_min h hi

lemma dst_eq {z : O.I} {i : ℕ} (h1 : (O.r ^ i) z ∈ range O.c)
    (h2 : ∀ k < i, (O.r ^ k) z ∉ range O.c) : O.dst z = i := by
  have h : O.Sp z := ⟨i, h1⟩
  rcases lt_trichotomy (O.dst z) i with h3 | h3 | h3
  · exact absurd (O.dst_mem h) (h2 _ h3)
  · exact h3
  · exact absurd h1 (O.dst_min h h3)

open Classical in
/-- (D) the next marked corner on the right -/
noncomputable def nx (z : O.I) : E :=
  if h : O.Sp z then (O.dst_mem h).choose else Classical.arbitrary E

lemma c_nx {z : O.I} (h : O.Sp z) : O.c (O.nx z) = (O.r ^ O.dst z) z := by
  classical rw [nx, dif_pos h]; exact (O.dst_mem h).choose_spec

/-- a square of a special row from its coordinates -/
lemma eq_back {z : O.I} (h : O.Sp z) : z = (O.r⁻¹ ^ O.dst z) (O.c (O.nx z)) := by
  rw [O.c_nx h, ← Equiv.Perm.mul_apply, inv_pow, inv_mul_cancel]; rfl

lemma dst_c (e : E) : O.dst (O.c e) = 0 := O.dst_eq ⟨e, rfl⟩ (by simp)

lemma nx_c (e : E) : O.nx (O.c e) = e := O.inj (by rw [O.c_nx (O.sp_c e), O.dst_c]; rfl)

/-- one step to the right -/
lemma dst_r {z : O.I} (h : O.Sp z) (h0 : O.dst z ≠ 0) :
    O.dst z = O.dst (O.r z) + 1 ∧ O.nx (O.r z) = O.nx z := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero h0
  have h1 : ∀ i : ℕ, (O.r ^ i) (O.r z) = (O.r ^ (i + 1)) z := fun i => by
    rw [pow_succ, Equiv.Perm.mul_apply]
  have h2 : O.dst (O.r z) = k := by
    refine O.dst_eq ?_ fun i hi => ?_
    · rw [h1, ← Nat.succ_eq_add_one, ← hk]; exact O.dst_mem h
    · rw [h1]; exact O.dst_min h (by omega)
  refine ⟨by rw [h2, hk], O.inj ?_⟩
  rw [O.c_nx (O.sp_r.2 h), O.c_nx h, h2, h1, hk]

/-! ### Lengths -/

lemma exists_back (e : E) : ∃ j : ℕ, (O.r⁻¹ ^ (j + 1)) (O.c e) ∈ range O.c :=
  ⟨orderOf O.r⁻¹ - 1, e, by
    rw [Nat.sub_add_cancel (orderOf_pos _), pow_orderOf_eq_one]; rfl⟩

open Classical in
/-- (D) the length of the horizontal segment that ends at the marked corner `e` -/
noncomputable def len (e : E) : ℕ := Nat.find (O.exists_back e) + 1

lemma len_pos (e : E) : 0 < O.len e := Nat.succ_pos _

lemma len_mem (e : E) : (O.r⁻¹ ^ O.len e) (O.c e) ∈ range O.c := by
  classical exact Nat.find_spec (O.exists_back e)

lemma len_min {e : E} {j : ℕ} (h0 : 0 < j) (h : j < O.len e) :
    (O.r⁻¹ ^ j) (O.c e) ∉ range O.c := by
  classical
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h0.ne'
  exact Nat.find_min (O.exists_back e) (by rw [len] at h; omega)

lemma len_eq {e : E} {l : ℕ} (h0 : 0 < l) (h1 : (O.r⁻¹ ^ l) (O.c e) ∈ range O.c)
    (h2 : ∀ j, 0 < j → j < l → (O.r⁻¹ ^ j) (O.c e) ∉ range O.c) : O.len e = l := by
  rcases lt_trichotomy (O.len e) l with h3 | h3 | h3
  · exact absurd (O.len_mem e) (h2 _ (O.len_pos e) h3)
  · exact h3
  · exact absurd h1 (O.len_min h0 h3)

/-- the squares under the segment that ends at `e` -/
lemma back_coord {e : E} {j : ℕ} (hj : j < O.len e) : O.Sp ((O.r⁻¹ ^ j) (O.c e)) ∧
    O.dst ((O.r⁻¹ ^ j) (O.c e)) = j ∧ O.nx ((O.r⁻¹ ^ j) (O.c e)) = e := by
  have h1 : ∀ i ≤ j, (O.r ^ i) ((O.r⁻¹ ^ j) (O.c e)) = (O.r⁻¹ ^ (j - i)) (O.c e) := fun i hi => by
    rw [← Equiv.Perm.mul_apply]
    congr 1
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hi
    rw [Nat.add_sub_cancel_left, pow_add, inv_pow, mul_inv_cancel_left]
  have h2 : (O.r ^ j) ((O.r⁻¹ ^ j) (O.c e)) = O.c e := by rw [h1 j le_rfl, Nat.sub_self]; rfl
  have hs : O.Sp ((O.r⁻¹ ^ j) (O.c e)) := ⟨j, e, h2.symm⟩
  have h3 : O.dst ((O.r⁻¹ ^ j) (O.c e)) = j := O.dst_eq ⟨e, h2.symm⟩ fun k hk => by
    rw [h1 k hk.le]; exact O.len_min (by omega) (by omega)
  exact ⟨hs, h3, O.inj (by rw [O.c_nx hs, h3, h2])⟩

lemma dst_lt {z : O.I} (h : O.Sp z) : O.dst z < O.len (O.nx z) := by
  by_contra hcon
  rw [not_lt] at hcon
  have h1 := O.len_mem (O.nx z)
  rw [O.c_nx h, ← Equiv.Perm.mul_apply] at h1
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hcon
  have h2 : (O.r⁻¹ ^ O.len (O.nx z) * O.r ^ O.dst z) z = (O.r ^ k) z := by
    rw [hk, pow_add, inv_pow, inv_mul_cancel_left]
  rw [h2] at h1
  exact O.dst_min h (by have := O.len_pos (O.nx z); omega) h1

/-- (D) the next marked corner in the row -/
noncomputable def next (e : E) : E := O.nx (O.r (O.c e))

lemma len_next (e : E) : O.len (O.next e) = O.dst (O.r (O.c e)) + 1 := by
  have hs : O.Sp (O.r (O.c e)) := O.sp_r.2 (O.sp_c e)
  set D := O.dst (O.r (O.c e)) with hD
  have h1 : O.c (O.next e) = (O.r ^ (D + 1)) (O.c e) := by
    rw [next, O.c_nx hs, pow_succ, Equiv.Perm.mul_apply]
  have h2 : ∀ j ≤ D + 1, (O.r⁻¹ ^ j) (O.c (O.next e)) = (O.r ^ (D + 1 - j)) (O.c e) := by
    intro j hj
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hj
    rw [h1, hk, Nat.add_sub_cancel_left, ← Equiv.Perm.mul_apply, pow_add, inv_pow,
      inv_mul_cancel_left]
  refine O.len_eq (Nat.succ_pos D) ?_ fun j h0 hj => ?_
  · rw [h2 _ le_rfl, Nat.sub_self]; exact ⟨e, rfl⟩
  · rw [h2 j hj.le]
    obtain ⟨k, hk⟩ : ∃ k, D + 1 - j = k + 1 := ⟨D - j, by omega⟩
    rw [hk, pow_succ, Equiv.Perm.mul_apply]
    exact O.dst_min hs (by omega)

/-! ### Above the special rows -/

/-- going up along a segment -/
lemma u_back {e : E} {j : ℕ} (hj : j < O.len e) :
    O.u ((O.r⁻¹ ^ j) (O.c e)) = (O.r⁻¹ ^ j) (O.u (O.c e)) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have h1 := O.comm _ (O.len_min (Nat.succ_pos j) hj)
    have h2 : O.r ((O.r⁻¹ ^ (j + 1)) (O.c e)) = (O.r⁻¹ ^ j) (O.c e) := by
      rw [pow_succ', Equiv.Perm.mul_apply, ap_inv]
    rw [h2, ih (by omega)] at h1
    rw [pow_succ' _ j, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, h1, inv_ap,
      ← Equiv.Perm.mul_apply (O.r⁻¹), ← pow_succ']

/-- the corner before `e` in the row above -/
lemma exists_prev (e : E) : ∃ e', O.u (O.c e') = (O.r⁻¹ ^ O.len e) (O.u (O.c e)) := by
  obtain ⟨l, hl⟩ := Nat.exists_eq_succ_of_ne_zero (O.len_pos e).ne'
  set q := (O.r⁻¹ ^ O.len e) (O.u (O.c e)) with hq
  have h1 : O.r q = O.u ((O.r⁻¹ ^ l) (O.c e)) := by
    rw [O.u_back (by omega), hq, hl, Nat.succ_eq_add_one, pow_succ', Equiv.Perm.mul_apply,
      ap_inv]
  by_cases h2 : O.u⁻¹ q ∈ range O.c
  · obtain ⟨e', he'⟩ := h2
    exact ⟨e', by rw [he', ap_inv]⟩
  · have h3 := O.comm _ h2
    rw [ap_inv, h1] at h3
    have h4 := O.u.injective h3
    have h5 : O.u⁻¹ q = (O.r⁻¹ ^ O.len e) (O.c e) := by
      rw [hl, Nat.succ_eq_add_one, pow_succ', Equiv.Perm.mul_apply, ← h4,
        inv_ap]
    exact absurd (h5 ▸ O.len_mem e) h2

/-- (D) the corner before `e` in the row above -/
noncomputable def bef (e : E) : E := (O.exists_prev e).choose

lemma u_bef (e : E) : O.u (O.c (O.bef e)) = (O.r⁻¹ ^ O.len e) (O.u (O.c e)) :=
  (O.exists_prev e).choose_spec

/-! ### The position of a square determines the surface -/

/-- (D) equal positions -/
def Rel (O O' : Ori E) (z : O.I) (z' : O'.I) : Prop :=
  O.hgt z = O'.hgt z' ∧ O.dst (O.top z) = O'.dst (O'.top z') ∧ O.nx (O.top z) = O'.nx (O'.top z')

variable {O} {O' : Ori E}

lemma Rel.symm {z : O.I} {z' : O'.I} (h : Rel O O' z z') : Rel O' O z' z :=
  ⟨h.1.symm, h.2.1.symm, h.2.2.symm⟩

lemma Rel.eq {z z₁ : O.I} {z' : O'.I} (h : Rel O O' z z') (h₁ : Rel O O' z₁ z') : z = z₁ := by
  have h1 : O.top z = O.top z₁ := by
    rw [O.eq_back (O.sp_top z), O.eq_back (O.sp_top z₁), h.2.1, h.2.2, h₁.2.1, h₁.2.2]
  rw [top, top, h.1, h₁.1] at h1
  exact (O.u ^ _).injective h1

lemma rel_c (e : E) : Rel O O' (O.c e) (O'.c e) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [O.hgt_zero.2 (O.sp_c e), O'.hgt_zero.2 (O'.sp_c e)]
  · rw [O.top_of_sp (O.sp_c e), O'.top_of_sp (O'.sp_c e), O.dst_c, O'.dst_c]
  · rw [O.top_of_sp (O.sp_c e), O'.top_of_sp (O'.sp_c e), O.nx_c, O'.nx_c]

/-- to the right -/
lemma Rel.r (hl : O.len = O'.len) (hn : O.next = O'.next) {z : O.I} {z' : O'.I}
    (h : Rel O O' z z') : Rel O O' (O.r z) (O'.r z') := by
  obtain ⟨h1, h2, h3⟩ := h
  have s := O.sp_top z
  have s' := O'.sp_top z'
  refine ⟨by rw [O.hgt_r, O'.hgt_r, h1], ?_⟩
  rw [O.top_r, O'.top_r]
  by_cases h0 : O.dst (O.top z) = 0
  · have h0' : O'.dst (O'.top z') = 0 := h2 ▸ h0
    have e1 := O.c_nx s
    have e2 := O'.c_nx s'
    rw [h0, pow_zero, Equiv.Perm.one_apply] at e1
    rw [h0', pow_zero, Equiv.Perm.one_apply] at e2
    rw [← e1, ← e2, ← h3]
    refine ⟨?_, congrFun hn _⟩
    have a1 := O.len_next (O.nx (O.top z))
    have a2 := O'.len_next (O.nx (O.top z))
    rw [hl, hn] at a1
    omega
  · have h0' : O'.dst (O'.top z') ≠ 0 := h2 ▸ h0
    obtain ⟨a1, a2⟩ := O.dst_r s h0
    obtain ⟨a3, a4⟩ := O'.dst_r s' h0'
    exact ⟨by omega, by rw [a2, a4, h3]⟩

/-- to the left -/
lemma Rel.rinv (hl : O.len = O'.len) (hn : O.next = O'.next) {z : O.I} {z' : O'.I}
    (h : Rel O O' z z') : Rel O O' (O.r⁻¹ z) (O'.r⁻¹ z') := by
  have key : ∀ j : ℕ, Rel O O' ((O.r ^ j) z) ((O'.r ^ j) z') := fun j => by
    induction j with
    | zero => exact h
    | succ j ih =>
      rw [pow_succ', pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]; exact ih.r hl hn
  have h0 : 0 < orderOf O.r * orderOf O'.r := Nat.mul_pos (orderOf_pos _) (orderOf_pos _)
  have h1 := key (orderOf O.r * orderOf O'.r - 1)
  have e1 : O.r ^ (orderOf O.r * orderOf O'.r - 1) = O.r⁻¹ := by
    rw [eq_inv_iff_mul_eq_one, ← pow_succ, Nat.sub_add_cancel h0, pow_mul, pow_orderOf_eq_one,
      one_pow]
  have e2 : O'.r ^ (orderOf O.r * orderOf O'.r - 1) = O'.r⁻¹ := by
    rw [eq_inv_iff_mul_eq_one, ← pow_succ, Nat.sub_add_cancel h0, mul_comm, pow_mul,
      pow_orderOf_eq_one, one_pow]
  rwa [e1, e2] at h1

lemma Rel.rinv_pow (hl : O.len = O'.len) (hn : O.next = O'.next) {z : O.I} {z' : O'.I}
    (h : Rel O O' z z') (j : ℕ) : Rel O O' ((O.r⁻¹ ^ j) z) ((O'.r⁻¹ ^ j) z') := by
  induction j with
  | zero => exact h
  | succ j ih =>
    rw [pow_succ', pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]; exact ih.rinv hl hn

/-- up -/
lemma Rel.u (hl : O.len = O'.len) (hn : O.next = O'.next)
    (hu : ∀ e, Rel O O' (O.u (O.c e)) (O'.u (O'.c e))) {z : O.I} {z' : O'.I}
    (h : Rel O O' z z') : Rel O O' (O.u z) (O'.u z') := by
  by_cases hs : O.Sp z
  · have hs' : O'.Sp z' := O'.hgt_zero.1 (h.1 ▸ O.hgt_zero.2 hs)
    obtain ⟨-, h2, h3⟩ := h
    rw [O.top_of_sp hs, O'.top_of_sp hs'] at h2 h3
    have e1 := O.eq_back hs
    have e2 := O'.eq_back hs'
    have a1 : O.u z = (O.r⁻¹ ^ O.dst z) (O.u (O.c (O.nx z))) := by
      conv_lhs => rw [e1]
      exact O.u_back (O.dst_lt hs)
    have a2 : O'.u z' = (O'.r⁻¹ ^ O'.dst z') (O'.u (O'.c (O'.nx z'))) := by
      conv_lhs => rw [e2]
      exact O'.u_back (O'.dst_lt hs')
    rw [a1, a2, ← h2, ← h3]
    exact (hu _).rinv_pow hl hn _
  · have hs' : ¬ O'.Sp z' := fun h' => hs (O.hgt_zero.1 (h.1.trans (O'.hgt_zero.2 h')))
    have h1 := h.1
    rw [O.hgt_u hs, O'.hgt_u hs'] at h1
    exact ⟨by omega, by rw [O.top_u hs, O'.top_u hs']; exact h.2.1,
      by rw [O.top_u hs, O'.top_u hs']; exact h.2.2⟩

/-- (D) an isomorphism of square-tiled surfaces that keeps the labels -/
structure Iso (O O' : Ori E) where
  /-- the bijection of the squares -/
  g : O.I ≃ O'.I
  map_r : ∀ z, g (O.r z) = O'.r (g z)
  map_u : ∀ z, g (O.u z) = O'.u (g z)
  map_c : ∀ e, g (O.c e) = O'.c e

/-- **the surface from the positions** -/
theorem Rel.iso (hl : O.len = O'.len) (hn : O.next = O'.next)
    (hu : ∀ e, Rel O O' (O.u (O.c e)) (O'.u (O'.c e))) : Nonempty (Iso O O') := by
  obtain ⟨e₀⟩ := ‹Nonempty E›
  have h1 := O.trans {z | ∃ z', Rel O O' z z'} ⟨O.c e₀, _, rel_c e₀⟩ fun z ⟨z', h⟩ =>
    ⟨⟨_, h.r hl hn⟩, ⟨_, h.u hl hn hu⟩⟩
  have h2 := O'.trans {z' | ∃ z, Rel O O' z z'} ⟨O'.c e₀, _, rel_c e₀⟩ fun z' ⟨z, h⟩ =>
    ⟨⟨_, h.r hl hn⟩, ⟨_, h.u hl hn hu⟩⟩
  choose f hf using fun z => (h1.ge (mem_univ z) : ∃ z', Rel O O' z z')
  choose f' hf' using fun z' => (h2.ge (mem_univ z') : ∃ z, Rel O O' z z')
  refine ⟨⟨⟨f, f', fun z => (hf' (f z)).eq (hf z), fun z' => (hf (f' z')).symm.eq (hf' z').symm⟩,
    fun z => ?_, fun z => ?_, fun e => ?_⟩⟩
  · exact (hf _).symm.eq ((hf z).r hl hn).symm
  · exact (hf _).symm.eq ((hf z).u hl hn hu).symm
  · exact (hf _).symm.eq (rel_c e).symm

end Ori

end Sat20
end RationalBilliards
