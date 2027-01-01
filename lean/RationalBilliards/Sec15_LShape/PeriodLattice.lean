/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec15_LShape.IntegerLSurfaces

/-!
# Section 15.3, "Primitive orbits": enlarging the period lattice

"The period lattice of index `l` has a Hermite basis matrix `(u v; 0 w)` with `uw = l` and
`0 ≤ v < u`.  Applying its inverse gives a primitive surface.  The `σ₁(l)` choices multiply
horizontal lengths by `u` in the forward direction" (tex 5944–5950).

The forward direction: for `0 < a`, `b < a`, `0 < c` (`Herm`) the surface with the squares
`(j, x, y)`, `x < a`, `y < c`, is the image of the surface `(r, u)` under the matrix `(a b; 0 c)`
(`rH`, `uH`).  Proved here:

* `lattice_H`: its period lattice is the image of the period lattice; `isH2_H`: it is in `H(2)` if
  and only if the first surface is;
* `sumS_H`, `sumP_H`: `S` and `P` are divided by `a²`.
-/

open Set Function Equiv

namespace RationalBilliards
namespace Sq

section H

variable {ι : Type} {a b c : ℕ}

/-- (D) a Hermite matrix `(a b; 0 c)` -/
structure Herm (a b c : ℕ) : Prop where
  ha : 0 < a
  hb : b < a
  hc : 0 < c

/-- the squares of the enlarged surface -/
abbrev HSq (ι : Type) (a c : ℕ) : Type := {q : ι × ℕ × ℕ // q.2.1 < a ∧ q.2.2 < c}

variable (H : Herm a b c) (r u : Perm ι)

/-- right -/
def rH : Perm (HSq ι a c) where
  toFun q := if h : q.1.2.1 + 1 < a then ⟨(q.1.1, q.1.2.1 + 1, q.1.2.2), h, q.2.2⟩ else
    ⟨(r q.1.1, 0, q.1.2.2), H.ha, q.2.2⟩
  invFun q := if q.1.2.1 = 0 then ⟨(r⁻¹ q.1.1, a - 1, q.1.2.2), Nat.sub_lt H.ha one_pos, q.2.2⟩ else
    ⟨(q.1.1, q.1.2.1 - 1, q.1.2.2), lt_of_le_of_lt (Nat.sub_le _ _) q.2.1, q.2.2⟩
  left_inv q := by
    obtain ⟨⟨j, x, y⟩, hx, hy⟩ := q
    simp only at hx hy ⊢
    by_cases h : x + 1 < a
    · simp [h]
    · have : a - 1 = x := by omega
      simp [h, this]
  right_inv q := by
    obtain ⟨⟨j, x, y⟩, hx, hy⟩ := q
    simp only at hx hy ⊢
    by_cases h : x = 0
    · have : ¬ (a - 1 + 1 < a) := by omega
      simp [h, this]
    · have h1 : x - 1 + 1 = x := by omega
      simp [h, h1, hx]

/-- up -/
def uH : Perm (HSq ι a c) where
  toFun q := if h : q.1.2.2 + 1 < c then ⟨(q.1.1, q.1.2.1, q.1.2.2 + 1), q.2.1, h⟩ else
    if b ≤ q.1.2.1 then ⟨(u q.1.1, q.1.2.1 - b, 0),
        lt_of_le_of_lt (Nat.sub_le _ _) q.2.1, H.hc⟩ else
    ⟨(u (r⁻¹ q.1.1), if b ≤ q.1.2.1 then 0 else q.1.2.1 + a - b, 0), by
      have := H.ha; dsimp only; split_ifs <;> omega, H.hc⟩
  invFun q := if q.1.2.2 = 0 then
      if h : q.1.2.1 + b < a then ⟨(u⁻¹ q.1.1, q.1.2.1 + b, c - 1), h, Nat.sub_lt H.hc one_pos⟩ else
      ⟨(r (u⁻¹ q.1.1), q.1.2.1 + b - a, c - 1), by
        have := q.2.1; have := H.hb; dsimp only; omega, Nat.sub_lt H.hc one_pos⟩
    else ⟨(q.1.1, q.1.2.1, q.1.2.2 - 1), q.2.1, lt_of_le_of_lt (Nat.sub_le _ _) q.2.2⟩
  left_inv q := by
    obtain ⟨⟨j, x, y⟩, hx, hy⟩ := q
    have hb := H.hb
    simp only at hx hy ⊢
    by_cases h : y + 1 < c
    · simp [h]
    · have h1 : c - 1 = y := by omega
      by_cases h2 : b ≤ x
      · have h3 : x - b + b < a := by omega
        have h4 : x - b + b = x := by omega
        simp [h, h2, h1, h4, hx]
      · have h3 : ¬ (x + a - b + b < a) := by omega
        have h4 : x + a - b + b - a = x := by omega
        simp only [h, h2, ↓reduceDIte, ↓reduceIte, h3, h1, h4, ia, ai]
  right_inv q := by
    obtain ⟨⟨j, x, y⟩, hx, hy⟩ := q
    have hb := H.hb; have hc := H.hc
    simp only at hx hy ⊢
    by_cases h : y = 0
    · subst h
      have h1 : ¬ (c - 1 + 1 < c) := by omega
      by_cases h2 : x + b < a
      · simp [h2, h1]
      · have h3 : ¬ (b ≤ x + b - a) := by omega
        have h4 : x + b - a + a - b = x := by omega
        simp only [h2, h1, ↓reduceDIte, ↓reduceIte, h3, h4, ia, ai]
    · have h1 : y - 1 + 1 = y := by omega
      simp [h, h1, hy]

/-- a square of the enlarged surface -/
def sq (j : ι) {x y : ℕ} (hx : x < a) (hy : y < c) : HSq ι a c := ⟨(j, x, y), hx, hy⟩

lemma sq_inj {j j' : ι} {x y x' y' : ℕ} {hx : x < a} {hy : y < c} {hx' : x' < a} {hy' : y' < c} :
    sq j hx hy = sq j' hx' hy' ↔ j = j' ∧ x = x' ∧ y = y' := by
  simp [sq, Subtype.ext_iff]

lemma exists_sq (q : HSq ι a c) : ∃ (j : ι) (x y : ℕ) (hx : x < a) (hy : y < c), q = sq j hx hy :=
  ⟨q.1.1, q.1.2.1, q.1.2.2, q.2.1, q.2.2, rfl⟩

lemma rH_lt (j : ι) {x y : ℕ} (hx : x + 1 < a) (hy : y < c) :
    rH H r (sq j (Nat.lt_of_succ_lt hx) hy) = sq j hx hy := dite_eq_left hx

lemma rH_eq (j : ι) {x y : ℕ} (hx : x < a) (hxa : x + 1 = a) (hy : y < c) :
    rH H r (sq j hx hy) = sq (r j) H.ha hy := dite_eq_right (by simp only [sq]; omega)

lemma uH_lt (j : ι) {x y : ℕ} (hx : x < a) (hy : y + 1 < c) :
    uH H r u (sq j hx (Nat.lt_of_succ_lt hy)) = sq j hx hy := dite_eq_left hy

lemma uH_ge (j : ι) {x y : ℕ} (hx : x < a) (hy : y < c) (hyc : y + 1 = c) (hb : b ≤ x) :
    uH H r u (sq j hx hy) = sq (u j) (lt_of_le_of_lt (Nat.sub_le x b) hx) H.hc := by
  refine (dite_eq_right (by simp only [sq]; omega)).trans ?_
  exact ite_eq_left hb

lemma uH_lt_b (j : ι) {x y : ℕ} (hx : x < a) (hy : y < c) (hyc : y + 1 = c) (hb : x < b) :
    uH H r u (sq j hx hy) = sq (u (r⁻¹ j)) (show x + a - b < a by omega) H.hc := by
  refine (dite_eq_right (by simp only [sq]; omega)).trans ?_
  refine (ite_eq_right (by simp only [sq]; omega)).trans ?_
  refine Subtype.ext ?_
  have : ¬ b ≤ x := by omega
  simp [sq, this]

/-! ### Powers -/

lemma sq_congr {j j' : ι} {x y x' y' : ℕ} {hx : x < a} {hy : y < c} {hx' : x' < a} {hy' : y' < c}
    (h1 : j = j') (h2 : x = x') (h3 : y = y') : sq j hx hy = sq j' hx' hy' :=
  sq_inj.2 ⟨h1, h2, h3⟩

lemma rH_pow (k : ℕ) (j : ι) {x y : ℕ} (hx : x < a) (hy : y < c) :
    (rH H r ^ k) (sq j hx hy) = sq ((r ^ ((x + k) / a)) j) (Nat.mod_lt (x + k) H.ha) hy := by
  have ha := H.ha
  induction k with
  | zero =>
    change sq j hx hy = _
    refine sq_congr ?_ ?_ rfl
    · rw [Nat.add_zero, Nat.div_eq_of_lt hx]; rfl
    · rw [Nat.add_zero, Nat.mod_eq_of_lt hx]
  | succ k ih =>
    rw [pow_succ', Perm.mul_apply, ih]
    have h1 := Nat.div_add_mod (x + k) a
    have h2 := Nat.mod_lt (x + k) ha
    by_cases h : (x + k) % a + 1 < a
    · obtain ⟨e1, e2⟩ := (Nat.div_mod_unique ha (a := x + (k + 1)) (d := (x + k) / a)
        (c := (x + k) % a + 1)).2 ⟨by omega, h⟩
      rw [rH_lt H r _ h hy]
      exact sq_congr (by rw [e1]) e2.symm rfl
    · obtain ⟨e1, e2⟩ := (Nat.div_mod_unique ha (a := x + (k + 1)) (d := (x + k) / a + 1)
        (c := 0)).2 ⟨by rw [Nat.mul_add]; omega, ha⟩
      rw [rH_eq H r _ h2 (by omega) hy]
      refine sq_congr ?_ e2.symm rfl
      rw [e1, pow_succ', Perm.mul_apply]

lemma uH_pow (j : ι) {x : ℕ} (hx : x < a) (y : ℕ) (hy : y < c) :
    (uH H r u ^ y) (sq j hx H.hc) = sq j hx hy := by
  induction y with
  | zero => rfl
  | succ y ih => rw [pow_succ', Perm.mul_apply, ih (Nat.lt_of_succ_lt hy), uH_lt H r u j hx hy]

/-- the first column vector of the matrix -/
lemma rH_pow_a (j : ι) : (rH H r ^ a) (sq j H.ha H.hc) = sq (r j) H.ha H.hc := by
  rw [rH_pow]
  refine sq_congr ?_ ?_ rfl
  · rw [Nat.zero_add, Nat.div_self H.ha, pow_one]
  · rw [Nat.zero_add, Nat.mod_self]

/-- the second column vector of the matrix -/
lemma uH_pow_c (j : ι) :
    (uH H r u ^ c) ((rH H r ^ b) (sq j H.ha H.hc)) = sq (u j) H.ha H.hc := by
  have h1 : (rH H r ^ b) (sq j H.ha H.hc) = sq j H.hb H.hc := by
    rw [rH_pow]
    refine sq_congr ?_ ?_ rfl
    · rw [Nat.zero_add, Nat.div_eq_of_lt H.hb]; rfl
    · rw [Nat.zero_add, Nat.mod_eq_of_lt H.hb]
  have hc := H.hc
  obtain ⟨d, hd⟩ : ∃ d, c = d + 1 := ⟨c - 1, by omega⟩
  have h2 : (uH H r u ^ c) (sq j H.hb H.hc) =
      uH H r u ((uH H r u ^ d) (sq j H.hb H.hc)) := by
    conv_lhs => rw [show uH H r u ^ c = uH H r u ^ (d + 1) by rw [← hd]]
    rw [pow_succ', Perm.mul_apply]
  rw [h1, h2, uH_pow H r u j H.hb d (by omega), uH_ge H r u j H.hb (by omega) hd.symm le_rfl]
  exact sq_congr rfl (Nat.sub_self b) rfl

/-! ### The zero -/

lemma rH_inv (j : ι) {x y : ℕ} (hx : x < a) (hy : y < c) : (rH H r)⁻¹ (sq j hx hy) =
    if x = 0 then sq (r⁻¹ j) (Nat.sub_lt H.ha one_pos) hy else
      sq j (lt_of_le_of_lt (Nat.sub_le x 1) hx) hy := rfl

lemma uH_inv (j : ι) {x y : ℕ} (hx : x < a) (hy : y < c) : (uH H r u)⁻¹ (sq j hx hy) =
    if y = 0 then if h : x + b < a then sq (u⁻¹ j) h (Nat.sub_lt H.hc one_pos) else
      sq (r (u⁻¹ j)) (show x + b - a < a by have := H.hb; omega) (Nat.sub_lt H.hc one_pos)
    else sq j hx (lt_of_le_of_lt (Nat.sub_le y 1) hy) := rfl

/-- **the zero is at the corners of the period lattice only** -/
lemma sing_H (j : ι) {x y : ℕ} (hx : x < a) (hy : y < c) :
    Sing (rH H r) (uH H r u) (sq j hx hy) ↔ x = 0 ∧ y = 0 ∧ Sing r u j := by
  have hb := H.hb; have ha := H.ha; have hc := H.hc
  unfold Sing
  rw [rH_inv, uH_inv]
  by_cases hx0 : x = 0 <;> by_cases hy0 : y = 0
  · subst hx0; subst hy0
    simp only [↓reduceIte, true_and, Nat.zero_add, hb, ↓reduceDIte]
    rw [uH_inv, rH_inv]
    by_cases hb0 : b = 0
    · subst hb0
      have h1 : a - 1 < a := by omega
      simp only [↓reduceIte, h1, Nat.add_zero, ↓reduceDIte, ne_eq, sq_inj, and_self, and_true]
    · have h1 : ¬ (a - 1 + b < a) := by omega
      have h2 : a - 1 + b - a = b - 1 := by omega
      simp only [↓reduceIte, h1, ↓reduceDIte, ne_eq, sq_inj, h2, and_self, and_true, hb0]
      exact not_congr ⟨fun h => by rw [← h, ia], fun h => by rw [h, ai]⟩
  · subst hx0
    simp only [↓reduceIte, hy0, false_and, and_false, iff_false, not_not, ne_eq]
    rw [uH_inv, rH_inv]
    simp only [hy0, ↓reduceIte]
  · subst hy0
    simp only [↓reduceIte, hx0, false_and, iff_false, not_not, ne_eq]
    rw [uH_inv]
    simp only [↓reduceIte]
    by_cases h1 : x + b < a
    · have h2 : x - 1 + b < a := by omega
      simp only [h1, h2, ↓reduceDIte]
      rw [rH_inv]
      have h3 : ¬ (x + b = 0) := by omega
      simp only [h3, ↓reduceIte]
      exact sq_congr rfl (by omega) rfl
    · by_cases h2 : x - 1 + b < a
      · simp only [h1, h2, ↓reduceDIte]
        rw [rH_inv]
        have h3 : x + b - a = 0 := by omega
        simp only [h3, ↓reduceIte, ia]
        exact sq_congr rfl (by omega) rfl
      · simp only [h1, h2, ↓reduceDIte]
        rw [rH_inv]
        have h3 : ¬ (x + b - a = 0) := by omega
        simp only [h3, ↓reduceIte]
        exact sq_congr rfl (by omega) rfl
  · simp only [hx0, hy0, ↓reduceIte, false_and, iff_false, not_not, ne_eq]
    rw [uH_inv, rH_inv]
    simp only [hx0, hy0, ↓reduceIte]

/-! ### Walks and the period lattice -/

/-- the matrix on holonomies -/
def matH (a b c : ℕ) (v : ℤ × ℤ) : ℤ × ℤ := (a * v.1 + b * v.2, c * v.2)

/-- the matrix as a homomorphism -/
def matHom (a b c : ℕ) : ℤ × ℤ →+ ℤ × ℤ where
  toFun := matH a b c
  map_zero' := by simp [matH]
  map_add' v w := by ext <;> simp [matH] <;> ring

lemma walk_rpow {r u : Perm ι} (i : ι) (k : ℕ) : Walk r u i ((r ^ k) i) ((k : ℤ), 0) := by
  induction k with
  | zero => exact Walk.refl
  | succ k ih =>
    rw [pow_succ', Perm.mul_apply]
    convert ih.right using 1; ext <;> simp

lemma walk_upow {r u : Perm ι} (i : ι) (k : ℕ) : Walk r u i ((u ^ k) i) (0, (k : ℤ)) := by
  induction k with
  | zero => exact Walk.refl
  | succ k ih =>
    rw [pow_succ', Perm.mul_apply]
    convert ih.up using 1; ext <;> simp

/-- **a walk below gives a walk above** -/
lemma walk_H {i j : ι} {v : ℤ × ℤ} (h : Walk r u i j v) :
    Walk (rH H r) (uH H r u) (sq i H.ha H.hc) (sq j H.ha H.hc) (matH a b c v) := by
  have hr : ∀ j, Walk (rH H r) (uH H r u) (sq j H.ha H.hc) (sq (r j) H.ha H.hc) ((a : ℤ), 0) :=
    fun j => by
      have := walk_rpow (r := rH H r) (u := uH H r u) (sq j H.ha H.hc) a
      rwa [rH_pow_a] at this
  have hu : ∀ j, Walk (rH H r) (uH H r u) (sq j H.ha H.hc) (sq (u j) H.ha H.hc)
      ((b : ℤ), (c : ℤ)) := fun j => by
    have h1 := walk_rpow (r := rH H r) (u := uH H r u) (sq j H.ha H.hc) b
    have h2 := walk_upow (r := rH H r) (u := uH H r u) ((rH H r ^ b) (sq j H.ha H.hc)) c
    rw [uH_pow_c] at h2
    convert h1.trans h2 using 1; ext <;> simp
  induction h with
  | refl => convert Walk.refl using 1; simp [matH]
  | right _ ih => convert ih.trans (hr _) using 1; ext <;> simp [matH]; ring
  | @left j v _ ih =>
    have := (hr (r⁻¹ j)).symm
    rw [ai] at this
    convert ih.trans this using 1; ext <;> simp [matH]; ring
  | up _ ih => convert ih.trans (hu _) using 1; ext <;> simp [matH] <;> ring
  | @down j v _ ih =>
    have := (hu (u⁻¹ j)).symm
    rw [ai] at this
    convert ih.trans this using 1; ext <;> simp [matH] <;> ring

lemma walk_cell (j : ι) {x y : ℕ} (hx : x < a) (hy : y < c) :
    Walk (rH H r) (uH H r u) (sq j H.ha H.hc) (sq j hx hy) ((x : ℤ), (y : ℤ)) := by
  have h1 := walk_rpow (r := rH H r) (u := uH H r u) (sq j H.ha H.hc) x
  have h3 : (rH H r ^ x) (sq j H.ha H.hc) = sq j hx H.hc := by
    rw [rH_pow]
    refine sq_congr ?_ ?_ rfl
    · rw [Nat.zero_add, Nat.div_eq_of_lt hx]; rfl
    · rw [Nat.zero_add, Nat.mod_eq_of_lt hx]
  have h2 := walk_upow (r := rH H r) (u := uH H r u) (sq j hx H.hc) y
  rw [uH_pow H r u j hx y hy] at h2
  rw [h3] at h1
  convert h1.trans h2 using 1; ext <;> simp

/-- **a walk above comes from a walk below** -/
lemma walk_H' {i : ι} {q : HSq ι a c} {v : ℤ × ℤ}
    (h : Walk (rH H r) (uH H r u) (sq i H.ha H.hc) q v) :
    ∃ v', Walk r u i q.1.1 v' ∧ v = ((q.1.2.1 : ℤ), (q.1.2.2 : ℤ)) + matH a b c v' := by
  have ha := H.ha; have hb := H.hb; have hc := H.hc
  induction h with
  | refl => exact ⟨0, Walk.refl, by simp [sq, matH]; rfl⟩
  | @right q v _ ih =>
    obtain ⟨v', hw, e⟩ := ih
    obtain ⟨j, x, y, hx, hy, rfl⟩ := exists_sq q
    simp only [sq] at hw e
    by_cases h : x + 1 < a
    · rw [rH_lt H r j h hy]
      refine ⟨v', hw, ?_⟩
      rw [e]; ext <;> simp [sq, matH]; ring
    · rw [rH_eq H r j hx (by omega) hy]
      refine ⟨_, hw.right, ?_⟩
      have h1 : (x : ℤ) + 1 = a := by omega
      rw [e]; ext <;> simp [sq, matH]; linear_combination h1
  | @left q v _ ih =>
    obtain ⟨v', hw, e⟩ := ih
    obtain ⟨j, x, y, hx, hy, rfl⟩ := exists_sq q
    simp only [sq] at hw e
    rw [rH_inv]
    by_cases h : x = 0
    · subst h
      simp only [↓reduceIte]
      refine ⟨_, hw.left, ?_⟩
      have h1 : ((a - 1 : ℕ) : ℤ) = a - 1 := by omega
      rw [e]; ext
      · simp [sq, matH, h1]; ring
      · simp [sq, matH]
    · simp only [h, ↓reduceIte]
      refine ⟨v', hw, ?_⟩
      have h1 : ((x - 1 : ℕ) : ℤ) = x - 1 := by omega
      rw [e]; ext
      · simp [sq, matH, h1]; ring
      · simp [sq, matH]
  | @up q v _ ih =>
    obtain ⟨v', hw, e⟩ := ih
    obtain ⟨j, x, y, hx, hy, rfl⟩ := exists_sq q
    simp only [sq] at hw e
    by_cases h : y + 1 < c
    · rw [uH_lt H r u j hx h]
      refine ⟨v', hw, ?_⟩
      rw [e]; ext <;> simp [sq, matH]; ring
    · have h1 : (y : ℤ) + 1 = c := by omega
      by_cases h2 : b ≤ x
      · rw [uH_ge H r u j hx hy (by omega) h2]
        refine ⟨_, hw.up, ?_⟩
        have h3 : ((x - b : ℕ) : ℤ) = x - b := by omega
        rw [e]; ext
        · simp [sq, matH, h3]; ring
        · simp [sq, matH]; linear_combination h1
      · rw [uH_lt_b H r u j hx hy (by omega) (by omega)]
        refine ⟨_, hw.left.up, ?_⟩
        have h3 : ((x + a - b : ℕ) : ℤ) = x + a - b := by omega
        rw [e]; ext
        · simp [sq, matH, h3]; ring
        · simp [sq, matH]; linear_combination h1
  | @down q v _ ih =>
    obtain ⟨v', hw, e⟩ := ih
    obtain ⟨j, x, y, hx, hy, rfl⟩ := exists_sq q
    simp only [sq] at hw e
    rw [uH_inv]
    have h1 : ((c - 1 : ℕ) : ℤ) = c - 1 := by omega
    by_cases h : y = 0
    · subst h
      simp only [↓reduceIte]
      by_cases h2 : x + b < a
      · simp only [h2, ↓reduceDIte]
        refine ⟨_, hw.down, ?_⟩
        rw [e]; ext
        · simp [sq, matH]; ring
        · simp [sq, matH, h1]; ring
      · simp only [h2, ↓reduceDIte]
        refine ⟨_, hw.down.right, ?_⟩
        have h3 : ((x + b - a : ℕ) : ℤ) = x + b - a := by omega
        rw [e]; ext
        · simp [sq, matH, h3]; ring
        · simp [sq, matH, h1]; ring
    · simp only [h, ↓reduceIte]
      refine ⟨v', hw, ?_⟩
      have h1 : ((y - 1 : ℕ) : ℤ) = y - 1 := by omega
      rw [e]; ext
      · simp [sq, matH]
      · simp [sq, matH, h1]; ring

/-- **the period lattice is multiplied by the matrix** -/
theorem lattice_H : lattice (rH H r) (uH H r u) = (lattice r u).map (matHom a b c) := by
  unfold lattice
  rw [AddMonoidHom.map_closure]
  congr 1
  ext v
  constructor
  · rintro ⟨q, hq⟩
    obtain ⟨j, x, y, hx, hy, rfl⟩ := exists_sq q
    have h1 := walk_cell H r u j hx hy
    have h2 := (h1.trans hq).trans h1.symm
    obtain ⟨v', hv', e⟩ := walk_H' H r u h2
    refine ⟨v', ⟨j, hv'⟩, ?_⟩
    have e' : v = matH a b c v' := by
      have e1 : v = ((x : ℤ), (y : ℤ)) + v + -((x : ℤ), (y : ℤ)) := by abel
      rw [e1, e]; simp [sq]
    exact e'.symm
  · rintro ⟨v', ⟨j, hv'⟩, rfl⟩
    exact ⟨_, walk_H H r u hv'⟩

/-- **the enlarged surface is in `H(2)` if and only if the first is** -/
theorem isH2_H : IsH2 (rH H r) (uH H r u) ↔ IsH2 r u := by
  have h1 : {q | Sing (rH H r) (uH H r u) q} =
      (fun j => sq j H.ha H.hc) '' {j | Sing r u j} := by
    ext q
    obtain ⟨j, x, y, hx, hy, rfl⟩ := exists_sq q
    rw [Set.mem_ofPred_eq, sing_H]
    constructor
    · rintro ⟨rfl, rfl, h⟩; exact ⟨j, h, rfl⟩
    · rintro ⟨i, hi, e⟩
      obtain ⟨rfl, rfl, rfl⟩ := sq_inj.1 e
      exact ⟨rfl, rfl, hi⟩
  have h2 : {q | Sing (rH H r) (uH H r u) q}.ncard = {j | Sing r u j}.ncard := by
    rw [h1, Set.ncard_image_of_injective]
    exact fun i j e => (sq_inj.1 e).1
  unfold IsH2
  rw [h2]
  refine and_congr_left fun _ => ⟨fun h i j => ?_, fun h p q => ?_⟩
  · obtain ⟨v, hv⟩ := h (sq i H.ha H.hc) (sq j H.ha H.hc)
    obtain ⟨v', hv', -⟩ := walk_H' H r u hv
    exact ⟨v', hv'⟩
  · obtain ⟨i, x, y, hx, hy, rfl⟩ := exists_sq p
    obtain ⟨j, x', y', hx', hy', rfl⟩ := exists_sq q
    obtain ⟨v, hv⟩ := h i j
    exact ⟨_, ((walk_cell H r u i hx hy).symm.trans (walk_H H r u hv)).trans
      (walk_cell H r u j hx' hy')⟩

/-! ### The sums `S` and `P` -/

lemma rH_pow_iff (k : ℕ) (j : ι) {x y : ℕ} (hx : x < a) (hy : y < c) :
    (rH H r ^ k) (sq j hx hy) = sq j hx hy ↔ a ∣ k ∧ (r ^ (k / a)) j = j := by
  have ha := H.ha
  rw [rH_pow, sq_inj]
  have key : ∀ d, (x + a * d) / a = d ∧ (x + a * d) % a = x := fun d =>
    (Nat.div_mod_unique ha).2 ⟨by ring, hx⟩
  constructor
  · rintro ⟨h1, h2, -⟩
    have h3 : a ∣ k := by
      have h4 := Nat.div_add_mod (x + k) a
      rw [h2] at h4
      exact ⟨(x + k) / a, by omega⟩
    obtain ⟨d, rfl⟩ := h3
    rw [(key d).1] at h1
    exact ⟨dvd_mul_right _ _, by rwa [Nat.mul_div_cancel_left _ ha]⟩
  · rintro ⟨⟨d, rfl⟩, h2⟩
    rw [Nat.mul_div_cancel_left _ ha] at h2
    exact ⟨by rw [(key d).1, h2], (key d).2, rfl⟩

lemma periodic_iff {r : Perm ι} {k : ℕ} {j : ι} : IsPeriodicPt r k j ↔ (r ^ k) j = j := by
  unfold IsPeriodicPt IsFixedPt; rw [Perm.iterate_eq_pow]

/-- "the choices multiply horizontal lengths by `u`" (tex 5948–5949) -/
lemma period_H (j : ι) {x y : ℕ} (hx : x < a) (hy : y < c) :
    minimalPeriod (rH H r) (sq j hx hy) = a * minimalPeriod r j := by
  have ha := H.ha
  refine Nat.dvd_antisymm ?_ ?_
  · refine IsPeriodicPt.minimalPeriod_dvd (periodic_iff.2 ((rH_pow_iff H r _ j hx hy).2
      ⟨dvd_mul_right _ _, ?_⟩))
    rw [Nat.mul_div_cancel_left _ ha]
    exact periodic_iff.1 (isPeriodicPt_minimalPeriod r j)
  · obtain ⟨⟨d, hd⟩, h2⟩ := (rH_pow_iff H r _ j hx hy).1
      (periodic_iff.1 (isPeriodicPt_minimalPeriod (rH H r) (sq j hx hy)))
    rw [hd, Nat.mul_div_cancel_left _ ha] at h2
    rw [hd]
    exact Nat.mul_dvd_mul_left a (IsPeriodicPt.minimalPeriod_dvd (periodic_iff.2 h2))

/-- a positive power fixes every square -/
lemma exists_pow_one [Finite ι] (r : Perm ι) : ∃ P, 0 < P ∧ r ^ P = 1 :=
  ⟨orderOf r, orderOf_pos r, pow_orderOf_eq_one r⟩

lemma low_H [Finite ι] (j : ι) {x y : ℕ} (hx : x < a) (hy : y < c) :
    Low (rH H r) (uH H r u) (sq j hx hy) ↔ y = 0 ∧ Low r u j := by
  have ha := H.ha
  unfold Low
  simp only [rH_pow, sing_H]
  constructor
  · rintro ⟨k, -, h2, h3⟩; exact ⟨h2, _, h3⟩
  · rintro ⟨h2, k, h3⟩
    obtain ⟨P, hP, hP1⟩ := exists_pow_one r
    have h4 : x ≤ a * (k + P) := hx.le.trans (Nat.le_mul_of_pos_right a (by omega))
    refine ⟨a * (k + P) - x, ?_, h2, ?_⟩
    · rw [Nat.add_sub_cancel' h4, Nat.mul_mod_right]
    · rw [Nat.add_sub_cancel' h4, Nat.mul_div_cancel_left _ ha, pow_add, hP1, mul_one]
      exact h3

lemma gap_spec [Finite ι] {r u : Perm ι} {j : ι} (hj : Sing r u j) :
    0 < gap r u j ∧ Sing r u ((r ^ gap r u j) j) := by
  obtain ⟨P, hP, hP1⟩ := exists_pow_one r
  exact Nat.sInf_mem (s := {k | 0 < k ∧ Sing r u ((r ^ k) j)}) ⟨P, hP, by rw [hP1]; exact hj⟩

lemma gap_H [Finite ι] (j : ι) (hj : Sing r u j) :
    gap (rH H r) (uH H r u) (sq j H.ha H.hc) = a * gap r u j := by
  have ha := H.ha
  have h1 : {k | 0 < k ∧ Sing (rH H r) (uH H r u) ((rH H r ^ k) (sq j H.ha H.hc))} =
      {k | 0 < k ∧ a ∣ k ∧ Sing r u ((r ^ (k / a)) j)} := by
    ext k
    simp only [Set.mem_ofPred_eq, rH_pow, sing_H, Nat.zero_add, true_and, Nat.dvd_iff_mod_eq_zero]
  unfold gap
  rw [h1]
  obtain ⟨g1, g2⟩ := gap_spec hj
  refine le_antisymm (Nat.sInf_le ⟨Nat.mul_pos ha g1, dvd_mul_right _ _, ?_⟩) ?_
  · rw [Nat.mul_div_cancel_left _ ha]; exact g2
  · refine le_csInf ⟨a * gap r u j, Nat.mul_pos ha g1, dvd_mul_right _ _, ?_⟩ ?_
    · rw [Nat.mul_div_cancel_left _ ha]; exact g2
    · rintro k ⟨k1, ⟨d, rfl⟩, k3⟩
      rw [Nat.mul_div_cancel_left _ ha] at k3
      exact Nat.mul_le_mul_left a (Nat.sInf_le ⟨Nat.pos_of_mul_pos_left k1, k3⟩)

lemma oneCyl_H : OneCyl (rH H r) (uH H r u) ↔ OneCyl r u := by
  have ha := H.ha
  constructor
  · intro h i j hi hj
    obtain ⟨k, hk⟩ := h (sq i H.ha H.hc) (sq j H.ha H.hc) ((sing_H H r u i _ _).2 ⟨rfl, rfl, hi⟩)
      ((sing_H H r u j _ _).2 ⟨rfl, rfl, hj⟩)
    rw [rH_pow, sq_inj] at hk
    exact ⟨_, hk.1⟩
  · intro h p q hp hq
    obtain ⟨i, x, y, hx, hy, rfl⟩ := exists_sq p
    obtain ⟨j, x', y', hx', hy', rfl⟩ := exists_sq q
    obtain ⟨rfl, rfl, hi⟩ := (sing_H H r u i _ _).1 hp
    obtain ⟨rfl, rfl, hj⟩ := (sing_H H r u j _ _).1 hq
    obtain ⟨k, hk⟩ := h i j hi hj
    refine ⟨a * k, ?_⟩
    rw [rH_pow, sq_inj]
    exact ⟨by rw [Nat.zero_add, Nat.mul_div_cancel_left _ ha, hk],
      by rw [Nat.zero_add, Nat.mul_mod_right], rfl⟩

/-- the squares as a product -/
def eqH : ι × Fin a × Fin c ≃ HSq ι a c where
  toFun q := sq q.1 q.2.1.2 q.2.2.2
  invFun q := (q.1.1, ⟨q.1.2.1, q.2.1⟩, ⟨q.1.2.2, q.2.2⟩)
  left_inv _ := rfl
  right_inv _ := rfl

/-- the squares of the enlarged surface are finitely many -/
def fintypeH [Fintype ι] : Fintype (HSq ι a c) := Fintype.ofEquiv _ eqH

lemma card_H [Fintype ι] [Fintype (HSq ι a c)] :
    Fintype.card (HSq ι a c) = Fintype.card ι * (a * c) := by
  rw [← Fintype.card_congr (eqH (ι := ι) (a := a) (c := c))]; simp

/-- a sum over the squares with `y = 0` -/
lemma sum_H [Fintype ι] [Fintype (HSq ι a c)] (hc : 0 < c) (f : ι → ℝ) (s : ι → Prop)
    [DecidablePred s] (F : HSq ι a c → ℝ)
    (hF : ∀ j x y (hx : x < a) (hy : y < c), F (sq j hx hy) = if y = 0 ∧ s j then f j else 0) :
    ∑ q, F q = a * ∑ j, if s j then f j else 0 := by
  rw [← (eqH (ι := ι) (a := a) (c := c)).sum_comp, Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Fintype.sum_prod_type]
  have h1 : ∀ x : Fin a, ∑ y : Fin c, F (eqH (j, x, y)) = if s j then f j else 0 := fun x => by
    have h2 : ∀ y : Fin c, F (eqH (j, x, y)) =
        if y = ⟨0, hc⟩ then (if s j then f j else 0) else 0 :=
      fun y => by
        refine (hF j x y x.2 y.2).trans ?_
        by_cases hy : (y : ℕ) = 0
        · have : y = ⟨0, hc⟩ := Fin.ext hy
          simp [hy, this]
        · have : ¬ (y = ⟨0, hc⟩) := fun e => hy (congrArg Fin.val e)
          simp [hy, this]
    rw [Finset.sum_congr rfl fun y _ => h2 y, Finset.sum_ite_eq' Finset.univ,
        ite_eq_left (Finset.mem_univ _)]
  rw [Finset.sum_congr rfl fun x _ => h1 x]
  simp

/-- **`S` is divided by `a²`** -/
theorem sumS_H [Fintype ι] [Fintype (HSq ι a c)] :
    sumS (rH H r) (uH H r u) = ((a : ℝ)⁻¹) ^ 2 * sumS r u := by
  classical
  have ha : (a : ℝ) ≠ 0 := Nat.cast_ne_zero.2 H.ha.ne'
  unfold sumS
  rw [sum_H H.hc (fun j => ((a : ℝ)⁻¹) ^ 3 * ((minimalPeriod r j : ℝ)⁻¹) ^ 3) (Low r u) _
    fun j x y hx hy => ?_]
  · rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs
    · field_simp
    · simp
  · rw [period_H]
    refine if_congr (low_H H r u j hx hy) ?_ rfl
    push_cast
    rw [mul_inv, mul_pow]

/-- **`P` is divided by `a²`** -/
theorem sumP_H [Fintype ι] [Fintype (HSq ι a c)] :
    sumP (rH H r) (uH H r u) = ((a : ℝ)⁻¹) ^ 2 * sumP r u := by
  classical
  unfold sumP
  by_cases h1 : OneCyl r u
  · rw [ite_eq_left h1, ite_eq_left ((oneCyl_H H r u).2 h1), Finset.mul_sum]
    rw [← (eqH (ι := ι) (a := a) (c := c)).sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j _ => ?_
    have h2 : ∀ z : Fin a × Fin c, z ≠ (⟨0, H.ha⟩, ⟨0, H.hc⟩) →
        (if Sing (rH H r) (uH H r u) (eqH (j, z)) then
          (((minimalPeriod (rH H r) (eqH (j, z)) - gap (rH H r) (uH H r u) (eqH (j, z)) : ℕ) :
            ℝ)⁻¹) ^ 2 else 0) = 0 := fun z hz => by
      refine ite_eq_right fun hs => hz ?_
      obtain ⟨e1, e2, -⟩ := (sing_H H r u j z.1.2 z.2.2).1 hs
      exact Prod.ext (Fin.ext e1) (Fin.ext e2)
    rw [Fintype.sum_eq_single _ h2]
    change (if Sing (rH H r) (uH H r u) (sq j H.ha H.hc) then
      (((minimalPeriod (rH H r) (sq j H.ha H.hc) - gap (rH H r) (uH H r u) (sq j H.ha H.hc) : ℕ) :
        ℝ)⁻¹) ^ 2 else 0) = _
    by_cases hj : Sing r u j
    · rw [ite_eq_left hj, ite_eq_left ((sing_H H r u j _ _).2 ⟨rfl, rfl, hj⟩), period_H,
          gap_H H r u j hj,
        ← Nat.mul_sub, Nat.cast_mul, mul_inv, mul_pow]
    · rw [ite_eq_right hj, ite_eq_right fun h => hj ((sing_H H r u j _ _).1 h).2.2, mul_zero]
  · rw [ite_eq_right h1, ite_eq_right fun h => h1 ((oneCyl_H H r u).1 h), mul_zero]

end H

end Sq
end RationalBilliards
