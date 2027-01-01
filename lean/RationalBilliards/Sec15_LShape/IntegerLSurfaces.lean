/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec15_LShape.SquareTiled
import RationalBilliards.Sec15_LShape.DiagramsAndOrbits

/-!
# Section 15.4: the integer L-shaped surfaces

For `0 < p < w`, `0 < h`, `0 < k` the integer L-shaped surface has the squares `(x, y)` with
`x < w`, `y < h` or `x < p`, `y < h + k`, opposite sides glued. It lies in `H(2)` (`Sq.isH2_L`) and
comes from an L-shaped table (`Sq.IsModel`, tex 5975–5980); every orbit that Lemma 15.10 names has
such a model (`Sq.lModels`).
-/

open Set Function Equiv

namespace RationalBilliards
namespace Sq

section L

variable {w p h k : ℕ}

/-- the squares of the L-shaped surface -/
def InL (w p h k : ℕ) (z : ℕ × ℕ) : Prop := (z.1 < w ∧ z.2 < h) ∨ (z.1 < p ∧ z.2 < h + k)

/-- the squares of the L-shaped surface, as a type -/
abbrev LSq (w p h k : ℕ) : Type := {z : ℕ × ℕ // InL w p h k z}

/-- (D) the parameters of an L-shaped surface -/
structure Valid (w p h k : ℕ) : Prop where
  hp : 0 < p
  hpw : p < w
  hh : 0 < h
  hk : 0 < k

variable (v : Valid w p h k)

/-- right -/
def rL : Perm (LSq w p h k) where
  toFun z := ⟨(if z.1.1 + 1 < (if z.1.2 < h then w else p) then z.1.1 + 1 else 0, z.1.2), by
    obtain ⟨⟨x, y⟩, hz⟩ := z
    have := v.hp; have := v.hpw
    simp only [InL] at hz ⊢
    split_ifs <;> omega⟩
  invFun z := ⟨(if z.1.1 = 0 then (if z.1.2 < h then w else p) - 1 else z.1.1 - 1, z.1.2), by
    obtain ⟨⟨x, y⟩, hz⟩ := z
    have := v.hp; have := v.hpw
    simp only [InL] at hz ⊢
    split_ifs <;> omega⟩
  left_inv z := by
    obtain ⟨⟨x, y⟩, hz⟩ := z
    have := v.hp; have := v.hpw
    simp only [InL] at hz
    refine Subtype.ext (Prod.ext ?_ rfl)
    by_cases hy : y < h
    · by_cases hx : x + 1 < w <;> simp only [hy, hx, Nat.add_one_ne_zero, ↓reduceIte] <;>
        first | omega | (split_ifs <;> omega)
    · by_cases hx : x + 1 < p <;> simp only [hy, hx, Nat.add_one_ne_zero, ↓reduceIte] <;>
        first | omega | (split_ifs <;> omega)
  right_inv z := by
    obtain ⟨⟨x, y⟩, hz⟩ := z
    have := v.hp; have := v.hpw
    simp only [InL] at hz
    refine Subtype.ext (Prod.ext ?_ rfl)
    by_cases hy : y < h <;> simp only [hy, ↓reduceIte] <;> split_ifs <;> omega

/-- up -/
def uL : Perm (LSq w p h k) where
  toFun z := ⟨(z.1.1, if z.1.2 + 1 < (if z.1.1 < p then h + k else h) then z.1.2 + 1 else 0), by
    obtain ⟨⟨x, y⟩, hz⟩ := z
    have := v.hh; have := v.hk; have := v.hpw
    simp only [InL] at hz ⊢
    split_ifs <;> omega⟩
  invFun z := ⟨(z.1.1, if z.1.2 = 0 then (if z.1.1 < p then h + k else h) - 1 else z.1.2 - 1), by
    obtain ⟨⟨x, y⟩, hz⟩ := z
    have := v.hh; have := v.hk; have := v.hpw
    simp only [InL] at hz ⊢
    split_ifs <;> omega⟩
  left_inv z := by
    obtain ⟨⟨x, y⟩, hz⟩ := z
    have := v.hh; have := v.hk; have := v.hpw
    simp only [InL] at hz
    refine Subtype.ext (Prod.ext rfl ?_)
    by_cases hx : x < p
    · by_cases hy : y + 1 < h + k <;> simp only [hy, hx, Nat.add_one_ne_zero, ↓reduceIte] <;>
        first | omega | (split_ifs <;> omega)
    · by_cases hy : y + 1 < h <;> simp only [hy, hx, Nat.add_one_ne_zero, ↓reduceIte] <;>
        first | omega | (split_ifs <;> omega)
  right_inv z := by
    obtain ⟨⟨x, y⟩, hz⟩ := z
    have := v.hh; have := v.hk; have := v.hpw
    simp only [InL] at hz
    refine Subtype.ext (Prod.ext rfl ?_)
    by_cases hx : x < p <;> simp only [hx, ↓reduceIte] <;> split_ifs <;> omega

lemma rL_val (z : LSq w p h k) : (rL v z).1 =
    (if z.1.1 + 1 < (if z.1.2 < h then w else p) then z.1.1 + 1 else 0, z.1.2) := rfl
lemma uL_val (z : LSq w p h k) : (uL v z).1 =
    (z.1.1, if z.1.2 + 1 < (if z.1.1 < p then h + k else h) then z.1.2 + 1 else 0) := rfl
lemma rL_inv (z : LSq w p h k) : ((rL v)⁻¹ z).1 =
    (if z.1.1 = 0 then (if z.1.2 < h then w else p) - 1 else z.1.1 - 1, z.1.2) := rfl
lemma uL_inv (z : LSq w p h k) : ((uL v)⁻¹ z).1 =
    (z.1.1, if z.1.2 = 0 then (if z.1.1 < p then h + k else h) - 1 else z.1.2 - 1) := rfl

/-- the squares with the zero at the lower left corner -/
lemma sing_L (z : LSq w p h k) :
    Sing (rL v) (uL v) z ↔ z.1 = (0, 0) ∨ z.1 = (0, h) ∨ z.1 = (p, 0) := by
  unfold Sing
  rw [Ne, Subtype.ext_iff, uL_inv, rL_inv, rL_inv, uL_inv]
  obtain ⟨⟨x, y⟩, hz⟩ := z
  have := v.hp; have := v.hpw; have := v.hh; have := v.hk
  simp only [InL] at hz
  simp only [Prod.mk.injEq]
  split_ifs <;> omega

/-! ### Walks -/

lemma Walk.trans {ι : Type} {r u : Perm ι} {i j l : ι} {a b : ℤ × ℤ} (h1 : Walk r u i j a)
    (h2 : Walk r u j l b) : Walk r u i l (a + b) := by
  induction h2 with
  | refl => rwa [add_zero]
  | right _ ih => rw [← add_assoc]; exact ih.right
  | left _ ih => rw [← add_sub_assoc]; exact ih.left
  | up _ ih => rw [← add_assoc]; exact ih.up
  | down _ ih => rw [← add_sub_assoc]; exact ih.down

lemma Walk.symm {ι : Type} {r u : Perm ι} {i j : ι} {a : ℤ × ℤ} (h : Walk r u i j a) :
    Walk r u j i (-a) := by
  induction h with
  | refl => rw [neg_zero]; exact Walk.refl
  | @right j v _ ih =>
    have h1 : Walk r u (r j) j (0 - (1, 0)) := by
      have := (Walk.refl (r := r) (u := u) (i := r j)).left; rwa [ia] at this
    convert h1.trans ih using 1; abel
  | @left j v _ ih =>
    have h1 : Walk r u (r⁻¹ j) j (0 + (1, 0)) := by
      have := (Walk.refl (r := r) (u := u) (i := r⁻¹ j)).right; rwa [ai] at this
    convert h1.trans ih using 1; abel
  | @up j v _ ih =>
    have h1 : Walk r u (u j) j (0 - (0, 1)) := by
      have := (Walk.refl (r := r) (u := u) (i := u j)).down; rwa [ia] at this
    convert h1.trans ih using 1; abel
  | @down j v _ ih =>
    have h1 : Walk r u (u⁻¹ j) j (0 + (0, 1)) := by
      have := (Walk.refl (r := r) (u := u) (i := u⁻¹ j)).up; rwa [ai] at this
    convert h1.trans ih using 1; abel

/-- along a row -/
lemma walk_row {y : ℕ} (h0 : InL w p h k (0, y)) (x : ℕ) (hx : InL w p h k (x, y)) :
    Walk (rL v) (uL v) ⟨(0, y), h0⟩ ⟨(x, y), hx⟩ ((x : ℤ), 0) := by
  induction x with
  | zero => exact Walk.refl
  | succ x ih =>
    have hx' : InL w p h k (x, y) := by simp only [InL] at hx ⊢; omega
    have h1 := (ih hx').right
    have h2 : rL v ⟨(x, y), hx'⟩ = ⟨(x + 1, y), hx⟩ := by
      refine Subtype.ext ?_
      rw [rL_val]
      have := v.hpw
      simp only [InL] at hx
      simp only [Prod.mk.injEq, and_true]
      split_ifs <;> omega
    rw [h2] at h1
    convert h1 using 1; ext <;> simp

/-- along a column -/
lemma walk_col {x : ℕ} (h0 : InL w p h k (x, 0)) (y : ℕ) (hy : InL w p h k (x, y)) :
    Walk (rL v) (uL v) ⟨(x, 0), h0⟩ ⟨(x, y), hy⟩ (0, (y : ℤ)) := by
  induction y with
  | zero => exact Walk.refl
  | succ y ih =>
    have hy' : InL w p h k (x, y) := by simp only [InL] at hy ⊢; omega
    have h1 := (ih hy').up
    have h2 : uL v ⟨(x, y), hy'⟩ = ⟨(x, y + 1), hy⟩ := by
      refine Subtype.ext ?_
      rw [uL_val]
      have := v.hpw; have := v.hk
      simp only [InL] at hy
      simp only [Prod.mk.injEq, true_and]
      split_ifs <;> omega
    rw [h2] at h1
    convert h1 using 1; ext <;> simp

include v in
lemma mem_zero : InL w p h k (0, 0) := Or.inl ⟨v.hp.trans v.hpw, v.hh⟩

lemma walk_from_zero (z : LSq w p h k) :
    ∃ a, Walk (rL v) (uL v) ⟨(0, 0), mem_zero v⟩ z a := by
  obtain ⟨⟨x, y⟩, hz⟩ := z
  have h0 : InL w p h k (x, 0) := by
    have := v.hpw; have := v.hh
    simp only [InL] at hz ⊢; omega
  exact ⟨_, (walk_row v (mem_zero v) x h0).trans (walk_col v h0 y hz)⟩

/-- **the integer L-shaped surface lies in `H(2)`** -/
theorem isH2_L : IsH2 (rL v) (uL v) := by
  refine ⟨fun i j => ?_, ?_⟩
  · obtain ⟨a, ha⟩ := walk_from_zero v i
    obtain ⟨b, hb⟩ := walk_from_zero v j
    exact ⟨_, ha.symm.trans hb⟩
  · have h1 : InL w p h k (0, h) := Or.inr ⟨v.hp, by have := v.hk; omega⟩
    have h2 : InL w p h k (p, 0) := Or.inl ⟨v.hpw, v.hh⟩
    have h3 : {j | Sing (rL v) (uL v) j} =
        {⟨(0, 0), mem_zero v⟩, ⟨(0, h), h1⟩, ⟨(p, 0), h2⟩} := by
      ext z
      rw [Set.mem_ofPred_eq, sing_L]
      simp only [mem_insert_iff, mem_singleton_iff, Subtype.ext_iff]
    have := v.hp; have := v.hh
    rw [h3, Set.ncard_eq_three]
    refine ⟨_, _, _, ?_, ?_, ?_, rfl⟩ <;> simp only [ne_eq, Subtype.ext_iff, Prod.mk.injEq]
        <;> omega

/-! ### The number of squares -/

/-- the squares as a finite set -/
def finL (w p h k : ℕ) : Finset (ℕ × ℕ) :=
  Finset.range w ×ˢ Finset.range h ∪ Finset.range p ×ˢ Finset.Ico h (h + k)

lemma mem_finL (hpw : p < w) (z : ℕ × ℕ) : z ∈ finL w p h k ↔ InL w p h k z := by
  simp only [finL, InL, Finset.mem_union, Finset.mem_product, Finset.mem_range, Finset.mem_Ico]
  omega

/-- the squares are finitely many -/
def fintypeL : Fintype (LSq w p h k) := Fintype.subtype (finL w p h k) (mem_finL v.hpw)

lemma card_L : @Fintype.card (LSq w p h k) (fintypeL v) = h * w + k * p := by
  have h1 : @Fintype.card (LSq w p h k) (fintypeL v) = (finL w p h k).card :=
    Fintype.subtype_card _ _
  rw [h1, finL, Finset.card_union_of_disjoint]
  · simp only [Finset.card_product, Finset.card_range, Nat.card_Ico, Nat.add_sub_cancel_left]
    ring
  · rw [Finset.disjoint_left]
    intro z h1 h2
    simp only [Finset.mem_product, Finset.mem_range, Finset.mem_Ico] at h1 h2
    omega

/-- (D) **the integer L-shaped surface** as a point of `Surf` -/
noncomputable def surfL : Surf := @ofPair _ (fintypeL v) _ _ (isH2_L v)

/-! ### The period lattice -/

/-- **"the widths can be coprime, so the four core periods generate `ℤ²`"** (tex 5985–5990) -/
theorem lattice_L (h1 : Nat.Coprime w p) (h2 : Nat.Coprime h k) :
    lattice (rL v) (uL v) = ⊤ := by
  have hp := v.hp; have hpw := v.hpw; have hh := v.hh; have hk := v.hk
  set Λ := lattice (rL v) (uL v) with hΛ
  have key : ∀ {i a}, Walk (rL v) (uL v) i i a → a ∈ Λ := fun {i a} h' =>
    AddSubgroup.subset_closure ⟨i, h'⟩
  -- the horizontal core periods
  have row : ∀ y W, (∀ x, InL w p h k (x, y) ↔ x < W) → 0 < W → ((W : ℤ), (0 : ℤ)) ∈ Λ := by
    intro y W hW hW0
    have h0 : InL w p h k (0, y) := (hW 0).2 hW0
    have h3 : InL w p h k (W - 1, y) := (hW _).2 (by omega)
    have h4 := (walk_row v h0 (W - 1) h3).right
    have h5 : rL v ⟨(W - 1, y), h3⟩ = ⟨(0, y), h0⟩ := by
      refine Subtype.ext ?_
      rw [rL_val]
      have a1 := hW W; have a2 := hW (W - 1)
      simp only [InL] at a1 a2
      simp only [Prod.mk.injEq, and_true]
      split_ifs <;> omega
    rw [h5] at h4
    convert key h4 using 1
    ext
    · simp; omega
    · simp
  have col : ∀ x H, (∀ y, InL w p h k (x, y) ↔ y < H) → 0 < H → ((0 : ℤ), (H : ℤ)) ∈ Λ := by
    intro x H hH hH0
    have h0 : InL w p h k (x, 0) := (hH 0).2 hH0
    have h3 : InL w p h k (x, H - 1) := (hH _).2 (by omega)
    have h4 := (walk_col v h0 (H - 1) h3).up
    have h5 : uL v ⟨(x, H - 1), h3⟩ = ⟨(x, 0), h0⟩ := by
      refine Subtype.ext ?_
      rw [uL_val]
      have a1 := hH H; have a2 := hH (H - 1)
      simp only [InL] at a1 a2
      simp only [Prod.mk.injEq, true_and]
      split_ifs <;> omega
    rw [h5] at h4
    convert key h4 using 1
    ext
    · simp
    · simp; omega
  have r1 : ((w : ℤ), (0 : ℤ)) ∈ Λ := row 0 w (fun x => by simp only [InL]; omega) (by omega)
  have r2 : ((p : ℤ), (0 : ℤ)) ∈ Λ := row h p (fun x => by simp only [InL]; omega) hp
  have c1 : ((0 : ℤ), ((h + k : ℕ) : ℤ)) ∈ Λ :=
    col 0 (h + k) (fun x => by simp only [InL]; omega) (by omega)
  have c2 : ((0 : ℤ), (h : ℤ)) ∈ Λ := col p h (fun x => by simp only [InL]; omega) hh
  have e1 : ((1 : ℤ), (0 : ℤ)) ∈ Λ := by
    obtain ⟨a, b, hab⟩ := (Nat.isCoprime_iff_coprime.2 h1 : IsCoprime (w : ℤ) p)
    have := Λ.add_mem (Λ.zsmul_mem r1 a) (Λ.zsmul_mem r2 b)
    convert this using 1
    ext <;> simp [← hab]
  have e2 : ((0 : ℤ), (1 : ℤ)) ∈ Λ := by
    obtain ⟨a, b, hab⟩ := (Nat.isCoprime_iff_coprime.2 h2 : IsCoprime (h : ℤ) k)
    have := Λ.add_mem (Λ.zsmul_mem c2 (a - b)) (Λ.zsmul_mem c1 b)
    convert this using 1
    ext
    · simp
    · simp; linear_combination -hab
  refine (AddSubgroup.eq_top_iff' _).2 fun a => ?_
  have := Λ.add_mem (Λ.zsmul_mem e1 a.1) (Λ.zsmul_mem e2 a.2)
  convert this using 1
  ext <;> simp

/-! ### The integral Weierstrass points -/

/-- the half-turn: it reverses the lower and the upper cylinder and exchanges the two ends of each
piece of their boundaries -/
def halfFun (w p h k : ℕ) (z : ℕ × ℕ) : ℕ × ℕ :=
  (if z.1 < p then p - 1 - z.1 else p + w - 1 - z.1,
    if z.2 < h then h - 1 - z.2 else 2 * h + k - 1 - z.2)

include v in
lemma halfFun_mem {z : ℕ × ℕ} (hz : InL w p h k z) : InL w p h k (halfFun w p h k z) := by
  obtain ⟨x, y⟩ := z
  have := v.hp; have := v.hpw; have := v.hh; have := v.hk
  simp only [InL, halfFun] at hz ⊢
  split_ifs <;> omega

lemma halfFun_invol {z : ℕ × ℕ} (hz : InL w p h k z) :
    halfFun w p h k (halfFun w p h k z) = z := by
  obtain ⟨x, y⟩ := z
  simp only [InL] at hz
  have e1 : (if (if x < p then p - 1 - x else p + w - 1 - x) < p then
      p - 1 - (if x < p then p - 1 - x else p + w - 1 - x) else
      p + w - 1 - (if x < p then p - 1 - x else p + w - 1 - x)) = x := by
    by_cases hx : x < p <;> simp only [hx, ↓reduceIte] <;> split_ifs <;> omega
  have e2 : (if (if y < h then h - 1 - y else 2 * h + k - 1 - y) < h then
      h - 1 - (if y < h then h - 1 - y else 2 * h + k - 1 - y) else
      2 * h + k - 1 - (if y < h then h - 1 - y else 2 * h + k - 1 - y)) = y := by
    by_cases hy : y < h <;> simp only [hy, ↓reduceIte] <;> split_ifs <;> omega
  exact Prod.ext e1 e2

/-- the half-turn as a permutation -/
def halfL : Perm (LSq w p h k) where
  toFun z := ⟨halfFun w p h k z.1, halfFun_mem v z.2⟩
  invFun z := ⟨halfFun w p h k z.1, halfFun_mem v z.2⟩
  left_inv z := Subtype.ext (halfFun_invol z.2)
  right_inv z := Subtype.ext (halfFun_invol z.2)

lemma halfL_val (z : LSq w p h k) : (halfL v z).1 = halfFun w p h k z.1 := rfl

/-- **it reverses both directions** -/
lemma isHalf_L : IsHalf (rL v) (uL v) (halfL v) := by
  have := v.hp; have := v.hpw; have := v.hh; have := v.hk
  constructor
  · rintro ⟨⟨x, y⟩, hz⟩
    refine Subtype.ext ?_
    rw [rL_inv, halfL_val, halfL_val, rL_val]
    simp only [InL] at hz
    simp only [halfFun, Prod.mk.injEq, and_true]
    by_cases hy : y < h <;> by_cases hx : x < p <;> simp only [hy, hx, ↓reduceIte] <;>
      split_ifs <;> omega
  · rintro ⟨⟨x, y⟩, hz⟩
    refine Subtype.ext ?_
    rw [uL_inv, halfL_val, halfL_val, uL_val]
    simp only [InL] at hz
    simp only [halfFun, Prod.mk.injEq, true_and]
    by_cases hy : y < h <;> by_cases hx : x < p <;> simp only [hy, hx, ↓reduceIte] <;>
      split_ifs <;> omega

/-- a half-turn is determined by the image of one square -/
lemma IsHalf.eq_of_apply {ι : Type} {r u : Perm ι} (hc : ∀ i j, ∃ a, Walk r u i j a) {σ τ : Perm ι}
    (hσ : IsHalf r u σ) (hτ : IsHalf r u τ) {i : ι} (h : σ i = τ i) : σ = τ := by
  refine Equiv.ext fun j => ?_
  obtain ⟨a, ha⟩ := hc i j
  induction ha with
  | refl => exact h
  | right _ ih => rw [hσ.1, hτ.1, ih]
  | left _ ih => rw [hσ.inv_r, hτ.inv_r, ih]
  | up _ ih => rw [hσ.2, hτ.2, ih]
  | down _ ih => rw [hσ.inv_u, hτ.inv_u, ih]

lemma pow_row {y : ℕ} (h0 : InL w p h k (0, y)) (x : ℕ) (hx : InL w p h k (x, y)) :
    (rL v ^ x) ⟨(0, y), h0⟩ = ⟨(x, y), hx⟩ := by
  induction x with
  | zero => rfl
  | succ x ih =>
    have hx' : InL w p h k (x, y) := by simp only [InL] at hx ⊢; omega
    rw [pow_succ', Perm.mul_apply, ih hx']
    refine Subtype.ext ?_
    rw [rL_val]
    have := v.hpw
    simp only [InL] at hx
    simp only [Prod.mk.injEq, and_true]
    split_ifs <;> omega

lemma pow_col {x : ℕ} (h0 : InL w p h k (x, 0)) (y : ℕ) (hy : InL w p h k (x, y)) :
    (uL v ^ y) ⟨(x, 0), h0⟩ = ⟨(x, y), hy⟩ := by
  induction y with
  | zero => rfl
  | succ y ih =>
    have hy' : InL w p h k (x, y) := by simp only [InL] at hy ⊢; omega
    rw [pow_succ', Perm.mul_apply, ih hy']
    refine Subtype.ext ?_
    rw [uL_val]
    have := v.hpw; have := v.hk
    simp only [InL] at hy
    simp only [Prod.mk.injEq, true_and]
    split_ifs <;> omega

/-- **the half-turn is unique**: a translation automorphism permutes the three corners at the zero;
their rows and columns have different lengths, so it fixes them -/
lemma half_unique {σ : Perm (LSq w p h k)} (hσ : IsHalf (rL v) (uL v) σ) : σ = halfL v := by
  have hp := v.hp; have hpw := v.hpw; have hh := v.hh; have hk := v.hk
  have hη := isHalf_L v
  set o : LSq w p h k := ⟨(0, 0), mem_zero v⟩ with ho
  have hc : Conj (rL v) (uL v) (rL v) (uL v) (σ.trans (halfL v)) :=
    ⟨fun j => by rw [Equiv.trans_apply, Equiv.trans_apply, hσ.1, hη.inv_r],
      fun j => by rw [Equiv.trans_apply, Equiv.trans_apply, hσ.2, hη.inv_u]⟩
  have hinv : ∀ z, halfL v (halfL v z) = z := fun z => Subtype.ext (halfFun_invol z.2)
  have h0 : (σ.trans (halfL v)) o = o := by
    have hs : Sing (rL v) (uL v) ((σ.trans (halfL v)) o) :=
      (hc.sing o).2 ((sing_L v o).2 (Or.inl rfl))
    rcases (sing_L v _).1 hs with e | e | e
    · exact Subtype.ext e
    · exfalso
      have m1 : InL w p h k (0, h) := Or.inr ⟨hp, by omega⟩
      have m2 : InL w p h k (p - 1, h) := Or.inr ⟨by omega, by omega⟩
      have m3 : InL w p h k (p, 0) := Or.inl ⟨hpw, hh⟩
      have e1 : (σ.trans (halfL v)) o = ⟨(0, h), m1⟩ := Subtype.ext e
      have e2 : (rL v ^ p) ⟨(0, h), m1⟩ = ⟨(0, h), m1⟩ := by
        obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
        rw [pow_succ', Perm.mul_apply, pow_row v m1 q m2]
        refine Subtype.ext ?_
        rw [rL_val]
        simp
      have e3 := hc.r_pow p o
      rw [e1, e2, ← e1] at e3
      have e4 := (σ.trans (halfL v)).injective e3
      rw [ho, pow_row v (mem_zero v) p m3] at e4
      have := congrArg (fun z : LSq w p h k => z.1.1) e4
      simp only at this
      omega
    · exfalso
      have m1 : InL w p h k (p, 0) := Or.inl ⟨hpw, hh⟩
      have m2 : InL w p h k (p, h - 1) := Or.inl ⟨hpw, by omega⟩
      have m3 : InL w p h k (0, h) := Or.inr ⟨hp, by omega⟩
      have e1 : (σ.trans (halfL v)) o = ⟨(p, 0), m1⟩ := Subtype.ext e
      have e2 : (uL v ^ h) ⟨(p, 0), m1⟩ = ⟨(p, 0), m1⟩ := by
        obtain ⟨q, rfl⟩ : ∃ q, h = q + 1 := ⟨h - 1, by omega⟩
        rw [pow_succ', Perm.mul_apply, pow_col v m1 q m2]
        refine Subtype.ext ?_
        rw [uL_val]
        simp
      have e3 : (σ.trans (halfL v)) ((uL v ^ h) o) = (uL v ^ h) ((σ.trans (halfL v)) o) := by
        have hc' : Conj (uL v) (rL v) (uL v) (rL v) (σ.trans (halfL v)) := ⟨hc.2, hc.1⟩
        exact hc'.r_pow h o
      rw [e1, e2, ← e1] at e3
      have e4 := (σ.trans (halfL v)).injective e3
      rw [ho, pow_col v (mem_zero v) h m3] at e4
      have := congrArg (fun z : LSq w p h k => z.1.2) e4
      simp only at this
      omega
  refine hσ.eq_of_apply (isH2_L v).1 hη (i := o) ?_
  rw [Equiv.trans_apply] at h0
  rw [← hinv (σ o), h0]

/-- the fixed regular corners: twice their coordinates -/
lemma mem_fixed_L (z : LSq w p h k) : z ∈ fixedPts (rL v) (uL v) ↔
    (2 * z.1.1 = p ∧ 2 * z.1.2 = h) ∨ (2 * z.1.1 = p + w ∧ 2 * z.1.2 = h) ∨
    (2 * z.1.1 = p + w ∧ 2 * z.1.2 = 0) ∨ (2 * z.1.1 = 0 ∧ 2 * z.1.2 = 2 * h + k) ∨
      (2 * z.1.1 = p ∧ 2 * z.1.2 = 2 * h + k) := by
  have h1 : z ∈ fixedPts (rL v) (uL v) ↔
      ¬ Sing (rL v) (uL v) z ∧ halfL v z = (rL v)⁻¹ ((uL v)⁻¹ z) := by
    refine and_congr_right fun _ => ⟨?_, fun e => ⟨_, isHalf_L v, e⟩⟩
    rintro ⟨σ, hσ, e⟩
    rwa [half_unique v hσ] at e
  rw [h1, sing_L, Subtype.ext_iff, halfL_val, rL_inv, uL_inv]
  obtain ⟨⟨x, y⟩, hz⟩ := z
  have := v.hp; have := v.hpw; have := v.hh; have := v.hk
  simp only [InL] at hz
  simp only [halfFun, Prod.mk.injEq]
  by_cases hy : y < h <;> by_cases hx : x < p <;> by_cases hy0 : y = 0 <;> by_cases hx0 : x = 0 <;>
    simp only [hy, hx, hy0, hx0, ↓reduceIte, false_and, and_false, true_and, and_true, or_false,
        false_or, v.hh,
      not_false_eq_true] <;>
    first
      | (constructor <;> intro hh <;> omega)
      | (split_ifs <;> constructor <;> intro hh <;> omega)

/-- a point given by twice its coordinates -/
lemma ncard_double (a b : ℕ) : {z : ℕ × ℕ | 2 * z.1 = a ∧ 2 * z.2 = b}.ncard =
    if Even a ∧ Even b then 1 else 0 := by
  split_ifs with hab
  · obtain ⟨⟨c, rfl⟩, ⟨d, rfl⟩⟩ := hab
    rw [Set.ncard_eq_one]
    refine ⟨(c, d), ?_⟩
    ext ⟨x, y⟩
    simp only [Set.mem_ofPred_eq, mem_singleton_iff, Prod.mk.injEq]
    omega
  · have : {z : ℕ × ℕ | 2 * z.1 = a ∧ 2 * z.2 = b} = ∅ := by
      ext ⟨x, y⟩
      simp only [Set.mem_ofPred_eq, mem_empty_iff_false, iff_false]
      rintro ⟨rfl, rfl⟩
      exact hab ⟨even_two_mul _, even_two_mul _⟩
    rw [this, Set.ncard_empty]

lemma finite_double (a b : ℕ) : {z : ℕ × ℕ | 2 * z.1 = a ∧ 2 * z.2 = b}.Finite := by
  refine (Set.finite_singleton (a / 2, b / 2)).subset ?_
  rintro ⟨x, y⟩ ⟨h1, h2⟩
  simp only [mem_singleton_iff, Prod.mk.injEq] at h1 h2 ⊢
  omega

/-- **"the five regular Weierstrass points have offsets from the zero equal, modulo `ℤ²`, to half
the vectors `(-p,-h), (w-p,-h), (w-p,0), (0,k), (-p,k)`"** (tex 6000–6004) -/
theorem numW_L : numW (rL v) (uL v) = 1 + L1510.evenCount w p h k := by
  have hp := v.hp; have hpw := v.hpw; have hh := v.hh; have hk := v.hk
  unfold numW
  congr 1
  let D : ℕ → ℕ → Set (ℕ × ℕ) := fun a b => {z | 2 * z.1 = a ∧ 2 * z.2 = b}
  have h1 : Subtype.val '' fixedPts (rL v) (uL v) =
      D p h ∪ (D (p + w) h ∪ (D (p + w) 0 ∪ (D 0 (2 * h + k) ∪ D p (2 * h + k)))) := by
    ext z
    constructor
    · rintro ⟨z, hz, rfl⟩; exact (mem_fixed_L v z).1 hz
    · intro hz
      have hz' : InL w p h k z := by
        simp only [D, mem_union, Set.mem_ofPred_eq] at hz
        simp only [InL]; omega
      exact ⟨⟨z, hz'⟩, (mem_fixed_L v ⟨z, hz'⟩).2 hz, rfl⟩
  have hf : ∀ a b, (D a b).Finite := finite_double
  have hd : ∀ {a b a' b' : ℕ}, a ≠ a' ∨ b ≠ b' → Disjoint (D a b) (D a' b') := by
    intro a b a' b' hne
    rw [Set.disjoint_left]
    rintro z ⟨e1, e2⟩ ⟨e3, e4⟩
    omega
  rw [← Set.ncard_image_of_injective _ Subtype.val_injective, h1,
    Set.ncard_union_eq _ (hf _ _) (((hf _ _).union ((hf _ _).union ((hf _ _).union (hf _ _))))),
    Set.ncard_union_eq _ (hf _ _) ((hf _ _).union ((hf _ _).union (hf _ _))),
    Set.ncard_union_eq _ (hf _ _) ((hf _ _).union (hf _ _)),
    Set.ncard_union_eq _ (hf _ _) (hf _ _)]
  · simp only [D, ncard_double, L1510.evenCount]
    have e1 : Even (p + w) ↔ Even ((w : ℤ) - p) := by
      rw [Int.even_sub, Int.even_natCast, Int.even_natCast, Nat.even_add]; tauto
    have e2 : Even (2 * h + k) ↔ Even (k : ℤ) := by
      rw [Int.even_natCast, Nat.even_add]; simp
    have e3 : Even p ↔ Even (-(p : ℤ)) := by rw [even_neg, Int.even_natCast]
    have e4 : Even h ↔ Even (-(h : ℤ)) := by rw [even_neg, Int.even_natCast]
    have e5 : Even (0 : ℕ) ↔ Even (0 : ℤ) := by simp
    simp only [e1, e2, e3, e4, e5]
    ring
  · exact hd (by omega)
  · exact (hd (by omega)).union_right (hd (by omega))
  · exact (hd (by omega)).union_right ((hd (by omega)).union_right (hd (by omega)))
  · exact (hd (by omega)).union_right ((hd (by omega)).union_right
      ((hd (by omega)).union_right (hd (by omega))))

end L

/-! ## The models -/

/-- a valid choice of parameters, for the values outside the range -/
lemma valid_two : Valid 2 1 1 1 := ⟨one_pos, one_lt_two, one_pos, one_pos⟩

open Classical in
/-- (D) the integer L-shaped surface for all natural numbers `w, p, h, k` (a fixed one outside the
range) -/
noncomputable def model (w p h k : ℕ) : Surf :=
  if v : Valid w p h k then surfL v else surfL valid_two

/-- (D) **"comes from an L-shaped table"** (tex 5975–5980): the area-one surface of the table with
the parameters `z` is, up to a diagonal map of determinant one, the area-one representative of an
integer L-shaped surface of degree `n` in the orbit `O`; so `z = (p/w, h/(h+k))` -/
def IsModel (n : ℕ) (z : ℝ × ℝ) (O : data.Orb) : Prop :=
  ∃ w p h k : ℕ, Valid w p h k ∧ n = h * w + k * p ∧ z = ((p : ℝ) / w, (h : ℝ) / (h + k)) ∧
    O = data.orbit (model w p h k)

/-- **the input `LModels` of Section 15**, without input -/
noncomputable def lModels : LModels data wp IsModel where
  model := fun w p h k => model w p h k
  model_mem w p h k h1 h2 h3 h4 := by
    have v : Valid w p h k := ⟨h1, h2, h3, h4⟩
    refine mem_surfs.2 ?_
    rw [model, dite_eq_left v]
    exact card_L v
  model_prim w p h k h1 h2 h3 h4 c1 c2 := by
    have v : Valid w p h k := ⟨h1, h2, h3, h4⟩
    change Prim _
    rw [model, dite_eq_left v]
    exact (@prim_ofPair _ (fintypeL v) _ _ (isH2_L v)).2 (lattice_L v c1 c2)
  model_wp w p h k h1 h2 h3 h4 := by
    have v : Valid w p h k := ⟨h1, h2, h3, h4⟩
    change sW _ = _
    rw [model, dite_eq_left v]
    exact (@sW_ofPair _ (fintypeL v) _ _ (isH2_L v)).trans (numW_L v)
  model_isModel w p h k h1 h2 h3 h4 := ⟨w, p, h, k, ⟨h1, h2, h3, h4⟩, rfl, rfl, rfl⟩

end Sq
end RationalBilliards
