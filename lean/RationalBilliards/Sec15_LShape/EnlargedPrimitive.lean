/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec15_LShape.PrimitiveFromInverse
import RationalBilliards.Sec15_LShape.DiagramsAndOrbits

/-!
# Section 15.3: every surface is an enlarged primitive surface, and the displayed identity

`exists_enl`: a surface whose period lattice is `latH a b c` is `enl H Y'` ("Applying its inverse
gives a primitive surface", tex 5946–5947): the squares of `Y'` are the squares at the period
lattice, with `r^a` and `u^c r^b`. `hermite`: hence `F_n = ∑_{ld = n} σ₁(l) F*_d` (tex 5941–5951).
-/

open Set Function Equiv

namespace RationalBilliards
namespace Sq

/-! ## Around the zero -/

section Rot

variable {ι : Type} {r u : Perm ι}

/-- one turn around the lower left corner -/
lemma walk_rot (s : ι) : Walk r u s (r (u (r⁻¹ (u⁻¹ s)))) 0 := by
  have := (Walk.refl (r := r) (u := u) (i := s)).down.left.up.right
  convert this using 1; ext <;> simp

lemma rot_fixed (s : ι) : r (u (r⁻¹ (u⁻¹ s))) = s ↔ ¬ Sing r u s := by
  unfold Sing
  rw [not_not]
  constructor
  · intro h
    have h1 : u (r⁻¹ (u⁻¹ s)) = r⁻¹ s := by rw [Perm.eq_inv_iff_eq]; exact h
    rw [← h1, ia]
  · intro h; rw [← h, ai, ai]

/-- **the squares at the zero are joined by walks of holonomy zero** -/
lemma walk_sing (h : IsH2 r u) {o z : ι} (ho : Sing r u o) (hz : Sing r u z) : Walk r u o z 0 := by
  let κ : Perm ι := r * u * r⁻¹ * u⁻¹
  have hκ : ∀ s, κ s = r (u (r⁻¹ (u⁻¹ s))) := fun s => rfl
  have w : ∀ s, Walk r u s (κ s) 0 := fun s => walk_rot s
  have ws : ∀ s, Walk r u (κ s) s 0 := fun s => by simpa using (w s).symm
  have hne : ∀ s, Sing r u s → κ s ≠ s := fun s hs e => (rot_fixed s).1 e hs
  have hmem : ∀ s, Sing r u s → Sing r u (κ s) := fun s hs => by
    by_contra hcon
    have h1 : κ (κ s) = κ s := (rot_fixed (κ s)).2 hcon
    exact hne s hs (κ.injective h1)
  obtain ⟨x, y, t, hxy, hxt, hyt, hS⟩ := Set.ncard_eq_three.1 h.2
  have mem : ∀ s, Sing r u s ↔ s = x ∨ s = y ∨ s = t := fun s => by
    have : s ∈ {j | Sing r u j} ↔ s ∈ ({x, y, t} : Set ι) := by rw [hS]
    simpa using this
  have sx := (mem x).2 (Or.inl rfl)
  have sy := (mem y).2 (Or.inr (Or.inl rfl))
  have st := (mem t).2 (Or.inr (Or.inr rfl))
  have tr : ∀ {p q s : ι}, Walk r u p q 0 → Walk r u q s 0 → Walk r u p s 0 := fun h1 h2 => by
    simpa using h1.trans h2
  have sm : ∀ {p q : ι}, Walk r u p q 0 → Walk r u q p 0 := fun h1 => by simpa using h1.symm
  -- `x`, `y`, `t` are joined
  have key : Walk r u x y 0 ∧ Walk r u x t 0 := by
    have wx := w x; have wy := w y; have wt := w t
    rcases (mem _).1 (hmem x sx) with e | e | e
    · exact absurd e (hne x sx)
    · rw [e] at wx
      rcases (mem _).1 (hmem y sy) with e' | e' | e'
      · rcases (mem _).1 (hmem t st) with e'' | e'' | e''
        · exact absurd (κ.injective (e'.trans e''.symm)) hyt
        · exact absurd (κ.injective (e.trans e''.symm)) hxt
        · exact absurd e'' (hne t st)
      · exact absurd e' (hne y sy)
      · rw [e'] at wy; exact ⟨wx, tr wx wy⟩
    · rw [e] at wx
      rcases (mem _).1 (hmem t st) with e' | e' | e'
      · rcases (mem _).1 (hmem y sy) with e'' | e'' | e''
        · exact absurd (κ.injective (e''.trans e'.symm)) hyt
        · exact absurd e'' (hne y sy)
        · exact absurd (κ.injective (e.trans e''.symm)) hxy
      · rw [e'] at wt; exact ⟨tr wx wt, wx⟩
      · exact absurd e' (hne t st)
  have fromx : ∀ s, Sing r u s → Walk r u x s 0 := fun s hs => by
    rcases (mem s).1 hs with rfl | rfl | rfl
    · exact Walk.refl
    · exact key.1
    · exact key.2
  exact tr (sm (fromx o ho)) (fromx z hz)

end Rot

/-! ## The squares at the period lattice -/

section Pos

variable {ι : Type} {r u : Perm ι} {a b c : ℕ}

/-- the position of the square `z`, relative to the zero, is `w` modulo the period lattice -/
def Pos (r u : Perm ι) (o z : ι) (w : ℤ × ℤ) : Prop := ∃ v, Walk r u o z v ∧ v - w ∈ lattice r u

variable {o : ι}

lemma Pos.unique {z : ι} {w w' : ℤ × ℤ} (h : Pos r u o z w) (h' : Pos r u o z w') :
    w - w' ∈ lattice r u := by
  obtain ⟨v, h1, h2⟩ := h
  obtain ⟨v', h1', h2'⟩ := h'
  have h3 : v + -v' ∈ lattice r u := AddSubgroup.subset_closure ⟨o, h1.trans h1'.symm⟩
  have := AddSubgroup.add_mem _ (AddSubgroup.sub_mem _ h3 h2) h2'
  convert this using 1; abel

lemma Pos.congr {z : ι} {w w' : ℤ × ℤ} (h : Pos r u o z w) (hw : w - w' ∈ lattice r u) :
    Pos r u o z w' := by
  obtain ⟨v, h1, h2⟩ := h
  refine ⟨v, h1, ?_⟩
  have := AddSubgroup.add_mem _ h2 hw
  convert this using 1; abel

lemma Pos.walk {z z' : ι} {w v : ℤ × ℤ} (h : Pos r u o z w) (hv : Walk r u z z' v) :
    Pos r u o z' (w + v) := by
  obtain ⟨v', h1, h2⟩ := h
  exact ⟨_, h1.trans hv, by convert h2 using 1; abel⟩

lemma Pos.rpow {z : ι} {w : ℤ × ℤ} (h : Pos r u o z w) (k : ℕ) :
    Pos r u o ((r ^ k) z) (w + ((k : ℤ), 0)) := h.walk (walk_rpow z k)

lemma Pos.upow {z : ι} {w : ℤ × ℤ} (h : Pos r u o z w) (k : ℕ) :
    Pos r u o ((u ^ k) z) (w + (0, (k : ℤ))) := h.walk (walk_upow z k)

/-- a square at the zero is at the period lattice -/
lemma Pos.of_sing (h2 : IsH2 r u) (ho : Sing r u o) {z : ι} {w : ℤ × ℤ} (h : Pos r u o z w)
    (hz : Sing r u z) : w ∈ lattice r u := by
  have h1 : Pos r u o z 0 := ⟨0, walk_sing h2 ho hz, by rw [sub_zero]; exact zero_mem _⟩
  simpa using h.unique h1

/-- **`r` and `u` commute away from the period lattice** -/
lemma Pos.comm (h2 : IsH2 r u) (ho : Sing r u o) (q : ℕ) : ∀ (m : ℕ) {z : ι} {w : ℤ × ℤ},
    Pos r u o z w → (∀ i < m, ∀ k < q, w + ((i : ℤ) + 1, (k : ℤ) + 1) ∉ lattice r u) →
      (u ^ q) ((r ^ m) z) = (r ^ m) ((u ^ q) z) := by
  -- one step to the right
  have one : ∀ (q : ℕ) {z : ι} {w : ℤ × ℤ}, Pos r u o z w →
      (∀ k < q, w + (1, (k : ℤ) + 1) ∉ lattice r u) → (u ^ q) (r z) = r ((u ^ q) z) := by
    intro q
    induction q with
    | zero => intro z w _ _; rfl
    | succ q ih =>
      intro z w hz hq
      rw [pow_succ', Perm.mul_apply, Perm.mul_apply, ih hz fun k hk => hq k (by omega)]
      set z' := (u ^ q) z
      have h3 : Pos r u o (r (u z')) (w + (1, (q : ℤ) + 1)) := by
        have := ((hz.upow q).walk (Walk.refl.up)).walk (Walk.refl.right)
        convert this using 1; ext <;> simp <;> ring
      have h4 : ¬ Sing r u (r (u z')) := fun hs => hq q (by omega) (h3.of_sing h2 ho hs)
      have h5 : u⁻¹ (r⁻¹ (r (u z'))) = r⁻¹ (u⁻¹ (r (u z'))) := not_not.1 h4
      rw [ia, ia, Perm.eq_inv_iff_eq, Perm.eq_inv_iff_eq] at h5
      exact h5
  intro m
  induction m with
  | zero => intro z w _ _; rfl
  | succ m ih =>
    intro z w hz hq
    have h3 := one q (hz.rpow m) fun k hk => by
      have := hq m (by omega) k hk
      convert this using 2; ext <;> simp <;> ring
    rw [pow_succ', Perm.mul_apply, Perm.mul_apply, h3,
      ih hz fun i hi k hk => hq i (by omega) k hk]

variable (H : Herm a b c)

/-- the squares at the period lattice -/
abbrev Cor (r u : Perm ι) (o : ι) : Type := {z : ι // Pos r u o z 0}

include H in
lemma pos_ra (hL : lattice r u = latH a b c) (z : ι) :
    Pos r u o ((r ^ a) z) 0 ↔ Pos r u o z 0 := by
  have h1 : ((a : ℤ), (0 : ℤ)) ∈ lattice r u := by
    rw [hL]; exact mem_latH.2 ⟨1, 0, by ext <;> simp⟩
  constructor
  · intro h
    have := h.walk (walk_rpow z a).symm
    refine this.congr ?_
    convert AddSubgroup.neg_mem _ h1 using 1; simp
  · intro h
    refine (h.rpow a).congr ?_
    convert h1 using 1; simp

include H in
lemma pos_ub (hL : lattice r u = latH a b c) (z : ι) :
    Pos r u o ((u ^ c * r ^ b) z) 0 ↔ Pos r u o z 0 := by
  have h1 : ((b : ℤ), (c : ℤ)) ∈ lattice r u := by
    rw [hL]; exact mem_latH.2 ⟨0, 1, by ext <;> simp⟩
  have h2 : Walk r u z ((u ^ c * r ^ b) z) ((b : ℤ), (c : ℤ)) := by
    have := (walk_rpow (r := r) (u := u) z b).trans (walk_upow _ c)
    have e : (((b : ℤ), (0 : ℤ)) + ((0 : ℤ), (c : ℤ))) = ((b : ℤ), (c : ℤ)) := by ext <;> simp
    rw [e] at this
    exact this
  constructor
  · intro h
    refine (h.walk h2.symm).congr ?_
    convert AddSubgroup.neg_mem _ h1 using 1; simp
  · intro h
    refine (h.walk h2).congr ?_
    convert h1 using 1; simp

/-- `r^a` on the squares at the period lattice -/
def rC (hL : lattice r u = latH a b c) (o : ι) : Perm (Cor r u o) :=
  (r ^ a).subtypePerm fun z => pos_ra H hL z

/-- `u^c r^b` on the squares at the period lattice -/
def uC (hL : lattice r u = latH a b c) (o : ι) : Perm (Cor r u o) :=
  (u ^ c * r ^ b).subtypePerm fun z => pos_ub H hL z

include H in
/-- every square has a position in the cell `[0, a) × [0, c)` -/
lemma exists_pos (h2 : IsH2 r u) (hL : lattice r u = latH a b c) (o z : ι) :
    ∃ x < a, ∃ y < c, Pos r u o z ((x : ℤ), (y : ℤ)) := by
  obtain ⟨v, hv⟩ := h2.1 o z
  have ha : (0 : ℤ) < a := by exact_mod_cast H.ha
  have hc : (0 : ℤ) < c := by exact_mod_cast H.hc
  set t := v.2 / c
  set x := (v.1 - b * t) % a
  have hx0 := Int.emod_nonneg (v.1 - b * t) ha.ne'
  have hx1 := Int.emod_lt_of_pos (v.1 - b * t) ha
  have hy0 := Int.emod_nonneg v.2 hc.ne'
  have hy1 := Int.emod_lt_of_pos v.2 hc
  refine ⟨x.toNat, by omega, (v.2 % c).toNat, by omega, v, hv, ?_⟩
  rw [hL, mem_latH]
  refine ⟨(v.1 - b * t) / a, t, Prod.ext ?_ ?_⟩
  · simp only [Prod.fst_sub]
    rw [Int.toNat_of_nonneg hx0]
    have := Int.emod_add_mul_ediv (v.1 - b * t) a
    change v.1 - (v.1 - b * t) % a = _
    linear_combination (-1 : ℤ) * this
  · simp only [Prod.snd_sub]
    rw [Int.toNat_of_nonneg hy0]
    have := Int.emod_add_mul_ediv v.2 c
    change v.2 - v.2 % c = c * (v.2 / c)
    linear_combination (-1 : ℤ) * this

/-- **the surface is the enlarged surface of its squares at the period lattice** -/
theorem exists_conj (h2 : IsH2 r u) (hL : lattice r u = latH a b c) (ho : Sing r u o) :
    ∃ e : HSq (Cor r u o) a c ≃ ι,
      Conj (rH H (rC H hL o)) (uH H (rC H hL o) (uC H hL o)) r u e := by
  have ha := H.ha; have hb := H.hb; have hc := H.hc
  let f : HSq (Cor r u o) a c → ι := fun q => (u ^ q.1.2.2) ((r ^ q.1.2.1) q.1.1.1)
  have hf : ∀ (j : Cor r u o) {x y : ℕ} (hx : x < a) (hy : y < c),
      f (sq j hx hy) = (u ^ y) ((r ^ x) j.1) := fun _ _ _ _ _ => rfl
  have hpos : ∀ (j : Cor r u o) (x y : ℕ), Pos r u o ((u ^ y) ((r ^ x) j.1)) ((x : ℤ), (y : ℤ)) :=
    fun j x y => by
      have := (j.2.rpow x).upow y
      convert this using 1; ext <;> simp
  have hnot : ∀ {x y : ℤ}, |x| < a → |y| < c → (x ≠ 0 ∨ y ≠ 0) → (x, y) ∉ lattice r u := by
    intro x y hx hy hne hmem
    rw [hL] at hmem
    have := eq_zero_of_mem_latH H hx hy hmem
    omega
  have hbij : Bijective f := by
    constructor
    · intro p q hpq
      obtain ⟨i, x, y, hx, hy, rfl⟩ := exists_sq p
      obtain ⟨j, x', y', hx', hy', rfl⟩ := exists_sq q
      rw [hf, hf] at hpq
      have h3 := hpos i x y
      rw [hpq] at h3
      have h4 := h3.unique (hpos j x' y')
      rw [hL] at h4
      obtain ⟨h5, h6⟩ := eq_zero_of_mem_latH H (x := (x : ℤ) - x') (y := (y : ℤ) - y')
        (by rw [abs_lt]; omega) (by rw [abs_lt]; omega) h4
      obtain rfl : x = x' := by omega
      obtain rfl : y = y' := by omega
      exact sq_congr (Subtype.ext ((r ^ x).injective ((u ^ y).injective hpq))) rfl rfl
    · intro z
      obtain ⟨x, hx, y, hy, hz⟩ := exists_pos H h2 hL o z
      have h3 : Pos r u o ((r ^ x)⁻¹ ((u ^ y)⁻¹ z)) 0 := by
        have w1 := (walk_upow (r := r) (u := u) ((u ^ y)⁻¹ z) y).symm
        have w2 := (walk_rpow (r := r) (u := u) ((r ^ x)⁻¹ ((u ^ y)⁻¹ z)) x).symm
        rw [ai] at w1 w2
        have := (hz.walk w1).walk w2
        convert this using 1; ext <;> simp
      refine ⟨sq ⟨_, h3⟩ hx hy, ?_⟩
      rw [hf, ai, ai]
  have hrC : ∀ j : Cor r u o, (rC H hL o j).1 = (r ^ a) j.1 := fun _ => rfl
  have huC : ∀ j : Cor r u o, (uC H hL o j).1 = (u ^ c) ((r ^ b) j.1) := fun _ => rfl
  refine ⟨Equiv.ofBijective f hbij, fun q => ?_, fun q => ?_⟩
  · obtain ⟨j, x, y, hx, hy, rfl⟩ := exists_sq q
    rw [Equiv.ofBijective_apply, Equiv.ofBijective_apply, hf]
    -- `r` commutes with `u^y`
    have h3 : r ((u ^ y) ((r ^ x) j.1)) = (u ^ y) ((r ^ (x + 1)) j.1) := by
      have := Pos.comm h2 ho y 1 (j.2.rpow x) (w := 0 + ((x : ℤ), 0)) fun i hi k hk => by
        obtain rfl : i = 0 := by omega
        intro hm
        by_cases hxa : x + 1 < a
        · refine hnot (x := x + 1) (y := k + 1) (by rw [abs_lt]; omega) (by rw [abs_lt]; omega)
            (Or.inr (by omega)) ?_
          convert hm using 1; ext <;> simp
        · -- the position is `(a, k + 1)`
          have hm2 : ((a : ℤ), (0 : ℤ)) ∈ lattice r u := by
            rw [hL]; exact mem_latH.2 ⟨1, 0, by ext <;> simp⟩
          refine hnot (x := 0) (y := k + 1) (by simpa using ha) (by rw [abs_lt]; omega)
            (Or.inr (by omega)) ?_
          have h4 : (x : ℤ) + 1 = a := by omega
          have := AddSubgroup.sub_mem _ hm hm2
          convert this using 1; ext <;> simp [h4]
      rw [pow_one] at this
      rw [← this, pow_succ', Perm.mul_apply]
    rw [h3]
    by_cases hxa : x + 1 < a
    · rw [rH_lt H _ j hxa hy, hf]
    · rw [rH_eq H _ j hx (by omega) hy, hf, hrC, show x + 1 = a by omega]; rfl
  · obtain ⟨j, x, y, hx, hy, rfl⟩ := exists_sq q
    rw [Equiv.ofBijective_apply, Equiv.ofBijective_apply, hf]
    by_cases hyc : y + 1 < c
    · rw [uH_lt H _ _ j hx hyc, hf, pow_succ', Perm.mul_apply]
    have hyc' : y + 1 = c := by omega
    have h3 : u ((u ^ y) ((r ^ x) j.1)) = (u ^ c) ((r ^ x) j.1) := by
      rw [← hyc', pow_succ', Perm.mul_apply]
    have hbc : ((b : ℤ), (c : ℤ)) ∈ lattice r u := by
      rw [hL]; exact mem_latH.2 ⟨0, 1, by ext <;> simp⟩
    rw [h3]
    by_cases hbx : b ≤ x
    · rw [uH_ge H _ _ j hx hy hyc' hbx, hf, huC]
      have := Pos.comm h2 ho c (x - b) (j.2.rpow b) (w := 0 + ((b : ℤ), 0)) fun i hi k hk => by
        intro hm
        by_cases hk' : k + 1 < c
        · refine hnot (x := b + i + 1) (y := k + 1) (by rw [abs_lt]; omega)
            (by rw [abs_lt]; omega) (Or.inr (by omega)) ?_
          convert hm using 1; ext <;> simp; ring
        · refine hnot (x := i + 1) (y := 0) (by rw [abs_lt]; omega) (by simpa using hc)
            (Or.inl (by omega)) ?_
          have h4 : (k : ℤ) + 1 = c := by omega
          have := AddSubgroup.sub_mem _ hm hbc
          convert this using 1; ext <;> simp [h4]
      have e : (r ^ x) j.1 = (r ^ (x - b)) ((r ^ b) j.1) := by
        rw [← Perm.mul_apply, ← pow_add, Nat.sub_add_cancel hbx]
      rw [e, this]; rfl
    · rw [uH_lt_b H _ _ j hx hy hyc' (by omega), hf, huC]
      set i₀ : Cor r u o := (rC H hL o)⁻¹ j with hi₀
      have hj : j.1 = (r ^ a) i₀.1 := by rw [← hrC, hi₀, ai]
      have := Pos.comm h2 ho c (x + a - b) (i₀.2.rpow b) (w := 0 + ((b : ℤ), 0)) fun i hi k hk => by
        intro hm
        by_cases hk' : k + 1 < c
        · by_cases hia : b + i + 1 < a
          · refine hnot (x := b + i + 1) (y := k + 1) (by rw [abs_lt]; omega)
              (by rw [abs_lt]; omega) (Or.inr (by omega)) ?_
            convert hm using 1; ext <;> simp; ring
          · have hm2 : ((a : ℤ), (0 : ℤ)) ∈ lattice r u := by
              rw [hL]; exact mem_latH.2 ⟨1, 0, by ext <;> simp⟩
            refine hnot (x := b + i + 1 - a) (y := k + 1) (by rw [abs_lt]; omega)
              (by rw [abs_lt]; omega) (Or.inr (by omega)) ?_
            have := AddSubgroup.sub_mem _ hm hm2
            convert this using 1; ext <;> simp; ring
        · refine hnot (x := i + 1) (y := 0) (by rw [abs_lt]; omega) (by simpa using hc)
            (Or.inl (by omega)) ?_
          have h4 : (k : ℤ) + 1 = c := by omega
          have := AddSubgroup.sub_mem _ hm hbc
          convert this using 1; ext <;> simp [h4]
      have e : (r ^ x) j.1 = (r ^ (x + a - b)) ((r ^ b) i₀.1) := by
        rw [hj, ← Perm.mul_apply, ← Perm.mul_apply, ← pow_add, ← pow_add,
          show x + a - b + b = x + a by omega]
      rw [e, this]; rfl

end Pos

/-- **"Applying its inverse gives a primitive surface"** (tex 5946–5947) -/
theorem exists_enl {a b c : ℕ} (H : Herm a b c) {Y : Surf} (hY : Lat Y = latH a b c) :
    ∃ Y', Prim Y' ∧ enl H Y' = Y := by
  classical
  induction Y using Quotient.inductionOn with
  | h A =>
    have hL : lattice A.r A.u = latH a b c := hY
    obtain ⟨o, ho⟩ := A.isH2.exists_sing
    obtain ⟨e, he⟩ := exists_conj H A.isH2 hL ho
    have h2 : IsH2 (rC H hL o) (uC H hL o) := (isH2_H H _ _).1 (he.symm.isH2 A.isH2)
    let _ : Fintype (Cor A.r A.u o) := Fintype.ofFinite _
    have h3 : enl H (ofPair h2) = Quotient.mk setoid A := by
      rw [enl_ofPair]
      exact @mk_eq_ofPair _ (fintypeH (a := a) (c := c)) _ _ _ _ _ he
    refine ⟨ofPair h2, ?_, h3⟩
    rw [prim_iff]
    refine AddSubgroup.map_injective (matHom_injective H) ?_
    rw [← lat_enl H, h3]; exact hL

/-! ## The identity -/

/-- the period lattice of a surface has a Hermite matrix -/
lemma exists_lat_eq (Y : Surf) : ∃ a b c, Herm a b c ∧ Lat Y = latH a b c := by
  induction Y using Quotient.inductionOn with
  | h A =>
    obtain ⟨o, -⟩ := A.isH2.exists_sing
    obtain ⟨m, hm, h1⟩ := exists_pow_one A.r
    obtain ⟨k, hk, h2⟩ := exists_pow_one A.u
    refine exists_herm (L := lattice A.r A.u) hm hk (AddSubgroup.subset_closure ⟨o, ?_⟩)
      (AddSubgroup.subset_closure ⟨o, ?_⟩)
    · have := walk_rpow (r := A.r) (u := A.u) o m
      rwa [h1] at this
    · have := walk_upow (r := A.r) (u := A.u) o k
      rwa [h2] at this

lemma lat_enl_prim {a b c : ℕ} (H : Herm a b c) {Y : Surf} (hY : Prim Y) :
    Lat (enl H Y) = latH a b c := by
  rw [lat_enl, (prim_iff Y).1 hY]; rfl

/-- the terms of the excess -/
private noncomputable def gTerm (n : ℕ) (Y : Surf) : ℝ := n * (sS Y + sP Y / 2) - 10 / 3

/-- the surfaces with `n` squares -/
noncomputable def sqs (n : ℕ) : Finset Surf := (finite_size n).toFinset

lemma mem_sqs {n : ℕ} {Y : Surf} : Y ∈ sqs n ↔ size Y = n := Set.Finite.mem_toFinset _

lemma stExcess_eq (n : ℕ) (s : Finset Surf) :
    stExcess sS sP n s = ∑ Y ∈ s, gTerm n Y := by
  unfold stExcess gTerm
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, Finset.mul_sum]
  ring

/-- the total weight of the `σ₁(l)` choices: "`∑_{u∣l} u·l/u² = σ₁(l)`" -/
lemma sum_choices {n d : ℕ} (hn : 0 < n) (hd : d ∣ n) (X : ℝ) :
    ∑ a ∈ (n / d).divisors, ∑ _b ∈ Finset.range a, ((n : ℝ) * (((a : ℝ)⁻¹) ^ 2 * X) - 10 / 3) =
      LShapeArith.sig 1 (n / d) * (d * X - 10 / 3) := by
  have hd0 : 0 < d := Nat.pos_of_dvd_of_pos hd hn
  have h1 : ((n / d : ℕ) : ℝ) * d = n := by exact_mod_cast Nat.div_mul_cancel hd
  have h2 : ∀ a ∈ (n / d).divisors,
      ∑ _b ∈ Finset.range a, ((n : ℝ) * (((a : ℝ)⁻¹) ^ 2 * X) - 10 / 3) =
        ((n / d : ℕ) : ℝ) / a * (d * X) - a * (10 / 3) := fun a ha => by
    have ha0 : (a : ℝ) ≠ 0 := by exact_mod_cast (Nat.pos_of_mem_divisors ha).ne'
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← h1]
    field_simp
  rw [Finset.sum_congr rfl h2, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_mul,
    STDiagrams.sum_div_cast, STCount.sig_one]
  ring

/-- **(proved) the reduction to primitive surfaces** (paragraph "Primitive orbits", tex 5941–5951):
`F_n = ∑_{ld=n} σ₁(l) F*_d` for the square-tiled surfaces, given by pairs of permutations -/
theorem hermite_sum : ∀ n, 0 < n → stExcess sS sP n (sqs n) =
    ∑ d ∈ n.divisors, LShapeArith.sig 1 (n / d) * stExcess sS sP d (filterProp Prim (sqs d)) := by
  classical
  intro n hn
  have hprim : ∀ {d : ℕ} {Y : Surf}, Y ∈ filterProp Prim (sqs d) ↔ size Y = d ∧ Prim Y :=
    fun {d Y} => by rw [mem_filterProp, mem_sqs]
  have e1 : ∀ d ∈ n.divisors, LShapeArith.sig 1 (n / d) *
      stExcess sS sP d (filterProp Prim (sqs d)) =
      ∑ a ∈ (n / d).divisors, ∑ _b ∈ Finset.range a,
        ∑ Y ∈ filterProp Prim (sqs d),
          ((n : ℝ) * (((a : ℝ)⁻¹) ^ 2 * (sS Y + sP Y / 2)) - 10 / 3) := fun d hd => by
    rw [stExcess_eq, Finset.mul_sum, Finset.sum_congr rfl fun a _ => Finset.sum_comm,
      Finset.sum_comm]
    refine Finset.sum_congr rfl fun Y _ => ?_
    rw [sum_choices hn (Nat.dvd_of_mem_divisors hd)]
    rfl
  rw [stExcess_eq, Finset.sum_congr rfl e1]
  simp_rw [Finset.sum_sigma']
  symm
  have key : ∀ q : (_ : ℕ) × (_ : ℕ) × (_ : ℕ) × Surf,
      q ∈ (n.divisors.sigma fun d => (n / d).divisors.sigma fun a => (Finset.range a).sigma
        fun _ => filterProp Prim (sqs d)) →
      Herm q.2.1 q.2.2.1 (n / q.1 / q.2.1) ∧ size q.2.2.2 = q.1 ∧ Prim q.2.2.2 ∧
        q.1 * (q.2.1 * (n / q.1 / q.2.1)) = n := by
    rintro ⟨d, a, b, Y⟩ hq
    simp only [Finset.mem_sigma, Finset.mem_range] at hq
    obtain ⟨hd, ha, hb, hY⟩ := hq
    have hd' := Nat.dvd_of_mem_divisors hd
    have ha' := Nat.dvd_of_mem_divisors ha
    have hl : 0 < n / d := Nat.div_pos (Nat.le_of_dvd hn hd') (Nat.pos_of_mem_divisors hd)
    obtain ⟨h1, h2⟩ := hprim.1 hY
    refine ⟨⟨Nat.pos_of_mem_divisors ha, hb, Nat.div_pos (Nat.le_of_dvd hl ha')
      (Nat.pos_of_mem_divisors ha)⟩, h1, h2, ?_⟩
    change d * (a * (n / d / a)) = n
    rw [Nat.mul_div_cancel' ha', Nat.mul_div_cancel' hd']
  refine Finset.sum_bij (fun q hq => enl (key q hq).1 q.2.2.2) ?_ ?_ ?_ ?_
  · intro q hq
    obtain ⟨H, h1, h2, h3⟩ := key q hq
    rw [mem_sqs, size_enl, h1, h3]
  · intro q hq q' hq' he
    obtain ⟨H, h1, h2, h3⟩ := key q hq
    obtain ⟨H', h1', h2', h3'⟩ := key q' hq'
    obtain ⟨d, a, b, Y⟩ := q
    obtain ⟨d', a', b', Y'⟩ := q'
    dsimp only at H H' h1 h1' h2 h2' h3 h3' he
    have h4 : latH a b (n / d / a) = latH a' b' (n / d' / a') := by
      rw [← lat_enl_prim H h2, ← lat_enl_prim H' h2', he]
    obtain ⟨rfl, rfl, h5⟩ := herm_unique H H' h4
    have h6 : 0 < a * (n / d / a) := Nat.mul_pos H.ha H.hc
    obtain rfl : d = d' := by
      rw [← h5] at h3'
      exact Nat.eq_of_mul_eq_mul_right h6 (h3.trans h3'.symm)
    obtain rfl := enl_injective H he
    rfl
  · intro Y hY
    obtain ⟨a, b, c, H, hL⟩ := exists_lat_eq Y
    obtain ⟨Y', h1, h2⟩ := exists_enl H hL
    have h3 : size Y' * (a * c) = n := by rw [← size_enl H, h2]; exact mem_sqs.1 hY
    have h0 : 0 < size Y' := Nat.pos_of_ne_zero fun h => by rw [h, zero_mul] at h3; omega
    have h4 : n / size Y' = a * c := by rw [← h3, Nat.mul_div_cancel_left _ h0]
    have h5 : n / size Y' / a = c := by rw [h4, Nat.mul_div_cancel_left _ H.ha]
    refine ⟨⟨size Y', a, b, Y'⟩, ?_, ?_⟩
    · simp only [Finset.mem_sigma, Finset.mem_range]
      refine ⟨Nat.mem_divisors.2 ⟨⟨_, h3.symm⟩, hn.ne'⟩, Nat.mem_divisors.2
        ⟨⟨c, h4⟩, by rw [h4]; exact (Nat.mul_pos H.ha H.hc).ne'⟩, H.hb, hprim.2 ⟨rfl, h1⟩⟩
    · dsimp only
      subst h5
      exact h2
  · intro q hq
    obtain ⟨H, h1, h2, h3⟩ := key q hq
    unfold gTerm
    rw [sS_enl, sP_enl]
    ring

/-- **the field `hH` of the inputs of Section 15, proved for the constructed surfaces** -/
theorem hermite : data.Hermite := hermite_sum

end Sq
end RationalBilliards
