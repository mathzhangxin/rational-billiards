/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec15_LShape.PermutationCylinders

/-!
# Section 15.2: the surfaces with one horizontal cylinder

`Is1 r u o a b c t h`: seen from the zero at the corner of the square `o`, the surface has one
horizontal cylinder of height `h`, the loops on its lower side have lengths `a`, `b`, `c` in this
order, and the twist is `t`.  Every one-cylinder surface has such data at each of its three squares
`o` (`exists_is1`), they determine the surface (`Is1.conj`), and the three data of a surface are the
cyclic relabelings (`Is1.rot`).
-/

open Set Function Equiv

namespace RationalBilliards
namespace Sq

section Data

variable {ι : Type} {r u : Perm ι}

lemma pw (r : Perm ι) (x y : ℕ) (o : ι) : (r ^ x) ((r ^ y) o) = (r ^ (x + y)) o := by
  rw [pow_add, Perm.mul_apply]

variable (r u) in
/-- the data of a one-cylinder surface, seen from the square `o` at the zero -/
structure Is1 (o : ι) (a b c t h : ℕ) : Prop where
  so : Sing r u o
  ga : gap r u o = a
  gb : gap r u ((r ^ a) o) = b
  hw : minimalPeriod r o = a + b + c
  hc : 0 < c
  ht : t < a + b + c
  hh : ret r u o = h
  hT : (u ^ h) ((r ^ t) o) = o

lemma Conj.u_pow {ι' : Type} {r' u' : Perm ι'} {e : ι ≃ ι'} (hc : Conj r u r' u' e) (k : ℕ)
    (j : ι) : e ((u ^ k) j) = (u' ^ k) (e j) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [pow_succ', Perm.mul_apply, hc.2, ih, pow_succ', Perm.mul_apply]

lemma Conj.ret_eq {ι' : Type} {r' u' : Perm ι'} {e : ι ≃ ι'} (hc : Conj r u r' u' e) (j : ι) :
    ret r' u' (e j) = ret r u j := by
  unfold ret
  congr 1; ext k
  simp only [Set.mem_ofPred_eq, ← hc.u_pow, hc.low]

lemma Is1.map {ι' : Type} {r' u' : Perm ι'} {e : ι ≃ ι'} (hc : Conj r u r' u' e) {o : ι}
    {a b c t h : ℕ} (H : Is1 r u o a b c t h) : Is1 r' u' (e o) a b c t h where
  so := (hc.sing o).2 H.so
  ga := by rw [hc.gap_eq, H.ga]
  gb := by rw [← hc.r_pow, hc.gap_eq, H.gb]
  hw := by rw [hc.period, H.hw]
  hc := H.hc
  ht := H.ht
  hh := by rw [hc.ret_eq, H.hh]
  hT := by rw [← hc.r_pow, ← hc.u_pow, H.hT]

lemma Is1.unique {o : ι} {a b c t h a' b' c' t' h' : ℕ} (H : Is1 r u o a b c t h)
    (H' : Is1 r u o a' b' c' t' h') : a = a' ∧ b = b' ∧ c = c' ∧ t = t' ∧ h = h' := by
  obtain rfl : a = a' := H.ga.symm.trans H'.ga
  obtain rfl : b = b' := H.gb.symm.trans H'.gb
  obtain rfl : c = c' := by have := H.hw.symm.trans H'.hw; omega
  obtain rfl : h = h' := H.hh.symm.trans H'.hh
  refine ⟨rfl, rfl, rfl, ?_, rfl⟩
  have h1 := (u ^ h).injective (H.hT.trans H'.hT.symm)
  exact rpow_inj (by rw [H.hw]; exact H.ht) (by rw [H.hw]; exact H'.ht) h1

lemma exists_lt_period [Finite ι] (o : ι) (k : ℕ) :
    ∃ k' < minimalPeriod r o, (r ^ k') o = (r ^ k) o :=
  ⟨k % minimalPeriod r o, Nat.mod_lt _ (period_pos o), by
    rw [Perm.coe_pow, Perm.coe_pow, iterate_mod_minimalPeriod_eq]⟩

lemma exists_back [Finite ι] (j : ι) (m : ℕ) : ∃ k, (r ^ k) ((r ^ m) j) = j := by
  obtain ⟨P, hP, h1⟩ := exists_pow_one r
  refine ⟨m * (P - 1), ?_⟩
  rw [pw, show m * (P - 1) + m = P * m by
    obtain ⟨Q, rfl⟩ : ∃ Q, P = Q + 1 := ⟨P - 1, by omega⟩
    rw [Nat.add_sub_cancel]; ring, pow_mul, h1, one_pow]; rfl

/-- the bottom rows are the rows of the squares at the zero -/
lemma Low.exists_sing [Finite ι] {j : ι} (h : Low r u j) :
    ∃ s, Sing r u s ∧ ∃ k < minimalPeriod r s, (r ^ k) s = j := by
  obtain ⟨m, hm⟩ := h
  obtain ⟨k, hk⟩ := exists_back (r := r) j m
  obtain ⟨k', h1, h2⟩ := exists_lt_period (r := r) ((r ^ m) j) k
  exact ⟨_, hm, k', h1, h2.trans hk⟩

variable [Finite ι]

/-- at the end of a horizontal loop of the lower side, the first return jumps to another loop -/
lemma fr_gap {j : ι} (h : Low r u j) (hs : Sing r u (fr r u j)) :
    Sing r u (fr r u ((r ^ gap r u (fr r u j)) j)) ∧
      fr r u ((r ^ gap r u (fr r u j)) j) ≠ (r ^ gap r u (fr r u j)) (fr r u j) := by
  obtain ⟨h0, h1⟩ := gap_spec hs
  set g := gap r u (fr r u j) with hg
  obtain ⟨m, hm⟩ : ∃ m, g = m + 1 := ⟨g - 1, by omega⟩
  have h2 : fr r u ((r ^ m) j) = (r ^ m) (fr r u j) :=
    fr_rpow h fun i hi hi' => gap_min hi (by omega)
  have h3 := (low_rpow (r := r) (u := u) j m).2 h
  rw [hm, pow_succ', Perm.mul_apply, ← h2] at h1
  rw [hm, pow_succ', Perm.mul_apply, Perm.mul_apply, ← h2]
  refine ⟨?_, fun he => (fr_r_iff h3).2 he h1⟩
  by_contra hcon
  exact (fr_r_iff h3).2 ((fr_r_iff' h3).1 hcon) h1

namespace Is1

variable {o : ι} {a b c t h : ℕ} (H : Is1 r u o a b c t h)
include H

lemma ha : 0 < a := by have := (gap_spec H.so).1; rwa [H.ga] at this
lemma s2 : Sing r u ((r ^ a) o) := by have := (gap_spec H.so).2; rwa [H.ga] at this
lemma hb : 0 < b := by have := (gap_spec H.s2).1; rwa [H.gb] at this
lemma s3 : Sing r u ((r ^ (a + b)) o) := by
  have := (gap_spec H.s2).2; rwa [H.gb, pw, Nat.add_comm] at this

lemma rw_eq : (r ^ (a + b + c)) o = o := by rw [← H.hw]; exact rpow_period o

lemma ne {k k' : ℕ} (hk : k < a + b + c) (hk' : k' < a + b + c) (h : k ≠ k') :
    (r ^ k) o ≠ (r ^ k') o :=
  fun e => h (rpow_inj (by rw [H.hw]; exact hk) (by rw [H.hw]; exact hk') e)

/-- the three squares at the zero -/
lemma sing_set (h2 : IsH2 r u) :
    {j | Sing r u j} = {o, (r ^ a) o, (r ^ (a + b)) o} := by
  have ha := H.ha; have hb := H.hb; have hc := H.hc
  symm
  refine Set.eq_of_subset_of_ncard_le ?_ ?_ (Set.toFinite _)
  · rintro j (rfl | rfl | rfl)
    · exact H.so
    · exact H.s2
    · exact H.s3
  · rw [h2.2, Set.ncard_eq_three.2 ⟨_, _, _, ?_, ?_, ?_, rfl⟩]
    · exact H.ne (k := 0) (k' := a) (by omega) (by omega) (by omega)
    · exact H.ne (k := 0) (k' := a + b) (by omega) (by omega) (by omega)
    · exact H.ne (by omega) (by omega) (by omega)

lemma sing_iff (h2 : IsH2 r u) (j : ι) :
    Sing r u j ↔ j = o ∨ j = (r ^ a) o ∨ j = (r ^ (a + b)) o := by
  have := H.sing_set h2
  have h3 : j ∈ {j | Sing r u j} ↔ j ∈ ({o, (r ^ a) o, (r ^ (a + b)) o} : Set ι) := by rw [this]
  simpa using h3

lemma gc (h2 : IsH2 r u) : gap r u ((r ^ (a + b)) o) = c := by
  have ha := H.ha; have hb := H.hb; have hc := H.hc
  refine gap_of hc ?_ fun y hy hy' hs => ?_
  · rw [pw, Nat.add_comm c, H.rw_eq]; exact H.so
  · rw [pw] at hs
    rcases (H.sing_iff h2 _).1 hs with e | e | e
    · exact H.ne (k' := 0) (by omega) (by omega) (by omega) e
    · exact H.ne (by omega) (by omega) (by omega) e
    · exact H.ne (by omega) (by omega) (by omega) e

/-- the bottom row -/
lemma low_iff (h2 : IsH2 r u) (j : ι) : Low r u j ↔ ∃ k < a + b + c, (r ^ k) o = j := by
  constructor
  · intro hj
    obtain ⟨s, hs, k, -, rfl⟩ := hj.exists_sing
    have : ∃ k, (r ^ k) o = s := by
      rcases (H.sing_iff h2 _).1 hs with e | e | e
      · exact ⟨0, e.symm⟩
      · exact ⟨_, e.symm⟩
      · exact ⟨_, e.symm⟩
    obtain ⟨m, rfl⟩ := this
    rw [pw, ← H.hw]
    exact exists_lt_period o _
  · rintro ⟨k, -, rfl⟩
    exact (low_rpow o k).2 H.so.low

lemma oneCyl (h2 : IsH2 r u) : OneCyl r u := by
  intro i j hi hj
  obtain ⟨k, hk, rfl⟩ := (H.low_iff h2 i).1 hi.low
  obtain ⟨m, -, rfl⟩ := (H.low_iff h2 j).1 hj.low
  refine ⟨m + (a + b + c - k), ?_⟩
  rw [pw, show m + (a + b + c - k) + k = m + (a + b + c) by omega, ← pw, H.rw_eq]

/-- **the first return on the bottom row**: the loops are glued in the order `a`, `c`, `b` -/
lemma fr_eq (h2 : IsH2 r u) :
    (∀ k < a, fr r u ((r ^ (t + k)) o) = (r ^ k) o) ∧
    (∀ k < c, fr r u ((r ^ (t + a + k)) o) = (r ^ (a + b + k)) o) ∧
    (∀ k < b, fr r u ((r ^ (t + a + c + k)) o) = (r ^ (a + k)) o) := by
  have ha := H.ha; have hb := H.hb; have hc := H.hc; have hw := H.hw
  have hl : ∀ k, Low r u ((r ^ k) o) := fun k => (low_rpow o k).2 H.so.low
  have f1 : fr r u ((r ^ t) o) = o := by
    unfold fr; rw [ret_rpow H.so.low, H.hh]; exact H.hT
  have hne : ∀ {x y : ℕ}, 0 < y → y < a + b + c → (r ^ (y + x)) o ≠ (r ^ x) o := by
    intro x y hy hy' e
    have h3 := period_le hy ((pw r y x o).trans e)
    rw [period_rpow_eq, hw] at h3; omega
  have p1 := fr_gap (hl t) (by rw [f1]; exact H.so)
  rw [f1, H.ga, pw, Nat.add_comm a t] at p1
  have f2 : fr r u ((r ^ (t + a)) o) = (r ^ (a + b)) o := by
    rcases (H.sing_iff h2 _).1 p1.1 with e | e | e
    · refine absurd (fr_inj (hl _) (hl _) (e.trans f1.symm)) ?_
      rw [Nat.add_comm t a]; exact hne ha (by omega)
    · exact absurd e p1.2
    · exact e
  have p2 := fr_gap (hl (t + a)) (by rw [f2]; exact H.s3)
  rw [f2, H.gc h2, pw, pw, Nat.add_comm c (t + a), Nat.add_comm c (a + b), H.rw_eq] at p2
  have f3 : fr r u ((r ^ (t + a + c)) o) = (r ^ a) o := by
    rcases (H.sing_iff h2 _).1 p2.1 with e | e | e
    · exact absurd e p2.2
    · exact e
    · refine absurd (fr_inj (hl _) (hl _) (e.trans f2.symm)) ?_
      rw [Nat.add_comm (t + a) c]; exact hne hc (by omega)
  refine ⟨fun k hk => ?_, fun k hk => ?_, fun k hk => ?_⟩
  · rw [Nat.add_comm t k, ← pw, fr_rpow (hl t), f1]
    intro i hi hi'
    rw [f1]; exact gap_min hi (by rw [H.ga]; omega)
  · rw [Nat.add_comm (t + a) k, ← pw, fr_rpow (hl _), f2, pw, Nat.add_comm k]
    intro i hi hi'
    rw [f2]; exact gap_min hi (by rw [H.gc h2]; omega)
  · rw [Nat.add_comm (t + a + c) k, ← pw, fr_rpow (hl _), f3, pw, Nat.add_comm k]
    intro i hi hi'
    rw [f3]; exact gap_min hi (by rw [H.gb]; omega)

/-- **the cyclic relabeling of the loops** -/
lemma rot (h2 : IsH2 r u) : Is1 r u ((r ^ a) o) b c a
    (if t + c < a + b + c then t + c else t + c - (a + b + c)) h where
  so := H.s2
  ga := H.gb
  gb := by rw [pw, Nat.add_comm b a]; exact H.gc h2
  hw := by rw [period_rpow_eq, H.hw]; ring
  hc := H.ha
  ht := by have := H.ht; split_ifs <;> omega
  hh := by rw [ret_rpow H.so.low, H.hh]
  hT := by
    have h1 := (H.fr_eq h2).2.2 0 H.hb
    unfold fr at h1
    rw [ret_rpow H.so.low, H.hh] at h1
    have e : (r ^ (if t + c < a + b + c then t + c else t + c - (a + b + c))) ((r ^ a) o) =
        (r ^ (t + a + c + 0)) o := by
      rw [pw]
      split_ifs with h3
      · congr 2; omega
      · rw [show t + a + c + 0 = (t + c - (a + b + c) + a) + (a + b + c) by omega,
          ← pw r _ (a + b + c),
          H.rw_eq]
    rw [e]; exact h1

end Is1

/-- **every one-cylinder surface has data at each square at the zero** -/
lemma exists_is1 (h2 : IsH2 r u) (h1 : OneCyl r u) {o : ι} (ho : Sing r u o) :
    ∃ a b c t h, Is1 r u o a b c t h := by
  set a := gap r u o with ha
  set b := gap r u ((r ^ a) o) with hb
  have sa := gap_spec ho
  have sb := gap_spec sa.2
  -- a third square at the zero
  obtain ⟨j, hj, hne⟩ : ∃ j ∈ {j | Sing r u j}, j ∉ ({o, (r ^ a) o} : Set ι) := by
    refine Set.exists_mem_notMem_of_ncard_lt_ncard ?_ (Set.toFinite _)
    rw [h2.2]
    exact lt_of_le_of_lt (Set.ncard_insert_le _ _) (by rw [Set.ncard_singleton]; norm_num)
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hne
  obtain ⟨m, hm⟩ := h1 o j ho hj
  obtain ⟨k, hk, hk1⟩ := exists_lt_period (r := r) o m
  rw [hm] at hk1
  have k0 : 0 < k := Nat.pos_of_ne_zero fun h => hne.1 (by rw [← hk1, h]; rfl)
  have ka : a ≤ k := by
    by_contra hlt
    exact gap_min k0 (not_le.1 hlt) (by rw [hk1]; exact hj)
  have ka' : a < k := lt_of_le_of_ne ka fun h => hne.2 (by rw [← hk1, h])
  have kb : b ≤ k - a := by
    by_contra hlt
    exact gap_min (j := (r ^ a) o) (by omega) (not_le.1 hlt)
      (by rw [pw, Nat.sub_add_cancel ka, hk1]; exact hj)
  -- the twist
  obtain ⟨j', h3, h4⟩ := fr_surj ho.low
  obtain ⟨s, hs, t', -, ht'⟩ := h3.exists_sing
  obtain ⟨m', hm'⟩ := h1 o s ho hs
  obtain ⟨t, ht, ht1⟩ := exists_lt_period (r := r) o (t' + m')
  have h5 : (r ^ t) o = j' := by rw [ht1, ← pw, hm', ht']
  refine ⟨a, b, minimalPeriod r o - (a + b), t, ret r u o, ho, rfl, rfl, by omega, by omega,
    by omega, rfl, ?_⟩
  rw [← ret_rpow ho.low t, h5]; exact h4

end Data

/-! ## The model -/

section Model

variable {a b c : ℕ}

/-- right on the bottom row of `w` squares -/
def R1 {w : ℕ} : Perm (Fin w) where
  toFun k := ⟨if k.1 + 1 < w then k.1 + 1 else 0, by have := k.2; split_ifs <;> omega⟩
  invFun k := ⟨if k.1 = 0 then w - 1 else k.1 - 1, by have := k.2; split_ifs <;> omega⟩
  left_inv k := by
    have := k.2
    apply Fin.ext
    dsimp only
    by_cases h : k.1 + 1 < w
    · simp [h]
    · have e : w - 1 = k.1 := Nat.sub_eq_of_eq_add (Nat.le_antisymm (Nat.not_lt.1 h) this)
      simp only [h, ite_false, ite_true]; exact e
  right_inv k := by
    have := k.2
    apply Fin.ext
    dsimp only
    by_cases h : k.1 = 0
    · simp only [h, ite_true]; split_ifs <;> omega
    · simp only [h, ite_false]; split_ifs <;> omega

lemma R1_val {w : ℕ} (k : Fin w) : (R1 k).1 = if k.1 + 1 < w then k.1 + 1 else 0 := rfl

lemma R1_inv {w : ℕ} (k : Fin w) : (R1⁻¹ k).1 = if k.1 = 0 then w - 1 else k.1 - 1 := rfl

lemma R1_pow {w : ℕ} (b : Fin w) (k : ℕ) : ((R1 ^ k) b).1 = (b.1 + k) % w := by
  induction k with
  | zero => simp [Nat.mod_eq_of_lt b.2]
  | succ k ih =>
    rw [pow_succ', Perm.mul_apply, R1_val, ih]
    have h1 := Nat.div_add_mod (b.1 + k) w
    have h2 := Nat.mod_lt (b.1 + k) b.pos
    set q := (b.1 + k) % w
    set p := (b.1 + k) / w
    have h3 : b.1 + (k + 1) = w * p + (q + 1) := by omega
    rw [h3, Nat.mul_add_mod]
    split_ifs with h4
    · rw [Nat.mod_eq_of_lt h4]
    · rw [show q + 1 = w by omega, Nat.mod_self]

/-- the first return on the bottom row, as numbers -/
def t1 (a b c t m : ℕ) : ℕ :=
  let k := if t ≤ m then m - t else m + (a + b + c) - t
  if k < a then k else if k < a + c then k + b else k - c

/-- its inverse -/
def t1' (a b c t n : ℕ) : ℕ :=
  let k := if n < a then n else if n < a + b then n + c else n - b
  if k + t < a + b + c then k + t else k + t - (a + b + c)

/-- the first return: the loops `a`, `b`, `c` are glued in the order `a`, `c`, `b`, twist `t` -/
def T1 (a b c t : ℕ) (ht : t < a + b + c) : Perm (Fin (a + b + c)) where
  toFun m := ⟨t1 a b c t m, by have := m.2; unfold t1; dsimp only; split_ifs <;> omega⟩
  invFun n := ⟨t1' a b c t n, by have := n.2; unfold t1'; dsimp only; split_ifs <;> omega⟩
  left_inv m := by
    have := m.2
    apply Fin.ext
    change t1' a b c t (t1 a b c t m) = m
    unfold t1 t1'; dsimp only; split_ifs <;> omega
  right_inv n := by
    have := n.2
    apply Fin.ext
    change t1 a b c t (t1' a b c t n) = n
    unfold t1 t1'; dsimp only; split_ifs <;> omega

/-- the squares of the model -/
abbrev Sq1 (a b c h : ℕ) : Type := SSq (B := Fin (a + b + c)) fun _ => h

/-- right in the model -/
abbrev r1 (a b c h : ℕ) : Perm (Sq1 a b c h) := rS R1 (fun _ => h) fun _ => rfl

/-- up in the model -/
abbrev u1 (a b c t h : ℕ) (ht : t < a + b + c) (hh : 0 < h) : Perm (Sq1 a b c h) :=
  uS (T1 a b c t ht) (fun _ => h) fun _ => hh

/-- **the data determine the surface** -/
theorem Is1.conj {ι : Type} [Finite ι] {r u : Perm ι} (h2 : IsH2 r u) {o : ι} {t h : ℕ}
    (H : Is1 r u o a b c t h) (hh : 0 < h) :
    ∃ e, Conj (r1 a b c h) (u1 a b c t h H.ht hh) r u e := by
  have ha := H.ha; have hb := H.hb; have hc := H.hc; have hw := H.hw; have ht := H.ht
  obtain ⟨f1, f2, f3⟩ := H.fr_eq h2
  refine conj_susp R1 (T1 a b c t H.ht) (fun _ => h) (fun _ => hh) (fun _ => rfl) h2
    (φ := fun k => (r ^ k.1) o) ?_ ?_ ?_ ?_ ?_ ?_
  · exact fun k k' e => Fin.ext (rpow_inj (by rw [hw]; exact k.2) (by rw [hw]; exact k'.2) e)
  · intro k
    rw [R1_val]
    split_ifs with h1
    · rw [pow_succ', Perm.mul_apply]
    · have := k.2
      rw [← Perm.mul_apply, ← pow_succ', show k.1 + 1 = a + b + c by omega, H.rw_eq]; rfl
  · rintro ⟨m, hm⟩
    change (r ^ t1 a b c t m) o = fr r u ((r ^ m) o)
    obtain ⟨k, hk, hk1, hk2⟩ : ∃ k, k < a + b + c ∧ (r ^ m) o = (r ^ (t + k)) o ∧
        k = if t ≤ m then m - t else m + (a + b + c) - t := by
      refine ⟨_, ?_, ?_, rfl⟩
      · split_ifs <;> omega
      · split_ifs with h3
        · rw [Nat.add_sub_cancel' h3]
        · rw [Nat.add_sub_cancel' (by omega), ← pw r m, H.rw_eq]
    unfold t1
    dsimp only
    rw [← hk2, hk1]
    split_ifs with h3 h4
    · rw [f1 k h3]
    · have := f2 (k - a) (by omega)
      rw [show t + a + (k - a) = t + k by omega] at this
      rw [this]; congr 2; omega
    · have := f3 (k - a - c) (by omega)
      rw [show t + a + c + (k - a - c) = t + k by omega] at this
      rw [this]; congr 2; omega
  · intro k; rw [ret_rpow H.so.low, H.hh]
  · intro k; exact (low_rpow o _).2 H.so.low
  · intro j hj
    obtain ⟨k, hk, h3⟩ := (H.low_iff h2 j).1 hj
    exact ⟨⟨k, hk⟩, h3⟩

variable (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) {t h : ℕ} (ht : t < a + b + c) (hh : 0 < h)

include ha hb hc in
lemma sing_T1 (k : Fin (a + b + c)) :
    Sing R1 (T1 a b c t ht) k ↔ k.1 = 0 ∨ k.1 = a ∨ k.1 = a + b := by
  have hT : ∀ k, ((T1 a b c t ht)⁻¹ k).1 = t1' a b c t k.1 := fun _ => rfl
  unfold Sing
  rw [Ne, Fin.ext_iff, hT, R1_inv, R1_inv, hT]
  have := k.2
  unfold t1'; dsimp only
  split_ifs <;> omega

include ha hb hc in
theorem isH2_1 : IsH2 (r1 a b c h) (u1 a b c t h ht hh) := by
  refine isH2_S _ _ _ _ _ (fun k k' => ?_) ?_
  · have h1 : ∀ k : Fin (a + b + c), Walk R1 (T1 a b c t ht) ⟨0, by omega⟩ k ((k.1 : ℤ), 0) :=
        fun k => by
      have := walk_rpow (r := R1) (u := T1 a b c t ht) ⟨0, by omega⟩ k.1
      have e : (R1 ^ k.1) (⟨0, by omega⟩ : Fin (a + b + c)) = k := by
        apply Fin.ext; rw [R1_pow, Nat.zero_add, Nat.mod_eq_of_lt k.2]
      rwa [e] at this
    exact ⟨_, (h1 k).symm.trans (h1 k')⟩
  · rw [Set.ncard_eq_three]
    refine ⟨⟨0, by omega⟩, ⟨a, by omega⟩, ⟨a + b, by omega⟩, ?_, ?_, ?_, ?_⟩
    · intro e; have := congrArg Fin.val e; dsimp only at this; omega
    · intro e; have := congrArg Fin.val e; dsimp only at this; omega
    · intro e; have := congrArg Fin.val e; dsimp only at this; omega
    · ext k
      simp only [Set.mem_ofPred_eq, sing_T1 ha hb hc ht, Set.mem_insert_iff, Set.mem_singleton_iff,
        Fin.ext_iff]

include ha hb hc in
/-- the data of the model -/
theorem is1_model : Is1 (r1 a b c h) (u1 a b c t h ht hh) ⟨(⟨0, by omega⟩, 0), hh⟩ a b c t h := by
  have hp : ∀ k (hk : k < a + b + c), (r1 a b c h ^ k) ⟨(⟨0, by omega⟩, 0), hh⟩ =
      ⟨(⟨k, hk⟩, 0), hh⟩ := fun k hk => by
    refine Subtype.ext ?_
    rw [rS_pow R1 (fun _ => h) (fun _ => rfl) _ hh k]
    refine Prod.ext (Fin.ext ?_) rfl
    rw [R1_pow, Nat.zero_add, Nat.mod_eq_of_lt hk]
  have hs : ∀ k (hk : k < a + b + c), Sing (r1 a b c h) (u1 a b c t h ht hh) ⟨(⟨k, hk⟩, 0), hh⟩ ↔
      k = 0 ∨ k = a ∨ k = a + b := fun k hk => by
    rw [sing_S, sing_T1 ha hb hc ht]; simp
  have hlow : Low (r1 a b c h) (u1 a b c t h ht hh) ⟨(⟨0, by omega⟩, 0), hh⟩ :=
    ((hs 0 (by omega)).2 (Or.inl rfl)).low
  refine ⟨(hs 0 (by omega)).2 (Or.inl rfl), ?_, ?_, ?_, hc, ht, ?_, ?_⟩
  · refine gap_of ha ?_ fun y hy hy' => ?_
    · rw [hp a (by omega)]; exact (hs _ _).2 (by omega)
    · rw [hp y (by omega), hs]; omega
  · refine gap_of hb ?_ fun y hy hy' => ?_
    · rw [pw, hp (b + a) (by omega)]; exact (hs _ _).2 (by omega)
    · rw [pw, hp (y + a) (by omega), hs]; omega
  · refine period_of (by omega) ?_ fun y hy hy' => ?_
    · refine Subtype.ext ?_
      rw [rS_pow R1 (fun _ => h) (fun _ => rfl) _ hh]
      refine Prod.ext (Fin.ext ?_) rfl
      rw [R1_pow, Nat.zero_add, Nat.mod_self]
    · rw [hp y hy']
      intro e
      have := congrArg (fun p : Sq1 a b c h => p.1.1.1) e
      dsimp only at this; omega
  · refine ret_eq hh ?_ fun y hy hy' => ?_
    · rw [uS_pow_ht (T1 a b c t ht) (fun _ => h) (fun _ => hh)]
      have h1 : Low R1 (T1 a b c t ht) ⟨0, by omega⟩ := ((low_S _ _ _ _ _ _ hh).1 hlow).2
      refine (low_S _ _ _ _ _ _ hh).2 ⟨rfl, ?_⟩
      -- every square of the bottom row is low
      have h3 : ∀ k : Fin (a + b + c), Low R1 (T1 a b c t ht) k := fun k => by
        refine ⟨a + b + c - k.1, (sing_T1 ha hb hc ht _).2 (Or.inl ?_)⟩
        have := k.2
        rw [R1_pow, show k.1 + (a + b + c - k.1) = a + b + c by omega, Nat.mod_self]
      exact h3 _
    · rw [uS_pow (T1 a b c t ht) (fun _ => h) (fun _ => hh) _ hy', low_S]
      omega
  · rw [hp t ht, uS_pow_ht (T1 a b c t ht) (fun _ => h) (fun _ => hh)]
    refine Subtype.ext (Prod.ext (Fin.ext ?_) rfl)
    change t1 a b c t t = 0
    unfold t1; simp [ha]

end Model

/-! ## The sums `S` and `P` -/

section Sums

variable {ι : Type} [Fintype ι] {r u : Perm ι} {o : ι} {a b c t h : ℕ}

lemma Is1.sumS (H : Is1 r u o a b c t h) (h2 : IsH2 r u) :
    sumS r u = (((a + b + c : ℕ) : ℝ)⁻¹) ^ 2 := by
  classical
  have h1 : (Finset.univ.filter fun j => Low r u j) =
      (Finset.range (a + b + c)).image fun k => (r ^ k) o := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_range]
    exact H.low_iff h2 j
  unfold Sq.sumS
  rw [← Finset.sum_filter, h1, Finset.sum_image]
  · rw [Finset.sum_congr rfl fun k _ => by rw [period_rpow_eq, H.hw], Finset.sum_const,
      Finset.card_range, nsmul_eq_mul]
    have : ((a + b + c : ℕ) : ℝ) ≠ 0 := by have := H.hc; exact_mod_cast (by omega : a + b + c ≠ 0)
    field_simp
  · intro k hk k' hk' e
    exact rpow_inj (by rw [H.hw]; simpa using hk) (by rw [H.hw]; simpa using hk') e

lemma Is1.sumP (H : Is1 r u o a b c t h) (h2 : IsH2 r u) :
    sumP r u = (((a + b : ℕ) : ℝ)⁻¹) ^ 2 + (((b + c : ℕ) : ℝ)⁻¹) ^ 2 +
      (((c + a : ℕ) : ℝ)⁻¹) ^ 2 := by
  classical
  have ha := H.ha; have hb := H.hb; have hc := H.hc
  have h1 : (Finset.univ.filter fun j => Sing r u j) = {o, (r ^ a) o, (r ^ (a + b)) o} := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    exact H.sing_iff h2 j
  unfold Sq.sumP
  rw [ite_eq_left (H.oneCyl h2), ← Finset.sum_filter, h1, Finset.sum_insert, Finset.sum_insert,
    Finset.sum_singleton, H.ga, H.gb, H.gc h2, period_rpow_eq, period_rpow_eq, H.hw,
    show a + b + c - a = b + c by omega, show a + b + c - b = c + a by omega,
    show a + b + c - c = a + b by omega]
  · ring
  · rw [Finset.mem_singleton]; exact H.ne (by omega) (by omega) (by omega)
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨H.ne (k := 0) (by omega) (by omega) (by omega),
      H.ne (k := 0) (by omega) (by omega) (by omega)⟩

end Sums

end Sq
end RationalBilliards
