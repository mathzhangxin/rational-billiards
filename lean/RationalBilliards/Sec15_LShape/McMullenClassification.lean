/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec15_LShape.TwoCylindersInOrbit

/-!
# McMullen's classification: the number of integral Weierstrass points determines the orbit

Last part of an elementary proof of the part of McMullen's classification that Theorems 1.8 and 1.9
use (paper v14, tex 5967–5969: "For odd `n ≥ 5` there are two primitive orbits, distinguished by one
or three integral Weierstrass points including the zero").

For an orbit `q` of primitive surfaces with `n` squares, `n ≥ 5` odd, let `La q n a` say that `q`
contains `S2(1, n - a, 0, *, a, 1)`; this determines `q` (`Lam.eq`).

* `La.flip`: `a ↦ n - 1 - a`;
* `La.odd`: if `a` is odd, `q` also has `a = 1`;
* `La.even`: if `a` is even, `q` also has `a = 6`, `4`, `2` for `n ≡ 0`, `1`, `2` modulo `3`;
* `La.weier`: one integral Weierstrass point for odd `a`, three for even `a`;
* **`mcMullenDistinct`**: two primitive orbits of the same odd degree `n ≥ 5` with the same number
  of integral Weierstrass points are equal.
-/

open Set Function Equiv

namespace RationalBilliards
namespace Sq

variable {q : Quot Move} {n : ℕ}

/-! ## The moves between the parameters `a` -/

/-- the orbit `q` of surfaces with `n` squares contains `S2(1, n - a, 0, *, a, 1)` -/
def La (q : Quot Move) (n a : ℕ) : Prop := Lam q (n - a) a ∧ 0 < a ∧ a + 2 ≤ n

lemma Lam.la {w a : ℕ} (hn : ∀ Y, Quot.mk Move Y = q → size Y = n) (H : Lam q w a) : La q n a := by
  obtain ⟨s, hp, hw, ht₁, ht₂, hh₁, hh₂, e⟩ := id H
  have h1 := hn _ e
  rw [size_S2] at h1
  obtain rfl : w = n - a := by omega
  exact ⟨H, hh₁, by omega⟩

lemma La.has1 {a b c : ℕ} (H : La q n a) (hb : 0 < b) (hc : 0 < c) (h : a + b + c = n)
    (hbc : Nat.Coprime b c) : Has1 q a b c 0 := by
  have h1 := H.1
  rw [show n - a = b + c by omega] at h1
  exact h1.one hb hc hbc

/-- exchange of the roles of the loops, the coprime case -/
lemma La.move {a b c : ℕ} (hn : ∀ Y, Quot.mk Move Y = q → size Y = n) (H : La q n a) (hb : 0 < b)
    (hc : 0 < c) (h : a + b + c = n) (hbc : Nat.Coprime b c) (hab : Nat.Coprime a b) :
    La q n c := (Has1.lam (H.has1 hb hc h hbc).rot.rot hab).la hn

lemma La.flip {a : ℕ} (hn : ∀ Y, Quot.mk Move Y = q → size Y = n) (H : La q n a) :
    La q n (n - 1 - a) := by
  obtain ⟨-, h1, h2⟩ := id H
  exact H.move hn one_pos (by omega) (by omega) (Nat.coprime_one_left _) (Nat.coprime_one_right _)

/-- exchange of the roles of the loops with one descent -/
lemma La.drop {a b c κ m s : ℕ} (hq : PrimQ q) (hn : ∀ Y, Quot.mk Move Y = q → size Y = n)
    (H : Has2 q 1 ((a + b) / a.gcd b) 0 s c (a.gcd b))
    (hm : (s + κ * a.gcd b).gcd ((a + b) / a.gcd b) = m) (h2 : 2 ≤ m)
    (h3 : ∀ g', g' ∣ m - 1 → g' ∣ (a + b) / a.gcd b / m * a.gcd b → Nat.Coprime c g' → g' = 1) :
    La q n c := by
  obtain ⟨w', s', g', H', d1, d2⟩ := H.drop hq hm h2
  obtain rfl := h3 g' d1 d2 (H'.coprime hq)
  exact Lam.la hn ⟨s', H'⟩

/-- **odd `a`** -/
theorem La.odd {a : ℕ} (hq : PrimQ q) (hn : ∀ Y, Quot.mk Move Y = q → size Y = n)
    (hodd : n % 2 = 1) (H : La q n a) (ha : a % 2 = 1) : La q n 1 := by
  obtain ⟨-, h1, h2⟩ := id H
  obtain ⟨s, hs, H1⟩ := (H.has1 (b := n - 1 - a) (c := 1) (by omega) one_pos (by omega)
    (Nat.coprime_one_right _)).rot.rot.turn
  set g := a.gcd (n - 1 - a) with hg
  have hga : g ∣ a := Nat.gcd_dvd_left _ _
  have hgs : g ∣ a + (n - 1 - a) := Dvd.dvd.add hga (Nat.gcd_dvd_right _ _)
  have h2g : ¬ 2 ∣ g := fun h => by have := h.trans hga; omega
  have h2w : 2 ∣ (a + (n - 1 - a)) / g := by
    have h4 : 2 ∣ (a + (n - 1 - a)) / g * g := by rw [Nat.div_mul_cancel hgs]; omega
    exact (Nat.prime_two.dvd_mul.1 h4).resolve_right h2g
  obtain ⟨κ, hκ⟩ := exists_gcd_eq_prime (one_pos.trans H1.2.1) Nat.prime_two h2w h2g
    (Nat.Coprime.coprime_dvd_left (Nat.gcd_dvd_left s g) hs)
  exact La.drop hq hn H1 hκ le_rfl fun g' h5 _ _ => Nat.dvd_one.1 h5

/-- **even `a` prime to three** -/
theorem La.three {a c : ℕ} (hq : PrimQ q) (hn : ∀ Y, Quot.mk Move Y = q → size Y = n)
    (hodd : n % 2 = 1) (H : La q n a) (ha : a % 2 = 0) (ha3 : a % 3 ≠ 0) (h3 : n % 3 = c % 3)
    (hc : c = 2 ∨ c = 4 ∨ c = 6) (hac : a + c < n) : La q n c := by
  have hbc : Nat.Coprime (n - a - c) c := by
    have h2 : Nat.Coprime (n - a - c) 2 :=
      ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).2 (by omega)).symm
    rcases hc with rfl | rfl | rfl
    · exact h2
    · exact Nat.Coprime.pow_right 2 h2
    · exact Nat.Coprime.mul_right h2
        ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).2 (by omega)).symm
  obtain ⟨s, hs, H1⟩ := (H.has1 (b := n - a - c) (c := c) (by omega) (by omega) (by omega)
    hbc).rot.rot.turn
  set g := a.gcd (n - a - c) with hg
  have hga : g ∣ a := Nat.gcd_dvd_left _ _
  have hgs : g ∣ a + (n - a - c) := Dvd.dvd.add hga (Nat.gcd_dvd_right _ _)
  have h3g : ¬ 3 ∣ g := fun h => by have := h.trans hga; omega
  have h3w : 3 ∣ (a + (n - a - c)) / g := by
    have h4 : 3 ∣ (a + (n - a - c)) / g * g := by rw [Nat.div_mul_cancel hgs]; omega
    exact (Nat.prime_three.dvd_mul.1 h4).resolve_right h3g
  obtain ⟨κ, hκ⟩ := exists_gcd_eq_prime (one_pos.trans H1.2.1) Nat.prime_three h3w h3g
    (Nat.Coprime.coprime_dvd_left (Nat.gcd_dvd_left s g) hs)
  refine La.drop hq hn H1 hκ (by norm_num) fun g' h5 _ h6 => ?_
  rcases (Nat.dvd_prime Nat.prime_two).1 h5 with h7 | h7
  · exact h7
  · rw [h7] at h6
    have h8 : 2 ∣ c.gcd 2 := Nat.dvd_gcd (by omega) dvd_rfl
    rw [h6] at h8; omega

/-- **`a = T y` with a power `T` of three** -/
theorem La.pow {T k y z c : ℕ} (hq : PrimQ q) (hn : ∀ Y, Quot.mk Move Y = q → size Y = n)
    (hT : T = 3 ^ k) (H : La q n (T * y)) (hz : 0 < z) (hc : 0 < c) (h : T * y + T * z + c = n)
    (hyz : Nat.Coprime y z) (h1 : (y + z) % 3 = 2) (hzc : Nat.Coprime (T * z) c) : La q n c := by
  have hT0 : 0 < T := hT ▸ pow_pos (by norm_num) k
  have hy : 0 < y := Nat.pos_of_ne_zero fun h => by have := H.2.1; rw [h, mul_zero] at this; omega
  have cop : ∀ {x : ℕ}, ¬ 3 ∣ x → Nat.Coprime T x := fun h => by
    rw [hT]; exact ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).2 h).pow_left k
  obtain ⟨s, hs, H1⟩ := (H.has1 (Nat.mul_pos hT0 hz) hc h hzc).rot.rot.turn
  have hg : (T * y).gcd (T * z) = T := by rw [Nat.gcd_mul_left, hyz.gcd_eq_one, mul_one]
  have hw : (T * y + T * z) / (T * y).gcd (T * z) = y + z := by
    rw [hg, ← Nat.mul_add, Nat.mul_div_cancel_left _ hT0]
  obtain ⟨κ, -, hκ⟩ := exists_mul_mod (w := y + z) (τ := T) (a := s) (b := 0) (by omega)
    (by rw [Nat.gcd_comm, (cop (x := y + z) (by omega)).gcd_eq_one]; exact Nat.modEq_one)
  rw [Nat.zero_mod] at hκ
  refine La.drop (κ := κ) (m := y + z) hq hn H1 ?_ (by omega) fun g' h5 h6 _ => ?_
  · rw [hw, hg]; exact Nat.gcd_eq_right (Nat.dvd_of_mod_eq_zero hκ)
  · rw [hw, hg, Nat.div_self (by omega), one_mul] at h6
    refine Nat.dvd_one.1 ?_
    rw [← (cop (x := y + z - 1) (by omega)).gcd_eq_one]
    exact Nat.dvd_gcd h6 h5

/-- the class of the even parameters -/
def hub (n : ℕ) : ℕ := if n % 3 = 0 then 6 else if n % 3 = 1 then 4 else 2

/-- `n ≡ 1` modulo `3`, `a` prime to three -/
lemma La.one_mod {a : ℕ} (hq : PrimQ q) (hn : ∀ Y, Quot.mk Move Y = q → size Y = n)
    (h5 : 5 ≤ n) (hodd : n % 2 = 1) (h1 : n % 3 = 1) (H : La q n a) (ha : a % 2 = 0)
    (ha3 : a % 3 ≠ 0) : La q n 4 := by
  by_cases h : a + 4 < n
  · exact H.three hq hn hodd ha ha3 h1 (by omega) h
  · have h2 := H.2.2
    have H1 := H.flip hn
    rw [show n - 1 - a = 2 by omega] at H1
    exact H1.three hq hn hodd (by norm_num) (by norm_num) h1 (by omega) (by omega)

/-- `n ≡ 1` modulo `3`, `a` a multiple of three in the first half -/
lemma La.one_mod' {a : ℕ} (hq : PrimQ q) (hn : ∀ Y, Quot.mk Move Y = q → size Y = n)
    (h5 : 5 ≤ n) (hodd : n % 2 = 1) (h1 : n % 3 = 1) (H : La q n a) (ha : a % 2 = 0)
    (ha3 : a % 3 = 0) (hle : 2 * a ≤ n - 1) : La q n 4 := by
  obtain ⟨-, ha0, h2⟩ := id H
  obtain ⟨k, y, hy, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd ha0.ne' 3 (by norm_num)
  obtain ⟨T, hT⟩ : ∃ T, T = 3 ^ k := ⟨_, rfl⟩
  rw [← hT] at H ha ha0 ha3 h2 hle
  have hT2 : T % 2 = 1 := by rw [hT]; exact Nat.odd_iff.1 (Odd.pow (by decide))
  have hT3 : T % 3 = 0 := by
    have h3 : 3 ∣ T * y := Nat.dvd_of_mod_eq_zero ha3
    exact Nat.mod_eq_zero_of_dvd ((Nat.prime_three.dvd_mul.1 h3).resolve_right hy)
  have hy2 : y % 2 = 0 := by
    have h3 : 2 ∣ T * y := Nat.dvd_of_mod_eq_zero ha
    exact Nat.mod_eq_zero_of_dvd ((Nat.prime_two.dvd_mul.1 h3).resolve_left (by omega))
  have cop : ∀ {x : ℕ}, ¬ 3 ∣ x → Nat.Coprime T x := fun h => by
    rw [hT]; exact ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).2 h).pow_left k
  have hTy : T * 1 ≤ T * y := Nat.mul_le_mul_left _ (by omega)
  rcases (by omega : y % 3 = 1 ∨ y = 2 ∨ (y % 3 = 2 ∧ 3 ≤ y)) with h3 | rfl | ⟨h3, h4⟩
  · have H1 : La q n (n - T * y - T * 1) :=
      H.pow hq hn hT one_pos (by omega) (by omega) (Nat.coprime_one_right _) (by omega)
        (by rw [mul_one]; exact cop (by omega))
    exact H1.one_mod hq hn h5 hodd h1 (by omega) (by omega)
  · have H1 : La q n 2 := by
      refine H.move hn (b := n - T * 2 - 2) (by omega) two_pos (by omega) ?_ ?_
      · exact ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).2 (by omega)).symm
      · exact Nat.Coprime.mul_left (cop (by omega))
          ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).2 (by omega))
    exact H1.one_mod hq hn h5 hodd h1 (by norm_num) (by norm_num)
  · have h6 : T * 3 ≤ T * y := Nat.mul_le_mul_left _ h4
    have H1 : La q n (n - T * y - T * 3) :=
      H.pow hq hn hT (by norm_num) (by omega) (by omega)
        ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).2 hy).symm (by omega)
        (Nat.Coprime.mul_left (cop (by omega))
          ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).2 (by omega)))
    exact H1.one_mod hq hn h5 hodd h1 (by omega) (by omega)

/-- **even `a`** -/
theorem La.even {a : ℕ} (hq : PrimQ q) (hn : ∀ Y, Quot.mk Move Y = q → size Y = n)
    (h5 : 5 ≤ n) (hodd : n % 2 = 1) (H : La q n a) (ha : a % 2 = 0) : La q n (hub n) := by
  obtain ⟨-, h1, h2⟩ := id H
  have H' := H.flip hn
  unfold hub
  split_ifs with c0 c1
  · -- `n ≡ 0`
    have h6 : ∀ {a}, La q n a → a % 2 = 0 → a % 3 ≠ 0 → a + 6 < n → La q n 6 := fun H ha ha3 h =>
      H.three hq hn hodd ha ha3 (by omega) (by omega) h
    by_cases c2 : a % 3 = 0
    · exact h6 H' (by omega) (by omega) (by omega)
    by_cases c3 : a + 6 < n
    · exact h6 H ha c2 c3
    by_cases c4 : n = 9
    · subst c4
      have H1 : La q 9 2 := by
        rcases (by omega : a = 4 ∨ a = 6) with rfl | rfl
        · exact H.move hn (b := 3) (c := 2) (by norm_num) (by norm_num) (by norm_num)
            (by norm_num) (by norm_num)
        · omega
      exact h6 H1 (by norm_num) (by norm_num) (by norm_num)
    · exact h6 H' (by omega) (by omega) (by omega)
  · -- `n ≡ 1`
    by_cases c2 : a % 3 = 0
    · by_cases c3 : 2 * a ≤ n - 1
      · exact H.one_mod' hq hn h5 hodd c1 ha c2 c3
      · exact H'.one_mod' hq hn h5 hodd c1 (by omega) (by omega) (by omega)
    · exact H.one_mod hq hn h5 hodd c1 ha c2
  · -- `n ≡ 2`
    by_cases c2 : a % 3 = 0
    · exact H'.three hq hn hodd (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact H.three hq hn hodd ha c2 (by omega) (by omega) (by omega)

/-! ## The number of integral Weierstrass points -/

section Weierstrass

variable {a b c t : ℕ}

set_option maxHeartbeats 1600000 in
/-- **the number of integral Weierstrass points of a one-cylinder surface of height one** with
`a + b + c` odd: one if the three loops are odd, three if only the second is -/
lemma numW_S1 (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (ht : t < a + b + c) (hb2 : b % 2 = 1) :
    (a % 2 = 1 → c % 2 = 1 → numW (r1 a b c 1) (u1 a b c t 1 ht one_pos) = 1) ∧
      (a % 2 = 0 → c % 2 = 0 → numW (r1 a b c 1) (u1 a b c t 1 ht one_pos) = 3) := by
  have hT : ∀ k, ((T1 a b c t ht)⁻¹ k).1 = t1' a b c t k.1 := fun _ => rfl
  have hGR : ∀ k, G1 (b := b) (c := c) ha ht (R1 k) = R1⁻¹ (G1 ha ht k) := fun k => by
    have := k.2
    apply Fin.ext
    rw [R1_inv]
    change g1 a b c t (R1 k).1 = if g1 a b c t k = 0 then _ else g1 a b c t k - 1
    rw [R1_val]
    generalize e1 : (if k.1 + 1 < a + b + c then k.1 + 1 else 0) = x
    generalize e2 : g1 a b c t k = y
    unfold g1 at e2 ⊢
    split_ifs at e1 e2 ⊢ <;> omega
  have hGT : ∀ k, G1 ha ht (T1 a b c t ht k) = (T1 a b c t ht)⁻¹ (G1 ha ht k) := fun k => by
    have := k.2
    apply Fin.ext
    rw [hT]
    change g1 a b c t (t1 a b c t k) = t1' a b c t (g1 a b c t k)
    generalize e1 : t1 a b c t k = x
    generalize e2 : g1 a b c t k = y
    unfold t1 at e1; unfold g1 at e2 ⊢; unfold t1'
    dsimp only at e1 ⊢
    split_ifs at e1 e2 ⊢ <;> omega
  rw [numW_of_half (isH2_1 ha hb hc ht one_pos)
    (isHalf_S R1 (T1 a b c t ht) (fun _ => 1) (fun _ => one_pos) (fun _ => rfl) (G1 ha ht)
      (fun _ => rfl) hGR hGT),
    ncard_fixed_S R1 (T1 a b c t ht) (fun _ => 1) (fun _ => one_pos) (fun _ => rfl) (G1 ha ht)
      (fun _ => rfl) hGR hGT,
    show {b : Fin (a + _ + c) | 2 ∣ 1 ∧ G1 ha ht b = R1⁻¹ b}.ncard = 0 from
      ncard_fin_zero fun k hk => by have := hk.1; omega]
  have key : ∀ k : Fin (a + b + c), (¬ Sing R1 (T1 a b c t ht) k ∧
      G1 ha ht k = R1⁻¹ ((T1 a b c t ht)⁻¹ k)) ↔
      2 * k.1 = a ∨ 2 * k.1 = 2 * a + b ∨ 2 * k.1 = 2 * a + 2 * b + c := fun k => by
    have := k.2
    rw [sing_T1 ha hb hc ht, Fin.ext_iff, R1_inv, hT]
    change _ ∧ g1 a b c t k = _ ↔ _
    generalize e1 : t1' a b c t k = x
    unfold t1' at e1; unfold g1
    dsimp only at e1
    split_ifs at e1 ⊢ <;> omega
  constructor
  · intro h1 h2
    rw [ncard_fin_zero fun k hk => by have := (key k).1 hk; omega]
  · intro h1 h2
    rw [ncard_fin_two (a / 2) (a + b + c / 2) (by omega) (by omega) (by omega)
      fun k => (key k).trans (by omega)]

end Weierstrass

lemma La.weier {a : ℕ} (hodd : n % 2 = 1) (H : La q n a) {Y : Surf} (hY : Quot.mk Move Y = q) :
    (a % 2 = 1 → sW Y = 1) ∧ (a % 2 = 0 → sW Y = 3) := by
  obtain ⟨-, h1, h2⟩ := id H
  obtain ⟨ha, hb, hc, ht, e⟩ := H.has1 (b := 1) (c := n - 1 - a) one_pos (by omega) (by omega)
    (Nat.coprime_one_left _)
  have h3 : sW Y = numW (r1 a 1 (n - 1 - a) 1) (u1 a 1 (n - 1 - a) 0 1 ht one_pos) := by
    let _ := Fintype.ofFinite (Sq1 a 1 (n - 1 - a) 1)
    rw [← eq_of_orbit sW_shear sW_turn (e.trans hY.symm)]
    exact sW_ofPair (isH2_1 ha hb hc ht one_pos)
  have h4 := numW_S1 ha hb hc ht rfl
  rw [h3]
  exact ⟨fun h => h4.1 h (by omega), fun h => h4.2 h (by omega)⟩

/-- **McMullen's classification**, "distinguished by one or three integral Weierstrass points
including the zero" (tex 5967–5969): two primitive orbits of the same odd degree `n ≥ 5` with the
same number of integral Weierstrass points are equal. -/
theorem mcMullenDistinct : McMullenDistinct data wp := by
  rintro n h5 hn _ _ ⟨Y, hY, rfl, hP⟩ ⟨Y', hY', rfl, hP'⟩ hw
  have hodd : n % 2 = 1 := Nat.odd_iff.1 hn
  have main : ∀ Y : Surf, size Y = n → Prim Y → PrimQ (Quot.mk Move Y) ∧
      (∀ Z, Quot.mk Move Z = Quot.mk Move Y → size Z = n) ∧ ∃ a, La (Quot.mk Move Y) n a := by
    intro Y hY hP
    have hq : PrimQ (Quot.mk Move Y) := fun Z hZ => (data.prim_orbit Z Y hZ).2 hP
    have hs : ∀ Z, Quot.mk Move Z = Quot.mk Move Y → size Z = n := fun Z hZ =>
      (eq_of_orbit size_shear size_turn hZ).trans hY
    obtain ⟨w, s, a, g, H⟩ := exists_one hq Y rfl
    obtain ⟨w', a', H'⟩ := exists_lam hq g w s a H
    exact ⟨hq, hs, a', H'.la hs⟩
  obtain ⟨hq, hs, a, H⟩ := main Y (mem_surfs.1 hY) hP
  obtain ⟨hq', hs', a', H'⟩ := main Y' (mem_surfs.1 hY') hP'
  have e : sW Y = sW Y' := hw
  have h1 := H.weier hodd rfl
  have h2 := H'.weier hodd rfl
  change Quot.mk Move Y = Quot.mk Move Y'
  rcases Nat.mod_two_eq_zero_or_one a with ha | ha <;>
    rcases Nat.mod_two_eq_zero_or_one a' with ha' | ha'
  · exact (H.even hq hs h5 hodd ha).1.eq (H'.even hq' hs' h5 hodd ha').1
  · rw [h1.2 ha, h2.1 ha'] at e; omega
  · rw [h1.1 ha, h2.2 ha'] at e; omega
  · exact (H.odd hq hs hodd ha).1.eq (H'.odd hq' hs' hodd ha').1

end Sq
end RationalBilliards
