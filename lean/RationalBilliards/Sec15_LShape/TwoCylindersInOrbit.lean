/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec15_LShape.ShortCycleInOrbit

/-!
# Every primitive orbit has a surface with two cylinders, both easy

Fifth part of an elementary proof of the part of McMullen's classification that Theorems 1.8 and
1.9 use (paper v14, tex 5967–5969).

* `Has2.drop`: from `S2(1, w, 0, s, a, g)` with `m = gcd(s + κ g, w) ≥ 2` the orbit reaches some
  `S2(1, *, 0, *, a, g')` with `g' ∣ m - 1` and `g' ∣ (w/m) g`;
* `Lam q a`: the orbit contains `S2(1, w, 0, *, a, 1)`; `Lam.eq`: such an orbit is determined by
  `a` and the number of squares; `Lam.one`: it contains `S1(a, b, c)` for all coprime `b + c = w`;
* **`exists_lam`**: every primitive orbit contains some `S2(1, w, 0, *, a, 1)`.
-/

open Set Function Equiv

namespace RationalBilliards
namespace Sq

variable {q : Quot Move}

/-- **the descent**: two quarter turns -/
theorem Has2.drop {w s a g κ m : ℕ} (hq : PrimQ q) (H : Has2 q 1 w 0 s a g)
    (hm : (s + κ * g).gcd w = m) (h2 : 2 ≤ m) :
    ∃ w' s' g', Has2 q 1 w' 0 s' a g' ∧ g' ∣ m - 1 ∧ g' ∣ w / m * g := by
  have hw0 : 0 < w := one_pos.trans H.2.1
  have H1 := H.shear κ
  rw [Nat.mod_one] at H1
  have e1 : w.gcd ((s + κ * g) % w) = m := by
    rw [Nat.gcd_comm, ← Nat.gcd_rec, Nat.gcd_comm, hm]
  obtain ⟨t₁, t₂, H2⟩ := H1.turn (by rw [e1]; omega)
  rw [e1, Nat.gcd_zero_right, Nat.div_one, one_mul] at H2
  set P := w / m * g with hP
  have hP0 : 0 < P := H2.1
  obtain ⟨hp, hPQ, ht₁, ht₂, hh₁, -⟩ := id H2
  have ha : 0 < a := by omega
  -- a shear that kills the second twist, and one that makes the first divisor small
  obtain ⟨j, hj⟩ := exists_gcd_add (A := t₁ + (P + a - t₂) * (m - 1)) (B := (P + a) * (m - 1)) hP0
  have H3 := H2.shear (P + a - t₂ + j * (P + a))
  have e2 : (t₂ + (P + a - t₂ + j * (P + a)) * 1) % (P + a) = 0 := by
    rw [mul_one, ← Nat.add_assoc, Nat.add_sub_cancel' ht₂.le, Nat.add_mul_mod_self_right,
      Nat.mod_self]
  rw [e2] at H3
  obtain ⟨t₁', t₂', H4⟩ := H3.turn (by rw [Nat.gcd_zero_right]; exact hPQ)
  rw [Nat.gcd_zero_right, Nat.div_self (by omega), one_mul, Nat.add_sub_cancel_left] at H4
  have e3 : P.gcd ((t₁ + (P + a - t₂ + j * (P + a)) * (m - 1)) % P) =
      ((t₁ + (P + a - t₂) * (m - 1)).gcd ((P + a) * (m - 1))).gcd P := by
    rw [Nat.gcd_comm, ← Nat.gcd_rec, Nat.gcd_comm, ← hj]; congr 1; ring
  rw [e3] at H4
  set g' := ((t₁ + (P + a - t₂) * (m - 1)).gcd ((P + a) * (m - 1))).gcd P with hg'
  obtain rfl : t₁' = 0 := by have := H4.2.2.1; omega
  refine ⟨_, _, _, H4, ?_, Nat.gcd_dvd_right _ _⟩
  have hc : Nat.Coprime g' a := (H4.coprime hq).symm
  have d1 : g' ∣ (P + a) * (m - 1) := (Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_right _ _)
  have d2 : g' ∣ P := Nat.gcd_dvd_right _ _
  rw [Nat.add_mul] at d1
  exact hc.dvd_of_dvd_mul_left ((Nat.dvd_add_right (d2.mul_right _)).1 d1)

/-! ## The surfaces `S2(1, w, 0, *, a, 1)` -/

/-- the orbit `q` contains `S2(1, w, 0, s, a, 1)` for some `s` -/
def Lam (q : Quot Move) (w a : ℕ) : Prop := ∃ s, Has2 q 1 w 0 s a 1

lemma Lam.all {w a s : ℕ} (H : Lam q w a) (hs : s < w) : Has2 q 1 w 0 s a 1 := by
  obtain ⟨s₀, H⟩ := H
  have hs₀ : s₀ < w := H.2.2.2.1
  have h := H.shear (w - s₀ + s)
  rwa [Nat.mod_one, show s₀ + (w - s₀ + s) * 1 = s + w by omega, Nat.add_mod_right,
    Nat.mod_eq_of_lt hs] at h

lemma Lam.eq {q' : Quot Move} {w a : ℕ} (H : Lam q w a) (H' : Lam q' w a) : q = q' := by
  have hw : 0 < w := by obtain ⟨s, H⟩ := H; exact one_pos.trans H.2.1
  obtain ⟨_, _, _, _, _, _, e⟩ := H.all hw
  obtain ⟨_, _, _, _, _, _, e'⟩ := H'.all hw
  exact e.symm.trans e'

lemma exists_neg_inv {w c : ℕ} (hw : 0 < w) (h : Nat.Coprime w c) :
    ∃ s < w, (s * c + 1) % w = 0 := by
  obtain ⟨s, hs, h3⟩ := exists_mul_mod (w := w) (τ := c) (a := 1) (b := 0) hw
    (by rw [h.gcd_eq_one]; exact Nat.modEq_one)
  rw [h.gcd_eq_one, Nat.div_one] at hs
  exact ⟨s, hs, by rw [add_comm, h3, Nat.zero_mod]⟩

lemma Lam.one {a b c : ℕ} (H : Lam q (b + c) a) (hb : 0 < b) (hc : 0 < c)
    (h : Nat.Coprime b c) : Has1 q a b c 0 := by
  obtain ⟨s, hs, h1⟩ := exists_neg_inv (w := b + c) (c := c) (by omega)
    (Nat.coprime_add_self_left.2 h)
  have := (one_iff_two hb hc hs h h1 one_pos).2 (H.all hs)
  rwa [one_mul, one_mul] at this

lemma Has1.lam {a b c : ℕ} (H : Has1 q a b c 0) (h : Nat.Coprime b c) : Lam q (b + c) a := by
  obtain ⟨s, -, h1⟩ := H.turn
  rw [h.gcd_eq_one, Nat.div_one] at h1
  exact ⟨s, h1⟩

/-- **every primitive orbit contains some `S2(1, w, 0, *, a, 1)`** -/
theorem exists_lam (hq : PrimQ q) : ∀ g w s a : ℕ, Has2 q 1 w 0 s a g → ∃ w a, Lam q w a := by
  intro g
  induction g using Nat.strong_induction_on with
  | _ g ih =>
  intro w s a H
  obtain ⟨-, hw1, -, hs, ha, hg, -⟩ := id H
  have hw0 : 0 < w := by omega
  have hag : Nat.Coprime a g := H.coprime hq
  by_cases hg1 : g = 1
  · subst hg1; exact ⟨w, a, s, H⟩
  -- the descent, when it gives a smaller height
  have step : ∀ m κ, (s + κ * g).gcd w = m → 2 ≤ m → m ≤ g → ∃ w a, Lam q w a := by
    intro m κ hm h2 hmg
    obtain ⟨w', s', g', H', hd, -⟩ := H.drop hq hm h2
    exact ih g' (by have := Nat.le_of_dvd (by omega) hd; omega) _ _ _ H'
  obtain ⟨κ, hκ⟩ := exists_gcd_add (A := s) (B := g) hw0
  by_cases hd : 2 ≤ (s.gcd g).gcd w
  · exact step _ κ hκ hd
      (Nat.le_of_dvd hg ((Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_right _ _)))
  have hd1 : (s.gcd g).gcd w = 1 := by
    have := Nat.gcd_pos_of_pos_right (s.gcd g) hw0; omega
  -- a small residue
  set g₀ := w.gcd g with hg₀
  have hg₀0 : 0 < g₀ := Nat.gcd_pos_of_pos_left _ hw0
  have hg₀g : g₀ ∣ g := Nat.gcd_dvd_right _ _
  have hg₀w : g₀ ∣ w := Nat.gcd_dvd_left _ _
  have hsg : Nat.Coprime g₀ s := by
    refine Nat.dvd_one.1 (hd1 ▸ Nat.dvd_gcd (Nat.dvd_gcd (Nat.gcd_dvd_right _ _) ?_) ?_)
    · exact (Nat.gcd_dvd_left _ _).trans hg₀g
    · exact (Nat.gcd_dvd_left _ _).trans hg₀w
  obtain ⟨c, hc0, hcg, hcw, hc1⟩ : ∃ c, 0 < c ∧ c < g ∧ c < w ∧ (c * s + 1) % g₀ = 0 := by
    by_cases h : g₀ = 1
    · exact ⟨1, one_pos, by omega, hw1, by rw [h, Nat.mod_one]⟩
    · obtain ⟨c, h1, h2⟩ := exists_neg_inv hg₀0 hsg
      refine ⟨c, Nat.pos_of_ne_zero fun h3 => ?_, h1.trans_le (Nat.le_of_dvd hg hg₀g),
        h1.trans_le (Nat.le_of_dvd hw0 hg₀w), h2⟩
      rw [h3, zero_mul, zero_add, Nat.mod_eq_of_lt (by omega)] at h2
      omega
  have hdc : g₀ ∣ c * s + 1 := Nat.dvd_of_mod_eq_zero hc1
  by_cases hcop : Nat.Coprime w c
  · obtain ⟨s', hs', h1⟩ := exists_neg_inv hw0 hcop
    have h2 : g₀ ∣ s' * c + 1 := hg₀w.trans (Nat.dvd_of_mod_eq_zero h1)
    -- the two twists agree modulo `g₀`
    have h3 : s ≡ s' [MOD g₀] := by
      have h4 : Nat.Coprime g₀ c := by
        refine Nat.dvd_one.1 ?_
        exact (Nat.dvd_add_right ((Nat.gcd_dvd_right _ _).mul_right s)).1
          ((Nat.gcd_dvd_left _ _).trans hdc)
      refine Nat.ModEq.cancel_left_of_coprime h4 (Nat.ModEq.add_right_cancel' 1 ?_)
      rw [mul_comm c s']
      exact ((Nat.modEq_zero_iff_dvd).2 hdc).trans ((Nat.modEq_zero_iff_dvd).2 h2).symm
    obtain ⟨k, -, hk⟩ := exists_mul_mod hw0 h3
    have H1 := H.shear k
    rw [Nat.mod_one, hk, Nat.mod_eq_of_lt hs'] at H1
    obtain ⟨b, hb⟩ : ∃ b, w = b + c := ⟨w - c, by omega⟩
    subst hb
    have hbc : Nat.Coprime b c := Nat.coprime_add_self_left.1 hcop
    have H2 := (one_iff_two (by omega) hc0 hs' hbc h1 hg).2 H1
    obtain ⟨s'', -, H3⟩ := H2.rot.turn
    have h5 : (g * c).gcd a ≤ c := by
      rw [Nat.Coprime.gcd_mul_left_cancel c hag.symm]
      exact Nat.le_of_dvd hc0 (Nat.gcd_dvd_left _ _)
    exact ih _ (by omega) _ _ _ H3
  · obtain ⟨l, hl, hlw, hlc⟩ := Nat.Prime.not_coprime_iff_dvd.1 hcop
    have hlg : ¬ l ∣ g := fun h => by
      have h1 : l ∣ c * s + 1 := (Nat.dvd_gcd hlw h).trans hdc
      exact hl.one_lt.ne' (Nat.dvd_one.1 ((Nat.dvd_add_right (hlc.mul_right s)).1 h1))
    obtain ⟨κ, hκ⟩ := exists_gcd_eq_prime hw0 hl hlw hlg hd1
    exact step l κ hκ hl.two_le ((Nat.le_of_dvd hc0 hlc).trans hcg.le)

end Sq
end RationalBilliards
