/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec15_LShape.ShortCycles

/-!
# Every primitive orbit has a surface with a horizontal cycle of length one

Fourth part of an elementary proof of the part of McMullen's classification that Theorems 1.8 and
1.9 use (paper v14, tex 5967–5969).

* `exists_gcd_add`, `exists_gcd_eq_prime`: two lemmas on `gcd(s + κ g, w)`;
* `Has2 q p w t₁ t₂ h₁ h₂`, `Has1 q a b c`: the orbit `q` contains the surface with these data.
* **`exists_one`**: a primitive orbit contains some `S2(1, w, 0, s, a, g)`.
-/

open Set Function Equiv

namespace RationalBilliards
namespace Sq

/-! ## Two lemmas on greatest common divisors -/

section Gcd

lemma exists_coprime_add {A B P : ℕ} (hP : 0 < P) (h : (A.gcd B).gcd P = 1) :
    ∃ κ, Nat.Coprime (A + κ * B) P := by
  refine ⟨∏ p ∈ P.primeFactors.filter (fun p => ¬ p ∣ A), p, Nat.Coprime.symm ?_⟩
  refine Nat.coprime_of_dvd fun k hk hkP hkA => ?_
  by_cases h1 : k ∣ A
  · have h2 := (Nat.dvd_add_right h1).1 hkA
    rcases hk.dvd_mul.1 h2 with h3 | h3
    · obtain ⟨p, hp, h4⟩ := (Prime.dvd_finsetProd_iff hk.prime _).1 h3
      rw [Finset.mem_filter] at hp
      have h5 := (Nat.prime_dvd_prime_iff_eq hk (Nat.prime_of_mem_primeFactors hp.1)).1 h4
      exact hp.2 (h5 ▸ h1)
    · have := Nat.dvd_gcd (Nat.dvd_gcd h1 h3) hkP
      rw [h] at this
      exact hk.one_lt.ne' (Nat.dvd_one.1 this)
  · refine h1 ((Nat.dvd_add_left (Dvd.dvd.mul_right ?_ B)).1 hkA)
    exact Finset.dvd_prod_of_mem _
      (Finset.mem_filter.2 ⟨Nat.mem_primeFactors.2 ⟨hk, hkP, hP.ne'⟩, h1⟩)

/-- the least greatest common divisor in an arithmetic progression -/
lemma exists_gcd_add {A B P : ℕ} (hP : 0 < P) :
    ∃ κ, (A + κ * B).gcd P = (A.gcd B).gcd P := by
  have hd : 0 < (A.gcd B).gcd P := Nat.gcd_pos_of_pos_right _ hP
  obtain ⟨A', hA⟩ : (A.gcd B).gcd P ∣ A := (Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_left _ _)
  obtain ⟨B', hB⟩ : (A.gcd B).gcd P ∣ B := (Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_right _ _)
  obtain ⟨P', hP'⟩ : (A.gcd B).gcd P ∣ P := Nat.gcd_dvd_right _ _
  set d := (A.gcd B).gcd P with hdd
  have h1 : (A'.gcd B').gcd P' = 1 := by
    have : d * ((A'.gcd B').gcd P') = d * 1 := by
      rw [← Nat.gcd_mul_left, ← Nat.gcd_mul_left, ← hA, ← hB, ← hP', mul_one]
    exact Nat.eq_of_mul_eq_mul_left hd this
  obtain ⟨κ, hκ⟩ := exists_coprime_add (Nat.pos_of_ne_zero fun h => by
    rw [h, mul_zero] at hP'; omega) h1
  refine ⟨κ, ?_⟩
  conv_lhs => rw [hA, hB, hP']
  rw [show d * A' + κ * (d * B') = d * (A' + κ * B') by ring, Nat.gcd_mul_left, hκ, mul_one]

lemma exists_gcd_eq_prime {s g w l : ℕ} (hw : 0 < w) (hl : l.Prime) (hlw : l ∣ w) (hlg : ¬ l ∣ g)
    (h : (s.gcd g).gcd w = 1) : ∃ κ, (s + κ * g).gcd w = l := by
  have h2 : Nat.Coprime (l ^ 2) g := ((Nat.Prime.coprime_iff_not_dvd hl).2 hlg).pow_left 2
  obtain ⟨κ₀, -, h3⟩ := exists_mul_mod (w := l ^ 2) (τ := g) (a := s) (b := l)
    (pow_pos hl.pos 2) (by rw [h2.gcd_eq_one]; exact Nat.modEq_one)
  obtain ⟨j, hj⟩ := exists_gcd_add (A := s + κ₀ * g) (B := l ^ 2 * g) hw
  refine ⟨κ₀ + j * l ^ 2, ?_⟩
  rw [show s + (κ₀ + j * l ^ 2) * g = s + κ₀ * g + j * (l ^ 2 * g) by ring, hj]
  set A := s + κ₀ * g with hA
  have hl2 : l < l ^ 2 := by nlinarith [hl.one_lt]
  rw [Nat.mod_eq_of_lt hl2] at h3
  have hAl : l ∣ A := by
    rw [← Nat.div_add_mod A (l ^ 2), h3]
    exact Dvd.dvd.add ((dvd_pow_self l two_ne_zero).mul_right _) dvd_rfl
  have hA2 : A.gcd (l ^ 2) = l := by
    rw [Nat.gcd_comm, Nat.gcd_rec, h3]
    exact Nat.gcd_eq_left (dvd_pow_self l two_ne_zero)
  refine Nat.dvd_antisymm ?_
    (Nat.dvd_gcd (Nat.dvd_gcd hAl ((dvd_pow_self l two_ne_zero).mul_right _)) hlw)
  set D := (A.gcd (l ^ 2 * g)).gcd w with hD
  have d1 : D ∣ A := (Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_left _ _)
  have d2 : D ∣ l ^ 2 * g := (Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_right _ _)
  have d3 : D ∣ w := Nat.gcd_dvd_right _ _
  have h4 : Nat.Coprime D g := by
    refine Nat.dvd_one.1 (h ▸ Nat.dvd_gcd (Nat.dvd_gcd ?_ (Nat.gcd_dvd_right _ _))
      ((Nat.gcd_dvd_left _ _).trans d3))
    have h5 : D.gcd g ∣ A := (Nat.gcd_dvd_left _ _).trans d1
    exact (Nat.dvd_add_left ((Nat.gcd_dvd_right _ _).mul_left κ₀)).1 h5
  rw [← hA2]
  exact Nat.dvd_gcd d1 (h4.dvd_of_dvd_mul_right d2)

end Gcd

/-! ## The surfaces of an orbit -/

/-- the orbit `q` contains the two-cylinder surface with these data -/
def Has2 (q : Quot Move) (p w t₁ t₂ h₁ h₂ : ℕ) : Prop :=
  ∃ (hp : 0 < p) (hw : p < w) (ht₁ : t₁ < p) (ht₂ : t₂ < w) (hh₁ : 0 < h₁) (hh₂ : 0 < h₂),
    Quot.mk Move (S2 hp hw ht₁ ht₂ hh₁ hh₂) = q

/-- the orbit `q` contains the one-cylinder surface of height one with these data -/
def Has1 (q : Quot Move) (a b c t : ℕ) : Prop :=
  ∃ (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (ht : t < a + b + c),
    Quot.mk Move (S1 ha hb hc ht one_pos) = q

/-- the orbit `q` consists of primitive surfaces -/
def PrimQ (q : Quot Move) : Prop := ∀ Y, Quot.mk Move Y = q → Prim Y

variable {q : Quot Move}

lemma Has2.shear {p w t₁ t₂ h₁ h₂ : ℕ} (H : Has2 q p w t₁ t₂ h₁ h₂) (k : ℕ) :
    Has2 q p w ((t₁ + k * h₁) % p) ((t₂ + k * h₂) % w) h₁ h₂ := by
  induction k with
  | zero =>
    obtain ⟨hp, hw, ht₁, ht₂, hh₁, hh₂, e⟩ := H
    simp only [zero_mul, add_zero, Nat.mod_eq_of_lt ht₁, Nat.mod_eq_of_lt ht₂]
    exact ⟨hp, hw, ht₁, ht₂, hh₁, hh₂, e⟩
  | succ k ih =>
    obtain ⟨hp, hw, ht₁, ht₂, hh₁, hh₂, e⟩ := ih
    rw [← mkM_shear, shear_S2] at e
    have e1 : (t₁ + (k + 1) * h₁) % p = ((t₁ + k * h₁) % p + h₁) % p := by
      rw [Nat.mod_add_mod]; congr 1; ring
    have e2 : (t₂ + (k + 1) * h₂) % w = ((t₂ + k * h₂) % w + h₂) % w := by
      rw [Nat.mod_add_mod]; congr 1; ring
    rw [e1, e2]
    exact ⟨hp, hw, _, _, hh₁, hh₂, e⟩

lemma Has2.turn {p w t₁ t₂ h₁ h₂ : ℕ} (H : Has2 q p w t₁ t₂ h₁ h₂) (hm : p < w.gcd t₂) :
    ∃ t₁' t₂', Has2 q (w / w.gcd t₂ * h₂) (p / p.gcd t₁ * (w / w.gcd t₂ * h₂ + h₁)) t₁' t₂'
      (w.gcd t₂ - p) (p.gcd t₁) := by
  obtain ⟨hp, hw, ht₁, ht₂, hh₁, hh₂, e⟩ := H
  obtain ⟨hP, hPQ, t₁', t₂', h1, h2, k1, k2, e'⟩ := turn_S2 hw ht₁ ht₂ hh₁ hh₂ hp hm
  rw [← mkM_turn, e'] at e
  exact ⟨t₁', t₂', hP, hPQ, h1, h2, k1, k2, e⟩

lemma Has1.zero {a b c t : ℕ} (H : Has1 q a b c t) : Has1 q a b c 0 := by
  obtain ⟨n, hn⟩ : ∃ n, n = a + b + c - t := ⟨_, rfl⟩
  induction n generalizing t with
  | zero => obtain ⟨-, -, -, ht, -⟩ := H; omega
  | succ n ih =>
    obtain ⟨ha, hb, hc, ht, e⟩ := H
    have ht' : (if t + 1 < a + b + c then t + 1 else 0) < a + b + c := by split_ifs <;> omega
    rw [← mkM_shear, shear_S1 ha hb hc ht ht'] at e
    by_cases h : t + 1 < a + b + c
    · refine ih (t := t + 1) ⟨ha, hb, hc, h, ?_⟩ (by omega)
      rw [← e]; congr 2; exact (ite_eq_left h).symm
    · refine ⟨ha, hb, hc, by omega, ?_⟩
      rw [← e]; congr 2; exact (ite_eq_right h).symm

lemma Has1.rot {a b c : ℕ} (H : Has1 q a b c 0) : Has1 q b c a 0 := by
  obtain ⟨ha, hb, hc, ht, e⟩ := H
  obtain ⟨t', ht', e'⟩ := rot_S1 ha hb hc ht one_pos
  exact Has1.zero (t := t') ⟨hb, hc, ha, ht', e' ▸ e⟩

lemma one_iff_two {a b₀ c₀ g s : ℕ} (hb : 0 < b₀) (hc : 0 < c₀) (hs : s < b₀ + c₀)
    (hcop : Nat.Coprime b₀ c₀) (h1 : (s * c₀ + 1) % (b₀ + c₀) = 0) (hg : 0 < g) :
    Has1 q a (g * b₀) (g * c₀) 0 ↔ Has2 q 1 (b₀ + c₀) 0 s a g := by
  have hw : 1 < b₀ + c₀ := by omega
  constructor
  · rintro ⟨ha, hb', hc', _, e⟩
    refine ⟨one_pos, hw, one_pos, hs, ha, hg, ?_⟩
    rw [← turn_S1 ha hb' hc' hs hcop h1 hw hg, mkM_turn, e]
  · rintro ⟨_, _, _, _, ha, _, e⟩
    have hb' := Nat.mul_pos hg hb
    have hc' := Nat.mul_pos hg hc
    refine ⟨ha, hb', hc', by omega, ?_⟩
    rw [← mkM_turn, turn_S1 ha hb' hc' hs hcop h1 hw hg, e]

/-- the quarter turn of a one-cylinder surface -/
lemma Has1.turn {a b c : ℕ} (H : Has1 q a b c 0) : ∃ s, Nat.Coprime s ((b + c) / b.gcd c) ∧
    Has2 q 1 ((b + c) / b.gcd c) 0 s a (b.gcd c) := by
  obtain ⟨-, hb, hc, -⟩ := id H
  obtain ⟨g, b₀, c₀, hg, h1, hb0, hc0⟩ := Nat.exists_coprime' (m := b) (n := c)
    (Nat.gcd_pos_of_pos_left _ hb)
  have hgc : b.gcd c = g := by rw [hb0, hc0, Nat.gcd_mul_right, h1.gcd_eq_one, one_mul]
  have e : (b + c) / b.gcd c = b₀ + c₀ := by
    rw [hgc, hb0, hc0, ← Nat.add_mul, Nat.mul_div_cancel _ hg]
  have hb1 : 0 < b₀ := Nat.pos_of_ne_zero fun h => by rw [h, zero_mul] at hb0; omega
  have hc1 : 0 < c₀ := Nat.pos_of_ne_zero fun h => by rw [h, zero_mul] at hc0; omega
  have h2 : (b₀ + c₀).gcd c₀ = 1 := by rw [Nat.gcd_add_self_left]; exact h1
  obtain ⟨s, hs, h3⟩ := exists_mul_mod (w := b₀ + c₀) (τ := c₀) (a := 1) (b := 0) (by omega)
    (by rw [h2]; exact Nat.modEq_one)
  rw [h2, Nat.div_one] at hs
  rw [e, hgc]
  rw [add_comm, Nat.zero_mod] at h3
  refine ⟨s, ?_, (one_iff_two hb1 hc1 hs h1 h3 hg).1
    (by rwa [mul_comm g, mul_comm g, ← hb0, ← hc0])⟩
  refine Nat.dvd_one.1 ?_
  have h4 : s.gcd (b₀ + c₀) ∣ s * c₀ + 1 :=
    (Nat.gcd_dvd_right _ _).trans (Nat.dvd_of_mod_eq_zero h3)
  exact (Nat.dvd_add_right ((Nat.gcd_dvd_left _ _).mul_right c₀)).1 h4

lemma Has2.prim {p w t₁ t₂ h₁ h₂ l : ℕ} (hq : PrimQ q) (H : Has2 q p w t₁ t₂ h₁ h₂) {α β : ZMod l}
    (e1 : α * p = 0) (e2 : α * w = 0) (e3 : α * t₁ + β * h₁ = 0) (e4 : α * t₂ + β * h₂ = 0) :
    α = 0 ∧ β = 0 := by
  obtain ⟨hp, hw, ht₁, ht₂, hh₁, hh₂, e⟩ := H
  exact pot_S2 hp hw ht₁ ht₂ hh₁ hh₂ (hq _ e) e1 e2 e3 e4

/-- the heights of `S2(1, w, 0, s, a, g)` are coprime -/
lemma Has2.coprime {w s a g : ℕ} (hq : PrimQ q) (H : Has2 q 1 w 0 s a g) : Nat.Coprime a g := by
  have h1 := H.prim hq (l := a.gcd g) (α := 0) (β := 1) (by simp) (by simp)
    (by rw [zero_mul, zero_add, one_mul]
        exact (ZMod.natCast_eq_zero_iff _ _).2 (Nat.gcd_dvd_left _ _))
    (by rw [zero_mul, zero_add, one_mul]
        exact (ZMod.natCast_eq_zero_iff _ _).2 (Nat.gcd_dvd_right _ _))
  have h2 : ((1 : ℕ) : ZMod (a.gcd g)) = 0 := by rw [Nat.cast_one]; exact h1.2
  exact Nat.dvd_one.1 ((ZMod.natCast_eq_zero_iff _ _).1 h2)

lemma exists_has (hq : PrimQ q) (Y : Surf) (hY : Quot.mk Move Y = q) :
    (∃ a b c, Has1 q a b c 0) ∨ ∃ p w t₁ t₂ h₁ h₂, Has2 q p w t₁ t₂ h₁ h₂ := by
  rcases exists_data Y with ⟨a, b, c, t, h, ha, hb, hc, ht, hh, e⟩ |
    ⟨p, w, t₁, t₂, h₁, h₂, hp, hw, ht₁, ht₂, hh₁, hh₂, e⟩
  · subst e
    obtain rfl := height_S1 ha hb hc ht hh (hq _ hY)
    exact Or.inl ⟨a, b, c, Has1.zero ⟨ha, hb, hc, ht, hY⟩⟩
  · subst e
    exact Or.inr ⟨p, w, t₁, t₂, h₁, h₂, hp, hw, ht₁, ht₂, hh₁, hh₂, hY⟩

/-- a short cycle bounds the least circumference -/
lemma Short.has (hq : PrimQ q) {d : ℕ} (hd : 0 < d) (H : Short q d) :
    (∃ a b c, Has1 q a b c 0) ∨ ∃ p w t₁ t₂ h₁ h₂, Has2 q p w t₁ t₂ h₁ h₂ ∧ p ≤ d := by
  obtain ⟨ι, _, r, u, h, hY, z, hz⟩ := H
  rcases exists_data (ofFin h) with ⟨a, b, c, t, h', ha, hb, hc, ht, hh, e⟩ |
    ⟨p, w, t₁, t₂, h₁, h₂, hp, hw, ht₁, ht₂, hh₁, hh₂, e⟩
  · rw [e] at hY
    obtain rfl := height_S1 ha hb hc ht hh (hq _ hY)
    exact Or.inl ⟨a, b, c, Has1.zero ⟨ha, hb, hc, ht, hY⟩⟩
  · refine Or.inr ⟨p, w, t₁, t₂, h₁, h₂, ⟨hp, hw, ht₁, ht₂, hh₁, hh₂, e ▸ hY⟩, ?_⟩
    obtain ⟨f, hf⟩ := (ofFin_eq_iff h (isH2_2 hp hw ht₁ ht₂ hh₁ hh₂)).1 e
    have h1 := Nat.le_of_dvd hd (hf.period z ▸ hz)
    rcases sq_cases (f z) with ⟨i, y, hi, hy, e2⟩ | ⟨j, y, hj, hy, e2⟩
    · rwa [e2, per_nar] at h1
    · rw [e2, per_wid] at h1; omega

/-- **every primitive orbit contains some `S2(1, w, 0, s, a, g)`** -/
theorem exists_one (hq : PrimQ q) (Y : Surf) (hY : Quot.mk Move Y = q) :
    ∃ w s a g, Has2 q 1 w 0 s a g := by
  classical
  by_contra hcon
  push Not at hcon
  have no1 : ∀ a b c, ¬ Has1 q a b c 0 := fun a b c H => by
    obtain ⟨s, -, h⟩ := H.turn
    exact hcon _ _ _ _ h
  have hex : ∃ p, ∃ w t₁ t₂ h₁ h₂, Has2 q p w t₁ t₂ h₁ h₂ := by
    rcases exists_has hq Y hY with ⟨a, b, c, h⟩ | ⟨p, w, t₁, t₂, h₁, h₂, h⟩
    · exact absurd h (no1 a b c)
    · exact ⟨p, w, t₁, t₂, h₁, h₂, h⟩
  set p := Nat.find hex with hpd
  obtain ⟨w, t₁, t₂, h₁, h₂, H⟩ := Nat.find_spec hex
  rw [← hpd] at H
  have hmin : ∀ {p' w' t₁' t₂' h₁' h₂' : ℕ}, Has2 q p' w' t₁' t₂' h₁' h₂' → p ≤ p' :=
    fun H' => Nat.find_min' hex ⟨_, _, _, _, _, H'⟩
  -- the lower bound for the greatest common divisors
  have key : ∀ {p' w' t₁' t₂' h₁' h₂' : ℕ}, Has2 q p' w' t₁' t₂' h₁' h₂' →
      p ≤ (t₂'.gcd w').gcd h₂' := fun {p' w' t₁' t₂' h₁' h₂'} H' => by
    obtain ⟨hp', hw', ht₁', ht₂', hh₁', hh₂', e⟩ := H'
    obtain ⟨κ, hκ⟩ := exists_gcd_add (A := t₂') (B := w') hh₂'
    have h1 := exists_short hp' hw' ht₁' ht₂' hh₁' hh₂' (x := t₂' + κ * w')
      (by rw [Nat.ModEq, Nat.add_mul_mod_self_right])
    rw [e, hκ] at h1
    rcases h1.has hq (Nat.gcd_pos_of_pos_right _ hh₂') with
      ⟨a, b, c, h⟩ | ⟨p'', w'', t₁'', t₂'', h₁'', h₂'', h, hle⟩
    · exact absurd h (no1 a b c)
    · exact (hmin h).trans hle
  have hp1 : p ≠ 1 := fun h => by
    obtain ⟨-, -, ht₁, -⟩ := id H
    rw [h] at H ht₁
    obtain rfl : t₁ = 0 := by omega
    exact hcon _ _ _ _ H
  have hp0 : 0 < p := H.1
  obtain ⟨l, hl, hlp⟩ := Nat.exists_prime_and_dvd hp1
  have : Fact l.Prime := ⟨hl⟩
  have cast0 : ∀ {x : ℕ}, l ∣ x → (x : ZMod l) = 0 := fun h => (ZMod.natCast_eq_zero_iff _ _).2 h
  -- both twists of the narrow cylinder are divisible by `p`
  have key2 : ∀ {t₁ t₂ : ℕ}, Has2 q p w t₁ t₂ h₁ h₂ →
      p ∣ t₁ ∧ p ∣ w / w.gcd t₂ * h₂ + h₁ := fun {t₁ t₂} H => by
    have hd := key H
    obtain ⟨hp, hw, ht₁, ht₂, hh₁, hh₂, -⟩ := id H
    have hdm : (t₂.gcd w).gcd h₂ ∣ w.gcd t₂ := by
      rw [Nat.gcd_comm t₂ w]; exact Nat.gcd_dvd_left _ _
    have hm0 : 0 < w.gcd t₂ := Nat.gcd_pos_of_pos_left _ (hp.trans hw)
    have hm : p ≤ w.gcd t₂ := hd.trans (Nat.le_of_dvd hm0 hdm)
    rcases hm.lt_or_eq with hm | hm
    · obtain ⟨t₁', t₂', H'⟩ := H.turn hm
      have hd' := key H'
      have hγ : (t₂'.gcd (p / p.gcd t₁ * (w / w.gcd t₂ * h₂ + h₁))).gcd (p.gcd t₁) ∣ p.gcd t₁ :=
        Nat.gcd_dvd_right _ _
      have hγ0 : 0 < p.gcd t₁ := Nat.gcd_pos_of_pos_left _ hp
      have e1 : p.gcd t₁ = p := le_antisymm (Nat.le_of_dvd hp (Nat.gcd_dvd_left _ _))
        (hd'.trans (Nat.le_of_dvd hγ0 hγ))
      refine ⟨Nat.gcd_eq_left_iff_dvd.1 e1, ?_⟩
      rw [e1, Nat.div_self hp, one_mul] at hd' hγ
      have e2 := le_antisymm (Nat.le_of_dvd hp hγ) hd'
      have h3 := (Nat.gcd_dvd_left (t₂'.gcd (w / w.gcd t₂ * h₂ + h₁)) p).trans
        (Nat.gcd_dvd_right _ _)
      rwa [e2] at h3
    · exfalso
      have e1 : (t₂.gcd w).gcd h₂ = p := le_antisymm (hm ▸ Nat.le_of_dvd hm0 hdm) hd
      have h2 : l ∣ h₂ := hlp.trans (e1 ▸ Nat.gcd_dvd_right _ _)
      have h3 : l ∣ w := hlp.trans (hm ▸ Nat.gcd_dvd_left _ _)
      have h4 : l ∣ t₂ := hlp.trans (hm ▸ Nat.gcd_dvd_right _ _)
      by_cases h5 : (h₁ : ZMod l) = 0 ∧ (t₁ : ZMod l) = 0
      · have := H.prim hq (l := l) (α := 1) (β := 0) (by rw [cast0 hlp, mul_zero])
          (by rw [cast0 h3, mul_zero]) (by rw [h5.2]; ring) (by rw [cast0 h4]; ring)
        exact one_ne_zero this.1
      · have := H.prim hq (l := l) (α := (h₁ : ZMod l)) (β := -(t₁ : ZMod l))
          (by rw [cast0 hlp, mul_zero]) (by rw [cast0 h3, mul_zero]) (by ring)
          (by rw [cast0 h4, cast0 h2]; ring)
        exact h5 ⟨this.1, neg_eq_zero.1 this.2⟩
  obtain ⟨d1, d2⟩ := key2 H
  have H1 := H.shear 1
  obtain ⟨d3, -⟩ := key2 H1
  have d4 : p ∣ t₁ + 1 * h₁ := (Nat.dvd_mod_iff dvd_rfl).1 d3
  rw [one_mul] at d4
  have d5 : p ∣ h₁ := (Nat.dvd_add_right d1).1 d4
  have d6 : p ∣ w / w.gcd t₂ * h₂ := (Nat.dvd_add_left d5).1 d2
  by_cases h3 : l ∣ w
  · by_cases h5 : (h₂ : ZMod l) = 0 ∧ (t₂ : ZMod l) = 0
    · have := H.prim hq (l := l) (α := 1) (β := 0) (by rw [cast0 hlp, mul_zero])
        (by rw [cast0 h3, mul_zero]) (by rw [cast0 (hlp.trans d1)]; ring) (by rw [h5.2]; ring)
      exact one_ne_zero this.1
    · have := H.prim hq (l := l) (α := (h₂ : ZMod l)) (β := -(t₂ : ZMod l))
        (by rw [cast0 hlp, mul_zero]) (by rw [cast0 h3, mul_zero])
        (by rw [cast0 (hlp.trans d1), cast0 (hlp.trans d5)]; ring) (by ring)
      exact h5 ⟨this.1, neg_eq_zero.1 this.2⟩
  · have h4 : l ∣ h₂ := by
      refine (hl.dvd_mul.1 (hlp.trans d6)).resolve_left fun h => h3 ?_
      exact h.trans (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _))
    have := H.prim hq (l := l) (α := 0) (β := 1) (by ring) (by ring)
      (by rw [cast0 (hlp.trans d5)]; ring) (by rw [cast0 h4]; ring)
    exact one_ne_zero this.2

end Sq
end RationalBilliards
