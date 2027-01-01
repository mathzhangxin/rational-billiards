/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec15_LShape.AugmentedCount

/-!
# The cusp of a direction does not depend on the word (Lemma 15.5)

Paper, tex 5779–5780: "Send a primitive lattice direction to the horizontal by an integral
unimodular matrix."  In `Sec15_LShape/AugmentedCount.lean` this is `Sq.surfV Y v`, the surface `act
l Y` for *some*
word `l` in the shear and the quarter turn whose step right is `v`.  Here:

* `turn_turn`: two quarter turns give the same surface: every surface in `H(2)` has the half-turn
  (the hyperelliptic involution);
* `Eucl.psi`: Euclid's algorithm on the direction, and `Eucl.psi_shear`, `psi_turn`: it is
  equivariant;
* **`mk_act`**: up to the horizontal twist `act l Y` depends on the direction of `l` only;
* `mk_surfV`, `dirCusp_shear`, `dirCusp_turn`, `dirCusp_neg`: the action of the moves on the cusps
  of the directions.
-/

open Set Function Equiv

namespace RationalBilliards

/-! ## Euclid's algorithm -/

namespace Eucl

variable {α β : Type*} (s t ρ : α → α) (cls : α → β)

/-- Euclid's algorithm in the closed first quadrant: a direction `(x + y, y)` of `Y` is the
direction `(x, y)` of `t Y`, a direction `(x, x + y)` of `Y` is the direction `(x, y)` of
`ρ (s (ρ Y))` -/
def psi₀ (x y : ℕ) (Y : α) : β :=
  if _ : x = 0 ∨ y = 0 then cls Y
  else if y < x then psi₀ (x - y) y (t Y) else psi₀ x (y - x) (ρ (s (ρ Y)))
termination_by x + y

lemma psi₀_zero (x : ℕ) (Y : α) : psi₀ s t ρ cls x 0 Y = cls Y := by
  rw [psi₀]; simp

variable {s t ρ cls} (hts : ∀ Y, t (s Y) = Y) (hst : ∀ Y, s (t Y) = Y) (hρ : ∀ Y, ρ (ρ Y) = Y)
  (hrel : ∀ Y, t (ρ (t Y)) = ρ (s (ρ Y))) (hcls : ∀ Y, cls (t Y) = cls Y)

include hcls in
lemma psi₀_right {x : ℕ} (hx : 0 < x) (y : ℕ) (Y : α) :
    psi₀ s t ρ cls (x + y) y Y = psi₀ s t ρ cls x y (t Y) := by
  rcases Nat.eq_zero_or_pos y with rfl | hy
  · rw [psi₀_zero, psi₀_zero, hcls]
  · rw [psi₀, dite_eq_right (by omega), ite_eq_left (by omega), Nat.add_sub_cancel]

lemma psi₀_up {x : ℕ} (hx : 0 < x) (y : ℕ) (Y : α) :
    psi₀ s t ρ cls x (x + y) Y = psi₀ s t ρ cls x y (ρ (s (ρ Y))) := by
  rw [psi₀, dite_eq_right (by omega), ite_eq_right (by omega), Nat.add_sub_cancel_left]

variable (s t ρ cls)

/-- the class of the surface `Y` seen in the direction `(x, y)` -/
def psi (x y : ℤ) (Y : α) : β :=
  if (0 < x ∧ 0 ≤ y) ∨ (x < 0 ∧ y ≤ 0) then psi₀ s t ρ cls x.natAbs y.natAbs Y
  else psi₀ s t ρ cls y.natAbs x.natAbs (ρ Y)

variable {s t ρ cls}

lemma psi_neg (x y : ℤ) (Y : α) : psi s t ρ cls (-x) (-y) Y = psi s t ρ cls x y Y := by
  unfold psi
  rw [Int.natAbs_neg, Int.natAbs_neg]
  exact if_congr (by omega) rfl rfl

include hρ in
lemma psi_turn {x y : ℤ} (h : x ≠ 0 ∨ y ≠ 0) (Y : α) :
    psi s t ρ cls y (-x) Y = psi s t ρ cls x y (ρ Y) := by
  unfold psi
  rw [Int.natAbs_neg, hρ]
  by_cases h1 : (0 < x ∧ 0 ≤ y) ∨ (x < 0 ∧ y ≤ 0)
  · rw [ite_eq_left h1, ite_eq_right (by omega)]
  · rw [ite_eq_right h1, ite_eq_left (by omega)]

include hst hρ hrel hcls in
lemma psi_t {x y : ℤ} (h : x ≠ 0 ∨ y ≠ 0) (Y : α) :
    psi s t ρ cls (x + y) y Y = psi s t ρ cls x y (t Y) := by
  have key : ∀ x y : ℤ, 0 < y → psi s t ρ cls (x + y) y Y = psi s t ρ cls x y (t Y) := by
    intro x y hy
    obtain ⟨a, rfl⟩ := Int.eq_ofNat_of_zero_le hy.le
    rcases lt_or_ge 0 x with hx | hx
    · obtain ⟨c, rfl⟩ := Int.eq_ofNat_of_zero_le hx.le
      unfold psi
      rw [ite_eq_left (by omega), ite_eq_left (by omega),
        show ((c : ℤ) + a).natAbs = c + a by omega,
        Int.natAbs_natCast, Int.natAbs_natCast]
      exact psi₀_right hcls (by omega) a Y
    · obtain ⟨b, hb⟩ := Int.eq_ofNat_of_zero_le (neg_nonneg.2 hx)
      obtain rfl : x = -b := by omega
      unfold psi
      rw [ite_eq_right (c := (0 < -(b : ℤ) ∧ _) ∨ _) (by omega), Int.natAbs_neg, Int.natAbs_natCast,
        Int.natAbs_natCast]
      rcases lt_or_ge b a with hab | hab
      · obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_lt hab
        rw [ite_eq_left (by omega), show (-(b : ℤ) + ((b + c + 1 : ℕ) : ℤ)).natAbs = c + 1 by omega,
          show b + c + 1 = (c + 1) + b by omega, psi₀_up (by omega), psi₀_right hcls (by omega),
          hrel]
      · obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hab
        rw [ite_eq_right (by omega), show (-((a + c : ℕ) : ℤ) + (a : ℤ)).natAbs = c by omega,
          psi₀_up (by omega), hρ, hst]
  rcases lt_trichotomy y 0 with hy | rfl | hy
  · rw [← psi_neg, ← psi_neg x y, neg_add]; exact key _ _ (by omega)
  · have hx : x ≠ 0 := by simpa using h
    unfold psi
    rw [add_zero, ite_eq_left (by omega), ite_eq_left (by omega), Int.natAbs_zero, psi₀_zero,
      psi₀_zero, hcls]
  · exact key x y hy

include hts hst hρ hrel hcls in
lemma psi_shear {x y : ℤ} (h : x ≠ 0 ∨ y ≠ 0) (Y : α) :
    psi s t ρ cls (x - y) y Y = psi s t ρ cls x y (s Y) := by
  have := psi_t (x := x - y) (y := y) hst hρ hrel hcls (by omega) (s Y)
  rw [sub_add_cancel, hts] at this
  exact this.symm

lemma psi_one (Y : α) : psi s t ρ cls 1 0 Y = cls Y := by
  unfold psi; rw [ite_eq_left (by omega), Int.natAbs_zero, psi₀_zero]

end Eucl

namespace Sq

/-! ## The half-turn -/

section Half

variable {a b c t h : ℕ}

set_option maxHeartbeats 1600000 in
lemma exists_half_1 (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (ht : t < a + b + c) (hh : 0 < h) :
    ∃ σ, IsHalf (r1 a b c h) (u1 a b c t h ht hh) σ := by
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
  exact ⟨_, isHalf_S R1 (T1 a b c t ht) (fun _ => h) (fun _ => hh) (fun _ => rfl) (G1 ha ht)
      (fun _ => rfl) hGR hGT⟩

variable {p w t₁ t₂ h₁ h₂ : ℕ}

set_option maxHeartbeats 1600000 in
lemma exists_half_2 (hp : 0 < p) (hw : p < w) (ht₁ : t₁ < p) (ht₂ : t₂ < w) (hh₁ : 0 < h₁)
    (hh₂ : 0 < h₂) : ∃ σ, IsHalf (r2 hp hw h₁ h₂) (u2 hw ht₁ ht₂ hh₁ hh₂) σ := by
  have hGh : ∀ k, ht2 p h₁ h₂ (G2 hw ht₁ ht₂ k) = ht2 p h₁ h₂ k := fun k => by
    have := k.2
    have h : g2 p w t₁ t₂ k < p ↔ k.1 < p := by unfold g2; split_ifs <;> omega
    exact if_congr h rfl rfl
  have hGR : ∀ k, G2 hw ht₁ ht₂ (R2 hp hw k) = (R2 hp hw)⁻¹ (G2 hw ht₁ ht₂ k) := fun k => by
    have := k.2
    apply Fin.ext
    change g2 p w t₁ t₂ (f2 p w k) = f2' p w (g2 p w t₁ t₂ k)
    generalize e1 : f2 p w k = x
    generalize e2 : g2 p w t₁ t₂ k = y
    unfold f2 at e1; unfold g2 at e2 ⊢; unfold f2'
    split_ifs at e1 <;> split_ifs at e2 <;> split_ifs <;> omega
  have hGT : ∀ k, G2 hw ht₁ ht₂ (T2 hw ht₁ ht₂ k) = (T2 hw ht₁ ht₂)⁻¹ (G2 hw ht₁ ht₂ k) :=
    fun k => by
    have := k.2
    apply Fin.ext
    change g2 p w t₁ t₂ (t2 p w t₁ t₂ k) = t2' p w t₁ t₂ (g2 p w t₁ t₂ k)
    generalize e1 : t2 p w t₁ t₂ k = x
    generalize e2 : g2 p w t₁ t₂ k = y
    unfold t2 at e1; unfold g2 at e2 ⊢; unfold t2'
    dsimp only at e1
    split_ifs at e1 <;> split_ifs at e2 <;> split_ifs <;> omega
  exact ⟨_, isHalf_S (R2 hp hw) (T2 hw ht₁ ht₂) (ht2 p h₁ h₂) (ht2_pos hh₁ hh₂)
    (ht2_R hp hw h₁ h₂) (G2 hw ht₁ ht₂) hGh hGR hGT⟩

end Half

lemma turn_turn_ofPair {ι : Type} [Fintype ι] {r u : Perm ι} (h : IsH2 r u)
    (hσ : ∃ σ, IsHalf r u σ) : turn (turn (ofPair h)) = ofPair h := by
  obtain ⟨σ, hσ⟩ := hσ
  have h1 := conj_equivFin r u
  refine Quotient.sound (s := setoid) ⟨((Fintype.equivFin ι).symm.trans σ).trans
    (Fintype.equivFin ι), ?_⟩
  set e := Fintype.equivFin ι
  constructor <;> intro j
  · have := hσ.1 (r⁻¹ (e.symm j))
    simp only [ai] at this
    change e (σ (e.symm (e (r⁻¹ (e.symm j))))) = e (r (e.symm (e (σ (e.symm j)))))
    simp only [Equiv.symm_apply_apply]
    rw [this, ai]
  · have := hσ.2 (u⁻¹ (e.symm j))
    simp only [ai] at this
    change e (σ (e.symm (e (u⁻¹ (e.symm j))))) = e (u (e.symm (e (σ (e.symm j)))))
    simp only [Equiv.symm_apply_apply]
    rw [this, ai]

/-- **the half-turn of a surface in `H(2)`**: two quarter turns give the same surface -/
theorem turn_turn (Y : Surf) : turn (turn Y) = Y := by
  rcases exists_data Y with ⟨a, b, c, t, h, ha, hb, hc, ht, hh, rfl⟩ |
    ⟨p, w, t₁, t₂, h₁, h₂, hp, hw, ht₁, ht₂, hh₁, hh₂, rfl⟩
  · let _ := Fintype.ofFinite (Sq1 a b c h)
    exact turn_turn_ofPair (isH2_1 ha hb hc ht hh) (exists_half_1 ha hb hc ht hh)
  · let _ := Fintype.ofFinite (Sq2 p w h₁ h₂)
    exact turn_turn_ofPair (isH2_2 hp hw ht₁ ht₂ hh₁ hh₂) (exists_half_2 hp hw ht₁ ht₂ hh₁ hh₂)

/-! ## The relation -/

/-- the inverse of the shear -/
def unshear (Y : Surf) : Surf := turn (shear (turn (shear (turn Y))))

lemma unshear_shear (Y : Surf) : unshear (shear Y) = Y := by
  refine Eq.trans ?_ (turn_turn Y)
  induction Y using Quotient.inductionOn with
  | h A =>
    refine Quotient.sound (s := setoid) ⟨A.u * A.r⁻¹, ?_⟩
    constructor <;> intro j <;> simp [Perm.mul_apply]

lemma shear_unshear (Y : Surf) : shear (unshear Y) = Y := by
  refine Eq.trans ?_ (turn_turn Y)
  induction Y using Quotient.inductionOn with
  | h A =>
    refine Quotient.sound (s := setoid) ⟨A.r * A.u, ?_⟩
    constructor <;> intro j <;> simp [Perm.mul_apply]

/-- the relation `(s ρ)³ = 1` -/
lemma unshear_rel (Y : Surf) : unshear (turn (unshear Y)) = turn (shear (turn Y)) := by
  have h : turn (unshear Y) = shear (turn (shear (turn Y))) := by rw [unshear, turn_turn]
  rw [h, unshear_shear]

lemma mk_shear (Y : Surf) : Quot.mk Twist (shear Y) = Quot.mk Twist Y :=
  (Quot.sound (r := Twist) rfl).symm

lemma mk_unshear (Y : Surf) : Quot.mk Twist (unshear Y) = Quot.mk Twist Y := by
  rw [← mk_shear, shear_unshear]

/-! ## The cusp of a direction -/

/-- the class, modulo the horizontal twist, of `Y` with the direction `v` sent to the horizontal,
by Euclid's algorithm -/
def dirCusp (v : ℤ × ℤ) (Y : Surf) : Quot Twist :=
  Eucl.psi shear unshear turn (Quot.mk Twist) v.1 v.2 Y

lemma dirCusp_neg (v : ℤ × ℤ) (Y : Surf) : dirCusp (-v) Y = dirCusp v Y := Eucl.psi_neg _ _ _

lemma dirCusp_one (Y : Surf) : dirCusp (1, 0) Y = Quot.mk Twist Y := Eucl.psi_one _

lemma ne_of_coprime {x y : ℤ} (h : IsCoprime x y) : x ≠ 0 ∨ y ≠ 0 := by
  by_contra h0; push Not at h0; rw [h0.1, h0.2] at h; exact not_isCoprime_zero_zero h

lemma dirCusp_shear {v : ℤ × ℤ} (h : IsCoprime v.1 v.2) (Y : Surf) :
    dirCusp (v.1 - v.2, v.2) Y = dirCusp v (shear Y) :=
  Eucl.psi_shear unshear_shear shear_unshear turn_turn unshear_rel mk_unshear (ne_of_coprime h) Y

lemma dirCusp_turn {v : ℤ × ℤ} (h : IsCoprime v.1 v.2) (Y : Surf) :
    dirCusp (v.2, -v.1) Y = dirCusp v (turn Y) :=
  Eucl.psi_turn turn_turn (ne_of_coprime h) Y

lemma act_append (l m : List Bool) (Y : Surf) : act (l ++ m) Y = act l (act m Y) := by
  induction l with
  | nil => rfl
  | cons b l ih => cases b <;> simp only [List.cons_append, act, ih]

lemma coprime_dirs (l : List Bool) : IsCoprime (dirs l).1.1 (dirs l).1.2 := by
  induction l using List.reverseRecOn with
  | nil => exact ⟨1, 0, by simp [dirs]⟩
  | append_singleton l b ih =>
    obtain ⟨x, y, h⟩ := ih
    cases b
    · rw [dirs_append_false]; exact ⟨y, -x, by dsimp only; linear_combination h⟩
    · rw [dirs_append_true]; exact ⟨x, x + y, by dsimp only; linear_combination h⟩

/-- **up to the horizontal twist the surface `act l Y` depends on the direction of `l` only** -/
theorem mk_act (l : List Bool) : ∀ Y, Quot.mk Twist (act l Y) = dirCusp (dirs l).1 Y := by
  induction l using List.reverseRecOn with
  | nil => exact fun Y => (dirCusp_one Y).symm
  | append_singleton l b ih =>
    intro Y
    rw [act_append, ih]
    cases b
    · rw [dirs_append_false]; exact (dirCusp_turn (coprime_dirs l) Y).symm
    · rw [dirs_append_true]; exact (dirCusp_shear (coprime_dirs l) Y).symm

theorem mk_surfV {v : ℤ × ℤ} (h : IsCoprime v.1 v.2) (Y : Surf) :
    Quot.mk Twist (surfV Y v) = dirCusp v Y := by
  have h1 : ∃ l, (dirs l).1 = v := reach_of_coprime h
  rw [surfV, dite_eq_left h1, mk_act, h1.choose_spec]

end Sq
end RationalBilliards
