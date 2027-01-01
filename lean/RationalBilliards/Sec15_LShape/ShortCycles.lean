/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec15_LShape.ModelShears

/-!
# Primitive surfaces and short horizontal cycles

Third part of an elementary proof of the part of McMullen's classification that Theorems 1.8 and
1.9 use (paper v14, tex 5967–5969).

* `pot_S2`: on a primitive two-cylinder surface no nontrivial pair `(α, β)` modulo `q` is
  compatible with the circumferences, the heights and the twists;
* `height_S1`: a primitive one-cylinder surface has height one;
* `exists_word`: Euclid's algorithm for words in `r` and `u`;
* `fixed_word`: every word with `h₂` letters `u` and `x ≡ t₂` letters `r` fixes a square of the wide
  cylinder;
* `exists_short`: **the orbit of `S2(p, w, t₁, t₂, h₁, h₂)` has a surface with a horizontal cycle
  whose length divides `gcd(x, h₂)`, for every `x ≡ t₂` modulo `w`**.
-/

open Set Function Equiv

namespace RationalBilliards
namespace Sq

/-! ## Potentials on the two models -/

section Potential

variable {p w t₁ t₂ h₁ h₂ q : ℕ}

private lemma mod_mul {n x : ℕ} {α : ZMod q} (h : α * n = 0) :
    α * ((x % n : ℕ) : ZMod q) = α * x := by
  have h1 := congrArg (fun k : ℕ => (k : ZMod q)) (Nat.mod_add_div x n)
  simp only [Nat.cast_add, Nat.cast_mul] at h1
  rw [← h1, mul_add, ← mul_assoc, h, zero_mul, add_zero]

/-- **no potentials on a primitive two-cylinder surface** -/
theorem pot_S2 (hp : 0 < p) (hw : p < w) (ht₁ : t₁ < p) (ht₂ : t₂ < w) (hh₁ : 0 < h₁)
    (hh₂ : 0 < h₂) (hP : Prim (S2 hp hw ht₁ ht₂ hh₁ hh₂)) {α β : ZMod q}
    (e1 : α * p = 0) (e2 : α * w = 0) (e3 : α * t₁ + β * h₁ = 0) (e4 : α * t₂ + β * h₂ = 0) :
    α = 0 ∧ β = 0 := by
  have hL := (lattice_ofFin (isH2_2 hp hw ht₁ ht₂ hh₁ hh₂)).1 hP
  let φ : Sq2 p w h₁ h₂ → ZMod q := fun z =>
    if z.1.1.1 < p then α * z.1.1.1 + β * z.1.2 else α * ((z.1.1.1 - p : ℕ) : ZMod q) + β * z.1.2
  have φn : ∀ {i y : ℕ} (hi : i < p) (hy : y < h₁), φ (nar hi hy) = α * i + β * y :=
    fun hi hy => ite_eq_left hi
  have φw : ∀ {j y : ℕ} (hj : j < w) (hy : y < h₂), φ (wid hj hy) = α * j + β * y :=
    fun {j y} hj hy => by
      refine (ite_eq_right (show ¬ p + j < p by omega)).trans ?_
      change α * ((p + j - p : ℕ) : ZMod q) + β * y = _
      rw [Nat.add_sub_cancel_left]
  have top : ∀ {i y n t h : ℕ}, t < n → y + 1 = h → α * n = 0 → α * t + β * h = 0 →
      α * ((i + (n - t) : ℕ) : ZMod q) = α * i + β * y + β := by
    intro i y n t h ht hy e e'
    rw [Nat.cast_add, Nat.cast_sub ht.le, mul_add, mul_sub, e]
    have : (h : ZMod q) = y + 1 := by rw [← hy]; push_cast; ring
    rw [this] at e'
    linear_combination -e'
  refine eq_zero_of_potential hL φ (α := α) (β := β) (fun z => ?_) (fun z => ?_)
  · rcases sq_cases z with ⟨i, y, hi, hy, rfl⟩ | ⟨j, y, hj, hy, rfl⟩
    · rw [r2_nar1, φn, φn, mod_mul e1]; push_cast; ring
    · rw [r2_wid1, φw, φw, mod_mul e2]; push_cast; ring
  · rcases sq_cases z with ⟨i, y, hi, hy, rfl⟩ | ⟨j, y, hj, hy, rfl⟩
    · by_cases e : y + 1 < h₁
      · rw [u2_nar1 hw ht₁ ht₂ hh₁ hh₂ hi e, φn, φn]; push_cast; ring
      · rw [u2_narT hw ht₁ ht₂ hh₁ hh₂ hi hy (by omega), φw, φn, mod_mul e1,
          top ht₁ (show y + 1 = h₁ by omega) e1 e3]
        simp
    · by_cases e : y + 1 < h₂
      · rw [u2_wid1 hw ht₁ ht₂ hh₁ hh₂ hj e, φw, φw]; push_cast; ring
      · by_cases h4 : (j + (w - t₂)) % w < p
        · rw [u2_widW hw ht₁ ht₂ hh₁ hh₂ hj hy (by omega) h4, φw, φn, mod_mul e2,
            top ht₂ (show y + 1 = h₂ by omega) e2 e4]
          simp
        · rw [u2_widT hw ht₁ ht₂ hh₁ hh₂ hj hy (by omega) h4, φw, φw, mod_mul e2,
            top ht₂ (show y + 1 = h₂ by omega) e2 e4]
          simp

/-- **a primitive one-cylinder surface has height one** -/
theorem height_S1 {a b c t h : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (ht : t < a + b + c)
    (hh : 0 < h) (hP : Prim (S1 ha hb hc ht hh)) : h = 1 := by
  have hL := (lattice_ofFin (isH2_1 ha hb hc ht hh)).1 hP
  have h1 := eq_zero_of_potential hL (fun z => ((z.1.2 : ℕ) : ZMod h)) (α := 0) (β := 1)
    (fun z => by
      obtain ⟨⟨b', y⟩, hy⟩ := z
      have := rS_pow (R1 (w := a + b + c)) (fun _ => h) (fun _ => rfl) b' hy 1
      rw [pow_one] at this
      rw [this, add_zero])
    (fun z => by
      obtain ⟨⟨b', y⟩, hy⟩ := z
      change y < h at hy
      have e0 := uS_pow (T1 a b c t ht) (fun _ => h) (fun _ => hh) b' hy
      by_cases e : y + 1 < h
      · have e2 := uS_pow (T1 a b c t ht) (fun _ => h) (fun _ => hh) b' e
        rw [pow_succ', Perm.mul_apply, e0] at e2
        rw [e2]; push_cast; ring
      · have e2 := uS_pow_ht (T1 a b c t ht) (fun _ => h) (fun _ => hh) b'
        obtain rfl : h = y + 1 := by omega
        rw [pow_succ', Perm.mul_apply, e0] at e2
        rw [e2]
        have : ((y + 1 : ℕ) : ZMod (y + 1)) = 0 := ZMod.natCast_self _
        push_cast at this ⊢
        exact this.symm)
  by_contra hne
  have : Fact (1 < h) := ⟨by omega⟩
  exact one_ne_zero h1.2

end Potential

/-! ## Words -/

section Words

/-- a word in `r` (`true`) and `u` (`false`); the first letter acts first -/
def ev {ι : Type} (r u : Perm ι) : List Bool → Perm ι
  | [] => 1
  | b :: l => ev r u l * (if b then r else u)

lemma ev_append {ι : Type} (r u : Perm ι) (l m : List Bool) :
    ev r u (l ++ m) = ev r u m * ev r u l := by
  induction l with
  | nil => simp [ev]
  | cons b l ih => rw [List.cons_append, ev, ev, ih, mul_assoc]

/-- the substitution `u ↦ u r` -/
def sbR : List Bool → List Bool
  | [] => []
  | true :: l => true :: sbR l
  | false :: l => true :: false :: sbR l

/-- the substitution `r ↦ r u` -/
def sbU : List Bool → List Bool
  | [] => []
  | true :: l => false :: true :: sbU l
  | false :: l => false :: sbU l

lemma ev_sbR {ι : Type} (r u : Perm ι) (l : List Bool) : ev r u (sbR l) = ev r (u * r) l := by
  induction l with
  | nil => rfl
  | cons b l ih => cases b <;> simp [sbR, ev, ih, mul_assoc]

lemma ev_sbU {ι : Type} (r u : Perm ι) (l : List Bool) : ev r u (sbU l) = ev (r * u) u l := by
  induction l with
  | nil => rfl
  | cons b l ih => cases b <;> simp [sbU, ev, ih, mul_assoc]

lemma count_sbR (l : List Bool) : (sbR l).count true = l.count true + l.count false ∧
    (sbR l).count false = l.count false := by
  induction l with
  | nil => simp [sbR]
  | cons b l ih => cases b <;> simp [sbR, ih] <;> omega

lemma count_sbU (l : List Bool) : (sbU l).count true = l.count true ∧
    (sbU l).count false = l.count false + l.count true := by
  induction l with
  | nil => simp [sbU]
  | cons b l ih => cases b <;> simp [sbU, ih] <;> omega

lemma mkM_shear (Y : Surf) : Quot.mk Move (shear Y) = Quot.mk Move Y :=
  (Quot.sound (r := Move) (show Move Y (shear Y) from Or.inl rfl)).symm

lemma mkM_turn (Y : Surf) : Quot.mk Move (turn Y) = Quot.mk Move Y :=
  (Quot.sound (r := Move) (show Move Y (turn Y) from Or.inr rfl)).symm

/-- the orbit `q` has a surface with a horizontal cycle whose length divides `d` -/
def Short (q : Quot Move) (d : ℕ) : Prop :=
  ∃ (ι : Type) (_ : Finite ι) (r u : Perm ι) (h : IsH2 r u), Quot.mk Move (ofFin h) = q ∧
    ∃ z, minimalPeriod r z ∣ d

lemma back_U {ι : Type} [Finite ι] {r u : Perm ι} (h : IsH2 r u) :
    ∃ h' : IsH2 (r * u) u, Quot.mk Move (ofFin h') = Quot.mk Move (ofFin h) := by
  have key : ∀ r' u' : Perm ι, r' = ((r * u⁻¹⁻¹)⁻¹)⁻¹ → u' = (u⁻¹⁻¹)  →
      ∃ h' : IsH2 r' u', Quot.mk Move (ofFin h') = Quot.mk Move (ofFin h) := by
    rintro _ _ rfl rfl
    refine ⟨h.turn.shear.turn.turn.turn, ?_⟩
    rw [← turn_ofFin h.turn.shear.turn.turn, ← turn_ofFin h.turn.shear.turn,
      ← turn_ofFin h.turn.shear, ← shear_ofFin h.turn, ← turn_ofFin h, mkM_turn, mkM_turn,
      mkM_turn, mkM_shear, mkM_turn]
  exact key _ _ (by rw [inv_inv, inv_inv]) (inv_inv u).symm

/-- **Euclid's algorithm for words** -/
theorem exists_word : ∀ n x y : ℕ, x + y ≤ n → ∃ L : List Bool, L.count true = x ∧
    L.count false = y ∧ ∀ (ι : Type) [Finite ι] (r u : Perm ι) (h : IsH2 r u),
      (∃ z, ev r u L z = z) → Short (Quot.mk Move (ofFin h)) (x.gcd y) := by
  intro n
  induction n with
  | zero =>
    intro x y hxy
    obtain rfl : x = 0 := by omega
    obtain rfl : y = 0 := by omega
    exact ⟨[], rfl, rfl, fun ι _ r u h ⟨z, _⟩ => ⟨ι, inferInstance, r, u, h, rfl, z, by simp⟩⟩
  | succ n ih =>
    intro x y hxy
    rcases Nat.eq_zero_or_pos y with rfl | hy
    · refine ⟨List.replicate x true, by simp, by simp [List.count_replicate],
        fun ι _ r u h ⟨z, hz⟩ =>
        ⟨ι, inferInstance, r, u, h, rfl, z, ?_⟩⟩
      have e : ∀ x, ev r u (List.replicate x true) = r ^ x := fun x => by
        induction x with
        | zero => rfl
        | succ x ih => rw [List.replicate_succ, ev, ih, pow_succ]; rfl
      rw [e] at hz
      rw [Nat.gcd_zero_right]
      exact IsPeriodicPt.minimalPeriod_dvd (periodic_iff.2 hz)
    rcases Nat.eq_zero_or_pos x with rfl | hx
    · refine ⟨List.replicate y false, by simp [List.count_replicate], by simp,
        fun ι _ r u h ⟨z, hz⟩ =>
        ⟨ι, inferInstance, u⁻¹, r, h.turn, by rw [← turn_ofFin, mkM_turn], z, ?_⟩⟩
      have e : ∀ x, ev r u (List.replicate x false) = u ^ x := fun x => by
        induction x with
        | zero => rfl
        | succ x ih => rw [List.replicate_succ, ev, ih, pow_succ]; rfl
      rw [e] at hz
      rw [Nat.gcd_zero_left, mp_inv]
      exact IsPeriodicPt.minimalPeriod_dvd (periodic_iff.2 hz)
    rcases Nat.le_total y x with hyx | hyx
    · obtain ⟨L, h1, h2, h3⟩ := ih (x - y) y (by omega)
      refine ⟨sbR L, by rw [(count_sbR L).1]; omega, by rw [(count_sbR L).2, h2],
        fun ι _ r u h hz => ?_⟩
      have h4 := h3 ι r (u * r) (isH2_back h) (by simpa only [ev_sbR] using hz)
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hyx
      rw [← mkM_shear, shear_back, Nat.add_sub_cancel_left] at h4
      rwa [Nat.gcd_comm, Nat.gcd_self_add_right, Nat.gcd_comm]
    · obtain ⟨L, h1, h2, h3⟩ := ih x (y - x) (by omega)
      refine ⟨sbU L, by rw [(count_sbU L).1, h1], by rw [(count_sbU L).2]; omega,
        fun ι _ r u h hz => ?_⟩
      obtain ⟨h', e⟩ := back_U h
      have h4 := h3 ι (r * u) u h' (by simpa only [ev_sbU] using hz)
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hyx
      rw [e, Nat.add_sub_cancel_left] at h4
      rwa [Nat.gcd_self_add_right]

variable {p w t₁ t₂ h₁ h₂ : ℕ} (hp : 0 < p) (hw : p < w) (ht₁ : t₁ < p) (ht₂ : t₂ < w)
  (hh₁ : 0 < h₁) (hh₂ : 0 < h₂)

lemma ev_wid (hw0 : 0 < w) (L : List Bool) : ∀ {j y : ℕ} (hj : j < w)
    (hy : y + L.count false < h₂),
    ev (r2 hp hw h₁ h₂) (u2 hw ht₁ ht₂ hh₁ hh₂) L
        (wid hj ((Nat.le_add_right y _).trans_lt hy)) =
      wid (Nat.mod_lt (j + L.count true) hw0) hy := by
  induction L with
  | nil =>
    intro j y hj hy
    simp only [ev, Perm.one_apply, List.count_nil, add_zero]
    rw [wid_congr]; exact ⟨(Nat.mod_eq_of_lt hj).symm, rfl⟩
  | cons b L ih =>
    intro j y hj hy
    cases b with
    | true =>
      have e1 : (true :: L).count false = L.count false := by simp
      have e2 : (true :: L).count true = L.count true + 1 := by simp
      rw [e1] at hy
      change ev _ _ L (r2 hp hw h₁ h₂ (wid hj _)) = _
      rw [r2_wid1, ih _ hy, wid_congr, e1, e2, Nat.mod_add_mod]
      exact ⟨by congr 1; ring, rfl⟩
    | false =>
      have e1 : (false :: L).count false = L.count false + 1 := by simp
      have e2 : (false :: L).count true = L.count true := by simp
      rw [e1] at hy
      change ev _ _ L (u2 hw ht₁ ht₂ hh₁ hh₂ (wid hj _)) = _
      rw [u2_wid1 hw ht₁ ht₂ hh₁ hh₂ hj (show y + 1 < h₂ by omega), ih hj (by omega), wid_congr,
        e1, e2]
      exact ⟨rfl, by ring⟩

/-- **a closed geodesic through the free part of the wide cylinder**, as a word -/
theorem fixed_word (L : List Bool) (h1 : L.count false = h₂) (h2 : L.count true ≡ t₂ [MOD w]) :
    ∃ z, ev (r2 hp hw h₁ h₂) (u2 hw ht₁ ht₂ hh₁ hh₂) L z = z := by
  have hw0 : 0 < w := hp.trans hw
  have hmem : false ∈ L := List.count_pos_iff.1 (by omega)
  obtain ⟨A, B, rfl, hA⟩ := List.eq_append_cons_of_mem hmem
  have hA0 : A.count false = 0 := List.count_eq_zero.2 hA
  have hB : B.count false + 1 = h₂ := by
    rw [List.count_append, hA0, List.count_cons_self] at h1; omega
  rw [List.count_append, List.count_cons_of_ne (by decide)] at h2
  set x := A.count true
  set x' := B.count true
  -- the column of the start
  obtain ⟨j, hj, hj1⟩ : ∃ j < w, (j + x) + (w - t₂) ≡ p [MOD w] := by
    refine ⟨(p + t₂ + (w * x - x)) % w, Nat.mod_lt _ hw0, ?_⟩
    have hx : x ≤ w * x := Nat.le_mul_of_pos_left _ hw0
    refine (((Nat.mod_modEq _ _).add_right x).add_right _).trans ?_
    rw [show p + t₂ + (w * x - x) + x + (w - t₂) = p + w * (x + 1) by rw [Nat.mul_add]; omega]
    rw [Nat.ModEq, Nat.add_mul_mod_self_left]
  refine ⟨wid hj (show 0 + B.count false < h₂ by omega), ?_⟩
  rw [ev_append, Perm.mul_apply,
    ev_wid hp hw ht₁ ht₂ hh₁ hh₂ hw0 A hj (show 0 + B.count false + A.count false < h₂ by omega)]
  have hk : ((j + x) % w + (w - t₂)) % w = p := by
    rw [Nat.mod_add_mod, hj1, Nat.mod_eq_of_lt hw]
  rw [ev, Perm.mul_apply]
  change ev _ _ B (u2 hw ht₁ ht₂ hh₁ hh₂ (wid _ _)) = _
  rw [u2_widT hw ht₁ ht₂ hh₁ hh₂ _ _ (by omega) (by rw [hk]; omega),
    ev_wid hp hw ht₁ ht₂ hh₁ hh₂ hw0 B _ (by omega), wid_congr]
  refine ⟨?_, rfl⟩
  rw [hk]
  have h3 : p + x' ≡ j [MOD w] := by
    refine Nat.ModEq.add_right_cancel' t₂ ?_
    have e1 : p + x' + t₂ ≡ (j + x) + (w - t₂) + x' + t₂ [MOD w] :=
      (hj1.symm.add_right x').add_right t₂
    refine e1.trans ?_
    rw [show j + x + (w - t₂) + x' + t₂ = j + (x + x') + w by omega]
    refine Nat.ModEq.trans ?_ (h2.add_left j)
    rw [Nat.ModEq, Nat.add_mod_right]
  rw [h3, Nat.mod_eq_of_lt hj]

/-- **short horizontal cycles in the orbit** -/
theorem exists_short {x : ℕ} (hx : x ≡ t₂ [MOD w]) :
    Short (Quot.mk Move (S2 hp hw ht₁ ht₂ hh₁ hh₂)) (x.gcd h₂) := by
  obtain ⟨L, h1, h2, h3⟩ := exists_word (x + h₂) x h₂ le_rfl
  exact h3 _ _ _ (isH2_2 hp hw ht₁ ht₂ hh₁ hh₂)
    (fixed_word hp hw ht₁ ht₂ hh₁ hh₂ L h2 (by rw [h1]; exact hx))

end Words

end Sq
end RationalBilliards
