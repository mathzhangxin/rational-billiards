/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec15_LShape.QuarterTurn

/-!
# Shears of the two models, potentials, and short horizontal cycles

Second part of an elementary proof of the part of McMullen's classification that Theorems 1.8 and
1.9 use (paper v14, tex 5967–5969).

* `ofFin_eq_of_map`: a map of the squares that commutes with both permutations is a renumbering;
* `shear_S2`, `shear_S1`: the shear adds the heights to the twists;
* `eq_zero_of_potential`: a function on the squares of a primitive surface with values in an abelian
  group and constant increments has increments of a trivial kind;
* `exists_word`: Euclid's algorithm for words in `r` and `u`;
* `fixed_word`: every word with `h₂` letters `u` and `x ≡ t₂` letters `r` fixes a square of the wide
  cylinder.
-/

open Set Function Equiv

namespace RationalBilliards
namespace Sq

/-! ## Renumberings from maps -/

section Maps

variable {ι ι' : Type} [Finite ι] [Finite ι']

lemma ofFin_eq_of_map {r u : Perm ι} {r' u' : Perm ι'} (h : IsH2 r u) (h' : IsH2 r' u')
    (f : ι → ι') (hr : ∀ z, f (r z) = r' (f z)) (hu : ∀ z, f (u z) = u' (f z))
    (hc : Nat.card ι = Nat.card ι') (z₀ : ι) : ofFin h = ofFin h' := by
  have hri : ∀ z, f (r⁻¹ z) = r'⁻¹ (f z) := fun z => by
    rw [Perm.eq_inv_iff_eq, ← hr, ai]
  have hui : ∀ z, f (u⁻¹ z) = u'⁻¹ (f z) := fun z => by
    rw [Perm.eq_inv_iff_eq, ← hu, ai]
  have hs : Surjective f := fun x => by
    obtain ⟨v, hv⟩ := h'.1 (f z₀) x
    clear hc
    induction hv with
    | refl => exact ⟨z₀, rfl⟩
    | right _ ih => obtain ⟨z, rfl⟩ := ih; exact ⟨r z, hr z⟩
    | left _ ih => obtain ⟨z, rfl⟩ := ih; exact ⟨r⁻¹ z, hri z⟩
    | up _ ih => obtain ⟨z, rfl⟩ := ih; exact ⟨u z, hu z⟩
    | down _ ih => obtain ⟨z, rfl⟩ := ih; exact ⟨u⁻¹ z, hui z⟩
  have hb : Bijective f := (Nat.bijective_iff_surjective_and_card f).2 ⟨hs, hc⟩
  exact (ofFin_eq_iff h h').2 ⟨Equiv.ofBijective f hb, hr, hu⟩

lemma lattice_ofFin {r u : Perm ι} (h : IsH2 r u) : Prim (ofFin h) ↔ lattice r u = ⊤ :=
  @prim_ofPair ι (Fintype.ofFinite ι) r u h

omit [Finite ι] in
/-- **potentials**: constant increments vanish on a primitive surface -/
lemma eq_zero_of_potential {r u : Perm ι} (hL : lattice r u = ⊤) {M : Type} [AddCommGroup M]
    (φ : ι → M) {α β : M} (hr : ∀ z, φ (r z) = φ z + α) (hu : ∀ z, φ (u z) = φ z + β) :
    α = 0 ∧ β = 0 := by
  have hri : ∀ z, φ (r⁻¹ z) = φ z - α := fun z => by
    have := hr (r⁻¹ z); rw [ai] at this; rw [this]; abel
  have hui : ∀ z, φ (u⁻¹ z) = φ z - β := fun z => by
    have := hu (u⁻¹ z); rw [ai] at this; rw [this]; abel
  have hw : ∀ i j v, Walk r u i j v → φ j = φ i + (v.1 • α + v.2 • β) := by
    intro i j v h
    induction h with
    | refl => simp
    | right _ ih => rw [hr, ih, Prod.fst_add, Prod.snd_add, add_zsmul, add_zsmul]; simp; abel
    | left _ ih => rw [hri, ih, Prod.fst_sub, Prod.snd_sub, sub_zsmul, sub_zsmul]; simp; abel
    | up _ ih => rw [hu, ih, Prod.fst_add, Prod.snd_add, add_zsmul, add_zsmul]; simp; abel
    | down _ ih => rw [hui, ih, Prod.fst_sub, Prod.snd_sub, sub_zsmul, sub_zsmul]; simp; abel
  let f : ℤ × ℤ →+ M :=
    { toFun := fun v => v.1 • α + v.2 • β
      map_zero' := by simp
      map_add' := fun v w => by
        simp only [Prod.fst_add, Prod.snd_add, add_zsmul]; abel }
  have h1 : lattice r u ≤ f.ker := by
    refine (AddSubgroup.closure_le _).2 ?_
    rintro v ⟨i, hi⟩
    have := hw i i v hi
    exact (add_eq_left.1 this.symm)
  rw [hL] at h1
  have e1 : f (1, 0) = 0 := h1 (AddSubgroup.mem_top _)
  have e2 : f (0, 1) = 0 := h1 (AddSubgroup.mem_top _)
  exact ⟨by simpa [f] using e1, by simpa [f] using e2⟩

end Maps

/-! ## Single steps in the two models -/

section Steps

variable {p w t₁ t₂ h₁ h₂ : ℕ} (hp : 0 < p) (hw : p < w) (ht₁ : t₁ < p) (ht₂ : t₂ < w)
  (hh₁ : 0 < h₁) (hh₂ : 0 < h₂)

lemma r2_nar1 {i y : ℕ} (hi : i < p) (hy : y < h₁) :
    r2 hp hw h₁ h₂ (nar hi hy) = nar (Nat.mod_lt (i + 1) hp) hy := r2_nar hp hw hi hy 1

lemma r2_wid1 {j y : ℕ} (hj : j < w) (hy : y < h₂) :
    r2 hp hw h₁ h₂ (wid hj hy) = wid (Nat.mod_lt (j + 1) (hp.trans hw)) hy :=
  r2_wid hp hw hj hy 1

lemma u2_nar1 {i y : ℕ} (hi : i < p) (hy : y + 1 < h₁) :
    u2 hw ht₁ ht₂ hh₁ hh₂ (nar hi (Nat.lt_of_succ_lt hy)) = nar hi hy := by
  rw [← u2_nar hw ht₁ ht₂ hh₁ hh₂ hi hy, pow_succ', Perm.mul_apply, u2_nar]

lemma u2_wid1 {j y : ℕ} (hj : j < w) (hy : y + 1 < h₂) :
    u2 hw ht₁ ht₂ hh₁ hh₂ (wid hj (Nat.lt_of_succ_lt hy)) = wid hj hy := by
  rw [← u2_wid hw ht₁ ht₂ hh₁ hh₂ hj hy, pow_succ', Perm.mul_apply, u2_wid]

lemma u2_narT {i y : ℕ} (hi : i < p) (hy : y < h₁) (e : y + 1 = h₁) :
    u2 hw ht₁ ht₂ hh₁ hh₂ (nar hi hy) =
      wid ((Nat.mod_lt (i + (p - t₁)) (Nat.zero_lt_of_lt ht₁)).trans hw) hh₂ := by
  rw [← u2_nar_top hw ht₁ ht₂ hh₁ hh₂ hi, ← u2_nar hw ht₁ ht₂ hh₁ hh₂ hi hy, ← Perm.mul_apply,
    ← pow_succ']
  subst e; rfl

lemma u2_widT {j y : ℕ} (hj : j < w) (hy : y < h₂) (e : y + 1 = h₂)
    (hk : ¬ (j + (w - t₂)) % w < p) : u2 hw ht₁ ht₂ hh₁ hh₂ (wid hj hy) =
      wid (Nat.mod_lt (j + (w - t₂)) (Nat.zero_lt_of_lt ht₂)) hh₂ := by
  rw [← u2_wid_top hw ht₁ ht₂ hh₁ hh₂ hj hk, ← u2_wid hw ht₁ ht₂ hh₁ hh₂ hj hy, ← Perm.mul_apply,
    ← pow_succ']
  subst e; rfl

lemma u2_widW {j y : ℕ} (hj : j < w) (hy : y < h₂) (e : y + 1 = h₂)
    (hk : (j + (w - t₂)) % w < p) : u2 hw ht₁ ht₂ hh₁ hh₂ (wid hj hy) = nar hk hh₁ := by
  rw [← u2_wid_win hw ht₁ ht₂ hh₁ hh₂ hj hk, ← u2_wid hw ht₁ ht₂ hh₁ hh₂ hj hy, ← Perm.mul_apply,
    ← pow_succ']
  subst e; rfl

end Steps

/-! ## The shear -/

section Shear

/-- the shear undone on permutations -/
lemma isH2_back {ι : Type} {r u : Perm ι} (h : IsH2 r u) : IsH2 r (u * r) := by
  have h1 := h.turn.shear.turn.shear.turn.turn.turn
  refine Conj.isH2 (e := u) ⟨fun z => ?_, fun z => ?_⟩ h1
  · simp only [mul_inv_rev, inv_inv, Perm.mul_apply, ai]
  · simp only [mul_inv_rev, inv_inv, Perm.mul_apply]

lemma shear_back {ι : Type} [Finite ι] {r u : Perm ι} (h : IsH2 r u) :
    shear (ofFin (isH2_back h)) = ofFin h := by
  rw [shear_ofFin]
  congr 1
  rw [mul_assoc, mul_inv_cancel, mul_one]

variable {p w t₁ t₂ h₁ h₂ : ℕ}

private lemma mod_aux {i y p t h : ℕ} (hp : 0 < p) (ht : t < p) (hy : y + 1 = h) :
    ((i + y) % p + 1) % p + (p - (t + h) % p) ≡ i + (p - t) [MOD p] := by
  have h1 := Nat.mod_lt (t + h) hp
  have h2 : ((i + y) % p + 1) % p ≡ i + h [MOD p] := by
    rw [← hy, ← Nat.add_assoc]
    exact (Nat.mod_modEq _ _).trans ((Nat.mod_modEq _ _).add_right 1)
  refine Nat.ModEq.add_right_cancel' ((t + h) % p) ?_
  have h3 : ((i + y) % p + 1) % p + (p - (t + h) % p) + (t + h) % p =
      ((i + y) % p + 1) % p + p := by omega
  rw [h3]
  have h4 : i + (p - t) + (t + h) % p ≡ i + (p - t) + (t + h) [MOD p] :=
    (Nat.mod_modEq _ _).add_left _
  refine ((h2.add_right p).trans ?_).trans h4.symm
  rw [show i + (p - t) + (t + h) = i + h + p by omega]

/-- **the shear of a two-cylinder surface** adds the heights to the twists -/
theorem shear_S2 (hp : 0 < p) (hw : p < w) (ht₁ : t₁ < p) (ht₂ : t₂ < w) (hh₁ : 0 < h₁)
    (hh₂ : 0 < h₂) : shear (S2 hp hw ht₁ ht₂ hh₁ hh₂) =
      S2 hp hw (Nat.mod_lt (t₁ + h₁) hp) (Nat.mod_lt (t₂ + h₂) (hp.trans hw)) hh₁ hh₂ := by
  have hw0 : 0 < w := hp.trans hw
  set H := isH2_2 hp hw (Nat.mod_lt (t₁ + h₁) hp) (Nat.mod_lt (t₂ + h₂) hw0) hh₁ hh₂
  rw [S2, S2, ← shear_back H]
  congr 1
  let f : Sq2 p w h₁ h₂ → Sq2 p w h₁ h₂ := fun z =>
    (r2 hp hw h₁ h₂ ^ z.1.2) z
  have fn : ∀ {i y : ℕ} (hi : i < p) (hy : y < h₁),
      f (nar hi hy) = nar (Nat.mod_lt (i + y) hp) hy := fun hi hy => r2_nar hp hw hi hy _
  have fw : ∀ {j y : ℕ} (hj : j < w) (hy : y < h₂),
      f (wid hj hy) = wid (Nat.mod_lt (j + y) hw0) hy := fun hj hy => r2_wid hp hw hj hy _
  refine ofFin_eq_of_map _ _ f (fun z => ?_) (fun z => ?_) rfl (nar hp hh₁)
  · rcases sq_cases z with ⟨i, y, hi, hy, rfl⟩ | ⟨j, y, hj, hy, rfl⟩
    · rw [r2_nar1, fn, fn, r2_nar1, nar_congr]
      exact ⟨by rw [Nat.mod_add_mod, Nat.mod_add_mod]; congr 1; ring, rfl⟩
    · rw [r2_wid1, fw, fw, r2_wid1, wid_congr]
      exact ⟨by rw [Nat.mod_add_mod, Nat.mod_add_mod]; congr 1; ring, rfl⟩
  · rw [Perm.mul_apply]
    rcases sq_cases z with ⟨i, y, hi, hy, rfl⟩ | ⟨j, y, hj, hy, rfl⟩
    · rw [fn, r2_nar1]
      by_cases e : y + 1 < h₁
      · rw [u2_nar1 hw ht₁ ht₂ hh₁ hh₂ hi e, u2_nar1 _ _ _ _ _ _ e, fn, nar_congr]
        exact ⟨by rw [Nat.mod_add_mod]; rfl, rfl⟩
      · have e : y + 1 = h₁ := by omega
        rw [u2_narT hw ht₁ ht₂ hh₁ hh₂ hi hy e, u2_narT _ _ _ _ _ _ _ e, fw, wid_congr]
        refine ⟨?_, rfl⟩
        rw [add_zero, Nat.mod_eq_of_lt ((Nat.mod_lt _ hp).trans hw)]
        exact (mod_aux hp ht₁ e).symm
    · rw [fw, r2_wid1]
      by_cases e : y + 1 < h₂
      · rw [u2_wid1 hw ht₁ ht₂ hh₁ hh₂ hj e, u2_wid1 _ _ _ _ _ _ e, fw, wid_congr]
        exact ⟨by rw [Nat.mod_add_mod]; rfl, rfl⟩
      · have e : y + 1 = h₂ := by omega
        have h3 := (mod_aux (i := j) hw0 ht₂ e)
        by_cases h4 : (j + (w - t₂)) % w < p
        · rw [u2_widW hw ht₁ ht₂ hh₁ hh₂ hj hy e h4, u2_widW _ _ _ _ _ _ _ e (by rw [h3]; exact h4),
            fn, nar_congr]
          exact ⟨by rw [add_zero, Nat.mod_eq_of_lt h4]; exact h3.symm, rfl⟩
        · rw [u2_widT hw ht₁ ht₂ hh₁ hh₂ hj hy e h4, u2_widT _ _ _ _ _ _ _ e (by rw [h3]; exact h4),
            fw, wid_congr]
          exact ⟨by rw [add_zero, Nat.mod_mod]; exact h3.symm, rfl⟩

end Shear

/-! ## One cylinder of height one -/

section One

variable {a b c t : ℕ}

/-- the square number `k` of the one-cylinder model of height one -/
def sq1 {k : ℕ} (hk : k < a + b + c) : Sq1 a b c 1 := ⟨(⟨k, hk⟩, 0), one_pos⟩

lemma sq1_cases (z : Sq1 a b c 1) : ∃ (k : ℕ) (hk : k < a + b + c), z = sq1 hk := by
  obtain ⟨⟨⟨k, hk⟩, y⟩, hy⟩ := z
  obtain rfl : y = 0 := Nat.lt_one_iff.1 hy
  exact ⟨k, hk, rfl⟩

lemma sq1_congr {k k' : ℕ} {hk : k < a + b + c} {hk' : k' < a + b + c} :
    sq1 hk = sq1 hk' ↔ k = k' := by
  constructor
  · intro h; exact congrArg (fun z : Sq1 a b c 1 => z.1.1.1) h
  · rintro rfl; rfl

lemma r1_sq {k : ℕ} (hk : k < a + b + c) : (r1 a b c 1 (sq1 hk)).1.1.1 =
    if k + 1 < a + b + c then k + 1 else 0 := by
  have h := rS_pow (R1 (w := a + b + c)) (fun _ => 1) (fun _ => rfl) ⟨k, hk⟩ one_pos 1
  rw [pow_one, pow_one] at h
  exact (congrArg (fun z => z.1.1) h).trans (R1_val _)

lemma u1_sq (ht : t < a + b + c) {k : ℕ} (hk : k < a + b + c) :
    (u1 a b c t 1 ht one_pos (sq1 hk)).1.1.1 = t1 a b c t k := by
  have h := uS_pow_ht (T1 a b c t ht) (fun _ => 1) (fun _ => one_pos) ⟨k, hk⟩
  rw [pow_one] at h
  exact congrArg (fun z : Sq1 a b c 1 => z.1.1.1) h

lemma sq1_ext {z z' : Sq1 a b c 1} (h : z.1.1.1 = z'.1.1.1) : z = z' := by
  obtain ⟨k, hk, rfl⟩ := sq1_cases z
  obtain ⟨k', hk', rfl⟩ := sq1_cases z'
  exact sq1_congr.2 h

/-- the shear of a one-cylinder surface of height one adds one to the twist -/
theorem shear_S1 (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (ht : t < a + b + c)
    (ht' : (if t + 1 < a + b + c then t + 1 else 0) < a + b + c) :
    shear (S1 ha hb hc ht one_pos) = S1 ha hb hc ht' one_pos := by
  rw [S1, S1, ← shear_back (isH2_1 ha hb hc ht' one_pos)]
  congr 1
  refine ofFin_eq_of_map _ _ id (fun z => rfl) (fun z => ?_) rfl (sq1 ht)
  obtain ⟨k, hk, rfl⟩ := sq1_cases z
  rw [Perm.mul_apply]
  obtain ⟨k', hk', e⟩ := sq1_cases (r1 a b c 1 (sq1 hk))
  have e1 := r1_sq hk
  rw [e] at e1
  change k' = _ at e1
  dsimp only [id]
  rw [e]
  apply sq1_ext
  rw [u1_sq, u1_sq]
  unfold t1
  dsimp only
  split_ifs at e1 ⊢ <;> omega

/-- the cyclic relabeling -/
lemma rot_S1 {h : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (ht : t < a + b + c) (hh : 0 < h) :
    ∃ (t' : ℕ) (ht' : t' < b + c + a), S1 ha hb hc ht hh = S1 hb hc ha ht' hh := by
  have h2 := isH2_1 ha hb hc ht hh
  have M := (is1_model ha hb hc ht hh).rot h2
  obtain ⟨e, he⟩ := M.conj h2 hh
  exact ⟨_, M.ht, ((ofFin_eq_iff (isH2_1 hb hc ha M.ht hh) h2).2 ⟨e, he⟩).symm⟩

private lemma sub_aux {g A y w : ℕ} (hy : y < g) (hA : A < w) : y + g * A < g * w :=
  calc y + g * A < g + g * A := by omega
    _ = g * (A + 1) := by ring
    _ ≤ g * w := Nat.mul_le_mul_left _ hA

/-- **the quarter turn of a one-cylinder surface of height one and twist zero** -/
theorem turn_S1 {b₀ c₀ g s : ℕ} (ha : 0 < a) (hb : 0 < g * b₀) (hc : 0 < g * c₀)
    (hs : s < b₀ + c₀) (hcop : Nat.Coprime b₀ c₀) (h1 : (s * c₀ + 1) % (b₀ + c₀) = 0)
    (hw : 1 < b₀ + c₀) (hg : 0 < g) :
    turn (S1 ha hb hc (show 0 < a + g * b₀ + g * c₀ by omega) one_pos) =
      S2 one_pos hw one_pos hs ha hg := by
  symm
  rw [S1, turn_ofFin, S2]
  have hw0 : 0 < b₀ + c₀ := by omega
  have hN : g * b₀ + g * c₀ = g * (b₀ + c₀) := by ring
  have hlt : ∀ {j y : ℕ}, y < g → a + (y + g * ((j * c₀) % (b₀ + c₀))) < a + g * b₀ + g * c₀ :=
    fun {j _} hy => by have := sub_aux hy (Nat.mod_lt (j * c₀) hw0); omega
  let v : Sq2 1 (b₀ + c₀) a g → ℕ := fun z =>
    if z.1.1.1 < 1 then z.1.2 else a + (z.1.2 + g * (((z.1.1.1 - 1) * c₀) % (b₀ + c₀)))
  have vn : ∀ {i y : ℕ} (hi : i < 1) (hy : y < a), v (nar hi hy) = y :=
    fun hi hy => ite_eq_left hi
  have vw : ∀ {j y : ℕ} (hj : j < b₀ + c₀) (hy : y < g),
      v (wid hj hy) = a + (y + g * ((j * c₀) % (b₀ + c₀))) := fun {j y} hj hy => by
    refine (ite_eq_right (show ¬ 1 + j < 1 by omega)).trans ?_
    change a + (y + g * (((1 + j - 1) * c₀) % (b₀ + c₀))) = _
    rw [Nat.add_sub_cancel_left]
  have hv : ∀ z, v z < a + g * b₀ + g * c₀ := fun z => by
    rcases sq_cases z with ⟨i, y, hi, hy, rfl⟩ | ⟨j, y, hj, hy, rfl⟩
    · rw [vn]; omega
    · rw [vw]; exact hlt hy
  let f : Sq2 1 (b₀ + c₀) a g → Sq1 a (g * b₀) (g * c₀) 1 := fun z => sq1 (hv z)
  have fn : ∀ {i y : ℕ} (hi : i < 1) (hy : y < a), (f (nar hi hy)).1.1.1 = y := vn
  have fw : ∀ {j y : ℕ} (hj : j < b₀ + c₀) (hy : y < g),
      (f (wid hj hy)).1.1.1 = a + (y + g * ((j * c₀) % (b₀ + c₀))) := vw
  refine ofFin_eq_of_map _ _ f (fun z => ?_) (fun z => ?_) ?_ (nar one_pos ha)
  · rw [Perm.eq_inv_iff_eq]
    apply sq1_ext
    rcases sq_cases z with ⟨i, y, hi, hy, rfl⟩ | ⟨j, y, hj, hy, rfl⟩
    · rw [r2_nar1, fn]
      obtain ⟨k, hk, e⟩ := sq1_cases (f (nar (Nat.mod_lt (i + 1) one_pos) hy))
      have e1 := fn (Nat.mod_lt (i + 1) one_pos) hy
      rw [e] at e1 ⊢
      change k = y at e1
      rw [u1_sq]; unfold t1; dsimp only; split_ifs <;> omega
    · rw [r2_wid1, fw]
      obtain ⟨k, hk, e⟩ := sq1_cases (f (wid (Nat.mod_lt (j + 1) hw0) hy))
      have e1 := fw (Nat.mod_lt (j + 1) hw0) hy
      rw [e] at e1 ⊢
      change k = _ at e1
      rw [u1_sq]
      have e2 : ((j + 1) % (b₀ + c₀) * c₀) % (b₀ + c₀) =
          ((j * c₀) % (b₀ + c₀) + c₀) % (b₀ + c₀) := by
        rw [Nat.mod_mul_mod, Nat.mod_add_mod]; congr 1; ring
      rw [e2] at e1
      have hA := Nat.mod_lt (j * c₀) hw0
      set A := (j * c₀) % (b₀ + c₀)
      have h3 := sub_aux hy hA
      by_cases h4 : A < b₀
      · rw [Nat.mod_eq_of_lt (by omega)] at e1
        have h5 : g * A + g ≤ g * b₀ := by
          rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ h4
        rw [Nat.mul_add] at e1
        unfold t1; dsimp only; split_ifs <;> omega
      · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at e1
        obtain ⟨B, hB⟩ : ∃ B, A = b₀ + B := ⟨A - b₀, by omega⟩
        rw [show A + c₀ - (b₀ + c₀) = B by omega] at e1
        have h5 : g * A = g * b₀ + g * B := by rw [hB, Nat.mul_add]
        have h6 : g * B + g ≤ g * c₀ := by
          rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ (by omega)
        unfold t1; dsimp only; split_ifs <;> omega
  · apply sq1_ext
    rcases sq_cases z with ⟨i, y, hi, hy, rfl⟩ | ⟨j, y, hj, hy, rfl⟩
    · obtain ⟨k, hk, e⟩ := sq1_cases (f (nar hi hy))
      have e1 := fn hi hy
      rw [e] at e1 ⊢
      change k = y at e1
      rw [r1_sq]
      by_cases e3 : y + 1 < a
      · rw [u2_nar1 hw one_pos hs ha hg hi e3, fn, ite_eq_left (by omega), e1]
      · rw [u2_narT hw one_pos hs ha hg hi hy (by omega), fw, Nat.mod_one, zero_mul, Nat.zero_mod,
          mul_zero, ite_eq_left (by omega)]
        omega
    · obtain ⟨k, hk, e⟩ := sq1_cases (f (wid hj hy))
      have e1 := fw hj hy
      rw [e] at e1 ⊢
      change k = _ at e1
      rw [r1_sq]
      have hA := Nat.mod_lt (j * c₀) hw0
      by_cases e3 : y + 1 < g
      · have h3 := sub_aux e3 hA
        rw [u2_wid1 hw one_pos hs ha hg hj e3, fw, ite_eq_left (by omega), e1]
        omega
      · have hK : ((j + (b₀ + c₀ - s)) % (b₀ + c₀) * c₀) % (b₀ + c₀) =
            ((j * c₀) % (b₀ + c₀) + 1) % (b₀ + c₀) := by
          rw [Nat.mod_mul_mod, Nat.mod_add_mod]
          have h5 : (j + (b₀ + c₀ - s)) * c₀ + (s * c₀ + 1) = j * c₀ + 1 + (b₀ + c₀) * c₀ := by
            obtain ⟨d, hd⟩ : ∃ d, b₀ + c₀ = s + d := ⟨b₀ + c₀ - s, by omega⟩
            rw [hd, Nat.add_sub_cancel_left]; ring
          have h6 := congrArg (· % (b₀ + c₀)) h5
          simp only [Nat.add_mul_mod_self_left] at h6
          rwa [Nat.add_mod, h1, add_zero, Nat.mod_mod] at h6
        have hK0 : (j + (b₀ + c₀ - s)) % (b₀ + c₀) < 1 ↔ (j * c₀) % (b₀ + c₀) + 1 = b₀ + c₀ := by
          constructor
          · intro h
            rw [Nat.lt_one_iff.1 h, zero_mul, Nat.zero_mod] at hK
            by_contra h7
            rw [Nat.mod_eq_of_lt (by omega)] at hK; omega
          · intro h
            rw [h, Nat.mod_self] at hK
            have h8 : Nat.Coprime (b₀ + c₀) c₀ := by
              rw [Nat.coprime_add_self_left]; exact hcop
            have h7 := h8.dvd_of_dvd_mul_right (Nat.dvd_of_mod_eq_zero hK)
            exact Nat.lt_one_iff.2 (Nat.eq_zero_of_dvd_of_lt h7 (Nat.mod_lt _ hw0))
        set A := (j * c₀) % (b₀ + c₀) with hAd
        by_cases h4 : (j + (b₀ + c₀ - s)) % (b₀ + c₀) < 1
        · rw [u2_widW hw one_pos hs ha hg hj hy (by omega) h4, fn, ite_eq_right]
          have h7 := hK0.1 h4
          have h8 : g * (b₀ + c₀) = g * A + g := by rw [← h7]; ring
          omega
        · have h7 : A + 1 < b₀ + c₀ := by have := mt hK0.2 h4; omega
          rw [u2_widT hw one_pos hs ha hg hj hy (by omega) h4, fw, hK, Nat.mod_eq_of_lt h7]
          have h8 : g * (A + 1) = g * A + g := by ring
          have h9 := sub_aux hg h7
          rw [ite_eq_left (by omega)]
          omega
  · rw [card_Sq2]
    let _ := Fintype.ofFinite (Sq1 a (g * b₀) (g * c₀) 1)
    rw [Nat.card_eq_fintype_card, card_S]
    simp; ring

end One

end Sq
end RationalBilliards
