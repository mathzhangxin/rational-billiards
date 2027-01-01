/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec15_LShape.PeriodLattice

/-!
# Section 15.3: "Applying its inverse gives a primitive surface"

For a Hermite matrix `H = (a b; 0 c)`, `enl H : Surf → Surf` enlarges the period lattice by `H`
(`Sec15_LShape/PeriodLattice.lean`).  Proved here:

* `enl_injective`: `enl H` is injective: the corners at the period lattice are recognized, and
  `r^a`, `u^c r^b` are the original permutations on them;
* `exists_enl`: **a surface whose period lattice is `H ℤ²` is `enl H Y'` for a surface `Y'`**: the
  squares at the period lattice with `r^a`, `u^c r^b` ("Applying its inverse gives a primitive
  surface", tex 5946–5947);
* `exists_herm`, `herm_unique`: a period lattice has exactly one Hermite matrix.
-/

open Set Function Equiv

namespace RationalBilliards
namespace Sq

/-! ## Hermite matrices -/

/-- the lattice with the basis `(a, 0)`, `(b, c)` -/
def latH (a b c : ℕ) : AddSubgroup (ℤ × ℤ) := (⊤ : AddSubgroup (ℤ × ℤ)).map (matHom a b c)

lemma mem_latH {a b c : ℕ} {v : ℤ × ℤ} : v ∈ latH a b c ↔
    ∃ s t : ℤ, v = (a * s + b * t, c * t) := by
  constructor
  · rintro ⟨w, -, rfl⟩; exact ⟨w.1, w.2, rfl⟩
  · rintro ⟨s, t, rfl⟩; exact ⟨(s, t), trivial, rfl⟩

lemma matHom_injective {a b c : ℕ} (H : Herm a b c) : Injective (matHom a b c) := by
  intro v w h
  have ha : (a : ℤ) ≠ 0 := by have := H.ha; omega
  have hc : (c : ℤ) ≠ 0 := by have := H.hc; omega
  have h1 : (a : ℤ) * v.1 + b * v.2 = a * w.1 + b * w.2 := congrArg Prod.fst h
  have h2 : (c : ℤ) * v.2 = c * w.2 := congrArg Prod.snd h
  have h3 : v.2 = w.2 := mul_left_cancel₀ hc h2
  rw [h3] at h1
  exact Prod.ext (mul_left_cancel₀ ha (add_right_cancel h1)) h3

/-- a small vector of the lattice is zero -/
lemma eq_zero_of_mem_latH {a b c : ℕ} (H : Herm a b c) {x y : ℤ} (hx : |x| < a) (hy : |y| < c)
    (h : (x, y) ∈ latH a b c) : x = 0 ∧ y = 0 := by
  obtain ⟨s, t, e⟩ := mem_latH.1 h
  have e1 : x = a * s + b * t := congrArg Prod.fst e
  have e2 : y = c * t := congrArg Prod.snd e
  have ha := H.ha; have hc := H.hc
  have h3 : y = 0 := Int.eq_zero_of_abs_lt_dvd ⟨t, e2⟩ hy
  have h4 : t = 0 := by
    rcases mul_eq_zero.1 (e2.symm.trans h3) with h | h
    · omega
    · exact h
  rw [h4, mul_zero, add_zero] at e1
  exact ⟨Int.eq_zero_of_abs_lt_dvd ⟨s, e1⟩ hx, h3⟩

/-- **a lattice determines its Hermite matrix** -/
lemma herm_unique {a b c a' b' c' : ℕ} (H : Herm a b c) (H' : Herm a' b' c')
    (h : latH a b c = latH a' b' c') : a = a' ∧ b = b' ∧ c = c' := by
  have key : ∀ {a b c a' b' c' : ℕ}, Herm a b c → Herm a' b' c' → latH a b c = latH a' b' c' →
      a' ∣ a ∧ c' ∣ c := by
    intro a b c a' b' c' H H' h
    have hc' := H'.hc
    have h1 : ((a : ℤ), (0 : ℤ)) ∈ latH a' b' c' := by
      rw [← h]; exact mem_latH.2 ⟨1, 0, by ext <;> simp⟩
    have h2 : ((b : ℤ), (c : ℤ)) ∈ latH a' b' c' := by
      rw [← h]; exact mem_latH.2 ⟨0, 1, by ext <;> simp⟩
    obtain ⟨s, t, e⟩ := mem_latH.1 h1
    obtain ⟨s', t', e'⟩ := mem_latH.1 h2
    have e1 : (a : ℤ) = a' * s + b' * t := congrArg Prod.fst e
    have e2 : (0 : ℤ) = c' * t := congrArg Prod.snd e
    have e3 : (c : ℤ) = c' * t' := congrArg Prod.snd e'
    have h4 : t = 0 := by
      rcases mul_eq_zero.1 e2.symm with h | h
      · omega
      · exact h
    rw [h4, mul_zero, add_zero] at e1
    exact ⟨Int.natCast_dvd_natCast.1 ⟨s, e1⟩, Int.natCast_dvd_natCast.1 ⟨t', e3⟩⟩
  obtain ⟨k1, k2⟩ := key H H' h
  obtain ⟨k3, k4⟩ := key H' H h.symm
  obtain rfl := Nat.dvd_antisymm k3 k1
  obtain rfl := Nat.dvd_antisymm k4 k2
  refine ⟨rfl, ?_, rfl⟩
  have h2 : ((b : ℤ), (c : ℤ)) ∈ latH a b' c := by
    rw [← h]; exact mem_latH.2 ⟨0, 1, by ext <;> simp⟩
  have h3 : ((b' : ℤ), (c : ℤ)) ∈ latH a b' c := mem_latH.2 ⟨0, 1, by ext <;> simp⟩
  have h4 := AddSubgroup.sub_mem _ h2 h3
  have h5 := eq_zero_of_mem_latH H' (x := (b : ℤ) - b') (y := (c : ℤ) - c)
    (by have := H.hb; have := H'.hb; rw [abs_lt]; omega) (by have := H.hc; simp; omega) h4
  omega

/-- **every lattice with a horizontal and a vertical vector has a Hermite matrix** -/
lemma exists_herm {L : AddSubgroup (ℤ × ℤ)} {A B : ℕ} (hA : 0 < A) (hB : 0 < B)
    (h1 : ((A : ℤ), (0 : ℤ)) ∈ L) (h2 : ((0 : ℤ), (B : ℤ)) ∈ L) :
    ∃ a b c, Herm a b c ∧ L = latH a b c := by
  classical
  have ex1 : ∃ a : ℕ, 0 < a ∧ ((a : ℤ), (0 : ℤ)) ∈ L := ⟨A, hA, h1⟩
  have ex2 : ∃ c : ℕ, 0 < c ∧ ∃ p : ℤ, (p, (c : ℤ)) ∈ L := ⟨B, hB, 0, h2⟩
  obtain ⟨ha, haL⟩ := Nat.find_spec ex1
  obtain ⟨hc, p, hpL⟩ := Nat.find_spec ex2
  set a := Nat.find ex1 with hadef
  set c := Nat.find ex2 with hcdef
  have ha' : (0 : ℤ) < a := by exact_mod_cast ha
  have hc' : (0 : ℤ) < c := by exact_mod_cast hc
  have hor : ∀ x : ℤ, (x, (0 : ℤ)) ∈ L → (a : ℤ) ∣ x := by
    intro x hx
    have h3 : (x % a, (0 : ℤ)) ∈ L := by
      have := L.sub_mem hx (L.zsmul_mem haL (x / a))
      convert this using 1
      ext
      · simp only [Prod.smul_mk, smul_eq_mul, Prod.fst_sub]; rw [Int.emod_def]; ring
      · simp
    by_contra hcon
    have h4 : 0 < x % a := lt_of_le_of_ne (Int.emod_nonneg _ ha'.ne')
      fun e => hcon (Int.dvd_of_emod_eq_zero e.symm)
    have h5 := Int.emod_lt_of_pos x ha'
    have h6 : ((x % a).toNat : ℤ) = x % a := Int.toNat_of_nonneg h4.le
    exact Nat.find_min ex1 (m := (x % a).toNat) (by omega) ⟨by omega, by rw [h6]; exact h3⟩
  have ver : ∀ v ∈ L, (c : ℤ) ∣ v.2 := by
    intro v hv
    have h3 : (v.1 - v.2 / c * p, v.2 % c) ∈ L := by
      have := L.sub_mem hv (L.zsmul_mem hpL (v.2 / c))
      convert this using 1
      ext
      · simp
      · simp only [Prod.smul_mk, smul_eq_mul, Prod.snd_sub]; rw [Int.emod_def]; ring
    by_contra hcon
    have h4 : 0 < v.2 % c := lt_of_le_of_ne (Int.emod_nonneg _ hc'.ne')
      fun e => hcon (Int.dvd_of_emod_eq_zero e.symm)
    have h5 := Int.emod_lt_of_pos v.2 hc'
    have h6 : ((v.2 % c).toNat : ℤ) = v.2 % c := Int.toNat_of_nonneg h4.le
    exact Nat.find_min ex2 (m := (v.2 % c).toNat) (by omega) ⟨by omega, _, by rw [h6]; exact h3⟩
  have hb0 : ((p % a).toNat : ℤ) = p % a := Int.toNat_of_nonneg (Int.emod_nonneg _ ha'.ne')
  have hb1 := Int.emod_lt_of_pos p ha'
  have hbL : (((p % a).toNat : ℤ), (c : ℤ)) ∈ L := by
    have := L.sub_mem hpL (L.zsmul_mem haL (p / a))
    convert this using 1
    ext
    · simp only [Prod.smul_mk, smul_eq_mul, Prod.fst_sub]; rw [hb0, Int.emod_def]; ring
    · simp
  refine ⟨a, (p % a).toNat, c, ⟨ha, by omega, hc⟩, ?_⟩
  ext v
  rw [mem_latH]
  constructor
  · intro hv
    obtain ⟨t, ht⟩ := ver v hv
    have h3 : (v.1 - (p % a).toNat * t, (0 : ℤ)) ∈ L := by
      have := L.sub_mem hv (L.zsmul_mem hbL t)
      convert this using 1
      ext
      · simp only [Prod.smul_mk, smul_eq_mul, Prod.fst_sub]; ring
      · simp only [Prod.smul_mk, smul_eq_mul, Prod.snd_sub]; rw [ht]; ring
    obtain ⟨s, hs⟩ := hor _ h3
    exact ⟨s, t, Prod.ext (by linear_combination hs) ht⟩
  · rintro ⟨s, t, rfl⟩
    have := L.add_mem (L.zsmul_mem haL s) (L.zsmul_mem hbL t)
    convert this using 1
    ext <;> simp <;> ring

/-! ## The map on surfaces -/

section Maps

variable {a b c : ℕ} (H : Herm a b c)

lemma Conj.trans {ι ι' ι'' : Type} {r u : Perm ι} {r' u' : Perm ι'} {r'' u'' : Perm ι''}
    {e : ι ≃ ι'} {e' : ι' ≃ ι''} (h : Conj r u r' u' e) (h' : Conj r' u' r'' u'' e') :
    Conj r u r'' u'' (e.trans e') :=
  ⟨fun j => by rw [Equiv.trans_apply, Equiv.trans_apply, h.1, h'.1],
    fun j => by rw [Equiv.trans_apply, Equiv.trans_apply, h.2, h'.2]⟩

lemma mk_eq_ofPair {ι : Type} [Fintype ι] {r u : Perm ι} (h : IsH2 r u) {A : Raw} {e : ι ≃ Fin A.n}
    (hc : Conj r u A.r A.u e) : ofPair h = Quotient.mk setoid A :=
  Quotient.sound ⟨_, (conj_equivFin r u).symm.trans hc⟩

lemma ofPair_eq {ι ι' : Type} [Fintype ι] [Fintype ι'] {r u : Perm ι} {r' u' : Perm ι'}
    (h : IsH2 r u) (h' : IsH2 r' u') {e : ι ≃ ι'} (hc : Conj r u r' u' e) :
    ofPair h = ofPair h' := mk_eq_ofPair h (hc.trans (conj_equivFin r' u'))

/-- renumbering the cells -/
def mapH {ι ι' : Type} (e : ι ≃ ι') : HSq ι a c ≃ HSq ι' a c where
  toFun q := ⟨(e q.1.1, q.1.2), q.2⟩
  invFun q := ⟨(e.symm q.1.1, q.1.2), q.2⟩
  left_inv q := by simp
  right_inv q := by simp

lemma mapH_sq {ι ι' : Type} (e : ι ≃ ι') (j : ι) {x y : ℕ} (hx : x < a) (hy : y < c) :
    mapH e (sq j hx hy) = sq (e j) hx hy := rfl

lemma Conj.enl {ι ι' : Type} {r u : Perm ι} {r' u' : Perm ι'} {e : ι ≃ ι'}
    (hc : Conj r u r' u' e) : Conj (rH H r) (uH H r u) (rH H r') (uH H r' u') (mapH e) := by
  constructor
  · intro q
    obtain ⟨j, x, y, hx, hy, rfl⟩ := exists_sq q
    by_cases h : x + 1 < a
    · rw [rH_lt H r j h hy, mapH_sq, mapH_sq, rH_lt H r' _ h hy]
    · rw [rH_eq H r j hx (by omega) hy, mapH_sq, mapH_sq, rH_eq H r' _ hx (by omega) hy, hc.1]
  · intro q
    obtain ⟨j, x, y, hx, hy, rfl⟩ := exists_sq q
    by_cases h : y + 1 < c
    · rw [uH_lt H r u j hx h, mapH_sq, mapH_sq, uH_lt H r' u' _ hx h]
    · by_cases h2 : b ≤ x
      · rw [uH_ge H r u j hx hy (by omega) h2, mapH_sq, mapH_sq,
          uH_ge H r' u' _ hx hy (by omega) h2, hc.2]
      · rw [uH_lt_b H r u j hx hy (by omega) (by omega), mapH_sq, mapH_sq,
          uH_lt_b H r' u' _ hx hy (by omega) (by omega), hc.2, hc.r_inv]

/-- (D) **the surface with the period lattice enlarged by the matrix** -/
noncomputable def enl : Surf → Surf :=
  Quotient.lift (fun A : Raw => @ofPair _ (fintypeH (a := a) (c := c)) _ _
    ((isH2_H H A.r A.u).2 A.isH2)) fun _ _ ⟨_, h⟩ =>
      @ofPair_eq _ _ (fintypeH (a := a) (c := c)) (fintypeH (a := a) (c := c)) _ _ _ _ _ _ _
        (h.enl H)

lemma enl_ofPair {ι : Type} [Fintype ι] {r u : Perm ι} (h : IsH2 r u) :
    enl H (ofPair h) = @ofPair _ (fintypeH (a := a) (c := c)) _ _ ((isH2_H H r u).2 h) :=
  (@ofPair_eq _ _ (fintypeH (a := a) (c := c)) (fintypeH (a := a) (c := c)) _ _ _ _
    ((isH2_H H r u).2 h) ((isH2_H H _ _).2 ((conj_equivFin r u).isH2 h)) _
    ((conj_equivFin r u).enl H)).symm

lemma size_enl (Y : Surf) : size (enl H Y) = size Y * (a * c) := by
  induction Y using Quotient.inductionOn with
  | h A =>
    let _ : Fintype (HSq (Fin A.n) a c) := fintypeH
    refine (size_ofPair ((isH2_H H A.r A.u).2 A.isH2)).trans ((card_H (ι := Fin A.n)).trans ?_)
    rw [Fintype.card_fin]; rfl

lemma sS_ofPair {ι : Type} [Fintype ι] {r u : Perm ι} (h : IsH2 r u) :
    sS (ofPair h) = sumS r u := (conj_equivFin r u).sumS_eq

lemma sP_ofPair {ι : Type} [Fintype ι] {r u : Perm ι} (h : IsH2 r u) :
    sP (ofPair h) = sumP r u := (conj_equivFin r u).sumP_eq

lemma sS_enl (Y : Surf) : sS (enl H Y) = ((a : ℝ)⁻¹) ^ 2 * sS Y := by
  induction Y using Quotient.inductionOn with
  | h A =>
    let _ : Fintype (HSq (Fin A.n) a c) := fintypeH
    exact (sS_ofPair ((isH2_H H A.r A.u).2 A.isH2)).trans (sumS_H H A.r A.u)

lemma sP_enl (Y : Surf) : sP (enl H Y) = ((a : ℝ)⁻¹) ^ 2 * sP Y := by
  induction Y using Quotient.inductionOn with
  | h A =>
    let _ : Fintype (HSq (Fin A.n) a c) := fintypeH
    exact (sP_ofPair ((isH2_H H A.r A.u).2 A.isH2)).trans (sumP_H H A.r A.u)

/-- the period lattice of a surface -/
def Lat : Surf → AddSubgroup (ℤ × ℤ) :=
  Quotient.lift (fun A => lattice A.r A.u) fun _ _ ⟨_, h⟩ => h.lattice_eq

lemma lat_ofPair {ι : Type} [Fintype ι] {r u : Perm ι} (h : IsH2 r u) :
    Lat (ofPair h) = lattice r u := (conj_equivFin r u).lattice_eq.symm

lemma prim_iff (Y : Surf) : Prim Y ↔ Lat Y = ⊤ := Quotient.inductionOn Y fun _ => Iff.rfl

lemma lat_enl (Y : Surf) : Lat (enl H Y) = (Lat Y).map (matHom a b c) := by
  induction Y using Quotient.inductionOn with
  | h A =>
    let _ : Fintype (HSq (Fin A.n) a c) := fintypeH
    exact (lat_ofPair ((isH2_H H A.r A.u).2 A.isH2)).trans (lattice_H H A.r A.u)

/-- a surface in `H(2)` has a square at the zero -/
lemma IsH2.exists_sing {ι : Type} {r u : Perm ι} (h : IsH2 r u) : ∃ o, Sing r u o := by
  have h1 : {j | Sing r u j}.Nonempty := Set.nonempty_of_ncard_ne_zero (by rw [h.2]; norm_num)
  exact h1

/-- a renumbering of enlarged surfaces preserves the corners of the period lattice -/
lemma conj_corner {ι ι' : Type} {r u : Perm ι} {r' u' : Perm ι'} (h : IsH2 r u)
    {e : HSq ι a c ≃ HSq ι' a c} (hc : Conj (rH H r) (uH H r u) (rH H r') (uH H r' u') e) (j : ι) :
    e (sq j H.ha H.hc) = sq (e (sq j H.ha H.hc)).1.1 H.ha H.hc := by
  obtain ⟨o, ho⟩ := h.exists_sing
  have h1 : Sing (rH H r') (uH H r' u') (e (sq o H.ha H.hc)) :=
    (hc.sing _).2 ((sing_H H r u o _ _).2 ⟨rfl, rfl, ho⟩)
  obtain ⟨o', x, y, hx, hy, e1⟩ := exists_sq (e (sq o H.ha H.hc))
  rw [e1] at h1
  obtain ⟨rfl, rfl, -⟩ := (sing_H H r' u' o' _ _).1 h1
  obtain ⟨v, hv⟩ := h.1 o j
  have h2 := hc.walk (walk_H H r u hv)
  rw [e1] at h2
  obtain ⟨v', -, e2⟩ := walk_H' H r' u' h2
  obtain ⟨j', x', y', hx', hy', e3⟩ := exists_sq (e (sq j H.ha H.hc))
  rw [e3] at e2 ⊢
  simp only [sq] at e2
  have h3 : ((x' : ℤ), (y' : ℤ)) ∈ latH a b c := by
    refine ⟨v - v', trivial, ?_⟩
    rw [map_sub, sub_eq_iff_eq_add]
    exact e2
  obtain ⟨h4, h5⟩ := eq_zero_of_mem_latH H (by rw [abs_of_nonneg] <;> omega)
    (by rw [abs_of_nonneg] <;> omega) h3
  exact sq_congr rfl (by omega) (by omega)

/-- **the enlargement is injective** -/
theorem enl_injective : Injective (enl H) := by
  intro Y₁ Y₂
  induction Y₁ using Quotient.inductionOn with
  | h A =>
  induction Y₂ using Quotient.inductionOn with
  | h B =>
  intro he
  let _ : Fintype (HSq (Fin A.n) a c) := fintypeH
  let _ : Fintype (HSq (Fin B.n) a c) := fintypeH
  obtain ⟨e₀, h₀⟩ := Quotient.exact he
  -- the renumbering of the enlarged surfaces
  have hc := ((conj_equivFin (rH H A.r) (uH H A.r A.u)).trans h₀).trans
    (conj_equivFin (rH H B.r) (uH H B.r B.u)).symm
  set e := ((Fintype.equivFin (HSq (Fin A.n) a c)).trans e₀).trans
    (Fintype.equivFin (HSq (Fin B.n) a c)).symm
  have k1 := conj_corner H A.isH2 hc
  have k2 := conj_corner H B.isH2 hc.symm
  let φ : Fin A.n ≃ Fin B.n :=
    { toFun := fun j => (e (sq j H.ha H.hc)).1.1
      invFun := fun j => (e.symm (sq j H.ha H.hc)).1.1
      left_inv := fun j => by
        have := k1 j
        simp only
        rw [← this, e.symm_apply_apply]; rfl
      right_inv := fun j => by
        have := k2 j
        simp only
        rw [← this, e.apply_symm_apply]; rfl }
  have hφ : ∀ j, e (sq j H.ha H.hc) = sq (φ j) H.ha H.hc := k1
  refine Quotient.sound ⟨φ, fun j => ?_, fun j => ?_⟩
  · have := hc.r_pow a (sq j H.ha H.hc)
    rw [rH_pow_a, hφ, hφ, rH_pow_a] at this
    exact (sq_inj.1 this).1
  · have hc' : Conj (uH H A.r A.u) (rH H A.r) (uH H B.r B.u) (rH H B.r) e := ⟨hc.2, hc.1⟩
    have := hc'.r_pow c ((rH H A.r ^ b) (sq j H.ha H.hc))
    rw [uH_pow_c, hc.r_pow, hφ, hφ, uH_pow_c] at this
    exact (sq_inj.1 this).1

end Maps

end Sq
end RationalBilliards
