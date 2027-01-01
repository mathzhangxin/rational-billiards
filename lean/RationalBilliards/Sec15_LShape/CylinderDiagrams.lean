/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec15_LShape.TwoCylinders
import RationalBilliards.Sec15_LShape.DiagramsAndOrbits

/-!
# Section 15.2: the cylinder diagrams of the constructed square-tiled surfaces

`Sq.diagrams`: "By the diagrams in [LR06, Sections 2–3], each ordered positive triple of sum
`w ∣ n` has twist weight `w/3`, including equal parts. … Two cylinders have widths `u < v` and
heights `r, s` with `ur + vs = n`, and `uv` twists" (proof of Lemma 15.6), proved for the surfaces
given by pairs of permutations.
-/

open Set Function Equiv

namespace RationalBilliards
namespace Sq

/-! ## Surfaces of finite sets of squares -/

/-- the surface of a pair of permutations of a finite set -/
noncomputable def ofFin {ι : Type} [Finite ι] {r u : Perm ι} (h : IsH2 r u) : Surf :=
  @ofPair ι (Fintype.ofFinite ι) r u h

lemma size_ofFin {ι : Type} [Finite ι] {r u : Perm ι} (h : IsH2 r u) :
    size (ofFin h) = Nat.card ι := by
  letI := Fintype.ofFinite ι
  rw [Nat.card_eq_fintype_card]; exact size_ofPair h

lemma ofFin_eq_iff {ι ι' : Type} [Finite ι] [Finite ι'] {r u : Perm ι} {r' u' : Perm ι'}
    (h : IsH2 r u) (h' : IsH2 r' u') : ofFin h = ofFin h' ↔ ∃ e, Conj r u r' u' e := by
  letI := Fintype.ofFinite ι
  letI := Fintype.ofFinite ι'
  constructor
  · intro e
    obtain ⟨f, hf⟩ := Quotient.exact e
    exact ⟨_, ((conj_equivFin r u).trans hf).trans (conj_equivFin r' u').symm⟩
  · rintro ⟨e, he⟩; exact ofPair_eq h h' he

lemma mk_eq_ofFin {ι : Type} [Finite ι] {r u : Perm ι} (h : IsH2 r u) {A : Raw} {e : ι ≃ Fin A.n}
    (he : Conj r u A.r A.u e) : ofFin h = Quotient.mk setoid A :=
  @mk_eq_ofPair ι (Fintype.ofFinite ι) r u h A e he

/-! ## The two families -/

section Families

variable {a b c t h p w t₁ t₂ h₁ h₂ n : ℕ}

/-- the one-cylinder surface with the loops `a`, `b`, `c`, the twist `t` and the height `h` -/
noncomputable def S1 (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (ht : t < a + b + c) (hh : 0 < h)
    : Surf :=
  ofFin (isH2_1 ha hb hc ht hh)

/-- the two-cylinder surface -/
noncomputable def S2 (hp : 0 < p) (hw : p < w) (ht₁ : t₁ < p) (ht₂ : t₂ < w) (hh₁ : 0 < h₁)
    (hh₂ : 0 < h₂) : Surf := ofFin (isH2_2 hp hw ht₁ ht₂ hh₁ hh₂)

lemma size_S1 (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (ht : t < a + b + c) (hh : 0 < h) :
    size (S1 ha hb hc ht hh) = (a + b + c) * h := by
  letI := Fintype.ofFinite (Sq1 a b c h)
  rw [S1, size_ofFin, Nat.card_eq_fintype_card, card_S]
  simp

lemma size_S2 (hp : 0 < p) (hw : p < w) (ht₁ : t₁ < p) (ht₂ : t₂ < w) (hh₁ : 0 < h₁)
    (hh₂ : 0 < h₂) : size (S2 hp hw ht₁ ht₂ hh₁ hh₂) = p * h₁ + w * h₂ := by
  letI := Fintype.ofFinite (Sq2 p w h₁ h₂)
  rw [S2, size_ofFin, Nat.card_eq_fintype_card, card_S, Fin.sum_univ_add]
  unfold ht2
  simp

open Classical in
/-- the family of the one-cylinder surfaces, indexed as in `STDiagrams` -/
noncomputable def one (n : ℕ) (x : (ℕ × ℕ × ℕ) × ℕ) : Surf :=
  if H : 0 < x.1.1 ∧ 0 < x.1.2.1 ∧ 0 < x.1.2.2 ∧ x.2 < x.1.1 + x.1.2.1 + x.1.2.2 ∧
      0 < n / (x.1.1 + x.1.2.1 + x.1.2.2)
  then S1 H.1 H.2.1 H.2.2.1 H.2.2.2.1 H.2.2.2.2 else surfL valid_two

open Classical in
/-- the family of the two-cylinder surfaces, indexed as in `STDiagrams` -/
noncomputable def two (_ : ℕ) (x : (ℕ × ℕ × ℕ × ℕ) × (ℕ × ℕ)) : Surf :=
  if H : 0 < x.1.1 ∧ x.1.1 < x.1.2.1 ∧ x.2.1 < x.1.1 ∧ x.2.2 < x.1.2.1 ∧ 0 < x.1.2.2.1 ∧
      0 < x.1.2.2.2
  then S2 H.1 H.2.1 H.2.2.1 H.2.2.2.1 H.2.2.2.2.1 H.2.2.2.2.2 else surfL valid_two

lemma one_eq (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (ht : t < a + b + c) (hh : 0 < h)
    (hn : n = (a + b + c) * h) : one n ((a, b, c), t) = S1 ha hb hc ht hh := by
  have h1 : n / (a + b + c) = h := by rw [hn, Nat.mul_div_cancel_left _ (by omega)]
  subst h1
  exact dite_eq_left ⟨ha, hb, hc, ht, hh⟩

lemma two_eq (hp : 0 < p) (hw : p < w) (ht₁ : t₁ < p) (ht₂ : t₂ < w) (hh₁ : 0 < h₁)
    (hh₂ : 0 < h₂) : two n ((p, w, h₁, h₂), (t₁, t₂)) = S2 hp hw ht₁ ht₂ hh₁ hh₂ :=
  dite_eq_left ⟨hp, hw, ht₁, ht₂, hh₁, hh₂⟩

lemma mem_one (hn : 0 < n) {x : (ℕ × ℕ × ℕ) × ℕ} : x ∈ STCount.oneData n ↔
    ∃ a b c t h, 0 < a ∧ 0 < b ∧ 0 < c ∧ t < a + b + c ∧ 0 < h ∧ n = (a + b + c) * h ∧
      x = ((a, b, c), t) := by
  obtain ⟨⟨a, b, c⟩, t⟩ := x
  simp only [STCount.oneData, STCount.tri, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc,
    Finset.mem_range]
  constructor
  · rintro ⟨⟨⟨⟨h1, h2, h3⟩, h4, h5⟩, h6⟩, h7⟩
    refine ⟨a, b, c, t, h4, by omega, by omega, by omega, h7, ?_, h5, rfl⟩
    exact Nat.pos_of_ne_zero fun h => by rw [h, mul_zero] at h5; omega
  · rintro ⟨a, b, c, t, h, ha, hb, hc, ht, hh, rfl, e⟩
    obtain ⟨e1, rfl⟩ := Prod.mk.inj e
    obtain ⟨rfl, e2⟩ := Prod.mk.inj e1
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj e2
    refine ⟨⟨⟨⟨⟨ha, ?_⟩, ⟨hb, ?_⟩, hc, ?_⟩, Dvd.intro _ rfl⟩, ?_⟩, ht⟩ <;>
      exact le_trans (by omega) (Nat.le_mul_of_pos_right _ hh)

lemma mem_two {x : (ℕ × ℕ × ℕ × ℕ) × (ℕ × ℕ)} : x ∈ STCount.twoData n ↔
    ∃ p w h₁ h₂ t₁ t₂, 0 < p ∧ p < w ∧ t₁ < p ∧ t₂ < w ∧ 0 < h₁ ∧ 0 < h₂ ∧
      n = p * h₁ + w * h₂ ∧ x = ((p, w, h₁, h₂), (t₁, t₂)) := by
  obtain ⟨⟨p, w, h₁, h₂⟩, t₁, t₂⟩ := x
  simp only [STCount.twoData, STCount.mem_quad, Finset.mem_filter, Finset.mem_product,
    Finset.mem_range]
  constructor
  · rintro ⟨⟨⟨⟨h1, h2, h3, h4, h5⟩, h6⟩, h7, h8⟩, h9, h10⟩
    exact ⟨p, w, h₁, h₂, t₁, t₂, h1, h6, h9, h10, h3, h4, h5.symm, rfl⟩
  · rintro ⟨p, w, h₁, h₂, t₁, t₂, hp, hw, ht₁, ht₂, hh₁, hh₂, rfl, e⟩
    simp only [Prod.mk.injEq] at e
    obtain ⟨⟨rfl, rfl, rfl, rfl⟩, rfl, rfl⟩ := e
    exact ⟨⟨⟨⟨hp, hp.trans hw, hh₁, hh₂, rfl⟩, hw⟩,
      (ht₁.trans_le (Nat.le_mul_of_pos_right _ hh₁)).trans_le (Nat.le_add_right _ _),
      (ht₂.trans_le (Nat.le_mul_of_pos_right _ hh₂)).trans_le (Nat.le_add_left _ _)⟩, ht₁, ht₂⟩

/-- **every surface is in one of the two families** -/
lemma exists_data (Y : Surf) :
    (∃ a b c t h, ∃ (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (ht : t < a + b + c) (hh : 0 < h),
      Y = S1 ha hb hc ht hh) ∨
    ∃ p w t₁ t₂ h₁ h₂, ∃ (hp : 0 < p) (hw : p < w) (ht₁ : t₁ < p) (ht₂ : t₂ < w) (hh₁ : 0 < h₁)
      (hh₂ : 0 < h₂), Y = S2 hp hw ht₁ ht₂ hh₁ hh₂ := by
  induction Y using Quotient.inductionOn with
  | h A =>
    by_cases h1 : OneCyl A.r A.u
    · left
      obtain ⟨o, ho⟩ := A.isH2.exists_sing
      obtain ⟨a, b, c, t, h, H⟩ := exists_is1 A.isH2 h1 ho
      have hh : 0 < h := by have := (ret_spec H.so.low).1; rwa [H.hh] at this
      obtain ⟨e, he⟩ := H.conj A.isH2 hh
      exact ⟨a, b, c, t, h, H.ha, H.hb, H.hc, H.ht, hh, (mk_eq_ofFin _ he).symm⟩
    · right
      obtain ⟨x, y, p, w, t₁, t₂, h₁, h₂, H⟩ := exists_is2 A.isH2 h1
      have hh₁ : 0 < h₁ := by have := (ret_spec H.sx.low).1; rwa [H.hx] at this
      have hh₂ : 0 < h₂ := by have := (ret_spec H.sy.low).1; rwa [H.hy] at this
      obtain ⟨e, he⟩ := H.conj A.isH2 hh₁ hh₂
      exact ⟨p, w, t₁, t₂, h₁, h₂, H.hp, H.hpw, H.ht₁, H.ht₂, hh₁, hh₂, (mk_eq_ofFin _ he).symm⟩

/-- the cyclic relabeling of the data -/
def rotD (x : (ℕ × ℕ × ℕ) × ℕ) : (ℕ × ℕ × ℕ) × ℕ :=
  ((x.1.2.1, x.1.2.2, x.1.1), if x.2 + x.1.2.2 < x.1.1 + x.1.2.1 + x.1.2.2 then x.2 + x.1.2.2
    else x.2 + x.1.2.2 - (x.1.1 + x.1.2.1 + x.1.2.2))

lemma rotD_mem (hn : 0 < n) {x : (ℕ × ℕ × ℕ) × ℕ} (hx : x ∈ STCount.oneData n) :
    rotD x ∈ STCount.oneData n := by
  obtain ⟨a, b, c, t, h, ha, hb, hc, ht, hh, rfl, rfl⟩ := (mem_one hn).1 hx
  exact (mem_one hn).2 ⟨b, c, a, _, h, hb, hc, ha, by dsimp only; split_ifs <;> omega, hh,
    by rw [show b + c + a = a + b + c by omega], rfl⟩

/-- **which data give the same one-cylinder surface** -/
lemma one_eq_iff (hn : 0 < n) {x y : (ℕ × ℕ × ℕ) × ℕ} (hx : x ∈ STCount.oneData n)
    (hy : y ∈ STCount.oneData n) :
    one n y = one n x ↔ y = x ∨ y = rotD x ∨ y = rotD (rotD x) := by
  have dir : ∀ {x y : (ℕ × ℕ × ℕ) × ℕ}, x ∈ STCount.oneData n → y ∈ STCount.oneData n →
      one n y = one n x → y = x ∨ y = rotD x ∨ y = rotD (rotD x) := by
    intro x y hx hy e
    obtain ⟨a, b, c, t, h, ha, hb, hc, ht, hh, hn1, rfl⟩ := (mem_one hn).1 hx
    obtain ⟨a', b', c', t', h', ha', hb', hc', ht', hh', hn2, rfl⟩ := (mem_one hn).1 hy
    rw [one_eq ha hb hc ht hh hn1, one_eq ha' hb' hc' ht' hh' hn2] at e
    obtain ⟨f, hf⟩ := (ofFin_eq_iff _ _).1 e
    have h2 := isH2_1 ha hb hc ht hh
    have M := is1_model ha hb hc ht hh
    have M' := (is1_model ha' hb' hc' ht' hh').map hf
    have M1 := M.rot h2
    have M2 := M1.rot h2
    rcases (M.sing_iff h2 _).1 M'.so with e | e | e
    · rw [e] at M'
      obtain ⟨rfl, rfl, rfl, rfl, -⟩ := M'.unique M
      exact Or.inl rfl
    · rw [e] at M'
      obtain ⟨rfl, rfl, rfl, rfl, -⟩ := M'.unique M1
      exact Or.inr (Or.inl rfl)
    · rw [e] at M'
      rw [pw, Nat.add_comm b a] at M2
      obtain ⟨rfl, rfl, rfl, rfl, -⟩ := M'.unique M2
      exact Or.inr (Or.inr rfl)
  have inv : ∀ {x : (ℕ × ℕ × ℕ) × ℕ}, x ∈ STCount.oneData n → one n (rotD x) = one n x := by
    intro x hx
    obtain ⟨a, b, c, t, h, ha, hb, hc, ht, hh, hn1, rfl⟩ := (mem_one hn).1 hx
    have h2 := isH2_1 ha hb hc ht hh
    have M1 := (is1_model ha hb hc ht hh).rot h2
    obtain ⟨e, he⟩ := M1.conj h2 hh
    unfold rotD
    rw [one_eq ha hb hc ht hh hn1,
      one_eq hb hc ha M1.ht hh (by rw [hn1, show b + c + a = a + b + c by omega])]
    exact (ofFin_eq_iff _ _).2 ⟨e, he⟩
  refine ⟨dir hx hy, ?_⟩
  rintro (rfl | rfl | rfl)
  · rfl
  · exact inv hx
  · rw [inv (rotD_mem hn hx), inv hx]

lemma rotD_ne (hn : 0 < n) {x : (ℕ × ℕ × ℕ) × ℕ} (hx : x ∈ STCount.oneData n) :
    x ≠ rotD x ∧ x ≠ rotD (rotD x) ∧ rotD x ≠ rotD (rotD x) := by
  obtain ⟨a, b, c, t, h, ha, hb, hc, ht, hh, rfl, rfl⟩ := (mem_one hn).1 hx
  unfold rotD
  simp only [Ne, Prod.mk.injEq, not_and]
  refine ⟨?_, ?_, ?_⟩ <;> (rintro ⟨h1, h2, h3⟩; split_ifs <;> omega)

/-- **"Two cylinders … and `uv` twists"**: the data of a two-cylinder surface are unique -/
lemma two_injOn (n : ℕ) : Set.InjOn (two n) (STCount.twoData n) := by
  intro x hx y hy e
  obtain ⟨p, w, h₁, h₂, t₁, t₂, hp, hw, ht₁, ht₂, hh₁, hh₂, -, rfl⟩ := mem_two.1 hx
  obtain ⟨p', w', h₁', h₂', t₁', t₂', hp', hw', ht₁', ht₂', hh₁', hh₂', -, rfl⟩ := mem_two.1 hy
  rw [two_eq hp hw ht₁ ht₂ hh₁ hh₂, two_eq hp' hw' ht₁' ht₂' hh₁' hh₂'] at e
  obtain ⟨f, hf⟩ := (ofFin_eq_iff _ _).1 e
  obtain ⟨a, b, M⟩ := is2_model hp hw ht₁ ht₂ hh₁ hh₂
  obtain ⟨a', b', M'⟩ := is2_model hp' hw' ht₁' ht₂' hh₁' hh₂'
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ :=
    (M.map hf).unique (isH2_2 hp' hw' ht₁' ht₂' hh₁' hh₂') M'
  rfl

open Classical in
lemma sqs_eq (hn : 0 < n) :
    sqs n = (STCount.oneData n).image (one n) ∪ (STCount.twoData n).image (two n) := by
  ext Y
  rw [mem_sqs, Finset.mem_union, Finset.mem_image, Finset.mem_image]
  constructor
  · rintro hY
    rcases exists_data Y with ⟨a, b, c, t, h, ha, hb, hc, ht, hh, rfl⟩ |
      ⟨p, w, t₁, t₂, h₁, h₂, hp, hw, ht₁, ht₂, hh₁, hh₂, rfl⟩
    · rw [size_S1] at hY
      exact Or.inl ⟨((a, b, c), t), (mem_one hn).2 ⟨a, b, c, t, h, ha, hb, hc, ht, hh, hY.symm,
          rfl⟩,
        one_eq ha hb hc ht hh hY.symm⟩
    · rw [size_S2] at hY
      exact Or.inr ⟨((p, w, h₁, h₂), (t₁, t₂)), mem_two.2
        ⟨p, w, h₁, h₂, t₁, t₂, hp, hw, ht₁, ht₂, hh₁, hh₂, hY.symm, rfl⟩,
        two_eq hp hw ht₁ ht₂ hh₁ hh₂⟩
  · rintro (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩)
    · obtain ⟨a, b, c, t, h, ha, hb, hc, ht, hh, e, rfl⟩ := (mem_one hn).1 hx
      rw [one_eq ha hb hc ht hh e, size_S1, e]
    · obtain ⟨p, w, h₁, h₂, t₁, t₂, hp, hw, ht₁, ht₂, hh₁, hh₂, e, rfl⟩ := mem_two.1 hx
      rw [two_eq hp hw ht₁ ht₂ hh₁ hh₂, size_S2, e]

open Classical in
lemma families_disjoint (hn : 0 < n) :
    Disjoint ((STCount.oneData n).image (one n)) ((STCount.twoData n).image (two n)) := by
  rw [Finset.disjoint_left]
  intro Y hY hY'
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hY
  obtain ⟨y, hy, e⟩ := Finset.mem_image.1 hY'
  obtain ⟨a, b, c, t, h, ha, hb, hc, ht, hh, e1, rfl⟩ := (mem_one hn).1 hx
  obtain ⟨p, w, h₁, h₂, t₁, t₂, hp, hw, ht₁, ht₂, hh₁, hh₂, -, rfl⟩ := mem_two.1 hy
  rw [one_eq ha hb hc ht hh e1, two_eq hp hw ht₁ ht₂ hh₁ hh₂] at e
  obtain ⟨f, hf⟩ := (ofFin_eq_iff _ _).1 e
  obtain ⟨_, _, M⟩ := is2_model hp hw ht₁ ht₂ hh₁ hh₂
  exact M.not_oneCyl (hf.oneCyl.1 ((is1_model ha hb hc ht hh).oneCyl (isH2_1 ha hb hc ht hh)))

open Classical in
lemma one_fiber (hn : 0 < n) {x : (ℕ × ℕ × ℕ) × ℕ} (hx : x ∈ STCount.oneData n) :
    ((STCount.oneData n).filter fun y => one n y = one n x).card = 3 := by
  have h1 : (STCount.oneData n).filter (fun y => one n y = one n x) =
      {x, rotD x, rotD (rotD x)} := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hy, e⟩; exact (one_eq_iff hn hx hy).1 e
    · intro h
      have hy : y ∈ STCount.oneData n := by
        rcases h with rfl | rfl | rfl
        · exact hx
        · exact rotD_mem hn hx
        · exact rotD_mem hn (rotD_mem hn hx)
      exact ⟨hy, (one_eq_iff hn hx hy).2 h⟩
  obtain ⟨n1, n2, n3⟩ := rotD_ne hn hx
  rw [h1, Finset.card_eq_three]
  exact ⟨_, _, _, n1, n2, n3, rfl⟩

lemma sums_one (hn : 0 < n) {x : (ℕ × ℕ × ℕ) × ℕ} (hx : x ∈ STCount.oneData n) :
    sS (one n x) = ((x.1.1 + x.1.2.1 + x.1.2.2 : ℕ) : ℝ)⁻¹ ^ 2 ∧
    sP (one n x) = ((x.1.1 + x.1.2.1 : ℕ) : ℝ)⁻¹ ^ 2 + ((x.1.2.1 + x.1.2.2 : ℕ) : ℝ)⁻¹ ^ 2 +
      ((x.1.2.2 + x.1.1 : ℕ) : ℝ)⁻¹ ^ 2 := by
  obtain ⟨a, b, c, t, h, ha, hb, hc, ht, hh, e1, rfl⟩ := (mem_one hn).1 hx
  rw [one_eq ha hb hc ht hh e1]
  letI := Fintype.ofFinite (Sq1 a b c h)
  have h2 := isH2_1 ha hb hc ht hh
  have M := is1_model ha hb hc ht hh
  exact ⟨(sS_ofPair h2).trans (M.sumS h2), (sP_ofPair h2).trans (M.sumP h2)⟩

lemma sums_two {x : (ℕ × ℕ × ℕ × ℕ) × (ℕ × ℕ)} (hx : x ∈ STCount.twoData n) :
    sS (two n x) = (x.1.1 : ℝ)⁻¹ ^ 2 + (x.1.2.1 : ℝ)⁻¹ ^ 2 ∧ sP (two n x) = 0 := by
  obtain ⟨p, w, h₁, h₂, t₁, t₂, hp, hw, ht₁, ht₂, hh₁, hh₂, -, rfl⟩ := mem_two.1 hx
  rw [two_eq hp hw ht₁ ht₂ hh₁ hh₂]
  letI := Fintype.ofFinite (Sq2 p w h₁ h₂)
  have h2 := isH2_2 hp hw ht₁ ht₂ hh₁ hh₂
  obtain ⟨_, _, M⟩ := is2_model hp hw ht₁ ht₂ hh₁ hh₂
  exact ⟨(sS_ofPair h2).trans (M.sumS h2), (sP_ofPair h2).trans M.sumP⟩

end Families

/-- **the cylinder diagrams of the constructed square-tiled surfaces**: the input (G) `G` of
Section 15, proved -/
noncomputable def diagrams : STDiagrams data where
  one := one
  two := two
  surfs_eq _ hn := sqs_eq hn
  disj _ hn := families_disjoint hn
  one_fiber _ hn _ hx := one_fiber hn hx
  two_inj n _ := two_injOn n
  S_one _ hn _ hx := (sums_one hn hx).1
  P_one _ hn _ hx := (sums_one hn hx).2
  S_two _ _ _ hx := (sums_two hx).1
  P_two _ _ _ hx := (sums_two hx).2

end Sq
end RationalBilliards
