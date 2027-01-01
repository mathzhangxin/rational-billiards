/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec15_LShape.CylinderDiagrams

/-!
# Section 15.4: "one or three integral Weierstrass points"

`Sq.mcMullenWP`: for an odd number of squares a surface has one or three integral Weierstrass
points, the zero included (tex 5967–5969). The half-turn of a surface with one or two cylinders is
written down (`G1`, `G2`) and its fixed corners are counted. That this number distinguishes the two
orbits is `Sq.mcMullenDistinct`.
-/

open Set Function Equiv

namespace RationalBilliards
namespace Sq

/-! ## Uniqueness of the half-turn -/

section Uniq

variable {ι : Type} [Finite ι] {r u : Perm ι}

/-- a translation automorphism fixes a square -/
lemma auto_fix (h2 : IsH2 r u) {e : ι ≃ ι} (he : Conj r u r u e) : ∃ o, e o = o := by
  by_cases h1 : OneCyl r u
  · obtain ⟨o, ho⟩ := h2.exists_sing
    obtain ⟨a, b, c, t, h, H⟩ := exists_is1 h2 h1 ho
    have H1 := H.rot h2
    have H2 := H1.rot h2
    have H' := H.map he
    have hc := H.hc; have ht := H.ht
    refine ⟨o, ?_⟩
    rcases (H.sing_iff h2 _).1 H'.so with e1 | e1 | e1
    · exact e1
    · rw [e1] at H'
      obtain ⟨h3, h4, h5, h6, -⟩ := H'.unique H1
      exfalso; split_ifs at h6 <;> omega
    · rw [e1] at H'
      rw [pw, Nat.add_comm b a] at H2
      obtain ⟨h3, h4, h5, h6, -⟩ := H'.unique H2
      exfalso; split_ifs at h6 <;> omega
  · obtain ⟨x, y, p, w, t₁, t₂, h₁, h₂, H⟩ := exists_is2 h2 h1
    have hpw := H.hpw
    have H' := H.map he
    refine ⟨x, ?_⟩
    have h3 := H'.px
    rcases (H.sing_iff h2 _).1 H'.sx with e1 | e1 | e1
    · exact e1
    · rw [e1, H.py] at h3; omega
    · rw [e1, period_rpow_eq, H.py] at h3; omega

/-- **a surface in `H(2)` has at most one half-turn** -/
lemma half_eq (h2 : IsH2 r u) {σ τ : Perm ι} (hσ : IsHalf r u σ) (hτ : IsHalf r u τ) : σ = τ := by
  have h1 : ∀ z, τ⁻¹ (r⁻¹ z) = r (τ⁻¹ z) := fun z => by
    rw [Perm.inv_eq_iff_eq, hτ.1, ai]
  have h3 : ∀ z, τ⁻¹ (u⁻¹ z) = u (τ⁻¹ z) := fun z => by
    rw [Perm.inv_eq_iff_eq, hτ.2, ai]
  have he : Conj r u r u (σ.trans τ⁻¹) := ⟨fun j => by
    change τ⁻¹ (σ (r j)) = r (τ⁻¹ (σ j)); rw [hσ.1, h1], fun j => by
    change τ⁻¹ (σ (u j)) = u (τ⁻¹ (σ j)); rw [hσ.2, h3]⟩
  obtain ⟨o, ho⟩ := auto_fix h2 he
  refine IsHalf.eq_of_apply h2.1 hσ hτ (i := o) ?_
  exact Perm.inv_eq_iff_eq.1 ho

lemma numW_of_half (h2 : IsH2 r u) {σ : Perm ι} (hσ : IsHalf r u σ) :
    numW r u = 1 + {j | ¬ Sing r u j ∧ σ j = r⁻¹ (u⁻¹ j)}.ncard := by
  unfold numW fixedPts
  congr 2
  ext j
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨h, τ, hτ, h3⟩; exact ⟨h, by rwa [half_eq h2 hσ hτ]⟩
  · rintro ⟨h, h3⟩; exact ⟨h, σ, hσ, h3⟩

end Uniq

/-! ## The half-turn of a suspension -/

section Susp

variable {B : Type} (R T : Perm B) (ht : B → ℕ) (h0 : ∀ b, 0 < ht b) (hR : ∀ b, ht (R b) = ht b)
  (G : Perm B) (hG : ∀ b, ht (G b) = ht b)

include hG in
lemma htG_inv (b : B) : ht (G⁻¹ b) = ht b := by rw [← hG (G⁻¹ b), ai]

/-- the half-turn of the suspension -/
def gS : Perm (SSq ht) where
  toFun p := ⟨(G p.1.1, ht p.1.1 - 1 - p.1.2), by
    have := p.2; have := h0 p.1.1; dsimp only; rw [hG]; omega⟩
  invFun p := ⟨(G⁻¹ p.1.1, ht p.1.1 - 1 - p.1.2), by
    have := p.2; have := h0 p.1.1; dsimp only; rw [htG_inv ht G hG]; omega⟩
  left_inv p := by
    have := p.2
    refine Subtype.ext (Prod.ext (ia G _) ?_)
    dsimp only; rw [hG]; omega
  right_inv p := by
    have := p.2
    refine Subtype.ext (Prod.ext (ai G _) ?_)
    dsimp only; rw [htG_inv ht G hG]; omega

variable (hGR : ∀ b, G (R b) = R⁻¹ (G b)) (hGT : ∀ b, G (T b) = T⁻¹ (G b))

include hGR hGT in
lemma isHalf_S : IsHalf (rS R ht hR) (uS T ht h0) (gS ht h0 G hG) := by
  constructor
  · rintro ⟨⟨b, y⟩, hy⟩
    refine Subtype.ext (Prod.ext (hGR b) ?_)
    change ht (R b) - 1 - y = ht b - 1 - y
    rw [hR]
  · rintro ⟨⟨b, y⟩, hy⟩
    dsimp only at hy
    rw [Perm.eq_inv_iff_eq]
    by_cases h : y + 1 < ht b
    · have e1 : uS T ht h0 ⟨(b, y), hy⟩ = ⟨(b, y + 1), h⟩ := dite_eq_left h
      rw [e1]
      have h3 : ht b - 1 - (y + 1) + 1 < ht (G b) := by rw [hG]; omega
      have e2 : uS T ht h0 (gS ht h0 G hG ⟨(b, y + 1), h⟩) =
          ⟨(G b, ht b - 1 - (y + 1) + 1), h3⟩ := dite_eq_left h3
      rw [e2]
      refine Subtype.ext (Prod.ext rfl ?_)
      change ht b - 1 - (y + 1) + 1 = ht b - 1 - y
      omega
    · have e1 : uS T ht h0 ⟨(b, y), hy⟩ = ⟨(T b, 0), h0 _⟩ := dite_eq_right h
      rw [e1]
      have h3 : ¬ ht (T b) - 1 - 0 + 1 < ht (G (T b)) := by rw [hG]; omega
      have e2 : uS T ht h0 (gS ht h0 G hG ⟨(T b, 0), h0 _⟩) = ⟨(T (G (T b)), 0), h0 _⟩ :=
        dite_eq_right h3
      rw [e2]
      refine Subtype.ext (Prod.ext ?_ ?_)
      · change T (G (T b)) = G b
        rw [hGT, ai]
      · change 0 = ht b - 1 - y
        omega

include hGR hGT in
/-- the fixed corners: on the bottom rows, and at half height -/
lemma ncard_fixed_S [Finite B] :
    {j | ¬ Sing (rS R ht hR) (uS T ht h0) j ∧
      gS ht h0 G hG j = (rS R ht hR)⁻¹ ((uS T ht h0)⁻¹ j)}.ncard =
    {b | ¬ Sing R T b ∧ G b = R⁻¹ (T⁻¹ b)}.ncard +
      {b | 2 ∣ ht b ∧ G b = R⁻¹ b}.ncard := by
  let i₁ : B → SSq ht := fun b => ⟨(b, 0), h0 b⟩
  let i₂ : B → SSq ht := fun b => ⟨(b, ht b / 2), Nat.div_lt_self (h0 b) one_lt_two⟩
  have j₁ : Injective i₁ := fun b b' h => congrArg (fun p : SSq ht => p.1.1) h
  have j₂ : Injective i₂ := fun b b' h => congrArg (fun p : SSq ht => p.1.1) h
  rw [← ncard_image_of_injective _ j₁, ← ncard_image_of_injective _ j₂,
    ← ncard_union_eq _ (Set.toFinite _) (Set.toFinite _)]
  · congr 1
    ext ⟨⟨b, y⟩, hy⟩
    simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_image, sing_S]
    cases y with
    | zero =>
      have e : (rS R ht hR)⁻¹ ((uS T ht h0)⁻¹ ⟨(b, 0), hy⟩) = ⟨(R⁻¹ (T⁻¹ b), ht (T⁻¹ b) - 1), by
          have := h0 (T⁻¹ b); rw [ht_inv R ht hR]; omega⟩ := rfl
      rw [e]
      constructor
      · rintro ⟨h1, h2⟩
        exact Or.inl ⟨b, ⟨fun h => h1 ⟨rfl, h⟩, congrArg (fun p : SSq ht => p.1.1) h2⟩, rfl⟩
      · rintro (⟨b', ⟨h1, h2⟩, h3⟩ | ⟨b', ⟨h1, h2⟩, h3⟩)
        · obtain rfl : b' = b := congrArg (fun p : SSq ht => p.1.1) h3
          refine ⟨fun h => h1 h.2, Subtype.ext (Prod.ext h2 ?_)⟩
          change ht b' - 1 - 0 = ht (T⁻¹ b') - 1
          rw [← hG b', h2, ht_inv R ht hR]; omega
        · obtain rfl : b' = b := congrArg (fun p : SSq ht => p.1.1) h3
          have h4 : ht b' / 2 = 0 := congrArg (fun p : SSq ht => p.1.2) h3
          have := h0 b'
          omega
    | succ y =>
      have e : (rS R ht hR)⁻¹ ((uS T ht h0)⁻¹ ⟨(b, y + 1), hy⟩) = ⟨(R⁻¹ b, y), by
          dsimp only at hy ⊢; rw [ht_inv R ht hR]; omega⟩ := rfl
      rw [e]
      dsimp only at hy
      constructor
      · rintro ⟨-, h2⟩
        have h3 : ht b - 1 - (y + 1) = y := congrArg (fun p : SSq ht => p.1.2) h2
        refine Or.inr ⟨b, ⟨by omega, congrArg (fun p : SSq ht => p.1.1) h2⟩, ?_⟩
        refine Subtype.ext (Prod.ext rfl ?_)
        change ht b / 2 = y + 1
        omega
      · rintro (⟨b', -, h3⟩ | ⟨b', ⟨h1, h2⟩, h3⟩)
        · have h4 : 0 = y + 1 := congrArg (fun p : SSq ht => p.1.2) h3
          omega
        · obtain rfl : b' = b := congrArg (fun p : SSq ht => p.1.1) h3
          have h4 : ht b' / 2 = y + 1 := congrArg (fun p : SSq ht => p.1.2) h3
          refine ⟨fun h => by omega, Subtype.ext (Prod.ext h2 ?_)⟩
          change ht b' - 1 - (y + 1) = y
          omega
  · rw [Set.disjoint_left]
    rintro _ ⟨b, -, rfl⟩ ⟨b', ⟨h1, -⟩, h3⟩
    obtain rfl : b' = b := congrArg (fun p : SSq ht => p.1.1) h3
    have h4 : ht b' / 2 = 0 := congrArg (fun p : SSq ht => p.1.2) h3
    have := h0 b'
    omega

end Susp

/-! ## Counting solutions -/

lemma ncard_fin_zero {n : ℕ} {P : Fin n → Prop} (h : ∀ k, ¬ P k) : {k | P k}.ncard = 0 := by
  have : {k | P k} = ∅ := by ext k; simpa using h k
  rw [this, Set.ncard_empty]

lemma ncard_fin_one {n : ℕ} {P : Fin n → Prop} (x : ℕ) (hx : x < n)
    (h : ∀ k : Fin n, P k ↔ k.1 = x) : {k | P k}.ncard = 1 := by
  have : {k | P k} = {⟨x, hx⟩} := by
    ext k; simp only [Set.mem_ofPred_eq, h, Set.mem_singleton_iff, Fin.ext_iff]
  rw [this, Set.ncard_singleton]

lemma ncard_fin_two {n : ℕ} {P : Fin n → Prop} (x y : ℕ) (hx : x < n) (hy : y < n) (hxy : x ≠ y)
    (h : ∀ k : Fin n, P k ↔ k.1 = x ∨ k.1 = y) : {k | P k}.ncard = 2 := by
  have : {k | P k} = {⟨x, hx⟩, ⟨y, hy⟩} := by
    ext k
    simp only [Set.mem_ofPred_eq, h, Set.mem_insert_iff, Set.mem_singleton_iff, Fin.ext_iff]
  rw [this, Set.ncard_pair fun e => hxy (congrArg Fin.val e)]

/-! ## One cylinder -/

section One

variable {a b c t h : ℕ}

/-- the half-turn on the bottom row, as numbers -/
def g1 (a b c t k : ℕ) : ℕ :=
  if k + 1 ≤ t + a then (if t + a - 1 - k < a + b + c then t + a - 1 - k
    else t + a - 1 - k - (a + b + c))
  else t + a + (a + b + c) - 1 - k

lemma g1_lt (ha : 0 < a) (ht : t < a + b + c) {k : ℕ} (hk : k < a + b + c) :
    g1 a b c t k < a + b + c := by unfold g1; split_ifs <;> omega

lemma g1_g1 (ha : 0 < a) (ht : t < a + b + c) {k : ℕ} (hk : k < a + b + c) :
    g1 a b c t (g1 a b c t k) = k := by
  generalize e1 : g1 a b c t k = x
  unfold g1 at e1 ⊢
  split_ifs at e1 ⊢ <;> omega

/-- the half-turn on the bottom row -/
def G1 (ha : 0 < a) (ht : t < a + b + c) : Perm (Fin (a + b + c)) where
  toFun k := ⟨g1 a b c t k, g1_lt ha ht k.2⟩
  invFun k := ⟨g1 a b c t k, g1_lt ha ht k.2⟩
  left_inv k := Fin.ext (g1_g1 ha ht k.2)
  right_inv k := Fin.ext (g1_g1 ha ht k.2)

set_option maxHeartbeats 1600000 in
/-- **one cylinder, odd number of squares: one or three integral Weierstrass points** -/
lemma numW_1 (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (ht : t < a + b + c) (hh : 0 < h)
    (hodd : Odd ((a + b + c) * h)) :
    numW (r1 a b c h) (u1 a b c t h ht hh) = 1 ∨ numW (r1 a b c h) (u1 a b c t h ht hh) = 3 := by
  obtain ⟨o1, o2⟩ := Nat.odd_mul.1 hodd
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
  rw [numW_of_half (isH2_1 ha hb hc ht hh)
    (isHalf_S R1 (T1 a b c t ht) (fun _ => h) (fun _ => hh) (fun _ => rfl) (G1 ha ht)
      (fun _ => rfl) hGR hGT),
    ncard_fixed_S R1 (T1 a b c t ht) (fun _ => h) (fun _ => hh) (fun _ => rfl) (G1 ha ht)
      (fun _ => rfl) hGR hGT,
    show {b : Fin (a + _ + c) | 2 ∣ h ∧ G1 ha ht b = R1⁻¹ b}.ncard = 0 from
      ncard_fin_zero fun k hk => by have := hk.1; obtain ⟨m, hm⟩ := o2; omega]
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
  obtain ⟨m, hm⟩ := o1
  rcases Nat.even_or_odd' a with ⟨a', rfl | rfl⟩ <;>
    rcases Nat.even_or_odd' b with ⟨b', rfl | rfl⟩ <;>
    rcases Nat.even_or_odd' c with ⟨c', rfl | rfl⟩ <;> try omega
  · right
    rw [ncard_fin_two a' (2 * a' + b') (by omega) (by omega) (by omega)
      fun k => (key k).trans (by omega)]
  · right
    rw [ncard_fin_two a' (2 * a' + (2 * b' + 1) + c') (by omega) (by omega) (by omega)
      fun k => (key k).trans (by omega)]
  · right
    rw [ncard_fin_two (2 * a' + 1 + b') (2 * a' + 1 + 2 * b' + c') (by omega) (by omega) (by omega)
      fun k => (key k).trans (by omega)]
  · left
    rw [ncard_fin_zero fun k hk => by have := (key k).1 hk; omega]

end One

/-! ## Two cylinders -/

section Two

variable {p w t₁ t₂ h₁ h₂ : ℕ}

/-- the half-turn on the bottom rows, as numbers -/
def g2 (p w t₁ t₂ m : ℕ) : ℕ :=
  if m < p then (if m + 1 ≤ t₁ then t₁ - 1 - m else t₁ + p - 1 - m)
  else p + (if m - p + 1 ≤ t₂ + p then
      (if t₂ + p - 1 - (m - p) < w then t₂ + p - 1 - (m - p) else t₂ + p - 1 - (m - p) - w)
    else t₂ + p + w - 1 - (m - p))

lemma g2_lt (hw : p < w) (ht₁ : t₁ < p) (ht₂ : t₂ < w) {m : ℕ} (hm : m < p + w) :
    g2 p w t₁ t₂ m < p + w := by unfold g2; split_ifs <;> omega

lemma g2_g2 (hw : p < w) (ht₁ : t₁ < p) (ht₂ : t₂ < w) {m : ℕ} (hm : m < p + w) :
    g2 p w t₁ t₂ (g2 p w t₁ t₂ m) = m := by
  generalize e1 : g2 p w t₁ t₂ m = x
  unfold g2 at e1 ⊢
  split_ifs at e1 <;> split_ifs <;> omega

/-- the half-turn on the bottom rows -/
def G2 (hw : p < w) (ht₁ : t₁ < p) (ht₂ : t₂ < w) : Perm (Fin (p + w)) where
  toFun k := ⟨g2 p w t₁ t₂ k, g2_lt hw ht₁ ht₂ k.2⟩
  invFun k := ⟨g2 p w t₁ t₂ k, g2_lt hw ht₁ ht₂ k.2⟩
  left_inv k := Fin.ext (g2_g2 hw ht₁ ht₂ k.2)
  right_inv k := Fin.ext (g2_g2 hw ht₁ ht₂ k.2)

set_option maxHeartbeats 1600000 in
/-- **two cylinders, odd number of squares: one or three integral Weierstrass points** -/
lemma numW_2 (hp : 0 < p) (hw : p < w) (ht₁ : t₁ < p) (ht₂ : t₂ < w) (hh₁ : 0 < h₁)
    (hh₂ : 0 < h₂) (hodd : Odd (p * h₁ + w * h₂)) :
    numW (r2 hp hw h₁ h₂) (u2 hw ht₁ ht₂ hh₁ hh₂) = 1 ∨
      numW (r2 hp hw h₁ h₂) (u2 hw ht₁ ht₂ hh₁ hh₂) = 3 := by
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
  rw [numW_of_half (isH2_2 hp hw ht₁ ht₂ hh₁ hh₂)
    (isHalf_S (R2 hp hw) (T2 hw ht₁ ht₂) (ht2 p h₁ h₂) (ht2_pos hh₁ hh₂) (ht2_R hp hw h₁ h₂)
      (G2 hw ht₁ ht₂) hGh hGR hGT),
    ncard_fixed_S (R2 hp hw) (T2 hw ht₁ ht₂) (ht2 p h₁ h₂) (ht2_pos hh₁ hh₂) (ht2_R hp hw h₁ h₂)
      (G2 hw ht₁ ht₂) hGh hGR hGT]
  have keyA : ∀ k : Fin (p + w), (¬ Sing (R2 hp hw) (T2 hw ht₁ ht₂) k ∧
      G2 hw ht₁ ht₂ k = (R2 hp hw)⁻¹ ((T2 hw ht₁ ht₂)⁻¹ k)) ↔ 2 * k.1 = 3 * p + w := fun k => by
    have := k.2
    rw [sing_T2 hp hw ht₁ ht₂, Fin.ext_iff]
    change _ ∧ g2 p w t₁ t₂ k = f2' p w (t2' p w t₁ t₂ k) ↔ _
    generalize e1 : t2' p w t₁ t₂ k = x
    generalize e2 : g2 p w t₁ t₂ k = y
    unfold t2' at e1; unfold g2 at e2; unfold f2'
    split_ifs at e1 <;> split_ifs at e2 <;> split_ifs <;> omega
  obtain ⟨s, hs, hs1⟩ : ∃ s < w, s = t₂ + p ∨ s + w = t₂ + p := by
    by_cases h : t₂ + p < w
    · exact ⟨_, h, Or.inl rfl⟩
    · exact ⟨t₂ + p - w, by omega, Or.inr (by omega)⟩
  have keyC : ∀ k : Fin (p + w), (2 ∣ ht2 p h₁ h₂ k ∧ G2 hw ht₁ ht₂ k = (R2 hp hw)⁻¹ k) ↔
      (k.1 < p ∧ 2 ∣ h₁ ∧ (2 * k.1 = t₁ ∨ 2 * k.1 = t₁ + p)) ∨
      (p ≤ k.1 ∧ 2 ∣ h₂ ∧ (2 * (k.1 - p) = s ∨ 2 * (k.1 - p) = s + w)) := fun k => by
    have := k.2
    rw [Fin.ext_iff]
    change _ ∧ g2 p w t₁ t₂ k = f2' p w k ↔ _
    by_cases hk : k.1 < p
    · have e : ht2 p h₁ h₂ k = h₁ := ite_eq_left hk
      rw [e]
      have h3 : g2 p w t₁ t₂ k = f2' p w k ↔ (2 * k.1 = t₁ ∨ 2 * k.1 = t₁ + p) := by
        unfold g2 f2'; split_ifs <;> omega
      rw [h3]
      constructor
      · rintro ⟨h4, h5⟩; exact Or.inl ⟨hk, h4, h5⟩
      · rintro (⟨-, h4, h5⟩ | ⟨h4, -⟩)
        · exact ⟨h4, h5⟩
        · omega
    · have e : ht2 p h₁ h₂ k = h₂ := ite_eq_right hk
      rw [e]
      have h3 : g2 p w t₁ t₂ k = f2' p w k ↔ (2 * (k.1 - p) = s ∨ 2 * (k.1 - p) = s + w) := by
        unfold g2 f2'; split_ifs <;> omega
      rw [h3]
      constructor
      · rintro ⟨h4, h5⟩; exact Or.inr ⟨by omega, h4, h5⟩
      · rintro (⟨h4, -⟩ | ⟨-, h4, h5⟩)
        · omega
        · exact ⟨h4, h5⟩
  have hodd' : ¬ (p * h₁ + w * h₂) % 2 = 0 := by
    rw [← Nat.even_iff]; exact Nat.not_even_iff_odd.2 hodd
  rw [Nat.add_mod, Nat.mul_mod, Nat.mul_mod w] at hodd'
  have fin : ∀ {x y : ℕ}, (x = 1 ∧ y = 1) ∨ (x = 0 ∧ y = 0) ∨ (x = 0 ∧ y = 2) →
      1 + (x + y) = 1 ∨ 1 + (x + y) = 3 := by omega
  refine fin ?_
  have A1 : (3 * p + w) % 2 = 0 → {k | ¬ Sing (R2 hp hw) (T2 hw ht₁ ht₂) k ∧
      G2 hw ht₁ ht₂ k = (R2 hp hw)⁻¹ ((T2 hw ht₁ ht₂)⁻¹ k)}.ncard = 1 := fun h =>
    ncard_fin_one ((3 * p + w) / 2) (by omega) fun k => (keyA k).trans (by omega)
  have A0 : (3 * p + w) % 2 = 1 → {k | ¬ Sing (R2 hp hw) (T2 hw ht₁ ht₂) k ∧
      G2 hw ht₁ ht₂ k = (R2 hp hw)⁻¹ ((T2 hw ht₁ ht₂)⁻¹ k)}.ncard = 0 := fun h =>
    ncard_fin_zero fun k hk => by have := (keyA k).1 hk; omega
  rcases Nat.mod_two_eq_zero_or_one h₁ with e1 | e1
  · have e2 : h₂ % 2 = 1 ∧ w % 2 = 1 := by
      rcases Nat.mod_two_eq_zero_or_one h₂ with e2 | e2 <;>
        rcases Nat.mod_two_eq_zero_or_one w with e4 | e4 <;> simp [e1, e2, e4] at hodd' ⊢
    rcases Nat.mod_two_eq_zero_or_one p with e3 | e3
    · refine Or.inr ?_
      rcases Nat.mod_two_eq_zero_or_one t₁ with e5 | e5
      · refine Or.inr ⟨A0 (by omega), ncard_fin_two (t₁ / 2) ((t₁ + p) / 2) (by omega) (by omega)
          (by omega) fun k => (keyC k).trans (by omega)⟩
      · exact Or.inl ⟨A0 (by omega), ncard_fin_zero fun k hk => by have := (keyC k).1 hk; omega⟩
    · refine Or.inl ⟨A1 (by omega), ?_⟩
      rcases Nat.mod_two_eq_zero_or_one t₁ with e5 | e5
      · exact ncard_fin_one (t₁ / 2) (by omega) fun k => (keyC k).trans (by omega)
      · exact ncard_fin_one ((t₁ + p) / 2) (by omega) fun k => (keyC k).trans (by omega)
  · rcases Nat.mod_two_eq_zero_or_one h₂ with e2 | e2
    · have e3 : p % 2 = 1 := by
        rcases Nat.mod_two_eq_zero_or_one p with e3 | e3 <;> simp [e1, e2, e3] at hodd' ⊢
      rcases Nat.mod_two_eq_zero_or_one w with e4 | e4
      · refine Or.inr ?_
        rcases Nat.mod_two_eq_zero_or_one s with e5 | e5
        · refine Or.inr ⟨A0 (by omega), ncard_fin_two (p + s / 2) (p + (s + w) / 2) (by omega)
            (by omega) (by omega) fun k => (keyC k).trans (by have := k.2; omega)⟩
        · exact Or.inl ⟨A0 (by omega), ncard_fin_zero fun k hk => by
            have := (keyC k).1 hk; omega⟩
      · refine Or.inl ⟨A1 (by omega), ?_⟩
        rcases Nat.mod_two_eq_zero_or_one s with e5 | e5
        · exact ncard_fin_one (p + s / 2) (by omega) fun k => (keyC k).trans (by omega)
        · exact ncard_fin_one (p + (s + w) / 2) (by omega) fun k => (keyC k).trans (by omega)
    · have e3 : (3 * p + w) % 2 = 1 := by
        rcases Nat.mod_two_eq_zero_or_one p with e3 | e3 <;>
          rcases Nat.mod_two_eq_zero_or_one w with e4 | e4 <;>
          simp [e1, e2, e3, e4] at hodd' <;> omega
      exact Or.inr (Or.inl ⟨A0 e3, ncard_fin_zero fun k hk => by have := (keyC k).1 hk; omega⟩)

end Two

/-- **"one or three integral Weierstrass points including the zero"**, for every odd number of
squares -/
theorem mcMullenWP : data.McMullenWP wp := by
  rintro n - hn O ⟨Y, hY, rfl, -⟩
  change sW Y = 1 ∨ sW Y = 3
  have hY' : size Y = n := mem_surfs.1 hY
  rcases exists_data Y with ⟨a, b, c, t, h, ha, hb, hc, ht, hh, rfl⟩ |
    ⟨p, w, t₁, t₂, h₁, h₂, hp, hw, ht₁, ht₂, hh₁, hh₂, rfl⟩
  · rw [size_S1] at hY'
    letI := Fintype.ofFinite (Sq1 a b c h)
    have h3 := numW_1 ha hb hc ht hh (hY' ▸ hn)
    have h4 : sW (S1 ha hb hc ht hh) = _ := sW_ofPair (isH2_1 ha hb hc ht hh)
    rw [h4]; exact h3
  · rw [size_S2] at hY'
    letI := Fintype.ofFinite (Sq2 p w h₁ h₂)
    have h3 := numW_2 hp hw ht₁ ht₂ hh₁ hh₂ (hY' ▸ hn)
    have h4 : sW (S2 hp hw ht₁ ht₂ hh₁ hh₂) = _ := sW_ofPair (isH2_2 hp hw ht₁ ht₂ hh₁ hh₂)
    rw [h4]; exact h3

end Sq
end RationalBilliards
