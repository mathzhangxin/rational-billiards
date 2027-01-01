/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec15_LShape.CuspOfDirection

/-!
# The quarter turn of a two-cylinder surface

First part of an elementary proof of the part of McMullen's classification that Theorems 1.8 and 1.9
use (paper v14, tex 5967–5969).

* `mp_eq`, `mp_return`: minimal periods from a return time;
* `per_r1`, `per_nar`, `per_wid`: the lengths of the horizontal cycles in the two models;
* `eq_S2_of_periods`: **a surface whose horizontal cycles have two lengths `P < Q`, on `P k₁` and
  `Q k₂` squares, is a two-cylinder surface with circumferences `P`, `Q` and heights `k₁`, `k₂`**;
* `per_gap`, `per_tower`, `per_meet`: the lengths of the vertical cycles of
  `S2(p, w, t₁, t₂, h₁, h₂)` when `m = gcd(w, t₂) > p`;
* **`turn_S2`**: for `m > p`, `γ = gcd(p, t₁)`, `P = (w/m) h₂` the quarter turn of
  `S2(p, w, t₁, t₂, h₁, h₂)` is `S2(P, (p/γ)(P + h₁), *, *, m - p, γ)`.
-/

open Set Function Equiv

namespace RationalBilliards
namespace Sq

/-! ## Periods -/

section Period

variable {ι : Type}

lemma mp_eq {σ : Perm ι} {z : ι} {M : ℕ} (h : ∀ k : ℕ, (σ ^ k) z = z ↔ M ∣ k) :
    minimalPeriod σ z = M := by
  refine Nat.dvd_antisymm ?_ ?_
  · exact IsPeriodicPt.minimalPeriod_dvd (periodic_iff.2 ((h M).2 dvd_rfl))
  · exact (h _).1 (periodic_iff.1 (isPeriodicPt_minimalPeriod σ z))

lemma dvd_mul_iff {N c n : ℕ} (hN : 0 < N) : N ∣ n * c ↔ N / N.gcd c ∣ n := by
  obtain ⟨g, N', c', hg, h1, rfl, rfl⟩ := Nat.exists_coprime' (m := N) (n := c)
    (Nat.gcd_pos_of_pos_left _ hN)
  rw [Nat.gcd_mul_right, h1.gcd_eq_one, one_mul, Nat.mul_div_cancel _ hg, ← mul_assoc]
  rw [Nat.mul_dvd_mul_iff_right hg]
  exact ⟨fun h => h1.dvd_of_dvd_mul_right h, fun h => h.mul_right _⟩

/-- **minimal period from a return time** `ρ` to the set `A` -/
lemma mp_return {u : Perm ι} {A : Set ι} {ρ N c : ℕ} (hρ : 0 < ρ) (hN : 0 < N) {a : ℕ → ι}
    (hA : ∀ n, a n ∈ A) (h1 : ∀ n, (u ^ ρ) (a n) = a (n + 1))
    (h2 : ∀ n k, 0 < k → k < ρ → (u ^ k) (a n) ∉ A) (h3 : ∀ n, a n = a 0 ↔ N ∣ n * c) :
    minimalPeriod u (a 0) = ρ * (N / N.gcd c) := by
  have h4 : ∀ n, (u ^ (ρ * n)) (a 0) = a n := fun n => by
    induction n with
    | zero => simp
    | succ n ih => rw [Nat.mul_succ, Nat.add_comm, pow_add, Perm.mul_apply, ih, h1]
  refine mp_eq fun k => ?_
  have hk : k = k % ρ + ρ * (k / ρ) := (Nat.mod_add_div k ρ).symm
  constructor
  · intro h
    rw [hk, pow_add, Perm.mul_apply, h4] at h
    have h5 : k % ρ = 0 := by
      by_contra h6
      exact h2 (k / ρ) (k % ρ) (Nat.pos_of_ne_zero h6) (Nat.mod_lt _ hρ) (h ▸ hA 0)
    rw [h5, pow_zero] at h
    have h6 := (dvd_mul_iff hN).1 ((h3 _).1 h)
    rw [hk, h5, zero_add]
    exact Nat.mul_dvd_mul_left ρ h6
  · rintro ⟨q, rfl⟩
    rw [mul_assoc, h4, h3]
    exact (dvd_mul_iff hN).2 (Nat.dvd_mul_right _ _)

lemma mp_inv [Finite ι] (u : Perm ι) (z : ι) :
    minimalPeriod (u⁻¹ : Perm ι) z = minimalPeriod u z := by
  refine mp_eq fun k => ?_
  rw [inv_pow, Perm.inv_eq_iff_eq]
  constructor
  · intro h
    exact IsPeriodicPt.minimalPeriod_dvd (periodic_iff.2 h.symm)
  · rintro ⟨q, rfl⟩
    rw [pow_mul]
    have h1 : (u ^ minimalPeriod u z) z = z := rpow_period z
    have h2 : ∀ q : ℕ, ((u ^ minimalPeriod u z) ^ q) z = z := fun q => by
      induction q with
      | zero => rfl
      | succ q ih => rw [pow_succ, Perm.mul_apply, h1, ih]
    exact (h2 q).symm

lemma add_mod_eq_self_iff {j n w : ℕ} (hj : j < w) : (j + n) % w = j ↔ w ∣ n := by
  constructor
  · intro h
    have h1 : j + n ≡ j + 0 [MOD w] := by
      rw [Nat.ModEq, h, add_zero, Nat.mod_eq_of_lt hj]
    exact (Nat.modEq_zero_iff_dvd).1 (Nat.ModEq.add_left_cancel' j h1)
  · rintro ⟨q, rfl⟩
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hj]

end Period

/-! ## The models -/

section Models

variable {p w h₁ h₂ : ℕ}

/-- the squares of the model in coordinates -/
def nar {i y : ℕ} (hi : i < p) (hy : y < h₁) : Sq2 p w h₁ h₂ :=
  ⟨(⟨i, by omega⟩, y), by change y < ite _ _ _; rw [ite_eq_left hi]; exact hy⟩

/-- the squares of the wide cylinder -/
def wid {j y : ℕ} (hj : j < w) (hy : y < h₂) : Sq2 p w h₁ h₂ :=
  ⟨(⟨p + j, by omega⟩, y), by
    change y < ite _ _ _; rw [ite_eq_right (by dsimp only; omega)]; exact hy⟩

lemma sq_cases (z : Sq2 p w h₁ h₂) : (∃ (i y : ℕ) (hi : i < p) (hy : y < h₁), z = nar hi hy) ∨
    ∃ (j y : ℕ) (hj : j < w) (hy : y < h₂), z = wid hj hy := by
  obtain ⟨⟨⟨b, hb⟩, y⟩, hy⟩ := z
  change y < ite _ _ _ at hy
  by_cases h : b < p
  · rw [ite_eq_left h] at hy
    exact Or.inl ⟨b, y, h, hy, rfl⟩
  · rw [ite_eq_right h] at hy
    refine Or.inr ⟨b - p, y, by omega, hy, Subtype.ext (Prod.ext (Fin.ext ?_) rfl)⟩
    change b = p + (b - p); omega

lemma nar_congr {i y i' y' : ℕ} {hi : i < p} {hy : y < h₁} {hi' : i' < p} {hy' : y' < h₁} :
    (nar hi hy : Sq2 p w h₁ h₂) = nar hi' hy' ↔ i = i' ∧ y = y' := by
  constructor
  · intro h
    have h1 := congrArg (fun z : Sq2 p w h₁ h₂ => (z.1.1.1, z.1.2)) h
    exact Prod.mk.inj h1
  · rintro ⟨rfl, rfl⟩; rfl

lemma wid_congr {j y j' y' : ℕ} {hj : j < w} {hy : y < h₂} {hj' : j' < w} {hy' : y' < h₂} :
    (wid hj hy : Sq2 p w h₁ h₂) = wid hj' hy' ↔ j = j' ∧ y = y' := by
  constructor
  · intro h
    have h1 := congrArg (fun z : Sq2 p w h₁ h₂ => (z.1.1.1, z.1.2)) h
    obtain ⟨h2, h3⟩ := Prod.mk.inj h1
    change p + j = p + j' at h2
    exact ⟨by omega, h3⟩
  · rintro ⟨rfl, rfl⟩; rfl

variable (hp : 0 < p) (hw : p < w)

lemma R2_nar {i : ℕ} (hi : i < p) (k : ℕ) :
    ((R2 hp hw ^ k) ⟨i, by omega⟩).1 = (i + k) % p := by
  induction k with
  | zero => simp [Nat.mod_eq_of_lt hi]
  | succ k ih =>
    rw [pow_succ', Perm.mul_apply]
    change f2 p w _ = _
    rw [ih]
    have h1 := Nat.mod_lt (i + k) hp
    unfold f2
    rw [← Nat.add_assoc, Nat.add_mod (i + k) 1 p]
    by_cases h : (i + k) % p + 1 = p
    · rw [ite_eq_left h]
      rcases Nat.lt_or_ge 1 p with h2 | h2
      · rw [Nat.mod_eq_of_lt h2, h, Nat.mod_self]
      · obtain rfl : p = 1 := by omega
        simp [Nat.mod_one]
    · rw [ite_eq_right h, ite_eq_right (by omega), Nat.mod_eq_of_lt (show 1 < p by omega),
        Nat.mod_eq_of_lt (show (i + k) % p + 1 < p by omega)]

lemma R2_wid {j : ℕ} (hj : j < w) (k : ℕ) :
    ((R2 hp hw ^ k) ⟨p + j, by omega⟩).1 = p + (j + k) % w := by
  induction k with
  | zero => simp [Nat.mod_eq_of_lt hj]
  | succ k ih =>
    rw [pow_succ', Perm.mul_apply]
    change f2 p w _ = _
    rw [ih]
    have h1 := Nat.mod_lt (j + k) (show 0 < w by omega)
    unfold f2
    rw [← Nat.add_assoc, Nat.add_mod (j + k) 1 w, Nat.mod_eq_of_lt (show 1 < w by omega),
      ite_eq_right (by omega)]
    by_cases h : p + (j + k) % w + 1 = p + w
    · rw [ite_eq_left h, show (j + k) % w + 1 = w by omega, Nat.mod_self]; rfl
    · rw [ite_eq_right h, Nat.mod_eq_of_lt (show (j + k) % w + 1 < w by omega)]; rfl

lemma r2_nar {i y : ℕ} (hi : i < p) (hy : y < h₁) (k : ℕ) :
    (r2 hp hw h₁ h₂ ^ k) (nar hi hy) = nar (Nat.mod_lt (i + k) hp) hy := by
  refine Subtype.ext ((rS_pow (R2 hp hw) (ht2 p h₁ h₂) (ht2_R hp hw h₁ h₂) _ _ k).trans ?_)
  exact Prod.ext (Fin.ext (R2_nar hp hw hi k)) rfl

lemma r2_wid {j y : ℕ} (hj : j < w) (hy : y < h₂) (k : ℕ) :
    (r2 hp hw h₁ h₂ ^ k) (wid hj hy) = wid (Nat.mod_lt (j + k) (show 0 < w by omega)) hy := by
  refine Subtype.ext ((rS_pow (R2 hp hw) (ht2 p h₁ h₂) (ht2_R hp hw h₁ h₂) _ _ k).trans ?_)
  exact Prod.ext (Fin.ext (R2_wid hp hw hj k)) rfl

lemma per_nar {i y : ℕ} (hi : i < p) (hy : y < h₁) :
    minimalPeriod (r2 hp hw h₁ h₂) (nar hi hy) = p :=
  mp_eq fun k => by
    rw [r2_nar, nar_congr, add_mod_eq_self_iff hi]; exact and_iff_left rfl

lemma per_wid {j y : ℕ} (hj : j < w) (hy : y < h₂) :
    minimalPeriod (r2 hp hw h₁ h₂) (wid hj hy) = w :=
  mp_eq fun k => by
    rw [r2_wid, wid_congr, add_mod_eq_self_iff hj]; exact and_iff_left rfl

lemma ncard_nar : {z : Sq2 p w h₁ h₂ | minimalPeriod (r2 hp hw h₁ h₂) z = p}.ncard = p * h₁ := by
  have h1 : {z : Sq2 p w h₁ h₂ | minimalPeriod (r2 hp hw h₁ h₂) z = p} =
      (fun q : Fin p × Fin h₁ => nar q.1.2 q.2.2) '' univ := by
    ext z
    simp only [mem_ofPred_eq, image_univ, mem_range, Prod.exists]
    constructor
    · intro h
      rcases sq_cases z with ⟨i, y, hi, hy, rfl⟩ | ⟨j, y, hj, hy, rfl⟩
      · exact ⟨⟨i, hi⟩, ⟨y, hy⟩, rfl⟩
      · rw [per_wid] at h; omega
    · rintro ⟨i, y, rfl⟩; exact per_nar hp hw _ _
  rw [h1, ncard_image_of_injective _ fun a b h => ?_, ncard_univ, Nat.card_prod, Nat.card_fin,
    Nat.card_fin]
  have h2 := nar_congr.1 h
  exact Prod.ext (Fin.ext h2.1) (Fin.ext h2.2)

lemma card_Sq2 : Nat.card (Sq2 p w h₁ h₂) = p * h₁ + w * h₂ := by
  let _ := Fintype.ofFinite (Sq2 p w h₁ h₂)
  rw [Nat.card_eq_fintype_card, card_S, Fin.sum_univ_add]
  unfold ht2; simp

lemma per_r1 {a b c h : ℕ} (z : Sq1 a b c h) : minimalPeriod (r1 a b c h) z = a + b + c := by
  obtain ⟨⟨b', y⟩, hy⟩ := z
  refine mp_eq fun k => ?_
  have h1 := rS_pow (R1 (w := a + b + c)) (fun _ => h) (fun _ => rfl) b' hy k
  rw [← add_mod_eq_self_iff b'.2, ← R1_pow]
  constructor
  · intro h2
    rw [h2] at h1
    exact (congrArg (fun q : Fin (a + b + c) × ℕ => q.1.1) h1).symm
  · intro h2
    refine Subtype.ext (h1.trans (Prod.ext (Fin.ext h2) rfl))

/-- **a surface is recognized by the lengths of its horizontal cycles** -/
theorem eq_S2_of_periods {ι : Type} [Finite ι] {r u : Perm ι} (h : IsH2 r u) {P Q k₁ k₂ : ℕ}
    (hPQ : P < Q) (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) (hP : 0 < P)
    (hper : ∀ z, minimalPeriod r z = P ∨ minimalPeriod r z = Q)
    (hc : {z | minimalPeriod r z = P}.ncard = P * k₁) (hn : Nat.card ι = P * k₁ + Q * k₂) :
    ∃ (t₁ t₂ : ℕ) (ht₁ : t₁ < P) (ht₂ : t₂ < Q), ofFin h = S2 hP hPQ ht₁ ht₂ hk₁ hk₂ := by
  obtain ⟨zP, hzP⟩ : {z | minimalPeriod r z = P}.Nonempty := by
    rw [← ncard_pos (Set.toFinite _), hc]; positivity
  obtain ⟨zQ, hzQ⟩ : ∃ z, minimalPeriod r z = Q := by
    by_contra hcon
    push Not at hcon
    have h1 : {z | minimalPeriod r z = P} = univ :=
      eq_univ_of_forall fun z => (hper z).resolve_right (hcon z)
    rw [h1, ncard_univ, hn] at hc
    have : 0 < Q * k₂ := Nat.mul_pos (by omega) hk₂
    omega
  rcases exists_data (ofFin h) with ⟨a, b, c, t, h', ha, hb, hc', ht, hh, e⟩ |
    ⟨p, w, t₁, t₂, h₁, h₂, hp, hw, ht₁, ht₂, hh₁, hh₂, e⟩
  · exfalso
    obtain ⟨f, hf⟩ := (ofFin_eq_iff h (isH2_1 ha hb hc' ht hh)).1 e
    have h1 := hf.period zP
    have h2 := hf.period zQ
    rw [per_r1] at h1 h2
    have h3 : minimalPeriod r zP = P := hzP
    omega
  · obtain ⟨f, hf⟩ := (ofFin_eq_iff h (isH2_2 hp hw ht₁ ht₂ hh₁ hh₂)).1 e
    have hv : ∀ z, minimalPeriod r z = p ∨ minimalPeriod r z = w := fun z => by
      rw [← hf.period z]
      rcases sq_cases (f z) with ⟨i, y, hi, hy, h1⟩ | ⟨j, y, hj, hy, h1⟩ <;> rw [h1]
      · exact Or.inl (per_nar hp hw _ _)
      · exact Or.inr (per_wid hp hw _ _)
    have h3 : minimalPeriod r zP = P := hzP
    have hpw : p = P ∧ w = Q := by
      have h1 := hv zP
      have h2 := hv zQ
      omega
    obtain ⟨rfl, rfl⟩ := hpw
    have h4 : {z | minimalPeriod r z = p}.ncard = p * h₁ := by
      rw [← ncard_nar (h₂ := h₂) hp hw, ← ncard_image_of_injective _ f.injective]
      congr 1
      ext z
      rw [f.image_eq_preimage_symm]
      obtain ⟨z', rfl⟩ := f.surjective z
      rw [mem_preimage, Equiv.symm_apply_apply]
      change minimalPeriod r z' = p ↔ minimalPeriod _ (f z') = p
      rw [hf.period]
    have h5 : h₁ = k₁ := Nat.eq_of_mul_eq_mul_left hp (h4.symm.trans hc)
    have h6 : Nat.card ι = p * h₁ + w * h₂ := (Nat.card_congr f).trans card_Sq2
    have h7 : h₂ = k₂ := by
      refine Nat.eq_of_mul_eq_mul_left (show 0 < w by omega) ?_
      rw [h5] at h6; omega
    subst h5; subst h7
    exact ⟨t₁, t₂, ht₁, ht₂, e⟩

end Models

/-! ## The vertical cycles -/

section Vertical

variable {p w t₁ t₂ h₁ h₂ : ℕ}

lemma T2_nar (hw : p < w) (ht₁ : t₁ < p) (ht₂ : t₂ < w) {i : ℕ} (hi : i < p) :
    (T2 hw ht₁ ht₂ ⟨i, by omega⟩).1 = p + (i + (p - t₁)) % p := by
  change t2 p w t₁ t₂ i = _
  unfold t2
  rw [ite_eq_left hi]
  split_ifs with h
  · rw [show i + (p - t₁) = i - t₁ + p by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (show i - t₁ < p by omega)]
  · rw [Nat.mod_eq_of_lt (show i + (p - t₁) < p by omega)]; omega

lemma T2_wid (hw : p < w) (ht₁ : t₁ < p) (ht₂ : t₂ < w) {j : ℕ} (hj : j < w) :
    (T2 hw ht₁ ht₂ ⟨p + j, by omega⟩).1 =
      if (j + (w - t₂)) % w < p then (j + (w - t₂)) % w else p + (j + (w - t₂)) % w := by
  change t2 p w t₁ t₂ (p + j) = _
  have h1 : (if t₂ ≤ p + j - p then p + j - p - t₂ else p + j - p + w - t₂) =
      (j + (w - t₂)) % w := by
    rw [Nat.add_sub_cancel_left]
    split_ifs with h
    · rw [show j + (w - t₂) = j - t₂ + w by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (show j - t₂ < w by omega)]
    · rw [Nat.mod_eq_of_lt (show j + (w - t₂) < w by omega)]; omega
  unfold t2
  rw [ite_eq_right (by omega)]
  dsimp only
  rw [h1]

variable (hw : p < w) (ht₁ : t₁ < p) (ht₂ : t₂ < w) (hh₁ : 0 < h₁) (hh₂ : 0 < h₂)

lemma u2_nar {i y : ℕ} (hi : i < p) (hy : y < h₁) :
    (u2 hw ht₁ ht₂ hh₁ hh₂ ^ y) (nar hi hh₁) = nar hi hy :=
  uS_pow (T2 hw ht₁ ht₂) (ht2 p h₁ h₂) (ht2_pos hh₁ hh₂) ⟨i, by omega⟩ (y := y) (nar hi hy).2

lemma u2_wid {j y : ℕ} (hj : j < w) (hy : y < h₂) :
    (u2 hw ht₁ ht₂ hh₁ hh₂ ^ y) (wid hj hh₂) = wid hj hy :=
  uS_pow (T2 hw ht₁ ht₂) (ht2 p h₁ h₂) (ht2_pos hh₁ hh₂) ⟨p + j, by omega⟩ (y := y) (wid hj hy).2

lemma u2_nar_top {i : ℕ} (hi : i < p) : (u2 hw ht₁ ht₂ hh₁ hh₂ ^ h₁) (nar hi hh₁) =
    wid ((Nat.mod_lt (i + (p - t₁)) (by omega : 0 < p)).trans hw) hh₂ := by
  have h := uS_pow_ht (T2 hw ht₁ ht₂) (ht2 p h₁ h₂) (ht2_pos hh₁ hh₂) ⟨i, by omega⟩
  have e : ht2 p h₁ h₂ (⟨i, by omega⟩ : Fin (p + w)) = h₁ := ite_eq_left hi
  rw [e] at h
  exact h.trans (Subtype.ext (Prod.ext (Fin.ext (T2_nar hw ht₁ ht₂ hi)) rfl))

lemma u2_wid_top {j : ℕ} (hj : j < w) (hk : ¬ (j + (w - t₂)) % w < p) :
    (u2 hw ht₁ ht₂ hh₁ hh₂ ^ h₂) (wid hj hh₂) =
      wid (Nat.mod_lt (j + (w - t₂)) (by omega : 0 < w)) hh₂ := by
  have h := uS_pow_ht (T2 hw ht₁ ht₂) (ht2 p h₁ h₂) (ht2_pos hh₁ hh₂) ⟨p + j, by omega⟩
  have e : ht2 p h₁ h₂ (⟨p + j, by omega⟩ : Fin (p + w)) = h₂ := ite_eq_right (by dsimp only; omega)
  rw [e] at h
  refine h.trans (Subtype.ext (Prod.ext (Fin.ext ?_) rfl))
  exact (T2_wid hw ht₁ ht₂ hj).trans (ite_eq_right hk)

lemma u2_wid_win {j : ℕ} (hj : j < w) (hk : (j + (w - t₂)) % w < p) :
    (u2 hw ht₁ ht₂ hh₁ hh₂ ^ h₂) (wid hj hh₂) = nar hk hh₁ := by
  have h := uS_pow_ht (T2 hw ht₁ ht₂) (ht2 p h₁ h₂) (ht2_pos hh₁ hh₂) ⟨p + j, by omega⟩
  have e : ht2 p h₁ h₂ (⟨p + j, by omega⟩ : Fin (p + w)) = h₂ := ite_eq_right (by dsimp only; omega)
  rw [e] at h
  refine h.trans (Subtype.ext (Prod.ext (Fin.ext ?_) rfl))
  exact (T2_wid hw ht₁ ht₂ hj).trans (ite_eq_left hk)

lemma gcd_sub {a b : ℕ} (h : b ≤ a) : a.gcd (a - b) = a.gcd b :=
  Nat.gcd_self_sub_right h

/-- a vertical cycle that does not meet the narrow cylinder -/
lemma per_gap {j y : ℕ} (hj : j < w) (hy : y < h₂) (hm : p ≤ j % w.gcd t₂) :
    minimalPeriod (u2 hw ht₁ ht₂ hh₁ hh₂) (wid hj hy) = w / w.gcd t₂ * h₂ := by
  have hw0 : 0 < w := by omega
  set m := w.gcd t₂ with hmd
  have hm0 : 0 < m := Nat.gcd_pos_of_pos_left _ hw0
  have hmw : m ∣ w := Nat.gcd_dvd_left _ _
  have hmτ : m ∣ w - t₂ := Nat.dvd_sub hmw (Nat.gcd_dvd_right _ _)
  rw [← u2_wid hw ht₁ ht₂ hh₁ hh₂ hj hy, period_rpow_eq, mul_comm]
  have hcl : ∀ n, p ≤ (j + n * (w - t₂)) % w := fun n => by
    have h1 : (j + n * (w - t₂)) % w % m = j % m := by
      rw [Nat.mod_mod_of_dvd _ hmw]
      obtain ⟨q, hq⟩ := hmτ
      rw [hq, show n * (m * q) = m * (n * q) by ring, Nat.add_mul_mod_self_left]
    calc p ≤ j % m := hm
      _ = _ := h1.symm
      _ ≤ _ := Nat.mod_le _ _
  have h0 : (wid hj hh₂ : Sq2 p w h₁ h₂) = wid (Nat.mod_lt (j + 0 * (w - t₂)) hw0) hh₂ := by
    rw [wid_congr]; exact ⟨by rw [zero_mul, add_zero, Nat.mod_eq_of_lt hj], rfl⟩
  rw [h0]
  have := mp_return (u := u2 hw ht₁ ht₂ hh₁ hh₂) (A := {z | z.1.2 = 0}) (ρ := h₂) (N := w)
    (c := w - t₂) hh₂ hw0
    (a := fun n => wid (Nat.mod_lt (j + n * (w - t₂)) hw0) hh₂) (fun n => rfl) (fun n => ?_)
    (fun n k h1 h2 => ?_) (fun n => ?_)
  · rw [this, gcd_sub ht₂.le]
  · have e : ((j + n * (w - t₂)) % w + (w - t₂)) % w = (j + (n + 1) * (w - t₂)) % w := by
      rw [Nat.mod_add_mod]; congr 1; ring
    rw [u2_wid_top hw ht₁ ht₂ hh₁ hh₂ _ (by rw [e]; exact not_lt.2 (hcl _)), wid_congr]
    exact ⟨e, rfl⟩
  · rw [u2_wid hw ht₁ ht₂ hh₁ hh₂ _ h2]
    exact h1.ne'
  · rw [wid_congr, zero_mul, add_zero, Nat.mod_eq_of_lt hj, add_mod_eq_self_iff hj]
    exact and_iff_left rfl

/-- the way of a square of the narrow cylinder through the wide one -/
lemma u2_way {i : ℕ} (hi : i < p) (hm : p < w.gcd t₂) {q y : ℕ} (hq : q < w / w.gcd t₂)
    (hy : y < h₂) : (u2 hw ht₁ ht₂ hh₁ hh₂ ^ (h₁ + q * h₂ + y)) (nar hi hh₁) =
      wid (Nat.mod_lt ((i + (p - t₁)) % p + q * (w - t₂)) (by omega : 0 < w)) hy := by
  have hw0 : 0 < w := by omega
  have hp0 : 0 < p := by omega
  set m := w.gcd t₂ with hmd
  have hm0 : 0 < m := Nat.gcd_pos_of_pos_left _ hw0
  have hmw : m ∣ w := Nat.gcd_dvd_left _ _
  have hmτ : m ∣ w - t₂ := Nat.dvd_sub hmw (Nat.gcd_dvd_right _ _)
  set i' := (i + (p - t₁)) % p with hi'
  have hi'p : i' < p := Nat.mod_lt _ hp0
  have key : ∀ q < w / m, (u2 hw ht₁ ht₂ hh₁ hh₂ ^ (h₁ + q * h₂)) (nar hi hh₁) =
      wid (Nat.mod_lt (i' + q * (w - t₂)) hw0) hh₂ := by
    intro q
    induction q with
    | zero =>
      intro _
      rw [zero_mul, add_zero, u2_nar_top, wid_congr]
      exact ⟨by rw [zero_mul, add_zero, Nat.mod_eq_of_lt (show i' < w by omega)], rfl⟩
    | succ q ih =>
      intro hq
      have e : ((i' + q * (w - t₂)) % w + (w - t₂)) % w = (i' + (q + 1) * (w - t₂)) % w := by
        rw [Nat.mod_add_mod]; congr 1; ring
      have hnot : ¬ (i' + (q + 1) * (w - t₂)) % w < p := fun hlt => by
        have h1 : (i' + (q + 1) * (w - t₂)) % w % m = i' % m := by
          rw [Nat.mod_mod_of_dvd _ hmw]
          obtain ⟨x, hx⟩ := hmτ
          rw [hx, show (q + 1) * (m * x) = m * ((q + 1) * x) by ring, Nat.add_mul_mod_self_left]
        rw [Nat.mod_eq_of_lt (hlt.trans hm), Nat.mod_eq_of_lt (hi'p.trans hm),
          add_mod_eq_self_iff (by omega), dvd_mul_iff hw0, gcd_sub ht₂.le, ← hmd] at h1
        exact absurd (Nat.le_of_dvd (Nat.succ_pos q) h1) (by omega)
      rw [show h₁ + (q + 1) * h₂ = h₂ + (h₁ + q * h₂) by ring, pow_add, Perm.mul_apply,
        ih (by omega), u2_wid_top hw ht₁ ht₂ hh₁ hh₂ _ (by rw [e]; exact hnot), wid_congr]
      exact ⟨e, rfl⟩
  rw [Nat.add_comm (h₁ + q * h₂) y, pow_add, Perm.mul_apply, key q hq, u2_wid]

/-- a vertical cycle through the narrow cylinder -/
lemma per_tower {i : ℕ} (hi : i < p) (hm : p < w.gcd t₂) :
    minimalPeriod (u2 hw ht₁ ht₂ hh₁ hh₂) (nar hi hh₁) =
      p / p.gcd t₁ * (w / w.gcd t₂ * h₂ + h₁) := by
  have hw0 : 0 < w := by omega
  have hp0 : 0 < p := by omega
  have hmw : w.gcd t₂ ∣ w := Nat.gcd_dvd_left _ _
  have hM : 0 < w / w.gcd t₂ := Nat.div_pos (Nat.le_of_dvd hw0 hmw) (by omega)
  have h0 : (nar hi hh₁ : Sq2 p w h₁ h₂) = nar (Nat.mod_lt (i + 0 * (p - t₁)) hp0) hh₁ := by
    rw [nar_congr]; exact ⟨by rw [zero_mul, add_zero, Nat.mod_eq_of_lt hi], rfl⟩
  rw [mul_comm, h0]
  have := mp_return (u := u2 hw ht₁ ht₂ hh₁ hh₂) (A := {z | z.1.1.1 < p ∧ z.1.2 = 0})
    (ρ := w / w.gcd t₂ * h₂ + h₁) (N := p) (c := p - t₁) (by omega) hp0
    (a := fun n => nar (Nat.mod_lt (i + n * (p - t₁)) hp0) hh₁)
    (fun n => ⟨Nat.mod_lt _ hp0, rfl⟩) (fun n => ?_) (fun n k h1 h2 => ?_) (fun n => ?_)
  · rw [this, gcd_sub ht₁.le]
  · set i₀ := (i + n * (p - t₁)) % p with hi₀
    have hi₀p : i₀ < p := Nat.mod_lt _ hp0
    have hq : w / w.gcd t₂ - 1 < w / w.gcd t₂ := by omega
    have h1 := u2_way hw ht₁ ht₂ hh₁ hh₂ hi₀p hm hq hh₂
    rw [add_zero] at h1
    have e1 : w / w.gcd t₂ * h₂ + h₁ = h₂ + (h₁ + (w / w.gcd t₂ - 1) * h₂) := by
      obtain ⟨x, hx⟩ : ∃ x, w / w.gcd t₂ = x + 1 := ⟨w / w.gcd t₂ - 1, by omega⟩
      rw [hx, Nat.add_sub_cancel]; ring
    have e2 : (((i₀ + (p - t₁)) % p + (w / w.gcd t₂ - 1) * (w - t₂)) % w + (w - t₂)) % w =
        (i₀ + (p - t₁)) % p := by
      have h3 : (i₀ + (p - t₁)) % p < p := Nat.mod_lt _ hp0
      rw [Nat.mod_add_mod, add_assoc, show (w / w.gcd t₂ - 1) * (w - t₂) + (w - t₂) =
        (w / w.gcd t₂ - 1 + 1) * (w - t₂) by ring, Nat.sub_add_cancel (by omega),
        add_mod_eq_self_iff (by omega), dvd_mul_iff hw0, gcd_sub ht₂.le]
    have hlt : (((i₀ + (p - t₁)) % p + (w / w.gcd t₂ - 1) * (w - t₂)) % w + (w - t₂)) % w < p := by
      rw [e2]; exact Nat.mod_lt _ hp0
    rw [e1, pow_add, Perm.mul_apply, h1, u2_wid_win hw ht₁ ht₂ hh₁ hh₂ _ hlt, nar_congr]
    refine ⟨?_, rfl⟩
    rw [e2, hi₀, Nat.mod_add_mod]; congr 1; ring
  · rcases Nat.lt_or_ge k h₁ with h3 | h3
    · rw [u2_nar hw ht₁ ht₂ hh₁ hh₂ _ h3]
      exact fun h => h1.ne' h.2
    · have h4 : k = h₁ + (k - h₁) / h₂ * h₂ + (k - h₁) % h₂ := by
        have := Nat.div_add_mod (k - h₁) h₂
        rw [mul_comm] at this; omega
      have h5 : (k - h₁) / h₂ < w / w.gcd t₂ := (Nat.div_lt_iff_lt_mul hh₂).2 (by omega)
      rw [h4, u2_way hw ht₁ ht₂ hh₁ hh₂ _ hm h5 (Nat.mod_lt _ hh₂)]
      intro h
      have h6 : p + _ < p := h.1
      omega
  · rw [nar_congr, zero_mul, add_zero, Nat.mod_eq_of_lt hi, add_mod_eq_self_iff hi]
    exact and_iff_left rfl

lemma exists_mul_mod {w τ a b : ℕ} (hw : 0 < w) (h : a ≡ b [MOD w.gcd τ]) :
    ∃ q < w / w.gcd τ, (a + q * τ) % w = b % w := by
  have h1 : ((w.gcd τ : ℕ) : ℤ) ∣ (b : ℤ) - a := (Nat.modEq_iff_dvd).1 h
  obtain ⟨c, hc⟩ := h1
  have h2 := Nat.gcd_eq_gcd_ab w τ
  set M := w / w.gcd τ with hM
  have hg : 0 < w.gcd τ := Nat.gcd_pos_of_pos_left _ hw
  have hM0 : 0 < M := Nat.div_pos (Nat.le_of_dvd hw (Nat.gcd_dvd_left _ _)) hg
  have hMτ : (w : ℤ) ∣ M * τ := by
    have h3 : w ∣ M * τ := (dvd_mul_iff hw).2 dvd_rfl
    exact_mod_cast h3
  set q := ((w.gcdB τ * c) % (M : ℤ)).toNat with hq
  have hMz : (0 : ℤ) < M := by exact_mod_cast hM0
  have hq1 : (q : ℤ) = (w.gcdB τ * c) % (M : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg _ hMz.ne')
  refine ⟨q, ?_, ?_⟩
  · have := Int.emod_lt_of_pos (w.gcdB τ * c) hMz
    rw [← hq1] at this
    exact_mod_cast this
  · refine (Nat.modEq_iff_dvd).2 ?_
    push_cast
    rw [hq1, Int.emod_def]
    obtain ⟨x, hx⟩ := hMτ
    refine ⟨w.gcdA τ * c + (w.gcdB τ * c / M) * x, ?_⟩
    rw [h2] at hc
    linear_combination hc + (w.gcdB τ * c / M) * hx

/-- the vertical cycles of the wide cylinder that meet the narrow one -/
lemma per_meet {j y : ℕ} (hj : j < w) (hy : y < h₂) (hm : p < w.gcd t₂) (hjm : j % w.gcd t₂ < p) :
    minimalPeriod (u2 hw ht₁ ht₂ hh₁ hh₂) (wid hj hy) =
      p / p.gcd t₁ * (w / w.gcd t₂ * h₂ + h₁) := by
  have hw0 : 0 < w := by omega
  have hp0 : 0 < p := by omega
  set i' := j % w.gcd t₂ with hi'
  have hi : (i' + t₁) % p < p := Nat.mod_lt _ hp0
  have h1 : ((i' + t₁) % p + (p - t₁)) % p = i' := by
    rw [Nat.mod_add_mod, show i' + t₁ + (p - t₁) = i' + p by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt hjm]
  obtain ⟨q, hq, h2⟩ := exists_mul_mod (w := w) (τ := w - t₂) (a := i') (b := j) hw0 (by
    rw [gcd_sub ht₂.le]; exact Nat.mod_modEq _ _)
  rw [gcd_sub ht₂.le] at hq
  have h3 := u2_way hw ht₁ ht₂ hh₁ hh₂ hi hm hq hy
  have h4 : (wid (Nat.mod_lt (((i' + t₁) % p + (p - t₁)) % p + q * (w - t₂)) hw0) hy :
      Sq2 p w h₁ h₂) = wid hj hy := by
    rw [wid_congr]; exact ⟨by rw [h1, h2, Nat.mod_eq_of_lt hj], rfl⟩
  rw [← h4, ← h3, period_rpow_eq, per_tower hw ht₁ ht₂ hh₁ hh₂ hi hm]

lemma ncard_gap (hm : p < w.gcd t₂) :
    {z | minimalPeriod (u2 hw ht₁ ht₂ hh₁ hh₂) z = w / w.gcd t₂ * h₂}.ncard =
      w / w.gcd t₂ * h₂ * (w.gcd t₂ - p) := by
  have hw0 : 0 < w := by omega
  have hp0 : 0 < p := by omega
  have hmw : w.gcd t₂ ∣ w := Nat.gcd_dvd_left _ _
  have hM : 0 < w / w.gcd t₂ := Nat.div_pos (Nat.le_of_dvd hw0 hmw) (by omega)
  have hγ : 0 < p / p.gcd t₁ := Nat.div_pos (Nat.le_of_dvd hp0 (Nat.gcd_dvd_left _ _))
    (Nat.gcd_pos_of_pos_left _ hp0)
  have hne : p / p.gcd t₁ * (w / w.gcd t₂ * h₂ + h₁) ≠ w / w.gcd t₂ * h₂ := fun h => by
    have := Nat.le_mul_of_pos_left (w / w.gcd t₂ * h₂ + h₁) hγ
    omega
  obtain ⟨M, hMw⟩ : ∃ M, w = w.gcd t₂ * M := hmw
  have hMM : w / w.gcd t₂ = M := Nat.div_eq_of_eq_mul_right (by omega) hMw
  have hlt : ∀ (q : Fin (w / w.gcd t₂)) (c : Fin (w.gcd t₂ - p)), p + c.1 + w.gcd t₂ * q.1 < w := by
    intro q c
    have h1 : q.1 < M := hMM ▸ q.2
    have h2 := c.2
    calc p + c.1 + w.gcd t₂ * q.1 < w.gcd t₂ + w.gcd t₂ * q.1 := by omega
      _ = w.gcd t₂ * (q.1 + 1) := by ring
      _ ≤ w.gcd t₂ * M := Nat.mul_le_mul_left _ h1
      _ = w := hMw.symm
  have h1 : {z | minimalPeriod (u2 hw ht₁ ht₂ hh₁ hh₂) z = w / w.gcd t₂ * h₂} =
      (fun x : Fin (w / w.gcd t₂) × Fin h₂ × Fin (w.gcd t₂ - p) =>
        (wid (hlt x.1 x.2.2) x.2.1.2 : Sq2 p w h₁ h₂)) '' univ := by
    ext z
    simp only [mem_ofPred_eq, image_univ, mem_range, Prod.exists]
    constructor
    · intro h
      rcases sq_cases z with ⟨i, y, hi, hy, rfl⟩ | ⟨j, y, hj, hy, rfl⟩
      · rw [← u2_nar hw ht₁ ht₂ hh₁ hh₂ hi hy, period_rpow_eq,
          per_tower hw ht₁ ht₂ hh₁ hh₂ hi hm] at h
        exact absurd h hne
      · have hjm : p ≤ j % w.gcd t₂ := by
          by_contra hcon
          rw [per_meet hw ht₁ ht₂ hh₁ hh₂ hj hy hm (by omega)] at h
          exact hne h
        have h2 := Nat.mod_lt j (show 0 < w.gcd t₂ by omega)
        refine ⟨⟨j / w.gcd t₂, ?_⟩, ⟨y, hy⟩, ⟨j % w.gcd t₂ - p, by omega⟩, ?_⟩
        · rw [hMM]
          exact (Nat.div_lt_iff_lt_mul (by omega)).2 (by rw [mul_comm, ← hMw]; exact hj)
        · rw [wid_congr]
          refine ⟨?_, rfl⟩
          have := Nat.mod_add_div j (w.gcd t₂)
          dsimp only
          omega
    · rintro ⟨q, y, c, rfl⟩
      refine per_gap hw ht₁ ht₂ hh₁ hh₂ _ _ ?_
      have h2 := c.2
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
      omega
  rw [h1, ncard_image_of_injective _ fun a b h => ?_, ncard_univ, Nat.card_prod, Nat.card_prod,
    Nat.card_fin, Nat.card_fin, Nat.card_fin, mul_assoc]
  obtain ⟨h2, h3⟩ := wid_congr.1 h
  have ha := a.2.2.2
  have hb := b.2.2.2
  have h4 : p + a.2.2.1 = p + b.2.2.1 := by
    have := congrArg (· % w.gcd t₂) h2
    simp only [Nat.add_mul_mod_self_left] at this
    rwa [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
  have h5 : a.1.1 = b.1.1 := by
    have h6 : w.gcd t₂ * a.1.1 = w.gcd t₂ * b.1.1 := by omega
    exact Nat.eq_of_mul_eq_mul_left (by omega) h6
  exact Prod.ext (Fin.ext h5) (Prod.ext (Fin.ext h3) (Fin.ext (by omega)))

/-! ## The quarter turn -/

lemma turn_ofFin {ι : Type} [Finite ι] {r u : Perm ι} (h : IsH2 r u) :
    turn (ofFin h) = ofFin h.turn := by
  let _ := Fintype.ofFinite ι
  exact (mk_eq_ofFin h.turn (e := Fintype.equivFin ι) (conj_equivFin r u).turn).symm

lemma shear_ofFin {ι : Type} [Finite ι] {r u : Perm ι} (h : IsH2 r u) :
    shear (ofFin h) = ofFin h.shear := by
  let _ := Fintype.ofFinite ι
  exact (mk_eq_ofFin h.shear (e := Fintype.equivFin ι) (conj_equivFin r u).shear).symm

/-- **the quarter turn of a two-cylinder surface** whose twist `t₂` has `gcd(w, t₂) > p` -/
theorem turn_S2 (hp : 0 < p) (hm : p < w.gcd t₂) :
    ∃ (hP : 0 < w / w.gcd t₂ * h₂)
      (hPQ : w / w.gcd t₂ * h₂ < p / p.gcd t₁ * (w / w.gcd t₂ * h₂ + h₁))
      (t₁' t₂' : ℕ) (ht₁' : t₁' < w / w.gcd t₂ * h₂)
      (ht₂' : t₂' < p / p.gcd t₁ * (w / w.gcd t₂ * h₂ + h₁))
      (hk₁ : 0 < w.gcd t₂ - p) (hk₂ : 0 < p.gcd t₁),
      turn (S2 hp hw ht₁ ht₂ hh₁ hh₂) = S2 hP hPQ ht₁' ht₂' hk₁ hk₂ := by
  have hw0 : 0 < w := by omega
  have hmw : w.gcd t₂ ∣ w := Nat.gcd_dvd_left _ _
  have hM : 0 < w / w.gcd t₂ := Nat.div_pos (Nat.le_of_dvd hw0 hmw) (by omega)
  have hγ : 0 < p / p.gcd t₁ := Nat.div_pos (Nat.le_of_dvd hp (Nat.gcd_dvd_left _ _))
    (Nat.gcd_pos_of_pos_left _ hp)
  have hP : 0 < w / w.gcd t₂ * h₂ := Nat.mul_pos hM hh₂
  have hPQ : w / w.gcd t₂ * h₂ < p / p.gcd t₁ * (w / w.gcd t₂ * h₂ + h₁) := by
    have := Nat.le_mul_of_pos_left (w / w.gcd t₂ * h₂ + h₁) hγ
    omega
  have hk₁ : 0 < w.gcd t₂ - p := by omega
  have hk₂ : 0 < p.gcd t₁ := Nat.gcd_pos_of_pos_left _ hp
  have hper : ∀ z, minimalPeriod ⇑(u2 hw ht₁ ht₂ hh₁ hh₂)⁻¹ z = w / w.gcd t₂ * h₂ ∨
      minimalPeriod ⇑(u2 hw ht₁ ht₂ hh₁ hh₂)⁻¹ z =
        p / p.gcd t₁ * (w / w.gcd t₂ * h₂ + h₁) := fun z => by
    rw [mp_inv]
    rcases sq_cases z with ⟨i, y, hi, hy, rfl⟩ | ⟨j, y, hj, hy, rfl⟩
    · rw [← u2_nar hw ht₁ ht₂ hh₁ hh₂ hi hy, period_rpow_eq]
      exact Or.inr (per_tower hw ht₁ ht₂ hh₁ hh₂ hi hm)
    · rcases Nat.lt_or_ge (j % w.gcd t₂) p with h | h
      · exact Or.inr (per_meet hw ht₁ ht₂ hh₁ hh₂ hj hy hm h)
      · exact Or.inl (per_gap hw ht₁ ht₂ hh₁ hh₂ hj hy h)
  have hcnt : {z | minimalPeriod ⇑(u2 hw ht₁ ht₂ hh₁ hh₂)⁻¹ z = w / w.gcd t₂ * h₂}.ncard =
      w / w.gcd t₂ * h₂ * (w.gcd t₂ - p) := by
    simp_rw [mp_inv]
    exact ncard_gap hw ht₁ ht₂ hh₁ hh₂ hm
  have hcard : Nat.card (Sq2 p w h₁ h₂) = w / w.gcd t₂ * h₂ * (w.gcd t₂ - p) +
      p / p.gcd t₁ * (w / w.gcd t₂ * h₂ + h₁) * p.gcd t₁ := by
    rw [card_Sq2]
    obtain ⟨x, hx⟩ : p.gcd t₁ ∣ p := Nat.gcd_dvd_left _ _
    have e1 : p / p.gcd t₁ * p.gcd t₁ = p := Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
    have e2 : w / w.gcd t₂ * w.gcd t₂ = w := Nat.div_mul_cancel hmw
    obtain ⟨c, hc⟩ : ∃ c, w.gcd t₂ = p + c := ⟨w.gcd t₂ - p, by omega⟩
    have e3 : w.gcd t₂ - p = c := by omega
    rw [e3]
    calc p * h₁ + w * h₂ = p * h₁ + (w / w.gcd t₂ * w.gcd t₂) * h₂ := by rw [e2]
      _ = p * h₁ + (w / w.gcd t₂ * (p + c)) * h₂ := by rw [← hc]
      _ = w / w.gcd t₂ * h₂ * c + (p / p.gcd t₁ * p.gcd t₁) * (w / w.gcd t₂ * h₂ + h₁) := by
          rw [e1]; ring
      _ = _ := by ring
  obtain ⟨t₁', t₂', h1, h2, h3⟩ :=
    eq_S2_of_periods (isH2_2 hp hw ht₁ ht₂ hh₁ hh₂).turn hPQ hk₁ hk₂ hP hper hcnt hcard
  refine ⟨hP, hPQ, t₁', t₂', h1, h2, hk₁, hk₂, ?_⟩
  rw [S2, turn_ofFin, h3]

end Vertical

end Sq
end RationalBilliards
