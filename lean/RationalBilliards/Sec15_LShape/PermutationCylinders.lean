/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec15_LShape.EnlargedPrimitive

/-!
# Section 15.2: horizontal cylinders of a pair of permutations

A square-tiled surface is a pair `(r, u)` of permutations. The squares in a row whose lower side
meets the zero are the bottom rows of the horizontal cylinders; the first return of `u` to these
rows gives the heights and the gluing, commutes with `r` except at the zero (`Sq.fr_r_iff`), and
the surface is the suspension of it (`Sq.conj_susp`).
-/

open Set Function Equiv

namespace RationalBilliards
namespace Sq

/-! ## The first return -/

section Ret

variable {ι : Type} {r u : Perm ι}

lemma not_sing_ru (z : ι) : ¬ Sing r u (r (u z)) ↔ u (r z) = r (u z) := by
  unfold Sing
  rw [not_not, ia, ia, Perm.eq_inv_iff_eq]
  constructor
  · intro h; rw [h, ai]
  · intro h; rw [← h, ia]

lemma not_sing_ur (z : ι) : ¬ Sing r u (u (r z)) ↔ u (r z) = r (u z) := by
  unfold Sing
  rw [not_not, ia, ia, Perm.inv_eq_iff_eq, Perm.inv_eq_iff_eq]

lemma Sing.low {j : ι} (h : Sing r u j) : Low r u j := ⟨0, h⟩

variable [Finite ι]

lemma low_r (j : ι) : Low r u (r j) ↔ Low r u j := by
  constructor
  · rintro ⟨k, hk⟩
    exact ⟨k + 1, by rwa [pow_succ, Perm.mul_apply]⟩
  · rintro ⟨k, hk⟩
    obtain ⟨P, hP, h1⟩ := exists_pow_one r
    refine ⟨k + P - 1, ?_⟩
    have : (r ^ (k + P - 1)) (r j) = (r ^ k) j := by
      rw [← Perm.mul_apply, ← pow_succ, show k + P - 1 + 1 = k + P by omega, pow_add, h1, mul_one]
    rwa [this]

lemma low_rpow (j : ι) (k : ℕ) : Low r u ((r ^ k) j) ↔ Low r u j := by
  induction k with
  | zero => rfl
  | succ k ih => rw [pow_succ', Perm.mul_apply, low_r, ih]

variable (r u) in
/-- the first return time to the bottom rows: the height of the cylinder -/
noncomputable def ret (j : ι) : ℕ := sInf {k | 0 < k ∧ Low r u ((u ^ k) j)}

variable (r u) in
/-- the first return to the bottom rows -/
noncomputable def fr (j : ι) : ι := (u ^ ret r u j) j

lemma ret_spec {j : ι} (h : Low r u j) : 0 < ret r u j ∧ Low r u (fr r u j) := by
  obtain ⟨P, hP, h1⟩ := exists_pow_one u
  exact Nat.sInf_mem (s := {k | 0 < k ∧ Low r u ((u ^ k) j)}) ⟨P, hP, by rw [h1]; exact h⟩

omit [Finite ι] in
lemma ret_min {j : ι} {y : ℕ} (h0 : 0 < y) (h : y < ret r u j) : ¬ Low r u ((u ^ y) j) :=
  fun h1 => Nat.notMem_of_lt_sInf h ⟨h0, h1⟩

omit [Finite ι] in
lemma ret_eq {j : ι} {k : ℕ} (h0 : 0 < k) (h1 : Low r u ((u ^ k) j))
    (h2 : ∀ y, 0 < y → y < k → ¬ Low r u ((u ^ y) j)) : ret r u j = k := by
  refine le_antisymm (Nat.sInf_le ⟨h0, h1⟩) (le_csInf ⟨k, h0, h1⟩ fun y hy => ?_)
  by_contra hlt
  exact h2 y hy.1 (by omega) hy.2

lemma upow_r {j : ι} : ∀ {y : ℕ}, y < ret r u j → (u ^ y) (r j) = r ((u ^ y) j) := by
  intro y
  induction y with
  | zero => intro _; rfl
  | succ y ih =>
    intro hy
    rw [pow_succ', Perm.mul_apply, Perm.mul_apply, ih (by omega)]
    refine (not_sing_ru _).1 fun hs => ret_min (by omega) hy ?_
    rw [pow_succ', Perm.mul_apply]
    exact (low_r _).1 hs.low

omit [Finite ι] in
lemma upow_pred {n : ℕ} (hn : 0 < n) (z : ι) : u ((u ^ (n - 1)) z) = (u ^ n) z := by
  rw [← Perm.mul_apply, ← pow_succ', Nat.sub_add_cancel hn]

lemma upow_ret {j : ι} (h : Low r u j) : fr r u j = u ((u ^ (ret r u j - 1)) j) := by
  have := (ret_spec h).1
  rw [← Perm.mul_apply, ← pow_succ', Nat.sub_add_cancel this]; rfl

lemma ret_r {j : ι} (h : Low r u j) : ret r u (r j) = ret r u j := by
  have h0 := (ret_spec h).1
  refine ret_eq h0 ?_ fun y hy hy' => ?_
  · have h1 : (u ^ ret r u j) (r j) = u (r ((u ^ (ret r u j - 1)) j)) := by
      rw [← upow_r (by omega), upow_pred h0]
    rw [h1]
    by_contra hcon
    have h2 := (not_sing_ur _).1 fun hs => hcon hs.low
    rw [h2, low_r, ← upow_ret h] at hcon
    exact hcon (ret_spec h).2
  · rw [upow_r hy', low_r]; exact ret_min hy hy'

lemma ret_rpow {j : ι} (h : Low r u j) (k : ℕ) : ret r u ((r ^ k) j) = ret r u j := by
  induction k with
  | zero => rfl
  | succ k ih => rw [pow_succ', Perm.mul_apply, ret_r ((low_rpow j k).2 h), ih]

lemma fr_r_eq {j : ι} (h : Low r u j) :
    fr r u (r j) = u (r ((u ^ (ret r u j - 1)) j)) := by
  have h0 := (ret_spec h).1
  unfold fr
  rw [ret_r h, ← upow_r (by omega), upow_pred h0]

/-- **the first return commutes with `r` except at the zero** -/
lemma fr_r_iff {j : ι} (h : Low r u j) :
    ¬ Sing r u (r (fr r u j)) ↔ fr r u (r j) = r (fr r u j) := by
  rw [fr_r_eq h, upow_ret h]; exact not_sing_ru _

lemma fr_r_iff' {j : ι} (h : Low r u j) :
    ¬ Sing r u (fr r u (r j)) ↔ fr r u (r j) = r (fr r u j) := by
  rw [fr_r_eq h, upow_ret h]; exact not_sing_ur _

lemma fr_inj {j j' : ι} (h : Low r u j) (h' : Low r u j') (e : fr r u j = fr r u j') : j = j' := by
  have key : ∀ {j j' : ι}, Low r u j → Low r u j' → fr r u j = fr r u j' →
      ret r u j ≤ ret r u j' → j = j' := by
    intro j j' h h' e hle
    have h1 : j = (u ^ (ret r u j' - ret r u j)) j' := by
      refine (u ^ ret r u j).injective ?_
      rw [← Perm.mul_apply, ← pow_add, Nat.add_sub_cancel' hle]; exact e
    rcases Nat.eq_zero_or_pos (ret r u j' - ret r u j) with h2 | h2
    · rw [h2] at h1; exact h1
    · refine absurd h (h1 ▸ ret_min h2 ?_)
      have := (ret_spec h).1; omega
  rcases le_total (ret r u j) (ret r u j') with h1 | h1
  · exact key h h' e h1
  · exact (key h' h e.symm h1).symm

lemma fr_surj {j' : ι} (h' : Low r u j') : ∃ j, Low r u j ∧ fr r u j = j' := by
  let f : {j // Low r u j} → {j // Low r u j} := fun j => ⟨fr r u j.1, (ret_spec j.2).2⟩
  have hf : Injective f := fun a b hab => Subtype.ext (fr_inj a.2 b.2 (congrArg Subtype.val hab))
  obtain ⟨⟨j, hj⟩, h1⟩ := (Finite.injective_iff_surjective.1 hf) ⟨j', h'⟩
  exact ⟨j, hj, congrArg Subtype.val h1⟩

/-- the first return along a piece of a row without zero -/
lemma fr_rpow {j : ι} (h : Low r u j) : ∀ {k : ℕ},
    (∀ i, 0 < i → i ≤ k → ¬ Sing r u ((r ^ i) (fr r u j))) →
      fr r u ((r ^ k) j) = (r ^ k) (fr r u j) := by
  intro k
  induction k with
  | zero => intro _; rfl
  | succ k ih =>
    intro hk
    have h1 := ih fun i hi hi' => hk i hi (by omega)
    have h2 := hk (k + 1) (by omega) le_rfl
    rw [pow_succ', Perm.mul_apply, ← h1] at h2
    rw [pow_succ', Perm.mul_apply, Perm.mul_apply, (fr_r_iff ((low_rpow j k).2 h)).1 h2, h1]

/-! ### The horizontal saddle connections -/

omit [Finite ι] in
lemma gap_min {j : ι} {y : ℕ} (h0 : 0 < y) (h : y < gap r u j) : ¬ Sing r u ((r ^ y) j) :=
  fun h1 => Nat.notMem_of_lt_sInf h ⟨h0, h1⟩

omit [Finite ι] in
lemma gap_of {j : ι} {k : ℕ} (h0 : 0 < k) (h1 : Sing r u ((r ^ k) j))
    (h2 : ∀ y, 0 < y → y < k → ¬ Sing r u ((r ^ y) j)) : gap r u j = k := by
  refine le_antisymm (Nat.sInf_le ⟨h0, h1⟩) (le_csInf ⟨k, h0, h1⟩ fun y hy => ?_)
  by_contra hlt
  exact h2 y hy.1 (by omega) hy.2

lemma period_pos (j : ι) : 0 < minimalPeriod r j := by
  obtain ⟨P, hP, h1⟩ := exists_pow_one r
  exact IsPeriodicPt.minimalPeriod_pos hP (x := j) (by
    change r^[P] j = j; rw [← Perm.coe_pow, h1]; rfl)

omit [Finite ι] in
lemma rpow_period (j : ι) : (r ^ minimalPeriod r j) j = j := by
  rw [Perm.coe_pow]; exact isPeriodicPt_minimalPeriod r j

omit [Finite ι] in
lemma period_le {j : ι} {k : ℕ} (hk : 0 < k) (h : (r ^ k) j = j) : minimalPeriod r j ≤ k :=
  IsPeriodicPt.minimalPeriod_le hk (by change r^[k] j = j; rwa [← Perm.coe_pow])

omit [Finite ι] in
lemma period_of {j : ι} {k : ℕ} (hk : 0 < k) (h : (r ^ k) j = j)
    (h2 : ∀ y, 0 < y → y < k → (r ^ y) j ≠ j) : minimalPeriod r j = k := by
  refine le_antisymm (period_le hk h) ?_
  by_contra hlt
  refine h2 (minimalPeriod r j) ?_ (by omega) (rpow_period j)
  exact IsPeriodicPt.minimalPeriod_pos hk (x := j) (by change r^[k] j = j; rwa [← Perm.coe_pow])

omit [Finite ι] in
/-- the squares of a row -/
lemma rpow_inj {j : ι} {k k' : ℕ} (hk : k < minimalPeriod r j) (hk' : k' < minimalPeriod r j)
    (h : (r ^ k) j = (r ^ k') j) : k = k' := by
  have key : ∀ {k k' : ℕ}, k ≤ k' → k' < minimalPeriod r j → (r ^ k) j = (r ^ k') j → k = k' := by
    intro k k' hle hk' h
    by_contra hne
    have h1 : (r ^ (k' - k)) j = j := by
      refine (r ^ k).injective ?_
      rw [← Perm.mul_apply, ← pow_add, Nat.add_sub_cancel' hle]; exact h.symm
    have := period_le (by omega) h1
    omega
  rcases le_total k k' with h1 | h1
  · exact key h1 hk' h
  · exact (key h1 hk h.symm).symm

omit [Finite ι] in
lemma period_rpow_eq (j : ι) (k : ℕ) : minimalPeriod r ((r ^ k) j) = minimalPeriod r j := by
  have hr : ∀ j, minimalPeriod r (r j) = minimalPeriod r j := fun j => by
    have h1 : ∀ m, IsPeriodicPt r m (r j) ↔ IsPeriodicPt r m j := fun m => by
      unfold IsPeriodicPt IsFixedPt
      rw [← iterate_succ_apply, iterate_succ_apply', r.injective.eq_iff]
    refine Nat.dvd_antisymm ?_ ?_
    · exact ((h1 _).2 (isPeriodicPt_minimalPeriod r j)).minimalPeriod_dvd
    · exact ((h1 _).1 (isPeriodicPt_minimalPeriod r (r j))).minimalPeriod_dvd
  induction k with
  | zero => rfl
  | succ k ih => rw [pow_succ', Perm.mul_apply, hr, ih]

end Ret

/-! ## Suspensions -/

section Susp

variable {B : Type} (R T : Perm B) (ht : B → ℕ) (h0 : ∀ b, 0 < ht b) (hR : ∀ b, ht (R b) = ht b)

/-- the squares of the suspension -/
abbrev SSq (ht : B → ℕ) : Type := {p : B × ℕ // p.2 < ht p.1}

include hR in
lemma ht_inv (b : B) : ht (R⁻¹ b) = ht b := by rw [← hR (R⁻¹ b), ai]

/-- right -/
def rS : Perm (SSq ht) where
  toFun p := ⟨(R p.1.1, p.1.2), by simpa [hR] using p.2⟩
  invFun p := ⟨(R⁻¹ p.1.1, p.1.2), by rw [ht_inv R ht hR]; exact p.2⟩
  left_inv p := by ext <;> simp
  right_inv p := by ext <;> simp

/-- up: the top row is glued to the bottom rows by `T` -/
def uS : Perm (SSq ht) where
  toFun p := if h : p.1.2 + 1 < ht p.1.1 then ⟨(p.1.1, p.1.2 + 1), h⟩ else ⟨(T p.1.1, 0), h0 _⟩
  invFun p := if p.1.2 = 0 then ⟨(T⁻¹ p.1.1, ht (T⁻¹ p.1.1) - 1), by
      have := h0 (T⁻¹ p.1.1)
      simp; omega⟩
    else ⟨(p.1.1, p.1.2 - 1), by have := p.2; simp; omega⟩
  left_inv p := by
    obtain ⟨⟨b, y⟩, hy⟩ := p
    dsimp only at hy ⊢
    by_cases h : y + 1 < ht b
    · simp [h]
    · simp only [h, dite_false, ite_true, ia]
      exact Subtype.ext (Prod.ext rfl (by dsimp only; omega))
  right_inv p := by
    obtain ⟨⟨b, y⟩, hy⟩ := p
    dsimp only at hy ⊢
    have := h0 (T⁻¹ b)
    by_cases h : y = 0
    · subst h
      simp only [ite_true]
      rw [dite_eq_right (by omega)]
      exact Subtype.ext (Prod.ext (ai T b) rfl)
    · simp only [h, ite_false]
      rw [dite_eq_left (by omega)]
      exact Subtype.ext (Prod.ext rfl (by dsimp only; omega))

variable {ht}

variable (ht)

lemma rS_pow (b : B) {y : ℕ} (hy : y < ht b) (k : ℕ) :
    ((rS R ht hR ^ k) ⟨(b, y), hy⟩).1 = ((R ^ k) b, y) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ', Perm.mul_apply, pow_succ', Perm.mul_apply]
    change (R _, _) = _
    rw [ih]

lemma uS_pow (b : B) {y : ℕ} (hy : y < ht b) :
    (uS T ht h0 ^ y) ⟨(b, 0), h0 b⟩ = ⟨(b, y), hy⟩ := by
  induction y with
  | zero => rfl
  | succ y ih =>
    rw [pow_succ', Perm.mul_apply, ih (by omega)]
    exact dite_eq_left hy

lemma uS_pow_ht (b : B) : (uS T ht h0 ^ ht b) ⟨(b, 0), h0 b⟩ = ⟨(T b, 0), h0 _⟩ := by
  have h1 := h0 b
  have : ht b = (ht b - 1) + 1 := by omega
  rw [this, pow_succ', Perm.mul_apply, uS_pow T ht h0 b (y := ht b - 1) (by omega)]
  exact dite_eq_right (by dsimp only; omega)

lemma sing_S (b : B) {y : ℕ} (hy : y < ht b) :
    Sing (rS R ht hR) (uS T ht h0) ⟨(b, y), hy⟩ ↔ y = 0 ∧ Sing R T b := by
  have hr : ∀ (b : B) {y : ℕ} (hy : y < ht b), (rS R ht hR)⁻¹ ⟨(b, y), hy⟩ =
      ⟨(R⁻¹ b, y), by rw [ht_inv R ht hR]; exact hy⟩ := fun _ _ _ => rfl
  have hu0 : ∀ (b : B) (hy : 0 < ht b), (uS T ht h0)⁻¹ ⟨(b, 0), hy⟩ =
      ⟨(T⁻¹ b, ht (T⁻¹ b) - 1), by have := h0 (T⁻¹ b); simp; omega⟩ := fun _ _ => rfl
  have hu1 : ∀ (b : B) {y : ℕ} (hy : y + 1 < ht b), (uS T ht h0)⁻¹ ⟨(b, y + 1), hy⟩ =
      ⟨(b, y), (Nat.lt_succ_self y).trans hy⟩ := fun _ _ _ => rfl
  unfold Sing
  cases y with
  | zero =>
    rw [hr, hu0, hu0, hr]
    simp only [true_and]
    refine not_congr ⟨fun h => congrArg (fun p => p.1.1) h, fun h => ?_⟩
    refine Subtype.ext (Prod.ext h ?_)
    change ht _ - 1 = ht _ - 1
    rw [h, ht_inv R ht hR]
  | succ y =>
    rw [hr, hu1, hu1, hr]; simp

lemma low_S (b : B) {y : ℕ} (hy : y < ht b) :
    Low (rS R ht hR) (uS T ht h0) ⟨(b, y), hy⟩ ↔ y = 0 ∧ Low R T b := by
  unfold Low
  have h1 : ∀ k, Sing (rS R ht hR) (uS T ht h0) ((rS R ht hR ^ k) ⟨(b, y), hy⟩) ↔
      y = 0 ∧ Sing R T ((R ^ k) b) := fun k => by
    have h2 := rS_pow R ht hR b hy k
    have h3 : (rS R ht hR ^ k) ⟨(b, y), hy⟩ = ⟨((R ^ k) b, y), by
      have := ((rS R ht hR ^ k) ⟨(b, y), hy⟩).2; rw [h2] at this; exact this⟩ := Subtype.ext h2
    rw [h3, sing_S]
  simp only [h1]
  exact exists_and_left

lemma walk_S {b b' : B} {v : ℤ × ℤ} (h : Walk R T b b' v) :
    ∃ v', Walk (rS R ht hR) (uS T ht h0) ⟨(b, 0), h0 b⟩ ⟨(b', 0), h0 b'⟩ v' := by
  have hu : ∀ b, ∃ v', Walk (rS R ht hR) (uS T ht h0) ⟨(b, 0), h0 b⟩ ⟨(T b, 0), h0 _⟩ v' :=
    fun b => ⟨_, uS_pow_ht T ht h0 b ▸ walk_upow (r := rS R ht hR) _ (ht b)⟩
  induction h with
  | refl => exact ⟨_, Walk.refl⟩
  | right _ ih => obtain ⟨v', ih⟩ := ih; exact ⟨_, ih.right⟩
  | left _ ih => obtain ⟨v', ih⟩ := ih; exact ⟨_, ih.left⟩
  | @up j v _ ih => obtain ⟨v', ih⟩ := ih; obtain ⟨w, hw⟩ := hu j; exact ⟨_, ih.trans hw⟩
  | @down j v _ ih =>
    obtain ⟨v', ih⟩ := ih
    obtain ⟨w, hw⟩ := hu (T⁻¹ j)
    simp only [ai] at hw
    exact ⟨_, ih.trans hw.symm⟩

lemma isH2_S (hc : ∀ b b', ∃ v, Walk R T b b' v) (h3 : {b | Sing R T b}.ncard = 3) :
    IsH2 (rS R ht hR) (uS T ht h0) := by
  constructor
  · rintro ⟨⟨b, y⟩, hy⟩ ⟨⟨b', y'⟩, hy'⟩
    have e1 := walk_upow (r := rS R ht hR) (u := uS T ht h0) ⟨(b, 0), h0 b⟩ y
    have e2 := walk_upow (r := rS R ht hR) (u := uS T ht h0) ⟨(b', 0), h0 b'⟩ y'
    rw [uS_pow T ht h0 b hy] at e1
    rw [uS_pow T ht h0 b' hy'] at e2
    obtain ⟨v, hv⟩ := hc b b'
    obtain ⟨v', hv'⟩ := walk_S R T ht h0 hR hv
    exact ⟨_, (e1.symm.trans hv').trans e2⟩
  · rw [← h3]
    have : {p | Sing (rS R ht hR) (uS T ht h0) p} =
        (fun b => (⟨(b, 0), h0 b⟩ : SSq ht)) '' {b | Sing R T b} := by
      ext ⟨⟨b, y⟩, hy⟩
      simp only [mem_image, Set.mem_ofPred_eq, sing_S]
      constructor
      · rintro ⟨rfl, h⟩; exact ⟨b, h, rfl⟩
      · rintro ⟨b', h, h'⟩
        have h2 := congrArg (fun p : SSq ht => p.1) h'
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj h2
        exact ⟨rfl, h⟩
    rw [this]
    refine ncard_image_of_injective _ fun b b' h => ?_
    exact congrArg (fun p : SSq ht => p.1.1) h

/-- **a surface is the suspension of its first return map** -/
theorem conj_susp {ι : Type} [Finite ι] {r u : Perm ι} (h2 : IsH2 r u) {φ : B → ι}
    (hinj : Injective φ) (hφR : ∀ b, φ (R b) = r (φ b)) (hφT : ∀ b, φ (T b) = fr r u (φ b))
    (hh : ∀ b, ret r u (φ b) = ht b) (hlow : ∀ b, Low r u (φ b))
    (hsur : ∀ j, Low r u j → ∃ b, φ b = j) :
    ∃ e : SSq ht ≃ ι, Conj (rS R ht hR) (uS T ht h0) r u e := by
  let f : SSq ht → ι := fun p => (u ^ p.1.2) (φ p.1.1)
  have hfr : ∀ p, f (rS R ht hR p) = r (f p) := by
    rintro ⟨⟨b, y⟩, hy⟩
    change (u ^ y) (φ (R b)) = r ((u ^ y) (φ b))
    rw [hφR, upow_r (by rw [hh]; exact hy)]
  have hfu : ∀ p, f (uS T ht h0 p) = u (f p) := by
    rintro ⟨⟨b, y⟩, hy⟩
    dsimp only at hy
    by_cases h : y + 1 < ht b
    · have : uS T ht h0 ⟨(b, y), hy⟩ = ⟨(b, y + 1), h⟩ := dite_eq_left h
      rw [this]
      change (u ^ (y + 1)) (φ b) = u ((u ^ y) (φ b))
      rw [pow_succ', Perm.mul_apply]
    · have : uS T ht h0 ⟨(b, y), hy⟩ = ⟨(T b, 0), h0 _⟩ := dite_eq_right h
      rw [this]
      change φ (T b) = u ((u ^ y) (φ b))
      rw [hφT, ← Perm.mul_apply, ← pow_succ', show y + 1 = ret r u (φ b) by rw [hh]; omega]; rfl
  have hfi : Injective f := by
    have key : ∀ (b b' : B) (y y' : ℕ), y < ht b → y' < ht b' → y ≤ y' →
        (u ^ y) (φ b) = (u ^ y') (φ b') → b = b' ∧ y = y' := by
      intro b b' y y' hy hy' hle h
      have h1 : φ b = (u ^ (y' - y)) (φ b') := by
        refine (u ^ y).injective ?_
        rw [← Perm.mul_apply, ← pow_add, Nat.add_sub_cancel' hle]; exact h
      rcases Nat.eq_zero_or_pos (y' - y) with h3 | h3
      · rw [h3] at h1; exact ⟨hinj h1, by omega⟩
      · exact absurd (hlow b) (h1 ▸ ret_min h3 (by rw [hh]; omega))
    rintro ⟨⟨b, y⟩, hy⟩ ⟨⟨b', y'⟩, hy'⟩ h
    rcases le_total y y' with h1 | h1
    · obtain ⟨rfl, rfl⟩ := key b b' y y' hy hy' h1 h; rfl
    · obtain ⟨rfl, rfl⟩ := key b' b y' y hy' hy h1 h.symm; rfl
  -- the image is closed under the four moves
  have hfr' : ∀ p, f ((rS R ht hR)⁻¹ p) = r⁻¹ (f p) := fun p => by
    rw [Perm.eq_inv_iff_eq, ← hfr, ai]
  have hfu' : ∀ p, f ((uS T ht h0)⁻¹ p) = u⁻¹ (f p) := fun p => by
    rw [Perm.eq_inv_iff_eq, ← hfu, ai]
  have hfs : Surjective f := by
    intro z
    obtain ⟨o, ho⟩ := h2.exists_sing
    obtain ⟨b, hb⟩ := hsur o ho.low
    obtain ⟨v, hv⟩ := h2.1 o z
    induction hv with
    | refl => exact ⟨⟨(b, 0), h0 b⟩, hb⟩
    | right _ ih => obtain ⟨p, rfl⟩ := ih; exact ⟨_, hfr p⟩
    | left _ ih => obtain ⟨p, rfl⟩ := ih; exact ⟨_, hfr' p⟩
    | up _ ih => obtain ⟨p, rfl⟩ := ih; exact ⟨_, hfu p⟩
    | down _ ih => obtain ⟨p, rfl⟩ := ih; exact ⟨_, hfu' p⟩
  exact ⟨Equiv.ofBijective f ⟨hfi, hfs⟩, hfr, hfu⟩

lemma card_S [Fintype B] [Fintype (SSq ht)] : Fintype.card (SSq ht) = ∑ b, ht b := by
  let e : SSq ht ≃ Σ b, Fin (ht b) :=
    { toFun := fun p => ⟨p.1.1, ⟨p.1.2, p.2⟩⟩
      invFun := fun q => ⟨(q.1, q.2.1), q.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Fintype.card_congr e, Fintype.card_sigma]
  simp

instance [Finite B] : Finite (SSq ht) := by
  have : Injective (fun p : SSq ht => (⟨p.1.1, ⟨p.1.2, p.2⟩⟩ : Σ b, Fin (ht b))) := by
    rintro ⟨⟨b, y⟩, hy⟩ ⟨⟨b', y'⟩, hy'⟩ h
    obtain ⟨rfl, h2⟩ := Sigma.mk.inj h
    obtain rfl := congrArg Fin.val (eq_of_heq h2)
    rfl
  exact Finite.of_injective _ this

end Susp

end Sq
end RationalBilliards
