/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Data.Int.GCD
import Mathlib.Tactic

/-!
# Construction of a stratum, 6: integral matrices of finite order congruent to one modulo three

`eq_one_of_pow` (Minkowski): an integral matrix `A ≡ 1` modulo `3` with `A ^ k = 1`, `k ≥ 1`, is
`1`.  It is used for the level structure (tex, Section 1.7: "a finite manifold cover given by a
level structure"): an automorphism of a translation surface that is trivial on the relative homology
modulo `3` is trivial on the relative homology.

No `sorry`, no axiom.
-/

namespace RationalBilliards
namespace Sat19

variable {d : ℕ} {X : Matrix (Fin d) (Fin d) ℤ}

/-- (D) all entries are divisible by `n` -/
def Dv (n : ℤ) (X : Matrix (Fin d) (Fin d) ℤ) : Prop := ∀ i j, n ∣ X i j

lemma Dv.exists {n : ℤ} (h : Dv n X) : ∃ Y : Matrix (Fin d) (Fin d) ℤ, X = n • Y := by
  choose Y hY using h
  exact ⟨Y, by ext i j; exact hY i j⟩

lemma dv_smul (n : ℤ) (Y : Matrix (Fin d) (Fin d) ℤ) : Dv n (n • Y) := fun i j => ⟨Y i j, rfl⟩

/-- the expansion to second order -/
lemma pow_expand (X : Matrix (Fin d) (Fin d) ℤ) (k : ℕ) :
    ∃ Z : Matrix (Fin d) (Fin d) ℤ, (1 + X) ^ k = 1 + (k : ℤ) • X + X * X * Z := by
  induction k with
  | zero => exact ⟨0, by simp⟩
  | succ k ih =>
    obtain ⟨Z, hZ⟩ := ih
    refine ⟨(k : ℤ) • 1 + Z * (1 + X), ?_⟩
    rw [pow_succ, hZ]
    push_cast
    simp only [mul_add, add_mul, mul_one, one_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_assoc, add_smul, one_smul]
    abel

/-- one more power of three, for an exponent prime to three -/
lemma step_coprime {t k : ℕ} (ht : 1 ≤ t) (hk : ¬ 3 ∣ k) (h : Dv (3 ^ t) X)
    (hX : (1 + X) ^ k = 1) : Dv (3 ^ (t + 1)) X := by
  obtain ⟨Y, rfl⟩ := h.exists
  obtain ⟨Z, hZ⟩ := pow_expand ((3 : ℤ) ^ t • Y) k
  rw [hX] at hZ
  intro i j
  have h1 := congrFun (congrFun hZ i) j
  have h2 : (((3 : ℤ) ^ t • Y) * ((3 : ℤ) ^ t • Y) * Z) i j =
      (3 : ℤ) ^ t * ((3 : ℤ) ^ t * (Y * Y * Z) i j) := by
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul]
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at h1
  rw [h2] at h1
  have h3 : (k : ℤ) * Y i j = -((3 : ℤ) ^ t * (Y * Y * Z) i j) := by
    have h4 : (3 : ℤ) ^ t * ((k : ℤ) * Y i j + (3 : ℤ) ^ t * (Y * Y * Z) i j) = 0 := by linarith
    have h5 := (mul_eq_zero.1 h4).resolve_left (by positivity)
    linarith
  have h6 : (3 : ℤ) ∣ (k : ℤ) * Y i j := by
    rw [h3]
    exact (dvd_neg).2 (Dvd.dvd.mul_right (dvd_pow_self 3 (by omega)) _)
  have h7 : IsCoprime (3 : ℤ) (k : ℤ) := by
    rw [Int.isCoprime_iff_gcd_eq_one]
    have := (Nat.Prime.coprime_iff_not_dvd Nat.prime_three).2 hk
    simpa [Int.gcd] using this
  obtain ⟨y, hy⟩ := h7.dvd_of_dvd_mul_left h6
  exact ⟨y, by rw [Matrix.smul_apply, smul_eq_mul, hy, pow_succ]; ring⟩

/-- one more power of three, for the exponent three -/
lemma step_three {t : ℕ} (ht : 1 ≤ t) (h : Dv (3 ^ t) X) (hX : (1 + X) ^ 3 = 1) :
    Dv (3 ^ (t + 1)) X := by
  obtain ⟨Y, rfl⟩ := h.exists
  have hZ : (1 + (3 : ℤ) ^ t • Y) ^ 3 = 1 + (3 : ℤ) • ((3 : ℤ) ^ t • Y) +
      (3 : ℤ) • (((3 : ℤ) ^ t • Y) * ((3 : ℤ) ^ t • Y)) +
        ((3 : ℤ) ^ t • Y) * ((3 : ℤ) ^ t • Y) * ((3 : ℤ) ^ t • Y) := by
    generalize (3 : ℤ) ^ t • Y = W
    simp only [pow_succ, pow_zero, one_mul, mul_add, add_mul, mul_one]
    module
  rw [hX] at hZ
  intro i j
  have h1 := congrFun (congrFun hZ i) j
  simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.add_apply, Matrix.smul_apply,
    smul_eq_mul] at h1
  obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
  have h4 : (3 : ℤ) ^ (s + 1) * (3 * (Y i j + 3 ^ (s + 1) * (Y * Y) i j +
      3 ^ s * 3 ^ (s + 1) * (Y * Y * Y) i j)) = 0 := by
    rw [pow_succ] at h1 ⊢
    linear_combination -h1
  have h5 := (mul_eq_zero.1 h4).resolve_left (by positivity)
  have h6 : Y i j = 3 * (-(3 ^ s * (Y * Y) i j + 3 ^ s * 3 ^ s * (Y * Y * Y) i j)) := by
    rw [pow_succ] at h5
    linarith
  exact ⟨-(3 ^ s * (Y * Y) i j + 3 ^ s * 3 ^ s * (Y * Y * Y) i j), by
    rw [Matrix.smul_apply, smul_eq_mul, pow_succ _ (s + 1)]
    conv_lhs => rw [h6]
    ring⟩

lemma eq_zero_of_dv (h : ∀ t, 1 ≤ t → Dv (3 ^ t) X) : X = 0 := by
  ext i j
  by_contra h0
  have h1 := h ((X i j).natAbs + 1) (by omega) i j
  have h2 := Int.natAbs_dvd_natAbs.2 h1
  rw [Int.natAbs_pow] at h2
  have h3 := Nat.le_of_dvd (Int.natAbs_pos.2 h0) h2
  have h4 : (X i j).natAbs + 1 < 3 ^ ((X i j).natAbs + 1) := Nat.lt_pow_self (by norm_num)
  have h5 : (3 : ℤ).natAbs = 3 := rfl
  rw [h5] at h3
  omega

/-- **Minkowski's lemma** for the prime three -/
theorem eq_one_of_pow {A : Matrix (Fin d) (Fin d) ℤ} {k : ℕ} (hk : 0 < k) (hA : Dv 3 (A - 1))
    (h : A ^ k = 1) : A = 1 := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  have key : ∀ {B : Matrix (Fin d) (Fin d) ℤ}, Dv 3 (B - 1) →
      (∀ t, 1 ≤ t → Dv (3 ^ t) (B - 1) → Dv (3 ^ (t + 1)) (B - 1)) → B = 1 := fun {B} hB hs => by
    refine sub_eq_zero.1 (eq_zero_of_dv fun t ht => ?_)
    induction t, ht using Nat.le_induction with
    | base => simpa using hB
    | succ t ht h1 => exact hs t ht h1
  by_cases h3 : 3 ∣ k
  · obtain ⟨l, rfl⟩ := h3
    have hl : 0 < l := by omega
    refine ih l (by omega) hl ?_
    have h4 : Dv 3 (A ^ l - 1) := by
      obtain ⟨Y, hY⟩ := hA.exists
      obtain ⟨Z, hZ⟩ := pow_expand (A - 1) l
      rw [add_sub_cancel] at hZ
      have h5 : A ^ l - 1 = (3 : ℤ) • ((l : ℤ) • Y + Y * (A - 1) * Z) := by
        rw [hZ, hY]
        simp only [Matrix.smul_mul, Matrix.mul_smul, smul_add]
        rw [smul_comm (l : ℤ) (3 : ℤ) Y]
        abel
      rw [h5]; exact dv_smul _ _
    refine key h4 fun t ht h5 => step_three ht h5 ?_
    rw [add_sub_cancel, ← pow_mul, mul_comm l 3, h]
  · refine key hA fun t ht h5 => step_coprime ht h3 h5 ?_
    rw [add_sub_cancel, h]

end Sat19
end RationalBilliards
