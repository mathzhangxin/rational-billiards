/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec15_LShape.TrajectoriesPersist

/-!
# Lemma 15.4: the classes of the saddle loops are independent

"The three loops belong to an integral basis" (tex 5732–5736): on an L-shaped surface a functional
of the four edge classes that is a coboundary is zero (`Sq.eq_zero_of_exact`), so the classes of
the saddle loops of a direction are linearly independent.
-/

open Equiv Function

namespace RationalBilliards
namespace Sq

/-! ### Functionals -/

/-- (D) the functional with the coefficients `ξ` -/
noncomputable def fn (ξ : Fin 4 → ℝ) : (Fin 4 → ℤ) →+ ℝ where
  toFun C := ∑ i, ξ i * C i
  map_zero' := by simp
  map_add' C C' := by simp [mul_add, Finset.sum_add_distrib]

/-- three classes have a common zero -/
lemma exists_functional (L : Fin 3 → Fin 4 → ℤ) : ∃ ξ, ξ ≠ 0 ∧ ∀ i, fn ξ (L i) = 0 := by
  let Φ : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ) :=
    { toFun := fun ξ i => fn ξ (L i)
      map_add' := fun ξ ξ' => by
        funext i; simp [fn, add_mul, Finset.sum_add_distrib]
      map_smul' := fun c ξ => by
        funext i; simp [fn, mul_assoc, Finset.mul_sum] }
  have h : LinearMap.ker Φ ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt (by simp)
  obtain ⟨ξ, h1, h2⟩ := (Submodule.ne_bot_iff _).1 h
  exact ⟨ξ, h2, fun i => congrFun (LinearMap.mem_ker.1 h1) i⟩

/-! ### The old squares -/

section L

variable {w p h k : ℕ} (v : Valid w p h k)

/-- (D) the lower left corner of the rectangle of a square, as a class -/
def pot (h p : ℕ) (z : ℕ × ℕ) : Fin 4 → ℤ :=
  (if z.1 < p then 0 else ![0, 1, 0, 0]) + if z.2 < h then 0 else ![0, 0, 1, 0]

lemma psr_eq (z : LSq w p h k) : psr z = pot h p (rL v z).1 - pot h p z.1 +
    if (rL v z).1.1 = 0 then (if z.1.2 < h then ![1, 0, 0, 0] else ![0, 1, 0, 0]) else 0 := by
  obtain ⟨⟨x, y⟩, hz⟩ := z
  have := v.hp; have := v.hpw
  rw [rL_val]
  simp only [InL] at hz
  unfold psr pot LastC rect
  dsimp only
  by_cases hy : y < h
  · by_cases hx : x < p
    · by_cases hx' : x + 1 = p
      · have e : p < w := v.hpw
        have e' : p ≠ 0 := v.hp.ne'
        simp [hy, hx, hx', e, e', Wv]
      · have e1 : x + 1 < w := by omega
        have e2 : x + 1 < p := by omega
        simp [hy, hx, hx', e1, e2]
    · by_cases hx' : x + 1 = w
      · simp only [hy, hx, hx', v.hp, ite_true, ite_false, lt_irrefl, Wv]
        funext i; fin_cases i <;> simp
      · have e1 : x + 1 < w := by omega
        have e2 : ¬ x + 1 < p := by omega
        simp [hy, hx, hx', e1, e2]
  · have hx : x < p := by omega
    by_cases hx' : x + 1 = p
    · simp [hy, hx, hx', v.hp, Wv]
    · have e2 : x + 1 < p := by omega
      simp [hy, hx, hx', e2]

lemma psu_eq (z : LSq w p h k) : psu z = pot h p (uL v z).1 - pot h p z.1 +
    if (uL v z).1.2 = 0 then (if z.1.1 < p then ![0, 0, 0, 1] else ![0, 0, 1, 0]) else 0 := by
  obtain ⟨⟨x, y⟩, hz⟩ := z
  have := v.hh; have := v.hk; have := v.hpw
  rw [uL_val]
  simp only [InL] at hz
  unfold psu pot LastR rect
  dsimp only
  by_cases hx : x < p
  · by_cases hy : y < h
    · by_cases hy' : y + 1 = h
      · have e : h < h + k := by omega
        have e' : h ≠ 0 := v.hh.ne'
        simp [hy, hx, hy', e, e', Hv]
      · have e1 : y + 1 < h + k := by omega
        have e2 : y + 1 < h := by omega
        simp [hy, hx, hy', e1, e2]
    · by_cases hy' : y + 1 = h + k
      · simp only [hy, hx, hy', v.hh, ite_true, ite_false, lt_irrefl, Hv]
        funext i; fin_cases i <;> simp
      · have e1 : y + 1 < h + k := by omega
        have e2 : ¬ y + 1 < h := by omega
        simp [hy, hx, hy', e1, e2]
  · have hy : y < h := by omega
    by_cases hy' : y + 1 = h
    · simp [hy, hx, hy', v.hh, Hv]
    · have e2 : y + 1 < h := by omega
      simp [hy, hx, hy', e2]

/-- **a functional that is a coboundary on the L-shaped surface is zero**: the core curves are
closed
paths -/
theorem eq_zero_of_exact {ξ : Fin 4 → ℝ} {G : LSq w p h k → ℝ}
    (h1 : ∀ z, fn ξ (psr z) = G (rL v z) - G z ∧ fn ξ (psu z) = G (uL v z) - G z) : ξ = 0 := by
  have := v.hp; have := v.hpw; have := v.hh; have := v.hk
  let F : LSq w p h k → ℝ := fun z => G z - fn ξ (pot h p z.1)
  have e1 : ∀ z, F (rL v z) = F z + if (rL v z).1.1 = 0 then (if z.1.2 < h then ξ 0 else ξ 1)
      else 0 := fun z => by
    have h2 := (h1 z).1
    rw [psr_eq v, map_add, map_sub] at h2
    have h3 : fn ξ (if (rL v z).1.1 = 0 then (if z.1.2 < h then ![1, 0, 0, 0] else ![0, 1, 0, 0])
        else 0) = if (rL v z).1.1 = 0 then (if z.1.2 < h then ξ 0 else ξ 1) else 0 := by
      split_ifs <;> simp [fn, Fin.sum_univ_four]
    rw [h3] at h2
    simp only [F]; linarith
  have e2 : ∀ z, F (uL v z) = F z + if (uL v z).1.2 = 0 then (if z.1.1 < p then ξ 3 else ξ 2)
      else 0 := fun z => by
    have h2 := (h1 z).2
    rw [psu_eq v, map_add, map_sub] at h2
    have h3 : fn ξ (if (uL v z).1.2 = 0 then (if z.1.1 < p then ![0, 0, 0, 1] else ![0, 0, 1, 0])
        else 0) = if (uL v z).1.2 = 0 then (if z.1.1 < p then ξ 3 else ξ 2) else 0 := by
      split_ifs <;> simp [fn, Fin.sum_univ_four]
    rw [h3] at h2
    simp only [F]; linarith
  -- along a row and along a column
  have row : ∀ y (h0 : InL w p h k (0, y)) x (hx : InL w p h k (x, y)),
      F ⟨(x, y), hx⟩ = F ⟨(0, y), h0⟩ := fun y h0 x => by
    induction x with
    | zero => exact fun _ => rfl
    | succ x ih =>
      intro hx
      have hx0 : InL w p h k (x, y) := by simp only [InL] at hx ⊢; omega
      have h3 : rL v ⟨(x, y), hx0⟩ = ⟨(x + 1, y), hx⟩ := by
        apply Subtype.ext; rw [rL_val]
        simp only [InL] at hx ⊢
        refine Prod.ext ?_ rfl
        dsimp only
        split_ifs <;> omega
      have h4 := e1 ⟨(x, y), hx0⟩
      rw [h3] at h4
      rw [h4, ih hx0]; simp
  have col : ∀ x (h0 : InL w p h k (x, 0)) y (hy : InL w p h k (x, y)),
      F ⟨(x, y), hy⟩ = F ⟨(x, 0), h0⟩ := fun x h0 y => by
    induction y with
    | zero => exact fun _ => rfl
    | succ y ih =>
      intro hy
      have hy0 : InL w p h k (x, y) := by simp only [InL] at hy ⊢; omega
      have h3 : uL v ⟨(x, y), hy0⟩ = ⟨(x, y + 1), hy⟩ := by
        apply Subtype.ext; rw [uL_val]
        simp only [InL] at hy ⊢
        refine Prod.ext rfl ?_
        dsimp only
        split_ifs <;> omega
      have h4 := e2 ⟨(x, y), hy0⟩
      rw [h3] at h4
      rw [h4, ih hy0]; simp
  have k0 : ξ 0 = 0 := by
    have m0 : InL w p h k (0, 0) := by simp only [InL]; omega
    have m1 : InL w p h k (w - 1, 0) := by simp only [InL]; omega
    have h3 : rL v ⟨(w - 1, 0), m1⟩ = ⟨(0, 0), m0⟩ := by
      apply Subtype.ext; rw [rL_val]
      refine Prod.ext ?_ rfl
      dsimp only
      split_ifs <;> omega
    have h4 := e1 ⟨(w - 1, 0), m1⟩
    rw [h3, row 0 m0 _ m1] at h4
    simpa [v.hh] using h4
  have k1 : ξ 1 = 0 := by
    have m0 : InL w p h k (0, h) := by simp only [InL]; omega
    have m1 : InL w p h k (p - 1, h) := by simp only [InL]; omega
    have h3 : rL v ⟨(p - 1, h), m1⟩ = ⟨(0, h), m0⟩ := by
      apply Subtype.ext; rw [rL_val]
      refine Prod.ext ?_ rfl
      dsimp only
      split_ifs <;> omega
    have h4 := e1 ⟨(p - 1, h), m1⟩
    rw [h3, row h m0 _ m1] at h4
    simpa using h4
  have k2 : ξ 2 = 0 := by
    have m0 : InL w p h k (p, 0) := by simp only [InL]; omega
    have m1 : InL w p h k (p, h - 1) := by simp only [InL]; omega
    have h3 : uL v ⟨(p, h - 1), m1⟩ = ⟨(p, 0), m0⟩ := by
      apply Subtype.ext; rw [uL_val]
      refine Prod.ext rfl ?_
      dsimp only
      split_ifs <;> omega
    have h4 := e2 ⟨(p, h - 1), m1⟩
    rw [h3, col p m0 _ m1] at h4
    simpa using h4
  have k3 : ξ 3 = 0 := by
    have m0 : InL w p h k (0, 0) := by simp only [InL]; omega
    have m1 : InL w p h k (0, h + k - 1) := by simp only [InL]; omega
    have h3 : uL v ⟨(0, h + k - 1), m1⟩ = ⟨(0, 0), m0⟩ := by
      apply Subtype.ext; rw [uL_val]
      refine Prod.ext rfl ?_
      dsimp only
      split_ifs <;> omega
    have h4 := e2 ⟨(0, h + k - 1), m1⟩
    rw [h3, col 0 m0 _ m1] at h4
    simpa [v.hp] using h4
  funext i
  fin_cases i
  exacts [k0, k1, k2, k3]

end L

/-! ### The new tiles -/

section Susp

variable {B ι : Type} {R T : Perm B} {ht : B → ℕ} {hR : ∀ b, ht (R b) = ht b} {h0 : ∀ b, 0 < ht b}
  {ρ ω : Perm ι} {E : SSq ht ≃ ι} (hE : Conj (rS R ht hR) (uS T ht h0) ρ ω E) {f g : ι → ℝ}
  (hc : ∀ j, f j + g (ρ j) = g j + f (ω j))
include hE

/-- (D) the bottom square of a column -/
abbrev bot (E : SSq ht ≃ ι) (h0 : ∀ b, 0 < ht b) (b : B) : ι := E ⟨(b, 0), h0 b⟩

lemma rho_bot (b : B) : ρ (bot E h0 b) = bot E h0 (R b) := (hE.1 _).symm

lemma rho_E (b : B) {y : ℕ} (hy : y < ht b) :
    ρ (E ⟨(b, y), hy⟩) = E ⟨(R b, y), by rw [hR]; exact hy⟩ := (hE.1 _).symm

lemma omega_pow (b : B) {y : ℕ} (hy : y < ht b) : (ω ^ y) (bot E h0 b) = E ⟨(b, y), hy⟩ := by
  have h1 := uS_pow T ht h0 b hy
  have h2 : ∀ (n : ℕ) (z), E ((uS T ht h0 ^ n) z) = (ω ^ n) (E z) := fun n z => by
    induction n generalizing z with
    | zero => rfl
    | succ n ih => rw [pow_succ, pow_succ, Perm.mul_apply, Perm.mul_apply, ih, hE.2]
  rw [← h2, h1]

lemma omega_ht (b : B) : ω (E ⟨(b, ht b - 1), Nat.sub_lt (h0 b) one_pos⟩) = bot E h0 (T b) := by
  rw [← hE.2]
  congr 1
  exact dite_eq_right (by have := h0 b; dsimp only; omega)

include hc

/-- the cocycle over the columns -/
lemma coc_col (b : B) {y : ℕ} (hy : y < ht b) :
    f (E ⟨(b, y), hy⟩) = f (bot E h0 b) +
      ∑ i ∈ Finset.range y, (g ((ω ^ i) (bot E h0 (R b))) - g ((ω ^ i) (bot E h0 b))) := by
  induction y with
  | zero => simp
  | succ y ih =>
    have hy0 : y < ht b := by omega
    have h1 := hc (E ⟨(b, y), hy0⟩)
    have h2 : ω (E ⟨(b, y), hy0⟩) = E ⟨(b, y + 1), hy⟩ := by
      rw [← omega_pow hE b hy0, ← omega_pow hE b hy, pow_succ', Perm.mul_apply]
    rw [h2, rho_E hE, ← omega_pow hE b hy0,
      ← omega_pow hE (R b) (y := y) (by rw [hR]; exact hy0), omega_pow hE b hy0, ih hy0] at h1
    rw [Finset.sum_range_succ, omega_pow hE b hy0]
    linarith

/-- the cocycle at the top -/
lemma coc_top (b : B) : f (bot E h0 (T b)) = f (bot E h0 b) +
    ∑ i ∈ Finset.range (ht b), (g ((ω ^ i) (bot E h0 (R b))) - g ((ω ^ i) (bot E h0 b))) := by
  have hb := h0 b
  have hy : ht b - 1 < ht b := by omega
  have h1 := hc (E ⟨(b, ht b - 1), hy⟩)
  have h2 := coc_col hE hc b hy
  rw [omega_ht hE, rho_E hE, ← omega_pow hE (R b) (y := ht b - 1) (by rw [hR]; exact hy), h2,
    ← omega_pow hE b hy] at h1
  have h3 := Finset.sum_range_succ
    (fun i => g ((ω ^ i) (bot E h0 (R b))) - g ((ω ^ i) (bot E h0 b))) (ht b - 1)
  rw [Nat.sub_add_cancel hb] at h3
  rw [h3]; linarith

/-- **a cocycle with a primitive on the bottom squares has a primitive** -/
theorem susp_exact {G₀ : B → ℝ} (h1 : ∀ b, G₀ (R b) = G₀ b + f (bot E h0 b))
    (h2 : ∀ b, G₀ (T b) = G₀ b + ∑ i ∈ Finset.range (ht b), g ((ω ^ i) (bot E h0 b))) :
    ∃ G : ι → ℝ, (∀ j, f j = G (ρ j) - G j) ∧ ∀ j, g j = G (ω j) - G j := by
  let G : ι → ℝ := fun j => G₀ (E.symm j).1.1 +
    ∑ i ∈ Finset.range (E.symm j).1.2, g ((ω ^ i) (bot E h0 (E.symm j).1.1))
  have hG : ∀ b {y} (hy : y < ht b), G (E ⟨(b, y), hy⟩) = G₀ b +
      ∑ i ∈ Finset.range y, g ((ω ^ i) (bot E h0 b)) := fun b y hy => by
    simp only [G, E.symm_apply_apply]
  refine ⟨G, fun j => ?_, fun j => ?_⟩
  · obtain ⟨⟨⟨b, y⟩, hy⟩, rfl⟩ := E.surjective j
    dsimp only at hy
    rw [rho_E hE, hG, hG, coc_col hE hc, h1, Finset.sum_sub_distrib]
    ring
  · obtain ⟨⟨⟨b, y⟩, hy⟩, rfl⟩ := E.surjective j
    dsimp only at hy
    by_cases hy' : y + 1 < ht b
    · have h3 : ω (E ⟨(b, y), hy⟩) = E ⟨(b, y + 1), hy'⟩ := by
        rw [← omega_pow hE b hy, ← omega_pow hE b hy', pow_succ', Perm.mul_apply]
      rw [h3, hG, hG, Finset.sum_range_succ, omega_pow hE b hy]
      ring
    · obtain rfl : y = ht b - 1 := by omega
      have hb := h0 b
      have h3 := Finset.sum_range_succ (fun i => g ((ω ^ i) (bot E h0 b))) (ht b - 1)
      rw [Nat.sub_add_cancel hb] at h3
      rw [omega_ht hE, hG, hG, h2, h3, omega_pow hE b hy]
      simp

/-- the defect of a primitive over the glueing is the same along a row -/
lemma delta_R {G₀ : B → ℝ} (h1 : ∀ b, G₀ (R b) = G₀ b + f (bot E h0 b))
    (h3 : ∀ b, G₀ (T (R b)) = G₀ (R (T b))) (b : B) :
    G₀ (T (R b)) - G₀ (R b) - ∑ i ∈ Finset.range (ht (R b)), g ((ω ^ i) (bot E h0 (R b))) =
      G₀ (T b) - G₀ b - ∑ i ∈ Finset.range (ht b), g ((ω ^ i) (bot E h0 b)) := by
  have h4 := coc_top hE hc b
  rw [Finset.sum_sub_distrib] at h4
  rw [h3, h1, h1, hR]
  linarith

end Susp

end Sq
end RationalBilliards
