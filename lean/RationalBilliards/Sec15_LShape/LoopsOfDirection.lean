/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec15_LShape.SaddleLoopsIndependent
import RationalBilliards.Sec15_LShape.CylinderDiagrams

/-!
# Lemma 15.4: the loops of a direction with one cylinder, and the cores of a direction with two

For a primitive direction of a square-tiled surface: "Its loops occur once on each rim, in opposite
cyclic order" when it has one cylinder, which gives a pair of loops (`Sq.pr_of`); when it has two,
their core curves have independent classes (`Sq.loops_indep₂`). Proof of Lemma 15.4 (tex
5711–5761).
-/

open Equiv Function

namespace RationalBilliards
namespace Sq

section General

variable {ι V : Type} [AddCommGroup V]

/-- (D) a closed path of `N` edges with the class `C`, passing above the lattice points -/
def Cy (A : Perm (ι × V)) (C : V) (N : ℕ) : Prop := 0 < N ∧ ∃ s, (A ^ N) (s, 0) = (s, C)

/-- (D) a pair of saddle loops of `m` and `n` edges with the classes `X`, `Y`: from the first to the
second one passes above the zero, from the second to the first one below; `Z` are the squares with
the zero at the lower left corner -/
def Pr (A B : Perm (ι × V)) (Z : ι → Prop) (X Y : V) (m n : ℕ) : Prop :=
  0 < m ∧ 0 < n ∧ ∃ s s₁, Z s ∧ Z s₁ ∧ (A ^ m) (s, 0) = (s₁, X) ∧
    (∀ i, 0 < i → i < m + n → i ≠ m → ¬ Z ((A ^ i) (s, 0)).1) ∧
    B ((A ^ (m + n - 1)) (s, 0)) = (s, X + Y)

/-- the sum of the displacements over an interval of squares -/
def sg (F : ℕ → ι) (e : ι → V) (x m : ℕ) : V := ∑ i ∈ Finset.range m, e (F (x + i))

lemma sg_add (F : ℕ → ι) (e : ι → V) (x m n : ℕ) :
    sg F e x (m + n) = sg F e x m + sg F e (x + m) n := by
  unfold sg
  rw [Finset.sum_range_add]
  simp only [add_assoc]

variable {F : ℕ → ι} {e : ι → V} {P : Perm ι}

lemma run {x m : ℕ} (h : ∀ i, i + 1 < m → P (F (x + i)) = F (x + i + 1)) :
    ∀ i, i < m → (lift P e ^ i) (F x, 0) = (F (x + i), sg F e x i) := by
  intro i
  induction i with
  | zero => intro _; simp [sg]
  | succ i ih =>
    intro hi
    rw [pow_succ', Perm.mul_apply, ih (by omega), lift_apply, h i hi, sg, sg, Finset.sum_range_succ]
    rfl

lemma run_end {x y m : ℕ} (hm : 0 < m) (h : ∀ i, i + 1 < m → P (F (x + i)) = F (x + i + 1))
    (he : P (F (x + (m - 1))) = F y) : (lift P e ^ m) (F x, 0) = (F y, sg F e x m) := by
  obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  rw [pow_succ', Perm.mul_apply, run h m (by omega), lift_apply, sg, sg, Finset.sum_range_succ]
  rw [Nat.add_sub_cancel] at he
  rw [he]

lemma lift_trans (n : ℕ) (j : ι) (s : V) :
    (lift P e ^ n) (j, s) = (((lift P e ^ n) (j, 0)).1, s + ((lift P e ^ n) (j, 0)).2) := by
  rw [lift_pow, lift_pow, zero_add]

/-- **a pair of loops** from the steps along the two sides -/
lemma pr_of {Q : Perm ι} {Z : ι → Prop} (h1 : ∀ j, Z (P j) ↔ P j ≠ Q j)
    (h2 : ∀ j, Z (Q j) ↔ P j ≠ Q j) {x y m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hx : ∀ i, i + 1 < m → P (F (x + i)) = F (x + i + 1) ∧ Q (F (x + i)) = F (x + i + 1))
    (hy : ∀ i, i + 1 < n → P (F (y + i)) = F (y + i + 1) ∧ Q (F (y + i)) = F (y + i + 1))
    (hxe : P (F (x + (m - 1))) = F y) (hxe' : Q (F (x + (m - 1))) ≠ F y)
    (hye : Q (F (y + (n - 1))) = F x) (hye' : P (F (y + (n - 1))) ≠ F x) :
    Pr (lift P e) (lift Q e) Z (sg F e x m) (sg F e y n) m n := by
  have r1 := run (e := e) fun i hi => (hx i hi).1
  have r2 := run (e := e) fun i hi => (hy i hi).1
  have r3 := run_end (e := e) hm (fun i hi => (hx i hi).1) hxe
  refine ⟨hm, hn, F x, F y, ?_, ?_, r3, fun i hi hi' hne => ?_, ?_⟩
  · rw [← hye, h2, hye]; exact hye'
  · rw [← hxe, h1, hxe]; exact hxe'.symm
  · rcases lt_or_gt_of_ne hne with h | h
    · rw [r1 i h]
      obtain ⟨i, rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
      have h3 := hx i h
      dsimp only
      rw [← add_assoc, ← h3.1, h1, h3.1, h3.2]
      exact not_not.2 rfl
    · obtain ⟨i, rfl⟩ : ∃ i', i = i' + 1 + m := ⟨i - m - 1, by omega⟩
      rw [pow_add, Perm.mul_apply, r3, lift_trans, r2 (i + 1) (by omega)]
      have h3 := hy i (by omega)
      dsimp only
      rw [← add_assoc, ← h3.1, h1, h3.1, h3.2]
      exact not_not.2 rfl
  · rw [show m + n - 1 = n - 1 + m by omega, pow_add, Perm.mul_apply, r3, lift_trans,
      r2 (n - 1) (by omega), lift_apply]
    dsimp only
    rw [hye, add_assoc]
    congr 2
    obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    rw [Nat.add_sub_cancel, sg, sg, Finset.sum_range_succ]

/-- the core along the upper rim -/
lemma Cy.conj {ρ ω : Perm ι} {κ : ι → V} (hc : Coc ρ ω e κ) {C : V} {N : ℕ}
    (h : Cy (lift ρ e) C N) : Cy (lift (ω * ρ * ω⁻¹) e) C N := by
  obtain ⟨hN, s, hs⟩ := h
  have h1 : lift (ω * ρ * ω⁻¹) e = lift ω κ * lift ρ e * (lift ω κ)⁻¹ := by
    rw [lift_inv, lift_mul, lift_mul]
    congr 1; funext j
    have := hc (ω⁻¹ j)
    rw [ai] at this
    rw [add_comm (-κ _), ← sub_eq_add_neg] at *
    rw [this]; abel
  refine ⟨hN, ω s, ?_⟩
  have h2 : (ω s, (0 : V)) = lift ω κ (s, -κ s) := by rw [lift_apply]; simp
  rw [h1, conj_pow, h2, Perm.mul_apply, Perm.mul_apply, ia, lift_trans, hs, lift_apply]
  dsimp only
  congr 1
  abel

/-- the zero is where the two steps differ -/
lemma IsAB.sing {r u A B : Perm ι} {a b : ℕ} (h : IsAB r u a b A B) (j : ι) :
    (Sing r u (A j) ↔ A j ≠ B j) ∧ (Sing r u (B j) ↔ A j ≠ B j) := by
  obtain ⟨Q, -, h1, h2⟩ := h.path j
  rw [h1, h2]
  constructor
  · rw [← not_iff_not, not_sing_ru, not_not, eq_comm]
  · rw [← not_iff_not, not_sing_ur, not_not, eq_comm]

end General

section L

variable {w p h k : ℕ} {v : Valid w p h k}

/-! ### One cylinder -/

section OneDef

variable {a b c t h' : ℕ}

/-- (D) the squares over the lower rim, numbered from the start of the loop `a` -/
def F1 (hh : 0 < h') (ha : 0 < a) (E : Sq1 a b c h' ≃ LSq w p h k) (m : ℕ) : LSq w p h k :=
  bot E (fun _ => hh) ⟨m % (a + b + c), Nat.mod_lt _ (by omega)⟩

/-- (D) the three loops -/
def lps (hh : 0 < h') (ha : 0 < a) (E : Sq1 a b c h' ≃ LSq w p h k) (e : LSq w p h k → Fin 4 → ℤ) :
    Fin 3 → Fin 4 → ℤ :=
        ![sg (F1 hh ha E) e 0 a, sg (F1 hh ha E) e a b, sg (F1 hh ha E) e (a + b) c]

/-- (D) a crossing path, closed along the lower rim -/
def crs (hh : 0 < h') (ha : 0 < a) (ht : t < a + b + c) (ω : Perm (LSq w p h k))
    (E : Sq1 a b c h' ≃ LSq w p h k) (e κ : LSq w p h k → Fin 4 → ℤ) : Fin 4 → ℤ :=
  sg (F1 hh ha E) e 0 (T1 a b c t ht ⟨0, by omega⟩).1 -
    ∑ i ∈ Finset.range h', κ ((ω ^ i) (F1 hh ha E 0))

/-- the glueing in cases -/
lemma t1_spec (a b c t m : ℕ) : ∃ k, (t ≤ m ∧ k = m - t ∨ m < t ∧ k = m + (a + b + c) - t) ∧
    (k < a ∧ t1 a b c t m = k ∨ a ≤ k ∧ k < a + c ∧ t1 a b c t m = k + b ∨
      a + c ≤ k ∧ t1 a b c t m = k - c) := by
  refine ⟨if t ≤ m then m - t else m + (a + b + c) - t, ?_, ?_⟩
  · split_ifs <;> omega
  · unfold t1; dsimp only
    generalize (if t ≤ m then m - t else m + (a + b + c) - t) = k
    split_ifs <;> omega

/-- the step to the right on the lower rim -/
lemma r_spec (n m : ℕ) : ∃ r, r = (if m + 1 < n then m + 1 else 0) ∧
    (m + 1 < n ∧ r = m + 1 ∨ n ≤ m + 1 ∧ r = 0) := by
  refine ⟨_, rfl, ?_⟩
  split_ifs <;> omega

end OneDef

section One

variable {a b c t h' : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (ht : t < a + b + c) (hh : 0 < h')
  {ρ ω : Perm (LSq w p h k)} {e κ : LSq w p h k → Fin 4 → ℤ} {E : Sq1 a b c h' ≃ LSq w p h k}
  (hE : Conj (r1 a b c h') (u1 a b c t h' ht hh) ρ ω E) (hcoc : Coc ρ ω e κ)

lemma F1_val (m : Fin (a + b + c)) : F1 hh ha E m.1 = bot E (fun _ => hh) m := by
  unfold F1
  congr 1
  exact Fin.ext (Nat.mod_eq_of_lt m.2)

lemma F1_inj {m m' : ℕ} (hm : m < a + b + c) (hm' : m' < a + b + c) (hne : m ≠ m') :
    F1 hh ha E m ≠ F1 hh ha E m' := fun he => by
  have h1 := congrArg (fun z : Sq1 a b c h' => z.1.1.1) (E.injective he)
  dsimp only at h1
  rw [Nat.mod_eq_of_lt hm, Nat.mod_eq_of_lt hm'] at h1
  exact hne h1

include hE in
lemma rho_F1 {m m' : ℕ} (hm : m < a + b + c) (h1 : m' = if m + 1 < a + b + c then m + 1 else 0) :
    ρ (F1 hh ha E m) = F1 hh ha E m' := by
  have h2 := rho_bot (h0 := fun _ => hh) hE ⟨m, hm⟩
  rw [← F1_val ha hh, ← F1_val ha hh] at h2
  rw [h1]; exact h2

include hE hb hc in
/-- the order of the loops on the upper rim: `b`, `a`, `c` -/
lemma up_F1 {m m' : ℕ} (hm : m < a + b + c) (h1 : m' = if m + 1 = a then a + b else
    if m + 1 = a + b then 0 else if m + 1 = a + b + c then a else m + 1) :
    (ω * ρ * ω⁻¹) (F1 hh ha E m) = F1 hh ha E m' := by
  obtain ⟨q, hq⟩ := (T1 a b c t ht).surjective ⟨m, hm⟩
  have h2 : ω⁻¹ (bot E (fun _ => hh) (T1 a b c t ht q)) = E ⟨(q, h' - 1), by dsimp only; omega⟩ :=
      by
    rw [Perm.inv_eq_iff_eq]; exact (omega_ht hE q).symm
  have h3 : F1 hh ha E m = bot E (fun _ => hh) (T1 a b c t ht q) := by
    rw [hq]; exact F1_val ha hh ⟨m, hm⟩
  have h4 : (T1 a b c t ht (R1 q)).1 = m' := by
    have h5 : t1 a b c t q.1 = m := congrArg Fin.val hq
    have h6 := q.2
    change t1 a b c t (if q.1 + 1 < a + b + c then q.1 + 1 else 0) = m'
    obtain ⟨r, hr, hr'⟩ := r_spec (a + b + c) q.1
    rw [← hr, h1]
    obtain ⟨k₁, g1, g2⟩ := t1_spec a b c t q.1
    obtain ⟨k₂, g3, g4⟩ := t1_spec a b c t r
    split_ifs <;> omega
  rw [Perm.mul_apply, Perm.mul_apply, h3, h2, rho_E hE]
  have h7 := omega_ht hE (R1 q)
  rw [← F1_val ha hh, h4] at h7
  exact h7

include hE hcoc hb hc in
/-- **a functional that vanishes on the loops and on the crossing path is zero** -/
theorem zero_one {R' U' : Perm (LSq w p h k)} (H : Rows (Rt v) (Ut v) R' U' ρ ω e κ)
    {ξ : Fin 4 → ℝ} (h1 : ∀ i, fn ξ (lps hh ha E e i) = 0) (h2 : fn ξ (crs hh ha ht ω E e κ) = 0) :
    ξ = 0 := by
  let q : ℕ → ℝ := fun m => ∑ i ∈ Finset.range m, fn ξ (e (F1 hh ha E i))
  have q0 : q 0 = 0 := rfl
  have q1 : q a = 0 := by
    have := h1 0
    simpa [lps, sg, map_sum] using this
  have q2 : q (a + b) = 0 := by
    have := h1 1
    simp only [lps, sg, map_sum, Matrix.cons_val_one, Matrix.cons_val_zero] at this
    simp only [q]
    rw [Finset.sum_range_add, this, add_zero]
    exact q1
  have q3 : q (a + b + c) = 0 := by
    have := h1 2
    simp only [lps, sg, map_sum, Matrix.cons_val] at this
    simp only [q]
    rw [Finset.sum_range_add, this, add_zero]
    exact q2
  have qs : ∀ m, q (m + 1) = q m + fn ξ (e (F1 hh ha E m)) := fun m => Finset.sum_range_succ _ _
  let G₀ : Fin (a + b + c) → ℝ := fun b => q b.1
  have hc' : ∀ j, fn ξ (e j) + fn ξ (κ (ρ j)) = fn ξ (κ j) + fn ξ (e (ω j)) := fun j => by
    rw [← map_add, ← map_add, hcoc j]
  have g1 : ∀ m, G₀ (R1 m) = G₀ m + fn ξ (e (bot E (fun _ => hh) m)) := fun m => by
    have h3 := qs m.1
    rw [F1_val ha hh] at h3
    rw [← h3]
    change q (if m.1 + 1 < a + b + c then m.1 + 1 else 0) = _
    have := m.2
    split_ifs with h4
    · rfl
    · rw [show m.1 + 1 = a + b + c by omega, q0, q3]
  have g3 : ∀ m, G₀ (T1 a b c t ht (R1 m)) = G₀ (R1 (T1 a b c t ht m)) := fun m => by
    have h3 : (T1 a b c t ht (R1 m)).1 = (R1 (T1 a b c t ht m)).1 ∨
        ((T1 a b c t ht (R1 m)).1 = 0 ∨ (T1 a b c t ht (R1 m)).1 = a ∨
          (T1 a b c t ht (R1 m)).1 = a + b) ∧ ((R1 (T1 a b c t ht m)).1 = 0 ∨
          (R1 (T1 a b c t ht m)).1 = a ∨ (R1 (T1 a b c t ht m)).1 = a + b) := by
      have := m.2
      obtain ⟨r, hr, hr'⟩ := r_spec (a + b + c) m.1
      obtain ⟨s, hs, hs'⟩ := r_spec (a + b + c) (t1 a b c t m.1)
      have e1 : (T1 a b c t ht (R1 m)).1 = t1 a b c t r := by rw [hr]; rfl
      have e2 : (R1 (T1 a b c t ht m)).1 = s := by rw [hs]; rfl
      rw [e1, e2]
      obtain ⟨k₁, g1, g2⟩ := t1_spec a b c t m.1
      obtain ⟨k₂, g3, g4⟩ := t1_spec a b c t r
      omega
    change q _ = q _
    rcases h3 with h3 | ⟨h3, h4⟩
    · rw [h3]
    · have h5 : q (T1 a b c t ht (R1 m)).1 = 0 := by
        rcases h3 with h3 | h3 | h3 <;> rw [h3] <;> assumption
      have h6 : q (R1 (T1 a b c t ht m)).1 = 0 := by
        rcases h4 with h3 | h3 | h3 <;> rw [h3] <;> assumption
      rw [h5, h6]
  have hd := delta_R (f := fun j => fn ξ (e j)) (g := fun j => fn ξ (κ j)) hE hc' g1 g3
  have hd0 : ∀ m (hm : m < a + b + c), G₀ (T1 a b c t ht ⟨m, hm⟩) - G₀ ⟨m, hm⟩ -
      ∑ i ∈ Finset.range h', fn ξ (κ ((ω ^ i) (bot E (fun _ => hh) ⟨m, hm⟩))) = 0 := fun m => by
    induction m with
    | zero =>
      intro hm
      have h3 := h2
      unfold crs at h3
      rw [map_sub, map_sum, sg, map_sum] at h3
      simp only [zero_add] at h3
      have h4 : F1 hh ha E 0 = bot E (fun _ => hh) ⟨0, hm⟩ := F1_val ha hh ⟨0, hm⟩
      rw [h4] at h3
      have h5 : G₀ ⟨0, hm⟩ = 0 := q0
      rw [h5, sub_zero]
      exact h3
    | succ m ih =>
      intro hm
      have h3 := hd ⟨m, by omega⟩
      have h4 : R1 (⟨m, by omega⟩ : Fin (a + b + c)) = ⟨m + 1, hm⟩ :=
        Fin.ext (by rw [R1_val]; exact ite_eq_left hm)
      rw [ih (by omega), h4] at h3
      exact h3
  obtain ⟨G, k1, k2⟩ := susp_exact (f := fun j => fn ξ (e j)) (g := fun j => fn ξ (κ j)) hE hc'
    (G₀ := G₀) g1 fun m => by have := hd0 m.1 m.2; linarith
  exact eq_zero_of_exact v fun z => H.exact (fn ξ) G k1 k2 z

include hE hcoc hb hc in
/-- **the classes of the three loops are independent** (tex 5732–5736) -/
theorem loops_indep₁ {R' U' : Perm (LSq w p h k)} (H : Rows (Rt v) (Ut v) R' U' ρ ω e κ)
    {α : Fin 3 → ℤ} (h1 : ∑ i, α i • lps hh ha E e i = 0) : α = 0 := by
  by_contra hne
  obtain ⟨i₀, hi₀⟩ : ∃ i, α i ≠ 0 := by
    by_contra h; push Not at h; exact hne (funext h)
  -- the other two loops and the crossing path
  obtain ⟨ξ, hξ, h2⟩ := exists_functional fun i =>
    if i = i₀ then crs hh ha ht ω E e κ else lps hh ha E e i
  have h3 : ∀ i, i ≠ i₀ → fn ξ (lps hh ha E e i) = 0 := fun i hi => by
    have := h2 i; rwa [ite_eq_right hi] at this
  have h4 : fn ξ (lps hh ha E e i₀) = 0 := by
    have h5 := congrArg (fn ξ) h1
    rw [map_sum, map_zero, Finset.sum_eq_single i₀ (fun i _ hi => by
      rw [map_zsmul, h3 i hi, smul_zero]) (by simp), map_zsmul, zsmul_eq_mul] at h5
    exact (mul_eq_zero.1 h5).resolve_left (by exact_mod_cast hi₀)
  refine hξ (zero_one ha hb hc ht hh hE hcoc H (fun i => ?_) ?_)
  · by_cases hi : i = i₀
    · rw [hi]; exact h4
    · exact h3 i hi
  · have := h2 i₀; rwa [ite_eq_left rfl] at this

include hE hb hc in
/-- **the core and the pairs of loops** in the first quadrant -/
theorem row_one_pos {x y : ℕ} (hAB : IsAB (rL v) (uL v) x y ρ (ω * ρ * ω⁻¹)) :
    Cy (lift ρ e) (∑ i, lps hh ha E e i) (a + b + c) ∧
    Pr (lift ρ e) (lift (ω * ρ * ω⁻¹) e) (Sing (rL v) (uL v)) (lps hh ha E e 0) (lps hh ha E e 1) a
        b ∧
    Pr (lift ρ e) (lift (ω * ρ * ω⁻¹) e) (Sing (rL v) (uL v)) (lps hh ha E e 1) (lps hh ha E e 2) b
        c ∧
    Pr (lift ρ e) (lift (ω * ρ * ω⁻¹) e) (Sing (rL v) (uL v)) (lps hh ha E e 2) (lps hh ha E e 0) c
        a := by
  have k1 := fun j => (hAB.sing j).1
  have k2 := fun j => (hAB.sing j).2
  have r1 := fun {m m'} hm h1 => rho_F1 ha ht hh hE (m := m) (m' := m') hm h1
  have u1 := fun {m m'} hm h1 => up_F1 ha hb hc ht hh hE (m := m) (m' := m') hm h1
  have ne := fun {m m'} hm hm' h => F1_inj (h' := h') ha hh (E := E) (m := m) (m' := m') hm hm' h
  have nr : ∀ {m m' : ℕ}, m < a + b + c → m' < a + b + c →
      (if m + 1 < a + b + c then m + 1 else 0) ≠ m' → ρ (F1 hh ha E m) ≠ F1 hh ha E m' :=
    fun hm hm' h => by rw [r1 hm rfl]; exact ne (by split_ifs <;> omega) hm' h
  have nu : ∀ {m m' : ℕ}, m < a + b + c → m' < a + b + c → (if m + 1 = a then a + b else
      if m + 1 = a + b then 0 else if m + 1 = a + b + c then a else m + 1) ≠ m' →
      (ω * ρ * ω⁻¹) (F1 hh ha E m) ≠ F1 hh ha E m' :=
    fun hm hm' h => by rw [u1 hm rfl]; exact ne (by split_ifs <;> omega) hm' h
  refine ⟨⟨by omega, F1 hh ha E 0, ?_⟩, ?_, ?_, ?_⟩
  · have h1 := run_end (F := F1 hh ha E) (e := e) (P := ρ) (x := 0) (y := 0) (m := a + b + c)
      (by omega) (fun i hi => r1 (by omega) (by split_ifs <;> omega))
      (r1 (by omega) (by split_ifs <;> omega))
    rw [h1, sg_add, sg_add, Fin.sum_univ_three]
    simp only [lps, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, zero_add]
  · refine pr_of k1 k2 ha hb (fun i hi => ⟨r1 ?_ ?_, u1 ?_ ?_⟩) (fun i hi => ⟨r1 ?_ ?_, u1 ?_ ?_⟩)
      (r1 ?_ ?_) (nu ?_ ?_ ?_) (u1 ?_ ?_)
      (nr ?_ ?_ ?_) <;> first | omega | (split_ifs <;> omega)
  · refine pr_of k1 k2 hb hc (fun i hi => ⟨r1 ?_ ?_, u1 ?_ ?_⟩) (fun i hi => ⟨r1 ?_ ?_, u1 ?_ ?_⟩)
      (r1 ?_ ?_) (nu ?_ ?_ ?_) (u1 ?_ ?_)
      (nr ?_ ?_ ?_) <;> first | omega | (split_ifs <;> omega)
  · refine pr_of k1 k2 hc ha (fun i hi => ⟨r1 ?_ ?_, u1 ?_ ?_⟩) (fun i hi => ⟨r1 ?_ ?_, u1 ?_ ?_⟩)
      (r1 ?_ ?_) (nu ?_ ?_ ?_) (u1 ?_ ?_)
      (nr ?_ ?_ ?_) <;> first | omega | (split_ifs <;> omega)

include hE hb hc hcoc in
/-- **the core and the pairs of loops** in the second quadrant: the rims change their places -/
theorem row_one_neg {x y : ℕ} (hAB : IsAB (rL v) (uL v) x y (ω * ρ * ω⁻¹) ρ) :
    Cy (lift (ω * ρ * ω⁻¹) e) (∑ i, lps hh ha E e i) (a + b + c) ∧
    Pr (lift (ω * ρ * ω⁻¹) e) (lift ρ e) (Sing (rL v) (uL v)) (lps hh ha E e 1) (lps hh ha E e 0) b
        a ∧
    Pr (lift (ω * ρ * ω⁻¹) e) (lift ρ e) (Sing (rL v) (uL v)) (lps hh ha E e 2) (lps hh ha E e 1) c
        b ∧
    Pr (lift (ω * ρ * ω⁻¹) e) (lift ρ e) (Sing (rL v) (uL v)) (lps hh ha E e 0) (lps hh ha E e 2) a
        c := by
  have k1 := fun j => (hAB.sing j).1
  have k2 := fun j => (hAB.sing j).2
  have r1 := fun {m m'} hm h1 => rho_F1 ha ht hh hE (m := m) (m' := m') hm h1
  have u1 := fun {m m'} hm h1 => up_F1 ha hb hc ht hh hE (m := m) (m' := m') hm h1
  have ne := fun {m m'} hm hm' h => F1_inj (h' := h') ha hh (E := E) (m := m) (m' := m') hm hm' h
  have nr : ∀ {m m' : ℕ}, m < a + b + c → m' < a + b + c →
      (if m + 1 < a + b + c then m + 1 else 0) ≠ m' → ρ (F1 hh ha E m) ≠ F1 hh ha E m' :=
    fun hm hm' h => by rw [r1 hm rfl]; exact ne (by split_ifs <;> omega) hm' h
  have nu : ∀ {m m' : ℕ}, m < a + b + c → m' < a + b + c → (if m + 1 = a then a + b else
      if m + 1 = a + b then 0 else if m + 1 = a + b + c then a else m + 1) ≠ m' →
      (ω * ρ * ω⁻¹) (F1 hh ha E m) ≠ F1 hh ha E m' :=
    fun hm hm' h => by rw [u1 hm rfl]; exact ne (by split_ifs <;> omega) hm' h
  refine ⟨Cy.conj hcoc ⟨by omega, F1 hh ha E 0, ?_⟩, ?_, ?_, ?_⟩
  · have h1 := run_end (F := F1 hh ha E) (e := e) (P := ρ) (x := 0) (y := 0) (m := a + b + c)
      (by omega) (fun i hi => r1 (by omega) (by split_ifs <;> omega))
      (r1 (by omega) (by split_ifs <;> omega))
    rw [h1, sg_add, sg_add, Fin.sum_univ_three]
    simp only [lps, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, zero_add]
  · refine pr_of k1 k2 hb ha (fun i hi => ⟨u1 ?_ ?_, r1 ?_ ?_⟩) (fun i hi => ⟨u1 ?_ ?_, r1 ?_ ?_⟩)
      (u1 ?_ ?_) (nr ?_ ?_ ?_) (r1 ?_ ?_)
      (nu ?_ ?_ ?_) <;> first | omega | (split_ifs <;> omega)
  · refine pr_of k1 k2 hc hb (fun i hi => ⟨u1 ?_ ?_, r1 ?_ ?_⟩) (fun i hi => ⟨u1 ?_ ?_, r1 ?_ ?_⟩)
      (u1 ?_ ?_) (nr ?_ ?_ ?_) (r1 ?_ ?_)
      (nu ?_ ?_ ?_) <;> first | omega | (split_ifs <;> omega)
  · refine pr_of k1 k2 ha hc (fun i hi => ⟨u1 ?_ ?_, r1 ?_ ?_⟩) (fun i hi => ⟨u1 ?_ ?_, r1 ?_ ?_⟩)
      (u1 ?_ ?_) (nr ?_ ?_ ?_) (r1 ?_ ?_)
      (nu ?_ ?_ ?_) <;> first | omega | (split_ifs <;> omega)

end One

/-! ### Two cylinders -/

section TwoDef

/-- the glueing in cases -/
lemma t2_spec (p w t₁ t₂ m : ℕ) (hm : m < p + w) (hw : p < w) (ht₁ : t₁ < p) (ht₂ : t₂ < w) :
    (m < p ∧ (t₁ ≤ m ∧ t2 p w t₁ t₂ m = p + (m - t₁) ∨ m < t₁ ∧
        t2 p w t₁ t₂ m = p + (m + p - t₁))) ∨
    p ≤ m ∧ ∃ k, k < w ∧ (t₂ ≤ m - p ∧ k = m - p - t₂ ∨ m - p < t₂ ∧ k = m - p + w - t₂) ∧
      (k < p ∧ t2 p w t₁ t₂ m = k ∨ p ≤ k ∧ t2 p w t₁ t₂ m = p + k) := by
  unfold t2
  by_cases h : m < p
  · rw [ite_eq_left h]
    left; split_ifs <;> omega
  · rw [ite_eq_right h]
    right
    refine ⟨by omega, if t₂ ≤ m - p then m - p - t₂ else m - p + w - t₂, ?_, ?_, ?_⟩
    · split_ifs <;> omega
    · split_ifs <;> omega
    · generalize (if t₂ ≤ m - p then m - p - t₂ else m - p + w - t₂) = k
      by_cases hk : k < p
      · exact Or.inl ⟨hk, ite_eq_left hk⟩
      · exact Or.inr ⟨Nat.not_lt.1 hk, ite_eq_right hk⟩

lemma f2_spec (p w m : ℕ) : m + 1 = p ∧ f2 p w m = 0 ∨ m + 1 = p + w ∧ m + 1 ≠ p ∧ f2 p w m = p ∨
    m + 1 ≠ p ∧ m + 1 ≠ p + w ∧ f2 p w m = m + 1 := by
  unfold f2; split_ifs <;> omega

variable {P W t₁ t₂ h₁ h₂ : ℕ}

/-- (D) the squares over the lower rims, first of the narrow cylinder, then of the wide one -/
def F2 {P W h₁ h₂ : ℕ} (hp : 0 < P) (hh₁ : 0 < h₁) (hh₂ : 0 < h₂) (E : Sq2 P W h₁ h₂ ≃ LSq w p h k)
    (m : ℕ) : LSq w p h k :=
  bot E (ht2_pos hh₁ hh₂) ⟨m % (P + W), Nat.mod_lt _ (by omega)⟩

/-- (D) the core of the narrow cylinder, and the two loops on the lower rim of the wide one -/
def lp2 (hp : 0 < P) (hh₁ : 0 < h₁) (hh₂ : 0 < h₂) (E : Sq2 P W h₁ h₂ ≃ LSq w p h k)
    (e : LSq w p h k → Fin 4 → ℤ) : Fin 3 → Fin 4 → ℤ :=
  ![sg (F2 hp hh₁ hh₂ E) e 0 P, sg (F2 hp hh₁ hh₂ E) e P P, sg (F2 hp hh₁ hh₂ E) e (P + P) (W - P)]

/-- (D) the class of the way from the start of its row to the bottom square `m` -/
def ps2 (hp : 0 < P) (hh₁ : 0 < h₁) (hh₂ : 0 < h₂) (E : Sq2 P W h₁ h₂ ≃ LSq w p h k)
    (e : LSq w p h k → Fin 4 → ℤ) (m : ℕ) : Fin 4 → ℤ :=
  if m < P then sg (F2 hp hh₁ hh₂ E) e 0 m else sg (F2 hp hh₁ hh₂ E) e P (m - P)

/-- (D) a crossing path from the start `m` of a row, closed along the lower rims -/
def cr2 (hp : 0 < P) (hw : P < W) (ht₁ : t₁ < P) (ht₂ : t₂ < W) (hh₁ : 0 < h₁) (hh₂ : 0 < h₂)
    (ω : Perm (LSq w p h k)) (E : Sq2 P W h₁ h₂ ≃ LSq w p h k) (e κ : LSq w p h k → Fin 4 → ℤ)
    (m : Fin (P + W)) : Fin 4 → ℤ :=
  ps2 hp hh₁ hh₂ E e (T2 hw ht₁ ht₂ m).1 -
    ∑ i ∈ Finset.range (ht2 P h₁ h₂ m), κ ((ω ^ i) (bot E (ht2_pos hh₁ hh₂) m))

end TwoDef

section Two

variable {P W t₁ t₂ h₁ h₂ : ℕ} (hp : 0 < P) (hw : P < W) (ht₁ : t₁ < P) (ht₂ : t₂ < W)
  (hh₁ : 0 < h₁) (hh₂ : 0 < h₂)

variable {ρ ω : Perm (LSq w p h k)} {e κ : LSq w p h k → Fin 4 → ℤ} {E : Sq2 P W h₁ h₂ ≃ LSq w p h
    k}
  (hE : Conj (r2 hp hw h₁ h₂) (u2 hw ht₁ ht₂ hh₁ hh₂) ρ ω E) (hcoc : Coc ρ ω e κ)

lemma F2_val (m : Fin (P + W)) : F2 hp hh₁ hh₂ E m.1 = bot E (ht2_pos hh₁ hh₂) m := by
  unfold F2
  congr 1
  exact Fin.ext (Nat.mod_eq_of_lt m.2)

include hE in
lemma rho_F2 {m : ℕ} (hm : m < P + W) :
    ρ (F2 hp hh₁ hh₂ E m) = F2 hp hh₁ hh₂ E (f2 P W m) := by
  have h2 := rho_bot (h0 := ht2_pos hh₁ hh₂) hE ⟨m, hm⟩
  rw [← F2_val hp hh₁ hh₂, ← F2_val hp hh₁ hh₂] at h2
  exact h2

include hE hcoc in
/-- **a functional that vanishes on the loops and on the crossing paths is zero** -/
theorem zero_two {R' U' : Perm (LSq w p h k)} (H : Rows (Rt v) (Ut v) R' U' ρ ω e κ)
    {ξ : Fin 4 → ℝ} (h1 : ∀ i, fn ξ (lp2 hp hh₁ hh₂ E e i) = 0)
    (h2 : fn ξ (cr2 hp hw ht₁ ht₂ hh₁ hh₂ ω E e κ ⟨0, by omega⟩) = 0)
    (h2' : fn ξ (cr2 hp hw ht₁ ht₂ hh₁ hh₂ ω E e κ ⟨P, by omega⟩) = 0) : ξ = 0 := by
  let q : ℕ → ℝ := fun m => fn ξ (ps2 hp hh₁ hh₂ E e m)
  have q0 : q 0 = 0 := by simp [q, ps2, hp, sg]
  have q1 : q P = 0 := by simp [q, ps2, sg]
  have q2 : q (P + P) = 0 := by
    have := h1 1
    have e1 : ¬ P + P < P := by omega
    simpa [q, ps2, lp2, e1] using this
  have hsucc : ∀ x m, fn ξ (sg (F2 hp hh₁ hh₂ E) e x (m + 1)) =
      fn ξ (sg (F2 hp hh₁ hh₂ E) e x m) + fn ξ (e (F2 hp hh₁ hh₂ E (x + m))) := fun x m => by
    rw [sg, Finset.sum_range_succ, map_add]; rfl
  let G₀ : Fin (P + W) → ℝ := fun b => q b.1
  have hc' : ∀ j, fn ξ (e j) + fn ξ (κ (ρ j)) = fn ξ (κ j) + fn ξ (e (ω j)) := fun j => by
    rw [← map_add, ← map_add, hcoc j]
  have g1 : ∀ m, G₀ (R2 hp hw m) = G₀ m + fn ξ (e (bot E (ht2_pos hh₁ hh₂) m)) := fun m => by
    have hm := m.2
    rw [← F2_val hp hh₁ hh₂]
    change q (f2 P W m.1) = q m.1 + _
    rcases f2_spec P W m.1 with ⟨h3, h4⟩ | ⟨h3, h3', h4⟩ | ⟨h3, h3', h4⟩
    · have h5 := hsucc 0 m.1
      have h6 := h1 0
      rw [h4, q0]
      have e1 : m.1 < P := by omega
      simp only [lp2, Matrix.cons_val_zero] at h6
      rw [h3, h6, zero_add] at h5
      simp only [q, ps2, e1, ite_true]
      exact h5
    · have h5 := hsucc P (m.1 - P)
      have h6 := h1 1
      have h7 := h1 2
      rw [h4, q1]
      have e1 : ¬ m.1 < P := by omega
      simp only [lp2, Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.cons_val] at h6 h7
      rw [show m.1 - P + 1 = P + (W - P) by omega, sg_add, map_add, h6, h7,
        show P + (m.1 - P) = m.1 by omega] at h5
      simp only [q, ps2, e1, ite_false]
      linarith
    · rw [h4]
      by_cases e1 : m.1 < P
      · have h5 := hsucc 0 m.1
        have e2 : m.1 + 1 < P := by omega
        rw [zero_add] at h5
        simp only [q, ps2, e1, e2, ite_true]
        exact h5
      · have h5 := hsucc P (m.1 - P)
        have e2 : ¬ m.1 + 1 < P := by omega
        rw [show m.1 - P + 1 = m.1 + 1 - P by omega, show P + (m.1 - P) = m.1 by omega] at h5
        simp only [q, ps2, e1, e2, ite_false]
        exact h5
  have g3 : ∀ m, G₀ (T2 hw ht₁ ht₂ (R2 hp hw m)) = G₀ (R2 hp hw (T2 hw ht₁ ht₂ m)) := fun m => by
    have hm := m.2
    have h3 : t2 P W t₁ t₂ (f2 P W m.1) = f2 P W (t2 P W t₁ t₂ m.1) ∨
        (t2 P W t₁ t₂ (f2 P W m.1) = 0 ∨ t2 P W t₁ t₂ (f2 P W m.1) = P ∨
          t2 P W t₁ t₂ (f2 P W m.1) = P + P) ∧ (f2 P W (t2 P W t₁ t₂ m.1) = 0 ∨
          f2 P W (t2 P W t₁ t₂ m.1) = P ∨ f2 P W (t2 P W t₁ t₂ m.1) = P + P) := by
      have a1 := f2_spec P W m.1
      have a2 := f2_spec P W (t2 P W t₁ t₂ m.1)
      have a3 := t2_spec P W t₁ t₂ m.1 hm hw ht₁ ht₂
      have a4 := t2_spec P W t₁ t₂ (f2 P W m.1) (by omega) hw ht₁ ht₂
      generalize f2 P W (t2 P W t₁ t₂ m.1) = x₁ at *
      generalize t2 P W t₁ t₂ (f2 P W m.1) = x₂ at *
      generalize t2 P W t₁ t₂ m.1 = x₃ at *
      generalize f2 P W m.1 = x₄ at *
      rcases a3 with a3 | ⟨a3, k₁, b1, b2, b3⟩ <;> rcases a4 with a4 | ⟨a4, k₂, c1, c2,
          c3⟩ <;> omega
    change q (t2 P W t₁ t₂ (f2 P W m.1)) = q (f2 P W (t2 P W t₁ t₂ m.1))
    rcases h3 with h3 | ⟨h3, h4⟩
    · rw [h3]
    · have h5 : q (t2 P W t₁ t₂ (f2 P W m.1)) = 0 := by
        rcases h3 with h3 | h3 | h3 <;> rw [h3] <;> assumption
      have h6 : q (f2 P W (t2 P W t₁ t₂ m.1)) = 0 := by
        rcases h4 with h3 | h3 | h3 <;> rw [h3] <;> assumption
      rw [h5, h6]
  have hd := delta_R (f := fun j => fn ξ (e j)) (g := fun j => fn ξ (κ j)) hE hc' g1 g3
  have start : ∀ m : Fin (P + W), q m.1 = 0 → fn ξ (cr2 hp hw ht₁ ht₂ hh₁ hh₂ ω E e κ m) = 0 →
      G₀ (T2 hw ht₁ ht₂ m) - G₀ m - ∑ i ∈ Finset.range (ht2 P h₁ h₂ m),
        fn ξ (κ ((ω ^ i) (bot E (ht2_pos hh₁ hh₂) m))) = 0 := fun m h3 h4 => by
    unfold cr2 at h4
    rw [map_sub, map_sum] at h4
    have h5 : G₀ m = 0 := h3
    rw [h5, sub_zero]
    exact h4
  have hd0 : ∀ m (hm : m < P + W), G₀ (T2 hw ht₁ ht₂ ⟨m, hm⟩) - G₀ ⟨m, hm⟩ -
      ∑ i ∈ Finset.range (ht2 P h₁ h₂ (⟨m, hm⟩ : Fin (P + W))),
        fn ξ (κ ((ω ^ i) (bot E (ht2_pos hh₁ hh₂) ⟨m, hm⟩))) = 0 := fun m => by
    induction m with
    | zero => exact fun hm => start ⟨0, hm⟩ q0 h2
    | succ m ih =>
      intro hm
      by_cases h3 : m + 1 = P
      · subst h3
        exact start ⟨m + 1, hm⟩ q1 h2'
      · have h4 := hd ⟨m, by omega⟩
        have h5 : R2 hp hw (⟨m, by omega⟩ : Fin (P + W)) = ⟨m + 1, hm⟩ := by
          refine Fin.ext ?_
          change f2 P W m = m + 1
          have := f2_spec P W m; omega
        rw [ih (by omega), h5] at h4
        exact h4
  obtain ⟨G, k1, k2⟩ := susp_exact (f := fun j => fn ξ (e j)) (g := fun j => fn ξ (κ j)) hE hc'
    (G₀ := G₀) g1 fun m => by have := hd0 m.1 m.2; linarith
  exact eq_zero_of_exact v fun z => H.exact (fn ξ) G k1 k2 z

include hE hcoc in
/-- the narrow cylinder: its lower and its upper rim have the same class -/
lemma rim_two (ξ : Fin 4 → ℝ) :
    fn ξ (lp2 hp hh₁ hh₂ E e 0) = fn ξ (lp2 hp hh₁ hh₂ E e 1) := by
  classical
  have hc' : ∀ j, fn ξ (e j) + fn ξ (κ (ρ j)) = fn ξ (κ j) + fn ξ (e (ω j)) := fun j => by
    rw [← map_add, ← map_add, hcoc j]
  have h1 := fun b => coc_top (f := fun j => fn ξ (e j)) (g := fun j => fn ξ (κ j)) hE hc' b
  let S : Finset (Fin (P + W)) := Finset.univ.filter fun b => b.1 < P
  let S' : Finset (Fin (P + W)) := Finset.univ.filter fun b => P ≤ b.1 ∧ b.1 < P + P
  let X : Fin (P + W) → ℝ := fun b => ∑ i ∈ Finset.range h₁,
    fn ξ (κ ((ω ^ i) (bot E (ht2_pos hh₁ hh₂) b)))
  let f : Fin (P + W) → ℝ := fun b => fn ξ (e (bot E (ht2_pos hh₁ hh₂) b))
  have h2 : ∀ b ∈ S, f (T2 hw ht₁ ht₂ b) = f b + (X (R2 hp hw b) - X b) := fun b hb => by
    have h3 : b.1 < P := (Finset.mem_filter.1 hb).2
    have h4 := h1 b
    have h5 : ht2 P h₁ h₂ b = h₁ := ite_eq_left h3
    rw [h5, Finset.sum_sub_distrib] at h4
    exact h4
  have h3 := Finset.sum_congr rfl h2
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib] at h3
  have h4 : ∑ b ∈ S, X (R2 hp hw b) = ∑ b ∈ S, X b :=
    Finset.sum_equiv (R2 hp hw) (fun b => by
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
      change _ ↔ f2 P W b.1 < P
      have := b.2
      have := f2_spec P W b.1; omega) fun _ _ => rfl
  have h5 : ∑ b ∈ S, f (T2 hw ht₁ ht₂ b) = ∑ b ∈ S', f b :=
    Finset.sum_equiv (T2 hw ht₁ ht₂) (fun b => by
      simp only [S, S', Finset.mem_filter, Finset.mem_univ, true_and]
      change _ ↔ P ≤ t2 P W t₁ t₂ b.1 ∧ t2 P W t₁ t₂ b.1 < P + P
      rcases t2_spec P W t₁ t₂ b.1 b.2 hw ht₁ ht₂ with a3 | ⟨a3, k₁, b1, b2, b3⟩ <;> omega)
      fun _ _ => rfl
  rw [h4, h5, sub_self, add_zero] at h3
  have h6 : ∀ x, x + P ≤ P + W → fn ξ (sg (F2 hp hh₁ hh₂ E) e x P) =
      ∑ b ∈ Finset.univ.filter fun b : Fin (P + W) => x ≤ b.1 ∧ b.1 < x + P, f b := fun x hx => by
    rw [sg, map_sum]
    refine Finset.sum_bij (fun i hi => (⟨x + i, by have := Finset.mem_range.1 hi; omega⟩ :
      Fin (P + W))) (fun i hi => ?_) (fun i _ j _ h => ?_) (fun b hb => ?_) fun i hi => ?_
    · have := Finset.mem_range.1 hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
    · have := congrArg Fin.val h; dsimp only at this; omega
    · have := (Finset.mem_filter.1 hb).2
      exact ⟨b.1 - x, Finset.mem_range.2 (by omega), Fin.ext (by dsimp only; omega)⟩
    · have := Finset.mem_range.1 hi
      exact congrArg (fun z => fn ξ (e z)) (F2_val hp hh₁ hh₂ ⟨x + i, by omega⟩)
  have e0 := h6 0 (by omega)
  have e1 := h6 P (by omega)
  have e2 : (Finset.univ.filter fun b : Fin (P + W) => 0 ≤ b.1 ∧ b.1 < 0 + P) = S := by
    ext b; simp [S]
  rw [e2] at e0
  change fn ξ (sg _ e 0 P) = fn ξ (sg _ e P P)
  rw [e0, e1]
  exact h3.symm

include hE hcoc in
/-- **the classes of the two cores are independent** -/
theorem loops_indep₂ {R' U' : Perm (LSq w p h k)} (H : Rows (Rt v) (Ut v) R' U' ρ ω e κ) {α β : ℤ}
    (h1 : α • lp2 hp hh₁ hh₂ E e 0 + β • (lp2 hp hh₁ hh₂ E e 1 + lp2 hp hh₁ hh₂ E e 2) = 0) :
    α = 0 ∧ β = 0 := by
  have hrim := rim_two hp hw ht₁ ht₂ hh₁ hh₂ hE hcoc
  have hz := fun ξ => zero_two (v := v) hp hw ht₁ ht₂ hh₁ hh₂ hE hcoc H (ξ := ξ)
  have key : ∀ ξ, α * fn ξ (lp2 hp hh₁ hh₂ E e 0) +
      β * (fn ξ (lp2 hp hh₁ hh₂ E e 1) + fn ξ (lp2 hp hh₁ hh₂ E e 2)) = 0 := fun ξ => by
    have := congrArg (fn ξ) h1
    rwa [map_add, map_zsmul, map_zsmul, map_add, map_zero, zsmul_eq_mul, zsmul_eq_mul] at this
  have hβ : β = 0 := by
    by_contra hne
    obtain ⟨ξ, h2, h3⟩ := exists_functional ![lp2 hp hh₁ hh₂ E e 1,
      cr2 hp hw ht₁ ht₂ hh₁ hh₂ ω E e κ ⟨0, by omega⟩, cr2 hp hw ht₁ ht₂ hh₁ hh₂ ω E e κ ⟨P,
          by omega⟩]
    have g0 : fn ξ (lp2 hp hh₁ hh₂ E e 1) = 0 := h3 0
    have g1 := (hrim ξ).trans g0
    have g2 := key ξ
    rw [g0, g1, mul_zero, zero_add, zero_add] at g2
    have g3 := (mul_eq_zero.1 g2).resolve_left (by exact_mod_cast hne)
    exact h2 (hz ξ (fun i => by fin_cases i; exacts [g1, g0, g3]) (h3 1) (h3 2))
  refine ⟨?_, hβ⟩
  by_contra hne
  obtain ⟨ξ, h2, h3⟩ := exists_functional ![lp2 hp hh₁ hh₂ E e 2,
    cr2 hp hw ht₁ ht₂ hh₁ hh₂ ω E e κ ⟨0, by omega⟩, cr2 hp hw ht₁ ht₂ hh₁ hh₂ ω E e κ ⟨P,
        by omega⟩]
  have g0 : fn ξ (lp2 hp hh₁ hh₂ E e 2) = 0 := h3 0
  have g2 := key ξ
  rw [hβ, Int.cast_zero, zero_mul, add_zero] at g2
  have g1 := (mul_eq_zero.1 g2).resolve_left (by exact_mod_cast hne)
  exact h2 (hz ξ (fun i => by fin_cases i; exacts [g1, (hrim ξ).symm.trans g1, g0]) (h3 1) (h3 2))

include hE in
/-- **the two cores** -/
theorem row_two : Cy (lift ρ e) (lp2 hp hh₁ hh₂ E e 0) P ∧
    Cy (lift ρ e) (lp2 hp hh₁ hh₂ E e 1 + lp2 hp hh₁ hh₂ E e 2) W := by
  have r1 : ∀ {m m' : ℕ}, m < P + W → m' = f2 P W m → ρ (F2 hp hh₁ hh₂ E m) = F2 hp hh₁ hh₂ E m' :=
    fun hm h => by rw [h]; exact rho_F2 hp hw ht₁ ht₂ hh₁ hh₂ hE hm
  have a := f2_spec P W
  constructor
  · refine ⟨hp, F2 hp hh₁ hh₂ E 0, ?_⟩
    exact run_end (F := F2 hp hh₁ hh₂ E) (e := e) (P := ρ) (x := 0) (y := 0) hp
      (fun i hi => r1 (by omega) (by have := a (0 + i); omega))
      (r1 (by omega) (by have := a (0 + (P - 1)); omega))
  · refine ⟨by omega, F2 hp hh₁ hh₂ E P, ?_⟩
    have := run_end (F := F2 hp hh₁ hh₂ E) (e := e) (P := ρ) (x := P) (y := P) (m := W) (by omega)
      (fun i hi => r1 (by omega) (by have := a (P + i); omega))
      (r1 (by omega) (by have := a (P + (W - 1)); omega))
    have h3 := sg_add (F2 hp hh₁ hh₂ E) e P P (W - P)
    rw [Nat.add_sub_cancel' hw.le] at h3
    rw [this, h3]
    rfl

end Two

end L

end Sq
end RationalBilliards
