/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import Mathlib.NumberTheory.Transcendental.Liouville.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# The nested dyadic squares of Section 15.3

The selection of one pair of parameters `(a, b)` as the common point of a nested sequence of dyadic
squares `B_j = (p_j / 2^{d_j}, q_j / 2^{d_j}) + [0, 2^{-(j+2) d_j}]²`, in the proofs of Theorems
15.1 and 15.11 (`Nested.exists_liouville_pair`, steps "The search" and "Termination"). No geometry
is involved.
-/

open Set Filter Topology

namespace RationalBilliards.Nested

/-- The closed square of stage `j` with dyadic lower-left corner `(p / 2^d, q / 2^d)` and side
`2^{-(j+2) d}`. -/
noncomputable def sq (j d : ℕ) (p q : ℤ) : Set (ℝ × ℝ) :=
  Icc ((p : ℝ) / 2 ^ d) (p / 2 ^ d + (1 / 2 ^ d) ^ (j + 2)) ×ˢ
    Icc ((q : ℝ) / 2 ^ d) (q / 2 ^ d + (1 / 2 ^ d) ^ (j + 2))

lemma side_pos (j d : ℕ) : (0 : ℝ) < (1 / 2 ^ d) ^ (j + 2) := by positivity

lemma side_le (j d : ℕ) : ((1 : ℝ) / 2 ^ d) ^ (j + 2) ≤ 1 / 2 ^ d := by
  have h0 : (0 : ℝ) ≤ 1 / 2 ^ d := by positivity
  have h1 : (1 : ℝ) / 2 ^ d ≤ 1 := by
    rw [div_le_one (by positivity)]
    exact one_le_pow₀ (by norm_num)
  calc ((1 : ℝ) / 2 ^ d) ^ (j + 2) ≤ (1 / 2 ^ d) ^ 1 :=
        pow_le_pow_of_le_one h0 h1 (by omega)
    _ = 1 / 2 ^ d := pow_one _

lemma isCompact_sq (j d : ℕ) (p q : ℤ) : IsCompact (sq j d p q) :=
  isCompact_Icc.prod isCompact_Icc

lemma sq_nonempty (j d : ℕ) (p q : ℤ) : (sq j d p q).Nonempty :=
  ⟨(p / 2 ^ d, q / 2 ^ d), ⟨le_rfl, by linarith [side_pos j d]⟩,
    ⟨le_rfl, by linarith [side_pos j d]⟩⟩

lemma interior_sq (j d : ℕ) (p q : ℤ) :
    interior (sq j d p q) =
      Ioo ((p : ℝ) / 2 ^ d) (p / 2 ^ d + (1 / 2 ^ d) ^ (j + 2)) ×ˢ
        Ioo ((q : ℝ) / 2 ^ d) (q / 2 ^ d + (1 / 2 ^ d) ^ (j + 2)) := by
  rw [sq, interior_prod_eq, interior_Icc, interior_Icc]

lemma interior_sq_nonempty (j d : ℕ) (p q : ℤ) : (interior (sq j d p q)).Nonempty := by
  rw [interior_sq]
  exact ⟨(p / 2 ^ d + (1 / 2 ^ d) ^ (j + 2) / 2, q / 2 ^ d + (1 / 2 ^ d) ^ (j + 2) / 2),
    ⟨by linarith [side_pos j d], by linarith [side_pos j d]⟩,
    ⟨by linarith [side_pos j d], by linarith [side_pos j d]⟩⟩

/-- Every nonempty open set contains a square of any stage `j` with `d` arbitrarily large. -/
lemma exists_sq_subset {U : Set (ℝ × ℝ)} (hU : IsOpen U) (hne : U.Nonempty) (j D : ℕ) :
    ∃ d p q, D < d ∧ sq j d p q ⊆ U := by
  obtain ⟨x, hx⟩ := hne
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hU x hx
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1)
  set d := max n (D + 1) with hd
  have hdε : (1 : ℝ) / 2 ^ d < ε := by
    have h1 : (1 / 2 : ℝ) ^ d ≤ (1 / 2) ^ n :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (le_max_left _ _)
    have h2 : (1 / 2 : ℝ) ^ d = 1 / 2 ^ d := by rw [div_pow, one_pow]
    linarith
  have h2d : (0 : ℝ) < 2 ^ d := by positivity
  refine ⟨d, ⌊x.1 * 2 ^ d⌋, ⌊x.2 * 2 ^ d⌋, by omega, fun z hz => hball ?_⟩
  obtain ⟨⟨hz1, hz2⟩, ⟨hz3, hz4⟩⟩ := hz
  have hs := side_le j d
  have key : ∀ y : ℝ, (⌊y * 2 ^ d⌋ : ℝ) / 2 ^ d ≤ y ∧ y < (⌊y * 2 ^ d⌋ : ℝ) / 2 ^ d + 1 / 2 ^ d := by
    intro y
    constructor
    · rw [div_le_iff₀ h2d]; exact Int.floor_le _
    · rw [← add_div, lt_div_iff₀ h2d]; exact Int.lt_floor_add_one _
  rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq, abs_lt, abs_lt]
  have k1 := key x.1
  have k2 := key x.2
  refine ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

/-- Dependent choice with a stage-dependent invariant and a relation between consecutive
stages. -/
lemma exists_seq {α : Type*} (I : ℕ → α → Prop) (R : ℕ → α → α → Prop) (h0 : ∃ a, I 0 a)
    (hs : ∀ j a, I j a → ∃ a', I (j + 1) a' ∧ R j a a') :
    ∃ f : ℕ → α, (∀ j, I j (f j)) ∧ ∀ j, R j (f j) (f (j + 1)) := by
  classical
  obtain ⟨a0, ha0⟩ := h0
  let g : (j : ℕ) → {a // I j a} := fun j =>
    Nat.rec (motive := fun j => {a // I j a}) ⟨a0, ha0⟩
      (fun j x => ⟨(hs j x.1 x.2).choose, (hs j x.1 x.2).choose_spec.1⟩) j
  exact ⟨fun j => (g j).1, fun j => (g j).2, fun j => (hs j (g j).1 (g j).2).choose_spec.2⟩

/-- **The nested selection** (proof of Theorem 15.1, steps "The search" and "Termination and
conclusion").  Let `V` be a nonempty open set of parameters and `P m z` a property of an integer
`m` and a parameter `z`.  Suppose that every nonempty open `U ⊆ V` contains, for `m` arbitrarily
large, a nonempty open subset on which `P m` holds throughout.  Then some `z ∈ V` has both
coordinates Liouville numbers and satisfies `P m z` for infinitely many `m`. -/
theorem exists_liouville_pair {P : ℕ → ℝ × ℝ → Prop} {V : Set (ℝ × ℝ)} (hV : IsOpen V)
    (hVne : V.Nonempty)
    (hP : ∀ U : Set (ℝ × ℝ), IsOpen U → U.Nonempty → U ⊆ V → ∀ M : ℕ,
      ∃ m, M ≤ m ∧ ∃ U' ⊆ U, IsOpen U' ∧ U'.Nonempty ∧ ∀ z ∈ U', P m z) :
    ∃ z ∈ V, Liouville z.1 ∧ Liouville z.2 ∧ ∃ m : ℕ → ℕ, StrictMono m ∧ ∀ j, P (m j) z := by
  -- one step of the construction
  have step : ∀ U : Set (ℝ × ℝ), IsOpen U → U.Nonempty → U ⊆ V → ∀ j D M : ℕ,
      ∃ s : ℕ × ℤ × ℤ × ℕ, D < s.1 ∧ M ≤ s.2.2.2 ∧ sq j s.1 s.2.1 s.2.2.1 ⊆ U ∧
        ∀ z ∈ sq j s.1 s.2.1 s.2.2.1, P s.2.2.2 z := by
    intro U hU hne hUV j D M
    obtain ⟨m, hm, U', hU'U, hU', hne', hPm⟩ := hP U hU hne hUV M
    obtain ⟨d, p, q, hd, hsub⟩ := exists_sq_subset hU' hne' j D
    exact ⟨(d, p, q, m), hd, hm, hsub.trans hU'U, fun z hz => hPm z (hsub hz)⟩
  -- the sequence of squares
  obtain ⟨f, hI, hR⟩ := exists_seq
    (I := fun j (s : ℕ × ℤ × ℤ × ℕ) => 0 < s.1 ∧ sq j s.1 s.2.1 s.2.2.1 ⊆ V ∧
      ∀ z ∈ sq j s.1 s.2.1 s.2.2.1, P s.2.2.2 z)
    (R := fun j s s' => s.2.2.2 < s'.2.2.2 ∧
      sq (j + 1) s'.1 s'.2.1 s'.2.2.1 ⊆ interior (sq j s.1 s.2.1 s.2.2.1))
    (by
      obtain ⟨s, h1, -, h3, h4⟩ := step V hV hVne subset_rfl 0 0 0
      exact ⟨s, h1, h3, h4⟩)
    (by
      rintro j s ⟨-, hsV, -⟩
      obtain ⟨s', h1, h2, h3, h4⟩ := step (interior (sq j s.1 s.2.1 s.2.2.1)) isOpen_interior
        (interior_sq_nonempty _ _ _ _) (interior_subset.trans hsV) (j + 1) 0 (s.2.2.2 + 1)
      exact ⟨s', ⟨h1, (h3.trans interior_subset).trans hsV, h4⟩, by omega, h3⟩)
  set B : ℕ → Set (ℝ × ℝ) := fun j => sq j (f j).1 (f j).2.1 (f j).2.2.1 with hB
  have hanti : ∀ j, B (j + 1) ⊆ B j := fun j => (hR j).2.trans interior_subset
  obtain ⟨z, hz⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed B hanti
    (fun j => sq_nonempty _ _ _ _) (isCompact_sq _ _ _ _) (fun j => (isCompact_sq _ _ _ _).isClosed)
  have hzB : ∀ j, z ∈ B j := fun j => mem_iInter.1 hz j
  have hzint : ∀ j, z ∈ interior (B j) := fun j => (hR j).2 (hzB (j + 1))
  -- Liouville
  have hL : ∀ (c : ℝ × ℝ → ℝ) (r : ℕ × ℤ × ℤ × ℕ → ℤ),
      (∀ j, (r (f j) : ℝ) / 2 ^ (f j).1 < c z ∧
        c z < (r (f j) : ℝ) / 2 ^ (f j).1 + (1 / 2 ^ (f j).1) ^ (j + 2)) → Liouville (c z) := by
    intro c r h n
    obtain ⟨h1, h2⟩ := h n
    have hd : 0 < (f n).1 := (hI n).1
    refine ⟨r (f n), 2 ^ (f n).1, ?_, ?_, ?_⟩
    · exact one_lt_pow₀ (by norm_num) hd.ne'
    · push_cast
      exact h1.ne'
    · push_cast
      rw [abs_of_pos (by linarith)]
      have h3 : ((1 : ℝ) / 2 ^ (f n).1) ^ (n + 2) ≤ 1 / (2 ^ (f n).1) ^ n := by
        rw [div_pow, one_pow]
        apply one_div_le_one_div_of_le (by positivity)
        exact pow_le_pow_right₀ (one_le_pow₀ (by norm_num)) (by omega)
      linarith
  refine ⟨z, (hI 0).2.1 (hzB 0), ?_, ?_, fun j => (f j).2.2.2, strictMono_nat_of_lt_succ
    fun j => (hR j).1, fun j => (hI j).2.2 z (hzB j)⟩
  · refine hL Prod.fst (fun s => s.2.1) fun j => ?_
    have := hzint j
    rw [hB, interior_sq] at this
    exact this.1
  · refine hL Prod.snd (fun s => s.2.2.1) fun j => ?_
    have := hzint j
    rw [hB, interior_sq] at this
    exact this.2

end RationalBilliards.Nested
