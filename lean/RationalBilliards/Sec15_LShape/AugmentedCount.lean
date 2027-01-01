/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec15_LShape.SquareTiledCounts

/-!
# Section 15.2: the augmented count

The augmented count of Definition 15.3 for the L-shaped tables with an integer model, whose reduced
model is unique (`RData.unique`); Lemma 15.5 from Veech's formula (`Sq.cuspInputsR`, tex
5771–5790); the favourable models persist on open sets, by Lemma 15.4 (`open_excess_of_lemma154`).
Veech's formula is proved (`Sq.veechFormula`).
-/

open Set Function Equiv Real Filter Topology Asymptotics

namespace RationalBilliards
namespace Sq

/-! ## Reduced integer models -/

/-- integer data `(w, p, h, k)` with coprime widths and coprime heights for the table `z` -/
structure RData (z : ℝ × ℝ) (q : ℕ × ℕ × ℕ × ℕ) : Prop where
  v : Valid q.1 q.2.1 q.2.2.1 q.2.2.2
  c1 : Nat.Coprime q.1 q.2.1
  c2 : Nat.Coprime q.2.2.1 q.2.2.2
  hz : z = ((q.2.1 : ℝ) / q.1, (q.2.2.1 : ℝ) / (q.2.2.1 + q.2.2.2))

lemma eq_of_ratio {a b a' b' : ℕ} (ha : 0 < a) (h : Nat.Coprime a b) (h' : Nat.Coprime a' b')
    (e : b * a' = b' * a) : a = a' ∧ b = b' := by
  have h1 : a ∣ a' := h.dvd_of_dvd_mul_left ⟨b', by rw [e, Nat.mul_comm]⟩
  have h2 : a' ∣ a := h'.dvd_of_dvd_mul_left ⟨b, by rw [← e, Nat.mul_comm]⟩
  obtain rfl := Nat.dvd_antisymm h1 h2
  exact ⟨rfl, Nat.eq_of_mul_eq_mul_right ha e⟩

/-- **the reduced integer model of a table is unique** -/
lemma RData.unique {z : ℝ × ℝ} {q q' : ℕ × ℕ × ℕ × ℕ} (h : RData z q) (h' : RData z q') :
    q = q' := by
  obtain ⟨w, p, a, k⟩ := q
  obtain ⟨w', p', a', k'⟩ := q'
  obtain ⟨⟨hp, hpw, hh, hk⟩, c1, c2, e⟩ := h
  obtain ⟨⟨hp', hpw', hh', hk'⟩, c1', c2', e'⟩ := h'
  dsimp only at *
  obtain ⟨e1, e2⟩ := Prod.mk.inj (e.symm.trans e')
  have w0 : (w : ℝ) ≠ 0 := by exact_mod_cast (hp.trans hpw).ne'
  have w0' : (w' : ℝ) ≠ 0 := by exact_mod_cast (hp'.trans hpw').ne'
  have k0 : (a : ℝ) + k ≠ 0 := by positivity
  have k0' : (a' : ℝ) + k' ≠ 0 := by positivity
  rw [div_eq_div_iff w0 w0'] at e1
  rw [div_eq_div_iff k0 k0'] at e2
  have e1' : p * w' = p' * w := by exact_mod_cast e1
  have e2' : a * k' = a' * k := by
    have : (a : ℝ) * k' = a' * k := by linarith
    exact_mod_cast this
  obtain ⟨rfl, rfl⟩ := eq_of_ratio (hp.trans hpw) c1 c1' e1'
  obtain ⟨rfl, rfl⟩ := eq_of_ratio hk c2.symm c2'.symm e2'
  rfl

/-- (D) the surface of the table with the parameters `z` represents the orbit `O` of degree `n`, by
its reduced integer model -/
def IsModelR (n : ℕ) (z : ℝ × ℝ) (O : data.Orb) : Prop :=
  ∃ q : ℕ × ℕ × ℕ × ℕ, RData z q ∧ n = q.2.2.1 * q.1 + q.2.2.2 * q.2.1 ∧
    O = data.orbit (model q.1 q.2.1 q.2.2.1 q.2.2.2)

section Prim

variable {w p h k : ℕ} (v : Valid w p h k)

lemma rL_dvd {g : ℤ} (h1 : g ∣ w) (h2 : g ∣ p) (z : LSq w p h k) :
    g ∣ ((rL v z).1.1 : ℤ) - z.1.1 - 1 ∧ (rL v z).1.2 = z.1.2 := by
  refine ⟨?_, rfl⟩
  obtain ⟨⟨x, y⟩, hz⟩ := z
  have := v.hp; have := v.hpw
  rw [rL_val]
  simp only [InL] at hz ⊢
  by_cases hy : y < h
  · simp only [hy, ite_true]
    by_cases hx : x + 1 < w
    · simp only [hx, ite_true]; exact ⟨0, by push_cast; ring⟩
    · simp only [hx, ite_false]
      obtain ⟨c, hc⟩ := h1
      exact ⟨-c, by push_cast; rw [mul_neg, ← hc]; omega⟩
  · simp only [hy, ite_false]
    by_cases hx : x + 1 < p
    · simp only [hx, ite_true]; exact ⟨0, by push_cast; ring⟩
    · simp only [hx, ite_false]
      obtain ⟨c, hc⟩ := h2
      exact ⟨-c, by push_cast; rw [mul_neg, ← hc]; omega⟩

lemma uL_dvd {g : ℤ} (h1 : g ∣ h) (h2 : g ∣ k) (z : LSq w p h k) :
    g ∣ ((uL v z).1.2 : ℤ) - z.1.2 - 1 ∧ (uL v z).1.1 = z.1.1 := by
  refine ⟨?_, rfl⟩
  obtain ⟨⟨x, y⟩, hz⟩ := z
  have := v.hh; have := v.hk; have := v.hpw
  rw [uL_val]
  simp only [InL] at hz ⊢
  by_cases hx : x < p
  · simp only [hx, ite_true]
    by_cases hy : y + 1 < h + k
    · simp only [hy, ite_true]; exact ⟨0, by push_cast; ring⟩
    · simp only [hy, ite_false]
      obtain ⟨c, hc⟩ := dvd_add h1 h2
      exact ⟨-c, by push_cast; rw [mul_neg, ← hc]; omega⟩
  · simp only [hx, ite_false]
    by_cases hy : y + 1 < h
    · simp only [hy, ite_true]; exact ⟨0, by push_cast; ring⟩
    · simp only [hy, ite_false]
      obtain ⟨c, hc⟩ := h1
      exact ⟨-c, by push_cast; rw [mul_neg, ← hc]; omega⟩

/-- the holonomy of a walk in the L-shaped surface, modulo common divisors -/
lemma walk_dvd {g g' : ℤ} (h1 : g ∣ w) (h2 : g ∣ p) (h3 : g' ∣ h) (h4 : g' ∣ k)
    {z z' : LSq w p h k} {a : ℤ × ℤ} (hw : Walk (rL v) (uL v) z z' a) :
    g ∣ a.1 - ((z'.1.1 : ℤ) - z.1.1) ∧ g' ∣ a.2 - ((z'.1.2 : ℤ) - z.1.2) := by
  induction hw with
  | refl => simp
  | @right j a _ ih =>
    obtain ⟨e1, e2⟩ := rL_dvd v h1 h2 j
    refine ⟨?_, ?_⟩
    · convert dvd_sub ih.1 e1 using 1; simp only [Prod.fst_add]; ring
    · rw [e2]; simpa using ih.2
  | @left j a _ ih =>
    obtain ⟨e1, e2⟩ := rL_dvd v h1 h2 ((rL v)⁻¹ j)
    rw [ai] at e1 e2
    refine ⟨?_, ?_⟩
    · convert dvd_add ih.1 e1 using 1; simp only [Prod.fst_sub]; ring
    · rw [← e2]; simpa using ih.2
  | @up j a _ ih =>
    obtain ⟨e1, e2⟩ := uL_dvd v h3 h4 j
    refine ⟨?_, ?_⟩
    · rw [e2]; simpa using ih.1
    · convert dvd_sub ih.2 e1 using 1; simp only [Prod.snd_add]; ring
  | @down j a _ ih =>
    obtain ⟨e1, e2⟩ := uL_dvd v h3 h4 ((uL v)⁻¹ j)
    rw [ai] at e1 e2
    refine ⟨?_, ?_⟩
    · rw [← e2]; simpa using ih.1
    · convert dvd_add ih.2 e1 using 1; simp only [Prod.snd_sub]; ring

/-- the integer model of a primitive orbit has coprime widths and coprime heights -/
lemma coprime_of_prim (hp : lattice (rL v) (uL v) = ⊤) : Nat.Coprime w p ∧ Nat.Coprime h k := by
  have key : ∀ a ∈ lattice (rL v) (uL v),
      ((Nat.gcd w p : ℕ) : ℤ) ∣ a.1 ∧ ((Nat.gcd h k : ℕ) : ℤ) ∣ a.2 := by
    intro a ha
    refine AddSubgroup.closure_induction (fun a ha => ?_) ⟨dvd_zero _, dvd_zero _⟩
      (fun a b _ _ h1 h2 => ⟨dvd_add h1.1 h2.1, dvd_add h1.2 h2.2⟩)
      (fun a _ h1 => ⟨(dvd_neg).2 h1.1, (dvd_neg).2 h1.2⟩) ha
    obtain ⟨i, hi⟩ := ha
    have := walk_dvd v (Int.natCast_dvd_natCast.2 (Nat.gcd_dvd_left w p))
      (Int.natCast_dvd_natCast.2 (Nat.gcd_dvd_right w p))
      (Int.natCast_dvd_natCast.2 (Nat.gcd_dvd_left h k))
      (Int.natCast_dvd_natCast.2 (Nat.gcd_dvd_right h k)) hi
    simpa using this
  have h1 := (key (1, 0) (by rw [hp]; trivial)).1
  have h2 := (key (0, 1) (by rw [hp]; trivial)).2
  exact ⟨by exact_mod_cast Int.eq_one_of_dvd_one (by positivity) h1,
    by exact_mod_cast Int.eq_one_of_dvd_one (by positivity) h2⟩

end Prim

/-- **a model of a primitive orbit is the reduced one** -/
lemma isModelR_of_prim {n : ℕ} {z : ℝ × ℝ} {O : data.Orb} (H : IsModel n z O)
    (hO : data.IsPrimOrbit n O) : IsModelR n z O := by
  obtain ⟨w, p, h, k, v, rfl, rfl, rfl⟩ := H
  obtain ⟨Y, -, hY, hp⟩ := hO
  have h1 : Prim (model w p h k) := (data.prim_orbit _ _ hY).1 hp
  rw [model, dite_eq_left v] at h1
  have h2 := (@prim_ofPair _ (fintypeL v) _ _ (isH2_L v)).1 h1
  obtain ⟨c1, c2⟩ := coprime_of_prim v h2
  exact ⟨(w, p, h, k), ⟨v, c1, c2, rfl⟩, rfl, rfl⟩

/-! ## Sending a primitive direction to the horizontal -/

/-- the surface after a word in the shear (`true`) and the quarter turn (`false`) -/
def act : List Bool → Surf → Surf
  | [], Y => Y
  | true :: l, Y => shear (act l Y)
  | false :: l, Y => turn (act l Y)

/-- the directions, in the coordinates of `Y`, of the steps right and up in `act l Y`: a shear
replaces `(r, u)` by `(r, u r⁻¹)`, a quarter turn by `(u⁻¹, r)` -/
def dirs : List Bool → (ℤ × ℤ) × (ℤ × ℤ)
  | [] => ((1, 0), (0, 1))
  | true :: l => ((dirs l).1, (dirs l).2 - (dirs l).1)
  | false :: l => (-(dirs l).2, (dirs l).1)

lemma dirs_append_true (l : List Bool) : dirs (l ++ [true]) =
    (((dirs l).1.1 - (dirs l).1.2, (dirs l).1.2), ((dirs l).2.1 - (dirs l).2.2, (dirs l).2.2)) := by
  induction l with
  | nil => simp [dirs]
  | cons b l ih =>
    cases b
    · rw [List.cons_append, dirs, ih, dirs]
      simp only [Prod.mk.injEq, Prod.neg_mk, Prod.fst_neg, Prod.snd_neg]
      exact ⟨⟨by ring, trivial⟩, trivial⟩
    · rw [List.cons_append, dirs, ih, dirs]
      simp only [Prod.mk.injEq, Prod.mk_sub_mk, Prod.fst_sub, Prod.snd_sub]
      exact ⟨trivial, by ring, trivial⟩

lemma dirs_append_false (l : List Bool) : dirs (l ++ [false]) =
    (((dirs l).1.2, -(dirs l).1.1), ((dirs l).2.2, -(dirs l).2.1)) := by
  induction l with
  | nil => simp [dirs]
  | cons b l ih =>
    cases b
    · rw [List.cons_append, dirs, ih, dirs]; simp
    · rw [List.cons_append, dirs, ih, dirs]
      simp only [Prod.mk.injEq, Prod.mk_sub_mk, Prod.fst_sub, Prod.snd_sub]
      exact ⟨trivial, trivial, by ring⟩

/-- some word has the direction `(x, y)` as its step right -/
def Reach (x y : ℤ) : Prop := ∃ l, (dirs l).1 = (x, y)

lemma Reach.sub {x y : ℤ} (H : Reach x y) : Reach (x - y) y := by
  obtain ⟨l, hl⟩ := H; exact ⟨l ++ [true], by rw [dirs_append_true, hl]⟩

lemma Reach.turn {x y : ℤ} (H : Reach x y) : Reach y (-x) := by
  obtain ⟨l, hl⟩ := H; exact ⟨l ++ [false], by rw [dirs_append_false, hl]⟩

lemma Reach.neg {x y : ℤ} (H : Reach x y) : Reach (-x) (-y) := H.turn.turn

lemma Reach.add {x y : ℤ} (H : Reach x y) : Reach (x + y) y := by
  have h1 := H.turn.sub.turn.sub.turn.neg
  convert h1 using 1 <;> ring

lemma Reach.add' {x y : ℤ} (H : Reach x y) : Reach x (y + x) := by
  have h1 := H.turn.sub.turn.neg
  convert h1 using 1 <;> ring

lemma Reach.sub' {x y : ℤ} (H : Reach x y) : Reach x (y - x) := by
  have h1 := H.turn.add.turn.neg
  convert h1 using 1 <;> ring

/-- **every primitive direction is sent to the horizontal by a word** -/
theorem reach_of_coprime {x y : ℤ} (H : IsCoprime x y) : Reach x y := by
  have key : ∀ n : ℕ, ∀ x y : ℤ, x.natAbs + y.natAbs ≤ n → IsCoprime x y → Reach x y := by
    intro n
    induction n with
    | zero =>
      rintro x y hn ⟨a, b, e⟩
      have h1 : x = 0 := by omega
      have h2 : y = 0 := by omega
      subst h1; subst h2; simp at e
    | succ n ih =>
      rintro x y hn ⟨a, b, e⟩
      have e1 : Reach 1 0 := ⟨[], rfl⟩
      by_cases hy : y = 0
      · subst hy
        rw [mul_zero, add_zero, mul_comm] at e
        rcases Int.isUnit_iff.1 (IsUnit.of_mul_eq_one _ e) with rfl | rfl
        · exact e1
        · simpa using e1.neg
      by_cases hx : x = 0
      · subst hx
        rw [mul_zero, zero_add, mul_comm] at e
        rcases Int.isUnit_iff.1 (IsUnit.of_mul_eq_one _ e) with rfl | rfl
        · simpa using e1.turn.neg
        · simpa using e1.turn
      rcases le_total y.natAbs x.natAbs with hle | hle
      · by_cases hs : (0 < x ∧ 0 < y) ∨ (x < 0 ∧ y < 0)
        · have := (ih (x - y) y (by omega) ⟨a, a + b, by linear_combination e⟩).add
          simpa using this
        · have := (ih (x + y) y (by omega) ⟨a, b - a, by linear_combination e⟩).sub
          simpa using this
      · by_cases hs : (0 < x ∧ 0 < y) ∨ (x < 0 ∧ y < 0)
        · have := (ih x (y - x) (by omega) ⟨a + b, b, by linear_combination e⟩).add'
          simpa using this
        · have := (ih x (y + x) (by omega) ⟨a - b, b, by linear_combination e⟩).sub'
          simpa using this
  exact key _ x y le_rfl H

open Classical in
/-- **the surface `Y` with the primitive direction `v` sent to the horizontal** -/
noncomputable def surfV (Y : Surf) (v : ℤ × ℤ) : Surf :=
  if h : ∃ l, (dirs l).1 = v then act h.choose Y else Y

lemma size_shear (Y : Surf) : size (shear Y) = size Y := Quotient.inductionOn Y fun _ => rfl

lemma size_turn (Y : Surf) : size (turn Y) = size Y := Quotient.inductionOn Y fun _ => rfl

lemma size_act (l : List Bool) (Y : Surf) : size (act l Y) = size Y := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    cases b
    · exact (size_turn _).trans ih
    · exact (size_shear _).trans ih

lemma orbit_act (l : List Bool) (Y : Surf) : data.orbit (act l Y) = data.orbit Y := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    cases b
    · exact (Quot.sound (r := Move) (Or.inr rfl)).symm.trans ih
    · exact (Quot.sound (r := Move) (Or.inl rfl)).symm.trans ih

/-- the surface seen in another direction is in the same orbit -/
lemma surfV_mem {n : ℕ} {O : data.Orb} {Y : Surf} (hY : Y ∈ orb n O) (v : ℤ × ℤ) :
    surfV Y v ∈ orb n O := by
  obtain ⟨h1, h2⟩ := mem_filterProp.1 hY
  unfold surfV
  split_ifs with h
  · refine mem_filterProp.2 ⟨mem_surfs.2 ?_, (orbit_act _ _).trans h2⟩
    rw [size_act]; exact mem_surfs.1 h1
  · exact hY

/-! ## The counting functions -/

/-- a primitive vector of `ℤ²`, one of each pair `v`, `-v` -/
def Prm (v : ℤ × ℤ) : Prop := IsCoprime v.1 v.2 ∧ (0 < v.2 ∨ v.2 = 0 ∧ 0 < v.1)

/-- the length of `D v`, `D = diag(s, s⁻¹)` -/
noncomputable def lenD (s : ℝ) (v : ℤ × ℤ) : ℝ := √((s * v.1) ^ 2 + (v.2 / s) ^ 2)

lemma finite_lenD {s : ℝ} (hs : 0 < s) (R : ℝ) : {v : ℤ × ℤ | lenD s v ≤ R}.Finite := by
  set K := ⌈max (R / s) (R * s)⌉
  refine ((Set.finite_Icc (-K) K).prod (Set.finite_Icc (-K) K)).subset ?_
  rintro ⟨x, y⟩ hv
  have hv' : √((s * x) ^ 2 + (y / s) ^ 2) ≤ R := hv
  have h1 : |s * (x : ℝ)| ≤ R := (Real.abs_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))).trans hv'
  have h2 : |(y : ℝ) / s| ≤ R := (Real.abs_le_sqrt (le_add_of_nonneg_left (sq_nonneg _))).trans hv'
  rw [abs_mul, abs_of_pos hs] at h1
  rw [abs_div, abs_of_pos hs, div_le_iff₀ hs] at h2
  have h3 : |(x : ℝ)| ≤ K :=
    (((le_div_iff₀' hs).2 h1).trans (le_max_left _ _)).trans (Int.le_ceil _)
  have h4 : |(y : ℝ)| ≤ K := (h2.trans (le_max_right _ _)).trans (Int.le_ceil _)
  rw [abs_le] at h3 h4
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · exact_mod_cast h3.1
  · exact_mod_cast h3.2
  · exact_mod_cast h4.1
  · exact_mod_cast h4.2

section Counts

variable {n : ℕ} {O : data.Orb} (Y₀ : {Y // Y ∈ orb n O}) (s : ℝ)

/-- (D) the number of unoriented primitive vectors `v` of the cusp `c` with `|D v| ≤ R` -/
noncomputable def Ncl (c : Cusp n O) (R : ℝ) : ℝ :=
  ({v : ℤ × ℤ | Prm v ∧ cuspOf Y₀ (surfV Y₀.1 v) = c ∧ lenD s v ≤ R}.ncard : ℝ)

/-- (D) the same for `|D v| < R` and `v` not on the axes -/
noncomputable def Nop (c : Cusp n O) (R : ℝ) : ℝ :=
  ({v : ℤ × ℤ | Prm v ∧ cuspOf Y₀ (surfV Y₀.1 v) = c ∧ (v.1 ≠ 0 ∧ v.2 ≠ 0) ∧
    lenD s v < R}.ncard : ℝ)

variable {s}

lemma Nop_le (hs : 0 < s) (c : Cusp n O) (R : ℝ) : Nop Y₀ s c R ≤ Ncl Y₀ s c R := by
  unfold Nop Ncl
  have h : {v : ℤ × ℤ | Prm v ∧ cuspOf Y₀ (surfV Y₀.1 v) = c ∧ lenD s v ≤ R}.Finite :=
    (finite_lenD hs R).subset fun v hv => hv.2.2
  exact_mod_cast Set.ncard_le_ncard (by rintro v ⟨h1, h2, -, h3⟩; exact ⟨h1, h2, h3.le⟩) h

/-- "Omitting the axes costs `O(1)`, and squeezing gives strict cutoffs" -/
lemma Ncl_le (hs : 0 < s) (c : Cusp n O) {R' R : ℝ} (h : R' < R) :
    Ncl Y₀ s c R' ≤ Nop Y₀ s c R + 2 := by
  unfold Nop Ncl
  have h1 : {v : ℤ × ℤ | Prm v ∧ cuspOf Y₀ (surfV Y₀.1 v) = c ∧ lenD s v ≤ R'} ⊆
      {v : ℤ × ℤ | Prm v ∧ cuspOf Y₀ (surfV Y₀.1 v) = c ∧ (v.1 ≠ 0 ∧ v.2 ≠ 0) ∧ lenD s v < R} ∪
        {(1, 0), (0, 1)} := by
    rintro ⟨x, y⟩ ⟨h2, h3, h4⟩
    by_cases hx : x = 0
    · subst hx
      refine Or.inr (Or.inr ?_)
      obtain ⟨⟨a, b, e⟩, h5⟩ := h2
      dsimp only at e h5
      rw [mul_zero, zero_add, mul_comm] at e
      rcases Int.isUnit_iff.1 (IsUnit.of_mul_eq_one _ e) with rfl | rfl
      · rfl
      · omega
    by_cases hy : y = 0
    · subst hy
      refine Or.inr (Or.inl ?_)
      obtain ⟨⟨a, b, e⟩, h5⟩ := h2
      dsimp only at e h5
      rw [mul_zero, add_zero, mul_comm] at e
      rcases Int.isUnit_iff.1 (IsUnit.of_mul_eq_one _ e) with rfl | rfl
      · rfl
      · omega
    · exact Or.inl ⟨h2, h3, ⟨hx, hy⟩, h4.trans_lt h⟩
  have hf : {v : ℤ × ℤ | Prm v ∧ cuspOf Y₀ (surfV Y₀.1 v) = c ∧ (v.1 ≠ 0 ∧ v.2 ≠ 0) ∧
      lenD s v < R}.Finite := (finite_lenD hs R).subset fun v hv => hv.2.2.2.le
  have h2 := (Set.ncard_le_ncard h1 (hf.union (Set.toFinite _))).trans (Set.ncard_union_le _ _)
  have h3 : ({(1, 0), (0, 1)} : Set (ℤ × ℤ)).ncard = 2 := Set.ncard_pair (by simp)
  rw [h3] at h2
  exact_mod_cast h2

variable (s)

/-- (D) **the augmented count at cutoff `L`** (Definition 15.3) of the surface of area one
`D Y₀ / √n`: a primitive direction `v` of the cusp `c` has the cylinders and pairs of loops of the
representative of `c`, with lengths `|D v| w / √n`; those of length below `L` are counted, the pairs
with weight `1/2`, the axes excluded -/
noncomputable def augY (L : ℝ) : ℝ :=
  ∑ c : Cusp n O, (∑ i, Nop Y₀ s c (√n * L / (lens c.rep).wd i) +
    (1 / 2) * ∑ j, Nop Y₀ s c (√n * L / (lens c.rep).ps j))

/-- **Veech's lattice orbit formula** ([Le06, Lemma 2 and its proof]; tex 5782–5787): "unoriented
density `3/π` per squared radius, split among cusps in proportion to cusp width", for the cusp `c`
-/
def VeechAt (c : Cusp n O) : Prop :=
  Tendsto (fun R => Ncl Y₀ s c R / R ^ 2) atTop (𝓝 (3 / π * ((c.width : ℝ) / (orb n O).card)))

variable {s}

/-- **data for the input of Lemma 15.5 follows from Veech's formula** -/
noncomputable def cuspCount (hs : 0 < s) (hn : 0 < n) (hV : ∀ c, VeechAt Y₀ s c) (z : ℝ × ℝ)
    (aug : ℝ × ℝ → ℝ → ℝ) (haug : ∀ L, aug z L = augY Y₀ s L) : CuspCount n O z aug where
  N := Ncl Y₀ s
  veech := hV
  K := ∑ c : Cusp n O, (∑ _i : Fin (lens c.rep).nw, (2 : ℝ) +
    (1 / 2) * ∑ _j : Fin (lens c.rep).np, (2 : ℝ))
  aug_le L := by
    rw [haug, augY]
    refine le_add_of_le_of_nonneg (Finset.sum_le_sum fun c _ => add_le_add
      (Finset.sum_le_sum fun i _ => Nop_le Y₀ hs c _) (mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum fun j _ => Nop_le Y₀ hs c _) (by norm_num))) (by positivity)
  aug_ge L' L h := by
    have hn' : (0 : ℝ) < √n := Real.sqrt_pos.2 (by exact_mod_cast hn)
    have hlt : ∀ {a : ℝ}, 0 < a → √n * L' / a < √n * L / a := fun ha =>
      div_lt_div_of_pos_right (mul_lt_mul_of_pos_left h hn') ha
    rw [haug, augY, sub_le_iff_le_add, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun c _ => ?_
    have h1 : ∑ i, Ncl Y₀ s c (√n * L' / (lens c.rep).wd i) ≤
        ∑ i, Nop Y₀ s c (√n * L / (lens c.rep).wd i) + ∑ _i : Fin (lens c.rep).nw, (2 : ℝ) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun i _ => Ncl_le Y₀ hs c (hlt ((lens c.rep).wd_pos i))
    have h2 : ∑ j, Ncl Y₀ s c (√n * L' / (lens c.rep).ps j) ≤
        ∑ j, Nop Y₀ s c (√n * L / (lens c.rep).ps j) + ∑ _j : Fin (lens c.rep).np, (2 : ℝ) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun j _ => Ncl_le Y₀ hs c (hlt ((lens c.rep).ps_pos j))
    linarith

end Counts

/-! ## The augmented count of a table -/

/-- the integer L-shaped surface as a surface of its orbit -/
noncomputable def base {w p h k : ℕ} (v : Valid w p h k) :
    {Y // Y ∈ orb (h * w + k * p) (data.orbit (model w p h k))} :=
  ⟨model w p h k, mem_filterProp.2 ⟨lModels.model_mem w p h k v.hp v.hpw v.hh v.hk, rfl⟩⟩

/-- the diagonal map `diag(s, s⁻¹)` with `s² = (h + k)/w` makes the bounding box a square -/
noncomputable def side (w h k : ℕ) : ℝ := √(((h : ℝ) + k) / w)

lemma side_pos {w p h k : ℕ} (v : Valid w p h k) : 0 < side w h k := by
  have h1 : (0 : ℝ) < w := by exact_mod_cast v.hp.trans v.hpw
  have h2 : (0 : ℝ) < h := by exact_mod_cast v.hh
  exact Real.sqrt_pos.2 (by positivity)

open Classical in
/-- (D) **the augmented count of the table with the parameters `z`** (Definition 15.3), for a table
with an integer model -/
noncomputable def aug (z : ℝ × ℝ) (L : ℝ) : ℝ :=
  if H : ∃ q, RData z q then
    augY (base H.choose_spec.v) (side H.choose.1 H.choose.2.2.1 H.choose.2.2.2) L
  else 0

lemma aug_eq {z : ℝ × ℝ} {q : ℕ × ℕ × ℕ × ℕ} (h : RData z q) (L : ℝ) :
    aug z L = augY (base h.v) (side q.1 q.2.2.1 q.2.2.2) L := by
  have key : ∀ q' (h' : RData z q'), augY (base h'.v) (side q'.1 q'.2.2.1 q'.2.2.2) L =
      augY (base h.v) (side q.1 q.2.2.1 q.2.2.2) L := fun q' h' => by
    obtain rfl := h'.unique h; rfl
  have H : ∃ q, RData z q := ⟨q, h⟩
  rw [aug, dite_eq_left H]
  exact key _ H.choose_spec

/-- **Veech's lattice orbit formula for the integer L-shaped surfaces** -/
def VeechFormula : Prop :=
  ∀ w p h k (v : Valid w p h k), Nat.Coprime w p → Nat.Coprime h k →
    ∀ c, VeechAt (base v) (side w h k) c

/-- **Lemma 15.5 from Veech's formula** (tex 5771–5790): its input for the reduced integer models -/
theorem cuspInputsR (hV : VeechFormula) : Nonempty (CuspInputs data IsModelR aug) := by
  have key : ∀ n z0 O, IsModelR n z0 O → Nonempty (CuspGeom data n O z0 aug) := by
    rintro n z0 O ⟨⟨w, p, h, k⟩, H, rfl, rfl⟩
    have v : Valid w p h k := H.v
    have hn : 0 < h * w + k * p :=
      Nat.add_pos_left (Nat.mul_pos v.hh (v.hp.trans v.hpw)) _
    exact ⟨(cuspCount (base v) (side_pos v) hn (hV w p h k v H.c1 H.c2) z0 aug
      (aug_eq H)).toCuspGeom hn (base v)⟩
  exact ⟨fun n z0 O H => (key n z0 O H).some⟩

end Sq

/-! ## The open excess -/

/-- **The favorable models persist on open sets** (step "A favorable model" of the proof of
Theorem 15.1). The proof is by the persistence of the diagrams; the model of the favorable
primitive orbit is the reduced one -/
theorem open_excess_of_lemma154 (hMcD : McMullenDistinct Sq.data Sq.wp) (hV : Sq.VeechFormula)
    (h154 : Lemma154 lDiagInputs Sq.IsModelR Sq.aug) : Table.LShape_open_excessStatement := by
  intro U hU hne hsub
  obtain ⟨C⟩ := Sq.cuspInputsR hV
  have h155 := lemma155_of_cusps C
  have hπ := Real.pi_pos
  set T := Sq.stInputs
  -- Lemma 15.10 for the box `U`, then a favorable primitive orbit of large degree (Prop. 15.9)
  obtain ⟨N0, hN0⟩ := lemma1510 Sq.lModels hMcD U hU hne hsub
  obtain ⟨n, hn, hodd, O, hO, hB⟩ := T.prop159 (max N0 5)
  have h5 : 5 ≤ n := (le_max_right _ _).trans hn.le
  have hN : N0 ≤ n := (le_max_left _ _).trans hn.le
  obtain ⟨z0, hz0U, hmod'⟩ := hN0 n hN hodd O hO (Sq.mcMullenWP n h5 hodd O hO)
  have hmod : Sq.IsModelR n z0 O := Sq.isModelR_of_prim hmod' hO
  -- the gain `η` (Lemma 15.5)
  set η := (3 / π * T.B n O - 10 / π) / 2 with hη
  have hgap : 10 / π < 3 / π * T.B n O := by
    rw [div_mul_eq_mul_div, div_lt_div_iff_of_pos_right hπ]
    linarith
  have hη0 : 0 < η := by rw [hη]; linarith
  have h155' := h155 n z0 O hmod
  rw [show Sq.data.B n O = T.B n O from rfl] at h155'
  have hev : ∀ᶠ L in atTop, 10 / π + η < Sq.aug z0 L / L ^ 2 :=
    h155'.eventually (lt_mem_nhds (by rw [hη]; linarith))
  obtain ⟨L0, hL0⟩ := eventually_atTop.1 hev
  have h2pow : Tendsto (fun m : ℕ => (2 : ℝ) ^ m / 2) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num)).atTop_div_const (by norm_num)
  obtain ⟨M', hM⟩ := eventually_atTop.1 (h2pow.eventually (eventually_ge_atTop (max L0 1)))
  refine ⟨η, hη0, M', fun m hm => ?_⟩
  set L := (2 : ℝ) ^ m / 2 with hLdef
  have hLL0 : L0 ≤ L := (le_max_left _ _).trans (hM m hm)
  have hL2 : 0 < L ^ 2 := by have := (le_max_right _ _).trans (hM m hm); positivity
  have haug : (10 / π + η) * L ^ 2 < Sq.aug z0 L := by
    have := hL0 L hLL0
    rwa [lt_div_iff₀ hL2] at this
  -- Lemma 15.4 near the model, and Lemma 15.2 at the perturbed table
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hU z0 hz0U
  obtain ⟨z1, hz1, hdist, hcyl⟩ := h154 n z0 O hmod L ε hε
  have hz1U : z1 ∈ U := hball (Metric.mem_ball.2 hdist)
  have hcard := (lDiagInputs z1 hz1).card_genCyl (J := Iio L) bddAbove_Iio
  -- persistence of the finite list of diagonals
  obtain ⟨W, hW, hz1W, hWp⟩ := diagPersist z1 hz1 L
  refine ⟨W ∩ U, inter_subset_right, hW.inter hU, ⟨z1, hz1W, hz1U⟩, fun z hz => ?_⟩
  have hzp : z ∈ lParams := hsub hz.2
  have h1 := hWp z ⟨hz.1, hzp⟩
  have h2 : (genDiag z (Iio L)).ncard ≤ (genDiag z (Iic ((2 : ℝ) ^ m / 2))).ncard :=
    Set.ncard_le_ncard (genDiag_mono Iio_subset_Iic_self)
      ((lDiagInputs z hzp).finite_genDiag_Iic _)
  have h3 := (lDiagInputs z hzp).genDiag_le_N (2 ^ m)
  have hchain : Sq.aug z0 L ≤ 2 * ((Table.LShape z.1 z.2).N (2 ^ m) : ℝ) := by
    have h4 : ((lDiagInputs z1 hz1).genCyl (Iio L)).ncard ≤
        2 * (Table.LShape z.1 z.2).N (2 ^ m) := by
      rw [hcard]; exact Nat.mul_le_mul_left 2 (h1.trans (h2.trans h3))
    have h5 : (((lDiagInputs z1 hz1).genCyl (Iio L)).ncard : ℝ) ≤
        2 * ((Table.LShape z.1 z.2).N (2 ^ m) : ℝ) := by exact_mod_cast h4
    linarith
  have hL4 : L ^ 2 = (4 : ℝ) ^ m / 4 := by
    rw [hLdef, div_pow, ← pow_mul, mul_comm, pow_mul]
    norm_num
  rw [hL4] at haug
  have hid : (10 / π + η) * ((4 : ℝ) ^ m / 4) = 2 * ((4 : ℝ) ^ m * (5 / (4 * π) + η / 8)) := by
    field_simp
    ring
  linarith

/-- Lemma 15.2 for the tables, without input -/
theorem lshape_diagonals₀ : Table.LShape_N_eq_diagonalsStatement :=
  fun ha ha1 hb hb1 => Table.LShape_N_eq_diagonals_of_geometry ha ha1 hb hb1 (lDiagInputs _ _)

end RationalBilliards
