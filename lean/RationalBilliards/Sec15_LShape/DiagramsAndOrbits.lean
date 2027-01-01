/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec14_Billiards.CountingStatements
import Mathlib.Data.Int.CardIntervalMod

/-!
# Lemmas 15.6 and 15.10 from cylinder diagrams and orbits

**Lemma 15.6** (`STDiagrams.lemma156`): the sums over the `n`-square surfaces in `H(2)` from their
description by cylinder diagrams (one cylinder: ordered triples of loop lengths with a twist; two
cylinders: widths, heights and twists; [LR06, Sections 2–3]), which is proved for the constructed
surfaces in `Sec15_LShape/CylinderDiagrams.lean`. **Lemma 15.10**: every primitive orbit has an
L-shaped model, from
the classification of the orbits (`Sq.mcMullenDistinct`).
-/

open Filter Topology Real Finset

namespace RationalBilliards
namespace STCount

/-- The quadruples `(u, v, r, s)` of positive integers with `u r + v s = n`. -/
def quad (n : ℕ) : Finset (ℕ × ℕ × ℕ × ℕ) :=
  (Icc 1 n ×ˢ Icc 1 n ×ˢ Icc 1 n ×ˢ Icc 1 n).filter
    (fun q => q.1 * q.2.2.1 + q.2.1 * q.2.2.2 = n)

lemma mem_quad {n : ℕ} {q : ℕ × ℕ × ℕ × ℕ} :
    q ∈ quad n ↔ 0 < q.1 ∧ 0 < q.2.1 ∧ 0 < q.2.2.1 ∧ 0 < q.2.2.2 ∧
      q.1 * q.2.2.1 + q.2.1 * q.2.2.2 = n := by
  obtain ⟨u, v, r, s⟩ := q
  simp only [quad, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨⟨hu, -⟩, ⟨hv, -⟩, ⟨hr, -⟩, ⟨hs, -⟩⟩, h⟩
    exact ⟨hu, hv, hr, hs, h⟩
  · rintro ⟨hu, hv, hr, hs, h⟩
    refine ⟨⟨⟨hu, ?_⟩, ⟨hv, ?_⟩, ⟨hr, ?_⟩, ⟨hs, ?_⟩⟩, h⟩ <;> nlinarith

/-- The bijection `(u, v, r, s) ↦ (u, u + v, r - s, s)` from `{r > s}` onto `{u < v}`. -/
lemma sum_quad_lt {M : Type*} [AddCommMonoid M] (n : ℕ) (f : ℕ × ℕ × ℕ × ℕ → M) :
    ∑ q ∈ (quad n).filter (fun q => q.1 < q.2.1), f q =
      ∑ q ∈ (quad n).filter (fun q => q.2.2.2 < q.2.2.1),
        f (q.1, q.1 + q.2.1, q.2.2.1 - q.2.2.2, q.2.2.2) := by
  symm
  refine Finset.sum_nbij' (fun q => (q.1, q.1 + q.2.1, q.2.2.1 - q.2.2.2, q.2.2.2))
    (fun q => (q.1, q.2.1 - q.1, q.2.2.1 + q.2.2.2, q.2.2.2)) ?_ ?_ ?_ ?_ (fun _ _ => rfl)
  · rintro ⟨u, v, r, s⟩ hq
    simp only [Finset.mem_filter, mem_quad] at hq ⊢
    obtain ⟨⟨hu, hv, hr, hs, h⟩, hrs⟩ := hq
    obtain ⟨d, rfl⟩ : ∃ d, r = s + d := ⟨r - s, by omega⟩
    refine ⟨⟨hu, by omega, by omega, hs, ?_⟩, by omega⟩
    rw [show s + d - s = d by omega, ← h]
    ring
  · rintro ⟨u, v, r, s⟩ hq
    simp only [Finset.mem_filter, mem_quad] at hq ⊢
    obtain ⟨⟨hu, hv, hr, hs, h⟩, huv⟩ := hq
    obtain ⟨d, rfl⟩ : ∃ d, v = u + d := ⟨v - u, by omega⟩
    refine ⟨⟨hu, by omega, by omega, hs, ?_⟩, by omega⟩
    rw [show u + d - u = d by omega, ← h]
    ring
  · rintro ⟨u, v, r, s⟩ hq
    simp only [Finset.mem_filter] at hq
    obtain ⟨-, hlt⟩ := hq
    simp only [Prod.mk.injEq]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> first | trivial | omega
  · rintro ⟨u, v, r, s⟩ hq
    simp only [Finset.mem_filter] at hq
    obtain ⟨-, hlt⟩ := hq
    simp only [Prod.mk.injEq]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> first | trivial | omega

/-- The bijection `(u, v, r, s) ↦ (u + v, v, r, s - r)` from `{r < s}` onto `{u > v}`. -/
lemma sum_quad_gt {M : Type*} [AddCommMonoid M] (n : ℕ) (f : ℕ × ℕ × ℕ × ℕ → M) :
    ∑ q ∈ (quad n).filter (fun q => q.2.1 < q.1), f q =
      ∑ q ∈ (quad n).filter (fun q => q.2.2.1 < q.2.2.2),
        f (q.1 + q.2.1, q.2.1, q.2.2.1, q.2.2.2 - q.2.2.1) := by
  symm
  refine Finset.sum_nbij' (fun q => (q.1 + q.2.1, q.2.1, q.2.2.1, q.2.2.2 - q.2.2.1))
    (fun q => (q.1 - q.2.1, q.2.1, q.2.2.1, q.2.2.2 + q.2.2.1)) ?_ ?_ ?_ ?_ (fun _ _ => rfl)
  · rintro ⟨u, v, r, s⟩ hq
    simp only [Finset.mem_filter, mem_quad] at hq ⊢
    obtain ⟨⟨hu, hv, hr, hs, h⟩, hrs⟩ := hq
    obtain ⟨d, rfl⟩ : ∃ d, s = r + d := ⟨s - r, by omega⟩
    refine ⟨⟨by omega, hv, hr, by omega, ?_⟩, by omega⟩
    rw [show r + d - r = d by omega, ← h]
    ring
  · rintro ⟨u, v, r, s⟩ hq
    simp only [Finset.mem_filter, mem_quad] at hq ⊢
    obtain ⟨⟨hu, hv, hr, hs, h⟩, huv⟩ := hq
    obtain ⟨d, rfl⟩ : ∃ d, u = v + d := ⟨u - v, by omega⟩
    refine ⟨⟨by omega, hv, hr, by omega, ?_⟩, by omega⟩
    rw [show v + d - v = d by omega, ← h]
    ring
  · rintro ⟨u, v, r, s⟩ hq
    simp only [Finset.mem_filter] at hq
    obtain ⟨-, hlt⟩ := hq
    simp only [Prod.mk.injEq]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> first | trivial | omega
  · rintro ⟨u, v, r, s⟩ hq
    simp only [Finset.mem_filter] at hq
    obtain ⟨-, hlt⟩ := hq
    simp only [Prod.mk.injEq]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> first | trivial | omega

/-- Splitting a sum over `quad n` according to the order of `u, v`. -/
lemma sum_quad_split {M : Type*} [AddCommMonoid M] (n : ℕ) (f : ℕ × ℕ × ℕ × ℕ → M) :
    ∑ q ∈ quad n, f q = ∑ q ∈ (quad n).filter (fun q => q.1 = q.2.1), f q +
      ∑ q ∈ (quad n).filter (fun q => q.1 < q.2.1), f q +
      ∑ q ∈ (quad n).filter (fun q => q.2.1 < q.1), f q := by
  have h1 := (Finset.sum_filter_add_sum_filter_not (quad n) (fun q => q.1 = q.2.1) f).symm
  have h2 := (Finset.sum_filter_add_sum_filter_not ((quad n).filter fun q => ¬ q.1 = q.2.1)
    (fun q => q.1 < q.2.1) f).symm
  rw [Finset.filter_filter, Finset.filter_filter] at h2
  have e1 : ((quad n).filter fun q => ¬ q.1 = q.2.1 ∧ q.1 < q.2.1) =
      (quad n).filter (fun q => q.1 < q.2.1) := Finset.filter_congr fun q _ => by omega
  have e2 : ((quad n).filter fun q => ¬ q.1 = q.2.1 ∧ ¬ q.1 < q.2.1) =
      (quad n).filter (fun q => q.2.1 < q.1) := Finset.filter_congr fun q _ => by omega
  rw [e1, e2] at h2
  rw [h1, h2, add_assoc]

/-- The same splitting according to the order of `r, s`. -/
lemma sum_quad_split' {M : Type*} [AddCommMonoid M] (n : ℕ) (f : ℕ × ℕ × ℕ × ℕ → M) :
    ∑ q ∈ quad n, f q = ∑ q ∈ (quad n).filter (fun q => q.2.2.1 = q.2.2.2), f q +
      ∑ q ∈ (quad n).filter (fun q => q.2.2.2 < q.2.2.1), f q +
      ∑ q ∈ (quad n).filter (fun q => q.2.2.1 < q.2.2.2), f q := by
  have h1 := (Finset.sum_filter_add_sum_filter_not (quad n) (fun q => q.2.2.1 = q.2.2.2) f).symm
  have h2 := (Finset.sum_filter_add_sum_filter_not ((quad n).filter fun q => ¬ q.2.2.1 = q.2.2.2)
    (fun q => q.2.2.2 < q.2.2.1) f).symm
  rw [Finset.filter_filter, Finset.filter_filter] at h2
  have e1 : ((quad n).filter fun q => ¬ q.2.2.1 = q.2.2.2 ∧ q.2.2.2 < q.2.2.1) =
      (quad n).filter (fun q => q.2.2.2 < q.2.2.1) := Finset.filter_congr fun q _ => by omega
  have e2 : ((quad n).filter fun q => ¬ q.2.2.1 = q.2.2.2 ∧ ¬ q.2.2.2 < q.2.2.1) =
      (quad n).filter (fun q => q.2.2.1 < q.2.2.2) := Finset.filter_congr fun q _ => by omega
  rw [e1, e2] at h2
  rw [h1, h2, add_assoc]

/-- **The combinatorial core of Ramanujan's identity**:
`2 ∑_{ur+vs=n} uv = ∑_{r = s} (u² + uv + v²) - ∑_{u = v} u²`.  With
`g(u, v) = u² - uv + v²` one has `g(u, u+v) = g(u+v, v) = u² + uv + v²`, and the two bijections
`{r > s} → {u < v}`, `{r < s} → {u > v}` compare the sums of `g` and of `u² + uv + v²`. -/
theorem two_sum_quad_mul (n : ℕ) :
    2 * ∑ q ∈ quad n, ((q.1 : ℝ) * q.2.1) =
      ∑ q ∈ (quad n).filter (fun q => q.2.2.1 = q.2.2.2),
          ((q.1 : ℝ) ^ 2 + q.1 * q.2.1 + (q.2.1 : ℝ) ^ 2) -
        ∑ q ∈ (quad n).filter (fun q => q.1 = q.2.1), (q.1 : ℝ) ^ 2 := by
  set g : ℕ × ℕ × ℕ × ℕ → ℝ := fun q => (q.1 : ℝ) ^ 2 - q.1 * q.2.1 + (q.2.1 : ℝ) ^ 2
  set h : ℕ × ℕ × ℕ × ℕ → ℝ := fun q => (q.1 : ℝ) ^ 2 + q.1 * q.2.1 + (q.2.1 : ℝ) ^ 2
  have hg := sum_quad_split n g
  rw [sum_quad_lt, sum_quad_gt] at hg
  have hg1 : ∑ q ∈ (quad n).filter (fun q => q.2.2.2 < q.2.2.1),
      g (q.1, q.1 + q.2.1, q.2.2.1 - q.2.2.2, q.2.2.2) =
      ∑ q ∈ (quad n).filter (fun q => q.2.2.2 < q.2.2.1), h q :=
    Finset.sum_congr rfl fun q _ => by simp only [g, h]; push_cast; ring
  have hg2 : ∑ q ∈ (quad n).filter (fun q => q.2.2.1 < q.2.2.2),
      g (q.1 + q.2.1, q.2.1, q.2.2.1, q.2.2.2 - q.2.2.1) =
      ∑ q ∈ (quad n).filter (fun q => q.2.2.1 < q.2.2.2), h q :=
    Finset.sum_congr rfl fun q _ => by simp only [g, h]; push_cast; ring
  have hgeq : ∑ q ∈ (quad n).filter (fun q => q.1 = q.2.1), g q =
      ∑ q ∈ (quad n).filter (fun q => q.1 = q.2.1), (q.1 : ℝ) ^ 2 :=
    Finset.sum_congr rfl fun q hq => by
      have : q.1 = q.2.1 := (Finset.mem_filter.1 hq).2
      simp only [g, this]; ring
  rw [hg1, hg2, hgeq] at hg
  have hh := sum_quad_split' n h
  have hdiff : ∑ q ∈ quad n, h q - ∑ q ∈ quad n, g q = 2 * ∑ q ∈ quad n, ((q.1 : ℝ) * q.2.1) := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun q _ => by simp only [g, h]; ring
  linarith

/-- The quadruples with `u = v`, fibred over `u = w ∣ n`: `w (r + s) = n`. -/
lemma sum_quad_eq_uv {M : Type*} [AddCommMonoid M] {n : ℕ} (hn : 0 < n)
    (G : ℕ × ℕ × ℕ × ℕ → M) :
    ∑ q ∈ (quad n).filter (fun q => q.1 = q.2.1), G q =
      ∑ w ∈ n.divisors, ∑ r ∈ Ico 1 (n / w), G (w, w, r, n / w - r) := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun q => q.1) (t := n.divisors)]
  · refine Finset.sum_congr rfl fun w hw => ?_
    have hwn : w ∣ n := Nat.dvd_of_mem_divisors hw
    have hw0 : 0 < w := Nat.pos_of_mem_divisors hw
    symm
    refine Finset.sum_nbij' (fun r => (w, w, r, n / w - r)) (fun q => q.2.2.1) ?_ ?_ ?_ ?_
      (fun _ _ => rfl)
    · intro r hr
      rw [Finset.mem_Ico] at hr
      simp only [Finset.mem_filter, mem_quad]
      refine ⟨⟨⟨hw0, hw0, by omega, by omega, ?_⟩, by trivial⟩, by trivial⟩
      rw [← mul_add, show r + (n / w - r) = n / w by omega, Nat.mul_div_cancel' hwn]
    · rintro ⟨u, v, r, s⟩ hq
      simp only [Finset.mem_filter, mem_quad] at hq
      obtain ⟨⟨⟨hu, hv, hr, hs, h⟩, huv⟩, hw'⟩ := hq
      subst huv hw'
      have : n / u = r + s := by
        rw [← h, ← mul_add, Nat.mul_div_cancel_left _ hu]
      rw [Finset.mem_Ico]
      dsimp only
      omega
    · intro r hr
      rfl
    · rintro ⟨u, v, r, s⟩ hq
      simp only [Finset.mem_filter, mem_quad] at hq
      obtain ⟨⟨⟨hu, hv, hr, hs, h⟩, huv⟩, hw'⟩ := hq
      subst huv hw'
      have : n / u = r + s := by
        rw [← h, ← mul_add, Nat.mul_div_cancel_left _ hu]
      simp only [Prod.mk.injEq]
      refine ⟨trivial, trivial, trivial, by omega⟩
  · rintro ⟨u, v, r, s⟩ hq
    simp only [Finset.mem_filter, mem_quad] at hq
    obtain ⟨⟨hu, hv, hr, hs, h⟩, huv⟩ := hq
    subst huv
    rw [Nat.mem_divisors]
    exact ⟨⟨r + s, by rw [← h]; ring⟩, hn.ne'⟩

/-- The quadruples with `r = s`, fibred over `r = x ∣ n`: `(u + v) x = n`. -/
lemma sum_quad_eq_rs {M : Type*} [AddCommMonoid M] {n : ℕ} (hn : 0 < n)
    (G : ℕ × ℕ × ℕ × ℕ → M) :
    ∑ q ∈ (quad n).filter (fun q => q.2.2.1 = q.2.2.2), G q =
      ∑ x ∈ n.divisors, ∑ u ∈ Ico 1 (n / x), G (u, n / x - u, x, x) := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun q => q.2.2.1) (t := n.divisors)]
  · refine Finset.sum_congr rfl fun x hx => ?_
    have hxn : x ∣ n := Nat.dvd_of_mem_divisors hx
    have hx0 : 0 < x := Nat.pos_of_mem_divisors hx
    symm
    refine Finset.sum_nbij' (fun u => (u, n / x - u, x, x)) (fun q => q.1) ?_ ?_ ?_ ?_
      (fun _ _ => rfl)
    · intro u hu
      rw [Finset.mem_Ico] at hu
      simp only [Finset.mem_filter, mem_quad]
      refine ⟨⟨⟨by omega, by omega, hx0, hx0, ?_⟩, by trivial⟩, by trivial⟩
      rw [← add_mul, show u + (n / x - u) = n / x by omega, Nat.div_mul_cancel hxn]
    · rintro ⟨u, v, r, s⟩ hq
      simp only [Finset.mem_filter, mem_quad] at hq
      obtain ⟨⟨⟨hu, hv, hr, hs, h⟩, hrs⟩, hx'⟩ := hq
      subst hrs hx'
      have : n / r = u + v := by
        rw [← h, ← add_mul, Nat.mul_div_cancel _ hr]
      rw [Finset.mem_Ico]
      dsimp only
      omega
    · intro u hu
      rfl
    · rintro ⟨u, v, r, s⟩ hq
      simp only [Finset.mem_filter, mem_quad] at hq
      obtain ⟨⟨⟨hu, hv, hr, hs, h⟩, hrs⟩, hx'⟩ := hq
      subst hrs hx'
      have : n / r = u + v := by
        rw [← h, ← add_mul, Nat.mul_div_cancel _ hr]
      simp only [Prod.mk.injEq]
      refine ⟨trivial, by omega, trivial⟩
  · rintro ⟨u, v, r, s⟩ hq
    simp only [Finset.mem_filter, mem_quad] at hq
    obtain ⟨⟨hu, hv, hr, hs, h⟩, hrs⟩ := hq
    subst hrs
    rw [Nat.mem_divisors]
    exact ⟨⟨u + v, by rw [← h]; ring⟩, hn.ne'⟩

lemma sum_range_cast (m : ℕ) : ∑ i ∈ range m, (i : ℝ) = m * (m - 1) / 2 := by
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

lemma sum_range_cast_sq (m : ℕ) : ∑ i ∈ range m, (i : ℝ) ^ 2 = m * (m - 1) * (2 * m - 1) / 6 := by
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

/-- `∑_{u=1}^{S-1} (u² + u(S-u) + (S-u)²) = S²(S-1) - (S³-S)/6`. -/
lemma sum_Ico_quadratic (S : ℕ) :
    ∑ u ∈ Ico 1 S, ((u : ℝ) ^ 2 + u * ((S - u : ℕ) : ℝ) + ((S - u : ℕ) : ℝ) ^ 2) =
      (S : ℝ) ^ 2 * (S - 1) - ((S : ℝ) ^ 3 - S) / 6 := by
  rcases Nat.eq_zero_or_pos S with rfl | hS
  · simp
  have h1 : ∑ u ∈ Ico 1 S, ((u : ℝ) ^ 2 + u * ((S - u : ℕ) : ℝ) + ((S - u : ℕ) : ℝ) ^ 2) =
      ∑ u ∈ Ico 1 S, ((S : ℝ) ^ 2 - S * u + (u : ℝ) ^ 2) :=
    Finset.sum_congr rfl fun u hu => by
      rw [Finset.mem_Ico] at hu
      rw [Nat.cast_sub hu.2.le]; ring
  have h2 : ∑ u ∈ range S, ((S : ℝ) ^ 2 - S * u + (u : ℝ) ^ 2) =
      ((S : ℝ) ^ 2 - S * (0 : ℕ) + ((0 : ℕ) : ℝ) ^ 2) +
        ∑ u ∈ Ico 1 S, ((S : ℝ) ^ 2 - S * u + (u : ℝ) ^ 2) := by
    rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot hS]
  rw [h1]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
    ← Finset.mul_sum, sum_range_cast, sum_range_cast_sq] at h2
  simp only [nsmul_eq_mul, Nat.cast_zero] at h2
  linarith

/-- `∑_{u ∈ [1, m)} c = (m - 1) c`. -/
lemma sum_Ico_const (m : ℕ) (c : ℝ) : ∑ _r ∈ Ico 1 m, c = ((m - 1 : ℕ) : ℝ) * c := by
  rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]

/-- `σ`-type sums are sums over the divisors of `n`. -/
lemma sig_eq (j : ℕ) (n : ℕ) : LShapeArith.sig j n = ∑ w ∈ n.divisors, (w : ℝ) ^ j := by
  unfold LShapeArith.sig
  exact Finset.sum_congr rfl fun w _ => zpow_natCast _ _

lemma sig_three (n : ℕ) : LShapeArith.sig 3 n = ∑ w ∈ n.divisors, (w : ℝ) ^ 3 := sig_eq 3 n
lemma sig_one (n : ℕ) : LShapeArith.sig 1 n = ∑ w ∈ n.divisors, (w : ℝ) := by
  rw [show (1 : ℤ) = ((1 : ℕ) : ℤ) from rfl, sig_eq]; simp
lemma sig_zero (n : ℕ) : LShapeArith.sig 0 n = ∑ _w ∈ n.divisors, (1 : ℝ) := by
  unfold LShapeArith.sig; simp
lemma sig_neg_one (n : ℕ) : LShapeArith.sig (-1) n = ∑ w ∈ n.divisors, (w : ℝ)⁻¹ := by
  unfold LShapeArith.sig; simp

/-- **Ramanujan's identity**, in the form `∑_{ur+vs=n} uv = (5/12) σ₃(n) + (1/12 - n/2) σ₁(n)`
(the left side is `∑_{l+m=n} σ₁(l) σ₁(m)`). -/
theorem sum_quad_mul {n : ℕ} (hn : 0 < n) :
    ∑ q ∈ quad n, ((q.1 : ℝ) * q.2.1) =
      5 / 12 * LShapeArith.sig 3 n + (1 / 12 - n / 2) * LShapeArith.sig 1 n := by
  have h := two_sum_quad_mul n
  rw [sum_quad_eq_rs hn, sum_quad_eq_uv hn] at h
  simp only at h
  simp_rw [sum_Ico_quadratic, sum_Ico_const] at h
  rw [Nat.sum_div_divisors n (fun S => (S : ℝ) ^ 2 * (S - 1) - ((S : ℝ) ^ 3 - S) / 6)] at h
  rw [sig_three, sig_one]
  have e : ∑ w ∈ n.divisors, (((n / w - 1 : ℕ) : ℝ)) * (w : ℝ) ^ 2 =
      ∑ w ∈ n.divisors, ((n : ℝ) * w - (w : ℝ) ^ 2) :=
    Finset.sum_congr rfl fun w hw => by
      obtain ⟨m, hm⟩ := Nat.dvd_of_mem_divisors hw
      have hw0 : 0 < w := Nat.pos_of_mem_divisors hw
      have hm0 : 0 < m := by
        rcases Nat.eq_zero_or_pos m with rfl | h0
        · omega
        · exact h0
      rw [hm, Nat.mul_div_cancel_left _ hw0, Nat.cast_sub hm0]; push_cast; ring
  rw [e, ← Finset.sum_sub_distrib] at h
  have e2 : 5 / 12 * ∑ w ∈ n.divisors, (w : ℝ) ^ 3 + (1 / 12 - n / 2) *
      ∑ w ∈ n.divisors, (w : ℝ) = (1 / 2) * ∑ w ∈ n.divisors,
        ((w : ℝ) ^ 2 * (w - 1) - ((w : ℝ) ^ 3 - w) / 6 - ((n : ℝ) * w - (w : ℝ) ^ 2)) := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun w _ => by ring
  rw [e2]
  linarith

/-- An involution of `ℕ⁴` preserving `quad n` preserves sums over `quad n`. -/
lemma sum_quad_invol {M : Type*} [AddCommMonoid M] (n : ℕ) (ι : ℕ × ℕ × ℕ × ℕ → ℕ × ℕ × ℕ × ℕ)
    (hι : ∀ q, ι (ι q) = q) (hmem : ∀ q ∈ quad n, ι q ∈ quad n)
    (p : ℕ × ℕ × ℕ × ℕ → Prop) [DecidablePred p] (p' : ℕ × ℕ × ℕ × ℕ → Prop) [DecidablePred p']
    (hp : ∀ q, p' (ι q) ↔ p q) (F : ℕ × ℕ × ℕ × ℕ → M) :
    ∑ q ∈ (quad n).filter p', F q = ∑ q ∈ (quad n).filter p, F (ι q) := by
  symm
  refine Finset.sum_nbij' ι ι ?_ ?_ (fun q _ => hι q) (fun q _ => hι q) (fun _ _ => rfl)
  · intro q hq
    rw [Finset.mem_filter] at hq ⊢
    exact ⟨hmem q hq.1, (hp q).2 hq.2⟩
  · intro q hq
    rw [Finset.mem_filter] at hq ⊢
    exact ⟨hmem q hq.1, (hp (ι q)).1 (by rw [hι]; exact hq.2)⟩

/-- The symmetry `(u, v, r, s) ↦ (v, u, s, r)`. -/
def σq (q : ℕ × ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ × ℕ := (q.2.1, q.1, q.2.2.2, q.2.2.1)

/-- The symmetry `(u, v, r, s) ↦ (u, s, r, v)`. -/
def τq (q : ℕ × ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ × ℕ := (q.1, q.2.2.2, q.2.2.1, q.2.1)

lemma σq_mem {n : ℕ} : ∀ q ∈ quad n, σq q ∈ quad n := by
  rintro ⟨u, v, r, s⟩ hq
  rw [mem_quad] at hq ⊢
  obtain ⟨hu, hv, hr, hs, h⟩ := hq
  exact ⟨hv, hu, hs, hr, by simp only [σq]; rw [← h]; ring⟩

lemma τq_mem {n : ℕ} : ∀ q ∈ quad n, τq q ∈ quad n := by
  rintro ⟨u, v, r, s⟩ hq
  rw [mem_quad] at hq ⊢
  obtain ⟨hu, hv, hr, hs, h⟩ := hq
  exact ⟨hu, hs, hr, hv, by simp only [τq]; rw [← h]; ring⟩

lemma sum_quad_σ {M : Type*} [AddCommMonoid M] (n : ℕ) (F : ℕ × ℕ × ℕ × ℕ → M) :
    ∑ q ∈ quad n, F q = ∑ q ∈ quad n, F (σq q) := by
  have := sum_quad_invol n σq (fun _ => rfl) σq_mem (fun _ => True) (fun _ => True)
    (fun _ => Iff.rfl) F
  simpa using this

lemma sum_quad_τ {M : Type*} [AddCommMonoid M] (n : ℕ) (F : ℕ × ℕ × ℕ × ℕ → M) :
    ∑ q ∈ quad n, F q = ∑ q ∈ quad n, F (τq q) := by
  have := sum_quad_invol n τq (fun _ => rfl) τq_mem (fun _ => True) (fun _ => True)
    (fun _ => Iff.rfl) F
  simpa using this

lemma sum_quad_gt_σ {M : Type*} [AddCommMonoid M] (n : ℕ) (F : ℕ × ℕ × ℕ × ℕ → M) :
    ∑ q ∈ (quad n).filter (fun q => q.2.1 < q.1), F q =
      ∑ q ∈ (quad n).filter (fun q => q.1 < q.2.1), F (σq q) :=
  sum_quad_invol n σq (fun _ => rfl) σq_mem _ _ (fun _ => Iff.rfl) F

/-- `T_n = ∑_{ur+vs=n} 1/(uv)`, and more generally the additive convolution of two divisor sums
is a sum over `quad n`. -/
lemma sum_antidiagonal_divisors (n : ℕ) (f g : ℕ → ℝ) :
    ∑ p ∈ Finset.antidiagonal n, (∑ u ∈ p.1.divisors, f u) * (∑ v ∈ p.2.divisors, g v) =
      ∑ q ∈ quad n, f q.1 * g q.2.1 := by
  simp_rw [Finset.sum_mul_sum, ← Finset.sum_product']
  rw [Finset.sum_sigma']
  refine Finset.sum_nbij' (fun x => (x.2.1, x.2.2, x.1.1 / x.2.1, x.1.2 / x.2.2))
    (fun q => ⟨(q.1 * q.2.2.1, q.2.1 * q.2.2.2), (q.1, q.2.1)⟩) ?_ ?_ ?_ ?_ (fun _ _ => rfl)
  · rintro ⟨⟨l, m⟩, ⟨u, v⟩⟩ hx
    simp only [Finset.mem_sigma, Finset.mem_antidiagonal, Finset.mem_product,
      Nat.mem_divisors] at hx
    obtain ⟨hlm, ⟨hul, hl0⟩, ⟨hvm, hm0⟩⟩ := hx
    rw [mem_quad]
    dsimp only
    have hu : 0 < u := Nat.pos_of_dvd_of_pos hul (Nat.pos_of_ne_zero hl0)
    have hv : 0 < v := Nat.pos_of_dvd_of_pos hvm (Nat.pos_of_ne_zero hm0)
    refine ⟨hu, hv, Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hl0) hul) hu,
      Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hm0) hvm) hv, ?_⟩
    rw [Nat.mul_div_cancel' hul, Nat.mul_div_cancel' hvm, hlm]
  · rintro ⟨u, v, r, s⟩ hq
    rw [mem_quad] at hq
    obtain ⟨hu, hv, hr, hs, h⟩ := hq
    simp only [Finset.mem_sigma, Finset.mem_antidiagonal, Finset.mem_product, Nat.mem_divisors]
    refine ⟨h, ⟨Dvd.intro _ rfl, by positivity⟩, ⟨Dvd.intro _ rfl, by positivity⟩⟩
  · rintro ⟨⟨l, m⟩, ⟨u, v⟩⟩ hx
    simp only [Finset.mem_sigma, Finset.mem_antidiagonal, Finset.mem_product,
      Nat.mem_divisors] at hx
    obtain ⟨hlm, ⟨hul, hl0⟩, ⟨hvm, hm0⟩⟩ := hx
    simp only [Nat.mul_div_cancel' hul, Nat.mul_div_cancel' hvm]
  · rintro ⟨u, v, r, s⟩ hq
    rw [mem_quad] at hq
    obtain ⟨hu, hv, hr, hs, h⟩ := hq
    simp only [Nat.mul_div_cancel_left _ hu, Nat.mul_div_cancel_left _ hv]

lemma Tn_eq_sum_quad (n : ℕ) :
    LShapeArith.Tn n = ∑ q ∈ quad n, (q.1 : ℝ)⁻¹ * (q.2.1 : ℝ)⁻¹ := by
  rw [LShapeArith.Tn, ← sum_antidiagonal_divisors n (fun u => (u : ℝ)⁻¹) (fun v => (v : ℝ)⁻¹)]
  exact Finset.sum_congr rfl fun p _ => by rw [sig_neg_one, sig_neg_one]

/-- `∑_{ur+vs=n} v/u = (n/2) T_n` (the convolution `σ_{-1} * σ₁` equals `n T_n / 2`). -/
lemma sum_quad_div {n : ℕ} :
    ∑ q ∈ quad n, (q.2.1 : ℝ) / q.1 = n / 2 * LShapeArith.Tn n := by
  have h1 := sum_quad_τ n (fun q => (q.2.1 : ℝ) / q.1)
  have h2 := sum_quad_σ n (fun q => (q.2.2.2 : ℝ) / q.1)
  simp only [τq, σq] at h1 h2
  have h3 : ∑ q ∈ quad n, ((q.2.2.2 : ℝ) / q.1 + (q.2.2.1 : ℝ) / q.2.1) =
      n * ∑ q ∈ quad n, (q.1 : ℝ)⁻¹ * (q.2.1 : ℝ)⁻¹ := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun q hq => ?_
    obtain ⟨hu, hv, -, -, h⟩ := mem_quad.1 hq
    have hu' : (q.1 : ℝ) ≠ 0 := by positivity
    have hv' : (q.2.1 : ℝ) ≠ 0 := by positivity
    rw [← h]; push_cast; field_simp; ring
  rw [Finset.sum_add_distrib] at h3
  rw [Tn_eq_sum_quad]
  linarith

/-! ### One-cylinder and two-cylinder diagrams -/

/-- The ordered positive triples `(a, b, c)` with `a + b + c = w`. -/
def T3 (w : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  (Icc 1 w ×ˢ Icc 1 w ×ˢ Icc 1 w).filter (fun y => y.1 + y.2.1 + y.2.2 = w)

lemma mem_T3 {w : ℕ} {y : ℕ × ℕ × ℕ} :
    y ∈ T3 w ↔ 0 < y.1 ∧ 0 < y.2.1 ∧ 0 < y.2.2 ∧ y.1 + y.2.1 + y.2.2 = w := by
  obtain ⟨a, b, c⟩ := y
  simp only [T3, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
  omega

/-- The ordered positive triples whose sum divides `n` (the widths of one-cylinder surfaces). -/
def tri (n : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  (Icc 1 n ×ˢ Icc 1 n ×ˢ Icc 1 n).filter (fun y => y.1 + y.2.1 + y.2.2 ∣ n)

/-- **One-cylinder diagram data** of `n`-square surfaces in `H(2)` ([LR06, §2–3]): an ordered
positive triple `(a, b, c)` of saddle-loop lengths with `w = a + b + c ∣ n` (the height is
`n/w`) and a twist `t ∈ [0, w)`. -/
def oneData (n : ℕ) : Finset ((ℕ × ℕ × ℕ) × ℕ) :=
  (tri n ×ˢ range n).filter (fun x => x.2 < x.1.1 + x.1.2.1 + x.1.2.2)

/-- **Two-cylinder diagram data** ([LR06, §2–3]): widths `u < v`, heights `r, s` with
`ur + vs = n`, and twists `t₁ ∈ [0, u)`, `t₂ ∈ [0, v)`. -/
def twoData (n : ℕ) : Finset ((ℕ × ℕ × ℕ × ℕ) × (ℕ × ℕ)) :=
  (((quad n).filter fun q => q.1 < q.2.1) ×ˢ (range n ×ˢ range n)).filter
    (fun x => x.2.1 < x.1.1 ∧ x.2.2 < x.1.2.1)

lemma sum_range_ite_lt {w n : ℕ} (hw : w ≤ n) (c : ℝ) :
    ∑ t ∈ range n, (if t < w then c else 0) = w * c := by
  rw [← Finset.sum_filter]
  have : (range n).filter (fun t => t < w) = range w := by
    ext t; simp only [Finset.mem_filter, Finset.mem_range]; omega
  rw [this, Finset.sum_const, Finset.card_range, nsmul_eq_mul]

lemma sum_oneData {n : ℕ} (hn : 0 < n) (F : ℕ × ℕ × ℕ → ℝ) :
    ∑ x ∈ oneData n, F x.1 = ∑ w ∈ n.divisors, (w : ℝ) * ∑ y ∈ T3 w, F y := by
  rw [oneData, Finset.sum_filter, Finset.sum_product]
  have h1 : ∑ y ∈ tri n, ∑ t ∈ range n,
      (if t < y.1 + y.2.1 + y.2.2 then F y else 0) =
      ∑ y ∈ tri n, ((y.1 + y.2.1 + y.2.2 : ℕ) : ℝ) * F y :=
    Finset.sum_congr rfl fun y hy => by
      simp only [tri, Finset.mem_filter] at hy
      exact sum_range_ite_lt (Nat.le_of_dvd hn hy.2) _
  rw [h1, ← Finset.sum_fiberwise_of_maps_to (g := fun y => y.1 + y.2.1 + y.2.2)
    (t := n.divisors)]
  · refine Finset.sum_congr rfl fun w hw => ?_
    rw [Finset.mul_sum]
    have hset : (tri n).filter (fun y => y.1 + y.2.1 + y.2.2 = w) = T3 w := by
      have hwn := Nat.le_of_dvd hn (Nat.dvd_of_mem_divisors hw)
      ext ⟨a, b, c⟩
      simp only [tri, T3, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
      constructor
      · rintro ⟨⟨_, -⟩, h⟩
        omega
      · rintro ⟨_, h⟩
        refine ⟨⟨by omega, ?_⟩, h⟩
        rw [h]; exact Nat.dvd_of_mem_divisors hw
    rw [hset]
    exact Finset.sum_congr rfl fun y hy => by rw [(mem_T3.1 hy).2.2.2]
  · intro y hy
    simp only [tri, Finset.mem_filter] at hy
    exact Nat.mem_divisors.2 ⟨hy.2, hn.ne'⟩

lemma sum_twoData {n : ℕ} (F : ℕ × ℕ × ℕ × ℕ → ℝ) :
    ∑ x ∈ twoData n, F x.1 =
      ∑ q ∈ (quad n).filter (fun q => q.1 < q.2.1), (q.1 : ℝ) * q.2.1 * F q := by
  rw [twoData, Finset.sum_filter, Finset.sum_product]
  refine Finset.sum_congr rfl fun q hq => ?_
  obtain ⟨hu, hv, hr, hs, h⟩ := mem_quad.1 (Finset.mem_filter.1 hq).1
  have hun : q.1 ≤ n := by rw [← h]; nlinarith
  have hvn : q.2.1 ≤ n := by rw [← h]; nlinarith
  rw [Finset.sum_product]
  have : ∀ t₁ ∈ range n, ∑ t₂ ∈ range n,
      (if t₁ < q.1 ∧ t₂ < q.2.1 then F q else 0) =
      if t₁ < q.1 then (q.2.1 : ℝ) * F q else 0 := by
    intro t₁ _
    split_ifs with h1
    · rw [← sum_range_ite_lt hvn]
      exact Finset.sum_congr rfl fun t₂ _ => by simp [h1]
    · exact Finset.sum_eq_zero fun t₂ _ => by simp [h1]
  rw [Finset.sum_congr rfl this, sum_range_ite_lt hun]
  ring

/-- The triples with `a + b = j` (for `2 ≤ j < w`) are `j - 1` in number. -/
lemma sum_T3_ab (w : ℕ) (φ : ℕ → ℝ) :
    ∑ y ∈ T3 w, φ (y.1 + y.2.1) = ∑ j ∈ Ico 2 w, ((j : ℝ) - 1) * φ j := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun y => y.1 + y.2.1) (t := Ico 2 w)]
  · refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.mem_Ico] at hj
    have hcard : ((T3 w).filter (fun y => y.1 + y.2.1 = j)).card = j - 1 := by
      rw [← Nat.card_Ico 1 j]
      refine Finset.card_nbij' (fun y => y.1) (fun a => (a, j - a, w - j)) ?_ ?_ ?_ ?_
      · rintro ⟨a, b, c⟩ hy
        simp only [Finset.mem_coe, Finset.mem_filter, mem_T3, Finset.mem_Ico] at hy ⊢
        omega
      · intro a ha
        simp only [Finset.mem_coe, Finset.mem_filter, mem_T3, Finset.mem_Ico] at ha ⊢
        omega
      · rintro ⟨a, b, c⟩ hy
        simp only [Finset.mem_coe, Finset.mem_filter, mem_T3] at hy
        simp only [Prod.mk.injEq, true_and]
        constructor <;> omega
      · intro a ha
        rfl
    rw [Finset.sum_congr rfl fun y hy => by rw [(Finset.mem_filter.1 hy).2],
      Finset.sum_const, hcard, nsmul_eq_mul, Nat.cast_sub (by omega)]
    push_cast; ring
  · rintro ⟨a, b, c⟩ hy
    rw [mem_T3] at hy
    rw [Finset.mem_Ico]
    dsimp only at hy ⊢
    omega

/-- Cyclic rotation of the triples. -/
lemma sum_T3_rot {M : Type*} [AddCommMonoid M] (w : ℕ) (F : ℕ × ℕ × ℕ → M) :
    ∑ y ∈ T3 w, F y = ∑ y ∈ T3 w, F (y.2.1, y.2.2, y.1) := by
  refine Finset.sum_nbij' (fun y => (y.2.2, y.1, y.2.1)) (fun y => (y.2.1, y.2.2, y.1))
    ?_ ?_ (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
  · rintro ⟨a, b, c⟩ hy
    rw [mem_T3] at hy ⊢
    dsimp only at hy ⊢
    omega
  · rintro ⟨a, b, c⟩ hy
    rw [mem_T3] at hy ⊢
    dsimp only at hy ⊢
    omega

lemma card_T3 {w : ℕ} (hw : 0 < w) : ((T3 w).card : ℝ) = ((w : ℝ) - 1) * (w - 2) / 2 := by
  have h := sum_T3_ab w (fun _ => 1)
  simp only [mul_one, Finset.sum_const, nsmul_eq_mul, mul_one] at h
  rw [h]
  rcases Nat.lt_or_ge w 2 with h2 | h2
  · have : w = 1 := by omega
    subst this
    simp
  · rw [Finset.sum_Ico_eq_sum_range]
    obtain ⟨k, rfl⟩ : ∃ k, w = k + 2 := ⟨w - 2, by omega⟩
    rw [show k + 2 - 2 = k by omega]
    have : ∑ i ∈ range k, (((2 + i : ℕ) : ℝ) - 1) = ∑ i ∈ range k, ((i : ℝ) + 1) :=
      Finset.sum_congr rfl fun i _ => by push_cast; ring
    rw [this, Finset.sum_add_distrib, sum_range_cast]
    simp; ring

/-- `∑_{u < v} uv = (∑_{ur+vs=n} uv - ∑_{u = v} u²)/2`. -/
lemma sum_quad_lt_mul (n : ℕ) :
    ∑ q ∈ (quad n).filter (fun q => q.1 < q.2.1), ((q.1 : ℝ) * q.2.1) =
      (∑ q ∈ quad n, ((q.1 : ℝ) * q.2.1) -
        ∑ q ∈ (quad n).filter (fun q => q.1 = q.2.1), ((q.1 : ℝ) * q.2.1)) / 2 := by
  have h := sum_quad_split n (fun q => (q.1 : ℝ) * q.2.1)
  rw [sum_quad_gt_σ] at h
  simp only [σq] at h
  have e : ∑ q ∈ (quad n).filter (fun q => q.1 < q.2.1), ((q.2.1 : ℝ) * q.1) =
      ∑ q ∈ (quad n).filter (fun q => q.1 < q.2.1), ((q.1 : ℝ) * q.2.1) :=
    Finset.sum_congr rfl fun q _ => mul_comm _ _
  rw [e] at h
  linarith

/-- `∑_{u < v} (v/u + u/v) = (n/2) T_n - #{u = v}`. -/
lemma sum_quad_lt_ratio (n : ℕ) :
    ∑ q ∈ (quad n).filter (fun q => q.1 < q.2.1), ((q.2.1 : ℝ) / q.1 + (q.1 : ℝ) / q.2.1) =
      n / 2 * LShapeArith.Tn n - ∑ _q ∈ (quad n).filter (fun q => q.1 = q.2.1), (1 : ℝ) := by
  have h := sum_quad_split n (fun q => (q.2.1 : ℝ) / q.1)
  rw [sum_quad_gt_σ, sum_quad_div] at h
  simp only [σq] at h
  have e : ∑ q ∈ (quad n).filter (fun q => q.1 = q.2.1), ((q.2.1 : ℝ) / q.1) =
      ∑ _q ∈ (quad n).filter (fun q => q.1 = q.2.1), (1 : ℝ) :=
    Finset.sum_congr rfl fun q hq => by
      obtain ⟨hu, -, -, -, -⟩ := mem_quad.1 (Finset.mem_filter.1 hq).1
      rw [(Finset.mem_filter.1 hq).2]
      have : (q.2.1 : ℝ) ≠ 0 := by
        have := (Finset.mem_filter.1 hq).2; rw [← this]; positivity
      field_simp
  rw [e] at h
  rw [Finset.sum_add_distrib]
  linarith

/-- For `w ∣ n`, `n > 0`: `((n/w - 1 : ℕ) : ℝ) = n/w - 1` and `(n/w) w = n`. -/
lemma div_sub_one_cast {n w : ℕ} (hn : 0 < n) (hw : w ∈ n.divisors) :
    (((n / w - 1 : ℕ)) : ℝ) = (n : ℝ) / w - 1 := by
  obtain ⟨m, hm⟩ := Nat.dvd_of_mem_divisors hw
  have hw0 : 0 < w := Nat.pos_of_mem_divisors hw
  have hm0 : 0 < m := by
    rcases Nat.eq_zero_or_pos m with rfl | h0
    · omega
    · exact h0
  rw [hm, Nat.mul_div_cancel_left _ hw0, Nat.cast_sub hm0]
  push_cast
  field_simp

end STCount

open STCount Classical in
/-- (G, [LR06, Sections 2–3]) **The cylinder diagrams of square-tiled surfaces in `H(2)`**, used
in the proof of Lemma 15.6: "By the diagrams in [LR06, Sections 2–3], each ordered positive
triple of sum `w ∣ n` has twist weight `w/3`, including equal parts. … Two cylinders have widths
`u < v` and heights `r, s` with `ur + vs = n`, and `uv` twists."  Every `n`-square surface is
a one-cylinder or a two-cylinder surface; one-cylinder surfaces are parametrized by
`((a, b, c), t)` (ordered triple of loop lengths, twist `t < w = a + b + c`), each surface by
exactly three data (twist weight `w/3`); two-cylinder surfaces by `((u, v, r, s), (t₁, t₂))`
bijectively.  `S(Y)` is the sum of `w⁻²` over horizontal cylinder circumferences and `P(Y)` the
sum of `(u+v)⁻²` over the three pairs of loop lengths (Section 15.2, definitions of `S`, `P`). -/
structure STDiagrams (D : STData) where
  /-- The one-cylinder surface with data `((a, b, c), t)`. -/
  one : ℕ → (ℕ × ℕ × ℕ) × ℕ → D.Surf
  /-- The two-cylinder surface with data `((u, v, r, s), (t₁, t₂))`. -/
  two : ℕ → (ℕ × ℕ × ℕ × ℕ) × (ℕ × ℕ) → D.Surf
  /-- Every `n`-square surface has one or two horizontal cylinders. -/
  surfs_eq : ∀ n, 0 < n →
    D.surfs n = (oneData n).image (one n) ∪ (twoData n).image (two n)
  /-- One- and two-cylinder surfaces are different. -/
  disj : ∀ n, 0 < n → Disjoint ((oneData n).image (one n)) ((twoData n).image (two n))
  /-- "each ordered positive triple … has twist weight `w/3`": every one-cylinder surface comes
  from exactly three data (the cyclic relabelings of its loops). -/
  one_fiber : ∀ n, 0 < n → ∀ x ∈ oneData n,
    ((oneData n).filter fun y => one n y = one n x).card = 3
  /-- Two-cylinder surfaces correspond bijectively to their data. -/
  two_inj : ∀ n, 0 < n → Set.InjOn (two n) (twoData n)
  /-- `S` of a one-cylinder surface: its cylinder has circumference `w = a + b + c`. -/
  S_one : ∀ n, 0 < n → ∀ x ∈ oneData n,
    D.S (one n x) = ((x.1.1 + x.1.2.1 + x.1.2.2 : ℕ) : ℝ)⁻¹ ^ 2
  /-- `P` of a one-cylinder surface: the three pairs of loop lengths. -/
  P_one : ∀ n, 0 < n → ∀ x ∈ oneData n,
    D.P (one n x) = ((x.1.1 + x.1.2.1 : ℕ) : ℝ)⁻¹ ^ 2 + ((x.1.2.1 + x.1.2.2 : ℕ) : ℝ)⁻¹ ^ 2 +
      ((x.1.2.2 + x.1.1 : ℕ) : ℝ)⁻¹ ^ 2
  /-- `S` of a two-cylinder surface: circumferences `u, v`. -/
  S_two : ∀ n, 0 < n → ∀ x ∈ twoData n, D.S (two n x) = (x.1.1 : ℝ)⁻¹ ^ 2 + (x.1.2.1 : ℝ)⁻¹ ^ 2
  /-- "otherwise put `P(Y) = 0`". -/
  P_two : ∀ n, 0 < n → ∀ x ∈ twoData n, D.P (two n x) = 0

namespace STDiagrams

open STCount Classical

variable {D : STData} (G : STDiagrams D)

lemma sum_surfs {n : ℕ} (hn : 0 < n) (f : D.Surf → ℝ) :
    ∑ Y ∈ D.surfs n, f Y =
      (∑ x ∈ oneData n, f (G.one n x)) / 3 + ∑ x ∈ twoData n, f (G.two n x) := by
  rw [G.surfs_eq n hn, Finset.sum_union (G.disj n hn), Finset.sum_image (G.two_inj n hn)]
  congr 1
  rw [Finset.sum_comp (f := f) (g := G.one n), Finset.sum_div]
  refine Finset.sum_congr rfl fun Y hY => ?_
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hY
  rw [G.one_fiber n hn x hx]
  simp only [nsmul_eq_mul]
  ring

/-- The sum of `w ↦ (n/w : ℕ)` over the divisors is `σ₁(n)`. -/
lemma sum_div_cast {n : ℕ} :
    ∑ w ∈ n.divisors, (n : ℝ) / w = ∑ w ∈ n.divisors, (w : ℝ) := by
  rw [← Nat.sum_div_divisors n (fun d => (d : ℝ))]
  refine Finset.sum_congr rfl fun w hw => ?_
  rw [Nat.cast_div (Nat.dvd_of_mem_divisors hw) (by
    have := Nat.pos_of_mem_divisors hw; positivity)]

include G in
/-- **Lemma 15.6, first formula**: `D_n = (3/8)(σ₃(n) - (2n-1)σ₁(n))`. -/
theorem card_surfs {n : ℕ} (hn : 0 < n) : ((D.surfs n).card : ℝ) = LShapeArith.Dn n := by
  have h := G.sum_surfs hn (fun _ => (1 : ℝ))
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at h
  have h1 : ((oneData n).card : ℝ) = ∑ w ∈ n.divisors, (w : ℝ) * (T3 w).card := by
    have := sum_oneData hn (fun _ => (1 : ℝ))
    simpa using this
  have h2 : ((twoData n).card : ℝ) =
      ∑ q ∈ (quad n).filter (fun q => q.1 < q.2.1), ((q.1 : ℝ) * q.2.1) := by
    have := sum_twoData (n := n) (fun _ => (1 : ℝ))
    simpa using this
  have h3 := sum_quad_eq_uv hn (fun q => (q.1 : ℝ) * q.2.1)
  simp only [sum_Ico_const] at h3
  rw [h, h1, h2, sum_quad_lt_mul, sum_quad_mul hn, h3, LShapeArith.Dn, sig_three, sig_one]
  have e1 : ∑ w ∈ n.divisors, (w : ℝ) * (T3 w).card = ∑ w ∈ n.divisors,
      ((1 / 2 : ℝ) * (w : ℝ) ^ 3 - 3 / 2 * (w : ℝ) ^ 2 + w) :=
    Finset.sum_congr rfl fun w hw => by
      rw [card_T3 (Nat.pos_of_mem_divisors hw)]; ring
  have e2 : ∑ w ∈ n.divisors, (((n / w - 1 : ℕ) : ℝ) * ((w : ℝ) * w)) =
      ∑ w ∈ n.divisors, ((n : ℝ) * w - (w : ℝ) ^ 2) :=
    Finset.sum_congr rfl fun w hw => by
      have hw0 : (w : ℝ) ≠ 0 := by have := Nat.pos_of_mem_divisors hw; positivity
      rw [div_sub_one_cast hn hw]; field_simp
  rw [e1, e2]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  ring

include G in
/-- **Lemma 15.6, second formula**:
`S_n = (n/2) T_n - (5/6) σ₁(n) + (1/2) τ(n) + (1/3) σ_{-1}(n)`. -/
theorem sum_S {n : ℕ} (hn : 0 < n) : ∑ Y ∈ D.surfs n, D.S Y = LShapeArith.Sn n := by
  rw [G.sum_surfs hn]
  have h1 : ∑ x ∈ oneData n, D.S (G.one n x) =
      ∑ x ∈ oneData n, ((x.1.1 + x.1.2.1 + x.1.2.2 : ℕ) : ℝ)⁻¹ ^ 2 :=
    Finset.sum_congr rfl fun x hx => G.S_one n hn x hx
  have h1' : ∑ x ∈ oneData n, ((x.1.1 + x.1.2.1 + x.1.2.2 : ℕ) : ℝ)⁻¹ ^ 2 =
      ∑ w ∈ n.divisors, ((1 / 2 : ℝ) * w - 3 / 2 + (w : ℝ)⁻¹) := by
    rw [sum_oneData hn (fun y => ((y.1 + y.2.1 + y.2.2 : ℕ) : ℝ)⁻¹ ^ 2)]
    refine Finset.sum_congr rfl fun w hw => ?_
    have hw0 : 0 < w := Nat.pos_of_mem_divisors hw
    have hw' : (w : ℝ) ≠ 0 := by positivity
    rw [Finset.sum_congr rfl fun y hy => by rw [(mem_T3.1 hy).2.2.2], Finset.sum_const,
      nsmul_eq_mul, card_T3 hw0]
    field_simp; ring
  have h2 : ∑ x ∈ twoData n, D.S (G.two n x) =
      ∑ x ∈ twoData n, ((x.1.1 : ℝ)⁻¹ ^ 2 + (x.1.2.1 : ℝ)⁻¹ ^ 2) :=
    Finset.sum_congr rfl fun x hx => G.S_two n hn x hx
  rw [h1, h1', h2, sum_twoData (fun q => ((q.1 : ℝ)⁻¹ ^ 2 + (q.2.1 : ℝ)⁻¹ ^ 2))]
  have e : ∑ q ∈ (quad n).filter (fun q => q.1 < q.2.1),
      ((q.1 : ℝ) * q.2.1 * ((q.1 : ℝ)⁻¹ ^ 2 + (q.2.1 : ℝ)⁻¹ ^ 2)) =
      ∑ q ∈ (quad n).filter (fun q => q.1 < q.2.1), ((q.2.1 : ℝ) / q.1 + (q.1 : ℝ) / q.2.1) :=
    Finset.sum_congr rfl fun q hq => by
      obtain ⟨hu, hv, -, -, -⟩ := mem_quad.1 (Finset.mem_filter.1 hq).1
      have hu' : (q.1 : ℝ) ≠ 0 := by positivity
      have hv' : (q.2.1 : ℝ) ≠ 0 := by positivity
      field_simp
  rw [e, sum_quad_lt_ratio, sum_quad_eq_uv hn]
  simp only [sum_Ico_const, mul_one]
  have e2 : ∑ w ∈ n.divisors, (((n / w - 1 : ℕ) : ℝ)) =
      ∑ w ∈ n.divisors, (w : ℝ) - ∑ _w ∈ n.divisors, (1 : ℝ) := by
    rw [← sum_div_cast, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun w hw => div_sub_one_cast hn hw
  rw [e2, LShapeArith.Sn, sig_one, sig_zero, sig_neg_one]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_const, nsmul_eq_mul]
  ring

include G in
/-- **Lemma 15.6, third formula**: `P_n = ∑_{w ∣ n} w ∑_{j=2}^{w-1} (j-1)/j²`. -/
theorem sum_P {n : ℕ} (hn : 0 < n) : ∑ Y ∈ D.surfs n, D.P Y = LShapeArith.Pn n := by
  rw [G.sum_surfs hn]
  have h2 : ∑ x ∈ twoData n, D.P (G.two n x) = 0 :=
    Finset.sum_eq_zero fun x hx => G.P_two n hn x hx
  have h1 : ∑ x ∈ oneData n, D.P (G.one n x) =
      ∑ x ∈ oneData n, (((x.1.1 + x.1.2.1 : ℕ) : ℝ)⁻¹ ^ 2 + ((x.1.2.1 + x.1.2.2 : ℕ) : ℝ)⁻¹ ^ 2 +
        ((x.1.2.2 + x.1.1 : ℕ) : ℝ)⁻¹ ^ 2) :=
    Finset.sum_congr rfl fun x hx => G.P_one n hn x hx
  rw [h1, h2, add_zero, sum_oneData hn (fun y => ((y.1 + y.2.1 : ℕ) : ℝ)⁻¹ ^ 2 +
    ((y.2.1 + y.2.2 : ℕ) : ℝ)⁻¹ ^ 2 + ((y.2.2 + y.1 : ℕ) : ℝ)⁻¹ ^ 2), LShapeArith.Pn,
    Finset.sum_div]
  refine Finset.sum_congr rfl fun w _ => ?_
  have r1 := sum_T3_rot w (fun y => ((y.1 + y.2.1 : ℕ) : ℝ)⁻¹ ^ 2)
  have r2 := sum_T3_rot w (fun y => ((y.2.1 + y.2.2 : ℕ) : ℝ)⁻¹ ^ 2)
  have hab := sum_T3_ab w (fun j => ((j : ℕ) : ℝ)⁻¹ ^ 2)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← r1, ← r2, ← r1, hab]
  have : ∑ j ∈ Ico 2 w, ((j : ℝ) - 1) * ((j : ℝ)⁻¹ ^ 2) =
      ∑ j ∈ Ico 2 w, ((j : ℝ) - 1) / (j : ℝ) ^ 2 :=
    Finset.sum_congr rfl fun j _ => by rw [inv_pow, div_eq_mul_inv]
  rw [this]
  ring

include G in
/-- **Lemma 15.6** (all three formulas (15.6)) from the cylinder diagrams of [LR06]. -/
theorem lemma156 : D.Lemma156 := fun _ hn => ⟨G.card_surfs hn, G.sum_S hn, G.sum_P hn⟩

end STDiagrams

end RationalBilliards

open Finset

namespace RationalBilliards
namespace CoprimeSieve

open ArithmeticFunction
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta

/-- The number of multiples of `d` in `[a, b)` is within `1` of `(b - a)/d`. -/
lemma card_dvd_Ico (a b : ℤ) (hab : a ≤ b) (d : ℕ) (hd : 0 < d) :
    |((((Finset.Ico a b).filter (fun i => (d : ℤ) ∣ i)).card : ℝ)) - (b - a) / d| ≤ 1 := by
  have h := Int.Ico_filter_dvd_card a b (r := (d : ℤ)) (by exact_mod_cast hd)
  have hle : ⌈(a : ℚ) / ((d : ℤ) : ℚ)⌉ ≤ ⌈(b : ℚ) / ((d : ℤ) : ℚ)⌉ := by
    apply Int.ceil_mono
    apply div_le_div_of_nonneg_right (by exact_mod_cast hab)
    positivity
  rw [max_eq_left (by omega)] at h
  have h' : ((((Finset.Ico a b).filter (fun i => (d : ℤ) ∣ i)).card : ℝ)) =
      ((⌈(b : ℚ) / ((d : ℤ) : ℚ)⌉ - ⌈(a : ℚ) / ((d : ℤ) : ℚ)⌉ : ℤ) : ℝ) := by
    rw [← h]; push_cast; rfl
  rw [h']
  have hb1 := Int.le_ceil ((b : ℚ) / ((d : ℤ) : ℚ))
  have hb2 := Int.ceil_lt_add_one ((b : ℚ) / ((d : ℤ) : ℚ))
  have ha1 := Int.le_ceil ((a : ℚ) / ((d : ℤ) : ℚ))
  have ha2 := Int.ceil_lt_add_one ((a : ℚ) / ((d : ℤ) : ℚ))
  have cb1 : ((b : ℝ) / d) ≤ ((⌈(b : ℚ) / ((d : ℤ) : ℚ)⌉ : ℤ) : ℝ) := by
    have := (Rat.cast_le (K := ℝ)).2 hb1; push_cast at this; exact this
  have cb2 : ((⌈(b : ℚ) / ((d : ℤ) : ℚ)⌉ : ℤ) : ℝ) < (b : ℝ) / d + 1 := by
    have := (Rat.cast_lt (K := ℝ)).2 hb2; push_cast at this; exact this
  have ca1 : ((a : ℝ) / d) ≤ ((⌈(a : ℚ) / ((d : ℤ) : ℚ)⌉ : ℤ) : ℝ) := by
    have := (Rat.cast_le (K := ℝ)).2 ha1; push_cast at this; exact this
  have ca2 : ((⌈(a : ℚ) / ((d : ℤ) : ℚ)⌉ : ℤ) : ℝ) < (a : ℝ) / d + 1 := by
    have := (Rat.cast_lt (K := ℝ)).2 ha2; push_cast at this; exact this
  have e : ((b : ℝ) - a) / d = (b : ℝ) / d - (a : ℝ) / d := by ring
  rw [abs_le, e, Int.cast_sub]
  constructor <;> linarith

/-- `∑_{d ∣ m} μ(d) = [m = 1]`. -/
lemma sum_moebius_divisors (m : ℕ) :
    ∑ d ∈ m.divisors, (μ d : ℝ) = if m = 1 then 1 else 0 := by
  have h := congrArg (fun f : ArithmeticFunction ℤ => f m) moebius_mul_coe_zeta
  simp only [coe_mul_zeta_apply, ArithmeticFunction.one_apply] at h
  have h' := congrArg (fun x : ℤ => (x : ℝ)) h
  simp only [Int.cast_sum] at h'
  rw [h']
  split_ifs <;> simp

/-- The coprimality indicator as a Möbius sum over the divisors of `n`. -/
lemma ite_coprime_eq (i : ℤ) {n : ℕ} (hn : n ≠ 0) :
    (if Int.gcd i n = 1 then (1 : ℝ) else 0) =
      ∑ d ∈ n.divisors, if (d : ℤ) ∣ i then (μ d : ℝ) else 0 := by
  rw [← Finset.sum_filter, ← sum_moebius_divisors]
  have hg : Int.gcd i n ≠ 0 := by
    intro h0
    rw [Int.gcd_eq_zero_iff] at h0
    exact hn (by exact_mod_cast h0.2)
  congr 1
  ext d
  rw [Finset.mem_filter, Nat.mem_divisors, Nat.mem_divisors]
  constructor
  · intro h
    have h1 : (d : ℤ) ∣ (Int.gcd i n : ℤ) := Int.natCast_dvd_natCast.2 h.1
    exact ⟨⟨Int.natCast_dvd_natCast.1 (h1.trans (Int.gcd_dvd_right i n)), hn⟩,
      h1.trans (Int.gcd_dvd_left i n)⟩
  · intro h
    refine ⟨?_, hg⟩
    have := Int.dvd_gcd h.2 (Int.natCast_dvd_natCast.2 h.1.1)
    exact this

/-- The arithmetic function `d ↦ 1/d`. -/
noncomputable def invF : ArithmeticFunction ℝ := ⟨fun d => (d : ℝ)⁻¹, by simp⟩

lemma invF_apply (d : ℕ) : invF d = (d : ℝ)⁻¹ := rfl

lemma isMultiplicative_invF : invF.IsMultiplicative := by
  refine ⟨by simp [invF_apply], fun {m n} _ => ?_⟩
  simp only [invF_apply, Nat.cast_mul, mul_inv]

lemma sum_moebius_inv {n : ℕ} (hn : n ≠ 0) :
    ∑ d ∈ n.divisors, (μ d : ℝ) * (d : ℝ)⁻¹ = ∏ p ∈ n.primeFactors, (1 - (p : ℝ)⁻¹) := by
  have := isMultiplicative_invF.prodPrimeFactors_one_sub invF hn
  simp only [invF_apply] at this
  rw [this]

lemma sum_abs_moebius {n : ℕ} (hn : n ≠ 0) :
    ∑ d ∈ n.divisors, |(μ d : ℝ)| = ∏ _p ∈ n.primeFactors, (2 : ℝ) := by
  have hm : (μ : ArithmeticFunction ℝ).IsMultiplicative := isMultiplicative_moebius.intCast
  have := hm.prodPrimeFactors_one_sub (μ : ArithmeticFunction ℝ) hn
  have e1 : ∏ p ∈ n.primeFactors, (1 - (μ : ArithmeticFunction ℝ) p) =
      ∏ _p ∈ n.primeFactors, (2 : ℝ) :=
    Finset.prod_congr rfl fun p hp => by
      rw [intCoe_apply, moebius_apply_prime (Nat.prime_of_mem_primeFactors hp)]; norm_num
  rw [e1] at this
  rw [this]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [intCoe_apply]
  rcases Int.abs_le_one_iff.1 (abs_moebius_le_one (n := d)) with h | h | h <;> rw [h] <;> norm_num

/-- **The sieve** (inclusion–exclusion over the divisors of `n`): an interval `[a, a + M)` of
integers contains at least `M ∏_{p ∣ n} (1 - 1/p) - 2^{ω(n)}` integers coprime to `n`. -/
theorem card_coprime_Ico_ge {n : ℕ} (hn : n ≠ 0) (a M : ℤ) (hM : 0 ≤ M) :
    (M : ℝ) * ∏ p ∈ n.primeFactors, (1 - (p : ℝ)⁻¹) - ∏ _p ∈ n.primeFactors, (2 : ℝ) ≤
      (((Finset.Ico a (a + M)).filter (fun i => Int.gcd i n = 1)).card : ℝ) := by
  have hcount : (((Finset.Ico a (a + M)).filter (fun i => Int.gcd i n = 1)).card : ℝ) =
      ∑ d ∈ n.divisors, (μ d : ℝ) *
        (((Finset.Ico a (a + M)).filter (fun i => (d : ℤ) ∣ i)).card : ℝ) := by
    rw [Finset.card_filter, Nat.cast_sum]
    have : ∀ i ∈ Finset.Ico a (a + M), ((if Int.gcd i n = 1 then 1 else 0 : ℕ) : ℝ) =
        ∑ d ∈ n.divisors, if (d : ℤ) ∣ i then (μ d : ℝ) else 0 := fun i _ => by
      rw [← ite_coprime_eq i hn]; split_ifs <;> simp
    rw [Finset.sum_congr rfl this, Finset.sum_comm]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  rw [hcount, ← sum_moebius_inv hn, ← sum_abs_moebius hn, Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun d hd => ?_
  have hd0 : 0 < d := Nat.pos_of_mem_divisors hd
  have hb := card_dvd_Ico a (a + M) (by omega) d hd0
  set c := (((Finset.Ico a (a + M)).filter (fun i => (d : ℤ) ∣ i)).card : ℝ)
  have e : (((a + M : ℤ) : ℝ) - a) / d = (M : ℝ) * (d : ℝ)⁻¹ := by push_cast; ring
  rw [e] at hb
  have hμ : |(μ d : ℝ)| ≤ 1 := by exact_mod_cast abs_moebius_le_one (n := d)
  have key : (μ d : ℝ) * (M * (d : ℝ)⁻¹) - |(μ d : ℝ)| ≤ (μ d : ℝ) * c := by
    have h1 : |(μ d : ℝ) * (c - M * (d : ℝ)⁻¹)| ≤ |(μ d : ℝ)| := by
      rw [abs_mul]
      calc |(μ d : ℝ)| * |c - M * (d : ℝ)⁻¹| ≤ |(μ d : ℝ)| * 1 :=
            mul_le_mul_of_nonneg_left hb (abs_nonneg _)
        _ = _ := mul_one _
    have h2 := neg_abs_le ((μ d : ℝ) * (c - M * (d : ℝ)⁻¹))
    nlinarith
  linarith

/-- For odd `n`: `n ≤ 27 (n ∏_{p ∣ n}(1 - 1/p) / 2^{ω(n)})³` (the factor of a prime power
`p^e ∥ n` is `p^{e-1}(p-1)/2`, whose cube is at least `p^e` for `p ≥ 5` and `p^e/27` for
`p = 3`). -/
lemma growth {n : ℕ} (hn : n ≠ 0) (hodd : Odd n) :
    (n : ℝ) ≤ 27 * ((n : ℝ) * (∏ p ∈ n.primeFactors, (1 - (p : ℝ)⁻¹)) /
      ∏ _p ∈ n.primeFactors, (2 : ℝ)) ^ 3 := by
  have hn_eq : (n : ℝ) = ∏ p ∈ n.primeFactors, (p : ℝ) ^ (n.factorization p) := by
    conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hn]
    rw [Finsupp.prod, Nat.support_factorization]
    push_cast; rfl
  set g : ℕ → ℝ := fun p => (p : ℝ) ^ (n.factorization p) * (1 - (p : ℝ)⁻¹) / 2 with hg
  have hrw : (n : ℝ) * (∏ p ∈ n.primeFactors, (1 - (p : ℝ)⁻¹)) /
      ∏ _p ∈ n.primeFactors, (2 : ℝ) = ∏ p ∈ n.primeFactors, g p := by
    conv_lhs => rw [hn_eq]
    rw [← Finset.prod_mul_distrib, ← Finset.prod_div_distrib]
  rw [hrw, ← Finset.prod_pow]
  have hper : ∀ p ∈ n.primeFactors, (p : ℝ) ^ (n.factorization p) ≤
      (if p = 3 then (27 : ℝ) else 1) * g p ^ 3 := by
    intro p hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hpn := Nat.dvd_of_mem_primeFactors hp
    have he : 1 ≤ n.factorization p := hpp.factorization_pos_of_dvd hn hpn
    have hp2 : p ≠ 2 := by
      rintro rfl
      exact (Nat.not_even_iff_odd.2 hodd) (even_iff_two_dvd.2 hpn)
    obtain ⟨k, hk⟩ : ∃ k, n.factorization p = k + 1 := ⟨n.factorization p - 1, by omega⟩
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hpp.pos
    have hx : (1 : ℝ) ≤ (p : ℝ) ^ k := one_le_pow₀ (by exact_mod_cast hpp.one_lt.le)
    have hgp : g p = (p : ℝ) ^ k * (((p : ℝ) - 1) / 2) := by
      simp only [hg, hk, pow_succ]; field_simp
    rw [hgp, hk, pow_succ]
    split_ifs with h3
    · subst h3
      push_cast at hx ⊢
      have e : ((3 : ℝ) - 1) / 2 = 1 := by norm_num
      rw [e, mul_one]
      have h1 : (3 : ℝ) ^ k ≤ ((3 : ℝ) ^ k) ^ 3 := by
        nlinarith [mul_le_mul hx hx zero_le_one (by linarith)]
      nlinarith
    · have hp5 : (5 : ℝ) ≤ p := by
        have := hpp.two_le
        have : 5 ≤ p := by
          by_contra hlt
          interval_cases p <;> simp_all (config := { decide := true })
        exact_mod_cast this
      have hq : (p : ℝ) ≤ (((p : ℝ) - 1) / 2) ^ 3 := by
        have ht : (0 : ℝ) ≤ p - 5 := by linarith
        nlinarith [mul_nonneg ht (mul_nonneg ht ht), mul_nonneg ht ht]
      have hx3 : (p : ℝ) ^ k ≤ ((p : ℝ) ^ k) ^ 3 := by
        nlinarith [mul_le_mul hx hx zero_le_one (by linarith)]
      have hq0 : 0 ≤ (((p : ℝ) - 1) / 2) ^ 3 := pow_nonneg (by linarith) 3
      calc (p : ℝ) ^ k * p ≤ ((p : ℝ) ^ k) ^ 3 * (((p : ℝ) - 1) / 2) ^ 3 :=
            mul_le_mul hx3 hq hp0.le (by positivity)
        _ = 1 * ((p : ℝ) ^ k * (((p : ℝ) - 1) / 2)) ^ 3 := by ring
  calc (n : ℝ) = ∏ p ∈ n.primeFactors, (p : ℝ) ^ (n.factorization p) := hn_eq
    _ ≤ ∏ p ∈ n.primeFactors, ((if p = 3 then (27 : ℝ) else 1) * g p ^ 3) :=
        Finset.prod_le_prod₀ (fun p _ => by positivity) hper
    _ = (∏ p ∈ n.primeFactors, (if p = 3 then (27 : ℝ) else 1)) *
          ∏ p ∈ n.primeFactors, g p ^ 3 := Finset.prod_mul_distrib
    _ ≤ 27 * ∏ p ∈ n.primeFactors, g p ^ 3 := by
        have hg0 : 0 ≤ ∏ p ∈ n.primeFactors, g p ^ 3 :=
          Finset.prod_nonneg fun p hp => by
            have := (Nat.prime_of_mem_primeFactors hp).one_lt
            have h1 : (1 : ℝ) < p := by exact_mod_cast this
            have : 0 ≤ 1 - (p : ℝ)⁻¹ := by
              rw [sub_nonneg]; exact inv_le_one_of_one_le₀ h1.le
            positivity
        gcongr
        rw [Finset.prod_ite_eq']
        split_ifs <;> norm_num

/-- **Integers coprime to `n` in a long interval** (Lemma 15.10, "Inclusion–exclusion leaves at
least `c φ(n) - O(2^{ω(n)}) > 0` choices for large `n`"): for `τ₁ < τ₂` and every sufficiently
large odd `n` there is an integer `i` coprime to `n` with `τ₁ n < 2i < τ₂ n`. -/
theorem exists_coprime_between {τ₁ τ₂ : ℝ} (h : τ₁ < τ₂) :
    ∃ N0 : ℕ, ∀ n : ℕ, N0 ≤ n → Odd n →
      ∃ i : ℤ, τ₁ * n < 2 * i ∧ 2 * (i : ℝ) < τ₂ * n ∧ Int.gcd i n = 1 := by
  set c := (τ₂ - τ₁) / 2 with hc
  have hc0 : 0 < c := by rw [hc]; linarith
  refine ⟨⌈729 / c ^ 3⌉₊ + 1, fun n hn hodd => ?_⟩
  have hn0 : n ≠ 0 := by rintro rfl; exact (Nat.not_even_iff_odd.2 hodd) (by decide)
  set P := ∏ p ∈ n.primeFactors, (1 - (p : ℝ)⁻¹) with hP
  set Q := ∏ _p ∈ n.primeFactors, (2 : ℝ) with hQ
  have hP0 : 0 < P := Finset.prod_pos fun p hp => by
    have h1 : (1 : ℝ) < p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt
    rw [sub_pos]; exact inv_lt_one_of_one_lt₀ h1
  have hP1 : P ≤ 1 := Finset.prod_le_one₀ (fun p hp => by
      have h1 : (1 : ℝ) < p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt
      rw [sub_nonneg]; exact inv_le_one_of_one_le₀ h1.le)
    (fun p _ => by simp only [sub_le_self_iff, inv_nonneg, Nat.cast_nonneg])
  have hQ1 : 1 ≤ Q := by
    rw [hQ, Finset.prod_const]; exact one_le_pow₀ (by norm_num)
  have hgr := growth hn0 hodd
  rw [← hP, ← hQ] at hgr
  set X := (n : ℝ) * P / Q with hX
  have hnbig : 729 / c ^ 3 < n := by
    have := Nat.le_ceil (729 / c ^ 3)
    have h2 : ((⌈729 / c ^ 3⌉₊ + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast hn
    push_cast at h2
    linarith
  have hX3 : 3 / c < X := by
    by_contra hle
    push Not at hle
    have hX0 : 0 ≤ X := by rw [hX]; positivity
    have : X ^ 3 ≤ (3 / c) ^ 3 := pow_le_pow_left₀ hX0 hle 3
    have e : 27 * (3 / c) ^ 3 = 729 / c ^ 3 := by field_simp; norm_num
    nlinarith
  have hcnP : 3 * Q < c * n * P := by
    have : c * X = c * n * P / Q := by rw [hX]; ring
    have h3 : 3 < c * X := by
      have := mul_lt_mul_of_pos_left hX3 hc0
      rwa [mul_div_cancel₀ _ hc0.ne'] at this
    rw [this, lt_div_iff₀ (by linarith)] at h3
    linarith
  have hcn : 3 ≤ c * n := by nlinarith
  set a : ℤ := ⌊τ₁ * n / 2⌋ + 1 with ha
  set M : ℤ := ⌊c * n⌋ - 1 with hM
  have hM0 : 0 ≤ M := by
    have : (3 : ℤ) ≤ ⌊c * n⌋ := Int.le_floor.2 (by exact_mod_cast hcn)
    omega
  have hMr : (M : ℝ) ≥ c * n - 2 := by
    have := Int.lt_floor_add_one (c * n)
    rw [hM]; push_cast; linarith
  have hcard := card_coprime_Ico_ge hn0 a M hM0
  rw [← hP, ← hQ] at hcard
  have hpos : (0 : ℝ) < (((Finset.Ico a (a + M)).filter (fun i => Int.gcd i n = 1)).card : ℝ) := by
    have : (M : ℝ) * P ≥ (c * n - 2) * P := mul_le_mul_of_nonneg_right hMr hP0.le
    nlinarith
  obtain ⟨i, hi⟩ := Finset.card_pos.1 (by exact_mod_cast hpos)
  rw [Finset.mem_filter, Finset.mem_Ico] at hi
  obtain ⟨⟨hai, hiM⟩, hgcd⟩ := hi
  refine ⟨i, ?_, ?_, hgcd⟩
  · have h1 : (a : ℝ) ≤ i := by exact_mod_cast hai
    have h2 := Int.lt_floor_add_one (τ₁ * n / 2)
    rw [ha] at h1; push_cast at h1
    linarith
  · have h1 : (i : ℝ) < a + M := by exact_mod_cast hiM
    have h2 := Int.floor_le (τ₁ * n / 2)
    have h3 := Int.floor_le (c * n)
    rw [ha, hM] at h1; push_cast at h1
    rw [hc] at h3
    linarith
end CoprimeSieve
end RationalBilliards

namespace RationalBilliards
namespace L1510

/-- An odd natural number within `1` of a nonnegative real. -/
lemma exists_odd_near {x : ℝ} (hx : 0 ≤ x) : ∃ q : ℕ, Odd q ∧ |(q : ℝ) - x| ≤ 1 := by
  refine ⟨2 * ⌊x / 2⌋₊ + 1, ⟨⌊x / 2⌋₊, rfl⟩, ?_⟩
  have h1 := Nat.floor_le (div_nonneg hx (by norm_num : (0 : ℝ) ≤ 2))
  have h2 := Nat.lt_floor_add_one (x / 2)
  push_cast
  rw [abs_le]; constructor <;> linarith

lemma exists_two_pow_gt {ε : ℝ} (_hε : 0 < ε) : ∃ T : ℕ, Even T ∧ 0 < T ∧ 1 / ε < T ∧
    ∀ q : ℕ, Odd q → Nat.Coprime T q := by
  obtain ⟨s, hs⟩ := pow_unbounded_of_one_lt (1 / ε) (by norm_num : (1 : ℝ) < 2)
  refine ⟨2 ^ (s + 1), ⟨2 ^ s, by ring⟩, by positivity, ?_, fun q hq => ?_⟩
  · push_cast
    calc 1 / ε < 2 ^ s := hs
      _ ≤ 2 ^ (s + 1) := pow_le_pow_right₀ (by norm_num) (Nat.le_succ s)
  · exact Nat.Coprime.pow_left _ (Nat.coprime_two_left.2 hq)

/-- Widths of the second type (Lemma 15.10): `w, p` odd, coprime, `p/w` within `ε` of `a₀`. -/
lemma exists_widths_odd {a₀ ε : ℝ} (ha0 : 0 < a₀) (ha1 : a₀ < 1) (hε : 0 < ε) :
    ∃ w p : ℕ, 0 < p ∧ p < w ∧ Nat.Coprime w p ∧ Odd p ∧ Odd w ∧
      |(p : ℝ) / w - a₀| < ε := by
  obtain ⟨T, hTe, hT0, hTε, hTc⟩ := exists_two_pow_gt hε
  set c := a₀ / (1 - a₀) with hc
  have hc0 : 0 < c := div_pos ha0 (by linarith)
  obtain ⟨p, hpo, hp⟩ := exists_odd_near (x := c * T) (by positivity)
  refine ⟨p + T, p, hpo.pos, by omega, ?_, hpo, hpo.add_even hTe, ?_⟩
  · exact Nat.coprime_self_add_left.2 (hTc p hpo)
  · have hT : (0 : ℝ) < T := by exact_mod_cast hT0
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hpo.pos
    have ha : a₀ = c / (c + 1) := by rw [hc]; field_simp; ring
    have e : (p : ℝ) / ((p + T : ℕ) : ℝ) - a₀ = ((p : ℝ) - c * T) / ((p + T) * (c + 1)) := by
      rw [ha]; push_cast; field_simp; ring
    rw [e, abs_div, abs_of_pos (by positivity : (0 : ℝ) < (p + T) * (c + 1))]
    have hTε' : 1 / T < ε := by rw [div_lt_iff₀ hT]; rw [div_lt_iff₀ hε] at hTε; linarith
    calc |(p : ℝ) - c * T| / ((p + T) * (c + 1)) ≤ 1 / ((p + T) * (c + 1)) :=
          div_le_div_of_nonneg_right hp (by positivity)
      _ ≤ 1 / T := by
          apply one_div_le_one_div_of_le hT
          nlinarith
      _ < ε := hTε'

/-- Widths of the first type (Lemma 15.10): `w` odd, `p` even, coprime, `p/w` within `ε`. -/
lemma exists_widths_even {a₀ ε : ℝ} (ha0 : 0 < a₀) (ha1 : a₀ < 1) (hε : 0 < ε) :
    ∃ w p : ℕ, 0 < p ∧ p < w ∧ Nat.Coprime w p ∧ Even p ∧ Odd w ∧
      |(p : ℝ) / w - a₀| < ε := by
  obtain ⟨T, hTe, hT0, hTε, hTc⟩ := exists_two_pow_gt hε
  set c := (1 - a₀) / a₀ with hc
  have hc0 : 0 < c := div_pos (by linarith) ha0
  obtain ⟨q, hqo, hq⟩ := exists_odd_near (x := c * T) (by positivity)
  refine ⟨T + q, T, hT0, by have := hqo.pos; omega, ?_, hTe, hTe.add_odd hqo, ?_⟩
  · exact Nat.coprime_self_add_left.2 (hTc q hqo).symm
  · have hT : (0 : ℝ) < T := by exact_mod_cast hT0
    have hq0 : (0 : ℝ) < q := by exact_mod_cast hqo.pos
    have ha : a₀ = 1 / (1 + c) := by rw [hc]; field_simp; ring
    have e : (T : ℝ) / ((T + q : ℕ) : ℝ) - a₀ = (c * T - q) / ((T + q) * (1 + c)) := by
      rw [ha]; push_cast; field_simp; ring
    rw [e, abs_div, abs_of_pos (by positivity : (0 : ℝ) < (T + q) * (1 + c)), abs_sub_comm]
    have hTε' : 1 / T < ε := by rw [div_lt_iff₀ hT]; rw [div_lt_iff₀ hε] at hTε; linarith
    calc |(q : ℝ) - c * T| / ((T + q) * (1 + c)) ≤ 1 / ((T + q) * (1 + c)) :=
          div_le_div_of_nonneg_right hq (by positivity)
      _ ≤ 1 / T := by
          apply one_div_le_one_div_of_le hT
          nlinarith
      _ < ε := hTε'

/-- The parameter `τ(b)` of the line of solutions at which the table has `h/(h+k) = b`. -/
noncomputable def tau (w p u₁ u₂ b : ℝ) : ℝ := (b * (u₁ + u₂) - u₁) / (p * (1 - b) + b * w)

/-- **The window** (Lemma 15.10, "Solutions to `hw + kp = n` … run over `≫ n` consecutive
steps"): on the line `(h, k)/n = u + τ(p, -w)`, the ratio `h/(h+k)` increases with `τ`, and for
`τ(b₁) < τ < τ(b₂)` both coordinates are positive with `b₁ < h/(h+k) < b₂`. -/
lemma window {w p u₁ u₂ b₁ b₂ τ : ℝ} (hw : 0 < w) (hp : 0 < p) (hu : u₁ * w + u₂ * p = 1)
    (hb1 : 0 < b₁) (hb12 : b₁ < b₂) (hb2 : b₂ < 1) (h1 : tau w p u₁ u₂ b₁ < τ)
    (h2 : τ < tau w p u₁ u₂ b₂) :
    0 < u₁ + τ * p ∧ 0 < u₂ - τ * w ∧
      b₁ < (u₁ + τ * p) / ((u₁ + τ * p) + (u₂ - τ * w)) ∧
      (u₁ + τ * p) / ((u₁ + τ * p) + (u₂ - τ * w)) < b₂ := by
  obtain ⟨D₁, hD₁⟩ : ∃ D, D = p * (1 - b₁) + b₁ * w := ⟨_, rfl⟩
  obtain ⟨D₂, hD₂⟩ : ∃ D, D = p * (1 - b₂) + b₂ * w := ⟨_, rfl⟩
  have hD₁0 : 0 < D₁ := by rw [hD₁]; nlinarith
  have hD₂0 : 0 < D₂ := by rw [hD₂]; nlinarith
  have hD₁ne := hD₁0.ne'
  have hD₂ne := hD₂0.ne'
  obtain ⟨τ₁, hτ₁⟩ : ∃ t, t = tau w p u₁ u₂ b₁ := ⟨_, rfl⟩
  obtain ⟨τ₂, hτ₂⟩ : ∃ t, t = tau w p u₁ u₂ b₂ := ⟨_, rfl⟩
  rw [← hτ₁] at h1
  rw [← hτ₂] at h2
  have e₁ : τ₁ * D₁ = b₁ * (u₁ + u₂) - u₁ := by rw [hτ₁, tau, ← hD₁]; field_simp
  have e₂ : τ₂ * D₂ = b₂ * (u₁ + u₂) - u₁ := by rw [hτ₂, tau, ← hD₂]; field_simp
  -- `D(τ) = (u₁ + u₂) + τ (p - w)` is positive at `τ₁`, `τ₂`, hence on `[τ₁, τ₂]`
  have hDτ₁ : ((u₁ + u₂) + τ₁ * (p - w)) * D₁ = 1 := by
    have : ((u₁ + u₂) + τ₁ * (p - w)) * D₁ = (u₁ + u₂) * D₁ + (τ₁ * D₁) * (p - w) := by ring
    rw [this, e₁, hD₁]; linear_combination hu
  have hDτ₂ : ((u₁ + u₂) + τ₂ * (p - w)) * D₂ = 1 := by
    have : ((u₁ + u₂) + τ₂ * (p - w)) * D₂ = (u₁ + u₂) * D₂ + (τ₂ * D₂) * (p - w) := by ring
    rw [this, e₂, hD₂]; linear_combination hu
  have hpos₁ : 0 < (u₁ + u₂) + τ₁ * (p - w) := by
    by_contra hc; push Not at hc; nlinarith
  have hpos₂ : 0 < (u₁ + u₂) + τ₂ * (p - w) := by
    by_contra hc; push Not at hc; nlinarith
  have hD : 0 < (u₁ + u₂) + τ * (p - w) := by
    have hid : ((u₁ + u₂) + τ * (p - w)) * (τ₂ - τ₁) =
        (τ₂ - τ) * ((u₁ + u₂) + τ₁ * (p - w)) + (τ - τ₁) * ((u₁ + u₂) + τ₂ * (p - w)) := by ring
    have : 0 < ((u₁ + u₂) + τ * (p - w)) * (τ₂ - τ₁) := by
      rw [hid]
      have := mul_pos (sub_pos.2 h2) hpos₁
      have := mul_pos (sub_pos.2 h1) hpos₂
      linarith
    exact pos_of_mul_pos_left this (by linarith)
  -- `N - b D = D_b (τ - τ(b))`
  have hN₁ : (u₁ + τ * p) - b₁ * ((u₁ + u₂) + τ * (p - w)) = D₁ * (τ - τ₁) := by
    have : D₁ * (τ - τ₁) = D₁ * τ - τ₁ * D₁ := by ring
    rw [this, e₁, hD₁]; ring
  have hN₂ : (u₁ + τ * p) - b₂ * ((u₁ + u₂) + τ * (p - w)) = D₂ * (τ - τ₂) := by
    have : D₂ * (τ - τ₂) = D₂ * τ - τ₂ * D₂ := by ring
    rw [this, e₂, hD₂]; ring
  have hsum : (u₁ + τ * p) + (u₂ - τ * w) = (u₁ + u₂) + τ * (p - w) := by ring
  have hlo : b₁ * ((u₁ + u₂) + τ * (p - w)) < u₁ + τ * p := by
    have := mul_pos hD₁0 (sub_pos.2 h1); linarith
  have hhi : u₁ + τ * p < b₂ * ((u₁ + u₂) + τ * (p - w)) := by
    have := mul_neg_of_pos_of_neg hD₂0 (sub_neg.2 h2); linarith
  rw [hsum]
  refine ⟨by nlinarith, ?_, ?_, ?_⟩
  · have : u₂ - τ * w = ((u₁ + u₂) + τ * (p - w)) - (u₁ + τ * p) := by ring
    rw [this]; nlinarith
  · rw [lt_div_iff₀ hD]; linarith
  · rw [div_lt_iff₀ hD]; linarith

/-- Bézout coefficients for coprime `w, p` with a prescribed parity: the first coefficient odd
(type with `w, p` odd) or the second one odd (type with `p` even, `w` odd). -/
lemma bezout_odd_fst {w p : ℕ} (hcop : Nat.Coprime w p) (hp : Odd p) :
    ∃ u₁ u₂ : ℤ, u₁ * w + u₂ * p = 1 ∧ Odd u₁ := by
  have h := Nat.gcd_eq_gcd_ab w p
  rw [hcop] at h
  by_cases hx : Odd (Nat.gcdA w p)
  · exact ⟨Nat.gcdA w p, Nat.gcdB w p, by push_cast at h; linarith, hx⟩
  · refine ⟨Nat.gcdA w p + p, Nat.gcdB w p - w, by push_cast at h; linear_combination -h, ?_⟩
    rw [Int.not_odd_iff_even] at hx
    exact hx.add_odd (by exact_mod_cast hp)

lemma bezout_odd_snd {w p : ℕ} (hcop : Nat.Coprime w p) (hw : Odd w) :
    ∃ u₁ u₂ : ℤ, u₁ * w + u₂ * p = 1 ∧ Odd u₂ := by
  have h := Nat.gcd_eq_gcd_ab w p
  rw [hcop] at h
  by_cases hy : Odd (Nat.gcdB w p)
  · exact ⟨Nat.gcdA w p, Nat.gcdB w p, by push_cast at h; linarith, hy⟩
  · refine ⟨Nat.gcdA w p + p, Nat.gcdB w p - w, by push_cast at h; linear_combination -h, ?_⟩
    rw [Int.not_odd_iff_even] at hy
    exact hy.sub_odd (by exact_mod_cast hw)

/-- **The integer table** (Lemma 15.10): from coprime widths `w, p`, Bézout coefficients `u`,
a window `b₁ < b₂` and an integer `i` coprime to the odd degree `n` with `τ(b₁) n < 2i <
τ(b₂) n`, the heights `h = n u₁ + 2ip`, `k = n u₂ - 2iw` are positive and coprime, satisfy
`hw + kp = n`, and `b₁ < h/(h+k) < b₂`. -/
lemma integer_table {w p : ℕ} (hw : 0 < w) (hp : 0 < p) {u₁ u₂ : ℤ}
    (hu : u₁ * w + u₂ * p = 1) {b₁ b₂ : ℝ} (hb1 : 0 < b₁) (hb12 : b₁ < b₂) (hb2 : b₂ < 1)
    {n : ℕ} (hodd : Odd n) {i : ℤ}
    (hi1 : tau w p u₁ u₂ b₁ * n < 2 * i) (hi2 : 2 * (i : ℝ) < tau w p u₁ u₂ b₂ * n)
    (hgcd : Int.gcd i n = 1) :
    ∃ h k : ℕ, 0 < h ∧ 0 < k ∧ Nat.Coprime h k ∧ h * w + k * p = n ∧
      b₁ < (h : ℝ) / (h + k) ∧ (h : ℝ) / (h + k) < b₂ ∧
      (h : ℤ) = n * u₁ + 2 * i * p ∧ (k : ℤ) = n * u₂ - 2 * i * w := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hodd.pos
  set τ := 2 * (i : ℝ) / n with hτ
  have hτ1 : tau w p u₁ u₂ b₁ < τ := by rw [hτ, lt_div_iff₀ hn0]; linarith
  have hτ2 : τ < tau w p u₁ u₂ b₂ := by rw [hτ, div_lt_iff₀ hn0]; linarith
  have hu' : (u₁ : ℝ) * w + (u₂ : ℝ) * p = 1 := by exact_mod_cast hu
  obtain ⟨hN, hK, hlo, hhi⟩ := window (by exact_mod_cast hw) (by exact_mod_cast hp) hu' hb1 hb12
    hb2 hτ1 hτ2
  set H : ℤ := n * u₁ + 2 * i * p with hH
  set K : ℤ := n * u₂ - 2 * i * w with hK'
  have eH : (H : ℝ) = n * (u₁ + τ * p) := by rw [hH, hτ]; push_cast; field_simp
  have eK : (K : ℝ) = n * (u₂ - τ * w) := by rw [hK', hτ]; push_cast; field_simp
  have hH0 : 0 < H := by have : (0 : ℝ) < H := by rw [eH]; positivity
                         exact_mod_cast this
  have hK0 : 0 < K := by have : (0 : ℝ) < K := by rw [eK]; positivity
                         exact_mod_cast this
  refine ⟨H.toNat, K.toNat, by omega, by omega, ?_, ?_, ?_, ?_, by omega, by omega⟩
  · -- coprimality: `gcd(h, k)` divides `n` and `2i`
    have hc2 : IsCoprime (2 : ℤ) n :=
      Nat.isCoprime_iff_coprime.2 (Nat.coprime_two_left.2 hodd)
    have hci : IsCoprime i n := Int.isCoprime_iff_gcd_eq_one.2 hgcd
    obtain ⟨x, y, hxy⟩ := (hc2.mul_left hci).symm
    have hHK : IsCoprime H K := ⟨x * w + y * u₂, x * p - y * u₁, by
      rw [hH, hK']; linear_combination (n * x + 2 * y * i) * hu + hxy⟩
    rw [← Nat.isCoprime_iff_coprime, Int.toNat_of_nonneg hH0.le, Int.toNat_of_nonneg hK0.le]
    exact hHK
  · have : ((H.toNat * w + K.toNat * p : ℕ) : ℤ) = n := by
      push_cast; rw [Int.toNat_of_nonneg hH0.le, Int.toNat_of_nonneg hK0.le, hH, hK']
      linear_combination (n : ℤ) * hu
    exact_mod_cast this
  · have e1 : ((H.toNat : ℕ) : ℝ) = H := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg hH0.le]
    have e2 : ((K.toNat : ℕ) : ℝ) = K := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg hK0.le]
    rw [e1, e2, eH, eK, ← mul_add, mul_div_mul_left _ _ hn0.ne']
    exact hlo
  · have e1 : ((H.toNat : ℕ) : ℝ) = H := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg hH0.le]
    have e2 : ((K.toNat : ℕ) : ℝ) = K := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg hK0.le]
    rw [e1, e2, eH, eK, ← mul_add, mul_div_mul_left _ _ hn0.ne']
    exact hhi

end L1510
end RationalBilliards

namespace RationalBilliards
namespace L1510

/-- The number of the five vectors `(-p,-h), (w-p,-h), (w-p,0), (0,k), (-p,k)` (Lemma 15.10)
whose halves are integral, i.e. both coordinates even. -/
def evenCount (w p h k : ℤ) : ℕ :=
  (if Even (-p) ∧ Even (-h) then 1 else 0) + (if Even (w - p) ∧ Even (-h) then 1 else 0) +
    (if Even (w - p) ∧ Even (0 : ℤ) then 1 else 0) + (if Even (0 : ℤ) ∧ Even k then 1 else 0) +
    (if Even (-p) ∧ Even k then 1 else 0)

lemma evenCount_first {w p h k : ℤ} (hp : Even p) (hw : Odd w) (hh : Odd h) (hk : Odd k) :
    evenCount w p h k = 0 := by
  have h1 : ¬ Even (-h) := by rw [even_neg]; exact Int.not_even_iff_odd.2 hh
  have h2 : ¬ Even (w - p) := Int.not_even_iff_odd.2 (hw.sub_even hp)
  have h3 : ¬ Even k := Int.not_even_iff_odd.2 hk
  simp [evenCount, h1, h2, h3]

lemma evenCount_second {w p h k : ℤ} (hp : Odd p) (hw : Odd w) (hh : Odd h) (hk : Even k) :
    evenCount w p h k = 2 := by
  have h1 : ¬ Even (-h) := by rw [even_neg]; exact Int.not_even_iff_odd.2 hh
  have h2 : Even (w - p) := hw.sub_odd hp
  have h3 : ¬ Even (-p) := by rw [even_neg]; exact Int.not_even_iff_odd.2 hp
  simp [evenCount, h1, h2, h3, hk]

end L1510

open L1510

section Lemma1510

variable (D : STData)

/-- (G) **The integer L-shaped surfaces** used in the proof of Lemma 15.10.  For positive
integers `w > p` (bottom and top widths) and `h, k` (bottom height and added height), `model w p h
k` is the square-tiled surface of the integer L-shaped table ("in the notation of the proof of
Lemma 15.4", with `p/w = a`, `k/h = (1-b)/b`).
* `model_mem`: it has `hw + kp` squares and lies in `H(2)` (unfolding, Section 15.1);
* `model_prim`: "the widths can be coprime, so the four core periods generate `ℤ²`" (with `h, k`
  coprime, the core periods `(w,0), (p,0), (0,h), (0,h+k)` generate `ℤ²`);
* `model_wp`: "For the integer translation surface the five regular Weierstrass points have
  offsets from the zero equal, modulo `ℤ²`, to half the vectors `(-p,-h), (w-p,-h), (w-p,0),
  (0,k), (-p,k)`, by folding the half-size billiard" — so the number of integral Weierstrass
  points including the zero is `1 + evenCount`;
* `model_isModel`: "an area-one representative, after diagonal scaling, comes from an L-shaped
  table" with parameters `(a, b) = (p/w, h/(h+k))`. -/
structure LModels (wp : D.Orb → ℕ) (IsModel : ℕ → ℝ × ℝ → D.Orb → Prop) where
  /-- The square-tiled surface of the integer L-shaped table. -/
  model : ℕ → ℕ → ℕ → ℕ → D.Surf
  model_mem : ∀ w p h k : ℕ, 0 < p → p < w → 0 < h → 0 < k →
    model w p h k ∈ D.surfs (h * w + k * p)
  model_prim : ∀ w p h k : ℕ, 0 < p → p < w → 0 < h → 0 < k → Nat.Coprime w p →
    Nat.Coprime h k → D.prim (model w p h k)
  model_wp : ∀ w p h k : ℕ, 0 < p → p < w → 0 < h → 0 < k →
    wp (D.orbit (model w p h k)) = 1 + evenCount w p h k
  model_isModel : ∀ w p h k : ℕ, 0 < p → p < w → 0 < h → 0 < k →
    IsModel (h * w + k * p) ((p : ℝ) / w, (h : ℝ) / (h + k)) (D.orbit (model w p h k))

/-- **McMullen's classification**, the part "distinguished by one or three integral Weierstrass
points" (Section 15.4, from [LR06, Section 2]): two primitive orbits of the same odd degree `n ≥ 5`
with the same number of integral Weierstrass points coincide. -/
def McMullenDistinct (wp : D.Orb → ℕ) : Prop :=
  ∀ n, 5 ≤ n → Odd n → ∀ O O', D.IsPrimOrbit n O → D.IsPrimOrbit n O' → wp O = wp O' → O = O'

/-- **Lemma 15.10**, with the quantifiers of its proof: for every open box `U` of parameters,
for all sufficiently large odd `n` (depending on `U`), each primitive orbit of either type has a
model coming from an L-shaped table with parameters in `U`.  (The form `STData.Lemma1510` of
`Sec14_Billiards/CountingStatements.lean`, with `N₀` independent of `U`, cannot hold for actual
surfaces: for fixed `n`
only finitely many parameters give models of degree `n`.) -/
def Lemma1510' (wp : D.Orb → ℕ) (IsModel : ℕ → ℝ × ℝ → D.Orb → Prop) : Prop :=
  ∀ U : Set (ℝ × ℝ), IsOpen U → U.Nonempty → U ⊆ lParams → ∃ N0 : ℕ, ∀ n, N0 ≤ n → Odd n →
    ∀ O, D.IsPrimOrbit n O → (wp O = 1 ∨ wp O = 3) → ∃ z0 ∈ U, IsModel n z0 O

variable {D}

/-- The realization step for one type of widths. -/
private lemma realize_type {wp : D.Orb → ℕ} {IsModel : ℕ → ℝ × ℝ → D.Orb → Prop}
    (M : LModels D wp IsModel) (hMcM : McMullenDistinct D wp) {U : Set (ℝ × ℝ)} {z : ℝ × ℝ}
    {ε : ℝ} (hball : Metric.ball z ε ⊆ U) {b₁ b₂ : ℝ} (hb1 : 0 < b₁) (hb12 : b₁ < b₂)
    (hb2 : b₂ < 1) (hb1z : z.2 - ε < b₁) (hb2z : b₂ < z.2 + ε) {w p : ℕ} (hp0 : 0 < p)
    (hpw : p < w) (hcop : Nat.Coprime w p) (ha : |(p : ℝ) / w - z.1| < ε) {u₁ u₂ : ℤ}
    (hu : u₁ * w + u₂ * p = 1) (e : ℕ)
    (hpar : ∀ n : ℕ, Odd n → ∀ i : ℤ, evenCount w p (n * u₁ + 2 * i * p) (n * u₂ - 2 * i * w) = e) :
    ∃ N0 : ℕ, ∀ n, N0 ≤ n → Odd n → ∀ O, D.IsPrimOrbit n O → wp O = 1 + e →
      ∃ z0 ∈ U, IsModel n z0 O := by
  have hw0 : 0 < w := lt_trans hp0 hpw
  have hτ : tau w p u₁ u₂ b₁ < tau w p u₁ u₂ b₂ := by
    have hD₁ : (0 : ℝ) < p * (1 - b₁) + b₁ * w := by
      have : (0 : ℝ) < p := by exact_mod_cast hp0
      have : (0 : ℝ) < w := by exact_mod_cast hw0
      nlinarith
    have hD₂ : (0 : ℝ) < p * (1 - b₂) + b₂ * w := by
      have : (0 : ℝ) < p := by exact_mod_cast hp0
      have : (0 : ℝ) < w := by exact_mod_cast hw0
      nlinarith
    have hu' : (u₁ : ℝ) * w + (u₂ : ℝ) * p = 1 := by exact_mod_cast hu
    rw [tau, tau, div_lt_div_iff₀ hD₁ hD₂]
    nlinarith
  obtain ⟨N1, hN1⟩ := CoprimeSieve.exists_coprime_between hτ
  refine ⟨max N1 5, fun n hn hodd O hO hwp => ?_⟩
  obtain ⟨i, hi1, hi2, hgcd⟩ := hN1 n ((le_max_left _ _).trans hn) hodd
  obtain ⟨h, k, hh0, hk0, hhk, hn_eq, hlo, hhi, hH, hK⟩ :=
    integer_table hw0 hp0 hu hb1 hb12 hb2 hodd hi1 hi2 hgcd
  set Y := M.model w p h k
  have hY := M.model_mem w p h k hp0 hpw hh0 hk0
  rw [hn_eq] at hY
  have hprim := M.model_prim w p h k hp0 hpw hh0 hk0 hcop hhk
  have hwpY : wp (D.orbit Y) = 1 + e := by
    rw [M.model_wp w p h k hp0 hpw hh0 hk0, hH, hK, hpar n hodd i]
  have hOY : D.orbit Y = O :=
    hMcM n ((le_max_right _ _).trans hn) hodd _ _ ⟨Y, hY, rfl, hprim⟩ hO (by rw [hwpY, hwp])
  have hmod := M.model_isModel w p h k hp0 hpw hh0 hk0
  rw [hn_eq, hOY] at hmod
  refine ⟨_, hball ?_, hmod⟩
  rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq]
  refine ⟨ha, ?_⟩
  rw [abs_lt]; constructor <;> linarith

/-- **Lemma 15.10** (with the quantifiers of its proof), from the integer L-shaped surfaces (G) and
McMullen's classification.  The arithmetic is the paper's: coprime widths of the right parities
with `p/w` in the box; on the line of solutions of `hw + kp = n` the heights are
`(h, k) = n u + 2i(p, -w)` (`u` Bézout coefficients), the box for `b` is a window
`τ(b₁) n < 2i < τ(b₂) n`; `gcd(h, k)` divides `n` and `2i`, and inclusion–exclusion
(`CoprimeSieve.exists_coprime_between`) gives `i` coprime to `n` for large `n`; the parities give
none or exactly two integral regular Weierstrass points. -/
theorem lemma1510 {wp : D.Orb → ℕ} {IsModel : ℕ → ℝ × ℝ → D.Orb → Prop}
    (M : LModels D wp IsModel) (hMcM : McMullenDistinct D wp) : Lemma1510' D wp IsModel := by
  intro U hU hne hsub
  obtain ⟨z, hz⟩ := hne
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hU z hz
  obtain ⟨⟨ha0, ha1⟩, ⟨hb0, hb1⟩⟩ := hsub hz
  set b₁ := max (z.2 - ε / 2) (z.2 / 2) with hb₁
  set b₂ := min (z.2 + ε / 2) ((1 + z.2) / 2) with hb₂
  have h1 : 0 < b₁ := lt_max_of_lt_right (by linarith)
  have h12 : b₁ < b₂ := by
    rw [hb₁, hb₂]
    exact max_lt (lt_min (by linarith) (by linarith)) (lt_min (by linarith) (by linarith))
  have h2 : b₂ < 1 := min_lt_of_right_lt (by linarith)
  have h1z : z.2 - ε < b₁ := lt_max_of_lt_left (by linarith)
  have h2z : b₂ < z.2 + ε := min_lt_of_left_lt (by linarith)
  -- first type: `p` even, `w` odd, `h, k` odd; no integral regular Weierstrass point
  obtain ⟨w, p, hp0, hpw, hcop, hpe, hwo, ha⟩ := exists_widths_even ha0 ha1 hε
  obtain ⟨u₁, u₂, hu, hu₂⟩ := bezout_odd_snd hcop hwo
  have hu₁ : Odd u₁ := by
    by_contra hc
    rw [Int.not_odd_iff_even] at hc
    have : Even ((1 : ℤ)) := by
      rw [← hu]; exact (hc.mul_right _).add ((by exact_mod_cast hpe : Even (p : ℤ)).mul_left _)
    exact absurd this (by decide)
  have par1 : ∀ n : ℕ, Odd n → ∀ i : ℤ,
      evenCount w p (n * u₁ + 2 * i * p) (n * u₂ - 2 * i * w) = 0 := by
    intro n hn i
    have hn' : Odd (n : ℤ) := by exact_mod_cast hn
    have e1 : Even (2 * i * (p : ℤ)) := by rw [mul_assoc]; exact even_two_mul _
    have e2 : Even (2 * i * (w : ℤ)) := by rw [mul_assoc]; exact even_two_mul _
    exact evenCount_first (by exact_mod_cast hpe) (by exact_mod_cast hwo)
      ((hn'.mul hu₁).add_even e1) ((hn'.mul hu₂).sub_even e2)
  obtain ⟨N1, hN1⟩ := realize_type M hMcM hball h1 h12 h2 h1z h2z hp0 hpw hcop ha hu 0 par1
  -- second type: `w, p` odd, `h` odd, `k` even; exactly two integral regular points
  obtain ⟨w', p', hp0', hpw', hcop', hpo', hwo', ha'⟩ := exists_widths_odd ha0 ha1 hε
  obtain ⟨v₁, v₂, hv, hv₁⟩ := bezout_odd_fst hcop' hpo'
  have hv₂ : Even v₂ := by
    by_contra hc
    rw [Int.not_even_iff_odd] at hc
    have : Even ((1 : ℤ)) := by
      rw [← hv]
      exact Odd.add_odd (hv₁.mul (by exact_mod_cast hwo')) (hc.mul (by exact_mod_cast hpo'))
    exact absurd this (by decide)
  have par3 : ∀ n : ℕ, Odd n → ∀ i : ℤ,
      evenCount w' p' (n * v₁ + 2 * i * p') (n * v₂ - 2 * i * w') = 2 := by
    intro n hn i
    have hn' : Odd (n : ℤ) := by exact_mod_cast hn
    have e1 : Even (2 * i * (p' : ℤ)) := by rw [mul_assoc]; exact even_two_mul _
    have e2 : Even (2 * i * (w' : ℤ)) := by rw [mul_assoc]; exact even_two_mul _
    exact evenCount_second (by exact_mod_cast hpo') (by exact_mod_cast hwo')
      ((hn'.mul hv₁).add_even e1) ((hv₂.mul_left _).sub e2)
  obtain ⟨N3, hN3⟩ := realize_type M hMcM hball h1 h12 h2 h1z h2z hp0' hpw' hcop' ha' hv 2 par3
  refine ⟨max N1 N3, fun n hn hodd O hO hwp => ?_⟩
  rcases hwp with h | h
  · exact hN1 n ((le_max_left _ _).trans hn) hodd O hO (by rw [h])
  · exact hN3 n ((le_max_right _ _).trans hn) hodd O hO (by rw [h])

end Lemma1510

end RationalBilliards
