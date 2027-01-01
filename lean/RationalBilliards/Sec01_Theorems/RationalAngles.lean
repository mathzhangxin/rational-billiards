/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec14_Billiards.SlitUnfolding

/-!
# Polygons with rational angles are rational

Paper v14, Remark 1.5 (1) (tex 345–349): "This includes all simple polygons whose angles are
rational multiples of `π`."  In the project a table is rational when the group `G_Q` of the linear
parts of the reflections in its sides is finite.

* `linRefl_phase`: the reflection in the line of `d` is `z ↦ c(d) z̄`, `c(d) = d / d̄`;
* `isRational_of_phase`: if the quotients of the numbers `c(d)` of the sides are roots of unity the
  group is finite;
* **`isRational_of_angles`**: a table whose sides are those of a closed polygon `v 0, v 1, …` with
  all angles in `ℚ π` is rational.

No `sorry`, no axiom.
-/

open Complex ComplexConjugate Set

namespace RationalBilliards
namespace Sat20

/-- (D) the phase `d / d̄` of a direction -/
noncomputable def phase (d : ℂ) : ℂ := d / conj d

lemma phase_neg (d : ℂ) : phase (-d) = phase d := by
  unfold phase; rw [map_neg, neg_div_neg_eq]

lemma phase_ne {d : ℂ} (hd : d ≠ 0) : phase d ≠ 0 :=
  div_ne_zero hd ((map_ne_zero _).2 hd)

lemma linRefl_phase {d : ℂ} (hd : d ≠ 0) (z : ℂ) : linRefl d z = phase d * conj z := by
  rw [Table.linRefl_apply hd, phase, map_div₀]
  ring

/-- (D) the maps `z ↦ ζ z` and `z ↦ u ζ z̄`, `ζ ^ N = 1` -/
def dihedral (u : ℂ) (N : ℕ) : Set (ℂ ≃ₗᵢ[ℝ] ℂ) :=
  {f | ∃ ζ : ℂ, ζ ^ N = 1 ∧ ((∀ z, f z = ζ * z) ∨ ∀ z, f z = u * ζ * conj z)}

lemma finite_dihedral (u : ℂ) {N : ℕ} (hN : 0 < N) : (dihedral u N).Finite := by
  have hR : {ζ : ℂ | ζ ^ N = 1}.Finite := by
    refine ((Polynomial.nthRootsFinset N (1 : ℂ)).finite_toSet).subset fun ζ hζ => ?_
    rw [Finset.mem_coe, Polynomial.mem_nthRootsFinset hN]; exact hζ
  have h1 : ((fun f : ℂ ≃ₗᵢ[ℝ] ℂ => (f 1, f I)) '' dihedral u N).Finite := by
    refine ((hR.image fun ζ => (ζ, ζ * I)).union
      (hR.image fun ζ => (u * ζ, u * ζ * conj I))).subset ?_
    rintro _ ⟨f, ⟨ζ, hζ, h | h⟩, rfl⟩
    · exact Or.inl ⟨ζ, hζ, by simp [h]⟩
    · exact Or.inr ⟨ζ, hζ, by simp [h]⟩
  refine h1.of_finite_image fun f _ g _ h => LinearIsometryEquiv.ext fun z => ?_
  obtain ⟨h2, h3⟩ := Prod.mk.inj h
  have hz : z = (z.re : ℝ) • (1 : ℂ) + (z.im : ℝ) • I := by apply Complex.ext <;> simp
  rw [hz, map_add, map_add, map_smul, map_smul, map_smul, map_smul, h2, h3]

lemma conj_root {ζ : ℂ} {N : ℕ} (hN : 0 < N) (h : ζ ^ N = 1) : ζ * conj ζ = 1 := by
  rw [mul_conj, normSq_eq_norm_sq, norm_eq_one_of_pow_eq_one h hN.ne']; norm_num

/-- **the group is finite when the phases differ by roots of unity** -/
theorem isRational_of_phase (Q : Table) (hne : ∀ e ∈ Q.sides, e.1 ≠ e.2) {u : ℂ}
    (hu : u * conj u = 1) {N : ℕ} (hN : 0 < N)
    (h : ∀ e ∈ Q.sides, (phase (e.2 - e.1) / u) ^ N = 1) : Q.IsRational := by
  have hu0 : u ≠ 0 := left_ne_zero_of_mul_eq_one hu
  refine (finite_dihedral u hN).subset fun f hf => ?_
  induction hf using Subgroup.closure_induction with
  | mem r hr =>
    obtain ⟨e, he, rfl⟩ := hr
    refine ⟨_, h e he, Or.inr fun z => ?_⟩
    rw [linRefl_phase (sub_ne_zero.2 (hne e he).symm), mul_div_cancel₀ _ hu0]
  | one => exact ⟨1, one_pow _, Or.inl fun z => by simp⟩
  | mul f g _ _ hf hg =>
    obtain ⟨ζ, h1, h2⟩ := hf
    obtain ⟨ξ, h3, h4⟩ := hg
    have h5 : (conj ξ) ^ N = 1 := by rw [← map_pow, h3, map_one]
    rcases h2 with h2 | h2 <;> rcases h4 with h4 | h4
    · exact ⟨ζ * ξ, by rw [mul_pow, h1, h3, one_mul], Or.inl fun z => by
        rw [LinearIsometryEquiv.coe_mul, Function.comp_apply, h4, h2]; ring⟩
    · exact ⟨ζ * ξ, by rw [mul_pow, h1, h3, one_mul], Or.inr fun z => by
        rw [LinearIsometryEquiv.coe_mul, Function.comp_apply, h4, h2]; ring⟩
    · exact ⟨ζ * conj ξ, by rw [mul_pow, h1, h5, one_mul], Or.inr fun z => by
        rw [LinearIsometryEquiv.coe_mul, Function.comp_apply, h4, h2, map_mul]; ring⟩
    · exact ⟨ζ * conj ξ, by rw [mul_pow, h1, h5, one_mul], Or.inl fun z => by
        rw [LinearIsometryEquiv.coe_mul, Function.comp_apply, h4, h2, map_mul, map_mul, conj_conj]
        linear_combination (ζ * conj ξ * z) * hu⟩
  | inv f _ hf =>
    obtain ⟨ζ, h1, h2⟩ := hf
    have h5 : (conj ζ) ^ N = 1 := by rw [← map_pow, h1, map_one]
    have h6 := conj_root hN h1
    have key : ∀ z w, f w = z → f⁻¹ z = w := fun z w h => by
      rw [← h]; exact f.symm_apply_apply w
    rcases h2 with h2 | h2
    · exact ⟨conj ζ, h5, Or.inl fun z => key _ _ (by
        rw [h2]; linear_combination z * h6)⟩
    · exact ⟨ζ, h1, Or.inr fun z => key _ _ (by
        rw [h2, map_mul, map_mul, conj_conj]
        linear_combination (z * ζ * conj ζ) * hu + z * h6)⟩

/-- an angle in `ℚ π` between two directions: the quotient of the phases is a root of unity -/
lemma phase_of_angle {x y : ℂ} (hx : x ≠ 0) (hy : y ≠ 0) {q : ℚ}
    (h : InnerProductGeometry.angle x y = q * Real.pi) : IsOfFinOrder (phase y / phase x) := by
  have e1 : phase y / phase x = (y / x) / conj (y / x) := by
    unfold phase; rw [map_div₀]
    have := (map_ne_zero (starRingEnd ℂ)).2 hx
    have := (map_ne_zero (starRingEnd ℂ)).2 hy
    field_simp
  have hw : y / x ≠ 0 := div_ne_zero hy hx
  set w := y / x with hwdef
  have harg : ∃ q' : ℚ, w.arg = q' * Real.pi := by
    have h1 : |w.arg| = q * Real.pi := by
      rw [← h, InnerProductGeometry.angle_comm, Complex.angle_eq_abs_arg hy hx]
    rcases abs_choice w.arg with h2 | h2
    · exact ⟨q, by rw [← h1, h2]⟩
    · exact ⟨-q, by push_cast; linarith⟩
  obtain ⟨q', hq'⟩ := harg
  have e2 : w / conj w = exp (2 * w.arg * I) := by
    have hr : (‖w‖ : ℂ) ≠ 0 := by exact_mod_cast (norm_pos_iff.2 hw).ne'
    have h3 := norm_mul_exp_arg_mul_I w
    have h4 : conj w = ‖w‖ * exp (-(w.arg * I)) := by
      conv_lhs => rw [← h3]
      rw [map_mul, conj_ofReal, ← exp_conj, map_mul, conj_ofReal, conj_I, mul_neg]
    rw [h4]
    nth_rewrite 1 [← h3]
    rw [mul_div_mul_left _ _ hr, ← exp_sub]
    congr 1; ring
  rw [e1, e2, isOfFinOrder_iff_pow_eq_one]
  refine ⟨q'.den, q'.den_pos, ?_⟩
  rw [← exp_natCast_mul, exp_eq_one_iff]
  refine ⟨q'.num, ?_⟩
  have h5 : (q'.den : ℂ) * (q' : ℂ) = q'.num := by exact_mod_cast Rat.den_mul_eq_num q'
  rw [hq']
  push_cast
  linear_combination (2 * Real.pi * I) * h5

/-- **a polygon whose angles are rational multiples of `π` is rational** (Remark 1.5 (1)): `v` is
the closed polygon, `v (i + n) = v i`, the sides of the table are the segments from `v i` to
`v (i + 1)`, each stored in either direction, and the angle at each vertex, between the two sides
that meet there, is in `ℚ π`.  (The
interior angle is this angle `α` or `2 π - α`.) -/
theorem isRational_of_angles (Q : Table) (hQ : Q.IsPolygonalDomain) {n : ℕ} (hn : 0 < n)
    (v : ℕ → ℂ) (hs : ∀ e ∈ Q.sides, ∃ i < n, e = (v i, v (i + 1)) ∨ e = (v (i + 1), v i))
    (hs' : ∀ i < n, (v i, v (i + 1)) ∈ Q.sides ∨ (v (i + 1), v i) ∈ Q.sides)
    (hv : ∀ i, v (i + n) = v i)
    (ha : ∀ i, ∃ q : ℚ, InnerProductGeometry.angle (v i - v (i + 1)) (v (i + 2) - v (i + 1)) =
      q * Real.pi) :
    Q.IsRational := by
  have hne : ∀ i, v (i + 1) - v i ≠ 0 := by
    have h1 : ∀ i < n, v (i + 1) - v i ≠ 0 := fun i hi =>
      (hs' i hi).elim (fun h => sub_ne_zero.2 (hQ.side_ne _ h).symm) fun h =>
        sub_ne_zero.2 (hQ.side_ne _ h)
    have h2 : ∀ k i, v (i + k * n) = v i := fun k => by
      induction k with
      | zero => intro i; simp
      | succ k ih => intro i; rw [Nat.succ_mul, ← add_assoc, hv, ih]
    intro i
    have h3 := h1 (i % n) (Nat.mod_lt _ hn)
    rw [← h2 (i / n) (i % n), ← h2 (i / n) (i % n + 1)] at h3
    have e : i % n + i / n * n = i := by rw [mul_comm]; exact Nat.mod_add_div i n
    rwa [show i % n + 1 + i / n * n = i + 1 by omega, e] at h3
  let c : ℕ → ℂ := fun i => phase (v (i + 1) - v i)
  have hc0 : ∀ i, c i ≠ 0 := fun i => phase_ne (hne i)
  have hstep : ∀ i, IsOfFinOrder (c (i + 1) / c i) := fun i => by
    obtain ⟨q, hq⟩ := ha i
    have h1 := phase_of_angle (x := v i - v (i + 1)) (y := v (i + 2) - v (i + 1)) (q := q)
      (by rw [← neg_sub]; exact neg_ne_zero.2 (hne i)) (hne (i + 1)) hq
    rwa [← neg_sub (v (i + 1)) (v i), phase_neg] at h1
  have hall : ∀ i, IsOfFinOrder (c i / c 0) := fun i => by
    induction i with
    | zero => rw [div_self (hc0 0)]; exact IsOfFinOrder.one
    | succ i ih =>
      have h1 := (Commute.all _ _).isOfFinOrder_mul (hstep i) ih
      rwa [div_mul_div_cancel₀ (hc0 i)] at h1
  have hN : ∃ N : ℕ, 0 < N ∧ ∀ i < n, (c i / c 0) ^ N = 1 := by
    choose N h1 h2 using fun i => isOfFinOrder_iff_pow_eq_one.1 (hall i)
    refine ⟨∏ i ∈ Finset.range n, N i, Finset.prod_pos fun i _ => h1 i, fun i hi => ?_⟩
    obtain ⟨k, hk⟩ := Finset.dvd_prod_of_mem N (Finset.mem_range.2 hi)
    rw [hk, pow_mul, h2, one_pow]
  obtain ⟨N, h1, h2⟩ := hN
  refine isRational_of_phase Q hQ.side_ne (u := c 0) ?_ h1 fun e he => ?_
  · change phase _ * conj (phase _) = 1
    have h3 := hne 0
    have h4 := (map_ne_zero (starRingEnd ℂ)).2 h3
    unfold phase
    rw [map_div₀, conj_conj]
    field_simp
  · obtain ⟨i, hi, rfl | rfl⟩ := hs e he
    · exact h2 i hi
    · have h3 := h2 i hi
      rwa [show c i = phase (v i - v (i + 1)) by rw [← neg_sub, phase_neg]] at h3

end Sat20
end RationalBilliards
