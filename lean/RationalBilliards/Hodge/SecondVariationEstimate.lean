/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Complex.Exponential

/-!
# The second variation of the Hodge norm, in a Hilbert space

For [Fi16a, Theorem 1.3].  `L` is a real Hilbert space with a symmetric involution `c` (the complex
conjugation of the functions `f` of the forms `Re (f ω)`) and a complex structure `J`
(multiplication
by `i`) that anticommute; `E` is a closed subspace (the exact forms).  The energy of the
form `f` on the surface moved by the diagonal flow is `en c t f = cosh 2t ‖f‖² - sinh 2t ⟪c f, f⟫`.

* `ub`: the competitor `f + 2 t P (c f)` gives an upper bound with the exact second order term;
* `lb`: the same bound for the dual class gives a lower bound with the exact second order term.
-/

open scoped InnerProductSpace RealInnerProductSpace

namespace RationalBilliards
namespace Sat19St

/-! ### The hyperbolic functions -/

lemma exp3 {x : ℝ} (hx : |x| ≤ 1) : |Real.exp x - (1 + x + x ^ 2 / 2)| ≤ |x| ^ 3 * (2 / 9) := by
  have h := Real.exp_bound hx (n := 3) (by norm_num)
  have h1 : ∑ m ∈ Finset.range 3, x ^ m / (m.factorial : ℝ) = 1 + x + x ^ 2 / 2 := by
    simp [Finset.sum_range_succ]
  rw [h1] at h
  refine h.trans (le_of_eq ?_)
  norm_num [Nat.factorial]

lemma hyp {t : ℝ} (ht : |t| ≤ 1 / 2) : |Real.cosh (2 * t) - (1 + 2 * t ^ 2)| ≤ 2 * |t| ^ 3 ∧
    |Real.sinh (2 * t) - 2 * t| ≤ 2 * |t| ^ 3 := by
  have h1 : |2 * t| ≤ 1 := by rw [abs_mul, abs_two]; linarith
  have h2 : |-(2 * t)| ≤ 1 := by rwa [abs_neg]
  have a := exp3 h1
  have b := exp3 h2
  have h3 : |2 * t| ^ 3 = 8 * |t| ^ 3 := by rw [abs_mul, abs_two]; ring
  rw [abs_neg, h3] at b
  rw [h3] at a
  have h4 : 0 ≤ |t| ^ 3 := by positivity
  rw [Real.cosh_eq, Real.sinh_eq]
  rw [abs_le] at a b ⊢
  rw [abs_le]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> nlinarith [a.1, a.2, b.1, b.2]

variable {L : Type*} [NormedAddCommGroup L] [InnerProductSpace ℝ L]

/-- the data: a symmetric involution and a complex structure that anticommute -/
structure CJ (c J : L →ₗ[ℝ] L) : Prop where
  c2 : ∀ x, c (c x) = x
  cs : ∀ x y, ⟪c x, y⟫ = ⟪x, c y⟫
  J2 : ∀ x, J (J x) = -x
  Js : ∀ x y, ⟪J x, y⟫ = -⟪x, J y⟫
  cJ : ∀ x, c (J x) = -J (c x)

namespace CJ

variable {c J : L →ₗ[ℝ] L} (h : CJ c J)

include h

lemma norm_c (x : L) : ‖c x‖ ^ 2 = ‖x‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, h.cs, h.c2, real_inner_self_eq_norm_sq]

lemma norm_J (x : L) : ‖J x‖ ^ 2 = ‖x‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, h.Js, h.J2, inner_neg_right, neg_neg,
      real_inner_self_eq_norm_sq]

lemma inner_JJ (x y : L) : ⟪J x, J y⟫ = ⟪x, y⟫ := by
  rw [h.Js, h.J2, inner_neg_right, neg_neg]

/-- the second involution -/
lemma rot : CJ (J ∘ₗ c) J where
  c2 x := by
    show J (c (J (c x))) = x
    rw [h.cJ, h.c2, map_neg, h.J2, neg_neg]
  cs x y := by
    show ⟪J (c x), y⟫ = ⟪x, J (c y)⟫
    rw [h.Js, h.cs, h.cJ, inner_neg_right, neg_neg]
  J2 := h.J2
  Js := h.Js
  cJ x := by
    show J (c (J x)) = -J (J (c x))
    rw [h.cJ, map_neg]

lemma abs_c (x : L) : |⟪c x, x⟫| ≤ ‖x‖ ^ 2 := by
  have h1 := abs_real_inner_le_norm (c x) x
  have h2 : ‖c x‖ = ‖x‖ := by
    have := h.norm_c x
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 this
  rw [h2] at h1
  rw [sq]; exact h1

end CJ

/-- the energy on the moved surface -/
noncomputable def en (c : L →ₗ[ℝ] L) (t : ℝ) (k : L) : ℝ :=
  Real.cosh (2 * t) * ‖k‖ ^ 2 - Real.sinh (2 * t) * ⟪c k, k⟫

variable {c J : L →ₗ[ℝ] L} (h : CJ c J) (E : Submodule ℝ L) [E.HasOrthogonalProjection]

omit c J in
/-- the projection onto `E` -/
noncomputable def pE (x : L) : L := E.starProjection x

lemma pE_mem (x : L) : pE E x ∈ E := E.starProjection_apply_mem x

lemma pE_orth (x : L) {z : L} (hz : z ∈ E) : ⟪x, z⟫ = ⟪pE E x, z⟫ := by
  have h1 := (Submodule.mem_orthogonal E _).1 (E.sub_starProjection_mem_orthogonal x) z hz
  rw [real_inner_comm, inner_sub_left, sub_eq_zero] at h1
  exact h1

lemma pE_sub (x y : L) : pE E (x - y) = pE E x - pE E y := map_sub _ _ _

lemma pE_neg (x : L) : pE E (-x) = -pE E x := map_neg _ _

lemma pE_smul (r : ℝ) (x : L) : pE E (r • x) = r • pE E x := map_smul _ _ _

lemma pE_self (x : L) : ⟪x, pE E x⟫ = ‖pE E x‖ ^ 2 := by
  rw [pE_orth E x (pE_mem E x), real_inner_self_eq_norm_sq]

lemma pE_le (x : L) : ‖pE E x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
  have h1 : ‖x - pE E x‖ ^ 2 = ‖x‖ ^ 2 - ‖pE E x‖ ^ 2 := by
    rw [norm_sub_sq_real, pE_self]; ring
  nlinarith [sq_nonneg ‖x - pE E x‖]

include h

/-- **the upper bound** -/
theorem ub {t : ℝ} (ht : |t| ≤ 1 / 2) {f : L} (hf : ∀ z ∈ E, ⟪f, z⟫ = 0) :
    en c t (f + (2 * t) • pE E (c f)) ≤ ‖f‖ ^ 2 - 2 * t * ⟪c f, f⟫ + 2 * t ^ 2 * ‖f‖ ^ 2 -
      4 * t ^ 2 * ‖pE E (c f)‖ ^ 2 + 24 * |t| ^ 3 * ‖f‖ ^ 2 := by
  obtain ⟨h1, h2⟩ := hyp ht
  set e := pE E (c f) with he
  have e1 : ⟪f, e⟫ = 0 := hf _ (pE_mem E _)
  have e2 : ⟪c f, e⟫ = ‖e‖ ^ 2 := pE_self E (c f)
  have e3 : ‖e‖ ^ 2 ≤ ‖f‖ ^ 2 := (pE_le E (c f)).trans (h.norm_c f).le
  have e4 := abs_le.1 (h.abs_c f)
  have e5 := abs_le.1 (h.abs_c e)
  have e6 : ‖f + (2 * t) • e‖ ^ 2 = ‖f‖ ^ 2 + 4 * t ^ 2 * ‖e‖ ^ 2 := by
    rw [norm_add_sq_real, inner_smul_right, e1, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]; ring
  have e7 : ⟪c (f + (2 * t) • e), f + (2 * t) • e⟫ =
      ⟪c f, f⟫ + 4 * t * ‖e‖ ^ 2 + 4 * t ^ 2 * ⟪c e, e⟫ := by
    have : ⟪c e, f⟫ = ‖e‖ ^ 2 := by rw [h.cs, real_inner_comm, e2]
    simp only [map_add, map_smul, inner_add_left, inner_add_right, inner_smul_left,
      inner_smul_right, e2, this, conj_trivial]
    ring
  unfold en
  rw [e6, e7]
  set a := ‖f‖ ^ 2
  set b := ‖e‖ ^ 2
  set p := ⟪c f, f⟫
  set q := ⟪c e, e⟫
  set T := |t| with hT
  have hT0 : 0 ≤ T := abs_nonneg t
  have hb : 0 ≤ b := sq_nonneg _
  have ha : 0 ≤ a := sq_nonneg _
  have ht2 : t ^ 2 = T ^ 2 := (sq_abs t).symm
  obtain ⟨r1, hr1⟩ : ∃ r, r = Real.cosh (2 * t) - (1 + 2 * t ^ 2) := ⟨_, rfl⟩
  obtain ⟨r2, hr2⟩ : ∃ r, r = Real.sinh (2 * t) - 2 * t := ⟨_, rfl⟩
  rw [← hr1] at h1
  rw [← hr2] at h2
  have c1 : Real.cosh (2 * t) = 1 + 2 * t ^ 2 + r1 := by rw [hr1]; ring
  have c2 : Real.sinh (2 * t) = 2 * t + r2 := by rw [hr2]; ring
  rw [c1, c2]
  have T3 : 0 ≤ T ^ 3 := by positivity
  have T23 : T ^ 2 ≤ 1 / 4 := by nlinarith
  -- the remainders
  have m1 : r1 * a ≤ 2 * T ^ 3 * a := mul_le_mul_of_nonneg_right (abs_le.1 h1).2 ha
  have m2 : 8 * t ^ 4 * b ≤ 4 * T ^ 3 * a := by
    have : t ^ 4 = T ^ 3 * T := by rw [show t ^ 4 = (t ^ 2) ^ 2 by ring, ht2]; ring
    rw [this]
    have h3 : T ^ 3 * T * b ≤ T ^ 3 * (1 / 2) * a := by gcongr
    linarith
  have m3 : 4 * t ^ 2 * (r1 * b) ≤ 2 * T ^ 3 * a := by
    have h3 : r1 * b ≤ 2 * T ^ 3 * a := (mul_le_mul_of_nonneg_right (abs_le.1 h1).2 hb).trans
      (mul_le_mul_of_nonneg_left e3 (by positivity))
    have h4 : 0 ≤ 2 * T ^ 3 * a := by positivity
    rw [ht2]
    nlinarith [sq_nonneg T]
  have m4 : -(8 * t ^ 3 * q) ≤ 8 * T ^ 3 * a := by
    have h3 : |t ^ 3 * q| ≤ T ^ 3 * a := by
      rw [abs_mul, abs_pow]
      exact mul_le_mul_of_nonneg_left ((abs_le.2 e5).trans e3) T3
    have := (abs_le.1 h3).1
    linarith
  have m5 : -(r2 * (p + 4 * t * b + 4 * t ^ 2 * q)) ≤ 8 * T ^ 3 * a := by
    have h3 : |p + 4 * t * b + 4 * t ^ 2 * q| ≤ 4 * a := by
      have k1 : |4 * t * b| ≤ 2 * a := by
        rw [abs_mul, abs_mul, abs_of_nonneg hb, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
        nlinarith
      have k2 : |4 * t ^ 2 * q| ≤ a := by
        rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 4 * t ^ 2), ht2]
        have k3 := (abs_le.2 e5).trans e3
        nlinarith [abs_nonneg q]
      calc _ ≤ |p| + |4 * t * b| + |4 * t ^ 2 * q| := abs_add_three _ _ _
        _ ≤ 4 * a := by linarith [abs_le.2 e4]
    have h4 : |r2 * (p + 4 * t * b + 4 * t ^ 2 * q)| ≤ 2 * T ^ 3 * (4 * a) := by
      rw [abs_mul]; exact mul_le_mul h2 h3 (abs_nonneg _) (by positivity)
    have := (abs_le.1 h4).1
    linarith
  nlinarith [m1, m2, m3, m4, m5]

/-- the component of `c f` orthogonal to `E` and `J E` -/
theorem Kf_props (f : L) (hE : ∀ x ∈ E, ∀ z ∈ E, ⟪x, J z⟫ = 0) :
    (∀ z ∈ E, ⟪c f - pE E (c f) + J (pE E (J (c f))), z⟫ = 0) ∧
    (∀ z ∈ E, ⟪c f - pE E (c f) + J (pE E (J (c f))), J z⟫ = 0) ∧
    ‖c f - pE E (c f) + J (pE E (J (c f)))‖ ^ 2 + ‖pE E (c f)‖ ^ 2 + ‖pE E (J (c f))‖ ^ 2 =
      ‖f‖ ^ 2 := by
  have h1 : ∀ z ∈ E, ⟪c f - pE E (c f) + J (pE E (J (c f))), z⟫ = 0 := fun z hz => by
    rw [inner_add_left, inner_sub_left, ← pE_orth E _ hz, sub_self, zero_add, h.Js,
      hE _ (pE_mem E _) _ hz, neg_zero]
  have h2 : ∀ z ∈ E, ⟪c f - pE E (c f) + J (pE E (J (c f))), J z⟫ = 0 := fun z hz => by
    rw [inner_add_left, inner_sub_left, hE _ (pE_mem E _) _ hz, h.inner_JJ, ← pE_orth E _ hz, h.Js]
    ring
  refine ⟨h1, h2, ?_⟩
  set K := c f - pE E (c f) + J (pE E (J (c f))) with hK
  have h3 : c f = K + pE E (c f) - J (pE E (J (c f))) := by rw [hK]; abel
  have h4 : ‖c f‖ ^ 2 = ‖K‖ ^ 2 + ‖pE E (c f)‖ ^ 2 + ‖pE E (J (c f))‖ ^ 2 := by
    conv_lhs => rw [h3]
    rw [norm_sub_sq_real, norm_add_sq_real, inner_add_left K, h1 _ (pE_mem E _), h2 _ (pE_mem E _),
      hE _ (pE_mem E _) _ (pE_mem E _), h.norm_J]
    ring
  rw [← h4, h.norm_c]

/-- **the lower bound** by duality -/
theorem lb {t : ℝ} (ht : |t| ≤ 1 / 2) (hE : ∀ x ∈ E, ∀ z ∈ E, ⟪x, J z⟫ = 0) {f k g : L}
    (hf1 : ∀ z ∈ E, ⟪f, z⟫ = 0) (hf2 : ∀ z ∈ E, ⟪f, J z⟫ = 0)
    (hk : k = c f - pE E (c f) + J (pE E (J (c f)))) (hg : g = f - (2 * t) • k) {Hv Hw : ℝ}
    (hU : Hw ≤ en c t (-J g + (2 * t) • pE E (c (-J g)))) (hD : 2 * ⟪f, g⟫ - Hw ≤ Hv) :
    ‖f‖ ^ 2 - 2 * t * ⟪c f, f⟫ + t ^ 2 * (4 * ‖k‖ ^ 2 + 4 * ‖pE E (J (c f))‖ ^ 2 - 2 * ‖f‖ ^ 2) -
      132 * |t| ^ 3 * ‖f‖ ^ 2 ≤ Hv := by
  obtain ⟨k1, k2, k3⟩ := Kf_props h E f hE
  rw [← hk] at k1 k2 k3
  have hg1 : ∀ z ∈ E, ⟪-J g, z⟫ = 0 := fun z hz => by
    rw [inner_neg_left, h.Js, neg_neg, hg, inner_sub_left, inner_smul_left, hf2 z hz, k2 z hz]
    simp
  have h1 := hU.trans (ub h E ht hg1)
  set a := ‖f‖ ^ 2 with ha
  set κ := ‖k‖ ^ 2 with hκ
  set p := ⟪c f, f⟫ with hp
  have a0 : 0 ≤ a := sq_nonneg _
  have κ0 : 0 ≤ κ := sq_nonneg _
  have κa : κ ≤ a := by
    have := sq_nonneg ‖pE E (c f)‖; have := sq_nonneg ‖pE E (J (c f))‖; linarith
  -- the pairings
  have p1 : ⟪f, k⟫ = p := by
    rw [hk, inner_add_right, inner_sub_right, hf1 _ (pE_mem E _), hf2 _ (pE_mem E _), hp,
      real_inner_comm]
    ring
  have p2 : ⟪c f, k⟫ = κ := by
    have h3 : c f = k + pE E (c f) - J (pE E (J (c f))) := by rw [hk]; abel
    conv_lhs => rw [h3]
    rw [real_inner_comm, inner_sub_right, inner_add_right, k1 _ (pE_mem E _), k2 _ (pE_mem E _),
      real_inner_self_eq_norm_sq]
    ring
  have p3 : ‖g‖ ^ 2 = a - 4 * t * p + 4 * t ^ 2 * κ := by
    rw [hg, norm_sub_sq_real, inner_smul_right, p1, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    ring
  have p4 : ⟪f, g⟫ = a - 2 * t * p := by
    rw [hg, inner_sub_right, inner_smul_right, p1, real_inner_self_eq_norm_sq]
  have p5 : ⟪c g, g⟫ = p - 4 * t * κ + 4 * t ^ 2 * ⟪c k, k⟫ := by
    have : ⟪c k, f⟫ = κ := by rw [h.cs, real_inner_comm, p2]
    rw [hg]
    simp only [map_sub, map_smul, inner_sub_left, inner_sub_right, inner_smul_left,
      inner_smul_right, p2, this, conj_trivial]
    ring
  have p6 : ‖-J g‖ ^ 2 = ‖g‖ ^ 2 := by rw [norm_neg, h.norm_J]
  have p7 : c (-J g) = J (c g) := by rw [map_neg, h.cJ, neg_neg]
  have p8 : ⟪c (-J g), -J g⟫ = -⟪c g, g⟫ := by rw [p7, inner_neg_right, h.inner_JJ]
  -- the projection
  set e' := pE E (J (c f)) with he'
  have p9 : pE E (c (-J g)) = e' - (2 * t) • pE E (J (c k)) := by
    rw [p7, hg, map_sub, map_smul, map_sub, map_smul, pE_sub, pE_smul]
  have b1 : ‖e'‖ ^ 2 ≤ a := by have := sq_nonneg ‖pE E (c f)‖; linarith
  have b2 : ‖pE E (J (c k))‖ ^ 2 ≤ a := by
    refine (pE_le E _).trans ?_
    rw [h.norm_J, h.norm_c]; exact κa
  set T := |t| with hT
  have hT0 : 0 ≤ T := abs_nonneg t
  have ht2 : t ^ 2 = T ^ 2 := (sq_abs t).symm
  have p10 : ‖e'‖ ^ 2 - 4 * T * a ≤ ‖pE E (c (-J g))‖ ^ 2 := by
    rw [p9, norm_sub_sq_real, inner_smul_right]
    have h3 := abs_real_inner_le_norm e' (pE E (J (c k)))
    have h4 : ‖e'‖ * ‖pE E (J (c k))‖ ≤ a := by
      nlinarith [sq_nonneg (‖e'‖ - ‖pE E (J (c k))‖)]
    have h5 : |t * ⟪e', pE E (J (c k))⟫| ≤ T * a := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (h3.trans h4) hT0
    have := (abs_le.1 h5).2
    nlinarith [sq_nonneg ‖(2 * t) • pE E (J (c k))‖]
  have q1 := abs_le.1 ((h.abs_c k).trans κa)
  have q0 := abs_le.1 (h.abs_c f)
  rw [p6, p8, p5] at h1
  rw [p4] at hD
  have T3 : 0 ≤ T ^ 3 := by positivity
  have T1 : T ^ 2 ≤ 1 / 4 := by nlinarith
  have g4 : ‖g‖ ^ 2 ≤ 4 * a := by
    rw [p3]
    have h3 : |t * p| ≤ T * a := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (h.abs_c f) hT0
    have := (abs_le.1 h3).1
    have h4 : T * a ≤ 1 / 2 * a := mul_le_mul_of_nonneg_right ht a0
    have h5 : t ^ 2 * κ ≤ 1 / 4 * a := by rw [ht2]; exact mul_le_mul T1 κa κ0 (by norm_num)
    linarith
  -- the remainders
  have m1 : 24 * T ^ 3 * ‖g‖ ^ 2 ≤ 96 * T ^ 3 * a :=
    (mul_le_mul_of_nonneg_left g4 (by positivity)).trans (le_of_eq (by ring))
  have m2 : 4 * t ^ 2 * (‖e'‖ ^ 2 - 4 * T * a) ≤ 4 * t ^ 2 * ‖pE E (c (-J g))‖ ^ 2 :=
    mul_le_mul_of_nonneg_left p10 (by positivity)
  have m2' : 4 * t ^ 2 * (4 * T * a) = 16 * T ^ 3 * a := by rw [ht2]; ring
  have m3 : 8 * t ^ 3 * ⟪c k, k⟫ ≤ 8 * T ^ 3 * a := by
    have h3 : |t ^ 3 * ⟪c k, k⟫| ≤ T ^ 3 * a := by
      rw [abs_mul, abs_pow]; exact mul_le_mul_of_nonneg_left ((h.abs_c k).trans κa) T3
    have := (abs_le.1 h3).2
    linarith
  have m4 : 2 * t ^ 2 * (-(4 * t * p)) ≤ 8 * T ^ 3 * a := by
    have h3 : |t ^ 3 * p| ≤ T ^ 3 * a := by
      rw [abs_mul, abs_pow]; exact mul_le_mul_of_nonneg_left (h.abs_c f) T3
    have h4 := (abs_le.1 h3).1
    have h5 : 2 * t ^ 2 * (-(4 * t * p)) = -(8 * (t ^ 3 * p)) := by ring
    rw [h5]; linarith
  have m5 : 2 * t ^ 2 * (4 * t ^ 2 * κ) ≤ 4 * T ^ 3 * a := by
    have h4 : 2 * t ^ 2 * (4 * t ^ 2 * κ) = 8 * (T ^ 3 * T * κ) := by
      rw [ht2]; ring
    have h5 : T ^ 3 * T * κ ≤ T ^ 3 * (1 / 2) * a := by gcongr
    linarith
  rw [p3] at h1 m1
  linarith

end Sat19St
end RationalBilliards
