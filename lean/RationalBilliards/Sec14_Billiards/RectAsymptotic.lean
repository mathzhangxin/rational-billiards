/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec14_Billiards.RectCount
import RationalBilliards.Sec15_LShape.Asymptotics
import PaperLib.Dynamics.Teichmuller.LatticeCounting

/-!
# Example 14.4: the rectangle

`Rect.rect_asymptotic`: for the `a × b` rectangle `N_Q(R) / R² → 3 / (8 π a b)`, since `N_Q(R)` is
the number of coprime pairs `(m, n)` of natural numbers with `(2 a m)² + (2 b n)² ≤ R²`.
-/

open Set Filter Topology Real

namespace RationalBilliards

namespace Rect

variable {a b : ℝ}

lemma two_len0_le_iff {R : ℝ} (hR : 0 ≤ R) (m n : ℕ) :
    2 * len0 a b m n ≤ R ↔ (2 * a * m) ^ 2 + (2 * b * n) ^ 2 ≤ R ^ 2 := by
  have h0 : 0 ≤ 2 * len0 a b m n := by unfold len0; positivity
  have e : (2 * a * m) ^ 2 + (2 * b * n) ^ 2 = (2 * len0 a b m n) ^ 2 := by
    have h := len0_sq a b m n
    linear_combination (-4 : ℝ) * h
  rw [e, sq_le_sq₀ h0 hR]

/-- The coprime pairs of natural numbers counted by `N_Q(R)`. -/
def natSet (a b R : ℝ) : Set (ℕ × ℕ) := {p | Nat.Coprime p.1 p.2 ∧ 2 * len0 a b p.1 p.2 ≤ R}

/-- The primitive integer vectors in the ellipse. -/
def intSet (a b R : ℝ) : Set (ℤ × ℤ) :=
  {p | Int.gcd p.1 p.2 = 1 ∧ 0 ≤ R ∧ (2 * a * p.1) ^ 2 + (2 * b * p.2) ^ 2 ≤ R ^ 2}

lemma natSet_eq_empty {R : ℝ} (hR : R < 0) : natSet a b R = ∅ := by
  ext p
  simp only [natSet, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and, not_le]
  intro _
  have : 0 ≤ 2 * len0 a b p.1 p.2 := by unfold len0; positivity
  linarith

lemma intSet_eq_empty {R : ℝ} (hR : R < 0) : intSet a b R = ∅ := by
  ext p
  simp only [intSet, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and, not_le]
  intro _ h
  linarith

lemma finite_natSet (ha : 0 < a) (hb : 0 < b) {R : ℝ} (hR : 0 ≤ R) : (natSet a b R).Finite := by
  refine Set.Finite.subset ((Set.finite_Iic ⌊R / (2 * a)⌋₊).prod (Set.finite_Iic ⌊R / (2 * b)⌋₊))
    ?_
  rintro ⟨m, n⟩ ⟨-, h⟩
  rw [two_len0_le_iff hR] at h
  have key : ∀ {c x : ℝ}, 0 < c → 0 ≤ x → ∀ {y : ℝ}, 0 ≤ y → (2 * c * x) ^ 2 + y ≤ R ^ 2 →
      x ≤ R / (2 * c) := by
    intro c x hc hx y hy hxy
    rw [le_div_iff₀ (by positivity)]
    by_contra hcon
    push Not at hcon
    nlinarith
  refine ⟨Nat.le_floor (key ha (Nat.cast_nonneg m) (sq_nonneg _) h), Nat.le_floor ?_⟩
  exact key hb (Nat.cast_nonneg n) (sq_nonneg (2 * a * m)) (by linarith)

/-- Absolute values and signs. -/
def f1 (p : ℤ × ℤ) : (ℕ × ℕ) × (Bool × Bool) :=
  ((p.1.natAbs, p.2.natAbs), (decide (p.1 < 0), decide (p.2 < 0)))

lemma f1_injective : Function.Injective f1 := by
  rintro ⟨p1, p2⟩ ⟨q1, q2⟩ h
  simp only [f1, Prod.mk.injEq, decide_eq_decide] at h
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
  refine Prod.ext ?_ ?_
  · show p1 = q1
    omega
  · show p2 = q2
    omega

lemma f1_mapsTo {R : ℝ} (hR : 0 ≤ R) :
    ∀ p ∈ intSet a b R, f1 p ∈ natSet a b R ×ˢ (Set.univ : Set (Bool × Bool)) := by
  rintro ⟨p1, p2⟩ ⟨hg, -, h⟩
  refine ⟨⟨?_, ?_⟩, Set.mem_univ _⟩
  · show Nat.Coprime p1.natAbs p2.natAbs
    rwa [Int.gcd_eq_natAbs] at hg
  · show 2 * len0 a b p1.natAbs p2.natAbs ≤ R
    rw [two_len0_le_iff hR, Nat.cast_natAbs, Nat.cast_natAbs, Int.cast_abs, Int.cast_abs,
      mul_pow, mul_pow _ (|(p2 : ℝ)|), sq_abs, sq_abs, ← mul_pow, ← mul_pow]
    exact h

lemma finite_intSet (ha : 0 < a) (hb : 0 < b) {R : ℝ} (hR : 0 ≤ R) : (intSet a b R).Finite :=
  Set.Finite.of_injOn (f1_mapsTo hR) f1_injective.injOn
    ((finite_natSet ha hb hR).prod Set.finite_univ)

lemma ncard_intSet_le (ha : 0 < a) (hb : 0 < b) {R : ℝ} (hR : 0 ≤ R) :
    (intSet a b R).ncard ≤ (natSet a b R).ncard * 4 := by
  have h := Set.ncard_le_ncard_of_injOn f1 (f1_mapsTo hR) f1_injective.injOn
    ((finite_natSet ha hb hR).prod Set.finite_univ)
  rw [Set.ncard_prod, Set.ncard_univ] at h
  simpa using h

/-- Choosing signs. -/
def f2 (q : (ℕ × ℕ) × (Bool × Bool)) : ℤ × ℤ :=
  (if q.2.1 then -(q.1.1 : ℤ) else q.1.1, if q.2.2 then -(q.1.2 : ℤ) else q.1.2)

lemma ncard_natSet_le (ha : 0 < a) (hb : 0 < b) {R : ℝ} (hR : 0 ≤ R) :
    (natSet a b R).ncard * 4 ≤ (intSet a b R).ncard + 8 := by
  set T : Set (ℕ × ℕ) := {(1, 0), (0, 1)} with hT
  have hpos : ∀ p ∈ natSet a b R \ T, 1 ≤ p.1 ∧ 1 ≤ p.2 := by
    rintro ⟨m, n⟩ ⟨⟨hc, -⟩, hnT⟩
    simp only [hT, mem_insert_iff, mem_singleton_iff, Prod.mk.injEq, not_or, not_and] at hnT
    have hc' : Nat.Coprime m n := hc
    constructor
    · show 1 ≤ m
      by_contra h0
      have hm : m = 0 := by omega
      subst hm
      have : n = 1 := by simpa using hc'
      exact hnT.2 rfl this
    · show 1 ≤ n
      by_contra h0
      have hn : n = 0 := by omega
      subst hn
      have : m = 1 := by simpa using hc'
      exact hnT.1 this rfl
  have hmaps : ∀ q ∈ (natSet a b R \ T) ×ˢ (Set.univ : Set (Bool × Bool)),
      f2 q ∈ intSet a b R := by
    rintro ⟨⟨m, n⟩, ⟨s, t⟩⟩ ⟨⟨⟨hc, hl⟩, -⟩, -⟩
    have hc' : Nat.Coprime m n := hc
    have hl' : 2 * len0 a b m n ≤ R := hl
    rw [two_len0_le_iff hR] at hl'
    refine ⟨?_, hR, ?_⟩
    · show Int.gcd (if s then -(m : ℤ) else m) (if t then -(n : ℤ) else n) = 1
      cases s <;> cases t <;> simpa [Int.gcd_eq_natAbs] using hc'
    · show (2 * a * ((if s then -(m : ℤ) else m : ℤ) : ℝ)) ^ 2 +
        (2 * b * ((if t then -(n : ℤ) else n : ℤ) : ℝ)) ^ 2 ≤ R ^ 2
      cases s <;> cases t <;> simp only [Bool.false_eq_true, ↓reduceIte, Int.cast_neg,
        Int.cast_natCast, mul_neg, neg_sq] <;> exact hl'
  have hinj : Set.InjOn f2 ((natSet a b R \ T) ×ˢ (Set.univ : Set (Bool × Bool))) := by
    rintro ⟨⟨m, n⟩, ⟨s, t⟩⟩ ⟨hq, -⟩ ⟨⟨m', n'⟩, ⟨s', t'⟩⟩ ⟨hq', -⟩ h
    obtain ⟨h1, h2⟩ := hpos _ hq
    obtain ⟨h1', h2'⟩ := hpos _ hq'
    simp only [f2, Prod.mk.injEq] at h
    obtain ⟨e1, e2⟩ := h
    have h1 : 1 ≤ m := h1
    have h2 : 1 ≤ n := h2
    have h1' : 1 ≤ m' := h1'
    have h2' : 1 ≤ n' := h2'
    have hm : m = m' ∧ s = s' := by
      cases s <;> cases s' <;> simp only [Bool.false_eq_true, ↓reduceIte] at e1 <;>
        first | exact ⟨by omega, rfl⟩ | (exfalso; omega)
    have hn : n = n' ∧ t = t' := by
      cases t <;> cases t' <;> simp only [Bool.false_eq_true, ↓reduceIte] at e2 <;>
        first | exact ⟨by omega, rfl⟩ | (exfalso; omega)
    rw [hm.1, hm.2, hn.1, hn.2]
  have h := Set.ncard_le_ncard_of_injOn f2 hmaps hinj (finite_intSet ha hb hR)
  rw [Set.ncard_prod, Set.ncard_univ] at h
  have hT2 : T.ncard ≤ 2 := by
    rw [hT]
    exact (Set.ncard_insert_le _ _).trans (by simp)
  have hdiff := Set.ncard_le_ncard_sdiff_add_ncard (natSet a b R) T (by rw [hT]; simp)
  have h4 : Nat.card (Bool × Bool) = 4 := by simp
  rw [h4] at h
  omega

/-! ### The lattice `2 a ℤ × 2 b ℤ`, normalized to covolume one -/

open Dynamics

/-- The first basis vector, `(a, 0) / √(a b)`. -/
noncomputable def bv1 (a b : ℝ) : EuclideanSpace ℝ (Fin 2) := !₂[a / Real.sqrt (a * b), 0]

/-- The second basis vector, `(0, b) / √(a b)`. -/
noncomputable def bv2 (a b : ℝ) : EuclideanSpace ℝ (Fin 2) := !₂[0, b / Real.sqrt (a * b)]

lemma planarBasisDet_bv (ha : 0 < a) (hb : 0 < b) : planarBasisDet (bv1 a b) (bv2 a b) = 1 := by
  have hab : 0 < a * b := mul_pos ha hb
  have hs : Real.sqrt (a * b) * Real.sqrt (a * b) = a * b := Real.mul_self_sqrt hab.le
  simp only [planarBasisDet_def, bv1, bv2, Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero,
    sub_zero]
  rw [div_mul_div_comm, hs, div_self hab.ne']

lemma norm_sq_vec (ha : 0 < a) (hb : 0 < b) (p : ℤ × ℤ) :
    ‖planarLatticeVec (bv1 a b) (bv2 a b) p‖ ^ 2 =
      ((a * p.1) ^ 2 + (b * p.2) ^ 2) / (a * b) := by
  have hab : 0 < a * b := mul_pos ha hb
  have hs : Real.sqrt (a * b) ^ 2 = a * b := Real.sq_sqrt hab.le
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
    Fin.sum_univ_two]
  simp only [planarLatticeVec_def, bv1, bv2, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, add_zero, zero_add, Real.norm_eq_abs,
    sq_abs]
  rw [mul_div_assoc', mul_div_assoc', div_pow, div_pow, hs]
  ring

/-- The primitive lattice vectors in the disc of radius `R / (2 √(a b))` are the image of
`intSet a b R`. -/
lemma image_intSet (ha : 0 < a) (hb : 0 < b) (R : ℝ) :
    planarLatticePrim (bv1 a b) (bv2 a b) ∩ Metric.closedBall 0 (R / (2 * Real.sqrt (a * b))) =
      planarLatticeVec (bv1 a b) (bv2 a b) '' intSet a b R := by
  have hab : 0 < a * b := mul_pos ha hb
  have hsq : 0 < Real.sqrt (a * b) := Real.sqrt_pos.2 hab
  have hs : Real.sqrt (a * b) ^ 2 = a * b := Real.sq_sqrt hab.le
  have e1 : (R / (2 * Real.sqrt (a * b))) ^ 2 = R ^ 2 / 4 / (a * b) := by
    rw [div_pow, mul_pow (2 : ℝ) (Real.sqrt (a * b)) 2, hs]
    field_simp
    ring
  have key : ∀ p : ℤ × ℤ, ‖planarLatticeVec (bv1 a b) (bv2 a b) p‖ ≤
      R / (2 * Real.sqrt (a * b)) ↔ 0 ≤ R ∧ (2 * a * p.1) ^ 2 + (2 * b * p.2) ^ 2 ≤ R ^ 2 := by
    intro p
    constructor
    · intro h
      have hR : 0 ≤ R := by
        have h0 := (norm_nonneg _).trans h
        rcases le_or_gt 0 R with h1 | h1
        · exact h1
        · exact absurd h0 (not_le.2 (div_neg_of_neg_of_pos h1 (by positivity)))
      refine ⟨hR, ?_⟩
      have h2 := pow_le_pow_left₀ (norm_nonneg _) h 2
      rw [norm_sq_vec ha hb, e1, div_le_div_iff_of_pos_right hab] at h2
      nlinarith
    · rintro ⟨hR, h⟩
      rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), norm_sq_vec ha hb, e1,
        div_le_div_iff_of_pos_right hab]
      nlinarith
  ext w
  simp only [mem_inter_iff, mem_planarLatticePrim_iff, Metric.mem_closedBall, dist_zero_right,
    mem_image, intSet, mem_ofPred_eq]
  constructor
  · rintro ⟨⟨p, hg, rfl⟩, hball⟩
    exact ⟨p, ⟨hg, (key p).1 hball⟩, rfl⟩
  · rintro ⟨p, ⟨hg, hcond⟩, rfl⟩
    exact ⟨⟨p, hg, rfl⟩, (key p).2 hcond⟩

lemma planarLatticeVec_injective (ha : 0 < a) (hb : 0 < b) :
    Function.Injective (planarLatticeVec (bv1 a b) (bv2 a b)) := by
  intro p q h
  rw [planarLatticeVec_def, planarLatticeVec_def,
    smul_add_smul_eq_iff_of_planarBasisDet_ne_zero (by rw [planarBasisDet_bv ha hb]; exact one_ne_zero)]
    at h
  exact Prod.ext (by exact_mod_cast h.1) (by exact_mod_cast h.2)

/-- The number of primitive integer vectors in the ellipse is `∼ 3 R² / (2 π a b)`. -/
lemma tendsto_intSet (ha : 0 < a) (hb : 0 < b) :
    Tendsto (fun R : ℝ => ((intSet a b R).ncard : ℝ) / R ^ 2) atTop
      (𝓝 (3 / (2 * π * a * b))) := by
  have hab : 0 < a * b := mul_pos ha hb
  have hsq : 0 < Real.sqrt (a * b) := Real.sqrt_pos.2 hab
  have hs : Real.sqrt (a * b) ^ 2 = a * b := Real.sq_sqrt hab.le
  have hdiv : Tendsto (fun R : ℝ => R / (2 * Real.sqrt (a * b))) atTop atTop :=
    tendsto_id.atTop_div_const (by positivity)
  have h1 := (tendsto_ncard_planarLatticePrim_div_pi_sq_of_det_eq_one
    (planarBasisDet_bv ha hb)).comp hdiv
  have h2 := h1.const_mul (π / (4 * (a * b)))
  have e : π / (4 * (a * b)) * (6 / π ^ 2) = 3 / (2 * π * a * b) := by
    field_simp
    ring
  rw [e] at h2
  refine h2.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
  simp only [Function.comp_apply]
  rw [image_intSet ha hb, Set.ncard_image_of_injective _ (planarLatticeVec_injective ha hb),
    div_pow, mul_pow (2 : ℝ) (Real.sqrt (a * b)) 2, hs]
  field_simp
  ring

/-- **Example 14.4.**  For the `a × b` rectangle, `N_Q(R) ∼ 3 R² / (8 π a b)`. -/
theorem rect_asymptotic (ha : 0 < a) (hb : 0 < b) :
    Tendsto (fun R => ((Table.rect a b).N R : ℝ) / R ^ 2) atTop (𝓝 (3 / (8 * π * a * b))) := by
  have hbound : ∀ R : ℝ, |((Table.rect a b).N R : ℝ) - ((intSet a b R).ncard : ℝ) / 4| ≤ 2 := by
    intro R
    rw [N_eq_ncard ha hb]
    show |((natSet a b R).ncard : ℝ) - ((intSet a b R).ncard : ℝ) / 4| ≤ 2
    rcases lt_or_ge R 0 with hR | hR
    · rw [natSet_eq_empty hR, intSet_eq_empty hR]
      simp
    · have h1 : ((intSet a b R).ncard : ℝ) ≤ (natSet a b R).ncard * 4 := by
        exact_mod_cast ncard_intSet_le ha hb hR
      have h2 : ((natSet a b R).ncard : ℝ) * 4 ≤ (intSet a b R).ncard + 8 := by
        exact_mod_cast ncard_natSet_le ha hb hR
      rw [abs_le]
      constructor <;> linarith
  have h := tendsto_div_sq_of_abs_sub_le hbound (tendsto_intSet ha hb)
  have e : 3 / (2 * π * a * b) / 4 = 3 / (8 * π * a * b) := by
    field_simp
    ring
  rwa [e] at h

end Rect

end RationalBilliards
