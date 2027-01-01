/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec14_Billiards.RectFamilies
import RationalBilliards.Sec14_Billiards.UnfoldingOrbits

/-!
# Billiards in a rectangle: the periodic families are the coprime pairs

`Rect.N_eq_ncard`: for the `a × b` rectangle, `N_Q(R)` is the number of pairs of coprime natural
numbers `(m, n)` with `(2 a m)² + (2 b n)² ≤ R²` (including `(1, 0)` and `(0, 1)`, the two
families of trajectories parallel to the sides).
-/

open Set Filter Topology Real

namespace RationalBilliards

namespace Rect

variable {a b : ℝ}

/-- A unit vector has at most one class. -/
lemma hasClass_unique (ha : 0 < a) (hb : 0 < b) {m n m' n' : ℕ} (h : Nat.Coprime m n)
    (h' : Nat.Coprime m' n') {w : ℂ} (hc : HasClass a b m n w) (hc' : HasClass a b m' n' w) :
    m = m' ∧ n = n' := by
  have hL := len0_pos ha hb h
  have hL' := len0_pos ha hb h'
  have e1 : (m : ℝ) * len0 a b m' n' = m' * len0 a b m n := by
    have := hc.1.symm.trans hc'.1
    field_simp at this
    linarith
  have e2 : (n : ℝ) * len0 a b m' n' = n' * len0 a b m n := by
    have := hc.2.symm.trans hc'.2
    field_simp at this
    linarith
  have e3 : (m : ℝ) * n' = m' * n := by
    have h3 : (m : ℝ) * n' * (len0 a b m n * len0 a b m' n') =
        m' * n * (len0 a b m n * len0 a b m' n') := by
      linear_combination (n' : ℝ) * len0 a b m n * e1 - (m' : ℝ) * len0 a b m n * e2
    exact mul_right_cancel₀ (mul_pos hL hL').ne' h3
  have e4 : m * n' = m' * n := by exact_mod_cast e3
  have d1 : m ∣ m' := h.dvd_of_dvd_mul_right (Dvd.intro _ e4)
  have d2 : m' ∣ m := h'.dvd_of_dvd_mul_right (Dvd.intro _ e4.symm)
  have hm : m = m' := Nat.dvd_antisymm d1 d2
  subst hm
  refine ⟨rfl, ?_⟩
  rcases Nat.eq_zero_or_pos m with rfl | hm0
  · have h1 : n = 1 := by simpa using h
    have h2 : n' = 1 := by simpa using h'
    rw [h1, h2]
  · exact (Nat.eq_of_mul_eq_mul_left hm0 e4).symm

/-- The class of a periodic state. -/
noncomputable def cls (ha : 0 < a) (hb : 0 < b) (x : (sys a b).periodicStates) : ℕ × ℕ :=
  ((periodic_spec ha hb x.2).choose, (periodic_spec ha hb x.2).choose_spec.choose)

lemma cls_spec (ha : 0 < a) (hb : 0 < b) (x : (sys a b).periodicStates) :
    Nat.Coprime (cls ha hb x).1 (cls ha hb x).2 ∧
      HasClass a b (cls ha hb x).1 (cls ha hb x).2 x.1.vel ∧
      (sys a b).primLength x.1 = 2 * len0 a b (cls ha hb x).1 (cls ha hb x).2 := by
  obtain ⟨h1, h2, -, h4⟩ := (periodic_spec ha hb x.2).choose_spec.choose_spec
  exact ⟨h1, h2, h4⟩

lemma cls_eq (ha : 0 < a) (hb : 0 < b) (x : (sys a b).periodicStates) {m n : ℕ}
    (hmn : Nat.Coprime m n) (hc : HasClass a b m n x.1.vel) : cls ha hb x = (m, n) := by
  obtain ⟨h1, h2, -⟩ := cls_spec ha hb x
  obtain ⟨e1, e2⟩ := hasClass_unique ha hb h1 hmn h2 hc
  exact Prod.ext e1 e2

lemma periodic_good {x : State Unit} (hx : x ∈ (sys a b).periodicStates) : Good a b x :=
  good_of_mem (fun h0 => by
    have := hx.2.2.1
    rw [h0, norm_zero] at this
    exact zero_ne_one this) hx.1

/-- The generating relation of families preserves the absolute values of the coordinates of
the velocity. -/
lemma familyStep_abs (ha : 0 < a) (hb : 0 < b) {x y : (sys a b).periodicStates}
    (h : (sys a b).FamilyStep x y) :
    |y.1.vel.re| = |x.1.vel.re| ∧ |y.1.vel.im| = |x.1.vel.im| := by
  rcases h with ⟨k, -, z, hz, -, hvel, -⟩ | ⟨-, hvel, -⟩ | h
  · rw [hvel]
    exact orbit_vel ha hb (periodic_good x.2) k z hz
  · rw [hvel]
    exact ⟨rfl, rfl⟩
  · have h' : y.1 = ⟨x.1.piece, x.1.pos, -x.1.vel⟩ := h
    rw [h']
    simp

lemma eqvGen_abs (ha : 0 < a) (hb : 0 < b) {x y : (sys a b).periodicStates}
    (h : Relation.EqvGen (sys a b).FamilyStep x y) :
    |y.1.vel.re| = |x.1.vel.re| ∧ |y.1.vel.im| = |x.1.vel.im| := by
  induction h with
  | rel _ _ h => exact familyStep_abs ha hb h
  | refl => exact ⟨rfl, rfl⟩
  | symm _ _ _ ih => exact ⟨ih.1.symm, ih.2.symm⟩
  | trans _ _ _ _ _ ih1 ih2 => exact ⟨ih2.1.trans ih1.1, ih2.2.trans ih1.2⟩

lemma cls_eq_of_eqvGen (ha : 0 < a) (hb : 0 < b) {x y : (sys a b).periodicStates}
    (h : Relation.EqvGen (sys a b).FamilyStep x y) : cls ha hb x = cls ha hb y := by
  obtain ⟨h1, h2, -⟩ := cls_spec ha hb x
  obtain ⟨e1, e2⟩ := eqvGen_abs ha hb h
  exact (cls_eq ha hb y h1 ⟨by rw [e1]; exact h2.1, by rw [e2]; exact h2.2⟩).symm

/-- The class of a periodic family. -/
noncomputable def famCls (ha : 0 < a) (hb : 0 < b) : (sys a b).Family → ℕ × ℕ :=
  Quotient.lift (s := (sys a b).familySetoid) (cls ha hb) fun _ _ h => cls_eq_of_eqvGen ha hb h

lemma famCls_fam (ha : 0 < a) (hb : 0 < b) (x : (sys a b).periodicStates) :
    famCls ha hb ((sys a b).fam x) = cls ha hb x := rfl

/-- Two periodic states with the same class are in the same family. -/
lemma famCls_injective (ha : 0 < a) (hb : 0 < b) : Function.Injective (famCls ha hb) := by
  intro F G hxy
  obtain ⟨x, rfl⟩ := PolySystem.exists_fam (sys a b) F
  obtain ⟨y, rfl⟩ := PolySystem.exists_fam (sys a b) G
  rw [famCls_fam, famCls_fam] at hxy
  obtain ⟨h1, h2, -⟩ := cls_spec ha hb x
  obtain ⟨-, h2', -⟩ := cls_spec ha hb y
  rw [← hxy] at h2'
  obtain ⟨P, hoff, hP⟩ := exists_lift ha hb x.2.1 h2
  obtain ⟨P', hoff', hP'⟩ := exists_lift ha hb y.2.1 h2'
  have hD : Dom a b _ _ P := dom_of_periodic ha hb h1 hoff (hP ▸ x.2)
  have hD' : Dom a b _ _ P' := dom_of_periodic ha hb h1 hoff' (hP' ▸ y.2)
  have hs := sameFam_all ha hb h1 hD hD'
  rw [hP, hP'] at hs
  obtain ⟨_, _, hs'⟩ := hs
  exact (PolySystem.fam_eq_iff (sys a b)).2 hs'

/-- Every class contains a periodic state. -/
lemma exists_periodic_of_class (ha : 0 < a) (hb : 0 < b) {m n : ℕ} (hmn : Nat.Coprime m n) :
    ∃ x : (sys a b).periodicStates, cls ha hb x = (m, n) := by
  obtain ⟨i, j, hij⟩ := exists_int_combination hmn ((0 : ℤ) + m)
  obtain ⟨Z, z1, z2, zF⟩ := exists_cell_point (c := 1 / 2) (k := 0) ha hb hmn
    (by norm_num) hij
  have hoff : OffGrid a b Z := by
    refine ⟨fun k hk => ?_, fun k hk => ?_⟩
    · rw [hk] at z1
      have h3 : (i : ℝ) < k := lt_of_mul_lt_mul_left z1.1 ha.le
      have h4 : (k : ℝ) < i + 1 := lt_of_mul_lt_mul_left z1.2 ha.le
      have h5 : i < k := by exact_mod_cast h3
      have h6 : k < i + 1 := by exact_mod_cast h4
      omega
    · rw [hk] at z2
      have h3 : (j : ℝ) < k := lt_of_mul_lt_mul_left z2.1 hb.le
      have h4 : (k : ℝ) < j + 1 := lt_of_mul_lt_mul_left z2.2 hb.le
      have h5 : j < k := by exact_mod_cast h3
      have h6 : k < j + 1 := by exact_mod_cast h4
      omega
  have hD : Dom a b m n Z := by
    refine ⟨hoff, fun c hc => ?_⟩
    rw [zF] at hc
    have h1 : (0 : ℝ) < c := by rw [← hc]; norm_num
    have h2 : (c : ℝ) < 1 := by rw [← hc]; norm_num
    have h3 : (0 : ℤ) < c := by exact_mod_cast h1
    have h4 : c < 1 := by exact_mod_cast h2
    omega
  refine ⟨⟨_, foldState_periodic ha hb hmn hD⟩, ?_⟩
  exact cls_eq ha hb _ hmn (hasClass_foldState ha hb hmn hoff)

/-- **The periodic families of the rectangle.**  `N_Q(R)` is the number of pairs of coprime
natural numbers `(m, n)` with `√((2 a m)² + (2 b n)²) ≤ R`. -/
theorem N_eq_ncard (ha : 0 < a) (hb : 0 < b) (R : ℝ) :
    (Table.rect a b).N R =
      Set.ncard {p : ℕ × ℕ | Nat.Coprime p.1 p.2 ∧ 2 * len0 a b p.1 p.2 ≤ R} := by
  have himg : famCls ha hb '' (sys a b).familiesUpTo R =
      {p : ℕ × ℕ | Nat.Coprime p.1 p.2 ∧ 2 * len0 a b p.1 p.2 ≤ R} := by
    ext p
    constructor
    · rintro ⟨F, hF, rfl⟩
      obtain ⟨x, rfl⟩ := PolySystem.exists_fam (sys a b) F
      obtain ⟨h1, -, h3⟩ := cls_spec ha hb x
      rw [famCls_fam]
      exact ⟨h1, by rw [← h3]; exact (PolySystem.mem_familiesUpTo (sys a b)).1 hF x rfl⟩
    · rintro ⟨hcop, hR⟩
      obtain ⟨x, hx⟩ := exists_periodic_of_class ha hb hcop
      refine ⟨(sys a b).fam x, (PolySystem.mem_familiesUpTo (sys a b)).2 fun y hy => ?_, ?_⟩
      · have hcls : cls ha hb y = cls ha hb x := by
          have := congrArg (famCls ha hb) hy
          rwa [famCls_fam, famCls_fam] at this
        rw [(cls_spec ha hb y).2.2, hcls, hx]
        exact hR
      · rw [famCls_fam, hx]
  show ((sys a b).familiesUpTo R).ncard = _
  rw [← himg, Set.ncard_image_of_injective _ (famCls_injective ha hb)]

end Rect

end RationalBilliards
