/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec14_Billiards.LocalFiniteness
import RationalBilliards.Sec14_Billiards.UnfoldingFamilies
import Mathlib.Algebra.Field.ZMod

/-!
# Cyclic covers of a polygonal translation surface (Lemma 15.14, "Lifting cylinders")

"For a nonzero class `χ ∈ H¹(Z; 𝔽_p)` let `Z_χ → Z` be the associated connected unbranched cyclic
cover of degree `p`, with the pulled-back translation structure" (tex 6116–6121).  For a surface
presented by polygons (`PolySystem`) the class is given by the values `χ i e ∈ ℤ/p` on the sides,
with opposite values on glued sides (`IsCochain`); the cover has the pieces `(i, k)`, `k ∈ ℤ/p`, and
crossing the side `e` of `i` adds `χ i e` to `k`.  (That the cover is unbranched, i.e. that the
values around each vertex add up to zero, is a further condition; the results here do not need it.)

This file: the definition, `isTranslationSurface_cyclicCover`, and the orbits upstairs
(`orbit_up`): the sheet after `n` crossings is `k + mon a n`, where `mon a n` is the sum of the
values of `χ` on the sides crossed; `hol a`, the value of `χ` on the closed trajectory of a periodic
state; the period and the primitive length upstairs, `up_period`, `up_primLength`: "`p` cylinders of
the same circumference.  Otherwise it is a single cylinder, of `p` times the circumference"
(tex 6138–6140).
The families are in `Sec15_LShape/LiftedCylinders.lean`.
-/

open Set

namespace RationalBilliards
namespace PolySystem

variable {ι : Type*} (S : PolySystem ι) {p : ℕ} (χ : ι → ℂ × ℂ → ZMod p)

/-- (D) **the cyclic cover** for the values `χ` on the sides (tex 6117–6121) -/
def cyclicCover : PolySystem (ι × ZMod p) where
  piece i := S.piece i.1
  sides i := S.sides i.1
  marked i := S.marked i.1
  next i e := (S.next i.1 e, i.2 + χ i.1 e)
  lin i e := S.lin i.1 e
  shift i e := S.shift i.1 e

/-- (D) `χ` is a class on the glued surface: crossing back undoes the crossing -/
def IsCochain : Prop := ∀ i, ∀ e ∈ S.sides i, χ (S.next i e) (S.glue i e) = -χ i e

/-- the cover is a translation surface -/
theorem isTranslationSurface_cyclicCover (hS : S.IsTranslationSurface) (hχ : S.IsCochain χ) :
    (S.cyclicCover χ).IsTranslationSurface where
  wellFormed :=
    { isOpen := fun i => hS.wellFormed.isOpen i.1
      isBounded := fun i => hS.wellFormed.isBounded i.1
      frontier_eq := fun i => hS.wellFormed.frontier_eq i.1
      side_ne := fun i => hS.wellFormed.side_ne i.1
      sides_disjoint := fun i => hS.wellFormed.sides_disjoint i.1
      marked_subset := fun i => hS.wellFormed.marked_subset i.1 }
  leftOriented i := hS.leftOriented i.1
  lin_eq i := hS.lin_eq i.1
  glued_mem i := hS.glued_mem i.1
  next_next i e he := Prod.ext (hS.next_next i.1 e he) (by
    show i.2 + χ i.1 e + χ (S.next i.1 e) (S.glue i.1 e) = i.2
    rw [hχ i.1 e he]; ring)
  shift_glued i := hS.shift_glued i.1

variable {S χ}

/-- (D) a state on the sheet `k` -/
def up (k : ZMod p) (a : State ι) : State (ι × ZMod p) := ⟨(a.piece, k), a.pos, a.vel⟩

/-- (D) the state downstairs -/
def dn (A : State (ι × ZMod p)) : State ι := ⟨A.piece.1, A.pos, A.vel⟩

@[simp] lemma dn_up (k : ZMod p) (a : State ι) : dn (up k a) = a := rfl
@[simp] lemma up_dn (A : State (ι × ZMod p)) : up A.piece.2 (dn A) = A := rfl

lemma up_inj {k k' : ZMod p} {a b : State ι} (h : up k a = up k' b) : k = k' ∧ a = b :=
  ⟨congrArg (fun A : State (ι × ZMod p) => A.piece.2) h, congrArg dn h⟩

variable (S χ) in
open Classical in
/-- (D) the value of `χ` on the side that `a` reaches next (`0` if the trajectory stops) -/
noncomputable def stepχ (a : State ι) : ZMod p :=
  if h : S.RegularHit a then χ a.piece h.2.choose else 0

lemma stepχ_eq (hW : S.WellFormed) {a : State ι} (hav : S.AvoidsMarked a) {e : ℂ × ℂ}
    (he : e ∈ S.sides a.piece) (hp : S.hitPoint a ∈ openSegment ℝ e.1 e.2) :
    S.stepχ χ a = χ a.piece e := by
  have hreg : S.RegularHit a := ⟨hav, e, he, hp⟩
  unfold stepχ
  rw [dite_eq_left_of_eq_true (eq_true hreg),
    side_unique hW hreg.2.choose_spec.1 he hreg.2.choose_spec.2 hp]

lemma step_up (k : ZMod p) (a : State ι) :
    (S.cyclicCover χ).step (up k a) = (S.step a).map (up (k + S.stepχ χ a)) := by
  by_cases h : S.RegularHit a
  · have h' : (S.cyclicCover χ).RegularHit (up k a) := h
    unfold step stepχ
    rw [dite_eq_left_of_eq_true (eq_true h'), dite_eq_left_of_eq_true (eq_true h),
      dite_eq_left_of_eq_true (eq_true h)]
    rfl
  · rw [step_eq_none h, step_eq_none (S := S.cyclicCover χ) (st := up k a) h]
    rfl

variable (S χ) in
/-- (D) the value of `χ` on the path of `n` crossings from `a` -/
noncomputable def mon (a : State ι) : ℕ → ZMod p
  | 0 => 0
  | n + 1 => mon a n + (S.orbit a n).elim 0 (S.stepχ χ)

/-- **the orbit upstairs** -/
lemma orbit_up (k : ZMod p) (a : State ι) (n : ℕ) :
    (S.cyclicCover χ).orbit (up k a) n = (S.orbit a n).map (up (k + S.mon χ a n)) := by
  induction n with
  | zero => simp [orbit, mon]
  | succ n ih =>
    show ((S.cyclicCover χ).orbit (up k a) n).bind (S.cyclicCover χ).step =
      ((S.orbit a n).bind S.step).map _
    rw [ih]
    cases h : S.orbit a n with
    | none => rfl
    | some b =>
      show (S.cyclicCover χ).step (up (k + S.mon χ a n) b) = (S.step b).map _
      rw [step_up]
      congr 2
      simp only [mon, h, Option.elim]
      ring

lemma mon_add {a b : State ι} {m : ℕ} (h : S.orbit a m = some b) (j : ℕ) :
    S.mon χ a (m + j) = S.mon χ a m + S.mon χ b j := by
  induction j with
  | zero => simp [mon]
  | succ j ih =>
    show S.mon χ a (m + j) + (S.orbit a (m + j)).elim 0 (S.stepχ χ) = _
    rw [ih, orbit_of_eq_some h]
    simp only [mon]
    ring

lemma mon_mul {β : State ι} {n : ℕ} (h : S.orbit β n = some β) (q : ℕ) :
    S.mon χ β (n * q) = q * S.mon χ β n := by
  induction q with
  | zero => simp [mon]
  | succ q ih =>
    rw [Nat.mul_succ, Nat.add_comm, mon_add h, ih]
    push_cast; ring

/-! ### Periodic states -/

variable (S χ) in
/-- (D) **the value of `χ` on the closed trajectory of a periodic state**, run through once from its
first boundary state -/
noncomputable def hol (a : State ι) : ZMod p :=
  S.mon χ a (1 + S.period a) - S.mon χ a 1

/-- the sheet after `q` periods -/
lemma mon_periods {a : State ι} (h : S.IsPeriodic a) (q : ℕ) :
    S.mon χ a (1 + S.period a * q) = S.mon χ a 1 + q * S.hol χ a := by
  obtain ⟨-, hs, hp⟩ := isPeriodicWith_period h
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 hs
  have hbb : S.orbit b (S.period a) = some b := by
    rw [← orbit_of_eq_some hb, add_comm, hp, hb]
  rw [mon_add hb, mon_mul hbb, hol, mon_add hb]
  ring

lemma isPeriodicWith_iff_dvd {a : State ι} (h : S.IsPeriodic a) {N : ℕ} (hN : 0 < N) :
    S.IsPeriodicWith a N ↔ S.period a ∣ N := by
  have hp := isPeriodicWith_period h
  constructor
  · intro hN'
    have hmod : S.orbit a (N % S.period a + 1) = S.orbit a 1 := by
      have h1 := orbit_add_mul_period S hp (N / S.period a)
      have h2 : ∀ i, S.orbit a (1 + i + N / S.period a * S.period a) = S.orbit a (1 + i) := by
        intro i
        generalize N / S.period a = q
        induction q with
        | zero => simp
        | succ q ih =>
          rw [show 1 + i + (q + 1) * S.period a = 1 + (i + q * S.period a) + S.period a by ring,
            orbit_add_period S hp, ← ih, add_assoc]
      have h3 := h2 (N % S.period a)
      rw [add_assoc, mul_comm, Nat.mod_add_div, add_comm 1 N, hN'.2.2] at h3
      rw [add_comm, ← h3]
    by_contra hd
    have hpos : 0 < N % S.period a := Nat.pos_of_ne_zero fun h0 => hd (Nat.dvd_of_mod_eq_zero h0)
    have hlt := Nat.mod_lt N hp.1
    have hle : S.period a ≤ N % S.period a := by
      classical
      have h4 : S.period a = Nat.find h := by unfold PolySystem.period; simp only [h, ↓reduceDIte]
      have h5 := Nat.find_min' h (⟨hpos, hp.2.1, hmod⟩ : S.IsPeriodicWith a (N % S.period a))
      rwa [← h4] at h5
    omega
  · rintro ⟨q, rfl⟩
    refine ⟨hN, hp.2.1, ?_⟩
    rw [add_comm, mul_comm]
    exact orbit_add_mul_period S hp q

/-- periodic upstairs with `N` crossings: periodic downstairs with `N` crossings, and the value of
`χ` on them is zero -/
lemma isPeriodicWith_up {k : ZMod p} {a : State ι} {N : ℕ} :
    (S.cyclicCover χ).IsPeriodicWith (up k a) N ↔
      S.IsPeriodicWith a N ∧ S.mon χ a (1 + N) = S.mon χ a 1 := by
  unfold IsPeriodicWith
  rw [orbit_up, orbit_up, Option.isSome_map]
  constructor
  · rintro ⟨h0, h1, h2⟩
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 h1
    rw [hb] at h2
    obtain ⟨c, hc, hcb⟩ := Option.map_eq_some_iff.1 h2
    obtain ⟨e1, e2⟩ := up_inj hcb
    refine ⟨⟨h0, h1, by rw [hc, hb, e2]⟩, ?_⟩
    rw [add_comm]
    exact add_left_cancel e1
  · rintro ⟨⟨h0, h1, h2⟩, h3⟩
    refine ⟨h0, h1, ?_⟩
    rw [h2, add_comm N 1, h3]

variable [hp : Fact p.Prime]

lemma isPeriodic_up {k : ZMod p} {a : State ι} :
    (S.cyclicCover χ).IsPeriodic (up k a) ↔ S.IsPeriodic a := by
  constructor
  · rintro ⟨N, h⟩; exact ⟨N, (isPeriodicWith_up.1 h).1⟩
  · intro h
    refine ⟨S.period a * p, isPeriodicWith_up.2
      ⟨(isPeriodicWith_iff_dvd h ?_).2 (dvd_mul_right _ _), ?_⟩⟩
    · exact Nat.mul_pos (isPeriodicWith_period h).1 hp.out.pos
    · rw [mon_periods h]; simp

/-- **the period upstairs**: the same if `χ` vanishes on the trajectory, `p` times it otherwise -/
theorem up_period {k : ZMod p} {a : State ι} (h : S.IsPeriodic a) :
    (S.cyclicCover χ).period (up k a) =
      if S.hol χ a = 0 then S.period a else S.period a * p := by
  have hU : (S.cyclicCover χ).IsPeriodic (up k a) := isPeriodic_up.2 h
  have hpos := (isPeriodicWith_period h).1
  have hUp := isPeriodicWith_period hU
  have key : ∀ q, 0 < q → ((S.cyclicCover χ).IsPeriodicWith (up k a) (S.period a * q) ↔
      (q : ZMod p) * S.hol χ a = 0) := fun q hq => by
    rw [isPeriodicWith_up, isPeriodicWith_iff_dvd h (Nat.mul_pos hpos hq), mon_periods h]
    simp
  obtain ⟨q, hq⟩ := (isPeriodicWith_iff_dvd h hUp.1).1 (isPeriodicWith_up.1 hUp).1
  have hq0 : 0 < q := Nat.pos_of_ne_zero (by
    rintro rfl; rw [hq, mul_zero] at hUp; exact lt_irrefl _ hUp.1)
  rw [hq] at hUp ⊢
  have h1 := (key q hq0).1 hUp
  have hdvd : ∀ q' : ℕ, 0 < q' → (q' : ZMod p) * S.hol χ a = 0 → q ∣ q' := fun q' hq' hz => by
    have h2 := (isPeriodicWith_iff_dvd hU (Nat.mul_pos hpos hq')).1 ((key q' hq').2 hz)
    rw [hq] at h2
    exact Nat.dvd_of_mul_dvd_mul_left hpos h2
  split
  · rename_i h0
    have := Nat.dvd_one.1 (hdvd 1 one_pos (by rw [h0, mul_zero]))
    rw [this, mul_one]
  · rename_i h0
    have h2 : p ∣ q := (ZMod.natCast_eq_zero_iff q p).1 ((mul_eq_zero.1 h1).resolve_right h0)
    rw [Nat.dvd_antisymm (hdvd p hp.out.pos (by simp)) h2]

/-- the lengths of the segments repeat -/
lemma segLength_add_period {a : State ι} (h : S.IsPeriodic a) (i q : ℕ) :
    S.segLength (S.orbit a (1 + (i + S.period a * q))) = S.segLength (S.orbit a (1 + i)) := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [show 1 + (i + S.period a * (q + 1)) = 1 + (i + S.period a * q) + S.period a by ring,
      orbit_add_period S (isPeriodicWith_period h), ih]

lemma primLength_eq_range (a : State ι) :
    S.primLength a = ∑ k ∈ Finset.range (S.period a), S.segLength (S.orbit a (1 + k)) := by
  unfold PolySystem.primLength
  rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel]

omit hp in
lemma segLength_up (k : ZMod p) (a : State ι) (n : ℕ) :
    (S.cyclicCover χ).segLength ((S.cyclicCover χ).orbit (up k a) n) =
      S.segLength (S.orbit a n) := by
  rw [orbit_up]
  cases S.orbit a n <;> rfl

/-- **the primitive length upstairs** (tex 6138–6140) -/
theorem up_primLength {k : ZMod p} {a : State ι} (h : S.IsPeriodic a) :
    (S.cyclicCover χ).primLength (up k a) =
      if S.hol χ a = 0 then S.primLength a else p * S.primLength a := by
  rw [primLength_eq_range, up_period h]
  simp only [segLength_up]
  split
  · exact (primLength_eq_range a).symm
  · rw [primLength_eq_range a]
    generalize p = q
    induction q with
    | zero => simp
    | succ q ih =>
      rw [Nat.mul_succ, Finset.sum_range_add, ih]
      push_cast
      rw [add_mul, one_mul]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [add_comm (S.period a * q) i, segLength_add_period h]

end PolySystem
end RationalBilliards
