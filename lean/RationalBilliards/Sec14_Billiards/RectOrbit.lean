/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec14_Billiards.Bands
import RationalBilliards.Sec14_Billiards.RectFold
import RationalBilliards.Sec14_Billiards.UnfoldingFamilies

/-!
# Billiards in a rectangle: trajectories are folded straight lines

For a good state `st` of the billiard in the rectangle, with crossing times `time st k`:

* `Rect.orbit_spec`: the `k`-th state of the orbit is good, and its ray is the folded image of
  the straight line of `st` after the time `time st k`;
* `Rect.no_corner_before`: the straight line of `st` meets no point of the corner lattice
  `a ℤ × b ℤ` while the orbit is defined;
* `Rect.orbit_isSome`: if the straight line of `st` never meets the corner lattice, the orbit
  never stops;
* `Rect.exists_leg`: a point of the straight line of `st` in the open cell at distance `n` from
  the rectangle lies on the `n`-th leg of the orbit.
-/

open Set Filter Topology Real
open scoped ComplexConjugate

namespace RationalBilliards

namespace Rect

variable {a b : ℝ}

/-! ### Crossing times -/

/-- The hit time of an optional state. -/
noncomputable def hitT (a b : ℝ) (o : Option (State Unit)) : ℝ :=
  o.elim 0 fun x => (sys a b).hitTime x

/-- The time of the `k`-th boundary crossing of the trajectory of `st`. -/
noncomputable def time (a b : ℝ) (st : State Unit) : ℕ → ℝ
  | 0 => 0
  | k + 1 => time a b st k + hitT a b ((sys a b).orbit st k)

@[simp] lemma time_zero (st : State Unit) : time a b st 0 = 0 := rfl

lemma time_succ (st : State Unit) (k : ℕ) :
    time a b st (k + 1) = time a b st k + hitT a b ((sys a b).orbit st k) := rfl

lemma time_succ_of {st x : State Unit} {k : ℕ} (h : (sys a b).orbit st k = some x) :
    time a b st (k + 1) = time a b st k + (sys a b).hitTime x := by
  rw [time_succ, h]; rfl

lemma hitTime_nonneg (x : State Unit) : 0 ≤ (sys a b).hitTime x :=
  Real.sInf_nonneg fun _ ht => ht.1.le

lemma hitT_nonneg (o : Option (State Unit)) : 0 ≤ hitT a b o := by
  cases o with
  | none => exact le_rfl
  | some x => exact hitTime_nonneg x

lemma time_mono (st : State Unit) : Monotone (time a b st) :=
  monotone_nat_of_le_succ fun k => by
    have := hitT_nonneg (a := a) (b := b) ((sys a b).orbit st k)
    rw [time_succ]
    linarith

lemma time_nonneg (st : State Unit) (k : ℕ) : 0 ≤ time a b st k := by
  have := time_mono (a := a) (b := b) st (Nat.zero_le k)
  simpa using this

/-- The crossing times of `st` and of its first successor. -/
lemma time_succ' {st st₁ : State Unit} (h : (sys a b).step st = some st₁) (k : ℕ) :
    time a b st (k + 1) = (sys a b).hitTime st + time a b st₁ k := by
  induction k with
  | zero => rw [time_succ_of (x := st) rfl]; simp
  | succ k ih =>
    rw [time_succ, ih, time_succ, PolySystem.orbit_succ', h]
    simp only [Option.bind_some]
    ring

/-! ### The orbit is the folded straight line -/

lemma Good.pos_mem_closure (ha : 0 < a) (hb : 0 < b) {x : State Unit} (h : Good a b x) :
    (0 ≤ x.pos.re ∧ x.pos.re ≤ a) ∧ (0 ≤ x.pos.im ∧ x.pos.im ≤ b) := by
  have hc : Tendsto (fun τ : ℝ => x.pos + τ • x.vel) (𝓝[>] 0) (𝓝 x.pos) := by
    have : Continuous fun τ : ℝ => x.pos + τ • x.vel := by fun_prop
    have h0 := this.tendsto 0
    rw [zero_smul, add_zero] at h0
    exact h0.mono_left nhdsWithin_le_nhds
  have hcl : x.pos ∈ closure (Q a b) := mem_closure_of_tendsto hc h.2
  rw [Q, Complex.closure_reProdIm, closure_Ioo ha.ne, closure_Ioo hb.ne] at hcl
  exact ⟨hcl.1, hcl.2⟩

lemma foldPos_of_mem_closure (ha : 0 < a) (hb : 0 < b) {p : ℂ}
    (h : (0 ≤ p.re ∧ p.re ≤ a) ∧ (0 ≤ p.im ∧ p.im ≤ b)) : foldPos a b p = p := by
  simp only [foldPos, fold_of_mem ha h.1.1 h.1.2, fold_of_mem hb h.2.1 h.2.2]

/-- **The orbit is the folded straight line.** -/
theorem orbit_spec (ha : 0 < a) (hb : 0 < b) {st : State Unit} (h : Good a b st) :
    ∀ (k : ℕ) (x : State Unit), (sys a b).orbit st k = some x →
      Good a b x ∧ ‖x.vel‖ = ‖st.vel‖ ∧ (0 < k → ¬ Corner a b x.pos) ∧
      ∀ τ : ℝ, foldState a b (x.pos + τ • x.vel) x.vel =
        foldState a b (st.pos + (time a b st k + τ) • st.vel) st.vel := by
  intro k
  induction k with
  | zero =>
    intro x hx
    obtain rfl : st = x := Option.some.inj hx
    exact ⟨h, rfl, fun h0 => absurd h0 (lt_irrefl 0), fun τ => by rw [time_zero, zero_add]⟩
  | succ k ih =>
    intro x hx
    rw [PolySystem.orbit_succ, Option.bind_eq_some_iff] at hx
    obtain ⟨y, hy, hstep⟩ := hx
    obtain ⟨hgy, hny, -, hfy⟩ := ih y hy
    rcases step_good ha hb hgy with ⟨st₁, hs, hg₁, hpos, hnc, hrefl⟩ | ⟨hs, -⟩
    · obtain rfl : st₁ = x := Option.some.inj (hs.symm.trans hstep)
      refine ⟨hg₁, hrefl.norm_eq.trans hny, fun _ => by rw [hpos]; exact hnc, fun τ => ?_⟩
      rw [hpos, hrefl.foldState ha hb τ, time_succ_of hy]
      have e : (sys a b).hitPoint y + τ • y.vel = y.pos + ((sys a b).hitTime y + τ) • y.vel := by
        rw [PolySystem.hitPoint_eq, add_smul, add_assoc]
      rw [e, hfy, add_assoc]
    · rw [hs] at hstep
      cases hstep

/-- On the `k`-th leg, the state of the billiard is the folded state of the straight line. -/
lemma leg_eq (ha : 0 < a) (hb : 0 < b) {st : State Unit} (h : Good a b st) {k : ℕ}
    {x : State Unit} (hx : (sys a b).orbit st k = some x) {s : ℝ} (hs0 : 0 < s)
    (hs : s < (sys a b).hitTime x) :
    foldState a b (st.pos + (time a b st k + s) • st.vel) st.vel = x.fwd s := by
  rw [← (orbit_spec ha hb h k x hx).2.2.2 s, foldState_of_mem ha hb (mem_Q_of_lt_hitTime hs0 hs)]
  rfl

lemma Refl.abs_eq {H w w' : ℂ} (h : Refl a b H w w') : |w'.re| = |w.re| ∧ |w'.im| = |w.im| := by
  rcases h with ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ <;> simp

/-- Along the orbit the two coordinates of the velocity only change sign. -/
theorem orbit_vel (ha : 0 < a) (hb : 0 < b) {st : State Unit} (h : Good a b st) :
    ∀ (k : ℕ) (x : State Unit), (sys a b).orbit st k = some x →
      |x.vel.re| = |st.vel.re| ∧ |x.vel.im| = |st.vel.im| := by
  intro k
  induction k with
  | zero =>
    intro x hx
    obtain rfl : st = x := Option.some.inj hx
    exact ⟨rfl, rfl⟩
  | succ k ih =>
    intro x hx
    rw [PolySystem.orbit_succ, Option.bind_eq_some_iff] at hx
    obtain ⟨y, hy, hstep⟩ := hx
    obtain ⟨h1, h2⟩ := ih y hy
    rcases step_good ha hb (orbit_spec ha hb h k y hy).1 with ⟨st₁, hs, -, -, -, hrefl⟩ | ⟨hs, -⟩
    · obtain rfl : st₁ = x := Option.some.inj (hs.symm.trans hstep)
      exact ⟨hrefl.abs_eq.1.trans h1, hrefl.abs_eq.2.trans h2⟩
    · rw [hs] at hstep
      cases hstep

/-- After the first crossing the states of the orbit are on the boundary. -/
theorem orbit_pos_not_mem (ha : 0 < a) (hb : 0 < b) {st : State Unit} (h : Good a b st)
    {k : ℕ} (hk : 0 < k) {x : State Unit} (hx : (sys a b).orbit st k = some x) :
    x.pos ∉ Q a b := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  rw [PolySystem.orbit_succ, Option.bind_eq_some_iff] at hx
  obtain ⟨y, hy, hstep⟩ := hx
  have hgy := (orbit_spec ha hb h j y hy).1
  rcases step_good ha hb hgy with ⟨st₁, hs, -, hpos, -, -⟩ | ⟨hs, -⟩
  · obtain rfl : st₁ = x := Option.some.inj (hs.symm.trans hstep)
    rw [hpos]
    exact PolySystem.hitPoint_not_mem (sys_wellFormed ha hb) y hgy.1
  · rw [hs] at hstep
    cases hstep

/-! ### The corner lattice -/

/-- The corner lattice `a ℤ × b ℤ`. -/
def LatticeCorner (a b : ℝ) (P : ℂ) : Prop := (∃ k : ℤ, P.re = a * k) ∧ ∃ l : ℤ, P.im = b * l

lemma LatticeCorner.foldPos (ha : 0 < a) (hb : 0 < b) {P : ℂ} (h : LatticeCorner a b P) :
    Corner a b (foldPos a b P) := by
  obtain ⟨⟨k, hk⟩, l, hl⟩ := h
  exact ⟨by simpa [Rect.foldPos, hk] using fold_grid ha k,
    by simpa [Rect.foldPos, hl] using fold_grid hb l⟩

lemma fold_eq_end (ha : 0 < a) {x : ℝ} (h : fold a x = 0 ∨ fold a x = a) : ∃ k : ℤ, x = a * k := by
  by_contra hcon
  push Not at hcon
  have := fold_mem_Ioo ha hcon
  rcases h with h | h <;> linarith

lemma latticeCorner_of_foldPos (ha : 0 < a) (hb : 0 < b) {P : ℂ}
    (h : Corner a b (foldPos a b P)) : LatticeCorner a b P :=
  ⟨fold_eq_end ha h.1, fold_eq_end hb h.2⟩

lemma Corner.not_mem_Q {p : ℂ} (h : Corner a b p) : p ∉ Q a b := by
  intro hp
  obtain ⟨⟨h1, h2⟩, -⟩ := mem_Q.1 hp
  rcases h.1 with h0 | h0 <;> linarith

lemma Corner.mem_closure (ha : 0 < a) (hb : 0 < b) {p : ℂ} (h : Corner a b p) :
    (0 ≤ p.re ∧ p.re ≤ a) ∧ (0 ≤ p.im ∧ p.im ≤ b) := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨?_, ?_⟩
  · rcases h1 with h0 | h0 <;> constructor <;> linarith
  · rcases h2 with h0 | h0 <;> constructor <;> linarith

/-- The straight line of a good state meets no point of the corner lattice while the orbit is
defined. -/
theorem no_corner_before (ha : 0 < a) (hb : 0 < b) {st : State Unit} (h : Good a b st) :
    ∀ (k : ℕ) (x : State Unit), (sys a b).orbit st k = some x → ∀ τ : ℝ, 0 < τ →
      τ < time a b st k + (sys a b).hitTime x → ¬ LatticeCorner a b (st.pos + τ • st.vel) := by
  -- (A) strictly inside a leg
  have hA : ∀ (k : ℕ) (x : State Unit), (sys a b).orbit st k = some x → ∀ s : ℝ, 0 < s →
      s < (sys a b).hitTime x →
      ¬ LatticeCorner a b (st.pos + (time a b st k + s) • st.vel) := by
    intro k x hx s hs0 hs hc
    have h1 := congrArg State.pos (leg_eq ha hb h hx hs0 hs)
    have h2 : foldPos a b (st.pos + (time a b st k + s) • st.vel) = x.pos + s • x.vel := h1
    have h3 := hc.foldPos ha hb
    rw [h2] at h3
    exact h3.not_mem_Q (mem_Q_of_lt_hitTime hs0 hs)
  intro k
  induction k with
  | zero =>
    intro x hx τ hτ0 hτ
    have := hA 0 x hx τ hτ0 (by simpa using hτ)
    simpa using this
  | succ k ih =>
    intro x hx τ hτ0 hτ
    obtain ⟨y, hy, hstep⟩ := Option.bind_eq_some_iff.1 (by rwa [PolySystem.orbit_succ] at hx)
    rcases lt_trichotomy τ (time a b st (k + 1)) with hlt | heq | hgt
    · exact ih y hy τ hτ0 (by rwa [time_succ_of hy] at hlt)
    · -- at the crossing time: the entry point is not a corner
      intro hc
      obtain ⟨hgx, -, hnc, hfx⟩ := orbit_spec ha hb h (k + 1) x hx
      have h1 := congrArg State.pos (hfx 0)
      have h2 : foldPos a b (x.pos + (0 : ℝ) • x.vel) =
          foldPos a b (st.pos + (time a b st (k + 1) + 0) • st.vel) := h1
      rw [zero_smul, add_zero, add_zero, foldPos_of_mem_closure ha hb (hgx.pos_mem_closure ha hb),
        ← heq] at h2
      exact hnc (Nat.succ_pos k) (h2 ▸ hc.foldPos ha hb)
    · have := hA (k + 1) x hx (τ - time a b st (k + 1)) (by linarith) (by linarith)
      rwa [add_sub_cancel] at this

/-- If the straight line of a good state never meets the corner lattice, its orbit never
stops. -/
theorem orbit_isSome (ha : 0 < a) (hb : 0 < b) {st : State Unit} (h : Good a b st)
    (hc : ∀ τ : ℝ, 0 < τ → ¬ LatticeCorner a b (st.pos + τ • st.vel)) :
    ∀ k, ∃ x, (sys a b).orbit st k = some x := by
  intro k
  induction k with
  | zero => exact ⟨st, rfl⟩
  | succ k ih =>
    obtain ⟨y, hy⟩ := ih
    obtain ⟨hgy, -, -, hfy⟩ := orbit_spec ha hb h k y hy
    rcases step_good ha hb hgy with ⟨st₁, hs, -⟩ | ⟨-, hcor⟩
    · exact ⟨st₁, by rw [PolySystem.orbit_succ, hy]; exact hs⟩
    · exfalso
      have hT := hgy.hitTime_pos ha hb
      have hk0 := time_nonneg (a := a) (b := b) st k
      refine hc (time a b st k + (sys a b).hitTime y) (by linarith)
        (latticeCorner_of_foldPos ha hb ?_)
      have h1 := congrArg State.pos (hfy ((sys a b).hitTime y))
      have h2 : foldPos a b (y.pos + (sys a b).hitTime y • y.vel) =
          foldPos a b (st.pos + (time a b st k + (sys a b).hitTime y) • st.vel) := h1
      rw [← h2, ← PolySystem.hitPoint_eq, foldPos_of_mem_closure ha hb (hcor.mem_closure ha hb)]
      exact hcor

/-! ### Cells of the grid -/

/-- The point `P` lies on no line of the grid `x ∈ a ℤ`, `y ∈ b ℤ`. -/
def OffGrid (a b : ℝ) (P : ℂ) : Prop := (∀ k : ℤ, P.re ≠ a * k) ∧ ∀ l : ℤ, P.im ≠ b * l

/-- The distance, in cells, from the cell of `P` to the rectangle. -/
noncomputable def cellM (a b : ℝ) (P : ℂ) : ℕ := ⌊P.re / a⌋.natAbs + ⌊P.im / b⌋.natAbs

private lemma floor_neg_of_off {u : ℝ} (hu : ∀ k : ℤ, u ≠ k) : ⌊-u⌋ = -⌊u⌋ - 1 := by
  rw [Int.floor_eq_iff]
  have h1 := Int.floor_le u
  have h2 := Int.lt_floor_add_one u
  have h4 : (⌊u⌋ : ℝ) < u := lt_of_le_of_ne h1 fun h => hu ⌊u⌋ h.symm
  push_cast
  constructor <;> linarith

private lemma off_div (ha : 0 < a) {x : ℝ} (hx : ∀ k : ℤ, x ≠ a * k) : ∀ k : ℤ, x / a ≠ k := by
  intro k h
  exact hx k (by rw [div_eq_iff ha.ne'] at h; rw [h]; ring)

private lemma cell_right (ha : 0 < a) {s : ℝ} (hs : 0 < s) (hx : ∀ k : ℤ, a + s ≠ a * k) :
    (∀ k : ℤ, a - s ≠ a * k) ∧ ⌊(a - s) / a⌋.natAbs + 1 = ⌊(a + s) / a⌋.natAbs := by
  constructor
  · intro k h
    exact hx (2 - k) (by push_cast; linarith)
  · have hu := off_div ha hx
    have e : (a - s) / a = ((2 : ℤ) : ℝ) + -((a + s) / a) := by
      push_cast
      field_simp
      ring
    rw [e, Int.floor_intCast_add, floor_neg_of_off hu]
    have h1 : (1 : ℤ) ≤ ⌊(a + s) / a⌋ := by
      rw [Int.le_floor]
      push_cast
      rw [le_div_iff₀ ha]
      linarith
    omega

private lemma cell_left (ha : 0 < a) {s : ℝ} (hs : s < 0) (hx : ∀ k : ℤ, s ≠ a * k) :
    (∀ k : ℤ, -s ≠ a * k) ∧ ⌊-s / a⌋.natAbs + 1 = ⌊s / a⌋.natAbs := by
  constructor
  · intro k h
    exact hx (-k) (by push_cast; linarith)
  · have hu := off_div ha hx
    rw [neg_div, floor_neg_of_off hu]
    have h1 : ⌊s / a⌋ < 0 := by
      rw [Int.floor_lt]
      push_cast
      exact div_neg_of_neg_of_pos hs ha
    omega

private lemma line_re (H w : ℂ) (τ : ℝ) : (H + τ • w).re = H.re + τ * w.re := by simp

private lemma line_im (H w : ℂ) (τ : ℝ) : (H + τ • w).im = H.im + τ * w.im := by simp

/-- After a reflection the straight line is one cell closer to the rectangle. -/
lemma Refl.cellM_succ (ha : 0 < a) (hb : 0 < b) {H w w' : ℂ} (h : Refl a b H w w') {τ : ℝ}
    (hτ : 0 < τ) (hoff : OffGrid a b (H + τ • w)) :
    OffGrid a b (H + τ • w') ∧ cellM a b (H + τ • w') + 1 = cellM a b (H + τ • w) := by
  obtain ⟨o1, o2⟩ := hoff
  rw [line_re] at o1
  rw [line_im] at o2
  rcases h with ⟨hi, hw, rfl⟩ | ⟨hi, hw, rfl⟩ | ⟨hr, hw, rfl⟩ | ⟨hr, hw, rfl⟩
  · rw [hi, zero_add] at o2
    obtain ⟨c1, c2⟩ := cell_left hb (mul_neg_of_pos_of_neg hτ hw) o2
    refine ⟨⟨by rw [line_re, Complex.conj_re]; exact o1,
      by rw [line_im, Complex.conj_im, hi, zero_add, mul_neg]; exact c1⟩, ?_⟩
    simp only [cellM, line_re, line_im, Complex.conj_re, Complex.conj_im, hi, zero_add, mul_neg]
    omega
  · rw [hi] at o2
    obtain ⟨c1, c2⟩ := cell_right hb (mul_pos hτ hw) o2
    refine ⟨⟨by rw [line_re, Complex.conj_re]; exact o1,
      by rw [line_im, Complex.conj_im, hi, mul_neg, ← sub_eq_add_neg]; exact c1⟩, ?_⟩
    simp only [cellM, line_re, line_im, Complex.conj_re, Complex.conj_im, hi, mul_neg,
      ← sub_eq_add_neg]
    omega
  · rw [hr, zero_add] at o1
    obtain ⟨c1, c2⟩ := cell_left ha (mul_neg_of_pos_of_neg hτ hw) o1
    refine ⟨⟨by rw [line_re, Complex.neg_re, Complex.conj_re, hr, zero_add, mul_neg]; exact c1,
      by rw [line_im, Complex.neg_im, Complex.conj_im, neg_neg]; exact o2⟩, ?_⟩
    simp only [cellM, line_re, line_im, Complex.neg_re, Complex.neg_im, Complex.conj_re,
      Complex.conj_im, hr, zero_add, mul_neg, neg_neg]
    omega
  · rw [hr] at o1
    obtain ⟨c1, c2⟩ := cell_right ha (mul_pos hτ hw) o1
    have d1 : ∀ k : ℤ, (H + τ • -conj w).re ≠ a * k := by
      rw [line_re, Complex.neg_re, Complex.conj_re, hr, mul_neg, ← sub_eq_add_neg]
      exact c1
    refine ⟨⟨d1, by rw [line_im, Complex.neg_im, Complex.conj_im, neg_neg]; exact o2⟩, ?_⟩
    simp only [cellM, line_re, line_im, Complex.neg_re, Complex.neg_im, Complex.conj_re,
      Complex.conj_im, hr, mul_neg, neg_neg, ← sub_eq_add_neg]
    omega

lemma cellM_eq_zero (ha : 0 < a) (hb : 0 < b) {P : ℂ} (hoff : OffGrid a b P) :
    cellM a b P = 0 ↔ P ∈ Q a b := by
  have key : ∀ {c x : ℝ}, 0 < c → (∀ k : ℤ, x ≠ c * k) → (⌊x / c⌋.natAbs = 0 ↔ 0 < x ∧ x < c) := by
    intro c x hc hx
    rw [Int.natAbs_eq_zero, Int.floor_eq_zero_iff, mem_Ico, le_div_iff₀ hc, div_lt_iff₀ hc,
      zero_mul, one_mul]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨lt_of_le_of_ne h1 fun h => hx 0 (by rw [← h]; simp), h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨h1.le, h2⟩
  rw [cellM, Nat.add_eq_zero_iff, key ha hoff.1, key hb hoff.2]
  exact mem_Q.symm

private lemma lin_between_pos {x v τ₀ τ t : ℝ} (h0 : 0 < x + τ₀ * v) (h1 : 0 < x + t * v)
    (h : τ₀ ≤ τ) (h' : τ ≤ t) : 0 < x + τ * v := by
  rcases le_total 0 v with hv | hv
  · nlinarith
  · nlinarith

/-- If the straight line of a good state is in the open rectangle at time `t`, it is in the open
rectangle at all earlier positive times. -/
lemma mem_Q_between {st : State Unit} (h : Good a b st) {t : ℝ}
    (hP : st.pos + t • st.vel ∈ Q a b) {τ : ℝ} (hτ0 : 0 < τ) (hτt : τ ≤ t) :
    st.pos + τ • st.vel ∈ Q a b := by
  obtain ⟨u, hu, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 h.2
  have hu0 : (0 : ℝ) < u := hu
  by_cases hτu : τ < u
  · exact hsub ⟨hτ0, hτu⟩
  · have h0 : st.pos + (u / 2) • st.vel ∈ Q a b := hsub ⟨by positivity, by linarith⟩
    obtain ⟨⟨p1, p2⟩, p3, p4⟩ := mem_Q.1 h0
    obtain ⟨⟨q1, q2⟩, q3, q4⟩ := mem_Q.1 hP
    rw [line_re] at p1 p2 q1 q2
    rw [line_im] at p3 p4 q3 q4
    have hle : u / 2 ≤ τ := by linarith [not_lt.1 hτu]
    refine mem_Q.2 ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · rw [line_re]; exact lin_between_pos p1 q1 hle hτt
    · rw [line_re]
      have := lin_between_pos (x := a - st.pos.re) (v := -st.vel.re) (τ₀ := u / 2) (τ := τ)
        (t := t) (by linarith) (by linarith) hle hτt
      linarith
    · rw [line_im]; exact lin_between_pos p3 q3 hle hτt
    · rw [line_im]
      have := lin_between_pos (x := b - st.pos.im) (v := -st.vel.im) (τ₀ := u / 2) (τ := τ)
        (t := t) (by linarith) (by linarith) hle hτt
      linarith

/-- A point of the straight line of a good state that is in the open rectangle comes before the
first hit. -/
lemma lt_hitTime_of_mem (ha : 0 < a) (hb : 0 < b) {st : State Unit} (h : Good a b st) {t : ℝ}
    (hP : st.pos + t • st.vel ∈ Q a b) : t < (sys a b).hitTime st := by
  have hW := sys_wellFormed ha hb
  have hle : t ≤ (sys a b).hitTime st :=
    PolySystem.le_hitTime hW st h.1 fun τ hτ0 hτt => mem_Q_between h hP hτ0 hτt
  exact lt_of_le_of_ne hle fun heq =>
    PolySystem.hitPoint_not_mem hW st h.1 (by rw [PolySystem.hitPoint_eq, ← heq]; exact hP)

/-- A point of the straight line of `st` in the open cell at distance `n` from the rectangle lies
on the `n`-th leg of the orbit. -/
theorem exists_leg (ha : 0 < a) (hb : 0 < b) : ∀ (n : ℕ) (st : State Unit), Good a b st →
    (∀ k, ∃ x, (sys a b).orbit st k = some x) → ∀ t : ℝ, 0 < t →
    OffGrid a b (st.pos + t • st.vel) → cellM a b (st.pos + t • st.vel) = n →
    ∃ x s, (sys a b).orbit st n = some x ∧ 0 < s ∧ s < (sys a b).hitTime x ∧
      t = time a b st n + s := by
  intro n
  induction n with
  | zero =>
    intro st h _ t ht hoff hM
    have hP : st.pos + t • st.vel ∈ Q a b := (cellM_eq_zero ha hb hoff).1 hM
    exact ⟨st, t, rfl, ht, lt_hitTime_of_mem ha hb h hP, by simp⟩
  | succ n ih =>
    intro st h hall t ht hoff hM
    have hP : st.pos + t • st.vel ∉ Q a b := fun hQ => by
      have := (cellM_eq_zero ha hb hoff).2 hQ
      omega
    have hTle : (sys a b).hitTime st ≤ t := PolySystem.hitTime_le st ht hP
    rcases step_good ha hb h with ⟨st₁, hs, hg₁, hpos, -, hrefl⟩ | ⟨hs, -⟩
    · have hHP : ∀ τ : ℝ, (sys a b).hitPoint st + (τ - (sys a b).hitTime st) • st.vel =
          st.pos + τ • st.vel := fun τ => by
        rw [PolySystem.hitPoint_eq, add_assoc, ← add_smul, add_sub_cancel]
      have hTlt : (sys a b).hitTime st < t := by
        refine lt_of_le_of_ne hTle fun heq => ?_
        have hH : (sys a b).hitPoint st = st.pos + t • st.vel := by
          rw [PolySystem.hitPoint_eq, heq]
        rw [← hH] at hoff
        rcases hrefl with ⟨hi, -⟩ | ⟨hi, -⟩ | ⟨hr, -⟩ | ⟨hr, -⟩
        · exact hoff.2 0 (by rw [hi]; simp)
        · exact hoff.2 1 (by rw [hi]; simp)
        · exact hoff.1 0 (by rw [hr]; simp)
        · exact hoff.1 1 (by rw [hr]; simp)
      obtain ⟨hoff', hM'⟩ := hrefl.cellM_succ ha hb (sub_pos.2 hTlt) (by rw [hHP]; exact hoff)
      rw [hHP] at hM'
      have hall' : ∀ k, ∃ x, (sys a b).orbit st₁ k = some x := fun k => by
        obtain ⟨x, hx⟩ := hall (k + 1)
        rw [PolySystem.orbit_succ', hs] at hx
        exact ⟨x, hx⟩
      obtain ⟨x, s, hx, hs0, hsT, hts⟩ := ih st₁ hg₁ hall' (t - (sys a b).hitTime st)
        (sub_pos.2 hTlt) (by rw [hpos]; exact hoff') (by rw [hpos]; omega)
      refine ⟨x, s, by rw [PolySystem.orbit_succ', hs]; exact hx, hs0, hsT, ?_⟩
      rw [time_succ' hs]
      linarith
    · obtain ⟨x, hx⟩ := hall 1
      rw [PolySystem.orbit_one, hs] at hx
      cases hx

end Rect

end RationalBilliards
