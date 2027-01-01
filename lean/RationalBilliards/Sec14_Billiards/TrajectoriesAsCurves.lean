/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec15_LShape.CyclicCovers

/-!
# Trajectories of a piecewise flow as curves

A trajectory of a `PolySystem` is given in this project by its boundary states (`orbit`).  To
compare two polygonal presentations of the same flow it is easier to look at a curve
`c : ℝ → State ι` and to check it near each time: `IsCurve S c` says that `c` runs straight inside
a piece or crosses the open part of a side by the rule of `S`.

* `IsCurve.orbit_eq`: a curve gives the orbit of its starting point;
* `IsCurve.isPeriodic`, `IsCurve.isLeast`: if the curve is periodic, so is the starting point, and
  its primitive length is the least period of the curve;
* `exists_curve`: a periodic state is the starting point of a periodic curve.
-/

open Set Filter Topology

namespace RationalBilliards

lemma State.fwd_fwd {ι : Type*} (st : State ι) (a b : ℝ) : (st.fwd a).fwd b = st.fwd (a + b) := by
  simp only [State.fwd, add_smul, add_assoc]

lemma State.fwd_zero {ι : Type*} (st : State ι) : st.fwd 0 = st := by
  simp [State.fwd]

lemma State.eq_fwd_of {ι : Type*} {x y : State ι} {a b : ℝ} (h : x.fwd a = y.fwd b) :
    x = y.fwd (b - a) := by
  have := congrArg (fun z => State.fwd z (-a)) h
  simp only [State.fwd_fwd, add_neg_cancel, State.fwd_zero] at this
  rw [this, sub_eq_add_neg]

namespace PolySystem

variable {ι : Type*} {S : PolySystem ι}

/-- the position is in the piece and not marked -/
def Pt (S : PolySystem ι) (st : State ι) : Prop :=
  st.pos ∈ S.piece st.piece ∧ st.pos ∉ S.marked st.piece

/-- the state after crossing the side `e` at the state `b` -/
noncomputable def crossed (S : PolySystem ι) (b : State ι) (e : ℂ × ℂ) : State ι :=
  ⟨S.next b.piece e, S.lin b.piece e b.pos + S.shift b.piece e, S.lin b.piece e b.vel⟩

/-- the curve runs straight inside a piece near the time `t` -/
def Straight (S : PolySystem ι) (c : ℝ → State ι) (t : ℝ) : Prop :=
  ∃ ε > 0, ∀ s, |s| < ε → c (t + s) = (c t).fwd s ∧ S.Pt (c (t + s))

/-- the curve crosses the open part of a side at the time `t` -/
def Turns (S : PolySystem ι) (c : ℝ → State ι) (t : ℝ) : Prop :=
  ∃ ε > 0, ∃ (b : State ι) (e : ℂ × ℂ), e ∈ S.sides b.piece ∧ b.pos ∈ openSegment ℝ e.1 e.2 ∧
    c t = S.crossed b e ∧ (∀ s, 0 < s → s < ε → c (t - s) = b.fwd (-s) ∧ S.Pt (c (t - s))) ∧
    ∀ s, 0 < s → s < ε → c (t + s) = (c t).fwd s ∧ S.Pt (c (t + s))

/-- (D) **a curve of the flow**, of unit speed, for the times `t ≥ 0` -/
structure IsCurve (S : PolySystem ι) (c : ℝ → State ι) : Prop where
  vel : ∀ t, 0 ≤ t → ‖(c t).vel‖ = 1
  start : ∃ ε > 0, ∀ s, 0 < s → s < ε → c s = (c 0).fwd s ∧ S.Pt (c s)
  loc : ∀ t, 0 < t → S.Straight c t ∨ S.Turns c t

namespace IsCurve

variable {c c' : ℝ → State ι}

lemma vel_ne (h : S.IsCurve c) {t : ℝ} (ht : 0 ≤ t) : (c t).vel ≠ 0 := by
  intro h0
  have := h.vel t ht
  rw [h0, norm_zero] at this
  exact zero_ne_one this

lemma after (h : S.IsCurve c) {t : ℝ} (ht : 0 ≤ t) :
    ∃ ε > 0, ∀ s, 0 < s → s < ε → c (t + s) = (c t).fwd s ∧ S.Pt (c (t + s)) := by
  rcases ht.eq_or_lt with rfl | ht
  · simpa using h.start
  · rcases h.loc t ht with ⟨ε, h0, h1⟩ | ⟨ε, h0, b, e, -, -, -, -, h1⟩
    · exact ⟨ε, h0, fun s hs hs' => h1 s (by rwa [abs_of_pos hs])⟩
    · exact ⟨ε, h0, h1⟩

lemma shift (h : S.IsCurve c) {t₀ : ℝ} (ht₀ : 0 ≤ t₀) : S.IsCurve fun t => c (t₀ + t) where
  vel t ht := h.vel _ (by linarith)
  start := by simpa using h.after ht₀
  loc t ht := by
    rcases h.loc (t₀ + t) (by linarith) with ⟨ε, h0, h1⟩ | ⟨ε, h0, b, e, h2, h3, h4, h5, h6⟩
    · exact Or.inl ⟨ε, h0, fun s hs => by simpa only [add_assoc] using h1 s hs⟩
    · exact Or.inr ⟨ε, h0, b, e, h2, h3, h4,
        fun s hs hs' => by simpa only [add_sub_assoc] using h5 s hs hs',
        fun s hs hs' => by simpa only [add_assoc] using h6 s hs hs'⟩

lemma before (h : S.IsCurve c) {t : ℝ} (ht : 0 < t) :
    ∃ ε > 0, ∃ d : State ι, ∀ s, 0 < s → s < ε → c (t - s) = d.fwd (-s) ∧ S.Pt (c (t - s)) := by
  rcases h.loc t ht with ⟨ε, h0, h1⟩ | ⟨ε, h0, b, e, -, -, -, h1, -⟩
  · exact ⟨ε, h0, c t, fun s hs hs' => h1 (-s) (by rwa [abs_neg, abs_of_pos hs])⟩
  · exact ⟨ε, h0, b, h1⟩

/-- if the curve is straight just before `t` and turns at `t`, the state on the side is the
continuation -/
lemma turns_eq {t : ℝ} {d : State ι} {ε : ℝ} (hε : 0 < ε)
    (hd : ∀ s, 0 < s → s < ε → c (t - s) = d.fwd (-s)) (ht : S.Turns c t) :
    ∃ e ∈ S.sides d.piece, d.pos ∈ openSegment ℝ e.1 e.2 ∧ c t = S.crossed d e := by
  obtain ⟨ε', h0, b, e, h2, h3, h4, h5, -⟩ := ht
  have hm := lt_min hε h0
  have h6 : b = d := by
    have e1 := (h5 (min ε ε' / 2) (by linarith) (by linarith [min_le_right ε ε'])).1
    rw [hd (min ε ε' / 2) (by linarith) (by linarith [min_le_left ε ε'])] at e1
    have := State.eq_fwd_of e1.symm
    rwa [sub_self, State.fwd_zero] at this
  subst h6
  exact ⟨e, h2, h3, h4⟩

lemma straight_eq {t : ℝ} {d : State ι} {ε : ℝ} (hε : 0 < ε)
    (hd : ∀ s, 0 < s → s < ε → c (t - s) = d.fwd (-s)) (ht : S.Straight c t) : c t = d := by
  obtain ⟨ε', h0, h1⟩ := ht
  have hm := lt_min hε h0
  have e1 := (h1 (-(min ε ε' / 2)) (by
    rw [abs_neg, abs_of_pos (by linarith)]; linarith [min_le_right ε ε'])).1
  rw [← sub_eq_add_neg, hd (min ε ε' / 2) (by linarith) (by linarith [min_le_left ε ε'])] at e1
  have := State.eq_fwd_of e1.symm
  rwa [sub_self, State.fwd_zero] at this

/-- **one leg of a curve** -/
theorem leg (hW : S.WellFormed) (h : S.IsCurve c) {t : ℝ} (ht : 0 ≤ t) :
    0 < S.hitTime (c t) ∧
      (∀ s, 0 < s → s < S.hitTime (c t) → c (t + s) = (c t).fwd s ∧ S.Pt (c (t + s))) ∧
      S.Turns c (t + S.hitTime (c t)) ∧ S.step (c t) = some (c (t + S.hitTime (c t))) := by
  have hv := h.vel_ne ht
  obtain ⟨ε, h0, h1⟩ := h.after ht
  have hH : 0 < S.hitTime (c t) := lt_of_lt_of_le (half_pos h0) (le_hitTime hW _ hv
    fun s hs hs' => by
      have h2 := h1 s hs (by linarith)
      rw [h2.1] at h2
      exact h2.2.1)
  -- the first bad time
  have key : ∀ s, 0 < s → s < S.hitTime (c t) → c (t + s) = (c t).fwd s ∧ S.Pt (c (t + s)) := by
    by_contra hcon
    push Not at hcon
    obtain ⟨s₁, h2, h3, h4⟩ := hcon
    let Bad : Set ℝ := {s | 0 < s ∧ s < S.hitTime (c t) ∧
      ¬ (c (t + s) = (c t).fwd s ∧ S.Pt (c (t + s)))}
    have hne : Bad.Nonempty := ⟨s₁, h2, h3, fun h => h4 h.1 h.2⟩
    have hbd : BddBelow Bad := ⟨0, fun s hs => hs.1.le⟩
    have hs0 : ε ≤ sInf Bad := le_csInf hne fun s hs => by
      by_contra hlt
      exact hs.2.2 (h1 s hs.1 (not_le.1 hlt))
    have hs0' : 0 < sInf Bad := lt_of_lt_of_le h0 hs0
    have hs1 : sInf Bad < S.hitTime (c t) := lt_of_le_of_lt (csInf_le hbd
      ⟨h2, h3, fun h => h4 h.1 h.2⟩) h3
    have hgood : ∀ r, 0 < r → r < sInf Bad → c (t + r) = (c t).fwd r ∧ S.Pt (c (t + r)) :=
      fun r hr hr' => by
        by_contra hb
        exact not_le.2 hr' (csInf_le hbd ⟨hr, hr'.trans hs1, hb⟩)
    have hd : ∀ s, 0 < s → s < sInf Bad → c (t + sInf Bad - s) = ((c t).fwd (sInf Bad)).fwd (-s) :=
      fun s hs hs' => by
        rw [add_sub_assoc, (hgood _ (by linarith) (by linarith)).1, State.fwd_fwd, sub_eq_add_neg]
    rcases h.loc (t + sInf Bad) (by linarith) with hst | htu
    · have h5 := straight_eq hs0' hd hst
      obtain ⟨ε', h6, h7⟩ := hst
      obtain ⟨s, hs, hs'⟩ := exists_lt_of_csInf_lt hne (show sInf Bad < sInf Bad + ε' by linarith)
      have h8 := csInf_le hbd hs
      have h9 := h7 (s - sInf Bad) (by rw [abs_of_nonneg (by linarith)]; linarith)
      rw [h5, State.fwd_fwd, add_assoc, add_sub_cancel] at h9
      exact hs.2.2 h9
    · obtain ⟨e, h5, h6, -⟩ := turns_eq hs0' hd htu
      exact not_mem_piece_of_mem_segment hW h5 (openSegment_subset_segment ℝ _ _ h6)
        (mem_piece_of_lt_hitTime (c t) hs0' hs1)
  have hd : ∀ s, 0 < s → s < S.hitTime (c t) →
      c (t + S.hitTime (c t) - s) = ((c t).fwd (S.hitTime (c t))).fwd (-s) := fun s hs hs' => by
    rw [add_sub_assoc, (key _ (by linarith) (by linarith)).1, State.fwd_fwd, sub_eq_add_neg]
  have hturn : S.Turns c (t + S.hitTime (c t)) := by
    rcases h.loc (t + S.hitTime (c t)) (by linarith) with hst | htu
    · have h5 := straight_eq hH hd hst
      obtain ⟨ε', h6, h7⟩ := hst
      have h8 := (h7 0 (by simpa using h6)).2.1
      rw [add_zero, h5] at h8
      exact absurd h8 (hitPoint_not_mem hW (c t) hv)
    · exact htu
  refine ⟨hH, key, hturn, ?_⟩
  obtain ⟨e, h5, h6, h7⟩ := turns_eq hH hd hturn
  have hav : S.AvoidsMarked (c t) := fun m hm s hs heq => by
    rcases hs.2.eq_or_lt with h8 | h8
    · refine hitPoint_not_mem hW (c t) hv (hW.marked_subset _ ?_)
      rw [hitPoint_eq, ← h8, heq]
      exact hm
    · have h9 := key s hs.1 h8
      rw [h9.1] at h9
      exact h9.2.2 (by show (c t).pos + s • (c t).vel ∈ _; rw [heq]; exact hm)
  rw [PolySystem.step_eq hW (c t) hav h5 h6, h7]
  rfl

/-- no crossing inside a leg -/
lemma not_turns (hW : S.WellFormed) (h : S.IsCurve c) {t s : ℝ} (ht : 0 ≤ t) (hs : 0 < s)
    (hs' : s < S.hitTime (c t)) : ¬ S.Turns c (t + s) := fun htu => by
  obtain ⟨-, h1, -⟩ := h.leg hW ht
  obtain ⟨e, h5, h6, -⟩ := turns_eq (d := (c t).fwd s) hs (fun r hr hr' => by
    rw [add_sub_assoc, (h1 _ (by linarith) (by linarith)).1, State.fwd_fwd, sub_eq_add_neg]) htu
  exact not_mem_piece_of_mem_segment hW h5 (openSegment_subset_segment ℝ _ _ h6)
    (mem_piece_of_lt_hitTime (c t) hs hs')

end IsCurve

/-- (D) the crossing times of a curve, after `0` -/
noncomputable def times (S : PolySystem ι) (c : ℝ → State ι) : ℕ → ℝ
  | 0 => 0
  | n + 1 => times S c n + S.hitTime (c (times S c n))

namespace IsCurve

variable {c c' : ℝ → State ι}

lemma times_nonneg (hW : S.WellFormed) (h : S.IsCurve c) : ∀ n, 0 ≤ S.times c n
  | 0 => le_rfl
  | n + 1 => add_nonneg (times_nonneg hW h n) (h.leg hW (times_nonneg hW h n)).1.le

lemma times_strictMono (hW : S.WellFormed) (h : S.IsCurve c) : StrictMono (S.times c) :=
  strictMono_nat_of_lt_succ fun n => lt_add_of_pos_right _ (h.leg hW (h.times_nonneg hW n)).1

theorem orbit_eq (hW : S.WellFormed) (h : S.IsCurve c) (n : ℕ) :
    S.orbit (c 0) n = some (c (S.times c n)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show (S.orbit (c 0) n).bind S.step = _
    rw [ih]
    exact (h.leg hW (h.times_nonneg hW n)).2.2.2

lemma turns_times (hW : S.WellFormed) (h : S.IsCurve c) (n : ℕ) :
    S.Turns c (S.times c (n + 1)) := (h.leg hW (h.times_nonneg hW n)).2.2.1

lemma times_unbounded (hW : S.WellFormed) (h : S.IsCurve c) (L : ℝ) : ∃ n, L < S.times c n := by
  by_contra hcon
  push Not at hcon
  have hbd : BddAbove (range (S.times c)) := ⟨L, by rintro _ ⟨n, rfl⟩; exact hcon n⟩
  set T := sSup (range (S.times c)) with hT
  have h1 : ∀ n, S.times c n < T := fun n =>
    lt_of_lt_of_le (h.times_strictMono hW n.lt_succ_self) (le_csSup hbd ⟨n + 1, rfl⟩)
  have h0 : 0 < T := h1 0
  obtain ⟨ε, h2, d, h3⟩ := h.before h0
  obtain ⟨_, ⟨n, rfl⟩, h4⟩ := exists_lt_of_lt_csSup (range_nonempty _)
    (show T - ε < T by linarith)
  have h5 : S.times c n < S.times c (n + 1) := h.times_strictMono hW n.lt_succ_self
  set δ := T - S.times c (n + 1) with hδ
  have h6 : 0 < δ := sub_pos.2 (h1 _)
  have h7 : S.times c (n + 1) = T - δ := by rw [hδ]; ring
  have h8 := h3 δ h6 (by linarith)
  obtain ⟨e, h9, h10, -⟩ := turns_eq (c := c) (t := S.times c (n + 1)) (d := d.fwd (-δ))
    (ε := ε - δ) (by linarith) (fun s hs hs' => by
      rw [h7, sub_sub, (h3 (δ + s) (by linarith) (by linarith)).1, State.fwd_fwd]
      congr 1; ring) (h.turns_times hW n)
  rw [h8.1] at h8
  exact not_mem_piece_of_mem_segment hW h9 (openSegment_subset_segment ℝ _ _ h10) h8.2.1

/-- the leg that contains a given time -/
lemma exists_index (hW : S.WellFormed) (h : S.IsCurve c) {t : ℝ} (ht : 0 ≤ t) :
    ∃ n, S.times c n ≤ t ∧ t < S.times c (n + 1) := by
  classical
  have h1 := h.times_unbounded hW t
  refine ⟨Nat.find h1 - 1, ?_, ?_⟩
  · have h2 : Nat.find h1 ≠ 0 := fun h0 => by
      have := Nat.find_spec h1
      rw [h0] at this
      exact absurd this (not_lt.2 ht)
    exact not_lt.1 (Nat.find_min h1 (Nat.sub_lt (Nat.pos_of_ne_zero h2) one_pos))
  · have h2 : Nat.find h1 ≠ 0 := fun h0 => by
      have := Nat.find_spec h1
      rw [h0] at this
      exact absurd this (not_lt.2 ht)
    rw [Nat.sub_add_cancel (Nat.pos_of_ne_zero h2)]
    exact Nat.find_spec h1

lemma eq_fwd (hW : S.WellFormed) (h : S.IsCurve c) {t : ℝ} {n : ℕ} (h1 : S.times c n ≤ t)
    (h2 : t < S.times c (n + 1)) : c t = (c (S.times c n)).fwd (t - S.times c n) := by
  rcases h1.eq_or_lt with h3 | h3
  · rw [← h3, sub_self, State.fwd_zero]
  · have := ((h.leg hW (h.times_nonneg hW n)).2.1 (t - S.times c n) (by linarith)
      (by have : S.times c (n + 1) = S.times c n + S.hitTime (c (S.times c n)) := rfl
          linarith)).1
    rwa [add_sub_cancel] at this

/-- **uniqueness**: a curve is determined by its starting point -/
theorem unique (hW : S.WellFormed) (h : S.IsCurve c) (h' : S.IsCurve c') (h0 : c 0 = c' 0) {t : ℝ}
    (ht : 0 ≤ t) : c t = c' t := by
  have h1 : ∀ n, S.times c n = S.times c' n ∧ c (S.times c n) = c' (S.times c' n) := fun n => by
    have h2 : c (S.times c n) = c' (S.times c' n) := by
      have := h.orbit_eq hW n
      rw [h0, h'.orbit_eq hW n] at this
      exact (Option.some.inj this).symm
    refine ⟨?_, h2⟩
    clear h2
    induction n with
    | zero => rfl
    | succ n ih =>
      have h2 : c (S.times c n) = c' (S.times c' n) := by
        have := h.orbit_eq hW n
        rw [h0, h'.orbit_eq hW n] at this
        exact (Option.some.inj this).symm
      show S.times c n + _ = S.times c' n + _
      rw [h2, ih]
  obtain ⟨n, h2, h3⟩ := h.exists_index hW ht
  rw [h.eq_fwd hW h2 h3, h'.eq_fwd hW (by rwa [← (h1 n).1]) (by rwa [← (h1 (n + 1)).1]),
    (h1 n).2, (h1 n).1]

lemma eq_add (hW : S.WellFormed) (h : S.IsCurve c) {t t' : ℝ} (ht : 0 ≤ t) (ht' : 0 ≤ t')
    (h0 : c t = c t') {s : ℝ} (hs : 0 ≤ s) : c (t + s) = c (t' + s) :=
  (h.shift ht).unique hW (h.shift ht') (by simpa using h0) hs

/-- (D) `L` is a period of the curve -/
def _root_.RationalBilliards.PolySystem.IsPer (c : ℝ → State ι) (L : ℝ) : Prop :=
  0 < L ∧ ∀ t, 0 ≤ t → c (t + L) = c t

lemma _root_.RationalBilliards.PolySystem.IsPer.nat {L : ℝ} (hL : IsPer c L) (q : ℕ) {t : ℝ}
    (ht : 0 ≤ t) : c (t + q * L) = c t := by
  induction q with
  | zero => simp
  | succ q ih =>
    have h1 := hL.1
    push_cast
    rw [add_mul, one_mul, ← add_assoc, hL.2 _ (by positivity), ih]

/-- a period of the curve is a sum of legs -/
theorem exists_isPeriodicWith (hW : S.WellFormed) (h : S.IsCurve c) {L : ℝ} (hL : IsPer c L) :
    ∃ n, S.IsPeriodicWith (c 0) n ∧ S.times c (n + 1) = S.times c 1 + L := by
  have h1 : 0 < S.times c 1 := h.times_strictMono hW one_pos
  have hL0 := hL.1
  have h2 : S.Turns c (S.times c 1 + L) := by
    obtain ⟨ε, h3, b, e, h4, h5, h6, h7, h8⟩ := h.turns_times hW 0
    rw [zero_add] at h6 h7 h8
    refine ⟨min ε (S.times c 1), lt_min h3 h1, b, e, h4, h5, by rw [hL.2 _ h1.le, h6],
      fun s hs hs' => ?_, fun s hs hs' => ?_⟩
    · have e1 : c (S.times c 1 + L - s) = c (S.times c 1 - s) := by
        rw [← hL.2 (S.times c 1 - s) (by linarith [min_le_right ε (S.times c 1)])]
        congr 1; ring
      rw [e1]
      exact h7 s hs (hs'.trans_le (min_le_left _ _))
    · have e1 : c (S.times c 1 + L + s) = c (S.times c 1 + s) := by
        rw [← hL.2 (S.times c 1 + s) (by linarith)]
        congr 1; ring
      rw [e1, hL.2 _ h1.le]
      exact h8 s hs (hs'.trans_le (min_le_left _ _))
  obtain ⟨n, h3, h4⟩ := h.exists_index hW (show 0 ≤ S.times c 1 + L by linarith)
  have h5 : S.times c n = S.times c 1 + L := by
    by_contra hne
    have h6 := lt_of_le_of_ne h3 hne
    refine h.not_turns hW (h.times_nonneg hW n) (s := S.times c 1 + L - S.times c n)
      (by linarith) ?_ (by rwa [add_sub_cancel])
    have : S.times c (n + 1) = S.times c n + S.hitTime (c (S.times c n)) := rfl
    linarith
  have h6 : 1 < n := (h.times_strictMono hW).lt_iff_lt.1 (by rw [h5]; linarith)
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  refine ⟨m, ⟨by omega, ?_, ?_⟩, h5⟩
  · rw [h.orbit_eq hW]; rfl
  · rw [h.orbit_eq hW, h.orbit_eq hW, h5, hL.2 _ h1.le]

theorem isPeriodic (hW : S.WellFormed) (h : S.IsCurve c) {L : ℝ} (hL : IsPer c L) :
    S.IsPeriodic (c 0) :=
  let ⟨n, hn, _⟩ := h.exists_isPeriodicWith hW hL; ⟨n, hn⟩

lemma primLength_eq (hW : S.WellFormed) (h : S.IsCurve c) :
    S.primLength (c 0) = S.times c (S.period (c 0) + 1) - S.times c 1 := by
  rw [primLength_eq_range]
  generalize S.period (c 0) = p
  induction p with
  | zero => simp
  | succ p ih =>
    rw [Finset.sum_range_succ, ih, h.orbit_eq hW, add_comm 1 p]
    show _ + S.hitTime (c (S.times c (p + 1))) * ‖(c (S.times c (p + 1))).vel‖ = _
    rw [h.vel _ (h.times_nonneg hW _), mul_one]
    have : S.times c (p + 1 + 1) = S.times c (p + 1) + S.hitTime (c (S.times c (p + 1))) := rfl
    rw [this]; ring

/-- **the primitive length is the least period of the curve** -/
theorem isLeast (hW : S.WellFormed) (h : S.IsCurve c) {L : ℝ} (hL : IsPer c L) :
    IsLeast {L | IsPer c L} (S.primLength (c 0)) := by
  have hper := isPeriodicWith_period (h.isPeriodic hW hL)
  have hmono := h.times_strictMono hW
  rw [h.primLength_eq hW]
  have h1 : 0 < S.times c 1 := hmono one_pos
  have hpos : 0 < S.times c (S.period (c 0) + 1) - S.times c 1 :=
    sub_pos.2 (hmono (by have := hper.1; omega))
  refine ⟨⟨hpos, fun t ht => ?_⟩, fun L' hL' => ?_⟩
  · have h2 : c (S.times c (S.period (c 0) + 1)) = c (S.times c 1) := by
      have := hper.2.2
      rw [h.orbit_eq hW, h.orbit_eq hW] at this
      exact Option.some.inj this
    obtain ⟨q, hq⟩ := exists_nat_gt (S.times c 1 / L)
    have h3 : S.times c 1 < q * L := (div_lt_iff₀ hL.1).1 hq
    rw [← hL.nat q ht, ← hL.nat q (add_nonneg ht hpos.le)]
    have h4 := h.eq_add hW (h.times_nonneg hW _) h1.le h2
      (s := t + q * L - S.times c 1) (by linarith)
    rw [add_sub_cancel] at h4
    rw [← h4]
    congr 1; ring
  · obtain ⟨n, h2, h3⟩ := h.exists_isPeriodicWith hW hL'
    have h4 : S.period (c 0) ≤ n := by
      classical
      have h5 : S.IsPeriodic (c 0) := ⟨n, h2⟩
      have h6 : S.period (c 0) = Nat.find h5 := by
        unfold PolySystem.period; simp only [h5, ↓reduceDIte]
      rw [h6]; exact Nat.find_min' h5 h2
    have := hmono.monotone (Nat.add_le_add_right h4 1)
    linarith

/-- a later interior point of a periodic curve lies on the same trajectory -/
theorem sameTrajectory (hW : S.WellFormed) (h : S.IsCurve c) {L : ℝ} (hL : IsPer c L) {t : ℝ}
    (ht : 0 ≤ t) (hp : S.Straight c (t + L)) : S.SameTrajectory (c 0) (c t) := by
  obtain ⟨q, hq⟩ := exists_nat_gt (S.times c 1 / L)
  have h3 : S.times c 1 < q * L := (div_lt_iff₀ hL.1).1 hq
  have hL0 := hL.1
  have h4 : ¬ S.Turns c (t + q * L) := fun htu => by
    have h1 := h.times_strictMono hW one_pos
    have h1' : 0 < S.times c 1 := h1
    have hq1 : L ≤ q * L := by
      have h2 : (1 : ℝ) ≤ q := by
        exact_mod_cast Nat.pos_of_ne_zero (by rintro rfl; simp at h3; linarith)
      nlinarith
    obtain ⟨ε, h5, b, e, h6, h7, h8, h9, -⟩ := htu
    obtain ⟨ε', h10, h11⟩ := hp
    have hm : 0 < min ε (min ε' L) := lt_min h5 (lt_min h10 hL0)
    have hm1 := min_le_left ε (min ε' L)
    have hm2 := (min_le_right ε (min ε' L)).trans (min_le_left _ _)
    have hm3 := (min_le_right ε (min ε' L)).trans (min_le_right _ _)
    set r := min ε (min ε' L) / 2
    have h12 := (h9 r (by simp only [r]; linarith) (by simp only [r]; linarith)).1
    have h13 := h11 (-r) (by
      rw [abs_neg, abs_of_pos (by simp only [r]; linarith)]; simp only [r]; linarith)
    have h14 : c (t + q * L - r) = c (t + L + -r) := by
      have e1 := hL.nat (c := c) q (t := t + L + -r) (by simp only [r]; linarith)
      have e2 := hL.2 (t + q * L - r) (by simp only [r]; linarith)
      rw [← e2, ← e1]
      congr 1; ring
    rw [h14, h13.1] at h12
    have h15 := State.eq_fwd_of h12
    rw [sub_self, State.fwd_zero] at h15
    have h16 := (h11 0 (by simpa using h10)).2.1
    rw [add_zero, h15] at h16
    exact not_mem_piece_of_mem_segment hW h6 (openSegment_subset_segment ℝ _ _ h7) h16
  obtain ⟨n, h5, h6⟩ := h.exists_index hW (show 0 ≤ t + q * L by positivity)
  have h7 : 1 ≤ n := by
    by_contra h8
    obtain rfl : n = 0 := by omega
    rw [zero_add] at h6
    linarith
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have h8 : S.times c (m + 1) < t + q * L := lt_of_le_of_ne h5 fun h9 =>
    h4 (h9 ▸ h.turns_times hW m)
  have h9 : S.times c (m + 1 + 1) =
      S.times c (m + 1) + S.hitTime (c (S.times c (m + 1))) := rfl
  have h10 := h.eq_fwd hW h5 h6
  rw [hL.nat q ht] at h10
  refine ⟨m + 1, h7, c (S.times c (m + 1)), h.orbit_eq hW _, ?_, ?_, _, sub_pos.2 h8,
    by linarith, ?_⟩ <;> rw [h10] <;> rfl

/-- a state on the trajectory is a point of the curve -/
theorem of_sameTrajectory (hW : S.WellFormed) (h : S.IsCurve c) {b : State ι}
    (hb : S.SameTrajectory (c 0) b) : ∃ t, 0 < t ∧ b = c t := by
  obtain ⟨k, hk, a, h1, h2, h3, s, h4, h5, h6⟩ := hb
  rw [h.orbit_eq hW] at h1
  obtain rfl := Option.some.inj h1
  have h0 := h.times_nonneg hW k
  refine ⟨S.times c k + s, by linarith, ?_⟩
  rw [((h.leg hW h0).2.1 s h4 h5).1]
  exact State.ext h2 h6 h3

end IsCurve

/-! ### The curve of a periodic state -/

/-- (D) what is needed of the flow at a side: the crossing is injective, the state after it lies on
the boundary, and it points into the piece -/
structure Regular (S : PolySystem ι) : Prop where
  inj : ∀ (b b' : State ι) (e e' : ℂ × ℂ), e ∈ S.sides b.piece → e' ∈ S.sides b'.piece →
    b.pos ∈ openSegment ℝ e.1 e.2 → b'.pos ∈ openSegment ℝ e'.1 e'.2 →
    S.crossed b e = S.crossed b' e' → b = b'
  out : ∀ (b : State ι) (e : ℂ × ℂ), e ∈ S.sides b.piece → b.pos ∈ openSegment ℝ e.1 e.2 →
    (S.crossed b e).pos ∉ S.piece (S.crossed b e).piece
  into : ∀ (a : State ι) (e : ℂ × ℂ), e ∈ S.sides a.piece → 0 < S.hitTime a → a.vel ≠ 0 →
    S.hitPoint a ∈ openSegment ℝ e.1 e.2 →
    0 < S.hitTime (S.crossed (a.fwd (S.hitTime a)) e)

section Exists

variable {st : State ι} {a : ℕ → State ι} {T : ℕ → ℝ}

/-- **a periodic state is the starting point of a periodic curve** -/
theorem exists_curve (hW : S.WellFormed) (hR : S.Regular) {st : State ι}
    (hst : st ∈ S.periodicStates) : ∃ c, S.IsCurve c ∧ c 0 = st ∧ ∃ L, IsPer c L := by
  classical
  obtain ⟨hp, hm, hv, p, hp0, hs, hper⟩ := hst
  have hv0 : st.vel ≠ 0 := fun h => by rw [h, norm_zero] at hv; exact zero_ne_one hv
  have hsome : ∀ n, (S.orbit st n).isSome := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      rcases n with _ | n
      · rfl
      rcases lt_or_ge n p with h | h
      · -- before the period
        by_contra hcon
        rw [Option.not_isSome_iff_eq_none] at hcon
        have h1 : ∀ k, S.orbit st (n + 1 + k) = none := fun k => by
          induction k with
          | zero => exact hcon
          | succ k ihk => show (S.orbit st (n + 1 + k)).bind S.step = none; rw [ihk]; rfl
        have h2 := h1 (p - n)
        rw [show n + 1 + (p - n) = p + 1 by omega, hper] at h2
        rw [h2] at hs
        exact absurd hs (by simp)
      · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h
        have h1 : S.orbit st (p + j + 1) = S.orbit st (1 + j) := by
          rw [show p + j + 1 = p + 1 + j by ring, orbit_add S st (p + 1) j, orbit_add S st 1 j,
              hper]
        rw [h1]
        exact ih _ (by omega)
  let a : ℕ → State ι := fun n => (S.orbit st n).get (hsome n)
  have ha : ∀ n, S.orbit st n = some (a n) := fun n => (Option.some_get _).symm
  have ha0 : a 0 = st := rfl
  have hstep : ∀ n, S.step (a n) = some (a (n + 1)) := fun n => by
    have h1 : S.orbit st (n + 1) = (S.orbit st n).bind S.step := rfl
    rw [ha, ha] at h1
    exact h1.symm
  have hvel : ∀ n, ‖(a n).vel‖ = 1 := fun n => by
    induction n with
    | zero => exact hv
    | succ n ih =>
      have hreg := regularHit_of_step_eq_some (hstep n)
      obtain ⟨hav, e, he, hh⟩ := hreg
      have h1 := PolySystem.step_eq hW (a n) hav he hh
      rw [hstep n] at h1
      rw [Option.some.inj h1]
      show ‖S.lin _ _ _‖ = 1
      rw [LinearIsometryEquiv.norm_map, ih]
  have hvn : ∀ n, (a n).vel ≠ 0 := fun n h => by
    have := hvel n
    rw [h, norm_zero] at this
    exact zero_ne_one this
  have hcr : ∀ n, S.AvoidsMarked (a n) ∧ ∃ e ∈ S.sides (a n).piece,
      S.hitPoint (a n) ∈ openSegment ℝ e.1 e.2 ∧
        a (n + 1) = S.crossed ((a n).fwd (S.hitTime (a n))) e := fun n => by
    obtain ⟨hav, e, he, hh⟩ := regularHit_of_step_eq_some (hstep n)
    refine ⟨hav, e, he, hh, ?_⟩
    have h1 := PolySystem.step_eq hW (a n) hav he hh
    rw [hstep n] at h1
    exact Option.some.inj h1
  have hH : ∀ n, 0 < S.hitTime (a n) := fun n => by
    induction n with
    | zero => exact hitTime_pos_of_mem hW st hv0 hp
    | succ n ih =>
      obtain ⟨-, e, he, hh, h1⟩ := hcr n
      rw [h1]
      exact hR.into (a n) e he ih (hvn n) hh
  let T : ℕ → ℝ := fun n => ∑ k ∈ Finset.range n, S.hitTime (a k)
  have hT0 : T 0 = 0 := Finset.sum_range_zero _
  have hTs : ∀ n, T (n + 1) = T n + S.hitTime (a n) := fun n => Finset.sum_range_succ _ _
  have hTm : StrictMono T := strictMono_nat_of_lt_succ fun n => by
    rw [hTs]; linarith [hH n]
  have hap : ∀ n, a (n + 1 + p) = a (n + 1) := fun n => by
    have h1 : S.orbit st (n + 1 + p) = S.orbit st (n + 1) := by
      rw [show n + 1 + p = p + 1 + n by ring, orbit_add S st (p + 1) n, hper, ← orbit_add,
          add_comm 1 n]
    rw [ha, ha] at h1
    exact Option.some.inj h1
  let L : ℝ := T (p + 1) - T 1
  have hL : 0 < L := sub_pos.2 (hTm (by omega))
  have hTp : ∀ n, T (n + 1 + p) = T (n + 1) + L := fun n => by
    induction n with
    | zero => show T (0 + 1 + p) = T 1 + (T (p + 1) - T 1); rw [zero_add, add_comm 1 p]; ring
    | succ n ih =>
      rw [show n + 1 + 1 + p = n + 1 + p + 1 by ring, hTs, ih, hap, hTs (n + 1)]; ring
  have hTq : ∀ q : ℕ, T (1 + p * q) = T 1 + q * L := fun q => by
    induction q with
    | zero => simp
    | succ q ih =>
      rw [show 1 + p * (q + 1) = p * q + 1 + p by ring, hTp, add_comm (p * q) 1, ih]
      push_cast; ring
  have hT1 : 0 < T 1 := by rw [← hT0]; exact hTm one_pos
  have hun : ∀ t, ∃ n, t < T (n + 1) := fun t => by
    obtain ⟨q, hq⟩ := exists_nat_gt (t / L)
    refine ⟨p * q, ?_⟩
    rw [add_comm, hTq]
    have := (div_lt_iff₀ hL).1 hq
    linarith
  let N : ℝ → ℕ := fun t => Nat.find (hun t)
  have hN : ∀ t n, 0 ≤ t → T n ≤ t → t < T (n + 1) → N t = n := fun t n h0 h1 h2 => by
    refine (Nat.find_eq_iff (hun t)).2 ⟨h2, fun k hk h3 => ?_⟩
    have := hTm.monotone (show k + 1 ≤ n by omega)
    linarith
  have hN' : ∀ t, 0 ≤ t → T (N t) ≤ t ∧ t < T (N t + 1) := fun t ht => by
    refine ⟨?_, Nat.find_spec (hun t)⟩
    rcases h1 : N t with _ | k
    · rw [hT0]; exact ht
    · exact not_lt.1 (Nat.find_min (hun t) (show k < Nat.find (hun t) by
        have : Nat.find (hun t) = k + 1 := h1
        omega))
  let c : ℝ → State ι := fun t => (a (N t)).fwd (t - T (N t))
  have hc : ∀ t n, 0 ≤ t → T n ≤ t → t < T (n + 1) → c t = (a n).fwd (t - T n) :=
    fun t n h0 h1 h2 => by
      show (a (N t)).fwd (t - T (N t)) = _
      rw [hN t n h0 h1 h2]
  have hTn : ∀ n, 0 ≤ T n := fun n => by rw [← hT0]; exact hTm.monotone (Nat.zero_le _)
  have hPt : ∀ t n, T n < t → t < T (n + 1) → S.Pt (c t) := fun t n h1 h2 => by
    rw [hc t n ((hTn n).trans h1.le) h1.le h2]
    have h3 : t - T n < S.hitTime (a n) := by rw [hTs] at h2; linarith
    exact ⟨mem_piece_of_lt_hitTime (a n) (by linarith) h3, fun hmm =>
      (hcr n).1 _ hmm (t - T n) ⟨by linarith, h3.le⟩ rfl⟩
  have hc0 : c 0 = st := by
    rw [hc 0 0 le_rfl hT0.le (by rw [zero_add]; exact hT1), hT0, sub_zero, State.fwd_zero]
    exact ha0
  have hcurve : S.IsCurve c := by
    refine ⟨fun t ht => hvel _, ⟨T 1, hT1, fun s hs hs' => ?_⟩, fun t ht => ?_⟩
    · refine ⟨?_, hPt s 0 (by rwa [hT0]) (by rwa [zero_add])⟩
      rw [hc0, hc s 0 hs.le (by rw [hT0]; exact hs.le) (by rwa [zero_add]), hT0, sub_zero, ha0]
    · obtain ⟨h1, h2⟩ := hN' t ht.le
      obtain ⟨n, hn⟩ : ∃ n, n = N t := ⟨_, rfl⟩
      rw [← hn] at h1 h2
      rcases h1.eq_or_lt with h3 | h3
      · -- a crossing time
        rcases n with _ | n
        · rw [hT0] at h3; exact absurd h3 ht.ne
        have hct : c t = a (n + 1) := by
          rw [hc t (n + 1) ht.le h1 h2, h3, sub_self, State.fwd_zero]
        obtain ⟨-, e, he, hh, h4⟩ := hcr n
        have h5 := hTs n
        refine Or.inr ⟨min (S.hitTime (a n)) (S.hitTime (a (n + 1))), lt_min (hH _) (hH _),
          (a n).fwd (S.hitTime (a n)), e, he, hh, by rw [hct, h4], fun s hs hs' => ?_,
          fun s hs hs' => ?_⟩
        · have h6 := hs'.trans_le (min_le_left _ _)
          have h7 := hTn n
          refine ⟨?_, hPt _ n (by linarith) (by linarith)⟩
          rw [hc (t - s) n (by linarith) (by linarith) (by linarith), State.fwd_fwd]
          congr 1; linarith
        · have h6 := hs'.trans_le (min_le_right _ _)
          have h7 := hTs (n + 1)
          refine ⟨?_, hPt _ (n + 1) (by linarith) (by linarith)⟩
          rw [hct, hc (t + s) (n + 1) (by linarith) (by linarith) (by linarith)]
          congr 1; linarith
      · refine Or.inl ⟨min (t - T n) (T (n + 1) - t), lt_min (by linarith) (by linarith),
          fun s hs => ?_⟩
        rw [abs_lt] at hs
        have h4 := min_le_left (t - T n) (T (n + 1) - t)
        have h5 := min_le_right (t - T n) (T (n + 1) - t)
        have h6 := hTn n
        refine ⟨?_, hPt _ n (by linarith) (by linarith)⟩
        rw [hc (t + s) n (by linarith) (by linarith) (by linarith),
          hc t n ht.le h1 h2, State.fwd_fwd]
        congr 1; ring
  refine ⟨c, hcurve, hc0, L, hL, fun t ht => ?_⟩
  obtain ⟨h1, h2⟩ := hN' t ht
  obtain ⟨n, hn⟩ : ∃ n, n = N t := ⟨_, rfl⟩
  rw [← hn] at h1 h2
  rcases n with _ | n
  · -- the first leg is the end of the last leg of the period
    obtain ⟨m, rfl⟩ : ∃ m, p = m + 1 := ⟨p - 1, by omega⟩
    obtain ⟨-, e, he, hh, h3⟩ := hcr 0
    obtain ⟨-, e', he', hh', h4⟩ := hcr (m + 1)
    have h5 : a (m + 1 + 1) = a (0 + 1) := by
      have := hap 0
      rwa [show 0 + 1 + (m + 1) = m + 1 + 1 by ring] at this
    have h6 := hR.inj ((a (m + 1)).fwd (S.hitTime (a (m + 1)))) ((a 0).fwd (S.hitTime (a 0)))
      _ _ he' he hh' hh (by rw [← h4, ← h3, h5])
    have h7 : S.hitTime (a 0) ≤ S.hitTime (a (m + 1)) := by
      by_contra hlt
      have h8 := State.eq_fwd_of h6
      obtain ⟨-, e₂, he₂, hh₂, h9⟩ := hcr m
      have h10 := hR.out ((a m).fwd (S.hitTime (a m))) _ he₂ hh₂
      rw [← h9, h8] at h10
      exact h10 (mem_piece_of_lt_hitTime (a 0) (by linarith) (by linarith [hH (m + 1)]))
    have h8 := hTs (m + 1)
    have h9 := hTs 0
    rw [zero_add] at h9 h2
    have h10 : L = T (m + 1 + 1) - T 1 := rfl
    rw [hT0] at h1 h9
    have h11 := hTn (m + 1)
    rw [hc (t + L) (m + 1) (by linarith) (by linarith) (by linarith),
      hc t 0 ht (by rwa [hT0]) (by rwa [zero_add]), State.eq_fwd_of h6, State.fwd_fwd, hT0]
    congr 1; linarith
  · rw [hc (t + L) (n + 1 + p) (by linarith) (by rw [hTp]; linarith)
      (by rw [show n + 1 + p + 1 = n + 1 + 1 + p by ring, hTp]; linarith),
      hc t (n + 1) ht h1 h2, hap, hTp]
    congr 1; ring

end Exists

end PolySystem

end RationalBilliards
