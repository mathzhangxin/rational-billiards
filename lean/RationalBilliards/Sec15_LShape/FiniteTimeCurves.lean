/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec14_Billiards.TrajectoriesAsCurves

/-!
# Curves of a flow up to a finite time

A generalized diagonal is a trajectory that ends at a corner (tex 5657–5661).  `TCurve S c T`: the
curve `c` is a trajectory of `S` for the times `0 ≤ t < T`.  `TCurve.last`: it is given by finitely
many boundary states; `exists_tcurve`: finitely many boundary states give such a curve.
-/

open Set Filter Topology

namespace RationalBilliards
namespace PolySystem

variable {ι : Type*} {S : PolySystem ι}

/-- (D) a curve of the flow, of unit speed, for the times `0 ≤ t < T` -/
structure TCurve (S : PolySystem ι) (c : ℝ → State ι) (T : ℝ) : Prop where
  pos : 0 < T
  vel : ∀ t, 0 ≤ t → t < T → ‖(c t).vel‖ = 1
  start : ∃ ε > 0, ∀ s, 0 < s → s < ε → c s = (c 0).fwd s ∧ S.Pt (c s)
  loc : ∀ t, 0 < t → t < T → S.Straight c t ∨ S.Turns c t

namespace TCurve

variable {c : ℝ → State ι} {T : ℝ}

lemma vel_ne (h : S.TCurve c T) {t : ℝ} (ht : 0 ≤ t) (htT : t < T) : (c t).vel ≠ 0 := by
  intro h0
  have := h.vel t ht htT
  rw [h0, norm_zero] at this
  exact zero_ne_one this

lemma after (h : S.TCurve c T) {t : ℝ} (ht : 0 ≤ t) (htT : t < T) :
    ∃ ε > 0, ∀ s, 0 < s → s < ε → c (t + s) = (c t).fwd s ∧ S.Pt (c (t + s)) := by
  rcases ht.eq_or_lt with rfl | ht
  · simpa using h.start
  · rcases h.loc t ht htT with ⟨ε, h0, h1⟩ | ⟨ε, h0, b, e, -, -, -, -, h1⟩
    · exact ⟨ε, h0, fun s hs hs' => h1 s (by rwa [abs_of_pos hs])⟩
    · exact ⟨ε, h0, h1⟩

lemma before (h : S.TCurve c T) {t : ℝ} (ht : 0 < t) (htT : t < T) :
    ∃ ε > 0, ∃ d : State ι, ∀ s, 0 < s → s < ε → c (t - s) = d.fwd (-s) ∧ S.Pt (c (t - s)) := by
  rcases h.loc t ht htT with ⟨ε, h0, h1⟩ | ⟨ε, h0, b, e, -, -, -, h1, -⟩
  · exact ⟨ε, h0, c t, fun s hs hs' => h1 (-s) (by rwa [abs_neg, abs_of_pos hs])⟩
  · exact ⟨ε, h0, b, h1⟩

/-- one leg -/
theorem leg (hW : S.WellFormed) (h : S.TCurve c T) {t : ℝ} (ht : 0 ≤ t) (htT : t < T) :
    0 < S.hitTime (c t) ∧
      (∀ s, 0 < s → s < S.hitTime (c t) → t + s < T →
        c (t + s) = (c t).fwd s ∧ S.Pt (c (t + s))) ∧
      (t + S.hitTime (c t) < T → S.Turns c (t + S.hitTime (c t)) ∧
        S.step (c t) = some (c (t + S.hitTime (c t)))) := by
  have hv := h.vel_ne ht htT
  obtain ⟨ε, h0, h1⟩ := h.after ht htT
  have hH : 0 < S.hitTime (c t) := lt_of_lt_of_le (half_pos h0) (le_hitTime hW _ hv
    fun s hs hs' => by
      have h2 := h1 s hs (by linarith)
      rw [h2.1] at h2
      exact h2.2.1)
  have key : ∀ s, 0 < s → s < S.hitTime (c t) → t + s < T →
      c (t + s) = (c t).fwd s ∧ S.Pt (c (t + s)) := by
    by_contra hcon
    push Not at hcon
    obtain ⟨s₁, h2, h3, h3', h4⟩ := hcon
    let Bad : Set ℝ := {s | 0 < s ∧ s < S.hitTime (c t) ∧ t + s < T ∧
      ¬ (c (t + s) = (c t).fwd s ∧ S.Pt (c (t + s)))}
    have hne : Bad.Nonempty := ⟨s₁, h2, h3, h3', fun h => h4 h.1 h.2⟩
    have hbd : BddBelow Bad := ⟨0, fun s hs => hs.1.le⟩
    have hs0 : ε ≤ sInf Bad := le_csInf hne fun s hs => by
      by_contra hlt
      exact hs.2.2.2 (h1 s hs.1 (not_le.1 hlt))
    have hs0' : 0 < sInf Bad := lt_of_lt_of_le h0 hs0
    have hle : sInf Bad ≤ s₁ := csInf_le hbd ⟨h2, h3, h3', fun h => h4 h.1 h.2⟩
    have hs1 : sInf Bad < S.hitTime (c t) := lt_of_le_of_lt hle h3
    have hgood : ∀ r, 0 < r → r < sInf Bad → c (t + r) = (c t).fwd r ∧ S.Pt (c (t + r)) :=
      fun r hr hr' => by
        by_contra hb
        exact not_le.2 hr' (csInf_le hbd ⟨hr, hr'.trans hs1, by linarith, hb⟩)
    have hd : ∀ s, 0 < s → s < sInf Bad → c (t + sInf Bad - s) = ((c t).fwd (sInf Bad)).fwd (-s) :=
      fun s hs hs' => by
        rw [add_sub_assoc, (hgood _ (by linarith) (by linarith)).1, State.fwd_fwd, sub_eq_add_neg]
    rcases h.loc (t + sInf Bad) (by linarith) (by linarith) with hst | htu
    · have h5 := IsCurve.straight_eq hs0' hd hst
      obtain ⟨ε', h6, h7⟩ := hst
      obtain ⟨s, hs, hs'⟩ := exists_lt_of_csInf_lt hne (show sInf Bad < sInf Bad + ε' by linarith)
      have h8 := csInf_le hbd hs
      have h9 := h7 (s - sInf Bad) (by rw [abs_of_nonneg (by linarith)]; linarith)
      rw [h5, State.fwd_fwd, add_assoc, add_sub_cancel] at h9
      exact hs.2.2.2 h9
    · obtain ⟨e, h5, h6, -⟩ := IsCurve.turns_eq hs0' hd htu
      exact not_mem_piece_of_mem_segment hW h5 (openSegment_subset_segment ℝ _ _ h6)
        (mem_piece_of_lt_hitTime (c t) hs0' hs1)
  refine ⟨hH, key, fun hT => ?_⟩
  have hd : ∀ s, 0 < s → s < S.hitTime (c t) →
      c (t + S.hitTime (c t) - s) = ((c t).fwd (S.hitTime (c t))).fwd (-s) := fun s hs hs' => by
    rw [add_sub_assoc, (key _ (by linarith) (by linarith) (by linarith)).1, State.fwd_fwd,
      sub_eq_add_neg]
  have hturn : S.Turns c (t + S.hitTime (c t)) := by
    rcases h.loc (t + S.hitTime (c t)) (by linarith) hT with hst | htu
    · have h5 := IsCurve.straight_eq hH hd hst
      obtain ⟨ε', h6, h7⟩ := hst
      have h8 := (h7 0 (by simpa using h6)).2.1
      rw [add_zero, h5] at h8
      exact absurd h8 (hitPoint_not_mem hW (c t) hv)
    · exact htu
  refine ⟨hturn, ?_⟩
  obtain ⟨e, h5, h6, h7⟩ := IsCurve.turns_eq hH hd hturn
  have hav : S.AvoidsMarked (c t) := fun m hm s hs heq => by
    rcases hs.2.eq_or_lt with h8 | h8
    · refine hitPoint_not_mem hW (c t) hv (hW.marked_subset _ ?_)
      rw [hitPoint_eq, ← h8, heq]
      exact hm
    · have h9 := key s hs.1 h8 (by linarith)
      rw [h9.1] at h9
      exact h9.2.2 (by show (c t).pos + s • (c t).vel ∈ _; rw [heq]; exact hm)
  rw [PolySystem.step_eq hW (c t) hav h5 h6, h7]
  rfl

/-- **a trajectory up to a finite time has finitely many boundary states** -/
theorem last (hW : S.WellFormed) (h : S.TCurve c T) {d : State ι} {ε : ℝ} (hε : 0 < ε)
    (hd : ∀ s, 0 < s → s < ε → c (T - s) = d.fwd (-s) ∧ S.Pt (c (T - s))) :
    ∃ n, (∀ l ≤ n, S.orbit (c 0) l = some (c (S.times c l)) ∧ 0 ≤ S.times c l ∧
        S.times c l < T) ∧ T ≤ S.times c n + S.hitTime (c (S.times c n)) ∧
      (c (S.times c n)).fwd (T - S.times c n) = d := by
  have hsucc : ∀ l, S.times c (l + 1) = S.times c l + S.hitTime (c (S.times c l)) := fun _ => rfl
  have horb : ∀ n, (∀ l ≤ n, S.times c l < T) → ∀ l ≤ n,
      S.orbit (c 0) l = some (c (S.times c l)) ∧ 0 ≤ S.times c l ∧ S.times c l < T := by
    intro n hn l
    induction l with
    | zero => intro hl; exact ⟨rfl, le_rfl, hn 0 hl⟩
    | succ l ih =>
      intro hl
      obtain ⟨h1, h2, h3⟩ := ih (by omega)
      obtain ⟨h4, -, h5⟩ := h.leg hW h2 h3
      have h6 := hn (l + 1) hl
      refine ⟨?_, by rw [hsucc]; linarith, h6⟩
      show (S.orbit (c 0) l).bind S.step = _
      rw [h1]
      exact (h5 h6).2
  have hex : ∃ n, (∀ l ≤ n, S.times c l < T) ∧ T ≤ S.times c (n + 1) := by
    by_contra hcon
    push Not at hcon
    have hall : ∀ n, ∀ l ≤ n, S.times c l < T := fun n => by
      induction n with
      | zero => intro l hl; obtain rfl : l = 0 := by omega
                exact h.pos
      | succ n ih =>
        intro l hl
        rcases Nat.lt_or_ge l (n + 1) with h1 | h1
        · exact ih l (by omega)
        · obtain rfl : l = n + 1 := by omega
          exact hcon n ih
    have h1 : ∀ n, 0 ≤ S.times c n ∧ S.times c n < T := fun n => (horb n (hall n) n le_rfl).2
    have hmono : StrictMono (S.times c) := strictMono_nat_of_lt_succ fun n =>
      lt_add_of_pos_right _ (h.leg hW (h1 n).1 (h1 n).2).1
    have hbd : BddAbove (range (S.times c)) := ⟨T, by rintro _ ⟨n, rfl⟩; exact (h1 n).2.le⟩
    obtain ⟨T', hT'⟩ : ∃ T', T' = sSup (range (S.times c)) := ⟨_, rfl⟩
    have h2 : ∀ n, S.times c n < T' := fun n =>
      lt_of_lt_of_le (hmono n.lt_succ_self) (by rw [hT']; exact le_csSup hbd ⟨n + 1, rfl⟩)
    have h3 : T' ≤ T := by
      rw [hT']; exact csSup_le (range_nonempty _) (by rintro _ ⟨n, rfl⟩; exact (h1 n).2.le)
    have h4 : ∃ ε > 0, ∃ d : State ι, ∀ s, 0 < s → s < ε →
        c (T' - s) = d.fwd (-s) ∧ S.Pt (c (T' - s)) := by
      rcases h3.eq_or_lt with h5 | h5
      · rw [h5]; exact ⟨ε, hε, d, hd⟩
      · exact h.before (h2 0) h5
    obtain ⟨ε₁, h5, d₁, h6⟩ := h4
    obtain ⟨_, ⟨n, rfl⟩, h7⟩ := exists_lt_of_lt_csSup (range_nonempty (S.times c))
      (show T' - ε₁ < sSup (range (S.times c)) by rw [← hT']; linarith)
    have h8 := hmono n.lt_succ_self
    obtain ⟨δ, hδ⟩ : ∃ δ, δ = T' - S.times c (n + 1) := ⟨_, rfl⟩
    have h9 : 0 < δ := by rw [hδ]; exact sub_pos.2 (h2 _)
    have h10 : S.times c (n + 1) = T' - δ := by rw [hδ]; ring
    have h11 := h6 δ h9 (by linarith)
    obtain ⟨e, h12, h13, -⟩ := IsCurve.turns_eq (c := c) (t := S.times c (n + 1))
      (d := d₁.fwd (-δ)) (ε := ε₁ - δ) (by linarith) (fun s hs hs' => by
        rw [h10, sub_sub, (h6 (δ + s) (by linarith) (by linarith)).1, State.fwd_fwd]
        congr 1; ring) ((h.leg hW (h1 n).1 (h1 n).2).2.2 (h1 (n + 1)).2).1
    rw [h11.1] at h11
    exact not_mem_piece_of_mem_segment hW h12 (openSegment_subset_segment ℝ _ _ h13) h11.2.1
  obtain ⟨n, h1, h2⟩ := hex
  have h3 := horb n h1
  refine ⟨n, h3, h2, ?_⟩
  obtain ⟨-, h4, h5⟩ := h3 n le_rfl
  obtain ⟨-, h6, -⟩ := h.leg hW h4 h5
  have hm : 0 < min ε (T - S.times c n) := lt_min hε (by linarith)
  have a1 := min_le_left ε (T - S.times c n)
  have a2 := min_le_right ε (T - S.times c n)
  rw [hsucc] at h2
  have h7 := (h6 (T - S.times c n - min ε (T - S.times c n) / 2) (by linarith) (by linarith)
    (by linarith)).1
  rw [show S.times c n + (T - S.times c n - min ε (T - S.times c n) / 2) =
    T - min ε (T - S.times c n) / 2 by ring, (hd _ (by linarith) (by linarith)).1] at h7
  have h8 := State.eq_fwd_of h7
  rw [h8]; congr 1; ring

end TCurve

/-- **finitely many boundary states give a curve** -/
theorem exists_tcurve (hW : S.WellFormed) (hR : S.Regular) {st : State ι} (hv : ‖st.vel‖ = 1)
    (h0 : 0 < S.hitTime st) {k : ℕ} {a : ℕ → State ι} (ha : ∀ l ≤ k, S.orbit st l = some (a l))
    (hav : S.AvoidsMarked (a k)) :
    ∃ c, S.TCurve c (∑ l ∈ Finset.range (k + 1), S.hitTime (a l)) ∧ c 0 = st ∧
      (∀ t, 0 ≤ t → t < ∑ l ∈ Finset.range (k + 1), S.hitTime (a l) →
        ∃ l ≤ k, (c t).vel = (a l).vel) ∧
      ∃ ε > 0, ∀ s, 0 < s → s < ε → c (∑ l ∈ Finset.range (k + 1), S.hitTime (a l) - s) =
        ((a k).fwd (S.hitTime (a k))).fwd (-s) ∧
        S.Pt (c (∑ l ∈ Finset.range (k + 1), S.hitTime (a l) - s)) := by
  classical
  have ha0 : a 0 = st := (Option.some.inj (ha 0 (Nat.zero_le _))).symm
  have hstep : ∀ n < k, S.step (a n) = some (a (n + 1)) := fun n hn => by
    have h1 : S.orbit st (n + 1) = (S.orbit st n).bind S.step := rfl
    rw [ha n hn.le, ha (n + 1) hn] at h1
    exact h1.symm
  have hcr : ∀ n < k, S.AvoidsMarked (a n) ∧ ∃ e ∈ S.sides (a n).piece,
      S.hitPoint (a n) ∈ openSegment ℝ e.1 e.2 ∧
        a (n + 1) = S.crossed ((a n).fwd (S.hitTime (a n))) e := fun n hn => by
    obtain ⟨hav, e, he, hh⟩ := regularHit_of_step_eq_some (hstep n hn)
    refine ⟨hav, e, he, hh, ?_⟩
    have h1 := PolySystem.step_eq hW (a n) hav he hh
    rw [hstep n hn] at h1
    exact Option.some.inj h1
  have hvel : ∀ n ≤ k, ‖(a n).vel‖ = 1 := fun n => by
    induction n with
    | zero => intro _; rw [ha0]; exact hv
    | succ n ih =>
      intro hn
      obtain ⟨-, e, -, -, h1⟩ := hcr n hn
      rw [h1]
      show ‖S.lin _ _ _‖ = 1
      rw [LinearIsometryEquiv.norm_map]; exact ih (by omega)
  have hvn : ∀ n ≤ k, (a n).vel ≠ 0 := fun n hn h => by
    have := hvel n hn
    rw [h, norm_zero] at this
    exact zero_ne_one this
  have hH : ∀ n ≤ k, 0 < S.hitTime (a n) := fun n => by
    induction n with
    | zero => intro _; rw [ha0]; exact h0
    | succ n ih =>
      intro hn
      obtain ⟨-, e, he, hh, h1⟩ := hcr n hn
      rw [h1]
      exact hR.into (a n) e he (ih (by omega)) (hvn n (by omega)) hh
  have hAv : ∀ n ≤ k, S.AvoidsMarked (a n) := fun n hn => by
    rcases hn.eq_or_lt with rfl | hn
    · exact hav
    · exact (hcr n hn).1
  let T : ℕ → ℝ := fun n => ∑ l ∈ Finset.range n, S.hitTime (a l)
  have hT0 : T 0 = 0 := Finset.sum_range_zero _
  have hTs : ∀ n, T (n + 1) = T n + S.hitTime (a n) := fun n => Finset.sum_range_succ _ _
  have hTm : ∀ m n, m ≤ n → n ≤ k + 1 → T m ≤ T n := fun m n hmn hn => by
    induction n, hmn using Nat.le_induction with
    | base => exact le_rfl
    | succ n _ ih => rw [hTs]; linarith [ih (by omega), hH n (by omega)]
  have hTn : ∀ n ≤ k + 1, 0 ≤ T n := fun n hn => by rw [← hT0]; exact hTm 0 n (Nat.zero_le _) hn
  let N : ℝ → ℕ := fun t => sInf {n | t < T (n + 1)}
  have hN' : ∀ t, 0 ≤ t → t < T (k + 1) → N t ≤ k ∧ T (N t) ≤ t ∧ t < T (N t + 1) :=
    fun t ht hk => by
      have h1 : N t ∈ {n | t < T (n + 1)} := Nat.sInf_mem ⟨k, hk⟩
      refine ⟨Nat.sInf_le hk, ?_, h1⟩
      rcases h2 : N t with _ | m
      · rw [hT0]; exact ht
      · by_contra h3
        have h4 : N t ≤ m := Nat.sInf_le (not_le.1 h3)
        omega
  have hN : ∀ t n, n ≤ k → T n ≤ t → t < T (n + 1) → N t = n := fun t n hn h1 h2 => by
    have h3 : N t ≤ n := Nat.sInf_le h2
    have h4 : N t ∈ {n | t < T (n + 1)} := Nat.sInf_mem ⟨n, h2⟩
    by_contra h5
    have h6 := hTm (N t + 1) n (by omega) (by omega)
    have h7 : t < T (N t + 1) := h4
    linarith
  let c : ℝ → State ι := fun t => (a (N t)).fwd (t - T (N t))
  have hc : ∀ t n, n ≤ k → T n ≤ t → t < T (n + 1) → c t = (a n).fwd (t - T n) :=
    fun t n h0 h1 h2 => by
      show (a (N t)).fwd (t - T (N t)) = _
      rw [hN t n h0 h1 h2]
  have hPt : ∀ t n, n ≤ k → T n < t → t < T (n + 1) → S.Pt (c t) := fun t n hn h1 h2 => by
    rw [hc t n hn h1.le h2]
    have h3 : t - T n < S.hitTime (a n) := by rw [hTs] at h2; linarith
    exact ⟨mem_piece_of_lt_hitTime (a n) (by linarith) h3, fun hmm =>
      hAv n hn _ hmm (t - T n) ⟨by linarith, h3.le⟩ rfl⟩
  have hT1 : 0 < T 1 := by have := hTs 0; rw [hT0] at this; linarith [hH 0 (Nat.zero_le _)]
  have hc0 : c 0 = st := by
    rw [hc 0 0 (Nat.zero_le _) hT0.le (by rw [zero_add]; exact hT1), hT0, sub_zero, State.fwd_zero]
    exact ha0
  have hTk := hTm 1 (k + 1) (by omega) le_rfl
  refine ⟨c, ⟨hT1.trans_le hTk, fun t h1 h2 => hvel _ (hN' t h1 h2).1,
    ⟨T 1, hT1, fun s hs hs' => ?_⟩, fun t ht htk => ?_⟩, hc0,
    fun t h1 h2 => ⟨N t, (hN' t h1 h2).1, rfl⟩, S.hitTime (a k), hH k le_rfl, fun s hs hs' => ?_⟩
  · refine ⟨?_, hPt s 0 (Nat.zero_le _) (by rwa [hT0]) (by rwa [zero_add])⟩
    rw [hc0, hc s 0 (Nat.zero_le _) (by rw [hT0]; exact hs.le) (by rwa [zero_add]), hT0, sub_zero,
      ha0]
  · obtain ⟨hk, h1, h2⟩ := hN' t ht.le htk
    obtain ⟨n, hn⟩ : ∃ n, n = N t := ⟨_, rfl⟩
    rw [← hn] at h1 h2 hk
    have htn := hTm (n + 1) (k + 1) (by omega) le_rfl
    rcases h1.eq_or_lt with h3 | h3
    · rcases n with _ | n
      · rw [hT0] at h3; exact absurd h3 ht.ne
      have hct : c t = a (n + 1) := by
        rw [hc t (n + 1) hk h1 h2, h3, sub_self, State.fwd_zero]
      obtain ⟨-, e, he, hh, h4⟩ := hcr n hk
      have h5 := hTs n
      refine Or.inr ⟨min (S.hitTime (a n)) (S.hitTime (a (n + 1))),
        lt_min (hH _ (by omega)) (hH _ hk),
        (a n).fwd (S.hitTime (a n)), e, he, hh, by rw [hct, h4], fun s hs hs' => ?_,
        fun s hs hs' => ?_⟩
      · have h6 := hs'.trans_le (min_le_left _ _)
        refine ⟨?_, hPt _ n (by omega) (by linarith) (by linarith)⟩
        rw [hc (t - s) n (by omega) (by linarith) (by linarith), State.fwd_fwd]
        congr 1; linarith
      · have h6 := hs'.trans_le (min_le_right _ _)
        have h7 := hTs (n + 1)
        refine ⟨?_, hPt _ (n + 1) hk (by linarith) (by linarith)⟩
        rw [hct, hc (t + s) (n + 1) hk (by linarith) (by linarith)]
        congr 1; linarith
    · refine Or.inl ⟨min (t - T n) (T (n + 1) - t), lt_min (by linarith) (by linarith),
        fun s hs => ?_⟩
      rw [abs_lt] at hs
      have h4 := min_le_left (t - T n) (T (n + 1) - t)
      have h5 := min_le_right (t - T n) (T (n + 1) - t)
      refine ⟨?_, hPt _ n hk (by linarith) (by linarith)⟩
      rw [hc (t + s) n hk (by linarith) (by linarith), hc t n hk h1 h2, State.fwd_fwd]
      congr 1; ring
  · have h5 := hTs k
    show c (T (k + 1) - s) = _ ∧ S.Pt (c (T (k + 1) - s))
    refine ⟨?_, hPt _ k le_rfl (by linarith) (by linarith)⟩
    rw [hc _ k le_rfl (by linarith) (by linarith), State.fwd_fwd]
    congr 1; linarith

end PolySystem
end RationalBilliards
