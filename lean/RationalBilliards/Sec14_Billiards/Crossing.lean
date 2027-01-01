/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec14_Billiards.Flow
import Mathlib.Topology.MetricSpace.Thickening

/-!
# Crossing a side: local analysis of the straight-line flow

Elementary facts about one step of the straight-line flow of a `PolySystem`, used for the cylinders
of translation surfaces (Section 14): the local picture at a point of the open part of a side,
transversality of a trajectory that enters or leaves there, and stability of a regular hit under
small displacements (`PolySystem.perturb_interior`, `PolySystem.perturb_entry`).
-/

open Set Metric

namespace RationalBilliards

namespace PolySystem

variable {ι : Type*} (S : PolySystem ι)

/-! ### Exit times -/

/-- The times at which the straight trajectory from a state is outside its piece. -/
def exitTimes (st : State ι) : Set ℝ := {t : ℝ | 0 < t ∧ st.pos + t • st.vel ∉ S.piece st.piece}

lemma hitTime_eq_sInf (st : State ι) : S.hitTime st = sInf (S.exitTimes st) := rfl

lemma exitTimes_bddBelow (st : State ι) : BddBelow (S.exitTimes st) := ⟨0, fun _ ht => ht.1.le⟩

variable {S}

lemma exitTimes_nonempty (hW : S.WellFormed) (st : State ι) (hv : st.vel ≠ 0) :
    (S.exitTimes st).Nonempty := by
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.1 (hW.isBounded st.piece)
  have hv' : 0 < ‖st.vel‖ := norm_pos_iff.2 hv
  refine ⟨(|C| + ‖st.pos‖ + 1) / ‖st.vel‖, by positivity, fun hmem => ?_⟩
  have h1 := hC _ hmem
  have h2 : ‖((|C| + ‖st.pos‖ + 1) / ‖st.vel‖) • st.vel‖ = |C| + ‖st.pos‖ + 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), div_mul_cancel₀ _ hv'.ne']
  have h3 : ‖((|C| + ‖st.pos‖ + 1) / ‖st.vel‖) • st.vel‖ ≤
      ‖st.pos + ((|C| + ‖st.pos‖ + 1) / ‖st.vel‖) • st.vel‖ + ‖st.pos‖ := by
    have := norm_sub_le (st.pos + ((|C| + ‖st.pos‖ + 1) / ‖st.vel‖) • st.vel) st.pos
    rwa [add_sub_cancel_left] at this
  have := le_abs_self C
  linarith

lemma mem_piece_of_lt_hitTime (st : State ι) {t : ℝ} (ht0 : 0 < t) (ht : t < S.hitTime st) :
    st.pos + t • st.vel ∈ S.piece st.piece := by
  by_contra h
  exact absurd (csInf_le (S.exitTimes_bddBelow st) ⟨ht0, h⟩) (not_le.2 ht)

lemma hitTime_le (st : State ι) {t : ℝ} (ht0 : 0 < t)
    (h : st.pos + t • st.vel ∉ S.piece st.piece) : S.hitTime st ≤ t :=
  csInf_le (S.exitTimes_bddBelow st) ⟨ht0, h⟩

lemma le_hitTime (hW : S.WellFormed) (st : State ι) (hv : st.vel ≠ 0) {τ : ℝ}
    (h : ∀ t, 0 < t → t ≤ τ → st.pos + t • st.vel ∈ S.piece st.piece) : τ ≤ S.hitTime st := by
  refine le_csInf (exitTimes_nonempty hW st hv) fun t ht => ?_
  by_contra hlt
  exact ht.2 (h t ht.1 (not_le.1 hlt).le)

/-- The hit time is characterized by: inside before, outside at. -/
lemma hitTime_eq_of (hW : S.WellFormed) (st : State ι) (hv : st.vel ≠ 0) {T : ℝ} (hT : 0 < T)
    (hin : ∀ t, 0 < t → t < T → st.pos + t • st.vel ∈ S.piece st.piece)
    (hout : st.pos + T • st.vel ∉ S.piece st.piece) : S.hitTime st = T := by
  refine le_antisymm (hitTime_le st hT hout)
    (le_csInf (exitTimes_nonempty hW st hv) fun t ht => ?_)
  by_contra hlt
  exact ht.2 (hin t ht.1 (not_le.1 hlt))

lemma hitPoint_eq (st : State ι) : S.hitPoint st = st.pos + S.hitTime st • st.vel := rfl

lemma hitPoint_not_mem (hW : S.WellFormed) (st : State ι) (hv : st.vel ≠ 0) :
    S.hitPoint st ∉ S.piece st.piece := by
  intro hmem
  have hcont : Continuous fun t : ℝ => st.pos + t • st.vel := by fun_prop
  have hopen : IsOpen ((fun t : ℝ => st.pos + t • st.vel) ⁻¹' S.piece st.piece) :=
    (hW.isOpen _).preimage hcont
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hopen (S.hitTime st) hmem
  obtain ⟨t, ht, hlt⟩ := exists_lt_of_csInf_lt (exitTimes_nonempty hW st hv)
    (show sInf (S.exitTimes st) < S.hitTime st + ε by rw [← hitTime_eq_sInf]; linarith)
  have hge : S.hitTime st ≤ t := csInf_le (S.exitTimes_bddBelow st) ht
  exact ht.2 (hball (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith))

/-- A positive time `s < T` with `‖s • v‖ < ε`. -/
lemma exists_small_time {T ε : ℝ} (hT : 0 < T) (hε : 0 < ε) (v : ℂ) :
    ∃ s : ℝ, 0 < s ∧ s < T ∧ ‖s • v‖ < ε := by
  have hpos : 0 < min (T / 2) (ε / (2 * (‖v‖ + 1))) := lt_min (by positivity) (by positivity)
  refine ⟨min (T / 2) (ε / (2 * (‖v‖ + 1))), hpos,
    lt_of_le_of_lt (min_le_left _ _) (by linarith), ?_⟩
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hpos]
  calc min (T / 2) (ε / (2 * (‖v‖ + 1))) * ‖v‖ ≤ ε / (2 * (‖v‖ + 1)) * ‖v‖ := by
        gcongr; exact min_le_right _ _
    _ < ε := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      nlinarith [norm_nonneg v]

lemma hitPoint_mem_frontier (hW : S.WellFormed) (st : State ι) (hv : st.vel ≠ 0)
    (hpos : 0 < S.hitTime st) : S.hitPoint st ∈ frontier (S.piece st.piece) := by
  rw [(hW.isOpen _).frontier_eq]
  refine ⟨?_, hitPoint_not_mem hW st hv⟩
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨s, hs0, hsT, hsε⟩ := exists_small_time hpos hε st.vel
  refine ⟨st.pos + (S.hitTime st - s) • st.vel,
    mem_piece_of_lt_hitTime st (by linarith) (by linarith), ?_⟩
  have : S.hitPoint st - (st.pos + (S.hitTime st - s) • st.vel) = s • st.vel := by
    rw [hitPoint_eq, sub_smul]; abel
  rw [dist_eq_norm, this]
  exact hsε

/-! ### Sides -/

/-- A point lies in the open part of at most one side of a piece. -/
lemma side_unique (hW : S.WellFormed) {i : ι} {e e' : ℂ × ℂ} (he : e ∈ S.sides i)
    (he' : e' ∈ S.sides i) {p : ℂ} (hp : p ∈ openSegment ℝ e.1 e.2)
    (hp' : p ∈ openSegment ℝ e'.1 e'.2) : e = e' := by
  by_contra hne
  exact Set.disjoint_left.1 (hW.sides_disjoint i e he e' he' hne) hp
    (openSegment_subset_segment ℝ _ _ hp')

lemma not_mem_piece_of_mem_segment (hW : S.WellFormed) {i : ι} {e : ℂ × ℂ} (he : e ∈ S.sides i)
    {p : ℂ} (hp : p ∈ segment ℝ e.1 e.2) : p ∉ S.piece i := by
  have : p ∈ frontier (S.piece i) := by
    rw [hW.frontier_eq]; exact Set.mem_iUnion₂.2 ⟨e, he, hp⟩
  rw [(hW.isOpen i).frontier_eq] at this
  exact this.2

/-- The step of the flow at a regular hit, with the side named. -/
lemma step_eq (hW : S.WellFormed) (st : State ι) (hav : S.AvoidsMarked st) {e : ℂ × ℂ}
    (he : e ∈ S.sides st.piece) (hp : S.hitPoint st ∈ openSegment ℝ e.1 e.2) :
    S.step st = some ⟨S.next st.piece e, S.lin st.piece e (S.hitPoint st) + S.shift st.piece e,
      S.lin st.piece e st.vel⟩ := by
  have hreg : S.RegularHit st := ⟨hav, e, he, hp⟩
  unfold PolySystem.step
  rw [dite_eq_left_of_eq_true (eq_true hreg), side_unique hW hreg.2.choose_spec.1 he hreg.2.choose_spec.2 hp]

lemma step_eq_none {st : State ι} (h : ¬ S.RegularHit st) : S.step st = none := by
  unfold PolySystem.step
  rw [dite_eq_right_of_eq_false (eq_false h)]

lemma regularHit_of_step_eq_some {st st' : State ι} (h : S.step st = some st') :
    S.RegularHit st := by
  by_contra hn
  rw [step_eq_none hn] at h
  cases h

/-- The local picture at a point of the open part of a side: nearby, the left of the side is in
the piece (and unmarked), the right is outside, and the line of the side is the side. -/
lemma exists_ball_side (hW : S.WellFormed) (hL : S.LeftOriented) {i : ι} {e : ℂ × ℂ}
    (he : e ∈ S.sides i) {r : ℂ} (hr : r ∈ openSegment ℝ e.1 e.2) :
    ∃ ε > 0, ∀ w : ℂ, ‖w‖ < ε →
      (0 < (w / (e.2 - e.1)).im → r + w ∈ S.piece i ∧ r + w ∉ S.marked i) ∧
      ((w / (e.2 - e.1)).im < 0 → r + w ∉ S.piece i) ∧
      ((w / (e.2 - e.1)).im = 0 → r + w ∈ openSegment ℝ e.1 e.2) := by
  obtain ⟨ε₁, hε₁, h1⟩ := hL i e he r hr
  have hd : e.2 - e.1 ≠ 0 := sub_ne_zero.2 (hW.side_ne i e he).symm
  have hrU : r ∉ S.piece i :=
    not_mem_piece_of_mem_segment hW he (openSegment_subset_segment ℝ _ _ hr)
  have hrM : r ∈ ((S.marked i : Set ℂ))ᶜ := fun hm => hrU (hW.marked_subset i hm)
  obtain ⟨ε₂, hε₂, h2⟩ :=
    Metric.isOpen_iff.1 (S.marked i).finite_toSet.isClosed.isOpen_compl r hrM
  rw [openSegment_eq_image'] at hr
  obtain ⟨θ, ⟨hθ0, hθ1⟩, hrθ⟩ := hr
  have hrθ' : r = e.1 + θ • (e.2 - e.1) := hrθ.symm
  have hε₃0 : 0 < min θ (1 - θ) * ‖e.2 - e.1‖ :=
    mul_pos (lt_min hθ0 (by linarith)) (norm_pos_iff.2 hd)
  refine ⟨min ε₁ (min ε₂ (min θ (1 - θ) * ‖e.2 - e.1‖)), lt_min hε₁ (lt_min hε₂ hε₃0),
    fun w hw => ⟨fun hpos => ?_, fun hneg => ?_, fun hzero => ?_⟩⟩
  · have hw1 : ‖w‖ < ε₁ := lt_of_lt_of_le hw (min_le_left _ _)
    have hw2 : ‖w‖ < ε₂ := lt_of_lt_of_le hw ((min_le_right _ _).trans (min_le_left _ _))
    refine ⟨(h1 w hw1).1 hpos, fun hm => ?_⟩
    exact h2 (show r + w ∈ Metric.ball r ε₂ by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]; exact hw2) hm
  · exact (h1 w (lt_of_lt_of_le hw (min_le_left _ _))).2 hneg
  · have hw3 : ‖w‖ < min θ (1 - θ) * ‖e.2 - e.1‖ :=
      lt_of_lt_of_le hw ((min_le_right _ _).trans (min_le_right _ _))
    have hwκ : w = (w / (e.2 - e.1)).re • (e.2 - e.1) := by
      rw [Complex.real_smul]
      have : w / (e.2 - e.1) = (((w / (e.2 - e.1)).re : ℝ) : ℂ) := by
        apply Complex.ext <;> simp [hzero]
      rw [← this, div_mul_cancel₀ _ hd]
    have hκabs : |(w / (e.2 - e.1)).re| < min θ (1 - θ) := by
      have h3 : ‖w‖ = |(w / (e.2 - e.1)).re| * ‖e.2 - e.1‖ := by
        conv_lhs => rw [hwκ]
        rw [norm_smul, Real.norm_eq_abs]
      rw [h3] at hw3
      exact lt_of_mul_lt_mul_right hw3 (norm_nonneg _)
    rw [openSegment_eq_image']
    refine ⟨θ + (w / (e.2 - e.1)).re, ⟨?_, ?_⟩, ?_⟩
    · have := (abs_lt.1 hκabs).1
      have := min_le_left θ (1 - θ)
      linarith
    · have := (abs_lt.1 hκabs).2
      have := min_le_right θ (1 - θ)
      linarith
    · show e.1 + (θ + (w / (e.2 - e.1)).re) • (e.2 - e.1) = r + w
      rw [hrθ', add_smul, add_assoc, ← hwκ]

/-- `Im ((t • v) / d) = t * Im (v / d)`. -/
lemma im_smul_div (t : ℝ) (v d : ℂ) : ((t • v) / d).im = t * (v / d).im := by
  rw [Complex.real_smul, mul_div_assoc, Complex.im_ofReal_mul]

/-- A trajectory that leaves through the open part of a side crosses it transversally, from left
to right. -/
lemma im_div_neg_of_exit (hW : S.WellFormed) (hL : S.LeftOriented) (st : State ι)
    (hT : 0 < S.hitTime st) {e : ℂ × ℂ} (he : e ∈ S.sides st.piece)
    (hp : S.hitPoint st ∈ openSegment ℝ e.1 e.2) : (st.vel / (e.2 - e.1)).im < 0 := by
  obtain ⟨ε, hε, hball⟩ := exists_ball_side hW hL he hp
  obtain ⟨s, hs0, hsT, hsε⟩ := exists_small_time hT hε st.vel
  have hin : S.hitPoint st + (-s) • st.vel ∈ S.piece st.piece := by
    have := mem_piece_of_lt_hitTime st (t := S.hitTime st - s) (by linarith) (by linarith)
    have heq : S.hitPoint st + (-s) • st.vel = st.pos + (S.hitTime st - s) • st.vel := by
      rw [hitPoint_eq, sub_smul, neg_smul]; abel
    rwa [heq]
  have hnorm : ‖(-s) • st.vel‖ < ε := by rwa [neg_smul, norm_neg]
  have him : (((-s) • st.vel) / (e.2 - e.1)).im = -s * (st.vel / (e.2 - e.1)).im :=
    im_smul_div _ _ _
  by_contra hcon
  rcases (not_lt.1 hcon).eq_or_lt with h0 | hpos
  · have := (hball _ hnorm).2.2 (by rw [him, ← h0, mul_zero])
    exact not_mem_piece_of_mem_segment hW he (openSegment_subset_segment ℝ _ _ this) hin
  · exact (hball _ hnorm).2.1 (by rw [him]; nlinarith) hin

/-- A trajectory that starts on the open part of a side and goes into the piece crosses the side
transversally, from right to left. -/
lemma im_div_pos_of_enter (hW : S.WellFormed) (hL : S.LeftOriented) (st : State ι) {e : ℂ × ℂ}
    (he : e ∈ S.sides st.piece) (hp : st.pos ∈ openSegment ℝ e.1 e.2) {τ : ℝ} (hτ : 0 < τ)
    (hin : ∀ t, 0 < t → t ≤ τ → st.pos + t • st.vel ∈ S.piece st.piece) :
    0 < (st.vel / (e.2 - e.1)).im := by
  obtain ⟨ε, hε, hball⟩ := exists_ball_side hW hL he hp
  obtain ⟨s, hs0, hsT, hsε⟩ := exists_small_time hτ hε st.vel
  have hmem := hin s hs0 hsT.le
  have him : ((s • st.vel) / (e.2 - e.1)).im = s * (st.vel / (e.2 - e.1)).im := im_smul_div _ _ _
  by_contra hcon
  rcases (not_lt.1 hcon).eq_or_lt with h0 | hneg
  · have := (hball _ hsε).2.2 (by rw [him, h0, mul_zero])
    exact not_mem_piece_of_mem_segment hW he (openSegment_subset_segment ℝ _ _ this) hmem
  · exact (hball _ hsε).2.1 (by rw [him]; nlinarith) hmem

/-! ### Moving a state: forward along its velocity, or sideways -/

end PolySystem

/-- Displace the position of a state. -/
def State.disp {ι : Type*} (st : State ι) (w : ℂ) : State ι := ⟨st.piece, st.pos + w, st.vel⟩

/-- Move a state forward along its velocity. -/
noncomputable def State.fwd {ι : Type*} (st : State ι) (s : ℝ) : State ι :=
  ⟨st.piece, st.pos + s • st.vel, st.vel⟩

/-- The reversal of a state. -/
def State.rev {ι : Type*} (st : State ι) : State ι := ⟨st.piece, st.pos, -st.vel⟩

section
variable {ι : Type*} (st : State ι)
@[simp] lemma State.disp_piece (w : ℂ) : (st.disp w).piece = st.piece := rfl
@[simp] lemma State.disp_pos (w : ℂ) : (st.disp w).pos = st.pos + w := rfl
@[simp] lemma State.disp_vel (w : ℂ) : (st.disp w).vel = st.vel := rfl
@[simp] lemma State.fwd_piece (s : ℝ) : (st.fwd s).piece = st.piece := rfl
@[simp] lemma State.fwd_pos (s : ℝ) : (st.fwd s).pos = st.pos + s • st.vel := rfl
@[simp] lemma State.fwd_vel (s : ℝ) : (st.fwd s).vel = st.vel := rfl
@[simp] lemma State.rev_piece : st.rev.piece = st.piece := rfl
@[simp] lemma State.rev_pos : st.rev.pos = st.pos := rfl
@[simp] lemma State.rev_vel : st.rev.vel = -st.vel := rfl
@[simp] lemma State.rev_rev : st.rev.rev = st := by cases st; simp [State.rev]
@[simp] lemma State.disp_zero : st.disp 0 = st := by cases st; simp [State.disp]
lemma State.disp_disp (w w' : ℂ) : (st.disp w).disp w' = st.disp (w + w') := by
  simp [State.disp, add_assoc]
end

namespace PolySystem

variable {ι : Type*} {S : PolySystem ι}

lemma hitTime_fwd (hW : S.WellFormed) (st : State ι) (hv : st.vel ≠ 0) {s : ℝ} (hs0 : 0 ≤ s)
    (hs : s < S.hitTime st) : S.hitTime (st.fwd s) = S.hitTime st - s := by
  refine hitTime_eq_of hW (st.fwd s) hv (by linarith) (fun t ht0 ht => ?_) ?_
  · have := mem_piece_of_lt_hitTime st (t := s + t) (by linarith) (by linarith)
    rwa [add_smul, ← add_assoc] at this
  · have := hitPoint_not_mem hW st hv
    rw [hitPoint_eq] at this
    show st.pos + s • st.vel + (S.hitTime st - s) • st.vel ∉ _
    rwa [add_assoc, ← add_smul, add_sub_cancel]

lemma hitPoint_fwd (hW : S.WellFormed) (st : State ι) (hv : st.vel ≠ 0) {s : ℝ} (hs0 : 0 ≤ s)
    (hs : s < S.hitTime st) : S.hitPoint (st.fwd s) = S.hitPoint st := by
  rw [hitPoint_eq, hitTime_fwd hW st hv hs0 hs, hitPoint_eq]
  show st.pos + s • st.vel + (S.hitTime st - s) • st.vel = _
  rw [add_assoc, ← add_smul, add_sub_cancel]

lemma avoidsMarked_fwd (hW : S.WellFormed) (st : State ι) (hv : st.vel ≠ 0) {s : ℝ}
    (hs0 : 0 ≤ s) (hs : s < S.hitTime st) (hav : S.AvoidsMarked st) :
    S.AvoidsMarked (st.fwd s) := by
  intro m hm t ht heq
  rw [hitTime_fwd hW st hv hs0 hs] at ht
  refine hav m hm (s + t) ⟨by linarith [ht.1], by linarith [ht.2]⟩ ?_
  rw [add_smul, ← add_assoc]
  exact heq

/-- Moving the base point forward inside the piece does not change the next step. -/
lemma step_fwd (hW : S.WellFormed) (st : State ι) (hv : st.vel ≠ 0) {s : ℝ} (hs0 : 0 ≤ s)
    (hs : s < S.hitTime st) (hreg : S.RegularHit st) : S.step (st.fwd s) = S.step st := by
  obtain ⟨hav, e, he, hp⟩ := hreg
  have hp' : S.hitPoint (st.fwd s) ∈ openSegment ℝ e.1 e.2 := by
    rwa [hitPoint_fwd hW st hv hs0 hs]
  rw [step_eq hW st hav he hp,
    step_eq hW (st.fwd s) (avoidsMarked_fwd hW st hv hs0 hs hav) he hp',
    hitPoint_fwd hW st hv hs0 hs]
  rfl

lemma hitTime_pos_of_mem (hW : S.WellFormed) (st : State ι) (hv : st.vel ≠ 0)
    (hmem : st.pos ∈ S.piece st.piece) : 0 < S.hitTime st := by
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.1 (hW.isOpen st.piece) st.pos hmem
  obtain ⟨s, hs0, -, hsρ⟩ := exists_small_time one_pos hρ st.vel
  refine lt_of_lt_of_le hs0 (le_hitTime hW st hv fun t ht0 ht => hball ?_)
  rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
  refine lt_of_le_of_lt ?_ hsρ
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos ht0, abs_of_pos hs0]
  gcongr

lemma hitTime_pos_of_entry (hW : S.WellFormed) (hL : S.LeftOriented) (st : State ι)
    (hv : st.vel ≠ 0) {e : ℂ × ℂ} (he : e ∈ S.sides st.piece)
    (hp : st.pos ∈ openSegment ℝ e.1 e.2) (hin : 0 < (st.vel / (e.2 - e.1)).im) :
    0 < S.hitTime st := by
  obtain ⟨ε, hε, hball⟩ := exists_ball_side hW hL he hp
  obtain ⟨s, hs0, -, hsε⟩ := exists_small_time one_pos hε st.vel
  refine lt_of_lt_of_le hs0 (le_hitTime hW st hv fun t ht0 ht => ?_)
  refine ((hball (t • st.vel) (lt_of_le_of_lt ?_ hsε)).1 ?_).1
  · rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos ht0,
      abs_of_pos hs0]
    gcongr
  · rw [im_smul_div]
    exact mul_pos ht0 hin

/-! ### Stability of a regular hit -/

/-- The core of the perturbation lemma. Suppose a state hits the open part of the side `e`
regularly, and `W` is a set of displacements for which an initial piece of the displaced
trajectories stays in the piece and off the marked points. Then every small displacement in `W`
hits the same side regularly, at an explicit time. -/
lemma perturb_core (hW : S.WellFormed) (hL : S.LeftOriented) (st : State ι) (hv : st.vel ≠ 0)
    {e : ℂ × ℂ} (he : e ∈ S.sides st.piece) (hp : S.hitPoint st ∈ openSegment ℝ e.1 e.2)
    (hav : S.AvoidsMarked st) (W : Set ℂ) {τ ε₀ : ℝ} (hτ : 0 < τ) (hτT : τ < S.hitTime st)
    (hε₀ : 0 < ε₀)
    (hcol : ∀ w ∈ W, ‖w‖ < ε₀ → ∀ t, 0 < t → t ≤ τ →
      st.pos + w + t • st.vel ∈ S.piece st.piece ∧ st.pos + w + t • st.vel ∉ S.marked st.piece) :
    ∃ ε > 0, ∀ w ∈ W, ‖w‖ < ε →
      S.hitTime (st.disp w) =
        S.hitTime st - (w / (e.2 - e.1)).im / (st.vel / (e.2 - e.1)).im ∧
      S.AvoidsMarked (st.disp w) ∧
      S.hitPoint (st.disp w) ∈ openSegment ℝ e.1 e.2 := by
  have hT0 : 0 < S.hitTime st := hτ.trans hτT
  have ha : (st.vel / (e.2 - e.1)).im < 0 := im_div_neg_of_exit hW hL st hT0 he hp
  have hd0 : e.2 - e.1 ≠ 0 := sub_ne_zero.2 (hW.side_ne _ e he).symm
  obtain ⟨ε₁, hε₁, hball⟩ := exists_ball_side hW hL he hp
  have hUopen : IsOpen (S.piece st.piece \ (S.marked st.piece : Set ℂ)) :=
    (hW.isOpen _).sdiff (S.marked st.piece).finite_toSet.isClosed
  obtain ⟨σ, hσ0, hσT, hσv⟩ : ∃ σ : ℝ, 0 < σ ∧ σ < S.hitTime st - τ ∧ σ * ‖st.vel‖ < ε₁ / 2 := by
    obtain ⟨σ, h1, h2, h3⟩ := exists_small_time (sub_pos.2 hτT) (half_pos hε₁) st.vel
    refine ⟨σ, h1, h2, ?_⟩
    rwa [norm_smul, Real.norm_eq_abs, abs_of_pos h1] at h3
  have hKc : IsCompact ((fun t : ℝ => st.pos + t • st.vel) '' Icc τ (S.hitTime st - σ)) :=
    isCompact_Icc.image (by fun_prop)
  have hKU : (fun t : ℝ => st.pos + t • st.vel) '' Icc τ (S.hitTime st - σ) ⊆
      S.piece st.piece \ (S.marked st.piece : Set ℂ) := by
    rintro _ ⟨t, ⟨ht1, ht2⟩, rfl⟩
    exact ⟨mem_piece_of_lt_hitTime st (by linarith) (by linarith),
      fun hm => hav _ hm t ⟨by linarith, by linarith⟩ rfl⟩
  obtain ⟨ε₂, hε₂, hthick⟩ := hKc.exists_thickening_subset_open hUopen hKU
  have hna : 0 < -(st.vel / (e.2 - e.1)).im := by linarith
  have hdn : 0 < ‖e.2 - e.1‖ := norm_pos_iff.2 hd0
  refine ⟨min ε₀ (min ε₂ (min (ε₁ / 2) (σ * (‖e.2 - e.1‖ * (-(st.vel / (e.2 - e.1)).im))))),
    lt_min hε₀ (lt_min hε₂ (lt_min (half_pos hε₁) (by positivity))), fun w hwW hw => ?_⟩
  have hw0 : ‖w‖ < ε₀ := lt_of_lt_of_le hw (min_le_left _ _)
  have hw2 : ‖w‖ < ε₂ := lt_of_lt_of_le hw ((min_le_right _ _).trans (min_le_left _ _))
  have hw1 : ‖w‖ < ε₁ / 2 :=
    lt_of_lt_of_le hw ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hw3 : ‖w‖ < σ * (‖e.2 - e.1‖ * (-(st.vel / (e.2 - e.1)).im)) :=
    lt_of_lt_of_le hw ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  obtain ⟨lam, hlamdef⟩ :
      ∃ lam : ℝ, lam = -((w / (e.2 - e.1)).im / (st.vel / (e.2 - e.1)).im) := ⟨_, rfl⟩
  have hlama : lam * (st.vel / (e.2 - e.1)).im = -(w / (e.2 - e.1)).im := by
    rw [hlamdef, neg_mul, div_mul_cancel₀ _ ha.ne]
  have hlam : |lam| < σ := by
    rw [hlamdef, abs_neg, abs_div, abs_of_neg ha, div_lt_iff₀ hna]
    calc |(w / (e.2 - e.1)).im| ≤ ‖w / (e.2 - e.1)‖ := Complex.abs_im_le_norm _
      _ = ‖w‖ / ‖e.2 - e.1‖ := norm_div _ _
      _ < σ * -(st.vel / (e.2 - e.1)).im := by
        rw [div_lt_iff₀ hdn]; linarith
  have hnear : ∀ t, S.hitTime st - σ < t → t ≤ S.hitTime st + lam →
      ‖w + (t - S.hitTime st) • st.vel‖ < ε₁ := by
    intro t ht1 ht2
    have habs : |t - S.hitTime st| < σ := abs_lt.2 ⟨by linarith, by linarith [(abs_lt.1 hlam).2]⟩
    calc ‖w + (t - S.hitTime st) • st.vel‖ ≤ ‖w‖ + ‖(t - S.hitTime st) • st.vel‖ :=
          norm_add_le _ _
      _ = ‖w‖ + |t - S.hitTime st| * ‖st.vel‖ := by rw [norm_smul, Real.norm_eq_abs]
      _ < ε₁ := by
        have := mul_le_mul_of_nonneg_right habs.le (norm_nonneg st.vel)
        linarith
  have hpt : ∀ t : ℝ, st.pos + w + t • st.vel =
      S.hitPoint st + (w + (t - S.hitTime st) • st.vel) := by
    intro t; rw [hitPoint_eq, sub_smul]; abel
  have him : ∀ t : ℝ, ((w + (t - S.hitTime st) • st.vel) / (e.2 - e.1)).im =
      (w / (e.2 - e.1)).im + (t - S.hitTime st) * (st.vel / (e.2 - e.1)).im := by
    intro t; rw [add_div, Complex.add_im, im_smul_div]
  have hin : ∀ t, 0 < t → t < S.hitTime st + lam →
      st.pos + w + t • st.vel ∈ S.piece st.piece ∧
        st.pos + w + t • st.vel ∉ S.marked st.piece := by
    intro t ht0 ht
    rcases le_or_gt t τ with h1 | h1
    · exact hcol w hwW hw0 t ht0 h1
    rcases le_or_gt t (S.hitTime st - σ) with h2 | h2
    · have hmem : st.pos + w + t • st.vel ∈ Metric.thickening ε₂
          ((fun t : ℝ => st.pos + t • st.vel) '' Icc τ (S.hitTime st - σ)) := by
        rw [Metric.mem_thickening_iff]
        refine ⟨st.pos + t • st.vel, ⟨t, ⟨h1.le, h2⟩, rfl⟩, ?_⟩
        have : st.pos + w + t • st.vel - (st.pos + t • st.vel) = w := by abel
        rw [dist_eq_norm, this]
        exact hw2
      exact hthick hmem
    · rw [hpt t]
      refine (hball _ (hnear t h2 ht.le)).1 ?_
      rw [him]
      have := mul_lt_mul_of_neg_right (show t - S.hitTime st < lam by linarith) ha
      linarith
  have hout : st.pos + w + (S.hitTime st + lam) • st.vel ∈ openSegment ℝ e.1 e.2 := by
    rw [hpt]
    refine (hball _ (hnear _ (by linarith [(abs_lt.1 hlam).1]) le_rfl)).2.2 ?_
    rw [him, add_sub_cancel_left, hlama, add_neg_cancel]
  have hTl : 0 < S.hitTime st + lam := by linarith [(abs_lt.1 hlam).1]
  have hhit : S.hitTime (st.disp w) = S.hitTime st + lam :=
    hitTime_eq_of hW (st.disp w) hv hTl (fun t ht0 ht => (hin t ht0 ht).1)
      (not_mem_piece_of_mem_segment hW he (openSegment_subset_segment ℝ _ _ hout))
  refine ⟨by rw [hhit, hlamdef]; ring, ?_, ?_⟩
  · intro m hm s hs heq
    rw [hhit] at hs
    rcases hs.2.lt_or_eq with h | h
    · exact (hin s hs.1 h).2 (by rw [← heq] at hm; exact hm)
    · rw [h] at heq
      refine not_mem_piece_of_mem_segment hW he (openSegment_subset_segment ℝ _ _ hout) ?_
      have : (st.disp w).pos + (S.hitTime st + lam) • (st.disp w).vel ∈ S.piece st.piece := by
        rw [heq]; exact hW.marked_subset _ hm
      exact this
  · rw [hitPoint_eq, hhit]
    exact hout

/-- The hit point of a displaced state, given its hit time. -/
lemma hitPoint_disp_of_hitTime (st : State ι) {e : ℂ × ℂ} (w : ℂ)
    (h : S.hitTime (st.disp w) =
      S.hitTime st - (w / (e.2 - e.1)).im / (st.vel / (e.2 - e.1)).im) :
    S.hitPoint (st.disp w) = S.hitPoint st +
      (w - ((w / (e.2 - e.1)).im / (st.vel / (e.2 - e.1)).im) • st.vel) := by
  rw [hitPoint_eq, h, hitPoint_eq]
  simp only [State.disp_pos, State.disp_vel, sub_smul]
  abel

/-- **Stability of a regular hit, interior base point.** -/
lemma perturb_interior (hW : S.WellFormed) (hL : S.LeftOriented) (st : State ι) (hv : st.vel ≠ 0)
    (hmem : st.pos ∈ S.piece st.piece) (hnm : st.pos ∉ S.marked st.piece)
    {e : ℂ × ℂ} (he : e ∈ S.sides st.piece) (hp : S.hitPoint st ∈ openSegment ℝ e.1 e.2)
    (hav : S.AvoidsMarked st) :
    ∃ ε > 0, ∀ w : ℂ, ‖w‖ < ε →
      (st.pos + w ∈ S.piece st.piece ∧ st.pos + w ∉ S.marked st.piece) ∧
      S.hitTime (st.disp w) =
        S.hitTime st - (w / (e.2 - e.1)).im / (st.vel / (e.2 - e.1)).im ∧
      S.AvoidsMarked (st.disp w) ∧
      S.hitPoint (st.disp w) ∈ openSegment ℝ e.1 e.2 := by
  have hUopen : IsOpen (S.piece st.piece \ (S.marked st.piece : Set ℂ)) :=
    (hW.isOpen _).sdiff (S.marked st.piece).finite_toSet.isClosed
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.1 hUopen st.pos ⟨hmem, hnm⟩
  have hT := hitTime_pos_of_mem hW st hv hmem
  obtain ⟨τ, hτ0, hτT, hτρ⟩ := exists_small_time hT (half_pos hρ) st.vel
  have hcol : ∀ w ∈ (Set.univ : Set ℂ), ‖w‖ < ρ / 2 → ∀ t, 0 < t → t ≤ τ →
      st.pos + w + t • st.vel ∈ S.piece st.piece ∧
        st.pos + w + t • st.vel ∉ S.marked st.piece := by
    intro w _ hw t ht0 ht
    refine hball ?_
    rw [Metric.mem_ball, dist_eq_norm, add_assoc, add_sub_cancel_left]
    have h1 : ‖t • st.vel‖ ≤ ‖τ • st.vel‖ := by
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos ht0,
        abs_of_pos hτ0]
      gcongr
    have := norm_add_le w (t • st.vel)
    linarith
  obtain ⟨ε, hε, h⟩ := perturb_core hW hL st hv he hp hav Set.univ hτ0 hτT (half_pos hρ) hcol
  refine ⟨min ε ρ, lt_min hε hρ, fun w hw => ⟨?_, h w (Set.mem_univ _) (lt_of_lt_of_le hw (min_le_left _ _))⟩⟩
  refine hball ?_
  rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
  exact lt_of_lt_of_le hw (min_le_right _ _)

/-- **Stability of a regular hit, base point on a side.** The displacement is along the side. -/
lemma perturb_entry (hW : S.WellFormed) (hL : S.LeftOriented) (st : State ι) (hv : st.vel ≠ 0)
    {e₀ : ℂ × ℂ} (he₀ : e₀ ∈ S.sides st.piece) (hp₀ : st.pos ∈ openSegment ℝ e₀.1 e₀.2)
    (hin : 0 < (st.vel / (e₀.2 - e₀.1)).im)
    {e : ℂ × ℂ} (he : e ∈ S.sides st.piece) (hp : S.hitPoint st ∈ openSegment ℝ e.1 e.2)
    (hav : S.AvoidsMarked st) :
    ∃ ε > 0, ∀ w : ℂ, (w / (e₀.2 - e₀.1)).im = 0 → ‖w‖ < ε →
      st.pos + w ∈ openSegment ℝ e₀.1 e₀.2 ∧
      S.hitTime (st.disp w) =
        S.hitTime st - (w / (e.2 - e.1)).im / (st.vel / (e.2 - e.1)).im ∧
      S.AvoidsMarked (st.disp w) ∧
      S.hitPoint (st.disp w) ∈ openSegment ℝ e.1 e.2 := by
  obtain ⟨ρ, hρ, hball⟩ := exists_ball_side hW hL he₀ hp₀
  have hT := hitTime_pos_of_entry hW hL st hv he₀ hp₀ hin
  obtain ⟨τ, hτ0, hτT, hτρ⟩ := exists_small_time hT (half_pos hρ) st.vel
  have hcol : ∀ w ∈ {w : ℂ | (w / (e₀.2 - e₀.1)).im = 0}, ‖w‖ < ρ / 2 → ∀ t, 0 < t → t ≤ τ →
      st.pos + w + t • st.vel ∈ S.piece st.piece ∧
        st.pos + w + t • st.vel ∉ S.marked st.piece := by
    intro w hwW hw t ht0 ht
    rw [add_assoc]
    refine (hball _ ?_).1 ?_
    · have h1 : ‖t • st.vel‖ ≤ ‖τ • st.vel‖ := by
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos ht0,
          abs_of_pos hτ0]
        gcongr
      have := norm_add_le w (t • st.vel)
      linarith
    · rw [add_div, Complex.add_im, hwW, zero_add, im_smul_div]
      exact mul_pos ht0 hin
  obtain ⟨ε, hε, h⟩ := perturb_core hW hL st hv he hp hav _ hτ0 hτT (half_pos hρ) hcol
  exact ⟨min ε ρ, lt_min hε hρ, fun w hw0 hw =>
    ⟨(hball w (lt_of_lt_of_le hw (min_le_right _ _))).2.2 hw0,
      h w hw0 (lt_of_lt_of_le hw (min_le_left _ _))⟩⟩

/-! ### Reversing a leg -/

/-- The reversal of a leg that starts on the boundary: it runs back to the starting point. -/
lemma hitTime_rev_leg (hW : S.WellFormed) (st : State ι) (hv : st.vel ≠ 0)
    (hT : 0 < S.hitTime st) (hpos : st.pos ∉ S.piece st.piece) :
    S.hitTime (⟨st.piece, S.hitPoint st, -st.vel⟩ : State ι) = S.hitTime st := by
  have key : ∀ t : ℝ, S.hitPoint st + t • -st.vel = st.pos + (S.hitTime st - t) • st.vel := by
    intro t; rw [hitPoint_eq, sub_smul, smul_neg]; abel
  refine hitTime_eq_of hW _ (neg_ne_zero.2 hv) hT (fun t ht0 ht => ?_) ?_
  · show S.hitPoint st + t • -st.vel ∈ _
    rw [key]
    exact mem_piece_of_lt_hitTime st (by linarith) (by linarith)
  · show S.hitPoint st + S.hitTime st • -st.vel ∉ _
    rwa [key, sub_self, zero_smul, add_zero]

lemma hitPoint_rev_leg (hW : S.WellFormed) (st : State ι) (hv : st.vel ≠ 0)
    (hT : 0 < S.hitTime st) (hpos : st.pos ∉ S.piece st.piece) :
    S.hitPoint (⟨st.piece, S.hitPoint st, -st.vel⟩ : State ι) = st.pos := by
  rw [hitPoint_eq, hitTime_rev_leg hW st hv hT hpos]
  show S.hitPoint st + S.hitTime st • -st.vel = st.pos
  rw [hitPoint_eq, smul_neg]; abel

lemma avoidsMarked_rev_leg (hW : S.WellFormed) (st : State ι) (hv : st.vel ≠ 0)
    (hT : 0 < S.hitTime st) (hpos : st.pos ∉ S.piece st.piece) (hav : S.AvoidsMarked st) :
    S.AvoidsMarked (⟨st.piece, S.hitPoint st, -st.vel⟩ : State ι) := by
  intro m hm t ht heq
  rw [hitTime_rev_leg hW st hv hT hpos] at ht
  have key : S.hitPoint st + t • -st.vel = st.pos + (S.hitTime st - t) • st.vel := by
    rw [hitPoint_eq, sub_smul, smul_neg]; abel
  have heq' : st.pos + (S.hitTime st - t) • st.vel = m := by rw [← key]; exact heq
  rcases ht.2.lt_or_eq with h | h
  · exact hav m hm (S.hitTime st - t) ⟨by linarith, by linarith [ht.1]⟩ heq'
  · rw [h, sub_self, zero_smul, add_zero] at heq'
    exact hpos (heq' ▸ hW.marked_subset _ hm)

end PolySystem

end RationalBilliards
