/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec14_Billiards.SlitLocalFiniteness

/-!
# Trajectories from corner to corner in a surface glued from polygons

`IsConn S c k x ℓ`: the trajectory of unit speed that leaves a corner in the state `c` crosses `k`
sides and then, in the state `x`, reaches a corner; `ℓ` is its length.  The system `S` is glued from
polygonal pieces along sides by translations, slits allowed (`IsGlued`), without marked points in
the pieces.

* `exists_states`: the states along the trajectory;
* `IsConn.reverse`: the reversed trajectory;
* `finite_isConn`: there are finitely many such trajectories of length at most `R`.

No `sorry`, no axiom.
-/

open Set

namespace RationalBilliards

namespace PolySystem

variable {ι : Type*} {S : PolySystem ι}

/-- (D) the trajectory of unit speed that leaves the corner `c.pos` of the piece `c.piece` in the
direction `c.vel`, into the piece, is in the state `x` after `k` crossings of open sides, and runs
from there to a corner; its length is `ℓ` -/
structure IsConn (S : PolySystem ι) (c : State ι) (k : ℕ) (x : State ι) (ℓ : ℝ) : Prop where
  norm : ‖c.vel‖ = 1
  start : c.pos ∈ S.obstacles c.piece
  enter : 0 < S.hitTime c
  orbit : S.orbit c k = some x
  stop : S.hitPoint x ∈ S.obstacles x.piece
  len : ℓ = ∑ l ∈ Finset.range (k + 1), S.segLength (S.orbit c l)

lemma avoidsMarked_of_empty (hM : ∀ i, S.marked i = ∅) (st : State ι) : S.AvoidsMarked st :=
  fun q hq => by simp [hM] at hq

/-- without marked points, the obstacles are the ends of the sides -/
lemma mem_obstacles_iff (hM : ∀ i, S.marked i = ∅) {i : ι} {p : ℂ} :
    p ∈ S.obstacles i ↔ ∃ e ∈ S.sides i, p = e.1 ∨ p = e.2 := by
  simp only [obstacles, hM, Finset.coe_empty, empty_union, mem_union, mem_image, Finset.mem_coe]
  constructor
  · rintro (⟨e, he, rfl⟩ | ⟨e, he, rfl⟩)
    · exact ⟨e, he, Or.inl rfl⟩
    · exact ⟨e, he, Or.inr rfl⟩
  · rintro ⟨e, he, rfl | rfl⟩
    · exact Or.inl ⟨e, he, rfl⟩
    · exact Or.inr ⟨e, he, rfl⟩

lemma obstacle_not_mem (hW : S.WellFormed) (hM : ∀ i, S.marked i = ∅) {i : ι} {p : ℂ}
    (h : p ∈ S.obstacles i) : p ∉ S.piece i := by
  obtain ⟨e, he, rfl | rfl⟩ := (mem_obstacles_iff hM).1 h
  · exact not_mem_piece_of_mem_segment hW he (left_mem_segment ℝ _ _)
  · exact not_mem_piece_of_mem_segment hW he (right_mem_segment ℝ _ _)

/-- a corner is not in the open part of a side -/
lemma obstacle_not_mem_side (hW : S.WellFormed) (hM : ∀ i, S.marked i = ∅) {i : ι} {p : ℂ}
    (h : p ∈ S.obstacles i) {e : ℂ × ℂ} (he : e ∈ S.sides i) : p ∉ openSegment ℝ e.1 e.2 := by
  intro hp
  obtain ⟨e', he', h'⟩ := (mem_obstacles_iff hM).1 h
  have h1 : p ∈ segment ℝ e'.1 e'.2 := by
    rcases h' with rfl | rfl
    · exact left_mem_segment ℝ _ _
    · exact right_mem_segment ℝ _ _
  by_cases hee : e = e'
  · subst hee
    have hne := hW.side_ne i e he
    rcases h' with rfl | rfl
    · exact hne (left_mem_openSegment_iff.1 hp)
    · exact hne (right_mem_openSegment_iff.1 hp)
  · exact disjoint_left.1 (hW.sides_disjoint i e he e' he' hee) hp h1

/-- a trajectory that ends in a corner does not go on -/
lemma step_eq_none_of_obstacle (hW : S.WellFormed) (hM : ∀ i, S.marked i = ∅) {x : State ι}
    (h : S.hitPoint x ∈ S.obstacles x.piece) : S.step x = none :=
  step_eq_none fun ⟨_, _, he, hp⟩ => obstacle_not_mem_side hW hM h he hp

lemma orbit_none_of_le {c : State ι} {j k : ℕ} (h : S.orbit c j = none) (hjk : j ≤ k) :
    S.orbit c k = none := by
  induction k, hjk using Nat.le_induction with
  | base => exact h
  | succ k _ ih => show (S.orbit c k).bind S.step = none; rw [ih]; rfl

/-- a trajectory ends in at most one corner -/
lemma orbit_end_unique (hW : S.WellFormed) (hM : ∀ i, S.marked i = ∅) {c x x' : State ι}
    {k k' : ℕ} (h : S.orbit c k = some x) (hx : S.hitPoint x ∈ S.obstacles x.piece)
    (h' : S.orbit c k' = some x') (hx' : S.hitPoint x' ∈ S.obstacles x'.piece) :
    k = k' ∧ x = x' := by
  have key : ∀ {x x' : State ι} {k k' : ℕ}, S.orbit c k = some x →
      S.hitPoint x ∈ S.obstacles x.piece → S.orbit c k' = some x' → k' ≤ k := by
    intro x x' k k' h hx h'
    by_contra hlt
    have h1 : S.orbit c (k + 1) = none := by
      show (S.orbit c k).bind S.step = none
      rw [h]; exact step_eq_none_of_obstacle hW hM hx
    rw [orbit_none_of_le h1 (by omega)] at h'
    cases h'
  obtain rfl : k = k' := le_antisymm (key h' hx' h) (key h hx h')
  exact ⟨rfl, Option.some.inj (h.symm.trans h')⟩

lemma IsConn.unique (hW : S.WellFormed) (hM : ∀ i, S.marked i = ∅) {c x x' : State ι}
    {k k' : ℕ} {ℓ ℓ' : ℝ} (h : S.IsConn c k x ℓ) (h' : S.IsConn c k' x' ℓ') :
    k = k' ∧ x = x' ∧ ℓ = ℓ' := by
  obtain ⟨rfl, rfl⟩ := orbit_end_unique hW hM h.orbit h.stop h'.orbit h'.stop
  exact ⟨rfl, rfl, h.len.trans h'.len.symm⟩

/-! ### The states along a trajectory -/

/-- **the states along a trajectory** that starts off the open piece: `y j` is the state after `j`
crossings, and `e j` the side crossed next -/
theorem exists_states (hS : S.IsGlued) {c x : State ι} {k : ℕ} (hT : 0 < S.hitTime c)
    (hc : c.pos ∉ S.piece c.piece) (hk : S.orbit c k = some x) :
    ∃ (y : ℕ → State ι) (e : ℕ → ℂ × ℂ), y 0 = c ∧ y k = x ∧
      (∀ j ≤ k, S.orbit c j = some (y j) ∧ (y j).vel = c.vel ∧ 0 < S.hitTime (y j) ∧
        (y j).pos ∉ S.piece (y j).piece) ∧
      ∀ j < k, e j ∈ S.sides (y j).piece ∧ S.hitPoint (y j) ∈ openSegment ℝ (e j).1 (e j).2 ∧
        y (j + 1) = S.cross (y j) (e j) ∧ S.IsEntryG (y (j + 1)) (S.glue (y j).piece (e j)) := by
  have hW := hS.wellFormed
  have hv : c.vel ≠ 0 := vel_ne_zero_of_hitTime hT hc
  have hsome : ∀ j ≤ k, ∃ y, S.orbit c j = some y := fun j hj => by
    cases h : S.orbit c j with
    | none => rw [orbit_none_of_le h hj] at hk; cases hk
    | some y => exact ⟨y, rfl⟩
  let y : ℕ → State ι := fun j => (S.orbit c j).getD c
  have hy : ∀ j ≤ k, S.orbit c j = some (y j) := fun j hj => by
    obtain ⟨z, hz⟩ := hsome j hj
    simp only [y, hz, Option.getD_some]
  have hstep : ∀ j < k, S.step (y j) = some (y (j + 1)) := fun j hj => by
    have h1 := hy (j + 1) hj
    change (S.orbit c j).bind S.step = _ at h1
    rw [hy j hj.le] at h1; exact h1
  have hex : ∀ j, ∃ e : ℂ × ℂ, j < k → e ∈ S.sides (y j).piece ∧
      S.hitPoint (y j) ∈ openSegment ℝ e.1 e.2 ∧ y (j + 1) = S.cross (y j) e := fun j => by
    by_cases hj : j < k
    · obtain ⟨hav, e, he, hp⟩ := regularHit_of_step_eq_some (hstep j hj)
      refine ⟨e, fun _ => ⟨he, hp, ?_⟩⟩
      have h1 := hstep j hj
      rw [PolySystem.step_eq hW _ hav he hp, hS.lin_eq _ _ he] at h1
      exact (Option.some.inj h1).symm
    · exact ⟨0, fun h => absurd h hj⟩
  choose e he using hex
  have hall : ∀ j ≤ k, (y j).vel = c.vel ∧ 0 < S.hitTime (y j) ∧
      (y j).pos ∉ S.piece (y j).piece := by
    intro j
    induction j with
    | zero => intro _; exact ⟨rfl, hT, hc⟩
    | succ j ih =>
      intro hj
      obtain ⟨h1, h2, -⟩ := ih (by omega)
      obtain ⟨a1, a2, a3⟩ := he j hj
      have h3 := cross_isEntryG hS h2 (by rw [h1]; exact hv) a1 a2
      rw [← a3] at h3
      exact ⟨by rw [a3]; exact h1, h3.hitTime_pos, h3.not_mem hW⟩
  refine ⟨y, e, rfl, Option.some.inj ((hy k le_rfl).symm.trans hk),
    fun j hj => ⟨hy j hj, hall j hj⟩, fun j hj => ?_⟩
  obtain ⟨a1, a2, a3⟩ := he j hj
  obtain ⟨h1, h2, -⟩ := hall j hj.le
  refine ⟨a1, a2, a3, ?_⟩
  rw [a3]; exact cross_isEntryG hS h2 (by rw [h1]; exact hv) a1 a2

/-! ### Reversal -/

/-- **crossing back**: the reversal of the state after a crossing leads to the reversal of the state
before it -/
lemma step_bar_cross (hS : S.IsGlued) (hM : ∀ i, S.marked i = ∅) {y : State ι} {e : ℂ × ℂ}
    (he : e ∈ S.sides y.piece)
    (h' : S.IsEntryG (S.cross y e) (S.glue y.piece e)) :
    S.step (S.bar (S.cross y e)) = some (S.bar y) := by
  have hW := hS.wellFormed
  have hhp : S.hitPoint (S.bar (S.cross y e)) = S.hitPoint y + S.shift y.piece e :=
    hitPoint_rev_leg hW _ (h'.vel_ne_zero hW) h'.hitTime_pos (h'.not_mem hW)
  have h1 : S.glue y.piece e ∈ S.sides (S.bar (S.cross y e)).piece := h'.mem
  rw [PolySystem.step_eq hW _ (avoidsMarked_of_empty hM _) h1 (by rw [hhp]; exact h'.pos),
    hS.lin_eq _ _ h1]
  congr 1
  refine State.ext (hS.next_next _ _ he) ?_ rfl
  show S.hitPoint (S.bar (S.cross y e)) + S.shift (S.next y.piece e)
    (e.2 + S.shift y.piece e, e.1 + S.shift y.piece e) = S.hitPoint y
  rw [hhp, hS.shift_glued _ _ he]; ring

/-- **the orbit of the reversed trajectory** -/
theorem orbit_bar (hS : S.IsGlued) (hM : ∀ i, S.marked i = ∅) {k : ℕ} {y : ℕ → State ι}
    {e : ℕ → ℂ × ℂ} (h : ∀ j < k, e j ∈ S.sides (y j).piece ∧
      S.hitPoint (y j) ∈ openSegment ℝ (e j).1 (e j).2 ∧ y (j + 1) = S.cross (y j) (e j) ∧
      S.IsEntryG (y (j + 1)) (S.glue (y j).piece (e j))) :
    ∀ j ≤ k, S.orbit (S.bar (y k)) j = some (S.bar (y (k - j))) := by
  intro j
  induction j with
  | zero => intro _; rfl
  | succ j ih =>
    intro hj
    show (S.orbit (S.bar (y k)) j).bind S.step = _
    rw [ih (by omega)]
    obtain ⟨a1, -, a3, a4⟩ := h (k - (j + 1)) (by omega)
    rw [show k - j = k - (j + 1) + 1 by omega]
    show S.step (S.bar (y (k - (j + 1) + 1))) = _
    rw [a3] at a4 ⊢
    exact step_bar_cross hS hM a1 a4

lemma bar_bar (hW : S.WellFormed) {y : State ι} (hT : 0 < S.hitTime y)
    (hy : y.pos ∉ S.piece y.piece) : S.bar (S.bar y) = y :=
  State.ext rfl (hitPoint_rev_leg hW y (vel_ne_zero_of_hitTime hT hy) hT hy) (neg_neg _)

/-- **the reversed trajectory** from corner to corner has the same length and the same number of
crossings -/
theorem IsConn.reverse (hS : S.IsGlued) (hM : ∀ i, S.marked i = ∅) {c x : State ι} {k : ℕ} {ℓ : ℝ}
    (h : S.IsConn c k x ℓ) : S.IsConn (S.bar x) k (S.bar c) ℓ := by
  have hW := hS.wellFormed
  have hc := obstacle_not_mem hW hM h.start
  obtain ⟨y, e, h0, hkx, hy, he⟩ := exists_states hS h.enter hc h.orbit
  have horb := orbit_bar hS hM he
  have hT : ∀ j ≤ k, S.hitTime (S.bar (y j)) = S.hitTime (y j) := fun j hj => by
    obtain ⟨-, -, a1, a2⟩ := hy j hj
    exact hitTime_rev_leg hW _ (vel_ne_zero_of_hitTime a1 a2) a1 a2
  obtain ⟨-, b1, b2, b3⟩ := hy k le_rfl
  rw [hkx] at horb b1 b2 b3
  refine ⟨?_, h.stop, ?_, ?_, ?_, ?_⟩
  · show ‖-x.vel‖ = 1
    rw [norm_neg, b1]; exact h.norm
  · have := hT k le_rfl
    rw [hkx] at this; rw [this]; exact b2
  · have := horb k le_rfl
    rwa [Nat.sub_self, h0] at this
  · show S.hitPoint (S.bar c) ∈ S.obstacles c.piece
    rw [show S.hitPoint (S.bar c) = c.pos from
      hitPoint_rev_leg hW c (vel_ne_zero_of_hitTime h.enter hc) h.enter hc]
    exact h.start
  · rw [h.len, ← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj' : j ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
    rw [show k + 1 - 1 - j = k - j by omega, horb j hj', (hy (k - j) (by omega)).1]
    show S.hitTime _ * ‖_‖ = S.hitTime _ * ‖-(y (k - j)).vel‖
    rw [hT _ (by omega), norm_neg]

/-! ### Finitely many trajectories of bounded length -/

/-- **among `D + 1` consecutive legs of a trajectory, one has length at least `δ`** -/
theorem exists_long_leg_run [Finite ι] (hS : S.IsGlued) :
    ∃ δ > 0, ∃ D : ℕ, ∀ γ : ℕ → State ι, ‖(γ 0).vel‖ = 1 →
      (∀ j ≤ D, ∃ e e', S.IsLegG (γ j) e e' ∧ γ (j + 1) = S.cross (γ j) e') →
      ∃ j ≤ D, δ ≤ S.hitTime (γ j) := by
  classical
  have hW := hS.wellFormed
  cases nonempty_fintype ι
  obtain ⟨ε₁, hε₁, hside⟩ := exists_half_side hW
  obtain ⟨δ, hδ, hclose⟩ := exists_delta hW hε₁
  let Dset : Finset ℂ := Finset.univ.biUnion fun i : ι =>
    (S.sides i).image (fun e => e.2 - e.1) ∪ (S.sides i).image (fun e => e.1 - e.2)
  refine ⟨δ, hδ, Dset.card, fun γ hu hlegs => ?_⟩
  by_contra hcon
  push Not at hcon
  choose! e e' hlegs using hlegs
  have hleg : ∀ j ≤ Dset.card, S.IsLegG (γ j) (e j) (e' j) := fun j hj => (hlegs j hj).1
  have hnext : ∀ j ≤ Dset.card, γ (j + 1) = S.cross (γ j) (e' j) := fun j hj => (hlegs j hj).2
  set u := (γ 0).vel with hudef
  have hvel : ∀ j ≤ Dset.card, (γ j).vel = u := by
    intro j
    induction j with
    | zero => intro _; rfl
    | succ j ih => intro hj; rw [hnext j (by omega)]; exact ih (by omega)
  have hunit : ∀ j ≤ Dset.card, ‖(γ j).vel‖ = 1 := fun j hj => by rw [hvel j hj]; exact hu
  have hglue : ∀ j, j + 1 ≤ Dset.card → e (j + 1) = S.glue (γ j).piece (e' j) := by
    intro j hj
    have h1 := (hleg j (by omega)).cross_entry hS
    rw [← hnext j (by omega)] at h1
    exact (hleg (j + 1) hj).entry.unique hW h1
  let T : ℕ → ℝ := fun j => ∑ i ∈ Finset.range j, S.hitTime (γ i)
  have hTsucc : ∀ j, T (j + 1) = T j + S.hitTime (γ j) := fun j => Finset.sum_range_succ _ j
  have hTlt : ∀ x y, x < y → y ≤ Dset.card → T x < T y := by
    intro x y hxy
    induction y, hxy using Nat.le_induction with
    | base =>
      intro hy
      rw [hTsucc]; linarith [(hleg x (by omega)).entry.hitTime_pos]
    | succ y hxy ih =>
      intro hy
      rw [hTsucc]; linarith [(hleg y (by omega)).entry.hitTime_pos, ih (by omega)]
  obtain ⟨p0, hp0, -, hp0d, -⟩ :=
    short_legG hS hclose (hleg 0 (Nat.zero_le _)) (hunit 0 (Nat.zero_le _)) (hcon 0 (Nat.zero_le _))
  -- the corner is the same vertex along the run
  have hanchor : ∀ j, j ≤ Dset.card → ∃ p, (p = (e j).1 ∨ p = (e j).2) ∧
      dist (γ j).pos p < ε₁ ∧ (γ j).pos - p = (γ 0).pos - p0 + T j • u := by
    intro j
    induction j with
    | zero =>
      intro _
      refine ⟨p0, hp0, hp0d, ?_⟩
      have : T 0 = 0 := Finset.sum_range_zero _
      rw [this, zero_smul, add_zero]
    | succ j ih =>
      intro hj
      have hj' : j ≤ Dset.card := by omega
      obtain ⟨p, hp, hpd, hpu⟩ := ih hj'
      obtain ⟨q, hq, hq', hqd, hqh⟩ :=
        short_legG hS hclose (hleg j hj') (hunit j hj') (hcon j hj')
      have hqp : q = p := by
        by_contra hne
        have hlen := hside _ _ (hleg j hj').entry.mem
        have h12 : dist (e j).1 (e j).2 ≤ dist (γ j).pos p + dist (γ j).pos q := by
          rcases hp with hp | hp <;> rcases hq with hq | hq
          · exact absurd (hq.trans hp.symm) hne
          · rw [hp, hq, dist_comm (γ j).pos (e j).1]
            exact dist_triangle _ _ _
          · rw [hp, hq, add_comm, dist_comm (γ j).pos (e j).1]
            exact dist_triangle _ _ _
          · exact absurd (hq.trans hp.symm) hne
        linarith
      subst hqp
      refine ⟨q + S.shift (γ j).piece (e' j), ?_, ?_, ?_⟩
      · rw [hglue j hj]
        rcases hq' with h | h
        · right; rw [h]; rfl
        · left; rw [h]; rfl
      · rw [hnext j hj']
        show dist (S.hitPoint (γ j) + S.shift (γ j).piece (e' j))
          (q + S.shift (γ j).piece (e' j)) < ε₁
        rw [dist_add_right]; exact hqh
      · rw [hnext j hj', hTsucc, add_smul]
        show S.hitPoint (γ j) + S.shift (γ j).piece (e' j) - (q + S.shift (γ j).piece (e' j)) = _
        have hh : S.hitPoint (γ j) = (γ j).pos + S.hitTime (γ j) • u := by
          rw [← hvel j hj']; rfl
        rw [hh]
        calc (γ j).pos + S.hitTime (γ j) • u + S.shift (γ j).piece (e' j) -
              (q + S.shift (γ j).piece (e' j))
            = ((γ j).pos - q) + S.hitTime (γ j) • u := by abel
          _ = _ := by rw [hpu]; abel
  -- the directions of the sides crossed
  have hdir : ∀ j, j ≤ Dset.card → ∃ d : ℂ, ∃ θ : ℝ, d ∈ Dset ∧
      (γ 0).pos - p0 + T j • u = θ • d ∧ (u / d).im ≠ 0 := by
    intro j hj
    obtain ⟨p, hp, -, hpu⟩ := hanchor j hj
    obtain ⟨d, θ, hd, hθ, him⟩ := (hleg j hj).entry.exists_dir hW hp
    refine ⟨d, θ, ?_, by rw [← hpu]; exact hθ, by rw [← hvel j hj]; exact him⟩
    refine Finset.mem_biUnion.2 ⟨(γ j).piece, Finset.mem_univ _, Finset.mem_union.2 ?_⟩
    rcases hd with h | h
    · exact Or.inl (Finset.mem_image.2 ⟨e j, (hleg j hj).entry.mem, h.symm⟩)
    · exact Or.inr (Finset.mem_image.2 ⟨e j, (hleg j hj).entry.mem, h.symm⟩)
  choose! d θ hd using hdir
  have key : ∀ x y, x < y → y ≤ Dset.card → d x = d y → False := by
    intro x y hlt hy hdd
    have hx : x ≤ Dset.card := by omega
    have h1 := (hd x hx).2.1
    have h2 := (hd y hy).2.1
    rw [← hdd] at h2
    exact (hd x hx).2.2 (im_div_eq_zero_of_two (hTlt _ _ hlt hy) h1 h2)
  obtain ⟨x, hx, y, hy, hxy, hdxy⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    (s := Finset.range (Dset.card + 1)) (t := Dset) (f := d) (by simp)
    (fun a ha => (hd a (Finset.mem_range_succ_iff.1 ha)).1)
  rcases lt_or_gt_of_ne hxy with h | h
  · exact key x y h (Finset.mem_range_succ_iff.1 hy) hdxy
  · exact key y x h (Finset.mem_range_succ_iff.1 hx) hdxy.symm

/-- **the number of crossings is bounded by the length** -/
theorem exists_crossing_bound_run [Finite ι] (hS : S.IsGlued) (hM : ∀ i, S.marked i = ∅) (R : ℝ) :
    ∃ N : ℕ, ∀ (c x : State ι) (k : ℕ), 0 < S.hitTime c → c.pos ∉ S.piece c.piece → ‖c.vel‖ = 1 →
      S.orbit c k = some x →
      ∑ l ∈ Finset.range (k + 1), S.segLength (S.orbit c l) ≤ R → k ≤ N := by
  obtain ⟨δ, hδ, D, hlong⟩ := exists_long_leg_run hS
  obtain ⟨q, hq⟩ := exists_nat_gt (R / δ)
  rw [div_lt_iff₀ hδ] at hq
  refine ⟨q * (D + 1), fun c x k hT hc hu hk hR => ?_⟩
  by_contra hcon
  rw [not_le] at hcon
  obtain ⟨y, e, h0, hkx, hy, he⟩ := exists_states hS hT hc hk
  have hseg : ∀ l ≤ k, S.segLength (S.orbit c l) = S.hitTime (y l) := fun l hl => by
    obtain ⟨a1, a2, -⟩ := hy l hl
    rw [a1]
    show S.hitTime _ * ‖(y l).vel‖ = _
    rw [a2, hu, mul_one]
  have hblock : ∀ r ≤ q, (r : ℝ) * δ ≤ ∑ l ∈ Finset.range (r * (D + 1)), S.hitTime (y (1 + l)) := by
    intro r
    induction r with
    | zero => simp
    | succ r ih =>
      intro hr
      rw [Nat.succ_mul, Finset.sum_range_add]
      have hr' : (r + 1) * (D + 1) ≤ q * (D + 1) := Nat.mul_le_mul_right _ hr
      rw [Nat.succ_mul] at hr'
      have hb : ∀ j ≤ D, 1 + (r * (D + 1) + j) ≤ k := fun j hj => by omega
      obtain ⟨j, hj, hjδ⟩ := hlong (fun j => y (1 + (r * (D + 1) + j)))
        (by rw [(hy _ (hb 0 (Nat.zero_le _))).2.1]; exact hu) (fun j hj => by
          obtain ⟨-, -, -, a4⟩ := he (r * (D + 1) + j) (by omega)
          obtain ⟨b1, b2, b3, -⟩ := he (1 + (r * (D + 1) + j)) (by omega)
          rw [add_comm _ 1] at a4
          exact ⟨_, _, ⟨a4, avoidsMarked_of_empty hM _, b1, b2⟩, b3⟩)
      have : δ ≤ ∑ l ∈ Finset.range (D + 1), S.hitTime (y (1 + (r * (D + 1) + l))) :=
        hjδ.trans (Finset.single_le_sum (f := fun l => S.hitTime (y (1 + (r * (D + 1) + l))))
          (fun l hl => (hy _ (hb l (Nat.lt_succ_iff.1 (Finset.mem_range.1 hl)))).2.2.1.le)
          (Finset.mem_range_succ_iff.2 hj))
      push_cast
      linarith [ih (by omega)]
  have h1 := hblock q le_rfl
  have h2 : ∑ l ∈ Finset.range (q * (D + 1)), S.hitTime (y (1 + l)) ≤
      ∑ l ∈ Finset.range (k + 1), S.segLength (S.orbit c l) := by
    rw [Finset.sum_congr rfl fun l hl => hseg l (Nat.lt_succ_iff.1 (Finset.mem_range.1 hl)),
      Finset.sum_range_succ' _ k]
    have h3 : ∑ l ∈ Finset.range (q * (D + 1)), S.hitTime (y (1 + l)) ≤
        ∑ l ∈ Finset.range k, S.hitTime (y (l + 1)) := by
      simp only [add_comm 1]
      refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hcon.le) fun l hl _ => ?_
      exact (hy _ (Finset.mem_range.1 hl)).2.2.1.le
    linarith [(hy 0 (Nat.zero_le _)).2.2.1]
  linarith

/-- **holonomy**: the displacement of a trajectory is the difference of its ends minus the sum of
the gluing translations -/
lemma exists_shifts (hS : S.IsGlued) {c x : State ι} {k : ℕ} (hT : 0 < S.hitTime c)
    (hc : c.pos ∉ S.piece c.piece) (hu : ‖c.vel‖ = 1) (hk : S.orbit c k = some x) {N : ℕ}
    (hN : k ≤ N) : ∃ σ ∈ sumsUpTo S.shiftSet N,
      S.hitPoint x =
        c.pos + (∑ l ∈ Finset.range (k + 1), S.segLength (S.orbit c l)) • c.vel + σ := by
  have hmono : ∀ {A : Set ℂ} {m n : ℕ}, m ≤ n → sumsUpTo A m ⊆ sumsUpTo A n := by
    intro A m n h
    induction n, h using Nat.le_induction with
    | base => exact Subset.rfl
    | succ n _ ih => exact ih.trans fun z hz => Or.inl hz
  obtain ⟨y, e, h0, hkx, hy, he⟩ := exists_states hS hT hc hk
  have hseg : ∀ l ≤ k, S.segLength (S.orbit c l) = S.hitTime (y l) := fun l hl => by
    obtain ⟨a1, a2, -⟩ := hy l hl
    rw [a1]
    show S.hitTime _ * ‖(y l).vel‖ = _
    rw [a2, hu, mul_one]
  have key : ∀ j ≤ k, ∃ σ ∈ sumsUpTo S.shiftSet j, S.hitPoint (y j) =
      c.pos + (∑ l ∈ Finset.range (j + 1), S.segLength (S.orbit c l)) • c.vel + σ := by
    intro j
    induction j with
    | zero =>
      intro hj
      refine ⟨0, mem_singleton _, ?_⟩
      rw [Finset.sum_range_one, hseg 0 hj, h0, add_zero]; rfl
    | succ j ih =>
      intro hj
      obtain ⟨σ, hσ, h1⟩ := ih (by omega)
      obtain ⟨a1, -, a3, -⟩ := he j hj
      refine ⟨σ + S.shift (y j).piece (e j), Or.inr ⟨σ, hσ, _,
        mem_iUnion.2 ⟨(y j).piece, _, a1, rfl⟩, rfl⟩, ?_⟩
      rw [Finset.sum_range_succ, hseg _ hj, hitPoint_eq, (hy _ hj).2.1]
      have h2 : (y (j + 1)).pos = S.hitPoint (y j) + S.shift (y j).piece (e j) := by rw [a3]; rfl
      rw [h2, h1]; module
  obtain ⟨σ, hσ, h⟩ := key k le_rfl
  exact ⟨σ, hmono hN hσ, by rw [← hkx]; exact h⟩

/-- **there are finitely many trajectories from corner to corner of length at most `R`** -/
theorem finite_isConn [Finite ι] (hS : S.IsGlued) (hM : ∀ i, S.marked i = ∅) (R : ℝ) :
    {c : State ι | ∃ k x ℓ, S.IsConn c k x ℓ ∧ ℓ ≤ R}.Finite := by
  have hW := hS.wellFormed
  obtain ⟨N, hN⟩ := exists_crossing_bound_run hS hM R
  have hO : (⋃ i, S.obstacles i).Finite := finite_iUnion fun i => S.finite_obstacles i
  have hfin : ((univ : Set ι) ×ˢ (⋃ i, S.obstacles i) ×ˢ (⋃ i, S.obstacles i) ×ˢ
      sumsUpTo S.shiftSet N).Finite :=
    finite_univ.prod (hO.prod (hO.prod (sumsUpTo_finite S.finite_shiftSet N)))
  refine (hfin.image fun t : ι × ℂ × ℂ × ℂ => (⟨t.1, t.2.1, ((‖t.2.2.1 - t.2.1 - t.2.2.2‖⁻¹ : ℝ) •
    (t.2.2.1 - t.2.1 - t.2.2.2))⟩ : State ι)).subset ?_
  rintro c ⟨k, x, ℓ, h, hR⟩
  have hc := obstacle_not_mem hW hM h.start
  have hk := hN c x k h.enter hc h.norm h.orbit (by rw [← h.len]; exact hR)
  obtain ⟨σ, hσ, h1⟩ := exists_shifts hS h.enter hc h.norm h.orbit hk
  rw [← h.len] at h1
  have hℓ : 0 < ℓ := by
    rw [h.len, Finset.sum_range_succ']
    have h2 : 0 ≤ ∑ l ∈ Finset.range k, S.segLength (S.orbit c (l + 1)) :=
      Finset.sum_nonneg fun l _ => by
        cases S.orbit c (l + 1) with
        | none => exact le_rfl
        | some b =>
          exact mul_nonneg (Real.sInf_nonneg fun _ ht => ht.1.le) (norm_nonneg _)
    have h3 : S.segLength (S.orbit c 0) = S.hitTime c := by
      show S.hitTime c * ‖c.vel‖ = _; rw [h.norm, mul_one]
    rw [h3]; linarith [h.enter]
  refine ⟨(c.piece, c.pos, S.hitPoint x, σ), ⟨mem_univ _, mem_iUnion.2 ⟨_, h.start⟩,
    mem_iUnion.2 ⟨_, h.stop⟩, hσ⟩, ?_⟩
  have h2 : S.hitPoint x - c.pos - σ = ℓ • c.vel := by rw [h1]; abel
  refine State.ext rfl rfl ?_
  show (‖S.hitPoint x - c.pos - σ‖⁻¹ : ℝ) • (S.hitPoint x - c.pos - σ) = c.vel
  rw [h2, norm_smul, h.norm, mul_one, Real.norm_of_nonneg hℓ.le, smul_smul,
    inv_mul_cancel₀ hℓ.ne', one_smul]

end PolySystem

end RationalBilliards
