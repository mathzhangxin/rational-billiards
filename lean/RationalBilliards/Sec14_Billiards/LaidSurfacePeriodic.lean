/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec14_Billiards.LaidSurface

/-!
# Periodic states and closed geodesics on a surface glued from pieces, slits allowed

For `H : Laid P α s` (`Sec14_Billiards/LaidSurface.lean`):

* `Laid.On.unbounded`: the crossing times of the orbit along a geodesic are unbounded;
* `Laid.On.periodic_of_closed`: a state on a closed geodesic is periodic;
* `Laid.On.isLeast`: the primitive length of a periodic state is the least period of its geodesic;
* `Laid.exists_geo`: a periodic state lies on a closed geodesic.
-/

open Set Filter Topology Metric Dynamics Function
open scoped Manifold

namespace RationalBilliards
namespace Sat18Cnt

open PolySystem Sat18

/-- (D) the time of the `k`-th crossing -/
noncomputable def tm {ι : Type*} (P : PolySystem ι) (a : State ι) : ℕ → ℝ
  | 0 => 0
  | k + 1 => tm P a k + (P.orbit a k).elim 0 P.hitTime

variable {S₀ : Type} [TopologicalSpace S₀] [T2Space S₀] [CompactSpace S₀] [ConnectedSpace S₀]
  [bc : ChartedSpace ℂ S₀] [IsManifold 𝓘(ℝ, ℂ) ((⊤ : ℕ∞) : WithTop ℕ∞) S₀] {m : ℕ}
  {p₀ : Fin m → S₀} {κ : Fin m → ℕ} {α : TranslationStructure S₀ p₀ κ} {s : ℝ} {ι : Type*}
  {P : PolySystem ι}

namespace Laid

variable {H : Laid P α s} {γ : ℝ → S₀} {u : ℂ} {T : ℝ} {a b : State ι}

/-- the free states on the geodesic at one time are equal -/
lemma On.eq_of (h : H.On γ u T a) (h' : H.On γ u T b) : a = b := by
  obtain ⟨h1, h2⟩ := H.inj _ _ _ ⟨h.mem, h.notMem⟩ _ ⟨h'.mem, h'.notMem⟩ (h.eq.symm.trans h'.eq)
  exact State.ext h1 h2 (h.vel.trans h'.vel.symm)

/-- **the whole orbit runs along the geodesic** -/
theorem On.orbit_on (hγ : Sat18.IsGeo α γ (s • u)) (hu : u ≠ 0) (h : H.On γ u T a) (k : ℕ) :
    ∃ b, P.orbit a (k + 1) = some b ∧ H.OnB γ u (T + tm P a (k + 1)) b := by
  induction k with
  | zero =>
    obtain ⟨-, -, -, b, hb, hB⟩ := h.leg hγ hu
    refine ⟨b, hb, ?_⟩
    have : tm P a (0 + 1) = P.hitTime a := by simp [tm, PolySystem.orbit]
    rw [this]; exact hB
  | succ k ih =>
    obtain ⟨b, hb, hB⟩ := ih
    obtain ⟨-, -, -, b', hb', hB'⟩ := hB.leg hγ hu
    refine ⟨b', ?_, ?_⟩
    · show (P.orbit a (k + 1)).bind P.step = _
      rw [hb]; exact hb'
    · have : tm P a (k + 1 + 1) = tm P a (k + 1) + P.hitTime b := by
        rw [tm, hb]; rfl
      rw [this, ← add_assoc]; exact hB'

lemma On.tm_succ (hγ : Sat18.IsGeo α γ (s • u)) (hu : u ≠ 0) (h : H.On γ u T a) (k : ℕ) :
    ∃ b, P.orbit a k = some b ∧ b.vel = u ∧ tm P a (k + 1) = tm P a k + P.hitTime b ∧
      0 < P.hitTime b := by
  cases k with
  | zero => exact ⟨a, rfl, h.vel, rfl, (h.leg hγ hu).1⟩
  | succ k =>
    obtain ⟨b, hb, hB⟩ := h.orbit_on hγ hu k
    exact ⟨b, hb, hB.vel, by rw [tm, hb]; rfl, (hB.leg hγ hu).1⟩

lemma On.strictMono (hγ : Sat18.IsGeo α γ (s • u)) (hu : u ≠ 0) (h : H.On γ u T a) :
    StrictMono (tm P a) := strictMono_nat_of_lt_succ fun k => by
  obtain ⟨b, -, -, h1, h2⟩ := h.tm_succ hγ hu k
  rw [h1]; linarith

/-- near every time the flow runs in one piece up to that time -/
lemma near_time (hγ : Sat18.IsGeo α γ (s • u)) (hu : u ≠ 0) (τ : ℝ) : ∃ ε > 0, ∀ t, -ε < t → t < 0 →
    ∀ c : State ι, H.On γ u (τ + t) c → ∀ r, 0 ≤ r → r < -t →
      c.pos + r • u ∈ P.piece c.piece := by
  have hW := H.glued.wellFormed
  have hun := norm_pos_iff.2 hu
  rcases H.surj _ (hγ τ).avoid with ⟨i, z, hz, hx⟩ | ⟨i, e, p, u₁, ε, D, hD, hx⟩
  · obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 (H.flat i).isOpen z hz
    have hin : ∀ t ∈ Ioo (-(ε / ‖u‖)) (ε / ‖u‖), z + t • u ∈ P.piece i \ P.marked i := fun t ht =>
      hb (by
        rw [mem_ball_iff_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
        exact (lt_div_iff₀ hun).1 (abs_lt.2 ht))
    have hpos : 0 < ε / ‖u‖ := div_pos hε hun
    have key := (H.flat i).follow hγ (T := τ) hin (t₀ := 0) ⟨by linarith, hpos⟩
      (by simpa using hx.symm)
    refine ⟨ε / ‖u‖, hpos, fun t h1 h2 c hc r hr hrt => ?_⟩
    obtain ⟨h3, h4⟩ := H.inj _ _ _ ⟨hc.mem, hc.notMem⟩ _ (hin t ⟨h1, by linarith⟩)
      (hc.eq.symm.trans (key t ⟨h1, by linarith⟩))
    rw [h4, h3, add_assoc, ← add_smul]
    exact (hin (t + r) ⟨by linarith, by linarith⟩).1
  · obtain ⟨ε₄, hε₄, hline⟩ := line_mem_side (hW.side_ne i e hD.mem) hD.mem_side
    set η := min (ε / ‖u‖) (ε₄ / ‖u‖) with hη
    have hpos : 0 < η := lt_min (div_pos hD.pos hun) (div_pos hε₄ hun)
    have hsm : ∀ t : ℝ, |t| < η → ‖t • u‖ < ε ∧ ‖t • u‖ < ε₄ := fun t ht => by
      rw [norm_smul, Real.norm_eq_abs]
      exact ⟨(lt_div_iff₀ hun).1 (ht.trans_le (min_le_left _ _)),
        (lt_div_iff₀ hun).1 (ht.trans_le (min_le_right _ _))⟩
    have key := hD.flat.follow hγ (T := τ) (w := 0) (a := -η) (b := η) (t₀ := 0) (fun t ht => by
      rw [zero_add, mem_ball_zero_iff]; exact (hsm t (abs_lt.2 ht)).1) ⟨by linarith, hpos⟩
      (by simpa using hx.symm)
    simp only [zero_add] at key
    refine ⟨η, hpos, fun t h1 h2 c hc r hr hrt => ?_⟩
    have ht : |t| < η := abs_lt.2 ⟨h1, by linarith⟩
    have hk := hc.eq.symm.trans (key t ⟨h1, by linarith⟩)
    have hfree : c.pos ∈ P.piece c.piece \ P.marked c.piece := ⟨hc.mem, hc.notMem⟩
    have him : ∀ t : ℝ, ((t • u) / (e.2 - e.1)).im * (u₁ / (e.2 - e.1)).im =
        t * ((u / (e.2 - e.1)).im * (u₁ / (e.2 - e.1)).im) := fun t => by
      rw [im_smul_div]; ring
    have htr : |t + r| < η := abs_lt.2 ⟨by linarith, by linarith⟩
    rcases lt_trichotomy ((u / (e.2 - e.1)).im * (u₁ / (e.2 - e.1)).im) 0 with hσ | hσ | hσ
    · obtain ⟨a1, a2, a3⟩ := hD.right (t • u) (hsm t ht).1 (by rw [him]; nlinarith)
      obtain ⟨h3, h4⟩ := H.inj _ _ _ hfree _ ⟨a1, a2⟩ (hk.trans a3)
      rw [h4, h3, add_assoc, ← add_smul]
      exact (hD.right _ (hsm _ htr).1 (by rw [him]; nlinarith)).1
    · -- parallel to the side: no free state is there
      exfalso
      have hu0 : (u / (e.2 - e.1)).im = 0 := (mul_eq_zero.1 hσ).resolve_right hD.ne
      obtain ⟨ε₅, hε₅, hy⟩ := (H.flat c.piece).eq_near hD.flat hfree
        (w' := t • u) (by rw [mem_ball_zero_iff]; exact (hsm t ht).1) hk
      have hn1 : 0 < ‖u₁‖ := norm_pos_iff.2 fun h0 => hD.ne (by rw [h0]; simp)
      set δ := min ε₅ (ε - ‖t • u‖) / (2 * ‖u₁‖) with hδ
      have hm : 0 < min ε₅ (ε - ‖t • u‖) := lt_min hε₅ (by linarith [(hsm t ht).1])
      have hδ0 : 0 < δ := by positivity
      have hyn : ‖(-δ) • u₁‖ < min ε₅ (ε - ‖t • u‖) := by
        rw [norm_smul, norm_neg, Real.norm_of_nonneg hδ0.le, hδ]
        rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
        nlinarith
      obtain ⟨b1, -, b3⟩ := hy _ (hyn.trans_le (min_le_left _ _))
      obtain ⟨a1, a2, a3⟩ := hD.left (t • u + (-δ) • u₁)
        ((norm_add_le _ _).trans_lt (by linarith [hyn.trans_le (min_le_right ε₅ (ε - ‖t • u‖))]))
        (by
          rw [add_div, Complex.add_im, im_smul_div, im_smul_div, hu0, mul_zero, zero_add]
          have : 0 < (u₁ / (e.2 - e.1)).im ^ 2 := by have := hD.ne; positivity
          nlinarith)
      obtain ⟨h3, h4⟩ := H.inj _ _ _ b1 _ ⟨a1, a2⟩ (b3.trans a3)
      have h5 : c.pos = p + t • u := by linear_combination h4
      have h6 := hline (t • u) (hsm t ht).2 (by rw [im_smul_div, hu0, mul_zero])
      refine not_mem_piece_of_mem_segment hW hD.mem (openSegment_subset_segment ℝ _ _ h6) ?_
      rw [← h5, ← h3]; exact hc.mem
    · obtain ⟨a1, a2, a3⟩ := hD.left (t • u) (hsm t ht).1 (by rw [him]; nlinarith)
      obtain ⟨h3, h4⟩ := H.inj _ _ _ hfree _ ⟨a1, a2⟩ (hk.trans a3)
      rw [h4, h3, add_assoc, ← add_smul]
      exact (hD.left _ (hsm _ htr).1 (by rw [him]; nlinarith)).1

/-- **the crossing times are unbounded** -/
theorem On.unbounded (hγ : Sat18.IsGeo α γ (s • u)) (hu : u ≠ 0) (h : H.On γ u T a) (M : ℝ) :
    ∃ k, M < tm P a k := by
  have hW := H.glued.wellFormed
  by_contra hcon
  push Not at hcon
  have hmono := h.strictMono hγ hu
  have hbdd : BddAbove (range (tm P a)) := ⟨M, by rintro _ ⟨k, rfl⟩; exact hcon k⟩
  have hlim := tendsto_atTop_ciSup hmono.monotone hbdd
  set τ := ⨆ k, tm P a k
  have hlt : ∀ k, tm P a k < τ := fun k => (hmono k.lt_succ_self).trans_le (le_ciSup hbdd _)
  obtain ⟨ε, hε, hnear⟩ := near_time (H := H) hγ hu (T + τ)
  obtain ⟨k, hk⟩ := (hlim.eventually (lt_mem_nhds (show τ - ε < τ by linarith))).exists
  have hk' : τ - ε < tm P a (k + 1) := hk.trans (hmono k.lt_succ_self)
  obtain ⟨b, hb, hB⟩ := h.orbit_on hγ hu k
  obtain ⟨h1, h2, -⟩ := hB.leg hγ hu
  have h3 : tm P a (k + 1 + 1) = tm P a (k + 1) + P.hitTime b := by rw [tm, hb]; rfl
  have h4 := hlt (k + 1 + 1)
  -- the state shortly before the end of the leg
  set r := P.hitTime b / 2 with hr
  have h5 := h2 (P.hitTime b - r) (by linarith) (by linarith)
  have h6 := hnear (tm P a (k + 1 + 1) - r - τ) (by linarith) (by linarith)
      (b.fwd (P.hitTime b - r))
    (by convert h5 using 1; rw [h3]; ring) r (by linarith) (by linarith)
  refine hitPoint_not_mem hW b (by rw [hB.vel]; exact hu) ?_
  rw [State.fwd_pos, State.fwd_piece, hB.vel, add_assoc, ← add_smul, sub_add_cancel] at h6
  rw [hitPoint_eq, hB.vel]; exact h6

/-- **a free state on a closed geodesic is periodic**, and the period of the geodesic is the length
of an orbit segment -/
theorem On.periodic_of_closed (hγ : Sat18.IsGeo α γ (s • u)) (hu : u ≠ 0) (h : H.On γ u T a) {L : ℝ}
    (hL : 0 < L) (hper : Periodic γ L) :
    ∃ k, P.IsPeriodicWith a k ∧ tm P a (k + 1) - tm P a 1 = L := by
  classical
  have hW := H.glued.wellFormed
  have hv : a.vel ≠ 0 := by rw [h.vel]; exact hu
  have hmono := h.strictMono hγ hu
  have hfree : ∀ t, H.On γ u (T + L + t) = H.On γ u (T + t) := fun t => by
    funext c
    refine propext ⟨fun h => ⟨h.vel, h.mem, h.notMem, ?_⟩, fun h => ⟨h.vel, h.mem, h.notMem, ?_⟩⟩
    · rw [← h.eq, show T + L + t = T + t + L by ring, hper]
    · rw [← h.eq, show T + L + t = T + t + L by ring, hper]
  have hex : ∃ k, L < tm P a (k + 1) := by
    obtain ⟨k, hk⟩ := h.unbounded hγ hu L
    exact ⟨k, hk.trans (hmono k.lt_succ_self)⟩
  have hk1 := Nat.find_spec hex
  have hk2 : ∀ j, j < Nat.find hex → tm P a (j + 1) ≤ L := fun j hj =>
    not_lt.1 (Nat.find_min hex hj)
  obtain ⟨hT, hon, hreg, -⟩ := h.leg hγ hu
  cases hj : Nat.find hex with
  | zero =>
    exfalso
    rw [hj] at hk1
    have h1 : tm P a (0 + 1) = P.hitTime a := by simp [tm, PolySystem.orbit]
    rw [h1] at hk1
    have h2 := hon L hL.le hk1
    have h3 : H.On γ u (T + L) a := by
      rw [← add_zero (T + L), hfree, add_zero]; exact h
    have h4 := congrArg State.pos (h2.eq_of h3)
    rw [State.fwd_pos, h.vel, add_eq_left] at h4
    exact (smul_ne_zero hL.ne' hu) h4
  | succ k =>
    rw [hj] at hk1 hk2
    have h1 := hk2 k k.lt_succ_self
    obtain ⟨b, hb, hB⟩ := h.orbit_on hγ hu k
    obtain ⟨hTb, honb, hregb, -⟩ := hB.leg hγ hu
    have h2 : tm P a (k + 1 + 1) = tm P a (k + 1) + P.hitTime b := by rw [tm, hb]; rfl
    have hvb : b.vel ≠ 0 := by rw [hB.vel]; exact hu
    obtain ⟨e, he⟩ := hB.entry
    rcases h1.eq_or_lt with h3 | h3
    · exfalso
      obtain ⟨t, h4, h5⟩ := exists_between (lt_min hT hTb)
      have h6 := honb t h4 (h5.trans_le (min_le_right _ _))
      rw [h3, hfree] at h6
      have h7 := h6.eq_of (hon t h4.le (h5.trans_le (min_le_left _ _)))
      have h8 := congrArg State.pos h7
      have h9 : b.piece = a.piece := by
        have := congrArg State.piece h7; exact this
      rw [State.fwd_pos, State.fwd_pos, hB.vel, h.vel] at h8
      apply he.not_mem hW
      rw [add_right_cancel h8, h9]; exact h.mem
    · set r := L - tm P a (k + 1) with hr
      have hr0 : 0 < r := by linarith
      have hrT : r < P.hitTime b := by linarith
      have h4 := honb r hr0 hrT
      rw [show T + tm P a (k + 1) + r = T + L + 0 by rw [hr]; ring, hfree, add_zero] at h4
      have h5 := h4.eq_of h
      have h6 : P.hitTime a = P.hitTime b - r := by rw [← h5, hitTime_fwd hW b hvb hr0.le hrT]
      refine ⟨k + 1, ⟨k.succ_pos, ?_, ?_⟩, ?_⟩
      · obtain ⟨c, hc, -⟩ := h.orbit_on hγ hu 0
        rw [show (1 : ℕ) = 0 + 1 from rfl, hc]; rfl
      · show (P.orbit a (k + 1)).bind P.step = P.step a
        rw [hb, ← h5, step_fwd hW b hvb hr0.le hrT hregb]; rfl
      · have : tm P a 1 = P.hitTime a := by simp [tm, PolySystem.orbit]
        rw [h2, this, h6]; ring

/-- the length of a periodic orbit segment is a period of the geodesic -/
theorem On.period_of (hγ : Sat18.IsGeo α γ (s • u)) (hu : u ≠ 0) (h : H.On γ u T a) {k : ℕ}
    (hk : P.IsPeriodicWith a k) : Periodic γ (tm P a (k + 1) - tm P a 1) := by
  obtain ⟨b, hb, hB⟩ := h.orbit_on hγ hu 0
  obtain ⟨b', hb', hB'⟩ := h.orbit_on hγ hu k
  have hbb : b' = b := by
    have h1 := hk.2.2
    rw [hb'] at h1
    rw [show (1 : ℕ) = 0 + 1 from rfl, hb] at h1
    exact Option.some.inj h1
  subst hbb
  obtain ⟨δ, hδ, h1⟩ := hB.on
  obtain ⟨δ', hδ', h2⟩ := hB'.on
  obtain ⟨t, h3, h4⟩ := exists_between (lt_min hδ hδ')
  have h5 := (h1 t h3 (h4.trans_le (min_le_left _ _))).eq
  have h6 := (h2 t h3 (h4.trans_le (min_le_right _ _))).eq
  set Δ := tm P a (k + 1) - tm P a 1 with hΔ
  have h7 : Sat18.IsGeo α (fun t => γ (t + Δ)) (s • u) := fun t => GeoAt.shift (hγ _)
  have h8 := h7.eq_of_eq hγ (t₀ := T + tm P a (0 + 1) + t) (by
    show γ (T + tm P a (0 + 1) + t + Δ) = _
    rw [h5, ← h6]; congr 1; rw [hΔ, zero_add]; ring)
  exact fun t => congrFun h8 t

lemma On.primLength_eq (hγ : Sat18.IsGeo α γ (s • u)) (hu : ‖u‖ = 1) (h : H.On γ u T a) :
    P.primLength a = tm P a (P.period a + 1) - tm P a 1 := by
  have hu0 : u ≠ 0 := norm_ne_zero_iff.1 (by rw [hu]; exact one_ne_zero)
  have key : ∀ n, ∑ k ∈ Finset.Icc 1 n, P.segLength (P.orbit a k) =
      tm P a (n + 1) - tm P a 1 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_Icc_succ_top (by omega), ih]
      obtain ⟨b, hb, hbv, h1, -⟩ := h.tm_succ hγ hu0 (n + 1)
      rw [h1, hb, PolySystem.segLength]
      simp only [Option.elim_some, hbv, hu, mul_one]
      ring
  exact key _

/-- **the primitive length of a periodic state is the least period of its geodesic** -/
theorem On.isLeast (hγ : Sat18.IsGeo α γ (s • u)) (hu : ‖u‖ = 1) (h : H.On γ u T a)
    (hp : P.IsPeriodic a) : IsLeast {L : ℝ | 0 < L ∧ Periodic γ L} (P.primLength a) := by
  classical
  have hu0 : u ≠ 0 := norm_ne_zero_iff.1 (by rw [hu]; exact one_ne_zero)
  have hmono := h.strictMono hγ hu0
  have h1 := isPeriodicWith_period hp
  rw [h.primLength_eq hγ hu]
  refine ⟨⟨sub_pos.2 (hmono (by have := h1.1; omega)), h.period_of hγ hu0 h1⟩, ?_⟩
  rintro L ⟨hL, hper⟩
  obtain ⟨k, hk, rfl⟩ := h.periodic_of_closed hγ hu0 hL hper
  have h2 : P.period a ≤ k := by
    unfold PolySystem.period
    rw [dite_eq_left_of_eq_true (eq_true hp)]
    exact Nat.find_min' _ hk
  have := hmono.monotone (show P.period a + 1 ≤ k + 1 by omega)
  linarith

end Laid

end Sat18Cnt
end RationalBilliards
