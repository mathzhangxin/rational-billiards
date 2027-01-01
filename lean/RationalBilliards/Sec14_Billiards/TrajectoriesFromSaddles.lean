/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec14_Billiards.SaddlesFromTrajectories

/-!
# Saddle connections that enter a piece are trajectories from corner to corner

`H : Laid P α s`: the surface of `α` is glued from the pieces of `P`, lengths multiplied by `s`,
slits allowed, and `P` has no marked points in its pieces.

* `Laid.On.leg_on`: one leg of the flow along a geodesic that is given on an open interval only;
* `Laid.On.exists_end`: the flow runs along the geodesic to a corner, if the geodesic ends at a
  marked point; the number of crossings is finite by `exists_long_leg_run`;
* `Laid.exists_isConn`: **a saddle connection that passes through the interior of a piece is a
  trajectory of `P` from corner to corner**.

No `sorry`, no axiom.
-/

open Set Filter Topology Metric Dynamics
open scoped Manifold

namespace RationalBilliards
namespace Sat18Cnt

open PolySystem Sat18 Moduli

variable {S₀ : Type} [TopologicalSpace S₀] [T2Space S₀] [CompactSpace S₀] [ConnectedSpace S₀]
  [bc : ChartedSpace ℂ S₀] [IsManifold 𝓘(ℝ, ℂ) ((⊤ : ℕ∞) : WithTop ℕ∞) S₀] {m : ℕ}
  {p₀ : Fin m → S₀} {κ : Fin m → ℕ} {α : TranslationStructure S₀ p₀ κ} {s : ℝ} {ι : Type*}
  {P : PolySystem ι}

/-- a geodesic given on an interval follows a flat map -/
lemma FlatOn.follow_on {O : Set ℂ} {D : ℂ → S₀} (h : FlatOn α s O D) {γ : ℝ → S₀} {u w : ℂ}
    {T a b t₀ : ℝ} (hγ : ∀ t ∈ Ioo a b, GeoAt α γ (s • u) (T + t))
    (hO : ∀ t ∈ Ioo a b, w + t • u ∈ O) (ht₀ : t₀ ∈ Ioo a b)
    (h0 : γ (T + t₀) = D (w + t₀ • u)) : ∀ t ∈ Ioo a b, γ (T + t) = D (w + t • u) := by
  have h1 : ∀ t ∈ Ioo a b, GeoAt α (fun t => γ (T + t)) (s • u) t := fun t ht => by
    have := GeoAt.shift (t := t) (a := T) (γ := γ) (by rw [add_comm]; exact hγ t ht)
    simpa only [add_comm T] using this
  exact fun t ht => eqOn_of_geo isOpen_Ioo isPreconnected_Ioo h1 (fun t ht => h.at (hO t ht)) ht₀ h0
    ht

/-- a flat map avoids the marked points -/
lemma FlatOn.avoid {O : Set ℂ} {D : ℂ → S₀} (h : FlatOn α s O D) {w : ℂ} (hw : w ∈ O) :
    D w ∉ range p₀ := by
  have := (h.geo w hw 0).avoid
  simpa using this

/-- a saddle connection with another speed, as a geodesic on an interval whose ends tend to the
marked points -/
lemma _root_.RationalBilliards.IsSaddleConnection.unit_speed {σ : ℝ → S₀} {w : ℂ} {L : ℝ}
    (hL : 0 < L) (hσ : IsSaddleConnection α σ (L * w)) :
    (∀ t ∈ Ioo 0 L, GeoAt α (fun t => σ (t / L)) w t) ∧
      Tendsto (fun t => σ (t / L)) (𝓝[<] L) (𝓝ˢ (range p₀)) ∧
      Tendsto (fun t => σ (t / L)) (𝓝[>] 0) (𝓝ˢ (range p₀)) := by
  have hin : ∀ t ∈ Ioo 0 L, t / L ∈ Ioo (0 : ℝ) 1 := fun t ht =>
    ⟨div_pos ht.1 hL, (div_lt_one hL).2 ht.2⟩
  have hc : Continuous fun t : ℝ => t / L := by fun_prop
  refine ⟨fun t ht => ?_, ?_, ?_⟩
  · have h1 : GeoAt α σ (L * w) (L⁻¹ * t + 0) := by
      rw [add_zero, inv_mul_eq_div]; exact hσ.geoAt_of_mem (hin t ht)
    have h2 := h1.affine
    rw [Complex.ofReal_inv, inv_mul_cancel_left₀ (by exact_mod_cast hL.ne')] at h2
    refine h2.congr (Eventually.of_forall fun t => ?_)
    show σ _ = σ _
    rw [add_zero, inv_mul_eq_div]
  · have h1 : Tendsto (fun t : ℝ => t / L) (𝓝[<] L) (𝓝[Icc 0 1] 1) :=
      tendsto_nhdsWithin_iff.2 ⟨by
        have := (hc.tendsto L).mono_left (nhdsWithin_le_nhds (s := Iio L))
        rwa [div_self hL.ne'] at this, by
        filter_upwards [Ioo_mem_nhdsLT hL] with t ht using Ioo_subset_Icc_self (hin t ht)⟩
    exact ((hσ.continuousOn 1 ⟨zero_le_one, le_rfl⟩).tendsto.comp h1).mono_right
      (nhds_le_nhdsSet hσ.right)
  · have h1 : Tendsto (fun t : ℝ => t / L) (𝓝[>] 0) (𝓝[Icc 0 1] 0) :=
      tendsto_nhdsWithin_iff.2 ⟨by
        have := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
        rwa [zero_div] at this, by
        filter_upwards [Ioo_mem_nhdsGT hL] with t ht using Ioo_subset_Icc_self (hin t ht)⟩
    exact ((hσ.continuousOn 0 ⟨le_rfl, zero_le_one⟩).tendsto.comp h1).mono_right
      (nhds_le_nhdsSet hσ.left)

namespace Laid

variable {H : Laid P α s} {γ : ℝ → S₀} {u : ℂ} {A B T : ℝ} {a b : State ι}

/-- in a piece the geodesic is the image of the straight segment, up to the end of the interval -/
lemma On.follow_on (hγ : ∀ t ∈ Ioo A B, GeoAt α γ (s • u) t) (h : H.On γ u T a) (hA : A < T)
    {τ : ℝ} (hτ : 0 < τ) (hB : T + τ ≤ B)
    (hin : ∀ t, 0 ≤ t → t < τ → a.pos + t • u ∈ P.piece a.piece \ P.marked a.piece) :
    ∀ t, 0 ≤ t → t < τ → γ (T + t) = H.Φ a.piece (a.pos + t • u) := by
  obtain ⟨ε, hε, hb⟩ : ∃ ε > 0, ∀ t ∈ Ioo (-ε) τ,
      a.pos + t • u ∈ P.piece a.piece \ P.marked a.piece := by
    have h1 : ContinuousAt (fun t : ℝ => a.pos + t • u) 0 := by fun_prop
    have h2 := h1.eventually ((H.flat a.piece).isOpen.mem_nhds (x := a.pos + (0 : ℝ) • u)
      (hin 0 le_rfl hτ))
    obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff.1 h2
    refine ⟨ε, hε, fun t ht => ?_⟩
    rcases le_or_gt 0 t with h0 | h0
    · exact hin t h0 ht.2
    · exact hb (by rw [Real.dist_0_eq_abs, abs_of_neg h0]; linarith [ht.1])
  have hm : 0 < min ε (T - A) := lt_min hε (by linarith)
  have h3 := (H.flat a.piece).follow_on (T := T) (a := -min ε (T - A)) (b := τ) (t₀ := 0)
    (fun t ht => hγ _ ⟨by linarith [ht.1, min_le_right ε (T - A)], by linarith [ht.2]⟩)
    (fun t ht => hb t ⟨by linarith [ht.1, min_le_left ε (T - A)], ht.2⟩) ⟨by linarith, hτ⟩
    (by simpa using h.eq)
  exact fun t h0 ht => h3 t ⟨by linarith, ht⟩

/-- **one leg along a geodesic given on `(A, B)`** that tends to the marked points at `B`: from a
state on the geodesic the flow follows it in the piece; it reaches the side at the time `B` in a
corner, or before in the open part of a side, which it crosses -/
theorem On.leg_on (hM : ∀ i, P.marked i = ∅) (hγ : ∀ t ∈ Ioo A B, GeoAt α γ (s • u) t)
    (hBt : Tendsto γ (𝓝[<] B) (𝓝ˢ (range p₀))) (hu : u ≠ 0) (h : H.On γ u T a) (hA : A < T)
    (hB : T < B) :
    0 < P.hitTime a ∧ (∀ t, 0 ≤ t → t < P.hitTime a → H.On γ u (T + t) (a.fwd t)) ∧
      ((T + P.hitTime a = B ∧ P.hitPoint a ∈ P.obstacles a.piece) ∨
        (T + P.hitTime a < B ∧ P.RegularHit a ∧
          ∃ b, P.step a = some b ∧ H.OnB γ u (T + P.hitTime a) b)) := by
  have hW := H.glued.wellFormed
  have hv : a.vel ≠ 0 := by rw [h.vel]; exact hu
  have hun := norm_pos_iff.2 hu
  have hT := hitTime_pos_of_mem hW a hv h.mem
  have hnm : ∀ i (z : ℂ), z ∉ P.marked i := fun i z => by rw [hM]; simp
  have hfree : ∀ t, 0 ≤ t → t < P.hitTime a → a.pos + t • u ∈ P.piece a.piece \ P.marked a.piece :=
    fun t h0 ht => ⟨by
      rcases h0.eq_or_lt with rfl | h0
      · simpa using h.mem
      · have := mem_piece_of_lt_hitTime a h0 ht; rwa [h.vel] at this, hnm _ _⟩
  -- the geodesic does not end inside the piece
  have hTB : T + P.hitTime a ≤ B := by
    by_contra hlt
    rw [not_le] at hlt
    set τ := B - T with hτ
    have hτ0 : 0 < τ := sub_pos.2 hB
    have hfol := h.follow_on hγ hA hτ0 (by rw [hτ]; linarith)
      fun t h0 ht => hfree t h0 (by linarith)
    have hp := hfree τ hτ0.le (by linarith)
    have h1 : Tendsto (fun t : ℝ => H.Φ a.piece (a.pos + t • u)) (𝓝[<] τ)
        (𝓝 (H.Φ a.piece (a.pos + τ • u))) := by
      have h2 := (H.flat a.piece).continuousOn.continuousAt ((H.flat a.piece).isOpen.mem_nhds hp)
      exact h2.tendsto.comp (((by fun_prop : Continuous fun t : ℝ => a.pos + t • u).tendsto
        τ).mono_left nhdsWithin_le_nhds)
    have h3 : Tendsto (fun t : ℝ => H.Φ a.piece (a.pos + t • u)) (𝓝[<] τ) (𝓝ˢ (range p₀)) := by
      have h4 : Tendsto (fun t : ℝ => T + t) (𝓝[<] τ) (𝓝[<] B) := tendsto_nhdsWithin_iff.2 ⟨by
        have := ((by fun_prop : Continuous fun t : ℝ => T + t).tendsto τ).mono_left
          (nhdsWithin_le_nhds (s := Iio τ))
        rwa [show T + τ = B by rw [hτ]; ring] at this, by
        filter_upwards [self_mem_nhdsWithin] with t ht
        have : t < τ := ht
        show T + t < B
        linarith⟩
      refine (hBt.comp h4).congr' ?_
      filter_upwards [Ioo_mem_nhdsLT hτ0] with t ht using hfol t ht.1.le ht.2
    exact (H.flat a.piece).avoid hp (mem_range_of_tendsto h3 h1)
  have hfol := h.follow_on hγ hA hT hTB hfree
  have hon : ∀ t, 0 ≤ t → t < P.hitTime a → H.On γ u (T + t) (a.fwd t) := fun t h0 ht => by
    have e1 : (a.fwd t).pos = a.pos + t • u := by rw [State.fwd_pos, h.vel]
    exact ⟨h.vel, by rw [e1]; exact (hfree t h0 ht).1, by rw [e1]; exact (hfree t h0 ht).2,
      by rw [e1]; exact hfol t h0 ht⟩
  have hhp : P.hitPoint a = a.pos + P.hitTime a • u := by rw [hitPoint_eq, h.vel]
  refine ⟨hT, hon, ?_⟩
  obtain ⟨e, he, hp⟩ : ∃ e ∈ P.sides a.piece, P.hitPoint a ∈ segment ℝ e.1 e.2 := by
    have hfr := hitPoint_mem_frontier hW a hv hT
    rw [hW.frontier_eq] at hfr
    obtain ⟨e, he, hp⟩ := mem_iUnion₂.1 hfr
    exact ⟨e, he, hp⟩
  -- at a corner the geodesic ends
  have hcor : P.hitPoint a ∈ P.obstacles a.piece → T + P.hitTime a = B := fun hq => by
    by_contra hne
    have hlt := lt_of_le_of_ne hTB hne
    have h1 : Tendsto (fun t : ℝ => H.Φ a.piece (a.pos + t • u)) (𝓝[<] P.hitTime a)
        (𝓝ˢ (range p₀)) := by
      refine H.tendsto_corner hq ?_ ?_
      · rw [hhp]
        exact ((by fun_prop : Continuous fun t : ℝ => a.pos + t • u).tendsto _).mono_left
          nhdsWithin_le_nhds
      · filter_upwards [Ioo_mem_nhdsLT hT] with t ht using hfree t ht.1.le ht.2
    have h2 : Tendsto (fun t : ℝ => γ (T + t)) (𝓝[<] P.hitTime a) (𝓝 (γ (T + P.hitTime a))) := by
      have h3 := (hγ (T + P.hitTime a) ⟨by linarith, hlt⟩).continuousAt
      exact (ContinuousAt.comp (f := fun t : ℝ => T + t) (g := γ) h3
        (by fun_prop)).tendsto.mono_left nhdsWithin_le_nhds
    refine (hγ (T + P.hitTime a) ⟨by linarith, hlt⟩).avoid (mem_range_of_tendsto (h1.congr' ?_) h2)
    filter_upwards [Ioo_mem_nhdsLT hT] with t ht using (hfol t ht.1.le ht.2).symm
  by_cases hq : P.hitPoint a ∈ P.obstacles a.piece
  · exact Or.inl ⟨hcor hq, hq⟩
  -- the open part of the side
  have hp' : P.hitPoint a ∈ openSegment ℝ e.1 e.2 := by
    rw [← insert_endpoints_openSegment] at hp
    rcases hp with hp | hp | hp
    · exact absurd ((mem_obstacles_iff hM).2 ⟨e, he, Or.inl hp⟩) hq
    · exact absurd ((mem_obstacles_iff hM).2 ⟨e, he, Or.inr hp⟩) hq
    · exact hp
  obtain ⟨ε, D, hD⟩ := H.side a.piece e he _ hp' u ⟨P.hitTime a, hT, fun t h0 ht => by
    have := (hfree (P.hitTime a - t) (by linarith) (by linarith)).1
    rwa [show P.hitPoint a - t • u = a.pos + (P.hitTime a - t) • u by rw [hhp]; module]⟩
  have hsm : ∀ t : ℝ, |t| < ε / ‖u‖ → ‖t • u‖ < ε := fun t ht => by
    rw [norm_smul, Real.norm_eq_abs]; exact (lt_div_iff₀ hun).1 ht
  have hεu : 0 < ε / ‖u‖ := div_pos hD.pos hun
  have hsq : 0 < (u / (e.2 - e.1)).im ^ 2 := by have := hD.ne; positivity
  have hm := lt_min hT hεu
  have hm1 := min_le_left (P.hitTime a) (ε / ‖u‖)
  have hm2 := min_le_right (P.hitTime a) (ε / ‖u‖)
  -- before the side the geodesic runs in the disk
  have hleft : ∀ t ∈ Ioo (-(min (P.hitTime a) (ε / ‖u‖))) 0, γ (T + P.hitTime a + t) = D (t • u) :=
    fun t ht => by
      have h1 := (hD.left (t • u) (hsm _ (by
        rw [abs_lt]; constructor <;> linarith [ht.1, ht.2])) (by
        rw [im_smul_div]; nlinarith [ht.2])).2.2
      rw [h1, add_assoc, hfol _ (by linarith [ht.1]) (by linarith [ht.2]), hhp]
      congr 1; module
  have hlt : T + P.hitTime a < B := by
    refine lt_of_le_of_ne hTB fun heq => ?_
    have h1 : Tendsto (fun t : ℝ => D (t • u)) (𝓝[<] 0) (𝓝 (D 0)) := by
      have h2 := hD.flat.continuousOn.continuousAt (isOpen_ball.mem_nhds (mem_ball_self hD.pos))
      have h3 : Tendsto (fun t : ℝ => t • u) (𝓝[<] 0) (𝓝 0) := by
        have := ((by fun_prop : Continuous fun t : ℝ => t • u).tendsto 0).mono_left
          (nhdsWithin_le_nhds (s := Iio (0 : ℝ)))
        simpa using this
      exact h2.tendsto.comp h3
    have h4 : Tendsto (fun t : ℝ => T + P.hitTime a + t) (𝓝[<] 0) (𝓝[<] B) :=
      tendsto_nhdsWithin_iff.2 ⟨by
        have := ((by fun_prop : Continuous fun t : ℝ => T + P.hitTime a + t).tendsto 0).mono_left
          (nhdsWithin_le_nhds (s := Iio (0 : ℝ)))
        rw [add_zero] at this
        exact heq ▸ this, by
        filter_upwards [self_mem_nhdsWithin] with t ht
        have : t < 0 := ht
        show T + P.hitTime a + t < B
        linarith⟩
    refine hD.flat.avoid (mem_ball_self hD.pos) (mem_range_of_tendsto ((hBt.comp h4).congr' ?_) h1)
    filter_upwards [Ioo_mem_nhdsLT (show -(min (P.hitTime a) (ε / ‖u‖)) < 0 by linarith)] with t ht
      using hleft t ht
  refine Or.inr ⟨hlt, ⟨avoidsMarked_of_empty hM a, e, he, hp'⟩, P.cross a e, ?_, ?_⟩
  · rw [PolySystem.step_eq hW a (avoidsMarked_of_empty hM a) he hp', H.glued.lin_eq _ _ he]; rfl
  have hentry := cross_isEntryG H.glued hT hv he hp'
  set η := min (ε / ‖u‖) (B - (T + P.hitTime a)) with hη
  have hη0 : 0 < η := lt_min hεu (by linarith)
  have hη1 : η ≤ ε / ‖u‖ := min_le_left _ _
  have hη2 : η ≤ B - (T + P.hitTime a) := min_le_right _ _
  set t₀ := -(min (P.hitTime a) (ε / ‖u‖) / 2) with ht₀
  have key := hD.flat.follow_on (T := T + P.hitTime a) (w := 0) (γ := γ)
    (a := -(min (P.hitTime a) (ε / ‖u‖))) (b := η) (t₀ := t₀)
    (fun t ht => hγ _ ⟨by linarith [ht.1], by linarith [ht.2]⟩)
    (fun t ht => by
      rw [zero_add, mem_ball_zero_iff]
      exact hsm t (abs_lt.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩))
    ⟨by linarith, by linarith⟩ (by
      rw [zero_add]; exact hleft t₀ ⟨by linarith, by linarith⟩)
  refine ⟨h.vel, ⟨_, hentry⟩, η, hη0, fun t h0 ht => ?_⟩
  obtain ⟨h1, h2, h3⟩ := hD.right (t • u) (hsm t (by rw [abs_of_pos h0]; linarith)) (by
    rw [im_smul_div]; nlinarith)
  have h4 := key t ⟨by linarith, ht⟩
  rw [zero_add, h3] at h4
  have h5 : ((P.cross a e).fwd t).pos = P.hitPoint a + P.shift a.piece e + t • u := by
    rw [State.fwd_pos]; show _ + t • a.vel = _; rw [h.vel]; rfl
  exact ⟨h.vel, by rw [h5]; exact h1, by rw [h5]; exact h2, by rw [h5]; exact h4⟩

/-- one leg from a boundary state, along a geodesic given on `(A, B)` -/
theorem OnB.leg_on (hM : ∀ i, P.marked i = ∅) (hγ : ∀ t ∈ Ioo A B, GeoAt α γ (s • u) t)
    (hBt : Tendsto γ (𝓝[<] B) (𝓝ˢ (range p₀))) (hu : u ≠ 0) (h : H.OnB γ u T b) (hA : A < T)
    (hB : T < B) :
    0 < P.hitTime b ∧ (∀ t, 0 < t → t < P.hitTime b → H.On γ u (T + t) (b.fwd t)) ∧
      ((T + P.hitTime b = B ∧ P.hitPoint b ∈ P.obstacles b.piece) ∨
        (T + P.hitTime b < B ∧ P.RegularHit b ∧
          ∃ b', P.step b = some b' ∧ H.OnB γ u (T + P.hitTime b) b')) := by
  have hW := H.glued.wellFormed
  have hv : b.vel ≠ 0 := by rw [h.vel]; exact hu
  obtain ⟨e₀, he₀⟩ := h.entry
  have hT := he₀.hitTime_pos
  obtain ⟨δ, hδ, hon⟩ := h.on
  obtain ⟨t₀, ht₀, ht₀'⟩ := exists_between (lt_min hδ (lt_min hT (sub_pos.2 hB)))
  have ht₀δ := ht₀'.trans_le (min_le_left _ _)
  have ht₀T := ht₀'.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have ht₀B := ht₀'.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨h1, h2, h3⟩ := (hon t₀ ht₀ ht₀δ).leg_on hM hγ hBt hu (by linarith) (by linarith)
  have hht := hitTime_fwd hW b hv ht₀.le ht₀T
  have hhp := hitPoint_fwd hW b hv ht₀.le ht₀T
  have hsum : T + t₀ + P.hitTime (b.fwd t₀) = T + P.hitTime b := by rw [hht]; ring
  refine ⟨hT, fun t h0 ht => ?_, ?_⟩
  · rcases lt_or_ge t t₀ with h4 | h4
    · exact hon t h0 (h4.trans ht₀δ)
    · have := h2 (t - t₀) (by linarith) (by rw [hht]; linarith)
      rwa [show T + t₀ + (t - t₀) = T + t by ring, show (b.fwd t₀).fwd (t - t₀) = b.fwd t from
        State.ext rfl (by simp only [State.fwd_pos, State.fwd_vel]; module) rfl] at this
  · rw [hsum, hhp] at h3
    rcases h3 with h3 | ⟨h3, ⟨-, e, he, hp⟩, b', h4, h5⟩
    · exact Or.inl h3
    · rw [hhp] at hp
      have hreg : P.RegularHit b := ⟨avoidsMarked_of_empty hM b, e, he, hp⟩
      exact Or.inr ⟨h3, hreg, b', by rw [← h4, step_fwd hW b hv ht₀.le ht₀T hreg], h5⟩

/-- **the flow runs along the geodesic to its end**: if the geodesic on `(A, B)` tends to the marked
points at `B`, the flow from a state on it reaches a corner at the time `B`, after finitely many
crossings -/
theorem On.exists_end [Finite ι] (hM : ∀ i, P.marked i = ∅)
    (hγ : ∀ t ∈ Ioo A B, GeoAt α γ (s • u) t) (hBt : Tendsto γ (𝓝[<] B) (𝓝ˢ (range p₀)))
    (hu : ‖u‖ = 1) (h : H.On γ u T a) (hA : A < T) (hB : T < B) :
    ∃ k x, P.orbit a k = some x ∧ x.vel = u ∧ P.hitPoint x ∈ P.obstacles x.piece ∧
      B - T = ∑ l ∈ Finset.range (k + 1), P.segLength (P.orbit a l) ∧
      0 < P.hitTime x ∧ ∀ t, 0 < t → t < P.hitTime x →
        H.On γ u (B - P.hitTime x + t) (x.fwd t) := by
  have hu0 : u ≠ 0 := norm_ne_zero_iff.1 (by rw [hu]; exact one_ne_zero)
  by_contra hcon
  push Not at hcon
  -- the orbit never ends
  let S : ℕ → ℝ := fun k => ∑ l ∈ Finset.range k, P.segLength (P.orbit a l)
  have hSs : ∀ k b, P.orbit a k = some b → b.vel = u → S (k + 1) = S k + P.hitTime b := by
    intro k b hb hbv
    show ∑ l ∈ Finset.range (k + 1), _ = _
    rw [Finset.sum_range_succ, hb]
    show _ + P.hitTime b * ‖b.vel‖ = _
    rw [hbv, hu, mul_one]
  have hall : ∀ k, ∃ b, P.orbit a (k + 1) = some b ∧ H.OnB γ u (T + S (k + 1)) b ∧
      T + S (k + 1) < B ∧ 0 ≤ S (k + 1) := by
    intro k
    induction k with
    | zero =>
      obtain ⟨h1, h2, h3⟩ := h.leg_on hM hγ hBt hu0 hA hB
      have hS1 : S (0 + 1) = P.hitTime a := by
        rw [hSs 0 a rfl h.vel]; simp [S]
      rcases h3 with ⟨h3, h4⟩ | ⟨h3, -, b, h4, h5⟩
      · obtain ⟨t, a1, a2, a3⟩ := hcon 0 a rfl h.vel h4
          (by change B - T = S (0 + 1); rw [hS1]; linarith) h1
        exact absurd (by rw [show B - P.hitTime a + t = T + t by linarith]; exact h2 t a1.le a2) a3
      · exact ⟨b, h4, by rw [hS1]; exact h5, by rw [hS1]; exact h3, by rw [hS1]; exact h1.le⟩
    | succ k ih =>
      obtain ⟨b, hb, hB', hlt, hnn⟩ := ih
      obtain ⟨h1, h2, h3⟩ := hB'.leg_on hM hγ hBt hu0 (by linarith) hlt
      have hS1 := hSs (k + 1) b hb hB'.vel
      rcases h3 with ⟨h3, h4⟩ | ⟨h3, -, b', h4, h5⟩
      · obtain ⟨t, a1, a2, a3⟩ := hcon (k + 1) b hb hB'.vel h4
          (by change B - T = S (k + 1 + 1); rw [hS1]; linarith) h1
        exact absurd (by
          rw [show B - P.hitTime b + t = T + S (k + 1) + t by linarith]; exact h2 t a1 a2) a3
      · refine ⟨b', ?_, by rw [hS1, ← add_assoc]; exact h5, by rw [hS1, ← add_assoc]; exact h3,
          by rw [hS1]; linarith⟩
        show (P.orbit a (k + 1)).bind P.step = _
        rw [hb]; exact h4
  choose b hb hbB hblt _ using hall
  have hstep : ∀ k, P.step (b k) = some (b (k + 1)) := fun k => by
    have h1 := hb (k + 1)
    change (P.orbit a (k + 1)).bind P.step = _ at h1
    rw [hb k] at h1; exact h1
  have hleg : ∀ k, ∃ e e', P.IsLegG (b k) e e' ∧ b (k + 1) = P.cross (b k) e' := fun k => by
    obtain ⟨e, he⟩ := (hbB k).entry
    obtain ⟨e', h1, h2⟩ := he.exists_leg H.glued (hstep k)
    exact ⟨e, e', h1, h2⟩
  obtain ⟨δ, hδ, D, hlong⟩ := exists_long_leg_run H.glued
  have hSm : ∀ j k, S (k + 1) ≤ S (k + j + 1) := by
    intro j k
    induction j with
    | zero => exact le_rfl
    | succ j ih =>
      have h1 := hSs (k + j + 1) _ (hb (k + j)) (hbB _).vel
      obtain ⟨e, e', h2, -⟩ := hleg (k + j)
      have := h2.entry.hitTime_pos
      rw [show k + (j + 1) + 1 = k + j + 1 + 1 by ring, h1]; linarith
  have hgrow : ∀ q : ℕ, q * δ ≤ S (q * (D + 1) + 1) := by
    intro q
    induction q with
    | zero =>
      have h1 : S (0 + 1) = P.hitTime a := by rw [hSs 0 a rfl h.vel]; simp [S]
      rw [Nat.cast_zero, zero_mul, zero_mul, h1]
      exact Real.sInf_nonneg fun _ ht => ht.1.le
    | succ q ih =>
      obtain ⟨j, hj, hjδ⟩ := hlong (fun j => b (q * (D + 1) + j))
        (by rw [(hbB _).vel]; exact hu) (fun j _ => hleg _)
      have h1 := hSs (q * (D + 1) + j + 1) _ (hb (q * (D + 1) + j)) (hbB _).vel
      have h2 := hSm j (q * (D + 1))
      have h3 := hSm (D - j) (q * (D + 1) + j + 1)
      rw [show q * (D + 1) + j + 1 + (D - j) + 1 = (q + 1) * (D + 1) + 1 by
        rw [Nat.succ_mul]; omega] at h3
      push_cast
      linarith
  obtain ⟨q, hq⟩ := exists_nat_gt ((B - T) / δ)
  rw [div_lt_iff₀ hδ] at hq
  linarith [hgrow q, hblt (q * (D + 1))]

variable (H) in
/-- **a saddle connection that passes through the interior of a piece is a trajectory of `P` from
corner to corner**: its holonomy is `ℓ s u` with the length `ℓ` and the direction `u` of the
trajectory, and near its start it is the image of the first leg -/
theorem exists_isConn [Finite ι] (hM : ∀ i, P.marked i = ∅) {σ : ℝ → S₀} {v : ℂ}
    (hσ : IsSaddleConnection α σ v) {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) {i : ι} {z : ℂ}
    (hz : z ∈ P.piece i) (hrz : σ r = H.Φ i z) :
    ∃ c k x ℓ, P.IsConn c k x ℓ ∧ v = ℓ * (s • c.vel) ∧
      ∀ᶠ t in 𝓝[>] (0 : ℝ), σ (t / ℓ) = H.Φ c.piece (c.pos + t • c.vel) := by
  have hS := H.glued
  have hW := hS.wellFormed
  have hs := H.pos
  have hn : 0 < ‖v‖ := norm_pos_iff.2 hσ.ne_zero
  have hnm : ∀ i (z : ℂ), z ∉ P.marked i := fun i z => by rw [hM]; simp
  set ℓ := ‖v‖ / s with hℓ
  have hℓ0 : 0 < ℓ := div_pos hn hs
  set u : ℂ := ((‖v‖⁻¹ : ℝ) : ℂ) * v with hu
  have hu1 : ‖u‖ = 1 := by
    rw [hu, norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.2 hn.le),
      inv_mul_cancel₀ hn.ne']
  have hu0 : u ≠ 0 := norm_ne_zero_iff.1 (by rw [hu1]; exact one_ne_zero)
  have hvu : v = ℓ * (s • u) := by
    have h1 : (‖v‖ : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
    have h2 : (s : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
    rw [hu, hℓ, Complex.real_smul]; push_cast; field_simp
  -- in unit speed, for both orientations
  have hσ' : IsSaddleConnection α σ (ℓ * (s • u)) := hvu ▸ hσ
  have hσr : IsSaddleConnection α (fun t => σ (1 - t)) (ℓ * (s • -u)) := by
    have := hσ'.reverse
    rwa [show -(ℓ * (s • u) : ℂ) = ℓ * (s • -u) by rw [smul_neg, mul_neg]] at this
  obtain ⟨hG, hGt, -⟩ := hσ'.unit_speed hℓ0
  obtain ⟨hGr, hGrt, -⟩ := hσr.unit_speed hℓ0
  -- back to the start
  have ha : H.On (fun t => σ (1 - t / ℓ)) (-u) (ℓ * (1 - r)) ⟨i, z, -u⟩ := by
    refine ⟨rfl, hz, hnm _ _, ?_⟩
    show σ (1 - ℓ * (1 - r) / ℓ) = _
    rw [mul_div_cancel_left₀ _ hℓ0.ne', sub_sub_cancel]; exact hrz
  obtain ⟨-, x₁, -, h2, h3, -, h5, h6⟩ := ha.exists_end hM hGr hGrt (by rw [norm_neg]; exact hu1)
    (mul_pos hℓ0 (by linarith [hr.2])) (by nlinarith [hr.1])
  set c : State ι := ⟨x₁.piece, P.hitPoint x₁, u⟩ with hc
  have hcon : ∀ t, 0 < t → t < P.hitTime x₁ → H.On (fun t => σ (t / ℓ)) u t (c.fwd t) :=
    fun t h0 ht => by
      have h7 := h6 (P.hitTime x₁ - t) (by linarith) (by linarith)
      have h8 : (c.fwd t).pos = (x₁.fwd (P.hitTime x₁ - t)).pos := by
        show P.hitPoint x₁ + t • u = x₁.pos + (P.hitTime x₁ - t) • x₁.vel
        rw [hitPoint_eq, h2]; module
      refine ⟨rfl, by rw [h8]; exact h7.mem, hnm _ _, ?_⟩
      rw [h8]
      refine Eq.trans ?_ h7.eq
      show σ _ = σ _
      congr 1
      field_simp; ring
  have hcT : 0 < P.hitTime c := by
    refine (half_pos h5).trans_le (le_hitTime hW c hu0 fun t h0 ht => ?_)
    exact (hcon t h0 (by linarith)).mem
  obtain ⟨t₀, h01, h02⟩ := exists_between (lt_min (lt_min h5 hcT) hℓ0)
  have h03 := h02.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have h04 := h02.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have h05 := h02.trans_le (min_le_right _ _)
  obtain ⟨k, x, a1, a2, a3, a4, a5, a6⟩ := (hcon t₀ h01 h03).exists_end hM hG hGt hu1 h01 h05
  have hht := hitTime_fwd hW c hu0 h01.le h04
  have hhp := hitPoint_fwd hW c hu0 h01.le h04
  have hfst : ∀ c : State ι, c.vel = u → P.segLength (P.orbit c 0) = P.hitTime c := fun c hc => by
    show P.hitTime c * ‖c.vel‖ = _
    rw [hc, hu1, mul_one]
  have hstart : P.hitPoint x₁ ∈ P.obstacles x₁.piece := h3
  refine ⟨c, k, if k = 0 then c else x, ℓ, ⟨hu1, hstart, hcT, ?_, ?_, ?_⟩, hvu, ?_⟩
  · cases k with
    | zero => rfl
    | succ k =>
      rw [ite_eq_right (Nat.succ_ne_zero k), orbit_succ']
      rw [orbit_succ'] at a1
      obtain ⟨b, hb, hb'⟩ := Option.bind_eq_some_iff.1 a1
      obtain ⟨-, e, he, hp⟩ := regularHit_of_step_eq_some hb
      rw [hhp] at hp
      rw [← step_fwd hW c hu0 h01.le h04 ⟨avoidsMarked_of_empty hM c, e, he, hp⟩, hb]
      exact hb'
  · cases k with
    | zero =>
      rw [ite_eq_left rfl]
      obtain rfl : c.fwd t₀ = x := Option.some.inj a1
      rwa [hhp] at a3
    | succ k => rw [ite_eq_right (Nat.succ_ne_zero k)]; exact a3
  · have h7 : ∀ l, l < k → P.orbit c (l + 1) = P.orbit (c.fwd t₀) (l + 1) := fun l hl => by
      have h8 : ∃ b, P.step (c.fwd t₀) = some b := by
        cases hb : P.step (c.fwd t₀) with
        | none =>
          have h9 : P.orbit (c.fwd t₀) 1 = none := hb
          rw [orbit_none_of_le h9 (show 1 ≤ k by omega)] at a1
          cases a1
        | some b => exact ⟨b, rfl⟩
      obtain ⟨b, hb⟩ := h8
      obtain ⟨-, e, he, hp⟩ := regularHit_of_step_eq_some hb
      rw [hhp] at hp
      rw [orbit_succ', orbit_succ',
        step_fwd hW c hu0 h01.le h04 ⟨avoidsMarked_of_empty hM c, e, he, hp⟩]
    rw [Finset.sum_range_succ', hfst _ rfl] at a4 ⊢
    rw [Finset.sum_congr rfl fun l hl => by rw [h7 l (Finset.mem_range.1 hl)]]
    rw [hht] at a4
    linarith
  · filter_upwards [Ioo_mem_nhdsGT h5] with t ht using (hcon t ht.1 ht.2).eq

end Laid

end Sat18Cnt
end RationalBilliards
