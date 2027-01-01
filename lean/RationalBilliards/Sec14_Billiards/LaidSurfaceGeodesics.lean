/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec14_Billiards.LaidSurfacePeriodic

/-!
# A periodic state lies on a closed geodesic, slits allowed

`Laid.exists_geo`: the trajectory of a periodic state of `P`, carried to the surface, is a closed
geodesic off the marked points: in the pieces it is the image of straight segments under flat maps,
and at a crossing it is a straight segment of the flat disk of `Laid.side`.
-/

open Set Filter Topology Metric Dynamics Function
open scoped Manifold

namespace RationalBilliards
namespace Sat18Cnt

open PolySystem Sat18

variable {S₀ : Type} [TopologicalSpace S₀] [T2Space S₀] [CompactSpace S₀] [ConnectedSpace S₀]
  [bc : ChartedSpace ℂ S₀] [IsManifold 𝓘(ℝ, ℂ) ((⊤ : ℕ∞) : WithTop ℕ∞) S₀] {m : ℕ}
  {p₀ : Fin m → S₀} {κ : Fin m → ℕ} {α : TranslationStructure S₀ p₀ κ} {s : ℝ} {ι : Type*}
  {P : PolySystem ι}

/-- **a geodesic on `(0, ∞)` with a period extends to a closed geodesic** -/
theorem exists_periodic_extension {G : ℝ → S₀} {c : ℂ} {L : ℝ} (hL : 0 < L)
    (hG : ∀ t, 0 < t → GeoAt α G c t) (hper : ∀ t, 0 < t → G (t + L) = G t) :
    ∃ γ, Sat18.IsGeo α γ c ∧ Periodic γ L ∧ ∀ t, 0 < t → γ t = G t := by
  have hmul : ∀ (n : ℕ) (t : ℝ), 0 < t → G (t + n * L) = G t := by
    intro n
    induction n with
    | zero => intro t _; simp
    | succ n ih =>
      intro t ht
      have h0 : (0 : ℝ) ≤ n * L := by positivity
      rw [show t + ((n + 1 : ℕ) : ℝ) * L = t + n * L + L by push_cast; ring, hper _ (by linarith),
        ih t ht]
  have hex : ∀ t : ℝ, ∃ n : ℕ, 0 < t + n * L := fun t => by
    obtain ⟨n, hn⟩ := exists_nat_gt (-t / L)
    exact ⟨n, by rw [div_lt_iff₀ hL] at hn; linarith⟩
  choose N hN using hex
  have key : ∀ (t : ℝ) (n : ℕ), 0 < t + n * L → G (t + N t * L) = G (t + n * L) := fun t n hn => by
    rcases le_total (N t) n with h | h
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h
      rw [← hmul j _ (hN t)]; congr 1; push_cast; ring
    · obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le h
      rw [← hmul j _ hn, hj]; congr 1; push_cast; ring
  refine ⟨fun t => G (t + N t * L), fun t => ?_, fun t => ?_, fun t ht => ?_⟩
  · have h1 : GeoAt α (fun t' => G (t' + N t * L)) c t := GeoAt.shift (hG _ (hN t))
    refine h1.congr ?_
    have h2 : ∀ᶠ t' in 𝓝 t, 0 < t' + N t * L :=
      ((by fun_prop : Continuous fun t' : ℝ => t' + N t * L).tendsto t).eventually
        (lt_mem_nhds (hN t))
    filter_upwards [h2] with t' ht' using key t' _ ht'
  · show G (t + L + N (t + L) * L) = G (t + N t * L)
    have h1 := hN t
    rw [key (t + L) (N t) (by linarith),
      show t + L + N t * L = t + N t * L + L by ring, hper _ h1]
  · have := key t 0 (by simpa using ht)
    simpa using this

namespace Laid

variable (H : Laid P α s)

/-- **a periodic state lies on a closed geodesic** -/
theorem exists_geo {a : State ι} (ha : a ∈ P.periodicStates) :
    ∃ γ T L, Sat18.IsGeo α γ (s • a.vel) ∧ H.On γ a.vel T a ∧ 0 < L ∧ Periodic γ L := by
  classical
  have hS := H.glued
  have hW := hS.wellFormed
  obtain ⟨β, n, hc, hvel, s₀, hs0, hs1, rfl⟩ := exists_cycle_of_periodicG hS ha
  have hu1 : ‖β.vel‖ = 1 := ha.2.2.1
  have hu : β.vel ≠ 0 := norm_ne_zero_iff.1 (by rw [hu1]; exact one_ne_zero)
  show ∃ γ T L, Sat18.IsGeo α γ (s • β.vel) ∧ H.On γ β.vel T (β.fwd s₀) ∧ 0 < L ∧ Periodic γ L
  set u := β.vel with hudef
  choose b hb using hc.exists_orbit
  have hbv : ∀ k, (b k).vel = u := fun k => hc.vel_of_orbit hS k _ (hb k)
  have hleg : ∀ k, ∃ e e', P.IsLegG (b k) e e' ∧ b (k + 1) = P.cross (b k) e' := fun k => by
    obtain ⟨e, e', hl, h⟩ := hc.isLeg_of_orbit hS (hb k)
    exact ⟨e, e', hl, Option.some.inj ((hb (k + 1)).symm.trans h)⟩
  have hpos : ∀ k, 0 < P.hitTime (b k) := fun k => by
    obtain ⟨e, e', hl, -⟩ := hleg k; exact hl.entry.hitTime_pos
  have hb0 : b 0 = β := (Option.some.inj ((hb 0).symm.trans rfl))
  have hbn : ∀ k, b (n + k) = b k := fun k =>
    Option.some.inj ((hb _).symm.trans ((hc.orbit_add k).trans (hb k)))
  -- the flat disk at the end of a leg
  have hdisc : ∀ c : State ι, (∃ k, c = b k) →
      ∃ e ε D, SideDisc P α s H.Φ c.piece e (P.hitPoint c) u ε D := by
    rintro _ ⟨k, rfl⟩
    obtain ⟨e, e', hl, -⟩ := hleg k
    refine ⟨e', H.side _ e' hl.mem' _ hl.hit u ⟨_, hpos k, fun t h0 ht => ?_⟩⟩
    have := mem_piece_of_lt_hitTime (b k) (t := P.hitTime (b k) - t) (by linarith) (by linarith)
    rwa [hbv, show (b k).pos + (P.hitTime (b k) - t) • u = P.hitPoint (b k) - t • u by
      rw [hitPoint_eq, hbv]; module] at this
  choose! E ε D hD using hdisc
  have hDk : ∀ k, SideDisc P α s H.Φ (b k).piece (E (b k)) (P.hitPoint (b k)) u (ε (b k)) (D (b k))
      :=
    fun k => hD _ ⟨k, rfl⟩
  have hnext : ∀ k, b (k + 1) = P.cross (b k) (E (b k)) := fun k => by
    obtain ⟨e, e', hl, h⟩ := hleg k
    rw [h, side_unique hW hl.mem' (hDk k).mem hl.hit (hDk k).mem_side]
  -- the crossing times
  let τ : ℕ → ℝ := fun k => ∑ j ∈ Finset.range k, P.hitTime (b j)
  have hτs : ∀ k, τ (k + 1) = τ k + P.hitTime (b k) := fun k => Finset.sum_range_succ _ _
  have hτ0 : τ 0 = 0 := by simp [τ]
  have hmono : StrictMono τ := strictMono_nat_of_lt_succ fun k => by
    rw [hτs]; linarith [hpos k]
  have hL : 0 < τ n := by rw [← hτ0]; exact hmono hc.pos
  have hτn : ∀ k, τ (n + k) = τ k + τ n := fun k => by
    show ∑ j ∈ Finset.range (n + k), _ = _
    rw [Finset.sum_range_add]; simp only [hbn]; exact add_comm _ _
  have hτq : ∀ q : ℕ, τ (n * q) = q * τ n := fun q => by
    induction q with
    | zero => simp [hτ0]
    | succ q ih => rw [Nat.mul_succ, add_comm, hτn, ih]; push_cast; ring
  -- free points
  have hfree : ∀ k t, 0 < t → t < P.hitTime (b k) →
      (b k).pos + t • u ∈ P.piece (b k).piece \ P.marked (b k).piece := fun k t h0 ht => by
    obtain ⟨e, e', hl, -⟩ := hleg k
    refine ⟨by have := mem_piece_of_lt_hitTime (b k) h0 ht; rwa [hbv] at this, fun hm => ?_⟩
    exact hl.avoids _ hm t ⟨h0, ht.le⟩ (by rw [hbv])
  -- the point of the surface at the time `t`
  let R : ℝ → S₀ → Prop := fun t x =>
    (∃ k, τ k < t ∧ t < τ (k + 1) ∧ x = H.Φ (b k).piece ((b k).pos + (t - τ k) • u)) ∨
      ∃ k, t = τ (k + 1) ∧ x = D (b k) 0
  have hRex : ∀ t, 0 < t → ∃ x, R t x := fun t ht => by
    have h1 : ∃ k, t ≤ τ (k + 1) := by
      obtain ⟨q, hq⟩ := exists_nat_gt (t / τ n)
      refine ⟨n * q, ?_⟩
      rw [div_lt_iff₀ hL, ← hτq] at hq
      exact hq.le.trans (hmono.monotone (Nat.le_succ _))
    have h2 := Nat.find_spec h1
    have h3 : τ (Nat.find h1) < t := by
      cases hj : Nat.find h1 with
      | zero => rw [hτ0]; exact ht
      | succ j => exact not_le.1 (Nat.find_min h1 (by rw [hj]; exact j.lt_succ_self))
    rcases h2.lt_or_eq with h2 | h2
    · exact ⟨_, Or.inl ⟨_, h3, h2, rfl⟩⟩
    · exact ⟨_, Or.inr ⟨_, h2, rfl⟩⟩
  have hRu : ∀ t x x', R t x → R t x' → x = x' := by
    have hlt : ∀ {j k t}, τ j < t → t < τ (k + 1) → j ≤ k := fun h h' =>
      Nat.lt_succ_iff.1 (hmono.lt_iff_lt.1 (h.trans h'))
    rintro t x x' (⟨k, h1, h2, rfl⟩ | ⟨k, h1, rfl⟩) (⟨j, h3, h4, rfl⟩ | ⟨j, h3, rfl⟩)
    · obtain rfl : k = j := le_antisymm (hlt h1 h4) (hlt h3 h2); rfl
    · exfalso; subst h3
      have a1 := hmono.lt_iff_lt.1 h1
      have a2 := hmono.lt_iff_lt.1 h2
      omega
    · exfalso; subst h1
      have a1 := hmono.lt_iff_lt.1 h3
      have a2 := hmono.lt_iff_lt.1 h4
      omega
    · obtain rfl : k = j := by
        have := hmono.injective (h1.symm.trans h3); omega
      rfl
  have hRp : ∀ t x, R t x → R (t + τ n) x := by
    rintro t x (⟨k, h1, h2, rfl⟩ | ⟨k, h1, rfl⟩)
    · refine Or.inl ⟨n + k, by rw [hτn]; linarith, ?_, ?_⟩
      · rw [add_assoc n, hτn]; linarith
      · rw [hbn, hτn]; congr 3; ring
    · exact Or.inr ⟨n + k, by rw [add_assoc n, hτn, h1], by rw [hbn]⟩
  choose! G hG using hRex
  have hGeq : ∀ t x, 0 < t → R t x → G t = x := fun t x ht h => hRu t _ _ (hG t ht) h
  have hun : 0 < ‖u‖ := norm_pos_iff.2 hu
  have hgeo : ∀ t, 0 < t → GeoAt α G (s • u) t := by
    intro t ht
    rcases hG t ht with ⟨k, h1, h2, -⟩ | ⟨k, h1, -⟩
    · have h3 : GeoAt α (fun t' : ℝ => H.Φ (b k).piece ((b k).pos + (t' - τ k) • u)) (s • u) t := by
        have h4 := (H.flat (b k).piece).at (w := (b k).pos) (v := u) (t := t + -τ k)
          (hfree k _ (by linarith) (by rw [hτs] at h2; linarith))
        simpa only [sub_eq_add_neg] using GeoAt.shift h4
      refine h3.congr ?_
      filter_upwards [Ioo_mem_nhds h1 h2, lt_mem_nhds ht] with t' ht' h0
      exact hGeq t' _ h0 (Or.inl ⟨k, ht'.1, ht'.2, rfl⟩)
    · have hDc := hDk k
      have h3 : GeoAt α (fun t' : ℝ => D (b k) (0 + (t' - t) • u)) (s • u) t := by
        have h4 := hDc.flat.at (w := 0) (v := u) (t := t + -t)
          (by rw [add_neg_cancel, zero_smul, add_zero]; exact mem_ball_self hDc.pos)
        simpa only [sub_eq_add_neg] using GeoAt.shift h4
      refine h3.congr ?_
      have hη : 0 < min (ε (b k) / ‖u‖) (min (P.hitTime (b k)) (P.hitTime (b (k + 1)))) :=
        lt_min (div_pos hDc.pos hun) (lt_min (hpos k) (hpos (k + 1)))
      have hsq : 0 < (u / ((E (b k)).2 - (E (b k)).1)).im ^ 2 := by
        have := hDc.ne; positivity
      filter_upwards [ball_mem_nhds t hη, lt_mem_nhds ht] with t' ht' h0
      rw [mem_ball, Real.dist_eq] at ht'
      have a1 := ht'.trans_le (min_le_left _ _)
      have a2 := ht'.trans_le ((min_le_right _ _).trans (min_le_left _ _))
      have a3 := ht'.trans_le ((min_le_right _ _).trans (min_le_right _ _))
      have a4 : ‖(t' - t) • u‖ < ε (b k) := by
        rw [norm_smul, Real.norm_eq_abs]; exact (lt_div_iff₀ hun).1 a1
      rw [abs_lt] at a2 a3
      have hτk := hτs k
      have hτk' := hτs (k + 1)
      rw [zero_add]
      rcases lt_trichotomy t' t with h5 | h5 | h5
      · rw [(hDc.left _ a4 (by rw [im_smul_div]; nlinarith)).2.2]
        refine hGeq t' _ h0 (Or.inl ⟨k, by linarith, by linarith, ?_⟩)
        rw [hitPoint_eq, hbv]; congr 1
        rw [h1, hτk]; module
      · rw [h5, sub_self, zero_smul]
        exact hGeq t _ ht (Or.inr ⟨k, h1, rfl⟩)
      · rw [(hDc.right _ a4 (by rw [im_smul_div]; nlinarith)).2.2]
        refine hGeq t' _ h0 (Or.inl ⟨k + 1, by linarith, by linarith, ?_⟩)
        rw [hnext k, ← h1]; rfl
  obtain ⟨γ, h1, h2, h3⟩ := exists_periodic_extension hL hgeo fun t ht =>
    hGeq _ _ (by linarith) (hRp t _ (hG t ht))
  have h4 := hfree 0 s₀ hs0 (by rw [hb0]; exact hs1)
  rw [hb0] at h4
  refine ⟨γ, s₀, τ n, h1, ⟨rfl, h4.1, h4.2, ?_⟩, hL, h2⟩
  rw [h3 _ hs0]
  refine hGeq _ _ hs0 (Or.inl ⟨0, by rw [hτ0]; exact hs0, by rw [hτs, hτ0, hb0]; linarith, ?_⟩)
  rw [hb0, hτ0, sub_zero]; rfl

end Laid

end Sat18Cnt
end RationalBilliards
