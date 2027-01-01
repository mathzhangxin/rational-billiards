/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec15_LShape.CylinderToFamily

/-!
# The primitive length is constant on trajectories and on nearby leaves of a cylinder

* `primLength_of_sameTrajectory`: points of one periodic trajectory have the same primitive length;
* `primLength_slide`: so do the points of two leaves of one band.
-/

open Set Filter Topology

namespace RationalBilliards
namespace PolySystem

variable {ι : Type*} {S : PolySystem ι}

lemma primLength_of_sameTrajectory (hW : S.WellFormed) (hR : S.Regular) {a b : State ι}
    (ha : a ∈ S.periodicStates) (h : S.SameTrajectory a b) : S.primLength b = S.primLength a := by
  obtain ⟨c, hc, rfl, M, hM⟩ := exists_curve hW hR ha
  obtain ⟨t, ht, rfl⟩ := hc.of_sameTrajectory hW h
  have h1 := hc.isLeast hW hM
  have h2 := (hc.shift ht.le).isLeast hW (hM.shift ht.le)
  rw [add_zero] at h2
  refine le_antisymm (h2.2 (IsPer.shift h1.1 ht.le)) (h1.2 ⟨h2.1.1, fun s hs => ?_⟩)
  obtain ⟨q, hq⟩ := exists_nat_gt (t / M)
  have h3 : t < q * M := (div_lt_iff₀ hM.1).1 hq
  have h4 := h2.1.2 (s + q * M - t) (by linarith)
  dsimp only at h4
  have hL := h2.1.1
  rw [show t + (s + q * M - t + S.primLength (c t)) = s + S.primLength (c t) + q * M by ring,
    show t + (s + q * M - t) = s + q * M by ring, hM.nat q (by linarith [hL]),
    hM.nat q hs] at h4
  exact h4

variable {β : State ι} {n : ℕ} {η : ℝ}

lemma OnCycle.sameTrajectory (hS : S.IsTranslationSurface) (hc : S.IsCycle β n) {A A' : State ι}
    (h : S.OnCycle β A) (h' : S.OnCycle β A') : S.SameTrajectory A A' := by
  obtain ⟨γ, hγ, s, hs0, hs, rfl⟩ := h
  obtain ⟨γ', hγ', s', hs0', hs', rfl⟩ := h'
  have hcγ := hc.of_mem hS hγ
  rw [← hc.cyc_eq hγ] at hγ'
  obtain ⟨k, hk⟩ := hγ'
  obtain ⟨e, e', hl, -⟩ := hcγ.isLeg hS
  refine ⟨n + k, by have := hc.pos; omega, γ', ?_, rfl, rfl, s', hs0', hs', rfl⟩
  rw [orbit_fwd hS.wellFormed γ hl.entry.vel_ne_zero hs0.le hs hl.regularHit
    (by have := hc.pos; omega), hcγ.orbit_add, hk]

/-- the length of a cycle does not change under a slide -/
lemma Band.sum_hitTime (hS : S.IsTranslationSurface) (hc : S.IsCycle β n) (hB : S.Band β η)
    (γ : ℕ → State ι) (hγ : ∀ k, S.orbit β k = some (γ k)) :
    ∑ k ∈ Finset.range n, S.hitTime (S.slide (γ k) η) = ∑ k ∈ Finset.range n, S.hitTime (γ k) := by
  have hv0 : β.vel ≠ 0 := by obtain ⟨e, he⟩ := hc.entry; exact he.vel_ne_zero
  have h1 : ∀ k, (S.hitTime (S.slide (γ k) η) - S.hitTime (γ k)) • β.vel =
      ((S.slide (γ (k + 1)) η).pos - (γ (k + 1)).pos) - ((S.slide (γ k) η).pos - (γ k).pos) := by
    intro k
    obtain ⟨e, e', hl, hn⟩ := hc.isLeg_of_orbit hS (hγ k)
    rw [hγ (k + 1)] at hn
    obtain ⟨hl', hh⟩ := hB (γ k) ⟨k, hγ k⟩ e e' hl
    have h2 := hl.cross_slide hS hh
    rw [← Option.some.inj hn] at h2
    have h3 := congrArg State.pos h2
    have h4 := congrArg State.pos (Option.some.inj hn)
    have e3 : (S.slide (γ (k + 1)) η).pos = (S.slide (γ k) η).pos +
        S.hitTime (S.slide (γ k) η) • β.vel + S.shift (γ k).piece e' := by
      rw [← h3, ← hc.vel_of_orbit hS k _ (hγ k)]; rfl
    have e4 : (γ (k + 1)).pos = (γ k).pos + S.hitTime (γ k) • β.vel + S.shift (γ k).piece e' := by
      rw [h4, ← hc.vel_of_orbit hS k _ (hγ k)]; rfl
    rw [e3, sub_smul]
    linear_combination (norm := (simp only [Complex.real_smul]; ring)) e4
  have h2 : (∑ k ∈ Finset.range n, (S.hitTime (S.slide (γ k) η) - S.hitTime (γ k))) • β.vel = 0 :=
      by
    rw [Finset.sum_smul, Finset.sum_congr rfl fun k _ => h1 k,
      Finset.sum_range_sub (fun k => (S.slide (γ k) η).pos - (γ k).pos) n]
    have h3 : γ n = γ 0 := by
      have a1 := hc.orbit
      rw [hγ n] at a1
      have a2 : S.orbit β 0 = some β := rfl
      rw [hγ 0] at a2
      rw [Option.some.inj a1, Option.some.inj a2]
    rw [h3, sub_self]
  rcases smul_eq_zero.1 h2 with h3 | h3
  · rw [Finset.sum_sub_distrib] at h3; exact sub_eq_zero.1 h3
  · exact absurd h3 hv0

lemma slide_inj (hS : S.IsTranslationSurface) (hc : S.IsCycle β n) (hB : S.Band β η)
    {γ γ' : State ι} (hγ : γ ∈ S.cyc β) (hγ' : γ' ∈ S.cyc β) (h : S.slide γ η = S.slide γ' η) :
    γ = γ' := by
  have hW := hS.wellFormed
  obtain ⟨k, hk⟩ := id hγ
  obtain ⟨k', hk'⟩ := id hγ'
  obtain ⟨e, e₁, hl, -⟩ := hc.isLeg_of_orbit hS hk
  obtain ⟨e', e₁', hl', -⟩ := hc.isLeg_of_orbit hS hk'
  have h1 := (hB γ hγ _ _ hl).1
  have h2 := (hB γ' hγ' _ _ hl').1
  rw [← h] at h2
  obtain ⟨rfl, -⟩ := h1.unique hW h2
  have hp := congrArg State.piece h
  have hv := congrArg State.vel h
  change γ.piece = γ'.piece at hp
  change γ.vel = γ'.vel at hv
  refine State.ext hp ?_ hv
  have h3 := congrArg State.pos h
  rw [hl.entry.slide_eq hW, hl'.entry.slide_eq hW] at h3
  have h4 : γ.pos + sideDisp γ.vel (e.2 - e.1) η = γ'.pos + sideDisp γ'.vel (e.2 - e.1) η := h3
  rw [hv] at h4
  exact add_right_cancel h4

lemma period_le {A : State ι} {m : ℕ} (h : S.IsPeriodicWith A m) : S.period A ≤ m := by
  classical
  have h0 : S.IsPeriodic A := ⟨m, h⟩
  have hperiod : S.period A = Nat.find h0 := by
    unfold PolySystem.period
    simp only [h0, ↓reduceDIte]
  rw [hperiod]
  exact Nat.find_min' h0 h

/-- **the points of two leaves of one band have the same primitive length** -/
theorem primLength_slide (hS : S.IsTranslationSurface) (hc : S.IsCycle β n) (hu : ‖β.vel‖ = 1)
    (hB : S.Band β η) {A A' : State ι} (hA : S.OnCycle β A)
    (hA' : S.OnCycle (S.slide β η) A') : S.primLength A' = S.primLength A := by
  have hW := hS.wellFormed
  have hAp := hA.mem hS hc hu
  obtain ⟨B, hcB, hvB, horb⟩ := exists_cycle_of_period hS hAp
  set p := S.period A with hp
  have hBβ : B ∈ S.cyc β := by
    obtain ⟨γ, hγ, s, hs0, hs, rfl⟩ := id hA
    have hcγ := hc.of_mem hS hγ
    obtain ⟨e, e', hl, -⟩ := hcγ.isLeg hS
    have h1 := horb 0
    rw [orbit_fwd hW γ hl.entry.vel_ne_zero hs0.le hs hl.regularHit (by omega)] at h1
    rw [← hc.cyc_eq hγ]
    exact ⟨1 + 0, h1⟩
  have hBB : S.Band B η := hB.of_mem hc hBβ
  have hcB' := hBB.isCycle hS hcB
  obtain ⟨γ, hγ⟩ : ∃ γ : ℕ → State ι, ∀ k, S.orbit B k = some (γ k) :=
    ⟨_, fun k => (hcB.exists_orbit k).choose_spec⟩
  -- a point on the last leg of the slid cycle
  have hp0 := hcB.pos
  have hlast : S.step (γ (p - 1)) = some B := by
    have h1 := hcB.orbit
    have h2 : S.orbit B (p - 1 + 1) = S.step (γ (p - 1)) := by
      show (S.orbit B (p - 1)).bind S.step = _
      rw [hγ]; rfl
    rwa [← h2, Nat.sub_add_cancel hp0]
  have hmem : γ (p - 1) ∈ S.cyc B := ⟨_, hγ _⟩
  have hs := hBB.step_slide hS hcB hmem hlast
  have hmem' : S.slide (γ (p - 1)) η ∈ S.cyc (S.slide B η) := hBB.slide_mem hS hcB hmem
  have hcl := hcB'.of_mem hS hmem'
  obtain ⟨e, e', hl, -⟩ := hcl.isLeg hS
  have hT := hl.entry.hitTime_pos hS
  have hu' : ‖B.vel‖ = 1 := by rw [hvB]; exact hAp.2.2.1
  have hvl := hcB'.vel_mem hS hmem'
  change (S.slide (γ (p - 1)) η).vel = B.vel at hvl
  set A₂ := (S.slide (γ (p - 1)) η).fwd (S.hitTime (S.slide (γ (p - 1)) η) / 2) with hA₂
  have hA₂p : A₂ ∈ S.periodicStates :=
    hcl.fwd_mem hS (by rw [hvl]; exact hu') (half_pos hT) (half_lt_self hT)
  have ho : ∀ k, S.orbit A₂ (1 + k) = S.orbit (S.slide B η) k := fun k => by
    rw [hA₂, orbit_fwd hW _ hl.entry.vel_ne_zero (half_pos hT).le (half_lt_self hT) hl.regularHit
      (by omega)]
    exact orbit_of_eq_some (by rw [orbit_one]; exact hs) k
  -- its period
  have hq : S.period A₂ = p := by
    refine le_antisymm (period_le ⟨hp0, ?_, ?_⟩) (period_le ⟨?_, ?_, ?_⟩)
    · rw [ho 0]; rfl
    · rw [add_comm, ho p, ho 0]; exact hcB'.orbit
    · exact (isPeriodicWith_period hA₂p.2.2.2).1
    · rw [horb 0]; rfl
    · have h1 := (isPeriodicWith_period hA₂p.2.2.2).2.2
      rw [add_comm, ho, ho 0] at h1
      rw [add_comm, horb, horb 0, hγ]
      rw [hBB.orbit_slide hS hcB _ _ (hγ _)] at h1
      have h2 := slide_inj hS hcB hBB ⟨_, hγ _⟩ (mem_cyc_self _ B) (Option.some.inj h1)
      rw [h2]; rfl
  have h1 : S.primLength A₂ = S.primLength A := by
    rw [primLength_eq_sum hS hAp hcB hvB horb γ hγ,
      primLength_eq_sum (B := S.slide B η) hS hA₂p (by rw [hq]; exact hcB') hvl.symm ho
        (fun k => S.slide (γ k) η) (fun k => hBB.orbit_slide hS hcB k _ (hγ k)), hq]
    exact hBB.sum_hitTime hS hcB γ hγ
  -- and it lies on the leaf of `A'`
  have hc' := hB.isCycle hS hc
  have h2 : S.OnCycle (S.slide β η) A₂ := by
    have h3 : S.slide B η ∈ S.cyc (S.slide β η) := hB.slide_mem hS hc hBβ
    exact ⟨_, by rw [← hc'.cyc_eq h3]; exact hmem', _, half_pos hT, half_lt_self hT, rfl⟩
  rw [← h1]
  exact primLength_of_sameTrajectory hW hS.regular hA₂p (h2.sameTrajectory hS hc' hA')

end PolySystem
end RationalBilliards
