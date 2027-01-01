/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec14_Billiards.SlitBands
import RationalBilliards.Sec14_Billiards.LocalFiniteness

/-!
# Local finiteness of cylinders, slits allowed

The theorems of `Sec14_Billiards/LocalFiniteness.lean` for the surfaces `IsGlued`, in which a piece
may lie on both
banks of a side (Remark 1.5 (1)); the names carry the suffix `G`.
`finite_familiesUpToG`: finitely many cylinders of length at most `L`.
-/

open Set

namespace RationalBilliards

namespace PolySystem

variable {ι : Type*} {S : PolySystem ι}

/-! ### Short legs -/

variable {γ : State ι} {e e' : ℂ × ℂ}

/-- A short leg cuts a corner: its two sides have a common endpoint near both of its ends. -/
lemma short_legG (hS : S.IsGlued) {ε δ : ℝ}
    (hclose : ∀ i, ∀ e ∈ S.sides i, ∀ e' ∈ S.sides i, e ≠ e' → ∀ x ∈ segment ℝ e.1 e.2,
      ∀ x' ∈ segment ℝ e'.1 e'.2, dist x x' < δ →
      ∃ p, (p = e.1 ∨ p = e.2) ∧ (p = e'.1 ∨ p = e'.2) ∧ dist x p < ε ∧ dist x' p < ε)
    (h : S.IsLegG γ e e') (hu : ‖γ.vel‖ = 1) (hshort : S.hitTime γ < δ) :
    ∃ p, (p = e.1 ∨ p = e.2) ∧ (p = e'.1 ∨ p = e'.2) ∧ dist γ.pos p < ε ∧
      dist (S.hitPoint γ) p < ε := by
  have hne : e ≠ e' := by
    rintro rfl
    refine h.entry.im_ne hS.wellFormed ?_
    have h1 := im_zero_of_side (hS.wellFormed.side_ne _ e h.entry.mem)
      (openSegment_subset_segment ℝ _ _ h.entry.pos) (openSegment_subset_segment ℝ _ _ h.hit)
    rw [hitPoint_eq, add_sub_cancel_left, im_smul_div] at h1
    exact (mul_eq_zero.1 h1).resolve_left h.entry.hitTime_pos.ne'
  have hT := h.entry.hitTime_pos
  have hd : dist γ.pos (S.hitPoint γ) < δ := by
    have : S.hitPoint γ = γ.pos + S.hitTime γ • γ.vel := rfl
    rw [this, dist_eq_norm, sub_add_cancel_left, norm_neg, norm_smul, hu, mul_one,
      Real.norm_of_nonneg hT.le]
    exact hshort
  exact hclose γ.piece e h.entry.mem e' h.mem' hne γ.pos
    (openSegment_subset_segment ℝ _ _ h.entry.pos) _
    (openSegment_subset_segment ℝ _ _ h.hit) hd

/-- The vector from an endpoint of the entry side to the entry point is a positive multiple of
the direction of the side from that endpoint, and the velocity is transverse to it. -/
lemma IsEntryG.exists_dir (hW : S.WellFormed) (h : S.IsEntryG γ e) {p : ℂ} (hp : p = e.1 ∨ p = e.2)
    :
    ∃ d : ℂ, ∃ θ : ℝ, (d = e.2 - e.1 ∨ d = e.1 - e.2) ∧ γ.pos - p = θ • d ∧
      (γ.vel / d).im ≠ 0 := by
  obtain ⟨a, b, ha, hb, hab, hpos⟩ := h.pos
  rcases hp with rfl | rfl
  · refine ⟨e.2 - e.1, b, Or.inl rfl, ?_, h.im_ne hW⟩
    have ha' : a = 1 - b := by linarith
    rw [← hpos, ha']
    module
  · refine ⟨e.1 - e.2, a, Or.inr rfl, ?_, ?_⟩
    · have hb' : b = 1 - a := by linarith
      rw [← hpos, hb']
      module
    · rw [show e.1 - e.2 = -(e.2 - e.1) by ring, div_neg, Complex.neg_im]
      exact neg_ne_zero.2 (h.im_ne hW)

/-! ### A run of short legs has bounded length -/

/-- Among the first `D + 1` legs of a closed trajectory, one has length at least `δ`. -/
theorem exists_long_leg_auxG [Finite ι] (hS : S.IsGlued) :
    ∃ δ > 0, ∃ D : ℕ, ∀ (β : State ι) (n : ℕ), S.IsCycleG β n → ‖β.vel‖ = 1 →
      ∀ γ : ℕ → State ι, (∀ k, S.orbit β k = some (γ k)) →
      ∃ j ≤ D, δ ≤ S.hitTime (γ j) := by
  classical
  have hW := hS.wellFormed
  cases nonempty_fintype ι
  obtain ⟨ε₁, hε₁, hside⟩ := exists_half_side hW
  obtain ⟨δ, hδ, hclose⟩ := exists_delta hW hε₁
  let Dset : Finset ℂ := Finset.univ.biUnion fun i : ι =>
    (S.sides i).image (fun e => e.2 - e.1) ∪ (S.sides i).image (fun e => e.1 - e.2)
  refine ⟨δ, hδ, Dset.card, fun β n hc hu γ hγ => ?_⟩
  by_contra hcon
  push Not at hcon
  have hlegs : ∀ k, ∃ e e', S.IsLegG (γ k) e e' ∧ γ (k + 1) = S.cross (γ k) e' := by
    intro k
    obtain ⟨e, e', hl, hn⟩ := hc.isLeg_of_orbit hS (hγ k)
    rw [hγ (k + 1)] at hn
    exact ⟨e, e', hl, Option.some.inj hn⟩
  choose e e' hleg hnext using hlegs
  have hvel : ∀ k, (γ k).vel = β.vel := fun k => hc.vel_of_orbit hS k _ (hγ k)
  have hunit : ∀ k, ‖(γ k).vel‖ = 1 := fun k => by rw [hvel k]; exact hu
  have hglue : ∀ k, e (k + 1) = S.glue (γ k).piece (e' k) := by
    intro k
    have h1 := (hleg k).cross_entry hS
    rw [← hnext k] at h1
    exact (hleg (k + 1)).entry.unique hW h1
  have hT0 : ∀ k, 0 < S.hitTime (γ k) := fun k => (hleg k).entry.hitTime_pos
  let T : ℕ → ℝ := fun j => ∑ i ∈ Finset.range j, S.hitTime (γ i)
  have hTsucc : ∀ j, T (j + 1) = T j + S.hitTime (γ j) := fun j => Finset.sum_range_succ _ j
  have hTmono : StrictMono T := strictMono_nat_of_lt_succ fun j => by
    rw [hTsucc]; linarith [hT0 j]
  obtain ⟨p0, hp0, -, hp0d, -⟩ :=
    short_legG hS hclose (hleg 0) (hunit 0) (hcon 0 (Nat.zero_le _))
  -- the corner is the same vertex along the run
  have hanchor : ∀ j, j ≤ Dset.card → ∃ p, (p = (e j).1 ∨ p = (e j).2) ∧
      dist (γ j).pos p < ε₁ ∧ (γ j).pos - p = (γ 0).pos - p0 + T j • β.vel := by
    intro j
    induction j with
    | zero =>
      intro _
      refine ⟨p0, hp0, hp0d, ?_⟩
      have : T 0 = 0 := Finset.sum_range_zero _
      rw [this, zero_smul, add_zero]
    | succ j ih =>
      intro hj
      obtain ⟨p, hp, hpd, hpu⟩ := ih (by omega)
      obtain ⟨q, hq, hq', hqd, hqh⟩ :=
        short_legG hS hclose (hleg j) (hunit j) (hcon j (by omega))
      have hqp : q = p := by
        by_contra hne
        have hlen := hside _ _ (hleg j).entry.mem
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
      · rw [hglue j]
        rcases hq' with h | h
        · right
          rw [h]
          rfl
        · left
          rw [h]
          rfl
      · rw [hnext j]
        show dist (S.hitPoint (γ j) + S.shift (γ j).piece (e' j))
          (q + S.shift (γ j).piece (e' j)) < ε₁
        rw [dist_add_right]
        exact hqh
      · rw [hnext j, hTsucc, add_smul]
        show S.hitPoint (γ j) + S.shift (γ j).piece (e' j) - (q + S.shift (γ j).piece (e' j)) = _
        have hh : S.hitPoint (γ j) = (γ j).pos + S.hitTime (γ j) • β.vel := by
          rw [← hvel j]; rfl
        rw [hh]
        calc (γ j).pos + S.hitTime (γ j) • β.vel + S.shift (γ j).piece (e' j) -
              (q + S.shift (γ j).piece (e' j))
            = ((γ j).pos - q) + S.hitTime (γ j) • β.vel := by abel
          _ = _ := by rw [hpu]; abel
  -- the directions of the sides crossed
  have hdir : ∀ j, j ≤ Dset.card → ∃ d : ℂ, ∃ θ : ℝ, d ∈ Dset ∧
      (γ 0).pos - p0 + T j • β.vel = θ • d ∧ (β.vel / d).im ≠ 0 := by
    intro j hj
    obtain ⟨p, hp, -, hpu⟩ := hanchor j hj
    obtain ⟨d, θ, hd, hθ, him⟩ := (hleg j).entry.exists_dir hS.wellFormed hp
    refine ⟨d, θ, ?_, by rw [← hpu]; exact hθ, by rw [← hvel j]; exact him⟩
    refine Finset.mem_biUnion.2 ⟨(γ j).piece, Finset.mem_univ _, Finset.mem_union.2 ?_⟩
    rcases hd with h | h
    · exact Or.inl (Finset.mem_image.2 ⟨e j, (hleg j).entry.mem, h.symm⟩)
    · exact Or.inr (Finset.mem_image.2 ⟨e j, (hleg j).entry.mem, h.symm⟩)
  choose! d θ hd using hdir
  have key : ∀ x y, x < y → y ≤ Dset.card → d x = d y → False := by
    intro x y hlt hy hdd
    have hx : x ≤ Dset.card := by omega
    have h1 := (hd x hx).2.1
    have h2 := (hd y hy).2.1
    rw [← hdd] at h2
    exact (hd x hx).2.2 (im_div_eq_zero_of_two (hTmono hlt) h1 h2)
  obtain ⟨x, hx, y, hy, hxy, hdxy⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    (s := Finset.range (Dset.card + 1)) (t := Dset) (f := d) (by simp)
    (fun a ha => (hd a (Finset.mem_range_succ_iff.1 ha)).1)
  rcases lt_or_gt_of_ne hxy with h | h
  · exact key x y h (Finset.mem_range_succ_iff.1 hy) hdxy
  · exact key y x h (Finset.mem_range_succ_iff.1 hx) hdxy.symm

/-- Among any `D + 1` consecutive legs of a closed trajectory, one has length at least `δ`. -/
theorem exists_long_legG [Finite ι] (hS : S.IsGlued) :
    ∃ δ > 0, ∃ D : ℕ, ∀ (β : State ι) (n : ℕ), S.IsCycleG β n → ‖β.vel‖ = 1 →
      ∀ γ : ℕ → State ι, (∀ k, S.orbit β k = some (γ k)) →
      ∀ k₀, ∃ j ≤ D, δ ≤ S.hitTime (γ (k₀ + j)) := by
  obtain ⟨δ, hδ, D, h⟩ := exists_long_leg_auxG hS
  refine ⟨δ, hδ, D, fun β n hc hu γ hγ k₀ => ?_⟩
  refine h (γ k₀) n (hc.of_orbit hS (hγ k₀))
    (by rw [hc.vel_of_orbit hS k₀ _ (hγ k₀)]; exact hu) (fun j => γ (k₀ + j)) (fun j => ?_)
  rw [← orbit_of_eq_some (hγ k₀) j]
  exact hγ (k₀ + j)

/-- **The number of crossings is bounded by the length**: a closed trajectory with `n` crossings
and length `ℓ` satisfies `n δ ≤ (D + 1) ℓ`. -/
theorem exists_crossing_boundG [Finite ι] (hS : S.IsGlued) :
    ∃ δ > 0, ∃ D : ℕ, ∀ (β : State ι) (n : ℕ), S.IsCycleG β n → ‖β.vel‖ = 1 →
      ∀ γ : ℕ → State ι, (∀ k, S.orbit β k = some (γ k)) →
      (n : ℝ) * δ ≤ (D + 1) * ∑ k ∈ Finset.range n, S.hitTime (γ k) := by
  obtain ⟨δ, hδ, D, h⟩ := exists_long_legG hS
  refine ⟨δ, hδ, D, fun β n hc hu γ hγ => ?_⟩
  have hT0 : ∀ k, 0 ≤ S.hitTime (γ k) := fun k => by
    obtain ⟨e, e', hl, -⟩ := hc.isLeg_of_orbit hS (hγ k)
    exact (hl.entry.hitTime_pos).le
  have hper : ∀ q x, γ (n * q + x) = γ x := fun q x => by
    have := hc.orbit_mul_add q x
    rw [hγ, hγ] at this
    exact Option.some.inj this
  have hblock : ∀ q : ℕ,
      (q : ℝ) * δ ≤ ∑ k ∈ Finset.range (q * (D + 1)), S.hitTime (γ k) := by
    intro q
    induction q with
    | zero => simp
    | succ q ih =>
      rw [Nat.succ_mul, Finset.sum_range_add]
      obtain ⟨j, hj, hjδ⟩ := h β n hc hu γ hγ (q * (D + 1))
      have : δ ≤ ∑ x ∈ Finset.range (D + 1), S.hitTime (γ (q * (D + 1) + x)) :=
        hjδ.trans (Finset.single_le_sum (f := fun x => S.hitTime (γ (q * (D + 1) + x)))
          (fun x _ => hT0 _) (Finset.mem_range_succ_iff.2 hj))
      push_cast
      linarith
  have hsum : ∀ q : ℕ, ∑ k ∈ Finset.range (n * q), S.hitTime (γ k) =
      q * ∑ k ∈ Finset.range n, S.hitTime (γ k) := by
    intro q
    induction q with
    | zero => simp
    | succ q ih =>
      rw [Nat.mul_succ, Finset.sum_range_add, ih]
      simp only [hper]
      push_cast
      ring
  have := hblock n
  rw [hsum (D + 1)] at this
  push_cast at this
  exact this

/-! ### Holonomy -/

variable {β : State ι} {n : ℕ}

/-- **Holonomy of a closed trajectory**: its length times its direction is minus the sum of the
gluing translations of the sides it crosses. -/
lemma IsCycleG.holonomy (hS : S.IsGlued) (hc : S.IsCycleG β n) (γ : ℕ → State ι)
    (hγ : ∀ k, S.orbit β k = some (γ k)) :
    ∃ s : ℕ → ℂ, (∀ k, s k ∈ S.shiftSet) ∧
      (∑ k ∈ Finset.range n, S.hitTime (γ k)) • β.vel = -∑ k ∈ Finset.range n, s k := by
  have hlegs : ∀ k, ∃ e', e' ∈ S.sides (γ k).piece ∧
      (γ (k + 1)).pos = (γ k).pos + S.hitTime (γ k) • β.vel + S.shift (γ k).piece e' := by
    intro k
    obtain ⟨e, e', hl, hn⟩ := hc.isLeg_of_orbit hS (hγ k)
    rw [hγ (k + 1)] at hn
    refine ⟨e', hl.mem', ?_⟩
    rw [Option.some.inj hn, ← hc.vel_of_orbit hS k _ (hγ k)]
    rfl
  choose e' he' hpos using hlegs
  refine ⟨fun k => S.shift (γ k).piece (e' k),
    fun k => Set.mem_iUnion.2 ⟨_, _, he' k, rfl⟩, ?_⟩
  have htel : ∑ k ∈ Finset.range n, ((γ (k + 1)).pos - (γ k).pos) = (γ n).pos - (γ 0).pos :=
    Finset.sum_range_sub (fun k => (γ k).pos) n
  have hn0 : γ n = γ 0 := by
    have h1 := hc.orbit
    rw [hγ n] at h1
    have h2 : S.orbit β 0 = some β := rfl
    rw [hγ 0] at h2
    rw [Option.some.inj h1, Option.some.inj h2]
  rw [hn0, sub_self] at htel
  have hstep : ∀ k, (γ (k + 1)).pos - (γ k).pos =
      S.hitTime (γ k) • β.vel + S.shift (γ k).piece (e' k) := fun k => by
    rw [hpos k]; abel
  simp only [hstep, Finset.sum_add_distrib, ← Finset.sum_smul] at htel
  exact eq_neg_of_add_eq_zero_left htel

/-! ### Periodic states and cycles -/

/-- The boundary states of a periodic state form a cycle with `period` crossings. -/
lemma exists_cycle_of_periodG (hS : S.IsGlued) {A : State ι}
    (hA : A ∈ S.periodicStates) :
    ∃ B, S.IsCycleG B (S.period A) ∧ B.vel = A.vel ∧ ∀ k, S.orbit A (1 + k) = S.orbit B k := by
  have hW := hS.wellFormed
  obtain ⟨hmem, -, hu, hper⟩ := hA
  obtain ⟨hm, hsome, hper'⟩ := isPeriodicWith_period hper
  have hv : A.vel ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hu
    exact zero_ne_one hu
  have hT := hitTime_pos_of_mem hW A hv hmem
  obtain ⟨B, hB⟩ := Option.isSome_iff_exists.1 hsome
  have hstep : S.step A = some B := hB
  obtain ⟨hav, eB, heB, hpB⟩ := regularHit_of_step_eq_some hstep
  have hB' : B = S.cross A eB := by
    rw [PolySystem.step_eq hW A hav heB hpB, hS.lin_eq _ _ heB] at hstep
    exact (Option.some.inj hstep).symm
  have hentry : S.IsEntryG B (S.glue A.piece eB) := by
    rw [hB']; exact cross_isEntryG hS hT hv heB hpB
  refine ⟨B, ⟨hm, ⟨_, hentry⟩, ?_⟩, by rw [hB']; rfl, fun k => orbit_of_eq_some hB k⟩
  rw [← orbit_of_eq_some hB (S.period A), add_comm, hper', hB]

/-- The primitive length of a periodic state is the length of its cycle. -/
lemma primLength_eq_sumG (hS : S.IsGlued) {A B : State ι}
    (hA : A ∈ S.periodicStates) (hc : S.IsCycleG B (S.period A)) (hv : B.vel = A.vel)
    (horb : ∀ k, S.orbit A (1 + k) = S.orbit B k) (γ : ℕ → State ι)
    (hγ : ∀ k, S.orbit B k = some (γ k)) :
    S.primLength A = ∑ k ∈ Finset.range (S.period A), S.hitTime (γ k) := by
  unfold PolySystem.primLength
  rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [horb k, hγ k]
  show S.hitTime (γ k) * ‖(γ k).vel‖ = _
  rw [hc.vel_of_orbit hS k _ (hγ k), hv, hA.2.2.1, mul_one]

/-! ### Local finiteness -/

/-- **Local finiteness.** A translation surface presented by finitely many polygonal pieces has
only finitely many periodic families (cylinders) of primitive length at most `L`. -/
theorem finite_familiesUpToG [Finite ι] (hS : S.IsGlued) (L : ℝ) :
    (S.familiesUpTo L).Finite := by
  obtain ⟨δ, hδ, D, hbound⟩ := exists_crossing_boundG hS
  have hV : ((fun w : ℂ => -((‖w‖⁻¹ : ℝ) • w)) ''
      sumsUpTo S.shiftSet ⌈(D + 1) * L / δ⌉₊).Finite :=
    (sumsUpTo_finite S.finite_shiftSet _).image _
  have hsub : S.familiesUpTo L ⊆
      ⋃ v ∈ (fun w : ℂ => -((‖w‖⁻¹ : ℝ) • w)) '' sumsUpTo S.shiftSet ⌈(D + 1) * L / δ⌉₊,
        {F : S.Family | ∃ A : S.periodicStates,
          (Quotient.mk S.familySetoid A : S.Family) = F ∧ A.1.vel = v} := by
    intro F hF
    obtain ⟨A, rfl⟩ := Quotient.exists_rep F
    have hL : S.primLength A.1 ≤ L := hF A rfl
    refine Set.mem_iUnion₂.2 ⟨A.1.vel, ?_, A, rfl, rfl⟩
    obtain ⟨B, hc, hv, horb⟩ := exists_cycle_of_periodG hS A.2
    have hex : ∀ k, ∃ g, S.orbit B k = some g := hc.exists_orbit
    choose γ hγ using hex
    have hprim := primLength_eq_sumG hS A.2 hc hv horb γ hγ
    have hu : ‖B.vel‖ = 1 := by rw [hv]; exact A.2.2.2.1
    have hcount := hbound B _ hc hu γ hγ
    rw [← hprim] at hcount
    obtain ⟨s, hs, hhol⟩ := hc.holonomy hS γ hγ
    rw [← hprim, hv] at hhol
    have hD : (0 : ℝ) < (D : ℝ) + 1 := by positivity
    have hℓ : 0 < S.primLength A.1 := by
      have h1 : 0 < ((D : ℝ) + 1) * S.primLength A.1 :=
        lt_of_lt_of_le (mul_pos (Nat.cast_pos.2 hc.pos) hδ) hcount
      exact (mul_pos_iff_of_pos_left hD).1 h1
    have hn : S.period A.1 ≤ ⌈(D + 1) * L / δ⌉₊ := by
      have h1 : (S.period A.1 : ℝ) ≤ (D + 1) * L / δ := by
        rw [le_div_iff₀ hδ]
        exact hcount.trans (mul_le_mul_of_nonneg_left hL hD.le)
      exact_mod_cast h1.trans (Nat.le_ceil _)
    refine ⟨_, sum_mem_sumsUpTo s hs _ _ hn, ?_⟩
    have hnorm : ‖∑ k ∈ Finset.range (S.period A.1), s k‖ = S.primLength A.1 := by
      have := congrArg norm hhol
      rw [norm_smul, norm_neg, A.2.2.2.1, mul_one, Real.norm_of_nonneg hℓ.le] at this
      exact this.symm
    show -((‖∑ k ∈ Finset.range (S.period A.1), s k‖⁻¹ : ℝ) •
      ∑ k ∈ Finset.range (S.period A.1), s k) = A.1.vel
    rw [hnorm, ← smul_neg, ← hhol, smul_smul, inv_mul_cancel₀ hℓ.ne', one_smul]
  exact (hV.biUnion fun v _ => finite_families_of_directionG hS v).subset hsub

end PolySystem

end RationalBilliards
