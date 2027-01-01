/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec14_Billiards.Bands

/-!
# Local finiteness of cylinders on a translation surface

A translation surface presented by finitely many polygonal pieces has only finitely many periodic
families (cylinders) of primitive length at most `L` (`PolySystem.finite_familiesUpTo'`).

The proof is elementary and self-contained:

* **Short legs cut a corner** (`short_leg`).  By compactness there is `δ > 0` such that a leg of
  length `< δ` runs between two sides with a common endpoint `p`, and both of its ends are within
  `ε₁` of `p`, where `2 ε₁` is at most the length of every side.
* **A run of short legs turns around one vertex** and has bounded length
  (`exists_long_leg`).  Along consecutive short legs the corner is the same vertex of the
  surface, so the vectors `u_j` from the vertex to the successive crossing points satisfy
  `u_{j+1} = u_j + t_j v`; since `u_j` is a positive multiple of the direction of the side
  crossed, and the trajectory is transverse to the sides, the directions of the sides crossed are
  pairwise distinct.  Hence among any `D + 1` consecutive legs one has length `≥ δ`, where `D` is
  the number of oriented side directions.
* **The number of crossings is bounded by the length** (`exists_crossing_bound`):
  `n δ ≤ (D + 1) ℓ` for a closed trajectory of length `ℓ` with `n` crossings.
* **Holonomy** (`IsCycle.holonomy`): `ℓ v = -∑ shifts`, so the unit direction `v` of a closed
  trajectory of length `≤ L` is determined by a sum of boundedly many gluing translations; there
  are finitely many such sums.
* In each direction there are finitely many families (`finite_families_of_direction`).
-/

open Set

namespace RationalBilliards

namespace PolySystem

variable {ι : Type*} {S : PolySystem ι}

/-! ### Two sides are close only near a common endpoint -/

/-- A common point of two distinct sides of a piece is an endpoint of both. -/
lemma eq_endpoint_of_mem_segments (hW : S.WellFormed) {i : ι} {e e' : ℂ × ℂ}
    (he : e ∈ S.sides i) (he' : e' ∈ S.sides i) (hne : e ≠ e') {x : ℂ}
    (hx : x ∈ segment ℝ e.1 e.2) (hx' : x ∈ segment ℝ e'.1 e'.2) :
    (x = e.1 ∨ x = e.2) ∧ (x = e'.1 ∨ x = e'.2) := by
  constructor
  · have h := hx
    rw [← insert_endpoints_openSegment] at h
    rcases h with h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · exact absurd hx' (Set.disjoint_left.1 (hW.sides_disjoint i e he e' he' hne) h)
  · have h := hx'
    rw [← insert_endpoints_openSegment] at h
    rcases h with h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · exact absurd hx (Set.disjoint_left.1 (hW.sides_disjoint i e' he' e he (Ne.symm hne)) h)

lemma isCompact_segment' (x y : ℂ) : IsCompact (segment ℝ x y) := by
  rw [segment_eq_image']
  exact isCompact_Icc.image (by fun_prop)

/-- Two distinct sides of a piece come `δ`-close only `ε`-near a common endpoint. -/
lemma exists_delta_pair (hW : S.WellFormed) {i : ι} {e e' : ℂ × ℂ} (he : e ∈ S.sides i)
    (he' : e' ∈ S.sides i) (hne : e ≠ e') {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ x ∈ segment ℝ e.1 e.2, ∀ x' ∈ segment ℝ e'.1 e'.2, dist x x' < δ →
      ∃ p, (p = e.1 ∨ p = e.2) ∧ (p = e'.1 ∨ p = e'.2) ∧ dist x p < ε ∧ dist x' p < ε := by
  let F : Set ℂ := {p | (p = e.1 ∨ p = e.2) ∧ (p = e'.1 ∨ p = e'.2)}
  let K : Set (ℂ × ℂ) := (segment ℝ e.1 e.2 ×ˢ segment ℝ e'.1 e'.2) ∩
    ⋂ p ∈ F, ({z : ℂ × ℂ | ε ≤ dist z.1 p} ∪ {z : ℂ × ℂ | ε ≤ dist z.2 p})
  have hKc : IsCompact K := by
    refine IsCompact.inter_right ((isCompact_segment' _ _).prod (isCompact_segment' _ _)) ?_
    refine isClosed_biInter fun p _ => IsClosed.union ?_ ?_
    · exact isClosed_le continuous_const (continuous_fst.dist continuous_const)
    · exact isClosed_le continuous_const (continuous_snd.dist continuous_const)
  have hmemK : ∀ x ∈ segment ℝ e.1 e.2, ∀ x' ∈ segment ℝ e'.1 e'.2,
      (¬ ∃ p, (p = e.1 ∨ p = e.2) ∧ (p = e'.1 ∨ p = e'.2) ∧ dist x p < ε ∧ dist x' p < ε) →
      (x, x') ∈ K := by
    intro x hx x' hx' hcon
    refine ⟨⟨hx, hx'⟩, Set.mem_iInter₂.2 fun p hp => ?_⟩
    by_contra h
    have h1 : ¬ ε ≤ dist x p := fun h1 => h (Or.inl h1)
    have h2 : ¬ ε ≤ dist x' p := fun h2 => h (Or.inr h2)
    exact hcon ⟨p, hp.1, hp.2, not_le.1 h1, not_le.1 h2⟩
  rcases K.eq_empty_or_nonempty with hemp | hne'
  · refine ⟨1, one_pos, fun x hx x' hx' _ => ?_⟩
    by_contra hcon
    have := hmemK x hx x' hx' hcon
    rw [hemp] at this
    exact this
  · obtain ⟨z₀, hz₀, hmin⟩ := hKc.exists_isMinOn hne'
      (f := fun z : ℂ × ℂ => dist z.1 z.2) (continuous_fst.dist continuous_snd).continuousOn
    have hpos : 0 < dist z₀.1 z₀.2 := by
      rw [dist_pos]
      intro heq
      have hz2 : z₀.1 ∈ segment ℝ e'.1 e'.2 := by rw [heq]; exact hz₀.1.2
      obtain ⟨h1, h2⟩ := eq_endpoint_of_mem_segments hW he he' hne hz₀.1.1 hz2
      have h3 := Set.mem_iInter₂.1 hz₀.2 z₀.1 ⟨h1, h2⟩
      rcases h3 with h | h
      · have h' : ε ≤ dist z₀.1 z₀.1 := h
        rw [dist_self] at h'
        linarith
      · have h' : ε ≤ dist z₀.2 z₀.1 := h
        rw [heq, dist_self] at h'
        linarith
    refine ⟨dist z₀.1 z₀.2, hpos, fun x hx x' hx' hlt => ?_⟩
    by_contra hcon
    have h := isMinOn_iff.1 hmin _ (hmemK x hx x' hx' hcon)
    exact absurd hlt (not_lt.2 h)

/-- The uniform version of `exists_delta_pair`. -/
lemma exists_delta [Finite ι] (hW : S.WellFormed) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ i, ∀ e ∈ S.sides i, ∀ e' ∈ S.sides i, e ≠ e' → ∀ x ∈ segment ℝ e.1 e.2,
      ∀ x' ∈ segment ℝ e'.1 e'.2, dist x x' < δ →
      ∃ p, (p = e.1 ∨ p = e.2) ∧ (p = e'.1 ∨ p = e'.2) ∧ dist x p < ε ∧ dist x' p < ε := by
  have hO : {D : ι × (ℂ × ℂ) × (ℂ × ℂ) | D.2.1 ∈ S.sides D.1 ∧ D.2.2 ∈ S.sides D.1 ∧
      D.2.1 ≠ D.2.2}.Finite := by
    have hsub : {D : ι × (ℂ × ℂ) × (ℂ × ℂ) | D.2.1 ∈ S.sides D.1 ∧ D.2.2 ∈ S.sides D.1 ∧
        D.2.1 ≠ D.2.2} ⊆ ⋃ i : ι, (fun p : (ℂ × ℂ) × (ℂ × ℂ) => (i, p)) ''
          ((↑(S.sides i) : Set (ℂ × ℂ)) ×ˢ (↑(S.sides i) : Set (ℂ × ℂ))) := by
      rintro ⟨i, e, e'⟩ ⟨h1, h2, -⟩
      exact Set.mem_iUnion.2 ⟨i, (e, e'), ⟨h1, h2⟩, rfl⟩
    exact (Set.finite_iUnion fun i =>
      (((S.sides i).finite_toSet.prod (S.sides i).finite_toSet).image _)).subset hsub
  obtain ⟨δ, hδ, h⟩ := exists_pos_forall_finite hO
    (P := fun D t => ∀ x ∈ segment ℝ D.2.1.1 D.2.1.2, ∀ x' ∈ segment ℝ D.2.2.1 D.2.2.2,
      dist x x' ≤ |t| → ∃ p, (p = D.2.1.1 ∨ p = D.2.1.2) ∧ (p = D.2.2.1 ∨ p = D.2.2.2) ∧
        dist x p < ε ∧ dist x' p < ε) (by
      rintro ⟨i, e, e'⟩ ⟨h1, h2, h3⟩
      obtain ⟨δ₀, hδ₀, h⟩ := exists_delta_pair hW h1 h2 h3 hε
      exact ⟨δ₀, hδ₀, fun t ht x hx x' hx' hd => h x hx x' hx' (lt_of_le_of_lt hd ht)⟩)
  refine ⟨δ / 2, half_pos hδ, fun i e he e' he' hne x hx x' hx' hd => ?_⟩
  have habs : |δ / 2| < δ := by rw [abs_of_pos (half_pos hδ)]; linarith
  exact h (i, e, e') ⟨he, he', hne⟩ (δ / 2) habs x hx x' hx'
    (by rw [abs_of_pos (half_pos hδ)]; exact hd.le)

/-- A positive number at most half the length of every side. -/
lemma exists_half_side [Finite ι] (hW : S.WellFormed) :
    ∃ ε > 0, ∀ i, ∀ e ∈ S.sides i, 2 * ε ≤ dist e.1 e.2 := by
  have hO : {D : ι × (ℂ × ℂ) | D.2 ∈ S.sides D.1}.Finite := by
    have hsub : {D : ι × (ℂ × ℂ) | D.2 ∈ S.sides D.1} ⊆
        ⋃ i : ι, (fun p : ℂ × ℂ => (i, p)) '' (↑(S.sides i) : Set (ℂ × ℂ)) := by
      rintro ⟨i, e⟩ h
      exact Set.mem_iUnion.2 ⟨i, e, h, rfl⟩
    exact (Set.finite_iUnion fun i => ((S.sides i).finite_toSet.image _)).subset hsub
  obtain ⟨ε, hε, h⟩ := exists_pos_forall_finite hO
    (P := fun D t => 2 * |t| ≤ dist D.2.1 D.2.2) (by
      rintro ⟨i, e⟩ h
      have hpos : 0 < dist e.1 e.2 := dist_pos.2 (hW.side_ne i e h)
      exact ⟨dist e.1 e.2 / 2, half_pos hpos, fun t ht => by
        show 2 * |t| ≤ dist e.1 e.2
        linarith⟩)
  refine ⟨ε / 2, half_pos hε, fun i e he => ?_⟩
  have habs : |ε / 2| < ε := by rw [abs_of_pos (half_pos hε)]; linarith
  have := h (i, e) he (ε / 2) habs
  rwa [abs_of_pos (half_pos hε)] at this

/-! ### Short legs -/

variable {γ : State ι} {e e' : ℂ × ℂ}

/-- A short leg cuts a corner: its two sides have a common endpoint near both of its ends. -/
lemma short_leg (hS : S.IsTranslationSurface) {ε δ : ℝ}
    (hclose : ∀ i, ∀ e ∈ S.sides i, ∀ e' ∈ S.sides i, e ≠ e' → ∀ x ∈ segment ℝ e.1 e.2,
      ∀ x' ∈ segment ℝ e'.1 e'.2, dist x x' < δ →
      ∃ p, (p = e.1 ∨ p = e.2) ∧ (p = e'.1 ∨ p = e'.2) ∧ dist x p < ε ∧ dist x' p < ε)
    (h : S.IsLeg γ e e') (hu : ‖γ.vel‖ = 1) (hshort : S.hitTime γ < δ) :
    ∃ p, (p = e.1 ∨ p = e.2) ∧ (p = e'.1 ∨ p = e'.2) ∧ dist γ.pos p < ε ∧
      dist (S.hitPoint γ) p < ε := by
  have hne : e ≠ e' := by
    rintro rfl
    have h1 := h.entry.im_pos
    have h2 := h.exit_im_neg hS
    linarith
  have hT := h.entry.hitTime_pos hS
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
lemma IsEntry.exists_dir (h : S.IsEntry γ e) {p : ℂ} (hp : p = e.1 ∨ p = e.2) :
    ∃ d : ℂ, ∃ θ : ℝ, (d = e.2 - e.1 ∨ d = e.1 - e.2) ∧ γ.pos - p = θ • d ∧
      (γ.vel / d).im ≠ 0 := by
  obtain ⟨a, b, ha, hb, hab, hpos⟩ := h.pos
  rcases hp with rfl | rfl
  · refine ⟨e.2 - e.1, b, Or.inl rfl, ?_, h.im_pos.ne'⟩
    have ha' : a = 1 - b := by linarith
    rw [← hpos, ha']
    module
  · refine ⟨e.1 - e.2, a, Or.inr rfl, ?_, ?_⟩
    · have hb' : b = 1 - a := by linarith
      rw [← hpos, hb']
      module
    · rw [show e.1 - e.2 = -(e.2 - e.1) by ring, div_neg, Complex.neg_im]
      have := h.im_pos
      intro h0
      linarith

/-- If two points of a line of direction `v` are multiples of the same vector `d`, then `v` is
parallel to `d`. -/
lemma im_div_eq_zero_of_two {u v d : ℂ} {T T' θ θ' : ℝ} (hT : T < T')
    (h : u + T • v = θ • d) (h' : u + T' • v = θ' • d) : (v / d).im = 0 := by
  have h1 : (T' - T) • v = (θ' - θ) • d := by
    have : (T' - T) • v = (u + T' • v) - (u + T • v) := by module
    rw [this, h, h']
    module
  have h2 : T' - T ≠ 0 := by
    have : 0 < T' - T := by linarith
    exact this.ne'
  have hv : v = ((T' - T)⁻¹ * (θ' - θ)) • d := by
    rw [mul_smul, ← h1, smul_smul, inv_mul_cancel₀ h2, one_smul]
  rw [hv, im_smul_div]
  rcases eq_or_ne d 0 with rfl | hd
  · simp
  · rw [div_self hd]
    simp

/-! ### A run of short legs has bounded length -/

/-- Among the first `D + 1` legs of a closed trajectory, one has length at least `δ`. -/
theorem exists_long_leg_aux [Finite ι] (hS : S.IsTranslationSurface) :
    ∃ δ > 0, ∃ D : ℕ, ∀ (β : State ι) (n : ℕ), S.IsCycle β n → ‖β.vel‖ = 1 →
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
  have hlegs : ∀ k, ∃ e e', S.IsLeg (γ k) e e' ∧ γ (k + 1) = S.cross (γ k) e' := by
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
  have hT0 : ∀ k, 0 < S.hitTime (γ k) := fun k => (hleg k).entry.hitTime_pos hS
  let T : ℕ → ℝ := fun j => ∑ i ∈ Finset.range j, S.hitTime (γ i)
  have hTsucc : ∀ j, T (j + 1) = T j + S.hitTime (γ j) := fun j => Finset.sum_range_succ _ j
  have hTmono : StrictMono T := strictMono_nat_of_lt_succ fun j => by
    rw [hTsucc]; linarith [hT0 j]
  obtain ⟨p0, hp0, -, hp0d, -⟩ :=
    short_leg hS hclose (hleg 0) (hunit 0) (hcon 0 (Nat.zero_le _))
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
        short_leg hS hclose (hleg j) (hunit j) (hcon j (by omega))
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
    obtain ⟨d, θ, hd, hθ, him⟩ := (hleg j).entry.exists_dir hp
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
theorem exists_long_leg [Finite ι] (hS : S.IsTranslationSurface) :
    ∃ δ > 0, ∃ D : ℕ, ∀ (β : State ι) (n : ℕ), S.IsCycle β n → ‖β.vel‖ = 1 →
      ∀ γ : ℕ → State ι, (∀ k, S.orbit β k = some (γ k)) →
      ∀ k₀, ∃ j ≤ D, δ ≤ S.hitTime (γ (k₀ + j)) := by
  obtain ⟨δ, hδ, D, h⟩ := exists_long_leg_aux hS
  refine ⟨δ, hδ, D, fun β n hc hu γ hγ k₀ => ?_⟩
  refine h (γ k₀) n (hc.of_orbit hS (hγ k₀))
    (by rw [hc.vel_of_orbit hS k₀ _ (hγ k₀)]; exact hu) (fun j => γ (k₀ + j)) (fun j => ?_)
  rw [← orbit_of_eq_some (hγ k₀) j]
  exact hγ (k₀ + j)

/-- **The number of crossings is bounded by the length**: a closed trajectory with `n` crossings
and length `ℓ` satisfies `n δ ≤ (D + 1) ℓ`. -/
theorem exists_crossing_bound [Finite ι] (hS : S.IsTranslationSurface) :
    ∃ δ > 0, ∃ D : ℕ, ∀ (β : State ι) (n : ℕ), S.IsCycle β n → ‖β.vel‖ = 1 →
      ∀ γ : ℕ → State ι, (∀ k, S.orbit β k = some (γ k)) →
      (n : ℝ) * δ ≤ (D + 1) * ∑ k ∈ Finset.range n, S.hitTime (γ k) := by
  obtain ⟨δ, hδ, D, h⟩ := exists_long_leg hS
  refine ⟨δ, hδ, D, fun β n hc hu γ hγ => ?_⟩
  have hT0 : ∀ k, 0 ≤ S.hitTime (γ k) := fun k => by
    obtain ⟨e, e', hl, -⟩ := hc.isLeg_of_orbit hS (hγ k)
    exact (hl.entry.hitTime_pos hS).le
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

/-- The gluing translations of the surface. -/
def shiftSet (S : PolySystem ι) : Set ℂ :=
  ⋃ i : ι, (fun e => S.shift i e) '' (↑(S.sides i) : Set (ℂ × ℂ))

lemma finite_shiftSet [Finite ι] (S : PolySystem ι) : S.shiftSet.Finite :=
  Set.finite_iUnion fun i => (S.sides i).finite_toSet.image _

/-- The sums of at most `N` elements of a set of complex numbers. -/
def sumsUpTo (A : Set ℂ) : ℕ → Set ℂ
  | 0 => {0}
  | N + 1 => sumsUpTo A N ∪ Set.image2 (· + ·) (sumsUpTo A N) A

lemma sumsUpTo_finite {A : Set ℂ} (h : A.Finite) : ∀ N, (sumsUpTo A N).Finite
  | 0 => Set.finite_singleton 0
  | N + 1 => (sumsUpTo_finite h N).union ((sumsUpTo_finite h N).image2 _ h)

lemma sum_mem_sumsUpTo {A : Set ℂ} (s : ℕ → ℂ) (hs : ∀ k, s k ∈ A) :
    ∀ N m, m ≤ N → ∑ k ∈ Finset.range m, s k ∈ sumsUpTo A N
  | 0, m, hm => by
    have : m = 0 := by omega
    subst this
    exact Set.mem_singleton_iff.2 (Finset.sum_range_zero _)
  | N + 1, m, hm => by
    rcases Nat.lt_or_ge m (N + 1) with h | h
    · exact Or.inl (sum_mem_sumsUpTo s hs N m (by omega))
    · have : m = N + 1 := by omega
      subst this
      rw [Finset.sum_range_succ]
      exact Or.inr ⟨_, sum_mem_sumsUpTo s hs N N le_rfl, _, hs N, rfl⟩

variable {β : State ι} {n : ℕ}

/-- **Holonomy of a closed trajectory**: its length times its direction is minus the sum of the
gluing translations of the sides it crosses. -/
lemma IsCycle.holonomy (hS : S.IsTranslationSurface) (hc : S.IsCycle β n) (γ : ℕ → State ι)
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

lemma isPeriodicWith_period {A : State ι} (h : S.IsPeriodic A) :
    S.IsPeriodicWith A (S.period A) := by
  classical
  have hperiod : S.period A = Nat.find h := by
    unfold PolySystem.period
    simp only [h, ↓reduceDIte]
  rw [hperiod]
  exact Nat.find_spec h

/-- The boundary states of a periodic state form a cycle with `period` crossings. -/
lemma exists_cycle_of_period (hS : S.IsTranslationSurface) {A : State ι}
    (hA : A ∈ S.periodicStates) :
    ∃ B, S.IsCycle B (S.period A) ∧ B.vel = A.vel ∧ ∀ k, S.orbit A (1 + k) = S.orbit B k := by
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
  have hentry : S.IsEntry B (S.glue A.piece eB) := by
    rw [hB']; exact cross_isEntry hS hT heB hpB
  refine ⟨B, ⟨hm, ⟨_, hentry⟩, ?_⟩, by rw [hB']; rfl, fun k => orbit_of_eq_some hB k⟩
  rw [← orbit_of_eq_some hB (S.period A), add_comm, hper', hB]

/-- The primitive length of a periodic state is the length of its cycle. -/
lemma primLength_eq_sum (hS : S.IsTranslationSurface) {A B : State ι}
    (hA : A ∈ S.periodicStates) (hc : S.IsCycle B (S.period A)) (hv : B.vel = A.vel)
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
theorem finite_familiesUpTo' [Finite ι] (hS : S.IsTranslationSurface) (L : ℝ) :
    (S.familiesUpTo L).Finite := by
  obtain ⟨δ, hδ, D, hbound⟩ := exists_crossing_bound hS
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
    obtain ⟨B, hc, hv, horb⟩ := exists_cycle_of_period hS A.2
    have hex : ∀ k, ∃ g, S.orbit B k = some g := hc.exists_orbit
    choose γ hγ using hex
    have hprim := primLength_eq_sum hS A.2 hc hv horb γ hγ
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
  exact (hV.biUnion fun v _ => finite_families_of_direction hS v).subset hsub

end PolySystem

end RationalBilliards
