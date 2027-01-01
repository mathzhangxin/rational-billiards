/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec15_LShape.UnbranchedCyclicCovers

/-!
# Scaling of a polygonal surface (Lemma 15.13, tex 6103–6114)

"The cylinders of `λZ` are those of `Z`, with circumferences multiplied by `λ`, so
`N_{λZ}(R) = N_Z(R/λ)`" (tex 6111–6112).
Proved here for polygonal surfaces: `count_scale` (that identity), `convergesAtRate_of_scale` (if
`Φ_{λZ}` converges at rate `r`, so does `Φ_Z`), `IsDZ.scale`, `area_scale`; and, with the covers,
`noPrescribedRate_surfaces_of_genus_two`: **Theorem 1.9 (ii) from its genus-two case**
(tex 6232–6243).
-/

open Set Module MeasureTheory Pointwise Filter Asymptotics Topology

namespace RationalBilliards
namespace PolySystem

variable {ι : Type*} (S : PolySystem ι) (c : ℝ)

/-- (D) a side scaled -/
noncomputable def scE (c : ℝ) (e : ℂ × ℂ) : ℂ × ℂ := (c • e.1, c • e.2)

/-- (D) **the surface scaled by `c`** (tex 6104–6105) -/
noncomputable def scale : PolySystem ι where
  piece i := c • S.piece i
  sides i := (S.sides i).image (scE c)
  marked i := (S.marked i).image (c • ·)
  next i e := S.next i (scE c⁻¹ e)
  lin i e := S.lin i (scE c⁻¹ e)
  shift i e := c • S.shift i (scE c⁻¹ e)

/-- (D) a state scaled -/
noncomputable def scS (c : ℝ) (a : State ι) : State ι := ⟨a.piece, c • a.pos, a.vel⟩

variable {S c}

lemma scE_scE (hc : 0 < c) (e : ℂ × ℂ) : scE c⁻¹ (scE c e) = e := by
  unfold scE; simp only [inv_smul_smul₀ hc.ne']

lemma scE_scE' (hc : 0 < c) (e : ℂ × ℂ) : scE c (scE c⁻¹ e) = e := by
  unfold scE; simp only [smul_inv_smul₀ hc.ne']

lemma scS_scS (hc : 0 < c) (a : State ι) : scS c⁻¹ (scS c a) = a := by
  unfold scS; simp only [inv_smul_smul₀ hc.ne']

lemma scS_scS' (hc : 0 < c) (a : State ι) : scS c (scS c⁻¹ a) = a := by
  unfold scS; simp only [smul_inv_smul₀ hc.ne']

lemma mem_sides_scale (hc : 0 < c) {i : ι} {e : ℂ × ℂ} :
    e ∈ (S.scale c).sides i ↔ scE c⁻¹ e ∈ S.sides i := by
  show e ∈ (S.sides i).image (scE c) ↔ _
  rw [Finset.mem_image]
  constructor
  · rintro ⟨e', he', rfl⟩; rwa [scE_scE hc]
  · intro h; exact ⟨_, h, scE_scE' hc e⟩

lemma mem_piece_scale (hc : 0 < c) {i : ι} {z : ℂ} : c • z ∈ (S.scale c).piece i ↔ z ∈ S.piece i :=
  smul_mem_smul_set_iff₀ hc.ne' _ _

lemma mem_marked_scale (hc : 0 < c) {i : ι} {z : ℂ} :
    c • z ∈ (S.scale c).marked i ↔ z ∈ S.marked i := by
  show c • z ∈ (S.marked i).image (c • ·) ↔ _
  rw [Finset.mem_image]
  constructor
  · rintro ⟨z', hz', h⟩; rwa [← (smul_right_injective ℂ hc.ne') h]
  · intro h; exact ⟨z, h, rfl⟩

lemma smul_comb (hc : 0 < c) {a b z : ℂ} {s t : ℝ} :
    s • c • a + t • c • b = c • z ↔ s • a + t • b = z := by
  rw [smul_comm s c, smul_comm t c, ← smul_add]
  exact (smul_right_injective ℂ hc.ne').eq_iff

lemma mem_segment_smul (hc : 0 < c) {a b z : ℂ} :
    c • z ∈ segment ℝ (c • a) (c • b) ↔ z ∈ segment ℝ a b := by
  constructor
  · rintro ⟨s, t, hs, ht, hst, h⟩; exact ⟨s, t, hs, ht, hst, (smul_comb hc).1 h⟩
  · rintro ⟨s, t, hs, ht, hst, h⟩; exact ⟨s, t, hs, ht, hst, (smul_comb hc).2 h⟩

lemma mem_openSegment_smul (hc : 0 < c) {a b z : ℂ} :
    c • z ∈ openSegment ℝ (c • a) (c • b) ↔ z ∈ openSegment ℝ a b := by
  constructor
  · rintro ⟨s, t, hs, ht, hst, h⟩; exact ⟨s, t, hs, ht, hst, (smul_comb hc).1 h⟩
  · rintro ⟨s, t, hs, ht, hst, h⟩; exact ⟨s, t, hs, ht, hst, (smul_comb hc).2 h⟩

lemma smul_segment' (hc : 0 < c) (a b : ℂ) :
    c • segment ℝ a b = segment ℝ (c • a) (c • b) := by
  ext z
  rw [mem_smul_set_iff_inv_smul_mem₀ hc.ne', ← mem_segment_smul hc, smul_inv_smul₀ hc.ne']

lemma mem_openSegment_inv (hc : 0 < c) {e : ℂ × ℂ} {z : ℂ} :
    c⁻¹ • z ∈ openSegment ℝ (scE c⁻¹ e).1 (scE c⁻¹ e).2 ↔ z ∈ openSegment ℝ e.1 e.2 :=
  mem_openSegment_smul (inv_pos.2 hc)

lemma mem_segment_inv (hc : 0 < c) {e : ℂ × ℂ} {z : ℂ} :
    c⁻¹ • z ∈ segment ℝ (scE c⁻¹ e).1 (scE c⁻¹ e).2 ↔ z ∈ segment ℝ e.1 e.2 :=
  mem_segment_smul (inv_pos.2 hc)

lemma glue_scale (hc : 0 < c) (i : ι) (e : ℂ × ℂ) :
    scE c⁻¹ ((S.scale c).glue i e) = S.glue i (scE c⁻¹ e) := by
  show (c⁻¹ • (e.2 + c • S.shift i (scE c⁻¹ e)), c⁻¹ • (e.1 + c • S.shift i (scE c⁻¹ e))) = _
  rw [smul_add, smul_add, inv_smul_smul₀ hc.ne']; rfl

lemma frontier_smul' (hc : 0 < c) (s : Set ℂ) : frontier (c • s) = c • frontier s :=
  ((Homeomorph.smulOfNeZero c hc.ne').image_frontier s).symm

/-- the scaled surface is a translation surface -/
theorem isTranslationSurface_scale (hc : 0 < c) (hS : S.IsTranslationSurface) :
    (S.scale c).IsTranslationSurface where
  wellFormed :=
    { isOpen := fun i => (hS.wellFormed.isOpen i).smul₀ hc.ne'
      isBounded := fun i => (hS.wellFormed.isBounded i).smul₀ c
      frontier_eq := fun i => by
        show frontier (c • S.piece i) = ⋃ e ∈ (S.sides i).image (scE c), segment ℝ e.1 e.2
        rw [frontier_smul' hc, hS.wellFormed.frontier_eq, Finset.set_biUnion_finset_image,
          smul_set_iUnion₂]
        simp only [smul_segment' hc]
        rfl
      side_ne := fun i e he h => hS.wellFormed.side_ne i _ ((mem_sides_scale hc).1 he)
        (congrArg (c⁻¹ • ·) h)
      sides_disjoint := fun i e he e' he' hne => by
        have h1 := hS.wellFormed.sides_disjoint i _ ((mem_sides_scale hc).1 he) _
          ((mem_sides_scale hc).1 he') fun h => hne (by rw [← scE_scE' hc e, h, scE_scE' hc])
        rw [Set.disjoint_left] at h1 ⊢
        intro z hz hz'
        refine h1 (a := c⁻¹ • z) ?_ ?_
        · exact (mem_openSegment_inv hc).2 hz
        · exact (mem_segment_inv hc).2 hz'
      marked_subset := fun i z hz => by
        obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hz)
        exact (mem_piece_scale hc).2 (hS.wellFormed.marked_subset i hw) }
  leftOriented i e he q hq := by
    obtain ⟨ε, hε, h⟩ := hS.leftOriented i _ ((mem_sides_scale hc).1 he) (c⁻¹ • q)
      ((mem_openSegment_inv hc).2 hq)
    refine ⟨c * ε, mul_pos hc hε, fun w hw => ?_⟩
    have h1 : ‖c⁻¹ • w‖ < ε := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hc), inv_mul_lt_iff₀ hc]; exact hw
    have h2 : (c⁻¹ • w) / ((scE c⁻¹ e).2 - (scE c⁻¹ e).1) = w / (e.2 - e.1) := by
      show (c⁻¹ • w) / (c⁻¹ • e.2 - c⁻¹ • e.1) = _
      rw [← smul_sub, Complex.real_smul, Complex.real_smul]
      exact mul_div_mul_left _ _ (by exact_mod_cast (inv_pos.2 hc).ne')
    have h3 : q + w ∈ (S.scale c).piece i ↔ c⁻¹ • q + c⁻¹ • w ∈ S.piece i := by
      rw [← smul_add, ← mem_piece_scale (S := S) hc, smul_inv_smul₀ hc.ne']
    have h4 := h _ h1
    rw [h2] at h4
    rw [h3]
    exact h4
  lin_eq i e he := hS.lin_eq i _ ((mem_sides_scale hc).1 he)
  glued_mem i e he := by
    show (S.scale c).glue i e ∈ _
    rw [mem_sides_scale hc, glue_scale hc]
    exact hS.glued_mem i _ ((mem_sides_scale hc).1 he)
  next_next i e he := by
    show S.next (S.next i (scE c⁻¹ e)) (scE c⁻¹ ((S.scale c).glue i e)) = i
    rw [glue_scale hc]
    exact hS.next_next i _ ((mem_sides_scale hc).1 he)
  shift_glued i e he := by
    have h := hS.shift_glued i _ ((mem_sides_scale hc).1 he)
    show c • S.shift (S.next i (scE c⁻¹ e)) (scE c⁻¹ ((S.scale c).glue i e)) =
      -(c • S.shift i (scE c⁻¹ e))
    rw [← smul_neg, ← h, glue_scale hc]
    rfl

/-! ### Orbits -/

lemma hitTime_scale (hc : 0 < c) (a : State ι) :
    (S.scale c).hitTime (scS c a) = c * S.hitTime a := by
  unfold hitTime
  rw [← smul_eq_mul, ← Real.sInf_smul_of_nonneg hc.le]
  congr 1
  ext t
  have h1 : c • a.pos + t • a.vel = c • (a.pos + (c⁻¹ * t) • a.vel) := by
    rw [smul_add, smul_smul, ← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul]
  constructor
  · rintro ⟨h2, h3⟩
    refine ⟨c⁻¹ * t, ⟨mul_pos (inv_pos.2 hc) h2, fun h4 => h3 ?_⟩, ?_⟩
    · show c • a.pos + t • a.vel ∈ _
      rw [h1]; exact (mem_piece_scale hc).2 h4
    · show c * (c⁻¹ * t) = t
      rw [← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul]
  · rintro ⟨s, ⟨h2, h3⟩, rfl⟩
    refine ⟨mul_pos hc h2, fun h4 => h3 ?_⟩
    have h5 : c • a.pos + (c * s) • a.vel = c • (a.pos + s • a.vel) := by
      rw [smul_add, smul_smul]
    have h6 : c • a.pos + (c * s) • a.vel ∈ (S.scale c).piece a.piece := h4
    rw [h5] at h6
    exact (mem_piece_scale hc).1 h6

lemma hitPoint_scale (hc : 0 < c) (a : State ι) :
    (S.scale c).hitPoint (scS c a) = c • S.hitPoint a := by
  rw [hitPoint_eq, hitPoint_eq, hitTime_scale hc, smul_add, smul_smul]; rfl

lemma avoidsMarked_scale (hc : 0 < c) (a : State ι) :
    (S.scale c).AvoidsMarked (scS c a) ↔ S.AvoidsMarked a := by
  have h1 : ∀ s : ℝ, c • a.pos + (c * s) • a.vel = c • (a.pos + s • a.vel) := fun s => by
    rw [smul_add, smul_smul]
  constructor
  · intro h m hm s hs h2
    refine h (c • m) ((mem_marked_scale hc).2 hm) (c * s) ⟨mul_pos hc hs.1, ?_⟩ ?_
    · rw [hitTime_scale hc]; exact mul_le_mul_of_nonneg_left hs.2 hc.le
    · show c • a.pos + (c * s) • a.vel = c • m
      rw [h1, h2]
  · intro h m hm s hs h2
    obtain ⟨m', hm', rfl⟩ := Finset.mem_image.1 hm
    rw [hitTime_scale hc] at hs
    refine h m' hm' (c⁻¹ * s) ⟨mul_pos (inv_pos.2 hc) hs.1, ?_⟩ ?_
    · rw [inv_mul_le_iff₀ hc]; exact hs.2
    · have h3 := h1 (c⁻¹ * s)
      rw [← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul] at h3
      exact smul_right_injective ℂ hc.ne' (h3.symm.trans h2)

lemma regularHit_scale (hc : 0 < c) (a : State ι) :
    (S.scale c).RegularHit (scS c a) ↔ S.RegularHit a := by
  unfold RegularHit
  rw [avoidsMarked_scale hc, hitPoint_scale hc]
  refine and_congr_right fun _ => ⟨?_, ?_⟩
  · rintro ⟨e, he, hp⟩
    refine ⟨scE c⁻¹ e, (mem_sides_scale hc).1 he, (mem_openSegment_smul hc).1 ?_⟩
    have := scE_scE' hc e
    rw [show c • (scE c⁻¹ e).1 = e.1 from congrArg Prod.fst this,
      show c • (scE c⁻¹ e).2 = e.2 from congrArg Prod.snd this]
    exact hp
  · rintro ⟨e, he, hp⟩
    exact ⟨scE c e, (mem_sides_scale hc).2 (by rwa [scE_scE hc]), (mem_openSegment_smul hc).2 hp⟩

lemma step_scale (hc : 0 < c) (hS : S.IsTranslationSurface) (a : State ι) :
    (S.scale c).step (scS c a) = (S.step a).map (scS c) := by
  by_cases h : S.RegularHit a
  · obtain ⟨hav, e, he, hp⟩ := h
    have hW := (isTranslationSurface_scale hc hS).wellFormed
    rw [step_eq hS.wellFormed a hav he hp,
      step_eq hW (scS c a) ((avoidsMarked_scale hc a).2 hav) (e := scE c e)
        ((mem_sides_scale hc).2 (by rwa [scE_scE hc]))
        (by rw [hitPoint_scale hc]; exact (mem_openSegment_smul hc).2 hp)]
    show some (⟨S.next a.piece (scE c⁻¹ (scE c e)), S.lin a.piece (scE c⁻¹ (scE c e))
      ((S.scale c).hitPoint (scS c a)) + c • S.shift a.piece (scE c⁻¹ (scE c e)),
      S.lin a.piece (scE c⁻¹ (scE c e)) a.vel⟩ : State ι) = some (scS c _)
    rw [scE_scE hc, hitPoint_scale hc, map_smul]
    unfold scS
    rw [smul_add]
  · rw [step_eq_none h, step_eq_none fun h' => h ((regularHit_scale hc a).1 h')]
    rfl

lemma orbit_scale (hc : 0 < c) (hS : S.IsTranslationSurface) (a : State ι) (n : ℕ) :
    (S.scale c).orbit (scS c a) n = (S.orbit a n).map (scS c) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show ((S.scale c).orbit (scS c a) n).bind (S.scale c).step = ((S.orbit a n).bind S.step).map _
    rw [ih]
    cases S.orbit a n with
    | none => rfl
    | some b => exact step_scale hc hS b

lemma scS_injective (hc : 0 < c) : Function.Injective (scS (ι := ι) c) := fun a b h => by
  rw [← scS_scS hc a, h, scS_scS hc]

lemma isPeriodicWith_scale (hc : 0 < c) (hS : S.IsTranslationSurface) (a : State ι) (n : ℕ) :
    (S.scale c).IsPeriodicWith (scS c a) n ↔ S.IsPeriodicWith a n := by
  unfold IsPeriodicWith
  rw [orbit_scale hc hS, orbit_scale hc hS, Option.isSome_map,
    (Option.map_injective (scS_injective hc)).eq_iff]

lemma isPeriodic_scale (hc : 0 < c) (hS : S.IsTranslationSurface) (a : State ι) :
    (S.scale c).IsPeriodic (scS c a) ↔ S.IsPeriodic a :=
  exists_congr fun n => isPeriodicWith_scale hc hS a n

lemma period_scale (hc : 0 < c) (hS : S.IsTranslationSurface) (a : State ι) :
    (S.scale c).period (scS c a) = S.period a := by
  by_cases h : S.IsPeriodic a
  · have h' := (isPeriodic_scale hc hS a).2 h
    have h1 := isPeriodicWith_period h
    have h2 := isPeriodicWith_period h'
    exact Nat.dvd_antisymm
      ((isPeriodicWith_iff_dvd h' h1.1).1 ((isPeriodicWith_scale hc hS a _).2 h1))
      ((isPeriodicWith_iff_dvd h h2.1).1 ((isPeriodicWith_scale hc hS a _).1 h2))
  · have h' := mt (isPeriodic_scale hc hS a).1 h
    unfold period
    simp only [h, h', ↓reduceDIte]

lemma primLength_scale (hc : 0 < c) (hS : S.IsTranslationSurface) (a : State ι) :
    (S.scale c).primLength (scS c a) = c * S.primLength a := by
  unfold primLength
  rw [period_scale hc hS, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [orbit_scale hc hS]
  cases S.orbit a k with
  | none => show (0 : ℝ) = c * 0; rw [mul_zero]
  | some b =>
    show (S.scale c).hitTime (scS c b) * ‖b.vel‖ = c * (S.hitTime b * ‖b.vel‖)
    rw [hitTime_scale hc, mul_assoc]

lemma mem_periodicStates_scale (hc : 0 < c) (hS : S.IsTranslationSurface) {a : State ι} :
    scS c a ∈ (S.scale c).periodicStates ↔ a ∈ S.periodicStates := by
  show c • a.pos ∈ _ ∧ c • a.pos ∉ _ ∧ _ ∧ _ ↔ a.pos ∈ _ ∧ a.pos ∉ _ ∧ _ ∧ _
  rw [isPeriodic_scale hc hS]
  exact and_congr (mem_piece_scale hc) (and_congr (not_congr (mem_marked_scale hc)) Iff.rfl)

/-! ### Families -/

lemma sameTrajectory_scale (hc : 0 < c) (hS : S.IsTranslationSurface) {a b : State ι} :
    (S.scale c).SameTrajectory (scS c a) (scS c b) ↔ S.SameTrajectory a b := by
  have h1 : ∀ (d : State ι) (s : ℝ), c • d.pos + (c * s) • d.vel = c • (d.pos + s • d.vel) :=
    fun d s => by rw [smul_add, smul_smul]
  constructor
  · rintro ⟨k, hk, d, hd, h2, h3, s, hs0, hs, h4⟩
    rw [orbit_scale hc hS] at hd
    obtain ⟨d, hd', rfl⟩ := Option.map_eq_some_iff.1 hd
    rw [hitTime_scale hc] at hs
    refine ⟨k, hk, d, hd', h2, h3, c⁻¹ * s, mul_pos (inv_pos.2 hc) hs0, ?_, ?_⟩
    · rw [inv_mul_lt_iff₀ hc]; exact hs
    · have h5 := h1 d (c⁻¹ * s)
      rw [← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul] at h5
      exact smul_right_injective ℂ hc.ne' (h4.trans h5)
  · rintro ⟨k, hk, d, hd, h2, h3, s, hs0, hs, h4⟩
    refine ⟨k, hk, scS c d, by rw [orbit_scale hc hS, hd]; rfl, h2, h3, c * s, mul_pos hc hs0,
      by rw [hitTime_scale hc]; exact mul_lt_mul_of_pos_left hs hc, ?_⟩
    show c • b.pos = c • d.pos + (c * s) • d.vel
    rw [h1, h4]

lemma transverse_scale (hc : 0 < c) (hS : S.IsTranslationSurface) {a b : State ι} :
    (S.scale c).Transverse (scS c a) (scS c b) ↔ S.Transverse a b := by
  refine and_congr Iff.rfl (and_congr Iff.rfl (and_congr ?_ ?_))
  · show segment ℝ (c • a.pos) (c • b.pos) ⊆ c • S.piece a.piece ↔ _
    rw [← smul_segment' hc, smul_set_subset_smul_set_iff₀ hc.ne']
  · constructor
    · intro h y hy
      exact (mem_periodicStates_scale hc hS).1 (h (c • y) ((mem_segment_smul hc).2 hy))
    · intro h y hy
      have h1 : c • segment ℝ a.pos b.pos = segment ℝ (c • a.pos) (c • b.pos) :=
        smul_segment' hc _ _
      obtain ⟨z, hz, rfl⟩ : y ∈ c • segment ℝ a.pos b.pos := h1 ▸ hy
      exact (mem_periodicStates_scale hc hS).2 (h z hz)

lemma reversal_scale (hc : 0 < c) {a b : State ι} :
    Reversal (scS c a) (scS c b) ↔ Reversal a b := by
  constructor
  · intro h
    exact scS_injective hc h
  · rintro rfl; rfl

/-- (D) the periodic states of the scaled surface -/
noncomputable def psEquiv (hc : 0 < c) (hS : S.IsTranslationSurface) :
    S.periodicStates ≃ (S.scale c).periodicStates where
  toFun a := ⟨scS c a.1, (mem_periodicStates_scale hc hS).2 a.2⟩
  invFun a := ⟨scS c⁻¹ a.1, (mem_periodicStates_scale hc hS).1 (by rw [scS_scS' hc]; exact a.2)⟩
  left_inv a := Subtype.ext (scS_scS hc a.1)
  right_inv a := Subtype.ext (scS_scS' hc a.1)

lemma familyStep_scale (hc : 0 < c) (hS : S.IsTranslationSurface) (a b : S.periodicStates) :
    (S.scale c).FamilyStep (psEquiv hc hS a) (psEquiv hc hS b) ↔ S.FamilyStep a b :=
  or_congr (sameTrajectory_scale hc hS) (or_congr (transverse_scale hc hS) (reversal_scale hc))

/-- (D) the families of the scaled surface -/
noncomputable def famEquiv (hc : 0 < c) (hS : S.IsTranslationSurface) :
    S.Family ≃ (S.scale c).Family := by
  refine Quotient.congr (psEquiv hc hS) fun a b => ⟨fun h => ?_, fun h => ?_⟩
  · change Relation.EqvGen _ a b at h
    show Relation.EqvGen _ _ _
    induction h with
    | rel a b h => exact .rel _ _ ((familyStep_scale hc hS a b).2 h)
    | refl a => exact .refl _
    | symm _ _ _ ih => exact .symm _ _ ih
    | trans _ _ _ _ _ ih1 ih2 => exact .trans _ _ _ ih1 ih2
  · have key : ∀ A B, Relation.EqvGen (S.scale c).FamilyStep A B →
        Relation.EqvGen S.FamilyStep ((psEquiv hc hS).symm A) ((psEquiv hc hS).symm B) := by
      intro A B h
      induction h with
      | rel A B h =>
        refine .rel _ _ ((familyStep_scale hc hS _ _).1 ?_)
        rwa [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      | refl a => exact .refl _
      | symm _ _ _ ih => exact .symm _ _ ih
      | trans _ _ _ _ _ ih1 ih2 => exact .trans _ _ _ ih1 ih2
    have := key _ _ h
    rwa [Equiv.symm_apply_apply, Equiv.symm_apply_apply] at this

/-- **`N_{λZ}(R) = N_Z(R/λ)`** (tex 6111–6112) -/
theorem count_scale (hc : 0 < c) (hS : S.IsTranslationSurface) (R : ℝ) :
    (S.scale c).count R = S.count (R / c) := by
  unfold count
  rw [← ncard_image_of_injective _ (famEquiv hc hS).injective]
  congr 1
  ext F
  obtain ⟨F, rfl⟩ := (famEquiv hc hS).surjective F
  rw [(famEquiv hc hS).injective.mem_set_image]
  constructor
  · intro h a ha
    have h1 := h (psEquiv hc hS a) (by rw [← ha]; rfl)
    change (S.scale c).primLength (scS c a.1) ≤ R at h1
    rw [primLength_scale hc hS] at h1
    rw [le_div_iff₀ hc, mul_comm]; exact h1
  · intro h A hA
    obtain ⟨a, rfl⟩ := (psEquiv hc hS).surjective A
    have h1 := h a ((famEquiv hc hS).injective (by rw [← hA]; rfl))
    show (S.scale c).primLength (scS c a.1) ≤ R
    rw [primLength_scale hc hS, mul_comm, ← le_div_iff₀ hc]; exact h1

/-- **Lemma 15.13** (tex 6103–6114), one direction: if `Φ_{λZ}` converges at rate `r`, so does
`Φ_Z` -/
theorem convergesAtRate_of_scale (hc : 0 < c) (hS : S.IsTranslationSurface) {ρ : ℝ → ℝ}
    (hρ : ∀ t, 1 ≤ t → 0 < ρ t ∧ ρ t ≤ 1)
    (h : ConvergesAtRate (S.scale c).rate (majorant ρ)) : ConvergesAtRate S.rate (majorant ρ) := by
  refine convergesAtRate_scaling hρ (inv_pos.2 hc) (fun R => ?_) h
  unfold rate
  rw [count_scale hc hS, div_inv_eq_mul, mul_div_cancel_right₀ _ hc.ne', inv_inv]
  field_simp

/-! ### The scaled surface has the same type -/

lemma next_scale (hc : 0 < c) (i : ι) (e : ℂ × ℂ) :
    (S.scale c).next i (scE c e) = S.next i e := by
  show S.next i (scE c⁻¹ (scE c e)) = _; rw [scE_scE hc]

lemma scE_mem (hc : 0 < c) {i : ι} {e : ℂ × ℂ} (he : e ∈ S.sides i) :
    scE c e ∈ (S.scale c).sides i := (mem_sides_scale hc).2 (by rwa [scE_scE hc])

/-- (D) the sides of the scaled piece -/
noncomputable def sideEquiv (hc : 0 < c) (i : ι) :
    {e : ℂ × ℂ // e ∈ S.sides i} ≃ {e : ℂ × ℂ // e ∈ (S.scale c).sides i} where
  toFun e := ⟨scE c e.1, scE_mem hc e.2⟩
  invFun e := ⟨scE c⁻¹ e.1, (mem_sides_scale hc).1 e.2⟩
  left_inv e := Subtype.ext (scE_scE hc e.1)
  right_inv e := Subtype.ext (scE_scE' hc e.1)

lemma isPolygonal_scale (hc : 0 < c) (hP : S.IsPolygonal) : (S.scale c).IsPolygonal := fun i => by
  obtain ⟨⟨e₀, he₀⟩, r, h1, h2⟩ := hP i
  refine ⟨⟨_, scE_mem hc he₀⟩, (sideEquiv hc i).permCongr r, fun e => ?_, fun e e' => ?_⟩
  · obtain ⟨e, rfl⟩ := (sideEquiv hc i).surjective e
    rw [Equiv.permCongr_apply, Equiv.symm_apply_apply]
    show c • (r e).1.1 = c • e.1.2
    rw [h1]
  · obtain ⟨e, rfl⟩ := (sideEquiv hc i).surjective e
    obtain ⟨e', rfl⟩ := (sideEquiv hc i).surjective e'
    obtain ⟨k, rfl⟩ := h2 e e'
    refine ⟨k, ?_⟩
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, ih, Equiv.permCongr_apply, Equiv.symm_apply_apply,
        pow_succ', Equiv.Perm.mul_apply]

lemma simpleCorners_scale (hc : 0 < c) (hU : S.SimpleCorners) : (S.scale c).SimpleCorners :=
  fun i e he e' he' h => by
    rw [← scE_scE' hc e, hU i _ ((mem_sides_scale hc).1 he) _ ((mem_sides_scale hc).1 he')
      (congrArg (c⁻¹ • ·) h), scE_scE' hc]

lemma isLinked_scale (hc : 0 < c) (hL : S.IsLinked) : (S.scale c).IsLinked := fun i j => by
  have h := hL i j
  induction h with
  | refl => exact .refl
  | tail _ h ih =>
    obtain ⟨e, he, rfl⟩ := h
    exact ih.tail ⟨scE c e, scE_mem hc he, next_scale hc _ e⟩

/-- (D) a corner scaled -/
noncomputable def scC (c : ℝ) (v : ι × ℂ) : ι × ℂ := (v.1, c • v.2)

lemma scC_injective (hc : 0 < c) : Function.Injective (scC (ι := ι) c) := fun a b h => by
  obtain ⟨h1, h2⟩ := Prod.mk.inj h
  exact Prod.ext h1 (smul_right_injective ℂ hc.ne' h2)

lemma scC_surjective (hc : 0 < c) : Function.Surjective (scC (ι := ι) c) := fun a =>
  ⟨(a.1, c⁻¹ • a.2), Prod.ext rfl (smul_inv_smul₀ hc.ne' a.2)⟩

lemma cornerStep_scale (hc : 0 < c) (v w : ι × ℂ) :
    (S.scale c).CornerStep (scC c v) (scC c w) ↔ S.CornerStep v w := by
  have hinj := smul_right_injective ℂ hc.ne'
  constructor
  · rintro ⟨e, he, hq, h⟩
    have h1 := scE_scE' hc e
    refine ⟨scE c⁻¹ e, (mem_sides_scale hc).1 he, ?_, ?_⟩
    · rw [← h1] at hq
      exact hq.imp (fun h => hinj h) fun h => hinj h
    · refine scC_injective hc (h.trans (Prod.ext rfl ?_))
      show c • v.2 + c • _ = c • (v.2 + _)
      rw [smul_add]; rfl
  · rintro ⟨e, he, hq, rfl⟩
    refine ⟨scE c e, scE_mem hc he, hq.imp (congrArg (c • ·)) (congrArg (c • ·)), ?_⟩
    refine Prod.ext (next_scale hc _ _).symm ?_
    show c • (v.2 + _) = c • v.2 + c • S.shift v.1 (scE c⁻¹ (scE c e))
    rw [smul_add, scE_scE hc]

lemma mem_cornerClass_scale (hc : 0 < c) (v w : ι × ℂ) :
    scC c w ∈ (S.scale c).cornerClass (scC c v) ↔ w ∈ S.cornerClass v := by
  constructor
  · intro h
    have key : ∀ A B, Relation.EqvGen (S.scale c).CornerStep A B →
        ∀ a b, scC c a = A → scC c b = B → Relation.EqvGen S.CornerStep a b := by
      intro A B h
      induction h with
      | rel A B h =>
        rintro a b rfl rfl; exact .rel _ _ ((cornerStep_scale hc a b).1 h)
      | refl A =>
        rintro a b rfl h; rw [scC_injective hc h]; exact .refl _
      | symm _ _ _ ih => exact fun a b ha hb => .symm _ _ (ih b a hb ha)
      | trans _ B _ _ _ ih1 ih2 =>
        intro a d ha hd
        obtain ⟨b, hb⟩ := scC_surjective hc B
        exact .trans _ _ _ (ih1 a b ha hb) (ih2 b d hb hd)
    exact key _ _ h v w rfl rfl
  · intro h
    change Relation.EqvGen _ v w at h
    show Relation.EqvGen _ _ _
    induction h with
    | rel a b h => exact .rel _ _ ((cornerStep_scale hc a b).2 h)
    | refl a => exact .refl _
    | symm _ _ _ ih => exact .symm _ _ ih
    | trans _ _ _ _ _ ih1 ih2 => exact .trans _ _ _ ih1 ih2

lemma cornerClass_scale (hc : 0 < c) (v : ι × ℂ) :
    (S.scale c).cornerClass (scC c v) = scC c '' S.cornerClass v := by
  ext w
  obtain ⟨w, rfl⟩ := scC_surjective hc w
  rw [mem_cornerClass_scale hc, (scC_injective hc).mem_set_image]

lemma cornerSet_scale (hc : 0 < c) : (S.scale c).cornerSet = scC c '' S.cornerSet := by
  ext w
  obtain ⟨w, rfl⟩ := scC_surjective hc w
  rw [(scC_injective hc).mem_set_image]
  have hinj := smul_right_injective ℂ hc.ne'
  constructor
  · rintro ⟨e, he, hq⟩
    have h1 := scE_scE' hc e
    rw [← h1] at hq
    exact ⟨scE c⁻¹ e, (mem_sides_scale hc).1 he, hq.imp (fun h => hinj h) fun h => hinj h⟩
  · rintro ⟨e, he, hq⟩
    exact ⟨scE c e, scE_mem hc he, hq.imp (congrArg (c • ·)) (congrArg (c • ·))⟩

lemma ncard_vertex_scale (hc : 0 < c) :
    ((S.scale c).cornerClass '' (S.scale c).cornerSet).ncard =
      (S.cornerClass '' S.cornerSet).ncard := by
  have h1 : (S.scale c).cornerClass '' (S.scale c).cornerSet =
      (fun C => scC c '' C) '' (S.cornerClass '' S.cornerSet) := by
    rw [cornerSet_scale hc, image_image, image_image]
    exact image_congr fun v _ => cornerClass_scale hc v
  rw [h1, ncard_image_of_injective _ (scC_injective hc).image_injective]

lemma hasGenus_scale (hc : 0 < c) {h : ℕ} (hE : S.HasGenus h) : (S.scale c).HasGenus h := by
  unfold HasGenus at hE ⊢
  rw [ncard_vertex_scale hc, ← hE]
  congr 1
  exact Nat.card_congr (Equiv.sigmaCongrRight fun i => (sideEquiv hc i).symm)

lemma volume_smul' (c : ℝ) (s : Set ℂ) :
    (volume (c • s)).toReal = c ^ 2 * (volume s).toReal := by
  rw [Measure.addHaar_smul, Complex.finrank_real_complex, abs_of_nonneg (sq_nonneg c),
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg c)]

lemma area_scale (S : PolySystem ι) (c : ℝ) : (S.scale c).area = c ^ 2 * S.area := by
  unfold area
  rw [mul_finsum]
  exact finsum_congr fun i => volume_smul' c _

/-- **the scaled surface has double zeros** -/
theorem IsDZ.scale (hc : 0 < c) {g : ℕ} (hS : S.IsDZ g) : (S.scale c).IsDZ g where
  surf := isTranslationSurface_scale hc hS.surf
  polygonal := isPolygonal_scale hc hS.polygonal
  simple := simpleCorners_scale hc hS.simple
  linked := isLinked_scale hc hS.linked
  convex i := (hS.convex i).smul c
  marked i := by show (S.marked i).image _ = ∅; rw [hS.marked i, Finset.image_empty]
  genus := hasGenus_scale hc hS.genus
  zeros := by rw [ncard_vertex_scale hc, hS.zeros]
  angle v hv := by
    rw [cornerSet_scale hc] at hv
    obtain ⟨v, hv, rfl⟩ := hv
    obtain ⟨ε₀, hε₀, h1⟩ := hS.angle v hv
    refine ⟨c * ε₀, mul_pos hc hε₀, fun ε h2 h3 => ?_⟩
    have h4 := h1 (ε / c) (div_pos h2 hc) ((div_lt_iff₀ hc).2 (by rwa [mul_comm] at h3))
    rw [cornerClass_scale hc, finsum_mem_image (scC_injective hc).injOn]
    have h5 : ∀ w : ι × ℂ, (volume ((S.scale c).piece (scC c w).1 ∩
        Metric.ball (scC c w).2 ε)).toReal =
        c ^ 2 * (volume (S.piece w.1 ∩ Metric.ball w.2 (ε / c))).toReal := fun w => by
      rw [← volume_smul', smul_set_inter₀ hc.ne', _root_.smul_ball hc.ne', Real.norm_eq_abs,
        abs_of_pos hc, mul_div_cancel₀ _ hc.ne']
      rfl
    simp only [h5]
    have h6 : ∀ f : ι × ℂ → ℝ, ∑ᶠ w ∈ S.cornerClass v, c ^ 2 * f w =
        c ^ 2 * ∑ᶠ w ∈ S.cornerClass v, f w := fun f => by
      rw [mul_finsum]
      exact finsum_congr fun w => by by_cases h : w ∈ S.cornerClass v <;> simp [h]
    rw [h6, h4]
    field_simp

end PolySystem

/-- **Theorem 1.9 (ii) from genus two** (tex 440–446, 6232–6243): if for every admissible `ρ` there
is a surface of genus two with one double zero, of positive area, for which `Φ` does not converge at
the rate `r` of Lemma 15.12 (tex 6222–6230, the unfolding of the table of Theorem 1.9 (i) marked at
its zero), then Theorem 1.9 (ii) holds in every genus `g ≥ 2`.

The hypothesis is data for the proof of Theorem 1.9 (ii). -/
theorem noPrescribedRate_surfaces_of_genus_two
    (h₂ : ∀ ρ : ℝ → ℝ, (∀ R, 1 ≤ R → 0 < ρ R ∧ ρ R ≤ 1) → Tendsto ρ atTop (𝓝 0) →
      ∃ (ι : Type) (_ : Finite ι) (S : PolySystem ι), S.IsDZ 2 ∧ 0 < S.area ∧
        ¬ ConvergesAtRate S.rate (majorant ρ)) :
    PolySystem.noPrescribedRate_surfacesStatement := by
  intro ρ hρ hρ0 g hg
  obtain ⟨ι₀, _, S₀, h1, h2, h3⟩ := h₂ ρ hρ hρ0
  obtain ⟨n, rfl⟩ : ∃ n, g = n + 1 := ⟨g - 1, by omega⟩
  obtain ⟨ι, _, S, h4, h5, h6⟩ := exists_isDZ_of_genus_two hρ
    (A := S₀.area) ⟨ι₀, inferInstance, S₀, h1, rfl, h3⟩ n (by omega)
  have hn : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hA : 0 < S.area := by rw [h5]; exact mul_pos hn h2
  have hc : 0 < (Real.sqrt S.area)⁻¹ := inv_pos.2 (Real.sqrt_pos.2 hA)
  have h7 : (S.scale (Real.sqrt S.area)⁻¹).area = 1 := by
    rw [PolySystem.area_scale, inv_pow, Real.sq_sqrt hA.le, inv_mul_cancel₀ hA.ne']
  refine ⟨ι, inferInstance, _, (h4.scale hc).isDoubleZeroSurface h7, fun b hb => ?_⟩
  refine h6 (PolySystem.convergesAtRate_of_scale hc h4.surf hρ ⟨b, ?_⟩)
  obtain ⟨M, hM⟩ := hb
  rw [eventually_map] at hM
  refine IsBigO.of_bound M ?_
  filter_upwards [hM, eventually_ge_atTop 1] with L hL hL1
  have h8 := (hρ L hL1).1
  have h9 : ρ L ≤ majorant ρ L := le_majorant_self hρ L hL1
  rw [div_le_iff₀ h8] at hL
  have hM0 : 0 ≤ M := by
    by_contra h
    have := abs_nonneg (((S.scale (Real.sqrt S.area)⁻¹).count L : ℝ) / L ^ 2 - b)
    nlinarith
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (h8.trans_le h9)]
  exact hL.trans (mul_le_mul_of_nonneg_left h9 hM0)

end RationalBilliards
