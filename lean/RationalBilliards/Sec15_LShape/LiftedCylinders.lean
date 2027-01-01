/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec15_LShape.CyclicCovers
import RationalBilliards.Sec14_Billiards.UnfoldingOrbits

/-!
# Lifting cylinders to a cyclic cover (Lemma 15.14, first step; tex 6131–6151)

For a surface presented by polygons and values `χ` on the sides (`Sec15_LShape/CyclicCovers.lean`),
`p` prime:

* `sameFam_up_of_hol_ne`: if `χ(γ) ≠ 0`, all lifts of the trajectory lie in one cylinder of the
  cover;
* `eq_of_sameFam_up`: **if `χ(γ) = 0`, the lifts to different sheets lie in different cylinders**:
  the cylinder upstairs is the band of one cycle (`inBand_of_eqvGen`), and a band does not come
  back to the same cycle after a transverse displacement (`eq_zero_of_slide_mem_cyc`), as sides
  are bounded;
* `Vanishes F`: `χ` vanishes on the core curve of the cylinder `F` (independent of the trajectory);
* `count_cyclicCover`: **the count of tex 6143–6148**,
  `N_{Z_χ}(R) = p · #{C : χ(γ_C) = 0, |γ_C| ≤ R} + #{C : χ(γ_C) ≠ 0, p |γ_C| ≤ R}`.

The probability that `χ(γ_C) = 0` for a random nonzero class (tex 6131–6136) is in
`Sec15_LShape/CoreCurveNonzero.lean`, the average (6149–6151) in
`Sec15_LShape/CyclicCoversAverage.lean`.
-/

open Set

namespace RationalBilliards
namespace PolySystem

variable {ι : Type*} {S : PolySystem ι}

/-! ### A band does not return to its cycle -/

/-- if a cycle can be slid by `η` and is then the same cycle, `η = 0`: otherwise it could be slid by
all multiples of `η`, but the entry point stays on a side -/
theorem eq_zero_of_slide_mem_cyc (hS : S.IsTranslationSurface) {β : State ι} {n : ℕ}
    (hc : S.IsCycle β n) {η : ℝ} (hB : S.Band β η) (h : β ∈ S.cyc (S.slide β η)) : η = 0 := by
  have hcη := hB.isCycle hS hc
  have hcyc : S.cyc β = S.cyc (S.slide β η) := hcη.cyc_eq h
  have hall : ∀ q : ℕ, S.Band β (q * η) := by
    intro q
    induction q with
    | zero => simpa using S.band_zero β
    | succ q ih =>
      have := hB.add hS hc ((band_congr hcyc).1 ih)
      rwa [show ((q + 1 : ℕ) : ℝ) * η = η + q * η by push_cast; ring]
  obtain ⟨e, e', hl, -⟩ := hc.isLeg hS
  have hv := hl.entry.vel_ne_zero
  have hdv : ((e.2 - e.1) / β.vel).im ≠ 0 := im_div_symm_ne hl.entry.im_pos.ne'
  have hd : e.2 - e.1 ≠ 0 := fun h0 => hdv (by rw [h0, zero_div, Complex.zero_im])
  set c := ‖e.2 - e.1‖ / |((e.2 - e.1) / β.vel).im| with hcdef
  have hcpos : 0 < c := div_pos (norm_pos_iff.2 hd) (abs_pos.2 hdv)
  have hseg : ∀ x ∈ openSegment ℝ e.1 e.2, ‖x - e.1‖ ≤ ‖e.2 - e.1‖ := by
    intro x hx
    rw [openSegment_eq_image'] at hx
    obtain ⟨t, ht, rfl⟩ := hx
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1.le]
    exact mul_le_of_le_one_left (norm_nonneg _) ht.2.le
  have hbd : ∀ q : ℕ, q * (|η| * c) ≤ 2 * ‖e.2 - e.1‖ := by
    intro q
    have h1 := (hall q β (S.mem_cyc_self β) e e' hl).1.entry
    have h2 := hseg _ h1.pos
    have h3 := hseg _ hl.entry.pos
    rw [hl.entry.slide_eq hS.wellFormed] at h2
    have h4 : ‖sideDisp β.vel (e.2 - e.1) (q * η)‖ = q * (|η| * c) := by
      rw [norm_sideDisp, abs_mul, Nat.abs_cast, mul_assoc]
    rw [← h4]
    calc ‖sideDisp β.vel (e.2 - e.1) (q * η)‖
        = ‖(β.pos + sideDisp β.vel (e.2 - e.1) (q * η) - e.1) - (β.pos - e.1)‖ := by
          congr 1; ring
      _ ≤ _ := (norm_sub_le _ _).trans (by
          rw [two_mul]; exact add_le_add h2 h3)
  by_contra hη
  have hpos : 0 < |η| * c := mul_pos (abs_pos.2 hη) hcpos
  obtain ⟨q, hq⟩ := exists_nat_gt (2 * ‖e.2 - e.1‖ / (|η| * c))
  rw [div_lt_iff₀ hpos] at hq
  exact absurd (hbd q) (not_le.2 hq)

/-! ### Steps upstairs and downstairs -/

variable {p : ℕ} {χ : ι → ℂ × ℂ → ZMod p}

lemma sameTrajectory_dn {A B : State (ι × ZMod p)}
    (h : (S.cyclicCover χ).SameTrajectory A B) : S.SameTrajectory (dn A) (dn B) := by
  obtain ⟨n, hn, b, hb, h1, h2, s, hs0, hs, h3⟩ := h
  rw [← up_dn A, orbit_up] at hb
  obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.1 hb
  exact ⟨n, hn, c, hc, congrArg Prod.fst h1, h2, s, hs0, hs, h3⟩

lemma sameTrajectory_up (k : ZMod p) {a b : State ι} (h : S.SameTrajectory a b) :
    ∃ k', (S.cyclicCover χ).SameTrajectory (up k a) (up k' b) := by
  obtain ⟨n, hn, c, hc, h1, h2, s, hs0, hs, h3⟩ := h
  refine ⟨k + S.mon χ a n, n, hn, up (k + S.mon χ a n) c, ?_, ?_, h2, s, hs0, hs, h3⟩
  · rw [orbit_up, hc]; rfl
  · show (b.piece, _) = (c.piece, _); rw [h1]

lemma sameTrajectory_shift (d : ZMod p) {A B : State (ι × ZMod p)}
    (h : (S.cyclicCover χ).SameTrajectory A B) :
    (S.cyclicCover χ).SameTrajectory (up (A.piece.2 + d) (dn A)) (up (B.piece.2 + d) (dn B)) := by
  obtain ⟨n, hn, b, hb, h1, h2, s, hs0, hs, h3⟩ := h
  rw [← up_dn A, orbit_up] at hb
  obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.1 hb
  refine ⟨n, hn, up (A.piece.2 + d + S.mon χ (dn A) n) c, ?_, ?_, h2, s, hs0, hs, h3⟩
  · rw [orbit_up, hc]; rfl
  · have h5 : B.piece.1 = c.piece := congrArg Prod.fst h1
    refine Prod.ext h5 ?_
    have h4 : B.piece.2 = A.piece.2 + S.mon χ (dn A) n := congrArg Prod.snd h1
    show B.piece.2 + d = A.piece.2 + d + S.mon χ (dn A) n
    rw [h4]; ring

variable [hp : Fact p.Prime]

lemma mem_periodicStates_up {k : ZMod p} {a : State ι} :
    up k a ∈ (S.cyclicCover χ).periodicStates ↔ a ∈ S.periodicStates := by
  unfold periodicStates
  simp only [mem_ofPred_eq, isPeriodic_up]
  exact Iff.rfl

lemma mem_periodicStates_dn {A : State (ι × ZMod p)}
    (h : A ∈ (S.cyclicCover χ).periodicStates) : dn A ∈ S.periodicStates :=
  mem_periodicStates_up.1 (show up A.piece.2 (dn A) ∈ (S.cyclicCover χ).periodicStates from h)

lemma transverse_up_iff {k k' : ZMod p} {a b : State ι} :
    (S.cyclicCover χ).Transverse (up k a) (up k' b) ↔ k' = k ∧ S.Transverse a b := by
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨congrArg Prod.snd h1, congrArg Prod.fst h1, h2, h3, fun y hy =>
      mem_periodicStates_up.1 (h4 y hy : up k ⟨a.piece, y, a.vel⟩ ∈ _)⟩
  · rintro ⟨rfl, h1, h2, h3, h4⟩
    exact ⟨Prod.ext h1 rfl, h2, h3, fun y hy =>
      (mem_periodicStates_up.2 (h4 y hy) : up k' ⟨a.piece, y, a.vel⟩ ∈ _)⟩

omit hp in
lemma reversal_up_iff {k k' : ZMod p} {a b : State ι} :
    Reversal (up k a) (up k' b) ↔ k' = k ∧ Reversal a b := by
  constructor
  · intro h
    exact ⟨congrArg (fun A : State (ι × ZMod p) => A.piece.2) h, congrArg dn h⟩
  · rintro ⟨rfl, h⟩
    exact congrArg (up k') h

omit hp in
lemma slide_up (hS : S.IsTranslationSurface) (hS' : (S.cyclicCover χ).IsTranslationSurface)
    {β : State ι} {e : ℂ × ℂ} (he : S.IsEntry β e) (k : ZMod p) (η : ℝ) :
    (S.cyclicCover χ).slide (up k β) η = up k (S.slide β η) := by
  have he' : (S.cyclicCover χ).IsEntry (up k β) e := ⟨he.mem, he.pos, he.im_pos⟩
  rw [he'.slide_eq hS'.wellFormed, he.slide_eq hS.wellFormed]
  rfl

/-! ### Families upstairs and downstairs -/

lemma SameFam.dn {A B : State (ι × ZMod p)} (h : (S.cyclicCover χ).SameFam A B) :
    S.SameFam (dn A) (dn B) := by
  obtain ⟨hA, hB, h⟩ := h
  have key : ∀ X Y : (S.cyclicCover χ).periodicStates,
      Relation.EqvGen (S.cyclicCover χ).FamilyStep X Y →
      S.SameFam (PolySystem.dn X.1) (PolySystem.dn Y.1) := by
    intro X Y hXY
    induction hXY with
    | rel X Y hs =>
      have hX : PolySystem.dn X.1 ∈ S.periodicStates := mem_periodicStates_dn X.2
      have hY : PolySystem.dn Y.1 ∈ S.periodicStates := mem_periodicStates_dn Y.2
      rcases hs with hs | hs | hs
      · exact sameFam_of_sameTrajectory hX hY (sameTrajectory_dn hs)
      · exact sameFam_of_transverse hX hY (transverse_up_iff (k := X.1.piece.2)
          (k' := Y.1.piece.2) (a := PolySystem.dn X.1) (b := PolySystem.dn Y.1).1 hs).2
      · exact sameFam_of_reversal hX hY (reversal_up_iff (k := X.1.piece.2)
          (k' := Y.1.piece.2) (a := PolySystem.dn X.1) (b := PolySystem.dn Y.1).1 hs).2
    | refl X => exact sameFam_refl (mem_periodicStates_dn X.2)
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
  exact key ⟨A, hA⟩ ⟨B, hB⟩ h

/-- the deck group preserves the families -/
lemma SameFam.shift (d : ZMod p) {A B : State (ι × ZMod p)} (h : (S.cyclicCover χ).SameFam A B) :
    (S.cyclicCover χ).SameFam (up (A.piece.2 + d) (PolySystem.dn A))
      (up (B.piece.2 + d) (PolySystem.dn B)) := by
  obtain ⟨hA, hB, h⟩ := h
  have hper : ∀ X : (S.cyclicCover χ).periodicStates, up (X.1.piece.2 + d) (PolySystem.dn X.1) ∈
      (S.cyclicCover χ).periodicStates := fun X => mem_periodicStates_up.2
    (mem_periodicStates_dn X.2)
  have key : ∀ X Y : (S.cyclicCover χ).periodicStates,
      Relation.EqvGen (S.cyclicCover χ).FamilyStep X Y →
      (S.cyclicCover χ).SameFam (up (X.1.piece.2 + d) (PolySystem.dn X.1))
        (up (Y.1.piece.2 + d) (PolySystem.dn Y.1)) := by
    intro X Y hXY
    induction hXY with
    | rel X Y hs =>
      rcases hs with hs | hs | hs
      · exact sameFam_of_sameTrajectory (hper X) (hper Y) (sameTrajectory_shift d hs)
      · have := (transverse_up_iff (k := X.1.piece.2) (k' := Y.1.piece.2)
          (a := PolySystem.dn X.1) (b := PolySystem.dn Y.1)).1 hs
        exact sameFam_of_transverse (hper X) (hper Y) (transverse_up_iff.2 ⟨by rw [this.1], this.2⟩)
      · have := (reversal_up_iff (k := X.1.piece.2) (k' := Y.1.piece.2)
          (a := PolySystem.dn X.1) (b := PolySystem.dn Y.1)).1 hs
        exact sameFam_of_reversal (hper X) (hper Y) (reversal_up_iff.2 ⟨by rw [this.1], this.2⟩)
    | refl X => exact sameFam_refl (hper X)
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
  exact key ⟨A, hA⟩ ⟨B, hB⟩ h

/-- a family downstairs lifts from any sheet -/
lemma SameFam.up {a b : State ι} (h : S.SameFam a b) (k : ZMod p) :
    ∃ k', (S.cyclicCover χ).SameFam (PolySystem.up k a) (PolySystem.up k' b) := by
  obtain ⟨ha, hb, h⟩ := h
  have key : ∀ X Y : S.periodicStates, Relation.EqvGen S.FamilyStep X Y →
      ∀ k : ZMod p, ∃ k',
        (S.cyclicCover χ).SameFam (PolySystem.up k X.1) (PolySystem.up k' Y.1) := by
    intro X Y hXY
    induction hXY with
    | rel X Y hs =>
      intro k
      rcases hs with hs | hs | hs
      · obtain ⟨k', h'⟩ := sameTrajectory_up (χ := χ) k hs
        exact ⟨k', sameFam_of_sameTrajectory (mem_periodicStates_up.2 X.2)
          (mem_periodicStates_up.2 Y.2) h'⟩
      · exact ⟨k, sameFam_of_transverse (mem_periodicStates_up.2 X.2)
          (mem_periodicStates_up.2 Y.2) (transverse_up_iff.2 ⟨rfl, hs⟩)⟩
      · exact ⟨k, sameFam_of_reversal (mem_periodicStates_up.2 X.2)
          (mem_periodicStates_up.2 Y.2) (reversal_up_iff.2 ⟨rfl, hs⟩)⟩
    | refl X => exact fun k => ⟨k, sameFam_refl (mem_periodicStates_up.2 X.2)⟩
    | symm X Y _ ih =>
      intro k
      obtain ⟨k', h'⟩ := ih 0
      refine ⟨k - k', ?_⟩
      have := h'.symm.shift (k - k')
      simpa [PolySystem.up, PolySystem.dn] using this
    | trans _ _ _ _ _ ih1 ih2 =>
      intro k
      obtain ⟨k', h1⟩ := ih1 k
      obtain ⟨k'', h2⟩ := ih2 k'
      exact ⟨k'', h1.trans h2⟩
  exact key ⟨a, ha⟩ ⟨b, hb⟩ h k

/-! ### The value of `χ` on a cycle -/

omit hp in
lemma mon_fwd (hS : S.IsTranslationSurface) {β : State ι} {n : ℕ} (hc : S.IsCycle β n) {s : ℝ}
    (hs0 : 0 < s) (hs : s < S.hitTime β) (j : ℕ) : S.mon χ (β.fwd s) j = S.mon χ β j := by
  obtain ⟨e, e', hl, -⟩ := hc.isLeg hS
  have hW := hS.wellFormed
  have hv := hl.entry.vel_ne_zero
  induction j with
  | zero => rfl
  | succ j ih =>
    show S.mon χ (β.fwd s) j + _ = S.mon χ β j + _
    rw [ih]
    congr 1
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · show S.stepχ χ (β.fwd s) = S.stepχ χ β
      rw [stepχ_eq hW hl.avoids hl.mem' hl.hit]
      exact stepχ_eq hW (avoidsMarked_fwd hW β hv hs0.le hs hl.avoids) hl.mem'
        (by rw [hitPoint_fwd hW β hv hs0.le hs]; exact hl.hit)
    · rw [orbit_fwd hW β hv hs0.le hs hl.regularHit hj]

/-- after one period the cycle through a periodic state closes, and `hol` is the value of `χ` on it
-/
lemma cycle_period (hS : S.IsTranslationSurface) {β : State ι} {n : ℕ} (hc : S.IsCycle β n) {s : ℝ}
    (hs0 : 0 < s) (hs : s < S.hitTime β) (hper : S.IsPeriodic (β.fwd s)) :
    S.orbit β (S.period (β.fwd s)) = some β ∧
      S.hol χ (β.fwd s) = S.mon χ β (S.period (β.fwd s)) := by
  obtain ⟨e, e', hl, -⟩ := hc.isLeg hS
  have hW := hS.wellFormed
  have hf : ∀ {k : ℕ}, 1 ≤ k → S.orbit (β.fwd s) k = S.orbit β k := fun hk =>
    orbit_fwd hW β hl.entry.vel_ne_zero hs0.le hs hl.regularHit hk
  obtain ⟨hP, -, h2⟩ := isPeriodicWith_period hper
  set P := S.period (β.fwd s)
  rw [hf (by omega), hf le_rfl] at h2
  obtain ⟨γ, hγ⟩ := hc.exists_orbit P
  obtain ⟨f, f', hlγ, -⟩ := hc.isLeg_of_orbit hS hγ
  have h3 : S.step γ = S.step β := by
    have : (S.orbit β P).bind S.step = S.step β := h2
    rwa [hγ] at this
  have h4 : γ = β := step_inj_of_leg hS hlγ hl h3
  rw [h4] at hγ
  refine ⟨hγ, ?_⟩
  rw [hol, mon_fwd hS hc hs0 hs, mon_fwd hS hc hs0 hs, add_comm 1, mon_add hγ]
  ring

/-- **if `χ(γ) ≠ 0`, all lifts lie in one cylinder** (tex 6139–6140) -/
theorem sameFam_up_of_hol_ne (hS : S.IsTranslationSurface) {a : State ι}
    (ha : a ∈ S.periodicStates) (h : S.hol χ a ≠ 0) (k k' : ZMod p) :
    (S.cyclicCover χ).SameFam (up k a) (up k' a) := by
  obtain ⟨β, n, hc, -, s, hs0, hs, rfl⟩ := exists_cycle_of_periodic hS ha
  obtain ⟨h1, h2⟩ := cycle_period (χ := χ) hS hc hs0 hs ha.2.2.2
  obtain ⟨hP, -, -⟩ := isPeriodicWith_period ha.2.2.2
  obtain ⟨e, e', hl, -⟩ := hc.isLeg hS
  set P := S.period (β.fwd s)
  have hcP : S.IsCycle β P := ⟨hP, hc.entry, h1⟩
  refine sameFam_of_sameTrajectory (mem_periodicStates_up.2 ha) (mem_periodicStates_up.2 ha) ?_
  let q : ℕ := ((k' - k) / S.hol χ (β.fwd s)).val + p
  have hq : 0 < q := Nat.add_pos_right _ hp.out.pos
  have hj : 1 ≤ P * q := Nat.mul_pos hP hq
  refine ⟨P * q, hj, up k' β, ?_, rfl, rfl, s, hs0, hs, rfl⟩
  rw [orbit_up, orbit_fwd hS.wellFormed β hl.entry.vel_ne_zero hs0.le hs hl.regularHit hj,
    hcP.orbit_mul, mon_fwd hS hc hs0 hs, mon_mul h1, ← h2]
  show some (up _ β) = some (up k' β)
  congr 2
  simp only [q, Nat.cast_add, ZMod.natCast_val, ZMod.cast_id', id_eq, CharP.cast_eq_zero, add_zero]
  rw [div_mul_cancel₀ _ h]; ring

/-- **if `χ(γ) = 0`, lifts to different sheets lie in different cylinders** (tex 6138–6139) -/
theorem eq_of_sameFam_up (hS : S.IsTranslationSurface) (hχ : S.IsCochain χ) {a : State ι}
    (h : S.hol χ a = 0) {k k' : ZMod p} (hf : (S.cyclicCover χ).SameFam (up k a) (up k' a)) :
    k = k' := by
  have hS' := isTranslationSurface_cyclicCover S χ hS hχ
  obtain ⟨hA, hA', hgen⟩ := hf
  have ha : a ∈ S.periodicStates := mem_periodicStates_up.1 hA
  obtain ⟨B', n, hc', -, s, hs0, hs, hB'⟩ := exists_cycle_of_periodic hS' hA
  set β := dn B' with hβ
  have hk : B'.piece.2 = k := congrArg (fun A : State (ι × ZMod p) => A.piece.2) hB'.symm
  have hB'' : B' = up k β := by rw [← hk]; rfl
  have haβ : a = β.fwd s := congrArg dn hB'
  -- the cycle downstairs
  have horb : ∀ j, (S.cyclicCover χ).orbit B' j = (S.orbit β j).map (up (k + S.mon χ β j)) :=
    fun j => by rw [hB'', orbit_up]
  have hent : ∃ e, S.IsEntry β e := by
    obtain ⟨e, he⟩ := hc'.entry
    exact ⟨e, he.mem, he.pos, he.im_pos⟩
  have hc : S.IsCycle β n := by
    refine ⟨hc'.pos, hent, ?_⟩
    have h1 := hc'.orbit
    rw [horb] at h1
    obtain ⟨c, hc1, hc2⟩ := Option.map_eq_some_iff.1 h1
    rw [hc1, ← dn_up (k + S.mon χ β n) c, hc2]
  have hin0 : (S.cyclicCover χ).InBand B' (up k a) := by rw [hB']; exact inBand_fwd _ hs0 hs
  have hin : (S.cyclicCover χ).InBand B' (up k' a) := (inBand_of_eqvGen hS' hc' hgen).1 hin0
  have hbd : ∀ γ' ∈ (S.cyclicCover χ).cyc B', ∃ j, ∃ γ, S.orbit β j = some γ ∧
      γ' = up (k + S.mon χ β j) γ := by
    rintro γ' ⟨j, hj⟩
    rw [horb] at hj
    obtain ⟨γ, h1, h2⟩ := Option.map_eq_some_iff.1 hj
    exact ⟨j, γ, h1, h2.symm⟩
  rcases hin with ⟨η, hη, γ', ⟨j, hj⟩, s', hs0', hs', hfw⟩ |
    ⟨η, hη, γ', ⟨j, hj⟩, s', hs0', hs', hfw⟩
  · have hBη := hη η right_mem_uIcc
    have hcη := hBη.isCycle hS' hc'
    -- the boundary state is the lift of `β` to the sheet `k'`
    obtain ⟨f, hf⟩ := hcη.isEntry_of_orbit hS' j γ' hj
    obtain ⟨e, he⟩ := hent
    have hγ' : up k' β = γ' := by
      refine fwd_inj_of_boundary (S := S.cyclicCover χ)
        (show β.pos ∉ S.piece β.piece from he.not_mem hS.wellFormed)
        (hf.not_mem hS'.wellFormed) hs0 hs hs0' hs' ?_
      rw [← hfw, haβ]; rfl
    -- downstairs the slid cycle passes through `β`
    have hslide : (S.cyclicCover χ).slide B' η = up k (S.slide β η) := by
      rw [hB'', slide_up hS hS' he]
    have hBd : S.Band β η := by
      rintro γ ⟨i, hi⟩ e₁ e₂ hl
      have hm : up (k + S.mon χ β i) γ ∈ (S.cyclicCover χ).cyc B' := ⟨i, by rw [horb, hi]; rfl⟩
      have hl' : (S.cyclicCover χ).IsLeg (up (k + S.mon χ β i) γ) e₁ e₂ :=
        ⟨⟨hl.entry.mem, hl.entry.pos, hl.entry.im_pos⟩, hl.avoids, hl.mem', hl.hit⟩
      obtain ⟨h1, h2⟩ := hBη _ hm e₁ e₂ hl'
      rw [slide_up hS hS' hl.entry] at h1 h2
      exact ⟨⟨⟨h1.entry.mem, h1.entry.pos, h1.entry.im_pos⟩, h1.avoids, h1.mem', h1.hit⟩, h2⟩
    have hmem : β ∈ S.cyc (S.slide β η) := by
      refine ⟨j, ?_⟩
      rw [hslide, orbit_up] at hj
      obtain ⟨c, h1, h2⟩ := Option.map_eq_some_iff.1 hj
      rw [h1, ← dn_up (k + S.mon χ (S.slide β η) j) c, h2, ← hγ', dn_up]
    have hη0 := eq_zero_of_slide_mem_cyc hS hc hBd hmem
    subst hη0
    rw [slide_zero, horb] at hj
    obtain ⟨c, h1, h2⟩ := Option.map_eq_some_iff.1 hj
    rw [← hγ'] at h2
    obtain ⟨h3, rfl⟩ := up_inj h2
    -- `χ` vanishes on the closed path
    have h4 : S.mon χ β j = 0 := by
      rcases Nat.eq_zero_or_pos j with rfl | hj0
      · rfl
      subst haβ
      have hper := ha.2.2.2
      obtain ⟨e₁, e₂, hl, -⟩ := hc.isLeg hS
      have hf' : ∀ {i : ℕ}, 1 ≤ i → S.orbit (β.fwd s) i = S.orbit β i := fun hi =>
        orbit_fwd hS.wellFormed β hl.entry.vel_ne_zero hs0.le hs hl.regularHit hi
      have h5 : S.IsPeriodicWith (β.fwd s) j := by
        refine ⟨hj0, (isPeriodicWith_period hper).2.1, ?_⟩
        rw [hf' (by omega), hf' le_rfl, orbit_of_eq_some h1]
      obtain ⟨q, hq⟩ := (isPeriodicWith_iff_dvd hper hj0).1 h5
      have h6 := mon_periods (χ := χ) hper q
      rw [← hq, h, mul_zero, add_zero, mon_fwd hS hc hs0 hs, mon_fwd hS hc hs0 hs, add_comm 1,
        mon_add h1] at h6
      linear_combination h6
    rw [← h3, h4, add_zero]
  · -- the reversed state has the opposite velocity
    exfalso
    have hcη := (hη η right_mem_uIcc).isCycle hS' hc'
    have h1 := hcη.vel_of_orbit hS' j γ' hj
    have h2 : -a.vel = γ'.vel := congrArg State.vel hfw
    rw [h1] at h2
    have h3 : a.vel = B'.vel := congrArg State.vel hB'
    have h4 : -a.vel = a.vel := by rw [h2, h3]; rfl
    have h5 : a.vel = 0 := by
      have : (2 : ℂ) * a.vel = 0 := by linear_combination -h4
      simpa using this
    have := ha.2.2.1
    rw [h5, norm_zero] at this
    exact zero_ne_one this

/-! ### The count -/

omit hp in
/-- the family of a state, for two related states -/
lemma fam_eq_of_sameFam {a b : S.periodicStates} (h : S.SameFam a.1 b.1) : S.fam a = S.fam b :=
  S.fam_eq_iff.2 (let ⟨_, _, h⟩ := h; h)

omit hp in
lemma sameFam_of_fam_eq {a b : S.periodicStates} (h : S.fam a = S.fam b) : S.SameFam a.1 b.1 :=
  ⟨a.2, b.2, S.fam_eq_iff.1 h⟩

/-- whether `χ` vanishes on the closed trajectory depends only on the cylinder -/
theorem hol_eq_zero_iff (hS : S.IsTranslationSurface) (hχ : S.IsCochain χ) {a b : State ι}
    (h : S.SameFam a b) : S.hol χ a = 0 ↔ S.hol χ b = 0 := by
  have key : ∀ {a b : State ι}, S.SameFam a b → S.hol χ a = 0 → S.hol χ b = 0 := by
    intro a b h h0
    by_contra h1
    obtain ⟨k', h2⟩ := h.up (χ := χ) 0
    -- all lifts of `b` lie in one family, so two different lifts of `a` do
    have h3 := sameFam_up_of_hol_ne hS (let ⟨_, hb, _⟩ := h; hb) h1 k' (k' + 1)
    have h4 := h2.shift 1
    have h5 := (h2.trans h3).trans h4.symm
    have h6 : (0 : ZMod p) = 0 + 1 := eq_of_sameFam_up hS hχ h0 h5
    rw [zero_add] at h6
    exact zero_ne_one h6
  exact ⟨key h, key h.symm⟩

variable (χ) in
/-- (D) **`χ` vanishes on the core curve of the cylinder `F`** (tex 6134) -/
def Vanishes (F : S.Family) : Prop := ∀ a : S.periodicStates, S.fam a = F → S.hol χ a.1 = 0

lemma vanishes_fam (hS : S.IsTranslationSurface) (hχ : S.IsCochain χ) (a : S.periodicStates) :
    Vanishes χ (S.fam a) ↔ S.hol χ a.1 = 0 :=
  ⟨fun h => h a rfl, fun h _ hb =>
    (hol_eq_zero_iff hS hχ (sameFam_of_fam_eq hb)).2 h⟩

variable (χ) in
/-- the lift of a periodic state to the sheet `k` -/
def upPS (k : ZMod p) (a : S.periodicStates) : (S.cyclicCover χ).periodicStates :=
  ⟨up k a.1, mem_periodicStates_up.2 a.2⟩

variable (χ) in
/-- a lift of the cylinder `F`, through a chosen state -/
noncomputable def liftFam (F : S.Family) (k : ZMod p) : (S.cyclicCover χ).Family :=
  (S.cyclicCover χ).fam (upPS χ k (S.exists_fam F).choose)

/-- every cylinder upstairs is a lift -/
lemma exists_liftFam (G : (S.cyclicCover χ).Family) : ∃ F k, liftFam χ F k = G := by
  obtain ⟨A, rfl⟩ := (S.cyclicCover χ).exists_fam G
  let a : S.periodicStates := ⟨dn A.1, mem_periodicStates_dn A.2⟩
  have h1 := (S.exists_fam (S.fam a)).choose_spec
  obtain ⟨k', h2⟩ := (sameFam_of_fam_eq h1).symm.up (χ := χ) A.1.piece.2
  exact ⟨S.fam a, k', (fam_eq_of_sameFam (a := A)
    (b := upPS χ k' (S.exists_fam (S.fam a)).choose) h2).symm⟩

lemma liftFam_eq (hS : S.IsTranslationSurface) (hχ : S.IsCochain χ) {F F' : S.Family}
    {k k' : ZMod p} : liftFam χ F k = liftFam χ F' k' ↔ F = F' ∧ (Vanishes χ F → k = k') := by
  have hF := (S.exists_fam F).choose_spec
  have hF' := (S.exists_fam F').choose_spec
  constructor
  · intro h
    have h1 := sameFam_of_fam_eq h
    have h2 : F = F' := by
      rw [← hF, ← hF']; exact fam_eq_of_sameFam h1.dn
    subst h2
    exact ⟨rfl, fun hv => eq_of_sameFam_up hS hχ (hv _ hF) h1⟩
  · rintro ⟨rfl, h⟩
    by_cases hv : Vanishes χ F
    · rw [h hv]
    · refine fam_eq_of_sameFam (sameFam_up_of_hol_ne hS (S.exists_fam F).choose.2 ?_ k k')
      rw [← hF, vanishes_fam hS hχ] at hv
      exact hv

/-- **the circumference of a lift** (tex 6138–6140) -/
lemma liftFam_mem_iff (hS : S.IsTranslationSurface) (hχ : S.IsCochain χ) (F : S.Family)
    (k : ZMod p) (R : ℝ) : liftFam χ F k ∈ (S.cyclicCover χ).familiesUpTo R ↔
      (Vanishes χ F ∧ F ∈ S.familiesUpTo R) ∨ (¬ Vanishes χ F ∧ F ∈ S.familiesUpTo (R / p)) := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.out.pos
  have hF := (S.exists_fam F).choose_spec
  -- lengths upstairs, in terms of states downstairs
  have h1 : liftFam χ F k ∈ (S.cyclicCover χ).familiesUpTo R ↔
      ∀ a : S.periodicStates, S.fam a = F → (S.cyclicCover χ).primLength (up 0 a.1) ≤ R := by
    have hlen : ∀ (k k' : ZMod p) (a : S.periodicStates), (S.cyclicCover χ).primLength (up k a.1) =
        (S.cyclicCover χ).primLength (up k' a.1) := fun k k' a => by
      rw [up_primLength a.2.2.2.2, up_primLength a.2.2.2.2]
    constructor
    · intro h a ha
      obtain ⟨k', hk'⟩ := (sameFam_of_fam_eq (hF.trans ha.symm)).up (χ := χ) k
      rw [hlen 0 k' a]
      exact h (upPS χ k' a) (fam_eq_of_sameFam (a := upPS χ k' a) hk'.symm)
    · intro h A hA
      have h2 := (sameFam_of_fam_eq hA).dn
      have h3 := h ⟨dn A.1, mem_periodicStates_dn A.2⟩ (by rw [← hF]; exact fam_eq_of_sameFam h2)
      rw [hlen 0 A.1.piece.2] at h3
      exact h3
  rw [h1]
  by_cases hv : Vanishes χ F
  · simp only [hv, true_and, not_true_eq_false, false_and, or_false]
    refine forall₂_congr fun a ha => ?_
    rw [up_primLength a.2.2.2.2, ite_eq_left_of_eq_true _ _ (eq_true (hv a ha))]
  · simp only [hv, false_and, not_false_eq_true, true_and, false_or]
    refine forall₂_congr fun a ha => ?_
    have h0 : S.hol χ a.1 ≠ 0 := fun h => hv (by rw [← ha]; exact (vanishes_fam hS hχ a).2 h)
    rw [up_primLength a.2.2.2.2, ite_eq_right_of_eq_false _ _ (eq_false h0), le_div_iff₀' hp0]

/-- **The number of cylinders of a cyclic cover** (tex 6143–6148):
`N_{Z_χ}(R) = p · #{C : χ(γ_C) = 0, |γ_C| ≤ R} + #{C : χ(γ_C) ≠ 0, p |γ_C| ≤ R}` -/
theorem count_cyclicCover [Finite ι] (hS : S.IsTranslationSurface) (hχ : S.IsCochain χ) (R : ℝ) :
    (S.cyclicCover χ).count R =
      p * {F | Vanishes χ F ∧ F ∈ S.familiesUpTo R}.ncard +
        {F | ¬ Vanishes χ F ∧ F ∈ S.familiesUpTo (R / p)}.ncard := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  set A : Set S.Family := {F | Vanishes χ F ∧ F ∈ S.familiesUpTo R}
  set B : Set S.Family := {F | ¬ Vanishes χ F ∧ F ∈ S.familiesUpTo (R / p)}
  have hA : A.Finite := (finite_familiesUpTo' hS R).subset fun F h => h.2
  have hB : B.Finite := (finite_familiesUpTo' hS (R / p)).subset fun F h => h.2
  let f : S.Family × ZMod p → (S.cyclicCover χ).Family := fun x => liftFam χ x.1 x.2
  have h1 : (S.cyclicCover χ).familiesUpTo R =
      f '' (A ×ˢ (univ : Set (ZMod p))) ∪ (fun F => liftFam χ F 0) '' B := by
    ext G
    constructor
    · intro hG
      obtain ⟨F, k, rfl⟩ := exists_liftFam G
      rcases (liftFam_mem_iff hS hχ F k R).1 hG with h | h
      · exact Or.inl ⟨(F, k), ⟨h, mem_univ _⟩, rfl⟩
      · exact Or.inr ⟨F, h, (liftFam_eq hS hχ).2 ⟨rfl, fun hv => absurd hv h.1⟩⟩
    · rintro (⟨⟨F, k⟩, ⟨h, -⟩, rfl⟩ | ⟨F, h, rfl⟩)
      · exact (liftFam_mem_iff hS hχ F k R).2 (Or.inl h)
      · exact (liftFam_mem_iff hS hχ F 0 R).2 (Or.inr h)
  have hfin : (A ×ˢ (univ : Set (ZMod p))).Finite := hA.prod finite_univ
  have hdis : Disjoint (f '' (A ×ˢ (univ : Set (ZMod p)))) ((fun F => liftFam χ F 0) '' B) := by
    rw [Set.disjoint_left]
    rintro _ ⟨⟨F, k⟩, ⟨h, -⟩, rfl⟩ ⟨F', h', he⟩
    have h2 := ((liftFam_eq hS hχ).1 he).1
    exact h'.1 (h2 ▸ h.1)
  have hinjA : InjOn f (A ×ˢ (univ : Set (ZMod p))) := by
    rintro ⟨F, k⟩ ⟨h, -⟩ ⟨F', k'⟩ - he
    obtain ⟨h2, h3⟩ := (liftFam_eq hS hχ).1 he
    exact Prod.ext h2 (h3 h.1)
  have hinjB : InjOn (fun F => liftFam χ F 0) B := fun F _ F' _ he => ((liftFam_eq hS hχ).1 he).1
  unfold count
  rw [h1, ncard_union_eq hdis (hfin.image _) (hB.image _), hinjA.ncard_image,
    hinjB.ncard_image, ncard_prod, ncard_univ, Nat.card_zmod, mul_comm]

end PolySystem
end RationalBilliards
