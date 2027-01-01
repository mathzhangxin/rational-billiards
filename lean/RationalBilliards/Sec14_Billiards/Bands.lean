/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec14_Billiards.Crossing

/-!
# Bands of parallel periodic trajectories on a translation surface

For a translation surface presented by polygons (`PolySystem.IsTranslationSurface`) this file
develops the structure of periodic trajectories that underlies Section 14 of the paper:

* *legs*: a trajectory enters a piece through the open part of a side and runs regularly to the
  open part of another side (`IsLeg`); the flow is reversible on legs (`IsLeg.cross_bar`) and
  injective (`cross_inj`);
* *sliding*: an entry state can be moved along its side; the transverse coordinate is preserved
  by the flow (`IsLeg.exists_slide`, `IsLeg.cross_slide`);
* *cycles*: periodic entry states, and the band of parallel cycles around one (`Band`);
* **finiteness**: in a given direction there are only finitely many periodic families
  (`finite_families_of_direction`).
-/

open Set Filter Topology

namespace RationalBilliards

namespace PolySystem

variable {ι : Type*} {S : PolySystem ι}

/-! ### Displacement along a side with a prescribed transverse coordinate -/

/-- The displacement along a side of direction `d` whose transverse coordinate with respect to
the velocity `v` is `η` (i.e. `Im (w / v) = η`). -/
noncomputable def sideDisp (v d : ℂ) (η : ℝ) : ℂ := (η / (d / v).im) • d

lemma sideDisp_zero (v d : ℂ) : sideDisp v d 0 = 0 := by simp [sideDisp]

lemma sideDisp_add (v d : ℂ) (η η' : ℝ) :
    sideDisp v d (η + η') = sideDisp v d η + sideDisp v d η' := by
  simp only [sideDisp, add_div, add_smul]

lemma sideDisp_neg (v d : ℂ) (η : ℝ) : sideDisp v d (-η) = -sideDisp v d η := by
  simp only [sideDisp, neg_div, neg_smul]

lemma sideDisp_sub (v d : ℂ) (η η' : ℝ) :
    sideDisp v d (η - η') = sideDisp v d η - sideDisp v d η' := by
  rw [sub_eq_add_neg, sideDisp_add, sideDisp_neg, sub_eq_add_neg]

lemma sideDisp_mul (v d : ℂ) (θ η : ℝ) : sideDisp v d (θ * η) = θ • sideDisp v d η := by
  simp only [sideDisp, mul_div_assoc, mul_smul]

lemma sideDisp_neg_dir (v d : ℂ) (η : ℝ) : sideDisp v (-d) η = sideDisp v d η := by
  simp only [sideDisp, neg_div, Complex.neg_im, div_neg, neg_smul, smul_neg, neg_neg]

lemma sideDisp_im_self (v d : ℂ) (η : ℝ) : (sideDisp v d η / d).im = 0 := by
  rw [sideDisp, im_smul_div]
  by_cases hd : d = 0
  · simp [hd]
  · rw [div_self hd]; simp

lemma sideDisp_im (v d : ℂ) (η : ℝ) (h : (d / v).im ≠ 0) : (sideDisp v d η / v).im = η := by
  rw [sideDisp, im_smul_div, div_mul_cancel₀ _ h]

lemma eq_sideDisp {v d w : ℂ} (hd : d ≠ 0) (h : (d / v).im ≠ 0) (h0 : (w / d).im = 0) :
    w = sideDisp v d ((w / v).im) := by
  have hw : w = (w / d).re • d := by
    rw [Complex.real_smul]
    have : w / d = (((w / d).re : ℝ) : ℂ) := by apply Complex.ext <;> simp [h0]
    rw [← this, div_mul_cancel₀ _ hd]
  have h1 : (w / v).im = (w / d).re * (d / v).im := by
    conv_lhs => rw [hw]
    rw [im_smul_div]
  rw [sideDisp, h1, mul_div_cancel_right₀ _ h]
  exact hw

lemma norm_sideDisp (v d : ℂ) (η : ℝ) :
    ‖sideDisp v d η‖ = |η| * (‖d‖ / |(d / v).im|) := by
  rw [sideDisp, norm_smul, Real.norm_eq_abs, abs_div]; ring

lemma im_div_symm_ne {v d : ℂ} (h : (v / d).im ≠ 0) : (d / v).im ≠ 0 := by
  intro h0
  apply h
  have : v / d = (d / v)⁻¹ := by rw [inv_div]
  rw [this, Complex.inv_im, h0, neg_zero, zero_div]

/-! ### Orbits -/

lemma orbit_add (S : PolySystem ι) (st : State ι) (m k : ℕ) :
    S.orbit st (m + k) = (S.orbit st m).bind fun b => S.orbit b k := by
  induction k with
  | zero =>
    show S.orbit st m = (S.orbit st m).bind fun b => some b
    simp
  | succ k ih =>
    show (S.orbit st (m + k)).bind S.step = _
    rw [ih, Option.bind_assoc]
    rfl

lemma orbit_one (S : PolySystem ι) (st : State ι) : S.orbit st 1 = S.step st := rfl

lemma orbit_succ' (S : PolySystem ι) (st : State ι) (k : ℕ) :
    S.orbit st (k + 1) = (S.step st).bind fun b => S.orbit b k := by
  rw [add_comm, orbit_add]; rfl

lemma orbit_of_eq_some {st b : State ι} {m : ℕ} (h : S.orbit st m = some b) (k : ℕ) :
    S.orbit st (m + k) = S.orbit b k := by
  rw [orbit_add, h]; rfl

/-! ### Entries and legs -/

/-- The state after crossing the side `e'`. -/
noncomputable def cross (S : PolySystem ι) (γ : State ι) (e' : ℂ × ℂ) : State ι :=
  ⟨S.next γ.piece e', S.hitPoint γ + S.shift γ.piece e', γ.vel⟩

/-- The side glued to the side `e` of the piece `i`. -/
def glue (S : PolySystem ι) (i : ι) (e : ℂ × ℂ) : ℂ × ℂ := (e.2 + S.shift i e, e.1 + S.shift i e)

/-- The reversal of a leg: start at the hit point and run back. -/
noncomputable def bar (S : PolySystem ι) (γ : State ι) : State ι :=
  ⟨γ.piece, S.hitPoint γ, -γ.vel⟩

/-- `γ` sits on the open part of the side `e` of its piece and points into the piece. -/
structure IsEntry (S : PolySystem ι) (γ : State ι) (e : ℂ × ℂ) : Prop where
  mem : e ∈ S.sides γ.piece
  pos : γ.pos ∈ openSegment ℝ e.1 e.2
  im_pos : 0 < (γ.vel / (e.2 - e.1)).im

/-- `γ` enters through the open part of the side `e` and runs regularly to the open part of the
side `e'`. -/
structure IsLeg (S : PolySystem ι) (γ : State ι) (e e' : ℂ × ℂ) : Prop where
  entry : S.IsEntry γ e
  avoids : S.AvoidsMarked γ
  mem' : e' ∈ S.sides γ.piece
  hit : S.hitPoint γ ∈ openSegment ℝ e'.1 e'.2

variable {γ γ' : State ι} {e e' e₁ e₁' : ℂ × ℂ}

lemma IsEntry.vel_ne_zero (h : S.IsEntry γ e) : γ.vel ≠ 0 := by
  intro h0
  have := h.im_pos
  rw [h0, zero_div] at this
  simp at this

lemma IsEntry.not_mem (hW : S.WellFormed) (h : S.IsEntry γ e) : γ.pos ∉ S.piece γ.piece :=
  not_mem_piece_of_mem_segment hW h.mem (openSegment_subset_segment ℝ _ _ h.pos)

lemma IsEntry.hitTime_pos (hS : S.IsTranslationSurface) (h : S.IsEntry γ e) :
    0 < S.hitTime γ :=
  hitTime_pos_of_entry hS.wellFormed hS.leftOriented γ h.vel_ne_zero h.mem h.pos h.im_pos

lemma IsEntry.unique (hW : S.WellFormed) (h : S.IsEntry γ e) (h₁ : S.IsEntry γ e₁) : e = e₁ :=
  side_unique hW h.mem h₁.mem h.pos h₁.pos

lemma IsLeg.exit_im_neg (hS : S.IsTranslationSurface) (h : S.IsLeg γ e e') :
    (γ.vel / (e'.2 - e'.1)).im < 0 :=
  im_div_neg_of_exit hS.wellFormed hS.leftOriented γ (h.entry.hitTime_pos hS) h.mem' h.hit

lemma IsLeg.unique (hW : S.WellFormed) (h : S.IsLeg γ e e') (h₁ : S.IsLeg γ e₁ e₁') :
    e = e₁ ∧ e' = e₁' :=
  ⟨h.entry.unique hW h₁.entry, side_unique hW h.mem' h₁.mem' h.hit h₁.hit⟩

lemma IsLeg.regularHit (h : S.IsLeg γ e e') : S.RegularHit γ := ⟨h.avoids, e', h.mem', h.hit⟩

lemma IsLeg.step_eq (hS : S.IsTranslationSurface) (h : S.IsLeg γ e e') :
    S.step γ = some (S.cross γ e') := by
  rw [PolySystem.step_eq hS.wellFormed γ h.avoids h.mem' h.hit, hS.lin_eq _ _ h.mem']
  rfl

lemma IsEntry.exists_leg (hS : S.IsTranslationSurface) (h : S.IsEntry γ e)
    (hs : S.step γ = some γ') : ∃ e', S.IsLeg γ e e' ∧ γ' = S.cross γ e' := by
  obtain ⟨hav, e', he', hp⟩ := regularHit_of_step_eq_some hs
  have hl : S.IsLeg γ e e' := ⟨h, hav, he', hp⟩
  refine ⟨e', hl, ?_⟩
  rw [hl.step_eq hS] at hs
  exact (Option.some.inj hs).symm

lemma mem_openSegment_glue {i : ι} {p : ℂ} (hp : p ∈ openSegment ℝ e.1 e.2) :
    p + S.shift i e ∈ openSegment ℝ (S.glue i e).1 (S.glue i e).2 := by
  show p + S.shift i e ∈ openSegment ℝ (e.2 + S.shift i e) (e.1 + S.shift i e)
  rw [openSegment_symm, add_comm p, add_comm e.1, add_comm e.2, mem_openSegment_translate]
  exact hp

lemma glue_sub (i : ι) (e : ℂ × ℂ) : (S.glue i e).2 - (S.glue i e).1 = -(e.2 - e.1) := by
  show e.1 + S.shift i e - (e.2 + S.shift i e) = -(e.2 - e.1)
  ring

lemma IsLeg.cross_entry (hS : S.IsTranslationSurface) (h : S.IsLeg γ e e') :
    S.IsEntry (S.cross γ e') (S.glue γ.piece e') := by
  refine ⟨hS.glued_mem _ _ h.mem', mem_openSegment_glue h.hit, ?_⟩
  rw [glue_sub, div_neg, Complex.neg_im]
  have := h.exit_im_neg hS
  show 0 < -(γ.vel / (e'.2 - e'.1)).im
  linarith

lemma IsLeg.bar (hS : S.IsTranslationSurface) (h : S.IsLeg γ e e') : S.IsLeg (S.bar γ) e' e := by
  have hW := hS.wellFormed
  have hv := h.entry.vel_ne_zero
  have hT := h.entry.hitTime_pos hS
  have hpos := h.entry.not_mem hW
  refine ⟨⟨h.mem', h.hit, ?_⟩, avoidsMarked_rev_leg hW γ hv hT hpos h.avoids, h.entry.mem, ?_⟩
  · show 0 < (-γ.vel / (e'.2 - e'.1)).im
    rw [neg_div, Complex.neg_im]
    linarith [h.exit_im_neg hS]
  · rw [show S.hitPoint (S.bar γ) = γ.pos from hitPoint_rev_leg hW γ hv hT hpos]
    exact h.entry.pos

lemma IsLeg.hitPoint_bar (hS : S.IsTranslationSurface) (h : S.IsLeg γ e e') :
    S.hitPoint (S.bar γ) = γ.pos :=
  hitPoint_rev_leg hS.wellFormed γ h.entry.vel_ne_zero (h.entry.hitTime_pos hS)
    (h.entry.not_mem hS.wellFormed)

lemma IsLeg.hitTime_bar (hS : S.IsTranslationSurface) (h : S.IsLeg γ e e') :
    S.hitTime (S.bar γ) = S.hitTime γ :=
  hitTime_rev_leg hS.wellFormed γ h.entry.vel_ne_zero (h.entry.hitTime_pos hS)
    (h.entry.not_mem hS.wellFormed)

lemma IsLeg.bar_bar (hS : S.IsTranslationSurface) (h : S.IsLeg γ e e') : S.bar (S.bar γ) = γ :=
  State.ext rfl (h.hitPoint_bar hS) (neg_neg _)

/-- **Reversibility.** Crossing back from the reversal of the next leg gives the reversal of the
leg. -/
lemma IsLeg.cross_bar (hS : S.IsTranslationSurface) (h : S.IsLeg γ e e') {e'' : ℂ × ℂ}
    (h' : S.IsLeg (S.cross γ e') (S.glue γ.piece e') e'') :
    S.cross (S.bar (S.cross γ e')) (S.glue γ.piece e') = S.bar γ := by
  refine State.ext (hS.next_next _ _ h.mem') ?_ rfl
  show S.hitPoint (S.bar (S.cross γ e')) + S.shift (S.next γ.piece e') (S.glue γ.piece e') =
    S.hitPoint γ
  rw [h'.hitPoint_bar hS]
  show S.hitPoint γ + S.shift γ.piece e' +
    S.shift (S.next γ.piece e') (e'.2 + S.shift γ.piece e', e'.1 + S.shift γ.piece e') = _
  rw [hS.shift_glued _ _ h.mem']
  ring

/-- **Injectivity of crossing.** -/
lemma cross_inj (hS : S.IsTranslationSurface) {a b : State ι} {ea eb : ℂ × ℂ}
    (ha : ea ∈ S.sides a.piece) (hpa : S.hitPoint a ∈ openSegment ℝ ea.1 ea.2)
    (hb : eb ∈ S.sides b.piece) (hpb : S.hitPoint b ∈ openSegment ℝ eb.1 eb.2)
    (h : S.cross a ea = S.cross b eb) :
    a.piece = b.piece ∧ ea = eb ∧ S.hitPoint a = S.hitPoint b := by
  have h1 : S.next a.piece ea = S.next b.piece eb := congrArg State.piece h
  have h2 : S.hitPoint a + S.shift a.piece ea = S.hitPoint b + S.shift b.piece eb :=
    congrArg State.pos h
  have ga : S.glue a.piece ea ∈ S.sides (S.next a.piece ea) := hS.glued_mem _ _ ha
  have gb : S.glue b.piece eb ∈ S.sides (S.next b.piece eb) := hS.glued_mem _ _ hb
  rw [← h1] at gb
  have qa := mem_openSegment_glue (S := S) (i := a.piece) hpa
  have qb := mem_openSegment_glue (S := S) (i := b.piece) hpb
  rw [← h2] at qb
  have hg : S.glue a.piece ea = S.glue b.piece eb := side_unique hS.wellFormed ga gb qa qb
  have hpiece : a.piece = b.piece := by
    have e1 : S.next (S.next a.piece ea) (S.glue a.piece ea) = a.piece := hS.next_next _ _ ha
    have e2 : S.next (S.next b.piece eb) (S.glue b.piece eb) = b.piece := hS.next_next _ _ hb
    rw [← e1, ← e2, hg, h1]
  have hshift : S.shift a.piece ea = S.shift b.piece eb := by
    have e1 : S.shift (S.next a.piece ea) (S.glue a.piece ea) = -S.shift a.piece ea :=
      hS.shift_glued _ _ ha
    have e2 : S.shift (S.next b.piece eb) (S.glue b.piece eb) = -S.shift b.piece eb :=
      hS.shift_glued _ _ hb
    rw [hg, h1] at e1
    exact neg_injective (e1.symm.trans e2)
  refine ⟨hpiece, ?_, ?_⟩
  · have h3 := Prod.ext_iff.1 hg
    have h31 : ea.2 + S.shift a.piece ea = eb.2 + S.shift b.piece eb := h3.1
    have h32 : ea.1 + S.shift a.piece ea = eb.1 + S.shift b.piece eb := h3.2
    rw [hshift] at h31 h32
    exact Prod.ext (add_right_cancel h32) (add_right_cancel h31)
  · rw [hshift] at h2
    exact add_right_cancel h2

/-- Two states in the same piece with the same velocity and the same hit point, the second one
starting on the boundary: the first lies on the leg of the second. -/
lemma leg_compare {a b : State ι} (hpiece : a.piece = b.piece)
    (hvel : a.vel = b.vel) (hhit : S.hitPoint a = S.hitPoint b) (hTb : 0 < S.hitTime b)
    (hb : b.pos ∉ S.piece b.piece) :
    S.hitTime a ≤ S.hitTime b ∧ a = b.fwd (S.hitTime b - S.hitTime a) := by
  have key : a.pos = b.pos + (S.hitTime b - S.hitTime a) • b.vel := by
    have h := hhit
    rw [hitPoint_eq, hitPoint_eq, hvel] at h
    rw [sub_smul, eq_sub_of_add_eq h]
    abel
  refine ⟨?_, State.ext hpiece key hvel⟩
  by_contra hlt
  push Not at hlt
  apply hb
  have hm := mem_piece_of_lt_hitTime a (t := S.hitTime a - S.hitTime b) (by linarith)
    (by linarith)
  have : a.pos + (S.hitTime a - S.hitTime b) • a.vel = b.pos := by
    rw [key, hvel, add_assoc, ← add_smul]
    simp
  rwa [this, hpiece] at hm

/-! ### Sliding an entry along its side -/

open Classical in
/-- The side through which an entry state enters (a junk value otherwise). -/
noncomputable def entrySide (S : PolySystem ι) (γ : State ι) : ℂ × ℂ :=
  if h : ∃ e, S.IsEntry γ e then h.choose else (0, 0)

lemma IsEntry.entrySide_eq (hW : S.WellFormed) (h : S.IsEntry γ e) : S.entrySide γ = e := by
  unfold entrySide
  split
  · rename_i hex
    exact hex.choose_spec.unique hW h
  · rename_i hne
    exact absurd ⟨e, h⟩ hne

/-- Slide an entry state along its side by the transverse amount `η`. -/
noncomputable def slide (S : PolySystem ι) (γ : State ι) (η : ℝ) : State ι :=
  γ.disp (sideDisp γ.vel ((S.entrySide γ).2 - (S.entrySide γ).1) η)

lemma IsEntry.slide_eq (hW : S.WellFormed) (h : S.IsEntry γ e) (η : ℝ) :
    S.slide γ η = γ.disp (sideDisp γ.vel (e.2 - e.1) η) := by
  rw [slide, h.entrySide_eq hW]

@[simp] lemma slide_piece (γ : State ι) (η : ℝ) : (S.slide γ η).piece = γ.piece := rfl
@[simp] lemma slide_vel (γ : State ι) (η : ℝ) : (S.slide γ η).vel = γ.vel := rfl

@[simp] lemma slide_zero (γ : State ι) : S.slide γ 0 = γ := by
  rw [slide, sideDisp_zero, State.disp_zero]

lemma IsEntry.slide_slide (hW : S.WellFormed) (h : S.IsEntry γ e) {η : ℝ}
    (h' : S.IsEntry (S.slide γ η) e) (η' : ℝ) :
    S.slide (S.slide γ η) η' = S.slide γ (η + η') := by
  rw [h'.slide_eq hW, h.slide_eq hW, h.slide_eq hW, State.disp_disp, sideDisp_add]
  rfl

/-- **Stability of a leg.** Sliding the entry point a little keeps the leg between the same two
sides and slides the hit point by the same transverse amount. -/
lemma IsLeg.exists_slide (hS : S.IsTranslationSurface) (h : S.IsLeg γ e e') :
    ∃ ε > 0, ∀ η : ℝ, |η| < ε →
      S.IsLeg (S.slide γ η) e e' ∧
      S.hitPoint (S.slide γ η) = S.hitPoint γ + sideDisp γ.vel (e'.2 - e'.1) η := by
  have hW := hS.wellFormed
  have hv := h.entry.vel_ne_zero
  obtain ⟨ε₁, hε₁, hp⟩ := perturb_entry hW hS.leftOriented γ hv h.entry.mem h.entry.pos
    h.entry.im_pos h.mem' h.hit h.avoids
  have hdv : ((e.2 - e.1) / γ.vel).im ≠ 0 := im_div_symm_ne h.entry.im_pos.ne'
  have hd'v : ((e'.2 - e'.1) / γ.vel).im ≠ 0 := im_div_symm_ne (h.exit_im_neg hS).ne
  have hC : 0 ≤ ‖e.2 - e.1‖ / |((e.2 - e.1) / γ.vel).im| := by positivity
  refine ⟨ε₁ / (‖e.2 - e.1‖ / |((e.2 - e.1) / γ.vel).im| + 1), by positivity, fun η hη => ?_⟩
  rw [h.entry.slide_eq hW]
  have hnorm : ‖sideDisp γ.vel (e.2 - e.1) η‖ < ε₁ := by
    rw [norm_sideDisp]
    rw [lt_div_iff₀ (by positivity)] at hη
    nlinarith [abs_nonneg η]
  obtain ⟨h1, h2, h3, h4⟩ := hp _ (sideDisp_im_self _ _ _) hnorm
  refine ⟨⟨⟨h.entry.mem, h1, h.entry.im_pos⟩, h3, h.mem', h4⟩, ?_⟩
  rw [hitPoint_disp_of_hitTime γ _ h2]
  congr 1
  have hd' : e'.2 - e'.1 ≠ 0 := sub_ne_zero.2 (hW.side_ne _ e' h.mem').symm
  have e1 : ((sideDisp γ.vel (e.2 - e.1) η -
      ((sideDisp γ.vel (e.2 - e.1) η / (e'.2 - e'.1)).im / (γ.vel / (e'.2 - e'.1)).im) • γ.vel) /
        (e'.2 - e'.1)).im = 0 := by
    rw [sub_div, Complex.sub_im, im_smul_div, div_mul_cancel₀ _ (h.exit_im_neg hS).ne, sub_self]
  have e2 : ((sideDisp γ.vel (e.2 - e.1) η -
      ((sideDisp γ.vel (e.2 - e.1) η / (e'.2 - e'.1)).im / (γ.vel / (e'.2 - e'.1)).im) • γ.vel) /
        γ.vel).im = η := by
    rw [sub_div, Complex.sub_im, im_smul_div, div_self hv, Complex.one_im, mul_zero, sub_zero,
      sideDisp_im _ _ _ hdv]
  rw [eq_sideDisp hd' hd'v e1, e2]

/-- Sliding commutes with crossing. -/
lemma IsLeg.cross_slide (hS : S.IsTranslationSurface) (h : S.IsLeg γ e e') {η : ℝ}
    (hh : S.hitPoint (S.slide γ η) = S.hitPoint γ + sideDisp γ.vel (e'.2 - e'.1) η) :
    S.cross (S.slide γ η) e' = S.slide (S.cross γ e') η := by
  rw [(h.cross_entry hS).slide_eq hS.wellFormed, glue_sub, sideDisp_neg_dir]
  refine State.ext rfl ?_ rfl
  show S.hitPoint (S.slide γ η) + S.shift γ.piece e' =
    S.hitPoint γ + S.shift γ.piece e' + sideDisp γ.vel (e'.2 - e'.1) η
  rw [hh]
  ring

lemma cross_isEntry (hS : S.IsTranslationSurface) (hT : 0 < S.hitTime γ)
    (he' : e' ∈ S.sides γ.piece) (hit : S.hitPoint γ ∈ openSegment ℝ e'.1 e'.2) :
    S.IsEntry (S.cross γ e') (S.glue γ.piece e') := by
  refine ⟨hS.glued_mem _ _ he', mem_openSegment_glue hit, ?_⟩
  rw [glue_sub, div_neg, Complex.neg_im]
  have := im_div_neg_of_exit hS.wellFormed hS.leftOriented γ hT he' hit
  show 0 < -(γ.vel / (e'.2 - e'.1)).im
  linarith

/-! ### Cycles -/

/-- A cycle: an entry state whose trajectory returns to it after `n` crossings. -/
structure IsCycle (S : PolySystem ι) (β : State ι) (n : ℕ) : Prop where
  pos : 0 < n
  entry : ∃ e, S.IsEntry β e
  orbit : S.orbit β n = some β

/-- The states of the cycle through `β`. -/
def cyc (S : PolySystem ι) (β : State ι) : Set (State ι) := {γ | ∃ k, S.orbit β k = some γ}

lemma mem_cyc_self (S : PolySystem ι) (β : State ι) : β ∈ S.cyc β := ⟨0, rfl⟩

variable {β : State ι} {n : ℕ}

lemma IsCycle.orbit_add (hc : S.IsCycle β n) (k : ℕ) : S.orbit β (n + k) = S.orbit β k :=
  orbit_of_eq_some hc.orbit k

lemma IsCycle.orbit_mul (hc : S.IsCycle β n) (q : ℕ) : S.orbit β (n * q) = some β := by
  induction q with
  | zero => rfl
  | succ q ih => rw [Nat.mul_succ, add_comm, hc.orbit_add, ih]

lemma IsCycle.orbit_mul_add (hc : S.IsCycle β n) (q k : ℕ) :
    S.orbit β (n * q + k) = S.orbit β k :=
  orbit_of_eq_some (hc.orbit_mul q) k

lemma IsCycle.exists_orbit (hc : S.IsCycle β n) (k : ℕ) : ∃ γ, S.orbit β k = some γ := by
  have h := hc.orbit_mul k
  have hk : n * k = k + (n * k - k) := by
    have := Nat.le_mul_of_pos_left k hc.pos
    omega
  rw [hk, PolySystem.orbit_add] at h
  cases hγ : S.orbit β k with
  | none => rw [hγ] at h; simp at h
  | some γ => exact ⟨γ, rfl⟩

lemma IsCycle.exists_orbit_back (hc : S.IsCycle β n) {k : ℕ} (h : S.orbit β k = some γ) :
    ∃ j, S.orbit γ j = some β := by
  refine ⟨n * k - k, ?_⟩
  have hk : k + (n * k - k) = n * k := by
    have := Nat.le_mul_of_pos_left k hc.pos
    omega
  rw [← orbit_of_eq_some h, hk]
  exact hc.orbit_mul k

lemma IsCycle.isEntry_of_orbit (hS : S.IsTranslationSurface) (hc : S.IsCycle β n) :
    ∀ k γ, S.orbit β k = some γ → ∃ e, S.IsEntry γ e := by
  intro k
  induction k with
  | zero =>
    intro γ h
    obtain ⟨e, he⟩ := hc.entry
    have : β = γ := Option.some.inj h
    exact ⟨e, this ▸ he⟩
  | succ k ih =>
    intro γ h
    obtain ⟨γ₀, h₀, hs⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨e, he⟩ := ih γ₀ h₀
    obtain ⟨e', hl, rfl⟩ := he.exists_leg hS hs
    exact ⟨_, hl.cross_entry hS⟩

lemma IsCycle.isLeg_of_orbit (hS : S.IsTranslationSurface) (hc : S.IsCycle β n) {k : ℕ}
    (h : S.orbit β k = some γ) :
    ∃ e e', S.IsLeg γ e e' ∧ S.orbit β (k + 1) = some (S.cross γ e') := by
  obtain ⟨e, he⟩ := hc.isEntry_of_orbit hS k γ h
  obtain ⟨γ', hγ'⟩ := hc.exists_orbit (k + 1)
  have hs : S.step γ = some γ' := by
    have h2 : (S.orbit β k).bind S.step = some γ' := hγ'
    rwa [h] at h2
  obtain ⟨e', hl, rfl⟩ := he.exists_leg hS hs
  exact ⟨e, e', hl, hγ'⟩

lemma IsCycle.isLeg (hS : S.IsTranslationSurface) (hc : S.IsCycle β n) :
    ∃ e e', S.IsLeg β e e' ∧ S.orbit β 1 = some (S.cross β e') :=
  hc.isLeg_of_orbit hS (k := 0) rfl

lemma IsCycle.of_orbit (hS : S.IsTranslationSurface) (hc : S.IsCycle β n) {k : ℕ}
    (h : S.orbit β k = some γ) : S.IsCycle γ n :=
  ⟨hc.pos, hc.isEntry_of_orbit hS k γ h, by
    rw [← orbit_of_eq_some h, add_comm, hc.orbit_add, h]⟩

lemma IsCycle.vel_of_orbit (hS : S.IsTranslationSurface) (hc : S.IsCycle β n) :
    ∀ k γ, S.orbit β k = some γ → γ.vel = β.vel := by
  intro k
  induction k with
  | zero =>
    intro γ h
    have : β = γ := Option.some.inj h
    rw [this]
  | succ k ih =>
    intro γ h
    obtain ⟨γ₀, h₀⟩ := hc.exists_orbit k
    obtain ⟨e, e', -, h1⟩ := hc.isLeg_of_orbit hS h₀
    rw [h] at h1
    rw [Option.some.inj h1]
    exact ih γ₀ h₀

lemma IsCycle.cyc_finite (hc : S.IsCycle β n) : (S.cyc β).Finite := by
  refine ((Finset.range n).finite_toSet.image fun k => (S.orbit β k).getD β).subset ?_
  rintro γ ⟨k, hk⟩
  refine ⟨k % n, Finset.mem_coe.2 (Finset.mem_range.2 (Nat.mod_lt _ hc.pos)), ?_⟩
  have : S.orbit β (k % n) = some γ := by
    rw [← hc.orbit_mul_add (k / n), Nat.div_add_mod, hk]
  show (S.orbit β (k % n)).getD β = γ
  rw [this]; rfl

lemma IsCycle.cyc_eq (hc : S.IsCycle β n) (hγ : γ ∈ S.cyc β) : S.cyc γ = S.cyc β := by
  obtain ⟨k, hk⟩ := hγ
  ext x
  constructor
  · rintro ⟨j, hj⟩
    exact ⟨k + j, by rw [orbit_of_eq_some hk, hj]⟩
  · rintro ⟨i, hi⟩
    obtain ⟨j₀, hj₀⟩ := hc.exists_orbit_back hk
    exact ⟨j₀ + i, by rw [orbit_of_eq_some hj₀, hi]⟩

/-! ### Bands -/

/-- The cycle through `β` can be slid by the transverse amount `η`, every leg staying between the
same two sides. -/
def Band (S : PolySystem ι) (β : State ι) (η : ℝ) : Prop :=
  ∀ γ ∈ S.cyc β, ∀ e e', S.IsLeg γ e e' →
    S.IsLeg (S.slide γ η) e e' ∧
    S.hitPoint (S.slide γ η) = S.hitPoint γ + sideDisp γ.vel (e'.2 - e'.1) η

lemma band_zero (S : PolySystem ι) (β : State ι) : S.Band β 0 := fun γ _ e e' h =>
  ⟨by rwa [slide_zero], by rw [slide_zero, sideDisp_zero, add_zero]⟩

variable {η : ℝ}

lemma Band.step_slide (hS : S.IsTranslationSurface) (hc : S.IsCycle β n) (hB : S.Band β η)
    (hγ : γ ∈ S.cyc β) (hs : S.step γ = some γ') :
    S.step (S.slide γ η) = some (S.slide γ' η) := by
  obtain ⟨k, hk⟩ := hγ
  obtain ⟨e, he⟩ := hc.isEntry_of_orbit hS k γ hk
  obtain ⟨e', hl, rfl⟩ := he.exists_leg hS hs
  obtain ⟨hl', hh⟩ := hB γ ⟨k, hk⟩ e e' hl
  rw [hl'.step_eq hS, hl.cross_slide hS hh]

lemma Band.orbit_slide (hS : S.IsTranslationSurface) (hc : S.IsCycle β n) (hB : S.Band β η) :
    ∀ k γ, S.orbit β k = some γ → S.orbit (S.slide β η) k = some (S.slide γ η) := by
  intro k
  induction k with
  | zero =>
    intro γ h
    have : β = γ := Option.some.inj h
    rw [this]; rfl
  | succ k ih =>
    intro γ h
    obtain ⟨γ₀, h₀, hs⟩ := Option.bind_eq_some_iff.1 h
    show (S.orbit (S.slide β η) k).bind S.step = _
    rw [ih γ₀ h₀]
    exact hB.step_slide hS hc ⟨k, h₀⟩ hs

lemma Band.isCycle (hS : S.IsTranslationSurface) (hc : S.IsCycle β n) (hB : S.Band β η) :
    S.IsCycle (S.slide β η) n := by
  obtain ⟨e, e', hl, -⟩ := hc.isLeg hS
  exact ⟨hc.pos, ⟨e, (hB β (S.mem_cyc_self β) e e' hl).1.entry⟩, hB.orbit_slide hS hc n β hc.orbit⟩

lemma Band.cyc_slide (hS : S.IsTranslationSurface) (hc : S.IsCycle β n) (hB : S.Band β η) :
    S.cyc (S.slide β η) = (fun γ => S.slide γ η) '' S.cyc β := by
  ext x
  constructor
  · rintro ⟨k, hk⟩
    obtain ⟨γ, hγ⟩ := hc.exists_orbit k
    rw [hB.orbit_slide hS hc k γ hγ] at hk
    exact ⟨γ, ⟨k, hγ⟩, Option.some.inj hk⟩
  · rintro ⟨γ, ⟨k, hk⟩, rfl⟩
    exact ⟨k, hB.orbit_slide hS hc k γ hk⟩

lemma Band.add (hS : S.IsTranslationSurface) (hc : S.IsCycle β n) (hB : S.Band β η) {δ : ℝ}
    (hB' : S.Band (S.slide β η) δ) : S.Band β (η + δ) := by
  intro γ hγ e e' hl
  obtain ⟨hl₁, hh₁⟩ := hB γ hγ e e' hl
  have hmem : S.slide γ η ∈ S.cyc (S.slide β η) := by
    rw [hB.cyc_slide hS hc]; exact ⟨γ, hγ, rfl⟩
  obtain ⟨hl₂, hh₂⟩ := hB' _ hmem e e' hl₁
  rw [hl.entry.slide_slide hS.wellFormed hl₁.entry] at hl₂ hh₂
  refine ⟨hl₂, ?_⟩
  rw [hh₂, hh₁, sideDisp_add, add_assoc]
  rfl

lemma Band.sub (hS : S.IsTranslationSurface) (hc : S.IsCycle β n) (hB : S.Band β η) {δ : ℝ}
    (hB' : S.Band β (η + δ)) : S.Band (S.slide β η) δ := by
  intro γ₁ hγ₁ e₁ e₁' hl₁
  rw [hB.cyc_slide hS hc] at hγ₁
  obtain ⟨γ, ⟨k, hk⟩, rfl⟩ := hγ₁
  obtain ⟨e, e', hl, -⟩ := hc.isLeg_of_orbit hS hk
  obtain ⟨hla, hha⟩ := hB γ ⟨k, hk⟩ e e' hl
  obtain ⟨h1, h2⟩ := hl₁.unique hS.wellFormed hla
  rw [h1, h2]
  obtain ⟨hlb, hhb⟩ := hB' γ ⟨k, hk⟩ _ _ hl
  rw [hl.entry.slide_slide hS.wellFormed hla.entry]
  refine ⟨hlb, ?_⟩
  rw [hhb, hha, sideDisp_add, add_assoc]
  rfl

lemma exists_pos_forall_finite {α : Type*} {O : Set α} (hO : O.Finite) {P : α → ℝ → Prop}
    (h : ∀ a ∈ O, ∃ ε > 0, ∀ δ, |δ| < ε → P a δ) :
    ∃ ε > 0, ∀ a ∈ O, ∀ δ, |δ| < ε → P a δ := by
  classical
  rcases O.eq_empty_or_nonempty with rfl | hne
  · exact ⟨1, one_pos, fun a ha => by simp at ha⟩
  · choose! f hf using h
    obtain ⟨a₀, ha₀, hmin⟩ := Set.exists_min_image O f hO hne
    exact ⟨f a₀, (hf a₀ ha₀).1, fun a ha δ hδ => (hf a ha).2 δ (lt_of_lt_of_le hδ (hmin a ha))⟩

/-- Around a cycle there is a band. -/
lemma IsCycle.exists_band (hS : S.IsTranslationSurface) (hc : S.IsCycle β n) :
    ∃ ε > 0, ∀ δ, |δ| < ε → S.Band β δ := by
  have key : ∀ γ ∈ S.cyc β, ∃ ε > 0, ∀ δ, |δ| < ε → ∀ e e', S.IsLeg γ e e' →
      S.IsLeg (S.slide γ δ) e e' ∧
        S.hitPoint (S.slide γ δ) = S.hitPoint γ + sideDisp γ.vel (e'.2 - e'.1) δ := by
    rintro γ ⟨k, hk⟩
    obtain ⟨e₀, e₀', hl, -⟩ := hc.isLeg_of_orbit hS hk
    obtain ⟨ε, hε, h⟩ := hl.exists_slide hS
    refine ⟨ε, hε, fun δ hδ e e' hl' => ?_⟩
    obtain ⟨h1, h2⟩ := hl'.unique hS.wellFormed hl
    rw [h1, h2]
    exact h δ hδ
  obtain ⟨ε, hε, h⟩ := exists_pos_forall_finite hc.cyc_finite key
  exact ⟨ε, hε, fun δ hδ γ hγ e e' hl => h γ hγ δ hδ e e' hl⟩

lemma Band.exists_nhd (hS : S.IsTranslationSurface) (hc : S.IsCycle β n) (hB : S.Band β η) :
    ∃ ε > 0, ∀ δ, |δ| < ε → S.Band β (η + δ) := by
  obtain ⟨ε, hε, h⟩ := (hB.isCycle hS hc).exists_band hS
  exact ⟨ε, hε, fun δ hδ => hB.add hS hc (h δ hδ)⟩

/-! ### Families -/

/-- Two states are periodic and belong to the same periodic family. -/
def SameFam (S : PolySystem ι) (a b : State ι) : Prop :=
  ∃ (ha : a ∈ S.periodicStates) (hb : b ∈ S.periodicStates),
    Relation.EqvGen S.FamilyStep ⟨a, ha⟩ ⟨b, hb⟩

lemma SameFam.symm {a b : State ι} (h : S.SameFam a b) : S.SameFam b a :=
  let ⟨ha, hb, h⟩ := h
  ⟨hb, ha, Relation.EqvGen.symm _ _ h⟩

lemma SameFam.trans {a b c : State ι} (h : S.SameFam a b) (h' : S.SameFam b c) :
    S.SameFam a c :=
  let ⟨ha, _, h⟩ := h
  let ⟨_, hc, h'⟩ := h'
  ⟨ha, hc, Relation.EqvGen.trans _ _ _ h h'⟩

lemma sameFam_refl {a : State ι} (ha : a ∈ S.periodicStates) : S.SameFam a a :=
  ⟨ha, ha, Relation.EqvGen.refl _⟩

lemma sameFam_of_sameTrajectory {a b : State ι} (ha : a ∈ S.periodicStates)
    (hb : b ∈ S.periodicStates) (h : S.SameTrajectory a b) : S.SameFam a b :=
  ⟨ha, hb, Relation.EqvGen.rel _ _ (Or.inl h)⟩

lemma sameFam_of_transverse {a b : State ι} (ha : a ∈ S.periodicStates)
    (hb : b ∈ S.periodicStates) (h : S.Transverse a b) : S.SameFam a b :=
  ⟨ha, hb, Relation.EqvGen.rel _ _ (Or.inr (Or.inl h))⟩

lemma sameFam_of_reversal {a b : State ι} (ha : a ∈ S.periodicStates)
    (hb : b ∈ S.periodicStates) (h : Reversal a b) : S.SameFam a b :=
  ⟨ha, hb, Relation.EqvGen.rel _ _ (Or.inr (Or.inr h))⟩

lemma orbit_fwd (hW : S.WellFormed) (st : State ι) (hv : st.vel ≠ 0) {s : ℝ} (hs0 : 0 ≤ s)
    (hs : s < S.hitTime st) (hreg : S.RegularHit st) {k : ℕ} (hk : 1 ≤ k) :
    S.orbit (st.fwd s) k = S.orbit st k := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  rw [orbit_succ', orbit_succ', step_fwd hW st hv hs0 hs hreg]

/-- The interior states on the first leg of a cycle are periodic. -/
lemma IsCycle.fwd_mem (hS : S.IsTranslationSurface) (hc : S.IsCycle β n) (hu : ‖β.vel‖ = 1)
    {s : ℝ} (hs0 : 0 < s) (hs : s < S.hitTime β) : β.fwd s ∈ S.periodicStates := by
  obtain ⟨e, e', hl, h1⟩ := hc.isLeg hS
  have hv := hl.entry.vel_ne_zero
  have hf : ∀ {k : ℕ}, 1 ≤ k → S.orbit (β.fwd s) k = S.orbit β k := fun hk =>
    orbit_fwd hS.wellFormed β hv hs0.le hs hl.regularHit hk
  refine ⟨mem_piece_of_lt_hitTime β hs0 hs, fun hm => hl.avoids _ hm s ⟨hs0, hs.le⟩ rfl, hu, n,
    hc.pos, ?_, ?_⟩
  · rw [hf le_rfl, h1]; rfl
  · rw [hf (Nat.le_add_left 1 n), hf le_rfl, hc.orbit_add]

/-- The interior states on the legs of a cycle belong to one family. -/
lemma IsCycle.sameFam_fwd (hS : S.IsTranslationSurface) (hc : S.IsCycle β n) (hu : ‖β.vel‖ = 1)
    {k : ℕ} (hk : S.orbit β k = some γ) {s s' : ℝ} (hs0 : 0 < s) (hs : s < S.hitTime β)
    (hs0' : 0 < s') (hs' : s' < S.hitTime γ) : S.SameFam (β.fwd s) (γ.fwd s') := by
  have hcγ := hc.of_orbit hS hk
  have hvγ := hc.vel_of_orbit hS k γ hk
  obtain ⟨e, e', hl, -⟩ := hc.isLeg hS
  refine sameFam_of_sameTrajectory (hc.fwd_mem hS hu hs0 hs)
    (hcγ.fwd_mem hS (by rw [hvγ]; exact hu) hs0' hs') ?_
  refine ⟨n + k, by have := hc.pos; omega, γ, ?_, rfl, rfl, s', hs0', hs', rfl⟩
  rw [orbit_fwd hS.wellFormed β hl.entry.vel_ne_zero hs0.le hs hl.regularHit
    (by have := hc.pos; omega), hc.orbit_add, hk]

/-- Sliding a cycle a little stays in the same family. -/
lemma IsCycle.exists_sameFam_slide (hS : S.IsTranslationSurface) (hc : S.IsCycle β n)
    (hu : ‖β.vel‖ = 1) :
    ∃ ε > 0, ∀ δ, |δ| < ε → S.Band β δ ∧
      ∀ s s', 0 < s → s < S.hitTime β → 0 < s' → s' < S.hitTime (S.slide β δ) →
        S.SameFam (β.fwd s) ((S.slide β δ).fwd s') := by
  have hW := hS.wellFormed
  obtain ⟨ε₁, hε₁, hband⟩ := hc.exists_band hS
  obtain ⟨e, e', hl, -⟩ := hc.isLeg hS
  have hv := hl.entry.vel_ne_zero
  obtain ⟨ρ, hρ, hball⟩ := exists_ball_side hW hS.leftOriented hl.entry.mem hl.entry.pos
  obtain ⟨τ, hτ0, -, hτρ⟩ := exists_small_time one_pos (half_pos hρ) β.vel
  have hC : 0 ≤ ‖e.2 - e.1‖ / |((e.2 - e.1) / β.vel).im| := by positivity
  refine ⟨min ε₁ (ρ / 2 / (‖e.2 - e.1‖ / |((e.2 - e.1) / β.vel).im| + 1)),
    lt_min hε₁ (by positivity), fun δ hδ => ?_⟩
  have hδ1 : |δ| < ε₁ := lt_of_lt_of_le hδ (min_le_left _ _)
  have hδ2 : |δ| < ρ / 2 / (‖e.2 - e.1‖ / |((e.2 - e.1) / β.vel).im| + 1) :=
    lt_of_lt_of_le hδ (min_le_right _ _)
  have hsub : ∀ θ : ℝ, 0 ≤ θ → θ ≤ 1 →
      |θ * δ| < ε₁ ∧ ‖sideDisp β.vel (e.2 - e.1) (θ * δ)‖ < ρ / 2 := by
    intro θ h0 h1
    have habs : |θ * δ| ≤ |δ| := by
      rw [abs_mul, abs_of_nonneg h0]; exact mul_le_of_le_one_left (abs_nonneg _) h1
    refine ⟨lt_of_le_of_lt habs hδ1, ?_⟩
    rw [norm_sideDisp]
    rw [lt_div_iff₀ (by positivity)] at hδ2
    nlinarith [abs_nonneg (θ * δ)]
  have hcol : ∀ θ : ℝ, 0 ≤ θ → θ ≤ 1 → ∀ t, 0 < t → t ≤ τ →
      β.pos + sideDisp β.vel (e.2 - e.1) (θ * δ) + t • β.vel ∈ S.piece β.piece := by
    intro θ h0 h1 t ht0 ht
    rw [add_assoc]
    refine ((hball _ ?_).1 ?_).1
    · have h1' : ‖t • β.vel‖ ≤ ‖τ • β.vel‖ := by
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos ht0,
          abs_of_pos hτ0]
        gcongr
      have := norm_add_le (sideDisp β.vel (e.2 - e.1) (θ * δ)) (t • β.vel)
      linarith [(hsub θ h0 h1).2]
    · rw [add_div, Complex.add_im, sideDisp_im_self, zero_add, im_smul_div]
      exact mul_pos ht0 hl.entry.im_pos
  have hcyc : ∀ θ : ℝ, 0 ≤ θ → θ ≤ 1 →
      S.IsCycle (S.slide β (θ * δ)) n ∧ τ ≤ S.hitTime (S.slide β (θ * δ)) := by
    intro θ h0 h1
    have hB := hband _ (hsub θ h0 h1).1
    refine ⟨hB.isCycle hS hc, le_hitTime hW (S.slide β (θ * δ)) hv fun t ht0 ht => ?_⟩
    rw [hl.entry.slide_eq hW]
    exact hcol θ h0 h1 t ht0 ht
  have hmem : ∀ θ : ℝ, 0 ≤ θ → θ ≤ 1 →
      (S.slide β (θ * δ)).fwd (τ / 2) ∈ S.periodicStates := fun θ h0 h1 =>
    (hcyc θ h0 h1).1.fwd_mem hS hu (half_pos hτ0) (by linarith [(hcyc θ h0 h1).2])
  have h0' := hmem 0 le_rfl zero_le_one
  have h1' := hmem 1 zero_le_one le_rfl
  rw [zero_mul, slide_zero] at h0'
  rw [one_mul] at h1'
  have hB := hband δ hδ1
  refine ⟨hB, fun s s' hs0 hs hs0' hs' => ?_⟩
  have hc1 := hB.isCycle hS hc
  have hT1 : τ ≤ S.hitTime (S.slide β δ) := by
    have := (hcyc 1 zero_le_one le_rfl).2
    rwa [one_mul] at this
  have hT0 : τ ≤ S.hitTime β := by
    have := (hcyc 0 le_rfl zero_le_one).2
    rwa [zero_mul, slide_zero] at this
  have hseg : ∀ y ∈ segment ℝ (β.fwd (τ / 2)).pos ((S.slide β δ).fwd (τ / 2)).pos,
      ∃ θ : ℝ, 0 ≤ θ ∧ θ ≤ 1 ∧
        (⟨β.piece, y, β.vel⟩ : State ι) = (S.slide β (θ * δ)).fwd (τ / 2) := by
    intro y hy
    rw [segment_eq_image'] at hy
    obtain ⟨θ, ⟨hθ0, hθ1⟩, rfl⟩ := hy
    refine ⟨θ, hθ0, hθ1, State.ext rfl ?_ rfl⟩
    rw [hl.entry.slide_eq hW, hl.entry.slide_eq hW, sideDisp_mul]
    simp only [State.fwd_pos, State.disp_pos, State.disp_vel]
    rw [show β.pos + sideDisp β.vel (e.2 - e.1) δ + (τ / 2) • β.vel - (β.pos + (τ / 2) • β.vel) =
      sideDisp β.vel (e.2 - e.1) δ by abel]
    abel
  refine (hc.sameFam_fwd hS hu (k := 0) rfl hs0 hs (half_pos hτ0) (by linarith)).trans
    (SameFam.trans (sameFam_of_transverse h0' h1' ⟨rfl, rfl, ?_, ?_⟩)
      (hc1.sameFam_fwd hS hu (k := 0) rfl (half_pos hτ0) (by linarith) hs0' hs'))
  · intro y hy
    obtain ⟨θ, hθ0, hθ1, hθ⟩ := hseg y hy
    have := (hmem θ hθ0 hθ1).1
    rw [← hθ] at this
    exact this
  · intro y hy
    obtain ⟨θ, hθ0, hθ1, hθ⟩ := hseg y hy
    have := hmem θ hθ0 hθ1
    rw [← hθ] at this
    exact this

/-- **The band of a cycle lies in one periodic family.** -/
lemma IsCycle.sameFam_slide (hS : S.IsTranslationSurface) (hc : S.IsCycle β n)
    (hu : ‖β.vel‖ = 1) (hη : ∀ η' ∈ uIcc 0 η, S.Band β η') {s s' : ℝ} (hs0 : 0 < s)
    (hs : s < S.hitTime β) (hs0' : 0 < s') (hs' : s' < S.hitTime (S.slide β η)) :
    S.SameFam (β.fwd s) ((S.slide β η).fwd s') := by
  have hW := hS.wellFormed
  obtain ⟨e, e', hl, -⟩ := hc.isLeg hS
  have hpos : ∀ x ∈ uIcc 0 η, 0 < S.hitTime (S.slide β x) := fun x hx =>
    let ⟨_, he⟩ := ((hη x hx).isCycle hS hc).entry
    he.hitTime_pos hS
  have key := isPreconnected_uIcc.induction₂'
    (fun x y : ℝ => ∀ s s', 0 < s → s < S.hitTime (S.slide β x) → 0 < s' →
      s' < S.hitTime (S.slide β y) → S.SameFam ((S.slide β x).fwd s) ((S.slide β y).fwd s'))
    (s := uIcc 0 η) ?_ ?_ (x := 0) (y := η) left_mem_uIcc right_mem_uIcc
  · have h0 := key s s'
    rw [slide_zero] at h0
    exact h0 hs0 hs hs0' hs'
  · intro x hx
    have hBx := hη x hx
    have hcx := hBx.isCycle hS hc
    obtain ⟨ε, hε, h⟩ := hcx.exists_sameFam_slide hS hu
    have hex : S.IsEntry (S.slide β x) e := (hBx β (S.mem_cyc_self β) e e' hl).1.entry
    refine eventually_nhdsWithin_of_eventually_nhds
      (Metric.eventually_nhds_iff.2 ⟨ε, hε, fun y hy => ?_⟩)
    rw [Real.dist_eq] at hy
    have hslide : S.slide (S.slide β x) (y - x) = S.slide β y := by
      rw [hl.entry.slide_slide hW hex]; congr 1; ring
    have key := (h (y - x) hy).2
    rw [hslide] at key
    exact ⟨fun s s' a b c d => key s s' a b c d, fun s s' a b c d => (key s' s c d a b).symm⟩
  · intro x y z _ hy _ hxy hyz s s' a b c d
    have := hpos y hy
    exact (hxy s (S.hitTime (S.slide β y) / 2) a b (half_pos this) (by linarith)).trans
      (hyz _ s' (half_pos this) (by linarith) c d)

/-- **Every periodic state lies on the first leg of a cycle.** -/
theorem exists_cycle_of_periodic (hS : S.IsTranslationSurface) {B : State ι}
    (hB : B ∈ S.periodicStates) :
    ∃ β n, S.IsCycle β n ∧ β.vel = B.vel ∧ ∃ s, 0 < s ∧ s < S.hitTime β ∧ B = β.fwd s := by
  have hW := hS.wellFormed
  obtain ⟨hmem, hnm, hu, m, hm, hsome, hper⟩ := hB
  have hv : B.vel ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hu
    exact zero_ne_one hu
  have hT := hitTime_pos_of_mem hW B hv hmem
  obtain ⟨B₁, hB₁⟩ := Option.isSome_iff_exists.1 hsome
  have hstep : S.step B = some B₁ := hB₁
  obtain ⟨hav, eB, heB, hpB⟩ := regularHit_of_step_eq_some hstep
  have hB₁' : B₁ = S.cross B eB := by
    rw [PolySystem.step_eq hW B hav heB hpB, hS.lin_eq _ _ heB] at hstep
    exact (Option.some.inj hstep).symm
  have hentry : S.IsEntry B₁ (S.glue B.piece eB) := by
    rw [hB₁']; exact cross_isEntry hS hT heB hpB
  have hc₁ : S.IsCycle B₁ m := by
    refine ⟨hm, ⟨_, hentry⟩, ?_⟩
    rw [← orbit_of_eq_some hB₁ m, add_comm, hper, hB₁]
  obtain ⟨β, hβ⟩ := hc₁.exists_orbit (m - 1)
  obtain ⟨e, e', hl, hnext⟩ := hc₁.isLeg_of_orbit hS hβ
  have hm1 : m - 1 + 1 = m := by omega
  rw [hm1, hc₁.orbit] at hnext
  have hcross : S.cross B eB = S.cross β e' := by
    rw [← hB₁']; exact Option.some.inj hnext
  obtain ⟨hpiece, -, hhit⟩ := cross_inj hS heB hpB hl.mem' hl.hit hcross
  have hvel : B.vel = β.vel := by
    have h1 : β.vel = B₁.vel := hc₁.vel_of_orbit hS _ _ hβ
    rw [h1, hB₁']; rfl
  obtain ⟨hle, heq⟩ := leg_compare hpiece hvel hhit (hl.entry.hitTime_pos hS)
    (hl.entry.not_mem hW)
  have hlt : S.hitTime B < S.hitTime β := by
    rcases hle.lt_or_eq with h | h
    · exact h
    · exfalso
      rw [h, sub_self] at heq
      apply hl.entry.not_mem hW
      have : B.pos = β.pos := by rw [heq]; simp
      rw [← this, ← hpiece]
      exact hmem
  exact ⟨β, m, hc₁.of_orbit hS hβ, hvel.symm, S.hitTime β - S.hitTime B, by linarith,
    by linarith, heq⟩

/-! ### Finiteness in a given direction -/

/-- The obstacle points of a piece: its marked points and the endpoints of its sides. -/
def obstacles (S : PolySystem ι) (i : ι) : Set ℂ :=
  ↑(S.marked i) ∪ Prod.fst '' (↑(S.sides i) : Set (ℂ × ℂ)) ∪
    Prod.snd '' (↑(S.sides i) : Set (ℂ × ℂ))

lemma finite_obstacles (S : PolySystem ι) (i : ι) : (S.obstacles i).Finite :=
  ((S.marked i).finite_toSet.union ((S.sides i).finite_toSet.image _)).union
    ((S.sides i).finite_toSet.image _)

/-- The point of the line of the side `e` from which the ray of direction `v` reaches `z`. -/
noncomputable def footPoint (v : ℂ) (e : ℂ × ℂ) (z : ℂ) : ℂ :=
  z - (((z - e.1) / (e.2 - e.1)).im / (v / (e.2 - e.1)).im) • v

lemma eq_footPoint {v : ℂ} {e : ℂ × ℂ} {p z : ℂ} {t : ℝ} (ha : (v / (e.2 - e.1)).im ≠ 0)
    (hp : p ∈ segment ℝ e.1 e.2) (hz : p + t • v = z) : p = footPoint v e z := by
  rw [segment_eq_image'] at hp
  obtain ⟨θ, -, rfl⟩ := hp
  have h1 : ((z - e.1) / (e.2 - e.1)).im = t * (v / (e.2 - e.1)).im := by
    rw [← hz, show e.1 + θ • (e.2 - e.1) + t • v - e.1 = θ • (e.2 - e.1) + t • v by abel,
      add_div, Complex.add_im, im_smul_div, im_smul_div]
    by_cases hd : e.2 - e.1 = 0
    · simp [hd]
    · rw [div_self hd]; simp
  rw [footPoint, h1, mul_div_cancel_right₀ _ ha, ← hz]
  abel

lemma isClosed_segment' (x y : ℂ) : IsClosed (segment ℝ x y) := by
  rw [segment_eq_image']
  exact (isCompact_Icc.image (by fun_prop)).isClosed

/-- The entry state, in the piece `D.1` on the side `D.2.1`, at transverse distance `δ` to the
left of the ray of direction `v` that reaches the obstacle `D.2.2`. -/
noncomputable def touchState (v : ℂ) (D : ι × (ℂ × ℂ) × ℂ) (δ : ℝ) : State ι :=
  ⟨D.1, footPoint v D.2.1 D.2.2 - sideDisp v (D.2.1.2 - D.2.1.1) δ, v⟩

/-- The family of `a` contains the trajectories passing just to the left of the obstacle. -/
def Touches (S : PolySystem ι) (v : ℂ) (a : State ι) (D : ι × (ℂ × ℂ) × ℂ) : Prop :=
  ∃ ε > 0, ∀ δ, 0 < δ → δ < ε → 0 < S.hitTime (touchState v D δ) ∧
    ∀ s, 0 < s → s < S.hitTime (touchState v D δ) → S.SameFam a ((touchState v D δ).fwd s)

lemma sameFam_of_touches {v : ℂ} {a a' : State ι} {D : ι × (ℂ × ℂ) × ℂ}
    (h : S.Touches v a D) (h' : S.Touches v a' D) : S.SameFam a a' := by
  obtain ⟨ε, hε, h⟩ := h
  obtain ⟨ε', hε', h'⟩ := h'
  have hm : 0 < min ε ε' := lt_min hε hε'
  obtain ⟨hT, h1⟩ := h _ (half_pos hm) (by linarith [min_le_left ε ε'])
  obtain ⟨-, h2⟩ := h' _ (half_pos hm) (by linarith [min_le_right ε ε'])
  exact (h1 _ (half_pos hT) (by linarith)).trans (h2 _ (half_pos hT) (by linarith)).symm

/-- The band of a periodic state ends, on the right, at an obstacle. -/
lemma exists_touches (hS : S.IsTranslationSurface) {A : State ι} (hA : A ∈ S.periodicStates) :
    ∃ D : ι × (ℂ × ℂ) × ℂ, D.2.1 ∈ S.sides D.1 ∧ D.2.2 ∈ S.obstacles D.1 ∧
      S.Touches A.vel A D := by
  have hW := hS.wellFormed
  obtain ⟨β, n, hc, hvel, s₁, hs₁0, hs₁, rfl⟩ := exists_cycle_of_periodic hS hA
  have hu : ‖β.vel‖ = 1 := hA.2.2.1
  obtain ⟨e₀, e₀', hl₀, -⟩ := hc.isLeg hS
  have h0A : (0 : ℝ) ∈ {η : ℝ | 0 ≤ η ∧ ∀ η' ∈ Icc 0 η, S.Band β η'} :=
    ⟨le_rfl, fun η' hη' => by
      rw [show η' = 0 from le_antisymm hη'.2 hη'.1]; exact S.band_zero β⟩
  have hbdd : BddAbove {η : ℝ | 0 ≤ η ∧ ∀ η' ∈ Icc 0 η, S.Band β η'} := by
    refine ⟨|((e₀.2 - e₀.1) / β.vel).im|, fun η hη => ?_⟩
    have hB := hη.2 η ⟨hη.1, le_rfl⟩
    have hp' := (hB β (S.mem_cyc_self β) e₀ e₀' hl₀).1.entry.pos
    rw [hl₀.entry.slide_eq hW] at hp'
    have hp := hl₀.entry.pos
    rw [openSegment_eq_image'] at hp hp'
    obtain ⟨θ, hθ, hθe⟩ := hp
    obtain ⟨θ', hθ', hθe'⟩ := hp'
    have hx : ((e₀.2 - e₀.1) / β.vel).im ≠ 0 := im_div_symm_ne hl₀.entry.im_pos.ne'
    have h1 : sideDisp β.vel (e₀.2 - e₀.1) η = (θ' - θ) • (e₀.2 - e₀.1) := by
      have h3 : e₀.1 + θ' • (e₀.2 - e₀.1) = β.pos + sideDisp β.vel (e₀.2 - e₀.1) η := hθe'
      have h4 : e₀.1 + θ • (e₀.2 - e₀.1) = β.pos := hθe
      rw [← h4, add_assoc] at h3
      rw [sub_smul, add_left_cancel h3, add_sub_cancel_left]
    have h2 : η = (θ' - θ) * ((e₀.2 - e₀.1) / β.vel).im := by
      have h4 : (sideDisp β.vel (e₀.2 - e₀.1) η / β.vel).im =
          (((θ' - θ) • (e₀.2 - e₀.1)) / β.vel).im := by rw [h1]
      rwa [sideDisp_im _ _ _ hx, im_smul_div] at h4
    have h5 : |θ' - θ| ≤ 1 := by
      rw [abs_le]; constructor <;> linarith [hθ.1, hθ.2, hθ'.1, hθ'.2]
    calc η = (θ' - θ) * ((e₀.2 - e₀.1) / β.vel).im := h2
      _ ≤ |(θ' - θ) * ((e₀.2 - e₀.1) / β.vel).im| := le_abs_self _
      _ = |θ' - θ| * |((e₀.2 - e₀.1) / β.vel).im| := abs_mul _ _
      _ ≤ |((e₀.2 - e₀.1) / β.vel).im| := mul_le_of_le_one_left (abs_nonneg _) h5
  obtain ⟨b, hbdef⟩ : ∃ b, b = sSup {η : ℝ | 0 ≤ η ∧ ∀ η' ∈ Icc 0 η, S.Band β η'} := ⟨_, rfl⟩
  have hb0 : 0 ≤ b := hbdef ▸ le_csSup hbdd h0A
  have hlt : ∀ η, 0 ≤ η → η < b → S.Band β η ∧ ∀ η' ∈ Icc 0 η, S.Band β η' := by
    intro η h0 hη
    rw [hbdef] at hη
    obtain ⟨a, ha, hηa⟩ := exists_lt_of_lt_csSup ⟨0, h0A⟩ hη
    exact ⟨ha.2 η ⟨h0, hηa.le⟩, fun η' hη' => ha.2 η' ⟨hη'.1, hη'.2.trans hηa.le⟩⟩
  have hnotb : ¬ S.Band β b := by
    intro hB
    obtain ⟨ε, hε, h⟩ := hB.exists_nhd hS hc
    have hmem : b + ε / 2 ∈ {η : ℝ | 0 ≤ η ∧ ∀ η' ∈ Icc 0 η, S.Band β η'} := by
      refine ⟨by linarith, fun η' hη' => ?_⟩
      rcases lt_or_ge η' b with h1 | h1
      · exact (hlt η' hη'.1 h1).1
      · have := h (η' - b) (by rw [abs_lt]; constructor <;> linarith [hη'.2])
        rwa [add_sub_cancel] at this
    have := le_csSup hbdd hmem
    rw [← hbdef] at this
    linarith
  have hbpos : 0 < b := by
    rcases hb0.lt_or_eq with h | h
    · exact h
    · exact absurd (h ▸ S.band_zero β) hnotb
  obtain ⟨γ, hγ, e, e', hl, hfail⟩ : ∃ γ ∈ S.cyc β, ∃ e e', S.IsLeg γ e e' ∧
      ¬ (S.IsLeg (S.slide γ b) e e' ∧
        S.hitPoint (S.slide γ b) = S.hitPoint γ + sideDisp γ.vel (e'.2 - e'.1) b) := by
    by_contra hcon
    exact hnotb fun γ hγ e e' hl => not_not.1 fun h => hcon ⟨γ, hγ, e, e', hl, h⟩
  obtain ⟨k, hk⟩ := hγ
  have hγv : γ.vel = β.vel := hc.vel_of_orbit hS k γ hk
  have hgood : ∀ η, 0 ≤ η → η < b → S.IsLeg (S.slide γ η) e e' ∧
      S.hitPoint (S.slide γ η) = S.hitPoint γ + sideDisp γ.vel (e'.2 - e'.1) η :=
    fun η h0 h1 => (hlt η h0 h1).1 γ ⟨k, hk⟩ e e' hl
  have hpb : γ.pos + sideDisp γ.vel (e.2 - e.1) b ∈ segment ℝ e.1 e.2 := by
    have hcont : Continuous fun η : ℝ => γ.pos + sideDisp γ.vel (e.2 - e.1) η := by
      unfold sideDisp; fun_prop
    have hcl : b ∈ closure (Ico 0 b) := by
      rw [closure_Ico hbpos.ne]; exact ⟨hb0, le_rfl⟩
    have himg : (fun η : ℝ => γ.pos + sideDisp γ.vel (e.2 - e.1) η) '' Ico 0 b ⊆
        segment ℝ e.1 e.2 := by
      rintro _ ⟨η, hη, rfl⟩
      have := (hgood η hη.1 hη.2).1.entry.pos
      rw [hl.entry.slide_eq hW] at this
      exact openSegment_subset_segment ℝ _ _ this
    exact closure_minimal himg (isClosed_segment' _ _)
      (image_closure_subset_closure_image hcont ⟨b, hcl, rfl⟩)
  have hfinal : ∀ z ∈ S.obstacles γ.piece, ∀ t : ℝ,
      γ.pos + sideDisp γ.vel (e.2 - e.1) b + t • γ.vel = z →
      ∃ D : ι × (ℂ × ℂ) × ℂ, D.2.1 ∈ S.sides D.1 ∧ D.2.2 ∈ S.obstacles D.1 ∧
        S.Touches (β.fwd s₁).vel (β.fwd s₁) D := by
    intro z hz t ht
    refine ⟨(γ.piece, e, z), hl.entry.mem, hz, b, hbpos, fun δ hδ0 hδb => ?_⟩
    have hfoot := eq_footPoint (v := γ.vel) hl.entry.im_pos.ne' hpb ht
    have hts : touchState (β.fwd s₁).vel (γ.piece, e, z) δ = S.slide γ (b - δ) := by
      rw [hl.entry.slide_eq hW, sideDisp_sub]
      refine State.ext rfl ?_ hγv.symm
      show footPoint β.vel e z - sideDisp β.vel (e.2 - e.1) δ =
        γ.pos + (sideDisp γ.vel (e.2 - e.1) b - sideDisp γ.vel (e.2 - e.1) δ)
      rw [← hγv, ← hfoot]
      abel
    rw [hts]
    have hBη := hlt (b - δ) (by linarith) (by linarith)
    have hcη := hBη.1.isCycle hS hc
    have horb := hBη.1.orbit_slide hS hc k γ hk
    obtain ⟨eη, heη⟩ := (hcη.of_orbit hS horb).entry
    have hTγ := heη.hitTime_pos hS
    obtain ⟨e₁, he₁⟩ := hcη.entry
    have hTβ := he₁.hitTime_pos hS
    refine ⟨hTγ, fun s hs0 hs => ?_⟩
    refine (hc.sameFam_slide hS hu (fun η' hη' => ?_) hs₁0 hs₁ (half_pos hTβ)
      (by linarith)).trans (hcη.sameFam_fwd hS hu horb (half_pos hTβ) (by linarith) hs0 hs)
    rw [uIcc_of_le (by linarith)] at hη'
    exact hBη.2 η' hη'
  have hsplit := hpb
  rw [← insert_endpoints_openSegment] at hsplit
  rcases hsplit with h1 | h1 | h1
  · exact hfinal _ (Or.inl (Or.inr ⟨e, hl.entry.mem, h1.symm⟩)) 0 (by rw [zero_smul, add_zero])
  · exact hfinal _ (Or.inr ⟨e, hl.entry.mem, h1.symm⟩) 0 (by rw [zero_smul, add_zero])
  · have hent : S.IsEntry (S.slide γ b) e := by
      refine ⟨hl.entry.mem, ?_, hl.entry.im_pos⟩
      rw [hl.entry.slide_eq hW]
      exact h1
    have hnreg : ¬ S.RegularHit (S.slide γ b) := by
      rintro ⟨hav, e'', he'', hp''⟩
      have hl'' : S.IsLeg (S.slide γ b) e e'' := ⟨hent, hav, he'', hp''⟩
      obtain ⟨ε₂, hε₂, h2⟩ := hl''.exists_slide hS
      have hm : 0 < min ε₂ b := lt_min hε₂ hbpos
      obtain ⟨hla, hha⟩ := h2 (-(min ε₂ b / 2))
        (by rw [abs_neg, abs_of_pos (half_pos hm)]; linarith [min_le_left ε₂ b])
      rw [hl.entry.slide_slide hW hent] at hla hha
      obtain ⟨hlb, hhb⟩ := hgood (b + -(min ε₂ b / 2)) (by linarith [min_le_right ε₂ b])
        (by linarith)
      have he : e'' = e' := (hla.unique hW hlb).2
      rw [he] at hl'' hha
      apply hfail
      refine ⟨hl'', ?_⟩
      have h3 := hha.symm.trans hhb
      rw [sideDisp_add, ← add_assoc] at h3
      exact add_right_cancel h3
    have hT := hent.hitTime_pos hS
    by_cases hav : S.AvoidsMarked (S.slide γ b)
    · have hfr := hitPoint_mem_frontier hW (S.slide γ b) hent.vel_ne_zero hT
      rw [hW.frontier_eq] at hfr
      obtain ⟨e₂, he₂, hp₂⟩ := Set.mem_iUnion₂.1 hfr
      rw [← insert_endpoints_openSegment] at hp₂
      have hz : S.hitPoint (S.slide γ b) ∈ S.obstacles γ.piece := by
        rcases hp₂ with h | h | h
        · exact Or.inl (Or.inr ⟨e₂, he₂, h.symm⟩)
        · exact Or.inr ⟨e₂, he₂, h.symm⟩
        · exact absurd ⟨hav, e₂, he₂, h⟩ hnreg
      refine hfinal _ hz (S.hitTime (S.slide γ b)) ?_
      rw [hitPoint_eq, hl.entry.slide_eq hW]
      rfl
    · unfold AvoidsMarked at hav
      push Not at hav
      obtain ⟨m, hm, s, hs, hsm⟩ := hav
      refine hfinal m (Or.inl (Or.inl (Finset.mem_coe.2 hm))) s ?_
      rw [← hsm, hl.entry.slide_eq hW]
      rfl

/-- **Finiteness in a given direction.** On a translation surface with finitely many pieces,
only finitely many periodic families contain a trajectory of a given velocity. -/
theorem finite_families_of_direction [Finite ι] (hS : S.IsTranslationSurface) (v : ℂ) :
    {F : S.Family | ∃ A : S.periodicStates,
      (Quotient.mk S.familySetoid A : S.Family) = F ∧ A.1.vel = v}.Finite := by
  have h𝔇 : {D : ι × (ℂ × ℂ) × ℂ | D.2.1 ∈ S.sides D.1 ∧ D.2.2 ∈ S.obstacles D.1}.Finite := by
    have hsub : {D : ι × (ℂ × ℂ) × ℂ | D.2.1 ∈ S.sides D.1 ∧ D.2.2 ∈ S.obstacles D.1} ⊆
        ⋃ i : ι, (fun p : (ℂ × ℂ) × ℂ => (i, p)) ''
          ((↑(S.sides i) : Set (ℂ × ℂ)) ×ˢ S.obstacles i) := by
      rintro ⟨i, e, z⟩ ⟨h1, h2⟩
      exact Set.mem_iUnion.2 ⟨i, (e, z), ⟨h1, h2⟩, rfl⟩
    exact (Set.finite_iUnion fun i =>
      (((S.sides i).finite_toSet.prod (S.finite_obstacles i)).image _)).subset hsub
  have hsub : {F : S.Family | ∃ A : S.periodicStates,
      (Quotient.mk S.familySetoid A : S.Family) = F ∧ A.1.vel = v} ⊆
      ⋃ D ∈ {D : ι × (ℂ × ℂ) × ℂ | D.2.1 ∈ S.sides D.1 ∧ D.2.2 ∈ S.obstacles D.1},
        {F : S.Family | ∃ A : S.periodicStates,
          (Quotient.mk S.familySetoid A : S.Family) = F ∧ S.Touches v A.1 D} := by
    rintro F ⟨A, rfl, hv⟩
    obtain ⟨D, h1, h2, h3⟩ := exists_touches hS A.2
    rw [hv] at h3
    exact Set.mem_iUnion₂.2 ⟨D, ⟨h1, h2⟩, A, rfl, h3⟩
  refine (h𝔇.biUnion fun D _ => Set.Subsingleton.finite ?_).subset hsub
  rintro F ⟨A, rfl, hA⟩ F' ⟨A', rfl, hA'⟩
  obtain ⟨ha, hb, h⟩ := sameFam_of_touches hA hA'
  exact Quotient.sound h

/-! ### The family of a cycle is its band -/

/-- Two boundary states whose legs share an interior point are equal. -/
lemma fwd_inj_of_boundary {x y : State ι} (hx : x.pos ∉ S.piece x.piece)
    (hy : y.pos ∉ S.piece y.piece) {s s' : ℝ} (hs0 : 0 < s) (hs : s < S.hitTime x)
    (hs0' : 0 < s') (hs' : s' < S.hitTime y) (h : x.fwd s = y.fwd s') : x = y := by
  have hpiece : x.piece = y.piece := by
    have := congrArg State.piece h
    exact this
  have hvel : x.vel = y.vel := by
    have := congrArg State.vel h
    exact this
  have hpos : x.pos + s • x.vel = y.pos + s' • y.vel := by
    have := congrArg State.pos h
    exact this
  rw [hvel] at hpos
  have hss : s = s' := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · apply hx
      have hm := mem_piece_of_lt_hitTime y (t := s' - s) (by linarith) (by linarith)
      have : y.pos + (s' - s) • y.vel = x.pos := by
        rw [sub_smul, eq_sub_of_add_eq hpos]; abel
      rwa [this, ← hpiece] at hm
    · apply hy
      have hm := mem_piece_of_lt_hitTime x (t := s - s') (by linarith) (by linarith)
      have : x.pos + (s - s') • x.vel = y.pos := by
        rw [hvel, sub_smul, eq_sub_of_add_eq hpos.symm]; abel
      rwa [this, hpiece] at hm
  rw [hss] at hpos
  exact State.ext hpiece (add_right_cancel hpos) hvel

/-- `B` lies on a leg of the cycle through `δ`. -/
def OnCycle (S : PolySystem ι) (δ B : State ι) : Prop :=
  ∃ γ ∈ S.cyc δ, ∃ s, 0 < s ∧ s < S.hitTime γ ∧ B = γ.fwd s

lemma OnCycle.of_sameTrajectory (hS : S.IsTranslationSurface) {δ a b : State ι}
    (hc : S.IsCycle δ n) (h : S.OnCycle δ a) (ht : S.SameTrajectory a b) : S.OnCycle δ b := by
  obtain ⟨γ, ⟨k, hk⟩, s, hs0, hs, rfl⟩ := h
  obtain ⟨k', hk', b₀, hb₀, hp, hv, s', hs0', hs', hpos⟩ := ht
  obtain ⟨e, e', hl, -⟩ := hc.isLeg_of_orbit hS hk
  rw [orbit_fwd hS.wellFormed γ hl.entry.vel_ne_zero hs0.le hs hl.regularHit hk'] at hb₀
  exact ⟨b₀, ⟨k + k', by rw [orbit_of_eq_some hk, hb₀]⟩, s', hs0', hs', State.ext hp hpos hv⟩

lemma OnCycle.of_sameTrajectory_back (hS : S.IsTranslationSurface) {δ a b : State ι}
    (hc : S.IsCycle δ n) (ha : a ∈ S.periodicStates) (ht : S.SameTrajectory a b)
    (h : S.OnCycle δ b) : S.OnCycle δ a := by
  have hW := hS.wellFormed
  obtain ⟨α, m, hcα, -, sa, hsa0, hsa, rfl⟩ := exists_cycle_of_periodic hS ha
  obtain ⟨γ, hγ, s, hs0, hs, hb⟩ := h
  obtain ⟨k', hk', b₀, hb₀, hp, hv, s', hs0', hs', hpos⟩ := ht
  obtain ⟨e, e', hl, -⟩ := hcα.isLeg hS
  rw [orbit_fwd hW α hl.entry.vel_ne_zero hsa0.le hsa hl.regularHit hk'] at hb₀
  have hb' : b = b₀.fwd s' := State.ext hp hpos hv
  obtain ⟨eb, heb⟩ := hcα.isEntry_of_orbit hS k' b₀ hb₀
  obtain ⟨kγ, hkγ⟩ := hγ
  obtain ⟨eγ, heγ⟩ := hc.isEntry_of_orbit hS kγ γ hkγ
  have heq : b₀ = γ := fwd_inj_of_boundary (heb.not_mem hW) (heγ.not_mem hW) hs0' hs' hs0 hs
    (hb'.symm.trans hb)
  have h1 : S.cyc b₀ = S.cyc α := hcα.cyc_eq ⟨k', hb₀⟩
  have h2 : S.cyc b₀ = S.cyc δ := by rw [heq]; exact hc.cyc_eq ⟨kγ, hkγ⟩
  have hα : α ∈ S.cyc δ := by rw [← h2, h1]; exact S.mem_cyc_self α
  exact ⟨α, hα, sa, hsa0, hsa, rfl⟩

/-! #### The reversed cycle -/

lemma IsCycle.step_bar (hS : S.IsTranslationSurface) (hc : S.IsCycle β n) {k : ℕ}
    (h : S.orbit β k = some γ) (h' : S.orbit β (k + 1) = some γ') :
    S.step (S.bar γ') = some (S.bar γ) := by
  obtain ⟨e, e', hl, h1⟩ := hc.isLeg_of_orbit hS h
  rw [h'] at h1
  have hγ' : γ' = S.cross γ e' := Option.some.inj h1
  obtain ⟨e₁, e₁', hl', -⟩ := hc.isLeg_of_orbit hS h'
  have hent := hl.cross_entry hS
  rw [← hγ'] at hent
  have he₁ : e₁ = S.glue γ.piece e' := hl'.entry.unique hS.wellFormed hent
  rw [he₁] at hl'
  rw [(hl'.bar hS).step_eq hS]
  subst hγ'
  rw [hl.cross_bar hS hl']

lemma IsCycle.orbit_bar (hS : S.IsTranslationSurface) (hc : S.IsCycle β n) :
    ∀ j k γ₀ γ, S.orbit β k = some γ₀ → S.orbit β (k + j) = some γ →
      S.orbit (S.bar γ) j = some (S.bar γ₀) := by
  intro j
  induction j with
  | zero =>
    intro k γ₀ γ h h'
    rw [add_zero, h] at h'
    rw [Option.some.inj h']
    rfl
  | succ j ih =>
    intro k γ₀ γ h h'
    obtain ⟨γ₁, hγ₁⟩ := hc.exists_orbit (k + j)
    have hstep := hc.step_bar hS hγ₁ (by rw [add_assoc]; exact h')
    rw [orbit_succ', hstep]
    exact ih k γ₀ γ₁ h hγ₁

/-- The reversal of a cycle is a cycle. -/
lemma IsCycle.bar (hS : S.IsTranslationSurface) (hc : S.IsCycle β n) :
    S.IsCycle (S.bar β) n := by
  obtain ⟨e, e', hl, -⟩ := hc.isLeg hS
  exact ⟨hc.pos, ⟨e', (hl.bar hS).entry⟩,
    hc.orbit_bar hS n 0 β β rfl (by rw [zero_add]; exact hc.orbit)⟩

lemma IsCycle.bar_mem_cyc (hS : S.IsTranslationSurface) (hc : S.IsCycle β n)
    (hγ : γ ∈ S.cyc β) : S.bar γ ∈ S.cyc (S.bar β) := by
  obtain ⟨k, hk⟩ := hγ
  have hk' : k + (n * k - k) = n * k := by
    have := Nat.le_mul_of_pos_left k hc.pos
    omega
  exact ⟨n * k - k, hc.orbit_bar hS _ k γ β hk (by rw [hk']; exact hc.orbit_mul k)⟩

lemma IsCycle.onCycle_rev (hS : S.IsTranslationSurface) (hc : S.IsCycle β n) {B : State ι}
    (h : S.OnCycle β B) : S.OnCycle (S.bar β) B.rev := by
  obtain ⟨γ, ⟨k, hk⟩, s, hs0, hs, rfl⟩ := h
  obtain ⟨e, e', hl, -⟩ := hc.isLeg_of_orbit hS hk
  refine ⟨S.bar γ, hc.bar_mem_cyc hS ⟨k, hk⟩, S.hitTime γ - s, by linarith,
    by rw [hl.hitTime_bar hS]; linarith, State.ext rfl ?_ rfl⟩
  show γ.pos + s • γ.vel = S.hitPoint γ + (S.hitTime γ - s) • -γ.vel
  rw [hitPoint_eq, sub_smul]
  simp only [smul_neg]
  abel

lemma IsCycle.onCycle_rev_iff (hS : S.IsTranslationSurface) (hc : S.IsCycle β n)
    {B : State ι} : S.OnCycle (S.bar β) B.rev ↔ S.OnCycle β B := by
  refine ⟨fun h => ?_, hc.onCycle_rev hS⟩
  obtain ⟨e, e', hl, -⟩ := hc.isLeg hS
  have := (hc.bar hS).onCycle_rev hS h
  rwa [hl.bar_bar hS, State.rev_rev] at this

/-- The reversal of a periodic state is periodic. -/
lemma rev_mem_periodicStates (hS : S.IsTranslationSurface) {B : State ι}
    (hB : B ∈ S.periodicStates) : B.rev ∈ S.periodicStates := by
  obtain ⟨β, n, hc, hvel, s, hs0, hs, rfl⟩ := exists_cycle_of_periodic hS hB
  have hu : ‖β.vel‖ = 1 := hB.2.2.1
  obtain ⟨γ, ⟨k, hk⟩, s', hs0', hs', h⟩ :=
    hc.onCycle_rev hS ⟨β, S.mem_cyc_self β, s, hs0, hs, rfl⟩
  rw [h]
  have hcγ := (hc.bar hS).of_orbit hS hk
  refine hcγ.fwd_mem hS ?_ hs0' hs'
  rw [(hc.bar hS).vel_of_orbit hS k γ hk]
  show ‖-β.vel‖ = 1
  rw [norm_neg]
  exact hu

/-! #### Bands only depend on the set of states of the cycle -/

lemma band_congr {β β' : State ι} (h : S.cyc β = S.cyc β') {η : ℝ} :
    S.Band β η ↔ S.Band β' η := by
  unfold Band
  rw [h]

/-- `B` lies on a leg of a cycle in the band around `β`. -/
def OnBand (S : PolySystem ι) (β B : State ι) : Prop :=
  ∃ η, (∀ η' ∈ uIcc 0 η, S.Band β η') ∧ S.OnCycle (S.slide β η) B

/-- A point near an interior point of a leg of a cycle lies on a leg of a nearby slid cycle. -/
lemma IsCycle.near_leg (hS : S.IsTranslationSurface) {α : State ι} {m : ℕ}
    (hc : S.IsCycle α m) {ε : ℝ} (hε : 0 < ε) (hband : ∀ δ, |δ| < ε → S.Band α δ) {s : ℝ}
    (hs0 : 0 < s) (hs : s < S.hitTime α) :
    ∃ ε' > 0, ∀ w : ℂ, ‖w‖ < ε' → |(w / α.vel).im| < ε ∧
      ∃ s', 0 < s' ∧ s' < S.hitTime (S.slide α (w / α.vel).im) ∧
        (α.fwd s).disp w = (S.slide α (w / α.vel).im).fwd s' := by
  have hW := hS.wellFormed
  obtain ⟨e, e', hl, -⟩ := hc.isLeg hS
  have hv := hl.entry.vel_ne_zero
  have hvn : 0 < ‖α.vel‖ := norm_pos_iff.2 hv
  have hmem : (α.fwd s).pos ∈ S.piece α.piece := mem_piece_of_lt_hitTime α hs0 hs
  have hnm : (α.fwd s).pos ∉ S.marked α.piece := fun hm =>
    hl.avoids _ hm s ⟨hs0, hs.le⟩ rfl
  have hhp : S.hitPoint (α.fwd s) = S.hitPoint α := hitPoint_fwd hW α hv hs0.le hs
  have hpe : S.hitPoint (α.fwd s) ∈ openSegment ℝ e'.1 e'.2 := by rw [hhp]; exact hl.hit
  obtain ⟨ε₁, hε₁, hp⟩ := perturb_interior hW hS.leftOriented (α.fwd s) hv hmem hnm hl.mem'
    hpe (avoidsMarked_fwd hW α hv hs0.le hs hl.avoids)
  refine ⟨min ε₁ (ε * ‖α.vel‖), lt_min hε₁ (by positivity), fun w hw => ?_⟩
  have hx : |(w / α.vel).im| < ε := by
    calc |(w / α.vel).im| ≤ ‖w / α.vel‖ := Complex.abs_im_le_norm _
      _ = ‖w‖ / ‖α.vel‖ := norm_div _ _
      _ < ε := by rw [div_lt_iff₀ hvn]; exact lt_of_lt_of_le hw (min_le_right _ _)
  refine ⟨hx, ?_⟩
  obtain ⟨⟨hin, -⟩, hT, -, -⟩ := hp w (lt_of_lt_of_le hw (min_le_left _ _))
  obtain ⟨hlx, hhx⟩ := hband _ hx α (S.mem_cyc_self α) e e' hl
  have hd' : e'.2 - e'.1 ≠ 0 := sub_ne_zero.2 (hW.side_ne _ e' hl.mem').symm
  have hd'v : ((e'.2 - e'.1) / α.vel).im ≠ 0 := im_div_symm_ne (hl.exit_im_neg hS).ne
  have hhit : S.hitPoint ((α.fwd s).disp w) = S.hitPoint (S.slide α (w / α.vel).im) := by
    rw [hitPoint_disp_of_hitTime (α.fwd s) w hT, hhp, hhx]
    congr 1
    show w - ((w / (e'.2 - e'.1)).im / (α.vel / (e'.2 - e'.1)).im) • α.vel =
      sideDisp α.vel (e'.2 - e'.1) (w / α.vel).im
    have e1 : ((w - ((w / (e'.2 - e'.1)).im / (α.vel / (e'.2 - e'.1)).im) • α.vel) /
        (e'.2 - e'.1)).im = 0 := by
      rw [sub_div, Complex.sub_im, im_smul_div, div_mul_cancel₀ _ (hl.exit_im_neg hS).ne,
        sub_self]
    have e2 : ((w - ((w / (e'.2 - e'.1)).im / (α.vel / (e'.2 - e'.1)).im) • α.vel) /
        α.vel).im = (w / α.vel).im := by
      rw [sub_div, Complex.sub_im, im_smul_div, div_self hv, Complex.one_im, mul_zero, sub_zero]
    rw [eq_sideDisp hd' hd'v e1, e2]
  have hTb := hlx.entry.hitTime_pos hS
  obtain ⟨hle, heq⟩ := leg_compare (a := (α.fwd s).disp w) (b := S.slide α (w / α.vel).im)
    rfl rfl hhit hTb (hlx.entry.not_mem hW)
  have hTa : 0 < S.hitTime ((α.fwd s).disp w) :=
    hitTime_pos_of_mem hW ((α.fwd s).disp w) hv hin
  have hlt : S.hitTime ((α.fwd s).disp w) < S.hitTime (S.slide α (w / α.vel).im) := by
    rcases hle.lt_or_eq with h | h
    · exact h
    · exfalso
      rw [h, sub_self] at heq
      apply hlx.entry.not_mem hW
      have : ((α.fwd s).disp w).pos = (S.slide α (w / α.vel).im).pos := by rw [heq]; simp
      rw [← this]
      exact hin
  exact ⟨_, by linarith, by linarith, heq⟩

/-- The key step: if a slid copy of the cycle `α` lies in the band of `β`, so do all its slid
copies, as long as `α` can be slid. -/
lemma band_key (hS : S.IsTranslationSurface) (hc : S.IsCycle β n) {α : State ι} {m : ℕ}
    (hcα : S.IsCycle α m) {ε : ℝ} (hband : ∀ x, |x| < ε → S.Band α x) {η₁ x₁ : ℝ}
    (hη₁ : ∀ η' ∈ uIcc 0 η₁, S.Band β η') (hx₁ : |x₁| < ε)
    (hmem : S.slide α x₁ ∈ S.cyc (S.slide β η₁)) {x : ℝ} (hx : |x| < ε) :
    (∀ η' ∈ uIcc 0 (η₁ + (x - x₁)), S.Band β η') ∧
      S.slide α x ∈ S.cyc (S.slide β (η₁ + (x - x₁))) := by
  have hW := hS.wellFormed
  have hB₁ : S.Band β η₁ := hη₁ η₁ right_mem_uIcc
  have hc₁ := hB₁.isCycle hS hc
  have hcyc : S.cyc (S.slide α x₁) = S.cyc (S.slide β η₁) := hc₁.cyc_eq hmem
  have hBα₁ := hband x₁ hx₁
  have claim1 : ∀ x', |x'| < ε → S.Band (S.slide β η₁) (x' - x₁) := by
    intro x' hx'
    refine (band_congr hcyc).1 (hBα₁.sub hS hcα ?_)
    rw [add_sub_cancel]
    exact hband x' hx'
  refine ⟨fun η' hη' => ?_, ?_⟩
  · rcases uIcc_subset_uIcc_union_uIcc (b := η₁) hη' with h | h
    · exact hη₁ η' h
    · have hx'' : |η' - η₁ + x₁| < ε := by
        rw [abs_lt] at hx hx₁ ⊢
        rcases le_total η₁ (η₁ + (x - x₁)) with hle | hle
        · rw [uIcc_of_le hle] at h
          constructor <;> linarith [h.1, h.2]
        · rw [uIcc_of_ge hle] at h
          constructor <;> linarith [h.1, h.2]
      have := hB₁.add hS hc (claim1 (η' - η₁ + x₁) hx'')
      rwa [show η₁ + (η' - η₁ + x₁ - x₁) = η' by ring] at this
  · obtain ⟨e, e', hl, -⟩ := hc.isLeg hS
    obtain ⟨a, a', hla, -⟩ := hcα.isLeg hS
    have hβe := (hB₁ β (S.mem_cyc_self β) e e' hl).1.entry
    have hαe := (hBα₁ α (S.mem_cyc_self α) a a' hla).1.entry
    rw [← hl.entry.slide_slide hW hβe, (claim1 x hx).cyc_slide hS hc₁]
    refine ⟨S.slide α x₁, hmem, ?_⟩
    show S.slide (S.slide α x₁) (x - x₁) = S.slide α x
    rw [hla.entry.slide_slide hW hαe, add_sub_cancel]

/-- The band is closed under transverse displacement. -/
lemma OnBand.of_transverse (hS : S.IsTranslationSurface) (hc : S.IsCycle β n) {a b : State ι}
    (h : S.OnBand β a) (ht : S.Transverse a b) : S.OnBand β b := by
  have hW := hS.wellFormed
  obtain ⟨hp, hv, hsub, hper⟩ := ht
  have hBper : ∀ θ ∈ Icc (0 : ℝ) 1,
      (⟨a.piece, a.pos + θ • (b.pos - a.pos), a.vel⟩ : State ι) ∈ S.periodicStates :=
    fun θ hθ => hper _ (by rw [segment_eq_image']; exact ⟨θ, hθ, rfl⟩)
  have hB0 : (⟨a.piece, a.pos + (0 : ℝ) • (b.pos - a.pos), a.vel⟩ : State ι) = a :=
    State.ext rfl (by simp) rfl
  have hB1 : (⟨a.piece, a.pos + (1 : ℝ) • (b.pos - a.pos), a.vel⟩ : State ι) = b :=
    State.ext hp.symm (by simp) hv.symm
  have key := isPreconnected_Icc.induction₂'
    (fun θ θ' : ℝ => S.OnBand β ⟨a.piece, a.pos + θ • (b.pos - a.pos), a.vel⟩ →
      S.OnBand β ⟨a.piece, a.pos + θ' • (b.pos - a.pos), a.vel⟩)
    (s := Icc 0 1) ?_ ?_ (x := 0) (y := 1) (left_mem_Icc.2 zero_le_one)
    (right_mem_Icc.2 zero_le_one)
  · rw [hB0, hB1] at key
    exact key h
  · intro θ hθ
    obtain ⟨α, m, hcα, hαv, s, hs0, hs, hBθ⟩ := exists_cycle_of_periodic hS (hBper θ hθ)
    obtain ⟨ε, hε, hband⟩ := hcα.exists_band hS
    obtain ⟨ε', hε', hnear⟩ := hcα.near_leg hS hε hband hs0 hs
    obtain ⟨eα, hαe⟩ := hcα.entry
    have hsmall : ∀ᶠ θ' in 𝓝[Icc 0 1] θ, ‖(θ' - θ) • (b.pos - a.pos)‖ < ε' := by
      refine eventually_nhdsWithin_of_eventually_nhds (Metric.eventually_nhds_iff.2
        ⟨ε' / (‖b.pos - a.pos‖ + 1), by positivity, fun θ' hθ' => ?_⟩)
      rw [Real.dist_eq] at hθ'
      rw [norm_smul, Real.norm_eq_abs]
      rw [lt_div_iff₀ (by positivity)] at hθ'
      nlinarith [abs_nonneg (θ' - θ), norm_nonneg (b.pos - a.pos)]
    filter_upwards [hsmall] with θ' hθ'
    obtain ⟨hx, s', hs0', hs', hdisp⟩ := hnear _ hθ'
    have hBθ' : (⟨a.piece, a.pos + θ' • (b.pos - a.pos), a.vel⟩ : State ι) =
        (S.slide α (((θ' - θ) • (b.pos - a.pos)) / α.vel).im).fwd s' := by
      rw [← hdisp, ← hBθ]
      refine State.ext rfl ?_ rfl
      show a.pos + θ' • (b.pos - a.pos) =
        a.pos + θ • (b.pos - a.pos) + (θ' - θ) • (b.pos - a.pos)
      rw [sub_smul]
      abel
    have hcx := (hband _ hx).isCycle hS hcα
    obtain ⟨ex, hxe⟩ := hcx.entry
    constructor
    · rintro ⟨η₁, hη₁, γ, hγ, s₂, hs₂0, hs₂, hB⟩
      have hc₁ := (hη₁ η₁ right_mem_uIcc).isCycle hS hc
      obtain ⟨kγ, hkγ⟩ := hγ
      obtain ⟨eγ, heγ⟩ := hc₁.isEntry_of_orbit hS kγ γ hkγ
      have hαγ : α = γ := fwd_inj_of_boundary (hαe.not_mem hW) (heγ.not_mem hW) hs0 hs hs₂0 hs₂
        (hBθ.symm.trans hB)
      have hmem : S.slide α 0 ∈ S.cyc (S.slide β η₁) := by
        rw [slide_zero, hαγ]; exact ⟨kγ, hkγ⟩
      obtain ⟨h1, h2⟩ := band_key hS hc hcα hband hη₁ (by rw [abs_zero]; exact hε) hmem hx
      exact ⟨_, h1, _, h2, s', hs0', hs', hBθ'⟩
    · rintro ⟨η₁, hη₁, γ, hγ, s₂, hs₂0, hs₂, hB⟩
      have hc₁ := (hη₁ η₁ right_mem_uIcc).isCycle hS hc
      obtain ⟨kγ, hkγ⟩ := hγ
      obtain ⟨eγ, heγ⟩ := hc₁.isEntry_of_orbit hS kγ γ hkγ
      have hαγ : S.slide α (((θ' - θ) • (b.pos - a.pos)) / α.vel).im = γ :=
        fwd_inj_of_boundary (hxe.not_mem hW) (heγ.not_mem hW) hs0' hs' hs₂0 hs₂
          (hBθ'.symm.trans hB)
      have hmem : S.slide α (((θ' - θ) • (b.pos - a.pos)) / α.vel).im ∈
          S.cyc (S.slide β η₁) := by
        rw [hαγ]; exact ⟨kγ, hkγ⟩
      obtain ⟨h1, h2⟩ := band_key hS hc hcα hband hη₁ hx hmem (x := 0)
        (by rw [abs_zero]; exact hε)
      rw [slide_zero] at h2
      exact ⟨_, h1, α, h2, s, hs0, hs, hBθ⟩
  · intro x y z _ _ _ hxy hyz h
    exact hyz (hxy h)

lemma transverse_symm {a b : State ι} (h : S.Transverse a b) : S.Transverse b a := by
  obtain ⟨hp, hv, hsub, hper⟩ := h
  refine ⟨hp.symm, hv.symm, ?_, ?_⟩
  · rw [segment_symm, hp]
    exact hsub
  · intro y hy
    rw [segment_symm] at hy
    have := hper y hy
    rwa [hp, hv]

lemma transverse_rev (hS : S.IsTranslationSurface) {a b : State ι} (h : S.Transverse a b) :
    S.Transverse a.rev b.rev := by
  obtain ⟨hp, hv, hsub, hper⟩ := h
  refine ⟨hp, ?_, hsub, fun y hy => rev_mem_periodicStates hS (hper y hy)⟩
  show -b.vel = -a.vel
  rw [hv]

/-- The band around a cycle, with both orientations. -/
def InBand (S : PolySystem ι) (β B : State ι) : Prop := S.OnBand β B ∨ S.OnBand β B.rev

lemma inBand_fwd (S : PolySystem ι) {β : State ι} {s : ℝ} (hs0 : 0 < s)
    (hs : s < S.hitTime β) : S.InBand β (β.fwd s) := by
  refine Or.inl ⟨0, fun η' hη' => ?_, β, ?_, s, hs0, hs, rfl⟩
  · rw [uIcc_self, mem_singleton_iff] at hη'
    rw [hη']
    exact S.band_zero β
  · rw [slide_zero]
    exact S.mem_cyc_self β

/-- **The family of a cycle stays in its band**: one generating step. -/
theorem inBand_of_familyStep (hS : S.IsTranslationSurface) (hc : S.IsCycle β n)
    {a b : S.periodicStates} (h : S.FamilyStep a b) : S.InBand β a.1 ↔ S.InBand β b.1 := by
  rcases h with h | h | h
  · constructor
    · rintro (⟨η, hη, hon⟩ | ⟨η, hη, hon⟩)
      · exact Or.inl ⟨η, hη,
          hon.of_sameTrajectory hS ((hη η right_mem_uIcc).isCycle hS hc) h⟩
      · have hcη := (hη η right_mem_uIcc).isCycle hS hc
        refine Or.inr ⟨η, hη, ?_⟩
        have h1 : S.OnCycle (S.bar (S.slide β η)) a.1 := by
          have := hcη.onCycle_rev hS hon
          rwa [State.rev_rev] at this
        have h2 := h1.of_sameTrajectory hS (hcη.bar hS) h
        exact (hcη.onCycle_rev_iff hS (B := b.1.rev)).1 (by rwa [State.rev_rev])
    · rintro (⟨η, hη, hon⟩ | ⟨η, hη, hon⟩)
      · exact Or.inl ⟨η, hη,
          hon.of_sameTrajectory_back hS ((hη η right_mem_uIcc).isCycle hS hc) a.2 h⟩
      · have hcη := (hη η right_mem_uIcc).isCycle hS hc
        refine Or.inr ⟨η, hη, ?_⟩
        have h1 : S.OnCycle (S.bar (S.slide β η)) b.1 := by
          have := hcη.onCycle_rev hS hon
          rwa [State.rev_rev] at this
        have h2 := h1.of_sameTrajectory_back hS (hcη.bar hS) a.2 h
        exact (hcη.onCycle_rev_iff hS (B := a.1.rev)).1 (by rwa [State.rev_rev])
  · constructor
    · rintro (hon | hon)
      · exact Or.inl (hon.of_transverse hS hc h)
      · exact Or.inr (hon.of_transverse hS hc (transverse_rev hS h))
    · rintro (hon | hon)
      · exact Or.inl (hon.of_transverse hS hc (transverse_symm h))
      · exact Or.inr (hon.of_transverse hS hc (transverse_rev hS (transverse_symm h)))
  · have hb : b.1 = a.1.rev := h
    unfold InBand
    rw [hb, State.rev_rev]
    exact or_comm

/-- **The family of a cycle stays in its band.** -/
theorem inBand_of_eqvGen (hS : S.IsTranslationSurface) (hc : S.IsCycle β n)
    {a b : S.periodicStates} (h : Relation.EqvGen S.FamilyStep a b) :
    S.InBand β a.1 ↔ S.InBand β b.1 := by
  induction h with
  | rel x y hxy => exact inBand_of_familyStep hS hc hxy
  | refl x => exact Iff.rfl
  | symm x y _ ih => exact ih.symm
  | trans x y z _ _ ih1 ih2 => exact ih1.trans ih2

/-- Crossing is injective on legs. -/
lemma step_inj_of_leg (hS : S.IsTranslationSurface) {x y : State ι} {e e' f f' : ℂ × ℂ}
    (hx : S.IsLeg x e e') (hy : S.IsLeg y f f') (h : S.step x = S.step y) : x = y := by
  rw [hx.step_eq hS, hy.step_eq hS] at h
  have hc : S.cross x e' = S.cross y f' := Option.some.inj h
  obtain ⟨hpiece, -, hhit⟩ := cross_inj hS hx.mem' hx.hit hy.mem' hy.hit hc
  have hvel : x.vel = y.vel := by
    have := congrArg State.vel hc
    exact this
  obtain ⟨h1, h2⟩ := leg_compare hpiece hvel hhit (hy.entry.hitTime_pos hS)
    (hy.entry.not_mem hS.wellFormed)
  obtain ⟨h3, -⟩ := leg_compare hpiece.symm hvel.symm hhit.symm (hx.entry.hitTime_pos hS)
    (hx.entry.not_mem hS.wellFormed)
  rw [le_antisymm h1 h3, sub_self] at h2
  rw [h2]
  exact State.ext rfl (by simp) rfl

end PolySystem

end RationalBilliards
