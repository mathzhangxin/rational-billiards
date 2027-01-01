/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec14_Billiards.Bands
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Normed.Module.Convex

/-!
# Polygonal pieces with slits: crossing a side

In a `PolySystem` a slit is one segment of the list of sides with the piece on both of its banks; a
trajectory that reaches it from either bank crosses to the glued side (`PolySystem.IsGlued`). The
stability of a regular hit and the crossing of a side are proved for such pieces (`perturb_entryG`,
`hitTime_pos_along`), as needed for Remark 1.5 (1).
-/

open Set Metric

namespace RationalBilliards

namespace PolySystem

variable {ι : Type*} {S : PolySystem ι}

/-- (D) **a translation surface presented by polygonal pieces glued along sides by translations,
slits allowed**: as `IsTranslationSurface`, with `LeftOriented` replaced by `near`: the bank of the
side `e` of the piece `i` from which a trajectory comes is glued to the opposite bank of the side
`e + c` of the piece `next i e` -/
structure IsGlued (S : PolySystem ι) : Prop where
  wellFormed : S.WellFormed
  near : ∀ i, ∀ e ∈ S.sides i, ∀ p ∈ openSegment ℝ e.1 e.2, ∃ ε > 0, ∀ w : ℂ, ‖w‖ < ε →
    p + w ∈ S.piece i → p + S.shift i e - w ∈ S.piece (S.next i e)
  lin_eq : ∀ i, ∀ e ∈ S.sides i, S.lin i e = LinearIsometryEquiv.refl ℝ ℂ
  glued_mem : ∀ i, ∀ e ∈ S.sides i,
    (e.2 + S.shift i e, e.1 + S.shift i e) ∈ S.sides (S.next i e)
  next_next : ∀ i, ∀ e ∈ S.sides i,
    S.next (S.next i e) (e.2 + S.shift i e, e.1 + S.shift i e) = i
  shift_glued : ∀ i, ∀ e ∈ S.sides i,
    S.shift (S.next i e) (e.2 + S.shift i e, e.1 + S.shift i e) = -S.shift i e

/-- the line of a side near one of its interior points is in the side -/
lemma line_mem_side {e : ℂ × ℂ} (hne : e.1 ≠ e.2) {r : ℂ} (hr : r ∈ openSegment ℝ e.1 e.2) :
    ∃ ε > 0, ∀ w : ℂ, ‖w‖ < ε → (w / (e.2 - e.1)).im = 0 → r + w ∈ openSegment ℝ e.1 e.2 := by
  have hd : e.2 - e.1 ≠ 0 := sub_ne_zero.2 hne.symm
  rw [openSegment_eq_image'] at hr
  obtain ⟨θ, ⟨hθ0, hθ1⟩, hrθ⟩ := hr
  have hrθ' : r = e.1 + θ • (e.2 - e.1) := hrθ.symm
  refine ⟨min θ (1 - θ) * ‖e.2 - e.1‖,
    mul_pos (lt_min hθ0 (by linarith)) (norm_pos_iff.2 hd), fun w hw3 hzero => ?_⟩
  have hwκ : w = (w / (e.2 - e.1)).re • (e.2 - e.1) := by
    rw [Complex.real_smul]
    have : w / (e.2 - e.1) = (((w / (e.2 - e.1)).re : ℝ) : ℂ) := by
      apply Complex.ext <;> simp [hzero]
    rw [← this, div_mul_cancel₀ _ hd]
  have hκabs : |(w / (e.2 - e.1)).re| < min θ (1 - θ) := by
    have h3 : ‖w‖ = |(w / (e.2 - e.1)).re| * ‖e.2 - e.1‖ := by
      conv_lhs => rw [hwκ]
      rw [norm_smul, Real.norm_eq_abs]
    rw [h3] at hw3
    exact lt_of_mul_lt_mul_right hw3 (norm_nonneg _)
  rw [openSegment_eq_image']
  refine ⟨θ + (w / (e.2 - e.1)).re, ⟨?_, ?_⟩, ?_⟩
  · have := (abs_lt.1 hκabs).1
    have := min_le_left θ (1 - θ)
    linarith
  · have := (abs_lt.1 hκabs).2
    have := min_le_right θ (1 - θ)
    linarith
  · show e.1 + (θ + (w / (e.2 - e.1)).re) • (e.2 - e.1) = r + w
    rw [hrθ', add_smul, add_assoc, ← hwκ]

/-- the points of a side lie on its line -/
lemma im_zero_of_side {e : ℂ × ℂ} {p q : ℂ} (hne : e.1 ≠ e.2) (hp : p ∈ segment ℝ e.1 e.2)
    (hq : q ∈ segment ℝ e.1 e.2) : ((q - p) / (e.2 - e.1)).im = 0 := by
  have hd : e.2 - e.1 ≠ 0 := sub_ne_zero.2 hne.symm
  rw [segment_eq_image'] at hp hq
  obtain ⟨θ, -, rfl⟩ := hp
  obtain ⟨θ', -, rfl⟩ := hq
  have : e.1 + θ' • (e.2 - e.1) - (e.1 + θ • (e.2 - e.1)) = (θ' - θ) • (e.2 - e.1) := by
    rw [sub_smul]; abel
  rw [this, im_smul_div, div_self hd]; simp

/-- **the local picture at a point of the open part of a side**, for every well-formed system: the
line of the side is the side, there is no marked point, and **each half disk lies in the piece or
misses it** -/
theorem exists_half (hW : S.WellFormed) {i : ι} {e : ℂ × ℂ} (he : e ∈ S.sides i) {r : ℂ}
    (hr : r ∈ openSegment ℝ e.1 e.2) :
    ∃ ε > 0, ∀ w : ℂ, ‖w‖ < ε →
      ((w / (e.2 - e.1)).im = 0 → r + w ∈ openSegment ℝ e.1 e.2) ∧ r + w ∉ S.marked i ∧
      ∀ w' : ℂ, ‖w'‖ < ε → 0 < (w / (e.2 - e.1)).im * (w' / (e.2 - e.1)).im →
        r + w ∈ S.piece i → r + w' ∈ S.piece i := by
  have hrs := openSegment_subset_segment ℝ _ _ hr
  have hrU : r ∉ S.piece i := not_mem_piece_of_mem_segment hW he hrs
  have hrM : r ∈ ((S.marked i : Set ℂ))ᶜ := fun hm => hrU (hW.marked_subset i hm)
  obtain ⟨ε₁, hε₁, h1⟩ := line_mem_side (hW.side_ne i e he) hr
  obtain ⟨ε₂, hε₂, h2⟩ :=
    Metric.isOpen_iff.1 (S.marked i).finite_toSet.isClosed.isOpen_compl r hrM
  -- the other sides are at a positive distance
  have hcl : IsClosed (⋃ e' ∈ (S.sides i).erase e, segment ℝ e'.1 e'.2) := by
    refine Set.Finite.isClosed_biUnion (Finset.finite_toSet _) fun e' _ => ?_
    rw [segment_eq_image']
    exact (isCompact_Icc.image (by fun_prop)).isClosed
  have hrO : r ∈ (⋃ e' ∈ (S.sides i).erase e, segment ℝ e'.1 e'.2)ᶜ := by
    intro h
    obtain ⟨e', he', h'⟩ := Set.mem_iUnion₂.1 h
    obtain ⟨hne, he'⟩ := Finset.mem_erase.1 he'
    exact Set.disjoint_left.1 (hW.sides_disjoint i e he e' he' hne.symm) hr h'
  obtain ⟨ε₃, hε₃, h3⟩ := Metric.isOpen_iff.1 hcl.isOpen_compl r hrO
  refine ⟨min ε₁ (min ε₂ ε₃), lt_min hε₁ (lt_min hε₂ hε₃), fun w hw => ⟨fun h0 => ?_, fun hm => ?_,
    fun w' hw' hpos hin => ?_⟩⟩
  · exact h1 w (hw.trans_le (min_le_left _ _)) h0
  · exact h2 (show r + w ∈ Metric.ball r ε₂ by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
      exact hw.trans_le ((min_le_right _ _).trans (min_le_left _ _))) hm
  · by_contra hout
    have hpre : IsPreconnected (segment ℝ (r + w) (r + w')) := (convex_segment _ _).isPreconnected
    obtain ⟨q, hq, hqf⟩ : ∃ q ∈ segment ℝ (r + w) (r + w'), q ∈ frontier (S.piece i) := by
      by_contra hno
      push Not at hno
      have hout' : r + w' ∈ (closure (S.piece i))ᶜ := fun hc => by
        refine hno _ (right_mem_segment ℝ _ _) ?_
        rw [(hW.isOpen i).frontier_eq]; exact ⟨hc, hout⟩
      obtain ⟨q, -, h1, h2⟩ := hpre _ _ (hW.isOpen i) isClosed_closure.isOpen_compl
        (fun q hq => by
          by_cases hqi : q ∈ S.piece i
          · exact Or.inl hqi
          · refine Or.inr fun hc => hno q hq ?_
            rw [(hW.isOpen i).frontier_eq]; exact ⟨hc, hqi⟩)
        ⟨_, left_mem_segment ℝ _ _, hin⟩ ⟨_, right_mem_segment ℝ _ _, hout'⟩
      exact h2 (subset_closure h1)
    obtain ⟨a, b, ha, hb, hab, hqe⟩ := hq
    have hqw : q = r + (a • w + b • w') := by
      rw [← hqe]
      simp only [Complex.real_smul]
      have : (a : ℂ) + b = 1 := by exact_mod_cast hab
      linear_combination r * this
    have hqn : ‖a • w + b • w'‖ < ε₃ := by
      have h4 := hw.trans_le ((min_le_right _ _).trans (min_le_right _ _))
      have h5 := hw'.trans_le ((min_le_right _ _).trans (min_le_right _ _))
      have h6 := (convex_ball (0 : ℂ) ε₃) (by simpa using h4) (by simpa using h5) ha hb hab
      simpa using h6
    rw [hW.frontier_eq] at hqf
    obtain ⟨e', he', hqe'⟩ := Set.mem_iUnion₂.1 hqf
    have hee : e' = e := by
      by_contra hne
      refine h3 (show q ∈ Metric.ball r ε₃ by
        rw [hqw, Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]; exact hqn) ?_
      exact Set.mem_iUnion₂.2 ⟨e', Finset.mem_erase.2 ⟨hne, he'⟩, hqe'⟩
    rw [hee] at hqe'
    have h7 := im_zero_of_side (hW.side_ne i e he) hrs hqe'
    rw [hqw, add_sub_cancel_left, add_div, Complex.add_im, im_smul_div, im_smul_div] at h7
    set x := (w / (e.2 - e.1)).im
    set y := (w' / (e.2 - e.1)).im
    have h8 : a * x ^ 2 + b * (x * y) = 0 := by linear_combination x * h7
    have hx : x ≠ 0 := left_ne_zero_of_mul hpos.ne'
    rcases ha.eq_or_lt with ha0 | ha0
    · rw [← ha0] at h8 hab
      have : b = 1 := by linarith
      rw [this] at h8; linarith
    · have : 0 < a * x ^ 2 := by positivity
      have := mul_nonneg hb hpos.le
      linarith

/-- without slits, a translation surface is glued -/
theorem IsTranslationSurface.isGlued (hS : S.IsTranslationSurface) : S.IsGlued where
  wellFormed := hS.wellFormed
  lin_eq := hS.lin_eq
  glued_mem := hS.glued_mem
  next_next := hS.next_next
  shift_glued := hS.shift_glued
  near i e he p hp := by
    obtain ⟨ε, hε, h⟩ := exists_ball_side hS.wellFormed hS.leftOriented he hp
    obtain ⟨ε', hε', h'⟩ := exists_ball_side hS.wellFormed hS.leftOriented (hS.glued_mem i e he)
      (mem_openSegment_glue (S := S) (i := i) hp)
    refine ⟨min ε ε', lt_min hε hε', fun w hw hin => ?_⟩
    obtain ⟨-, h2, h3⟩ := h w (hw.trans_le (min_le_left _ _))
    have hpos : 0 < (w / (e.2 - e.1)).im := by
      rcases lt_trichotomy (w / (e.2 - e.1)).im 0 with h0 | h0 | h0
      · exact absurd hin (h2 h0)
      · exact absurd hin (not_mem_piece_of_mem_segment hS.wellFormed he
          (openSegment_subset_segment ℝ _ _ (h3 h0)))
      · exact h0
    have h4 := (h' (-w) (by rw [norm_neg]; exact hw.trans_le (min_le_right _ _))).1 ?_
    · rw [sub_eq_add_neg]; exact h4.1
    · show 0 < (-w / (e.1 + S.shift i e - (e.2 + S.shift i e))).im
      rwa [add_sub_add_right_eq_sub, ← neg_sub e.2 e.1, neg_div_neg_eq]

/-- **a trajectory that reaches the open part of a side crosses it transversally, and the half disk
from which it comes is in the piece** -/
theorem exit_ball (hW : S.WellFormed) (st : State ι) (hT : 0 < S.hitTime st) {e : ℂ × ℂ}
    (he : e ∈ S.sides st.piece) (hp : S.hitPoint st ∈ openSegment ℝ e.1 e.2) :
    (st.vel / (e.2 - e.1)).im ≠ 0 ∧ ∃ ε > 0, ∀ w : ℂ, ‖w‖ < ε →
      ((w / (e.2 - e.1)).im * (st.vel / (e.2 - e.1)).im < 0 →
        S.hitPoint st + w ∈ S.piece st.piece ∧ S.hitPoint st + w ∉ S.marked st.piece) ∧
      ((w / (e.2 - e.1)).im = 0 → S.hitPoint st + w ∈ openSegment ℝ e.1 e.2) := by
  obtain ⟨ε, hε, hball⟩ := exists_half hW he hp
  obtain ⟨s, hs0, hsT, hsε⟩ := exists_small_time hT hε st.vel
  have hin : S.hitPoint st + (-s) • st.vel ∈ S.piece st.piece := by
    have := mem_piece_of_lt_hitTime st (t := S.hitTime st - s) (by linarith) (by linarith)
    have heq : S.hitPoint st + (-s) • st.vel = st.pos + (S.hitTime st - s) • st.vel := by
      rw [hitPoint_eq, sub_smul, neg_smul]; abel
    rwa [heq]
  have hnorm : ‖(-s) • st.vel‖ < ε := by rwa [neg_smul, norm_neg]
  have him : (((-s) • st.vel) / (e.2 - e.1)).im = -s * (st.vel / (e.2 - e.1)).im :=
    im_smul_div _ _ _
  refine ⟨fun h0 => ?_, ε, hε, fun w hw => ⟨fun hneg => ⟨?_, (hball w hw).2.1⟩, (hball w hw).1⟩⟩
  · have := (hball _ hnorm).1 (by rw [him, h0, mul_zero])
    exact not_mem_piece_of_mem_segment hW he (openSegment_subset_segment ℝ _ _ this) hin
  · refine (hball _ hnorm).2.2 w hw ?_ hin
    rw [him]; nlinarith

/-- **a trajectory that starts on the open part of a side and runs into the piece crosses the side
transversally, and the half disk into which it runs is in the piece** -/
theorem enter_ball (hW : S.WellFormed) (st : State ι) (hT : 0 < S.hitTime st) {e : ℂ × ℂ}
    (he : e ∈ S.sides st.piece) (hp : st.pos ∈ openSegment ℝ e.1 e.2) :
    (st.vel / (e.2 - e.1)).im ≠ 0 ∧ ∃ ε > 0, ∀ w : ℂ, ‖w‖ < ε →
      (0 < (w / (e.2 - e.1)).im * (st.vel / (e.2 - e.1)).im →
        st.pos + w ∈ S.piece st.piece ∧ st.pos + w ∉ S.marked st.piece) ∧
      ((w / (e.2 - e.1)).im = 0 → st.pos + w ∈ openSegment ℝ e.1 e.2) := by
  obtain ⟨ε, hε, hball⟩ := exists_half hW he hp
  obtain ⟨s, hs0, hsT, hsε⟩ := exists_small_time hT hε st.vel
  have hin := mem_piece_of_lt_hitTime st hs0 hsT
  have him : ((s • st.vel) / (e.2 - e.1)).im = s * (st.vel / (e.2 - e.1)).im := im_smul_div _ _ _
  refine ⟨fun h0 => ?_, ε, hε, fun w hw => ⟨fun hpos => ⟨?_, (hball w hw).2.1⟩, (hball w hw).1⟩⟩
  · have := (hball _ hsε).1 (by rw [him, h0, mul_zero])
    exact not_mem_piece_of_mem_segment hW he (openSegment_subset_segment ℝ _ _ this) hin
  · refine (hball _ hsε).2.2 w hw ?_ hin
    rw [him]; nlinarith

/-- a trajectory with positive hit time moves -/
lemma vel_ne_zero_of_hitTime {st : State ι} (hT : 0 < S.hitTime st)
    (hout : st.pos ∉ S.piece st.piece) : st.vel ≠ 0 := fun h0 => by
  have := mem_piece_of_lt_hitTime (S := S) st (half_pos hT) (half_lt_self hT)
  rw [h0, smul_zero, add_zero] at this
  exact hout this

/-- The core of the perturbation lemma. Suppose a state hits the open part of the side `e`
regularly, and `W` is a set of displacements for which an initial piece of the displaced
trajectories stays in the piece and off the marked points. Then every small displacement in `W`
hits the same side regularly, at an explicit time. -/
lemma perturb_coreG (hW : S.WellFormed) (st : State ι) (hv : st.vel ≠ 0)
    {e : ℂ × ℂ} (he : e ∈ S.sides st.piece) (hp : S.hitPoint st ∈ openSegment ℝ e.1 e.2)
    (hav : S.AvoidsMarked st) (W : Set ℂ) {τ ε₀ : ℝ} (hτ : 0 < τ) (hτT : τ < S.hitTime st)
    (hε₀ : 0 < ε₀)
    (hcol : ∀ w ∈ W, ‖w‖ < ε₀ → ∀ t, 0 < t → t ≤ τ →
      st.pos + w + t • st.vel ∈ S.piece st.piece ∧ st.pos + w + t • st.vel ∉ S.marked st.piece) :
    ∃ ε > 0, ∀ w ∈ W, ‖w‖ < ε →
      S.hitTime (st.disp w) =
        S.hitTime st - (w / (e.2 - e.1)).im / (st.vel / (e.2 - e.1)).im ∧
      S.AvoidsMarked (st.disp w) ∧
      S.hitPoint (st.disp w) ∈ openSegment ℝ e.1 e.2 ∧ 0 < S.hitTime (st.disp w) := by
  have hT0 : 0 < S.hitTime st := hτ.trans hτT
  obtain ⟨ha, ε₁, hε₁, hball⟩ := exit_ball hW st hT0 he hp
  have hd0 : e.2 - e.1 ≠ 0 := sub_ne_zero.2 (hW.side_ne _ e he).symm
  have hUopen : IsOpen (S.piece st.piece \ (S.marked st.piece : Set ℂ)) :=
    (hW.isOpen _).sdiff (S.marked st.piece).finite_toSet.isClosed
  obtain ⟨σ, hσ0, hσT, hσv⟩ : ∃ σ : ℝ, 0 < σ ∧ σ < S.hitTime st - τ ∧ σ * ‖st.vel‖ < ε₁ / 2 := by
    obtain ⟨σ, h1, h2, h3⟩ := exists_small_time (sub_pos.2 hτT) (half_pos hε₁) st.vel
    refine ⟨σ, h1, h2, ?_⟩
    rwa [norm_smul, Real.norm_eq_abs, abs_of_pos h1] at h3
  have hKc : IsCompact ((fun t : ℝ => st.pos + t • st.vel) '' Icc τ (S.hitTime st - σ)) :=
    isCompact_Icc.image (by fun_prop)
  have hKU : (fun t : ℝ => st.pos + t • st.vel) '' Icc τ (S.hitTime st - σ) ⊆
      S.piece st.piece \ (S.marked st.piece : Set ℂ) := by
    rintro _ ⟨t, ⟨ht1, ht2⟩, rfl⟩
    exact ⟨mem_piece_of_lt_hitTime st (by linarith) (by linarith),
      fun hm => hav _ hm t ⟨by linarith, by linarith⟩ rfl⟩
  obtain ⟨ε₂, hε₂, hthick⟩ := hKc.exists_thickening_subset_open hUopen hKU
  have hna : 0 < |(st.vel / (e.2 - e.1)).im| := abs_pos.2 ha
  have hdn : 0 < ‖e.2 - e.1‖ := norm_pos_iff.2 hd0
  refine ⟨min ε₀ (min ε₂ (min (ε₁ / 2) (σ * (‖e.2 - e.1‖ * |(st.vel / (e.2 - e.1)).im|)))),
    lt_min hε₀ (lt_min hε₂ (lt_min (half_pos hε₁) (by positivity))), fun w hwW hw => ?_⟩
  have hw0 : ‖w‖ < ε₀ := lt_of_lt_of_le hw (min_le_left _ _)
  have hw2 : ‖w‖ < ε₂ := lt_of_lt_of_le hw ((min_le_right _ _).trans (min_le_left _ _))
  have hw1 : ‖w‖ < ε₁ / 2 :=
    lt_of_lt_of_le hw ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hw3 : ‖w‖ < σ * (‖e.2 - e.1‖ * |(st.vel / (e.2 - e.1)).im|) :=
    lt_of_lt_of_le hw ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  obtain ⟨lam, hlamdef⟩ :
      ∃ lam : ℝ, lam = -((w / (e.2 - e.1)).im / (st.vel / (e.2 - e.1)).im) := ⟨_, rfl⟩
  have hlama : lam * (st.vel / (e.2 - e.1)).im = -(w / (e.2 - e.1)).im := by
    rw [hlamdef, neg_mul, div_mul_cancel₀ _ ha]
  have hlam : |lam| < σ := by
    rw [hlamdef, abs_neg, abs_div, div_lt_iff₀ hna]
    calc |(w / (e.2 - e.1)).im| ≤ ‖w / (e.2 - e.1)‖ := Complex.abs_im_le_norm _
      _ = ‖w‖ / ‖e.2 - e.1‖ := norm_div _ _
      _ < σ * |(st.vel / (e.2 - e.1)).im| := by
        rw [div_lt_iff₀ hdn]; linarith
  have hnear : ∀ t, S.hitTime st - σ < t → t ≤ S.hitTime st + lam →
      ‖w + (t - S.hitTime st) • st.vel‖ < ε₁ := by
    intro t ht1 ht2
    have habs : |t - S.hitTime st| < σ := abs_lt.2 ⟨by linarith, by linarith [(abs_lt.1 hlam).2]⟩
    calc ‖w + (t - S.hitTime st) • st.vel‖ ≤ ‖w‖ + ‖(t - S.hitTime st) • st.vel‖ :=
          norm_add_le _ _
      _ = ‖w‖ + |t - S.hitTime st| * ‖st.vel‖ := by rw [norm_smul, Real.norm_eq_abs]
      _ < ε₁ := by
        have := mul_le_mul_of_nonneg_right habs.le (norm_nonneg st.vel)
        linarith
  have hpt : ∀ t : ℝ, st.pos + w + t • st.vel =
      S.hitPoint st + (w + (t - S.hitTime st) • st.vel) := by
    intro t; rw [hitPoint_eq, sub_smul]; abel
  have him : ∀ t : ℝ, ((w + (t - S.hitTime st) • st.vel) / (e.2 - e.1)).im =
      (w / (e.2 - e.1)).im + (t - S.hitTime st) * (st.vel / (e.2 - e.1)).im := by
    intro t; rw [add_div, Complex.add_im, im_smul_div]
  have hin : ∀ t, 0 < t → t < S.hitTime st + lam →
      st.pos + w + t • st.vel ∈ S.piece st.piece ∧
        st.pos + w + t • st.vel ∉ S.marked st.piece := by
    intro t ht0 ht
    rcases le_or_gt t τ with h1 | h1
    · exact hcol w hwW hw0 t ht0 h1
    rcases le_or_gt t (S.hitTime st - σ) with h2 | h2
    · have hmem : st.pos + w + t • st.vel ∈ Metric.thickening ε₂
          ((fun t : ℝ => st.pos + t • st.vel) '' Icc τ (S.hitTime st - σ)) := by
        rw [Metric.mem_thickening_iff]
        refine ⟨st.pos + t • st.vel, ⟨t, ⟨h1.le, h2⟩, rfl⟩, ?_⟩
        have : st.pos + w + t • st.vel - (st.pos + t • st.vel) = w := by abel
        rw [dist_eq_norm, this]
        exact hw2
      exact hthick hmem
    · rw [hpt t]
      refine (hball _ (hnear t h2 ht.le)).1 ?_
      rw [him]
      have h3 : (w / (e.2 - e.1)).im = -(lam * (st.vel / (e.2 - e.1)).im) := by linarith
      have h4 : 0 < (st.vel / (e.2 - e.1)).im ^ 2 := by positivity
      rw [h3]
      nlinarith [mul_pos (show 0 < S.hitTime st + lam - t by linarith) h4]
  have hout : st.pos + w + (S.hitTime st + lam) • st.vel ∈ openSegment ℝ e.1 e.2 := by
    rw [hpt]
    refine (hball _ (hnear _ (by linarith [(abs_lt.1 hlam).1]) le_rfl)).2 ?_
    rw [him, add_sub_cancel_left, hlama, add_neg_cancel]
  have hTl : 0 < S.hitTime st + lam := by linarith [(abs_lt.1 hlam).1]
  have hhit : S.hitTime (st.disp w) = S.hitTime st + lam :=
    hitTime_eq_of hW (st.disp w) hv hTl (fun t ht0 ht => (hin t ht0 ht).1)
      (not_mem_piece_of_mem_segment hW he (openSegment_subset_segment ℝ _ _ hout))
  refine ⟨by rw [hhit, hlamdef]; ring, ?_, ?_, by rw [hhit]; exact hTl⟩
  · intro m hm s hs heq
    rw [hhit] at hs
    rcases hs.2.lt_or_eq with h | h
    · exact (hin s hs.1 h).2 (by rw [← heq] at hm; exact hm)
    · rw [h] at heq
      refine not_mem_piece_of_mem_segment hW he (openSegment_subset_segment ℝ _ _ hout) ?_
      have : (st.disp w).pos + (S.hitTime st + lam) • (st.disp w).vel ∈ S.piece st.piece := by
        rw [heq]; exact hW.marked_subset _ hm
      exact this
  · rw [hitPoint_eq, hhit]
    exact hout

/-- **Stability of a regular hit, interior base point.** -/
lemma perturb_interiorG (hW : S.WellFormed) (st : State ι) (hv : st.vel ≠ 0)
    (hmem : st.pos ∈ S.piece st.piece) (hnm : st.pos ∉ S.marked st.piece)
    {e : ℂ × ℂ} (he : e ∈ S.sides st.piece) (hp : S.hitPoint st ∈ openSegment ℝ e.1 e.2)
    (hav : S.AvoidsMarked st) :
    ∃ ε > 0, ∀ w : ℂ, ‖w‖ < ε →
      (st.pos + w ∈ S.piece st.piece ∧ st.pos + w ∉ S.marked st.piece) ∧
      S.hitTime (st.disp w) =
        S.hitTime st - (w / (e.2 - e.1)).im / (st.vel / (e.2 - e.1)).im ∧
      S.AvoidsMarked (st.disp w) ∧
      S.hitPoint (st.disp w) ∈ openSegment ℝ e.1 e.2 ∧ 0 < S.hitTime (st.disp w) := by
  have hUopen : IsOpen (S.piece st.piece \ (S.marked st.piece : Set ℂ)) :=
    (hW.isOpen _).sdiff (S.marked st.piece).finite_toSet.isClosed
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.1 hUopen st.pos ⟨hmem, hnm⟩
  have hT := hitTime_pos_of_mem hW st hv hmem
  obtain ⟨τ, hτ0, hτT, hτρ⟩ := exists_small_time hT (half_pos hρ) st.vel
  have hcol : ∀ w ∈ (Set.univ : Set ℂ), ‖w‖ < ρ / 2 → ∀ t, 0 < t → t ≤ τ →
      st.pos + w + t • st.vel ∈ S.piece st.piece ∧
        st.pos + w + t • st.vel ∉ S.marked st.piece := by
    intro w _ hw t ht0 ht
    refine hball ?_
    rw [Metric.mem_ball, dist_eq_norm, add_assoc, add_sub_cancel_left]
    have h1 : ‖t • st.vel‖ ≤ ‖τ • st.vel‖ := by
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos ht0,
        abs_of_pos hτ0]
      gcongr
    have := norm_add_le w (t • st.vel)
    linarith
  obtain ⟨ε, hε, h⟩ := perturb_coreG hW st hv he hp hav Set.univ hτ0 hτT (half_pos hρ) hcol
  refine ⟨min ε ρ, lt_min hε hρ,
    fun w hw => ⟨?_, h w (Set.mem_univ _) (lt_of_lt_of_le hw (min_le_left _ _))⟩⟩
  refine hball ?_
  rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
  exact lt_of_lt_of_le hw (min_le_right _ _)

/-- **Stability of a regular hit, base point on a side.** The displacement is along the side. -/
lemma perturb_entryG (hW : S.WellFormed) (st : State ι) (hv : st.vel ≠ 0)
    {e₀ : ℂ × ℂ} (he₀ : e₀ ∈ S.sides st.piece) (hp₀ : st.pos ∈ openSegment ℝ e₀.1 e₀.2)
    (hT : 0 < S.hitTime st)
    {e : ℂ × ℂ} (he : e ∈ S.sides st.piece) (hp : S.hitPoint st ∈ openSegment ℝ e.1 e.2)
    (hav : S.AvoidsMarked st) :
    ∃ ε > 0, ∀ w : ℂ, (w / (e₀.2 - e₀.1)).im = 0 → ‖w‖ < ε →
      st.pos + w ∈ openSegment ℝ e₀.1 e₀.2 ∧
      S.hitTime (st.disp w) =
        S.hitTime st - (w / (e.2 - e.1)).im / (st.vel / (e.2 - e.1)).im ∧
      S.AvoidsMarked (st.disp w) ∧
      S.hitPoint (st.disp w) ∈ openSegment ℝ e.1 e.2 ∧ 0 < S.hitTime (st.disp w) := by
  obtain ⟨hne, ρ, hρ, hball⟩ := enter_ball hW st hT he₀ hp₀
  obtain ⟨τ, hτ0, hτT, hτρ⟩ := exists_small_time hT (half_pos hρ) st.vel
  have hcol : ∀ w ∈ {w : ℂ | (w / (e₀.2 - e₀.1)).im = 0}, ‖w‖ < ρ / 2 → ∀ t, 0 < t → t ≤ τ →
      st.pos + w + t • st.vel ∈ S.piece st.piece ∧
        st.pos + w + t • st.vel ∉ S.marked st.piece := by
    intro w hwW hw t ht0 ht
    rw [add_assoc]
    refine (hball _ ?_).1 ?_
    · have h1 : ‖t • st.vel‖ ≤ ‖τ • st.vel‖ := by
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos ht0,
          abs_of_pos hτ0]
        gcongr
      have := norm_add_le w (t • st.vel)
      linarith
    · rw [add_div, Complex.add_im, hwW, zero_add, im_smul_div]
      have : 0 < (st.vel / (e₀.2 - e₀.1)).im ^ 2 := by positivity
      nlinarith [mul_pos ht0 this]
  obtain ⟨ε, hε, h⟩ := perturb_coreG hW st hv he hp hav _ hτ0 hτT (half_pos hρ) hcol
  exact ⟨min ε ρ, lt_min hε hρ, fun w hw0 hw =>
    ⟨(hball w (lt_of_lt_of_le hw (min_le_right _ _))).2 hw0,
      h w hw0 (lt_of_lt_of_le hw (min_le_left _ _))⟩⟩

/-- **the piece lies on the same bank along the whole open side**: if the trajectory of velocity `v`
runs into the piece from one point of the open part of a side, it does from every point -/
theorem hitTime_pos_along (hW : S.WellFormed) (st : State ι) (hT : 0 < S.hitTime st) {e : ℂ × ℂ}
    (he : e ∈ S.sides st.piece) (hp : st.pos ∈ openSegment ℝ e.1 e.2) {q : ℂ}
    (hq : q ∈ openSegment ℝ e.1 e.2) : 0 < S.hitTime (⟨st.piece, q, st.vel⟩ : State ι) := by
  obtain ⟨hne, -⟩ := enter_ball hW st hT he hp
  have hv : st.vel ≠ 0 := fun h0 => hne (by rw [h0, zero_div]; rfl)
  have hd : e.2 - e.1 ≠ 0 := sub_ne_zero.2 (hW.side_ne _ e he).symm
  -- the condition is locally constant along the side
  have hloc : ∀ p ∈ openSegment ℝ e.1 e.2, ∃ ε > 0, ∀ w w' : ℂ, ‖w‖ < ε → ‖w'‖ < ε →
      (w / (e.2 - e.1)).im = 0 → (w' / (e.2 - e.1)).im = 0 →
      0 < S.hitTime (⟨st.piece, p + w, st.vel⟩ : State ι) →
        0 < S.hitTime (⟨st.piece, p + w', st.vel⟩ : State ι) := by
    intro p hp'
    obtain ⟨ε, hε, hball⟩ := exists_half hW he hp'
    refine ⟨ε / 2, half_pos hε, fun w w' hw hw' h0 h0' hpos => ?_⟩
    obtain ⟨s, hs0, hsT, hsε⟩ := exists_small_time hpos (half_pos hε) st.vel
    have hin := mem_piece_of_lt_hitTime (S := S) (⟨st.piece, p + w, st.vel⟩ : State ι) hs0 hsT
    refine hs0.trans_le (le_hitTime hW (⟨st.piece, p + w', st.vel⟩ : State ι) hv fun t ht0 ht => ?_)
    have h1 : ‖t • st.vel‖ ≤ ‖s • st.vel‖ := by
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos ht0, abs_of_pos hs0]
      gcongr
    have h2 := (hball (w + s • st.vel) ((norm_add_le _ _).trans_lt (by linarith))).2.2
      (w' + t • st.vel) ((norm_add_le _ _).trans_lt (by linarith)) (by
        rw [add_div, add_div, Complex.add_im, Complex.add_im, h0, h0', im_smul_div, im_smul_div,
          zero_add, zero_add]
        have : 0 < (st.vel / (e.2 - e.1)).im ^ 2 := by positivity
        nlinarith [mul_pos (mul_pos hs0 ht0) this]) (by rw [← add_assoc]; exact hin)
    show p + w' + t • st.vel ∈ _
    rw [add_assoc]; exact h2
  set F : ℝ → State ι := fun θ => ⟨st.piece, e.1 + θ • (e.2 - e.1), st.vel⟩ with hF
  have hmem : ∀ θ ∈ Ioo (0 : ℝ) 1, e.1 + θ • (e.2 - e.1) ∈ openSegment ℝ e.1 e.2 := fun θ hθ => by
    rw [openSegment_eq_image']; exact ⟨θ, hθ, rfl⟩
  have hlocθ : ∀ θ ∈ Ioo (0 : ℝ) 1, ∃ δ > 0, ∀ a b : ℝ, |a - θ| < δ → |b - θ| < δ →
      0 < S.hitTime (F a) → 0 < S.hitTime (F b) := by
    intro θ hθ
    obtain ⟨ε, hε, h⟩ := hloc _ (hmem θ hθ)
    have hdn := norm_pos_iff.2 hd
    refine ⟨ε / ‖e.2 - e.1‖, by positivity, fun a b ha hb hpos => ?_⟩
    have key : ∀ a : ℝ, F a = ⟨st.piece, e.1 + θ • (e.2 - e.1) + (a - θ) • (e.2 - e.1), st.vel⟩ :=
      fun a => State.ext rfl (by simp only [hF]; module) rfl
    have hn : ∀ a : ℝ, |a - θ| < ε / ‖e.2 - e.1‖ → ‖(a - θ) • (e.2 - e.1)‖ < ε := fun a ha => by
      rw [norm_smul, Real.norm_eq_abs]; exact (lt_div_iff₀ hdn).1 ha
    have hi : ∀ a : ℝ, (((a - θ) • (e.2 - e.1)) / (e.2 - e.1)).im = 0 := fun a => by
      rw [im_smul_div, div_self hd]; simp
    rw [key] at hpos ⊢
    exact h _ _ (hn a ha) (hn b hb) (hi a) (hi b) hpos
  have hopen : IsOpen {θ : ℝ | θ ∈ Ioo (0 : ℝ) 1 ∧ 0 < S.hitTime (F θ)} := by
    refine Metric.isOpen_iff.2 fun θ hθ => ?_
    obtain ⟨δ, hδ, h⟩ := hlocθ θ hθ.1
    obtain ⟨δ', hδ', h'⟩ := Metric.isOpen_iff.1 isOpen_Ioo θ hθ.1
    refine ⟨min δ δ', lt_min hδ hδ', fun a ha => ⟨h' (ball_subset_ball (min_le_right _ _) ha), ?_⟩⟩
    refine h θ a (by simpa using hδ) ?_ hθ.2
    have := ball_subset_ball (min_le_left δ δ') ha
    rwa [Metric.mem_ball, Real.dist_eq] at this
  rw [openSegment_eq_image'] at hp hq
  obtain ⟨θ, hθ, hθe⟩ := hp
  obtain ⟨θ', hθ', rfl⟩ := hq
  have hst : F θ = st := State.ext rfl hθe rfl
  have hsub := (isPreconnected_Ioo (a := (0 : ℝ)) (b := 1)).subset_of_closure_inter_subset hopen
    ⟨θ, hθ, hθ, by rw [hst]; exact hT⟩ (by
      rintro a ⟨hac, ha⟩
      obtain ⟨δ, hδ, h⟩ := hlocθ a ha
      obtain ⟨b, hb, hab⟩ := Metric.mem_closure_iff.1 hac δ hδ
      refine ⟨ha, h b a ?_ (by simpa using hδ) hb.2⟩
      rwa [Real.dist_eq, abs_sub_comm] at hab)
  exact (hsub hθ').2

end PolySystem

end RationalBilliards
