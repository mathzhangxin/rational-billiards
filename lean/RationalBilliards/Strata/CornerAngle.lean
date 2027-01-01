/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Strata.PolygonalArea
import Mathlib.Analysis.SpecialFunctions.PolarCoord

/-!
# The angle at a corner, read from areas

`IsDoubleZeroSurface` and `IsDZ` read the angle `Θ` at a vertex from the area `Θ ε² / 2` of the
pieces in small discs about its corners.  Here:

* `volume_sector`: a piece meets a small disc about a boundary point in the area `α ε² / 2`, `α` the
  angle of its sector;
* `cornerClass_eq_fibre`: the vertex classes of the polygonal system are the fibres of the
  projection to the surface;
* `totAng_of_area`: so the angle read from areas is the angle of the surface.
-/

open Set Filter Topology Metric Function MeasureTheory
open scoped ENNReal

namespace RationalBilliards
namespace Sat18

open PolySystem

/-- (D) an open circular sector at the origin -/
noncomputable def Wedge (ε a b : ℝ) : Set ℂ :=
    (fun p : ℝ × ℝ => pol p.1 p.2) '' (Ioo 0 ε ×ˢ Ioo a b)

lemma polarCoord_symm_eq (p : ℝ × ℝ) : Complex.polarCoord.symm p = pol p.1 p.2 := by
  rw [Complex.polarCoord_symm_apply, pol, Complex.exp_mul_I]; push_cast; rfl

/-- the area of a sector symmetric to the positive axis -/
lemma volume_wedge_symm {ε α : ℝ} (hε : 0 < ε) (hα' : α < 2 * Real.pi) :
    volume (Wedge ε (-(α / 2)) (α / 2)) = ENNReal.ofReal (α * ε ^ 2 / 2) := by
  have hsub : Ioo 0 ε ×ˢ Ioo (-(α / 2)) (α / 2) ⊆ polarCoord.target := by
    rintro ⟨r, θ⟩ ⟨h1, h2⟩
    exact ⟨h1.1, by linarith [h2.1], by linarith [h2.2]⟩
  have hinj : InjOn (fun p : ℝ × ℝ => pol p.1 p.2) polarCoord.target := by
    intro p hp q hq h
    have h : pol p.1 p.2 = pol q.1 q.2 := h
    rw [← polarCoord_symm_eq, ← polarCoord_symm_eq] at h
    exact Complex.polarCoord.symm.injOn hp hq h
  have hW : MeasurableSet (Wedge ε (-(α / 2)) (α / 2)) := by
    refine IsOpen.measurableSet ?_
    have : Wedge ε (-(α / 2)) (α / 2) =
        Complex.polarCoord.symm '' (Ioo 0 ε ×ˢ Ioo (-(α / 2)) (α / 2)) :=
      image_congr fun p _ => (polarCoord_symm_eq p).symm
    rw [this]
    exact Complex.polarCoord.symm.isOpen_image_of_subset_source (isOpen_Ioo.prod isOpen_Ioo) hsub
  have h1 := Complex.lintegral_comp_polarCoord_symm
    ((Wedge ε (-(α / 2)) (α / 2)).indicator fun _ => (1 : ℝ≥0∞))
  rw [lintegral_indicator hW, setLIntegral_one] at h1
  rw [← h1]
  have h2 : ∀ p ∈ polarCoord.target, ENNReal.ofReal p.1 •
      (Wedge ε (-(α / 2)) (α / 2)).indicator (fun _ => (1 : ℝ≥0∞)) (Complex.polarCoord.symm p) =
      (Ioo 0 ε ×ˢ Ioo (-(α / 2)) (α / 2)).indicator (fun p => ENNReal.ofReal p.1) p := by
    intro p hp
    have h3 : Complex.polarCoord.symm p ∈ Wedge ε (-(α / 2)) (α / 2) ↔
        p ∈ Ioo 0 ε ×ˢ Ioo (-(α / 2)) (α / 2) := by
      rw [polarCoord_symm_eq]
      exact ⟨fun ⟨q, hq, h⟩ => hinj (hsub hq) hp h ▸ hq, fun h => ⟨p, h, rfl⟩⟩
    by_cases h4 : p ∈ Ioo 0 ε ×ˢ Ioo (-(α / 2)) (α / 2)
    · rw [indicator_of_mem h4, indicator_of_mem (h3.2 h4), smul_eq_mul, mul_one]
    · rw [indicator_of_notMem h4, indicator_of_notMem (fun h => h4 (h3.1 h)), smul_zero]
  rw [setLIntegral_congr_fun polarCoord.open_target.measurableSet h2,
    lintegral_indicator (measurableSet_Ioo.prod measurableSet_Ioo),
    Measure.restrict_restrict (measurableSet_Ioo.prod measurableSet_Ioo), inter_eq_left.2 hsub,
    Measure.volume_eq_prod, ← Measure.prod_restrict, lintegral_prod _ (by fun_prop)]
  simp only [lintegral_const, Measure.restrict_apply MeasurableSet.univ, univ_inter,
    Real.volume_Ioo]
  rw [lintegral_mul_const _ (by fun_prop), ← ofReal_integral_eq_lintegral_ofReal]
  · rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hε.le, integral_id,
      ← ENNReal.ofReal_mul (by rw [zero_pow two_ne_zero, sub_zero]; positivity)]
    congr 1; ring
  · exact (continuous_id.integrableOn_Icc (a := (0 : ℝ)) (b := ε)).mono_set Ioo_subset_Icc_self
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr using hr.1.le

/-- the area of a sector -/
lemma volume_wedge {ε a α : ℝ} (hε : 0 < ε) (hα' : α < 2 * Real.pi) :
    volume (Wedge ε a (a + α)) = ENNReal.ofReal (α * ε ^ 2 / 2) := by
  let c : Circle := Circle.exp (a + α / 2)
  have h1 : Wedge ε a (a + α) = rotation c '' Wedge ε (-(α / 2)) (α / 2) := by
    have h2 : ∀ r θ, rotation c (pol r θ) = pol r (θ + (a + α / 2)) := fun r θ => by
      rw [rotation_apply, Circle.coe_exp, pol, pol, mul_left_comm, ← Complex.exp_add]
      congr 2; push_cast; ring
    ext z
    constructor
    · rintro ⟨⟨r, θ⟩, ⟨h3, h4⟩, rfl⟩
      refine ⟨pol r (θ - (a + α / 2)), ⟨(r, θ - (a + α / 2)), ⟨h3, ?_, ?_⟩, rfl⟩, ?_⟩
      · dsimp only; linarith [h4.1]
      · dsimp only; linarith [h4.2]
      · rw [h2]; dsimp only; congr 1; ring
    · rintro ⟨_, ⟨⟨r, θ⟩, ⟨h3, h4⟩, rfl⟩, rfl⟩
      refine ⟨(r, θ + (a + α / 2)), ⟨h3, ?_, ?_⟩, (h2 r θ).symm⟩
      · dsimp only; linarith [h4.1]
      · dsimp only; linarith [h4.2]
  rw [h1, ← volume_wedge_symm hε hα']
  have h3 := (rotation c).measurePreserving.measure_preimage_emb
    (rotation c).toHomeomorph.measurableEmbedding (rotation c '' Wedge ε (-(α / 2)) (α / 2))
  rw [preimage_image_eq _ (rotation c).injective] at h3
  exact h3.symm

variable {ι : Type} {S : PolySystem ι}

section Area

variable (hS : S.IsTranslationSurface) (hU : S.SimpleCorners)

/-- **the area of a piece near a boundary point** is `α ε² / 2`, `α` the angle -/
lemma volume_sector {b : Fr S} {ε : ℝ} (hε : 0 < ε) (hg : Good hS hU b ε) :
    (volume (S.piece b.1.1 ∩ ball b.1.2 ε)).toReal = ang hS hU b * ε ^ 2 / 2 := by
  obtain ⟨β, hβ⟩ := exists_ang hS hU b
  obtain ⟨h1, h2, h3, h4, -⟩ := data_spec hS hU b
  have hO := hS.wellFormed.isOpen b.1.1
  have hnf : ∀ {e : ℂ × ℂ} {z : ℂ}, e ∈ S.sides b.1.1 → z ∈ openSegment ℝ e.1 e.2 →
      z ∉ S.piece b.1.1 := fun he hz hc => by
    have := segment_sub_frontier hS.wellFormed he (openSegment_subset_segment ℝ _ _ hz)
    rw [hO.frontier_eq] at this; exact this.2 hc
  have key : S.piece b.1.1 ∩ ball b.1.2 ε = (fun z => b.1.2 + z) '' Wedge ε β (β + ang hS hU b) :=
      by
    ext z
    constructor
    · rintro ⟨hz, hzε⟩
      rw [mem_ball_iff_norm] at hzε
      obtain ⟨θ, hθ, h5⟩ := exists_angle_of_near hS hU hg hβ (subset_closure hz) hzε
      have h0 : 0 < ‖z - b.1.2‖ := by
        rw [norm_pos_iff, sub_ne_zero]
        rintro rfl
        have := b.2
        rw [hO.frontier_eq] at this; exact this.2 hz
      obtain ⟨-, -, a3, a4⟩ := hg β hβ _ ⟨h0, hzε⟩
      refine ⟨pol ‖z - b.1.2‖ θ, ⟨(_, θ), ⟨⟨h0, hzε⟩, lt_of_le_of_ne hθ.1 fun h => ?_,
        lt_of_le_of_ne hθ.2 fun h => ?_⟩, rfl⟩, h5.symm⟩
      · rw [h] at a3; exact hnf h1.1 (h5 ▸ a3) hz
      · rw [← h] at a4; exact hnf h2.1 (h5 ▸ a4) hz
    · rintro ⟨_, ⟨⟨r, θ⟩, ⟨hr, hθ⟩, rfl⟩, rfl⟩
      refine ⟨(hg β hβ r hr).1 θ hθ, ?_⟩
      rw [mem_ball_iff_norm, add_sub_cancel_left, norm_pol hr.1.le]; exact hr.2
  rw [key, image_add_left, measure_preimage_add, volume_wedge hε h4,
    ENNReal.toReal_ofReal (by positivity)]

/-! ### Vertex classes -/

/-- a side at a corner starts or ends there -/
lemma eq_or_eq_of_vert {a : Fr S} (ha : a ∈ Vert S) {e : ℂ × ℂ} (he : e ∈ S.sides a.1.1)
    (h : a.1.2 ∈ segment ℝ e.1 e.2) (hS : S.IsTranslationSurface) : a.1.2 = e.1 ∨ a.1.2 = e.2 := by
  by_contra hc
  rw [not_or] at hc
  exact not_vert_of_openSegment hS he
    (mem_openSegment_of_ne_left_right (Ne.symm hc.1) (Ne.symm hc.2) h) ha

lemma cornerStep_rot {a : Fr S} (ha : a ∈ Vert S) : S.CornerStep a.1 (rot hS hU a).1 :=
  ⟨sIn hS hU a, (data_spec hS hU a).2.1.1,
    eq_or_eq_of_vert ha (data_spec hS hU a).2.1.1 (data_spec hS hU a).2.1.2.1 hS, rfl⟩

include hS hU in
lemma cornerSet_eq : S.cornerSet = Subtype.val '' Vert S := by
  ext v
  constructor
  · rintro ⟨e, he, h | h⟩
    · exact ⟨⟨v, segment_sub_frontier hS.wellFormed he (h ▸ left_mem_segment ℝ _ _)⟩,
        ⟨e, he, h⟩, rfl⟩
    · obtain ⟨g, hg, h2⟩ := exists_start hS hU he
      exact ⟨⟨v, segment_sub_frontier hS.wellFormed he (h ▸ right_mem_segment ℝ _ _)⟩,
        ⟨g, hg, h.trans h2.symm⟩, rfl⟩
  · rintro ⟨a, ⟨e, he, h⟩, rfl⟩; exact ⟨e, he, Or.inl h⟩

variable [Finite ι]

include hS hU in
/-- **the vertex classes are the fibres of the projection** -/
theorem cornerClass_eq_fibre {a : Fr S} (ha : a ∈ Vert S) :
    S.cornerClass a.1 = Subtype.val '' {b : Fr S | prj (ofFr b) = prj (ofFr a)} := by
  classical
  let F : ι × ℂ → Option (Surf S) := fun v =>
    if h : v.2 ∈ frontier (S.piece v.1) then some (prj (ofFr ⟨v, h⟩)) else none
  have hF : ∀ b : Fr S, F b.1 = some (prj (ofFr b)) := fun b => dite_eq_left b.2
  have h1 : ∀ v w, Relation.EqvGen S.CornerStep v w → F v = F w := by
    intro v w h
    induction h with
    | rel v w h =>
      obtain ⟨e, he, h1, rfl⟩ := h
      have h2 : GStep S v (S.next v.1 e, v.2 + S.shift v.1 e) := by
        refine ⟨e, he, ?_, rfl⟩
        rcases h1 with h1 | h1
        · rw [h1]; exact left_mem_segment ℝ _ _
        · rw [h1]; exact right_mem_segment ℝ _ _
      obtain ⟨h3, h4⟩ := mem_frontier_of_gstep hS h2
      rw [hF ⟨v, h3⟩, hF ⟨_, h4⟩]
      exact congrArg some (mk_eq_of_gstep (p := ofFr ⟨v, h3⟩) (q := ofFr ⟨_, h4⟩) h2)
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
  ext w
  constructor
  · intro hw
    have h2 := h1 _ _ hw
    rw [hF] at h2
    by_cases h3 : w.2 ∈ frontier (S.piece w.1)
    · rw [hF ⟨w, h3⟩] at h2
      exact ⟨⟨w, h3⟩, (Option.some_injective _ h2).symm, rfl⟩
    · have : F w = none := dite_eq_right h3
      rw [this] at h2; exact absurd h2 (by simp)
  · rintro ⟨b, hb, rfl⟩
    obtain ⟨c, ⟨l, rfl⟩, h2⟩ := (mem_orb_iff hS hU).1 hb
    obtain rfl := (Subtype.ext (congrArg pv h2) : (rot hS hU)^[l] a = b)
    clear hb h2
    have h3 : ∀ l, (rot hS hU)^[l] a ∈ Vert S ∧
        Relation.EqvGen S.CornerStep a.1 ((rot hS hU)^[l] a).1 := fun l => by
      induction l with
      | zero => exact ⟨ha, .refl _⟩
      | succ l ih =>
        rw [iterate_succ_apply']
        exact ⟨rot_mem_vert hS hU ih.1, .trans _ _ _ ih.2 (.rel _ _ (cornerStep_rot hS hU ih.1))⟩
    exact (h3 l).2

/-- **the angle read from areas is the angle of the surface** -/
theorem totAng_of_area {a : Fr S} (ha : a ∈ Vert S) {Θ : ℝ} (h : ∃ ε₀ > 0, ∀ ε, 0 < ε → ε < ε₀ →
      ∑ᶠ w ∈ S.cornerClass a.1, (volume (S.piece w.1 ∩ ball w.2 ε)).toReal = Θ * ε ^ 2 / 2) :
    totAng hS hU (prj (ofFr a)) = Θ := by
  obtain ⟨ε₀, hε₀, h⟩ := h
  obtain ⟨ρ, hρ, hg, -⟩ := exists_radius hS hU a
  have hε : 0 < min (ε₀ / 2) ρ := lt_min (half_pos hε₀) hρ
  have h1 := h _ hε ((min_le_left _ _).trans_lt (half_lt_self hε₀))
  rw [cornerClass_eq_fibre hS hU ha, finsum_mem_image Subtype.val_injective.injOn] at h1
  set ε := min (ε₀ / 2) ρ
  have h2 : ∀ b ∈ {b : Fr S | prj (ofFr b) = prj (ofFr a)},
      (volume (S.piece b.1.1 ∩ ball b.1.2 ε)).toReal = ang hS hU b * (ε ^ 2 / 2) := by
    intro b hb
    obtain ⟨c, hc, h2⟩ := (mem_orb_iff hS hU).1 hb
    obtain rfl := (Subtype.ext (congrArg pv h2) : c = b)
    rw [volume_sector hS hU hε ((hg c hc).mono ((min_le_right _ _).trans (by linarith)))]
    ring
  rw [finsum_mem_congr rfl h2] at h1
  have h4 := finsum_mem_mul (fun b => ang hS hU b) (ε ^ 2 / 2)
    (s := {b : Fr S | prj (ofFr b) = prj (ofFr a)})
  rw [← h4] at h1
  have h3 : totAng hS hU (prj (ofFr a)) * (ε ^ 2 / 2) = Θ * (ε ^ 2 / 2) := by
    rw [totAng, h1]; ring
  exact mul_right_cancel₀ (by positivity) h3

end Area

end Sat18
end RationalBilliards
