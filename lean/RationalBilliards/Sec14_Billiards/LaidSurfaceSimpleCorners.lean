/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec14_Billiards.LaidSurfaceFamilies
import RationalBilliards.Strata.TrajectoriesAreGeodesics

/-!
# Every polygonal surface with simple corners is glued from its pieces

The instances of `Laid`: a polygonal translation surface without slits and with simple corners
(`Sat18.GeoSys`), with the corners and the marked points of the flow as marked points
(`GeoSys.Marks`), is the surface of the translation structure `Marks.ts` of
`Strata/TrajectoriesAreGeodesics.lean`:

* **`laid_of_marks : Laid S K.ts 1`**.

For domains with slits the surface is not constructed here.
-/

open Set Filter Topology Metric Dynamics Function
open scoped Manifold

namespace RationalBilliards
namespace Sat18Cnt

open PolySystem Sat18 GeoSys

section Mono

variable {S₀ : Type} [TopologicalSpace S₀] [T2Space S₀] [CompactSpace S₀] [ConnectedSpace S₀]
  [bc : ChartedSpace ℂ S₀] [IsManifold 𝓘(ℝ, ℂ) ((⊤ : ℕ∞) : WithTop ℕ∞) S₀] {m : ℕ}
  {p₀ : Fin m → S₀} {κ : Fin m → ℕ} {α : TranslationStructure S₀ p₀ κ} {s : ℝ}

/-- a function that is the inverse of a flat chart near a point is flat there -/
lemma geoAt_of_chart {e : OpenPartialHomeomorph S₀ ℂ} (he : FlatChart α e) {D : ℂ → S₀} {w c : ℂ}
    (h : ∀ᶠ z in 𝓝 w, D z ∈ e.source ∧ e (D z) = z - c) (v : ℂ) :
    GeoAt α (fun t : ℝ => D (w + t • v)) ((1 : ℝ) • v) 0 := by
  have h0 : ContinuousAt (fun t : ℝ => w + t • v) 0 := by fun_prop
  have h1 : ∀ᶠ t : ℝ in 𝓝 0, D (w + t • v) ∈ e.source ∧ e (D (w + t • v)) = w + t • v - c :=
    by
    have h2 : ∀ᶠ z in 𝓝 ((fun t : ℝ => w + t • v) 0), D z ∈ e.source ∧ e (D z) = z - c := by
      simpa only [zero_smul, add_zero] using h
    exact h0.eventually h2
  refine geo_of_line (γ := fun t : ℝ => D (w + t • v)) he h1.self_of_nhds.1 ?_
  filter_upwards [h1] with t ht
  refine ⟨ht.1, ?_⟩
  rw [ht.2, h1.self_of_nhds.2]
  simp only [Complex.real_smul]; push_cast; ring

end Mono

variable {ι : Type} {S : PolySystem ι} {H : GeoSys S} {m : ℕ} {p₀ : Fin m → H.Space} {κ : Fin m → ℕ}

open Classical in
/-- (D) the projection of the closed pieces to the surface -/
noncomputable def ptMap (H : GeoSys S) (i : ι) (z : ℂ) : H.Space :=
  if h : z ∈ closure (S.piece i) then H.pt i z h else Classical.arbitrary _

lemma ptMap_eq {i : ι} {z : ℂ} (h : z ∈ closure (S.piece i)) : ptMap H i z = H.pt i z h := by
  simp only [ptMap, h, ↓reduceDIte]

lemma continuousOn_ptMap (i : ι) : ContinuousOn (ptMap H i) (closure (S.piece i)) := by
  rw [continuousOn_iff_continuous_domRestrict]
  have h3 : Continuous fun z : closure (S.piece i) => H.pt i z z.2 :=
    continuous_mk.comp (continuous_sigmaMk (σ := fun i => closure (S.piece i)))
  exact h3.congr fun z => (ptMap_eq z.2).symm

/-- the flat disk about a point of an open side -/
lemma exists_sideDisc (K : H.Marks p₀ κ) {i : ι} {e : ℂ × ℂ} (he : e ∈ S.sides i) {p : ℂ}
    (hp : p ∈ openSegment ℝ e.1 e.2) {u : ℂ} (hu : (u / (e.2 - e.1)).im < 0) :
    ∃ ε D, SideDisc S K.ts 1 (ptMap H) i e p u ε D ∧ D 0 = ptMap H i p := by
  have hS := H.surf
  have hW := hS.wellFormed
  have hps := openSegment_subset_segment ℝ _ _ hp
  have hpf := H.side_mem_closure he hps
  have hpc : p ∈ closure (S.piece i) := frontier_subset_closure hpf
  set x := H.pt i p hpc with hx
  have hxr : x ∉ range p₀ := by
    rw [K.range_eq]
    rintro (h | h)
    · exact H.side_not_corner he hp hpc h
    · exact H.side_not_obs hpf hpc h
  have he' := hS.glued_mem i e he
  have hp' : p + S.shift i e ∈ openSegment ℝ (e.2 + S.shift i e) (e.1 + S.shift i e) :=
    mem_openSegment_glue (S := S) (i := i) hp
  have hpc' : p + S.shift i e ∈ closure (S.piece (S.next i e)) := frontier_subset_closure
    (H.side_mem_closure he' (openSegment_subset_segment ℝ _ _ hp'))
  have hxe : H.pt (S.next i e) (p + S.shift i e) hpc' = x := (H.pt_glue he hps hpc hpc').symm
  have hfl := H.flatChart_side K.inj K.ord K.reg hxr
  set c := H.sideFlat p₀ x with hc
  have hxs : x ∈ c.source := H.mem_sideFlat hxr
  have n1 := H.sideFlat_near hxr (K.reg x hxr) hpc rfl
  have n2 := H.sideFlat_near hxr (K.reg x hxr) hpc' hxe
  have hc0 : c x = 0 := by
    have := (n1.self_of_nhds hpc).2
    rwa [sub_self] at this
  obtain ⟨r₁, hr₁, b1⟩ := Metric.eventually_nhds_iff_ball.1 n1
  obtain ⟨r₂, hr₂, b2⟩ := Metric.eventually_nhds_iff_ball.1 n2
  obtain ⟨r₃, hr₃, b3⟩ := Metric.isOpen_iff.1 c.open_target 0 (hc0 ▸ c.map_source hxs)
  obtain ⟨r₄, hr₄, b4⟩ := exists_ball_side hW hS.leftOriented he hp
  obtain ⟨r₅, hr₅, b5⟩ := exists_ball_side hW hS.leftOriented he' hp'
  set ε := min r₁ (min r₂ (min r₃ (min r₄ r₅))) with hε
  have l1 : ε ≤ r₁ := min_le_left _ _
  have l2 : ε ≤ r₂ := (min_le_right _ _).trans (min_le_left _ _)
  have l3 : ε ≤ r₃ := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have l4 : ε ≤ r₄ := (min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_left _ _)))
  have l5 : ε ≤ r₅ := (min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_right _ _)))
  refine ⟨ε, c.symm, ⟨he, hp, hu.ne, by positivity, ⟨isOpen_ball, fun w hw v => ?_⟩, ?_, ?_⟩, ?_⟩
  · refine geoAt_of_chart hfl (c := 0) ?_ v
    filter_upwards [isOpen_ball.mem_nhds hw] with z hz
    have h1 := b3 (ball_subset_ball l3 hz)
    exact ⟨c.map_target h1, by rw [c.right_inv h1, sub_zero]⟩
  · intro w hw hneg
    have h1 : 0 < (w / (e.2 - e.1)).im := pos_of_mul_neg_left hneg hu.le
    obtain ⟨a1, a2⟩ := (b4 w (hw.trans_le l4)).1 h1
    have a3 := subset_closure a1
    obtain ⟨a4, a5⟩ := b1 (p + w) (by
      rw [mem_ball_iff_norm, add_sub_cancel_left]; exact hw.trans_le l1) a3
    rw [add_sub_cancel_left] at a5
    exact ⟨a1, a2, by rw [ptMap_eq a3, ← c.left_inv a4]; exact congrArg _ a5.symm⟩
  · intro w hw hpos
    have h1 : (w / (e.2 - e.1)).im < 0 := neg_of_mul_pos_left hpos hu.le
    obtain ⟨a1, a2⟩ := (b5 w (hw.trans_le l5)).1 (by
      show 0 < (w / (e.1 + S.shift i e - (e.2 + S.shift i e))).im
      rw [add_sub_add_right_eq_sub, ← neg_sub e.2 e.1, div_neg, Complex.neg_im]; linarith)
    have a3 := subset_closure a1
    obtain ⟨a4, a5⟩ := b2 (p + S.shift i e + w) (by
      rw [mem_ball_iff_norm, add_sub_cancel_left]; exact hw.trans_le l2) a3
    rw [add_sub_cancel_left] at a5
    exact ⟨a1, a2, by rw [ptMap_eq a3, ← c.left_inv a4]; exact congrArg _ a5.symm⟩
  · rw [ptMap_eq hpc, ← hc0, c.left_inv hxs]

/-- **a polygonal surface without slits and with simple corners is glued from its pieces** -/
noncomputable def laid_of_marks (K : H.Marks p₀ κ) : Laid S K.ts 1 where
  glued := H.surf.isGlued
  pos := one_pos
  Φ := ptMap H
  flat i := by
    refine ⟨(H.surf.wellFormed.isOpen i).sdiff (S.marked i).finite_toSet.isClosed, fun w hw v => ?_⟩
    refine geoAt_of_chart (H.flatChart_piece K.inj K.ord K.reg i) (c := 0) ?_ v
    filter_upwards [((H.surf.wellFormed.isOpen i).sdiff
      (S.marked i).finite_toSet.isClosed).mem_nhds hw] with z hz
    rw [ptMap_eq (subset_closure hz.1)]
    exact ⟨H.mem_pieceFlat hz.1 ((K.piece_notMem hz.1).2 hz.2), by
      rw [H.pieceFlat_pt hz.1, sub_zero]⟩
  inj i j z hz w hw h := by
    rw [ptMap_eq (subset_closure hz.1), ptMap_eq (subset_closure hw.1)] at h
    exact H.pt_eq hz.1 _ h
  side i e he p hp u := by
    rintro ⟨τ, hτ, h⟩
    obtain ⟨ε, D, hD, -⟩ := exists_sideDisc K he hp (u := u) (by
      obtain ⟨r, hr, hb⟩ := exists_ball_side H.surf.wellFormed H.surf.leftOriented he hp
      obtain ⟨t, h0, h1, h2⟩ := exists_small_time hτ hr u
      have h3 := h t h0 h1
      obtain ⟨-, a2, a3⟩ := hb (-(t • u)) (by rwa [norm_neg])
      have him : ((-(t • u)) / (e.2 - e.1)).im = -(t * (u / (e.2 - e.1)).im) := by
        rw [neg_div, Complex.neg_im, im_smul_div]
      rw [him] at a2 a3
      by_contra hcon
      rcases (not_lt.1 hcon).eq_or_lt with h4 | h4
      · exact not_mem_piece_of_mem_segment H.surf.wellFormed he
          (openSegment_subset_segment ℝ _ _ (a3 (by rw [← h4]; simp))) (by
            rw [← sub_eq_add_neg]; exact h3)
      · exact a2 (by have := mul_pos h0 h4; linarith) (by rw [← sub_eq_add_neg]; exact h3))
    exact ⟨ε, D, hD⟩
  corner i q hq := by
    have hqc : q ∈ closure (S.piece i) ∧ ∀ h : q ∈ closure (S.piece i), H.pt i q h ∈ range p₀ := by
      rw [K.range_eq]
      rcases hq with (hq | ⟨e, he, rfl⟩) | ⟨e, he, rfl⟩
      · exact ⟨subset_closure (H.surf.wellFormed.marked_subset i hq), fun h => Or.inr
          ⟨i, q, h, hq, rfl⟩⟩
      · exact ⟨frontier_subset_closure (H.side_mem_closure he (left_mem_segment ℝ _ _)), fun h =>
          Or.inl (H.pt_corner he h)⟩
      · exact ⟨frontier_subset_closure (H.side_mem_closure he (right_mem_segment ℝ _ _)), fun h =>
          Or.inl (H.pt_corner' he h)⟩
    have h1 := (continuousOn_ptMap (H := H) i q hqc.1).mono (sdiff_subset.trans subset_closure :
      S.piece i \ S.marked i ⊆ closure (S.piece i))
    refine h1.tendsto.mono_right (nhds_le_nhdsSet ?_)
    rw [ptMap_eq hqc.1]; exact hqc.2 _
  surj x hx := by
    obtain ⟨⟨i, z, hz⟩, rfl⟩ := mk_surjective x
    have hx' : H.pt i z hz ∉ range p₀ := hx
    by_cases hzp : z ∈ S.piece i
    · exact Or.inl ⟨i, z, ⟨hzp, (K.piece_notMem hzp).1 hx'⟩, ptMap_eq hz⟩
    · right
      have hfr : z ∈ frontier (S.piece i) := by
        rw [(H.surf.wellFormed.isOpen i).frontier_eq]; exact ⟨hz, hzp⟩
      rw [H.surf.wellFormed.frontier_eq] at hfr
      obtain ⟨e, he, hze⟩ := mem_iUnion₂.1 hfr
      rw [← insert_endpoints_openSegment] at hze
      rw [K.range_eq] at hx'
      rcases hze with rfl | rfl | hze
      · exact absurd (Or.inl (H.pt_corner he hz)) hx'
      · exact absurd (Or.inl (H.pt_corner' he hz)) hx'
      · have hd : e.2 - e.1 ≠ 0 := sub_ne_zero.2 (H.surf.wellFormed.side_ne _ e he).symm
        obtain ⟨ε, D, hD, h0⟩ := exists_sideDisc K he hze (u := -Complex.I * (e.2 - e.1)) (by
          rw [mul_div_cancel_right₀ _ hd]; simp)
        exact ⟨i, e, z, _, ε, D, hD, by rw [h0, ptMap_eq hz]; rfl⟩

end Sat18Cnt
end RationalBilliards
