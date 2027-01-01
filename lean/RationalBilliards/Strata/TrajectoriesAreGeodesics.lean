/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Strata.PolygonalFlatCharts
import RationalBilliards.Sec14_Billiards.CurvesRegular

/-!
# Trajectories of a polygonal surface are geodesics

The marked points of the surface are the corners of the pieces and the marked points of the
`PolySystem` (`Marks`): "a trajectory stops at a vertex or at a marked point".

* `Marks`, `Marks.ts`: the translation structure with these marked points.
-/

open Set Filter Topology Metric Function MeasureTheory Dynamics
open scoped Manifold Dynamics

namespace RationalBilliards
namespace Sat18
namespace GeoSys

open PolySystem Sat12Com

variable {ι : Type} {S : PolySystem ι} (H : GeoSys S)

/-! ### The marked points -/

/-- (D) the marked points of the flow, on the surface -/
def obs : Set H.Space := {x | ∃ (i : ι) (z : ℂ) (hz : z ∈ closure (S.piece i)),
  z ∈ S.marked i ∧ H.pt i z hz = x}

/-- (D) marked points `p₀` of the profile `κ` that are the corners of the pieces and the marked
points of the flow -/
structure Marks {m : ℕ} (p₀ : Fin m → H.Space) (κ : Fin m → ℕ) : Prop where
  inj : Injective p₀
  ord : ∀ i, H.order (p₀ i) = κ i + 1
  reg : ∀ x, x ∉ range p₀ → H.order x = 1
  range_eq : range p₀ = H.corners ∪ H.obs

variable {H} {m : ℕ} {p₀ : Fin m → H.Space} {κ : Fin m → ℕ}

/-- (D) the translation structure of the polygonal surface with the marked points of the flow -/
noncomputable def Marks.ts (K : H.Marks p₀ κ) : TranslationStructure H.Space p₀ κ :=
  H.translationStructure K.inj K.ord K.reg

/-! ### Points of the surface -/

variable (H)

lemma pt_eq {i j : ι} {z w : ℂ} (hz : z ∈ S.piece i) (hw : w ∈ closure (S.piece j))
    (h : H.pt i z (subset_closure hz) = H.pt j w hw) : i = j ∧ z = w := by
  have := H.finite
  have h1 := congrArg pv (eq_of_mk_eq (p := ⟨i, z, subset_closure hz⟩) (q := ⟨j, w, hw⟩)
    H.surf H.simple hz h)
  exact ⟨congrArg Prod.fst h1, congrArg Prod.snd h1⟩

include H in
lemma side_mem_closure {i : ι} {e : ℂ × ℂ} (he : e ∈ S.sides i) {b : ℂ}
    (hb : b ∈ segment ℝ e.1 e.2) : b ∈ frontier (S.piece i) := by
  rw [H.surf.wellFormed.frontier_eq]
  exact mem_iUnion₂.2 ⟨e, he, hb⟩

lemma pt_glue {i : ι} {e : ℂ × ℂ} (he : e ∈ S.sides i) {b : ℂ} (hb : b ∈ segment ℝ e.1 e.2)
    (h1 : b ∈ closure (S.piece i)) (h2 : b + S.shift i e ∈ closure (S.piece (S.next i e))) :
    H.pt i b h1 = H.pt (S.next i e) (b + S.shift i e) h2 :=
  mk_eq_of_gstep ⟨e, he, hb, rfl⟩

lemma pt_corner {i : ι} {e : ℂ × ℂ} (he : e ∈ S.sides i) (h : e.1 ∈ closure (S.piece i)) :
    H.pt i e.1 h ∈ H.corners :=
  ⟨⟨(i, e.1), H.side_mem_closure he (left_mem_segment ℝ _ _)⟩, ⟨e, he, rfl⟩, rfl⟩

lemma pt_corner' {i : ι} {e : ℂ × ℂ} (he : e ∈ S.sides i) (h : e.2 ∈ closure (S.piece i)) :
    H.pt i e.2 h ∈ H.corners := by
  have h1 := H.surf.glued_mem i e he
  have h2 : e.2 + S.shift i e ∈ closure (S.piece (S.next i e)) :=
    frontier_subset_closure (H.side_mem_closure h1 (left_mem_segment ℝ _ _))
  rw [H.pt_glue he (right_mem_segment ℝ _ _) h h2]
  exact H.pt_corner h1 h2

include H in
/-- a point of an open side is no corner -/
lemma not_vert {i : ι} {e : ℂ × ℂ} (he : e ∈ S.sides i) {b : ℂ} (hb : b ∈ openSegment ℝ e.1 e.2)
    {e' : ℂ × ℂ} (he' : e' ∈ S.sides i) : b ≠ e'.1 := by
  rintro rfl
  obtain rfl := side_eq H.surf he' he (left_mem_segment ℝ _ _) hb
  obtain ⟨s, t, hs, ht, hst, h⟩ := hb
  have h1 : t • (e'.2 - e'.1) = 0 := by
    have : s = 1 - t := by linarith
    subst this
    rw [smul_sub]; rw [sub_smul, one_smul] at h; linear_combination (exp := 1) h
  rcases smul_eq_zero.1 h1 with h2 | h2
  · exact ht.ne' h2
  · exact H.surf.wellFormed.side_ne _ _ he (sub_eq_zero.1 h2).symm

lemma side_not_corner {i : ι} {e : ℂ × ℂ} (he : e ∈ S.sides i) {b : ℂ}
    (hb : b ∈ openSegment ℝ e.1 e.2) (h : b ∈ closure (S.piece i)) : H.pt i b h ∉ H.corners := by
  rintro ⟨a, ⟨f, hf, hfa⟩, h1⟩
  have h0 := H.side_mem_closure he (openSegment_subset_segment ℝ _ _ hb)
  have h2 : (⟨(i, b), h0⟩ : Fr S) ∉ Vert S := by
    rintro ⟨e', he', h'⟩; exact H.not_vert he hb he' h'
  have := H.finite
  by_cases h3 : ofFr ⟨(i, b), h0⟩ = ofFr a
  · have h4 : (i, b) = a.1 := congrArg pv h3
    exact h2 (by rw [show (⟨(i, b), h0⟩ : Fr S) = a from Subtype.ext h4]; exact ⟨f, hf, hfa⟩)
  · obtain ⟨e', he', h4, h5⟩ := gstep_of_mk_eq H.surf H.simple h2 (q := ofFr a) h1.symm h3
    obtain rfl := side_eq H.surf he' he h4 hb
    rw [pv_ofFr] at h5
    have h6 : a.1.1 = S.next i e' := congrArg Prod.fst h5
    have h7 : a.1.2 = b + S.shift i e' := congrArg Prod.snd h5
    rw [h6] at hf
    exact H.not_vert (H.surf.glued_mem i e' he) (mem_openSegment_glue (S := S) (i := i) hb) hf
      (h7.symm.trans hfa)

lemma side_not_obs {i : ι} {b : ℂ} (hb : b ∈ frontier (S.piece i)) (h : b ∈ closure (S.piece i)) :
    H.pt i b h ∉ H.obs := by
  rintro ⟨j, z, hz, h1, h2⟩
  have hzj := H.surf.wellFormed.marked_subset j h1
  obtain ⟨rfl, rfl⟩ := H.pt_eq hzj h h2
  rw [(H.surf.wellFormed.isOpen _).frontier_eq] at hb
  exact hb.2 hzj

lemma piece_not_corner {i : ι} {z : ℂ} (hz : z ∈ S.piece i) :
    H.pt i z (subset_closure hz) ∉ H.corners := by
  rintro ⟨a, -, h1⟩
  obtain ⟨h2, h3⟩ := H.pt_eq hz (frontier_subset_closure a.2) h1.symm
  have h4 := a.2
  rw [(H.surf.wellFormed.isOpen _).frontier_eq, ← h2, ← h3] at h4
  exact h4.2 hz

variable {H}

lemma Marks.piece_notMem (K : H.Marks p₀ κ) {i : ι} {z : ℂ} (hz : z ∈ S.piece i) :
    H.pt i z (subset_closure hz) ∉ range p₀ ↔ z ∉ S.marked i := by
  rw [K.range_eq]
  constructor
  · intro h h1; exact h (Or.inr ⟨i, z, subset_closure hz, h1, rfl⟩)
  · rintro h (h1 | ⟨j, w, hw, h1, h2⟩)
    · exact H.piece_not_corner hz h1
    · obtain ⟨rfl, rfl⟩ := H.pt_eq (H.surf.wellFormed.marked_subset j h1) (subset_closure hz) h2
      exact h h1

end GeoSys
end Sat18
end RationalBilliards
