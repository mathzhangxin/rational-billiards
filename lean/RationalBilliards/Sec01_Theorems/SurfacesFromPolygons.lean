/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec01_Theorems.CoversOfOneSurface

/-!
# The marked translation surface of a system of polygons

* `ofPolygons H hA hc`: (D) the surface glued from the polygons of a system `S` (`H : GeoSys S`),
  marked at all the corners, lengths divided by the square root of the area;
* `ofPolygons_N`: its cylinders are the families of `S`;
* `ofPolygons_cover`: a cover of polygonal surfaces is an unbranched cover of these marked surfaces;
* `geoSys_cyclicCover`: the cyclic covers `Z_χ` of Lemma 15.14 (tex 6116–6121) are surfaces of this
  kind.

No `sorry`, no axiom.
-/

open MeasureTheory Set Filter Topology Function
open scoped Manifold ENNReal Real

namespace RationalBilliards
namespace Sat21

open Dynamics Moduli Sat18Cnt Sat18 PolySystem Sat19

variable {ι ι₀ : Type} {S : PolySystem ι} {S₀ : PolySystem ι₀}

/-- (D) the corners, numbered -/
noncomputable def cornerMark (H : GeoSys S) : Fin H.corners.ncard → H.Space :=
  (H.exists_marking (m := H.corners.ncard) H.ncard_corners.symm).choose

lemma cornerMark_spec (H : GeoSys S) :
    Injective (cornerMark H) ∧ range (cornerMark H) = H.corners :=
  (H.exists_marking (m := H.corners.ncard) H.ncard_corners.symm).choose_spec

/-- (D) the order of a corner: the angle is `2 π (κ + 1)` -/
noncomputable def cornerOrder (H : GeoSys S) (i : Fin H.corners.ncard) : ℕ :=
  H.order (cornerMark H i) - 1

lemma cornerOrder_spec (H : GeoSys S) (i : Fin H.corners.ncard) :
    H.order (cornerMark H i) = cornerOrder H i + 1 :=
  (Nat.succ_pred_eq_of_ne_zero (H.isConeChart _).ne).symm

lemma order_of_notMem (H : GeoSys S) (x : H.Space) (hx : x ∉ range (cornerMark H)) :
    H.order x = 1 := by
  rw [(cornerMark_spec H).2] at hx
  exact H.order_eq_one fun a ha h => hx ⟨a, ha, h⟩

/-- (D) the form `dz` of the polygons -/
noncomputable def polyForm (H : GeoSys S) :
    TranslationStructure H.Space (cornerMark H) (cornerOrder H) :=
  H.translationStructure (cornerMark_spec H).1 (cornerOrder_spec H) (order_of_notMem H)

/-- (D) the form with lengths divided by the square root of the area -/
noncomputable def unitForm (H : GeoSys S) (hA : 0 < S.area) :
    TranslationStructure H.Space (cornerMark H) (cornerOrder H) :=
  (exists_scaled (polyForm H) (inv_pos.2 (Real.sqrt_pos.2 hA))).choose

lemma unitForm_spec (H : GeoSys S) (hA : 0 < S.area) :
    (∀ (x : H.Space) (v : TangentSpace 𝓘(ℝ, ℂ) x),
      (unitForm H hA).complexCovector x v = (√S.area)⁻¹ * (polyForm H).complexCovector x v) ∧
    Sat13.flatArea (unitForm H hA) =
      ENNReal.ofReal ((√S.area)⁻¹ ^ 2) * Sat13.flatArea (polyForm H) := by
  have h := (exists_scaled (polyForm H) (inv_pos.2 (Real.sqrt_pos.2 hA))).choose_spec
  exact ⟨fun x v => (h.1 x v).trans (by push_cast; rfl), h.2⟩

/-- (D) **the marked translation surface of a system of polygons**: the polygons glued along their
sides, marked at all the corners, lengths divided by the square root of the area -/
noncomputable def ofPolygons (H : GeoSys S) (hA : 0 < S.area) (hc : H.corners.Nonempty) :
    MarkedSurface where
  T₀ := H.Space
  m := H.corners.ncard
  κ := cornerOrder H
  q₀ := cornerMark H
  β := unitForm H hA
  inj := (cornerMark_spec H).1
  pos := (ncard_pos H.finite_corners).2 hc
  area := by
    have h : Sat13.flatArea (polyForm H) = ENNReal.ofReal S.area := H.flatArea_eq _ _ _
    rw [(unitForm_spec H hA).2, h, ← ENNReal.ofReal_mul (sq_nonneg _), inv_pow,
      Real.sq_sqrt hA.le, inv_mul_cancel₀ hA.ne', ENNReal.ofReal_one]

variable {H : GeoSys S} {H₀ : GeoSys S₀} {hA : 0 < S.area} {hA₀ : 0 < S₀.area}
  {hc : H.corners.Nonempty} {hc₀ : H₀.corners.Nonempty}

/-- **the cylinders of the surface are the periodic families of the polygons** -/
theorem ofPolygons_N (h0 : ∀ i, S.marked i = ∅) (L : ℝ) :
    (ofPolygons H hA hc).N ((√S.area)⁻¹ * L) = S.count L := by
  have := H.finite
  have hr := inv_pos.2 (Real.sqrt_pos.2 hA)
  have h1 := cylCount_scaled hr (geoEquiv_scaled (α := polyForm H) (β := unitForm H hA) hr
    fun x v => ((unitForm_spec H hA).1 x v).trans (by push_cast; rfl)) L
  exact h1.symm.trans (cylCount_of_marks h0 _ _ _ (cornerMark_spec H).2 L)

/-- **a cover of polygonal surfaces is an unbranched cover of the marked surfaces** -/
theorem ofPolygons_cover {d : ℕ} (hd : d ≠ 0) {F : H.Space → H₀.Space} (h : PolyCover H H₀ d F)
    (hS : S.area = d * S₀.area) :
    IsUnbranchedCover (ofPolygons H hA hc) (ofPolygons H₀ hA₀ hc₀) d F := by
  have hor : ∀ x, x ∉ range (cornerMark H) → H₀.order (F x) = 1 := fun x hx => by
    refine order_of_notMem H₀ _ fun hx' => hx ?_
    rw [(cornerMark_spec H₀).2] at hx'
    rw [(cornerMark_spec H).2]
    exact (h.corners x).1 hx'
  refine ⟨?_, h.card, ?_, fun x hx => h.mdiff (cornerMark_spec H).1 (cornerOrder_spec H)
    (order_of_notMem H) (hor x hx), fun x hx v => ?_⟩
  · have h5 : IsCoveringMapOn F univ :=
      h.loc.continuous.isClosedMap.isCoveringMapOn_of_isLocalHomeomorphOn
        (fun y _ => Nat.finite_of_card_ne_zero (by
          have := h.card y
          change Nat.card (F ⁻¹' {y}) ≠ 0
          omega))
        fun y _ => h.loc.isLocalHomeomorphOn y (mem_univ y)
    exact isCoveringMap_iff_isCoveringMapOn_univ.2 h5
  · change F ⁻¹' range (cornerMark H₀) = range (cornerMark H)
    rw [(cornerMark_spec H₀).2, (cornerMark_spec H).2]
    ext x; exact h.corners x
  · have h5 : (polyForm H₀).complexCovector (F x) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) F x v) =
        (polyForm H).complexCovector x v :=
      h.form (cornerMark_spec H).1 (cornerOrder_spec H) (order_of_notMem H) (cornerMark_spec H₀).1
        (cornerOrder_spec H₀) (order_of_notMem H₀) (hor x hx) v
    refine ((unitForm_spec H₀ hA₀).1 (F x) _).trans ?_
    refine Eq.trans ?_ (congrArg (fun z : ℂ => (√(d : ℝ) : ℂ) * z)
      ((unitForm_spec H hA).1 x v)).symm
    refine (congrArg (fun z : ℂ => (((√S₀.area)⁻¹ : ℝ) : ℂ) * z) h5).trans ?_
    have h1 : √S.area = √(d : ℝ) * √S₀.area := by
      rw [hS, Real.sqrt_mul (Nat.cast_nonneg d)]
    have h2 : √(d : ℝ) ≠ 0 :=
      (Real.sqrt_pos.2 (by exact_mod_cast Nat.pos_of_ne_zero hd)).ne'
    have h3 : √S₀.area ≠ 0 := (Real.sqrt_pos.2 hA₀).ne'
    have h4 : (√S₀.area)⁻¹ = √(d : ℝ) * (√S.area)⁻¹ := by rw [h1]; field_simp
    rw [h4, Complex.ofReal_mul]; exact mul_assoc _ _ _

/-- the cyclic cover of a nonzero class is a polygonal surface again -/
theorem geoSys_cyclicCover [Finite ι] {p : ℕ} [Fact p.Prime] (hS : S.IsTranslationSurface)
    (hP : S.IsPolygonal) (hL : S.IsLinked) (H : GeoSys S) (χ : NonzeroClass p hS hP hL) :
    GeoSys (S.cyclicCover (ofSide χ.1)) where
  finite := inferInstance
  nonempty := have := H.nonempty; inferInstance
  surf := isTranslationSurface_cyclicCover S (ofSide χ.1) hS (isCochain_ofSide hS hP hL χ.2.1)
  simple i := H.simple i.1
  conn i := H.conn i.1
  linked := isLinked_cover hS hP hL χ.2.1 χ.2.2

/-- a cover has corners -/
lemma corners_nonempty_of_cover {d : ℕ} (hd : d ≠ 0) {F : H.Space → H₀.Space}
    (h : PolyCover H H₀ d F) (hc₀ : H₀.corners.Nonempty) : H.corners.Nonempty := by
  obtain ⟨y, hy⟩ := hc₀
  have h1 : (F ⁻¹' {y}).Nonempty := by
    by_contra h2
    have := h.card y
    rw [not_nonempty_iff_eq_empty.1 h2] at this
    simp at this
    exact hd this.symm
  obtain ⟨x, hx⟩ := h1
  exact ⟨x, (h.corners x).1 (by rw [show F x = y from hx]; exact hy)⟩

end Sat21
end RationalBilliards
