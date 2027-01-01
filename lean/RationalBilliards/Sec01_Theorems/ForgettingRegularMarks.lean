/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec01_Theorems.DoubleZeroSurfaces
import RationalBilliards.Sec01_Theorems.UnfoldingExamples
import RationalBilliards.Sec15_LShape.UnfoldingOfLShape

/-!
# Forgetting regular marked points; the unfolding of the L-shaped table

* `ForgetsRegular Z Y F`: the marked surface `Y` is `Z` with some of its regular marked points
  forgotten; `F` is the isomorphism of the surfaces;
* **`forgetsRegular_lshape`**: the surface `lX` of genus two (the L with opposite sides glued,
  marked at its zero) is the unfolding `X_Q` of the table `Q = Q(a, b)` with the regular marked
  points forgotten (tex 5656–5658, 365–367, 6060–6062).

No `sorry`, no axiom.
-/

open Set Filter Topology Function Dynamics
open scoped Manifold

namespace RationalBilliards
namespace Sat19

open Sat18 Sat18Cnt

/-- (D) **`Y` is the marked translation surface `Z` with regular marked points forgotten**: the
homeomorphism `F` from the surface of `Z` to that of `Y`

* takes marked points of `Z` to all the marked points of `Y`, with the same orders (`marked`);
* the other marked points of `Z` are regular points, `κ i = 0` (`regular`);
* off the marked points of `Y`, so also at the forgotten points, `F` and its inverse are
  differentiable and `F` pulls the form of `Y` back to the form of `Z`.

So the two forms are the same, without a factor: both surfaces have area one. -/
structure ForgetsRegular (Z Y : MarkedSurface) (F : Z.T₀ ≃ₜ Y.T₀) : Prop where
  marked : ∀ j, ∃ i, F (Z.q₀ i) = Y.q₀ j ∧ Z.κ i = Y.κ j
  regular : ∀ i, F (Z.q₀ i) ∉ range Y.q₀ → Z.κ i = 0
  mdifferentiableAt : ∀ x, F x ∉ range Y.q₀ → MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) F x
  mdifferentiableAt_symm : ∀ y, y ∉ range Y.q₀ → MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) F.symm y
  form : ∀ x, F x ∉ range Y.q₀ → ∀ v : TangentSpace 𝓘(ℝ, ℂ) x,
    Y.β.complexCovector (F x) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) F x v) = Z.β.complexCovector x v

variable {a b : ℝ} (ha : 0 < a) (ha1 : a < 1) (hb : 0 < b) (hb1 : b < 1)
  (hQ : (Table.LShape a b).IsPolygonalDomain) (hr : (Table.LShape a b).IsRational)

/-- (D) the isomorphism: the point of the unfolding at the position `ζ` of a copy of the table goes
to the point `ζ/2` of the L with opposite sides glued (`LUnfold.ofUnfolding`) -/
noncomputable def unfoldingIso : (surfQ hQ hr).T₀ ≃ₜ (lX ha ha1 hb hb1).T₀ :=
  (LUnfold.similar ha ha1 hb hb1 hQ (geoSys_cut hQ hr)).homeo
    (LUnfold.injective_ofUnfolding ha ha1 hb hb1 hQ (geoSys_cut hQ hr))

include ha ha1 hb hb1 in
lemma unitScale_lshape : unitScale (Table.LShape a b) = 1 / 2 := by
  rw [unitScale, groupOrder_lshape ha hb ha1 hb1, area_lshape ha hb ha1 hb1, mul_one,
    show ((4 : ℕ) : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two, one_div]

/-- the form of `lX` is the form `dz` of the L -/
lemma lX_form (x : (lX ha ha1 hb hb1).T₀) (v : TangentSpace 𝓘(ℝ, ℂ) x) :
    (lX ha ha1 hb hb1).β.complexCovector x v =
      (lDims ha ha1 hb hb1).trans.complexCovector x v := by
  have h := (exists_scaled (lDims ha ha1 hb hb1).trans
    (inv_pos.2 (Real.sqrt_pos.2 (LSurf.ar_pos (lDims ha ha1 hb hb1))))).choose_spec.1 x v
  refine h.trans ?_
  rw [ar_lDims, Real.sqrt_one, inv_one, Complex.ofReal_one, one_mul]

/-- **"Unfold the area-one billiard in four copies, forget the five regular vertex marks and divide
lengths by two"** (tex 5656–5658): the result is `lX`, the L with opposite sides glued by
translations, area one, marked at its zero -/
theorem forgetsRegular_lshape :
    ForgetsRegular (surfQ hQ hr) (lX ha ha1 hb hb1) (unfoldingIso ha ha1 hb hb1 hQ hr) := by
  set H := geoSys_cut hQ hr with hH
  set D := lDims ha ha1 hb hb1 with hD
  set P := LUnfold.similar ha ha1 hb hb1 hQ H with hP
  have hinj := LUnfold.injective_ofUnfolding ha ha1 hb hb1 hQ H
  have hord : ∀ x, D.geoSys.order (LUnfold.ofUnfolding ha ha1 hb hb1 hQ H x) = H.order x :=
    P.order_eq hinj
  have hz : ∀ j, D.geoSys.order ((lX ha ha1 hb hb1).q₀ j) = (lX ha ha1 hb hb1).κ j + 1 :=
    D.zero_order.1
  have hz2 : ∀ j, (lX ha ha1 hb hb1).κ j = 2 := fun j => by
    change Fin 1 at j; rw [Subsingleton.elim j 0]; rfl
  have hreg : ∀ x, unfoldingIso ha ha1 hb hb1 hQ hr x ∉ range (lX ha ha1 hb hb1).q₀ →
      D.geoSys.order (LUnfold.ofUnfolding ha ha1 hb hb1 hQ H x) = 1 := fun x hx =>
    D.zero_order.2 _ hx
  refine ⟨fun j => ?_, fun i hi => ?_, fun x hx => ?_, fun y hy => ?_, fun x hx v => ?_⟩
  · obtain ⟨x, hx⟩ := (unfoldingIso ha ha1 hb hb1 hQ hr).surjective ((lX ha ha1 hb hb1).q₀ j)
    have h1 : H.order x = (lX ha ha1 hb hb1).κ j + 1 := by
      rw [← hord x, ← hz j]; exact congrArg D.geoSys.order hx
    have h2 : x ∈ range (xqP hQ hr) := by
      by_contra h
      have h3 := xq_reg hQ hr x h
      have h4 := hz2 j
      omega
    obtain ⟨i, rfl⟩ := h2
    have h3 := xq_ord hQ hr i
    exact ⟨i, hx, by change xqK hQ hr i = _; omega⟩
  · have h4 : H.order (xqP hQ hr i) = 1 := (hord (xqP hQ hr i)).symm.trans (hreg _ hi)
    have h3 := xq_ord hQ hr i
    change xqK hQ hr i = 0
    omega
  · exact P.mdiff (xq_inj hQ hr) (xq_ord hQ hr) (xq_reg hQ hr) (hreg x hx)
  · obtain ⟨x, rfl⟩ := (unfoldingIso ha ha1 hb hb1 hQ hr).surjective y
    exact P.mdiff_symm hinj D.zero_spec.1 D.zero_order.1 D.zero_order.2 (hreg x hy)
  · have h1 := P.form (xq_inj hQ hr) (xq_ord hQ hr) (xq_reg hQ hr) D.zero_spec.1 D.zero_order.1
      D.zero_order.2 (hreg x hx) v
    have h2 := (normQ_spec hQ hr).1 x v
    rw [unitScale_lshape ha ha1 hb hb1] at h2
    exact (lX_form ha ha1 hb hb1 _ _).trans (h1.trans h2.symm)

end Sat19
end RationalBilliards
