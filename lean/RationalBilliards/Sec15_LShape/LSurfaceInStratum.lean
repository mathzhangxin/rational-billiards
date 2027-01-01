/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Strata.CornerAngle
import RationalBilliards.Sec15_LShape.UnfoldingZeroMarked

/-!
# The L-shaped surface as a translation structure in `H(2)`

A polygonal surface of genus `g` with `g - 1` vertices of angle `6 π` (`IsDZ g`) is a translation
structure (`PolySystem.IsDZ.geoSys`). `Dims.trans`: the L with the real sides `a₀, a₁, b₀, b₁` (tex
5656–5658) with its one double zero, on a compact connected surface; its flat area is
`a₀ b₀ + a₁ b₀ + a₀ b₁` (`Dims.flatArea_trans`).
-/

open Set Filter Topology Metric Function MeasureTheory Dynamics
open scoped ENNReal Manifold Dynamics

namespace RationalBilliards
namespace Sat18

open PolySystem

variable {ι : Type} {S : PolySystem ι}

/-- the polygonal surfaces with double zeros satisfy the hypotheses -/
theorem _root_.RationalBilliards.PolySystem.IsDZ.geoSys [Finite ι] [Nonempty ι] {g : ℕ}
    (h : S.IsDZ g) : GeoSys S where
  finite := inferInstance
  nonempty := inferInstance
  surf := h.surf
  simple := h.simple
  conn i := ⟨h.polygonal.piece_nonempty h.surf i, (h.convex i).isPreconnected⟩
  linked := h.linked

namespace GeoSys

variable (H : GeoSys S)

/-- the number of corner points of the surface is the number of vertex classes -/
lemma ncard_corners : H.corners.ncard = (S.cornerClass '' S.cornerSet).ncard := by
  have := H.finite
  let ψ : H.Space → Set (ι × ℂ) := fun x => Subtype.val '' {b : Fr S | prj (ofFr b) = x}
  have h1 : ψ '' H.corners = S.cornerClass '' S.cornerSet := by
    rw [cornerSet_eq H.surf H.simple, image_image]
    refine (image_image ψ (fun a => (prj (ofFr a) : H.Space)) (Vert S)).trans ?_
    exact image_congr fun a ha => (cornerClass_eq_fibre H.surf H.simple ha).symm
  rw [← h1]
  refine (InjOn.ncard_image ?_).symm
  rintro _ ⟨a, -, rfl⟩ _ ⟨b, -, rfl⟩ h
  have h2 : a.1 ∈ ψ (prj (ofFr a)) := ⟨a, rfl, rfl⟩
  rw [show ψ (prj (ofFr a)) = ψ (prj (ofFr b)) from h] at h2
  obtain ⟨c, hc, h3⟩ := h2
  obtain rfl : c = a := Subtype.ext h3
  exact hc

/-- (D) the vertices as marked points -/
lemma exists_marking {m : ℕ} (hm : (S.cornerClass '' S.cornerSet).ncard = m) :
    ∃ p₀ : Fin m → H.Space, Injective p₀ ∧ range p₀ = H.corners := by
  have h1 := H.ncard_corners.trans hm
  have h2 : Nat.card H.corners = m := h1
  have := H.finite_corners.to_subtype
  let e : H.corners ≃ Fin m := (Finite.equivFinOfCardEq h2)
  refine ⟨fun i => (e.symm i : H.Space), Subtype.val_injective.comp e.symm.injective, ?_⟩
  rw [range_comp' Subtype.val e.symm, e.symm.surjective.range_eq, image_univ, Subtype.range_coe]

/-- the order at a vertex from the angle read from areas -/
lemma order_of_area {a : Fr S} (ha : a ∈ Vert S) {n : ℕ} (h : ∃ ε₀ > 0, ∀ ε, 0 < ε → ε < ε₀ →
      ∑ᶠ w ∈ S.cornerClass a.1, (volume (S.piece w.1 ∩ ball w.2 ε)).toReal =
        n * Real.pi * ε ^ 2) : H.order (prj (ofFr a)) = n := by
  have := H.finite
  have h1 := totAng_of_area H.surf H.simple ha (Θ := 2 * Real.pi * n) (by
    obtain ⟨ε₀, hε₀, h⟩ := h
    exact ⟨ε₀, hε₀, fun ε a b => (h ε a b).trans (by ring)⟩)
  rw [H.totAng_eq] at h1
  exact_mod_cast mul_left_cancel₀ (by positivity : (2 * Real.pi) ≠ 0) h1

end GeoSys

/-- the vertices of a surface with double zeros have order 3 (angle `6 π`) -/
lemma order_of_isDZ {g : ℕ} (h : S.IsDZ g) (H : GeoSys S) {x : H.Space} (hx : x ∈ H.corners) :
    H.order x = 3 := by
  obtain ⟨a, ha, rfl⟩ := hx
  have := H.finite
  refine H.order_of_area ha ?_
  have h1 : a.1 ∈ S.cornerSet := by
    rw [cornerSet_eq H.surf H.simple]; exact ⟨a, ha, rfl⟩
  exact_mod_cast h.angle a.1 h1

lemma order_marking {g : ℕ} (h : S.IsDZ g) (H : GeoSys S) {m : ℕ} {p₀ : Fin m → H.Space}
    (hr : range p₀ = H.corners) {κ : Fin m → ℕ} (hκ : ∀ i, κ i = 2) :
    (∀ i, H.order (p₀ i) = κ i + 1) ∧ ∀ x, x ∉ range p₀ → H.order x = 1 :=
  ⟨fun i => by rw [hκ, order_of_isDZ h H (hr ▸ mem_range_self i)], fun _ hx =>
    H.order_eq_one fun a ha h5 => hx (hr ▸ ⟨a, ha, h5⟩)⟩

end Sat18

/-! ### The L -/

namespace PolySystem.Dims

open Sat18

variable (D : Dims)

/-- the L satisfies the hypotheses -/
theorem geoSys : GeoSys D.surf := D.isDZ.geoSys

/-- (D) **the surface of the L**: a compact connected smooth surface -/
abbrev Sf : Type := D.geoSys.Space

/-- (D) the zero, as the only marked point -/
noncomputable def zero : Fin 1 → D.Sf := (D.geoSys.exists_marking D.isDZ.zeros).choose

lemma zero_spec : Function.Injective D.zero ∧ range D.zero = D.geoSys.corners :=
  (D.geoSys.exists_marking D.isDZ.zeros).choose_spec

lemma zero_order : (∀ i, D.geoSys.order (D.zero i) = (![2] : Fin 1 → ℕ) i + 1) ∧
    ∀ x, x ∉ range D.zero → D.geoSys.order x = 1 :=
  order_marking D.isDZ D.geoSys D.zero_spec.2 fun i => by fin_cases i; rfl

/-- (D) **the L-shaped surface as a translation structure with one double zero**: a point of the
space of structures in which the class of the stratum `H(2)` describes its surfaces -/
noncomputable def trans : TranslationStructure D.Sf D.zero (![2] : Fin 1 → ℕ) :=
  D.geoSys.translationStructure D.zero_spec.1 D.zero_order.1 D.zero_order.2

/-- **its flat area is the area of the L** -/
theorem flatArea_trans : Sat13.flatArea D.trans =
    ENNReal.ofReal (D.a₀ * D.b₀ + D.a₁ * D.b₀ + D.a₀ * D.b₁) := by
  rw [← D.area_surf]
  exact D.geoSys.flatArea_eq D.zero_spec.1 D.zero_order.1 D.zero_order.2

/-- the profile `(2)` is admissible in genus two -/
theorem admissible : IsAdmissibleAbelianStratum 2 (![2] : Fin 1 → ℕ) := by
  refine ⟨by norm_num, by norm_num, by simp⟩

end PolySystem.Dims
end RationalBilliards
