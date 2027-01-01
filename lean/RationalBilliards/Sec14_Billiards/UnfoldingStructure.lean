/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Strata.PolygonalArea
import RationalBilliards.Sec14_Billiards.RectFold

/-!
# The unfolding of a rational table is a translation surface in the sense of the strata

The hypothesis on the corners is `Table.SimpleCorners`: it excludes domains whose boundary touches
itself at a vertex.  For these the closed pieces glued along their sides are not a surface (the
cone points at such a vertex would have to be separated).
-/

open Set Filter Topology Metric Function MeasureTheory Dynamics
open scoped ENNReal Manifold Dynamics

namespace RationalBilliards

open Sat18 PolySystem

namespace Table

variable (Q : Table)

/-- (D) at each corner of the table one side starts: the boundary does not touch itself -/
def SimpleCorners : Prop := ∀ e ∈ Q.sides, ∀ e' ∈ Q.sides, e.1 = e'.1 → e = e'

variable {Q}

/-- then also one side ends at each corner -/
lemma eq_of_end_eq (hQ : Q.IsPolygonalDomain) (hL : Q.LeftOriented) (hU : Q.SimpleCorners)
    {e e' : ℂ × ℂ} (he : e ∈ Q.sides) (he' : e' ∈ Q.sides) (h : e.2 = e'.2) : e = e' :=
  eq_of_end_eq' (S := Q.billiard) hQ.billiard_wellFormed (fun _ => hL) (fun _ => hU) (i := ())
    he he' h

lemma reflTransGen_swap_of {α : Type*} {r : α → α → Prop} (h : ∀ a b, r a b → r b a) {a b : α}
    (hab : Relation.ReflTransGen r a b) : Relation.ReflTransGen r b a := by
  induction hab with
  | refl => exact .refl
  | tail _ h1 ih => exact (Relation.ReflTransGen.single (h _ _ h1)).trans ih

end Table
end RationalBilliards
