/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec01_Theorems.LShapeCylindersCut

/-!
# Remark 1.5 (4): five regular points that cut every cylinder into two

Tex 365–367: "For the L-shaped tables `Q(a, b)` considered below, `|G_Q| = 4` and the marked points
of `X_Q` are a double zero and five regular points, which cut every cylinder of the underlying
surface of genus two into two (Lemma 15.2)."

* **`cylinders_cut_in_two`**: the last clause, with the two pieces and the cut.

The table, the area, the number and the orders of the marked points are in `Main.remark_1_5_4`.
-/

open Set Filter Topology Function

namespace RationalBilliards
namespace Paper

open Sat18Cnt Sat19

/-- **"five regular points, which cut every cylinder of the underlying surface of genus two into
two"** (tex 365–367; the proof is in Lemma 15.2, tex 5673–5684), for all `0 < a, b < 1`.

`X_Q = surfQ …` is the unfolding of `Q = Q(a, b)`, of area one, with its six marked points; `X = lX`
is the same surface with the zero as its only marked point, and `F` is the identification of the two
(`ForgetsRegular`: `F` takes one form to the other, also at the forgotten points).

* `f` takes a cylinder of `X_Q` to the cylinder of `X` that contains it.  The core vectors are the
  same (`Cylinder.vec` is one of the two vectors `± v`), so the circumferences too;
* every cylinder `c` of `X` comes from exactly two cylinders `d₁`, `d₂` of `X_Q`;
* the cut: `γ` is a closed geodesic of `c`, run once ("the middle circle" of the paper; that it is
  in the middle is not said here), and `d₁` and `d₂`
  together are `c` without `γ`;
* exactly two of the marked points of `X_Q` lie in `c`, and they lie on `γ`: the "two fixed points"
  of the half-turn "cut the middle circle" (tex 5680–5682);
* hence `N_{X_Q}(L) = 2 N_X(L)` for every `L`.

This holds in every direction.  Lemma 15.2 leaves out the horizontal and the vertical direction
because it compares with the billiard in `Q`; here there is no exception. -/
theorem cylinders_cut_in_two {a b : ℝ} (ha : 0 < a) (ha1 : a < 1) (hb : 0 < b) (hb1 : b < 1) :
    let XQ := surfQ (Table.LShape_isPolygonalDomain a b ha ha1 hb hb1)
      (Table.LShape_isRational a b ha ha1 hb hb1)
    let X := lX ha ha1 hb hb1
    (∃ (F : XQ.T₀ ≃ₜ X.T₀) (f : Cylinder XQ.β → Cylinder X.β), ForgetsRegular XQ X F ∧
      (∀ d, (f d).vec = d.vec ∧ F '' d.band ⊆ (f d).band) ∧
      ∀ c, {d | f d = c}.ncard = 2 ∧ ∃ d₁ d₂ γ, d₁ ≠ d₂ ∧ {d | f d = c} = {d₁, d₂} ∧
        IsClosedGeo X.β γ c.vec ∧ range γ ⊆ c.band ∧
        F '' d₁.band ∪ F '' d₂.band = c.band \ range γ ∧
        ∃ x y, x ≠ y ∧ x ∈ range γ ∧ y ∈ range γ ∧ F '' range XQ.q₀ ∩ c.band = {x, y}) ∧
    ∀ L, XQ.N L = 2 * X.N L := by
  intro XQ X
  obtain ⟨f, h1, h2⟩ := lshape_cylinders ha ha1 hb hb1
    (Table.LShape_isPolygonalDomain a b ha ha1 hb hb1) (Table.LShape_isRational a b ha ha1 hb hb1)
  exact ⟨⟨_, f, forgetsRegular_lshape ha ha1 hb hb1 _ _, h1, h2⟩, lshape_count ha ha1 hb hb1 _ _⟩

end Paper
end RationalBilliards
