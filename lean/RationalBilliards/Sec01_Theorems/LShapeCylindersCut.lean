/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec01_Theorems.ForgettingRegularMarks
import RationalBilliards.Sec15_LShape.HalfTurnOfLSurface

/-!
# The five regular points cut every cylinder of the surface of genus two into two

Paper v14, Remark 1.5 (4) (tex 365–367): "the marked points of `X_Q` are a double zero and five
regular points, which cut every cylinder of the underlying surface of genus two into two
(Lemma 15.2)", for the L-shaped tables `Q = Q(a, b)`, `0 < a, b < 1`.

`X_Q = surfQ hQ hr`, the underlying surface is `X = lX`, marked at its zero only, and
`F = unfoldingIso : X_Q → X` is the identification of the two surfaces (`forgetsRegular_lshape`).

* `marked_iff_fixed`: the marked points of `X_Q` are the six fixed points of the half-turn of `X`:
  "The half-turn of the unfolding fixes the zero and the five regular vertices" (tex 5673);
* **`lshape_cylinders`**: the map from the cylinders of `X_Q` to the cylinders of `X` around them:
  the core vector is the same, and every cylinder of `X`, in every direction, contains exactly two
  cylinders of `X_Q`, the two parts of the complement of one closed geodesic, which runs through two
  of the marked points;
* **`lshape_count`**: `N_{X_Q}(L) = 2 N_X(L)` for every `L`, without an error term.

No `sorry`, no axiom.
-/

open Set Filter Topology Function
open scoped Manifold ComplexConjugate

namespace RationalBilliards
namespace Sat19

open Dynamics Moduli Sat18Cnt Sat18 PolySystem Table

variable {a b : ℝ} (ha : 0 < a) (ha1 : a < 1) (hb : 0 < b) (hb1 : b < 1)
  (hQ : (Table.LShape a b).IsPolygonalDomain) (hr : (Table.LShape a b).IsRational)

include ha ha1 hb hb1 in
/-- every vertex of the table is an end of a horizontal and of a vertical side -/
lemma ends_two {z : ℂ} (hz : z ∈ ends (Table.LShape a b)) :
    (∃ m ∈ (Table.LShape a b).sides, z ∈ segment ℝ m.1 m.2 ∧ (m.2 - m.1).im = 0 ∧
      (m.2 - m.1).re ≠ 0) ∧
    ∃ m ∈ (Table.LShape a b).sides, z ∈ segment ℝ m.1 m.2 ∧ (m.2 - m.1).re = 0 ∧
      (m.2 - m.1).im ≠ 0 := by
  have := (lDims ha ha1 hb hb1).ha₀; have := (lDims ha ha1 hb hb1).ha₁
  have := (lDims ha ha1 hb hb1).hb₀; have := (lDims ha ha1 hb hb1).hb₁
  obtain ⟨e1, e2, e3, e4⟩ := LUnfold.dims_eq ha ha1 hb hb1
  have s1 : ((⟨0, 0⟩, ⟨lScale a b, 0⟩) : ℂ × ℂ) ∈ (Table.LShape a b).sides := by
    simp [Table.LShape]
  have s2 : ((⟨lScale a b, 0⟩, ⟨lScale a b, lScale a b * b⟩) : ℂ × ℂ) ∈
      (Table.LShape a b).sides := by simp [Table.LShape]
  have s3 : ((⟨lScale a b, lScale a b * b⟩, ⟨lScale a b * a, lScale a b * b⟩) : ℂ × ℂ) ∈
      (Table.LShape a b).sides := by simp [Table.LShape]
  have s4 : ((⟨lScale a b * a, lScale a b * b⟩, ⟨lScale a b * a, lScale a b⟩) : ℂ × ℂ) ∈
      (Table.LShape a b).sides := by simp [Table.LShape]
  have s5 : ((⟨lScale a b * a, lScale a b⟩, ⟨0, lScale a b⟩) : ℂ × ℂ) ∈
      (Table.LShape a b).sides := by simp [Table.LShape]
  have s6 : ((⟨0, lScale a b⟩, ⟨0, 0⟩) : ℂ × ℂ) ∈ (Table.LShape a b).sides := by
    simp [Table.LShape]
  have L := fun p q : ℂ => left_mem_segment ℝ p q
  have R := fun p q : ℂ => right_mem_segment ℝ p q
  have n1 : lScale a b - 0 ≠ 0 := by apply ne_of_gt; linarith
  have n2 : lScale a b * b - 0 ≠ 0 := by apply ne_of_gt; linarith
  have n3 : lScale a b * a - lScale a b ≠ 0 := by apply ne_of_lt; linarith
  have n4 : lScale a b - lScale a b * b ≠ 0 := by apply ne_of_gt; linarith
  have n5 : 0 - lScale a b * a ≠ 0 := by apply ne_of_lt; linarith
  have n6 : 0 - lScale a b ≠ 0 := by apply ne_of_lt; linarith
  have h1 : z = ⟨0, 0⟩ ∨ z = ⟨lScale a b, 0⟩ ∨ z = ⟨lScale a b, lScale a b * b⟩ ∨
      z = ⟨lScale a b * a, lScale a b * b⟩ ∨ z = ⟨lScale a b * a, lScale a b⟩ ∨
      z = ⟨0, lScale a b⟩ := by
    obtain ⟨m, hm, h⟩ := hz
    rcases LUnfold.side_cases hm with rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases h with rfl | rfl <;> simp
  rcases h1 with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨⟨_, s1, L _ _, sub_self _, n1⟩, _, s6, R _ _, sub_self _, n6⟩
  · exact ⟨⟨_, s1, R _ _, sub_self _, n1⟩, _, s2, L _ _, sub_self _, n2⟩
  · exact ⟨⟨_, s3, L _ _, sub_self _, n3⟩, _, s2, R _ _, sub_self _, n2⟩
  · exact ⟨⟨_, s3, R _ _, sub_self _, n3⟩, _, s4, L _ _, sub_self _, n4⟩
  · exact ⟨⟨_, s5, L _ _, sub_self _, n5⟩, _, s4, R _ _, sub_self _, n4⟩
  · exact ⟨⟨_, s5, R _ _, sub_self _, n5⟩, _, s6, L _ _, sub_self _, n6⟩

/-- **the half-turn fixes the images of the vertices of the table** (tex 5673) -/
lemma turn_marked {x : (surfQ hQ hr).T₀} (hx : x ∈ range (surfQ hQ hr).q₀) :
    (lDims ha ha1 hb hb1).turn (unfoldingIso ha ha1 hb hb1 hQ hr x) =
      unfoldingIso ha ha1 hb hb1 hQ hr x := by
  have hx' : x ∈ verts (geoSys_cut hQ hr) := by
    rw [← xq_range hQ hr]; exact hx
  obtain ⟨g, σ, z, hz, hzc, rfl⟩ := hx'
  have h1 : unfoldingIso ha ha1 hb hb1 hQ hr (Pt (geoSys_cut hQ hr) g σ z) =
      (lDims ha ha1 hb hb1).cross ((g : ℂ ≃ₗᵢ[ℝ] ℂ) z) := by
    rw [Pt_eq _ hzc]; rfl
  obtain ⟨⟨m, hm, hzm, m1, m2⟩, m', hm', hzm', m1', m2'⟩ := ends_two ha ha1 hb hb1 hz
  rw [h1, Dims.turn_cross _ (LUnfold.mem_cross ha ha1 hb hb1 g.2 (LUnfold.closure_cel hQ σ hzc))]
  -- the copy reflected in the horizontal side
  have hR : linRefl (m.2 - m.1) ∈ (Table.LShape a b).reflGroup :=
    Subgroup.subset_closure ⟨m, hm, rfl⟩
  have hgR := mul_mem g.2 hR
  have e1 := LUnfold.cross_mirror ha ha1 hb hb1 hgR hm hzm
  have e2 := LUnfold.cross_mirror ha ha1 hb hb1 hgR hm' hzm'
  rw [LinearIsometryEquiv.coe_mul, comp_apply, comp_apply] at e1 e2
  rw [LUnfold.refl_hor m1 m2, LUnfold.refl_hor m1 m2, Complex.conj_conj] at e1
  rw [LUnfold.refl_hor m1 m2, LUnfold.refl_ver m1' m2', LUnfold.refl_hor m1 m2, map_neg,
    Complex.conj_conj, map_neg] at e2
  exact e2.symm.trans e1

/-- **the marked points of `X_Q` are the fixed points of the half-turn** (tex 5673–5674) -/
theorem marked_iff_fixed (x : (surfQ hQ hr).T₀) : x ∈ range (surfQ hQ hr).q₀ ↔
    (lDims ha ha1 hb hb1).turn (unfoldingIso ha ha1 hb hb1 hQ hr x) =
      unfoldingIso ha ha1 hb hb1 hQ hr x := by
  refine ⟨turn_marked ha ha1 hb hb1 hQ hr, fun hx => ?_⟩
  set D := lDims ha ha1 hb hb1 with hD
  set F := unfoldingIso ha ha1 hb hb1 hQ hr with hF
  have h6 : (surfQ hQ hr).m = 6 := (xq_lshape ha hb ha1 hb1 (groupOrder_lshape ha hb ha1 hb1)
    hQ hr).1
  have h1 : F '' range (surfQ hQ hr).q₀ = {y | D.turn y = y} := by
    refine eq_of_subset_of_ncard_le ?_ ?_ D.finite_fixed
    · rintro _ ⟨y, hy, rfl⟩; exact turn_marked ha ha1 hb hb1 hQ hr hy
    · refine D.ncard_fixed.trans ?_
      rw [ncard_image_of_injective _ F.injective, ← image_univ,
        ncard_image_of_injective _ (surfQ hQ hr).inj, ncard_univ, Nat.card_fin, h6]
  have h2 : F x ∈ F '' range (surfQ hQ hr).q₀ := by rw [h1]; exact hx
  obtain ⟨y, hy, e⟩ := h2
  rwa [← F.injective e]

/-- the hypotheses of `MarksHalf.exists_map` -/
theorem marksHalf_lshape : Sat22.MarksHalf (surfQ hQ hr).β (lX ha ha1 hb hb1).β
    (unfoldingIso ha ha1 hb hb1 hQ hr) (lDims ha ha1 hb hb1).turn := by
  have h := forgetsRegular_lshape ha ha1 hb hb1 hQ hr
  refine ⟨⟨one_ne_zero, (unfoldingIso ha ha1 hb hb1 hQ hr).continuous, h.mdifferentiableAt,
    fun x hx v => ?_⟩, ?_, (lDims ha ha1 hb hb1).halfTurn.congr (lX_form ha ha1 hb hb1),
    fun x _ => marked_iff_fixed ha ha1 hb hb1 hQ hr x⟩
  · rw [h.form x hx v, Complex.ofReal_one, one_mul]
  · rintro x ⟨j, hj⟩
    obtain ⟨i, h1, -⟩ := h.marked j
    exact ⟨i, (unfoldingIso ha ha1 hb hb1 hQ hr).injective (h1.trans hj)⟩

/-- **"five regular points, which cut every cylinder of the underlying surface of genus two into
two"** (tex 365–367; Lemma 15.2, tex 5673–5684), for all `0 < a, b < 1` and in every direction, the
two axes included.

`f` takes a cylinder of `X_Q` to the cylinder of `X = lX` that contains it, for the identification
`F` of the two surfaces; the core vector is the same (one of the two vectors `± v`).  A cylinder `c`
of `X` contains exactly two cylinders `d₁`, `d₂` of `X_Q`; together they are `c` without one closed
geodesic `γ` of `c`, the middle circle; exactly two of the marked points of `X_Q` lie in `c`, and
both lie on `γ`. -/
theorem lshape_cylinders :
    let F := unfoldingIso ha ha1 hb hb1 hQ hr
    ∃ f : Cylinder (surfQ hQ hr).β → Cylinder (lX ha ha1 hb hb1).β,
      (∀ d, (f d).vec = d.vec ∧ F '' d.band ⊆ (f d).band) ∧
      ∀ c, {d | f d = c}.ncard = 2 ∧ ∃ d₁ d₂ γ, d₁ ≠ d₂ ∧ {d | f d = c} = {d₁, d₂} ∧
        IsClosedGeo (lX ha ha1 hb hb1).β γ c.vec ∧ range γ ⊆ c.band ∧
        F '' d₁.band ∪ F '' d₂.band = c.band \ range γ ∧
        ∃ x y, x ≠ y ∧ x ∈ range γ ∧ y ∈ range γ ∧
          F '' range (surfQ hQ hr).q₀ ∩ c.band = {x, y} := by
  intro F
  have : Nonempty (Fin (lX ha ha1 hb hb1).m) := ⟨⟨0, (lX ha ha1 hb hb1).pos⟩⟩
  obtain ⟨f, h1, h2⟩ := (marksHalf_lshape ha ha1 hb hb1 hQ hr).exists_map
  refine ⟨f, h1, fun c => ⟨?_, h2 c⟩⟩
  obtain ⟨d₁, d₂, γ, h3, h4, -⟩ := h2 c
  rw [h4, ncard_pair h3]

/-- **`N_{X_Q}(L) = 2 N_X(L)`** for every `L` (tex 365–367, with Lemma 15.2) -/
theorem lshape_count (L : ℝ) : (surfQ hQ hr).N L = 2 * (lX ha ha1 hb hb1).N L := by
  obtain ⟨f, h1, h2⟩ := lshape_cylinders ha ha1 hb hb1 hQ hr
  exact Sat22.cylCount_of_two (fun d => by rw [(h1 d).1]) (fun c => by
    obtain ⟨-, d₁, d₂, -, h3, h4, -⟩ := h2 c
    exact ⟨d₁, d₂, h3, h4⟩) L

end Sat19
end RationalBilliards
