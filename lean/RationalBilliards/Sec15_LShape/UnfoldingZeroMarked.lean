/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec15_LShape.NoRateSurfaces
import RationalBilliards.Sec15_LShape.LSurfaceGenus

/-!
# The unfolding of the L-shaped table with only its zero marked

"Unfold the area-one billiard in four copies, forget the five regular vertex marks and divide
lengths by two.  The resulting area-one surface `X` lies in `H(2)`, and its only marked point is its
zero" (tex 5656–5658).  This is the L-shape of the table itself, with opposite sides glued by
translations.  It is presented here by three rectangles (`Dims.surf` in
`Sec15_LShape/LSurface.lean`, `lDims`); all their corners are the zero.

* `Dims.isDZ`: genus two, one zero of angle `6π`; `area_lDims`: area one.
-/

open Set Module MeasureTheory Filter Asymptotics Topology

namespace RationalBilliards

/-- (D) the dimensions of the table `Q(a, b)`, normalized to area one -/
noncomputable def lDims {a b : ℝ} (ha : 0 < a) (ha1 : a < 1) (hb : 0 < b) (hb1 : b < 1) :
    PolySystem.Dims :=
  have hs : 0 < Table.lScale a b := div_pos one_pos (Real.sqrt_pos.2
    (add_pos hb (mul_pos ha (sub_pos.2 hb1))))
  { a₀ := Table.lScale a b * a
    a₁ := Table.lScale a b * (1 - a)
    b₀ := Table.lScale a b * b
    b₁ := Table.lScale a b * (1 - b)
    ha₀ := mul_pos hs ha
    ha₁ := mul_pos hs (sub_pos.2 ha1)
    hb₀ := mul_pos hs hb
    hb₁ := mul_pos hs (sub_pos.2 hb1) }

/-- "It has area one" (tex 6224) -/
theorem area_lDims {a b : ℝ} (ha : 0 < a) (ha1 : a < 1) (hb : 0 < b) (hb1 : b < 1) :
    (lDims ha ha1 hb hb1).surf.area = 1 := by
  have hA : 0 < b + a * (1 - b) := add_pos hb (mul_pos ha (sub_pos.2 hb1))
  have h : Table.lScale a b ^ 2 * (b + a * (1 - b)) = 1 := by
    unfold Table.lScale
    rw [div_pow, Real.sq_sqrt hA.le, one_pow, one_div, inv_mul_cancel₀ hA.ne']
  rw [PolySystem.Dims.area_surf]
  show Table.lScale a b * a * (Table.lScale a b * b) +
    Table.lScale a b * (1 - a) * (Table.lScale a b * b) +
    Table.lScale a b * a * (Table.lScale a b * (1 - b)) = 1
  linear_combination h

/-- **The first equality of Lemma 15.2** (tex 5664–5670), proved in
`Sec15_LShape/CylinderCountZeroMarked.lean`
(`lShapeHalfCount`): "Off the horizontal and vertical directions, `N_Q(R) = N_X(R/2)/2` … The
excluded directions have bounded counts", for the surface `X` with only its zero marked -/
def LShapeHalfCountStatement : Prop :=
  ∀ (a b : ℝ) (ha : 0 < a) (ha1 : a < 1) (hb : 0 < b) (hb1 : b < 1), ∃ K : ℝ, ∀ R : ℝ,
    |((Table.LShape a b).N R : ℝ) - 1 / 2 * ((lDims ha ha1 hb hb1).surf.count (R / 2) : ℝ)| ≤ K

/-- `Φ_Q(R) = Φ_X(R/2)/8 + O(R⁻²)` (tex 6225–6227), from Lemma 15.2 -/
theorem lShapeUnfolds (h : LShapeHalfCountStatement) : LShapeUnfoldsStatement := by
  intro a b ha ha1 hb hb1
  obtain ⟨K, hK⟩ := h a b ha ha1 hb hb1
  refine ⟨Fin 3, inferInstance, (lDims ha ha1 hb hb1).surf, (lDims ha ha1 hb hb1).isDZ,
    by rw [area_lDims]; exact one_pos, IsBigO.of_bound K ?_⟩
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
  have h1 : ((Table.LShape a b).N R : ℝ) / R ^ 2 -
      1 / 8 * (lDims ha ha1 hb hb1).surf.rate (R / 2) =
      (((Table.LShape a b).N R : ℝ) -
        1 / 2 * ((lDims ha ha1 hb hb1).surf.count (R / 2) : ℝ)) * (R ^ 2)⁻¹ := by
    unfold PolySystem.rate
    field_simp
    ring
  rw [h1, norm_mul]
  exact mul_le_mul_of_nonneg_right (hK R) (norm_nonneg _)

end RationalBilliards
