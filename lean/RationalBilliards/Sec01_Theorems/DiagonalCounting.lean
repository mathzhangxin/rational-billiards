/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec14_Billiards.DiagonalsAndSaddles
import RationalBilliards.Sec14_Billiards.DiagonalsOfRectangle
import RationalBilliards.Sec01_Theorems.BilliardCounting

/-!
# Theorem 1.6: the generalized diagonals of a rational table

For every rational polygonal domain `Q`, with `X_Q = surfQ hQ hr` the unfolding of area one marked
at the images of all vertices, and `A = |G_Q| area(Q)`:

* `surfQ_sadCount`: division of the lengths by `√A`;
* **`diagonal_identity`**: `D_Q(R)` is finite and `D_Q(R) = |G_Q|⁻¹ N^sc_{X_Q}(R/√A) + O_Q(1)`;
* **`diagonal_asymptotic`**: if `N^sc_{X_Q}(L) ~ π c L²`, then
  `D_Q(R) ~ π c / (|G_Q|² area(Q)) · R²`; `sadCount_of_diagonals`: the converse;
* `rectangle_diagonals`, **`rectangle_saddles`**: for the rectangle with sides `a`, `b`,
  `D_Q(R)/R² → 3/(π a b)`, by a direct count, so that `N^sc_{X_Q}(L) ~ π c L²` with `c = 48/π²`.

No `sorry`, no axiom.
-/

open Set Filter Topology
open scoped Real

namespace RationalBilliards
namespace Sat19

open Moduli Sat18Cnt

variable {Q : Table} (hQ : Q.IsPolygonalDomain) (hr : Q.IsRational)

/-- the saddle connections of `X_Q` of length at most `R/√A` are those of the unfolding of length at
most `R` -/
lemma surfQ_sadCount (R : ℝ) :
    sadCount (surfQ hQ hr).β (R / √(Q.groupOrder * Q.area)) = sadCount (xqTS hQ hr) R := by
  have h1 := sadCount_scaled (unitScale_pos hQ hr) (normQ_spec hQ hr).1 R
  rwa [unitScale, inv_mul_eq_div] at h1

/-- **the unfolding identity for generalized diagonals** (Proposition 14.6 of the
paper from version 20 on; the statement for periodic families is Proposition 14.3, tex 5519–5529):
"Let `D_Q(R)` be the number of generalized diagonals (billiard trajectories in `Q` that start and
end at vertices and meet no vertex in between), counted without orientation, of length at most `R`.
Then `D_Q(R) = |G_Q|⁻¹ N^sc_{X_Q}(R/√A) + O_Q(1)`, `A = |G_Q| area(Q)`."  Here `D_Q(R)` is
`Table.diagonalCount Q R`, `X_Q` is `surfQ hQ hr`, and `N^sc` is `sadCount`; both counts are finite.
`Q` is any rational polygonal domain, holes and slits allowed; the bound holds for every real `R`.
-/
theorem diagonal_identity :
    (∀ R, Q.diagonalCount R < ⊤) ∧ (∀ L, sadCount (surfQ hQ hr).β L < ⊤) ∧
      ∃ K : ℝ, ∀ R, |((Q.diagonalCount R).toNat : ℝ) -
        ((sadCount (surfQ hQ hr).β (R / √(Q.groupOrder * Q.area))).toNat : ℝ) / Q.groupOrder| ≤ K
      := by
  obtain ⟨h1, h2, K, hK⟩ := Table.diagonal_unfolding hQ hr
  refine ⟨h1, fun L => ?_, K, fun R => ?_⟩
  · have h3 := Real.sqrt_pos.2 (unitArea_pos hQ hr)
    have h4 := surfQ_sadCount hQ hr (L * √(Q.groupOrder * Q.area))
    rw [mul_div_cancel_right₀ _ h3.ne'] at h4
    rw [h4]; exact h2 _
  · rw [surfQ_sadCount]; exact hK R

/-- **the generalized diagonals of a rational table** (Theorem 1.6, last assertion): if
`N^sc_{X_Q}(L) ~ π c L²`, then `D_Q(R) ~ π c / (|G_Q|² area(Q)) · R²`.  The hypothesis is the first
part of Theorem 1.6 for the marked surface `X_Q`, with `c = c_sc(μ_{X_Q})`. -/
theorem diagonal_asymptotic {c : ℝ}
    (h : Tendsto (fun L : ℝ => ((sadCount (surfQ hQ hr).β L).toNat : ℝ) / L ^ 2) atTop
      (𝓝 (π * c))) :
    Tendsto (fun R : ℝ => ((Q.diagonalCount R).toNat : ℝ) / R ^ 2) atTop
      (𝓝 (π * c / ((Q.groupOrder : ℝ) ^ 2 * Q.area))) := by
  obtain ⟨-, -, K, hK⟩ := diagonal_identity hQ hr
  have hA := unitArea_pos hQ hr
  have hsA := Real.sqrt_pos.2 hA
  have hG : 0 < (Q.groupOrder : ℝ) := by
    rcases (Nat.cast_nonneg (α := ℝ) Q.groupOrder).eq_or_lt with h0 | h0
    · rw [← h0, zero_mul] at hA; exact absurd hA (lt_irrefl _)
    · exact h0
  have harea := area_pos hQ
  have h1 : Tendsto (fun R : ℝ => R / √(Q.groupOrder * Q.area)) atTop atTop :=
    tendsto_id.atTop_div_const hsA
  have h2 := (h.comp h1).div_const ((Q.groupOrder : ℝ) * (Q.groupOrder * Q.area))
  have h3 : Tendsto (fun R : ℝ => K / R ^ 2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop two_ne_zero)
  rw [show π * c / ((Q.groupOrder : ℝ) ^ 2 * Q.area) =
    π * c / ((Q.groupOrder : ℝ) * (Q.groupOrder * Q.area)) by ring_nf]
  refine tendsto_of_tendsto_of_dist h2 ?_
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ h3
  filter_upwards [eventually_gt_atTop 0] with R hR
  have hR2 : 0 < R ^ 2 := by positivity
  have h4 := hK R
  rw [abs_sub_comm] at h4
  rw [Real.dist_eq, Function.comp_apply, le_div_iff₀ hR2]
  refine le_trans (le_of_eq ?_) h4
  rw [← abs_of_pos hR2, ← abs_mul, abs_of_pos hR2]
  congr 1
  rw [div_pow, Real.sq_sqrt hA.le]
  field_simp

/-- the converse of `diagonal_asymptotic`: the count of the generalized diagonals of `Q` gives the
count of the saddle connections of `X_Q` -/
theorem sadCount_of_diagonals {d : ℝ}
    (h : Tendsto (fun R : ℝ => ((Q.diagonalCount R).toNat : ℝ) / R ^ 2) atTop (𝓝 d)) :
    Tendsto (fun L : ℝ => ((sadCount (surfQ hQ hr).β L).toNat : ℝ) / L ^ 2) atTop
      (𝓝 ((Q.groupOrder : ℝ) ^ 2 * Q.area * d)) := by
  obtain ⟨-, -, K, hK⟩ := diagonal_identity hQ hr
  have hA := unitArea_pos hQ hr
  have hsA := Real.sqrt_pos.2 hA
  have hG : 0 < (Q.groupOrder : ℝ) := by
    rcases (Nat.cast_nonneg (α := ℝ) Q.groupOrder).eq_or_lt with h0 | h0
    · rw [← h0, zero_mul] at hA; exact absurd hA (lt_irrefl _)
    · exact h0
  have h1 : Tendsto (fun L : ℝ => √(Q.groupOrder * Q.area) * L) atTop atTop :=
    tendsto_id.const_mul_atTop hsA
  have h2 := (h.comp h1).const_mul ((Q.groupOrder : ℝ) ^ 2 * Q.area)
  have h3 : Tendsto (fun L : ℝ => Q.groupOrder * K / L ^ 2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop two_ne_zero)
  refine tendsto_of_tendsto_of_dist h2 (squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg)
    ?_ h3)
  filter_upwards [eventually_gt_atTop 0] with L hL
  have hL2 : 0 < L ^ 2 := by positivity
  have h4 := hK (√(Q.groupOrder * Q.area) * L)
  rw [mul_div_cancel_left₀ _ hsA.ne'] at h4
  rw [Real.dist_eq, Function.comp_apply, le_div_iff₀ hL2, ← abs_of_pos hL2, ← abs_mul,
    abs_of_pos hL2]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h4 hG.le)
  rw [← abs_of_pos hG, ← abs_mul, abs_of_pos hG]
  congr 1
  have harea := area_pos hQ
  rw [mul_pow, Real.sq_sqrt hA.le]
  field_simp

/-! ### The rectangle -/

/-- **the generalized diagonals of the `a × b` rectangle**: `D_Q(R)` is finite and
`D_Q(R)/R² → 3/(π a b)`; the count is direct (each of the four corners has one diagonal in the
direction of each coprime pair `m, n ≥ 1`, of length `|(a m, b n)|`, and every diagonal is counted
from both ends) and does not use the unfolding -/
theorem rectangle_diagonals {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (∀ R, (Table.rect a b).diagonalCount R < ⊤) ∧
      (∀ R, ((Table.rect a b).diagonalCount R).toNat = 2 * {p : ℕ × ℕ | 0 < p.1 ∧ 0 < p.2 ∧
        Nat.Coprime p.1 p.2 ∧ √((a * p.1) ^ 2 + (b * p.2) ^ 2) ≤ R}.ncard) ∧
      Tendsto (fun R : ℝ => (((Table.rect a b).diagonalCount R).toNat : ℝ) / R ^ 2) atTop
        (𝓝 (3 / (π * a * b))) :=
  ⟨Table.diagonalCount_lt_top (Table.rect_isPolygonalDomain a b ha hb)
    (Table.rect_isRational a b ha hb), Rect.diagonalCount_eq ha hb,
    Rect.diagonal_asymptotic ha hb⟩

/-- **the constant of the torus with four marked points**: for the unfolding `X_Q` of the rectangle,
`N^sc_{X_Q}(L) ~ π c L²` with `c = 48/π²`.  Direct count on the torus, as a check (not proved in
this file): from each of the four points there is one oriented saddle connection for each primitive
vector of half the period lattice, which has covolume `1/4`, so the count without orientation is
`(1/2) · 4 · (6/π²) · 4 π L² = 48 L²/π`. -/
theorem rectangle_saddles {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Tendsto (fun L : ℝ => ((sadCount (surfQ (Table.rect_isPolygonalDomain a b ha hb)
      (Table.rect_isRational a b ha hb)).β L).toNat : ℝ) / L ^ 2) atTop (𝓝 (π * (48 / π ^ 2))) := by
  have h := sadCount_of_diagonals (Table.rect_isPolygonalDomain a b ha hb)
    (Table.rect_isRational a b ha hb) (Rect.diagonal_asymptotic ha hb)
  have hπ := Real.pi_pos
  rw [groupOrder_rect ha hb, area_rect ha hb] at h
  convert h using 2
  push_cast; field_simp; norm_num

end Sat19
end RationalBilliards
