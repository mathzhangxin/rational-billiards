/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec01_Theorems.SaddleConnectionCounting
import RationalBilliards.Sec01_Theorems.DiagonalCounting

/-!
# Theorem 1.6 for billiards: the number of generalized diagonals is asymptotically quadratic

* **`generalized_diagonals`**: for every rational polygonal domain `Q`,
  `D_Q(R) ~ π c_sc(μ_{X_Q}) / (|G_Q|² area(Q)) · R²`, and the constant is positive and finite;
* **`csc_rectangle`**: for the unfolding of a rectangle `c_sc(μ_{X_Q}) = 48/π²`, and the constant of
  the `a × b` rectangle is `3/(π a b)`.
-/

open MeasureTheory Filter Topology
open scoped Real ENNReal

namespace RationalBilliards
namespace Sat19

open Moduli Sat18Cnt

/-- (D) the constant of the generalized diagonals of `Q`:
`π c / (|G_Q|² area(Q))`, `c = c_sc(μ_{X_Q})` -/
noncomputable def DQ (Q : Table) (c : ℝ≥0∞) : ℝ :=
  π * c.toReal / ((Q.groupOrder : ℝ) ^ 2 * Q.area)

variable {Q : Table}

/-- **Theorem 1.6, the assertion on billiards** -/
theorem generalized_diagonals (hQ : Q.IsPolygonalDomain) (hr : Q.IsRational) {g : ℕ}
    {P : StratumPt g (surfQ hQ hr).κ} {ν : Measure P.𝔐.Stratum} (hP : P.IsPt (surfQ hQ hr))
    (hν : IsMuX P ν) :
    0 < DQ Q (csc ν) ∧
    Tendsto (fun R : ℝ => ((Q.diagonalCount R).toNat : ℝ) / R ^ 2) atTop (𝓝 (DQ Q (csc ν))) := by
  obtain ⟨h1, h2, -, h3, -⟩ := (saddle_connections (surfQ hQ hr)).2 g P ν hP hν
  refine ⟨?_, diagonal_asymptotic hQ hr h3⟩
  have hA := unitArea_pos hQ hr
  have hG : (Q.groupOrder : ℝ) ≠ 0 := fun h => by rw [h, zero_mul] at hA; exact lt_irrefl _ hA
  have h4 := ENNReal.toReal_pos h1.ne' h2.ne
  have h5 := area_pos hQ
  have h6 := Real.pi_pos
  rw [DQ]; positivity

/-- **the rectangle**: `c_sc(μ_{X_Q}) = 48/π²`, and the constant is `3/(π a b)` -/
theorem csc_rectangle {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {g : ℕ}
    {P : StratumPt g (surfQ (Table.rect_isPolygonalDomain a b ha hb)
      (Table.rect_isRational a b ha hb)).κ} {ν : Measure P.𝔐.Stratum}
    (hP : P.IsPt (surfQ (Table.rect_isPolygonalDomain a b ha hb)
      (Table.rect_isRational a b ha hb))) (hν : IsMuX P ν) :
    csc ν = ENNReal.ofReal (48 / π ^ 2) ∧ DQ (Table.rect a b) (csc ν) = 3 / (π * a * b) := by
  obtain ⟨h1, h2, -, h3, -⟩ := (saddle_connections _).2 g P ν hP hν
  refine ⟨?_, tendsto_nhds_unique (generalized_diagonals _ _ hP hν).2
    (rectangle_diagonals ha hb).2.2⟩
  have h4 := mul_left_cancel₀ Real.pi_ne_zero (tendsto_nhds_unique h3 (rectangle_saddles ha hb))
  rw [← h4, ENNReal.ofReal_toReal h2.ne]

end Sat19
end RationalBilliards
