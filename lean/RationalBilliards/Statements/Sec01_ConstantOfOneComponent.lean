/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Statements.Sec01_ConstantOfH2
import RationalBilliards.Sec01_Theorems.SurfacesOfOneComponent

/-!
# Remark 1.5 (4): `10/π²` is the constant of one component of `H(2)`

Paper v14, tex 368–371.  `Statements/Sec01_ConstantOfH2.lean` proves that `10/π²` is the cylinder
Siegel–Veech constant of the component of `H(2)` that contains the L-shaped surface `lX a b`, for
each pair `(a, b)`.  Here it is added that this is the same component for all pairs.

No `sorry`; the axioms are those of `remark_1_5_4_stratum`, the statement on the component uses none
(`Generic.lX_one_component`).
-/

open MeasureTheory Set Filter Topology Dynamics Function
open scoped Manifold MatrixGroups ENNReal Real

namespace RationalBilliards
namespace Paper

open Moduli Sec13 Sat13 Sat18Cnt Sat19 Generic

/-- **Remark 1.5 (4), last sentence, for one component** (tex 370–371): `10/π²` is "the cylinder
Siegel–Veech constant … of the stratum `H(2)`".

There is a finite level cover `P` of a component of `H(2)` such that every L-shaped surface
`lX a b` of area one, `0 < a, b < 1`, is a point of `P`, and the constant `c_cyl` of the Masur–Veech
probability measure `ν` of this component is `10/π²`.  Every level cover that contains one of these
surfaces is of this kind (`Generic.lX_one_component`, `remark_1_5_4_stratum`).

*Difference from the paper.*  "The stratum `H(2)`" is here the component that contains the L-shaped
surfaces.  That `H(2)` has no other component is not used here; it is `h2_connected`
(`Statements/Sec01_ConstantOfWholeH2.lean`). -/
theorem remark_1_5_4_one_component : ∃ P : StratumPt 2 (![2] : Fin 1 → ℕ),
    (∀ (a b : ℝ) (ha : 0 < a) (ha1 : a < 1) (hb : 0 < b) (hb1 : b < 1),
      ∃ y : unitAreaLocus P.A, StratumPt.IsPt (lX ha ha1 hb hb1) (P.at y)) ∧
    (∃! ν : Measure (unitAreaLocus P.A), IsMasurVeech 2 (![2] : Fin 1 → ℕ) ν) ∧
    ∀ ν : Measure (unitAreaLocus P.A), IsMasurVeech 2 (![2] : Fin 1 → ℕ) ν →
      ccyl (ν.map P.𝔐.proj) (cylN P.𝔐) = ENNReal.ofReal (10 / π ^ 2) := by
  have h0 : (0 : ℝ) < 1 / 2 := by norm_num
  have h1 : (1 / 2 : ℝ) < 1 := by norm_num
  obtain ⟨⟨P, hP⟩, h⟩ := remark_1_5_4_stratum h0 h1 h0 h1
  exact ⟨P, fun a b ha ha1 hb hb1 => lX_one_component h0 h1 h0 h1 hP ha ha1 hb hb1, h P hP⟩

end Paper
end RationalBilliards
