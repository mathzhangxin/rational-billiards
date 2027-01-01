/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Statements.Sec14
import RationalBilliards.Sec01_Theorems.ConstantsCompared

/-!
# The tori marked at their points of order dividing `n`: they exist, and their two constants

Paper, Remark 1.7 (2) and Example 14.7 (from version 21 on): "For the torus marked at its points of
order dividing `n`: `c_cyl = 3n/π²`, `c_sc = 3n⁴/π²`, so the quotient is `n³`."  The theorems
`Sat19.ccyl_torsion`, `Sat19.csc_torsion`, `Sat19.csc_eq_cube_mul_ccyl` are stated for a marked
surface `Z` with `IsTorusN`; `exists_torsion_torus` gives such a surface, of area one, for every
lattice of covolume one and every `n ≥ 1`, and `torsion_constants` is the sentence of the paper for
it.

No `sorry`, no axiom of its own.
-/

open MeasureTheory Dynamics
open scoped MatrixGroups ENNReal Real

namespace RationalBilliards
namespace Paper

open Moduli Sec13 Sat13 Sat18Cnt Sat19

/-- **the torus of a lattice of covolume one, marked at its `n²` points of order dividing `n`**, is
a marked surface of area one; the lattice is spanned by the columns of `k` -/
theorem exists_torsion_torus (k : SL(2, ℝ)) {n : ℕ} (hn : n ≠ 0) : ∃ Z : MarkedSurface,
    Z.m = n * n ∧ (∀ i, Z.κ i = 0) ∧
      ∃ T, IsTorusN Z.β (Sat18Cnt.col k 0) (Sat18Cnt.col k 1) T n :=
  ⟨⟨Tor, n * n, fun _ => 0, orgN n, torTSN k n, orgN_injective n,
    Nat.one_le_iff_ne_zero.2 (mul_ne_zero hn hn),
    (show flatArea (torTSN k n) = flatArea (torTS k) from rfl).trans (flatArea_torTS k)⟩,
    rfl, fun _ => rfl, _, isTorusN_torTSN k hn⟩

/-- **the two constants of the torus marked at its points of order dividing `n`**: `μ_X` exists, and
`c_cyl(μ_X) = 3n/π²`, `c_sc(μ_X) = 3n⁴/π²`, `c_sc(μ_X)/c_cyl(μ_X) = n³` -/
theorem torsion_constants {Z : MarkedSurface} {n : ℕ} {k : SL(2, ℝ)} {T : ℂ → Z.T₀}
    (hZ : IsTorusN Z.β (Sat18Cnt.col k 0) (Sat18Cnt.col k 1) T n) :
    (∃ (g : ℕ) (P : StratumPt g Z.κ) (ν : Measure P.𝔐.Stratum), P.IsPt Z ∧ IsMuX P ν) ∧
    ∀ (g : ℕ) (P : StratumPt g Z.κ) (ν : Measure P.𝔐.Stratum), P.IsPt Z → IsMuX P ν →
      ccyl ν (cylN P.𝔐) = ENNReal.ofReal (3 * n / π ^ 2) ∧
      csc ν = ENNReal.ofReal (3 * n ^ 4 / π ^ 2) ∧
      (csc ν).toReal / (ccyl ν (cylN P.𝔐)).toReal = (n : ℝ) ^ 3 :=
  ⟨(saddle_connections Z).1, fun _ _ _ hP hν =>
    ⟨ccyl_torsion hZ hP hν, csc_torsion hZ hP hν, (csc_eq_cube_mul_ccyl hZ hP hν).2⟩⟩

end Paper
end RationalBilliards
