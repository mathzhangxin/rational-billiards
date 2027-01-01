/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec03_Simplicity.Setup

/-!
# Section 3.3: the flags along one group orbit

For a point `x`, the backward flags at the points `ū_ξ x` and the forward flags at the points
`u_η x` are transported to the fibre at `x` by the cocycle.  This gives two one-parameter
families of flags in one symplectic space, `orbΦ ξ x` and `orbΦ' η x`, to which the argument of
Section 3.4 (`four_flags`) is applied.
-/

open MeasureTheory
open scoped MatrixGroups

namespace RationalBilliards

namespace SimplicitySetup

variable {N m k : ℕ} {Ω : Type*} [MeasurableSpace Ω] [MulAction SL(2, ℝ) Ω]
  (S : SimplicitySetup Ω N m k)

/-- The backward flag at `ū_ξ x`, transported to the fibre at `x`. -/
noncomputable def orbΦ (ξ : ℝ) (x : Ω) : Matrix (Fin N) (Fin m ⊕ Fin k) ℝ :=
  (S.A (SL2.ubarSL ξ) x)⁻¹ * S.Φ (SL2.ubarSL ξ • x)

/-- The forward flag at `u_η x`, transported to the fibre at `x`. -/
noncomputable def orbΦ' (η : ℝ) (x : Ω) : Matrix (Fin N) (Fin m ⊕ Fin k) ℝ :=
  (S.A (SL2.uSL η) x)⁻¹ * S.Φ' (SL2.uSL η • x)

end SimplicitySetup

end RationalBilliards
