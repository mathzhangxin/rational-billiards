/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec15_LShape.IntegerLSurfaces
import RationalBilliards.Sec15_LShape.Cusps
import RationalBilliards.Sec15_LShape.DiagonalsCount

/-!
# Lemma 15.6 and Proposition 15.9 for the square-tiled surfaces in `H(2)`

`Sq.lemma156`: the formulas (15.6). `Sq.prop159` (tex 5953–5963): for arbitrarily large odd `n`
some primitive orbit of surfaces with `n` squares in `H(2)` has `B > 10/3`. Both for the surfaces
constructed in the files `Sec15_LShape/*.lean`.
-/

open Real Filter Topology Asymptotics

namespace RationalBilliards

/-- **Lemma 15.6** (formulas (15.6)) for the constructed surfaces, without hypothesis -/
theorem Sq.lemma156 : Sq.data.Lemma156 := Sq.diagrams.lemma156

/-- the constructed surfaces satisfy the facts of Section 15.2 -/
noncomputable def Sq.stInputs : STInputs := Sq.data.toSTInputs Sq.lemma156 Sq.hermite

/-- **Proposition 15.9** (tex 5953–5963) for the constructed surfaces, without hypothesis: for
arbitrarily large odd `n`, some primitive orbit of `n`-square surfaces in `H(2)` has `B > 10/3` -/
theorem Sq.prop159 : ∀ N : ℕ, ∃ n, N < n ∧ Odd n ∧
    ∃ O, Sq.stInputs.IsPrimOrbit n O ∧ 10 / 3 < Sq.stInputs.B n O := Sq.stInputs.prop159

end RationalBilliards
