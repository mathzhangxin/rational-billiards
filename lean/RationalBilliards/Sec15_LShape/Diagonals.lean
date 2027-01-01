/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec14_Billiards.Examples

/-!
# Generalized diagonals

A *generalized diagonal* of a polygonal table is a billiard trajectory that starts at a vertex,
ends at a vertex and meets no vertex in between (Section 15.1 of the paper; [AEZ16, Section 1.3]).

* `Table.IsDiagonal Q P P' w ℓ` — the trajectory leaving the boundary point `P` in the unit
  direction `w` (pointing into the table) arrives at `P'` after finitely many reflections in open
  sides, and has length `ℓ`.  Since the billiard flow of this project stops at the first point
  that is not in an open side, such a trajectory meets no vertex before `P'`.
* `Table.diagCount Q P P' L` — the number `D(L)` of generalized diagonals from `P` to `P'` of
  length at most `L`.  For `P ≠ P'` each unoriented diagonal joining `P` and `P'` has exactly one
  initial direction at `P`, so this counts unoriented diagonals, as in the paper and in [AEZ16].
* `Table.LShapeCorner a b` — the five convex vertices of the L-shaped table `Q(a, b)`.
* `LExceptional x y` — the exceptional parameters of [AEZ16, Theorem 1.7 (i)].
-/

open Set Filter Topology

namespace RationalBilliards

namespace Table

variable (Q : Table)

/-- The billiard trajectory leaving `P` in the unit direction `w`, pointing into the table,
arrives at the point `P'` after `k` reflections in open sides, for some `k`, and its length
is `ℓ`. -/
def IsDiagonal (P P' w : ℂ) (ℓ : ℝ) : Prop :=
  ‖w‖ = 1 ∧ (∀ᶠ τ in 𝓝[>] (0 : ℝ), P + τ • w ∈ Q.carrier) ∧
    ∃ (k : ℕ) (x : State Unit), Q.billiard.orbit ⟨(), P, w⟩ k = some x ∧
      Q.billiard.hitPoint x = P' ∧
      ℓ = ∑ l ∈ Finset.range (k + 1), Q.billiard.segLength (Q.billiard.orbit ⟨(), P, w⟩ l)

/-- The number of generalized diagonals from `P` to `P'` of length at most `L`
(`Set.ncard` is `0` on infinite sets). -/
noncomputable def diagCount (P P' : ℂ) (L : ℝ) : ℕ :=
  Set.ncard {w : ℂ | ∃ ℓ ≤ L, Q.IsDiagonal P P' w ℓ}

/-- The five convex vertices of the L-shaped table `Q(a, b)`, counterclockwise from the origin.
(The sixth vertex `(s a, s b)`, `s = 1/√A`, is the reflex vertex.) -/
noncomputable def LShapeCorner (a b : ℝ) : Fin 5 → ℂ :=
  ![⟨0, 0⟩, ⟨lScale a b, 0⟩, ⟨lScale a b, lScale a b * b⟩, ⟨lScale a b * a, lScale a b⟩,
    ⟨0, lScale a b⟩]

end Table

/-- The exceptional parameters of [AEZ16, Theorem 1.7 (i)]: `x` and `y` are both rational, or
there is a non-square integer `D > 0` with `x, y ∈ ℚ(√D)` and `x + ȳ = 1`, where `ȳ` is the
Galois conjugate of `y`.  (The condition is symmetric in `x` and `y`.) -/
def LExceptional (x y : ℝ) : Prop :=
  ((∃ p : ℚ, x = p) ∧ ∃ q : ℚ, y = q) ∨
    ∃ D : ℕ, 0 < D ∧ ¬ IsSquare D ∧ ∃ p q p' q' : ℚ,
      x = p + q * Real.sqrt D ∧ y = p' + q' * Real.sqrt D ∧
        (p + q * Real.sqrt D) + (p' - q' * Real.sqrt D) = 1

end RationalBilliards
