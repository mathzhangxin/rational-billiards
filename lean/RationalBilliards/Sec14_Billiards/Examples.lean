/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec14_Billiards.Polygon

/-!
# The concrete tables of the paper

* `Table.rect a b` — the `a × b` rectangle (Remark 1.5 (3), Example 14.4).
* `Table.LShape a b` — the L-shaped table `Q(a, b)` of Section 1.2 and Section 15: the interior
  of `([0,1] × [0,b]) ∪ ([0,a] × [b,1])`, rescaled to have area one. Its area before rescaling
  is `A = b + a (1 - b)`, and we scale lengths by `1 / √A`.

Points of the plane are complex numbers; `x + y i` is written `⟨x, y⟩`.
-/

open Set Complex

namespace RationalBilliards.Table

/-- The open `a × b` rectangle `(0, a) × (0, b)`, with its four sides oriented counterclockwise. -/
noncomputable def rect (a b : ℝ) : Table where
  carrier := Ioo 0 a ×ℂ Ioo 0 b
  sides := {(⟨0, 0⟩, ⟨a, 0⟩), (⟨a, 0⟩, ⟨a, b⟩), (⟨a, b⟩, ⟨0, b⟩), (⟨0, b⟩, ⟨0, 0⟩)}

/-- The scaling factor `1 / √A` of the L-shaped table, `A = b + a (1 - b)`. -/
noncomputable def lScale (a b : ℝ) : ℝ := 1 / Real.sqrt (b + a * (1 - b))

/-- The L-shaped table `Q(a, b)` of the paper, normalized to area one:
the interior of `([0,1] × [0,b]) ∪ ([0,a] × [b,1])` scaled by `s = 1/√(b + a(1-b))`,
with its six sides oriented counterclockwise. The point `(a, b)` is the reflex vertex. -/
noncomputable def LShape (a b : ℝ) : Table :=
  let s := lScale a b
  { carrier := (Ioo 0 s ×ℂ Ioo 0 (s * b)) ∪ (Ioo 0 (s * a) ×ℂ Ioo 0 s)
    sides := {(⟨0, 0⟩, ⟨s, 0⟩), (⟨s, 0⟩, ⟨s, s * b⟩), (⟨s, s * b⟩, ⟨s * a, s * b⟩),
      (⟨s * a, s * b⟩, ⟨s * a, s⟩), (⟨s * a, s⟩, ⟨0, s⟩), (⟨0, s⟩, ⟨0, 0⟩)} }

end RationalBilliards.Table
