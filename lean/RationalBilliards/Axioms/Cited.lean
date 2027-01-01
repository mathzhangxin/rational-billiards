/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec15_LShape.BirthOfCylinders
import RationalBilliards.Sec15_LShape.McMullenClassificationOdd
import RationalBilliards.Sec15_LShape.VeechFormula

/-!
# Two cited theorems that are proved here

The axioms of the project (`Axioms/External.lean`, `Axioms/ExternalCited.lean`) are theorems of
other papers.  Two
more theorems of other papers, which the paper cites for Theorems 1.8 and 1.9, are proved in the
project:

| `Prop` | source, as the paper gives it | theorem |
|---|---|---|
| `Cited.McMullen` | "McMullen's theorem; see [LR06, Section 2]" | `mcMullen` (`Sec15_LShape/*.lean`) |
| `Cited.Veech` | "formula of Veech, as in [Le06, Lemma 2 and its proof]" | `veech` |

`theorem_1_8`, `theorem_1_9_i`, `theorem_1_9_ii`: Theorems 1.8 and 1.9 from the axiom
[AEZ16, Theorem 1.7 (ii)] alone.

The sources could not be opened here (no network): the texts quoted below are those of the paper
(earlier manuscript snapshot, not included),) and the proofs are not those of the sources.

No `sorry`, no axiom.
-/

open MeasureTheory Set Filter Topology Matrix Asymptotics Real

namespace RationalBilliards
namespace Cited

/-- **McMullen's classification**, the part that the paper uses: "For odd `n ≥ 5` there are two
primitive orbits, distinguished by one or three integral Weierstrass points including the zero
(McMullen's theorem; see [LR06, Section 2])" (tex 5967–5969); [LR06] is S. Lelièvre and E. Royer.

*Not stronger than the quotation*: only "distinguished by" is asked, that is, two primitive orbits
of the same odd degree `n ≥ 5` with the same number of integral Weierstrass points are equal; that
both orbits exist is the other half of `Sq.exists_two_orbits`.  Primitive orbits, square-tiled
surfaces of genus two with one zero and Weierstrass points are the combinatorial objects `Sq.data`,
`Sq.wp` (`Sec15_LShape/*.lean`). -/
def McMullen : Prop := McMullenDistinct Sq.data Sq.wp

/-- **The part of McMullen's classification that the paper uses is a theorem** -/
theorem mcMullen : McMullen := Sq.mcMullenDistinct

/-- **Veech's lattice orbit formula**: "The lattice orbit formula of Veech, as in [Le06, Lemma 2 and
its proof], gives unoriented density `3/π` per squared radius, split among cusps in proportion to
cusp width" (tex 5782–5785); [Le06] is S. Lelièvre; Veech's paper is [Ve89].  For the integer
L-shaped surfaces with coprime widths and coprime heights, after a diagonal map of determinant one
("The same formula for a conjugated stabilizer handles the diagonal map", tex 5786–5787), for each
cusp separately, as the limit of the count over `R²`. -/
def Veech : Prop := Sq.VeechFormula

/-- **Veech's lattice orbit formula is a theorem** -/
theorem veech : Veech := Sq.veechFormula

/-- the inputs of Theorems 1.8 and 1.9 -/
theorem lInputs : LShape.Inputs₄ := ⟨mcMullen, veech⟩

/-- **Theorem 1.8** (tex 400) from the axiom [AEZ16, Theorem 1.7 (ii)] -/
theorem theorem_1_8 :
    ∃ a b : ℝ, Liouville a ∧ Liouville b ∧
      0 < a - 3 / 8 ∧ a - 3 / 8 < 2 ^ (-44 : ℤ) ∧ 0 < b - 5 / 16 ∧ b - 5 / 16 < 2 ^ (-44 : ℤ) ∧
      (∀ C, Tendsto (fun R => ((Table.LShape a b).N R : ℝ) / R ^ 2) atTop (𝓝 C) →
        C = 5 / (4 * π)) ∧
      (∃ᶠ m : ℕ in atTop,
        ((Table.LShape a b).N ((2 : ℝ) ^ m) : ℝ) > (5 / (4 * π) + 1 / m) * 4 ^ m) ∧
      ¬ ∃ C δ : ℝ, 0 < δ ∧ (fun R => ((Table.LShape a b).N R : ℝ) - C * R ^ 2) =O[atTop]
        (fun R => R ^ (2 - δ)) :=
  theorem_1_8_of_inputs₄ lInputs

/-- **Theorem 1.9 (i)** (tex 436) from the axiom [AEZ16, Theorem 1.7 (ii)] -/
theorem theorem_1_9_i (ρ : ℝ → ℝ)
    (hρ : ∀ R, 1 ≤ R → 0 < ρ R ∧ ρ R ≤ 1) (hρ0 : Tendsto ρ atTop (𝓝 0)) :
    ∃ a b : ℝ, 0 < a ∧ a < 1 ∧ 0 < b ∧ b < 1 ∧ ∀ c : ℝ,
      ¬ IsBoundedUnder (· ≤ ·) atTop
        (fun R => |((Table.LShape a b).N R : ℝ) / R ^ 2 - c| / ρ R) :=
  theorem_1_9_i_of_inputs₄ lInputs ρ hρ hρ0

/-- **Theorem 1.9 (ii)** (tex 440) from the axiom [AEZ16, Theorem 1.7 (ii)] -/
theorem theorem_1_9_ii : PolySystem.noPrescribedRate_surfacesStatement :=
  noPrescribedRate_surfaces_of_inputs₄ lInputs

end Cited
end RationalBilliards
