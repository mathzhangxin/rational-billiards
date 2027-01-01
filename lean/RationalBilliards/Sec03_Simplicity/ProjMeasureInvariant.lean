/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec03_Simplicity.ProjMeasureSubspace
import RationalBilliards.Sec03_Simplicity.ProjMeasureUnbounded

/-!
# Lemma 3.5: a Zariski dense subgroup preserves no probability measure on projective space

**Lemma 3.5** of the paper: for `k > 1`, a projectively Zariski dense subgroup of `PGL_k(ℝ)` cannot
preserve a probability measure on the projective space `ℙ(ℝ^k)`.

The proof follows the paper.  If a proper projective subspace has positive mass, the group permutes
a finite family of proper subspaces (`not_projZariskiDense_of_subspace`).  Otherwise, if the group
is unbounded modulo scalars, a singular limit of normalized elements pushes the measure into a
proper subspace (`exists_subspace_of_unbounded`).  Finally a group that is bounded modulo scalars
preserves a quadratic form up to scale (`not_projZariskiDense_of_bounded`).

Measures on projective space are represented as in `Sec03_Simplicity/ProjMeasure.lean`: a Borel
probability measure
`ν` on `ℝ^k` with `ν {0} = 0`, of which only the values on cones matter.
-/

open MeasureTheory

namespace RationalBilliards

/-- **Lemma 3.5.** For `k ≥ 2`, a projectively Zariski dense subgroup of `GL_k(ℝ)` preserves no
probability measure on projective space. -/
theorem not_projInvariant_of_projZariskiDense {k : ℕ} (hk : 2 ≤ k) (Γ : Subgroup (GL (Fin k) ℝ))
    (hΓ : ProjZariskiDense (Γ : Set (GL (Fin k) ℝ)))
    (ν : Measure (Fin k → ℝ)) [IsProbabilityMeasure ν] (h0 : ν {0} = 0) :
    ¬ ProjInvariant ν (Γ : Set (GL (Fin k) ℝ)) := by
  intro hinv
  by_cases hb : ∃ B : ℝ, ∀ g ∈ Γ, sqSum (g : Matrix (Fin k) (Fin k) ℝ) ^ k ≤
      B * (g : Matrix (Fin k) (Fin k) ℝ).det ^ 2
  · obtain ⟨B, hB⟩ := hb
    exact not_projZariskiDense_of_bounded hk Γ B hB hΓ
  · push Not at hb
    obtain ⟨W, hW, hpos⟩ := exists_subspace_of_unbounded (Γ : Set (GL (Fin k) ℝ)) ν hinv
      (fun B => by
        obtain ⟨g, hg, hlt⟩ := hb B
        exact ⟨g, hg, hlt⟩)
    exact not_projZariskiDense_of_subspace Γ ν h0 hinv W hW hpos hΓ

end RationalBilliards
