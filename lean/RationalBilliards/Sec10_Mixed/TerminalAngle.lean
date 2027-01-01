/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec08_Matching.GraphOperator

/-!
# The terminal angle of the mixed case

Paper, tex 4192–4201 (`P_Y`).

* `TermAng`: the angle of `T D̃` and `Q` at the terminal point of a source, the one hypothesis of
  the bound of `P_Y` in the mixed case; two facts of linear algebra.
-/

open MeasureTheory Set Filter Topology Matrix
open scoped ENNReal NNReal MatrixGroups

namespace RationalBilliards
namespace Sat16Com

open MixedCase Dynamics Moduli Thm18 GeomAtlas Sat11Com StratumCharts StageChartsV2 Sat14Disc
open StageTestsV4 StageCodingV3 Sat10Len Sat13Disc Sat10Rel Sat14Com Sat15Com
open RelPrefix58 StageIncV3
open Thm18.Cover Thm18.Cover.FlatBundle

section Lin

/-- the Euclidean norm against the sup norm -/
lemma euclLeNorm {d : ℕ} (v : Fin d → ℝ) : eucl v ≤ ((d : ℝ) + 1) * ‖v‖ := by
  refine le_of_sq_le_sq ?_ (by positivity)
  have h : ∀ i, v i * v i ≤ ‖v‖ ^ 2 := fun i => by
    have h1 := norm_le_pi_norm v i
    rw [Real.norm_eq_abs] at h1
    calc v i * v i = |v i| ^ 2 := by rw [sq_abs]; ring
      _ ≤ _ := pow_le_pow_left₀ (abs_nonneg _) h1 2
  rw [MixedCase.eucl_sq]
  calc v ⬝ᵥ v ≤ ∑ _i : Fin d, ‖v‖ ^ 2 := Finset.sum_le_sum fun i _ => h i
    _ = d * ‖v‖ ^ 2 := by simp
    _ ≤ ((d + 1) * ‖v‖) ^ 2 := by
        have h0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
        have h1 : 0 ≤ ‖v‖ ^ 2 := by positivity
        nlinarith [mul_nonneg h0 h1, mul_nonneg (mul_nonneg h0 h0) h1]

/-- the distance to a larger subspace is smaller -/
lemma distTo_anti {d : ℕ} {E E' : Submodule ℝ (Fin d → ℝ)} (h : E ≤ E') (v : Fin d → ℝ) :
    distTo E' v ≤ distTo E v := le_distTo fun _ he => distTo_le _ _ (h he)

end Lin

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)} {𝔐 : SurfaceModel g κ A}

/-- **the angle of `T D̃` and `Q` at the terminal point** (tex 4193–4200: "It is bounded on the
terminal truncations, by compactness and the bound away from zero on the absolute quotient of
`v̂_Y`") at the source `x` of the label `a` -/
def TermAng (G : Cover (g := g) (κ := κ) μ) {Wf : G.Cmp → Submodule ℝ (Fin (G.V.dV - 1) → ℝ)}
    {q : ℕ} (P : PlaqueAtlas G Wf q) (a : ℕ × P.𝒜) (x : Fin q → ℝ) (j : ℕ) (c₀ : ℝ) : Prop :=
  ∀ u, G.ρ (Sat13Rel.trMat G j (P.plaqueEv (a.2, x))) u ∈ planeX P a.2 →
    G.V.Ωf u (G.dev (G.sec (SL2.aSL (j : ℝ) • G.pr (P.plaqueEv (a.2, x))))).2 = 0 →
      ∀ w ∈ relQ G.V (labFrame G P a), eucl w ≤ c₀ * eucl (u + w)

end Sat16Com
end RationalBilliards
