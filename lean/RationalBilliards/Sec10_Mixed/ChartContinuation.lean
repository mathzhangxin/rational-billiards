/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec10_Mixed.EnlargedDisintegration
import RationalBilliards.Sec08_Matching.PartnerContinuation

/-!
# Chart continuation at a visit of the mixed stage

"Choose these constants sufficiently small for interpolation. … Chart continuation gives the common
matrix" (tex 4263–4273), and Convention 7.1 (tex 3135–3150): `SrcCont` is the setting at a source
and a second point of its patch, in which both have the same return matrix.
-/

open MeasureTheory Set Filter Topology Matrix Metric
open scoped ENNReal NNReal MatrixGroups

namespace RationalBilliards
namespace Sat16Mix

open Dynamics Moduli Thm18 GeomAtlas Sat11Com Sat9Box GeomIn717 Sat10Inc Sat13Rel StageCodingV3

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)}

/-- **a number small enough for chart continuation** (C, tex 4263–4270: "Choose these constants
sufficiently small for interpolation") -/
def ContTh (G : Cover (g := g) (κ := κ) μ) (K L : Set G.Mt) (ρ θ : ℝ) : Prop :=
  0 < θ ∧ ∀ (j : ℕ) (p p' : G.Mt) (w : Fin G.V.dV → ℝ) (ω r : ℝ), p ∈ K →
    G.pr p ∈ G.good → G.sec (SL2.aSL (j : ℝ) • G.pr p) ∈ L → SameSheet G ρ r p p' →
    (G.dev p').1 = ω⁻¹ • ((G.dev p).1 + w) → |ω - 1| ≤ θ → ‖(G.dev p').2 - (G.dev p).2‖ ≤ θ →
    Real.exp j * ‖G.ρ (trMat G j p)⁻¹ w‖ ≤ θ → trMat G j p' = trMat G j p

/-- **The setting of the continuation at a source `ω` and a point `ω'`** (C): the marked earlier and
terminal points of `ω` are in compact sets, the second inside the fundamental domain, the marked
earlier points of `ω, ω'` are in one sheet with margin `ρ` ("Take the patches small enough"), and
`θ` is small enough for these sets -/
def SrcCont (G : Cover (g := g) (κ := κ) μ) (j : ℕ) (ω ω' : unitAreaLocus A) (θ : ℝ) : Prop :=
  ∃ (K L : Set G.Mt) (ρ r : ℝ), IsCompact K ∧ IsCompact L ∧ L ⊆ interior (fdom G) ∧ 0 < ρ ∧
    ContTh G K L ρ θ ∧ secAtJ G j ω ∈ K ∧ G.sec ω ∈ L ∧
    SameSheet G ρ r (secAtJ G j ω) (secAtJ G j ω')

variable {G : Cover (g := g) (κ := κ) μ}

/-- the flat matrix of `ω` between the visit `j` and the time zero is that of its marked earlier
point -/
lemma γint_visit {j : ℕ} {ω : unitAreaLocus A} (hω : ω ∈ G.good) :
    γint G j 0 ω = (trMat G j (secAtJ G j ω))⁻¹ := by
  have h0 : SL2.aSL (-((0 : ℕ) : ℝ)) • ω = ω := by
    rw [Nat.cast_zero, neg_zero, SL2.aSL_zero, one_smul]
  have h1 := G.deckElt_spec (SL2.aSL (((0 : ℕ) : ℝ) - j)) hω
  have h2 : γint G j 0 ω = G.deckElt (SL2.aSL (((0 : ℕ) : ℝ) - j)) ω := by rw [γint, h0]
  rw [← h2] at h1
  have e0 : ((0 : ℕ) : ℝ) - j = -(j : ℝ) := by rw [Nat.cast_zero, zero_sub]
  rw [e0] at h1
  have hq : γint G j 0 ω • SL2.aSL (j : ℝ) • secAtJ G j ω = G.sec ω := by
    rw [G.deck_comm, secAtJ, h1, smul_smul, SL2.aSL_mul, add_neg_cancel, SL2.aSL_zero, one_smul]
  have hq' : SL2.aSL (j : ℝ) • secAtJ G j ω = (γint G j 0 ω)⁻¹ • G.sec ω := by
    rw [← hq, inv_smul_smul]
  have hpr : G.pr (SL2.aSL (j : ℝ) • secAtJ G j ω) = ω := by
    rw [hq', G.pr_deck, G.pr_sec _ (hω.2)]
  rw [trMat, Sat15Com.mk_unique' (γ := (γint G j 0 ω)⁻¹) (by rw [hpr, ← hq']), inv_inv]

/-- **Chart continuation gives the common matrix** (tex 4269–4273): `x' = c⁻¹ (x + v)`, `|c - 1|`,
`|y' - y|` and `e^j |T v|` at most `θ` -/
theorem SrcCont.γint_eq {j : ℕ} {ω ω' : unitAreaLocus A} {θ : ℝ} (h : SrcCont G j ω ω' θ)
    (hω : ω ∈ G.good) (hω' : ω' ∈ G.good) {v : Fin G.V.dV → ℝ} {c : ℝ}
    (hx : (rows G j ω').1 = c⁻¹ • ((rows G j ω).1 + v)) (hc : |c - 1| ≤ θ)
    (hy : ‖(rows G j ω').2 - (rows G j ω).2‖ ≤ θ)
    (hv : Real.exp j * ‖G.ρ (γint G j 0 ω) v‖ ≤ θ) : γint G j 0 ω' = γint G j 0 ω := by
  obtain ⟨K, L, ρ, r, -, -, -, -, ⟨-, hθ⟩, hK, hL, hs⟩ := h
  have hj : SL2.aSL (-(j : ℝ)) • ω ∈ G.good := (G.smul_mem_good_iff _ _).2 hω
  have hpr : G.pr (secAtJ G j ω) = SL2.aSL (-(j : ℝ)) • ω := G.pr_sec _ (hj.2)
  have hY : SL2.aSL (j : ℝ) • G.pr (secAtJ G j ω) = ω := by
    rw [hpr, smul_smul, SL2.aSL_mul, add_neg_cancel, SL2.aSL_zero, one_smul]
  rw [γint_visit hω, γint_visit hω', hθ j _ _ v c r hK (by rw [hpr]; exact hj) (by rw [hY]; exact
      hL)
    hs hx hc hy (by rwa [γint_visit hω] at hv)]

end Sat16Mix
end RationalBilliards
