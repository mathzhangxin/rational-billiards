/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec08_Matching.DiscreteAtlasPatches
import RationalBilliards.Sec08_Matching.AlignedCubes
import RationalBilliards.Sec08_Matching.CorrectionRates

/-!
# The partner equation at almost every matched pair of a discrete stage

Paper, tex 2943–2957, 3055–3150, 3224–3246.

* `hit_facts`: at a hit `(a, x)` of a patch the marked source is the point of the plaque, its global
  datum is `glT a`.
-/

open MeasureTheory Set Filter Topology Matrix ProbabilityTheory
open scoped ENNReal NNReal MatrixGroups

namespace RationalBilliards
namespace Sat15Com

open Sat10Len Sat13Disc Sat10Rel Thm18.Cover Thm18.Cover.FlatBundle
open MixedCase Dynamics Moduli Thm18 GeomAtlas Sat11Com StratumCharts StageChartsV2 Sat14Disc
open StageTestsV4 StageCodingV3 ChartRestStage Sat10Inc GeomCharts GeomPatches
open Sat7DiscMsg DiscreteBuilder24 StratumDisc StratumDisc2 StratumSkel PatchCharts Sat9Box

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)} {𝔐 : SurfaceModel g κ A}

section Hit

variable {I : StratumInputs 𝔐 μ} {lab : unitAreaLocus A → Measure (unitAreaLocus A)}
  {Wst : Measure (unitAreaLocus A) → I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)} {p : ℕ}
  (D : AtlasData I.G lab Wst p) (Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)) (n : ℕ)

variable {D Wf n}

/-- **the facts at a hit** (tex 2943–2945, 3687–3689) -/
theorem hit_facts {Ap : Set (Code I.G)} {Gd : ℕ → Set (unitAreaLocus A)} {j : ℕ}
    {a : ℕ × (atl (sub D n) Wf).𝒜} {x : Fin p → ℝ} (h : (a, x) ∈ hitD (sub D n) Wf Ap Gd j)
    (hc : (atl (sub D n) Wf).cmp a.2 ∈ I.G.completeC) {ω : unitAreaLocus A}
    (hω : ω = SL2.aSL (j : ℝ) • I.G.pr ((atl (sub D n) Wf).plaqueEv (a.2, x)))
    (hg : ω ∈ I.G.good) :
    I.G.pr ((atl (sub D n) Wf).plaqueEv (a.2, x)) ∈ I.G.good ∧
      I.G.sec (I.G.pr ((atl (sub D n) Wf).plaqueEv (a.2, x))) =
        (atl (sub D n) Wf).plaqueEv (a.2, x) ∧
      secAtJ I.G j ω = (atl (sub D n) Wf).plaqueEv (a.2, x) ∧
      (PlaqueAtlasT.earlyPt (atl D Wf) j ω).1 = glT D Wf n a := by
  set q := (atl (sub D n) Wf).plaqueEv (a.2, x) with hq
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  have hs : I.G.sec (I.G.pr q) = q := h4
  have h7 : SL2.aSL (-(j : ℝ)) • ω = I.G.pr q := by
    rw [hω, smul_smul, SL2.aSL_mul, neg_add_cancel, SL2.aSL_zero, one_smul]
  have h8 : secAtJ I.G j ω = q := by rw [secAtJ, h7, hs]
  have hga : ω ∈ goodAt I.G j := ⟨hg.2, by
    rw [h7, hs]
    have := (atl (sub D n) Wf).comp_plaqueEv (y := (a.2, x)) hc
    rw [hq, this]; exact hc⟩
  refine ⟨by rw [hω] at hg; exact (I.G.smul_mem_good_iff _ _).1 hg, hs, h8, ?_⟩
  rw [← glT_earlyPt D Wf n j hga]
  congr 1
  have h9 : (atl (sub D n) Wf).earlyPt j ω = (atl (sub D n) Wf).rd q := by
    classical
    rw [PlaqueAtlas.earlyPt, ite_eq_left hga, h7, hs]
  have h10 : (atl (sub D n) Wf).rd q = (a.2, x) := h5
  show ((j, ((atl (sub D n) Wf).earlyPt j ω).1) : ℕ × (atl (sub D n) Wf).𝒜) = a
  rw [h9, h10]
  exact Prod.ext h1.symm rfl

end Hit

/-- **the bounds of the message code at a matched pair of global labels** and a terminal point `Y`
(E/G at a pair; tex 3055–3071): near second rows, the partner's plane is a graph along `𝒩_a ⊕ Q`,
the slope of `D` is at most `κ₂`, `‖H‖ ≤ c₁ D_j` with `D_j = e^{-j} b_j(Y)`. -/
structure CodeBd (I : StratumInputs 𝔐 μ) (FI : FlatInputs I.G)
    (Fl : ∀ k, k ≤ I.G.V.N - 2 → FlatBundle FI 0 → bSub FI k) {r : ℕ} (hr1 : r + 1 ≤ I.G.V.N - 2)
    {Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)} {p : ℕ} (P : PlaqueAtlas I.G Wf p)
    (κ₂ r₀ c₁ : ℝ) (j : ℕ) (Y : unitAreaLocus A) (a a' : ℕ × P.𝒜) : Prop where
  row : ‖labRow I.G P a' - labRow I.G P a‖ ≤ r₀
  htr : IsUnit (annL I.G.V (labFrame I.G P a) (labFrame I.G P a')).det
  low : ∀ c, (∀ z, I.G.V.absP (labFrame I.G P a *ᵥ z) = 0 → c ⬝ᵥ z = 0) →
    eucl (labFrame I.G P a *ᵥ c) ≤ κ₂ * eucl (I.G.V.incl (I.G.V.absP (labFrame I.G P a *ᵥ c)))
  abs : ∀ c, eucl (absProj I.G *ᵥ (gIncL I.G P a a' *ᵥ c)) ≤
    c₁ * (Real.exp (-(j : ℝ)) * bT I FI Fl hr1 j Y) * eucl (labFrame I.G P a *ᵥ c)

end Sat15Com
end RationalBilliards
