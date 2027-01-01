/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec09_Counting.DiscreteExperiment
import RationalBilliards.Sec08_Matching.PlaqueDensity

/-!
# Lemma 9.2 on the skeleton of a discrete stage

`incPinnedJ_skel24`: the incidence estimates at the retained hits of a discrete stage, from the
disintegration of the earlier laws along the plaque sections given the ergodic label (tex
2893–2899, 3668–3671).
-/

open MeasureTheory Set Filter Metric
open scoped ENNReal MatrixGroups Topology

namespace RationalBilliards
namespace Sat6Stage

open Dynamics Moduli StratumCharts StageChartsV2 StageCodingV3 StageIncV3 StratumDisc
open StratumDisc2 StratumExp Thm18 Thm18.StratumInputs Meas77 StageLossV4 StageForecastV3
  StageTestsV4 StageGoodBlocks StageDiscV7 WitnessLimits DiscreteBuilder GridAtStage
open Thm18.CanonData DiscreteBuilder21 DiscreteBuilder22 DiscreteBuilder23 ChartRestStage
open DiscreteBuilder24 ExperimentCore DiscreteAssembly PatchCharts

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)} {𝔐 : SurfaceModel g κ A}

/-- **The incidence inputs on the skeleton of a discrete stage, from the disintegration of the
plaque data** (see the module docstring) -/
theorem incPinnedJ_skel24 (I : StratumInputs 𝔐 μ)
    {Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)} {p : ℕ} (P : PlaqueAtlas I.G Wf p)
    (ν : Measure (unitAreaLocus A)) [IsFiniteMeasure ν] (hνM : ν (μ.support)ᶜ = 0)
    (hνC : ∀ᵐ x ∂ν, ∀ q : I.G.Mt, I.G.pr q = x → I.G.comp q ∈ I.G.completeC)
    (lab : unitAreaLocus A → Measure (unitAreaLocus A)) (hL : LabelData ν lab)
    (S : Set (Measure (unitAreaLocus A))) (hS : MeasurableSet S) [Fact (ν (lab ⁻¹' S) ≠ 0)]
    {W : ℕ → unitAreaLocus A → ℝ} {Bst : ℝ} {C : CodeIn P}
    (CI : ChartRestIn P (stageMeas ν lab S) W Bst C)
    (sel : ℕ → ℕ → (ℕ × P.𝒜) × (Fin p → ℝ) → ℕ) (hsel : ∀ N j, Measurable (sel N j))
    (hlblS : ∀ᵐ ω ∂ν, ∀ j, PlaqueAtlasT.earlyPt P j ω ∈ PlaqueAtlasT.hitReg P j →
      C.lblR (PlaqueAtlasT.earlyPt P j ω).1 = lab ω)
    {K : DiscreteConstants} (hd : K.d = I.G.V.dV) {E : Set (unitAreaLocus A)}
    (hE : MeasurableSet E) {gq : ℕ} (Cg : ℕ × P.𝒜 → Matrix (Fin I.G.V.dV) (Fin gq) ℝ)
    (hCg : Measurable Cg) (Tp : TestPar) {Kc : Set ((ℕ × P.𝒜) × (Fin p → ℝ))}
    (hKc : MeasurableSet Kc) {Gs : Set (unitAreaLocus A)} (hGs : MeasurableSet Gs)
    {Bad : Set ((ℕ × P.𝒜) × (Fin p → ℝ))} (hBad : MeasurableSet Bad)
    (M : PatchMsg (Pt := ℕ × P.𝒜) W Bst
      (fun j => (stageCR P ν hνM hνC lab S CI.toV2).Hs j ∩ lblG0 ν P C lab)
      (msgS (stageCR P ν hνM hνC lab S CI.toV2) (cellX C sel)) lab p ((ℕ × P.𝒜) × (Fin p → ℝ)))
    {Irt γ lam ε C₁ : ℝ} (hεγ : ε ≤ γ) (hrate : Irt ≤ ((p + 1 : ℕ) : ℝ) + lam) (N : ℕ) (R : ℝ)
    (hterm : ∀ j, ∀ ω ∈ (skel24 I P ν hνM hνC lab hL S hS CI sel hsel hlblS hd hE Cg hCg Tp hKc
        hGs hBad M).Ret N j,
      ‖(Real.exp (-(j : ℝ)))⁻¹ • Fstr I.G P (PlaqueAtlasT.earlyPt P j ω).1
        ((skel24 I P ν hνM hνC lab hL S hS CI sel hsel hlblS hd hE Cg hCg Tp hKc
        hGs hBad M).retMat j ω) (cone1 (PlaqueAtlasT.earlyPt P j ω).2)‖ ≤ R)
    (L : ℕ → (skel24 I P ν hνM hνC lab hL S hS CI sel hsel hlblS hd hE Cg hCg Tp hKc
        hGs hBad M).Ξ → Measure (ℕ × P.𝒜)) [∀ j ζ, SFinite (L j ζ)]
    (hLm : ∀ j, ∀ᵐ ζ ∂(skel24 I P ν hνM hνC lab hL S hS CI sel hsel hlblS hd hE Cg hCg Tp hKc
        hGs hBad M).P, L j ζ univ ≤ 1)
    (c₀ : ℝ≥0∞) (hlaw : ∀ j, ∀ᵐ ζ ∂(skel24 I P ν hνM hνC lab hL S hS CI sel hsel hlblS hd hE Cg
        hCg Tp hKc hGs hBad M).P,
      (((skel24 I P ν hνM hνC lab hL S hS CI sel hsel hlblS hd hE Cg hCg Tp hKc
        hGs hBad M).ρc ζ).restrict ((skel24 I P ν hνM hνC lab hL S hS CI sel hsel hlblS hd hE Cg
        hCg Tp hKc hGs hBad M).Ret N j)).map (PlaqueAtlasT.earlyPt P j) ≤
        c₀ • (L j ζ).prod volume)
    (hCinc : c₀ * ((p + 1 : ℕ) : ℝ≥0∞) * volume (closedBall (0 : Ep p) R) * ENNReal.ofReal C₁ ≤
      ENNReal.ofReal K.Cinc) :
    Nonempty (Sat6Inc.IncPinnedJ (skel24 I P ν hνM hνC lab hL S hS CI sel hsel hlblS hd hE Cg hCg
      Tp hKc hGs hBad M) N Irt γ lam (PlaqueAtlasT.earlyPt P) (Fstr I.G P) ε C₁) := by
  have : PolishSpace (unitAreaLocus A) := Labels.polishSpace_unitAreaLocus (g := g) (κ := κ)
  have : StandardBorelSpace (skel24 I P ν hνM hνC lab hL S hS CI sel hsel hlblS hd hE Cg hCg Tp
      hKc hGs hBad M).X := inferInstanceAs (StandardBorelSpace (unitAreaLocus A))
  have hhit : ∀ j, ∀ ω ∈ (skel24 I P ν hνM hνC lab hL S hS CI sel hsel hlblS hd hE Cg hCg Tp hKc
      hGs hBad M).Ret N j, PlaqueAtlasT.earlyPt P j ω ∈ PlaqueAtlasT.hitReg P j :=
    fun j ω hω => hω.1
  exact ⟨Sat6Dens.IncPinnedJ.ofLaw hεγ hrate
    (fun j ω hω => Fstr_injective I.G P (hhit j ω hω).2 _)
    (fun j => PlaqueAtlasT.measurable_earlyPt P j)
    (fun j => (Sat6Dens.injOn_earlyPt P j).mono fun ω hω => hhit j ω hω) R hterm L hLm c₀ hlaw
    hCinc⟩

end Sat6Stage
end RationalBilliards
