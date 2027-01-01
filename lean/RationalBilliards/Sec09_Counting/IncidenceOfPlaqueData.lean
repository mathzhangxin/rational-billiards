/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec09_Counting.IncidenceDiscreteStage

/-!
# Lemma 9.2 at the level of the plaque data of a discrete stage

`IncLawJ`: the density of the plaque data along the sections, conditionally on the ergodic label
("Integrate it against the conditional outer-label subprobability measure", tex 3668–3672; "Its
normalizing volume lies between two positive patch constants", tex 2891–2892), from which Lemma 9.2
follows.
-/

open MeasureTheory Set Filter Metric
open scoped ENNReal MatrixGroups Topology

namespace RationalBilliards
namespace Sat7DiscInc

open ExperimentCore DiscreteAssembly StratumDisc StageIncV3 StageGoodBlocks

section Generic

variable {K : DiscreteConstants} {p₀ : ℝ} {p d : ℕ} {𝒜 : Type} [MeasurableSpace 𝒜]

/-- **The incidence inputs at the level of the plaque data** (see the module docstring). The outer
label measure `L j ζ` depends on the visit `j` (tex 3658; with one measure for all visits the
inputs are contradictory) and on the ergodic label `ζ`; its mass is at most one ("The mass of this
subprobability measure is at most one", tex 3671). -/
structure IncLawJ (S : Skeleton K p₀) (N : ℕ) (γ : ℝ) (pl : ℕ → S.X → 𝒜 × (Fin p → ℝ))
    (F : 𝒜 → S.𝒯 → (Ep p →ₗ[ℝ] Vd d)) (ε C₁ : ℝ) where
  hεγ : ε ≤ γ
  R : ℝ
  hterm : ∀ j, ∀ ω ∈ S.Ret N j,
    ‖(Real.exp (-(j : ℝ)))⁻¹ • F (pl j ω).1 (S.retMat j ω) (cone1 (pl j ω).2)‖ ≤ R
  L : ℕ → S.Ξ → Measure 𝒜
  hL : ∀ j, ∀ᵐ ζ ∂S.P, L j ζ univ ≤ 1
  c₀ : ℝ≥0∞
  hlaw : ∀ j, ∀ᵐ ζ ∂S.P,
    ((S.ρc ζ).restrict (S.Ret N j)).map (pl j) ≤ c₀ • (L j ζ).prod volume
  hCinc : c₀ * ((p + 1 : ℕ) : ℝ≥0∞) * volume (closedBall (0 : Ep p) R) * ENNReal.ofReal C₁ ≤
    ENNReal.ofReal K.Cinc

open Classical in
/-- the outer label measures cut to mass at most one at every label -/
noncomputable def cutL (L : Measure 𝒜) : Measure 𝒜 := if L univ ≤ 1 then L else 0

lemma cutL_univ_le (L : Measure 𝒜) : cutL L univ ≤ 1 := by
  unfold cutL; split_ifs with h
  · exact h
  · simp

lemma cutL_eq {L : Measure 𝒜} (h : L univ ≤ 1) : cutL L = L := by
  unfold cutL; exact ite_eq_left h

instance (L : Measure 𝒜) : IsFiniteMeasure (cutL L) :=
  ⟨(cutL_univ_le L).trans_lt ENNReal.one_lt_top⟩

end Generic

open Dynamics Moduli StratumCharts StageChartsV2 StageCodingV3
open StratumDisc2 StratumExp Thm18 Thm18.StratumInputs Meas77 StageLossV4 StageForecastV3
  StageTestsV4 StageDiscV7 WitnessLimits DiscreteBuilder GridAtStage
open Thm18.CanonData DiscreteBuilder21 DiscreteBuilder22 DiscreteBuilder23 ChartRestStage
open DiscreteBuilder24 PatchCharts

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)} {𝔐 : SurfaceModel g κ A}

/-- **The incidence inputs of Lemma 9.2 on the skeleton of a stage from the plaque data**
(`Sat6Stage.incPinnedJ_skel24`); `hrate`: the incidence rate is the dimension of the plaque planes
plus the rate of the sections (tex 4078). -/
theorem IncLawJ.toIncJ {I : StratumInputs 𝔐 μ}
    {Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)} {p : ℕ} {P : PlaqueAtlas I.G Wf p}
    {ν : Measure (unitAreaLocus A)} [IsFiniteMeasure ν] {hνM : ν (μ.support)ᶜ = 0}
    {hνC : ∀ᵐ x ∂ν, ∀ q : I.G.Mt, I.G.pr q = x → I.G.comp q ∈ I.G.completeC}
    {lab : unitAreaLocus A → Measure (unitAreaLocus A)} {hL : LabelData ν lab}
    {S : Set (Measure (unitAreaLocus A))} {hS : MeasurableSet S} [Fact (ν (lab ⁻¹' S) ≠ 0)]
    {W : ℕ → unitAreaLocus A → ℝ} {Bst : ℝ} {C : CodeIn P}
    {CI : ChartRestIn P (stageMeas ν lab S) W Bst C}
    {sel : ℕ → ℕ → (ℕ × P.𝒜) × (Fin p → ℝ) → ℕ} {hsel : ∀ N j, Measurable (sel N j)}
    {hlblS : ∀ᵐ ω ∂ν, ∀ j, PlaqueAtlasT.earlyPt P j ω ∈ PlaqueAtlasT.hitReg P j →
      C.lblR (PlaqueAtlasT.earlyPt P j ω).1 = lab ω}
    {K : DiscreteConstants} {hd : K.d = I.G.V.dV} {E : Set (unitAreaLocus A)}
    {hE : MeasurableSet E} {gq : ℕ} {Cg : ℕ × P.𝒜 → Matrix (Fin I.G.V.dV) (Fin gq) ℝ}
    {hCg : Measurable Cg} {Tp : TestPar} {Kc : Set ((ℕ × P.𝒜) × (Fin p → ℝ))}
    {hKc : MeasurableSet Kc} {Gs : Set (unitAreaLocus A)} {hGs : MeasurableSet Gs}
    {Bad : Set ((ℕ × P.𝒜) × (Fin p → ℝ))} {hBad : MeasurableSet Bad}
    {M : PatchMsg (Pt := ℕ × P.𝒜) W Bst
      (fun j => (stageCR P ν hνM hνC lab S CI.toV2).Hs j ∩ lblG0 ν P C lab)
      (msgS (stageCR P ν hνM hνC lab S CI.toV2) (cellX C sel)) lab p ((ℕ × P.𝒜) × (Fin p → ℝ))}
    {Irt γ lam ε C₁ : ℝ} {N : ℕ}
    (D : IncLawJ (skel24 I P ν hνM hνC lab hL S hS CI sel hsel hlblS hd hE Cg hCg Tp hKc hGs hBad M)
      N γ (PlaqueAtlasT.earlyPt P) (Fstr I.G P) ε C₁)
    (hrate : Irt ≤ ((p + 1 : ℕ) : ℝ) + lam) :
    Nonempty (Sat6Inc.IncPinnedJ (skel24 I P ν hνM hνC lab hL S hS CI sel hsel hlblS hd hE Cg hCg
      Tp hKc hGs hBad M) N Irt γ lam (PlaqueAtlasT.earlyPt P) (Fstr I.G P) ε C₁) := by
  refine Sat6Stage.incPinnedJ_skel24 I P ν hνM hνC lab hL S hS CI sel hsel hlblS hd hE Cg hCg Tp
    hKc hGs hBad M D.hεγ hrate N D.R D.hterm (fun j ζ => cutL (D.L j ζ)) (fun j =>
      Eventually.of_forall fun ζ => cutL_univ_le _) D.c₀ (fun j => ?_) D.hCinc
  filter_upwards [D.hL j, D.hlaw j] with ζ h1 h2
  rw [cutL_eq h1]
  exact h2

end Sat7DiscInc
end RationalBilliards
