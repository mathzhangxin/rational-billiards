/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec07_Leaves.GeometricData
import RationalBilliards.Sec10_Mixed.Assembly
import RationalBilliards.Sec08_Matching.ChartObjects

/-!
# The loss of a restriction

`lintegral_one_sub_indicator_le24`: the source loss of the restriction to a measurable set is at
most the mass of the complement. Paper: tex 4055–4070.
-/

open MeasureTheory Set Filter Matrix ProbabilityTheory
open scoped ENNReal NNReal MatrixGroups CompactlySupported Topology BoundedContinuousFunction

namespace RationalBilliards
namespace MixRel22

section MixStageH

open LabelMeas
open MixedCase MixedAssembly
open Dynamics Moduli StratumCharts
open StratumSkel StratumDisc StratumDisc2 ExperimentCore DiscreteAssembly StratumExp Thm18
  Thm18.StratumInputs Meas77
open DiscreteLoss

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)} {𝔐 : SurfaceModel g κ A}

section DerivedV24L

variable {I : StratumInputs 𝔐 μ} {GD : GeomData I} {hdeck : I.G.DeckPermutesComponents}
  {Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)} {p : ℕ}
  {P : PlaqueAtlas I.G Wf p} {ν : Measure (unitAreaLocus A)} [IsFiniteMeasure ν]
  {hνM : ν (μ.support)ᶜ = 0}
  {hνC : ∀ᵐ x ∂ν, ∀ q : I.G.Mt, I.G.pr q = x → I.G.comp q ∈ I.G.completeC}
  {lab : unitAreaLocus A → Measure (unitAreaLocus A)} {hL : LabelData ν lab}
  {S : Set (Measure (unitAreaLocus A))} {hS : MeasurableSet S} [Fact (ν (lab ⁻¹' S) ≠ 0)]
  {E : Set (unitAreaLocus A)} {K : MixedConstants} {Irt lamI lamJ γ bud : ℝ} {h : ℕ}
  {dw dq : ℕ} {Dl : Measure (unitAreaLocus A) → I.CoordData dw dq}
  {vscQ : Measure (unitAreaLocus A) → I.G.Cmp × (Fin I.G.V.dV → ℝ) → ℝ}
  {hvscQm : ∀ η, Measurable (vscQ η)}
  {Bq : Measure (unitAreaLocus A) → Matrix (Fin dq) (Fin (dq - 1)) ℝ} {UseFr : Prop}
  {εb : ℝ≥0∞} {εI Cret lamB Cm : ℝ}
  {Wpos : Measure (unitAreaLocus A) → I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)}
  {emix : Measure (unitAreaLocus A) → I.G.Cmp × (Fin I.G.V.dV → ℝ) → Fin (I.G.V.dV - 1) → ℝ}

/-- the source loss of a restriction to a measurable set is at most the mass of its complement -/
theorem lintegral_one_sub_indicator_le24 {Ω : Type} [MeasurableSpace Ω] (ρ : Measure Ω)
    (E : Set Ω) {G : Set Ω} (hG : MeasurableSet G) :
    ∫⁻ ω in E, ENNReal.ofReal (1 - G.indicator (fun _ => (1 : ℝ)) ω) ∂ρ ≤ ρ Gᶜ := by
  have hpt : ∀ ω, ENNReal.ofReal (1 - G.indicator (fun _ => (1 : ℝ)) ω) =
      Gᶜ.indicator 1 ω := fun ω => by
    by_cases hω : ω ∈ G
    · rw [indicator_of_mem hω, indicator_of_notMem (by simpa using hω)]; simp
    · rw [indicator_of_notMem hω, indicator_of_mem (show ω ∈ Gᶜ from hω)]; simp
  simp_rw [hpt]
  rw [lintegral_indicator_one hG.compl]
  exact Measure.restrict_apply_le _ _

end DerivedV24L

end MixStageH

end MixRel22
end RationalBilliards
