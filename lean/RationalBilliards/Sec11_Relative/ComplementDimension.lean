/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec08_Matching.PatchTestsMixedRelative

/-!
# The dimension of `Q` on the alternative `S ≠ K`

`Rel23.relObjS_Qd_pos`: on a relative stage with `S ≠ K` the complement `Q` of `S` in `K` has
positive dimension, so that the tests of Lemmas 11.5 and 11.6 are not void (tex 4490–4960).
-/

open MeasureTheory Set Filter Matrix ProbabilityTheory
open scoped ENNReal NNReal MatrixGroups CompactlySupported Topology BoundedContinuousFunction

/-! ## 2. The dimension of `Q` -/

namespace RationalBilliards
namespace Rel23

section RelStage

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open Dynamics Moduli StratumCharts StageChartsV2 StageCodingV3 StageIncV3 StageLossV4
  StratumSkel StratumDisc StratumDisc2 ExperimentCore DiscreteAssembly StratumExp Thm18
  Thm18.StratumInputs Meas77 StageTestsV4 StageMixedV6 StageGoodBlocks StageDiscV7 StratumRel
  RelForecastTests RelDirections StageGraphObjs LabelMeas StageRelV6 StageRelV7
open RelFlat
open RelPrefix58
open RelCocyclePin CocyclePinS
open DiscreteLoss PatchCharts DiscreteBuilder21

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)} {𝔐 : SurfaceModel g κ A}
open MixRel22

section DerivedRel23

variable {I : StratumInputs 𝔐 μ} {Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)} {p : ℕ}
  {P : PlaqueAtlas I.G Wf p} {ν : Measure (unitAreaLocus A)} [IsFiniteMeasure ν]
  {hνM : ν (μ.support)ᶜ = 0}
  {hνC : ∀ᵐ x ∂ν, ∀ q : I.G.Mt, I.G.pr q = x → I.G.comp q ∈ I.G.completeC}
  {lab : unitAreaLocus A → Measure (unitAreaLocus A)} {hL : LabelData ν lab}
  {S : Set (Measure (unitAreaLocus A))} {hS : MeasurableSet S} [Fact (ν (lab ⁻¹' S) ≠ 0)]
  {E : Set (unitAreaLocus A)} {K : DiscreteConstants} {Irt lamI lamJ γ bud : ℝ} {h s : ℕ}
  {dw dq : ℕ} {Dr : Measure (unitAreaLocus A) → I.CoordData dw dq}
  {εb : ℝ≥0∞} {εI Cret lamB Cm : ℝ}
  {Wst : Measure (unitAreaLocus A) → I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)}
  {RW : RelWalk I.G} {ΛR : ℝ} {HL : L114 RW ΛR}
  {BL : BaseLaw RW} {HA : RelTailsUp I.G.relCocycle (backwardClass BL.ρ) ΛR}
  {HU : ShearTailU I.G BL.ρ} {nP : ℕ}
  {PS : unitAreaLocus A → Matrix (Fin (I.G.V.N - 2)) (Fin nP) ℝ} {χ : ℝ}
  {HS : RelPrefixTail I.G PS BL.ρ χ} {hSK : S ⊆ {η | ¬ I.relStab η = I.G.V.K}}
  {hSs : ∀ η ∈ S, Module.finrank ℝ (I.relStab η) = s}
  {hnP : nP = (I.G.V.N - 2) / 2}
  {hPSm : Measurable PS} {hPSi : ∀ x, Function.Injective (PS x).mulVec}

/-- **`0 < dim Q` for the defined test objects on the alternative**: `Q = K ⊖ S` has dimension
`dim K - s` (`relObjS`, D: "put `s = dim S`, `Q = K ⊖ S`", tex 4497); on a stage set of positive
mass inside `{S ≠ K}` (`hSK`) and `{dim S = s}` (`hSs`), `S < K` at some label of the stage, so
`s < dim K`.  This is the only use of the alternative. -/
theorem relObjS_Qd_pos (I : StratumInputs 𝔐 μ)
    {Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)} {p : ℕ} (P : PlaqueAtlas I.G Wf p)
    (ν : Measure (unitAreaLocus A)) [IsFiniteMeasure ν] (hνM : ν (μ.support)ᶜ = 0)
    (hνC : ∀ᵐ x ∂ν, ∀ q : I.G.Mt, I.G.pr q = x → I.G.comp q ∈ I.G.completeC)
    (lab : unitAreaLocus A → Measure (unitAreaLocus A)) (S : Set (Measure (unitAreaLocus A)))
    [Fact (ν (lab ⁻¹' S) ≠ 0)] {Bst : ℝ} (R : ChartRestV2 P (stageMeas ν lab S) (W0 A) Bst)
    {K : DiscreteConstants} (hd : K.d = I.G.V.dV) (s : ℕ)
    (Rf : ℕ × P.𝒜 → Matrix (Fin K.d) (Fin K.m) ℝ) (c Cz : ℝ)
    (hSK : S ⊆ {η | ¬ I.relStab η = I.G.V.K})
    (hSs : ∀ η ∈ S, Module.finrank ℝ (I.relStab η) = s) :
    0 < (relObjS I P ν hνM hνC lab S R hd s Rf c Cz).Qd := by
  obtain ⟨x, hx⟩ : ∃ x, lab x ∈ S := by
    by_contra hcon
    push Not at hcon
    have : lab ⁻¹' S = ∅ := eq_empty_of_forall_notMem hcon
    exact (Fact.out : ν (lab ⁻¹' S) ≠ 0) (by rw [this, measure_empty])
  have hlt : I.relStab (lab x) < I.G.V.K := lt_of_le_of_ne (I.relStab_le_K _) (hSK hx)
  have h1 := Submodule.finrank_lt_finrank_of_lt hlt
  rw [hSs _ hx] at h1
  show 0 < Module.finrank ℝ I.G.V.K - s
  omega

end DerivedRel23

end RelStage

end Rel23
end RationalBilliards
