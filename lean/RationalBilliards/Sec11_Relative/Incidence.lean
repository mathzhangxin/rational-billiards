/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec09_Counting.IncidenceFromDensity
import RationalBilliards.Sec09_Counting.IncidenceTerminalBound
import RationalBilliards.Sec11_Relative.StageOrderOfChoices

/-!
# Lemma 9.2 for the relative stage

`Rel24.exists_incConst`: the incidence estimates of Lemma 9.2 hold with one constant for all
visits, block lengths and scales, when the retained earlier points lie over a compact set of the
base (tex 2207–2215, 2964, 3624–3674).
-/

open MeasureTheory Set Filter Matrix ProbabilityTheory
open scoped ENNReal NNReal MatrixGroups CompactlySupported Topology BoundedContinuousFunction

namespace RationalBilliards
namespace Rel24

section RelStage24

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open Dynamics Moduli StratumCharts StageChartsV2 StageCodingV3 StageIncV3 StageLossV4
  StratumSkel StratumDisc StratumDisc2 ExperimentCore DiscreteAssembly StratumExp Thm18
  Thm18.StratumInputs Meas77 StageTestsV4 StageMixedV6 StageGoodBlocks StageDiscV7 StratumRel
  RelForecastTests RelAssembly RelDirections StageGraphObjs LabelMeas StageRelV6 StageRelV7
  StageMixRelV9
open RelFlat
open RelPrefix58
open RelPins
open RelCocyclePin CocyclePinS
open DiscreteLoss PatchCharts DiscreteBuilder21 GridAtStage MixRel21
open Thm18.CanonData

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)} {𝔐 : SurfaceModel g κ A}
open MixRel22
open Rel23 (relObjS_Qd_pos)

set_option maxHeartbeats 1600000 in
-- the terms of the grid are large
/-- **The incidence inputs hold with one constant**, see the module docstring -/
theorem exists_incConst (I : StratumInputs 𝔐 μ) (Fm : I.RelModelIn)
    (Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)) {p : ℕ}
    {lab : unitAreaLocus A → Measure (unitAreaLocus A)}
    {Wst : Measure (unitAreaLocus A) → I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)}
    (D : GeomAtlas.AtlasData I.G lab Wst p)
    (ν : Measure (unitAreaLocus A)) [IsFiniteMeasure ν] (hνM : ν (μ.support)ᶜ = 0)
    (hνC : ∀ᵐ x ∂ν, ∀ q : I.G.Mt, I.G.pr q = x → I.G.comp q ∈ I.G.completeC)
    (hL : LabelData ν lab)
    (S : Set (Measure (unitAreaLocus A))) (hS : MeasurableSet S) [Fact (ν (lab ⁻¹' S) ≠ 0)]
    (E : Set (unitAreaLocus A)) (Irt lamI lamJ γ bud : ℝ) (s : ℕ)
    (εb : ℝ≥0∞) (lamB : ℝ) (RW : RelWalk I.G) (ΛR : ℝ) (HL : L114 RW ΛR)
    (BL : BaseLaw RW) (HA : RelTailsUp I.G.relCocycle (backwardClass BL.ρ) ΛR)
    (HU : ShearTailU I.G BL.ρ) {nP : ℕ}
    (PS : unitAreaLocus A → Matrix (Fin (I.G.V.N - 2)) (Fin nP) ℝ) (χ : ℝ)
    (HS : RelPrefixTail I.G PS BL.ρ χ)
    (hSK : S ⊆ {η | ¬ I.relStab η = I.G.V.K})
    (hSs : ∀ η ∈ S, Module.finrank ℝ (I.relStab η) = s)
    (hnP : nP = (I.G.V.N - 2) / 2) (hPSm : Measurable PS)
    (hPSi : ∀ x, Function.Injective (PS x).mulVec) (VP : Sat8Rel.VisitPrem RW BL PS)
    (hna : Sat7Rel.SecNoAtom (Sat10Inc.atl D Wf) (stageMeas ν lab S))
    (hE : MeasurableSet E) (P57 : Sat11Rel.Plane57 I.G PS)
    (I7 : Sec7Inputs I.G) (GD : GeomData I) (hι : Sat10Inc.SecIotaBdd I.G)
    (hfacts : ∀ᵐ ζ ∂ν, lab ζ ∈ S → ∀ j : ℕ,
      Sat10Inc.LabFacts I lab Wst p (Sat10Inc.bwd j (lab ζ)))
    (hrate : Irt ≤ ((p + 1 : ℕ) : ℝ) + lamI) (hp : p = 1 + s + (I.G.V.N - 2) / 2) :
    ∀ (Kr : Set ((ℕ × (Sat10Inc.atl D Wf).𝒜) × (Fin p → ℝ))) (L : Set I.G.Mt) (Gs C₀ : Set
        (unitAreaLocus A))
      (hKr : Sat10Rel.CptRet (Sat10Inc.atl D Wf) Kr L) (hGs : MeasurableSet Gs)
          (_ : Gs ⊆ I.G.good) (_ : Gs ⊆ C₀),
      IsCompact C₀ → ∃ cI : ℝ≥0∞, cI ≠ ⊤ ∧ ∀ (K : DiscreteConstants) (hd : K.d = I.G.V.dV) (h : ℕ)
        (εI Cret Cm : ℝ) (Pt : RelPatch I (Sat10Inc.atl D Wf) ν hνM hνC lab S s hna
            ((ENNReal.ofReal bud - εb) / 6))
        (Ti : PatchTies Pt PS) (εR εF εg : ℝ≥0∞) (Gr : Sat10Rel.StageGraph Fm ν lab S εg)
        (Kr₂ : Set ((ℕ × (Sat10Inc.atl D Wf).𝒜) × (Fin p → ℝ))) (hKr₂ : MeasurableSet Kr₂) (Cx Cy
            Cy₂
          cG aG RG : ℝ)
        (εS : ℝ≥0∞) (CS₀ Cl₀ : ℝ) (cW : ℝ) (Nk : ℕ)
        (R : RelRest I Fm (Sat10Inc.atl D Wf) ν hνM hνC lab hL S hS E K Irt lamI lamJ γ bud h s εb
            εI Cret lamB Cm RW ΛR HL BL HA HU PS χ HS
        hSK hSs hnP hPSm hPSi VP hna hp hd hE hKr.meas hGs Pt Ti P57 εR εF Gr hKr₂ Cx Cy Cy₂ cI cG
            aG
          RG εS CS₀ Cl₀ cW Nk) (jl N : ℕ), R.Inc jl N := by
  intro Kr L Gs C₀ hKr hGs hGg hGC hC₀
  obtain ⟨c₀, hc₀t, hc₀⟩ := Sat10Inc.exists_outerConst I7 GD hι D Wf (hKr.cpt.image I.G.pr_cont)
  obtain ⟨Rb, -, hR⟩ := Sat10Inc.exists_termBound GD hC₀
  refine ⟨c₀ * ((p + 1 : ℕ) : ℝ≥0∞) * volume (Metric.closedBall (0 : Ep p) Rb),
    ENNReal.mul_ne_top (ENNReal.mul_ne_top hc₀t (ENNReal.natCast_ne_top _))
      Metric.isBounded_closedBall.measure_lt_top.ne, ?_⟩
  intro K hd h εI Cret Cm Pt Ti εR εF εg Gr Kr₂ hKr₂ Cx Cy Cy₂ cG aG RG εS CS₀ Cl₀ cW Nk R jl N
  refine Sat10Inc.incPinnedJ_relSkel21 hc₀ hfacts R.hεγ hrate (fun j ω hω => ?_) Rb
    (Sat10Inc.hterm_relSkel21 hR fun j ω hω => ?_) R.hcI
  · obtain ⟨h1, h2, -⟩ := Sat10Inc.ret_relSkel21 hω
    refine ⟨_, hKr.mem _ h2, ?_⟩
    have h3 := Sat11Rel.aSL_pr_ptOf (Sat10Inc.atl D Wf) h1
    change I.G.pr (Sat11Rel.ptOf (Sat10Inc.atl D Wf) _) = _
    rw [← h3, smul_smul, SL2.aSL_mul, neg_add_cancel, SL2.aSL_zero, one_smul, h3]
  · obtain ⟨-, -, h3⟩ := Sat10Inc.ret_relSkel21 hω
    exact ⟨hGg h3, hGC h3⟩

end RelStage24
end Rel24
end RationalBilliards
