/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec11_Relative.FirstMatrices
import RationalBilliards.Sec11_Relative.MessagesAreCells

/-!
# The grid of the relative stage

`exists_gridTie`: for the plaque atlas of a stage and a compact restriction over regular points of
the marked section there are constants, a mesh and a Borel patch index of finite range such that
the chart norms and the continuation of the return matrices hold for all later choices (constants,
block length, late start), when the message determines the patch (tex 3600–3602, 3719–3727,
3758–3772).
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

private lemma and_of_and {a b c : Prop} (h : a ∧ b) (h' : a → c) : a ∧ b ∧ c :=
  ⟨h.1, h.2, h' h.1⟩

set_option maxHeartbeats 1600000 in
-- the terms of the grid are large
/-- **The metric fields hold with constants from the restriction**, see the module docstring -/
theorem exists_gridTie (I : StratumInputs 𝔐 μ) (Fm : I.RelModelIn)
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
    (hE : MeasurableSet E) (P57 : Sat11Rel.Plane57 I.G PS) (hlb : Sat9Box.SysLB 𝔐 μ)
    (I7 : Sec7Inputs I.G) (hι : Sat10Inc.SecIotaBdd I.G)
    (hp : p = 1 + s + (I.G.V.N - 2) / 2) {Cr : Set (unitAreaLocus A)}
    (F : StageFacts D Wf ν S PS s ((ENNReal.ofReal bud - εb) / 6) Cr)
    (hsec : ∀ C : Set (unitAreaLocus A), IsCompact C → ∃ L : Set I.G.Mt, IsCompact L ∧
      ∀ x ∈ C, x ∈ μ.support → I.G.sec x ∈ L) :
    ∀ (Kr : Set ((ℕ × (Sat10Inc.atl D Wf).𝒜) × (Fin p → ℝ))) (L : Set I.G.Mt) (Gs C₀ : Set
      (unitAreaLocus A))
      (hKr : Sat12Rel.RegRet (Sat10Inc.atl D Wf) Kr L) (hGs : MeasurableSet Gs) (_ : Gs ⊆ I.G.good)
      (_ : Gs ⊆ C₀), IsCompact C₀ → Gs ⊆ TrSet I.G (Sat10Inc.atl D Wf) ∩ RowSet I.G
          (Sat10Inc.atl D Wf) →
      ∃ (cG aG RG δ : ℝ) (pidx : (Sat10Inc.atl D Wf).𝒜 → ℕ), 0 < aG ∧ 0 ≤ RG ∧ 0 < δ ∧ Measurable
        pidx ∧
        (Set.range pidx).Finite ∧ ∀ (K : DiscreteConstants) (hd : K.d = I.G.V.dV) (h : ℕ)
        (εI Cret Cm : ℝ) (Pt : RelPatch I (Sat10Inc.atl D Wf) ν hνM hνC lab S s hna ((ENNReal.ofReal
          bud - εb) / 6))
        (Ti : PatchTies Pt PS) (εR εF εg : ℝ≥0∞) (Gr : Sat10Rel.StageGraph Fm ν lab S εg)
        (Kr₂ : Set ((ℕ × (Sat10Inc.atl D Wf).𝒜) × (Fin p → ℝ))) (hKr₂ : MeasurableSet Kr₂) (Cx Cy
            Cy₂ :
          ℝ) (cI : ℝ≥0∞)
        (εS : ℝ≥0∞) (CS₀ Cl₀ : ℝ) (cW : ℝ) (Nk : ℕ)
        (R : RelRest I Fm (Sat10Inc.atl D Wf) ν hνM hνC lab hL S hS E K Irt lamI lamJ γ bud h s εb
          εI Cret lamB Cm RW
          ΛR HL BL HA HU PS χ HS hSK hSs hnP hPSm hPSi VP hna hp hd hE hKr.cptRet.meas hGs Pt Ti P57
          εR εF Gr hKr₂ Cx Cy Cy₂ cI cG aG RG εS CS₀ Cl₀ cW Nk) (jl : ℕ),
          PatTie D Wf ν S P57 F hνM hνC hna I7 hL Pt pidx δ cW Nk → R.Grid jl := by
  classical
  intro Kr L Gs C₀ hKr hGs hGg hGC hC₀ hGT
  obtain ⟨cG, aG, RG, δ, pidx, g1, g2, g3, g4, g5, H⟩ :=
    Sat12Rel.exists_grid_rel (ν := ν) (S := S) hlb I7 hι D hKr
  -- the first matrices
  obtain ⟨L₁, hL₁, hsL₁⟩ := hsec C₀ hC₀
  obtain ⟨Krr, hKrr, hsub⟩ := hKr.reg
  obtain ⟨C₁, hC₁, hL₂, hLf, hb⟩ := hKrr.base
  obtain ⟨Cm, hCm, hcard⟩ := Sat13Rel.exists_card_first hlb I.G I.shear hL₁ hL₂ hLf
  refine ⟨cG, aG, RG, δ, pidx, g1, g2, g3, g4, g5, ?_⟩
  intro K hd h εI Cret Cm' Pt Ti εR εF εg Gr Kr₂ hKr₂ Cx Cy Cy₂ cI εS CS₀ Cl₀ cW Nk R jl hPt
  obtain ⟨Q, rfl, hT', rfl⟩ := hPt
  have hT := hT'.shr (hνM := hνM) (hνC := hνC) (F := F) (I7 := I7) (hL := hL)
  refine and_of_and (H R.hcG subset_rfl hT.cellTie fun N j ω hω =>
    hGg (Sat10Inc.ret_relSkel21 hω).2.2) fun hN => ?_
  refine ⟨(msgCells (Q := Q.shr F hνM hνC I7 hL) hT g5).keysOk h hN (D := p + 1) (fun N j ω hω =>
      ?_)
    (fun N j l ω h1 h2 => ?_) hCm (fun o o' h1 h2 => Prod.ext h1 h2) (fun N l T hTT => ?_),
    fun N j ω ω' h h' hm => (msgCells (Q := Q.shr F hνM hνC I7 hL) hT g5).plane_gap h h' hm, fun N j
        ω hω => ?_⟩
  · exact finrank_planeOf I.G _ hd (Sat10Inc.ret_relSkel21 hω).1.2
  · exact eplS_transport hd (hGT (Sat10Inc.ret_relSkel21 h1).2.2).1 N (Sat10Inc.ret_relSkel21 h1).1
      (Sat10Inc.ret_relSkel21 h2).1
  · have h3 := hcard l T fun ω hω => by
      have h4 := Sat10Inc.ret_relSkel21 (hTT ω hω)
      have h5 := hGg h4.2.2
      exact ⟨h5, hsL₁ ω (hGC h4.2.2) ((Sat10Inc.atl D Wf).earlyPt_mem_iff l ω |>.1 h4.1.2).1, ⟨_,
          hb l ω h4.1 (hsub h4.2.1), rfl⟩⟩
    refine le_trans (le_of_eq ?_) (h3.trans (le_of_eq (by rw [hd])))
    refine congrArg (fun n : ℕ => (n : ℝ)) (congrArg Finset.card ?_)
    ext t
    exact Finset.mem_image.trans Finset.mem_image.symm

  · exact ⟨_, (hGT (Sat10Inc.ret_relSkel21 hω).2.2).2 j (Sat10Inc.ret_relSkel21 hω).1, rfl⟩

end RelStage24
end Rel24
end RationalBilliards
