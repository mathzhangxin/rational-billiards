/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec09_Counting.DiscreteStageData
import RationalBilliards.Sec08_Matching.DiscretePatches

/-!
# The patches of the discrete stages

`Sat14Disc.fam`: the patches of a positive or negative discrete stage, constructed from the depth,
the charts and the compact restriction (tex 2894–2957, 3224–3260).
-/

open MeasureTheory Set Filter Matrix ProbabilityTheory
open scoped ENNReal NNReal MatrixGroups Topology

namespace RationalBilliards
namespace Sat14Disc

open Sat10Inc Sat11Com ChartRestStage DiscreteBuilder24 DiscreteBuilder21
open GeomCharts GeomAtlas GeomPatches Dynamics Moduli Thm18 StratumCharts StageChartsV2
open StratumDisc StratumDisc2 StratumSkel PatchCharts StageCodingV3 Meas77

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)} {𝔐 : SurfaceModel g κ A}

variable {I : StratumInputs 𝔐 μ} {lab : unitAreaLocus A → Measure (unitAreaLocus A)}
  {Wst : Measure (unitAreaLocus A) → I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)} {p : ℕ}

/-- **data for the patches at a stage** (`DiscPatchIn`, classified there): retained sources and
first late visit are those of the chart record -/
abbrev StagePatches (D : AtlasData I.G lab Wst p)
    (Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ))
    (ν : Measure (unitAreaLocus A)) [IsFiniteMeasure ν] (hνM : ν (μ.support)ᶜ = 0)
    (hνC : ∀ᵐ x ∂ν, ∀ q : I.G.Mt, I.G.pr q = x → I.G.comp q ∈ I.G.completeC)
    (S : Set (Measure (unitAreaLocus A))) [Fact (ν (lab ⁻¹' S) ≠ 0)]
    {W : ℕ → unitAreaLocus A → ℝ} {Bst : ℝ} {C : CodeIn (atl D Wf)}
    (CI : ChartRestIn (atl D Wf) (stageMeas ν lab S) W Bst C)
    (Kc : Set ((ℕ × (atl D Wf).𝒜) × (Fin p → ℝ)))
    {Ln : Sat8Depth.FlatLineIn (unitAreaLocus A) (ℕ × (atl D Wf).𝒜) I.G.V.N}
    {hod : ℕ → unitAreaLocus A → ℝ} (_hWD : Sat8Depth.FlatDepth Ln hod W) (_hp : 1 ≤ p)
    (δy cy : {c : ℝ // 0 < c}) (Gs : {s : Set (unitAreaLocus A) // MeasurableSet s}) : Type :=
  DiscPatchIn D Wf ν S C Ln W Bst
    (fun j => (stageCR (atl D Wf) ν hνM hνC lab S CI.toV2).ι j ⁻¹'
      (stageCR (atl D Wf) ν hνM hνC lab S CI.toV2).Rt)
    (stageCR (atl D Wf) ν hνM hνC lab S CI.toV2).j₀ Kc δy cy Gs

variable {D : AtlasData I.G lab Wst p} {Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)}
  {ν : Measure (unitAreaLocus A)} [IsFiniteMeasure ν] {hνM : ν (μ.support)ᶜ = 0}
  {hνC : ∀ᵐ x ∂ν, ∀ q : I.G.Mt, I.G.pr q = x → I.G.comp q ∈ I.G.completeC}
  {S : Set (Measure (unitAreaLocus A))} [Fact (ν (lab ⁻¹' S) ≠ 0)]
  {W : ℕ → unitAreaLocus A → ℝ} {Bst : ℝ} {C : CodeIn (atl D Wf)}
  {CI : ChartRestIn (atl D Wf) (stageMeas ν lab S) W Bst C}
  {Kc : Set ((ℕ × (atl D Wf).𝒜) × (Fin p → ℝ))}
  {Ln : Sat8Depth.FlatLineIn (unitAreaLocus A) (ℕ × (atl D Wf).𝒜) I.G.V.N}
  {hod : ℕ → unitAreaLocus A → ℝ} {hWD : Sat8Depth.FlatDepth Ln hod W} {hp : 1 ≤ p}
  {δy cy : {c : ℝ // 0 < c}} {Gs : {s : Set (unitAreaLocus A) // MeasurableSet s}}

/-- **The patches of the builder, constructed** (tex 2894–2957, 3224–3260, 3677–3691).  `hlblS`,
`hfacts`, `hH1`: the labels of the plaque data, Lemma 7.4 at the labels of every visit, the visits
with a genuine flag (proved by the top theorem). -/
noncomputable def fam (Q : StagePatches D Wf ν hνM hνC S CI Kc hWD hp δy cy Gs)
    (I7 : Sec7Inputs I.G)
    (hL : LabelData ν lab) (hSm : MeasurableSet S)
    (hlblS : ∀ᵐ ω ∂ν, ∀ j, PlaqueAtlasT.earlyPt (atl D Wf) j ω ∈ PlaqueAtlasT.hitReg (atl D Wf) j →
      C.lblR (PlaqueAtlasT.earlyPt (atl D Wf) j ω).1 = lab ω)
    (hfacts : ∀ᵐ ζ ∂ν, lab ζ ∈ S → ∀ j : ℕ, LabFacts I lab Wst p (bwd j (lab ζ)))
    {Cy₀ : ℝ≥0} (hY : YTail I ν δy cy Cy₀)
    {CN : ℝ} (hN : ∀ j, ∀ x ∈ Ln.H j, SL2.aSL (-(j : ℝ)) • x ∈ Q.Cb →
      |Ln.flatLog j x - hod j x| ≤ CN)
    (hHs : ∀ n, Sat14Com.HsecAll (sub D n) Wf ν S Ln δy.1)
    (hH1 : ∀ᵐ ω ∂ν, lab ω ∈ S → ∀ j, ω ∈ Ln.H j) (hGs : ∀ᵐ ω ∂(stageMeas ν lab S), ω ∈ Gs.1)
    (hLnl : ∀ j, ∀ x ∈ Ln.H j, Ln.lbl j x = (PlaqueAtlasT.earlyPt (atl D Wf) j x).1) :
    PatchFam (atl D Wf) ν hνM hνC lab S CI Kc hWD hLnl :=
  have hG1 : ∀ᵐ ω ∂(stageMeas ν lab S), ω ∈ lblG0 ν (atl D Wf) C lab :=
    ae_stageMeas_of_ae ν (by
      have h := measure_eq_zero_iff_ae_notMem.1 (lblG0_compl_null hlblS)
      exact h.mono fun ω h => not_not.1 h)
  have hH2 : ∀ᵐ ω ∂(stageMeas ν lab S), ∀ j, ω ∈ HLn Gs Ln j := by
    filter_upwards [ae_stageMeas_of_ae ν hH1, ae_stageMeas_lab_mem ν hL.meas hSm, hGs] with ω a b c
    exact fun j => ⟨⟨a b j, a b 0⟩, c⟩
  { L := Q.layer
    dP := p - 1
    PR := Q.row (hdp := Nat.sub_add_cancel hp) I7 hL hSm hfacts
      (hY.stage lab (Fact.out : ν (lab ⁻¹' S) ≠ 0)) hN hHs hG1 hH2
    sb𝒜p := inferInstanceAs (StandardBorelSpace Q.layer.𝒜p)
    PBI := fun i => Q.branch I7 hL hSm hfacts hG1 hH2 i _ _
    hcovP := fun j => (Q.cov hG1 hH2 hνM hνC j).mono fun _ h hK _ => h hK
    hPgl := fun _ => rfl
    href := fun i N j m₁ m₂ a a' hm h => Q.ref I7 hL hSm hfacts hG1 hH2 i _ _ N j m₁ m₂ a a' hm h
    hfib := fun i => Q.hitFibre I7 hL hSm hfacts hG1 hH2 i _ _
    hH0 := fun i j _ h => Q.hit_H0 i j h
    hNx := fun _ _ _ _ h => not_not.1 h
    hhit := fun i j ω h => (PlaqueAtlasT.earlyPt_mem_iff (atl D Wf) j ω).2
      (((atl D Wf).earlyPt_mem_iff j ω).2
        (((atl (sub D Q.n) Wf).earlyPt_mem_iff j ω).1 (Q.hfull i h.2.1).1)) }

end Sat14Disc
end RationalBilliards
