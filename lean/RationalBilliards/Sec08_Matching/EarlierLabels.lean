/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec07_Leaves.LabelsAlongFlow
import RationalBilliards.Sec09_Counting.MeshRatio
import RationalBilliards.Sec09_Counting.DiscreteExperiment

/-!
# The labels at the earlier points

`ae_label_earlier`: almost surely the label of `a_{-j} ω` is the image of the label of `ω`, at all
times `j` (Definition 2.4), so the plaque label of an earlier point carries the label of the
source; the depth `W_0` vanishes (`stageDepthP_zero`). Paper: tex 992–994, 3023–3025, 3043–3044.
-/

open MeasureTheory Set Filter Matrix
open scoped ENNReal MatrixGroups Topology

namespace RationalBilliards
namespace Sat6Labels

open Dynamics Moduli Thm18 Thm18.StratumInputs StratumCharts StageChartsV2 ChartRestStage
  DiscreteBuilder24 Thm18.Cover Thm18.Cover.FlatBundle MixedCase Cor59Alg BackwardMoments

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)} {𝔐 : SurfaceModel g κ A}

/-- **Equivariance of the labels at all earlier times, almost surely** -/
theorem ae_label_earlier {ν : Measure (unitAreaLocus A)}
    {lab : unitAreaLocus A → Measure (unitAreaLocus A)} (hlab : IsLabelling ν lab)
    (hE : ∀ j : ℕ, IsLabelling (ν.map fun y => SL2.aSL (-(j : ℝ)) • y) lab) :
    ∀ᵐ ω ∂ν, ∀ j : ℕ,
      (lab (SL2.aSL (-(j : ℝ)) • ω)).map (fun y => SL2.aSL (j : ℝ) • y) = lab ω := by
  have : PolishSpace (unitAreaLocus A) := Labels.polishSpace_unitAreaLocus (g := g) (κ := κ)
  have h1 : ∀ᵐ ω ∂ν, ∀ j : ℕ, IsLabel (lab (SL2.aSL (-(j : ℝ)) • ω)) (SL2.aSL (-(j : ℝ)) • ω) :=
    ae_all_iff.2 fun j =>
      ae_of_ae_map (continuous_const_smul _).measurable.aemeasurable (hE j).2
  filter_upwards [hlab.2, h1] with ω h0 h j
  have h2 := BoxFlow.isLabel_map_aSL (j : ℝ) (h j)
  have e : SL2.aSL (j : ℝ) • SL2.aSL (-(j : ℝ)) • ω = ω := by
    rw [← mul_smul, SL2.aSL_mul, add_neg_cancel, SL2.aSL_zero, one_smul]
  rw [e] at h2
  have := h2.1
  have := h0.1
  exact IsPositiveGeneric.unique h2.2.2 h0.2.2

/-- **The field `hlblS` of the discrete builder holds** for every plaque atlas with labels, under
the premise of `hgeom` and `hgeomn` on the labelling -/
theorem hlblS_of_earlier {G : Cover (g := g) (κ := κ) μ} {ν : Measure (unitAreaLocus A)}
    {lab : unitAreaLocus A → Measure (unitAreaLocus A)} (hlab : IsLabelling ν lab)
    (hE : ∀ j : ℕ, IsLabelling (ν.map fun y => SL2.aSL (-(j : ℝ)) • y) lab)
    {Wf : G.Cmp → Submodule ℝ (Fin (G.V.dV - 1) → ℝ)} {p : ℕ}
    {Wst : Measure (unitAreaLocus A) → G.Cmp → Submodule ℝ (Fin (G.V.dV - 1) → ℝ)}
    (LA : PlaqueLabel.LabelAtlasL G lab Wst p) :
    ∀ᵐ ω ∂ν, ∀ j, PlaqueAtlasT.earlyPt (LA.toPlaqueAtlas Wf) j ω ∈
        PlaqueAtlasT.hitReg (LA.toPlaqueAtlas Wf) j →
      lblR_of_atlas LA (PlaqueAtlasT.earlyPt (LA.toPlaqueAtlas Wf) j ω).1 = lab ω :=
  hlblS_ae_of_atlas LA ((ae_label_earlier hlab hE).mono fun _ h j _ => h j)

/-- **`W_0 = 0` at every point**, for the depth given to the discrete builder: `b_0 = 1`, because
the terminal representative is orthogonal to `G_Y` (at a point where it vanishes, by the
convention `log 0 = 0`) -/
theorem stageDepthP_zero (I : StratumInputs 𝔐 μ) (FI : FlatInputs I.G) {r : ℕ}
    (Fg : FlatBundle FI 0 → bSub FI r) (Fk : FlatBundle FI 0 → bSub FI (r + 1))
    (x : unitAreaLocus A) : Disc38Mesh.stageDepthP I FI Fg (I.wCan FI Fg Fk) 0 x = 0 := by
  have hw : (frS FI r (Fg (τB FI x)).1).transpose *ᵥ (I.wCan FI Fg Fk (τB FI x)) = 0 :=
    termRep_orth (frS_pos FI r (Fg (τB FI x))) _
  have e : DqΩ (Abw FI) (fun ω => frS FI r (Fg ω).1) (I.wCan FI Fg Fk) 0 (τB FI x) =
      eucl (I.wCan FI Fg Fk (τB FI x)) := by
    simp only [DqΩ, Dq, resT]
    rw [Abw_zero, Matrix.one_mul, Matrix.one_mulVec, res_of_orth hw]
  rw [Disc38Mesh.stageDepthP, Disc38Mesh.paperDepth, e]
  by_cases h : eucl (I.wCan FI Fg Fk (τB FI x)) = 0
  · simp [h]
  · rw [div_self h, Real.log_one]; simp

end Sat6Labels
end RationalBilliards
