/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec08_Matching.DiscretePatches
import RationalBilliards.Sec09_Counting.DiscreteMessages
import RationalBilliards.Sec08_Matching.ChartsForChoices

/-!
# The choices behind the charts of a discrete stage

`StdChoice`: the constants, meshes and patches chosen for a discrete stage; its message code
(`StdChoice.code`) refines the patch index of the continuation, and its matching cells are those of
the global charts (tex 2866–2877, 3597–3610).
-/

open MeasureTheory Set Filter Matrix
open scoped ENNReal NNReal MatrixGroups Topology

namespace RationalBilliards
namespace Sat15Disc

open ExperimentCore DiscreteAssembly StratumDisc StageIncV3 StageTestsV4 Sat13Disc Sat10Inc
open Dynamics Moduli Thm18 Thm18.StratumInputs StageCodingV3 StageChartsV2 StratumCharts
  GeomAtlas StratumDisc2 ChartRestStage Sat7DiscMsg PatchCharts Sat14Disc

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {𝔐 : SurfaceModel g κ A} {μ : Measure (unitAreaLocus A)}

section Choice

variable {I : StratumInputs 𝔐 μ} {Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)} {p : ℕ}
  {P : PlaqueAtlas I.G Wf p} {K : DiscreteConstants} {hd : K.d = I.G.V.dV}
  {lbl : ℕ × P.𝒜 → Measure (unitAreaLocus A)}

/-- **The choices behind the chart record of the stage** (C; tex 4053–4070). `ρm`: the stage
measure; `pG`, `δ`: the patch index and the mesh of the continuation; `𝒢`: the used labels; `Rb`:
the bound of the rows; `c, c_r`: the widths -/
structure StdChoice (hd : K.d = I.G.V.dV) (q : Bool) (hlbl : Measurable lbl)
    (ρm : Measure (unitAreaLocus A)) (pG : P.𝒜 → ℕ) (𝒢 : Set (ℕ × P.𝒜)) (Rb : ℝ)
    {c cr δ : ℝ} (hc : 0 < c) (hcr : 0 < cr) (hδ : 0 < δ) where
  Bst : ℝ
  j₀ : ℕ
  Rm : Set ((ℕ × P.𝒜) × (Fin p → ℝ))
  /-- (D) -/
  hRm : MeasurableSet Rm
  ε : ℝ≥0∞
  /-- (C) the loss of the margins at every visit ("losing arbitrarily little mass", tex 3678–3679)
  -/
  hRm_lt : ∀ j, ρm (PlaqueAtlasT.earlyPt P j ⁻¹' Rmᶜ) < ε
  pix : ℕ × P.𝒜 → ℕ
  /-- (D) -/
  hpix : Measurable pix
  Np : ℕ
  /-- (C) finitely many patches (tex 2848); such an index exists for every size `ρ` (`exists_pix`)
  -/
  hNp : ∀ a, pix a < Np
  ρ : ℝ
  /-- (C) the patches of the frames (tex 2848, 3063; `PixOK`) -/
  hpixOK : PixOK I.G P hd pG 𝒢 Rb ρ pix

variable {q : Bool} {hlbl : Measurable lbl} {ρm : Measure (unitAreaLocus A)} {pG : P.𝒜 → ℕ}
  {𝒢 : Set (ℕ × P.𝒜)} {Rb c cr δ : ℝ} {hc : 0 < c} {hcr : 0 < cr} {hδ : 0 < δ}

/-- **the message code of the choices**: `stdCode` with the Borel code of the labels -/
noncomputable def StdChoice.code (Sc : StdChoice hd q hlbl ρm pG 𝒢 Rb hc hcr hδ) : CodeIn P :=
  stdCode I.G P hd q (labelCode_unitAreaLocus (g := g) (κ := κ) (A := A)) hlbl Sc.hpix hc hcr hδ

/-- the record `ChartChoice` of the choices -/
noncomputable def StdChoice.toChoice (Sc : StdChoice hd q hlbl ρm pG 𝒢 Rb hc hcr hδ) :
    Sat7DiscChart.ChartChoice P ρm where
  Bst := Sc.Bst
  C := Sc.code
  j₀ := Sc.j₀
  Rm := Sc.Rm
  hRm := Sc.hRm
  ε := Sc.ε
  hRm_lt := Sc.hRm_lt

end Choice

section Layer

variable {I : StratumInputs 𝔐 μ} {lab : unitAreaLocus A → Measure (unitAreaLocus A)}
  {Wst : Measure (unitAreaLocus A) → I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)} {p : ℕ}
  {D : AtlasData I.G lab Wst p} {Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)}

/-- the code of the choices refines the patch index and the mesh of the continuation -/
theorem StdChoice.codeRef {K : DiscreteConstants} {hd : K.d = I.G.V.dV}
    {lbl : ℕ × (atl D Wf).𝒜 → Measure (unitAreaLocus A)} {q : Bool} {hlbl : Measurable lbl}
    {ρm : Measure (unitAreaLocus A)} {pG : Code I.G → ℕ} {𝒢 : Set (ℕ × (atl D Wf).𝒜)}
    {Rb c cr δ : ℝ} {hc : 0 < c} {hcr : 0 < cr} {hδ : 0 < δ}
    (Sc : StdChoice (P := atl D Wf) hd q hlbl ρm pG 𝒢 Rb hc hcr hδ) :
    Sat12Disc.CodeRef Sc.toChoice.C δ pG :=
  ⟨fun a a' h => Sc.hpixOK.hpG a a' h, fun _ _ h => h⟩

variable {ν : Measure (unitAreaLocus A)} [IsFiniteMeasure ν]
  {S : Set (Measure (unitAreaLocus A))} [Fact (ν (lab ⁻¹' S) ≠ 0)]
  {W : ℕ → unitAreaLocus A → ℝ} {Bst : ℝ} {C : CodeIn (atl D Wf)}
  {Rs : ℕ → Set (unitAreaLocus A)} {j₀ : ℕ}
  {Kc : Set ((ℕ × (atl D Wf).𝒜) × (Fin p → ℝ))}
  {Ln : Sat8Depth.FlatLineIn (unitAreaLocus A) (ℕ × (atl D Wf).𝒜) I.G.V.N}
  {δy cy : {c : ℝ // 0 < c}} {Gs : {s : Set (unitAreaLocus A) // MeasurableSet s}}

/-- the cells of the constructed patches are those of the message code -/
theorem cellsOf_layer (Q : DiscPatchIn D Wf ν S C Ln W Bst Rs j₀ Kc δy cy Gs) :
    CellsOf Q.layer C (Q.Npt + 1) :=
  fun _ _ _ _ a => ⟨Q.pt a.2, (Q.hNpt _).trans (Nat.lt_succ_self _), rfl⟩

end Layer

end Sat15Disc
end RationalBilliards
