/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec08_Matching.GlobalChartsMixedRelative

/-!
# The global charts of the relative stage

"resample from the outer plaque measure in the same cell of `D` of side `cd`, with no random depth"
(tex 4783–4784): the charts of the relative stage from the choice of its retained set (`RelRet`,
`RelRet.R`), for plaque sections without atoms (`SecNoAtom`).
-/

open MeasureTheory Set Filter ProbabilityTheory
open scoped ENNReal NNReal MatrixGroups Topology

namespace RationalBilliards
namespace Sat7Rel

open Dynamics Moduli Thm18 StratumSkel StratumDisc StratumDisc2 StratumCharts ExperimentCore
  DiscreteAssembly StageChartsV2 StageCodingV3 StageMixedV6 ChartRestStage

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)}

variable {G : Cover (g := g) (κ := κ) μ} {Wf : G.Cmp → Submodule ℝ (Fin (G.V.dV - 1) → ℝ)}
  {p : ℕ}

/-- **Given the plaque label, the section coordinate of the earlier point has no atoms** ("Given
the label at a hit, `z` is uniform on `I`", tex 2945–2946), at every visit. Proved for the relative
stages. -/
def SecNoAtom (P : PlaqueAtlas G Wf p) (ρ : Measure (unitAreaLocus A)) [IsFiniteMeasure ρ] :
    Prop :=
  ∀ j, ∀ᵐ a ∂(outerLaw ρ (PlaqueAtlasT.earlyPt P j) univ).fst,
    NullSingletonClass ((outerLaw ρ (PlaqueAtlasT.earlyPt P j) univ).condKernel a)

/-- **The choice of the retained set of a relative stage**: `j₀` (D) the first visit; `Rg` (C) the
retained earlier plaque data ("Choose compact transverse bounds before a sufficiently small fixed
`c`", tex 4784–4785); `εG`, `hεG` (C) its loss at every visit (`Rg = univ`, `εG = 0` is allowed:
`RelRet.trivial`).  No norm `‖q_j‖` occurs in Section 11.

The paper has the loss on average only (Convention 8.1, tex 2926–2933), and a set that keeps away
from the cut of the marked section has no more (`exists_retReg_stage`). The field at every visit is
no restriction all the same: `Rg` is a set of **timed** data, and a set of small averaged loss,
enlarged to everything at the visits of a sparse set `J`, satisfies it; the visits of `J` have no
hits of patches. So nothing that fails near the cut may be asked on `Rg` outside the hits of the
patches or the compact restriction `Kr`. -/
structure RelRet (P : PlaqueAtlas G Wf p) (ρ : Measure (unitAreaLocus A)) where
  j₀ : ℕ
  Rg : Set ((ℕ × P.𝒜) × (Fin p → ℝ))
  hRg : MeasurableSet Rg
  εG : ℝ≥0∞
  hεG : ∀ j, ρ (PlaqueAtlasT.earlyPt P j ⁻¹' Rgᶜ) ≤ εG

namespace RelRet

variable {P : PlaqueAtlas G Wf p} {ρ : Measure (unitAreaLocus A)}

/-- the choice without any restriction and without loss: the structure is inhabited for every
atlas and every measure -/
def trivial (P : PlaqueAtlas G Wf p) (ρ : Measure (unitAreaLocus A)) (j₀ : ℕ) : RelRet P ρ where
  j₀ := j₀
  Rg := univ
  hRg := MeasurableSet.univ
  εG := 0
  hεG := fun j => by simp

/-- the chart record of the single-kernel stages, with the constant `1` in place of the norm and
of its bound -/
def toZ [IsFiniteMeasure ρ] (C : RelRet P ρ) (hna : SecNoAtom P ρ) : ChartRestZ P ρ where
  j₀ := C.j₀
  qn := fun _ _ => 1
  hqn := fun _ => measurable_const
  Cq := 1
  Rg := C.Rg
  hRg := C.hRg
  hqn1 := fun _ _ => le_rfl
  ηq := 0
  hηq := fun j => by simp
  εG := C.εG
  hεG := C.hεG
  hna := hna

/-- **the chart record used by the relative builder** -/
noncomputable abbrev R [IsFiniteMeasure ρ] (C : RelRet P ρ) (hna : SecNoAtom P ρ) (Bst : ℝ) :
    ChartRestV2 P ρ (W0 A) Bst :=
  (C.toZ hna).toV2 Bst

/-- any two bins of the record are equal -/
theorem bin_eq [IsFiniteMeasure ρ] (C : RelRet P ρ) (hna : SecNoAtom P ρ) (Bst : ℝ)
    (v v' : (C.R hna Bst).𝒲) : v = v' :=
  (C.toZ hna).bin_eq Bst v v'

end RelRet

end Sat7Rel
end RationalBilliards
