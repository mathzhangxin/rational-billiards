/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec08_Matching.UniformCubeCoordinate

/-!
# The hits of a patch

A patch is a Borel set of flat plaque labels with conull sets of sources; `hitP` is its hit region
at the visit `j` (tex 2943–2945), and `mem_patchHs_hitP` says that its hits are the complete visits
with label in it and source in the conull set.
-/

open MeasureTheory Set Filter Matrix ProbabilityTheory
open scoped ENNReal Topology MatrixGroups

namespace RationalBilliards
namespace Sat14Com

open Sat10Inc Sat11Com
open GeomCharts GeomAtlas GeomPatches Dynamics Moduli Thm18 StratumCharts StageChartsV2
open StratumDisc StratumDisc2 PatchCharts StageCodingV3 StageTestsV4

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)} {𝔐 : SurfaceModel g κ A}

variable {G : Cover (g := g) (κ := κ) μ} {Wf : G.Cmp → Submodule ℝ (Fin (G.V.dV - 1) → ℝ)}
  {p d : ℕ} (P : PlaqueAtlas G Wf p)

/-- **the hit region of the patch `Ap` at the visit `j`** (D; tex 2943-2945, 3687-3689): the data of
complete visits with label in `Ap`, read back unchanged at the source they determine, this source
being in the conull set `Gd j` -/
def hitP (Ap : Set P.𝒜) (Gd : ℕ → Set (unitAreaLocus A)) (j : ℕ) :
    Set ((ℕ × P.𝒜) × (Fin p → ℝ)) :=
  {y | y ∈ PlaqueAtlasT.hitReg P j ∧ y.1.2 ∈ Ap ∧
    PlaqueAtlasT.earlyPt P j (PlaqueAtlasT.toZero P j y) = y ∧ PlaqueAtlasT.toZero P j y ∈ Gd j}

variable {P} {Ap : Set P.𝒜} {Gd : ℕ → Set (unitAreaLocus A)}

lemma measurableSet_hitP (hAp : MeasurableSet Ap) (hGd : ∀ j, MeasurableSet (Gd j)) (j : ℕ) :
    MeasurableSet (hitP P Ap Gd j) := by
  have h0 := PlaqueAtlasT.measurable_toZero P j
  have : MeasurableEq ((ℕ × P.𝒜) × (Fin p → ℝ)) := inferInstance
  exact (PlaqueAtlasT.measurableSet_hitReg P j).inter
    (((measurable_snd.comp measurable_fst) hAp).inter
      ((measurableSet_eq_fun ((PlaqueAtlasT.measurable_earlyPt P j).comp h0) measurable_id).inter
        (h0 (hGd j))))

/-- **the hits of a patch**: the complete visits with label in `Ap` and source in `Gd j` -/
theorem mem_patchHs_hitP (j : ℕ) (ω : unitAreaLocus A) :
    ω ∈ patchHs (fun j => PlaqueAtlasT.earlyPt P j) (hitP P Ap Gd) j ↔
      (PlaqueAtlasT.earlyPt P j ω ∈ PlaqueAtlasT.hitReg P j ∧
        (PlaqueAtlasT.earlyPt P j ω).1.2 ∈ Ap) ∧ ω ∈ Gd j := by
  constructor
  · rintro ⟨h1, h2, -, h4⟩
    rw [PlaqueAtlasT.toZero_earlyPt P j ω h1] at h4
    exact ⟨⟨h1, h2⟩, h4⟩
  · rintro ⟨⟨h1, h2⟩, h4⟩
    have e := PlaqueAtlasT.toZero_earlyPt P j ω h1
    exact ⟨h1, h2, by rw [e], by rw [e]; exact h4⟩

/-- the patches given by sets of labels are patches in the sense of `PatchOf` -/
def patchOfP {ρ : Measure (unitAreaLocus A)} {F : Set P.𝒜} (hAp : MeasurableSet Ap) (hAF : Ap ⊆ F)
    (hGd1 : ∀ j, ∀ᵐ ω ∂ρ, ω ∈ Gd j) (hdp : d = p) :
    PatchOf P ρ F (fun j => PlaqueAtlasT.earlyPt P j) (hitP P Ap Gd) d where
  hdp := hdp
  Ap := Ap
  hAp := hAp
  hAF := hAF
  hhit := fun j => by
    filter_upwards [hGd1 j] with ω h
    exact (mem_patchHs_hitP j ω).trans (and_iff_left h)
  lp := fun a => a
  hlp := measurable_id
  hlab := fun _ => Eventually.of_forall fun _ _ => rfl
  zc := castZ hdp
  hzc := measurable_castZ hdp
  hz := fun _ => Eventually.of_forall fun _ _ => rfl

end Sat14Com
end RationalBilliards
