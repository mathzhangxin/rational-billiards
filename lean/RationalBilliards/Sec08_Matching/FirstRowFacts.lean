/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec08_Matching.PatchHits

/-!
# The first-row facts of the patches of fine cubes

Paper, tex 1942-1960, 2894-3041, 3687-3691.  The patches of a discrete stage are cubes of a
finer atlas `D'` (tex 2943-2950), while the flag data of the labels are given on the atlas `D` of
the stage.  `RowAt`: the sets `G j` of sources for one compact set `Kb` of regular points, with the
comparison of the flat and the Hodge norms (tex 1950-1951, 2955) and the contraction of the section
between two visits (Lemma `yperp`, tex 1855-1864, 3006-3041) on **every** patch of cubes over `Kb`
and for every smaller conull sets of sources ("pulling the conull sets back to the sources before
selecting witnesses", tex 3687-3689).

* `hitP_eq_hitD`: the two forms of the hit region agree on whole cubes.
-/

open MeasureTheory Set Filter Matrix ProbabilityTheory
open scoped ENNReal NNReal Topology MatrixGroups

namespace RationalBilliards
namespace Sat14Com

open Sat10Inc Sat11Com
open GeomCharts GeomAtlas GeomPatches Dynamics Moduli Thm18 StratumCharts StageChartsV2
open StratumDisc StratumDisc2 PatchCharts StageCodingV3 StageTestsV4 MixedCase
open Sat8Depth Thm18.Cover Thm18.Cover.FlatBundle

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)} {𝔐 : SurfaceModel g κ A}
  {I : StratumInputs 𝔐 μ}

section Row

variable {lab : unitAreaLocus A → Measure (unitAreaLocus A)}
  {Wst : Measure (unitAreaLocus A) → I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)} {p : ℕ}

/-- on whole cubes the hit region of a patch is that of `Sat11Com.hitD` -/
theorem hitP_eq_hitD (D : AtlasData I.G lab Wst p)
    (Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)) {Ap : Set (Code I.G)}
    (hfull : Ap ⊆ (cubeReadD D).full) (Gd : ℕ → Set (unitAreaLocus A)) :
    hitP (atl D Wf) Ap Gd = hitD D Wf Ap Gd := by
  funext j
  ext y
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    have h5 := (hitReg_label_iff D Wf hfull (Gd := Gd) j (PlaqueAtlasT.toZero (atl D Wf) j y)).2
      ⟨⟨by rw [h3]; exact h1, by rw [h3]; exact h2⟩, h4⟩
    have h6 : PlaqueAtlasT.earlyPt (atl D Wf) j (PlaqueAtlasT.toZero (atl D Wf) j y) ∈
      hitD D Wf Ap Gd j := h5
    rwa [h3] at h6
  · intro h
    have h3 := earlyPt_toZero D Wf hfull j h
    have h6 : PlaqueAtlasT.earlyPt (atl D Wf) j (PlaqueAtlasT.toZero (atl D Wf) j y) ∈
      hitD D Wf Ap Gd j := by rw [h3]; exact h
    obtain ⟨⟨h7, h8⟩, h9⟩ := (hitReg_label_iff D Wf hfull (Gd := Gd) j
      (PlaqueAtlasT.toZero (atl D Wf) j y)).1 h6
    rw [h3] at h7 h8
    exact ⟨h7, h8, h3, h9⟩

end Row

end Sat14Com
end RationalBilliards
