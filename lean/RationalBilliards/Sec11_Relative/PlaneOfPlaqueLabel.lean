/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec11_Relative.StagePlanesTransport

/-!
# The plane of a plaque label from one regular point of the plaque

Paper, tex 1884–1889, 2457–2490, 4497, 4872–4874.

`D = span(x, y, Ê_n, S)`: at almost every source of a stage and at every complete visit the plane of
the plaque label has the form `Sat14Rel.PlnAt` at the earlier point (`ae_plnSet`).  The
consequences are in `Sec11_Relative/PlaneOfPlaqueLabelAlgebra.lean`.
-/

open MeasureTheory Set Filter Matrix ProbabilityTheory
open scoped ENNReal NNReal MatrixGroups Topology

namespace RationalBilliards
namespace Sat14Rel

open Dynamics Moduli Thm18 StratumCharts GeomAtlas StratumDisc StratumDisc2 StageChartsV2
  CanonData CanonFr FlatGr GeomCoords CanonPlanes StratumInputs Sat8Rel Sat13Rel StageRelV7 RelPins
  CocyclePinS

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)} {𝔐 : SurfaceModel g κ A}
  {I : StratumInputs 𝔐 μ}

section Final

variable (I7 : Sec7Inputs I.G) (GD : GeomData I) (FI : FlatInputs I.G)
  {Fl : ∀ k, k ≤ I.G.V.N - 2 → Cover.FlatBundle FI 0 → Cover.FlatBundle.bSub FI k}
  (ν : Measure (unitAreaLocus A)) [IsProbabilityMeasure ν]
  {lab : unitAreaLocus A → Measure (unitAreaLocus A)}

/-- **almost every source of the stage has the property at all complete visits** -/
theorem ae_plnSet (hFl : ∀ k hk, Measurable (Fl k hk))
    (hU : ∀ s : ℝ, ν.map (fun y => SL2.uSL s • y) = ν)
    (hlabE : ∀ j : ℕ, IsLabelling (ν.map fun y => SL2.aSL (-(j : ℝ)) • y) lab)
    (hlab : IsLabelling ν lab)
    (Kc : ℕ → Set (unitAreaLocus A)) (Γm Γp : ℕ → ℝ) (hRd : FlagFlow.DiagCharts I FI Fl Kc Γm Γp)
    (hgap : ∀ i ≤ (I.G.V.N - 2) / 2, Γm i + Γp i < 2 * (I.Λ i + 1))
    (hRν : ∀ j : ℕ, ∀ᵐ x ∂(ν.map fun y => SL2.aSL (-(j : ℝ)) • y),
      I.RdGood FI Fl (I.Gd57 FI Kc Γm Γp Fl) x)
    (hνg : ∀ᵐ x ∂ν, x ∈ I.G.good)
    (hνC : ∀ᵐ x ∂ν, ∀ q : I.G.Mt, I.G.pr q = x → I.G.comp q ∈ I.G.completeC)
    {s : ℕ} (hp : 1 + s + (I.G.V.N - 2) / 2 ≤ I.G.V.dV - 1)
    (D : AtlasData I.G lab (stgPlane I7 GD FI Fl ν lab s ((I.G.V.N - 2) / 2))
      (1 + s + (I.G.V.N - 2) / 2))
    (Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)) :
    ∀ᵐ ω ∂ν, Module.finrank ℝ (I.relStab (lab ω)) = s →
      ω ∈ PlnSet I.G (I.canonFrames FI Fl ((I.G.V.N - 2) / 2))
        (Sat11Rel.plane57 hRd hgap (le_refl ((I.G.V.N - 2) / 2))).R s (Sat10Inc.atl D Wf) := by
  have := Labels.polishSpace_unitAreaLocus (g := g) (κ := κ) (A := A)
  have hm : ∀ i : ℕ, Measurable fun y : unitAreaLocus A => SL2.aSL (-(i : ℝ)) • y := fun i =>
    (continuous_const_smul _).measurable
  filter_upwards [ae_all_iff.2 fun i => ae_of_ae_map (hm i).aemeasurable
    (ae_stgProj_point I7 GD FI ν hFl hU hlabE Kc Γm Γp hRd hgap hRν hνC (s := s) le_rfl i),
    ae_all_iff.2 fun i => ae_of_ae_map (hm i).aemeasurable (hRν i),
    Sat10Inc.label_at_visit hlab hlabE, hνg] with ω k1 k2 k3 k4 hs i hi
  have hst : I.relStab (lab (SL2.aSL (-(i : ℝ)) • ω)) = I.relStab (lab ω) := by
    rw [k3 i, Sat10Inc.bwd, FlagFlow.relStab_map_aSL]
  have hg : ω ∈ goodAt I.G i := ((Sat10Inc.atl D Wf).earlyPt_mem_iff i ω).1 hi.2
  have hgd : SL2.aSL (-(i : ℝ)) • ω ∈ I.G.good := (I.G.smul_mem_good_iff _ _).2 k4
  set q := I.G.sec (SL2.aSL (-(i : ℝ)) • ω) with hq
  have hpr : I.G.pr q = SL2.aSL (-(i : ℝ)) • ω := I.G.pr_sec _ hgd.2
  have h3 : (Sat10Inc.atl D Wf).earlyPt i ω = D.rd q := by
    simp only [PlaqueAtlas.earlyPt, hg, ↓reduceIte]; rfl
  rw [D.rd_of_complete hg.2] at h3
  have h5 : (PlaqueAtlasT.earlyPt (Sat10Inc.atl D Wf) i ω).1.2 = D.codeOf q := congrArg Prod.fst h3
  have h6 : (Sat10Inc.atl D Wf).cmp (PlaqueAtlasT.earlyPt (Sat10Inc.atl D Wf) i ω).1.2 =
      I.G.comp q := by rw [h5]; exact D.cmpOf_codeOf q
  have h4 := k1 i (by rw [hst]; exact hs) _ hpr hg.2
  refine ⟨?_, by rw [hpr]; exact hgd, h6.symm, by rw [h6]; exact hg.2,
    I.relStab (lab (SL2.aSL (-(i : ℝ)) • ω)), I.relStab_le_K _, by rw [hst]; exact hs, ?_⟩
  · rw [hpr]
    exact ⟨hgd, fun p' hp' => (k2 i).2 p' hp'⟩
  · rw [range_coneV_codeOf D Wf hg.2 (finrank_stgPlane I7 GD FI ν s _ hp _ _) h5, hpr, h4,
      Sat11Rel.cenPl_eq_range _ (by rw [hpr]; exact hgd)]

end Final

end Sat14Rel
end RationalBilliards
