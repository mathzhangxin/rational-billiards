/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Statements.Sec08_Lemma85

/-!
# The experiment (8.2) depends only on the coarse patch and the widths

`Setting.PartnerExp.exper_eq_of_isOn`: two experiments on the same coarse patch (size and labels of
the cubes, patch indices) at the same widths are the same measure.  Their outer regions and hit
regions agree up to null sets, hence so do the outer label measures, the matching integers and the
kernels (tex 2885–2935, 2943–2957).

No `sorry`, no axiom of its own.
-/

open MeasureTheory Filter Topology Set Matrix ProbabilityTheory
open scoped ENNReal NNReal MatrixGroups

namespace RationalBilliards
namespace Sat21

open Dynamics Moduli Sat19 Sec13 Thm18 Thm18.StratumInputs Thm18.Cover Thm18.Cover.FlatBundle Top10
  Sat22 Sat10Inc StageCodingV3 StratumCharts GeomAtlas StratumDisc2 Sat14Com Sat8Depth
  StageChartsV2 StratumSkel StratumDisc Sat15Com

namespace Setting

variable {g m : ℕ} {κ : Fin m → ℕ} {S : Setting g κ}

/-- **the experiment (8.2) is determined by the coarse patch and the widths**: two experiments on
the patch `(n, Ap, pix, pt)` at the widths `c, c_r` are the same measure on the pairs (source,
partner label).  "The coarse patches can be chosen before `τ`" (tex 3344–3345): in
`Setting.Forecast` the patches, their indices and the widths are fixed before `τ`, so by this
theorem no part of an experiment is chosen after `τ`; only the retained densities `u` are.
Not a statement of the paper, where it is clear from the definition of the experiment. -/
theorem PartnerExp.exper_eq_of_isOn {lab : unitAreaLocus S.P.A → Measure (unitAreaLocus S.P.A)}
    {Wst : Measure (unitAreaLocus S.P.A) → S.I.G.Cmp → Submodule ℝ (Fin (S.I.G.V.dV - 1) → ℝ)}
    {p : ℕ} {At : GeomAtlas.AtlasData S.I.G lab Wst p} {q : Bool}
    {ρ : Measure (unitAreaLocus S.P.A)}
    [IsFiniteMeasure ρ] {E E' : PartnerExp At q ρ} {n : ℕ} {Ap : Set (GeomAtlas.Code S.I.G)}
    {pix : ℕ × (atlT At).𝒜 → ℕ} {pt : GeomAtlas.Code S.I.G → ℕ} {c cr : ℝ}
    (h : E.IsOn n Ap pix pt c cr) (h' : E'.IsOn n Ap pix pt c cr)
    {W : ℕ → unitAreaLocus S.P.A → ℝ} (hW : ∀ j, Measurable (W j)) (Bst : ℝ) (N j : ℕ)
    (u : unitAreaLocus S.P.A → ℝ) : E.exper Bst hW N j u = E'.exper Bst hW N j u := by
  have hK : ∀ E : PartnerExp At q ρ, IsSFiniteKernel (E.K j) := fun E => by
    unfold K; infer_instance
  obtain ⟨n₁, A₁, a1, a2, t₁, a3, a4, a5, x₁, a6, a7, a8, L₁, c₁, a9, r₁, a10, O, hO, H, hH, a11,
    hOi, hHi⟩ := E
  obtain ⟨n₂, A₂, b1, b2, t₂, b3, b4, b5, x₂, b6, b7, b8, L₂, c₂, b9, r₂, b10, O', hO', H', hH',
    b11, hOi', hHi'⟩ := E'
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  obtain ⟨k1, k2, k3, k4, k5, k6, k7⟩ := h'
  dsimp only at h1 h2 h3 h4 h5 h6 h7 k1 k2 k3 k4 k5 k6 k7
  subst h1 h2 h3 h4 h5 h6 h7 k1 k2 k3 k4 k5 k6 k7
  have hrd : ∀ i, Measurable (StageChartsV2.PlaqueAtlasT.earlyPt (atlT (Sat14Disc.sub At n₂)) i) :=
    fun i => StageChartsV2.PlaqueAtlasT.measurable_earlyPt _ i
  -- the outer label measures
  have hL : StratumDisc.outerLaw ρ (StageChartsV2.PlaqueAtlasT.earlyPt
      (atlT (Sat14Disc.sub At n₂)) j) (O j) = StratumDisc.outerLaw ρ
        (StageChartsV2.PlaqueAtlasT.earlyPt (atlT (Sat14Disc.sub At n₂)) j) (O' j) := by
    refine Measure.restrict_congr_set (eventuallyEqSet_iff.2 ?_)
    refine (ae_map_iff (hrd j).aemeasurable (((hO j).inter (hO' j)).union
      ((hO j).compl.inter (hO' j).compl) |>.congr ?_)).2 ?_
    · ext x
      by_cases h1 : x ∈ O j <;> by_cases h2 : x ∈ O' j <;> simp [h1, h2]
    · filter_upwards [hOi j, hOi' j] with Y e1 e2 using e1.trans e2.symm
  -- the hits, hence the matching integers
  have hH2 : ∀ᵐ Y ∂ρ, ∀ i,
      (StageChartsV2.PlaqueAtlasT.earlyPt (atlT (Sat14Disc.sub At n₂)) i Y ∈ H i ↔
        StageChartsV2.PlaqueAtlasT.earlyPt (atlT (Sat14Disc.sub At n₂)) i Y ∈ H' i) := by
    filter_upwards [ae_all_iff.2 hHi, ae_all_iff.2 hHi'] with Y e1 e2 i
      using (e1 i).trans (e2 i).symm
  unfold exper DiscreteLoss.experiment
  have := hK
  refine Measure.compProd_congr ?_
  refine (withDensity_absolutelyContinuous _ _).ae_le ?_
  filter_upwards [hH2] with Y hY
  rw [Kernel.comap_apply, Kernel.comap_apply]
  have hv : ∀ (H1 H2 : ℕ → Set ((ℕ × (atlT (Sat14Disc.sub At n₂)).𝒜) × (Fin p → ℝ))),
      (∀ i, StageChartsV2.PlaqueAtlasT.earlyPt (atlT (Sat14Disc.sub At n₂)) i Y ∈ H1 i ↔
        StageChartsV2.PlaqueAtlasT.earlyPt (atlT (Sat14Disc.sub At n₂)) i Y ∈ H2 i) →
      PatchCharts.patchV W Bst (StageChartsV2.PlaqueAtlasT.earlyPt
        (atlT (Sat14Disc.sub At n₂))) H1 N j Y = PatchCharts.patchV W Bst
        (StageChartsV2.PlaqueAtlasT.earlyPt (atlT (Sat14Disc.sub At n₂))) H2 N j Y := by
    intro H1 H2 h12
    have hf : ∀ s, StratumSkel.firstHit s (PatchCharts.patchHs (StageChartsV2.PlaqueAtlasT.earlyPt
        (atlT (Sat14Disc.sub At n₂))) H1) Y = StratumSkel.firstHit s (PatchCharts.patchHs
          (StageChartsV2.PlaqueAtlasT.earlyPt (atlT (Sat14Disc.sub At n₂))) H2) Y := by
      intro s
      classical
      unfold StratumSkel.firstHit
      exact congrArg (fun t : Finset ℕ => t.sup id) (Finset.filter_congr fun i _ => h12 i)
    unfold PatchCharts.patchV StratumSkel.mjOf
    rw [hf]
  dsimp only [K, v, rd, ψ, gl]
  simp only [hL]
  exact congrArg _ (hv H H' hY)

end Setting

end Sat21
end RationalBilliards
