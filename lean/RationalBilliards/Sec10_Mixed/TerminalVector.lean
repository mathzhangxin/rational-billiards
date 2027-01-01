/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec10_Mixed.LengthTestSources

/-!
# The terminal vector of the length test of the mixed case

The image of `ν` on the flat bundle is invariant and has the height bounds of Lemma 4.2
(`flat_heights`); the terminal representative of `F/G` has the Hodge length of its coordinate
vector (`termQ_hodge`). Tex 4381–4404.
-/

open MeasureTheory Set Matrix Filter Topology
open scoped ENNReal MatrixGroups

namespace RationalBilliards
namespace Sat10Mix

open Thm18 Thm18.StratumInputs Dynamics Moduli FlatGr Thm18.Cover Thm18.Cover.FlatBundle RelFlat
  MixedCase
  StageMixedV6 StageCodingV3 StageIncV3 StageDiscV7 Sat9Mix DiscreteAssembly StageMixRelV9
  Sat8Depth Cor59Alg L57R

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {𝔐 : SurfaceModel g κ A} {μ : Measure (unitAreaLocus A)}

/-- the image of `ν` on the flat bundle is invariant and has the height bounds of the hypotheses of
Section 5 -/
theorem flat_heights [𝔐.CoverFacts] (hg : 2 ≤ g) (hκ : ∀ i, 1 ≤ κ i) (x₀ : unitAreaLocus A)
    (I : StratumInputs 𝔐 μ) (FI : FlatInputs I.G)
    (ν : Measure (unitAreaLocus A)) [IsProbabilityMeasure ν] (hgoodν : ∀ᵐ x ∂ν, x ∈ I.G.good)
    (hU : ∀ s : ℝ, ν.map (fun y => SL2.uSL s • y) = ν)
    (hheight : ∀ N ∈ 𝔐.excludedLoci x₀, ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ j : ℕ,
      ∫⁻ y, 𝔐.height hg hκ N y ∂(ν.map fun y => SL2.aSL (-(j : ℝ)) • y) ≤ C) :
    ∃ F : 𝔐.excludedLoci x₀ → unitAreaLocus A → ℝ≥0∞, (∀ a, IsRegularHeight a.1 (F a)) ∧
      ∃ Cb : 𝔐.excludedLoci x₀ → ℝ≥0∞, (∀ a, Cb a ≠ ∞) ∧ IsProbabilityMeasure (ν.map (τB FI)) ∧
      (∀ t : ℝ, (ν.map (τB FI)).map (fun x => SL2.uSL t • x) = ν.map (τB FI)) ∧
      ∀ (s : ℕ) (a : 𝔐.excludedLoci x₀),
        ∫⁻ x, F a (proj FI 0 x) ∂((ν.map (τB FI)).map fun x => SL2.aSL (-(s : ℝ)) • x) ≤ Cb a := by
  let F : 𝔐.excludedLoci x₀ → unitAreaLocus A → ℝ≥0∞ := fun a => 𝔐.height hg hκ a.1
  have hF : ∀ a : 𝔐.excludedLoci x₀, IsRegularHeight a.1 (F a) := fun a =>
    𝔐.isRegularHeight_height hg hκ (a.2.imp id And.left)
  choose Cb hCb hH using fun a : 𝔐.excludedLoci x₀ => hheight a.1 a.2
  have hX : ∀ h : SL(2, ℝ), Measurable fun x : unitAreaLocus A => h • x := fun h =>
    (continuous_const_smul h).measurable
  have hZ : ∀ h : SL(2, ℝ), Measurable fun z : FlatBundle FI 0 => h • z := fun h =>
    (continuous_const_smul h).measurable
  refine ⟨F, hF, Cb, hCb,
    (Measure.isProbabilityMeasure_map_iff (measurable_τB FI).aemeasurable).2 inferInstance,
    map_τB_uSL FI ν hU hgoodν, fun s a => ?_⟩
  have hFm : Measurable (F a) := (hF a).lsc.measurable
  have hfπ : Measurable fun z : FlatBundle FI 0 => F a (proj FI 0 z) :=
    hFm.comp (continuous_proj FI 0).measurable
  rw [Measure.map_map (hZ _) (measurable_τB FI),
    lintegral_map hfπ ((hZ _).comp (measurable_τB FI))]
  calc ∫⁻ x, F a (proj FI 0 (((fun z => SL2.aSL (-(s : ℝ)) • z) ∘ τB FI) x)) ∂ν
      = ∫⁻ x, F a (SL2.aSL (-(s : ℝ)) • x) ∂ν := by
        refine lintegral_congr_ae (hgoodν.mono fun x hx => ?_)
        simp only [Function.comp_apply]
        rw [proj_smul, proj_τB FI hx]
    _ = ∫⁻ y, F a y ∂(ν.map fun y => SL2.aSL (-(s : ℝ)) • y) :=
        (lintegral_map hFm (hX _)).symm
    _ ≤ Cb a := hH a s

/-- the terminal representative has the Hodge length of its coordinate vector -/
theorem termQ_hodge (I : StratumInputs 𝔐 μ) (FI : FlatInputs I.G)
    (Fl : ∀ k, k ≤ I.G.V.N - 2 → FlatBundle FI 0 → bSub FI k) {l : ℕ} (hl : l + 2 ≤ I.G.V.N - 2)
    (ω : unitAreaLocus A) :
    (I.G.hL (I.G.sec ω) *ᵥ termQ I FI Fl hl ω) ⬝ᵥ (I.G.hL (I.G.sec ω) *ᵥ termQ I FI Fl hl ω) =
      eucl (I.wCan FI (Fl (l + 1) (Nat.le_of_succ_le hl)) (Fl (l + 1 + 1) hl) (τB FI ω)) ^ 2 := by
  have hu := I.G.isUnit_ρabs (dkB FI (I.G.sec ω))
  rw [← hodge_deck_dot (dkB FI (I.G.sec ω)), dkB_spec, termQ,
    Matrix.mulVec_mulVec _ (I.G.ρabs _) (I.G.ρabs _)⁻¹, Matrix.mul_nonsing_inv _ hu,
    Matrix.one_mulVec, eucl_sq]
  exact hL_bframe_dot (I := I) (secB FI (τB FI ω)) _

end Sat10Mix
end RationalBilliards
