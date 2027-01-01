/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec11_Relative.AtlasPatches
import RationalBilliards.Sec09_Counting.RetainedRegularStages

/-!
# The compact set that the patches of a relative stage cover

"A finite family suffices on the retained compact sets" (tex 2954–2955): the patches cover the
labels of the cubes that meet one compact set of small averaged loss, fixed before the cubes
(`RegCpt`, `exists_regCpt`, tex 2926–2933); the sources hit by no patch have small mass
(`hunc_of_cov`).
-/

open MeasureTheory Set Filter Topology Matrix ProbabilityTheory
open scoped ENNReal NNReal MatrixGroups

namespace RationalBilliards
namespace Sat13Rel

open Dynamics Moduli Thm18 StratumCharts StageChartsV2 Sat10Inc Sat11Com GeomAtlas GeomPatches
  GeomCharts StratumDisc2 StageCodingV3 PatchCharts

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)} {𝔐 : SurfaceModel g κ A}

/-- **A compact set of regular points with averaged loss at most `ε`** (C; tex 2926–2933,
2954–2955, 4056) -/
structure RegCpt (G : Cover (g := g) (κ := κ) μ) (ν : Measure (unitAreaLocus A))
    (lab : unitAreaLocus A → Measure (unitAreaLocus A)) (S : Set (Measure (unitAreaLocus A)))
    (ε : ℝ≥0∞) (C : Set (unitAreaLocus A)) : Prop where
  cpt : IsCompact C
  reg : ∃ U, IsOpen U ∧ ContinuousOn G.sec (U ∩ μ.support) ∧ C ⊆ U ∩ μ.support
  loss : ∀ᶠ N : ℕ in atTop, ∑ j ∈ Finset.Icc 1 N,
    stageMeas ν lab S {ω | SL2.aSL (-(j : ℝ)) • ω ∉ C} ≤ N * ε

/-- **the compact set exists** (tex 2926–2933), from the height moments and Lemma 2.3 -/
theorem exists_regCpt (hg : 2 ≤ g) (hκ : ∀ i, 1 ≤ κ i) (𝔐 : SurfaceModel g κ A)
    [𝔐.CoverFacts] (x₀ : unitAreaLocus A)
    (hμ : IsAffineInvariantMeasure (abelianPeriodDim g m) A μ)
    (herg : ErgodicSMul SL(2, ℝ) (unitAreaLocus A) μ)
    (hdich : BackwardMoments.SupportDichotomy g κ A 𝔐 x₀)
    (huniq : BackwardMoments.AffineUnique g κ A x₀ μ)
    (ν : Measure (unitAreaLocus A)) [IsProbabilityMeasure ν]
    (hνM : ν (closure (MulAction.orbit SL(2, ℝ) x₀))ᶜ = 0) (hνM' : ν (μ.support)ᶜ = 0)
    (hU : ∀ s : ℝ, ν.map (fun y => SL2.uSL s • y) = ν)
    (hheight : ∀ N ∈ 𝔐.excludedLoci x₀, ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ j : ℕ,
      ∫⁻ y, 𝔐.height hg hκ N y ∂(ν.map fun y => SL2.aSL (-(j : ℝ)) • y) ≤ C)
    {G : Cover (g := g) (κ := κ) μ} (hsecR : Sat9Sec.SecReg G)
    (lab : unitAreaLocus A → Measure (unitAreaLocus A)) (S : Set (Measure (unitAreaLocus A)))
    [hF : Fact (ν (lab ⁻¹' S) ≠ 0)] {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ C, RegCpt G ν lab S ε C := by
  obtain ⟨U, hUo, hU0, hUc⟩ := hsecR
  have hreg := 𝔐.isRegularHeight_height hg hκ
    (Or.inl rfl : (∅ : Set (unitAreaLocus A)) = ∅ ∨ _)
  have hM : ∀ᵐ x ∂ν, x ∈ μ.support := (measure_eq_zero_iff_ae_notMem.1 hνM').mono
    fun x hx => by simpa using hx
  obtain ⟨C, h1, h2, h3⟩ := exists_regular_ret hF.out (𝔐.height hg hκ ∅) hreg.lsc.measurable
    (fun ℓ hℓ => (hreg.compact_sublevel ℓ hℓ).1) (hheight ∅ (Or.inl rfl))
    (fun j => hM.mono fun ω hω => (G.smul_mem_support_iff _ _).2 hω)
    (Sat12Com.hnear_top hg hκ 𝔐 x₀ hμ herg hdich huniq ν hνM hU hheight hUo hU0) hε
  exact ⟨C, h1, ⟨U, hUo, hUc, h2⟩, h3⟩

variable {I : StratumInputs 𝔐 μ} {lab : unitAreaLocus A → Measure (unitAreaLocus A)}
  {Wst : Measure (unitAreaLocus A) → I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)} {p : ℕ}

/-- **the sources hit by no patch** (tex 2954–2955): the field `hunc` of the builder, from patches
that cover the cubes that meet the compact set -/
theorem hunc_of_cov (D : AtlasData I.G lab Wst p)
    (Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ))
    {ν : Measure (unitAreaLocus A)} [IsFiniteMeasure ν] {S : Set (Measure (unitAreaLocus A))}
    [Fact (ν (lab ⁻¹' S) ≠ 0)]
    (hνC : ∀ᵐ x ∂ν, ∀ q : I.G.Mt, I.G.pr q = x → I.G.comp q ∈ I.G.completeC) {ε : ℝ≥0∞}
    {C : Set (unitAreaLocus A)} (hC : RegCpt I.G ν lab S ε C) {Kp : ℕ}
    {Ap : Fin Kp → Set (Code I.G)} {Gd : ℕ → Set (unitAreaLocus A)}
    (hfull : ∀ i, Ap i ⊆ (cubeReadD D).full) (hcov : meetL D C ⊆ ⋃ i, Ap i)
    (hGd1 : ∀ j, ∀ᵐ ω ∂(stageMeas ν lab S), ω ∈ Gd j) :
    ∀ᶠ N : ℕ in atTop, ∑ j ∈ Finset.Icc 1 N, stageMeas ν lab S
      (⋃ i, patchHs (fun j => PlaqueAtlasT.earlyPt (atl D Wf) j) (hitD D Wf (Ap i) Gd) j)ᶜ ≤
        N * ε := by
  obtain ⟨U, -, -, hCU⟩ := hC.reg
  filter_upwards [hC.loss] with N hN
  refine (Finset.sum_le_sum fun j _ => ?_).trans hN
  refine hunc_hitD D Wf hfull hGd1 (fun j => ?_) (fun x hx => (hCU hx).2) (fun x hx hc => ?_) j
  · filter_upwards [hνC] with ω hω q hq
    have h1 := I.G.complete_τa (-(j : ℝ)) _ (hω (SL2.aSL (j : ℝ) • q) (by
      rw [I.G.pr_smul, hq, smul_smul, SL2.aSL_mul, add_neg_cancel, SL2.aSL_zero, one_smul]))
    rwa [← I.G.comp_a, smul_smul, SL2.aSL_mul, neg_add_cancel, SL2.aSL_zero, one_smul] at h1
  · obtain ⟨i, hi⟩ := mem_iUnion.1 (hcov ⟨x, hx, hc, rfl⟩)
    refine ⟨i, (hCU hx).2, hc, ?_⟩
    have hrd : (cubeReadD D).r (I.G.sec x) = (D.codeOf (I.G.sec x), D.zq (I.G.sec x)) :=
      D.rd_of_complete hc
    rw [hrd]
    exact hi

end Sat13Rel
end RationalBilliards
