/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec08_Matching.FineCubes
import RationalBilliards.Sec08_Matching.AlignedCubes
import RationalBilliards.Sec08_Matching.SmallPatches

/-!
# The patches, the cover and the small boxes, chosen together

The patches of a discrete stage (`exists_discPatches`, tex 2943–2957, 3101–3150) and of a relative
stage (`exists_relPatches`, tex 2943–2957, 4785–4786): finitely many small boxes with cubes inside
the charts that cover the compact restriction.
-/

open MeasureTheory Set Filter Topology Matrix Metric
open scoped ENNReal NNReal MatrixGroups

namespace RationalBilliards
namespace Sat15Com

open Sat10Inc Sat11Com
open GeomCharts GeomAtlas GeomPatches Dynamics Moduli Thm18 StratumCharts StageChartsV2
open StratumDisc StratumDisc2 StageCodingV3 StratumExp ExperimentCore PatchCharts

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)} {𝔐 : SurfaceModel g κ A}
  {I : StratumInputs 𝔐 μ} {lab : unitAreaLocus A → Measure (unitAreaLocus A)}
  {Wst : Measure (unitAreaLocus A) → I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)} {p : ℕ}

/-- **the patches of a discrete stage** (C, constructed; tex 2943–2957, 3101).  Order: the atlas and
`Kr`; the compact set `Kb` of regular marked points and `n₀`; the side `L/(n+1)`, `n ≥ n₀`; the
margin `ρ` of the sheets, `δ₀, c₁, C₂`; the margin `δ ≤ δ₀` of the cube coordinates and the size
`r`;
the patches. -/
theorem exists_discPatches (I7 : Sec7Inputs I.G) (hι : SecIotaBdd I.G) (hιs : Sat11Mix.SecIso I.G)
    (D : AtlasData I.G lab Wst p) (Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ))
    {Kr : Set ((ℕ × (atl D Wf).𝒜) × (Fin p → ℝ))} (hKr : RetReg (atl D Wf) Kr) :
    ∃ Kb : Set I.G.Mt, IsCompact Kb ∧ Kb ⊆ interior (fdom I.G) ∧ IsCompact (I.G.pr '' Kb) ∧
      ∃ n₀ : ℕ, ∀ n, n₀ ≤ n → ∃ ρ > 0, ∃ δ₀ > 0, ∃ c₁ > 0, ∃ C₂ > 0, ∀ δ ≤ δ₀, ∀ r > 0,
        ∃ (Kp : ℕ) (Ap : Fin Kp → Set (Code I.G)), (∀ i, MeasurableSet (Ap i)) ∧
          (∀ i, Ap i ⊆ (cubeReadD (Sat14Disc.sub D n)).full) ∧
          (∀ i, Ap i ⊆ cubesIn (Sat14Disc.sub D n) Kb) ∧
          (∀ j, ∀ ω ∈ goodAt I.G j, PlaqueAtlasT.earlyPt (atl D Wf) j ω ∈ Kr →
            (PlaqueAtlasT.earlyPt (atl (Sat14Disc.sub D n) Wf) j ω).1.2 ∈ ⋃ i, Ap i) ∧
          (∀ i, ∀ y : (atl (Sat14Disc.sub D n) Wf).𝒜 × (Fin p → ℝ), y.1 ∈ Ap i →
            y.2 ∈ Icc (0 : Fin p → ℝ) 1 →
              I.G.pr ((atl (Sat14Disc.sub D n) Wf).plaqueEv y) ∈ I.G.pr '' Kb) ∧
          ∀ i, ∀ a ∈ Ap i, ∀ a' ∈ Ap i,
            PairBd (atl (Sat14Disc.sub D n) Wf) Kb ρ r δ c₁ C₂ a a' := by
  obtain ⟨Kb, hKb, hKb2, n₀, h⟩ := Sat14Com.exists_patches_ret I7 hι D Wf hKr
  refine ⟨Kb, hKb, hKb2, hKb.image I.G.pr_cont, n₀, fun n hn => ?_⟩
  obtain ⟨ρ, hρ, δ₀, hδ₀, c₁, hc₁, C₂, hC₂, hP⟩ :=
    exists_patch85 I7 hι hιs (Sat14Disc.sub D n) Wf hKb
  refine ⟨ρ, hρ, δ₀, hδ₀, c₁, hc₁, C₂, hC₂, fun δ hδ r hr => ?_⟩
  obtain ⟨Kp, B, hB, hBu, hPB⟩ := hP δ hδ r hr
  obtain ⟨h1, h2, h3⟩ := h n hn (Sat14Disc.sub D n) rfl B hB hBu
  exact ⟨Kp, fun i => B i ∩ cubesIn (Sat14Disc.sub D n) Kb, h1, fun i a ha => ha.2.1, h2, h3,
    fun i y hy hz => ⟨_, mem_closed_cube I7 (Sat14Disc.sub D n) hKb.isClosed hy.2 y.2 hz, rfl⟩,
    hPB⟩

/-- **the patches of a relative stage** (C, constructed; tex 2943–2957, 4785): `Cr` a compact set of
regular points of the section (`Sat13Rel.RegCpt`).  Order: `Cr` and an atlas; `Kb`, `L₀`; the side
`L ≤ L₀`; `ρ, δ₀, c₁, C₂`; `δ`, `r`; the patches -/
theorem exists_relPatches (I7 : Sec7Inputs I.G) (hι : SecIotaBdd I.G) (hιs : Sat11Mix.SecIso I.G)
    (D : AtlasData I.G lab Wst p) (Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ))
    {U Cr : Set (unitAreaLocus A)} (hU : IsOpen U) (hUc : ContinuousOn I.G.sec (U ∩ μ.support))
    (hC : IsCompact Cr) (hCU : Cr ⊆ U ∩ μ.support) :
    ∃ Kb : Set I.G.Mt, IsCompact Kb ∧ Kb ⊆ interior (fdom I.G) ∧ ∃ L₀ : ℝ, 0 < L₀ ∧
      ∀ (L : ℝ) (hL : 0 < L), L ≤ L₀ → ∃ ρ > 0, ∃ δ₀ > 0, ∃ c₁ > 0, ∃ C₂ > 0, ∀ δ ≤ δ₀, ∀ r > 0,
        ∃ (Kp : ℕ) (Ap : Fin Kp → Set (Code I.G)), (∀ i, MeasurableSet (Ap i)) ∧
          (∀ i, Ap i ⊆ (cubeReadD (withSide D L hL)).full) ∧
          (∀ i, Ap i ⊆ cubesIn (withSide D L hL) Kb) ∧
          meetL (withSide D L hL) Cr ⊆ ⋃ i, Ap i ∧
          ∀ i, ∀ a ∈ Ap i, ∀ a' ∈ Ap i,
            PairBd (atl (withSide D L hL) Wf) Kb ρ r δ c₁ C₂ a a' := by
  obtain ⟨Kb, hKb, hKb2, L₀, h0, h⟩ := exists_side_cpt I7 hι hU hUc hC hCU D
  refine ⟨Kb, hKb, hKb2, L₀, h0, fun L hL hLL => ?_⟩
  obtain ⟨ρ, hρ, δ₀, hδ₀, c₁, hc₁, C₂, hC₂, hP⟩ :=
    exists_patch85 I7 hι hιs (withSide D L hL) Wf hKb
  refine ⟨ρ, hρ, δ₀, hδ₀, c₁, hc₁, C₂, hC₂, fun δ hδ r hr => ?_⟩
  obtain ⟨Kp, B, hB, hBu, hPB⟩ := hP δ hδ r hr
  refine ⟨Kp, fun i => B i ∩ cubesIn (withSide D L hL) Kb,
    fun i => (hB i).inter (measurableSet_cubesIn _ hKb.measurableSet), fun i a ha => ha.2.1,
    fun i a ha => ha.2, fun a ha => ?_, hPB⟩
  obtain ⟨h1, h2⟩ := h L hL hLL a ha
  rw [← iUnion_inter, hBu, univ_inter]
  refine ⟨h1, ?_⟩
  have he : {z | z ∈ Ib p ∧ (cubeReadD (withSide D L hL)).ev (a, z) ∉ Kb} = ∅ :=
    eq_empty_of_forall_notMem fun z hz => hz.2 (h2 z hz.1)
  rw [he, measure_empty]

section Lab

open StageTestsV4 DiscreteAssembly Sat10Rel

variable {G : Cover (g := g) (κ := κ) μ} {Wf : G.Cmp → Submodule ℝ (Fin (G.V.dV - 1) → ℝ)} {p₁ : ℕ}
  (P : PlaqueAtlas G Wf p₁) {K : DiscreteConstants} (hd : K.d = G.V.dV)

lemma eucl_le_norm (v : Fin G.V.dV → ℝ) : eucl v ≤ (G.V.dV + 1) * ‖v‖ := by
  have hd0 : (0 : ℝ) ≤ G.V.dV := Nat.cast_nonneg _
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  calc v ⬝ᵥ v ≤ G.V.dV * ‖v‖ ^ 2 := nsq_le_norm_sq v
    _ ≤ (G.V.dV + 1) ^ 2 * ‖v‖ ^ 2 := by gcongr; nlinarith
    _ = _ := by ring

lemma norm_le_eucl (v : Fin G.V.dV → ℝ) : ‖v‖ ≤ eucl v :=
  Real.le_sqrt_of_sq_le (norm_sq_le_nsq v)

end Lab

end Sat15Com
end RationalBilliards
