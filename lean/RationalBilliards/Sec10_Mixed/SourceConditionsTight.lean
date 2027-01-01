/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec07_Leaves.StageMeasureWalk
import RationalBilliards.Sec10_Mixed.LengthTestSources

/-!
# The conditions at the sources hold off a small mass

The relations `IsW` and `IsB` of `Sat10Mix.mixSpec` ask, at a source `ω`, that the two end lifts
`s(ω)`, `s(a_{-j} ω)` are in the compact set `L_c` and that an event of Lemma 5.5 holds.

* `exists_lifts_compact`: for every `ε > 0` one compact set of lifts contains both end lifts off
  `ν`-mass `ε`, at every visit `j` ("Tightness follows from the height for the empty locus", tex
  913–914; the section is bounded on compact sets, `GeomData.sec_bdd`, tex 2954–2955);
* `flag_mass`: the lower bound of the volume cocycle of the plane `F_k` of the canonical flag fails
  with `ν`-mass at most `C e^{-cj}` (Lemma 4.2 for the graph measure of the flag).
-/

open MeasureTheory Set Matrix Filter Topology
open scoped ENNReal MatrixGroups

namespace RationalBilliards
namespace Sat10Mix

open Thm18 Thm18.StratumInputs Dynamics Moduli FlatGr Thm18.Cover Thm18.Cover.FlatBundle RelFlat
  MixedCase
  StageMixedV6 StageCodingV3 StageIncV3 StageDiscV7 Sat9Mix DiscreteAssembly StageMixRelV9
  Sat8Depth

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {𝔐 : SurfaceModel g κ A} {μ : Measure (unitAreaLocus A)}

/-- **Both end lifts are in one compact set off mass `ε`, at every visit** (tex 913–914, 2954–2955)
-/
theorem exists_lifts_compact [𝔐.CoverFacts] (hg : 2 ≤ g) (hκ : ∀ i, 1 ≤ κ i)
    (x₀ : unitAreaLocus A) (I : StratumInputs 𝔐 μ) (GD : GeomData I)
    (ν : Measure (unitAreaLocus A)) (hgood : ∀ᵐ x ∂ν, x ∈ I.G.good)
    (hheight : ∀ N ∈ 𝔐.excludedLoci x₀, ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ j : ℕ,
      ∫⁻ y, 𝔐.height hg hκ N y ∂(ν.map fun y => SL2.aSL (-(j : ℝ)) • y) ≤ C)
    {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ L : Set I.G.Mt, IsCompact L ∧ ∀ j : ℕ,
      ν {ω | ¬ (ω ∈ I.G.good ∧ I.G.sec ω ∈ L ∧ earlierLift I j ω ∈ L)} ≤ ε := by
  obtain ⟨Q, hQ, hm⟩ := tight_bwd_of_height hg hκ 𝔐 x₀ ν hheight (ε / 2) (ENNReal.half_pos hε.ne')
  obtain ⟨L, hL, hsec⟩ := GD.sec_bdd Q hQ
  refine ⟨L, hL, fun j => ?_⟩
  have h0 := hm 0
  have e0 : ∀ ω : unitAreaLocus A, SL2.aSL (-((0 : ℕ) : ℝ)) • ω = ω := fun ω => by
    simp [SL2.aSL_zero]
  simp only [e0] at h0
  calc ν {ω | ¬ (ω ∈ I.G.good ∧ I.G.sec ω ∈ L ∧ earlierLift I j ω ∈ L)}
      ≤ ν ({ω | ¬ ω ∈ I.G.good} ∪ ({ω | ω ∉ Q} ∪ {ω | SL2.aSL (-(j : ℝ)) • ω ∉ Q})) := by
        refine measure_mono fun ω hω => ?_
        by_contra hc
        simp only [mem_union, mem_ofPred_eq, not_or, not_not] at hc
        obtain ⟨h1, h2, h3⟩ := hc
        exact hω ⟨h1, hsec _ h2 h1.2, hsec _ h3 ((I.G.smul_mem_support_iff _ _).2 h1.2)⟩
    _ ≤ 0 + (ε / 2 + ε / 2) := by
        refine (measure_union_le _ _).trans (add_le_add (le_of_eq (ae_iff.1 hgood)) ?_)
        exact (measure_union_le _ _).trans (add_le_add h0 (hm j))
    _ = ε := by rw [zero_add, ENNReal.add_halves]

/-- **The absolute flag bound holds off mass `C e^{-cj}`** (Lemma 4.2 for the graph measure of the
canonical flag, tex 1387–1392, 4240–4241) -/
theorem flag_mass [𝔐.CoverFacts] (hg : 2 ≤ g) (hκ : ∀ i, 1 ≤ κ i) (x₀ : unitAreaLocus A)
    (hμ : IsAffineInvariantMeasure (abelianPeriodDim g m) A μ)
    (herg : ErgodicSMul SL(2, ℝ) (unitAreaLocus A) μ)
    (hsupp : μ.support = closure (MulAction.orbit SL(2, ℝ) x₀))
    (hdich : BackwardMoments.SupportDichotomy g κ A 𝔐 x₀)
    (huniq : BackwardMoments.AffineUnique g κ A x₀ μ)
    (I : StratumInputs 𝔐 μ) (FI : FlatInputs I.G)
    (O : ∀ b, 2 * b ≤ I.G.V.N - 2 → OseledetsInput I b)
    (ν : Measure (unitAreaLocus A)) [IsProbabilityMeasure ν]
    (hheight : ∀ N ∈ 𝔐.excludedLoci x₀, ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ j : ℕ,
      ∫⁻ y, 𝔐.height hg hκ N y ∂(ν.map fun y => SL2.aSL (-(j : ℝ)) • y) ≤ C)
    (hgood : ∀ᵐ x ∂ν, x ∈ I.G.good)
    (Fl : ∀ k, k ≤ I.G.V.N - 2 → FlatBundle FI 0 → bSub FI k) (hFl : I.IsCanonFlag FI ν Fl)
    {k : ℕ} (hk : k ≤ I.G.V.N - 2) {ε : ℝ} (hε : 0 < ε) :
    ∃ C c : ℝ, 0 < c ∧ ∀ j : ℕ,
      ν {ω | ¬ (I.Λ k - ε) * j ≤ -FlatBundle.c FI k (SL2.aSL (-(j : ℝ))) (Fl k hk (τB FI ω)).1} ≤
        ENNReal.ofReal (C * Real.exp (-c * j)) := by
  set R := Top10.rateSetting hg hκ 𝔐 x₀ μ hμ herg hsupp ν hheight hdich huniq I FI O with hR
  obtain ⟨C, c, hc, hm⟩ := R.growth hk hε
  have hFm := hFl.1 k hk
  have hτ := measurable_τB FI
  have hFt : Measurable fun x => Fl k hk (τB FI x) := hFm.comp hτ
  have hmap : (ν.map (τB FI)).map (Fl k hk) = ν.map fun x => Fl k hk (τB FI x) :=
    Measure.map_map hFm hτ
  set νk := (ν.map (τB FI)).map (Fl k hk) with hνk
  have hp : IsProbabilityMeasure νk := by
    rw [hmap]
    exact (Measure.isProbabilityMeasure_map_iff hFt.aemeasurable).2 inferInstance
  have hpr : Measurable fun z : bSub FI k => proj FI k z.1 :=
    (continuous_proj FI k).measurable.comp measurable_subtypeVal
  have hbase : νk.map (fun z => proj FI k z.1) =
      ν.map fun y => SL2.aSL (-((0 : ℕ) : ℝ)) • y := by
    rw [hmap, Measure.map_map hpr hFt]
    refine Measure.map_congr (hgood.mono fun x hx => ?_)
    have h1 : ∀ z : FlatBundle FI k, proj FI k z = proj FI 0 (piB FI k z) := fun z => by
      obtain ⟨z, rfl⟩ := mk_surjective FI k z; rfl
    have e0 : SL2.aSL (-((0 : ℕ) : ℝ)) • x = x := by simp [SL2.aSL_zero]
    change proj FI k (Fl k hk (τB FI x)).1 = _
    rw [h1, hFl.2.1 k hk, proj_τB FI hx]
    exact e0.symm
  refine ⟨C, c, hc, fun j => ?_⟩
  have h1 := hm j νk hp (hFl.2.2.1 k hk)
    (BridgeData717.liftHeights_of_base hg hκ 𝔐 x₀ μ hμ herg hsupp ν hheight hdich huniq I FI O νk 0
      hbase)
  calc ν {ω | ¬ (I.Λ k - ε) * j ≤ -FlatBundle.c FI k (SL2.aSL (-(j : ℝ))) (Fl k hk (τB FI ω)).1}
      ≤ ν ((fun x => Fl k hk (τB FI x)) ⁻¹'
        {z | ε * j < |R.cB k (SL2.aSL (-(j : ℝ))) z + j * I.Λ k|}) := by
        refine measure_mono fun ω hω => ?_
        have h2 : -FlatBundle.c FI k (SL2.aSL (-(j : ℝ))) (Fl k hk (τB FI ω)).1 < (I.Λ k - ε) * j :=
          not_le.1 hω
        change ε * j < |FlatBundle.c FI k (SL2.aSL (-(j : ℝ))) (Fl k hk (τB FI ω)).1 + j * I.Λ k|
        refine lt_of_lt_of_le ?_ (le_abs_self _)
        linarith
    _ ≤ νk {z | ε * j < |R.cB k (SL2.aSL (-(j : ℝ))) z + j * I.Λ k|} := by
        rw [hmap]
        exact Measure.le_map_apply hFt.aemeasurable _
    _ ≤ _ := by
        rw [← ofReal_measureReal]
        exact ENNReal.ofReal_le_ofReal h1

end Sat10Mix
end RationalBilliards
