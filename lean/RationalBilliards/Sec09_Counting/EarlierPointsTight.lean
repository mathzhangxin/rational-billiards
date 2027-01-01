/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec08_Matching.TightnessInMean
import RationalBilliards.Sec09_Counting.GoodBlockFactor

/-!
# Tightness of the earlier points and compact retained sets

The retained sets of a stage are preimages of compact sets of plaque data (`RetCpt`). By Markov's
inequality and the compactness of the sublevel sets of the height of the empty locus (Lemma 2.1)
the earlier points are tight in the mean (`cesaroTight_of_moment`, `cesaroTight_of_height`), so
such sets of mean mass close to one exist (`CesaroTight.toM`).
-/

open MeasureTheory Filter Topology Set Matrix
open scoped ENNReal NNReal MatrixGroups CompactlySupported Topology BoundedContinuousFunction

namespace RationalBilliards
namespace DiscreteBuilder

/-! ## 1. The consumer on untimed data -/

section Consumer

open ExperimentCore

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-- **Cesàro tightness with retained sets of an admissible class `Ret`** (the form of the
retention that the experiment needs): for every `ε > 0` a measurable admissible set `K` of earlier
data whose complement costs at most `N ε` over the visits `1 ≤ j ≤ N`.  On the stage charts the
admissible sets are the preimages `untime⁻¹' K₀` of compact sets of untimed plaque data
(`RetCpt`); the grid inputs are asked only on them.  (Without the class, `K = univ` would
satisfy the condition, and the compactness of the paper's "retained compact restrictions" would
be lost.) -/
def CesaroTightM (ρ : Measure X) (τ : ℕ → X → Y) (Ret : Set Y → Prop) : Prop :=
  ∀ ε : ℝ≥0∞, ε ≠ 0 → ∃ K : Set Y, Ret K ∧ MeasurableSet K ∧ ∀ N : ℕ,
    ∑ j ∈ Finset.Icc 1 N, ρ.map (τ j) Kᶜ ≤ N * ε

/-- the Cesàro tightness passes to a measure dominated by a finite multiple -/
theorem CesaroTightM.mono {ρ ρ' : Measure X} {τ : ℕ → X → Y} (hτ : ∀ j, Measurable (τ j))
    {Ret : Set Y → Prop} {c : ℝ≥0∞} (hc : c ≠ ⊤) (hle : ρ' ≤ c • ρ) (h : CesaroTightM ρ τ Ret) :
    CesaroTightM ρ' τ Ret := by
  intro ε hε
  by_cases hc0 : c = 0
  · obtain ⟨K, hKR, hK, -⟩ := h ε hε
    refine ⟨K, hKR, hK, fun N => ?_⟩
    refine ExperimentCore.sum_le_of_le (fun j => ?_) N
    rw [Measure.map_apply (hτ j) hK.compl]
    have := hle (τ j ⁻¹' Kᶜ)
    rw [smul_apply, hc0, zero_smul] at this
    exact (nonpos_iff_eq_zero.1 this).symm ▸ bot_le
  have hε' : ε / c ≠ 0 := by simp [hε, hc]
  obtain ⟨K, hKR, hK, hKs⟩ := h _ hε'
  refine ⟨K, hKR, hK, fun N => ?_⟩
  calc ∑ j ∈ Finset.Icc 1 N, ρ'.map (τ j) Kᶜ ≤ ∑ j ∈ Finset.Icc 1 N, c * ρ.map (τ j) Kᶜ := by
        gcongr with j
        rw [Measure.map_apply (hτ j) hK.compl, Measure.map_apply (hτ j) hK.compl]
        have := hle (τ j ⁻¹' Kᶜ)
        rwa [smul_apply, smul_eq_mul] at this
    _ = c * ∑ j ∈ Finset.Icc 1 N, ρ.map (τ j) Kᶜ := by rw [Finset.mul_sum]
    _ ≤ c * (N * (ε / c)) := by gcongr; exact hKs N
    _ = N * ε := by
        rw [mul_left_comm, ENNReal.mul_div_cancel hc0 hc]

end Consumer

/-! ## 3. The retention of the earlier points from the heights (`CesaroTight` derived) -/

section Tight

open Dynamics Moduli StratumCharts StageChartsV2

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (Dynamics.PeriodSpace (Dynamics.abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (Dynamics.unitAreaLocus A)}
  {G : Thm18.Cover (g := g) (κ := κ) μ} {Wf : G.Cmp → Submodule ℝ (Fin (G.V.dV - 1) → ℝ)}
  {p : ℕ}

/-- **(G) The plaque charts have compact closure over compact sets of the support** ("A finite
family suffices on the retained compact sets, using frame patches of compact closure",
tex 2954–2955; "the closed cube lies in a fixed larger region", tex 2948–2950): for every
compact set `C` of base points there is a compact set `K₀` of plaque data containing the plaque
reading `rd (sec x)` of the marked lift of every `x ∈ C` in the support whose lift lies in a
complete component.  This is a statement about the flat charts of the cover (the plaque labels
`𝒜` and the section coordinates `z ∈ I = [0,1)^p`, tex 2932–2942) and the choice of the marked
section `sec` (a locally finite fundamental domain); it is a geometric input, not derived. -/
def PlaqueProper (P : PlaqueAtlas G Wf p) : Prop :=
  ∀ C : Set (Dynamics.unitAreaLocus A), IsCompact C →
    ∃ K₀ : Set (P.𝒜 × (Fin p → ℝ)), IsCompact K₀ ∧
      ∀ x ∈ C, x ∈ μ.support → G.comp (G.sec x) ∈ G.completeC → P.rd (G.sec x) ∈ K₀

/-- **The retention of the earlier points, derived** (the paper's "take the retained compact
restrictions" of Convention 8.1, tex 2926–2933, and "Take a compact subset … Their simultaneous
retention costs arbitrarily little", tex 3359–3363).  Hypotheses: `F` a proper function (compact
sublevel sets; on the stratum the height `f_∅` of Lemma 2.1, `IsRegularHeight.compact_sublevel`)
with a uniform backward moment (D: the hypothesis of Theorem 1.10 for the empty locus,
`sup_j ∫ f_∅ dν_j < ∞`), and the plaque charts of compact closure `PlaqueProper` (G).  Proof
(probability): Markov's inequality gives `ν_j {F ≥ n} ≤ C / n ≤ ε` uniformly in `j`; the sublevel
set is compact, so its plaque data lie in a compact set `K₀` (adding the junk datum of the bad
sources); hence every visit loses at most `ε`. -/
theorem cesaroTight_of_moment (P : PlaqueAtlas G Wf p) (hPP : PlaqueProper P)
    (ν : Measure (Dynamics.unitAreaLocus A)) (F : Dynamics.unitAreaLocus A → ℝ≥0∞)
    (hFm : Measurable F) (hFc : ∀ ℓ : ℝ≥0∞, ℓ ≠ ⊤ → IsCompact {x | F x ≤ ℓ})
    (hmom : ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ j : ℕ,
      ∫⁻ y, F y ∂(ν.map fun y => SL2.aSL (-(j : ℝ)) • y) ≤ C) :
    DiscreteRepair.CesaroTight P ν := by
  obtain ⟨C, hC, hCj⟩ := hmom
  intro ε hε
  obtain ⟨n, hn⟩ := ENNReal.exists_nat_mul_gt hε hC
  have hn0 : (n : ℝ≥0∞) ≠ 0 := by
    rintro h0
    rw [h0, zero_mul] at hn
    exact absurd hn (not_lt.2 bot_le)
  obtain ⟨K', hK', hK'mem⟩ := hPP {x | F x ≤ n} (hFc _ (ENNReal.natCast_ne_top n))
  refine ⟨K' ∪ {P.out}, hK'.union isCompact_singleton, fun N => ?_⟩
  have hKm : MeasurableSet (K' ∪ {P.out}) := (hK'.union isCompact_singleton).measurableSet
  have hsmul : ∀ j : ℕ, Measurable fun y : Dynamics.unitAreaLocus A => SL2.aSL (-(j : ℝ)) • y :=
    fun j => (continuous_const_smul _).measurable
  refine ExperimentCore.sum_le_of_le (fun j => ?_) N
  have hmeas : Measurable fun ω => PlaqueAtlasT.untime P (PlaqueAtlasT.earlyPt P j ω) :=
    (PlaqueAtlasT.measurable_untime P).comp (PlaqueAtlasT.measurable_earlyPt P j)
  rw [Measure.map_apply hmeas hKm.compl]
  have hsub : (fun ω => PlaqueAtlasT.untime P (PlaqueAtlasT.earlyPt P j ω)) ⁻¹'
      (K' ∪ {P.out})ᶜ ⊆ (fun y => SL2.aSL (-(j : ℝ)) • y) ⁻¹' {y | (n : ℝ≥0∞) ≤ F y} := by
    intro ω hω
    simp only [mem_preimage, mem_compl_iff, mem_union, mem_singleton_iff, not_or] at hω
    simp only [mem_preimage, mem_ofPred_eq]
    by_contra hlt
    push Not at hlt
    apply hω.1
    have he : PlaqueAtlasT.untime P (PlaqueAtlasT.earlyPt P j ω) = P.earlyPt j ω := rfl
    rw [he]
    classical
    by_cases hg : ω ∈ goodAt G j
    · simp only [PlaqueAtlas.earlyPt, hg, ↓reduceIte]
      exact hK'mem _ hlt.le ((G.smul_mem_support_iff _ _).2 hg.1) hg.2
    · exfalso
      apply hω.2
      rw [he]
      simp [PlaqueAtlas.earlyPt, hg]
  calc ν ((fun ω => PlaqueAtlasT.untime P (PlaqueAtlasT.earlyPt P j ω)) ⁻¹' (K' ∪ {P.out})ᶜ)
      ≤ ν ((fun y => SL2.aSL (-(j : ℝ)) • y) ⁻¹' {y | (n : ℝ≥0∞) ≤ F y}) := measure_mono hsub
    _ = (ν.map fun y => SL2.aSL (-(j : ℝ)) • y) {y | (n : ℝ≥0∞) ≤ F y} :=
        (Measure.map_apply (hsmul j) (measurableSet_le measurable_const hFm)).symm
    _ ≤ (∫⁻ y, F y ∂(ν.map fun y => SL2.aSL (-(j : ℝ)) • y)) / n :=
        meas_ge_le_lintegral_div hFm.aemeasurable hn0 (ENNReal.natCast_ne_top n)
    _ ≤ C / n := by gcongr; exact hCj j
    _ ≤ ε := ENNReal.div_le_of_le_mul (by rw [mul_comm]; exact hn.le)

/-- **`CesaroTight` from the top-level hypothesis `hheight` of Theorem 1.10** (the empty locus
`∅ ∈ 𝒜_M` and its height `f_∅`, whose sublevel sets are compact by Lemma 2.1,
`SurfaceModel.isRegularHeight_height`) and the plaque charts of compact closure (G). -/
theorem cesaroTight_of_height (hg : 2 ≤ g) (hκ : ∀ i, 1 ≤ κ i) (𝔐 : SurfaceModel g κ A)
    [𝔐.CoverFacts] (x₀ : Dynamics.unitAreaLocus A) (P : PlaqueAtlas G Wf p)
    (hPP : PlaqueProper P) (ν : Measure (Dynamics.unitAreaLocus A))
    (hheight : ∀ N ∈ 𝔐.excludedLoci x₀, ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ j : ℕ,
      ∫⁻ y, 𝔐.height hg hκ N y ∂(ν.map fun y => SL2.aSL (-(j : ℝ)) • y) ≤ C) :
    DiscreteRepair.CesaroTight P ν := by
  have hreg := 𝔐.isRegularHeight_height hg hκ
    (Or.inl rfl : (∅ : Set (Dynamics.unitAreaLocus A)) = ∅ ∨ _)
  exact cesaroTight_of_moment P hPP ν _ hreg.lsc.measurable
    (fun ℓ hℓ => (hreg.compact_sublevel ℓ hℓ).1) (hheight ∅ (Or.inl rfl))

/-- **The admissible retained sets on the stage charts**: preimages `untime⁻¹' K₀` of compact sets
of untimed plaque data (compact in every time slice; not compact, since they meet every slice when
`K₀ ≠ ∅`). -/
def RetCpt (P : PlaqueAtlas G Wf p) (Kc : Set ((ℕ × P.𝒜) × (Fin p → ℝ))) : Prop :=
  ∃ K₀ : Set (P.𝒜 × (Fin p → ℝ)), IsCompact K₀ ∧ Kc = PlaqueAtlasT.untime P ⁻¹' K₀

/-- **`CesaroTight` on the untimed data gives the timed retention `CesaroTightM`** with the
retained timed set `untime⁻¹' K₀` (admissible, `RetCpt`; measurable, not compact). -/
theorem CesaroTight.toM {P : PlaqueAtlas G Wf p} {ν : Measure (Dynamics.unitAreaLocus A)}
    (h : DiscreteRepair.CesaroTight P ν) :
    CesaroTightM ν (PlaqueAtlasT.earlyPt P) (RetCpt P) := by
  intro ε hε
  obtain ⟨K₀, hK₀, hs⟩ := h ε hε
  refine ⟨PlaqueAtlasT.untime P ⁻¹' K₀, ⟨K₀, hK₀, rfl⟩,
    PlaqueAtlasT.measurable_untime P hK₀.measurableSet, fun N => ?_⟩
  refine le_trans (le_of_eq ?_) (hs N)
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Measure.map_apply (PlaqueAtlasT.measurable_earlyPt P j)
      (PlaqueAtlasT.measurable_untime P hK₀.measurableSet).compl,
    Measure.map_apply ((show Measurable fun ω =>
        PlaqueAtlasT.untime P (PlaqueAtlasT.earlyPt P j ω) from
      (PlaqueAtlasT.measurable_untime P).comp (PlaqueAtlasT.measurable_earlyPt P j)))
      hK₀.measurableSet.compl]
  rfl

end Tight

end DiscreteBuilder
end RationalBilliards
