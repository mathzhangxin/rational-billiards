/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec09_Counting.WholeCubes
import RationalBilliards.Sec11_Relative.CompactRestriction
import RationalBilliards.Sec08_Matching.RetainedRegularPoints

/-!
# Retained sets over regular points of the marked section, at the stages

The marked section is a Borel choice, continuous off a closed `μ`-null set, near which two close
points can have different return matrices ("fix an ordered pair of patches", tex 3718). By Lemma
2.3 the earlier points avoid a neighbourhood of this set up to small mass; so there are retained
sets over compact sets of regular points for the measure of every stage (Convention 8.1, tex
2926–2933, 2943–2955, 3721–3723, 3763–3771, 4056).
-/

open MeasureTheory Set Filter Topology Matrix
open scoped ENNReal NNReal MatrixGroups BoundedContinuousFunction

namespace RationalBilliards
namespace Sat12Com

open Dynamics Moduli Thm18 StratumCharts StageChartsV2 Sat10Inc Sat11Com GeomAtlas DiscreteBuilder
open StratumDisc2

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A]

/-- the integrals against the discrete backward averages, in the form of `Sat10Inc.hnear_of_avg` -/
theorem avg_of_discAvgP {Y : Type} [TopologicalSpace Y] [T2Space Y]
    [TopologicalSpace.PseudoMetrizableSpace Y] [SecondCountableTopology Y] [MeasurableSpace Y]
    [BorelSpace Y] [MulAction SL(2, ℝ) Y] [ContinuousSMul SL(2, ℝ) Y] {μ : ProbabilityMeasure Y}
    (ν : Measure Y) [IsProbabilityMeasure ν]
    (h : Tendsto (BackwardMoments.discAvgP ν) atTop (𝓝 μ)) (f : Y →ᵇ ℝ) :
    Tendsto (fun N : ℕ => (N : ℝ)⁻¹ *
      ∑ j ∈ Finset.Icc 1 N, ∫ z, f z ∂(ν.map fun y => SL2.aSL (-(j : ℝ)) • y)) atTop
        (𝓝 (∫ z, f z ∂(μ : Measure Y))) := by
  have h1 := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 h) f
  refine h1.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with N hN
  rw [BackwardMoments.coe_discAvgP ν hN, BackwardMoments.discAvg, integral_smul_measure,
    integral_finsetSum_measure fun j _ => f.integrable _, ENNReal.toReal_inv,
    ENNReal.toReal_natCast, smul_eq_mul]
  have e : ∀ F : ℝ → ℝ, ∑ j ∈ Finset.range N, F ((j : ℝ) + 1) =
      ∑ j ∈ Finset.Icc 1 N, F (j : ℝ) := fun F => by
    rw [Finset.range_eq_Ico, Finset.sum_Ico_add' (fun j : ℕ => F (j : ℝ)) 0 N 1 |>.symm.trans
      (Finset.sum_congr rfl fun j _ => by push_cast; rfl) |>.symm]
    exact Finset.sum_congr (by ext; simp) fun _ _ => rfl
  exact congrArg _ (e fun s => ∫ z, f z ∂(BackwardMoments.bwd ν s))

/-- **Lemma 2.3 for `ν` itself** (tex 2.3; `ErgodicDecompositionP.tendsto_backward_averages''`): the
averages over the visits `1, …, N` of the earlier laws tend weakly to `μ` -/
theorem tendsto_avg (hg : 2 ≤ g) (hκ : ∀ i, 1 ≤ κ i) (𝔐 : SurfaceModel g κ A) [𝔐.CoverFacts]
    (x₀ : unitAreaLocus A) {μ : Measure (unitAreaLocus A)}
    (hμ : IsAffineInvariantMeasure (abelianPeriodDim g m) A μ)
    (herg : ErgodicSMul SL(2, ℝ) (unitAreaLocus A) μ)
    (hdich : BackwardMoments.SupportDichotomy g κ A 𝔐 x₀)
    (huniq : BackwardMoments.AffineUnique g κ A x₀ μ)
    (ν : Measure (unitAreaLocus A)) [IsProbabilityMeasure ν]
    (hνM : ν (closure (MulAction.orbit SL(2, ℝ) x₀))ᶜ = 0)
    (hU : ∀ s : ℝ, ν.map (fun y => SL2.uSL s • y) = ν)
    (hheight : ∀ N ∈ 𝔐.excludedLoci x₀, ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ j : ℕ,
      ∫⁻ y, 𝔐.height hg hκ N y ∂(ν.map fun y => SL2.aSL (-(j : ℝ)) • y) ≤ C)
    (f : unitAreaLocus A →ᵇ ℝ) :
    Tendsto (fun N : ℕ => (N : ℝ)⁻¹ *
      ∑ j ∈ Finset.Icc 1 N, ∫ z, f z ∂(ν.map fun y => SL2.aSL (-(j : ℝ)) • y)) atTop
        (𝓝 (∫ z, f z ∂μ)) := by
  have h0 : ν ≤ (1 : ℝ≥0∞) • ν := by rw [one_smul]
  have h := (ErgodicDecompositionP.tendsto_backward_averages'' hg hκ 𝔐 x₀ μ hμ herg hdich huniq ν
    hνM hheight ν hU ENNReal.one_ne_top h0).1
  exact avg_of_discAvgP ν h f

/-- **the premise `hnear` of `Sat11Com.exists_retReg`**: a small neighbourhood of the cut `Uᶜ` of
the section is visited rarely on average, for all large `N` (tex 2926–2933) -/
theorem hnear_top (hg : 2 ≤ g) (hκ : ∀ i, 1 ≤ κ i) (𝔐 : SurfaceModel g κ A) [𝔐.CoverFacts]
    (x₀ : unitAreaLocus A) {μ : Measure (unitAreaLocus A)}
    (hμ : IsAffineInvariantMeasure (abelianPeriodDim g m) A μ)
    (herg : ErgodicSMul SL(2, ℝ) (unitAreaLocus A) μ)
    (hdich : BackwardMoments.SupportDichotomy g κ A 𝔐 x₀)
    (huniq : BackwardMoments.AffineUnique g κ A x₀ μ)
    (ν : Measure (unitAreaLocus A)) [IsProbabilityMeasure ν]
    (hνM : ν (closure (MulAction.orbit SL(2, ℝ) x₀))ᶜ = 0)
    (hU : ∀ s : ℝ, ν.map (fun y => SL2.uSL s • y) = ν)
    (hheight : ∀ N ∈ 𝔐.excludedLoci x₀, ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ j : ℕ,
      ∫⁻ y, 𝔐.height hg hκ N y ∂(ν.map fun y => SL2.aSL (-(j : ℝ)) • y) ≤ C)
    {U : Set (unitAreaLocus A)} (hUo : IsOpen U) (hU0 : μ Uᶜ = 0) :
    ∀ ε : ℝ≥0∞, ε ≠ 0 → ∃ V : Set (unitAreaLocus A), IsOpen V ∧ Uᶜ ⊆ V ∧
      ∀ᶠ N : ℕ in atTop, ∑ j ∈ Finset.Icc 1 N, ν {ω | SL2.aSL (-(j : ℝ)) • ω ∈ V} ≤ N * ε := by
  have : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
  exact fun ε hε => hnear_of_avg ν
    (tendsto_avg hg hκ 𝔐 x₀ hμ herg hdich huniq ν hνM hU hheight) hUo hU0 hε

section Stage

variable {μ : Measure (unitAreaLocus A)} {G : Cover (g := g) (κ := κ) μ}
  {Wf : G.Cmp → Submodule ℝ (Fin (G.V.dV - 1) → ℝ)} {p : ℕ}

/-- **Retained sets over regular points of the section, at a stage** (tex 2926–2933, 2943–2955,
4056).  For every plaque atlas `P` with `PlaqueProper` and every share `ε > 0` there is a retained
set `Kr` over a compact set of **interior points of the fundamental domain of the section**
(`RetReg`) whose averaged loss under the stage measure is at most `ε` for all large `N`.

The discarded sources are those whose earlier point is high (Markov, uniform in the visit) or in a
neighbourhood `V` of the cut `Uᶜ` of the Borel section.  The second loss is controlled on average
only (Lemma 2.3), hence `∀ᶠ N`.

Hypotheses: those of Theorem 1.10; `hdich`, `huniq` (as there); `hsecR` (C: `SecReg`); `hPP` (proved
from `PhiLocBdd` and `GeomData.sec_bdd` for atlas data, see `exists_retReg_atl`); `hνC` (premise of
the clauses) -/
theorem exists_retReg_stage (hg : 2 ≤ g) (hκ : ∀ i, 1 ≤ κ i) (𝔐 : SurfaceModel g κ A)
    [𝔐.CoverFacts] (x₀ : unitAreaLocus A)
    (hμ : IsAffineInvariantMeasure (abelianPeriodDim g m) A μ)
    (herg : ErgodicSMul SL(2, ℝ) (unitAreaLocus A) μ)
    (hsupp : μ.support = closure (MulAction.orbit SL(2, ℝ) x₀))
    (hdich : BackwardMoments.SupportDichotomy g κ A 𝔐 x₀)
    (huniq : BackwardMoments.AffineUnique g κ A x₀ μ)
    (ν : Measure (unitAreaLocus A)) [IsProbabilityMeasure ν]
    (hνM : ν (closure (MulAction.orbit SL(2, ℝ) x₀))ᶜ = 0)
    (hU : ∀ s : ℝ, ν.map (fun y => SL2.uSL s • y) = ν)
    (hheight : ∀ N ∈ 𝔐.excludedLoci x₀, ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ j : ℕ,
      ∫⁻ y, 𝔐.height hg hκ N y ∂(ν.map fun y => SL2.aSL (-(j : ℝ)) • y) ≤ C)
    (hνC : ∀ᵐ x ∂ν, ∀ q : G.Mt, G.pr q = x → G.comp q ∈ G.completeC)
    (hsecR : Sat9Sec.SecReg G) (P : PlaqueAtlas G Wf p) (hPP : PlaqueProper P)
    (lab : unitAreaLocus A → Measure (unitAreaLocus A)) (S : Set (Measure (unitAreaLocus A)))
    [hF : Fact (ν (lab ⁻¹' S) ≠ 0)] {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ Kr : Set ((ℕ × P.𝒜) × (Fin p → ℝ)), RetReg P Kr ∧ MeasurableSet Kr ∧ ∀ᶠ N : ℕ in atTop,
      ∑ j ∈ Finset.Icc 1 N, (stageMeas ν lab S).map (PlaqueAtlasT.earlyPt P j) Krᶜ ≤ N * ε := by
  obtain ⟨U, hUo, hU0, hUc⟩ := hsecR
  have hreg := 𝔐.isRegularHeight_height hg hκ
    (Or.inl rfl : (∅ : Set (unitAreaLocus A)) = ∅ ∨ _)
  set a := ν (lab ⁻¹' S) with ha
  have ha0 : a ≠ 0 := hF.out
  have hat : a ≠ ⊤ := measure_ne_top _ _
  obtain ⟨Kr, hKr, hKm, hl⟩ := exists_retReg P hPP ν (hsupp ▸ hνM) hνC hUo hUc
    (𝔐.height hg hκ ∅) hreg.lsc.measurable (fun ℓ hℓ => (hreg.compact_sublevel ℓ hℓ).1)
    (hheight ∅ (Or.inl rfl)) (hnear_top hg hκ 𝔐 x₀ hμ herg hdich huniq ν hνM hU hheight hUo hU0)
    (mul_ne_zero ha0 hε)
  refine ⟨Kr, hKr, hKm, hl.mono fun N hN => ?_⟩
  have h1 : ∀ j : ℕ, (stageMeas ν lab S).map (PlaqueAtlasT.earlyPt P j) Krᶜ ≤
      a⁻¹ * ν.map (PlaqueAtlasT.earlyPt P j) Krᶜ := fun j => by
    rw [Measure.map_apply (PlaqueAtlasT.measurable_earlyPt P j) hKm.compl,
      Measure.map_apply (PlaqueAtlasT.measurable_earlyPt P j) hKm.compl]
    exact stageMeas_le ν _
  calc _ ≤ ∑ j ∈ Finset.Icc 1 N, a⁻¹ * ν.map (PlaqueAtlasT.earlyPt P j) Krᶜ :=
        Finset.sum_le_sum fun j _ => h1 j
    _ = a⁻¹ * ∑ j ∈ Finset.Icc 1 N, ν.map (PlaqueAtlasT.earlyPt P j) Krᶜ := by
        rw [Finset.mul_sum]
    _ ≤ a⁻¹ * (N * (a * ε)) := by gcongr
    _ = N * ε := by
        rw [mul_left_comm (N : ℝ≥0∞), ← mul_assoc, ENNReal.inv_mul_cancel ha0 hat, one_mul]

/-- **with good sources**: a set `Gs` of good points in a compact set (`hKr`-side as
`exists_retReg_stage`; `Gs` for the terminal bound of Lemma 9.2, tex 3658–3663).  The loss is
charged jointly: sources with retained earlier plaque datum that lie in `Gs` -/
theorem exists_retReg_good (hg : 2 ≤ g) (hκ : ∀ i, 1 ≤ κ i) (𝔐 : SurfaceModel g κ A)
    [𝔐.CoverFacts] (x₀ : unitAreaLocus A)
    (hμ : IsAffineInvariantMeasure (abelianPeriodDim g m) A μ)
    (herg : ErgodicSMul SL(2, ℝ) (unitAreaLocus A) μ)
    (hsupp : μ.support = closure (MulAction.orbit SL(2, ℝ) x₀))
    (hdich : BackwardMoments.SupportDichotomy g κ A 𝔐 x₀)
    (huniq : BackwardMoments.AffineUnique g κ A x₀ μ)
    (ν : Measure (unitAreaLocus A)) [IsProbabilityMeasure ν]
    (hνM : ν (closure (MulAction.orbit SL(2, ℝ) x₀))ᶜ = 0)
    (hU : ∀ s : ℝ, ν.map (fun y => SL2.uSL s • y) = ν)
    (hheight : ∀ N ∈ 𝔐.excludedLoci x₀, ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ j : ℕ,
      ∫⁻ y, 𝔐.height hg hκ N y ∂(ν.map fun y => SL2.aSL (-(j : ℝ)) • y) ≤ C)
    (hνC : ∀ᵐ x ∂ν, ∀ q : G.Mt, G.pr q = x → G.comp q ∈ G.completeC)
    (hνg : ∀ᵐ x ∂ν, x ∈ G.good)
    (hsecR : Sat9Sec.SecReg G) (P : PlaqueAtlas G Wf p) (hPP : PlaqueProper P)
    (lab : unitAreaLocus A → Measure (unitAreaLocus A)) (S : Set (Measure (unitAreaLocus A)))
    [hF : Fact (ν (lab ⁻¹' S) ≠ 0)] {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ (Kr : Set ((ℕ × P.𝒜) × (Fin p → ℝ))) (Gs : Set (unitAreaLocus A)),
      RetReg P Kr ∧ MeasurableSet Kr ∧ MeasurableSet Gs ∧ Gs ⊆ G.good ∧
      (∃ C₀, IsCompact C₀ ∧ Gs ⊆ C₀) ∧ ∀ᶠ N : ℕ in atTop, ∑ j ∈ Finset.Icc 1 N,
        stageMeas ν lab S (PlaqueAtlasT.earlyPt P j ⁻¹' Kr ∩ Gs)ᶜ ≤ N * ε := by
  have := Labels.polishSpace_unitAreaLocus (g := g) (κ := κ) (A := A)
  have hε2 : ε / 2 ≠ 0 := (ENNReal.half_pos hε).ne'
  obtain ⟨Kr, h1, hKm, h3⟩ := exists_retReg_stage hg hκ 𝔐 x₀ hμ herg hsupp hdich huniq ν hνM hU
    hheight hνC hsecR P hPP lab S hε2
  obtain ⟨C₀, -, hC₀, hC₀l⟩ := (MeasurableSet.univ (α := unitAreaLocus A)).exists_isCompact_sdiff_lt
    (measure_ne_top (stageMeas ν lab S) _) hε2
  rw [← compl_eq_univ_sdiff] at hC₀l
  have h0 : ν (toMeasurable ν (G.goodᶜ)) = 0 := by rw [measure_toMeasurable]; exact hνg
  have h0' : stageMeas ν lab S (toMeasurable ν (G.goodᶜ)) = 0 := stageMeas_ac ν h0
  refine ⟨Kr, (toMeasurable ν (G.goodᶜ))ᶜ ∩ C₀, h1, hKm,
    (measurableSet_toMeasurable _ _).compl.inter hC₀.measurableSet,
    inter_subset_left.trans (compl_subset_comm.1 (subset_toMeasurable ν _)),
    ⟨C₀, hC₀, inter_subset_right⟩, h3.mono fun N hN => ?_⟩
  have hj : ∀ j, stageMeas ν lab S (PlaqueAtlasT.earlyPt P j ⁻¹' Kr ∩
      ((toMeasurable ν (G.goodᶜ))ᶜ ∩ C₀))ᶜ ≤
        (stageMeas ν lab S).map (PlaqueAtlasT.earlyPt P j) Krᶜ + ε / 2 := fun j => by
    rw [Measure.map_apply (PlaqueAtlasT.measurable_earlyPt P j) hKm.compl, preimage_compl,
      compl_inter, compl_inter, compl_compl]
    refine (measure_union_le _ _).trans (add_le_add le_rfl ((measure_union_le _ _).trans ?_))
    rw [h0', zero_add]
    exact hC₀l.le
  refine (Finset.sum_le_sum fun j _ => hj j).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, Nat.add_sub_cancel]
  refine (add_le_add hN le_rfl).trans (le_of_eq ?_)
  rw [← mul_add, ENNReal.add_halves]

/-- **a compact restriction in the sense of the relative clause over regular points lies in a
`RetReg` set** -/
theorem retReg_of_cptRet {P : PlaqueAtlas G Wf p} {Kr : Set ((ℕ × P.𝒜) × (Fin p → ℝ))}
    {L : Set G.Mt} (h : Sat10Rel.CptRet P Kr L) (hL : L ⊆ interior (fdom G)) :
    ∃ Kc, RetReg P Kc ∧ Kr ⊆ Kc := by
  obtain ⟨Kc, ⟨K₀, hK₀, rfl⟩, hsub⟩ := h.sub
  exact ⟨_, ⟨K₀, L, hK₀, h.cpt, hL, rfl⟩, fun ζ hζ => ⟨hsub hζ, mem_image_of_mem _ (h.mem ζ hζ)⟩⟩

/-- **the hits of a `RetReg` set form a compact restriction of the relative clause**, with marked
points in the compact set `L` of regular points -/
theorem cptRet_of_retReg {P : PlaqueAtlas G Wf p} {Kr : Set ((ℕ × P.𝒜) × (Fin p → ℝ))}
    (h : RetReg P Kr) (hKm : MeasurableSet Kr) : ∃ L : Set G.Mt, L ⊆ interior (fdom G) ∧
      Sat10Rel.CptRet P (Kr ∩ {ζ | P.cmp ζ.1.2 ∈ G.completeC ∧ P.plaqueEv (ζ.1.2, ζ.2) ∈ L}) L ∧
      ∀ (j : ℕ) ω, PlaqueAtlasT.earlyPt P j ω ∈ PlaqueAtlasT.hitReg P j →
        PlaqueAtlasT.earlyPt P j ω ∈ Kr → PlaqueAtlasT.earlyPt P j ω ∈
          Kr ∩ {ζ | P.cmp ζ.1.2 ∈ G.completeC ∧ P.plaqueEv (ζ.1.2, ζ.2) ∈ L} := by
  obtain ⟨K₀, L, hK₀, hL, hLf, rfl⟩ := h
  refine ⟨L, hLf, ⟨hKm.inter (MeasurableSet.inter (s₁ := {ζ : (ℕ × P.𝒜) × (Fin p → ℝ) |
      P.cmp ζ.1.2 ∈ G.completeC})
      (s₂ := {ζ : (ℕ × P.𝒜) × (Fin p → ℝ) | P.plaqueEv (ζ.1.2, ζ.2) ∈ L}) ?_ ?_), hL,
    ⟨_, ⟨K₀, hK₀, rfl⟩, fun ζ hζ => hζ.1.1⟩, fun ζ hζ => hζ.2.1, fun ζ hζ => hζ.2.2⟩,
    fun j ω hhit hω => ⟨hω, hhit.2, ?_⟩⟩
  · exact (P.hcmp.comp (measurable_snd.comp measurable_fst)) G.measurableSet_completeC
  · exact (P.measurable_plaqueEv.comp ((measurable_snd.comp measurable_fst).prodMk
      measurable_snd)) hL.measurableSet
  · have hgd : ω ∈ goodAt G j := (P.earlyPt_mem_iff j ω).1 hhit.2
    obtain ⟨q, hq, he⟩ := hω.2
    change P.plaqueEv (P.earlyPt j ω) ∈ L
    change G.pr q = G.pr (P.plaqueEv (P.earlyPt j ω)) at he
    rw [P.plaqueEv_earlyPt hgd, G.pr_sec _ ((G.smul_mem_support_iff _ _).2 hgd.1)] at he
    rw [P.plaqueEv_earlyPt hgd, ← he, show G.sec (G.pr q) = q from interior_subset (hLf hq)]
    exact hq

/-- **The compact restriction of the relative clause over regular points of the section**, with
good sources: **A compact restriction over good points**, with `L ⊆ interior (fdom G)` and the
averaged loss for all large `N` (tex 2926–2933, 3718–3723, 4056) -/
theorem exists_cptRet_reg_good (hg : 2 ≤ g) (hκ : ∀ i, 1 ≤ κ i) (𝔐 : SurfaceModel g κ A)
    [𝔐.CoverFacts] (x₀ : unitAreaLocus A)
    (hμ : IsAffineInvariantMeasure (abelianPeriodDim g m) A μ)
    (herg : ErgodicSMul SL(2, ℝ) (unitAreaLocus A) μ)
    (hsupp : μ.support = closure (MulAction.orbit SL(2, ℝ) x₀))
    (hdich : BackwardMoments.SupportDichotomy g κ A 𝔐 x₀)
    (huniq : BackwardMoments.AffineUnique g κ A x₀ μ)
    (ν : Measure (unitAreaLocus A)) [IsProbabilityMeasure ν]
    (hνM : ν (closure (MulAction.orbit SL(2, ℝ) x₀))ᶜ = 0)
    (hU : ∀ s : ℝ, ν.map (fun y => SL2.uSL s • y) = ν)
    (hheight : ∀ N ∈ 𝔐.excludedLoci x₀, ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ j : ℕ,
      ∫⁻ y, 𝔐.height hg hκ N y ∂(ν.map fun y => SL2.aSL (-(j : ℝ)) • y) ≤ C)
    (hνC : ∀ᵐ x ∂ν, ∀ q : G.Mt, G.pr q = x → G.comp q ∈ G.completeC)
    (hνg : ∀ᵐ x ∂ν, x ∈ G.good)
    (hsecR : Sat9Sec.SecReg G) (P : PlaqueAtlas G Wf p) (hPP : PlaqueProper P)
    (lab : unitAreaLocus A → Measure (unitAreaLocus A)) (S : Set (Measure (unitAreaLocus A)))
    [hF : Fact (ν (lab ⁻¹' S) ≠ 0)] {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ (Kr : Set ((ℕ × P.𝒜) × (Fin p → ℝ))) (L : Set G.Mt) (Gs : Set (unitAreaLocus A)),
      Sat10Rel.CptRet P Kr L ∧ L ⊆ interior (fdom G) ∧ MeasurableSet Gs ∧ Gs ⊆ G.good ∧
      (∃ C₀, IsCompact C₀ ∧ Gs ⊆ C₀) ∧ ∀ᶠ N : ℕ in atTop, ∑ j ∈ Finset.Icc 1 N,
        stageMeas ν lab S (PlaqueAtlasT.earlyPt P j ⁻¹' Kr ∩ Gs)ᶜ ≤ N * ε := by
  obtain ⟨Kr, Gs, h1, hKm, h2, h3, h4, h5⟩ := exists_retReg_good hg hκ 𝔐 x₀ hμ herg hsupp hdich
    huniq ν hνM hU hheight hνC hνg hsecR P hPP lab S hε
  obtain ⟨L, hLf, hc, hh⟩ := cptRet_of_retReg h1 hKm
  refine ⟨_, L, Gs, hc, hLf, h2, h3, h4, h5.mono fun N hN => le_trans
    (Finset.sum_le_sum fun j _ => measure_mono_ae ?_) hN⟩
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 (stageMeas_ac (lab := lab) (S := S) ν
    (PlaqueAtlasT.earlyPt_mem_ae P ν (hsupp ▸ hνM) hνC j))] with ω h6 h7 h8
  exact h7 ⟨hh j ω (not_not.1 h6) h8.1, h8.2⟩

end Stage

/-- **the retained sets for the atlas of atlas data** (`Sat10Inc.atl`: the atlases of the four
stages), with `PlaqueProper` proved from `PhiLocBdd` and `GeomData.sec_bdd` -/
theorem exists_retReg_atl (hg : 2 ≤ g) (hκ : ∀ i, 1 ≤ κ i) (𝔐 : SurfaceModel g κ A)
    [𝔐.CoverFacts] (x₀ : unitAreaLocus A) {μ : Measure (unitAreaLocus A)}
    (hμ : IsAffineInvariantMeasure (abelianPeriodDim g m) A μ)
    (herg : ErgodicSMul SL(2, ℝ) (unitAreaLocus A) μ)
    (hsupp : μ.support = closure (MulAction.orbit SL(2, ℝ) x₀))
    (hdich : BackwardMoments.SupportDichotomy g κ A 𝔐 x₀)
    (huniq : BackwardMoments.AffineUnique g κ A x₀ μ)
    (ν : Measure (unitAreaLocus A)) [IsProbabilityMeasure ν]
    (hνM : ν (closure (MulAction.orbit SL(2, ℝ) x₀))ᶜ = 0)
    (hU : ∀ s : ℝ, ν.map (fun y => SL2.uSL s • y) = ν)
    (hheight : ∀ N ∈ 𝔐.excludedLoci x₀, ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ j : ℕ,
      ∫⁻ y, 𝔐.height hg hκ N y ∂(ν.map fun y => SL2.aSL (-(j : ℝ)) • y) ≤ C)
    {I : StratumInputs 𝔐 μ} (GD : GeomData I) (hΦb : PhiLocBdd I.G) (hsecR : Sat9Sec.SecReg I.G)
    (hνC : ∀ᵐ x ∂ν, ∀ q : I.G.Mt, I.G.pr q = x → I.G.comp q ∈ I.G.completeC)
    {lab : unitAreaLocus A → Measure (unitAreaLocus A)}
    {Wst : Measure (unitAreaLocus A) → I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)} {p : ℕ}
    (D : AtlasData I.G lab Wst p) (Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ))
    (S : Set (Measure (unitAreaLocus A))) [Fact (ν (lab ⁻¹' S) ≠ 0)] {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ Kr : Set ((ℕ × (atl D Wf).𝒜) × (Fin p → ℝ)), RetReg (atl D Wf) Kr ∧ MeasurableSet Kr ∧
      ∀ᶠ N : ℕ in atTop, ∑ j ∈ Finset.Icc 1 N,
        (stageMeas ν lab S).map (PlaqueAtlasT.earlyPt (atl D Wf) j) Krᶜ ≤ N * ε :=
  exists_retReg_stage hg hκ 𝔐 x₀ hμ herg hsupp hdich huniq ν hνM hU hheight hνC hsecR (atl D Wf)
    (D.plaqueProper hΦb GD.sec_bdd Wf) lab S hε

end Sat12Com
end RationalBilliards
