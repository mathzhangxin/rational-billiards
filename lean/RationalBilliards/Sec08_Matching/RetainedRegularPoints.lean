/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec09_Counting.RetainedOverCompacts
import RationalBilliards.MarkedCover.SectionRegularity

/-!
# Retained sets over regular points of the marked section

`RetReg`: retained sets whose earlier points lie over a compact set of points where the Borel
section of the marked cover is continuous (Convention 8.1, tex 2926–2933; "the entire closed cube
has a fixed margin inside the chart", tex 2943–2955). Such sets exist with arbitrarily small loss
(`exists_retReg`).
-/

open MeasureTheory Set Filter Topology Matrix
open scoped ENNReal NNReal MatrixGroups

namespace RationalBilliards
namespace Sat11Com

open Dynamics Moduli Thm18 StageCodingV3 StratumCharts StageChartsV2 Sat10Inc GeomAtlas
  DiscreteBuilder

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)} {𝔐 : SurfaceModel g κ A}

section Ret

variable {G : Cover (g := g) (κ := κ) μ} {Wf : G.Cmp → Submodule ℝ (Fin (G.V.dV - 1) → ℝ)} {p : ℕ}

/-- (D) **the admissible retained sets over a compact set of regular points of the section** -/
def RetReg (P : PlaqueAtlas G Wf p) (Kc : Set ((ℕ × P.𝒜) × (Fin p → ℝ))) : Prop :=
  ∃ (K₀ : Set (P.𝒜 × (Fin p → ℝ))) (L : Set G.Mt), IsCompact K₀ ∧ IsCompact L ∧
    L ⊆ interior (fdom G) ∧
      Kc = PlaqueAtlasT.untime P ⁻¹' (K₀ ∩ {y | G.pr (P.plaqueEv y) ∈ G.pr '' L})

/-- they are admissible in the sense of `Sat10Inc.RetBase` -/
theorem RetReg.retBase {P : PlaqueAtlas G Wf p} {Kc : Set ((ℕ × P.𝒜) × (Fin p → ℝ))}
    (h : RetReg P Kc) : RetBase P Kc := by
  obtain ⟨K₀, L, hK₀, hL, -, rfl⟩ := h
  exact ⟨K₀, G.pr '' L, hK₀, hL.image G.pr_cont, rfl⟩

/-- the marked lifts of the points of `pr '' L` are the points of `L` -/
lemma sec_image_pr {L : Set G.Mt} (hL : L ⊆ fdom G) : G.sec '' (G.pr '' L) = L := by
  ext q
  constructor
  · rintro ⟨_, ⟨q', hq', rfl⟩, rfl⟩
    rw [show G.sec (G.pr q') = q' from hL hq']; exact hq'
  · exact fun hq => ⟨_, ⟨q, hq, rfl⟩, hL hq⟩

/-- **a retained hit has its earlier point over the compact set of regular points** -/
theorem RetReg.base {P : PlaqueAtlas G Wf p} {Kc : Set ((ℕ × P.𝒜) × (Fin p → ℝ))}
    (h : RetReg P Kc) : ∃ C₀ : Set (unitAreaLocus A), IsCompact C₀ ∧ IsCompact (G.sec '' C₀) ∧
      G.sec '' C₀ ⊆ interior (fdom G) ∧ ∀ (j : ℕ) (ω : unitAreaLocus A),
        PlaqueAtlasT.earlyPt P j ω ∈ PlaqueAtlasT.hitReg P j → PlaqueAtlasT.earlyPt P j ω ∈ Kc →
          SL2.aSL (-(j : ℝ)) • ω ∈ C₀ := by
  obtain ⟨K₀, L, -, hL, hLf, rfl⟩ := h
  have e := sec_image_pr (hLf.trans interior_subset)
  refine ⟨G.pr '' L, hL.image G.pr_cont, by rw [e]; exact hL, by rw [e]; exact hLf,
    fun j ω hhit hω => ?_⟩
  have hg : ω ∈ goodAt G j := (P.earlyPt_mem_iff j ω).1 hhit.2
  have h1 : G.pr (P.plaqueEv (P.earlyPt j ω)) ∈ G.pr '' L := hω.2
  rwa [P.plaqueEv_earlyPt hg, G.pr_sec _ ((G.smul_mem_support_iff _ _).2 hg.1)] at h1

/-- **the retention over regular points** (tex 2926–2933, 2943–2955): for every share `ε` there is
an admissible set over regular points of averaged loss at most `ε` for all large `N`. Hypotheses:
`U, hUc` (C: `SecReg`), `F` (the height function with bounded moments), `hνM, hνC` (the label
facts), `hnear` (E: `Sat10Inc.hnear_of_avg`) -/
theorem exists_retReg (P : PlaqueAtlas G Wf p) (hPP : PlaqueProper P)
    (ν : Measure (unitAreaLocus A)) (hνM : ν (μ.support)ᶜ = 0)
    (hνC : ∀ᵐ x ∂ν, ∀ q : G.Mt, G.pr q = x → G.comp q ∈ G.completeC)
    {U : Set (unitAreaLocus A)} (hU : IsOpen U) (hUc : ContinuousOn G.sec (U ∩ μ.support))
    (F : unitAreaLocus A → ℝ≥0∞) (hFm : Measurable F)
    (hFc : ∀ ℓ : ℝ≥0∞, ℓ ≠ ⊤ → IsCompact {x | F x ≤ ℓ})
    (hmom : ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ j : ℕ, ∫⁻ y, F y ∂(ν.map fun y => SL2.aSL (-(j : ℝ)) • y) ≤ C)
    (hnear : ∀ ε : ℝ≥0∞, ε ≠ 0 → ∃ V : Set (unitAreaLocus A), IsOpen V ∧ Uᶜ ⊆ V ∧
      ∀ᶠ N : ℕ in atTop, ∑ j ∈ Finset.Icc 1 N, ν {ω | SL2.aSL (-(j : ℝ)) • ω ∈ V} ≤ N * ε)
    {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ Kc, RetReg P Kc ∧ MeasurableSet Kc ∧ ∀ᶠ N : ℕ in atTop,
      ∑ j ∈ Finset.Icc 1 N, ν.map (PlaqueAtlasT.earlyPt P j) Kcᶜ ≤ N * ε := by
  classical
  have hε2 : ε / 2 ≠ 0 := by simp [hε]
  obtain ⟨C, hC, hCj⟩ := hmom
  obtain ⟨n, hn⟩ := ENNReal.exists_nat_mul_gt hε2 hC
  have hn0 : (n : ℝ≥0∞) ≠ 0 := by
    rintro h0
    rw [h0, zero_mul] at hn
    exact absurd hn (not_lt.2 bot_le)
  have hB := hFc _ (ENNReal.natCast_ne_top n)
  obtain ⟨V, hVo, hUV, hV⟩ := hnear _ hε2
  -- the compact set of regular points
  set C₁ := {x | F x ≤ (n : ℝ≥0∞)} ∩ (Vᶜ ∩ μ.support) with hC₁d
  have hC₁ : IsCompact C₁ :=
    hB.inter_right (hVo.isClosed_compl.inter Measure.isClosed_support)
  have hCU : C₁ ⊆ U ∩ μ.support := fun x hx => ⟨by_contra fun h => hx.2.1 (hUV h), hx.2.2⟩
  have hL : IsCompact (G.sec '' C₁) := hC₁.image_of_continuousOn (hUc.mono hCU)
  have hLf : G.sec '' C₁ ⊆ interior (fdom G) := by
    rintro _ ⟨x, hx, rfl⟩
    exact mem_interior_iff_mem_nhds.2 (Sat9Sec.fdom_mem_nhds hU hUc (hCU hx).1 (hCU hx).2)
  obtain ⟨K', hK', hK'mem⟩ := hPP _ hB
  have hm : MeasurableSet (K' ∩ {y | G.pr (P.plaqueEv y) ∈ G.pr '' (G.sec '' C₁)}) :=
    hK'.measurableSet.inter ((G.pr_cont.measurable.comp P.measurable_plaqueEv)
      (hL.image G.pr_cont).measurableSet)
  have hKm := PlaqueAtlasT.measurable_untime P hm
  refine ⟨_, ⟨K', G.sec '' C₁, hK', hL, hLf, rfl⟩, hKm, ?_⟩
  filter_upwards [hV] with N hN
  have h2 : ∀ j : ℕ, ν.map (PlaqueAtlasT.earlyPt P j) (PlaqueAtlasT.untime P ⁻¹'
      (K' ∩ {y | G.pr (P.plaqueEv y) ∈ G.pr '' (G.sec '' C₁)}))ᶜ ≤
        ε / 2 + ν {ω | SL2.aSL (-(j : ℝ)) • ω ∈ V} := by
    intro j
    rw [Measure.map_apply (PlaqueAtlasT.measurable_earlyPt P j) hKm.compl]
    have h3 : ν ((fun y => SL2.aSL (-(j : ℝ)) • y) ⁻¹' {y | (n : ℝ≥0∞) ≤ F y}) ≤ ε / 2 :=
      calc _ = (ν.map fun y => SL2.aSL (-(j : ℝ)) • y) {y | (n : ℝ≥0∞) ≤ F y} :=
            (Measure.map_apply (measurable_aSL j) (measurableSet_le measurable_const hFm)).symm
        _ ≤ (∫⁻ y, F y ∂(ν.map fun y => SL2.aSL (-(j : ℝ)) • y)) / n :=
            meas_ge_le_lintegral_div hFm.aemeasurable hn0 (ENNReal.natCast_ne_top n)
        _ ≤ C / n := by gcongr; exact hCj j
        _ ≤ ε / 2 := ENNReal.div_le_of_le_mul (by rw [mul_comm]; exact hn.le)
    refine le_trans ?_ (add_le_add h3 le_rfl)
    refine le_trans (measure_mono_ae ?_) (measure_union_le _ _)
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 (PlaqueAtlasT.earlyPt_mem_ae P ν hνM hνC j)]
      with ω h4 h5
    have hh : PlaqueAtlasT.earlyPt P j ω ∈ PlaqueAtlasT.hitReg P j := not_not.1 h4
    have hg : ω ∈ goodAt G j := (P.earlyPt_mem_iff j ω).1 hh.2
    have hs := (G.smul_mem_support_iff (SL2.aSL (-(j : ℝ))) ω).2 hg.1
    by_contra h6
    have h7 : ¬ (n : ℝ≥0∞) ≤ F (SL2.aSL (-(j : ℝ)) • ω) := fun h => h6 (Or.inl h)
    have h8 : SL2.aSL (-(j : ℝ)) • ω ∉ V := fun h => h6 (Or.inr h)
    have h9 : F (SL2.aSL (-(j : ℝ)) • ω) ≤ n := (not_le.1 h7).le
    apply h5
    show P.earlyPt j ω ∈ K' ∩ {y | G.pr (P.plaqueEv y) ∈ G.pr '' (G.sec '' C₁)}
    refine ⟨?_, ?_⟩
    · simp only [PlaqueAtlas.earlyPt, hg, ↓reduceIte]
      exact hK'mem _ h9 hs hg.2
    · show G.pr (P.plaqueEv (P.earlyPt j ω)) ∈ G.pr '' (G.sec '' C₁)
      rw [P.plaqueEv_earlyPt hg]
      exact ⟨_, ⟨_, ⟨h9, h8, hs⟩, rfl⟩, rfl⟩
  calc _ ≤ ∑ j ∈ Finset.Icc 1 N, (ε / 2 + ν {ω | SL2.aSL (-(j : ℝ)) • ω ∈ V}) :=
        Finset.sum_le_sum fun j _ => h2 j
    _ = N * (ε / 2) + ∑ j ∈ Finset.Icc 1 N, ν {ω | SL2.aSL (-(j : ℝ)) • ω ∈ V} := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]; simp
    _ ≤ N * (ε / 2) + N * (ε / 2) := by gcongr
    _ = N * ε := by rw [← mul_add, ENNReal.add_halves]

end Ret

end Sat11Com
end RationalBilliards
