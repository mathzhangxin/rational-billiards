/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec09_Counting.IncidenceFromDensity
import RationalBilliards.Sec09_Counting.RetainedOverCompacts
import RationalBilliards.Sec09_Counting.IncidenceTerminalBound
import RationalBilliards.Sec08_Matching.ChartsForChoices

/-!
# Lemma 9.2 for the discrete stage

`Sat11Com.exists_incLawJ`: the incidence estimates of Lemma 9.2 (tex 3624–3674), for retained sets
over a compact set of the base, at every `N` and block length, with Lemma 7.4 at the earlier laws
(tex 2280–2305, 2936–2955) and in the order of choices of tex 4053–4070.
-/

open MeasureTheory Set Filter Matrix Metric
open scoped ENNReal Topology MatrixGroups

namespace RationalBilliards
namespace Sat11Com

open Sat10Inc
open GeomCharts GeomAtlas Dynamics Moduli StratumCharts StageChartsV2 StageCodingV3
open StageIncV3 StratumDisc StratumDisc2 StratumExp Thm18 Thm18.StratumInputs Meas77
  StageLossV4 StageForecastV3 StageTestsV4 StageGoodBlocks StageDiscV7 WitnessLimits
  DiscreteBuilder GridAtStage
open Thm18.CanonData DiscreteBuilder21 DiscreteBuilder22 DiscreteBuilder23 ChartRestStage
open DiscreteBuilder24 ExperimentCore DiscreteAssembly PatchCharts

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)} {𝔐 : SurfaceModel g κ A}

section Term

variable {G : Cover (g := g) (κ := κ) μ} {Wf : G.Cmp → Submodule ℝ (Fin (G.V.dV - 1) → ℝ)} {p : ℕ}

/-- **the timed plaque data whose source lies in `C₀`** (tex 3660, 3677): the source is a function
of the timed datum -/
def termSet (P : PlaqueAtlas G Wf p) (C₀ : Set (unitAreaLocus A)) :
    Set ((ℕ × P.𝒜) × (Fin p → ℝ)) :=
  {y | PlaqueAtlasT.toZero P y.1.1 y ∈ C₀}

lemma measurableSet_termSet (P : PlaqueAtlas G Wf p) {C₀ : Set (unitAreaLocus A)}
    (h : MeasurableSet C₀) : MeasurableSet (termSet P C₀) := by
  have e : termSet P C₀ = ⋃ j : ℕ, {y | y.1.1 = j} ∩ PlaqueAtlasT.toZero P j ⁻¹' C₀ := by
    ext y
    simp only [termSet, mem_ofPred_eq, mem_iUnion, mem_inter_iff, mem_preimage]
    exact ⟨fun h => ⟨_, rfl, h⟩, fun ⟨j, h1, h2⟩ => h1 ▸ h2⟩
  rw [e]
  exact MeasurableSet.iUnion fun j => ((measurable_fst.comp measurable_fst)
    (measurableSet_singleton j)).inter (PlaqueAtlasT.measurable_toZero P j h)

lemma mem_of_termSet {P : PlaqueAtlas G Wf p} {C₀ : Set (unitAreaLocus A)} {j : ℕ}
    {ω : unitAreaLocus A} (hh : PlaqueAtlasT.earlyPt P j ω ∈ PlaqueAtlasT.hitReg P j)
    (h : PlaqueAtlasT.earlyPt P j ω ∈ termSet P C₀) : ω ∈ C₀ := by
  have h3 : PlaqueAtlasT.toZero P j (PlaqueAtlasT.earlyPt P j ω) ∈ C₀ := h
  rwa [PlaqueAtlasT.toZero_earlyPt P j ω hh] at h3

/-- the loss of the terminal cut is the same at every visit (tex 3677–3679) -/
lemma loss_termSet_le (P : PlaqueAtlas G Wf p) (ρ : Measure (unitAreaLocus A))
    (hM : ρ (μ.support)ᶜ = 0)
    (hC : ∀ᵐ x ∂ρ, ∀ q : G.Mt, G.pr q = x → G.comp q ∈ G.completeC) (C₀ : Set (unitAreaLocus A))
    (j : ℕ) : ρ (PlaqueAtlasT.earlyPt P j ⁻¹' (termSet P C₀)ᶜ) ≤ ρ C₀ᶜ := by
  have h0 := PlaqueAtlasT.earlyPt_mem_ae P ρ hM hC j
  refine measure_mono_ae ?_
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0] with ω h1 h2 h3
  have h4 : PlaqueAtlasT.earlyPt P j ω ∈ PlaqueAtlasT.hitReg P j := not_not.1 h1
  refine h2 ?_
  show PlaqueAtlasT.toZero P j (PlaqueAtlasT.earlyPt P j ω) ∈ C₀
  rw [PlaqueAtlasT.toZero_earlyPt P j ω h4]
  exact h3

/-- the retained set of the record of a cut choice lies over `C₀` -/
lemma Rg_subset_of_isRec {P : PlaqueAtlas G Wf p} {ρ : Measure (unitAreaLocus A)}
    [IsFiniteMeasure ρ] {W : ℕ → unitAreaLocus A → ℝ} {Ch : Sat7DiscChart.ChartChoice P ρ}
    {C₀ : Set (unitAreaLocus A)} (hRm : Ch.Rm ⊆ termSet P C₀) {qn : ℕ → unitAreaLocus A → ℝ}
    {Cq : ℝ} {η : ℝ≥0∞} {CI : ChartRestIn P ρ W Ch.Bst Ch.C} (h : Ch.IsRec qn Cq η CI) :
    CI.Rg ⊆ termSet P C₀ := by
  obtain ⟨K₀, -, -, -, -, -, -, h⟩ := h
  rw [h]
  exact fun y hy => hRm hy.1.2

end Term

/-- the retained points of the density `u` lie in the retained set of the charts -/
lemma mem_Rt_of_uOf_pos {Z : Type} [MeasurableSpace Z] {ρ : Measure Z} [IsFiniteMeasure ρ]
    {W : ℕ → Z → ℝ} {Bst : ℝ} (D : ChartsR ρ W Bst) {K : Set (D.𝒜 × D.Xs)} {Gr : Set Z} {N j : ℕ}
    {ω : Z} (h : 0 < D.uOf K Gr N j ω) : D.ι j ω ∈ D.Rt := by
  classical
  by_contra hω
  simp only [ChartsR.uOf, indicator] at h
  split_ifs at h with h1
  · exact hω h1.1.1.2
  · exact lt_irrefl _ h

section Disc

variable {I : StratumInputs 𝔐 μ} {Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)} {p : ℕ}
  {lab : unitAreaLocus A → Measure (unitAreaLocus A)}
  {Wst : Measure (unitAreaLocus A) → I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)}
  {ν : Measure (unitAreaLocus A)} [IsFiniteMeasure ν]
  {S : Set (Measure (unitAreaLocus A))} [Fact (ν (lab ⁻¹' S) ≠ 0)]

/-- **The incidence inputs of the discrete builder, at every `N`, growth level and retention**
(field `hgridG` of `StageRestGB24F`, conjunct `IncLawJ`; Lemma 9.2, tex 3624–3674).  Order: the
atlas, `Kr`, `C₀`, then `κ`, then `K` with `κ C₁ ≤ K.C_inc`, then everything else.  Hypotheses:
`hι` (G) bounded section coordinates; `hfacts` Lemma 7.4 at the labels of every visit
(`ae_labFacts_gWpos`, `ae_labFacts_gWneg`); `hKr` (C) `RetBase`; `hKc, hRg` hold by construction in
the builder (`Kc = Kr ∩ Kg`, `Rg_subset_of_isRec`) -/
theorem exists_incLawJ (I7 : Sec7Inputs I.G) (GD : GeomData I) (hι : SecIotaBdd I.G)
    (D : AtlasData I.G lab Wst p)
    (hfacts : ∀ᵐ ζ ∂ν, lab ζ ∈ S → ∀ j : ℕ, LabFacts I lab Wst p (bwd j (lab ζ)))
    {Kr : Set ((ℕ × (atl D Wf).𝒜) × (Fin p → ℝ))} (hKr : RetBase (atl D Wf) Kr)
    {C₀ : Set (unitAreaLocus A)} (hC₀ : IsCompact C₀) (hCg₀ : C₀ ⊆ I.G.good) :
    ∃ κi : ℝ → ℝ, ∀ {K : DiscreteConstants} {C₁ : ℝ}, κi C₁ ≤ K.Cinc →
      ∀ {hνM : ν (μ.support)ᶜ = 0}
        {hνC : ∀ᵐ x ∂ν, ∀ q : I.G.Mt, I.G.pr q = x → I.G.comp q ∈ I.G.completeC}
        {hL : LabelData ν lab} {hS : MeasurableSet S}
        {W : ℕ → unitAreaLocus A → ℝ} {Bst : ℝ} {Cd : CodeIn (atl D Wf)}
        {CI : ChartRestIn (atl D Wf) (stageMeas ν lab S) W Bst Cd}
        {sel : ℕ → ℕ → (ℕ × (atl D Wf).𝒜) × (Fin p → ℝ) → ℕ}
        {hsel : ∀ N j, Measurable (sel N j)}
        {hlblS : ∀ᵐ ω ∂ν, ∀ j, PlaqueAtlasT.earlyPt (atl D Wf) j ω ∈
            PlaqueAtlasT.hitReg (atl D Wf) j →
          Cd.lblR (PlaqueAtlasT.earlyPt (atl D Wf) j ω).1 = lab ω}
        {hd : K.d = I.G.V.dV} {E : Set (unitAreaLocus A)}
        {hE : MeasurableSet E} {gq : ℕ}
        {Cg : ℕ × (atl D Wf).𝒜 → Matrix (Fin I.G.V.dV) (Fin gq) ℝ}
        {hCg : Measurable Cg} {Tp : TestPar}
        {Kc : Set ((ℕ × (atl D Wf).𝒜) × (Fin p → ℝ))}
        {hKc : MeasurableSet Kc} {Gs : Set (unitAreaLocus A)} {hGs : MeasurableSet Gs}
        {Bad : Set ((ℕ × (atl D Wf).𝒜) × (Fin p → ℝ))}
        {hBad : MeasurableSet Bad}
        {M : PatchMsg (Pt := ℕ × (atl D Wf).𝒜) W Bst
          (fun j => (stageCR (atl D Wf) ν hνM hνC lab S CI.toV2).Hs j ∩
            lblG0 ν (atl D Wf) Cd lab)
          (msgS (stageCR (atl D Wf) ν hνM hνC lab S CI.toV2) (cellX Cd sel)) lab p
          ((ℕ × (atl D Wf).𝒜) × (Fin p → ℝ))}
        {γ ε : ℝ}, ε ≤ γ → Kc ⊆ Kr → CI.Rg ⊆ termSet (atl D Wf) C₀ → ∀ N : ℕ,
        Nonempty (Sat7DiscInc.IncLawJ (skel24 I (atl D Wf) ν hνM hνC lab hL S hS CI
          sel hsel hlblS hd hE Cg hCg Tp hKc hGs hBad M) N γ
          (PlaqueAtlasT.earlyPt (atl D Wf)) (Fstr I.G (atl D Wf)) ε C₁) := by
  obtain ⟨C, hC, hCb⟩ := hKr.base
  obtain ⟨c₀, hc₀t, hc₀⟩ := exists_outerConst I7 GD hι D Wf hC
  obtain ⟨R, hR0, hR⟩ := exists_termBound GD hC₀
  refine ⟨fun C₁ => (c₀ * ((p + 1 : ℕ) : ℝ≥0∞) * volume (closedBall (0 : Ep p) R) *
    ENNReal.ofReal C₁).toReal, fun {K C₁} hK => ?_⟩
  intro hνM hνC hL hS W Bst Cd CI sel hsel hlblS hd E hE gq Cg hCg Tp Kc hKc Gs hGs Bad hBad M γ ε
    hεγ hKcr hRg N
  have hfin : c₀ * ((p + 1 : ℕ) : ℝ≥0∞) * volume (closedBall (0 : Ep p) R) * ENNReal.ofReal C₁ ≠
      ∞ := ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top hc₀t
        (ENNReal.natCast_ne_top _)) measure_closedBall_lt_top.ne) ENNReal.ofReal_ne_top
  refine incLawJ_skel24 hc₀ hfacts hεγ (fun j ω hω => ?_) R (hterm_skel24 hR fun j ω hω => ?_)
    ((ENNReal.le_ofReal_iff_toReal_le hfin (ENNReal.toReal_nonneg.trans hK)).2 hK)
  · have h := ret_skel24 hω
    exact hCb j ω h.1 (hKcr h.2.1)
  · have h1 := (ret_skel24 hω).1
    have h0 := mem_Rt_of_uOf_pos (N := N) _ hω.2
    have h2 : PlaqueAtlasT.earlyPt (atl D Wf) j ω ∈ CI.Rg := h0.2
    have h3 : ω ∈ C₀ := mem_of_termSet h1 (hRg h2)
    exact ⟨hCg₀ h3, h3⟩

end Disc

end Sat11Com
end RationalBilliards
