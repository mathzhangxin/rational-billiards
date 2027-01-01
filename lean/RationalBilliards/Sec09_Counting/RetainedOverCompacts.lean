/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec09_Counting.FlatExperiments
import RationalBilliards.Sec09_Counting.DiscreteExperiment
import RationalBilliards.Sec09_Counting.EarlierLawsDisintegration

/-!
# Retained sets over a compact set of the base

"Take a compact subset …  Their simultaneous retention costs arbitrarily little" (tex 3359–3363):
the retained earlier points lie in a compact set of the **stratum**. The component is stored there
through a Borel code, so a compact set of data need not lie over a compact set of the stratum, and
the density constant of Lemma 9.2 cannot be named for every such set.

* `RetBase`: compact set of plaque data **and** earlier point in a compact set of the stratum;
  `RetBase.base`: the consequence that `Sat10IncFit` uses (`hcpt`);
* `ret_skel24`, `ret_relSkel21`, `ret_mixSkel21`: the retained sources of the three skeletons have
  their earlier point in `Kc` and lie in `Gs`.
-/

open MeasureTheory Set Filter Matrix
open scoped ENNReal Topology MatrixGroups

namespace RationalBilliards
namespace Sat10Inc

open Dynamics Moduli Thm18 StratumCharts StageChartsV2 DiscreteBuilder

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ} [hS : IsAbelianStratum g κ A]
  {μ : Measure (unitAreaLocus A)} {G : Cover (g := g) (κ := κ) μ}
  {Wf : G.Cmp → Submodule ℝ (Fin (G.V.dV - 1) → ℝ)} {p : ℕ}

/-- (D) **the admissible retained sets over a compact set of the base** (tex 2943–2955, 3359–3363)
-/
def RetBase (P : PlaqueAtlas G Wf p) (Kc : Set ((ℕ × P.𝒜) × (Fin p → ℝ))) : Prop :=
  ∃ (K₀ : Set (P.𝒜 × (Fin p → ℝ))) (C : Set (unitAreaLocus A)), IsCompact K₀ ∧ IsCompact C ∧
    Kc = PlaqueAtlasT.untime P ⁻¹' (K₀ ∩ {y | G.pr (P.plaqueEv y) ∈ C})

/-- **a retained hit has its earlier point in the compact set of the base**: the hypothesis `hcpt`
of `incLawJ_skel24`, `incPinnedJ_relSkel21` -/
theorem RetBase.base {P : PlaqueAtlas G Wf p} {Kc : Set ((ℕ × P.𝒜) × (Fin p → ℝ))}
    (h : RetBase P Kc) : ∃ C : Set (unitAreaLocus A), IsCompact C ∧ ∀ (j : ℕ) (ω : unitAreaLocus A),
      PlaqueAtlasT.earlyPt P j ω ∈ PlaqueAtlasT.hitReg P j → PlaqueAtlasT.earlyPt P j ω ∈ Kc →
        SL2.aSL (-(j : ℝ)) • ω ∈ C := by
  obtain ⟨K₀, C, -, hC, rfl⟩ := h
  refine ⟨C, hC, fun j ω hhit hω => ?_⟩
  have hg : ω ∈ goodAt G j := (P.earlyPt_mem_iff j ω).1 hhit.2
  have h1 : G.pr (P.plaqueEv (P.earlyPt j ω)) ∈ C := hω.2
  rwa [P.plaqueEv_earlyPt hg, G.pr_sec _ ((G.smul_mem_support_iff _ _).2 hg.1)] at h1

/-! ## The retained sources of the three skeletons -/

variable {𝔐 : SurfaceModel g κ A}

/-- where the retained density is positive the point is in the retained sets -/
lemma mem_of_uOf_pos {Z : Type} [MeasurableSpace Z] {ρ : Measure Z} [IsFiniteMeasure ρ]
    {W : ℕ → Z → ℝ} {Bst : ℝ} (D : ChartsR ρ W Bst) {K : Set (D.𝒜 × D.Xs)} {Gr : Set Z} {N j : ℕ}
    {ω : Z} (h : 0 < D.uOf K Gr N j ω) : D.ι j ω ∈ K ∧ ω ∈ Gr := by
  classical
  by_contra hω
  simp only [ChartsR.uOf, indicator] at h
  split_ifs at h with h1
  · exact hω ⟨h1.1.1.1, h1.1.2⟩
  · exact lt_irrefl _ h

section Disc

open GeomCharts GeomAtlas Dynamics Moduli StratumCharts StageChartsV2 StageCodingV3
open StageIncV3 StratumDisc StratumDisc2 StratumExp Thm18 Thm18.StratumInputs Meas77
  StageLossV4 StageForecastV3 StageTestsV4 StageGoodBlocks StageDiscV7 WitnessLimits
  DiscreteBuilder GridAtStage
open Thm18.CanonData DiscreteBuilder21 DiscreteBuilder22 DiscreteBuilder23 ChartRestStage
open DiscreteBuilder24 ExperimentCore DiscreteAssembly PatchCharts

variable {I : StratumInputs 𝔐 μ} {Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)} {p : ℕ}
  {lab : unitAreaLocus A → Measure (unitAreaLocus A)}
  {Wst : Measure (unitAreaLocus A) → I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)}
  {D : AtlasData I.G lab Wst p}
  {ν : Measure (unitAreaLocus A)} [IsFiniteMeasure ν] {hνM : ν (μ.support)ᶜ = 0}
  {hνC : ∀ᵐ x ∂ν, ∀ q : I.G.Mt, I.G.pr q = x → I.G.comp q ∈ I.G.completeC}
  {hL : LabelData ν lab}
  {S : Set (Measure (unitAreaLocus A))} {hS : MeasurableSet S} [Fact (ν (lab ⁻¹' S) ≠ 0)]

/-- the retained sources of `skel24` have their earlier point in `Kc` and lie in `Gs` -/
theorem ret_skel24
    {W : ℕ → unitAreaLocus A → ℝ} {Bst : ℝ} {Cd : CodeIn (atl D Wf)}
    {CI : ChartRestIn (atl D Wf) (stageMeas ν lab S) W Bst Cd}
    {sel : ℕ → ℕ → (ℕ × (atl D Wf).𝒜) × (Fin p → ℝ) → ℕ}
    {hsel : ∀ N j, Measurable (sel N j)}
    {hlblS : ∀ᵐ ω ∂ν, ∀ j, PlaqueAtlasT.earlyPt (atl D Wf) j ω ∈
        PlaqueAtlasT.hitReg (atl D Wf) j →
      Cd.lblR (PlaqueAtlasT.earlyPt (atl D Wf) j ω).1 = lab ω}
    {K : DiscreteConstants} {hd : K.d = I.G.V.dV} {E : Set (unitAreaLocus A)}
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
    {N j : ℕ} {ω : unitAreaLocus A}
    (hω : ω ∈ (skel24 I (atl D Wf) ν hνM hνC lab hL S hS CI sel hsel
        hlblS hd hE Cg hCg Tp hKc hGs hBad M).Ret N j) :
    PlaqueAtlasT.earlyPt (atl D Wf) j ω ∈ PlaqueAtlasT.hitReg (atl D Wf) j ∧
      PlaqueAtlasT.earlyPt (atl D Wf) j ω ∈ Kc ∧ ω ∈ Gs := by
  have h := mem_of_uOf_pos (N := N) _ hω.2
  exact ⟨hω.1, h.1, h.2⟩

end Disc

section Rel

open GeomCharts GeomAtlas Dynamics Moduli StratumCharts StageChartsV2 StageCodingV3
open StageIncV3 StratumDisc StratumDisc2 StratumExp Thm18 Thm18.StratumInputs Meas77
  StageLossV4 StageForecastV3 StageTestsV4 StageGoodBlocks StageDiscV7 WitnessLimits
  DiscreteBuilder GridAtStage
open Thm18.CanonData DiscreteBuilder21 DiscreteBuilder22 DiscreteBuilder23 ChartRestStage
open DiscreteBuilder24 ExperimentCore DiscreteAssembly PatchCharts

open MixRel21 StratumRel RelForecastTests StratumSkel StageRelV6 StageRelV7 StageMixedV6
  LabelMeas

variable {I : StratumInputs 𝔐 μ} {Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)} {p : ℕ}
  {lab : unitAreaLocus A → Measure (unitAreaLocus A)}
  {Wst : Measure (unitAreaLocus A) → I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)}
  {D : AtlasData I.G lab Wst p}
  {ν : Measure (unitAreaLocus A)} [IsFiniteMeasure ν] {hνM : ν (μ.support)ᶜ = 0}
  {hνC : ∀ᵐ x ∂ν, ∀ q : I.G.Mt, I.G.pr q = x → I.G.comp q ∈ I.G.completeC}
  {hL : LabelData ν lab}
  {S : Set (Measure (unitAreaLocus A))} {hS : MeasurableSet S} [Fact (ν (lab ⁻¹' S) ≠ 0)]

/-- the retained sources of `relSkel21` have their earlier point in `Kc` and lie in `Gs` -/
theorem ret_relSkel21
    {Bst : ℝ} {Rc : ChartRestV2 (atl D Wf) (stageMeas ν lab S) (W0 A) Bst}
    {𝒞 : Type} [Countable 𝒞] [MeasurableSpace 𝒞] [MeasurableSingletonClass 𝒞]
    {cell : ℕ → ℕ → ℤ → (ℕ × (atl D Wf).𝒜) × (Fin p → ℝ) → 𝒞}
    {hcell : ∀ N j m, Measurable (cell N j m)}
    {binOf : ℕ → ℕ → unitAreaLocus A → ℤ × 𝒞 → Rc.𝒲}
    {hbin : ∀ N j (ζ : unitAreaLocus A),
      ∀ ω ∈ {w | lab w = lab ζ} ∩ (stageCR (atl D Wf) ν hνM hνC lab S Rc).Hs j,
        binOf N j ζ (msgS (stageCR (atl D Wf) ν hνM hνC lab S Rc) cell N j ω) =
          (stageCR (atl D Wf) ν hνM hνC lab S Rc).ψ N j
            ((stageCR (atl D Wf) ν hνM hνC lab S Rc).mj N j ω)
            ((stageCR (atl D Wf) ν hνM hνC lab S Rc).ι j ω).1}
    {K : DiscreteConstants} {hd : K.d = I.G.V.dV} {E : Set (unitAreaLocus A)}
    {hE : MeasurableSet E} {O : RelTestObj (stageCR (atl D Wf) ν hνM hνC lab S Rc) K.d K.m} {h : ℕ}
    {hOK : ∀ j, MeasurableSet {w | O.OK h j w}}
    {Gb : ℕ → Set (unitAreaLocus A)} {hGbm : ∀ j, MeasurableSet (Gb j)} {jl : ℕ}
    {Kc : Set ((ℕ × (atl D Wf).𝒜) × (Fin p → ℝ))} {hKc : MeasurableSet Kc}
    {Gs : Set (unitAreaLocus A)} {hGs : MeasurableSet Gs}
    {Bad : Set ((ℕ × (atl D Wf).𝒜) × (Fin p → ℝ))} {hBad : MeasurableSet Bad}
    {M : PatchMsg (Pt := ℕ × (atl D Wf).𝒜) (W0 A) Bst (stageCR (atl D Wf) ν hνM hνC lab S Rc).Hs
      (msgS (stageCR (atl D Wf) ν hνM hνC lab S Rc) cell) lab p ((ℕ × (atl D Wf).𝒜) × (Fin p → ℝ))}
    {OKp : Fin M.Kp → ℕ → (ℤ × M.𝒜p) × (ℕ × (atl D Wf).𝒜) → Prop}
    {hOKp : ∀ i j, MeasurableSet {l | OKp i j l}}
    {N j : ℕ} {ω : unitAreaLocus A}
    (hω : ω ∈ (relSkel21 I (atl D Wf) ν hνM hνC lab hL S hS Rc cell hcell binOf hbin
        hd hE O h hOK hGbm jl hKc hGs hBad M OKp hOKp).Ret N j) :
    PlaqueAtlasT.earlyPt (atl D Wf) j ω ∈ PlaqueAtlasT.hitReg (atl D Wf) j ∧
      PlaqueAtlasT.earlyPt (atl D Wf) j ω ∈ Kc ∧ ω ∈ Gs := by
  have h := mem_of_uOf_pos (N := N) _ hω.2
  exact ⟨hω.1, h.1.1, h.2⟩

end Rel

section Mix

open StageChartsV2 StageForecastV3
open LabelMeas
open MixedForecast MixedCase StratumMixed MixedAssembly StageMixedV6
open Dynamics Moduli StratumCharts StageCodingV3 StageIncV3 StageLossV4
open StratumSkel StratumDisc StratumDisc2 ExperimentCore DiscreteAssembly StratumExp Thm18
  Thm18.StratumInputs Meas77 StageTestsV4 StageGoodBlocks StageDiscV7
open CDQ DiscreteBuilder
open DiscreteLoss PatchCharts DiscreteBuilder21 MixRel21
open GeomCharts GeomAtlas

variable {I : StratumInputs 𝔐 μ} {Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)} {p : ℕ}
  {lab : unitAreaLocus A → Measure (unitAreaLocus A)}
  {Wst : Measure (unitAreaLocus A) → I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)}
  {D : AtlasData I.G lab Wst p}
  {ν : Measure (unitAreaLocus A)} [IsFiniteMeasure ν] {hνM : ν (μ.support)ᶜ = 0}
  {hνC : ∀ᵐ x ∂ν, ∀ q : I.G.Mt, I.G.pr q = x → I.G.comp q ∈ I.G.completeC}
  {hL : LabelData ν lab}
  {S : Set (Measure (unitAreaLocus A))} {hS : MeasurableSet S} [Fact (ν (lab ⁻¹' S) ≠ 0)]

/-- the retained sources of `mixSkel21` have their earlier point in `Kc` and lie in `Gs` -/
theorem ret_mixSkel21
    {Bst : ℝ} {Rc : ChartRestV2 (atl D Wf) (stageMeas ν lab S) (StageMixedV6.W0 A) Bst}
    {𝒞 : Type} [Countable 𝒞] [MeasurableSpace 𝒞] [MeasurableSingletonClass 𝒞]
    {cell : ℕ → ℕ → ℤ → (ℕ × (atl D Wf).𝒜) × (Fin p → ℝ) → 𝒞}
    {hcell : ∀ N j m, Measurable (cell N j m)}
    {binOf : ℕ → ℕ → unitAreaLocus A → ℤ × 𝒞 → Rc.𝒲}
    {hbin : ∀ N j (ζ : unitAreaLocus A),
      ∀ ω ∈ {w | lab w = lab ζ} ∩ (stageCR (atl D Wf) ν hνM hνC lab S Rc).Hs j,
        binOf N j ζ (msgS (stageCR (atl D Wf) ν hνM hνC lab S Rc) cell N j ω) =
          (stageCR (atl D Wf) ν hνM hνC lab S Rc).ψ N j
            ((stageCR (atl D Wf) ν hνM hνC lab S Rc).mj N j ω)
            ((stageCR (atl D Wf) ν hνM hνC lab S Rc).ι j ω).1}
    {K : MixedConstants} {hd : K.dc.d = I.G.V.dV} {Es : Set (unitAreaLocus A)}
    {hE : MeasurableSet Es} {d₀ : ℕ} {O : MixTestObj (stageCR (atl D Wf) ν hνM hνC lab S Rc) d₀}
    {Tp : MixPar} {hOK : ∀ j, MeasurableSet {w | O.OK Tp j w}}
    {Gb : ℕ → Set (unitAreaLocus A)} {hGbm : ∀ j, MeasurableSet (Gb j)} {jl : ℕ}
    {Kc : Set ((ℕ × (atl D Wf).𝒜) × (Fin p → ℝ))} {hKc : MeasurableSet Kc}
    {Gs : Set (unitAreaLocus A)} {hGs : MeasurableSet Gs}
    {Bad : Set ((ℕ × (atl D Wf).𝒜) × (Fin p → ℝ))} {hBad : MeasurableSet Bad}
    {pm : ℕ} {M : PatchMsg (Pt := ℕ × (atl D Wf).𝒜) (StageMixedV6.W0 A) Bst
      (stageCR (atl D Wf) ν hνM hνC lab S Rc).Hs
      (msgS (stageCR (atl D Wf) ν hνM hνC lab S Rc) cell) lab pm
      ((ℕ × (atl D Wf).𝒜) × (Fin p → ℝ))}
    {OKp : Fin M.Kp → ℕ → (ℤ × M.𝒜p) × (ℕ × (atl D Wf).𝒜) → Prop}
    {hOKp : ∀ i j, MeasurableSet {l | OKp i j l}}
    {N j : ℕ} {ω : unitAreaLocus A}
    (hω : ω ∈ (mixSkel21 I (atl D Wf) ν hνM hνC lab hL S hS Rc cell hcell binOf hbin
        hd hE O Tp hOK hGbm jl hKc hGs hBad M OKp hOKp).Ret N j) :
    PlaqueAtlasT.earlyPt (atl D Wf) j ω ∈ PlaqueAtlasT.hitReg (atl D Wf) j ∧
      PlaqueAtlasT.earlyPt (atl D Wf) j ω ∈ Kc ∧ ω ∈ Gs := by
  have h := mem_of_uOf_pos (N := N) _ hω.2
  exact ⟨hω.1, h.1.1, h.2⟩

end Mix

end Sat10Inc
end RationalBilliards
