/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec09_Counting.FlatExperiments
import RationalBilliards.Sec09_Counting.EarlierLawsDisintegration
import RationalBilliards.Sec09_Counting.IncidenceOfPlaqueData

/-!
# Lemma 9.2 for the discrete and the relative stage, from a density constant

`Sat10Inc.OuterConst`: one constant bounds the density of the earlier points in the plaques over a
compact set of the base, for every law, stage set, scale and visit. From it the incidence estimates
of Lemma 9.2 at the retained hits of the discrete skeleton (`incLawJ_skel24`) and of the relative
skeleton (`incPinnedJ_relSkel21`). Paper: tex 2890–2896, 4062–4063, 3659.
-/

open MeasureTheory Set Filter Matrix Metric
open scoped ENNReal Topology MatrixGroups

namespace RationalBilliards
namespace Sat10Inc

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

section Const

variable {I : StratumInputs 𝔐 μ} {lab : unitAreaLocus A → Measure (unitAreaLocus A)}
  {Wst : Measure (unitAreaLocus A) → I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)} {p : ℕ}

/-- **`c₀` is a density constant of the plaque data over `C`**: for every law `ν`, stage set `S`,
family `F ≤ lab` of conditional laws and family of retained sets over `C`, the plaque data of the
visit `j` given the label have density at most `c₀` with respect to `L_j ⊗ dz`, `L_j` of mass at
most one -/
def OuterConst (D : AtlasData I.G lab Wst p)
    (Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)) (C : Set (unitAreaLocus A))
    (c₀ : ℝ≥0∞) : Prop :=
  ∀ (ν : Measure (unitAreaLocus A)) (S : Set (Measure (unitAreaLocus A))), MeasurableSet S →
    (∀ᵐ ζ ∂ν, lab ζ ∈ S → ∀ j : ℕ, LabFacts I lab Wst p (bwd j (lab ζ))) →
    ∀ F : unitAreaLocus A → Measure (unitAreaLocus A), (∀ ζ, F ζ ≤ lab ζ) →
    ∀ Rt : ℕ → Set (unitAreaLocus A), (∀ j, MeasurableSet (Rt j)) →
      (∀ j, ∀ ω ∈ Rt j, PlaqueAtlasT.earlyPt (atl D Wf) j ω ∈
        PlaqueAtlasT.hitReg (atl D Wf) j) →
      (∀ j, ∀ ω ∈ Rt j, SL2.aSL (-(j : ℝ)) • ω ∈ C) →
    ∃ L : ℕ → unitAreaLocus A → Measure (ℕ × (atl D Wf).𝒜),
      (∀ j ζ, L j ζ univ ≤ 1) ∧ ∀ j, ∀ᵐ ζ ∂(stageMeas ν lab S),
        ((F ζ).restrict (Rt j)).map
            (PlaqueAtlasT.earlyPt (atl D Wf) j) ≤
          c₀ • (L j ζ).prod volume

/-- **A density constant exists for every compact set of the base** (tex 2890–2896, 4062–4063:
"Only the charts, frame bounds and coarse partition enter the per-step constant") -/
theorem exists_outerConst (I7 : Sec7Inputs I.G) (GD : GeomData I) (hι : SecIotaBdd I.G)
    (D : AtlasData I.G lab Wst p) (Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ))
    {C : Set (unitAreaLocus A)} (hC : IsCompact C) :
    ∃ c₀ : ℝ≥0∞, c₀ ≠ ∞ ∧ OuterConst D Wf C c₀ := by
  obtain ⟨B, N, c, hB, hc0, hct, hN, hbig⟩ := exists_const I7 GD hι D Wf hC
  refine ⟨(N + 1 : ℕ) / c, (ENNReal.div_lt_top (ENNReal.natCast_ne_top _) hc0).ne,
    fun ν S hSm hfacts F hF Rt hRt hhit hcpt => ?_⟩
  exact exists_outerLaw I7 D Wf D.hlab hSm hfacts hF hB hN hc0 hct hRt hhit
    fun j ω hω => hbig j ω (hhit j ω hω) (hcpt j ω hω)

end Const

section Disc

variable {I : StratumInputs 𝔐 μ} {Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)} {p : ℕ}
  {lab : unitAreaLocus A → Measure (unitAreaLocus A)}
  {Wst : Measure (unitAreaLocus A) → I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)}
  {D : AtlasData I.G lab Wst p}
  {ν : Measure (unitAreaLocus A)} [IsFiniteMeasure ν] {hνM : ν (μ.support)ᶜ = 0}
  {hνC : ∀ᵐ x ∂ν, ∀ q : I.G.Mt, I.G.pr q = x → I.G.comp q ∈ I.G.completeC}
  {hL : LabelData ν lab}
  {S : Set (Measure (unitAreaLocus A))} {hS : MeasurableSet S} [Fact (ν (lab ⁻¹' S) ≠ 0)]

/-- the cut-down labels of a skeleton are at most the labels -/
lemma labCG_le {Z : Type} [MeasurableSpace Z] (lab : Z → Measure Z) (G₀ : Set Z) (z : Z) :
    labCG lab G₀ z ≤ lab z := by
  classical
  unfold labCG
  split_ifs
  · exact labC_le lab z
  · exact Measure.zero_le _

/-- **The incidence inputs `IncLawJ` of the discrete builder** (field `hgridG`), from a density
constant -/
theorem incLawJ_skel24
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
    {C : Set (unitAreaLocus A)} {c₀ : ℝ≥0∞} (hc₀ : OuterConst D Wf C c₀)
    (hfacts : ∀ᵐ ζ ∂ν, lab ζ ∈ S → ∀ j : ℕ, LabFacts I lab Wst p (bwd j (lab ζ)))
    {N : ℕ} {γ ε C₁ : ℝ} (hεγ : ε ≤ γ)
    (hcpt : ∀ j (ω : unitAreaLocus A),
      ω ∈ (skel24 I (atl D Wf) ν hνM hνC lab hL S hS CI sel hsel
        hlblS hd hE Cg hCg Tp hKc hGs hBad M).Ret N j → SL2.aSL (-(j : ℝ)) • ω ∈ C) (R : ℝ)
    (hterm : ∀ j, ∀ ω ∈ (skel24 I (atl D Wf) ν hνM hνC lab hL S hS CI sel hsel
        hlblS hd hE Cg hCg Tp hKc hGs hBad M).Ret N j,
      ‖(Real.exp (-(j : ℝ)))⁻¹ • Fstr I.G (atl D Wf)
        (PlaqueAtlasT.earlyPt (atl D Wf) j ω).1
        ((skel24 I (atl D Wf) ν hνM hνC lab hL S hS CI sel hsel
          hlblS hd hE Cg hCg Tp hKc hGs hBad M).retMat j ω)
        (cone1 (PlaqueAtlasT.earlyPt (atl D Wf) j ω).2)‖ ≤ R)
    (hCinc : c₀ * ((p + 1 : ℕ) : ℝ≥0∞) * volume (closedBall (0 : Ep p) R) * ENNReal.ofReal C₁ ≤
      ENNReal.ofReal K.Cinc) :
    Nonempty (Sat7DiscInc.IncLawJ (skel24 I (atl D Wf) ν hνM hνC lab hL S hS CI
      sel hsel hlblS hd hE Cg hCg Tp hKc hGs hBad M) N γ
      (PlaqueAtlasT.earlyPt (atl D Wf))
      (Fstr I.G (atl D Wf)) ε C₁) := by
  set Sk := skel24 I (atl D Wf) ν hνM hνC lab hL S hS CI sel hsel
    hlblS hd hE Cg hCg Tp hKc hGs hBad M with hSk
  obtain ⟨L, hL1, hL2⟩ := hc₀ ν S hS hfacts Sk.ρc (fun ζ => labCG_le lab _ ζ) (fun j => Sk.Ret N j)
    (fun j => Sk.hRet N j) (fun j ω hω => hω.1) hcpt
  exact ⟨{ hεγ := hεγ, R := R, hterm := hterm, L := L
           hL := fun j => Eventually.of_forall fun ζ => hL1 j ζ
           c₀ := c₀, hlaw := hL2, hCinc := hCinc }⟩

end Disc

section Rel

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

/-- **The incidence inputs `IncPinnedJ` of the relative builder** (field `hgrid`; tex 4760–4780),
from a density constant -/
theorem incPinnedJ_relSkel21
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
    {C : Set (unitAreaLocus A)} {c₀ : ℝ≥0∞} (hc₀ : OuterConst D Wf C c₀)
    (hfacts : ∀ᵐ ζ ∂ν, lab ζ ∈ S → ∀ j : ℕ, LabFacts I lab Wst p (bwd j (lab ζ)))
    {N : ℕ} {Irt γ lam ε C₁ : ℝ} (hεγ : ε ≤ γ) (hrate : Irt ≤ ((p + 1 : ℕ) : ℝ) + lam)
    (hcpt : ∀ j (ω : unitAreaLocus A),
      ω ∈ (relSkel21 I (atl D Wf) ν hνM hνC lab hL S hS Rc cell hcell binOf hbin
        hd hE O h hOK hGbm jl hKc hGs hBad M OKp hOKp).Ret N j → SL2.aSL (-(j : ℝ)) • ω ∈ C) (R : ℝ)
    (hterm : ∀ j, ∀ ω ∈ (relSkel21 I (atl D Wf) ν hνM hνC lab hL S hS Rc cell hcell binOf hbin
        hd hE O h hOK hGbm jl hKc hGs hBad M OKp hOKp).Ret N j,
      ‖(Real.exp (-(j : ℝ)))⁻¹ • Fstr I.G (atl D Wf) (PlaqueAtlasT.earlyPt (atl D Wf) j ω).1
        ((relSkel21 I (atl D Wf) ν hνM hνC lab hL S hS Rc cell hcell binOf hbin
        hd hE O h hOK hGbm jl hKc hGs hBad M OKp hOKp).retMat j ω)
        (cone1 (PlaqueAtlasT.earlyPt (atl D Wf) j ω).2)‖ ≤ R)
    (hCinc : c₀ * ((p + 1 : ℕ) : ℝ≥0∞) * volume (closedBall (0 : Ep p) R) * ENNReal.ofReal C₁ ≤
      ENNReal.ofReal K.Cinc) :
    Nonempty (Sat6Inc.IncPinnedJ
      (relSkel21 I (atl D Wf) ν hνM hνC lab hL S hS Rc cell hcell binOf hbin
        hd hE O h hOK hGbm jl hKc hGs hBad M OKp hOKp) N Irt γ lam
      (PlaqueAtlasT.earlyPt (atl D Wf)) (Fstr I.G (atl D Wf)) ε C₁) := by
  have : PolishSpace (unitAreaLocus A) := Labels.polishSpace_unitAreaLocus (g := g) (κ := κ)
  set Sk := relSkel21 I (atl D Wf) ν hνM hνC lab hL S hS Rc cell hcell binOf hbin
        hd hE O h hOK hGbm jl hKc hGs hBad M OKp hOKp with hSk
  have hhit : ∀ j (ω : unitAreaLocus A), ω ∈ Sk.Ret N j →
      PlaqueAtlasT.earlyPt (atl D Wf) j ω ∈ PlaqueAtlasT.hitReg (atl D Wf) j := fun j ω hω => hω.1
  obtain ⟨L, hL1, hL2⟩ := hc₀ ν S hS hfacts Sk.ρc (fun ζ => labC_le lab ζ) (fun j => Sk.Ret N j)
    (fun j => Sk.hRet N j) hhit hcpt
  have : StandardBorelSpace Sk.X := inferInstanceAs (StandardBorelSpace (unitAreaLocus A))
  have hf : ∀ j (ζ : unitAreaLocus A), IsFiniteMeasure (L j ζ) := fun j ζ =>
    ⟨(hL1 j ζ).trans_lt ENNReal.one_lt_top⟩
  have hs : ∀ j (ζ : Sk.Ξ), SFinite (L j ζ) := fun j ζ => by have := hf j ζ; infer_instance
  exact ⟨Sat6Dens.IncPinnedJ.ofLaw hεγ hrate
    (fun j ω hω => Fstr_injective I.G (atl D Wf) (hhit j ω hω).2 _)
    (fun j => PlaqueAtlasT.measurable_earlyPt (atl D Wf) j)
    (fun j => (Sat6Dens.injOn_earlyPt (atl D Wf) j).mono fun ω hω => hhit j ω hω) R hterm L
    (fun j => Eventually.of_forall fun ζ => hL1 j ζ) c₀ hL2 hCinc⟩

end Rel

end Sat10Inc
end RationalBilliards
