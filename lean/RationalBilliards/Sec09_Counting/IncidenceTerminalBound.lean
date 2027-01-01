/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec09_Counting.FlatExperiments
import RationalBilliards.Sec09_Counting.DiscreteExperiment
import RationalBilliards.Sec10_Mixed.EnlargedDisintegration

/-!
# The terminal bound of Lemma 9.2

The terminal points of the hits are the sources themselves, whose marked points are bounded over
compact sets, so their first rows are bounded (`exists_termBound`, tex 1630–1636, 3658–3663); the
form used for the relative and for the enlarged mixed skeleton (`hterm_relSkel21`, `hterm_vec`).
-/

open MeasureTheory Set Filter Matrix
open scoped ENNReal Topology MatrixGroups

namespace RationalBilliards
namespace Sat10Inc

open GeomCharts GeomAtlas Dynamics Moduli Thm18 StratumCharts StratumDisc2
open PlaqueLabel PatchCharts StageIncV3 StageChartsV2 StageCodingV3

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ} [hS : IsAbelianStratum g κ A]
  {μ : Measure (unitAreaLocus A)} {𝔐 : SurfaceModel g κ A}

section Bound

variable {I : StratumInputs 𝔐 μ}

/-- **the first rows of the marked sources over a compact set are bounded** (tex 2954–2955) -/
theorem exists_termBound (GD : GeomData I) {C₀ : Set (unitAreaLocus A)} (hC₀ : IsCompact C₀) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ ω ∈ C₀, ω ∈ μ.support → ‖toE I.G.V.dV (rows I.G 0 ω).1‖ ≤ R := by
  obtain ⟨K, hK, hCK⟩ := GD.sec_bdd C₀ hC₀
  have hc : Continuous fun q : I.G.Mt => toE I.G.V.dV (I.G.dev q).1 :=
    (LinearMap.continuous_of_finiteDimensional
      (toE I.G.V.dV).toLinearMap).comp (continuous_fst.comp I.G.dev_cont)
  obtain ⟨R, hR⟩ := hK.exists_bound_of_continuousOn hc.continuousOn
  refine ⟨max R 0, le_max_right _ _, fun ω hω hs => ?_⟩
  have h1 : rows I.G 0 ω = I.G.dev (I.G.sec ω) := by
    simp only [rows, Nat.cast_zero, neg_zero, SL2.aSL_zero, one_smul]
  rw [h1]
  exact (hR _ (hCK ω hω hs)).trans (le_max_left _ _)

/-- **the terminal first row is bounded** (tex 3658–3663): the return matrix is the actual
transport, `X = d⁻¹ T x` (`StageIncV3.term_row_eq`) -/
theorem hterm_of_bound {Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)} {p : ℕ}
    (P : PlaqueAtlas I.G Wf p) {C₀ : Set (unitAreaLocus A)} {R : ℝ}
    (hR : ∀ ω ∈ C₀, ω ∈ μ.support → ‖toE I.G.V.dV (rows I.G 0 ω).1‖ ≤ R) (j : ℕ)
    {ω : unitAreaLocus A} (hg : ω ∈ I.G.good) (hω : ω ∈ C₀)
    (hhit : PlaqueAtlasT.earlyPt P j ω ∈ PlaqueAtlasT.hitReg P j) :
    ‖(Real.exp (-(j : ℝ)))⁻¹ • Fstr I.G P (PlaqueAtlasT.earlyPt P j ω).1
      (flatOf I.G (γret I.G j ω)⁻¹) (cone1 (PlaqueAtlasT.earlyPt P j ω).2)‖ ≤ R := by
  rw [← term_row_eq I.G P j hg hhit]
  exact hR ω hω ((P.earlyPt_mem_iff j ω).1 hhit.2).1

end Bound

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

/-- **`hterm` of `incLawJ_skel24`** -/
theorem hterm_skel24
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
    {C₀ : Set (unitAreaLocus A)} {R : ℝ}
    (hR : ∀ ω ∈ C₀, ω ∈ μ.support → ‖toE I.G.V.dV (rows I.G 0 ω).1‖ ≤ R) {N : ℕ}
    (hsrc : ∀ j, ∀ ω ∈ (skel24 I (atl D Wf) ν hνM hνC lab hL S hS CI sel hsel
        hlblS hd hE Cg hCg Tp hKc hGs hBad M).Ret N j, ω ∈ I.G.good ∧ ω ∈ C₀) :
    ∀ j, ∀ ω ∈ (skel24 I (atl D Wf) ν hνM hνC lab hL S hS CI sel hsel
        hlblS hd hE Cg hCg Tp hKc hGs hBad M).Ret N j,
      ‖(Real.exp (-(j : ℝ)))⁻¹ • Fstr I.G (atl D Wf) (PlaqueAtlasT.earlyPt (atl D Wf) j ω).1
        ((skel24 I (atl D Wf) ν hνM hνC lab hL S hS CI sel hsel
        hlblS hd hE Cg hCg Tp hKc hGs hBad M).retMat j ω)
        (cone1 (PlaqueAtlasT.earlyPt (atl D Wf) j ω).2)‖ ≤ R := fun j ω hω =>
  hterm_of_bound (atl D Wf) hR j (hsrc j ω hω).1 (hsrc j ω hω).2 hω.1

end Disc

section Rel

open GeomCharts GeomAtlas Dynamics Moduli StratumCharts StageChartsV2 StageCodingV3
open StageIncV3 StratumDisc StratumDisc2 StratumExp Thm18 Thm18.StratumInputs Meas77
  StageLossV4 StageForecastV3 StageTestsV4 StageGoodBlocks StageDiscV7 WitnessLimits
  DiscreteBuilder GridAtStage
open Thm18.CanonData DiscreteBuilder21 DiscreteBuilder22 DiscreteBuilder23 ChartRestStage
open DiscreteBuilder24 ExperimentCore DiscreteAssembly PatchCharts

open MixRel21 StratumRel RelForecastTests StratumSkel StageRelV6 StageRelV7 StageMixedV6
  LabelMeas StageGraphObjs

variable {I : StratumInputs 𝔐 μ} {Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)} {p : ℕ}
  {lab : unitAreaLocus A → Measure (unitAreaLocus A)}
  {Wst : Measure (unitAreaLocus A) → I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)}
  {D : AtlasData I.G lab Wst p}
  {ν : Measure (unitAreaLocus A)} [IsFiniteMeasure ν] {hνM : ν (μ.support)ᶜ = 0}
  {hνC : ∀ᵐ x ∂ν, ∀ q : I.G.Mt, I.G.pr q = x → I.G.comp q ∈ I.G.completeC}
  {hL : LabelData ν lab}
  {S : Set (Measure (unitAreaLocus A))} {hS : MeasurableSet S} [Fact (ν (lab ⁻¹' S) ≠ 0)]

/-- **`hterm` of `incPinnedJ_relSkel21`** -/
theorem hterm_relSkel21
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
    {C₀ : Set (unitAreaLocus A)} {R : ℝ}
    (hR : ∀ ω ∈ C₀, ω ∈ μ.support → ‖toE I.G.V.dV (rows I.G 0 ω).1‖ ≤ R) {N : ℕ}
    (hsrc : ∀ j, ∀ ω ∈ (relSkel21 I (atl D Wf) ν hνM hνC lab hL S hS Rc cell hcell binOf hbin
        hd hE O h hOK hGbm jl hKc hGs hBad M OKp hOKp).Ret N j, ω ∈ I.G.good ∧ ω ∈ C₀) :
    ∀ j, ∀ ω ∈ (relSkel21 I (atl D Wf) ν hνM hνC lab hL S hS Rc cell hcell binOf hbin
        hd hE O h hOK hGbm jl hKc hGs hBad M OKp hOKp).Ret N j,
      ‖(Real.exp (-(j : ℝ)))⁻¹ • Fstr I.G (atl D Wf) (PlaqueAtlasT.earlyPt (atl D Wf) j ω).1
        ((relSkel21 I (atl D Wf) ν hνM hνC lab hL S hS Rc cell hcell binOf hbin
        hd hE O h hOK hGbm jl hKc hGs hBad M OKp hOKp).retMat j ω)
        (cone1 (PlaqueAtlasT.earlyPt (atl D Wf) j ω).2)‖ ≤ R := fun j ω hω =>
  hterm_of_bound (atl D Wf) hR j (hsrc j ω hω).1 (hsrc j ω hω).2 hω.1

end Rel

section Mix

open StageChartsV2 StageForecastV3
open StageMixedV7 StageGraphObjs LabelMeas
open MixedForecast MixedCase StratumMixed MixedAssembly StageMixedV6
open Dynamics Moduli StratumCharts StageCodingV3 StageIncV3 StageLossV4
open StratumSkel StratumDisc StratumDisc2 ExperimentCore DiscreteAssembly StratumExp Thm18
  Thm18.StratumInputs Meas77 StageTestsV4 StageGoodBlocks StageDiscV7
open CDQ DiscreteBuilder
open DiscreteLoss PatchCharts DiscreteBuilder21 MixRel21 Sat7Mix Sat9Mix
open GeomCharts GeomAtlas MixRel22

variable {I : StratumInputs 𝔐 μ} {Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)} {p : ℕ}
  {lab : unitAreaLocus A → Measure (unitAreaLocus A)}
  {Wst : Measure (unitAreaLocus A) → I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)}
  {D : AtlasData I.G lab Wst p}
  {ν : Measure (unitAreaLocus A)} [IsFiniteMeasure ν] {hνM : ν (μ.support)ᶜ = 0}
  {hνC : ∀ᵐ x ∂ν, ∀ q : I.G.Mt, I.G.pr q = x → I.G.comp q ∈ I.G.completeC}
  {hL : LabelData ν lab}
  {S : Set (Measure (unitAreaLocus A))} {hS : MeasurableSet S} [Fact (ν (lab ⁻¹' S) ≠ 0)]

/-- the terminal first row through any chart whose value is the first row of the earlier point -/
theorem hterm_of_chart {q : ℕ} (C : Ep q →ₗ[ℝ] (Fin I.G.V.dV → ℝ)) (z : Fin q → ℝ)
    {C₀ : Set (unitAreaLocus A)} {R : ℝ}
    (hR : ∀ ω ∈ C₀, ω ∈ μ.support → ‖toE I.G.V.dV (rows I.G 0 ω).1‖ ≤ R) (j : ℕ)
    {ω : unitAreaLocus A} (hg : ω ∈ I.G.good) (hω : ω ∈ C₀) (hs : ω ∈ μ.support)
    (hC : C (cone1 z) = (rows I.G j ω).1) :
    ‖(Real.exp (-(j : ℝ)))⁻¹ • (flatAct I (flatOf I.G (γret I.G j ω)⁻¹) ∘ₗ C) (cone1 z)‖ ≤ R := by
  have h := hR ω hω hs
  rw [retMat_transport_fst I.G j hg, ← hC] at h
  rw [Real.exp_neg, inv_inv]
  simpa [flatAct, matLin] using h

/-- **`hterm` of `enlIncP_vec`**, for any reading `vec` of the mixed vector -/
theorem hterm_vec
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
    {vec : ℕ × (atl D Wf).𝒜 → Fin I.G.V.dV → ℝ}
    (E : EnlIn D) {C₀ : Set (unitAreaLocus A)} {R : ℝ}
    (hR : ∀ ω ∈ C₀, ω ∈ μ.support → ‖toE I.G.V.dV (rows I.G 0 ω).1‖ ≤ R) {N : ℕ}
    (hsrc : ∀ j (ω : unitAreaLocus A),
      ω ∈ (mixSkel21 I (atl D Wf) ν hνM hνC lab hL S hS Rc cell hcell binOf hbin
        hd hE O Tp hOK hGbm jl hKc hGs hBad M OKp hOKp).Ret N j → ω ∈ I.G.good ∧ ω ∈ C₀)
    (hP : ∀ j (ω : unitAreaLocus A),
      ω ∈ (mixSkel21 I (atl D Wf) ν hνM hνC lab hL S hS Rc cell hcell binOf hbin
        hd hE O Tp hOK hGbm jl hKc hGs hBad M OKp hOKp).Ret N j →
          lab (I.G.pr (secAtJ I.G j ω)) univ = 1)
    (hvec : ∀ j (ω : unitAreaLocus A),
      ω ∈ (mixSkel21 I (atl D Wf) ν hνM hνC lab hL S hS Rc cell hcell binOf hbin
        hd hE O Tp hOK hGbm jl hKc hGs hBad M OKp hOKp).Ret N j →
      vec (E.al Wf j ω) =
        I.G.secι (I.G.comp (secAtJ I.G j ω)) (E.e (secAtJ I.G j ω))) :
    ∀ j (ω : unitAreaLocus A),
      ω ∈ (mixSkel21 I (atl D Wf) ν hνM hνC lab hL S hS Rc cell hcell binOf hbin
        hd hE O Tp hOK hGbm jl hKc hGs hBad M OKp hOKp).Ret N j →
      ‖(Real.exp (-(j : ℝ)))⁻¹ •
        (flatAct I ((mixSkel21 I (atl D Wf) ν hνM hνC lab hL S hS Rc cell hcell binOf hbin
        hd hE O Tp hOK hGbm jl hKc hGs hBad M OKp hOKp).retMat j ω) ∘ₗ
          vecCone (atl D Wf) vec (E.al Wf j ω)) (cone1 (E.zc j ω))‖ ≤ R := by
  intro j ω hω
  have hg : ω ∈ goodAt I.G j :=
    ((atl D Wf).earlyPt_mem_iff j ω).1 ((PlaqueAtlasT.earlyPt_mem_iff (atl D Wf) j ω).1 hω.1)
  exact hterm_of_chart (vecCone (atl D Wf) vec (E.al Wf j ω)) (E.zc j ω) hR j
    (hsrc j ω hω).1 (hsrc j ω hω).2 hg.1
    (E.cone_al (q := secAtJ I.G j ω) Wf j hg.2 (hP j ω hω) (hvec j ω hω))

end Mix

end Sat10Inc
end RationalBilliards
