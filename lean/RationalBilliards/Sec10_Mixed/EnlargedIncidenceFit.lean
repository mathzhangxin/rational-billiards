/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec09_Counting.FlatExperiments
import RationalBilliards.Sec09_Counting.DiscreteExperiment
import RationalBilliards.Sec10_Mixed.EnlargedDisintegration
import RationalBilliards.Sec08_Matching.PlaqueDensity

/-!
# Lemma 9.2 along the enlarged planes

`Sat10Inc.enlIncP_vec`: the increments along the enlarged planes of the mixed case at the retained
hits, from a density constant of the enlarged plaques, as Lemma 9.2 needs them (Section 10.5).
Paper: tex 4408–4414.
-/

open MeasureTheory Set Filter Matrix Metric
open scoped ENNReal Topology MatrixGroups

namespace RationalBilliards
namespace Sat10Inc

open StageChartsV2 StageForecastV3
open StageMixedV7 StageGraphObjs LabelMeas
open MixedForecast MixedCase StratumMixed MixedAssembly StageMixedV6
open Dynamics Moduli StratumCharts StageCodingV3 StageIncV3 StageLossV4
open StratumSkel StratumDisc StratumDisc2 ExperimentCore DiscreteAssembly StratumExp Thm18
  Thm18.StratumInputs Meas77 StageTestsV4 StageGoodBlocks StageDiscV7
open CDQ DiscreteBuilder
open DiscreteLoss PatchCharts DiscreteBuilder21 MixRel21 Sat7Mix Sat9Mix
open GeomCharts GeomAtlas MixRel22

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)} {𝔐 : SurfaceModel g κ A}

variable {I : StratumInputs 𝔐 μ} {Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)} {p : ℕ}
  {lab : unitAreaLocus A → Measure (unitAreaLocus A)}
  {Wst : Measure (unitAreaLocus A) → I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)}
  {D : AtlasData I.G lab Wst p}
  {ν : Measure (unitAreaLocus A)} [IsFiniteMeasure ν] {hνM : ν (μ.support)ᶜ = 0}
  {hνC : ∀ᵐ x ∂ν, ∀ q : I.G.Mt, I.G.pr q = x → I.G.comp q ∈ I.G.completeC}
  {hL : LabelData ν lab}
  {S : Set (Measure (unitAreaLocus A))} {hS : MeasurableSet S} [Fact (ν (lab ⁻¹' S) ≠ 0)]

/-- the action of a return matrix is injective -/
lemma flatAct_injective (I : StratumInputs 𝔐 μ) (T : FlatT I.G) :
    Function.Injective (flatAct I T) := by
  obtain ⟨M, hM⟩ := FlatT.exists_left_inv I.G T
  intro e e' h
  have h' := congrArg (fun v => M *ᵥ ((toE I.G.V.dV).symm v)) h
  simpa [flatAct, matLin, mulVec_mulVec, hM] using h'

/-- **The incidence inputs of the enlarged planes, for any reading `vec` of the vector `v̂ + z₀`
from a plaque label** (tex 3651–3673, 4117–4132, 4408–4416): the structure `EnlIncP` with the chart
`vecCone vec` of the enlarged plane.  For the vector read from the stored label the ties `hvec,
hvec'` are proved (`Sat10IncEnlMix.vecL_alC, vecL_codeOf`) -/
theorem enlIncP_vec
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
    (E : EnlIn D) {C : Set (unitAreaLocus A)} {c₀ : ℝ≥0∞} (hc₀ : OuterConstE E C c₀)
    (hfacts : ∀ᵐ ζ ∂ν, lab ζ ∈ S → ∀ j : ℕ, EnlFacts E (bwd j (lab ζ)))
    {N : ℕ} {Irt γ lam ε C₁ E₀ : ℝ} (hεγ : ε ≤ γ)
    (hrate : Irt ≤ ((p + 1 + 1 : ℕ) : ℝ) + lam)
    (hcpt : ∀ j (ω : unitAreaLocus A),
      ω ∈ (mixSkel21 I (atl D Wf) ν hνM hνC lab hL S hS Rc cell hcell binOf hbin
        hd hE O Tp hOK hGbm jl hKc hGs hBad M OKp hOKp).Ret N j → SL2.aSL (-(j : ℝ)) • ω ∈ C)
    (hP : ∀ j (ω : unitAreaLocus A),
      ω ∈ (mixSkel21 I (atl D Wf) ν hνM hνC lab hL S hS Rc cell hcell binOf hbin
        hd hE O Tp hOK hGbm jl hKc hGs hBad M OKp hOKp).Ret N j →
          lab (I.G.pr (secAtJ I.G j ω)) univ = 1)
    (hres : ∀ j (ω : unitAreaLocus A),
      ω ∈ (mixSkel21 I (atl D Wf) ν hνM hνC lab hL S hS Rc cell hcell binOf hbin
        hd hE O Tp hOK hGbm jl hKc hGs hBad M OKp hOKp).Ret N j →
          resid (D.frq (secAtJ I.G j ω)) (E.e (secAtJ I.G j ω)) ≠ 0)
    (hE₀0 : 0 < E₀) (hE₀ : ∀ j (ω : unitAreaLocus A),
      ω ∈ (mixSkel21 I (atl D Wf) ν hνM hνC lab hL S hS Rc cell hcell binOf hbin
        hd hE O Tp hOK hGbm jl hKc hGs hBad M OKp hOKp).Ret N j →
          (rinv (D.frq (secAtJ I.G j ω)) (E.e (secAtJ I.G j ω)))⁻¹ ≤ E₀)
    (hvec : ∀ j (ω : unitAreaLocus A),
      ω ∈ (mixSkel21 I (atl D Wf) ν hνM hνC lab hL S hS Rc cell hcell binOf hbin
        hd hE O Tp hOK hGbm jl hKc hGs hBad M OKp hOKp).Ret N j →
          vec (E.al Wf j ω) =
        I.G.secι (I.G.comp (secAtJ I.G j ω)) (E.e (secAtJ I.G j ω)))
    (hvec' : ∀ j (ω : unitAreaLocus A),
      ω ∈ (mixSkel21 I (atl D Wf) ν hνM hνC lab hL S hS Rc cell hcell binOf hbin
        hd hE O Tp hOK hGbm jl hKc hGs hBad M OKp hOKp).Ret N j →
        vec (PlaqueAtlasT.earlyPt (atl D Wf) j ω).1 =
          I.G.secι (I.G.comp (secAtJ I.G j ω)) (E.e (secAtJ I.G j ω)))
    (R : ℝ) (hterm : ∀ j (ω : unitAreaLocus A),
      ω ∈ (mixSkel21 I (atl D Wf) ν hνM hνC lab hL S hS Rc cell hcell binOf hbin
        hd hE O Tp hOK hGbm jl hKc hGs hBad M OKp hOKp).Ret N j →
        ‖(Real.exp (-(j : ℝ)))⁻¹ • (flatAct I
          ((mixSkel21 I (atl D Wf) ν hνM hνC lab hL S hS Rc cell hcell binOf hbin
        hd hE O Tp hOK hGbm jl hKc hGs hBad M OKp hOKp).retMat j ω) ∘ₗ
          vecCone (atl D Wf) vec (E.al Wf j ω)) (cone1 (E.zc j ω))‖ ≤ R)
    {Cc : ℝ} (hCc : 0 < Cc) (hcmp : ∀ j (ω : unitAreaLocus A),
      ω ∈ (mixSkel21 I (atl D Wf) ν hνM hνC lab hL S hS Rc cell hcell binOf hbin
        hd hE O Tp hOK hGbm jl hKc hGs hBad M OKp hOKp).Ret N j →
        secJac (flatAct I ((mixSkel21 I (atl D Wf) ν hνM hνC lab hL S hS Rc cell hcell binOf hbin
        hd hE O Tp hOK hGbm jl hKc hGs hBad M OKp hOKp).retMat j ω) ∘ₗ
          coneV I.G (atl D Wf) (PlaqueAtlasT.earlyPt (atl D Wf) j ω).1.2) ≤
        Cc * secJac (flatAct I
          ((mixSkel21 I (atl D Wf) ν hνM hνC lab hL S hS Rc cell hcell binOf hbin
        hd hE O Tp hOK hGbm jl hKc hGs hBad M OKp hOKp).retMat j ω) ∘ₗ
          vecCone (atl D Wf) vec (E.al Wf j ω)))
    (hCinc : c₀ * ENNReal.ofReal ((E.L / D.L) ^ p * (E.L * E₀⁻¹))⁻¹ *
      ((p + 1 + 1 : ℕ) : ℝ≥0∞) * volume (closedBall (0 : Ep (p + 1)) R) *
        ENNReal.ofReal (Cc * C₁) ≤ ENNReal.ofReal K.dc.Cinc) :
    Nonempty (EnlIncP (mixSkel21 I (atl D Wf) ν hνM hνC lab hL S hS Rc cell hcell binOf hbin
        hd hE O Tp hOK hGbm jl hKc hGs hBad M OKp hOKp) N Irt γ lam
      (fun j (ω : unitAreaLocus A) => (rows I.G j ω).1)
      (vecCone (atl D Wf) vec)
      (fun j (ω : unitAreaLocus A) => (PlaqueAtlasT.earlyPt (atl D Wf) j ω).1)
      (fun j (ω : unitAreaLocus A) =>
        coneV I.G (atl D Wf) (PlaqueAtlasT.earlyPt (atl D Wf) j ω).1.2)
      (flatAct I) ε C₁) := by
  have : PolishSpace (unitAreaLocus A) := Labels.polishSpace_unitAreaLocus (g := g) (κ := κ)
  set Sk := mixSkel21 I (atl D Wf) ν hνM hνC lab hL S hS Rc cell hcell binOf hbin
        hd hE O Tp hOK hGbm jl hKc hGs hBad M OKp hOKp with hSk
  have hhit : ∀ j (ω : unitAreaLocus A), ω ∈ Sk.Ret N j →
      PlaqueAtlasT.earlyPt (atl D Wf) j ω ∈ PlaqueAtlasT.hitReg (atl D Wf) j := fun j ω hω => hω.1
  have hgood : ∀ j, (Sk.Ret N j : Set (unitAreaLocus A)) ⊆ goodAt I.G j := fun j ω hω =>
    ((atl D Wf).earlyPt_mem_iff j ω).1
      ((PlaqueAtlasT.earlyPt_mem_iff (atl D Wf) j ω).1 (hhit j ω hω))
  have hcode : ∀ j (ω : unitAreaLocus A), ω ∈ Sk.Ret N j →
      (PlaqueAtlasT.earlyPt (atl D Wf) j ω).1 = (j, D.codeOf (secAtJ I.G j ω)) := by
    classical
    intro j ω hω
    have hg : ω ∈ goodAt I.G j := hgood j hω
    have h1 : (atl D Wf).earlyPt j ω = D.rd (secAtJ I.G j ω) := by
      simp only [PlaqueAtlas.earlyPt, hg, ↓reduceIte]; rfl
    show (j, ((atl D Wf).earlyPt j ω).1) = _
    rw [h1, D.rd_of_complete (q := secAtJ I.G j ω) (hgood j hω).2]
    rfl
  obtain ⟨L, hL1, hL2⟩ := hc₀ ν S hS hfacts Sk.ρc
      (fun ζ => DiscreteBuilder24.labC_le lab ζ) (fun j => Sk.Ret N j)
    (fun j => Sk.hRet N j) hgood hcpt hres
  -- the law in the charts
  have hlaw : ∀ j ζ, ∃ L' : Measure (ℕ × (atl D Wf).𝒜), L' univ ≤ 1 ∧
      (((Sk.ρc ζ).restrict (Sk.Ret N j)).map (fun ω => E.rd (secAtJ I.G j ω)) ≤
          c₀ • (L j ζ).prod volume →
        ((Sk.ρc ζ).restrict (Sk.Ret N j)).map (fun ω => (E.al Wf j ω, E.zc j ω)) ≤
          (c₀ * ENNReal.ofReal ((E.L / D.L) ^ p * (E.L * E₀⁻¹))⁻¹) • L'.prod volume) := by
    intro j ζ
    by_cases h : ((Sk.ρc ζ).restrict (Sk.Ret N j)).map (fun ω => E.rd (secAtJ I.G j ω)) ≤
        c₀ • (L j ζ).prod volume
    · obtain ⟨L', h1, h2⟩ := E.law_al Wf j (Sk.hRet N j) (hL1 j ζ) h (hres j) (hE₀ j) hE₀0
      exact ⟨L', h1, fun _ => h2⟩
    · exact ⟨0, by simp, fun h' => absurd h' h⟩
  choose L' hL'1 hL'2 using hlaw
  have : StandardBorelSpace Sk.X := inferInstanceAs (StandardBorelSpace (unitAreaLocus A))
  have hs : ∀ j (ζ : Sk.Ξ), SFinite (L' j ζ) := fun j ζ => by
    have : IsFiniteMeasure (L' j ζ) := ⟨(hL'1 j ζ).trans_lt ENNReal.one_lt_top⟩
    infer_instance
  refine ⟨{ al := E.al Wf, zc := E.zc, hsame := fun j ω hω => ?_, hrow := fun j ω hω => ?_
            Cc := Cc, hCc := hCc, hcmp := hcmp
            inc := Sat6Dens.IncPinnedJ.ofLaw hεγ hrate (fun j ω hω => ?_)
              (fun j => E.measurable_al_zc Wf j) (fun j => E.injOn_al_zc Wf j (hgood j) (hP j)
                (hvec j)) R hterm L' (fun j => Eventually.of_forall fun ζ => hL'1 j ζ) _
              (fun j => (hL2 j).mono fun ζ h => hL'2 j ζ h) hCinc }⟩
  · have h2 := hvec' j ω hω
    have h3 := hcode j ω hω
    generalize (PlaqueAtlasT.earlyPt (atl D Wf) j ω).1 = a at h2 h3 ⊢
    subst h3
    exact E.range_cone_al (q := secAtJ I.G j ω) Wf j (hgood j hω).2 (hP j ω hω)
      (hvec j ω hω) h2
  · exact E.cone_al (q := secAtJ I.G j ω) Wf j (hgood j hω).2 (hP j ω hω) (hvec j ω hω)
  · refine (flatAct_injective I _).comp ?_
    have h1 : (atl D Wf).cmp (E.al Wf j ω).2 = I.G.comp (secAtJ I.G j ω) := E.cmp_alC Wf _
    exact vecCone_injective (atl D Wf) _ _ (by rw [h1]; exact (hgood j hω).2)
      (e := E.e (secAtJ I.G j ω)) (by rw [h1]; exact hvec j ω hω)
      (E.notMem_range_Lsec Wf (hP j ω hω) (hres j ω hω))

end Sat10Inc
end RationalBilliards
