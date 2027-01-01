/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec09_Counting.DiscreteIncidence
import RationalBilliards.Sec09_Counting.SkeletonOnAtlas
import RationalBilliards.Sec09_Counting.DiscreteStageData

/-!
# The grid and the incidence estimates of a discrete stage

For the marked cover of the orbit closure and a retained set over a compact set of regular points:
the properties `GridFacts` of the skeleton (`Sat12Disc.exists_gridFacts`) and the incidence
estimates of Lemma 9.2 (`Sat12Disc.exists_incFacts`).
-/

open MeasureTheory Set Filter Topology Matrix
open scoped ENNReal NNReal MatrixGroups

namespace RationalBilliards
namespace Sat12Disc

open Dynamics Moduli Thm18 Sat9Box StageCodingV3 StratumCharts StageChartsV2 ExperimentCore
  DiscreteAssembly StratumDisc StageIncV3 GridAtStage Sat10Inc GeomAtlas Sat11Com
open StratumDisc2 StratumExp Thm18.StratumInputs Meas77 StageLossV4 StageForecastV3
  StageTestsV4 StageGoodBlocks StageDiscV7 WitnessLimits DiscreteBuilder
open Thm18.CanonData DiscreteBuilder21 DiscreteBuilder22 DiscreteBuilder23 ChartRestStage
open DiscreteBuilder24 PatchCharts

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)} {𝔐 : SurfaceModel g κ A}

variable {I : StratumInputs 𝔐 μ} {Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)} {p : ℕ}
  {lab : unitAreaLocus A → Measure (unitAreaLocus A)}
  {Wst : Measure (unitAreaLocus A) → I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)}
  {ν : Measure (unitAreaLocus A)} [IsFiniteMeasure ν]
  {S : Set (Measure (unitAreaLocus A))} [Fact (ν (lab ⁻¹' S) ≠ 0)]

/-- **the premise `GridFacts` of the discrete builders over `Kr`**, see the head of the file.
`hdep`
is the conclusion of `Sat12Disc.exists_depth_step2` for the depth `W` -/
theorem exists_gridFacts (hlb : SysLB 𝔐 μ) (I7 : Sec7Inputs I.G) (hι : SecIotaBdd I.G)
    (D : AtlasData I.G lab Wst p) {Kr : Set ((ℕ × (atl D Wf).𝒜) × (Fin p → ℝ))}
    (hKr : RetReg (atl D Wf) Kr) :
    ∃ (c a R δ : ℝ) (pidx : Code I.G → ℕ), 0 < a ∧ 0 < δ ∧ Measurable pidx ∧
    (Set.range pidx).Finite ∧
    ∀ {GD : GeomData I} {hdeck : I.G.DeckPermutesComponents}
    {hνM : ν (μ.support)ᶜ = 0}
    {hνC : ∀ᵐ x ∂ν, ∀ q : I.G.Mt, I.G.pr q = x → I.G.comp q ∈ I.G.completeC}
    {hL : LabelData ν lab} {hS : MeasurableSet S}
    {E : Set (unitAreaLocus A)} {W : ℕ → unitAreaLocus A → ℝ} {K : DiscreteConstants}
    {Irt lamI lamJ γ bud : ℝ} {h : ℕ} {dw dq : ℕ}
    {Dl : Measure (unitAreaLocus A) → I.CoordData dw dq} {UseFr : Prop}
    {εb : ℝ≥0∞} {εI C₁ lamB : ℝ}
    {Wst' : Measure (unitAreaLocus A) → I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)}
    {hKrm : MeasurableSet Kr}
    {Bst : ℝ} {C : CodeIn (atl D Wf)} {CI : ChartRestIn (atl D Wf) (stageMeas ν lab S) W Bst C}
    {hd : K.d = I.G.V.dV}
    {hlblS : ∀ᵐ ω ∂ν, ∀ j, PlaqueAtlasT.earlyPt (atl D Wf) j ω ∈
        PlaqueAtlasT.hitReg (atl D Wf) j →
      C.lblR (PlaqueAtlasT.earlyPt (atl D Wf) j ω).1 = lab ω}
    {I7' : Sec7Inputs I.G}
    {Ln : Sat8Depth.FlatLineIn (unitAreaLocus A) (ℕ × (atl D Wf).𝒜) I.G.V.N}
    {hod : ℕ → unitAreaLocus A → ℝ} {hWD : Sat8Depth.FlatDepth Ln hod W}
    {hLnl : ∀ j, ∀ x ∈ Ln.H j, Ln.lbl j x = (PlaqueAtlasT.earlyPt (atl D Wf) j x).1}
    {FI : FlatInputs I.G} {rF : ℕ} {Fg : Cover.FlatBundle FI 0 → Cover.FlatBundle.bSub FI rF}
    {Fk : Cover.FlatBundle FI 0 → Cover.FlatBundle.bSub FI (rF + 1)}
    {DL : Sat8Depth.FlagLabelIn I FI Fg Fk (atl D Wf) Kr} {cW Rb : ℝ}
    {Pf : I.G.Mt → Matrix (Fin I.G.V.dV) (Fin I.G.V.dV) ℝ} {hPm : Measurable Pf}
    {hPc : ∀ q q', I.G.comp q = I.G.comp q' → Pf q = Pf q'} {Wlate : ℝ} {jL : ℕ}
    {Fm : PatchFam (atl D Wf) ν hνM hνC lab S CI Kr hWD hLnl} {γL : ℝ} {CN CE : ℝ≥0}
    {Ct₀ : Set (unitAreaLocus A)}
    {𝒢 : Set (ℕ × (atl D Wf).𝒜)} {Np Nt : ℕ} {κ₂ ρ₀ : ℝ}
    {Gs : {s : Set (unitAreaLocus A) // MeasurableSet s}}
    (T : StageRestGB24F I GD hdeck (atl D Wf) ν hνM hνC lab hL S hS E W K Irt lamI lamJ γ bud h Dl
      UseFr εb εI C₁ lamB Wst' Kr hKrm CI hd hlblS I7' Ln hod hWD hLnl DL cW Rb Pf hPm hPc Wlate jL
        Fm γL CN CE Ct₀ 𝒢 Np Nt κ₂ ρ₀ Gs),
    c ≤ K.C → K.a₀ * K.ρb ≤ a → R ≤ K.C₀ * K.ρb → CodeRef C δ pidx → 0 ≤ cW →
    (∀ (j l : ℕ) (ω : unitAreaLocus A), ω ∈ DL.H j → ω ∈ DL.H (j + l) →
      PlaqueAtlasT.earlyPt (atl D Wf) j ω ∈ PlaqueAtlasT.hitReg (atl D Wf) j →
      PlaqueAtlasT.earlyPt (atl D Wf) j ω ∈ Kr →
      PlaqueAtlasT.earlyPt (atl D Wf) (j + l) ω ∈ PlaqueAtlasT.hitReg (atl D Wf) (j + l) →
      PlaqueAtlasT.earlyPt (atl D Wf) (j + l) ω ∈ Kr → |W (j + l) ω - W j ω| ≤ cW * (1 + l) ∧
        (1 ≤ j → |W (j + l) ω - W j ω| ≤ 2 * l + cW)) →
    Gs.1 ⊆ I.G.good →
    (∀ j ω, ω ∈ Gs.1 → PlaqueAtlasT.earlyPt (atl D Wf) j ω ∈ PlaqueAtlasT.hitReg (atl D Wf) j →
      ω ∈ DL.H j) →
    ∀ (jl J : ℕ) (Bad : Set ((ℕ × (atl D Wf).𝒜) × (Fin p → ℝ))) (hBad : MeasurableSet Bad),
      GridFacts (skel24 I (atl D Wf) ν hνM hνC lab hL S hS CI (Fm.L.sel W Bst)
        (Fm.L.measurable_sel Bst CI.hW) hlblS hd T.hE (CgA DL) (measurable_CgA DL)
          T.Tp (hKrm.inter (ChartsR.measurableSet_Kg (stageCR (atl D Wf) ν hνM hνC lab S CI.toV2)
            (mGb7 I.G (atl D Wf) hd K.KJ lamB γ lamI εI C₁ h jl) jl)) ((T.hGrm J).inter Gs.2) hBad
              (stageMsg ν hνM hνC lab S CI Fm.L)) C Fm.L.Kp (fun c => c) cW := by
  obtain ⟨c, a, R, δ, pidx, ha, hδ, hpm, hpf, hG⟩ :=
    exists_gridMetric (ν := ν) (S := S) hlb I7 hι D hKr
  refine ⟨c, a, R, δ, pidx, ha, hδ, hpm, hpf, ?_⟩
  intro GD hdeck hνM hνC hL hS E W K Irt lamI lamJ γ bud h dw dq Dl UseFr εb εI C₁ lamB Wst' hKrm
      Bst
    C CI hd hlblS I7' Ln hod hWD hLnl FI rF Fg Fk DL cW Rb Pf hPm hPc Wlate jL Fm γL CN CE Ct₀ 𝒢 Np
      Nt κ₂ ρ₀
        Gs T h1
        h2 h3 h4 h5 h6 hGg hGH
        jl J Bad hBad
  have h7 := hG (hνM := hνM) (hνC := hνC) (hL := hL) (hS := hS) (CI := CI)
    (hsel := Fm.L.measurable_sel Bst CI.hW) (hlblS := hlblS) (hd := hd) (hE := T.hE)
    (hCg := measurable_CgA DL) (Tp := T.Tp)
    (hKc := hKrm.inter (ChartsR.measurableSet_Kg (stageCR (atl D Wf) ν hνM hνC lab S CI.toV2)
      (mGb7 I.G (atl D Wf) hd K.KJ lamB γ lamI εI C₁ h jl) jl)) (hGs := (T.hGrm J).inter Gs.2)
        (hBad := hBad)
    (M := stageMsg ν hνM hνC lab S CI Fm.L) h1 h2 h3 inter_subset_left h4
    fun _ h => hGg h.2
  exact gridFacts_skel24 h5 h7.1 h7.2 fun j l ω hω k1 k2 k3 k4 =>
    h6 j l ω (hGH j ω hω.2 k1) (hGH (j + l) ω hω.2 k3) k1 k2.1 k3 k4.1

/-- **the incidence inputs of the discrete builders over `Kr`** (Lemma 9.2, tex 3624–3674;
`Sat11Com.exists_incLawJ`).  Order: the atlas, `Kr`, the compact terminal set `C₀` of good points
(chosen
by the prover), then `κi`, then `K` with `κi C₁ ≤ K.C_inc`.  `hfacts`: Lemma 7.4 at the labels of
every
visit -/
theorem exists_incFacts (I7 : Sec7Inputs I.G) (GD₀ : GeomData I) (hι : SecIotaBdd I.G)
    (D : AtlasData I.G lab Wst p)
    (hfacts : ∀ᵐ ζ ∂ν, lab ζ ∈ S → ∀ j : ℕ, LabFacts I lab Wst p (bwd j (lab ζ)))
    {Kr : Set ((ℕ × (atl D Wf).𝒜) × (Fin p → ℝ))} (hKr : RetReg (atl D Wf) Kr)
    {C₀ : Set (unitAreaLocus A)} (hC₀ : IsCompact C₀) (hCg₀ : C₀ ⊆ I.G.good) :
    ∃ κi : ℝ → ℝ, ∀ {GD : GeomData I} {hdeck : I.G.DeckPermutesComponents}
    {hνM : ν (μ.support)ᶜ = 0}
    {hνC : ∀ᵐ x ∂ν, ∀ q : I.G.Mt, I.G.pr q = x → I.G.comp q ∈ I.G.completeC}
    {hL : LabelData ν lab} {hS : MeasurableSet S}
    {E : Set (unitAreaLocus A)} {W : ℕ → unitAreaLocus A → ℝ} {K : DiscreteConstants}
    {Irt lamI lamJ γ bud : ℝ} {h : ℕ} {dw dq : ℕ}
    {Dl : Measure (unitAreaLocus A) → I.CoordData dw dq} {UseFr : Prop}
    {εb : ℝ≥0∞} {εI C₁ lamB : ℝ}
    {Wst' : Measure (unitAreaLocus A) → I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)}
    {hKrm : MeasurableSet Kr}
    {Bst : ℝ} {C : CodeIn (atl D Wf)} {CI : ChartRestIn (atl D Wf) (stageMeas ν lab S) W Bst C}
    {hd : K.d = I.G.V.dV}
    {hlblS : ∀ᵐ ω ∂ν, ∀ j, PlaqueAtlasT.earlyPt (atl D Wf) j ω ∈
        PlaqueAtlasT.hitReg (atl D Wf) j →
      C.lblR (PlaqueAtlasT.earlyPt (atl D Wf) j ω).1 = lab ω}
    {I7' : Sec7Inputs I.G}
    {Ln : Sat8Depth.FlatLineIn (unitAreaLocus A) (ℕ × (atl D Wf).𝒜) I.G.V.N}
    {hod : ℕ → unitAreaLocus A → ℝ} {hWD : Sat8Depth.FlatDepth Ln hod W}
    {hLnl : ∀ j, ∀ x ∈ Ln.H j, Ln.lbl j x = (PlaqueAtlasT.earlyPt (atl D Wf) j x).1}
    {FI : FlatInputs I.G} {rF : ℕ} {Fg : Cover.FlatBundle FI 0 → Cover.FlatBundle.bSub FI rF}
    {Fk : Cover.FlatBundle FI 0 → Cover.FlatBundle.bSub FI (rF + 1)}
    {DL : Sat8Depth.FlagLabelIn I FI Fg Fk (atl D Wf) Kr} {cW Rb : ℝ}
    {Pf : I.G.Mt → Matrix (Fin I.G.V.dV) (Fin I.G.V.dV) ℝ} {hPm : Measurable Pf}
    {hPc : ∀ q q', I.G.comp q = I.G.comp q' → Pf q = Pf q'} {Wlate : ℝ} {jL : ℕ}
    {Fm : PatchFam (atl D Wf) ν hνM hνC lab S CI Kr hWD hLnl} {γL : ℝ} {CN CE : ℝ≥0}
    {Ct₀ : Set (unitAreaLocus A)}
    {𝒢 : Set (ℕ × (atl D Wf).𝒜)} {Np Nt : ℕ} {κ₂ ρ₀ : ℝ}
    {Gs : {s : Set (unitAreaLocus A) // MeasurableSet s}}
    (T : StageRestGB24F I GD hdeck (atl D Wf) ν hνM hνC lab hL S hS E W K Irt lamI lamJ γ bud h Dl
      UseFr εb εI C₁ lamB Wst' Kr hKrm CI hd hlblS I7' Ln hod hWD hLnl DL cW Rb Pf hPm hPc Wlate jL
        Fm γL CN CE Ct₀ 𝒢 Np Nt κ₂ ρ₀ Gs),
    κi C₁ ≤ K.Cinc → εI ≤ γ → CI.Rg ⊆ termSet (atl D Wf) C₀ →
    ∀ (jl J : ℕ) (Bad : Set ((ℕ × (atl D Wf).𝒜) × (Fin p → ℝ))) (hBad : MeasurableSet Bad) (N : ℕ),
      Nonempty (Sat7DiscInc.IncLawJ (skel24 I (atl D Wf) ν hνM hνC lab hL S hS CI (Fm.L.sel W Bst)
        (Fm.L.measurable_sel Bst CI.hW) hlblS hd T.hE (CgA DL) (measurable_CgA DL)
          T.Tp (hKrm.inter (ChartsR.measurableSet_Kg (stageCR (atl D Wf) ν hνM hνC lab S CI.toV2)
            (mGb7 I.G (atl D Wf) hd K.KJ lamB γ lamI εI C₁ h jl) jl)) ((T.hGrm J).inter Gs.2) hBad
              (stageMsg ν hνM hνC lab S CI Fm.L)) N γ (PlaqueAtlasT.earlyPt (atl D Wf))
                (Fstr I.G (atl D Wf)) εI C₁) := by
  obtain ⟨κi, hκi⟩ := exists_incLawJ (ν := ν) (S := S) (Wf := Wf) I7 GD₀ hι D hfacts hKr.retBase hC₀
    hCg₀
  refine ⟨κi, ?_⟩
  intro GD hdeck hνM hνC hL hS E W K Irt lamI lamJ γ bud h dw dq Dl UseFr εb εI C₁ lamB Wst' hKrm
      Bst
    C CI hd hlblS I7' Ln hod hWD hLnl FI rF Fg Fk DL cW Rb Pf hPm hPc Wlate jL Fm γL CN CE Ct₀ 𝒢 Np
      Nt κ₂ ρ₀
        Gs T h1
        h2 h3 jl J Bad
        hBad N
  exact hκi h1 h2 inter_subset_left h3 N

end Sat12Disc
end RationalBilliards
