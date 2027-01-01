/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec08_Matching.DiscretePatchFamily
import RationalBilliards.MarkedCover.SheetAtlas
import RationalBilliards.Sec08_Matching.ForecastTestsOnPatches

/-!
# A discrete stage from its patches and terminal pairs

`rest_of_terms`: the data of a stage of Proposition 9.8 from the patches with their depth
comparison, the constants of the grid and the terminal pairs of the patches with small loss
(`TermAll`, tex 3353–3442).
-/

open MeasureTheory Set Filter Matrix ProbabilityTheory
open scoped ENNReal NNReal MatrixGroups CompactlySupported Topology BoundedContinuousFunction

namespace RationalBilliards
namespace Sat16Disc

open Dynamics Moduli StratumCharts StageChartsV2 StageCodingV3 StageIncV3
open StratumDisc2 StratumExp Thm18 Thm18.StratumInputs Meas77 StageLossV4 StageForecastV3
  StageTestsV4 StageGoodBlocks StageDiscV7 WitnessLimits DiscreteBuilder GridAtStage
open Thm18.CanonData DiscreteBuilder21 DiscreteBuilder22 DiscreteBuilder23 ChartRestStage Sat10Len
open ExperimentCore DiscreteAssembly DiscreteLoss StratumDisc StratumSkel PatchCharts
open Thm18.GeomCoords Thm18.Stage717 Sheets717 GeomIn717
open DiscreteBuilder24 Sat14Disc Sat10Inc GeomAtlas

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)} {𝔐 : SurfaceModel g κ A}

/-- **The terminal pairs of the patches of a discrete stage, with loss at most `εR`** (tex
3353–3442, "The retained set", "Fixed data and variable scales" and the errors of "A bounded list
of possible displacements"): growth levels `Gr` and a first late visit, then, at every late start,
level and retention `Bad₀` of loss at most `εR / 2`, a set `Bad ⊇ Bad₀` of averaged loss at most
`εR` and for every patch the record `Sat10Geom.TermPairs` (compact family of genuine terminal
centres, prescaled rays as functions of `V_j`, vanishing averaged mass of the pairs away from the
limiting position). It is used for `εR ≤ 1/2` only: with a larger loss `Bad₀` could be everything
and no retained centre exist. -/
def TermAll {I : StratumInputs 𝔐 μ} (GD : GeomData I)
    {Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)}
    {p : ℕ} (P : PlaqueAtlas I.G Wf p) (ν : Measure (unitAreaLocus A))
    [IsFiniteMeasure ν] (hνM : ν (μ.support)ᶜ = 0)
    (hνC : ∀ᵐ x ∂ν, ∀ q : I.G.Mt, I.G.pr q = x → I.G.comp q ∈ I.G.completeC)
    (lab : unitAreaLocus A → Measure (unitAreaLocus A))
    (S : Set (Measure (unitAreaLocus A))) [Fact (ν (lab ⁻¹' S) ≠ 0)]
    {W : ℕ → unitAreaLocus A → ℝ} (K : DiscreteConstants)
    (lamI γ : ℝ) (h : ℕ) {dw dq : ℕ}
    (Dl : Measure (unitAreaLocus A) → I.CoordData dw dq) (εI C₁ lamB : ℝ)
    (Kc : Set ((ℕ × P.𝒜) × (Fin p → ℝ)))
    {Bst : ℝ} {C : CodeIn P} (CI : ChartRestIn P (stageMeas ν lab S) W Bst C)
    (hd : K.d = I.G.V.dV)
    (I7 : Sec7Inputs I.G) {Ln : Sat8Depth.FlatLineIn (unitAreaLocus A) (ℕ × P.𝒜) I.G.V.N}
    {hod : ℕ → unitAreaLocus A → ℝ} (hWD : Sat8Depth.FlatDepth Ln hod W)
    (hLnl : ∀ j, ∀ x ∈ Ln.H j, Ln.lbl j x = (PlaqueAtlasT.earlyPt P j x).1)
    {FI : FlatInputs I.G} {rF : ℕ} {Fg : Cover.FlatBundle FI 0 → Cover.FlatBundle.bSub FI rF}
    {Fk : Cover.FlatBundle FI 0 → Cover.FlatBundle.bSub FI (rF + 1)}
    (DL : Sat8Depth.FlagLabelIn I FI Fg Fk P Kc)
    {Pf : I.G.Mt → Matrix (Fin I.G.V.dV) (Fin I.G.V.dV) ℝ} (hPm : Measurable Pf)
    (Fm : PatchFam P ν hνM hνC lab S CI Kc hWD hLnl)
    (Gs : {s : Set (unitAreaLocus A) // MeasurableSet s}) (εR : ℝ≥0∞) : Prop :=
  haveI := countablyGenerated_idx GD; haveI := measurableEq_idx GD
  ∃ (Gr : ℕ → Set (unitAreaLocus A)) (jl₀ : ℕ), (∀ J, MeasurableSet (Gr J)) ∧ Monotone Gr ∧
    (∀ᵐ ω ∂(stageMeas ν lab S), ω ∈ ⋃ J, Gr J) ∧
    ∀ jl : ℕ, jl₀ ≤ jl → ∀ (J : ℕ) (Bad₀ : Set ((ℕ × P.𝒜) × (Fin p → ℝ)))
      (_hBad₀ : MeasurableSet Bad₀),
    (∀ j, (stageMeas ν lab S).map ((stageCR P ν hνM hνC lab S CI.toV2).ι j) Bad₀ ≤
      εR / 2) →
    ∀ (r : ℝ) (hr : 0 < r)
      (Gok : Set I.G.Mt)
      (hGok : ∀ q ∈ Gok, LocSymBall (ThetaM I.G (GeomCoords.bump (dw + 1)) (PsiCL Dl lab) (qcP Pf)
        (lcJ I I7 (measurable_qcP hPm)) lab q) r),
      (∀ᵐ z ∂ν, lab z ∈ S → ∀ᵐ q ∂(I.G.lift (lab z)), Sat10Geom.CenterOK Pf Dl lab
        (GeomCoords.bump (dw + 1)) (lcJ I I7 (measurable_qcP hPm)) q) →
      (∀ y, y ∉ Bad₀ → I.G.sec (PlaqueAtlasT.toZero P y.1.1 y) ∈ Gok) →
    ∃ Bad : Set ((ℕ × P.𝒜) × (Fin p → ℝ)), Bad₀ ⊆ Bad ∧ MeasurableSet Bad ∧
      (∀ᶠ N : ℕ in Filter.atTop, ∑ j ∈ Finset.Icc 1 N,
        (stageMeas ν lab S).map ((stageCR P ν hνM hνC lab S CI.toV2).ι j) Bad ≤
          N * εR) ∧
    ∀ (i : Fin (stageMsg ν hνM hνC lab S CI Fm.L).Kp),
      Nonempty (Sat10Geom.TermPairs Pf Dl lab (GeomCoords.bump (dw + 1))
        (lcJ I I7 (measurable_qcP hPm))
        {q | Sat10Geom.CenterOK Pf Dl lab (GeomCoords.bump (dw + 1))
          (lcJ I I7 (measurable_qcP hPm)) q} Gok (PlaqueAtlasT.toZero P) r Bad
        (objD DL (stageMeas_ac ν hνM) (ae_stageMeas_of_ae ν hνC) CI.toV2) (srcCone I.G P)
        (fun j => patchHs ((stageMsg ν hνM hνC lab S CI Fm.L).ιp i)
          ((stageMsg ν hνM hνC lab S CI Fm.L).Hcp i) j)
        (patchV W Bst ((stageMsg ν hνM hνC lab S CI Fm.L).ιp i)
          ((stageMsg ν hνM hνC lab S CI Fm.L).Hcp i))
        ((stageMsg ν hνM hνC lab S CI Fm.L).Φp i)
        (fun N j => {ω | 0 < (stageCR P ν hνM hνC lab S CI.toV2).uOf
          (Kc ∩ StageLossV4.ChartsR.Kg (stageCR P ν hνM hνC lab S CI.toV2)
            (Gb7 I.G P hd K.KJ lamB γ lamI εI C₁ h jl) jl) (Gr J ∩ Gs.1) N j ω})
        (stageRow hνM hνC CI Fm.L hWD hLnl i (Fm.PR i)).measurable_patchV
        ((stageMsg ν hνM hνC lab S CI Fm.L).κp i)
        (fun d => Sat10Geom.qEmb I.G.V (labFrame I.G P ((Fm.PBI i).gl d.1.2))
          (Dl (C.lblR ((Fm.PBI i).gl d.1.2))).ιQ)
        (fun N j q => xi2 I FI Fg Fk P DL.ln
          (patchV W Bst ((stageMsg ν hνM hνC lab S CI Fm.L).ιp i)
            ((stageMsg ν hνM hνC lab S CI Fm.L).Hcp i) N j q.1).1 j q.1 q.2))

/-- shares below a slack -/
lemma exists_shares {x b T : ℝ≥0∞} (hx : x < b) (hT : T ≠ ⊤) (n : ℕ) :
    ∃ εR εF : ℝ≥0∞, 0 < εR ∧ εR ≤ 1 / 2 ∧ 0 < εF ∧ x + T * εR + n * εF < b := by
  obtain ⟨δ, hδ, h⟩ := ENNReal.lt_iff_exists_add_pos_lt.1 hx
  have hδ' : ((δ / 2 : ℝ≥0) : ℝ≥0∞) ≠ 0 := by
    have : (δ / 2 : ℝ≥0) ≠ 0 := (half_pos hδ).ne'
    exact_mod_cast this
  obtain ⟨a, ha, h1⟩ := ENNReal.exists_nnreal_pos_mul_lt hT hδ'
  obtain ⟨c, hc, h2⟩ := ENNReal.exists_nnreal_pos_mul_lt (ENNReal.natCast_ne_top n) hδ'
  refine ⟨min a (1 / 2), c, lt_min (by exact_mod_cast ha) (by simp), min_le_right _ _,
    by exact_mod_cast hc, lt_of_le_of_lt ?_ h⟩
  refine (add_le_add_left (add_le_add_right (mul_le_mul_right (min_le_left _ _) T) x) _).trans ?_
  rw [mul_comm T, mul_comm (n : ℝ≥0∞), add_assoc]
  refine add_le_add_right ?_ x
  have e : (δ : ℝ≥0∞) = ((δ / 2 : ℝ≥0) : ℝ≥0∞) + ((δ / 2 : ℝ≥0) : ℝ≥0∞) := by
    rw [← ENNReal.coe_add, add_halves]
  rw [e]
  exact add_le_add h1.le h2.le

section Rest

variable {I : StratumInputs 𝔐 μ} {GD : GeomData I} {hdeck : I.G.DeckPermutesComponents}
  {lab : unitAreaLocus A → Measure (unitAreaLocus A)}
  {Wst : Measure (unitAreaLocus A) → I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)} {p : ℕ}
  {D : AtlasData I.G lab Wst p} {Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)}
  {ν : Measure (unitAreaLocus A)} [IsFiniteMeasure ν]
  {hνM : ν (μ.support)ᶜ = 0}
  {hνC : ∀ᵐ x ∂ν, ∀ q : I.G.Mt, I.G.pr q = x → I.G.comp q ∈ I.G.completeC}
  {hL : LabelData ν lab}
  {S : Set (Measure (unitAreaLocus A))} {hSm : MeasurableSet S} [Fact (ν (lab ⁻¹' S) ≠ 0)]
  {E : Set (unitAreaLocus A)} {W : ℕ → unitAreaLocus A → ℝ} {K : DiscreteConstants}
  {Irt lamI lamJ γ bud : ℝ} {h : ℕ} {dw dq : ℕ}
  {Dl : Measure (unitAreaLocus A) → I.CoordData dw dq} {UseFr : Prop}
  {εb : ℝ≥0∞} {εI C₁ lamB : ℝ}
  {Wst' : Measure (unitAreaLocus A) → I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)}
  {Kc : Set ((ℕ × (atl D Wf).𝒜) × (Fin p → ℝ))} {hKc : MeasurableSet Kc}
  {Bst : ℝ} {C : CodeIn (atl D Wf)} {CI : ChartRestIn (atl D Wf) (stageMeas ν lab S) W Bst C}
  {hd : K.d = I.G.V.dV}
  {hlblS : ∀ᵐ ω ∂ν, ∀ j, PlaqueAtlasT.earlyPt (atl D Wf) j ω ∈ PlaqueAtlasT.hitReg (atl D Wf) j →
    C.lblR (PlaqueAtlasT.earlyPt (atl D Wf) j ω).1 = lab ω}
  {I7 : Sec7Inputs I.G}
  {Ln : Sat8Depth.FlatLineIn (unitAreaLocus A) (ℕ × (atl D Wf).𝒜) I.G.V.N}
  {hod : ℕ → unitAreaLocus A → ℝ} {hWD : Sat8Depth.FlatDepth Ln hod W}
  {hLnl : ∀ j, ∀ x ∈ Ln.H j, Ln.lbl j x = (PlaqueAtlasT.earlyPt (atl D Wf) j x).1}
  {FI : FlatInputs I.G} {rF : ℕ} {Fg : Cover.FlatBundle FI 0 → Cover.FlatBundle.bSub FI rF}
  {Fk : Cover.FlatBundle FI 0 → Cover.FlatBundle.bSub FI (rF + 1)}
  {DL : Sat8Depth.FlagLabelIn I FI Fg Fk (atl D Wf) Kc} {cW Rb : ℝ}
  {Pf : I.G.Mt → Matrix (Fin I.G.V.dV) (Fin I.G.V.dV) ℝ} {hPm : Measurable Pf}
  {hPc : ∀ q q', I.G.comp q = I.G.comp q' → Pf q = Pf q'} {Wlate : ℝ} {jL : ℕ}
  {γL : ℝ} {CN CE : ℝ≥0} {CN' : ℝ}
  {Ct : Set (unitAreaLocus A)} {𝒢 : Set (ℕ × (atl D Wf).𝒜)} {Np Nt : ℕ} {κ₂ ρ : ℝ}
  {δy cy : {c : ℝ // 0 < c}} {Gs : {s : Set (unitAreaLocus A) // MeasurableSet s}} {hp : 1 ≤ p}
  (Q : StagePatches D Wf ν hνM hνC S CI Kc hWD hp δy cy Gs)
  {hfacts : ∀ᵐ ζ ∂ν, lab ζ ∈ S → ∀ j : ℕ, LabFacts I lab Wst p (bwd j (lab ζ))}
  {Cy₀ : ℝ≥0} {hY : YTail I ν δy cy Cy₀}
  {hN : ∀ j, ∀ x ∈ Ln.H j, SL2.aSL (-(j : ℝ)) • x ∈ Q.Cb → |Ln.flatLog j x - hod j x| ≤ CN'}
  {hHs : ∀ n, Sat14Com.HsecAll (sub D n) Wf ν S Ln δy.1}
  {hH1 : ∀ᵐ ω ∂ν, lab ω ∈ S → ∀ j, ω ∈ Ln.H j} {hGs : ∀ᵐ ω ∂(stageMeas ν lab S), ω ∈ Gs.1}

/-- the constant of Lemma 8.5 on the constructed patches is finite -/
lemma fam_Cdom_ne_top (i) :
    ((fam Q I7 hL hSm hlblS hfacts hY hN hHs hH1 hGs hLnl).PBI i).Cdom ≠ ⊤ :=
  ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.natCast_ne_top 1)
    (ENNReal.pow_ne_top ENNReal.coe_ne_top)) (ENNReal.natCast_ne_top _)

/-- **The builder of a discrete stage from the patches, the depth records, the numbers and the
terminal pairs** (tex 2937–2972, 3353–3551, 4053–4070), see the head of the file. -/
theorem rest_of_terms (hιs : Sat11Mix.SecIso I.G)
    (hy : ∀ ω ∈ Gs.1, ∀ j, ω ∈ goodAt I.G j →
      D.F.fr (lab (I.G.pr (I.G.sec (SL2.aSL (-(j : ℝ)) • ω))))
          (I.G.comp (I.G.sec (SL2.aSL (-(j : ℝ)) • ω))) (Fin.cast (Nat.sub_add_cancel hp) 0) =
        (Sat14Rel.lenY (I := I) (I.G.comp (I.G.sec (SL2.aSL (-(j : ℝ)) • ω))))⁻¹ •
          I.G.vy (I.G.comp (I.G.sec (SL2.aSL (-(j : ℝ)) • ω))))
    (hBst : 0 < Bst) (hE : MeasurableSet E) (hq : 1 ≤ K.q)
    (hPD : ∀ i, Nonempty (Sat11Depth.PatchDepthLow
      ((fam Q I7 hL hSm hlblS hfacts hY hN hHs hH1 hGs hLnl).PBI i) Ln DL.tF
      (fun j ω => I.G.V.absP (rows I.G j ω).2) C.pc C.c
      (Real.exp (DL.Ct + CN) * γL) CN CE Ct))
    (hbud : (CI.toV2.ηq + CI.toV2.εG) + εb < ENNReal.ofReal (bud / 2)) {j₁ : ℕ}
    (hnum : ∀ jl₀, j₁ ≤ jl₀ → Sat15Disc.GridNum I hd (Sat13Disc.qB dq) UseFr p h jl₀ Np Q.Kp Nt cW
      Rb κ₂ ρ Wlate C.c C.cr C.δ γ)
    (hT : ∀ εR : ℝ≥0∞, 0 < εR → εR ≤ 1 / 2 → TermAll GD (atl D Wf) ν hνM hνC lab S K
      lamI γ h Dl εI C₁ lamB Kc CI hd I7 hWD hLnl DL hPm
      (fam Q I7 hL hSm hlblS hfacts hY hN hHs hH1 hGs hLnl) Gs εR) :
    Nonempty (StageRestGB24F I GD hdeck (atl D Wf) ν hνM hνC lab hL S hSm E W K Irt lamI lamJ γ bud
      h Dl UseFr εb εI C₁ lamB Wst' Kc hKc CI hd hlblS I7 Ln hod hWD hLnl DL cW Rb Pf hPm hPc Wlate
      jL (fam Q I7 hL hSm hlblS hfacts hY hN hHs hH1 hGs hLnl) γL CN CE Ct 𝒢 Np Nt κ₂ ρ Gs) := by
  classical
  obtain ⟨Cb, hCb, hPT⟩ := exists_patchTests (FI := FI) (Fg := Fg) (Fk := Fk) Q I7 GD hιs
    (Nat.sub_add_cancel hp) hy
  set Fm := fam Q I7 hL hSm hlblS hfacts hY hN hHs hH1 hGs hLnl with hFm
  have hdom : (∑ i, (Fm.PBI i).Cdom) ≠ ⊤ := by
    refine (ENNReal.sum_lt_top.2 fun i _ => ?_).ne
    exact lt_top_iff_ne_top.2 (fam_Cdom_ne_top Q i)
  obtain ⟨εR, εF, hεR, hεR2, hεF, hsum⟩ := exists_shares hbud hdom
    (Fintype.card (Fin (stageMsg ν hνM hνC lab S CI Fm.L).Kp))
  obtain ⟨Gr, jl₁, hGrm, hGr, hGrae, hTm⟩ := hT εR hεR hεR2
  let Tp : TestPar :=
    { τ := Real.exp (-(10 * (h : ℝ)))
      c := C.c
      cr := Sat12Disc.κQ (Sat13Disc.qB dq) * C.cr
      B := Sat15Disc.cΔ K I.G.V κ₂ C.c C.cr (C.cr / C.c) (Sat13Disc.qB dq) Rb + 1
      Dsc := fun _ _ => 1
      top := decide (¬ UseFr)
      τr := Real.exp (-(6 * (h : ℝ)))
      Brow := cBst I.G Rb ρ (Cb * 1) }
  refine ⟨{
    hBst := hBst
    hE := hE
    𝒜S := Sat14.sheetAtlas I I7
    Gr := Gr
    hGrm := hGrm
    hGr := hGr
    hGr_ae' := hGrae
    hq := hq
    Tp := Tp
    htop := decide_eq_true_iff
    hτr := fun _ => rfl
    hτ := rfl
    hTpc := rfl
    hTpcr := rfl
    εR := εR
    hεR := hεR
    jl₀ := max (max 1 jL) (max j₁ jl₁)
    hjl₀ := (le_max_left _ _).trans (le_max_left _ _)
    hjL := (le_max_right _ _).trans (le_max_left _ _)
    PD := fun i => (hPD i).some
    εFp := fun _ => εF
    hεFp := fun _ => hεF
    pkP := ?_
    hbud := ?_
    num := hnum _ ((le_max_left _ _).trans (le_max_right _ _)) }⟩
  · intro jl hjl J Bad₀ hBad₀ hl r hr Gok hGok hgen hGk
    obtain ⟨Bad, h1, h2, h3, h4⟩ := hTm jl
      (((le_max_right _ _).trans (le_max_right _ _)).trans hjl) J Bad₀ hBad₀ hl r hr Gok hGok hgen
      hGk
    refine ⟨Bad, h1, h2, h3, fun i Nlg hNlg => ?_⟩
    obtain ⟨Et⟩ := h4 i
    refine ⟨Et, hPT i _ _ _ _ _ _ (fun j ω h => h) (fun N j ω => rfl)
      (fun N j ω h => (if_pos h).trans rfl)
      ?_ ?_ ?_ ?_ ?_⟩
    · rw [Sat13Disc.relPar_τ]; exact Real.exp_pos _
    · rw [Sat13Disc.relPar_c]; exact C.hc
    · exact Sat13Disc.relPar_cr_pos C.hcr rfl
    · rw [Sat13Disc.relPar_B]; exact lt_add_one _
    · intro _
      rw [Sat13Disc.relPar_Brow]
  · rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact hsum

end Rest

end Sat16Disc
end RationalBilliards
