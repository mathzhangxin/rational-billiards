/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec08_Matching.TerminalPairs

/-!
# The limiting position of the terminal pairs of a discrete stage: statement

Paper, tex 3366–3438.

The terminal ends of a retained pair are read at the **marked** lifts `q₁ = sec ω`, `q₂ = sec ω'` of
the source `ω` and of its corrected partner `ω'` (the transport matrices of the two ends are equal
and both marked lifts lie in the terminal chart, tex 3143–3150, `Lem85`), so no lift is chosen.

* `eT`: the scalar direction of `W⁺` at the normalized marked lift; `pairE = Ω(π e, v_Y)`, `v_Y` the
  terminal representative of `F_Y / G_Y`;
* `gam` (tex 3382–3392): the factor `γ = ± e^{j-m} / b_j` of (8.scales), exactly: the scalar
  coordinate at `ω` of `a_j`-image of `w` is `gam · e^m Ω(π w, q_j)`;
* `zQ`: the relative part of the displacement in the frame of `Q` (tex 2538–2541);
* `xiD = (-log κ, Ω(H₀ π x, q_j), Δ₀ x)` (tex 3398–3401);
* `PairClose`: codes, coordinates and scalar generator within `e` of the limiting position
  (tex 3404–3438);
* `CloseAll`: outside vanishing averaged mass every retained pair is `PairClose` (tex 3408–3413).
-/

open MeasureTheory Set Filter Matrix ProbabilityTheory
open scoped ENNReal NNReal MatrixGroups CompactlySupported Topology

namespace RationalBilliards
namespace Sat17Disc

open Dynamics Moduli StratumCharts StageChartsV2 StageCodingV3 StageIncV3
open StratumDisc2 StratumExp Thm18 Thm18.StratumInputs Meas77 StageLossV4 StageForecastV3
  StageTestsV4 StageGoodBlocks StageDiscV7 WitnessLimits DiscreteBuilder GridAtStage
open Thm18.CanonData DiscreteBuilder21 DiscreteBuilder22 DiscreteBuilder23 ChartRestStage Sat10Len
open ExperimentCore DiscreteAssembly DiscreteLoss StratumDisc StratumSkel PatchCharts
open Thm18.GeomCoords Thm18.Stage717 Sheets717 GeomIn717
open DiscreteBuilder24 Sat14Disc Sat10Inc GeomAtlas Sat10Geom Sat8Limit Sat8OrigLimit
  SheetInputs Sat16Disc Sat8Depth

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)} {𝔐 : SurfaceModel g κ A}
  {I : StratumInputs 𝔐 μ} {dw dq : ℕ}

section Scale

variable (I) (FI : FlatInputs I.G) {r : ℕ}
  (Fg : Cover.FlatBundle FI 0 → Cover.FlatBundle.bSub FI r)
  (Fk : Cover.FlatBundle FI 0 → Cover.FlatBundle.bSub FI (r + 1))
  (Pc : CaseParam.PCoord I (Measure (unitAreaLocus A)) dw dq)
  (lab : unitAreaLocus A → Measure (unitAreaLocus A))

/-- the scalar direction `e` of `W⁺ = W ⊕ ℝe ⊕ Q` of the label of `ω`, at the normalized marked
lift (D; tex 2467–2476) -/
noncomputable def eT (ω : unitAreaLocus A) : Fin I.G.V.dV → ℝ :=
  (Pc.D (lab ω)).e (Z0 I (I.G.sec ω))

/-- `Ω(π e, v_Y)`, `v_Y` the terminal representative of `F_Y/G_Y` in the flat coordinates of the
marked lift (`flatRep` at the visit `0`) (D; tex 3383–3387) -/
noncomputable def pairE (ω : unitAreaLocus A) : ℝ :=
  I.G.V.absP (eT I Pc lab ω) ⬝ᵥ (I.G.V.J *ᵥ flatRep I FI Fg Fk 0 ω)

/-- **the factor `γ = ± e^{j-m}/b_j` of (8.scales)** (tex 3382–3392) at the source or partner `ω`,
`l` the unit covector of `F/G` of its label at the visit `j`:
`e^j · T^* v_Y = e^j (l · T^* v_Y) q_j` modulo `G`, and the scalar coordinate of `w ∈ W⁺` at
`ω` is `Ω(π w, v_Y) / Ω(π e, v_Y)` -/
noncomputable def gam (mm : ℤ) (j : ℕ) (ω : unitAreaLocus A) (l : Fin I.G.V.N → ℝ) : ℝ :=
  Real.exp ((j : ℝ) - mm) * (l ⬝ᵥ flatRep I FI Fg Fk j ω) / pairE I FI Fg Fk Pc lab ω

end Scale

section Disp

/-- the left inverse `(LᵀL)⁻¹Lᵀ` of an injective map: the coordinates of a vector of its range -/
noncomputable def linv {n : ℕ} (L : (Fin dq → ℝ) →L[ℝ] (Fin n → ℝ)) (v : Fin n → ℝ) :
    Fin dq → ℝ :=
  (((LinearMap.toMatrix' L.toLinearMap).transpose * LinearMap.toMatrix' L.toLinearMap)⁻¹ *
    (LinearMap.toMatrix' L.toLinearMap).transpose) *ᵥ v

variable {Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)} {p : ℕ}
  (P : PlaqueAtlas I.G Wf p) (FI : FlatInputs I.G) {r : ℕ}
  (Fg : Cover.FlatBundle FI 0 → Cover.FlatBundle.bSub FI r)
  (Fk : Cover.FlatBundle FI 0 → Cover.FlatBundle.bSub FI (r + 1))
  (Pc : CaseParam.PCoord I (Measure (unitAreaLocus A)) dw dq)
  (lab : unitAreaLocus A → Measure (unitAreaLocus A)) (ln : ℕ × P.𝒜 → Fin I.G.V.N → ℝ)

/-- **the displacement** `ξ = (-log κ, Ω(H₀πx, q_j), Δ₀x)` (D; tex 3398–3401) of the source `ω` and
the partner label `a'` at the visit `j`, integer `mm`; `κ = Ω(x, y')`, `H + Δ` the increment
`gIncL`, `Δ₀ = e^j Δ` in the frame of `Q` of the label -/
noncomputable def xiD (mm : ℤ) (j : ℕ) (ω : unitAreaLocus A) (a' : ℕ × P.𝒜) :
    ℝ × ℝ × (Fin dq → ℝ) :=
  (-Real.log (ΩL I.G (labFrame I.G P (PlaqueAtlasT.earlyPt P j ω).1 *ᵥ srcCone I.G P j ω)
      (labRow I.G P a')),
    xi2 I FI Fg Fk P ln mm j ω a',
    linv (qEmb I.G.V (labFrame I.G P (PlaqueAtlasT.earlyPt P j ω).1) (Pc.D (lab ω)).ιQ)
      (Real.exp (j : ℝ) • (((1 - absProj I.G) * gIncL I.G P (PlaqueAtlasT.earlyPt P j ω).1 a') *ᵥ
        srcCone I.G P j ω)))

/-- **the pair `(ω, ω')` is within `e` of the limiting position** (tex 3404–3438): the codes of
label and enlarged coset of the two marked terminal lifts, and the coordinates of the second
centred at the first against `𝒟_{γ₁} ξ` -/
def PairClose (GD : GeomData I) (Pf : I.G.Mt → Matrix (Fin I.G.V.dV) (Fin I.G.V.dV) ℝ) (e : ℝ)
    (mm : ℤ) (j : ℕ) (ω : unitAreaLocus A) (a' : ℕ × P.𝒜) (ω' : unitAreaLocus A) : Prop :=
  dist (cenCode I GD Pf lab (I.G.sec ω)) (cenCode I GD Pf lab (I.G.sec ω')) +
    dist (relC (coordsN (Pc.D (lab (I.G.pr (I.G.sec ω)))) (I.G.sec ω)).1
        (coordsN (Pc.D (lab (I.G.pr (I.G.sec ω')))) (I.G.sec ω')).1)
      (dScale (gam I FI Fg Fk Pc lab mm j ω (ln (PlaqueAtlasT.earlyPt P j ω).1)) 1
        (xiD P FI Fg Fk Pc lab ln mm j ω a')) ≤ e

end Disp

section Stage

/-- **The pairs are close to the limiting position on average** (tex 3404–3413: "For fixed `ζ`
these requirements cost vanishing averaged mass on the retained bounds").  The prover names
finitely many Borel functions `f` of the terminal centre (tex 3359–3364: "flags, kernel frames and
quotient representatives") that are to be continuous on the compact sets `T n` of the inner
regularity. Then, for every level `J ≤ n` with `n` large, every compact part `Gd` of `T n` and set
`Bad₁` of partners outside which the marked terminal lift lies in `Gd`, the pairs of a patch with
source in `Gr J` and partner outside `Bad₁` that are not `PairClose` have averaged mass tending to
zero. -/
def CloseAll (GD : GeomData I)
    {Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)}
    {p : ℕ} (P : PlaqueAtlas I.G Wf p) (ν : Measure (unitAreaLocus A))
    [IsFiniteMeasure ν] (hνM : ν (μ.support)ᶜ = 0)
    (hνC : ∀ᵐ x ∂ν, ∀ q : I.G.Mt, I.G.pr q = x → I.G.comp q ∈ I.G.completeC)
    (lab : unitAreaLocus A → Measure (unitAreaLocus A))
    (S : Set (Measure (unitAreaLocus A))) [Fact (ν (lab ⁻¹' S) ≠ 0)]
    {W : ℕ → unitAreaLocus A → ℝ}
    (Pc : CaseParam.PCoord I (Measure (unitAreaLocus A)) dw dq)
    (Kc : Set ((ℕ × P.𝒜) × (Fin p → ℝ)))
    {Bst : ℝ} {C : CodeIn P} (CI : ChartRestIn P (stageMeas ν lab S) W Bst C)
    (I7 : Sec7Inputs I.G) {Ln : Sat8Depth.FlatLineIn (unitAreaLocus A) (ℕ × P.𝒜) I.G.V.N}
    {hod : ℕ → unitAreaLocus A → ℝ} (hWD : Sat8Depth.FlatDepth Ln hod W)
    (hLnl : ∀ j, ∀ x ∈ Ln.H j, Ln.lbl j x = (PlaqueAtlasT.earlyPt P j x).1)
    {FI : FlatInputs I.G} {rF : ℕ} {Fg : Cover.FlatBundle FI 0 → Cover.FlatBundle.bSub FI rF}
    {Fk : Cover.FlatBundle FI 0 → Cover.FlatBundle.bSub FI (rF + 1)}
    (DL : Sat8Depth.FlagLabelIn I FI Fg Fk P Kc)
    {Pf : I.G.Mt → Matrix (Fin I.G.V.dV) (Fin I.G.V.dV) ℝ} (hPm : Measurable Pf)
    (Fm : PatchFam P ν hνM hνC lab S CI Kc hWD hLnl)
    (Gs : {s : Set (unitAreaLocus A) // MeasurableSet s}) : Prop :=
  ∃ (k : ℕ) (f : I.G.Mt → Fin k → ℝ), Measurable f ∧
    ∀ (R T : ℕ → Set I.G.Mt) (Gr : ℕ → Set (unitAreaLocus A)),
      InnerFam I7 GD Pc hPm lab (stageMeas ν lab S) R T Gr → (∀ n, ContinuousOn f (T n)) →
    ∃ n₀, ∀ J n, J ≤ n → n₀ ≤ n → ∀ Gd ⊆ T n, IsCompact Gd →
    ∀ Bad₁ : Set ((ℕ × P.𝒜) × (Fin p → ℝ)), MeasurableSet Bad₁ →
      (∀ y, y ∉ Bad₁ → I.G.sec (PlaqueAtlasT.toZero P y.1.1 y) ∈ Gd) →
    ∀ (i : Fin (stageMsg ν hνM hνC lab S CI Fm.L).Kp) (e : ℝ), 0 < e → ∀ ε : ℝ, 0 < ε →
      ∀ᶠ N : ℕ in atTop,
        ∑ j ∈ (Finset.Icc 1 N).filter (fun j => (stageCR P ν hνM hνC lab S CI.toV2).j₀ ≤ j),
          hitE (stageMeas ν lab S)
            (fun _ j => patchHs ((stageMsg ν hνM hνC lab S CI Fm.L).ιp i)
              ((stageMsg ν hνM hνC lab S CI Fm.L).Hcp i) j ∩
              (PlaqueAtlasT.earlyPt P j ⁻¹'
                (Kc ∩ (stageCR P ν hνM hνC lab S CI.toV2).Rt) ∩ (Gr J ∩ Gs.1)))
            (patchV W Bst ((stageMsg ν hνM hνC lab S CI Fm.L).ιp i)
              ((stageMsg ν hνM hνC lab S CI Fm.L).Hcp i))
            (stageRow hνM hνC CI Fm.L hWD hLnl i (Fm.PR i)).measurable_patchV
            ((stageMsg ν hνM hνC lab S CI Fm.L).κp i) N j
            {q | (stageMsg ν hνM hνC lab S CI Fm.L).Φp i N j q ∉ Bad₁ ∧
              ¬ PairClose P FI Fg Fk Pc lab DL.ln GD Pf e
                (patchV W Bst ((stageMsg ν hνM hνC lab S CI Fm.L).ιp i)
                  ((stageMsg ν hνM hνC lab S CI Fm.L).Hcp i) N j q.1).1 j q.1 q.2
                (PlaqueAtlasT.toZero P j ((stageMsg ν hνM hνC lab S CI Fm.L).Φp i N j q))} ≤
          ENNReal.ofReal (ε * N)

end Stage

end Sat17Disc
end RationalBilliards
