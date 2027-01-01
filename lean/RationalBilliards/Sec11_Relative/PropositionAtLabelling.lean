/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec09_Counting.FlatExperiments
import RationalBilliards.Sec08_Matching.ExpansionOnPatch
import RationalBilliards.Sec09_Counting.StagePlaneData
import RationalBilliards.Sec11_Relative.ComplementDimension
import RationalBilliards.Sec11_Relative.RetainedRowsRankOne
import RationalBilliards.Sec11_Relative.LossChargedOnce
import RationalBilliards.Sec09_Counting.IncidencePerVisit
import RationalBilliards.Sec11_Relative.GlobalCharts
import RationalBilliards.Sec11_Relative.RadicalsClose

/-!
# Proposition 11.1 at one labelling, from the experiments of the stages

`StageRelIn24` collects the choices and constants of a relative stage, with the lists of Lemma 7.6
(tex 4826–4834). From it: the patch experiments (`exists_patchFlatLoss`), the relative experiment
(`StageRelIn24.experiment`) and Proposition 11.1 (`Rel24.rel_excluded_of_stageRelIn24`).
-/

open MeasureTheory Set Filter Matrix ProbabilityTheory
open scoped ENNReal NNReal MatrixGroups CompactlySupported Topology BoundedContinuousFunction

/-! ## 2. The relative builder `StageRelIn24` -/

namespace RationalBilliards
namespace Rel24

section RelStage24

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open Dynamics Moduli StratumCharts StageChartsV2 StageCodingV3 StageIncV3 StageLossV4
  StratumSkel StratumDisc StratumDisc2 ExperimentCore DiscreteAssembly StratumExp Thm18
  Thm18.StratumInputs Meas77 StageTestsV4 StageMixedV6 StageGoodBlocks StageDiscV7 StratumRel
  RelForecastTests RelAssembly RelDirections StageGraphObjs LabelMeas StageRelV6 StageRelV7
  StageMixRelV9
open RelFlat
open RelPrefix58
open RelPins
open RelCocyclePin CocyclePinS
open DiscreteLoss PatchCharts DiscreteBuilder21 GridAtStage MixRel21
open Thm18.CanonData

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)} {𝔐 : SurfaceModel g κ A}
open MixRel22
open Rel23 (relObjS_Qd_pos)

section RelBuilder24

/-- **The choices and data of one relative stage of Proposition 11.1** (tex 4490–4958), from which
the experiment of the stage is made. At the neutral stage the paper has no coordinates (7.3), no
enlarged ray (7.7) and no scalar coordinate; the displacements have values in `ℝ × Q` (tex
4795–4798, 4828–4833), and their list is that of Lemma 7.6. The fields are:
* the compact and growth restrictions of the sources and of the partners ("Choose compact
  transverse bounds", tex 4788–4789), chosen before the first visit (`Rc`);
* the patches with their kernels and the loss of the sources hit by no patch (tex 2954–2955);
* `FcP`: for each patch a compact graph of pairs (label, generic point) with the parameters of the
  rows (tex 2321–2325, 4826–4834), the test length ("First choose the compact bounds, then `m`",
  tex 4890), a tolerance, and the retained rows;
* `hgrid`: the grid of Section 9 for the restricted sources. That a relative stage exists for every
  orbit closure is `Rel24.exists_relStage` with `Thm18.hgeomRel_holds`. -/
structure StageRelIn24 (I : StratumInputs 𝔐 μ) (Fm : I.RelModelIn)
    {Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)} {p : ℕ} (P : PlaqueAtlas I.G Wf p)
    (ν : Measure (unitAreaLocus A)) [IsFiniteMeasure ν] (hνM : ν (μ.support)ᶜ = 0)
    (hνC : ∀ᵐ x ∂ν, ∀ q : I.G.Mt, I.G.pr q = x → I.G.comp q ∈ I.G.completeC)
    (lab : unitAreaLocus A → Measure (unitAreaLocus A)) (hL : LabelData ν lab)
    (S : Set (Measure (unitAreaLocus A))) (hS : MeasurableSet S) [Fact (ν (lab ⁻¹' S) ≠ 0)]
    (E : Set (unitAreaLocus A)) (K : DiscreteConstants) (Irt lamI lamJ γ bud : ℝ) (h s : ℕ)
    (εb : ℝ≥0∞) (εI Cret lamB Cm : ℝ) (RW : RelWalk I.G) (ΛR : ℝ) (HL : L114 RW ΛR)
    (BL : BaseLaw RW) (HA : RelTailsUp I.G.relCocycle (backwardClass BL.ρ) ΛR)
    (HU : ShearTailU I.G BL.ρ) {nP : ℕ}
    (PS : unitAreaLocus A → Matrix (Fin (I.G.V.N - 2)) (Fin nP) ℝ) (χ : ℝ)
    (HS : RelPrefixTail I.G PS BL.ρ χ)
    (hSK : S ⊆ {η | ¬ I.relStab η = I.G.V.K})
    (hSs : ∀ η ∈ S, Module.finrank ℝ (I.relStab η) = s)
    (hnP : nP = (I.G.V.N - 2) / 2) (hPSm : Measurable PS)
    (hPSi : ∀ x, Function.Injective (PS x).mulVec) (VP : Sat8Rel.VisitPrem RW BL PS)
    (hna : Sat7Rel.SecNoAtom P (stageMeas ν lab S)) (hp : p = 1 + s + (I.G.V.N - 2) / 2) where
  Bst : ℝ
  /-- **the first visit and the retained set of the earlier points** (`Sat7Rel.RelRet`, with its
  loss; tex 2926–2933, 4784–4785). The chart record is `Rc.R hna Bst`: one bin, no norm `‖q_j‖`
  (there is none in Section 11); `hna` is the absence of atoms -/
  Rc : Sat7Rel.RelRet P (stageMeas ν lab S)
  𝒞 : Type
  [c𝒞 : Countable 𝒞]
  [m𝒞 : MeasurableSpace 𝒞]
  [s𝒞 : MeasurableSingletonClass 𝒞]
  cell : ℕ → ℕ → ℤ → (ℕ × P.𝒜) × (Fin p → ℝ) → 𝒞
  hcell : ∀ N j m, Measurable (cell N j m)
  hd : K.d = I.G.V.dV
  hE : MeasurableSet E
  /-- (C) **the compact restriction of the earlier points, chosen** ("First choose the compact
  bounds, then `m`, then sufficiently late visits", tex 4890–4891; "Choose the compact bounds and
  coarse patches to meet their share of this budget", tex 4056). Now `hgrid` is asked for `Kr` and
  `Gs` only, and `jl₀` may depend on them. -/
  Kr : Set ((ℕ × P.𝒜) × (Fin p → ℝ))
  hKr : MeasurableSet Kr
  /-- (C) the growth restriction of the sources (Convention 8.1, tex 2926–2932); `univ` is
  allowed -/
  Gs : Set (unitAreaLocus A)
  hGs : MeasurableSet Gs
  /-- (C) the retained sources are good points: the good locus is `ν`-conull
  (`ae_good_of_heights`), so it can be put into `Gs` at no cost -/
  hGsg : Gs ⊆ I.G.good
  /-- (D) the share of the two restrictions -/
  εK : ℝ≥0∞
  /-- (C/G) **the mean loss of the two restrictions is within the share `ε_K`** (Convention 8.1:
  "make the upper limit as `N → ∞` of the mean discarded mass at most that budget",
  tex 2926–2932).  For every `ε_K > 0` such a pair, with `Kr` the preimage of a compact set of
  plaque data, exists by the heights of Theorem 1.10 and `DiscreteBuilder.PlaqueProper`
  (`Sat6RelStage.exists_restriction`); it replaces the fields
  `hpp, Gr, hGrm, hGr, hGr_ae'`. -/
  hKrL : ∀ᶠ N : ℕ in atTop, ∑ j ∈ Finset.Icc 1 N,
    stageMeas ν lab S ((stageCR P ν hνM hνC lab S (Rc.R hna Bst)).ι j ⁻¹' Kr ∩ Gs)ᶜ ≤ N * εK
  hq : 1 ≤ K.q
  /-- (D) the radical frame of the row forecast, the width and the mesh constant of the graph
  forecast; all other test objects are built from the stratum (`relObjS`) -/
  Rf : ℕ × P.𝒜 → Matrix (Fin K.d) (Fin K.m) ℝ
  hRf : Measurable Rf
  c : ℝ
  Cz : ℝ
  /-- (C) "a sufficiently small fixed `c`" (tex 4785); positive -/
  hc : 0 < c
  /-- (C) the constant of the graph test is nonnegative -/
  hCz : 0 ≤ Cz
  /-- (D) the retention share, fixed first -/
  εR : ℝ≥0∞
  hεR : 0 < εR
  /-- (C) **the retention of the partners**: the set of earlier points discarded as partners
("Choose compact transverse bounds before a sufficiently small fixed `c`", tex 4788–4789; "Include
`S`, `Q`, `η` and the generic points in the compact terminal graph", tex 4827). A choice of the
prover; `Bad = ∅` is allowed, and `Bad ⊇ Rtᶜ` costs `η_q + ε_G` (then `ε_R` has to cover it)
(`ChartsR.measure_not_Rt_le`). It does not come from Lemma 7.17. -/
  Bad : Set ((ℕ × P.𝒜) × (Fin p → ℝ))
  hBadm : MeasurableSet Bad
  /-- **The mean loss of the retention over the visits is within its share**, in the averaged form
  of Convention 8.1 ("make the upper limit as `N → ∞` of the mean discarded mass at most that
  budget", tex 2926–2932). The law of the earlier point of the source at the visit `j` is
  `(stageMeas).map (ι j)`. It holds for `Bad = ∅`, and from a bound at late visits only. -/
  hBadj : ∀ᶠ N : ℕ in atTop, ∑ j ∈ Finset.Icc 1 N,
    (stageMeas ν lab S).map ((stageCR P ν hνM hνC lab S (Rc.R hna Bst)).ι j) Bad ≤
      N * εR
  /-- (D/G) the constants of the test of Lemma 11.6 -/
  Λn : ℝ
  /-- (D) the rate of the test of Lemma 11.6 is the rate `Λ_n` of Lemma 11.4 -/
  hΛn : Λn = ΛR
  ε : ℝ
  Dl : ℝ
  C₁ : ℝ
  c₂ : ℝ
  Ck : ℝ
  L : ℕ
  hc₂ : 0 < c₂
  hCk : 0 < Ck
  hC₁ : 0 ≤ C₁
  /-- (D/C) **the rate of the graph test**: `λ_n` when `n ≥ 1` (`hlamG`); in rank one (`n = 0`,
  i.e. `N = 2`: `N = dim 𝒱_a` is twice the rank `n + 1` of the orbit closure, tex 770–776)
  there is no graph test ("For `n = 0` … there is only a strip test", tex 4880–4881) and the
  rate is any constant of the prover with `hLl` -/
  lamG : ℝ
  /-- (D) the rate pinned when `n ≥ 1`: `λ_n = -χ` (`χ` the rate of the prefix tail `HS` of
  Lemma 5.8).  In rank one the parameter `χ` is not used: `PS` has no columns -/
  hlamG : 2 ≤ I.G.V.N - 2 → lamG = -χ
  /-- (D) the choice of `L`: "`R = Lm`, `Lλ_n > D_loss + 2`" (tex 4853) -/
  hLl : Dl + 2 < L * lamG
  hε : 0 ≤ ε
  hεL : 2 * ε * L < 1
  /-- (D) the first late visit allowed ("First choose the compact bounds, then `m`, then
  sufficiently late visits", tex 4886–4887) -/
  jl₀ : ℕ
  /-- (D/G) **the patch layer** (`DiscreteBuilder21.PatchMsg`, classified there), chosen in the
  builder, i.e. after the budget ("Choose the compact bounds and coarse patches to meet their
  share of this budget", tex 4056; "The number of patches is fixed before the fine scales are
  chosen", tex 3686) -/
  M : PatchMsg (Pt := ℕ × P.𝒜) (W0 A) Bst (stageCR P ν hνM hνC lab S (Rc.R hna Bst)).Hs
    (msgS (stageCR P ν hνM hνC lab S (Rc.R hna Bst)) cell) lab p ((ℕ × P.𝒜) × (Fin p → ℝ))
  /-- (D) the plaque data of the patches form a standard Borel space (tex 2894) -/
  [sb𝒜p : StandardBorelSpace M.𝒜p]
  /-- (D/G) the transport back to the source of the reading of each patch (the fields `θ`,
  `hθm`, `hθ` of `PatchCharts.PatchFirstRow`) -/
  θp : Fin M.Kp → ℕ → M.𝒜p × (Fin p → ℝ) → unitAreaLocus A
  hθpm : ∀ i j, Measurable (θp i j)
  hθp : ∀ i j, ∀ ω ∈ M.ιp i j ⁻¹' M.Hcp i j, θp i j (M.ιp i j ω) = ω
  /-- **The inputs of Lemma 8.5 for each patch** (`DiscreteBuilder22.PatchBranch`, classified
  there); Lemma 8.5 for the patch is derived -/
  PB : ∀ i : Fin M.Kp, DiscreteBuilder22.PatchBranch (stageMeas ν lab S) (W0 A) Bst (M.ιp i)
    (M.Hcp i) (θp i) (M.κp i) (M.Φp i) (stageCR P ν hνM hνC lab S (Rc.R hna Bst)).ι
    (fun j => (stageCR P ν hνM hνC lab S (Rc.R hna Bst)).ι j ⁻¹' (stageCR P ν hνM hνC lab S (Rc.R
        hna Bst)).Rt)
    (fun j ω => (stageCR P ν hνM hνC lab S (Rc.R hna Bst)).qn j
      ((stageCR P ν hνM hνC lab S (Rc.R hna Bst)).θ j ((stageCR P ν hνM hνC lab S (Rc.R hna Bst)).ι
          j ω)))
    (stageCR P ν hνM hνC lab S (Rc.R hna Bst)).Cq (stageCR P ν hνM hνC lab S (Rc.R hna Bst)).j₀
  /-- (D + G) **the section cube of each patch**, of dimension `p = dim D - 1 = s + n + 1` (tex
  2939) -/
  cubeP : Fin M.Kp → ℕ → unitAreaLocus A → Fin (s + (I.G.V.N - 2) / 2 + 1) → ℝ
  hcubeP : ∀ i j, Measurable (cubeP i j)
  /-- (D + G) **"Given the label at a hit, `z` is uniform on `I`", on the hits of the patch `i` read
through the patch `i`, for the plaque label read in the patch**. On the box patches of the stratum
this holds by construction; the flat law is derived (`v_W0`, `flatLaw_zero`). -/
  hflatU : ∀ (i : Fin M.Kp) j, GeomAtlas.FlatLaw
    ((stageMeas ν lab S).restrict (patchHs (M.ιp i) (M.Hcp i) j))
    (fun ω => (M.ιp i j ω).1) (cubeP i j)
  /-- (G) **the plaque label read in a patch is the global plaque label of the source**, on the
  hits of the patch.  With it the forecasts of every patch (`okRel`: the defined forecasts (11.6)
  of `relObjS` at the source, read through `gl`) agree on its hits with the forecasts of the stage,
  so all patches share one success set; the row forecast `hrowP` and the rank-one form `hrankP` of
  a successful partner are derived (`StageRelIn24.hrowP`, `StageRelIn24.hrankP`, the latter from
  `StageGraphObjs.relObj_rankOne`). -/
  hglS : ∀ (i : Fin M.Kp) j ω, ω ∈ patchHs (M.ιp i) (M.Hcp i) j →
    (PB i).gl (M.ιp i j ω).1 = ((stageCR P ν hνM hνC lab S (Rc.R hna Bst)).ι j ω).1
  /-- **The mean mass hit by no patch** ("A finite family suffices on the retained compact sets",
tex 2954), in the averaged form of Convention 8.1 (tex 2926–2932; a bound at late visits suffices)
-/
  εunc : ℝ≥0∞
  hunc : ∀ᶠ N : ℕ in atTop, ∑ j ∈ Finset.Icc 1 N,
    stageMeas ν lab S (⋃ i, patchHs (M.ιp i) (M.Hcp i) j)ᶜ ≤ N * εunc
  /-- (D) the forecast shares of the patches -/
  εFp : Fin M.Kp → ℝ≥0∞
  /-- (G + D + C) **the inputs of Lemmas 11.5, 11.6 for each patch, rank at least two**, in the
  paper's order of choices: for every patch `i` **first** the compact graph of labels and generic
  points and the parameters of the rows (`Sat10Rel.GraphModel`; "By Lemma 7.6, at each fixed label
  the possible pairs `(-log Ω(x,y'), Γ_j(Hx/d))` are within `ζ` of at most `M₀` pairs `(0, z_i)`
  with `z_i ∈ Q`, once the comparison errors are small enough", tex 4828–4833); **then**, at every
  late start `jl ≥ jl₀`, the test length `mm` above the threshold of the graph test ("First choose
  the compact bounds, then `m`", tex 4890), a tolerance `ζ > 0` (the paper's
  `ζ = e^{-(D_loss+2)m}`, tex 4854), and the data `Sat10Rel.RelFcGeoL`: the inputs of Lemma 11.5 at
  the visits, the geometry of the retained rows at pairs of labels with a retained row, and the
  order of choices, with `RelFcGeoL.Term`: at almost every such hit the matched point exists in a
  conical period box and both terminal points lie in the graph over one label (tex 4785–4812); the
  provider (`Sec11_Relative/StageOrderOfChoices.lean`) proves it from the equation of the corrected
  partner and Lemma
  8.5.  The error of the terminal comparison does not occur: it is proved to be small at late
  visits (`Sat10Rel.RelFcGeoL.at`), and Lemma 11.6 on the flat experiment follows as before
  (`StageRelIn24.FcP'`). -/
  FcP : 2 ≤ I.G.V.N - 2 → ∀ i : Fin M.Kp,
    ∃ GM : Sat10Rel.GraphModel I Fm ((ℤ × M.𝒜p) × (stageCR P ν hνM hνC lab S (Rc.R hna Bst)).𝒜)
      (s + (I.G.V.N - 2) / 2) (Module.finrank ℝ I.G.V.K - s),
    ∀ jl : ℕ, jl₀ ≤ jl → ∃ (mm : ℕ)
      (_ : relGraphM₀Q (StageRelV6.En K.d) (StageRelV6.En K.d)
        (StageRelV6.En (K.d - RelPins.iPpin (I.G.V.N - 2) I.G.V.r)) (Λn := Λn) hc₂ hCk hC₁ hLl hε
          hεL ≤ mm) (ζ : ℝ) (_ : 0 < ζ),
      ∃ F : Sat10Rel.RelFcGeoL I Fm RW BL s P hd
        (stageMeas_ac ν hνM) (ae_stageMeas_of_ae ν hνC) (Rc.R hna Bst) Rf c Cz h Λn lamG ε Dl
        C₁ c₂ Ck L mm (max Rc.j₀ jl) (patchHs (M.ιp i) (M.Hcp i)) (M.v i)
        (M.measurable_v (fun _ => measurable_const) i) (M.κp i) (cubeP i) (PB i).gl (εFp i)
        (Rel24.PhiR (fun j => (stageCR P ν hνM hνC lab S (Rc.R hna Bst)).ι j ⁻¹'
          (stageCR P ν hνM hνC lab S (Rc.R hna Bst)).Rt) (M.Φp i)) (Rel24.BadR Bad) GM ζ (HL.ofEq
              hΛn) (HA.ofEq hΛn) HU PS χ HS
        (one_le_r_of_relStab_ne I ν lab S hSK Fact.out) hnP hPSm hPSi VP, F.Term
  /-- (G + D + C) **the inputs of Lemma 11.6 for each patch in rank one** (`N = 2`, i.e. `n = 0`:
  "For `n = 0` one has `V = D + Q`, so that `[𝖡_a x]_{V/D}` is already `O(ζ)`, and there is only a
  strip test", tex 4880–4881; Remark "Rank one", tex 4953–4957): the same order of choices as
  `FcP`, with the data `Sat10Rel.RelFcGeo0` of the retained rows (`Sat7Rel.RelFcIn0T`, asked before
  at small error levels, is constructed: `Sat10Rel.RelFcGeo0.at`). -/
  FcP0 : ∀ hN : I.G.V.N = 2, ∀ i : Fin M.Kp,
    ∃ GM : Sat10Rel.GraphModel I Fm ((ℤ × M.𝒜p) × (stageCR P ν hνM hνC lab S (Rc.R hna Bst)).𝒜)
      (s + (I.G.V.N - 2) / 2) (Module.finrank ℝ I.G.V.K - s),
    ∀ jl : ℕ, jl₀ ≤ jl → ∃ (mm : ℕ)
      (_ : relGraphM₀Q (StageRelV6.En K.d) (StageRelV6.En K.d)
        (StageRelV6.En (K.d - RelPins.iPpin (I.G.V.N - 2) I.G.V.r)) (Λn := Λn) hc₂ hCk hC₁ hLl hε
          hεL ≤ mm) (ζ : ℝ) (_ : 0 < ζ),
      ∃ F : Sat10Rel.RelFcGeo0 I Fm P hd hN
        (Sat7Rel.dim_rankOne hp hN)
        (stageMeas_ac ν hνM) (ae_stageMeas_of_ae ν hνC) (Rc.R hna Bst) Rf c Cz h Dl
        C₁ c₂ Ck mm (max Rc.j₀ jl) (patchHs (M.ιp i) (M.Hcp i)) (M.v i)
        (M.measurable_v (fun _ => measurable_const) i) (M.κp i) (cubeP i) (PB i).gl (εFp i)
        (Rel24.PhiR (fun j => (stageCR P ν hνM hνC lab S (Rc.R hna Bst)).ι j ⁻¹'
          (stageCR P ν hνM hνC lab S (Rc.R hna Bst)).Rt) (M.Φp i)) (Rel24.BadR Bad) GM ζ, F.Term
  /-- (C) in rank one the loss constant of the abstract test is chosen `≥ 1` (the paper's
  `D_loss ∈ (1, 2)`, tex 4697) -/
  hDl0 : ¬ 2 ≤ I.G.V.N - 2 → 1 ≤ Dl
  /-- (order of choices) the shares of all patches together are below the budget. the factor
`∑ C_dom` (it depends on the patches) multiplies the partner loss `ε_R` only. The order that this
field encodes: compact restriction of the sources (`ε_G`, `ε_K`), then the patches (`ε_unc`,
`C_dom`), then the retention of the partners (`Bad`, `ε_R` small relative to `∑ C_dom`; tex
4056–4057, 3359–3363), then the constants of Lemma 11.6 -/
  hbud : ((Rc.R hna Bst).ηq + (Rc.R hna Bst).εG) + εb + εK + εunc + (∑ i, (PB i).Cdom) * εR +
      ∑ i, εFp i <
    ENNReal.ofReal bud
  /-- **The grid on the skeleton with the selected patch in the message** (`relSkel21`, chart grid
`relGrid21`), with the near tests asked at the transverse partners in the success set of the
patches, the transversality asked for almost every successful partner of the kernel, and **the row
frames only at retained good candidates** (tex 3716–3723); at every late start `jl ≥ jl₀`, on the
skeleton with the defined good visits `Gb7` (threshold `K_J e^{-C_m}`, rate `lamB`), with
`Sat6Inc.IncPinnedJ` (with one measure for all visits the inputs are false; no `hJac`) and the row
frames (the Jacobian on the radical frames compared with the Jacobian of the block on the plaque
plane); **asked for the retention `Bad` and for the compact restriction `Kr`, `Gs` of the stage
only** -/
  hgrid : ∀ jl : ℕ, jl₀ ≤ jl →
      ∃ (Gp : ChartGridPin (relSkel21 I P ν hνM hνC lab hL S hS (Rc.R hna Bst) cell hcell (fun _ _
          _ _ => ())
          (fun _ _ _ _ _ => Rc.bin_eq hna Bst _ _) hd hE
        (relObjS I P ν hνM hνC lab S (Rc.R hna Bst) hd s Rf c Cz) h
          (relObjS_hOK I P ν hνM hνC lab S (Rc.R hna Bst) hd s Rf c Cz hRf h) (mGb7 I.G P hd (K.KJ
              * Real.exp
            (-Cm)) lamB γ lamI εI Cret h jl) jl hKr hGs hBadm M (okRel I P ν hνM hνC lab S (Rc.R
                hna Bst) hd
              s Rf c Cz h fun i => (PB i).gl) (hokRel I P ν hνM hνC lab S (Rc.R hna Bst) hd s Rf c
                  Cz hRf h fun
                i => (PB i).hgl)) h) (hn
          : Gp.n = K.d * K.d) (Rn Cp : ℝ),
        0 ≤ Rn ∧
        RelKeyCount (relSkel21 I P ν hνM hνC lab hL S hS (Rc.R hna Bst) cell hcell (fun _ _ _ _ =>
            ())
          (fun _ _ _ _ _ => Rc.bin_eq hna Bst _ _) hd hE
        (relObjS I P ν hνM hνC lab S (Rc.R hna Bst) hd s Rf c Cz) h
          (relObjS_hOK I P ν hνM hνC lab S (Rc.R hna Bst) hd s Rf c Cz hRf h) (mGb7 I.G P hd (K.KJ
              * Real.exp
            (-Cm)) lamB γ lamI εI Cret h jl) jl hKr hGs hBadm M (okRel I P ν hνM hνC lab S (Rc.R
                hna Bst) hd
              s Rf c Cz h fun i => (PB i).gl) (hokRel I P ν hνM hνC lab S (Rc.R hna Bst) hd s Rf c
                  Cz hRf h fun
                i => (PB i).hgl))
          (relGrid21 I P ν hνM hνC lab hL S hS (Rc.R hna Bst) cell hcell (fun _ _ _ _ => ())
          (fun _ _ _ _ _ => Rc.bin_eq hna Bst _ _) hd hE
            (relObjS I P ν hνM hνC lab S (Rc.R hna Bst) hd s Rf c Cz) h
            (relObjS_hOK I P ν hνM hνC lab S (Rc.R hna Bst) hd s Rf c Cz hRf h)
            (mGb7 I.G P hd (K.KJ * Real.exp (-Cm)) lamB γ lamI εI Cret h jl) jl hKr hGs hBadm
            M (okRel I P ν hνM hνC lab S (Rc.R hna Bst) hd s Rf c Cz h fun i => (PB i).gl) (hokRel
                I P ν hνM hνC
              lab S (Rc.R hna Bst) hd s Rf c Cz hRf h fun i => (PB i).hgl) Gp) Cp ∧
        -- (G/D/C) only data of the retained sources; the bounds at the partners (`hH`,
        -- `hmain`, `hlip` of `NearTestsG`) are derived from the defined graph test
        -- (`NearSrc.toNearTestsG`)
        Nonempty (Sat7Rel.NearSrc (relSkel21 I P ν hνM hνC lab hL S hS (Rc.R hna Bst) cell hcell
            (fun _ _ _ _ => ())
          (fun _ _ _ _ _ => Rc.bin_eq hna Bst _ _) hd hE
        (relObjS I P ν hνM hνC lab S (Rc.R hna Bst) hd s Rf c Cz) h
          (relObjS_hOK I P ν hνM hνC lab S (Rc.R hna Bst) hd s Rf c Cz hRf h) (mGb7 I.G P hd (K.KJ
              * Real.exp
            (-Cm)) lamB γ lamI εI Cret h jl) jl hKr hGs hBadm M (okRel I P ν hνM hνC lab S (Rc.R
                hna Bst) hd
              s Rf c Cz h fun i => (PB i).gl) (hokRel I P ν hνM hνC lab S (Rc.R hna Bst) hd s Rf c
                  Cz hRf h fun
                i => (PB i).hgl))
          (relGrid21 I P ν hνM hνC lab hL S hS (Rc.R hna Bst) cell hcell (fun _ _ _ _ => ())
          (fun _ _ _ _ _ => Rc.bin_eq hna Bst _ _) hd hE
            (relObjS I P ν hνM hνC lab S (Rc.R hna Bst) hd s Rf c Cz) h
            (relObjS_hOK I P ν hνM hνC lab S (Rc.R hna Bst) hd s Rf c Cz hRf h)
            (mGb7 I.G P hd (K.KJ * Real.exp (-Cm)) lamB γ lamI εI Cret h jl) jl hKr hGs hBadm
            M (okRel I P ν hνM hνC lab S (Rc.R hna Bst) hd s Rf c Cz h fun i => (PB i).gl) (hokRel
                I P ν hνM hνC
              lab S (Rc.R hna Bst) hd s Rf c Cz hRf h fun i => (PB i).hgl) Gp) Rn
          (EplS I.G P hd) (projCoord hn)
          (fun _ j ω => coneMatK I.G P hd (PlaqueAtlasT.earlyPt P j ω).1)
          (fun _ j ω => srcCone I.G P j ω) (omK I.G hd) Cz (fun _ j _ => c * Real.exp (-(j : ℝ)))) ∧
        -- (D/G) **the partners drawn from the kernel of a retained message are transverse
        -- to the source plane** (they lie in the same cell of `D`, tex 4783–4788, 2864–2872);
        -- formerly asked for every label that passes the tests, although the defined graph test is
        -- passed by every non-transverse label; and
        -- they lie on complete components (Lemma 7.2 almost surely; at a label off them the plane
        -- is `0`)
        (∀ N ζ j msg, ∀ᵐ a ∂((relSkel21 I P ν hνM hνC lab hL S hS (Rc.R hna Bst) cell hcell (fun _
            _ _ _ => ())
          (fun _ _ _ _ _ => Rc.bin_eq hna Bst _ _) hd hE
        (relObjS I P ν hνM hνC lab S (Rc.R hna Bst) hd s Rf c Cz) h
          (relObjS_hOK I P ν hνM hνC lab S (Rc.R hna Bst) hd s Rf c Cz hRf h) (mGb7 I.G P hd (K.KJ
              * Real.exp
            (-Cm)) lamB γ lamI εI Cret h jl) jl hKr hGs hBadm M (okRel I P ν hνM hνC lab S (Rc.R
                hna Bst) hd
              s Rf c Cz h fun i => (PB i).gl) (hokRel I P ν hνM hνC lab S (Rc.R hna Bst) hd s Rf c
                  Cz hRf h fun
                i => (PB i).hgl)).κ N ζ j msg), ∀ ω,
          (ω ∈ (relSkel21 I P ν hνM hνC lab hL S hS (Rc.R hna Bst) cell hcell (fun _ _ _ _ => ())
          (fun _ _ _ _ _ => Rc.bin_eq hna Bst _ _) hd hE
        (relObjS I P ν hνM hνC lab S (Rc.R hna Bst) hd s Rf c Cz) h
          (relObjS_hOK I P ν hνM hνC lab S (Rc.R hna Bst) hd s Rf c Cz hRf h) (mGb7 I.G P hd (K.KJ
              * Real.exp
            (-Cm)) lamB γ lamI εI Cret h jl) jl hKr hGs hBadm M (okRel I P ν hνM hνC lab S (Rc.R
                hna Bst) hd
              s Rf c Cz h fun i => (PB i).gl) (hokRel I P ν hνM hνC lab S (Rc.R hna Bst) hd s Rf c
                  Cz hRf h fun
                i => (PB i).hgl)).Lab ζ ∩
            (relSkel21 I P ν hνM hνC lab hL S hS (Rc.R hna Bst) cell hcell (fun _ _ _ _ => ())
          (fun _ _ _ _ _ => Rc.bin_eq hna Bst _ _) hd hE
        (relObjS I P ν hνM hνC lab S (Rc.R hna Bst) hd s Rf c Cz) h
          (relObjS_hOK I P ν hνM hνC lab S (Rc.R hna Bst) hd s Rf c Cz hRf h) (mGb7 I.G P hd (K.KJ
              * Real.exp
            (-Cm)) lamB γ lamI εI Cret h jl) jl hKr hGs hBadm M (okRel I P ν hνM hνC lab S (Rc.R
                hna Bst) hd
              s Rf c Cz h fun i => (PB i).gl) (hokRel I P ν hνM hνC lab S (Rc.R hna Bst) hd s Rf c
                  Cz hRf h fun
                i => (PB i).hgl)).Ret N j ∩
            (relSkel21 I P ν hνM hνC lab hL S hS (Rc.R hna Bst) cell hcell (fun _ _ _ _ => ())
          (fun _ _ _ _ _ => Rc.bin_eq hna Bst _ _) hd hE
        (relObjS I P ν hνM hνC lab S (Rc.R hna Bst) hd s Rf c Cz) h
          (relObjS_hOK I P ν hνM hνC lab S (Rc.R hna Bst) hd s Rf c Cz hRf h) (mGb7 I.G P hd (K.KJ
              * Real.exp
            (-Cm)) lamB γ lamI εI Cret h jl) jl hKr hGs hBadm M (okRel I P ν hνM hνC lab S (Rc.R
                hna Bst) hd
              s Rf c Cz h fun i => (PB i).gl) (hokRel I P ν hνM hνC lab S (Rc.R hna Bst) hd s Rf c
                  Cz hRf h fun
                i => (PB i).hgl)).Ret N (j + h) ∧
            (relSkel21 I P ν hνM hνC lab hL S hS (Rc.R hna Bst) cell hcell (fun _ _ _ _ => ())
          (fun _ _ _ _ _ => Rc.bin_eq hna Bst _ _) hd hE
        (relObjS I P ν hνM hνC lab S (Rc.R hna Bst) hd s Rf c Cz) h
          (relObjS_hOK I P ν hνM hνC lab S (Rc.R hna Bst) hd s Rf c Cz hRf h) (mGb7 I.G P hd (K.KJ
              * Real.exp
            (-Cm)) lamB γ lamI εI Cret h jl) jl hKr hGs hBadm M (okRel I P ν hνM hνC lab S (Rc.R
                hna Bst) hd
              s Rf c Cz h fun i => (PB i).gl) (hokRel I P ν hνM hνC lab S (Rc.R hna Bst) hd s Rf c
                  Cz hRf h fun
                i => (PB i).hgl)).msg N j ω = msg) →
          a ∈ (relSkel21 I P ν hνM hνC lab hL S hS (Rc.R hna Bst) cell hcell (fun _ _ _ _ => ())
          (fun _ _ _ _ _ => Rc.bin_eq hna Bst _ _) hd hE
        (relObjS I P ν hνM hνC lab S (Rc.R hna Bst) hd s Rf c Cz) h
          (relObjS_hOK I P ν hνM hνC lab S (Rc.R hna Bst) hd s Rf c Cz hRf h) (mGb7 I.G P hd (K.KJ
              * Real.exp
            (-Cm)) lamB γ lamI εI Cret h jl) jl hKr hGs hBadm M (okRel I P ν hνM hνC lab S (Rc.R
                hna Bst) hd
              s Rf c Cz h fun i => (PB i).gl) (hokRel I P ν hνM hνC lab S (Rc.R hna Bst) hd s Rf c
                  Cz hRf h fun
                i => (PB i).hgl)).Suc N j ω →
          P.cmp a.2 ∈ I.G.completeC ∧
          IsUnit ((labFrame I.G P (PlaqueAtlasT.earlyPt P j ω).1).transpose *
            labFrame I.G P a).det) ∧
        (∀ N, Nonempty (Sat6Inc.IncPinnedJ
          (relSkel21 I P ν hνM hνC lab hL S hS (Rc.R hna Bst) cell hcell (fun _ _ _ _ => ())
          (fun _ _ _ _ _ => Rc.bin_eq hna Bst _ _) hd
          hE (relObjS I P ν hνM hνC lab S (Rc.R hna Bst) hd s Rf c Cz) h (relObjS_hOK I P ν hνM hνC
              lab S (Rc.R hna Bst) hd s
          Rf
          c Cz hRf h) (mGb7 I.G P hd (K.KJ * Real.exp (-Cm)) lamB γ lamI εI Cret h jl) jl hKr
            hGs hBadm M (okRel I P ν hνM hνC lab S (Rc.R hna Bst) hd s Rf c Cz h fun i => (PB i).gl)
              (hokRel I P ν
              hνM hνC lab S (Rc.R hna Bst) hd s Rf c Cz hRf h fun i => (PB i).hgl)) N Irt γ lamI
                (PlaqueAtlasT.earlyPt P)
          (Fstr I.G P) εI Cret)) ∧
        -- (G/D) the closeness of the source planes; that of their radicals (tex 4914–4917)
        -- is proved (`Sat9Rel.radical_gap`), and so is the comparison of the Jacobians on the
        -- radical and on the plane (tex 4921–4924, `Sat9Rel.jac_radical_le`)
        Nonempty (Sat9Rel.RelRowFramesG (relSkel21 I P ν hνM hνC lab hL S hS (Rc.R hna Bst) cell
            hcell (fun _ _ _ _ => ())
          (fun _ _ _ _ _ => Rc.bin_eq hna Bst _ _) hd hE
          (relObjS I P ν hνM hνC lab S (Rc.R hna Bst) hd s Rf c Cz) h (relObjS_hOK I P ν hνM hνC
              lab S (Rc.R hna Bst) hd s Rf
          c Cz hRf h) (mGb7 I.G P hd (K.KJ * Real.exp (-Cm)) lamB γ lamI εI Cret h jl) jl hKr
            hGs hBadm M (okRel I P ν hνM hνC lab S (Rc.R hna Bst) hd s Rf c Cz h fun i => (PB i).gl)
              (hokRel I P ν
              hνM hνC lab S (Rc.R hna Bst) hd s Rf c Cz hRf h fun i => (PB i).hgl)) h (tauRel h)
          (fun a => rowCast I.G hd (labRow I.G P a))
          (fun _ j ω => Rf ((stageCR P ν hνM hνC lab S (Rc.R hna Bst)).ι j ω).1)
          (retGood (relSkel21 I P ν hνM hνC lab hL S hS (Rc.R hna Bst) cell hcell (fun _ _ _ _ =>
              ())
          (fun _ _ _ _ _ => Rc.bin_eq hna Bst _ _) hd hE
            (relObjS I P ν hνM hνC lab S (Rc.R hna Bst) hd s Rf c Cz) h
            (relObjS_hOK I P ν hνM hνC lab S (Rc.R hna Bst) hd s Rf c Cz hRf h)
            (mGb7 I.G P hd (K.KJ * Real.exp (-Cm)) lamB γ lamI εI Cret h jl) jl hKr hGs hBadm
            M (okRel I P ν hνM hνC lab S (Rc.R hna Bst) hd s Rf c Cz h fun i => (PB i).gl) (hokRel
                I P ν hνM hνC
              lab S (Rc.R hna Bst) hd s Rf c Cz hRf h fun i => (PB i).hgl)) h
            (fun _ j ω => ω ∈ (stageCR P ν hνM hνC lab S (Rc.R hna Bst)).Hs j ∧
              ω ∈ Gb7 I.G P hd (K.KJ * Real.exp (-Cm)) lamB γ lamI εI Cret h jl j ∧ jl ≤ j))
          Cm (omK I.G hd) (EplS I.G P hd)
          (fun _ j ω => coneMatK I.G P hd (PlaqueAtlasT.earlyPt P j ω).1 *ᵥ srcCone I.G P j ω)) ∧
        4 * Gp.n + 2 * K.d ≤ K.B ∧ Gp.Bk + 2 * Gp.nI ≤ K.B ∧
        Gp.Ckl * (2 * Gp.Rg + 2) ^ Gp.n *
          (2 ^ K.d * (2 * (K.C₀ + K.C * K.a₀) / K.a₀) ^ K.d * Gp.Cj ^ K.d) ≤ K.Cgap ∧
        Cp * (2 * (Rn + 1) + 2) ^ Gp.n ≤ K.Crest

attribute [instance] StageRelIn24.c𝒞 StageRelIn24.m𝒞 StageRelIn24.s𝒞 StageRelIn24.sb𝒜p

end RelBuilder24

section Derived24

variable {I : StratumInputs 𝔐 μ} {Fm : I.RelModelIn}
  {Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)} {p : ℕ}
  {P : PlaqueAtlas I.G Wf p} {ν : Measure (unitAreaLocus A)} [IsFiniteMeasure ν]
  {hνM : ν (μ.support)ᶜ = 0}
  {hνC : ∀ᵐ x ∂ν, ∀ q : I.G.Mt, I.G.pr q = x → I.G.comp q ∈ I.G.completeC}
  {lab : unitAreaLocus A → Measure (unitAreaLocus A)} {hL : LabelData ν lab}
  {S : Set (Measure (unitAreaLocus A))} {hS : MeasurableSet S} [Fact (ν (lab ⁻¹' S) ≠ 0)]
  {E : Set (unitAreaLocus A)} {K : DiscreteConstants} {Irt lamI lamJ γ bud : ℝ} {h s : ℕ}
  {εb : ℝ≥0∞} {εI Cret lamB Cm : ℝ}
  {RW : RelWalk I.G} {ΛR : ℝ} {HL : L114 RW ΛR}
  {BL : BaseLaw RW} {HA : RelTailsUp I.G.relCocycle (backwardClass BL.ρ) ΛR}
  {HU : ShearTailU I.G BL.ρ} {nP : ℕ}
  {PS : unitAreaLocus A → Matrix (Fin (I.G.V.N - 2)) (Fin nP) ℝ} {χ : ℝ}
  {HS : RelPrefixTail I.G PS BL.ρ χ} {hSK : S ⊆ {η | ¬ I.relStab η = I.G.V.K}}
  {hSs : ∀ η ∈ S, Module.finrank ℝ (I.relStab η) = s}
  {hnP : nP = (I.G.V.N - 2) / 2}
  {hPSm : Measurable PS} {hPSi : ∀ x, Function.Injective (PS x).mulVec}
  {VP : Sat8Rel.VisitPrem RW BL PS}
  {hna : Sat7Rel.SecNoAtom P (stageMeas ν lab S)} {hp : p = 1 + s + (I.G.V.N - 2) / 2}

/-- the chart record of the stage -/
noncomputable abbrev StageRelIn24.R
    (T : StageRelIn24 I Fm P ν hνM hνC lab hL S hS E K Irt lamI lamJ γ bud h s εb εI Cret lamB Cm
      RW ΛR HL BL HA HU PS χ HS hSK hSs hnP hPSm hPSi VP hna hp) :
    ChartRestV2 P (stageMeas ν lab S) (W0 A) T.Bst :=
  T.Rc.R hna T.Bst

/-- the dimension of the section cube is `pc + 1 = p` -/
abbrev StageRelIn24.pc
    (_T : StageRelIn24 I Fm P ν hνM hνC lab hL S hS E K Irt lamI lamJ γ bud h s εb εI Cret lamB Cm
      RW ΛR HL BL HA HU PS χ HS hSK hSs hnP hPSm hPSi VP hna hp) : ℕ :=
  s + (I.G.V.N - 2) / 2

/-- the bins of the record: there is one -/
abbrev StageRelIn24.binOf
    (T : StageRelIn24 I Fm P ν hνM hνC lab hL S hS E K Irt lamI lamJ γ bud h s εb εI Cret lamB Cm
      RW ΛR HL BL HA HU PS χ HS hSK hSs hnP hPSm hPSi VP hna hp) :
    ℕ → ℕ → unitAreaLocus A → ℤ × T.𝒞 → T.R.𝒲 :=
  fun _ _ _ _ => ()

theorem StageRelIn24.hbin
    (T : StageRelIn24 I Fm P ν hνM hνC lab hL S hS E K Irt lamI lamJ γ bud h s εb εI Cret lamB Cm
      RW ΛR HL BL HA HU PS χ HS hSK hSs hnP hPSm hPSi VP hna hp) (N j : ℕ) (ζ : unitAreaLocus A) :
    ∀ ω ∈ {w | lab w = lab ζ} ∩ (stageCR P ν hνM hνC lab S T.R).Hs j,
      T.binOf N j ζ (msgS (stageCR P ν hνM hνC lab S T.R) T.cell N j ω) =
        (stageCR P ν hνM hνC lab S T.R).ψ N j ((stageCR P ν hνM hνC lab S T.R).mj N j ω)
          ((stageCR P ν hνM hνC lab S T.R).ι j ω).1 :=
  fun _ _ => T.Rc.bin_eq hna T.Bst _ _

/-- **The forecasts (11.6) of the patches** (D; the fields `OKp`): the defined forecasts of
`relObjS` at the source, read through the patch label maps -/
noncomputable abbrev StageRelIn24.OKp
    (T : StageRelIn24 I Fm P ν hνM hνC lab hL S hS E K Irt lamI lamJ γ bud h s εb εI Cret lamB Cm
      RW ΛR HL BL HA HU PS χ HS hSK hSs hnP hPSm hPSi VP hna hp) :
    Fin T.M.Kp → ℕ → (ℤ × T.M.𝒜p) × (ℕ × P.𝒜) → Prop :=
  okRel I P ν hνM hνC lab S T.R T.hd s T.Rf T.c T.Cz h fun i => (T.PB i).gl

/-- the graph forecasts (11.6) of the patches (D) -/
noncomputable abbrev StageRelIn24.GOKp
    (T : StageRelIn24 I Fm P ν hνM hνC lab hL S hS E K Irt lamI lamJ γ bud h s εb εI Cret lamB Cm
      RW ΛR HL BL HA HU PS χ HS hSK hSs hnP hPSm hPSi VP hna hp) :
    Fin T.M.Kp → ℕ → (ℤ × T.M.𝒜p) × (ℕ × P.𝒜) → Prop :=
  patchTests ((relObjS I P ν hνM hνC lab S T.R T.hd s T.Rf T.c T.Cz).GOK h) fun i => (T.PB i).gl

theorem StageRelIn24.hOKp
    (T : StageRelIn24 I Fm P ν hνM hνC lab hL S hS E K Irt lamI lamJ γ bud h s εb εI Cret lamB Cm
      RW ΛR HL BL HA HU PS χ HS hSK hSs hnP hPSm hPSi VP hna hp) :
    ∀ i j, MeasurableSet {l | T.OKp i j l} :=
  hokRel I P ν hνM hνC lab S T.R T.hd s T.Rf T.c T.Cz T.hRf h fun i => (T.PB i).hgl

theorem StageRelIn24.hGOKp
    (T : StageRelIn24 I Fm P ν hνM hνC lab hL S hS E K Irt lamI lamJ γ bud h s εb εI Cret lamB Cm
      RW ΛR HL BL HA HU PS χ HS hSK hSs hnP hPSm hPSi VP hna hp) :
    ∀ i j, MeasurableSet {l | T.GOKp i j l} :=
  measurableSet_patchTests (fun j => relObj_measurableSet_GOK I.G P T.hd
    (stageMeas_ac ν hνM) (ae_stageMeas_of_ae ν hνC) T.R s T.Rf T.c T.Cz h j)
    fun i => (T.PB i).hgl

/-- the flatness of the patches for the revealed data (from `hflatU`) -/
theorem StageRelIn24.hflatP
    (T : StageRelIn24 I Fm P ν hνM hνC lab hL S hS E K Irt lamI lamJ γ bud h s εb εI Cret lamB Cm
      RW ΛR HL BL HA HU PS χ HS hSK hSs hnP hPSm hPSi VP hna hp) :
    ∀ (i : Fin T.M.Kp) N j,
      ((stageMeas ν lab S).restrict (patchHs (T.M.ιp i) (T.M.Hcp i) j)).map
        (fun ω => (T.M.v i N j ω, T.cubeP i j ω)) =
      (((stageMeas ν lab S).restrict (patchHs (T.M.ιp i) (T.M.Hcp i) j)).map
        (T.M.v i N j)).prod (volume.restrict (Icc (0 : Fin (T.pc + 1) → ℝ) 1)) :=
  fun i N j => by
    rw [v_W0 T.M i N j]
    exact flatLaw_zero (T.M.hιp i j).fst (T.hcubeP i j) (T.hflatU i j)

/-- **The space of the abstract test of Lemma 11.6 is not zero** (derived): `dim V = N + r`
(`StratumInputs.dV_eq`), `N ≥ 2` (`StratumInputs.two_le_N`: the tautological plane, at a point
of the cover over a point of the stage) and `r ≥ 1` (the alternative `S ≠ K`,
`one_le_r_of_relStab_ne`), so `dim V - (d₀ + 1) = N - 1 - ⌊(N - 2)/2⌋ ≥ 1`; in rank one
(`N = 2`) it is `(r + 2) - (r + 1) = 1`.  Used for the unit vector of the scalar test in the
rank-one branch of `FcP'`. -/
theorem StageRelIn24.pos_testDim
    (T : StageRelIn24 I Fm P ν hνM hνC lab hL S hS E K Irt lamI lamJ γ bud h s εb εI Cret lamB Cm
      RW ΛR HL BL HA HU PS χ HS hSK hSs hnP hPSm hPSi VP hna hp) :
    0 < K.d - RelPins.iPpin (I.G.V.N - 2) I.G.V.r := by
  obtain ⟨x, -⟩ := nonempty_of_measure_ne_zero (Fact.out : ν (lab ⁻¹' S) ≠ 0)
  have h2 := I.two_le_N (I.G.sec x)
  have hr := one_le_r_of_relStab_ne I ν lab S hSK Fact.out
  have hd := T.hd
  have hdV := I.dV_eq
  unfold RelPins.iPpin RelPins.qP
  omega

/-- the retained sources at the visit `j`; the forecasts of the patches are asked at these sources
only (`Rel24.PhiR`) -/
noncomputable abbrev StageRelIn24.srcR
    (T : StageRelIn24 I Fm P ν hνM hνC lab hL S hS E K Irt lamI lamJ γ bud h s εb εI Cret lamB Cm
      RW ΛR HL BL HA HU PS χ HS hSK hSs hnP hPSm hPSi VP hna hp) (j : ℕ) : Set (unitAreaLocus A) :=
  (stageCR P ν hνM hνC lab S T.R).ι j ⁻¹' (stageCR P ν hνM hνC lab S T.R).Rt

/-- **Lemmas 11.5, 11.6 on the flat experiment of each patch, derived** (for the retention of the
stage, with the test length chosen per patch): from the list model of the patch, the lists of Lemma
7.6 at a small error level where the forecast data exist (`RelDisp76.exists_level`: the data exist
at arbitrarily small levels, the lists at all small levels), and, when `2 ≤ N - 2` (`n ≥ 1`),
`RelFcInL.toFlatFcR` (`0 < dim Q` from the alternative, `relObjS_Qd_pos`, and `relObjS_vanish`); in
rank one (`¬ 2 ≤ N - 2`) `RelFcIn0.toFlatFcR` with the same last two facts (no Lemma 11.5). -/
theorem StageRelIn24.FcP'
    (T : StageRelIn24 I Fm P ν hνM hνC lab hL S hS E K Irt lamI lamJ γ bud h s εb εI Cret lamB Cm
      RW ΛR HL BL HA HU PS χ HS hSK hSs hnP hPSm hPSi VP hna hp)
    (hG : Sat7.ProperMod I.G) (jl : ℕ) (hjl : T.jl₀ ≤ jl) (i : Fin T.M.Kp) :
    ∃ (mm : ℕ) (_ : relGraphM₀Q (StageRelV6.En K.d) (StageRelV6.En K.d)
        (StageRelV6.En (K.d - RelPins.iPpin (I.G.V.N - 2) I.G.V.r)) (Λn := T.Λn) T.hc₂ T.hCk
          T.hC₁ T.hLl T.hε T.hεL ≤ mm)
      (F : FlatFcRB (StageRelV6.En K.d)
        (StageRelV6.En K.d) (StageRelV6.En (K.d - RelPins.iPpin (I.G.V.N - 2) I.G.V.r))
        T.Λn T.lamG T.ε T.Dl T.C₁ T.c₂ T.Ck T.L mm (stageMeas ν lab S)
        (fun _ j => patchHs (T.M.ιp i) (T.M.Hcp i) j) (T.M.v i)
        (T.M.measurable_v (fun _ => measurable_const) i)
        (T.M.κp i) T.pc (T.cubeP i) (T.OKp i) (T.GOKp i) (max T.R.j₀ jl)
        (Rel24.PhiR T.srcR (T.M.Φp i)) (Rel24.BadR T.Bad)),
      F.εret + (F.sG + F.sR) ≤ T.εFp i := by
  have hH : ∀ j, MeasurableSet (patchHs (T.M.ιp i) (T.M.Hcp i) j) := fun j => T.M.measurableSet_A j
      i
  have hκ : ∀ N j, IsMarkovKernel (T.M.κp i N j) := fun N j => inferInstance
  by_cases hN : 2 ≤ I.G.V.N - 2
  · obtain ⟨GM, hM⟩ := T.FcP hN i
    obtain ⟨mm, hmm, ζ, hζ, F₀, hTm⟩ := hM jl hjl
    set Dm := GM.model
    have hfr : ∃ᶠ e in Dm.model.toRelDisp76.l, _ :=
      (eventually_mem_nhdsWithin.mono fun e (he : e ∈ Ioi (0 : ℝ)) =>
        F₀.at (hκ := hκ) hG T.hc hTm he).frequently
    obtain ⟨e, ⟨F⟩, he, htb⟩ := Dm.model.toRelDisp76.exists_level_time hζ
      (hfr.mono fun e ⟨F⟩ => F.toRelFcInL (hκ := hκ) (by omega) hH (T.hcubeP i) T.hc T.hC₁ T.hc₂.le
          hζ.le)
    exact ⟨mm, hmm, F.toFlatFcR (hκ := hκ) hN he htb
      (relObjS_Qd_pos I P ν hνM hνC lab S T.R T.hd s T.Rf T.c T.Cz hSK hSs)
      (relObjS_vanish I P ν hνM hνC lab S T.R T.hd s T.Rf T.c T.Cz)⟩
  · -- rank one: no pencil test; the scalar test on a unit vector of the test space
    obtain ⟨x, -⟩ := nonempty_of_measure_ne_zero (Fact.out : ν (lab ⁻¹' S) ≠ 0)
    have hN2 : I.G.V.N = 2 := by
      have h2 := I.two_le_N (I.G.sec x)
      obtain ⟨k, hk⟩ := I.even_dimB
      omega
    obtain ⟨GM, hM⟩ := T.FcP0 hN2 i
    obtain ⟨mm, hmm, ζ, hζ, F₀, hTm⟩ := hM jl hjl
    set Dm := GM.model
    have hfr : ∃ᶠ e in Dm.model.toRelDisp76.l, _ :=
      (eventually_mem_nhdsWithin.mono fun e (he : e ∈ Ioi (0 : ℝ)) => F₀.at hG T.hc hTm
          he).frequently
    obtain ⟨e, ⟨F⟩, he, htb⟩ := Dm.model.toRelDisp76.exists_level_time hζ
      (hfr.mono fun e ⟨F⟩ => F.toRelFcIn0 (hκ := hκ) (by omega) hH (T.hcubeP i) T.hc T.hC₁ hζ.le)
    have hu : ‖(EuclideanSpace.single (⟨0, T.pos_testDim⟩ :
        Fin (K.d - RelPins.iPpin (I.G.V.N - 2) I.G.V.r)) (1 : ℝ))‖ = 1 := by simp
    exact ⟨mm, hmm, F.toFlatFcR _ hu T.Λn T.lamG T.ε T.L T.hc₂.le T.hC₁ (T.hDl0 hN) T.hε he htb
      (relObjS_Qd_pos I P ν hνM hνC lab S T.R T.hd s T.Rf T.c T.Cz hSK hSs)
      (relObjS_vanish I P ν hνM hνC lab S T.R T.hd s T.Rf T.c T.Cz)⟩

/-- **The row forecast (11.6) of a patch is the row forecast of the source**: the row forecast of
`relObjS` at the data value read with global labels, the source label from `hglS`, and the plaque
row of a good source is its actual second row (`labRow_earlyPt_of_good`): "With `y'` the fixed
partner row, the row estimate gives `dist(y_i, y' + R) ≪ e^{-12h} + cd`". -/
theorem StageRelIn24.hrowP
    (T : StageRelIn24 I Fm P ν hνM hνC lab hL S hS E K Irt lamI lamJ γ bud h s εb εI Cret lamB Cm
      RW ΛR HL BL HA HU PS χ HS hSK hSs hnP hPSm hPSi VP hna hp) :
    ∀ (i : Fin T.M.Kp) N j ω (a : ℕ × P.𝒜), ω ∈ goodAt I.G j →
      ω ∈ patchHs (T.M.ιp i) (T.M.Hcp i) j →
      okRel I P ν hνM hνC lab S T.R T.hd s T.Rf T.c T.Cz h (fun i => (T.PB i).gl) i j
        (T.M.v i N j ω, a) →
      ∃ c' : Fin K.m → ℝ, eucl (rowCast I.G T.hd (labRow I.G P a) -
        rowCast I.G T.hd (rows I.G j ω).2 -
        T.Rf ((stageCR P ν hνM hνC lab S T.R).ι j ω).1 *ᵥ c') ≤ tauRel h := by
  intro i N j ω a hg hω hok
  obtain ⟨c', hc⟩ := hok.2
  refine ⟨c', ?_⟩
  have e1 : (T.PB i).gl (T.M.ιp i j ω).1 = ((stageCR P ν hνM hνC lab S T.R).ι j ω).1 :=
    T.hglS i j ω hω
  have e2 : labRow I.G P ((stageCR P ν hνM hνC lab S T.R).ι j ω).1 = (rows I.G j ω).2 :=
    labRow_earlyPt_of_good I.G P hg
  change eucl (rowCast I.G T.hd (labRow I.G P a) -
    rowCast I.G T.hd (labRow I.G P ((T.PB i).gl (T.M.ιp i j ω).1)) -
    T.Rf ((T.PB i).gl (T.M.ιp i j ω).1) *ᵥ c') ≤ tauRel h at hc
  rw [e1, e2] at hc
  exact hc

/-- **The rank-one form of a successful partner of a patch**: the graph forecast of `relObjS` at
the data value read with global labels is the graph forecast at the source label (`hglS`), and at a
complete transverse source it gives the rank-one approximation of the graph increment
(`StageGraphObjs.relObj_rankOne`; the completeness of the source plaque from the good locus,
`cmp_earlyPt_of_good`). -/
theorem StageRelIn24.hrankP
    (T : StageRelIn24 I Fm P ν hνM hνC lab hL S hS E K Irt lamI lamJ γ bud h s εb εI Cret lamB Cm
      RW ΛR HL BL HA HU PS χ HS hSK hSs hnP hPSm hPSi VP hna hp) :
    ∀ (i : Fin T.M.Kp) N j ω (a : ℕ × P.𝒜), ω ∈ (stageCR P ν hνM hνC lab S T.R).Hs j →
      ω ∈ goodAt I.G j → ω ∈ patchHs (T.M.ιp i) (T.M.Hcp i) j →
      okRel I P ν hνM hνC lab S T.R T.hd s T.Rf T.c T.Cz h (fun i => (T.PB i).gl) i j
        (T.M.v i N j ω, a) →
      IsUnit ((labFrame I.G P (PlaqueAtlasT.earlyPt P j ω).1).transpose *
        labFrame I.G P a).det →
      ∃ v : Fin K.d → ℝ, ∀ cc, eucl (gIncK I.G P T.hd (PlaqueAtlasT.earlyPt P j ω).1 a *ᵥ cc -
        ((coneMatK I.G P T.hd (PlaqueAtlasT.earlyPt P j ω).1 *ᵥ cc) ⬝ᵥ
          omK I.G T.hd *ᵥ rowCast I.G T.hd (labRow I.G P (PlaqueAtlasT.earlyPt P j ω).1)) • v) ≤
        tauRel h * (T.c * Real.exp (-(j : ℝ))) *
          eucl (coneMatK I.G P T.hd (PlaqueAtlasT.earlyPt P j ω).1 *ᵥ cc) := by
  intro i N j ω a _ hg hω hok htr
  have e1 : (T.PB i).gl (T.M.ιp i j ω).1 = (PlaqueAtlasT.earlyPt P j ω).1 := T.hglS i j ω hω
  have h1 : (relObjS I P ν hνM hνC lab S T.R T.hd s T.Rf T.c T.Cz).GOK h j
      (((T.M.v i N j ω).1, (T.PB i).gl (T.M.ιp i j ω).1), a) := hok.1
  rw [e1] at h1
  exact relObj_rankOne (w := (((T.M.v i N j ω).1, (PlaqueAtlasT.earlyPt P j ω).1), a)) I.G P T.hd
    (stageMeas_ac ν hνM) (ae_stageMeas_of_ae ν hνC) T.R s T.Rf T.c T.Cz
    (cmp_earlyPt_of_good I.G P hg) htr h1

/-- **The rank-one form of a successful partner of a patch, with its coefficient in the kernel**
(as `hrankP`, from `Sat7Rel.relObj_rankOneQ`) -/
theorem StageRelIn24.hrankQ
    (T : StageRelIn24 I Fm P ν hνM hνC lab hL S hS E K Irt lamI lamJ γ bud h s εb εI Cret lamB Cm
      RW ΛR HL BL HA HU PS χ HS hSK hSs hnP hPSm hPSi VP hna hp)
    (i : Fin T.M.Kp) (N j : ℕ) (ω : unitAreaLocus A) (a : ℕ × P.𝒜)
    (hg : ω ∈ goodAt I.G j) (hω : ω ∈ patchHs (T.M.ιp i) (T.M.Hcp i) j)
    (hok : okRel I P ν hνM hνC lab S T.R T.hd s T.Rf T.c T.Cz h (fun i => (T.PB i).gl) i j
        (T.M.v i N j ω, a))
    (htr : IsUnit ((labFrame I.G P (PlaqueAtlasT.earlyPt P j ω).1).transpose *
        labFrame I.G P a).det) :
    ∃ z ∈ I.G.V.K.map (rowCastL I.G T.hd).toLinearMap, ∃ u ∈ EplS I.G P T.hd N j ω,
      eucl z ≤ T.Cz * (T.c * Real.exp (-(j : ℝ))) ∧ eucl (z - u) ≤ eucl z ∧
      ∀ cc, eucl (gIncK I.G P T.hd (PlaqueAtlasT.earlyPt P j ω).1 a *ᵥ cc -
        ((coneMatK I.G P T.hd (PlaqueAtlasT.earlyPt P j ω).1 *ᵥ cc) ⬝ᵥ
          omK I.G T.hd *ᵥ rowCast I.G T.hd (labRow I.G P (PlaqueAtlasT.earlyPt P j ω).1)) •
            (z - u)) ≤
        tauRel h * (T.c * Real.exp (-(j : ℝ))) *
          eucl (coneMatK I.G P T.hd (PlaqueAtlasT.earlyPt P j ω).1 *ᵥ cc) := by
  have e1 : (T.PB i).gl (T.M.ιp i j ω).1 = (PlaqueAtlasT.earlyPt P j ω).1 := T.hglS i j ω hω
  have h1 : (relObjS I P ν hνM hνC lab S T.R T.hd s T.Rf T.c T.Cz).GOK h j
      (((T.M.v i N j ω).1, (T.PB i).gl (T.M.ιp i j ω).1), a) := hok.1
  rw [e1] at h1
  exact Sat7Rel.relObj_rankOneQ
    (w := (((T.M.v i N j ω).1, (PlaqueAtlasT.earlyPt P j ω).1), a)) I.G P T.hd
    (stageMeas_ac ν hνM) (ae_stageMeas_of_ae ν hνC) T.R s T.Rf T.c T.Cz
    (cmp_earlyPt_of_good I.G P hg) htr h1

/-- **Lemma 8.5 for the patch `i`** (from the branch data `PB i`, `PatchBranch.hdom`). -/
theorem StageRelIn24.hdomP
    (T : StageRelIn24 I Fm P ν hνM hνC lab hL S hS E K Irt lamI lamJ γ bud h s εb εI Cret lamB Cm
      RW ΛR HL BL HA HU PS χ HS hSK hSs hnP hPSm hPSi VP hna hp) (i : Fin T.M.Kp) (N j : ℕ)
    (hj : (stageCR P ν hνM hνC lab S T.R).j₀ ≤ j)
    (u : unitAreaLocus A → ℝ) (hu : Measurable u) (hu01 : ∀ ω, u ω ∈ Icc (0 : ℝ) 1)
    (huH : ∀ ω, u ω ≤ (patchHs (T.M.ιp i) (T.M.Hcp i) j ∩
      (stageCR P ν hνM hνC lab S T.R).ι j ⁻¹' (stageCR P ν hνM hνC lab S T.R).Rt).indicator 1 ω) :
    (experiment (stageMeas ν lab S) u (T.M.v i N j)
      (T.M.measurable_v (fun _ => measurable_const) i N j) (T.M.κp i N j)).map (T.M.Φp i N j) ≤
      (T.PB i).Cdom • (stageMeas ν lab S).map ((stageCR P ν hνM hνC lab S T.R).ι j) :=
  (T.PB i).hdom (T.M.hιp i) (T.M.hHcp i) (T.hθpm i) (T.hθp i) (fun _ => measurable_const)
    (fun j => (stageCR P ν hνM hνC lab S T.R).hι j
      (stageCR P ν hνM hνC lab S T.R).measurableSet_Rt)
    (fun j ω hω => (((stageCR P ν hνM hνC lab S T.R).mem_Rt_iff
      ((stageCR P ν hνM hνC lab S T.R).htmι j ω)).1 hω).1)
    (stageCR P ν hνM hνC lab S T.R).hι (T.M.hΦp i) hj hu hu01 huH _

/-- the near data asked on a set `Sc` that contains, for each message, almost every successful
partner of the kernel -/
noncomputable def nearPinned_of_ae {K : DiscreteConstants} {p₀ : ℝ} {S : Skeleton K p₀} {h : ℕ}
    {G : ChartGrid S h} {Rn : ℝ} {Epl : ℕ → ℕ → S.X → Submodule ℝ (Fin K.d → ℝ)}
    {Ppl : S.Pt → Submodule ℝ (Fin K.d → ℝ)} {zc : Submodule ℝ (Fin K.d → ℝ) → Fin G.n → ℝ}
    {Sc : ℕ → ℕ → S.X → Set S.Pt} (Dn : NearPinned S G Rn Epl Ppl zc Sc)
    (hae : ∀ N ζ j msg, ∀ᵐ a ∂(S.κ N ζ j msg), ∀ ω,
      (ω ∈ S.Lab ζ ∩ S.Ret N j ∩ S.Ret N (j + h) ∧ S.msg N j ω = msg) →
      a ∈ S.Suc N j ω → a ∈ Sc N j ω) :
    NearPinned S G Rn Epl Ppl zc fun N j ω => S.Suc N j ω where
  Lz := Dn.Lz
  hz := Dn.hz
  h96 := fun N ζ j msg => by
    filter_upwards [Dn.h96 N ζ j msg, hae N ζ j msg] with a ha hb ω hω hs
    exact ha ω hω (hb ω hω hs)

/-- the source loss of a restriction to a measurable set is the mass of its complement -/
theorem lintegral_one_sub_indicator_le {Ω : Type} [MeasurableSpace Ω] (ρ : Measure Ω)
    (E : Set Ω) {G : Set Ω} (hG : MeasurableSet G) :
    ∫⁻ ω in E, ENNReal.ofReal (1 - G.indicator (fun _ => (1 : ℝ)) ω) ∂ρ ≤ ρ Gᶜ := by
  have hpt : ∀ ω, ENNReal.ofReal (1 - G.indicator (fun _ => (1 : ℝ)) ω) =
      Gᶜ.indicator 1 ω := fun ω => by
    by_cases hω : ω ∈ G
    · rw [indicator_of_mem hω, indicator_of_notMem (by simpa using hω)]; simp
    · rw [indicator_of_notMem hω, indicator_of_mem (show ω ∈ Gᶜ from hω)]; simp
  simp_rw [hpt]
  rw [lintegral_indicator_one hG.compl]
  exact Measure.restrict_apply_le _ _

/-- the pinned relative skeleton of a retention at the late start `jl` -/
noncomputable abbrev StageRelIn24.Sk0
    (T : StageRelIn24 I Fm P ν hνM hνC lab hL S hS E K Irt lamI lamJ γ bud h s εb εI Cret lamB Cm
      RW ΛR HL BL HA HU PS χ HS hSK hSs hnP hPSm hPSi VP hna hp) (jl : ℕ)
    {Bad : Set ((ℕ × P.𝒜) × (Fin p → ℝ))} (hBad : MeasurableSet Bad) :
    Skeleton K (stageMeas ν lab S E).toReal :=
  relSkel I P ν hνM hνC lab hL S hS T.R T.cell T.hcell T.binOf T.hbin T.hd T.hE
    (relObjS I P ν hνM hνC lab S T.R T.hd s T.Rf T.c T.Cz) h
    (relObjS_hOK I P ν hνM hνC lab S T.R T.hd s T.Rf T.c T.Cz T.hRf h)
    (mGb7 I.G P T.hd (K.KJ * Real.exp (-Cm)) lamB γ lamI εI Cret h jl) jl T.hKr T.hGs hBad

/-- the skeleton `relSkel21` of a retention at the late start `jl` -/
noncomputable abbrev StageRelIn24.Sk
    (T : StageRelIn24 I Fm P ν hνM hνC lab hL S hS E K Irt lamI lamJ γ bud h s εb εI Cret lamB Cm
      RW ΛR HL BL HA HU PS χ HS hSK hSs hnP hPSm hPSi VP hna hp) (jl : ℕ)
    {Bad : Set ((ℕ × P.𝒜) × (Fin p → ℝ))} (hBad : MeasurableSet Bad) :
    Skeleton K (stageMeas ν lab S E).toReal :=
  relSkel21 I P ν hνM hνC lab hL S hS T.R T.cell T.hcell T.binOf T.hbin T.hd T.hE
    (relObjS I P ν hνM hνC lab S T.R T.hd s T.Rf T.c T.Cz) h
    (relObjS_hOK I P ν hνM hνC lab S T.R T.hd s T.Rf T.c T.Cz T.hRf h)
    (mGb7 I.G P T.hd (K.KJ * Real.exp (-Cm)) lamB γ lamI εI Cret h jl) jl T.hKr T.hGs hBad
    T.M T.OKp T.hOKp

/-- the retained sources satisfy the growth restriction of the builder -/
theorem StageRelIn24.mem_Gs_of_mem_Ret
    (T : StageRelIn24 I Fm P ν hνM hνC lab hL S hS E K Irt lamI lamJ γ bud h s εb εI Cret lamB Cm
      RW ΛR HL BL HA HU PS χ HS hSK hSs hnP hPSm hPSi VP hna hp) (jl : ℕ) {N j : ℕ}
    {ω : unitAreaLocus A} (hω : ω ∈ (T.Sk jl T.hBadm).Ret N j) : ω ∈ T.Gs := by
  have h1 : 0 < (stageCR P ν hνM hνC lab S T.R).uOf
      (T.Kr ∩ StageLossV4.ChartsR.Kg (stageCR P ν hνM hνC lab S T.R)
        (Gb7 I.G P T.hd (K.KJ * Real.exp (-Cm)) lamB γ lamI εI Cret h jl) jl) T.Gs N j ω := hω.2
  by_contra hn
  have h2 := indicator_of_notMem (M := ℝ) (f := fun _ => 1)
    (show ω ∉ (stageCR P ν hνM hνC lab S T.R).ι j ⁻¹' (T.Kr ∩
      StageLossV4.ChartsR.Kg (stageCR P ν hνM hνC lab S T.R)
        (Gb7 I.G P T.hd (K.KJ * Real.exp (-Cm)) lamB γ lamI εI Cret h jl) jl ∩
      (stageCR P ν hνM hνC lab S T.R).Rt) ∩ T.Gs ∩ (stageCR P ν hνM hνC lab S T.R).Hs j
      from fun hm => hn hm.1.2)
  exact lt_irrefl _ (h1.trans_eq h2)

/-- **The flat patch experiments of a stage, combined** (`PatchCharts.PatchFlatLossR` for the
success indicator `s = ∑ᵢ uᵢ qᵢ` of `relSkel21`): one flat experiment per patch (`flatVisitOfRB`:
the hits, label and kernel of the patch, its flatness `hflatP i`, Lemma 8.5 from `hdomP i`, its
tests, Lemma 11.6 from `FcP' … i`, the retention of the earlier points from the partner retention
`T.hBadj`), the selection among overlaps (`hsel`), `hs_ge` by the definition of `s`, the source
loss (compact and growth restrictions `hsrc0`, good blocks `hGb`, early visits, retained bounds,
the mass hit by no patch `hunc`) and the budget (`hgap`). -/
theorem StageRelIn24.exists_patchFlatLoss
    (T : StageRelIn24 I Fm P ν hνM hνC lab hL S hS E K Irt lamI lamJ γ bud h s εb εI Cret lamB Cm
      RW ΛR HL BL HA HU PS χ HS hSK hSs hnP hPSm hPSi VP hna hp)
    (hG : Sat7.ProperMod I.G) (jl : ℕ) (hjl : T.jl₀ ≤ jl)
    {ε : ℝ≥0∞} (hε0 : 0 < ε)
    (hgap : ε + ((T.R.ηq + T.R.εG) + εb + T.εK + T.εunc +
      (∑ i, (T.PB i).Cdom) * T.εR + ∑ i, T.εFp i) < ENNReal.ofReal bud)
    (hGb : ∀ j, stageMeas ν lab S
      (Gb7 I.G P T.hd (K.KJ * Real.exp (-Cm)) lamB γ lamI εI Cret h jl j)ᶜ ≤ εb) :
    Nonempty (PatchFlatLossR (stageMeas ν lab S) E
      (T.M.sI (T.Sk0 jl T.hBadm).Ret T.OKp T.Bad) bud) := by
  classical
  choose mmF hmmF F hFs using T.FcP' hG jl hjl
  have hsrc0 : ∀ N : ℕ, ∑ j ∈ Finset.Icc 1 N, ∫⁻ ω in E, ENNReal.ofReal
      (1 - ((stageCR P ν hνM hνC lab S T.R).ι j ⁻¹' T.Kr ∩ T.Gs).indicator
        (fun _ => (1 : ℝ)) ω) ∂(stageMeas ν lab S) ≤ ∑ j ∈ Finset.Icc 1 N,
      stageMeas ν lab S ((stageCR P ν hνM hνC lab S T.R).ι j ⁻¹' T.Kr ∩ T.Gs)ᶜ := fun N =>
    Finset.sum_le_sum fun j _ => lintegral_one_sub_indicator_le _ E
      (((stageCR P ν hνM hνC lab S T.R).hι j T.hKr).inter T.hGs)
  have hKr' : MeasurableSet (T.Kr ∩ StageLossV4.ChartsR.Kg (stageCR P ν hνM hνC lab S T.R)
      (Gb7 I.G P T.hd (K.KJ * Real.exp (-Cm)) lamB γ lamI εI Cret h jl) jl) :=
    T.hKr.inter (ChartsR.measurableSet_Kg (stageCR P ν hνM hνC lab S T.R)
      (mGb7 I.G P T.hd (K.KJ * Real.exp (-Cm)) lamB γ lamI εI Cret h jl) jl)
  have hRetRt : ∀ N j, (T.Sk0 jl T.hBadm).Ret N j ⊆
      (stageCR P ν hνM hνC lab S T.R).ι j ⁻¹' (stageCR P ν hνM hνC lab S T.R).Rt :=
    fun N j ω hω => mem_Rt_of_uOf_pos (stageCR P ν hνM hνC lab S T.R) (N := N) (j := j)
      (K := T.Kr ∩ StageLossV4.ChartsR.Kg (stageCR P ν hνM hνC lab S T.R)
        (Gb7 I.G P T.hd (K.KJ * Real.exp (-Cm)) lamB γ lamI εI Cret h jl) jl)
      (G := T.Gs) hω.2
  have hsrcm : ∀ j, MeasurableSet (T.srcR j) := fun j =>
    (stageCR P ν hνM hνC lab S T.R).hι j (stageCR P ν hνM hνC lab S T.R).measurableSet_Rt
  refine ⟨{
    K := T.M.Kp
    j₀ := max T.R.j₀ jl
    N₀ := Finset.univ.sup fun i => (F i).N₀
    P := fun i => flatVisitOfRB T.hc₂ T.hCk T.hC₁ T.hLl T.hε T.hεL (hmmF i) (stageMeas ν lab S)
      (fun _ j => patchHs (T.M.ιp i) (T.M.Hcp i) j)
      (fun _ j => T.M.measurableSet_A j i)
      (fun N j => selInd (T.M.A j) ((T.Sk0 jl T.hBadm).Ret N j) i)
      (fun N j => measurable_selInd (T.M.measurableSet_A j) ((T.Sk0 jl T.hBadm).hRet N j) i)
      (fun N j ω => selInd_mem_Icc _ _ i ω) (fun N j ω => selInd_le_indicator _ _ i ω)
      (T.M.v i) (T.M.measurable_v (fun _ => measurable_const) i) (T.M.κp i)
      (T.OKp i) (T.GOKp i) (T.hOKp i) (T.hGOKp i)
      (fun j ω => ((stageCR P ν hνM hνC lab S T.R).ι j ω, True))
      (fun j => ((stageCR P ν hνM hνC lab S T.R).hι j).prodMk measurable_const)
      (Rel24.PhiR T.srcR (T.M.Φp i)) (Rel24.measurable_PhiR hsrcm (T.M.hΦp i))
      (Rel24.BadR T.Bad) (Rel24.measurableSet_BadR T.hBadm) (max T.R.j₀ jl) (T.PB i).Cdom
      (fun N j hj => Rel24.map_PhiR_le _
        (measurable_selInd (T.M.measurableSet_A j) ((T.Sk0 jl T.hBadm).hRet N j) i) _ _ _ hsrcm
        (T.M.hΦp i) (fun ω hω => (selInd_le_inter _ _ _ (hRetRt N j) i ω).trans (le_of_eq
          (indicator_of_notMem (by rintro ⟨-, hm⟩; exact hω hm) _)))
        ((stageCR P ν hνM hνC lab S T.R).hι j)
        (T.hdomP i N j (le_trans (le_max_left _ _) hj) _
        (measurable_selInd (T.M.measurableSet_A j) ((T.Sk0 jl T.hBadm).hRet N j) i)
        (fun ω => selInd_mem_Icc _ _ i ω)
        (fun ω => selInd_le_inter _ _ _ (hRetRt N j) i ω)))
      T.pc (T.cubeP i) (T.hcubeP i) (T.hflatP i) (F i) T.εR
      (T.hBadj.mono fun N hN => (Finset.sum_congr rfl fun j _ => Rel24.map_BadR _
        ((stageCR P ν hνM hνC lab S T.R).hι j) T.hBadm).trans_le hN)
      _ (Finset.le_sup (f := fun i => (F i).N₀) (Finset.mem_univ i))
    hsel := fun N j ω => sum_selInd_le_one _ _ ω
    hs_ge := fun N j ω _ => by
      refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
        (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono fun a ha => ?_))
        (selInd_mem_Icc _ _ i ω).1
      exact ⟨ha.1, (Rel24.notMem_BadR.1 ha.2).1⟩
    εsrc := ε + T.εK + ((T.R.ηq + T.R.εG) + εb) + T.εunc
    hsrc := ?_
    hbud := ?_ }⟩
  · -- the source loss: compact and growth restrictions, good blocks, early visits, retained
    -- set, and the mass hit by no patch
    obtain ⟨n₀, hn₀⟩ := ENNReal.exists_nat_mul_gt hε0.ne' (ENNReal.natCast_ne_top jl)
    obtain ⟨n₁, hn₁⟩ := eventually_atTop.1 (T.hunc.and T.hKrL)
    refine eventually_atTop.2 ⟨max n₀ n₁, fun N hN' => ?_⟩
    have hN : n₀ ≤ N := (le_max_left _ _).trans hN'
    have hN1 : n₁ ≤ N := (le_max_right _ _).trans hN'
    have hjlN : (jl : ℝ≥0∞) ≤ N * ε := hn₀.le.trans (by gcongr)
    have hKgj : ∀ j, stageMeas ν lab S ((stageCR P ν hνM hνC lab S T.R).ι j ⁻¹'
        (StageLossV4.ChartsR.Kg (stageCR P ν hνM hνC lab S T.R)
          (Gb7 I.G P T.hd (K.KJ * Real.exp (-Cm)) lamB γ lamI εI Cret h jl) jl)ᶜ) ≤
        εb + (if j < jl then 1 else 0) := fun j => by
      split_ifs with hj
      · exact (prob_le_one).trans le_add_self
      · rw [add_zero]
        exact (StageLossV4.ChartsR.measure_not_Kg_le (stageCR P ν hνM hνC lab S T.R) _
          (not_lt.1 hj)).trans (hGb j)
    have hcard : ∑ j ∈ Finset.Icc 1 N, (if j < jl then (1 : ℝ≥0∞) else 0) ≤ jl := by
      rw [Finset.sum_boole]
      have hsub : (Finset.Icc 1 N).filter (fun j => j < jl) ⊆ Finset.range jl := fun j hj =>
        Finset.mem_range.2 (Finset.mem_filter.1 hj).2
      simpa using Finset.card_le_card hsub
    calc ∑ j ∈ (Finset.Icc 1 N).filter (fun j => max T.R.j₀ jl ≤ j),
          ∫⁻ ω in E, ENNReal.ofReal
            (1 - ∑ i, selInd (T.M.A j) ((T.Sk0 jl T.hBadm).Ret N j) i ω) ∂(stageMeas ν lab S)
        ≤ ∑ j ∈ Finset.Icc 1 N, ∫⁻ ω in E, ENNReal.ofReal
            (1 - ∑ i, selInd (T.M.A j) ((T.Sk0 jl T.hBadm).Ret N j) i ω)
              ∂(stageMeas ν lab S) :=
          Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
      _ ≤ ∑ j ∈ Finset.Icc 1 N, ((((∫⁻ ω in E, ENNReal.ofReal
            (1 - ((stageCR P ν hνM hνC lab S T.R).ι j ⁻¹' T.Kr ∩ T.Gs).indicator
              (fun _ => (1 : ℝ)) ω) ∂(stageMeas ν lab S)) +
            (εb + (if j < jl then 1 else 0))) + (T.R.ηq + T.R.εG)) +
            stageMeas ν lab S (⋃ i, patchHs (T.M.ιp i) (T.M.Hcp i) j)ᶜ) := by
          refine Finset.sum_le_sum fun j _ => ?_
          refine (lintegral_one_sub_sum_selInd_le_base (stageMeas ν lab S) E
            (T.M.measurableSet_A j) _
            ((stageCR P ν hνM hνC lab S T.R).measurable_uOf hKr' T.hGs N j)
            (uOf_le_indicator (stageCR P ν hνM hνC lab S T.R) _ _ N j)).trans ?_
          refine add_le_add ?_ le_rfl
          refine (StageLossV4.ChartsR.lintegral_one_sub_uOfG_le (stageCR P ν hνM hνC lab S T.R) E
            T.Kr T.Gs _ (mGb7 I.G P T.hd (K.KJ * Real.exp (-Cm)) lamB γ lamI εI Cret h jl) jl
            N j).trans ?_
          gcongr
          all_goals first | exact hKgj j | exact le_rfl
      _ = ∑ j ∈ Finset.Icc 1 N, ∫⁻ ω in E, ENNReal.ofReal
            (1 - ((stageCR P ν hνM hνC lab S T.R).ι j ⁻¹' T.Kr ∩ T.Gs).indicator
              (fun _ => (1 : ℝ)) ω) ∂(stageMeas ν lab S) +
            (N * εb + ∑ j ∈ Finset.Icc 1 N, (if j < jl then (1 : ℝ≥0∞) else 0)) +
            N * (T.R.ηq + T.R.εG) + ∑ j ∈ Finset.Icc 1 N,
              stageMeas ν lab S (⋃ i, patchHs (T.M.ιp i) (T.M.Hcp i) j)ᶜ := by
          simp only [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul,
            Nat.add_sub_cancel]
          ring
      _ ≤ N * T.εK + (N * εb + N * ε) + N * (T.R.ηq + T.R.εG) + N * T.εunc := by
          gcongr
          · exact (hsrc0 N).trans (hn₁ N hN1).2
          · exact hcard.trans hjlN
          · exact (hn₁ N hN1).1
      _ = N * (ε + T.εK + ((T.R.ηq + T.R.εG) + εb) + T.εunc) := by ring
  · -- the budget: the shares of all patches together
    have hsum : ∑ i, (((T.PB i).Cdom * T.εR + (F i).εret) +
        ((F i).sG + (F i).sR)) ≤
        (∑ i, (T.PB i).Cdom) * T.εR + ∑ i, T.εFp i := by
      rw [Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ => ?_
      calc (T.PB i).Cdom * T.εR + (F i).εret + ((F i).sG + (F i).sR)
          = (T.PB i).Cdom * T.εR + ((F i).εret + ((F i).sG + (F i).sR)) :=
            by ring
        _ ≤ _ := add_le_add le_rfl (hFs i)
    refine lt_of_le_of_lt ?_ hgap
    calc ε + T.εK + ((T.R.ηq + T.R.εG) + εb) + T.εunc +
          ∑ i, (((T.PB i).Cdom * T.εR + (F i).εret) +
            ((F i).sG + (F i).sR))
        ≤ ε + T.εK + ((T.R.ηq + T.R.εG) + εb) + T.εunc +
          ((∑ i, (T.PB i).Cdom) * T.εR + ∑ i, T.εFp i) := by gcongr
      _ = _ := by ring

/-- **The relative experiment of a stage from `StageRelIn24`** (Proposition 11.1, Section 11.4
with Sections 8–9): the retention of the stage: the compact and growth restrictions of the stage;
the flat patch experiments (`exists_patchFlatLoss`, Lemma 11.6 for each patch from `FcP'`); the
grid data on `relSkel21`; `NearPinned` from the near tests; the successor-cell count; the
row-packing data; `relExperiment_of_pinnedB` with the averaged loss. Hypotheses: `0 < Cret`,
`lamB = lamJ` (D), a late start with good-block loss `≤ ε_b` (Lemma 4.2). -/
theorem StageRelIn24.experiment
    (T : StageRelIn24 I Fm P ν hνM hνC lab hL S hS E K Irt lamI lamJ γ bud h s εb εI Cret lamB Cm
      RW ΛR HL BL HA HU PS χ HS hSK hSs hnP hPSm hPSi VP hna hp)
    (hG : Sat7.ProperMod I.G) (hC : 0 < Cret) (hlam : lamB = lamJ) (jl : ℕ) (hjl : T.jl₀ ≤ jl)
    (hGb : ∀ j, stageMeas ν lab S
      (Gb7 I.G P T.hd (K.KJ * Real.exp (-Cm)) lamB γ lamI εI Cret h jl j)ᶜ ≤ εb) :
    Nonempty (RelExperiment K Irt lamJ γ (stageMeas ν lab S E).toReal bud h) := by
  classical
  -- the budget gap
  have hgap0 : ENNReal.ofReal bud - ((T.R.ηq + T.R.εG) + εb + T.εK + T.εunc +
      (∑ i, (T.PB i).Cdom) * T.εR + ∑ i, T.εFp i) ≠ 0 :=
    (tsub_pos_iff_lt.2 T.hbud).ne'
  obtain ⟨ε, hε0, hεlt⟩ := exists_between (pos_iff_ne_zero.2 hgap0)
  have hgap := lt_tsub_iff_left.1 hεlt
  -- the flat patch experiments
  obtain ⟨PL⟩ := T.exists_patchFlatLoss hG jl hjl hε0
    (by rw [add_comm]; exact hgap) hGb
  -- the grid data on the skeleton with the selected patch
  obtain ⟨Gp, hn, Rn, Cp, hRn, hKey, ⟨Ns⟩, htr, hI, hRF, hBg, hBi, hCgap, hCrest⟩ :=
    T.hgrid jl hjl
  have hgd : ∀ N j ω, ω ∈ (T.Sk jl T.hBadm).Ret N j →
      ω ∈ (stageCR P ν hνM hνC lab S T.R).Hs j ∧ ω ∈ goodAt I.G j := fun N j ω hω => by
    obtain ⟨h1, -, h3⟩ := StageLossV4.ChartsR.good_of_uOf_pos
      (stageCR P ν hνM hνC lab S T.R) (N := N) hω.2
    exact ⟨h1, h3.2⟩
  have hy : ∀ N j ω, ω ∈ (stageCR P ν hνM hνC lab S T.R).Hs j → ω ∈ goodAt I.G j →
      (T.Sk jl T.hBadm).y N j ω =
        rowCast I.G T.hd (labRow I.G P (PlaqueAtlasT.earlyPt P j ω).1) := fun N j ω hH hG => by
    show rowCast I.G T.hd (rows I.G j ω).2 = _
    rw [(stratum_rows I.G P hG hH.2).2]
  -- the bounds at the partners from the defined graph test
  have Nt := Ns.toNearTestsG hn (Ppl := planeOf I.G P T.hd)
    (Sc := fun N j ω => (⋃ i, Prod.mk ω ⁻¹' T.M.sucI T.OKp T.Bad i N j) ∩
      {a | P.cmp a.2 ∈ I.G.completeC ∧
        IsUnit ((labFrame I.G P (PlaqueAtlasT.earlyPt P j ω).1).transpose *
          labFrame I.G P a).det})
    (Gi := fun _ j ω a => gIncK I.G P T.hd (PlaqueAtlasT.earlyPt P j ω).1 a) (τ := tauRel h)
    T.hCz (tauRel_pos h).le
    (Real.exp_le_exp.2 (by have : (0 : ℝ) ≤ h := Nat.cast_nonneg h; linarith))
    (fun N j ω _ _ => mul_nonneg T.hc.le (Real.exp_pos _).le)
    (fun N j ω _ _ => Sat7Rel.flatCast_symp I.G T.hd _)
    (fun N j ω _ _ => Sat7Rel.flatCast_fix I.G T.hd _)
    (fun N j ω h1 _ => Sat7Rel.flatCast_next I.G T.hd j h (T.hGsg (T.mem_Gs_of_mem_Ret jl h1)))
    (fun N j ω h1 h2 a ha => by
      obtain ⟨hH, hG⟩ := hgd N j ω h1
      rw [hy N j ω hH hG]
      obtain ⟨i, hi⟩ := mem_iUnion.1 ha.1
      exact T.hrankQ i N j ω a hG hi.1.1 hi.1.2 ha.2.2)
    (fun N j ω h1 _ => by
      obtain ⟨hH, hG⟩ := hgd N j ω h1
      have hc' : P.cmp (PlaqueAtlasT.earlyPt P j ω).1.2 ∈ I.G.completeC := hH.2
      rw [hy N j ω hH hG, coneMatK_eq_labFrame I.G P T.hd hc' (srcCone I.G P j ω), omK_apply]
      exact stratum_hsec I.G P (stageMeas_ac ν hνM) (ae_stageMeas_of_ae ν hνC) T.R
        (gq := 0) (fun _ => 0) measurable_const j ω hH)
    (fun N j ω h1 _ a ha => by
      have hc' : P.cmp (PlaqueAtlasT.earlyPt P j ω).1.2 ∈ I.G.completeC := (hgd N j ω h1).1.2
      have e1 : Module.finrank ℝ (EplS I.G P T.hd N j ω) = p + 1 := finrank_planeOf I.G P T.hd hc'
      have e2 : Module.finrank ℝ (planeOf I.G P T.hd a) = p + 1 :=
        finrank_planeOf I.G P T.hd ha.2.1
      exact ⟨e1.trans e2.symm, by omega⟩)
  -- Lemma 9.6 through the success of the patches
  have NP := Nt.toNearPinned (tauRel_pos h).le
    (Real.exp_le_exp.2 (by have : (0 : ℝ) ≤ h := Nat.cast_nonneg h; linarith))
    (fun N j ω _ _ => mul_nonneg T.hc.le (Real.exp_pos _).le)
    (fun N j ω _ _ v => mem_planeOf_iff I.G P T.hd _ v)
    (fun N j ω h1 _ => isUnit_gram_coneMatK I.G P T.hd (hgd N j ω h1).1.2)
    (fun N j ω h1 h2 a ha => planeOf_graph I.G P T.hd (hgd N j ω h1).1.2 ha.2.2)
    (fun N j ω h1 h2 a ha => by
      obtain ⟨hH, hG⟩ := hgd N j ω h1
      rw [hy N j ω hH hG]
      obtain ⟨i, hi⟩ := mem_iUnion.1 ha.1
      exact T.hrankP i N j ω a hH hG hi.1.1 hi.1.2 ha.2.2)
    (fun N j ω h1 _ => by
      obtain ⟨hH, hG⟩ := hgd N j ω h1
      have hc' : P.cmp (PlaqueAtlasT.earlyPt P j ω).1.2 ∈ I.G.completeC := hH.2
      rw [hy N j ω hH hG, coneMatK_eq_labFrame I.G P T.hd hc' (srcCone I.G P j ω), omK_apply]
      exact stratum_hsec I.G P (stageMeas_ac ν hνM) (ae_stageMeas_of_ae ν hνC) T.R
        (gq := 0) (fun _ => 0) measurable_const j ω hH)
  -- the row-packing data from the row frames on the retained good candidates
  have hplane : PlaneData (T.Sk jl T.hBadm) h lamJ γ :=
    ((Classical.choice hRF).toA (fun N j ω =>
      (mem_planeOf_iff I.G P T.hd _ _).2 ⟨_, rfl⟩)
      (bj := blockJac I.G P T.hd h)
      (fun _ j ω => coneMatK I.G P T.hd (PlaqueAtlasT.earlyPt P j ω).1)
      (fun N j ω v => mem_planeOf_iff I.G P T.hd _ v)
      (fun N j ω hg => by
        rw [gramDet_coneMatK]
        exact gramDet_coneMat_pos I.G P (hgd N j ω hg.2.1).1.2)
      (Sat9Rel.omK_self I.G T.hd)
      (fun N j ω _ => Sat7Rel.flatCast_symp I.G T.hd _)
      (fun N j ω hg => by
        obtain ⟨hH, hG⟩ := hgd N j ω hg.2.1
        have hc' : P.cmp (PlaqueAtlasT.earlyPt P j ω).1.2 ∈ I.G.completeC := hH.2
        rw [hy N j ω hH hG, coneMatK_eq_labFrame I.G P T.hd hc' (srcCone I.G P j ω), omK_apply]
        exact stratum_hsec I.G P (stageMeas_ac ν hνM) (ae_stageMeas_of_ae ν hνC) T.R
          (gq := 0) (fun _ => 0) measurable_const j ω hH)
      (fun N j ω _ => rfl)).planeData (fun N j ω hg =>
        (hg.1.2.1.1.1 hg.1.1).trans_eq (by rw [hlam]))
      (fun N j ω h1 h2 => by
        obtain ⟨hH, hj, hG⟩ := StageLossV4.ChartsR.good_of_uOf_pos
          (stageCR P ν hνM hνC lab S T.R) (N := N) h1.2
        exact ⟨⟨hH, hG, hj⟩, h1, h2⟩)
      (fun N j ω a hg ha => by
        obtain ⟨i, hi⟩ := mem_iUnion.1 ha
        exact T.hrowP i N j ω a hg.1.2.1.2 hi.1.1 hi.1.2)
  exact ⟨relExperiment_of_pinnedB _ (relGrid21 I P ν hνM hνC lab hL S hS T.R T.cell T.hcell
      T.binOf T.hbin T.hd T.hE (relObjS I P ν hνM hνC lab S T.R T.hd s T.Rf T.c T.Cz) h
      (relObjS_hOK I P ν hνM hνC lab S T.R T.hd s T.Rf T.c T.Cz T.hRf h)
      (mGb7 I.G P T.hd (K.KJ * Real.exp (-Cm)) lamB γ lamI εI Cret h jl) jl T.hKr T.hGs T.hBadm
      T.M T.OKp T.hOKp Gp)
    (fun N => (Classical.choice (hI N)).hinc hC fun j ω hω => by
      obtain ⟨h1', h2', h3'⟩ := StageLossV4.ChartsR.good_of_uOf_pos
        (stageCR P ν hνM hνC lab S T.R) (N := N) hω.2
      exact h3'.1.2 h2' h1')
    (hcell_of_pinned _ _ hRn hKey ((nearPinned_of_ae NP fun N ζ j msg => (htr N ζ j msg).mono
      fun a ha ω hω hs => ⟨hs, ha ω hω hs⟩).hnear fun _ _ _ _ ha => ha) hCrest) hplane
    hBg hBi T.hq hCgap
    (PL.frequently_meanLossN_lt prob_le_one T.hE
      (T.M.measurable_sI (fun _ => measurable_const) (T.Sk0 jl T.hBadm).hRet T.hOKp T.hBadm)
      (T.M.sI_mem _ _ _))⟩

end Derived24

section RBExcl24

/-- **Proposition 11.1 at one labelling from `StageRelIn24`** (no hypotheses that serve Lemma
7.17: `hR, hdeck, hμ, herg, hgen`, the coordinates `Dr`, and the stage facts `hsec, hc, hlf`). If
`S(η) ≠ K` on labels of positive mass with `Sec`, some dimension `s` carries positive mass, a
measurable stage set inside the alternative `{(Sec ∧ dim S = s) ∧ S ≠ K}` is chosen (`hnm`), a
terminal event of positive mass is chosen, and the stage gives the relative experiments;
`relative_directions_of_experiments` (Lemma 9.7) concludes. -/
theorem rel_excluded_of_stageRelIn24 (I : StratumInputs 𝔐 μ) (hG : Sat7.ProperMod I.G)
    (Fm : I.RelModelIn)
    (ν : Measure (unitAreaLocus A)) [IsProbabilityMeasure ν] (hνM : ν (μ.support)ᶜ = 0)
    (hνC : ∀ᵐ x ∂ν, ∀ q : I.G.Mt, I.G.pr q = x → I.G.comp q ∈ I.G.completeC)
    (lab : unitAreaLocus A → Measure (unitAreaLocus A)) (hL : LabelData ν lab)
    (Sec : Measure (unitAreaLocus A) → Prop) (n : ℕ) (Λ : ℕ → ℝ) (hΛ : 0 ≤ Λ n)
    (Ech : ℕ → Set (unitAreaLocus A)) (hcov : ν (⋃ k, Ech k)ᶜ = 0)
    (hnm : ∀ s, NullMeasurableSet {η | (Sec η ∧ Module.finrank ℝ (I.relStab η) = s) ∧
      ¬ I.relStab η = I.G.V.K} (ν.map lab))
    (hgeom : ∀ s,
      ∀ (S : Set (Measure (unitAreaLocus A))) (hSm : MeasurableSet S)
        (hSsub : S ⊆ {η | (Sec η ∧ Module.finrank ℝ (I.relStab η) = s) ∧
          ¬ I.relStab η = I.G.V.K})
        (_ : Fact (ν (lab ⁻¹' S) ≠ 0)) (e : ℕ), stageMeas ν lab S (Ech e) ≠ 0 →
      ∀ γ > 0, ∃ (B : ℝ) (q : ℕ), ∀ bud > 0,
      ∃ (Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)) (p : ℕ) (P : PlaqueAtlas I.G Wf p),
      ∃ K : DiscreteConstants,
        K.m = n + s ∧ K.B = B ∧ K.q = q ∧ ∀ᶠ h : ℕ in atTop,
          ∃ (εb : ℝ≥0∞) (εI Cret lamB Cm : ℝ)
            (RW : RelWalk I.G) (ΛR : ℝ) (HL : L114 RW ΛR) (BL : BaseLaw RW)
            (HA : RelTailsUp I.G.relCocycle (backwardClass BL.ρ) ΛR)
            (HU : ShearTailU I.G BL.ρ) (nP : ℕ)
            (PS : unitAreaLocus A → Matrix (Fin (I.G.V.N - 2)) (Fin nP) ℝ) (χ : ℝ)
            (HS : RelPrefixTail I.G PS BL.ρ χ) (hnP : nP = (I.G.V.N - 2) / 2)
            (hPSm : Measurable PS) (hPSi : ∀ x, Function.Injective (PS x).mulVec)
            (VP : Sat8Rel.VisitPrem RW BL PS)
            (hna : Sat7Rel.SecNoAtom P (stageMeas ν lab S))
            (hp : p = 1 + s + (I.G.V.N - 2) / 2)
            (T : StageRelIn24 I Fm P ν hνM hνC lab hL S hSm (Ech e) K (relIncRate n s Λ) (Λ n)
              (Λ n) γ bud h s εb εI Cret lamB Cm RW ΛR HL BL HA HU PS χ HS
              (fun _ hη => (hSsub hη).2) (fun _ hη => (hSsub hη).1.2) hnP hPSm hPSi VP hna hp),
            0 < Cret ∧ lamB = Λ n ∧ ∃ jl : ℕ, T.jl₀ ≤ jl ∧ ∀ j, stageMeas ν lab S
              (Gb7 I.G P T.hd (K.KJ * Real.exp (-Cm)) lamB γ (Λ n) εI Cret h jl j)ᶜ
                ≤ εb) :
    ∀ᵐ z ∂ν, Sec (lab z) → I.relStab (lab z) = I.G.V.K := by
  have h := relative_directions_of_experiments (ν.map lab) (fun _ η => Sec η)
    (fun η => I.relStab η = I.G.V.K) n Λ hΛ (fun hne => ?_)
  · exact ae_of_ae_map hL.meas.aemeasurable h
  obtain ⟨s, hs⟩ : ∃ s, (ν.map lab) {η | (Sec η ∧ Module.finrank ℝ (I.relStab η) = s) ∧
      ¬ I.relStab η = I.G.V.K} ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hne
    have hsub : {η | Sec η ∧ ¬ I.relStab η = I.G.V.K} ⊆ ⋃ s, {η | (Sec η ∧
        Module.finrank ℝ (I.relStab η) = s) ∧ ¬ I.relStab η = I.G.V.K} := fun η hη =>
      mem_iUnion.2 ⟨Module.finrank ℝ (I.relStab η), ⟨hη.1, rfl⟩, hη.2⟩
    exact measure_mono_null hsub (measure_iUnion_null hall)
  obtain ⟨S, hSsub, hSm, hSeq⟩ := (hnm s).exists_measurable_subset_ae_eq
  have hmass : ν (lab ⁻¹' S) ≠ 0 := by
    rw [← Measure.map_apply hL.meas hSm, measure_congr hSeq]
    exact hs
  have hF : Fact (ν (lab ⁻¹' S) ≠ 0) := ⟨hmass⟩
  obtain ⟨e, he⟩ := exists_terminal_event ν hmass Ech hcov
  refine ⟨s, (stageMeas ν lab S (Ech e)).toReal, ENNReal.toReal_pos he (measure_ne_top _ _),
    fun γ hγ => ?_⟩
  obtain ⟨B, q, hBq⟩ := hgeom s S hSm hSsub hF e he γ hγ
  refine ⟨B, q, fun bud hbud => ?_⟩
  obtain ⟨Wf, p, P, K, h1, h2, h3, hev⟩ := hBq bud hbud
  refine ⟨K, h1, h2, h3, hev.mono fun h hT => ?_⟩
  obtain ⟨εb, εI, Cret, lamB, Cm, RW, ΛR, HL, BL, HA, HU, nP, PS, χ, HS, hnP, hPSm, hPSi, VP,
    hna, hp, T, hC, hlam, jl, hjl, hGb⟩ := hT
  exact T.experiment hG hC hlam jl hjl hGb

end RBExcl24

end RelStage24

end Rel24
end RationalBilliards
