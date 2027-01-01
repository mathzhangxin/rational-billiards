/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec09_Counting.RetainedRegularStages
import RationalBilliards.Sec09_Counting.PatchIndexFinite

/-!
# The compact restriction of the relative stage over regular points

Convention 8.1 (tex 2926–2933) and "the entire closed cube has a fixed margin inside the chart"
(tex 2943–2955): `RegRet`, a compact restriction whose retained points lie over a compact set of
regular points of the section; over it the metric properties of the grid hold (`exists_grid_rel`,
tex 3719–3727, 3758–3772).
-/

open MeasureTheory Set Filter Topology Matrix
open scoped ENNReal NNReal MatrixGroups BoundedContinuousFunction

namespace RationalBilliards
namespace Sat12Rel

open Dynamics Moduli Thm18 Sat9Box StageCodingV3 StratumCharts StageChartsV2 ExperimentCore
  DiscreteAssembly StratumDisc StageIncV3 GridAtStage Sat10Inc GeomAtlas Sat11Com GeomPatches
  GeomCharts

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)} {𝔐 : SurfaceModel g κ A}

/-! ## The restriction -/

/-- **A compact restriction over regular points** (C; tex 2943–2955) -/
structure RegRet {G : Cover (g := g) (κ := κ) μ}
    {Wf : G.Cmp → Submodule ℝ (Fin (G.V.dV - 1) → ℝ)} {p : ℕ} (P : PlaqueAtlas G Wf p)
    (Kr : Set ((ℕ × P.𝒜) × (Fin p → ℝ))) (L : Set G.Mt) : Prop where
  cptRet : Sat10Rel.CptRet P Kr L
  reg : ∃ Krr, RetReg P Krr ∧ Kr ⊆ Krr

/-- the restriction of `CptRet` (`Sat12Com.exists_cptRet_reg_good`: retained sets with
marked points in a compact `L ⊆ interior (fdom G)`) is a restriction over regular points -/
theorem regRet_of_common {G : Cover (g := g) (κ := κ) μ}
    {Wf : G.Cmp → Submodule ℝ (Fin (G.V.dV - 1) → ℝ)} {p : ℕ} {P : PlaqueAtlas G Wf p}
    {Kr : Set ((ℕ × P.𝒜) × (Fin p → ℝ))} {L : Set G.Mt} (h : Sat10Rel.CptRet P Kr L)
    (hL : L ⊆ interior (fdom G)) : RegRet P Kr L :=
  ⟨h, Sat12Com.retReg_of_cptRet h hL⟩

/-! ## The metric fields of the chart grid -/

/-- **The message cells determine the source patch and the coarse first-row cell** (D/C;
Definition 9.1(c)(1), tex 3600–3602: "the chart and frame patches, including the choice among
overlaps, and a coarse first-row cell") -/
def CellTie {𝒜 𝒞 : Type} {p : ℕ} (cell : ℕ → ℕ → ℤ → (ℕ × 𝒜) × (Fin p → ℝ) → 𝒞) (pidx : 𝒜 → ℕ)
    (δ : ℝ) : Prop :=
  ∀ N j m y y', cell N j m y = cell N j m y' → pidx y.1.2 = pidx y'.1.2 ∧
    ChartRestStage.cellZ δ y.2 = ChartRestStage.cellZ δ y'.2

section DiscRel

open GeomCharts GeomAtlas Dynamics Moduli StratumCharts StageChartsV2 StageCodingV3
open StageIncV3 StratumDisc StratumDisc2 StratumExp Thm18 Thm18.StratumInputs Meas77
  StageLossV4 StageForecastV3 StageTestsV4 StageGoodBlocks StageDiscV7 WitnessLimits
  DiscreteBuilder GridAtStage
open Thm18.CanonData DiscreteBuilder21 DiscreteBuilder22 DiscreteBuilder23 ChartRestStage
open DiscreteBuilder24 ExperimentCore DiscreteAssembly PatchCharts

open MixRel21 StageMixRelV9 StratumRel RelForecastTests StratumSkel StageRelV6 StageRelV7
  StageMixedV6 LabelMeas StageGraphObjs

variable {I : StratumInputs 𝔐 μ} {Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)} {p : ℕ}
  {lab : unitAreaLocus A → Measure (unitAreaLocus A)}
  {Wst : Measure (unitAreaLocus A) → I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)}
  {ν : Measure (unitAreaLocus A)} [IsFiniteMeasure ν]
  {S : Set (Measure (unitAreaLocus A))} [Fact (ν (lab ⁻¹' S) ≠ 0)]

/-- **the metric fields of the chart grid of the stage** over regular points, with an index of
finite range -/
theorem exists_grid_rel (hlb : SysLB 𝔐 μ) (I7 : Sec7Inputs I.G) (hι : SecIotaBdd I.G)
    (D : AtlasData I.G lab Wst p) {Kr : Set ((ℕ × (atl D Wf).𝒜) × (Fin p → ℝ))} {L : Set I.G.Mt}
    (hKr' : RegRet (atl D Wf) Kr L) :
    ∃ (c a R δ : ℝ) (pidx : Code I.G → ℕ), 0 < a ∧ 0 ≤ R ∧ 0 < δ ∧ Measurable pidx ∧
    (Set.range pidx).Finite ∧ ∀ {hνM : ν (μ.support)ᶜ = 0}
    {hνC : ∀ᵐ x ∂ν, ∀ q : I.G.Mt, I.G.pr q = x → I.G.comp q ∈ I.G.completeC}
    {hL : LabelData ν lab} {hS : MeasurableSet S}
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
    {hOKp : ∀ i j, MeasurableSet {l | OKp i j l}},
    c ≤ K.C → Kc ⊆ Kr →
      CellTie cell pidx δ →
      (∀ (N j : ℕ) (ω : unitAreaLocus A), ω ∈ (relSkel21 I (atl D Wf) ν hνM hνC lab hL S hS Rc cell
          hcell binOf hbin
        hd hE O h hOK hGbm jl hKc hGs hBad M OKp hOKp).Ret N j → ω ∈ I.G.good) →
      GridNorm (relSkel21 I (atl D Wf) ν hνM hνC lab hL S hS Rc cell hcell binOf hbin
        hd hE O h hOK hGbm jl hKc hGs hBad M OKp hOKp) K.C ∧ GridCont (relSkel21 I (atl D Wf) ν hνM
            hνC lab hL S hS Rc cell hcell binOf hbin
        hd hE O h hOK hGbm jl hKc hGs hBad M OKp hOKp) a R := by
  obtain ⟨Krr, hKr, hsub⟩ := hKr'.reg
  obtain ⟨C₀, C, ρ, r, a, δ, pidx, hT, hr, ha, hδ, hpm, hpf, hcb, hb, hs⟩ :=
    Sat13Com.exists_gridConst_fin hlb I7 hι D hKr
  refine ⟨max 1 (Real.sqrt (I.G.V.dV * C)), a, Real.sqrt I.G.V.dV * r, δ, pidx, ha,
    mul_nonneg (Real.sqrt_nonneg _) hr.le, hδ, hpm, hpf, ?_⟩
  intro hνM hνC hL hS Bst Rc 𝒞 _ _ _ cell hcell binOf hbin K hd E hE O h hOK Gb hGbm jl Kc hKc Gs
      hGs Bad hBad M OKp hOKp hc hKcr' hcellp hgood
  have hKcr := hKcr'.trans hsub
  refine ⟨gridNorm_relSkel21 subset_rfl hT ((le_max_left _ _).trans hc) ((le_max_right _ _).trans
      hc)
    fun j ω h h' => hb j ω h (hKcr h'), gridCont_relSkel21 hr.le ha.le hcb
      (fun j ω h h' => hb j ω h (hKcr h')) hgood fun N j ω ω' h h' hm => ?_⟩
  have h1 := ret_relSkel21 h
  have h2 := ret_relSkel21 h'
  have h3 : (_, _) = ((_, _) : ℤ × 𝒞) := hm
  obtain ⟨h4, h5⟩ := Prod.ext_iff.1 h3
  simp only at h4 h5
  rw [h4] at h5
  obtain ⟨h6, h7⟩ := hcellp _ _ _ _ _ h5
  exact hs j ω ω' h1.1 h2.1 (hKcr h1.2.1) (hKcr h2.2.1) h6 h7

end DiscRel

/-! ## The chart grid -/

/-- **`ChartGridPin` without the fields that are proved**: `hinv, hup, hjac, hrad, hcont`
(`exists_grid_rel`); `hkey_rest`, `hkey_gap` and the relative key count
(`StratumRel.RelKeyCount`), which follow from the number of keys **at one visit** (`hkc`).

The key may name the visit and only the number of keys that occur at one visit is bounded.
`Sec11_Relative/MessageKeys.lean` constructs the coded fields for the messages of the stage.

Classes: `hr, hcr, hmsg_code` (D); `hkc` (C); `hnear_gap, hinit_code, hkeyI` (tex 3758–3772,
3905–3947); `hRg, hRt` (C); `hbox` (G, tex 2848) -/
structure KeyGrid {K : DiscreteConstants} {p₀ : ℝ} (S : Skeleton K p₀) (h : ℕ) where
  /-- the coordinates and keys of a message (tex 3593–3615): coarse patches; cells of the rows,
  planes and graphs, of width `r` of the key -/
  n : ℕ
  α : Type
  [dα : DecidableEq α]
  key : S.Msg → α
  z : S.Msg → Fin n → ℝ
  r : α → ℝ
  hr : ∀ k, 0 < r k
  hmsg_code : ∀ μ μ', key μ = key μ' → bin (r (key μ)) (z μ) = bin (r (key μ')) (z μ') → μ = μ'
  /-- (C) the number of keys at a visit, one number for all visits: "Only the original coarse
  patches and graph and row messages are counted" (tex 4935–4936); "with no random depth" (tex 4787)
  -/
  Cp : ℝ
  hkc : ∀ N j (T : Finset S.X), (∀ ω ∈ T, ω ∈ S.Ret N j) →
    ((T.image fun ω => key (S.msg N j ω)).card : ℝ) ≤ Cp
  /-- the cells over a gap (tex 3927–3937) -/
  Rg : ℝ
  hRg : 0 ≤ Rg
  hnear_gap : ∀ N j l (T : Finset S.X), h < l →
    (∀ ω ∈ T, ω ∈ S.Ret N j ∩ S.Ret N (j + l)) →
    (∀ ω ∈ T, ∀ ω' ∈ T, S.msg N j ω = S.msg N j ω') →
    (∀ ω ∈ T, ∀ ω' ∈ T, S.A (S.out N j (j + l) ω) = S.A (S.out N j (j + l) ω')) →
    ∀ k, ∃ ctr : Fin n → ℝ, ∀ ω ∈ T, key (S.msgOf (S.out N j (j + l) ω)) = k →
      ∀ i, |z (S.msgOf (S.out N j (j + l) ω)) i - ctr i| ≤ Rg * Real.exp (4 * l) * r k
  /-- the initial cells and their count (tex 3943–3947) -/
  β : Type
  [dβ : DecidableEq β]
  nI : ℕ
  keyI : S.O → β
  zt : S.O → Fin nI → ℝ
  cr : ℝ
  hcr : 0 < cr
  hinit_code : ∀ l : ℕ, ∀ o o', keyI o = keyI o' →
    bin (cr * Real.exp (-(2 * l))) (zt o) = bin (cr * Real.exp (-(2 * l))) (zt o') → o = o'
  Cst : ℝ
  Bk : ℝ
  hkeyI : ∀ N l (T : Finset S.X), (∀ ω ∈ T, ω ∈ S.Ret N l) →
    ((T.image fun ω => keyI (S.init N l ω)).card : ℝ) ≤ Cst * (1 + l) * Real.exp (Bk * l)
  /-- the terminal box (tex 2848) -/
  ctrI : Fin nI → ℝ
  Rt : ℝ
  hRt : 0 ≤ Rt
  hbox : ∀ N l, ∀ ω ∈ S.Ret N l, ∀ i, |zt (S.init N l ω) i - ctrI i| ≤ Rt

attribute [instance] KeyGrid.dα KeyGrid.dβ

lemma KeyGrid.Cp_nonneg {K : DiscreteConstants} {p₀ : ℝ} {S : Skeleton K p₀} {h : ℕ}
    (Kg : KeyGrid S h) : 0 ≤ Kg.Cp := by
  have h1 := Kg.hkc 0 0 ∅ (by simp)
  simpa using h1

/-- the number of keys of any finite set of successors is at most the number of keys at a visit -/
theorem KeyGrid.card_le {K : DiscreteConstants} {p₀ : ℝ} {S : Skeleton K p₀} {h : ℕ}
    (Kg : KeyGrid S h) (N j l : ℕ) (T : Finset S.X)
    (hT : ∀ ω ∈ T, ω ∈ S.Ret N j ∩ S.Ret N (j + l)) :
    ((T.image fun ω => Kg.key (S.msgOf (S.out N j (j + l) ω))).card : ℝ) ≤ Kg.Cp := by
  have h1 := Kg.hkc N (j + l) T fun ω hω => (hT ω hω).2
  rwa [Finset.image_congr (g := fun ω => Kg.key (S.msgOf (S.out N j (j + l) ω)))] at h1
  intro ω hω
  exact congrArg Kg.key (S.hmsg_out N j (j + l) ω (hT ω hω))

/-- **the relative key count** (`StratumRel.RelKeyCount`) -/
theorem KeyGrid.hkeyc {K : DiscreteConstants} {p₀ : ℝ} {S : Skeleton K p₀} {h : ℕ}
    (Kg : KeyGrid S h) : ∀ N j (T : Finset S.X), (∀ ω ∈ T, ω ∈ S.Ret N j ∩ S.Ret N (j + h)) →
    (∀ ω ∈ T, ∀ ω' ∈ T, S.A (S.out N j (j + h) ω) = S.A (S.out N j (j + h) ω')) →
    ((T.image fun ω => Kg.key (S.msgOf (S.out N j (j + h) ω))).card : ℝ) ≤ Kg.Cp :=
  fun N j T hT _ => Kg.card_le N j h T hT

/-- **the chart grid** from the keys and the metric bounds over regular points (`Cj = K.C + 1`,
`Cks = Ckl = C_p`, the number of keys) -/
noncomputable def KeyGrid.toPin {K : DiscreteConstants} {p₀ : ℝ} {S : Skeleton K p₀} {h : ℕ}
    (Kg : KeyGrid S h) {a R : ℝ} (hN : GridNorm S K.C) (hC : GridCont S a R) (ha : K.a₀ * K.ρb ≤ a)
    (hR : |R| ≤ K.C₀ * K.ρb) : ChartGridPin S h where
  n := Kg.n
  α := Kg.α
  key := Kg.key
  z := Kg.z
  r := Kg.r
  hr := Kg.hr
  hmsg_code := Kg.hmsg_code
  hinv := hN.hinv h
  hup := hN.hup h
  Cj := K.C + 1
  hCj := by linarith [K.hC]
  hjac := hN.hjac h
  hrad := fun N j ω ω' h1 h2 h3 => (hC.2 N j ω ω' h1 h2 h3).trans
    (sq_le_sq' (by linarith [neg_abs_le R]) ((le_abs_self R).trans hR))
  hcont := hC.hcont (mul_nonneg K.ha₀.le K.hρb.le) ha h
  Cks := Kg.Cp
  hkey_rest := fun N j T hT _ _ => (Kg.card_le N j h T hT).trans
    (le_mul_of_one_le_right Kg.Cp_nonneg (by linarith [(Nat.cast_nonneg h : (0 : ℝ) ≤ h)]))
  Ckl := Kg.Cp
  hkey_gap := fun N j l T _ hT _ _ => (Kg.card_le N j l T hT).trans
    (le_mul_of_one_le_right Kg.Cp_nonneg (by linarith [(Nat.cast_nonneg l : (0 : ℝ) ≤ l)]))
  Rg := Kg.Rg
  hRg := Kg.hRg
  hnear_gap := Kg.hnear_gap
  β := Kg.β
  nI := Kg.nI
  keyI := Kg.keyI
  zt := Kg.zt
  cr := Kg.cr
  hcr := Kg.hcr
  hinit_code := Kg.hinit_code
  Cst := Kg.Cst
  Bk := Kg.Bk
  hkeyI := Kg.hkeyI
  ctrI := Kg.ctrI
  Rt := Kg.Rt
  hRt := Kg.hRt
  hbox := Kg.hbox

end Sat12Rel
end RationalBilliards
