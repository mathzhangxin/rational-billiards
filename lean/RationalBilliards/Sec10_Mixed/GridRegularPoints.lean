/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec10_Mixed.GridPatchIndex

/-!
# The grid of the mixed case over a retained set of regular points

`gridGiven_mixSkel21`: chart norms, continuation, the cocycle of the return matrices and the coding
of the messages for the skeleton of a mixed stage (tex 2943–2955, 3600–3602, 4168); a finite Borel
index gives the patch in the message (`exists_px`).
-/

open MeasureTheory ProbabilityTheory Set Filter Metric Matrix
open scoped ENNReal NNReal MatrixGroups

namespace RationalBilliards
namespace Sat12Mix

section Grid

open ExperimentCore DiscreteAssembly DiscreteLoss MixedAssembly MixedRelCounts StratumMixed Sat11Com

/-- **The facts of the skeleton of the stage** (proved: `gridGiven_mixSkel21`): the chart norms
(tex 3721–3723), the continuation (tex 3763–3771) and the radius of the current rows (tex 3922),
the composition of the matrices (tex 4012), the outcome as a pair (tex 3615–3616) -/
structure GridGiven {K : MixedConstants} {p₀ : ℝ} (S : Skeleton K.dc p₀) : Prop where
  norm : GridNorm S K.C
  cont : GridCont S K.a₀ K.C₀
  hret_out : ∀ N j j' ω, S.retMat j' ω = S.retMat j ω * S.mat (S.out N j j' ω)
  hout_code : ∀ o o', S.A o = S.A o' → S.msgOf o = S.msgOf o' → o = o'
  /-- the second rows are transported, `y_{j+l} = e^l A y_j` (tex 3719–3720) -/
  row : ∀ N j l, ∀ ω ∈ S.Ret N j ∩ S.Ret N (j + l),
    S.y N (j + l) ω = (Real.exp l • S.A (S.out N j (j + l) ω)) *ᵥ S.y N j ω

/-- **The coding and the counts of Section 10.5**: the fields of `StratumMixed.MixedGrid` that are
not facts of the skeleton (`GridGiven`); classes and tex lines as there -/
structure MixedGridC {K : MixedConstants} {p₀ : ℝ} {S : Skeleton K.dc p₀} {h : ℕ}
    (Mo : MixedObjects S h) where
  /-- (tex 4452–4459, derived in the paper from the pairing with `F/G`) "Since `A` fixes `z₀` and
  carries the actual mixed vector to its next representative modulo `Ê_{ℓ,1}`, we have
  `A p̂ ≡ (α₁/α) p̂₁`, `e^{-h} ≪ |α₁/α| ≪ e^h`.  For the inequalities, take the absolute quotient
  by `E_ℓ` at the two ends, and use bounded frames and both compact norm bounds" (tex 4452–4459);
  `α` is finite and nonzero on the retained visits -/
  hratio : ∀ N j, ∀ ω ∈ S.Ret N j ∩ S.Ret N (j + h), Mo.alpha j ω ≠ 0 ∧
    |Mo.alpha (j + h) ω| ≤ K.Cα * Real.exp h * |Mo.alpha j ω| ∧
    |Mo.alpha j ω| ≤ K.Cα * Real.exp h * |Mo.alpha (j + h) ω|
  /-- (D) keys of a message: coarse patches, sign and bin of `α`, second-row bin -/
  α : Type
  [dα : DecidableEq α]
  key : S.Msg → α
  /-- (D) the two meshes of the matching rule: "the plane `D̄` at mesh comparable to `cd|α|`
  fixed by this bin, and the `Q'` graph at mesh `c_r d`" (tex 4174–4175); smooth coordinates
  `z₁` of `D̄`, `z₂` of the `Q'` graph, mesh sides `r`, `t` fixed by the key -/
  n₁ : ℕ
  n₂ : ℕ
  z₁ : S.Msg → Fin n₁ → ℝ
  z₂ : S.Msg → Fin n₂ → ℝ
  r : α → ℝ
  t : α → ℝ
  hr : ∀ k, 0 < r k
  ht : ∀ k, 0 < t k
  /-- (D) a message is its key and the two cells of its coordinates -/
  hmsg_code : ∀ μ μ', key μ = key μ' → bin (r (key μ)) (z₁ μ) = bin (r (key μ')) (z₁ μ') →
    bin (t (key μ)) (z₂ μ) = bin (t (key μ')) (z₂ μ') → μ = μ'
  /-- (tex 4168, 4474) at a fixed matrix, next row bin and next sign and bin of `α`, the keys range
  over the coarse patches only ("Compactness gives a finite family", tex 4168) -/
  Cp : ℝ
  hkey_cell : ∀ N j (T : Finset S.X), (∀ ω ∈ T, ω ∈ S.Ret N j ∩ S.Ret N (j + h)) →
    (∀ ω ∈ T, ∀ ω' ∈ T, (S.A (S.out N j (j + h) ω), Mo.rowBin (S.msgOf (S.out N j (j + h) ω))) =
      (S.A (S.out N j (j + h) ω'), Mo.rowBin (S.msgOf (S.out N j (j + h) ω')))) →
    (∀ ω ∈ T, ∀ ω' ∈ T, Mo.msgBin (S.msgOf (S.out N j (j + h) ω)) =
      Mo.msgBin (S.msgOf (S.out N j (j + h) ω'))) →
    ((T.image fun ω => key (S.msgOf (S.out N j (j + h) ω))).card : ℝ) ≤ Cp
  /-- (D) the cell coding of the messages used for gaps ("Gaps and parameters", Section 9.3):
  smooth coordinates `zG` of the next planes and the mesh `rG` fixed by the key -/
  n : ℕ
  zG : S.Msg → Fin n → ℝ
  rG : α → ℝ
  hrG : ∀ k, 0 < rG k
  hmsg_codeG : ∀ μ μ', key μ = key μ' → bin (rG (key μ)) (zG μ) = bin (rG (key μ')) (zG μ') →
    μ = μ'
  /-- (tex 4452–4459, 4474) "There are `O(1+h)` choices of sign and logarithmic bin" (tex 4474),
  with `l` in place of `h`, **for one current message** and one pair of matrix and next row bin
  ("Fix the two patches, the current message and one partner label", tex 4419; Section 9.3: "For
  each matrix and next patch there are `O(1+l)` scale indices").  The common current message fixes
  the current sign and bin of `α`; the next bin then differs from it by `log|α₁/α| = O(l)`
  (`hratio` with `l` in place of `h`).  Without it the sources of one matrix range over all current
  bins, whose number is not bounded in `j`. -/
  Ckl : ℝ
  hkey_gap : ∀ N j l (T : Finset S.X), h < l → (∀ ω ∈ T, ω ∈ S.Ret N j ∩ S.Ret N (j + l)) →
    (∀ ω ∈ T, ∀ ω' ∈ T, S.msg N j ω = S.msg N j ω') →
    (∀ ω ∈ T, ∀ ω' ∈ T, S.A (S.out N j (j + l) ω) = S.A (S.out N j (j + l) ω') ∧
      bin Mo.ρb ((Real.exp l • S.A (S.out N j (j + l) ω)) *ᵥ S.y N j ω) =
        bin Mo.ρb ((Real.exp l • S.A (S.out N j (j + l) ω')) *ᵥ S.y N j ω')) →
    ((T.image fun ω => key (S.msgOf (S.out N j (j + l) ω))).card : ℝ) ≤ Ckl * (1 + l)
  /-- (tex 3933–3937, 4452–4475) "the projected planes have diameter at most `O(e^{4l})` in units
  of their new mesh", for one current message and one pair of matrix and next row bin.  The sources
  of `T` can have different ergodic labels: the coordinates `zG` must be label-free (the plane `D̃`
  in a chart of `V`, or of `V/Q'` in frames fixed by the coarse patches of the message) -/
  Rg : ℝ
  hRg : 0 ≤ Rg
  hnear_gap : ∀ N j l (T : Finset S.X), h < l → (∀ ω ∈ T, ω ∈ S.Ret N j ∩ S.Ret N (j + l)) →
    (∀ ω ∈ T, ∀ ω' ∈ T, S.msg N j ω = S.msg N j ω') →
    (∀ ω ∈ T, ∀ ω' ∈ T, S.A (S.out N j (j + l) ω) = S.A (S.out N j (j + l) ω') ∧
      bin Mo.ρb ((Real.exp l • S.A (S.out N j (j + l) ω)) *ᵥ S.y N j ω) =
        bin Mo.ρb ((Real.exp l • S.A (S.out N j (j + l) ω')) *ᵥ S.y N j ω')) →
    ∀ k, ∃ ctr : Fin n → ℝ, ∀ ω ∈ T, key (S.msgOf (S.out N j (j + l) ω)) = k →
      ∀ i, |zG (S.msgOf (S.out N j (j + l) ω)) i - ctr i| ≤ Rg * Real.exp (4 * l) * rG k
  /-- (D) keys and terminal-row coordinates of an initialization ("send the initial cells
  outright", tex 3943) -/
  β : Type
  [dβ : DecidableEq β]
  nI : ℕ
  keyI : S.O → β
  zt : S.O → Fin nI → ℝ
  cr : ℝ
  hcr : 0 < cr
  /-- (D + G, Convention 7.1) "subdivide the two terminal rows at scale `O(e^{-2l})` to specify the
first matrix by continuation" (tex 3943–3945), **for the initial outcomes of the visit `l`**. -/
  hinit_code : ∀ (N l : ℕ) (ω ω' : S.X), ω ∈ S.Ret N l → ω' ∈ S.Ret N l →
    keyI (S.init N l ω) = keyI (S.init N l ω') →
    bin (cr * Real.exp (-(2 * l))) (zt (S.init N l ω)) =
      bin (cr * Real.exp (-(2 * l))) (zt (S.init N l ω')) → S.init N l ω = S.init N l ω'
  /-- (tex 3943–3947) "This costs the same linear rate, plus a fixed parameter cost once.  The
  plane depths are `O(l+1)` on the compact bounds" (tex 3943–3947) -/
  Cst : ℝ
  Bk : ℝ
  hkeyI : ∀ N l (T : Finset S.X), (∀ ω ∈ T, ω ∈ S.Ret N l) →
    ((T.image fun ω => keyI (S.init N l ω)).card : ℝ) ≤ Cst * (1 + l) * Real.exp (Bk * l)
  /-- (G) the terminal rows lie in a fixed compact box (tex 2848) -/
  ctrI : Fin nI → ℝ
  Rt : ℝ
  hRt : 0 ≤ Rt
  hbox : ∀ N l, ∀ ω ∈ S.Ret N l, ∀ i, |zt (S.init N l ω) i - ctrI i| ≤ Rt

attribute [instance] MixedGridC.dα MixedGridC.dβ

namespace MixedGridC

variable {K : MixedConstants} {p₀ : ℝ} {S : Skeleton K.dc p₀} {h : ℕ} {Mo : MixedObjects S h}

/-- the radius of the current rows: for `ℓ > 0` the message has the bin of the row, of side `ρ_b`
(tex 4437–4447); for `ℓ = 0` it is `ρ_b = 1` and the cell of the chart -/
theorem hrad_of_given (H : GridGiven S) (h1 : Mo.binned ≠ true → Mo.ρb = 1)
    (hdC : (K.d : ℝ) ≤ K.C₀ ^ 2) (N j : ℕ) (ω ω' : S.X) (hω : ω ∈ S.Ret N j) (hω' : ω' ∈ S.Ret N j)
    (hm : S.msg N j ω = S.msg N j ω') : nsq (S.y N j ω - S.y N j ω') ≤ (K.C₀ * Mo.ρb) ^ 2 := by
  by_cases hb : Mo.binned = true
  · have e : bin Mo.ρb (S.y N j ω) = bin Mo.ρb (S.y N j ω') := by
      rw [← Mo.hcurBin hb N j ω hω, ← Mo.hcurBin hb N j ω' hω', hm]
    refine (sq_le_of_bin_eq Mo.hρb e).trans ?_
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right hdC (sq_nonneg _)
  · rw [h1 hb, mul_one]
    exact H.cont.2 N j ω ω' hω hω' hm

/-- **The chart grid from the facts of the skeleton** -/
def toGrid (G : MixedGridC Mo) (H : GridGiven S) (h1 : Mo.binned ≠ true → Mo.ρb = 1)
    (hρ : Mo.ρb ≤ 1) (hdC : (K.d : ℝ) ≤ K.C₀ ^ 2) : MixedGrid Mo :=
  { G with
    hret_out := fun N j j' ω _ => H.hret_out N j j' ω
    hout_code := H.hout_code
    hinv := H.norm.hinv (K := K.dc) h
    hup := H.norm.hup (K := K.dc) h
    Cj := K.C + 1
    hCj := by have := K.hC; linarith
    hjac := H.norm.hjac (K := K.dc) h
    hrad := hrad_of_given H h1 hdC
    hcont := fun N j l ω ω' _ hω hω' hm x hx hx' => by
      have h0 : (K.a₀ * Mo.ρb) ^ 2 ≤ K.a₀ ^ 2 := by
        rw [mul_pow]
        have h2 : Mo.ρb ^ 2 ≤ 1 := by nlinarith [Mo.hρb]
        nlinarith [sq_nonneg K.a₀]
      exact H.cont.1 N j l ω ω' hω hω' hm x (hx.trans h0) (hx'.trans h0) }

end MixedGridC

end Grid

/-! ## The facts hold for the skeleton of the mixed stage -/

section Skel

open Sat9Box Sat10Inc Sat11Com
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

/-- (D) **the cell of a message determines the patch and the coarse first-row cell** (tex
3600–3602: "the source patch and first-row cell"), for a given patch index and mesh, at the plaque
coordinates of hits only: those lie in `[0,1)^p` (tex 2943–2950). -/
def CellTie {P 𝒞 : Type} {p : ℕ} (cell : ℕ → ℕ → ℤ → (ℕ × P) × (Fin p → ℝ) → 𝒞) (pidx : P → ℕ)
    (δ : ℝ) : Prop :=
  ∀ N j m y y', (∀ k, y.2 k ∈ Ico (0 : ℝ) 1) → (∀ k, y'.2 k ∈ Ico (0 : ℝ) 1) →
    cell N j m y = cell N j m y' → pidx y.1.2 = pidx y'.1.2 ∧
    ChartRestStage.cellZ δ y.2 = ChartRestStage.cellZ δ y'.2

/-- **a finite Borel index gives the tie** (tex 3600–3602, 4168: finitely many cells) -/
theorem exists_px {P : Type} [MeasurableSpace P] {p : ℕ} (pidx : P → ℕ) (hp : Measurable pidx)
    (hf : (Set.range pidx).Finite) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (px : (ℕ × P) × (Fin p → ℝ) → ℕ) (N₀ : ℕ), Measurable px ∧ (∀ y, px y < N₀) ∧
      ∀ y y' : (ℕ × P) × (Fin p → ℝ), (∀ k, y.2 k ∈ Ico (0 : ℝ) 1) →
        (∀ k, y'.2 k ∈ Ico (0 : ℝ) 1) → px y = px y' → pidx y.1.2 = pidx y'.1.2 ∧
          ChartRestStage.cellZ δ y.2 = ChartRestStage.cellZ δ y'.2 := by
  classical
  obtain ⟨B, hB⟩ := hf.bddAbove
  let M : ℤ := ⌈1 / δ⌉
  have hM : 0 ≤ M := Int.ceil_nonneg (by positivity)
  -- the clipped code
  let cl : ℤ → Fin (M.toNat + 1) := fun z => ⟨min z.toNat M.toNat, by omega⟩
  let c : (ℕ × P) × (Fin p → ℝ) → Fin (B + 1) × (Fin p → Fin (M.toNat + 1)) := fun y =>
    (⟨pidx y.1.2, Nat.lt_succ_of_le (hB ⟨_, rfl⟩)⟩, fun k => cl (ChartRestStage.cellZ δ y.2 k))
  have hc1 : Measurable fun y : (ℕ × P) × (Fin p → ℝ) =>
      (⟨pidx y.1.2, Nat.lt_succ_of_le (hB ⟨_, rfl⟩)⟩ : Fin (B + 1)) := by
      refine measurable_to_countable' fun x => ?_
      have : (fun y : (ℕ × P) × (Fin p → ℝ) =>
          (⟨pidx y.1.2, Nat.lt_succ_of_le (hB ⟨_, rfl⟩)⟩ : Fin (B + 1))) ⁻¹' {x} =
          (fun y => pidx y.1.2) ⁻¹' {x.1} := by ext y; simp [Fin.ext_iff]
      rw [this]
      exact (hp.comp (measurable_snd.comp measurable_fst)) (measurableSet_singleton _)
  have hc : Measurable c := hc1.prodMk (measurable_pi_iff.2 fun k =>
    (Measurable.of_discrete (f := cl)).comp ((measurable_pi_apply k).comp
      (ChartRestStage.measurable_cellZ δ measurable_snd)))
  let e := Fintype.equivFin (Fin (B + 1) × (Fin p → Fin (M.toNat + 1)))
  refine ⟨fun y => (e (c y)).1, _, (Measurable.of_discrete (f := fun x => (e x).1)).comp hc,
    fun y => (e (c y)).2, fun y y' hy hy' h => ?_⟩
  have h1 : c y = c y' := e.injective (Fin.ext h)
  have h2 := Prod.ext_iff.1 h1
  refine ⟨congrArg Fin.val h2.1, funext fun k => ?_⟩
  have h3 := congrArg Fin.val (congrFun h2.2 k)
  have key : ∀ x : ℝ, x ∈ Ico (0 : ℝ) 1 → 0 ≤ ⌊x / δ⌋ ∧ ⌊x / δ⌋ ≤ M := fun x hx =>
    ⟨Int.floor_nonneg.2 (div_nonneg hx.1 hδ.le), (Int.floor_le_floor
      (div_le_div_of_nonneg_right hx.2.le hδ.le)).trans (Int.floor_le_ceil _)⟩
  have h4 := key _ (hy k)
  have h5 := key _ (hy' k)
  have h6 : min (⌊y.2 k / δ⌋).toNat M.toNat = min (⌊y'.2 k / δ⌋).toNat M.toNat := h3
  show ⌊y.2 k / δ⌋ = ⌊y'.2 k / δ⌋
  omega

variable {I : StratumInputs 𝔐 μ} {Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)} {p : ℕ}
  {lab : unitAreaLocus A → Measure (unitAreaLocus A)}
  {Wst : Measure (unitAreaLocus A) → I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)}
  {ν : Measure (unitAreaLocus A)} [IsFiniteMeasure ν]
  {S : Set (Measure (unitAreaLocus A))} [Fact (ν (lab ⁻¹' S) ≠ 0)]

/-- **The facts `GridGiven` for the skeleton of the mixed stage** (tex 2943–2957, 3600–3616,
3718–3723, 3763–3771): for a retained set `Kr` over regular points there are constants `c, a, R, δ`
and a Borel patch index with finitely many values such that they hold for every skeleton whose
constants, cells, retained set and sources are adapted to them. the proof is by compactness; the
finiteness of the index is new. -/
theorem gridGiven_mixSkel21 (hlb : SysLB 𝔐 μ) (I7 : Sec7Inputs I.G) (hι : SecIotaBdd I.G)
    (D : AtlasData I.G lab Wst p) {Kr : Set ((ℕ × (atl D Wf).𝒜) × (Fin p → ℝ))}
    (hKr : RetReg (atl D Wf) Kr) :
    ∃ (c a R δ : ℝ) (pidx : Code I.G → ℕ), 0 < a ∧ 0 ≤ R ∧ 0 < δ ∧ Measurable pidx ∧
    (Set.range pidx).Finite ∧
    ∀ {hνM : ν (μ.support)ᶜ = 0}
    {hνC : ∀ᵐ x ∂ν, ∀ q : I.G.Mt, I.G.pr q = x → I.G.comp q ∈ I.G.completeC}
    {hL : LabelData ν lab} {hS : MeasurableSet S}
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
    {hOKp : ∀ i j, MeasurableSet {l | OKp i j l}},
    c ≤ K.C → K.a₀ ≤ a → R ≤ K.C₀ → Kc ⊆ Kr → Gs ⊆ I.G.good → CellTie cell pidx δ →
      GridGiven (mixSkel21 I (atl D Wf) ν hνM hνC lab hL S hS Rc cell hcell binOf hbin
        hd hE O Tp hOK hGbm jl hKc hGs hBad M OKp hOKp) := by
  have hIco : ∀ j ω, PlaqueAtlasT.earlyPt (atl D Wf) j ω ∈ PlaqueAtlasT.hitReg (atl D Wf) j →
      ∀ k, (PlaqueAtlasT.earlyPt (atl D Wf) j ω).2 k ∈ Ico (0 : ℝ) 1 := fun j ω h k => by
    have hg := ((atl D Wf).earlyPt_mem_iff j ω).1
      ((PlaqueAtlasT.earlyPt_mem_iff (atl D Wf) j ω).1 h)
    have h2 : (atl D Wf).earlyPt j ω = D.rd (I.G.sec (SL2.aSL (-(j : ℝ)) • ω)) := by
      simp only [PlaqueAtlas.earlyPt, hg, ↓reduceIte]; rfl
    rw [D.rd_of_complete hg.2] at h2
    have h3 : (PlaqueAtlasT.earlyPt (atl D Wf) j ω).2 =
        D.zq (I.G.sec (SL2.aSL (-(j : ℝ)) • ω)) := congrArg Prod.snd h2
    rw [h3]
    exact D.zq_mem _ k
  obtain ⟨C₀, C, ρ, r, a, δ, pidx, hT, hr, ha, hδ, hpm, hpf, hcb, hb, hs⟩ :=
    exists_gridConst_fin hlb I7 hι D hKr
  refine ⟨max 1 (Real.sqrt (I.G.V.dV * C)), a, Real.sqrt I.G.V.dV * r, δ, pidx, ha,
    mul_nonneg (Real.sqrt_nonneg _) hr.le, hδ, hpm, hpf, ?_⟩
  intro hνM hνC hL hS Bst Rc 𝒞 _ _ _ cell hcell binOf hbin K hd Es hE d₀ O Tp hOK Gb hGbm jl Kc hKc
      Gs hGs Bad hBad pm M OKp hOKp hc hKa hRC hKcr hGsg hcellp
  have hcont : GridCont (mixSkel21 I (atl D Wf) ν hνM hνC lab hL S hS Rc cell hcell binOf hbin
        hd hE O Tp hOK hGbm jl hKc hGs hBad M OKp hOKp) a (Real.sqrt I.G.V.dV * r) :=
    gridCont_mixSkel21 hr.le ha.le hcb
      (fun j ω h h' => hb j ω h (hKcr h')) (fun N j ω h => hGsg (ret_mixSkel21 h).2.2)
      fun N j ω ω' h h' hm => by
        have h1 := ret_mixSkel21 h
        have h2 := ret_mixSkel21 h'
        have h3 : (_, _) = ((_, _) : ℤ × 𝒞) := hm
        obtain ⟨h4, h5⟩ := Prod.ext_iff.1 h3
        simp only at h4 h5
        rw [h4] at h5
        obtain ⟨h6, h7⟩ := hcellp _ _ _ _ _ (hIco j ω h1.1) (hIco j ω' h2.1) h5
        exact hs j ω ω' h1.1 h2.1 (hKcr h1.2.1) (hKcr h2.2.1) h6 h7
  refine ⟨gridNorm_mixSkel21 subset_rfl hT ((le_max_left _ _).trans hc) ((le_max_right _ _).trans
      hc) fun j ω h h' => hb j ω h (hKcr h'), ⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · intro N j l ω ω' hω hω' hm x h1 h2
    have h0 : K.a₀ ^ 2 ≤ a ^ 2 := pow_le_pow_left₀ K.ha₀.le hKa 2
    exact hcont.1 N j l ω ω' hω hω' hm x (h1.trans h0) (h2.trans h0)
  · intro N j ω ω' hω hω' hm
    exact (hcont.2 N j ω ω' hω hω' hm).trans
      (pow_le_pow_left₀ (mul_nonneg (Real.sqrt_nonneg _) hr.le) hRC 2)
  · intro N j j' ω
    exact codingOf_hret_out I.G (stageCR (atl D Wf) ν hνM hνC lab S Rc) cell hd lab hcell binOf
      hbin N j j' ω
  · intro o o' h1 h2
    exact codingOf_hout_code I.G (stageCR (atl D Wf) ν hνM hνC lab S Rc) cell hd lab hcell binOf
      hbin o o' h1 h2
  · intro N j l ω hω
    have h1 := codingOf_y_out I.G (stageCR (atl D Wf) ν hνM hνC lab S Rc) cell hd lab hcell binOf
      hbin N j (j + l) (hGsg (ret_mixSkel21 hω.1).2.2)
    have e : (((j + l : ℕ) : ℝ) - j) = l := by push_cast; ring
    rw [e] at h1
    rw [Matrix.smul_mulVec]
    exact h1

end Skel

end Sat12Mix
end RationalBilliards
