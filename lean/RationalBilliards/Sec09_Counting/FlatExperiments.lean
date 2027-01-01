/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec09_Counting.DiscreteSkeleton
import RationalBilliards.Sec11_Relative.Assembly
import RationalBilliards.Sec05_Flags.PrefixRelativeRow

/-!
# The experiments of the mixed and the relative case with one flat experiment per patch

The patch combination of Sections 8.1, 8.2 and 9 (tex 2937–2990, 3680–3691, 4053–4066) for
Propositions 10.3 and 11.1: the skeletons whose message contains the selected patch
(`MixRel21.mixSkel21`, `MixRel21.relSkel21`), the success indicator `s = ∑ᵢ uᵢ qᵢ` (`PatchMsg.sI`,
with `sI_le`), and the relative experiment with the averaged loss given directly.
-/

open MeasureTheory Set Filter Matrix ProbabilityTheory
open scoped ENNReal NNReal MatrixGroups CompactlySupported Topology BoundedContinuousFunction

namespace RationalBilliards

/-! ## 1. The patch layer with the tests of each patch -/

namespace DiscreteBuilder21.PatchMsg

open ExperimentCore DiscreteAssembly DiscreteLoss PatchCharts StratumSkel StratumDisc

section PatchTests

variable {X Msg Pt : Type} [MeasurableSpace X] [MeasurableSpace Pt]
  {W : ℕ → X → ℝ} {Bst : ℝ} {Hs : ℕ → Set X} {msg : ℕ → ℕ → X → Msg}
  {lab : X → Measure X} {p : ℕ} {Y : Type} [MeasurableSpace Y]
  (M : PatchMsg (Pt := Pt) W Bst Hs msg lab p Y)

lemma measurable_v (hW : ∀ i, Measurable (W i)) (i : Fin M.Kp) (N j : ℕ) :
    Measurable (M.v i N j) :=
  (measurable_mjOf hW Bst (fun i' => M.hιp i i' (M.hHcp i i')) N j).prodMk
    (measurable_fst.comp (M.hιp i j))

/-- **the success set of the patch `i` with its own tests**: a hit of the patch `i` whose test
`OKp i` (computed from the data revealed in the patch) passes, with the corrected partner read in
the patch retained ("Its success set … consists of the partners for which the correction of
Section 8.3 and all joint tests succeed"; "form the hit processes … separately in a finite family
of cube patches before selecting among overlaps", tex 3683) -/
def sucI (OKp : Fin M.Kp → ℕ → (ℤ × M.𝒜p) × Pt → Prop) (Bad : Set Y) (i : Fin M.Kp) (N j : ℕ) :
    Set (X × Pt) :=
  {x | x.1 ∈ M.A j i ∧ OKp i j (M.v i N j x.1, x.2)} ∩ (M.Φp i N j ⁻¹' Bad)ᶜ

lemma measurableSet_sucI (hW : ∀ i, Measurable (W i))
    {OKp : Fin M.Kp → ℕ → (ℤ × M.𝒜p) × Pt → Prop}
    (hOKp : ∀ i j, MeasurableSet {l | OKp i j l}) {Bad : Set Y} (hBad : MeasurableSet Bad)
    (i : Fin M.Kp) (N j : ℕ) : MeasurableSet (M.sucI OKp Bad i N j) := by
  have h1 : MeasurableSet {x : X × Pt | x.1 ∈ M.A j i} :=
    measurable_fst (M.measurableSet_A j i)
  have h2 : MeasurableSet {x : X × Pt | OKp i j (M.v i N j x.1, x.2)} :=
    (((M.measurable_v hW i N j).comp measurable_fst).prodMk measurable_snd) (hOKp i j)
  exact (h1.inter h2).inter ((M.hΦp i N j) hBad).compl

/-- the success probability of the patch `i` with its own tests, computed with its kernel -/
noncomputable def qI (OKp : Fin M.Kp → ℕ → (ℤ × M.𝒜p) × Pt → Prop) (Bad : Set Y)
    (i : Fin M.Kp) (N j : ℕ) (ω : X) : ℝ :=
  (M.κp i N j (M.v i N j ω) (Prod.mk ω ⁻¹' M.sucI OKp Bad i N j)).toReal

/-- **the success indicator with the selected patch and the tests of the patches**:
`s_j = ∑ᵢ uᵢ qᵢ`, `uᵢ` the selection of the first patch hitting a retained source -/
noncomputable def sI (G : ℕ → ℕ → Set X) (OKp : Fin M.Kp → ℕ → (ℤ × M.𝒜p) × Pt → Prop)
    (Bad : Set Y) (N j : ℕ) (ω : X) : ℝ :=
  ∑ i, selInd (M.A j) (G N j) i ω * M.qI OKp Bad i N j ω

lemma qI_mem (OKp : Fin M.Kp → ℕ → (ℤ × M.𝒜p) × Pt → Prop) (Bad : Set Y) (i : Fin M.Kp)
    (N j : ℕ) (ω : X) : M.qI OKp Bad i N j ω ∈ Icc (0 : ℝ) 1 :=
  ⟨ENNReal.toReal_nonneg,
    ENNReal.toReal_le_of_le_ofReal zero_le_one prob_le_one⟩

lemma measurable_qI (hW : ∀ i, Measurable (W i)) {OKp : Fin M.Kp → ℕ → (ℤ × M.𝒜p) × Pt → Prop}
    (hOKp : ∀ i j, MeasurableSet {l | OKp i j l}) {Bad : Set Y} (hBad : MeasurableSet Bad)
    (i : Fin M.Kp) (N j : ℕ) : Measurable (M.qI OKp Bad i N j) :=
  (Kernel.measurable_kernel_prodMk_left
    (κ := (M.κp i N j).comap (M.v i N j) (M.measurable_v hW i N j))
    (M.measurableSet_sucI hW hOKp hBad i N j)).ennreal_toReal

lemma measurable_sI (hW : ∀ i, Measurable (W i)) {G : ℕ → ℕ → Set X}
    (hG : ∀ N j, MeasurableSet (G N j)) {OKp : Fin M.Kp → ℕ → (ℤ × M.𝒜p) × Pt → Prop}
    (hOKp : ∀ i j, MeasurableSet {l | OKp i j l}) {Bad : Set Y} (hBad : MeasurableSet Bad)
    (N j : ℕ) : Measurable (M.sI G OKp Bad N j) :=
  Finset.measurable_sum _ fun i _ =>
    (measurable_selInd (M.measurableSet_A j) (hG N j) i).mul
      (M.measurable_qI hW hOKp hBad i N j)

lemma sI_mem (G : ℕ → ℕ → Set X) (OKp : Fin M.Kp → ℕ → (ℤ × M.𝒜p) × Pt → Prop) (Bad : Set Y)
    (N j : ℕ) (ω : X) : M.sI G OKp Bad N j ω ∈ Icc (0 : ℝ) 1 := by
  refine ⟨Finset.sum_nonneg fun i _ => mul_nonneg (selInd_mem_Icc _ _ i ω).1
    (M.qI_mem OKp Bad i N j ω).1, ?_⟩
  calc M.sI G OKp Bad N j ω ≤ ∑ i, selInd (M.A j) (G N j) i ω :=
        Finset.sum_le_sum fun i _ => mul_le_of_le_one_right (selInd_mem_Icc _ _ i ω).1
          (M.qI_mem OKp Bad i N j ω).2
    _ ≤ 1 := sum_selInd_le_one _ _ ω

lemma mem_of_sI_pos {G : ℕ → ℕ → Set X} {OKp : Fin M.Kp → ℕ → (ℤ × M.𝒜p) × Pt → Prop}
    {Bad : Set Y} {N j : ℕ} {ω : X} (h : 0 < M.sI G OKp Bad N j ω) : ω ∈ G N j := by
  by_contra hω
  have : M.sI G OKp Bad N j ω = 0 := Finset.sum_eq_zero fun i _ => by
    have h0 : selInd (M.A j) (G N j) i ω = 0 := by
      unfold selInd
      refine indicator_of_notMem ?_ _
      rintro ⟨⟨hG, -⟩, -⟩
      exact hω hG
    rw [h0, zero_mul]
  exact lt_irrefl _ (this ▸ h)

/-- **`s ≤ q^suc` for the kernel of the message** (the field `hs_le` of the skeleton), as
`PatchMsg.sP_le` with the tests of each patch: at a source of label `ζ` retained in a hit, the
selected patch `i` is named in the message (`hbinP`), so the kernel of the message is the kernel of
the patch `i` at its revealed data. -/
theorem sI_le (G : ℕ → ℕ → Set X) (hGH : ∀ N j, G N j ⊆ Hs j)
    (OKp : Fin M.Kp → ℕ → (ℤ × M.𝒜p) × Pt → Prop) (Bad : Set Y) (N : ℕ) (ζ : X) (j : ℕ)
    (ω : X) (hω : lab ω = lab ζ) :
    ENNReal.ofReal (M.sI G OKp Bad N j ω) ≤
      M.κm N ζ j (msg N j ω) (⋃ i, Prod.mk ω ⁻¹' M.sucI OKp Bad i N j) := by
  set c : ℝ := (M.κm N ζ j (msg N j ω) (⋃ i, Prod.mk ω ⁻¹' M.sucI OKp Bad i N j)).toReal
    with hc
  have hq : ∀ i, 0 < selInd (M.A j) (G N j) i ω → M.qI OKp Bad i N j ω ≤ c := by
    intro i hi
    obtain ⟨hG, hA, hfirst⟩ := M.mem_of_selInd_pos hi
    have hb := M.hbinP N j ζ i ω hω (hGH N j hG) hA hfirst
    have e : M.κm N ζ j (msg N j ω) = M.κp i N j (M.v i N j ω) := by
      unfold PatchMsg.κm PatchMsg.κp
      rw [hb]
      simp only [Option.elim, Kernel.comap_apply]
      rfl
    rw [hc, e]
    unfold qI
    exact ENNReal.toReal_mono (measure_ne_top _ _)
      (measure_mono (subset_iUnion (fun i => Prod.mk ω ⁻¹' M.sucI OKp Bad i N j) i))
  have hle : M.sI G OKp Bad N j ω ≤ c := by
    calc M.sI G OKp Bad N j ω ≤ ∑ i, selInd (M.A j) (G N j) i ω * c := by
          refine Finset.sum_le_sum fun i _ => ?_
          rcases (selInd_mem_Icc (M.A j) (G N j) i ω).1.lt_or_eq with hpos | hzero
          · exact mul_le_mul_of_nonneg_left (hq i hpos) hpos.le
          · rw [← hzero, zero_mul, zero_mul]
      _ = (∑ i, selInd (M.A j) (G N j) i ω) * c := by rw [Finset.sum_mul]
      _ ≤ 1 * c := mul_le_mul_of_nonneg_right (sum_selInd_le_one _ _ ω) ENNReal.toReal_nonneg
      _ = c := one_mul c
  calc ENNReal.ofReal (M.sI G OKp Bad N j ω) ≤ ENNReal.ofReal c := ENNReal.ofReal_le_ofReal hle
    _ = _ := ENNReal.ofReal_toReal (measure_ne_top _ _)

end PatchTests

end DiscreteBuilder21.PatchMsg

/-! ## 5. The mixed stages -/

namespace MixRel21

open StageChartsV2 StageForecastV3
open LabelMeas
open MixedForecast MixedCase StratumMixed MixedAssembly StageMixedV6
open Dynamics Moduli StratumCharts StageCodingV3 StageIncV3 StageLossV4
open StratumSkel StratumDisc StratumDisc2 ExperimentCore DiscreteAssembly StratumExp Thm18
  Thm18.StratumInputs Meas77 StageTestsV4 StageGoodBlocks
open DiscreteLoss PatchCharts DiscreteBuilder21

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)} {𝔐 : SurfaceModel g κ A}

section Skel21

/-- **The skeleton of Section 10 with the selected patch in the message** (Definition 9.1 with
(c)(1) "the chart and frame patches, including the choice among overlaps" and (d) "computed with
the prescribed kernel for that candidate's message"): the pinned skeleton `mixSkel` (retained
visits, messages, outcomes, matrices of the plaque coding at the zero depth) with
* the success indicator `s_j = ∑ᵢ uᵢ qᵢ` (`PatchMsg.sI`): `uᵢ` the selection of the first patch
  hitting a retained source, `qᵢ` the success probability with the kernel and the tests of the
  patch `i`;
* the kernel of a message: the kernel of the patch named in the message (`PatchMsg.κm`);
* the success sets: a hit of some patch whose tests pass, with the corrected partner read in that
  patch retained (`PatchMsg.sucI`). The dimension `pm` of the first-row coordinate of the patches
  is free: the patches of the mixed case are on the enlarged sections, of dimension `p + 1` ("Use
  earlier cubes … now on the enlarged sections", tex 4279). -/
noncomputable abbrev mixSkel21 (I : StratumInputs 𝔐 μ)
    {Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)} {p : ℕ} (P : PlaqueAtlas I.G Wf p)
    (ν : Measure (unitAreaLocus A)) [IsFiniteMeasure ν] (hνM : ν (μ.support)ᶜ = 0)
    (hνC : ∀ᵐ x ∂ν, ∀ q : I.G.Mt, I.G.pr q = x → I.G.comp q ∈ I.G.completeC)
    (lab : unitAreaLocus A → Measure (unitAreaLocus A)) (hL : LabelData ν lab)
    (S : Set (Measure (unitAreaLocus A))) (hS : MeasurableSet S) [Fact (ν (lab ⁻¹' S) ≠ 0)]
    {Bst : ℝ} (R : ChartRestV2 P (stageMeas ν lab S) (W0 A) Bst)
    {𝒞 : Type} [Countable 𝒞] [MeasurableSpace 𝒞] [MeasurableSingletonClass 𝒞]
    (cell : ℕ → ℕ → ℤ → (ℕ × P.𝒜) × (Fin p → ℝ) → 𝒞) (hcell : ∀ N j m, Measurable (cell N j m))
    (binOf : ℕ → ℕ → unitAreaLocus A → ℤ × 𝒞 → R.𝒲)
    (hbin : ∀ N j (ζ : unitAreaLocus A),
      ∀ ω ∈ {w | lab w = lab ζ} ∩ (stageCR P ν hνM hνC lab S R).Hs j,
        binOf N j ζ (msgS (stageCR P ν hνM hνC lab S R) cell N j ω) =
          (stageCR P ν hνM hνC lab S R).ψ N j ((stageCR P ν hνM hνC lab S R).mj N j ω)
            ((stageCR P ν hνM hνC lab S R).ι j ω).1)
    {K : MixedConstants} (hd : K.dc.d = I.G.V.dV) {E : Set (unitAreaLocus A)}
    (hE : MeasurableSet E) {d₀ : ℕ} (O : MixTestObj (stageCR P ν hνM hνC lab S R) d₀)
    (Tp : MixPar) (hOK : ∀ j, MeasurableSet {w | O.OK Tp j w})
    {Gb : ℕ → Set (unitAreaLocus A)} (hGbm : ∀ j, MeasurableSet (Gb j)) (jl : ℕ)
    {Kc : Set ((ℕ × P.𝒜) × (Fin p → ℝ))} (hKc : MeasurableSet Kc)
    {Gs : Set (unitAreaLocus A)} (hGs : MeasurableSet Gs)
    {Bad : Set ((ℕ × P.𝒜) × (Fin p → ℝ))} (hBad : MeasurableSet Bad)
    {pm : ℕ} (M : PatchMsg (Pt := ℕ × P.𝒜) (W0 A) Bst (stageCR P ν hνM hνC lab S R).Hs
      (msgS (stageCR P ν hνM hνC lab S R) cell) lab pm ((ℕ × P.𝒜) × (Fin p → ℝ)))
    (OKp : Fin M.Kp → ℕ → (ℤ × M.𝒜p) × (ℕ × P.𝒜) → Prop)
    (hOKp : ∀ i j, MeasurableSet {l | OKp i j l}) :
    Skeleton K.dc (stageMeas ν lab S E).toReal :=
  skelWith (mixSkel I P ν hνM hνC lab hL S hS R cell hcell binOf hbin hd hE O Tp hOK hGbm jl hKc
      hGs hBad)
    M.κm (hκf := fun N ζ j m => M.isFinite_κm N ζ j m) M.κm_univ_le
    (fun N j ω => ⋃ i, Prod.mk ω ⁻¹' M.sucI OKp Bad i N j)
    (fun N j _ => MeasurableSet.iUnion fun i => measurable_prodMk_left
      (M.measurableSet_sucI (fun _ => measurable_const) hOKp hBad i N j))
    (M.sI (mixSkel I P ν hνM hνC lab hL S hS R cell hcell binOf hbin hd hE O Tp hOK hGbm jl hKc
      hGs hBad).Ret OKp Bad)
    (M.measurable_sI (fun _ => measurable_const)
      (mixSkel I P ν hνM hνC lab hL S hS R cell hcell binOf hbin hd hE O Tp hOK hGbm jl hKc
        hGs hBad).hRet hOKp hBad)
    (M.sI_mem _ _ _) (fun _ _ _ h => M.mem_of_sI_pos h)
    (fun N ζ j ω hω => M.sI_le _ (fun _ _ _ h => Set.mem_of_mem_inter_left h) _ Bad N ζ j ω hω)

end Skel21

end MixRel21

/-! ## 8. The relative builder: generic pieces -/

namespace MixRel21

open ExperimentCore DiscreteAssembly DiscreteLoss PatchCharts DiscreteBuilder21 StratumSkel
  StratumDisc

section ToExperimentR

open StratumDisc DiscreteAssembly RelAssembly MixedRelLoss StageRelV6

variable {K : DiscreteConstants} {p₀ : ℝ}

/-- **The relative experiment with the averaged loss given directly** (the field `hbudget`,
Convention 8.1); all other fields and hypotheses as there. Used with `hbudget` from the flat patch
experiments. -/
noncomputable def relExperiment_of_pinnedB (S : Skeleton K p₀) {h : ℕ} (G : ChartGrid S h)
    {I lamJ γ bud : ℝ}
    (hinc : ∀ N, ∀ᵐ ζ ∂S.P, ∀ (T : S.𝒯) (j : ℕ),
      S.ρc ζ (S.Ret N j ∩ S.retMat j ⁻¹' {T}) ≤ ENNReal.ofReal (K.Cinc * Real.exp (-((I - γ) * j))))
    (hcell : ∀ N ζ j m (T : Finset S.X),
      (∀ ω ∈ T, ω ∈ S.Lab ζ ∩ S.Ret N j ∩ S.Ret N (j + h) ∧ S.msg N j ω = m) →
      Set.InjOn (S.out N j (j + h)) T →
      (∀ ω ∈ T, ∀ ω' ∈ T, S.A (S.out N j (j + h) ω) = S.A (S.out N j (j + h) ω')) →
      ∀ᵐ a ∂(S.κ N ζ j m), (∀ ω ∈ T, a ∈ S.Suc N j ω) → (T.card : ℝ) ≤ K.Crest)
    (hplane : PlaneData S h lamJ γ)
    (hBg : 4 * G.n + 2 * K.d ≤ K.B) (hBi : G.Bk + 2 * G.nI ≤ K.B) (hq : 1 ≤ K.q)
    (hCgap : G.Ckl * (2 * G.Rg + 2) ^ G.n *
      (2 ^ K.d * (2 * (K.C₀ + K.C * K.a₀) / K.a₀) ^ K.d * G.Cj ^ K.d) ≤ K.Cgap)
    (hbudget : ∃ᶠ N : ℕ in atTop, meanLossN S.ρ S.E S.s N < bud) :
    RelExperiment K I lamJ γ p₀ bud h where
  X := S.X
  ρ := S.ρ
  Ξ := S.Ξ
  P := S.P
  hP := S.hP
  ρc := S.ρc
  hρc := S.hρc
  hρ := S.hρ
  Lab := S.Lab
  hLab := S.hLab
  E := S.E
  hE := S.hE
  hpE := S.hpE
  s := S.s
  hs := S.hs
  hs01 := S.hs01
  Ret := S.Ret
  hRet := S.hRet
  hsRet := S.hsRet
  Msg := S.Msg
  O := S.O
  𝒯 := S.𝒯
  msg := S.msg
  out := S.out
  init := S.init
  msgOf := S.msgOf
  mat := S.mat
  retMat := S.retMat
  hout := S.hout
  hinit := S.hinit
  hretm := S.hretm
  hmsg_out := S.hmsg_out
  hmsg_init := S.hmsg_init
  hret_init := S.hret_init
  hret_out := G.hret_out
  Pt := S.Pt
  κ := S.κ
  hκ := S.hκ
  Suc := S.Suc
  hSuc := S.hSuc
  hs_le := S.hs_le
  hinc := hinc
  hgapc := G.hgapc hBg hq hCgap
  Cinit := G.Cst * (2 * G.Rt / G.cr + 2) ^ G.nI
  hinitc := G.hinitc hBi hq
  A := S.A
  y := S.y
  hcell := hcell
  hpack := G.hpack (planeInput_of_planeData hplane)
  hbudget := hbudget

end ToExperimentR

end MixRel21

/-! ## 9. The relative stages -/

namespace MixRel21

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open Dynamics Moduli StratumCharts StageChartsV2 StageCodingV3 StageIncV3 StageLossV4
  StratumSkel StratumDisc StratumDisc2 ExperimentCore DiscreteAssembly StratumExp Thm18
  Thm18.StratumInputs Meas77 StageTestsV4 StageMixedV6 StageGoodBlocks StratumRel
  RelForecastTests RelAssembly RelDirections LabelMeas StageRelV6 StageRelV7
open RelFlat
open RelPrefix58
open RelCocyclePin CocyclePinS
open DiscreteLoss PatchCharts DiscreteBuilder21

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)} {𝔐 : SurfaceModel g κ A}

section RelSkel21

/-- **The skeleton of Section 11 with the selected patch in the message** (as `mixSkel21`, on the
pinned relative skeleton `relSkel`): the kernel of the patch named in the message, the success
indicator `s = ∑ᵢ uᵢ qᵢ` with the forecasts of the patches, the success set of the patches. -/
noncomputable abbrev relSkel21 (I : StratumInputs 𝔐 μ)
    {Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)} {p : ℕ} (P : PlaqueAtlas I.G Wf p)
    (ν : Measure (unitAreaLocus A)) [IsFiniteMeasure ν] (hνM : ν (μ.support)ᶜ = 0)
    (hνC : ∀ᵐ x ∂ν, ∀ q : I.G.Mt, I.G.pr q = x → I.G.comp q ∈ I.G.completeC)
    (lab : unitAreaLocus A → Measure (unitAreaLocus A)) (hL : LabelData ν lab)
    (S : Set (Measure (unitAreaLocus A))) (hS : MeasurableSet S) [Fact (ν (lab ⁻¹' S) ≠ 0)]
    {Bst : ℝ} (R : ChartRestV2 P (stageMeas ν lab S) (W0 A) Bst)
    {𝒞 : Type} [Countable 𝒞] [MeasurableSpace 𝒞] [MeasurableSingletonClass 𝒞]
    (cell : ℕ → ℕ → ℤ → (ℕ × P.𝒜) × (Fin p → ℝ) → 𝒞) (hcell : ∀ N j m, Measurable (cell N j m))
    (binOf : ℕ → ℕ → unitAreaLocus A → ℤ × 𝒞 → R.𝒲)
    (hbin : ∀ N j (ζ : unitAreaLocus A),
      ∀ ω ∈ {w | lab w = lab ζ} ∩ (stageCR P ν hνM hνC lab S R).Hs j,
        binOf N j ζ (msgS (stageCR P ν hνM hνC lab S R) cell N j ω) =
          (stageCR P ν hνM hνC lab S R).ψ N j ((stageCR P ν hνM hνC lab S R).mj N j ω)
            ((stageCR P ν hνM hνC lab S R).ι j ω).1)
    {K : DiscreteConstants} (hd : K.d = I.G.V.dV) {E : Set (unitAreaLocus A)}
    (hE : MeasurableSet E) (O : RelTestObj (stageCR P ν hνM hνC lab S R) K.d K.m) (h : ℕ)
    (hOK : ∀ j, MeasurableSet {w | O.OK h j w})
    {Gb : ℕ → Set (unitAreaLocus A)} (hGbm : ∀ j, MeasurableSet (Gb j)) (jl : ℕ)
    {Kc : Set ((ℕ × P.𝒜) × (Fin p → ℝ))} (hKc : MeasurableSet Kc)
    {Gs : Set (unitAreaLocus A)} (hGs : MeasurableSet Gs)
    {Bad : Set ((ℕ × P.𝒜) × (Fin p → ℝ))} (hBad : MeasurableSet Bad)
    (M : PatchMsg (Pt := ℕ × P.𝒜) (W0 A) Bst (stageCR P ν hνM hνC lab S R).Hs
      (msgS (stageCR P ν hνM hνC lab S R) cell) lab p ((ℕ × P.𝒜) × (Fin p → ℝ)))
    (OKp : Fin M.Kp → ℕ → (ℤ × M.𝒜p) × (ℕ × P.𝒜) → Prop)
    (hOKp : ∀ i j, MeasurableSet {l | OKp i j l}) :
    Skeleton K (stageMeas ν lab S E).toReal :=
  skelWith (relSkel I P ν hνM hνC lab hL S hS R cell hcell binOf hbin hd hE O h hOK hGbm jl hKc
      hGs hBad)
    M.κm (hκf := fun N ζ j m => M.isFinite_κm N ζ j m) M.κm_univ_le
    (fun N j ω => ⋃ i, Prod.mk ω ⁻¹' M.sucI OKp Bad i N j)
    (fun N j _ => MeasurableSet.iUnion fun i => measurable_prodMk_left
      (M.measurableSet_sucI (fun _ => measurable_const) hOKp hBad i N j))
    (M.sI (relSkel I P ν hνM hνC lab hL S hS R cell hcell binOf hbin hd hE O h hOK hGbm jl hKc
      hGs hBad).Ret OKp Bad)
    (M.measurable_sI (fun _ => measurable_const)
      (relSkel I P ν hνM hνC lab hL S hS R cell hcell binOf hbin hd hE O h hOK hGbm jl hKc
        hGs hBad).hRet hOKp hBad)
    (M.sI_mem _ _ _) (fun _ _ _ h => M.mem_of_sI_pos h)
    (fun N ζ j ω hω => M.sI_le _ (fun _ _ _ h => Set.mem_of_mem_inter_left h) _ Bad N ζ j ω hω)

/-- the chart grid of `relSkel21` from the pinned grid inputs -/
noncomputable def relGrid21 (I : StratumInputs 𝔐 μ)
    {Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)} {p : ℕ} (P : PlaqueAtlas I.G Wf p)
    (ν : Measure (unitAreaLocus A)) [IsFiniteMeasure ν] (hνM : ν (μ.support)ᶜ = 0)
    (hνC : ∀ᵐ x ∂ν, ∀ q : I.G.Mt, I.G.pr q = x → I.G.comp q ∈ I.G.completeC)
    (lab : unitAreaLocus A → Measure (unitAreaLocus A)) (hL : LabelData ν lab)
    (S : Set (Measure (unitAreaLocus A))) (hS : MeasurableSet S) [Fact (ν (lab ⁻¹' S) ≠ 0)]
    {Bst : ℝ} (R : ChartRestV2 P (stageMeas ν lab S) (W0 A) Bst)
    {𝒞 : Type} [Countable 𝒞] [MeasurableSpace 𝒞] [MeasurableSingletonClass 𝒞]
    (cell : ℕ → ℕ → ℤ → (ℕ × P.𝒜) × (Fin p → ℝ) → 𝒞) (hcell : ∀ N j m, Measurable (cell N j m))
    (binOf : ℕ → ℕ → unitAreaLocus A → ℤ × 𝒞 → R.𝒲)
    (hbin : ∀ N j (ζ : unitAreaLocus A),
      ∀ ω ∈ {w | lab w = lab ζ} ∩ (stageCR P ν hνM hνC lab S R).Hs j,
        binOf N j ζ (msgS (stageCR P ν hνM hνC lab S R) cell N j ω) =
          (stageCR P ν hνM hνC lab S R).ψ N j ((stageCR P ν hνM hνC lab S R).mj N j ω)
            ((stageCR P ν hνM hνC lab S R).ι j ω).1)
    {K : DiscreteConstants} (hd : K.d = I.G.V.dV) {E : Set (unitAreaLocus A)}
    (hE : MeasurableSet E) (O : RelTestObj (stageCR P ν hνM hνC lab S R) K.d K.m) (h : ℕ)
    (hOK : ∀ j, MeasurableSet {w | O.OK h j w})
    {Gb : ℕ → Set (unitAreaLocus A)} (hGbm : ∀ j, MeasurableSet (Gb j)) (jl : ℕ)
    {Kc : Set ((ℕ × P.𝒜) × (Fin p → ℝ))} (hKc : MeasurableSet Kc)
    {Gs : Set (unitAreaLocus A)} (hGs : MeasurableSet Gs)
    {Bad : Set ((ℕ × P.𝒜) × (Fin p → ℝ))} (hBad : MeasurableSet Bad)
    (M : PatchMsg (Pt := ℕ × P.𝒜) (W0 A) Bst (stageCR P ν hνM hνC lab S R).Hs
      (msgS (stageCR P ν hνM hνC lab S R) cell) lab p ((ℕ × P.𝒜) × (Fin p → ℝ)))
    (OKp : Fin M.Kp → ℕ → (ℤ × M.𝒜p) × (ℕ × P.𝒜) → Prop)
    (hOKp : ∀ i j, MeasurableSet {l | OKp i j l})
    (Gp : ChartGridPin (relSkel21 I P ν hνM hνC lab hL S hS R cell hcell binOf hbin hd hE O h hOK
      hGbm jl hKc hGs hBad M OKp hOKp) h) :
    ChartGrid (relSkel21 I P ν hνM hνC lab hL S hS R cell hcell binOf hbin hd hE O h hOK
      hGbm jl hKc hGs hBad M OKp hOKp) h :=
  Gp.toChartGrid (pinnedSkel_hret_out I.G hd ν hL hS (stageCR P ν hνM hνC lab S R) cell hcell
    binOf hbin hE (O.testSuc h) (O.measurableSet_testSuc h hOK)
    (hKc.inter (StageLossV4.ChartsR.measurableSet_Kg (stageCR P ν hνM hνC lab S R) hGbm jl))
    hGs hBad)
    (codingOf_hout_code I.G (stageCR P ν hνM hνC lab S R) cell hd lab hcell binOf hbin)

end RelSkel21

end MixRel21

end RationalBilliards
