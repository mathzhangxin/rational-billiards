/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec08_Matching.PatchCharts
import RationalBilliards.Sec08_Matching.ChartInterface
import RationalBilliards.Sec07_Leaves.CenteredOnStratum

/-!
# The discrete skeleton with one experiment per patch

The patch combination of Sections 8.1, 8.2 and 9 (tex 2937–2990, 3593–3622, 3680–3691, 4053–4066)
in the discrete case: the skeleton with the kernel of the selected patch (`skelWith`), the success
indicator `s_j = ∑ᵢ uᵢ qᵢ` (`PatchMsg.sP`, `PatchMsg.sP_le`) and the loss of the selection over a
retained set (`lintegral_one_sub_sum_selInd_le_base`).
-/

open MeasureTheory Set Filter Matrix ProbabilityTheory
open scoped ENNReal NNReal MatrixGroups CompactlySupported Topology BoundedContinuousFunction

namespace RationalBilliards
namespace DiscreteBuilder21

open ExperimentCore DiscreteAssembly DiscreteLoss StratumDisc StratumSkel PatchCharts

section SkelWith

variable {K : DiscreteConstants} {p₀ : ℝ}

/-- **The skeleton with other partner kernels, success sets and success indicators** (all other
objects of Definition 9.1 kept): the retained visits, messages, outcomes and matrices are those
of `S`.  Used with the kernel of the patch selected in the message (Definition 9.1(c)(1): "the
chart and frame patches, including the choice among overlaps"; tex 3688–3691: "At each
prescribed index, patch and scale use one Borel version of the kernel … For fixed times and
patches the message therefore specifies a single partner distribution"). -/
noncomputable abbrev skelWith (S : Skeleton K p₀) (κ' : ℕ → S.Ξ → ℕ → S.Msg → Measure S.Pt)
    [hκf : ∀ N ζ j m, IsFiniteMeasure (κ' N ζ j m)] (hκ' : ∀ N ζ j m, κ' N ζ j m univ ≤ 1)
    (Suc' : ℕ → ℕ → S.X → Set S.Pt) (hSuc' : ∀ N j ω, MeasurableSet (Suc' N j ω))
    (s' : ℕ → ℕ → S.X → ℝ) (hs' : ∀ N j, Measurable (s' N j))
    (hs01' : ∀ N j ω, s' N j ω ∈ Icc (0 : ℝ) 1)
    (hsRet' : ∀ N j ω, 0 < s' N j ω → ω ∈ S.Ret N j)
    (hs_le' : ∀ N ζ j, ∀ ω ∈ S.Lab ζ,
      ENNReal.ofReal (s' N j ω) ≤ κ' N ζ j (S.msg N j ω) (Suc' N j ω)) : Skeleton K p₀ :=
  { S with
    s := s'
    hs := hs'
    hs01 := hs01'
    hsRet := hsRet'
    κ := κ'
    κfin := hκf
    hκ := hκ'
    Suc := Suc'
    hSuc := hSuc'
    hs_le := hs_le' }

end SkelWith

section ToExperiment

variable {K : DiscreteConstants} {p₀ : ℝ} {S : Skeleton K p₀} {h : ℕ}

/-- **The experiment with the averaged loss given directly** (the field `hbudget`, Convention
8.1); all other fields and hypotheses are those of the chart grid. Used with `hbudget` from the
patch experiments. -/
noncomputable def toExperimentB (G : ChartGrid S h) {I lamJ γ bud R : ℝ}
    (hinc : ∀ N, ∀ᵐ ζ ∂S.P, ∀ (T : S.𝒯) (j : ℕ),
      S.ρc ζ (S.Ret N j ∩ S.retMat j ⁻¹' {T}) ≤
        ENNReal.ofReal (K.Cinc * Real.exp (-((I - γ) * j))))
    (hR : 0 ≤ R)
    (hnear : ∀ N ζ j m, ∀ᵐ a ∂(S.κ N ζ j m), ∀ B : Matrix (Fin K.d) (Fin K.d) ℝ, ∀ k : G.α,
      ∃ ctr : Fin G.n → ℝ, ∀ ω, (ω ∈ S.Lab ζ ∩ S.Ret N j ∩ S.Ret N (j + h) ∧ S.msg N j ω = m) →
        a ∈ S.Suc N j ω → S.A (S.out N j (j + h) ω) = B →
        G.key (S.msgOf (S.out N j (j + h) ω)) = k →
        ∀ i, |G.z (S.msgOf (S.out N j (j + h) ω)) i - ctr i| ≤ R * G.r k)
    (hplane : ChartGrid.PlaneInput (S := S) (h := h) lamJ γ)
    (hBg : 4 * G.n + 2 * K.d ≤ K.B) (hBi : G.Bk + 2 * G.nI ≤ K.B) (hq : 1 ≤ K.q)
    (hCgap : G.Ckl * (2 * G.Rg + 2) ^ G.n *
      (2 ^ K.d * (2 * (K.C₀ + K.C * K.a₀) / K.a₀) ^ K.d * G.Cj ^ K.d) ≤ K.Cgap)
    (hCrest : G.Cks * (2 * R + 2) ^ G.n ≤ K.Crest)
    (hbudget : ∃ᶠ N : ℕ in atTop, meanLossN S.ρ S.E S.s N < bud) :
    DiscreteExperiment K I lamJ γ p₀ bud h where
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
  hrest := G.hrest hR hCrest hnear
  hpack := G.hpack hplane
  hbudget := hbudget

end ToExperiment

section PatchFc

variable {X 𝒱 Pt : Type} [MeasurableSpace X] [MeasurableSpace 𝒱] [MeasurableSpace Pt]

/-- the unrestricted hit experiment of one patch: the source restricted to the hits of the patch,
with the partner drawn from the patch kernel at the revealed data -/
noncomputable def hitE (ρ : Measure X) (H : ℕ → ℕ → Set X) (v : ℕ → ℕ → X → 𝒱)
    (hv : ∀ N j, Measurable (v N j)) (κ : ℕ → ℕ → Kernel 𝒱 Pt) (N j : ℕ) : Measure (X × Pt) :=
  (ρ.restrict (H N j)) ⊗ₘ (κ N j).comap (v N j) (hv N j)

instance (ρ : Measure X) [IsFiniteMeasure ρ] (H : ℕ → ℕ → Set X) (v : ℕ → ℕ → X → 𝒱)
    (hv : ∀ N j, Measurable (v N j)) (κ : ℕ → ℕ → Kernel 𝒱 Pt) [∀ N j, IsMarkovKernel (κ N j)]
    (N j : ℕ) : IsFiniteMeasure (hitE ρ H v hv κ N j) := by
  unfold hitE; infer_instance

/-- the revealed data and the partner of a pair -/
def wq (v : ℕ → ℕ → X → 𝒱) (N j : ℕ) (q : X × Pt) : 𝒱 × Pt := (v N j q.1, q.2)

lemma measurable_wq {v : ℕ → ℕ → X → 𝒱} (hv : ∀ N j, Measurable (v N j)) (N j : ℕ) :
    Measurable (wq (Pt := Pt) v N j) :=
  ((hv N j).comp measurable_fst).prodMk measurable_snd

/-- **The forecasts of one patch** (Section 8.4 for the hit experiment of this patch; the fields of
`StageChartsV2.ChartsR.Forecast`, with the same classification, read on the hits `H`, the revealed
data `v` and the cells `cell` of this patch): the alternatives (D), the measurability of the
witnessed data values (D, Lusin–Souslin), the witness assignment `hwit` ("Each cell in `I(v)` then
has an actual witness"), the test spaces and parameters (D). The test field `Tests` is separate.
The failures are the failures `SucTᶜ` of the joint tests. -/
structure PatchForecast (ρ : Measure X) (H : ℕ → ℕ → Set X) (v : ℕ → ℕ → X → 𝒱)
    (hv : ∀ N j, Measurable (v N j)) (κ : ℕ → ℕ → Kernel 𝒱 Pt) (dP : ℕ)
    (cell : (N : ℕ) → ℕ → X → (Fin (dP + 1) → Fin (N + 1))) (SucT : ℕ → ℕ → Set (X × Pt))
    (j₀ : ℕ) where
  M₀ : ℕ
  Alt : (N : ℕ) → ℕ → Fin (M₀ + 1) → 𝒱 × Pt → Finset (Fin (dP + 1) → Fin (N + 1))
  hnm : ∀ N j c, NullMeasurableSet (wq v N j '' ((SucT N j)ᶜ ∩ (H N j ×ˢ univ) ∩
    (fun q : X × Pt => cell N j q.1) ⁻¹' {c})) ((hitE ρ H v hv κ N j).map (wq v N j))
  hwit : ∀ N j (q : X × Pt), q.1 ∈ H N j → q ∉ SucT N j →
    ∃ i, cell N j q.1 ∈ Alt N j i (wq v N j q)
  Λ : Type
  [nΛ : NormedAddCommGroup Λ]
  [iΛ : InnerProductSpace ℝ Λ]
  V : Type
  [nV : NormedAddCommGroup V]
  [sV : NormedSpace ℝ V]
  σ : ℝ
  κg : ℝ
  θg : ℝ
  δg : ℝ
  ηg : ℝ
  hg : ℝ
  mg : ℕ
  hσ : 0 < σ
  hκg : 0 < κg
  hhg : 0 < hg
  hmg : 1 ≤ mg * hg
  hηg : ηg < κg * θg
  sR : ℝ
  N₀ : ℕ

attribute [instance] PatchForecast.nΛ PatchForecast.iΛ PatchForecast.nV PatchForecast.sV

variable {ρ : Measure X} {H : ℕ → ℕ → Set X} {v : ℕ → ℕ → X → 𝒱}
  {hv : ∀ N j, Measurable (v N j)} {κ : ℕ → ℕ → Kernel 𝒱 Pt} {dP : ℕ}
  {cell : (N : ℕ) → ℕ → X → (Fin (dP + 1) → Fin (N + 1))} {SucT : ℕ → ℕ → Set (X × Pt)}
  {j₀ : ℕ}

/-- the test field: every alternative is a graph-test or a row-test alternative (as
`ChartsR.Forecast.Tests`) -/
def PatchForecast.Tests (F : PatchForecast ρ H v hv κ dP cell SucT j₀) : Prop :=
  ∀ N j, F.N₀ ≤ N → j₀ ≤ j → ∀ i w,
    GraphAlt (Λ := F.Λ) F.σ F.κg F.θg F.δg F.ηg F.hg (F.Alt N j i w) ∨
      RowAlt F.V F.sR (F.Alt N j i w)

/-- the proportion bound of one alternative -/
noncomputable def PatchForecast.sF (F : PatchForecast ρ H v hv κ dP cell SucT j₀) : ℝ≥0∞ :=
  max (ENNReal.ofReal ((4 * ((dP + 1 : ℕ) : ℝ) + 4) * F.κg / F.σ) +
    F.mg * ENNReal.ofReal (F.hg * F.δg)) (ENNReal.ofReal F.sR)

/-- **Lemma 8.8 on one patch** (graph and row tests): the proportion of cells of one
alternative (`card_div_le_of_alt`, as `ChartsR.Forecast.hstrip`) -/
theorem PatchForecast.hstrip (F : PatchForecast ρ H v hv κ dP cell SucT j₀) (ht : F.Tests)
    {N j : ℕ} (hN : F.N₀ ≤ N) (hj : j₀ ≤ j) (i : Fin (F.M₀ + 1)) (w : 𝒱 × Pt) :
    ((F.Alt N j i w).card : ℝ≥0∞) / (Fintype.card (Fin (dP + 1) → Fin (N + 1)) : ℝ≥0∞) ≤
      F.sF :=
  card_div_le_of_alt (Nat.succ_pos N) F.hσ F.hκg F.hhg F.mg F.hmg F.hηg (F.Alt N j i w)
    (ht N j hN hj i w)

/-- **The support step of Lemma 8.7 on one patch** (as `ChartsR.Forecast.hcov`) -/
theorem PatchForecast.hcov [IsFiniteMeasure ρ] [∀ N j, IsMarkovKernel (κ N j)]
    (F : PatchForecast ρ H v hv κ dP cell SucT j₀) (hH : ∀ N j, MeasurableSet (H N j))
    (hcell : ∀ N j, Measurable (cell N j)) (hSucT : ∀ N j, MeasurableSet (SucT N j)) (N j : ℕ) :
    ∀ᵐ w ∂((hitE ρ H v hv κ N j).map (wq v N j)), ∀ c,
      0 < condDens (hitE ρ H v hv κ N j) (fun q => cell N j q.1) (wq v N j) (SucT N j)ᶜ c w →
        ∃ i, c ∈ F.Alt N j i w := by
  have hG0 : hitE ρ H v hv κ N j (H N j ×ˢ (univ : Set Pt))ᶜ = 0 := by
    have h : ∀ᵐ q ∂(hitE ρ H v hv κ N j), q ∈ H N j ×ˢ (univ : Set Pt) := by
      unfold hitE
      have h1 := Measure.ae_compProd_of_ae_fst ((κ N j).comap (v N j) (hv N j))
        (hH N j) (ae_restrict_mem (μ := ρ) (hH N j))
      filter_upwards [h1] with q hq
      exact ⟨hq, mem_univ _⟩
    exact ae_iff.1 h
  have hw := ae_witness_of_condDens_pos (hitE ρ H v hv κ N j) (C := fun q => cell N j q.1)
    ((hcell N j).comp measurable_fst) (measurable_wq hv N j) (hSucT N j).compl _ hG0
    (F.hnm N j)
  filter_upwards [hw] with w hw c hc
  obtain ⟨q, ⟨hqF, hqH, -⟩, hqc, hqw⟩ := hw c hc
  obtain ⟨i, hi⟩ := F.hwit N j q hqH hqF
  rw [hqc, hqw] at hi
  exact ⟨i, hi⟩

end PatchFc

section Visit

variable {X 𝒜 Xs Pt Y : Type} [MeasurableSpace X] [MeasurableSpace 𝒜] [MeasurableSpace Xs]
  [StandardBorelSpace Xs] [Nonempty Xs] [MeasurableSpace Pt] [MeasurableSpace Y]

/-- the Lemma 8.7 relation of one patch (`exists_occupied_rel` with the support step
`PatchForecast.hcov`) -/
theorem exists_rel_patch {ρ : Measure X} [IsFiniteMeasure ρ] {H : ℕ → ℕ → Set X}
    {v : ℕ → ℕ → X → ℤ × 𝒜} {hv : ∀ N j, Measurable (v N j)} {κ : ℕ → ℕ → Kernel (ℤ × 𝒜) Pt}
    [∀ N j, IsMarkovKernel (κ N j)] {dP : ℕ}
    {cell : (N : ℕ) → ℕ → X → (Fin (dP + 1) → Fin (N + 1))} {SucT : ℕ → ℕ → Set (X × Pt)}
    {j₀ : ℕ} (F : PatchForecast ρ H v hv κ dP cell SucT j₀) (hH : ∀ N j, MeasurableSet (H N j))
    (hcell : ∀ N j, Measurable (cell N j)) (hSucT : ∀ N j, MeasurableSet (SucT N j)) (N j : ℕ) :
    ∃ Rel : Set ((Fin (dP + 1) → Fin (N + 1)) × ((ℤ × 𝒜) × Pt)), MeasurableSet Rel ∧
      hitE ρ H v hv κ N j ((SucT N j)ᶜ \ (fun q => (cell N j q.1, wq v N j q)) ⁻¹' Rel) = 0 ∧
      ∀ w c, (c, w) ∈ Rel → ∃ i, c ∈ F.Alt N j i w :=
  exists_occupied_rel (hitE ρ H v hv κ N j) (C := fun q => cell N j q.1) (measurable_wq hv N j)
    (F.Alt N j) (F.hcov hH hcell hSucT N j)

end Visit

section PatchMsgSec

variable {X Msg Pt : Type} [MeasurableSpace X] [MeasurableSpace Pt]

/-- **The patch layer of the messages and kernels** (Definition 9.1(c)(1) and tex 3682–3691),
fixed after the budget:
* `Kp` (D): the number of patches ("The number of patches is fixed before the fine scales are
  chosen");
* `ιp`, `Hcp` (D/G): the reading of the earlier point in the patch `i` (plaque label and cube
  coordinate) and its hit region ("A hit `H_j` requires that the earlier label belongs to the patch
  and `z ∈ I`", tex 2944); on the stratum the box patches (`boxHc`);
* `ψp`, `κc` (D): the matching cell of the patch and "the associated outer label measure in each
  one" as a kernel of the matching cell, with values in the partner labels `Pt` ("At each
  prescribed index, patch and scale use one Borel version of the kernel");
* `binP`, `hbinP` (D/G, as the field `hbin` of the global coding): at a hit first covered by the
  patch `i` (the selection among overlaps, `PatchCharts.selInd`), the message and the label
  determine the patch `i` and its matching cell ("the chart and frame patches, including the choice
  among overlaps"; "For fixed times and patches the message therefore specifies a single partner
  distribution whenever the original label is fixed");
* `Φp` (D): the earlier point of the corrected partner read in the patch `i`, with values in the
  earlier points `Y` of the source. -/
structure PatchMsg (W : ℕ → X → ℝ) (Bst : ℝ) (Hs : ℕ → Set X) (msg : ℕ → ℕ → X → Msg)
    (lab : X → Measure X) (p : ℕ) (Y : Type) [MeasurableSpace Y] where
  Kp : ℕ
  𝒜p : Type
  [m𝒜p : MeasurableSpace 𝒜p]
  [n𝒜p : Nonempty 𝒜p]
  ιp : Fin Kp → ℕ → X → 𝒜p × (Fin p → ℝ)
  hιp : ∀ i j, Measurable (ιp i j)
  Hcp : Fin Kp → ℕ → Set (𝒜p × (Fin p → ℝ))
  hHcp : ∀ i j, MeasurableSet (Hcp i j)
  𝒲p : Type
  [m𝒲p : MeasurableSpace 𝒲p]
  ψp : Fin Kp → ℕ → ℕ → ℤ × 𝒜p → 𝒲p
  hψp : ∀ i N j, Measurable (ψp i N j)
  κc : Fin Kp → ℕ → ℕ → Kernel 𝒲p Pt
  [κcm : ∀ i N j, IsMarkovKernel (κc i N j)]
  binP : ℕ → ℕ → X → Msg → Option (Fin Kp × 𝒲p)
  hbinP : ∀ N j (ζ : X) (i : Fin Kp) (ω : X), lab ω = lab ζ → ω ∈ Hs j →
    ω ∈ patchHs (ιp i) (Hcp i) j → (∀ i' < i, ω ∉ patchHs (ιp i') (Hcp i') j) →
    binP N j ζ (msg N j ω) = some (i, ψp i N j (patchV W Bst (ιp i) (Hcp i) N j ω))
  Φp : Fin Kp → ℕ → ℕ → X × Pt → Y
  hΦp : ∀ i N j, Measurable (Φp i N j)

attribute [instance] PatchMsg.m𝒜p PatchMsg.n𝒜p PatchMsg.m𝒲p PatchMsg.κcm

namespace PatchMsg

variable {W : ℕ → X → ℝ} {Bst : ℝ} {Hs : ℕ → Set X} {msg : ℕ → ℕ → X → Msg}
  {lab : X → Measure X} {p : ℕ} {Y : Type} [MeasurableSpace Y]
  (M : PatchMsg (Pt := Pt) W Bst Hs msg lab p Y)

/-- the hits of the patch `i` at the visit `j` -/
def A (j : ℕ) (i : Fin M.Kp) : Set X := patchHs (M.ιp i) (M.Hcp i) j

lemma measurableSet_A (j : ℕ) (i : Fin M.Kp) : MeasurableSet (M.A j i) :=
  M.hιp i j (M.hHcp i j)

/-- the data revealed at a visit of the patch `i` (its matching integer and plaque label) -/
noncomputable def v (i : Fin M.Kp) : ℕ → ℕ → X → ℤ × M.𝒜p := patchV W Bst (M.ιp i) (M.Hcp i)

/-- the partner kernel of the patch `i` at its revealed data -/
noncomputable def κp (i : Fin M.Kp) (N j : ℕ) : Kernel (ℤ × M.𝒜p) Pt :=
  (M.κc i N j).comap (M.ψp i N j) (M.hψp i N j)

instance (i : Fin M.Kp) (N j : ℕ) : IsMarkovKernel (M.κp i N j) := by
  unfold κp; infer_instance

/-- the kernel of a message at a label: the outer label measure of the patch named in the
message, at the matching cell named in the message -/
noncomputable def κm (N : ℕ) (ζ : X) (j : ℕ) (m : Msg) : Measure Pt :=
  (M.binP N j ζ m).elim 0 fun iw => M.κc iw.1 N j iw.2

instance isFinite_κm (N : ℕ) (ζ : X) (j : ℕ) (m : Msg) : IsFiniteMeasure (M.κm N ζ j m) := by
  unfold κm
  cases M.binP N j ζ m <;> simp only [Option.elim] <;> infer_instance

lemma κm_univ_le (N : ℕ) (ζ : X) (j : ℕ) (m : Msg) : M.κm N ζ j m univ ≤ 1 := by
  unfold κm
  cases M.binP N j ζ m
  · simp
  · simp only [Option.elim]; exact prob_le_one

/-- the success set of the patch `i`: the joint tests succeed and the corrected partner read in
the patch is retained -/
def SucP (SucT : ℕ → ℕ → Set (X × Pt)) (Bad : Set Y) (i : Fin M.Kp) (N j : ℕ) : Set (X × Pt) :=
  SucT N j ∩ (M.Φp i N j ⁻¹' Bad)ᶜ

/-- the success probability of the patch `i`, computed with its kernel -/
noncomputable def qP (SucT : ℕ → ℕ → Set (X × Pt)) (Bad : Set Y) (i : Fin M.Kp) (N j : ℕ)
    (ω : X) : ℝ :=
  (M.κp i N j (M.v i N j ω) (Prod.mk ω ⁻¹' M.SucP SucT Bad i N j)).toReal

/-- **the success indicator with the selected patch**: `s_j = ∑ᵢ uᵢ qᵢ`, `uᵢ` the selection of
the first patch hitting a retained source (`selInd`) -/
noncomputable def sP (G : ℕ → ℕ → Set X) (SucT : ℕ → ℕ → Set (X × Pt)) (Bad : Set Y)
    (N j : ℕ) (ω : X) : ℝ :=
  ∑ i, selInd (M.A j) (G N j) i ω * M.qP SucT Bad i N j ω

lemma qP_mem (SucT : ℕ → ℕ → Set (X × Pt)) (Bad : Set Y) (i : Fin M.Kp) (N j : ℕ) (ω : X) :
    M.qP SucT Bad i N j ω ∈ Icc (0 : ℝ) 1 :=
  ⟨ENNReal.toReal_nonneg,
    ENNReal.toReal_le_of_le_ofReal zero_le_one (by rw [ENNReal.ofReal_one]; exact prob_le_one)⟩

lemma measurable_qP (hW : ∀ i, Measurable (W i)) {SucT : ℕ → ℕ → Set (X × Pt)}
    (hSucT : ∀ N j, MeasurableSet (SucT N j)) {Bad : Set Y} (hBad : MeasurableSet Bad)
    (i : Fin M.Kp) (N j : ℕ) : Measurable (M.qP SucT Bad i N j) := by
  have hv : Measurable (M.v i N j) :=
    (measurable_mjOf hW Bst (fun i' => M.hιp i i' (M.hHcp i i')) N j).prodMk
      (measurable_fst.comp (M.hιp i j))
  exact (Kernel.measurable_kernel_prodMk_left (κ := (M.κp i N j).comap (M.v i N j) hv)
    ((hSucT N j).inter ((M.hΦp i N j) hBad).compl)).ennreal_toReal

lemma measurable_sP (hW : ∀ i, Measurable (W i)) {G : ℕ → ℕ → Set X}
    (hG : ∀ N j, MeasurableSet (G N j)) {SucT : ℕ → ℕ → Set (X × Pt)}
    (hSucT : ∀ N j, MeasurableSet (SucT N j)) {Bad : Set Y} (hBad : MeasurableSet Bad)
    (N j : ℕ) : Measurable (M.sP G SucT Bad N j) :=
  Finset.measurable_sum _ fun i _ =>
    (measurable_selInd (M.measurableSet_A j) (hG N j) i).mul (M.measurable_qP hW hSucT hBad i N j)

lemma sP_mem (G : ℕ → ℕ → Set X) (SucT : ℕ → ℕ → Set (X × Pt)) (Bad : Set Y) (N j : ℕ)
    (ω : X) : M.sP G SucT Bad N j ω ∈ Icc (0 : ℝ) 1 := by
  refine ⟨Finset.sum_nonneg fun i _ => mul_nonneg (selInd_mem_Icc _ _ i ω).1
    (M.qP_mem SucT Bad i N j ω).1, ?_⟩
  calc M.sP G SucT Bad N j ω ≤ ∑ i, selInd (M.A j) (G N j) i ω :=
        Finset.sum_le_sum fun i _ => mul_le_of_le_one_right (selInd_mem_Icc _ _ i ω).1
          (M.qP_mem SucT Bad i N j ω).2
    _ ≤ 1 := sum_selInd_le_one _ _ ω

lemma mem_of_selInd_pos {G : Set X} {j : ℕ} {i : Fin M.Kp} {ω : X}
    (h : 0 < selInd (M.A j) G i ω) :
    ω ∈ G ∧ ω ∈ M.A j i ∧ ∀ i' < i, ω ∉ M.A j i' := by
  unfold selInd at h
  by_contra hn
  rw [indicator_of_notMem] at h
  · exact lt_irrefl _ h
  · rintro ⟨⟨hG, hA⟩, hI⟩
    exact hn ⟨hG, hA, fun i' hi' => mem_iInter.1 (mem_iInter.1 hI i') hi'⟩

lemma mem_of_sP_pos {G : ℕ → ℕ → Set X} {SucT : ℕ → ℕ → Set (X × Pt)} {Bad : Set Y}
    {N j : ℕ} {ω : X} (h : 0 < M.sP G SucT Bad N j ω) : ω ∈ G N j := by
  by_contra hω
  have : M.sP G SucT Bad N j ω = 0 := Finset.sum_eq_zero fun i _ => by
    have h0 : selInd (M.A j) (G N j) i ω = 0 := by
      unfold selInd
      refine indicator_of_notMem ?_ _
      rintro ⟨⟨hG, -⟩, -⟩
      exact hω hG
    rw [h0, zero_mul]
  exact lt_irrefl _ (this ▸ h)

/-- **`s ≤ q^suc` for the kernel of the message** (the field `hs_le` of the skeleton): at a source
of label `ζ` retained in a hit, the selected patch `i` is named in the message (`hbinP`), so the
kernel of the message is the kernel of the patch `i` at its revealed data, and the success set of
the patch `i` is contained in the union of the success sets of the patches. -/
theorem sP_le (G : ℕ → ℕ → Set X) (hGH : ∀ N j, G N j ⊆ Hs j) (SucT : ℕ → ℕ → Set (X × Pt))
    (Bad : Set Y) (N : ℕ) (ζ : X) (j : ℕ) (ω : X) (hω : lab ω = lab ζ) :
    ENNReal.ofReal (M.sP G SucT Bad N j ω) ≤
      M.κm N ζ j (msg N j ω) (⋃ i, Prod.mk ω ⁻¹' M.SucP SucT Bad i N j) := by
  set c : ℝ := (M.κm N ζ j (msg N j ω) (⋃ i, Prod.mk ω ⁻¹' M.SucP SucT Bad i N j)).toReal
    with hc
  have hq : ∀ i, 0 < selInd (M.A j) (G N j) i ω → M.qP SucT Bad i N j ω ≤ c := by
    intro i hi
    obtain ⟨hG, hA, hfirst⟩ := M.mem_of_selInd_pos hi
    have hb := M.hbinP N j ζ i ω hω (hGH N j hG) hA hfirst
    have e : M.κm N ζ j (msg N j ω) = M.κp i N j (M.v i N j ω) := by
      unfold κm κp
      rw [hb]
      simp only [Option.elim, Kernel.comap_apply]
      rfl
    rw [hc, e]
    unfold qP
    exact ENNReal.toReal_mono (measure_ne_top _ _)
      (measure_mono (subset_iUnion (fun i => Prod.mk ω ⁻¹' M.SucP SucT Bad i N j) i))
  have hle : M.sP G SucT Bad N j ω ≤ c := by
    calc M.sP G SucT Bad N j ω ≤ ∑ i, selInd (M.A j) (G N j) i ω * c := by
          refine Finset.sum_le_sum fun i _ => ?_
          rcases (selInd_mem_Icc (M.A j) (G N j) i ω).1.lt_or_eq with hpos | hzero
          · exact mul_le_mul_of_nonneg_left (hq i hpos) hpos.le
          · rw [← hzero, zero_mul, zero_mul]
      _ = (∑ i, selInd (M.A j) (G N j) i ω) * c := by rw [Finset.sum_mul]
      _ ≤ 1 * c := mul_le_mul_of_nonneg_right (sum_selInd_le_one _ _ ω) ENNReal.toReal_nonneg
      _ = c := one_mul c
  calc ENNReal.ofReal (M.sP G SucT Bad N j ω) ≤ ENNReal.ofReal c := ENNReal.ofReal_le_ofReal hle
    _ = _ := ENNReal.ofReal_toReal (measure_ne_top _ _)

end PatchMsg

end PatchMsgSec

section Selection

variable {X : Type} [MeasurableSpace X]

/-- **The source loss of the selection over a retained set**: with the retained density `u`
supported in `G`, the mass of the retained sources hit by no patch is charged separately:
`∫_E (1 - ∑ᵢ uᵢ) ≤ ∫_E (1 - u) + ρ(no patch hit)` ("Any further choice of patch among hits is a
restriction"; "Choose the compact bounds and coarse patches to meet their share of this
budget"). -/
theorem lintegral_one_sub_sum_selInd_le_base (ρ : Measure X) (E : Set X) {K : ℕ}
    {A : Fin K → Set X} {G : Set X} (hA : ∀ i, MeasurableSet (A i)) (u : X → ℝ)
    (hu : Measurable u) (huG : ∀ ω, u ω ≤ G.indicator (fun _ => (1 : ℝ)) ω) :
    ∫⁻ ω in E, ENNReal.ofReal (1 - ∑ i, selInd A G i ω) ∂ρ ≤
      ∫⁻ ω in E, ENNReal.ofReal (1 - u ω) ∂ρ + ρ (⋃ i, A i)ᶜ := by
  have hU : MeasurableSet (⋃ i, A i)ᶜ := (MeasurableSet.iUnion hA).compl
  have hpt : ∀ ω, ENNReal.ofReal (1 - ∑ i, selInd A G i ω) ≤
      ENNReal.ofReal (1 - u ω) + (⋃ i, A i)ᶜ.indicator 1 ω := by
    intro ω
    rw [sum_selInd]
    by_cases hU' : ω ∈ ⋃ i, A i
    · by_cases hG : ω ∈ G
      · rw [indicator_of_mem (show ω ∈ G ∩ ⋃ i, A i from ⟨hG, hU'⟩)]; simp
      · have h0 : u ω ≤ 0 := by
          have := huG ω
          rwa [indicator_of_notMem hG] at this
        rw [indicator_of_notMem (show ω ∉ G ∩ ⋃ i, A i from fun h => hG h.1)]
        refine le_add_right (ENNReal.ofReal_le_ofReal ?_)
        linarith
    · rw [indicator_of_notMem (show ω ∉ G ∩ ⋃ i, A i from fun h => hU' h.2),
        indicator_of_mem (show ω ∈ (⋃ i, A i)ᶜ from hU')]
      simp only [Pi.one_apply, sub_zero, ENNReal.ofReal_one]
      exact le_add_self
  calc ∫⁻ ω in E, ENNReal.ofReal (1 - ∑ i, selInd A G i ω) ∂ρ
      ≤ ∫⁻ ω in E, (ENNReal.ofReal (1 - u ω) + (⋃ i, A i)ᶜ.indicator 1 ω) ∂ρ :=
        lintegral_mono hpt
    _ = ∫⁻ ω in E, ENNReal.ofReal (1 - u ω) ∂ρ + ∫⁻ ω in E, (⋃ i, A i)ᶜ.indicator 1 ω ∂ρ :=
        lintegral_add_left (ENNReal.measurable_ofReal.comp (measurable_const.sub hu)) _
    _ ≤ _ := by
        gcongr
        calc ∫⁻ ω in E, (⋃ i, A i)ᶜ.indicator 1 ω ∂ρ ≤ ∫⁻ ω, (⋃ i, A i)ᶜ.indicator 1 ω ∂ρ :=
              setLIntegral_le_lintegral _ _
          _ = ρ (⋃ i, A i)ᶜ := lintegral_indicator_one hU

end Selection

section UOf

open StageChartsV2

variable {X : Type} [MeasurableSpace X] {ρ : Measure X} [IsFiniteMeasure ρ] {W : ℕ → X → ℝ}
  {Bst : ℝ}

/-- the retained density is at most the indicator of the retained visits of the skeleton -/
lemma uOf_le_indicator (D : ChartsR ρ W Bst) (K : Set (D.𝒜 × D.Xs)) (G : Set X) (N j : ℕ)
    (ω : X) : D.uOf K G N j ω ≤
      (D.Hs j ∩ {ω | 0 < D.uOf K G N j ω}).indicator (fun _ => (1 : ℝ)) ω := by
  by_cases h : 0 < D.uOf K G N j ω
  · rw [indicator_of_mem (show ω ∈ D.Hs j ∩ {ω | 0 < D.uOf K G N j ω} from
      ⟨D.mem_Hs_of_uOf_pos h, h⟩)]
    exact (D.uOf_mem K G N j ω).2
  · rw [indicator_of_notMem (show ω ∉ D.Hs j ∩ {ω | 0 < D.uOf K G N j ω} from
      fun h' => h h'.2)]
    exact not_lt.1 h

/-- a retained source satisfies the retained bounds at the visit -/
lemma mem_Rt_of_uOf_pos (D : ChartsR ρ W Bst) {K : Set (D.𝒜 × D.Xs)} {G : Set X} {N j : ℕ}
    {ω : X} (h : 0 < D.uOf K G N j ω) : D.ι j ω ∈ D.Rt := by
  by_contra hω
  have h0 : D.uOf K G N j ω = 0 := by
    unfold ChartsR.uOf
    exact indicator_of_notMem (show ω ∉ D.ι j ⁻¹' (K ∩ D.Rt) ∩ G ∩ D.Hs j from
      fun h' => hω h'.1.1.2) _
  exact lt_irrefl _ (h0 ▸ h)

end UOf

/-- the selection is supported in the hits of its patch within the selection set -/
lemma selInd_le_inter {X : Type} {Kp : ℕ} (A : Fin Kp → Set X) (G G' : Set X) (hGG' : G ⊆ G')
    (i : Fin Kp) (ω : X) : selInd A G i ω ≤ (A i ∩ G').indicator 1 ω := by
  unfold selInd
  by_cases h : ω ∈ G ∩ A i ∩ ⋂ i' : Fin Kp, ⋂ (_ : i' < i), (A i')ᶜ
  · rw [indicator_of_mem h, indicator_of_mem (show ω ∈ A i ∩ G' from ⟨h.1.2, hGG' h.1.1⟩)]
  · rw [indicator_of_notMem h]
    exact indicator_nonneg (fun _ _ => zero_le_one) ω

end DiscreteBuilder21
end RationalBilliards
