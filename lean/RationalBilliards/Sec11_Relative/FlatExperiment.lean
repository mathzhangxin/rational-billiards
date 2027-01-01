/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec08_Matching.PatchTestsMixedRelative
import RationalBilliards.Sec08_Matching.ForecastFailureMass
import RationalBilliards.Sec11_Relative.WalkBasePoint
import RationalBilliards.Sec11_Relative.GraphLink

/-!
# Lemmas 11.5 and 11.6 on the flat experiment of one patch

The flat experiment of one patch of the relative stage (`Rel24.FlatFcRB`), and Lemma 11.6 on it in
rank at least two (`CocyclePinS.RelFcInL`) and in rank one (`RelFcIn0.toFlatFcR`). Tex 4490–4960.
-/

open MeasureTheory Set Filter Matrix ProbabilityTheory
open scoped ENNReal NNReal MatrixGroups CompactlySupported Topology BoundedContinuousFunction

/-! ## 0. The flat experiment of one patch with the weaker retention field -/

namespace RationalBilliards
namespace Rel24

open ExperimentCore DiscreteAssembly DiscreteLoss PatchCharts DiscreteBuilder21 StratumSkel
  StratumDisc

section FlatVisitRB

variable {X 𝓛 Pt Y : Type} [MeasurableSpace X] [MeasurableSpace 𝓛] [MeasurableSpace Pt]
  [MeasurableSpace Y]
variable (V Wq Λ : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup Wq]
  [InnerProductSpace ℝ Wq] [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]

open StratumRel in
/-- **Lemmas 11.5, 11.6 on the flat experiment of one patch, with the rows that are not retained
counted only where the corrected partner is retained** (all fields except `hret` are the same, with
the same classification). The changed field `hret`: the averaged mass, in the unrestricted hit
experiment of the patch, of the rows that are not retained **and whose corrected partner `Φ` is
outside `Bad`**. The pairs whose corrected partner is in `Bad` are charged once, to the retention
through Lemma 8.5 ("Their simultaneous retention costs arbitrarily little, by inner regularity and
Lemma 8.5", tex 3362–3363; "Fixed compact losses and the geometric approximation errors at the
chosen `ζ` are separate", tex 4888–4889), as in `PatchCharts.PatchFlatVisitR`. -/
structure FlatFcRB (Λn lam ε Dl C₁ c₂ Ck : ℝ) (L mm : ℕ) (ρ : Measure X) (H : ℕ → ℕ → Set X)
    (labp : ℕ → ℕ → X → 𝓛) (hlab : ∀ N j, Measurable (labp N j)) (κ : ℕ → ℕ → Kernel 𝓛 Pt)
    (q : ℕ) (cube : ℕ → X → Fin (q + 1) → ℝ) (OK GOK : ℕ → 𝓛 × Pt → Prop) (j₀ : ℕ)
    (Φ : ℕ → ℕ → X × Pt → Y) (Bad : Set Y) where
  Rt : ℕ → ℕ → Set ((𝓛 × Pt) × (Fin (q + 1) → ℝ))
  hRt : ∀ N j, MeasurableSet (Rt N j)
  sG : ℝ≥0∞
  sR : ℝ≥0∞
  εret : ℝ≥0∞
  N₀ : ℕ
  hGd : ∀ N j, N₀ ≤ N → j₀ ≤ j → ∀ l, ¬ GOK j l →
    Nonempty (RelGraphDataQ V Wq Λ Λn lam ε Dl C₁ c₂ Ck L mm q {t | (l, t) ∈ Rt N j} sG)
  hRd : ∀ N j, N₀ ≤ N → j₀ ≤ j → ∀ l, GOK j l → ¬ OK j l →
    Nonempty (RelRowData V q {t | (l, t) ∈ Rt N j} sR)
  hret : ∀ᶠ N : ℕ in atTop, ∑ j ∈ (Finset.Icc 1 N).filter (fun j => j₀ ≤ j),
    ((ρ.restrict (H N j)) ⊗ₘ (κ N j).comap (labp N j) (hlab N j))
      ({x | ((labp N j x.1, x.2), cube j x.1) ∉ Rt N j} ∩ (Φ N j ⁻¹' Bad)ᶜ) ≤ N * εret

variable {V Wq Λ}

open StratumRel in
/-- **The flat experiment of one patch for Proposition 11.1, with the weaker retention field**
(`PatchCharts.PatchFlatVisitR`; from the data `FlatFcRB`; the volume bounds by
`RelGraphDataQ.volume_le` with the order of choices `hc₂ … hm` of the stage, and
`RelRowData.volume_le`). -/
noncomputable def flatVisitOfRB {Λn lam ε Dl C₁ c₂ Ck : ℝ} {L mm : ℕ} (hc₂ : 0 < c₂)
    (hCk : 0 < Ck) (hC₁ : 0 ≤ C₁) (hL : Dl + 2 < L * lam) (hε : 0 ≤ ε) (hεL : 2 * ε * L < 1)
    (hm : relGraphM₀Q V Wq Λ (Λn := Λn) hc₂ hCk hC₁ hL hε hεL ≤ mm)
    (ρ : Measure X) (H : ℕ → ℕ → Set X)
    (hH : ∀ N j, MeasurableSet (H N j)) (u : ℕ → ℕ → X → ℝ) (hu : ∀ N j, Measurable (u N j))
    (hu01 : ∀ N j ω, u N j ω ∈ Icc (0 : ℝ) 1) (huH : ∀ N j ω, u N j ω ≤ (H N j).indicator 1 ω)
    (labp : ℕ → ℕ → X → 𝓛) (hlab : ∀ N j, Measurable (labp N j))
    (κ : ℕ → ℕ → Kernel 𝓛 Pt) [hκ : ∀ N j, IsMarkovKernel (κ N j)]
    (OK GOK : ℕ → 𝓛 × Pt → Prop) (hOK : ∀ j, MeasurableSet {l | OK j l})
    (hGOK : ∀ j, MeasurableSet {l | GOK j l})
    (τ : ℕ → X → Y) (hτ : ∀ j, Measurable (τ j)) (Φ : ℕ → ℕ → X × Pt → Y)
    (hΦ : ∀ N j, Measurable (Φ N j)) (Bad : Set Y) (hBad : MeasurableSet Bad) (j₀ : ℕ)
    (Cdom : ℝ≥0∞)
    (hdom : ∀ N j, j₀ ≤ j →
      (experiment ρ (u N j) (labp N j) (hlab N j) (κ N j)).map (Φ N j) ≤ Cdom • ρ.map (τ j))
    (q : ℕ) (cube : ℕ → X → Fin (q + 1) → ℝ) (hcube : ∀ j, Measurable (cube j))
    (hflat : ∀ N j, (ρ.restrict (H N j)).map (fun ω => (labp N j ω, cube j ω)) =
      ((ρ.restrict (H N j)).map (labp N j)).prod (volume.restrict (Icc (0 : Fin (q + 1) → ℝ) 1)))
    (F : FlatFcRB V Wq Λ Λn lam ε Dl C₁ c₂ Ck L mm ρ H labp hlab κ q cube OK GOK j₀ Φ Bad)
    (εcpt : ℝ≥0∞)
    (hcpt : ∀ᶠ N : ℕ in atTop, ∑ j ∈ Finset.Icc 1 N, ρ.map (τ j) Bad ≤ N * εcpt) (N₀ : ℕ)
    (hN₀ : F.N₀ ≤ N₀) :
    PatchFlatVisitR ρ j₀ N₀ where
  Pt := Pt
  𝓛 := 𝓛
  Y := Y
  H := H
  hH := hH
  u := u
  hu := hu
  hu01 := hu01
  huH := huH
  lab := labp
  hlab := hlab
  κ := κ
  κmk := hκ
  Suc := fun N j => {x | x.1 ∈ H N j ∧ OK j (labp N j x.1, x.2)} ∩ (Φ N j ⁻¹' Bad)ᶜ
  hSuc := fun N j => ((measurable_fst (hH N j)).inter
    ((((hlab N j).comp measurable_fst).prodMk measurable_snd) (hOK j))).inter
      ((hΦ N j) hBad).compl
  Fpart := fun N j => Φ N j ⁻¹' Bad
  Ffore := fun N j => {x | ¬ OK j (labp N j x.1, x.2)}
  hFpart := fun N j => (hΦ N j) hBad
  hFfore := fun N j => ((((hlab N j).comp measurable_fst).prodMk measurable_snd) (hOK j)).compl
  hfail := fun N j _ ω a hu0 hs => by
    have hωH : ω ∈ H N j := by
      by_contra hn
      have h1 := huH N j ω
      rw [indicator_of_notMem hn] at h1
      linarith
    simp only [mem_inter_iff, mem_ofPred_eq, mem_compl_iff, mem_preimage, not_and, not_not]
      at hs
    by_cases hb : Φ N j (ω, a) ∈ Bad
    · exact Or.inl hb
    · exact Or.inr fun hok => hb (hs ⟨hωH, hok⟩)
  τ := τ
  hτ := hτ
  Φ := Φ
  hΦ := hΦ
  Bad := Bad
  hBad := hBad
  hFpart_sub := fun N j => subset_rfl
  Cdom := Cdom
  hdom := hdom
  q := q + 1
  cube := fun _ j => cube j
  hcube := fun _ j => hcube j
  hflat := hflat
  FailG := fun _ j => {l | ¬ GOK j l}
  FailR := fun _ j => {l | GOK j l ∧ ¬ OK j l}
  hFailG := fun _ j => (hGOK j).compl
  hFailR := fun _ j => (hGOK j).inter (hOK j).compl
  hFfore_sub := fun N j _ x hx => by
    by_cases hg : GOK j (labp N j x.1, x.2)
    · exact Or.inr ⟨hg, hx⟩
    · exact Or.inl hg
  Rt := F.Rt
  hRt := F.hRt
  sG := F.sG
  sR := F.sR
  hG := fun N j hN hj l hl =>
    (F.hGd N j (hN₀.trans hN) hj l hl).some.volume_le hc₂ hCk hC₁ hL hε hεL hm
  hR := fun N j hN hj l hl => (F.hRd N j (hN₀.trans hN) hj l hl.1 hl.2).some.volume_le
  εcpt := εcpt
  hcpt := hcpt
  εret := F.εret
  hret := F.hret

end FlatVisitRB

end Rel24
end RationalBilliards

/-! ## 1. The forecast data of Lemmas 11.5–11.6 on one patch, lists of Lemma 7.6 -/

namespace RationalBilliards
namespace CocyclePinS
open RelCocyclePin
open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

section RelFcL
open StratumRel RelForecastTests MixedCase StageRelV6 StageRelV7 Dynamics Moduli Thm18 RelFlat
  StageChartsV2 StageForecastV3 StageMixRelV9
open RelPrefix58 RelPins
open MixRel22 (lwP)
open RelLists76

variable {g : ℕ} {mS : ℕ} {κ : Fin mS → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g mS)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)}
  {Z : Type} [MeasurableSpace Z] {ρ : Measure Z} [IsFiniteMeasure ρ] {W : ℕ → Z → ℝ}
  {Bst : ℝ} {D : ChartsR ρ W Bst} {k : ℕ} {𝒜p : Type} [MeasurableSpace 𝒜p]

/-- the sum of the costs, with the domination and the bound asked only at the visits of the index
set `s` (the late visits). -/
theorem sum_retC_le_of_mem {Ω' α : Type*} [MeasurableSpace Ω'] [MeasurableSpace α]
    {β : ℕ → Type*} [∀ j, MeasurableSpace (β j)]
    (ρ : ℕ → Measure Ω') (f : ℕ → Ω' → α) (hf : ∀ j, Measurable (f j)) (R₀ : ℕ → Set α)
    (ctr : ∀ j, α → β j) (hctr : ∀ j, Measurable (ctr j))
    (νc : ∀ j, Measure (β j)) (B : ∀ j, Set (β j)) (hB : ∀ j, MeasurableSet (B j))
    (Cd εB : ℝ≥0∞) (s : Finset ℕ)
    (hdom : ∀ j ∈ s, (ρ j).map (fun q => ctr j (f j q)) ≤ Cd • νc j)
    (hbd : ∀ j ∈ s, Cd * νc j (B j) ≤ εB) :
    ∑ j ∈ s, ρ j {q | f j q ∉ retC (R₀ j) (ctr j) (B j)} ≤
      ∑ j ∈ s, ρ j {q | f j q ∉ R₀ j} + s.card * εB := by
  rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j hj => ?_
  have hsub : {q | f j q ∉ retC (R₀ j) (ctr j) (B j)} ⊆
      {q | f j q ∉ R₀ j} ∪ (fun q => ctr j (f j q)) ⁻¹' B j := by
    intro q hq
    by_cases h0 : f j q ∈ R₀ j
    · exact Or.inr (by_contra fun hc => hq ⟨h0, hc⟩)
    · exact Or.inl h0
  have h2 := measure_bad_centers_le (ρ j) (νc j) (fun q => ctr j (f j q))
    ((hctr j).comp (hf j)) Cd (hdom j hj) (hB j)
  calc ρ j {q | f j q ∉ retC (R₀ j) (ctr j) (B j)}
      ≤ ρ j ({q | f j q ∉ R₀ j} ∪ (fun q => ctr j (f j q)) ⁻¹' B j) := measure_mono hsub
    _ ≤ ρ j {q | f j q ∉ R₀ j} + ρ j ((fun q => ctr j (f j q)) ⁻¹' B j) := measure_union_le _ _
    _ ≤ ρ j {q | f j q ∉ R₀ j} + Cd * νc j (B j) := add_le_add_right h2 _
    _ ≤ ρ j {q | f j q ∉ R₀ j} + 1 * εB := by rw [one_mul]; exact add_le_add_right (hbd j hj) _

/-- **The forecast data of Lemmas 11.5–11.6 on the hit experiment of one patch, with the lists of
Lemma 7.6 in the paper's form**. In particular:

* **the list model.** The model of the displacements is that of Lemma 7.6, not the enlarged rays of
  Lemma 7.17. Section 11 has neither a ray nor a scalar coordinate: the list is that of Lemma 7.6
  for the pairs `(-log Ω(x,y'), Γ_j(Hx/d))` (tex 4828–4834). The errors are small only at late
  visits, as in the paper. Here the model is `Md : RelLists76.RelDisp76`, the tolerance `ζ` and the
  error level `e` are parameters, and `hGdU` asks the retained rows of a failing pair to have a
  retained label and a parameter possible at the level `e` ("once the comparison errors are small
  enough", tex 4833). The lists themselves are **derived** (`RelDisp76.Lists`, from
  `finite_list_of_displacements`) at the levels `e` where they exist
  (`RelDisp76.eventually_lists`); the stage gives the data at arbitrarily small levels
  (`Rel24.StageRelIn24.FcP`).
* **the late retention cost** is asked in the averaged form of Convention 8.1 (`hlateA`: "make the
  upper limit as `N → ∞` of the mean discarded mass at most that budget", tex 2927–2930; "outside
  arbitrarily small averaged loss", tex 4818; "First choose the compact bounds, then `m`, then
  sufficiently late visits", tex 4890–4891). The share is
  `m₀ + (ε_A + ε_U + ε_S) + ε_B + s_G + s_R ≤ ε_F`.
* the test length `mm` is a parameter chosen by the user of the structure after the model
  (`Rel24.StageRelIn24.FcP`: "First choose the compact bounds, then `m`", tex 4890).

* **the row data**: `hRd` asks `RelPins.RelRowDataT` and the retained rows of a pair where the row
  forecast fails to have a retained label and a possible parameter; the time bound of `RelRowDataP`
  is derived from Lemma 7.6 (`RelDisp76.eventually_timeBound`), so `toFlatFcR` takes the time bound
  `htb : Md.TimeBound ζ e` of the model beside the lists.

`RelFcInL.toFlatFcR` derives the data `Rel24.FlatFcRB` of the flat experiment of the patch, given
the lists at `(ζ, e)`. -/
structure RelFcInL {G : Cover (g := g) (κ := κ) μ} (RW : RelWalk G) (BL : BaseLaw RW)
    {d mR : ℕ}
    (O : RelTestObj D d mR) (Kv : Submodule ℝ (StageRelV6.En d)) (h : ℕ)
    (Λn lam ε Dl C₁ c₂ Ck : ℝ)
    (L mm pc j₀ : ℕ) (H : ℕ → Set Z) (labp : ℕ → ℕ → Z → ℤ × 𝒜p)
    (hlab : ∀ N j, Measurable (labp N j)) (κp : ℕ → ℕ → Kernel (ℤ × 𝒜p) D.𝒜)
    (cube : ℕ → Z → Fin (pc + 1) → ℝ) (gl : 𝒜p → D.𝒜) (εF : ℝ≥0∞)
    {Yb : Type} [MeasurableSpace Yb] (Φ : ℕ → ℕ → Z × D.𝒜 → Yb) (Bad : Set Yb)
    (Md : RelDisp76 ((ℤ × 𝒜p) × D.𝒜) pc k) (ζ : ℝ) (e : Md.E) (HL : L114 RW Λn)
    (HA : RelTailsUp G.relCocycle (backwardClass BL.ρ) Λn) (HU : ShearTailU G BL.ρ) {nP : ℕ}
    (PS : unitAreaLocus A → Matrix (Fin (G.V.N - 2)) (Fin nP) ℝ) (χ : ℝ)
    (HS : RelPrefixTail G PS BL.ρ χ) (hr : 1 ≤ G.V.r) (hnP : nP = (G.V.N - 2) / 2)
    (hPSm : Measurable PS) (hPSi : ∀ x, Function.Injective (PS x).mulVec) :
    Type 1 where
  Rt₀ : ℕ → ℕ → Set (((ℤ × 𝒜p) × D.𝒜) × (Fin (pc + 1) → ℝ))
  hRt₀ : ∀ N j, MeasurableSet (Rt₀ N j)
  hcube : ∀ j, Measurable (cube j)
  sG : ℝ≥0∞
  sR : ℝ≥0∞
  m₀ : ℝ≥0∞
  εB : ℝ≥0∞
  N₀ : ℕ
  δ : ℝ
  /-- (D/G) **the inputs of Lemma 11.5 at the visits** (`Exc115InPenB`: `Exc115InPenA` with the
  walk space in the good locus, `hZg`, and the base law derived, `Mb = Jv - m`) is
  `fun N j => (EX N j).toA` -/
  EX : ℕ → ℕ → Exc115InPenB RW BL Λn Dl δ L mm d PS hr hnP hPSm hPSi
  ctrR : ∀ N j, ((ℤ × 𝒜p) × D.𝒜) × (Fin (pc + 1) → ℝ) → ((EX N j).toA.toInS.C.B.toIn.toExc HL).Z
  hctrR : ∀ N j, Measurable (ctrR N j)
  /-- (D) the size of the bounded terminal correction in the pin `EP` (the paper fixes "the
  fixed terminal cutoff", tex 4746; the representatives of `E_n^*` at the terminal point are
  the symplectic duals of the Hodge frame of `E_n`, moved by a correction of size `≤ Mt` in the
  quotient norm) -/
  Mt : ℝ
  hMt : 0 ≤ Mt
  /-- (D/G) **the splitting operator of the centers is the paper's**: `Sc θ = 𝒫⁻¹ T_j⁻¹ σ θ`,
  `T_j⁻¹ = M(a_{-j}, ·)` the relative cocycle on `𝓑 = E_n ⊕ K` at the terminal point
  `a_j • pz`, `σ θ` the representative of `θ ∈ E_n^*` ("Use `S^{[j]}` with image `C_j` and the
  fixed terminal cutoff", tex 4745–4746; "`θ = Ω(π w, ·)|_{E_n}`", tex 4772), `θ` read in an
  orthonormal basis of the dual Hodge norm (`bθ`, `RelPrefix58.qf_onz`), with a bounded
  terminal correction (`PinS`) -/
  EP : ∀ N j, PinS (EX N j).toA.toInS PS Mt
  Cd : ℝ≥0∞
  /-- (G/D) **the centers of the rows are dominated by the original measure, at the late visits**
`j₀ ≤ j` ("These bounds concern the original measure, before any pencil test", tex 4722–4723; "The
tests themselves cost `O(e^{-c₃m})` in the unrestricted experiment, for `j ≥ Lm`", tex 4887–4888).
Asked only for `j₀ ≤ j`: the law of `EX N j` is `ρ_{Jv}` with `L m ≤ Jv` (`Exc115InPenB.hJv`,
`hνpin`; "`R = Lm ≤ j`", tex 4698), so at a visit `j < L m` the centers of the visit have no such
law, and the consumer `toFlatFcR` uses the domination only at the visits `j₀ ≤ j`. The bounds
`hbd`, `hthr`, `hAthr`, `hUthr`, `hthrS` on the constants of `EX N j` are asked at the same visits.
-/
  hdom : ∀ N j, j₀ ≤ j → ((ρ.restrict (H j)) ⊗ₘ (κp N j).comap (labp N j) (hlab N j)).map
    (fun q => ctrR N j ((labp N j q.1, q.2), cube j q.1)) ≤
      Cd • ((EX N j).toA.toInS.C.B.toIn.toExc HL).ν
  hbd : ∀ N j, j₀ ≤ j →
    Cd * ENNReal.ofReal ((EX N j).toA.toInS.C.B.toIn.toExc HL).bound ≤ εB
  hthr : ∀ N j, j₀ ≤ j → (EX N j).toA.toInS.C.thrA * (EX N j).toA.toInS.C.thrU ≤
    C₁ * Real.exp ((Λn + ε) * (L * mm))
  εA : ℝ≥0∞
  εU : ℝ≥0∞
  εS : ℝ≥0∞
  /-- (D) the slack of the forward degree bound ("allowing `e^{εR}` distortion", tex 4732) -/
  εs : ℝ
  hεs : 0 < εs
  /-- (D) the degree threshold dominates the forward bound: `thrA ≥ C(k+2, iP)² e^{R(Λn+εs)}`,
  `k = N - 2 + r`, `R = L m` ("by the degree `d₀` bound of Lemma 5.5", tex 4730–4731) -/
  hAthr : ∀ N j, j₀ ≤ j → ((G.V.N - 2 + G.V.r + 2).choose (iPpin (G.V.N - 2) G.V.r) : ℝ) ^ 2 *
    Real.exp (((L * mm : ℕ) : ℝ) * (Λn + εs)) ≤ (EX N j).toA.toInS.C.thrA
  /-- (D) order of choices: the forward tails of Lemma 5.5 at time `R = L m` (constants of
  `HA`), times the density bound, are within the share `εA` ("off exponentially small original
  mass in `R`", tex 4753–4754) -/
  hεA : Cd * ENNReal.ofReal (tailA HA hεs (L * mm) (iPpin (G.V.N - 2) G.V.r)) ≤ εA
  /-- (D) the entry level of the start shear -/
  TU : ℝ
  hTU : 1 ≤ TU
  /-- (D) the shear threshold dominates the entry level: `thrU ≥ 2^{k+2} (k+2)! TU^{k+2}` -/
  hUthr : ∀ N j, j₀ ≤ j → 2 ^ (G.V.N - 2 + G.V.r + 2) * (((G.V.N - 2 + G.V.r + 2).factorial : ℝ) *
    TU ^ (G.V.N - 2 + G.V.r + 2)) ≤ (EX N j).toA.toInS.C.thrU
  /-- (D) order of choices: the tail of the start shear at the level `TU` (constants of `HU`),
  times the density bound, is within the share `εU` ("the bounded-time shear at the start,
  allowing `e^{εR}` distortion for the latter by the systole moment", tex 4731–4732) -/
  hεU : Cd * ENNReal.ofReal (HU.bd TU) ≤ εU
  /-- (D) the slack of the prefix estimate ("with arbitrarily small slack", tex 4727) -/
  εP : ℝ
  hεP : 0 < εP
  /-- (D) the threshold of `badS` dominates the prefix bound at time `R = L m`:
  `Cθ e^{(χ + εP) R} ≤ e^{-(λ - ε) R}` ("`‖T_R S^{[j]}‖_J ≤ e^{-(λ_n-ε)R}`", tex 4752–4753;
  `χ = -λ_n` in `HS`) -/
  hthrS : ∀ N j, j₀ ≤ j →
    (EX N j).toA.toInS.C.Cθ * Real.exp ((χ + εP) * ((L * mm : ℕ) : ℝ)) ≤
    Real.exp (-(lam - ε) * (L * mm))
  /-- (D) order of choices: the tail of the relative prefix estimate at time `R = L m`
  (constants of `HS` at size `Mt`), times the density bound, is within the share `εS`
  ("off exponentially small original mass in `R`", tex 4754) -/
  hεS : Cd * ENNReal.ofReal (tailS HS hMt hεP (L * mm)) ≤ εS
  hGdU : ∀ N j, N₀ ≤ N → j₀ ≤ j → ∀ l, ¬ O.GOK h j (lwP gl l) →
    (∀ t, (l, t) ∈ Rt₀ N j → Md.lbl l ∈ Md.C ∧ Md.par l t ∈ Md.W e (Md.lbl l)) ∧
    ∀ CL : CoverList {t | (l, t) ∈ retC (rt0 (Rt₀ N j) (ctrR N j) ((EX N j).toA.toInS.C.bc lam ε))
        (ctrR N j) ((EX N j).toA.toInS.C.B.toIn.toExc HL).B} (Md.dsp l) Md.M₀ ζ,
      Nonempty (RelGraphDataUPS d (G.V.N - 2) G.V.r Λn lam ε Dl C₁ c₂ Ck L mm pc
        {t | (l, t) ∈ retC (rt0 (Rt₀ N j) (ctrR N j) ((EX N j).toA.toInS.C.bc lam ε))
          (ctrR N j) ((EX N j).toA.toInS.C.B.toIn.toExc HL).B} sG
        (O.Dsub j (lwP gl l)) (O.πD j (lwP gl l)) (O.Hd j (lwP gl l)) (O.φ j (lwP gl l)) (O.Q j
            (lwP gl l)) (tauRel h) O.c O.Cz O.Qd CL δ
        ((EX N j).toA.toInS.C.B.toIn.toExc HL) (fun _ _ x => ctrR N j (l, x))
        (EX N j).toA.toInS.C.act
        (EX N j).toA.toInS.C.Tr
        (EX N j).toA.toInS.C.Sc (EX N j).toA.toInS.C.Cθ (EX N j).toA.toInS.eV
        (fun z => hatFrame G.relCocycle ((EX N j).toA.toInS.pz z)
          (PS ((EX N j).toA.toInS.pz z))) Kv)
  /-- (D/C + G/D) **the row data at the failure of the row forecast**: the rows of `Rt₀` at such a
  pair have a retained label and a parameter possible at the level `e` (as in the first part of
  `hGdU`; by the definition of `Rt₀`), and the row data are asked in the form `RelPins.RelRowDataT`
  (`Sec11_Relative/GraphLink.lean`): the time bound `|-log Ω(x, y')| ≤ ζ` of the retained rows ("The
  time bound
  implies `|β(x)| ≪ ζ` at the considered rows", tex 4847–4848) is derived
  from the tie of `-log Ω(x, y')` with the first component of the displacement of the row and from
  Lemma 7.6 (`RelDisp76.eventually_timeBound`). -/
  hRd : ∀ N j, N₀ ≤ N → j₀ ≤ j → ∀ l, O.GOK h j (lwP gl l) → ¬ O.ROK h (lwP gl l) →
    (∀ t, (l, t) ∈ Rt₀ N j → Md.lbl l ∈ Md.C ∧ Md.par l t ∈ Md.W e (Md.lbl l)) ∧
    Nonempty (RelRowDataT d mR pc {t | (l, t) ∈ retC (rt0 (Rt₀ N j) (ctrR N j)
      ((EX N j).toA.toInS.C.bc lam ε)) (ctrR N j) ((EX N j).toA.toInS.C.B.toIn.toExc HL).B}
      sR (O.yr (lwP gl l).1.2) (O.yr (lwP gl l).2) (O.Rf (lwP gl l).1.2) (tauRel h)
      (Md.dsp l) ζ)
  /-- **The averaged cost of the rows that are not retained** (Convention 8.1, tex 2926–2932;
  "Fixed compact losses and the geometric approximation errors at the chosen `ζ` are separate.
  First choose the compact bounds, then `m`, then sufficiently late visits", tex 4888–4891): the
  mean over the visits `j₀ ≤ j ≤ N` of the mass, in the unrestricted hit experiment of the patch,
  of the rows outside `Rt₀` **whose corrected partner `Φ` is outside `Bad`** is at most `m₀` for
  all large `N`.  (tex 3362–3363) -/
  hlateA : ∀ᶠ N : ℕ in atTop, ∑ j ∈ (Finset.Icc 1 N).filter (fun j => j₀ ≤ j),
    ((ρ.restrict (H j)) ⊗ₘ (κp N j).comap (labp N j) (hlab N j))
      ({q | ((labp N j q.1, q.2), cube j q.1) ∉ Rt₀ N j} ∩ (Φ N j ⁻¹' Bad)ᶜ) ≤ N * m₀
  hshare : ((m₀ + (εA + εU + εS)) + εB) + (sG + sR) ≤ εF

/-- the rows retained in the end: rows of `Rt₀` whose center avoids the hull `bc` of the
exceptional centers of the transports and the exceptional set `B` of Lemma 11.5 -/
noncomputable def RelFcInL.Rt {G : Cover (g := g) (κ := κ) μ} {RW : RelWalk G}
    {BL : BaseLaw RW} {d mR : ℕ} {O : RelTestObj D d mR}
    {Kv : Submodule ℝ (StageRelV6.En d)} {h : ℕ} {Λn lam ε Dl C₁ c₂ Ck : ℝ}
    {L mm pc j₀ : ℕ} {H : ℕ → Set Z} {labp : ℕ → ℕ → Z → ℤ × 𝒜p}
    {hlab : ∀ N j, Measurable (labp N j)} {κp : ℕ → ℕ → Kernel (ℤ × 𝒜p) D.𝒜}
    {cube : ℕ → Z → Fin (pc + 1) → ℝ} {gl : 𝒜p → D.𝒜} {εF : ℝ≥0∞}
    {Yb : Type} [MeasurableSpace Yb] {Φ : ℕ → ℕ → Z × D.𝒜 → Yb} {Bad : Set Yb}
    {Md : RelDisp76 ((ℤ × 𝒜p) × D.𝒜) pc k} {ζ : ℝ} {e : Md.E} {HL : L114 RW Λn}
    {HA : RelTailsUp G.relCocycle (backwardClass BL.ρ) Λn} {HU : ShearTailU G BL.ρ} {nP : ℕ}
    {PS : unitAreaLocus A → Matrix (Fin (G.V.N - 2)) (Fin nP) ℝ} {χ : ℝ}
    {HS : RelPrefixTail G PS BL.ρ χ} {hr : 1 ≤ G.V.r} {hnP : nP = (G.V.N - 2) / 2}
    {hPSm : Measurable PS} {hPSi : ∀ x, Function.Injective (PS x).mulVec}
    (F : RelFcInL RW BL O Kv h Λn lam ε Dl C₁ c₂ Ck L mm pc j₀ H labp hlab κp cube gl εF Φ Bad
      Md ζ e HL HA HU PS χ HS hr hnP hPSm hPSi) (N j : ℕ) :
    Set (((ℤ × 𝒜p) × D.𝒜) × (Fin (pc + 1) → ℝ)) :=
  retC (rt0 (F.Rt₀ N j) (F.ctrR N j) ((F.EX N j).toA.toInS.C.bc lam ε)) (F.ctrR N j)
    ((F.EX N j).toA.toInS.C.B.toIn.toExc HL).B

/-- **Lemmas 11.5, 11.6 on the flat experiment of one patch, derived from the per-patch forecast
data** (`Rel24.FlatFcRB` for the forecasts of the patch at `lwP gl`), on the hit experiment of the
patch, step by step:
* the pencils and the graph data (`Exc115InPenB.toA`, `Exc115InPenA.hpar_field`,
  `RelGraphDataUPR.toUPQ`; `RelGraphDataUPQ.toUW`, from `2 ≤ N - 2`);
* the masses of the exceptional centers of Lemmas 5.8, 5.5, 5.2 from the tail certificates `HS`,
  `HA`, `HU` (`PinS.measure_badS`, `Exc115InS.measure_badA`, `Exc115InS.measure_badU`);
* the rows with centers in the hull `bc` are dropped (`RelGraphDataUWQ.toM`), at the cost
  `Cd ν(bc) ≤ εA + εU + εS` per visit in the hit experiment of the patch (`measure_bad_centers_le`,
  `Exc115InC.measure_bc_le`);
* the averaged retention cost is the field `hlateA` plus the cost of the centers in the hull;
* the rows with centers in the exceptional set of Lemma 11.5 are dropped (`RelGraphDataMWQ.toL`),
  summed cost `≤ N εB` (`exc_measure_le`);
* the lists of Lemma 7.6 from the model of the patch at the level `e` (`he : Md.Lists ζ e`, i.e.
  `RelDisp76.exists_lists`), `RelGraphDataLQ.toC`; the graph data (`RelGraphDataCQ.toP`);
* the graph data `RelGraphDataQ` at the failing pairs (`RelGraphDataPQ.toGraphData`, with the
  quotient norm `O.hquot`, `0 < Qd` (`hqk`, from the alternative `S ≠ K`) and the projection
  `RelQ.proj_of_vanish` from `hvan`) and the row data (`RelRowDataP.toRowData`). The share
  bookkeeping `ε_ret + s_G + s_R ≤ ε_F` is the field `hshare`. -/
theorem RelFcInL.toFlatFcR {G : Cover (g := g) (κ := κ) μ} {RW : RelWalk G}
    {BL : BaseLaw RW} {d mR : ℕ} {O : RelTestObj D d mR}
    {Kv : Submodule ℝ (StageRelV6.En d)} {h : ℕ} {Λn lam ε Dl C₁ c₂ Ck : ℝ}
    {L mm pc j₀ : ℕ} {H : ℕ → Set Z} {labp : ℕ → ℕ → Z → ℤ × 𝒜p}
    {hlab : ∀ N j, Measurable (labp N j)} {κp : ℕ → ℕ → Kernel (ℤ × 𝒜p) D.𝒜}
    [hκ : ∀ N j, IsMarkovKernel (κp N j)]
    {cube : ℕ → Z → Fin (pc + 1) → ℝ} {gl : 𝒜p → D.𝒜} {εF : ℝ≥0∞}
    {Yb : Type} [MeasurableSpace Yb] {Φ : ℕ → ℕ → Z × D.𝒜 → Yb} {Bad : Set Yb}
    {Md : RelDisp76 ((ℤ × 𝒜p) × D.𝒜) pc k} {ζ : ℝ} {e : Md.E} {HL : L114 RW Λn}
    {HA : RelTailsUp G.relCocycle (backwardClass BL.ρ) Λn} {HU : ShearTailU G BL.ρ} {nP : ℕ}
    {PS : unitAreaLocus A → Matrix (Fin (G.V.N - 2)) (Fin nP) ℝ} {χ : ℝ}
    {HS : RelPrefixTail G PS BL.ρ χ} {hr : 1 ≤ G.V.r} {hnP : nP = (G.V.N - 2) / 2}
    {hPSm : Measurable PS} {hPSi : ∀ x, Function.Injective (PS x).mulVec}
    (F : RelFcInL RW BL O Kv h Λn lam ε Dl C₁ c₂ Ck L mm pc j₀ H labp hlab κp cube gl εF Φ Bad
      Md ζ e HL HA HU PS χ HS hr hnP hPSm hPSi)
    (hN : 2 ≤ G.V.N - 2) (he : Md.Lists ζ e) (htb : Md.TimeBound ζ e) (hqk : 0 < O.Qd)
    (hvan : ∀ j w, ∀ v ∈ (O.Dsub j w)ᗮ, O.Hd j w v = 0 ∧ O.φ j w v = 0) :
    ∃ Fl : Rel24.FlatFcRB (En d) (En d) (En (d - iPpin (G.V.N - 2) G.V.r)) Λn lam ε Dl C₁ c₂
      Ck L mm ρ (fun _ j => H j) labp hlab κp pc cube (fun j l => O.OK h j (lwP gl l))
      (fun j l => O.GOK h j (lwP gl l)) j₀ Φ Bad, Fl.εret + (Fl.sG + Fl.sR) ≤ εF := by
  classical
  -- the hit experiment of the patch restricted to the pairs whose corrected partner is retained
  have hfm : ∀ N j, Measurable fun q : Z × D.𝒜 => ((labp N j q.1, q.2), cube j q.1) :=
    fun N j => (((hlab N j).comp measurable_fst).prodMk measurable_snd).prodMk
      ((F.hcube j).comp measurable_fst)
  have hdomr : ∀ N j, j₀ ≤ j →
      ((((ρ.restrict (H j)) ⊗ₘ (κp N j).comap (labp N j) (hlab N j)).restrict
        (Φ N j ⁻¹' Bad)ᶜ).map
          (fun q => F.ctrR N j ((labp N j q.1, q.2), cube j q.1))) ≤
        F.Cd • ((F.EX N j).toA.toInS.C.B.toIn.toExc HL).ν := fun N j hj =>
    (Measure.map_mono Measure.restrict_le_self ((F.hctrR N j).comp (hfm N j))).trans
      (F.hdom N j hj)
  -- `toIn8`, `toIn9`: the masses of the exceptional centers
  have hbA : ∀ N j, j₀ ≤ j →
      F.Cd * (F.EX N j).toA.toInS.C.B.ν ((F.EX N j).toA.toInS.C.bc lam ε) ≤
      F.εA + F.εU + F.εS := fun N j hj => by
    refine (mul_le_mul_of_nonneg_left ((F.EX N j).toA.toInS.C.measure_bc_le lam ε)
      zero_le).trans ?_
    rw [mul_add, mul_add]
    exact add_le_add (add_le_add
      ((mul_le_mul_of_nonneg_left ((F.EX N j).toA.toInS.measure_badA HA F.hεs (F.hAthr N j hj))
        zero_le).trans F.hεA)
      ((mul_le_mul_of_nonneg_left ((F.EX N j).toA.toInS.measure_badU HU F.hTU (F.hUthr N j hj))
        zero_le).trans F.hεU))
      ((mul_le_mul_of_nonneg_left ((F.EP N j).measure_badS HS F.hMt F.hεP (F.hthrS N j hj))
        zero_le).trans F.hεS)
  -- `toIn7`: the cost of the rows dropped by the center test, at one visit
  have hper : ∀ N j, j₀ ≤ j →
      (((ρ.restrict (H j)) ⊗ₘ (κp N j).comap (labp N j) (hlab N j)).restrict
          (Φ N j ⁻¹' Bad)ᶜ)
        {q | ((labp N j q.1, q.2), cube j q.1) ∉
          rt0 (F.Rt₀ N j) (F.ctrR N j) ((F.EX N j).toA.toInS.C.bc lam ε)} ≤
        (((ρ.restrict (H j)) ⊗ₘ (κp N j).comap (labp N j) (hlab N j)).restrict
          (Φ N j ⁻¹' Bad)ᶜ)
          {q | ((labp N j q.1, q.2), cube j q.1) ∉ F.Rt₀ N j} +
            (F.εA + F.εU + F.εS) := fun N j hj => by
    have hf : Measurable fun q : Z × D.𝒜 => ((labp N j q.1, q.2), cube j q.1) :=
      (((hlab N j).comp measurable_fst).prodMk measurable_snd).prodMk
        ((F.hcube j).comp measurable_fst)
    have hsub : {q : Z × D.𝒜 | ((labp N j q.1, q.2), cube j q.1) ∉
          rt0 (F.Rt₀ N j) (F.ctrR N j) ((F.EX N j).toA.toInS.C.bc lam ε)} ⊆
        {q | ((labp N j q.1, q.2), cube j q.1) ∉ F.Rt₀ N j} ∪
          (fun q => F.ctrR N j ((labp N j q.1, q.2), cube j q.1)) ⁻¹'
            ((F.EX N j).toA.toInS.C.bc lam ε) := by
      intro q hq
      by_cases h0 : ((labp N j q.1, q.2), cube j q.1) ∈ F.Rt₀ N j
      · exact Or.inr (by_contra fun hc => hq ⟨h0, hc⟩)
      · exact Or.inl h0
    have h2 := measure_bad_centers_le
      (((ρ.restrict (H j)) ⊗ₘ (κp N j).comap (labp N j) (hlab N j)).restrict
          (Φ N j ⁻¹' Bad)ᶜ)
      ((F.EX N j).toA.toInS.C.B.toIn.toExc HL).ν
      (fun q => F.ctrR N j ((labp N j q.1, q.2), cube j q.1))
      ((F.hctrR N j).comp hf) F.Cd (hdomr N j hj)
      ((F.EX N j).toA.toInS.C.measurableSet_bc lam ε)
    calc _ ≤ _ := measure_mono hsub
      _ ≤ _ := measure_union_le _ _
      _ ≤ _ := add_le_add le_rfl (h2.trans (hbA N j hj))
  -- `toIn6`: the averaged retention cost (the field `hlateA` and the centers of the hull)
  have hret₀ : ∀ᶠ N : ℕ in atTop, ∑ j ∈ (Finset.Icc 1 N).filter (fun j => j₀ ≤ j),
      (((ρ.restrict (H j)) ⊗ₘ (κp N j).comap (labp N j) (hlab N j)).restrict
          (Φ N j ⁻¹' Bad)ᶜ)
        {q | ((labp N j q.1, q.2), cube j q.1) ∉
          rt0 (F.Rt₀ N j) (F.ctrR N j) ((F.EX N j).toA.toInS.C.bc lam ε)} ≤
        N * (F.m₀ + (F.εA + F.εU + F.εS)) := by
    filter_upwards [F.hlateA] with N hN₀
    have hN : ∑ j ∈ (Finset.Icc 1 N).filter (fun j => j₀ ≤ j),
        (((ρ.restrict (H j)) ⊗ₘ (κp N j).comap (labp N j) (hlab N j)).restrict
          (Φ N j ⁻¹' Bad)ᶜ) {q | ((labp N j q.1, q.2), cube j q.1) ∉ F.Rt₀ N j} ≤ N * F.m₀ :=
      (Finset.sum_le_sum fun j _ => le_of_eq
        (Measure.restrict_apply ((hfm N j) (F.hRt₀ N j)).compl)).trans hN₀
    have hcard : (((Finset.Icc 1 N).filter (fun j => j₀ ≤ j)).card : ℝ≥0∞) ≤ N := by
      have h1 := Finset.card_filter_le (Finset.Icc 1 N) (fun j => j₀ ≤ j)
      rw [Nat.card_Icc, Nat.add_sub_cancel] at h1
      exact_mod_cast h1
    refine (Finset.sum_le_sum fun j hj => hper N j (Finset.mem_filter.1 hj).2).trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_add (N : ℝ≥0∞) F.m₀]
    exact add_le_add hN (by gcongr)
  have hRt : ∀ N j, MeasurableSet (F.Rt N j) := fun N j =>
    ((F.hRt₀ N j).inter (((F.EX N j).toA.toInS.C.measurableSet_bc lam ε).compl.preimage
      (F.hctrR N j))).inter
      ((((F.EX N j).toA.toInS.C.B.toIn.toExc HL).hBm.preimage (F.hctrR N j)).compl)
  refine ⟨{ Rt := F.Rt
            hRt := hRt
            sG := F.sG
            sR := F.sR
            εret := (F.m₀ + (F.εA + F.εU + F.εS)) + F.εB
            N₀ := F.N₀
            hGd := fun N j hN₀ hj l hfl => ?_
            hRd := fun N j hN₀ hj l hg hok => ?_
            hret := ?_ }, F.hshare⟩
  · -- the graph data: lists from the model of the patch, then the chain of conversions
    obtain ⟨hR, hG⟩ := F.hGdU N j hN₀ hj l hfl
    obtain ⟨CL⟩ := he l {t | (l, t) ∈ F.Rt N j}
      (measurable_prodMk_left (hRt N j)) fun t ht => hR t ht.1.1
    obtain ⟨Gd⟩ := (hG CL).map RelGraphDataUPS.toUPR
    exact ⟨(((((Gd.toUPQ ((F.EX N j).toA.hpar_field HL CL _ Gd.P0 Gd.hP0 Gd.hP0E
      Gd.hP0K)).toUW hN).toM (F.EX N j).toA.toInS.C.hthrA (F.EX N j).toA.toInS.C.hthrU
      (F.hthr N j hj) (F.EX N j).toA.toInS.C.hTr (F.EX N j).toA.toInS.C.hT
      ((F.EX N j).toA.toInS.C.bc lam ε) ((F.EX N j).toA.toInS.C.bad_subset_bc lam ε)
      fun i hi _ x hx => (CL.hAsR i hi hx).1.2).toL (F.EX N j).toA.toInS.C.B.toIn.hS
      fun i hi _ x hx => (CL.hAsR i hi hx).2).toC.toP).toGraphData
      (O.hquot j (lwP gl l)) hqk hfl (RelQ.proj_of_vanish (hvan j (lwP gl l)))⟩
  · -- the row data at the failure of the row forecast
    have hr' : ¬ O.ROK h (lwP gl l) := fun h' => hok ⟨hg, h'⟩
    obtain ⟨hR, ⟨Gr⟩⟩ := F.hRd N j hN₀ hj l hg hr'
    exact ⟨(Gr.toP fun t ht => htb l t (hR t ht.1.1).1 (hR t ht.1.1).2).toRowData hr'⟩
  · -- `toRelFcInL`: the rows with centers in the exceptional set of Lemma 11.5
    filter_upwards [hret₀] with N hN
    have hconv : ∀ j, ((ρ.restrict (H j)) ⊗ₘ (κp N j).comap (labp N j) (hlab N j))
        ({x | ((labp N j x.1, x.2), cube j x.1) ∉ F.Rt N j} ∩ (Φ N j ⁻¹' Bad)ᶜ) =
        (((ρ.restrict (H j)) ⊗ₘ (κp N j).comap (labp N j) (hlab N j)).restrict
          (Φ N j ⁻¹' Bad)ᶜ) {q | ((labp N j q.1, q.2), cube j q.1) ∉ F.Rt N j} := fun j =>
      (Measure.restrict_apply ((hfm N j) (hRt N j)).compl).symm
    refine (Finset.sum_le_sum fun j _ => le_of_eq (hconv j)).trans ?_
    have hs := sum_retC_le_of_mem
      (fun j => ((ρ.restrict (H j)) ⊗ₘ (κp N j).comap (labp N j) (hlab N j)).restrict
        (Φ N j ⁻¹' Bad)ᶜ)
      (fun j q => ((labp N j q.1, q.2), cube j q.1))
      (fun j => (((hlab N j).comp measurable_fst).prodMk measurable_snd).prodMk
        ((F.hcube j).comp measurable_fst))
      (fun j => rt0 (F.Rt₀ N j) (F.ctrR N j) ((F.EX N j).toA.toInS.C.bc lam ε))
      (fun j => F.ctrR N j) (fun j => F.hctrR N j)
      (fun j => ((F.EX N j).toA.toInS.C.B.toIn.toExc HL).ν)
      (fun j => ((F.EX N j).toA.toInS.C.B.toIn.toExc HL).B)
      (fun j => ((F.EX N j).toA.toInS.C.B.toIn.toExc HL).hBm) F.Cd F.εB
      ((Finset.Icc 1 N).filter (fun j => j₀ ≤ j))
      (fun j hj => hdomr N j (Finset.mem_filter.1 hj).2)
      (fun j hj => le_trans (by gcongr; exact exc_measure_le (F.EX N j).toA.toInS.C.B.toIn HL)
        (F.hbd N j (Finset.mem_filter.1 hj).2))
    refine hs.trans ?_
    have hcard : (((Finset.Icc 1 N).filter (fun j => j₀ ≤ j)).card : ℝ≥0∞) ≤ N := by
      have h1 := Finset.card_filter_le (Finset.Icc 1 N) (fun j => j₀ ≤ j)
      rw [Nat.card_Icc, Nat.add_sub_cancel] at h1
      exact_mod_cast h1
    calc _ ≤ (N : ℝ≥0∞) * (F.m₀ + (F.εA + F.εU + F.εS)) +
          N * F.εB := add_le_add hN (by gcongr)
      _ = _ := (mul_add _ _ _).symm

end RelFcL

/-! ## Rank one (`n = 0`): Lemma 11.6 without Lemma 11.5

"For `n = 0` one has `V = D + Q`, so that `[𝖡_a x]_{V/D}` is already `O(ζ)`, and there is only a
strip test" (tex 4880–4881); Remark "Rank one" (tex 4953–4957). -/

section RankOne
open StratumRel RelForecastTests MixedCase StageRelV6 StageRelV7 Dynamics Moduli Thm18 RelFlat
  StageChartsV2 StageForecastV3 StageMixRelV9

/-- **The two-interval estimate for a scalar test**: an affine pencil `v + σ w` of a normed
space with `‖v‖ + ‖w‖ = 1` is smaller than `η ≤ 1/3` only on a set of parameters of length at
most `12 η` (if `‖w‖ < 1/3` the pencil is never small; otherwise two parameters where it is
small differ by less than `6 η`). -/
theorem volume_affine_small_le {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] (v w : Λ)
    (hvw : ‖v‖ + ‖w‖ = 1) {η : ℝ} (hη3 : η ≤ 1 / 3) :
    volume {σ : ℝ | σ ∈ Icc (-1 : ℝ) 1 ∧ ‖v + σ • w‖ < η} ≤ ENNReal.ofReal (12 * η) := by
  by_cases hne : ∃ σ₁ : ℝ, σ₁ ∈ Icc (-1 : ℝ) 1 ∧ ‖v + σ₁ • w‖ < η
  · obtain ⟨σ₁, hσ₁, h₁⟩ := hne
    have hw : 1 / 3 ≤ ‖w‖ := by
      by_contra hw
      push Not at hw
      have h1 : ‖σ₁ • w‖ ≤ ‖w‖ := by
        rw [norm_smul, Real.norm_eq_abs]
        have h2 : |σ₁| ≤ 1 := abs_le.2 hσ₁
        nlinarith [norm_nonneg w]
      have h2 : ‖v‖ - ‖σ₁ • w‖ ≤ ‖v + σ₁ • w‖ := by
        have h3 := norm_sub_norm_le v (-(σ₁ • w))
        rwa [norm_neg, sub_neg_eq_add] at h3
      linarith
    have hsub : {σ : ℝ | σ ∈ Icc (-1 : ℝ) 1 ∧ ‖v + σ • w‖ < η} ⊆
        Icc (σ₁ - 6 * η) (σ₁ + 6 * η) := by
      rintro σ ⟨-, hσ⟩
      have h3 : ‖(σ - σ₁) • w‖ < 2 * η := by
        have h4 : (σ - σ₁) • w = (v + σ • w) - (v + σ₁ • w) := by rw [sub_smul]; abel
        rw [h4]
        exact (norm_sub_le _ _).trans_lt (by linarith)
      rw [norm_smul, Real.norm_eq_abs] at h3
      have h4 : |σ - σ₁| < 6 * η := by
        by_contra hc
        push Not at hc
        have h5 := mul_le_mul hc hw (by norm_num) (abs_nonneg (σ - σ₁))
        linarith
      rw [abs_lt] at h4
      exact ⟨by linarith, by linarith⟩
    refine (measure_mono hsub).trans ?_
    rw [Real.volume_Icc]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  · refine (measure_mono (show _ ⊆ (∅ : Set ℝ) from fun σ hσ => (hne ⟨σ, hσ⟩).elim)).trans ?_
    simp

/-- **The rank-one smallness from the tie of the displacement with the graph map**
(linear algebra; "For `n = 0` one has `V = D + Q`, so that `[𝖡_a x]_{V/D}` is already `O(ζ)`",
tex 4880–4881).  Lower-level hypotheses:
* `hlink` (D + G): at every retained row `x`, `H x - φ(x) ι_Q(z)` is within `Ce` of `D`, `z` the
  third component of the displacement of the row, i.e. the coordinates of `Γ_j(Hx/d)` (tex
  4828–4830); for `n = 0`, `C_j = 0` (tex 4529–4530) and `Γ_j` is the projection of `V = D + Q` onto
  `Q` along `D` (tex 4795–4798), and the rows have `φ(x) = Ω(x, y) = 1` (tex 4506);
* `hφ` (G, compactness), `hιn`, `hCι` (D): bounds of `φ` on the rows and of the coordinates of
  `Q`;
* `CoverList.hclose` (Lemma 7.6): the displacement of a row assigned to an alternative is within
  `2ζ` of the center of the alternative. Conclusion: `dist(𝖡_i x, D) ≤ Ce + Cφ Cι 2ζ` for every row
  `x` assigned to the alternative `i`, `𝖡_i = H - φ ⊗ ι_Q(z_i)`. -/
theorem infDist_rankOne_le {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {p kq M₀ : ℕ}
    {ζ : ℝ} {Ret : Set (Fin (p + 1) → ℝ)}
    {dsp : (Fin (p + 1) → ℝ) → ℝ × ℝ × (Fin kq → ℝ)} (CL : CoverList Ret dsp M₀ ζ)
    (Dsub : Submodule ℝ V) (Hd : V →L[ℝ] V) (φ : V →L[ℝ] ℝ)
    (ιQ : (Fin kq → ℝ) →L[ℝ] V) {Cι Cφ Ce : ℝ} (hCι : 0 ≤ Cι)
    (hιn : ∀ q, ‖ιQ q‖ ≤ Cι * ‖q‖) (x₀ : V) (w : Fin (p + 1) → V)
    (hφ : ∀ t ∈ Ret, |φ (x₀ + ∑ k, t k • w k)| ≤ Cφ)
    (hlink : ∀ t ∈ Ret, infDist (Hd (x₀ + ∑ k, t k • w k) -
      φ (x₀ + ∑ k, t k • w k) • ιQ (dsp t).2.2) (Dsub : Set V) ≤ Ce) :
    ∀ i ∈ CL.alts, ∀ t ∈ CL.As i,
      infDist ((Hd - φ.smulRight (ιQ (CL.ctr i).2.2)) (x₀ + ∑ k, t k • w k)) (Dsub : Set V) ≤
        Ce + Cφ * (Cι * (2 * ζ)) := by
  intro i hi t ht
  have htR : t ∈ Ret := CL.hAsR i hi ht
  set x := x₀ + ∑ k, t k • w k with hx
  have h1 := hlink t htR
  have h2 := hφ t htR
  rw [← hx] at h1 h2
  have hCφ : 0 ≤ Cφ := (abs_nonneg _).trans h2
  have hd : ‖(dsp t).2.2 - (CL.ctr i).2.2‖ ≤ 2 * ζ :=
    ((dist_parts_le (dsp t) (CL.ctr i)).2.trans (CL.hclose i hi t ht).le)
  have hsplit : (Hd - φ.smulRight (ιQ (CL.ctr i).2.2)) x =
      (Hd x - φ x • ιQ (dsp t).2.2) + φ x • ιQ ((dsp t).2.2 - (CL.ctr i).2.2) := by
    have h0 : (Hd - φ.smulRight (ιQ (CL.ctr i).2.2)) x = Hd x - φ x • ιQ (CL.ctr i).2.2 := rfl
    rw [h0, map_sub, smul_sub]
    abel
  have h3 : ‖φ x • ιQ ((dsp t).2.2 - (CL.ctr i).2.2)‖ ≤ Cφ * (Cι * (2 * ζ)) := by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul h2 ((hιn _).trans (mul_le_mul_of_nonneg_left hd hCι)) (norm_nonneg _) hCφ
  calc infDist ((Hd - φ.smulRight (ιQ (CL.ctr i).2.2)) x) (Dsub : Set V)
      ≤ infDist (Hd x - φ x • ιQ (dsp t).2.2) (Dsub : Set V) +
        dist ((Hd - φ.smulRight (ιQ (CL.ctr i).2.2)) x) (Hd x - φ x • ιQ (dsp t).2.2) :=
        infDist_le_infDist_add_dist
    _ ≤ Ce + Cφ * (Cι * (2 * ζ)) := by
        refine add_le_add h1 ?_
        rw [hsplit, dist_eq_norm, add_sub_cancel_left]
        exact h3

variable {V Wq : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup Wq]
  [InnerProductSpace ℝ Wq]

/-- **The graph data of Lemma 11.6 in rank one (`n = 0`), at one pair of section labels where
the graph forecast fails**, for the retained rows `Ret` and a cover list `CL` of Lemma 7.6.
"For `n = 0` one has `V = D + Q`, so that `[𝖡_a x]_{V/D}` is already `O(ζ)`, and there is only a
strip test" (tex 4880–4881); "When `n = 0` the comparison complement is `Q` and `v_C = 0`.  Only
the linear strip estimate and packing in `S` are needed" (Remark "Rank one", tex 4953–4957).
There is no wedge `p₀`, no center of Lemma 11.5 and no decomposition (11.4): the fields of
`RelPins.RelGraphDataUPR` about them are absent.  Fields and classification:
* `hRc`, `ιQ`, `Cι`, `hιn`, `hιQ`, `hdspz`, `K₀`, `cξ`, `e`, `ab`, `hdec`, `hcD`, `hcK`, `habD`,
  `habK`, `he`, `Cξ`, `hc`, `hab`, `hCk`, `hτc`, `x₀`, `w`, `Cb`, `hCb`, `hbasis`: as in
  `RelGraphDataUPR` (same classes and quotes there; for `n = 0` the absolute complement is
  zero, so `ab = 0` satisfies its fields);
* `hCι` (D): the coordinates of `Q` have a nonnegative bound;
* `Cφ`, `hφ` (G, compactness; D): `φ = Ω(·, y)|_D` is bounded on the retained rows (for the
  paper's rows `φ(x) = Ω(x, y) = 1`, tex 4506);
* `Ce`, `hlink` (D + G): **the tie of the displacement with the graph map**: at a retained row
  `x` with displacement `(·, ·, z)`, `H x - φ(x) ι_Q(z)` is within `C_e e^{-(D_loss+2)m}` of
  `D`.  The third component of the displacement is `Γ_j(Hx/d)` (tex 4828–4830), `Γ_j : V → Q` "the
  identity on `Q` and zero on `D + C_j`" (tex 4795–4798); for `n = 0`, `C_j = 0` (tex
  4529–4530) and `V = D + Q` (tex 4880), so `Hx/d - Γ_j(Hx/d) ∈ D` exactly, and the error is
  the comparison error of the coordinates of the model, asked below the level of the test
  ("once the comparison errors are small enough", tex 4832–4833).  This is not the smallness
  of `𝖡_a x`: no alternative of the list occurs in it;
* `hζ` (C): the tolerance of the list is at most `e^{-(D_loss+2)m}` ("`ζ = e^{-(D_loss+2)m}`",
  tex 4854);
* `hCs` (C): the constant `C₁` of the abstract test is chosen above `3 c₂ C_s`,
  `C_s = C_e + 2 C_φ C_ι`;
* **derived, not asked** (`RelGraphData0.hsm`, from `hlink`, `hφ`, `hζ` and the list of
  Lemma 7.6, `CoverList.hclose`): the rows assigned to an alternative have `[𝖡_a x]_{V/D}` of
  size `O(ζ)` (tex 4880–4881);
* `hsG` (D, order of choices): the bound of the lemma is at most the share `s_G` ("the failing
  fraction on this pair of labels is `O_σ(M₀ e^{-c₂m})`", tex 4883–4885), with the strip term
  and `4 e^{-m}` for each coordinate of `Q`.
No field is the conclusion of Lemma 11.6: `toGraphData` builds `RelGraphDataQ` with a scalar
test and `RelGraphDataQ.volume_le` (the strip estimate) gives the bound. -/
structure RelGraphData0 (Dl C₁ c₂ Ck : ℝ) (m p : ℕ) (Ret : Set (Fin (p + 1) → ℝ))
    (sG : ℝ≥0∞) (Dsub : Submodule ℝ V) (Hd : V →L[ℝ] V) (φ : V →L[ℝ] ℝ)
    (Q : Submodule ℝ V) (τ c Cz : ℝ) (qk : ℕ) {kq M₀ : ℕ} {ζ : ℝ}
    {dsp : (Fin (p + 1) → ℝ) → ℝ × ℝ × (Fin kq → ℝ)} (CL : CoverList Ret dsp M₀ ζ) :
    Type where
  hRc : Ret ⊆ Icc (0 : Fin (p + 1) → ℝ) 1
  ιQ : (Fin kq → ℝ) →L[ℝ] V
  Cι : ℝ
  hιn : ∀ q, ‖ιQ q‖ ≤ Cι * ‖q‖
  hιQ : ∀ q, ιQ q ∈ Q
  hdspz : ∀ t ∈ Ret, Cι * ‖(dsp t).2.2‖ ≤ Cz * c
  K₀ : Fin qk → Submodule ℝ V
  cξ : Fin qk → V →L[ℝ] ℝ
  e : Fin qk → V
  ab : V →L[ℝ] V
  hdec : ∀ w, w - (∑ i, cξ i w • e i + ab w) ∈ Dsub
  hcD : ∀ i, ∀ v ∈ Dsub, cξ i v = 0
  hcK : ∀ i, ∀ v ∈ K₀ i, cξ i v = 0
  habD : ∀ v ∈ Dsub, ab v = 0
  habK : ∀ i, ∀ v ∈ K₀ i, ab v = 0
  he : ∀ i, ‖e i‖ ≤ 1
  Cξ : ℝ
  hc : ∀ i, ‖cξ i‖ ≤ Cξ
  hab : ‖ab‖ ≤ Cξ
  hCk : ((qk : ℝ) + 1) * Cξ ≤ Ck
  hτc : 0 < τ * c
  x₀ : V
  w : Fin (p + 1) → V
  Cb : ℝ
  hCb : 0 < Cb
  hbasis : ∀ v ∈ Dsub, ∃ (a₀ : ℝ) (a : Fin (p + 1) → ℝ),
    v = a₀ • x₀ + ∑ i, a i • w i ∧ |a₀| + ∑ i, |a i| ≤ Cb * ‖v‖
  hCι : 0 ≤ Cι
  Cφ : ℝ
  hφ : ∀ t ∈ Ret, |φ (x₀ + ∑ k, t k • w k)| ≤ Cφ
  Ce : ℝ
  hlink : ∀ t ∈ Ret, infDist (Hd (x₀ + ∑ k, t k • w k) -
    φ (x₀ + ∑ k, t k • w k) • ιQ (dsp t).2.2) (Dsub : Set V) ≤ Ce * Real.exp (-(Dl + 2) * m)
  hζ : ζ ≤ Real.exp (-(Dl + 2) * m)
  hCs : 3 * (c₂ * (Ce + 2 * (Cφ * Cι))) ≤ C₁
  hsG : M₀ * (ENNReal.ofReal ((4 * ((p + 1 : ℕ) : ℝ) + 4) * Real.exp (-(m : ℝ)) /
    (τ * c / Cb)) + qk * ENNReal.ofReal (4 * Real.exp (-(m : ℝ)))) ≤ sG

/-- the compact constant of the rank-one smallness: `C_s = C_e + 2 C_φ C_ι` -/
@[reducible] def RelGraphData0.Cs {Dl C₁ c₂ Ck : ℝ} {m p : ℕ} {Ret : Set (Fin (p + 1) → ℝ)}
    {sG : ℝ≥0∞} {Dsub : Submodule ℝ V} {Hd : V →L[ℝ] V} {φ : V →L[ℝ] ℝ} {Q : Submodule ℝ V}
    {τ c Cz : ℝ} {qk : ℕ} {kq M₀ : ℕ} {ζ : ℝ}
    {dsp : (Fin (p + 1) → ℝ) → ℝ × ℝ × (Fin kq → ℝ)} {CL : CoverList Ret dsp M₀ ζ}
    (G : RelGraphData0 Dl C₁ c₂ Ck m p Ret sG Dsub Hd φ Q τ c Cz qk CL) : ℝ :=
  G.Ce + 2 * (G.Cφ * G.Cι)

/-- **The rank-one smallness, derived**: the rows assigned to an alternative have
`dist(𝖡_a x, D) ≤ C_s e^{-(D_loss+2)m}` ("For `n = 0` one has `V = D + Q`, so that `[𝖡_a x]_{V/D}`
is already `O(ζ)`", tex 4880–4881), from the tie `hlink` of the displacement with the graph map,
the list of Lemma 7.6 (`CoverList.hclose`) and the tolerance `hζ` (`infDist_rankOne_le`). -/
theorem RelGraphData0.hsm {Dl C₁ c₂ Ck : ℝ} {m p : ℕ} {Ret : Set (Fin (p + 1) → ℝ)}
    {sG : ℝ≥0∞} {Dsub : Submodule ℝ V} {Hd : V →L[ℝ] V} {φ : V →L[ℝ] ℝ} {Q : Submodule ℝ V}
    {τ c Cz : ℝ} {qk : ℕ} {kq M₀ : ℕ} {ζ : ℝ}
    {dsp : (Fin (p + 1) → ℝ) → ℝ × ℝ × (Fin kq → ℝ)} {CL : CoverList Ret dsp M₀ ζ}
    (G : RelGraphData0 Dl C₁ c₂ Ck m p Ret sG Dsub Hd φ Q τ c Cz qk CL) :
    ∀ i ∈ CL.alts, ∀ t ∈ CL.As i,
      infDist ((Hd - φ.smulRight (G.ιQ (CL.ctr i).2.2)) (G.x₀ + ∑ k, t k • G.w k))
        (Dsub : Set V) ≤ G.Cs * Real.exp (-(Dl + 2) * m) := by
  intro i hi t ht
  have h := infDist_rankOne_le CL Dsub Hd φ G.ιQ G.hCι G.hιn G.x₀ G.w G.hφ G.hlink i hi t ht
  have hCφ : 0 ≤ G.Cφ := (abs_nonneg _).trans (G.hφ t (CL.hAsR i hi ht))
  have h2 : G.Cφ * (G.Cι * (2 * ζ)) ≤ G.Cφ * (G.Cι * (2 * Real.exp (-(Dl + 2) * m))) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left G.hζ zero_le_two) G.hCι) hCφ
  calc _ ≤ G.Ce * Real.exp (-(Dl + 2) * m) + G.Cφ * (G.Cι * (2 * ζ)) := h
    _ ≤ G.Ce * Real.exp (-(Dl + 2) * m) +
        G.Cφ * (G.Cι * (2 * Real.exp (-(Dl + 2) * m))) := by linarith
    _ = G.Cs * Real.exp (-(Dl + 2) * m) := by
        simp only [RelGraphData0.Cs]
        ring

/-- **`RelGraphDataQ` (Lemma 11.6) from the rank-one data**: the test is the scalar
`T = 3 e^{Λ_n L m - D_loss m + m}` on any normed space `Λ` with a unit vector `u` (the
two-interval bound is `volume_affine_small_le`, with `δ = 4 e^{-m}`), the pencil of a row is
`c₂ dist(𝖡_a x, D + K₀ k) u`, of size `O(ζ)` by `hsm`, constant along the chord (`B₁ = 0`,
`hl = 1`, `M = 1`).  No input of Lemma 11.5 is used. -/
noncomputable def RelGraphData0.toGraphData {Λ : Type} [NormedAddCommGroup Λ]
    [NormedSpace ℝ Λ] {Λn lam ε Dl C₁ c₂ Ck : ℝ} {L m p : ℕ}
    {Ret : Set (Fin (p + 1) → ℝ)} {sG : ℝ≥0∞} {Dsub : Submodule ℝ V} {πD : V →L[ℝ] Wq}
    {Hd : V →L[ℝ] V} {φ : V →L[ℝ] ℝ} {Q : Submodule ℝ V} {τ c Cz : ℝ} {qk : ℕ} {kq M₀ : ℕ}
    {ζ : ℝ} {dsp : (Fin (p + 1) → ℝ) → ℝ × ℝ × (Fin kq → ℝ)} {CL : CoverList Ret dsp M₀ ζ}
    (G : RelGraphData0 Dl C₁ c₂ Ck m p Ret sG Dsub Hd φ Q τ c Cz qk CL)
    (hquot : ∀ v, ‖πD v‖ = infDist v (Dsub : Set V)) (hqk : 0 < qk)
    (hfail : ¬ RelGraphTest Hd φ πD Q τ c Cz)
    (hproj : ∀ v, ∃ u ∈ Dsub, ‖u‖ ≤ ‖v‖ ∧ Hd u = Hd v ∧ φ u = φ v)
    (u : Λ) (hu : ‖u‖ = 1) (hc₂ : 0 ≤ c₂) (hC₁ : 0 ≤ C₁) (hDl : 1 ≤ Dl) (hε : 0 ≤ ε) :
    RelGraphDataQ V Wq Λ Λn lam ε Dl C₁ c₂ Ck L m p Ret sG where
  Dsub := Dsub
  qk := qk
  hqk := hqk
  K₀ := G.K₀
  πD := πD
  hquot := hquot
  cξ := G.cξ
  e := G.e
  ab := G.ab
  hdec := G.hdec
  hcD := G.hcD
  hcK := G.hcK
  habD := G.habD
  habK := G.habK
  he := G.he
  Cξ := G.Cξ
  hc := G.hc
  hab := G.hab
  hCk := G.hCk
  Hd := Hd
  φ := φ
  Q := Q
  τ := τ
  c := c
  Cz := Cz
  hτc := G.hτc
  hfail := hfail
  x₀ := G.x₀
  w := G.w
  Cb := G.Cb
  hCb := G.hCb
  hbasis := G.hbasis
  hproj := hproj
  ι := ℝ × ℝ × (Fin kq → ℝ)
  alts := CL.alts
  M₀ := M₀
  hM₀ := CL.hM₀
  z := fun i => G.ιQ (CL.ctr i).2.2
  hzQ := fun i _ => G.hιQ _
  hz := fun i hi => by
    obtain ⟨t, ht, he⟩ := CL.hctr i hi
    rw [he]; exact (G.hιn _).trans (G.hdspz t ht)
  hl := 1
  δ := 4 * Real.exp (-(m : ℝ))
  hhl := one_pos
  M := 1
  hM := by norm_num
  As := CL.As
  hAs := CL.hAs
  hAsc := fun i hi => (CL.hAsR i hi).trans G.hRc
  hRet := CL.hRet
  pen := fun i k t => (c₂ * infDist ((Hd - φ.smulRight (G.ιQ (CL.ctr i).2.2))
    (G.x₀ + ∑ k, t k • G.w k)) ((Dsub ⊔ G.K₀ k : Submodule ℝ V) : Set V)) • u
  hpen := fun i _ k t _ => by
    rw [norm_smul, hu, mul_one, Real.norm_eq_abs]; exact le_abs_self _
  htest := fun i hi k x hx => by
    refine ⟨fun _ => (3 * Real.exp (Λn * (L * m) + (m - Dl * m))) •
      ContinuousLinearMap.id ℝ Λ, 0, fun v w hvw => ?_, fun s _ _ => ?_⟩
    · have hE : Real.exp (Λn * (L * m) - Dl * m) =
          Real.exp (Λn * (L * m) + (m - Dl * m)) * Real.exp (-(m : ℝ)) := by
        rw [← Real.exp_add]; congr 1; ring
      have hsub : {σ' : ℝ | σ' ∈ Icc (-1 : ℝ) 1 ∧
          ‖((3 * Real.exp (Λn * (L * m) + (m - Dl * m))) • ContinuousLinearMap.id ℝ Λ)
            (v + σ' • w)‖ < Real.exp (Λn * (L * m) - Dl * m)} ⊆
          {σ : ℝ | σ ∈ Icc (-1 : ℝ) 1 ∧ ‖v + σ • w‖ < Real.exp (-(m : ℝ)) / 3} := by
        rintro σ ⟨hσ, h⟩
        refine ⟨hσ, ?_⟩
        replace h : ‖(3 * Real.exp (Λn * (L * m) + (m - Dl * m))) • (v + σ • w)‖ <
            Real.exp (Λn * (L * m) - Dl * m) := h
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), hE] at h
        have hp := Real.exp_pos (Λn * (L * m) + (m - Dl * m))
        have h' : Real.exp (Λn * (L * m) + (m - Dl * m)) * (3 * ‖v + σ • w‖) <
            Real.exp (Λn * (L * m) + (m - Dl * m)) * Real.exp (-(m : ℝ)) := by linarith
        have := lt_of_mul_lt_mul_left h' hp.le
        linarith
      refine (measure_mono hsub).trans ((volume_affine_small_le v w hvw ?_).trans
        (ENNReal.ofReal_le_ofReal (by linarith)))
      have : Real.exp (-(m : ℝ)) ≤ 1 := Real.exp_le_one_iff.2 (by simp)
      linarith
    · rw [smul_zero, add_zero]
      set a := infDist ((Hd - φ.smulRight (G.ιQ (CL.ctr i).2.2))
        (G.x₀ + ∑ k, x k • G.w k)) ((Dsub ⊔ G.K₀ k : Submodule ℝ V) : Set V) with ha
      change ‖(3 * Real.exp (Λn * (L * m) + (m - Dl * m))) • ((c₂ * a) • u)‖ ≤ _
      rw [norm_smul, norm_smul, hu, mul_one, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_pos (by positivity)]
      have ha0 : 0 ≤ a := infDist_nonneg
      have ha1 : a ≤ G.Cs * Real.exp (-(Dl + 2) * m) :=
        (infDist_le_infDist_of_subset (fun y hy => (le_sup_left : Dsub ≤ Dsub ⊔ G.K₀ k) hy)
          ⟨0, Dsub.zero_mem⟩).trans (G.hsm i hi x hx)
      rw [abs_of_nonneg (mul_nonneg hc₂ ha0), Real.exp_add]
      have hA := Real.exp_pos (Λn * (L * m))
      have hB : Real.exp ((m : ℝ) - Dl * m) ≤ 1 := by
        rw [Real.exp_le_one_iff]
        have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
        nlinarith
      have hB0 := Real.exp_pos ((m : ℝ) - Dl * m)
      have hz := Real.exp_pos (-(Dl + 2) * m)
      have hy := Real.exp_pos (-(lam - ε) * (L * m))
      have hA' : Real.exp (Λn * (L * m)) ≤ Real.exp ((Λn + ε) * (L * m)) := by
        apply Real.exp_le_exp.2
        have : (0 : ℝ) ≤ (L : ℝ) * m := by positivity
        nlinarith
      have ht0 : 0 ≤ c₂ * (G.Cs * Real.exp (-(Dl + 2) * m)) :=
        mul_nonneg hc₂ (ha0.trans ha1)
      calc 3 * (Real.exp (Λn * (L * m)) * Real.exp ((m : ℝ) - Dl * m)) * (c₂ * a)
          ≤ 3 * (Real.exp (Λn * (L * m)) * 1) * (c₂ * (G.Cs * Real.exp (-(Dl + 2) * m))) := by
            gcongr
        _ = Real.exp (Λn * (L * m)) * ((3 * (c₂ * G.Cs)) * Real.exp (-(Dl + 2) * m)) := by ring
        _ ≤ Real.exp ((Λn + ε) * (L * m)) * (C₁ * Real.exp (-(Dl + 2) * m)) := by
            have h1 : (3 * (c₂ * G.Cs)) * Real.exp (-(Dl + 2) * m) ≤
                C₁ * Real.exp (-(Dl + 2) * m) := mul_le_mul_of_nonneg_right G.hCs hz.le
            have h0 : 0 ≤ (3 * (c₂ * G.Cs)) * Real.exp (-(Dl + 2) * m) := by linarith
            exact mul_le_mul hA' h1 h0 (Real.exp_pos _).le
        _ ≤ C₁ * Real.exp ((Λn + ε) * (L * m)) *
            (Real.exp (-(lam - ε) * (L * m)) + Real.exp (-(Dl + 2) * m)) := by
            have h2 : 0 ≤ C₁ * Real.exp ((Λn + ε) * (L * m)) * Real.exp (-(lam - ε) * (L * m)) :=
              by positivity
            nlinarith
  hsG := by
    have h := G.hsG
    simpa using h

variable {Z : Type} [MeasurableSpace Z] {ρ : Measure Z} [IsFiniteMeasure ρ] {W : ℕ → Z → ℝ}
  {Bst : ℝ} {D : ChartsR ρ W Bst} {k : ℕ} {𝒜p : Type} [MeasurableSpace 𝒜p]

open MixRel22 (lwP) in
open RelLists76 in
/-- **The forecast data of Lemma 11.6 in rank one (`n = 0`) on the hit experiment of a patch**
(the rank-one counterpart of `RelFcInL`; "For `n = 0` one has `V = D + Q` … there is only a
strip test", tex 4880–4881; Remark "Rank one", tex 4953–4957).  No object of Lemma 11.5 occurs:
no walk, no centers, no exceptional sets, no tails of Lemmas 5.2, 5.5, 5.8.  Fields:
* `Rt₀`, `hRt₀` (D/G): the retained rows of the hit experiment; `hcube` (D);
* `sG`, `sR`, `m₀`, `N₀` (D): the shares and the first block;
* `hGd0` (E Lemma 7.6 + G/D): at a pair of labels where the graph forecast fails, the retained
  rows have their label in the compact set of the list model and their parameter among the
  possible ones at the level `e` (as in `RelFcInL.hGdU`), and for every cover list of
  Lemma 7.6 the rank-one graph data `RelGraphData0` exist;
* `hRd` (D/C + G/D): the row data at the failure of the row forecast (as in `RelFcInL`, on the rows
  of `Rt₀`; "The linear strip estimate therefore handles row failure", tex 4848): the retained rows
  have a retained label and a possible parameter, and the data are `RelPins.RelRowDataT` (the time
  bound of the rows is derived from Lemma 7.6);
* `hlateA`: the averaged cost of the rows that are not retained and whose corrected partner is
  outside `Bad` (as in `RelFcInL`, Convention 8.1, tex 2926–2932, 4888–4891);
* `hshare` (D, order of choices): `m₀ + s_G + s_R ≤ ε_F`.
No field is the conclusion of Lemma 11.6. -/
structure RelFcIn0 {d mR : ℕ} (O : RelTestObj D d mR) (h : ℕ) (Dl C₁ c₂ Ck : ℝ)
    (mm pc j₀ : ℕ) (H : ℕ → Set Z) (labp : ℕ → ℕ → Z → ℤ × 𝒜p)
    (hlab : ∀ N j, Measurable (labp N j)) (κp : ℕ → ℕ → Kernel (ℤ × 𝒜p) D.𝒜)
    (cube : ℕ → Z → Fin (pc + 1) → ℝ) (gl : 𝒜p → D.𝒜) (εF : ℝ≥0∞)
    {Yb : Type} [MeasurableSpace Yb] (Φ : ℕ → ℕ → Z × D.𝒜 → Yb) (Bad : Set Yb)
    (Md : RelDisp76 ((ℤ × 𝒜p) × D.𝒜) pc k) (ζ : ℝ) (e : Md.E) where
  Rt₀ : ℕ → ℕ → Set (((ℤ × 𝒜p) × D.𝒜) × (Fin (pc + 1) → ℝ))
  hRt₀ : ∀ N j, MeasurableSet (Rt₀ N j)
  hcube : ∀ j, Measurable (cube j)
  sG : ℝ≥0∞
  sR : ℝ≥0∞
  m₀ : ℝ≥0∞
  N₀ : ℕ
  hGd0 : ∀ N j, N₀ ≤ N → j₀ ≤ j → ∀ l, ¬ O.GOK h j (lwP gl l) →
    (∀ t, (l, t) ∈ Rt₀ N j → Md.lbl l ∈ Md.C ∧ Md.par l t ∈ Md.W e (Md.lbl l)) ∧
    ∀ CL : CoverList {t | (l, t) ∈ Rt₀ N j} (Md.dsp l) Md.M₀ ζ,
      Nonempty (RelGraphData0 Dl C₁ c₂ Ck mm pc {t | (l, t) ∈ Rt₀ N j} sG
        (O.Dsub j (lwP gl l)) (O.Hd j (lwP gl l)) (O.φ j (lwP gl l)) (O.Q j (lwP gl l))
        (tauRel h) O.c O.Cz O.Qd CL)
  hRd : ∀ N j, N₀ ≤ N → j₀ ≤ j → ∀ l, O.GOK h j (lwP gl l) → ¬ O.ROK h (lwP gl l) →
    (∀ t, (l, t) ∈ Rt₀ N j → Md.lbl l ∈ Md.C ∧ Md.par l t ∈ Md.W e (Md.lbl l)) ∧
    Nonempty (RelPins.RelRowDataT d mR pc {t | (l, t) ∈ Rt₀ N j} sR (O.yr (lwP gl l).1.2)
      (O.yr (lwP gl l).2) (O.Rf (lwP gl l).1.2) (tauRel h) (Md.dsp l) ζ)
  hlateA : ∀ᶠ N : ℕ in atTop, ∑ j ∈ (Finset.Icc 1 N).filter (fun j => j₀ ≤ j),
    ((ρ.restrict (H j)) ⊗ₘ (κp N j).comap (labp N j) (hlab N j))
      ({q | ((labp N j q.1, q.2), cube j q.1) ∉ Rt₀ N j} ∩ (Φ N j ⁻¹' Bad)ᶜ) ≤ N * m₀
  hshare : m₀ + (sG + sR) ≤ εF

open MixRel22 (lwP) in
open RelLists76 in
/-- **Lemma 11.6 on the flat experiment of a patch in rank one, derived**: the data
`Rel24.FlatFcRB` from `RelFcIn0`, in any normed space `Λ` with a unit vector and for any
constants `Λ_n`, `λ`, `ε ≥ 0`, `L` of the abstract test (they are not used by a rank-one
argument; `D_loss ≥ 1`).  The lists of Lemma 7.6 come from the model of the patch (`he`), the
graph data from `RelGraphData0.toGraphData` (scalar test, no Lemma 11.5), the row data from
`RelRowDataP.toRowData`; all rows of `Rt₀` are retained. -/
theorem RelFcIn0.toFlatFcR {d mR : ℕ} {O : RelTestObj D d mR} {h : ℕ} {Dl C₁ c₂ Ck : ℝ}
    {mm pc j₀ : ℕ} {H : ℕ → Set Z} {labp : ℕ → ℕ → Z → ℤ × 𝒜p}
    {hlab : ∀ N j, Measurable (labp N j)} {κp : ℕ → ℕ → Kernel (ℤ × 𝒜p) D.𝒜}
    {cube : ℕ → Z → Fin (pc + 1) → ℝ} {gl : 𝒜p → D.𝒜} {εF : ℝ≥0∞}
    {Yb : Type} [MeasurableSpace Yb] {Φ : ℕ → ℕ → Z × D.𝒜 → Yb} {Bad : Set Yb}
    {Md : RelDisp76 ((ℤ × 𝒜p) × D.𝒜) pc k} {ζ : ℝ} {e : Md.E}
    (F : RelFcIn0 O h Dl C₁ c₂ Ck mm pc j₀ H labp hlab κp cube gl εF Φ Bad Md ζ e)
    {Λ : Type} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] (u : Λ) (hu : ‖u‖ = 1)
    (Λn lam ε : ℝ) (L : ℕ) (hc₂ : 0 ≤ c₂) (hC₁ : 0 ≤ C₁) (hDl : 1 ≤ Dl) (hε : 0 ≤ ε)
    (he : Md.Lists ζ e) (htb : Md.TimeBound ζ e) (hqk : 0 < O.Qd)
    (hvan : ∀ j w, ∀ v ∈ (O.Dsub j w)ᗮ, O.Hd j w v = 0 ∧ O.φ j w v = 0) :
    ∃ Fl : Rel24.FlatFcRB (En d) (En d) Λ Λn lam ε Dl C₁ c₂
      Ck L mm ρ (fun _ j => H j) labp hlab κp pc cube (fun j l => O.OK h j (lwP gl l))
      (fun j l => O.GOK h j (lwP gl l)) j₀ Φ Bad, Fl.εret + (Fl.sG + Fl.sR) ≤ εF := by
  refine ⟨{ Rt := F.Rt₀
            hRt := F.hRt₀
            sG := F.sG
            sR := F.sR
            εret := F.m₀
            N₀ := F.N₀
            hGd := fun N j hN₀ hj l hfl => ?_
            hRd := fun N j hN₀ hj l hg hok => ?_
            hret := F.hlateA }, F.hshare⟩
  · obtain ⟨hR, hG⟩ := F.hGd0 N j hN₀ hj l hfl
    obtain ⟨CL⟩ := he l {t | (l, t) ∈ F.Rt₀ N j}
      (measurable_prodMk_left (F.hRt₀ N j)) fun t ht => hR t ht
    obtain ⟨Gd⟩ := hG CL
    exact ⟨Gd.toGraphData (O.hquot j (lwP gl l)) hqk hfl
      (RelQ.proj_of_vanish (hvan j (lwP gl l))) u hu hc₂ hC₁ hDl hε⟩
  · have hr' : ¬ O.ROK h (lwP gl l) := fun h' => hok ⟨hg, h'⟩
    obtain ⟨hR, ⟨Gr⟩⟩ := F.hRd N j hN₀ hj l hg hr'
    exact ⟨(Gr.toP fun t ht => htb l t (hR t ht).1 (hR t ht).2).toRowData hr'⟩

end RankOne

end CocyclePinS
end RationalBilliards
