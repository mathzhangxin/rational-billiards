/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec08_Matching.PatchTestsMixedRelative
import RationalBilliards.Sec08_Matching.ExpansionOnPatch
import RationalBilliards.Sec10_Mixed.ForecastOrderOfChoices
import RationalBilliards.Sec08_Matching.ForecastFailureMass
import RationalBilliards.Sec11_Relative.GraphLink
import RationalBilliards.Sec10_Mixed.RowsOfForecast

/-!
# Lemma 10.2 on the experiment of one patch

"Charge the terminal compact set and all exceptional transport events to the original marginals":
the corrected partner with the retention of the source (`srcPart`), Lemma 10.2 for the retained
rows of a patch, and the choice of the constants ("fix the compact bounds, take `u` large",
`exists_choice_nat`). Paper: tex 4291–4293, 3276–3290, 4402–4404, 4333–4404.
-/

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric Topology
open scoped ENNReal NNReal MatrixGroups

namespace RationalBilliards
namespace Sat8Mix

section Source

open DiscreteLoss PatchCharts ExperimentCore

variable {X Pt Y 𝒱 : Type} [MeasurableSpace X] [MeasurableSpace Pt] [MeasurableSpace Y]
  [MeasurableSpace 𝒱]

/-- the retention `Bad` on the enlarged set of earlier points: the extra point is bad -/
def badS (Bad : Set Y) : Set (Y ⊕ Unit) := (Sum.inl '' Badᶜ)ᶜ

lemma measurableSet_badS {Bad : Set Y} (hBad : MeasurableSet Bad) : MeasurableSet (badS Bad) :=
  (hBad.compl.inl_image).compl

omit [MeasurableSpace Y] in
@[simp] lemma inl_mem_badS {Bad : Set Y} {y : Y} : (Sum.inl y : Y ⊕ Unit) ∈ badS Bad ↔ y ∈ Bad := by
  simp [badS]

omit [MeasurableSpace Y] in
@[simp] lemma inr_mem_badS {Bad : Set Y} {u : Unit} : (Sum.inr u : Y ⊕ Unit) ∈ badS Bad := by
  simp [badS]

open Classical in
/-- **The corrected partner with the retention of the source built in**: the extra point if the
earlier point of the source is in `Bad` or outside the retained set `Rs` of the charts, the
corrected partner `Φ` elsewhere.  The extra point is not an earlier point, so its mass is not
multiplied by the constant of Lemma 8.5: the loss of `Rs`, fixed before the patches, is paid once,
at the source (tex 4055–4070, 3682–3687: "arbitrarily small subsequent errors may be summed over
this family"; only the errors chosen after the patches are). -/
noncomputable def srcPart (τ : ℕ → X → Y) (Φ : ℕ → ℕ → X × Pt → Y) (Bad Rs : Set Y) (N j : ℕ)
    (x : X × Pt) : Y ⊕ Unit :=
  if τ j x.1 ∈ Badᶜ ∩ Rs then Sum.inl (Φ N j x) else Sum.inr ()

omit [MeasurableSpace X] [MeasurableSpace Pt] [MeasurableSpace Y] in
lemma srcPart_mem {τ : ℕ → X → Y} {Φ : ℕ → ℕ → X × Pt → Y} {Bad Rs : Set Y} {N j : ℕ}
    {x : X × Pt} : srcPart τ Φ Bad Rs N j x ∉ badS Bad ↔
      (τ j x.1 ∉ Bad ∧ τ j x.1 ∈ Rs) ∧ Φ N j x ∉ Bad := by
  unfold srcPart
  split_ifs with h
  · simp only [inl_mem_badS]
    exact ⟨fun h' => ⟨h, h'⟩, fun h' => h'.2⟩
  · simp only [inr_mem_badS, not_true_eq_false, false_iff]
    exact fun h' => h h'.1

lemma measurable_srcPart {τ : ℕ → X → Y} (hτ : ∀ j, Measurable (τ j))
    {Φ : ℕ → ℕ → X × Pt → Y} (hΦ : ∀ N j, Measurable (Φ N j)) {Bad Rs : Set Y}
    (hBad : MeasurableSet Bad) (hRs : MeasurableSet Rs) (N j : ℕ) :
    Measurable (srcPart τ Φ Bad Rs N j) := by
  classical
  exact Measurable.ite (((hτ j).comp measurable_fst) (hBad.compl.inter hRs))
    (measurable_inl.comp (hΦ N j)) measurable_const

/-- Lemma 8.5 for `srcPart`, for a density that vanishes at the sources that are not retained -/
theorem map_srcPart_le {ρ : Measure X} {u : X → ℝ} {v : X → 𝒱} {hv : Measurable v}
    {κ : Kernel 𝒱 Pt} {τ : ℕ → X → Y} (hτ : ∀ j, Measurable (τ j)) {Φ : ℕ → ℕ → X × Pt → Y}
    (hΦ : ∀ N j, Measurable (Φ N j)) {Bad Rs : Set Y} (hBad : MeasurableSet Bad)
    (hRs : MeasurableSet Rs) {N j : ℕ} (hu : ∀ ω, τ j ω ∉ Badᶜ ∩ Rs → u ω = 0) {C : ℝ≥0∞}
    (h : (experiment ρ u v hv κ).map (Φ N j) ≤ C • ρ.map (τ j)) :
    (experiment ρ u v hv κ).map (srcPart τ Φ Bad Rs N j) ≤
      C • ρ.map (fun ω => (Sum.inl (τ j ω) : Y ⊕ Unit)) := by
  have e1 : (experiment ρ u v hv κ).map (srcPart τ Φ Bad Rs N j) =
      ((experiment ρ u v hv κ).map (Φ N j)).map Sum.inl := by
    rw [Measure.map_map measurable_inl (hΦ N j)]
    refine Measure.map_congr ?_
    filter_upwards [DiscreteBuilder22.ae_fst_mem_experiment ρ (S := τ j ⁻¹' (Badᶜ ∩ Rs))
      ((hτ j) (hBad.compl.inter hRs)) hu v hv κ] with x hx
    unfold srcPart
    exact ite_eq_left hx
  have e2 : ρ.map (fun ω => (Sum.inl (τ j ω) : Y ⊕ Unit)) = (ρ.map (τ j)).map Sum.inl :=
    (Measure.map_map measurable_inl (hτ j)).symm
  have e3 : C • (ρ.map (τ j)).map (Sum.inl : Y → Y ⊕ Unit) =
      (C • ρ.map (τ j)).map Sum.inl := by
    ext s hs
    simp [Measure.map_apply measurable_inl hs]
  rw [e1, e2, e3]
  exact Measure.map_mono h measurable_inl

/-- the mass of the bad points is not changed by the extra point -/
lemma map_inl_badS {ρ : Measure X} {τ : X → Y} (hτ : Measurable τ) {Bad : Set Y}
    (hBad : MeasurableSet Bad) :
    ρ.map (fun ω => (Sum.inl (τ ω) : Y ⊕ Unit)) (badS Bad) = ρ.map τ Bad := by
  have h1 : Measurable fun ω => (Sum.inl (τ ω) : Y ⊕ Unit) := measurable_inl.comp hτ
  rw [Measure.map_apply h1 (measurableSet_badS hBad), Measure.map_apply hτ hBad]
  congr 1
  ext ω
  simp

end Source

section Visit

open StageMixRelV9 DiscreteLoss PatchCharts StratumMixed ExperimentCore

variable {X 𝓛 Pt Y : Type} [MeasurableSpace X] [MeasurableSpace 𝓛] [MeasurableSpace Pt]
  [MeasurableSpace Y]

/-- **The bounds of Lemma 10.2 on the flat experiment of one patch** (a derived bundle, produced by
`MixFcChoiceR.toFlatFcV`). -/
structure FlatFcV (ρ : Measure X) (H : ℕ → ℕ → Set X) (labp : ℕ → ℕ → X → 𝓛)
    (hlab : ∀ N j, Measurable (labp N j)) (κ : ℕ → ℕ → Kernel 𝓛 Pt) (q : ℕ)
    (cube : ℕ → X → Fin (q + 1) → ℝ) (OK GOK : ℕ → 𝓛 × Pt → Prop) (j₀ : ℕ)
    (Φ : ℕ → ℕ → X × Pt → Y) (Bad : Set Y) where
  Rt : ℕ → ℕ → Set ((𝓛 × Pt) × (Fin (q + 1) → ℝ))
  hRt : ∀ N j, MeasurableSet (Rt N j)
  sG : ℝ≥0∞
  sR : ℝ≥0∞
  εret : ℝ≥0∞
  N₀ : ℕ
  hG : ∀ N j, N₀ ≤ N → j₀ ≤ j → ∀ l, ¬ GOK j l → volume {t | (l, t) ∈ Rt N j} ≤ sG
  hR : ∀ N j, N₀ ≤ N → j₀ ≤ j → ∀ l, GOK j l → ¬ OK j l → volume {t | (l, t) ∈ Rt N j} ≤ sR
  hret : ∀ᶠ N : ℕ in atTop, ∑ j ∈ (Finset.Icc 1 N).filter (fun j => j₀ ≤ j),
    ((ρ.restrict (H N j)) ⊗ₘ (κ N j).comap (labp N j) (hlab N j))
      ({x | ((labp N j x.1, x.2), cube j x.1) ∉ Rt N j} ∩ (Φ N j ⁻¹' Bad)ᶜ) ≤ N * εret

/-- **The flat experiment of one patch from the volume bounds** -/
noncomputable def flatVisitOfV (ρ : Measure X) (H : ℕ → ℕ → Set X)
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
    (F : FlatFcV ρ H labp hlab κ q cube OK GOK j₀ Φ Bad) (εcpt : ℝ≥0∞)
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
  hG := fun N j hN hj l hl => F.hG N j (hN₀.trans hN) hj l hl
  hR := fun N j hN hj l hl => F.hR N j (hN₀.trans hN) hj l hl.1 hl.2
  εcpt := εcpt
  hcpt := hcpt
  εret := F.εret
  hret := F.hret

end Visit

section Family

open StageChartsV2 StageForecastV3 StageMixRelV9 ForecastWire DiscreteLoss
open MixedForecast MixedCase StratumMixed StageMixedV6 MixRel22 RelLists76 Sat9Mix Sat14Mix

variable {Z : Type} [MeasurableSpace Z] {ρ : Measure Z} [IsFiniteMeasure ρ] {W : ℕ → Z → ℝ}
  {Bst : ℝ} {D : ChartsR ρ W Bst} {k : ℕ} {𝒜p : Type} [MeasurableSpace 𝒜p] {Y : Type}
  [MeasurableSpace Y]

/-- **The data of Lemma 10.2 on the experiment of one patch, at one choice of parameters, one
resolution `ζ` and one error level `ee` of the list model `Md`.**  Parameters: the test objects `O`,
the objects `Ge` of a pair of labels and `Ro` of a source label, the parameters
`T` of the tests; the hits `H`, the labels `labp`, the kernel `κ`,
the section cube `cube` and its chart `X₀, Wr` (origin and directions of the section of a label; tex
4279, 3470–3471), `gl`; the earlier point `τ j` of the source and the corrected partner `Φ`; the
retention `Bad`; the model of Lemma 7.6.  Fields:
* `Exc, hExcm, hExc` (Convention 8.1 and tex 4291–4293): the exceptional earlier points, a set of
  timed points of one end; its averaged mass is at most `m` ("Charge the terminal compact set and
  all exceptional transport events to the original marginals"; "The errors can be made smaller than
  any prescribed fixed threshold outside arbitrarily small mass", tex 4343–4345).  At early visits
  it may be everything;
* `Rt, hRt` (D): the rows of the comparison; `hcov`: almost every row whose two ends are outside
  `Bad` and `Exc` and whose source is in the retained set `Rs` of the charts is one of them;
* `hGp` (D, by the definition of the levels): at a failing pair the rows of `Rt` have a retained
  label and a parameter possible at the level `ee`;
* `hGd`: the data `GraphRows0` at a pair with a row in `Rt` where a graph test fails, for every
  cover list of these rows (tex 4356–4404).  each row has a source, a hit with this label and this
  coordinate, and its transport, its normal and its length data are read there (`RS`).  the partner
  point of a row is a point whose earlier point is the corrected partner `Φ` of its source
  (`Sat9Mix.ContRow`);
* `hRd` (G + D): the data `RowRows0` where the row test fails (tex 4347–4354). the setting of a
  pair and of the row test is not asked: it is proved from the good sources `Gd` and the source of
  the row (`Sat14Mix.pairFacts_src`, `rowFacts_src`). `Cel l` says that the partner is in the cell
  of the source label (tex 4171–4181, "Resample from the unweighted outer labels in these cells",
  4184–4188), a premise of `hcov, hGd, hRd`: almost every row has it. `hsrc` (D) says that the
  sources of the rows are retained, as in tex 4343. `Eg j` (handed over, of vanishing mass) is the
  exceptional set of the growth events at the visit `j` (`Sat15Mix.GrowGood`): off it the growth
  bounds of the row hold with the constants `Gn`, a theorem (`Sat14Mix.GrowRow`,
  `Sat15Mix.growRow`); `IsJ0` is the flag plane of a row. -/
structure MixFcAtR {d₀ : ℕ} (O : MixTestObj D d₀)
    (Ge : ℕ → (ℤ × D.𝒜) × D.𝒜 → PairGeo O.n O.r) (Ro : D.𝒜 → RowSet d₀) (T : MixPar) (pc j₀ : ℕ)
    (RS : RowSpec Z O.n O.r pc)
    (IsJ0 : ℕ → Z → (k : ℕ) → Matrix (Fin O.n) (Fin k) ℝ → ℝ → Prop) (Gn : GrowNum)
    (Ln0 : ℕ → LnT Z O.n O.r pc)
    (H Gd : ℕ → Set Z) (labp : ℕ → ℕ → Z → ℤ × 𝒜p) (hlab : ∀ N j, Measurable (labp N j))
    (κ : ℕ → ℕ → Kernel (ℤ × 𝒜p) D.𝒜) (cube : ℕ → Z → Fin (pc + 1) → ℝ) (gl : 𝒜p → D.𝒜)
    (X₀ : ℕ → 𝒜p → En O.n) (Wr : ℕ → 𝒜p → Fin (pc + 1) → En O.n)
    (Y₀ : ℕ → 𝒜p → En d₀) (Vr : ℕ → 𝒜p → Fin (pc + 1) → En d₀)
    (τ : ℕ → Z → Y) (Φ : ℕ → ℕ → Z × D.𝒜 → Y) (Bad Rs : Set Y)
    (Cel : (ℤ × 𝒜p) × D.𝒜 → Prop) (Cs : ℝ) (Eg : ℕ → Set Y)
    (Md : RelDisp76 ((ℤ × 𝒜p) × D.𝒜) pc k) (ζ : ℝ) (ee : Md.E) (sG sR m : ℝ≥0∞) where
  N₀ : ℕ
  Exc : ℕ → ℕ → Set Y
  hExcm : ∀ N j, MeasurableSet (Exc N j)
  hExc : ∀ᶠ N : ℕ in atTop, ∑ j ∈ (Finset.Icc 1 N).filter (fun j => j₀ ≤ j),
    ρ.map (τ j) (Exc N j) ≤ N * m
  Rt : ℕ → ℕ → Set (((ℤ × 𝒜p) × D.𝒜) × (Fin (pc + 1) → ℝ))
  hRt : ∀ N j, MeasurableSet (Rt N j)
  hcov : ∀ N j, N₀ ≤ N → j₀ ≤ j →
    ∀ᵐ x ∂((ρ.restrict (H j)) ⊗ₘ (κ N j).comap (labp N j) (hlab N j)),
      τ j x.1 ∉ Bad → τ j x.1 ∈ Rs → Φ N j x ∉ Bad → Cel (labp N j x.1, x.2) →
        τ j x.1 ∉ Eg j → τ j x.1 ∉ Exc N j → Φ N j x ∉ Exc N j →
        ((labp N j x.1, x.2), cube j x.1) ∈ Rt N j
  hGp : ∀ N j, N₀ ≤ N → j₀ ≤ j → ∀ l t, (l, t) ∈ Rt N j → ¬ O.OK T j (lwP gl l) →
    Md.lbl l ∈ Md.C ∧ Md.par l t ∈ Md.W ee (Md.lbl l)
  src : ℕ → ℕ → (ℤ × 𝒜p) × D.𝒜 → (Fin (pc + 1) → ℝ) → Z
  hsrc : ∀ N j, N₀ ≤ N → j₀ ≤ j → ∀ l t, (l, t) ∈ Rt N j →
    src N j l t ∈ H j ∧ src N j l t ∈ Gd j ∧ labp N j (src N j l t) = l.1 ∧
      cube j (src N j l t) = t ∧ τ j (src N j l t) ∉ Bad ∧ τ j (src N j l t) ∈ Rs ∧
      τ j (src N j l t) ∉ Eg j
  hGd : ∀ N j, N₀ ≤ N → j₀ ≤ j → ∀ l, Cel l → (∃ t, (l, t) ∈ Rt N j) → ¬ O.GOK T j (lwP gl l) →
    ∀ CL : CoverList {t | (l, t) ∈ Rt N j} (Md.dsp l) Md.M₀ ζ,
      Nonempty (GraphRows0 pc {t | (l, t) ∈ Rt N j} sG RS IsJ0 Gn (Ln0 j) j (src N j l)
        (fun ω ω' => τ j ω' = Φ N j (ω, l.2)) (Ge j (lwP gl l))
        (O.Δ₀ j (lwP gl l)) (O.φ j (lwP gl l)) (O.x j (lwP gl l)) (O.g j (lwP gl l))
        (X₀ j l.1.2) (Wr j l.1.2) (dj j) (O.α j (lwP gl l).1.2)
        T.c T.cr T.τ T.Cu T.Cw CL)
  hRd : ∀ N j, N₀ ≤ N → j₀ ≤ j → ∀ l, Cel l → (∃ t, (l, t) ∈ Rt N j) → O.GOK T j (lwP gl l) →
    ¬ O.ROK T (lwP gl l) →
    Nonempty (RowRows0 pc {t | (l, t) ∈ Rt N j} sR (Ro (lwP gl l).1.2).Dp (O.yr (lwP gl l).1.2)
      (O.yr (lwP gl l).2) T.τr (Y₀ j l.1.2) (Vr j l.1.2) (fun t => (Md.dsp l t).1) ζ
      (Ro (lwP gl l).1.2).Ω (Ro (lwP gl l).1.2).z₀
      ((Ro (lwP gl l).1.2).mx (O.yr (lwP gl l).1.2) (Y₀ j l.1.2))
      (rowEta ‖O.φ j (lwP gl l)‖ ‖O.g j (lwP gl l)‖ (dj j) (O.α j (lwP gl l).1.2) T Cs)
      (WithLp.toLp 2 (O.yr (lwP gl l).2) ∈ (Ro (lwP gl l).2).Dp))

/-- **The data of Lemma 10.2 on the experiment of one patch for every choice of parameters** ("The
order is to fix the compact bounds, take `u` large, and then make the comparison errors and `|α|`
small", tex 4402–4404): the constants `K_g, K_l, K_r, K_e, c_l, u₀` are chosen first; for every
test length `u`, precision `e` and loss `m` there is a resolution `ζ` such that the data hold at
arbitrarily small error levels of the model (tex 2325–2327, 4343–4345).  the exceptional points
have averaged mass `m + K_e e^{-c_l u}`: at a fixed `u` the rows with a bad length test have mass
`O(e^{-cu})`, not arbitrarily small ("For `j ≥ R` their additional joint mass loss is
`O(e^{-cu})`", tex 3504–3505, used in tex 4394–4404); `u` is an integer, as in the length test; the
record `RS u` of what is read from the sources depends on `u`. -/
structure MixFcChoiceR {d₀ : ℕ} (O : MixTestObj D d₀)
    (Ge : ℕ → (ℤ × D.𝒜) × D.𝒜 → PairGeo O.n O.r) (Ro : D.𝒜 → RowSet d₀) (T : MixPar) (pc j₀ : ℕ)
    (RS : ℕ → RowSpec Z O.n O.r pc)
    (IsJ0 : ℕ → Z → (k : ℕ) → Matrix (Fin O.n) (Fin k) ℝ → ℝ → Prop) (Gn : GrowNum)
    (Ln0 : ℕ → ℕ → LnT Z O.n O.r pc)
    (H Gd : ℕ → Set Z) (labp : ℕ → ℕ → Z → ℤ × 𝒜p) (hlab : ∀ N j, Measurable (labp N j))
    (κ : ℕ → ℕ → Kernel (ℤ × 𝒜p) D.𝒜) (cube : ℕ → Z → Fin (pc + 1) → ℝ) (gl : 𝒜p → D.𝒜)
    (X₀ : ℕ → 𝒜p → En O.n) (Wr : ℕ → 𝒜p → Fin (pc + 1) → En O.n)
    (Y₀ : ℕ → 𝒜p → En d₀) (Vr : ℕ → 𝒜p → Fin (pc + 1) → En d₀)
    (τ : ℕ → Z → Y) (Φ : ℕ → ℕ → Z × D.𝒜 → Y) (Bad Rs : Set Y)
    (Cel : (ℤ × 𝒜p) × D.𝒜 → Prop) (Cs : ℝ) (Eg : ℕ → ℕ → Set Y)
    (Md : RelDisp76 ((ℤ × 𝒜p) × D.𝒜) pc k) where
  Kg : ℝ
  Kl : ℝ
  Kr : ℝ
  Ke : ℝ
  cl : ℝ
  u₀ : ℝ
  /-- (C) a number -/
  hKg : 0 ≤ Kg
  /-- (C) a number -/
  hKl : 0 ≤ Kl
  /-- (C) a number -/
  hKr : 0 ≤ Kr
  /-- (C) a number -/
  hKe : 0 ≤ Ke
  /-- (C) a number -/
  hcl : 0 < cl
  hdat : ∀ (u : ℕ) (e m : ℝ), u₀ ≤ u → 0 < u → 0 < e → 0 < m → ∃ ζ : ℝ, 0 < ζ ∧
    ∃ᶠ ee in Md.l, Nonempty (MixFcAtR O Ge Ro T pc j₀
      (RS u) IsJ0 Gn (Ln0 u) H Gd labp hlab κ cube gl X₀ Wr Y₀ Vr τ Φ
      Bad Rs Cel Cs (Eg u) Md ζ ee ((Md.M₀ : ℝ≥0∞) * ENNReal.ofReal (Kg * e + Kl * Real.exp (-(cl *
          u))))
      (ENNReal.ofReal (Kr * e)) (ENNReal.ofReal (m + Ke * Real.exp (-(cl * u)))))

/-- **The numerical choice** ("fix the compact bounds, take `u` large, and then make the comparison
errors … small", tex 4402–4404), with `u` an integer and the loss `K_e e^{-c_l u}` multiplied by the
constant `A₁` of Lemma 8.5 (`u` is chosen after `A₁`) -/
theorem exists_choice_nat (M Kg Kl Kr Ke cl u₀ r A₁ : ℝ) (hM : 0 ≤ M) (hKg : 0 ≤ Kg)
    (hKl : 0 ≤ Kl) (hKr : 0 ≤ Kr) (hKe : 0 ≤ Ke) (hcl : 0 < cl) (hr : 0 < r) (hA : 0 < A₁) :
    ∃ (u : ℕ) (e m : ℝ), u₀ ≤ u ∧ 0 < u ∧ 0 < e ∧ 0 < m ∧
      A₁ * (m + Ke * Real.exp (-(cl * u))) +
        (M * (Kg * e + Kl * Real.exp (-(cl * u))) + Kr * e) ≤ r := by
  obtain ⟨v, e, m, h1, h2, he, hm, hs⟩ := exists_choice 1 (M * Kg) (M * Kl + A₁ * Ke) Kr cl u₀ r
    zero_le_one (by positivity) (by positivity) hKr hcl hr
  have hvu : v ≤ (⌈v⌉₊ : ℝ) := Nat.le_ceil v
  refine ⟨⌈v⌉₊, e, m / A₁, h1.trans hvu, Nat.ceil_pos.2 h2, he, by positivity, ?_⟩
  have hE : Real.exp (-(cl * (⌈v⌉₊ : ℝ))) ≤ Real.exp (-(cl * v)) :=
    Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left hvu hcl.le))
  have h3 := mul_le_mul_of_nonneg_left hE (by positivity : 0 ≤ M * Kl + A₁ * Ke)
  have h4 : A₁ * (m / A₁) = m := mul_div_cancel₀ _ hA.ne'
  rw [mul_add, h4]
  nlinarith

/-- **Lemma 10.2 for one patch** (tex 4333–4404): for every share `ε_F > 0` the bounds of the graph
tests and of the row test on the retained rows, and the averaged cost of the other rows, sum to at
most `ε_F`.  Hypotheses: the data `MixFcChoiceR`; `hfac` (the relations `GeoFacts` between the
objects of a pair; proved for the stage objects, `Sat9Mix.mixGeo_facts`); `hRS` (the consequences of
the record `RS`; proved for the stage, `Sat10Mix.mixSpec_sound`); `hRo` (the form is
alternating; proved for the stage); `hdom` (Lemma 8.5 for the patch, for densities carried by the
hits with retained source; derived in the builder from `PatchBranch`), `Cdom ≠ ⊤`.  Conclusion with
the partner `srcPart` (both ends retained, tex 3353, 3359–3361; the retained set `Rs` of the charts
is asked at the source only). -/
theorem MixFcChoiceR.toFlatFcV {d₀ : ℕ} {O : MixTestObj D d₀}
    {Ge : ℕ → (ℤ × D.𝒜) × D.𝒜 → PairGeo O.n O.r} {Ro : D.𝒜 → RowSet d₀} {T : MixPar} {pc j₀ : ℕ}
    {RS : ℕ → RowSpec Z O.n O.r pc}
    {IsJ0 : ℕ → Z → (k : ℕ) → Matrix (Fin O.n) (Fin k) ℝ → ℝ → Prop} {Gn : GrowNum}
    {Ln0 : ℕ → ℕ → LnT Z O.n O.r pc} {H Gd : ℕ → Set Z} {labp : ℕ → ℕ → Z → ℤ × 𝒜p}
      {hlab : ∀ N j, Measurable (labp N j)}
    {κ : ℕ → ℕ → Kernel (ℤ × 𝒜p) D.𝒜} [hκ : ∀ N j, IsMarkovKernel (κ N j)]
    {cube : ℕ → Z → Fin (pc + 1) → ℝ} {gl : 𝒜p → D.𝒜}
    {X₀ : ℕ → 𝒜p → En O.n} {Wr : ℕ → 𝒜p → Fin (pc + 1) → En O.n}
    {Y₀ : ℕ → 𝒜p → En d₀} {Vr : ℕ → 𝒜p → Fin (pc + 1) → En d₀}
    {τ : ℕ → Z → Y} {Φ : ℕ → ℕ → Z × D.𝒜 → Y} {Bad Rs : Set Y}
    {Cel : (ℤ × 𝒜p) × D.𝒜 → Prop} {Cs : ℝ} {Eg : ℕ → ℕ → Set Y} {Kn cn : ℝ}
    {Md : RelDisp76 ((ℤ × 𝒜p) × D.𝒜) pc k} {εF Cdom : ℝ≥0∞}
    (C : MixFcChoiceR O Ge Ro T pc j₀ RS IsJ0 Gn Ln0 H Gd labp hlab κ cube gl X₀ Wr Y₀ Vr τ Φ Bad Rs
      Cel Cs Eg Md) (hεF : 0 < εF)
    (hfac : ∀ j w, GeoFacts (Ge j w) (O.L₀ j w) (O.Δ₀ j w) (O.φ j w) (O.x j w) (O.g j w) (dj j)
      (O.α j w.1.2))
    (hRS : ∀ u j w, (RS u).Sound j (Ge j w))
    (hPF : ∀ N j (l : (ℤ × 𝒜p) × D.𝒜) ω, ω ∈ H j → ω ∈ Gd j → labp N j ω = l.1 →
      PairFacts (Ge j (lwP gl l)) (O.φ j (lwP gl l)) (O.x j (lwP gl l)) (X₀ j l.1.2) (Wr j l.1.2)
        (O.α j (lwP gl l).1.2) ∧
      ∀ u, RowSrc (RS u) j ω (Ge j (lwP gl l)) (cubeRow (X₀ j l.1.2) (Wr j l.1.2) (cube j ω))
        (O.α j (lwP gl l).1.2))
    (hτr : T.top = true → 0 < T.τr) (hGr : ∀ j w, O.φ j w
      (O.x j w) = 1 → O.α j w.1.2 ≠ 0 → O.GOK T j w →
      BrBd (Ge j w) Cs → WithLp.toLp 2 (O.yr w.2) ∈ (Ro w.2).Dp →
        ∃ u ∈ (Ro w.1.2).Dp, ‖(WithLp.toLp 2 (O.yr w.2) : En d₀) - u‖ ≤
          rowEta ‖O.φ j w‖ ‖O.g j w‖ (dj j) (O.α j w.1.2) T Cs * ‖u‖)
    (hRF : T.top = true → ∀ N j (l : (ℤ × 𝒜p) × D.𝒜) ω, ω ∈ H j → ω ∈ Gd j →
      labp N j ω = l.1 →
      RowFacts (Ro (lwP gl l).1.2).Ω (Ro (lwP gl l).1.2).Dp (Ro (lwP gl l).1.2).S
        (O.yr (lwP gl l).1.2) (Ro (lwP gl l).1.2).z₀
        ((Ro (lwP gl l).1.2).mx (O.yr (lwP gl l).1.2) (Y₀ j l.1.2)) (O.SZ (lwP gl l).1.2)
        (Y₀ j l.1.2) (Vr j l.1.2))
    (hCel : MeasurableSet {l | Cel l})
    (hCae : ∀ N j, ∀ ω ∈ H j, ∀ᵐ a ∂(κ N j (labp N j ω)), Cel (labp N j ω, a))
    (hBr : ∀ N j, j₀ ≤ j → ∀ (l : (ℤ × 𝒜p) × D.𝒜) ω, ω ∈ H j → ω ∈ Gd j → labp N j ω = l.1 →
      τ j ω ∉ Bad → τ j ω ∈ Rs → Cel l → BrBd (Ge j (lwP gl l)) Cs)
    (hEgm : ∀ u j, MeasurableSet (Eg u j)) (hKn : 0 ≤ Kn) (hcn : 0 < cn)
    (hEg : ∀ u : ℕ, ∀ δ : ℝ, 0 < δ → ∀ᶠ N : ℕ in atTop,
      ∑ j ∈ (Finset.Icc 1 N).filter (fun j => j₀ ≤ j),
        ρ.map (τ j) (Eg u j) ≤ N * ENNReal.ofReal (δ + Kn * Real.exp (-(cn * u))))
    (hGw : ∀ u j, j₀ ≤ j → ∀ ω, ω ∈ H j → ω ∈ Gd j → τ j ω ∉ Bad → τ j ω ∈ Rs → τ j ω ∉ Eg u j →
      GrowRow (RS u) IsJ0 Gn j ω (dj j))
    (hLn : ∀ u j, j₀ ≤ j → ∀ (A₀ : Set (Fin (pc + 1) → ℝ)) (src : (Fin (pc + 1) → ℝ) → Z),
      (∀ t ∈ A₀, src t ∈ H j ∧ τ j (src t) ∉ Eg u j) → ∀ G Eh x₀ w a κ₀ δ ζ',
        Ln0 u j G Eh x₀ w A₀ src a κ₀ δ ζ' → (RS u).Ln j G Eh x₀ w A₀ src a κ₀ δ ζ')
    (hH : ∀ j, MeasurableSet (H j))
    (hτ : ∀ j, Measurable (τ j)) (hΦ : ∀ N j, Measurable (Φ N j)) (hBad : MeasurableSet Bad)
    (hRs : MeasurableSet Rs) (hCd : Cdom ≠ ⊤)
    (hdom : ∀ N j, j₀ ≤ j → ∀ u : Z → ℝ, Measurable u → (∀ ω, u ω ∈ Icc (0 : ℝ) 1) →
      (∀ ω, u ω ≤ (H j ∩ τ j ⁻¹' (Badᶜ ∩ Rs)).indicator 1 ω) →
      (experiment ρ u (labp N j) (hlab N j) (κ N j)).map (Φ N j) ≤ Cdom • ρ.map (τ j)) :
    ∃ F : FlatFcV ρ (fun _ j => H j) labp hlab κ pc cube
      (fun j l => O.OK T j (lwP gl l)) (fun j l => O.GOK T j (lwP gl l)) j₀
      (srcPart τ Φ Bad Rs) (badS Bad),
      F.εret + (F.sG + F.sR) ≤ εF := by
  classical
  obtain ⟨r, -, hr, hrε⟩ := ENNReal.lt_iff_exists_real_btwn.1 hεF
  have hrp : 0 < r := ENNReal.ofReal_pos.1 hr
  -- the constant of Lemma 8.5 is known before the test length `u`
  set c := Cdom.toReal with hc
  have hc0 : 0 ≤ c := ENNReal.toReal_nonneg
  obtain ⟨u, e, m, hu₀, hu, he, hm, hsum'⟩ := exists_choice_nat (Md.M₀ : ℝ) C.Kg C.Kl C.Kr
    (C.Ke + Kn) (min C.cl cn) C.u₀ (r / 2) (1 + c) (Nat.cast_nonneg _) C.hKg C.hKl C.hKr
    (add_nonneg C.hKe hKn) (lt_min C.hcl hcn) (by positivity) (by positivity)
  -- the share of the length test of the source
  set k₀ := Kn * Real.exp (-(cn * u)) with hk₀
  have hk0 : 0 ≤ k₀ := mul_nonneg hKn (Real.exp_pos _).le
  have hsum : (1 + c) * (m + C.Ke * Real.exp (-(C.cl * u)) + k₀) +
      ((Md.M₀ : ℝ) * (C.Kg * e + C.Kl * Real.exp (-(C.cl * u))) + C.Kr * e) ≤ r / 2 := by
    have hu' : (0 : ℝ) ≤ u := Nat.cast_nonneg u
    have e1 : Real.exp (-(C.cl * u)) ≤ Real.exp (-(min C.cl cn * u)) := Real.exp_le_exp.2
      (neg_le_neg (mul_le_mul_of_nonneg_right (min_le_left _ _) hu'))
    have e2 : Real.exp (-(cn * u)) ≤ Real.exp (-(min C.cl cn * u)) := Real.exp_le_exp.2
      (neg_le_neg (mul_le_mul_of_nonneg_right (min_le_right _ _) hu'))
    refine le_trans (add_le_add (mul_le_mul_of_nonneg_left ?_ (by positivity))
      (add_le_add (mul_le_mul_of_nonneg_left (add_le_add le_rfl
        (mul_le_mul_of_nonneg_left e1 C.hKl)) (Nat.cast_nonneg _)) le_rfl)) hsum'
    rw [add_assoc, hk₀, add_mul]
    exact add_le_add le_rfl (add_le_add (mul_le_mul_of_nonneg_left e1 C.hKe)
      (mul_le_mul_of_nonneg_left e2 hKn))
  set m' := m + C.Ke * Real.exp (-(C.cl * u)) with hm'
  have hm'0 : 0 ≤ m' := add_nonneg hm.le (mul_nonneg C.hKe (Real.exp_pos _).le)
  -- the share of the growth events
  set δ₀ := r / (2 * (1 + c)) with hδ₀
  have hδ0 : 0 < δ₀ := by positivity
  have hδ1 : (1 + c) * δ₀ = r / 2 := by rw [hδ₀]; field_simp
  obtain ⟨ζ, hζ, hfr⟩ := C.hdat u e m hu₀ hu he hm
  obtain ⟨ee, ⟨F⟩, hlist, htime⟩ := Md.exists_level_time hζ hfr
  have hE := (Real.exp_pos (-(C.cl * u))).le
  have hrows : ∀ N j l, MeasurableSet {t | (l, t) ∈ F.Rt N j} := fun N j l =>
    measurable_prodMk_left (F.hRt N j)
  -- the exceptional points, with those of the growth events
  let Ex : ℕ → ℕ → Set Y := fun N j => F.Exc N j ∪ Eg u j
  have hExm : ∀ N j, MeasurableSet (Ex N j) := fun N j => (F.hExcm N j).union (hEgm u j)
  have hEx : ∀ᶠ N : ℕ in atTop, ∑ j ∈ (Finset.Icc 1 N).filter (fun j => j₀ ≤ j),
      ρ.map (τ j) (Ex N j) ≤ N * ENNReal.ofReal (m' + (δ₀ + k₀)) := by
    filter_upwards [F.hExc, hEg u δ₀ hδ0] with N h1 h2
    calc _ ≤ ∑ j ∈ (Finset.Icc 1 N).filter (fun j => j₀ ≤ j),
          (ρ.map (τ j) (F.Exc N j) + ρ.map (τ j) (Eg u j)) :=
          Finset.sum_le_sum fun j _ => measure_union_le _ _
      _ ≤ N * ENNReal.ofReal m' + N * ENNReal.ofReal (δ₀ + k₀) := by
          rw [Finset.sum_add_distrib]; exact add_le_add h1 h2
      _ = _ := by rw [← mul_add, ← ENNReal.ofReal_add hm'0 (add_nonneg hδ0.le hk0)]
  -- the rows whose partner is in the cell of the source
  have hRm : ∀ N j, MeasurableSet (F.Rt N j ∩ {x | Cel x.1}) := fun N j =>
    (F.hRt N j).inter (measurable_fst hCel)
  refine ⟨{ Rt := fun N j => F.Rt N j ∩ {x | Cel x.1}
            hRt := hRm
            sG := (Md.M₀ : ℝ≥0∞) *
              ENNReal.ofReal (C.Kg * e + C.Kl * Real.exp (-(C.cl * u)))
            sR := ENNReal.ofReal (C.Kr * e)
            εret := ENNReal.ofReal ((1 + c) * (m' + (δ₀ + k₀)))
            N₀ := F.N₀
            hG := fun N j hN hj l hfl => ?_
            hR := fun N j hN hj l hg hok => ?_
            hret := ?_ }, ?_⟩
  · -- the graph tests
    by_cases hcl : Cel l
    swap
    · have h0 : {t | (l, t) ∈ F.Rt N j ∩ {x | Cel x.1}} = ∅ :=
        eq_empty_iff_forall_notMem.2 fun t h => hcl h.2
      rw [h0, measure_empty]; exact zero_le
    have hsb : {t | (l, t) ∈ F.Rt N j ∩ {x | Cel x.1}} ⊆ {t | (l, t) ∈ F.Rt N j} := fun t h => h.1
    refine (measure_mono hsb).trans ?_
    by_cases ht : ∃ t, (l, t) ∈ F.Rt N j
    · obtain ⟨CL⟩ := hlist l {t | (l, t) ∈ F.Rt N j} (hrows N j l)
        fun t h => F.hGp N j hN hj l t h fun h' => hfl h'.1
      obtain ⟨G⟩ := F.hGd N j hN hj l hcl ht hfl CL
      obtain ⟨t₀, ht₀⟩ := ht
      have h1 := F.hsrc N j hN hj l t₀ ht₀
      refine (G.toT (hPF N j l _ h1.1 h1.2.1 h1.2.2.1).1 (IsSrc := fun _ _ => True)
        (fun _ _ => trivial) (fun t ht => ?_) ⟨t₀, ht₀⟩
        (hBr N j hj l _ h1.1 h1.2.1 h1.2.2.1 h1.2.2.2.2.1 h1.2.2.2.2.2.1 hcl).1
        (fun t ht => ?_) fun A₀ hA Eh a' κ₀ δ' ζ' =>
          hLn u j hj A₀ _ (fun t ht => ?_) _ Eh _ _ a' κ₀ δ' ζ').volume_le (hRS u j _)
          (hfac j _) (dj_pos j) hfl
      have h2 := F.hsrc N j hN hj l t ht
      have h3 := (hPF N j l _ h2.1 h2.2.1 h2.2.2.1).2 u
      rwa [h2.2.2.2.1] at h3
      have h2 := F.hsrc N j hN hj l t ht
      exact hGw u j hj _ h2.1 h2.2.1 h2.2.2.2.2.1 h2.2.2.2.2.2.1 h2.2.2.2.2.2.2
      have h2 := F.hsrc N j hN hj l t (hA ht)
      exact ⟨h2.1, h2.2.2.2.2.2.2⟩
    · have h0 : {t | (l, t) ∈ F.Rt N j} = ∅ := eq_empty_iff_forall_notMem.2 fun t h => ht ⟨t, h⟩
      rw [h0, measure_empty]; exact zero_le
  · -- the row test
    by_cases hcl : Cel l
    swap
    · have h0 : {t | (l, t) ∈ F.Rt N j ∩ {x | Cel x.1}} = ∅ :=
        eq_empty_iff_forall_notMem.2 fun t h => hcl h.2
      rw [h0, measure_empty]; exact zero_le
    have hsb : {t | (l, t) ∈ F.Rt N j ∩ {x | Cel x.1}} ⊆ {t | (l, t) ∈ F.Rt N j} := fun t h => h.1
    refine (measure_mono hsb).trans ?_
    by_cases ht : ∃ t, (l, t) ∈ F.Rt N j
    · have hr' : ¬ O.ROK T (lwP gl l) := fun h => hok ⟨hg, h⟩
      obtain ⟨G⟩ := F.hRd N j hN hj l hcl ht hg hr'
      obtain ⟨t₀, ht₀⟩ := ht
      have h1 := F.hsrc N j hN hj l t₀ ht₀
      have htop : T.top = true := by
        by_contra h
        exact hr' fun h' => absurd h' h
      have hP := (hPF N j l _ h1.1 h1.2.1 h1.2.2.1).1
      exact G.volume_le (hRF htop N j l _ h1.1 h1.2.1 h1.2.2.1) (hτr htop)
        (hGr j _ hP.hx hP.hα0 hg
          (hBr N j hj l _ h1.1 h1.2.1 h1.2.2.1 h1.2.2.2.2.1 h1.2.2.2.2.2.1 hcl)) hζ.le
        (fun t h =>
        have hp := F.hGp N j hN hj l t h hok
        htime l t hp.1 hp.2) fun hc => hr' fun _ => hc
    · have h0 : {t | (l, t) ∈ F.Rt N j} = ∅ := eq_empty_iff_forall_notMem.2 fun t h => ht ⟨t, h⟩
      rw [h0, measure_empty]; exact zero_le
  · -- the averaged cost of the rows outside `Rt`, charged to the two ends
    filter_upwards [hEx, eventually_ge_atTop F.N₀] with N hN hN0
    have hone : ∀ j, j₀ ≤ j →
        ((ρ.restrict (H j)) ⊗ₘ (κ N j).comap (labp N j) (hlab N j))
          ({x | ((labp N j x.1, x.2), cube j x.1) ∉ F.Rt N j ∩ {x | Cel x.1}} ∩
            (srcPart τ Φ Bad Rs N j ⁻¹' badS Bad)ᶜ) ≤ (1 + Cdom) * ρ.map (τ j) (Ex N j) := by
      intro j hj
      set A : Set Z := H j ∩ τ j ⁻¹' (Badᶜ ∩ Rs) with hA
      have hAm : MeasurableSet A := (hH j).inter ((hτ j) (hBad.compl.inter hRs))
      set u' : Z → ℝ := A.indicator 1 with hu'
      have hu'm : Measurable u' := measurable_one.indicator hAm
      have hexp : experiment ρ u' (labp N j) (hlab N j) (κ N j) =
          (ρ.restrict A) ⊗ₘ (κ N j).comap (labp N j) (hlab N j) := by
        rw [experiment]
        congr 1
        rw [← withDensity_indicator_one hAm]
        congr 1
        funext ω
        by_cases hω : ω ∈ A <;> simp [hu', hω]
      -- the rows with retained source are carried by `A`
      have hsub : {x : Z × D.𝒜 | ((labp N j x.1, x.2), cube j x.1) ∉
          F.Rt N j ∩ {x | Cel x.1}} ∩
            (srcPart τ Φ Bad Rs N j ⁻¹' badS Bad)ᶜ ≤ᵐ[(ρ.restrict (H j)) ⊗ₘ
              (κ N j).comap (labp N j) (hlab N j)]
          ({x | τ j x.1 ∈ Ex N j} ∪ ({x | x.1 ∈ A} ∩ Φ N j ⁻¹' Ex N j) : Set (Z × D.𝒜)) := by
        have hHae : ∀ᵐ x ∂((ρ.restrict (H j)) ⊗ₘ (κ N j).comap (labp N j) (hlab N j)),
            x.1 ∈ H j :=
          Measure.ae_compProd_of_ae_ae (measurable_fst (hH j))
            ((ae_restrict_mem (hH j)).mono fun ω hω => Eventually.of_forall fun _ => hω)
        have hcm : MeasurableSet {x : Z × D.𝒜 | Cel (labp N j x.1, x.2)} :=
          (((hlab N j).comp measurable_fst).prodMk measurable_snd) hCel
        have hCa : ∀ᵐ x ∂((ρ.restrict (H j)) ⊗ₘ (κ N j).comap (labp N j) (hlab N j)),
            Cel (labp N j x.1, x.2) :=
          Measure.ae_compProd_of_ae_ae hcm ((ae_restrict_mem (hH j)).mono fun ω hω =>
            hCae N j ω hω)
        filter_upwards [F.hcov N j hN0 hj, hHae, hCa] with x hx hxH hxc hmem
        obtain ⟨h1, h2⟩ := hmem
        have h2' := srcPart_mem.1 h2
        by_cases h3 : τ j x.1 ∈ Ex N j
        · exact Or.inl h3
        by_cases h4 : Φ N j x ∈ Ex N j
        · exact Or.inr ⟨⟨hxH, h2'.1⟩, h4⟩
        · exact absurd ⟨hx h2'.1.1 h2'.1.2 h2'.2 hxc (fun h => h3 (Or.inr h))
            (fun h => h3 (Or.inl h)) (fun h => h4 (Or.inl h)), hxc⟩ h1
      refine (measure_mono_ae hsub).trans ((measure_union_le _ _).trans ?_)
      rw [add_mul, one_mul]
      refine add_le_add ?_ ?_
      · -- the source end
        have hm1 : MeasurableSet {x : Z × D.𝒜 | τ j x.1 ∈ Ex N j} :=
          ((hτ j).comp measurable_fst) (hExm N j)
        rw [Measure.map_apply (hτ j) (hExm N j), Measure.compProd_apply hm1]
        calc ∫⁻ ω, ((κ N j).comap (labp N j) (hlab N j)) ω
              (Prod.mk ω ⁻¹' {x : Z × D.𝒜 | τ j x.1 ∈ Ex N j}) ∂(ρ.restrict (H j))
            ≤ ∫⁻ ω, (τ j ⁻¹' Ex N j).indicator 1 ω ∂(ρ.restrict (H j)) := by
              refine lintegral_mono fun ω => ?_
              by_cases hω : τ j ω ∈ Ex N j
              · rw [indicator_of_mem (show ω ∈ τ j ⁻¹' Ex N j from hω)]
                exact prob_le_one
              · have h0 : Prod.mk ω ⁻¹' {x : Z × D.𝒜 | τ j x.1 ∈ Ex N j} = ∅ :=
                  eq_empty_iff_forall_notMem.2 fun a ha => hω ha
                rw [h0, measure_empty]; exact zero_le
          _ = ρ.restrict (H j) (τ j ⁻¹' Ex N j) :=
              lintegral_indicator_one ((hτ j) (hExm N j))
          _ ≤ ρ (τ j ⁻¹' Ex N j) := Measure.restrict_apply_le _ _
      · -- the partner end: Lemma 8.5
        have h5 := hdom N j hj u' hu'm (fun ω => by
          by_cases hω : ω ∈ A <;> simp [hu', hω]) (fun ω => le_rfl) (Ex N j)
        rw [Measure.map_apply (hΦ N j) (hExm N j), hexp] at h5
        refine le_trans (le_trans ?_ h5) (le_of_eq (by simp))
        have hm2 : MeasurableSet ({x : Z × D.𝒜 | x.1 ∈ A} ∩ Φ N j ⁻¹' Ex N j) :=
          (measurable_fst hAm).inter ((hΦ N j) (hExm N j))
        rw [Measure.compProd_apply hm2, Measure.compProd_apply ((hΦ N j) (hExm N j)),
          ← lintegral_indicator hAm]
        refine le_trans (lintegral_mono' Measure.restrict_le_self fun ω => ?_) le_rfl
        by_cases hω : ω ∈ A
        · rw [indicator_of_mem hω]
          exact measure_mono fun a ha => ha.2
        · have h0 : Prod.mk ω ⁻¹' ({x : Z × D.𝒜 | x.1 ∈ A} ∩ Φ N j ⁻¹' Ex N j) = ∅ :=
            eq_empty_iff_forall_notMem.2 fun a ha => hω ha.1
          rw [h0, measure_empty]; exact zero_le
    calc ∑ j ∈ (Finset.Icc 1 N).filter (fun j => j₀ ≤ j), _
        ≤ ∑ j ∈ (Finset.Icc 1 N).filter (fun j => j₀ ≤ j),
            (1 + Cdom) * ρ.map (τ j) (Ex N j) :=
          Finset.sum_le_sum fun j hj => hone j (Finset.mem_filter.1 hj).2
      _ = (1 + Cdom) * ∑ j ∈ (Finset.Icc 1 N).filter (fun j => j₀ ≤ j),
            ρ.map (τ j) (Ex N j) := (Finset.mul_sum _ _ _).symm
      _ ≤ (1 + Cdom) * (N * ENNReal.ofReal (m' + (δ₀ + k₀))) := by gcongr
      _ = N * ENNReal.ofReal ((1 + c) * (m' + (δ₀ + k₀))) := by
          have h6 : (1 + Cdom) = ENNReal.ofReal (1 + c) := by
            rw [ENNReal.ofReal_add zero_le_one hc0, ENNReal.ofReal_one, hc,
              ENNReal.ofReal_toReal hCd]
          rw [h6, mul_left_comm, ← ENNReal.ofReal_mul (by positivity)]
  · have h1 : 0 ≤ C.Kg * e + C.Kl * Real.exp (-(C.cl * u)) :=
      add_nonneg (mul_nonneg C.hKg he.le) (mul_nonneg C.hKl hE)
    have h2 : 0 ≤ C.Kr * e := mul_nonneg C.hKr he.le
    have hM : (0 : ℝ) ≤ (Md.M₀ : ℝ) := Nat.cast_nonneg _
    show ENNReal.ofReal ((1 + c) * (m' + (δ₀ + k₀))) + ((Md.M₀ : ℝ≥0∞) *
      ENNReal.ofReal (C.Kg * e + C.Kl * Real.exp (-(C.cl * u))) + ENNReal.ofReal (C.Kr * e)) ≤ εF
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul hM,
      ← ENNReal.ofReal_add (mul_nonneg hM h1) h2,
      ← ENNReal.ofReal_add (by positivity) (add_nonneg (mul_nonneg hM h1) h2)]
    have hfin : (1 + c) * (m' + (δ₀ + k₀)) + ((Md.M₀ : ℝ) *
        (C.Kg * e + C.Kl * Real.exp (-(C.cl * u))) + C.Kr * e) ≤ r := by
      rw [show m' + (δ₀ + k₀) = m' + k₀ + δ₀ by ring, mul_add (1 + c), hδ1]; linarith
    exact (ENNReal.ofReal_le_ofReal hfin).trans hrε.le

end Family

end Sat8Mix
end RationalBilliards
