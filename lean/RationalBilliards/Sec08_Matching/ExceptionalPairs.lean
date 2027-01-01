/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec08_Matching.ForecastOnPatchDiscrete
import RationalBilliards.Sec08_Matching.TightnessInMean
import RationalBilliards.Sec08_Matching.LengthTestOperators
import RationalBilliards.Sec08_Matching.StripFacts
import RationalBilliards.Sec08_Matching.WitnessLimits

/-!
# Lemmas 8.5 and 8.8 on a patch with exceptional pairs

Lemma 8.5 (tex 3235–3254) with the branch cover used only at the sources whose selected integer is
`m` (`partner_law_le_of_charts_at`); the displacement model of Lemma 8.8 for the pairs with small
errors, the others being charged as loss ("The threshold may depend on `ζ`. For fixed `ζ` these
requirements cost vanishing averaged mass", tex 3408–3413; `AltModelSE`, `patchCoreOfExc`); the
plane data of Section 9 at `k = 2n` from the row test (`planeData_list_of_rowtest`).
-/

open MeasureTheory Set Filter Matrix ProbabilityTheory Metric
open scoped ENNReal NNReal MatrixGroups CompactlySupported Topology BoundedContinuousFunction

namespace RationalBilliards
namespace Disc38Repair

/-! ## 1. Lemma 8.5 with the branch cover at the selected integer (F5) -/

section PartnerLawAt

open StratumSkel DiscreteLoss

variable {X 𝒜 Xs 𝒲 : Type*} [MeasurableSpace X] [MeasurableSpace 𝒜] [StandardBorelSpace 𝒜]
  [Nonempty 𝒜] [MeasurableSpace Xs] [MeasurableSpace 𝒲] [StandardBorelSpace 𝒲]

/-- **Lemma 8.5 on the experiment of the chart model, with the branch cover asked only at the
selected integer** (as `StratumSkel.partner_law_le_of_charts`, same hypotheses and proof, except
`hbranch`): at the prescribed integer `m` and for `L ⊗ K_m`-almost every pair of labels
`(a, a')`, the branches cover the hits `x` of the section of `a` **with `m_j(a, x) = m`**
("Fix `a, a', m`.  For the sources in the branch `T` … Write `𝖣_{m,T}(a,a')` for the retained
source domain on this branch, including the hit and the chosen depth", tex 3235–3246).  The
experiment (8.1) charges at the integer `m` only the sources with `m_j = m`
(`1_{m_j(ω) = m}`, tex 2916), so nothing is asked of the corrected partner of a source at a
prescribed integer other than its own. -/
theorem partner_law_le_of_charts_at (ρ : Measure X) [IsFiniteMeasure ρ] {u : X → ℝ}
    (hu : Measurable u) (hu01 : ∀ ω, u ω ∈ Icc (0 : ℝ) 1) {ι : X → 𝒜 × Xs} (hι : Measurable ι)
    {θ : 𝒜 × Xs → X} (hθm : Measurable θ) {Hc Outer : Set (𝒜 × Xs)} (hHc : MeasurableSet Hc)
    (hO : MeasurableSet Outer) (hHO : Hc ⊆ Outer) (hθ : ∀ ω ∈ ι ⁻¹' Hc, θ (ι ω) = ω)
    (huH : ∀ ω ∉ ι ⁻¹' Hc, u ω = 0)
    (L : Measure 𝒜) [IsFiniteMeasure L] (ℓ : Kernel 𝒜 Xs) [IsMarkovKernel ℓ]
    (hdis : L ⊗ₘ ℓ = (ρ.map ι).restrict Outer)
    (Wd : X → ℝ) {mj : X → ℤ} (hmj : Measurable mj)
    (hmjs : ∀ ω, 0 ≤ Wd ω - mj ω ∧ Wd ω - mj ω < 2)
    (ψ : ℤ → 𝒜 → 𝒲) (hψ : ∀ m, Measurable (ψ m))
    (Φp : (𝒜 × Xs) × 𝒜 → Xs) (hΦp : Measurable Φp) {𝒯 : Type*} [Countable 𝒯] (C₁ : ℝ≥0∞)
    (hbranch : ∀ m, ∀ᵐ p ∂(L ⊗ₘ matchKernel L (hψ m)), ∃ (Dom : 𝒯 → Set Xs)
      (Φb : 𝒯 → Xs → Xs) (Im : 𝒯 → Set Xs), (∀ T, MeasurableSet (Im T)) ∧
      Pairwise (Function.onFun Disjoint Im) ∧ (∀ T, MapsTo (Φb T) (Dom T) (Im T)) ∧
      (∀ T (E : Set Xs), MeasurableSet E → ℓ p.1 (Dom T ∩ Φb T ⁻¹' E) ≤ C₁ * ℓ p.2 E) ∧
      ∀ x, (p.1, x) ∈ Hc → mj (θ (p.1, x)) = m →
        ∃ T, x ∈ Dom T ∧ Φp ((p.1, x), p.2) = Φb T x)
    (β : 𝒜 × Xs → ℝ) (hβ : Measurable β) (Nn : Set (𝒜 × Xs)) (hNn : (L ⊗ₘ ℓ) Nn = 0) (C₂ : ℝ)
    (hdepth : ∀ p : (𝒜 × Xs) × 𝒜, p.1 ∈ Hc → ψ (mj (θ p.1)) p.2 = ψ (mj (θ p.1)) p.1.1 →
      (p.2, Φp p) ∉ Nn → |Wd (θ p.1) + β (p.2, Φp p)| ≤ C₂ - 2) :
    (experiment ρ u (fun ω => (mj ω, (ι ω).1)) (hmj.prodMk (measurable_fst.comp hι))
        (expKernel L ψ hψ)).map (fun q => (q.2, Φp (ι q.1, q.2))) ≤
      (C₁ * ((2 * ⌈C₂⌉₊ + 1 : ℕ) : ℝ≥0∞)) • ρ.map ι := by
  classical
  set ut : 𝒜 × Xs → ℝ := Hc.indicator fun p => u (θ p) with hutdef
  set mt : 𝒜 × Xs → ℤ := fun p => mj (θ p) with hmtdef
  have hut : Measurable ut := (hu.comp hθm).indicator hHc
  have hmt : Measurable mt := hmj.comp hθm
  have hut1 : ∀ p, ut p ≤ 1 := fun p => by
    by_cases hp : p ∈ Hc
    · rw [hutdef, indicator_of_mem hp]; exact (hu01 _).2
    · rw [hutdef, indicator_of_notMem hp]; exact zero_le_one
  -- the retained source measure in coordinates
  have hm' : (ρ.withDensity fun ω => ENNReal.ofReal (u ω)).map ι =
      (L ⊗ₘ ℓ).withDensity fun p => ENNReal.ofReal (ut p) := by
    rw [map_withDensity_eq ρ hι hθm hHc hO hHO hθ (L ⊗ₘ ℓ) hdis
      (f := fun ω => ENNReal.ofReal (u ω)) (ENNReal.measurable_ofReal.comp hu) (fun ω hω => by
        simp only [huH ω hω, ENNReal.ofReal_zero])]
    congr 1
    funext p
    by_cases hp : p ∈ Hc
    · simp [hutdef, hp]
    · simp [hutdef, hp]
  have hexp0 := experiment_map_eq ρ hu (H := ι ⁻¹' Hc) huH hι hmj hut hmt
    (fun ω hω => by simp only [hmtdef, hθ ω hω]) L ℓ (fun m => matchKernel L (hψ m))
    (expKernel L ψ hψ) (fun m a => rfl) hm'
  -- the matched pairs (the kernel is supported on the exact fiber)
  set um : ℤ → (𝒜 × Xs) × 𝒜 → ℝ≥0∞ := fun m p =>
    termDens ut mt m p * {p : (𝒜 × Xs) × 𝒜 | ψ m p.2 = ψ m p.1.1}.indicator 1 p with humdef
  have hMm : ∀ m, MeasurableSet {p : (𝒜 × Xs) × 𝒜 | ψ m p.2 = ψ m p.1.1} := fun m =>
    measurableSet_eq_fun ((hψ m).comp measurable_snd)
      ((hψ m).comp (measurable_fst.comp measurable_fst))
  have hexp : (experiment ρ u (fun ω => (mj ω, (ι ω).1)) (hmj.prodMk (measurable_fst.comp hι))
        (expKernel L ψ hψ)).map (fun q => (ι q.1, q.2)) =
      Measure.sum (fun m : ℤ => ((L ⊗ₘ ℓ) ⊗ₘ ((matchKernel L (hψ m)).prodMkRight Xs)).withDensity
        (um m)) := by
    rw [hexp0]
    congr 1
    funext m
    refine withDensity_congr_ae ?_
    have hfib := ae_compProd_prodMkRight (L := L) (ℓ := ℓ) (K := matchKernel L (hψ m))
      (P := fun p => ψ m p.2 = ψ m p.1)
      (measurableSet_eq_fun ((hψ m).comp measurable_snd) ((hψ m).comp measurable_fst))
      (ae_matchKernel_fiber L (hψ m))
    filter_upwards [hfib] with p hp
    have hpM : p ∈ {p : (𝒜 × Xs) × 𝒜 | ψ m p.2 = ψ m p.1.1} := hp
    simp only [humdef, indicator_of_mem hpM, Pi.one_apply, mul_one]
  -- the retained pairs at the prescribed integer
  set Ret : ℤ → Set ((𝒜 × Xs) × 𝒜) := fun m =>
    {p | 0 < ut p.1} ∩ {p | mt p.1 = m} ∩ {p | ψ m p.2 = ψ m p.1.1} with hRetdef
  have hRet : ∀ m, MeasurableSet (Ret m) := fun m =>
    ((measurableSet_lt measurable_const (hut.comp measurable_fst)).inter
      (hmt.comp measurable_fst (measurableSet_singleton m))).inter (hMm m)
  have hRetHc : ∀ m p, p ∈ Ret m → p.1 ∈ Hc := by
    intro m p hp
    by_contra h
    have := hp.1.1
    simp only [mem_ofPred_eq, hutdef, indicator_of_notMem h, lt_self_iff_false] at this
  have hum : ∀ m p, um m p ≤ (Ret m).indicator 1 p := by
    intro m p
    by_cases hp : p ∈ Ret m
    · rw [indicator_of_mem hp, Pi.one_apply, humdef]
      simp only [termDens]
      calc ENNReal.ofReal (ut p.1) * {q | mt q = m}.indicator 1 p.1 *
            {p : (𝒜 × Xs) × 𝒜 | ψ m p.2 = ψ m p.1.1}.indicator 1 p ≤ 1 * 1 * 1 := by
            gcongr
            · exact ENNReal.ofReal_le_one.2 (hut1 _)
            · exact indicator_le_self' (fun _ _ => zero_le_one) _ |>.trans (by simp)
            · exact indicator_le_self' (fun _ _ => zero_le_one) _ |>.trans (by simp)
        _ = 1 := by simp
    · rw [indicator_of_notMem hp, humdef]
      simp only [termDens]
      simp only [hRetdef, mem_inter_iff, mem_ofPred_eq, not_and_or, not_lt] at hp
      rcases hp with (h | h) | h
      · simp [ENNReal.ofReal_of_nonpos h]
      · have : p.1 ∉ {q | mt q = m} := h
        simp [indicator_of_notMem this]
      · have : p ∉ {p : (𝒜 × Xs) × 𝒜 | ψ m p.2 = ψ m p.1.1} := h
        simp [indicator_of_notMem this]
  -- the slice bound from the branches (`measure_iUnion_inter_preimage_le`)
  have hslice : ∀ m, ∀ᵐ p ∂(L ⊗ₘ matchKernel L (hψ m)), ∀ E : Set Xs, MeasurableSet E →
      ℓ p.1 {x | ((p.1, x), p.2) ∈ Ret m ∧ Φp ((p.1, x), p.2) ∈ E} ≤ C₁ * ℓ p.2 E := by
    intro m
    filter_upwards [hbranch m] with p ⟨Dom, Φb, Im, hIm, hdisj, hmaps, hJac, hcov⟩ E hE
    refine le_trans (measure_mono ?_) (measure_iUnion_inter_preimage_le (ℓ p.1) (ℓ p.2) C₁ Dom
      Φb Im hIm hdisj hmaps hJac E hE)
    rintro x ⟨hxR, hxE⟩
    obtain ⟨T, hxT, hΦ⟩ := hcov x (hRetHc m _ hxR) hxR.1.2
    exact mem_iUnion.2 ⟨T, hxT, by rw [mem_preimage, ← hΦ]; exact hxE⟩
  have hW : ∀ m p, p ∈ Ret m → 0 ≤ Wd (θ p.1) - m ∧ Wd (θ p.1) - m < 2 := by
    intro m p hp
    have hm : mj (θ p.1) = m := hp.1.2
    rw [← hm]; exact hmjs _
  have hdep : ∀ m p, p ∈ Ret m → (p.2, Φp p) ∉ Nn → |Wd (θ p.1) + β (p.2, Φp p)| ≤ C₂ - 2 := by
    intro m p hp hpN
    have hm : mj (θ p.1) = m := hp.1.2
    refine hdepth p (hRetHc m p hp) ?_ hpN
    rw [hm]; exact hp.2
  have hlemma := corrected_partner_le L ℓ (fun m => matchKernel L (hψ m))
    (fun m => bind_matchKernel L (hψ m)) Ret hRet Φp hΦp um hum C₁ hslice
    (fun p => Wd (θ p)) hW β hβ Nn hNn C₂ hdep
  have hm : L ⊗ₘ ℓ ≤ ρ.map ι := by rw [hdis]; exact Measure.restrict_le_self
  exact partner_law_le _ ι hι ρ L ℓ (fun m => matchKernel L (hψ m)) um Φp hΦp _ hlemma hexp hm

end PartnerLawAt

/-! ## 2. Lemma 8.8 on a patch with the exceptional pairs of the error thresholds (F1) -/

section Exc

open StageTestsV4 StageForecastV3 DiscreteBuilder21 DiscreteBuilder23 WitnessLimits Meas77
  ExperimentCore DiscreteAssembly DiscreteLoss StratumDisc StratumSkel PatchCharts StageChartsV2

variable {Z : Type} [MeasurableSpace Z] {ρ : Measure Z} [IsFiniteMeasure ρ] {W : ℕ → Z → ℝ}
  {Bst : ℝ} {D : ChartsR ρ W Bst}

/-! ### The corrected partner with the exceptional pairs discarded (a device of the proofs)

The statements of `DiscreteBuilder23` §2–4 are written for the failing retained pairs
`failQ O T H Φ Bad` of a map `Φ` and a set `Bad`.  To apply them to the failing retained pairs
off an exceptional set `Exc`, the proofs below use the map `PhiX`, equal to a point `y₁` on the
discarded and the exceptional pairs and to another point `y₀` elsewhere, with the set `{y₁}`
(`failQ_PhiX`).  The hypotheses of this file are stated without it. -/

open Classical in
/-- the map sending the discarded pairs (`Φ ∈ Bad`) and the exceptional pairs to `y₁`, and all
other pairs to `y₀` -/
noncomputable def PhiX (Φ : ℕ → ℕ → Z × D.𝒜 → D.𝒜 × D.Xs) (Bad : Set (D.𝒜 × D.Xs))
    (Exc : ℕ → ℕ → Set (Z × D.𝒜)) (y₀ y₁ : D.𝒜 × D.Xs) (N j : ℕ) (q : Z × D.𝒜) :
    D.𝒜 × D.Xs :=
  if Φ N j q ∈ Bad ∨ q ∈ Exc N j then y₁ else y₀

lemma PhiX_mem_iff {Φ : ℕ → ℕ → Z × D.𝒜 → D.𝒜 × D.Xs} {Bad : Set (D.𝒜 × D.Xs)}
    {Exc : ℕ → ℕ → Set (Z × D.𝒜)} {y₀ y₁ : D.𝒜 × D.Xs} (h : y₀ ≠ y₁) (N j : ℕ)
    (q : Z × D.𝒜) :
    PhiX Φ Bad Exc y₀ y₁ N j q ∈ ({y₁} : Set (D.𝒜 × D.Xs)) ↔ Φ N j q ∈ Bad ∨ q ∈ Exc N j := by
  unfold PhiX
  split_ifs with hq
  · exact ⟨fun _ => hq, fun _ => Set.mem_singleton y₁⟩
  · exact ⟨fun h' => absurd (Set.mem_singleton_iff.1 h') h, fun h' => absurd h' hq⟩

open Classical in
lemma measurable_PhiX {Φ : ℕ → ℕ → Z × D.𝒜 → D.𝒜 × D.Xs} (hΦ : ∀ N j, Measurable (Φ N j))
    {Bad : Set (D.𝒜 × D.Xs)} (hBad : MeasurableSet Bad) {Exc : ℕ → ℕ → Set (Z × D.𝒜)}
    (hExc : ∀ N j, MeasurableSet (Exc N j)) (y₀ y₁ : D.𝒜 × D.Xs) (N j : ℕ) :
    Measurable (PhiX Φ Bad Exc y₀ y₁ N j) := by
  have hs : MeasurableSet {q : Z × D.𝒜 | Φ N j q ∈ Bad ∨ q ∈ Exc N j} :=
    ((hΦ N j) hBad).union (hExc N j)
  have e : PhiX Φ Bad Exc y₀ y₁ N j =
      fun q => if Φ N j q ∈ Bad ∨ q ∈ Exc N j then y₁ else y₀ := rfl
  rw [e]
  exact Measurable.ite hs measurable_const measurable_const

/-- the failing retained pairs of `PhiX` are the failing retained pairs off the exceptional
set -/
lemma failQ_PhiX {O : TestObj D} {T : TestPar} {H : ℕ → Set Z}
    {Φ : ℕ → ℕ → Z × D.𝒜 → D.𝒜 × D.Xs} {Bad : Set (D.𝒜 × D.Xs)}
    {Exc : ℕ → ℕ → Set (Z × D.𝒜)} {y₀ y₁ : D.𝒜 × D.Xs} (h : y₀ ≠ y₁) {N j : ℕ}
    {q : Z × D.𝒜} :
    failQ O T H (PhiX Φ Bad Exc y₀ y₁) {y₁} N j q ↔ failQ O T H Φ Bad N j q ∧ q ∉ Exc N j := by
  unfold failQ
  rw [PhiX_mem_iff h]
  tauto

/-- the success set charged to the forecast for `PhiX`: the exceptional pairs are added -/
lemma sucQ_PhiX {O : TestObj D} {T : TestPar} {Φ : ℕ → ℕ → Z × D.𝒜 → D.𝒜 × D.Xs}
    {Bad : Set (D.𝒜 × D.Xs)} {Exc : ℕ → ℕ → Set (Z × D.𝒜)} {y₀ y₁ : D.𝒜 × D.Xs}
    (h : y₀ ≠ y₁) (N j : ℕ) :
    sucQ O T (PhiX Φ Bad Exc y₀ y₁) {y₁} N j =
      testSucD O T N j ∪ Exc N j ∪ Φ N j ⁻¹' Bad ∪ (D.Hs j)ᶜ ×ˢ univ := by
  ext q
  simp only [sucQ, mem_union, mem_preimage, PhiX_mem_iff h]
  tauto

/-- two distinct earlier points (any two: they are used only by `PhiX`) -/
noncomputable def pt₀ (D : ChartsR ρ W Bst) [Nontrivial (D.𝒜 × D.Xs)] : D.𝒜 × D.Xs :=
  (exists_pair_ne (D.𝒜 × D.Xs)).choose

/-- two distinct earlier points -/
noncomputable def pt₁ (D : ChartsR ρ W Bst) [Nontrivial (D.𝒜 × D.Xs)] : D.𝒜 × D.Xs :=
  (exists_pair_ne (D.𝒜 × D.Xs)).choose_spec.choose

lemma pt₀_ne_pt₁ (D : ChartsR ρ W Bst) [Nontrivial (D.𝒜 × D.Xs)] : pt₀ D ≠ pt₁ D :=
  (exists_pair_ne (D.𝒜 × D.Xs)).choose_spec.choose_spec

/-- a forecast for a success set is a forecast for an equal success set -/
theorem exists_forecast_congr {X 𝒱 Pt : Type} [MeasurableSpace X] [MeasurableSpace 𝒱]
    [MeasurableSpace Pt] {ρ : Measure X} {H : ℕ → ℕ → Set X} {v : ℕ → ℕ → X → 𝒱}
    {hv : ∀ N j, Measurable (v N j)} {κ : ℕ → ℕ → Kernel 𝒱 Pt} {dP : ℕ}
    {cell : (N : ℕ) → ℕ → X → (Fin (dP + 1) → Fin (N + 1))}
    {SucT SucT' : ℕ → ℕ → Set (X × Pt)} {j₀ : ℕ} (h : SucT = SucT')
    (F : PatchForecast ρ H v hv κ dP cell SucT j₀) (ht : F.Tests) {ε : ℝ≥0∞}
    (hs : ((F.M₀ : ℝ≥0∞) + 1) * F.sF ≤ ε) :
    ∃ F' : PatchForecast ρ H v hv κ dP cell SucT' j₀,
      F'.Tests ∧ ((F'.M₀ : ℝ≥0∞) + 1) * F'.sF ≤ ε := by
  subst h
  exact ⟨F, ht, hs⟩

variable {𝒜p : Type} [MeasurableSpace 𝒜p]
  {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]
  [MeasurableSpace Q] [BorelSpace Q]

/-- **The displacement model of one patch, with the small-error requirements** (Lemma 8.8, step "A
bounded list of possible displacements", tex 3401–3467). The compact space `X` of limit
configurations with its maps `L, π`, the retained data `Y, KY`, the witness sets `Wt e d` along a
filter `l` of error thresholds ("consider limits along witnesses with those errors tending to
zero", tex 3415), the terminal pairs at the limits `hterm`, the scalar coordinate `ξ₂` and the
embeddings `ιQ` of the relative coordinate, one for each datum (D). It would be too strong to ask
**every** failing retained pair of the patch, at every `N` and `j`, to be a witness at arbitrarily
small thresholds; this would force at most `M₀` displacement values on each data fibre, which the
pairs of a finite stage do not satisfy. It is replaced by:

* `Exc e N j` (D): **the pairs that violate the small-error requirements at the threshold `e`**
  ("Here we require sufficiently small errors in (eq:terminalpair), in `v₀`, in
  `dTy' − κY₂`, in `b_j‖T_a^{-1}|_{G_Y}‖` and in the lifted-line estimate of Lemma 8.3 when
  applicable", tex 3408–3411); it may also contain the pairs whose source is not retained,
  whose partner is not matched at the selected integer, or whose visit is early, all of which
  have zero mass in the sum below;
* `hemb`: for frequently many thresholds `e` along `l` (for all of them when `E` is the set of
  thresholds), (a) the failing retained pairs **off `Exc e`** are witnesses at the threshold `e`
  with their actual displacement ("on each fixed data fiber the possible values of `ξ`", tex
  3406–3407; "Their two prescaled rays agree across witnesses at every stage, because `V_j`
  agrees", tex 3464–3465), and (b) **the averaged mass of `Exc e` tends to zero**: "The threshold
  may depend on `ζ`.  For fixed `ζ` these requirements cost vanishing averaged mass on the retained
  bounds" (tex 3411–3413), i.e. the term `o_N(1)` of the final estimate ("For fixed `u`, the last
  term covers early indices, cell diameters and the geometric errors at the required threshold",
  tex 3576–3577).  The mass is that of the hit experiment of the patch restricted to the retained
  sources `Ret N j` ("on the retained bounds"; "All losses refer to the original experiment, before
  conditioning on any matrix", tex 3364–3365), at the late visits `j ≥ j₀`, summed over `j ≤ N`: at
  most `ε N` for every `ε > 0` and all large `N`.

Nor are the points of `KY`, limits of data included, earlier points at a visit: `hterm` asks the
terminal pair at a limit only. The times of a sequence of witnesses tend to infinity, and a limit
of prescaled rays is then not the ray of a datum. The paper passes to limits of the rays: "Pass to
convergent subsequences of all the bounded data just listed, including the rays" (tex 3416–3417);
"The prescaled rays lie in a compact family of nonzero rays, by inverse dilation of the terminal
compact set" (tex 3396–3398). So the rays `Θ₁, Θ₂` of a point of `KY` are data now, and what the
proof uses of the partner ray is asked in this form: it is the dilation, by a factor bounded below
(`hγt`), of the ray of a **retained terminal centre** (`zt`, `hzt`, `hΘ₂`), "On the second
prescaled rays there is a uniform origin-fixing neighborhood, by conjugating the terminal one by
the bounded dilations" (tex 3445–3447). `Sat8Limit.WitnessIn.toModel` constructs the model from
finite witnesses at terminal centres in one compact set.

Parameters: the radius `rT` (output of the retention, fixed before the model), the retained sources
`Ret` (D: the support of the retained density of the experiment), and the patch kernel `κ` with the
measurability `hv` of the revealed data (D). -/
structure AltModelSE (rT : ℝ) (Bad : Set (D.𝒜 × D.Xs))
    (O : TestObj D) (T : TestPar) (srcC : ℕ → Z → Fin O.k → ℝ) (H : ℕ → Set Z)
    (v : ℕ → ℕ → Z → ℤ × 𝒜p) (Φ : ℕ → ℕ → Z × D.𝒜 → D.𝒜 × D.Xs)
    {Mc M : Type} [MeasurableSpace M] {w : ℕ} (φ : (Fin w → ℝ) → ℝ≥0∞)
    (lc : Mc → Measure M) (Ψ : Mc → (ℝ × ℝ × Q) × (Fin w → ℝ) → M)
    (Ret : ℕ → ℕ → Set Z) (hv : ∀ N j, Measurable (v N j))
    (κ : ℕ → ℕ → Kernel (ℤ × 𝒜p) D.𝒜) where
  X : Type
  [mX : PseudoMetricSpace X]
  [cX : CompactSpace X]
  L : X → GPar Q
  hL : Continuous L
  π : X → ℝ × ℝ × Q
  hπ : Continuous π
  Y : Type
  [tY : TopologicalSpace Y]
  [fY : FirstCountableTopology Y]
  /-- (D) the two prescaled rays `θ₁, θ₂` of a datum, or of a limit of data (tex 3368–3374) -/
  Θ₁ : Y → Measure (ℝ × ℝ × Q)
  Θ₂ : Y → Measure (ℝ × ℝ × Q)
  KY : Set Y
  hKY : IsCompact KY
  /-- (D) a terminal centre and a scale behind the partner ray -/
  zt : Y → Mc
  γt : Y → ℝ
  σt : ℝ
  hσt : 0 < σt
  hσt1 : σt ≤ 1
  /-- (D: choice of the compact set, tex 3359–3364) the terminal centre is retained: its ray has the
  common identity neighbourhood of radius `rT` -/
  hzt : ∀ y ∈ KY, LocSymBall (theta77 φ (Ψ (zt y)) (lc (zt y))) rT
  /-- "The two factors and their inverses are bounded" (tex 3395–3396) -/
  hγt : ∀ y ∈ KY, σt ≤ |γt y|
  /-- (G) (8.scales) at the partner: `θ₂ ∼ 𝒟_γ Θ` (tex 3383–3396) -/
  hΘ₂ : ∀ y ∈ KY, ∃ c : ℝ≥0∞, c ≠ 0 ∧ c ≠ ⊤ ∧
    Θ₂ y = c • (theta77 φ (Ψ (zt y)) (lc (zt y))).map (dScale (γt y) 1)
  E : Type
  V : Type
  l : Filter E
  [cl : l.IsCountablyGenerated]
  Wt : E → V → Set X
  dat : V → Y
  hdat : ∀ d, dat d ∈ KY
  γ₁ : X → ℝ
  γ₂ : X → ℝ
  cS : X → ℝ
  hγ₁ : ∀ x, γ₁ x ≠ 0
  hγ₂ : ∀ x, γ₂ x ≠ 0
  hcS : ∀ x, cS x ≠ 0
  hLdef : ∀ x, L x = limG (hγ₁ x) (hγ₂ x) (hcS x) (π x)
  hterm : ∀ (e : ℕ → E) (d : ℕ → V) (x : ℕ → X) (x₀ : X) (y₀ : Y),
    Tendsto e atTop l → (∀ n, x n ∈ Wt (e n) (d n)) → Tendsto x atTop (𝓝 x₀) →
    Tendsto (fun n => dat (d n)) atTop (𝓝 y₀) →
    Nonempty (TerminalPair φ lc Ψ (hγ₁ x₀) (hγ₂ x₀) (hcS x₀) (π x₀)
      (Θ₁ y₀) (Θ₂ y₀))
  ξ₂ : ℕ → ℕ → Z × D.𝒜 → ℝ
  /-- (D) the frame of `Q` of the ergodic label of a datum: "We can use orthonormal frames of `Q`
selected from the label" (tex 2538–2541). a function of the datum. -/
  ιQ : V → Q →L[ℝ] (Fin O.n → ℝ)
  /-- (C) a common bound of these frames -/
  Cι : ℝ
  /-- (C) -/
  hCι : 1 ≤ Cι
  /-- (D) -/
  hιQ : ∀ d q, ‖ιQ d q‖ ≤ Cι * ‖q‖
  vOf : (ℤ × 𝒜p) × D.𝒜 → V
  /-- (D) the pairs violating the small-error requirements at the threshold `e` -/
  Exc : E → ℕ → ℕ → Set (Z × D.𝒜)
  hExc : ∀ e N j, MeasurableSet (Exc e N j)
  /-- Off `Exc e` the failing retained pairs are witnesses at the threshold `e`, and the averaged
  mass of `Exc e` on the retained sources tends to zero (tex 3406–3413) -/
  hemb : ∃ᶠ e in l,
    (∀ N j q, failQ O T H Φ Bad N j q → q ∉ Exc e N j → ∃ x ∈ Wt e (vOf (wq v N j q)),
      ((π x).1, (π x).2.1, ιQ (vOf (wq v N j q)) (π x).2.2) = xiOf O srcC ξ₂ N j q) ∧
    ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop,
      ∑ j ∈ (Finset.Icc 1 N).filter (fun j => D.j₀ ≤ j),
        hitE ρ (fun N j => H j ∩ Ret N j) v hv κ N j (Exc e N j) ≤ ENNReal.ofReal (ε * N)

attribute [instance] AltModelSE.mX AltModelSE.cX AltModelSE.tY AltModelSE.fY AltModelSE.cl

namespace AltModelSE

variable {rT : ℝ} {Bad : Set (D.𝒜 × D.Xs)} {O : TestObj D}
  {T : TestPar} {srcC : ℕ → Z → Fin O.k → ℝ} {H : ℕ → Set Z} {v : ℕ → ℕ → Z → ℤ × 𝒜p}
  {Φ : ℕ → ℕ → Z × D.𝒜 → D.𝒜 × D.Xs} {Mc M : Type} [MeasurableSpace M] {w : ℕ}
  {φ : (Fin w → ℝ) → ℝ≥0∞} {lc : Mc → Measure M} {Ψ : Mc → (ℝ × ℝ × Q) × (Fin w → ℝ) → M}
  {Ret : ℕ → ℕ → Set Z} {hv : ∀ N j, Measurable (v N j)} {κ : ℕ → ℕ → Kernel (ℤ × 𝒜p) D.𝒜}

/-- **`M₀` from the bounded lists**: "`M₀` is independent of `ζ`" (tex 3407–3408) -/
theorem exists_M₀ (Md : AltModelSE rT Bad O T srcC H v Φ φ lc Ψ Ret hv κ) (hφ : Measurable φ)
    (hφ1 : ∫⁻ u, φ u = 1) (hr : 0 < rT) :
    ∃ M₀ : ℕ, ∀ ζ : ℝ, 0 < ζ → ∀ᶠ e in Md.l, ∀ d : Md.V, ∃ S : Finset (ℝ × ℝ × Q),
      S.card ≤ M₀ ∧ ∀ x ∈ Md.Wt e d, ∃ ξ ∈ S, dist (Md.π x) ξ < ζ :=
  alternatives_of_locSymBall Md.L Md.hL Md.π Md.hπ Md.Θ₁ Md.Θ₂ Md.hKY (mul_pos Md.hσt hr)
    (fun y hy => by
      obtain ⟨c, hc0, hct, he⟩ := Md.hΘ₂ y hy
      rw [he, locSymBall_smul_iff _ hc0 hct]
      exact locSymBall_map_dScale Md.hσt Md.hσt1 (Md.hγt y hy) (by rw [abs_one]; exact Md.hσt1)
        (Md.hzt y hy)) Md.l Md.Wt Md.dat Md.hdat
    (hlim_of_terminal Md.L Md.π Md.Θ₁ Md.Θ₂ Md.l Md.Wt Md.dat Md.γ₁
      Md.γ₂ Md.cS Md.hγ₁ Md.hγ₂ Md.hcS Md.hLdef hφ hφ1 Md.hterm)

/-- the bound `M₀` of the lists of the model ("`M₀` is independent of `ζ`") -/
noncomputable def M₀ (Md : AltModelSE rT Bad O T srcC H v Φ φ lc Ψ Ret hv κ)
    (hφ : Measurable φ) (hφ1 : ∫⁻ u, φ u = 1)
    (hr : 0 < rT) : ℕ :=
  (Md.exists_M₀ hφ hφ1 hr).choose

/-- **A threshold of the errors admissible for the radius `ζ`** ("The threshold may depend on
`ζ`", tex 3411), **named by the prover**: a threshold `e` with
* `hwit` (D): the failing retained pairs off `Exc e` are witnesses at `e`;
* `hmass`: "For fixed `ζ` these requirements cost vanishing averaged mass on the retained bounds"
  (tex 3411–3413), at this threshold;
* `hcov`: the witness sets at `e` are covered by `M₀` balls of radius `ζ / C_ι`, so their
  displacements by `M₀` balls of radius `ζ` ("`M₀` is independent of `ζ`", tex 3407–3408). The
  three fields are a statement that holds for every `ζ > 0`: so such a threshold always exists, and
  a prover who does not want to name one loses nothing.

For `j ≥ R` their additional joint mass loss is `O(e^{-cu})` at original scale" (tex 3502–3505;
Proposition 6.1, tex 2109–2110: "Except on a set of mass `Ce^{-cm}`"). Its averaged mass is at most
`εL`, which does **not** tend to zero with `N`: `u` is fixed before `N`. The visits `j < R` cost
`R / N`, hence the average.  "They are imposed on witnesses, never on the distribution conditioned
on an individual value of the data" (tex 3505–3506): so the sources in `SL j` are removed from the
witnesses (`excOf`), and their mass is charged to the joint experiment. `SL j` does not depend on
the partner: the failing pairs of Lemma 8.8 cannot be put into it unless their sources are few. -/
structure Thr (Md : AltModelSE rT Bad O T srcC H v Φ φ lc Ψ Ret hv κ)
    (hφ : Measurable φ) (hφ1 : ∫⁻ u, φ u = 1)
    (hr : 0 < rT) (ζ : ℝ) (εL : ℝ≥0∞) where
  /-- the threshold -/
  e : Md.E
  hwit : ∀ N j q, failQ O T H Φ Bad N j q → q ∉ Md.Exc e N j →
    ∃ x ∈ Md.Wt e (Md.vOf (wq v N j q)),
      ((Md.π x).1, (Md.π x).2.1, Md.ιQ (Md.vOf (wq v N j q)) (Md.π x).2.2) =
            xiOf O srcC Md.ξ₂ N j q
  hmass : ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop,
    ∑ j ∈ (Finset.Icc 1 N).filter (fun j => D.j₀ ≤ j),
      hitE ρ (fun N j => H j ∩ Ret N j) v hv κ N j (Md.Exc e N j) ≤ ENNReal.ofReal (ε * N)
  hcov : ∀ d : Md.V, ∃ S : Finset (ℝ × ℝ × Q), S.card ≤ Md.M₀ hφ hφ1 hr ∧
    ∀ x ∈ Md.Wt e d, ∃ ξ ∈ S, dist (Md.π x) ξ < ζ / Md.Cι
  /-- (D) the sources at the visit `j` where an estimate imposed at the source fails -/
  SL : ℕ → Set Z
  hSL : ∀ j, MeasurableSet (SL j)
  /-- (Proposition 6.1, the prefix bound and the exterior upper bounds) their averaged mass, tex
  3503–3505 -/
  hSLm : ∀ᶠ N : ℕ in atTop,
    ∑ j ∈ (Finset.Icc 1 N).filter (fun j => D.j₀ ≤ j), ρ (SL j) ≤ N * εL

/-- **the exceptional pairs at an admissible threshold `t`**: the pairs violating the
small-error requirements at the threshold `t.e` (tex 3408–3413), and the pairs whose source fails
one of the estimates imposed at the source (`Thr.SL`, tex 3502–3505) -/
def excOf (Md : AltModelSE rT Bad O T srcC H v Φ φ lc Ψ Ret hv κ)
    (hφ : Measurable φ) (hφ1 : ∫⁻ u, φ u = 1)
    (hr : 0 < rT) {ζ : ℝ} {εL : ℝ≥0∞} (t : Md.Thr hφ hφ1 hr ζ εL)
    (N j : ℕ) : Set (Z × D.𝒜) :=
  Md.Exc t.e N j ∪ t.SL j ×ˢ univ

theorem measurableSet_excOf (Md : AltModelSE rT Bad O T srcC H v Φ φ lc Ψ Ret hv κ)
    (hφ : Measurable φ) (hφ1 : ∫⁻ u, φ u = 1)
    (hr : 0 < rT) {ζ : ℝ} {εL : ℝ≥0∞} (t : Md.Thr hφ hφ1 hr ζ εL)
    (N j : ℕ) : MeasurableSet (Md.excOf hφ hφ1 hr t N j) :=
  (Md.hExc _ N j).union ((t.hSL j).prod MeasurableSet.univ)

/-- the mass of a set of sources in the hit experiment is at most its mass -/
theorem hitE_prod_univ_le (hκM : ∀ N j, IsMarkovKernel (κ N j)) {G : ℕ → ℕ → Set Z} (N j : ℕ)
    {A : Set Z} (hA : MeasurableSet A) : hitE ρ G v hv κ N j (A ×ˢ univ) ≤ ρ A := by
  have : IsMarkovKernel ((κ N j).comap (v N j) (hv N j)) := inferInstance
  unfold hitE
  rw [Measure.compProd_apply_prod hA MeasurableSet.univ]
  simp only [measure_univ, lintegral_one, Measure.restrict_apply_univ]
  exact Measure.restrict_apply_le _ _

/-- **the averaged mass of the exceptional pairs**: up to an arbitrarily small error it is at most
the loss `εL` of the estimates at the source (tex 3411–3413 and 3503–3505) -/
theorem excOf_mass (Md : AltModelSE rT Bad O T srcC H v Φ φ lc Ψ Ret hv κ)
    (hφ : Measurable φ) (hφ1 : ∫⁻ u, φ u = 1)
    (hr : 0 < rT) (hκM : ∀ N j, IsMarkovKernel (κ N j)) {ζ : ℝ} {εL : ℝ≥0∞}
    (t : Md.Thr hφ hφ1 hr ζ εL) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop,
      ∑ j ∈ (Finset.Icc 1 N).filter (fun j => D.j₀ ≤ j),
        hitE ρ (fun N j => H j ∩ Ret N j) v hv κ N j (Md.excOf hφ hφ1 hr t N j) ≤
          N * εL + ENNReal.ofReal (ε * N) := by
  intro ε hε
  filter_upwards [t.hmass ε hε, t.hSLm] with N h1 h2
  rw [add_comm]
  refine le_trans ?_ (add_le_add h1 h2)
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun j _ => (measure_union_le _ _).trans
    (add_le_add le_rfl (hitE_prod_univ_le hκM N j (t.hSL j)))

omit [FiniteDimensional ℝ Q] [MeasurableSpace Q] [BorelSpace Q] in
lemma dist_embed_le (ιQ : Q →L[ℝ] (Fin O.n → ℝ)) {C : ℝ} (hC : 1 ≤ C)
    (hιQ : ∀ q, ‖ιQ q‖ ≤ C * ‖q‖) (a b : ℝ × ℝ × Q) :
    dist ((a.1, a.2.1, ιQ a.2.2) : ℝ × ℝ × (Fin O.n → ℝ)) (b.1, b.2.1, ιQ b.2.2) ≤
      C * dist a b := by
  have h0 : dist a b ≤ C * dist a b := le_mul_of_one_le_left dist_nonneg hC
  have h1 : dist a.1 b.1 ≤ dist a b := by rw [Prod.dist_eq]; exact le_max_left _ _
  have h2 : dist a.2 b.2 ≤ dist a b := by rw [Prod.dist_eq]; exact le_max_right _ _
  have h3 : dist a.2.1 b.2.1 ≤ dist a.2 b.2 := by rw [Prod.dist_eq]; exact le_max_left _ _
  have h4 : dist a.2.2 b.2.2 ≤ dist a.2 b.2 := by rw [Prod.dist_eq]; exact le_max_right _ _
  rw [Prod.dist_eq, Prod.dist_eq]
  refine max_le (h1.trans h0) (max_le ((h3.trans h2).trans h0) ?_)
  rw [dist_eq_norm, ← map_sub]
  refine (hιQ _).trans (mul_le_mul_of_nonneg_left ?_ (zero_le_one.trans hC))
  rw [← dist_eq_norm]
  exact h4.trans h2

/-- **The cover of the displacements off the exceptional pairs** (the claim of tex 3406–3408,
with the paper's restriction to small errors): for every `ζ > 0`, on each fibre of the data
revealed in the patch the displacements of the failing retained pairs off `excOf ζ` are covered
by `M₀` balls of radius `ζ`. -/
theorem hcovE (Md : AltModelSE rT Bad O T srcC H v Φ φ lc Ψ Ret hv κ)
    (hφ : Measurable φ) (hφ1 : ∫⁻ u, φ u = 1)
    (hr : 0 < rT) {ζ : ℝ} {εL : ℝ≥0∞} (t : Md.Thr hφ hφ1 hr ζ εL) :
    ∀ N j (w : (ℤ × 𝒜p) × D.𝒜), ∃ S : Finset (ℝ × ℝ × (Fin O.n → ℝ)),
      S.card ≤ Md.M₀ hφ hφ1 hr ∧
      ∀ q, failQ O T H Φ Bad N j q → q ∉ Md.excOf hφ hφ1 hr t N j → wq v N j q = w →
        ∃ c ∈ S, dist (xiOf O srcC Md.ξ₂ N j q) c < ζ := by
  intro N j w
  have he := t.hwit
  have hcov := t.hcov
  obtain ⟨S, hS, hSc⟩ := hcov (Md.vOf w)
  classical
  refine ⟨S.image fun ξ => (ξ.1, ξ.2.1, Md.ιQ (Md.vOf w) ξ.2.2), Finset.card_image_le.trans hS,
    fun q hq hqe hqw => ?_⟩
  obtain ⟨x, hx, hxq⟩ := he N j q hq fun h => hqe (Or.inl h)
  rw [hqw] at hx hxq
  obtain ⟨ξ, hξ, hd⟩ := hSc x hx
  refine ⟨(ξ.1, ξ.2.1, Md.ιQ (Md.vOf w) ξ.2.2), Finset.mem_image_of_mem _ hξ, ?_⟩
  rw [← hxq]
  refine (dist_embed_le (Md.ιQ _) Md.hCι (Md.hιQ _) _ _).trans_lt ?_
  rwa [lt_div_iff₀ (one_pos.trans_le Md.hCι), mul_comm] at hd

variable [Nontrivial (D.𝒜 × D.Xs)]

/-- the alternatives of the model at the radius `ζ`, as an `AltInP` for the device `PhiX` (used by
the proofs only; see `altE`, `mem_altE`) -/
noncomputable def altInE (Md : AltModelSE rT Bad O T srcC H v Φ φ lc Ψ Ret hv κ)
    (hφ : Measurable φ) (hφ1 : ∫⁻ u, φ u = 1)
    (hr : 0 < rT) {ζ : ℝ} {εL : ℝ≥0∞} (t : Md.Thr hφ hφ1 hr ζ εL) :
    AltInP O T H v (PhiX Φ Bad (Md.excOf hφ hφ1 hr t) (pt₀ D) (pt₁ D)) {pt₁ D} where
  M₀ := Md.M₀ hφ hφ1 hr
  ζ := ζ
  Ξ₂ := ℝ
  srcC := srcC
  ξ₂ := Md.ξ₂
  hcov := fun N j w => by
    obtain ⟨S, hS, hSc⟩ := Md.hcovE hφ hφ1 hr t N j w
    exact ⟨S, hS, fun q hq hqw => hSc q ((failQ_PhiX (pt₀_ne_pt₁ D)).1 hq).1
      ((failQ_PhiX (pt₀_ne_pt₁ D)).1 hq).2 hqw⟩

/-- **The alternatives of the patch at the radius `ζ`**: for each of the `M₀ + 1` balls and each
value `w` of the data revealed in the patch, a finite set of cells; every failing retained pair off
the exceptional set has its cell in one of them, and every cell of an alternative has such a
witness with displacement in the ball (`mem_altE`). -/
noncomputable def altE (Md : AltModelSE rT Bad O T srcC H v Φ φ lc Ψ Ret hv κ)
    (hφ : Measurable φ) (hφ1 : ∫⁻ u, φ u = 1)
    (hr : 0 < rT) {ζ : ℝ} {εL : ℝ≥0∞} (t : Md.Thr hφ hφ1 hr ζ εL) {dP : ℕ}
    (cell : (N : ℕ) → ℕ → Z → (Fin (dP + 1) → Fin (N + 1))) (N j : ℕ) :
    Fin (Md.M₀ hφ hφ1 hr + 1) → (ℤ × 𝒜p) × D.𝒜 → Finset (Fin (dP + 1) → Fin (N + 1)) :=
  (Md.altInE hφ hφ1 hr t).alt cell N j

/-- the centres of the balls of the alternatives -/
noncomputable def ctrE (Md : AltModelSE rT Bad O T srcC H v Φ φ lc Ψ Ret hv κ)
    (hφ : Measurable φ) (hφ1 : ∫⁻ u, φ u = 1)
    (hr : 0 < rT) {ζ : ℝ} {εL : ℝ≥0∞} (t : Md.Thr hφ hφ1 hr ζ εL) {dP : ℕ}
    (cell : (N : ℕ) → ℕ → Z → (Fin (dP + 1) → Fin (N + 1))) (N j : ℕ) :
    Fin (Md.M₀ hφ hφ1 hr + 1) → (ℤ × 𝒜p) × D.𝒜 → ℝ × ℝ × (Fin O.n → ℝ) :=
  (Md.altInE hφ hφ1 hr t).ctr cell N j

/-- every cell of an alternative has a failing retained witness off the exceptional set, on the
data fibre, with displacement within `ζ` of the centre -/
theorem mem_altE (Md : AltModelSE rT Bad O T srcC H v Φ φ lc Ψ Ret hv κ)
    (hφ : Measurable φ) (hφ1 : ∫⁻ u, φ u = 1)
    (hr : 0 < rT) {ζ : ℝ} {εL : ℝ≥0∞} (t : Md.Thr hφ hφ1 hr ζ εL) {dP : ℕ}
    (cell : (N : ℕ) → ℕ → Z → (Fin (dP + 1) → Fin (N + 1))) (N j : ℕ)
    (i : Fin (Md.M₀ hφ hφ1 hr + 1)) (w : (ℤ × 𝒜p) × D.𝒜) (c : Fin (dP + 1) → Fin (N + 1))
    (hc : c ∈ Md.altE hφ hφ1 hr t cell N j i w) :
    ∃ q, failQ O T H Φ Bad N j q ∧ q ∉ Md.excOf hφ hφ1 hr t N j ∧ wq v N j q = w ∧
      cell N j q.1 = c ∧
      dist (xiOf O srcC Md.ξ₂ N j q) (Md.ctrE hφ hφ1 hr t cell N j i w) < ζ := by
  obtain ⟨q, hq, h1, h2, h3⟩ := (Md.altInE hφ hφ1 hr t).mem_alt cell N j i w c hc
  exact ⟨q, ((failQ_PhiX (pt₀_ne_pt₁ D)).1 hq).1, ((failQ_PhiX (pt₀_ne_pt₁ D)).1 hq).2, h1, h2,
    h3⟩

end AltModelSE

/-! ### Two checks of the model (rules of the project, degenerate cases)

A model exists only if some terminal centre is retained. A model exists in the case where all
failing retained pairs are exceptional and their averaged mass vanishes (no witness, `Wt = ∅`). The
second is a **degenerate** inhabitant: it shows that the structure does not bound the number of
displacement values of a data fibre, not that the paper's objects satisfy it. -/

section PkgE

variable (H : ℕ → Set Z) (v : ℕ → ℕ → Z → ℤ × 𝒜p) (dP : ℕ)
  (cell : (N : ℕ) → ℕ → Z → (Fin (dP + 1) → Fin (N + 1)))
  (Φ : ℕ → ℕ → Z × D.𝒜 → D.𝒜 × D.Xs) (Bad : Set (D.𝒜 × D.Xs))

/-- **The inputs of the test field of a patch, off an exceptional set** (the fields of
`DiscreteBuilder23.TestsInRP`, same classification and quotes, with two changes: the fields
`hbasis`, `hCΔ`, `hDw`, `hκ`, are asked at the failing retained pairs **off the exceptional set
`Exc`** (the bounds of Lemma 8.8 hold "on the retained bounds", at matched pairs with small
errors); and the alternatives `Alt` (with their number `M₀ + 1`, radius `ζ`, source coordinates
`srcC` and scalar coordinate `ξ₂`) are parameters. For a model `Md` they are `Md.altE`
(`AltModelSE.mem_altE`). -/
structure TestsInRE (Exc : ℕ → ℕ → Set (Z × D.𝒜)) (O : TestObj D) (T : TestPar)
    (srcC : ℕ → Z → Fin O.k → ℝ) (ξ₂ : ℕ → ℕ → Z × D.𝒜 → ℝ) (ζ : ℝ) (M₀ : ℕ)
    (Alt : (N : ℕ) → ℕ → Fin (M₀ + 1) → (ℤ × 𝒜p) × D.𝒜 →
      Finset (Fin (dP + 1) → Fin (N + 1)))
    (P : Sat8HH.VolPar) (gl : 𝒜p → D.𝒜) where
  c₀ : 𝒜p → Fin O.k → ℝ
  cw : 𝒜p → Fin (dP + 1) → Fin O.k → ℝ
  hcube : ∀ N j ω, ω ∈ H j → ω ∈ D.Hs j → ∃ t ∈ gridCell (N + 1) (cell N j ω),
    srcC j ω = c₀ (v N j ω).2 + ∑ i, t i • cw (v N j ω).2 i
  Cb : ℝ
  hCb : 0 < Cb
  hbasis : ∀ N j q, failQ O T H Φ Bad N j q → q ∉ Exc N j →
    ∀ c, eucl (O.F (D.ι j q.1).1 *ᵥ c) ≤ 1 →
    ∃ (a₀ : ℝ) (al : Fin (dP + 1) → ℝ),
      c = a₀ • c₀ (v N j q.1).2 + ∑ i, al i • cw (v N j q.1).2 i ∧ |a₀| + ∑ i, |al i| ≤ Cb
  CΔ : ℝ
  Cdw : ℝ
  Cyw : ℝ
  hCΔ : ∀ N j q, failQ O T H Φ Bad N j q → q ∉ Exc N j →
    ‖(xiOf O srcC ξ₂ N j q).2.2‖ ≤ CΔ
  hDw : ∀ N j q, failQ O T H Φ Bad N j q → q ∉ Exc N j → ∀ i,
    eucl (Real.exp (j : ℝ) • (O.Dm ((D.ι j q.1).1, q.2) *ᵥ cw (v N j q.1).2 i)) ≤ Cdw ∧
      |O.Ω (O.F (D.ι j q.1).1 *ᵥ cw (v N j q.1).2 i) (O.yr (D.ι j q.1).1)| ≤ Cyw
  Lκ : ℝ
  hκ : ∀ N j q, failQ O T H Φ Bad N j q → q ∉ Exc N j →
    0 < O.Ω (O.F (D.ι j q.1).1 *ᵥ srcC j q.1) (O.yr q.2) ∧
      |Real.log (O.Ω (O.F (D.ι j q.1).1 *ᵥ srcC j q.1) (O.yr q.2))| ≤ Lκ
  cΨ : ℝ
  hcΨ : 0 < cΨ
  hH : ∀ N j, P.N₀ ≤ N → D.j₀ ≤ j → ∀ i w, ¬ HOKw O T gl w →
    (Alt N j i w).Nonempty →
    ∃ (Bl : (Fin O.k → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin P.k')) (a : Fin O.g → ℝ), ‖a‖ ≤ T.B ∧
      (∀ c, cΨ * Real.exp (w.1.1 : ℝ) * eucl (O.Hm (gl w.1.2, w.2) *ᵥ c -
        O.Ω (O.F (gl w.1.2) *ᵥ c) (O.yr (gl w.1.2)) • (O.Cg (gl w.1.2) *ᵥ a)) ≤ ‖Bl c‖) ∧
      ∀ x ∈ remSet (Alt N j i w) (Bl (c₀ w.1.2)) (fun i => Bl (cw w.1.2 i)) P.κg,
        Sat8HH.VolTest P (Bl (c₀ w.1.2)) (fun i => Bl (cw w.1.2 i))
          (remSet (Alt N j i w) (Bl (c₀ w.1.2)) (fun i => Bl (cw w.1.2 i)) P.κg) x
  hR : ∀ N j, P.N₀ ≤ N → D.j₀ ≤ j → ∀ i w, T.top = true → ¬ O.ROK T (lw gl w) →
    (Alt N j i w).Nonempty →
    RowGeom O P.sR T.Brow T.τr ζ Lκ (N + 1) (dP + 1) (c₀ w.1.2) (cw w.1.2) (gl w.1.2) w.2
  hτ : 0 < T.τ
  hc : 0 < T.c
  hcr : 0 < T.cr
  hζ0 : 0 ≤ ζ
  hζ1 : ζ ≤ 1
  hB : CΔ + ζ ≤ T.B
  hσH : P.σ ≤ cΨ * Real.exp (-2) * (T.τ * T.c) / Cb
  hσΔ : P.σ ≤ T.τ * T.cr / Cb
  hκΔ : Real.sqrt O.n * ζ + ((dP + 1 : ℕ) : ℝ) * (Cdw + Cyw * (Real.sqrt O.n * (CΔ + ζ))) /
    ((P.N₀ + 1 : ℕ) : ℝ) ≤ P.κg

variable {H v dP cell Φ Bad}
variable {rT : ℝ} {O : TestObj D}
  {T : TestPar} {srcC : ℕ → Z → Fin O.k → ℝ} {Mc M : Type} [MeasurableSpace M] {w : ℕ}
  {φ : (Fin w → ℝ) → ℝ≥0∞} {lc : Mc → Measure M} {Ψ : Mc → (ℝ × ℝ × Q) × (Fin w → ℝ) → M}
  {Ret : ℕ → ℕ → Set Z} {hv : ∀ N j, Measurable (v N j)} {κ : ℕ → ℕ → Kernel (ℤ × 𝒜p) D.𝒜}

/-- the inputs `TestsInRP` for the device `PhiX`, from `TestsInRE` at the alternatives of a
model -/
def TestsInRE.toRP [Nontrivial (D.𝒜 × D.Xs)]
    (Md : AltModelSE rT Bad O T srcC H v Φ φ lc Ψ Ret hv κ) (hφ : Measurable φ)
    (hφ1 : ∫⁻ u, φ u = 1) (hr : 0 < rT) {ζ : ℝ} {εL : ℝ≥0∞}
    (t : Md.Thr hφ hφ1 hr ζ εL) {Pf : Sat8HH.VolPar} {gl : 𝒜p → D.𝒜}
    (In : TestsInRE H v dP cell Φ Bad (Md.excOf hφ hφ1 hr t) O T srcC Md.ξ₂ ζ
      (Md.M₀ hφ hφ1 hr) (Md.altE hφ hφ1 hr t cell) Pf gl) :
    TestsInRP H v dP cell (PhiX Φ Bad (Md.excOf hφ hφ1 hr t) (pt₀ D) (pt₁ D)) {pt₁ D} O T
      (Md.altInE hφ hφ1 hr t) (Pf.toFc O.n) gl where
  c₀ := In.c₀
  cw := In.cw
  hcube := In.hcube
  Cb := In.Cb
  hCb := In.hCb
  hbasis := fun N j q hq => In.hbasis N j q ((failQ_PhiX (pt₀_ne_pt₁ D)).1 hq).1
    ((failQ_PhiX (pt₀_ne_pt₁ D)).1 hq).2
  ιΔ := Sat8HH.ιΔ Pf.k' O.n
  CΔ := In.CΔ
  Cdw := In.Cdw
  Cyw := In.Cyw
  hCΔ := fun N j q hq => In.hCΔ N j q ((failQ_PhiX (pt₀_ne_pt₁ D)).1 hq).1
    ((failQ_PhiX (pt₀_ne_pt₁ D)).1 hq).2
  hDw := fun N j q hq => In.hDw N j q ((failQ_PhiX (pt₀_ne_pt₁ D)).1 hq).1
    ((failQ_PhiX (pt₀_ne_pt₁ D)).1 hq).2
  Lκ := In.Lκ
  hκ := fun N j q hq => In.hκ N j q ((failQ_PhiX (pt₀_ne_pt₁ D)).1 hq).1
    ((failQ_PhiX (pt₀_ne_pt₁ D)).1 hq).2
  cΨ := In.cΨ
  hcΨ := In.hcΨ
  hH := fun N j hN hj i w hw hne => by
    obtain ⟨B, a, ha, hle, hx⟩ := In.hH N j hN hj i w hw hne
    have hrem := Sat8HH.remSet_inlL (n := O.n) (Md.altE hφ hφ1 hr t cell N j i w)
      (B (In.c₀ w.1.2)) (fun i => B (In.cw w.1.2 i)) Pf.κg
    refine ⟨Sat8HH.inlL Pf.k' O.n ∘ₗ B, a, ha,
      fun c => (hle c).trans_eq (Sat8HH.norm_inlL _).symm, fun x hxr => ?_⟩
    obtain ⟨Tq, h1, h2⟩ := (hx x (hrem ▸ hxr)).exists_op O.n
    exact ⟨Tq, h1, fun s hs hxs => h2 s hs (hrem ▸ hxs)⟩
  hR := In.hR
  hτ := In.hτ
  hc := In.hc
  hcr := In.hcr
  hζ0 := In.hζ0
  hζ1 := In.hζ1
  hB := In.hB
  hσH := In.hσH
  hσΔ := In.hσΔ
  hκΔ := In.hκΔ

variable (H v dP cell Φ Bad)

/-- **A package of one patch at the radius `ζ`**: the numbers `V` of the strip count (D; the strip
parameters `Pf` on the test space are built from them, `Sat8HH.VolPar.toFc`) and the test inputs
`TestsInRE` for the alternatives `Md.altE` of the model at the radius `ζ`, off the exceptional set
`Md.excOf` of the admissible threshold `t` named for `ζ` (`AltModelSE.Thr`). -/
structure PkgLE (rT : ℝ) (O : TestObj D) (T : TestPar)
    (srcC : ℕ → Z → Fin O.k → ℝ) {Mc M : Type} [MeasurableSpace M] {w : ℕ}
    (φ : (Fin w → ℝ) → ℝ≥0∞) (lc : Mc → Measure M) (Ψ : Mc → (ℝ × ℝ × Q) × (Fin w → ℝ) → M)
    (hφ : Measurable φ) (hφ1 : ∫⁻ u, φ u = 1)
    (hr : 0 < rT) (Ret : ℕ → ℕ → Set Z)
    (hv : ∀ N j, Measurable (v N j)) (κ : ℕ → ℕ → Kernel (ℤ × 𝒜p) D.𝒜)
    [Nontrivial (D.𝒜 × D.Xs)]
    (Md : AltModelSE rT Bad O T srcC H v Φ φ lc Ψ Ret hv κ) {ζ : ℝ} {εL : ℝ≥0∞}
    (t : Md.Thr hφ hφ1 hr ζ εL)
    (gl : 𝒜p → D.𝒜) where
  V : Sat8HH.VolPar
  In : TestsInRE H v dP cell Φ Bad (Md.excOf hφ hφ1 hr t) O T srcC Md.ξ₂ ζ
    (Md.M₀ hφ hφ1 hr) (Md.altE hφ hφ1 hr t cell) V gl

/-- the strip parameters of a package on its test space (`Sat8HH.VolPar.toFc`) -/
noncomputable def PkgLE.Pf {rT : ℝ} {O : TestObj D} {T : TestPar}
    {srcC : ℕ → Z → Fin O.k → ℝ} {Mc M : Type} [MeasurableSpace M] {w : ℕ}
    {φ : (Fin w → ℝ) → ℝ≥0∞} {lc : Mc → Measure M} {Ψ : Mc → (ℝ × ℝ × Q) × (Fin w → ℝ) → M}
    {hφ : Measurable φ} {hφ1 : ∫⁻ u, φ u = 1}
    {hr : 0 < rT} {Ret : ℕ → ℕ → Set Z}
    {hv : ∀ N j, Measurable (v N j)} {κ : ℕ → ℕ → Kernel (ℤ × 𝒜p) D.𝒜}
    [Nontrivial (D.𝒜 × D.Xs)]
    {Md : AltModelSE rT Bad O T srcC H v Φ φ lc Ψ Ret hv κ} {ζ : ℝ} {εL : ℝ≥0∞}
    {t : Md.Thr hφ hφ1 hr ζ εL} {gl : 𝒜p → D.𝒜}
    (pk : PkgLE H v dP cell Φ Bad rT O T srcC φ lc Ψ hφ hφ1 hr Ret hv κ Md t gl) : FcPar :=
  pk.V.toFc O.n

/-- **The packages of one patch for a displacement model `Md`, in the paper's order of choices**
(the second half of `DiscFcInputsLSzE`): for every large `u`, every sufficiently small `ζ`, a
threshold of the errors named by the prover, and for every large `N₀` a package with the strip
bounds. `M, c` are fixed before `u`, and `u` is chosen after the share `ε_F` (`exists_shareE`:
"Choose the compact sets first, then `u`, then `N`", tex 3576–3577) -/
def PkgAt (rT : ℝ) (O : TestObj D) (T : TestPar)
    (srcC : ℕ → Z → Fin O.k → ℝ) {Mc M : Type} [MeasurableSpace M] {w : ℕ}
    (φ : (Fin w → ℝ) → ℝ≥0∞) (lc : Mc → Measure M) (Ψ : Mc → (ℝ × ℝ × Q) × (Fin w → ℝ) → M)
    (hφ : Measurable φ) (hφ1 : ∫⁻ u, φ u = 1)
    (hr : 0 < rT) (Ret : ℕ → ℕ → Set Z)
    (hv : ∀ N j, Measurable (v N j)) (κ : ℕ → ℕ → Kernel (ℤ × 𝒜p) D.𝒜)
    [Nontrivial (D.𝒜 × D.Xs)]
    (Md : AltModelSE rT Bad O T srcC H v Φ φ lc Ψ Ret hv κ) (gl : 𝒜p → D.𝒜) : Prop :=
  ∃ (σ₀ M c Cs : ℝ), 0 < σ₀ ∧ 0 < c ∧
    ∀ᶠ u : ℕ in atTop, ∀ᶠ ζ in 𝓝[>] (0 : ℝ),
      ∃ t : Md.Thr hφ hφ1 hr ζ (ENNReal.ofReal (M * Real.exp (-(c * u)))), ∀ᶠ N₀ : ℕ in atTop,
      ∃ pk : PkgLE H v dP cell Φ Bad rT O T srcC φ lc Ψ hφ hφ1 hr Ret hv κ Md t gl,
      σ₀ ≤ pk.Pf.σ ∧ pk.Pf.κg ≤ Real.exp (-(u : ℝ)) ∧ 0 ≤ pk.Pf.δg ∧
      (pk.Pf.mg : ℝ) * pk.Pf.hg * pk.Pf.δg ≤ M * Real.exp (-(c * u)) ∧
      0 ≤ pk.Pf.sR ∧ pk.Pf.sR ≤ Cs * (ζ + 1 / ((N₀ : ℝ) + 1))

/-- **The inputs of Lemma 8.8 on one patch at a fixed retention, in the paper's order of choices
and with the paper's exceptional sets**: a displacement model `Md` of the patch first
(`AltModelSE`: so the number `M₀` of displacement values is fixed before the tolerances, and for
each error threshold the violating pairs have vanishing averaged mass), then for every large `u`,
every sufficiently small `ζ > 0` ("Set `ζ = e^{-(D_1+2)u}`", tex 3501) **a threshold of the errors
named by the prover** (`t : Md.Thr … ζ`: "The threshold may depend on `ζ`", tex 3411; it is chosen
after `u` and `ζ` and before `N₀`), and for every large `N₀` a package `PkgLE` at the radius `ζ`
and at this threshold, with the strip bounds ("Choose the compact sets first, then `u`, then `N`",
tex 3578). -/
def DiscFcInputsLSzE (rT : ℝ) (O : TestObj D) (T : TestPar)
    (srcC : ℕ → Z → Fin O.k → ℝ) {Mc M : Type} [MeasurableSpace M] {w : ℕ}
    (φ : (Fin w → ℝ) → ℝ≥0∞) (lc : Mc → Measure M) (Ψ : Mc → (ℝ × ℝ × Q) × (Fin w → ℝ) → M)
    (hφ : Measurable φ) (hφ1 : ∫⁻ u, φ u = 1)
    (hr : 0 < rT) (Ret : ℕ → ℕ → Set Z)
    (hv : ∀ N j, Measurable (v N j)) (κ : ℕ → ℕ → Kernel (ℤ × 𝒜p) D.𝒜)
    [Nontrivial (D.𝒜 × D.Xs)] (gl : 𝒜p → D.𝒜) : Prop :=
  ∃ Md : AltModelSE rT Bad O T srcC H v Φ φ lc Ψ Ret hv κ,
    PkgAt H v dP cell Φ Bad rT O T srcC φ lc Ψ hφ hφ1 hr Ret hv κ Md gl

variable {H v dP cell Φ Bad}

/-- **Lemma 8.8 on one patch: averaged failure mass at most `ε_F`**. For every positive finite
share `ε_F` there are measurable sets `Exc N j` of pairs whose averaged mass in the hit experiment
of the patch on the retained sources is at most `ε_F / 2` for all large `N`, and a forecast of the
patch for the failing retained pairs **off `Exc`** (success set `testSucD ∪ Exc ∪ Φ⁻¹Bad ∪ H_sᶜ`)
whose test field holds and whose proportion bound satisfies `(M₀ + 1) s_F ≤ ε_F / 2`. `M₀` is the
bound of the model's lists, fixed before the tolerances; then `u`, `ζ`, `N₀` are chosen by
`exists_pkg_small_z`, and `Exc` is the exceptional set of the threshold named by the prover of `h`
for this `ζ` (`AltModelSE.Thr`). Hypotheses besides the packages: `hF`, `hsec`, `hgl`, `hmW`, and
the measurability of the objects of the patch (D: "Denote by `𝒜` the standard Borel space of plaque
data", tex 2894), from which the witnessed data values are null measurable
(`Sat8OrigStrip.nullMeasurableSet_image_of_standardBorel`). -/
theorem exists_shareE [Nontrivial (D.𝒜 × D.Xs)] [StandardBorelSpace Z] [StandardBorelSpace 𝒜p]
    (hκM : ∀ N j, IsMarkovKernel (κ N j))
    {hφ : Measurable φ} {hφ1 : ∫⁻ u, φ u = 1}
    {hr : 0 < rT} {gl : 𝒜p → D.𝒜}
    (h : DiscFcInputsLSzE H v dP cell Φ Bad rT O T srcC φ lc Ψ hφ hφ1 hr Ret hv κ gl)
    (hF : ∀ j ω, ω ∈ D.Hs j → ∀ c, O.F (D.ι j ω).1 *ᵥ c = 0 → c = 0)
    (hsec : ∀ j ω, ω ∈ D.Hs j → O.Ω (O.F (D.ι j ω).1 *ᵥ srcC j ω) (O.yr (D.ι j ω).1) = 1)
    (hgl : ∀ N j ω, ω ∈ H j → gl (v N j ω).2 = (D.ι j ω).1)
    (hmW : ∀ N j ω, ω ∈ H j → 0 ≤ W j ω - (v N j ω).1 ∧ W j ω - (v N j ω).1 < 2)
    (hΦ : ∀ N j, Measurable (Φ N j)) (hBad : MeasurableSet Bad) (hHm : ∀ j, MeasurableSet (H j))
    (hcellm : ∀ N j, Measurable (cell N j))
    {εF : ℝ≥0∞} (hεF : 0 < εF) (hεF' : εF ≠ ⊤) :
    ∃ Exc : ℕ → ℕ → Set (Z × D.𝒜), (∀ N j, MeasurableSet (Exc N j)) ∧
      (∀ᶠ N : ℕ in atTop,
        ∑ j ∈ (Finset.Icc 1 N).filter (fun j => D.j₀ ≤ j),
          hitE ρ (fun N j => H j ∩ Ret N j) v hv κ N j (Exc N j) ≤ N * (εF / 2)) ∧
      ∃ F : PatchForecast ρ (fun _ j => H j) v hv κ dP cell
        (fun N j => testSucD O T N j ∪ Exc N j ∪ Φ N j ⁻¹' Bad ∪ (D.Hs j)ᶜ ×ˢ univ) D.j₀,
        F.Tests ∧ ((F.M₀ : ℝ≥0∞) + 1) * F.sF ≤ εF / 2 := by
  obtain ⟨Md, σ₀, M, c, Cs, hσ₀, hc, inp⟩ := h
  set M₀ : ℕ := Md.M₀ hφ hφ1 hr with hM₀
  let Pk := Σ t : (Σ ζ : ℝ × ℝ≥0∞, Md.Thr hφ hφ1 hr ζ.1 ζ.2),
    PkgLE H v dP cell Φ Bad rT O T srcC φ lc Ψ hφ hφ1 hr Ret hv κ Md t.2 gl
  have hεF4 : 0 < εF / 4 := ENNReal.div_pos hεF.ne' (by norm_num)
  have hloss : ∀ᶠ u : ℕ in atTop, ENNReal.ofReal (M * Real.exp (-(c * u))) ≤ εF / 4 := by
    have he : Tendsto (fun u : ℕ => M * Real.exp (-(c * u))) atTop (𝓝 (M * 0)) :=
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp
        (Tendsto.const_mul_atTop hc tendsto_natCast_atTop_atTop)).const_mul M
    have he' := (ENNReal.continuous_ofReal.tendsto _).comp he
    rw [mul_zero, ENNReal.ofReal_zero] at he'
    exact (he'.eventually_lt_const hεF4).mono fun u hu => hu.le
  have inp' : ∀ᶠ u : ℕ in atTop, ∀ᶠ ζ in 𝓝[>] (0 : ℝ), ∀ᶠ N₀ : ℕ in atTop,
      ∃ pk : Pk, pk.1.1.2 ≤ εF / 4 ∧
      σ₀ ≤ pk.2.Pf.σ ∧ pk.2.Pf.κg ≤ Real.exp (-(u : ℝ)) ∧ 0 ≤ pk.2.Pf.δg ∧
      (pk.2.Pf.mg : ℝ) * pk.2.Pf.hg * pk.2.Pf.δg ≤ M * Real.exp (-(c * u)) ∧
      0 ≤ pk.2.Pf.sR ∧ pk.2.Pf.sR ≤ Cs * (ζ + 1 / ((N₀ : ℝ) + 1)) := by
    refine (inp.and hloss).mono fun u hu => ?_
    obtain ⟨hu, hul⟩ := hu
    filter_upwards [hu] with ζ hζ
    obtain ⟨t, ht⟩ := hζ
    refine ht.mono fun N₀ hN => ?_
    obtain ⟨pk, hpk⟩ := hN
    exact ⟨⟨⟨(ζ, _), t⟩, pk⟩, hul, hpk⟩
  have hM : (0 : ℝ) < M₀ + 1 := by positivity
  have hεF2 : εF / 2 ≠ ⊤ := ENNReal.div_ne_top hεF' (by norm_num)
  have hε : 0 < (εF / 2).toReal / (M₀ + 1) :=
    div_pos (ENNReal.toReal_pos (ENNReal.div_pos hεF.ne' (by norm_num)).ne' hεF2) hM
  obtain ⟨pk, hpkL, hδ0, hs0, hle⟩ := DiscreteRepair.exists_pkg_small_z
    (fun pk : Pk => pk.2.Pf.σ) (fun pk => pk.2.Pf.κg) (fun pk => pk.2.Pf.δg)
    (fun pk => pk.2.Pf.hg) (fun pk => pk.2.Pf.sR) (fun pk => pk.2.Pf.mg)
    (fun pk : Pk => pk.1.1.2 ≤ εF / 4)
    (Cp := 4 * ((dP + 1 : ℕ) : ℝ) + 4) (by positivity) hσ₀ hc (fun pk => pk.2.Pf.hσ) inp' _ hε
  have h01 := pt₀_ne_pt₁ D
  have hsuc : sucQ O T (PhiX Φ Bad (Md.excOf hφ hφ1 hr pk.1.2) (pt₀ D) (pt₁ D)) {pt₁ D} =
      fun N j => testSucD O T N j ∪ Md.excOf hφ hφ1 hr pk.1.2 N j ∪ Φ N j ⁻¹' Bad ∪
        (D.Hs j)ᶜ ×ˢ univ := by
    funext N j
    exact sucQ_PhiX h01 N j
  have hnm' : ∀ N j c, NullMeasurableSet (wq v N j ''
      ((sucQ O T (PhiX Φ Bad (Md.excOf hφ hφ1 hr pk.1.2) (pt₀ D) (pt₁ D)) {pt₁ D} N j)ᶜ ∩
        (H j ×ˢ univ) ∩ (fun q : Z × D.𝒜 => cell N j q.1) ⁻¹' {c}))
      ((hitE ρ (fun _ j => H j) v hv κ N j).map (wq v N j)) := by
    intro N j c
    refine Sat8OrigStrip.nullMeasurableSet_image_of_standardBorel (measurable_wq hv N j) ?_ _
    exact ((measurableSet_sucQ O T (measurable_PhiX hΦ hBad
      (fun N j => Md.measurableSet_excOf hφ hφ1 hr pk.1.2 N j) _ _) (measurableSet_singleton _)
      N j).compl.inter ((hHm j).prod MeasurableSet.univ)).inter
      (((hcellm N j).comp measurable_fst) (measurableSet_singleton c))
  have In := (pk.2.In.toRP Md hφ hφ1 hr pk.1.2).toTestsInP
    (fun N j q hq => hF j q.1 hq.2.1) hsec
  refine ⟨Md.excOf hφ hφ1 hr pk.1.2, fun N j => Md.measurableSet_excOf hφ hφ1 hr pk.1.2 N j,
    ?_, ?_⟩
  · have hεF4' : εF / 4 ≠ ⊤ := ENNReal.div_ne_top hεF' (by norm_num)
    filter_upwards [Md.excOf_mass hφ hφ1 hr hκM pk.1.2 (εF / 4).toReal
      (ENNReal.toReal_pos hεF4.ne' hεF4')] with N hN
    refine hN.trans ?_
    rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hεF4',
      ENNReal.ofReal_natCast, mul_comm (εF / 4), ← mul_add]
    refine mul_le_mul_right ((add_le_add hpkL le_rfl).trans_eq ?_) _
    have h4 : εF / 4 = εF / 2 / 2 := by
      rw [ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul, ← mul_assoc,
        ← ENNReal.mul_inv (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top)]
      norm_num
    rw [h4, ENNReal.add_halves]
  refine exists_forecast_congr hsuc
    (forecastP H v dP cell (PhiX Φ Bad (Md.excOf hφ hφ1 hr pk.1.2) (pt₀ D) (pt₁ D)) {pt₁ D}
      O T (Md.altInE hφ hφ1 hr pk.1.2) pk.2.Pf hv κ hnm')
    (forecastP_tests In hgl hmW hv κ hnm') ?_
  have hsF := (forecastP_sF_le (Md.altInE hφ hφ1 hr pk.1.2) pk.2.Pf hv κ hnm' hδ0
    hs0).trans (ENNReal.ofReal_le_ofReal hle)
  have hA : (forecastP H v dP cell (PhiX Φ Bad (Md.excOf hφ hφ1 hr pk.1.2) (pt₀ D) (pt₁ D))
      {pt₁ D} O T (Md.altInE hφ hφ1 hr pk.1.2) pk.2.Pf hv κ hnm').M₀ = M₀ := rfl
  rw [hA]
  calc ((M₀ : ℝ≥0∞) + 1) * (forecastP H v dP cell
        (PhiX Φ Bad (Md.excOf hφ hφ1 hr pk.1.2) (pt₀ D) (pt₁ D)) {pt₁ D} O T
        (Md.altInE hφ hφ1 hr pk.1.2) pk.2.Pf hv κ hnm').sF
      ≤ (M₀ + 1 : ℝ≥0∞) * ENNReal.ofReal ((εF / 2).toReal / (M₀ + 1)) := by
        gcongr
    _ = εF / 2 := by
        rw [show (M₀ + 1 : ℝ≥0∞) = ENNReal.ofReal ((M₀ : ℝ) + 1) by
          rw [ENNReal.ofReal_add (Nat.cast_nonneg _) zero_le_one, ENNReal.ofReal_natCast,
            ENNReal.ofReal_one]]
        rw [← ENNReal.ofReal_mul hM.le, mul_div_cancel₀ _ hM.ne', ENNReal.ofReal_toReal hεF2]

end PkgE

end Exc

/-! ## 3. The averaged loss with exceptional sets of vanishing mass (F1) -/

section Account

open DiscreteLoss PatchCharts

variable {X : Type*} [MeasurableSpace X]

private lemma ofReal_mul_one_sub_le {u : ℝ} (hu0 : 0 ≤ u) {a a' e : ℝ≥0∞} (hat : a ≠ ⊤)
    (het : e ≠ ⊤) (hle : a' ≤ a + e) :
    ENNReal.ofReal (u * (1 - a.toReal)) ≤
      ENNReal.ofReal (u * (1 - a'.toReal)) + ENNReal.ofReal u * e := by
  have hr : a'.toReal ≤ a.toReal + e.toReal := by
    rw [← ENNReal.toReal_add hat het]
    exact ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hat, het⟩) hle
  have h1 : u * (1 - a.toReal) ≤ u * (1 - a'.toReal) + u * e.toReal := by
    nlinarith [mul_nonneg hu0 (sub_nonneg.2 hr)]
  calc ENNReal.ofReal (u * (1 - a.toReal))
      ≤ ENNReal.ofReal (u * (1 - a'.toReal) + u * e.toReal) := ENNReal.ofReal_le_ofReal h1
    _ ≤ ENNReal.ofReal (u * (1 - a'.toReal)) + ENNReal.ofReal (u * e.toReal) :=
        ENNReal.ofReal_add_le
    _ = ENNReal.ofReal (u * (1 - a'.toReal)) + ENNReal.ofReal u * e := by
        congr 1
        rw [ENNReal.ofReal_mul hu0, ENNReal.ofReal_toReal het]

/-- **Enlarging the success set by an exceptional set costs its experiment mass**: if
`Suc' ⊆ Suc ∪ Exc`, the failure mass `∫_E u (1 - q)` for the success set `Suc` is at most the
failure mass for `Suc'` plus the mass of `Exc` in the experiment ("Further restrictions of the
joint measure have density at most one.  Such losses are charged to the joint experiment",
tex 2919–2921). -/
theorem fail_lintegral_le_add_exc {Pt 𝒱 : Type*} [MeasurableSpace Pt] [MeasurableSpace 𝒱]
    (ρ : Measure X) [SFinite ρ] (E : Set X) {u : X → ℝ} (hu : Measurable u)
    (hu01 : ∀ ω, u ω ∈ Icc (0 : ℝ) 1) (v : X → 𝒱) (hv : Measurable v) (κ : Kernel 𝒱 Pt)
    [IsMarkovKernel κ] {Suc Suc' Exc : Set (X × Pt)} (hExc : MeasurableSet Exc)
    (hsub : Suc' ⊆ Suc ∪ Exc) :
    ∫⁻ ω in E, ENNReal.ofReal (u ω * (1 - (κ (v ω) (Prod.mk ω ⁻¹' Suc)).toReal)) ∂ρ ≤
      ∫⁻ ω in E, ENNReal.ofReal (u ω * (1 - (κ (v ω) (Prod.mk ω ⁻¹' Suc')).toReal)) ∂ρ +
        experiment ρ u v hv κ Exc := by
  have hpt : ∀ ω, ENNReal.ofReal (u ω * (1 - (κ (v ω) (Prod.mk ω ⁻¹' Suc)).toReal)) ≤
      ENNReal.ofReal (u ω * (1 - (κ (v ω) (Prod.mk ω ⁻¹' Suc')).toReal)) +
        ENNReal.ofReal (u ω) * κ (v ω) (Prod.mk ω ⁻¹' Exc) := fun ω =>
    ofReal_mul_one_sub_le (hu01 ω).1 (measure_ne_top _ _) (measure_ne_top _ _) (by
      refine (measure_mono (Set.preimage_mono hsub)).trans ?_
      rw [Set.preimage_union]
      exact measure_union_le _ _)
  have hmE : Measurable fun ω => κ (v ω) (Prod.mk ω ⁻¹' Exc) :=
    Kernel.measurable_kernel_prodMk_left (κ := κ.comap v hv) hExc
  have hmu : Measurable fun ω => ENNReal.ofReal (u ω) := ENNReal.measurable_ofReal.comp hu
  calc ∫⁻ ω in E, ENNReal.ofReal (u ω * (1 - (κ (v ω) (Prod.mk ω ⁻¹' Suc)).toReal)) ∂ρ
      ≤ ∫⁻ ω in E, (ENNReal.ofReal (u ω * (1 - (κ (v ω) (Prod.mk ω ⁻¹' Suc')).toReal)) +
          ENNReal.ofReal (u ω) * κ (v ω) (Prod.mk ω ⁻¹' Exc)) ∂ρ := lintegral_mono hpt
    _ = ∫⁻ ω in E, ENNReal.ofReal (u ω * (1 - (κ (v ω) (Prod.mk ω ⁻¹' Suc')).toReal)) ∂ρ +
          ∫⁻ ω in E, ENNReal.ofReal (u ω) * κ (v ω) (Prod.mk ω ⁻¹' Exc) ∂ρ :=
        lintegral_add_right _ (hmu.mul hmE)
    _ ≤ ∫⁻ ω in E, ENNReal.ofReal (u ω * (1 - (κ (v ω) (Prod.mk ω ⁻¹' Suc')).toReal)) ∂ρ +
          experiment ρ u v hv κ Exc := by
        gcongr
        rw [experiment_apply ρ hu v hv κ hExc]
        exact setLIntegral_le_lintegral _ _

/-- **The patch experiments with exceptional sets, combined** (a `PatchCharts.PatchCore`; Lemma
8.8 "Returning to the experiment", tex 3566–3578). Each patch `i` has an experiment `P i`
(`PatchVisit`) whose success set is contained in the success set `Suc i` of the skeleton enlarged
by an exceptional set `Exc i` (`hsub`), and the averaged experiment mass of `Exc i` at late visits
is at most `εexc i` for large `N` (`hexc`: the losses `O(e^{-cu})` of the estimates at the source,
tex 3503–3505, and `o_N(1)`, tex 3412–3413, 3573). The failure mass of the patch at one visit is
then `C_dom ρ_j(Bad) + e_j + exc_j + (M₀ + 1) s_F` (`fail_lintegral_le_add_exc`,
`PatchVisit.visit_le`), and its averaged part is eventually `≤ C_dom ε_cpt + εexc` per visit up to
an arbitrarily small error (`PatchVisit.eventually_sum_le`, `hexc`). `hsel`, `hs_ge`, `εsrc`,
`hsrc`, `hbud`: the shares of the losses. -/
noncomputable def patchCoreOfExc {ρ : Measure X} [IsFiniteMeasure ρ] (hρ1 : ρ univ ≤ 1)
    {E : Set X} {s : ℕ → ℕ → X → ℝ} {bud : ℝ} {K j₀ N₀ : ℕ} (P : Fin K → PatchVisit ρ j₀ N₀)
    (hsel : ∀ N j ω, ∑ i, (P i).u N j ω ≤ 1)
    (Suc Exc : ∀ i, ℕ → ℕ → Set (X × (P i).Pt))
    (hSuc : ∀ i N j, MeasurableSet (Suc i N j)) (hExc : ∀ i N j, MeasurableSet (Exc i N j))
    (hsub : ∀ i N j, (P i).Suc N j ⊆ Suc i N j ∪ Exc i N j)
    (hs_ge : ∀ N j, ∀ ω ∈ E, ∑ i, (P i).u N j ω *
      ((P i).κ N j ((P i).v N j ω) (Prod.mk ω ⁻¹' Suc i N j)).toReal ≤ s N j ω)
    (εexc : Fin K → ℝ≥0∞) (hexc : ∀ i, ∀ᶠ N : ℕ in atTop,
      ∑ j ∈ (Finset.Icc 1 N).filter (fun j => j₀ ≤ j),
        experiment ρ ((P i).u N j) ((P i).v N j) ((P i).hv N j) ((P i).κ N j) (Exc i N j) ≤
          N * εexc i)
    (εsrc : ℝ≥0∞)
    (hsrc : ∀ᶠ N : ℕ in atTop, ∑ j ∈ (Finset.Icc 1 N).filter (fun j => j₀ ≤ j),
      ∫⁻ ω in E, ENNReal.ofReal (1 - ∑ i, (P i).u N j ω) ∂ρ ≤ N * εsrc)
    (hbud : εsrc + ∑ i, ((P i).Cdom * (P i).εcpt + εexc i + ((P i).M₀ + 1) * (P i).sF) <
      ENNReal.ofReal bud) :
    PatchCore ρ E s bud where
  K := K
  u := fun i => (P i).u
  hu := fun i => (P i).hu
  hu0 := fun i N j ω => ((P i).hu01 N j ω).1
  hsel := hsel
  q := fun i N j ω => ((P i).κ N j ((P i).v N j ω) (Prod.mk ω ⁻¹' Suc i N j)).toReal
  hq := fun i N j => (Kernel.measurable_kernel_prodMk_left
    (κ := ((P i).κ N j).comap ((P i).v N j) ((P i).hv N j)) (hSuc i N j)).ennreal_toReal
  hq1 := fun i N j ω =>
    ENNReal.toReal_le_of_le_ofReal zero_le_one (by rw [ENNReal.ofReal_one]; exact prob_le_one)
  hs_ge := hs_ge
  j₀ := j₀
  N₀ := N₀
  x := fun i N j => (P i).Cdom * ρ.map ((P i).τ j) (P i).Bad + (P i).eTV N j +
    experiment ρ ((P i).u N j) ((P i).v N j) ((P i).hv N j) ((P i).κ N j) (Exc i N j)
  c := fun i => ((P i).M₀ + 1) * (P i).sF
  hvisit := fun i N j hN hj => by
    refine (fail_lintegral_le_add_exc ρ E ((P i).hu N j) ((P i).hu01 N j) ((P i).v N j)
      ((P i).hv N j) ((P i).κ N j) (hExc i N j) (hsub i N j)).trans ?_
    refine (add_le_add ((P i).visit_le hρ1 E hN hj) le_rfl).trans (le_of_eq ?_)
    ring
  ex := fun i => (P i).Cdom * (P i).εcpt + εexc i
  hx := fun i ε hε => by
    filter_upwards [(P i).eventually_sum_le hε, hexc i] with N h1 h2
    rw [Finset.sum_add_distrib]
    refine (add_le_add h1 h2).trans (le_of_eq ?_)
    ring
  εsrc := εsrc
  hsrc := hsrc
  hbud := hbud

end Account

/-! ## 4. The plane data at `k = 2n` from row frames depending on the ergodic label (F4) -/

section RowLab

open ExperimentCore StratumDisc DiscreteAssembly StageTestsV4 StageIncV3

variable {K : DiscreteConstants} {p₀ : ℝ}

/-- **The plane data of one finite list at `k = 2n` from the row test** (`rowPlane_core` in the
dimensions of the skeleton; for one list `T` of candidates and one partner `a`, with all hypotheses
asked only at the members of the list). -/
theorem planeData_list_of_rowtest (S : Skeleton K p₀) (h : ℕ) (γ : ℝ) {s : ℕ}
    (hm : K.m = s + 1) (Sf : Matrix (Fin K.d) (Fin s) ℝ) (hSf : Sf.transpose * Sf = 1)
    (Q₀ : Matrix (Fin K.d) (Fin K.m) ℝ) (hQ₀ : Q₀.transpose * Q₀ = 1)
    (yP : S.Pt → Fin K.d → ℝ) (N j : ℕ) (T : Finset S.X) (a : S.Pt)
    (hrow : ∀ ω ∈ T, ∃ (t : ℝ) (c : Fin s → ℝ),
      eucl (yP a - t • S.y N j ω - Sf *ᵥ c) ≤ Real.exp (-(6 * h)))
    (φ : S.X → (Fin K.d → ℝ) →ₗ[ℝ] ℝ) {Cx κ₀ d₀ Cn Crad : ℝ}
    (hφy : ∀ ω ∈ T, φ ω (S.y N j ω) = 1) (hφS : ∀ ω ∈ T, ∀ c, φ ω (Sf *ᵥ c) = 0)
    (hCx : 0 ≤ Cx) (hφb : ∀ ω ∈ T, ∀ u, |φ ω u| ≤ Cx * eucl u)
    (hκ : ∀ ω ∈ T, κ₀ ≤ φ ω (yP a)) (hd₀ : 0 < d₀)
    (htrP : T.Nonempty → d₀ ≤ eucl (yP a - Sf *ᵥ (Sf.transpose *ᵥ yP a)))
    (htr : ∀ ω ∈ T, d₀ ≤ eucl (S.y N j ω - Sf *ᵥ (Sf.transpose *ᵥ S.y N j ω)))
    (hCn : 0 ≤ Cn)
    (hA : ∀ ω ∈ T, ∀ v : Fin K.d → ℝ,
      nsq (S.A (S.out N j (j + h) ω) *ᵥ v) ≤ (Cn * Real.exp h) ^ 2 * nsq v)
    (hAi : ∀ ω ∈ T, ∀ v : Fin K.d → ℝ,
      nsq v ≤ (Cn * Real.exp h) ^ 2 * nsq (S.A (S.out N j (j + h) ω) *ᵥ v))
    (hfix : ∀ ω ∈ T, S.A (S.out N j (j + h) ω) * Sf = Sf)
    (hAy : ∀ ω ∈ T,
      eucl (S.A (S.out N j (j + h) ω) *ᵥ S.y N j ω) ≤ Crad * Real.exp (-(h : ℝ)))
    (hκ₀ : 0 < κ₀) (hκτ : Cx * Real.exp (-(6 * h)) ≤ κ₀ / 2)
    (hrowC : 4 * Real.exp (-(6 * h)) / κ₀ ≤ K.C₀ * K.ρb * Real.exp (-(4 * h)))
    (hg1 : Real.exp (-(6 * h)) / d₀ ≤ 1 / 2)
    (hg2 : 2 * (Cn * Real.exp h) ^ 2 * (Real.exp (-(6 * h)) / d₀) ≤ 1)
    (hJ : Crad / d₀ ≤ K.KJ * Real.exp (γ * h)) :
    ∃ (Q : Matrix (Fin K.d) (Fin K.m) ℝ) (b : Fin K.d → ℝ), Q.transpose * Q = 1 ∧
      (T.Nonempty → ∃ ω₀ ∈ T, b = S.y N j ω₀) ∧
      ∀ ω ∈ T,
        (∃ w : Fin K.m → ℝ, nsq (b + Q *ᵥ w - S.y N j ω) ≤
          (K.C₀ * K.ρb * Real.exp (-(4 * h))) ^ 2) ∧
        ∃ (Pi : Matrix (Fin K.d) (Fin K.m) ℝ) (g an bn : ℝ), Pi.transpose * Pi = 1 ∧
          0 ≤ g ∧ g < 1 ∧
          (∀ w : Fin K.m → ℝ,
            distTo (LinearMap.range Pi.mulVecLin) (Q *ᵥ w) ≤ g * eucl (Q *ᵥ w)) ∧
          0 ≤ an ∧ 0 ≤ bn ∧
          (∀ v : Fin K.d → ℝ, nsq (S.A (S.out N j (j + h) ω) *ᵥ v) ≤ an ^ 2 * nsq v) ∧
          (∀ v : Fin K.d → ℝ, nsq v ≤ bn ^ 2 * nsq (S.A (S.out N j (j + h) ω) *ᵥ v)) ∧
          an * bn * (g / (1 - g)) ≤ 1 ∧
          Real.sqrt (gramDet (S.A (S.out N j (j + h) ω) * Pi)) ≤
            K.KJ * Real.exp ((-1 + γ) * h) := by
  obtain ⟨d, m, B, q, ρb, a₀, C, C₀, KJ, Crest, Cinc, Cgap, hB, hρb, ha₀, ha₀', hC, hC₀, hKJ,
    hCrest, hCinc⟩ := K
  dsimp only at hm
  subst hm
  have hcore := rowPlane_core T Sf hSf Q₀ hQ₀ (S.y N j) (yP a)
    (fun ω => S.A (S.out N j (j + h) ω)) (C₀ρ := C₀ * ρb) (KJ := KJ) (γ := γ) h
    hrow φ hφy hφS hCx hφb hκ hd₀ htrP htr hCn hA hAi hfix hAy
    (Real.exp_pos _).le hκ₀ hκτ hrowC hg1 hg2 hJ
  simpa only [neg_add_eq_sub] using hcore

end RowLab

/-! ## 5. The plaque data of a stage has two points -/

section Inst

open Dynamics Moduli Thm18 StratumCharts StageChartsV2

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)}
  {G : Cover (g := g) (κ := κ) μ} {Wf : G.Cmp → Submodule ℝ (Fin (G.V.dV - 1) → ℝ)} {p : ℕ}

/-- The space of the corrected partner data `(time, plaque label) × section coordinate` of the
charts of a plaque atlas has two distinct points (two times).  It is the hypothesis
`Nontrivial (D.𝒜 × D.Xs)` of §2 for the charts `stageCR` of a stage; it holds for every plaque
atlas (`P.𝒜` is nonempty), so it restricts nothing. -/
instance nontrivial_chartsROfAtlas (P : PlaqueAtlas G Wf p) (ρ : Measure (unitAreaLocus A))
    [IsFiniteMeasure ρ] {W : ℕ → unitAreaLocus A → ℝ} {Bst : ℝ} (hρM : ρ (μ.support)ᶜ = 0)
    (hρC : ∀ᵐ x ∂ρ, ∀ q : G.Mt, G.pr q = x → G.comp q ∈ G.completeC)
    (R : ChartRestV2 P ρ W Bst) :
    Nontrivial ((chartsROfAtlas P ρ hρM hρC R).𝒜 × (chartsROfAtlas P ρ hρM hρC R).Xs) :=
  inferInstanceAs (Nontrivial ((ℕ × P.𝒜) × (Fin p → ℝ)))

end Inst

end Disc38Repair
end RationalBilliards
