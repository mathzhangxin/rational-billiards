/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec07_Leaves.DiscreteStageCoordinates

/-!
# Inner regularity for the terminal centres

Paper, tex 3359–3364: "Include the terminal points, ergodic labels, enlarged centered rays …
in the inner regularity".

* `exists_inner`: on the marked cover, compact sets `T n` inside a given conull set on which a given
  measurable map is continuous, and growth levels `Gr J` of points of the locus such that **every**
  lift of a point of `Gr J` in the `n`-th compact piece of the cover lies in `T n`, `n ≥ J`.  The
  statement is for all lifts, because the source of a retained pair has to be taken at the lift
  near the marked lift of its partner, and that lift is not the marked one in general;
* `exists_inner_partner`: a closed part of `T n` inside the set of centres allowed for partners;
* `exists_inner_rays`: `exists_inner` for the terminal centres of a stage: codes of label and
  enlarged coset (`cenCode`), coordinates and enlarged centered rays are continuous on `T n`.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal MatrixGroups CompactlySupported

namespace RationalBilliards
namespace Sat16Disc

open ExperimentCore Dynamics Moduli Thm18 StratumInputs StratumCharts StratumDisc2 GeomCoords
open CanonData

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {𝔐 : SurfaceModel g κ A} {μ : Measure (unitAreaLocus A)}
  {I : StratumInputs 𝔐 μ}

variable (I) in
/-- the good points with a lift in `E` -/
def hasLift (E : Set I.G.Mt) : Set (unitAreaLocus A) :=
  I.G.good ∩ ⋃ γ : I.G.Γ, {x | γ • I.G.sec x ∈ E}

lemma measurableSet_hasLift {E : Set I.G.Mt} (hE : MeasurableSet E) :
    MeasurableSet (hasLift I E) :=
  I.G.measurableSet_good.inter (MeasurableSet.iUnion fun γ =>
    ((I.G.deck_cont γ).measurable.comp I.G.sec_meas) hE)

lemma mem_hasLift {E : Set I.G.Mt} {q : I.G.Mt} (hg : I.G.pr q ∈ I.G.good) (hq : q ∈ E) :
    I.G.pr q ∈ hasLift I E :=
  ⟨hg, mem_iUnion.2 ⟨I.G.repElt q, by
    rw [mem_ofPred_eq, I.G.repElt_spec hg]; exact hq⟩⟩

/-- the points with a lift in `E` have at most the mass of `E` for the counting lift -/
lemma hasLift_le (ρ : Measure (unitAreaLocus A)) {E : Set I.G.Mt} (hE : MeasurableSet E) :
    ρ (hasLift I E) ≤ I.G.lift ρ E := by
  classical
  rw [I.G.lift_apply ρ E hE, ← lintegral_indicator_one (measurableSet_hasLift hE)]
  refine lintegral_mono fun x => ?_
  by_cases hx : x ∈ hasLift I E
  · rw [indicator_of_mem hx, Pi.one_apply]
    obtain ⟨hg, hu⟩ := hx
    obtain ⟨γ, hγ⟩ := mem_iUnion.1 hu
    have hne : (I.G.pr ⁻¹' {x} ∩ E).Nonempty := ⟨γ • I.G.sec x, by
      simp only [mem_inter_iff, mem_preimage, mem_singleton_iff]
      exact ⟨by rw [I.G.pr_deck, I.G.pr_sec x hg.2], hγ⟩⟩
    rw [← ENat.toENNReal_one]
    exact ENat.toENNReal_le.2 (Set.one_le_encard_iff_nonempty.2 hne)
  · rw [indicator_of_notMem hx]
    exact zero_le

/-- a set that contains all lifts of almost every point is conull for the counting lift -/
lemma lift_compl_eq_zero (ρ : Measure (unitAreaLocus A)) {T₀ : Set I.G.Mt} (hT₀ : MeasurableSet T₀)
    (h : ∀ᵐ x ∂ρ, ∀ q : I.G.Mt, I.G.pr q = x → q ∈ T₀) : I.G.lift ρ T₀ᶜ = 0 := by
  rw [I.G.lift_apply ρ _ hT₀.compl]
  refine (lintegral_congr_ae ?_).trans lintegral_zero
  filter_upwards [h] with x hx
  have he : I.G.pr ⁻¹' {x} ∩ T₀ᶜ = ∅ := by
    ext q
    simp only [mem_inter_iff, mem_preimage, mem_singleton_iff, mem_compl_iff, mem_empty_iff_false,
      iff_false, not_and, not_not]
    exact hx q
  rw [he, Set.encard_empty]
  rfl

/-- **All lifts**: a measurable property of almost every centre of the labels of the stage holds at
every lift of almost every point of the stage
(tex 2186–2192; the counting lift is deck invariant) -/
theorem ae_lifts_of_ae_lift (I7 : Sec7Inputs I.G) (ν : Measure (unitAreaLocus A))
    (hνM : ν (μ.support)ᶜ = 0) (hg : ∀ᵐ x ∂ν, x ∈ I.G.good)
    {lab : unitAreaLocus A → Measure (unitAreaLocus A)} (hL : LabelData ν lab)
    {S : Set (Measure (unitAreaLocus A))} (hS : MeasurableSet S) {T₀ : Set I.G.Mt}
    (hT₀ : MeasurableSet T₀)
    (h : ∀ᵐ z ∂ν, lab z ∈ S → ∀ᵐ q ∂(I.G.lift (lab z)), q ∈ T₀) :
    ∀ᵐ x ∂ν, lab x ∈ S → ∀ q : I.G.Mt, I.G.pr q = x → q ∈ T₀ := by
  have hLκ : AEMeasurable (fun z => I.G.lift (lab z)) ν :=
    ((measurable_lift I7).comp hL.meas).aemeasurable
  have h1 : ∀ γ : I.G.Γ, ∀ᵐ x ∂ν, lab x ∈ S → γ • I.G.sec x ∈ T₀ := by
    intro γ
    have hγ : MeasurableSet {q : I.G.Mt | γ • q ∈ T₀} := (I.G.deck_cont γ).measurable hT₀
    refine Sat13Disc.ae_sec_of_ae_lift ν hνM hL hS hLκ hγ ?_
    filter_upwards [h] with z hz hzS
    have h2 := hz hzS
    rw [← map_lift_deckEquiv (lab z) γ] at h2
    exact ae_of_ae_map (deckEquiv I γ).measurable.aemeasurable h2
  filter_upwards [ae_all_iff.2 h1, hg] with x hx hgx hxS q hq
  have h3 := I.G.repElt_spec (p := q) (hq ▸ hgx)
  rw [hq] at h3
  exact h3 ▸ hx _ hxS

/-- **Inner regularity on the marked cover** (tex 3359–3364) -/
theorem exists_inner (I7 : Sec7Inputs I.G) (ρ : Measure (unitAreaLocus A)) [IsFiniteMeasure ρ]
    (hg : ∀ᵐ x ∂ρ, x ∈ I.G.good) {Y : Type*} [TopologicalSpace Y] [SecondCountableTopology Y]
    [MeasurableSpace Y] [OpensMeasurableSpace Y] {f : I.G.Mt → Y} (hf : Measurable f)
    {T₀ : Set I.G.Mt} (hT₀ : MeasurableSet T₀)
    (h : ∀ᵐ x ∂ρ, ∀ q : I.G.Mt, I.G.pr q = x → q ∈ T₀) :
    ∃ (R T : ℕ → Set I.G.Mt) (Gr : ℕ → Set (unitAreaLocus A)),
      (∀ n, IsCompact (R n)) ∧ Monotone R ∧ (∀ C, IsCompact C → ∃ n, C ⊆ R n) ∧
      (∀ n, IsCompact (T n)) ∧ (∀ n, T n ⊆ R n ∩ T₀) ∧ (∀ n, ContinuousOn f (T n)) ∧
      (∀ J, MeasurableSet (Gr J)) ∧ Monotone Gr ∧ (∀ᵐ x ∂ρ, x ∈ ⋃ J, Gr J) ∧
      ∀ J n, J ≤ n → ∀ q ∈ R n, I.G.pr q ∈ Gr J → q ∈ T n := by
  have := I.isLocallyFiniteMeasure_lift I7 ρ
  have : PolishSpace I.G.Mt := Labels.polishSpace_of_locallyCompact _
  let E : CompactExhaustion I.G.Mt := default
  obtain ⟨δ, hδ0, hδsum⟩ := ENNReal.exists_pos_sum_of_countable' one_ne_zero ℕ
  set mm := I.G.lift ρ with hmm
  have h0 : mm T₀ᶜ = 0 := lift_compl_eq_zero ρ hT₀ h
  have key : ∀ n, ∃ T, IsCompact T ∧ T ⊆ E n ∩ T₀ ∧ ContinuousOn f T ∧
      mm (E n \ T) ≤ δ n + δ n := by
    intro n
    have hfin : IsFiniteMeasure (mm.restrict (E n)) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact (E.isCompact n).measure_lt_top⟩
    obtain ⟨K, hK, hKl, hKc⟩ := exists_isCompact_continuousOn (mm.restrict (E n)) hf (hδ0 n).ne'
    have hBm : MeasurableSet (K ∩ E n ∩ T₀) :=
      (hK.measurableSet.inter (E.isCompact n).measurableSet).inter hT₀
    obtain ⟨T, hTB, hTc, hlt⟩ := hBm.exists_isCompact_lt_add
      (measure_ne_top (mm.restrict (E n)) _) (hδ0 n).ne'
    have h2 : mm.restrict (E n) ((K ∩ E n ∩ T₀) \ T) ≤ δ n := by
      rw [measure_sdiff hTB hTc.measurableSet.nullMeasurableSet (measure_ne_top _ _)]
      exact (ENNReal.sub_lt_of_lt_add (measure_mono hTB) (by rw [add_comm]; exact hlt)).le
    refine ⟨T, hTc, fun q hq => ⟨(hTB hq).1.2, (hTB hq).2⟩, hKc.mono fun q hq => (hTB hq).1.1, ?_⟩
    have e1 : mm (E n \ T) = mm.restrict (E n) (E n \ T) := by
      rw [Measure.restrict_apply ((E.isCompact n).measurableSet.diff hTc.measurableSet),
        inter_eq_left.2 sdiff_subset]
    rw [e1]
    have h3 : mm.restrict (E n) T₀ᶜ = 0 :=
      le_antisymm ((Measure.restrict_apply_le _ _).trans h0.le) zero_le
    calc mm.restrict (E n) (E n \ T)
        ≤ mm.restrict (E n) (Kᶜ ∪ T₀ᶜ ∪ ((K ∩ E n ∩ T₀) \ T)) := by
          refine measure_mono fun q hq => ?_
          by_cases h4 : q ∈ K
          · by_cases h5 : q ∈ T₀
            · exact Or.inr ⟨⟨⟨h4, hq.1⟩, h5⟩, hq.2⟩
            · exact Or.inl (Or.inr h5)
          · exact Or.inl (Or.inl h4)
      _ ≤ (δ n + 0) + δ n :=
          (measure_union_le _ _).trans (add_le_add ((measure_union_le _ _).trans
            (add_le_add hKl.le h3.le)) h2)
      _ = δ n + δ n := by rw [add_zero]
  choose T hTc hTs hTf hTl using key
  have hAm : ∀ n, MeasurableSet (hasLift I (E n \ T n)) := fun n =>
    measurableSet_hasLift ((E.isCompact n).measurableSet.diff (hTc n).measurableSet)
  have hAs : ∑' n, ρ (hasLift I (E n \ T n)) ≠ ⊤ := by
    refine ne_top_of_le_ne_top (b := (1 : ℝ≥0∞) + 1) (by simp) ?_
    calc ∑' n, ρ (hasLift I (E n \ T n)) ≤ ∑' n, (δ n + δ n) :=
          tsum_le_tsum fun n => (hasLift_le ρ
            ((E.isCompact n).measurableSet.diff (hTc n).measurableSet)).trans (hTl n)
      _ = ∑' n, δ n + ∑' n, δ n := tsum_add
      _ ≤ 1 + 1 := add_le_add hδsum.le hδsum.le
  refine ⟨fun n => E n, T, fun J => I.G.good ∩ ⋂ n, ⋂ (_ : J ≤ n), (hasLift I (E n \ T n))ᶜ,
    E.isCompact, fun _ _ h => E.subset h, fun C hC => E.exists_superset_of_isCompact hC, hTc, hTs,
    hTf, fun J => I.G.measurableSet_good.inter (MeasurableSet.iInter fun n =>
      MeasurableSet.iInter fun _ => (hAm n).compl), ?_, ?_, ?_⟩
  · intro J J' hJ x hx
    refine ⟨hx.1, mem_iInter₂.2 fun n hn => ?_⟩
    exact mem_iInter₂.1 hx.2 n (hJ.trans hn)
  · filter_upwards [hg, ae_eventually_notMem hAs] with x hx hx2
    obtain ⟨J, hJ⟩ := eventually_atTop.1 hx2
    exact mem_iUnion.2 ⟨J, hx, mem_iInter₂.2 hJ⟩
  · intro J n hJ q hq hqG
    by_contra hqT
    exact mem_iInter₂.1 hqG.2 n hJ (mem_hasLift hqG.1 ⟨hq, hqT⟩)

/-- **The centres allowed for partners** (tex 3354–3364): if the marked lifts of the points of a
measurable set `E` lie in `Gok`, then for all late `n` a compact part of `T n` inside `Gok` contains
the marked lifts of all points of `E` but a set of mass at most `ε`. -/
theorem exists_inner_partner (ρ : Measure (unitAreaLocus A)) [IsFiniteMeasure ρ]
    (hM : ∀ᵐ x ∂ρ, x ∈ μ.support) {R T : ℕ → Set I.G.Mt} {Gr : ℕ → Set (unitAreaLocus A)}
    (hR : Monotone R) (hRc : ∀ C, IsCompact C → ∃ n, C ⊆ R n) (hT : ∀ n, IsCompact (T n))
    (hGae : ∀ᵐ x ∂ρ, x ∈ ⋃ J, Gr J)
    (hGT : ∀ J n, J ≤ n → ∀ q ∈ R n, I.G.pr q ∈ Gr J → q ∈ T n)
    {E : Set (unitAreaLocus A)} (hE : MeasurableSet E) {Gok : Set I.G.Mt}
    (hEG : ∀ x ∈ E, I.G.sec x ∈ Gok) {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ n₀, ∀ n, n₀ ≤ n → ∃ Gd ⊆ T n ∩ Gok, IsCompact Gd ∧
      ρ (E ∩ {x | I.G.sec x ∉ Gd}) ≤ ε := by
  have : PolishSpace I.G.Mt := Labels.polishSpace_of_locallyCompact _
  have hε2 : ε / 2 ≠ 0 := by simp [hε]
  -- the marked lifts lie late in the compact sets
  have hTm : ∀ n, MeasurableSet {x : unitAreaLocus A | I.G.sec x ∉ T n} := fun n =>
    I.G.sec_meas (hT n).measurableSet.compl
  have hev : ∀ᵐ x ∂ρ, ∀ᶠ n in atTop, x ∉ {x : unitAreaLocus A | I.G.sec x ∉ T n} := by
    filter_upwards [hGae, hM] with x hx hxM
    obtain ⟨J, hJ⟩ := mem_iUnion.1 hx
    obtain ⟨n₁, hn₁⟩ := hRc {I.G.sec x} isCompact_singleton
    filter_upwards [eventually_ge_atTop (max J n₁)] with n hn
    simp only [not_not]
    exact hGT J n ((le_max_left _ _).trans hn) _
      (hR ((le_max_right _ _).trans hn) (hn₁ rfl)) (by rw [I.G.pr_sec x hxM]; exact hJ)
  have hlim : Tendsto (fun n => ρ {x : unitAreaLocus A | I.G.sec x ∉ T n}) atTop (𝓝 0) := by
    have h1 := tendsto_lintegral_of_dominated_convergence (μ := ρ)
      (F := fun n => {x : unitAreaLocus A | I.G.sec x ∉ T n}.indicator (1 : unitAreaLocus A → ℝ≥0∞))
      (f := fun _ => 0) (fun _ => 1) (fun n => measurable_one.indicator (hTm n))
      (fun n => ae_of_all _ fun x => indicator_le_self' (fun _ _ => zero_le) x)
      (by rw [lintegral_const, one_mul]; exact measure_ne_top _ _) ?_
    · simpa only [lintegral_indicator_one (hTm _), lintegral_zero] using h1
    · filter_upwards [hev] with x hx
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hx] with n hn
      exact (indicator_of_notMem hn _).symm
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 (hlim.eventually (gt_mem_nhds (pos_iff_ne_zero.2 hε2)))
  refine ⟨n₀, fun n hn => ?_⟩
  have hBm : MeasurableSet {q : I.G.Mt | q ∈ T n ∧ I.G.pr q ∈ E ∧ I.G.sec (I.G.pr q) = q} :=
    (hT n).measurableSet.inter ((I.G.pr_cont.measurable hE).inter
      (measurableSet_eq_fun (I.G.sec_meas.comp I.G.pr_cont.measurable) measurable_id))
  have : IsFiniteMeasure (ρ.map I.G.sec) := Measure.isFiniteMeasure_map _ _
  obtain ⟨Gd, hGB, hGc, hlt⟩ := hBm.exists_isCompact_lt_add (measure_ne_top (ρ.map I.G.sec) _) hε2
  have h2 : ρ.map I.G.sec ({q : I.G.Mt | q ∈ T n ∧ I.G.pr q ∈ E ∧ I.G.sec (I.G.pr q) = q} \ Gd) ≤
      ε / 2 := by
    rw [measure_sdiff hGB hGc.measurableSet.nullMeasurableSet (measure_ne_top _ _)]
    exact (ENNReal.sub_lt_of_lt_add (measure_mono hGB) (by rw [add_comm]; exact hlt)).le
  rw [Measure.map_apply I.G.sec_meas (hBm.diff hGc.measurableSet)] at h2
  refine ⟨Gd, fun q hq => ⟨(hGB hq).1, ?_⟩, hGc, ?_⟩
  · have h3 := hEG _ (hGB hq).2.1
    rwa [(hGB hq).2.2] at h3
  · have h4 : ρ (μ.support)ᶜ = 0 := measure_eq_zero_iff_ae_notMem.2 (hM.mono fun x hx => by
      simpa using hx)
    calc ρ (E ∩ {x | I.G.sec x ∉ Gd})
        ≤ ρ ({x | I.G.sec x ∉ T n} ∪ (μ.support)ᶜ ∪ I.G.sec ⁻¹'
            ({q : I.G.Mt | q ∈ T n ∧ I.G.pr q ∈ E ∧ I.G.sec (I.G.pr q) = q} \ Gd)) := by
          refine measure_mono fun x hx => ?_
          by_cases h5 : x ∈ μ.support
          · by_cases h6 : I.G.sec x ∈ T n
            · refine Or.inr ⟨⟨h6, ?_, ?_⟩, hx.2⟩
              · rw [I.G.pr_sec x h5]; exact hx.1
              · rw [I.G.pr_sec x h5]
            · exact Or.inl (Or.inl h6)
          · exact Or.inl (Or.inr h5)
      _ ≤ (ε / 2 + 0) + ε / 2 :=
          (measure_union_le _ _).trans (add_le_add ((measure_union_le _ _).trans
            (add_le_add (hn₀ n hn).le h4.le)) h2)
      _ = ε := by rw [add_zero, ENNReal.add_halves]

section Separable

/-! ### Second countability of `C(X, Y)` (copied from Mathlib, as in
`Sec03_Simplicity/EquivariantKernel.lean`: the
Mathlib file is not among those built here) -/

open Function TopologicalSpace
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

private theorem compactOpen_eq_generateFrom' {S : Set (Set X)} {T : Set (Set Y)}
    (hS₁ : ∀ K ∈ S, IsCompact K) (hT : IsTopologicalBasis T)
    (hS₂ : ∀ f : C(X, Y), ∀ x, ∀ V ∈ T, f x ∈ V → ∃ K ∈ S, K ∈ 𝓝 x ∧ MapsTo f K V) :
    ContinuousMap.compactOpen = .generateFrom (.image2 (fun K t ↦
      {f : C(X, Y) | MapsTo f K (⋃₀ t)}) S {t : Set (Set Y) | t.Finite ∧ t ⊆ T}) := by
  apply le_antisymm
  · apply_rules [generateFrom_anti, image2_subset_iff.mpr]
    intro K hK t ht
    exact mem_image2_of_mem (hS₁ K hK) (isOpen_sUnion fun _ h ↦ hT.isOpen <| ht.2 h)
  · refine le_of_nhds_le_nhds fun f ↦ ?_
    simp only [ContinuousMap.nhds_compactOpen, le_iInf_iff, le_principal_iff]
    intro K (hK : IsCompact K) U (hU : IsOpen U) hfKU
    simp only [TopologicalSpace.nhds_generateFrom]
    obtain ⟨t, htT, htf, hTU, hKT⟩ : ∃ t ⊆ T, t.Finite ∧ (∀ V ∈ t, V ⊆ U) ∧ f '' K ⊆ ⋃₀ t := by
      rw [hT.open_eq_sUnion' hU, mapsTo_iff_image_subset, sUnion_eq_biUnion] at hfKU
      obtain ⟨t, ht, hfin, htK⟩ :=
        (hK.image (map_continuous f)).elim_finite_subcover_image
          (b := {V | V ∈ T ∧ V ⊆ U}) (fun V hV ↦ hT.isOpen hV.1) hfKU
      replace ht : ∀ V ∈ t, V ∈ T ∧ V ⊆ U := ht
      refine ⟨t, fun _ h ↦ (ht _ h).1, hfin, fun _ h ↦ (ht _ h).2, ?_⟩
      rwa [sUnion_eq_biUnion]
    rw [image_subset_iff] at hKT
    obtain ⟨s, hsS, hsf, hKs, hst⟩ : ∃ s ⊆ S, s.Finite ∧ K ⊆ ⋃₀ s ∧ MapsTo f (⋃₀ s) (⋃₀ t) := by
      have : ∀ x ∈ K, ∃ L ∈ S, L ∈ 𝓝 x ∧ MapsTo f L (⋃₀ t) := by
        intro x hx
        rcases hKT hx with ⟨V, hVt, hxV⟩
        rcases hS₂ f x V (htT hVt) hxV with ⟨L, hLS, hLx, hLV⟩
        exact ⟨L, hLS, hLx, hLV.mono_right <| subset_sUnion_of_mem hVt⟩
      choose! L hLS hLmem hLt using this
      rcases hK.elim_nhds_subcover L hLmem with ⟨s, hsK, hs⟩
      refine ⟨L '' s, image_subset_iff.2 fun x hx ↦ hLS x <| hsK x hx, s.finite_toSet.image _,
        by rwa [sUnion_image], ?_⟩
      rw [mapsTo_sUnion, forall_mem_image]
      exact fun x hx ↦ hLt x <| hsK x hx
    have hsub : (⋂ L ∈ s, {g : C(X, Y) | MapsTo g L (⋃₀ t)}) ⊆ {g | MapsTo g K U} := by
      simp only [← ofPred_forall, ← mapsTo_iUnion, ← sUnion_eq_biUnion]
      exact fun g hg ↦ hg.mono hKs (sUnion_subset hTU)
    refine mem_of_superset ((biInter_mem hsf).2 fun L hL ↦ ?_) hsub
    refine mem_iInf_of_mem _ <| mem_iInf_of_mem ?_ <| mem_principal_self _
    exact ⟨hst.mono_left (subset_sUnion_of_mem hL), mem_image2_of_mem (hsS hL) ⟨htf, htT⟩⟩

private theorem secondCountableTopology' [SecondCountableTopology Y]
    (hX : ∃ S : Set (Set X), S.Countable ∧ (∀ K ∈ S, IsCompact K) ∧
      ∀ f : C(X, Y), ∀ V, IsOpen V → ∀ x ∈ f ⁻¹' V, ∃ K ∈ S, K ∈ 𝓝 x ∧ MapsTo f K V) :
    SecondCountableTopology C(X, Y) where
  is_open_generated_countable := by
    rcases hX with ⟨S, hScount, hScomp, hS⟩
    refine ⟨_, ?_, compactOpen_eq_generateFrom' (S := S) hScomp (isBasis_countableBasis _) ?_⟩
    · exact .image2 hScount (countable_ofPred_finite_subset (countable_countableBasis Y)) _
    · intro f x V hV hx
      apply hS
      exacts [isOpen_of_mem_countableBasis hV, hx]

private theorem secondCountableTopology_continuousMap [SecondCountableTopology X]
    [LocallyCompactSpace X] [SecondCountableTopology Y] : SecondCountableTopology C(X, Y) := by
  apply secondCountableTopology'
  have (U : countableBasis X) : LocallyCompactSpace U.val :=
    (isOpen_of_mem_countableBasis U.property).locallyCompactSpace
  set K := fun U : countableBasis X ↦ CompactExhaustion.choice U.val
  use ⋃ U : countableBasis X, Set.range fun n ↦ K U n
  refine ⟨countable_iUnion fun _ ↦ countable_range _, ?_, ?_⟩
  · simp only [mem_iUnion, mem_range]
    rintro K ⟨U, n, rfl⟩
    exact ((K U).isCompact _).image continuous_subtypeVal
  · intro f V hVo x hxV
    obtain ⟨U, hU, hxU, hUV⟩ : ∃ U ∈ countableBasis X, x ∈ U ∧ U ⊆ f ⁻¹' V := by
      rw [← (isBasis_countableBasis _).mem_nhds_iff]
      exact (hVo.preimage (map_continuous f)).mem_nhds hxV
    lift x to U using hxU
    lift U to countableBasis X using hU
    rcases (K U).exists_mem_nhds x with ⟨n, hn⟩
    refine ⟨K U n, mem_iUnion.2 ⟨U, mem_range_self _⟩, ?_, ?_⟩
    · rw [← map_nhds_subtypeVal_eq_nhds x.property]
      exacts [image_mem_map hn, (isOpen_of_mem_countableBasis U.property).mem_nhds x.property]
    · rw [mapsTo_image_iff]
      exact fun y _ ↦ hUV y.property
end Separable

section Cc

open Metric

variable {E : Type*} [NormedAddCommGroup E] [ProperSpace E]

/-- a bump function equal to one on the ball of radius `n` -/
noncomputable def ccBump (n : ℕ) : C_c(E, ℝ) :=
  ⟨⟨fun x => max 0 (min 1 ((n : ℝ) + 1 - ‖x‖)), by fun_prop⟩,
    HasCompactSupport.intro (isCompact_closedBall (0 : E) (n + 1)) fun x hx => by
      rw [mem_closedBall, dist_zero_right, not_le] at hx
      exact max_eq_left ((min_le_right _ _).trans (by linarith))⟩

lemma ccBump_nonneg (n : ℕ) (x : E) : 0 ≤ ccBump n x := le_max_left _ _

lemma ccBump_eq_one {n : ℕ} {x : E} (hx : x ∈ closedBall (0 : E) n) : ccBump n x = 1 := by
  rw [mem_closedBall, dist_zero_right] at hx
  change max 0 (min 1 ((n : ℝ) + 1 - ‖x‖)) = 1
  rw [min_eq_left (by linarith), max_eq_right zero_le_one]

/-- **A countable family of test functions**, dense with controlled supports -/
theorem exists_cc_seq : ∃ s : ℕ → C_c(E, ℝ), ∀ f : C_c(E, ℝ), ∃ b : ℕ, (∀ x, 0 ≤ s b x) ∧
    ∀ ε : ℝ, 0 < ε → ∃ k, ∀ x, |f x - s k x| ≤ ε * s b x := by
  classical
  have key : ∀ n : ℕ, ∃ u : ℕ → C_c(E, ℝ), ∀ f : C_c(E, ℝ), (∀ x ∉ closedBall (0 : E) n, f x = 0) →
      ∀ ε : ℝ, 0 < ε → ∃ k, ∀ x, |f x - u k x| ≤ ε * ccBump n x := by
    intro n
    have hc : CompactSpace (closedBall (0 : E) n) :=
      isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
    let F : Type _ := {f : C_c(E, ℝ) // ∀ x ∉ closedBall (0 : E) n, f x = 0}
    let r : F → C(closedBall (0 : E) n, ℝ) := fun f =>
      ⟨fun x => f.1 x, f.1.continuous.comp continuous_subtypeVal⟩
    have hne : Nonempty (range r) := ⟨⟨_, ⟨⟨0, fun _ _ => rfl⟩, rfl⟩⟩⟩
    have : SecondCountableTopology C(closedBall (0 : E) n, ℝ) :=
      secondCountableTopology_continuousMap
    obtain ⟨u, hu⟩ := TopologicalSpace.exists_dense_seq (range r)
    choose v hv using fun k => (u k).2
    refine ⟨fun k => (v k).1, fun f hf ε hε => ?_⟩
    obtain ⟨k, hk⟩ := hu.exists_dist_lt (⟨r ⟨f, hf⟩, ⟨_, rfl⟩⟩ : range r) hε
    refine ⟨k, fun x => ?_⟩
    by_cases hx : x ∈ closedBall (0 : E) n
    · rw [ccBump_eq_one hx, mul_one]
      have h1 : dist (r ⟨f, hf⟩) (r (v k)) < ε := by rw [hv k]; exact hk
      have h2 := (ContinuousMap.dist_apply_le_dist (f := r ⟨f, hf⟩) (g := r (v k)) ⟨x, hx⟩).trans
        h1.le
      rwa [Real.dist_eq] at h2
    · rw [hf x hx, (v k).2 x hx, sub_zero, abs_zero]
      exact mul_nonneg hε.le (ccBump_nonneg _ _)
  choose u hu using key
  obtain ⟨e, he⟩ := exists_surjective_nat (ℕ ⊕ ℕ × ℕ)
  refine ⟨fun i => (e i).elim ccBump fun p => u p.1 p.2, fun f => ?_⟩
  obtain ⟨r, hr⟩ := f.hasCompactSupport.isCompact.isBounded.subset_closedBall (0 : E)
  obtain ⟨n, hn⟩ := exists_nat_ge r
  have hf : ∀ x ∉ closedBall (0 : E) n, f x = 0 := fun x hx =>
    image_eq_zero_of_notMem_tsupport fun h => hx (closedBall_subset_closedBall hn (hr h))
  obtain ⟨b, hb⟩ := he (Sum.inl n)
  refine ⟨b, fun x => ?_, fun ε hε => ?_⟩
  · simp only [hb, Sum.elim_inl]; exact ccBump_nonneg _ _
  · obtain ⟨k, hk⟩ := hu n f hf ε hε
    obtain ⟨i, hi⟩ := he (Sum.inr (n, k))
    refine ⟨i, fun x => ?_⟩
    simp only [hb, hi, Sum.elim_inl, Sum.elim_inr]
    exact hk x

omit [ProperSpace E] in
/-- **Continuity against a sequence is continuity against all test functions** -/
theorem continuousOn_integral_of_seq [MeasurableSpace E] [BorelSpace E] {s : ℕ → C_c(E, ℝ)}
    (hs : ∀ f : C_c(E, ℝ), ∃ b : ℕ, (∀ x, 0 ≤ s b x) ∧
      ∀ ε : ℝ, 0 < ε → ∃ k, ∀ x, |f x - s k x| ≤ ε * s b x)
    {Z : Type*} [TopologicalSpace Z] {Θ : Z → Measure E}
    [∀ z, IsFiniteMeasureOnCompacts (Θ z)] {T : Set Z}
    (h : ∀ k, ContinuousOn (fun z => ∫ x, s k x ∂(Θ z)) T) (f : C_c(E, ℝ)) :
    ContinuousOn (fun z => ∫ x, f x ∂(Θ z)) T := by
  have hint : ∀ (f : C_c(E, ℝ)) z, Integrable (fun x => f x) (Θ z) := fun f z =>
    f.continuous.integrable_of_hasCompactSupport f.hasCompactSupport
  obtain ⟨b, hb0, hb⟩ := hs f
  intro z₀ hz₀
  rw [ContinuousWithinAt, Metric.tendsto_nhds]
  intro ε hε
  set M := ∫ x, s b x ∂(Θ z₀) with hM
  have hM0 : 0 ≤ M := integral_nonneg hb0
  obtain ⟨k, hk⟩ := hb (ε / (4 * (M + 1))) (by positivity)
  have hd : ∀ z, |∫ x, f x ∂(Θ z) - ∫ x, s k x ∂(Θ z)| ≤
      ε / (4 * (M + 1)) * ∫ x, s b x ∂(Θ z) := by
    intro z
    rw [← integral_sub (hint f z) (hint (s k) z), ← integral_const_mul]
    refine (abs_integral_le_integral_abs).trans (integral_mono
      ((hint f z).sub (hint (s k) z)).abs ((hint (s b) z).const_mul _) hk)
  have h1 := Metric.tendsto_nhds.1 (h b z₀ hz₀) 1 one_pos
  have h2 := Metric.tendsto_nhds.1 (h k z₀ hz₀) (ε / 4) (by positivity)
  filter_upwards [h1, h2] with z h3 h4
  rw [Real.dist_eq] at h3 h4 ⊢
  have h5 : ∫ x, s b x ∂(Θ z) ≤ M + 1 := by have := (abs_lt.1 h3).2; linarith
  have h6 : ε / (4 * (M + 1)) * (M + 1) = ε / 4 := by field_simp
  have h7 := (hd z).trans (mul_le_mul_of_nonneg_left h5 (by positivity))
  have h8 := (hd z₀).trans (mul_le_mul_of_nonneg_left (by linarith : M ≤ M + 1) (by positivity))
  rw [h6] at h7 h8
  rw [abs_le] at h7 h8
  rw [abs_lt] at h4 ⊢
  constructor <;> linarith [h7.1, h7.2, h8.1, h8.2, h4.1, h4.2]

end Cc

/-! ### The terminal centres of a stage -/

section Rays

open Meas77 Stage717 SheetInputs GeomIn717 Thm18.Sat6L717 Thm18.CanonPlanes

variable {dw dq : ℕ} {Pf : I.G.Mt → Matrix (Fin I.G.V.dV) (Fin I.G.V.dV) ℝ}
  {lab : unitAreaLocus A → Measure (unitAreaLocus A)} {φ : (Fin (dw + 1) → ℝ) → ℝ≥0∞}

/-- one version of the centred coordinates, jointly measurable and injective at every centre, equal
to them where the frame conditions hold (from the proof of `Sat13Disc.rayVersion`) -/
theorem exists_PsiV (P : CaseParam.PCoord I (Measure (unitAreaLocus A)) dw dq) (GD : GeomData I)
    (hlab : Measurable lab) {q₀ : I.G.Mt} (hq₀ : NFrame (P.D (lab (I.G.pr q₀))) q₀) :
    ∃ Ψ : I.G.Mt → (ℝ × ℝ × (Fin dq → ℝ)) × (Fin (dw + 1) → ℝ) → I.G.Mt,
      (Measurable fun x : I.G.Mt × ((ℝ × ℝ × (Fin dq → ℝ)) × (Fin (dw + 1) → ℝ)) => Ψ x.1 x.2) ∧
      (∀ q, Function.Injective (Ψ q)) ∧
      ∀ q, NFrame (P.D (lab (I.G.pr q))) q → PsiCL P.D lab q = Ψ q := by
  classical
  have hgl : Measurable fun q : I.G.Mt => (lab (I.G.pr q), q) :=
    (hlab.comp I.G.pr_cont.measurable).prodMk measurable_id
  set T : Set I.G.Mt := {q | NFrame (P.D (lab (I.G.pr q))) q} with hT
  have hTm : MeasurableSet T := (Sat13Disc.measurableSet_nframe_param P).preimage hgl
  set s : I.G.Mt → Measure (unitAreaLocus A) × I.G.Mt := fun q =>
    if q ∈ T then (lab (I.G.pr q), q) else (lab (I.G.pr q₀), q₀) with hs
  have hsm : Measurable s := Measurable.ite hTm hgl measurable_const
  have hsg : ∀ q, NFrame (P.D (s q).1) (s q).2 := fun q => by
    simp only [hs]
    split_ifs with h
    exacts [h, hq₀]
  refine ⟨fun q => PsiC (P.D (s q).1) (s q).2, ?_, fun q => injective_PsiC (hsg q), fun q hq => ?_⟩
  · have h3 : Measurable fun x : I.G.Mt × ((ℝ × ℝ × (Fin dq → ℝ)) × (Fin (dw + 1) → ℝ)) =>
        (s x.1, x.2) := (hsm.comp measurable_fst).prodMk measurable_snd
    have h4 := (Sat13Disc.measurable_PsiC_param P GD).comp h3
    simp only [Function.comp_def] at h4
    exact h4
  · have hq' : q ∈ T := hq
    simp only [hs, hq', ite_true]
    rfl

/-- the enlarged centered measures of the centres with the frame conditions are measurable in the
centre -/
theorem exists_version (P : CaseParam.PCoord I (Measure (unitAreaLocus A)) dw dq)
    (I7 : Sec7Inputs I.G) (GD : GeomData I) (hlab : Measurable lab) (hPm : Measurable Pf)
    (hφ : Measurable φ) :
    haveI := countablyGenerated_idx GD; haveI := measurableEq_idx GD
    ∃ Θ' : I.G.Mt → Measure (ℝ × ℝ × (Fin dq → ℝ)), (∀ q, IsFiniteMeasureOnCompacts (Θ' q)) ∧
      (∀ f : C_c(ℝ × ℝ × (Fin dq → ℝ), ℝ), Measurable fun q => ∫ z, f z ∂(Θ' q)) ∧
      ∀ q, NFrame (P.D (lab (I.G.pr q))) q →
        theta77 φ (PsiCL P.D lab q)
          (lcJ I I7 (measurable_qcP hPm) (lab (I.G.pr q)) (qcP Pf q)) = Θ' q := by
  have := countablyGenerated_idx GD
  have := measurableEq_idx GD
  have := I7.standardBorel
  have := GD.stdCmp
  have hqm := measurable_qcP hPm
  by_cases hne : ∃ q₀, NFrame (P.D (lab (I.G.pr q₀))) q₀
  swap
  · exact ⟨fun _ => 0, fun _ => inferInstance, fun f => by simp,
      fun q hq => absurd ⟨q, hq⟩ hne⟩
  obtain ⟨q₀, hq₀⟩ := hne
  obtain ⟨Ψ, hΨm, hΨi, hΨe⟩ := exists_PsiV P GD hlab hq₀
  have := isSFiniteKernel_lcJK I7 hqm
  have hgm : Measurable fun q : I.G.Mt => (lab (I.G.pr q), qcP Pf q) :=
    (hlab.comp I.G.pr_cont.measurable).prodMk hqm
  exact ⟨fun q => theta77 φ (Ψ q) (lcJ I I7 hqm (lab (I.G.pr q)) (qcP Pf q)),
    fun q => inferInstance, fun f => ThetaMeas.measurable_integral_theta77
      ((lcJK I I7 hqm).comap _ hgm) Ψ hΨm hΨi hφ f, fun q hq => by rw [hΨe q hq]⟩

variable (I) in
/-- **the code of a centre**: its ergodic label and its enlarged coset (tex 3359–3364) -/
noncomputable def cenCode (GD : GeomData I) (Pf : I.G.Mt → Matrix (Fin I.G.V.dV) (Fin I.G.V.dV) ℝ)
    (lab : unitAreaLocus A → Measure (unitAreaLocus A)) (q : I.G.Mt) :
    ℝ × ℝ × (Fin I.G.V.dV → ℝ) :=
  haveI := GD.stdCmp
  (codeL I (lab (I.G.pr q)), embeddingReal I.G.Cmp (qcP Pf q).1, (qcP Pf q).2)

lemma measurable_cenCode (GD : GeomData I) (hPm : Measurable Pf) (hlab : Measurable lab) :
    Measurable (cenCode I GD Pf lab) := by
  have := GD.stdCmp
  exact (measurable_codeL.comp (hlab.comp I.G.pr_cont.measurable)).prodMk
    (((measurableEmbedding_embeddingReal I.G.Cmp).measurable.comp (measurable_qcP hPm).fst).prodMk
      (measurable_qcP hPm).snd)

/-- the code determines the label and the enlarged coset -/
lemma eq_of_cenCode (GD : GeomData I) {q q' : I.G.Mt}
    (h : IsProbabilityMeasure (lab (I.G.pr q))) (h' : IsProbabilityMeasure (lab (I.G.pr q')))
    (he : cenCode I GD Pf lab q = cenCode I GD Pf lab q') :
    lab (I.G.pr q') = lab (I.G.pr q) ∧ qcP Pf q' = qcP Pf q := by
  have := GD.stdCmp
  obtain ⟨h1, h2, h3⟩ : _ ∧ _ ∧ _ := ⟨congrArg Prod.fst he, congrArg (fun x => x.2.1) he,
    congrArg (fun x => x.2.2) he⟩
  refine ⟨?_, (Prod.ext ((measurableEmbedding_embeddingReal I.G.Cmp).injective h2) h3).symm⟩
  have h4 := congrArg (decT I) h1
  rw [cenCode, cenCode] at h4
  simp only at h4
  rw [decT_codeL, decT_codeL] at h4
  exact h4.symm

/-- **Inner regularity for the terminal centres of a stage** (tex 3359–3364): compact sets of
centres on which the codes of label and enlarged coset, the coordinates and the enlarged centered
rays are continuous, inside a given conull Borel set `T₀`, and growth levels all of whose lifts in
the `n`-th compact piece of the cover belong to the `n`-th compact set.  `fx`: finitely many
further Borel functions of the centre ("flags, kernel frames and quotient representatives", tex
3360), also continuous on the compact sets. -/
theorem exists_inner_rays (P : CaseParam.PCoord I (Measure (unitAreaLocus A)) dw dq)
    (I7 : Sec7Inputs I.G) (GD : GeomData I) {ν : Measure (unitAreaLocus A)}
    (hνM : ν (μ.support)ᶜ = 0) (hg : ∀ᵐ x ∂ν, x ∈ I.G.good) (hL : LabelData ν lab)
    (hP : ∀ᵐ x ∂ν, IsProbabilityMeasure (lab x))
    {S : Set (Measure (unitAreaLocus A))} (hSm : MeasurableSet S) (hPm : Measurable Pf)
    (hφ : Measurable φ)
    (hF : ∀ᵐ z ∂ν, lab z ∈ S → ∀ᵐ p ∂(I.G.lift (lab z)), NFrame (P.D (lab z)) p)
    {T₀ : Set I.G.Mt} (hT₀m : MeasurableSet T₀)
    (hT₀ : ∀ᵐ z ∂ν, lab z ∈ S → ∀ᵐ p ∂(I.G.lift (lab z)), p ∈ T₀)
    (ρ : Measure (unitAreaLocus A)) [IsFiniteMeasure ρ] (hρν : ρ ≪ ν)
    (hρS : ∀ᵐ x ∂ρ, lab x ∈ S) {k : ℕ} {fx : I.G.Mt → Fin k → ℝ} (hfx : Measurable fx) :
    haveI := countablyGenerated_idx GD; haveI := measurableEq_idx GD
    ∃ (R T : ℕ → Set I.G.Mt) (Gr : ℕ → Set (unitAreaLocus A)),
      (∀ n, IsCompact (R n)) ∧ Monotone R ∧ (∀ C, IsCompact C → ∃ n, C ⊆ R n) ∧
      (∀ n, IsCompact (T n)) ∧
      (∀ n, ∀ q ∈ T n, q ∈ T₀ ∧ NFrame (P.D (lab (I.G.pr q))) q ∧
        IsProbabilityMeasure (lab (I.G.pr q))) ∧
      (∀ n, ContinuousOn (cenCode I GD Pf lab) (T n)) ∧
      (∀ n, ContinuousOn (fun q => (coordsN (P.D (lab (I.G.pr q))) q).1) (T n)) ∧
      (∀ n, ∀ f : C_c(ℝ × ℝ × (Fin dq → ℝ), ℝ), ContinuousOn (fun q => ∫ x, f x
        ∂(theta77 φ (PsiCL P.D lab q)
          (lcJ I I7 (measurable_qcP hPm) (lab (I.G.pr q)) (qcP Pf q)))) (T n)) ∧
      (∀ J, MeasurableSet (Gr J)) ∧ Monotone Gr ∧ (∀ᵐ x ∂ρ, x ∈ ⋃ J, Gr J) ∧
      (∀ J n, J ≤ n → ∀ q ∈ R n, I.G.pr q ∈ Gr J → q ∈ T n) ∧ ∀ n, ContinuousOn fx (T n) := by
  classical
  have := countablyGenerated_idx GD
  have := measurableEq_idx GD
  obtain ⟨Θ', hΘf, hΘm, hΘe⟩ := exists_version (φ := φ) P I7 GD hL.meas hPm hφ
  obtain ⟨sq, hsq⟩ := exists_cc_seq (E := ℝ × ℝ × (Fin dq → ℝ))
  have hgl : Measurable fun q : I.G.Mt => (lab (I.G.pr q), q) :=
    (hL.meas.comp I.G.pr_cont.measurable).prodMk measurable_id
  set N : Set I.G.Mt := {q | NFrame (P.D (lab (I.G.pr q))) q} with hN
  have hNm : MeasurableSet N := (Sat13Disc.measurableSet_nframe_param P).preimage hgl
  set Pr : Set I.G.Mt := {q | lab (I.G.pr q) univ = 1} with hPr
  have hPrm : MeasurableSet Pr := ((Measure.measurable_coe MeasurableSet.univ).comp
    (hL.meas.comp I.G.pr_cont.measurable)) (measurableSet_singleton 1)
  have hN1 : ∀ᵐ z ∂ν, lab z ∈ S → ∀ᵐ q ∂(I.G.lift (lab z)), q ∈ N := by
    filter_upwards [hL.atom, hF] with z hz h hzS
    filter_upwards [ae_lift_lab_eq I.G lab hz, h hzS] with q hq hq'
    simp only [hN, mem_ofPred_eq]
    rw [hq]
    exact hq'
  have hall : ∀ᵐ x ∂ρ, ∀ q : I.G.Mt, I.G.pr q = x → q ∈ N ∩ T₀ ∩ Pr := by
    filter_upwards [hρν.ae_le (ae_lifts_of_ae_lift I7 ν hνM hg hL hSm hNm hN1),
      hρν.ae_le (ae_lifts_of_ae_lift I7 ν hνM hg hL hSm hT₀m hT₀), hρν.ae_le hP, hρS]
      with x h1 h2 h3 h4 q hq
    exact ⟨⟨h1 h4 q hq, h2 h4 q hq⟩, by
      simp only [hPr, mem_ofPred_eq]; rw [hq]; exact h3.measure_univ⟩
  have hf : Measurable fun q : I.G.Mt => (((cenCode I GD Pf lab q,
      (coordsN (P.D (lab (I.G.pr q))) q).1), fun k => ∫ x, sq k x ∂(Θ' q)), fx q) :=
    (((measurable_cenCode GD hPm hL.meas).prodMk
      ((Sat13Disc.measurable_coordsN_param P).comp hgl).fst).prodMk
      (measurable_pi_iff.2 fun k => hΘm (sq k))).prodMk hfx
  obtain ⟨R, T, Gr, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := exists_inner I7 ρ (hρν.ae_le hg)
    hf ((hNm.inter hT₀m).inter hPrm) hall
  have h6' := fun n => continuous_fst.comp_continuousOn (h6 n)
  refine ⟨R, T, Gr, h1, h2, h3, h4, fun n q hq => ⟨(h5 n hq).2.1.2, (h5 n hq).2.1.1,
    ⟨(h5 n hq).2.2⟩⟩, fun n => continuous_fst.comp_continuousOn
      (continuous_fst.comp_continuousOn (h6' n)), fun n => continuous_snd.comp_continuousOn
      (continuous_fst.comp_continuousOn (h6' n)), fun n f => ?_, h7, h8, h9, h10,
    fun n => continuous_snd.comp_continuousOn (h6 n)⟩
  have h11 : ∀ k, ContinuousOn (fun q => ∫ x, sq k x ∂(Θ' q)) (T n) := fun k =>
    ((continuous_apply k).comp continuous_snd).comp_continuousOn (h6' n)
  refine (continuousOn_integral_of_seq hsq h11 f).congr fun q hq => ?_
  simp only [hΘe q (h5 n hq).2.1.1]

end Rays

end Sat16Disc
end RationalBilliards
