/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec10_Mixed.ExperimentObjects
import RationalBilliards.Sec12_Closing.ClosingSetting

/-!
# Null measurability of label sets: the relative stabilizer and the exceptional labels

The paper asserts the measurability of the sets of labels that define a stage (tex 2306–2310, after
Definition 7.3: "The closed group is measurable in the label, by testing translations on a
countable convergence-determining family and minimizing on compact sets"). The exceptional labels
form a measurable set (`measurableSet_isExceptional`), and the labels with a given dimension of the
relative stabilizer are a null measurable set for the law of the labels
(`nullMeasurableSet_finrank_eq_lab`, `nullMeasurableSet_relStab_eq_K_lab`).
-/

open MeasureTheory Set TopologicalSpace
open scoped ENNReal

namespace RationalBilliards
namespace LabelNullMeas

section PiBasis

variable (α : Type*) [TopologicalSpace α] [SecondCountableTopology α]

/-- the finite intersections of the countable basis of `α`: a countable π-system of open sets
generating the Borel σ-algebra and containing `univ` -/
def piBasis : Set (Set α) :=
  range fun F : Finset (countableBasis α) => ⋂ i ∈ F, (i : Set α)

lemma countable_piBasis : (piBasis α).Countable := countable_range _

instance : Countable (piBasis α) := (countable_piBasis α).to_subtype

lemma univ_mem_piBasis : univ ∈ piBasis α := ⟨∅, by simp⟩

lemma mem_piBasis_of_mem {s : Set α} (hs : s ∈ countableBasis α) : s ∈ piBasis α :=
  ⟨{⟨s, hs⟩}, by simp⟩

lemma isPiSystem_piBasis : IsPiSystem (piBasis α) := by
  classical
  rintro _ ⟨F, rfl⟩ _ ⟨G, rfl⟩ _
  refine ⟨F ∪ G, ?_⟩
  ext x
  simp only [mem_iInter, mem_inter_iff, Finset.mem_union]
  constructor
  · intro h; exact ⟨fun i hi => h i (Or.inl hi), fun i hi => h i (Or.inr hi)⟩
  · rintro ⟨h1, h2⟩ i (hi | hi)
    exacts [h1 i hi, h2 i hi]

lemma isOpen_of_mem_piBasis {s : Set α} (hs : s ∈ piBasis α) : IsOpen s := by
  obtain ⟨F, rfl⟩ := hs
  exact isOpen_biInter_finset fun i _ => isOpen_of_mem_countableBasis i.2

lemma borel_eq_generateFrom_piBasis : borel α = MeasurableSpace.generateFrom (piBasis α) := by
  apply le_antisymm
  · rw [borel_eq_generateFrom_of_subbasis (isBasis_countableBasis α).eq_generateFrom]
    exact MeasurableSpace.generateFrom_mono fun s hs => mem_piBasis_of_mem α hs
  · refine MeasurableSpace.generateFrom_le fun s hs => ?_
    exact MeasurableSpace.measurableSet_generateFrom (isOpen_of_mem_piBasis α hs)

variable [MeasurableSpace α] [BorelSpace α]

lemma measurableSpace_eq_generateFrom_piBasis :
    ‹MeasurableSpace α› = MeasurableSpace.generateFrom (piBasis α) :=
  (BorelSpace.measurable_eq).trans (borel_eq_generateFrom_piBasis α)

/-- the countable test vector of a measure: its values on `piBasis` -/
def testVec (η : Measure α) : piBasis α → ℝ≥0∞ := fun s => η s

lemma measurable_testVec : Measurable (testVec α) :=
  measurable_pi_iff.2 fun s => Measure.measurable_coe (isOpen_of_mem_piBasis α s.2).measurableSet

/-- a finite measure is determined by its test vector -/
lemma eq_of_testVec_eq {η η' : Measure α} [IsFiniteMeasure η]
    (h : testVec α η = testVec α η') : η = η' :=
  ext_of_generate_finite (piBasis α) (measurableSpace_eq_generateFrom_piBasis α)
    (isPiSystem_piBasis α) (fun s hs => congrFun h ⟨s, hs⟩)
    (congrFun h ⟨univ, univ_mem_piBasis α⟩)

/-- **the singleton of a finite measure is measurable for the Giry σ-algebra** -/
theorem measurableSet_eq (μ : Measure α) [IsFiniteMeasure μ] :
    MeasurableSet {η : Measure α | η = μ} := by
  have : {η : Measure α | η = μ} = ⋂ s : piBasis α, {η | η s = μ s} := by
    ext η
    simp only [mem_ofPred_eq, mem_iInter]
    refine ⟨fun h s => h ▸ rfl, fun h => (eq_of_testVec_eq α (funext fun s => (h s).symm)).symm⟩
  rw [this]
  exact MeasurableSet.iInter fun s =>
    (Measure.measurable_coe (isOpen_of_mem_piBasis α s.2).measurableSet) (measurableSet_singleton _)

end PiBasis

section Transfer

variable {α : Type*} [TopologicalSpace α] [SecondCountableTopology α] [MeasurableSpace α]
  [BorelSpace α] {Z : Type*} [MeasurableSpace Z] [StandardBorelSpace Z]

/-- **Label sets with a Souslin preimage are null measurable for the law of the labels.**  Let
`f : Z → Measure α` be a measurable family of finite measures on a standard Borel space `Z`, `ν`
a finite measure on `Z`.  If the set of points whose measure lies in `S` is the image `p '' M`
of a measurable set of a standard Borel space under a measurable map, then `S` is null
measurable for `ν.map f`.  Proof: through the countable test vector `testVec` (injective on
finite measures) both `S` and the range of `f` become analytic subsets of the Polish space
`piBasis α → ℝ≥0∞` (`MeasurableSet.analyticSet_image`), which are universally measurable
(`StratumMixed.Analytic.nullMeasurableSet_of_analyticSet`); the range of `f` is conull for
`ν.map f`, and on it `S` agrees with the preimage of its analytic image. -/
theorem nullMeasurableSet_map_of_preimage_eq_image {f : Z → Measure α} (hf : Measurable f)
    (hfin : ∀ z, IsFiniteMeasure (f z)) (ν : Measure Z) [IsFiniteMeasure ν]
    {W : Type*} [MeasurableSpace W] [StandardBorelSpace W] {M : Set W} (hM : MeasurableSet M)
    {p : W → Z} (hp : Measurable p) {S : Set (Measure α)} (hS : f ⁻¹' S = p '' M) :
    NullMeasurableSet S (ν.map f) := by
  set ι := testVec α with hιdef
  have hι : Measurable ι := measurable_testVec α
  set ρ := ν.map f with hρ
  have hA : AnalyticSet ((ι ∘ f ∘ p) '' M) := hM.analyticSet_image (hι.comp (hf.comp hp))
  have hR : AnalyticSet ((ι ∘ f) '' univ) := MeasurableSet.univ.analyticSet_image (hι.comp hf)
  have hqmp : QuasiMeasurePreserving ι ρ (ρ.map ι) :=
    ⟨hι.aemeasurable, Measure.AbsolutelyContinuous.rfl⟩
  have hAn : NullMeasurableSet (ι ⁻¹' ((ι ∘ f ∘ p) '' M)) ρ :=
    (StratumMixed.Analytic.nullMeasurableSet_of_analyticSet hA (ρ.map ι)).preimage hqmp
  have hRn : NullMeasurableSet (ι ⁻¹' ((ι ∘ f) '' univ)) ρ :=
    (StratumMixed.Analytic.nullMeasurableSet_of_analyticSet hR (ρ.map ι)).preimage hqmp
  -- the range of `f` (read through `ι`) is conull
  have hR0 : ρ (ι ⁻¹' ((ι ∘ f) '' univ))ᶜ = 0 := by
    rw [hρ, Measure.map_apply₀ hf.aemeasurable (by rw [← hρ]; exact hRn.compl)]
    have : f ⁻¹' (ι ⁻¹' ((ι ∘ f) '' univ))ᶜ = ∅ := by
      ext z
      simp only [mem_preimage, mem_compl_iff, mem_image, mem_univ, true_and,
        Function.comp_apply, mem_empty_iff_false, iff_false, not_not]
      exact ⟨z, rfl⟩
    rw [this, measure_empty]
  -- infinite measures are null
  have hInf : ρ {η : Measure α | η univ = ∞} = 0 := by
    have hm : MeasurableSet {η : Measure α | η univ = ∞} :=
      (Measure.measurable_coe MeasurableSet.univ) (measurableSet_singleton _)
    rw [hρ, Measure.map_apply hf hm]
    have : f ⁻¹' {η : Measure α | η univ = ∞} = ∅ := by
      ext z
      simp only [mem_preimage, mem_ofPred_eq, mem_empty_iff_false, iff_false]
      exact measure_ne_top (f z) univ
    rw [this, measure_empty]
  refine hAn.congr ?_
  refine Filter.eventuallyEqSet_iff.2 ?_
  have h1 : ∀ᵐ η ∂ρ, η ∈ ι ⁻¹' ((ι ∘ f) '' univ) := by
    rw [ae_iff]; exact hR0
  have h2 : ∀ᵐ η ∂ρ, η univ ≠ ∞ := by
    rw [ae_iff]; simpa only [ne_eq, not_not] using hInf
  filter_upwards [h1, h2] with η hη1 hη2
  have : IsFiniteMeasure η := ⟨lt_top_iff_ne_top.2 hη2⟩
  obtain ⟨z, -, hz⟩ := hη1
  have hzη : f z = η := (eq_of_testVec_eq α hz.symm).symm
  constructor
  · rintro ⟨w, hwM, hw⟩
    have h3 : f (p w) = η := (eq_of_testVec_eq α hw.symm).symm
    have h4 : p w ∈ f ⁻¹' S := by rw [hS]; exact ⟨w, hwM, rfl⟩
    rw [← h3]; exact h4
  · intro hηS
    have h4 : z ∈ f ⁻¹' S := by rw [mem_preimage, hzη]; exact hηS
    rw [hS] at h4
    obtain ⟨w, hwM, rfl⟩ := h4
    exact ⟨w, hwM, by simp only [Function.comp_apply, hzη]⟩

end Transfer

section Count

variable {Λ Mt Z : Type*} [MeasurableSpace Λ] [StandardBorelSpace Λ] [MeasurableSpace Mt]
  [StandardBorelSpace Mt] [MeasurableSpace Z] [StandardBorelSpace Z]

/-- **The fiber-counting function is Borel** (jointly in a standard Borel parameter).  Let
`pr : Mt → Z` be a Borel map between standard Borel spaces which is injective on each set of a
countable Borel cover `V`.  For every Borel `E ⊆ Λ × Mt`, the number of points of the fiber
`pr⁻¹{x}` in the slice `E_λ` is Borel in `(λ, x)`.  Proof: split the fiber along the
disjointed cover; on each piece it has at most one point, and it has one exactly when `(λ, x)`
lies in the image of `E ∩ (Λ × V_n)` under `id × pr`, which is Borel by the Lusin–Souslin theorem
(`MeasurableSet.image_of_measurable_injOn`). -/
theorem measurable_encard_fiber {pr : Mt → Z} (hpr : Measurable pr) (V : ℕ → Set Mt)
    (hV : ∀ n, MeasurableSet (V n)) (hcov : ⋃ n, V n = univ) (hinj : ∀ n, InjOn pr (V n))
    {E : Set (Λ × Mt)} (hE : MeasurableSet E) :
    Measurable fun q : Λ × Z => (({p | pr p = q.2 ∧ (q.1, p) ∈ E}).encard : ℝ≥0∞) := by
  set D := disjointed V with hD
  have hDm : ∀ n, MeasurableSet (D n) := MeasurableSet.disjointed hV
  have hDsub : ∀ n, D n ⊆ V n := disjointed_subset V
  have hDcov : ⋃ n, D n = univ := by rw [hD, iUnion_disjointed, hcov]
  have hDdisj : Pairwise (Function.onFun Disjoint D) := disjoint_disjointed V
  set Im : ℕ → Set (Λ × Z) := fun n =>
    (fun r : Λ × Mt => (r.1, pr r.2)) '' (E ∩ (univ ×ˢ D n)) with hIm
  have hmap : Measurable fun r : Λ × Mt => (r.1, pr r.2) :=
    measurable_fst.prodMk (hpr.comp measurable_snd)
  have hImm : ∀ n, MeasurableSet (Im n) := by
    intro n
    refine (hE.inter (MeasurableSet.univ.prod (hDm n))).image_of_measurable_injOn hmap ?_
    rintro ⟨l, p⟩ ⟨-, -, hp⟩ ⟨l', p'⟩ ⟨-, -, hp'⟩ h
    simp only [Prod.mk.injEq] at h
    simp only [Prod.mk.injEq]
    exact ⟨h.1, hinj n (hDsub n hp) (hDsub n hp') h.2⟩
  set F : Λ × Z → Set Mt := fun q => {p | pr p = q.2 ∧ (q.1, p) ∈ E} with hF
  have hFm : ∀ q, MeasurableSet (F q) := fun q =>
    (hpr (measurableSet_singleton q.2)).inter (measurable_prodMk_left hE)
  have hcnt : ∀ q n, Measure.count (F q ∩ D n) = (Im n).indicator 1 q := by
    intro q n
    by_cases hq : q ∈ Im n
    · have hq' := hq
      obtain ⟨⟨l, p⟩, ⟨hpE, -, hpD⟩, rfl⟩ := hq
      have hs : F (l, pr p) ∩ D n = {p} := by
        ext p'
        simp only [hF, mem_inter_iff, mem_ofPred_eq, mem_singleton_iff]
        constructor
        · rintro ⟨⟨h1, -⟩, h2⟩
          exact hinj n (hDsub n h2) (hDsub n hpD) h1
        · rintro rfl
          exact ⟨⟨rfl, hpE⟩, hpD⟩
      rw [indicator_of_mem hq', hs, Measure.count_singleton]
      rfl
    · have hs : F q ∩ D n = ∅ := by
        ext p'
        simp only [hF, mem_inter_iff, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
        intro ⟨h1, h2⟩ h3
        exact hq ⟨(q.1, p'), ⟨h2, mem_univ _, h3⟩, Prod.ext rfl h1⟩
      rw [indicator_of_notMem hq, hs, measure_empty]
  have heq : ∀ q, ((F q).encard : ℝ≥0∞) = ∑' n, (Im n).indicator 1 q := by
    intro q
    rw [← Measure.count_apply (hFm q)]
    have hU : F q = ⋃ n, (F q ∩ D n) := by rw [← inter_iUnion, hDcov, inter_univ]
    rw [hU, measure_iUnion (fun i j hij => (hDdisj hij).mono inter_subset_right inter_subset_right)
      (fun n => (hFm q).inter (hDm n))]
    exact tsum_congr fun n => hcnt q n
  simp only [hF] at heq
  simp_rw [heq]
  simp_rw [ENNReal.tsum_eq_iSup_nat]
  exact Measurable.iSup fun N => Finset.measurable_sum _ fun n _ =>
    measurable_one.indicator (hImm n)

end Count

end LabelNullMeas
end RationalBilliards

namespace RationalBilliards
namespace Thm18
namespace LabelNullMeasS

open MeasureTheory Filter Topology Set TopologicalSpace
open scoped ENNReal NNReal MatrixGroups
open Dynamics Moduli LabelNullMeas LabelMeas

set_option linter.unusedSectionVars false

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ} [hS : IsAbelianStratum g κ A]
  {𝔐 : SurfaceModel g κ A} {μ : Measure (unitAreaLocus A)} (I : StratumInputs 𝔐 μ)

/-- the relative translations as one map of `(w, p)`: `R_w p` on `K × (complete locus)`, `p`
elsewhere (so `Rj (w, ·) = R_w` extended by the identity, for `w ∈ K`) -/
noncomputable def Rj : (Fin I.G.V.dV → ℝ) × I.G.Mt → I.G.Mt :=
  open Classical in
  ((I.G.V.K : Set (Fin I.G.V.dV → ℝ)) ×ˢ (I.G.comp ⁻¹' I.G.completeC)).piecewise
    (fun q => I.G.Rw q.1 q.2) Prod.snd

lemma Rj_eq {w : Fin I.G.V.dV → ℝ} (hw : w ∈ I.G.V.K) (p : I.G.Mt) :
    Rj I (w, p) = I.G.Rwc w p := by
  classical
  unfold Rj Cover.Rwc
  by_cases hp : p ∈ I.G.comp ⁻¹' I.G.completeC
  · rw [piecewise_eq_of_mem _ _ _ (mk_mem_prod hw hp), piecewise_eq_of_mem _ _ _ hp]
  · rw [piecewise_eq_of_notMem _ _ _ (fun h => hp (mem_prod.1 h).2),
      piecewise_eq_of_notMem _ _ _ hp]
    rfl

/-- **joint measurability of the relative translations** in `(w, p)`: from the joint continuity
`R_cont` on `K × (complete locus)` (G, tex 2266–2268), a Borel set. -/
theorem measurable_Rj : Measurable (Rj I) := by
  classical
  have hs : MeasurableSet ((I.G.V.K : Set (Fin I.G.V.dV → ℝ)) ×ˢ
      (I.G.comp ⁻¹' I.G.completeC)) :=
    (I.G.V.K.isClosed_of_finiteDimensional.measurableSet).prod
      (I.G.measurable_comp I.G.measurableSet_completeC)
  unfold Rj
  convert I.R_cont.measurable_piecewise continuous_snd.continuousOn hs

/-- a countable Borel cover of the marked cover by sets on which the covering projection is
injective (from the injective patches `pr_injPatch`, G, tex 2373–2374, and second countability) -/
theorem exists_injCover (I7 : Sec7Inputs I.G) :
    ∃ V : ℕ → Set I.G.Mt, (∀ n, MeasurableSet (V n)) ∧ ⋃ n, V n = univ ∧
      ∀ n, InjOn I.G.pr (V n) := by
  set C : Set (Set I.G.Mt) := insert ∅ {b ∈ countableBasis I.G.Mt | InjOn I.G.pr b} with hC
  have hsub : {b ∈ countableBasis I.G.Mt | InjOn I.G.pr b} ⊆ countableBasis I.G.Mt :=
    fun b hb => hb.1
  have hCc : C.Countable := ((countable_countableBasis I.G.Mt).mono hsub).insert ∅
  obtain ⟨V, hV⟩ := hCc.exists_eq_range (insert_nonempty _ _)
  have hmem : ∀ n, V n ∈ C := fun n => hV ▸ mem_range_self n
  refine ⟨V, fun n => ?_, ?_, fun n => ?_⟩
  · rcases hmem n with h | h
    · rw [h]; exact MeasurableSet.empty
    · exact (isOpen_of_mem_countableBasis h.1).measurableSet
  · ext p
    simp only [mem_iUnion, mem_univ, iff_true]
    obtain ⟨U, hUo, hpU, hinj⟩ := I7.pr_injPatch p
    obtain ⟨b, hb, hpb, hbU⟩ := (isBasis_countableBasis _).exists_subset_of_mem_open hpU hUo
    have hbC : b ∈ C := Or.inr ⟨hb, hinj.mono hbU⟩
    rw [hV] at hbC
    obtain ⟨n, rfl⟩ := hbC
    exact ⟨n, hpb⟩
  · rcases hmem n with h | h
    · rw [h]; exact injOn_empty _
    · exact h.2

/-- the counting lift of a preimage under `R_w`, through the counting function -/
theorem lift_preimage_Rwc (η : Measure (unitAreaLocus A)) {w : Fin I.G.V.dV → ℝ}
    (hw : w ∈ I.G.V.K) {U : Set I.G.Mt} (hU : MeasurableSet U) :
    I.G.lift η (I.G.Rwc w ⁻¹' U) =
      ∫⁻ x, (({p | I.G.pr p = x ∧ (w, p) ∈ Rj I ⁻¹' U}).encard : ℝ≥0∞) ∂η := by
  rw [I.G.lift_apply η _ (I.measurable_Rwc hw hU)]
  congr 1
  ext x
  congr 3
  ext p
  simp only [mem_inter_iff, mem_preimage, mem_singleton_iff, mem_ofPred_eq, Rj_eq I hw]

/-- the counting lift of a set, through the counting function -/
theorem lift_eq_lintegral (η : Measure (unitAreaLocus A)) {U : Set I.G.Mt}
    (hU : MeasurableSet U) :
    I.G.lift η U = ∫⁻ x, (({p | I.G.pr p = x ∧ p ∈ U}).encard : ℝ≥0∞) ∂η := by
  rw [I.G.lift_apply η _ hU]
  rfl

/-- **Invariance of the counting lift under `R_w` is tested on a countable family of open
sets** (the finite intersections of a countable basis): the lift of a finite measure is locally
finite (`isLocallyFiniteMeasure_lift`, from the injective patches), so the tested open sets of
finite mass cover the marked cover and generate (`ext_of_generateFrom_of_cover_subset`). -/
theorem map_Rwc_eq_iff (I7 : Sec7Inputs I.G) (η : Measure (unitAreaLocus A)) [IsFiniteMeasure η]
    {w : Fin I.G.V.dV → ℝ} (hw : w ∈ I.G.V.K) :
    (I.G.lift η).map (I.G.Rwc w) = I.G.lift η ↔
      ∀ U ∈ piBasis I.G.Mt, I.G.lift η (I.G.Rwc w ⁻¹' U) = I.G.lift η U := by
  have hloc := I.isLocallyFiniteMeasure_lift I7 η
  have hRm := I.measurable_Rwc hw
  constructor
  · intro h U hU
    rw [← Measure.map_apply hRm (isOpen_of_mem_piBasis _ hU).measurableSet, h]
  · intro h
    symm
    refine Measure.ext_of_generateFrom_of_cover_subset
      (measurableSpace_eq_generateFrom_piBasis I.G.Mt) (isPiSystem_piBasis I.G.Mt)
      (T := {U ∈ piBasis I.G.Mt | I.G.lift η U ≠ ∞}) (fun U hU => hU.1)
      ((countable_piBasis _).mono fun U hU => hU.1) ?_ (fun U hU => hU.2) ?_
    · ext p
      simp only [mem_sUnion, mem_univ, iff_true]
      obtain ⟨N, hN, hNfin⟩ := (I.G.lift η).finiteAt_nhds p
      obtain ⟨b, hb, hpb, hbN⟩ := (isBasis_countableBasis _).mem_nhds_iff.1 hN
      exact ⟨b, ⟨mem_piBasis_of_mem _ hb, ((measure_mono hbN).trans_lt hNfin).ne⟩, hpb⟩
    · intro U hU
      rw [Measure.map_apply hRm (isOpen_of_mem_piBasis _ hU).measurableSet, h U hU]

variable {f : unitAreaLocus A → Measure (unitAreaLocus A)}

/-- **The counting-lift tests are jointly measurable** in the point `z` (through a measurable
family `f` of sub-probability measures, e.g. the labels) and the translation `w`: the counting
function is Borel (`measurable_encard_fiber`, Lusin–Souslin on the injective patches) and
`R_w p` is Borel in `(w, p)` (`measurable_Rj`); integrate against the finite kernel `f`. -/
theorem measurable_lintegral_count (I7 : Sec7Inputs I.G) (hf : Measurable f)
    (hf1 : ∀ z, f z univ ≤ 1) {E : Set ((Fin I.G.V.dV → ℝ) × I.G.Mt)} (hE : MeasurableSet E) :
    Measurable fun q : unitAreaLocus A × (Fin I.G.V.dV → ℝ) =>
      ∫⁻ x, (({p | I.G.pr p = x ∧ (q.2, p) ∈ E}).encard : ℝ≥0∞) ∂(f q.1) := by
  have := I7.standardBorel
  have := Labels.polishSpace_unitAreaLocus (g := g) (κ := κ) (A := A)
  obtain ⟨V, hVm, hVc, hVi⟩ := exists_injCover I I7
  have hc := measurable_encard_fiber (Λ := Fin I.G.V.dV → ℝ) I.G.pr_cont.measurable V hVm hVc
    hVi hE
  let κk : ProbabilityTheory.Kernel (unitAreaLocus A × (Fin I.G.V.dV → ℝ)) (unitAreaLocus A) :=
    ⟨fun q => f q.1, hf.comp measurable_fst⟩
  have : ProbabilityTheory.IsFiniteKernel κk := ⟨⟨1, ENNReal.one_lt_top, fun q => hf1 q.1⟩⟩
  have h := Measurable.lintegral_kernel_prod_right' (κ := κk)
    (f := fun r : (unitAreaLocus A × (Fin I.G.V.dV → ℝ)) × unitAreaLocus A =>
      (({p | I.G.pr p = r.2 ∧ (r.1.2, p) ∈ E}).encard : ℝ≥0∞))
    (hc.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
  exact h

/-- **The stabilizer group is jointly measurable** in the point and the translation:
`{(z, w) | w ∈ relStabGroup (f z)}` is Borel. -/
theorem measurableSet_relStabGroup (I7 : Sec7Inputs I.G) (hf : Measurable f)
    (hf1 : ∀ z, f z univ ≤ 1) :
    MeasurableSet {q : unitAreaLocus A × (Fin I.G.V.dV → ℝ) | q.2 ∈ I.relStabGroup (f q.1)} := by
  have hset : {q : unitAreaLocus A × (Fin I.G.V.dV → ℝ) | q.2 ∈ I.relStabGroup (f q.1)} =
      (univ ×ˢ (I.G.V.K : Set (Fin I.G.V.dV → ℝ))) ∩ ⋂ U : piBasis I.G.Mt,
        {q | ∫⁻ x, (({p | I.G.pr p = x ∧ (q.2, p) ∈ Rj I ⁻¹' (U : Set I.G.Mt)}).encard : ℝ≥0∞)
            ∂(f q.1) =
          ∫⁻ x, (({p | I.G.pr p = x ∧ p ∈ (U : Set I.G.Mt)}).encard : ℝ≥0∞) ∂(f q.1)} := by
    ext ⟨z, w⟩
    have : IsFiniteMeasure (f z) := ⟨(hf1 z).trans_lt ENNReal.one_lt_top⟩
    simp only [mem_ofPred_eq, mem_inter_iff, mem_prod, mem_univ, true_and, mem_iInter,
      SetLike.mem_coe]
    change (w ∈ I.G.V.K ∧ (I.G.lift (f z)).map (I.G.Rwc w) = I.G.lift (f z)) ↔ _
    constructor
    · rintro ⟨hw, h⟩
      refine ⟨hw, fun U => ?_⟩
      have hU := (isOpen_of_mem_piBasis _ U.2).measurableSet
      rw [← lift_preimage_Rwc I _ hw hU, ← lift_eq_lintegral I _ hU]
      exact (map_Rwc_eq_iff I I7 (f z) hw).1 h U U.2
    · rintro ⟨hw, h⟩
      refine ⟨hw, (map_Rwc_eq_iff I I7 (f z) hw).2 fun U hU => ?_⟩
      have hUm := (isOpen_of_mem_piBasis _ hU).measurableSet
      rw [lift_preimage_Rwc I _ hw hUm, lift_eq_lintegral I _ hUm]
      exact h ⟨U, hU⟩
  rw [hset]
  refine (MeasurableSet.univ.prod I.G.V.K.isClosed_of_finiteDimensional.measurableSet).inter
    (MeasurableSet.iInter fun U => measurableSet_eq_fun ?_ ?_)
  · exact measurable_lintegral_count I I7 hf hf1
      ((measurable_Rj I) (isOpen_of_mem_piBasis _ U.2).measurableSet)
  · have h2 := measurable_lintegral_count I I7 hf hf1
      (MeasurableSet.univ.prod (isOpen_of_mem_piBasis _ U.2).measurableSet)
    simp only [mem_prod, mem_univ, true_and] at h2
    exact h2

/-- **The relative stabilizer `S(f z)` is jointly measurable**: `{(z, v) | v ∈ S(f z)}` is
Borel.  `S(η)` is the largest subspace of the stabilizer, which is a closed subgroup
(`isClosed_relStabGroup`), so `v ∈ S(η)` iff all rational multiples of `v` stabilize
(`mem_lineal_iff_rat`: "Its vector part is obtained by requiring all rational multiples to
belong", tex 2308–2309). -/
theorem measurableSet_relStab (I7 : Sec7Inputs I.G) (hf : Measurable f)
    (hf1 : ∀ z, f z univ ≤ 1) :
    MeasurableSet {q : unitAreaLocus A × (Fin I.G.V.dV → ℝ) | q.2 ∈ I.relStab (f q.1)} := by
  have hset : {q : unitAreaLocus A × (Fin I.G.V.dV → ℝ) | q.2 ∈ I.relStab (f q.1)} =
      ⋂ r : ℚ, (fun q : unitAreaLocus A × (Fin I.G.V.dV → ℝ) => (q.1, (r : ℝ) • q.2)) ⁻¹'
        {q | q.2 ∈ I.relStabGroup (f q.1)} := by
    ext ⟨z, v⟩
    have : IsFiniteMeasure (f z) := ⟨(hf1 z).trans_lt ENNReal.one_lt_top⟩
    simp only [mem_ofPred_eq, mem_iInter, mem_preimage]
    exact mem_lineal_iff_rat (I.isClosed_relStabGroup I7 (f z))
  rw [hset]
  exact MeasurableSet.iInter fun r => measurable_fst.prodMk
    (measurable_snd.const_smul (r : ℝ)) (measurableSet_relStabGroup I I7 hf hf1)

/-- `dim S(f z) ≥ s` is the projection of a Borel set: some linearly independent `s`-tuple lies
in `S(f z)` (`exists_linearIndependent_iff_le_finrank`). -/
theorem le_finrank_eq_image (s : ℕ) :
    {z : unitAreaLocus A | s ≤ Module.finrank ℝ (I.relStab (f z))} =
      Prod.fst '' {q : unitAreaLocus A × (Fin s → Fin I.G.V.dV → ℝ) |
        LinearIndependent ℝ q.2 ∧ ∀ j, q.2 j ∈ I.relStab (f q.1)} := by
  ext z
  simp only [mem_ofPred_eq, mem_image, Prod.exists, exists_and_right, exists_eq_right]
  exact (exists_linearIndependent_iff_le_finrank (I.relStab (f z)) s).symm

theorem measurableSet_tuples (I7 : Sec7Inputs I.G) (hf : Measurable f)
    (hf1 : ∀ z, f z univ ≤ 1) (s : ℕ) :
    MeasurableSet {q : unitAreaLocus A × (Fin s → Fin I.G.V.dV → ℝ) |
        LinearIndependent ℝ q.2 ∧ ∀ j, q.2 j ∈ I.relStab (f q.1)} := by
  have hli : MeasurableSet {q : unitAreaLocus A × (Fin s → Fin I.G.V.dV → ℝ) |
      LinearIndependent ℝ q.2} :=
    measurable_snd (isOpen_setOfPred_linearIndependent (𝕜 := ℝ) (E := Fin I.G.V.dV → ℝ)
      (ι := Fin s)).measurableSet
  have hall : MeasurableSet {q : unitAreaLocus A × (Fin s → Fin I.G.V.dV → ℝ) |
      ∀ j, q.2 j ∈ I.relStab (f q.1)} := by
    have : {q : unitAreaLocus A × (Fin s → Fin I.G.V.dV → ℝ) | ∀ j, q.2 j ∈ I.relStab (f q.1)} =
        ⋂ j, (fun q : unitAreaLocus A × (Fin s → Fin I.G.V.dV → ℝ) => (q.1, q.2 j)) ⁻¹'
          {q | q.2 ∈ I.relStab (f q.1)} := by
      ext q; simp only [mem_ofPred_eq, mem_iInter, mem_preimage]
    rw [this]
    exact MeasurableSet.iInter fun j => measurable_fst.prodMk
      ((measurable_pi_apply j).comp measurable_snd) (measurableSet_relStab I I7 hf hf1)
  exact hli.inter hall

/-- **`{η | dim S(η) ≥ s}` is null measurable for the law of the labels** (Section 7, tex
2306–2310: "The closed group is measurable in the label ... We may always restrict to one
positive set of labels of fixed `s`"): its preimage is the projection of a Borel set
(`le_finrank_eq_image`), so `nullMeasurableSet_map_of_preimage_eq_image` applies. -/
theorem nullMeasurableSet_le_finrank (I7 : Sec7Inputs I.G) (hf : Measurable f)
    (hf1 : ∀ z, f z univ ≤ 1) (ν : Measure (unitAreaLocus A)) [IsFiniteMeasure ν] (s : ℕ) :
    NullMeasurableSet {η | s ≤ Module.finrank ℝ (I.relStab η)} (ν.map f) := by
  have := Labels.polishSpace_unitAreaLocus (g := g) (κ := κ) (A := A)
  exact nullMeasurableSet_map_of_preimage_eq_image hf
    (fun z => ⟨(hf1 z).trans_lt ENNReal.one_lt_top⟩) ν (measurableSet_tuples I I7 hf hf1 s)
    measurable_fst (le_finrank_eq_image I s)

/-- `{η | dim S(η) = s}` is null measurable for the law of the labels. -/
theorem nullMeasurableSet_finrank_eq (I7 : Sec7Inputs I.G) (hf : Measurable f)
    (hf1 : ∀ z, f z univ ≤ 1) (ν : Measure (unitAreaLocus A)) [IsFiniteMeasure ν] (s : ℕ) :
    NullMeasurableSet {η | Module.finrank ℝ (I.relStab η) = s} (ν.map f) := by
  have : {η | Module.finrank ℝ (I.relStab η) = s} =
      {η | s ≤ Module.finrank ℝ (I.relStab η)} \ {η | s + 1 ≤ Module.finrank ℝ (I.relStab η)} := by
    ext η; simp only [mem_ofPred_eq, Set.mem_sdiff]; omega
  rw [this]
  exact (nullMeasurableSet_le_finrank I I7 hf hf1 ν s).diff
    (nullMeasurableSet_le_finrank I I7 hf hf1 ν (s + 1))

/-- `{η | S(η) = K}` is null measurable for the law of the labels (`S(η) ≤ K`, so this is
`dim S(η) = dim K`). -/
theorem nullMeasurableSet_relStab_eq_K (I7 : Sec7Inputs I.G) (hf : Measurable f)
    (hf1 : ∀ z, f z univ ≤ 1) (ν : Measure (unitAreaLocus A)) [IsFiniteMeasure ν] :
    NullMeasurableSet {η | I.relStab η = I.G.V.K} (ν.map f) := by
  have : {η | I.relStab η = I.G.V.K} =
      {η | Module.finrank ℝ (I.relStab η) = Module.finrank ℝ I.G.V.K} := by
    ext η
    simp only [mem_ofPred_eq]
    exact ⟨fun h => h ▸ rfl, fun h => Submodule.eq_of_le_of_finrank_eq (I.relStab_le_K η) h⟩
  rw [this]
  exact nullMeasurableSet_finrank_eq I I7 hf hf1 ν _

/-- **The exceptional labels form a measurable set** (`η ≠ μ`, `μ` finite; the singleton is
cut out by countably many evaluations, `LabelNullMeas.measurableSet_eq`). -/
theorem measurableSet_isExceptional [IsFiniteMeasure μ] :
    MeasurableSet {η : Measure (unitAreaLocus A) | BackwardMoments.IsExceptional id μ η} := by
  have : {η : Measure (unitAreaLocus A) | BackwardMoments.IsExceptional id μ η} =
      {η | η = μ}ᶜ := by
    ext η
    simp only [BackwardMoments.IsExceptional, Measure.map_id, mem_ofPred_eq, mem_compl_iff]
  rw [this]
  exact (measurableSet_eq _ μ).compl

/-! ### From the labelling to a family of sub-probability measures -/

open Classical in
/-- the labelling made a probability measure everywhere (replaced by `0` where it is not one);
it agrees with `lab` almost everywhere, so it has the same law -/
noncomputable def labP (lab : unitAreaLocus A → Measure (unitAreaLocus A)) :
    unitAreaLocus A → Measure (unitAreaLocus A) :=
  fun z => if lab z univ = 1 then lab z else 0

theorem measurable_labP {lab : unitAreaLocus A → Measure (unitAreaLocus A)}
    (hlab : Measurable lab) :
    Measurable (labP lab) := by
  classical
  refine Measurable.ite ?_ hlab measurable_const
  exact hlab ((Measure.measurable_coe MeasurableSet.univ) (measurableSet_singleton 1))

theorem labP_univ_le (lab : unitAreaLocus A → Measure (unitAreaLocus A)) (z : unitAreaLocus A) :
    labP lab z univ ≤ 1 := by
  classical
  unfold labP
  split_ifs with h
  · exact h.le
  · simp

/-- a labelling and its probability version have the same law -/
theorem map_labP {ν : Measure (unitAreaLocus A)} {lab : unitAreaLocus A → Measure (unitAreaLocus A)}
    (hlab : IsLabelling ν lab) : ν.map (labP lab) = ν.map lab := by
  refine Measure.map_congr ?_
  filter_upwards [hlab.2] with z hz
  have : IsProbabilityMeasure (lab z) := hz.1
  simp only [labP, measure_univ, ↓reduceIte]

/-- **(labels) `{η | dim S(η) = s}` is null measurable for `ν.map lab`.** -/
theorem nullMeasurableSet_finrank_eq_lab (I7 : Sec7Inputs I.G) {ν : Measure (unitAreaLocus A)}
    [IsFiniteMeasure ν] {lab : unitAreaLocus A → Measure (unitAreaLocus A)}
    (hlab : IsLabelling ν lab) (s : ℕ) :
    NullMeasurableSet {η | Module.finrank ℝ (I.relStab η) = s} (ν.map lab) := by
  rw [← map_labP hlab]
  exact nullMeasurableSet_finrank_eq I I7 (measurable_labP hlab.1) (labP_univ_le lab) ν s

/-- **(labels) `{η | S(η) = K}` is null measurable for `ν.map lab`.** -/
theorem nullMeasurableSet_relStab_eq_K_lab (I7 : Sec7Inputs I.G) {ν : Measure (unitAreaLocus A)}
    [IsFiniteMeasure ν] {lab : unitAreaLocus A → Measure (unitAreaLocus A)}
    (hlab : IsLabelling ν lab) :
    NullMeasurableSet {η | I.relStab η = I.G.V.K} (ν.map lab) := by
  rw [← map_labP hlab]
  exact nullMeasurableSet_relStab_eq_K I I7 (measurable_labP hlab.1) (labP_univ_le lab) ν

/-! ### The four hypotheses `hnm, hnmn, hnmMix, hnmRel` reduced to the section/case sets -/

/-- the shape of `hnm` and `hnmMix`: `(ExS s ∧ Q) ∧ R` -/
theorem nullMeasurableSet_exS_and (I7 : Sec7Inputs I.G) [IsFiniteMeasure μ]
    {ν : Measure (unitAreaLocus A)} [IsFiniteMeasure ν]
    {lab : unitAreaLocus A → Measure (unitAreaLocus A)} (hlab : IsLabelling ν lab) (s : ℕ)
    {Q R : Measure (unitAreaLocus A) → Prop} (hQR : NullMeasurableSet {η | Q η ∧ R η} (ν.map lab)) :
    NullMeasurableSet {η | (I.ExS s η ∧ Q η) ∧ R η} (ν.map lab) := by
  have : {η | (I.ExS s η ∧ Q η) ∧ R η} =
      ({η | BackwardMoments.IsExceptional id μ η} ∩
        {η | Module.finrank ℝ (I.relStab η) = s}) ∩ {η | Q η ∧ R η} := by
    ext η
    simp only [StratumInputs.ExS, mem_ofPred_eq, mem_inter_iff]
    tauto
  rw [this]
  exact ((measurableSet_isExceptional (μ := μ)).nullMeasurableSet.inter
    (nullMeasurableSet_finrank_eq_lab I I7 hlab s)).inter hQR

/-- the shape of `hnmn`: `((exceptional ∧ Q) ∧ dim S = r) ∧ R` -/
theorem nullMeasurableSet_exc_finrank_and (I7 : Sec7Inputs I.G) [IsFiniteMeasure μ]
    {ν : Measure (unitAreaLocus A)} [IsFiniteMeasure ν]
    {lab : unitAreaLocus A → Measure (unitAreaLocus A)} (hlab : IsLabelling ν lab) (r : ℕ)
    {Q R : Measure (unitAreaLocus A) → Prop} (hQR : NullMeasurableSet {η | Q η ∧ R η} (ν.map lab)) :
    NullMeasurableSet {η | ((BackwardMoments.IsExceptional id μ η ∧ Q η) ∧
      Module.finrank ℝ (I.relStab η) = r) ∧ R η} (ν.map lab) := by
  have : {η | ((BackwardMoments.IsExceptional id μ η ∧ Q η) ∧
      Module.finrank ℝ (I.relStab η) = r) ∧ R η} =
      ({η | BackwardMoments.IsExceptional id μ η} ∩
        {η | Module.finrank ℝ (I.relStab η) = r}) ∩ {η | Q η ∧ R η} := by
    ext η
    simp only [mem_ofPred_eq, mem_inter_iff]
    tauto
  rw [this]
  exact ((measurableSet_isExceptional (μ := μ)).nullMeasurableSet.inter
    (nullMeasurableSet_finrank_eq_lab I I7 hlab r)).inter hQR

/-- the shape of `hnmRel`: `((exceptional ∧ Q) ∧ dim S = s) ∧ S ≠ K` -/
theorem nullMeasurableSet_exc_finrank_ne (I7 : Sec7Inputs I.G) [IsFiniteMeasure μ]
    {ν : Measure (unitAreaLocus A)} [IsFiniteMeasure ν]
    {lab : unitAreaLocus A → Measure (unitAreaLocus A)} (hlab : IsLabelling ν lab) (s : ℕ)
    {Q : Measure (unitAreaLocus A) → Prop} (hQ : NullMeasurableSet {η | Q η} (ν.map lab)) :
    NullMeasurableSet {η | ((BackwardMoments.IsExceptional id μ η ∧ Q η) ∧
      Module.finrank ℝ (I.relStab η) = s) ∧ ¬ I.relStab η = I.G.V.K} (ν.map lab) := by
  have : {η | ((BackwardMoments.IsExceptional id μ η ∧ Q η) ∧
      Module.finrank ℝ (I.relStab η) = s) ∧ ¬ I.relStab η = I.G.V.K} =
      (({η | BackwardMoments.IsExceptional id μ η} ∩
        {η | Module.finrank ℝ (I.relStab η) = s}) ∩ {η | Q η}) ∩
        {η | I.relStab η = I.G.V.K}ᶜ := by
    ext η
    simp only [mem_ofPred_eq, mem_inter_iff, mem_compl_iff]
    tauto
  rw [this]
  exact (((measurableSet_isExceptional (μ := μ)).nullMeasurableSet.inter
    (nullMeasurableSet_finrank_eq_lab I I7 hlab s)).inter hQ).inter
    (nullMeasurableSet_relStab_eq_K_lab I I7 hlab).compl

end LabelNullMeasS
end Thm18
end RationalBilliards
