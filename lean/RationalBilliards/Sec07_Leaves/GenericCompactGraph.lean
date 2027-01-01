/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec07_Leaves.ListModelFromGraph
import RationalBilliards.Basic.CompactGoodSets

/-!
# A compact graph of generic points with their labels and stabilizers

"Take a compact set of generic points with their exceptional labels `η` and planes `S(η)`" (tex
2321–2325), "Include `S`, `Q`, `η` and the generic points in the compact terminal graph" (tex
4826): `exists_graph`, with arbitrarily small loss. A measurable family of laws stays in a compact
set of laws up to small mass (`exists_compact_laws`), and the planes `S(η)` are upper
semicontinuous (`mem_SK_of_tendsto`, tex 2338–2341).
-/

open MeasureTheory Set Filter Metric Topology
open scoped MatrixGroups Topology BoundedContinuousFunction ENNReal NNReal

namespace RationalBilliards
namespace Sat10Rel

open Dynamics Moduli Thm18 Sat6RelStage

/-- **countably many continuous coordinates separate the laws**: they are measurable, continuous
and injective -/
theorem exists_sep_map (Y : Type*) [TopologicalSpace Y] [SecondCountableTopology Y]
    [MeasurableSpace Y] [BorelSpace Y] [HasOuterApproxClosed Y] :
    ∃ (ι : Type) (_ : Countable ι) (Φ : ProbabilityMeasure Y → ι → ℝ≥0),
      Continuous Φ ∧ Measurable Φ ∧ Function.Injective Φ := by
  obtain ⟨ι, hι, f, hf⟩ := exists_sep_family Y
  refine ⟨ι, hι, fun P i => P.toWeakDualBCNN (f i), continuous_pi fun i =>
    ProbabilityMeasure.continuous_testAgainstNN_eval (f i), measurable_pi_iff.2 fun i => ?_,
    fun P P' h => hf P P' fun i => ?_⟩
  · simp only [ProbabilityMeasure.toWeakDualBCNN_apply]
    exact ((Measure.measurable_lintegral (by fun_prop)).comp
      measurable_subtypeVal).ennreal_toNNReal
  · have h1 := congrFun h i
    simp only [ProbabilityMeasure.toWeakDualBCNN_apply] at h1
    exact (ENNReal.toNNReal_eq_toNNReal_iff'
      (BoundedContinuousFunction.lintegral_lt_top_of_nnreal _ _).ne
      (BoundedContinuousFunction.lintegral_lt_top_of_nnreal _ _).ne).1 h1

section Laws

variable {Y : Type*} [TopologicalSpace Y] [PolishSpace Y] [MeasurableSpace Y] [BorelSpace Y]

/-- **a measurable family of laws stays in a compact set of laws up to small mass** -/
theorem exists_compact_laws {T : Type*} [MeasurableSpace T] (P : Measure T) [IsFiniteMeasure P]
    {l : T → ProbabilityMeasure Y} (hl : Measurable l) {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ 𝒦 : Set (ProbabilityMeasure Y), IsCompact 𝒦 ∧ P {t | l t ∉ 𝒦} ≤ ε := by
  have hl' : Measurable fun t => (l t : Measure Y) := measurable_subtypeVal.comp hl
  let M : Measure Y := P.bind fun t => (l t : Measure Y)
  have hM : ∀ s, MeasurableSet s → M s = ∫⁻ t, (l t : Measure Y) s ∂P := fun s hs =>
    Measure.bind_apply hs hl'.aemeasurable
  have : IsFiniteMeasure M := ⟨by
    rw [hM _ MeasurableSet.univ]
    simp [measure_lt_top]⟩
  obtain ⟨δ, hδ0, hδ⟩ := ENNReal.exists_pos_sum_of_countable' hε ℕ
  let u : ℕ → ℝ≥0∞ := fun n => ((n : ℝ≥0∞) + 1)⁻¹
  have hu0 : ∀ n, u n ≠ 0 := fun n => ENNReal.inv_ne_zero.2 (by finiteness)
  have hut : ∀ n, u n ≠ ⊤ := fun n => ENNReal.inv_ne_top.2 (by simp)
  have hK : ∀ n, ∃ K : Set Y, IsCompact K ∧ M Kᶜ < δ n * u n := fun n => by
    obtain ⟨K, -, hKc, hK⟩ := (MeasurableSet.univ (α := Y)).exists_isCompact_sdiff_lt
      (measure_ne_top M _) (ε := δ n * u n) (mul_ne_zero (hδ0 n).ne' (hu0 n))
    exact ⟨K, hKc, by rwa [← compl_eq_univ_sdiff] at hK⟩
  choose K hKc hKm using hK
  let S : Set (ProbabilityMeasure Y) := {η | ∀ n, (η : Measure Y) (K n)ᶜ ≤ u n}
  refine ⟨closure S, isCompact_closure_of_isTightMeasureSet ?_, ?_⟩
  · refine isTightMeasureSet_iff_exists_isCompact_measure_compl_le.2 fun e he => ?_
    obtain ⟨n, hn⟩ := ENNReal.exists_inv_nat_lt he.ne'
    refine ⟨K n, hKc n, ?_⟩
    rintro _ ⟨η, hη, rfl⟩
    exact (hη n).trans ((ENNReal.inv_le_inv.2 le_self_add).trans hn.le)
  · have h1 : {t | l t ∉ closure S} ⊆ ⋃ n, {t | u n ≤ (l t : Measure Y) (K n)ᶜ} := by
      intro t ht
      have h2 : l t ∉ S := fun h => ht (subset_closure h)
      simp only [S, mem_ofPred_eq, not_forall, not_le] at h2
      obtain ⟨n, hn⟩ := h2
      exact mem_iUnion.2 ⟨n, hn.le⟩
    refine (measure_mono h1).trans ((measure_iUnion_le _).trans ?_)
    refine (tsum_le_tsum fun n => ?_).trans hδ.le
    have hm := (hKc n).measurableSet.compl
    have h3 := mul_meas_ge_le_lintegral (μ := P) ((Measure.measurable_coe hm).comp hl') (u n)
    simp only [Function.comp_def] at h3
    rw [← hM _ hm] at h3
    refine (ENNReal.mul_le_mul_iff_left (hu0 n) (hut n)).1 ?_
    rw [mul_comm]
    exact h3.trans (hKm n).le

end Laws

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)} {𝔐 : SurfaceModel g κ A}
  {I : StratumInputs 𝔐 μ}

/-- **the planes `S(η)` are upper semicontinuous on the labels** ("These multiples stabilize the
limiting label, by joint continuity at its complete points, which form a set of full measure",
tex 2338–2339) -/
theorem mem_SK_of_tendsto (F : I.RelModelIn) {η : ℕ → ProbabilityMeasure (unitAreaLocus A)}
    {η₀ : ProbabilityMeasure (unitAreaLocus A)}
    (h : ∀ n, I.LabelFacts (η n : Measure (unitAreaLocus A)))
    (h₀ : I.LabelFacts (η₀ : Measure (unitAreaLocus A))) (hη : Tendsto η atTop (𝓝 η₀))
    {w : ℕ → EuclideanSpace ℝ (Fin F.dk)} {w₀ : EuclideanSpace ℝ (Fin F.dk)}
    (hw : Tendsto w atTop (𝓝 w₀))
    (hm : ∀ n, w n ∈ I.SK F.eK (η n : Measure (unitAreaLocus A))) :
    w₀ ∈ I.SK F.eK (η₀ : Measure (unitAreaLocus A)) := by
  have := Labels.polishSpace_unitAreaLocus (g := g) (κ := κ) (A := A)
  let _ := TopologicalSpace.upgradeIsCompletelyMetrizable (unitAreaLocus A)
  rw [I.SK_eq_lineal]
  intro t
  refine (I.mem_StK_iff_map_eq F.hdeck F.J F.eK _ h₀.hgood h₀.hC _).2 ?_
  refine map_eq_of_tendsto_of_map_eq (R := fun w x => F.J.map (F.eK w, x))
    (I.measurable_relMap F.J F.eK) hη (hw.const_smul t) (fun n => ?_)
    (I.ae_continuousAt_relMap F.J F.eK _ h₀.hgood h₀.hC _)
  refine (I.mem_StK_iff_map_eq F.hdeck F.J F.eK _ (h n).hgood (h n).hC _).1 ?_
  have h1 := hm n
  rw [I.SK_eq_lineal] at h1
  exact h1 t

/-- **the planes `Q(η) = K ⊖ S(η)` have a closed graph on labels with one dimension of `S(η)`** -/
theorem mem_orth_of_tendsto (F : I.RelModelIn) {s : ℕ}
    {η : ℕ → ProbabilityMeasure (unitAreaLocus A)} {η₀ : ProbabilityMeasure (unitAreaLocus A)}
    (h : ∀ n, I.LabelFacts (η n : Measure (unitAreaLocus A)))
    (h₀ : I.LabelFacts (η₀ : Measure (unitAreaLocus A))) (hη : Tendsto η atTop (𝓝 η₀))
    (hs : ∀ n, Module.finrank ℝ (I.SK F.eK (η n : Measure (unitAreaLocus A))) = s)
    (hs₀ : Module.finrank ℝ (I.SK F.eK (η₀ : Measure (unitAreaLocus A))) = s)
    {v : ℕ → EuclideanSpace ℝ (Fin F.dk)} {v₀ : EuclideanSpace ℝ (Fin F.dk)}
    (hv : Tendsto v atTop (𝓝 v₀))
    (hm : ∀ n, v n ∈ (I.SK F.eK (η n : Measure (unitAreaLocus A)))ᗮ) :
    v₀ ∈ (I.SK F.eK (η₀ : Measure (unitAreaLocus A)))ᗮ := by
  let V := EuclideanSpace ℝ (Fin F.dk)
  let b : ∀ n, OrthonormalBasis (Fin s) ℝ (I.SK F.eK (η n : Measure (unitAreaLocus A))) :=
    fun n => (stdOrthonormalBasis ℝ _).reindex (finCongr (hs n))
  let B : ℕ → Fin s → V := fun n i => (b n i : V)
  have hBo : ∀ n, Orthonormal ℝ (B n) := fun n =>
    (b n).orthonormal.comp_linearIsometry (Submodule.subtypeₗᵢ _)
  have hBc : ∀ n, B n ∈ Set.pi univ fun _ : Fin s => closedBall (0 : V) 1 := fun n i _ => by
    rw [mem_closedBall_zero_iff]; exact ((hBo n).1 i).le
  obtain ⟨B₀, -, φ, hφ, hl⟩ :=
    (isCompact_univ_pi fun _ : Fin s => isCompact_closedBall (0 : V) 1).tendsto_subseq hBc
  have hli : ∀ i, Tendsto (fun n => B (φ n) i) atTop (𝓝 (B₀ i)) := fun i =>
    (tendsto_pi_nhds.1 hl) i
  have hB₀ : Orthonormal ℝ B₀ := by
    rw [orthonormal_iff_ite]
    intro i j
    refine tendsto_nhds_unique ((hli i).inner (hli j)) ?_
    simp_rw [orthonormal_iff_ite.1 (hBo _) i j]
    exact tendsto_const_nhds
  have hmem : ∀ i, B₀ i ∈ I.SK F.eK (η₀ : Measure (unitAreaLocus A)) := fun i =>
    mem_SK_of_tendsto F (fun n => h (φ n)) h₀ (hη.comp hφ.tendsto_atTop) (hli i)
      fun n => (b (φ n) i).2
  have hspan : Submodule.span ℝ (range B₀) = I.SK F.eK (η₀ : Measure (unitAreaLocus A)) := by
    refine Submodule.eq_of_le_of_finrank_eq
      (Submodule.span_le.2 (by rintro _ ⟨i, rfl⟩; exact hmem i)) ?_
    rw [finrank_span_eq_card hB₀.linearIndependent, Fintype.card_fin, hs₀]
  rw [← hspan, Submodule.mem_orthogonal]
  intro w hw
  induction hw using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    refine tendsto_nhds_unique ((hli i).inner (hv.comp hφ.tendsto_atTop)) ?_
    have : ∀ n, inner ℝ (B (φ n) i) ((v ∘ φ) n) = 0 := fun n =>
      (Submodule.mem_orthogonal _ _).1 (hm (φ n)) _ (b (φ n) i).2
    simp_rw [this]
    exact tendsto_const_nhds
  | zero => exact inner_zero_left _
  | add x y _ _ hx hy => rw [inner_add_left, hx, hy, add_zero]
  | smul a x _ hx => rw [inner_smul_left, hx, mul_zero]

/-- **The compact graph of generic points exists** (tex 2321–2325, 4826): the sets `C`, `Γg` of
`GraphModel` with the fields `hC, hlab, hQ, hΓ, hΓg`, for a measurable family `(l t, y t)` of labels
and points, up to a set of parameters of mass `≤ ε`.  Hypotheses at almost every parameter: the
label facts, one dimension of `S(l t)` (the stage set fixes it, tex 2304–2305), and `y t` is a
single-branch point with complete lifts, generic for `l t` -/
theorem exists_graph (F : I.RelModelIn) {T : Type*} [MeasurableSpace T] [StandardBorelSpace T]
    (P : Measure T) [IsFiniteMeasure P] {l : T → ProbabilityMeasure (unitAreaLocus A)}
    (hl : Measurable l) {y : T → unitAreaLocus A} (hy : Measurable y) (s : ℕ)
    (hlab : ∀ᵐ t ∂P, I.LabelFacts (l t : Measure (unitAreaLocus A)))
    (hs : ∀ᵐ t ∂P, Module.finrank ℝ (I.SK F.eK (l t : Measure (unitAreaLocus A))) = s)
    (hgen : ∀ᵐ t ∂P, y t ∈ I.G.good ∧
      (∀ p : I.G.Mt, I.G.pr p = y t → I.G.comp p ∈ I.G.completeC) ∧
      ∀ f : unitAreaLocus A →ᵇ ℝ, Tendsto (fun R : ℝ =>
        (∫ r in (0 : ℝ)..R, f (SL2.uSL r • y t)) / R) atTop
        (𝓝 (∫ x, f x ∂(l t : Measure (unitAreaLocus A)))))
    {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ (C : Set (ProbabilityMeasure (unitAreaLocus A)))
      (Γg : Set (ProbabilityMeasure (unitAreaLocus A) × unitAreaLocus A)),
      IsCompact C ∧ (∀ η ∈ C, I.LabelFacts (η : Measure (unitAreaLocus A))) ∧
      (∀ (η : ℕ → ProbabilityMeasure (unitAreaLocus A))
        (η₀ : ProbabilityMeasure (unitAreaLocus A)) (v : ℕ → EuclideanSpace ℝ (Fin F.dk))
        (v₀ : EuclideanSpace ℝ (Fin F.dk)),
        (∀ n, η n ∈ C) → η₀ ∈ C → Tendsto η atTop (𝓝 η₀) → Tendsto v atTop (𝓝 v₀) →
        (∀ n, v n ∈ (I.SK F.eK (η n : Measure (unitAreaLocus A)))ᗮ) →
        v₀ ∈ (I.SK F.eK (η₀ : Measure (unitAreaLocus A)))ᗮ) ∧
      IsCompact Γg ∧
      (∀ q ∈ Γg, q.2 ∈ I.G.good ∧
        (∀ p : I.G.Mt, I.G.pr p = q.2 → I.G.comp p ∈ I.G.completeC) ∧
        ∀ f : unitAreaLocus A →ᵇ ℝ, Tendsto (fun R : ℝ =>
          (∫ r in (0 : ℝ)..R, f (SL2.uSL r • q.2)) / R) atTop
          (𝓝 (∫ x, f x ∂(q.1 : Measure (unitAreaLocus A))))) ∧
      P {t | ¬ (l t ∈ C ∧ (l t, y t) ∈ Γg)} ≤ ε := by
  classical
  have := Labels.polishSpace_unitAreaLocus (g := g) (κ := κ) (A := A)
  obtain ⟨ι, _, Φ, hΦc, hΦm, hΦi⟩ := exists_sep_map (unitAreaLocus A)
  have hε3 : ε / 3 ≠ 0 := (ENNReal.div_pos hε (by norm_num)).ne'
  obtain ⟨𝒦, h𝒦c, h𝒦⟩ := exists_compact_laws P hl hε3
  let _ := upgradeStandardBorel T
  let f : T → (ι → ℝ≥0) × unitAreaLocus A := fun t => (Φ (l t), y t)
  have hf : Measurable f := (hΦm.comp hl).prodMk hy
  obtain ⟨K₁, hK₁c, hK₁f, hK₁⟩ := SheetsScales.lusin_compact P hf hε3
  have hall := hlab.and (hs.and hgen)
  let Bd := toMeasurable P {t | ¬ (I.LabelFacts (l t : Measure (unitAreaLocus A)) ∧
    Module.finrank ℝ (I.SK F.eK (l t : Measure (unitAreaLocus A))) = s ∧ (y t ∈ I.G.good ∧
      (∀ p : I.G.Mt, I.G.pr p = y t → I.G.comp p ∈ I.G.completeC) ∧
      ∀ f : unitAreaLocus A →ᵇ ℝ, Tendsto (fun R : ℝ =>
        (∫ r in (0 : ℝ)..R, f (SL2.uSL r • y t)) / R) atTop
        (𝓝 (∫ x, f x ∂(l t : Measure (unitAreaLocus A))))))}
  have hBd0 : P Bd = 0 := (measure_toMeasurable _).trans hall
  obtain ⟨K₂, hK₂s, hK₂c, hK₂⟩ :=
    (measurableSet_toMeasurable P _ : MeasurableSet Bd).compl.exists_isCompact_sdiff_lt
      (measure_ne_top P _) hε3
  have hgood : ∀ t ∈ K₂, _ := fun t ht => not_not.1 fun h =>
    hK₂s ht (subset_toMeasurable P _ h)
  let Z := f '' (K₁ ∩ K₂)
  have hZ : IsCompact Z := (hK₁c.inter hK₂c).image_of_continuousOn (hK₁f.mono inter_subset_left)
  let Γg : Set (ProbabilityMeasure (unitAreaLocus A) × unitAreaLocus A) :=
    {q | q.1 ∈ 𝒦 ∧ (Φ q.1, q.2) ∈ Z}
  have hΓ : IsCompact Γg := by
    refine (h𝒦c.prod (hZ.image continuous_snd)).of_isClosed_subset ?_
      fun q hq => ⟨hq.1, _, hq.2, rfl⟩
    exact (h𝒦c.isClosed.preimage continuous_fst).inter
      (hZ.isClosed.preimage (by fun_prop :
        Continuous fun q : ProbabilityMeasure (unitAreaLocus A) × unitAreaLocus A =>
          (Φ q.1, q.2)))
  have hΓt : ∀ q ∈ Γg, ∃ t ∈ K₂, l t = q.1 ∧ y t = q.2 := by
    rintro q ⟨-, t, ht, htq⟩
    exact ⟨t, ht.2, hΦi (congrArg Prod.fst htq), congrArg Prod.snd htq⟩
  have hCt : ∀ η ∈ Prod.fst '' Γg, I.LabelFacts (η : Measure (unitAreaLocus A)) ∧
      Module.finrank ℝ (I.SK F.eK (η : Measure (unitAreaLocus A))) = s := by
    rintro _ ⟨q, hq, rfl⟩
    obtain ⟨t, ht, h1, -⟩ := hΓt q hq
    rw [← h1]
    exact ⟨(hgood t ht).1, (hgood t ht).2.1⟩
  refine ⟨Prod.fst '' Γg, Γg, hΓ.image continuous_fst, fun η hη => (hCt η hη).1, ?_, hΓ, ?_, ?_⟩
  · intro η η₀ v v₀ h h₀ hη hv hm
    exact mem_orth_of_tendsto F (fun n => (hCt _ (h n)).1) (hCt _ h₀).1 hη
      (fun n => (hCt _ (h n)).2) (hCt _ h₀).2 hv hm
  · intro q hq
    obtain ⟨t, ht, h1, h2⟩ := hΓt q hq
    rw [← h1, ← h2]
    exact (hgood t ht).2.2
  · have hsub : {t | ¬ (l t ∈ Prod.fst '' Γg ∧ (l t, y t) ∈ Γg)} ⊆
        {t | l t ∉ 𝒦} ∪ (K₁ᶜ ∪ (Bd ∪ (Bdᶜ \ K₂))) := by
      intro t ht
      by_contra h
      simp only [mem_union, not_or, mem_compl_iff, not_not, mem_ofPred_eq, Set.mem_sdiff,
        not_and] at h
      have h1 : (l t, y t) ∈ Γg := ⟨h.1, t, ⟨h.2.1, h.2.2.2 h.2.2.1⟩, rfl⟩
      exact ht ⟨⟨_, h1, rfl⟩, h1⟩
    refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
    have h2 : P (K₁ᶜ ∪ (Bd ∪ (Bdᶜ \ K₂))) ≤ ε / 3 + ε / 3 :=
      (measure_union_le _ _).trans (add_le_add hK₁.le ((measure_union_le _ _).trans
        (by rw [hBd0, zero_add]; exact hK₂.le)))
    calc _ ≤ ε / 3 + (ε / 3 + ε / 3) := add_le_add h𝒦 h2
      _ = ε := by rw [← add_assoc]; exact ENNReal.add_thirds ε

/-! ## The graph of a stage -/

/-- **the label as a law** (the point mass at `x` where `lab x` is not a probability measure, a
null set for a labelling) -/
noncomputable def labPM {Y : Type*} [MeasurableSpace Y] (lab : Y → Measure Y) (x : Y) :
    ProbabilityMeasure Y :=
  open Classical in
  ⟨if lab x univ = 1 then lab x else Measure.dirac x, by
    split_ifs with h
    · exact ⟨h⟩
    · exact Measure.dirac.isProbabilityMeasure⟩

lemma labPM_coe {Y : Type*} [MeasurableSpace Y] {lab : Y → Measure Y} {x : Y}
    (h : IsProbabilityMeasure (lab x)) : (labPM lab x : Measure Y) = lab x :=
  ite_eq_left h.measure_univ

lemma measurable_labPM {Y : Type*} [MeasurableSpace Y] {lab : Y → Measure Y}
    (hlab : Measurable lab) : Measurable (labPM lab) :=
  Measurable.subtype_mk (Measurable.ite
    ((Measure.measurable_coe MeasurableSet.univ).comp hlab (measurableSet_singleton 1))
    hlab Measure.measurable_dirac)

/-- the dimension of `S(η)` in the Euclidean coordinates of `K` -/
lemma finrank_SK (F : I.RelModelIn) (η : Measure (unitAreaLocus A)) :
    Module.finrank ℝ (I.SK F.eK η) = Module.finrank ℝ (I.relStab η) := by
  have hi : Function.Injective (I.incK F.eK).toLinearMap := fun a b h =>
    F.eK.injective (Subtype.ext h)
  have h1 : (I.SK F.eK η).map (I.incK F.eK).toLinearMap = I.relStab η := by
    refine (Submodule.map_comap_eq _ _).trans (inf_eq_right.2 fun v hv => ?_)
    exact ⟨F.eK.symm ⟨v, I.relStab_le_K η hv⟩, by simp [StratumInputs.incK]⟩
  rw [← h1]
  exact (LinearEquiv.finrank_eq (Submodule.equivMapOfInjective _ hi _))

/-- **the label facts hold at almost every exceptional label**: `hU` by ergodicity, `hgood`, `hC`
through `ν = ∫ lab dν`, `hgen` is Corollary 4.5 for the label -/
theorem ae_labelFacts (ν : Measure (unitAreaLocus A))
    (hU : ∀ s : ℝ, ν.map (fun y => SL2.uSL s • y) = ν) [IsProbabilityMeasure ν]
    (hνg : ∀ᵐ x ∂ν, x ∈ I.G.good)
    (hνC : ∀ᵐ x ∂ν, ∀ q : I.G.Mt, I.G.pr q = x → I.G.comp q ∈ I.G.completeC)
    {lab : unitAreaLocus A → Measure (unitAreaLocus A)} (hlab : IsLabelling ν lab)
    (hgen : ∀ᵐ z ∂ν, ∀ f : unitAreaLocus A →ᵇ ℝ, Tendsto (fun T : ℝ =>
      (∫ t in (0 : ℝ)..T, ∫ x, f (SL2.aSL (-t) • x) ∂(lab z)) / T) atTop (𝓝 (∫ x, f x ∂μ))) :
    ∀ᵐ z ∂ν, BackwardMoments.IsExceptional id μ (lab z) → I.LabelFacts (lab z) := by
  have hbind := eq_bind_of_isLabel ν hU lab hlab.2
  filter_upwards [hgen, hlab.2, ae_ae_of_bind ν lab hlab.1 hbind hνg,
    ae_ae_of_bind ν lab hlab.1 hbind hνC] with z h1 h2 h3 h4 h5
  obtain ⟨hprob, herg, -⟩ := h2
  exact ⟨StratumInputs.map_uSL_of_ergodic (lab z), h3, h4, h1, h5⟩

/-- **The compact terminal graph of a stage** (tex 2321–2325, 4826–4827): compact sets `C` of labels
and `Γg` of pairs (label, generic point) with the fields of `GraphModel` about them, such that the
pair (label of `ω`, `ω`) lies in them for all sources `ω` outside a set of stage mass `≤ ε`.  It
exists for every `ε ≠ 0` (`exists_stageGraph`) -/
structure StageGraph (F : I.RelModelIn) (ν : Measure (unitAreaLocus A))
    (lab : unitAreaLocus A → Measure (unitAreaLocus A)) (S : Set (Measure (unitAreaLocus A)))
    (ε : ℝ≥0∞) where
  C : Set (ProbabilityMeasure (unitAreaLocus A))
  Γg : Set (ProbabilityMeasure (unitAreaLocus A) × unitAreaLocus A)
  hC : IsCompact C
  hlab : ∀ η ∈ C, I.LabelFacts (η : Measure (unitAreaLocus A))
  hQ : ∀ (η : ℕ → ProbabilityMeasure (unitAreaLocus A))
      (η₀ : ProbabilityMeasure (unitAreaLocus A)) (v : ℕ → EuclideanSpace ℝ (Fin F.dk))
      (v₀ : EuclideanSpace ℝ (Fin F.dk)),
      (∀ n, η n ∈ C) → η₀ ∈ C → Tendsto η atTop (𝓝 η₀) → Tendsto v atTop (𝓝 v₀) →
      (∀ n, v n ∈ (I.SK F.eK (η n : Measure (unitAreaLocus A)))ᗮ) →
      v₀ ∈ (I.SK F.eK (η₀ : Measure (unitAreaLocus A)))ᗮ
  hΓ : IsCompact Γg
  hΓg : ∀ q ∈ Γg, q.2 ∈ I.G.good ∧
      (∀ p : I.G.Mt, I.G.pr p = q.2 → I.G.comp p ∈ I.G.completeC) ∧
      ∀ f : unitAreaLocus A →ᵇ ℝ, Tendsto (fun R : ℝ =>
        (∫ r in (0 : ℝ)..R, f (SL2.uSL r • q.2)) / R) atTop
        (𝓝 (∫ x, f x ∂(q.1 : Measure (unitAreaLocus A))))
  hloss : StratumDisc2.stageMeas ν lab S
    {ω | ¬ (labPM lab ω ∈ C ∧ (labPM lab ω, ω) ∈ Γg)} ≤ ε

/-- **The parameters of the rows of a patch** (D/C, the fields of `GraphModel` other than the graph;
quotes there).

Classes: `hB` (C): the compact parameter set (tex 4804–4812); `hlbl, hpar` (D): measurability of the
label of a row, tied to the patches in `RelRest.FcP`, and of its parameter map; `hcrd` (D): the
coordinates in an orthonormal basis of `Q`, a projection -/
structure RowPar (F : I.RelModelIn) (Dat : Type) [MeasurableSpace Dat] (pc k : ℕ) where
  B : Set (ℝ × EuclideanSpace ℝ (Fin F.dk))
  hB : IsCompact B
  lbl : Dat → ProbabilityMeasure (unitAreaLocus A)
  hlbl : Measurable lbl
  par : Dat → (Fin (pc + 1) → ℝ) → ℝ × EuclideanSpace ℝ (Fin F.dk)
  hpar : Measurable fun q : Dat × (Fin (pc + 1) → ℝ) => par q.1 q.2
  crd : Dat → EuclideanSpace ℝ (Fin F.dk) →L[ℝ] (Fin k → ℝ)
  hcrd : ∀ w z, ‖crd w z‖ ≤ ‖z‖

/-- the list model of a patch from the graph of the stage and the parameters of the rows -/
def StageGraph.model {F : I.RelModelIn} {ν : Measure (unitAreaLocus A)}
    {lab : unitAreaLocus A → Measure (unitAreaLocus A)} {S : Set (Measure (unitAreaLocus A))}
    {ε : ℝ≥0∞} (Gr : StageGraph F ν lab S ε) {Dat : Type} [MeasurableSpace Dat] {pc k : ℕ}
    (R : RowPar F Dat pc k) : GraphModel I F Dat pc k :=
  { Gr, R with }

/-- the sources with a genuine terminal point form a measurable set -/
theorem StageGraph.measurableSet {F : I.RelModelIn} {ν : Measure (unitAreaLocus A)}
    {lab : unitAreaLocus A → Measure (unitAreaLocus A)} {S : Set (Measure (unitAreaLocus A))}
    {ε : ℝ≥0∞} (Gr : StageGraph F ν lab S ε) (hlab : Measurable lab) :
    MeasurableSet {ω | labPM lab ω ∈ Gr.C ∧ (labPM lab ω, ω) ∈ Gr.Γg} := by
  have := Labels.polishSpace_unitAreaLocus (g := g) (κ := κ) (A := A)
  have h1 := measurableSet_preimage_compact Gr.hΓ (measurable_labPM hlab) measurable_id
  have h2 := measurableSet_preimage_compact (Gr.hC.prod (isCompact_singleton (x := (0 : ℝ))))
    (measurable_labPM hlab) (measurable_const (a := (0 : ℝ)))
  convert h2.inter h1 using 1
  ext ω
  simp

/-- **The compact terminal graph of a stage exists** (tex 2321–2325, 4826–4827).  For a stage set
`S` of exceptional labels with `dim S(η) = s` there is a graph for every loss `ε ≠ 0` -/
theorem exists_stageGraph (F : I.RelModelIn) (ν : Measure (unitAreaLocus A))
    (hU : ∀ s : ℝ, ν.map (fun y => SL2.uSL s • y) = ν) [IsProbabilityMeasure ν]
    (hνg : ∀ᵐ x ∂ν, x ∈ I.G.good)
    (hνC : ∀ᵐ x ∂ν, ∀ q : I.G.Mt, I.G.pr q = x → I.G.comp q ∈ I.G.completeC)
    {lab : unitAreaLocus A → Measure (unitAreaLocus A)} (hlab : IsLabelling ν lab)
    (hgen : ∀ᵐ z ∂ν, ∀ f : unitAreaLocus A →ᵇ ℝ, Tendsto (fun T : ℝ =>
      (∫ t in (0 : ℝ)..T, ∫ x, f (SL2.aSL (-t) • x) ∂(lab z)) / T) atTop (𝓝 (∫ x, f x ∂μ)))
    {S : Set (Measure (unitAreaLocus A))} (hSm : MeasurableSet S) (s : ℕ)
    (hSe : ∀ η ∈ S, BackwardMoments.IsExceptional id μ η)
    (hSs : ∀ η ∈ S, Module.finrank ℝ (I.relStab η) = s) [hS0 : Fact (ν (lab ⁻¹' S) ≠ 0)]
    {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    Nonempty (StageGraph F ν lab S ε) := by
  have := Labels.polishSpace_unitAreaLocus (g := g) (κ := κ) (A := A)
  have hac : ∀ {p : unitAreaLocus A → Prop}, (∀ᵐ x ∂ν, p x) →
      ∀ᵐ x ∂StratumDisc2.stageMeas ν lab S, p x := fun h => StratumDisc2.stageMeas_ac ν h
  have hSae : ∀ᵐ x ∂StratumDisc2.stageMeas ν lab S, lab x ∈ S :=
    Measure.ae_smul_measure (ae_restrict_mem (hlab.1 hSm)) _
  have hP : ∀ᵐ x ∂StratumDisc2.stageMeas ν lab S,
      (labPM lab x : Measure (unitAreaLocus A)) = lab x :=
    (hac hlab.2).mono fun x hx => labPM_coe hx.1
  have h1 : ∀ᵐ x ∂StratumDisc2.stageMeas ν lab S,
      I.LabelFacts (labPM lab x : Measure (unitAreaLocus A)) := by
    filter_upwards [hP, hSae, hac (ae_labelFacts ν hU hνg hνC hlab hgen)] with x h1 h2 h3
    rw [h1]
    exact h3 (hSe _ h2)
  have h2 : ∀ᵐ x ∂StratumDisc2.stageMeas ν lab S,
      Module.finrank ℝ (I.SK F.eK (labPM lab x : Measure (unitAreaLocus A))) = s := by
    filter_upwards [hP, hSae] with x h1 h2
    rw [h1, finrank_SK]
    exact hSs _ h2
  obtain ⟨C, Γg, k1, k2, k3, k4, k5, k6⟩ := exists_graph F (StratumDisc2.stageMeas ν lab S)
    (measurable_labPM hlab.1) measurable_id s h1 h2 (by
      filter_upwards [hP, hac hνg, hac hνC, hac hlab.2] with x h1 h2 h3 h4
      rw [h1]
      refine ⟨h2, h3, fun f => ?_⟩
      simpa only [id, div_eq_inv_mul] using h4.2.2 f) hε
  exact ⟨⟨C, Γg, k1, k2, k3, k4, k5, k6⟩⟩

/-- **The compact terminal graph of a stage, under the hypotheses of Theorem 1.10**: as
`exists_stageGraph`, with the almost-sure facts derived (`ae_good_of_heights`,
`ae_label_backward_generic_Cb`); `hνC` is a premise of the clause `hgeomRel` -/
theorem exists_stageGraph_stratum [𝔐.CoverFacts] (F : I.RelModelIn) (FI : FlatInputs I.G)
    (hg : 2 ≤ g) (hκ : ∀ i, 1 ≤ κ i) (x₀ : unitAreaLocus A)
    (hsupp : μ.support = closure (MulAction.orbit SL(2, ℝ) x₀))
    (hdich : BackwardMoments.SupportDichotomy g κ A 𝔐 x₀)
    (huniq : BackwardMoments.AffineUnique g κ A x₀ μ) (hmb : MultBranchInLoci 𝔐 x₀ I.G)
    (ν : Measure (unitAreaLocus A)) [IsProbabilityMeasure ν]
    (hνM : ν (closure (MulAction.orbit SL(2, ℝ) x₀))ᶜ = 0)
    (hU : ∀ s : ℝ, ν.map (fun y => SL2.uSL s • y) = ν)
    (hheight : ∀ N ∈ 𝔐.excludedLoci x₀, ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ j : ℕ,
      ∫⁻ y, 𝔐.height hg hκ N y ∂(ν.map fun y => SL2.aSL (-(j : ℝ)) • y) ≤ C)
    (hνC : ∀ᵐ x ∂ν, ∀ q : I.G.Mt, I.G.pr q = x → I.G.comp q ∈ I.G.completeC)
    {lab : unitAreaLocus A → Measure (unitAreaLocus A)} (hlab : IsLabelling ν lab)
    {S : Set (Measure (unitAreaLocus A))} (hSm : MeasurableSet S) (s : ℕ)
    (hSe : ∀ η ∈ S, BackwardMoments.IsExceptional id μ η)
    (hSs : ∀ η ∈ S, Module.finrank ℝ (I.relStab η) = s) [hS0 : Fact (ν (lab ⁻¹' S) ≠ 0)]
    {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    Nonempty (StageGraph F ν lab S ε) :=
  exists_stageGraph F ν hU (ae_good_of_heights hg hκ 𝔐 x₀ hsupp I.G hmb
    (BackwardMoments.lociCountable hg hκ 𝔐) ν hνM hheight) hνC hlab
    (I.ae_label_backward_generic_Cb FI hg hκ x₀ F.hμ F.herg hsupp hdich huniq hmb ν hνM hU hheight
      lab hlab) hSm s hSe hSs hε

/-! ## The retention of the partners -/

section Partner

open StratumCharts StageChartsV2

variable {Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)} {p : ℕ}

/-- **The earlier points discarded as partners** (tex 4788–4789, 4826–4827: "Include … the generic
points in the compact terminal graph"): outside the compact restriction `Kr`, off the complete
plaques, or with a terminal point `θ_j(a, x) = a_j pr(ev(a, x))` (`j` the time of the datum)
outside the set `T` of the points over the graph -/
def badSet (P : PlaqueAtlas I.G Wf p) (Kr : Set ((ℕ × P.𝒜) × (Fin p → ℝ)))
    (T : Set (unitAreaLocus A)) : Set ((ℕ × P.𝒜) × (Fin p → ℝ)) :=
  {ζ | ¬ (ζ ∈ Kr ∧ ζ ∈ PlaqueAtlasT.hitReg P ζ.1.1 ∧ PlaqueAtlasT.toZero P ζ.1.1 ζ ∈ T)}

theorem measurableSet_badSet (P : PlaqueAtlas I.G Wf p) {Kr : Set ((ℕ × P.𝒜) × (Fin p → ℝ))}
    (hKr : MeasurableSet Kr) {T : Set (unitAreaLocus A)} (hT : MeasurableSet T) :
    MeasurableSet (badSet P Kr T) := by
  have h : badSet P Kr T = (Kr ∩ ⋃ j : ℕ, PlaqueAtlasT.hitReg P j ∩
      PlaqueAtlasT.toZero P j ⁻¹' T)ᶜ := by
    ext ζ
    simp only [badSet, mem_ofPred_eq, mem_compl_iff, mem_inter_iff, mem_iUnion, mem_preimage]
    refine not_congr (and_congr_right fun _ => ⟨fun h => ⟨_, h⟩, ?_⟩)
    rintro ⟨j, h1, h2⟩
    obtain rfl : ζ.1.1 = j := h1.1
    exact ⟨h1, h2⟩
  rw [h]
  exact (hKr.inter (MeasurableSet.iUnion fun j => (PlaqueAtlasT.measurableSet_hitReg P j).inter
    (PlaqueAtlasT.measurable_toZero P j hT))).compl

/-- **the loss of the partners at a visit** is at most the loss of the compact restriction and the
loss of the graph: the earlier point of `ω` at the visit `j` is transported back to `ω` -/
theorem map_badSet_le (P : PlaqueAtlas I.G Wf p) (ρ : Measure (unitAreaLocus A))
    (hρM : ρ (μ.support)ᶜ = 0)
    (hρC : ∀ᵐ x ∂ρ, ∀ q : I.G.Mt, I.G.pr q = x → I.G.comp q ∈ I.G.completeC)
    {Kr : Set ((ℕ × P.𝒜) × (Fin p → ℝ))} (hKr : MeasurableSet Kr) {T : Set (unitAreaLocus A)}
    (hT : MeasurableSet T) (j : ℕ) :
    ρ.map (PlaqueAtlasT.earlyPt P j) (badSet P Kr T) ≤
      ρ (PlaqueAtlasT.earlyPt P j ⁻¹' Kr)ᶜ + ρ Tᶜ := by
  rw [Measure.map_apply (PlaqueAtlasT.measurable_earlyPt P j) (measurableSet_badSet P hKr hT)]
  have hsub : PlaqueAtlasT.earlyPt P j ⁻¹' badSet P Kr T ⊆
      ((PlaqueAtlasT.earlyPt P j ⁻¹' Kr)ᶜ ∪ Tᶜ) ∪
        PlaqueAtlasT.earlyPt P j ⁻¹' (PlaqueAtlasT.hitReg P j)ᶜ := by
    intro ω hω
    by_contra h
    simp only [mem_union, not_or, mem_compl_iff, not_not, mem_preimage] at h
    refine hω ⟨h.1.1, h.2, ?_⟩
    change PlaqueAtlasT.toZero P j (PlaqueAtlasT.earlyPt P j ω) ∈ T
    rw [PlaqueAtlasT.toZero_earlyPt P j ω h.2]
    exact h.1.2
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
  rw [PlaqueAtlasT.earlyPt_mem_ae P ρ hρM hρC j, add_zero]
  exact measure_union_le _ _

end Partner

end Sat10Rel
end RationalBilliards
