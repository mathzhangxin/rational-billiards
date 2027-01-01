/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec07_Leaves.ListModelFromCompact
import RationalBilliards.Lyapunov.CocycleInCover

/-!
# The list model of Lemma 7.6 from a compact graph of generic points

Paper, tex 2315–2325, 4826–4834 ("Include `S`, `Q`, `η` and the generic points in the compact
terminal graph.  By Lemma 7.6, at each fixed label the possible pairs `(-log Ω(x, y'), Γ_j(Hx/d))`
are within `ζ` of at most `M₀` pairs `(0, z_i)`").

* `GraphModel`: a compact graph `Γg` of pairs (label, generic point), the compact sets of
  labels and parameters, and the label, the parameter and the coordinates of a row.  Unlike
  `RelModelData` it has **no limit relation**: `GraphModel.model` proves it
  (`Sat6RelStage.modelOfGraph`);
* `mem_W_of_close`: a parameter `(q, z)` is possible at the level `e` when `a_q R_z y` and `y'` are
  `e`-close for two points of the graph (the form in which the terminal comparison is used);
* `measurableSet_pos`: the rows with a possible parameter form a measurable set;
* `exists_liftCompact`: the generic points of the graph have their lifts, up to deck
  transformations, in one compact set of complete points of the cover.
-/

open MeasureTheory Set Filter Matrix Metric Topology
open scoped MatrixGroups Topology BoundedContinuousFunction ENNReal NNReal

namespace RationalBilliards
namespace Sat10Rel

open Dynamics Moduli Thm18 Sat6RelStage

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)} {𝔐 : SurfaceModel g κ A}

/-- **countably many bounded continuous functions separate the laws** on a second countable
metrizable space: approximations of the finite intersections of complements of basic open sets -/
theorem exists_sep_family (Y : Type*) [TopologicalSpace Y] [SecondCountableTopology Y]
    [MeasurableSpace Y] [BorelSpace Y] [HasOuterApproxClosed Y] :
    ∃ (ι : Type) (_ : Countable ι) (f : ι → Y →ᵇ ℝ≥0), ∀ P P' : ProbabilityMeasure Y,
      (∀ i, ∫⁻ y, f i y ∂(P : Measure Y) = ∫⁻ y, f i y ∂(P' : Measure Y)) → P = P' := by
  classical
  obtain ⟨b, hbc, -, hb⟩ := TopologicalSpace.exists_countable_basis Y
  have : Countable b := hbc
  obtain ⟨enc, henc⟩ := exists_injective_nat b
  let F : Finset ℕ → Set Y := fun T => ⋂ U : b, ⋂ _ : enc U ∈ T, (U : Set Y)ᶜ
  have hF : ∀ T, IsClosed (F T) := fun T => isClosed_iInter fun U => isClosed_iInter fun _ =>
    (hb.isOpen U.2).isClosed_compl
  refine ⟨Finset ℕ × ℕ, inferInstance, fun i => (hF i.1).apprSeq i.2, fun P P' h => ?_⟩
  have h1 : ∀ T, (P : Measure Y) (F T) = (P' : Measure Y) (F T) := fun T =>
    tendsto_nhds_unique (HasOuterApproxClosed.tendsto_lintegral_apprSeq (hF T) (P : Measure Y))
      ((HasOuterApproxClosed.tendsto_lintegral_apprSeq (hF T) (P' : Measure Y)).congr
        fun n => (h (T, n)).symm)
  have : IsProbabilityMeasure (P : Measure Y) := P.2
  have : IsProbabilityMeasure (P' : Measure Y) := P'.2
  refine Subtype.ext ?_
  change (P : Measure Y) = (P' : Measure Y)
  refine ext_of_generate_finite (Set.range F) ?_ ?_ ?_ ?_
  · rw [BorelSpace.measurable_eq (α := Y), hb.borel_eq_generateFrom]
    refine le_antisymm (MeasurableSpace.generateFrom_le fun U hU => ?_)
      (MeasurableSpace.generateFrom_le ?_)
    · have h2 : F {enc ⟨U, hU⟩} = Uᶜ := by
        ext y
        simp only [F, mem_iInter, Finset.mem_singleton]
        exact ⟨fun h => h ⟨U, hU⟩ rfl, fun h V hV => by rw [henc hV]; exact h⟩
      have h3 := MeasurableSpace.measurableSet_generateFrom (s := Set.range F) ⟨_, h2⟩
      exact MeasurableSet.of_compl (m := MeasurableSpace.generateFrom (Set.range F)) h3
    · rintro _ ⟨T, rfl⟩
      rw [← hb.borel_eq_generateFrom, ← BorelSpace.measurable_eq (α := Y)]
      exact (hF T).measurableSet
  · rintro _ ⟨T, rfl⟩ _ ⟨T', rfl⟩ -
    refine ⟨T ∪ T', ?_⟩
    ext y
    simp only [F, mem_iInter, Finset.mem_union, mem_inter_iff]
    exact ⟨fun h => ⟨fun U hU => h U (Or.inl hU), fun U hU => h U (Or.inr hU)⟩,
      fun h U hU => hU.elim (h.1 U) (h.2 U)⟩
  · rintro _ ⟨T, rfl⟩
    exact h1 T
  · exact P.2.measure_univ.trans P'.2.measure_univ.symm

/-- **a compact set of pairs (law, point) has measurable preimages under measurable maps** (the
measurable structure on laws is that of the evaluations; no second countability of the space of
laws is used) -/
theorem measurableSet_preimage_compact {Y E T : Type*} [TopologicalSpace Y]
    [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y] [HasOuterApproxClosed Y]
    [TopologicalSpace E] [T2Space E] [SecondCountableTopology E] [MeasurableSpace E]
    [BorelSpace E] [MeasurableSpace T] {Z : Set (ProbabilityMeasure Y × E)} (hZ : IsCompact Z)
    {l : T → ProbabilityMeasure Y} (hl : Measurable l) {v : T → E} (hv : Measurable v) :
    MeasurableSet {t | (l t, v t) ∈ Z} := by
  obtain ⟨ι, _, f, hf⟩ := exists_sep_family Y
  let Φ : ProbabilityMeasure Y → ι → ℝ≥0 := fun P i => P.toWeakDualBCNN (f i)
  have hΦc : Continuous Φ := continuous_pi fun i =>
    ProbabilityMeasure.continuous_testAgainstNN_eval (f i)
  have hΦm : Measurable Φ := measurable_pi_iff.2 fun i => by
    simp only [Φ, ProbabilityMeasure.toWeakDualBCNN_apply]
    exact ((Measure.measurable_lintegral (by fun_prop)).comp
      measurable_subtypeVal).ennreal_toNNReal
  have hΦi : Function.Injective Φ := fun P P' h => hf P P' fun i => by
    have h1 := congrFun h i
    simp only [Φ, ProbabilityMeasure.toWeakDualBCNN_apply] at h1
    exact (ENNReal.toNNReal_eq_toNNReal_iff'
      (BoundedContinuousFunction.lintegral_lt_top_of_nnreal _ _).ne
      (BoundedContinuousFunction.lintegral_lt_top_of_nnreal _ _).ne).1 h1
  have h1 : IsCompact ((fun x : ProbabilityMeasure Y × E => (Φ x.1, x.2)) '' Z) :=
    hZ.image (by fun_prop)
  have h2 : {t | (l t, v t) ∈ Z} = (fun t => (Φ (l t), v t)) ⁻¹'
      ((fun x : ProbabilityMeasure Y × E => (Φ x.1, x.2)) '' Z) := by
    ext t
    constructor
    · intro h; exact ⟨_, h, rfl⟩
    · rintro ⟨⟨P, e⟩, h, he⟩
      have h3 := hΦi (congrArg Prod.fst he)
      have h4 : e = v t := congrArg Prod.snd he
      change P = l t at h3
      rwa [h3, h4] at h
  rw [h2]
  exact ((hΦm.comp hl).prodMk hv) h1.isClosed.measurableSet

variable (A) in
/-- a metric of the topology of the unit-area locus (the locus is Polish) -/
noncomputable def dU (a b : unitAreaLocus A) : ℝ :=
  let _ := Labels.polishSpace_unitAreaLocus (g := g) (κ := κ) (A := A)
  (TopologicalSpace.upgradeIsCompletelyMetrizable (unitAreaLocus A)).dist a b

lemma continuous_dU : Continuous fun q : unitAreaLocus A × unitAreaLocus A =>
    dU (g := g) (κ := κ) A q.1 q.2 := by
  have := Labels.polishSpace_unitAreaLocus (g := g) (κ := κ) (A := A)
  let _ := TopologicalSpace.upgradeIsCompletelyMetrizable (unitAreaLocus A)
  exact continuous_dist

lemma dU_self (a : unitAreaLocus A) : dU (g := g) (κ := κ) A a a = 0 := by
  have := Labels.polishSpace_unitAreaLocus (g := g) (κ := κ) (A := A)
  let _ := TopologicalSpace.upgradeIsCompletelyMetrizable (unitAreaLocus A)
  exact dist_self a

lemma eq_of_dU_le (a b : unitAreaLocus A) (h : dU (g := g) (κ := κ) A a b ≤ 0) : a = b := by
  have := Labels.polishSpace_unitAreaLocus (g := g) (κ := κ) (A := A)
  let _ := TopologicalSpace.upgradeIsCompletelyMetrizable (unitAreaLocus A)
  exact dist_le_zero.1 h

/-- **The compact graph of generic points of one patch, and the parameters of its rows** (D/C):
* `C, hC` (C): the compact set of labels; `hlab`: the label facts hold on it (they hold at almost
  every label); `hQ` (C, Lusin): on it the planes `Q(η)` vary continuously, "Include `S`, `Q`, `η`"
  (tex 4826);
* `Γg, hΓ, hΓg` (C, inner regularity): a compact set of pairs (label, point) whose points are
  single-branch, complete and generic for the label ("Take a compact set of generic points with
  their exceptional labels", tex 2321–2322); `B, hB` (C): a compact set of parameters;
* `lbl, par, crd` (D): the label of a row, its parameter `(-log Ω(x, y'), Γ_j(Hx/d))` and the
  coordinates of `Q`; `hlbl, hpar` measurable, `hcrd` coordinates of norm at most one -/
structure GraphModel (I : StratumInputs 𝔐 μ) (F : I.RelModelIn) (Dat : Type) [MeasurableSpace Dat]
    (pc k : ℕ) where
  C : Set (ProbabilityMeasure (unitAreaLocus A))
  hC : IsCompact C
  hlab : ∀ η ∈ C, I.LabelFacts (η : Measure (unitAreaLocus A))
  hQ : ∀ (η : ℕ → ProbabilityMeasure (unitAreaLocus A))
      (η₀ : ProbabilityMeasure (unitAreaLocus A)) (v : ℕ → EuclideanSpace ℝ (Fin F.dk))
      (v₀ : EuclideanSpace ℝ (Fin F.dk)),
      (∀ n, η n ∈ C) → η₀ ∈ C → Tendsto η atTop (𝓝 η₀) → Tendsto v atTop (𝓝 v₀) →
      (∀ n, v n ∈ (I.SK F.eK (η n : Measure (unitAreaLocus A)))ᗮ) →
      v₀ ∈ (I.SK F.eK (η₀ : Measure (unitAreaLocus A)))ᗮ
  Γg : Set (ProbabilityMeasure (unitAreaLocus A) × unitAreaLocus A)
  hΓ : IsCompact Γg
  hΓg : ∀ q ∈ Γg, q.2 ∈ I.G.good ∧
      (∀ p : I.G.Mt, I.G.pr p = q.2 → I.G.comp p ∈ I.G.completeC) ∧
      ∀ f : unitAreaLocus A →ᵇ ℝ, Tendsto (fun T : ℝ =>
        (∫ s in (0 : ℝ)..T, f (SL2.uSL s • q.2)) / T) atTop
        (𝓝 (∫ x, f x ∂(q.1 : Measure (unitAreaLocus A))))
  B : Set (ℝ × EuclideanSpace ℝ (Fin F.dk))
  hB : IsCompact B
  lbl : Dat → ProbabilityMeasure (unitAreaLocus A)
  hlbl : Measurable lbl
  par : Dat → (Fin (pc + 1) → ℝ) → ℝ × EuclideanSpace ℝ (Fin F.dk)
  hpar : Measurable fun q : Dat × (Fin (pc + 1) → ℝ) => par q.1 q.2
  crd : Dat → EuclideanSpace ℝ (Fin F.dk) →L[ℝ] (Fin k → ℝ)
  hcrd : ∀ w z, ‖crd w z‖ ≤ ‖z‖

namespace GraphModel

variable {I : StratumInputs 𝔐 μ} {F : I.RelModelIn} {Dat : Type} [MeasurableSpace Dat] {pc k : ℕ}

/-- **the list model of Lemma 7.6**: the limit relation is proved -/
noncomputable def model (D : GraphModel I F Dat pc k) : I.RelModelData F Dat pc k :=
  modelOfGraph I F D.C D.hC D.hlab D.hQ D.Γg D.hΓ D.hΓg (dU (g := g) (κ := κ) A) continuous_dU
    eq_of_dU_le D.B D.hB D.lbl D.par (fun _ => D.hpar.comp measurable_prodMk_left) D.crd D.hcrd

/-- **a parameter is possible at the level `e`** when it relates two points of the graph up to `e`
-/
theorem mem_W_of_close (D : GraphModel I F Dat pc k) {e : ℝ}
    {η : ProbabilityMeasure (unitAreaLocus A)} {q : ℝ × EuclideanSpace ℝ (Fin F.dk)}
    (hqB : q ∈ D.B) (hqQ : q.2 ∈ (I.SK F.eK (η : Measure (unitAreaLocus A)))ᗮ)
    {y y' : unitAreaLocus A} (hy : (η, y) ∈ D.Γg) (hy' : (η, y') ∈ D.Γg)
    (h : dU (g := g) (κ := κ) A (SL2.aSL q.1 • F.J.map (F.eK q.2, y)) y' ≤ e) :
    q ∈ D.model.W e η := ⟨⟨⟨y, y', hy, hy', h⟩, hqB⟩, hqQ⟩

/-- the pairs of a label and a possible parameter form a closed set -/
theorem isClosed_pos (D : GraphModel I F Dat pc k) (e : ℝ) :
    IsClosed {x : ProbabilityMeasure (unitAreaLocus A) × (ℝ × EuclideanSpace ℝ (Fin F.dk)) |
      x.1 ∈ D.C ∧ x.2 ∈ D.model.W e x.1} := by
  have := Labels.polishSpace_unitAreaLocus (g := g) (κ := κ) (A := A)
  have hCc : IsClosed D.C :=
    StratumInputs.isClosed_labels_of_isCompact (g := g) (κ := κ) D.hC
  let _ := TopologicalSpace.upgradeIsCompletelyMetrizable (unitAreaLocus A)
  refine isSeqClosed_iff_isClosed.1 fun x x₀ hx hlim => ?_
  have hη : Tendsto (fun n => (x n).1) atTop (𝓝 x₀.1) := (continuous_fst.tendsto _).comp hlim
  have hp : Tendsto (fun n => (x n).2) atTop (𝓝 x₀.2) := (continuous_snd.tendsto _).comp hlim
  have hC0 : x₀.1 ∈ D.C := hCc.mem_of_tendsto hη (Eventually.of_forall fun n => (hx n).1)
  refine ⟨hC0, ⟨?_, D.hB.isClosed.mem_of_tendsto hp
    (Eventually.of_forall fun n => (hx n).2.1.2)⟩, ?_⟩
  · choose y y' hy hy' hd using fun n => (hx n).2.1.1
    have hK2 : IsCompact (Prod.snd '' D.Γg) := D.hΓ.image continuous_snd
    obtain ⟨⟨a, a'⟩, -, φ, hφ, hl⟩ := (hK2.prod hK2).tendsto_subseq
      (x := fun n => (y n, y' n)) fun n => ⟨⟨_, hy n, rfl⟩, ⟨_, hy' n, rfl⟩⟩
    have ha : Tendsto (y ∘ φ) atTop (𝓝 a) := (continuous_fst.tendsto _).comp hl
    have ha' : Tendsto (y' ∘ φ) atTop (𝓝 a') := (continuous_snd.tendsto _).comp hl
    have hηφ := hη.comp hφ.tendsto_atTop
    have hpφ := hp.comp hφ.tendsto_atTop
    have hm : (x₀.1, a) ∈ D.Γg := D.hΓ.isClosed.mem_of_tendsto (hηφ.prodMk_nhds ha)
      (Eventually.of_forall fun n => hy (φ n))
    have hm' : (x₀.1, a') ∈ D.Γg := D.hΓ.isClosed.mem_of_tendsto (hηφ.prodMk_nhds ha')
      (Eventually.of_forall fun n => hy' (φ n))
    obtain ⟨hag, haC, -⟩ := D.hΓg _ hm
    have hmemD : (F.eK x₀.2.2, a) ∈ F.J.D := by
      obtain ⟨q, hq⟩ := I.G.pr_surj a hag.2
      rw [← hq]
      exact F.J.mem_D _ q (haC q hq) (by rw [hq]; exact hag.1)
    have h1 : Tendsto (fun n => F.J.map (F.eK (x (φ n)).2.2, y (φ n))) atTop
        (𝓝 (F.J.map (F.eK x₀.2.2, a))) := by
      refine (F.J.continuousAt_map hmemD).tendsto.comp ?_
      exact ((F.eK.continuous.tendsto _).comp ((continuous_snd.tendsto _).comp hpφ)).prodMk_nhds ha
    have h2 : Tendsto (fun n => SL2.aSL (x (φ n)).2.1 • F.J.map (F.eK (x (φ n)).2.2, y (φ n)))
        atTop (𝓝 (SL2.aSL x₀.2.1 • F.J.map (F.eK x₀.2.2, a))) :=
      ((SL2.continuous_aSL.tendsto _).comp ((continuous_fst.tendsto _).comp hpφ)).smul h1
    have h3 := (continuous_dU (g := g) (κ := κ) (A := A)).tendsto
      (SL2.aSL x₀.2.1 • F.J.map (F.eK x₀.2.2, a), a') |>.comp (h2.prodMk_nhds ha')
    exact ⟨a, a', hm, hm', le_of_tendsto h3 (Eventually.of_forall fun n => hd (φ n))⟩
  · exact D.hQ (fun n => (x n).1) x₀.1 (fun n => (x n).2.2) x₀.2.2 (fun n => (hx n).1) hC0 hη
      ((continuous_snd.tendsto _).comp hp) fun n => (hx n).2.2

/-- **the rows with a possible parameter form a measurable set** -/
theorem measurableSet_pos (D : GraphModel I F Dat pc k) (e : ℝ) :
    MeasurableSet {q : Dat × (Fin (pc + 1) → ℝ) |
      D.lbl q.1 ∈ D.C ∧ D.par q.1 q.2 ∈ D.model.W e (D.lbl q.1)} := by
  have := Labels.polishSpace_unitAreaLocus (g := g) (κ := κ) (A := A)
  have hc : IsCompact {x : ProbabilityMeasure (unitAreaLocus A) ×
      (ℝ × EuclideanSpace ℝ (Fin F.dk)) | x.1 ∈ D.C ∧ x.2 ∈ D.model.W e x.1} :=
    (D.hC.prod D.hB).of_isClosed_subset (D.isClosed_pos e) fun x hx => ⟨hx.1, hx.2.1.2⟩
  exact measurableSet_preimage_compact hc (D.hlbl.comp measurable_fst) D.hpar

/-- **a compact set of lifts of the generic points**: complete, and every lift of a point of the
graph is carried into it by a deck transformation -/
theorem exists_liftCompact (D : GraphModel I F Dat pc k) (hG : Sat7.ProperMod I.G) :
    ∃ Q₀ : Set I.G.Mt, IsCompact Q₀ ∧
      (∀ p ∈ Q₀, I.G.comp p ∈ I.G.completeC ∧ I.G.pr p ∈ I.G.good) ∧
      ∀ q ∈ D.Γg, ∀ p, I.G.pr p = q.2 → ∃ γ : I.G.Γ, γ • p ∈ Q₀ := by
  have hK2 : IsCompact (Prod.snd '' D.Γg) := D.hΓ.image continuous_snd
  obtain ⟨L, hL, h⟩ := hG _ hK2
  refine ⟨L ∩ I.G.pr ⁻¹' (Prod.snd '' D.Γg), hL.inter_right (hK2.isClosed.preimage I.G.pr_cont),
    ?_, fun q hq p hp => ?_⟩
  · rintro p ⟨-, q, hq, hqp⟩
    obtain ⟨h1, h2, -⟩ := D.hΓg q hq
    exact ⟨h2 p hqp.symm, by rw [← hqp]; exact h1⟩
  · obtain ⟨γ, hγ⟩ := h p ⟨q, hq, hp.symm⟩
    exact ⟨γ, hγ, q, hq, by rw [I.G.pr_deck, hp]⟩

end GraphModel

end Sat10Rel
end RationalBilliards
