/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec02_Criterion.Labels
import RationalBilliards.Sec07_Leaves.StagesOnStratum

/-!
# Section 7 on the stratum: the set of several branches, and Lemma 7.13

"Its multiple-branch set can be discarded on every limit" (tex 1008–1012): it is null for the
measures used, when it lies on excluded loci (`MultBranchInLoci`). Lemma 7.13: `J_x ∩ Q` is
discrete at almost every component (`hJQ_of_genericPairs`).
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups

namespace RationalBilliards
namespace Thm18

open Dynamics Moduli SectionToBox

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type*} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}

section Bind

/-- An almost sure property of `ν = ∫ lab z dν` holds almost surely for almost every `lab z`. -/
theorem ae_ae_of_bind {Z : Type*} [MeasurableSpace Z] (ν : Measure Z) (lab : Z → Measure Z)
    (hlabm : Measurable lab) (hbind : ν = ν.bind lab) {P : Z → Prop} (hP : ∀ᵐ x ∂ν, P x) :
    ∀ᵐ z ∂ν, ∀ᵐ x ∂(lab z), P x := by
  rw [hbind] at hP
  exact Measure.ae_ae_of_ae_bind hlabm.aemeasurable hP

end Bind

section Good

variable [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)}

/-- **(G) The multiple-branch set lies in the loci of `𝒜_M`** (tex 1008–1011): "Its
multiple-branch set … is closed, invariant, and locally a finite union of proper intersections in
the period charts.  The affine orbit closure of each of its points lies in it and is proper in
`𝓜`."  Every point of `M = supp μ` off the single-branch locus `Ωs` lies in a locus of `𝒜_M`
(its orbit closure, an affine invariant submanifold not containing `M`).  This is a fact of
period coordinates and of [EMM15] (orbit closures are affine), not a measure-theoretic statement;
"countability and the avoidance estimates" are *proved* below from it. -/
def MultBranchInLoci (𝔐 : SurfaceModel g κ A) (x₀ : unitAreaLocus A)
    (G : Cover (g := g) (κ := κ) μ) : Prop :=
  ∀ x ∈ μ.support, x ∉ G.Ωs → ∃ N ∈ 𝔐.excludedLoci x₀, x ∈ N

/-- **The avoidance estimates make every locus of `𝒜_M` null**: the height `f_N` is infinite
exactly on `N` (Lemma 2.1) and has finite `ν`-integral (the bound of Theorem 1.10 at `j = 0`). -/
theorem measure_excludedLocus_eq_zero (hg : 2 ≤ g) (hκ : ∀ i, 1 ≤ κ i)
    (𝔐 : SurfaceModel g κ A) [𝔐.CoverFacts] (x₀ : unitAreaLocus A) (ν : Measure (unitAreaLocus A))
    (hheight : ∀ N ∈ 𝔐.excludedLoci x₀, ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ j : ℕ,
      ∫⁻ y, 𝔐.height hg hκ N y ∂(ν.map fun y => SL2.aSL (-(j : ℝ)) • y) ≤ C)
    {N : Set (unitAreaLocus A)} (hN : N ∈ 𝔐.excludedLoci x₀) : ν N = 0 := by
  obtain ⟨C, hC, hCj⟩ := hheight N hN
  have hreg := 𝔐.isRegularHeight_height hg hκ (hN.imp id And.left)
  have hm : Measurable (𝔐.height hg hκ N) := hreg.lsc.measurable
  have h0 := hCj 0
  have hmap : (ν.map fun y : unitAreaLocus A => SL2.aSL (-((0 : ℕ) : ℝ)) • y) = ν := by
    simp only [Nat.cast_zero, neg_zero, SL2.aSL_zero, one_smul]
    exact Measure.map_id'
  rw [hmap] at h0
  have hae := ae_lt_top hm (h0.trans_lt hC.lt_top).ne
  have hset : N = {x | 𝔐.height hg hκ N x = ∞} := by
    ext x; exact (hreg.eq_top_iff x).symm
  rw [hset]
  exact measure_eq_zero_iff_ae_notMem.2 (hae.mono fun x hx h => hx.ne h)

/-- **The multiple-branch set is `ν`-null** (tex 1008–1012, "Thus countability and the avoidance
estimates exclude it"), for the measure `ν` of Theorem 1.10.

Hypotheses: `hsupp`, `hνM` (D: the setting of Theorem 1.10, `ν` carried by `M`); `hheight`
(D: the height bounds of Theorem 1.10, used at `j = 0`); `hmb` (G: `MultBranchInLoci`);
`hcount` (E/external: [EMM15, Prop. 2.16], `BackwardMoments.lociCountable`). -/
theorem ae_good_of_heights (hg : 2 ≤ g) (hκ : ∀ i, 1 ≤ κ i) (𝔐 : SurfaceModel g κ A) [𝔐.CoverFacts]
    (x₀ : unitAreaLocus A) (hsupp : μ.support = closure (MulAction.orbit SL(2, ℝ) x₀))
    (G : Cover (g := g) (κ := κ) μ) (hmb : MultBranchInLoci 𝔐 x₀ G)
    (hcount : BackwardMoments.LociCountable 𝔐)
    (ν : Measure (unitAreaLocus A)) (hνM : ν (closure (MulAction.orbit SL(2, ℝ) x₀))ᶜ = 0)
    (hheight : ∀ N ∈ 𝔐.excludedLoci x₀, ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ j : ℕ,
      ∫⁻ y, 𝔐.height hg hκ N y ∂(ν.map fun y => SL2.aSL (-(j : ℝ)) • y) ≤ C) :
    ∀ᵐ x ∂ν, x ∈ G.good := by
  have hEc : (𝔐.excludedLoci x₀).Countable := by
    refine (hcount.insert ∅).mono fun N hN => ?_
    rcases hN with rfl | ⟨hN, -⟩
    · exact mem_insert _ _
    · exact mem_insert_of_mem _ hN
  have hU : ν (⋃ N ∈ 𝔐.excludedLoci x₀, N) = 0 :=
    (measure_biUnion_null_iff hEc).2 fun N hN =>
      measure_excludedLocus_eq_zero hg hκ 𝔐 x₀ ν hheight hN
  have hsub : (G.good)ᶜ ⊆ (closure (MulAction.orbit SL(2, ℝ) x₀))ᶜ ∪
      ⋃ N ∈ 𝔐.excludedLoci x₀, N := by
    intro x hx
    by_cases hxs : x ∈ μ.support
    · right
      have hxΩ : x ∉ G.Ωs := fun h => hx ⟨h, hxs⟩
      obtain ⟨N, hN, hxN⟩ := hmb x hxs hxΩ
      exact mem_biUnion hN hxN
    · left
      rw [← hsupp]
      exact hxs
  exact measure_eq_zero_iff_ae_notMem.1 (measure_mono_null hsub
    (measure_union_null hνM hU)) |>.mono fun x hx => by simpa using hx

/-- **`ν` is the integral of its labels** for *any* measurable choice of labels: labels are unique
(`IsPositiveGeneric.unique`), so `lab` agrees `ν`-a.e. with the labels of
`Labels.exists_label_unitAreaLocus`, for which `ν = ∫ lab z dν` holds. -/
theorem eq_bind_of_isLabel (ν : Measure (unitAreaLocus A)) [IsProbabilityMeasure ν]
    (hU : ∀ s : ℝ, ν.map (fun y => SL2.uSL s • y) = ν)
    (lab : unitAreaLocus A → Measure (unitAreaLocus A))
    (hlab : ∀ᵐ z ∂ν, BackwardMoments.IsLabel (lab z) z) : ν = ν.bind lab := by
  obtain ⟨lab', -, hlab', hbind⟩ := Labels.exists_label_unitAreaLocus ν hU
  have : TopologicalSpace.PseudoMetrizableSpace (unitAreaLocus A) := by
    have := Labels.polishSpace_unitAreaLocus (g := g) (κ := κ) (A := A)
    infer_instance
  have heq : lab =ᵐ[ν] lab' := by
    filter_upwards [hlab, hlab'] with z h h'
    have := h.1
    have := h'.1
    exact BackwardMoments.IsPositiveGeneric.unique h.2.2 h'.2.2
  rw [Measure.bind, Measure.map_congr heq]
  exact hbind

end Good

/-! ### Two facts on fiber disintegrations -/

section DisintAe

variable {Y B : Type*} [MeasurableSpace Y] [MeasurableSpace B] {m : Measure Y} {π : Y → B}
  {β : Measure B} {κl : B → Measure Y}

/-- An almost sure property of the base pulls back to an almost sure property of the points. -/
theorem _root_.RationalBilliards.IsFiberDisintegration.ae_of_ae_base
    (h : IsFiberDisintegration m π β κl)
    {A : Set B} (hA : MeasurableSet A) (hae : ∀ᵐ b ∂β, b ∈ A) : ∀ᵐ x ∂m, π x ∈ A := by
  have h0 : m (π ⁻¹' Aᶜ) = 0 := by
    rw [h.measure_eq _ (h.measurable_proj hA.compl)]
    refine (lintegral_congr_ae (hae.mono fun b hb => ?_)).trans lintegral_zero
    rw [h.leaf_preimage hA.compl b, indicator_of_notMem (by simpa using hb)]
  exact measure_eq_zero_iff_ae_notMem.1 h0 |>.mono fun x hx => by simpa using hx

/-- Almost every point lies on a nonzero leaf. -/
theorem _root_.RationalBilliards.IsFiberDisintegration.ae_leaf_ne_zero
    (h : IsFiberDisintegration m π β κl) :
    ∀ᵐ x ∂m, κl (π x) ≠ 0 := by
  have hZ : MeasurableSet {b | κl b univ = 0} :=
    h.measurable_leaf univ MeasurableSet.univ (measurableSet_singleton 0)
  have h0 : m (π ⁻¹' {b | κl b univ = 0}) = 0 := by
    rw [h.measure_eq _ (h.measurable_proj hZ)]
    refine (lintegral_congr fun b => ?_).trans lintegral_zero
    rw [h.leaf_preimage hZ b]
    by_cases hb : b ∈ {b | κl b univ = 0}
    · rw [indicator_of_mem hb]; exact hb
    · rw [indicator_of_notMem hb]
  refine measure_eq_zero_iff_ae_notMem.1 h0 |>.mono fun x hx hx0 => hx ?_
  simp [hx0]

end DisintAe

/-! ### The stabilizer is closed; Lemma 7.13 -/

namespace StratumInputs

open LabelMeas

variable [hS : IsAbelianStratum g κ A] {𝔐 : SurfaceModel g κ A} {μ : Measure (unitAreaLocus A)}
  (I : StratumInputs 𝔐 μ)

/-- The counting lift of a finite measure is locally finite (injective patches, tex 2373–2374). -/
theorem isLocallyFiniteMeasure_lift (I7 : Sec7Inputs I.G) (η : Measure (unitAreaLocus A))
    [IsFiniteMeasure η] : IsLocallyFiniteMeasure (I.G.lift η) := by
  refine ⟨fun p => ?_⟩
  obtain ⟨U, hUo, hpU, hinj⟩ := I7.pr_injPatch p
  exact ⟨U, hUo.mem_nhds hpU,
    (I.G.lift_le_of_injOn η hUo.measurableSet hinj).trans_lt (measure_lt_top η univ)⟩

/-- **Fatou step for Definition 7.4.**  If `w_n → v` with `w_n` in the stabilizer, then `R_v`
does not increase the counting-lift mass of `C ∩ V` (`C` the complete locus, `V` open): a point
of `R_v⁻¹(C ∩ V)` lies in `R_{w_n}⁻¹(C ∩ V)` for all large `n` by continuity of `(w, p) ↦ R_w p`
on `K × C` (`R_cont`, tex 2266–2268), and these sets have the mass of `C ∩ V`. -/
theorem lift_preimage_le_of_tendsto (η : Measure (unitAreaLocus A))
    {w : ℕ → Fin I.G.V.dV → ℝ} {v : Fin I.G.V.dV → ℝ} (hw : ∀ n, w n ∈ I.relStabGroup η)
    (hv : v ∈ I.G.V.K) (hlim : Tendsto w atTop (𝓝 v)) {V : Set I.G.Mt} (hV : IsOpen V) :
    I.G.lift η (I.G.Rwc v ⁻¹' (I.G.comp ⁻¹' I.G.completeC ∩ V)) ≤
      I.G.lift η (I.G.comp ⁻¹' I.G.completeC ∩ V) := by
  set C := I.G.comp ⁻¹' I.G.completeC with hC
  have hCm : MeasurableSet C := I.G.measurable_comp I.G.measurableSet_completeC
  set m := I.G.lift η
  have hS : MeasurableSet (C ∩ V) := hCm.inter hV.measurableSet
  have hwK : ∀ n, w n ∈ I.G.V.K := fun n => (hw n).1
  have hmn : ∀ n, m (I.G.Rwc (w n) ⁻¹' (C ∩ V)) = m (C ∩ V) := by
    intro n
    rw [← Measure.map_apply (I.measurable_Rwc (hwK n)) hS, (hw n).2]
  -- pointwise: the preimage under the limit lies in the liminf of the preimages
  have hsub : I.G.Rwc v ⁻¹' (C ∩ V) ⊆ ⋃ N : ℕ, ⋂ n ≥ N, I.G.Rwc (w n) ⁻¹' (C ∩ V) := by
    intro p hp
    have hpC : p ∈ C := by
      have h1 := hp.1
      simp only [mem_preimage, hC, I.G.comp_Rwc] at h1
      exact h1
    have hcont : Tendsto (fun n => I.G.Rw (w n) p) atTop (𝓝 (I.G.Rw v p)) := by
      have hw' : Tendsto (fun n => (w n, p)) atTop
          (𝓝[(I.G.V.K : Set (Fin I.G.V.dV → ℝ)) ×ˢ C] (v, p)) := by
        refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n => ⟨hwK n, hpC⟩⟩
        exact hlim.prodMk_nhds tendsto_const_nhds
      exact (I.R_cont (v, p) ⟨hv, hpC⟩).tendsto.comp hw'
    have hpV : I.G.Rw v p ∈ V := by
      have h2 := hp.2
      simp only [I.G.Rwc_of_complete hpC] at h2
      exact h2
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hcont.eventually (hV.mem_nhds hpV))
    refine mem_iUnion.2 ⟨N, mem_iInter₂.2 fun n hn => ⟨?_, ?_⟩⟩
    · simp only [mem_preimage, hC, I.G.comp_Rwc]; exact hpC
    · simp only [I.G.Rwc_of_complete hpC]; exact hN n hn
  have hmono : Monotone fun N : ℕ => ⋂ n ≥ N, I.G.Rwc (w n) ⁻¹' (C ∩ V) := by
    intro a b hab
    exact subset_iInter₂ fun n hn => iInter₂_subset n (le_trans hab hn)
  calc m (I.G.Rwc v ⁻¹' (C ∩ V))
      ≤ m (⋃ N : ℕ, ⋂ n ≥ N, I.G.Rwc (w n) ⁻¹' (C ∩ V)) := measure_mono hsub
    _ = ⨆ N : ℕ, m (⋂ n ≥ N, I.G.Rwc (w n) ⁻¹' (C ∩ V)) := hmono.measure_iUnion
    _ ≤ m (C ∩ V) := iSup_le fun N =>
        (measure_mono (iInter₂_subset N (le_refl N))).trans (hmn N).le

/-- **The stabilizer of a label is closed** (Definition 7.4: "the closed subgroup of `K`
stabilizing `η` by relative translation"; the paper takes closedness for granted).  For a limit `v`
of stabilizing translations, the Fatou step applied to `v` and to `-v` (with continuity of `R_v`
on `C`, so that `C ∩ R_v⁻¹ U = C ∩ V` for an open `V`) gives `m(R_v⁻¹ U) = m(U)` for every open
`U`; locally finite measures agreeing on open sets are equal.  Off `C`, `R_v` is the identity.
Hypotheses: `I`, `I7` (G); `η` finite (D: labels are probability measures). -/
theorem isClosed_relStabGroup (I7 : Sec7Inputs I.G) (η : Measure (unitAreaLocus A))
    [IsFiniteMeasure η] : IsClosed (I.relStabGroup η : Set (Fin I.G.V.dV → ℝ)) := by
  have hloc := I.isLocallyFiniteMeasure_lift I7 η
  set C := I.G.comp ⁻¹' I.G.completeC with hC
  have hCm : MeasurableSet C := I.G.measurable_comp I.G.measurableSet_completeC
  set m := I.G.lift η
  have hKc : IsClosed (I.G.V.K : Set (Fin I.G.V.dV → ℝ)) :=
    Submodule.isClosed_of_finiteDimensional _
  refine isClosed_of_closure_subset fun v hv => ?_
  obtain ⟨w, hw, hlim⟩ := mem_closure_iff_seq_limit.1 hv
  have hvK : v ∈ I.G.V.K := hKc.mem_of_tendsto hlim (Eventually.of_forall fun n => (hw n).1)
  have hnvK : -v ∈ I.G.V.K := I.G.V.K.neg_mem hvK
  have hw' : ∀ n, -w n ∈ I.relStabGroup η := fun n => (I.relStabGroup η).neg_mem (hw n)
  have hlim' : Tendsto (fun n => -w n) atTop (𝓝 (-v)) := hlim.neg
  refine ⟨hvK, ?_⟩
  -- equality on open sets
  have hopen : ∀ U : Set I.G.Mt, IsOpen U → m (I.G.Rwc v ⁻¹' U) = m U := by
    intro U hU
    have hcont : ContinuousOn (I.G.Rw v) C :=
      I.R_cont.comp (continuousOn_const.prodMk continuousOn_id) fun p hp => ⟨hvK, hp⟩
    obtain ⟨V, hVo, hVeq⟩ := continuousOn_iff'.1 hcont U hU
    have h1 : C ∩ I.G.Rwc v ⁻¹' U = I.G.Rwc v ⁻¹' (C ∩ U) := by
      ext p
      simp only [mem_inter_iff, mem_preimage, hC, I.G.comp_Rwc]
    have h2 : C ∩ I.G.Rwc v ⁻¹' U = C ∩ V := by
      ext p
      constructor
      · rintro ⟨hpC, hpU⟩
        have : p ∈ I.G.Rw v ⁻¹' U ∩ C := ⟨by
          simp only [mem_preimage, ← I.G.Rwc_of_complete hpC]; exact hpU, hpC⟩
        rw [hVeq] at this
        exact ⟨hpC, this.1⟩
      · rintro ⟨hpC, hpV⟩
        have : p ∈ V ∩ C := ⟨hpV, hpC⟩
        rw [← hVeq] at this
        refine ⟨hpC, ?_⟩
        simp only [mem_preimage, I.G.Rwc_of_complete hpC]; exact this.1
    have hle1 : m (C ∩ I.G.Rwc v ⁻¹' U) ≤ m (C ∩ U) := by
      rw [h1]; exact I.lift_preimage_le_of_tendsto η hw hvK hlim hU
    have hsub : C ∩ U ⊆ I.G.Rwc (-v) ⁻¹' (C ∩ V) := by
      rintro p ⟨hpC, hpU⟩
      have hq : I.G.Rwc (-v) p ∈ C := by simp only [hC, mem_preimage, I.G.comp_Rwc]; exact hpC
      have hback : I.G.Rwc v (I.G.Rwc (-v) p) = p := by
        have := congrFun (I.G.Rwc_add hvK hnvK) p
        rw [add_neg_cancel, I.G.Rwc_zero] at this
        exact this.symm
      rw [mem_preimage, ← h2]
      exact ⟨hq, by rw [mem_preimage, hback]; exact hpU⟩
    have hle2 : m (C ∩ U) ≤ m (C ∩ I.G.Rwc v ⁻¹' U) := by
      rw [h2]
      exact (measure_mono hsub).trans (I.lift_preimage_le_of_tendsto η hw' hnvK hlim' hVo)
    have hUm : MeasurableSet U := hU.measurableSet
    have hpre : MeasurableSet (I.G.Rwc v ⁻¹' U) := I.measurable_Rwc hvK hUm
    have h3 : Cᶜ ∩ I.G.Rwc v ⁻¹' U = Cᶜ ∩ U := by
      ext p
      simp only [mem_inter_iff, mem_compl_iff]
      constructor
      · rintro ⟨hpC, hpU⟩
        exact ⟨hpC, by rwa [mem_preimage, I.G.Rwc_of_not_complete hpC] at hpU⟩
      · rintro ⟨hpC, hpU⟩
        exact ⟨hpC, by rwa [mem_preimage, I.G.Rwc_of_not_complete hpC]⟩
    rw [← measure_inter_add_sdiff _ hCm, ← measure_inter_add_sdiff U hCm, sdiff_eq, sdiff_eq,
      inter_comm _ C, inter_comm _ Cᶜ, inter_comm U C, inter_comm U Cᶜ, h3,
      le_antisymm hle1 hle2]
  symm
  refine Measure.FiniteSpanningSetsIn.ext BorelSpace.measurable_eq isPiSystem_isOpen
    m.finiteSpanningSetsInOpen fun U hU => ?_
  rw [Measure.map_apply (I.measurable_Rwc hvK) (IsOpen.measurableSet hU), hopen U hU]

/-- **Lemma 7.13 on the stratum: `J_x ∩ Q` is discrete** at almost every complete center.

Proof (tex 2576–2582): "For each translation in that intersection, take two generic points
separated by it in the conditional measure times free volume, which is possible because it
preserves the measure class there.  Lemma 7.5 then puts the translation in the relative
stabilizer modulo `S`.  Generic points here can be chosen after the parameter, by taking a conull
set on the entire larger coset first."  The conull set on the larger coset is chosen first
(`hleafGen`), uniformly in the translation; the stabilizer meets `Q` discretely because it is
closed (`isClosed_relStabGroup`) with identity component `S` and `Q ∩ S = 0`
(`discreteAtZero_iff_lineal_eq_bot`).  The uniform `ε` does not even depend on the center.

Hypotheses:
* `I`, `I7` (G); `η` finite (D);
* `ζ` (D: the centered measures `θ_x` on `W^+/W ≅ ℝ ⊕ Q`);
* `ιQ`, `hιQ`, `hιQK`, `hQS` (D: Definition 7.4, `Q = K ⊖ S`, read in `K` by an injective linear
  map whose range meets `S(η)` only in `0`);
* `Gen`, `hGenm`, `hGen` (Definition 2.4: almost every point is generic in positive time for the
  ergodic label `η`);
* `hC` (Lemma 7.2, almost surely: the points over `η`-a.e. point are on complete components);
* `h75` (E: **Lemma 7.5** with parameter `a_0 R_z`: "If two positive-time generic points of the
  same label are related by `a_q R_z`, then this element stabilizes the label … This holds also for
  parameters chosen after the pair"; here `q = 0`, so Lemma 7.3 is not needed);
* `hdis` (D: the disintegration over the larger cosets, tex 2470, 2407–2413);
* `hJ` (D: Definition 7.12 and the coordinates (7.3): "On the larger coset we have the product of
  volume in `W` and a Radon measure on `W^+/W`" (tex 2471–2473), so a translation `(0, q)` of `J_x`
  moves the larger-coset leaf by the relative translation `R_{ιQ q}` to a multiple of itself, i.e.
  "it preserves the measure class there"). -/
theorem hJQ_of_genericPairs (I7 : Sec7Inputs I.G) (η : Measure (unitAreaLocus A))
    [IsFiniteMeasure η]
    {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]
    [MeasurableSpace Q] [BorelSpace Q] (ζ : I.G.Mt → Measure (ℝ × Q))
    (ιQ : Q →ₗ[ℝ] (Fin I.G.V.dV → ℝ)) (hιQ : Function.Injective ιQ)
    (hιQK : ∀ q, ιQ q ∈ I.G.V.K) (hQS : LinearMap.range ιQ ⊓ I.relStab η = ⊥)
    (Gen : Set (unitAreaLocus A)) (hGenm : MeasurableSet Gen) (hGen : ∀ᵐ x ∂η, x ∈ Gen)
    (hC : ∀ᵐ x ∂η, ∀ p : I.G.Mt, I.G.pr p = x → I.G.comp p ∈ I.G.completeC)
    (h75 : ∀ (p : I.G.Mt) (z : Fin I.G.V.dV → ℝ), z ∈ I.G.V.K → I.G.comp p ∈ I.G.completeC →
      I.G.pr p ∈ Gen → I.G.pr (I.G.Rw z p) ∈ Gen → z ∈ I.relStabGroup η)
    {B : Type*} [MeasurableSpace B] {qc : I.G.Mt → B} {νc : Measure B}
    {lc : B → Measure I.G.Mt} (hdis : IsFiberDisintegration (I.G.lift η) qc νc lc)
    (hJ : ∀ᵐ p ∂(I.G.lift η), I.G.comp p ∈ I.G.completeC → ∀ q : Q,
      ((0 : ℝ), q) ∈ rayStab (ℝ × Q) (ζ p) →
        ∃ c : ℝ≥0∞, (lc (qc p)).map (I.G.Rwc (ιQ q)) = c • lc (qc p)) :
    ∀ᵐ p ∂(I.G.lift η), I.G.comp p ∈ I.G.completeC →
      ∃ ε : ℝ, 0 < ε ∧ ∀ q : Q, ((0 : ℝ), q) ∈ rayStab (ℝ × Q) (ζ p) → ‖q‖ < ε → q = 0 := by
  set H := I.relStabGroup η
  -- the stabilizer pulled back to `Q` is closed and contains no line
  set HQ : AddSubgroup Q := H.comap ιQ.toAddMonoidHom with hHQ
  have hHQc : IsClosed (HQ : Set Q) :=
    (I.isClosed_relStabGroup I7 η).preimage (LinearMap.continuous_of_finiteDimensional ιQ)
  have hHQl : lineal HQ = ⊥ := by
    rw [eq_bot_iff]
    intro v hv
    have h1 : ιQ v ∈ I.relStab η := fun t => by
      have := hv t
      simpa [hHQ, map_smul] using this
    have h2 : ιQ v ∈ LinearMap.range ιQ ⊓ I.relStab η := ⟨⟨v, rfl⟩, h1⟩
    rw [hQS, Submodule.mem_bot] at h2
    rw [Submodule.mem_bot]
    exact hιQ (h2.trans (map_zero ιQ).symm)
  obtain ⟨ε, hε, hdisc⟩ := (discreteAtZero_iff_lineal_eq_bot HQ hHQc).2 hHQl
  -- the generic points over the larger cosets
  set GenT : Set I.G.Mt := I.G.pr ⁻¹' Gen ∩ I.G.comp ⁻¹' I.G.completeC with hGenT
  have hGenTm : MeasurableSet GenT := (I.G.pr_cont.measurable hGenm).inter
    (I.G.measurable_comp I.G.measurableSet_completeC)
  have hGenT : I.G.lift η GenTᶜ = 0 := by
    rw [I.G.lift_apply η _ hGenTm.compl]
    refine (lintegral_congr_ae ((hGen.and hC).mono fun x hx => ?_)).trans lintegral_zero
    have he : I.G.pr ⁻¹' {x} ∩ GenTᶜ = ∅ := by
      ext p
      simp only [hGenT, mem_inter_iff, mem_preimage, mem_singleton_iff, mem_compl_iff,
        mem_empty_iff_false, iff_false, not_and]
      intro hp h1
      rw [hp] at h1
      exact h1 hx.1 (hx.2 p hp)
    rw [he, Set.encard_empty]
    rfl
  have hleafGen : ∀ᵐ b ∂νc, lc b GenTᶜ = 0 := by
    rw [hdis.measure_eq _ hGenTm.compl] at hGenT
    exact (lintegral_eq_zero_iff (hdis.measurable_leaf _ hGenTm.compl)).1 hGenT
  have hGb : ∀ᵐ p ∂(I.G.lift η), qc p ∈ {b | lc b GenTᶜ = 0} :=
    hdis.ae_of_ae_base (hdis.measurable_leaf _ hGenTm.compl (measurableSet_singleton 0))
      hleafGen
  filter_upwards [hJ, hGb, hdis.ae_leaf_ne_zero] with p hpJ hpG hp0 hpc
  refine ⟨ε, hε, fun q hq hqε => hdisc q ?_ hqε⟩
  -- a generic pair separated by `R_{ιQ q}`
  obtain ⟨c, hmap⟩ := hpJ hpc q hq
  set lam := lc (qc p)
  have hR : Measurable (I.G.Rwc (ιQ q)) := I.measurable_Rwc (hιQK q)
  have hnull : lam (GenTᶜ ∪ I.G.Rwc (ιQ q) ⁻¹' GenTᶜ) = 0 := by
    refine measure_union_null hpG ?_
    refine le_antisymm ?_ zero_le
    calc lam (I.G.Rwc (ιQ q) ⁻¹' GenTᶜ) ≤ lam.map (I.G.Rwc (ιQ q)) GenTᶜ :=
          Measure.le_map_apply hR.aemeasurable _
      _ = 0 := by rw [hmap, smul_apply, hpG, smul_zero]
  obtain ⟨p', hp'⟩ : (GenTᶜ ∪ I.G.Rwc (ιQ q) ⁻¹' GenTᶜ)ᶜ.Nonempty := by
    by_contra hemp
    rw [not_nonempty_iff_eq_empty, compl_empty_iff] at hemp
    rw [hemp] at hnull
    exact hp0 (Measure.measure_univ_eq_zero.1 hnull)
  have h1 : p' ∈ GenT := by
    by_contra hc; exact hp' (Or.inl hc)
  have h2 : I.G.Rwc (ιQ q) p' ∈ GenT := by
    by_contra hc; exact hp' (Or.inr hc)
  rw [I.G.Rwc_of_complete h1.2] at h2
  exact h75 p' (ιQ q) (hιQK q) h1.2 h1.1 h2.1

/-- **The data of the proof of Lemma 7.13** at one stage, for one label: the hypotheses
`ιQ … hJ` of `hJQ_of_genericPairs` (classified there). -/
def HasJQData (η : Measure (unitAreaLocus A))
    {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]
    [MeasurableSpace Q] [BorelSpace Q] (ζ : I.G.Mt → Measure (ℝ × Q)) : Prop :=
  ∃ (ιQ : Q →ₗ[ℝ] (Fin I.G.V.dV → ℝ)) (Gen : Set (unitAreaLocus A)) (B : Type)
    (_ : MeasurableSpace B) (qc : I.G.Mt → B) (νc : Measure B) (lc : B → Measure I.G.Mt),
    Function.Injective ιQ ∧ (∀ q, ιQ q ∈ I.G.V.K) ∧ LinearMap.range ιQ ⊓ I.relStab η = ⊥ ∧
    MeasurableSet Gen ∧ (∀ᵐ x ∂η, x ∈ Gen) ∧
    (∀ (p : I.G.Mt) (z : Fin I.G.V.dV → ℝ), z ∈ I.G.V.K → I.G.comp p ∈ I.G.completeC →
      I.G.pr p ∈ Gen → I.G.pr (I.G.Rw z p) ∈ Gen → z ∈ I.relStabGroup η) ∧
    IsFiberDisintegration (I.G.lift η) qc νc lc ∧
    (∀ᵐ p ∂(I.G.lift η), I.G.comp p ∈ I.G.completeC → ∀ q : Q,
      ((0 : ℝ), q) ∈ rayStab (ℝ × Q) (ζ p) →
        ∃ c : ℝ≥0∞, (lc (qc p)).map (I.G.Rwc (ιQ q)) = c • lc (qc p))

/-- Lemma 7.13 from its data (`hJQ_of_genericPairs`). -/
theorem hJQ_of_hasJQData (I7 : Sec7Inputs I.G) (η : Measure (unitAreaLocus A))
    [IsFiniteMeasure η]
    {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]
    [MeasurableSpace Q] [BorelSpace Q] (ζ : I.G.Mt → Measure (ℝ × Q))
    (hC : ∀ᵐ x ∂η, ∀ p : I.G.Mt, I.G.pr p = x → I.G.comp p ∈ I.G.completeC)
    (h : I.HasJQData η ζ) :
    ∀ᵐ p ∂(I.G.lift η), I.G.comp p ∈ I.G.completeC →
      ∃ ε : ℝ, 0 < ε ∧ ∀ q : Q, ((0 : ℝ), q) ∈ rayStab (ℝ × Q) (ζ p) → ‖q‖ < ε → q = 0 := by
  obtain ⟨ιQ, Gen, B, _, qc, νc, lc, h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  exact I.hJQ_of_genericPairs I7 η ζ ιQ h1 h2 h3 Gen h4 h5 hC h6 h7 h8

end StratumInputs

end Thm18
end RationalBilliards
