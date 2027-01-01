/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import Mathlib.Algebra.Module.Submodule.Union
import PaperLib.Dynamics.HomogeneousTeichmullerRigidity.EskinMirzakhaniMohammadi

/-!
# Two affine measures with the same support are absolutely continuous to each other

[EMM15, p. 2, Notational Conventions] calls the affine measure with a given support unique, "since
it is ergodic for the `SL(2, ℝ)`-action". That the two measures have the same null sets is proved
here from the definition of an affine
measure (PaperLib's `IsAffineInvariantMeasure`), for every integral period manifold
(`Sat15.affine_ac`): near a point of the cone over the support both cone measures are finite sums
of Haar measures on complexified subspaces; the two unions of subspaces agree near the point, so by
dimension the subspaces through the point are the same, and two Haar measures of one space have the
same null sets. Chart changes are linear. Ergodicity is not used.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal MatrixGroups

namespace RationalBilliards
namespace Sat15

open Dynamics

section Linear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- a subspace that is covered near one of its points by finitely many subspaces lies in one of
them -/
theorem exists_le_of_nhds {ι : Type*} [Finite ι] (P : Submodule ℝ E) (Q : ι → Submodule ℝ E)
    {O : Set E} (hO : IsOpen O) {z : E} (hz : z ∈ O) (hzP : z ∈ P)
    (h : ∀ v ∈ O, v ∈ P → ∃ i, v ∈ Q i) : ∃ i, P ≤ Q i := by
  by_contra hne
  push Not at hne
  obtain ⟨x, hx⟩ := Submodule.exists_forall_notMem_of_forall_ne_top (K := ℝ) (M := P)
    (fun i => (Q i).comap P.subtype) fun i htop => hne i fun v hv => by
      have : (⟨v, hv⟩ : P) ∈ (Q i).comap P.subtype := by rw [htop]; trivial
      simpa using this
  have hc : Continuous fun t : ℝ => z + t • (x : E) := by fun_prop
  have h0 : (fun t : ℝ => z + t • (x : E)) ⁻¹' O ∈ 𝓝 (0 : ℝ) :=
    (hO.preimage hc).mem_nhds (by simpa using hz)
  have hinf : ((fun t : ℝ => z + t • (x : E)) ⁻¹' O).Infinite := infinite_of_mem_nhds 0 h0
  have hq : ∀ t : ((fun t : ℝ => z + t • (x : E)) ⁻¹' O), ∃ i, z + (t : ℝ) • (x : E) ∈ Q i :=
    fun t => h _ t.2 (P.add_mem hzP (P.smul_mem _ x.2))
  choose f hf using hq
  have := hinf.to_subtype
  obtain ⟨s, t, hst, hfst⟩ := Finite.exists_ne_map_eq_of_infinite f
  have h1 := (Q (f s)).sub_mem (hf s) (hfst ▸ hf t)
  have h2 : (z + (s : ℝ) • (x : E)) - (z + (t : ℝ) • (x : E)) = ((s : ℝ) - t) • (x : E) := by
    rw [sub_smul]; abel
  rw [h2] at h1
  have h3 : (s : ℝ) - t ≠ 0 := sub_ne_zero.2 fun h => hst (Subtype.ext h)
  exact hx (f s) (by simpa using ((Q (f s)).smul_mem_iff h3).1 h1)

/-- a linear injection that carries one subspace onto another carries the null sets of a Haar
measure to those of a Haar measure -/
theorem haar_null_of_map [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (T : E →ₗ[ℝ] E) (hT : Function.Injective T) (P Q : Submodule ℝ E) (hPQ : P = Q.comap T)
    (μP : Measure P) (μQ : Measure Q) [μP.IsAddHaarMeasure] [μQ.IsAddHaarMeasure] {S S' : Set E}
    (hS' : MeasurableSet S') (hSS : ∀ v ∈ S, T v ∈ S')
    (h0 : μQ (Subtype.val ⁻¹' S') = 0) : μP (Subtype.val ⁻¹' S) = 0 := by
  have hmaps : ∀ v ∈ P, T v ∈ Q := fun v hv => by rw [hPQ] at hv; exact hv
  let L₀ : P →ₗ[ℝ] Q := T.restrict hmaps
  have hinj : Function.Injective L₀ := fun a b hab => Subtype.ext (hT (congrArg Subtype.val hab))
  have hsurj : Function.Surjective L₀ := fun q => by
    obtain ⟨v, hv⟩ := (LinearMap.injective_iff_surjective.1 hT) (q : E)
    exact ⟨⟨v, by rw [hPQ]; show T v ∈ Q; rw [hv]; exact q.2⟩, Subtype.ext hv⟩
  let L : P ≃L[ℝ] Q := (LinearEquiv.ofBijective L₀ ⟨hinj, hsurj⟩).toContinuousLinearEquiv
  have hac : μP.map L ≪ μQ := Measure.absolutelyContinuous_isAddHaarMeasure _ _
  have h1 := hac h0
  rw [Measure.map_apply L.continuous.measurable (hS'.preimage measurable_subtypeVal)] at h1
  exact measure_mono_null (fun v hv => hSS _ hv) h1

end Linear

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [SecondCountableTopology X] [MeasurableSpace X]
  [BorelSpace X] [ChartedSpace (PeriodSpace d) X] [MulAction SL(2, ℝ) X]
  [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ} [IsIntegralPeriodManifold d X A]

omit [SecondCountableTopology X] [ChartedSpace (PeriodSpace d) X] [MulAction SL(2, ℝ) X]
  [MulAction {r : ℝ // 0 < r} X] in
/-- a chart carries Borel sets of its domain to Borel sets -/
theorem measurableSet_chart_image (e : OpenPartialHomeomorph X (PeriodSpace d)) {F : Set X}
    (hF : MeasurableSet F) (hFe : F ⊆ e.source) : MeasurableSet (e '' F) := by
  have h3 : Measurable (e.target.domRestrict e.symm) :=
    (continuousOn_iff_continuous_domRestrict.1 e.continuousOn_symm).measurable
  have h4 := (MeasurableEmbedding.subtypeVal e.open_target.measurableSet).measurableSet_image.2
    (h3 hF)
  convert h4 using 1
  rw [e.image_eq_target_inter_inv_preimage hFe]
  ext v
  exact ⟨fun h => ⟨⟨v, h.1⟩, h.2, rfl⟩, by rintro ⟨w, hw, rfl⟩; exact ⟨w.2, hw⟩⟩

omit [SecondCountableTopology X] [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] in
/-- the cone measure of a set in the domain of a chart, through the branch measures -/
theorem cone_null_iff {ν : Measure X} {e : OpenPartialHomeomorph X (PeriodSpace d)} {k : ℕ}
    {V : Fin k → Submodule ℝ (Fin d → ℝ)} {U : Set X} {c : Fin k → ℝ≥0∞}
    {μV : (j : Fin k) → Measure (complexifiedSubspace (V j))} (hUo : IsOpen U)
    (hUe : U ⊆ e.source) (hc : ∀ j, c j ≠ 0)
    (hmap : Measure.map e (ν.restrict U) =
      ∑ j : Fin k, c j • (Measure.map Subtype.val (μV j)).restrict (e '' U)) {F : Set X}
    (hF : MeasurableSet F) (hFU : F ⊆ U) :
    ν F = 0 ↔ ∀ j, μV j (Subtype.val ⁻¹' (e '' F)) = 0 := by
  have hFm : MeasurableSet (e '' F) := measurableSet_chart_image e hF (hFU.trans hUe)
  have hae : AEMeasurable e (ν.restrict U) :=
    (e.continuousOn.mono hUe).aemeasurable hUo.measurableSet
  have h1 : Measure.map e (ν.restrict U) (e '' F) = ν F := by
    rw [Measure.map_apply_of_aemeasurable hae hFm, Measure.restrict_apply' hUo.measurableSet]
    congr 1
    ext x
    constructor
    · rintro ⟨⟨y, hy, hyx⟩, hx⟩
      rwa [← e.injOn (hUe (hFU hy)) (hUe hx) hyx]
    · exact fun hx => ⟨⟨x, hx, rfl⟩, hFU hx⟩
  rw [← h1, hmap, sum_apply, Finset.sum_eq_zero_iff]
  refine ⟨fun h j => ?_, fun h j _ => ?_⟩
  · have := h j (Finset.mem_univ j)
    rw [smul_apply, smul_eq_mul, mul_eq_zero, or_iff_right (hc j),
      Measure.restrict_apply hFm, inter_eq_left.2 (image_mono hFU),
      Measure.map_apply measurable_subtypeVal hFm] at this
    exact this
  · rw [smul_apply, Measure.restrict_apply hFm, inter_eq_left.2 (image_mono hFU),
      Measure.map_apply measurable_subtypeVal hFm, h j, smul_zero]

/-- **Two affine measures with the same support have the same null sets** (one direction).
[EMM15, p. 2] uses this for the uniqueness of the affine measure with a given support. -/
theorem affine_ac {μ₁ μ₂ : Measure (unitAreaLocus A)} (h₁ : IsAffineInvariantMeasure d A μ₁)
    (h₂ : IsAffineInvariantMeasure d A μ₂) (hs : μ₁.support = μ₂.support) : μ₁ ≪ μ₂ := by
  have hQ : IsQuadraticConeScaling A :=
    IsIntegralPeriodManifold.isQuadraticConeScaling (d := d) (A := A)
  obtain ⟨-, hp₁, -, -, m₁, hm₁, -, hloc₁⟩ := h₁
  obtain ⟨-, hp₂, -, -, m₂, hm₂, -, hloc₂⟩ := h₂
  rw [← hs] at hloc₂
  set M := μ₁.support with hM
  set Cone : Set X := radialConeMap A '' (univ ×ˢ M) with hCone
  -- the local statement
  have key : ∀ x ∈ Cone, ∃ N : Set X, IsOpen N ∧ x ∈ N ∧ ∀ F, MeasurableSet F → F ⊆ N →
      homogeneousConeMeasure A m₂ μ₂ F = 0 → homogeneousConeMeasure A m₁ μ₁ F = 0 := by
    intro x hx
    obtain ⟨e₁, he₁, hxe₁, k₁, V, U₁, c₁, μV, -, hdim₁, hU₁, hxU₁, hUe₁, hc₁, hbr₁, hmap₁⟩ :=
      hloc₁ x hx
    obtain ⟨e₂, he₂, hxe₂, k₂, W, U₂, c₂, μW, -, hdim₂, hU₂, hxU₂, hUe₂, hc₂, hbr₂, hmap₂⟩ :=
      hloc₂ x hx
    obtain ⟨U₀, γ, hU₀, hxU₀, hU₀s, hγ⟩ := IsIntegralPeriodManifold.integral_transitions (A := A)
      e₁ e₂ he₁ he₂ x ⟨hxe₁, hxe₂⟩
    set B := (γ.map (Int.castRingHom ℝ)) with hB
    let T : PeriodSpace d →ₗ[ℝ] PeriodSpace d :=
      LinearMap.prodMap B.val.mulVecLin B.val.mulVecLin
    have hT : Function.Injective T := by
      have h := Matrix.mulVec_injective_of_isUnit B.isUnit
      intro a b hab
      exact Prod.ext (h (congrArg Prod.fst hab)) (h (congrArg Prod.snd hab))
    have hTe : ∀ y ∈ U₀, e₂ y = T (e₁ y) := fun y hy => hγ y hy
    set P : Fin k₁ → Submodule ℝ (PeriodSpace d) := fun j => complexifiedSubspace (V j)
    set Q : Fin k₂ → Submodule ℝ (PeriodSpace d) := fun j => (complexifiedSubspace (W j)).comap T
    let TE : PeriodSpace d ≃ₗ[ℝ] PeriodSpace d := LinearEquiv.ofInjectiveEndo T hT
    have hfP : ∀ j, Module.finrank ℝ (P j) = 2 * m₁ := fun j => by
      simp only [P, finrank_complexifiedSubspace, hdim₁]
    have hfQ : ∀ j, Module.finrank ℝ (Q j) = 2 * m₂ := fun j => by
      have h1 : Module.finrank ℝ (Q j) = Module.finrank ℝ (complexifiedSubspace (W j)) :=
        LinearEquiv.finrank_eq (TE.ofSubmodule' (complexifiedSubspace (W j)))
      rw [h1, finrank_complexifiedSubspace, hdim₂]
    -- the neighbourhood
    set Z : Set (PeriodSpace d) := ⋃ i ∈ {i | e₁ x ∉ P i}, (P i : Set (PeriodSpace d)) with hZ
    have hZc : IsClosed Z := (Set.toFinite _).isClosed_biUnion fun i _ =>
      Submodule.isClosed_of_finiteDimensional _
    have hN₁ : IsOpen (e₁.source ∩ e₁ ⁻¹' Zᶜ) := e₁.isOpen_inter_preimage hZc.isOpen_compl
    set N := (U₁ ∩ U₂ ∩ U₀) ∩ (e₁.source ∩ e₁ ⁻¹' Zᶜ) with hN
    have hNo : IsOpen N := ((hU₁.inter hU₂).inter hU₀).inter hN₁
    have hxZ : e₁ x ∉ Z := by
      simp only [hZ, mem_iUnion, not_exists]
      exact fun i hi h => hi h
    have hxN : x ∈ N := ⟨⟨⟨hxU₁, hxU₂⟩, hxU₀⟩, hxe₁, hxZ⟩
    have hOo : IsOpen (e₁ '' N) := e₁.isOpen_image_of_subset_source hNo fun y hy => hy.2.1
    have hPc : ∀ y ∈ N, y ∈ Cone ↔ ∃ i, e₁ y ∈ P i := by
      intro y hy
      constructor
      · intro hyC
        have h1 : e₁ y ∈ e₁ '' (U₁ ∩ Cone) := ⟨y, ⟨hy.1.1.1, hyC⟩, rfl⟩
        rw [hbr₁] at h1
        exact mem_iUnion.1 h1.2
      · intro h
        have h1 : e₁ y ∈ e₁ '' (U₁ ∩ Cone) := by
          rw [hbr₁]; exact ⟨⟨y, hy.1.1.1, rfl⟩, mem_iUnion.2 h⟩
        obtain ⟨y', ⟨hy', hC⟩, hyy⟩ := h1
        rwa [← e₁.injOn (hUe₁ hy') hy.2.1 hyy]
    have hQc : ∀ y ∈ N, y ∈ Cone ↔ ∃ i, e₁ y ∈ Q i := by
      intro y hy
      have hTy : ∀ i, e₁ y ∈ Q i ↔ e₂ y ∈ complexifiedSubspace (W i) := fun i => by
        rw [hTe y hy.1.2]; rfl
      simp only [hTy]
      constructor
      · intro hyC
        have h1 : e₂ y ∈ e₂ '' (U₂ ∩ Cone) := ⟨y, ⟨hy.1.1.2, hyC⟩, rfl⟩
        rw [hbr₂] at h1
        exact mem_iUnion.1 h1.2
      · intro h
        have h1 : e₂ y ∈ e₂ '' (U₂ ∩ Cone) := by
          rw [hbr₂]; exact ⟨⟨y, hy.1.1.2, rfl⟩, mem_iUnion.2 h⟩
        obtain ⟨y', ⟨hy', hC⟩, hyy⟩ := h1
        rwa [← e₂.injOn (hUe₂ hy') (hU₀s hy.1.2).2 hyy]
    have hPQ : ∀ v ∈ e₁ '' N, (∃ i, v ∈ P i) ↔ ∃ i, v ∈ Q i := by
      rintro _ ⟨y, hy, rfl⟩
      exact (hPc y hy).symm.trans (hQc y hy)
    have hzO : e₁ x ∈ e₁ '' N := ⟨x, hxN, rfl⟩
    have hle : ∀ i, e₁ x ∈ P i → ∃ j, P i ≤ Q j := fun i hi =>
      exists_le_of_nhds (P i) Q hOo hzO hi fun v hv hvP => (hPQ v hv).1 ⟨i, hvP⟩
    have hle' : ∀ j, e₁ x ∈ Q j → ∃ i, Q j ≤ P i := fun j hj =>
      exists_le_of_nhds (Q j) P hOo hzO hj fun v hv hvQ => (hPQ v hv).2 ⟨j, hvQ⟩
    have hmm : m₁ = m₂ := by
      obtain ⟨i, hi⟩ := (hPc x hxN).1 hx
      obtain ⟨j, hj⟩ := (hQc x hxN).1 hx
      obtain ⟨j', hj'⟩ := hle i hi
      obtain ⟨i', hi'⟩ := hle' j hj
      have a := Submodule.finrank_mono hj'
      have b := Submodule.finrank_mono hi'
      rw [hfP, hfQ] at a b
      omega
    refine ⟨N, hNo, hxN, fun F hF hFN h0 => ?_⟩
    have hF₁ : F ⊆ U₁ := fun y hy => (hFN hy).1.1.1
    have hF₂ : F ⊆ U₂ := fun y hy => (hFN hy).1.1.2
    rw [cone_null_iff hU₂ hUe₂ (fun j => (hc₂ j).1) hmap₂ hF hF₂] at h0
    rw [cone_null_iff hU₁ hUe₁ (fun j => (hc₁ j).1) hmap₁ hF hF₁]
    intro i
    have := (hc₁ i).2.2
    by_cases hi : e₁ x ∈ P i
    · obtain ⟨j, hj⟩ := hle i hi
      have := (hc₂ j).2.2
      have hEq : P i = Q j := Submodule.eq_of_le_of_finrank_eq hj (by rw [hfP, hfQ, hmm])
      have hFm : MeasurableSet (e₂ '' F) := measurableSet_chart_image e₂ hF (hF₂.trans hUe₂)
      refine haar_null_of_map T hT _ _ hEq (μV i) (μW j) hFm ?_ (h0 j)
      rintro _ ⟨y, hy, rfl⟩
      exact ⟨y, hy, hTe y (hFN hy).1.2⟩
    · refine measure_mono_null (t := ∅) ?_ measure_empty
      rintro ⟨v, hv⟩ ⟨y, hy, hyv⟩
      simp only at hyv
      subst hyv
      exact (hFN hy).2.2 (mem_iUnion₂.2 ⟨i, hi, hv⟩)
  -- globally
  refine Measure.AbsolutelyContinuous.mk fun S hS h0 => ?_
  have hE : MeasurableSet (truncatedCone A 1 (S ∩ M)) := by
    have h1 : truncatedCone A 1 (S ∩ M) = (radialConeHomeomorph A).symm ⁻¹'
        (Iic (⟨1, one_pos⟩ : {r : ℝ // 0 < r}) ×ˢ (S ∩ M)) := by
      rw [← preimage_radialConeHomeomorph_truncatedCone A one_pos, ← preimage_comp]
      simp
    rw [h1]
    exact (radialConeHomeomorph A).symm.continuous.measurable
      (measurableSet_Iic.prod (hS.inter Measure.isClosed_support.measurableSet))
  have h1 : homogeneousConeMeasure A m₂ μ₂ (truncatedCone A 1 (S ∩ M)) = 0 := by
    rw [homogeneousConeMeasure_truncatedCone_one A hm₂]
    exact measure_mono_null inter_subset_left h0
  have h2 : homogeneousConeMeasure A m₁ μ₁ (truncatedCone A 1 (S ∩ M)) = 0 := by
    refine measure_null_of_locally_null _ fun x hx => ?_
    have hxC : x ∈ Cone := by
      obtain ⟨r, -, y, hy, rfl⟩ := hx
      exact ⟨(r, y), ⟨trivial, hy.2⟩, rfl⟩
    obtain ⟨N, hNo, hxN, hN⟩ := key x hxC
    exact ⟨N ∩ truncatedCone A 1 (S ∩ M), inter_comm _ N ▸ inter_mem_nhdsWithin _
      (hNo.mem_nhds hxN), hN _ (hNo.measurableSet.inter hE) inter_subset_left
        (measure_mono_null inter_subset_right h1)⟩
  rw [homogeneousConeMeasure_truncatedCone_one A hm₁] at h2
  have h3 : μ₁ (S ∩ Mᶜ) = 0 := measure_mono_null inter_subset_right Measure.measure_compl_support
  rw [← inter_union_compl S M]
  exact measure_union_null h2 h3

end Sat15
end RationalBilliards
