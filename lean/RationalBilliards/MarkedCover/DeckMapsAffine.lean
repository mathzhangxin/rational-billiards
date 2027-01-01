/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec02_Criterion.AffineMeasuresEquivalent

/-!
# A map that is linear in period charts carries affine measures to affine measures

Paper, tex 752–756, 985–990. The deck transformations of the finite level cover change the marking:
extended to the cone by scaling they are linear in the period charts. That they carry an affine
measure to an affine measure (used for the lifts of the measures to
the cover) is proved from linearity in the charts, for every integral period manifold
(`affine_map`).
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal MatrixGroups

namespace RationalBilliards
namespace Sat18Com

open Dynamics Sat15

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [SecondCountableTopology X] [MeasurableSpace X]
  [BorelSpace X] [ChartedSpace (PeriodSpace d) X] [MulAction SL(2, ℝ) X]
  [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}

/-- the extension of a map of the unit area locus to the cone, by scaling -/
noncomputable def coneExt (A : X → ℝ) [IsQuadraticConeScaling A]
    (φ : unitAreaLocus A ≃ₜ unitAreaLocus A) : X ≃ₜ X :=
  (radialConeHomeomorph A).symm.trans
    (((Homeomorph.refl {r : ℝ // 0 < r}).prodCongr φ).trans (radialConeHomeomorph A))

omit [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X] [ChartedSpace (PeriodSpace d) X]
  [MulAction SL(2, ℝ) X] in
lemma coneExt_smul [IsQuadraticConeScaling A] (φ : unitAreaLocus A ≃ₜ unitAreaLocus A)
    (r : {r : ℝ // 0 < r}) (x : unitAreaLocus A) : coneExt A φ (r • (x : X)) = r • (φ x : X) := by
  have h : (radialConeHomeomorph A).symm (r • (x : X)) = (r, x) :=
    (radialConeHomeomorph A).symm_apply_apply (r, x)
  simp only [coneExt, Homeomorph.trans_apply, h]
  rfl

omit [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X] [ChartedSpace (PeriodSpace d) X]
  [MulAction SL(2, ℝ) X] in
lemma image_cone [IsQuadraticConeScaling A] (φ : unitAreaLocus A ≃ₜ unitAreaLocus A)
    (M : Set (unitAreaLocus A)) : radialConeMap A '' (univ ×ˢ (φ '' M)) =
      coneExt A φ '' (radialConeMap A '' (univ ×ˢ M)) := by
  ext z
  constructor
  · rintro ⟨⟨r, _⟩, ⟨-, x, hx, rfl⟩, rfl⟩
    exact ⟨r • (x : X), ⟨(r, x), ⟨trivial, hx⟩, rfl⟩, coneExt_smul φ r x⟩
  · rintro ⟨_, ⟨⟨r, x⟩, ⟨-, hx⟩, rfl⟩, rfl⟩
    exact ⟨(r, φ x), ⟨trivial, x, hx, rfl⟩, (coneExt_smul φ r x).symm⟩

omit [ChartedSpace (PeriodSpace d) X] [MulAction SL(2, ℝ) X] in
/-- the cone measure of the image -/
lemma coneMeasure_map [IsQuadraticConeScaling A] (φ : unitAreaLocus A ≃ₜ unitAreaLocus A) (n : ℕ)
    (μ : Measure (unitAreaLocus A)) [SFinite μ] :
    homogeneousConeMeasure A n (μ.map φ) = (homogeneousConeMeasure A n μ).map (coneExt A φ) := by
  have hc : Measurable (radialConeMap A) := (radialConeHomeomorph A).continuous.measurable
  have hp : Measurable (Prod.map (id : {r : ℝ // 0 < r} → {r : ℝ // 0 < r}) φ) :=
    measurable_id.prodMap φ.continuous.measurable
  rw [homogeneousConeMeasure, homogeneousConeMeasure,
    Measure.map_map (coneExt A φ).continuous.measurable hc]
  conv_lhs => rw [← Measure.map_id (μ := radialWeightMeasure n),
    Measure.map_prod_map _ _ measurable_id φ.continuous.measurable, Measure.map_map hc hp]
  congr 1
  funext ⟨r, x⟩
  exact (coneExt_smul φ r x).symm

/-- the linear map on the rows -/
noncomputable def rowsE (T : (Fin d → ℝ) ≃ₗ[ℝ] (Fin d → ℝ)) : PeriodSpace d ≃L[ℝ] PeriodSpace d :=
  (T.prodCongr T).toContinuousLinearEquiv

lemma rowsE_mem (T : (Fin d → ℝ) ≃ₗ[ℝ] (Fin d → ℝ)) (V : Submodule ℝ (Fin d → ℝ))
    (v : PeriodSpace d) : rowsE T v ∈ complexifiedSubspace (V.map T.toLinearMap) ↔
      v ∈ complexifiedSubspace V := by
  constructor
  · rintro ⟨⟨a, ha, h1⟩, ⟨b, hb, h2⟩⟩
    have h1 : a = v.1 := T.injective h1
    have h2 : b = v.2 := T.injective h2
    exact ⟨h1 ▸ ha, h2 ▸ hb⟩
  · rintro ⟨h1, h2⟩
    exact ⟨⟨_, h1, rfl⟩, ⟨_, h2, rfl⟩⟩

/-- the rows of a branch are carried to the rows of the image branch -/
noncomputable def branchE (T : (Fin d → ℝ) ≃ₗ[ℝ] (Fin d → ℝ)) (V : Submodule ℝ (Fin d → ℝ)) :
    complexifiedSubspace V ≃L[ℝ] complexifiedSubspace (V.map T.toLinearMap) :=
  (LinearEquiv.ofSubmodules (T.prodCongr T) (complexifiedSubspace V)
    (complexifiedSubspace (V.map T.toLinearMap)) (by
      ext v
      constructor
      · rintro ⟨w, hw, rfl⟩
        exact (rowsE_mem T V w).2 hw
      · intro hv
        refine ⟨(rowsE T).symm v, (rowsE_mem T V _).1 ?_, (rowsE T).apply_symm_apply v⟩
        rwa [ContinuousLinearEquiv.apply_symm_apply])).toContinuousLinearEquiv

omit [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X] [MulAction SL(2, ℝ) X]
  [MulAction {r : ℝ // 0 < r} X] in
/-- the branches in the image, for a smaller neighbourhood -/
lemma image_branches {e e' : OpenPartialHomeomorph X (PeriodSpace d)} {k : ℕ}
    {V : Fin k → Submodule ℝ (Fin d → ℝ)} {U O C : Set X} (hUe : U ⊆ e.source) (hOU : O ⊆ U)
    (hbr : e '' (U ∩ C) = e '' U ∩ ⋃ j, (complexifiedSubspace (V j) : Set (PeriodSpace d)))
    (Φ : X ≃ₜ X) (T : (Fin d → ℝ) ≃ₗ[ℝ] (Fin d → ℝ)) (hT : ∀ w ∈ O, e' (Φ w) = rowsE T (e w)) :
    e' '' (Φ '' O ∩ Φ '' C) = e' '' (Φ '' O) ∩
      ⋃ j, (complexifiedSubspace ((V j).map T.toLinearMap) : Set (PeriodSpace d)) := by
  have hO : ∀ w ∈ O, w ∈ C ↔ ∃ j, e w ∈ complexifiedSubspace (V j) := by
    intro w hw
    constructor
    · intro hC
      have h1 : e w ∈ e '' (U ∩ C) := ⟨w, ⟨hOU hw, hC⟩, rfl⟩
      rw [hbr] at h1
      exact mem_iUnion.1 h1.2
    · intro h
      have h1 : e w ∈ e '' (U ∩ C) := by
        rw [hbr]; exact ⟨⟨w, hOU hw, rfl⟩, mem_iUnion.2 h⟩
      obtain ⟨w', ⟨hw', hC⟩, hww⟩ := h1
      rwa [← e.injOn (hUe hw') (hUe (hOU hw)) hww]
  ext v
  constructor
  · rintro ⟨_, ⟨⟨w, hw, rfl⟩, ⟨w', hC, hww⟩⟩, rfl⟩
    rw [Φ.injective hww] at hC
    refine ⟨⟨_, ⟨w, hw, rfl⟩, rfl⟩, ?_⟩
    obtain ⟨j, hj⟩ := (hO w hw).1 hC
    refine mem_iUnion.2 ⟨j, ?_⟩
    rw [hT w hw]
    exact (rowsE_mem T _ _).2 hj
  · rintro ⟨⟨_, ⟨w, hw, rfl⟩, rfl⟩, h⟩
    obtain ⟨j, hj⟩ := mem_iUnion.1 h
    rw [hT w hw] at hj
    exact ⟨_, ⟨⟨w, hw, rfl⟩, ⟨w, (hO w hw).2 ⟨j, (rowsE_mem T _ _).1 hj⟩, rfl⟩⟩, rfl⟩

omit [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] in
/-- the measure in the image chart -/
lemma map_branches {ν : Measure X} {e e' : OpenPartialHomeomorph X (PeriodSpace d)} {k : ℕ}
    {V : Fin k → Submodule ℝ (Fin d → ℝ)} {U O : Set X} {c : Fin k → ℝ≥0∞}
    {μV : (j : Fin k) → Measure (complexifiedSubspace (V j))} (hUo : IsOpen U) (hOo : IsOpen O)
    (hUe : U ⊆ e.source) (hOU : O ⊆ U)
    (hmap : Measure.map e (ν.restrict U) =
      ∑ j : Fin k, c j • (Measure.map Subtype.val (μV j)).restrict (e '' U))
    (Φ : X ≃ₜ X) (hΦe : Φ '' O ⊆ e'.source)
    (T : (Fin d → ℝ) ≃ₗ[ℝ] (Fin d → ℝ)) (hT : ∀ w ∈ O, e' (Φ w) = rowsE T (e w)) :
    Measure.map e' ((ν.map Φ).restrict (Φ '' O)) = ∑ j : Fin k, c j •
      (Measure.map Subtype.val ((μV j).map (branchE T (V j)))).restrict (e' '' (Φ '' O)) := by
  have hΦOo : IsOpen (Φ '' O) := Φ.isOpenMap _ hOo
  have he : AEMeasurable e (ν.restrict U) :=
    (e.continuousOn.mono hUe).aemeasurable hUo.measurableSet
  have he' : AEMeasurable e' ((ν.map Φ).restrict (Φ '' O)) :=
    (e'.continuousOn.mono hΦe).aemeasurable hΦOo.measurableSet
  have hOm : MeasurableSet (e '' O) := measurableSet_chart_image e hOo.measurableSet (hOU.trans hUe)
  have himg : e' '' (Φ '' O) = rowsE T '' (e '' O) := by
    rw [image_image, image_image]; exact image_congr hT
  -- the measure in the chart `e`, on the smaller neighbourhood
  have h5 : Measure.map e (ν.restrict O) = (Measure.map e (ν.restrict U)).restrict (e '' O) := by
    have heO : AEMeasurable e (ν.restrict O) := he.mono_measure (Measure.restrict_mono hOU le_rfl)
    ext S hS
    rw [Measure.restrict_apply hS, Measure.map_apply_of_aemeasurable heO hS,
      Measure.map_apply_of_aemeasurable he (hS.inter hOm),
        Measure.restrict_apply' hOo.measurableSet,
      Measure.restrict_apply' hUo.measurableSet]
    congr 1
    ext w
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨⟨h1, w, h2, rfl⟩, hOU h2⟩
    · rintro ⟨⟨h1, w', h2, h3⟩, h4⟩
      exact ⟨h1, e.injOn (hUe (hOU h2)) (hUe h4) h3 ▸ h2⟩
  have h1 : (ν.map Φ).restrict (Φ '' O) = (ν.restrict O).map Φ := by
    rw [Measure.restrict_map Φ.continuous.measurable hΦOo.measurableSet,
      Φ.injective.preimage_image]
  rw [h1] at he' ⊢
  have h2 : Measure.map e' ((ν.restrict O).map Φ) = Measure.map (rowsE T)
      (Measure.map e (ν.restrict O)) := by
    rw [AEMeasurable.map_map_of_aemeasurable he' Φ.continuous.measurable.aemeasurable,
      AEMeasurable.map_map_of_aemeasurable (rowsE T).continuous.measurable.aemeasurable
        (he.mono_measure (Measure.restrict_mono hOU le_rfl))]
    exact Measure.map_congr (ae_restrict_of_forall_mem hOo.measurableSet hT)
  have hTm : Measurable (rowsE T) := (rowsE T).continuous.measurable
  rw [h2, h5, hmap]
  ext S hS
  rw [Measure.map_apply hTm hS, Measure.restrict_apply (hTm hS), sum_apply, sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hbm : Measurable (branchE T (V j)) := (branchE T (V j)).continuous.measurable
  have himgm : MeasurableSet (rowsE T '' (e '' O)) :=
    (rowsE T).toHomeomorph.measurableEmbedding.measurableSet_image.2 hOm
  rw [smul_apply, smul_apply, Measure.restrict_apply hS, himg,
    Measure.restrict_apply ((hTm hS).inter hOm), Measure.map_apply measurable_subtypeVal
      (hS.inter himgm), Measure.map_apply hbm (measurable_subtypeVal (hS.inter himgm)),
    inter_eq_left.2 (inter_subset_right.trans (image_mono hOU)),
    Measure.map_apply measurable_subtypeVal ((hTm hS).inter hOm)]
  congr 2
  ext v
  have hv : ((branchE T (V j) v : complexifiedSubspace ((V j).map T.toLinearMap)) :
      PeriodSpace d) = rowsE T (v : PeriodSpace d) := rfl
  simp only [mem_preimage, mem_inter_iff, hv, (rowsE T).injective.mem_set_image]

/-- **A homeomorphism of the unit area locus that commutes with `SL(2, ℝ)` and is linear in the
period charts of the cone carries affine measures to affine measures** (tex 985–988) -/
theorem affine_map [IsIntegralPeriodManifold d X A] (φ : unitAreaLocus A ≃ₜ unitAreaLocus A)
    (hcomm : ∀ (h : SL(2, ℝ)) (x y : unitAreaLocus A), (y : X) = h • (x : X) →
      (φ y : X) = h • (φ x : X))
    (hlin : ∀ (r : {r : ℝ // 0 < r}) (x : unitAreaLocus A),
      ∀ e ∈ atlas (PeriodSpace d) X, ∀ e' ∈ atlas (PeriodSpace d) X,
      r • (x : X) ∈ e.source → r • (φ x : X) ∈ e'.source →
      ∃ T : (Fin d → ℝ) ≃ₗ[ℝ] (Fin d → ℝ), ∀ᶠ q : {r : ℝ // 0 < r} × unitAreaLocus A in 𝓝 (r, x),
        e' (q.1 • (φ q.2 : X)) = (T (e (q.1 • (q.2 : X))).1, T (e (q.1 • (q.2 : X))).2))
    {μ : Measure (unitAreaLocus A)} (hμ : IsAffineInvariantMeasure d A μ) :
    IsAffineInvariantMeasure d A (μ.map φ) := by
  have hQ : IsQuadraticConeScaling A :=
    IsIntegralPeriodManifold.isQuadraticConeScaling (d := d) (A := A)
  obtain ⟨hB, hprob, hinv, ⟨hne, hcl, hSL, m, hm, hmd, hsub⟩, n, hn, hnd, hloc⟩ := hμ
  have hφm : Measurable φ := φ.continuous.measurable
  have hsupp : (μ.map φ).support = φ '' μ.support := Measure.support_map_homeomorph _ φ
  let Φ := coneExt A φ
  -- the chart change at a point of the cone
  have key : ∀ z : X, ∀ e ∈ atlas (PeriodSpace d) X, z ∈ e.source → ∀ U : Set X, IsOpen U → z ∈ U →
      ∃ e' ∈ atlas (PeriodSpace d) X, ∃ (O : Set X) (T : (Fin d → ℝ) ≃ₗ[ℝ] (Fin d → ℝ)),
        IsOpen O ∧ z ∈ O ∧ O ⊆ U ∧ Φ '' O ⊆ e'.source ∧ ∀ w ∈ O, e' (Φ w) = rowsE T (e w) := by
    intro z e he hz U hUo hzU
    obtain ⟨⟨r, x⟩, rfl⟩ := (radialConeHomeomorph A).surjective z
    have hz0 : (radialConeHomeomorph A) (r, x) = r • (x : X) := rfl
    rw [hz0] at hz hzU ⊢
    have hz' : Φ (r • (x : X)) = r • (φ x : X) := coneExt_smul φ r x
    set e' := chartAt (PeriodSpace d) (Φ (r • (x : X)))
    have he' : e' ∈ atlas (PeriodSpace d) X := chart_mem_atlas _ _
    have hs' : Φ (r • (x : X)) ∈ e'.source := mem_chart_source _ _
    obtain ⟨T, hT⟩ := hlin r x e he e' he' hz (hz' ▸ hs')
    have h1 : ∀ᶠ w in 𝓝 (r • (x : X)), e' (Φ w) = rowsE T (e w) := by
      have h2 : Tendsto (radialConeHomeomorph A).symm (𝓝 (r • (x : X))) (𝓝 (r, x)) := by
        have h3 := (radialConeHomeomorph A).symm.continuous.tendsto (r • (x : X))
        rwa [show (radialConeHomeomorph A).symm (r • (x : X)) = (r, x) from
          (radialConeHomeomorph A).symm_apply_apply (r, x)] at h3
      filter_upwards [h2.eventually hT] with w hw
      obtain ⟨⟨s, y⟩, rfl⟩ := (radialConeHomeomorph A).surjective w
      rw [(radialConeHomeomorph A).symm_apply_apply] at hw
      rw [show (radialConeHomeomorph A) (s, y) = s • (y : X) from rfl, coneExt_smul]
      exact hw
    obtain ⟨O, hO, hOo, hzO⟩ := mem_nhds_iff.1 (Filter.inter_mem h1 (Filter.inter_mem
      (hUo.mem_nhds hzU) (Φ.continuous.continuousAt.preimage_mem_nhds
        (e'.open_source.mem_nhds hs'))))
    exact ⟨e', he', O, T, hOo, hzO, fun w hw => (hO hw).2.1,
      by rintro _ ⟨w, hw, rfl⟩; exact (hO hw).2.2, fun w hw => (hO hw).1⟩
  have hfr : ∀ (T : (Fin d → ℝ) ≃ₗ[ℝ] (Fin d → ℝ)) (V : Submodule ℝ (Fin d → ℝ)),
      Module.finrank ℝ (V.map T.toLinearMap) = Module.finrank ℝ V := fun T V =>
    LinearEquiv.finrank_map_eq T V
  refine ⟨hB, ⟨by
    rw [Measure.map_apply hφm MeasurableSet.univ, preimage_univ]; exact hprob.measure_univ⟩,
    ?_, ⟨?_, ?_, ?_, m, hm, hmd, ?_⟩,
    n, hn, hnd, ?_⟩
  · let _ := unitAreaSpecialLinearAct A
      (IsIntegralPeriodManifold.area_sl2_invariant (d := d) (A := A))
    refine ⟨fun h S hS => ?_⟩
    have h1 : φ ⁻¹' ((fun x => h • x) ⁻¹' S) = (fun x => h • x) ⁻¹' (φ ⁻¹' S) := by
      ext x
      have h2 : φ (h • x) = h • φ x := Subtype.ext (hcomm h x (h • x) rfl)
      simp only [mem_preimage, h2]
    have hsm : Measurable fun x : unitAreaLocus A => h • x := by
      have : ContinuousSMul SL(2, ℝ) X :=
        IsIntegralPeriodManifold.continuousSMul_sl2 (d := d) (A := A)
      exact (((continuous_const_smul h).comp continuous_subtypeVal).subtype_mk _).measurable
    rw [Measure.map_apply hφm (hsm hS), Measure.map_apply hφm hS, h1]
    exact hinv.measure_preimage_smul h (hφm hS)
  · rw [hsupp]; exact hne.image _
  · rw [hsupp]; exact φ.isClosedMap _ hcl
  · intro h y hy hh
    rw [hsupp] at hy ⊢
    obtain ⟨x, hx, rfl⟩ := hy
    have hhx : h • (x : X) ∈ unitAreaLocus A := by
      have := IsIntegralPeriodManifold.area_sl2_invariant (d := d) (A := A) h (x : X)
      rw [mem_unitAreaLocus_iff, this]; exact x.2
    exact ⟨⟨h • (x : X), hhx⟩, hSL h x hx hhx, Subtype.ext (hcomm h x _ rfl)⟩
  · rw [hsupp, image_cone]
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨e, he, hze, k, V, U, hk, hVd, hUo, hzU, hUe, hbr⟩ := hsub z hz
    obtain ⟨e', he', O, T, hOo, hzO, hOU, hΦ, hT⟩ := key z e he hze U hUo hzU
    exact ⟨e', he', hΦ ⟨z, hzO, rfl⟩, k, fun j => (V j).map T.toLinearMap, Φ '' O, hk,
      fun j => (hfr T _).trans (hVd j), Φ.isOpenMap _ hOo, ⟨z, hzO, rfl⟩, hΦ,
      image_branches hUe hOU hbr Φ T hT⟩
  · rw [hsupp, image_cone, coneMeasure_map]
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨e, he, hze, k, V, U, c, μV, hk, hVd, hUo, hzU, hUe, hc, hbr, hmap⟩ := hloc z hz
    obtain ⟨e', he', O, T, hOo, hzO, hOU, hΦ, hT⟩ := key z e he hze U hUo hzU
    refine ⟨e', he', hΦ ⟨z, hzO, rfl⟩, k, fun j => (V j).map T.toLinearMap, Φ '' O, c,
      fun j => (μV j).map (branchE T (V j)), hk, fun j => (hfr T _).trans (hVd j),
      Φ.isOpenMap _ hOo, ⟨z, hzO, rfl⟩, hΦ, fun j => ⟨(hc j).1, (hc j).2.1, ?_⟩,
      image_branches hUe hOU hbr Φ T hT, map_branches hUo hOo hUe hOU hmap Φ hΦ T hT⟩
    have := (hc j).2.2
    exact ContinuousLinearEquiv.isAddHaarMeasure_map (branchE T (V j)) (μV j)

end Sat18Com
end RationalBilliards
