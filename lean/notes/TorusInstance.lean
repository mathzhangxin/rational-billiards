/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import Batteries.Tactic.OpenPrivate
import RationalBilliards.Strata.AbelianStratum
import PaperLib.Dynamics.HomogeneousTeichmullerRigidity.TorusUniformization

/-!
# The class `IsAbelianStratum` has an instance: the stratum `H(0)` of flat tori

PaperLib proves that `TorusStratum` satisfies its own class
(`Dynamics.isAbelianStratum_torusStratum`).  Here: it satisfies the class of this project
(`RationalBilliards.IsAbelianStratum`), which has one more clause, that `A` is the flat area.

* `volume_rep`: two sets of representatives of a set of the torus have the same Lebesgue measure;
* `coeff_one`: the form of PaperLib's torus is `dw` in the charts of its atlas;
* `flatArea_torus`: the flat area of the torus with periods `p` is the determinant of `p`;
* `isAbelianStratum_torus`: the instance.

The proof of the clause `surfaceModel` in `isAbelianStratum_torus`, apart from the area, is copied
from PaperLib (`TorusUniformization.lean`, Google DeepMind, Apache License 2.0).

This file is not part of the build: it needs 71 modules of PaperLib, TauCeti and Mathlib that the
project does not import (see `sat/strata.md`).  No `sorry`, no axiom.
-/

open MeasureTheory Set Filter Topology Dynamics
open scoped ENNReal Manifold Dynamics Matrix MatrixGroups Pointwise

namespace RationalBilliards
namespace TorusInstance

open Sat13

open private torusDeformedCharts_deriv_trans from
  PaperLib.Dynamics.HomogeneousTeichmullerRigidity.TorusSurfaceModel
open private TorusTS torusStratum_fiber_subsingleton exists_torusPeriodCone_equiv_of_torusTS
  continuous_pathPeriod_of_isContinuousFamily from
  PaperLib.Dynamics.HomogeneousTeichmullerRigidity.TorusUniformization

/-- the unit square of the lattice `ℤ[i]` -/
noncomputable abbrev Q : Set ℂ := ZSpan.fundamentalDomain Complex.basisOneI

lemma fund : IsAddFundamentalDomain gaussianLattice Q (volume : Measure ℂ) :=
  ZSpan.isAddFundamentalDomain Complex.basisOneI volume

lemma volume_Q : volume Q = 1 := by
  rw [measure_congr (ZSpan.fundamentalDomain_ae_parallelepiped Complex.basisOneI volume)]
  have := Complex.orthonormalBasisOneI.volume_parallelepiped
  rwa [← Complex.toBasis_orthonormalBasisOneI, OrthonormalBasis.coe_toBasis]

/-- two sets of representatives have the same measure -/
lemma volume_rep {D : Set GaussianTorus} {t : Set ℂ} (ht : MeasurableSet t)
    (hinj : InjOn torusProj t) (him : torusProj '' t = D) :
    volume t = volume (Q ∩ torusProj ⁻¹' D) := by
  rw [fund.measure_eq_tsum t, ← measure_iUnion]
  · congr 1
    ext z
    simp only [mem_iUnion, mem_inter_iff, mem_preimage, exists_and_right]
    rw [and_comm]
    refine and_congr_right fun _ => ?_
    rw [← him]
    constructor
    · rintro ⟨g, w, hw, rfl⟩
      refine ⟨w, hw, ?_⟩
      exact (Quotient.sound (AddAction.orbitRel_apply.2 ⟨g, rfl⟩)).symm
    · rintro ⟨w, hw, h⟩
      obtain ⟨g, hg⟩ := AddAction.orbitRel_apply.1 (Quotient.exact h.symm)
      exact ⟨g, w, hw, hg⟩
  · intro g g' hg
    refine Set.disjoint_left.2 ?_
    rintro _ ⟨⟨a, ha, rfl⟩, -⟩ ⟨⟨b, hb, hb'⟩, -⟩
    refine hg ?_
    have h1 : torusProj a = torusProj b := by
      have e1 : torusProj (g +ᵥ a) = torusProj a :=
        Quotient.sound (AddAction.orbitRel_apply.2 ⟨g, rfl⟩)
      have e2 : torusProj (g' +ᵥ b) = torusProj b :=
        Quotient.sound (AddAction.orbitRel_apply.2 ⟨g', rfl⟩)
      rw [← e1, ← e2]; exact congrArg _ hb'.symm
    have h2 := hinj ha hb h1
    subst h2
    have h3 : (g' : ℂ) + a = g + a := hb'
    exact Subtype.ext (add_right_cancel h3).symm
  · exact fun g => (ht.const_vadd g).inter (ZSpan.fundamentalDomain_measurableSet _)

lemma mem_atlas_deformed (L : ℂ ≃L[ℝ] ℂ) {c : OpenPartialHomeomorph GaussianTorus ℂ}
    (hc : c ∈ atlas ℂ GaussianTorus) :
    c.transHomeomorph L.toHomeomorph ∈ (torusDeformedCharts L).atlas := ⟨c, hc, rfl⟩

lemma mem_maximalAtlas_deformed (p : TorusPeriodCone)
    {c : OpenPartialHomeomorph GaussianTorus ℂ} (hc : c ∈ atlas ℂ GaussianTorus) :
    c.transHomeomorph (torusPeriodCLE p).toHomeomorph ∈
      @IsManifold.maximalAtlas ℂ _ ℂ _ _ ℂ _ 𝓘(ℂ) 1 GaussianTorus _
        (torusDeformedCharts (torusPeriodCLE p)) :=
  @IsManifold.subset_maximalAtlas ℂ _ ℂ _ _ ℂ _ 𝓘(ℂ) 1 GaussianTorus _
    (torusDeformedCharts (torusPeriodCLE p)) (torusTranslationStructure p).isRiemannSurface _
    (mem_atlas_deformed _ hc)

/-- the coefficient, at `y`, of a form that is `dz` at `y` for the preferred chart `z` -/
lemma coeff_of_deriv {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) 1 S]
    (ω : TauCeti.RiemannSurface.OneForm S) (y : S)
    (hω : ω y = mvfderiv 𝓘(ℂ) (chartAt ℂ y) y) {e : OpenPartialHomeomorph S ℂ}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 S) (hy : y ∈ e.source)
    (hd : deriv (chartAt ℂ y ∘ e.symm) (e y) = 1) : ω.coeff e (e y) = 1 := by
  refine (TauCeti.RiemannSurface.OneForm.coeff_eq_iff ω he hy (c := 1)).mpr ?_
  rw [one_smul, hω]; symm
  rw [TauCeti.RiemannSurface.OneForm.mvfderiv_eq_deriv_smul he hy, hd, one_smul]

/-- the coefficient of `dz` in a chart of the atlas is `1` -/
lemma coeff_one (p : TorusPeriodCone) {c : OpenPartialHomeomorph GaussianTorus ℂ}
    (hc : c ∈ atlas ℂ GaussianTorus) {y : GaussianTorus} (hy : y ∈ c.source) :
    @TauCeti.RiemannSurface.OneForm.coeff GaussianTorus _
      (torusTranslationStructure p).complexCharts (torusTranslationStructure p).ω
      (c.transHomeomorph (torusPeriodCLE p).toHomeomorph) (torusPeriodCLE p (c y)) = 1 := by
  have he := mem_atlas_deformed (torusPeriodCLE p) hc
  have h1 := @chart_mem_atlas ℂ GaussianTorus _ _ (torusDeformedCharts (torusPeriodCLE p)) y
  have h2 := @mem_chart_source ℂ GaussianTorus _ _ (torusDeformedCharts (torusPeriodCLE p)) y
  have hd := torusDeformedCharts_deriv_trans _ h1 he h2 (show y ∈ _ from hy)
  exact @coeff_of_deriv GaussianTorus _ (torusDeformedCharts (torusPeriodCLE p))
    (torusTranslationStructure p).isRiemannSurface (torusTranslationStructure p).ω y rfl _
    (mem_maximalAtlas_deformed p hc) hy hd

/-- the determinant of the period matrix, as a linear map -/
lemma det_period (p : TorusPeriodCone) :
    LinearMap.det ((torusPeriodCLE p : ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ) = torusConeArea p := by
  rw [← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two, torusConeArea_def]
  simp [LinearMap.toMatrix_apply, Complex.coe_basisOneI, Complex.coe_basisOneI_repr]

/-- **the flat area of the torus with periods `p` is the determinant of `p`** -/
theorem flatArea_torus (p : TorusPeriodCone) :
    flatArea (torusTranslationStructure p) = ENNReal.ofReal (torusConeArea p) := by
  let _ : MeasurableSpace GaussianTorus := borel _
  have : BorelSpace GaussianTorus := ⟨rfl⟩
  have hπ : Continuous torusProj := continuous_quotient_mk'
  obtain ⟨T, hT, hTu⟩ := countable_cover_nhds_of_sigmaCompact (X := GaussianTorus)
    (f := fun x => (chartAt ℂ x).source) fun x =>
      (chartAt ℂ x).open_source.mem_nhds (mem_chart_source ℂ x)
  have hne : T.Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty] at h
    rw [h] at hTu
    simp only [mem_empty_iff_false, iUnion_false, iUnion_empty] at hTu
    exact empty_ne_univ hTu
  obtain ⟨f, rfl⟩ := hT.exists_eq_range hne
  let c : ℕ → OpenPartialHomeomorph GaussianTorus ℂ := fun n => chartAt ℂ (f n)
  let D : ℕ → Set GaussianTorus := disjointed fun n => (c n).source
  have hDs : ∀ n, D n ⊆ (c n).source := fun n => disjointed_subset _ n
  have hDm : ∀ n, MeasurableSet (D n) := fun n =>
    MeasurableSet.disjointed (fun n => (c n).open_source.measurableSet) n
  have hDd : Pairwise (Function.onFun Disjoint D) := disjoint_disjointed _
  have hDu : ⋃ n, D n = univ := by
    change ⋃ n, disjointed _ n = univ
    rw [iUnion_disjointed]; simpa using hTu
  -- one piece
  have key : ∀ n, energyMeas (torusTranslationStructure p) (torusTranslationStructure p).ω (D n) =
      ENNReal.ofReal (torusConeArea p) * volume (Q ∩ torusProj ⁻¹' D n) := fun n => by
    have hc : c n ∈ atlas ℂ GaussianTorus := chart_mem_atlas ℂ _
    have h1 := energyMeas_spec (torusTranslationStructure p) (torusTranslationStructure p).ω
      ((c n).transHomeomorph (torusPeriodCLE p).toHomeomorph) (mem_maximalAtlas_deformed p hc)
      (D n) (hDs n) (hDm n)
    have him : (c n).transHomeomorph (torusPeriodCLE p).toHomeomorph '' D n =
        (torusPeriodCLE p : ℂ →L[ℝ] ℂ) '' (c n '' D n) := by
      rw [image_image]; rfl
    have hcm : MeasurableSet (c n '' D n) := measurableSet_image (c n) (hDs n) (hDm n)
    have hLm : MeasurableSet ((torusPeriodCLE p : ℂ →L[ℝ] ℂ) '' (c n '' D n)) :=
      (torusPeriodCLE p).toHomeomorph.toMeasurableEquiv.measurableEmbedding.measurableSet_image.2
        hcm
    refine h1.trans ?_
    rw [him, setLIntegral_congr_fun (g := fun _ => 1) hLm, setLIntegral_one,
      Measure.addHaar_image_continuousLinearMap, det_period,
      abs_of_pos p.property]
    · congr 1
      obtain ⟨_, hsymm⟩ :=
        TauCeti.exists_symm_eq_addQuotientMk_of_mem_atlas_addQuotient hc
      have hs : ∀ y ∈ D n, torusProj (c n y) = y := fun y hy => by
        have := (hsymm _ ((c n).map_source (hDs n hy))).2
        rw [(c n).left_inv (hDs n hy)] at this
        exact this.symm
      refine volume_rep hcm ?_ ?_
      · rintro _ ⟨y, hy, rfl⟩ _ ⟨z, hz, rfl⟩ h
        rw [hs y hy, hs z hz] at h
        rw [h]
      · rw [image_image]
        exact (image_congr hs).trans (image_id' _)
    · rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
      have := coeff_one p hc (hDs n hy)
      dsimp only
      refine (congrArg (fun u : ℂ => ‖u‖ₑ ^ 2) this).trans ?_
      simp
  change energyMeas (torusTranslationStructure p) (torusTranslationStructure p).ω univ = _
  rw [← hDu]
  refine (measure_iUnion hDd hDm).trans ?_
  simp_rw [key]
  rw [ENNReal.tsum_mul_left, ← measure_iUnion, ← inter_iUnion, ← preimage_iUnion, hDu,
    preimage_univ, inter_univ, volume_Q, mul_one]
  · exact fun i j hij => ((hDd hij).preimage _).mono inter_subset_right inter_subset_right
  · exact fun n => (ZSpan.fundamentalDomain_measurableSet _).inter (hπ.measurable (hDm n))

/-- **the genus one stratum `H(0)` is an instance of the class `IsAbelianStratum` of this project**,
with the clause on the area -/
theorem isAbelianStratum_torus :
    RationalBilliards.IsAbelianStratum 1 (![0] : Fin 1 → ℕ) torusStratumArea := by
  refine IsAbelianStratum.of_paperLib isAbelianStratum_torusStratum ?_
  let p₀ : Fin 1 → GaussianTorus := fun _ ↦ torusProj 0
  let sec : TorusStratum → TorusPeriodCone := fun x ↦ (torusPeriodConeProj_surjective x).choose
  have hsec (x : TorusStratum) : torusPeriodConeProj (sec x) = x :=
    (torusPeriodConeProj_surjective x).choose_spec
  let α : TorusStratum → TorusTS := fun x ↦ torusTranslationStructure (sec x)
  refine ⟨GaussianTorus, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, p₀, α, Function.injective_of_subsingleton p₀, ?_, ?_, ?_, ?_,
    ?_, ?_⟩
  · intro q; exact (torusStratum_fiber_subsingleton q).finite
  · intro B x
    refine ⟨torusTranslationStructure (B • sec x), fun _ _ ↦ ?_, ?_⟩
    · rw [torusTranslationStructure_realCovector, torusTranslationStructure_realCovector,
        torusPeriodMatrix_sl2_smul, Matrix.mulVec_mulVec]
    · rw [isMarkedDiffeoEquiv_torusTranslationStructure_iff, hsec, torusPeriodConeProj_sl2_smul,
        hsec]
  · intro r x
    refine ⟨torusTranslationStructure (r • sec x), fun _ _ ↦ ?_, ?_⟩
    · rw [torusTranslationStructure_realCovector, torusTranslationStructure_realCovector,
        torusPeriodMatrix_posReal_smul, Matrix.mulVec_mulVec]
    · rw [isMarkedDiffeoEquiv_torusTranslationStructure_iff, hsec,
        torusPeriodConeProj_posReal_smul, hsec]
  · intro e he x₀ hx₀
    obtain ⟨s, hes, he_eq, hs_proj, -⟩ := exists_localInverse_of_mem_atlas_torusStratum he
    let U : Set TorusStratum := e.source
    let β : U → TorusTS := fun y ↦ torusTranslationStructure (s y)
    refine ⟨U, β, torusLoop, (1 : Matrix.GeneralLinearGroup (Fin (abelianPeriodDim 1 1)) ℤ),
      e.open_source, hx₀, Subset.rfl, ?_, ?_, ?_, ?_⟩
    · exact isContinuousFamily_torusTranslationStructure
        ((s.continuousOn.mono hes.le).domRestrict)
    · intro y
      change (torusTranslationStructure (s y.val)).IsMarkedDiffeoEquiv
        (torusTranslationStructure (sec y.val))
      rw [isMarkedDiffeoEquiv_torusTranslationStructure_iff, hsec, hs_proj y.val
          (hes ▸ y.property)]
    · intro j
      exact ⟨contMDiff_torusLoop j, ⟨0, (torusLoop_zero_one j).1.symm⟩,
        ⟨0, (torusLoop_zero_one j).2.symm⟩⟩
    · intro y
      have hsy := hs_proj y.val (hes ▸ y.property)
      have harea_y : torusStratumArea y.val = torusConeArea (s y.val) := by
        have h1 : torusConeArea (s y.val) = (torusPeriodConeToPosSL2 (s y.val)).1 ^ 2 := by
          change torusConeArea (s y.val) = (√(torusConeArea (s y.val))) ^ 2
          exact (Real.sq_sqrt (s y.val).property.le).symm
        conv_lhs => rw [← hsy]
        rw [torusPeriodConeProj_def, torusStratumArea_def, ← h1]
      have hey : (e y.val : PeriodSpace 2) = (s y.val).val := he_eq y.val y.property
      refine ⟨fun j ↦ ?_, ?_⟩
      · let j' : Fin 2 := j
        have hj : periodSpaceToComplex 2 (e y.val) j' =
            (torusTranslationStructure (s y.val)).pathPeriod (torusLoop j') := by
          rw [hey, torusTranslationStructure_pathPeriod_torusLoop]
        exact hj
      · dsimp only
        have h1 : (Matrix.GeneralLinearGroup.map (Int.castRingHom ℝ))
            (1 : Matrix.GeneralLinearGroup (Fin (abelianPeriodDim 1 1)) ℤ) = 1 := map_one _
        rw [h1, Matrix.GeneralLinearGroup.coe_one, Matrix.one_mulVec, Matrix.one_mulVec]
        rw [harea_y, torusConeArea_def, riemannBilinearArea_eq_re_im]
        simp only [Fin.sum_univ_one, Fin.val_zero, add_zero, periodSpaceToComplex_apply,
          Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re,
          Complex.mul_im, Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, zero_add]
        let q2 : PeriodSpace 2 := e y.val
        have hq2 : q2 = (s y.val).val := hey
        have h0 : q2.1 0 = (s y.val).val.1 0 := congrFun (congrArg Prod.fst hq2) 0
        have h1' : q2.1 1 = (s y.val).val.1 1 := congrFun (congrArg Prod.fst hq2) 1
        have h2 : q2.2 0 = (s y.val).val.2 0 := congrFun (congrArg Prod.snd hq2) 0
        have h3 : q2.2 1 = (s y.val).val.2 1 := congrFun (congrArg Prod.snd hq2) 1
        change (s y.val).val.1 0 * (s y.val).val.2 1 - (s y.val).val.1 1 * (s y.val).val.2 0 =
          q2.1 0 * q2.2 1 - q2.2 0 * q2.1 1
        rw [h0, h1', h2, h3]; ring
  · intro x₀ β hβ hβ0
    let w0 : unitInterval → ℂ := fun t ↦ (β t).pathPeriod (torusLoop 0)
    let w1 : unitInterval → ℂ := fun t ↦ (β t).pathPeriod (torusLoop 1)
    let det : unitInterval → ℝ := fun t ↦ (w0 t).re * (w1 t).im - (w1 t).re * (w0 t).im
    have hw0_cont : Continuous w0 := continuous_pathPeriod_of_isContinuousFamily β hβ 0
    have hw1_cont : Continuous w1 := continuous_pathPeriod_of_isContinuousFamily β hβ 1
    have hdet_cont : Continuous det := by fun_prop
    have hdet_ne : ∀ t : unitInterval, det t ≠ 0 := fun t ↦
      (exists_torusPeriodCone_equiv_of_torusTS (β t)).1
    let s : ℝ := if 0 < det 0 then 1 else -1
    have hs : s = 1 ∨ s = -1 := by dsimp [s]; split_ifs <;> simp
    have hdet_sign : ∀ t : unitInterval, 0 < s * det t := by
      have h0_pos : 0 < s * det 0 := by
        dsimp [s]; split_ifs with h
        · simpa using h
        · have hlt : det 0 < 0 := lt_of_le_of_ne (not_lt.mp h) (hdet_ne 0)
          linarith
      have hsdet_cont : Continuous (fun t : unitInterval ↦ s * det t) :=
        continuous_const.mul hdet_cont
      have hne_all : ∀ t : unitInterval, s * det t ≠ 0 := fun t ↦ by
        rcases hs with h1 | h1 <;> [simp [h1, hdet_ne t]; simp [h1, hdet_ne t]]
      intro t
      have himg : IsPreconnected (Set.range (fun t : unitInterval ↦ s * det t)) :=
        (isConnected_range hsdet_cont).isPreconnected
      have hno0 : (0 : ℝ) ∉ Set.range (fun t : unitInterval ↦ s * det t) := by
        rintro ⟨t', ht'⟩; exact hne_all t' ht'
      by_contra hle
      have hlt : s * det t < 0 := lt_of_le_of_ne (not_lt.mp hle) (hne_all t)
      have hmem0 : (0 : ℝ) ∈ Set.range (fun t : unitInterval ↦ s * det t) :=
        himg.ordConnected.out ⟨t, rfl⟩ ⟨0, rfl⟩ ⟨hlt.le, h0_pos.le⟩
      exact hno0 hmem0
    let φ : unitInterval → TorusPeriodCone := fun t ↦
      ⟨(![(w0 t).re, s * (w1 t).re], ![(w0 t).im, s * (w1 t).im]), by
        change 0 < (w0 t).re * (s * (w1 t).im) - (s * (w1 t).re) * (w0 t).im
        have := hdet_sign t; dsimp only [det] at this; linarith⟩
    have hφ_cont : Continuous φ := by
      refine Continuous.subtype_mk (Continuous.prodMk (continuous_pi fun j ↦ ?_)
        (continuous_pi fun j ↦ ?_)) _ <;> fin_cases j <;> fun_prop
    have hφ_equiv : ∀ t : unitInterval, (torusTranslationStructure (φ t)).IsMarkedDiffeoEquiv
        (β t) := fun t ↦
      (exists_torusPeriodCone_equiv_of_torusTS (β t)).2 s hs (hdet_sign t)
    have h0_eq : torusPeriodConeProj (φ 0) = x₀ := by
      rw [← hsec x₀, ← isMarkedDiffeoEquiv_torusTranslationStructure_iff]
      exact (hφ_equiv 0).trans hβ0
    let c : unitInterval → TorusStratum :=
      fun t ↦ if t = 0 then x₀ else torusPeriodConeProj (φ t)
    have hc_eq : c = torusPeriodConeProj ∘ φ := funext fun t ↦ by
      dsimp [c]; split_ifs with ht
      · rw [ht, h0_eq]
      · rfl
    refine ⟨c, hc_eq ▸ (isLocalHomeomorph_torusPeriodConeProj.continuous.comp hφ_cont),
      by simp [c], fun t ↦ ?_⟩
    rw [hc_eq]
    change (torusTranslationStructure (sec (torusPeriodConeProj (φ t)))).IsMarkedDiffeoEquiv
      (β t)
    have heq_t :
        (torusTranslationStructure (sec (torusPeriodConeProj (φ t)))).IsMarkedDiffeoEquiv
          (torusTranslationStructure (φ t)) := by
      rw [isMarkedDiffeoEquiv_torusTranslationStructure_iff, hsec]
    exact heq_t.trans (hφ_equiv t)
  · intro x
    have h1 : torusStratumArea x = torusConeArea (sec x) := by
      have h2 : torusConeArea (sec x) = (torusPeriodConeToPosSL2 (sec x)).1 ^ 2 := by
        change torusConeArea (sec x) = (√(torusConeArea (sec x))) ^ 2
        exact (Real.sq_sqrt (sec x).property.le).symm
      conv_lhs => rw [← hsec x]
      rw [torusPeriodConeProj_def, torusStratumArea_def, ← h2]
    rw [h1]
    exact flatArea_torus (sec x)

end TorusInstance
end RationalBilliards

#print axioms RationalBilliards.TorusInstance.isAbelianStratum_torus
