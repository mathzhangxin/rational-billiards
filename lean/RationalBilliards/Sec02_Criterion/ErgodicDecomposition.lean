/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec02_Criterion.Labels

/-!
# Ergodic decomposition for the upper triangular group

`hasErgodicDecomposition_upperTriangular`: an invariant probability measure of the upper triangular
group on the stratum is an integral of ergodic ones; by [EMM15, Theorem 1.3] it is
`SL(2, ℝ)`-invariant, and the ergodic decomposition of a one-parameter subgroup is then one for the
group (Mautner). Lemma 2.3 without this as a hypothesis: `tendsto_backward_averages''`.
-/

open MeasureTheory Filter Topology Set ProbabilityTheory
open scoped ENNReal MatrixGroups

namespace RationalBilliards
namespace ErgodicDecompositionP

open Dynamics Labels BackwardMoments

section Mautner

variable {Z : Type*} [TopologicalSpace Z] [R1Space Z] [MeasurableSpace Z] [BorelSpace Z]
  [MulAction SL(2, ℝ) Z] [ContinuousSMul SL(2, ℝ) Z]

/-- **Mautner phenomenon for invariant sets.**  For an `SL(2, ℝ)`-invariant finite measure `ζ`,
a measurable set invariant under every `u_t` is invariant mod `ζ` under every `g ∈ SL(2, ℝ)`. -/
theorem preimage_smul_ae_eq_of_horoInvariant (ζ : Measure Z) [IsFiniteMeasure ζ]
    [ζ.InnerRegularCompactLTTop] [SMulInvariantMeasure SL(2, ℝ) Z ζ] {C : Set Z}
    (hC : MeasurableSet C) (hinv : ∀ t : ℝ, (fun z : Z => SL2.uSL t • z) ⁻¹' C = C)
    (g : SL(2, ℝ)) : (fun z : Z => g • z) ⁻¹' C =ᵐ[ζ] C := by
  set π := koopmanRep SL(2, ℝ) ζ ℝ ℝ with hπ
  set v : Lp ℝ 2 ζ := indicatorConstLp 2 hC (measure_ne_top ζ C) (1 : ℝ) with hv
  have hvae : (v : Z → ℝ) =ᵐ[ζ] C.indicator (fun _ => (1 : ℝ)) := indicatorConstLp_coeFn
  have hcomp : ∀ h : SL(2, ℝ), (π h v : Z → ℝ) =ᵐ[ζ]
      fun x => C.indicator (fun _ => (1 : ℝ)) (h⁻¹ • x) := fun h => by
    refine (coeFn_koopmanRep ζ h v).trans ?_
    exact (measurePreserving_smul h⁻¹ ζ).quasiMeasurePreserving.ae_eq_comp hvae
  have hfix : ∀ s : ℝ, π (sl2UpperHorocycle s) v = v := by
    intro s
    apply Lp.ext
    refine (hcomp _).trans (Eventually.of_forall fun x => ?_) |>.trans hvae.symm
    have hinv' : (sl2UpperHorocycle s)⁻¹ = SL2.uSL (-s) := by
      rw [← SL2.uSL_eq]
      exact inv_eq_of_mul_eq_one_right (by rw [SL2.uSL_mul, add_neg_cancel, SL2.uSL_zero])
    have hx := congrArg (fun S => x ∈ S) (hinv (-s))
    simp only [mem_preimage] at hx
    simp only [hinv']
    by_cases h : x ∈ C
    · rw [indicator_of_mem h, indicator_of_mem (hx.mpr h)]
    · rw [indicator_of_notMem h, indicator_of_notMem (fun h' => h (hx.mp h'))]
  have hall := sl2_apply_eq_self_of_forall_sl2UpperHorocycle_eq
    (isUnitary_koopmanRep SL(2, ℝ) ζ ℝ ℝ) (isJointlyContinuous_koopmanRep SL(2, ℝ) ζ ℝ ℝ)
    hfix g⁻¹
  have h1 := hcomp g⁻¹
  rw [hall] at h1
  filter_upwards [h1.symm.trans hvae] with x hx
  simp only [inv_inv] at hx
  change g • x ∈ C ↔ x ∈ C
  by_cases h : x ∈ C <;> by_cases h' : g • x ∈ C <;> simp_all

end Mautner

section Labels

variable {Z : Type*} [TopologicalSpace Z] [MeasurableSpace Z] [BorelSpace Z]
  [MulAction SL(2, ℝ) Z] [ContinuousSMul SL(2, ℝ) Z]

/-- If every set of the `U`-invariant σ-algebra is `g`-invariant mod `ζ`, the label measures of
`(g • ·)⁻¹' E` and `E` agree almost everywhere (uniqueness of the conditional expectation). -/
theorem labelOf_real_preimage_smul [StandardBorelSpace Z] [Nonempty Z]
    (ζ : Measure Z) [IsFiniteMeasure ζ] [SMulInvariantMeasure SL(2, ℝ) Z ζ] (g : SL(2, ℝ))
    (hC : ∀ C, MeasurableSet[horoInvariants Z] C → (fun z : Z => g • z) ⁻¹' C =ᵐ[ζ] C)
    {E : Set Z} (hE : MeasurableSet E) :
    ∀ᵐ z ∂ζ, (labelOf ζ z).real ((fun y : Z => g • y) ⁻¹' E) = (labelOf ζ z).real E := by
  have hm : Measurable fun y : Z => g • y := (continuous_const_smul g).measurable
  have hE' : MeasurableSet ((fun y : Z => g • y) ⁻¹' E) := hm hE
  have hfi : Integrable (E.indicator (1 : Z → ℝ)) ζ := (integrable_const 1).indicator hE
  have hfi' : Integrable (((fun y : Z => g • y) ⁻¹' E).indicator (1 : Z → ℝ)) ζ :=
    (integrable_const 1).indicator hE'
  have key : ζ[E.indicator (1 : Z → ℝ) | horoInvariants Z] =ᵐ[ζ]
      ζ[((fun y : Z => g • y) ⁻¹' E).indicator (1 : Z → ℝ) | horoInvariants Z] := by
    refine ae_eq_condExp_of_forall_setIntegral_eq horoInvariants_le hfi'
      (fun s _ _ => integrable_condExp.integrableOn) (fun C hC' _ => ?_)
      stronglyMeasurable_condExp.aestronglyMeasurable
    have hCm : MeasurableSet C := horoInvariants_le C hC'
    have hmeas : ζ (C ∩ ((fun y : Z => g • y) ⁻¹' E)) = ζ (C ∩ E) := by
      calc ζ (C ∩ ((fun y : Z => g • y) ⁻¹' E))
          = ζ (((fun y : Z => g • y) ⁻¹' C) ∩ ((fun y : Z => g • y) ⁻¹' E)) :=
            measure_congr ((hC C hC').symm.inter EventuallyEqSet.rfl)
        _ = ζ (C ∩ E) := by
            rw [← preimage_inter]
            exact measure_preimage_smul ζ g (C ∩ E)
    rw [setIntegral_condExp horoInvariants_le hfi hC', setIntegral_indicator hE,
      setIntegral_indicator hE']
    simp only [Pi.one_apply]
    rw [setIntegral_const, setIntegral_const, measureReal_def, measureReal_def, hmeas]
  filter_upwards [key, condExp_ae_eq_integral_labelOf ζ hfi,
    condExp_ae_eq_integral_labelOf ζ hfi'] with z h1 h2 h3
  rw [← integral_indicator_one hE', ← integral_indicator_one hE, ← h3, ← h2, h1]

/-- A finite measure invariant under a dense sequence of `SL(2, ℝ)` is invariant under every
element (continuity of `h ↦ ∫ φ (h • y) dη`). -/
theorem map_smul_eq_of_denseRange [TopologicalSpace.PseudoMetrizableSpace Z]
    {η : Measure Z} [IsFiniteMeasure η] {D : ℕ → SL(2, ℝ)} (hD : DenseRange D)
    (h : ∀ n, η.map (fun y => D n • y) = η) (g : SL(2, ℝ)) :
    η.map (fun y => g • y) = η := by
  have hm : ∀ h : SL(2, ℝ), Measurable fun y : Z => h • y :=
    fun h => (continuous_const_smul h).measurable
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun φ => ?_
  have hF : Continuous fun h : SL(2, ℝ) => ∫ y, φ (h • y) ∂η :=
    continuous_of_dominated (bound := fun _ => ‖φ‖)
      (fun h => (φ.continuous.comp (continuous_const_smul h)).aestronglyMeasurable)
      (fun h => Eventually.of_forall fun y => φ.norm_coe_le_norm _) (integrable_const _)
      (Eventually.of_forall fun y => φ.continuous.comp (continuous_id.smul continuous_const))
  have heq := hD.equalizer hF continuous_const (f := D) (h := fun _ => ∫ y, φ y ∂η)
    (funext fun n => by
      change ∫ y, φ (D n • y) ∂η = ∫ y, φ y ∂η
      conv_rhs => rw [← h n]
      rw [integral_map (hm _).aemeasurable φ.continuous.aestronglyMeasurable])
  rw [integral_map (hm _).aemeasurable φ.continuous.aestronglyMeasurable]
  exact congrFun heq g

/-- A measure `η` invariant under `SL(2, ℝ)` and ergodic under `U` is ergodic under
every subgroup `P ⊇ U`. -/
theorem ergodicSMul_of_horocycle {P : Subgroup SL(2, ℝ)} (hP : horocycleSubgroup ≤ P)
    {η : Measure Z} (hinv : ∀ g : SL(2, ℝ), η.map (fun y => g • y) = η)
    (herg : ErgodicSMul horocycleSubgroup Z η) : ErgodicSMul P Z η where
  measure_preimage_smul c F hF := by
    change η ((fun w => (c : SL(2, ℝ)) • w) ⁻¹' F) = η F
    rw [← Measure.map_apply (continuous_const_smul _).measurable hF, hinv]
  aeconst_of_forall_preimage_smul_ae_eq {F} hF h :=
    herg.aeconst_of_forall_preimage_smul_ae_eq hF fun c => h ⟨c, hP c.2⟩

end Labels

section Decomposition

variable {Z : Type*} [TopologicalSpace Z] [PolishSpace Z] [MeasurableSpace Z] [BorelSpace Z]
  [MulAction SL(2, ℝ) Z] [ContinuousSMul SL(2, ℝ) Z]

/-- **Ergodic decomposition of an `SL(2, ℝ)`-invariant measure** for any subgroup `P` containing
the horocycle group: an `SL(2, ℝ)`-invariant probability measure `ζ` on a Polish space is the
barycentre `Q.join` of a probability measure `Q` carried by `P`-ergodic probability measures.
(`Q` is the law of the labels `labelOf ζ`, which are a.e. `SL(2, ℝ)`-invariant by the Mautner
phenomenon.) -/
theorem exists_ergodicDecomposition_of_SL2_invariant (ζ : Measure Z) [IsProbabilityMeasure ζ]
    [SMulInvariantMeasure SL(2, ℝ) Z ζ] (P : Subgroup SL(2, ℝ)) (hP : horocycleSubgroup ≤ P) :
    ∃ Q : Measure (Measure Z), IsProbabilityMeasure Q ∧ ζ = Q.join ∧
      ∀ᵐ η ∂Q, IsProbabilityMeasure η ∧ ErgodicSMul P Z η := by
  let _ : PseudoMetricSpace Z := TopologicalSpace.pseudoMetrizableSpacePseudoMetric Z
  have : Nonempty Z := nonempty_of_isProbabilityMeasure ζ
  have hm : ∀ h : SL(2, ℝ), Measurable fun y : Z => h • y :=
    fun h => (continuous_const_smul h).measurable
  have hU : ∀ s : ℝ, ζ.map (fun z => SL2.uSL s • z) = ζ := fun s =>
    (measurePreserving_smul (SL2.uSL s) ζ).map_eq
  set lab := labelOf ζ with hlab_def
  have hlabm : Measurable lab := measurable_labelOf ζ
  obtain ⟨V, hV⟩ := exists_isApproxFamily (Z := Z)
  have hgen := ae_isPositiveGeneric_labelOf ζ hU hV
  have hbind : ζ = ζ.bind lab := Theorem18Top.eq_bind_of_ae_generic ζ hU lab hlabm
    (hgen.mono fun z hz => ⟨inferInstance, hz⟩)
  -- `lab z` is a label of `z`
  have hlabel : ∀ᵐ z ∂ζ, IsLabel (lab z) z := by
    obtain ⟨lab', -, hlab', -⟩ := exists_label ζ hU
    filter_upwards [hlab', hgen] with z h1 h2
    have := h1.1
    rwa [IsPositiveGeneric.unique h1.2.2 h2] at h1
  -- `g`-invariance of the labels for each fixed `g`
  have hinvg : ∀ g : SL(2, ℝ), ∀ᵐ z ∂ζ, (lab z).map (fun y => g • y) = lab z := by
    intro g
    have hC : ∀ C, MeasurableSet[horoInvariants Z] C → (fun z : Z => g • z) ⁻¹' C =ᵐ[ζ] C :=
      fun C hC => by
        obtain ⟨hCm, hCinv⟩ := measurableSet_horoInvariants.1 hC
        exact preimage_smul_ae_eq_of_horoInvariant ζ hCm hCinv g
    have h := fun s => labelOf_real_preimage_smul ζ g hC (hV.1 s).measurableSet
    filter_upwards [ae_all_iff.2 h] with z hz
    refine eq_of_isApproxFamily hV ?_ fun s => ?_
    · rw [Measure.map_apply (hm g) MeasurableSet.univ, preimage_univ]
    · rw [Measure.map_apply (hm g) (hV.1 s).measurableSet]
      exact (measureReal_eq_measureReal_iff).1 (hz s)
  obtain ⟨D, hD⟩ := TopologicalSpace.exists_dense_seq SL(2, ℝ)
  -- the good points
  set good : Z → Prop := fun z => IsProbabilityMeasure (lab z) ∧ ErgodicSMul P Z (lab z)
    with hgood_def
  have hgood : ∀ᵐ z ∂ζ, good z := by
    filter_upwards [hlabel, ae_all_iff.2 fun n => hinvg (D n)] with z hz hzD
    have := hz.1
    exact ⟨hz.1, ergodicSMul_of_horocycle hP (map_smul_eq_of_denseRange hD hzD) hz.2.1⟩
  set N := toMeasurable ζ {z | ¬ good z} with hN_def
  have hNm : MeasurableSet N := measurableSet_toMeasurable _ _
  have hN0 : ζ N = 0 := by
    rw [measure_toMeasurable]
    exact ae_iff.1 hgood
  have hNgood : ∀ z ∉ N, good z := fun z hz => by
    by_contra h
    exact hz (subset_toMeasurable _ _ h)
  have hlabN : ∀ᵐ z ∂ζ, lab z N = 0 := by
    have h := hN0
    rw [hbind, Measure.bind_apply hNm hlabm.aemeasurable] at h
    have h2 := (lintegral_eq_zero_iff (f := fun z => lab z N)
      ((Measure.measurable_coe hNm).comp hlabm)).1 h
    filter_upwards [h2] with z hz
    exact hz
  -- a measurable set of good measures carrying the law of the labels
  set S : Set (Measure Z × Z) := Prod.fst ⁻¹' {η : Measure Z | η univ = 1} ∩
    ((⋂ s, {p : Measure Z × Z | p.1 (V s) = lab p.2 (V s)}) ∩ Prod.snd ⁻¹' Nᶜ) with hS_def
  have hS1 : MeasurableSet {η : Measure Z | η univ = 1} :=
    measurableSet_eq_fun (Measure.measurable_coe MeasurableSet.univ) measurable_const
  have hS : MeasurableSet S := by
    refine (measurable_fst hS1).inter ((MeasurableSet.iInter fun s => ?_).inter
      (measurable_snd hNm.compl))
    exact measurableSet_eq_fun
      ((Measure.measurable_coe (hV.1 s).measurableSet).comp measurable_fst)
      ((Measure.measurable_coe (hV.1 s).measurableSet).comp (hlabm.comp measurable_snd))
  let k : Kernel (Measure Z) Z :=
    { toFun := fun η => if η univ = 1 then η else 0
      measurable' := Measurable.ite hS1 measurable_id measurable_const }
  have hk : ∀ η : Measure Z, η univ = 1 → k η = η := fun η h => by
    change (if η univ = 1 then η else 0) = η
    simp [h]
  have : IsFiniteKernel k := ⟨⟨1, ENNReal.one_lt_top, fun η => by
    change (if η univ = 1 then η else 0) univ ≤ 1
    split_ifs with h
    · exact h.le
    · simp⟩⟩
  set T : Set (Measure Z) := {η | η univ = 1 ∧ k η (Prod.mk η ⁻¹' S) = 1} with hT_def
  have hT : MeasurableSet T :=
    hS1.inter (measurableSet_eq_fun (Kernel.measurable_kernel_prodMk_left hS) measurable_const)
  have hTgood : ∀ η ∈ T, IsProbabilityMeasure η ∧ ErgodicSMul P Z η := by
    rintro η ⟨h1, h2⟩
    rw [hk η h1] at h2
    obtain ⟨w, hw⟩ : (Prod.mk η ⁻¹' S).Nonempty := by
      by_contra hne
      rw [not_nonempty_iff_eq_empty] at hne
      rw [hne, measure_empty] at h2
      exact zero_ne_one h2
    obtain ⟨-, hwV, hwN⟩ := hw
    have : IsFiniteMeasure η := ⟨by rw [h1]; exact ENNReal.one_lt_top⟩
    have heq : η = lab w := eq_of_isApproxFamily hV (by rw [h1, measure_univ])
      fun s => mem_iInter.1 hwV s
    rw [heq]
    exact hNgood w hwN
  have hlabT : ∀ᵐ z ∂ζ, lab z ∈ T := by
    filter_upwards [hlabN, ae_ae_labelOf_eq ζ hV] with z hzN hzat
    have h1 : lab z univ = 1 := measure_univ
    refine ⟨h1, ?_⟩
    rw [hk _ h1]
    have hsl : MeasurableSet (Prod.mk (lab z) ⁻¹' S) := measurable_prodMk_left hS
    rw [← measure_univ (μ := lab z)]
    refine (ae_mem_iff_measure_eq hsl.nullMeasurableSet).1 ?_
    filter_upwards [hzat, measure_eq_zero_iff_ae_notMem.1 hzN] with w hw hwN
    have hw' : lab w = lab z := hw
    refine ⟨h1, mem_iInter.2 fun s => ?_, hwN⟩
    change lab z (V s) = lab w (V s)
    rw [hw']
  refine ⟨ζ.map lab, inferInstance, hbind, ?_⟩
  filter_upwards [(ae_map_iff hlabm.aemeasurable hT).2 hlabT] with η hη
  exact hTgood η hη

end Decomposition

section Stratum

open Moduli

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type*} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A]

/-- The horocycle group is contained in the upper triangular group. -/
lemma horocycleSubgroup_le_upperTriangular : horocycleSubgroup ≤ SL2.upperTriangular := by
  rw [horocycleSubgroup, Subgroup.closure_le]
  rintro _ ⟨s, rfl⟩
  change ((SL2.uSL s : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) 1 0 = 0
  rw [SL2.uSL_eq, sl2UpperHorocycle_def]
  simp

include hS in
/-- **Ergodic decomposition for the upper triangular group** on the unit-area locus of an
ordinary stratum of genus `≥ 2`: the hypothesis `hdec` of Lemma 2.3.  By [EMM15, Theorem 1.3]
(`EMM15.P_invariant_SL2_invariant`, from the stratum axiom and the (G) hypothesis
`SurfaceModel.CoverFacts 𝔐`) a `P`-invariant probability measure is
`SL(2, ℝ)`-invariant, and `exists_ergodicDecomposition_of_SL2_invariant` applies. -/
theorem hasErgodicDecomposition_upperTriangular (hg : 2 ≤ g) (hκ : ∀ i, 1 ≤ κ i)
    (𝔐 : SurfaceModel g κ A) [𝔐.CoverFacts] :
    HasErgodicDecomposition g κ A SL2.upperTriangular := by
  intro ζ hζ hP
  have := EMM15.P_invariant_SL2_invariant hg hκ 𝔐 ζ
  have := polishSpace_unitAreaLocus (g := g) (κ := κ) (A := A)
  exact exists_ergodicDecomposition_of_SL2_invariant ζ SL2.upperTriangular
    horocycleSubgroup_le_upperTriangular

/-- **Lemma 2.3, convergence of the averaged backward measures**, without the ergodic decomposition
hypothesis (`tendsto_backward_averages'` with `hdec` supplied by
`hasErgodicDecomposition_upperTriangular`). -/
theorem tendsto_backward_averages'' (hg : 2 ≤ g) (hκ : ∀ i, 1 ≤ κ i)
    (𝔐 : SurfaceModel g κ A) [𝔐.CoverFacts] (x₀ : unitAreaLocus A) (μ : Measure (unitAreaLocus A))
    (hμ : IsAffineInvariantMeasure (abelianPeriodDim g m) A μ)
    (herg : ErgodicSMul SL(2, ℝ) (unitAreaLocus A) μ)
    (hdich : SupportDichotomy g κ A 𝔐 x₀)
    (huniq : AffineUnique g κ A x₀ μ)
    (ν : Measure (unitAreaLocus A)) (hνM : ν (closure (MulAction.orbit SL(2, ℝ) x₀))ᶜ = 0)
    (hheight : ∀ N ∈ 𝔐.excludedLoci x₀, ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ j : ℕ,
      ∫⁻ y, 𝔐.height hg hκ N y ∂(ν.map fun y => SL2.aSL (-(j : ℝ)) • y) ≤ C)
    (ρ : Measure (unitAreaLocus A)) [IsProbabilityMeasure ρ]
    (hρU : ∀ σ : ℝ, ρ.map (fun y => SL2.uSL σ • y) = ρ)
    {c : ℝ≥0∞} (hc : c ≠ ∞) (hρν : ρ ≤ c • ν) :
    Tendsto (discAvgP ρ) atTop (𝓝 ⟨μ, hμ.isProbabilityMeasure⟩) ∧
      Tendsto (contAvgP ρ) atTop (𝓝 ⟨μ, hμ.isProbabilityMeasure⟩) :=
  tendsto_backward_averages' hg hκ 𝔐 x₀ μ hμ herg
    (hasErgodicDecomposition_upperTriangular hg hκ 𝔐) hdich huniq ν hνM hheight ρ hρU hc hρν

end Stratum

end ErgodicDecompositionP
end RationalBilliards
