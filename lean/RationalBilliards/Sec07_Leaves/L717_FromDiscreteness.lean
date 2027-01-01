/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec08_Matching.ChartObjects
import RationalBilliards.Sec05_Flags.ComponentsAndTightness
import RationalBilliards.Sec07_Leaves.CommonUnits

/-!
# Lemma 7.17 from discreteness

The structure step of Lemma 7.17 (tex 2729–2733): "The projection of the algebra to `(r,α)` is
injective. A nonzero field in its kernel would give translations by a line at almost every fixed
`h`", by a disintegration at a rational parameter (`ae_slices_map_eq`). `ae_locSym_lcOf`: Lemma
7.17 at almost every centre of a label in the discrete case.
-/

open MeasureTheory Filter Topology Set ProbabilityTheory
open scoped ENNReal NNReal MatrixGroups CompactlySupported BoundedContinuousFunction

namespace RationalBilliards
namespace RaysV3

open LabelMeas Units2

variable {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]
  [MeasurableSpace Q] [BorelSpace Q]

/-! ### The structure step of Lemma 7.17 in abstract form -/

/-- translation of the `(t, z)` coordinates `(h, t, z) ↦ (h, (t, z) + v)` -/
def trTZ (v : ℝ × Q) (x : ℝ × ℝ × Q) : ℝ × ℝ × Q := (x.1, x.2 + v)

lemma measurable_trTZ (v : ℝ × Q) : Measurable (trTZ v) :=
  measurable_fst.prodMk (measurable_snd.add_const v)

omit [NormedSpace ℝ Q] [FiniteDimensional ℝ Q] [MeasurableSpace Q] [BorelSpace Q] in
lemma trTZ_preimage (v : ℝ × Q) (A : Set ℝ) (B : Set (ℝ × Q)) :
    trTZ v ⁻¹' (A ×ˢ B) = A ×ˢ ((· + v) ⁻¹' B) := by
  ext x; simp [trTZ]

omit [FiniteDimensional ℝ Q] [MeasurableSpace Q] [BorelSpace Q] in
/-- the flow of a kernel field `(0, 0, b, d)` is the translation of `(t, z)` by `L (b, d)` -/
lemma gAct_kernel (b : ℝ) (d : Q) (L : ℝ) :
    gAct (fieldFlow ((0 : ℝ), (0 : ℝ), b, d) L) = trTZ (L • (b, d)) := by
  funext x
  simp [gAct, fieldFlow, trTZ, Prod.ext_iff]

/-- **Disintegration at a rational parameter**: if the ray of `Θ = ∫ δ_h ⊗ κ_h dm(h)` is
preserved by the translation `trTZ v` with factor `c`, then almost every slice is preserved with
the same factor (test on a countable π-system of bounded open sets, `TestBasis`; the slices are
finite on balls, `hfin`). -/
theorem ae_slices_map_eq (Θ : Measure (ℝ × ℝ × Q)) (m : Measure ℝ) [SigmaFinite m]
    (κ : ℝ → Measure (ℝ × Q)) (hκ : ∀ B, MeasurableSet B → Measurable fun h => κ h B)
    (hdis : ∀ A B, MeasurableSet A → MeasurableSet B → Θ (A ×ˢ B) = ∫⁻ h in A, κ h B ∂m)
    (hfin : ∀ᵐ h ∂m, ∀ n : ℕ, κ h (Metric.closedBall 0 n) ≠ ∞)
    (v : ℝ × Q) (c : ℝ≥0∞) (hc : Θ.map (trTZ v) = c • Θ) :
    ∀ᵐ h ∂m, (κ h).map (· + v) = c • κ h := by
  obtain ⟨T⟩ := TestBasis.nonempty (X := ℝ × Q)
  have hv : Measurable fun x : ℝ × Q => x + v := measurable_id.add_const v
  have hU : ∀ U ∈ T.S, ∀ᵐ h ∂m, κ h ((· + v) ⁻¹' U) = c * κ h U := by
    intro U hUS
    have hUm : MeasurableSet U := (T.isOpen U hUS).measurableSet
    refine ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite (hκ _ (hv hUm))
      ((hκ U hUm).const_mul c) fun A hA _ => ?_
    rw [← hdis A _ hA (hv hUm), lintegral_const_mul _ (hκ U hUm), ← hdis A U hA hUm,
      ← trTZ_preimage, ← Measure.map_apply (measurable_trTZ v) (hA.prod hUm), hc,
      smul_apply, smul_eq_mul]
  have hall : ∀ᵐ h ∂m, ∀ U ∈ T.S, κ h ((· + v) ⁻¹' U) = c * κ h U :=
    (ae_ball_iff T.countable).2 hU
  filter_upwards [hall, hfin] with h hh hf
  refine Measure.ext_of_generateFrom_of_iUnion T.S T.B T.generate T.isPiSystem T.iUnion_B
    T.B_mem (fun n => ?_) fun U hUS => ?_
  · rw [Measure.map_apply hv (T.isOpen _ (T.B_mem n)).measurableSet]
    obtain ⟨r, hr⟩ := ((T.isBounded _ (T.B_mem n)).vadd (-v)).subset_closedBall 0
    obtain ⟨k, hk⟩ := exists_nat_ge r
    refine ne_top_of_le_ne_top (hf k) (measure_mono ?_)
    intro x hx
    refine Metric.closedBall_subset_closedBall hk (hr ?_)
    exact ⟨x + v, hx, by simp⟩
  · rw [Measure.map_apply hv (T.isOpen U hUS).measurableSet, smul_apply, smul_eq_mul]
    exact hh U hUS

omit [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q] [BorelSpace Q] in
/-- an `m`-almost sure property of the time coordinate holds `Θ`-almost surely -/
lemma ae_fst_of_ae (Θ : Measure (ℝ × ℝ × Q)) (m : Measure ℝ)
    (κ : ℝ → Measure (ℝ × Q))
    (hdis : ∀ A B, MeasurableSet A → MeasurableSet B → Θ (A ×ˢ B) = ∫⁻ h in A, κ h B ∂m)
    {P : ℝ → Prop} (hP : ∀ᵐ h ∂m, P h) : ∀ᵐ x ∂Θ, P x.1 := by
  obtain ⟨N, hsub, hNm, hN0⟩ := exists_measurable_superset_of_null (ae_iff.1 hP)
  rw [ae_iff]
  refine measure_mono_null (fun x hx => ?_) (show Θ (N ×ˢ univ) = 0 from ?_)
  · exact ⟨hsub hx, mem_univ _⟩
  · rw [hdis N univ hNm MeasurableSet.univ]
    exact setLIntegral_measure_zero _ _ hN0

/-- slices are a.s. finite on balls (the enlarged measure is finite on compact sets) -/
lemma ae_slices_fin (Θ : Measure (ℝ × ℝ × Q)) [IsFiniteMeasureOnCompacts Θ] (m : Measure ℝ)
    (κ : ℝ → Measure (ℝ × Q)) (hκ : ∀ B, MeasurableSet B → Measurable fun h => κ h B)
    (hdis : ∀ A B, MeasurableSet A → MeasurableSet B → Θ (A ×ˢ B) = ∫⁻ h in A, κ h B ∂m) :
    ∀ᵐ h ∂m, ∀ n : ℕ, κ h (Metric.closedBall 0 n) ≠ ∞ := by
  rw [ae_all_iff]
  intro n
  have hB : MeasurableSet (Metric.closedBall (0 : ℝ × Q) n) := measurableSet_closedBall
  have hk : ∀ k : ℕ, ∀ᵐ h ∂m, h ∈ Icc (-(k : ℝ)) k → κ h (Metric.closedBall 0 n) ≠ ∞ := by
    intro k
    have hlt : ∫⁻ h in Icc (-(k : ℝ)) k, κ h (Metric.closedBall 0 n) ∂m ≠ ∞ := by
      rw [← hdis _ _ measurableSet_Icc hB]
      exact ((isCompact_Icc.prod (isCompact_closedBall _ _)).measure_lt_top).ne
    have := ae_lt_top (hκ _ hB) hlt
    rw [ae_restrict_iff' measurableSet_Icc] at this
    filter_upwards [this] with h hh hmem
    exact (hh hmem).ne
  filter_upwards [ae_all_iff.2 hk] with h hh
  obtain ⟨k, hk⟩ := exists_nat_ge |h|
  exact hh k ⟨by linarith [neg_abs_le h], by linarith [le_abs_self h]⟩

/-- **"A nonzero field in its kernel would give translations by a line at almost every fixed
`h`, by disintegration at rational parameters and closure. This contradicts discreteness"**
(proof of Lemma 7.17, tex 2729–2733), in abstract form.

`Θ` is the enlarged centered ray of (7.7) on `(h, t, z)`, `m`, `κ` a disintegration of it over the
time `h`. Hypotheses: `Θ` finite on compact sets (D: "this gives a Radon measure up to scale", tex
2691), `hΘ0` (D/E: `Θ ≠ 0`, proved a.e. on the stratum by `ae_theta77_ne_zero`; necessary: the zero
measure preserves every ray); `m, κ, hκ, hdis` (D: a disintegration over `h`; constructed in
`exists_slices`); `hdisc` (the discrete case at the slices, "This contradicts discreteness of
`J_x`"). Conclusion: the kernel of the projection of the ray algebra to `(r, α)` is zero. -/
theorem hker_of_slices (Θ : Measure (ℝ × ℝ × Q)) [IsFiniteMeasureOnCompacts Θ] (hΘ0 : Θ ≠ 0)
    (m : Measure ℝ) [SigmaFinite m]
    (κ : ℝ → Measure (ℝ × Q)) (hκ : ∀ B, MeasurableSet B → Measurable fun h => κ h B)
    (hdis : ∀ A B, MeasurableSet A → MeasurableSet B → Θ (A ×ˢ B) = ∫⁻ h in A, κ h B ∂m)
    (hdisc : ∀ᵐ x ∂Θ, lineal (rayStab (ℝ × Q) (κ x.1)) = ⊥)
    (b : ℝ) (d : Q) (hF : ((0 : ℝ), (0 : ℝ), b, d) ∈ rayAlgebra Θ) : b = 0 ∧ d = 0 := by
  have hfin := ae_slices_fin Θ m κ hκ hdis
  have hq : ∀ q : ℚ, ∀ᵐ h ∂m, ((q : ℝ) • (b, d)) ∈ rayStab (ℝ × Q) (κ h) := by
    intro q
    obtain ⟨c, hc0, hct, hc⟩ := hF q
    rw [gAct_kernel] at hc
    filter_upwards [ae_slices_map_eq Θ m κ hκ hdis hfin _ c hc] with h hh
    exact mem_rayStab_self.2 ⟨c, hc0, hct, hh⟩
  have hall := ae_fst_of_ae Θ m κ hdis (ae_all_iff.2 hq)
  have hfin' := ae_fst_of_ae Θ m κ hdis hfin
  have hne : (ae Θ).NeBot := ae_neBot.2 hΘ0
  obtain ⟨x, hx1, hx2, hx3⟩ := (hall.and (hfin'.and hdisc)).exists
  have hT : Testable (κ x.1) := by
    refine Or.inr ⟨inferInstance, ⟨fun K hK => ?_⟩⟩
    obtain ⟨r, hr⟩ := hK.isBounded.subset_closedBall 0
    obtain ⟨k, hk⟩ := exists_nat_ge r
    exact (measure_mono (hr.trans (Metric.closedBall_subset_closedBall hk))).trans_lt
      (lt_top_iff_ne_top.2 (hx2 k))
  have hmem : ((b, d) : ℝ × Q) ∈ lineal (rayStab (ℝ × Q) (κ x.1)) :=
    (mem_lineal_iff_rat (isClosed_rayStab hT)).2 hx1
  rw [hx3, Submodule.mem_bot, Prod.ext_iff] at hmem
  exact hmem

/-- **Slices of a σ-finite measure on `ℝ × (ℝ × Q)` at fixed time** -/
theorem exists_slices (Θ : Measure (ℝ × ℝ × Q)) [SigmaFinite Θ] :
    ∃ (m : Measure ℝ) (κ : ℝ → Measure (ℝ × Q)), IsFiniteMeasure m ∧
      (∀ B, MeasurableSet B → Measurable fun h => κ h B) ∧
      ∀ A B, MeasurableSet A → MeasurableSet B → Θ (A ×ˢ B) = ∫⁻ h in A, κ h B ∂m := by
  obtain ⟨g, gpos, gm, gint⟩ := exists_pos_lintegral_lt_of_sigmaFinite Θ one_ne_zero
  set f : ℝ × ℝ × Q → ℝ≥0∞ := fun x => (g x : ℝ≥0∞) with hf
  have hfm : Measurable f := measurable_coe_nnreal_ennreal.comp gm
  have hf0 : ∀ x, f x ≠ 0 := fun x => by simp [hf, (gpos x).ne']
  have hft : ∀ x, f x ≠ ∞ := fun x => ENNReal.coe_ne_top
  set ρ := Θ.withDensity f with hρ
  have : IsFiniteMeasure ρ := isFiniteMeasure_withDensity (gint.trans ENNReal.one_lt_top).ne
  have hΘρ : Θ = ρ.withDensity fun x => (f x)⁻¹ :=
    (withDensity_inv_same hfm (Eventually.of_forall hf0) (Eventually.of_forall hft)).symm
  have hinv : Measurable fun x => (f x)⁻¹ := hfm.inv
  refine ⟨ρ.fst, fun h => (ρ.condKernel h).withDensity fun y => (f (h, y))⁻¹, inferInstance,
    fun B hB => ?_, fun A B hA hB => ?_⟩
  · simp_rw [withDensity_apply _ hB]
    have hu : Measurable (Function.uncurry fun (h : ℝ) (y : ℝ × Q) => (f (h, y))⁻¹) := hinv
    exact hu.setLIntegral_kernel_prod_right (κ := ρ.condKernel) hB
  · rw [hΘρ, withDensity_apply _ (hA.prod hB)]
    conv_lhs => rw [← ρ.disintegrate ρ.condKernel]
    rw [Measure.setLIntegral_compProd hinv hA hB]
    refine setLIntegral_congr_fun hA fun h _ => ?_
    rw [withDensity_apply _ hB]

/-- the time marginal of the chosen slicing (`exists_slices`) -/
noncomputable def sliceM (Θ : Measure (ℝ × ℝ × Q)) [SigmaFinite Θ] : Measure ℝ :=
  (exists_slices Θ).choose

/-- **the slice of `Θ` at time `h`** (chosen) -/
noncomputable def sliceK (Θ : Measure (ℝ × ℝ × Q)) [SigmaFinite Θ] : ℝ → Measure (ℝ × Q) :=
  (exists_slices Θ).choose_spec.choose

instance (Θ : Measure (ℝ × ℝ × Q)) [SigmaFinite Θ] : IsFiniteMeasure (sliceM Θ) :=
  (exists_slices Θ).choose_spec.choose_spec.1

lemma measurable_sliceK (Θ : Measure (ℝ × ℝ × Q)) [SigmaFinite Θ] (B : Set (ℝ × Q))
    (hB : MeasurableSet B) : Measurable fun h => sliceK Θ h B :=
  (exists_slices Θ).choose_spec.choose_spec.2.1 B hB

lemma slice_apply (Θ : Measure (ℝ × ℝ × Q)) [SigmaFinite Θ] {A : Set ℝ} {B : Set (ℝ × Q)}
    (hA : MeasurableSet A) (hB : MeasurableSet B) :
    Θ (A ×ˢ B) = ∫⁻ h in A, sliceK Θ h B ∂(sliceM Θ) :=
  (exists_slices Θ).choose_spec.choose_spec.2.2 A B hA hB

/-- **Lemma 7.17, structure step, for the constructed slices** (`hker_of_slices` with
`sliceM`, `sliceK`): the only hypothesis besides `Θ ≠ 0` is the discrete case at almost every
slice. -/
theorem hker_of_sliceK (Θ : Measure (ℝ × ℝ × Q)) [IsFiniteMeasureOnCompacts Θ] [SigmaFinite Θ]
    (hΘ0 : Θ ≠ 0) (hdisc : ∀ᵐ x ∂Θ, lineal (rayStab (ℝ × Q) (sliceK Θ x.1)) = ⊥)
    (b : ℝ) (d : Q) (hF : ((0 : ℝ), (0 : ℝ), b, d) ∈ rayAlgebra Θ) : b = 0 ∧ d = 0 :=
  hker_of_slices Θ hΘ0 (sliceM Θ) (sliceK Θ) (measurable_sliceK Θ)
    (fun _ _ hA hB => slice_apply Θ hA hB) hdisc b d hF

/-- `J` does not change under a translation of the measure -/
lemma mem_rayStab_map_add_iff (μ : Measure (ℝ × Q)) (v w : ℝ × Q) :
    w ∈ rayStab (ℝ × Q) (μ.map (· + v)) ↔ w ∈ rayStab (ℝ × Q) μ := by
  have hv : ∀ u : ℝ × Q, Measurable fun x : ℝ × Q => x + u := fun u => measurable_id.add_const u
  have hcomm : (μ.map (· + v)).map (· + w) = (μ.map (· + w)).map (· + v) := by
    rw [Measure.map_map (hv w) (hv v), Measure.map_map (hv v) (hv w)]
    congr 1
    funext x
    simp only [Function.comp, add_right_comm]
  rw [mem_rayStab_self, mem_rayStab_self]
  constructor
  · rintro ⟨c, hc0, hct, hc⟩
    refine ⟨c, hc0, hct, ?_⟩
    have h := congrArg (fun ρ : Measure (ℝ × Q) => ρ.map (· + -v)) (hcomm.symm.trans hc)
    simp only at h
    rw [Measure.map_map (hv _) (hv v), Measure.map_smul _ (hv _).aemeasurable,
      Measure.map_map (hv _) (hv v)] at h
    have e : ((fun x : ℝ × Q => x + -v) ∘ fun x => x + v) = id := by
      funext x; simp
    rwa [e, Measure.map_id, Measure.map_id] at h
  · rintro ⟨c, hc0, hct, hc⟩
    exact ⟨c, hc0, hct, by rw [hcomm, hc, Measure.map_smul _ (hv v).aemeasurable]⟩

/-- **The discrete case is invariant under an affine change of coordinates and of the scale**
("At another center of the same larger coset the measure is its translate, when expressed in
the same units", tex 2532–2533; Lemma 7.11: transport is linear on `W⁺/W` up to a scalar). -/
lemma lineal_eq_bot_of_affine {μ ν : Measure (ℝ × Q)} (L : (ℝ × Q) ≃ₗ[ℝ] (ℝ × Q)) (v : ℝ × Q)
    {a : ℝ≥0∞} (ha0 : a ≠ 0) (hat : a ≠ ∞) (hν : ν = a • (μ.map fun w => L w + v))
    (hμ : lineal (rayStab (ℝ × Q) μ) = ⊥) : lineal (rayStab (ℝ × Q) ν) = ⊥ := by
  have hLm : Measurable (L : ℝ × Q → ℝ × Q) :=
    (L.toLinearMap.continuous_of_finiteDimensional).measurable
  have hLm' : Measurable (L.symm : ℝ × Q → ℝ × Q) :=
    (L.symm.toLinearMap.continuous_of_finiteDimensional).measurable
  have hv' : ∀ u : ℝ × Q, Measurable fun x : ℝ × Q => x + u := fun u => measurable_id.add_const u
  have hmap : (μ.map fun w => L w + v) = (μ.map L).map (· + v) := by
    rw [Measure.map_map (hv' v) hLm]
    rfl
  have key : ∀ w, w ∈ rayStab (ℝ × Q) ν → L.symm w ∈ rayStab (ℝ × Q) μ := by
    intro w hw
    rw [hν, mem_rayStab, Centered.preservesRay_smul_iff ha0 hat (by fun_prop),
      ← mem_rayStab, hmap, mem_rayStab_map_add_iff] at hw
    exact (mem_rayStab_map_iff (L := L.toLinearMap) (L' := L.symm.toLinearMap) hLm hLm'
      (fun z => L.symm_apply_apply z) (fun z => L.apply_symm_apply z) μ w).1 hw
  rw [eq_bot_iff]
  intro w hw
  have h1 : L.symm w ∈ lineal (rayStab (ℝ × Q) μ) := mem_lineal.2 fun t => by
    rw [← map_smul]
    exact key _ (mem_lineal.1 hw t)
  rw [hμ, Submodule.mem_bot] at h1
  rw [Submodule.mem_bot, ← L.apply_symm_apply w, h1, map_zero]

/-- a property of almost every point holds at almost every point of the leaf through almost
every point -/
lemma ae_ae_leaf {Y B : Type*} [MeasurableSpace Y] [MeasurableSpace B] {m : Measure Y}
    {π : Y → B} {β : Measure B} {κ : B → Measure Y} (h : IsFiberDisintegration m π β κ)
    {P : Y → Prop} (hP : ∀ᵐ x ∂m, P x) : ∀ᵐ p ∂m, ∀ᵐ x ∂κ (π p), P x := by
  set S := (toMeasurable m {x | ¬ P x})ᶜ
  have hSm : MeasurableSet S := (measurableSet_toMeasurable _ _).compl
  have hS0 : m Sᶜ = 0 := by rw [compl_compl, measure_toMeasurable]; exact ae_iff.1 hP
  have hb := Cosets.ae_leaf_compl_null h hSm hS0
  set N := {b | κ b Sᶜ ≠ 0}
  have hNm : MeasurableSet N :=
    (measurableSet_singleton 0).compl.preimage (h.measurable_leaf _ hSm.compl)
  have hN0 : β N = 0 := by
    rw [ae_iff] at hb
    simpa [N] using hb
  have hpre : m (π ⁻¹' N) = 0 := by
    rw [h.measure_eq _ (h.measurable_proj hNm)]
    refine lintegral_eq_zero_of_ae_eq_zero ?_
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 hN0] with b hbN
    rw [h.leaf_preimage hNm b, indicator_of_notMem hbN]
    rfl
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 hpre] with p hp
  have hp' : κ (π p) Sᶜ = 0 := by
    by_contra hne
    exact hp hne
  refine measure_mono_null (fun x hx => ?_) hp'
  exact fun h' => h' (subset_toMeasurable m _ hx)

/-! ### Degeneracy tests -/

end RaysV3
end RationalBilliards

namespace RationalBilliards
namespace Thm18

open Dynamics Moduli Centered LabelMeas Units2 SectionToBox ExperimentCore StratumExp Glue18 Meas77
  RaysV3

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type*} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}

namespace StratumInputs

variable [hS : IsAbelianStratum g κ A] {𝔐 : SurfaceModel g κ A} {μ : Measure (unitAreaLocus A)}
  {I : StratumInputs 𝔐 μ}

/-- **The link between the slices of the enlarged centered measure (7.7) and the centered
measures `θ_x` of the coordinate data `D`** (G): at almost every center `p`, for `Θ_p`-almost
every coordinate point `x = (h, t, z)` and almost every free coordinate `u`, the slice of `Θ_p` at
time `h` (`sliceK`, constructed by disintegration, `exists_slices`) is the centered measure of
`D` at the point `Ψ p (x, u)` of that slice, up to an invertible affine change of coordinates of
`W⁺/W` and a positive finite scalar.  Paper: "Slicing first at `h` and then at `(t, z)` gives
precisely the previous cosets" (tex 2686); "At another center of the same larger coset the
measure is its translate, when expressed in the same units" (tex 2532–2533); Lemma 7.11
(transport changes the coordinates of (7.3) linearly, up to a scalar).  The statement does not
depend on the chosen version of the slices (two versions differ by a positive scalar density in
`h`, absorbed in `a`). -/
def SliceLink {dw dq : ℕ} (D : I.CoordData dw dq) (η : Measure (unitAreaLocus A))
    {B : Type*} (qc : I.G.Mt → B) (lc : B → Measure I.G.Mt) {w : ℕ}
    (φ : (Fin w → ℝ) → ℝ≥0∞) (Ψ : I.G.Mt → (ℝ × ℝ × (Fin dq → ℝ)) × (Fin w → ℝ) → I.G.Mt) :
    Prop :=
  ∀ᵐ p ∂(I.G.lift η), ∀ᵐ x ∂(theta77 φ (Ψ p) (lc (qc p))),
    ∀ᵐ u ∂(volume : Measure (Fin w → ℝ)), ∃ (L : (ℝ × (Fin dq → ℝ)) ≃ₗ[ℝ] (ℝ × (Fin dq → ℝ)))
      (v : ℝ × (Fin dq → ℝ)) (a : ℝ≥0∞), a ≠ 0 ∧ a ≠ ∞ ∧
      sliceK (theta77 φ (Ψ p) (lc (qc p))) x.1 =
        a • ((D.zetaU η (Ψ p (x, u))).map fun z => L z + v)

/-- **The kernel is zero in the discrete case** (tex 2729–2733). The rays are the constructed
measures `Θ_p = theta77 φ (Ψ p) (lc (qc p))` of (7.7). Hypotheses:
* `hdis` (D: the enlarged disintegration of the counting lift, tex 2685);
* `φ` (D: the bump, tex 2690), `Ψ, hΨ` (G: the coordinates `a_h H_{tv+z+Mu} Z_0`, tex 2681–2683);
* `h77` (formula (7.7), "Hence the unweighted conditional measure is `du dΘ(h,t,z)`", tex
  2687–2690; it follows from flat volume along `W`);
* `SL` (G: `SliceLink`, the slices of `Θ_p` are the centered measures `θ_x` of `D`);
* `hcompl` (Lemma 7.2, complete centers a.s.);
* `hdisc` (the alternative: `CaseAt (DiscC (D.zetaU η)) η`, the discrete case of Corollary 7.15 for
  the centered measures of the same coordinate data `D`). Proof: the leaf through a.e. center is
  carried by discrete complete centers (`ae_ae_leaf`); by (7.7) so are `Θ_p ⊗ du`-a.e. coordinate
  points; `SliceLink` transfers discreteness to the slices (`lineal_eq_bot_of_affine`); then
  `hker_of_sliceK`. -/
theorem ae_hker_of_discC {dw dq : ℕ} (D : I.CoordData dw dq) (η : Measure (unitAreaLocus A))
    {B : Type*} [MeasurableSpace B] {qc : I.G.Mt → B} {νc : Measure B}
    {lc : B → Measure I.G.Mt} (hdis : IsFiberDisintegration (I.G.lift η) qc νc lc) {w : ℕ}
    (φ : (Fin w → ℝ) → ℝ≥0∞)
    (Ψ : I.G.Mt → (ℝ × ℝ × (Fin dq → ℝ)) × (Fin w → ℝ) → I.G.Mt)
    (hΨ : ∀ p, Measurable (Ψ p))
    (h77 : ∀ᵐ p ∂(I.G.lift η), ∃ c : ℝ≥0∞,
      lc (qc p) = c • ((theta77 φ (Ψ p) (lc (qc p))).prod
        (volume : Measure (Fin w → ℝ))).map (Ψ p))
    (SL : SliceLink D η qc lc φ Ψ)
    (hcompl : ∀ᵐ q ∂(I.G.lift η), I.G.comp q ∈ I.G.completeC)
    (hdisc : I.CaseAt (I.DiscC (D.zetaU η)) η) :
    ∀ᵐ p ∂(I.G.lift η), ∀ (b : ℝ) (d : Fin dq → ℝ),
      ((0 : ℝ), (0 : ℝ), b, d) ∈ rayAlgebra (theta77 φ (Ψ p) (lc (qc p))) → b = 0 ∧ d = 0 := by
  have hD : ∀ᵐ q ∂(I.G.lift η), I.DiscC (D.zetaU η) q := by
    filter_upwards [hdisc, hcompl] with q h1 h2
    exact h1 h2
  filter_upwards [I.ae_theta77_ne_zero η hdis φ Ψ h77, I.ae_leaf_ne_zero hdis, SL,
    ae_ae_leaf hdis hD, h77] with p hΘ0 hl0 hun hgood ⟨c, hc⟩
  intro b d hF
  set Θ := theta77 φ (Ψ p) (lc (qc p)) with hΘ
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [zero_smul] at hc
    exact hl0 hc
  have hgood' : ∀ᵐ y ∂(Θ.prod (volume : Measure (Fin w → ℝ))),
      I.DiscC (D.zetaU η) (Ψ p y) := by
    rw [hc, Measure.ae_ennreal_smul_measure_iff hc0] at hgood
    exact ae_of_ae_map (hΨ p).aemeasurable hgood
  have hgood'' := Measure.ae_ae_of_ae_prod hgood'
  have hne : (ae (volume : Measure (Fin w → ℝ))).NeBot := ae_neBot.2 (NeZero.ne _)
  refine hker_of_sliceK Θ hΘ0 ?_ b d hF
  filter_upwards [hgood'', hun] with x hx hx'
  obtain ⟨u, hu1, L, v, a, ha0, hat, hκ⟩ := (hx.and hx').exists
  exact lineal_eq_bot_of_affine L v ha0 hat hκ hu1

variable (I) in
/-- **Lemma 7.17 given the structure step**: the conclusion as a function of `hker` (the
injectivity of the projection of the ray algebra, the only place where discreteness of `J_x` is
used, tex 2731–2733). It follows from the other data of the stage. -/
def Lemma717Given (η : Measure (unitAreaLocus A)) {B : Type*} (qc : I.G.Mt → B)
    (lc : B → Measure I.G.Mt) {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    [FiniteDimensional ℝ Q] [MeasurableSpace Q] [BorelSpace Q] {w : ℕ}
    (φ : (Fin w → ℝ) → ℝ≥0∞) (Ψ : I.G.Mt → (ℝ × ℝ × Q) × (Fin w → ℝ) → I.G.Mt) : Prop :=
  (∀ᵐ p ∂(I.G.lift η), ∀ (b : ℝ) (d : Q),
      ((0 : ℝ), (0 : ℝ), b, d) ∈ rayAlgebra (theta77 φ (Ψ p) (lc (qc p))) → b = 0 ∧ d = 0) →
    ∀ᵐ p ∂(I.G.lift η), LocSym (theta77 φ (Ψ p) (lc (qc p)))

/-- **Lemma 7.17 at almost every center of a label in the discrete case**: `Lemma717Given` (the
other steps of Lemma 7.17) with `hker` from `ae_hker_of_discC` (hypotheses classified there). -/
theorem ae_locSym_of_discC {dw dq : ℕ} (D : I.CoordData dw dq) (η : Measure (unitAreaLocus A))
    {B : Type*} [MeasurableSpace B] {qc : I.G.Mt → B} {νc : Measure B}
    {lc : B → Measure I.G.Mt} (hdis : IsFiberDisintegration (I.G.lift η) qc νc lc) {w : ℕ}
    (φ : (Fin w → ℝ) → ℝ≥0∞)
    (Ψ : I.G.Mt → (ℝ × ℝ × (Fin dq → ℝ)) × (Fin w → ℝ) → I.G.Mt)
    (hΨ : ∀ p, Measurable (Ψ p))
    (h77 : ∀ᵐ p ∂(I.G.lift η), ∃ c : ℝ≥0∞,
      lc (qc p) = c • ((theta77 φ (Ψ p) (lc (qc p))).prod
        (volume : Measure (Fin w → ℝ))).map (Ψ p))
    (SL : SliceLink D η qc lc φ Ψ)
    (hcompl : ∀ᵐ q ∂(I.G.lift η), I.G.comp q ∈ I.G.completeC)
    (hG : Lemma717Given I η qc lc φ Ψ)
    (hdisc : I.CaseAt (I.DiscC (D.zetaU η)) η) :
    ∀ᵐ p ∂(I.G.lift η), LocSym (theta77 φ (Ψ p) (lc (qc p))) :=
  hG (ae_hker_of_discC D η hdis φ Ψ hΨ h77 SL hcompl hdisc)

/-! ### The pinned leaves of the enlarged disintegration -/

variable (I) in
open Classical in
/-- **The leaf measures of the enlarged disintegration** (tex 2685: "Use the same weighted
disintegration as above"): a chosen disintegration of the counting lift of `η` over the enlarged
coset map `qc` (the zero family if there is none; there is one for finite `η`, `exists_fiberDis`).
-/
noncomputable def lcOf {B : Type*} [MeasurableSpace B] (qc : I.G.Mt → B)
    (η : Measure (unitAreaLocus A)) : B → Measure I.G.Mt :=
  if h : ∃ (β : Measure B) (κ' : B → Measure I.G.Mt),
      IsFiberDisintegration (I.G.lift η) qc β κ' then h.choose_spec.choose else fun _ => 0

lemma lcOf_spec {B : Type*} [MeasurableSpace B] {qc : I.G.Mt → B}
    {η : Measure (unitAreaLocus A)}
    (h : ∃ (β : Measure B) (κ' : B → Measure I.G.Mt),
      IsFiberDisintegration (I.G.lift η) qc β κ') :
    ∃ β : Measure B, IsFiberDisintegration (I.G.lift η) qc β (lcOf I qc η) := by
  classical
  refine ⟨h.choose, ?_⟩
  unfold lcOf
  simp only [h, ↓reduceDIte]
  exact h.choose_spec.choose_spec

/-- the enlarged disintegration exists for finite labels -/
theorem exists_fiberDis (I7 : Sec7Inputs I.G) (η : Measure (unitAreaLocus A))
    [IsFiniteMeasure η] {B : Type*} [MeasurableSpace B] [MeasurableEq B] {qc : I.G.Mt → B}
    (hqc : Measurable qc) :
    ∃ (β : Measure B) (κ' : B → Measure I.G.Mt), IsFiberDisintegration (I.G.lift η) qc β κ' := by
  have := I7.standardBorel
  have := I.isLocallyFiniteMeasure_lift I7 η
  obtain ⟨β, κ', -, -, h⟩ := exists_kernel_disintegration (I.G.lift η) hqc
  exact ⟨β, κ', h⟩

/-- **Lemma 7.17 at almost every center of a discrete label, for the pinned leaves**
`lcOf I qc η`: as `ae_locSym_of_discC`, with the disintegration constructed (`exists_fiberDis`;
`I7` G, `η` finite D, `qc` measurable into a space with measurable diagonal D). -/
theorem ae_locSym_lcOf {dw dq : ℕ} (D : I.CoordData dw dq) (η : Measure (unitAreaLocus A))
    [IsFiniteMeasure η] (I7 : Sec7Inputs I.G) {B : Type*} [MeasurableSpace B] [MeasurableEq B]
    {qc : I.G.Mt → B} (hqc : Measurable qc) {w : ℕ} (φ : (Fin w → ℝ) → ℝ≥0∞)
    (Ψ : I.G.Mt → (ℝ × ℝ × (Fin dq → ℝ)) × (Fin w → ℝ) → I.G.Mt)
    (hΨ : ∀ p, Measurable (Ψ p))
    (h77 : ∀ᵐ p ∂(I.G.lift η), ∃ c : ℝ≥0∞,
      lcOf I qc η (qc p) = c • ((theta77 φ (Ψ p) (lcOf I qc η (qc p))).prod
        (volume : Measure (Fin w → ℝ))).map (Ψ p))
    (SL : SliceLink D η qc (lcOf I qc η) φ Ψ)
    (hcompl : ∀ᵐ q ∂(I.G.lift η), I.G.comp q ∈ I.G.completeC)
    (hG : Lemma717Given I η qc (lcOf I qc η) φ Ψ)
    (hdisc : I.CaseAt (I.DiscC (D.zetaU η)) η) :
    ∀ᵐ p ∂(I.G.lift η), LocSym (theta77 φ (Ψ p) (lcOf I qc η (qc p))) := by
  obtain ⟨β, hdis⟩ := lcOf_spec (exists_fiberDis I7 η hqc)
  exact ae_locSym_of_discC D η hdis φ Ψ hΨ h77 SL hcompl hG hdisc

end StratumInputs
end Thm18
end RationalBilliards
