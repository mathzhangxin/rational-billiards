/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import Mathlib.Analysis.SpecialFunctions.Sigmoid
import Mathlib.MeasureTheory.Constructions.UnitInterval
import Mathlib.MeasureTheory.Measure.Typeclasses.NoAtoms
import Mathlib.Probability.CDF

/-!
# A measurable coupling of the atomless members of a kernel

For a Markov kernel `κ` from `𝒜` to a standard Borel space `Xs` there is one jointly measurable map
`Ψ : (𝒜 × Xs) × 𝒜 → Xs` such that `x ↦ Ψ ((a, x), a')` sends `κ a` to `κ a'` whenever `κ a` has no
atoms (`exists_coupling`): the probability integral transform (`measure_cdf_le`, `map_pit`)
followed by the representation of kernels by the uniform law. Used in
`Sec08_Matching/ChartLayer.lean` to fill the
branch cover of the global charts at the zero depth.
-/

open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ENNReal unitInterval

namespace RationalBilliards
namespace Sat6Coupling

/-! ## The representation of kernels (copied from Mathlib, see the header) -/

section Representation

open Function ENNReal unitInterval

variable {X Y : Type*} {mX : MeasurableSpace X} [Nonempty Y] {mY : MeasurableSpace Y}
    [StandardBorelSpace Y]

private lemma exists_measurable_map_eq_unitInterval_aux (κ : Kernel X I) [IsMarkovKernel κ] :
    ∃ (f : X → I → I), Measurable (uncurry f) ∧ ∀ a, volume.map (f a) = κ a := by
  let f := fun s (t : I) ↦ sSup {x | (κ s).real (Icc 0 x) < t}
  have measurable_f : Measurable (uncurry f) := by
    refine measurable_of_Ioi fun a ↦ ?_
    simp only [preimage, uncurry, mem_Ioi]
    have h_monotone s : Monotone (fun x ↦ (κ s).real (Icc 0 x)) :=
      fun x y hxy ↦ measureReal_mono (by gcongr)
    have sSup_eq_iUnion_rat : {x : X × I | a < f x.1 x.2} =
        ⋃ (q : ℚ) (hqI : ↑q ∈ I) (_ : a < (q : ℝ)), {e | (κ e.1).real (Icc 0 ⟨q, hqI⟩) < e.2} := by
      ext e
      simp only [lt_sSup_iff, mem_ofPred_eq, Subtype.exists, mem_Icc, Rat.cast_nonneg,
        mem_iUnion, exists_prop, exists_and_left, f]
      constructor
      · rintro ⟨y, hyI, y_mem, (hy : a.val < y)⟩
        obtain ⟨q, hqa, hqy⟩ := exists_rat_btwn hy
        refine ⟨q, hqa, ⟨?_, hqy.le.trans hyI.2⟩, lt_of_lt_of_le' y_mem (h_monotone e.1 hqy.le)⟩
        simp [← Rat.cast_nonneg (K := ℝ), a.property.1.trans hqa.le]
      · intro he
        obtain ⟨q, hqa, hqI, h⟩ := he
        refine ⟨q, ⟨by simp [hqI.1], hqI.2⟩, h, ?_⟩
        change a.val < q
        simp [hqa]
    rw [sSup_eq_iUnion_rat]
    refine MeasurableSet.iUnion (fun b ↦ MeasurableSet.iUnion
      (fun bI ↦ MeasurableSet.iUnion (fun _ ↦ ?_)))
    refine measurableSet_lt ?_ measurable_snd.subtypeVal
    simp_rw [measureReal_def]
    have hκ := κ.measurable_coe (s := Icc 0 ⟨b, bI⟩) measurableSet_Icc
    fun_prop
  refine ⟨f, measurable_f, fun a ↦ (volume.map (f a)).ext_of_Iic (κ a) fun x ↦ ?_⟩
  have Iic_to_Icc : Iic x = Icc 0 x := by ext; simp
  have κ_in_I : ((κ a).real (Icc 0 x)) ∈ I := ⟨measureReal_nonneg, measureReal_le_one⟩
  simp_rw [volume.map_apply measurable_f.of_uncurry_left measurableSet_Iic, preimage,
    mem_Iic, Iic_to_Icc, ← ofReal_measureReal (measure_ne_top (κ a) _), ← volume_Iic ⟨_, κ_in_I⟩]
  congr with ξ
  constructor
  · intro (hξ : f a ξ ≤ x)
    change ξ ≤ (κ a).real (Icc 0 x)
    by_cases hx : x = 1
    · simp [hx, ← univ_eq_Icc, ξ.property.2]
    let g := fun y ↦ (κ a).real (Icc 0 y)
    let nebot : NeBot (𝓝[>] x) := by
      refine nhdsGT_neBot_of_exists_gt ?_
      use 1
      exact lt_of_le_of_ne x.property.2 hx
    refine le_of_tendsto_of_tendsto (b := 𝓝[>] x) (g := g) continuousWithinAt_const ?_ ?_
    · let h := cdf ((κ a).map Subtype.val)
      have h_continuousWithinAt := continuousWithinAt_Ioi_iff_Ici.mpr (h.right_continuous x)
      simp_rw [g, ← unitInterval.cdf_eq_real (κ a)]
      exact h_continuousWithinAt.comp (Continuous.continuousWithinAt (by fun_prop)) (fun y hy ↦ hy)
    · refine eventually_nhdsWithin_of_forall fun y hy ↦ ?_
      by_contra! h
      simp only [sSup_le_iff, f] at hξ
      specialize hξ y h
      grind
  · intro (hξ : ξ ≤ (κ a).real (Icc 0 x))
    simp only [sSup_le_iff, f]
    intro c hc
    by_contra! h
    have h_lt : ¬ (κ a).real (Icc 0 x) ≤ (κ a).real (Icc 0 c) := not_le.mpr (lt_of_le_of_lt' hξ hc)
    refine h_lt ?_
    gcongr
    simp

theorem exists_measurable_map_eq_unitInterval (κ : Kernel X Y) [IsMarkovKernel κ] :
    ∃ (f : X → I → Y), Measurable (uncurry f) ∧ ∀ a, volume.map (f a) = κ a := by
  let g := sigmoid ∘ embeddingReal Y
  have hg := measurableEmbedding_sigmoid_comp_embeddingReal Y
  have hκg : IsMarkovKernel (κ.map g) := Kernel.IsMarkovKernel.map κ hg.measurable
  have hg'κ : κ = (κ.map g).map hg.invFun := by
    rw [← Kernel.map_comp_right _ hg.measurable (by fun_prop), LeftInverse.id hg.leftInverse_invFun,
      Kernel.map_id]
  obtain ⟨f', hf', hf'κ⟩ := exists_measurable_map_eq_unitInterval_aux (κ.map g)
  refine ⟨fun a u ↦ hg.invFun (f' a u), by fun_prop, fun a ↦ ?_⟩
  rw [hg'κ, Kernel.map_apply _ (by fun_prop), ← hf'κ, Measure.map_map (by fun_prop) (by fun_prop)]
  rfl

end Representation

/-! ## The probability integral transform -/

/-- the distribution function of an atomless law is continuous -/
lemma continuous_cdf (ν : Measure ℝ) [IsProbabilityMeasure ν] [NullSingletonClass ν] :
    Continuous (cdf ν) := by
  refine continuous_iff_continuousAt.2 fun x => ?_
  have h0 : (cdf ν).measure {x} = 0 := by rw [measure_cdf]; exact measure_singleton x
  rw [StieltjesFunction.measure_singleton, ENNReal.ofReal_eq_zero, sub_nonpos] at h0
  have h1 : Function.leftLim (cdf ν) x = cdf ν x :=
    le_antisymm ((monotone_cdf ν).leftLim_le le_rfl) h0
  exact continuousAt_iff_continuous_left'_right'.2
    ⟨(monotone_cdf ν).continuousWithinAt_Iio_iff_leftLim_eq.2 h1,
      continuousWithinAt_Ioi_iff_Ici.2 ((cdf ν).right_continuous x)⟩

/-- **the probability integral transform**: an atomless law gives the mass `t` to the points where
its distribution function is at most `t` -/
lemma measure_cdf_le (ν : Measure ℝ) [IsProbabilityMeasure ν] [NullSingletonClass ν] {t : ℝ}
    (h0 : 0 ≤ t) (h1 : t ≤ 1) : ν {r | cdf ν r ≤ t} = ENNReal.ofReal t := by
  have hc := continuous_cdf ν
  have key : ∀ s : ℝ, 0 < s → s < 1 → ν {r | cdf ν r ≤ s} = ENNReal.ofReal s := by
    intro s hs0 hs1
    set T : Set ℝ := {r | cdf ν r ≤ s} with hT
    have hTc : IsClosed T := isClosed_le hc continuous_const
    obtain ⟨a, ha⟩ := ((tendsto_cdf_atBot ν).eventually (gt_mem_nhds hs0)).exists
    obtain ⟨b, hb⟩ := ((tendsto_cdf_atTop ν).eventually (lt_mem_nhds hs1)).exists
    have hne : T.Nonempty := ⟨a, ha.le⟩
    have hbd : BddAbove T := ⟨b, fun r hr => by
      by_contra hlt
      exact absurd (hb.trans_le (monotone_cdf ν (not_le.1 hlt).le)) (not_lt.2 hr)⟩
    have hmem := hTc.csSup_mem hne hbd
    set c := sSup T with hcdef
    have hval : cdf ν c = s := by
      refine le_antisymm hmem ?_
      by_contra hlt
      obtain ⟨r, hr, hr'⟩ := ((hc.continuousAt.eventually (gt_mem_nhds (not_le.1 hlt))).filter_mono
        nhdsWithin_le_nhds |>.and (self_mem_nhdsWithin : Ioi c ∈ 𝓝[>] c)).exists
      exact absurd (le_csSup hbd (show r ∈ T from le_of_lt hr)) (not_le.2 hr')
    have he : T = Iic c := by
      ext r
      exact ⟨fun hr => le_csSup hbd hr, fun hr => (monotone_cdf ν hr).trans hmem⟩
    rw [he, ← ofReal_cdf, hval]
  rcases h1.eq_or_lt with rfl | h1
  · have : {r | cdf ν r ≤ 1} = univ := eq_univ_of_forall fun r => cdf_le_one ν r
    rw [this, measure_univ, ENNReal.ofReal_one]
  rcases h0.eq_or_lt with rfl | h0
  · rw [ENNReal.ofReal_zero]
    refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_) bot_le
    have hm : 0 < min (ε : ℝ) (1 / 2) := lt_min (by exact_mod_cast hε) (by norm_num)
    calc ν {r | cdf ν r ≤ 0} ≤ ν {r | cdf ν r ≤ min (ε : ℝ) (1 / 2)} :=
          measure_mono fun r (hr : _ ≤ _) => hr.trans hm.le
      _ = ENNReal.ofReal (min (ε : ℝ) (1 / 2)) :=
          key _ hm ((min_le_right _ _).trans_lt (by norm_num))
      _ ≤ 0 + ε := by
          rw [zero_add, ← ENNReal.ofReal_coe_nnreal]
          exact ENNReal.ofReal_le_ofReal (min_le_left _ _)
  · exact key t h0 h1

variable {𝒜 Xs : Type*} [MeasurableSpace 𝒜] [MeasurableSpace Xs] [StandardBorelSpace Xs]
  [Nonempty Xs]

/-- the transform `u(a, x) = κ_a {y | g y ≤ g x}`, `g` the measurable embedding in `ℝ` -/
noncomputable def pit (κ : Kernel 𝒜 Xs) [IsMarkovKernel κ] (q : 𝒜 × Xs) : I :=
  ⟨(κ q.1).real {y | embeddingReal Xs y ≤ embeddingReal Xs q.2}, measureReal_nonneg,
    measureReal_le_one⟩

omit [Nonempty Xs] in
lemma measurable_pit (κ : Kernel 𝒜 Xs) [IsMarkovKernel κ] : Measurable (pit κ) := by
  have hg : Measurable (embeddingReal Xs) := (measurableEmbedding_embeddingReal Xs).measurable
  have ht : MeasurableSet {z : (𝒜 × Xs) × Xs | embeddingReal Xs z.2 ≤ embeddingReal Xs z.1.2} :=
    measurableSet_le (hg.comp measurable_snd) (hg.comp (measurable_snd.comp measurable_fst))
  have h := (Kernel.measurable_kernel_prodMk_left (κ := κ.comap Prod.fst
    (measurable_fst : Measurable (Prod.fst : 𝒜 × Xs → 𝒜))) ht).ennreal_toReal
  exact h.subtype_mk

omit [Nonempty Xs] in
/-- the transform sends an atomless member of the kernel to the uniform law on `[0,1]` -/
lemma map_pit (κ : Kernel 𝒜 Xs) [IsMarkovKernel κ] {a : 𝒜} (ha : NullSingletonClass (κ a)) :
    (κ a).map (fun x => pit κ (a, x)) = volume := by
  have hge := measurableEmbedding_embeddingReal Xs
  have hm : Measurable fun x => pit κ (a, x) := (measurable_pit κ).comp measurable_prodMk_left
  set ν : Measure ℝ := (κ a).map (embeddingReal Xs) with hν
  have : IsProbabilityMeasure ν := by rw [hν]; infer_instance
  have hna : NullSingletonClass ν := ⟨fun r => by
    rw [hν, hge.map_apply]
    exact (subsingleton_singleton.preimage hge.injective).measure_zero _⟩
  refine Measure.ext_of_Iic _ _ fun t => ?_
  rw [Measure.map_apply hm measurableSet_Iic, unitInterval.volume_Iic,
    ← measure_cdf_le ν t.2.1 t.2.2, hν, hge.map_apply]
  congr 1
  ext x
  have e : cdf ((κ a).map (embeddingReal Xs)) (embeddingReal Xs x) = (pit κ (a, x) : ℝ) := by
    rw [cdf_eq_real, measureReal_def, hge.map_apply]
    rfl
  simp only [mem_preimage, mem_Iic, mem_ofPred_eq, e]
  exact Iff.rfl

/-- **One measurable map couples all atomless members of a kernel with all members.** -/
theorem exists_coupling (κ : Kernel 𝒜 Xs) [IsMarkovKernel κ] :
    ∃ Ψ : (𝒜 × Xs) × 𝒜 → Xs, Measurable Ψ ∧
      ∀ a a', NullSingletonClass (κ a) → (κ a).map (fun x => Ψ ((a, x), a')) = κ a' := by
  obtain ⟨f, hf, hfκ⟩ := exists_measurable_map_eq_unitInterval κ
  refine ⟨fun q => f q.2 (pit κ q.1), hf.comp (measurable_snd.prodMk
    ((measurable_pit κ).comp measurable_fst)), fun a a' ha => ?_⟩
  have hm : Measurable fun x => pit κ (a, x) := (measurable_pit κ).comp measurable_prodMk_left
  have hfa : Measurable (f a') := hf.comp measurable_prodMk_left
  rw [← hfκ a', ← map_pit κ ha, Measure.map_map hfa hm]
  rfl

end Sat6Coupling
end RationalBilliards
