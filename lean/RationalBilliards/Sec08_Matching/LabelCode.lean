/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec07_Leaves.AtlasOfStage
import Mathlib.Probability.CDF

/-!
# A measurable code of the probability measures on a standard Borel space

`nonempty_labelCode`: "the space of Borel probability measures on a standard Borel space is
standard Borel" (Kechris 17.23, 17.24), used at tex 2885–2888, in the form of a measurable
injective code in `ℝ`; `labelCode_unitAreaLocus`: the case of the unit-area locus.
-/

open MeasureTheory Filter Topology Set ProbabilityTheory
open scoped MatrixGroups

namespace RationalBilliards
namespace LabelCodeProof

/-- The CDF vector at rationals of a measure on ℝ -/
noncomputable def ratCDF (μ : Measure ℝ) : ℚ → ℝ := fun q => (μ (Iic (q : ℝ))).toReal

theorem measurable_ratCDF : Measurable ratCDF := by
  refine measurable_pi_iff.2 fun q => ?_
  exact ENNReal.measurable_toReal.comp (Measure.measurable_coe measurableSet_Iic)

theorem isRatStieltjesPoint_ratCDF (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    IsRatStieltjesPoint (fun v : ℚ → ℝ => v) (ratCDF μ) := by
  have hc : ∀ q : ℚ, ratCDF μ q = cdf μ q := fun q => by
    rw [cdf_eq_real]; rfl
  have hfun : ratCDF μ = fun q : ℚ => cdf μ q := funext hc
  rw [hfun]
  refine ⟨fun a b hab => monotone_cdf μ (Rat.cast_le.2 hab), ?_, ?_, ?_⟩
  · exact (tendsto_cdf_atTop μ).comp (tendsto_ratCast_atTop_iff.2 tendsto_id)
  · exact (tendsto_cdf_atBot μ).comp (tendsto_ratCast_atBot_iff.2 tendsto_id)
  · intro t
    show ⨅ r : Ioi t, cdf μ ((r : ℚ) : ℝ) = cdf μ (t : ℝ)
    rw [← StieltjesFunction.iInf_rat_gt_eq (cdf μ) (t : ℝ)]
    let e : Ioi t ≃ { r' : ℚ // (t : ℝ) < r' } :=
      Equiv.subtypeEquivRight fun r => by simp [Rat.cast_lt]
    exact (e.iInf_comp (g := fun r : { r' : ℚ // (t : ℝ) < r' } => cdf μ (r : ℝ)))

/-- decoding of a vector into a probability measure on ℝ -/
noncomputable def ratDec (v : ℚ → ℝ) : Measure ℝ :=
  (stieltjesOfMeasurableRat (fun v : ℚ → ℝ => v) measurable_id v).measure

theorem measurable_ratDec : Measurable ratDec :=
  measurable_measure_stieltjesOfMeasurableRat _

theorem ratDec_ratCDF (μ : Measure ℝ) [IsProbabilityMeasure μ] : ratDec (ratCDF μ) = μ := by
  have hP := isRatStieltjesPoint_ratCDF μ
  have hS : stieltjesOfMeasurableRat (fun v : ℚ → ℝ => v) measurable_id (ratCDF μ) = cdf μ := by
    ext x
    rw [← StieltjesFunction.iInf_rat_gt_eq, ← StieltjesFunction.iInf_rat_gt_eq (cdf μ)]
    refine iInf_congr fun r => ?_
    rw [stieltjesOfMeasurableRat_eq, toRatCDF_of_isRatStieltjesPoint hP, ratCDF, cdf_eq_real]
    rfl
  unfold ratDec
  rw [hS, measure_cdf]

section General

variable {Y : Type} [MeasurableSpace Y] [StandardBorelSpace Y]

/-- the bounded real code `(arctan x)/π + 1/2 ∈ [0, 1]` of the CDF vectors -/
noncomputable def vecCode (v : ℚ → ℝ) : ℝ :=
  Real.arctan (embeddingReal (ℚ → ℝ) v) / Real.pi + 1 / 2

theorem measurableEmbedding_vecCode : MeasurableEmbedding vecCode := by
  have hm : Measurable vecCode :=
    (((Real.continuous_arctan.measurable.comp (measurable_embeddingReal (ℚ → ℝ))).div_const
      _).add_const _)
  refine hm.measurableEmbedding ?_
  intro v w h
  have h1 : Real.arctan (embeddingReal (ℚ → ℝ) v) = Real.arctan (embeddingReal (ℚ → ℝ) w) := by
    have := h
    simp only [vecCode, add_left_inj] at this
    exact (div_left_inj₀ Real.pi_ne_zero).1 this
  exact (measurableEmbedding_embeddingReal (ℚ → ℝ)).injective (Real.arctan_injective h1)

theorem vecCode_mem (v : ℚ → ℝ) : vecCode v ∈ Icc (0 : ℝ) 1 := by
  have h1 := Real.neg_pi_div_two_lt_arctan (embeddingReal (ℚ → ℝ) v)
  have h2 := Real.arctan_lt_pi_div_two (embeddingReal (ℚ → ℝ) v)
  have hpi := Real.pi_pos
  constructor
  · unfold vecCode
    have : -(1 / 2 : ℝ) ≤ Real.arctan (embeddingReal (ℚ → ℝ) v) / Real.pi := by
      rw [le_div_iff₀ hpi]; linarith
    linarith
  · unfold vecCode
    have : Real.arctan (embeddingReal (ℚ → ℝ) v) / Real.pi ≤ 1 / 2 := by
      rw [div_le_iff₀ hpi]; linarith
    linarith

/-- the decoding of `vecCode` (junk `0` off its range) -/
noncomputable def vecDec : ℝ → ℚ → ℝ := Function.extend vecCode id (fun _ => 0)

theorem measurable_vecDec : Measurable vecDec :=
  measurableEmbedding_vecCode.measurable_extend measurable_id measurable_const

theorem vecDec_vecCode (v : ℚ → ℝ) : vecDec (vecCode v) = v :=
  measurableEmbedding_vecCode.injective.extend_apply _ _ _

/-- **A measurable code of the probability measures on a standard Borel space** (Kechris
17.23–17.24, in the form `GeomAtlas.LabelCode`): exists for every standard Borel `Y`. -/
theorem nonempty_labelCode : Nonempty (GeomAtlas.LabelCode Y) := by
  rcases isEmpty_or_nonempty Y with hY | ⟨⟨y₀⟩⟩
  · refine ⟨⟨fun _ => 0, measurable_const, fun _ => ⟨le_rfl, zero_le_one⟩, fun _ => 0,
      measurable_const, fun η hη => ?_⟩⟩
    exact absurd hη.measure_univ (by simp [Measure.eq_zero_of_isEmpty η])
  · let e := embeddingReal Y
    have he : MeasurableEmbedding e := measurableEmbedding_embeddingReal Y
    let r : ℝ → Y := Function.extend e id (fun _ => y₀)
    have hr : Measurable r := he.measurable_extend measurable_id measurable_const
    have hre : r ∘ e = id := funext fun y => he.injective.extend_apply id (fun _ => y₀) y
    refine ⟨⟨fun η => vecCode (ratCDF (η.map e)), ?_, fun η => vecCode_mem _,
      fun x => (ratDec (vecDec x)).map r, ?_, fun η hη => ?_⟩⟩
    · exact measurableEmbedding_vecCode.measurable.comp
        (measurable_ratCDF.comp (Measure.measurable_map e he.measurable))
    · exact (Measure.measurable_map r hr).comp (measurable_ratDec.comp measurable_vecDec)
    · rw [vecDec_vecCode, ratDec_ratCDF, Measure.map_map hr he.measurable, hre, Measure.map_id]

/-- a chosen `LabelCode` of a standard Borel space -/
noncomputable def labelCode : GeomAtlas.LabelCode Y := Classical.choice nonempty_labelCode

end General

end LabelCodeProof

namespace GeomAtlas

open Dynamics Moduli

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A]

include hS in
/-- The unit-area locus is standard Borel (Polish, `Labels.polishSpace_unitAreaLocus`, with the
subspace Borel structure). -/
theorem standardBorelSpace_unitAreaLocus : StandardBorelSpace (unitAreaLocus A) := by
  have := Labels.polishSpace_unitAreaLocus (g := g) (κ := κ) (A := A)
  infer_instance

include hS in
/-- **The input `LabelCode` of the label atlas, proved**: a measurable code of the probability
measures on the unit-area locus with a measurable decoding. -/
noncomputable def labelCode_unitAreaLocus : LabelCode (unitAreaLocus A) :=
  @LabelCodeProof.labelCode _ _ (standardBorelSpace_unitAreaLocus (g := g) (κ := κ) (A := A))

end GeomAtlas

end RationalBilliards
