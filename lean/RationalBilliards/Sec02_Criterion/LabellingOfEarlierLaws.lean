/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec07_Leaves.LargerCosetLeavesTransport

/-!
# A labelling of `ν` that also labels every earlier law

Definition 2.4 (tex 992–994): "The label of a point of the cover is the `U`-ergodic probability
measure `η` on the cover for which the point is generic in positive time."  The label is a function
of the point (`BackwardMoments.IsPositiveGeneric.unique`), and the label of the earlier point
`a_{-j} ω` is the image `(a_{-j})_* η` of the label `η` of `ω` (`Thm18.BoxFlow.isLabel_map_aSL`:
`a_t` normalizes `U`). In Lean a labelling is a measurable function `lab` with `IsLabel (lab z) z`
for `ν`-almost every `z` (`Thm18.IsLabelling ν lab`); this does not constrain `lab` at the earlier
points `a_{-j} ω`, because the earlier law `(a_{-j})_* ν` may be singular to `ν`.

* `exists_isLabelling_earlier`: for a `U`-invariant probability measure `ν` on a Polish space
  there is **one** measurable `lab` which is a labelling of `ν` and of every earlier law
  `(a_{-j})_* ν`, `j ∈ ℕ` (apply `Labels.exists_label` to the normalized sum
  `∑_j 2^{-j} (a_{-j})_* ν`, which is `U`-invariant and dominates every earlier law).

So the premise "`lab` labels every earlier law" is not an assumption of the theorem: it holds
for a labelling that exists, and a statement about `lab z` for `ν`-almost every `z` proved for
that labelling holds for every labelling of `ν` (`Thm18.BoxFlow.ae_eq_of_isLabelling`).
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal MatrixGroups

namespace RationalBilliards
namespace MixedLeaf

open Thm18 BackwardMoments

variable {Z : Type*} [TopologicalSpace Z] [MeasurableSpace Z] [BorelSpace Z] [PolishSpace Z]
  [MulAction SL(2, ℝ) Z] [ContinuousSMul SL(2, ℝ) Z]

/-- **One labelling for `ν` and all its earlier laws** (Definition 2.4, tex 992–994: the label
is a function of the point; the earlier laws `(a_{-j})_* ν` are `U`-invariant,
`BackwardMoments.map_uSL_bwd`). -/
theorem exists_isLabelling_earlier (ν : Measure Z) [IsProbabilityMeasure ν]
    (hU : ∀ s : ℝ, ν.map (fun y => SL2.uSL s • y) = ν) :
    ∃ lab : Z → Measure Z, IsLabelling ν lab ∧
      ∀ j : ℕ, IsLabelling (ν.map fun y => SL2.aSL (-(j : ℝ)) • y) lab := by
  have hm : ∀ g : SL(2, ℝ), Measurable fun y : Z => g • y :=
    fun g => (continuous_const_smul g).measurable
  set νj : ℕ → Measure Z := fun j => ν.map fun y => SL2.aSL (-(j : ℝ)) • y with hνj
  have hUj : ∀ j (σ : ℝ), (νj j).map (fun y => SL2.uSL σ • y) = νj j :=
    fun j σ => BackwardMoments.map_uSL_bwd ν hU j σ
  have hpj : ∀ j, IsProbabilityMeasure (νj j) := fun j =>
    (Measure.isProbabilityMeasure_map_iff (hm _).aemeasurable).2 inferInstance
  set ρ' : Measure Z := Measure.sum fun j : ℕ => ((2 : ℝ≥0∞)⁻¹ ^ j) • νj j with hρ'
  have hρ'u : ρ' univ = 2 := by
    rw [hρ', Measure.sum_apply _ MeasurableSet.univ]
    simp only [FunLike.coe_smul, Pi.smul_apply, measure_univ, smul_eq_mul, mul_one]
    rw [ENNReal.tsum_geometric, ENNReal.one_sub_inv_two, inv_inv]
  have hfin : IsFiniteMeasure ρ' := ⟨by rw [hρ'u]; exact ENNReal.ofNat_lt_top⟩
  have hne : NeZero ρ' := ⟨fun h => by rw [h] at hρ'u; simp at hρ'u⟩
  set ρ : Measure Z := (ρ' univ)⁻¹ • ρ' with hρ
  have hρU : ∀ s : ℝ, ρ.map (fun y => SL2.uSL s • y) = ρ := by
    intro s
    have h1 : ρ'.map (fun y => SL2.uSL s • y) = ρ' := by
      refine Measure.ext fun E hE => ?_
      rw [Measure.map_apply (hm _) hE, hρ', Measure.sum_apply _ hE,
        Measure.sum_apply _ (hm _ hE)]
      refine tsum_congr fun j => ?_
      rw [FunLike.coe_smul, Pi.smul_apply, Pi.smul_apply, ← Measure.map_apply (hm _) hE, hUj]
    rw [hρ, Measure.map_smul, h1]
    exact (hm _).aemeasurable
  obtain ⟨lab, hlm, hl, -⟩ := Labels.exists_label ρ hρU
  have hac : ∀ j, νj j ≪ ρ := by
    intro j
    refine Measure.AbsolutelyContinuous.mk fun E _ h0 => ?_
    rw [hρ, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, mul_eq_zero] at h0
    rcases h0 with h0 | h0
    · rw [hρ'u] at h0
      simp at h0
    · have h1 := (Measure.sum_apply_eq_zero.1 h0) j
      rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, mul_eq_zero] at h1
      rcases h1 with h | h
      · exact absurd h (by simp)
      · exact h
  have hall : ∀ j, IsLabelling (νj j) lab := fun j => ⟨hlm, (hac j).ae_le hl⟩
  refine ⟨lab, ?_, hall⟩
  have h0 : νj 0 = ν := by
    simp only [hνj, Nat.cast_zero, neg_zero, SL2.aSL_zero, one_smul]
    exact Measure.map_id'
  rw [← h0]
  exact hall 0

omit [PolishSpace Z] in
/-- **The labels of the two ends of every retained pair**: if `lab` labels `ν` and every earlier
law, then for `ν`-almost every `ω` and every `j`, `(lab (a_{-j} ω)).map a_j = lab ω`
("At earlier integer times the same identity follows by the linear push-forward on each coset",
tex 2609–2610; Definition 2.4, tex 992–994). -/
theorem ae_hlab_all [TopologicalSpace.PseudoMetrizableSpace Z] {ν : Measure Z}
    {lab : Z → Measure Z} (h₀ : IsLabelling ν lab)
    (hE : ∀ j : ℕ, IsLabelling (ν.map fun y => SL2.aSL (-(j : ℝ)) • y) lab) :
    ∀ᵐ ω ∂ν, ∀ j : ℕ,
      (lab (SL2.aSL (-(j : ℝ)) • ω)).map (fun x => SL2.aSL (j : ℝ) • x) = lab ω :=
  ae_all_iff.2 fun j => ae_hlab_of_isLabelling h₀ j (hE j)

end MixedLeaf
end RationalBilliards
