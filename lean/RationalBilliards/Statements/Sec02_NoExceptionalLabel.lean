/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Statements.Sec02_Lemma23
import RationalBilliards.Sec05_Flags.CanonicalPlanesOfStages

/-!
# There are no exceptional labels in the end

Sections 7 to 11 of the paper study the exceptional labels of a measure `ν` with the hypotheses of
Theorem 1.10 (Definition 2.4) in order to show that there are none.  This is the statement that
there are none: `Setting.Initial.ae_not_exceptional`.  It is not in the paper as a statement, and it
is used nowhere; it says how the statements about exceptional labels (Lemmas 7.3, 7.6, 7.17, the
second half of Lemma 7.5, Lemmas 8.8, 10.2, 11.6, Propositions 9.8, 10.3, 11.1, Section 12.1) are to
be read: their hypothesis is never satisfied on a set of positive measure, once Theorem 1.10 is
proved.  Their proofs do not use Theorem 1.10.

* `Setting.ae_label_μ`: almost every label of `μ` is `μ`, because `μ` is ergodic for the horocycle
  flow;
* `Setting.Initial.ae_not_exceptional`: with `ν = μ`.

No `sorry`, no axiom of its own.
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups

namespace RationalBilliards
namespace Sat21

open Dynamics Moduli Sat19 Sec13 Thm18 BackwardMoments

namespace Setting

variable {g m : ℕ} {κ : Fin m → ℕ} (S : Setting g κ)

/-- `μ` is invariant under the horocycle flow -/
private lemma μ_uInv (s : ℝ) : S.μ.map (fun x => SL2.uSL s • x) = S.μ :=
  Thm18.hinvR_of_affine (g := g) (κ := κ) S.μ S.hμ.affine _

/-- a measurable set that is almost invariant under the horocycle flow has `μ`-measure `0` or `1` -/
private lemma zero_or_one {E : Set (unitAreaLocus S.P.A)} (hE : MeasurableSet E)
    (hinv : ∀ s : ℝ, (fun x => SL2.uSL s • x) ⁻¹' E =ᵐ[S.μ] E) : S.μ E = 0 ∨ S.μ Eᶜ = 0 := by
  have := S.isProb
  by_cases h0 : S.μ E = 0
  · exact Or.inl h0
  refine Or.inr ?_
  have hmp : ∀ s : ℝ, MeasurePreserving (fun x : unitAreaLocus S.P.A => SL2.uSL s • x) S.μ S.μ :=
    fun s => ⟨(continuous_const_smul _).measurable, S.μ_uInv s⟩
  have hp : IsProbabilityMeasure ((S.μ E)⁻¹ • S.μ.restrict E) := ⟨by
    rw [smul_apply, Measure.restrict_apply_univ, smul_eq_mul,
      ENNReal.inv_mul_cancel h0 (measure_ne_top _ _)]⟩
  have h1 : (S.μ E)⁻¹ • S.μ.restrict E = S.μ := by
    refine eq_of_horocycle_invariant S.μ S.hμ.affine S.hμ.ergodic _
      (Measure.smul_absolutelyContinuous.trans Measure.restrict_le_self.absolutelyContinuous)
      fun s => ?_
    rw [Measure.map_smul]
    swap
    · exact (hmp s).measurable.aemeasurable
    congr 1
    have h2 := ((hmp s).restrict_preimage hE).map_eq
    rwa [Measure.restrict_congr_set (hinv s)] at h2
  rw [← h1, smul_apply, Measure.restrict_apply hE.compl, Set.compl_inter_self,
    measure_empty, smul_zero]

/-- **almost every label of the affine measure `μ` is `μ`**: the labelling of an ergodic measure is
constant.  (`μ` is ergodic for the horocycle flow by the Mautner phenomenon.) -/
theorem ae_label_μ {lab : unitAreaLocus S.P.A → Measure (unitAreaLocus S.P.A)}
    (hlab : IsLabelling S.μ lab) : ∀ᵐ x ∂S.μ, lab x = S.μ := by
  have := S.isProb
  have hne : (ae S.μ).NeBot := ae_neBot.2 (IsProbabilityMeasure.ne_zero _)
  have := Labels.polishSpace_unitAreaLocus (g := g) (κ := κ) (A := S.P.A)
  have hcm : Measurable fun x => CanonPlanes.codeL S.I (lab x) :=
    (CanonPlanes.measurable_codeL (I := S.I)).comp hlab.1
  -- the label is constant along the flow
  have hconst : ∀ s : ℝ, ∀ᵐ x ∂S.μ, lab (SL2.uSL s • x) = lab x := by
    intro s
    have hU := S.μ_uInv s
    have h1 := hlab.2
    rw [← hU] at h1
    filter_upwards [hlab.2, ae_of_ae_map (continuous_const_smul _).measurable.aemeasurable h1]
      with x h2 h3
    have := h2.1
    have := h3.1
    exact h3.2.2.unique (Theorem18Top.isPositiveGeneric_smul_uSL h2.2.2 s)
  -- so it is constant
  obtain ⟨a, ha⟩ : ∃ a : ℝ, (fun x => CanonPlanes.codeL S.I (lab x)) =ᵐ[S.μ] fun _ => a := by
    refine Filter.exists_eventuallyEq_const_of_forall_separating MeasurableSet fun U hU => ?_
    rcases S.zero_or_one (hcm hU) (fun s => by
      filter_upwards [hconst s] with x hx
      change CanonPlanes.codeL S.I (lab (SL2.uSL s • x)) ∈ U ↔
        CanonPlanes.codeL S.I (lab x) ∈ U
      rw [hx]) with h | h
    · refine Or.inr ?_
      filter_upwards [measure_eq_zero_iff_ae_notMem.1 h] with x hx using hx
    · refine Or.inl ?_
      filter_upwards [measure_eq_zero_iff_ae_notMem.1 h] with x hx using not_not.1 hx
  have hη : ∀ᵐ x ∂S.μ, lab x = CanonPlanes.decT S.I a := by
    filter_upwards [ha, hlab.2] with x hx h2
    have := h2.1
    rw [← hx, CanonPlanes.decT_codeL]
  have hb := eq_bind_of_isLabel S.μ S.μ_uInv lab hlab.2
  have hμ : S.μ = CanonPlanes.decT S.I a := by
    conv_lhs => rw [hb]
    ext E hE
    rw [Measure.bind_apply hE hlab.1.aemeasurable,
      lintegral_congr_ae (hη.mono fun x hx => by rw [hx]), lintegral_const, measure_univ, mul_one]
  exact hη.mono fun x hx => hx.trans hμ.symm

variable {S} {ν : Measure (unitAreaLocus S.P.A)}

/-- **There are no exceptional labels**: for a measure `ν` with the hypotheses of Theorem 1.10 and
every labelling of `ν`, almost no label is exceptional.  By Theorem 1.10, `ν = μ`. -/
theorem Initial.ae_not_exceptional (h : S.Initial ν)
    {lab : unitAreaLocus S.P.A → Measure (unitAreaLocus S.P.A)} (hlab : IsLabelling ν lab) :
    ∀ᵐ x ∂ν, ¬ IsExceptional id S.μ (lab x) := by
  obtain rfl := S.theorem_1_10 h
  filter_upwards [S.ae_label_μ hlab] with x hx
  rw [IsExceptional, hx, Measure.map_id, not_not]

end Setting
end Sat21
end RationalBilliards
