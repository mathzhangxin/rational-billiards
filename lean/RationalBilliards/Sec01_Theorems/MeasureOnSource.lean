/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.OrbitClosure.NullSets
import RationalBilliards.Sec01_Theorems.SourceOfImmersion

/-!
# The measure `μ` on a space between `M̃/Γ` and the stratum

Paper v14, tex 225–228: the orbit closure "carries a unique ergodic `SL(2, ℝ)`-invariant affine
probability measure `μ` of full support", regarded as a measure on the source `M` of the immersion.
`Sat21.Source.meas` (`Sec01_Theorems/SourceOfImmersion.lean`) is this measure on any space `N`
between `M̃/Γ` and the stratum, defined with a measurable choice of points over the level cover.
Here:

* `Source.ae_lift_smul`: the choice commutes with `SL(2, ℝ)` almost everywhere, because almost every
  point has one branch;
* **`Source.ergodic_meas`**: `S.meas` is `SL(2, ℝ)`-invariant and ergodic;
* **`Source.support_meas`**: its support is the closure of the image of `M̃/Γ` in `N`, and the image
  itself if this is closed.
-/

open MeasureTheory Set Filter Topology Dynamics
open scoped ENNReal MatrixGroups

namespace RationalBilliards
namespace Sat21
namespace Source

open Moduli Thm18 CoverProper Sat19 Sec13

variable {g m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X] [MulAction SL(2, ℝ) X]
  [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ} [hS : IsAbelianStratum g κ A]
  {μ : Measure (unitAreaLocus A)} {𝔐 : SurfaceModel g κ A} {G : Cover (g := g) (κ := κ) μ}
  {N : Type*} [TopologicalSpace N] [MulAction SL(2, ℝ) N] (S : Source 𝔐 G N)

/-- (D) the choice of a point of `N` over a point of the level cover, `S.meas = μ.map S.lift` -/
noncomputable def lift (x : unitAreaLocus A) : N := S.π (Quotient.mk _ (G.sec x))

/-- for almost every `x` every point of the marked cover over `x` gives the point `S.lift x` -/
lemma ae_lift : ∀ᵐ x ∂μ, ∀ p : G.Mt, G.pr p = x → S.π (Quotient.mk _ p) = S.lift x := by
  filter_upwards [Sat20.single_branch G, Sat20.prQ_sec G] with x h1 h2 p hp
  exact congrArg S.π (h1 _ _ hp h2)

/-- **the choice commutes with the action almost everywhere** -/
lemma ae_lift_smul (hμ : IsAffineInvariantMeasure (abelianPeriodDim g m) A μ) (h : SL(2, ℝ)) :
    ∀ᵐ x ∂μ, S.lift (h • x) = h • S.lift x := by
  have h1 : MeasurePreserving (fun x => h • x) μ μ :=
    ⟨measurable_const_smul h, Thm18.hinvR_of_affine (g := g) (κ := κ) μ hμ h⟩
  filter_upwards [h1.quasiMeasurePreserving.ae S.ae_lift,
    Measure.support_mem_ae (μ := μ)] with x h3 hx
  rw [← h3 (h • G.sec x) (by rw [G.pr_smul, G.pr_sec x hx]), ← smul_mk, S.π_smul]
  rfl

variable [ContinuousConstSMul SL(2, ℝ) N] [MeasurableSpace N] [BorelSpace N]

/-- **the measure `μ` on `N` is `SL(2, ℝ)`-invariant and ergodic** (tex 225–227) -/
theorem ergodic_meas (hμ : IsAffineInvariantMeasure (abelianPeriodDim g m) A μ)
    (herg : ErgodicSMul SL(2, ℝ) (unitAreaLocus A) μ) : ErgodicSMul SL(2, ℝ) N S.meas := by
  have hL : Measurable S.lift := S.measurable_lift
  have hm : ∀ h : SL(2, ℝ), Measurable fun n : N => h • n := fun h =>
    (continuous_const_smul h).measurable
  have hinv : ∀ h : SL(2, ℝ), S.meas.map (fun n => h • n) = S.meas := fun h => by
    change (μ.map S.lift).map (fun n => h • n) = μ.map S.lift
    have h1 : μ.map (fun x => h • x) = μ := Thm18.hinvR_of_affine (g := g) (κ := κ) μ hμ h
    rw [Measure.map_map (hm h) hL]
    refine (Measure.map_congr ((S.ae_lift_smul hμ h).mono fun x hx => hx.symm)).trans ?_
    exact (Measure.map_map hL (measurable_const_smul h)).symm.trans
      (congrArg (fun m => Measure.map S.lift m) h1)
  have hsm : SMulInvariantMeasure SL(2, ℝ) N S.meas :=
    ⟨fun h s hs => by rw [← Measure.map_apply (hm h) hs, hinv]⟩
  refine { hsm with aeconst_of_forall_preimage_smul_ae_eq := fun {s} hs hinvs => ?_ }
  have h1 : EventuallyEmptyOrUniv (S.lift ⁻¹' s) (ae μ) := by
    refine herg.aeconst_of_forall_preimage_smul_ae_eq (hL hs) fun h => ?_
    filter_upwards [S.ae_lift_smul hμ h, ae_of_ae_map hL.aemeasurable (hinvs h)] with x a1 a2
    refine Iff.trans (Iff.of_eq ?_) a2
    show (S.lift (h • x) ∈ s) = (h • S.lift x ∈ s)
    rw [a1]
  rcases eventuallyEmptyOrUniv_iff.1 h1 with h2 | h2
  · exact eventuallyEmptyOrUniv_iff.2 (Or.inl ((ae_map_iff hL.aemeasurable hs).2 h2))
  · exact eventuallyEmptyOrUniv_iff.2 (Or.inr ((ae_map_iff hL.aemeasurable hs.compl).2 h2))

omit [ContinuousConstSMul SL(2, ℝ) N] in
/-- **the support of `μ` on `N` is the closure of the image of `M̃/Γ`** (tex 225–227) -/
theorem support_meas [SecondCountableTopology N]
    (hμ : IsAffineInvariantMeasure (abelianPeriodDim g m) A μ) :
    S.meas.support = closure (range S.π) := by
  have hL : Measurable S.lift := S.measurable_lift
  refine subset_antisymm (Measure.support_subset_of_isClosed isClosed_closure ?_)
    (closure_minimal ?_ Measure.isClosed_support)
  · exact (ae_map_iff hL.aemeasurable isClosed_closure.measurableSet).2
      (Eventually.of_forall fun x => subset_closure (mem_range_self _))
  · rintro _ ⟨n, rfl⟩
    induction n using Quotient.inductionOn with
    | h p =>
      rw [Measure.mem_support_iff_forall]
      intro V hV
      obtain ⟨W, hWV, hW, hxW⟩ := mem_nhds_iff.1 hV
      refine lt_of_lt_of_le ?_ (measure_mono hWV)
      have hπ : Continuous fun q : G.Mt => S.π (Quotient.mk _ q) :=
        S.continuous_π.comp (mk_openQuot G).continuous
      have h1 := Sat22M.pos_nhds (.ofCover G) hμ p ((hW.preimage hπ).mem_nhds hxW)
      have h4 : S.meas W = μ (S.lift ⁻¹' W) := Measure.map_apply hL hW.measurableSet
      rw [h4, pos_iff_ne_zero]
      refine fun h2 => h1 (measure_mono_null (t := S.lift ⁻¹' W ∪
        {x | ¬ ∀ p : G.Mt, G.pr p = x → S.π (Quotient.mk _ p) = S.lift x}) ?_
        (measure_union_null h2 S.ae_lift))
      rintro _ ⟨q, hq, rfl⟩
      by_cases h3 : ∀ p : G.Mt, G.pr p = G.pr q → S.π (Quotient.mk _ p) = S.lift (G.pr q)
      · left
        show S.lift (G.pr q) ∈ W
        rw [← h3 q rfl]; exact hq
      · exact Or.inr h3

omit [ContinuousConstSMul SL(2, ℝ) N] in
/-- if `M̃/Γ → N` has a closed image, the support of `μ` on `N` is this image -/
theorem support_meas_of_isClosed [SecondCountableTopology N]
    (hμ : IsAffineInvariantMeasure (abelianPeriodDim g m) A μ) (h : IsClosed (range S.π)) :
    S.meas.support = range S.π := by
  rw [S.support_meas hμ, h.closure_eq]

end Source
end Sat21
end RationalBilliards
