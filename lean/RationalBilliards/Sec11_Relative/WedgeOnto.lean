/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec11_Relative.StageObjects

/-!
# The wedge with a frame is onto its complement

`wedgeE_surj`, by a dimension count: every vector orthogonal to the columns of a frame `M` of
volume one is the wedge of a vector `u` of the same length with the frame. Used for the graph test
of Lemma 11.6. Paper: tex 4745–4896.
-/

open MeasureTheory Set Filter Matrix ProbabilityTheory Metric
open scoped ENNReal NNReal MatrixGroups

namespace RationalBilliards
namespace Sat6RelStage

namespace GraphToy
open StageRelV6 StratumRel RelForecastTests MixedCase StageChartsV2

/-- **the wedge model is onto the complement of the frame** (dimension count): every vector
orthogonal to the columns of `M` is `wedgeE u`, with `‖u‖` its length -/
theorem wedgeE_surj {d i : ℕ} (M : Matrix (Fin d) (Fin i) ℝ) (hM : gramDet M = 1)
    (T : ℝ → Matrix (Fin d) (Fin d) ℝ) {x : Fin d → ℝ} (hx : M.transpose *ᵥ x = 0) :
    ∃ u : En (d - i), wedgeE M hM T u = x ∧ ‖u‖ = eucl x := by
  have hM0 : 0 < gramDet M := by rw [hM]; exact one_pos
  have hnorm : ∀ u, ‖u‖ = eucl (wedgeE M hM T u) := fun u => by
    rw [← wedgeE_norm M hM T u, gramDet_snocCol_of_orth M _ (wedgeE_perp M hM T u), hM, one_mul,
      ← MixedCase.eucl_sq, Real.sqrt_sq (eucl_nonneg _)]
  let E' : En (d - i) →ₗ[ℝ] colPerp M :=
    LinearMap.codRestrict _ ((WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).symm.toLinearMap ∘ₗ
      wedgeE M hM T) fun u => wedgeE_perp M hM T u
  have hinj : Function.Injective E' := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro u hu
    have h1 : wedgeE M hM T u = 0 := by
      have h2 := congrArg (fun v : colPerp M => WithLp.ofLp (v : En d)) hu
      exact h2
    have h3 := hnorm u
    rw [h1] at h3
    have h4 : eucl (0 : Fin d → ℝ) = 0 := by simp [eucl]
    exact norm_eq_zero.1 (h3.trans h4)
  have hsurj : Function.Surjective E' :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (by rw [finrank_colPerp M hM0, finrank_euclideanSpace_fin])).1 hinj
  obtain ⟨u, hu⟩ := hsurj ⟨WithLp.toLp 2 x, hx⟩
  have h1 : wedgeE M hM T u = x := by
    have h2 := congrArg (fun v : colPerp M => WithLp.ofLp (v : En d)) hu
    exact h2
  exact ⟨u, h1, by rw [hnorm, h1]⟩

end GraphToy

end Sat6RelStage
end RationalBilliards
