/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec11_Relative.TestDegreeAndWedge

/-!
# Vectors in the adapted coordinates

`exists_aug`: every vector of `ℝ^d` is `(u; s)` in the coordinates adapted to `V = 𝓑 ⊕ ⟨x, y⟩`, and
`u` is not longer than the vector. Paper: tex 4769–4773.
-/

open MeasureTheory Set Filter Matrix ProbabilityTheory Metric
open scoped ENNReal NNReal MatrixGroups Topology InnerProductSpace

namespace RationalBilliards
namespace Sat6RelGraph

open StageRelV6 StageRelV7 StratumRel RelForecastTests MixedCase RelPins StageChartsV2
  RelCocyclePin CocyclePinS

/-- every vector of `ℝ^d` is `(u; s)` in the adapted coordinates, and `u` is not longer -/
lemma exists_aug {d k : ℕ} (e : Fin d ≃ Fin (k + 2)) (v : Fin d → ℝ) :
    ∃ u s, v = aug e u s ∧ eucl (aug e u 0) ≤ eucl v := by
  have h1 : v = aug e (fun a => v (e.symm (Fin.castAdd 2 a)))
      (fun b => v (e.symm (Fin.natAdd k b))) := by
    funext i
    obtain ⟨j, rfl⟩ := e.symm.surjective i
    simp only [aug, Equiv.apply_symm_apply]
    refine Fin.addCases (fun a => ?_) (fun a => ?_) j <;> simp
  refine ⟨_, _, h1, ?_⟩
  conv_rhs => rw [h1]
  rw [eucl, eucl, aug_dot, aug_dot]
  refine Real.sqrt_le_sqrt ?_
  have : (0 : ℝ) ≤ (fun b : Fin 2 => v (e.symm (Fin.natAdd k b))) ⬝ᵥ
      (fun b : Fin 2 => v (e.symm (Fin.natAdd k b))) :=
    Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  simpa using this

end Sat6RelGraph
end RationalBilliards
