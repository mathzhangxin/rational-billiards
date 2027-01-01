/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Axioms.ExternalCited
import RationalBilliards.Sec07_Leaves.L717_ProjectAndReturn

/-!
# The logarithm of the inverse systole

`SurfaceModel.ofReal_exp_logSysInv_le_rpow`: `e^{p ℓ} ≤ sys^{-p}` for `ℓ = log sys⁻¹` and `p > 0`,
with equality where `sys > 0`.
-/

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups CompactlySupported Topology BoundedContinuousFunction

open MeasureTheory Set Filter Matrix
open scoped ENNReal NNReal MatrixGroups Topology BoundedContinuousFunction

open MeasureTheory Filter Topology Set Matrix Module
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Filter Topology Set Matrix
open scoped ENNReal NNReal MatrixGroups

/-! ## The logarithm of the inverse systole -/

open MeasureTheory Filter Topology Set Matrix
open scoped ENNReal NNReal MatrixGroups

namespace RationalBilliards

section LogSys

open Dynamics Moduli

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (Dynamics.PeriodSpace (Dynamics.abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A]

/-- `e^{p ℓ} ≤ sys^{-p}` for `ℓ = log sys⁻¹` and `p > 0` (equality where `sys > 0`). -/
lemma SurfaceModel.ofReal_exp_logSysInv_le_rpow (𝔐 : SurfaceModel g κ A) {p : ℝ}
    (hp : 0 < p) (y : unitAreaLocus A) :
    ENNReal.ofReal (Real.exp (p * 𝔐.logSysInv y)) ≤ 𝔐.sysInv p y := by
  simp only [SurfaceModel.logSysInv, SurfaceModel.sysInv]
  rcases lt_or_ge 0 (𝔐.sys (y : X)) with hs | hs
  · have e : Real.exp (p * -Real.log (𝔐.sys (y : X))) = (𝔐.sys (y : X))⁻¹ ^ p := by
      rw [Real.rpow_def_of_pos (inv_pos.2 hs), Real.log_inv]
      ring_nf
    rw [e, ← ENNReal.ofReal_rpow_of_nonneg (inv_nonneg.2 hs.le) hp.le,
      ENNReal.ofReal_inv_of_pos hs]
  · rw [ENNReal.ofReal_of_nonpos hs, ENNReal.inv_zero, ENNReal.top_rpow_of_pos hp]
    exact le_top

end LogSys

end RationalBilliards

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups
