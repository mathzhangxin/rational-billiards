/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec10_Mixed.GraphTestObjects

/-!
# One large coefficient on the section cube (Lemma 10.2)

`MixedForecast.big_coeff_of_lt_on`: a linear map on the plane `D̃` that is not small has a large
coefficient in the basis of the section origin and the directions of the cube (tex 3470–3473,
4333–4354).
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace RationalBilliards
namespace MixedForecast
section Assembly
variable {V Wq Wd Λ : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup Wq] [InnerProductSpace ℝ Wq] [NormedAddCommGroup Wd]
  [InnerProductSpace ℝ Wd] [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]

/-- **One big coefficient on the section cube, with the basis of the plane only**: if `x₀, w` is a
basis **of the plane `Dpl`** with bounded inverse (`hbasis`, G: "The section origin and the
direction frame form a basis with bounded inverse", tex 3470–3471) and `B` is read on the plane
(`hpB`, D: every vector has a vector of `Dpl` of no larger norm with the same image, e.g. its
orthogonal projection when `B` vanishes on `Dplᗮ`), then `σ‖v‖ < ‖B v‖` for some `v` gives a
coefficient `‖B x₀‖` or `‖B wᵢ‖ ≥ σ / C_b`. The failure vector is first moved into the plane. -/
theorem big_coeff_of_lt_on {V' W' : Type*} [NormedAddCommGroup V'] [NormedSpace ℝ V']
    [NormedAddCommGroup W'] [NormedSpace ℝ W'] (B : V' →L[ℝ] W') (Dpl : Submodule ℝ V') {p : ℕ}
    (x₀ : V') (w : Fin p → V') {Cb σ : ℝ} (hCb : 0 < Cb) (hσ : 0 < σ)
    (hbasis : ∀ v ∈ Dpl, ∃ (a₀ : ℝ) (a : Fin p → ℝ),
      v = a₀ • x₀ + ∑ i, a i • w i ∧ |a₀| + ∑ i, |a i| ≤ Cb * ‖v‖)
    (hpB : ∀ v, ∃ u ∈ Dpl, ‖u‖ ≤ ‖v‖ ∧ B u = B v)
    {v : V'} (hv : σ * ‖v‖ < ‖B v‖) : σ / Cb ≤ ‖B x₀‖ ∨ ∃ i, σ / Cb ≤ ‖B (w i)‖ := by
  obtain ⟨u, huD, hun, hBu⟩ := hpB v
  have hu : σ * ‖u‖ < ‖B u‖ := by
    rw [hBu]; exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hun hσ.le) hv
  have hu0 : 0 < ‖u‖ := by
    by_contra h
    have h0 : u = 0 := norm_le_zero_iff.1 (not_lt.1 h)
    rw [h0, norm_zero, mul_zero, map_zero, norm_zero] at hu
    exact lt_irrefl _ hu
  obtain ⟨a₀, a, hua, hab⟩ := hbasis u huD
  have hBu0 : 0 < ‖B u‖ := lt_of_le_of_lt (by positivity) hu
  have h := exists_big_coeff B.toLinearMap x₀ w u a₀ a hua (mul_pos hCb hu0) hab hBu0 le_rfl
  have hle : σ / Cb ≤ ‖B u‖ / (Cb * ‖u‖) := by
    rw [div_le_div_iff₀ hCb (mul_pos hCb hu0)]
    nlinarith
  simp only [ContinuousLinearMap.coe_coe] at h
  rcases h with h | ⟨i, hi⟩
  · exact Or.inl (hle.trans h)
  · exact Or.inr ⟨i, hle.trans hi⟩

end Assembly
end MixedForecast
end RationalBilliards

open MeasureTheory ProbabilityTheory Set Filter Metric Matrix
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory ProbabilityTheory Set Filter Metric Matrix
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory ProbabilityTheory Set Filter Metric Matrix
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups CompactlySupported Topology

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups CompactlySupported Topology

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups CompactlySupported Topology

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups CompactlySupported Topology

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups CompactlySupported Topology

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups CompactlySupported Topology

namespace RationalBilliards
namespace StageMixedV8

/-! ## The pinned plane `D̃` and the vanishing of the built test objects on `D̃^⊥` -/

open StageMixedV7 StageGraphObjs LabelMeas
open StageChartsV2 MixedForecast MixedCase StratumMixed MixedAssembly StageMixedV6
open Dynamics Moduli StratumCharts StageCodingV3 StageIncV3 StageLossV4
open StratumSkel StratumDisc StratumDisc2 ExperimentCore DiscreteAssembly StratumExp Thm18

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)} {𝔐 : SurfaceModel g κ A}

section VanishLinAlg

variable {d k : ℕ}

/-- a vector orthogonal to the columns of a frame is killed by its transpose -/
lemma transpose_mulVec_eq_zero_of_orth (F : Matrix (Fin d) (Fin k) ℝ) (v : En d)
    (hv : v ∈ (Submodule.span ℝ (Set.range fun c : Fin k =>
      (WithLp.toLp 2 (fun i => F i c) : En d)))ᗮ) :
    F.transpose *ᵥ WithLp.ofLp v = 0 := by
  funext c
  have hk := (Submodule.mem_orthogonal _ _).1 hv
    (WithLp.toLp 2 (fun i => F i c) : En d) (Submodule.subset_span ⟨c, rfl⟩)
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial] at hk
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.zero_apply]
  rw [← hk]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

lemma graphMat_mulVec_eq_zero {F M : Matrix (Fin d) (Fin k) ℝ} {v : Fin d → ℝ}
    (hFv : F.transpose *ᵥ v = 0) : StageDiscV7.graphMat F M *ᵥ v = 0 := by
  rw [StageDiscV7.graphMat, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hFv,
    Matrix.mulVec_zero, Matrix.mulVec_zero]

lemma mCLM_smul_mul_graphMat_eq_zero {F M : Matrix (Fin d) (Fin k) ℝ} (c : ℝ)
    (B : Matrix (Fin d) (Fin d) ℝ) {v : En d} (hFv : F.transpose *ᵥ WithLp.ofLp v = 0) :
    mCLM (c • (B * StageDiscV7.graphMat F M)) v = 0 := by
  rw [mCLM_apply, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, graphMat_mulVec_eq_zero hFv]
  simp

lemma mCLM_smul_graphMat_eq_zero {F M : Matrix (Fin d) (Fin k) ℝ} (c : ℝ) {v : En d}
    (hFv : F.transpose *ᵥ WithLp.ofLp v = 0) :
    mCLM (c • StageDiscV7.graphMat F M) v = 0 := by
  rw [mCLM_apply, Matrix.smul_mulVec, graphMat_mulVec_eq_zero hFv]
  simp

lemma dotCLM_projM_eq_zero {F : Matrix (Fin d) (Fin k) ℝ} (y : Fin d → ℝ) {v : En d}
    (hFv : F.transpose *ᵥ WithLp.ofLp v = 0) :
    dotCLM ((projM F).transpose *ᵥ y) v = 0 := by
  rw [dotCLM_apply, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, projM,
    ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hFv]
  simp

end VanishLinAlg

end StageMixedV8
end RationalBilliards

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups CompactlySupported Topology

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups CompactlySupported Topology

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups CompactlySupported Topology

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Filter Topology Set TopologicalSpace
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups CompactlySupported BoundedContinuousFunction

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Filter Topology Set Matrix Module
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Filter Topology Set Matrix Module
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Set Filter Matrix
open scoped ENNReal Topology

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory Filter Topology Set TopologicalSpace
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups CompactlySupported BoundedContinuousFunction

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory Filter Topology Set Matrix
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Set Filter Matrix
open scoped ENNReal Topology

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory Filter Topology Set TopologicalSpace
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups CompactlySupported BoundedContinuousFunction

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory Filter Topology Set Matrix
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Set Filter Matrix
open scoped ENNReal Topology

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory Filter Topology Set TopologicalSpace
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups CompactlySupported BoundedContinuousFunction

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory Filter Topology Set Matrix
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Set Filter Matrix
open scoped ENNReal Topology

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory Filter Topology Set TopologicalSpace
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups CompactlySupported BoundedContinuousFunction

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory Filter Topology Set Matrix
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Filter Topology Set TopologicalSpace
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Set Filter Matrix
open scoped ENNReal Topology

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory Filter Topology Set TopologicalSpace
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups CompactlySupported BoundedContinuousFunction

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory Filter Topology Set Matrix
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Filter Topology Set TopologicalSpace
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology

open MeasureTheory Set Filter Matrix
open scoped ENNReal Topology

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory Filter Topology Set TopologicalSpace
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups CompactlySupported BoundedContinuousFunction

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory Filter Topology Set Matrix
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Filter Topology Set TopologicalSpace
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology

open MeasureTheory Set
open scoped ENNReal MatrixGroups

open MeasureTheory Set Filter Matrix
open scoped ENNReal Topology

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory Filter Topology Set TopologicalSpace
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups CompactlySupported BoundedContinuousFunction

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory Filter Topology Set Matrix
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Filter Topology Set TopologicalSpace
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology

open MeasureTheory Set
open scoped ENNReal MatrixGroups

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups CompactlySupported BoundedContinuousFunction

open MeasureTheory Set Filter Matrix
open scoped ENNReal Topology

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory Filter Topology Set TopologicalSpace
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups CompactlySupported BoundedContinuousFunction

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory Filter Topology Set Matrix
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Filter Topology Set TopologicalSpace
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology

open MeasureTheory Set
open scoped ENNReal MatrixGroups

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups CompactlySupported BoundedContinuousFunction

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Set Filter Matrix
open scoped ENNReal Topology

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory Filter Topology Set TopologicalSpace
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups CompactlySupported BoundedContinuousFunction

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory Filter Topology Set Matrix
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Filter Topology Set TopologicalSpace
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology

open MeasureTheory Set
open scoped ENNReal MatrixGroups

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups CompactlySupported BoundedContinuousFunction

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Set Filter Matrix
open scoped ENNReal Topology

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory Filter Topology Set TopologicalSpace
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups CompactlySupported BoundedContinuousFunction

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory Filter Topology Set Matrix
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Filter Topology Set TopologicalSpace
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology

open MeasureTheory Set
open scoped ENNReal MatrixGroups

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups CompactlySupported BoundedContinuousFunction

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory Set Filter Matrix
open scoped ENNReal Topology

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory Filter Topology Set TopologicalSpace
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups CompactlySupported BoundedContinuousFunction

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory Filter Topology Set Matrix
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Filter Topology Set TopologicalSpace
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology

open MeasureTheory Set
open scoped ENNReal MatrixGroups

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups CompactlySupported BoundedContinuousFunction

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory Set Filter Matrix
open scoped ENNReal Topology

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory Filter Topology Set TopologicalSpace
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups CompactlySupported BoundedContinuousFunction

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory Filter Topology Set Matrix
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Filter Topology Set TopologicalSpace
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology

open MeasureTheory Set
open scoped ENNReal MatrixGroups

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups CompactlySupported BoundedContinuousFunction

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory Filter Topology Set Matrix
open scoped ENNReal NNReal MatrixGroups
