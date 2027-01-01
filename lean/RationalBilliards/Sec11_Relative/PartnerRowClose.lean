/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec11_Relative.GraphDataRankOne

/-!
# The partner row is close to the source plane; the bounded projection to `Q` (Section 11)

Paper, tex 4783–4788, 4844, 4861–4862.

* `infDist_partner_row`: **"`dist(y', D) = O(cd)`"** (tex 4844).  The partner plane `D'` is the
  graph of `H` over `D` (`planeOf_graph`), `y' ∈ D'`, so `y' - H(P_D y') ∈ D`, and `‖H/d‖ ≤ C_G c`
  on `D` because the partner lies in the same cell of side `cd` (tex 4783–4785);
* `exists_slopeProj`: from the angle bound `‖q‖ ≤ C ‖q + v‖` (`v ∈ D`, `q ∈ Q`; "compact lift
  slopes", tex 4861) a projection to `Q` that kills `D`, of norm at most `C`.
-/

open MeasureTheory Set Filter Matrix ProbabilityTheory Metric
open scoped ENNReal NNReal MatrixGroups Topology InnerProductSpace

namespace RationalBilliards
namespace Sat9Rel

open Dynamics Moduli Thm18 StratumCharts StageChartsV2 StageCodingV3 StageIncV3 StageGraphObjs
  StageGoodBlocks StageDiscV7 DiscreteAssembly StageMixedV7 LabelMeas StageTestsV4 StageRelV6
  StageRelV7 Sat6RelRankOne

/-- **A bounded projection to `Q` along `D`** from the angle of the two planes -/
theorem exists_slopeProj {d : ℕ} {D Q : Submodule ℝ (En d)} {C : ℝ} (hC : 0 ≤ C)
    (hang : ∀ v ∈ D, ∀ q ∈ Q, ‖q‖ ≤ C * ‖q + v‖) :
    ∃ Pr : En d →L[ℝ] En d, (∀ v ∈ D, Pr v = 0) ∧ (∀ v ∈ Q, Pr v = v) ∧ (∀ v, Pr v ∈ Q) ∧
      ‖Pr‖ ≤ C := by
  have hdis : Disjoint (D ⊔ (D ⊔ Q)ᗮ) Q := by
    rw [Submodule.disjoint_def]
    intro v hv hvQ
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hv
    have hbW : b ∈ D ⊔ Q := by
      have h1 := Submodule.sub_mem _ (Submodule.mem_sup_right (S := D) hvQ)
        (Submodule.mem_sup_left (T := Q) ha)
      rwa [add_sub_cancel_left] at h1
    have hb0 : b = 0 := inner_self_eq_zero.1 ((Submodule.mem_orthogonal _ _).1 hb b hbW)
    rw [hb0, add_zero] at hvQ ⊢
    have h2 := hang (-a) (D.neg_mem ha) a hvQ
    rw [add_neg_cancel, norm_zero, mul_zero] at h2
    exact norm_le_zero_iff.1 h2
  have hcod : Codisjoint (D ⊔ (D ⊔ Q)ᗮ) Q := by
    rw [codisjoint_iff, sup_right_comm]
    exact Submodule.sup_orthogonal_of_hasOrthogonalProjection
  have hc : IsCompl (D ⊔ (D ⊔ Q)ᗮ) Q := ⟨hdis, hcod⟩
  refine ⟨projQ hc, fun v hv => projQ_of_mem_D hc (Submodule.mem_sup_left hv),
    fun v hv => projQ_of_mem_Q hc hv, projQ_mem hc, ?_⟩
  refine ContinuousLinearMap.opNorm_le_bound _ hC fun v => ?_
  obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.1 (sub_projQ_mem hc v)
  have hv : v = (projQ hc v + a) + b := by rw [add_assoc, hab]; abel
  have hW : projQ hc v + a ∈ D ⊔ Q := Submodule.add_mem _
    (Submodule.mem_sup_right (projQ_mem hc v)) (Submodule.mem_sup_left ha)
  have h0 : ⟪projQ hc v + a, b⟫_ℝ = 0 := (Submodule.mem_orthogonal _ _).1 hb _ hW
  have h1 : ‖projQ hc v + a‖ ≤ ‖v‖ := by
    have h2 : ‖v‖ ^ 2 = ‖projQ hc v + a‖ ^ 2 + ‖b‖ ^ 2 := by
      conv_lhs => rw [hv]
      rw [norm_add_sq_real, h0]; ring
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1
      (by rw [h2]; nlinarith [sq_nonneg ‖b‖])
  exact (hang a ha _ (projQ_mem hc v)).trans (mul_le_mul_of_nonneg_left h1 hC)

section Row

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)}

/-- **"`dist(y', D) = O(cd)`"** (tex 4844): at a pair of plaque labels on complete components, with
the partner plane transverse (a graph over the source plane), `y' ∈ D'`, and the graph map
`H/d` bounded by `B` on `D`, the partner row is within `B e^{-j} ‖y'‖` of the source plane -/
theorem infDist_partner_row (G : Cover (g := g) (κ := κ) μ)
    {Wf : G.Cmp → Submodule ℝ (Fin (G.V.dV - 1) → ℝ)} {p : ℕ} (P : PlaqueAtlas G Wf p)
    {K : DiscreteConstants} (hd : K.d = G.V.dV) {a a' : ℕ × P.𝒜} (ha : P.cmp a.2 ∈ G.completeC)
    (htr : IsUnit ((labFrame G P a).transpose * labFrame G P a').det)
    (hy' : WithLp.toLp 2 (rowCast G hd (labRow G P a')) ∈ colSp (coneMatK G P hd a')) (j : ℕ)
    {B : ℝ} (hB : 0 ≤ B)
    (hH : ∀ v ∈ colSp (coneMatK G P hd a), ‖mCLM (relHm G P hd j a a') v‖ ≤ B * ‖v‖) :
    infDist (WithLp.toLp 2 (rowCast G hd (labRow G P a')))
      (colSp (coneMatK G P hd a) : Set (En K.d)) ≤
        B * Real.exp (-(j : ℝ)) * ‖WithLp.toLp 2 (rowCast G hd (labRow G P a'))‖ := by
  have hy2 : rowCast G hd (labRow G P a') ∈ planeOf G P hd a' :=
    (mem_planeOf_iff G P hd a' _).2 (mem_colSp.1 hy')
  obtain ⟨cc, hcc⟩ := planeOf_graph G P hd ha htr _ hy2
  set F := coneMatK G P hd a
  set Gi := gIncK G P hd a a'
  set y' : En K.d := WithLp.toLp 2 (rowCast G hd (labRow G P a'))
  set u : En K.d := WithLp.toLp 2 (F *ᵥ cc)
  set v : En K.d := WithLp.toLp 2 (Gi *ᵥ cc)
  have huD : u ∈ colSp F := mem_colSp.2 ⟨cc, rfl⟩
  have hyuv : y' = u + v := congrArg (WithLp.toLp 2) hcc
  have hHu : mCLM (relHm G P hd j a a') u = Real.exp (j : ℝ) • v := by
    rw [mCLM_apply, relHm, Matrix.smul_mulVec]
    change WithLp.toLp 2 (Real.exp (j : ℝ) • (graphMat F Gi *ᵥ (F *ᵥ cc))) = _
    rw [graphMat_mulVec Gi (isUnit_gram_coneMatK G P hd ha) cc, WithLp.toLp_smul]
  have h1 := hH u huD
  rw [hHu, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] at h1
  have hv : ‖v‖ ≤ B * Real.exp (-(j : ℝ)) * ‖u‖ := by
    rw [Real.exp_neg]
    have h2 : ‖v‖ = (Real.exp (j : ℝ))⁻¹ * (Real.exp (j : ℝ) * ‖v‖) := by
      rw [← mul_assoc, inv_mul_cancel₀ (Real.exp_pos _).ne', one_mul]
    rw [h2]
    calc (Real.exp (j : ℝ))⁻¹ * (Real.exp (j : ℝ) * ‖v‖) ≤ (Real.exp (j : ℝ))⁻¹ * (B * ‖u‖) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = _ := by ring
  have h0 : ⟪u, v⟫_ℝ = 0 := by
    change inner ℝ (WithLp.toLp 2 (F *ᵥ cc)) (WithLp.toLp 2 (Gi *ᵥ cc)) = 0
    rw [inner_toLp_eq_dot, dotProduct_comm, dotProduct_mulVec, ← Matrix.mulVec_transpose,
      coneMatK_transpose_gIncK G P hd ha htr, zero_dotProduct]
  have hu : ‖u‖ ≤ ‖y'‖ := by
    have h2 : ‖y'‖ ^ 2 = ‖u‖ ^ 2 + ‖v‖ ^ 2 := by
      rw [hyuv, norm_add_sq_real, h0]; ring
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1
      (by rw [h2]; nlinarith [sq_nonneg ‖v‖])
  calc infDist y' (colSp F : Set (En K.d)) ≤ dist y' u := infDist_le_dist_of_mem huD
    _ = ‖v‖ := by rw [dist_eq_norm, hyuv, add_sub_cancel_left]
    _ ≤ B * Real.exp (-(j : ℝ)) * ‖u‖ := hv
    _ ≤ _ := mul_le_mul_of_nonneg_left hu (by positivity)

end Row

end Sat9Rel
end RationalBilliards
