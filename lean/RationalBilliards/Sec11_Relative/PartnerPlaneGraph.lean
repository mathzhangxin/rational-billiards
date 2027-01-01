/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec10_Mixed.GraphTestObjects

/-!
# The graph of the partner's plane over the source plane

Paper, tex 2864–2872, 4783–4788: "resample from the outer plaque measure in the same cell of `D`
of side `cd` … Write `D'` as the graph of `H : D → V/D`".  Two planes of one dimension whose
projectors
have entries in one cell of side `s` are at gap at most `d² s`; then

* `trans_of_close`: the partner's plane is transverse to `D^⊥` (it is a graph over `D`);
* `graph_le_of_close`: the graph difference is bounded, `‖H v‖ ≤ 2 δ ‖v‖`.
-/

open Matrix
open scoped MatrixGroups

namespace RationalBilliards
namespace Sat13Rel

open Dynamics Moduli Thm18 StratumCharts StageChartsV2 StageCodingV3 StageIncV3 StageGraphObjs
  StageGoodBlocks StageDiscV7 DiscreteAssembly StageMixedV7 LabelMeas StageTestsV4
open MixedCase StratumRel RelForecastTests

/-- a vector orthogonal to a subspace is not longer than the distance to it of any vector with this
orthogonal part -/
lemma eucl_le_distTo {d : ℕ} {D : Submodule ℝ (Fin d → ℝ)} {b n : Fin d → ℝ} (hb : b ∈ D)
    (hn : ∀ e ∈ D, n ⬝ᵥ e = 0) : eucl n ≤ distTo D (b + n) := by
  refine le_ciInf fun e => Real.sqrt_le_sqrt ?_
  have h1 : n ⬝ᵥ (b - (e : Fin d → ℝ)) = 0 := hn _ (D.sub_mem hb e.2)
  have h2 : b + n - (e : Fin d → ℝ) = (b - e) + n := by abel
  rw [h2, add_dotProduct, dotProduct_add, dotProduct_add, h1,
    dotProduct_comm (b - (e : Fin d → ℝ)) n, h1]
  have h3 : 0 ≤ (b - (e : Fin d → ℝ)) ⬝ᵥ (b - (e : Fin d →
      ℝ)) := Finset.sum_nonneg fun i _ => mul_self_nonneg _
  linarith

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : MeasureTheory.Measure (unitAreaLocus A)}
  {G : Cover (g := g) (κ := κ) μ} {Wf : G.Cmp → Submodule ℝ (Fin (G.V.dV - 1) → ℝ)} {p : ℕ}
  {P : PlaqueAtlas G Wf p} {K : DiscreteConstants} {hd : K.d = G.V.dV}

/-- a vector with zero pairing with the frame is orthogonal to the plane -/
lemma perp_planeOf {a : ℕ × P.𝒜} {n : Fin K.d → ℝ}
    (h : (coneMatK G P hd a).transpose *ᵥ n = 0) : ∀ e ∈ planeOf G P hd a, n ⬝ᵥ e = 0 := by
  intro e he
  obtain ⟨c, rfl⟩ := (mem_planeOf_iff G P hd a e).1 he
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, h, zero_dotProduct]

/-- **a close plane is a graph** (tex 4785: "Write `D'` as the graph of `H`") -/
theorem trans_of_close {a a' : ℕ × P.𝒜} (ha : P.cmp a.2 ∈ G.completeC)
    (ha' : P.cmp a'.2 ∈ G.completeC) {δ : ℝ} (hδ : δ < 1)
    (h : ∀ v ∈ planeOf G P hd a', distTo (planeOf G P hd a) v ≤ δ * eucl v) :
    IsUnit ((labFrame G P a).transpose * labFrame G P a').det := by
  rw [← Matrix.isUnit_iff_isUnit_det, ← Matrix.mulVec_injective_iff_isUnit]
  refine (injective_iff_map_eq_zero
    (Matrix.mulVecLin ((labFrame G P a).transpose * labFrame G P a'))).2 fun c hc => ?_
  have h1 : (labFrame G P a).transpose *ᵥ (labFrame G P a' *ᵥ c) = 0 := by
    rw [Matrix.mulVec_mulVec]; exact hc
  set w : Fin K.d → ℝ := coneMatK G P hd a' *ᵥ c with hw
  have hw' : w = rowCast G hd (labFrame G P a' *ᵥ c) := coneMatK_eq_labFrame G P hd ha' c
  have h2 : (coneMatK G P hd a).transpose *ᵥ w = 0 := by
    rw [hw']
    ext i
    have hi := congrFun h1 i
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.zero_apply] at hi ⊢
    rw [← hi]
    simp only [coneMatK, Matrix.submatrix_apply, id, coneMat_eq_labFrame7 G P ha, rowCast_eq_comp,
      Function.comp_apply]
    exact Equiv.sum_comp (finCongr hd) fun r => labFrame G P a r i *
      ∑ k, labFrame G P a' r k * c k
  have h3 := h w ((mem_planeOf_iff G P hd a' w).2 ⟨c, hw⟩)
  have h4 := eucl_le_distTo (planeOf G P hd a).zero_mem (perp_planeOf h2)
  rw [zero_add] at h4
  have h5 : eucl w = 0 := by
    have h6 : 0 ≤ eucl w := Real.sqrt_nonneg _
    nlinarith
  have h7 : w = 0 := by
    have h8 := (Real.sqrt_eq_zero (Finset.sum_nonneg fun i _ => mul_self_nonneg (w i))).1 h5
    exact dotProduct_self_eq_zero.1 h8
  refine labFrame_injective G P ha' c ?_
  funext i
  have h9 := congrFun (hw'.symm.trans h7) ((finCongr hd).symm i)
  simpa [rowCast_eq_comp] using h9

/-- **the graph difference is small** (tex 4783–4787: the cell has side `cd`) -/
theorem graph_le_of_close {a a' : ℕ × P.𝒜} (ha : P.cmp a.2 ∈ G.completeC)
    (ha' : P.cmp a'.2 ∈ G.completeC) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 / 2)
    (h : ∀ v ∈ planeOf G P hd a', distTo (planeOf G P hd a) v ≤ δ * eucl v) (j : ℕ) :
    ∀ v ∈ colSp (coneMatK G P hd a),
      ‖Real.exp (-(j : ℝ)) • mCLM (relHm G P hd j a a') v‖ ≤ 2 * δ * ‖v‖ := by
  intro v hv
  have htr := trans_of_close ha ha' (by linarith) h
  obtain ⟨c, hc⟩ := mem_colSp.1 hv
  set F := coneMatK G P hd a
  set n := gIncK G P hd a a' *ᵥ c with hn
  have e1 : Real.exp (-(j : ℝ)) • mCLM (relHm G P hd j a a') v = WithLp.toLp 2 n := by
    rw [mCLM_apply, hc, relHm, Matrix.smul_mulVec,
      graphMat_mulVec _ (isUnit_gram_coneMatK G P hd ha), WithLp.toLp_smul, smul_smul,
      ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_smul]
  have h1 := perp_planeOf (coneMatK_transpose_gIncK G P hd ha htr c)
  have hb : F *ᵥ c ∈ planeOf G P hd a := (mem_planeOf_iff G P hd a _).2 ⟨c, rfl⟩
  have hz : F *ᵥ c + n ∈ planeOf G P hd a' := by
    obtain ⟨c', hc'⟩ : ∃ c', labFrame G P a *ᵥ c + gInc G P a a' *ᵥ c = labFrame G P a' *ᵥ c' := by
      refine ⟨((labFrame G P a).transpose * labFrame G P a')⁻¹ *ᵥ
        (((labFrame G P a).transpose * labFrame G P a) *ᵥ c), ?_⟩
      rw [gInc, Matrix.sub_mulVec, add_sub_cancel, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
        Matrix.mul_assoc]
    refine (mem_planeOf_iff G P hd a' _).2 ⟨c', ?_⟩
    rw [coneMatK_eq_labFrame G P hd ha', ← hc', hn, gIncK_mulVec, coneMatK_eq_labFrame G P hd ha]
    rfl
  have h2 := (eucl_le_distTo hb h1).trans (h _ hz)
  have e2 : ∀ u : Fin K.d → ℝ, ‖(WithLp.toLp 2 u : EuclideanSpace ℝ (Fin K.d))‖ = eucl u :=
    fun u => by
      rw [EuclideanSpace.norm_eq, eucl, dotProduct]
      congr 1
      exact Finset.sum_congr rfl fun i _ => by rw [Real.norm_eq_abs, sq_abs, sq]
  have hvn : ‖v‖ = eucl (F *ᵥ c) := by
    rw [← hc]; exact e2 (WithLp.ofLp v)
  have h3 : eucl (F *ᵥ c + n) ≤ eucl (F *ᵥ c) + eucl n := by
    rw [← e2, ← e2, ← e2]
    exact norm_add_le (WithLp.toLp 2 (F *ᵥ c) : EuclideanSpace ℝ (Fin K.d)) (WithLp.toLp 2 n)
  rw [e1, e2, hvn]
  have h4 : 0 ≤ eucl n := Real.sqrt_nonneg _
  nlinarith

end Sat13Rel
end RationalBilliards
