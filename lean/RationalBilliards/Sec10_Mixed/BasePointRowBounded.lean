/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec10_Mixed.PairSetting

/-!
# The first row at the base point of the global label is bounded

Paper, tex 2937–2950, 4279–4288.  The tests (10.4) are read at the vector `x` of the global
label of a patch, the first row at the base point of the plaque of `D` through the corner of the
enlarged cube.  It differs from the corner by at most `p L`, `L` the side of the plaques of `D`
(`base_le`).
-/

open MeasureTheory Set Filter Matrix
open scoped ENNReal NNReal MatrixGroups Topology InnerProductSpace

namespace RationalBilliards
namespace Sat16Mix

open Dynamics Moduli Thm18 Thm18.StratumInputs LabelMeas Sat10Mix GeomCoords StageCodingV3
  Sat10Inc StratumCharts MixedCase Sat12Mix CaseQFree CoordData Sat11Mix GeomAtlas Sat8Rel
  Centered StratumDisc2 CD2 Cor59Alg Thm18.Cover Thm18.Cover.FlatBundle DiscreteAssembly
  Sat13Disc Sat14Mix Thm18.Sat9Len MixedForecast StageMixedV6 Sat9Mix StageGraphObjs
  StageTestsV4 StageDiscV7 StageIncV3 StageGoodBlocks StageChartsV2 GeomCharts

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ} [hS : IsAbelianStratum g κ A]
  {𝔐 : SurfaceModel g κ A} {μ : Measure (unitAreaLocus A)}
  {I : StratumInputs 𝔐 μ} {FI : FlatInputs I.G}
  {Fl : ∀ k, k ≤ I.G.V.N - 2 → FlatBundle FI 0 → bSub FI k} {l : ℕ} {hl : l + 2 ≤ I.G.V.N - 2}
  {dw dq dq' : ℕ} {lab : unitAreaLocus A → Measure (unitAreaLocus A)}
  {Dl : Lbl I → I.CoordData dw dq} {j : ℕ} {ω : unitAreaLocus A}

section Cube
variable {Wst : Measure (unitAreaLocus A) → I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)}
  {p : ℕ} {D : AtlasData I.G lab Wst p} {Dq : ∀ η, CDQ.CoordDataQ (Dl η) dq'} {top : Prop}
  {K : DiscreteConstants} {Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)}

/-- **the base point of the plaque through the corner of a cube is near the corner** (tex 2937–2950,
4281–4288) -/
theorem base_le (hd : K.d = I.G.V.dV) (hι : Sat11Mix.SecIso I.G)
    (h : ω ∈ SrcGood Dl Dq top Wst lab j) {hme : Measurable (eMix lab Dl Dq)} {L : ℝ} {hL : 0 < L} :
    ‖(WithLp.toLp 2 (coneMatK I.G (atl D Wf) hd (j, EnlIn.alC (D := D)
        ((enlMix D Dl Dq hme hL).rd (secAtJ I.G j ω)).1) *ᵥ Fin.cons 1 0) : En K.d)‖ ≤
      ‖toEn I.G hd ((enlMix D Dl Dq hme hL).X₀
        ((enlMix D Dl Dq hme hL).rd (secAtJ I.G j ω)).1)‖ + p * D.L := by
  set E := enlMix D Dl Dq hme hL with hE
  set q := secAtJ I.G j ω with hq
  have hc : I.G.comp q ∈ I.G.completeC := h.1.2
  have hcL : EnlIn.cmpL (D := D) (E.rd q).1 = I.G.comp q := cmpDec_cmpCode I.G D.hstd D.b₀ _
  have hcA : (atl D Wf).cmp (EnlIn.alC (D := D) (E.rd q).1) = I.G.comp q := E.cmp_alC Wf q
  set v := (E.rd q).1.2.1 with hv
  have hw : (atl D Wf).w₀ (EnlIn.alC (D := D) (E.rd q).1) = w0f (D.frq q) D.L v := by
    rw [← E.frL_rd q]; rfl
  have hx : coneMatK I.G (atl D Wf) hd (j, EnlIn.alC (D := D) (E.rd q).1) *ᵥ Fin.cons 1 0 =
      rowCast I.G hd (I.G.dev ((atl D Wf).plaqueEv (EnlIn.alC (D := D) (E.rd q).1, 0))).1 := by
    rw [dev_plaqueEv_fst I.G (P := atl D Wf) (a := EnlIn.alC (D := D) (E.rd q).1)
      (by rw [hcA]; exact hc) 0]
    have e2 : (cone1 (0 : Fin p → ℝ) : Ep p) = EuclideanSpace.single 0 1 := by
      ext i
      refine Fin.cases ?_ (fun i => ?_) i <;> simp [cone1]
    rw [e2]
    funext i
    simp [coneMatK, coneMat, Matrix.mulVec, dotProduct, rowCast, Fin.sum_univ_succ]
  have hb : (I.G.dev ((atl D Wf).plaqueEv (EnlIn.alC (D := D) (E.rd q).1, 0))).1 =
      E.X₀ (E.rd q).1 + I.G.secι (I.G.comp q) (-(D.L • ∑ k, zf (D.frq q) D.L v k • D.frq q k)) := by
    show (I.G.dev (I.G.Φ ((atl D Wf).cmp (EnlIn.alC (D := D) (E.rd q).1)) ((atl D Wf).w₀ _ +
      (atl D Wf).Lsec _ 0))).1 = _
    rw [hcA, (I.G.sec_spec hc).2.2.2, map_zero, add_zero, hw, EnlIn.X₀, hcL, w0f, sub_eq_add_neg,
      map_add, add_assoc]
  have horth := D.F.orth (lab (I.G.pr q)) (I.G.comp q)
  have hn : ∀ k, eucl (D.frq q k) = 1 := fun k => by
    have := horth k k
    rw [ite_eq_left rfl] at this
    rw [eucl]
    exact (congrArg Real.sqrt this).trans Real.sqrt_one
  have hiso : ∀ u, eucl (I.G.secι (I.G.comp q) u) = eucl u := fun u =>
    congrArg Real.sqrt (hι _ hc u)
  have hz := zf_mem (fr := D.frq q) (L := D.L) v
  have h1 : eucl (-(D.L • ∑ k, zf (D.frq q) D.L v k • D.frq q k)) ≤ p * D.L := by
    rw [← neg_smul, MixedCase.eucl_smul, abs_neg, abs_of_pos D.hL, mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ D.hL.le
    refine (RelPrefix58.eucl_sum_le' _ _).trans ((Finset.sum_le_sum (g := fun _ => (1 : ℝ)) fun k _
        => ?_).trans
      (le_of_eq (by simp)))
    rw [MixedCase.eucl_smul, hn, mul_one, abs_of_nonneg (Int.fract_nonneg _)]
    exact (Int.fract_lt_one _).le
  rw [hx, ← toEn_apply, hb, map_add]
  refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
  rw [Sat14Mix.norm_toEn, hiso]; exact h1

end Cube

end Sat16Mix
end RationalBilliards
