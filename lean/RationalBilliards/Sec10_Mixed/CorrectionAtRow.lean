/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec10_Mixed.ForecastNumbers

/-!
# The correction of Section 10.3 at one row, as an object

Paper, tex 4189–4271.  `Sat9Mix.RowCorrT.exists_disp` states the displacement (10.3) of a row
against the parameter of the row in a list.  Here the solution `v₀` of the correction equation
itself is returned, with its size and the approximation (10.3) by a vector of `Q`.

* `EqV`: `v₀` solves `v₀ = T⁻¹ P_Y T h₀ π_D (x + v₀)` (tex 4252–4253);
* `exists_corr`: at a row with the facts of Lemma 10.1, `v₀` exists with `Ω(v₀, y) = 0`,
  `‖v₀‖ ≤ b₀` and `‖d⁻¹ T v₀ - f‖ ≤ e₁`, `f = -z₀ Ω(H₀ x, q_j) + Δ₀ x ∈ Q` (tex 4256–4271).
-/

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric Topology
open scoped ENNReal NNReal MatrixGroups InnerProductSpace

namespace RationalBilliards
namespace Sat18Mix

open StageChartsV2 StageForecastV3 StageMixRelV9 ForecastWire DiscreteLoss
open MixedForecast MixedCase StratumMixed StageMixedV6 MixRel22 RelLists76 Sat9Mix Sat14Mix
open Sat8Mix Sat16Mix Sat17Mix

/-- **the correction equation of a row** (D; tex 4250–4253) -/
def EqV {n r : ℕ} (G : PairGeo n r) (Δ₀ : En n →L[ℝ] En n) (α d : ℝ) (xr : En n)
    (T : En n ≃L[ℝ] En n) (v₀ : En n) : Prop :=
  v₀ = T.symm (G.PY T (T (graphMap G.H₀ Δ₀ α d (projAlong G.Dp G.Npl (xr + v₀)))))

/-- **the correction of a row** (tex 4189–4271) -/
theorem exists_corr {Zs : Type} {n r p : ℕ} {RS : RowSpec Zs n r p}
    {IsJ0 : ℕ → Zs → (k : ℕ) → Matrix (Fin n) (Fin k) ℝ → ℝ → Prop} {N : GrowNum} {cJf : ℝ → ℝ}
    {Bq CE : ℝ} {j : ℕ} {ω : Zs} {G : PairGeo n r} {L₀ : En n →L[ℝ] En r} {Δ₀ : En n →L[ℝ] En n}
    {φ : En n →L[ℝ] ℝ} {x : En n} {g : En r} {x₀ : En n} {w : Fin (p + 1) → En n} {α d b₀ e₁ : ℝ}
    {t : Fin (p + 1) → ℝ} {Eh : Submodule ℝ (En n)} (hRS : RS.Sound j G)
    (F : GeoFacts G L₀ Δ₀ φ x g d α) (hd : 0 < d) (P : PairFacts G φ x x₀ w α) (htr : G.Tr)
    (hg : g ≠ 0) (hw0 : ∃ c : ℝ, w 0 = c • G.y) (S : RowSrc RS j ω G (cubeRow x₀ w t) α)
    (W : GrowRow RS IsJ0 N j ω d) (hF : FlagRow RS IsJ0 cJf Bq j ω G) (hEh : Eh ≤ G.Dp)
    (hE : RS.IsE j ω Eh) (hCE0 : 0 ≤ CE) (hCE : ∀ e ∈ Eh, ∀ k ∈ G.rad, ‖e‖ ≤ CE * ‖e + k‖)
    (hcJ : 0 < cJf CE)
    (HC : ∀ T q, RS.IsT j ω T → ‖q‖ ≤ Bq → Nonempty (RowCorr1 (cJf CE) N j
      (fun T v B => EqV G Δ₀ α d (cubeRow x₀ w t) T v ∧ B ≤ b₀) G Δ₀ α d (cubeRow x₀ w t) q e₁ T)) :
    ∃ (T : En n ≃L[ℝ] En n) (v₀ f : En n), RS.IsT j ω T ∧
      EqV G Δ₀ α d (cubeRow x₀ w t) T v₀ ∧ G.Ω v₀ G.y = 0 ∧ ‖v₀‖ ≤ b₀ ∧ f ∈ G.Qf ∧
        ‖d⁻¹ • T v₀ - f‖ ≤ e₁ := by
  obtain ⟨T, hT⟩ := S.tr
  obtain ⟨q, hq1, hq2, hq3⟩ := hF.nq
  obtain ⟨C⟩ := HC T q hT hq3
  have hrow : cubeRow x₀ w t ∈ G.Dp :=
    G.Dp.add_mem P.hx₀ (Submodule.sum_mem _ fun k _ => G.Dp.smul_mem _ (P.hw k))
  have hxy : G.Ω (cubeRow x₀ w t) G.y = 1 := hRS.pair _ _ _ S.rows
  have hy : G.y ∈ G.Dp := by
    obtain ⟨c, hc⟩ := hw0
    have hc0 : c ≠ 0 := fun h => P.hw₀ (by rw [hc, h, zero_smul])
    have h1 := G.Dp.smul_mem c⁻¹ (P.hw 0)
    rwa [hc, smul_smul, inv_mul_cancel₀ hc0, one_smul] at h1
  have hQK : ∀ q ∈ G.Qf, ∀ v, G.Ω q v = 0 := fun _ hq =>
    PairGeo.mem_rad.1 (P.hK ▸ Submodule.mem_sup_right hq)
  have hQD : ∀ q ∈ G.Qf, q ∈ G.Dp → q = 0 := by
    intro q hq hqD
    obtain ⟨z, hz, v, hv, rfl⟩ := Submodule.mem_sup.1 hq
    obtain ⟨s, rfl⟩ := Submodule.mem_span_singleton.1 hz
    have hBr := F.hBr P.hx htr
    have h1 : G.Br (s • G.z₀ + v) = 0 := hBr _ (Submodule.mem_sup_left hqD)
    rw [map_add, map_smul, hBr v (Submodule.mem_sup_right hv), add_zero] at h1
    have h2 : G.Br G.z₀ = -(α • g) := by
      have h3 := hBr _ (Submodule.mem_sup_left (T := G.Qp) P.hmv)
      rw [map_add, map_smul, ← F.hg] at h3
      exact eq_neg_of_add_eq_zero_right h3
    have ht : s = 0 := by
      rw [h2, smul_neg, neg_eq_zero, smul_smul, smul_eq_zero] at h1
      rcases h1 with h | h
      · exact (mul_eq_zero.1 h).resolve_right P.hα0
      · exact absurd h hg
    rw [ht, zero_smul, zero_add] at hqD ⊢
    exact Submodule.disjoint_def.1 (F.hcompl P.hx htr).disjoint v hqD (F.hQN hv)
  -- the data of Lemma 10.1
  let R0 : PytRow0 (IsJ0 j ω) N j (G.PY T) G Eh (cubeRow x₀ w t) q C.ε₁ :=
    { hqp := hq2
      cJ := cJf CE
      hcJ := hcJ
      hfl := hF.fl Eh hEh hE CE hCE0 hCE
      hε₁ := C.hε₁ }
  obtain ⟨Py⟩ := R0.toT (T := T) (IsW := RS.IsW j ω) (IsJ := RS.IsJ j ω) (IsM := RS.IsM j ω)
    (IsA := RS.IsA ω) (IsD := RS.IsD j ω) S.mix W.cut W.gr W.dep
  let R : RowCorrT (RS.IsT j ω) (RS.IsW j ω) (RS.IsJ j ω) (RS.IsB j ω) (RS.IsM j ω) (RS.IsA ω)
      (RS.IsD j ω) (fun T v B => EqV G Δ₀ α d (cubeRow x₀ w t) T v ∧ B ≤ b₀) G Δ₀ Eh α d
      (cubeRow x₀ w t) q e₁ :=
    { T := T
      hT := hT
      ε₁ := C.ε₁
      pyt := Py
      β := N.β j
      ε := C.ε
      hβ := N.hβ j
      hback := W.back
      hsmall := C.hsmall
      hε := C.hε
      he₁ := C.he₁
      hcont := C.hcont }
  by_contra hcon
  push Not at hcon
  obtain ⟨δ, -, h⟩ := R.exists_disp (δt := 0) (ζ₀ := -1) hd (hRS.form _) (hRS.fix _)
    (fun T hT k F c R' h => hRS.jac _ T k F c R' hT h)
    (fun T hT k C' R' h => hRS.wedge _ T _ k C' R' hT S.rows h)
    (fun T hT V Cf Cv hV h => hRS.depth _ T _ V Cf Cv hT hq1 hV h)
    (fun T hT V Cf Cv Cd R' hV h h' => hRS.depthU _ T _ V Cf Cv Cd R' hT hq1 hV h h')
    (hRS.eperp _ _ _ hE hq1) (fun T hT d' β' h => hRS.back _ T _ d' β' hT S.rows h)
    (fun T hT v₀ B₀ hC hv hB hfQ hf => absurd hf
      (not_le.2 (hcon T v₀ _ hT hC.1 hv (hB.trans hC.2) hfQ)))
    (hRS.perp _ _ _ S.rows hq1) hQK hQD F.hΩ P.hα0 hEh P.hmv (S.flag Eh hEh hE) P.hip hrow hy hxy
    F.hΔQ (F.hcompl P.hx htr) (F.hgr P.hx htr hd P.hα0)
  linarith [norm_nonneg (δ - 0)]

/-- the correction of a row, with all numbers chosen: for `b₀, e₁ > 0`, at all late visits (tex
4222–4262) -/
theorem exists_corr_late {cJf : ℝ → ℝ} {CE CP b₀ e₁ wB sz st rB yB nB Bq : ℝ} (N : GrowNum)
    (hcJ : 0 < cJf CE) (hCE0 : 0 ≤ CE)
    (hCP : 0 ≤ CP) (hb₀ : 0 < b₀) (he₁ : 0 < e₁) (hw : 0 ≤ wB) (hsz : 0 ≤ sz) (hst : 0 ≤ st)
    (hrB : 0 ≤ rB) (hyB : 0 ≤ yB) (hnB : 0 ≤ nB)
    (hrate : 0 < N.lam - N.μr - 3 * N.εr) (hβ : Tendsto N.β atTop (𝓝 0)) :
    ∃ J : ℕ, ∀ j, J ≤ j → ∀ {Zs : Type} {n r p : ℕ} {RS : RowSpec Zs n r p}
      {IsJ0 : ℕ → Zs → (k : ℕ) → Matrix (Fin n) (Fin k) ℝ → ℝ → Prop} {ω : Zs} {G : PairGeo n r}
      {L₀ : En n →L[ℝ] En r} {Δ₀ : En n →L[ℝ] En n}
      {φ : En n →L[ℝ] ℝ} {x : En n} {g : En r} {x₀ : En n} {w : Fin (p + 1) → En n} {α d : ℝ}
      {t : Fin (p + 1) → ℝ} {Eh : Submodule ℝ (En n)}, RS.Sound j G →
      GeoFacts G L₀ Δ₀ φ x g d α → 0 < d → PairFacts G φ x x₀ w α → G.Tr → g ≠ 0 →
      (∃ c : ℝ, w 0 = c • G.y) → RowSrc RS j ω G (cubeRow x₀ w t) α → GrowRow RS IsJ0 N j ω d →
      FlagRow RS IsJ0 cJf Bq j ω G → Eh ≤ G.Dp → RS.IsE j ω Eh →
      (∀ e ∈ Eh, ∀ k ∈ G.rad, ‖e‖ ≤ CE * ‖e + k‖) →
      ‖G.Ω‖ ≤ wB → ‖G.H₀‖ ≤ sz → ‖Δ₀‖ ≤ st → ‖cubeRow x₀ w t‖ ≤ rB → ‖G.y‖ ≤ yB →
      ‖projAlong G.Dp G.Npl‖ ≤ nB → (∀ T, RS.IsT j ω T → ‖G.PY T‖ ≤ CP) →
      ∃ (T : En n ≃L[ℝ] En n) (v₀ f : En n), RS.IsT j ω T ∧
        EqV G Δ₀ α d (cubeRow x₀ w t) T v₀ ∧ G.Ω v₀ G.y = 0 ∧ ‖v₀‖ ≤ b₀ ∧ f ∈ G.Qf ∧
          ‖d⁻¹ • T v₀ - f‖ ≤ e₁ := by
  obtain ⟨J, hJ⟩ := exists_rowCorr (Bq := |Bq|) N hcJ hCP hb₀ he₁ hw hsz hst hrB hyB hnB
    (abs_nonneg _) hrate hβ
  refine ⟨J, fun j hj Zs n r p RS IsJ0 ω G L₀ Δ₀ φ x g x₀ w α d t Eh hRS F hd P htr hg hw0 S W hF
      hEh
    hE hCE hΩ hH hΔ hrow hy hpr hPY => ?_⟩
  refine exists_corr hRS F hd P htr hg hw0 S W hF hEh hE hCE0 hCE hcJ fun T q hT hq => ?_
  exact hJ j hj (fun T v B => EqV G Δ₀ α d (cubeRow x₀ w t) T v ∧ B ≤ b₀)
    (fun _ _ _ _ h h' => ⟨h'.1, h.trans h'.2⟩) G Δ₀ α d _ q T hΩ P.hz₀.le hH hΔ hrow hy hpr
    (hq.trans (le_abs_self _)) ⟨hPY T hT, fun v₀ h => ⟨h, le_rfl⟩⟩

end Sat18Mix
end RationalBilliards
