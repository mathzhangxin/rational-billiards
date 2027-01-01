/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec10_Mixed.PatchesWithConstants

/-!
# The bound of the projection `P_Y` of the mixed case

Paper, tex 4189–4197: "Choose its image as `Q` plus the flat orthogonal complement of
`Q + (T D̃ ∩ Y₂^⊥)` inside `Y₂^⊥`.  It is bounded on the terminal truncations, by compactness and
the bound away from zero on the absolute quotient of `v̂_Y`."

* `norm_PY_le`: the bound of `PairGeo.PY` from the angle of `Q` and `T D̃ ∩ Y₂^⊥`;
* `norm_PY_le_of_angAt`: the angle is `Sat16Com.AngAt`, which `Sat16Com.angAt_of_term` proves from
  the terminal truncations.
-/

open Set Matrix
open scoped MatrixGroups RealInnerProductSpace

namespace RationalBilliards
namespace Sat17Com

open MixedCase Dynamics Moduli Thm18 Sat14Com Sat10Len Sat16Com Sat10Mix Thm18.Cover
open Sat13Rel Sat15Com Sat9Mix StageMixRelV9 MixedForecast StratumMixed StageMixedV6 StageGraphObjs
open StageMixedV7 StageMixedV8 StageDiscV7

/-- **`P_Y` is bounded** (tex 4196–4197).  `x ∈ T D̃` pairs to one with `T y`; `c`: the angle of
`Q` and `T D̃ ∩ (T y)^⊥` -/
theorem norm_PY_le {n r : ℕ} (G : PairGeo n r) (T : En n ≃L[ℝ] En n) {x : En n}
    (hx : x ∈ G.Dp.map (T : En n →ₗ[ℝ] En n)) (hx1 : G.Ω x (T G.y) = 1)
    (hQ : ∀ q ∈ G.Qf, G.Ω q (T G.y) = 0) {C c : ℝ} (hc : 0 ≤ c)
    (hC : ∀ v, |G.Ω v (T G.y)| * ‖x‖ ≤ C * ‖v‖)
    (hang : ∀ u ∈ G.Dp.map (T : En n →ₗ[ℝ] En n), G.Ω u (T G.y) = 0 → ∀ q ∈ G.Qf,
      ‖q‖ ≤ c * ‖u + q‖) (v : En n) :
    ‖G.PY T v‖ ≤ (1 + c) * (1 + C) * ‖v‖ := by
  set M := G.Dp.map (T : En n →ₗ[ℝ] En n) with hM
  set w := T G.y with hw
  have hQM : ∀ q ∈ G.Qf, q ∈ M → q = 0 := fun q hq hqM => by
    have h1 := hang (-q) (M.neg_mem hqM) (by rw [map_neg, _root_.neg_apply, hQ q hq, neg_zero]) q hq
    rw [neg_add_cancel, norm_zero, mul_zero] at h1
    exact norm_le_zero_iff.1 h1
  have hcp := isCompl_imPY (Ω := G.Ω) (Q := G.Qf) (M := M) (w := w) hQ ⟨x, hx, hx1⟩ hQM
  set N := G.Qf ⊔ M ⊓ perpF G.Ω w with hN
  set v' := v - G.Ω v w • x with hv'
  have h1 : G.Ω v' w = 0 := by rw [hv']; simp [hx1]
  have h2 : N.starProjection v' ∈ N := Submodule.starProjection_apply_mem _ _
  obtain ⟨q, hq, m, hm, h3⟩ := Submodule.mem_sup.1 h2
  have hNW : N ≤ perpF G.Ω w := sup_le (fun q hq => hQ q hq) inf_le_right
  set b := v' - N.starProjection v' with hb
  have h4 : q + b ∈ imPY G.Ω G.Qf M w := Submodule.add_mem_sup hq
    ⟨Submodule.sub_mem _ h1 (hNW h2), Submodule.sub_starProjection_mem_orthogonal v'⟩
  have h5 : v = (q + b) + (m + G.Ω v w • x) := by
    have : v' = v - G.Ω v w • x := hv'
    rw [hb, ← h3, this]; abel
  have h6 : G.PY T v = q + b := by
    conv_lhs => rw [h5]
    exact projAlong_add hcp h4 (M.add_mem hm.1 (M.smul_mem _ hx))
  have n1 : ‖v'‖ ≤ (1 + C) * ‖v‖ := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, Real.norm_eq_abs]
    linarith [hC v]
  have n2 : ‖N.starProjection v'‖ ≤ ‖v'‖ := N.norm_starProjection_apply_le v'
  have n3 : ‖b‖ ≤ ‖v'‖ := by
    have e : b = Nᗮ.starProjection v' := by
      rw [hb, Submodule.starProjection_orthogonal_val]
    rw [e]; exact Nᗮ.norm_starProjection_apply_le v'
  have n4 : ‖q‖ ≤ c * ‖v'‖ := by
    refine (hang m hm.1 hm.2 q hq).trans (mul_le_mul_of_nonneg_left ?_ hc)
    rw [add_comm, h3]; exact n2
  rw [h6]
  calc ‖q + b‖ ≤ c * ‖v'‖ + ‖v'‖ := (norm_add_le _ _).trans (add_le_add n4 n3)
    _ = (1 + c) * ‖v'‖ := by ring
    _ ≤ (1 + c) * ((1 + C) * ‖v‖) := mul_le_mul_of_nonneg_left n1 (by linarith)
    _ = _ := by ring

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : MeasureTheory.Measure (unitAreaLocus A)}

/-- **`P_Y` is bounded on the terminal truncations** (tex 4196–4197): the plane `D̃ = E` of the row
at the marked point `p`, its terminal point `a_j pr p` over a set where the rows are bounded by `M`,
the angle `AngAt` with constant `c₀`, the transport `T` of the visit -/
theorem norm_PY_le_of_angAt {G : Cover (g := g) (κ := κ) μ} {r : ℕ}
    {K : DiscreteAssembly.DiscreteConstants}
    (hd : K.d = G.V.dV) (Pg : PairGeo K.d r) (hΩ : Pg.Ω = omCLM (omK G hd))
    {E : Submodule ℝ (Fin G.V.dV → ℝ)} (hDp : Pg.Dp = E.map (toEn G hd).toLinearMap)
    {p : G.Mt} (hpg : G.pr p ∈ G.good) (j : ℕ) (hy : Pg.y = toEn G hd (G.dev p).2)
    (hx : (G.dev p).1 ∈ E)
    -- `Q = K ⊖ S`, `S = D̃ ∩ K`, in one Euclidean metric (tex 4103, 4155)
    (hiso : ∀ v ∈ G.V.K, ∀ w ∈ G.V.K, relP G.V v ⬝ᵥ relP G.V w = v ⬝ᵥ w)
    (hQK : ∀ q ∈ Pg.Qf, ∃ w ∈ G.V.K, q = toEn G hd w ∧ ∀ s ∈ E, s ∈ G.V.K → s ⬝ᵥ w = 0)
    {T : En K.d ≃L[ℝ] En K.d}
    (hT : ∀ v, T (toEn G hd v) = toEn G hd (G.ρ (trMat G j p)⁻¹ v))
    {c₀ M B : ℝ} (hc₀ : 0 ≤ c₀) (hang : AngAt G E p j c₀)
    (hM1 : eucl (G.dev (G.sec (SL2.aSL (j : ℝ) • G.pr p))).1 ≤ M)
    (hM2 : ∀ v, |G.V.Ωf v (G.dev (G.sec (SL2.aSL (j : ℝ) • G.pr p))).2| ≤ B * eucl v) (hB : 0 ≤ B)
    (v : En K.d) : ‖Pg.PY T v‖ ≤ (1 + c₀) * (1 + B * M) * ‖v‖ := by
  obtain ⟨r1, r2⟩ := rows_term hpg j
  set z := G.sec (SL2.aSL (j : ℝ) • G.pr p) with hz
  have hEj : Real.exp (-(j : ℝ)) * Real.exp j = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have hTy : T Pg.y = Real.exp j • toEn G hd (G.dev z).2 := by rw [hy, hT, r2, map_smul]
  have hTx : T (toEn G hd (G.dev p).1) = Real.exp (-(j : ℝ)) • toEn G hd (G.dev z).1 := by
    rw [hT, r1, map_smul]
  have hform : ∀ u, Pg.Ω (toEn G hd u) (T Pg.y) = Real.exp j * G.V.Ωf u (G.dev z).2 := fun u => by
    rw [hTy, hΩ, map_smul, smul_eq_mul, form_toEn]
  refine norm_PY_le Pg T (x := T (toEn G hd (G.dev p).1)) ?_ ?_ ?_ hc₀ ?_ ?_ v
  · exact ⟨_, by rw [hDp]; exact ⟨_, hx, rfl⟩, rfl⟩
  · have h1 : G.V.Ωf (G.dev z).1 (G.dev z).2 = 1 := G.dev_area z
    rw [hTx, ← map_smul, hform, map_smul, LinearMap.smul_apply, h1, smul_eq_mul, mul_one, mul_comm,
      hEj]
  · intro q hq
    obtain ⟨w, hw, rfl, -⟩ := hQK q hq
    rw [hform, (G.V.mem_K_iff w).1 hw, mul_zero]
  · intro u
    obtain ⟨u, rfl⟩ := (toEn G hd).surjective u
    rw [hform, hTx, norm_smul, norm_toEn, norm_toEn, abs_mul, abs_of_pos (Real.exp_pos _),
      Real.norm_of_nonneg (Real.exp_pos _).le]
    calc _ = (Real.exp (-(j : ℝ)) * Real.exp j) * (|G.V.Ωf u (G.dev z).2| *
          eucl (G.dev z).1) := by ring
      _ ≤ 1 * (B * eucl u * M) := by
          rw [hEj]
          exact mul_le_mul_of_nonneg_left (mul_le_mul (hM2 u) hM1 (eucl_nonneg _)
            (mul_nonneg hB (eucl_nonneg _))) zero_le_one
      _ = _ := by ring
  · rintro _ ⟨u, hu, rfl⟩ hu0 q hq
    rw [hDp] at hu
    obtain ⟨e, he, rfl⟩ := hu
    obtain ⟨w, hw, rfl, hwS⟩ := hQK q hq
    have h1 : (T : En K.d →ₗ[ℝ] En K.d) ((toEn G hd).toLinearMap e) =
        toEn G hd (G.ρ (trMat G j p)⁻¹ e) := hT e
    rw [h1] at hu0 ⊢
    rw [hform] at hu0
    rw [← map_add, norm_toEn, norm_toEn]
    refine hang _ (by rw [rho_cancel]; exact he)
      ((mul_eq_zero.1 hu0).resolve_left (Real.exp_pos _).ne') w hw fun s hs hs0 => ?_
    rw [hiso s hs0 w hw]; exact hwS s hs hs0

end Sat17Com
end RationalBilliards
