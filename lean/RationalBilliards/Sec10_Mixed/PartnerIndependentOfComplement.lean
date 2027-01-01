/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec10_Mixed.PartnerUnique
import RationalBilliards.Sec10_Mixed.ProjectionFormsAgree

/-!
# The solution of the partner equation does not depend on the graph complement

The solution of `v₀ = R_T h₀ π_D(x + v₀)`, `R_T = T⁻¹ P_Y T`, is determined by `R_T w = w` and
`x + w ∈ D̃'` (`vXH_eq`, tex 4247–4252). So the partner defined with one complement of the enlarged
plane is that of the tests, which use `𝒩_a ⊕ Q'` (`partner_of_sol`).
-/

open Set Matrix
open scoped MatrixGroups RealInnerProductSpace

namespace RationalBilliards
namespace Sat17Com

open MixedCase Dynamics Moduli Thm18 Sat14Com Sat10Len Sat16Com Sat10Mix Thm18.Cover
open Sat13Rel Sat15Com Sat9Mix StageMixRelV9 MixedForecast StratumMixed StageMixedV6 StageGraphObjs
open StageMixedV7 StageMixedV8 StageDiscV7 StageTestsV4 GeomAtlas StageChartsV2 StratumCharts
open Sat11Com
open StageCodingV3

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : MeasureTheory.Measure (unitAreaLocus A)}

section Alg

variable {G : Cover (g := g) (κ := κ) μ} {Wf : G.Cmp → Submodule ℝ (Fin (G.V.dV - 1) → ℝ)}
  {p : ℕ} {P : PlaqueAtlas G Wf p} {a a' : ℕ × P.𝒜}

/-- `P_Y` vanishes exactly on `T D̃` (tex 4189) -/
lemma PYB_rho_eq_zero (ha : P.cmp a.2 ∈ G.completeC) (γ : G.Γ) (v : Fin G.V.dV → ℝ) :
    PYB G.V (flatHom G γ⁻¹) (labFrame G P a) (labRow G P a) *ᵥ G.ρ γ⁻¹ v = 0 ↔
      v ∈ LinearMap.range (labFrame G P a).mulVecLin := by
  have H := pyOK_lab (P := P) ha γ
  refine (H.ker _).trans ?_
  constructor
  · rintro ⟨t, c, h⟩
    refine ⟨Fin.cons t c, ?_⟩
    rw [← flatHom_mulVec, ← mulVec_mulVec, ← mulVec_smul, ← mulVec_add, flatHom_mulVec,
      flatHom_mulVec] at h
    have h1 := congrArg (G.ρ γ) h
    rw [rho_cancel, rho_cancel] at h1
    rw [h1, mulVecLin_apply, frame_split]
    simp
  · rintro ⟨c, rfl⟩
    refine ⟨c 0, fun i => c i.succ, ?_⟩
    rw [mulVecLin_apply, frame_split, map_add, map_smul, ← flatHom_mulVec, ← flatHom_mulVec,
      mulVec_mulVec]

/-- the first row of a point of a section lies in the plane -/
lemma rowX_mem_range (ha : P.cmp a.2 ∈ G.completeC) (x : Fin p → ℝ) :
    rowX P a.2 x ∈ LinearMap.range (labFrame G P a).mulVecLin :=
  ⟨Fin.cons 1 x, by rw [mulVecLin_apply, frame_split, rowX_frame x ha]; simp⟩

/-- **the solution is determined by `R_T w = w` and `x + w ∈ D̃'`** (tex 4247-4258), whatever the
complement of the graph -/
theorem vXH_eq (ha : P.cmp a.2 ∈ G.completeC) {k : ℕ} {Z : Matrix (Fin G.V.dV) (Fin k) ℝ}
    (hA : (coN (labFrame G P a) Z * labFrame G P a').det ≠ 0) {j : ℕ} {x : Fin p → ℝ}
    (hu : (1 - KmH P j (hN (labFrame G P a) (labFrame G P a') Z) a x).det ≠ 0)
    {w : Fin G.V.dV → ℝ} {γ : G.Γ} (hγ : gB G j (P.plaqueEv (a.2, x)) = γ)
    (h1 : G.ρ γ (PYB G.V (flatHom G γ⁻¹) (labFrame G P a) (labRow G P a) *ᵥ G.ρ γ⁻¹ w) = w)
    (h2 : rowX P a.2 x + w ∈ LinearMap.range (labFrame G P a').mulVecLin) :
    vXH P j (hN (labFrame G P a) (labFrame G P a') Z) a x = rowX P a.2 x + w := by
  obtain ⟨c, hc⟩ := h2
  rw [mulVecLin_apply] at hc
  set F := labFrame G P a with hF
  set F' := labFrame G P a' with hF'
  set u := F *ᵥ (coN F Z *ᵥ (F' *ᵥ c)) with hud
  have h3 : hN F F' Z *ᵥ (F' *ᵥ c) = F' *ᵥ c - u := by
    rw [hN, ← mulVec_mulVec, sub_mulVec, ← mulVec_mulVec, mulVec_mulVec c (coN F Z) F',
      mulVec_mulVec c _ (coN F Z * F'), Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hA),
      one_mulVec, ← mulVec_mulVec]
  have h4 : PYB G.V (flatHom G γ⁻¹) F (labRow G P a) *ᵥ G.ρ γ⁻¹ (rowX P a.2 x - u) = 0 :=
    (PYB_rho_eq_zero ha γ _).2 (Submodule.sub_mem _ (rowX_mem_range ha x) ⟨_, rfl⟩)
  have h5 : KmH P j (hN F F' Z) a x *ᵥ (rowX P a.2 x + w) = w := by
    have e1 : rowX P a.2 x + w - u = (rowX P a.2 x - u) + w := by abel
    rw [KmH, hγ, ← hF, ← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, ← hc, h3, hc,
      flatHom_mulVec, flatHom_mulVec, e1, map_add, mulVec_add, h4, zero_add, h1]
  have h6 : (1 - KmH P j (hN F F' Z) a x) *ᵥ (rowX P a.2 x + w) = rowX P a.2 x := by
    rw [sub_mulVec, one_mulVec, h5, add_sub_cancel_right]
  rw [vXH]
  conv_lhs => rw [← h6]
  rw [mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hu), one_mulVec]

/-- **The first row of the explicit partner** (tex 4247-4252): `v₀` a solution of the equation of
the paper, with the projection `PairGeo.PY` and a graph map `L` of the partner plane `D̃'` over
`D̃` along any complement `Npl` -/
theorem partner_of_sol {r : ℕ} {K : DiscreteAssembly.DiscreteConstants} (hd : K.d = G.V.dV)
    (ha : P.cmp a.2 ∈ G.completeC) (Pg : PairGeo K.d r)
    (hΩ : Pg.Ω = omCLM (omK G hd))
    (hDp : Pg.Dp = (LinearMap.range (labFrame G P a).mulVecLin).map (toEn G hd).toLinearMap)
    (hy : Pg.y = toEn G hd (labRow G P a))
    (hQ : ∀ q, q ∈ Pg.Qf ↔ ∃ w ∈ relQ G.V (labFrame G P a), q = toEn G hd w)
    {k : ℕ} {Z : Matrix (Fin G.V.dV) (Fin k) ℝ}
    (hA : (coN (labFrame G P a) Z * labFrame G P a').det ≠ 0) {j : ℕ} {x : Fin p → ℝ}
    (hs : CorrSol P j (hN (labFrame G P a) (labFrame G P a') Z) a a' x)
    {T : En K.d ≃L[ℝ] En K.d}
    (hT : ∀ v, T (toEn G hd v) = toEn G hd (G.ρ (gB G j (P.plaqueEv (a.2, x)))⁻¹ v))
    (hc : IsCompl Pg.Dp Pg.Npl) {L : En K.d →L[ℝ] En K.d} (hL : ∀ u ∈ Pg.Dp, L u ∈ Pg.Npl)
    (hLg : ∀ u ∈ Pg.Dp, ∃ e ∈ LinearMap.range (labFrame G P a').mulVecLin, u + L u = toEn G hd e)
    {v₀ : En K.d} (hv : v₀ = T.symm (Pg.PY T (T (L (projAlong Pg.Dp Pg.Npl
      (toEn G hd (rowX P a.2 x) + v₀)))))) :
    toEn G hd (rowX P a'.2 (PhiH P j (hN (labFrame G P a) (labFrame G P a') Z) a a' x)) =
      (Pg.Ω (toEn G hd (rowX P a.2 x) + v₀) (toEn G hd (labRow G P a')))⁻¹ •
        (toEn G hd (rowX P a.2 x) + v₀) := by
  set γ := gB G j (P.plaqueEv (a.2, x)) with hγ
  have hPY := PY_toEn_eq hd ha Pg hΩ hDp hy hQ γ hT
  have H := pyOK_lab (P := P) ha γ
  obtain ⟨w, rfl⟩ := (toEn G hd).surjective v₀
  set z := projAlong Pg.Dp Pg.Npl (toEn G hd (rowX P a.2 x) + toEn G hd w) with hz
  have hzD : z ∈ Pg.Dp := projAlong_mem hc _
  obtain ⟨l, hl⟩ := (toEn G hd).surjective (L z)
  have hw : T (toEn G hd w) = Pg.PY T (T (L z)) := by
    have := congrArg T hv
    rwa [T.apply_symm_apply] at this
  have e1 : G.ρ γ⁻¹ w = PYB G.V (flatHom G γ⁻¹) (labFrame G P a) (labRow G P a) *ᵥ G.ρ γ⁻¹ l := by
    rw [← hl, hT, hT, hPY] at hw
    exact (toEn G hd).injective hw
  have e2 : PYB G.V (flatHom G γ⁻¹) (labFrame G P a) (labRow G P a) *ᵥ G.ρ γ⁻¹ w =
      G.ρ γ⁻¹ w := by
    rw [e1]; exact H.proj _
  have h1 : G.ρ γ (PYB G.V (flatHom G γ⁻¹) (labFrame G P a) (labRow G P a) *ᵥ G.ρ γ⁻¹ w) = w := by
    rw [e2, rho_cancel]
  have h3 : l - w ∈ LinearMap.range (labFrame G P a).mulVecLin := by
    refine (PYB_rho_eq_zero ha γ _).1 ?_
    rw [map_sub, mulVec_sub, e2, e1, sub_self]
  have h4 : rowX P a.2 x + w - l ∈ LinearMap.range (labFrame G P a).mulVecLin := by
    have : rowX P a.2 x + w - l = rowX P a.2 x - (l - w) := by abel
    rw [this]; exact Submodule.sub_mem _ (rowX_mem_range ha x) h3
  have h5 : z = toEn G hd (rowX P a.2 x + w - l) := by
    have e3 : toEn G hd (rowX P a.2 x) + toEn G hd w =
        toEn G hd (rowX P a.2 x + w - l) + L z := by
      rw [← hl, ← map_add, ← map_add]; congr 1; abel
    rw [hz]
    conv_lhs => rw [e3]
    refine projAlong_add hc ?_ (hL z hzD)
    rw [hDp]; exact ⟨_, h4, rfl⟩
  have h2 : rowX P a.2 x + w ∈ LinearMap.range (labFrame G P a').mulVecLin := by
    obtain ⟨e, he, h6⟩ := hLg z hzD
    rw [← hl, h5, ← map_add, sub_add_cancel] at h6
    rw [(toEn G hd).injective h6]; exact he
  have h6 := vXH_eq ha hA hs.unit hγ.symm h1 h2
  rw [hs.row, h6, map_smul, hΩ, ← map_add (toEn G hd), form_toEn]

end Alg

end Sat17Com
end RationalBilliards
