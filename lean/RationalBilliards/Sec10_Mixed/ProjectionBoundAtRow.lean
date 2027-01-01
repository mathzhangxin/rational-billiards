/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec10_Mixed.ProjectionBound
import RationalBilliards.Sec10_Mixed.ParameterMaps

/-!
# The bound of `P_Y` at a row of a mixed stage

"since `D̃ ∩ K = S`" (tex 4157): `dtL_inter_K`; `norm_PY_geo`: the projection `P_Y` along the
complement of the enlarged plane is bounded at a row (tex 4196–4199).
-/

open Set Matrix
open scoped MatrixGroups RealInnerProductSpace

namespace RationalBilliards
namespace Sat17Com

open MixedCase Dynamics Moduli Thm18 Sat14Com Sat10Len Sat16Com Sat10Mix Thm18.Cover
open Sat13Rel Sat15Com Sat9Mix StageMixRelV9 MixedForecast StratumMixed StageMixedV6 StageGraphObjs
open StageMixedV7 StageMixedV8 StageDiscV7 StageCodingV3 StageIncV3 DiscreteAssembly Sat14Mix
open Sat17Mix Sat11Mix GeomAtlas Sat10Inc Thm18.GeomCoords Thm18.StratumInputs Sat8Mix StageTestsV4

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : MeasureTheory.Measure (unitAreaLocus A)}
  {𝔐 : SurfaceModel g κ A} {I : StratumInputs 𝔐 μ} {dw dq dq' : ℕ}
  {lab : unitAreaLocus A → MeasureTheory.Measure (unitAreaLocus A)}
  {Wst : MeasureTheory.Measure (unitAreaLocus A) → I.G.Cmp →
    Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)} {p : ℕ}
  {D : AtlasData I.G lab Wst p} {Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)}
  {Dl : Lbl I → I.CoordData dw dq} {Dq : ∀ η, CDQ.CoordDataQ (Dl η) dq'} {top : Prop}

/-- **`D̃ ∩ K = S`** (tex 4157) -/
theorem dtL_inter_K {a : ℕ × (atl D Wf).𝒜} (H : LabGeo D Wf Dl Dq top a) (hp : p = dw + 1)
    (hc : D.cmpOf a.2 ∈ I.G.completeC) {s : Fin I.G.V.dV → ℝ} (hs : s ∈ dtL D Wf Dl Dq a)
    (hsK : s ∈ I.G.V.K) : s ∈ I.relStab (D.lbl a.2) := by
  obtain ⟨t, u, c, rfl⟩ := (H.mem_dtL hp hc).1 hs
  have H' : MixGeo (Dl (D.lbl a.2)) (Dq (D.lbl a.2)) (Wst (D.lbl a.2)) top (D.lbl a.2)
    (lbase D Wf a) := H
  set q := lbase D Wf a
  set D₁ := Dl (D.lbl a.2)
  set D₂ := Dq (D.lbl a.2)
  have ev : vecU I (atl D Wf) D.lbl Dl Dq a = mixU D₂ q := rfl
  rw [ev] at hsK ⊢
  have ht : t = 0 := by
    have h1 := (I.G.V.mem_K_iff _).1 hsK (I.G.dev q).2
    have h2 : I.G.V.Ωf (I.G.dev q).1 (I.G.dev q).2 = 1 := I.G.dev_area q
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, H'.mixU_y, h2,
      smul_eq_mul, mul_one, mul_zero, add_zero] at h1
    have h3 : I.G.V.Ωf (Mw D₁ q *ᵥ u) (I.G.dev q).2 = 0 := H'.Mw_y u
    linarith
  subst ht
  rw [zero_smul, zero_add] at hsK ⊢
  obtain ⟨k, hk, z, hkz⟩ := H'.qS _ hsK
  obtain ⟨u', hu'⟩ := H'.stab hk
  have hu'' : Mw D₁ q *ᵥ u' = k := hu'
  have hinj := (MixedLine714.full_iff_injective D₁ _).1 H'.fr.1
  have hz0 : zU D₂ (D₁.qc q) = D₁.ιQ *ᵥ (unitS (relQ D₂ (D₁.qc q)) • D₂.lq (D₁.qc q)) :=
    MixGeo.zU_eq _
  have key : D₁.Z q *ᵥ cz (c * unitS (relQ D₂ (D₁.qc q)))
      (c • (unitS (relQ D₂ (D₁.qc q)) • D₂.lq (D₁.qc q)) - z) (u - u') =
        D₁.Z q *ᵥ cz 0 0 0 := by
    rw [Z_cz, Z_cz, mulVec_sub, mulVec_sub, mulVec_smul, ← hz0, hu'']
    rw [MixGeo.mixU_split] at hkz
    have e : D₁.ιQ *ᵥ z = (Mw D₁ q *ᵥ u + c • (unitS (relQ D₂ (D₁.qc q)) • D₁.e q +
        zU D₂ (D₁.qc q))) - k := by rw [hkz]; abel
    rw [e, mulVec_zero, mulVec_zero]
    module
  obtain ⟨k1, k2, -⟩ := cz_injective (hinj key)
  have hc0 : c = 0 := by
    refine (mul_eq_zero.1 k1).resolve_right fun h0 => ?_
    have h1 := H'.eucl_zU
    rw [zU, h0, zero_smul] at h1
    simp [eucl] at h1
  subst hc0
  rw [zero_smul, zero_sub, neg_eq_zero] at k2
  rw [hkz, k2, mulVec_zero, add_zero]
  exact hk

/-- **`P_Y` is bounded at a row of a mixed stage** (tex 4196–4197).  `a`: the source label, `q` the
marked earlier point of the row, `T` the transport of the visit, `AngAt`: the terminal angle
(`Sat16Com.angAt_of_term`), `M`, `B`: bounds of the rows of the terminal lift -/
theorem norm_PY_geo {r : ℕ} {K : DiscreteConstants} (hd : K.d = I.G.V.dV)
    {a : ℕ × (atl D Wf).𝒜} (H : LabGeo D Wf Dl Dq top a) (hp : p = dw + 1)
    (hc : D.cmpOf a.2 ∈ I.G.completeC)
    (hiso : ∀ v ∈ I.G.V.K, ∀ w ∈ I.G.V.K, relP I.G.V v ⬝ᵥ relP I.G.V w = v ⬝ᵥ w)
    (Pg : PairGeo K.d r) (hΩ : Pg.Ω = omCLM (omK I.G hd))
    (hDp : Pg.Dp = colS (mixFt I.G (atl D Wf) hd (mvU I (atl D Wf) D.lbl Dl Dq hd) a))
    (hQf : Pg.Qf = QL D Wf Dl Dq hd a) (hy : Pg.y = toEn I.G hd (labRow I.G (atl D Wf) a))
    {q : I.G.Mt} (hqg : I.G.pr q ∈ I.G.good) (j : ℕ)
    (hrow : labRow I.G (atl D Wf) a = (I.G.dev q).2) (hx : (I.G.dev q).1 ∈ dtL D Wf Dl Dq a)
    {T : En K.d ≃L[ℝ] En K.d}
    (hT : ∀ v, T (toEn I.G hd v) = toEn I.G hd (I.G.ρ (trMat I.G j q)⁻¹ v))
    {c₀ M B : ℝ} (hc₀ : 0 ≤ c₀) (hang : AngAt I.G (dtL D Wf Dl Dq a) q j c₀)
    (hM1 : eucl (I.G.dev (I.G.sec (SL2.aSL (j : ℝ) • I.G.pr q))).1 ≤ M)
    (hM2 : ∀ v, |I.G.V.Ωf v (I.G.dev (I.G.sec (SL2.aSL (j : ℝ) • I.G.pr q))).2| ≤ B * eucl v)
    (hB : 0 ≤ B) (v : En K.d) : ‖Pg.PY T v‖ ≤ (1 + c₀) * (1 + B * M) * ‖v‖ := by
  have H' : MixGeo (Dl (D.lbl a.2)) (Dq (D.lbl a.2)) (Wst (D.lbl a.2)) top (D.lbl a.2)
    (lbase D Wf a) := H
  refine norm_PY_le_of_angAt hd Pg hΩ (by rw [hDp, colS_mixFt hd]) hqg j (by rw [hy, hrow]) hx hiso
    (fun w hw => ?_) hT hc₀ hang hM1 hM2 hB v
  rw [hQf] at hw
  obtain ⟨c, rfl⟩ := mem_QL D Wf Dl Dq hd hw
  exact ⟨_, H'.qK c, rfl, fun s hs hsK => H'.orth s (dtL_inter_K H hp hc hs hsK) c⟩

end Sat17Com
end RationalBilliards
