/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec10_Mixed.EnlargedIncidenceFit

/-!
# The comparison of volumes on `D` and on `D̃`

"On compact endpoint patches the volume of `T` on `D̃` is comparable to its volume on `Ê_ℓ` … the
last vector maps to the terminal mixed vector modulo `T Ê_ℓ`" (tex 4408–4414). Derived from the
transversality of the terminal mixed vector (`Sat10Inc.hcmp_al`); the charts of two plaques of one
enlarged section differ by a unimodular change of coordinates (`vecCone_comp_shU`), which does not
change the section Jacobian (`secJac_comp`).
-/

open MeasureTheory Set Filter Matrix
open scoped ENNReal Topology MatrixGroups

namespace RationalBilliards
namespace Sat10Inc

open GeomCharts GeomAtlas Dynamics Moduli Thm18 StratumCharts StratumDisc2
open PlaqueLabel PatchCharts StageIncV3 StageChartsV2 StageCodingV3 StageGoodBlocks Sat9Mix
open MixRel22

section Lin

variable {q d : ℕ}

lemma apply_eq_linMat (F : Ep q →ₗ[ℝ] Vd d) (u : Ep q) (r : Fin d) :
    F u r = (linMat F *ᵥ fun k => u k) r := by
  have h : u = ∑ k, u k • EuclideanSpace.single k (1 : ℝ) := by
    ext i
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [h]
  simp [linMat, Matrix.mulVec, dotProduct, map_sum, mul_comm]

lemma injective_of_det {U : Ep q →ₗ[ℝ] Ep q} (hU : LinearMap.det U = 1) : Function.Injective U :=
  (LinearEquiv.ofIsUnitDet (f := U) (v := (EuclideanSpace.basisFun (Fin (q + 1)) ℝ).toBasis)
    (v' := (EuclideanSpace.basisFun (Fin (q + 1)) ℝ).toBasis)
    (by rw [LinearMap.det_toMatrix, hU]; exact isUnit_one)).injective

/-- **a unimodular change of coordinates does not change the section Jacobian** -/
theorem secJac_comp {F : Ep q →ₗ[ℝ] Vd d} (hF : Function.Injective F) {U : Ep q →ₗ[ℝ] Ep q}
    (hU : LinearMap.det U = 1) : secJac (F ∘ₗ U) = secJac F := by
  have hUi := injective_of_det hU
  rw [secJac_eq_sqrt_gramDet hF, secJac_eq_sqrt_gramDet (F := F ∘ₗ U) (hF.comp hUi)]
  set b := (EuclideanSpace.basisFun (Fin (q + 1)) ℝ).toBasis
  have h1 : linMat (F ∘ₗ U) = linMat F * LinearMap.toMatrix b b U := by
    ext r c
    show F (U (EuclideanSpace.single c 1)) r = _
    rw [apply_eq_linMat]
    simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, LinearMap.toMatrix_apply, b]
  have h2 := gramDet_mul_mul 1 (linMat F) (LinearMap.toMatrix b b U)
  rw [Matrix.one_mul, Matrix.one_mul, LinearMap.det_toMatrix, hU, one_pow, one_mul] at h2
  rw [h1, h2]

/-- **base times height** (tex 4408–4414): adding a vector whose image has distance at least `δ`
from the image of the plane multiplies the volume by at least `δ` -/
theorem mul_secJac_le {F : Ep q →ₗ[ℝ] Vd d} (hF : Function.Injective F)
    {F' : Ep (q + 1) →ₗ[ℝ] Vd d} (hF' : Function.Injective F') {w : Vd d}
    (h : ∀ u, F' u = F (headL q u) + u (Fin.last (q + 1)) • w) {δ : ℝ}
    (hδ : ∀ v, δ ≤ ‖w - F v‖) : δ * secJac F ≤ secJac F' := by
  rw [secJac_eq_sqrt_gramDet hF, secJac_eq_sqrt_gramDet hF']
  have hM : 0 < gramDet (linMat F) := by
    have h1 := secJac_pos F
    rw [secJac_eq_sqrt_gramDet hF] at h1
    exact Real.sqrt_pos.1 h1
  have hs : linMat F' = MixedCase.snocCol (linMat F) (fun r => w r) := by
    ext r c
    refine Fin.lastCases ?_ (fun c => ?_) c
    · have h2 : headL q (EuclideanSpace.single (Fin.last (q + 1)) (1 : ℝ)) = 0 := by
        ext i; simp [headL_apply, (Fin.castSucc_lt_last i).ne]
      show F' _ r = _
      rw [h, h2]; simp
    · have h2 : headL q (EuclideanSpace.single c.castSucc (1 : ℝ)) = EuclideanSpace.single c 1 := by
        ext i; simp [headL_apply]
      show F' _ r = _
      rw [h, h2]; simp [linMat, (Fin.castSucc_lt_last c).ne']
  obtain ⟨c, hc⟩ := MixedCase.exists_orth_residual (linMat F) hM (fun r => w r)
  rw [hs, ← MixedCase.gramDet_snocCol_sub _ _ c, MixedCase.gramDet_snocCol_of_orth _ _ hc,
    Real.sqrt_mul hM.le, mul_comm]
  refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
  refine (hδ (WithLp.toLp 2 c)).trans (le_of_eq ?_)
  rw [EuclideanSpace.norm_eq]
  congr 1
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Real.norm_eq_abs, sq_abs, sq]
  have h3 : (w - F (WithLp.toLp 2 c)) r = w r - (linMat F *ᵥ c) r := by
    rw [PiLp.sub_apply, apply_eq_linMat]
  rw [h3]; rfl

end Lin

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ} [hS : IsAbelianStratum g κ A]
  {μ : Measure (unitAreaLocus A)} {𝔐 : SurfaceModel g κ A}

variable {I : StratumInputs 𝔐 μ} {Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)} {p : ℕ}

/-- the change of coordinates between the charts of two plaques of one enlarged section -/
noncomputable def shU (τ : Fin p → ℝ) (σ : ℝ) : Ep (p + 1) →ₗ[ℝ] Ep (p + 1) :=
  LinearMap.transvection
    ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (p + 1 + 1)) : Ep (p + 1) →L[ℝ] ℝ) :
      Ep (p + 1) →ₗ[ℝ] ℝ)
    (WithLp.toLp 2 (Fin.snoc (α := fun _ => ℝ) (Fin.cons (α := fun _ => ℝ) 0 τ) σ))

lemma snoc_cons_zero (τ : Fin p → ℝ) (σ : ℝ) : (Fin.snoc (α := fun _ => ℝ)
    (Fin.cons (α := fun _ => ℝ) 0 τ) σ : Fin (p + 1 + 1) → ℝ) 0 = 0 := by
  have e0 : (0 : Fin (p + 1 + 1)) = (0 : Fin (p + 1)).castSucc := rfl
  rw [e0, Fin.snoc_castSucc, Fin.cons_zero]

lemma det_shU (τ : Fin p → ℝ) (σ : ℝ) : LinearMap.det (shU τ σ) = 1 := by
  rw [shU, LinearMap.transvection.det]
  simp

/-- **the charts of two plaques of one enlarged section differ by a unimodular map** (cf.
`range_vecCone_le`) -/
theorem vecCone_comp_shU (P : PlaqueAtlas I.G Wf p) (vec : ℕ × P.𝒜 → Fin I.G.V.dV → ℝ)
    {a a' : ℕ × P.𝒜} (hb : P.cmp a.2 ∈ I.G.completeC) (hc : P.cmp a'.2 = P.cmp a.2)
    (hLs : P.Lsec a'.2 = P.Lsec a.2) {e : Fin (I.G.V.dV - 1) → ℝ}
    (hvec : vec a = I.G.secι (P.cmp a.2) e) (hvec' : vec a' = I.G.secι (P.cmp a.2) e)
    {τ : Fin p → ℝ} {σ : ℝ} (hw : P.w₀ a.2 = P.w₀ a'.2 + P.Lsec a.2 τ + σ • e) :
    vecCone P vec a = vecCone P vec a' ∘ₗ shU τ σ := by
  obtain ⟨h4, h5⟩ := cmpData_eq hb
  refine LinearMap.ext fun u => ?_
  have hu : ∀ i, shU τ σ u i = u i + u 0 * (Fin.snoc (α := fun _ => ℝ)
      (Fin.cons (α := fun _ => ℝ) 0 τ) σ : Fin (p + 1 + 1) → ℝ) i := fun i => by
    simp [shU, LinearMap.transvection]
  rw [LinearMap.comp_apply, vecCone_apply, vecCone_apply, hc, hLs, h4, h5, hvec, hvec', hw, hu, hu,
    snoc_cons_zero, Fin.snoc_last]
  have e1 : (fun k : Fin p => shU τ σ u k.succ.castSucc) =
      (fun k : Fin p => u k.succ.castSucc) + u 0 • τ := by
    funext k
    rw [hu, Fin.snoc_castSucc, Fin.cons_succ]
    rfl
  rw [e1]
  simp only [map_add, map_smul, smul_add, add_smul, mul_smul, mul_zero, add_zero]
  abel

section Cmp

variable {lab : unitAreaLocus A → Measure (unitAreaLocus A)}
  {Wst : Measure (unitAreaLocus A) → I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)}
  {D : AtlasData I.G lab Wst p} (E : EnlIn D) {vec : ℕ × (atl D Wf).𝒜 → Fin I.G.V.dV → ℝ}

/-- **the field `hcmp` at a point** (tex 4408–4414): if the image of `v̂ + z₀` under the transport
has distance at least `δ` from the image of the plane `D` of the stage plaque of the point, the
volume of the transport on `D` is at most `δ⁻¹` times its volume on `D̃` in the chart of the label
`EnlIncP.al` -/
theorem hcmp_al (j : ℕ) {q : I.G.Mt} (hq : I.G.comp q ∈ I.G.completeC)
    (hP : lab (I.G.pr q) univ = 1) (hres : resid (D.frq q) (E.e q) ≠ 0)
    (hvec : vec (j, EnlIn.alC (D := D) (E.rd q).1) = I.G.secι (I.G.comp q) (E.e q))
    (hvec' : vec (j, D.codeOf q) = I.G.secι (I.G.comp q) (E.e q)) (T : FlatT I.G) {δ : ℝ}
    (hδ0 : 0 < δ) (hδ : ∀ v, δ ≤ ‖flatAct I T (I.G.secι (I.G.comp q) (E.e q)) -
      (flatAct I T ∘ₗ coneV I.G (atl D Wf) (D.codeOf q)) v‖) :
    secJac (flatAct I T ∘ₗ coneV I.G (atl D Wf) (D.codeOf q)) ≤ δ⁻¹ *
      secJac (flatAct I T ∘ₗ vecCone (atl D Wf) vec (j, EnlIn.alC (D := D) (E.rd q).1)) := by
  have hc : (atl D Wf).cmp (EnlIn.alC (D := D) (E.rd q).1) = I.G.comp q := E.cmp_alC Wf q
  have hc' : (atl D Wf).cmp (D.codeOf q) = I.G.comp q := D.cmpOf_codeOf q
  have hLs : (atl D Wf).Lsec (EnlIn.alC (D := D) (E.rd q).1) = (atl D Wf).Lsec (D.codeOf q) := by
    refine LinearMap.ext fun z => ?_
    rw [E.Lsec_alC Wf hP]
    show _ = D.L • ∑ k, z k • D.frm (D.codeOf q) k
    rw [D.frm_codeOf hq]; rfl
  have h1 := E.wq_eq_chart Wf hP
  have h2 : (atl D Wf).w₀ (D.codeOf q) + (atl D Wf).Lsec (D.codeOf q) (D.zq q) = D.wq q := by
    show D.w0q q + D.L • ∑ k, D.zq q k • D.frm (D.codeOf q) k = _
    rw [D.frm_codeOf hq]; exact D.w0q_add
  rw [← h2, hLs] at h1
  have hU := vecCone_comp_shU (atl D Wf) vec (a := (j, D.codeOf q))
    (a' := (j, EnlIn.alC (D := D) (E.rd q).1)) (e := E.e q)
    (τ := (fun k => E.zcC (E.rd q) k.castSucc) - D.zq q) (σ := E.zcC (E.rd q) (Fin.last p))
    (by rw [hc']; exact hq) (hc.trans hc'.symm) hLs (by rw [hc']; exact hvec')
    (by rw [hc']; exact hvec) (by
      dsimp only
      rw [map_sub]
      linear_combination (exp := 1) -h1)
  -- the two charts are injective
  have hin : Function.Injective
      (flatAct I T ∘ₗ vecCone (atl D Wf) vec (j, EnlIn.alC (D := D) (E.rd q).1)) :=
    (flatAct_injective I T).comp (vecCone_injective (atl D Wf) vec _ (by rw [hc]; exact hq)
      (e := E.e q) (by rw [hc]; exact hvec) (E.notMem_range_Lsec Wf hP hres))
  have hJ : secJac (flatAct I T ∘ₗ vecCone (atl D Wf) vec (j, D.codeOf q)) =
      secJac (flatAct I T ∘ₗ vecCone (atl D Wf) vec (j, EnlIn.alC (D := D) (E.rd q).1)) := by
    rw [hU, ← LinearMap.comp_assoc]
    exact secJac_comp hin (det_shU _ _)
  have hin' : Function.Injective (flatAct I T ∘ₗ vecCone (atl D Wf) vec (j, D.codeOf q)) := by
    rw [hU, ← LinearMap.comp_assoc]
    have hUi : Function.Injective (shU ((fun k => E.zcC (E.rd q) k.castSucc) - D.zq q)
        (E.zcC (E.rd q) (Fin.last p))) := injective_of_det (det_shU _ _)
    exact hin.comp hUi
  have hF : Function.Injective (flatAct I T ∘ₗ coneV I.G (atl D Wf) (D.codeOf q)) :=
    Fstr_injective I.G (atl D Wf) (a := (j, D.codeOf q)) (by rw [hc']; exact hq) T
  have h3 := mul_secJac_le hF hin' (w := flatAct I T (vec (j, D.codeOf q)))
    (fun u => by simp [vecCone, map_add, map_smul]) (fun v => by rw [hvec']; exact hδ v)
  rw [hJ] at h3
  rw [inv_mul_eq_div, le_div_iff₀ hδ0, mul_comm]
  exact h3

/-- `hcmp_al` at the earlier point of a source, in the form of the hypothesis `hcmp` of
`enlIncP_vec`, `enlIncP_vecL` -/
theorem hcmp_early (j : ℕ) {ω : unitAreaLocus A} (hg : ω ∈ goodAt I.G j)
    (hP : lab (I.G.pr (secAtJ I.G j ω)) univ = 1)
    (hres : resid (D.frq (secAtJ I.G j ω)) (E.e (secAtJ I.G j ω)) ≠ 0)
    (hvec : vec (E.al Wf j ω) = I.G.secι (I.G.comp (secAtJ I.G j ω)) (E.e (secAtJ I.G j ω)))
    (hvec' : vec (PlaqueAtlasT.earlyPt (atl D Wf) j ω).1 =
      I.G.secι (I.G.comp (secAtJ I.G j ω)) (E.e (secAtJ I.G j ω))) (T : FlatT I.G) {δ : ℝ}
    (hδ0 : 0 < δ) (hδ : ∀ v, δ ≤
      ‖flatAct I T (I.G.secι (I.G.comp (secAtJ I.G j ω)) (E.e (secAtJ I.G j ω))) -
        (flatAct I T ∘ₗ coneV I.G (atl D Wf) (PlaqueAtlasT.earlyPt (atl D Wf) j ω).1.2) v‖) :
    secJac (flatAct I T ∘ₗ coneV I.G (atl D Wf) (PlaqueAtlasT.earlyPt (atl D Wf) j ω).1.2) ≤
      δ⁻¹ * secJac (flatAct I T ∘ₗ vecCone (atl D Wf) vec (E.al Wf j ω)) := by
  have h1 : (atl D Wf).earlyPt j ω = D.rd (secAtJ I.G j ω) := by
    classical
    simp only [PlaqueAtlas.earlyPt, hg, ↓reduceIte]; rfl
  have h2 : (PlaqueAtlasT.earlyPt (atl D Wf) j ω).1 = (j, D.codeOf (secAtJ I.G j ω)) := by
    show (j, ((atl D Wf).earlyPt j ω).1) = _
    rw [h1, D.rd_of_complete (q := secAtJ I.G j ω) hg.2]
    rfl
  generalize (PlaqueAtlasT.earlyPt (atl D Wf) j ω).1 = a at h2 hvec' hδ ⊢
  subst h2
  exact hcmp_al E j hg.2 hP hres hvec hvec' T hδ0 hδ

end Cmp

end Sat10Inc
end RationalBilliards
