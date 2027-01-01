/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec10_Mixed.ProjectionBoundAtRow
import RationalBilliards.Sec10_Mixed.PartnerIndependentOfComplement

/-!
# The first row of the partner at a row of a mixed stage

`row_partner`: the first row of the corrected partner, given by the correction equation (tex
4247–4252); `mem_QL_iff`: the plane `Q` of the tests is `K ⊖ S` (tex 4155).
-/

open Set Matrix
open scoped MatrixGroups RealInnerProductSpace

namespace RationalBilliards
namespace Sat17Com

open MixedCase Dynamics Moduli Thm18 Sat14Com Sat10Len Sat16Com Sat10Mix Thm18.Cover
open Sat13Rel Sat15Com Sat9Mix StageMixRelV9 MixedForecast StratumMixed StageMixedV6 StageGraphObjs
open StageMixedV7 StageMixedV8 StageDiscV7 StageCodingV3 StageIncV3 DiscreteAssembly Sat14Mix
open Sat17Mix Sat11Mix GeomAtlas Sat10Inc Thm18.GeomCoords Thm18.StratumInputs Sat8Mix StageTestsV4
open Sat15Mix Sat11Com StageChartsV2 StratumCharts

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

section QP

variable {Dl : Lbl I → I.CoordData dw dq} {Dq : ∀ η, CDQ.CoordDataQ (Dl η) dq'} {top : Prop}

/-- the frame `ι_Q` maps into `Q = ℝ z₀ ⊕ Q'` (tex 4155) -/
theorem iota_mem_QL {K : DiscreteConstants} (hd : K.d = I.G.V.dV) {a : ℕ × (atl D Wf).𝒜}
    (hrel : Sat11Mix.relQ (Dq (D.lbl a.2)) (secC D Wf Dl a).2 ≠ 0) (c : Fin dq → ℝ) :
    toEn I.G hd ((Dl (D.lbl a.2)).ιQ *ᵥ c) ∈ QL D Wf Dl Dq hd a := by
  set D₁ := Dl (D.lbl a.2) with hD₁
  set D₂ := Dq (D.lbl a.2) with hD₂
  set s := (secC D Wf Dl a).2 with hs
  set v := Sat11Mix.relQ D₂ s with hv
  have hv' : v = D₁.ιQ *ᵥ D₂.lq s := rfl
  have hvv : v ⬝ᵥ v ≠ 0 := fun h => hrel (dotProduct_self_eq_zero.1 h)
  have hdot : ∀ e, qCov D₂ s ⬝ᵥ e = v ⬝ᵥ (D₁.ιQ *ᵥ e) := fun e => by
    show (D₁.ιQ.transpose *ᵥ v) ⬝ᵥ e = _
    rw [mulVec_transpose, ← dotProduct_mulVec]
  have hq0 : qCov D₂ s ≠ 0 := fun h => by
    have h1 := hdot (D₂.lq s)
    rw [h, zero_dotProduct, ← hv'] at h1
    exact hvv h1.symm
  set t := (v ⬝ᵥ (D₁.ιQ *ᵥ c)) / (v ⬝ᵥ v) with ht
  obtain ⟨u, hu⟩ := exists_perpF' hq0 (c := c - t • D₂.lq s) (by
    rw [hdot, mulVec_sub, mulVec_smul, ← hv', dotProduct_sub, dotProduct_smul, smul_eq_mul, ht,
      div_mul_cancel₀ _ hvv, sub_self])
  have h1 : D₁.ιQ *ᵥ c = t • v + QpM D₂ s *ᵥ u := by
    have h3 : QpM D₂ s *ᵥ u = D₁.ιQ *ᵥ (perpF' (qCov D₂ s) *ᵥ u) :=
      (mulVec_mulVec u D₁.ιQ (perpF' (qCov D₂ s))).symm
    rw [h3, hu, mulVec_sub, mulVec_smul, ← hv']; abel
  have hU : Sat11Mix.unitS v ≠ 0 := fun h => by
    have h2 := eucl_relU D₂ hrel
    rw [← hv, h, zero_smul] at h2
    simp [eucl] at h2
  rw [QL_eq, h1, map_add]
  refine Submodule.add_mem_sup ?_ ?_
  · refine Submodule.mem_span_singleton.2 ⟨t * (Sat11Mix.unitS v)⁻¹, ?_⟩
    have h2 : (WithLp.toLp 2 (zL D Wf Dl Dq hd a) : En K.d) =
        Sat11Mix.unitS v • toEn I.G hd v := by rw [← map_smul]; rfl
    rw [h2, smul_smul, mul_assoc, inv_mul_cancel₀ hU, mul_one, map_smul]
  · refine mem_colS.2 ⟨u, ?_⟩
    rfl

/-- **`Q = K ⊖ S` in the two forms** (tex 4155): the plane `QL` of the tests is `Sat15Com.relQ` of
a frame of `D̃`, for isometric kernel coordinates -/
theorem mem_QL_iff {K : DiscreteConstants} (hd : K.d = I.G.V.dV) {a : ℕ × (atl D Wf).𝒜}
    (H : LabGeo D Wf Dl Dq top a) (hp : p = dw + 1) (hc : D.cmpOf a.2 ∈ I.G.completeC)
    (hiso : ∀ v ∈ I.G.V.K, ∀ w ∈ I.G.V.K, relP I.G.V v ⬝ᵥ relP I.G.V w = v ⬝ᵥ w) {k : ℕ}
    {F : Matrix (Fin I.G.V.dV) (Fin k) ℝ} (hF : LinearMap.range F.mulVecLin = dtL D Wf Dl Dq a)
    (q : En K.d) :
    q ∈ QL D Wf Dl Dq hd a ↔ ∃ w ∈ Sat15Com.relQ I.G.V F, q = toEn I.G hd w := by
  have H' : MixGeo (Dl (D.lbl a.2)) (Dq (D.lbl a.2)) (Wst (D.lbl a.2)) top (D.lbl a.2)
    (lbase D Wf a) := H
  constructor
  · intro hq
    obtain ⟨c, rfl⟩ := mem_QL D Wf Dl Dq hd hq
    refine ⟨_, ⟨H'.qK c, fun e he => ?_⟩, rfl⟩
    have h1 : F *ᵥ e ∈ dtL D Wf Dl Dq a := hF ▸ ⟨e, rfl⟩
    rw [hiso _ he _ (H'.qK c)]
    exact H'.orth _ (dtL_inter_K H hp hc h1 he) c
  · rintro ⟨w, ⟨hw1, hw2⟩, rfl⟩
    obtain ⟨u, hu, z, hz⟩ := H'.qS w hw1
    have huF : u ∈ LinearMap.range F.mulVecLin := by
      rw [hF]
      obtain ⟨c, hc'⟩ := H'.stab hu
      refine (H.mem_dtL hp hc).2 ⟨0, c, 0, ?_⟩
      rw [zero_smul, zero_smul, zero_add, add_zero]
      exact hc'.symm
    obtain ⟨e, he⟩ := huF
    have huK : u ∈ I.G.V.K := by
      have : u = w - (Dl (D.lbl a.2)).ιQ *ᵥ z := by rw [hz]; abel
      rw [this]; exact Submodule.sub_mem _ hw1 (H'.qK z)
    have h1 := hw2 e (by rw [← mulVecLin_apply, he]; exact huK)
    rw [← mulVecLin_apply, he, hiso _ huK _ hw1, hz, dotProduct_add, H'.orth u hu z, add_zero] at h1
    rw [hz, dotProduct_self_eq_zero.1 h1, zero_add]
    exact iota_mem_QL hd H'.rel z

end QP

section Row

variable {GD : GeomData I} {Pc : CaseParam.PCoord I (Lbl I) dw dq}
  {lq : Lbl I → I.G.Cmp × (Fin I.G.V.dV → ℝ) → Fin dq → ℝ}
  {hlq : Measurable fun x : Lbl I × (I.G.Cmp × (Fin I.G.V.dV → ℝ)) => lq x.1 x.2}
  {Bq : Lbl I → Matrix (Fin dq) (Fin (dq - 1)) ℝ} {hp1 : p + 1 ≤ I.G.V.dV - 1} {top : Prop}

/-- the plane of the frame of a genuine label is `D̃` -/
lemma range_FtB {b : ℕ × (atl D Wf).𝒜} (hb : b ∈ GnB D Wf Pc hlq Bq) :
    LinearMap.range (FtB D Wf GD Pc hlq Bq hp1 b).mulVecLin =
      dtL D Wf Pc.D (DmL Pc.D lq hlq Bq) b :=
  (planeX_eq_labFrame (atlB D Wf GD Pc hlq Bq hp1) (a := (b.1, trL (I := I) b.2))
    (cmpl_atlB.2 hb.1)).symm.trans (planeX_atlB (GD := GD) (hp1 := hp1) hb.1 hb.2)

/-- the second row of a genuine label is the same in the two atlases -/
lemma labRow_atlB {b : ℕ × (atl D Wf).𝒜} (hb : b ∈ GnB D Wf Pc hlq Bq) :
    labRow I.G (atlB D Wf GD Pc hlq Bq hp1) (b.1, trL (I := I) b.2) = labRow I.G (atl D Wf) b := by
  refine I.G.comp_fiber _ _ ?_
  have h1 : (atl D Wf).cmp b.2 ∈ I.G.completeC := hb.1.1
  have h2 := (atlB D Wf GD Pc hlq Bq hp1).comp_plaqueEv
    (y := (trL (I := I) b.2, (0 : Fin (p + 1) → ℝ))) (cmpl_atlB.2 hb.1)
  have h3 := (atl D Wf).comp_plaqueEv (y := (b.2, (0 : Fin p → ℝ))) h1
  exact h2.trans ((cmp_atlB hb.1).trans h3.symm)

/-- **the first row of the corrected partner at a row** (tex 4247-4252; the partner at a row):
`b, b'` the labels of the pair, `t` the coordinate of the source in the enlarged section, `Pg` the
objects of the pair, `L` the graph map `h₀ = H + Δ`, `v₀` the solution of the equation of the paper
-/
theorem row_partner {K : DiscreteConstants} (hd : K.d = I.G.V.dV) {b b' : ℕ × (atl D Wf).𝒜}
    (H : LabGeo D Wf Pc.D (DmL Pc.D lq hlq Bq) top b) (hp : p = dw + 1)
    (hiso : ∀ v ∈ I.G.V.K, ∀ w ∈ I.G.V.K, relP I.G.V v ⬝ᵥ relP I.G.V w = v ⬝ᵥ w)
    (hb : b ∈ GnB D Wf Pc hlq Bq) (hb' : b' ∈ GnB D Wf Pc hlq Bq) {j : ℕ} {t : Fin (p + 1) → ℝ}
    (hs : CorrAt D Wf GD Pc hlq Bq hp1 j b b' t) {r : ℕ} (Pg : PairGeo K.d r)
    (hΩ : Pg.Ω = omCLM (omK I.G hd))
    (hDp : Pg.Dp = colS (mixFt I.G (atl D Wf) hd
      (mvU I (atl D Wf) D.lbl Pc.D (DmL Pc.D lq hlq Bq) hd) b))
    (hQf : Pg.Qf = QL D Wf Pc.D (DmL Pc.D lq hlq Bq) hd b)
    (hy : Pg.y = toEn I.G hd (labRow I.G (atl D Wf) b)) {T : En K.d ≃L[ℝ] En K.d}
    (hT : ∀ v, T (toEn I.G hd v) = toEn I.G hd (I.G.ρ (gB I.G j
      (evB D Wf Pc.D (DmL Pc.D lq hlq Bq) b t))⁻¹ v))
    (hc : IsCompl Pg.Dp Pg.Npl) {L : En K.d →L[ℝ] En K.d} (hL : ∀ u ∈ Pg.Dp, L u ∈ Pg.Npl)
    (hLg : ∀ u ∈ Pg.Dp, u + L u ∈ colS (mixFt I.G (atl D Wf) hd
      (mvU I (atl D Wf) D.lbl Pc.D (DmL Pc.D lq hlq Bq) hd) b'))
    {v₀ : En K.d} (hv : v₀ = T.symm (Pg.PY T (T (L (projAlong Pg.Dp Pg.Npl
      (toEn I.G hd (I.G.dev (evB D Wf Pc.D (DmL Pc.D lq hlq Bq) b t)).1 + v₀)))))) :
    toEn I.G hd (I.G.dev (evB D Wf Pc.D (DmL Pc.D lq hlq Bq) b'
      (PhiP D Wf GD Pc hlq Bq hp1 j b b' t))).1 =
      (Pg.Ω (toEn I.G hd (I.G.dev (evB D Wf Pc.D (DmL Pc.D lq hlq Bq) b t)).1 + v₀)
        (toEn I.G hd (labRow I.G (atl D Wf) b')))⁻¹ •
        (toEn I.G hd (I.G.dev (evB D Wf Pc.D (DmL Pc.D lq hlq Bq) b t)).1 + v₀) := by
  have hF := range_FtB (GD := GD) (hp1 := hp1) hb
  have hF' := range_FtB (GD := GD) (hp1 := hp1) hb'
  have e1 : ∀ t, (atlB D Wf GD Pc hlq Bq hp1).plaqueEv (trL (I := I) b.2, t) =
      evB D Wf Pc.D (DmL Pc.D lq hlq Bq) b t := fun t => ev_atlB hb.1 t
  have e2 : ∀ t, (atlB D Wf GD Pc hlq Bq hp1).plaqueEv (trL (I := I) b'.2, t) =
      evB D Wf Pc.D (DmL Pc.D lq hlq Bq) b' t := fun t => ev_atlB hb'.1 t
  have hr1 : rowX (atlB D Wf GD Pc hlq Bq hp1) (trL (I := I) b.2) t =
      (I.G.dev (evB D Wf Pc.D (DmL Pc.D lq hlq Bq) b t)).1 := by rw [← e1]; rfl
  have hr2 : rowX (atlB D Wf GD Pc hlq Bq hp1) (trL (I := I) b'.2)
      (PhiP D Wf GD Pc hlq Bq hp1 j b b' t) = (I.G.dev (evB D Wf Pc.D (DmL Pc.D lq hlq Bq) b'
        (PhiP D Wf GD Pc hlq Bq hp1 j b b' t))).1 := by rw [← e2]; rfl
  rw [← hr1] at hv
  rw [← hr1, ← hr2, ← labRow_atlB (GD := GD) (hp1 := hp1) hb']
  refine partner_of_sol (P := atlB D Wf GD Pc hlq Bq hp1) (a := (b.1, trL (I := I) b.2))
    (a' := (b'.1, trL (I := I) b'.2)) hd (cmpl_atlB.2 hb.1) Pg hΩ ?_ ?_ ?_ hs.graph hs.sol ?_ hc hL
    ?_ hv
  · rw [hDp, colS_mixFt hd]; exact congrArg _ hF.symm
  · rw [hy, labRow_atlB hb]
  · intro q
    rw [hQf]; exact mem_QL_iff hd H hp hb.1.1 hiso hF q
  · intro v
    rw [hT, e1]
  · intro u hu
    obtain ⟨e, he, h1⟩ := mem_colS_mixFt.1 (hLg u hu)
    exact ⟨e, hF' ▸ he, h1.symm⟩

end Row

end Sat17Com
end RationalBilliards
