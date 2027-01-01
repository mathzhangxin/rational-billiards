/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec10_Mixed.PartnerFirstRowAtRow

/-!
# The first row of the corrected partner, for the objects of a pair of labels of a stage

Paper, tex 4153–4186 (the graph `h₀ = H + Δ` of `D̃'` over `D̃` along `𝒩_a ⊕ Q'`), 4247–4258.

* `graph_geo`: the graph map of a transverse pair takes `D̃` to `𝒩_a ⊕ Q'`, and `u + h₀ u ∈ D̃'`.
-/

open MeasureTheory Set Filter Matrix ProbabilityTheory
open scoped ENNReal NNReal MatrixGroups Topology

namespace RationalBilliards
namespace Sat17Mix

open MixedCase Dynamics Moduli Thm18 Sat14Com Sat10Len Sat16Com Sat10Mix Thm18.Cover
open Sat13Rel Sat15Com Sat9Mix StageMixRelV9 MixedForecast StratumMixed StageMixedV6 StageGraphObjs
open StageMixedV7 StageMixedV8 StageDiscV7 StageCodingV3 StageIncV3 DiscreteAssembly Sat14Mix
open StageGoodBlocks Sat11Mix GeomAtlas Sat10Inc Thm18.GeomCoords Thm18.StratumInputs Sat8Mix StageTestsV4 Sat15Mix

/-- **the graph map of a transverse pair** (tex 4157–4185) -/
theorem graph_geo {d k k₀ na nq : ℕ} {J : Matrix (Fin d) (Fin d) ℝ}
    {D0 : Matrix (Fin d) (Fin k₀) ℝ} {F F' : Matrix (Fin d) (Fin k) ℝ}
    {N : Matrix (Fin d) (Fin na) ℝ} {Z : Matrix (Fin d) (Fin nq) ℝ} {y pv z₀ : Fin d → ℝ} {dd α : ℝ}
    (hF : IsUnit (F.transpose * F).det) (htr : trM F F' N Z) (hd0 : dd ≠ 0) (hα : α ≠ 0)
    {u : En d} (hu : u ∈ colS F) :
    graphMap (geoOf J D0 F F' N Z y pv z₀ (dd * α)).H₀
      (mCLM (dd⁻¹ • graphMat F (gD F F' N Z))) α dd u ∈ colS (Matrix.fromCols N Z) ∧
    u + graphMap (geoOf J D0 F F' N Z y pv z₀ (dd * α)).H₀
      (mCLM (dd⁻¹ • graphMat F (gD F F' N Z))) α dd u ∈ colS F' := by
  obtain ⟨h1, h2, h3, h4⟩ := htr
  obtain ⟨c, rfl⟩ := mem_colS.1 hu
  have h5 := gInc_mem h1 h2 h3.sup_eq_top h4.disjoint c
  have hne : dd * α ≠ 0 := mul_ne_zero hd0 hα
  have e1 : graphMap (geoOf J D0 F F' N Z y pv z₀ (dd * α)).H₀
      (mCLM (dd⁻¹ • graphMat F (gD F F' N Z))) α dd =
      mCLM (graphMat F (gH F F' N Z)) + mCLM (graphMat F (gD F F' N Z)) := by
    rw [graphMap]
    change (dd * α) • mCLM ((dd * α)⁻¹ • _) + dd • mCLM (dd⁻¹ • _) = _
    rw [mCLM_smul, mCLM_smul, smul_smul, smul_smul, mul_inv_cancel₀ hne,
      mul_inv_cancel₀ hd0, one_smul, one_smul]
  have e2 : graphMap (geoOf J D0 F F' N Z y pv z₀ (dd * α)).H₀
      (mCLM (dd⁻¹ • graphMat F (gD F F' N Z))) α dd (WithLp.toLp 2 (F *ᵥ c)) =
        WithLp.toLp 2 (gInc F F' (Matrix.fromCols N Z) *ᵥ c) := by
    rw [e1]
    change mCLM _ _ + mCLM _ _ = _
    rw [mCLM_apply, mCLM_apply, WithLp.ofLp_toLp, graphMat_mulVec _ hF, graphMat_mulVec _ hF,
      ← WithLp.toLp_add, ← Matrix.add_mulVec, gH_add_gD]
  rw [e2]
  refine ⟨h5, mem_colS.2 ⟨(annM F (Matrix.fromCols N Z) * F')⁻¹ *ᵥ
    ((annM F (Matrix.fromCols N Z) * F) *ᵥ c), ?_⟩⟩
  have e3 : gInc F F' (Matrix.fromCols N Z) = F' * (annM F (Matrix.fromCols N Z) * F')⁻¹ *
    (annM F (Matrix.fromCols N Z) * F) - F := rfl
  rw [← WithLp.toLp_add, e3, Matrix.sub_mulVec, add_sub_cancel, Matrix.mulVec_mulVec,
    Matrix.mulVec_mulVec, Matrix.mul_assoc]

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)}
  {𝔐 : SurfaceModel g κ A} {I : StratumInputs 𝔐 μ} {dw dq : ℕ}
  {lab : unitAreaLocus A → Measure (unitAreaLocus A)}
  {Wst : Measure (unitAreaLocus A) → I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)} {p : ℕ}
  {D : AtlasData I.G lab Wst p} {Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)}
  {GD : GeomData I} {Pc : CaseParam.PCoord I (Lbl I) dw dq}
  {lq : Lbl I → I.G.Cmp × (Fin I.G.V.dV → ℝ) → Fin dq → ℝ}
  {hlq : Measurable fun x : Lbl I × (I.G.Cmp × (Fin I.G.V.dV → ℝ)) => lq x.1 x.2}
  {Bq : Lbl I → Matrix (Fin dq) (Fin (dq - 1)) ℝ} {hp1 : p + 1 ≤ I.G.V.dV - 1} {top : Prop}

set_option maxHeartbeats 1000000 in
/-- **the first row of the corrected partner is `(x + v₀)/Ω(x + v₀, y')`** (tex 4247–4258), for the
objects of a pair of labels of a stage: `b, b'` the labels, `q` the marked earlier point of the source,
`t` its coordinate in the enlarged section -/
theorem partner_geo {K : DiscreteConstants} (hd : K.d = I.G.V.dV) {b b' : ℕ × (atl D Wf).𝒜}
    (H : LabGeo D Wf Pc.D (DmL Pc.D lq hlq Bq) top b) (hp : p = dw + 1)
    (hiso : ∀ v ∈ I.G.V.K, ∀ w ∈ I.G.V.K, relP I.G.V v ⬝ᵥ relP I.G.V w = v ⬝ᵥ w)
    (hb : b ∈ Sat17Com.GnB D Wf Pc hlq Bq) (hb' : b' ∈ Sat17Com.GnB D Wf Pc hlq Bq) {j : ℕ}
    {t : Fin (p + 1) → ℝ} (hs : Sat17Com.CorrAt D Wf GD Pc hlq Bq hp1 j b b' t) {q : I.G.Mt}
    (hq : evB D Wf Pc.D (DmL Pc.D lq hlq Bq) b t = q) {na : ℕ} {N : Matrix (Fin K.d) (Fin na) ℝ}
    {pv : Fin K.d → ℝ} {α : ℝ} (hα : α ≠ 0)
    (hF : IsUnit ((mixFt I.G (atl D Wf) hd (mvU I (atl D Wf) D.lbl Pc.D (DmL Pc.D lq hlq Bq) hd)
      b).transpose * mixFt I.G (atl D Wf) hd (mvU I (atl D Wf) D.lbl Pc.D (DmL Pc.D lq hlq Bq) hd)
        b).det)
    (htr : trM (mixFt I.G (atl D Wf) hd (mvU I (atl D Wf) D.lbl Pc.D (DmL Pc.D lq hlq Bq) hd) b)
      (mixFt I.G (atl D Wf) hd (mvU I (atl D Wf) D.lbl Pc.D (DmL Pc.D lq hlq Bq) hd) b') N
        (ZqF D Wf Pc.D (DmL Pc.D lq hlq Bq) hd b)) {T : En K.d ≃L[ℝ] En K.d}
    (hT : ∀ v, T (toEn I.G hd v) = toEn I.G hd (I.G.ρ (gB I.G j q)⁻¹ v)) {v₀ : En K.d}
    (Pg : PairGeo K.d K.d) (hPg : Pg = geoOf (omK I.G hd) (coneMatK I.G (atl D Wf) hd b)
      (mixFt I.G (atl D Wf) hd (mvU I (atl D Wf) D.lbl Pc.D (DmL Pc.D lq hlq Bq) hd) b)
      (mixFt I.G (atl D Wf) hd (mvU I (atl D Wf) D.lbl Pc.D (DmL Pc.D lq hlq Bq) hd) b') N
      (ZqF D Wf Pc.D (DmL Pc.D lq hlq Bq) hd b) (rowCast I.G hd (labRow I.G (atl D Wf) b)) pv
      (zL D Wf Pc.D (DmL Pc.D lq hlq Bq) hd b) (dj j * α)) (Δ₀ : En K.d →L[ℝ] En K.d)
    (hΔ : Δ₀ = mCLM ((dj j)⁻¹ • graphMat (mixFt I.G (atl D Wf) hd
      (mvU I (atl D Wf) D.lbl Pc.D (DmL Pc.D lq hlq Bq) hd) b) (gD (mixFt I.G (atl D Wf) hd
        (mvU I (atl D Wf) D.lbl Pc.D (DmL Pc.D lq hlq Bq) hd) b) (mixFt I.G (atl D Wf) hd
        (mvU I (atl D Wf) D.lbl Pc.D (DmL Pc.D lq hlq Bq) hd) b') N
          (ZqF D Wf Pc.D (DmL Pc.D lq hlq Bq) hd b))))
    (hv : v₀ = T.symm (Pg.PY T (T (graphMap Pg.H₀ Δ₀ α (dj j) (projAlong Pg.Dp Pg.Npl
      (toEn I.G hd (I.G.dev q).1 + v₀)))))) :
    toEn I.G hd (I.G.dev (evB D Wf Pc.D (DmL Pc.D lq hlq Bq) b'
      (PhiP D Wf GD Pc hlq Bq hp1 j b b' t))).1 =
      (omCLM (omK I.G hd) (toEn I.G hd (I.G.dev q).1 + v₀)
        (toEn I.G hd (labRow I.G (atl D Wf) b')))⁻¹ • (toEn I.G hd (I.G.dev q).1 + v₀) := by
  subst hq
  have hd0 : dj j ≠ 0 := (Real.exp_pos _).ne'
  have hdp : Pg.Dp = colS (mixFt I.G (atl D Wf) hd
      (mvU I (atl D Wf) D.lbl Pc.D (DmL Pc.D lq hlq Bq) hd) b) := by rw [hPg]; rfl
  have hN : Pg.Npl = colS (Matrix.fromCols N (ZqF D Wf Pc.D (DmL Pc.D lq hlq Bq) hd b)) := by
    rw [hPg]; rfl
  have hΩ : Pg.Ω = omCLM (omK I.G hd) := by rw [hPg]; rfl
  have hy : Pg.y = toEn I.G hd (labRow I.G (atl D Wf) b) := by rw [hPg]; rfl
  have hQ : Pg.Qf = QL D Wf Pc.D (DmL Pc.D lq hlq Bq) hd b := by
    rw [hPg]; exact (QL_eq D Wf Pc.D (DmL Pc.D lq hlq Bq) hd b).symm
  have hG : ∀ u ∈ colS (mixFt I.G (atl D Wf) hd
      (mvU I (atl D Wf) D.lbl Pc.D (DmL Pc.D lq hlq Bq) hd) b),
      graphMap Pg.H₀ Δ₀ α (dj j) u ∈
        colS (Matrix.fromCols N (ZqF D Wf Pc.D (DmL Pc.D lq hlq Bq) hd b)) ∧
      u + graphMap Pg.H₀ Δ₀ α (dj j) u ∈ colS (mixFt I.G (atl D Wf) hd
        (mvU I (atl D Wf) D.lbl Pc.D (DmL Pc.D lq hlq Bq) hd) b') := fun u hu => by
    rw [hPg, hΔ]; exact graph_geo hF htr hd0 hα hu
  have hc : IsCompl Pg.Dp Pg.Npl := by rw [hdp, hN]; exact htr.2.2.1
  clear hPg hΔ
  have key := Sat17Com.row_partner hd H hp hiso hb hb' hs Pg hΩ hdp hQ hy hT hc
    (L := graphMap Pg.H₀ Δ₀ α (dj j)) (fun u hu => by rw [hN]; exact (hG u (hdp ▸ hu)).1)
    (fun u hu => (hG u (hdp ▸ hu)).2) hv
  rw [hΩ] at key
  exact key

end Sat17Mix
end RationalBilliards
