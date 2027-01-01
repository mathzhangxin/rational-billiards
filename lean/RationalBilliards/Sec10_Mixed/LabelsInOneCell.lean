/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec09_Counting.IncrementsOfMessageCode
import RationalBilliards.Sec10_Mixed.EnlargedAtlases

/-!
# Two enlarged labels in one matching cell

Paper, tex 4111–4132, 4170–4186.

* `planeX_eq_coneV`, `planeX_atlB`: the plane of an enlarged section is `D̃` (`Sat14Mix.dtL`);
* `near_of_lcode`: two labels in one cell of the matching rule: every vector of `D̃'` is within
  `d (c_z e^{-j} |α| + c_t e^{-j})` of `D̃` and within `d c_z e^{-j} |α|` of `D̃ + Q'`;
* `GsL`: the labels with a genuine plane; `gsL_src`: the label of the cube of a good source is
  one.
-/

open MeasureTheory Set Filter Matrix
open scoped ENNReal NNReal MatrixGroups Topology

namespace RationalBilliards
namespace Sat16Com

open StageChartsV2 LabelMeas MixedCase Dynamics Moduli StratumCharts StageCodingV3 StratumDisc
  StratumDisc2 Thm18 Thm18.StratumInputs PatchCharts Sat9Mix Sat10Mix Sat11Mix Sat14Mix Sat10Inc
  GeomAtlas GeomCoords CoordData GeomCharts Sat10Inc.EnlIn Sat15Com Sat15Mix StageIncV3
  DiscreteAssembly MixedAssembly Sat11Com Sat15Disc Sat10Len StageMixedV6 StageMixedV7
  StageMixedV8 StageGraphObjs CaseQFree StageDiscV7 NearTwoMesh Disc38AbsTest

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ} [hS : IsAbelianStratum g κ A]
  {𝔐 : SurfaceModel g κ A} {μ : Measure (unitAreaLocus A)} {I : StratumInputs 𝔐 μ} {dw dq : ℕ}
  {lab : unitAreaLocus A → Measure (unitAreaLocus A)}
  {Wst : Measure (unitAreaLocus A) → I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)} {p : ℕ}

/-- the plane spanned by the first rows of a plaque is the range of its chart -/
theorem planeX_eq_coneV {G : Cover (g := g) (κ := κ) μ}
    {Wf : G.Cmp → Submodule ℝ (Fin (G.V.dV - 1) → ℝ)} {q : ℕ} (P : PlaqueAtlas G Wf q) {a : P.𝒜}
    (ha : P.cmp a ∈ G.completeC) : planeX P a = LinearMap.range (coneV G P a) := by
  have h1 : ∀ z, rowX P a z = coneV G P a (cone1 z) := fun z => dev_plaqueEv_fst G P ha z
  refine le_antisymm (Submodule.span_le.2 ?_) ?_
  · rintro _ ⟨z, rfl⟩; exact ⟨_, (h1 z).symm⟩
  · rw [Sat13Rel.range_coneV_eq P a 0]
    have hm : ∀ z, rowX P a z ∈ planeX P a := fun z => Submodule.subset_span ⟨z, rfl⟩
    refine sup_le ?_ ?_
    · rw [Submodule.span_singleton_le_iff_mem, ← h1]; exact hm 0
    · rintro _ ⟨_, ⟨z, rfl⟩, rfl⟩
      have h2 := rowX_affine ha z
      have h3 : (cmpData G (P.cmp a)).2.2 (P.Lsec a z) = rowX P a z - rowX P a 0 := by
        rw [h2, Sat13Rel.cmpData_eq_secι ha]; abel
      show (cmpData G (P.cmp a)).2.2 (P.Lsec a z) ∈ _
      rw [h3]; exact Submodule.sub_mem _ (hm z) (hm 0)

section Plane

variable {D : AtlasData I.G lab Wst p} {Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)}
  {GD : GeomData I} {Pc : CaseParam.PCoord I (Lbl I) dw dq}
  {lq : Lbl I → I.G.Cmp × (Fin I.G.V.dV → ℝ) → Fin dq → ℝ}
  {hlq : Measurable fun x : Lbl I × (I.G.Cmp × (Fin I.G.V.dV → ℝ)) => lq x.1 x.2}
  {Bq : Lbl I → Matrix (Fin dq) (Fin (dq - 1)) ℝ} {hp1 : p + 1 ≤ I.G.V.dV - 1}

/-- **the plane of the enlarged section of a label is `D̃`** (tex 4117) -/
theorem planeX_atlB {b : Code I.G} (hb : b ∈ GsB D Wf Pc hlq Bq)
    (hv : secMat I (D.cmpOf b) *ᵥ eB D Wf Pc.D (DmL Pc.D lq hlq Bq) (0, b) =
      vecU I (atl D Wf) D.lbl Pc.D (DmL Pc.D lq hlq Bq) (0, b)) :
    planeX (atlB D Wf GD Pc hlq Bq hp1) (trL (I := I) b) =
      dtL D Wf Pc.D (DmL Pc.D lq hlq Bq) (0, b) := by
  have hc : D.cmpOf b ∈ I.G.completeC := hb.1
  have hc' : (atl D Wf).cmp b ∈ I.G.completeC := hc
  rw [secMat_mulVec hc] at hv
  have h1 : ∀ t : Fin (p + 1) → ℝ, rowX (atlB D Wf GD Pc hlq Bq hp1) (trL (I := I) b) t =
      rowX (atl D Wf) b (fun k => t k.castSucc) +
        t (Fin.last p) • vecU I (atl D Wf) D.lbl Pc.D (DmL Pc.D lq hlq Bq) (0, b) := fun t => by
    have e1 : rowX (atlB D Wf GD Pc hlq Bq hp1) (trL (I := I) b) t =
        (I.G.dev (evB D Wf Pc.D (DmL Pc.D lq hlq Bq) (0, b) t)).1 := by
      rw [← ev_atlB (GD := GD) (hp1 := hp1) hb]; rfl
    have e2 : rowX (atl D Wf) b (fun k => t k.castSucc) = (I.G.dev (I.G.Φ (D.cmpOf b)
        ((atl D Wf).w₀ b + (atl D Wf).Lsec b fun k => t k.castSucc))).1 := rfl
    rw [e1, e2, evB, (I.G.sec_spec hc).2.2.2, (I.G.sec_spec hc).2.2.2,
      map_add (I.G.secι _) _ (_ • _), map_smul, hv,
      ← add_assoc]
  rw [dtL, ← planeX_eq_coneV (atl D Wf) hc']
  refine le_antisymm (Submodule.span_le.2 ?_) (sup_le (Submodule.span_le.2 ?_) ?_)
  · rintro _ ⟨t, rfl⟩
    rw [h1]
    exact Submodule.add_mem_sup (Submodule.subset_span ⟨_, rfl⟩)
      (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))
  · rintro _ ⟨z, rfl⟩
    refine Submodule.subset_span ⟨Fin.snoc (α := fun _ => ℝ) z 0, ?_⟩
    rw [h1]; simp
  · rw [Submodule.span_singleton_le_iff_mem]
    have e : vecU I (atl D Wf) D.lbl Pc.D (DmL Pc.D lq hlq Bq) (0, b) =
        rowX (atlB D Wf GD Pc hlq Bq hp1) (trL (I := I) b) (Pi.single (Fin.last p) 1) -
          rowX (atlB D Wf GD Pc hlq Bq hp1) (trL (I := I) b) 0 := by
      rw [h1, h1]
      have e0 : (fun k : Fin p => (Pi.single (Fin.last p) (1 : ℝ) : Fin (p + 1) → ℝ)
          k.castSucc) = fun k => (0 : Fin (p + 1) → ℝ) k.castSucc := by
        funext k; simp [(Fin.castSucc_lt_last k).ne]
      rw [e0]; simp
    rw [e]
    exact Submodule.sub_mem _ (Submodule.subset_span ⟨_, rfl⟩) (Submodule.subset_span ⟨_, rfl⟩)

end Plane

section Cell

variable (D : AtlasData I.G lab Wst p) (Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ))
  (Pc : CaseParam.PCoord I (Lbl I) dw dq)
  {lq : Lbl I → I.G.Cmp × (Fin I.G.V.dV → ℝ) → Fin dq → ℝ}
  (hlq : Measurable fun x : Lbl I × (I.G.Cmp × (Fin I.G.V.dV → ℝ)) => lq x.1 x.2)
  (Bq : Lbl I → Matrix (Fin dq) (Fin (dq - 1)) ℝ)
  {K : DiscreteConstants} (hd : K.d = I.G.V.dV)

/-- the part `Q' = Q ⊖ ℝ z₀` of a label (tex 4155) -/
noncomputable def QpL (a : ℕ × (atl D Wf).𝒜) : Submodule ℝ (Fin I.G.V.dV → ℝ) :=
  LinearMap.range (QpM (DmL Pc.D lq hlq Bq (D.lbl a.2)) (secC D Wf Pc.D a).2).mulVecLin

/-- **the labels with a genuine plane** (D): the frames of `D̃` and of `D̃ + Q'` are independent,
and the direction of the enlarged section is `v̂ + z₀` -/
def GsL : Set (ℕ × ELab I p) :=
  {a | a ∈ GenE D Wf Pc.D (DmL Pc.D lq hlq Bq) ∧
    secMat I (D.cmpOf (alC (D := D) a.2)) *ᵥ
        eB D Wf Pc.D (DmL Pc.D lq hlq Bq) (0, alC (D := D) a.2) =
      vecU I (atl D Wf) D.lbl Pc.D (DmL Pc.D lq hlq Bq) (0, alC (D := D) a.2) ∧
    IsUnit ((Ft hd D Wf Pc.D (DmL Pc.D lq hlq Bq) (a.1, alC (D := D) a.2)).transpose *
      Ft hd D Wf Pc.D (DmL Pc.D lq hlq Bq) (a.1, alC (D := D) a.2)).det ∧
    IsUnit ((FZ hd D Wf Pc.D (DmL Pc.D lq hlq Bq) (a.1, alC (D := D) a.2)).transpose *
      FZ hd D Wf Pc.D (DmL Pc.D lq hlq Bq) (a.1, alC (D := D) a.2)).det}

variable {D Wf Pc hlq Bq hd}

lemma mem_colS_Ft {a : ℕ × (atl D Wf).𝒜} {v : Fin I.G.V.dV → ℝ} :
    toEn I.G hd v ∈ colS (Ft hd D Wf Pc.D (DmL Pc.D lq hlq Bq) a) ↔
      v ∈ dtL D Wf Pc.D (DmL Pc.D lq hlq Bq) a := by
  rw [Ft, colS_mixFt hd]
  exact ⟨fun ⟨w, hw, h⟩ => (toEn I.G hd).injective h ▸ hw, fun h => ⟨v, h, rfl⟩⟩

lemma colS_ZqF (a : ℕ × (atl D Wf).𝒜) :
    colS (ZqF D Wf Pc.D (DmL Pc.D lq hlq Bq) hd a) =
      (QpL D Wf Pc hlq Bq a).map (toEn I.G hd).toLinearMap := by
  ext v
  rw [mem_colS, Submodule.mem_map]
  constructor
  · rintro ⟨c, rfl⟩; exact ⟨_, ⟨c, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨c, rfl⟩, rfl⟩; exact ⟨c, rfl⟩

lemma mem_colS_FZ {a : ℕ × (atl D Wf).𝒜} {v : Fin I.G.V.dV → ℝ} :
    toEn I.G hd v ∈ colS (FZ hd D Wf Pc.D (DmL Pc.D lq hlq Bq) a) ↔
      v ∈ dtL D Wf Pc.D (DmL Pc.D lq hlq Bq) a ⊔ QpL D Wf Pc hlq Bq a := by
  rw [FZ, colS_fromCols, colS_ZqF, Ft, colS_mixFt hd, ← Submodule.map_sup]
  exact ⟨fun ⟨w, hw, h⟩ => (toEn I.G hd).injective h ▸ hw, fun h => ⟨v, h, rfl⟩⟩

/-- a frame with an invertible Gram matrix is independent -/
lemma inj_of_gram {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ℕ} {F : Matrix (Fin d) ι ℝ}
    (h : IsUnit (F.transpose * F).det) : Function.Injective F.mulVec := fun u v huv => by
  have h1 : (F.transpose * F) *ᵥ u = (F.transpose * F) *ᵥ v := by
    rw [← mulVec_mulVec, ← mulVec_mulVec]; exact congrArg _ huv
  exact (Matrix.mulVec_injective_iff_isUnit.2 ((Matrix.isUnit_iff_isUnit_det _).2 h)) h1

/-- the distance to a plane from close projectors -/
lemma dist_of_projM {ι : Type*} [Fintype ι] [DecidableEq ι] {F F' : Matrix (Fin K.d) ι ℝ}
    {U U' : Submodule ℝ (Fin I.G.V.dV → ℝ)}
    (hU : ∀ v, toEn I.G hd v ∈ colS F ↔ v ∈ U) (hU' : ∀ v, toEn I.G hd v ∈ colS F' ↔ v ∈ U')
    (hF' : IsUnit (F'.transpose * F').det) {s : ℝ}
    (h : ∀ v, eucl (projM F *ᵥ v - projM F' *ᵥ v) ≤ s * eucl v) :
    ∀ v ∈ U', distTo U v ≤ s * eucl v := by
  intro v hv
  obtain ⟨c, hc⟩ := mem_colS.1 ((hU' v).2 hv)
  have hc' : rowCast I.G hd v = F' *ᵥ c := by
    exact congrArg WithLp.ofLp hc
  have h1 := h (rowCast I.G hd v)
  have h2 : projM F' *ᵥ rowCast I.G hd v = rowCast I.G hd v := by
    rw [hc', projM_frame hF']
  rw [h2, eucl_rowCast7] at h1
  -- the vector of `U`
  set e := (toEn I.G hd).symm (WithLp.toLp 2 (projM F *ᵥ rowCast I.G hd v)) with he
  have he1 : rowCast I.G hd e = projM F *ᵥ rowCast I.G hd v := by
    have h3 := (toEn I.G hd).apply_symm_apply (WithLp.toLp 2 (projM F *ᵥ rowCast I.G hd v))
    exact congrArg WithLp.ofLp h3
  have heU : e ∈ U := by
    rw [← hU, he, LinearEquiv.apply_symm_apply, mem_colS]
    exact ⟨(F.transpose * F)⁻¹ *ᵥ (F.transpose *ᵥ rowCast I.G hd v), by
      rw [projM, ← mulVec_mulVec, ← mulVec_mulVec]⟩
  refine (distTo_le _ _ heU).trans (le_trans (le_of_eq ?_) h1)
  rw [← he1, ← eucl_rowCast7 I.G hd (v - e), rowCast_subD, eucl_eq_norm, eucl_eq_norm,
    WithLp.toLp_sub, WithLp.toLp_sub, norm_sub_rev]

/-- **two labels in one cell of the matching rule** (tex 4170–4186): the distances of `D̃'` to `D̃`
and to `D̃ + Q'` -/
theorem near_of_lcode {UseFr : Prop} {ρb cz ct : ℝ} (hcz : 0 < cz) (hct : 0 < ct)
    {a a' : ℕ × (atl D Wf).𝒜}
    (g1 : IsUnit ((Ft hd D Wf Pc.D (DmL Pc.D lq hlq Bq) a').transpose *
      Ft hd D Wf Pc.D (DmL Pc.D lq hlq Bq) a').det)
    (g2 : IsUnit ((FZ hd D Wf Pc.D (DmL Pc.D lq hlq Bq) a').transpose *
      FZ hd D Wf Pc.D (DmL Pc.D lq hlq Bq) a').det)
    (hα : ofC D Wf Pc.D (αS Pc lq a.1) a ≠ 0)
    (h : lcE D Wf Pc hlq Bq hd UseFr ρb cz ct a' = lcE D Wf Pc hlq Bq hd UseFr ρb cz ct a) :
    (∀ v ∈ dtL D Wf Pc.D (DmL Pc.D lq hlq Bq) a', distTo (dtL D Wf Pc.D (DmL Pc.D lq hlq Bq) a) v ≤
      K.d * (cz * Real.exp (-(a.1 : ℝ)) * |ofC D Wf Pc.D (αS Pc lq a.1) a| +
        ct * Real.exp (-(a.1 : ℝ))) * eucl v) ∧
    ∀ v ∈ dtL D Wf Pc.D (DmL Pc.D lq hlq Bq) a',
      distTo (dtL D Wf Pc.D (DmL Pc.D lq hlq Bq) a ⊔ QpL D Wf Pc hlq Bq a) v ≤
        K.d * (cz * Real.exp (-(a.1 : ℝ)) * |ofC D Wf Pc.D (αS Pc lq a.1) a|) * eucl v := by
  set C : CellDat (atl D Wf).𝒜 p K.d :=
    mixDat D Wf Pc.D (DmL Pc.D lq hlq Bq) hd (fun _ => 0) (αS Pc lq) UseFr ρb cz ct with hC
  have h : C.lcode a' = C.lcode a := h
  have key : ∀ v ∈ dtL D Wf Pc.D (DmL Pc.D lq hlq Bq) a',
      distTo (dtL D Wf Pc.D (DmL Pc.D lq hlq Bq) a ⊔ QpL D Wf Pc hlq Bq a) v ≤
        K.d * (cz * Real.exp (-(a.1 : ℝ)) * |ofC D Wf Pc.D (αS Pc lq a.1) a|) * eucl v := by
    have hs : ∀ v ∈ dtL D Wf Pc.D (DmL Pc.D lq hlq Bq) a' ⊔ QpL D Wf Pc hlq Bq a',
        distTo (dtL D Wf Pc.D (DmL Pc.D lq hlq Bq) a ⊔ QpL D Wf Pc hlq Bq a) v ≤
          K.d * (cz * Real.exp (-(a.1 : ℝ)) * |ofC D Wf Pc.D (αS Pc lq a.1) a|) * eucl v := by
      refine dist_of_projM (hd := hd) (fun v => mem_colS_FZ) (fun v => mem_colS_FZ) g2 fun v => ?_
      have hj : a'.1 = a.1 := congrArg (fun x => x.1.1) h
      have hsg : sgnBin (C.al a') = sgnBin (C.al a) := congrArg (fun x => x.1.2.1) h
      have hmb : C.mb a' = C.mb a := by rw [CellDat.mb, CellDat.mb, hj, hsg]
      have hmb0 : 0 < C.mb a := mul_pos (mul_pos hcz (Real.exp_pos _)) (Real.exp_pos _)
      have hmb1 : C.mb a ≤ cz * Real.exp (-(a.1 : ℝ)) * |C.al a| := by
        refine mul_le_mul_of_nonneg_left ?_ (mul_pos hcz (Real.exp_pos _)).le
        calc Real.exp ((sgnBin (C.al a)).1 : ℝ) ≤ Real.exp (Real.log |C.al a|) :=
              Real.exp_le_exp.2 (Int.floor_le _)
          _ = _ := Real.exp_log (abs_pos.2 hα)
      have hc2 : bin (C.mb a') (C.Zb a') = bin (C.mb a) (C.Zb a) := congrArg (fun x => x.2.1) h
      rw [hmb] at hc2
      refine eucl_sub_le_of_entries (fun r c => ?_) v
      have h1 := abs_sub_le_of_bin hmb0 hc2 (finProdFinEquiv (r, c))
      have hrc : finProdFinEquiv.symm (finProdFinEquiv (r, c)) = (r, c) :=
        finProdFinEquiv.symm_apply_apply _
      have e : ∀ a, C.Zb a (finProdFinEquiv (r, c)) =
          projM (FZ hd D Wf Pc.D (DmL Pc.D lq hlq Bq) a) r c := fun a => by
        show projM _ (finProdFinEquiv.symm (finProdFinEquiv (r, c))).1
          (finProdFinEquiv.symm (finProdFinEquiv (r, c))).2 = _
        rw [hrc]
      rw [e, e, abs_sub_comm] at h1
      exact h1.trans hmb1
    exact fun v hv => hs v (Submodule.mem_sup_left hv)
  refine ⟨?_, key⟩
  have hct1 : 0 < ct * Real.exp (-(a.1 : ℝ)) := mul_pos hct (Real.exp_pos _)
  have hcz1 : 0 ≤ cz * Real.exp (-(a.1 : ℝ)) * |ofC D Wf Pc.D (αS Pc lq a.1) a| := by positivity
  by_cases hq : dq - 1 = 0
  · -- `Q' = 0`: one mesh
    intro v hv
    have h0 : QpL D Wf Pc hlq Bq a = ⊥ := by
      refine (Submodule.eq_bot_iff _).2 ?_
      rintro _ ⟨c, rfl⟩
      have : c = 0 := by funext k; exact absurd k.2 (by omega)
      rw [this, map_zero]
    have h1 := key v hv
    rw [h0, sup_bot_eq] at h1
    refine h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_
      (Nat.cast_nonneg _)) (eucl_nonneg _))
    exact le_add_of_nonneg_right hct1.le
  · refine dist_of_projM (hd := hd) (fun v => mem_colS_Ft) (fun v => mem_colS_Ft) g1 fun v => ?_
    have hj : a'.1 = a.1 := congrArg (fun x => x.1.1) h
    have hmt : C.mt a' = C.mt a := by rw [CellDat.mt, CellDat.mt, hj]
    have hq1 : C.q = true := by simpa [hC, mixDat] using hq
    have hc3 : (if C.q then bin (C.mt a') (C.Zt a') else 0) =
      if C.q then bin (C.mt a) (C.Zt a) else 0 := congrArg (fun x => x.2.2) h
    rw [ite_eq_left hq1, ite_eq_left hq1, hmt] at hc3
    refine eucl_sub_le_of_entries (fun r c => ?_) v
    have h1 := abs_sub_le_of_bin (show 0 < C.mt a from hct1) hc3 (finProdFinEquiv (r, c))
    have hrc : finProdFinEquiv.symm (finProdFinEquiv (r, c)) = (r, c) :=
      finProdFinEquiv.symm_apply_apply _
    have e : ∀ a, C.Zt a (finProdFinEquiv (r, c)) =
        projM (Ft hd D Wf Pc.D (DmL Pc.D lq hlq Bq) a) r c := fun a => by
      show projM _ (finProdFinEquiv.symm (finProdFinEquiv (r, c))).1
        (finProdFinEquiv.symm (finProdFinEquiv (r, c))).2 = _
      rw [hrc]
    rw [e, e, abs_sub_comm] at h1
    exact h1.trans (le_add_of_nonneg_left hcz1)

/-! ### The labels of the cubes of the good sources -/

variable {GD : GeomData I} {hlab : Measurable lab} {top : Prop} {Lq : ℝ} {hLq : 0 < Lq}

/-- the facts at the plaque label of the cube of a good source -/
theorem labGeo_cube {j : ℕ} {ω : unitAreaLocus A}
    (h : ω ∈ SrcGood Pc.D (DmL Pc.D lq hlq Bq) top Wst lab j) (hp : p = dw + 1) :
    LabGeo D Wf Pc.D (DmL Pc.D lq hlq Bq) top
      (j, alC (D := D) ((RdE D GD hlab Pc hlq Bq hLq).r (secAtJ I.G j ω)).1) := by
  obtain ⟨h4, h5⟩ := labGeo_early (D := D) (Wf := Wf) h hp
  exact h4.of_secC ((sameEnl_src (Wf := Wf) h hp).secC_eq h4 hp h5)

/-- **the label of the cube of a good source is genuine** (tex 4111–4132) -/
theorem gsL_src {j : ℕ} {ω : unitAreaLocus A}
    (h : ω ∈ SrcGood Pc.D (DmL Pc.D lq hlq Bq) top Wst lab j) (hp : p = dw + 1) :
    ((j, ((RdE D GD hlab Pc hlq Bq hLq).r (secAtJ I.G j ω)).1) : ℕ × ELab I p) ∈
      GsL D Wf Pc hlq Bq hd := by
  have hG := genE_src (D := D) (Wf := Wf) (hme := measurable_eMix GD hlab Pc (DmL Pc.D lq hlq Bq)
    hlq) (hL := hLq) h hp
  obtain ⟨h4, h5⟩ := labGeo_early (D := D) (Wf := Wf) h hp
  have hL := labGeo_cube (D := D) (GD := GD) (hlab := hlab) (hLq := hLq) (Wf := Wf) h hp
  have hS := sameEnl_src (D := D) (Wf := Wf) (hme := measurable_eMix GD hlab Pc
    (DmL Pc.D lq hlq Bq) hlq) (hL := hLq) h hp
  have hsC := hS.secC_eq h4 hp h5
  set b : ℕ × (atl D Wf).𝒜 := (j, alC (D := D) ((RdE D GD hlab Pc hlq Bq hLq).r
    (secAtJ I.G j ω)).1) with hb
  have hcb : D.cmpOf b.2 ∈ I.G.completeC := by rw [show D.cmpOf b.2 = _ from hS.cmp]; exact h5
  have g1 : IsUnit ((Ft hd D Wf Pc.D (DmL Pc.D lq hlq Bq) b).transpose *
      Ft hd D Wf Pc.D (DmL Pc.D lq hlq Bq) b).det := hL.inj_mixFt hd hp hcb
  refine ⟨hG, ?_, g1, ?_⟩
  · have h1 : I.G.V.Ωf (vecU I (atl D Wf) D.lbl Pc.D (DmL Pc.D lq hlq Bq) (0, b.2))
        (I.G.secY (D.cmpOf b.2)) = 0 := by
      have h2 := MixGeo.mixU_y hL
      have h3 : (I.G.dev (lbase D Wf b)).2 = I.G.secY (D.cmpOf b.2) := by
        show (I.G.dev (I.G.Φ (D.cmpOf b.2) _)).2 = _
        rw [(I.G.sec_spec hcb).2.2.2]
      rw [h3] at h2
      exact h2
    exact secMat_secInv hcb h1
  · refine gram_unit (inj_of_finrank_colS ?_)
    have e1 : ZqF D Wf Pc.D (DmL Pc.D lq hlq Bq) hd b = ZqF D Wf Pc.D (DmL Pc.D lq hlq Bq) hd
        (PlaqueAtlasT.earlyPt (atl D Wf) j ω).1 := by
      have hsC' : secC D Wf Pc.D b = secC D Wf Pc.D (PlaqueAtlasT.earlyPt (atl D Wf) j ω).1 := hsC
      have hl : D.lbl b.2 = D.lbl (PlaqueAtlasT.earlyPt (atl D Wf) j ω).1.2 := hS.hlbl
      show (QpM (DmL Pc.D lq hlq Bq (D.lbl b.2)) (secC D Wf Pc.D b).2).submatrix _ id = _
      rw [hsC', hl]; rfl
    have e2 : colS (FZ hd D Wf Pc.D (DmL Pc.D lq hlq Bq) b) = colS (FZ hd D Wf Pc.D
        (DmL Pc.D lq hlq Bq) (PlaqueAtlasT.earlyPt (atl D Wf) j ω).1) := by
      rw [FZ, FZ, colS_fromCols, colS_fromCols, e1, Ft, Ft, colS_mixFt hd, colS_mixFt hd,
        show dtL D Wf Pc.D (DmL Pc.D lq hlq Bq) b = _ from hS.plane]
    rw [show colS (Matrix.fromCols (mixFt I.G (atl D Wf) hd _ b) _) = _ from e2]
    exact (finrank_colS (inj_of_gram (gram_FZ hd h hp))).ge

end Cell

end Sat16Com
end RationalBilliards
