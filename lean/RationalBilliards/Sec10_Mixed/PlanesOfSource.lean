/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec10_Mixed.PairSetting

/-!
# The planes `D̃`, `D̃ + Q'` of a source are those of its plaque label

Paper, tex 4117-4132, 4153-4161, 4281-4288.

The matching cells are functions of the plaque label, the successor estimates are about the planes
at the earlier point of the source.  At a good source they are the same:
`dtL_early`, `colS_Ft_early`, `colS_FZ_early`; `projCoord_colS`: the coordinates of a plane (the
entries of its projector) from a frame.
-/

open MeasureTheory Set Filter Matrix
open scoped ENNReal NNReal MatrixGroups Topology InnerProductSpace

namespace RationalBilliards
namespace Sat15Mix

open Dynamics Moduli Thm18 Thm18.StratumInputs LabelMeas Sat10Mix GeomCoords StageCodingV3
  StageIncV3
  Sat10Inc StratumCharts MixedCase Sat12Mix CaseQFree CoordData Sat11Mix GeomAtlas Sat8Rel Centered
  MixedCoset StageTestsV4 StageGoodBlocks StageDiscV7 StageGraphObjs Sat9Mix DiscreteAssembly
  StageMixedV6 StageMixRelV9 MixedForecast StageMixedV7 StageMixedV8 Sat14Mix

section Proj
variable {d : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- the orthogonal projection onto the column space of an independent frame is `projM` -/
theorem starProjection_colS {F : Matrix (Fin d) ι ℝ} (hF : IsUnit (F.transpose * F).det)
    (v : En d) : (colS F).starProjection v = WithLp.toLp 2 (projM F *ᵥ WithLp.ofLp v) := by
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero (projM_mem F _) fun w hw => ?_
  obtain ⟨c, rfl⟩ := mem_colS.1 hw
  have h1 := transpose_sub_projM hF (WithLp.ofLp v)
  rw [Matrix.sub_mulVec, Matrix.one_mulVec] at h1
  have h2 : v - WithLp.toLp 2 (projM F *ᵥ WithLp.ofLp v) =
      WithLp.toLp 2 (WithLp.ofLp v - projM F *ᵥ WithLp.ofLp v) := rfl
  rw [h2, inner_toLp_eq_dot, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, h1,
    zero_dotProduct]

/-- **the coordinates of a plane from an independent frame** (tex 3910-3911: smooth coordinates of
the planes) -/
theorem projCoord_colS {F : Matrix (Fin d) ι ℝ} (hF : IsUnit (F.transpose * F).det)
    {U : Submodule ℝ (Fin d → ℝ)} (hU : U.map (toE d).toLinearMap = colS F) (i : Fin (d * d)) :
    projCoord rfl U i = projM F (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2 := by
  show ((U.map (toE d).toLinearMap).starProjection (EuclideanSpace.single
    (finProdFinEquiv.symm i).2 1)) (finProdFinEquiv.symm i).1 = _
  have key : ∀ (V : Submodule ℝ (En d)) [V.HasOrthogonalProjection], V = colS F → ∀ v,
      V.starProjection v = WithLp.toLp 2 (projM F *ᵥ WithLp.ofLp v) := by
    rintro V _ rfl v; exact starProjection_colS hF v
  rw [key _ hU]
  show (projM F *ᵥ (Pi.single _ 1)) _ = _
  rw [Matrix.mulVec_single_one]; rfl

end Proj

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ} [hS : IsAbelianStratum g κ A]
  {𝔐 : SurfaceModel g κ A} {μ : Measure (unitAreaLocus A)} {I : StratumInputs 𝔐 μ} {dw dq : ℕ}
  {lab : unitAreaLocus A → Measure (unitAreaLocus A)}
  {Wst : Measure (unitAreaLocus A) → I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)} {p : ℕ}
  {D : AtlasData I.G lab Wst p} {Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)}
  {Dl : Lbl I → I.CoordData dw dq} {dq' : ℕ} {Dq : ∀ η, CDQ.CoordDataQ (Dl η) dq'} {top : Prop}

/-- **`D̃ + Q'` at a point**: the vectors of `K` orthogonal to `z₀` are `S + Q'` and `S ⊂ D̃` (tex
4103-4104, 4153-4155) -/
theorem PtGeo.dbAt_eq {q : I.G.Mt} (H : PtGeo Dl Dq top Wst lab q) :
    Sat13Mix.dbAt lab Dl Dq q = Sat13Mix.dtAt lab Dl Dq q ⊔ LinearMap.range
      (QpM (Dq (lab (I.G.pr q))) ((Dl (lab (I.G.pr q))).qc q)).mulVecLin := by
  set η := lab (I.G.pr q) with hη
  set c := (Dl η).qc q with hc
  set z := zU (Dq η) c with hz
  set v := qCov (Dq η) c with hv
  set r := Sat11Mix.relQ (Dq η) c with hr
  have hr0 : r ≠ 0 := H.rel
  have hdot : ∀ e : Fin dq → ℝ, r ⬝ᵥ ((Dl η).ιQ *ᵥ e) = v ⬝ᵥ e := fun e => by
    rw [hv, qCov, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
  have hv0 : v ≠ 0 := fun h => hr0 (dotProduct_self_eq_zero.1 (by
    have := hdot ((Dq η).lq c)
    rw [h, zero_dotProduct] at this
    exact this))
  have hzd : ∀ e : Fin dq → ℝ, z ⬝ᵥ ((Dl η).ιQ *ᵥ e) = unitS r * (v ⬝ᵥ e) := fun e => by
    rw [← hdot, hz, zU, smul_dotProduct, smul_eq_mul]
  refine le_antisymm (sup_le le_sup_left ?_) (sup_le le_sup_left ?_)
  · rintro w ⟨hwK, hw0⟩
    obtain ⟨s, hs, e, rfl⟩ := H.qS w hwK
    have h1 : z ⬝ᵥ s = 0 := MixGeo.zU_perp H c hs
    have h2 : v ⬝ᵥ e = 0 := by
      have h3 : z ⬝ᵥ (s + (Dl η).ιQ *ᵥ e) = 0 := hw0
      rw [dotProduct_add, h1, zero_add, hzd] at h3
      exact (mul_eq_zero.1 h3).resolve_left (unitS_pos _).ne'
    obtain ⟨u, hu⟩ := exists_perpF' hv0 h2
    refine Submodule.add_mem_sup (Submodule.mem_sup_left (Submodule.mem_sup_right (H.stab hs)))
      ⟨u, ?_⟩
    show QpM (Dq η) c *ᵥ u = _
    rw [QpM, ← Matrix.mulVec_mulVec]
    exact congrArg ((Dl η).ιQ *ᵥ ·) hu
  · rintro _ ⟨u, rfl⟩
    refine Submodule.mem_sup_right ⟨?_, ?_⟩
    · show QpM (Dq η) c *ᵥ u ∈ _
      rw [QpM, ← Matrix.mulVec_mulVec]; exact H.qK _
    · show z ⬝ᵥ (QpM (Dq η) c *ᵥ u) = 0
      rw [QpM, ← Matrix.mulVec_mulVec, hzd, perpF'_perp, mul_zero]

/-- the plaque label of a good source: ergodic label, larger coset, first row -/
theorem early_data {j : ℕ} {ω : unitAreaLocus A} (h : ω ∈ SrcGood Dl Dq top Wst lab j)
    (hp : p = dw + 1) :
    D.lbl (StageChartsV2.PlaqueAtlasT.earlyPt (atl D Wf) j ω).1.2 =
        lab (I.G.pr (secAtJ I.G j ω)) ∧
      (Dl (lab (I.G.pr (secAtJ I.G j ω)))).qc (lbase D Wf
        (StageChartsV2.PlaqueAtlasT.earlyPt (atl D Wf) j ω).1) =
        (Dl (lab (I.G.pr (secAtJ I.G j ω)))).qc (secAtJ I.G j ω) ∧
      (I.G.dev (secAtJ I.G j ω)).1 ∈ LinearMap.range (coneV I.G (atl D Wf)
        (StageChartsV2.PlaqueAtlasT.earlyPt (atl D Wf) j ω).1.2) := by
  have e := early_eq (D := D) (Wf := Wf) h.1
  refine ⟨by rw [e]; exact D.lbl_codeOf h.1.2, by rw [e]; exact qc_codeOf h.2.2.2.1 hp j, ?_⟩
  have h1 := (atl D Wf).plaqueEv_earlyPt h.1
  have h2 := dev_plaqueEv_fst I.G (P := atl D Wf)
    (a := ((atl D Wf).earlyPt j ω).1) (labGeo_early (D := D) (Wf := Wf) h hp).2
    ((atl D Wf).earlyPt j ω).2
  rw [Prod.mk.eta, h1] at h2
  exact ⟨_, h2.symm⟩

/-- **the plane `D̃` of the plaque label of a good source is the plane at its earlier point** (tex
4117-4124) -/
theorem dtL_early {j : ℕ} {ω : unitAreaLocus A} (h : ω ∈ SrcGood Dl Dq top Wst lab j)
    (hp : p = dw + 1) :
    dtL D Wf Dl Dq (StageChartsV2.PlaqueAtlasT.earlyPt (atl D Wf) j ω).1 =
      Sat13Mix.dtAt lab Dl Dq (secAtJ I.G j ω) := by
  obtain ⟨h1, h2, h3⟩ := early_data (D := D) (Wf := Wf) h hp
  obtain ⟨h4, h5⟩ := labGeo_early (D := D) (Wf := Wf) h hp
  set a := (StageChartsV2.PlaqueAtlasT.earlyPt (atl D Wf) j ω).1 with ha
  set q := secAtJ I.G j ω with hq
  have hcone := h4.range_cone hp h5
  have hv : vecU I (atl D Wf) D.lbl Dl Dq a = mixAt lab Dl Dq q := by
    show mixU (Dq (D.lbl _)) (lbase D Wf _) = mixU (Dq (lab _)) _
    rw [h1]; exact mixU_congr _ h2
  have hw : Mw (Dl (D.lbl a.2)) (lbase D Wf a) = planeAt lab Dl q := by
    show _ = Mw (Dl (lab _)) _
    rw [h1]; exact Mw_congr _ (congrArg Prod.fst h2)
  rw [hw] at hcone
  have hG : PtGeo Dl Dq top Wst lab q := h.2.2.2.1
  -- the first rows differ by a vector of `W`
  rw [hcone] at h3
  obtain ⟨x, hx, _, ⟨u, rfl⟩, hxu⟩ := Submodule.mem_sup.1 h3
  obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 hx
  have hrow : (I.G.dev (lbase D Wf a)).2 = (I.G.dev q).2 :=
    I.G.comp_fiber _ _ (congrArg Prod.fst h2)
  have hcb : I.G.comp (lbase D Wf a) ∈ I.G.completeC := by rw [comp_lbase h5]; exact h5
  have hWy : I.G.V.Ωf (planeAt lab Dl q *ᵥ u) (I.G.dev q).2 = 0 := MixGeo.Mw_y hG u
  have ht : t = 1 := by
    have h6 := congrArg (fun v => I.G.V.Ωf v (I.G.dev q).2) hxu
    have h7 := area_one hcb
    rw [hrow] at h7
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, h7,
      Matrix.mulVecLin_apply, hWy, area_one hG.hc, smul_eq_mul] at h6
    linarith
  rw [ht, one_smul] at hxu
  rw [dtL, hcone, hv, Sat13Mix.dtAt]
  congr 1
  refine le_antisymm (sup_le ((Submodule.span_singleton_le_iff_mem _ _).2 ?_) le_sup_right)
    (sup_le ((Submodule.span_singleton_le_iff_mem _ _).2 ?_) le_sup_right)
  · rw [eq_sub_of_add_eq hxu]
    exact Submodule.sub_mem _ (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _))
      (Submodule.mem_sup_right ⟨u, rfl⟩)
  · rw [← hxu]
    exact Submodule.add_mem_sup (Submodule.mem_span_singleton_self _) ⟨u, rfl⟩

section Frames
variable {K : DiscreteConstants} (hd : K.d = I.G.V.dV)

/-- the frame of `D̃` of a plaque label -/
noncomputable abbrev Ft (D : AtlasData I.G lab Wst p)
    (Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)) (Dl : Lbl I → I.CoordData dw dq)
    (Dq : ∀ η, CDQ.CoordDataQ (Dl η) dq') (a : ℕ × (atl D Wf).𝒜) :
    Matrix (Fin K.d) (Fin (p + 1 + 1)) ℝ :=
  mixFt I.G (atl D Wf) hd (mvU I (atl D Wf) D.lbl Dl Dq hd) a

/-- the frame of `D̃ + Q'` of a plaque label -/
noncomputable abbrev FZ (D : AtlasData I.G lab Wst p)
    (Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)) (Dl : Lbl I → I.CoordData dw dq)
    (Dq : ∀ η, CDQ.CoordDataQ (Dl η) dq') (a : ℕ × (atl D Wf).𝒜) :
    Matrix (Fin K.d) (Fin (p + 1 + 1) ⊕ Fin (dq - 1)) ℝ :=
  Matrix.fromCols (Ft hd D Wf Dl Dq a) (ZqF D Wf Dl Dq hd a)

lemma toE_rowCastL : (toE K.d).toLinearMap ∘ₗ (rowCastL I.G hd).toLinearMap =
    (toEn I.G hd).toLinearMap := by
  ext v i; rfl

/-- the column space of the frame of `Q'` of the label of a good source -/
theorem colS_ZqF_early {j : ℕ} {ω : unitAreaLocus A} (h : ω ∈ SrcGood Dl Dq top Wst lab j)
    (hp : p = dw + 1) :
    colS (ZqF D Wf Dl Dq hd (StageChartsV2.PlaqueAtlasT.earlyPt (atl D Wf) j ω).1) =
      (LinearMap.range (QpM (Dq (lab (I.G.pr (secAtJ I.G j ω))))
        ((Dl (lab (I.G.pr (secAtJ I.G j ω)))).qc (secAtJ I.G j ω))).mulVecLin).map
          (toEn I.G hd).toLinearMap := by
  obtain ⟨h1, h2, -⟩ := early_data (D := D) (Wf := Wf) h hp
  set a := (StageChartsV2.PlaqueAtlasT.earlyPt (atl D Wf) j ω).1 with ha
  have e : QpM (Dq (D.lbl a.2)) (secC D Wf Dl a).2 = QpM (Dq (lab (I.G.pr (secAtJ I.G j ω))))
      ((Dl (lab (I.G.pr (secAtJ I.G j ω)))).qc (secAtJ I.G j ω)) := by
    show QpM (Dq (D.lbl a.2)) ((Dl (D.lbl a.2)).qc (lbase D Wf a)) = _
    rw [h1, h2]
  rw [← e]
  ext v
  rw [mem_colS, Submodule.mem_map]
  constructor
  · rintro ⟨c, rfl⟩; exact ⟨_, ⟨c, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨c, rfl⟩, rfl⟩; exact ⟨c, rfl⟩

/-- **`D̃` from the label of a good source** -/
theorem colS_Ft_early {j : ℕ} {ω : unitAreaLocus A} (h : ω ∈ SrcGood Dl Dq top Wst lab j)
    (hp : p = dw + 1) :
    (Sat13Mix.dtS lab Dl Dq hd j ω).map (toE K.d).toLinearMap =
      colS (Ft hd D Wf Dl Dq (StageChartsV2.PlaqueAtlasT.earlyPt (atl D Wf) j ω).1) := by
  rw [Ft, colS_mixFt hd, dtL_early h hp, Sat13Mix.dtS, ← Submodule.map_comp, toE_rowCastL]

/-- **`D̃ + Q'` from the label of a good source** -/
theorem colS_FZ_early {j : ℕ} {ω : unitAreaLocus A} (h : ω ∈ SrcGood Dl Dq top Wst lab j)
    (hp : p = dw + 1) :
    (Sat13Mix.dbS lab Dl Dq hd j ω).map (toE K.d).toLinearMap =
      colS (FZ hd D Wf Dl Dq (StageChartsV2.PlaqueAtlasT.earlyPt (atl D Wf) j ω).1) := by
  rw [FZ, colS_fromCols, ← colS_Ft_early hd h hp, colS_ZqF_early hd h hp, Sat13Mix.dbS,
    PtGeo.dbAt_eq h.2.2.2.1, Submodule.map_sup, Submodule.map_sup, Sat13Mix.dtS,
    ← Submodule.map_comp, ← Submodule.map_comp, toE_rowCastL]

/-- the frame of `D̃` of a good source is independent -/
theorem gram_Ft {j : ℕ} {ω : unitAreaLocus A} (h : ω ∈ SrcGood Dl Dq top Wst lab j)
    (hp : p = dw + 1) : IsUnit ((Ft hd D Wf Dl Dq
      (StageChartsV2.PlaqueAtlasT.earlyPt (atl D Wf) j ω).1).transpose * Ft hd D Wf Dl Dq
      (StageChartsV2.PlaqueAtlasT.earlyPt (atl D Wf) j ω).1).det := by
  obtain ⟨h4, h5⟩ := labGeo_early (D := D) (Wf := Wf) h hp
  exact h4.inj_mixFt hd hp h5

/-- the frame of `D̃ + Q'` of a good source is independent (`dim (D̃ + Q') = dim D̃ + dim Q'`) -/
theorem gram_FZ {j : ℕ} {ω : unitAreaLocus A} (h : ω ∈ SrcGood Dl Dq top Wst lab j)
    (hp : p = dw + 1) : IsUnit ((FZ hd D Wf Dl Dq
      (StageChartsV2.PlaqueAtlasT.earlyPt (atl D Wf) j ω).1).transpose * FZ hd D Wf Dl Dq
      (StageChartsV2.PlaqueAtlasT.earlyPt (atl D Wf) j ω).1).det := by
  refine gram_unit ?_
  set F := FZ hd D Wf Dl Dq (StageChartsV2.PlaqueAtlasT.earlyPt (atl D Wf) j ω).1 with hF
  have h1 : Module.finrank ℝ (colS F) = dw + 3 + (dq - 1) := by
    rw [hF, ← colS_FZ_early hd h hp, LinearEquiv.finrank_map_eq, Sat13Mix.dbS,
      LinearEquiv.finrank_map_eq]
    exact h.2.2.2.1.finrank_dbAt
  have h3 : LinearMap.range F.mulVecLin =
      (colS F).map (WithLp.linearEquiv 2 ℝ (Fin K.d → ℝ)).toLinearMap := by
    ext v
    constructor
    · rintro ⟨c, rfl⟩
      exact ⟨_, mem_colS.2 ⟨c, rfl⟩, rfl⟩
    · rintro ⟨w, hw, rfl⟩
      obtain ⟨c, rfl⟩ := mem_colS.1 hw
      exact ⟨c, rfl⟩
  have h4 : Module.finrank ℝ (LinearMap.range F.mulVecLin) = dw + 3 + (dq - 1) := by
    rw [h3, LinearEquiv.finrank_map_eq]; exact h1
  have h5 := LinearMap.finrank_range_add_finrank_ker F.mulVecLin
  rw [h4, Module.finrank_fintype_fun_eq_card, Fintype.card_sum, Fintype.card_fin,
    Fintype.card_fin] at h5
  have h6 : LinearMap.ker F.mulVecLin = ⊥ := Submodule.finrank_eq_zero.1 (by omega)
  exact LinearMap.ker_eq_bot.1 h6

/-- **the recorded coordinates of `D̃`** at a good source: the projector of the frame of its label
-/
theorem projCoord_dtS {j : ℕ} {ω : unitAreaLocus A} (h : ω ∈ SrcGood Dl Dq top Wst lab j)
    (hp : p = dw + 1) (i : Fin (K.d * K.d)) :
    projCoord rfl (Sat13Mix.dtS lab Dl Dq hd j ω) i =
      projM (Ft hd D Wf Dl Dq (StageChartsV2.PlaqueAtlasT.earlyPt (atl D Wf) j ω).1)
        (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2 :=
  projCoord_colS (gram_Ft hd h hp) (colS_Ft_early hd h hp) i

/-- **the recorded coordinates of `D̃ + Q'`** at a good source -/
theorem projCoord_dbS {j : ℕ} {ω : unitAreaLocus A} (h : ω ∈ SrcGood Dl Dq top Wst lab j)
    (hp : p = dw + 1) (i : Fin (K.d * K.d)) :
    projCoord rfl (Sat13Mix.dbS lab Dl Dq hd j ω) i =
      projM (FZ hd D Wf Dl Dq (StageChartsV2.PlaqueAtlasT.earlyPt (atl D Wf) j ω).1)
        (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2 :=
  projCoord_colS (gram_FZ hd h hp) (colS_FZ_early hd h hp) i

end Frames

end Sat15Mix
end RationalBilliards
