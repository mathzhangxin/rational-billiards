/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec10_Mixed.FlagPlaneOfRow

/-!
# The plane `Ê_ℓ` of the rows of a pair of labels

Paper, tex 4096, 4100, 4283–4288 ("every displacement in the enlarged section annihilates the
positive flag through `ℓ+1`, by isotropy. Its lifted representatives therefore stay fixed").

* `flagLift` is the part of the canonical lift `Ê_{ℓ+1}` of the earlier point of a source over
  `F_ℓ`; it lies in the plane `W` (`flagLift_le`), has the absolute part `F_ℓ`
  (`map_flagLift`) and bounded slope (`flagLift_slope`);
* `UB_le`: **two sources over one enlarged section have the same plane `F_ℓ`**;
* `exists_Eh`: one plane `Ê_ℓ ⊂ D̃`, with bounded slope, for all rows of a pair of labels.
-/

open MeasureTheory Set Filter Matrix
open scoped ENNReal NNReal MatrixGroups Topology InnerProductSpace

namespace RationalBilliards
namespace Sat16Mix

open Dynamics Moduli Thm18 Thm18.StratumInputs LabelMeas Sat10Mix GeomCoords StageCodingV3
  Sat10Inc StratumCharts MixedCase Sat12Mix CaseQFree CoordData Sat11Mix GeomAtlas
  Sat8Rel Centered StratumDisc2 CD2 Cor59Alg Thm18.Cover Thm18.Cover.FlatBundle
  DiscreteAssembly Sat13Disc Sat14Mix Thm18.Sat9Len MixedForecast StageMixedV6 Sat9Mix Sat15Mix
  StageGraphObjs StageTestsV4 StageDiscV7 StageIncV3 StageGoodBlocks StageChartsV2

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ} [hS : IsAbelianStratum g κ A]
  {𝔐 : SurfaceModel g κ A} {μ : Measure (unitAreaLocus A)}
  {I : StratumInputs 𝔐 μ} {FI : FlatInputs I.G}
  {Fl : ∀ k, k ≤ I.G.V.N - 2 → FlatBundle FI 0 → bSub FI k} {l : ℕ} {hl : l + 2 ≤ I.G.V.N - 2}
  {dw dq dq' : ℕ} {lab : unitAreaLocus A → Measure (unitAreaLocus A)}
  {Dl : Lbl I → I.CoordData dw dq} {j : ℕ} {ω : unitAreaLocus A}

/-- the vectors of the canonical lift `Ê_k` over the plane `F_{k-1}`, at the point `y` -/
noncomputable def flagLift (I : StratumInputs 𝔐 μ) (FI : FlatInputs I.G)
    (Fl : ∀ k, k ≤ I.G.V.N - 2 → FlatBundle FI 0 → bSub FI k) (k : ℕ) (y : unitAreaLocus A) :
    Submodule ℝ (Fin I.G.V.dV → ℝ) :=
  LinearMap.range (I.ptLift FI Fl k (I.G.sec y)).mulVecLin ⊓ (UB I FI Fl (k - 1) y).comap I.G.V.absP

/-- the canonical lift in the harmonic frame -/
lemma ptLift_sec {k : ℕ} {y : unitAreaLocus A} (hy : y ∈ I.G.good) (c : Fin k → ℝ) :
    I.ptLift FI Fl k (I.G.sec y) *ᵥ c = Sat10Rel.frV I.G (I.G.sec y)
      (Fin.append (I.canonFrames FI Fl k y *ᵥ c)
        (I.G.relCocycle.lift y (I.canonFrames FI Fl k y) *ᵥ c)) := by
  have hpr : I.G.pr (I.G.sec y) = y := I.G.pr_sec y hy.2
  have hγ : I.G.repElt (I.G.sec y) = 1 :=
    I.G.repElt_unique (by rw [hpr]; exact hy) (by rw [hpr, one_smul])
  rw [Sat15Com.frV_sec' hy, Sat10Rel.frS_append, I.ptLift_mulVec, hγ, map_one, hpr]
  rfl

/-- **A vector over `F_{k-1}` in the plane `W`**: the canonical lift from `F_k` lies in
`W = S + ℝy + Ê_{k-1}`, since `W ⊂ S + ℝy + Ê_k` -/
theorem exists_flagLift {k : ℕ} (hy : SL2.aSL (-(j : ℝ)) • ω ∈ I.G.good)
    (R : RowFl I FI Fl k lab Dl j ω)
    (hW : LinearMap.range (planeAt lab Dl (secAtJ I.G j ω)).mulVecLin ≤
      I.relStab (lab (I.G.pr (secAtJ I.G j ω))) ⊔
        LinearMap.range (I.relPl FI Fl k (secAtJ I.G j ω)).mulVecLin)
    {u : Fin I.G.V.N → ℝ} (hu : u ∈ UB I FI Fl (k - 1) (SL2.aSL (-(j : ℝ)) • ω)) :
    ∃ c, I.G.V.absP (I.ptLift FI Fl k (I.G.sec (SL2.aSL (-(j : ℝ)) • ω)) *ᵥ c) = u ∧
      I.ptLift FI Fl k (I.G.sec (SL2.aSL (-(j : ℝ)) • ω)) *ᵥ c ∈
        LinearMap.range (planeAt lab Dl (secAtJ I.G j ω)).mulVecLin := by
  obtain ⟨w, hw⟩ := exists_W hy R hu
  obtain ⟨s, hs, _, ⟨c', rfl⟩, he⟩ := Submodule.mem_sup.1 (hW ⟨w, rfl⟩)
  rw [mulVecLin_apply, mulVecLin_apply] at he
  have hs0 : I.G.V.absP s = 0 := I.relStab_le_K _ hs
  set q := I.G.sec (SL2.aSL (-(j : ℝ)) • ω) with hq
  have hr : I.relPl FI Fl k (secAtJ I.G j ω) *ᵥ c' =
      I.ptLift FI Fl k q *ᵥ (fun i => c' i.castSucc) + c' (Fin.last k) • (I.G.dev q).2 := by
    show I.relPl FI Fl k q *ᵥ c' = _
    rw [relPl, CD2.snocCol_mulVec]
  set c : Fin k → ℝ := fun i => c' i.castSucc with hc
  set t := c' (Fin.last k) with ht
  have hL : I.G.V.absP (I.ptLift FI Fl k q *ᵥ c) =
      I.G.bframe q *ᵥ (I.canonFrames FI Fl k (SL2.aSL (-(j : ℝ)) • ω) *ᵥ c) :=
    absP_ptLift_sec hy hy.2 c
  have h1 : u = I.G.V.absP (I.ptLift FI Fl k q *ᵥ c) + t • I.G.V.absP (I.G.dev q).2 := by
    rw [← hw, ← he, map_add, hs0, zero_add, hr, map_add, map_smul]
  have hx := (UB_inB hu).1
  have harea : I.G.V.absP (I.G.dev q).1 ⬝ᵥ (I.G.V.J *ᵥ I.G.V.absP (I.G.dev q).2) = 1 :=
    I.G.dev_area _
  have h2 := (UB_inB ((mem_UB I FI Fl).2 ⟨c, rfl⟩ :
    _ ∈ UB I FI Fl k (SL2.aSL (-(j : ℝ)) • ω))).1
  rw [h1, mulVec_add, dotProduct_add, hL, h2, zero_add, mulVec_smul, dotProduct_smul, harea,
    smul_eq_mul, mul_one] at hx
  refine ⟨c, by rw [h1, hx, zero_smul, add_zero], ?_⟩
  have h3 : I.ptLift FI Fl k q *ᵥ c = planeAt lab Dl (secAtJ I.G j ω) *ᵥ w - s := by
    rw [← he, hr, hx, zero_smul, add_zero, add_sub_cancel_left]
  rw [h3]
  refine Submodule.sub_mem _ ⟨w, rfl⟩ ?_
  show s ∈ LinearMap.range (Mw (Dl (lab (I.G.pr (secAtJ I.G j ω)))) (secAtJ I.G j ω)).mulVecLin
  rw [R.eqW]
  exact Submodule.mem_sup_left hs

section Lift
variable {k : ℕ} (hy : SL2.aSL (-(j : ℝ)) • ω ∈ I.G.good)
    (R : RowFl I FI Fl k lab Dl j ω)
    (hW : LinearMap.range (planeAt lab Dl (secAtJ I.G j ω)).mulVecLin ≤
      I.relStab (lab (I.G.pr (secAtJ I.G j ω))) ⊔
        LinearMap.range (I.relPl FI Fl k (secAtJ I.G j ω)).mulVecLin)
include hy R hW

/-- the lifts over `F_{k-1}` are in the plane `W` -/
theorem flagLift_le (hk : k ≤ I.G.V.N - 2) : flagLift I FI Fl k (SL2.aSL (-(j : ℝ)) • ω) ≤
    LinearMap.range (planeAt lab Dl (secAtJ I.G j ω)).mulVecLin := by
  rintro _ ⟨⟨c', rfl⟩, hv⟩
  obtain ⟨c, h1, h2⟩ := exists_flagLift hy R hW hv
  have hpr : I.G.pr (I.G.sec (SL2.aSL (-(j : ℝ)) • ω)) ∈ I.G.good := by
    rw [I.G.pr_sec _ hy.2]; exact hy
  have h3 := I.absP_ptLift_indep FI Fl k hk hpr (c - c') 0 (by
    rw [zero_smul, add_zero, mulVec_sub, map_sub, h1]; exact sub_self _)
  rw [mulVecLin_apply, ← sub_eq_zero.1 h3.1]
  exact h2

/-- their absolute parts are the plane `F_{k-1}` -/
theorem map_flagLift : (flagLift I FI Fl k (SL2.aSL (-(j : ℝ)) • ω)).map I.G.V.absP =
    UB I FI Fl (k - 1) (SL2.aSL (-(j : ℝ)) • ω) := by
  refine le_antisymm ?_ fun u hu => ?_
  · rintro _ ⟨v, hv, rfl⟩; exact hv.2
  · obtain ⟨c, h1, -⟩ := exists_flagLift hy R hW hu
    exact ⟨_, ⟨⟨c, rfl⟩, by
      show I.G.V.absP _ ∈ UB I FI Fl (k - 1) (SL2.aSL (-(j : ℝ)) • ω)
      rw [mulVecLin_apply, h1]; exact hu⟩, h1⟩

omit R hW in
/-- **their slope is bounded** at a retained earlier point (tex 4138: "all lifted slopes are
bounded") -/
theorem flagLift_slope {C : ℝ} (L : LowAt I FI Fl k C (secAtJ I.G j ω)) {v : Fin I.G.V.dV → ℝ}
    (hv : v ∈ flagLift I FI Fl k (SL2.aSL (-(j : ℝ)) • ω)) {z : Fin I.G.V.dV → ℝ}
    (hz : z ∈ I.G.V.K) : eucl v ≤ C * (1 + C) * C * eucl (v + z) := by
  have hC := L.nonneg
  obtain ⟨⟨c, rfl⟩, -⟩ := hv
  rw [mulVecLin_apply, ptLift_sec hy]
  set y := SL2.aSL (-(j : ℝ)) • ω with hyd
  set β := I.canonFrames FI Fl k y *ᵥ c with hβ
  set ζ := I.G.relCocycle.lift y (I.canonFrames FI Fl k y) *ᵥ c with hζ
  have hs : eucl ζ ≤ C * eucl β := by
    have h1 := L.slope
    rw [show I.G.pr (secAtJ I.G j ω) = y from I.G.pr_sec _ hy.2] at h1
    exact h1 c
  -- a vector of `K` changes the kernel coordinate only
  obtain ⟨z', hz'⟩ : ∃ z', z = I.G.V.vec 0 z' := by
    refine ⟨(I.G.V.adapt z).2, ?_⟩
    rw [VModel.vec, LinearEquiv.eq_symm_apply]
    exact Prod.ext hz rfl
  have h2 : Sat10Rel.frV I.G (I.G.sec y) (Fin.append β ζ) + z =
      Sat10Rel.frV I.G (I.G.sec y) (Fin.append β (ζ + z')) := by
    rw [Sat15Com.frV_sec' hy, Sat10Rel.frS_append, Sat10Rel.frS_append, hz', VModel.vec, VModel.vec,
      VModel.vec, ← map_add]
    congr 1
    ext i <;> simp [add_assoc]
  have h3 : eucl β ≤ eucl (Fin.append β (ζ + z')) := by
    unfold eucl
    refine Real.sqrt_le_sqrt ?_
    simp only [dotProduct, Fin.sum_univ_add, Fin.append_left, Fin.append_right]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => mul_self_nonneg _)
  have h4 := L.lo (Fin.append β (ζ + z'))
  have h5 := L.up (Fin.append β ζ)
  have h6 := RelPrefix58.eucl_append_le β ζ
  rw [h2]
  calc _ ≤ C * eucl (Fin.append β ζ) := h5
    _ ≤ C * ((1 + C) * eucl β) := mul_le_mul_of_nonneg_left (by linarith) hC
    _ ≤ C * ((1 + C) * (C * eucl (Sat10Rel.frV I.G (I.G.sec y) (Fin.append β (ζ + z'))))) := by
        have : eucl β ≤ C * eucl (Sat10Rel.frV I.G (I.G.sec y) (Fin.append β (ζ + z'))) :=
          h3.trans h4
        gcongr
    _ = _ := by ring

end Lift

/-! ## Two sources over one enlarged section -/

section Pair
variable {Wst : Measure (unitAreaLocus A) → I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)}
  {p : ℕ} {D : AtlasData I.G lab Wst p} {Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)}
  {Dq : ∀ η, CDQ.CoordDataQ (Dl η) dq'} {top : Prop} {K : DiscreteConstants} {hd : K.d = I.G.V.dV}

/-- the plane `W` of a source is that of every label on its enlarged section -/
lemma planeAt_lab (h : ω ∈ SrcGood Dl Dq top Wst lab j) (hp : p = dw + 1) {a : ℕ × (atl D Wf).𝒜}
    (hs : SameEnl D Wf Dl Dq a (PlaqueAtlasT.earlyPt (atl D Wf) j ω).1) :
    Mw (Dl (D.lbl a.2)) (lbase D Wf a) = planeAt lab Dl (secAtJ I.G j ω) := by
  obtain ⟨h1, h2⟩ := labGeo_early (D := D) (Wf := Wf) h hp
  have hcs := hs.secC_eq h1 hp h2
  obtain ⟨e1, e2, -⟩ := early_data (D := D) (Wf := Wf) h hp
  have hl : D.lbl a.2 = lab (I.G.pr (secAtJ I.G j ω)) := hs.hlbl.trans e1
  have h5 : (Dl (D.lbl a.2)).qc (lbase D Wf a) =
      (Dl (lab (I.G.pr (secAtJ I.G j ω)))).qc (secAtJ I.G j ω) := by
    have h6 : (Dl (D.lbl a.2)).qc (lbase D Wf a) =
        (Dl (D.lbl (PlaqueAtlasT.earlyPt (atl D Wf) j ω).1.2)).qc
          (lbase D Wf (PlaqueAtlasT.earlyPt (atl D Wf) j ω).1) := congrArg Prod.snd hcs
    rw [h6, e1, e2]
  have h7 : I.G.comp (lbase D Wf a) = I.G.comp (secAtJ I.G j ω) := congrArg Prod.fst h5
  show _ = Mw (Dl (lab _)) _
  rw [hl]; exact Mw_congr _ h7

/-- the vectors of `W` of a source are in the plane `D̃` of its label -/
lemma W_le_Dt (h : ω ∈ SrcGood Dl Dq top Wst lab j) (hp : p = dw + 1) {a : ℕ × (atl D Wf).𝒜}
    (hs : SameEnl D Wf Dl Dq a (PlaqueAtlasT.earlyPt (atl D Wf) j ω).1) {v : Fin I.G.V.dV → ℝ}
    (hv : v ∈ LinearMap.range (planeAt lab Dl (secAtJ I.G j ω)).mulVecLin) :
    toEn I.G hd v ∈ colS (mixFt I.G (atl D Wf) hd (mvU I (atl D Wf) D.lbl Dl Dq hd) a) := by
  have h1 := (sameLab hd h hp hs).2.1
  rw [Ft] at h1
  rw [h1, ← colS_Ft_early hd h hp]
  exact ⟨_, ⟨v, Submodule.mem_sup_left (Submodule.mem_sup_right hv), rfl⟩, rfl⟩

/-- **Two sources over one enlarged section have the same plane `F_ℓ`** (tex 4283–4288: "every
displacement in the enlarged section annihilates the positive flag"), one inclusion -/
theorem UB_le {k : ℕ} (hp : p = dw + 1) {a : ℕ × (atl D Wf).𝒜}
    {q : ℕ} {x₀ : En K.d} {w : Fin (q + 1) → En K.d} (hC : CubeAt D Wf Dl Dq hd a x₀ w)
    {ω₁ ω₂ : unitAreaLocus A} (h₁ : ω₁ ∈ srcV I FI Fl lab Wst Dl Dq top k j)
    (h₂ : ω₂ ∈ srcV I FI Fl lab Wst Dl Dq top k j)
    (hs₁ : SameEnl D Wf Dl Dq a (PlaqueAtlasT.earlyPt (atl D Wf) j ω₁).1)
    (hs₂ : SameEnl D Wf Dl Dq a (PlaqueAtlasT.earlyPt (atl D Wf) j ω₂).1)
    {t₁ t₂ : Fin (q + 1) → ℝ}
    (hr₁ : cubeRow x₀ w t₁ = WithLp.toLp 2 (rowCast I.G hd (rows I.G j ω₁).1))
    (hr₂ : cubeRow x₀ w t₂ = WithLp.toLp 2 (rowCast I.G hd (rows I.G j ω₂).1)) :
    UB I FI Fl (k - 1) (SL2.aSL (-(j : ℝ)) • ω₁) ≤
      UB I FI Fl (k - 1) (SL2.aSL (-(j : ℝ)) • ω₂) := by
  intro u hu
  have hy₁ : SL2.aSL (-(j : ℝ)) • ω₁ ∈ I.G.good := (I.G.smul_mem_good_iff _ _).2 h₁.1.2.1
  have hy₂ : SL2.aSL (-(j : ℝ)) • ω₂ ∈ I.G.good := (I.G.smul_mem_good_iff _ _).2 h₂.1.2.1
  obtain ⟨c, h3, h4⟩ := exists_flagLift hy₁ h₁.2.2 (le_sup_left.trans h₁.2.1.le) hu
  set P := I.ptLift FI Fl k (I.G.sec (SL2.aSL (-(j : ℝ)) • ω₁)) *ᵥ c with hP
  have h5 : ∀ e, toEn I.G hd e ∈ Submodule.span ℝ {toEn I.G hd P} →
      I.G.V.Ωf e (rows I.G j ω₁).1 = 0 ∧ I.G.V.Ωf e (rows I.G j ω₁).2 = 0 := by
    intro e he
    obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.1 he
    have he' : e = t • P := (toEn I.G hd).injective (by rw [map_smul, ht])
    have h6 := UB_inB hu
    have h7 : ∀ x : Fin I.G.V.dV → ℝ, I.G.V.absP x ⬝ᵥ (I.G.V.J *ᵥ u) = 0 →
        I.G.V.Ωf e x = 0 := fun x hx => by
      rw [he', map_smul, LinearMap.smul_apply, VModel.Ωf_apply, h3, dotJ_anti, hx, neg_zero,
        smul_zero]
    exact ⟨h7 _ h6.1, h7 _ h6.2⟩
  have h6 := iE_src (hd := hd) h₁.1 hp hs₁ hC hr₁ (Eh := Submodule.span ℝ {toEn I.G hd P})
    ((Submodule.span_singleton_le_iff_mem _ _).2 (W_le_Dt h₁.1 hp hs₁ h4)) h5 _
    (Submodule.mem_span_singleton_self _) (cubeRow x₀ w t₂) (by
      rw [← hC.1]; unfold cubeRow
      exact Submodule.add_mem _ (Submodule.subset_span (mem_insert _ _)) (Submodule.sum_mem _
        fun k _ => Submodule.smul_mem _ _
          (Submodule.subset_span (mem_insert_of_mem _ ⟨k, rfl⟩))))
  have h7 : I.G.V.Ωf P (I.G.dev (secAtJ I.G j ω₂)).1 = 0 := by
    rw [hr₂] at h6
    exact (form_toEn I.G hd P _).symm.trans h6
  have h8 : P ∈ LinearMap.range (planeAt lab Dl (secAtJ I.G j ω₂)).mulVecLin := by
    rwa [← planeAt_lab h₂.1 hp hs₂, planeAt_lab h₁.1 hp hs₁]
  have h9 := h₂.2.2.eqW
  have h10 : P ∈ I.relStab (lab (I.G.pr (secAtJ I.G j ω₂))) ⊔
      LinearMap.range (I.relPl FI Fl (k - 1) (secAtJ I.G j ω₂)).mulVecLin := by rw [← h9]; exact h8
  rw [← h3]
  exact pin_mem hy₂ (I.relStab_le_K _) h10 h7

/-- the slope constant of the plane `Ê_ℓ` of a pair -/
def ehK (C : ℝ) : ℝ := C * (1 + C) * C

variable {ν : Measure (unitAreaLocus A)}

/-- **One plane `Ê_ℓ` for all rows of a pair of labels** (tex 4283–4288: "Its lifted representatives
therefore stay fixed"), in `D̃`, with bounded slope (tex 4138).  `Q` the sources of the rows -/
theorem exists_Eh (hp : p = dw + 1) {Ch : LenChart I l} (Λ : LenConst I FI Fl hl hd ν Ch) (r u : ℕ)
    {a : ℕ × (atl D Wf).𝒜} {q : ℕ} {x₀ : En K.d} {w : Fin (q + 1) → En K.d}
    (hC : CubeAt D Wf Dl Dq hd a x₀ w) {C : ℝ} {Q : Set (unitAreaLocus A)} (hne : Q.Nonempty)
    (hQ : ∀ ω ∈ Q, ω ∈ srcV I FI Fl lab Wst Dl Dq top (I.G.V.N - 2 - (l + 1)) j ∧
      SameEnl D Wf Dl Dq a (PlaqueAtlasT.earlyPt (atl D Wf) j ω).1 ∧
      (∃ t, cubeRow x₀ w t = WithLp.toLp 2 (rowCast I.G hd (rows I.G j ω).1)) ∧
      LowAt I FI Fl (I.G.V.N - 2 - (l + 1)) C (secAtJ I.G j ω))
    {G : PairGeo K.d K.d} (hΩ : G.Ω = omCLM (omK I.G hd))
    (hDp : G.Dp = colS (mixFt I.G (atl D Wf) hd (mvU I (atl D Wf) D.lbl Dl Dq hd) a)) :
    0 ≤ ehK C ∧ ∃ Eh ≤ G.Dp, (∀ ω ∈ Q, (mixSpec I FI Fl hl hd Λ lab Dl Dq r u).IsE j ω Eh) ∧
      ∀ e ∈ Eh, ∀ k ∈ G.rad, ‖e‖ ≤ ehK C * ‖e + k‖ := by
  obtain ⟨ω₀, h0⟩ := hne
  obtain ⟨g0, s0, ⟨t0, r0⟩, L0⟩ := hQ ω₀ h0
  have hy0 : SL2.aSL (-(j : ℝ)) • ω₀ ∈ I.G.good := (I.G.smul_mem_good_iff _ _).2 g0.1.2.1
  have hk : I.G.V.N - 2 - (l + 1) ≤ I.G.V.N - 2 := Nat.sub_le _ _
  have hW := le_sup_left.trans g0.2.1.le
  have hC0 := L0.nonneg
  refine ⟨by unfold ehK; positivity,
    (flagLift I FI Fl (I.G.V.N - 2 - (l + 1)) (SL2.aSL (-(j : ℝ)) • ω₀)).map
    (toEn I.G hd).toLinearMap, ?_, fun ω hω => ?_, ?_⟩
  · rintro _ ⟨v, hv, rfl⟩
    rw [hDp]
    exact W_le_Dt g0.1 hp s0 (flagLift_le hy0 g0.2.2 hW hk hv)
  · obtain ⟨g1, s1, ⟨t1, r1⟩, -⟩ := hQ ω hω
    have hUB := le_antisymm (UB_le hp hC g0 g1 s0 s1 r0 r1) (UB_le hp hC g1 g0 s1 s0 r1 r0)
    have R := g1.2.2
    refine ⟨⟨?_, R.perp0 (l + 1 + 1) hl, R.nest0 (l + 1) hl⟩, R.pi _ hl _⟩
    have h1 := flatPlaneAt_UB I FI Fl R.pi (Nat.sub_le (I.G.V.N - 2) (l + 1 + 1))
      (SL2.aSL (-(j : ℝ)) • ω)
    rw [R.tr] at h1
    have h2 : ((flagLift I FI Fl (I.G.V.N - 2 - (l + 1)) (SL2.aSL (-(j : ℝ)) • ω₀)).map
        (toEn I.G hd).toLinearMap).map (absL I.G hd) =
          UB I FI Fl (I.G.V.N - 2 - (l + 1 + 1)) (SL2.aSL (-(j : ℝ)) • ω) := by
      refine Eq.trans ?_ ((map_flagLift hy0 g0.2.2 hW).trans hUB)
      rw [← Submodule.map_comp]
      congr 1
    rw [h2]
    exact h1
  · rintro _ ⟨v, hv, rfl⟩ k hk'
    obtain ⟨k, rfl⟩ := (toEn I.G hd).surjective k
    have hK : k ∈ I.G.V.K := (I.G.V.mem_K_iff k).2 fun v => by
      rw [← form_toEn I.G hd, ← hΩ]; exact PairGeo.mem_rad.1 hk' _
    have h1 := flagLift_slope hy0 L0 hv hK
    show ‖toEn I.G hd v‖ ≤ _ * ‖toEn I.G hd v + toEn I.G hd k‖
    rw [← map_add, Sat14Mix.norm_toEn, Sat14Mix.norm_toEn]
    exact h1

end Pair

end Sat16Mix
end RationalBilliards
