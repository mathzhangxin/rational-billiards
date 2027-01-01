/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec10_Mixed.VectorSlopes
import RationalBilliards.Sec10_Mixed.TerminalAngleTruncations

/-!
# A retained source of a mixed stage

`srcHit_mk`: what the mixed stage knows at a retained source (tex 4100–4119): `Ê_ℓ ⊂ D̃`
(`flag_of_plane`, tex 4100–4103), `α = |v̂|` at the earlier point (`alSr_eq_hatV`, tex 4137), and
the bounds of the frames.
-/

open MeasureTheory Set Filter Matrix ProbabilityTheory
open scoped ENNReal NNReal MatrixGroups Topology

namespace RationalBilliards
namespace Sat16Com

open StageChartsV2 LabelMeas MixedCase Dynamics Moduli StratumCharts StageCodingV3 StratumDisc
  StratumDisc2 Thm18 Thm18.StratumInputs PatchCharts Sat9Mix Sat10Mix Sat11Mix Sat14Mix Sat10Inc
  GeomAtlas GeomCoords CoordData GeomCharts Sat10Inc.EnlIn Sat15Com Sat15Mix StageIncV3
  DiscreteAssembly MixedAssembly Sat11Com Sat15Disc Sat10Len CaseQFree Sat12Rel
  StageTestsV4 Sat13Disc Sat14Disc Sat14Com Sat9Box ChartRestStage
open Thm18.Cover Thm18.Cover.FlatBundle

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ} [hS : IsAbelianStratum g κ A]
  {𝔐 : SurfaceModel g κ A} {μ : Measure (unitAreaLocus A)} {dw dq : ℕ}
  {lab : unitAreaLocus A → Measure (unitAreaLocus A)} {p : ℕ}

variable {I : StratumInputs 𝔐 μ}
  {Wst : Measure (unitAreaLocus A) → I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)}

section Br

variable {D : AtlasData I.G lab Wst p} {Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)}
  {Pc : CaseParam.PCoord I (Lbl I) dw dq}
  {lq : Lbl I → I.G.Cmp × (Fin I.G.V.dV → ℝ) → Fin dq → ℝ}
  {hlq : Measurable fun x : Lbl I × (I.G.Cmp × (Fin I.G.V.dV → ℝ)) => lq x.1 x.2}
  {Bq : Lbl I → Matrix (Fin dq) (Fin (dq - 1)) ℝ} {top : Prop} {j : ℕ} {ω : unitAreaLocus A}

/-- the ergodic label and the component of the plaque label of the earlier point -/
lemma early_lab (hG : ω ∈ SrcGood Pc.D (DmL Pc.D lq hlq Bq) top Wst lab j) (hp : p = dw + 1) :
    D.lbl (PlaqueAtlasT.earlyPt (atl D Wf) j ω).1.2 = lab (I.G.pr (secAtJ I.G j ω)) ∧
      I.G.comp (lbase D Wf (PlaqueAtlasT.earlyPt (atl D Wf) j ω).1) =
        I.G.comp (secAtJ I.G j ω) := by
  obtain ⟨-, h5⟩ := labGeo_early (D := D) (Wf := Wf) hG hp
  refine ⟨?_, ?_⟩
  · rw [early_eq hG.1]; exact D.lbl_codeOf hG.1.2
  · rw [comp_lbase h5, early_eq hG.1]; exact D.cmpOf_codeOf _

/-- the vectors of the frame `(y, A)` of `W` at the earlier point lie in `D̃` -/
lemma mw_mem_dtS (hG : ω ∈ SrcGood Pc.D (DmL Pc.D lq hlq Bq) top Wst lab j) (hp : p = dw + 1)
    (b : Fin (dw + 1) → ℝ) :
    Mw (Pc.D (lab (I.G.pr (secAtJ I.G j ω)))) (secAtJ I.G j ω) *ᵥ b ∈
      dtS D Wf Pc hlq Bq j ω := by
  obtain ⟨h4, h5⟩ := labGeo_early (D := D) (Wf := Wf) hG hp
  obtain ⟨e1, e2⟩ := early_lab (D := D) (Wf := Wf) hG hp
  refine (h4.mem_dtL hp h5).2 ⟨0, b, 0, ?_⟩
  rw [zero_smul, zero_smul, zero_add, add_zero, e1, Mw_congr _ e2]

/-- **`Ê_ℓ ⊂ D̃`** (tex 4100–4103): the field `flag` of `SrcHit` -/
theorem flag_of_plane {FI : FlatInputs I.G}
    {Fl : ∀ k, k ≤ I.G.V.N - 2 → FlatBundle FI 0 → bSub FI k} {ℓ : ℕ}
    (hG : ω ∈ SrcGood Pc.D (DmL Pc.D lq hlq Bq) top Wst lab j) (hp : p = dw + 1)
    (h : LinearMap.range (I.relPl FI Fl ℓ (secAtJ I.G j ω)).mulVecLin ≤
      LinearMap.range (Mw (Pc.D (lab (I.G.pr (secAtJ I.G j ω)))) (secAtJ I.G j ω)).mulVecLin) :
    ∀ u, I.ptLift FI Fl ℓ (secAtJ I.G j ω) *ᵥ u ∈ dtS D Wf Pc hlq Bq j ω := fun u => by
  have h1 : I.ptLift FI Fl ℓ (secAtJ I.G j ω) *ᵥ u =
      (I.relPl FI Fl ℓ (secAtJ I.G j ω)).mulVecLin (Fin.snoc (α := fun _ => ℝ) u 0) := by
    rw [Matrix.mulVecLin_apply, StratumInputs.relPl, CD2.snocCol_mulVec]
    simp
  rw [h1]
  obtain ⟨b, hb⟩ := h ⟨Fin.snoc (α := fun _ => ℝ) u 0, rfl⟩
  rw [← hb]
  exact mw_mem_dtS hG hp b

/-- **the sum `D̃ ⊕ Q'` with one bound** (tex 4155–4158): the field `split` of `SrcHit` -/
theorem split_of_splitBd {K : DiscreteConstants} {hd : K.d = I.G.V.dV} {na : ℕ}
    {Na : Matrix (Fin K.d) (Fin na) ℝ} {Cs : ℝ}
    (h : SplitBd (Ft hd D Wf Pc.D (DmL Pc.D lq hlq Bq) (PlaqueAtlasT.earlyPt (atl D Wf) j ω).1) Na
      (ZqF D Wf Pc.D (DmL Pc.D lq hlq Bq) hd (PlaqueAtlasT.earlyPt (atl D Wf) j ω).1) Cs) :
    ∀ e ∈ dtS D Wf Pc hlq Bq j ω,
      ∀ w ∈ QpL D Wf Pc hlq Bq (PlaqueAtlasT.earlyPt (atl D Wf) j ω).1,
        eucl w ≤ Cs * eucl (e + w) := fun e he w hw => by
  have h1 := h _ (mem_colS_Ft.2 he) (toEn I.G hd w) (by
    rw [colS_ZqF]; exact ⟨w, hw, rfl⟩) 0 (Submodule.zero_mem _)
  rw [norm_zero, add_zero, add_zero, ← map_add, Sat10Mix.norm_toEn, Sat10Mix.norm_toEn,
    Sat10Mix.norm_toEn] at h1
  have h2 := eucl_nonneg e
  linarith

/-- **`α = |v̂|` at the earlier point** (tex 4137) -/
theorem alSr_eq_hatV (hG : ω ∈ SrcGood Pc.D (DmL Pc.D lq hlq Bq) top Wst lab j)
    (hp : p = dw + 1) : alSr D Wf Pc lq j ω =
      eucl (Sat13Com.hatV lab Pc.D (DmL Pc.D lq hlq Bq) (secAtJ I.G j ω)) := by
  have e0 := early_eq (D := D) (Wf := Wf) hG.1
  have e1 : D.lbl (D.codeOf (secAtJ I.G j ω)) = lab (I.G.pr (secAtJ I.G j ω)) :=
    D.lbl_codeOf hG.1.2
  have e2 := qc_codeOf (D := D) (Wf := Wf) hG.2.2.2.1 hp j
  have e3 : secC D Wf Pc.D (j, D.codeOf (secAtJ I.G j ω)) = (lab (I.G.pr (secAtJ I.G j ω)),
      (Pc.D (lab (I.G.pr (secAtJ I.G j ω)))).qc (secAtJ I.G j ω)) := by
    unfold secC
    rw [e1, e2]
  have e4 : alSr D Wf Pc lq j ω = αS Pc lq j (secC D Wf Pc.D (j, D.codeOf (secAtJ I.G j ω))) := by
    unfold alSr ofC; rw [e0]; rfl
  rw [e4, e3]
  have hc : I.G.comp (I.G.Φ (I.G.comp (secAtJ I.G j ω)) 0) = I.G.comp (secAtJ I.G j ω) :=
    I.G.comp_Φ _ hG.1.2 _
  show eucl (unitS _ • (Pc.D _).e (I.G.Φ (I.G.comp (secAtJ I.G j ω)) 0)) = _
  rw [(Pc.D _).const_e _ _ hc]
  rfl

/-- **what the mixed stage has to know at a retained source** (tex 4100–4119, 4137–4201): the
record `SrcHit` from `mem, term` (C) marked points in compact sets, `marg` (C) the margin of the
cube coordinate (`margin_loss_E`), `bad` the exceptional set of the patches, `qn` (Corollary 5.9),
`hW` `ℝ y + Ê_ℓ ⊂ W`, `hsp` `Sat15Mix.SplitBd`, `hT` (C) the terminal truncations `SrcTerm`, `h1`
(C) `|v̂| ≤ 1`, `hb` (tex 4145–4148) `|v̂| ≤ C_α b_j` -/
theorem srcHit_mk {GD : GeomData I} {Lq : ℝ} {hLq : 0 < Lq} {FI : FlatInputs I.G}
    {Fl : ∀ k, k ≤ I.G.V.N - 2 → FlatBundle FI 0 → bSub FI k} {r : ℕ}
    {hr1 : r + 1 ≤ I.G.V.N - 2} {ℓ : ℕ} {K : DiscreteConstants} {hd : K.d = I.G.V.dV} {na : ℕ}
    {Na : Matrix (Fin K.d) (Fin na) ℝ} {C₀ L : Set I.G.Mt} {Cq Cα Cs κt δm : ℝ}
    {Bad : ℕ → Set (unitAreaLocus A)}
    (hG : ω ∈ SrcGood Pc.D (DmL Pc.D lq hlq Bq) top Wst lab j) (hp : p = dw + 1)
    (mem : secAtJ I.G j ω ∈ C₀) (bad : ω ∉ Bad j) (term : I.G.sec ω ∈ L)
    (qn : I.qnPin FI Fl hr1 j ω ≤ Cq)
    (hW : LinearMap.range (I.relPl FI Fl ℓ (secAtJ I.G j ω)).mulVecLin ≤
      LinearMap.range (Mw (Pc.D (lab (I.G.pr (secAtJ I.G j ω)))) (secAtJ I.G j ω)).mulVecLin)
    (hsp : SplitBd (Ft hd D Wf Pc.D (DmL Pc.D lq hlq Bq) (PlaqueAtlasT.earlyPt (atl D Wf) j ω).1)
      Na (ZqF D Wf Pc.D (DmL Pc.D lq hlq Bq) hd (PlaqueAtlasT.earlyPt (atl D Wf) j ω).1) Cs)
    (hT : SrcTerm D Wf Pc hlq Bq κt j ω)
    (h1 : eucl (Sat13Com.hatV lab Pc.D (DmL Pc.D lq hlq Bq) (secAtJ I.G j ω)) ≤ 1)
    (hb : eucl (Sat13Com.hatV lab Pc.D (DmL Pc.D lq hlq Bq) (secAtJ I.G j ω)) ≤
      Cα * bT I FI Fl hr1 j ω)
    (marg : ∀ k, δm ≤ ((RdE D GD D.hlab Pc hlq Bq hLq).r (secAtJ I.G j ω)).2 k ∧
      ((RdE D GD D.hlab Pc hlq Bq hLq).r (secAtJ I.G j ω)).2 k ≤ 1 - δm) :
    SrcHit D Wf GD Pc hlq Bq hLq FI Fl hr1 ℓ C₀ L Cq
      (Sat15Com.cRI I.G.V * Sat15Com.cRP I.G.V * (1 + 2 * κt)) Cα Cs δm Bad j ω where
  mem := mem
  bad := bad
  term := term
  qn := qn
  flag := flag_of_plane hG hp hW
  split := split_of_splitBd hsp
  ang := angAt_of_term hG hp hT
  al1 := by rw [alSr_eq_hatV hG hp, abs_of_nonneg (eucl_nonneg _)]; exact h1
  alb := by rw [alSr_eq_hatV hG hp, abs_of_nonneg (eucl_nonneg _)]; exact hb
  marg := marg

end Br

end Sat16Com
end RationalBilliards
