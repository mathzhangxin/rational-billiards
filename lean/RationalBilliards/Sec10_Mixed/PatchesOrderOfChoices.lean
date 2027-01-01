/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec10_Mixed.PatchesOfEnlargedCubes
import RationalBilliards.Sec10_Mixed.PatchesWithConstants
import RationalBilliards.Sec10_Mixed.PartnerSameLabel
import RationalBilliards.Sec10_Mixed.PairsOnSheet
import RationalBilliards.Sec10_Mixed.TerminalEndsSegment

/-!
# The patches of a mixed stage, with the constants in the order of the choices

`exists_mixPatchO`: the patches of Lemma 8.5 for the mixed case (tex 2943–2957, 3204–3260,
4170–4188). The loss of the terminal retention is multiplied by a constant and summed over the
patches (tex 3686), so this constant is chosen before the patches; equal cells and lifted segments
of the terminal points hold on the retained pairs.
-/

open MeasureTheory Set Filter Matrix ProbabilityTheory
open scoped ENNReal NNReal MatrixGroups Topology

namespace RationalBilliards
namespace Sat17Mix

open StageChartsV2 LabelMeas MixedCase Dynamics Moduli StratumCharts StageCodingV3 StratumDisc
  StratumDisc2 Thm18 Thm18.StratumInputs PatchCharts Sat9Mix Sat10Mix Sat11Mix Sat14Mix Sat10Inc
  GeomAtlas GeomCoords CoordData GeomCharts Sat10Inc.EnlIn Sat15Com Sat15Mix StageIncV3
  DiscreteAssembly MixedAssembly Sat11Com Sat15Disc Sat10Len CaseQFree Sat12Rel
  StageTestsV4 Sat13Disc Sat14Disc Sat14Com Sat9Box ChartRestStage StageMixedV7 StratumSkel
  Sat16Com
open Thm18.Cover Thm18.Cover.FlatBundle
open StageGraphObjs (mixFt)

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ} [hS : IsAbelianStratum g κ A]
  {𝔐 : SurfaceModel g κ A} {μ : Measure (unitAreaLocus A)} {dw dq : ℕ}
  {lab : unitAreaLocus A → Measure (unitAreaLocus A)} {p : ℕ}

/-- **the pairing stays near one at second rows near that of a point of a compact set** (tex 4268:
"The radial factor is close to one") -/
theorem exists_pos_pair (G : Cover (g := g) (κ := κ) μ) {K : Set G.Mt} (hK : IsCompact K) :
    ∃ r > 0, ∀ q ∈ K, ∀ y' : Fin G.V.dV → ℝ, ‖y' - (G.dev q).2‖ < r →
      |G.V.Ωf (G.dev q).1 y' - 1| ≤ 1 / 2 := by
  obtain ⟨B, hB, hΩ⟩ : ∃ B : ℝ, 1 ≤ B ∧ ∀ u v : Fin G.V.dV → ℝ, |G.V.Ωf u v| ≤ B * ‖u‖ * ‖v‖ :=
    exists_Ω_bound G.V
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn G.dev_cont.continuousOn
  have hM0 : 0 < B * (|M| + 1) := by positivity
  refine ⟨(2 * (B * (|M| + 1)))⁻¹, by positivity, fun q hq y' hy => ?_⟩
  have h1 : G.V.Ωf (G.dev q).1 (G.dev q).2 = 1 := G.dev_area q
  have h2 : G.V.Ωf (G.dev q).1 y' - 1 = G.V.Ωf (G.dev q).1 (y' - (G.dev q).2) := by
    rw [map_sub, h1]
  have h3 : ‖(G.dev q).1‖ ≤ |M| + 1 :=
    ((norm_fst_le _).trans (hM q hq)).trans ((le_abs_self M).trans (by linarith))
  rw [h2]
  refine (hΩ _ _).trans ?_
  calc B * ‖(G.dev q).1‖ * ‖y' - (G.dev q).2‖ ≤
        B * (|M| + 1) * (2 * (B * (|M| + 1)))⁻¹ := by gcongr
    _ = 1 / 2 := by field_simp

variable {I : StratumInputs 𝔐 μ}
  {Wst : Measure (unitAreaLocus A) → I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)}

section Transfer

variable {D : AtlasData I.G lab Wst p}
  {Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)} {GD : GeomData I} {hlab : Measurable lab}
  {Pc : CaseParam.PCoord I (Lbl I) dw dq}
  {lq : Lbl I → I.G.Cmp × (Fin I.G.V.dV → ℝ) → Fin dq → ℝ}
  {hlq : Measurable fun x : Lbl I × (I.G.Cmp × (Fin I.G.V.dV → ℝ)) => lq x.1 x.2}
  {Bq : Lbl I → Matrix (Fin dq) (Fin (dq - 1)) ℝ} {K : DiscreteConstants} {hd : K.d = I.G.V.dV}
  {UseFr : Prop} {ρb cz ct : ℝ} {ν : Measure (unitAreaLocus A)} [IsFiniteMeasure ν]
  {S : Set (Measure (unitAreaLocus A))} [Fact (ν (lab ⁻¹' S) ≠ 0)] {Gd : Set (unitAreaLocus A)}
  {Rs : ℕ → Set (unitAreaLocus A)} {j₀ : ℕ}
  (Q : MixPatchIn D Wf GD hlab Pc hlq Bq hd UseFr ρb cz ct ν S Gd Rs j₀)
  {top : Prop} (H : StageSrc D GD hlab Pc lq hlq Bq top ν S Gd)
  {hνM : ν (μ.support)ᶜ = 0}
  {hνC : ∀ᵐ x ∂ν, ∀ q : I.G.Mt, I.G.pr q = x → I.G.comp q ∈ I.G.completeC}
  {Bst : ℝ} (Rc : ChartRestV2 (atl D Wf) (stageMeas ν lab S) (StageMixedV6.W0 A) Bst)

/-- **from the matched pairs of labels to the pairs of a source and a partner label** (tex
3684–3689, "pulling the conull sets back to the sources before selecting witnesses") -/
theorem ae_pairs (hp : p = dw + 1) (hRs : ∀ j, MeasurableSet (Rs j)) (i : Fin Q.Kp) (N j : ℕ)
    {Pr : Set (unitAreaLocus A × (ℕ × (atl D Wf).𝒜))} (hPr : MeasurableSet Pr)
    (h : ∀ᵐ q ∂(lawP Q.R ν (lab := lab) S (Q.Ap i) (GdV D Gd) j ⊗ₘ matchKernel
        (lawP Q.R ν (lab := lab) S (Q.Ap i) (GdV D Gd) j)
        (measurable_psiP (measurable_binE D Wf GD Pc hlq Bq hd UseFr ρb cz ct) 0)),
      ∀ᵐ x ∂(volume.restrict (Icc (0 : Fin (p + 1) → ℝ) 1)),
        (q.1, x) ∈ Q.Hc i j → zrP Q.R j (q.1, x) ∈ Rs j →
          (zrP Q.R j (q.1, x), glE D Wf Pc.D (DmL Pc.D lq hlq Bq) q.2) ∈ Pr)
    (hf : FlatLaw ((stageMeas ν lab S).restrict
        (rdP Q.R (Q.Ap i) j ⁻¹' outP Q.R (Q.Ap i) (GdV D Gd) j))
      (fun ω => (rdP Q.R (Q.Ap i) j ω).1) (fun ω => (rdP Q.R (Q.Ap i) j ω).2)) :
    ∀ᵐ x ∂(((stageMeas ν lab S).restrict (patchHs
      ((Q.M (hνM := hνM) (hνC := hνC) H hp Rc).ιp i)
      ((Q.M (hνM := hνM) (hνC := hνC) H hp Rc).Hcp i) j)) ⊗ₘ
      ((Q.M (hνM := hνM) (hνC := hνC) H hp Rc).κp i N j).comap
        ((Q.M (hνM := hνM) (hνC := hνC) H hp Rc).v i N j)
        ((Q.M (hνM := hνM) (hνC := hνC) H hp Rc).measurable_v (fun _ => measurable_const) i N j)),
      x.1 ∈ Rs j → x ∈ Pr := by
  have hgl := measurable_glE D Wf Pc hlq Bq GD
  have hGm := measurableSet_GdV D hlab H.hGdm
  have hf1 : Measurable (Prod.fst : unitAreaLocus A × (ℕ × (atl D Wf).𝒜) → unitAreaLocus A) :=
    measurable_fst
  have hm : MeasurableSet {x : unitAreaLocus A × (ℕ × (atl D Wf).𝒜) | x.1 ∈ Rs j → x ∈ Pr} := by
    have e : {x : unitAreaLocus A × (ℕ × (atl D Wf).𝒜) | x.1 ∈ Rs j → x ∈ Pr} =
        (Prod.fst ⁻¹' Rs j)ᶜ ∪ Pr := by
      ext x; simp only [mem_ofPred_eq, mem_union, mem_compl_iff, mem_preimage]; tauto
    rw [e]; exact (hf1 (hRs j)).compl.union hPr
  have hzr : Measurable fun y : ((ℕ × ELab I p) × (Fin (p + 1) → ℝ)) × (ℕ × ELab I p) =>
      zrP Q.R j y.1 := (measurable_zrP Q.R j).comp measurable_fst
  have hM : MeasurableSet {y : ((ℕ × ELab I p) × (Fin (p + 1) → ℝ)) × (ℕ × ELab I p) |
      y.1 ∈ Q.Hc i j → zrP Q.R j y.1 ∈ Rs j →
        (zrP Q.R j y.1, glE D Wf Pc.D (DmL Pc.D lq hlq Bq) y.2) ∈ Pr} := by
    have e : {y : ((ℕ × ELab I p) × (Fin (p + 1) → ℝ)) × (ℕ × ELab I p) |
        y.1 ∈ Q.Hc i j → zrP Q.R j y.1 ∈ Rs j →
          (zrP Q.R j y.1, glE D Wf Pc.D (DmL Pc.D lq hlq Bq) y.2) ∈ Pr} =
        (Prod.fst ⁻¹' Q.Hc i j)ᶜ ∪ (((fun y => zrP Q.R j y.1) ⁻¹' Rs j)ᶜ ∪
          (fun y : ((ℕ × ELab I p) × (Fin (p + 1) → ℝ)) × (ℕ × ELab I p) => (zrP Q.R j y.1,
            glE D Wf Pc.D (DmL Pc.D lq hlq Bq) y.2)) ⁻¹' Pr) := by
      ext x; simp only [mem_ofPred_eq, mem_union, mem_compl_iff, mem_preimage]; tauto
    rw [e]
    exact (measurable_fst (measurableSet_hitP Q.R ν S _ Q.hAp hGm i j)).compl.union
      ((hzr (hRs j)).compl.union ((hzr.prodMk (hgl.comp measurable_snd)) hPr))
  have h1 := ae_srcX Q.R (Q.hAp i) hGm hf _ hM h
  have hκM : IsMarkovKernel ((Q.M (hνM := hνM) (hνC := hνC) H hp Rc).κp i N j) := by
    have h0 := (Q.M (hνM := hνM) (hνC := hνC) H hp Rc).κcm i N j
    exact Kernel.IsMarkovKernel.comap _ ((Q.M (hνM := hνM) (hνC := hνC) H hp Rc).hψp i N j)
  have hκC := Kernel.IsMarkovKernel.comap ((Q.M (hνM := hνM) (hνC := hνC) H hp Rc).κp i N j)
    ((Q.M (hνM := hνM) (hνC := hνC) H hp Rc).measurable_v (fun _ => measurable_const) i N j)
  refine (Measure.ae_compProd_iff hm).2 ?_
  have hA : MeasurableSet (patchHs (rdP Q.R (Q.Ap i)) (Q.Hc i) j) :=
    measurable_rdP Q.R (Q.hAp i) j (measurableSet_hitP Q.R ν S _ Q.hAp hGm i j)
  refine (ae_restrict_iff' hA).2 (h1.mono fun ω h2 hω => ?_)
  have hω' : ω ∈ patchHs (rdP Q.R (Q.Ap i)) (Q.Hc i) j := hω
  have h3 := h2 (hitP_sub Q.R ν S _ Q.Ap _ i j hω')
  have hz : zrP Q.R j (rdP Q.R (Q.Ap i) j ω) = ω := zrP_rdP Q.R (Q.mem_A.1 hω').1
  refine MixPatchIn.ae_of_meas_eq ((DFunLike.congr_fun (Q.κp_eq H Rc hp i N j)
    (mjOf (StageMixedV6.W0 A) Bst (patchHs (rdP Q.R (Q.Ap i)) (Q.Hc i)) N j ω, (rdP Q.R (Q.Ap i) j
        ω).1)).trans
      (Kernel.map_apply _ hgl _)) ?_
  refine (ae_map_iff hgl.aemeasurable (measurable_prodMk_left hm)).2 ?_
  rw [MixPatchIn.mjOf_W0, expKernel_apply]
  filter_upwards [h3] with a ha
  have h4 := ha hω'
  rw [hz] at h4
  exact h4

end Transfer

section Pair

variable {D : AtlasData I.G lab Wst p} {Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)}
  {GD : GeomData I} {Pc : CaseParam.PCoord I (Lbl I) dw dq}
  {lq : Lbl I → I.G.Cmp × (Fin I.G.V.dV → ℝ) → Fin dq → ℝ}
  {hlq : Measurable fun x : Lbl I × (I.G.Cmp × (Fin I.G.V.dV → ℝ)) => lq x.1 x.2}
  {Bq : Lbl I → Matrix (Fin dq) (Fin (dq - 1)) ℝ} {hp1 : p + 1 ≤ I.G.V.dV - 1}
  {Lq : ℝ} {hLq : 0 < Lq} {K : DiscreteConstants} {hd : K.d = I.G.V.dV}
  {ν : Measure (unitAreaLocus A)} [IsFiniteMeasure ν]
  {S : Set (Measure (unitAreaLocus A))} [Fact (ν (lab ⁻¹' S) ≠ 0)] {Gd : Set (unitAreaLocus A)}
  {top : Prop} {FI : FlatInputs I.G} {Fl : ∀ k, k ≤ I.G.V.N - 2 → FlatBundle FI 0 → bSub FI k}
  {r : ℕ} {hr1 : r + 1 ≤ I.G.V.N - 2} {ℓ : ℕ}

/-- **the second row `y` of a genuine label lies in its enlarged plane `D̃`** (tex 4100, 4350), read
with the orthogonal projection of the plane -/
lemma plane_labGeo {a : ℕ × (atl D Wf).𝒜} (H : LabGeo D Wf Pc.D (DmL Pc.D lq hlq Bq) top a)
    (hp : p = dw + 1) (hc : D.cmpOf a.2 ∈ I.G.completeC) :
    StageMixedV7.projM (mixFt I.G (atl D Wf) hd (mvU I (atl D Wf) D.lbl Pc.D (DmL Pc.D lq hlq Bq)
        hd)
      a) *ᵥ rowCast I.G hd (labRow I.G (atl D Wf) a) = rowCast I.G hd (labRow I.G (atl D Wf) a) :=
          by
  have hyD : toEn I.G hd (I.G.dev (lbase D Wf a)).2 ∈
      colS (mixFt I.G (atl D Wf) hd (mvU I (atl D Wf) D.lbl Pc.D (DmL Pc.D lq hlq Bq) hd) a) := by
    refine mem_colS_mixFt.2 ⟨_, (H.mem_dtL hp hc).2 ⟨0, Pi.single 0 1, 0, ?_⟩, rfl⟩
    have h0 : (fun k : Fin dw => (Pi.single 0 1 : Fin (dw + 1) → ℝ) k.succ) = 0 := by
      funext k; simp
    rw [Mw_mulVec, h0, Matrix.mulVec_zero]
    simp
  obtain ⟨c, hy⟩ := mem_colS.1 hyD
  have hy' : rowCast I.G hd (labRow I.G (atl D Wf) a) = _ := congrArg WithLp.ofLp hy
  rw [hy', WithLp.ofLp_toLp]
  exact projM_frame (H.inj_mixFt hd hp hc) c

set_option maxHeartbeats 1000000 in
/-- at almost every label of the law of a patch the second row lies in the plane `D̃` -/
theorem ae_lawP_plane (H : StageSrc D GD D.hlab Pc lq hlq Bq top ν S Gd) (hp : p = dw + 1)
    {Ap : Set (ELab I p)} (hAm : MeasurableSet Ap)
    (hfull : Ap ⊆ (RdE D GD D.hlab Pc hlq Bq hLq).full) (j : ℕ) :
    ∀ᵐ a ∂(lawP (RdE D GD D.hlab Pc hlq Bq hLq) ν (lab := lab) S Ap (GdV D Gd) j),
      ((a.1, alC (D := D) a.2) : ℕ × (atl D Wf).𝒜) ∈ {a : ℕ × (atl D Wf).𝒜 |
        StageMixedV7.projM (mixFt I.G (atl D Wf) hd
          (mvU I (atl D Wf) D.lbl Pc.D (DmL Pc.D lq hlq Bq) hd) a) *ᵥ
          rowCast I.G hd (labRow I.G (atl D Wf) a) = rowCast I.G hd (labRow I.G (atl D Wf) a)} := by
  have hm : Measurable fun a : ℕ × ELab I p => ((a.1, alC (D := D) a.2) : ℕ × (atl D Wf).𝒜) :=
    measurable_fst.prodMk (measurable_alC.comp measurable_snd)
  refine mem_lawP _ hAm (measurableSet_GdV D D.hlab H.hGdm)
    (hm (measurableSet_planeY (hd := hd) Pc hlq Bq)) fun ω hω => ?_
  obtain ⟨h1, h2⟩ := (rdP_mem _ hfull j ω).1 hω
  have e : (rdP (RdE D GD D.hlab Pc hlq Bq hLq) Ap j ω).1 =
      (j, ((RdE D GD D.hlab Pc hlq Bq hLq).r (secAtJ I.G j ω)).1) := by
    rw [rdP, (RdE D GD D.hlab Pc hlq Bq hLq).rdS_of_hit h1]; rfl
  have hs := H.hGd2 ω h2.1 j
  rw [e]
  refine plane_labGeo (labGeo_cube (D := D) (GD := GD) (hlab := D.hlab) (hLq := hLq) (Wf := Wf) hs
      hp) hp ?_
  have h5 := (labGeo_early (D := D) (Wf := Wf) hs hp).2
  have hS := sameEnl_src (D := D) (Wf := Wf) (hme := measurable_eMix GD D.hlab Pc
    (DmL Pc.D lq hlq Bq) hlq) (hL := hLq) hs hp
  show D.cmpOf (alC (D := D) ((RdE D GD D.hlab Pc hlq Bq hLq).r (secAtJ I.G j ω)).1) ∈ _
  rw [show D.cmpOf (alC (D := D) ((RdE D GD D.hlab Pc hlq Bq hLq).r (secAtJ I.G j ω)).1) = _ from
    hS.cmp]
  exact h5

lemma measurable_toS (v : ELab I p) : Measurable (toS D GD Pc hlq Bq hLq v) := by
  unfold toS
  exact (measurable_zcC _).comp (measurable_prodMk_left (x := v))

lemma measurable_czI_right (E : EnlIn D) (v : ELab I p) : Measurable (czI D E v) :=
  Continuous.measurable (f := fun t : Fin (p + 1) → ℝ => (E.zcM v)⁻¹ *ᵥ (t - zcT (D := D) v))
    (continuous_const.matrix_mulVec (continuous_id.sub continuous_const))

lemma measurable_ofS (v : ELab I p) : Measurable (ofS D GD Pc hlq Bq hLq v) :=
  measurable_czI_right _ v

set_option maxHeartbeats 2000000 in
lemma measurable_PhiPc (j : ℕ) (b b' : ℕ × (atl D Wf).𝒜) :
    Measurable (PhiP D Wf GD Pc hlq Bq hp1 j b b') := by
  have h1 : Measurable fun _ : Fin (p + 1) → ℝ => b := measurable_const
  have h2 : Measurable fun _ : Fin (p + 1) → ℝ => b' := measurable_const
  have h3 : Measurable fun x : Fin (p + 1) → ℝ => x := measurable_id
  exact measurable_PhiP_comp D Wf GD Pc hlq Bq hp1 j (f := fun _ : Fin (p + 1) → ℝ => b)
    (f' := fun _ : Fin (p + 1) → ℝ => b') (x := fun x : Fin (p + 1) → ℝ => x) h1 h2 h3

/-- the corrected partner in the cube coordinates of its label is Borel -/
lemma measurable_ofPhi (j : ℕ) (v v' : ELab I p) :
    Measurable (fun x : Fin (p + 1) → ℝ => ofS D GD Pc hlq Bq hLq v' (PhiP D Wf GD Pc hlq Bq hp1 j
      (j, alC (D := D) v) (j, alC (D := D) v') (toS D GD Pc hlq Bq hLq v x))) := by
  have h := (measurable_ofS (D := D) (GD := GD) (Pc := Pc) (hlq := hlq) (Bq := Bq) (hLq := hLq)
      v').comp
    ((measurable_PhiPc (D := D) (GD := GD) (Pc := Pc) (hlq := hlq) (Bq := Bq) (hp1 := hp1) (Wf :=
        Wf) j
      (j, alC (D := D) v) (j, alC (D := D) v')).comp
      (measurable_toS (D := D) (GD := GD) (Pc := Pc) (hlq := hlq) (Bq := Bq) (hLq := hLq) v))
  exact h

set_option maxHeartbeats 3000000 in
/-- **the partner of a retained source is on its sheet** (conclusion of Lemma 8.5, tex 3224–3246,
4247–4273), for almost every matched pair of enlarged labels; the assumptions are those of
`Sat16Com.hexp_mix`, `hKf` (C) the closed cubes lie in the fundamental domain, `hpos` (C) the
patches are small (`exists_pos_pair`) -/
theorem prSet_mix {UseFr : Prop} {ρb cz ct : ℝ} (hcz : 0 < cz) (hct : 0 < ct)
    (H : StageSrc D GD D.hlab Pc lq hlq Bq top ν S Gd) (hp : p = dw + 1)
    {Kp : ℕ} {Ap : Fin Kp → Set (ELab I p)} (hAp : ∀ i, MeasurableSet (Ap i))
    (hfull : ∀ i, Ap i ⊆ (RdE D GD D.hlab Pc hlq Bq hLq).full)
    {Rs : ℕ → Set (unitAreaLocus A)} (hRs : ∀ j, MeasurableSet (Rs j)) {j₀ : ℕ}
    {Kb L Vt : Set I.G.Mt} {Cq c₀ Cα Cs : ℝ} {Bad : ℕ → Set (unitAreaLocus A)}
    {C₈ Cσ δ r₁ θ₁ : ℝ} (hC₈ : 0 ≤ C₈) (hCσ : 0 ≤ Cσ) (hCα : 0 ≤ Cα) (hCs : 0 ≤ Cs)
    (hSu : SupplyN I FI Fl hr1 ℓ Kb L Cq c₀ Bad C₈ Cσ δ r₁ θ₁)
    {ρs δm c₁ C₂ r₂ θ₂ : ℝ} {CT : ℝ≥0} (hLem : Lem85 I.G Kb L Vt ρs δm c₁ C₂ r₂ θ₂ CT)
    (hLft : Sat17Com.LiftAll I.G Kb L ρs δm c₁ C₂ r₂ θ₂)
    {rp : ℝ} (hrp : rp ≤ r₂) (hrp1 : rp ≤ r₁) (hKf : Kb ⊆ fdom I.G)
    (hpos : ∀ q ∈ Kb, ∀ y' : Fin I.G.V.dV → ℝ, ‖y' - (I.G.dev q).2‖ < rp →
      |I.G.V.Ωf (I.G.dev q).1 y' - 1| ≤ 1 / 2)
    (hPB : ∀ i, ∀ v ∈ Ap i ∩ GsE D Wf Pc hlq Bq, ∀ v' ∈ Ap i ∩ GsE D Wf Pc hlq Bq,
      PairBd (atlE D Wf GD Pc hlq Bq hp1 hLq) Kb ρs rp δm c₁ C₂ (trL (I := I) v) (trL (I := I) v'))
    (hHit : ∀ i j, j₀ ≤ j → ∀ v x, (((j, v), x) : (ℕ × ELab I p) × (Fin (p + 1) → ℝ)) ∈
        hitP (RdE D GD D.hlab Pc hlq Bq hLq) ν (lab := lab) S
          (measurable_binE D Wf GD Pc hlq Bq hd UseFr ρb cz ct) Ap (GdV D Gd) i j →
      zrP (RdE D GD D.hlab Pc hlq Bq hLq) j ((j, v), x) ∈ Rs j →
        MixHit D Wf GD Pc hlq Bq hp1 FI Fl hr1 ℓ Kb L Cq c₀ Cα Cs Bad hLq j v x ∧
        ∀ k, δm ≤ x k ∧ x k ≤ 1 - δm)
    (k₀ : (1 + cRl I.G.V Cs) * (I.G.V.dV * (cz + ct)) ≤ 1 / 2)
    (k₂ : cMix I.G.V Cs C₈ Cα * (cz + ct) ≤ θ₂)
    (k₁ : ∀ j, j₀ ≤ j →
      Cσ * Real.exp (-(δ * j)) * (cMix I.G.V Cs C₈ Cα * (cz + ct)) ≤ min θ₁ θ₂)
    (i : Fin Kp) (j : ℕ) (hj : j₀ ≤ j) (m : ℤ) :
    ∀ᵐ q ∂(lawP (RdE D GD D.hlab Pc hlq Bq hLq) ν (lab := lab) S
      (Ap i) (GdV D Gd) j ⊗ₘ matchKernel (lawP (RdE D GD D.hlab Pc hlq Bq hLq) ν (lab := lab) S
        (Ap i) (GdV D Gd) j) (measurable_psiP (measurable_binE D Wf GD Pc hlq Bq hd UseFr ρb cz ct)
          m)),
    ∃ Φ' : (Fin (p + 1) → ℝ) → Fin (p + 1) → ℝ, Measurable Φ' ∧
      ExpandsOn {x | (q.1, x) ∈ hitP (RdE D GD D.hlab Pc hlq Bq hLq) ν (lab := lab) S
        (measurable_binE D Wf GD Pc hlq Bq hd UseFr ρb cz ct) Ap (GdV D Gd) i j ∧
          zrP (RdE D GD D.hlab Pc hlq Bq hLq) j (q.1, x) ∈ Rs j} Φ' 1 CT ∧
    ∀ x, (q.1, x) ∈ hitP (RdE D GD D.hlab Pc hlq Bq hLq) ν (lab := lab) S
        (measurable_binE D Wf GD Pc hlq Bq hd UseFr ρb cz ct) Ap (GdV D Gd) i j →
      ∀ ω, zrP (RdE D GD D.hlab Pc hlq Bq hLq) j (q.1, x) = ω → ω ∈ Rs j →
      ∀ a', glE D Wf Pc.D (DmL Pc.D lq hlq Bq) q.2 = a' →
      ∀ q', evB D Wf Pc.D (DmL Pc.D lq hlq Bq) a' (PhiM D Wf GD Pc hlq Bq hp1 hLq j (ω, a')) = q' →
      D.cmpOf a'.2 ∈ I.G.completeC ∧ I.G.sec (I.G.pr q') = q' ∧
        Sat13Rel.trMat I.G j q' = Sat13Rel.trMat I.G j (secAtJ I.G j ω) ∧
        0 < I.G.V.Ωf (rows I.G j ω).1 (I.G.dev q').2 ∧
        StageMixedV7.projM (mixFt I.G (atl D Wf) hd
          (mvU I (atl D Wf) D.lbl Pc.D (DmL Pc.D lq hlq Bq) hd) a') *ᵥ
          rowCast I.G hd (labRow I.G (atl D Wf) a') = rowCast I.G hd (labRow I.G (atl D Wf) a') ∧
        Φ' x ∈ Icc (0 : Fin (p + 1) → ℝ) 1 ∧
          q' = (RdE D GD D.hlab Pc hlq Bq hLq).ev (q.2.2, Φ' x) ∧
        |I.G.V.Ωf (rows I.G j ω).1 (I.G.dev q').2 - 1| ≤ 1 / 2 ∧
        lcE D Wf Pc hlq Bq hd UseFr ρb cz ct a' =
          lcE D Wf Pc hlq Bq hd UseFr ρb cz ct (Sat17Com.bSr D Wf GD Pc hlq Bq hLq j ω) ∧
        Sat17Com.LiftSeg (I.G.sec ω) (I.G.sec (SL2.aSL (j : ℝ) • I.G.pr q')) := by
  have hb := measurable_binE D Wf GD Pc hlq Bq hd UseFr ρb cz ct
  have hc := ae_lawP_label (hd := hd) (hLq := hLq) (Wf := Wf) H hp (hAp i) (hfull i) j
  filter_upwards [Rel24.PatchIn.ae_fst_compProd hc,
    Rel24.PatchIn.ae_snd_match (measurable_psiP hb m) hc,
    ae_matchKernel_fiber _ (measurable_psiP hb m),
    Rel24.PatchIn.ae_snd_match (measurable_psiP hb m)
      (ae_lawP_plane (hd := hd) (hLq := hLq) (Wf := Wf) H hp (hAp i) (hfull i) j)] with q h1 h2 h3
          h0
  obtain ⟨⟨j₁, v⟩, ⟨j₂, v'⟩⟩ := q
  obtain ⟨hv, e1, hvA⟩ := h1
  obtain ⟨hv', e2, hvA'⟩ := h2
  dsimp only at e1 e2 hvA hvA' h3 h0 ⊢
  subst e1 e2
  have hg : glE D Wf Pc.D (DmL Pc.D lq hlq Bq) (j₂, v) = (j₂, alC (D := D) v) := glE_of hv.1
  have hg' : glE D Wf Pc.D (DmL Pc.D lq hlq Bq) (j₂, v') = (j₂, alC (D := D) v') := glE_of hv'.1
  have hcell : lcE D Wf Pc hlq Bq hd UseFr ρb cz ct (j₂, alC (D := D) v') =
      lcE D Wf Pc hlq Bq hd UseFr ρb cz ct (j₂, alC (D := D) v) := by
    have h4 := congrArg (fun z : ℝ × ℤ × ℕ => z.2.2) h3
    have h5 := Encodable.encode_injective h4
    rw [hg, hg'] at h5
    exact h5
  set Dom : Set (Fin (p + 1) → ℝ) :=
    {x | (((j₂, v), x) : (ℕ × ELab I p) × (Fin (p + 1) → ℝ)) ∈
      hitP (RdE D GD D.hlab Pc hlq Bq hLq) ν (lab := lab) S
        (measurable_binE D Wf GD Pc hlq Bq hd UseFr ρb cz ct) Ap (GdV D Gd) i j₂ ∧
        zrP (RdE D GD D.hlab Pc hlq Bq hLq) j₂ ((j₂, v), x) ∈ Rs j₂} with hDom
  have hDm : MeasurableSet Dom := by
    have h4 : Measurable fun x : Fin (p + 1) → ℝ => (((j₂, v), x) : (ℕ × ELab I p) × _) :=
      measurable_prodMk_left
    exact (h4 (measurableSet_hitP _ ν S _ hAp (measurableSet_GdV D D.hlab H.hGdm) i j₂)).inter
      (((measurable_zrP _ j₂).comp h4) (hRs j₂))
  have hk := k₁ j₂ hj
  have hPBv := hPB i v ⟨hvA, hv.1⟩ v' ⟨hvA', hv'.1⟩
  have key := mix_pair85 (GD := GD) (hp1 := hp1) (hLq := hLq) hC₈ hCσ hCα hCs hSu hLem hv hv' hrp
    hrp1 hPBv hcz hct hcell hDm (fun x hx => (hHit i j₂ hj v x
    hx.1 hx.2).1) k₀ (hk.trans (min_le_left _ _)) k₂
    (hk.trans (min_le_right _ _))
  have keyL := Sat18Mix.mix_lift85 (GD := GD) (hp1 := hp1) (hLq := hLq) hC₈ hCσ hCα hCs hSu hLft hv
    hv' hrp hrp1 hPBv hcz hct hcell (Dom := Dom) (fun x hx => (hHit i j₂ hj v x hx.1 hx.2).1) k₀
    (hk.trans (min_le_left _ _)) k₂ (hk.trans (min_le_right _ _))
  refine ⟨fun x => ofS D GD Pc hlq Bq hLq v' (PhiP D Wf GD Pc hlq Bq hp1 j₂ (j₂, alC (D := D) v)
    (j₂, alC (D := D) v') (toS D GD Pc hlq Bq hLq v x)), ?_, key.1, ?_⟩
  · exact measurable_ofPhi (GD := GD) (hp1 := hp1) (hLq := hLq) j₂ v v'
  rintro x hx ω rfl hω a' rfl q' rfl
  have hxD : x ∈ Dom := ⟨hx, hω⟩
  have h4 := (read_outP (hfull i) (hitP_sub _ ν S _ Ap _ i j₂ hx)).2
  obtain ⟨hhit, hmar⟩ := hHit i j₂ hj v x hx hω
  obtain ⟨hdi, htr, -⟩ := key.2 x hxD
  set z' := ofS D GD Pc hlq Bq hLq v' (PhiP D Wf GD Pc hlq Bq hp1 j₂ (j₂, alC (D := D) v)
    (j₂, alC (D := D) v') (toS D GD Pc hlq Bq hLq v x)) with hz'
  -- the marked point of the partner is a point of the closed cube of `v'`
  have hqe : evB D Wf Pc.D (DmL Pc.D lq hlq Bq) (glE D Wf Pc.D (DmL Pc.D lq hlq Bq) (j₂, v'))
      (PhiM D Wf GD Pc hlq Bq hp1 hLq j₂ (zrP (RdE D GD D.hlab Pc hlq Bq hLq) j₂ ((j₂, v), x),
        glE D Wf Pc.D (DmL Pc.D lq hlq Bq) (j₂, v'))) =
      (RdE D GD D.hlab Pc hlq Bq hLq).ev (v', z') := by
    have h5 := ev_eq_evB (enlMix D Pc.D (DmL Pc.D lq hlq Bq)
      (measurable_eMix GD D.hlab Pc (DmL Pc.D lq hlq Bq) hlq) hLq) hv'.1 z'
    refine Eq.trans ?_ h5.symm
    rw [hz', ofS, zcC_czI _ hv'.1, hg', PhiM, h4]
    rfl
  have hz01 : z' ∈ Icc (0 : Fin (p + 1) → ℝ) 1 := ⟨fun k => by
    have h7 := abs_le.1 ((dist_le_pi_dist _ _ k).trans hdi)
    have := (hmar k).1
    simp only [Pi.zero_apply]; linarith [h7.2], fun k => by
    have h7 := abs_le.1 ((dist_le_pi_dist _ _ k).trans hdi)
    have := (hmar k).2
    simp only [Pi.one_apply]; linarith [h7.1]⟩
  -- the marked point of the source
  have hsrc : secAtJ I.G j₂ (zrP (RdE D GD D.hlab Pc hlq Bq hLq) j₂ ((j₂, v), x)) =
      (RdE D GD D.hlab Pc hlq Bq hLq).ev (v, x) := by
    show I.G.sec (SL2.aSL (-(j₂ : ℝ)) • SL2.aSL (j₂ : ℝ) • _) = _
    rw [smul_smul, SL2.aSL_mul, neg_add_cancel, SL2.aSL_zero, one_smul]
    exact hhit.sec
  rw [hqe]
  have hΩ1 : |I.G.V.Ωf (I.G.dev (secAtJ I.G j₂ (zrP (RdE D GD D.hlab Pc hlq Bq hLq) j₂ ((j₂, v),
      x)))).1
      (I.G.dev ((RdE D GD D.hlab Pc hlq Bq hLq).ev (v', z'))).2 - 1| ≤ 1 / 2 := by
    have h5 := (hPBv.near x hhit.cube).1
    have h6 := hPBv.cmpl'
    have h7 := snd_const h6 z' x
    rw [ev_atlE (hlab := D.hlab) hv.1, ev_atlE (hlab := D.hlab) hv'.1] at h5
    rw [ev_atlE (hlab := D.hlab) hv'.1, ev_atlE (hlab := D.hlab) hv'.1] at h7
    rw [hsrc, h7]
    refine hpos _ hhit.mem _ ?_
    have h8 : dist (I.G.dev ((RdE D GD D.hlab Pc hlq Bq hLq).ev (v, x)))
      (I.G.dev ((RdE D GD D.hlab Pc hlq Bq hLq).ev (v', x))) < rp := h5
    rw [Prod.dist_eq] at h8
    rw [← dist_eq_norm, dist_comm]
    exact (le_max_right _ _).trans_lt h8
  refine ⟨(cmp_glE _).2 hv'.1, ?_, ?_, ?_, by rw [hg']; exact h0, hz01, rfl, hΩ1, ?_, ?_⟩
  · have h5 := (hPB i v' ⟨hvA', hv'.1⟩ v' ⟨hvA', hv'.1⟩).mem z' hz01
    rw [ev_atlE (hlab := D.hlab) hv'.1] at h5
    exact hKf h5
  · rw [hsrc]; exact htr
  · have h5 := (abs_le.1 hΩ1).1
    show 0 < I.G.V.Ωf (I.G.dev (secAtJ I.G j₂ _)).1 _
    linarith
  · rw [hg']
    refine hcell.trans (congrArg _ ?_)
    rw [Sat17Com.bSr, h4]
  · exact keyL x hxD

set_option maxHeartbeats 1000000 in
/-- **the partner of a retained source is on its sheet and has its ergodic measure**, for almost
every
matched pair of labels at almost every cube coordinate of the source (tex 2322–2324, 3224–3246,
4247–4291); `hsat` is `ae_sat` -/
theorem prLab_mix {UseFr : Prop} {ρb cz ct : ℝ} (hcz : 0 < cz) (hct : 0 < ct)
    (H : StageSrc D GD D.hlab Pc lq hlq Bq top ν S Gd) (hp : p = dw + 1)
    {Kp : ℕ} {Ap : Fin Kp → Set (ELab I p)} (hAp : ∀ i, MeasurableSet (Ap i))
    (hfull : ∀ i, Ap i ⊆ (RdE D GD D.hlab Pc hlq Bq hLq).full)
    {Rs : ℕ → Set (unitAreaLocus A)} (hRs : ∀ j, MeasurableSet (Rs j)) {j₀ : ℕ}
    {Kb L Vt : Set I.G.Mt} {Cq c₀ Cα Cs : ℝ} {Bad : ℕ → Set (unitAreaLocus A)}
    {C₈ Cσ δ r₁ θ₁ : ℝ} (hC₈ : 0 ≤ C₈) (hCσ : 0 ≤ Cσ) (hCα : 0 ≤ Cα) (hCs : 0 ≤ Cs)
    (hSu : SupplyN I FI Fl hr1 ℓ Kb L Cq c₀ Bad C₈ Cσ δ r₁ θ₁)
    (hSU : Sat17Com.SupplyU I FI Fl hr1 ℓ Kb L Cq c₀ Bad C₈ Cσ δ r₁ θ₁)
    {ρs δm c₁ C₂ r₂ θ₂ : ℝ} {CT : ℝ≥0} (hLem : Lem85 I.G Kb L Vt ρs δm c₁ C₂ r₂ θ₂ CT)
    (hLft : Sat17Com.LiftAll I.G Kb L ρs δm c₁ C₂ r₂ θ₂)
    {rp : ℝ} (hrp : rp ≤ r₂) (hrp1 : rp ≤ r₁) (hKf : Kb ⊆ fdom I.G)
    (hpos : ∀ q ∈ Kb, ∀ y' : Fin I.G.V.dV → ℝ, ‖y' - (I.G.dev q).2‖ < rp →
      |I.G.V.Ωf (I.G.dev q).1 y' - 1| ≤ 1 / 2)
    (hPB : ∀ i, ∀ v ∈ Ap i ∩ GsE D Wf Pc hlq Bq, ∀ v' ∈ Ap i ∩ GsE D Wf Pc hlq Bq,
      PairBd (atlE D Wf GD Pc hlq Bq hp1 hLq) Kb ρs rp δm c₁ C₂ (trL (I := I) v) (trL (I := I) v'))
    (hHit : ∀ i j, j₀ ≤ j → ∀ v x, (((j, v), x) : (ℕ × ELab I p) × (Fin (p + 1) → ℝ)) ∈
        hitP (RdE D GD D.hlab Pc hlq Bq hLq) ν (lab := lab) S
          (measurable_binE D Wf GD Pc hlq Bq hd UseFr ρb cz ct) Ap (GdV D Gd) i j →
      zrP (RdE D GD D.hlab Pc hlq Bq hLq) j ((j, v), x) ∈ Rs j →
        MixHit D Wf GD Pc hlq Bq hp1 FI Fl hr1 ℓ Kb L Cq c₀ Cα Cs Bad hLq j v x ∧
        ∀ k, δm ≤ x k ∧ x k ≤ 1 - δm)
    (k₀ : (1 + cRl I.G.V Cs) * (I.G.V.dV * (cz + ct)) ≤ 1 / 2)
    (k₂ : cMix I.G.V Cs C₈ Cα * (cz + ct) ≤ θ₂)
    (k₁ : ∀ j, j₀ ≤ j →
      Cσ * Real.exp (-(δ * j)) * (cMix I.G.V Cs C₈ Cα * (cz + ct)) ≤ min θ₁ θ₂)
    (i : Fin Kp) (j : ℕ) (hj : j₀ ≤ j) (m : ℤ)
    (hsat : ∀ᵐ v ∂(lawP (RdE D GD D.hlab Pc hlq Bq hLq) ν (lab := lab) S (Ap i) (GdV D Gd) j),
      volume (Icc (0 : Fin (p + 1) → ℝ) 1 ∩ {z | (v, z) ∉
        outP (RdE D GD D.hlab Pc hlq Bq hLq) (Ap i) (GdV D Gd) j}) = 0) :
    ∀ᵐ q ∂(lawP (RdE D GD D.hlab Pc hlq Bq hLq) ν (lab := lab) S
      (Ap i) (GdV D Gd) j ⊗ₘ matchKernel (lawP (RdE D GD D.hlab Pc hlq Bq hLq) ν (lab := lab) S
        (Ap i) (GdV D Gd) j) (measurable_psiP (measurable_binE D Wf GD Pc hlq Bq hd UseFr ρb cz ct)
          m)),
    ∀ᵐ x ∂(volume.restrict (Icc (0 : Fin (p + 1) → ℝ) 1)),
      (q.1, x) ∈ hitP (RdE D GD D.hlab Pc hlq Bq hLq) ν (lab := lab) S
        (measurable_binE D Wf GD Pc hlq Bq hd UseFr ρb cz ct) Ap (GdV D Gd) i j →
      ∀ ω, zrP (RdE D GD D.hlab Pc hlq Bq hLq) j (q.1, x) = ω → ω ∈ Rs j →
      ∀ a', glE D Wf Pc.D (DmL Pc.D lq hlq Bq) q.2 = a' →
      ∀ q', evB D Wf Pc.D (DmL Pc.D lq hlq Bq) a' (PhiM D Wf GD Pc hlq Bq hp1 hLq j (ω, a')) = q' →
      D.cmpOf a'.2 ∈ I.G.completeC ∧ I.G.sec (I.G.pr q') = q' ∧
        Sat13Rel.trMat I.G j q' = Sat13Rel.trMat I.G j (secAtJ I.G j ω) ∧
        0 < I.G.V.Ωf (rows I.G j ω).1 (I.G.dev q').2 ∧
        StageMixedV7.projM (mixFt I.G (atl D Wf) hd
          (mvU I (atl D Wf) D.lbl Pc.D (DmL Pc.D lq hlq Bq) hd) a') *ᵥ
          rowCast I.G hd (labRow I.G (atl D Wf) a') = rowCast I.G hd (labRow I.G (atl D Wf) a') ∧
        (lab (SL2.aSL (j : ℝ) • I.G.pr q') univ = 1 ∧
          D.LC.code (lab (SL2.aSL (j : ℝ) • I.G.pr q')) = D.LC.code (lab ω)) ∧
        (∀ hp1 : p + 1 ≤ I.G.V.dV - 1, (ω, a') ∈ Sat17Com.prU D Wf GD Pc hlq Bq hp1 hLq j) ∧
        |I.G.V.Ωf (rows I.G j ω).1 (I.G.dev q').2 - 1| ≤ 1 / 2 ∧
        lcE D Wf Pc hlq Bq hd UseFr ρb cz ct a' =
          lcE D Wf Pc hlq Bq hd UseFr ρb cz ct (Sat17Com.bSr D Wf GD Pc hlq Bq hLq j ω) ∧
        Sat17Com.LiftSeg (I.G.sec ω) (I.G.sec (SL2.aSL (j : ℝ) • I.G.pr q')) := by
  have hb := measurable_binE D Wf GD Pc hlq Bq hd UseFr ρb cz ct
  have hc := ae_lawP_label (hd := hd) (hLq := hLq) (Wf := Wf) H hp (hAp i) (hfull i) j
  filter_upwards [prSet_mix hcz hct H hp hAp hfull hRs hC₈ hCσ hCα hCs hSu hLem hLft hrp hrp1 hKf
    hpos hPB hHit k₀ k₂ k₁ i j hj m, Rel24.PatchIn.ae_fst_compProd hc,
    Rel24.PatchIn.ae_snd_match (measurable_psiP hb m) hc,
    ae_matchKernel_fiber _ (measurable_psiP hb m),
    Rel24.PatchIn.ae_snd_match (measurable_psiP hb m) hsat,
    Sat17Com.prU_mix (hp1 := hp1) hcz hct H hp hAp hfull hC₈ hCσ hCα hCs hSU hrp1 hPB hHit k₀
      (fun j hj => (k₁ j hj).trans (min_le_left _ _)) i j hj m] with q h h1 h2 h3 h6 hU
  obtain ⟨Φ', hΦm, hexp, h⟩ := h
  have hO := measurableSet_outP (RdE D GD D.hlab Pc hlq Bq hLq) (hAp i)
    (measurableSet_GdV D D.hlab H.hGdm) j
  have hE : MeasurableSet (Icc (0 : Fin (p + 1) → ℝ) 1 ∩ {z | (q.2, z) ∉
      outP (RdE D GD D.hlab Pc hlq Bq hLq) (Ap i) (GdV D Gd) j}) :=
    measurableSet_Icc.inter (measurable_prodMk_left hO.compl)
  have hnull := hexp.volume_le hΦm hE
  rw [h6, mul_zero, nonpos_iff_eq_zero] at hnull
  refine ae_restrict_of_ae ?_
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 hnull] with x hxn hx ω hω hR a' ha' q' hq'
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10⟩ := h x hx ω hω hR a' ha' q' hq'
  have hy' : (q.2, Φ' x) ∈ outP (RdE D GD D.hlab Pc hlq Bq hLq) (Ap i) (GdV D Gd) j := by
    by_contra hn
    exact hxn ⟨⟨hx, hω.symm ▸ hR⟩, c6, hn⟩
  obtain ⟨l1, p1⟩ := lbl_outP H hp (hfull i) (hitP_sub _ ν S _ Ap _ i j hx)
  obtain ⟨l2, p2⟩ := lbl_outP H hp (hfull i) hy'
  have e2 : zrP (RdE D GD D.hlab Pc hlq Bq hLq) j (q.2, Φ' x) = SL2.aSL (j : ℝ) • I.G.pr q' := by
    rw [c7]; rfl
  rw [hω] at l1 p1
  rw [e2] at l2 p2
  -- the labels of a matched pair have the same code
  have hg : glE D Wf Pc.D (DmL Pc.D lq hlq Bq) q.1 = (q.1.1, alC (D := D) q.1.2) := glE_of h1.1.1
  have hg' : glE D Wf Pc.D (DmL Pc.D lq hlq Bq) q.2 = (q.2.1, alC (D := D) q.2.2) := glE_of h2.1.1
  have h4 : D.LC.code (D.lbl (glE D Wf Pc.D (DmL Pc.D lq hlq Bq) q.2).2) =
      D.LC.code (D.lbl (glE D Wf Pc.D (DmL Pc.D lq hlq Bq) q.1).2) :=
    congrArg (fun z : ℝ × ℤ × ℕ => z.1) h3
  rw [hg, hg'] at h4
  dsimp only at h4
  rw [l1, l2] at h4
  refine ⟨c1, c2, c3, c4, c5, ⟨p2.measure_univ, ?_⟩, fun _ => ha' ▸ hU x hx ω hω hR, c8, c9, c10⟩
  have ib : ∀ {η : Measure (unitAreaLocus A)}, IsProbabilityMeasure η →
      IsProbabilityMeasure (bwd j η) := fun {η} hη =>
    ⟨by rw [bwd, Measure.map_apply (measurable_aSL j) MeasurableSet.univ, preimage_univ,
      hη.measure_univ]⟩
  have h5 := congrArg D.LC.dec h4
  rw [D.LC.dec_code _ (ib p2), D.LC.dec_code _ (ib p1)] at h5
  rw [bwd_inj h5]

end Pair

section TopO

/-- **The patches are those of Lemma 8.5** (tex 2943–2957, 3204–3260, 4170–4201, 4247–4288): `phi`
(D) the partner is the explicit partner `PhiM`; `ex`: a compact set `Kb` (C) of marked points with
the bounds (C) of the pairs of labels of a patch (`Sat15Com.PairBd`), the bounds `C₈, C_σ` of the
correction off the exceptional sets `Bad` (proved: `Sat16Com.SupplyN`), the facts `MixHit` with the
margin at the retained hits, and the two inequalities (C) that bind the meshes -/
structure PatchMade {D : AtlasData I.G lab Wst p} {Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) →
    ℝ)}
    {GD : GeomData I} {Pc : CaseParam.PCoord I (Lbl I) dw dq}
    {lq : Lbl I → I.G.Cmp × (Fin I.G.V.dV → ℝ) → Fin dq → ℝ}
    {hlq : Measurable fun x : Lbl I × (I.G.Cmp × (Fin I.G.V.dV → ℝ)) => lq x.1 x.2}
    {Bq : Lbl I → Matrix (Fin dq) (Fin (dq - 1)) ℝ} (hp1 : p + 1 ≤ I.G.V.dV - 1)
    {K : DiscreteConstants} {hd : K.d = I.G.V.dV} {ν : Measure (unitAreaLocus A)}
    [IsFiniteMeasure ν] {S : Set (Measure (unitAreaLocus A))} [Fact (ν (lab ⁻¹' S) ≠ 0)]
    {Gd : Set (unitAreaLocus A)} {UseFr : Prop} {ρb cz ct : ℝ} {Rs : ℕ → Set (unitAreaLocus A)}
    {j₀ : ℕ} (FI : FlatInputs I.G) (Fl : ∀ k, k ≤ I.G.V.N - 2 → FlatBundle FI 0 → bSub FI k)
    {r : ℕ} (hr1 : r + 1 ≤ I.G.V.N - 2) (ℓ : ℕ)
    (Q : MixPatchIn D Wf GD D.hlab Pc hlq Bq hd UseFr ρb cz ct ν S Gd Rs j₀) : Prop where
  phi : ∀ i N j, Q.Φg i N j = PhiM D Wf GD Pc hlq Bq hp1 Q.hLq j
  ex : ∃ (Kb L : Set I.G.Mt) (Cq c₀ Cα Cs ρs δm c₁ C₂ C₈ Cσ δ r₁ θ₁ : ℝ)
    (Bad : ℕ → Set (unitAreaLocus A)), IsCompact Kb ∧ Kb ⊆ fdom I.G ∧ IsCompact L ∧
    0 < ρs ∧ 0 < δm ∧ 0 < c₁ ∧ 0 ≤ C₈ ∧ 0 ≤ Cσ ∧ 0 ≤ Cα ∧ 0 ≤ Cs ∧ 0 < δ ∧
    SupplyN I FI Fl hr1 ℓ Kb L Cq c₀ Bad C₈ Cσ δ r₁ θ₁ ∧
    (∀ i, ∀ v ∈ Q.Ap i ∩ GsE D Wf Pc hlq Bq, ∀ v' ∈ Q.Ap i ∩ GsE D Wf Pc hlq Bq,
      PairBd (atlE D Wf GD Pc hlq Bq hp1 Q.hLq) Kb ρs r₁ δm c₁ C₂ (trL (I := I) v)
        (trL (I := I) v')) ∧
    (∀ i j, j₀ ≤ j → ∀ v x, (((j, v), x) : (ℕ × ELab I p) × (Fin (p + 1) → ℝ)) ∈ Q.Hc i j →
      zrP Q.R j ((j, v), x) ∈ Rs j →
        MixHit D Wf GD Pc hlq Bq hp1 FI Fl hr1 ℓ Kb L Cq c₀ Cα Cs Bad Q.hLq j v x ∧
        ∀ k, δm ≤ x k ∧ x k ≤ 1 - δm) ∧
    (1 + cRl I.G.V Cs) * (I.G.V.dV * (cz + ct)) ≤ 1 / 2 ∧
    ∀ j, j₀ ≤ j → Cσ * Real.exp (-(δ * j)) * (cMix I.G.V Cs C₈ Cα * (cz + ct)) ≤ θ₁

/-- the bounds of a pair of labels hold with a larger radius -/
lemma pairBd_mono {G : Cover (g := g) (κ := κ) μ}
    {Wf : G.Cmp → Submodule ℝ (Fin (G.V.dV - 1) → ℝ)} {q : ℕ} {P : PlaqueAtlas G Wf q}
    {K : Set G.Mt} {ρ r r' δ c₁ C₂ : ℝ} {a a' : P.𝒜} (hr : r ≤ r')
    (h : PairBd P K ρ r δ c₁ C₂ a a') : PairBd P K ρ r' δ c₁ C₂ a a' :=
  { h with near := fun z hz => ⟨(h.near z hz).1.trans_le hr, (h.near z hz).2⟩ }

set_option maxHeartbeats 1000000 in
/-- **The patches of a mixed stage, constants in the order of the choices** (constructed; tex
2943–2957, 3204–3260, 4247–4288): **The patches of a mixed stage**, with the number `Kp` of the
patches and the constant `C_T` named before the bound `c⋆` of the meshes, and with the statement
that the partner lies on the sheet of its source -/
theorem exists_mixPatchO [𝔐.CoverFacts] (hg : 2 ≤ g)
    (hκ : ∀ i, 1 ≤ κ i) (x₀ : unitAreaLocus A)
    (hμ : IsAffineInvariantMeasure (abelianPeriodDim g m) A μ)
    (herg : ErgodicSMul SL(2, ℝ) (unitAreaLocus A) μ)
    (hsupp : μ.support = closure (MulAction.orbit SL(2, ℝ) x₀))
    (hdich : BackwardMoments.SupportDichotomy g κ A 𝔐 x₀)
    (huniq : BackwardMoments.AffineUnique g κ A x₀ μ)
    (hlen : ∀ x : unitAreaLocus A, ∀ r ∈ Icc (0 : ℝ) 1,
      Real.exp (-1) * 𝔐.sys (x : X) ≤ 𝔐.sys ((SL2.aSL (-r) • x : unitAreaLocus A) : X))
    (I : StratumInputs 𝔐 μ) (FI : FlatInputs I.G)
    (O : ∀ b, 2 * b ≤ I.G.V.N - 2 → OseledetsInput I b)
    (hrow : ∀ q : I.G.Mt, I.G.harmQ q (I.G.dev q).2 ≤ 1)
    (ν : Measure (unitAreaLocus A)) [IsProbabilityMeasure ν]
    (hU : ∀ s : ℝ, ν.map (fun y => SL2.uSL s • y) = ν)
    (hsys : ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ j : ℕ,
      ∫⁻ y, 𝔐.sysInv (3 / 2) y ∂(ν.map fun y => SL2.aSL (-(j : ℝ)) • y) ≤ C)
    (hheight : ∀ N ∈ 𝔐.excludedLoci x₀, ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ j : ℕ,
      ∫⁻ y, 𝔐.height hg hκ N y ∂(ν.map fun y => SL2.aSL (-(j : ℝ)) • y) ≤ C)
    (hgood : ∀ᵐ x ∂ν, x ∈ I.G.good)
    {δ cy : {c : ℝ // 0 < c}} {Cy : ℝ≥0} (hY : YTail I ν δ cy Cy) (hδ1 : δ.1 ≤ 1)
    {Fl : ∀ k, k ≤ I.G.V.N - 2 → FlatBundle FI 0 → bSub FI k} {Kc : ℕ → Set (unitAreaLocus A)}
    {Γm Γp : ℕ → ℝ} (hRd : FlagFlow.DiagCharts I FI Fl Kc Γm Γp)
    (hgap : ∀ i ≤ (I.G.V.N - 2) / 2, Γm i + Γp i < 2 * (I.Λ i + 1))
    (hFl : FlagE I FI ν Kc Γm Γp Fl)
    {ℓ r : ℕ} (hℓ : 2 * (ℓ + 1) ≤ I.G.V.N - 2) (hr : r + (ℓ + 1) = I.G.V.N - 2)
    (hr1 : r + 1 ≤ I.G.V.N - 2)
    (I7 : Sec7Inputs I.G) (hι : SecIotaBdd I.G) (hιs : Sat11Mix.SecIso I.G)
    (hlb : SysLB 𝔐 μ) (hsh : ShearBound 𝔐 I.G)
    {Wst : Measure (unitAreaLocus A) → I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)}
    (D : AtlasData I.G lab Wst p) (Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ))
    (GD : GeomData I) (Pc : CaseParam.PCoord I (Lbl I) dw dq)
    {lq : Lbl I → I.G.Cmp × (Fin I.G.V.dV → ℝ) → Fin dq → ℝ}
    (hlq : Measurable fun x : Lbl I × (I.G.Cmp × (Fin I.G.V.dV → ℝ)) => lq x.1 x.2)
    (Bq : Lbl I → Matrix (Fin dq) (Fin (dq - 1)) ℝ) (hp : p = dw + 1)
    (hp1 : p + 1 ≤ I.G.V.dV - 1) {C₀ : Set I.G.Mt} (hC₀ : IsCompact C₀)
    (hC₀f : C₀ ⊆ interior (fdom I.G)) :
    ∃ (Lq : ℝ) (hLq : 0 < Lq), ∃ δ₀ > 0, ∀ δm > 0, δm ≤ δ₀ →
    ∀ {L : Set I.G.Mt}, IsCompact L → L ⊆ interior (fdom I.G) →
    ∀ {Cq c₀ Cα Cs : ℝ}, 0 ≤ Cq → 0 ≤ c₀ → 0 ≤ Cα → 0 ≤ Cs → ∀ {ε : ℝ≥0∞}, ε ≠ 0 →
    ∃ (Bad : ℕ → Set (unitAreaLocus A)) (j₁ : ℕ), (∀ j, j₁ ≤ j → ν (Bad j) ≤ ε) ∧
    ∃ (Kp : ℕ) (CT : ℝ≥0), ∃ cs > 0, ∀ {K : DiscreteConstants} (hd : K.d = I.G.V.dV) (UseFr : Prop)
        (ρb : ℝ) {cz ct : ℝ},
      0 < cz → 0 < ct → cz + ct ≤ cs →
    ∀ {S : Set (Measure (unitAreaLocus A))} [Fact (ν (lab ⁻¹' S) ≠ 0)]
      {Gd : Set (unitAreaLocus A)} {top : Prop}
      (H : StageSrc D GD D.hlab Pc lq hlq Bq top ν S Gd),
    ∀ {Rs : ℕ → Set (unitAreaLocus A)}, (∀ j, MeasurableSet (Rs j)) → ∀ {j₀ : ℕ},
      (∀ j, j₀ ≤ j → ∀ ω ∈ Rs j, ω ∈ GdV D Gd → SL2.aSL (-(j : ℝ)) • ω ∈
          (RdE D GD D.hlab Pc hlq Bq hLq).hitS (RdE D GD D.hlab Pc hlq Bq hLq).full →
        SrcHit D Wf GD Pc hlq Bq hLq FI Fl hr1 ℓ univ L Cq c₀ Cα Cs δm Bad j ω) →
    ∀ {px₀ : (ℕ × (atl D Wf).𝒜) × (Fin p → ℝ) → ℕ}, Measurable px₀ → ∀ {N₀ : ℕ},
      (∀ y, px₀ y < N₀) →
    ∀ {Cc : Set (unitAreaLocus A)}, I.G.sec '' Cc ⊆ C₀ → ∀ {εunc : ℝ≥0∞},
      (∀ᶠ N : ℕ in atTop, ∑ j ∈ Finset.Icc 1 N,
        stageMeas ν lab S {ω | SL2.aSL (-(j : ℝ)) • ω ∉ Cc} ≤ N * εunc) →
    ∃ Q : MixPatchIn D Wf GD D.hlab Pc hlq Bq hd UseFr ρb cz ct ν S Gd Rs j₀,
      Q.Lq = Lq ∧ Q.px₀ = px₀ ∧ Q.N₀ = N₀ ∧ Q.Cc = Cc ∧ Q.εunc = εunc ∧
        PatchMade hp1 FI Fl hr1 ℓ Q ∧ Q.Kp = Kp ∧ Q.CT = CT ∧
        ∀ {hνM : ν (μ.support)ᶜ = 0}
          {hνC : ∀ᵐ x ∂ν, ∀ q : I.G.Mt, I.G.pr q = x → I.G.comp q ∈ I.G.completeC} {Bst : ℝ}
          (Rc : ChartRestV2 (atl D Wf) (stageMeas ν lab S) (StageMixedV6.W0 A) Bst),
          LabelData ν lab → MeasurableSet S → ∀ (i : Fin Q.Kp) (N j : ℕ), j₀ ≤ j →
          ∀ᵐ x ∂(((stageMeas ν lab S).restrict (patchHs
            ((Q.M (hνM := hνM) (hνC := hνC) H hp Rc).ιp i)
            ((Q.M (hνM := hνM) (hνC := hνC) H hp Rc).Hcp i) j)) ⊗ₘ
            ((Q.M (hνM := hνM) (hνC := hνC) H hp Rc).κp i N j).comap
              ((Q.M (hνM := hνM) (hνC := hνC) H hp Rc).v i N j)
              ((Q.M (hνM := hνM) (hνC := hνC) H hp Rc).measurable_v
                (fun _ => measurable_const) i N j)), x.1 ∈ Rs j → x ∈ prSet Q i N j := by
  obtain ⟨Kb, hKb, hKbf, L₀, hL₀, hside⟩ := exists_side_cube_E I7 hι hC₀ hC₀f
    (enlMix D Pc.D (DmL Pc.D lq hlq Bq) (measurable_eMix GD D.hlab Pc (DmL Pc.D lq hlq Bq) hlq)
      one_pos)
  obtain ⟨ρs, hρs, δ₀, hδ₀, c₁, hc₁, C₂, hC₂, hpat⟩ :=
    exists_patch85_E I7 hι hιs D Wf GD Pc hlq Bq hp1 hL₀ (hKb.union hC₀)
  refine ⟨L₀, hL₀, δ₀, hδ₀, ?_⟩
  intro δm hδm hδle L hL hLf Cq c₀ Cα Cs hCq hc₀ hCα hCs ε hε
  obtain ⟨r₂, hr₂, θ₂, hθ₂, CT, hLem, hLft, -⟩ := Sat17Com.exists_lem85S hlb hsh (hKb.union hC₀) hL
      hLf isOpen_univ
    (subset_univ L) hρs hδm hc₁ hC₂.le
  obtain ⟨C₈, Cσ, j₁, Bad, hC₈, hCσ, hBad, r₁, hr₁, θ₁, hθ₁, hSu, hSU⟩ :=
    Sat17Com.exists_supplyNU hg hκ x₀ hμ
    herg hsupp hdich
    huniq hlen I FI O hrow ν hU hsys hheight hgood hY hδ1 hRd hgap hFl hℓ hr hr1
    (hKb.union hC₀) hL hCq hc₀ hε
  refine ⟨Bad, j₁, hBad, ?_⟩
  obtain ⟨r₃, hr₃, hpos⟩ := exists_pos_pair I.G (hKb.union hC₀)
  obtain ⟨Kp, B, hB, hBu, hPB⟩ := hpat δm hδle (min (min r₁ r₂) r₃) (lt_min (lt_min hr₁ hr₂) hr₃)
  have hrp1 : min (min r₁ r₂) r₃ ≤ r₁ := (min_le_left _ _).trans (min_le_left _ _)
  have hrp2 : min (min r₁ r₂) r₃ ≤ r₂ := (min_le_left _ _).trans (min_le_right _ _)
  have hKf : Kb ∪ C₀ ⊆ fdom I.G := union_subset (hKbf.trans interior_subset)
    (hC₀f.trans interior_subset)
  have hM := cMix_nonneg I.G.V hCs hC₈ hCα
  have hθ0 : 0 ≤ 1 + cRl I.G.V Cs := by have := cRl_nonneg I.G.V hCs; linarith
  have hdV0 : (0 : ℝ) ≤ I.G.V.dV := Nat.cast_nonneg _
  have hθm : 0 < min θ₁ θ₂ := lt_min hθ₁ hθ₂
  set a₁ := (1 + cRl I.G.V Cs) * I.G.V.dV with ha₁
  set a₂ := cMix I.G.V Cs C₈ Cα with ha₂
  have ha10 : 0 ≤ a₁ := mul_nonneg hθ0 hdV0
  have hs1 : 0 < 1 / (2 * (a₁ + 1)) := by positivity
  have hs2 : 0 < min θ₁ θ₂ / ((Cσ + 1) * (a₂ + 1)) := by positivity
  refine ⟨Kp, CT, min (1 / (2 * (a₁ + 1))) (min θ₁ θ₂ / ((Cσ + 1) * (a₂ + 1))), lt_min hs1 hs2, ?_⟩
  intro K hd UseFr ρb cz ct hcz hct hcs S _ Gd top H Rs hRs j₀ hsrc px₀ hpx₀ N₀ hN₀ Cc hCc εunc hun
  have hcc : 0 < cz + ct := add_pos hcz hct
  have k₀ : (1 + cRl I.G.V Cs) * (I.G.V.dV * (cz + ct)) ≤ 1 / 2 := by
    have h1 := hcs.trans (min_le_left _ _)
    rw [le_div_iff₀ (by positivity)] at h1
    calc _ = a₁ * (cz + ct) := by rw [ha₁]; ring
      _ ≤ 1 / 2 := by nlinarith
  have kk : (Cσ + 1) * (a₂ * (cz + ct)) ≤ min θ₁ θ₂ := by
    have h1 := hcs.trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at h1
    refine le_trans ?_ h1
    have h2 : 0 ≤ (Cσ + 1) * (cz + ct) := by positivity
    nlinarith
  have ka : 0 ≤ a₂ * (cz + ct) := mul_nonneg hM hcc.le
  have k₂ : a₂ * (cz + ct) ≤ θ₂ := by
    refine le_trans ?_ (kk.trans (min_le_right _ _))
    nlinarith
  have k₁ : ∀ j : ℕ, j₀ ≤ j → Cσ * Real.exp (-(δ.1 * j)) * (a₂ * (cz + ct)) ≤ min θ₁ θ₂ := by
    intro j _
    have h1 : Real.exp (-(δ.1 * j)) ≤ 1 := Real.exp_le_one_iff.2 (by
      have : 0 ≤ δ.1 * j := mul_nonneg δ.2.le (Nat.cast_nonneg j)
      linarith)
    calc _ ≤ Cσ * 1 * (a₂ * (cz + ct)) := by gcongr
      _ ≤ (Cσ + 1) * (a₂ * (cz + ct)) := by nlinarith
      _ ≤ _ := kk
  let R := RdE D GD D.hlab Pc hlq Bq hL₀
  let Ap : Fin Kp → Set (ELab I p) := fun i => B i ∩ cubK R Kb
  have hAp : ∀ i, MeasurableSet (Ap i) := fun i =>
    (hB i).inter (measurableSet_cubK R hKb.measurableSet)
  have hfull : ∀ i, Ap i ⊆ R.full := fun i v hv => hv.2.1
  have hmono : cubK R Kb ⊆ cubK R (Kb ∪ C₀) := fun v hv => ⟨hv.1, by
    have hsub : {z | z ∈ Ib (p + 1) ∧ R.ev (v, z) ∉ Kb ∪ C₀} ⊆
        {z | z ∈ Ib (p + 1) ∧ R.ev (v, z) ∉ Kb} := fun z hz => ⟨hz.1, fun h => hz.2 (Or.inl h)⟩
    exact measure_mono_null hsub hv.2⟩
  have hPB' : ∀ i, ∀ v ∈ Ap i ∩ GsE D Wf Pc hlq Bq, ∀ v' ∈ Ap i ∩ GsE D Wf Pc hlq Bq,
      PairBd (atlE D Wf GD Pc hlq Bq hp1 hL₀) (Kb ∪ C₀) ρs (min (min r₁ r₂) r₃) δm c₁ C₂
        (trL (I := I) v) (trL (I := I) v') := fun i v hv v' hv' => hPB i v ⟨⟨hv.1.1, hmono hv.1.2⟩,
            hv.2⟩ v'
      ⟨⟨hv'.1.1, hmono hv'.1.2⟩, hv'.2⟩
  have hHit : ∀ i j, j₀ ≤ j → ∀ v x, (((j, v), x) : (ℕ × ELab I p) × (Fin (p + 1) → ℝ)) ∈
        hitP (RdE D GD D.hlab Pc hlq Bq hL₀) ν (lab := lab) S
          (measurable_binE D Wf GD Pc hlq Bq hd UseFr ρb cz ct) Ap (GdV D Gd) i j →
      zrP (RdE D GD D.hlab Pc hlq Bq hL₀) j ((j, v), x) ∈ Rs j →
        MixHit D Wf GD Pc hlq Bq hp1 FI Fl hr1 ℓ (Kb ∪ C₀) L Cq c₀ Cα Cs Bad hL₀ j v x ∧
        ∀ k, δm ≤ x k ∧ x k ≤ 1 - δm := fun i j hj v x hy hR => by
    have hy1 := hitP_sub _ ν S _ Ap _ i j hy
    have h1 := (read_outP (hfull i) hy1).2
    have hG := hy1.2.2.1
    have hvA : v ∈ Ap i := hy1.1
    have hgE : v ∈ GsE D Wf Pc hlq Bq := by
      have h5 := (gsL_src (D := D) (Wf := Wf) (GD := GD) (hlab := D.hlab) (hLq := hL₀) (K :=
        Sat13Rel.K85 I.G) (hd := rfl) (H.hGd2 _ hG.1 j) hp).1
      rw [h1] at h5
      exact h5
    have hx01 : x ∈ Icc (0 : Fin (p + 1) → ℝ) 1 := by
      have h5 := R.hIb (secAtJ I.G j (zrP R j ((j, v), x))) (H.hGd2 _ hG.1 j).1.2
      rw [h1] at h5
      exact ⟨fun k => (h5 k (mem_univ k)).1, fun k => (h5 k (mem_univ k)).2.le⟩
    -- the source is a point of the closed cube, which lies in the compact set of the patches
    have hmem : secAtJ I.G j (zrP R j ((j, v), x)) ∈ Kb ∪ C₀ := by
      have h5 := (hPB' i v ⟨hvA, hgE⟩ v ⟨hvA, hgE⟩).mem x hx01
      rw [ev_atlE (hlab := D.hlab) hgE] at h5
      have h6 := R.ev_r (secAtJ I.G j (zrP R j ((j, v), x))) (H.hGd2 _ hG.1 j).1.2
      rw [h1] at h6
      rw [← h6]; exact h5
    have hhit : SL2.aSL (-(j : ℝ)) • zrP R j ((j, v), x) ∈ R.hitS R.full := by
      refine ⟨(I.G.smul_mem_support_iff _ _).2 (H.hGd2 _ hG.1 j).1.1, (H.hGd2 _ hG.1 j).1.2, ?_⟩
      show (R.r (secAtJ I.G j (zrP R j ((j, v), x)))).1 ∈ _
      rw [h1]; exact hfull i hvA
    have h2 := hsrc j hj _ hR hG hhit
    have h3 := mixHit_of_src (hp1 := hp1) (hCK := subset_rfl) hp (H.hGd2 _ hG.1 j)
      ({ h2 with mem := hmem } : SrcHit D Wf GD Pc hlq Bq hL₀ FI Fl hr1 ℓ (Kb ∪ C₀) L Cq c₀ Cα Cs δm
        Bad j _)
    have h4 := h2.marg
    rw [h1] at h3 h4
    exact ⟨h3, h4⟩
  refine ⟨{
    Lq := L₀
    hLq := hL₀
    Kp := Kp
    Ap := Ap
    hAp := hAp
    hfull := hfull
    px₀ := px₀
    hpx₀ := hpx₀
    N₀ := N₀
    hN₀ := hN₀
    Φg := fun _ _ j => PhiM D Wf GD Pc hlq Bq hp1 hL₀ j
    hΦg := fun _ _ j => measurable_PhiM D Wf GD Pc hlq Bq hp1 hL₀ j
    CT := CT
    hexp := fun i _ j hj m => hexp_mix hcz hct H hp hAp hfull hRs hC₈ hCσ hCα hCs hSu hLem
      hrp2 hrp1 hPB' hHit k₀ k₂ k₁ i j hj m
    Cc := Cc
    hcov := fun x hx hq => by
      have h1 := hside L₀ hL₀ le_rfl (I.G.sec x) (hCc (mem_image_of_mem _ hx)) hq
      obtain ⟨i, hi⟩ := mem_iUnion.1 (hBu ▸ mem_univ ((R.r (I.G.sec x)).1) :
        (R.r (I.G.sec x)).1 ∈ ⋃ i, B i)
      exact mem_iUnion.2 ⟨i, hi, h1⟩
    εunc := εunc
    hCc := hun }, rfl, rfl, rfl, rfl, rfl, ⟨fun _ _ _ => rfl, Kb ∪ C₀, L, Cq, c₀, Cα, Cs, ρs, δm,
        c₁,
      C₂, C₈, Cσ, δ.1, r₁, θ₁, Bad, hKb.union hC₀, hKf, hL, hρs, hδm, hc₁, hC₈, hCσ, hCα, hCs, δ.2,
      hSu, fun i v hv v' hv' => pairBd_mono hrp1 (hPB' i v hv v' hv'), hHit, k₀, fun j hj =>
        (k₁ j hj).trans (min_le_left _ _)⟩, rfl, rfl, fun Rc hLD hSm i N j hj => ?_⟩
  have hf := fun i => flat_outP (RdE D GD D.hlab Pc hlq Bq hL₀) ν S hLD hSm (hAp i) (hfull i)
    (by
      filter_upwards [H.hEF L₀ hL₀] with ζ h hζ j
      exact (h hζ j).rectS I7) (H.ae_GdV hSm) j
  refine ae_pairs _ H Rc hp hRs i N j (measurableSet_prSet _ i N j) ?_ (hf i)
  filter_upwards [prLab_mix hcz hct H hp hAp hfull hRs hC₈ hCσ hCα hCs hSu hSU hLem hLft hrp2 hrp1
      hKf
    (fun q hq y' hy => hpos q hq y' (hy.trans_le (min_le_right _ _))) hPB' hHit k₀ k₂ k₁ i j hj 0
      (ae_sat _ (hAp i) (measurableSet_GdV D D.hlab H.hGdm) (hf i))] with q h
  filter_upwards [h] with x h hx hR
  exact h hx _ rfl hR _ rfl _ rfl

end TopO

end Sat17Mix
end RationalBilliards
