/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec11_Relative.FormRankTwo

/-!
# The pairs of the experiments of a relative stage are matched rows

The plane of the label of a source is `span(x, y, Ê_n, S)` at the earlier point, which is a regular
point of Lemma 5.7, and the form has rank two on it; so the pairs of the patch experiments have the
geometry of `Sec11_Relative/PairGeometry.lean`. Paper: tex 2898–2908, 4497, 4783–4785, 4872–4874,
4911–4917.
-/

open MeasureTheory Set Filter Matrix ProbabilityTheory
open scoped ENNReal NNReal MatrixGroups Topology

namespace RationalBilliards
namespace Rel24

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open Dynamics Moduli StratumCharts StageChartsV2 StageCodingV3 StratumSkel StratumDisc StratumDisc2
  DiscreteAssembly Thm18 Thm18.StratumInputs LabelMeas PatchCharts DiscreteBuilder21
  DiscreteBuilder24 StageMixedV6 ChartRestStage GeomAtlas GeomCharts Sat10Inc Sat11Com Sat12Rel
  PlaqueLabel

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)} {𝔐 : SurfaceModel g κ A}
  {I : StratumInputs 𝔐 μ} {lab : unitAreaLocus A → Measure (unitAreaLocus A)}
  {Wst : Measure (unitAreaLocus A) → I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)} {p : ℕ}

/-- the bound of a graph map does not depend on the name of the dimension -/
lemma gr_any {Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)} {P : PlaqueAtlas I.G Wf p}
    {j : ℕ} {a a' : ℕ × P.𝒜} {β : ℝ}
    (h : ∀ v ∈ StageGraphObjs.colSp (StageGoodBlocks.coneMatK I.G P (K := Sat13Rel.K85 I.G) rfl a),
      ‖StageGraphObjs.mCLM (StageGraphObjs.relHm I.G P (K := Sat13Rel.K85 I.G) rfl j a a') v‖ ≤
        β * ‖v‖) (K : DiscreteConstants) (hd : K.d = I.G.V.dV) :
    ∀ v ∈ StageGraphObjs.colSp (StageGoodBlocks.coneMatK I.G P hd a),
      ‖StageGraphObjs.mCLM (StageGraphObjs.relHm I.G P hd j a a') v‖ ≤ β * ‖v‖ := by
  cases K
  simp only at hd
  subst hd
  exact h

/-- the second row lies in the plane, in any coordinates -/
lemma row_any {Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)} {P : PlaqueAtlas I.G Wf p}
    {a : ℕ × P.𝒜} (h : Sat10Rel.cst I.G (K := Sat13Rel.K85 I.G) rfl
      (StageTestsV4.labRow I.G P a) ∈ StageGraphObjs.colSp
        (StageGoodBlocks.coneMatK I.G P (K := Sat13Rel.K85 I.G) rfl a))
    (K : DiscreteConstants) (hd : K.d = I.G.V.dV) :
    WithLp.toLp 2 (rowCast I.G hd (StageTestsV4.labRow I.G P a)) ∈
      StageGraphObjs.colSp (StageGoodBlocks.coneMatK I.G P hd a) := by
  obtain ⟨v, hv, he⟩ :=
    (Sat14Rel.colSp_eq_map (G := I.G) (P := P) (K := Sat13Rel.K85 I.G) rfl a).le h
  have he' : v = StageTestsV4.labRow I.G P a :=
    (Sat10Rel.cst I.G (K := Sat13Rel.K85 I.G) rfl).injective he
  rw [he'] at hv
  rw [Sat14Rel.colSp_eq_map]
  exact ⟨_, hv, rfl⟩

variable {D : AtlasData I.G lab Wst p} {Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)}
  {ν : Measure (unitAreaLocus A)} [IsFiniteMeasure ν]
  {S : Set (Measure (unitAreaLocus A))} [Fact (ν (lab ⁻¹' S) ≠ 0)] {εunc : ℝ≥0∞}
  {Cr : Set (unitAreaLocus A)} {nP : ℕ}
  {PS : unitAreaLocus A → Matrix (Fin (I.G.V.N - 2)) (Fin nP) ℝ} {P57 : Sat11Rel.Plane57 I.G PS}
  {s : ℕ} {Lo : Sat15Rel.SrcLo I.G PS (stageMeas ν lab S)}

/-- **what the drawn label has in common with the label of the source** (tex 2898–2908, 4783–4785):
for almost every matched pair of labels -/
lemma PatchIn.ae_cellPair (Q : PatchIn D Wf ν S Cr P57 s Lo) (hrow : RowIn D Wf ν S)
    (i : Fin Q.Kp) (N j : ℕ) (m : ℤ) (hj : Q.Rc.j₀ ≤ j) :
    ∀ᵐ q ∂(lawP D Wf ν S Q.C (Q.Ap i) j ⊗ₘ matchKernel (lawP D Wf ν S Q.C (Q.Ap i) j)
      (measurable_cellBin Q.C (Q.hcp i N j) m)),
      IsUnit ((StageTestsV4.labFrame I.G (atl D Wf) q.1).transpose *
          StageTestsV4.labFrame I.G (atl D Wf) q.2).det ∧
        ∀ (K : DiscreteConstants) (hd : K.d = I.G.V.dV),
          WithLp.toLp 2 (rowCast I.G hd (StageTestsV4.labRow I.G (atl D Wf) q.2)) ∈
            StageGraphObjs.colSp (StageGoodBlocks.coneMatK I.G (atl D Wf) hd q.2) ∧
          ∀ v ∈ StageGraphObjs.colSp (StageGoodBlocks.coneMatK I.G (atl D Wf) hd q.1),
            ‖StageGraphObjs.mCLM (StageGraphObjs.relHm I.G (atl D Wf) hd j q.1 q.2) v‖ ≤
              2 * ((I.G.V.dV : ℝ) * I.G.V.dV) * Q.C.cr * ‖v‖ := by
  have hc : ∀ᵐ a ∂(lawP D Wf ν S Q.C (Q.Ap i) j), (atl D Wf).cmp a.2 ∈ I.G.completeC := by
    have hι := PlaqueAtlasT.measurable_earlyPt (atl D Wf) j
    rw [PatchIn.lawP_eq Q.C (Q.hAp i) j]
    refine (ae_map_iff (measurable_fst.comp hι).aemeasurable
      (((atl D Wf).hcmp.comp measurable_snd) I.G.measurableSet_completeC)).2 ?_
    exact (ae_restrict_mem (hι (measurableSet_hitD D Wf (Q.hAp i) (fun _ =>
      measurableSet_lblG0 ν _ Q.C lab) j))).mono fun ω hω => (Q.hfull i hω.2.1).1
  have hs : 0 < Q.C.cr * Real.exp (-(j : ℝ)) := mul_pos Q.C.hcr (Real.exp_pos _)
  have h10 : Q.C.cr * Real.exp (-(j : ℝ)) ≤ Q.C.cr * Real.exp (-(Q.Rc.j₀ : ℝ)) := by
    have : ((Q.Rc.j₀ : ℕ) : ℝ) ≤ j := Nat.cast_le.2 hj
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) Q.C.hcr.le
  have h11 : Q.B85.β ≤ 1 / 2 := by
    have := Q.B85.small.1
    nlinarith [mul_nonneg Q.B85.pos.1 Q.B85.pos.2.1]
  have h12 : (I.G.V.dV : ℝ) * I.G.V.dV * (Q.C.cr * Real.exp (-(j : ℝ))) ≤
      (I.G.V.dV : ℝ) * I.G.V.dV * (Q.C.cr * Real.exp (-(Q.Rc.j₀ : ℝ))) := by gcongr
  have h13 := Q.hcsm
  have hδ : (I.G.V.dV : ℝ) * I.G.V.dV * (Q.C.cr * Real.exp (-(j : ℝ))) ≤ 1 / 2 := by linarith
  have hδ0 : 0 ≤ (I.G.V.dV : ℝ) * I.G.V.dV * (Q.C.cr * Real.exp (-(j : ℝ))) := by positivity
  filter_upwards [ae_matchKernel_fiber _ (measurable_cellBin Q.C (Q.hcp i N j) m),
      PatchIn.ae_fst_compProd hc,
    PatchIn.ae_snd_match (measurable_cellBin Q.C (Q.hcp i N j) m) hc,
    PatchIn.ae_snd_match (measurable_cellBin Q.C (Q.hcp i N j) m)
      (PatchIn.ae_row_lawP hrow Q.C (Q.hAp i) (Q.hfull i) j)] with q h1 h2 h3 h4
  have hcl := PatchIn.close_of_cells Q.hr' Q.hgc hs (PatchIn.cell_of_match (Q.hcpm i N j) h1)
  refine ⟨Sat13Rel.trans_of_close (K := Sat13Rel.K85 I.G) (hd := rfl) h2 h3 ?_ hcl,
    fun K hd => ⟨row_any h4 K hd, gr_any (fun v hv => ?_) K hd⟩⟩
  · change (I.G.V.dV : ℝ) * I.G.V.dV * (Q.C.cr * Real.exp (-(j : ℝ))) < 1
    linarith
  · have h5 := Sat13Rel.graph_le_of_close (K := Sat13Rel.K85 I.G) (hd := rfl) h2 h3
      (δ := (I.G.V.dV : ℝ) * I.G.V.dV * (Q.C.cr * Real.exp (-(j : ℝ)))) hδ0 hδ hcl j v hv
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] at h5
    have h6 := mul_le_mul_of_nonneg_left h5 (Real.exp_pos (j : ℝ)).le
    rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul] at h6
    refine h6.trans (le_of_eq ?_)
    have e : Real.exp (j : ℝ) * Real.exp (-(j : ℝ)) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    linear_combination (2 * ((I.G.V.dV : ℝ) * I.G.V.dV) * Q.C.cr * ‖v‖) * e

/-- **The pairs of the experiments of the patches of the clause are matched rows**, see the module
docstring -/
theorem PatchAsk.realOk (Q : PatchAsk D Wf ν S εunc Cr P57 s Lo)
    (F : StageFacts D Wf ν S PS s εunc Cr)
    (hνM : ν (μ.support)ᶜ = 0)
    (hνC : ∀ᵐ x ∂ν, ∀ q : I.G.Mt, I.G.pr q = x → I.G.comp q ∈ I.G.completeC)
    (hna : Sat7Rel.SecNoAtom (atl D Wf) (stageMeas ν lab S)) (I7 : Sec7Inputs I.G)
    (hL : LabelData ν lab)
    (hsrc : ∀ᵐ ω ∂(stageMeas ν lab S), ω ∈ RowSet I.G (atl D Wf) ∧
      ω ∈ Sat14Rel.RankSet I.G (atl D Wf) ∧ ω ∈ Sat14Rel.PlnSet I.G PS P57.R s (atl D Wf)) :
    (Q.pt F hνM hνC hna I7 hL).RealOk PS P57.R Q.C.cr := by
  refine ⟨⟨fun t k => t (Fin.cast F.dim.symm k), measurable_pi_iff.2 fun k => measurable_pi_apply _,
    fun i j ω => ?_⟩, fun i N j hj => ?_⟩
  · funext k
    show (PlaqueAtlasT.earlyPt (atl D Wf) j ω).2 (Fin.cast _ (Fin.cast _ k)) = _
    rfl
  have hψ := fun m => measurable_cellBin Q.C (Q.hcp i N j) m
  have hHm := PlaqueAtlasT.measurable_earlyPt (atl D Wf) j (measurableSet_hitD D Wf (Q.hAp i)
      (fun _ => measurableSet_lblG0 ν _ Q.C lab) j)
  have hv := (measurable_mjOf (W := W0 A) (fun _ => measurable_const) Q.Bst
    (fun j => PlaqueAtlasT.measurable_earlyPt (atl D Wf) j (measurableSet_hitD D Wf (Q.hAp i)
      (fun _ => measurableSet_lblG0 ν _ Q.C lab) j)) N j).prodMk
      (measurable_fst.comp (PlaqueAtlasT.measurable_earlyPt (atl D Wf) j))
  have h : ∀ᵐ q ∂((Q.pt F hνM hνC hna I7 hL).Ex i N j),
      IsUnit ((StageTestsV4.labFrame I.G (atl D Wf)
          (PlaqueAtlasT.earlyPt (atl D Wf) j q.1).1).transpose *
          StageTestsV4.labFrame I.G (atl D Wf) q.2).det ∧
        ∀ (K : DiscreteConstants) (hd : K.d = I.G.V.dV),
          WithLp.toLp 2 (rowCast I.G hd (StageTestsV4.labRow I.G (atl D Wf) q.2)) ∈
            StageGraphObjs.colSp (StageGoodBlocks.coneMatK I.G (atl D Wf) hd q.2) ∧
          ∀ v ∈ StageGraphObjs.colSp (StageGoodBlocks.coneMatK I.G (atl D Wf) hd
              (PlaqueAtlasT.earlyPt (atl D Wf) j q.1).1),
            ‖StageGraphObjs.mCLM (StageGraphObjs.relHm I.G (atl D Wf) hd j
              (PlaqueAtlasT.earlyPt (atl D Wf) j q.1).1 q.2) v‖ ≤
              2 * ((I.G.V.dV : ℝ) * I.G.V.dV) * Q.C.cr * ‖v‖ :=
    ae_ex_of_match (Good := fun q => IsUnit ((StageTestsV4.labFrame I.G (atl D Wf) q.1).transpose *
          StageTestsV4.labFrame I.G (atl D Wf) q.2).det ∧
        ∀ (K : DiscreteConstants) (hd : K.d = I.G.V.dV),
          WithLp.toLp 2 (rowCast I.G hd (StageTestsV4.labRow I.G (atl D Wf) q.2)) ∈
            StageGraphObjs.colSp (StageGoodBlocks.coneMatK I.G (atl D Wf) hd q.2) ∧
          ∀ v ∈ StageGraphObjs.colSp (StageGoodBlocks.coneMatK I.G (atl D Wf) hd q.1),
            ‖StageGraphObjs.mCLM (StageGraphObjs.relHm I.G (atl D Wf) hd j q.1 q.2) v‖ ≤
              2 * ((I.G.V.dV : ℝ) * I.G.V.dV) * Q.C.cr * ‖v‖)
      ((stageMeas ν lab S).restrict
      (patchHs (fun j => PlaqueAtlasT.earlyPt (atl D Wf) j) (hitP D Wf ν Q.C (Q.Ap i)) j))
    (measurable_fst.comp (PlaqueAtlasT.measurable_earlyPt (atl D Wf) j)) hv (fun _ => rfl)
    (PatchIn.lawP_eq Q.C (Q.hAp i) j) hψ (fun m => Q.ae_cellPair F.row i N j m hj)
    (comap_cellKernel _ hψ (fun _ _ => rfl) _ fun _ _ => rfl)
  have hY : ∀ᵐ q ∂((Q.pt F hνM hνC hna I7 hL).Ex i N j),
      Sat13Rel.LabBd (atl D Wf) (K := Sat13Rel.K85 I.G) rfl Q.B85
        (PlaqueAtlasT.earlyPt (atl D Wf) j q.1).1 q.2 :=
    ae_ex_of_match (Good := fun q => Sat13Rel.LabBd (atl D Wf) (K := Sat13Rel.K85 I.G) rfl Q.B85
        q.1 q.2) ((stageMeas ν lab S).restrict
      (patchHs (fun j => PlaqueAtlasT.earlyPt (atl D Wf) j) (hitP D Wf ν Q.C (Q.Ap i)) j))
    (measurable_fst.comp (PlaqueAtlasT.measurable_earlyPt (atl D Wf) j)) hv (fun _ => rfl)
    (PatchIn.lawP_eq Q.C (Q.hAp i) j) hψ (fun m => Q.hlab i N j m)
    (comap_cellKernel _ hψ (fun _ _ => rfl) _ fun _ _ => rfl)
  have h2 : ∀ᵐ q ∂((Q.pt F hνM hνC hna I7 hL).Ex i N j),
      PlaqueAtlasT.earlyPt (atl D Wf) j q.1 ∈ hitP D Wf ν Q.C (Q.Ap i) j ∧
      PlaqueAtlasT.earlyPt (atl D Wf) j q.1 ∈ PlaqueAtlasT.hitReg (atl D Wf) j ∧
        q.1 ∈ RowSet I.G (atl D Wf) ∧ q.1 ∈ Sat14Rel.RankSet I.G (atl D Wf) ∧
          q.1 ∈ Sat14Rel.PlnSet I.G PS P57.R s (atl D Wf) := by
    have h3 : ∀ᵐ ω ∂((stageMeas ν lab S).restrict
        (patchHs (fun j => PlaqueAtlasT.earlyPt (atl D Wf) j) (hitP D Wf ν Q.C (Q.Ap i)) j)),
        PlaqueAtlasT.earlyPt (atl D Wf) j ω ∈ hitP D Wf ν Q.C (Q.Ap i) j ∧
        PlaqueAtlasT.earlyPt (atl D Wf) j ω ∈ PlaqueAtlasT.hitReg (atl D Wf) j ∧
        ω ∈ RowSet I.G (atl D Wf) ∧ ω ∈ Sat14Rel.RankSet I.G (atl D Wf) ∧
          ω ∈ Sat14Rel.PlnSet I.G PS P57.R s (atl D Wf) := by
      filter_upwards [ae_restrict_mem (μ := stageMeas ν lab S) hHm, ae_restrict_of_ae hsrc]
        with ω h4 h5
      exact ⟨h4, ⟨h4.1, (Q.hfull i h4.2.1).1⟩, h5⟩
    have hk : IsMarkovKernel (Q.kapP i N j) := Kernel.IsMarkovKernel.comap _ _
    have hk' := Kernel.IsMarkovKernel.comap (Q.kapP i N j) hv
    exact Sat10Rel.ae_compProd_fst ((Q.kapP i N j).comap _ hv) h3
  filter_upwards [h, h2, hY] with q h3 h4 hlb hRg
  obtain ⟨hitq, hhit, hR1, hR2, hR3⟩ := h4
  have hxn := ((Q.shr_srcOK F hνM hνC I7 hL).geo i j _ ⟨hitq, hRg⟩).xn
  have hmar := ((Q.shr_srcOK F hνM hνC I7 hL).geo i j _ ⟨hitq, hRg⟩).mar
  have hηm : 0 ≤ Q.B85.ηm := by
    obtain ⟨k1, k2, k3, -, k5, -⟩ := Q.B85.pos
    have k6 := Q.B85.small.2.2.2
    have hη : 0 ≤ Q.B85.ηp := (norm_nonneg _).trans hlb.nearY
    have hω0 : 0 ≤ ‖Sat6RelRankOne.formCLM (StageDiscV7.omK I.G (K := Sat13Rel.K85 I.G) rfl)‖ :=
      ContinuousLinearMap.opNorm_nonneg _
    refine nonneg_of_mul_nonneg_right (le_trans ?_ k6) k5
    positivity
  refine ⟨⟨fun k => ?_, fun k => ?_⟩, fun K hd hKm => ?_⟩
  · exact hηm.trans (hmar (Fin.cast _ k)).1
  · exact (hmar (Fin.cast _ k)).2.trans (sub_le_self _ hηm)
  have hrad := Sat14Rel.radF_spec (hd := hd) hKm hR1 hR2 j 0 hhit
  have hc := hhit.2
  have hg : q.1 ∈ goodAt I.G j := ((atl D Wf).earlyPt_mem_iff j q.1).1 hc
  obtain ⟨hrx, hry⟩ := StageTestsV4.stratum_rows I.G (atl D Wf) hg hc
  have hx1 : StageGoodBlocks.coneMatK I.G (atl D Wf) hd (PlaqueAtlasT.earlyPt (atl D Wf) j q.1).1 *ᵥ
      StageTestsV4.srcCone I.G (atl D Wf) j q.1 = rowCast I.G hd (rows I.G j q.1).1 := by
    rw [StageDiscV7.coneMatK_eq_labFrame I.G _ hd hc, hrx]
  refine { pln := hR3 j hhit, row := rfl, rk := fun u hu => ?_, tr := h3.1, yD := (h3.2 K hd).1,
           gr := fun v hv => ?_, pos := ?_ }
  · have hu' : WithLp.ofLp u ∈ StageIncV3.EplS I.G (atl D Wf) hd 0 j q.1 := by
      obtain ⟨c, hc'⟩ := StageGraphObjs.mem_colSp.1 hu
      exact (StageDiscV7.mem_planeOf_iff I.G (atl D Wf) hd _ _).2 ⟨c, hc'⟩
    have h5 := hrad.2.2 _ hu'
    rw [hx1] at h5
    obtain ⟨c, hc'⟩ := h5
    exact StageGraphObjs.mem_colSp.2 ⟨c, hc'.symm⟩
  · have e : (K.d : ℝ) = I.G.V.dV := by rw [hd]
    rw [e]
    exact (h3.2 K hd).2 v hv
  · -- the pairing with the partner's row is close to one: small patches (tex 4784–4785, 4799–4801)
    have hz : (atl D Wf).plaqueEv ((PlaqueAtlasT.earlyPt (atl D Wf) j q.1).1.2,
        (PlaqueAtlasT.earlyPt (atl D Wf) j q.1).2) = I.G.sec (SL2.aSL (-(j : ℝ)) • q.1) :=
      (atl D Wf).plaqueEv_earlyPt hg
    set z := I.G.sec (SL2.aSL (-(j : ℝ)) • q.1) with hzd
    set a := (PlaqueAtlasT.earlyPt (atl D Wf) j q.1).1 with had
    have hxn' : ‖Sat10Rel.cst I.G (K := Sat13Rel.K85 I.G) rfl (I.G.dev z).1‖ ≤ Q.B85.Cx := by
      rw [← hz]; exact hxn
    have hry : (I.G.dev z).2 = StageTestsV4.labRow I.G (atl D Wf) a := (hR3 j hhit).row
    have k1 : I.G.V.Ωf (I.G.dev z).1 (StageTestsV4.labRow I.G (atl D Wf) a) = 1 := by
      rw [← hry]; exact I.G.dev_area _
    have k2 := Sat10Rel.abs_Ωf_le (G := I.G) (K := Sat13Rel.K85 I.G) rfl (I.G.dev z).1
      (StageTestsV4.labRow I.G (atl D Wf) q.2 - StageTestsV4.labRow I.G (atl D Wf) a)
    rw [map_sub, k1, map_sub] at k2
    obtain ⟨-, -, hCx, -, -, -⟩ := Q.B85.pos
    have k3 := Q.B85.small.2.2.1
    have hη : 0 ≤ Q.B85.ηp := (norm_nonneg _).trans hlb.nearY
    set ω₀ := ‖Sat6RelRankOne.formCLM (StageDiscV7.omK I.G (K := Sat13Rel.K85 I.G) rfl)‖ with hω
    have hω0 : 0 ≤ ω₀ := by rw [hω]; positivity
    have k4 := k2.trans (mul_le_mul (mul_le_mul_of_nonneg_left hxn' hω0) hlb.nearY
      (norm_nonneg _) (by positivity))
    have k5 : ω₀ * Q.B85.Cx * Q.B85.ηp ≤ 1 / 2 := by nlinarith [mul_nonneg (mul_nonneg hω0 hCx) hη]
    have k6 : 0 < I.G.V.Ωf (I.G.dev z).1 (StageTestsV4.labRow I.G (atl D Wf) q.2) := by
      have := abs_le.1 (k4.trans k5)
      linarith [this.1]
    exact k6.trans_eq (StageDiscV7.omK_apply I.G hd _ _).symm

end Rel24
end RationalBilliards
