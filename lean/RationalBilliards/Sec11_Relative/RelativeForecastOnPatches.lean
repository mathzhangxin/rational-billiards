/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec11_Relative.RelativeForecastAssertion

/-!
# Lemma 11.6 for the points of a stratum: the constructed patches and the theorem

* `Setting.relTail_of`: `Setting.RelTail` from the averaged loss of the patches of the clause
  `hgeomRel`;
The theorem is in `Statements/Sec11_Lemma116.lean`.

No `sorry`, no axiom of its own.
-/

open MeasureTheory Filter Topology Set Matrix ProbabilityTheory
open scoped ENNReal NNReal MatrixGroups

namespace RationalBilliards
namespace Sat21

open Dynamics Moduli Sat19 Sec13 Thm18 Thm18.StratumInputs Thm18.Cover Thm18.Cover.FlatBundle Top10
  Sat22 Sat10Inc StageCodingV3 StratumCharts GeomAtlas StratumDisc2 Sat14Com Sat8Depth
  StageChartsV2 StratumSkel StratumDisc PatchCharts Sat15Com ChartRestStage DiscreteBuilder24
  DiscreteBuilder21 StageRelV6 StageGoodBlocks StageDiscV7 StageGraphObjs StageTestsV4
  RelForecastTests DiscreteLoss PlaqueLabel StageIncV3

namespace Setting

variable {g m : ℕ} {κ : Fin m → ℕ} {S : Setting g κ} {ν : Measure (unitAreaLocus S.P.A)}

/-- the partner kernels of the patches are s-finite -/
theorem sfinite_κp {X Msg Pt : Type} [MeasurableSpace X] [MeasurableSpace Pt] {W : ℕ → X → ℝ} {Bst :
    ℝ}
    {Hs : ℕ → Set X} {msg : ℕ → ℕ → X → Msg} {lab : X → Measure X} {p : ℕ} {Y : Type}
    [MeasurableSpace Y] (M : PatchMsg (Pt := Pt) W Bst Hs msg lab p Y) (i : Fin M.Kp) (N j : ℕ) :
    IsSFiniteKernel (M.κp i N j) := inferInstance

section OfPatch

variable {lab : unitAreaLocus S.P.A → Measure (unitAreaLocus S.P.A)}
  {Wst : Measure (unitAreaLocus S.P.A) → S.I.G.Cmp → Submodule ℝ (Fin (S.I.G.V.dV - 1) → ℝ)} {p : ℕ}
  {At : AtlasData S.I.G lab Wst p} [IsProbabilityMeasure ν]
  {T : Set (Measure (unitAreaLocus S.P.A))} [Fact (ν (lab ⁻¹' T) ≠ 0)] {εunc : ℝ≥0∞}
  {Cr : Set (unitAreaLocus S.P.A)} {nP : ℕ}
  {PS : unitAreaLocus S.P.A → Matrix (Fin (S.I.G.V.N - 2)) (Fin nP) ℝ}
  {P57 : Sat11Rel.Plane57 S.I.G PS} {s : ℕ}
  (F : Rel24.StageFacts At (fun _ => ⊤) ν T PS s εunc Cr)
  (Q : Rel24.PatchAsk At (fun _ => ⊤) ν T εunc Cr P57 s F.lo)
  {pidx : Code S.I.G → ℕ} (hpix : Measurable pidx) {Np : ℕ} (hNp : ∀ a, pidx a < Np) {δ : ℝ}
  (hT : Q.CodeTie pidx δ Q.C.cr)

/-- (D) the experiment of a constructed patch -/
noncomputable def relExp (i : Fin Q.Kp) : RelExp At (stageMeas ν lab T) where
  Ap := Q.Ap i
  hAp := Q.hAp i
  hfull := Q.hfull i
  LC := Q.C.LC
  pix := pidx
  hpix := hpix
  Npix := Np
  hNpix := hNp
  c := Q.C.cr
  hc := Q.C.hcr
  r' := Q.C.r'
  hr' := Q.hr'
  hpr := by
    have h := Q.C.hgc
    rwa [show Q.C.gc = _ from funext Q.hgc] at h
  Hc := Rel24.hitP At (fun _ => ⊤) ν Q.C (Q.Ap i)
  hHc := fun j => Sat11Com.measurableSet_hitD At _ (Q.hAp i)
    (fun _ => measurableSet_lblG0 ν _ Q.C lab) j
  hit_iff := ae_mem_hitD (Q.hfull i) fun _ => F.label Q.C Q.hC

include hT in
theorem relExp_ψ (i : Fin Q.Kp) (N j : ℕ) :
    (relExp F Q hpix hNp i).ψ j = Rel24.cellBin Q.C (Q.cp i N j) := by
  funext m a
  have h1 : Q.C.lblR = lblR_of_atlas At.toLabelAtlasL := Q.hC
  have h2 : Q.C.gc a = projCoord Q.hr' (planeOf S.I.G (atlT At) rfl a) := Q.hgc a
  unfold Rel24.cellBin RelExp.ψ
  rw [Q.hcpm i N j (m, a), Rel24.matchCode, hT.hpix a, h1, h2]
  rfl

variable {hνM : ν (S.μ.support)ᶜ = 0}
  {hνC : ∀ᵐ x ∂ν, ∀ q : S.I.G.Mt, S.I.G.pr q = x → S.I.G.comp q ∈ S.I.G.completeC}
  {hna : Sat7Rel.SecNoAtom (atlT At) (stageMeas ν lab T)} {I7 : Sec7Inputs S.I.G}
  {hL : LabelData ν lab}

include hT in
/-- the kernel of the experiment of a constructed patch is that of its record -/
theorem relExp_K (i : Fin Q.Kp) (N j : ℕ) :
    (relExp F Q hpix hNp i).K j = (Q.pt F hνM hνC hna I7 hL).M.κp i N j := by
  have h := ((Q.pt F hνM hνC hna I7 hL).PB i).hκ N j
  refine Eq.trans ?_ h.symm
  have key : ∀ (b b' : ℤ → ℕ × (atlT At).𝒜 → ℝ × ℤ × ℕ) (hb : ∀ m, Measurable (b m))
      (hb' : ∀ m, Measurable (b' m)) (L : Measure (ℕ × (atlT At).𝒜)) [IsFiniteMeasure L], b = b' →
      expKernel L b hb = (expKernel L b' hb').map id := by
    rintro b _ _ _ _ _ rfl; rw [Kernel.map_id]
  exact key _ _ ((relExp F Q hpix hNp i).hψ j) _ _ (relExp_ψ F Q hpix hNp hT i N j)

include hT in
/-- the experiment of a constructed patch is that of its record -/
theorem relExp_exper (i : Fin Q.Kp) (N j : ℕ) (u : unitAreaLocus S.P.A → ℝ)
    (hv : Measurable ((Q.pt F hνM hνC hna I7 hL).M.v i N j)) :
    (relExp F Q hpix hNp i).exper j u = experiment (stageMeas ν lab T) u
      ((Q.pt F hνM hνC hna I7 hL).M.v i N j) hv ((Q.pt F hνM hνC hna I7 hL).M.κp i N j) := by
  unfold RelExp.exper
  rw [relExp_K F Q hpix hNp hT (hνM := hνM) (hνC := hνC) (hna := hna) (I7 := I7) (hL := hL) i N j]
  have key : ∀ (v v' : unitAreaLocus S.P.A → ℤ × (ℕ × (atlT At).𝒜)) (hv : Measurable v)
      (hv' : Measurable v') (k : Kernel (ℤ × (ℕ × (atlT At).𝒜)) (ℕ × (atlT At).𝒜)), v = v' →
      experiment (stageMeas ν lab T) u v hv k = experiment (stageMeas ν lab T) u v' hv' k := by
    rintro v _ _ _ _ rfl; rfl
  exact key _ _ _ hv _ (MixRel22.v_W0 (Q.pt F hνM hνC hna I7 hL).M i N j).symm

include hpix hNp in
/-- **Lemma 11.6 from the averaged loss of the constructed patches** -/
theorem relTail_of (hT : Q.CodeTie pidx δ Q.C.cr) {ε : ℝ}
    {K : DiscreteAssembly.DiscreteConstants} {hd : K.d = S.I.G.V.dV} {Cz : ℝ}
    {Gs : Set (unitAreaLocus S.P.A)} (hGR : ∀ ω ∈ Gs, Sat14Rel.RadOk S.I.G (atlT At) hd ω)
    (hdim : ∀ᵐ ω ∂(stageMeas ν lab T), ∀ j : ℕ, PlaqueAtlasT.earlyPt (atlT At) j ω ∈
      PlaqueAtlasT.hitReg (atlT At) j → Module.finrank ℝ (relQnat S.I.G (atlT At) hd
        (PlaqueAtlasT.earlyPt (atlT At) j ω).1) = Module.finrank ℝ S.I.G.V.K - s)
    (hev : ∀ᶠ h : ℕ in atTop, LossM (Q.pt F hνM hνC hna I7 hL).M (stageMeas ν lab T) univ
      (MixRel22.okRel S.I (atlT At) ν hνM hνC lab T ((Q.pt F hνM hνC hna I7 hL).Rc.R hna
        (Q.pt F hνM hνC hna I7 hL).Bst) hd s (Sat14Rel.radF S.I.G (atlT At) hd) Q.C.cr Cz h fun i =>
          ((Q.pt F hνM hνC hna I7 hL).PB i).gl) Gs ε) :
    RelTail At (stageMeas ν lab T) Q.C.cr ε := by
  refine ⟨Q.Kp, relExp F Q hpix hNp, Cz, fun _ => rfl, fun τ hτ => ?_⟩
  have hexp : ∀ᶠ h : ℕ in atTop, tauRel h ≤ τ :=
    ((Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0 : ℝ) <
          12))).eventually_lt_const
        hτ).mono fun _ h => h.le
  obtain ⟨h, ⟨G, Bad, hG, hBad, hGs, hloss⟩, hh⟩ := (hev.and hexp).exists
  rw [Measure.restrict_univ] at hloss
  set M := (Q.pt F hνM hνC hna I7 hL).M with hM
  have hu0 : ∀ (i : Fin M.Kp) N j ω, selInd (M.A j) (G N j) i ω ≠ 0 →
      ω ∈ G N j ∧ ω ∈ M.A j i := fun i N j ω hω => by
    by_contra hn
    refine hω (indicator_of_notMem (fun h => hn ?_) _)
    exact (mem_inter_iff _ _ _).1 ((mem_inter_iff _ _ _).1 h).1
  have hOK := MixRel22.hokRel S.I (atlT At) ν hνM hνC lab T ((Q.pt F hνM hνC hna I7 hL).Rc.R hna
    (Q.pt F hνM hνC hna I7 hL).Bst) hd s (Sat14Rel.radF S.I.G (atlT At) hd) Q.C.cr Cz
    (Sat14Rel.measurable_radF S.I.G (atlT At) hd) h (gl := fun i =>
      ((Q.pt F hνM hνC hna I7 hL).PB i).gl) fun i => ((Q.pt F hνM hνC hna I7 hL).PB i).hgl
  refine ⟨fun i N j => selInd (M.A j) (G N j) i, fun i N j => ⟨measurable_selInd
    (M.measurableSet_A j) (hG N j) i, fun Y => ⟨(selInd_mem_Icc _ _ i Y).1, fun hY => ?_⟩⟩,
    fun N j Y => sum_selInd_le_one (M.A j) (G N j) Y, ?_⟩
  · by_contra hn
    exact hY (hu0 i N j Y hn).2
  filter_upwards [hloss] with N hN
  refine le_trans (Finset.sum_le_sum fun j _ => ?_) hN
  have hW0 : ∀ i, Measurable (StageMixedV6.W0 S.P.A i) := fun _ => measurable_const
  have hv : ∀ i, Measurable (M.v i N j) := fun i => M.measurable_v hW0 i N j
  refine le_trans (add_le_add le_rfl (Finset.sum_le_sum fun i _ => ?_))
    (loss_splitI M hW0 (stageMeas ν lab T) hG hOK hBad N j hv)
  rw [relExp_exper F Q hpix hNp hT (hνM := hνM) (hνC := hνC) (hna := hna) (I7 := I7) (hL := hL) i
    N j _ (hv i)]
  refine @experiment_le_ae _ _ _ _ _ _ (stageMeas ν lab T) _ _
    (measurable_selInd (M.measurableSet_A j) (hG N j) i) _ (hv i) (M.κp i N j)
    (sfinite_κp M i N j) _ _ ?_
  filter_upwards [hdim] with ω hω hω0 a' hw hok
  obtain ⟨k1, k2⟩ := hu0 i N j ω hω0
  have hhit : PlaqueAtlasT.earlyPt (atlT At) j ω ∈ PlaqueAtlasT.hitReg (atlT At) j :=
    ⟨rfl, (Q.hfull i k2.2.1).1⟩
  obtain ⟨-, r2, -⟩ := hGR ω (hGs N j k1) j 0 hhit
  have h5 : M.v i N j ω = ((0 : ℤ), (PlaqueAtlasT.earlyPt (atlT At) j ω).1) :=
    congrFun (MixRel22.v_W0 M i N j) ω
  rw [h5] at hok
  refine hw (relTestsOK_K hd ?_)
  obtain ⟨⟨z, hz, hz1, hz2⟩, ⟨c', hc'⟩⟩ := hok
  have hz' : z ∈ relQ S.I.G (atlT At) hd s (PlaqueAtlasT.earlyPt (atlT At) j ω).1 := hz
  rw [relQ_of_eq S.I.G (atlT At) hd (hω j hhit)] at hz'
  refine ⟨⟨z, hz', hz1, fun v => (hz2 v).trans ?_⟩, _, ?_, ?_, hc'.trans hh⟩
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hh Q.C.hcr.le) (norm_nonneg _)
  · obtain ⟨c'', hc''⟩ := (mem_planeOf_iff S.I.G (atlT At) hd _ _).1 (r2 _ ⟨c', rfl⟩).1
    exact ⟨c'', hc''.symm⟩
  · rintro u ⟨d', rfl⟩
    exact (r2 _ ⟨c', rfl⟩).2 _ ((mem_planeOf_iff S.I.G (atlT At) hd _ _).2 ⟨d', rfl⟩)

end OfPatch

end Setting

end Sat21
end RationalBilliards
