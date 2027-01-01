/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec08_Matching.TerminalPairsFromLimit
import RationalBilliards.Sec08_Matching.PatchesWithPartner

/-!
# Depths and transversal planes of the patches of a discrete stage

`depthsOK_of`: Lemma 8.4 on every patch of a discrete stage, from the depth comparison of the
patches and the bounds of the stage (tex 1940–1968, 2894–2957). `transOK_of_made`: matched labels
have transversal planes (tex 3063–3067).
-/

open MeasureTheory Set Filter Matrix ProbabilityTheory
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

namespace RationalBilliards
namespace Sat17Disc

open Dynamics Moduli StratumCharts StageChartsV2 StageCodingV3 StageIncV3
open StratumDisc2 StratumExp Thm18 Thm18.StratumInputs Meas77 StageLossV4 StageForecastV3
  StageTestsV4 StageGoodBlocks StageDiscV7 WitnessLimits DiscreteBuilder GridAtStage
open Thm18.CanonData DiscreteBuilder21 DiscreteBuilder22 DiscreteBuilder23 ChartRestStage Sat10Len
open ExperimentCore DiscreteAssembly DiscreteLoss StratumDisc StratumSkel PatchCharts
open Thm18.GeomCoords Thm18.Stage717 Sheets717 GeomIn717
open ChartRestStage Sat11Com
open DiscreteBuilder24 Sat14Disc Sat10Inc GeomAtlas Sat10Geom Sat8Limit Sat8OrigLimit
  SheetInputs Sat16Disc Sat8Depth

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)} {𝔐 : SurfaceModel g κ A}
  {I : StratumInputs 𝔐 μ} {dw dq : ℕ}

section Stage

variable {GD : GeomData I} {Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)} {p : ℕ}
  {P : PlaqueAtlas I.G Wf p} {ν : Measure (unitAreaLocus A)} [IsFiniteMeasure ν]
  {hνM : ν (μ.support)ᶜ = 0}
  {hνC : ∀ᵐ x ∂ν, ∀ q : I.G.Mt, I.G.pr q = x → I.G.comp q ∈ I.G.completeC}
  {lab : unitAreaLocus A → Measure (unitAreaLocus A)}
  {S : Set (Measure (unitAreaLocus A))} [hF : Fact (ν (lab ⁻¹' S) ≠ 0)]
  {W : ℕ → unitAreaLocus A → ℝ}
  {Pc : CaseParam.PCoord I (Measure (unitAreaLocus A)) dw dq}
  {Kc : Set ((ℕ × P.𝒜) × (Fin p → ℝ))} {Bst : ℝ} {C : CodeIn P}
  {CI : ChartRestIn P (stageMeas ν lab S) W Bst C} {I7 : Sec7Inputs I.G}
  {Ln : Sat8Depth.FlatLineIn (unitAreaLocus A) (ℕ × P.𝒜) I.G.V.N}
  {hod : ℕ → unitAreaLocus A → ℝ} {hWD : Sat8Depth.FlatDepth Ln hod W}
  {hLnl : ∀ j, ∀ x ∈ Ln.H j, Ln.lbl j x = (PlaqueAtlasT.earlyPt P j x).1}
  {FI : FlatInputs I.G} {rF : ℕ} {Fg : Cover.FlatBundle FI 0 → Cover.FlatBundle.bSub FI rF}
  {Fk : Cover.FlatBundle FI 0 → Cover.FlatBundle.bSub FI (rF + 1)}
  {DL : Sat8Depth.FlagLabelIn I FI Fg Fk P Kc}
  {Pf : I.G.Mt → Matrix (Fin I.G.V.dV) (Fin I.G.V.dV) ℝ} {hPm : Measurable Pf}
  {Fm : PatchFam P ν hνM hνC lab S CI Kc hWD hLnl}
  {Gs : {s : Set (unitAreaLocus A) // MeasurableSet s}}

set_option maxHeartbeats 3200000 in
/-- **Lemma 8.4 on every patch of the stage** (tex 1940–1968, 3101–3211): the record of the depth
comparison, constructed; the premises are those of `StageRestGB24F.toGB24` -/
theorem depthsOK_of {γL : ℝ} {CN CE : ℝ≥0} {Ct : Set (unitAreaLocus A)}
    (hPD : ∀ i, Nonempty (Sat11Depth.PatchDepthLow (Fm.PBI i) Ln DL.tF
      (fun j ω => I.G.V.absP (rows I.G j ω).2) C.pc C.c (Real.exp (DL.Ct + CN) * γL) CN CE Ct))
    (hLH : ∀ j, Ln.H j ⊆ DL.H j)
    (hWt : ∀ j, 1 ≤ j → ∀ ω ∈ Ln.H j, W j ω = (j : ℝ) - DL.tF ω + Ln.flatLog j ω)
    (hLT : ∀ J j, Ln.Tm J j = Sat8Depth.flatTr I.G J j)
    (hLr : ∀ j, ∀ ω ∈ Ln.H j, Module.finrank ℝ (Ln.Gp (Ln.lbl j ω)) = rF) (hγL : 0 ≤ γL)
    (hGY : ∀ j ω, CI.j₀ ≤ j → ω ∈ Ln.H j → PlaqueAtlasT.earlyPt P j ω ∈ PlaqueAtlasT.hitReg P j →
      PlaqueAtlasT.earlyPt P j ω ∈ CI.Rg → ∀ u ∈ Ln.Gp (Ln.lbl j ω),
        Real.exp (DL.tF ω - DL.Ct - hod j ω) * Sat8Depth.nHod I.G j ω u ≤
          γL * Sat8Depth.nHod I.G 0 ω (Ln.Tm j 0 ω *ᵥ u))
    (hNB : ∀ i j ω, ω ∈ patchHs (Fm.L.ιp i) (Fm.L.Hcp i) j → |Ln.flatLog j ω - hod j ω| ≤ CN ∧
      (∀ u : Fin I.G.V.N → ℝ,
        ‖(WithLp.toLp 2 u : Sat11Depth.EN I.G.V.N)‖ ≤ CN * Sat8Depth.nHod I.G j ω u) ∧
      ‖Sat11Depth.qE Ln j ω‖ ≤ CN * CI.qn j ω)
    (hEB : Sat11Depth.EndBd Ln DL.tF (fun j ω => I.G.V.absP (rows I.G j ω).2) (Sat8Depth.nHod I.G)
      Ct CE)
    (hTB : ∀ i j ω, ω ∈ patchHs (Fm.L.ιp i) (Fm.L.Hcp i) j → ω ∈ Ct → ∀ u,
      eucl (Ln.Tm j 0 ω *ᵥ u) ≤ CE * Real.exp j * eucl u)
    (hRt : ∀ j ω, PlaqueAtlasT.earlyPt P j ω ∈ PlaqueAtlasT.hitReg P j →
      PlaqueAtlasT.earlyPt P j ω ∈ CI.Rg → ω ∈ Ct) : DepthsOK Fm := fun i => ⟨
    have hθH : ∀ j, ∀ y ∈ Fm.L.Hcp i j, (Fm.PR i).θ j y ∈ patchHs (Fm.L.ιp i) (Fm.L.Hcp i) j :=
      fun j y hy => by
        show (Fm.L.ιp i) j ((Fm.PR i).θ j y) ∈ Fm.L.Hcp i j
        rw [(Fm.PR i).hιθ j y hy]; exact hy
    have hCt : ∀ j, ∀ y ∈ Fm.L.Hcp i j, (Fm.PR i).θ j y ∈
        (stageCR P ν hνM hνC lab S CI.toV2).ι j ⁻¹' (stageCR P ν hνM hνC lab S CI.toV2).Rt →
        (Fm.PR i).θ j y ∈ Ct := fun j y hy hR =>
      hRt j _ (Fm.hhit i j _ (hθH j y hy)) (((stageCR P ν hνM hνC lab S CI.toV2).mem_Rt_iff
        ((stageCR P ν hνM hνC lab S CI.toV2).htmι j _)).1 hR).2
    have hsl : ∀ j, ∀ y ∈ Fm.L.Hcp i j, Ln.lbl j ((Fm.PR i).θ j y) = (Fm.PBI i).gl y.1 :=
      fun j y hy => by
        have h3 := Fm.L.hgl i j _ (hθH j y hy)
        have h1 : (Fm.L.ιp i) j ((Fm.PR i).θ j y) = y := (Fm.PR i).hιθ j y hy
        rw [h1] at h3
        exact (hLnl j _ ((Fm.PR i).hHL j (hθH j y hy))).trans (h3.symm.trans
          (congrFun (Fm.hPgl i).symm y.1))
    ((hPD i).some.toFull hEB
      (fun N j y h => ⟨(Fm.PR i).hHL j (hθH j y (Fm.hNx i N j y h)),
        Fm.hH0 i j _ (hθH j y (Fm.hNx i N j y h)), hsl j y (Fm.hNx i N j y h)⟩)
      (fun j y hy hR => ⟨Fm.hH0 i j _ (hθH j y hy), hCt j y hy hR⟩)
      (fun j y hy hR u => hTB i j _ (hθH j y hy) (hCt j y hy hR) u)).toIn hWD.hW0
    (fun j y hy => (Fm.PR i).hHL j (by
      show (Fm.L.ιp i) j ((Fm.PR i).θ j y) ∈ Fm.L.Hcp i j
      rw [(Fm.PR i).hιθ j y hy]; exact hy))
    (fun j y hy hR => by
      have h2 : (Fm.PR i).θ j y ∈ patchHs (Fm.L.ιp i) (Fm.L.Hcp i) j := by
        show (Fm.L.ιp i) j ((Fm.PR i).θ j y) ∈ Fm.L.Hcp i j
        rw [(Fm.PR i).hιθ j y hy]; exact hy
      have h4 := (((stageCR P ν hνM hνC lab S CI.toV2).mem_Rt_iff
        ((stageCR P ν hνM hνC lab S CI.toV2).htmι j _)).1 hR).1
      have e : (stageCR P ν hνM hνC lab S CI.toV2).θ j
          ((stageCR P ν hνM hνC lab S CI.toV2).ι j ((Fm.PR i).θ j y)) = (Fm.PR i).θ j y :=
        PlaqueAtlasT.toZero_earlyPt P j _ (Fm.hhit i j _ h2)
      have h5 : CI.qn j ((Fm.PR i).θ j y) ≤ (stageCR P ν hνM hνC lab S CI.toV2).Cq :=
        (congrArg ((stageCR P ν hνM hνC lab S CI.toV2).qn j) e).symm.trans_le h4
      exact (hNB i j _ h2).2.2.trans (mul_le_mul_of_nonneg_left h5 CN.2))
    (fun j y hy => (hNB i j _ (by
      show (Fm.L.ιp i) j ((Fm.PR i).θ j y) ∈ Fm.L.Hcp i j
      rw [(Fm.PR i).hιθ j y hy]; exact hy)).2.1)
    hLr (fun j ω _ _ => by rw [hLT]; exact Sat8Depth.flatTr_isUnit I.G j 0 ω) hWt
    (fun j ω h => by
      rw [hLT]; exact Sat8Depth.rows_abs_transport I.G j (DL.hHg j (hLH j h)))
    (mul_nonneg (Real.exp_pos _).le hγL)
    (fun j hj hj₀ y hy hR u hu => by
      have h2 : (Fm.PR i).θ j y ∈ patchHs (Fm.L.ιp i) (Fm.L.Hcp i) j := by
        show (Fm.L.ιp i) j ((Fm.PR i).θ j y) ∈ Fm.L.Hcp i j
        rw [(Fm.PR i).hιθ j y hy]; exact hy
      have h3 := (Fm.PR i).hHL j h2
      have h4 := ((stageCR P ν hνM hνC lab S CI.toV2).mem_Rt_iff
        ((stageCR P ν hνM hνC lab S CI.toV2).htmι j _)).1 hR
      have h5 := hGY j _ hj₀ h3 (Fm.hhit i j _ h2) h4.2 u hu
      have h6 := (abs_le.1 (hNB i j _ h2).1).1
      have h7 : Real.exp ((j : ℝ) - W j ((Fm.PR i).θ j y)) ≤ Real.exp (DL.Ct + CN) *
          Real.exp (DL.tF ((Fm.PR i).θ j y) - DL.Ct - hod j ((Fm.PR i).θ j y)) := by
        rw [← Real.exp_add, hWt j hj _ h3]
        refine Real.exp_le_exp.2 ?_
        linarith
      calc _ ≤ _ := mul_le_mul_of_nonneg_right h7 (Sat8Depth.nHod_nonneg _ _ _ _)
        _ ≤ _ := by
          rw [mul_assoc, mul_assoc]
          exact mul_le_mul_of_nonneg_left h5 (Real.exp_pos _).le)
    C.hc.le
    (fun j y hy => by
      have h1 : (Fm.L.ιp i) j ((Fm.PR i).θ j y) = y := (Fm.PR i).hιθ j y hy
      have h2 : (Fm.PR i).θ j y ∈ patchHs (Fm.L.ιp i) (Fm.L.Hcp i) j := by
        show (Fm.L.ιp i) j ((Fm.PR i).θ j y) ∈ Fm.L.Hcp i j
        rw [h1]; exact hy
      have h3 := Fm.L.hgl i j _ h2
      rw [h1] at h3
      exact (hLnl j _ ((Fm.PR i).hHL j h2)).trans (h3.symm.trans
        (congrFun (Fm.hPgl i).symm y.1)))
    (fun N j m a a' h k => by
      have h1 := Fm.href i N j m m a a' (by simp) h
      rw [← Fm.hPgl i] at h1
      exact Sat12Disc.abs_sub_le_of_cellZ (mul_pos C.hc (Real.exp_pos _))
        (congrArg (fun q => q.2.2.1) h1) k), rfl⟩

end Stage

section Trans

variable {lab : unitAreaLocus A → Measure (unitAreaLocus A)}
  {Wst : Measure (unitAreaLocus A) → I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)} {p : ℕ}
  {FI : FlatInputs I.G} {Fl : ∀ k, k ≤ I.G.V.N - 2 → Cover.FlatBundle FI 0 →
    Cover.FlatBundle.bSub FI k} {r : ℕ} {hr1 : r + 1 ≤ I.G.V.N - 2}
  {D : AtlasData I.G lab Wst p} {Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)}
  {ν : Measure (unitAreaLocus A)} [IsFiniteMeasure ν] {hνM : ν (μ.support)ᶜ = 0}
  {hνC : ∀ᵐ x ∂ν, ∀ q : I.G.Mt, I.G.pr q = x → I.G.comp q ∈ I.G.completeC}
  {S : Set (Measure (unitAreaLocus A))} [hF : Fact (ν (lab ⁻¹' S) ≠ 0)]
  {Kr : Set ((ℕ × (atl D Wf).𝒜) × (Fin p → ℝ))}
  {K : DiscreteConstants} {hd : K.d = I.G.V.dV} {pG : (atl D Wf).𝒜 → ℕ}
  {𝒢 : Set (ℕ × (atl D Wf).𝒜)} {lbl : ℕ × (atl D Wf).𝒜 → Measure (unitAreaLocus A)}
  {pix : ℕ × (atl D Wf).𝒜 → ℕ} {q : Bool} {LC : GeomAtlas.LabelCode (unitAreaLocus A)}
  {hlbl : Measurable lbl} {hpix : Measurable pix} {c cr δ : ℝ} {hc : 0 < c} {hcr : 0 < cr}
  {hδ : 0 < δ} {Ln : Sat8Depth.FlatLineIn (unitAreaLocus A) (ℕ × (atl D Wf).𝒜) I.G.V.N}
  {W : ℕ → unitAreaLocus A → ℝ} {Bst : ℝ} {hod : ℕ → unitAreaLocus A → ℝ}
  {hWD : Sat8Depth.FlatDepth Ln hod W} {hp : 1 ≤ p}
  {CI : ChartRestIn (atl D Wf) (stageMeas ν lab S) W Bst
    (Sat15Disc.stdCode I.G (atl D Wf) hd q LC hlbl hpix hc hcr hδ)}
  {Gs : {s : Set (unitAreaLocus A) // MeasurableSet s}} {δy cy : {c : ℝ // 0 < c}}

set_option maxHeartbeats 3200000 in
/-- **the planes of a matched pair are transversal** (tex 3063–3067), from the constructed patches:
the retained hits have bounded lifts (`HitOK.src`), the patches are small (`PatchSmall`) and a bin
contains the patch index -/
theorem transOK_of_made {Q : StagePatches D Wf ν hνM hνC S CI Kr hWD hp δy cy Gs}
    (hMd : Made FI Fl hr1 pG 𝒢 Q) (I7 : Sec7Inputs I.G) (hL : LabelData ν lab)
    (hSm : MeasurableSet S)
    (hlblS : ∀ᵐ ω ∂ν, ∀ j, PlaqueAtlasT.earlyPt (atl D Wf) j ω ∈ PlaqueAtlasT.hitReg (atl D Wf) j →
      (Sat15Disc.stdCode I.G (atl D Wf) hd q LC hlbl hpix hc hcr hδ).lblR
        (PlaqueAtlasT.earlyPt (atl D Wf) j ω).1 = lab ω)
    (hfacts : ∀ᵐ ζ ∂ν, lab ζ ∈ S → ∀ j : ℕ, LabFacts I lab Wst p (bwd j (lab ζ)))
    {Cy₀ : ℝ≥0} (hY : YTail I ν δy cy Cy₀)
    {CN : ℝ} (hN : ∀ j, ∀ x ∈ Ln.H j, SL2.aSL (-(j : ℝ)) • x ∈ Q.Cb →
      |Ln.flatLog j x - hod j x| ≤ CN)
    (hHs : ∀ n, Sat14Com.HsecAll (sub D n) Wf ν S Ln δy.1)
    (hH1 : ∀ᵐ ω ∂ν, lab ω ∈ S → ∀ j, ω ∈ Ln.H j) (hGs : ∀ᵐ ω ∂(stageMeas ν lab S), ω ∈ Gs.1)
    (hLnl : ∀ j, ∀ x ∈ Ln.H j, Ln.lbl j x = (PlaqueAtlasT.earlyPt (atl D Wf) j x).1) :
    TransOK (fam Q I7 hL hSm hlblS hfacts hY hN hHs hH1 hGs hLnl) Gs := by
  obtain ⟨Rl, Pln, L, Vt, Cq, CW, δyr, ρ, Rb, Z, hP, hG, hρ, hρ₁, hs, hW, hRs, hH, hw, hBs, -, -,
    hQ, -⟩ := hMd
  subst hQ
  intro i N j ω a' hj h hR _ hψ
  have h1 : PlaqueAtlasT.toZero (atl (sub D Z.n) Wf) j
      (PlaqueAtlasT.earlyPt (atl (sub D Z.n) Wf) j ω) = ω :=
    PlaqueAtlasT.toZero_earlyPt _ j ω ⟨rfl, (Z.hfull i h.2.1).1⟩
  have h2' : PlaqueAtlasT.toZero (atl (sub D Z.n) Wf) j
      (PlaqueAtlasT.earlyPt (atl (sub D Z.n) Wf) j ω) ∈
        (stageCR (atl D Wf) ν hνM hνC lab S CI.toV2).ι j ⁻¹'
          (stageCR (atl D Wf) ν hνM hνC lab S CI.toV2).Rt := by rw [h1]; exact hR
  have h2 : Sat15Disc.SrcOK I.G (atl D Wf) 𝒢 lbl I.relStab Rb Z.κ₂
      (glT D Wf Z.n (PlaqueAtlasT.earlyPt (atl (sub D Z.n) Wf) j ω).1) :=
    (hH i j hj (PlaqueAtlasT.earlyPt (atl (sub D Z.n) Wf) j ω).1
      (PlaqueAtlasT.earlyPt (atl (sub D Z.n) Wf) j ω).2 h h2').1.src
  have h3 : glT D Wf Z.n (PlaqueAtlasT.earlyPt (atl (sub D Z.n) Wf) j ω).1 =
      (PlaqueAtlasT.earlyPt (atl D Wf) j ω).1 :=
    (fam (hWD := hWD) (hp := hp) _ I7 hL hSm hlblS hfacts hY hN hHs hH1 hGs hLnl).L.hgl i j ω h
  rw [h3] at h2
  exact Sat15Disc.std_htr hP hG Z.hκ₂ hs h2 (Sat15Disc.close_of_ψS hψ).1

end Trans

end Sat17Disc
end RationalBilliards
