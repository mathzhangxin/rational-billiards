/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec08_Matching.PatchesWithDepth
import RationalBilliards.Sec08_Matching.MatchedPairsAE
import RationalBilliards.Sec08_Matching.MassOffLimit
import RationalBilliards.Sec08_Matching.TerminalPairsLimitStatements

/-!
# The limiting position of the pairs: from the pointwise statement to averaged mass

Paper, tex 3404–3413 ("For fixed `ζ` these requirements cost vanishing averaged mass on the
retained bounds"), 3687–3689.

* `partner_mem`: at a retained hit and a label of its matching cell, the corrected partner off the
  exceptional null set ends at a good point with the label of the source;
* `closeAll_of_pt`: `Sat17Disc.CloseAll` for the constructed patches, from the statement at every
  source off a set of small mass of the visit, for all late visits.
-/

open MeasureTheory Set Filter Matrix ProbabilityTheory
open scoped ENNReal NNReal MatrixGroups Topology

namespace RationalBilliards
namespace Sat17Com

open Sat10Inc Sat11Com ChartRestStage DiscreteBuilder24 DiscreteBuilder21 Sat7DiscMsg
open GeomCharts GeomAtlas GeomPatches Dynamics Moduli Thm18 StratumCharts StageChartsV2
open StratumDisc StratumDisc2 StratumSkel PatchCharts StageCodingV3 Meas77 Sat14Disc Sat12Rel
open Sat17Disc Sat16Disc StageDiscV7 Sat16Com Sat15Com

/-- the averaged mass of a quantity at most one that is small at every late visit, uniformly in the
length -/
theorem sum_le_of_late₂ {f : ℕ → ℕ → ℝ≥0∞} (hf : ∀ N j, f N j ≤ 1) {ε : ℝ≥0∞} (hε : ε ≠ 0) {j₁ : ℕ}
    (h : ∀ N j, j₁ ≤ j → f N j ≤ ε) :
    ∀ᶠ N : ℕ in atTop, ∑ j ∈ Finset.Icc 1 N, f N j ≤ N * (2 * ε) := by
  refine (Sat13Com.sum_le_of_late (f := fun j => ⨆ N, f N j) (fun j => iSup_le fun N => hf N j) hε
    (j₁ := j₁) fun j hj => iSup_le fun N => h N j hj).mono fun N hN => ?_
  exact (Finset.sum_le_sum fun j _ => le_iSup (fun N => f N j) N).trans hN

/-- the form of the averaged mass in `CloseAll` -/
theorem filter_sum_le {F : ℕ → ℕ → ℝ≥0∞} {j₀ j₁ : ℕ} [DecidablePred fun j => j₀ ≤ j] (h1 : ∀ N j, F
    N j ≤ 1) {ε : ℝ} (hε : 0 < ε)
    (h : ∀ N j, j₀ ≤ j → j₁ ≤ j → F N j ≤ ENNReal.ofReal (ε / 2)) :
    ∀ᶠ N : ℕ in atTop, ∑ j ∈ (Finset.Icc 1 N).filter (fun j => j₀ ≤ j), F N j ≤
      ENNReal.ofReal (ε * N) := by
  have hε' : ENNReal.ofReal (ε / 2) ≠ 0 := (ENNReal.ofReal_pos.2 (by positivity)).ne'
  filter_upwards [sum_le_of_late₂ (f := fun N j => if j₀ ≤ j then F N j else 0)
    (fun N j => by split_ifs; exacts [h1 _ _, zero_le_one]) hε' (j₁ := j₁) (fun N j hj => by
      show ite _ _ _ ≤ _
      split_ifs with h0; exacts [h N j h0 hj, zero_le])] with N hN
  rw [Finset.sum_filter]
  refine hN.trans (le_of_eq ?_)
  have h2 : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by norm_num
  rw [h2, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_natCast N,
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  ring

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)} {𝔐 : SurfaceModel g κ A}

variable {I : StratumInputs 𝔐 μ} {lab : unitAreaLocus A → Measure (unitAreaLocus A)}
  {Wst : Measure (unitAreaLocus A) → I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)} {p : ℕ}

attribute [local instance] Sat14Disc.stdBorelLab

variable {D : AtlasData I.G lab Wst p} {Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)}
  {ν : Measure (unitAreaLocus A)} [IsFiniteMeasure ν] {hνM : ν (μ.support)ᶜ = 0}
  {hνC : ∀ᵐ x ∂ν, ∀ q : I.G.Mt, I.G.pr q = x → I.G.comp q ∈ I.G.completeC}
  {S : Set (Measure (unitAreaLocus A))} [Fact (ν (lab ⁻¹' S) ≠ 0)]
  {W : ℕ → unitAreaLocus A → ℝ} {Bst : ℝ} {C : CodeIn (atl D Wf)}
  {CI : ChartRestIn (atl D Wf) (stageMeas ν lab S) W Bst C}
  {Kc : Set ((ℕ × (atl D Wf).𝒜) × (Fin p → ℝ))}
  {Ln : Sat8Depth.FlatLineIn (unitAreaLocus A) (ℕ × (atl D Wf).𝒜) I.G.V.N}
  {Rs : ℕ → Set (unitAreaLocus A)} {j₀ : ℕ}
  {hod : ℕ → unitAreaLocus A → ℝ} {hWD : Sat8Depth.FlatDepth Ln hod W} {hp : 1 ≤ p}
  {δy cy : {c : ℝ // 0 < c}} {Gs : {s : Set (unitAreaLocus A) // MeasurableSet s}}

/-- **the partners off the exceptional null set** (tex 3687–3689): the end is a good point, with the
label of the source -/
lemma partner_mem (Q : DiscPatchIn D Wf ν S C Ln W Bst Rs j₀ Kc δy cy Gs)
    (hHg : ∀ j, Ln.H j ⊆ I.G.good) (i : Fin Q.Kp) (j : ℕ) {mz : ℤ} {ω : unitAreaLocus A}
    (hω : ω ∈ patchHs (Q.layer.ιp i) (Q.layer.Hcp i) j) {a' : Lb D Wf Q.n} {x : Fin p → ℝ}
    (hb : binQ D Wf C Q.n Q.pt j mz a' = binQ D Wf C Q.n Q.pt j mz (rdQ D Wf Q.n j ω).1)
    (h : (a', x) ∈ hitQ D Wf ν S C (HLn Gs Ln) Q.n Q.hpt Q.Ap i j) :
    PlaqueAtlasT.toZero (atl D Wf) j (glT D Wf Q.n a', toZ D Wf Q.n a' x) ∈ I.G.good ∧
      C.LC.code (lab (PlaqueAtlasT.toZero (atl D Wf) j (glT D Wf Q.n a', toZ D Wf Q.n a' x))) =
        C.LC.code (lab ω) := by
  have e : PlaqueAtlasT.toZero (atl D Wf) j (glT D Wf Q.n a', toZ D Wf Q.n a' x) =
      PlaqueAtlasT.toZero (atl (sub D Q.n) Wf) j (a', x) := by
    show SL2.aSL (j : ℝ) • I.G.pr ((atl D Wf).plaqueEv ((glT D Wf Q.n a').2, toZ D Wf Q.n a' x)) =
      SL2.aSL (j : ℝ) • I.G.pr ((atl (sub D Q.n) Wf).plaqueEv (a'.2, x))
    rw [ev_glob]
  rw [e]
  obtain ⟨-, -, -, -, -, -, v7, -, -, -, v11, -, -, v14⟩ := hit_vis hHg Q.hfull h rfl
  have hω' : (rdQ D Wf Q.n j ω) ∈ hitQ D Wf ν S C (HLn Gs Ln) Q.n Q.hpt Q.Ap i j := hω
  have hωe : ω = PlaqueAtlasT.toZero (atl (sub D Q.n) Wf) j (rdQ D Wf Q.n j ω) :=
    (toZero_earlyPt_hitD (sub D Q.n) Wf (Q.hfull i) j hω').symm
  obtain ⟨-, -, -, -, -, -, -, -, -, -, w11, -, -, w14⟩ :=
    hit_vis (a := (rdQ D Wf Q.n j ω).1) (x := (rdQ D Wf Q.n j ω).2) hHg Q.hfull hω' hωe
  have l1 : C.lblR (glT D Wf Q.n a') =
      lab (PlaqueAtlasT.toZero (atl (sub D Q.n) Wf) j (a', x)) := by
    rw [← v11]
    exact lblR_of_mem_lblG0 h.2.2.2.2.2.1.1 j v14
  have l2 : C.lblR (glT D Wf Q.n (rdQ D Wf Q.n j ω).1) = lab ω := by
    rw [← w11]
    have h1 : ω ∈ lblG0 ν (atl D Wf) C lab := by
      have := hω'.2.2.2.2.2.1.1
      rwa [← hωe] at this
    exact lblR_of_mem_lblG0 h1 j w14
  exact ⟨v7, by rw [← l1, ← l2]; exact congrArg Prod.fst hb⟩

omit [IsFiniteMeasure ν] [Fact (ν (lab ⁻¹' S) ≠ 0)] in
lemma sec_diag {Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)} {P : PlaqueAtlas I.G Wf p}
    {Gd : Set I.G.Mt} {y : (ℕ × P.𝒜) × (Fin p → ℝ)} {j : ℕ} (e : y.1.1 = j)
    (h : I.G.sec (PlaqueAtlasT.toZero P y.1.1 y) ∈ Gd) :
    I.G.sec (PlaqueAtlasT.toZero P j y) ∈ Gd := by
  subst e; exact h

/-- one patch, one visit: the pairs of `E` have mass at most `ε`, when the matched pairs of `Pr` at
the hits off a set of mass `ε` are not in `E`, and almost every pair is in `Pr` -/
lemma visit_mass (Q : DiscPatchIn D Wf ν S C Ln W Bst Rs j₀ Kc δy cy Gs)
    (i : Fin Q.Kp) (N j : ℕ) {H : ℕ → ℕ → Set (unitAreaLocus A)}
    (hH : H N j ⊆ patchHs (Q.layer.ιp i) (Q.layer.Hcp i) j) (hHm : MeasurableSet (H N j))
    (hv : ∀ N j, Measurable (patchV W Bst (Q.layer.ιp i) (Q.layer.Hcp i) N j))
    {κ' : ℕ → ℕ → Kernel (ℤ × Lb D Wf Q.n) (ℕ × (atl D Wf).𝒜)}
    (hκ' : κ' N j = (Q.layer.κc i N j).comap (Q.layer.ψp C i N j) (Q.layer.measurable_ψp C i N j))
    {Bd : Set (unitAreaLocus A)} {ε : ℝ≥0∞} (hBd : stageMeas ν lab S Bd ≤ ε)
    {E Pr : Set (unitAreaLocus A × (ℕ × (atl D Wf).𝒜))}
    (hE : ∀ ω ∉ Bd, ω ∈ H N j → ∀ a' : Lb D Wf Q.n, a'.1 = j → a'.2 ∈ Q.Ap i →
      binQ D Wf C Q.n Q.pt j (patchV W Bst (Q.layer.ιp i) (Q.layer.Hcp i) N j ω).1 a' =
        binQ D Wf C Q.n Q.pt j (patchV W Bst (Q.layer.ιp i) (Q.layer.Hcp i) N j ω).1
          (rdQ D Wf Q.n j ω).1 → (ω, glT D Wf Q.n a') ∈ Pr → (ω, glT D Wf Q.n a') ∉ E)
    (hPr : ∀ᵐ q ∂(hitE (stageMeas ν lab S) H (patchV W Bst (Q.layer.ιp i) (Q.layer.Hcp i)) hv κ'
      N j), q ∈ Pr) :
    hitE (stageMeas ν lab S) H (patchV W Bst (Q.layer.ιp i) (Q.layer.Hcp i)) hv κ' N j E ≤ ε := by
  have h1 : hitE (stageMeas ν lab S) H (patchV W Bst (Q.layer.ιp i) (Q.layer.Hcp i)) hv κ' N j E ≤
      hitE (stageMeas ν lab S) H (patchV W Bst (Q.layer.ιp i) (Q.layer.Hcp i)) hv κ' N j
        (E ∩ Pr) := by
    refine measure_mono_ae ?_
    filter_upwards [hPr] with q hq hqE using ⟨hqE, hq⟩
  refine h1.trans ((hitE_patch Q i N j hH hHm hv hκ' (measurableSet_toMeasurable
    (stageMeas ν lab S) Bd)
    (E := E ∩ Pr) fun ω hω a' ha1 ha2 hb hωH hq => ?_).trans ?_)
  · exact hE ω (fun h => hω (subset_toMeasurable _ _ h)) hωH a' ha1 ha2 hb hq.2 hq.1
  · rw [measure_toMeasurable]; exact hBd

set_option maxHeartbeats 1600000 in
/-- **`CloseAll` for the constructed patches from the statement at the sources** (tex 3404–3413).
`hpt`: the Borel functions `f` of the terminal centre are named by the prover; at every late visit
there is a set `Bd` of small mass such that every source off it, at a retained hit, and every label
of its matching cell with a good end of the label of the source in `T n`, are close to the limiting
position -/
theorem closeAll_of_pt {FI : FlatInputs I.G} {rF : ℕ}
    {Fg : Cover.FlatBundle FI 0 → Cover.FlatBundle.bSub FI rF}
    {Fk : Cover.FlatBundle FI 0 → Cover.FlatBundle.bSub FI (rF + 1)}
    (hKc : MeasurableSet Kc) (GD : GeomData I) {dw dq : ℕ}
    (Pc : CaseParam.PCoord I (Measure (unitAreaLocus A)) dw dq)
    (Q : StagePatches D Wf ν hνM hνC S CI Kc hWD hp δy cy Gs)
    (hHg : ∀ j, Ln.H j ⊆ I.G.good)
    (I7 : Sec7Inputs I.G)
    (hL : LabelData ν lab) (hSm : MeasurableSet S)
    (hlblS : ∀ᵐ ω ∂ν, ∀ j, PlaqueAtlasT.earlyPt (atl D Wf) j ω ∈ PlaqueAtlasT.hitReg (atl D Wf) j →
      C.lblR (PlaqueAtlasT.earlyPt (atl D Wf) j ω).1 = lab ω)
    (hfacts : ∀ᵐ ζ ∂ν, lab ζ ∈ S → ∀ j : ℕ, LabFacts I lab Wst p (bwd j (lab ζ)))
    {Cy₀ : ℝ≥0} (hY : YTail I ν δy cy Cy₀)
    {CN : ℝ} (hN : ∀ j, ∀ x ∈ Ln.H j, SL2.aSL (-(j : ℝ)) • x ∈ Q.Cb →
      |Ln.flatLog j x - hod j x| ≤ CN)
    (hHs : ∀ n, Sat14Com.HsecAll (sub D n) Wf ν S Ln δy.1)
    (hH1 : ∀ᵐ ω ∂ν, lab ω ∈ S → ∀ j, ω ∈ Ln.H j) (hGs : ∀ᵐ ω ∂(stageMeas ν lab S), ω ∈ Gs.1)
    (hLnl : ∀ j, ∀ x ∈ Ln.H j, Ln.lbl j x = (PlaqueAtlasT.earlyPt (atl D Wf) j x).1)
    (DL : Sat8Depth.FlagLabelIn I FI Fg Fk (atl D Wf) Kc)
    {Pf : I.G.Mt → Matrix (Fin I.G.V.dV) (Fin I.G.V.dV) ℝ} (hPm : Measurable Pf)
    {k : ℕ} {f : I.G.Mt → Fin k → ℝ} (hf : Measurable f)
    (hpt : ∀ (R T : ℕ → Set I.G.Mt) (Gr : ℕ → Set (unitAreaLocus A)),
      InnerFam I7 GD Pc hPm lab (stageMeas ν lab S) R T Gr → (∀ n, ContinuousOn f (T n)) →
      ∃ n₀, ∀ J n, J ≤ n → n₀ ≤ n → ∀ e : ℝ, 0 < e → ∀ ε : ℝ≥0∞, ε ≠ 0 →
      ∃ j₁, ∀ j, j₁ ≤ j → ∃ Bd : Set (unitAreaLocus A), stageMeas ν lab S Bd ≤ ε ∧
        ∀ (i : Fin Q.Kp) (N : ℕ), ∀ ω ∉ Bd,
          ω ∈ patchHs (Q.layer.ιp i) (Q.layer.Hcp i) j →
          PlaqueAtlasT.earlyPt (atl D Wf) j ω ∈ (stageCR (atl D Wf) ν hνM hνC lab S CI.toV2).Rt →
          (stageCR (atl D Wf) ν hνM hνC lab S CI.toV2).j₀ ≤ j → ω ∈ Gr J →
          ∀ a' : Lb D Wf Q.n, a'.1 = j → a'.2 ∈ Q.Ap i →
          binQ D Wf C Q.n Q.pt j (mjOf W Bst (patchHs (Q.layer.ιp i) (Q.layer.Hcp i)) N j ω) a' =
            binQ D Wf C Q.n Q.pt j (mjOf W Bst (patchHs (Q.layer.ιp i) (Q.layer.Hcp i)) N j ω)
              (rdQ D Wf Q.n j ω).1 →
          ∀ ω', ω' = PlaqueAtlasT.toZero (atl D Wf) j (glT D Wf Q.n a',
            Q.Φg i N j (PlaqueAtlasT.earlyPt (atl D Wf) j ω, glT D Wf Q.n a')) →
          ω' ∈ I.G.good → C.LC.code (lab ω') = C.LC.code (lab ω) → I.G.sec ω' ∈ T n →
          PairClose (atl D Wf) FI Fg Fk Pc lab DL.ln GD Pf e
            (mjOf W Bst (patchHs (Q.layer.ιp i) (Q.layer.Hcp i)) N j ω) j ω (glT D Wf Q.n a') ω') :
    CloseAll GD (atl D Wf) ν hνM hνC lab S Pc Kc CI I7 hWD hLnl DL hPm
      (fam Q I7 hL hSm hlblS hfacts hY hN hHs hH1 hGs hLnl) Gs := by
  refine ⟨k, f, hf, fun R T Gr hIn hfc => ?_⟩
  obtain ⟨n₀, hn₀⟩ := hpt R T Gr hIn hfc
  refine ⟨n₀, fun J n hJn hn Gd hGd _ Bad₁ hBm hB₁ i e he ε hε => ?_⟩
  set ρ := stageMeas ν lab S with hρ
  set v := (stageRow hνM hνC CI (fam Q I7 hL hSm hlblS hfacts hY hN hHs hH1 hGs hLnl).L hWD hLnl i
      ((fam Q I7 hL hSm hlblS hfacts hY hN hHs hH1 hGs hLnl).PR i)).measurable_patchV with hv
  have hε' : ENNReal.ofReal (ε / 2) ≠ 0 := (ENNReal.ofReal_pos.2 (by positivity)).ne'
  obtain ⟨j₁, hj₁⟩ := hn₀ J n hJn hn e he _ hε'
  set H : ℕ → ℕ → Set (unitAreaLocus A) := fun _ j =>
    patchHs ((stageMsg ν hνM hνC lab S CI (fam Q I7 hL hSm hlblS hfacts hY hN hHs hH1 hGs
        hLnl).L).ιp i) ((stageMsg ν hνM hνC lab S CI (fam Q I7 hL hSm hlblS hfacts hY hN hHs hH1 hGs
        hLnl).L).Hcp i) j ∩
      (PlaqueAtlasT.earlyPt (atl D Wf) j ⁻¹' (Kc ∩ (stageCR (atl D Wf) ν hνM hνC lab S CI.toV2).Rt)
          ∩ (Gr J ∩ Gs.1)) with hH
  set M := hitE ρ H (patchV W Bst ((stageMsg ν hνM hνC lab S CI (fam Q I7 hL hSm hlblS hfacts hY hN
      hHs hH1 hGs hLnl).L).ιp i)
    ((stageMsg ν hνM hνC lab S CI (fam Q I7 hL hSm hlblS hfacts hY hN hHs hH1 hGs hLnl).L).Hcp i)) v
        ((stageMsg ν hνM hνC lab S CI (fam Q I7 hL hSm hlblS hfacts hY hN hHs hH1 hGs hLnl).L).κp i)
        with hM
  have hGrm : MeasurableSet (Gr J) := hIn.2.2.1 J
  have hRetm : ∀ j, MeasurableSet
      (PlaqueAtlasT.earlyPt (atl D Wf) j ⁻¹' (Kc ∩ (stageCR (atl D Wf) ν hνM hνC lab S CI.toV2).Rt)
          ∩ (Gr J ∩ Gs.1)) := fun j =>
    ((PlaqueAtlasT.measurable_earlyPt (atl D Wf) j) (hKc.inter (stageCR (atl D Wf) ν hνM hνC lab S
        CI.toV2).measurableSet_Rt)).inter
      (hGrm.inter Gs.2)
  have hM1 : ∀ N j E, M N j E ≤ 1 := fun N j E => by
    refine (measure_mono (subset_univ E)).trans ?_
    rw [hM, hitE, Measure.compProd_apply_univ, Measure.restrict_apply_univ]
    exact prob_le_one
  -- one visit
  have key : ∀ N j, (stageCR (atl D Wf) ν hνM hνC lab S CI.toV2).j₀ ≤ j → j₁ ≤ j →
      M N j {q | (stageMsg ν hνM hνC lab S CI (fam Q I7 hL hSm hlblS hfacts hY hN hHs hH1 hGs
          hLnl).L).Φp i N j q ∉ Bad₁ ∧
        ¬ PairClose (atl D Wf) FI Fg Fk Pc lab DL.ln GD Pf e
          (patchV W Bst ((stageMsg ν hνM hνC lab S CI (fam Q I7 hL hSm hlblS hfacts hY hN hHs hH1
              hGs hLnl).L).ιp i)
            ((stageMsg ν hνM hνC lab S CI (fam Q I7 hL hSm hlblS hfacts hY hN hHs hH1 hGs
                hLnl).L).Hcp i) N j q.1).1 j q.1 q.2
          (PlaqueAtlasT.toZero (atl D Wf) j ((stageMsg ν hνM hνC lab S CI (fam Q I7 hL hSm hlblS
              hfacts hY hN hHs hH1 hGs hLnl).L).Φp i N j q))} ≤
        ENNReal.ofReal (ε / 2) := by
    intro N j hj0 hj
    obtain ⟨Bd, hBd, hpc⟩ := hj₁ j hj
    set Pr : Set (unitAreaLocus A × (ℕ × (atl D Wf).𝒜)) :=
      {q | PlaqueAtlasT.toZero (atl D Wf) j ((stageMsg ν hνM hνC lab S CI (fam Q I7 hL hSm hlblS
          hfacts hY hN hHs hH1 hGs hLnl).L).Φp i N j q) ∈
          I.G.good ∧
        C.LC.code (lab (PlaqueAtlasT.toZero (atl D Wf) j
          ((stageMsg ν hνM hνC lab S CI (fam Q I7 hL hSm hlblS hfacts hY hN hHs hH1 hGs hLnl).L).Φp
              i N j q))) = C.LC.code (lab q.1)} with hPr
    have hmZ : Measurable fun q : unitAreaLocus A × (ℕ × (atl D Wf).𝒜) =>
        PlaqueAtlasT.toZero (atl D Wf) j ((stageMsg ν hνM hνC lab S CI (fam Q I7 hL hSm hlblS hfacts
            hY hN hHs hH1 hGs hLnl).L).Φp i N j q) :=
      (PlaqueAtlasT.measurable_toZero (atl D Wf) j).comp
        ((stageMsg ν hνM hνC lab S CI (fam Q I7 hL hSm hlblS hfacts hY hN hHs hH1 hGs hLnl).L).hΦp i
            N j)
    have hPrm : MeasurableSet Pr := by
      have a1 := hmZ (Sheets717.measurableSet_good (G := I.G))
      have a2 := measurableSet_eq_fun (C.LC.hcode.comp (hL.meas.comp hmZ))
        (C.LC.hcode.comp (hL.meas.comp (measurable_fst (α := unitAreaLocus A)
          (β := ℕ × (atl D Wf).𝒜))))
      exact a1.inter a2
    set RR := stageRow hνM hνC CI (fam Q I7 hL hSm hlblS hfacts hY hN hHs hH1 hGs hLnl).L hWD hLnl i
        ((fam Q I7 hL hSm hlblS hfacts hY hN hHs hH1 hGs hLnl).PR i) with hRR
    have hae : ∀ᵐ q ∂(M N j), q ∈ Pr := by
      have := (fam Q I7 hL hSm hlblS hfacts hY hN hHs hH1 hGs hLnl).sb𝒜p
      refine ae_matched ((fam Q I7 hL hSm hlblS hfacts hY hN hHs hH1 hGs hLnl).PBI i) ((fam Q I7 hL
          hSm hlblS hfacts hY hN hHs hH1 hGs hLnl).hfib i) RR.hι RR.hHc RR.hθm RR.hθ RR.hW
        (fun j => (stageCR (atl D Wf) ν hνM hνC lab S CI.toV2).hι j (stageCR (atl D Wf) ν hνM hνC
            lab S CI.toV2).measurableSet_Rt) v (hRetm j) hj0 (fun ω h => h.1.2) rfl hPrm ?_
      intro ω hω a' hb hx hΦ
      have h1 := partner_mem Q hHg i j hω.1 hb (not_not.1 hx)
      show PlaqueAtlasT.toZero (atl D Wf) j ((fam Q I7 hL hSm hlblS hfacts hY hN hHs hH1 hGs
          hLnl).L.Φp i N j (ω, ((fam Q I7 hL hSm hlblS hfacts hY hN hHs hH1 hGs hLnl).PBI i).gl a'))
          ∈ I.G.good ∧
        C.LC.code (lab (PlaqueAtlasT.toZero (atl D Wf) j
          ((fam Q I7 hL hSm hlblS hfacts hY hN hHs hH1 hGs hLnl).L.Φp i N j (ω, ((fam Q I7 hL hSm
              hlblS hfacts hY hN hHs hH1 hGs hLnl).PBI i).gl a')))) = C.LC.code (lab ω)
      have hΦ' : (fam Q I7 hL hSm hlblS hfacts hY hN hHs hH1 hGs hLnl).L.Φp i N j (ω, ((fam Q I7 hL
          hSm hlblS hfacts hY hN hHs hH1 hGs hLnl).PBI i).gl a') = _ := hΦ
      rw [hΦ']
      exact h1
    refine visit_mass Q i N j (H := H) (κ' := (stageMsg ν hνM hνC lab S CI (fam Q I7 hL hSm hlblS
        hfacts hY hN hHs hH1 hGs hLnl).L).κp i)
      inter_subset_left (((stageMsg ν hνM hνC lab S CI (fam Q I7 hL hSm hlblS hfacts hY hN hHs hH1
          hGs hLnl).L).hιp i j
        ((stageMsg ν hνM hνC lab S CI (fam Q I7 hL hSm hlblS hfacts hY hN hHs hH1 hGs hLnl).L).hHcp
            i j)).inter (hRetm j)) v rfl hBd (Pr := Pr) ?_ hae
    intro ω hω hωH a' ha1 ha2 hb hq hE
    have h5 := sec_diag (j := j) ha1 (hB₁ _ hE.1)
    exact hE.2 (hpc i N ω hω hωH.1 hωH.2.1.2 hj0 hωH.2.2.1 a' ha1 ha2 hb _ rfl hq.1 hq.2 (hGd h5))
  refine filter_sum_le (j₁ := j₁) (fun N j => ?_) hε (fun N j hj0 hj => ?_)
  · exact hM1 N j _
  · exact key N j hj0 hj

end Sat17Com
end RationalBilliards
