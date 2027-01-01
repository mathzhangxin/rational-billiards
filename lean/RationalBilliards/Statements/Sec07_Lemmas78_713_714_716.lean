/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Statements.Sec08to11_Propositions98_103_111
import RationalBilliards.Sec10_Mixed.EnlargedSectionVolume

/-!
# Lemmas 7.8, 7.13, 7.14, 7.16, Corollary 7.15 and the induction of Section 12.1

For every orbit closure of every stratum (`Setting`), every measure `ν` with the hypotheses of
Theorem 1.10 (`Setting.Initial`) and every choice of the data of the stages of Section 7.4
(`Setting.StageData`), with no further premise:

* `Setting.lemma_7_8` (tex 2424–2445): flat volume along `span(y, S)`, the first stage;
* `Setting.lemma_7_13` (tex 2572–2583): `J_x ∩ Q` is discrete;
* `Setting.corollary_7_15` (tex 2614–2626): the trichotomy, on whole labels;
* `Setting.lemma_7_16` (tex 2629–2657): the centered measure is genuinely invariant under the
  identity component of `J_x`, in the scalar and in the mixed case;
* `Setting.lemma_7_14` (tex 2585–2612, 2659): a scalar line advances the stage;
* `Setting.section_10_1` (tex 4111–4125): section volume along the plane enlarged by the mixed line;
* `Setting.section_12_1` (tex 4963–4983): the induction on the stages.

`section_12_1` speaks of exceptional labels.  By Theorem 1.10 there are none (`ν = μ`), and the
paper argues by contradiction; so in the end it concerns no label.

`genuine_of_lineAt` is Lemma 7.16 at one label, for a line that depends on the larger coset.

No `sorry`, no axiom of its own.
-/

open MeasureTheory Filter Topology Set Matrix
open scoped ENNReal NNReal MatrixGroups

namespace RationalBilliards
namespace Sat21

open Dynamics Moduli Sat19 Sec13 Thm18 Thm18.Cover Thm18.Cover.FlatBundle Top10

section OneLabel

open Thm18.StratumInputs LabelMeas Centered Units2 MixedCoset ShortDirBoxes CaseParam

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ} [hS : IsAbelianStratum g κ A]
  {𝔐 : SurfaceModel g κ A} {μ : Measure (unitAreaLocus A)} {I : StratumInputs 𝔐 μ} {dw dq : ℕ}

/-- the quotient measure on `W⁺/W` is invariant under the translations of the second coordinate that
preserve the measure on `W⁺` -/
lemma quotMeas_add {G T : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
    [MeasurableSpace G] [BorelSpace G] [NormedAddCommGroup T] [NormedSpace ℝ T]
    [FiniteDimensional ℝ T] [MeasurableSpace T] [BorelSpace T] (μG : Measure G)
    [μG.IsAddHaarMeasure] (θ : Measure (G × T))
    (hinv : ∀ a : G, θ.map (fun p : G × T => (p.1 + a, p.2)) = θ)
    (hfin : ∀ n : ℕ, θ (Metric.closedBall (0 : G) n ×ˢ Metric.closedBall (0 : T) n) ≠ ∞) {v : T}
    (hv : θ.map (· + ((0 : G), v)) = θ) : (quotMeas μG θ).map (· + v) = quotMeas μG θ := by
  have h := quotMeas_map_skew μG θ hinv hfin (LinearEquiv.refl ℝ G) (N₂ := fun _ => 0)
    measurable_const (D := (· + v)) (measurable_add_const v)
  have e : (fun p : G × T => ((LinearEquiv.refl ℝ G) p.1 + 0, p.2 + v)) = (· + ((0 : G), v)) :=
    funext fun p => Prod.ext rfl rfl
  rw [e, hv] at h
  have hdet : LinearMap.det ((LinearEquiv.refl ℝ G : G ≃ₗ[ℝ] G) : G →ₗ[ℝ] G) = 1 := by
    rw [LinearEquiv.refl_toLinearMap, LinearMap.det_id]
  rw [hdet, inv_one, abs_one, ENNReal.ofReal_one, one_smul] at h
  exact h.symm

/-- **Lemma 7.16 at one label, pointwise part**: at a retained centre `p` where the identity
component of `J_p` is the line `ℝ(1, l)` of the larger coset and the logarithmic multiplier per unit
vanishes, the centered measure is genuinely invariant under that line. -/
theorem genuine_at {dq' : ℕ} {Dl : I.CoordData dw dq} (D : CDQ.CoordDataQ Dl dq')
    (η : Measure (unitAreaLocus A)) {p : I.G.Mt} (hpG : p ∈ Dl.GsetU η)
    (hline : Sat9Leaves.LineAt D η p) (h0 : BoxQ.ΛQ D η p = 0) :
    ∀ v ∈ lineal (rayStab (Tq dq) (Dl.zetaU η p)),
      (Dl.zetaU η p).map (· + v) = Dl.zetaU η p := by
  intro v hv
  have hG : Dl.Good η p := Dl.GoodU_one η hpG
  have := isLocallyFiniteMeasure_of_closedBall (Dl.θc η p) hG.2.1
  have hinv : ∀ a : Ew dw, (Dl.θc η p).map (fun z : Ew dw × Tq dq => (z.1 + a, z.2)) =
      Dl.θc η p := fun a => by
    have e : (fun z : Ew dw × Tq dq => (z.1 + a, z.2)) = (· + (a, 0)) :=
      funext fun z => Prod.ext rfl (add_zero _).symm
    rw [e]; exact Dl.flat_all η hG a
  have hfin : ∀ k : ℕ, Dl.θc η p (Metric.closedBall (0 : Ew dw) k ×ˢ
      Metric.closedBall (0 : Tq dq) k) ≠ ∞ := fun k => by
    rw [closedBall_prod_same, Prod.mk_zero_zero]; exact (hG.2.1 k).ne
  have key : (Dl.θc η p).map (· + ((0 : Ew dw), v)) = Dl.θc η p := by
    by_cases hz : Dl.θc η p = 0
    · rw [hz, Measure.map_zero]
    have hline' : lineal (rayStab (Tq dq) (Dl.zetaU η p)) =
      Submodule.span ℝ {((1 : ℝ), D.lq (Dl.qc p))} := hline
    have hmem : ((1 : ℝ), D.lq (Dl.qc p)) ∈ lineal (rayStab (Tq dq) (Dl.zetaU η p)) := by
      rw [hline']; exact Submodule.mem_span_singleton_self _
    have e2 : ∀ t : ℝ, (· + t • BoxQ.uL dw (D.lq (Dl.qc p))) =
        fun z : Ew dw × Tq dq => (z.1, z.2 + t • ((1 : ℝ), D.lq (Dl.qc p))) := fun t =>
      funext fun z => Prod.ext (by simp [BoxQ.uL]) rfl
    have hmul : ∀ t : ℝ, ∃ c : ℝ, 0 < c ∧
        (Dl.θc η p).map (· + t • BoxQ.uL dw (D.lq (Dl.qc p))) =
          ENNReal.ofReal c • Dl.θc η p := by
      intro t
      obtain ⟨c, hc0, hct, hc⟩ := Dl.exists_map_snd_of_rayStabU η hpG (hmem t)
      exact ⟨c.toReal, ENNReal.toReal_pos hc0 hct, by rw [ENNReal.ofReal_toReal hct, ← hc, e2 t]⟩
    choose cf hcf0 hcf using hmul
    obtain ⟨lam, hlam⟩ := exists_exp_multiplier (Dl.θc η p) hz _ cf hcf0 hcf
    have hr : ∀ t : ℝ, (Dl.θc η p).map (· + t • BoxQ.uL dw (D.lq (Dl.qc p))) =
        ENNReal.ofReal (Real.exp (lam * t)) • Dl.θc η p := fun t => by rw [hcf t, hlam t]
    have hl0 : lam = 0 := abs_eq_zero.1 ((ΛQ_eq_of_rate D η hG hz hr).symm.trans h0)
    rw [hline', Submodule.mem_span_singleton] at hv
    obtain ⟨t, rfl⟩ := hv
    have h1 := hr t
    rw [hl0, zero_mul, Real.exp_zero, ENNReal.ofReal_one, one_smul] at h1
    have e3 : t • BoxQ.uL dw (D.lq (Dl.qc p)) =
        ((0 : Ew dw), t • ((1 : ℝ), D.lq (Dl.qc p))) := Prod.ext (by simp [BoxQ.uL]) rfl
    rwa [e3] at h1
  obtain ⟨a, ha0, hat, ha⟩ := normalize_eq (quotMeas (volume : Measure (Ew dw)) (Dl.θc η p))
  rw [Dl.zetaU_of_mem η hpG, CoordData.ζ₀, ha,
    Measure.map_smul _ (measurable_add_const v).aemeasurable, quotMeas_add _ _ hinv hfin key]

/-- **Lemma 7.16 at one label, the multiplier** (tex 2634–2657): if at almost every complete centre
the identity component of `J_x` is the line `ℝ(1, l)`, `l` a measurable function of the larger coset
(`l = 0` is the scalar line), then at almost every complete centre the absolute logarithmic
multiplier along this line is zero. -/
theorem ae_ΛQ_eq_zero (I7 : Sec7Inputs I.G) (GD : GeomData I)
    (hdeck : I.G.DeckPermutesComponents) {dq' : ℕ} {Dl : I.CoordData dw dq}
    (D : CDQ.CoordDataQ Dl dq') (η : Measure (unitAreaLocus A)) [IsProbabilityMeasure η]
    (hline : I.CaseAt (Sat9Leaves.LineAt D η) η)
    (hQK : ∀ q, Dl.ιQ *ᵥ q ∈ I.G.V.K)
    (hF : ∀ᵐ p ∂(I.G.lift η), Top34.FrameFacts Dl p)
    (hfd : ∀ γ : I.G.Γ, ∀ᵐ p ∂(I.G.lift η), ∃ lam : ℝ, lam ≠ 0 ∧ FrameDeck Dl p γ lam)
    (hcompl : ∀ᵐ x ∂η, ∀ p : I.G.Mt, I.G.pr p = x → I.G.comp p ∈ I.G.completeC)
    (φ : ℕ → ℕ) (hφ : StrictMono φ)
    (htight : ∀ ε : ℝ≥0∞, 0 < ε → ∃ K : Set (unitAreaLocus A), IsCompact K ∧
      ∀ k, η {x | SL2.aSL (-((φ k : ℕ) : ℝ)) • x ∉ K} ≤ ε)
    (hy : ∀ᵐ x ∂η, ∀ p : I.G.Mt, I.G.pr p = x → I.G.YperpEventually p)
    (hgoodx : ∀ᵐ x ∂η, x ∈ I.G.good) (hgood : ∀ᵐ p ∂(I.G.lift η), Dl.Good η p) :
    I.CaseAt (fun p => BoxQ.ΛQ D η p = 0) η := by
  have hcl : ∀ᵐ p ∂(I.G.lift η), I.G.comp p ∈ I.G.completeC := I.ae_lift_of_ae η hcompl
  have hF' : ∀ᵐ p ∂(I.G.lift η), Dl.Full p ∧
      ∀ c, I.G.V.Ωf (Dl.Z p *ᵥ c) (I.G.dev p).2 = 0 := by
    filter_upwards [hF, hcl] with p h1 h2 using h1 h2
  have hfull : ∀ᵐ p ∂(I.G.lift η), Dl.Full p := hF'.mono fun p h => h.1
  have hcq1 : ∀ᵐ p ∂(I.G.lift η), BoxQ.cq Dl (emixOf D) p = 1 := by
    filter_upwards [hcl, hF'] with p hpc hp
    exact cq_emixOf D hpc hp.1 hp.2
  have hcq : AEMeasurable (BoxQ.cq Dl (emixOf D)) (I.G.lift η) :=
    aemeasurable_const (b := (1 : ℝ)).congr (hcq1.mono fun p h => h.symm)
  have hcase : I.CaseAt (· ∈ CosetSec.ScalSetQ D (emixOf D) η) η := by
    unfold StratumInputs.CaseAt at hline ⊢
    filter_upwards [hline, hF'] with p h1 h2 hpc
    exact ⟨h1 hpc, fun hc' => linkQ_emixOf D hc' h2.2⟩
  have hW : ∀ᵐ p ∂(I.G.lift η), EquivStageClass.WFeq Dl (Top34.frameW Dl) p :=
    hF.mono fun p hp hc => (Top34.dirOf_spec Dl hc hp).2.2 hc
  have hfdQ := Sat9Leaves.ae_deckDataQ I7 GD hdeck D η hQK hcl hfull hfd hgood hline
  have hWin := hW.mono fun p hp => hp.toWFin
  have hcq' : AEMeasurable (BoxQ.cq Dl (shortDirQ (Top34.frameW Dl) (emixOf D)))
      (I.G.lift η) := hcq.congr (hWin.mono fun p hp => (cq_shortDirQ Dl _ _ hp).symm)
  obtain ⟨B, hBm, hB0, hUT⟩ := exists_unitSetQ D η I7 _ _ hcq' hcase hgood hW hfdQ
  have hcase' := caseAt_scalSetQ_shortDirQ D (Top34.frameW Dl) hcase hWin
  have hM := (boxQU GD D η _ (measurable_shortDirQ GD (Top34.measurable_frameW GD Dl)
    (measurable_emixOf GD D)) hcq' B hBm hUT hB0 hgoodx hcompl).ae_MQmes_eq_zero I7 hcase' hcompl
    φ hφ htight hy hgoodx hgood
  unfold StratumInputs.CaseAt
  filter_upwards [hM, hcq'.ae_eq_mk, hWin, hcq1] with p h1 h2 h3 h4 _
  rwa [BoxQ.MQmes, ← h2, cq_shortDirQ Dl _ _ h3, h4, abs_one, one_mul] at h1

/-- **Lemma 7.16 (A translation line carries length) at one label** (tex 2629–2657): where the
identity component of `J_x` is the line `ℝ(1, l)` of the larger coset and the multiplier vanishes,
the centered measure is genuinely invariant under this line. -/
theorem genuine_of_lineAt {dq' : ℕ} {Dl : I.CoordData dw dq} (D : CDQ.CoordDataQ Dl dq')
    (η : Measure (unitAreaLocus A)) (hline : I.CaseAt (Sat9Leaves.LineAt D η) η)
    (hgood : ∀ᵐ p ∂(I.G.lift η), Dl.Good η p) (h0 : I.CaseAt (fun p => BoxQ.ΛQ D η p = 0) η) :
    I.CaseAt (fun p => ∀ v ∈ lineal (rayStab (Tq dq) (Dl.zetaU η p)),
      (Dl.zetaU η p).map (· + v) = Dl.zetaU η p) η := by
  unfold StratumInputs.CaseAt at hline h0 ⊢
  filter_upwards [hline, h0, Dl.ae_mem_GsetU η hgood] with p h1 h2 h3 hc
  exact genuine_at D η h3 (h1 hc) (h2 hc)

/-- the scalar line as a line of the larger cosets: `l = 0` -/
def zeroLine (Dl : I.CoordData dw dq) : CDQ.CoordDataQ Dl 0 := ⟨fun _ => 0, measurable_const, 0⟩

/-- coordinate data that do not depend on the label, as a family -/
noncomputable def constP (Dl : I.CoordData dw dq) : PCoord I (Sat10Mix.Lbl I) dw dq :=
  ⟨fun _ => Dl, Dl.measurable_A.comp measurable_snd, Dl.measurable_e.comp measurable_snd,
    measurable_const⟩

/-- for the scalar line the multiplier is the one of (7.3) -/
lemma ΛQ_zeroLine (Dl : I.CoordData dw dq) (η : Measure (unitAreaLocus A)) (p : I.G.Mt) :
    BoxQ.ΛQ (zeroLine Dl) η p = Dl.Λc η p := by
  have e : BoxQ.shQ (dw := dw) (0 : Fin dq → ℝ) = id := by
    funext z
    simp [BoxQ.shQ]
  have h : BoxQ.θS (zeroLine Dl) η = Dl.θc η := by
    funext q
    change (Dl.θc η q).map (BoxQ.shQ (dw := dw) (0 : Fin dq → ℝ)) = _
    rw [e, Measure.map_id]
  rw [BoxQ.ΛQ, h, CoordData.Λc]

end OneLabel

/-! ### The labels of the stages -/

namespace Setting

variable {g m : ℕ} {κ : Fin m → ℕ} {S : Setting g κ} {ν : Measure (unitAreaLocus S.P.A)}
  (D : S.StageData ν)

/-- the geometric data of Section 7 -/
theorem i7 (S : Setting g κ) : Sec7Inputs S.I.G := Sat8.sec7Inputs S.T.C.G S.T.C₀.G.stdCmp

/-- the boxes and marked lifts -/
noncomputable def gd (S : Setting g κ) : GeomData S.I :=
  S.T.GD S.hg S.hκ S.hμ.affine S.hμ.ergodic

/-- deck maps permute the components -/
theorem deckPerm (S : Setting g κ) : S.I.G.DeckPermutesComponents := Sat8.deckPermutes S.T.C.G

namespace StageData

/-- (D) the almost sure properties of a label that Section 7 uses: it is an ergodic probability
measure, almost every point has one branch, lies on complete leaves (Lemma 7.2), is in the good set
of Lemma 5.7 and satisfies (5.3), and the label is tight along a sequence of times -/
structure GoodLabel (η : Measure (unitAreaLocus S.P.A)) : Prop where
  prob : IsProbabilityMeasure η
  erg : ErgodicSMul horocycleSubgroup (unitAreaLocus S.P.A) η
  good : ∀ᵐ x ∂η, x ∈ S.I.G.good
  compl : ∀ᵐ x ∂η, ∀ p : S.I.G.Mt, S.I.G.pr p = x → S.I.G.comp p ∈ S.I.G.completeC
  rd : ∀ᵐ x ∂η, S.I.RdGood S.FI D.Fl (S.I.Gd57 S.FI Kc (Γm S.I) (Γp S.I) D.Fl) x
  yperp : ∀ᵐ x ∂η, ∀ p : S.I.G.Mt, S.I.G.pr p = x → S.I.G.YperpEventually p
  tight : ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ ε : ℝ≥0∞, 0 < ε →
    ∃ K : Set (unitAreaLocus S.P.A), IsCompact K ∧
      ∀ k, η {x | SL2.aSL (-((φ k : ℕ) : ℝ)) • x ∉ K} ≤ ε

/-- **almost every label is good** -/
theorem ae_goodLabel (h : S.Initial ν) (D : S.StageData ν) : ∀ᵐ z ∂ν, D.GoodLabel (D.lab z) := by
  have := S.coverFacts
  have := h.prob
  have hrow : ∀ q : S.I.G.Mt, S.I.G.harmQ q (S.I.G.dev q).2 ≤ 1 := fun q => (S.T.hRS.harm_y q).le
  have hdec := ErgodicDecompositionP.hasErgodicDecomposition_upperTriangular (A := S.P.A)
    S.hg S.hκ S.P.𝔐
  have hbind := (labelData_of_isLabelling ν h.uInv D.lab D.isLab).bind
  have hy := S.I.ae_yperp_of_inputs S.hg S.hκ S.x₀ S.hμ.affine S.hμ.ergodic S.hμ.support S.hdich
    S.huniq (Sat6.hlen S.P.𝔐) S.hmb S.FI S.osel hrow ν h.carried h.uInv h.sys h.height
  have hc := S.I.ae_complete_of_inputs S.hg S.hκ S.x₀ S.hμ.affine S.hμ.ergodic S.hμ.support hdec
    S.hdich S.huniq (Sat6.hlen S.P.𝔐) S.FI S.osel hrow ν h.uInv h.sys h.height h.ae_good
  filter_upwards [D.isLab.2, ae_ae_of_bind ν D.lab D.isLab.1 hbind h.ae_good,
    ae_ae_of_bind ν D.lab D.isLab.1 hbind hc,
    ae_ae_of_bind ν D.lab D.isLab.1 hbind (EarlierLaws.ae_rdGood_zero D.flag.2.2),
    ae_ae_of_bind ν D.lab D.isLab.1 hbind hy,
    ae_label_subseq_tight S.hg S.hκ S.P.𝔐 S.x₀ ν h.uInv D.lab D.isLab h.height]
    with z h1 h2 h3 h4 h5 h6
  exact ⟨h1.1, h1.2.1, h2, h3, h4, h5, h6⟩

/-- (D) the coordinate data (7.3) of the positive stage `ℓ` at the label `η` -/
noncomputable abbrev Dp (ℓ : ℕ) (η : Measure (unitAreaLocus S.P.A)) :=
  S.I.Dpos S.FI Kc (Γm S.I) (Γp S.I) D.Fl (D.dimStab η) ℓ η

/-- (D) the coordinate data (7.3) of the negative stage `k` at the label `η` -/
noncomputable abbrev Dn (k : ℕ) (η : Measure (unitAreaLocus S.P.A)) :=
  S.I.Dneg S.FI Kc (Γm S.I) (Γp S.I) D.Fl k η

/-- (D) at the positive stage `ℓ` the identity component of `J_x` is the scalar line, at almost
every centre (the scalar case of Corollary 7.15) -/
def ScalarPos (ℓ : ℕ) (η : Measure (unitAreaLocus S.P.A)) : Prop :=
  S.I.CaseAt (S.I.ScalC ((D.Dp ℓ η).zetaU η)) η

/-- (D) the same at the negative stage `k` -/
def ScalarNeg (k : ℕ) (η : Measure (unitAreaLocus S.P.A)) : Prop :=
  S.I.CaseAt (S.I.ScalC ((D.Dn k η).zetaU η)) η

variable {D} {η : Measure (unitAreaLocus S.P.A)}

/-- (G) the diagonal return charts of Lemma 5.7 at two good points of one component -/
theorem hR57 (D : S.StageData ν) : ∀ p p' : S.I.G.Mt,
    S.I.Good57 S.FI D.Fl Kc (Γm S.I) (Γp S.I) p → S.I.Good57 S.FI D.Fl Kc (Γm S.I) (Γp S.I) p' →
    S.I.G.comp p = S.I.G.comp p' → ∃ R : S.I.G.RelSecondRowCharts p p', ∃ n,
      ∀ j, R.l j ∈ S.I.retK Kc n p ∧ R.l j ∈ S.I.retK Kc n p' :=
  fun p p' hp hp' hc => FlagFlow.hR_of_hRd S.I
    (Sat6.diagCharts S.I S.i7 S.FI S.deckPerm D.Fl Kc (Kc_spec (g := g) (κ := κ)).1
      (Kc_spec (g := g) (κ := κ)).2 (Γm S.I) (Γp S.I)) p p' hp hp' hc

namespace GoodLabel

variable (H : D.GoodLabel η)
include H

theorem posData {ℓ : ℕ} (hℓ : ℓ < D.n) : ∃ D₀,
    S.I.PosData S.FI Kc (Γm S.I) (Γp S.I) D.Fl (D.dimStab η) ℓ η D₀ :=
  have := H.prob
  have := S.isProb
  S.I.posData_exists S.i7 D.Fl D.flag.1.1 D.hR57 (gap_Γ S.I) η H.rd rfl hℓ

theorem negData {k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ D.n) : ∃ D₀,
    S.I.NegData S.FI Kc (Γm S.I) (Γp S.I) D.Fl k η D₀ :=
  have := H.prob
  have := S.isProb
  S.I.negData_exists S.i7 D.Fl D.flag.1.1 D.hR57 (gap_Γ S.I) η H.rd hk1 hk

theorem base : ∀ᵐ p ∂(S.I.G.lift η), S.I.BaseGood S.FI D.Fl (S.I.G.pr p) :=
  S.I.ae_lift_of_ae η (H.rd.mono fun _ hx _ hp => hp ▸ hx.1)

/-- **Lemma 7.11, deck maps**: the centered measures at `p` and `γ p` agree in common units -/
theorem sameUnits_pos {ℓ : ℕ} (hℓ : ℓ < D.n) (γ : S.I.G.Γ) : ∀ᵐ p ∂(S.I.G.lift η),
    Units2.SameUnits ((D.Dp ℓ η).zetaU η p) ((D.Dp ℓ η).zetaU η (γ • p)) := by
  have := H.prob
  have := S.isProb
  refine S.I.ae_sameUnits_Dpos D.Fl _ ℓ η (fun _ γ => ?_) γ
  filter_upwards [Top35.ae_leafDeckAt_pos S.FI D.Fl Kc (Γm S.I) (Γp S.I) S.i7 S.gd S.deckPerm hℓ
    rfl (H.posData hℓ) H.base (S.I.ae_lift_of_ae η H.compl) γ] with p hp _
  exact hp.theta

theorem sameUnits_neg {k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ D.n) (γ : S.I.G.Γ) :
    ∀ᵐ p ∂(S.I.G.lift η),
      Units2.SameUnits ((D.Dn k η).zetaU η p) ((D.Dn k η).zetaU η (γ • p)) := by
  have := H.prob
  refine S.I.ae_sameUnits_Dneg D.Fl k η (fun _ γ => ?_) γ
  filter_upwards [Top35.ae_leafDeckAt_neg S.FI D.Fl Kc (Γm S.I) (Γp S.I) S.i7 S.gd S.deckPerm hk1
    hk (H.negData hk1 hk) H.base (S.I.ae_lift_of_ae η H.compl) γ] with p hp _
  exact hp.theta

/-- **Lemma 7.13 at a good label** -/
theorem discrete_Q (ℓ : ℕ) : ∀ᵐ p ∂(S.I.G.lift η), S.I.G.comp p ∈ S.I.G.completeC →
    ∃ ε : ℝ, 0 < ε ∧ ∀ q : Fin (S.I.G.V.r - D.dimStab η) → ℝ,
      ((0 : ℝ), q) ∈ LabelMeas.rayStab _ ((D.Dp ℓ η).zetaU η p) → ‖q‖ < ε → q = 0 := by
  have := H.prob
  have := H.erg
  obtain ⟨hinj, hK, hS⟩ := S.I.ιQr_spec η rfl
  rw [← S.I.Dpos_ιQ S.FI Kc (Γm S.I) (Γp S.I) D.Fl (D.dimStab η) ℓ η] at hinj hK hS
  exact S.I.hJQ_of_hasJQData S.i7 η _ H.compl (S.I.hasJQData_of_ergodicLabel S.deckPerm
    (fun z hz => ⟨(S.T.J S.hg S.hκ S.hμ.affine S.hμ.ergodic).toDomain ⟨z, hz⟩⟩) η H.good H.compl _
    ((D.Dp ℓ η).jqDataU η S.i7 hinj hK hS))

/-- **Corollary 7.15 at a good label, positive stages** -/
theorem trichotomy {ℓ : ℕ} (hℓ : ℓ < D.n) :
    D.DiscretePos ℓ η ∨ D.ScalarPos ℓ η ∨ D.MixedPos ℓ η :=
  have := H.erg
  S.I.trichotomy_label_units _ ((D.Dp ℓ η).measurable_zetaU η)
    ((D.Dp ℓ η).isFiniteMeasureOnCompacts_zetaU η) ((D.Dp ℓ η).zetaU_uSL η) η
    (H.sameUnits_pos hℓ) H.good (H.discrete_Q ℓ)

/-- **Corollary 7.15 at a good label, negative stages** -/
theorem dichotomy {k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ D.n) : D.DiscreteNeg k η ∨ D.ScalarNeg k η :=
  have := H.erg
  S.I.dichotomy_label_units _ ((D.Dn k η).measurable_zetaU η)
    ((D.Dn k η).isFiniteMeasureOnCompacts_zetaU η) ((D.Dn k η).zetaU_uSL η) η
    (H.sameUnits_neg hk1 hk) H.good

/-- the frames of the positive stage are direct, orthogonal to `y`, and deck equivariant, and almost
every centre is good if there is section volume -/
theorem facts_pos {ℓ : ℕ} (hℓ : ℓ < D.n) (hsec : D.SecPos ℓ η) :
    (∀ q, (D.Dp ℓ η).ιQ *ᵥ q ∈ S.I.G.V.K) ∧
    (∀ᵐ p ∂(S.I.G.lift η), Top34.FrameFacts (D.Dp ℓ η) p) ∧
    (∀ γ : S.I.G.Γ, ∀ᵐ p ∂(S.I.G.lift η), ∃ lam : ℝ, lam ≠ 0 ∧
      ShortDirBoxes.FrameDeck (D.Dp ℓ η) p γ lam) ∧
    ∀ᵐ p ∂(S.I.G.lift η), (D.Dp ℓ η).Good η p := by
  have := H.prob
  have := S.isProb
  have hDs := S.I.Dpos_spec S.FI Kc (Γm S.I) (Γp S.I) (H.posData hℓ)
  obtain ⟨-, hK, -⟩ := S.I.ιQr_spec η rfl
  rw [← S.I.Dpos_ιQ S.FI Kc (Γm S.I) (Γp S.I) D.Fl (D.dimStab η) ℓ η] at hK
  exact ⟨hK, Top34.ae_frameFacts_pos S.FI D.Fl Kc (Γm S.I) (Γp S.I) hℓ rfl hDs H.base,
    fun γ => Top34.ae_frameDeck_pos S.FI D.Fl Kc (Γm S.I) (Γp S.I) hℓ rfl hDs H.base γ,
    S.I.ae_good_pos S.i7 S.FI D.Fl Kc (Γm S.I) (Γp S.I) D.hR57 (gap_Γ S.I) η H.rd H.compl rfl hℓ
      hDs hsec⟩

theorem facts_neg {k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ D.n) (hsec : D.SecNeg k η) :
    (∀ q, (D.Dn k η).ιQ *ᵥ q ∈ S.I.G.V.K) ∧
    (∀ᵐ p ∂(S.I.G.lift η), Top34.FrameFacts (D.Dn k η) p) ∧
    (∀ γ : S.I.G.Γ, ∀ᵐ p ∂(S.I.G.lift η), ∃ lam : ℝ, lam ≠ 0 ∧
      ShortDirBoxes.FrameDeck (D.Dn k η) p γ lam) ∧
    ∀ᵐ p ∂(S.I.G.lift η), (D.Dn k η).Good η p := by
  have := H.prob
  have := S.isProb
  have hDs := S.I.Dneg_spec S.FI Kc (Γm S.I) (Γp S.I) (H.negData hk1 hk)
  refine ⟨fun q => ?_, Top34.ae_frameFacts_neg S.FI D.Fl Kc (Γm S.I) (Γp S.I) hk1 hk hDs H.base,
    fun γ => Top34.ae_frameDeck_neg S.FI D.Fl Kc (Γm S.I) (Γp S.I) hk1 hk hDs H.base γ,
    S.I.ae_good_neg S.i7 S.FI D.Fl Kc (Γm S.I) (Γp S.I) D.hR57 (gap_Γ S.I) η H.rd H.compl hk1 hk
      hDs hsec⟩
  rw [Subsingleton.elim q 0, Matrix.mulVec_zero]
  exact S.I.G.V.K.zero_mem

/-- **the multiplier along a line of the larger cosets vanishes** at a good label -/
theorem ΛQ_zero {dw dq dq' : ℕ} {Dl : S.I.CoordData dw dq} (D' : CDQ.CoordDataQ Dl dq')
    (hf : (∀ q, Dl.ιQ *ᵥ q ∈ S.I.G.V.K) ∧
      (∀ᵐ p ∂(S.I.G.lift η), Top34.FrameFacts Dl p) ∧
      (∀ γ : S.I.G.Γ, ∀ᵐ p ∂(S.I.G.lift η), ∃ lam : ℝ, lam ≠ 0 ∧
        ShortDirBoxes.FrameDeck Dl p γ lam) ∧ ∀ᵐ p ∂(S.I.G.lift η), Dl.Good η p)
    (hline : S.I.CaseAt (Sat9Leaves.LineAt D' η) η) :
    S.I.CaseAt (fun p => BoxQ.ΛQ D' η p = 0) η := by
  have := H.prob
  obtain ⟨φ, hφ, ht⟩ := H.tight
  exact ae_ΛQ_eq_zero S.i7 S.gd S.deckPerm D' η hline hf.1 hf.2.1 hf.2.2.1 H.compl φ hφ ht H.yperp
    H.good hf.2.2.2

/-- **Lemma 7.16 at a good label** for coordinate data in one of the three cases -/
theorem genuine {dw dq : ℕ} {Dl : S.I.CoordData dw dq}
    (hf : (∀ q, Dl.ιQ *ᵥ q ∈ S.I.G.V.K) ∧
      (∀ᵐ p ∂(S.I.G.lift η), Top34.FrameFacts Dl p) ∧
      (∀ γ : S.I.G.Γ, ∀ᵐ p ∂(S.I.G.lift η), ∃ lam : ℝ, lam ≠ 0 ∧
        ShortDirBoxes.FrameDeck Dl p γ lam) ∧ ∀ᵐ p ∂(S.I.G.lift η), Dl.Good η p)
    (hcase : S.I.CaseAt (S.I.DiscC (Dl.zetaU η)) η ∨ S.I.CaseAt (S.I.ScalC (Dl.zetaU η)) η ∨
      S.I.CaseAt (S.I.MixC (Dl.zetaU η)) η) :
    S.I.CaseAt (fun p => ∀ v ∈ lineal (LabelMeas.rayStab _ (Dl.zetaU η p)),
      (Dl.zetaU η p).map (· + v) = Dl.zetaU η p) η := by
  have := H.prob
  rcases hcase with h | h | h
  · unfold StratumInputs.CaseAt at h ⊢
    filter_upwards [h] with p hp hc v hv
    rw [show lineal (LabelMeas.rayStab _ (Dl.zetaU η p)) = ⊥ from hp hc,
      Submodule.mem_bot] at hv
    simp only [hv, add_zero, Measure.map_id']
  · exact genuine_of_lineAt (zeroLine Dl) η h hf.2.2.2 (H.ΛQ_zero (zeroLine Dl) hf h)
  · have hl := Sat10Mix.lineAt_lineJ (constP Dl) S.i7 S.gd (fun _ => 0) η h
    exact genuine_of_lineAt _ η hl hf.2.2.2 (H.ΛQ_zero _ hf hl)

/-- the scalar line advances the stage (Lemmas 7.14 and 7.16), positive stages -/
theorem step_pos {ℓ : ℕ} (hℓ : ℓ < D.n) (hsec : D.SecPos ℓ η) (hsc : D.ScalarPos ℓ η) :
    D.SecPos (ℓ + 1) η := by
  have := H.prob
  have hf := H.facts_pos hℓ hsec
  have hΛ := H.ΛQ_zero (zeroLine (D.Dp ℓ η)) hf hsc
  simp only [ΛQ_zeroLine] at hΛ
  have hco := Top34.cosetData_of_Λc (D.Dp ℓ η) S.i7 η _
    (S.I.linkE_Dpos_of_case D.Fl _ ℓ η H.good H.compl hsc) hf.2.2.2 hΛ
    (S.I.ae_lift_of_ae η H.compl)
  exact S.I.hstep_label S.i7 η _ _ _ (fun b => (S.I.gStage_spec S.FI D.Fl _).2.1 ℓ η b) _
    (LabelMeas.measurable_rayStab_translations ((D.Dp ℓ η).measurable_zetaU η)
      ((D.Dp ℓ η).isFiniteMeasureOnCompacts_zetaU η)).2.2.1 hco hsec hsc

/-- the scalar line advances the stage (Lemmas 7.14 and 7.16), negative stages -/
theorem step_neg {k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ D.n) (hsec : D.SecNeg k η)
    (hsc : D.ScalarNeg k η) : D.SecNeg (k - 1) η := by
  have := H.prob
  have hf := H.facts_neg hk1 hk hsec
  have hΛ := H.ΛQ_zero (zeroLine (D.Dn k η)) hf hsc
  simp only [ΛQ_zeroLine] at hΛ
  have hco := Top34.cosetData_of_Λc (D.Dn k η) S.i7 η _
    (S.I.linkE_Dneg_of_case D.Fl k η H.good H.compl hsc) hf.2.2.2 hΛ
    (S.I.ae_lift_of_ae η H.compl)
  exact S.I.hstep_label S.i7 η _ _ _ (fun b => (S.I.gStage_spec S.FI D.Fl _).2.2.2 k hk1 η b) _
    (LabelMeas.measurable_rayStab_translations ((D.Dn k η).measurable_zetaU η)
      ((D.Dn k η).isFiniteMeasureOnCompacts_zetaU η)).2.2.1 hco hsec hsc

/-- flat volume along `span(y, S)` (Lemma 7.8): the section hypothesis at the stage `ℓ = 0` -/
theorem sec_zero : D.SecPos 0 η := by
  have := H.prob
  have := H.erg
  intro β κ' hβ hdis
  filter_upwards [S.I.ae_flatAlong_W0 S.i7 η (StratumInputs.map_uSL_of_ergodic η) hdis]
    with b hb hbc
  rw [(S.I.gStage_spec S.FI D.Fl _).1]
  exact (hb hbc).2

/-- the passage to the negative stages when `S = K` -/
theorem sec_neg_of_pos (hK : S.I.relStab η = S.I.G.V.K) (hsec : D.SecPos D.n η) :
    D.SecNeg D.n η := by
  have := H.prob
  have := H.erg
  exact S.I.secAt_neg_of_pos_gen S.i7 S.FI D.Fl _ (fun x hx => hx.1) η
    (StratumInputs.map_uSL_of_ergodic η) hK H.rd hsec

end GoodLabel

end StageData

variable {D}

/-- **Lemma 7.8 at the stages** (tex 2424–2445): for almost every label `η` there is flat volume
along `span(y, S(η))`, the section hypothesis of the first stage `ℓ = 0`. -/
theorem lemma_7_8 (h : S.Initial ν) (D : S.StageData ν) : ∀ᵐ z ∂ν, D.SecPos 0 (D.lab z) :=
  (StageData.ae_goodLabel h D).mono fun _ H => H.sec_zero

/-- **Lemma 7.13** (tex 2572–2583): "The intersection `J_x ∩ Q` is discrete."

For almost every label `η`, every `ℓ` and almost every centre `x` of `η`: the translations of `Q` in
`J_x` (Definition 7.12, `rayStab`) that are small vanish.  The positive stages of the paper are
those with `ℓ < n`; the statement is made for every `ℓ`, where for `ℓ ≥ n` the coordinates `Dp ℓ η`
are not those of a stage.  At the negative stages `Q = 0`. -/
theorem lemma_7_13 (h : S.Initial ν) (D : S.StageData ν) :
    ∀ᵐ z ∂ν, ∀ ℓ, ∀ᵐ p ∂(S.I.G.lift (D.lab z)), S.I.G.comp p ∈ S.I.G.completeC →
      ∃ ε : ℝ, 0 < ε ∧ ∀ q : Fin (S.I.G.V.r - D.dimStab (D.lab z)) → ℝ,
        ((0 : ℝ), q) ∈ LabelMeas.rayStab _ ((D.Dp ℓ (D.lab z)).zetaU (D.lab z) p) →
          ‖q‖ < ε → q = 0 :=
  (StageData.ae_goodLabel h D).mono fun _ H ℓ => H.discrete_Q ℓ

/-- **Corollary 7.15 (Trichotomy)** (tex 2614–2626): "The identity component of `J_x` is zero, the
scalar line, or a line with both projections in (7.3) nonzero.  These alternatives are invariant
under horocycles, hence can be treated on whole sets of ergodic labels."

For almost every label `η`: at every positive stage `0 ≤ ℓ < n`, one of the three alternatives holds
at almost every centre of `η`; at every negative stage `1 ≤ k ≤ n`, where `Q = 0`, one of the first
two.  The label need not be exceptional, and section volume is not used. -/
theorem corollary_7_15 (h : S.Initial ν) (D : S.StageData ν) :
    ∀ᵐ z ∂ν, (∀ ℓ < D.n,
        D.DiscretePos ℓ (D.lab z) ∨ D.ScalarPos ℓ (D.lab z) ∨ D.MixedPos ℓ (D.lab z)) ∧
      ∀ k, 1 ≤ k → k ≤ D.n → D.DiscreteNeg k (D.lab z) ∨ D.ScalarNeg k (D.lab z) :=
  (StageData.ae_goodLabel h D).mono fun _ H =>
    ⟨fun _ hℓ => H.trichotomy hℓ, fun _ hk1 hk => H.dichotomy hk1 hk⟩

/-- **Lemma 7.16 (A translation line carries length)** (tex 2629–2657): "If the identity component
of `J_x` is a line, then the centered measure is genuinely invariant under this line, whether or not
the line has a relative component."

For almost every label `η` and every stage at which `η` has section volume (the standing hypothesis
of a stage, tex 2457–2499): at almost every centre `p` of `η` the centered measure `θ_p` is equal to
its translate by every vector `v` of the identity component `lineal J_p` of `J_p`. -/
theorem lemma_7_16 (h : S.Initial ν) (D : S.StageData ν) :
    ∀ᵐ z ∂ν, (∀ ℓ < D.n, D.SecPos ℓ (D.lab z) →
        S.I.CaseAt (fun p => ∀ v ∈ lineal (LabelMeas.rayStab _
          ((D.Dp ℓ (D.lab z)).zetaU (D.lab z) p)),
          ((D.Dp ℓ (D.lab z)).zetaU (D.lab z) p).map (· + v) =
            (D.Dp ℓ (D.lab z)).zetaU (D.lab z) p) (D.lab z)) ∧
      ∀ k, 1 ≤ k → k ≤ D.n → D.SecNeg k (D.lab z) →
        S.I.CaseAt (fun p => ∀ v ∈ lineal (LabelMeas.rayStab _
          ((D.Dn k (D.lab z)).zetaU (D.lab z) p)),
          ((D.Dn k (D.lab z)).zetaU (D.lab z) p).map (· + v) =
            (D.Dn k (D.lab z)).zetaU (D.lab z) p) (D.lab z) :=
  (StageData.ae_goodLabel h D).mono fun _ H =>
    ⟨fun _ hℓ hsec => H.genuine (H.facts_pos hℓ hsec) (H.trichotomy hℓ),
      fun _ hk1 hk hsec => H.genuine (H.facts_neg hk1 hk hsec)
        ((H.dichotomy hk1 hk).elim Or.inl fun h => Or.inr (Or.inl h))⟩

/-- **Lemma 7.14 at the stages** (tex 2585–2612, 2659–2660): "By Lemmas 7.16 and 7.14, a pure scalar
line advances the induction immediately."  For almost every label, in the scalar case the section
volume passes from the positive stage `ℓ` to `ℓ + 1` and from the negative stage `k` to `k - 1`. -/
theorem lemma_7_14 (h : S.Initial ν) (D : S.StageData ν) :
    ∀ᵐ z ∂ν, (∀ ℓ < D.n, D.SecPos ℓ (D.lab z) → D.ScalarPos ℓ (D.lab z) →
        D.SecPos (ℓ + 1) (D.lab z)) ∧
      ∀ k, 1 ≤ k → k ≤ D.n → D.SecNeg k (D.lab z) → D.ScalarNeg k (D.lab z) →
        D.SecNeg (k - 1) (D.lab z) :=
  (StageData.ae_goodLabel h D).mono fun _ H =>
    ⟨fun _ hℓ h1 h2 => H.step_pos hℓ h1 h2, fun _ hk1 hk h1 h2 => H.step_neg hk1 hk h1 h2⟩

/-- **Section 10.1 (The plane supplied by the translation group)** (tex 4111–4125): "By Lemma 7.16
there is genuine volume along the mixed line. … By Lemma 7.14 there is section volume in `D̃` at
fixed `y` and fixed enlarged coset."

For almost every label `η` and every positive stage `ℓ` with section volume in the mixed case: there
is a measurable function `l` of the larger coset with values in `Q` (`D'.lq`) such that the identity
component of `J_x` is the line `ℝ(1, l)` at almost every centre, and `η` has section volume along
the planes enlarged by the direction `v̂ + z₀` of this line (`Wsup`, `emixOf`). -/
theorem section_10_1 (h : S.Initial ν) (D : S.StageData ν) :
    ∀ᵐ z ∂ν, ∀ ℓ < D.n, D.SecPos ℓ (D.lab z) → D.MixedPos ℓ (D.lab z) →
      ∃ (d' : ℕ) (D' : CDQ.CoordDataQ (D.Dp ℓ (D.lab z)) d'),
        S.I.CaseAt (Sat9Leaves.LineAt D' (D.lab z)) (D.lab z) ∧
        CosetSec.SecAtQ (D.Dp ℓ (D.lab z)) (CosetSec.Wsup (S.I.gWpos S.FI D.Fl
          (S.I.Gd57 S.FI Kc (Γm S.I) (Γp S.I) D.Fl) ℓ (D.lab z)) (MixedCoset.emixOf D'))
          (D.lab z) := by
  filter_upwards [StageData.ae_goodLabel h D] with z H ℓ hℓ hsec hmix
  have := H.prob
  have := S.isProb
  have hl := Sat10Mix.lineAt_lineJ (constP (D.Dp ℓ (D.lab z))) S.i7 S.gd (fun _ => 0) _ hmix
  obtain ⟨hK, hF, hfd, hgood⟩ := H.facts_pos hℓ hsec
  obtain ⟨φ, hφ, ht⟩ := H.tight
  refine ⟨_, _, hl, Sat10Mix.secAtQ_of_lineAt S.i7 S.gd S.deckPerm _ _ _ hl hK hF hfd ?_ H.compl
    φ hφ ht H.yperp H.good hgood hsec⟩
  exact Sat9Leaves.ae_inWp_posQ S.i7 S.FI D.Fl Kc (Γm S.I) (Γp S.I) D.hR57 (gap_Γ S.I) _ H.rd rfl hℓ
    (CaseQFree.posDataQ_of_posData S.FI D.Fl Kc (Γm S.I) (Γp S.I) rfl
      (S.I.Dpos_spec S.FI Kc (Γm S.I) (Γp S.I) (H.posData hℓ)))

/-- **Section 12.1 (The induction)** (tex 4963–4983): for almost every exceptional label `η`, there
is section volume at every positive stage `0 ≤ ℓ ≤ n`; `S(η) = K`; there is section volume at every
negative stage `n ≥ k ≥ 0`; and "the conditional measure at fixed `y` is flat volume on
`{Ω(x, y) = 1}`" (`LeafSectionConclusion`).  The steps are Lemma 7.8, Corollary 7.15, Propositions
9.8, 10.3, 11.1 and Lemmas 7.14, 7.16. -/
theorem section_12_1 (h : S.Initial ν) (D : (S.atLaw ν).StageData ν) :
    ∀ᵐ z ∂ν, D.Exc (D.lab z) → (∀ ℓ ≤ D.n, D.SecPos ℓ (D.lab z)) ∧
      (S.atLaw ν).I.relStab (D.lab z) = (S.atLaw ν).I.G.V.K ∧
      (∀ k ≤ D.n, D.SecNeg k (D.lab z)) ∧
      SectionToBox.LeafSectionConclusion (S.atLaw ν).I.G.toSectionData (D.lab z) := by
  obtain ⟨hd, hdn⟩ := S.prop_9_8 h D
  have hd' := ae_all_iff.2 fun ℓ => ae_all_iff.2 fun hℓ : ℓ < D.n => hd ℓ hℓ
  have hm' := ae_all_iff.2 fun ℓ => ae_all_iff.2 fun hℓ : ℓ < D.n => S.prop_10_3 h D ℓ hℓ
  have hdn' := ae_all_iff.2 fun k => ae_all_iff.2 fun h1 : 1 ≤ k => ae_all_iff.2 fun hk : k ≤ D.n =>
    hdn k h1 hk
  filter_upwards [StageData.ae_goodLabel h.atLaw D, hd', hm', hdn', S.prop_11_1 h D]
    with z H h1 h2 h3 h4 hex
  have hpos : ∀ ℓ ≤ D.n, D.SecPos ℓ (D.lab z) := by
    intro ℓ
    induction ℓ with
    | zero => exact fun _ => H.sec_zero
    | succ ℓ ih =>
      intro hℓ
      have hs := ih (Nat.le_of_succ_le hℓ)
      rcases H.trichotomy hℓ with h | h | h
      · exact absurd h (h1 ℓ hℓ hex hs)
      · exact H.step_pos hℓ hs h
      · exact absurd h (h2 ℓ hℓ hex hs)
  have hK := h4 hex (hpos _ le_rfl)
  have hneg : ∀ i ≤ D.n, D.SecNeg (D.n - i) (D.lab z) := by
    intro i
    induction i with
    | zero => exact fun _ => H.sec_neg_of_pos hK (hpos _ le_rfl)
    | succ i ih =>
      intro hi
      have hs := ih (Nat.le_of_succ_le hi)
      have hk1 : 1 ≤ D.n - i := by omega
      have hk : D.n - i ≤ D.n := Nat.sub_le _ _
      rcases H.dichotomy hk1 hk with h | h
      · exact absurd h (h3 _ hk1 hk hex hK hs)
      · exact H.step_neg hk1 hk hs h
  have hneg' : ∀ k ≤ D.n, D.SecNeg k (D.lab z) := fun k hk => by
    have := hneg (D.n - k) (Nat.sub_le _ _)
    rwa [Nat.sub_sub_self hk] at this
  have := H.prob
  refine ⟨hpos, hK, hneg', (S.atLaw ν).I.leafSectionConclusion_of_secAt_top (S.atLaw ν).i7 _
    H.compl ?_⟩
  have h0 := hneg' 0 (Nat.zero_le _)
  have e : (S.atLaw ν).I.gWneg (S.atLaw ν).FI D.Fl ((S.atLaw ν).I.Gd57 (S.atLaw ν).FI Kc
      (Γm (S.atLaw ν).I) (Γp (S.atLaw ν).I) D.Fl) 0 (D.lab z) = fun _ => ⊤ :=
    funext fun b => ((S.atLaw ν).I.gStage_spec (S.atLaw ν).FI D.Fl _).2.2.1 (D.lab z) b
  unfold StageData.SecNeg at h0
  rwa [e] at h0

end Setting

end Sat21
end RationalBilliards
