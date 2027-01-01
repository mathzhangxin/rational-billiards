/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Statements.Sec07_Lemmas78_713_714_716
import RationalBilliards.Sec12_Closing.StageStatements

/-!
# Section 7.6: the enlarged conditional measure (7.7), (7.8) and Lemma 7.17

For every orbit closure of every stratum (`Setting`), every measure `ν` with the hypotheses of
Theorem 1.10 (`Setting.Initial`) and every choice of the data of the stages (`Setting.StageData`),
with no further premise: `Setting.lemma_7_17` (tex 2662–2831), at every stage and for almost every
exceptional label in the discrete case,

* (7.7): the conditional measure on the coset enlarged by the diagonal time is `du dΘ(h, t, z)` in
  the coordinates `a_h H_{tv + z + Mu} Z_0` centered at almost every point;
* (7.8): the coordinates centered at two points of one enlarged coset differ by an element of `𝒢`
  and an affine change of `u`;
* Lemma 7.17: every element of `𝒢` near the identity that preserves the ray of `Θ` fixes the origin.

The hypotheses speak of exceptional labels; by Theorem 1.10 there are none, and the paper argues by
contradiction, so the lemma concerns no label in the end.

No `sorry`, no axiom of its own.
-/

open MeasureTheory Filter Topology Set Matrix
open scoped ENNReal NNReal MatrixGroups BoundedContinuousFunction

namespace RationalBilliards
namespace Sat21

open Dynamics Moduli Sat19 Sec13 Thm18 Thm18.Cover Thm18.Cover.FlatBundle Top10

section Stage

open Thm18.StratumInputs Meas77 StageForecastV3 Thm18.CanonData Thm18.GeomCoords Thm18.Stage717
  Thm18.Sat6L717 Sat13Disc StratumDisc2 SheetInputs

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ} [hS : IsAbelianStratum g κ A]
  {𝔐 : SurfaceModel g κ A} {μ : Measure (unitAreaLocus A)} {I : StratumInputs 𝔐 μ} {dw dq : ℕ}

/-- (D) **the conclusions of Section 7.6 at a centre `p`** of the label `η`, for coordinate data
`Dl` (the frames of (7.3)), a labelling `lab` and the projections `Pf` that normalize the coset:
`lcOf I (qcP Pf) η` are the conditional measures of the counting lift of `η` on the cosets enlarged
by the diagonal time, `PsiCL Dl lab p` the coordinates `((h, t, z), u)` centered at `p`, and
`Θ_p = theta77 φ …` the measure extracted by a bump function in `u`. -/
structure Enlarged (Dl : Measure (unitAreaLocus A) → I.CoordData dw dq)
    (lab : unitAreaLocus A → Measure (unitAreaLocus A))
    (Pf : I.G.Mt → Matrix (Fin I.G.V.dV) (Fin I.G.V.dV) ℝ) (η : Measure (unitAreaLocus A))
    (p : I.G.Mt) : Prop where
  /-- (7.7); the constant is neither `0` nor `∞` -/
  formula_7_7 : ∃ c : ℝ≥0∞, c ≠ 0 ∧ c ≠ ∞ ∧ lcOf I (qcP Pf) η (qcP Pf p) =
    c • ((theta77 (GeomCoords.bump (dw + 1)) (PsiCL Dl lab p) (lcOf I (qcP Pf) η (qcP Pf p))).prod
      (volume : Measure (Fin (dw + 1) → ℝ))).map (PsiCL Dl lab p)
  /-- (7.8) -/
  formula_7_8 : ∀ᵐ p' ∂(lcOf I (qcP Pf) η (qcP Pf p)),
    Ray717E.Recentered (PsiCL Dl lab p) (PsiCL Dl lab p')
  /-- Lemma 7.17 -/
  localSym : LocSym (theta77 (GeomCoords.bump (dw + 1)) (PsiCL Dl lab p)
    (lcOf I (qcP Pf) η (qcP Pf p)))

/-- Section 7.6 for a set of labels with section volume in the discrete case, from the coordinate
facts of the stage (`RayFacts`) -/
theorem enlarged_of_rayFacts [IsProbabilityMeasure μ] (I7 : Sec7Inputs I.G) (GD : GeomData I)
    (FI : FlatInputs I.G) (hdeck : I.G.DeckPermutesComponents)
    (hR : ∀ z ∈ I.G.V.K, Nonempty (I.G.RelTransDomain z))
    (hμ : IsAffineInvariantMeasure (abelianPeriodDim g m) A μ)
    (herg : ErgodicSMul SL(2, ℝ) (unitAreaLocus A) μ) (hcf : GeomIn717.CocycleFloor I.G)
    (hLL : LeafLebesgue I) {ν : Measure (unitAreaLocus A)} [IsProbabilityMeasure ν]
    (hνM : ν (μ.support)ᶜ = 0)
    (hνC : ∀ᵐ x ∂ν, ∀ q : I.G.Mt, I.G.pr q = x → I.G.comp q ∈ I.G.completeC)
    {lab : unitAreaLocus A → Measure (unitAreaLocus A)} (hL : LabelData ν lab)
    {S : Set (Measure (unitAreaLocus A))}
    {Pf : I.G.Mt → Matrix (Fin I.G.V.dV) (Fin I.G.V.dV) ℝ} {hPm : Measurable Pf}
    {Dl : Measure (unitAreaLocus A) → I.CoordData dw dq}
    (RF : RayFacts I7 GD ν lab S Dl Pf hPm)
    (hlf : ∀ᵐ z ∂ν, lab z ∈ S → StageRelV7.RelLabelFacts I (lab z))
    (hgen : ∀ᵐ z ∂ν, ∀ f : unitAreaLocus A →ᵇ ℝ, Tendsto (fun T : ℝ =>
      (∫ t in (0 : ℝ)..T, ∫ x, f (SL2.aSL (-t) • x) ∂(lab z)) / T) atTop (𝓝 (∫ x, f x ∂μ)))
    (h73 : ∀ᵐ z ∂ν, lab z ∈ S → ∀ s : ℝ, s ≠ 0 → ∀ w ∈ I.G.V.K, ∀ R : I.G.RelTransDomain w,
      (lab z).map (fun x => SL2.aSL s • R.map x) ≠ lab z)
    {κr : ℝ} (hκ : 0 < κr) (hY : ∀ᵐ z ∂ν, YperpUnif I (lab z) κr)
    (hdisc : ∀ᵐ z ∂ν, lab z ∈ S → I.CaseAt (I.DiscC ((Dl (lab z)).zetaU (lab z))) (lab z)) :
    ∀ᵐ z ∂ν, lab z ∈ S → ∀ᵐ p ∂(I.G.lift (lab z)), Enlarged Dl lab Pf (lab z) p := by
  have : LocallyCompactSpace I.G.Mt := I.G.locallyCompactSpace_Mt
  have : PolishSpace I.G.Mt := Labels.polishSpace_of_locallyCompact _
  have := measurableEq_idx GD
  have hfin : ∀ᵐ z ∂ν, lab z ∈ S → IsFiniteMeasure (lab z) := hlf.mono fun z h hz => by
    have := (h hz).1
    infer_instance
  have hc : ∀ᵐ z ∂ν, lab z ∈ S → ∀ᵐ q ∂(I.G.lift (lab z)), I.G.comp q ∈ I.G.completeC := by
    filter_upwards [ae_ae_of_bind ν lab hL.meas hL.bind hνC] with z h _
    exact I.ae_lift_of_ae (lab z) h
  have C := Top38.coord77_toPsiCL RF.C77L
  have h77 := C.h77S I7 (measurable_qcP hPm) hfin RF.hWc hc
  have hsl : ∀ᵐ z ∂ν, lab z ∈ S → I.SliceLink (Dl (lab z)) (lab z) (qcP Pf)
      (lcOf I (qcP Pf) (lab z)) (GeomCoords.bump (dw + 1)) (PsiCL Dl lab) := by
    filter_upwards [RF.hslSL, RF.C77L.hΨe, RF.C77L.h77S I7 (measurable_qcP hPm) hfin RF.hWc hc]
      with z h1 h2 h3 hz
    exact Top38.sliceLink_PsiCL Dl lab (Dl (lab z)) (lab z) (qcP Pf) (lcOf I (qcP Pf) (lab z))
      (GeomCoords.bump (dw + 1)) RF.C77L.hφ RF.C77L.hφ1 (h2 hz) (h3 hz) (h1 hz)
  have hin := in717_of_stageIn3 FI.proper hL hνM hνC RF.in717S3 C I7 GD hdeck hPm RF.hPc hcf hfin
    RF.hWc hc (hlf.mono fun z h hz => (h hz).1) (hlf.mono fun z h hz => (h hz).2.1)
    (hlf.mono fun z h hz => (h hz).2.2.1) (hgen.mono fun z h _ => h) hR h73
    (hkerS_of_disc I7 GD hPm hfin h77 hsl hc hdisc) hκ hY herg hLL
  have h717 := h717S_of_in717F hR hdeck hμ herg (measurable_qcP hPm)
    (Top37.measurable_PsiCL GD Dl lab) C I7 hfin RF.hWc hc hlf hgen hin
  filter_upwards [hfin, h77, hsl, hc, h717, hdisc, hin, C.hΨc] with z h1 h2 h3 h4 h5 h6 h7 h8 hz
  have := h1 hz
  have := I7.standardBorel
  obtain ⟨D7⟩ := h7 hz
  obtain ⟨β, hdis⟩ := I.lcOf_spec (I.exists_fiberDis I7 (lab z) (measurable_qcP hPm))
  have hne := Thm18.CaseMeas.ae_leaf_ne_zero hdis
  have h77f := Thm18.Sheets717Scalar.h77fin_lcOf I7 (measurable_qcP hPm) (h8 hz) (h2 hz)
  filter_upwards [ae_locSym_lcOf (Dl (lab z)) (lab z) I7 (measurable_qcP hPm) _ _
    (Top37.measurable_PsiCL GD Dl lab) (h2 hz) (h3 hz) (h4 hz) (h5 hz) (h6 hz), h77f, D7.hrec, hne]
    with p a1 ⟨c, hc, a2⟩ a3 a4
  refine ⟨⟨c, ?_, hc, a2⟩, a3, a1⟩
  rintro rfl
  rw [zero_smul] at a2
  exact a4 a2

end Stage

namespace Setting

variable {g m : ℕ} {κ : Fin m → ℕ} {S : Setting g κ} {ν : Measure (unitAreaLocus S.P.A)}
  (D : S.StageData ν)

namespace StageData

/-- (D) the coordinate data (7.3) of the positive stage `ℓ` for the labels with `dim S(η) = s`,
measurable in the label (they satisfy the same conditions as `Dp`) -/
noncomputable abbrev DpC [IsFiniteMeasure ν] (ℓ s : ℕ) : Measure (unitAreaLocus S.P.A) →
    S.I.CoordData (s + ℓ) (S.I.G.V.r - s) :=
  (Sat13Disc.DlPos S.i7 S.gd S.FI D.Fl D.flag.1.1 ν D.lab s ℓ).D

/-- (D) the same at the negative stage `k` -/
noncomputable abbrev DnC (k : ℕ) : Measure (unitAreaLocus S.P.A) →
    S.I.CoordData (S.I.dwn k) 0 :=
  (Sat13Disc.DlNeg S.i7 S.gd S.FI D.Fl D.flag.1.1 k).D

end StageData

/-- a property of a null measurable set of labels follows from the property for its measurable
subsets -/
private lemma ae_label_of_subset {T : Set (Measure (unitAreaLocus S.P.A))}
    {lab : unitAreaLocus S.P.A → Measure (unitAreaLocus S.P.A)} (hlab : Measurable lab)
    (hT : NullMeasurableSet T (ν.map lab)) {Q : unitAreaLocus S.P.A → Prop}
    (h : ∀ T' ⊆ T, MeasurableSet T' → ∀ᵐ z ∂ν, lab z ∈ T' → Q z) :
    ∀ᵐ z ∂ν, lab z ∈ T → Q z := by
  obtain ⟨T', hsub, hm, hae⟩ := hT.exists_measurable_subset_ae_eq
  filter_upwards [h T' hsub hm, ae_of_ae_map hlab.aemeasurable (eventuallyEqSet_iff.1 hae)]
    with z h1 h2 h3
  exact h1 (h2.2 h3)

private lemma nm_and_of_imp {α : Type*} [MeasurableSpace α] {m : Measure α} {P Q : α → Prop}
    (hP : NullMeasurableSet {x | P x} m) (hPQ : NullMeasurableSet {x | P x → Q x} m) :
    NullMeasurableSet {x | P x ∧ Q x} m := by
  convert hP.inter hPQ using 1
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_inter_iff]
  exact ⟨fun h => ⟨h.1, fun _ => h.2⟩, fun h => ⟨h.1, h.2 h.1⟩⟩

/-- **Section 7.6 and Lemma 7.17 (Local symmetries of the enlarged conditional measure)** (tex
2662–2831): "For almost every center, use its centered ray `Θ` from (7.7).  In the group
`𝒢 = {(h, t, z) ↦ (h + r, a t + b, e^{-r} z + w) : a ≠ 0}`, every element sufficiently close to the
identity that preserves this ray fixes the origin."

For almost every exceptional label `η`, at every stage with section volume where `J_x` is discrete,
and at almost every centre `p` of `η`: formula (7.7) for the conditional measure including diagonal
time, the change of coordinates (7.8), and the statement of the lemma (`Enlarged`).

**Vacuity.**  By Theorem 1.10 (`Setting.theorem_1_10`) `ν = μ`, and almost no label of `ν` is
exceptional (`Setting.Initial.ae_not_exceptional`, `Statements/Sec02_NoExceptionalLabel.lean`): so
in the end the lemma speaks of no label.  This is how the paper argues: the exceptional labels are
studied in order to refute them.  The proof here does not use Theorem 1.10. -/
theorem lemma_7_17 [IsFiniteMeasure ν] (h : S.Initial ν) (D : S.StageData ν) :
    (∀ ℓ < D.n, ∀ᵐ z ∂ν, D.Exc (D.lab z) → D.SecPos ℓ (D.lab z) → D.DiscretePos ℓ (D.lab z) →
      ∀ᵐ p ∂(S.I.G.lift (D.lab z)), Enlarged (D.DpC ℓ (D.dimStab (D.lab z))) D.lab
        (Sat13Disc.PfPos S.i7 S.gd S.FI D.Fl ν ℓ) (D.lab z) p) ∧
    ∀ k, 1 ≤ k → k ≤ D.n → ∀ᵐ z ∂ν, D.Exc (D.lab z) → S.I.relStab (D.lab z) = S.I.G.V.K →
      D.SecNeg k (D.lab z) → D.DiscreteNeg k (D.lab z) →
      ∀ᵐ p ∂(S.I.G.lift (D.lab z)), Enlarged (D.DnC k) D.lab
        (Sat13Disc.PfNeg S.i7 S.gd S.FI D.Fl ν k) (D.lab z) p := by
  have := S.coverFacts
  have := h.prob
  have := S.isProb
  have : LocallyCompactSpace S.I.G.Mt := S.I.G.locallyCompactSpace_Mt
  have : PolishSpace S.I.G.Mt := Labels.polishSpace_of_locallyCompact _
  have := Labels.polishSpace_unitAreaLocus (g := g) (κ := κ) (A := S.P.A)
  have hrow : ∀ q : S.I.G.Mt, S.I.G.harmQ q (S.I.G.dev q).2 ≤ 1 := fun q => (S.T.hRS.harm_y q).le
  have hdec := ErgodicDecompositionP.hasErgodicDecomposition_upperTriangular (A := S.P.A)
    S.hg S.hκ S.P.𝔐
  have hL := labelData_of_isLabelling ν h.uInv D.lab D.isLab
  have hGL := StageData.ae_goodLabel h D
  have hνM : ν (S.μ.support)ᶜ = 0 := by rw [S.hμ.support]; exact h.carried
  have hνC := S.I.ae_complete_of_inputs S.hg S.hκ S.x₀ S.hμ.affine S.hμ.ergodic S.hμ.support hdec
    S.hdich S.huniq (Sat6.hlen S.P.𝔐) S.FI S.osel hrow ν h.uInv h.sys h.height h.ae_good
  have hP : ∀ᵐ z ∂ν, IsProbabilityMeasure (D.lab z) := hGL.mono fun z H => H.prob
  have hfin : ∀ᵐ z ∂ν, IsFiniteMeasure (D.lab z) := hP.mono fun _ _ => inferInstance
  have hone : ∀ᵐ z ∂ν, D.lab z univ ≤ 1 := hP.mono fun _ _ => measure_univ.le
  have hRν := EarlierLaws.ae_rdGood_zero D.flag.2.2
  have hDiag := Sat6.diagCharts S.I S.i7 S.FI S.deckPerm D.Fl Kc (Kc_spec (g := g) (κ := κ)).1
    (Kc_spec (g := g) (κ := κ)).2 (Γm S.I) (Γp S.I)
  have hgl := Top38D.ae_map_goodLabels D.isLab.1 hL.bind hfin (hRν.and hνC)
  have hgen := LabelGenFlags.ae_hgen_of_top17 S.hg S.hκ S.x₀ S.hμ.affine S.hμ.ergodic S.hμ.support
    ν h.carried h.uInv h.height S.hdich S.huniq S.I S.hmb S.FI D.lab D.isLab
  have h73 := S.I.ae_label_h73 S.FI S.hg S.hκ S.x₀ S.hμ.affine S.hμ.ergodic S.hμ.support S.hdich
    S.huniq S.hmb (Sat6.hlen S.P.𝔐) S.osel hrow S.deckPerm ν h.carried h.uInv h.sys h.height D.lab
    D.isLab
  obtain ⟨κr, hκr, hYν⟩ := Sat6L717.ae_yperpRate_of_inputs S.I S.hg S.hκ S.x₀ S.hμ.affine
    S.hμ.ergodic S.hμ.support S.hdich S.huniq (Sat6.hlen S.P.𝔐) S.hmb S.FI S.osel hrow ν h.carried
    h.uInv h.sys h.height
  have hY := Sat6L717.ae_yperpUnif_label D.isLab.1 hL.bind hYν
  have hcf := Sat11Floor.cocycleFloor S.hg S.hκ S.hμ.affine S.hμ.ergodic S.I
  have hLL : Sat6L717.LeafLebesgue S.I :=
    Sat7.leafLebesgue_of_affine S.hμ.affine (Sat8.locPlaque S.T.C.G)
  have hR : ∀ z ∈ S.I.G.V.K, Nonempty (S.I.G.RelTransDomain z) :=
    fun z hz => ⟨(S.T.J S.hg S.hκ S.hμ.affine S.hμ.ergodic).toDomain ⟨z, hz⟩⟩
  refine ⟨fun ℓ hℓ => ?_, fun k hk1 hk => ?_⟩
  · have key : ∀ s : ℕ, ∀ᵐ z ∂ν, D.lab z ∈ {η | (S.I.ExS s η ∧ D.SecPos ℓ η) ∧
        S.I.CaseAt (S.I.DiscC ((S.I.Dpos S.FI Kc (Γm S.I) (Γp S.I) D.Fl s ℓ η).zetaU η)) η} →
        ∀ᵐ p ∂(S.I.G.lift (D.lab z)), Enlarged (D.DpC ℓ s) D.lab
          (Sat13Disc.PfPos S.i7 S.gd S.FI D.Fl ν ℓ) (D.lab z) p := by
      intro s
      refine ae_label_of_subset D.isLab.1 (LabelNullMeasS.nullMeasurableSet_exS_and S.I S.i7
        D.isLab s (nm_and_of_imp (SecCaseMeas.nullMeasurableSet_secAt_gWpos S.I S.FI Kc (Γm S.I)
          (Γp S.I) S.i7 D.Fl D.flag.1.1 D.hR57 (gap_Γ S.I) ν D.lab D.isLab.1 hL.bind hfin hRν hℓ.le)
        (CanonPlanes.hcase_disc_pos_canon S.i7 S.gd S.FI D.Fl D.flag.1.1 Kc (Γm S.I) (Γp S.I) hDiag
          (gap_Γ S.I) D.isLab.1 hL.bind hone hRν hνC hℓ))) fun T' hsub hm => ?_
      obtain ⟨RF⟩ := Sat13Disc.rayFacts_pos S.i7 S.gd S.FI D.Fl D.flag.1.1 Kc (Γm S.I) (Γp S.I)
        hDiag (gap_Γ S.I) hνM hL hP hRν hνC hℓ hm (fun η hη => (hsub hη).1.1.2)
        (fun η hη => (hsub hη).1.2) (Sat14.sheetAtlas S.I S.i7)
      have hDl := Top38D.posStageData_DposC S.i7 _ S.gd S.FI D.Fl D.flag.1.1 Kc (Γm S.I) (Γp S.I)
        hDiag (gap_Γ S.I) D.isLab.1 rfl hP hgl hℓ (s := s)
      have hiff := ae_of_ae_map D.isLab.1.aemeasurable (Top38D.ae_map_caseAt_iff_Dpos S.FI D.Fl Kc
        (Γm S.I) (Γp S.I) S.i7 D.flag.1.1 D.hR57 (gap_Γ S.I) hgl hℓ hDl)
      refine enlarged_of_rayFacts S.i7 S.gd S.FI S.deckPerm hR S.hμ.affine S.hμ.ergodic hcf hLL hνM
        hνC hL RF ?_ hgen ?_ hκr hY ?_
      · filter_upwards [hGL] with z H hz
        exact ⟨H.prob, H.erg, H.good, H.compl, (hsub hz).1.1.1⟩
      · exact h73.mono fun z hz hzT => hz (hsub hzT).1.1.1
      · filter_upwards [hiff] with z hz hzT
        exact (hz (hsub hzT).1.1.2 (hsub hzT).1.2).1.2 (hsub hzT).2
    filter_upwards [ae_all_iff.2 key] with z hz h1 h2 h3
    exact hz _ ⟨⟨⟨h1, rfl⟩, h2⟩, h3⟩
  · have key : ∀ᵐ z ∂ν, D.lab z ∈ {η | ((D.Exc η ∧ D.SecNeg k η) ∧
        Module.finrank ℝ (S.I.relStab η) = S.I.G.V.r) ∧ D.DiscreteNeg k η} →
        ∀ᵐ p ∂(S.I.G.lift (D.lab z)), Enlarged (D.DnC k) D.lab
          (Sat13Disc.PfNeg S.i7 S.gd S.FI D.Fl ν k) (D.lab z) p := by
      refine ae_label_of_subset D.isLab.1 (LabelNullMeasS.nullMeasurableSet_exc_finrank_and S.I S.i7
        D.isLab S.I.G.V.r (nm_and_of_imp (SecCaseMeas.nullMeasurableSet_secAt_gWneg S.I S.FI Kc
          (Γm S.I) (Γp S.I) S.i7 D.Fl D.flag.1.1 D.hR57 (gap_Γ S.I) ν D.lab D.isLab.1 hL.bind hfin
          hRν hk)
        (CanonPlanes.hcase_neg_canon S.i7 S.gd S.FI D.Fl D.flag.1.1 Kc (Γm S.I) (Γp S.I) hDiag
          (gap_Γ S.I) D.isLab.1 hL.bind hone hRν hνC hk1 hk))) fun T' hsub hm => ?_
      obtain ⟨RF⟩ := Sat13Disc.rayFacts_neg S.i7 S.gd S.FI D.Fl D.flag.1.1 Kc (Γm S.I) (Γp S.I)
        hDiag (gap_Γ S.I) hνM hL hP hRν hνC hk1 hk hm (fun η hη => (hsub hη).1.1.2)
        (Sat14.sheetAtlas S.I S.i7)
      have hDl := Top38D.negStageData_DnegC S.i7 S.gd S.FI D.Fl D.flag.1.1 Kc (Γm S.I) (Γp S.I)
        hDiag (gap_Γ S.I) hgl hk1 hk
      have hiff := ae_of_ae_map D.isLab.1.aemeasurable (Top38D.ae_map_caseAt_iff_Dneg S.FI D.Fl Kc
        (Γm S.I) (Γp S.I) S.i7 D.flag.1.1 D.hR57 (gap_Γ S.I) hgl hk1 hk hDl)
      refine enlarged_of_rayFacts S.i7 S.gd S.FI S.deckPerm hR S.hμ.affine S.hμ.ergodic hcf hLL hνM
        hνC hL RF ?_ hgen ?_ hκr hY ?_
      · filter_upwards [hGL] with z H hz
        exact ⟨H.prob, H.erg, H.good, H.compl, (hsub hz).1.1.1⟩
      · exact h73.mono fun z hz hzT => hz (hsub hzT).1.1.1
      · filter_upwards [hiff] with z hz hzT
        exact (hz (hsub hzT).1.1.2).2 (hsub hzT).2
    filter_upwards [key] with z hz h1 h2 h3 h4
    refine hz ⟨⟨⟨h1, h3⟩, ?_⟩, h4⟩
    rw [h2]
    exact S.I.finrank_K

end Setting

end Sat21
end RationalBilliards
