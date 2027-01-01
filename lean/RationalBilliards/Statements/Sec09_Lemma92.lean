/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec09_Counting.IncidenceAtVisit

/-!
# Lemma 9.2 for the points of a stratum

`Setting.lemma_9_2` (tex 3624–3674): the incidence bound conditional on the ergodic label, at every
positive and negative stage, for every orbit closure of every stratum and every measure with the
hypotheses of Theorem 1.10.  No record of a stage, a patch or a skeleton occurs in the statement.

* `Setting.VisitLab`: a labelling that labels all earlier laws; it exists and agrees with the given
  one almost surely (`exists_visitLab`);
* `Setting.retT`: the matrix of the transport from time `-j` to time zero.

No `sorry`, no axiom of its own.
-/

open MeasureTheory Filter Topology Set Matrix
open scoped ENNReal NNReal MatrixGroups

namespace RationalBilliards
namespace Sat21

open Dynamics Moduli Sat19 Sec13 Thm18 Thm18.Cover Thm18.Cover.FlatBundle Top10 Sat22
  Sat10Inc StageCodingV3 StratumCharts

namespace Setting

variable {g m : ℕ} {κ : Fin m → ℕ} {S : Setting g κ} {ν : Measure (unitAreaLocus S.P.A)}

/-! ### Data of all stages -/

/-- (D) `lab` labels `ν` and all earlier laws `(a_{-j})_* ν` (Definition 2.4), and is the labelling
of `D` almost surely -/
structure VisitLab (D : S.StageData ν)
    (lab : unitAreaLocus S.P.A → Measure (unitAreaLocus S.P.A)) : Prop where
  isLab : IsLabelling ν lab
  earlier : ∀ j : ℕ, IsLabelling (ν.map fun y => SL2.aSL (-(j : ℝ)) • y) lab
  eq : ∀ᵐ z ∂ν, D.lab z = lab z

theorem exists_visitLab (h : S.Initial ν) (D : S.StageData ν) : ∃ lab, VisitLab D lab := by
  have := h.prob
  have : PolishSpace (unitAreaLocus S.P.A) := Labels.polishSpace_unitAreaLocus (g := g) (κ := κ)
  obtain ⟨lab, h1, h2⟩ := MixedLeaf.exists_isLabelling_earlier ν h.uInv
  exact ⟨lab, h1, h2, BoxFlow.ae_eq_of_isLabelling D.isLab h1⟩

theorem Initial.supp0 (h : S.Initial ν) : ν (S.μ.support)ᶜ = 0 := by
  rw [S.hμ.support]; exact h.carried

/-- almost every point lies on complete leaves (Lemma 7.2) -/
theorem Initial.ae_complete (h : S.Initial ν) :
    ∀ᵐ x ∂ν, ∀ q : S.I.G.Mt, S.I.G.pr q = x → S.I.G.comp q ∈ S.I.G.completeC := by
  have := S.coverFacts
  have := h.prob
  exact S.I.ae_complete_of_inputs S.hg S.hκ S.x₀ S.hμ.affine S.hμ.ergodic S.hμ.support
    (ErgodicDecompositionP.hasErgodicDecomposition_upperTriangular (A := S.P.A) S.hg S.hκ S.P.𝔐)
    S.hdich S.huniq (Sat6.hlen S.P.𝔐) S.FI S.osel (fun q => (S.T.hRS.harm_y q).le) ν h.uInv h.sys
    h.height h.ae_good

/-- the return charts of Lemma 5.7 -/
theorem StageData.diag (D : S.StageData ν) :
    FlagFlow.DiagCharts S.I S.FI D.Fl Kc (Γm S.I) (Γp S.I) :=
  Sat6.diagCharts S.I S.i7 S.FI S.deckPerm D.Fl Kc (Kc_spec (g := g) (κ := κ)).1
    (Kc_spec (g := g) (κ := κ)).2 (Γm S.I) (Γp S.I)

theorem secIso (S : Setting g κ) : Sat11Mix.SecIso S.I.G := by
  exact S.T.C₀.G.secι_isometric

theorem iotaBdd (S : Setting g κ) : SecIotaBdd S.I.G := S.T.C₀.G.secIotaBdd

theorem spare (S : Setting g κ) : ∃ b₀ : S.I.G.Cmp, b₀ ∉ S.I.G.completeC :=
  S.T.exists_spare S.hg S.hκ S.hμ.affine S.hμ.ergodic

/-- the rates of Lemma 4.2 for `ν` -/
noncomputable abbrev Initial.rates [S.P.𝔐.CoverFacts] [IsProbabilityMeasure ν]
    (h : S.Initial ν) :=
  rateSetting S.hg S.hκ S.P.𝔐 S.x₀ S.μ S.hμ.affine S.hμ.ergodic S.hμ.support ν h.height S.hdich
    S.huniq S.I S.FI S.osel

/-- the labels of a positive stage are null measurable -/
theorem VisitLab.nm_pos {D : S.StageData ν} {lab} (h : S.Initial ν) (V : VisitLab D lab)
    (s : ℕ) {ℓ : ℕ} (hℓ : ℓ ≤ D.n) :
    NullMeasurableSet {η | Module.finrank ℝ (S.I.relStab η) = s ∧ D.SecPos ℓ η} (ν.map lab) := by
  have := S.isProb
  have := h.prob
  exact (LabelNullMeasS.nullMeasurableSet_finrank_eq_lab S.I S.i7 V.isLab s).inter
    (SecCaseMeas.nullMeasurableSet_secAt_gWpos S.I S.FI Kc (Γm S.I) (Γp S.I) S.i7 D.Fl D.flag.1.1
      D.hR57 (gap_Γ S.I) ν lab V.isLab.1 (labelData_of_isLabelling ν h.uInv lab V.isLab).bind
      (V.isLab.2.mono fun z hz => have := hz.1; inferInstance)
      (EarlierLaws.ae_rdGood_zero D.flag.2.2) hℓ)

/-- the labels of a negative stage are null measurable -/
theorem VisitLab.nm_neg {D : S.StageData ν} {lab} (h : S.Initial ν) (V : VisitLab D lab)
    (s : ℕ) {k : ℕ} (hk : k ≤ D.n) :
    NullMeasurableSet {η | Module.finrank ℝ (S.I.relStab η) = s ∧ D.SecNeg k η} (ν.map lab) := by
  have := S.isProb
  have := h.prob
  exact (LabelNullMeasS.nullMeasurableSet_finrank_eq_lab S.I S.i7 V.isLab s).inter
    (SecCaseMeas.nullMeasurableSet_secAt_gWneg S.I S.FI Kc (Γm S.I) (Γp S.I) S.i7 D.Fl D.flag.1.1
      D.hR57 (gap_Γ S.I) ν lab V.isLab.1 (labelData_of_isLabelling ν h.uInv lab V.isLab).bind
      (V.isLab.2.mono fun z hz => have := hz.1; inferInstance)
      (EarlierLaws.ae_rdGood_zero D.flag.2.2) hk)

/-- (D) **the matrix of the transport from time `-j` to time zero** (Convention 6.1, tex 2187,
3655): `T = A(a_j, a_{-j} Y)` on the row tangent space `V`, read in the marked lifts of
`a_{-j} Y` and `Y`.  These matrices lie in the countable group of the deck matrices. -/
noncomputable def retT (S : Setting g κ) (j : ℕ) (Y : unitAreaLocus S.P.A) :
    Matrix (Fin S.I.G.V.dV) (Fin S.I.G.V.dV) ℝ :=
  flatHom S.I.G (γret S.I.G j Y)⁻¹

/-- (D) the retained set of the visit `j` -/
def Ret (S : Setting g κ) (C C₀ : Set (unitAreaLocus S.P.A)) (Bad : ℕ → Set (unitAreaLocus S.P.A))
    (j : ℕ) : Set (unitAreaLocus S.P.A) :=
  {Y | Y ∈ C₀ ∧ SL2.aSL (-(j : ℝ)) • Y ∈ C ∧ Y ∈ goodAt S.I.G j ∧ Y ∉ Bad j}

/-- finitely many classes of labels are treated together -/
theorem incidence_of_classes (h : S.Initial ν) (D : S.StageData ν) {lab} (V : VisitLab D lab)
    (Sec : Measure (unitAreaLocus S.P.A) → Prop) (Λ' : ℕ → ℝ)
    (hnm : ∀ s, NullMeasurableSet {η | Module.finrank ℝ (S.I.relStab η) = s ∧ Sec η} (ν.map lab))
    (hst : ∀ (s : ℕ) (T : Set (Measure (unitAreaLocus S.P.A))), MeasurableSet T →
      (∀ η ∈ T, Module.finrank ℝ (S.I.relStab η) = s) → (∀ η ∈ T, Sec η) → ν (lab ⁻¹' T) ≠ 0 →
      ∀ δ : ℝ≥0∞, δ ≠ 0 → ∀ C C₀ : Set (unitAreaLocus S.P.A), IsCompact C → IsCompact C₀ →
        C₀ ⊆ S.I.G.good → ∃ Bad : ℕ → Set (unitAreaLocus S.P.A), (∀ j, MeasurableSet (Bad j)) ∧
          (∀ j, ν (Bad j) ≤ δ) ∧ ∃ K : ℝ, 0 ≤ K ∧ ∀ᵐ ζ ∂ν, lab ζ ∈ T → ∀ (j : ℕ) (t : FlatT S.I.G),
            lab ζ (retSet S.I C C₀ Bad j t) ≤ ENNReal.ofReal (K * Real.exp (-(Λ' s * j))))
    {δ : ℝ≥0∞} (hδ : δ ≠ 0) :
    ∃ (Ret : ℕ → Set (unitAreaLocus S.P.A)) (C : ℝ), (∀ j, MeasurableSet (Ret j)) ∧
      (∀ j, ν (Ret j)ᶜ ≤ δ) ∧ ∀ᵐ z ∂ν, Sec (D.lab z) →
        ∀ (j : ℕ) (T : Matrix (Fin S.I.G.V.dV) (Fin S.I.G.V.dV) ℝ),
          D.lab z {Y | Y ∈ Ret j ∧ S.retT j Y = T} ≤
            ENNReal.ofReal (C * Real.exp (-(Λ' (D.dimStab (D.lab z)) * j))) := by
  classical
  have := S.coverFacts
  have := h.prob
  have : PolishSpace (unitAreaLocus S.P.A) := Labels.polishSpace_unitAreaLocus (g := g) (κ := κ)
  have hδ2 : δ / 2 ≠ 0 := (ENNReal.half_pos hδ).ne'
  have hδ4 : δ / 2 / 2 ≠ 0 := (ENNReal.half_pos hδ2).ne'
  set M : ℕ := S.I.G.V.r + 1 with hM
  obtain ⟨δ', hδ', hδM⟩ := ENNReal.exists_pos_mul_lt (a := (M : ℝ≥0∞))
    (ENNReal.natCast_ne_top _) hδ2
  -- the compact sets of the earlier and of the terminal points
  obtain ⟨C, hC, hCl⟩ := exists_compact_ret (lab := lab) (ν := ν) (S := univ)
    (by rw [preimage_univ, measure_univ]; exact one_ne_zero) (S.ht S.loc₀)
    (S.ht_reg S.loc₀).lsc.measurable (fun l hl => ((S.ht_reg S.loc₀).compact_sublevel l hl).1)
    (h.height _ S.loc₀.2) hδ4
  have hCl' : ∀ j : ℕ, ν {ω | SL2.aSL (-(j : ℝ)) • ω ∉ C} ≤ δ / 2 / 2 := fun j => by
    have h1 := hCl j
    rwa [StratumDisc2.stageMeas, preimage_univ, measure_univ, inv_one, one_smul,
      Measure.restrict_univ] at h1
  obtain ⟨C₀, hC₀, hCg, hC₀l⟩ := SheetsScales.exists_compact_good ν h.ae_good hδ4
  -- the classes
  have hsub : ∀ s, ∃ T ⊆ {η | Module.finrank ℝ (S.I.relStab η) = s ∧ Sec η}, MeasurableSet T ∧
      ∀ᵐ z ∂ν, (Module.finrank ℝ (S.I.relStab (lab z)) = s ∧ Sec (lab z)) → lab z ∈ T := by
    intro s
    obtain ⟨T, h1, h2, h3⟩ := (hnm s).exists_measurable_subset_ae_eq
    refine ⟨T, h1, h2, ?_⟩
    filter_upwards [ae_of_ae_map V.isLab.1.aemeasurable (eventuallyEqSet_iff.1 h3)] with z hz hz'
    exact hz.2 hz'
  choose T hT1 hTm hT2 using hsub
  have hall : ∀ s, ∃ Bad : ℕ → Set (unitAreaLocus S.P.A), (∀ j, MeasurableSet (Bad j)) ∧
      (∀ j, ν (Bad j) ≤ δ') ∧ ∃ K : ℝ, 0 ≤ K ∧ ∀ᵐ ζ ∂ν, lab ζ ∈ T s →
        ∀ (j : ℕ) (t : FlatT S.I.G), lab ζ (retSet S.I C C₀ Bad j t) ≤
          ENNReal.ofReal (K * Real.exp (-(Λ' s * j))) := by
    intro s
    by_cases h0 : ν (lab ⁻¹' T s) = 0
    · refine ⟨fun _ => ∅, fun _ => MeasurableSet.empty, fun _ => by simp, 0, le_rfl, ?_⟩
      filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0] with ζ h1 h2
      exact absurd h2 h1
    · exact hst s (T s) (hTm s) (fun η hη => (hT1 s hη).1) (fun η hη => (hT1 s hη).2) h0 δ'
        hδ'.ne' C C₀ hC hC₀ hCg
  choose Bad hBm hBl K hK0 hK using hall
  set B : ℕ → Set (unitAreaLocus S.P.A) := fun j => ⋃ s ∈ Finset.range M, Bad s j with hB
  have hBm' : ∀ j, MeasurableSet (B j) := fun j =>
    Finset.measurableSet_biUnion _ fun s _ => hBm s j
  refine ⟨S.Ret C C₀ B, ∑ s ∈ Finset.range M, K s, fun j => ?_, fun j => ?_, ?_⟩
  · exact hC₀.isClosed.measurableSet.inter ((measurable_aSL j hC.isClosed.measurableSet).inter
      ((measurableSet_goodAt S.I.G j).inter (hBm' j).compl))
  · have hgd : ∀ᵐ Y ∂ν, Y ∈ goodAt S.I.G j := by
      filter_upwards [h.ae_complete, (ae_iff.2 h.supp0 : ∀ᵐ x ∂ν, x ∈ S.μ.support)] with Y h1 h2
      refine ⟨h2, ?_⟩
      have h3 : S.I.G.pr (S.I.G.sec (SL2.aSL (-(j : ℝ)) • Y)) = SL2.aSL (-(j : ℝ)) • Y :=
        S.I.G.pr_sec _ ((S.I.G.smul_mem_support_iff _ _).2 h2)
      have h4 : S.I.G.comp (SL2.aSL (j : ℝ) • S.I.G.sec (SL2.aSL (-(j : ℝ)) • Y)) ∈
          S.I.G.completeC := h1 _ (by
        rw [S.I.G.pr_smul, h3, smul_smul, SL2.aSL_mul]; simp [SL2.aSL_zero])
      have h5 := S.I.G.complete_τa (-(j : ℝ)) _ h4
      rw [← S.I.G.comp_a, smul_smul, SL2.aSL_mul] at h5
      simpa [SL2.aSL_zero] using h5
    calc ν (S.Ret C C₀ B j)ᶜ ≤ ν (C₀ᶜ ∪ {ω | SL2.aSL (-(j : ℝ)) • ω ∉ C} ∪ B j) := by
          refine measure_mono_ae ?_
          filter_upwards [hgd] with Y h1 h2
          by_contra h3
          rw [mem_union, mem_union, not_or, not_or] at h3
          exact h2 ⟨not_not.1 h3.1.1, not_not.1 h3.1.2, h1, h3.2⟩
      _ ≤ δ / 2 / 2 + δ / 2 / 2 + δ / 2 := by
          refine (measure_union_le _ _).trans (add_le_add ((measure_union_le _ _).trans
            (add_le_add hC₀l.le (hCl' j))) ?_)
          refine (measure_biUnion_finset_le _ _).trans ((Finset.sum_le_sum fun s _ =>
            hBl s j).trans ?_)
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_comm]
          exact hδM.le
      _ = δ := by rw [ENNReal.add_halves, ENNReal.add_halves]
  · filter_upwards [V.eq, ae_all_iff.2 hT2, ae_all_iff.2 hK] with z h1 h2 h3 hz j t
    rw [h1] at hz ⊢
    set s := D.dimStab (lab z) with hs
    have hsr : s ≤ S.I.G.V.r := by
      rw [hs, ← S.I.finrank_K]
      exact Submodule.finrank_mono (S.I.relStab_le_K _)
    have hsM : s ∈ Finset.range M := Finset.mem_range.2 (by omega)
    by_cases ht : ∃ Y : unitAreaLocus S.P.A, S.retT j Y = t
    · obtain ⟨Y₀, hY₀⟩ := ht
      refine (measure_mono fun Y hY => ?_).trans ((h3 s (h2 s ⟨rfl, hz⟩) j
        (flatOf S.I.G (γret S.I.G j Y₀)⁻¹)).trans (ENNReal.ofReal_le_ofReal ?_))
      · obtain ⟨⟨a1, a2, a3, a4⟩, a5⟩ := hY
        refine ⟨a1, a2, a3, fun hb => a4 ?_, ?_⟩
        · exact mem_biUnion hsM hb
        · exact Subtype.ext (a5.trans hY₀.symm)
      · refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
        exact Finset.single_le_sum (f := K) (fun s _ => hK0 s) hsM
    · have h4 : {Y | Y ∈ S.Ret C C₀ B j ∧ S.retT j Y = t} = ∅ :=
        eq_empty_iff_forall_notMem.2 fun Y hY => ht ⟨Y, hY.2⟩
      rw [h4, measure_empty]
      exact zero_le

/-- **Lemma 9.2 (Incidence conditional on the ergodic label)** (tex 3624–3674): "At a retained visit
in a prescribed chart pair, the conditional mass of each prescribed matrix from time `-j` to time
zero is `O(exp(-(D_* + Λ - ε) j))` for almost every ergodic label.  The bound holds simultaneously
for all such matrices and integer times."

`ν` satisfies the hypotheses of Theorem 1.10 and `D` is any choice of the data of the stages (they
exist, `exists_stageData`).  `η = D.lab z` is the ergodic label of `z`; the conditional mass is
`η(·)`; the matrix is `S.retT j Y`.  The bound holds at the labels with section volume at the stage:

* positive stages `0 ≤ ℓ ≤ n` (for `ℓ = n` this is the stage of Section 11): `D = span(x, y, Ê_ℓ,
  S(η))`, `D_* = 2 + dim S(η) + ℓ`, `Λ = Λ_ℓ`;
* negative stages `1 ≤ k ≤ n`: `D = π⁻¹F_k^⊥`, `D_* = dim V - k`, `Λ = Λ_k`.

"Retained visit": for every loss `δ > 0` there are sets `Ret j` with `ν(Ret j)ᶜ ≤ δ` **for every
`j`** (compact sets of terminal and earlier points and the growth bounds of Lemma 4.2); the constant
`C` depends on `δ`, `ε` and not on `j`, the matrix or the label.  A smaller retained set has the
same bound.  The labels are not assumed exceptional and no case of Corollary 7.15 is assumed, so
the statement is not vacuous: at the stage `ℓ = 0` almost every label has section volume
(`lemma_7_8`). -/
theorem lemma_9_2 (h : S.Initial ν) (D : S.StageData ν) {ε : ℝ} (hε : 0 < ε) {δ : ℝ≥0∞}
    (hδ : δ ≠ 0) :
    (∀ ℓ ≤ D.n, ∃ (Ret : ℕ → Set (unitAreaLocus S.P.A)) (C : ℝ), (∀ j, MeasurableSet (Ret j)) ∧
      (∀ j, ν (Ret j)ᶜ ≤ δ) ∧ ∀ᵐ z ∂ν, D.SecPos ℓ (D.lab z) →
        ∀ (j : ℕ) (T : Matrix (Fin S.I.G.V.dV) (Fin S.I.G.V.dV) ℝ),
          D.lab z {Y | Y ∈ Ret j ∧ S.retT j Y = T} ≤ ENNReal.ofReal (C * Real.exp
            (-((((2 + D.dimStab (D.lab z) + ℓ : ℕ) : ℝ) + S.Λ ℓ - ε) * j)))) ∧
    ∀ k, 1 ≤ k → k ≤ D.n → ∃ (Ret : ℕ → Set (unitAreaLocus S.P.A)) (C : ℝ),
      (∀ j, MeasurableSet (Ret j)) ∧ (∀ j, ν (Ret j)ᶜ ≤ δ) ∧ ∀ᵐ z ∂ν, D.SecNeg k (D.lab z) →
        ∀ (j : ℕ) (T : Matrix (Fin S.I.G.V.dV) (Fin S.I.G.V.dV) ℝ),
          D.lab z {Y | Y ∈ Ret j ∧ S.retT j Y = T} ≤ ENNReal.ofReal (C * Real.exp
            (-((((S.I.G.V.dV - k : ℕ) : ℝ) + S.Λ k - ε) * j))) := by
  have := S.coverFacts
  have := h.prob
  have := S.isProb
  have : LocallyCompactSpace S.I.G.Mt := S.I.G.locallyCompactSpace_Mt
  have : PolishSpace S.I.G.Mt := Labels.polishSpace_of_locallyCompact _
  obtain ⟨lab, V⟩ := exists_visitLab h D
  obtain ⟨b₀, hb₀⟩ := S.spare
  refine ⟨fun ℓ hℓ => ?_, fun k hk1 hk => ?_⟩
  · refine incidence_of_classes h D V (D.SecPos ℓ)
      (fun s => ((2 + s + ℓ : ℕ) : ℝ) + S.Λ ℓ - ε) (fun s => V.nm_pos h s hℓ) ?_ hδ
    intro s T hTm hTs hTsec h0 δ₁ hδ₁ C C₀ hC hC₀ hCg
    have hp : 1 + s + ℓ ≤ S.I.G.V.dV - 1 := Sat8Rel.stage_dim_le S.I h0 hTs hℓ
    set At := Sat8Rel.stageAtlas S.i7 S.gd S.FI ν s ℓ D.flag.1.1 V.isLab.1 hp b₀ hb₀ 1 one_pos
    have hPl := Sat17Disc.stagePl_pos S.i7 S.gd hp At (fun _ => ⊤) D.flag.1.1 h.uInv V.isLab
      V.earlier h.supp0 h.ae_complete D.diag (gap_Γ S.I) D.flag.2.2 hℓ hTm hTs hTsec
    obtain ⟨Bad, h1, h2, K, h3, h4⟩ := exists_stage_const S.i7 S.gd S.iotaBdd h.rates At
      (fun _ => ⊤) V.isLab.1 hTm hPl.facts (ℓ := ℓ) (fun δ₂ hδ₂ =>
        Sat17Disc.exists_goodBridge_pos_pl S.i7 S.gd S.hg S.hκ S.x₀ S.hμ.affine S.hμ.ergodic
          S.hμ.support h.uInv h.sys h.height S.hdich S.huniq (Sat6.hlen S.P.𝔐) S.osel S.secIso
          V.isLab V.earlier h.supp0 h.ae_complete D.diag (gap_Γ S.I) D.flag hℓ At (fun _ => ⊤) hTm
          hTs hPl h0 hδ₂) hε hδ₁ hC hC₀ hCg
    refine ⟨Bad, h1, h2, K, h3, ?_⟩
    filter_upwards [h4] with ζ h5 h6 j t
    have h7 := h5 h6 j t
    rwa [show 1 + s + ℓ + 1 = 2 + s + ℓ by omega] at h7
  · refine incidence_of_classes h D V (D.SecNeg k)
      (fun _ => ((S.I.G.V.dV - k : ℕ) : ℝ) + S.Λ k - ε) (fun s => V.nm_neg h s hk) ?_ hδ
    intro s T hTm hTs hTsec h0 δ₁ hδ₁ C C₀ hC hC₀ hCg
    have h2N := S.I.two_le_N (S.I.G.sec S.x₀)
    have hdV := S.I.dV_eq
    have hkN : k ≤ (S.I.G.V.N - 2) / 2 := hk
    set p := S.I.G.V.dV - (k + 1) with hp
    set At := Sat17Disc.stageAtlasN S.i7 S.gd S.FI D.Fl ν D.flag.1.1 V.isLab.1 (k := k) (p := p)
      (by omega) b₀ hb₀ 1 one_pos
    have hPl := Sat17Disc.stagePl_neg S.i7 S.gd D.flag.1.1 h.uInv V.earlier D.diag (gap_Γ S.I)
      D.flag.2.2 h.ae_complete hp At (fun _ => ⊤) V.isLab h.supp0 hk hTm hTs hTsec
    obtain ⟨Bad, h1, h2, K, h3, h4⟩ := exists_stage_const S.i7 S.gd S.iotaBdd h.rates At
      (fun _ => ⊤) V.isLab.1 hTm hPl.facts (ℓ := k) (fun δ₂ hδ₂ =>
        Sat17Disc.exists_goodBridge_neg_pl S.i7 S.gd S.hg S.hκ S.x₀ S.hμ.affine S.hμ.ergodic
          S.hμ.support h.uInv h.height S.hdich S.huniq S.osel S.secIso V.isLab V.earlier h.supp0
          h.ae_complete D.diag (gap_Γ S.I) D.flag hk1 hk hp At (fun _ => ⊤) hTm hTs hPl h0 hδ₂)
        hε hδ₁ hC hC₀ hCg
    refine ⟨Bad, h1, h2, K, h3, ?_⟩
    filter_upwards [h4] with ζ h5 h6 j t
    have h7 := h5 h6 j t
    rwa [show p + 1 = S.I.G.V.dV - k by omega] at h7

end Setting

end Sat21
end RationalBilliards
