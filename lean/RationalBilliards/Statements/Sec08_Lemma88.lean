/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec09_Counting.ForecastNegativeStage

/-!
# Lemma 8.8 for the points of a stratum

`Setting.lemma_8_8` (tex 3333–3507): the displacement and row forecasts at every positive and
negative stage at which `J_x` is discrete, for every orbit closure of every stratum and every
measure with the hypotheses of Theorem 1.10.  The assertion is `Setting.ForecastAt`,
`Setting.Forecast`.

No `sorry`, no axiom of its own.
-/

open MeasureTheory Filter Topology Set Matrix ProbabilityTheory
open scoped ENNReal NNReal MatrixGroups

namespace RationalBilliards
namespace Sat21

open Dynamics Moduli Sat19 Sec13 Thm18 Thm18.StratumInputs Thm18.Cover Thm18.Cover.FlatBundle Top10
  Sat22 Sat10Inc StageCodingV3 StratumCharts GeomAtlas StratumDisc2 Sat14Com Sat8Depth
  StageChartsV2 StratumSkel StratumDisc Sat15Com

namespace Setting

variable {g m : ℕ} {κ : Fin m → ℕ} {S : Setting g κ} {ν : Measure (unitAreaLocus S.P.A)}

/-- (D) **the assertion of Lemma 8.8 at all discrete stages** for a set `T` of exceptional labels
with `dim S(η) = s`: `Forecast` at the positive stages `0 ≤ ℓ < n` and at the negative stages
`1 ≤ k ≤ n` (where `S(η) = K`, so `Q = 0`) for which the labels in `T` satisfy the section
hypothesis and `J_x` is discrete.  `At₀` is any plaque atlas over the canonical planes of the stage,
`towardY` rotates its frames so that the first vector is the direction of `y`; `ρ = stageMeas ν lab
T` is `ν` conditioned on the labels in `T`.  The stage `k = 2n` of the paper, at which the row test
is made, is the positive stage `ℓ = 0`; `Sat13Disc.qB d` is the Boolean of `d ≠ 0`, `dim Q = r - s`.
 In the negative part `2 ((N - 2) / 2) + 1 - k + r = dim V - (k + 1)`, `N = dim V_abs`, is the
 dimension of the plaques. -/
def ForecastAt (D : S.StageData ν) (hprob : IsProbabilityMeasure ν)
    (lab : unitAreaLocus S.P.A → Measure (unitAreaLocus S.P.A))
    (T : Set (Measure (unitAreaLocus S.P.A))) (h0 : ν (lab ⁻¹' T) ≠ 0) (s : ℕ) : Prop :=
  have : Fact (ν (lab ⁻¹' T) ≠ 0) := ⟨h0⟩
  (∀ (ℓ : ℕ) (hℓ : ℓ < D.n), (∀ η ∈ T, D.SecPos ℓ η ∧ D.DiscretePos ℓ η) →
    ∀ At₀ : AtlasData S.I.G lab (Sat8Rel.stgPlane S.i7 S.gd S.FI D.Fl ν lab s ℓ) (1 + s + ℓ),
      Forecast D (stageMeas ν lab T) (S.I.rkP_succ_le hℓ) (Sat16Disc.towardY S.gd At₀
        (Fin.cast (Nat.sub_add_cancel (by omega : 1 ≤ 1 + s + ℓ)) 0)) (Sat13Disc.qB (S.I.G.V.r - s))
        (ℓ = 0)) ∧
  ∀ (k : ℕ) (hk1 : 1 ≤ k) (hk : k ≤ D.n), (∀ η ∈ T, D.SecNeg k η ∧ D.DiscreteNeg k η) →
    s = S.I.G.V.r →
    ∀ At₀ : AtlasData S.I.G lab (Sat17Disc.stgPlaneN S.i7 S.gd S.FI D.Fl ν k
        (2 * ((S.I.G.V.N - 2) / 2) + 1 - k + S.I.G.V.r))
        (2 * ((S.I.G.V.N - 2) / 2) + 1 - k + S.I.G.V.r),
      Forecast D (stageMeas ν lab T) (S.I.rknP_succ_le hk1 hk) (Sat16Disc.towardY S.gd At₀
        (Fin.cast (Nat.sub_add_cancel (by
          have hk' : k ≤ (S.I.G.V.N - 2) / 2 := hk
          omega : 1 ≤ 2 * ((S.I.G.V.N - 2) / 2) + 1 - k + S.I.G.V.r)) 0)) false False

/-- a property of almost every label holds on a measurable part of full mass of a set of labels -/
theorem exists_subset_of_ae {lab : unitAreaLocus S.P.A → Measure (unitAreaLocus S.P.A)}
    (hlab : Measurable lab) {T : Set (Measure (unitAreaLocus S.P.A))} (hTm : MeasurableSet T)
    {Q : Measure (unitAreaLocus S.P.A) → Prop} (hQ : ∀ᵐ η ∂(ν.map lab), η ∈ T → Q η) :
    ∃ T' ⊆ T, MeasurableSet T' ∧ (∀ η ∈ T', Q η) ∧ ∀ᵐ z ∂ν, (lab z ∈ T' ↔ lab z ∈ T) := by
  obtain ⟨A, hA1, hA2, hA3⟩ := exists_measurable_superset_of_null (mem_ae_iff.1 hQ)
  refine ⟨T ∩ Aᶜ, inter_subset_left, hTm.inter hA2.compl, fun η hη => ?_, ?_⟩
  · by_contra h
    exact hη.2 (hA1 fun h' => h (h' hη.1))
  · filter_upwards [ae_of_ae_map hlab.aemeasurable (measure_eq_zero_iff_ae_notMem.1 hA3)] with z hz
    exact ⟨fun h => h.1, fun h => ⟨h, hz⟩⟩

set_option maxHeartbeats 800000 in
/-- Lemma 8.8 for a section that is regular for `ν` and the earlier laws -/
theorem lemma_8_8_of_secReg [hprob : IsProbabilityMeasure ν] (h : S.Initial ν)
    (D : S.StageData ν) (hsecR : SecRegAt S.I.G ν)
    {lab : unitAreaLocus S.P.A → Measure (unitAreaLocus S.P.A)} (V : VisitLab D lab) (s : ℕ)
    {T : Set (Measure (unitAreaLocus S.P.A))} (hTm : MeasurableSet T)
    (hTs : ∀ η ∈ T, D.Exc η ∧ D.dimStab η = s) (h0 : ν (lab ⁻¹' T) ≠ 0) :
    ForecastAt D hprob lab T h0 s := by
  have hF : Fact (ν (lab ⁻¹' T) ≠ 0) := ⟨h0⟩
  have := S.coverFacts
  have := S.isProb
  have := Labels.polishSpace_unitAreaLocus (g := g) (κ := κ) (A := S.P.A)
  have hL := labelData_of_isLabelling ν h.uInv lab V.isLab
  have hP : ∀ᵐ z ∂ν, IsProbabilityMeasure (lab z) := V.isLab.2.mono fun z hz => hz.1
  have hfin : ∀ᵐ z ∂ν, IsFiniteMeasure (lab z) := hP.mono fun _ _ => inferInstance
  have hRν := EarlierLaws.ae_rdGood_zero D.flag.2.2
  have hgl := Top38D.ae_map_goodLabels V.isLab.1 hL.bind hfin (hRν.and h.ae_complete)
  refine ⟨fun ℓ hℓ hsec At₀ => ?_, fun k hk1 hk hsec hsr At₀ => ?_⟩
  · have hDl := Top38D.posStageData_DposC S.i7 _ S.gd S.FI D.Fl D.flag.1.1 Kc (Γm S.I) (Γp S.I)
      D.diag (gap_Γ S.I) V.isLab.1 rfl hP hgl hℓ (s := s)
    have hiff := Top38D.ae_map_caseAt_iff_Dpos S.FI D.Fl Kc (Γm S.I) (Γp S.I) S.i7 D.flag.1.1 D.hR57
      (gap_Γ S.I) hgl hℓ hDl
    obtain ⟨T', hT', hTm', hQ, he⟩ := exists_subset_of_ae (ν := ν) V.isLab.1 hTm (hiff.mono
      fun η hη hηT => (hη (hTs η hηT).2 (hsec η hηT).1).1.2 (by
        have h1 : ∀ s', D.dimStab η = s' → S.I.CaseAt (S.I.DiscC ((S.I.Dpos S.FI Kc (Γm S.I) (Γp
            S.I)
            D.Fl s' ℓ η).zetaU η)) η := by
          rintro _ rfl
          exact (hsec η hηT).2
        exact h1 s (hTs η hηT).2))
    have e := stageMeas_congr he
    have hF' : Fact (ν (lab ⁻¹' T') ≠ 0) := ⟨by
      rw [measure_congr (eventuallyEqSet_iff.2 he : (lab ⁻¹' T' : Set _) =ᵐ[ν] lab ⁻¹' T)]
      exact h0⟩
    exact (forecast_pos h D hsecR V hℓ hTm' (fun η hη => ⟨⟨hTs η (hT' hη), (hsec η (hT' hη)).1⟩,
      hQ η hη⟩) At₀).congr_meas e
  · have hDl := Top38D.negStageData_DnegC S.i7 S.gd S.FI D.Fl D.flag.1.1 Kc (Γm S.I) (Γp S.I)
      D.diag (gap_Γ S.I) hgl hk1 hk
    have hiff := Top38D.ae_map_caseAt_iff_Dneg S.FI D.Fl Kc (Γm S.I) (Γp S.I) S.i7 D.flag.1.1 D.hR57
      (gap_Γ S.I) hgl hk1 hk hDl
    obtain ⟨T', hT', hTm', hQ, he⟩ := exists_subset_of_ae (ν := ν) V.isLab.1 hTm (hiff.mono
      fun η hη hηT => (hη (hsec η hηT).1).2 (hsec η hηT).2)
    have e := stageMeas_congr he
    have hF' : Fact (ν (lab ⁻¹' T') ≠ 0) := ⟨by
      rw [measure_congr (eventuallyEqSet_iff.2 he : (lab ⁻¹' T' : Set _) =ᵐ[ν] lab ⁻¹' T)]
      exact h0⟩
    exact (forecast_neg h D hsecR V hk1 hk hTm' (fun η hη => ⟨⟨⟨(hTs η (hT' hη)).1,
      (hsec η (hT' hη)).1⟩, (hTs η (hT' hη)).2.trans hsr⟩, hQ η hη⟩) At₀).congr_meas e

/-- **Lemma 8.8 (Displacement and row forecasts)** (tex 3333–3507): "Assume that `J_x` is discrete,
and assume the section hypothesis of Section 7.4 and the preceding transport bounds.  Use the
experiment (8.2) with fixed admissible widths `c, c_r`.  For every `τ > 0` the tests (eq:tests) hold
outside arbitrarily small averaged loss.  At `k = 2n` the same is true of `dist(y', ℝy + S) ≤ τ`.
Omit the relative test if `Q = 0`.  The coarse patches can be chosen before `τ`."

`ν` satisfies the hypotheses of Theorem 1.10, `lab` labels `ν` and the earlier laws (it exists,
`exists_visitLab`), and `T` is a set of exceptional labels of positive mass with `dim S(η) = s`, at
which the section hypothesis of the stage holds and `J_x` is discrete.  The assertion is
`ForecastAt`, `Forecast`, with the tests `TestsOK` and the experiments `PartnerExp`; its proof takes
the records of the stage from the proof of Proposition 9.8 (`forecast_pos`, `forecast_neg`), not the
contradiction of that proposition.

**Vacuity.**  By Proposition 9.8 (`prop_9_8`) no such `T` exists for the points of a stratum: the
hypotheses of the lemma contradict each other in the end.  This is how the paper argues (the lemma
is a step of the proof of that proposition); so for a stratum the statement carries no information
beyond Proposition 9.8, only its proof does.

Differences: the loss `ε` is fixed first, before the depths, the coarse patches (the sets of cubes
and both patch indices) and the bound `cw` of the admissible widths (the paper chooses the patches
before `τ` too, and leaves open how they depend on the loss); the "preceding transport bounds" are
not hypotheses, the retained densities `u` are asserted to exist; the bound `B` of the allowed maps
and of the coefficients in `ℝy + S` is explicit; the frames of the plaques have the direction of `y`
as first vector; the fundamental domain of the section `M → M̃` is the one chosen for `ν` (`S.atLaw
ν`). -/
theorem lemma_8_8 (h : S.Initial ν) (D : (S.atLaw ν).StageData ν)
    {lab : unitAreaLocus (S.atLaw ν).P.A → Measure (unitAreaLocus (S.atLaw ν).P.A)}
    (V : VisitLab (S := S.atLaw ν) D lab) (s : ℕ) {T : Set (Measure (unitAreaLocus (S.atLaw
        ν).P.A))}
    (hTm : MeasurableSet T) (hTs : ∀ η ∈ T, D.Exc η ∧ D.dimStab η = s) (h0 : ν (lab ⁻¹' T) ≠ 0) :
    ForecastAt (S := S.atLaw ν) D h.atLaw.prob lab T h0 s :=
  lemma_8_8_of_secReg (S := S.atLaw ν) (hprob := h.atLaw.prob) h.atLaw D h.secRegAt V s hTm hTs h0

end Setting

end Sat21
end RationalBilliards
