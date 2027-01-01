/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec09_Counting.RetainedRegularStages

/-!
# Proposition 9.8 at one stage, with retained sets over regular points

"Take a compact subset … Their simultaneous retention costs arbitrarily little" (tex 3359–3363).
`disc_excluded_stage_base`, `disc_excluded_negstage_base`: Proposition 9.8 at one positive and at
one negative stage, for retained sets whose earlier points lie over a compact set of regular points
of the section.
-/

open MeasureTheory Set Filter Matrix ProbabilityTheory
open scoped ENNReal NNReal MatrixGroups CompactlySupported Topology BoundedContinuousFunction

namespace RationalBilliards
namespace Sat11Top

section ClosingBase

open Dynamics Moduli StratumCharts StageChartsV2 StageCodingV3 StageIncV3
open StratumDisc2 StratumExp Thm18 Thm18.StratumInputs Meas77 StageLossV4 StageForecastV3
  StageTestsV4 StageGoodBlocks StageDiscV7 WitnessLimits DiscreteBuilder GridAtStage
open Thm18.CanonData DiscreteBuilder21 DiscreteBuilder22 DiscreteBuilder23 ChartRestStage
open DiscreteBuilder24 ExperimentCore DiscreteAssembly

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)} {𝔐 : SurfaceModel g κ A}

/-- **Proposition 9.8 at one positive stage, retained sets over a compact set of regular points**:
**Proposition 9.8 at one positive stage** (the paper's order of choices, tex 4053–4060), with
`Sat11Com.RetReg` for the compact restriction `Kc`. -/
theorem disc_excluded_stage_base [𝔐.CoverFacts] (hg : 2 ≤ g) (hκ : ∀ i, 1 ≤ κ i)
    (x₀ : unitAreaLocus A) (I : StratumInputs 𝔐 μ) {FI : FlatInputs I.G} (R : RateSetting I FI)
    (ν : Measure (unitAreaLocus A)) [IsProbabilityMeasure ν] (hνM : ν (μ.support)ᶜ = 0)
    (hνC : ∀ᵐ x ∂ν, ∀ q : I.G.Mt, I.G.pr q = x → I.G.comp q ∈ I.G.completeC)
    (lab : unitAreaLocus A → Measure (unitAreaLocus A)) (hL : LabelData ν lab)
    (hSecR : Sat9Sec.SecReg I.G)
    (hsupp : μ.support = closure (MulAction.orbit SL(2, ℝ) x₀))
    (hdich : BackwardMoments.SupportDichotomy g κ A 𝔐 x₀)
    (huniq : BackwardMoments.AffineUnique g κ A x₀ μ)
    (hU : ∀ s : ℝ, ν.map (fun y => SL2.uSL s • y) = ν)
    (hheight : ∀ N ∈ 𝔐.excludedLoci x₀, ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ j : ℕ,
      ∫⁻ y, 𝔐.height hg hκ N y ∂(ν.map fun y => SL2.aSL (-(j : ℝ)) • y) ≤ C)
    (hR : ∀ z ∈ I.G.V.K, Nonempty (I.G.RelTransDomain z)) (hdeck : I.G.DeckPermutesComponents)
    (hμ : IsAffineInvariantMeasure (abelianPeriodDim g m) A μ)
    (herg : ErgodicSMul SL(2, ℝ) (unitAreaLocus A) μ)
    (Sec : Measure (unitAreaLocus A) → Prop) {dw dq : ℕ}
    (Dl : Measure (unitAreaLocus A) → I.CoordData dw dq)
    (Wst : Measure (unitAreaLocus A) → I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ))
    (hsecW : ∀ η, Sec η → I.SecAt (Wst η) η)
    (hc : ∀ᵐ z ∂ν, ∀ᵐ q ∂(I.G.lift (lab z)), I.G.comp q ∈ I.G.completeC)
    (hlf : ∀ᵐ z ∂ν, Sec (lab z) → StageRelV7.RelLabelFacts I (lab z))
    (hgen : ∀ᵐ z ∂ν, ∀ f : unitAreaLocus A →ᵇ ℝ, Filter.Tendsto (fun T : ℝ =>
      (∫ t in (0 : ℝ)..T, ∫ x, f (SL2.aSL (-t) • x) ∂(lab z)) / T) Filter.atTop
      (nhds (∫ x, f x ∂μ)))
    (ℓ : ℕ) (hΛ0 : I.Λ 0 = 0) (hΛℓ : ℓ ≠ 0 → 0 < I.Λ ℓ)
    (s : ℕ) (Ech : ℕ → Set (unitAreaLocus A))
    (hcov : ν (⋃ k, Ech k)ᶜ = 0)
    (hnm : NullMeasurableSet {η | Sec η ∧ I.CaseAt (I.DiscC ((Dl η).zetaU η)) η} (ν.map lab))
    (hgeom : ∀ (S : Set (Measure (unitAreaLocus A))) (hS : MeasurableSet S),
      S ⊆ {η | Sec η} →
      ∀ (_ : Fact (ν (lab ⁻¹' S) ≠ 0)) (k : ℕ), stageMeas ν lab S (Ech k) ≠ 0 →
      ∀ γ > 0, ∃ (B : ℝ) (q : ℕ), ∀ bud > 0,
        ∃ (Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)) (p : ℕ)
          (P : PlaqueAtlas I.G Wf p), PlaqueProper P ∧
        ∀ (Kc : Set ((ℕ × P.𝒜) × (Fin p → ℝ))) (hKc : MeasurableSet Kc),
          Sat11Com.RetReg P Kc →
        ∃ (W : ℕ → unitAreaLocus A → ℝ) (K : DiscreteConstants),
          K.m = discPackDim s ℓ ∧ K.B = B ∧ K.q = q ∧
          ∃ (hd : K.d = I.G.V.dV) (Bg : GoodBridge R P hd (stageMeas ν lab S)) (εb : ℝ≥0∞)
            (εI : ℝ), Bg.kb = ℓ ∧ Bg.kr = ℓ ∧ 0 < εI ∧ 2 * Bg.δK < εb ∧ ∀ᶠ h : ℕ in atTop,
          Nonempty (StageRestGB24 I P ν hνM hνC lab hL S hS (Ech k) W K (discIncRate s I.Λ ℓ)
            (I.Λ ℓ) (discJacRate I.Λ ℓ) γ bud h Dl (ℓ ≠ 0) εb εI (Real.exp Bg.Cr) (I.Λ ℓ) Wst
            Kc hKc)) :
    ∀ᵐ z ∂ν, Sec (lab z) → ¬ I.CaseAt (I.DiscC ((Dl (lab z)).zetaU (lab z))) (lab z) := by
  set Disc : Measure (unitAreaLocus A) → Prop :=
    fun η => I.CaseAt (I.DiscC ((Dl η).zetaU η)) η with hDisc
  have key : (ν.map lab) {η | Sec η ∧ Disc η} = 0 := by
    by_contra hne
    obtain ⟨S, hSsub, hSm, hSeq⟩ := hnm.exists_measurable_subset_ae_eq
    have hmass : ν (lab ⁻¹' S) ≠ 0 := by
      rw [← Measure.map_apply hL.meas hSm, measure_congr hSeq]
      exact hne
    have hF : Fact (ν (lab ⁻¹' S) ≠ 0) := ⟨hmass⟩
    obtain ⟨k, hk⟩ := exists_terminal_event ν hmass Ech hcov
    have hgap : ((discPackDim s ℓ : ℕ) : ℝ) - discJacRate I.Λ ℓ < discIncRate s I.Λ ℓ := by
      have e := disc_rate_gap s I.Λ hΛ0 ℓ
      split_ifs at e with h0
      · linarith
      · have := hΛℓ h0
        linarith
    have hsec : ∀ᵐ z ∂ν, lab z ∈ S → I.SecAt (Wst (lab z)) (lab z) :=
      Eventually.of_forall fun z hz => hsecW _ (hSsub hz).1
    have hcS : ∀ᵐ z ∂ν, lab z ∈ S → ∀ᵐ q ∂(I.G.lift (lab z)), I.G.comp q ∈ I.G.completeC :=
      hc.mono fun z hz _ => hz
    have hlfS : ∀ᵐ z ∂ν, lab z ∈ S → StageRelV7.RelLabelFacts I (lab z) :=
      hlf.mono fun z hz hzS => hz (hSsub hzS).1
    refine no_discrete_experiments hgap (p₀ := (stageMeas ν lab S (Ech k)).toReal)
      (ENNReal.toReal_pos hk (measure_ne_top _ _)) fun γ hγ => ?_
    obtain ⟨B, q, hBq⟩ := hgeom S hSm (fun η hη => (hSsub hη).1) hF k hk γ hγ
    refine ⟨B, q, fun bud hbud => ?_⟩
    obtain ⟨Wf, p, P, hpp, hKc⟩ := hBq bud hbud
    -- the compact restriction, chosen before the constants, at the share `bud / 8`
    obtain ⟨Kc, hKcR, hKcm, hKcl⟩ := Sat12Com.exists_retReg_stage hg hκ 𝔐 x₀ hμ herg hsupp
      hdich huniq ν (hsupp ▸ hνM) hU hheight hνC hSecR P hpp lab S
      (ε := ENNReal.ofReal (bud / 8)) (ENNReal.ofReal_pos.2 (by positivity)).ne'
    obtain ⟨W, K, h1, h2, h3, hd, Bg, εb, εI, hkb, hkr, e5, e6, hev⟩ := hKc Kc hKcm hKcR
    exact ⟨K, h1, h2, h3, eventually_experiment24 Bg (by rw [hkb]) (by rw [hkr]) rfl
      (fun hℓ0 => by simp [discJacRate, hℓ0]) hγ e5 e6 hKcl hR hdeck hμ herg hsec hcS hlfS
      hgen (fun η hη => (hSsub hη).2) hev⟩
  have hae : ∀ᵐ η ∂(ν.map lab), Sec η → ¬ Disc η := by
    rw [ae_iff]
    refine measure_mono_null (fun η hη => ?_) key
    simp only [mem_ofPred_eq, not_imp, not_not] at hη
    exact hη
  exact ae_of_ae_map hL.meas.aemeasurable hae

/-- **Proposition 9.8 at one negative stage, retained sets over a compact set of regular points**:
**Proposition 9.8 at one negative stage**, with `Sat11Com.RetReg` for the compact restriction `Kc`.
-/
theorem disc_excluded_negstage_base [𝔐.CoverFacts] (hg : 2 ≤ g) (hκ : ∀ i, 1 ≤ κ i)
    (x₀ : unitAreaLocus A) (I : StratumInputs 𝔐 μ) {FI : FlatInputs I.G} (R : RateSetting I FI)
    (ν : Measure (unitAreaLocus A)) [IsProbabilityMeasure ν] (hνM : ν (μ.support)ᶜ = 0)
    (hνC : ∀ᵐ x ∂ν, ∀ q : I.G.Mt, I.G.pr q = x → I.G.comp q ∈ I.G.completeC)
    (lab : unitAreaLocus A → Measure (unitAreaLocus A)) (hL : LabelData ν lab)
    (hSecR : Sat9Sec.SecReg I.G)
    (hsupp : μ.support = closure (MulAction.orbit SL(2, ℝ) x₀))
    (hdich : BackwardMoments.SupportDichotomy g κ A 𝔐 x₀)
    (huniq : BackwardMoments.AffineUnique g κ A x₀ μ)
    (hU : ∀ s : ℝ, ν.map (fun y => SL2.uSL s • y) = ν)
    (hheight : ∀ N ∈ 𝔐.excludedLoci x₀, ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ j : ℕ,
      ∫⁻ y, 𝔐.height hg hκ N y ∂(ν.map fun y => SL2.aSL (-(j : ℝ)) • y) ≤ C)
    (hR : ∀ z ∈ I.G.V.K, Nonempty (I.G.RelTransDomain z)) (hdeck : I.G.DeckPermutesComponents)
    (hμ : IsAffineInvariantMeasure (abelianPeriodDim g m) A μ)
    (herg : ErgodicSMul SL(2, ℝ) (unitAreaLocus A) μ)
    (Sec : Measure (unitAreaLocus A) → Prop) {dw dq : ℕ}
    (Dl : Measure (unitAreaLocus A) → I.CoordData dw dq)
    (Wst : Measure (unitAreaLocus A) → I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ))
    (hsecW : ∀ η, Sec η → I.SecAt (Wst η) η)
    (hc : ∀ᵐ z ∂ν, ∀ᵐ q ∂(I.G.lift (lab z)), I.G.comp q ∈ I.G.completeC)
    (hlf : ∀ᵐ z ∂ν, Sec (lab z) → StageRelV7.RelLabelFacts I (lab z))
    (hgen : ∀ᵐ z ∂ν, ∀ f : unitAreaLocus A →ᵇ ℝ, Filter.Tendsto (fun T : ℝ =>
      (∫ t in (0 : ℝ)..T, ∫ x, f (SL2.aSL (-t) • x) ∂(lab z)) / T) Filter.atTop
      (nhds (∫ x, f x ∂μ)))
    (k : ℕ) (hΛk : 0 < I.Λ k) (mK : ℕ)
    (Ech : ℕ → Set (unitAreaLocus A))
    (hcov : ν (⋃ e, Ech e)ᶜ = 0)
    (hnm : NullMeasurableSet {η | Sec η ∧ I.CaseAt (I.DiscC ((Dl η).zetaU η)) η} (ν.map lab))
    (hgeom : ∀ (S : Set (Measure (unitAreaLocus A))) (hS : MeasurableSet S),
      S ⊆ {η | Sec η} →
      ∀ (_ : Fact (ν (lab ⁻¹' S) ≠ 0)) (e : ℕ), stageMeas ν lab S (Ech e) ≠ 0 →
      ∀ γ > 0, ∃ (B : ℝ) (q : ℕ), ∀ bud > 0,
        ∃ (Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)) (p : ℕ)
          (P : PlaqueAtlas I.G Wf p), PlaqueProper P ∧
        ∀ (Kc : Set ((ℕ × P.𝒜) × (Fin p → ℝ))) (hKc : MeasurableSet Kc),
          Sat11Com.RetReg P Kc →
        ∃ (W : ℕ → unitAreaLocus A → ℝ) (K : DiscreteConstants), K.m = mK ∧ K.B = B ∧ K.q = q ∧
          ∃ (hd : K.d = I.G.V.dV) (Bg : GoodBridge R P hd (stageMeas ν lab S)) (εb : ℝ≥0∞)
            (εI : ℝ), Bg.kb = k ∧ Bg.kr = k ∧ 0 < εI ∧ 2 * Bg.δK < εb ∧ ∀ᶠ h : ℕ in atTop,
          Nonempty (StageRestGB24 I P ν hνM hνC lab hL S hS (Ech e) W K ((mK : ℝ) + I.Λ k)
            (I.Λ k) (I.Λ k) γ bud h Dl True εb εI (Real.exp Bg.Cr) (I.Λ k) Wst Kc hKc)) :
    ∀ᵐ z ∂ν, Sec (lab z) → ¬ I.CaseAt (I.DiscC ((Dl (lab z)).zetaU (lab z))) (lab z) := by
  set Disc : Measure (unitAreaLocus A) → Prop :=
    fun η => I.CaseAt (I.DiscC ((Dl η).zetaU η)) η with hDisc
  have key : (ν.map lab) {η | Sec η ∧ Disc η} = 0 := by
    by_contra hne
    obtain ⟨S, hSsub, hSm, hSeq⟩ := hnm.exists_measurable_subset_ae_eq
    have hmass : ν (lab ⁻¹' S) ≠ 0 := by
      rw [← Measure.map_apply hL.meas hSm, measure_congr hSeq]
      exact hne
    have hF : Fact (ν (lab ⁻¹' S) ≠ 0) := ⟨hmass⟩
    obtain ⟨e, he⟩ := exists_terminal_event ν hmass Ech hcov
    have hgap : ((mK : ℕ) : ℝ) - I.Λ k < (mK : ℝ) + I.Λ k := by linarith
    have hsec : ∀ᵐ z ∂ν, lab z ∈ S → I.SecAt (Wst (lab z)) (lab z) :=
      Eventually.of_forall fun z hz => hsecW _ (hSsub hz).1
    have hcS : ∀ᵐ z ∂ν, lab z ∈ S → ∀ᵐ q ∂(I.G.lift (lab z)), I.G.comp q ∈ I.G.completeC :=
      hc.mono fun z hz _ => hz
    have hlfS : ∀ᵐ z ∂ν, lab z ∈ S → StageRelV7.RelLabelFacts I (lab z) :=
      hlf.mono fun z hz hzS => hz (hSsub hzS).1
    refine no_discrete_experiments hgap (p₀ := (stageMeas ν lab S (Ech e)).toReal)
      (ENNReal.toReal_pos he (measure_ne_top _ _)) fun γ hγ => ?_
    obtain ⟨B, q, hBq⟩ := hgeom S hSm (fun η hη => (hSsub hη).1) hF e he γ hγ
    refine ⟨B, q, fun bud hbud => ?_⟩
    obtain ⟨Wf, p, P, hpp, hKc⟩ := hBq bud hbud
    obtain ⟨Kc, hKcR, hKcm, hKcl⟩ := Sat12Com.exists_retReg_stage hg hκ 𝔐 x₀ hμ herg hsupp
      hdich huniq ν (hsupp ▸ hνM) hU hheight hνC hSecR P hpp lab S
      (ε := ENNReal.ofReal (bud / 8)) (ENNReal.ofReal_pos.2 (by positivity)).ne'
    obtain ⟨W, K, h1, h2, h3, hd, Bg, εb, εI, hkb, hkr, e5, e6, hev⟩ := hKc Kc hKcm hKcR
    exact ⟨K, h1, h2, h3, eventually_experiment24 Bg (by rw [hkb]) (by rw [hkr]) rfl
      (fun _ => rfl) hγ e5 e6 hKcl hR hdeck hμ herg hsec hcS hlfS hgen
      (fun η hη => (hSsub hη).2) hev⟩
  have hae : ∀ᵐ η ∂(ν.map lab), Sec η → ¬ Disc η := by
    rw [ae_iff]
    refine measure_mono_null (fun η hη => ?_) key
    simp only [mem_ofPred_eq, not_imp, not_not] at hη
    exact hη
  exact ae_of_ae_map hL.meas.aemeasurable hae
end ClosingBase

end Sat11Top
end RationalBilliards
