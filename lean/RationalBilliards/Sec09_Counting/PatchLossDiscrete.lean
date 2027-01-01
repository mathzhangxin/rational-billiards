/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Statements.Sec08_Lemma85
import RationalBilliards.Sec12_Closing.PropositionsFromStages

/-!
# The averaged loss of the patch experiments of a discrete stage

* `core24`: the first half of the proof of `StageRestGB24.experiment` (its text): the success
  density of the patch experiments of a builder has averaged loss at most the budget.

No `sorry`, no axiom.
-/

open MeasureTheory Filter Topology Set Matrix ProbabilityTheory
open scoped ENNReal NNReal MatrixGroups BoundedContinuousFunction

namespace RationalBilliards
namespace Sat22

open DiscreteBuilder24
open ExperimentCore DiscreteAssembly DiscreteLoss StratumDisc StratumSkel PatchCharts
  StageChartsV2

section Core


open Dynamics Moduli StratumCharts StageChartsV2 StageCodingV3 StageIncV3
open StratumDisc2 StratumExp Thm18 Thm18.StratumInputs Meas77 StageLossV4 StageForecastV3
  StageTestsV4 StageGoodBlocks StageDiscV7 WitnessLimits DiscreteBuilder GridAtStage
open Thm18.CanonData DiscreteBuilder21 DiscreteBuilder22 DiscreteBuilder23 ChartRestStage Sat10Len

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)} {𝔐 : SurfaceModel g κ A}

variable {I : StratumInputs 𝔐 μ} {Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)} {p : ℕ}
  {P : PlaqueAtlas I.G Wf p} {ν : Measure (unitAreaLocus A)} [IsProbabilityMeasure ν]
  {hνM : ν (μ.support)ᶜ = 0}
  {hνC : ∀ᵐ x ∂ν, ∀ q : I.G.Mt, I.G.pr q = x → I.G.comp q ∈ I.G.completeC}
  {lab : unitAreaLocus A → Measure (unitAreaLocus A)} {hL : LabelData ν lab}
  {S : Set (Measure (unitAreaLocus A))} {hS : MeasurableSet S} [Fact (ν (lab ⁻¹' S) ≠ 0)]
  {E : Set (unitAreaLocus A)} {W : ℕ → unitAreaLocus A → ℝ} {K : DiscreteConstants}
  {Irt lamI lamJ γ bud : ℝ} {h : ℕ} {dw dq : ℕ} {Dl : Measure (unitAreaLocus A) → I.CoordData dw dq}
  {UseFr : Prop} {εb : ℝ≥0∞} {εI C₁ lamB : ℝ}
  {Wst : Measure (unitAreaLocus A) → I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)}
  {Kc : Set ((ℕ × P.𝒜) × (Fin p → ℝ))} {hKc : MeasurableSet Kc}

/-- a sum with an early part and a share below the budget -/
theorem sum_le_bud {f : ℕ → ℕ → ℝ≥0∞} {j₀ : ℕ} {share : ℝ≥0∞} {bud : ℝ}
    (hA : share < ENNReal.ofReal bud)
    (h : ∀ δ : ℝ, 0 < δ → ∀ᶠ N : ℕ in atTop, ∑ j ∈ Finset.Icc 1 N, f N j ≤
      j₀ + N * share + ENNReal.ofReal (δ * N)) :
    ∀ᶠ N : ℕ in atTop, ∑ j ∈ Finset.Icc 1 N, f N j ≤ N * ENNReal.ofReal bud := by
  have hAt : share ≠ ⊤ := ne_top_of_lt hA
  have hlt : share.toReal < bud := ENNReal.toReal_lt_of_lt_ofReal hA
  set g : ℝ := bud - share.toReal with hg
  have hg0 : 0 < g := by rw [hg]; linarith
  have ev : ∀ᶠ N : ℕ in atTop, (j₀ : ℝ) ≤ g / 2 * N := by
    obtain ⟨n, hn⟩ := exists_nat_ge (2 * j₀ / g)
    refine eventually_atTop.2 ⟨n, fun N hN => ?_⟩
    have h1 : 2 * (j₀ : ℝ) / g ≤ N := hn.trans (by exact_mod_cast hN)
    rw [div_le_iff₀ hg0] at h1
    linarith
  filter_upwards [h (g / 2) (half_pos hg0), ev] with N h1 h2
  refine h1.trans ?_
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  rw [← ENNReal.ofReal_toReal hAt, ← ENNReal.ofReal_natCast j₀, ← ENNReal.ofReal_natCast N,
    ← ENNReal.ofReal_mul hN, ← ENNReal.ofReal_mul hN,
    ← ENNReal.ofReal_add (Nat.cast_nonneg _) (mul_nonneg hN ENNReal.toReal_nonneg),
    ← ENNReal.ofReal_add (add_nonneg (Nat.cast_nonneg _) (mul_nonneg hN ENNReal.toReal_nonneg))
      (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have : (N : ℝ) * bud = N * share.toReal + (g / 2 * N + g / 2 * N) := by rw [hg]; ring
  linarith

/-- **The averaged loss of the patch experiments of a stage** (Lemmas 7.17, 8.2, 8.5, 8.7, 8.8
combined), for all large `N`: the first half of the proof of `StageRestGB24.experiment` -/
theorem core24
    (T : StageRestGB24 I P ν hνM hνC lab hL S hS E W K Irt lamI lamJ γ bud h Dl
      UseFr εb εI C₁ lamB Wst Kc hKc)
    (hKcl : ∀ᶠ N : ℕ in atTop, ∑ j ∈ Finset.Icc 1 N,
      (stageMeas ν lab S).map (PlaqueAtlasT.earlyPt P j) Kcᶜ ≤ N * ENNReal.ofReal (bud / 8))
    (hR : ∀ z ∈ I.G.V.K, Nonempty (I.G.RelTransDomain z)) (hdeck : I.G.DeckPermutesComponents)
    (hμ : IsAffineInvariantMeasure (abelianPeriodDim g m) A μ)
    (herg : ErgodicSMul SL(2, ℝ) (unitAreaLocus A) μ)
    (hsec : ∀ᵐ z ∂ν, lab z ∈ S → I.SecAt (Wst (lab z)) (lab z))
    (hc : ∀ᵐ z ∂ν, lab z ∈ S → ∀ᵐ q ∂(I.G.lift (lab z)), I.G.comp q ∈ I.G.completeC)
    (hlf : ∀ᵐ z ∂ν, lab z ∈ S → StageRelV7.RelLabelFacts I (lab z))
    (hgen : ∀ᵐ z ∂ν, ∀ f : unitAreaLocus A →ᵇ ℝ, Filter.Tendsto (fun T : ℝ =>
      (∫ t in (0 : ℝ)..T, ∫ x, f (SL2.aSL (-t) • x) ∂(lab z)) / T) Filter.atTop
      (nhds (∫ x, f x ∂μ)))
    (jl : ℕ) (hjl : T.jl₀ ≤ jl)
    (hGb : ∀ j, stageMeas ν lab S (Gb7 I.G P T.hd K.KJ lamB γ lamI εI C₁ h jl j)ᶜ ≤ εb)
    (halt : ∀ η ∈ S, I.CaseAt (I.DiscC ((Dl η).zetaU η)) η) :
    ∃ (J : ℕ) (Bad : Set ((ℕ × P.𝒜) × (Fin p → ℝ))) (hBadm : MeasurableSet Bad),
      ∀ᶠ N : ℕ in atTop, ∑ j ∈ Finset.Icc 1 N, ∫⁻ ω in E, ENNReal.ofReal
        (1 - T.M.sP (T.Sk0 jl J hBadm).Ret (sucDN I P ν hνM hνC lab S T.CI.toV2 T.Cg T.hCg T.Tp)
          Bad N j ω) ∂(stageMeas ν lab S) ≤ N * ENNReal.ofReal bud := by
  classical
  have hloc : ∀ᵐ x ∂(stageMeas ν lab S), ∃ U ∈ 𝓝 (gOne : ℝ × ℝ × ℝ × (Fin dq → ℝ)), ∀ p ∈ U,
      p.2.1 ≠ 0 → PreservesRay (ThetaM I.G T.φ T.Ψ T.qc (lcJ I T.I7 T.hqc) lab (I.G.sec x))
        (gAct p) → gAct p 0 = 0 := by
    filter_upwards [ae_stageMeas_of_ae ν (T.hlocS hR hdeck hμ herg hsec hc hlf hgen halt),
      ae_stageMeas_lab_mem ν hL.meas hS] with x h1 h2
    exact h1 h2
  -- first: the retained partners (Lemma 7.17 at the terminal points), at the share `εR`
  obtain ⟨Θ', hΘc, hΘm, -, hΘe⟩ := T.hV
  obtain ⟨r, hr0, Bad₀, hBadm₀, hBadloc, hBadj₀⟩ :=
    Sat13Disc.exists_partner_retention_ae (stageCR P ν hνM hνC lab S T.CI.toV2)
    (fun x => ThetaM I.G T.φ T.Ψ T.qc (lcJ I T.I7 T.hqc) lab (I.G.sec x))
    (fun x => Θ' (I.G.sec x)) (fun f => (hΘm f).comp I.G.sec_meas) (by
      filter_upwards [ae_stageMeas_of_ae ν hΘe, ae_stageMeas_lab_mem ν hL.meas hS] with x h1 h2
      exact h1 h2) hloc (ENNReal.half_pos T.hεR.ne')
  -- the budget: half for the compact and growth restrictions, half for the rest
  have hbud0 : 0 < bud := pos_of_budget T.hbud
  have hε' : ENNReal.ofReal (bud / 8) ≠ 0 := (ENNReal.ofReal_pos.2 (by positivity)).ne'
  have hε0 : 0 < 2 * ENNReal.ofReal (bud / 8) := by positivity
  have hgap := budget_split T.hbud
  -- the growth restriction (the compact restriction `Kc` is chosen before the constants)
  obtain ⟨J, hsrc0⟩ := exists_hsrc_of_cpt (stageMeas ν lab S) E
    (stageCR P ν hνM hνC lab S T.CI.toV2).ι (stageCR P ν hνM hνC lab S T.CI.toV2).hι hKc hε'
    hKcl T.Gr T.hGrm T.hGr T.hGr_ae'
  -- the patch experiments
  obtain ⟨Bad, hBadm, ⟨PL⟩⟩ := T.exists_patchCore jl hjl J hBadm₀ hBadj₀ hr0 hBadloc hε0 hsrc0 hgap
    hGb
  have hs01 := T.M.sP_mem (T.Sk0 jl J hBadm).Ret
    (sucDN I P ν hνM hνC lab S T.CI.toV2 T.Cg T.hCg T.Tp) Bad
  exact ⟨J, Bad, hBadm, sum_le_bud PL.hbud fun δ hδ =>
    PL.eventually_sum_loss_le prob_le_one T.hE hs01 hδ⟩

/-- `core24` for all large `h`, with the good blocks of Lemma 4.2 (as in
`eventually_experiment24`) -/
theorem core24_ev [𝔐.CoverFacts] {FI : FlatInputs I.G} {R : RateSetting I FI}
    {hd : K.d = I.G.V.dV} (B : GoodBridge R P hd (stageMeas ν lab S)) (hlamB : lamB = I.Λ B.kb)
    (hlamI : lamI = I.Λ B.kr) (hC₁ : C₁ = Real.exp B.Cr)
    (hγ : 0 < γ) (hεI : 0 < εI) (hεb : 2 * B.δK < εb)
    (hKcl : ∀ᶠ N : ℕ in atTop, ∑ j ∈ Finset.Icc 1 N,
      (stageMeas ν lab S).map (PlaqueAtlasT.earlyPt P j) Kcᶜ ≤ N * ENNReal.ofReal (bud / 8))
    (hR : ∀ z ∈ I.G.V.K, Nonempty (I.G.RelTransDomain z)) (hdeck : I.G.DeckPermutesComponents)
    (hμ : IsAffineInvariantMeasure (abelianPeriodDim g m) A μ)
    (herg : ErgodicSMul SL(2, ℝ) (unitAreaLocus A) μ)
    (hsec : ∀ᵐ z ∂ν, lab z ∈ S → I.SecAt (Wst (lab z)) (lab z))
    (hc : ∀ᵐ z ∂ν, lab z ∈ S → ∀ᵐ q ∂(I.G.lift (lab z)), I.G.comp q ∈ I.G.completeC)
    (hlf : ∀ᵐ z ∂ν, lab z ∈ S → StageRelV7.RelLabelFacts I (lab z))
    (hgen : ∀ᵐ z ∂ν, ∀ f : unitAreaLocus A →ᵇ ℝ, Filter.Tendsto (fun T : ℝ =>
      (∫ t in (0 : ℝ)..T, ∫ x, f (SL2.aSL (-t) • x) ∂(lab z)) / T) Filter.atTop
      (nhds (∫ x, f x ∂μ)))
    (halt : ∀ η ∈ S, I.CaseAt (I.DiscC ((Dl η).zetaU η)) η) :
    ∀ᶠ hh : ℕ in atTop, ∀ T : StageRestGB24 I P ν hνM hνC lab hL S hS E W K Irt lamI lamJ γ bud hh
      Dl UseFr εb εI C₁ lamB Wst Kc hKc,
      ∃ (jl J : ℕ) (Bad : Set ((ℕ × P.𝒜) × (Fin p → ℝ))) (hBadm : MeasurableSet Bad),
      ∀ᶠ N : ℕ in atTop, ∑ j ∈ Finset.Icc 1 N, ∫⁻ ω in E, ENNReal.ofReal
        (1 - T.M.sP (T.Sk0 jl J hBadm).Ret (sucDN I P ν hνM hνC lab S T.CI.toV2 T.Cg T.hCg T.Tp)
          Bad N j ω) ∂(stageMeas ν lab S) ≤ N * ENNReal.ofReal bud := by
  subst hlamB hlamI hC₁
  obtain ⟨h₀, j₀, hl⟩ := B.eventually_loss (KJ := K.KJ) K.hKJ hγ hεI hεb
  filter_upwards [eventually_ge_atTop h₀] with hh hhh T
  have hGb : ∀ j, stageMeas ν lab S (Gb7 I.G P T.hd K.KJ (I.Λ B.kb) γ (I.Λ B.kr) εI
      (Real.exp B.Cr) hh (max T.jl₀ j₀) j)ᶜ ≤ εb := fun j => by
    have h1 := hl hh hhh (max T.jl₀ j₀) (le_max_right _ _) j
    have h2 := stageMeas_goodAt_compl I.G P ν hνM hνC lab S j
    calc stageMeas ν lab S (Gb7 I.G P T.hd K.KJ (I.Λ B.kb) γ (I.Λ B.kr) εI (Real.exp B.Cr) hh
          (max T.jl₀ j₀) j)ᶜ
        ≤ stageMeas ν lab S (GbS I.G P T.hd K.KJ (I.Λ B.kb) γ (I.Λ B.kr) εI (Real.exp B.Cr) hh
            (max T.jl₀ j₀) j)ᶜ + stageMeas ν lab S (goodAt I.G j)ᶜ := by
          rw [Gb7, compl_inter]; exact measure_union_le _ _
      _ ≤ εb := by rw [h2, add_zero]; exact h1
  exact ⟨_, core24 T hKcl hR hdeck hμ herg hsec hc hlf hgen (max T.jl₀ j₀) (le_max_left _ _) hGb
    halt⟩

end Core

end Sat22
end RationalBilliards
