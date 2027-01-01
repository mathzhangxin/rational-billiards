/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec08_Matching.DepthLateLimits
import RationalBilliards.Sec07_Leaves.GenuineCentresBorel
import RationalBilliards.Sec09_Counting.DiscreteStageFromPatches

/-!
# The terminal pairs of a discrete stage

The compact family of terminal centres of Lemma 8.8 (tex 3353–3366), of genuine centres with
nonzero rays, by inner regularity; `termAll_of_pairs`: the terminal pairs of a stage when the
errors of the retained pairs of each patch vanish on average (`PairMass`, tex 3404–3413).
-/

open MeasureTheory Set Filter Matrix ProbabilityTheory
open scoped ENNReal NNReal MatrixGroups CompactlySupported Topology BoundedContinuousFunction

namespace RationalBilliards
namespace Sat16Disc

open Dynamics Moduli StratumCharts StageChartsV2 StageCodingV3 StageIncV3
open StratumDisc2 StratumExp Thm18 Thm18.StratumInputs Meas77 StageLossV4 StageForecastV3
  StageTestsV4 StageGoodBlocks StageDiscV7 WitnessLimits DiscreteBuilder GridAtStage
open Thm18.CanonData DiscreteBuilder21 DiscreteBuilder22 DiscreteBuilder23 ChartRestStage Sat10Len
open ExperimentCore DiscreteAssembly DiscreteLoss StratumDisc StratumSkel PatchCharts
open Thm18.GeomCoords Thm18.Stage717 Sheets717 GeomIn717
open DiscreteBuilder24 Sat14Disc Sat10Inc GeomAtlas Sat10Geom Sat8Limit Sat8OrigLimit
  SheetInputs

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)} {𝔐 : SurfaceModel g κ A}
  {I : StratumInputs 𝔐 μ} {dw dq : ℕ}

section One

variable {ρ : Measure (unitAreaLocus A)} [IsFiniteMeasure ρ] {W : ℕ → unitAreaLocus A → ℝ}
  {Bst : ℝ} {D : ChartsR ρ W Bst} {𝒜p : Type} [MeasurableSpace 𝒜p]

/-- **The errors of the retained pairs of one patch vanish on average** (tex 3366–3438, with the
second sentence of Lemma 8.3, tex 3097–3100): scales in a fixed box and prescaled rays, functions
of `V_j` (tex 3366–3396), such that outside averaged mass tending to zero every retained pair has a
lift of its source in the compact set `T` and one of its partner in `Gd` with (8.scales), the
displacement read by the tests, and codes, coordinates and scalar generator within `e` of the
limiting position (the errors `e^{-j}`, `e^{-m_j}` of `TermPairs.hmass` are not asked: `sum_late`).
-/
def PairMass (Pf : I.G.Mt → Matrix (Fin I.G.V.dV) (Fin I.G.V.dV) ℝ)
    (Dl : Measure (unitAreaLocus A) → I.CoordData dw dq)
    (lab : unitAreaLocus A → Measure (unitAreaLocus A)) (φ : (Fin (dw + 1) → ℝ) → ℝ≥0∞)
    (lc : Measure (unitAreaLocus A) → I.G.Cmp × (Fin I.G.V.dV → ℝ) → Measure I.G.Mt)
    {Λ : Type} [MetricSpace Λ] (cd : I.G.Mt → Λ) (T Gd : Set I.G.Mt)
    (tz : ℕ → D.𝒜 × D.Xs → unitAreaLocus A) (Bad : Set (D.𝒜 × D.Xs))
    (O : TestObj D) (srcC : ℕ → unitAreaLocus A → Fin O.k → ℝ)
    (H : ℕ → Set (unitAreaLocus A)) (v : ℕ → ℕ → unitAreaLocus A → ℤ × 𝒜p)
    (Φ : ℕ → ℕ → unitAreaLocus A × D.𝒜 → D.𝒜 × D.Xs)
    (Ret : ℕ → ℕ → Set (unitAreaLocus A)) (hv : ∀ N j, Measurable (v N j))
    (κ' : ℕ → ℕ → Kernel (ℤ × 𝒜p) D.𝒜)
    (ιQ : (ℤ × 𝒜p) × D.𝒜 → (Fin dq → ℝ) →L[ℝ] (Fin O.n → ℝ))
    (ξ₂ : ℕ → ℕ → unitAreaLocus A × D.𝒜 → ℝ) : Prop :=
  ∃ (B g₀ c₀ Cι : ℝ) (hg₀ : 0 < g₀), 0 ≤ B ∧ g₀ ≤ 1 ∧ 0 < c₀ ∧ c₀ ≤ 1 ∧ 1 ≤ Cι ∧
  ∃ θ₁ θ₂ : (ℤ × 𝒜p) × D.𝒜 → RayQ (Fin dq → ℝ),
  ∀ e : ℝ, 0 < e → ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop,
    ∑ j ∈ (Finset.Icc 1 N).filter (fun j => D.j₀ ≤ j),
      hitE ρ (fun N j => H j ∩ Ret N j) v hv κ' N j {q | Φ N j q ∉ Bad ∧
        ¬ (∃ q₁ ∈ T, ∃ q₂ ∈ Gd, ∃ u : ParX dq B g₀ c₀,
          I.G.pr q₁ = q.1 ∧ I.G.pr q₂ = tz j (Φ N j q) ∧
          ray (theta77 φ (PsiCL Dl lab q₁) (lc (lab (I.G.pr q₁)) (qcP Pf q₁))) =
            (dG u.g₁ (u.g₁_ne hg₀) : GPar (Fin dq → ℝ)) • θ₁ (wq v N j q) ∧
          ray (theta77 φ (PsiCL Dl lab q₂) (lc (lab (I.G.pr q₂)) (qcP Pf q₂))) =
            (dG u.g₂ (u.g₂_ne hg₀) : GPar (Fin dq → ℝ)) • θ₂ (wq v N j q) ∧
          (u.ξ.1, u.ξ.2.1, cutL Cι (ιQ (wq v N j q)) u.ξ.2.2) = xiOf O srcC ξ₂ N j q ∧
          dist (cd q₁) (cd q₂) + dist (relC (coordsN (Dl (lab (I.G.pr q₁))) q₁).1
            (coordsN (Dl (lab (I.G.pr q₂))) q₂).1) (dScale u.g₁ 1 u.ξ) + |u.cS - 1| ≤ e)} ≤
        ENNReal.ofReal (ε * N)

omit [T2Space X] [LocallyCompactSpace X] [BorelSpace X] [MulAction SL(2, ℝ) X]
  [MulAction {r : ℝ // 0 < r} X] in
/-- **Early visits, visits of small depth and pairs off the retained set cost vanishing averaged
mass** (tex 3411–3413 for `e^{-j}`, `e^{-m_j}`): the depths of the retained hits tend to infinity in
measure (`hlt`; Lemma 8.3, tex 3080–3081) -/
theorem sum_late {H : ℕ → Set (unitAreaLocus A)} {v : ℕ → ℕ → unitAreaLocus A → ℤ × 𝒜p}
    {Ret : ℕ → ℕ → Set (unitAreaLocus A)} (hv : ∀ N j, Measurable (v N j))
    (κ' : ℕ → ℕ → Kernel (ℤ × 𝒜p) D.𝒜) [∀ N j, IsMarkovKernel (κ' N j)] (hρ1 : ρ univ ≤ 1)
    (hRm : ∀ N j, MeasurableSet (Ret N j))
    (hlt : ∀ M : ℝ, ∀ ε : ℝ≥0∞, 0 < ε → ∃ J₀ : ℕ, ∀ N j, J₀ ≤ j →
      ρ (H j ∩ Ret N j ∩ {ω | ((v N j ω).1 : ℝ) < M}) ≤ ε) {e : ℝ} (he : 0 < e) {ε : ℝ}
    (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∑ j ∈ Finset.Icc 1 N, hitE ρ (fun N j => H j ∩ Ret N j) v hv κ' N j
      {q | ¬ (q.1 ∈ Ret N j ∧ Real.exp (-(j : ℝ)) ≤ e ∧ Real.exp (-((v N j q.1).1 : ℝ)) ≤ e)} ≤
        ENNReal.ofReal (2 * ε * N) := by
  set Bd : ℕ → ℕ → Set (unitAreaLocus A) := fun N j => {ω | ¬ (ω ∈ Ret N j ∧
    Real.exp (-(j : ℝ)) ≤ e ∧ Real.exp (-((v N j ω).1 : ℝ)) ≤ e)} with hBd
  have hBm : ∀ N j, MeasurableSet (Bd N j) := fun N j => by
    have h1 : Measurable fun ω => Real.exp (-((v N j ω).1 : ℝ)) :=
      Real.measurable_exp.comp (((measurable_from_top (f := fun z : ℤ => (z : ℝ))).comp
        (measurable_fst.comp (hv N j))).neg)
    exact ((hRm N j).inter ((MeasurableSet.const _).inter
      (measurableSet_le h1 measurable_const))).compl
  have hhit : ∀ N j, hitE ρ (fun N j => H j ∩ Ret N j) v hv κ' N j {q | ¬ (q.1 ∈ Ret N j ∧
      Real.exp (-(j : ℝ)) ≤ e ∧ Real.exp (-((v N j q.1).1 : ℝ)) ≤ e)} =
        ρ (Bd N j ∩ (H j ∩ Ret N j)) := fun N j => by
    have h1 : (hitE ρ (fun N j => H j ∩ Ret N j) v hv κ' N j).fst = ρ.restrict (H j ∩ Ret N j) :=
      Measure.fst_compProd _ _
    rw [← Measure.restrict_apply (hBm N j), ← h1, Measure.fst_apply (hBm N j)]
    rfl
  obtain ⟨J₀, hJ₀⟩ := hlt (-Real.log e) (ENNReal.ofReal ε) (ENNReal.ofReal_pos.2 hε)
  obtain ⟨J₁, hJ₁⟩ := exists_nat_ge (-Real.log e)
  have hsum := Sat13Com.sum_le_of_late (f := fun j => ⨆ N, ρ (Bd N j ∩ (H j ∩ Ret N j)))
    (fun j => iSup_le fun N => (measure_mono (subset_univ _)).trans hρ1)
    (ENNReal.ofReal_pos.2 hε).ne' (j₁ := max J₀ J₁) fun j hj => iSup_le fun N => by
      refine (measure_mono ?_).trans (hJ₀ N j ((le_max_left _ _).trans hj))
      rintro ω ⟨h1, h2⟩
      refine ⟨h2, ?_⟩
      by_contra h3
      refine h1 ⟨h2.2, ?_, ?_⟩
      · rw [← Real.exp_log he]
        have h4 : (J₁ : ℝ) ≤ j := by exact_mod_cast (le_max_right _ _).trans hj
        exact Real.exp_le_exp.2 (by linarith)
      · rw [← Real.exp_log he]
        have h4 : -Real.log e ≤ ((v N j ω).1 : ℝ) := le_of_not_gt h3
        exact Real.exp_le_exp.2 (by linarith)
  filter_upwards [hsum] with N hN
  refine (Finset.sum_le_sum fun j _ => ?_).trans (hN.trans ?_)
  · rw [hhit]
    exact le_iSup (fun N => ρ (Bd N j ∩ (H j ∩ Ret N j))) N
  · rw [mul_assoc, ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_mul hε.le,
      ENNReal.ofReal_natCast, ENNReal.ofReal_ofNat]
    exact le_of_eq (by ring)

/-- **The terminal pairs of one patch from the vanishing errors**: the compact family is the set `T`
itself (tex 3359–3364) -/
theorem termPairs_of_mass {Pf : I.G.Mt → Matrix (Fin I.G.V.dV) (Fin I.G.V.dV) ℝ}
    {Dl : Measure (unitAreaLocus A) → I.CoordData dw dq}
    {lab : unitAreaLocus A → Measure (unitAreaLocus A)} {φ : (Fin (dw + 1) → ℝ) → ℝ≥0∞}
    {lc : Measure (unitAreaLocus A) → I.G.Cmp × (Fin I.G.V.dV → ℝ) → Measure I.G.Mt}
    {Cok Gok : Set I.G.Mt} {Λ : Type} [MetricSpace Λ] {cd : I.G.Mt → Λ} {T Gd : Set I.G.Mt}
    {tz : ℕ → D.𝒜 × D.Xs → unitAreaLocus A} {rT : ℝ} {Bad : Set (D.𝒜 × D.Xs)}
    {O : TestObj D} {srcC : ℕ → unitAreaLocus A → Fin O.k → ℝ}
    {H : ℕ → Set (unitAreaLocus A)} {v : ℕ → ℕ → unitAreaLocus A → ℤ × 𝒜p}
    {Φ : ℕ → ℕ → unitAreaLocus A × D.𝒜 → D.𝒜 × D.Xs}
    {Ret : ℕ → ℕ → Set (unitAreaLocus A)} {hv : ∀ N j, Measurable (v N j)}
    {κ' : ℕ → ℕ → Kernel (ℤ × 𝒜p) D.𝒜}
    {ιQ : (ℤ × 𝒜p) × D.𝒜 → (Fin dq → ℝ) →L[ℝ] (Fin O.n → ℝ)}
    {ξ₂ : ℕ → ℕ → unitAreaLocus A × D.𝒜 → ℝ}
    (hTc : IsCompact T) (hok : ∀ q ∈ T, q ∈ Cok) (hcd : ContinuousOn cd T)
    (hcdl : ∀ q ∈ T, ∀ q' ∈ T, cd q = cd q' →
      lab (I.G.pr q') = lab (I.G.pr q) ∧ qcP Pf q' = qcP Pf q)
    (hcr : ContinuousOn (fun q => (coordsN (Dl (lab (I.G.pr q))) q).1) T)
    (hGc : IsCompact Gd) (hGT : Gd ⊆ T) (hGok : ∀ q ∈ Gd, q ∈ Gok) (hG0 : Gd.Nonempty)
    (hne : ∀ q ∈ T, theta77 φ (PsiCL Dl lab q) (lc (lab (I.G.pr q)) (qcP Pf q)) ≠ 0)
    (hcont : ∀ f : C_c(ℝ × ℝ × (Fin dq → ℝ), ℝ), ContinuousOn (fun q => ∫ x, f x
      ∂(theta77 φ (PsiCL Dl lab q) (lc (lab (I.G.pr q)) (qcP Pf q)))) T)
    (hκ : ∀ N j, IsMarkovKernel (κ' N j)) (hρ1 : ρ univ ≤ 1)
    (hRm : ∀ N j, MeasurableSet (Ret N j))
    (hlt : ∀ M : ℝ, ∀ ε : ℝ≥0∞, 0 < ε → ∃ J₀ : ℕ, ∀ N j, J₀ ≤ j →
      ρ (H j ∩ Ret N j ∩ {ω | ((v N j ω).1 : ℝ) < M}) ≤ ε)
    (hm : PairMass Pf Dl lab φ lc cd T Gd tz Bad O srcC H v Φ Ret hv κ' ιQ ξ₂) :
    Nonempty (TermPairs Pf Dl lab φ lc Cok Gok tz rT Bad O srcC H v Φ Ret hv κ' ιQ ξ₂) := by
  classical
  have : PolishSpace I.G.Mt := Labels.polishSpace_of_locallyCompact _
  let _ : MetricSpace I.G.Mt := TopologicalSpace.metrizableSpaceMetric _
  obtain ⟨B, g₀, c₀, Cι, hg₀, hB, hg₀1, hc₀, hc₀1, hCι, θ₁, θ₂, hmass⟩ := hm
  obtain ⟨p₀, hp₀⟩ := hG0
  have hband : ∀ {t : ℝ}, 0 < t → t ≤ 1 → (1 : ℝ) ∈ scalarBand t := fun ht h1 => by
    have h2 := (one_le_inv₀ ht).2 h1
    exact ⟨by rw [mem_ofPred_eq, abs_one]; exact h1, by linarith, h2⟩
  let u₀ : ParX dq B g₀ c₀ := ⟨(0, 1, 1, 1), Metric.mem_closedBall_self hB, hband hg₀ hg₀1,
    hband hg₀ hg₀1, hband hc₀ hc₀1⟩
  refine ⟨{
    Tc := T
    mT := inferInstance
    cT := isCompact_iff_compactSpace.1 hTc
    c := Subtype.val
    hok := fun t => hok t.1 t.2
    Λ := Λ
    cd := fun t => cd t.1
    hcd := hcd.domRestrict
    hcdl := fun t t' h => hcdl t.1 t.2 t'.1 t'.2 h
    hcr := hcr.domRestrict
    Gd := Subtype.val ⁻¹' Gd
    hGd := hGc.isClosed.preimage continuous_subtypeVal
    hgood := fun t ht => hGok t.1 ht
    hne := fun t => hne t.1 t.2
    hcont := fun f => (hcont f).domRestrict
    B := B
    g₀ := g₀
    c₀ := c₀
    hg₀ := hg₀
    hg₀1 := hg₀1
    hc₀ := hc₀
    x₀ := (⟨p₀, hGT hp₀⟩, ⟨p₀, hGT hp₀⟩, u₀)
    hx₀ := hp₀
    θ₁ := θ₁
    θ₂ := θ₂
    Cι := Cι
    hCι := hCι
    Nl := fun _ _ => ∅
    hNl := fun _ _ => measure_empty
    hmass := ?_ }⟩
  intro e he ε hε
  have hlate := sum_late hv κ' hρ1 hRm hlt he (half_pos (half_pos hε))
  filter_upwards [hmass e he (ε / 2) (half_pos hε), hlate] with N hN hN2
  set Lt : ℕ → Set (unitAreaLocus A × D.𝒜) := fun j => {q | ¬ (q.1 ∈ Ret N j ∧
    Real.exp (-(j : ℝ)) ≤ e ∧ Real.exp (-((v N j q.1).1 : ℝ)) ≤ e)} with hLt
  set Ps : ℕ → Set (unitAreaLocus A × D.𝒜) := fun j => {q | Φ N j q ∉ Bad ∧
        ¬ (∃ q₁ ∈ T, ∃ q₂ ∈ Gd, ∃ u : ParX dq B g₀ c₀,
          I.G.pr q₁ = q.1 ∧ I.G.pr q₂ = tz j (Φ N j q) ∧
          ray (theta77 φ (PsiCL Dl lab q₁) (lc (lab (I.G.pr q₁)) (qcP Pf q₁))) =
            (dG u.g₁ (u.g₁_ne hg₀) : GPar (Fin dq → ℝ)) • θ₁ (wq v N j q) ∧
          ray (theta77 φ (PsiCL Dl lab q₂) (lc (lab (I.G.pr q₂)) (qcP Pf q₂))) =
            (dG u.g₂ (u.g₂_ne hg₀) : GPar (Fin dq → ℝ)) • θ₂ (wq v N j q) ∧
          (u.ξ.1, u.ξ.2.1, cutL Cι (ιQ (wq v N j q)) u.ξ.2.2) = xiOf O srcC ξ₂ N j q ∧
          dist (cd q₁) (cd q₂) + dist (relC (coordsN (Dl (lab (I.G.pr q₁))) q₁).1
            (coordsN (Dl (lab (I.G.pr q₂))) q₂).1) (dScale u.g₁ 1 u.ξ) + |u.cS - 1| ≤ e)} with hPs
  refine (Finset.sum_le_sum fun j _ => ((measure_mono (t := Ps j ∪ Lt j) ?_).trans
    (measure_union_le _ _))).trans ?_
  · rintro q ⟨hq1, hq2⟩
    by_cases hq3 : q ∈ Lt j
    · exact Or.inr hq3
    · refine Or.inl ⟨hq1, fun h => hq2 ?_⟩
      obtain ⟨h1, h2, h3⟩ := not_not.1 hq3
      obtain ⟨q₁, hq₁, q₂, hq₂, u, a1, a2, a3, a4, a5, a6⟩ := h
      exact ⟨h1, h2, h3, (⟨q₁, hq₁⟩, ⟨q₂, hGT hq₂⟩, u), a1, a2, hq₂, a3, a4, a5, a6⟩
  · rw [Finset.sum_add_distrib]
    refine (add_le_add hN ((Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)).trans
      hN2)).trans ?_
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by linarith)

end One

section Stage

/-- **The compact sets of terminal centres of a stage** (D; tex 3359–3364; they exist,
`Sat16Disc.exists_inner_rays`): `R n` compact pieces that exhaust the cover, `T n ⊆ R n` compact, of
genuine centres with nonzero rays and labels that are probability measures, with continuous codes
(`cenCode`), coordinates and rays; growth levels `Gr J` such that every lift in `R n`, `n ≥ J`, of a
point of `Gr J` lies in `T n`. -/
def InnerFam (I7 : Sec7Inputs I.G) (GD : GeomData I)
    (Pc : CaseParam.PCoord I (Measure (unitAreaLocus A)) dw dq)
    {Pf : I.G.Mt → Matrix (Fin I.G.V.dV) (Fin I.G.V.dV) ℝ} (hPm : Measurable Pf)
    (lab : unitAreaLocus A → Measure (unitAreaLocus A)) (ρ : Measure (unitAreaLocus A))
    (R T : ℕ → Set I.G.Mt) (Gr : ℕ → Set (unitAreaLocus A)) : Prop :=
  haveI := countablyGenerated_idx GD; haveI := measurableEq_idx GD
  ((∀ n, IsCompact (R n)) ∧ Monotone R ∧ (∀ C, IsCompact C → ∃ n, C ⊆ R n) ∧
    (∀ n, IsCompact (T n)) ∧
    (∀ n, ∀ q ∈ T n, q ∈ cenSet Pc Pf lab (bump (dw + 1)) (lcJ I I7 (measurable_qcP hPm)) ∧
      NFrame (Pc.D (lab (I.G.pr q))) q ∧ IsProbabilityMeasure (lab (I.G.pr q)))) ∧
  ((∀ n, ContinuousOn (cenCode I GD Pf lab) (T n)) ∧
    (∀ n, ContinuousOn (fun q => (coordsN (Pc.D (lab (I.G.pr q))) q).1) (T n)) ∧
    (∀ n, ∀ f : C_c(ℝ × ℝ × (Fin dq → ℝ), ℝ), ContinuousOn (fun q => ∫ x, f x
      ∂(theta77 (bump (dw + 1)) (PsiCL Pc.D lab q)
        (lcJ I I7 (measurable_qcP hPm) (lab (I.G.pr q)) (qcP Pf q)))) (T n))) ∧
  (∀ J, MeasurableSet (Gr J)) ∧ Monotone Gr ∧ (∀ᵐ x ∂ρ, x ∈ ⋃ J, Gr J) ∧
  ∀ J n, J ≤ n → ∀ q ∈ R n, I.G.pr q ∈ Gr J → q ∈ T n

/-- **Data for the terminal pairs of a discrete stage, with loss at most `εR`** (tex 3366–3413):
finitely many Borel functions `fx` of the terminal centre, to be continuous on the compact sets
(tex 3360: "flags, kernel frames and quotient representatives"), growth levels `Gr₀` of the prover
and a first late visit; then, for the compact sets `T n` of the inner regularity with growth levels
`Gr J ⊆ Gr₀ J`, at every late start and level, for all large `n`, every compact part `Gd` of `T n`
and every set `Bad₁` of loss at most `3 εR / 4` outside which the marked terminal centre lies in
`Gd`: a set `Bad ⊇ Bad₁` of averaged loss at most `εR`, and for every patch the vanishing of the
errors (`PairMass`). -/
def PairAll (GD : GeomData I)
    {Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)}
    {p : ℕ} (P : PlaqueAtlas I.G Wf p) (ν : Measure (unitAreaLocus A))
    [IsFiniteMeasure ν] (hνM : ν (μ.support)ᶜ = 0)
    (hνC : ∀ᵐ x ∂ν, ∀ q : I.G.Mt, I.G.pr q = x → I.G.comp q ∈ I.G.completeC)
    (lab : unitAreaLocus A → Measure (unitAreaLocus A))
    (S : Set (Measure (unitAreaLocus A))) [Fact (ν (lab ⁻¹' S) ≠ 0)]
    {W : ℕ → unitAreaLocus A → ℝ} (K : DiscreteConstants)
    (lamI γ : ℝ) (h : ℕ)
    (Pc : CaseParam.PCoord I (Measure (unitAreaLocus A)) dw dq) (εI C₁ lamB : ℝ)
    (Kc : Set ((ℕ × P.𝒜) × (Fin p → ℝ)))
    {Bst : ℝ} {C : CodeIn P} (CI : ChartRestIn P (stageMeas ν lab S) W Bst C)
    (hd : K.d = I.G.V.dV)
    (I7 : Sec7Inputs I.G) {Ln : Sat8Depth.FlatLineIn (unitAreaLocus A) (ℕ × P.𝒜) I.G.V.N}
    {hod : ℕ → unitAreaLocus A → ℝ} (hWD : Sat8Depth.FlatDepth Ln hod W)
    (hLnl : ∀ j, ∀ x ∈ Ln.H j, Ln.lbl j x = (PlaqueAtlasT.earlyPt P j x).1)
    {FI : FlatInputs I.G} {rF : ℕ} {Fg : Cover.FlatBundle FI 0 → Cover.FlatBundle.bSub FI rF}
    {Fk : Cover.FlatBundle FI 0 → Cover.FlatBundle.bSub FI (rF + 1)}
    (DL : Sat8Depth.FlagLabelIn I FI Fg Fk P Kc)
    {Pf : I.G.Mt → Matrix (Fin I.G.V.dV) (Fin I.G.V.dV) ℝ} (hPm : Measurable Pf)
    (Fm : PatchFam P ν hνM hνC lab S CI Kc hWD hLnl)
    (Gs : {s : Set (unitAreaLocus A) // MeasurableSet s}) (εR : ℝ≥0∞) : Prop :=
  haveI := countablyGenerated_idx GD; haveI := measurableEq_idx GD
  ∃ (k : ℕ) (fx : I.G.Mt → Fin k → ℝ), Measurable fx ∧
  ∃ (Gr₀ : ℕ → Set (unitAreaLocus A)) (jl₀ : ℕ), (∀ J, MeasurableSet (Gr₀ J)) ∧ Monotone Gr₀ ∧
    (∀ᵐ ω ∂(stageMeas ν lab S), ω ∈ ⋃ J, Gr₀ J) ∧
    ∀ (R T : ℕ → Set I.G.Mt) (Gr : ℕ → Set (unitAreaLocus A)),
      InnerFam I7 GD Pc hPm lab (stageMeas ν lab S) R T Gr → (∀ n, ContinuousOn fx (T n)) →
      (∀ J, Gr J ⊆ Gr₀ J) →
    ∀ jl : ℕ, jl₀ ≤ jl → ∀ J : ℕ, ∃ n₀, ∀ n, n₀ ≤ n → ∀ Gd ⊆ T n, IsCompact Gd →
    ∀ Bad₁ : Set ((ℕ × P.𝒜) × (Fin p → ℝ)), MeasurableSet Bad₁ →
      (∀ j, (stageMeas ν lab S).map ((stageCR P ν hνM hνC lab S CI.toV2).ι j) Bad₁ ≤
        εR / 2 + εR / 4) →
      (∀ y, y ∉ Bad₁ → I.G.sec (PlaqueAtlasT.toZero P y.1.1 y) ∈ Gd) →
    ∃ Bad : Set ((ℕ × P.𝒜) × (Fin p → ℝ)), Bad₁ ⊆ Bad ∧ MeasurableSet Bad ∧
      (∀ᶠ N : ℕ in Filter.atTop, ∑ j ∈ Finset.Icc 1 N,
        (stageMeas ν lab S).map ((stageCR P ν hνM hνC lab S CI.toV2).ι j) Bad ≤
          N * εR) ∧
    ∀ (i : Fin (stageMsg ν hνM hνC lab S CI Fm.L).Kp),
      PairMass Pf Pc.D lab (GeomCoords.bump (dw + 1)) (lcJ I I7 (measurable_qcP hPm))
        (cenCode I GD Pf lab) (T n) Gd (PlaqueAtlasT.toZero P) Bad
        (objD DL (stageMeas_ac ν hνM) (ae_stageMeas_of_ae ν hνC) CI.toV2) (srcCone I.G P)
        (fun j => patchHs ((stageMsg ν hνM hνC lab S CI Fm.L).ιp i)
          ((stageMsg ν hνM hνC lab S CI Fm.L).Hcp i) j)
        (patchV W Bst ((stageMsg ν hνM hνC lab S CI Fm.L).ιp i)
          ((stageMsg ν hνM hνC lab S CI Fm.L).Hcp i))
        ((stageMsg ν hνM hνC lab S CI Fm.L).Φp i)
        (fun N j => {ω | 0 < (stageCR P ν hνM hνC lab S CI.toV2).uOf
          (Kc ∩ StageLossV4.ChartsR.Kg (stageCR P ν hνM hνC lab S CI.toV2)
            (Gb7 I.G P hd K.KJ lamB γ lamI εI C₁ h jl) jl) (Gr J ∩ Gs.1) N j ω})
        (stageRow hνM hνC CI Fm.L hWD hLnl i (Fm.PR i)).measurable_patchV
        ((stageMsg ν hνM hνC lab S CI Fm.L).κp i)
        (fun d => Sat10Geom.qEmb I.G.V (labFrame I.G P ((Fm.PBI i).gl d.1.2))
          (Pc.D (C.lblR ((Fm.PBI i).gl d.1.2))).ιQ)
        (fun N j q => xi2 I FI Fg Fk P DL.ln
          (patchV W Bst ((stageMsg ν hνM hνC lab S CI Fm.L).ιp i)
            ((stageMsg ν hνM hνC lab S CI Fm.L).Hcp i) N j q.1).1 j q.1 q.2)

variable {GD : GeomData I} {Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)} {p : ℕ}
  {P : PlaqueAtlas I.G Wf p} {ν : Measure (unitAreaLocus A)} [IsFiniteMeasure ν]
  {hνM : ν (μ.support)ᶜ = 0}
  {hνC : ∀ᵐ x ∂ν, ∀ q : I.G.Mt, I.G.pr q = x → I.G.comp q ∈ I.G.completeC}
  {lab : unitAreaLocus A → Measure (unitAreaLocus A)}
  {S : Set (Measure (unitAreaLocus A))} [hF : Fact (ν (lab ⁻¹' S) ≠ 0)]
  {W : ℕ → unitAreaLocus A → ℝ} {K : DiscreteConstants} {lamI γ : ℝ} {h : ℕ}
  {Pc : CaseParam.PCoord I (Measure (unitAreaLocus A)) dw dq} {εI C₁ lamB : ℝ}
  {Kc : Set ((ℕ × P.𝒜) × (Fin p → ℝ))} {Bst : ℝ} {C : CodeIn P}
  {CI : ChartRestIn P (stageMeas ν lab S) W Bst C} {hd : K.d = I.G.V.dV} {I7 : Sec7Inputs I.G}
  {Ln : Sat8Depth.FlatLineIn (unitAreaLocus A) (ℕ × P.𝒜) I.G.V.N}
  {hod : ℕ → unitAreaLocus A → ℝ} {hWD : Sat8Depth.FlatDepth Ln hod W}
  {hLnl : ∀ j, ∀ x ∈ Ln.H j, Ln.lbl j x = (PlaqueAtlasT.earlyPt P j x).1}
  {FI : FlatInputs I.G} {rF : ℕ} {Fg : Cover.FlatBundle FI 0 → Cover.FlatBundle.bSub FI rF}
  {Fk : Cover.FlatBundle FI 0 → Cover.FlatBundle.bSub FI (rF + 1)}
  {DL : Sat8Depth.FlagLabelIn I FI Fg Fk P Kc}
  {Pf : I.G.Mt → Matrix (Fin I.G.V.dV) (Fin I.G.V.dV) ℝ} {hPm : Measurable Pf}
  {Fm : PatchFam P ν hνM hνC lab S CI Kc hWD hLnl}
  {Gs : {s : Set (unitAreaLocus A) // MeasurableSet s}} {εR : ℝ≥0∞}

set_option maxHeartbeats 1600000 in
/-- **The terminal pairs of a discrete stage from the vanishing of the errors** (tex 3353–3413): the
inner regularity of tex 3354–3364 is proved.  `hlt`: the depths of the retained visits tend to
infinity in measure (`Sat13Disc.exists_lateSet`). -/
theorem termAll_of_pairs (hg : ∀ᵐ x ∂ν, x ∈ I.G.good) (hL : LabelData ν lab)
    (hP : ∀ᵐ x ∂ν, IsProbabilityMeasure (lab x)) (hSm : MeasurableSet S) (hεR : 0 < εR)
    (hεR2 : εR ≤ 1 / 2) (hKc : MeasurableSet Kc)
    (hlt : ∀ M : ℝ, ∀ ε : ℝ≥0∞, 0 < ε → ∃ J₀ : ℕ, ∀ j, J₀ ≤ j → stageMeas ν lab S
      {ω | PlaqueAtlasT.earlyPt P j ω ∈ PlaqueAtlasT.hitReg P j ∧
        PlaqueAtlasT.earlyPt P j ω ∈ Kc ∧ W j ω < M} ≤ ε)
    (H : PairAll GD P ν hνM hνC lab S K lamI γ h Pc εI C₁ lamB Kc CI hd I7 hWD hLnl DL hPm Fm Gs
      εR) :
    TermAll GD P ν hνM hνC lab S K lamI γ h Pc.D εI C₁ lamB Kc CI hd I7 hWD hLnl DL hPm Fm Gs
      εR := by
  classical
  have := countablyGenerated_idx GD
  have := measurableEq_idx GD
  have := isProbabilityMeasure_stageMeas ν (lab := lab) (S := S) hF.out
  set ρ := stageMeas ν lab S with hρ
  obtain ⟨kx, fx, hfx, Gr₀, jl₀, g1, g2, g3, hH⟩ := H
  by_cases hgen : ∀ᵐ z ∂ν, lab z ∈ S → ∀ᵐ q ∂(I.G.lift (lab z)), Sat10Geom.CenterOK Pf Pc.D lab
      (GeomCoords.bump (dw + 1)) (lcJ I I7 (measurable_qcP hPm)) q
  swap
  · exact ⟨Gr₀, jl₀, g1, g2, g3, fun jl _ J Bad₀ _ _ r _ Gok _ hgen' _ => absurd hgen' hgen⟩
  have hNF : ∀ᵐ z ∂ν, lab z ∈ S → ∀ᵐ q ∂(I.G.lift (lab z)), NFrame (Pc.D (lab z)) q := by
    filter_upwards [hgen, hL.atom] with z h1 h2 hz
    filter_upwards [h1 hz, ae_lift_lab_eq I.G lab h2] with q a1 a2
    have a3 := a1.frame.1
    rwa [a2] at a3
  obtain ⟨R, T, Gr, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h12x⟩ := exists_inner_rays
    (φ := GeomCoords.bump (dw + 1)) Pc I7 GD hνM hg hL hP hSm hPm (measurable_bump _) hNF
    (measurableSet_cenSet Pc I7 GD hL.meas hPm (measurable_bump _))
    (ae_cenSet Pc I7 GD hPm hL hP hgen) ρ (fun _ hs => stageMeas_ac ν hs)
    (ae_stageMeas_lab_mem ν hL.meas hSm) hfx
  have hGm : ∀ J, MeasurableSet (Gr J ∩ Gr₀ J) := fun J => (h9 J).inter (g1 J)
  have hGmono : Monotone fun J => Gr J ∩ Gr₀ J := fun a b hab =>
    inter_subset_inter (h10 hab) (g2 hab)
  have hGae : ∀ᵐ x ∂ρ, x ∈ ⋃ J, (Gr J ∩ Gr₀ J) := by
    filter_upwards [h11, g3] with x hx hx'
    obtain ⟨a, ha⟩ := mem_iUnion.1 hx
    obtain ⟨b, hb⟩ := mem_iUnion.1 hx'
    exact mem_iUnion.2 ⟨max a b, h10 (le_max_left _ _) ha, g2 (le_max_right _ _) hb⟩
  have hGT : ∀ J n, J ≤ n → ∀ q ∈ R n, I.G.pr q ∈ Gr J ∩ Gr₀ J → q ∈ T n :=
    fun J n hJ q hq hx => h12 J n hJ q hq hx.1
  have hfam : InnerFam I7 GD Pc hPm lab ρ R T fun J => Gr J ∩ Gr₀ J :=
    ⟨⟨h1, h2, h3, h4, h5⟩, ⟨h6, h7, h8⟩, hGm, hGmono, hGae, hGT⟩
  refine ⟨fun J => Gr J ∩ Gr₀ J, jl₀, hGm, hGmono, hGae, ?_⟩
  intro jl hjl J Bad₀ hBad₀ hl r hr Gok hGok _ hGk
  obtain ⟨n₀, hn₀⟩ := hH R T _ hfam h12x (fun _ => inter_subset_right) jl hjl J
  -- the points with a visit outside `Bad₀`
  have hιm : ∀ j, Measurable (PlaqueAtlasT.earlyPt P j) := PlaqueAtlasT.measurable_earlyPt P
  have hHr : ∀ j, MeasurableSet (PlaqueAtlasT.earlyPt P j ⁻¹'
      (Bad₀ᶜ ∩ PlaqueAtlasT.hitReg P j)) := fun j =>
    hιm j (hBad₀.compl.inter (PlaqueAtlasT.measurableSet_hitReg P j))
  set E : Set (unitAreaLocus A) := ⋃ j, PlaqueAtlasT.earlyPt P j ⁻¹'
    (Bad₀ᶜ ∩ PlaqueAtlasT.hitReg P j) with hE
  have hEG : ∀ x ∈ E, I.G.sec x ∈ Gok := by
    intro x hx
    obtain ⟨j, hj, hjh⟩ := mem_iUnion.1 hx
    have h := hGk _ hj
    rwa [show (PlaqueAtlasT.earlyPt P j x).1.1 = j from rfl,
      PlaqueAtlasT.toZero_earlyPt P j x hjh] at h
  have hM : ∀ᵐ x ∂ρ, x ∈ μ.support := by
    have h0 : ρ (μ.support)ᶜ = 0 := stageMeas_ac ν hνM
    exact (measure_eq_zero_iff_ae_notMem.1 h0).mono fun x hx => not_not.1 hx
  have hε4 : εR / 4 ≠ 0 := by simp [hεR.ne']
  obtain ⟨n₁, hn₁⟩ := exists_inner_partner ρ hM h2 h3 h4 hGae hGT
    (MeasurableSet.iUnion hHr) hEG hε4
  obtain ⟨Gd, hGdT, hGdc, hGdl⟩ := hn₁ (max n₀ n₁) (le_max_right _ _)
  have hsec : Measurable fun y : (ℕ × P.𝒜) × (Fin p → ℝ) =>
      I.G.sec (PlaqueAtlasT.toZero P y.1.1 y) :=
    I.G.sec_meas.comp (Rel24.measurable_toZero_self P)
  set Bad₁ : Set ((ℕ × P.𝒜) × (Fin p → ℝ)) :=
    Bad₀ ∪ {y | I.G.sec (PlaqueAtlasT.toZero P y.1.1 y) ∉ Gd} with hBad₁
  have hBm : MeasurableSet Bad₁ := hBad₀.union (hsec hGdc.measurableSet.compl)
  have hloss : ∀ j, ρ.map (PlaqueAtlasT.earlyPt P j) Bad₁ ≤ εR / 2 + εR / 4 := by
    intro j
    have h0 : ρ (PlaqueAtlasT.earlyPt P j ⁻¹' (PlaqueAtlasT.hitReg P j)ᶜ) = 0 :=
      PlaqueAtlasT.earlyPt_mem_ae P ρ (stageMeas_ac ν hνM) (ae_stageMeas_of_ae ν hνC) j
    have hl' : ρ (PlaqueAtlasT.earlyPt P j ⁻¹' Bad₀) ≤ εR / 2 := by
      rw [← Measure.map_apply (hιm j) hBad₀]; exact hl j
    rw [Measure.map_apply (hιm j) hBm]
    calc ρ (PlaqueAtlasT.earlyPt P j ⁻¹' Bad₁)
        ≤ ρ ((PlaqueAtlasT.earlyPt P j ⁻¹' Bad₀ ∪
            PlaqueAtlasT.earlyPt P j ⁻¹' (PlaqueAtlasT.hitReg P j)ᶜ) ∪
              (E ∩ {x | I.G.sec x ∉ Gd})) := by
          refine measure_mono fun x hx => ?_
          by_cases a1 : PlaqueAtlasT.earlyPt P j x ∈ Bad₀
          · exact Or.inl (Or.inl a1)
          · by_cases a2 : PlaqueAtlasT.earlyPt P j x ∈ PlaqueAtlasT.hitReg P j
            · refine Or.inr ⟨mem_iUnion.2 ⟨j, a1, a2⟩, ?_⟩
              have a3 := hx.resolve_left a1
              rw [mem_ofPred_eq, show (PlaqueAtlasT.earlyPt P j x).1.1 = j from rfl,
                PlaqueAtlasT.toZero_earlyPt P j x a2] at a3
              exact a3
            · exact Or.inl (Or.inr a2)
      _ ≤ (εR / 2 + 0) + εR / 4 :=
          (measure_union_le _ _).trans (add_le_add ((measure_union_le _ _).trans
            (add_le_add hl' h0.le)) hGdl)
      _ = εR / 2 + εR / 4 := by rw [add_zero]
  have hbd : ∀ y, y ∉ Bad₁ → I.G.sec (PlaqueAtlasT.toZero P y.1.1 y) ∈ Gd := fun y hy => by
    by_contra hcon
    exact hy (Or.inr hcon)
  have hG0 : Gd.Nonempty := by
    by_contra hcon
    have h13 : Bad₁ = univ := eq_univ_of_forall fun y => by
      by_contra hy
      exact hcon ⟨_, hbd y hy⟩
    have h14 := hloss 0
    rw [h13, Measure.map_apply (hιm 0) MeasurableSet.univ, preimage_univ, measure_univ] at h14
    have h15 : εR / 2 + εR / 4 ≤ (1 / 2 : ℝ≥0∞) / 2 + (1 / 2) / 4 :=
      add_le_add (ENNReal.div_le_div_right hεR2 _) (ENNReal.div_le_div_right hεR2 _)
    have h16 : (1 / 2 : ℝ≥0∞) / 2 + (1 / 2) / 4 < 1 := by
      rw [← ENNReal.toReal_lt_toReal (by finiteness) (by finiteness),
        ENNReal.toReal_add (by finiteness) (by finiteness)]
      norm_num
    exact absurd (h14.trans h15) (not_le.2 h16)
  obtain ⟨Bad, b1, b2, b3, b4⟩ := hn₀ (max n₀ n₁) (le_max_left _ _) Gd
    (fun q hq => (hGdT hq).1) hGdc Bad₁ hBm hloss hbd
  refine ⟨Bad, subset_union_left.trans b1, b2, b3, fun i => ?_⟩
  have hκ : ∀ N j, IsMarkovKernel ((stageMsg ν hνM hνC lab S CI Fm.L).κp i N j) := fun N j =>
    inferInstance
  refine termPairs_of_mass (h4 _) (fun q hq => (h5 _ q hq).1.1) (h6 _)
    (fun q hq q' hq' he => eq_of_cenCode GD (h5 _ q hq).2.2 (h5 _ q' hq').2.2 he) (h7 _) hGdc
    (fun q hq => (hGdT hq).1) (fun q hq => (hGdT hq).2) hG0 (fun q hq => (h5 _ q hq).1.2)
    (h8 _) hκ measure_univ.le (fun N j => measurableSet_lt measurable_const
      (ChartsR.measurable_uOf _ (hKc.inter (StageLossV4.ChartsR.measurableSet_Kg
        (stageCR P ν hνM hνC lab S CI.toV2) (mGb7 I.G P hd K.KJ lamB γ lamI εI C₁ h jl) jl))
          ((hGm J).inter Gs.2) N j)) ?_ (b4 i)
  intro M ε hε
  obtain ⟨J₀, hJ₀⟩ := hlt (M + 2) ε hε
  refine ⟨J₀, fun N j hj => (measure_mono ?_).trans (hJ₀ j hj)⟩
  rintro ω ⟨⟨-, hω⟩, hm⟩
  refine ⟨ChartsR.mem_Hs_of_uOf_pos (stageCR P ν hνM hνC lab S CI.toV2) (N := N) hω,
    mem_of_uOf_pos (D := stageCR P ν hνM hνC lab S CI.toV2) N hω, ?_⟩
  have h17 := (StratumSkel.mjOf_spec W Bst (patchHs ((stageMsg ν hνM hνC lab S CI Fm.L).ιp i)
    ((stageMsg ν hνM hνC lab S CI Fm.L).Hcp i)) N j ω).2
  have h18 : (StratumSkel.mjOf W Bst (patchHs ((stageMsg ν hνM hνC lab S CI Fm.L).ιp i)
    ((stageMsg ν hνM hνC lab S CI Fm.L).Hcp i)) N j ω : ℝ) < M := hm
  linarith

end Stage

end Sat16Disc
end RationalBilliards
