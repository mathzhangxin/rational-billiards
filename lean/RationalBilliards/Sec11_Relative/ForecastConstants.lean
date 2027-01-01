/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec11_Relative.PartnerIsMatched
import RationalBilliards.Sec11_Relative.PairGeometryRankOne
import RationalBilliards.Sec11_Relative.PencilAtVisits

/-!
# The constants of Lemmas 11.5, 11.6 on the patches, chosen in the order of the paper

Paper, tex 4697, 4732-4753, 4804-4840, 4854, 4861, 4869-4870, 4890-4957.
-/

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology
namespace RationalBilliards
namespace Sat15Rel

open Dynamics Moduli Thm18 StratumCharts StageChartsV2 StageCodingV3 StageIncV3 StageGraphObjs
  StageGoodBlocks StageDiscV7 DiscreteAssembly StageMixedV7 LabelMeas StageTestsV4 RelLists76
open StageRelV6 StageRelV7 StratumRel RelForecastTests MixedCase RelPins StageMixRelV9
  RelCocyclePin CocyclePinS Pencils115 RelFlat RelPrefix58
open MixRel22 (lwP)
open Sat7Rel Sat10Rel Sat14Rel Sat11Rel
open Sat6RelStage (ev_tail mul_ofReal_le)

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)} {𝔐 : SurfaceModel g κ A}

/-! ## 1. The thresholds of Lemma 11.5, with the slack of the prefix bounded -/

/-- the thresholds exist, with the bound `ε_P ≤ ε / 2` of the slack of the prefix ("reducing the
two slacks first", tex 4732-4733) -/
theorem exists_thresholds_le {G : Cover (g := g) (κ := κ) μ} {ρ : Measure (unitAreaLocus A)}
    {Good : Measure (unitAreaLocus A) → Prop} {Λn : ℝ}
    (HA : RelTailsUp G.relCocycle Good Λn) (HU : ShearTailU G ρ) {nP : ℕ}
    {PS : unitAreaLocus A → Matrix (Fin (G.V.N - 2)) (Fin nP) ℝ} {χ : ℝ}
    (HS : RelPrefixTail G PS ρ χ) {lam ε C₁ Cθ Mt : ℝ} (hχ : lam = -χ) (hε : 0 < ε)
    (hC₁ : 0 < C₁) (hMt : 0 ≤ Mt) {L : ℕ} (hL : 1 ≤ L) {Cd εA εU εS : ℝ≥0∞} (hCd : Cd ≠ ⊤)
    (hA : 0 < εA) (hU : 0 < εU) (hS' : 0 < εS) (i k : ℕ) :
    ∃ (εs εP TU : ℝ) (hεs : 0 < εs) (hεP : 0 < εP), εP ≤ ε / 2 ∧ 1 ≤ TU ∧
      Cd * ENNReal.ofReal (HU.bd TU) ≤ εU ∧
      ∀ᶠ mm : ℕ in atTop, ∃ thrA thrU : ℝ, 0 ≤ thrA ∧ 0 ≤ thrU ∧
        thrA * thrU ≤ C₁ * Real.exp ((Λn + ε) * (L * mm)) ∧
        ((k.choose i : ℕ) : ℝ) ^ 2 * Real.exp (((L * mm : ℕ) : ℝ) * (Λn + εs)) ≤ thrA ∧
        Cd * ENNReal.ofReal (tailA HA hεs (L * mm) i) ≤ εA ∧
        2 ^ k * ((k.factorial : ℝ) * TU ^ k) ≤ thrU ∧
        Cθ * Real.exp ((χ + εP) * ((L * mm : ℕ) : ℝ)) ≤ Real.exp (-(lam - ε) * (L * mm)) ∧
        Cd * ENNReal.ofReal (tailS HS hMt hεP (L * mm)) ≤ εS := by
  have he2 : 0 < ε / 2 := by linarith
  obtain ⟨δU, hδU, hU'⟩ := mul_ofReal_le hCd hU
  obtain ⟨δA, hδA, hA'⟩ := mul_ofReal_le hCd hA
  obtain ⟨δS, hδS, hS''⟩ := mul_ofReal_le hCd hS'
  -- the level of the start shear
  obtain ⟨TU, hTU1, hTU⟩ : ∃ TU : ℝ, 1 ≤ TU ∧ HU.bd TU ≤ δU := by
    have hc := HU.choose_spec.choose_spec.1
    have h1 : Tendsto (fun T : ℝ => HU.choose * T ^ (-HU.choose_spec.choose)) atTop
        (𝓝 (HU.choose * 0)) := (tendsto_rpow_neg_atTop hc).const_mul _
    rw [mul_zero] at h1
    obtain ⟨T, h2, h3⟩ := ((h1.eventually (gt_mem_nhds hδU)).and (eventually_ge_atTop 1)).exists
    exact ⟨T, h3, h2.le⟩
  refine ⟨ε / 2, ε / 2, TU, he2, he2, le_rfl, hTU1, hU' _ hTU, ?_⟩
  set B : ℝ := ((k.choose i : ℕ) : ℝ) ^ 2 with hB
  set U : ℝ := 2 ^ k * ((k.factorial : ℝ) * TU ^ k) with hUdef
  have hB0 : 0 ≤ B := by positivity
  have hU0 : 0 ≤ U := by positivity
  -- the forward tails
  have evA : ∀ᶠ mm : ℕ in atTop, tailA HA he2 (L * mm) i ≤ δA := by
    have h : ∀ b ∈ Finset.range (i + 1), ∀ᶠ mm : ℕ in atTop,
        (if hb : b ≤ (G.V.N - 2) + G.V.r then
          max (HA b hb (ε / 2) he2).choose 0 *
            Real.exp (-(HA b hb (ε / 2) he2).choose_spec.choose * ((L * mm : ℕ) : ℝ)) else 0) ≤
          δA / (i + 1) := by
      intro b _
      have hp : 0 < δA / (i + 1) := by positivity
      by_cases hb : b ≤ (G.V.N - 2) + G.V.r
      · simp only [hb, dite_true]
        exact (ev_tail (HA b hb (ε / 2) he2).choose_spec.choose_spec.1 hL hp).mono
          fun _ h => h.le
      · simp only [hb, dite_false]
        exact Eventually.of_forall fun _ => hp.le
    filter_upwards [(Finset.eventually_all _).2 h] with mm hmm
    unfold tailA
    refine (Finset.sum_le_sum fun b hb => hmm b hb).trans ?_
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    push_cast
    rw [mul_div_cancel₀]
    positivity
  have evS : ∀ᶠ mm : ℕ in atTop, tailS HS hMt he2 (L * mm) ≤ δS :=
    (ev_tail (HS.2 Mt hMt (ε / 2) he2).choose_spec.choose_spec.1 hL hδS).mono fun _ h => h.le
  have ev1 := ev_tail (C := B * U) he2 hL hC₁
  have ev2 := ev_tail (C := Cθ) he2 hL one_pos
  filter_upwards [evA, evS, ev1, ev2] with mm h1 h2 h3 h4
  set R : ℝ := ((L * mm : ℕ) : ℝ) with hR
  have hRe : (L : ℝ) * mm = R := by rw [hR]; push_cast; ring
  refine ⟨B * Real.exp (R * (Λn + ε / 2)), U, by positivity, hU0, ?_, le_rfl, hA' _ h1, le_rfl,
    ?_, hS'' _ h2⟩
  · rw [hRe]
    have e : Real.exp (R * (Λn + ε / 2)) =
        Real.exp (-(ε / 2) * R) * Real.exp ((Λn + ε) * R) := by
      rw [← Real.exp_add]; congr 1; ring
    calc B * Real.exp (R * (Λn + ε / 2)) * U
        = (B * U * Real.exp (-(ε / 2) * R)) * Real.exp ((Λn + ε) * R) := by rw [e]; ring
      _ ≤ C₁ * Real.exp ((Λn + ε) * R) := mul_le_mul_of_nonneg_right h3.le (Real.exp_pos _).le
  · rw [hRe, hχ]
    have e : Real.exp ((χ + ε / 2) * R) =
        Real.exp (-(ε / 2) * R) * Real.exp (-(-χ - ε) * R) := by
      rw [← Real.exp_add]; congr 1; ring
    calc Cθ * Real.exp ((χ + ε / 2) * R)
        = (Cθ * Real.exp (-(ε / 2) * R)) * Real.exp (-(-χ - ε) * R) := by rw [e]; ring
      _ ≤ 1 * Real.exp (-(-χ - ε) * R) := mul_le_mul_of_nonneg_right h4.le (Real.exp_pos _).le
      _ = _ := one_mul _

/-! ## 2. The centers and the splitting of the visits -/

section Visit

variable {G : Cover (g := g) (κ := κ) μ} {RW : RelWalk G} {BL : BaseLaw RW}
    {d : ℕ} {Λn Dl δ : ℝ} {L mm : ℕ} {HL : L114 RW Λn}
    {HA : RelTailsUp G.relCocycle (backwardClass BL.ρ) Λn} {HU : ShearTailU G BL.ρ} {nP : ℕ}
    {PS : unitAreaLocus A → Matrix (Fin (G.V.N - 2)) (Fin nP) ℝ} {hr : 1 ≤ G.V.r}
    {hnP : nP = (G.V.N - 2) / 2} {hPSm : Measurable PS}
    {hPSi : ∀ x, Function.Injective (PS x).mulVec} {VP : Sat8Rel.VisitPrem RW BL PS}

/-- **the center over a good point**, as a measurable map (tex 4869-4870) -/
theorem exists_ctr (V : VisitFree RW BL d Λn Dl δ L mm HL HA HU PS hr hnP hPSm hPSi VP)
    (hne : G.good.Nonempty) (N j : ℕ) :
    ∃ f : unitAreaLocus A → (V.EX N j).toA.toInS.C.B.Z, Measurable f ∧
      ∀ x ∈ G.good, (V.EX N j).toA.toInS.pz (f x) = x := by
  classical
  rw [V.EX_eq]
  obtain ⟨x₀, h₀⟩ := hne
  refine ⟨fun x => if h : x ∈ G.good then (⟨x, h⟩ : Sat8Rel.Zg G) else ⟨x₀, h₀⟩, ?_, ?_⟩
  · exact Measurable.dite (f := fun x : G.good => (⟨x.1, x.2⟩ : Sat8Rel.Zg G))
      (g := fun _ => (⟨x₀, h₀⟩ : Sat8Rel.Zg G)) measurable_id measurable_const
      (Sheets717.measurableSet_good (G := G))
  · intro x hx
    show ((if h : x ∈ G.good then (⟨x, h⟩ : Sat8Rel.Zg G) else ⟨x₀, h₀⟩ : Sat8Rel.Zg G) :
      unitAreaLocus A) = x
    rw [dite_eq_left hx]

/-- the splitting of a visit is the paper's, with the terminal correction of the visit record -/
theorem exists_pinS (V : VisitFree RW BL d Λn Dl δ L mm HL HA HU PS hr hnP hPSm hPSi VP)
    (N j : ℕ) : ∃ Pn : PinS (V.EX N j).toA.toInS PS V.Mt, Pn.Hc = V.Hc ∧ Pn.Kc = V.Kc := by
  rw [V.EX_eq]
  exact ⟨{ eθ := Equiv.refl _, Hc := V.Hc, Kc := V.Kc, hcorr := V.hcorr
           hScpin := fun z θ => Sat9Rel.splitOp_mulVec G PS V.Hc V.Kc (V.Jv N j) (V.eV N j) z.1 θ },
    rfl, rfl⟩

theorem EX_Cθ (V : VisitFree RW BL d Λn Dl δ L mm HL HA HU PS hr hnP hPSm hPSi VP)
    (N j : ℕ) : (V.EX N j).toA.toInS.C.Cθ = V.Cθ N j := by rw [V.EX_eq]; rfl

theorem EX_thrA (V : VisitFree RW BL d Λn Dl δ L mm HL HA HU PS hr hnP hPSm hPSi VP)
    (N j : ℕ) : (V.EX N j).toA.toInS.C.thrA = V.thrA N j := by rw [V.EX_eq]; rfl

theorem EX_thrU (V : VisitFree RW BL d Λn Dl δ L mm HL HA HU PS hr hnP hPSm hPSi VP)
    (N j : ℕ) : (V.EX N j).toA.toInS.C.thrU = V.thrU N j := by rw [V.EX_eq]; rfl

end Visit

/-! ## 3. The retained rows from what holds at almost every pair -/

/-- **A measurable set of rows from a statement at almost every kept pair of the experiment**: a row
`(l, t)` is read back to the pair `(θ (l, t), l.2)` -/
theorem exists_rt {Y 𝒜 𝒜p T : Type} [MeasurableSpace Y] [MeasurableSpace 𝒜] [MeasurableSpace 𝒜p]
    [MeasurableSpace T] [MeasurableEq (((ℤ × 𝒜p) × 𝒜) × T)] (ρ : Measure Y) [SFinite ρ]
    (κ : Kernel Y 𝒜) [IsMarkovKernel κ] {lb : Y → ℤ × 𝒜p} (hlb : Measurable lb) {cu : Y → T}
    (hcu : Measurable cu) {θ : 𝒜p × T → Y} (hθm : Measurable θ)
    (hθ : ∀ᵐ ω ∂ρ, θ ((lb ω).2, cu ω) = ω) {Keep : Set (Y × 𝒜)} (hKeep : MeasurableSet Keep)
    (Good : Y → (ℤ × 𝒜p) × 𝒜 → T → Prop)
    (h : ∀ᵐ q ∂(ρ ⊗ₘ κ), q ∈ Keep → Good q.1 (lb q.1, q.2) (cu q.1)) :
    ∃ Rt : Set (((ℤ × 𝒜p) × 𝒜) × T), MeasurableSet Rt ∧
      (∀ l t, (l, t) ∈ Rt → Good (θ (l.1.2, t)) l t) ∧
      ∀ᵐ q ∂(ρ ⊗ₘ κ), q ∈ Keep → ((lb q.1, q.2), cu q.1) ∈ Rt := by
  set gm : ((ℤ × 𝒜p) × 𝒜) × T → Y × 𝒜 := fun x => (θ (x.1.1.2, x.2), x.1.2) with hgm
  set fm : Y × 𝒜 → ((ℤ × 𝒜p) × 𝒜) × T := fun q => ((lb q.1, q.2), cu q.1) with hfm
  have hgmm : Measurable gm :=
    (hθm.comp ((measurable_snd.comp (measurable_fst.comp measurable_fst)).prodMk
      measurable_snd)).prodMk (measurable_snd.comp measurable_fst)
  have hfmm : Measurable fm := ((hlb.comp measurable_fst).prodMk measurable_snd).prodMk
    (hcu.comp measurable_fst)
  set Nl := toMeasurable (ρ ⊗ₘ κ) {q | ¬ (q ∈ Keep → Good q.1 (lb q.1, q.2) (cu q.1))} with hNl
  refine ⟨gm ⁻¹' (Nlᶜ ∩ Keep) ∩ {x | fm (gm x) = x},
    (hgmm ((measurableSet_toMeasurable _ _).compl.inter hKeep)).inter
      (measurableSet_eq_fun (hfmm.comp hgmm) measurable_id), fun l t hx => ?_, ?_⟩
  · have h1 : gm (l, t) ∈ Keep → Good (gm (l, t)).1 (lb (gm (l, t)).1, (gm (l, t)).2)
        (cu (gm (l, t)).1) := by
      by_contra hn
      exact hx.1.1 (subset_toMeasurable _ _ hn)
    have h2 := h1 hx.1.2
    have h3 : fm (gm (l, t)) = (l, t) := hx.2
    have e1 : (lb (gm (l, t)).1, (gm (l, t)).2) = l := congrArg Prod.fst h3
    have e2 : cu (gm (l, t)).1 = t := congrArg Prod.snd h3
    rwa [e1, e2] at h2
  · have h1 : ∀ᵐ q ∂(ρ ⊗ₘ κ), q ∉ Nl := by
      refine measure_eq_zero_iff_ae_notMem.1 ?_
      rw [hNl, measure_toMeasurable]
      exact h
    filter_upwards [h1, ae_compProd_fst κ hθ] with q h2 h3 hk
    have h5 : gm (fm q) = q := Prod.ext h3 rfl
    exact ⟨by show gm (fm q) ∈ Nlᶜ ∩ Keep; rw [h5]; exact ⟨h2, hk⟩,
      by show fm (gm (fm q)) = fm q; rw [h5]⟩

/-! ## 4. Numbers -/

/-- a constant times a small positive number is small -/
lemma exists_mul_le (a : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ z₀ : ℝ, 0 < z₀ ∧ ∀ z, 0 ≤ z → z ≤ z₀ → a * z ≤ ε := by
  have h : 0 < |a| + 1 := by positivity
  refine ⟨ε / (|a| + 1), by positivity, fun z h0 hz => ?_⟩
  have h1 := (le_div_iff₀ h).1 hz
  nlinarith [mul_le_mul_of_nonneg_right (le_abs_self a) h0]

lemma exists_mul_ofReal_le {M u : ℝ≥0∞} (hM : M ≠ ⊤) (hu : 0 < u) (a : ℝ) :
    ∃ z₀ : ℝ, 0 < z₀ ∧ ∀ z, 0 ≤ z → z ≤ z₀ → M * ENNReal.ofReal (a * z) ≤ u := by
  obtain ⟨δ, hδ, h1⟩ := mul_ofReal_le hM hu
  obtain ⟨z₀, h2, h3⟩ := exists_mul_le a hδ
  exact ⟨z₀, h2, fun z h0 hz => h1 _ (h3 z h0 hz)⟩

lemma ev_exp_le {z₀ : ℝ} (h : 0 < z₀) : ∀ᶠ n : ℕ in atTop, Real.exp (-(n : ℝ)) ≤ z₀ :=
  ((Real.tendsto_exp_neg_atTop_nhds_zero.comp tendsto_natCast_atTop_atTop).eventually
    (gt_mem_nhds h)).mono fun _ h => h.le

/-- `max C₀ 1`: the bound of the rows, of the period charts and of the chords -/
noncomputable def cB (C₀ : ℝ) : ℝ := max C₀ 1

/-- the constant `C_G = 2 d²` of the graph maps -/
noncomputable def cG (d : ℕ) : ℝ := 2 * ((d : ℝ) * d)

/-- the slope of the projection to `Q` (tex 4747-4749, 4861) -/
noncomputable def cPi (C₀ Cl₀ : ℝ) : ℝ := cB C₀ * ((1 + max Cl₀ 0) * cB C₀)

/-- the projection to `Q` along `D ⊕ C_j` (tex 4783-4787) -/
noncomputable def cHr (C₀ CS₀ Cl₀ : ℝ) : ℝ :=
  cPi C₀ Cl₀ * (1 + cB C₀ * (max CS₀ 0 * cB C₀))

/-- the slope of the projection in rank one -/
noncomputable def cPi0 (C₀ w : ℝ) : ℝ := 1 + 2 * w * |cB C₀| * cB C₀

/-- the slope `κ_n` of the strip test -/
noncomputable def cKap (C₀ : ℝ) : ℝ := (2 * (cB C₀ * cB C₀))⁻¹

/-- **the bound of the displacement** `C_z` (tex 4783-4785), in both ranks -/
noncomputable def CzMin (k d : ℕ) (C₀ CS₀ Cl₀ w : ℝ) : ℝ :=
  max ((k : ℝ) * (cHr C₀ CS₀ Cl₀ * (cG d * cB C₀))) ((k : ℝ) * (cPi0 C₀ w * (cG d * cB C₀)))

lemma one_le_cB (C₀ : ℝ) : 1 ≤ cB C₀ := le_max_right _ _
lemma le_cB (C₀ : ℝ) : C₀ ≤ cB C₀ := le_max_left _ _
lemma cB_pos (C₀ : ℝ) : 0 < cB C₀ := one_pos.trans_le (one_le_cB C₀)
lemma cG_nonneg (d : ℕ) : 0 ≤ cG d := by unfold cG; positivity
lemma cPi_nonneg (C₀ Cl₀ : ℝ) : 0 ≤ cPi C₀ Cl₀ := by
  have h := cB_pos C₀; have h1 := le_max_right Cl₀ 0
  unfold cPi; positivity
lemma cPi0_pos (C₀ : ℝ) {w : ℝ} (hw : 0 ≤ w) : 0 < cPi0 C₀ w := by
  have h := cB_pos C₀
  unfold cPi0; positivity
lemma cKap_pos (C₀ : ℝ) : 0 < cKap C₀ := by have h := cB_pos C₀; unfold cKap; positivity
lemma cKap_le_one (C₀ : ℝ) : cKap C₀ ≤ 1 := by
  have h := one_le_cB C₀
  exact inv_le_one_of_one_le₀ (by nlinarith)
lemma cKap_mul (C₀ : ℝ) : cKap C₀ * (2 * (cB C₀ * cB C₀)) ≤ 1 := by
  have h := cB_pos C₀
  exact le_of_eq (inv_mul_cancel₀ (by positivity))

/-- **the strip test at late visits** (tex 4865-4874): the error `δ` of the pairing with the
partner's row is small, the strip keeps half its width -/
lemma exists_late_strip {κn ω τ D : ℝ} (hκ : 0 < κn) (hω : 0 ≤ ω) (hτ : 0 < τ) (hD : 0 ≤ D) :
    ∃ J : ℕ, ∀ j₀ : ℕ, J ≤ j₀ → κn * τ / 2 ≤ κn * (τ - D * Real.exp (-(j₀ : ℝ))) -
      ω * (D * Real.exp (-(j₀ : ℝ))) := by
  obtain ⟨z₀, h0, h1⟩ := exists_mul_le ((κn + ω) * D) (show 0 < κn * τ / 2 by positivity)
  obtain ⟨J, hJ⟩ := eventually_atTop.1 (ev_exp_le h0)
  refine ⟨J, fun j₀ hj => ?_⟩
  have h2 := h1 _ (Real.exp_pos _).le (hJ j₀ hj)
  nlinarith

/-! ## 5. What is asked of a row -/

/-- **The displacement of a retained row** (tex 4783-4788, 4799-4801, 4826-4830): `a` the plaque
label of the source, `a'` the one of the drawn partner, `p` the marked source, `x` its first row,
`(q, z) = par l t` the parameter of the row in the list model:
* `q = -log Ω(x, y')`;
* `z ∈ Q(η)`, in the compact parameter set, with the coordinates of the list model (`ParRow`);
* `z` is the component of `H x / d` along `Q` in the decomposition `V = D ⊕ C_j ⊕ Q`, `C_j` the
  image of the splitting `S^{[j]}` at the source (`splitV`; trivial in rank one) -/
def RowAsk (I : StratumInputs 𝔐 μ) (Fm : I.RelModelIn)
    {Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)} {p₁ : ℕ} (s : ℕ) {pc : ℕ}
    (P : PlaqueAtlas I.G Wf p₁) {K : DiscreteConstants} (hd : K.d = I.G.V.dV) {nP : ℕ}
    (PS : unitAreaLocus A → Matrix (Fin (I.G.V.N - 2)) (Fin nP) ℝ)
    (Hc : unitAreaLocus A → Matrix (Fin nP) (Fin nP) ℝ)
    (Kc : unitAreaLocus A → Matrix (Fin I.G.V.r) (Fin nP) ℝ) {Dat : Type} [MeasurableSpace Dat]
    (GM : GraphModel I Fm Dat pc (Module.finrank ℝ I.G.V.K - s)) (j : ℕ) (a a' : ℕ × P.𝒜)
    (b : OrthonormalBasis (Fin (Module.finrank ℝ I.G.V.K - s)) ℝ (relQ I.G P hd s a))
    (p : I.G.Mt) (x : En K.d) (l : Dat) (t : Fin (pc + 1) → ℝ) : Prop :=
  (GM.par l t).1 = -Real.log (WithLp.ofLp x ⬝ᵥ omK I.G hd *ᵥ rowCast I.G hd (labRow I.G P a')) ∧
  ParRow I Fm hd GM b l t ∧
  mCLM (relHm I.G P hd j a a') x - ∑ i, GM.crd l (GM.par l t).2 i • (b i : En K.d) ∈
    colSp (coneMatK I.G P hd a) ⊔
      (LinearMap.range (splitV I.G PS Hc Kc j p)).map (cst I.G hd).toLinearMap

/-- **What is known of a retained row** (all proved for the patches of the clause): its label is a
genuine label, its coordinates lie in the cube, the earlier point is good, its plaque is complete
and carries its second row -/
def RowKnown (I : StratumInputs 𝔐 μ) {Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)}
    {p₁ pc : ℕ} (P : PlaqueAtlas I.G Wf p₁) (Cg : Set (ProbabilityMeasure (unitAreaLocus A)))
    (j : ℕ) (a : ℕ × P.𝒜) (ω : unitAreaLocus A) (η : ProbabilityMeasure (unitAreaLocus A))
    (t : Fin (pc + 1) → ℝ) : Prop :=
  η ∈ Cg ∧ t ∈ Icc (0 : Fin (pc + 1) → ℝ) 1 ∧ SL2.aSL (-(j : ℝ)) • ω ∈ I.G.good ∧
    P.cmp a.2 ∈ I.G.completeC ∧ (I.G.dev (I.G.sec (SL2.aSL (-(j : ℝ)) • ω))).2 = labRow I.G P a

/-- the pairing of the row of a complete plaque with its base row is `-1` -/
lemma labRow_baseX {G : Cover (g := g) (κ := κ) μ}
    {Wf : G.Cmp → Submodule ℝ (Fin (G.V.dV - 1) → ℝ)} {p₁ : ℕ} (P : PlaqueAtlas G Wf p₁)
    {a : ℕ × P.𝒜} (ha : P.cmp a.2 ∈ G.completeC) :
    G.V.Ωf (labRow G P a) (baseX G P a) = -1 := by
  have hby : G.V.Ωf (baseX G P a) (labRow G P a) = 1 := by
    rw [← labRow_eq G P ha 0]; exact G.dev_area _
  have h := G.V.Ωf_self (baseX G P a + labRow G P a)
  rw [map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, G.V.Ωf_self, G.V.Ωf_self,
    hby] at h
  linarith

/-! ## 6. Rank at least two -/

set_option maxHeartbeats 1600000 in
/-- **The constants of Lemmas 11.5, 11.6 in the order of the paper, rank at least two** (tex
4732-4753, 4804-4840, 4890-4957): the bounds `C₀, C_S⁰, C_l⁰` over the compact restriction, the
cell side `c`, the block length `h` and the list model are given; then come the size `δ` of the
excluded shears, the test length `m`, the tolerance `ζ`, the first late visit `J`. -/
theorem exists_fcL1 {I : StratumInputs 𝔐 μ} {Fm : I.RelModelIn}
    {RW : RelWalk I.G} {BL : BaseLaw RW}
    {Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)} {p₁ s pc : ℕ}
    {P : PlaqueAtlas I.G Wf p₁} {K : DiscreteConstants} {hd : K.d = I.G.V.dV}
    {ρ : Measure (unitAreaLocus A)} [IsFiniteMeasure ρ] {W : ℕ → unitAreaLocus A → ℝ} {Bst : ℝ}
    {hρM : ρ (μ.support)ᶜ = 0}
    {hρC : ∀ᵐ x ∂ρ, ∀ q : I.G.Mt, I.G.pr q = x → I.G.comp q ∈ I.G.completeC}
    {R : ChartRestV2 P ρ W Bst} {Rf : ℕ × P.𝒜 → Matrix (Fin K.d) (Fin K.m) ℝ} {c Cz : ℝ} {h : ℕ}
    {Λn ε Dl C₁ c₂ Ck : ℝ} {L : ℕ} {𝒜p : Type} [MeasurableSpace 𝒜p]
    {H : ℕ → Set (unitAreaLocus A)}
    {labp : ℕ → ℕ → unitAreaLocus A → ℤ × 𝒜p}
    {hlab : ∀ N j, Measurable (labp N j)}
    {κp : ℕ → ℕ → Kernel (ℤ × 𝒜p) (chartsROfAtlas P ρ hρM hρC R).𝒜}
    {cube : ℕ → unitAreaLocus A → Fin (pc + 1) → ℝ}
    {gl : 𝒜p → (chartsROfAtlas P ρ hρM hρC R).𝒜} {εF : ℝ≥0∞}
    {Yb : Type} [MeasurableSpace Yb]
    {Φ : ℕ → ℕ → unitAreaLocus A × (chartsROfAtlas P ρ hρM hρC R).𝒜 → Yb} {Bad : Set Yb}
    {GM : GraphModel I Fm ((ℤ × 𝒜p) × (chartsROfAtlas P ρ hρM hρC R).𝒜) pc
      (Module.finrank ℝ I.G.V.K - s)} {HL : L114 RW Λn}
    {HA : RelTailsUp I.G.relCocycle (backwardClass BL.ρ) Λn} {HU : ShearTailU I.G BL.ρ} {nP : ℕ}
    {PS : unitAreaLocus A → Matrix (Fin (I.G.V.N - 2)) (Fin nP) ℝ} {χ : ℝ}
    {HS : RelPrefixTail I.G PS BL.ρ χ} {hr : 1 ≤ I.G.V.r} {hnP : nP = (I.G.V.N - 2) / 2}
    {hPSm : Measurable PS} {hPSi : ∀ x, Function.Injective (PS x).mulVec}
    {VP : Sat8Rel.VisitPrem RW BL PS}
    [hκ : ∀ N j, IsMarkovKernel (κp N j)] {εSb : ℝ≥0∞} {CS₀ Cl₀ C₀ : ℝ}
    [StandardBorelSpace 𝒜p] (hN2 : 2 ≤ I.G.V.N - 2) (P57 : Plane57 I.G PS)
    (hgn : I.G.good.Nonempty)
    -- the constants of the compact bounds
    (hc : 0 < c) (hχ : χ < 0) (hε : 0 < ε) (hεχ : ε / 2 < -χ) (hD1 : 1 < Dl) (hD2 : Dl < 2)
    (hL2 : 2 ≤ L) (hC₁ : 0 < C₁) (hc₂ : c₂ * cB C₀ ≤ 1)
    (hCk : (((Module.finrank ℝ I.G.V.K - s : ℕ) : ℝ) + 1) * (1 + cPi C₀ Cl₀) ≤ Ck)
    (hCz : ((Module.finrank ℝ I.G.V.K - s : ℕ) : ℝ) * (cHr C₀ CS₀ Cl₀ * (cG K.d * cB C₀)) ≤ Cz)
    (hεF : εF ≠ 0) (hεFt : εF ≠ ⊤)
    {Cd : ℝ≥0∞} (hCd : Cd ≠ ⊤) (hρd : ρ ≤ Cd • BL.ρ) (hεSb : Cd * εSb ≤ εF / 12)
    -- the terminal correction of the splitting
    {Mt : ℝ} (hMt : 0 ≤ Mt) {Hc : unitAreaLocus A → Matrix (Fin nP) (Fin nP) ℝ}
    {Kc : unitAreaLocus A → Matrix (Fin I.G.V.r) (Fin nP) ℝ}
    (hcorr : ∀ Y b, eucl (PS Y *ᵥ (Hc Y *ᵥ b)) ≤ Mt * RelPrefix58.qY I.G PS 0 Y b ∧
      eucl (Kc Y *ᵥ b) ≤ Mt * RelPrefix58.qY I.G PS 0 Y b)
    -- the rows
    (b : ∀ a, OrthonormalBasis (Fin (Module.finrank ℝ I.G.V.K - s)) ℝ (relQ I.G P hd s a))
    (xr : ((ℤ × 𝒜p) × (chartsROfAtlas P ρ hρM hρC R).𝒜) → En K.d)
    (wr : ((ℤ × 𝒜p) × (chartsROfAtlas P ρ hρM hρC R).𝒜) → Fin (pc + 1) → En K.d)
    (hcubem : ∀ j, Measurable (cube j))
    (θ : ℕ → 𝒜p × (Fin (pc + 1) → ℝ) → unitAreaLocus A) (hθm : ∀ j, Measurable (θ j))
    (hθ : ∀ N j, ∀ᵐ ω ∂(ρ.restrict (H j)), θ j ((labp N j ω).2, cube j ω) = ω)
    (hgood : ∀ j : ℕ, ∀ᵐ ω ∂(ρ.restrict (H j)), SL2.aSL (-(j : ℝ)) • ω ∈ I.G.good)
    (Gsr : ℕ → Set (unitAreaLocus A)) (hGsrm : ∀ j, MeasurableSet (Gsr j))
    (hGsr : ∀ j, ρ (Gsr j)ᶜ ≤ εF / 12)
    (hΦm : ∀ N j, Measurable (Φ N j)) (hBad : MeasurableSet Bad) (m₀ : ℕ) :
    ∃ mm : ℕ, m₀ ≤ mm ∧ ∃ ζ : ℝ, 0 < ζ ∧ ∃ J : ℕ, ∀ j₀ : ℕ, J ≤ j₀ →
      (∀ N j, j₀ ≤ j → ∀ᵐ q ∂((ρ.restrict (H j)) ⊗ₘ (κp N j).comap (labp N j) (hlab N j)),
        q.1 ∈ Gsr j → Φ N j q ∉ Bad →
          RowKnown I P GM.C j (gl (labp N j q.1).2) q.1 (GM.lbl (labp N j q.1, q.2))
            (cube j q.1) ∧
          RowAsk I Fm s P hd PS Hc Kc GM j (gl (labp N j q.1).2) q.2 (b _)
            (I.G.sec (SL2.aSL (-(j : ℝ)) • q.1))
            (xr (labp N j q.1, q.2) + ∑ k, cube j q.1 k • wr (labp N j q.1, q.2) k)
            (labp N j q.1, q.2) (cube j q.1)) →
      ∃ F : RelFcGeoL1 I Fm RW BL s P hd hρM hρC R Rf c Cz h Λn (-χ) ε Dl C₁ c₂ Ck L mm j₀ H labp
          hlab κp cube gl εF Φ Bad GM ζ HL HA HU PS χ HS hr hnP hPSm hPSi VP εSb CS₀ Cl₀ C₀,
        F.P57 = P57 ∧ F.Vd.Hc = Hc ∧ F.Vd.Kc = Kc ∧ F.xr = xr ∧ F.wr = wr ∧
          ∀ N j, F.Gsr N j = Gsr j := by
  classical
  have hMk : ∀ N j, IsMarkovKernel ((κp N j).comap (labp N j) (hlab N j)) := fun N j =>
    Kernel.IsMarkovKernel.comap _ _
  obtain ⟨u, hu⟩ : ∃ u, u = εF / 12 := ⟨_, rfl⟩
  have hu0 : 0 < u := hu ▸ ENNReal.div_pos hεF (by norm_num)
  have hut : u ≠ ⊤ := hu ▸ ENNReal.div_ne_top hεFt (by norm_num)
  have hu12 : 12 * u = εF := by
    rw [hu]; exact ENNReal.mul_div_cancel (by norm_num) (by norm_num)
  obtain ⟨k, hk⟩ : ∃ k, k = Module.finrank ℝ I.G.V.K - s := ⟨_, rfl⟩
  have hB := cB_pos C₀
  have hB1 := one_le_cB C₀
  have hCS : (0 : ℝ) ≤ max CS₀ 0 := le_max_right _ _
  have hP0 := cPi_nonneg C₀ Cl₀
  have hG0 := cG_nonneg K.d
  have hτ := tauRel_pos h
  set ω := ‖Sat6RelRankOne.formCLM (omK I.G hd)‖ with hω
  have hω0 : 0 ≤ ω := ContinuousLinearMap.opNorm_nonneg _
  have hκ0 := cKap_pos C₀
  have hMc : cB C₀ ≤ (⌈cB C₀⌉₊ : ℕ) := Nat.le_ceil _
  set M₀ := GM.model.model.toRelDisp76.M₀ with hM₀
  have hpc : (0 : ℝ) < (pc : ℝ) + 2 := by positivity
  set Cb := cB C₀ * ((pc : ℝ) + 2) with hCb
  have hCb0 : 0 < Cb := by positivity
  set σ₀ := cKap C₀ * tauRel h / 2 with hσ₀
  have hσ0 : 0 < σ₀ := by positivity
  set Cθ₀ := cB C₀ * (cG K.d * c * cB C₀ + Cz * c) with hCθ₀
  -- the size of the excluded shears
  obtain ⟨δ, hδ, hδu⟩ := exists_mul_ofReal_le
    (M := (M₀ : ℝ≥0∞) * ((Module.finrank ℝ I.G.V.K - s : ℕ) * ((⌈cB C₀⌉₊ : ℕ) : ℝ≥0∞)))
    (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
      (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (ENNReal.natCast_ne_top _))) hu0 (cB C₀)
  -- the test length
  have hεm : 0 < u := hu0
  let eV : Fin K.d ≃ Fin (I.G.V.N - 2 + I.G.V.r + 2) := (Fin.castOrderIso (by
    rw [hd]
    have h1 := I.dV_eq
    have h2 := I.finrank_K
    obtain ⟨k, hk⟩ := I.even_dimB
    omega)).toEquiv
  obtain ⟨m₁, hV⟩ := Sat8Rel.visitFree_exists hL2 hD1 hD2 VP hr hnP hPSm hPSi HL HA HU eV hδ hCd hu0
  obtain ⟨εs, εP, TU, hεs, hεP, hεP2, hTU, hTUu, hev⟩ := exists_thresholds_le HA HU HS (lam := -χ)
    (Cθ := Cθ₀) rfl hε hC₁ hMt (by omega : 1 ≤ L) hCd hu0 hu0 hu0 (iPpin (I.G.V.N - 2) I.G.V.r)
    (I.G.V.N - 2 + I.G.V.r + 2)
  obtain ⟨z₁, hz₁, hz₁u⟩ := exists_mul_ofReal_le (ENNReal.natCast_ne_top M₀) hu0
    ((4 * ((pc + 1 : ℕ) : ℝ) + 4) / (tauRel h * c / Cb))
  obtain ⟨mm, ⟨thrA, thrU, hA0, hU0, hAU, hAt, hεA, hUt, hCθe, hεS⟩, hmz, hm1, hm0⟩ :=
    (hev.and ((ev_exp_le hz₁).and ((eventually_ge_atTop m₁).and (eventually_ge_atTop m₀)))).exists
  -- the tolerance
  obtain ⟨z₂, hz₂, hz₂u⟩ := exists_mul_le
    (cB C₀ * (cHr C₀ CS₀ Cl₀ * (((Module.finrank ℝ I.G.V.K - s : ℕ) : ℝ) * 2)))
    (Real.exp_pos (-(Dl + 2) * mm))
  obtain ⟨z₃, hz₃, hz₃u⟩ := exists_mul_ofReal_le ENNReal.one_ne_top hu0
    ((4 * ((pc + 1 : ℕ) : ℝ) + 4) * 2 / (σ₀ / Cb))
  set ζ := min 1 (min z₂ z₃) with hζ
  have hζ0 : 0 < ζ := lt_min one_pos (lt_min hz₂ hz₃)
  obtain ⟨J₁, hJ₁⟩ := exists_late_strip hκ0 hω0 hτ
    (D := cG K.d * c * cB C₀) (by positivity)
  refine ⟨mm, hm0, ζ, hζ0, max J₁ (L * mm), fun j₀ hj₀ hrows => ?_⟩
  have hσ₁ := hJ₁ j₀ ((le_max_left _ _).trans hj₀)
  have hσ' : σ₀ ≤ cKap C₀ * (tauRel h - cG K.d * c * Real.exp (-(j₀ : ℝ)) * cB C₀) -
      ω * (cG K.d * c * Real.exp (-(j₀ : ℝ)) * cB C₀) := by
    refine hσ₁.trans_eq ?_
    ring
  obtain ⟨V, hVJ, hVM, hVH, hVK, hVC, hVA, hVU, hVb⟩ := hV mm hm1 (fun _ j => max j (L * mm))
    (fun _ _ => le_max_right _ _) Mt hMt Hc Kc hcorr (fun _ _ => Cθ₀) (fun _ _ => thrA)
    (fun _ _ => thrU) (fun _ _ => hA0) fun _ _ => hU0
  have hJv : ∀ N j, j₀ ≤ j → V.Jv N j = j := fun N j hj => by
    rw [hVJ]; exact max_eq_left (((le_max_right _ _).trans hj₀).trans hj)
  have hJE : ∀ N j, j₀ ≤ j → (V.EX N j).toA.toInS.Jv = j := fun N j hj =>
    (V.EX_Jv N j).trans (hJv N j hj)
  choose cf hcfm hcf using exists_ctr V hgn
  -- the retained rows
  have hRt : ∀ N j, ∃ Rt : Set (((ℤ × 𝒜p) × (chartsROfAtlas P ρ hρM hρC R).𝒜) ×
      (Fin (pc + 1) → ℝ)), MeasurableSet Rt ∧ (j₀ ≤ j → (∀ l t, (l, t) ∈ Rt →
        RowKnown I P GM.C j (gl l.1.2) (θ j (l.1.2, t)) (GM.lbl l) t ∧
          RowAsk I Fm s P hd PS Hc Kc GM j (gl l.1.2) l.2 (b _)
            (I.G.sec (SL2.aSL (-(j : ℝ)) • θ j (l.1.2, t))) (xr l + ∑ k, t k • wr l k) l t) ∧
      ∀ᵐ q ∂((ρ.restrict (H j)) ⊗ₘ (κp N j).comap (labp N j) (hlab N j)),
        q ∈ {q | q.1 ∈ Gsr j ∧ Φ N j q ∉ Bad} → ((labp N j q.1, q.2), cube j q.1) ∈ Rt) := by
    intro N j
    by_cases hj : j₀ ≤ j
    · obtain ⟨Rt, h1, h2, h3⟩ := exists_rt (ρ.restrict (H j)) ((κp N j).comap (labp N j) (hlab N j))
        (hlab N j) (hcubem j) (hθm j) (hθ N j)
        ((measurable_fst (hGsrm j)).inter ((hΦm N j) hBad).compl)
        (fun ω l t => RowKnown I P GM.C j (gl l.1.2) ω (GM.lbl l) t ∧
          RowAsk I Fm s P hd PS Hc Kc GM j (gl l.1.2) l.2 (b _)
            (I.G.sec (SL2.aSL (-(j : ℝ)) • ω)) (xr l + ∑ k, t k • wr l k) l t)
        ((hrows N j hj).mono fun q hq h => hq h.1 h.2)
      exact ⟨Rt, h1, fun _ => ⟨h2, h3⟩⟩
    · exact ⟨∅, MeasurableSet.empty, fun h => absurd h hj⟩
  choose Rt hRtm hRt using hRt
  refine ⟨{
    b := b
    RtG := Rt
    hRtG := hRtm
    sG := u + u
    sR := u
    m₀ := u + u + u
    εB := u
    N₀ := 0
    δ := δ
    Vd := V
    ctrR := fun N j x => cf N j (SL2.aSL (-(j : ℝ)) • θ j (x.1.1.2, x.2))
    hctrR := fun N j => (hcfm N j).comp ((measurable_const_smul _).comp ((hθm j).comp
      ((measurable_snd.comp (measurable_fst.comp measurable_fst)).prodMk measurable_snd)))
    Cd := Cd
    hρd := hρd
    hctr := fun N j hj => by
      filter_upwards [hθ N j, hgood j] with ω h1 h2 a
      rw [hJE N j hj]
      show (V.EX N j).toA.toInS.pz (cf N j (SL2.aSL (-(j : ℝ)) •
        θ j ((labp N j ω).2, cube j ω))) = _
      rw [h1]
      exact hcf N j _ h2
    hbd := fun N j _ => hVb N j
    hthr := fun N j _ => by
      rw [EX_thrA, EX_thrU, hVA, hVU]; exact hAU
    εA := u
    εU := u
    εS := u
    εs := εs
    hεs := hεs
    hAthr := fun N j _ => by rw [EX_thrA, hVA]; exact hAt
    hεA := hεA
    TU := TU
    hTU := hTU
    hUthr := fun N j _ => by rw [EX_thrU, hVU]; exact hUt
    hεU := hTUu
    εP := εP
    hεP := hεP
    hthrS := fun N j _ => by rw [EX_Cθ, hVC]; exact hCθe
    hεS := by
      have h1 : ∀ (M' : ℝ) (h : 0 ≤ M'), M' = Mt →
          Cd * ENNReal.ofReal (tailS HS h hεP (L * mm)) ≤ u := by
        rintro _ _ rfl; exact hεS
      exact h1 _ _ hVM
    Cπ := cPi C₀ Cl₀
    Cb := Cb
    Cx := cB C₀
    CG := cG K.d
    CY := cB C₀
    CS := max CS₀ 0
    CX := cB C₀
    Hl := cB C₀
    M := ⌈cB C₀⌉₊
    κn := cKap C₀
    δr := cG K.d * c * Real.exp (-(j₀ : ℝ)) * cB C₀
    xr := xr
    wr := wr
    hC₀b := (le_cB C₀).trans (le_mul_of_one_le_right hB.le (by linarith [(Nat.cast_nonneg pc :
      (0 : ℝ) ≤ pc)]))
    hC₀x := le_cB C₀
    hC₀Y := le_cB C₀
    hC₀H := le_cB C₀
    hC₀M := (le_cB C₀).trans hMc
    hC₀X := le_cB C₀
    hJj := hJv
    hεP0 := by linarith
    P57 := P57
    hpairG := fun N j _ hj l hne => by
      have hg := (hRt N j hj).1
      obtain ⟨t₀, ht₀⟩ := hne
      refine ⟨(hg l t₀ ht₀).1.1, ⟨fun t ht => (hg l t ht).1.2.1, fun t ht => ?_,
        fun t ht => (hg l t ht).2.1⟩, fun t ht => (hg l t ht).2.2.1⟩
      obtain ⟨⟨-, -, h3, h4, h5⟩, -, -, h6⟩ := hg l t ht
      obtain ⟨Pn, hP1, hP2⟩ := exists_pinS V N j
      have hpz : (V.EX N j).toA.toInS.pz (cf N j (SL2.aSL (-(j : ℝ)) • θ j (l.1.2, t))) =
        SL2.aSL (-(j : ℝ)) • θ j (l.1.2, t) := hcf N j _ h3
      have hpr : I.G.pr (I.G.sec (SL2.aSL (-(j : ℝ)) • θ j (l.1.2, t))) =
        SL2.aSL (-(j : ℝ)) • θ j (l.1.2, t) := I.G.pr_sec _ h3.2
      show _ ∈ colSp (coneMatK I.G P hd (gl l.1.2)) ⊔
        LinearMap.range ((mChart I.G hd (V.EX N j).toA.toInS.eV
          (I.G.sec ((V.EX N j).toA.toInS.pz (cf N j (SL2.aSL (-(j : ℝ)) • θ j (l.1.2, t)))))
          (baseX I.G P (gl l.1.2))).toLinearMap ∘ₗ ((V.EX N j).toA.toInS.C.Sc
            (cf N j (SL2.aSL (-(j : ℝ)) • θ j (l.1.2, t)))).mulVecLin)
      rw [hpz, range_Sc_eq hd Pn (hpr.trans hpz.symm) (hpr.symm ▸ h3)
        (by rw [h5, labRow_baseX P h4]; norm_num) (hJE N j hj), hP1, hP2, hVH, hVK]
      exact h6
    hCdt := hCd
    Gsr := fun _ => Gsr
    mS := u
    hsrc := Eventually.of_forall fun N => by
      refine (Finset.sum_le_sum fun j _ => (measure_mono inter_subset_right).trans
        ((hGsr j).trans_eq hu.symm)).trans ?_
      rw [Finset.sum_const, nsmul_eq_mul]
      gcongr
      exact (Finset.card_filter_le _ _).trans_eq (by simp)
    hcovG := fun N j hj => (hRt N j hj).2.mono fun q hq h1 h2 => hq ⟨h1, h2⟩
    hCS₀ := le_max_left _ _
    hCl₀ := by
      unfold cPi
      gcongr
      exact le_max_left _ _
    hmS := by
      refine lt_of_le_of_lt (add_le_add le_rfl (hεSb.trans_eq hu.symm)) ?_
      exact ENNReal.lt_add_right (ENNReal.add_ne_top.2 ⟨hut, hut⟩) hu0.ne'
    hCπ := hP0
    hCb := le_mul_of_one_le_left hpc.le hB1
    hCX := hB1
    hHl := hB
    hM := by nlinarith
    hCG := hG0
    hCGd := le_rfl
    hCY := hB.le
    hCS := hCS
    hCz := by
      refine le_trans (le_of_eq ?_) hCz
      unfold cHr; ring
    hCθ := fun N j _ => by rw [EX_Cθ, hVC]
    hδj := le_rfl
    hκn := hκ0.le
    hκ1 := cKap_le_one C₀
    hκc := cKap_mul C₀
    hδr := by positivity
    hCk := hCk
    hc₂X := hc₂
    hζ1 := min_le_left _ _
    hsmall := by
      refine le_trans (le_of_eq ?_) (hz₂u ζ hζ0.le ((min_le_right _ _).trans (min_le_left _ _)))
      unfold cHr; ring
    hσ := hσ0.trans_le hσ'
    hsG := by
      rw [mul_add]
      refine add_le_add (le_trans (le_of_eq ?_) (hz₁u _ (Real.exp_pos _).le hmz))
        (le_trans (le_of_eq ?_) (hδu δ hδ.le le_rfl))
      · rw [div_mul_eq_mul_div]
      · ring
    hsR := by
      have h1 := hz₃u ζ hζ0.le ((min_le_right _ _).trans (min_le_right _ _))
      rw [one_mul] at h1
      refine le_trans (ENNReal.ofReal_le_ofReal ?_) h1
      have e : (4 * ((pc + 1 : ℕ) : ℝ) + 4) * 2 / (σ₀ / Cb) * ζ =
        (4 * ((pc + 1 : ℕ) : ℝ) + 4) * (2 * ζ) / (σ₀ / Cb) := by ring
      rw [e]
      refine div_le_div_of_nonneg_left (by positivity) (div_pos hσ0 hCb0) ?_
      exact div_le_div_of_nonneg_right hσ' hCb0.le
    hshare := by
      calc _ = 10 * u := by ring
        _ ≤ 12 * u := by gcongr; norm_num
        _ = εF := hu12 }, rfl, hVH, hVK, rfl, rfl, fun _ _ => rfl⟩

/-! ## 7. Rank one -/

/-- in rank one the splitting of `𝓑` is trivial -/
lemma range_splitV_bot {G : Cover (g := g) (κ := κ) μ} {n : ℕ} (hn : n = 0)
    (PS : unitAreaLocus A → Matrix (Fin (G.V.N - 2)) (Fin n) ℝ)
    (Hc : unitAreaLocus A → Matrix (Fin n) (Fin n) ℝ)
    (Kc : unitAreaLocus A → Matrix (Fin G.V.r) (Fin n) ℝ) (j : ℕ) (p : G.Mt) :
    LinearMap.range (splitV G PS Hc Kc j p) = ⊥ := by
  subst hn
  rw [LinearMap.range_eq_bot]
  ext v
  exact v.elim0

set_option maxHeartbeats 800000 in
/-- **The constants of Lemma 11.6 in the order of the paper, rank one** (tex 4880-4881, 4890-4957),
as `exists_fcL1` -/
theorem exists_fc1 {I : StratumInputs 𝔐 μ} {Fm : I.RelModelIn}
    {Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)} {p s pc : ℕ} {P : PlaqueAtlas I.G Wf p}
    {K : DiscreteConstants} {hd : K.d = I.G.V.dV} {hN : I.G.V.N = 2} {hp : p = 1 + s}
    {ρ : Measure (unitAreaLocus A)} [IsFiniteMeasure ρ] {W : ℕ → unitAreaLocus A → ℝ} {Bst : ℝ}
    {hρM : ρ (μ.support)ᶜ = 0}
    {hρC : ∀ᵐ x ∂ρ, ∀ q : I.G.Mt, I.G.pr q = x → I.G.comp q ∈ I.G.completeC}
    {R : ChartRestV2 P ρ W Bst} {Rf : ℕ × P.𝒜 → Matrix (Fin K.d) (Fin K.m) ℝ} {c Cz : ℝ} {h : ℕ}
    {Dl C₁ c₂ Ck : ℝ} {𝒜p : Type} [MeasurableSpace 𝒜p]
    {H : ℕ → Set (unitAreaLocus A)}
    {labp : ℕ → ℕ → unitAreaLocus A → ℤ × 𝒜p}
    {hlab : ∀ N j, Measurable (labp N j)}
    {κp : ℕ → ℕ → Kernel (ℤ × 𝒜p) (chartsROfAtlas P ρ hρM hρC R).𝒜}
    {cube : ℕ → unitAreaLocus A → Fin (pc + 1) → ℝ}
    {gl : 𝒜p → (chartsROfAtlas P ρ hρM hρC R).𝒜} {εF : ℝ≥0∞}
    {Yb : Type} [MeasurableSpace Yb]
    {Φ : ℕ → ℕ → unitAreaLocus A × (chartsROfAtlas P ρ hρM hρC R).𝒜 → Yb} {Bad : Set Yb}
    {GM : GraphModel I Fm ((ℤ × 𝒜p) × (chartsROfAtlas P ρ hρM hρC R).𝒜) pc
      (Module.finrank ℝ I.G.V.K - s)} {C₀ : ℝ} {nP : ℕ}
    {PS : unitAreaLocus A → Matrix (Fin (I.G.V.N - 2)) (Fin nP) ℝ}
    [hκ : ∀ N j, IsMarkovKernel (κp N j)] [StandardBorelSpace 𝒜p] (hnP : nP = (I.G.V.N - 2) / 2)
    -- the constants of the compact bounds
    (hc : 0 < c) (hC₁ : 6 * c₂ * ((Module.finrank ℝ I.G.V.K - s : ℕ) : ℝ) ≤ C₁)
    (hCk : (((Module.finrank ℝ I.G.V.K - s : ℕ) : ℝ) + 1) *
      max 1 (cPi0 C₀ ‖Sat6RelRankOne.formCLM (omK I.G hd)‖) ≤ Ck)
    (hCz : ((Module.finrank ℝ I.G.V.K - s : ℕ) : ℝ) *
      (cPi0 C₀ ‖Sat6RelRankOne.formCLM (omK I.G hd)‖ * (cG K.d * cB C₀)) ≤ Cz)
    (hεF : εF ≠ 0) (hεFt : εF ≠ ⊤)
    (Hc : unitAreaLocus A → Matrix (Fin nP) (Fin nP) ℝ)
    (Kc : unitAreaLocus A → Matrix (Fin I.G.V.r) (Fin nP) ℝ)
    -- the rows
    (b : ∀ a, OrthonormalBasis (Fin (Module.finrank ℝ I.G.V.K - s)) ℝ (relQ I.G P hd s a))
    (xr : ((ℤ × 𝒜p) × (chartsROfAtlas P ρ hρM hρC R).𝒜) → En K.d)
    (wr : ((ℤ × 𝒜p) × (chartsROfAtlas P ρ hρM hρC R).𝒜) → Fin (pc + 1) → En K.d)
    (hcubem : ∀ j, Measurable (cube j))
    (θ : ℕ → 𝒜p × (Fin (pc + 1) → ℝ) → unitAreaLocus A) (hθm : ∀ j, Measurable (θ j))
    (hθ : ∀ N j, ∀ᵐ ω ∂(ρ.restrict (H j)), θ j ((labp N j ω).2, cube j ω) = ω)
    (Gsr : ℕ → Set (unitAreaLocus A)) (hGsrm : ∀ j, MeasurableSet (Gsr j))
    (hGsr : ∀ j, ρ (Gsr j)ᶜ ≤ εF / 12)
    (hΦm : ∀ N j, Measurable (Φ N j)) (hBad : MeasurableSet Bad) (m₀ : ℕ) :
    ∃ mm : ℕ, m₀ ≤ mm ∧ ∃ ζ : ℝ, 0 < ζ ∧ ∃ J : ℕ, ∀ j₀ : ℕ, J ≤ j₀ →
      (∀ N j, j₀ ≤ j → ∀ᵐ q ∂((ρ.restrict (H j)) ⊗ₘ (κp N j).comap (labp N j) (hlab N j)),
        q.1 ∈ Gsr j → Φ N j q ∉ Bad →
          RowKnown I P GM.C j (gl (labp N j q.1).2) q.1 (GM.lbl (labp N j q.1, q.2))
            (cube j q.1) ∧
          RowAsk I Fm s P hd PS Hc Kc GM j (gl (labp N j q.1).2) q.2 (b _)
            (I.G.sec (SL2.aSL (-(j : ℝ)) • q.1))
            (xr (labp N j q.1, q.2) + ∑ k, cube j q.1 k • wr (labp N j q.1, q.2) k)
            (labp N j q.1, q.2) (cube j q.1)) →
      ∃ F : RelFcGeo1 I Fm P hd hN hp hρM hρC R Rf c Cz h Dl C₁ c₂ Ck mm j₀ H labp hlab κp cube
          gl εF Φ Bad GM ζ C₀,
        F.x₀ = xr ∧ F.w = wr ∧ ∀ N j, F.Gsr N j = Gsr j := by
  classical
  have hMk : ∀ N j, IsMarkovKernel ((κp N j).comap (labp N j) (hlab N j)) := fun N j =>
    Kernel.IsMarkovKernel.comap _ _
  obtain ⟨u, hu⟩ : ∃ u, u = εF / 12 := ⟨_, rfl⟩
  have hu0 : 0 < u := hu ▸ ENNReal.div_pos hεF (by norm_num)
  have hut : u ≠ ⊤ := hu ▸ ENNReal.div_ne_top hεFt (by norm_num)
  have hu12 : 12 * u = εF := by
    rw [hu]; exact ENNReal.mul_div_cancel (by norm_num) (by norm_num)
  have hB := cB_pos C₀
  have hB1 := one_le_cB C₀
  have hG0 := cG_nonneg K.d
  have hτ := tauRel_pos h
  set ω := ‖Sat6RelRankOne.formCLM (omK I.G hd)‖ with hω
  have hω0 : 0 ≤ ω := ContinuousLinearMap.opNorm_nonneg _
  have hκ0 := cKap_pos C₀
  set M₀ := GM.model.model.toRelDisp76.M₀ with hM₀
  have hpc : (0 : ℝ) < (pc : ℝ) + 2 := by positivity
  set Cb := cB C₀ * ((pc : ℝ) + 2) with hCb
  have hCb0 : 0 < Cb := by positivity
  set σ₀ := cKap C₀ * tauRel h / 2 with hσ₀
  have hσ0 : 0 < σ₀ := by positivity
  -- the test length
  obtain ⟨z₁, hz₁, hz₁u⟩ := exists_mul_ofReal_le (ENNReal.natCast_ne_top M₀) hu0
    ((4 * ((pc + 1 : ℕ) : ℝ) + 4) / (tauRel h * c / Cb))
  obtain ⟨z₄, hz₄, hz₄u⟩ := exists_mul_ofReal_le
    (M := (M₀ : ℝ≥0∞) * ((Module.finrank ℝ I.G.V.K - s : ℕ) : ℝ≥0∞))
    (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (ENNReal.natCast_ne_top _)) hu0 4
  obtain ⟨mm, hmz, hmz4, hm0⟩ :=
    ((ev_exp_le hz₁).and ((ev_exp_le hz₄).and (eventually_ge_atTop m₀))).exists
  -- the tolerance
  obtain ⟨z₃, hz₃, hz₃u⟩ := exists_mul_ofReal_le ENNReal.one_ne_top hu0
    ((4 * ((pc + 1 : ℕ) : ℝ) + 4) * 2 / (σ₀ / Cb))
  set ζ := min 1 (min (Real.exp (-(Dl + 2) * mm)) z₃) with hζ
  have hζ0 : 0 < ζ := lt_min one_pos (lt_min (Real.exp_pos _) hz₃)
  obtain ⟨J₁, hJ₁⟩ := exists_late_strip hκ0 hω0 hτ
    (D := cG K.d * c * cB C₀) (by positivity)
  refine ⟨mm, hm0, ζ, hζ0, J₁, fun j₀ hj₀ hrows => ?_⟩
  have hσ₁ := hJ₁ j₀ hj₀
  have hσ' : σ₀ ≤ cKap C₀ * (tauRel h - cG K.d * c * Real.exp (-(j₀ : ℝ)) * cB C₀) -
      ω * (cG K.d * c * Real.exp (-(j₀ : ℝ)) * cB C₀) := by
    refine hσ₁.trans_eq ?_
    ring
  -- the retained rows
  have hRt : ∀ N j, ∃ Rt : Set (((ℤ × 𝒜p) × (chartsROfAtlas P ρ hρM hρC R).𝒜) ×
      (Fin (pc + 1) → ℝ)), MeasurableSet Rt ∧ (j₀ ≤ j → (∀ l t, (l, t) ∈ Rt →
        RowKnown I P GM.C j (gl l.1.2) (θ j (l.1.2, t)) (GM.lbl l) t ∧
          RowAsk I Fm s P hd PS Hc Kc GM j (gl l.1.2) l.2 (b _)
            (I.G.sec (SL2.aSL (-(j : ℝ)) • θ j (l.1.2, t))) (xr l + ∑ k, t k • wr l k) l t) ∧
      ∀ᵐ q ∂((ρ.restrict (H j)) ⊗ₘ (κp N j).comap (labp N j) (hlab N j)),
        q ∈ {q | q.1 ∈ Gsr j ∧ Φ N j q ∉ Bad} → ((labp N j q.1, q.2), cube j q.1) ∈ Rt) := by
    intro N j
    by_cases hj : j₀ ≤ j
    · obtain ⟨Rt, h1, h2, h3⟩ := exists_rt (ρ.restrict (H j)) ((κp N j).comap (labp N j) (hlab N j))
        (hlab N j) (hcubem j) (hθm j) (hθ N j)
        ((measurable_fst (hGsrm j)).inter ((hΦm N j) hBad).compl)
        (fun ω l t => RowKnown I P GM.C j (gl l.1.2) ω (GM.lbl l) t ∧
          RowAsk I Fm s P hd PS Hc Kc GM j (gl l.1.2) l.2 (b _)
            (I.G.sec (SL2.aSL (-(j : ℝ)) • ω)) (xr l + ∑ k, t k • wr l k) l t)
        ((hrows N j hj).mono fun q hq h => hq h.1 h.2)
      exact ⟨Rt, h1, fun _ => ⟨h2, h3⟩⟩
    · exact ⟨∅, MeasurableSet.empty, fun h => absurd h hj⟩
  choose Rt hRtm hRt using hRt
  refine ⟨{
    b := b
    x₀ := xr
    w := wr
    Cπ := cPi0 C₀ ω
    Cb := Cb
    Cx := cB C₀
    CG := cG K.d
    CY := cB C₀
    κn := cKap C₀
    δ := cG K.d * c * Real.exp (-(j₀ : ℝ)) * cB C₀
    hCπ := le_rfl
    hCG := hG0
    hCGd := le_rfl
    hC₀b := (le_cB C₀).trans (le_mul_of_one_le_right hB.le (by linarith [(Nat.cast_nonneg pc :
      (0 : ℝ) ≤ pc)]))
    hC₀x := le_cB C₀
    hC₀Y := le_cB C₀
    hCY := hB.le
    hCz := hCz
    hδj := le_rfl
    hκn := hκ0.le
    hκ1 := cKap_le_one C₀
    hκc := cKap_mul C₀
    hδ := by positivity
    RtG := Rt
    hRtG := hRtm
    N₀ := 0
    hrowsG := fun N j _ hj l t ht => by
      obtain ⟨⟨h1, h2, -, -, -⟩, h3, h4, h5⟩ := (hRt N j hj).1 l t ht
      rw [range_splitV_bot (by omega), Submodule.map_bot, sup_bot_eq] at h5
      exact ⟨h1, ⟨h2, h3, h5⟩, h4⟩
    m₀ := u + u
    sG := u + u
    sR := u
    Gsr := fun _ => Gsr
    mS := u
    hsrc := Eventually.of_forall fun N => by
      refine (Finset.sum_le_sum fun j _ => (measure_mono inter_subset_right).trans
        ((hGsr j).trans_eq hu.symm)).trans ?_
      rw [Finset.sum_const, nsmul_eq_mul]
      gcongr
      exact (Finset.card_filter_le _ _).trans_eq (by simp)
    hcovG := fun N j hj => (hRt N j hj).2.mono fun q hq h1 h2 => hq ⟨h1, h2⟩
    hmS := ENNReal.lt_add_right hut hu0.ne'
    hCk := hCk
    hCb := le_mul_of_one_le_left hpc.le hB1
    hζ1 := min_le_left _ _
    hζ := (min_le_right _ _).trans (min_le_left _ _)
    hC₁ := hC₁
    hσ := hσ0.trans_le hσ'
    hsG := by
      rw [mul_add]
      refine add_le_add (le_trans (le_of_eq ?_) (hz₁u _ (Real.exp_pos _).le hmz))
        (le_trans (le_of_eq ?_) (hz₄u _ (Real.exp_pos _).le hmz4))
      · rw [div_mul_eq_mul_div]
      · ring
    hsR := by
      have h1 := hz₃u ζ hζ0.le ((min_le_right _ _).trans (min_le_right _ _))
      rw [one_mul] at h1
      refine le_trans (ENNReal.ofReal_le_ofReal ?_) h1
      have e : (4 * ((pc + 1 : ℕ) : ℝ) + 4) * 2 / (σ₀ / Cb) * ζ =
        (4 * ((pc + 1 : ℕ) : ℝ) + 4) * (2 * ζ) / (σ₀ / Cb) := by ring
      rw [e]
      refine div_le_div_of_nonneg_left (by positivity) (div_pos hσ0 hCb0) ?_
      exact div_le_div_of_nonneg_right hσ' hCb0.le
    hshare := by
      calc _ = 5 * u := by ring
        _ ≤ 12 * u := by gcongr; norm_num
        _ = εF := hu12 }, rfl, rfl, fun _ _ => rfl⟩

end Sat15Rel
end RationalBilliards
