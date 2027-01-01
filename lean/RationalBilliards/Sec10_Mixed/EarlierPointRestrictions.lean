/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec10_Mixed.SourceConditionsTight
import RationalBilliards.Sec10_Mixed.VectorSlopes
import RationalBilliards.Sec11_Relative.StageMeasureBridge
import RationalBilliards.Sec10_Mixed.SourcesHaveLabelFacts
import RationalBilliards.Sec10_Mixed.SplittingCompactness

/-!
# The compact restrictions of the earlier points of a mixed stage

Paper, tex 1743-1752, 2457-2482, 4100-4119, 4140-4150.

* `ae_visFlag`: at almost every source of the stage and every visit `W, e ⊂ S + span(y, Ê_{ℓ+1})`
  and `e ⟂ W` (`Sat16Mix.VisFlag`), with the facts `SrcGood`;
* `LowV`: the restriction of the earlier point: a compact set, a bound of the slope of `Ê_{ℓ+1}`,
  and `|α| = |v̂|` small ("We work at late
  retained hits, where `|α|` is arbitrarily small", tex 4149-4150);
  `LowV.low` gives `LowAt` with the constant `lowC`;
* `exists_lowV_mass`: **for every `ε > 0` there are one compact set and one bound such that for
  every `δ > 0` the restriction fails with mass at most `ε` at every late visit** ("These bounds
  lose arbitrarily little mass").  Only the first late visit depends on `δ`;
* `exists_lowSet`: the same as a Borel set of plaque data.
-/

open MeasureTheory Set Filter Matrix
open scoped ENNReal NNReal MatrixGroups Topology

namespace RationalBilliards
namespace Sat16Mix

open Dynamics Moduli Thm18 Thm18.StratumInputs LabelMeas Centered Units2 CaseQFree CaseMeas
  CoordData Sat10Mix GeomCoords MixedCoset StageCodingV3 Sat10Inc StratumCharts Sat8Rel Sat12Mix
  StageChartsV2 StratumDisc2 CD2 Sat13Com MixedCase Sat14Mix

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ} [hS : IsAbelianStratum g κ A]
  {𝔐 : SurfaceModel g κ A} {μ : Measure (unitAreaLocus A)} {I : StratumInputs 𝔐 μ}

/-- `v̂` has the length of the slope -/
lemma eucl_hatU_le {dw dq : ℕ} {D : I.CoordData dw dq} {dq' : ℕ} (Dq : CDQ.CoordDataQ D dq')
    {p : I.G.Mt} (h0 : Sat11Mix.relQ Dq (D.qc p) ≠ 0) {δ : ℝ}
    (h : eucl (D.e p) ≤ δ * eucl (Sat11Mix.relQ Dq (D.qc p))) : eucl (hatU Dq p) ≤ δ := by
  have h1 := Sat11Mix.eucl_unitS_smul h0
  have h2 := Sat11Mix.unitS_pos (Sat11Mix.relQ Dq (D.qc p))
  rw [Sat11Mix.eucl_smul, abs_of_pos h2] at h1
  rw [hatU, Sat11Mix.eucl_smul, abs_of_pos h2]
  calc _ ≤ _ := mul_le_mul_of_nonneg_left h h2.le
    _ = δ * (Sat11Mix.unitS (Sat11Mix.relQ Dq (D.qc p)) *
        eucl (Sat11Mix.relQ Dq (D.qc p))) := by ring
    _ = δ := by rw [h1, mul_one]

/-- the bounds of the rows and of the harmonic frame over a compact set of marked points exist -/
lemma exists_cptC (I : StratumInputs 𝔐 μ) {L : Set I.G.Mt} (hL : IsCompact L) : ∃ C : ℝ,
    ∀ q ∈ L, eucl (I.G.dev q).1 ≤ C ∧ eucl (I.G.dev q).2 ≤ C ∧ (I.G.pr q ∈ I.G.good → ∀ u,
      eucl u ≤ C * eucl (Sat10Rel.frV I.G q u) ∧ eucl (Sat10Rel.frV I.G q u) ≤ C * eucl u) := by
  obtain ⟨a, b, ha, hb, hF⟩ := Sat15Disc.exists_harm_bd I.G hL
  obtain ⟨M₀, hM₀⟩ := hL.exists_bound_of_continuousOn
    (f := fun q => max (eucl (I.G.dev q).1) (eucl (I.G.dev q).2))
    ((continuous_eucl.comp (continuous_fst.comp I.G.dev_cont)).max
      (continuous_eucl.comp (continuous_snd.comp I.G.dev_cont))).continuousOn
  have c2 : a ≤ max M₀ (max a b⁻¹) := (le_max_left _ _).trans (le_max_right _ _)
  have c3 : b⁻¹ ≤ max M₀ (max a b⁻¹) := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨max M₀ (max a b⁻¹), fun q hq => ?_⟩
  have hbd := (le_abs_self _).trans (hM₀ _ hq)
  refine ⟨((le_max_left _ _).trans hbd).trans (le_max_left _ _),
    ((le_max_right _ _).trans hbd).trans (le_max_left _ _), fun hg u => ⟨?_, ?_⟩⟩
  · have h3 := (hF _ hq hg u).1
    have h4 : eucl u ≤ b⁻¹ * eucl (Sat10Rel.frV I.G q u) := by
      rw [← div_eq_inv_mul, le_div_iff₀' hb]; exact h3
    exact h4.trans (mul_le_mul_of_nonneg_right c3 (eucl_nonneg _))
  · exact (hF _ hq hg u).2.trans (mul_le_mul_of_nonneg_right c2 (eucl_nonneg _))

open Classical in
/-- **the constant of the restriction** given by a compact set `L` and a bound `Cl` of the slope -/
noncomputable def lowC (I : StratumInputs 𝔐 μ) (L : Set I.G.Mt) (Cl : ℝ) : ℝ :=
  max (if h : IsCompact L then (exists_cptC I h).choose else 0) (max Cl 0)

lemma lowC_nonneg (I : StratumInputs 𝔐 μ) (L : Set I.G.Mt) (Cl : ℝ) : 0 ≤ lowC I L Cl :=
  (le_max_right _ _).trans (le_max_right _ _)

/-- **The restriction of the earlier point of the visit `j`** (classes: `mem` (C), `slope` (C), `al`
(C); tex 4140, 4149-4150): the earlier marked point is in the compact set `L`, the slope of the lift
`Ê_k` there is at most `Cl`, and `|α| = |v̂| ≤ δ`.  It holds off arbitrarily small mass at every
late visit (`exists_lowV_mass`) -/
structure LowV (I : StratumInputs 𝔐 μ) (FI : FlatInputs I.G)
    (Fl : ∀ k, k ≤ I.G.V.N - 2 → Cover.FlatBundle FI 0 → Cover.FlatBundle.bSub FI k) (k : ℕ)
    {dw dq dq' : ℕ} (lab : unitAreaLocus A → Measure (unitAreaLocus A))
    (Dl : Lbl I → I.CoordData dw dq) (Dq : ∀ η, CDQ.CoordDataQ (Dl η) dq') (L : Set I.G.Mt)
    (Cl δ : ℝ) (j : ℕ) (ω : unitAreaLocus A) : Prop where
  mem : secAtJ I.G j ω ∈ L
  slope : SL2.aSL (-(j : ℝ)) • ω ∈ Sat11Com.LiftBd I.G (I.canonFrames FI Fl k) Cl
  al : eucl (hatV lab Dl Dq (secAtJ I.G j ω)) ≤ δ

/-- the bounds `LowAt` from the restriction -/
theorem LowV.low {FI : FlatInputs I.G}
    {Fl : ∀ k, k ≤ I.G.V.N - 2 → Cover.FlatBundle FI 0 → Cover.FlatBundle.bSub FI k} {k : ℕ}
    {dw dq dq' : ℕ} {lab : unitAreaLocus A → Measure (unitAreaLocus A)}
    {Dl : Lbl I → I.CoordData dw dq} {Dq : ∀ η, CDQ.CoordDataQ (Dl η) dq'} {L : Set I.G.Mt}
    {Cl δ : ℝ} {j : ℕ} {ω : unitAreaLocus A} (H : LowV I FI Fl k lab Dl Dq L Cl δ j ω)
    (hL : IsCompact L) (hg : ω ∈ I.G.good) : LowAt I FI Fl k (lowC I L Cl) (secAtJ I.G j ω) := by
  classical
  have hgj : SL2.aSL (-(j : ℝ)) • ω ∈ I.G.good := (I.G.smul_mem_good_iff _ _).2 hg
  have hpr : I.G.pr (secAtJ I.G j ω) = SL2.aSL (-(j : ℝ)) • ω := I.G.pr_sec _ hgj.2
  have hgq : I.G.pr (secAtJ I.G j ω) ∈ I.G.good := by rw [hpr]; exact hgj
  obtain ⟨h1, h2, h3⟩ := (exists_cptC I hL).choose_spec _ H.mem
  have hle : (exists_cptC I hL).choose ≤ lowC I L Cl := by
    unfold lowC; rw [dite_eq_left hL]; exact le_max_left _ _
  refine ⟨hgq, h1.trans hle, h2.trans hle, fun u => (h3 hgq u).1.trans
    (mul_le_mul_of_nonneg_right hle (eucl_nonneg _)), fun u => (h3 hgq u).2.trans
    (mul_le_mul_of_nonneg_right hle (eucl_nonneg _)), ?_⟩
  rw [hpr]
  exact fun v => (H.slope v).trans (mul_le_mul_of_nonneg_right
    ((le_max_left _ _).trans (le_max_right _ _)) (eucl_nonneg _))

section Closed

variable (I7 : Sec7Inputs I.G) (GD : GeomData I) (FI : FlatInputs I.G)
  (Fl : ∀ k, k ≤ I.G.V.N - 2 → Cover.FlatBundle FI 0 → Cover.FlatBundle.bSub FI k)
  (Kc : ℕ → Set (unitAreaLocus A)) (Γm Γp : ℕ → ℝ) {s ℓ : ℕ}

/-- **Almost every source of the stage has the facts of the mixed case at every visit** (tex
2457-2482, 4096-4119, 4408-4412): `SrcGood`, and `W, e ⊂ S + span(y, Ê_{ℓ+1})`, `e ⟂ W` -/
theorem ae_visFlag (hdeck : I.G.DeckPermutesComponents)
    (hRd : FlagFlow.DiagCharts I FI Fl Kc Γm Γp)
    (hgap : ∀ i ≤ (I.G.V.N - 2) / 2, Γm i + Γp i < 2 * (I.Λ i + 1))
    (hℓ : ℓ < (I.G.V.N - 2) / 2) (ν : Measure (unitAreaLocus A)) [IsProbabilityMeasure ν]
    {lab : unitAreaLocus A → Measure (unitAreaLocus A)} (hlab : IsLabelling ν lab)
    (hL : StratumDisc2.LabelData ν lab)
    (hlabE : ∀ j : ℕ, IsLabelling (ν.map fun y => SL2.aSL (-(j : ℝ)) • y) lab)
    (Pc : CaseParam.PCoord I (Lbl I) (s + ℓ) (I.G.V.r - s))
    (hPc : Top38D.PosStageData FI Fl Kc Γm Γp (mixEarlier ν) lab s ℓ Pc.D)
    (hO : ∀ᵐ η ∂((mixEarlier ν).map lab), Module.finrank ℝ (I.relStab η) = s → OrthQ I η (Pc.D η))
    (hE : ∀ᵐ η ∂((mixEarlier ν).map lab), Module.finrank ℝ (I.relStab η) = s → OrthE I η (Pc.D η))
    (Bq : Lbl I → Matrix (Fin (I.G.V.r - s)) (Fin (I.G.V.r - s - 1)) ℝ)
    {S : Set (Measure (unitAreaLocus A))} (hSm : MeasurableSet S)
    (hst : ∀ᵐ z ∂ν, lab z ∈ S → ∀ j : ℕ, MixStage FI Fl Kc Γm Γp (lab (SL2.aSL (-(j : ℝ)) • z))
      (Pc.D (lab (SL2.aSL (-(j : ℝ)) • z))))
    (hRν : ∀ᵐ z ∂(mixEarlier ν), ∀ᵐ x ∂(lab z), I.RdGood FI Fl (I.Gd57 FI Kc Γm Γp Fl) x)
    (hcν : ∀ᵐ z ∂(mixEarlier ν), ∀ᵐ x ∂(lab z), ∀ p : I.G.Mt, I.G.pr p = x →
      I.G.comp p ∈ I.G.completeC)
    (hgν : ∀ᵐ x ∂ν, x ∈ I.G.good) (hFl : ∀ k hk, Measurable (Fl k hk))
    (hRe : ∀ j : ℕ, ∀ᵐ x ∂(ν.map fun y => SL2.aSL (-(j : ℝ)) • y),
      I.RdGood FI Fl (I.Gd57 FI Kc Γm Γp Fl) x) :
    ∀ᵐ ω ∂ν, lab ω ∈ S → ∀ j : ℕ,
      ω ∈ SrcGood Pc.D (DmL Pc.D (lineJ Pc I7 GD) (measurable_lineJ Pc I7 GD) Bq) (¬ ℓ ≠ 0)
        (I.gWpos FI Fl (I.Gd57 FI Kc Γm Γp Fl) ℓ) lab j ∧
      VisFlag I FI Fl (ℓ + 1) lab Pc.D (secAtJ I.G j ω) := by
  filter_upwards [ae_srcGoodF I7 GD FI Fl Kc Γm Γp hdeck hRd hgap hℓ ν hlab hL hlabE Pc hPc hO Bq
    hSm hst hRν hcν hgν hFl hRe, ae_liftRel I7 GD FI Fl Kc Γm Γp hdeck hRd hgap hFl hℓ ν hlab hL
      hlabE Pc hPc hO hE Bq hSm hst hRν hcν hgν] with ω h1 h2 hω j
  obtain ⟨h3, h4⟩ := h1 hω j
  refine ⟨h3, h4, fun u => ?_⟩
  have h5 := (h2 hω j).orth
  set η := lab (I.G.pr (secAtJ I.G j ω)) with hη
  have h6 : ∀ i, (Pc.D η).e (secAtJ I.G j ω) ⬝ᵥ (Mw (Pc.D η) (secAtJ I.G j ω)).col i = 0 := by
    intro i
    have h7 := h5 i
    rw [hatV, hatU, smul_dotProduct, smul_eq_mul] at h7
    exact (mul_eq_zero.1 h7).resolve_left (Sat11Mix.unitS_pos _).ne'
  have e : Mw (Pc.D η) (secAtJ I.G j ω) *ᵥ u =
      ∑ i, u i • (Mw (Pc.D η) (secAtJ I.G j ω)).col i := by
    ext i
    simp [Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]
  rw [e, dotProduct_sum]
  exact Finset.sum_eq_zero fun i _ => by rw [dotProduct_smul, h6 i, smul_zero]

/-- **"At retained earlier hits all lifted slopes are bounded … These bounds lose arbitrarily little
mass … We work at late retained hits, where `|α|` is arbitrarily small"** (tex 4140-4150): one
compact set and one slope for all visits, then for every `δ > 0` a first late visit -/
theorem exists_lowV_mass [𝔐.CoverFacts] (hg : 2 ≤ g) (hκ : ∀ i, 1 ≤ κ i) (x₀ : unitAreaLocus A)
    (hμ : IsAffineInvariantMeasure (abelianPeriodDim g m) A μ)
    (herg : ErgodicSMul SL(2, ℝ) (unitAreaLocus A) μ)
    (hsupp : μ.support = closure (MulAction.orbit SL(2, ℝ) x₀))
    (hdich : BackwardMoments.SupportDichotomy g κ A 𝔐 x₀)
    (huniq : BackwardMoments.AffineUnique g κ A x₀ μ)
    (O : ∀ b, 2 * b ≤ I.G.V.N - 2 → OseledetsInput I b)
    (ν : Measure (unitAreaLocus A)) [IsProbabilityMeasure ν] (hgν : ∀ᵐ x ∂ν, x ∈ I.G.good)
    (hU : ∀ s : ℝ, ν.map (fun y => SL2.uSL s • y) = ν)
    (hheight : ∀ N ∈ 𝔐.excludedLoci x₀, ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ j : ℕ,
      ∫⁻ y, 𝔐.height hg hκ N y ∂(ν.map fun y => SL2.aSL (-(j : ℝ)) • y) ≤ C)
    (hFlm : ∀ k hk, Measurable (Fl k hk)) (hFl : I.IsCanonFlag FI ν Fl)
    (LT : Sat8Rel.LiftTail I.G ν (I.canonFrames FI Fl (ℓ + 1)))
    (hdeck : I.G.DeckPermutesComponents)
    (hRd : FlagFlow.DiagCharts I FI Fl Kc Γm Γp)
    (hgap : ∀ i ≤ (I.G.V.N - 2) / 2, Γm i + Γp i < 2 * (I.Λ i + 1))
    (hℓ : ℓ < (I.G.V.N - 2) / 2)
    {lab : unitAreaLocus A → Measure (unitAreaLocus A)} (hlab : IsLabelling ν lab)
    (hL : StratumDisc2.LabelData ν lab)
    (hlabE : ∀ j : ℕ, IsLabelling (ν.map fun y => SL2.aSL (-(j : ℝ)) • y) lab)
    (Pc : CaseParam.PCoord I (Lbl I) (s + ℓ) (I.G.V.r - s))
    (hPc : Top38D.PosStageData FI Fl Kc Γm Γp (mixEarlier ν) lab s ℓ Pc.D)
    (hO : ∀ᵐ η ∂((mixEarlier ν).map lab), Module.finrank ℝ (I.relStab η) = s → OrthQ I η (Pc.D η))
    (hE : ∀ᵐ η ∂((mixEarlier ν).map lab), Module.finrank ℝ (I.relStab η) = s → OrthE I η (Pc.D η))
    (Bq : Lbl I → Matrix (Fin (I.G.V.r - s)) (Fin (I.G.V.r - s - 1)) ℝ)
    {S : Set (Measure (unitAreaLocus A))} (hSm : MeasurableSet S) [Fact (ν (lab ⁻¹' S) ≠ 0)]
    (hst : ∀ᵐ z ∂ν, lab z ∈ S → ∀ j : ℕ, MixStage FI Fl Kc Γm Γp (lab (SL2.aSL (-(j : ℝ)) • z))
      (Pc.D (lab (SL2.aSL (-(j : ℝ)) • z))))
    (hRν : ∀ᵐ z ∂(mixEarlier ν), ∀ᵐ x ∂(lab z), I.RdGood FI Fl (I.Gd57 FI Kc Γm Γp Fl) x)
    (hcν : ∀ᵐ z ∂(mixEarlier ν), ∀ᵐ x ∂(lab z), ∀ p : I.G.Mt, I.G.pr p = x →
      I.G.comp p ∈ I.G.completeC)
    {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ (L : Set I.G.Mt) (Cl : ℝ), IsCompact L ∧ 0 ≤ Cl ∧
      ∀ δ : ℝ, 0 < δ → ∃ j₁ : ℕ, ∀ j, j₁ ≤ j → stageMeas ν lab S
      {ω | ¬ LowV I FI Fl (ℓ + 1) lab Pc.D
        (DmL Pc.D (lineJ Pc I7 GD) (measurable_lineJ Pc I7 GD) Bq) L Cl δ j ω} ≤ ε := by
  have h0 : ν (lab ⁻¹' S) ≠ 0 := Fact.out
  -- three shares
  set ε₁ := ε / 3 with hε₁
  have hε1 : ε₁ ≠ 0 := (ENNReal.div_pos hε (by norm_num)).ne'
  have hsum : ε₁ + ε₁ + ε₁ = ε := ENNReal.add_thirds ε
  have hs1 : ν (lab ⁻¹' S) * ε₁ ≠ 0 := mul_ne_zero h0 hε1
  obtain ⟨L, hLc, hLm⟩ := exists_lifts_compact hg hκ x₀ I GD ν hgν hheight
    (pos_iff_ne_zero.2 hs1)
  obtain ⟨Cs, hCs, hsl⟩ := Sat11Com.exists_liftBd I.G (I.canonFrames FI Fl (ℓ + 1)) LT hs1
  refine ⟨L, Cs, hLc, hCs, fun δ hδ => ?_⟩
  have hLR := ae_liftRel I7 GD FI Fl Kc Γm Γp hdeck hRd hgap hFlm hℓ ν hlab hL hlabE Pc hPc hO hE
    Bq hSm hst hRν hcν hgν
  obtain ⟨j₁, hj₁⟩ := exists_late_slope Pc _ _ Bq hL.meas ν hSm hLR hLc.measurableSet
    (ae_flat_ptLift I FI hg hκ x₀ hμ herg hsupp hdich huniq O ν hgν hU hheight Fl hFl
      (Nat.succ_pos ℓ) (by omega) hLc) hδ hε1
  refine ⟨j₁, fun j hj => ?_⟩
  have hae : ∀ᵐ ω ∂(stageMeas ν lab S), LiftRel lab FI Fl Pc.D
      (DmL Pc.D (lineJ Pc I7 GD) (measurable_lineJ Pc I7 GD) Bq) (ℓ + 1) j ω := by
    filter_upwards [ae_stageMeas_of_ae ν hLR, ae_stageMeas_lab_mem ν hL.meas hSm] with ω h1 h2
    exact h1 h2 j
  calc stageMeas ν lab S _ ≤ stageMeas ν lab S
        ({ω | ¬ (ω ∈ I.G.good ∧ I.G.sec ω ∈ L ∧ earlierLift I j ω ∈ L)} ∪
          ((fun x : unitAreaLocus A => SL2.aSL (-(j : ℝ)) • x) ⁻¹'
            (Sat11Com.LiftBd I.G (I.canonFrames FI Fl (ℓ + 1)) Cs)ᶜ) ∪
          {ω | secAtJ I.G j ω ∈ L ∧ ¬ SlopeLe lab Pc.D
            (DmL Pc.D (lineJ Pc I7 GD) (measurable_lineJ Pc I7 GD) Bq) δ j ω}) := by
        refine measure_mono_ae ?_
        filter_upwards [hae] with ω h1 h2
        by_contra hcon
        rw [mem_union, mem_union, not_or, not_or] at hcon
        obtain ⟨⟨k1, k2⟩, k3⟩ := hcon
        obtain ⟨-, -, g2⟩ := not_not.1 k1
        have k2' : SL2.aSL (-(j : ℝ)) • ω ∈
          Sat11Com.LiftBd I.G (I.canonFrames FI Fl (ℓ + 1)) Cs := not_not.1 k2
        have k3' : SlopeLe lab Pc.D
          (DmL Pc.D (lineJ Pc I7 GD) (measurable_lineJ Pc I7 GD) Bq) δ j ω :=
          not_not.1 fun h => k3 ⟨g2, h⟩
        exact h2 ⟨g2, k2', eucl_hatU_le _ h1.nz k3'⟩
    _ ≤ ε₁ + ε₁ + ε₁ := by
        refine (measure_union_le _ _).trans (add_le_add ((measure_union_le _ _).trans
          (add_le_add ?_ ?_)) (hj₁ j hj))
        · exact Sat14Com.stage_share h0 _ (hLm j)
        · exact Sat14Com.stage_share h0 _ (hsl j)
    _ = ε := hsum

end Closed

end Sat16Mix
end RationalBilliards
