/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.MarkedCover.RegularSectionForLaw
import RationalBilliards.Sec10_Mixed.EarlierPointRestrictions
import RationalBilliards.Sec10_Mixed.TruncationsAtSources
import RationalBilliards.Sec10_Mixed.RetainedSource

/-!
# The truncations of a mixed stage lose arbitrarily little mass

"At retained earlier hits all lifted slopes are bounded … At terminal hits truncate `v̂_Y` above,
and its absolute quotient norm away from zero. These bounds lose arbitrarily little mass … We work
at late retained hits, where `|α|` is arbitrarily small" (tex 4137–4150). `exists_srcOk_mass`: one
choice of compact sets and constants, then for every `δ > 0` a first late visit after which the
loss is at most `ε` at every visit.
-/

open MeasureTheory Set Filter Matrix ProbabilityTheory
open scoped ENNReal NNReal MatrixGroups Topology

namespace RationalBilliards
namespace Sat17Mix

open StageChartsV2 LabelMeas MixedCase Dynamics Moduli StratumCharts StageCodingV3 StratumDisc
  StratumDisc2 Thm18 Thm18.StratumInputs PatchCharts Sat9Mix Sat10Mix Sat11Mix Sat12Mix Sat13Mix
  Sat13Com Sat14Mix Sat10Inc GeomAtlas GeomCoords CoordData Sat15Com Sat15Mix Sat16Mix StageIncV3
  DiscreteAssembly MixedAssembly Sat16Com Sat8Rel Sat17Com
open Thm18.Cover Thm18.Cover.FlatBundle

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ} [hS : IsAbelianStratum g κ A]
  {𝔐 : SurfaceModel g κ A} {μ : Measure (unitAreaLocus A)} {I : StratumInputs 𝔐 μ}

/-- **What is kept of a source `ω` at the visit `j`** (tex 4137–4150): `low` (C) the compact
restriction of the earlier point with the smallness of `|α|`; `lift` the transport of `v̂`; `pw`
the terminal `W` pairs to zero with `F/G`; `up, tq, trm` (C) the truncations at the terminal point;
`term` (C) the terminal point is in a compact set -/
structure SrcOk (I7 : Sec7Inputs I.G) (GD : GeomData I) (FI : FlatInputs I.G)
    (Fl : ∀ k, k ≤ I.G.V.N - 2 → FlatBundle FI 0 → bSub FI k) {l : ℕ} (hl : l + 2 ≤ I.G.V.N - 2)
    {s ℓ : ℕ} (lab : unitAreaLocus A → Measure (unitAreaLocus A))
    (Pc : CaseParam.PCoord I (Lbl I) (s + ℓ) (I.G.V.r - s))
    (Bq : Lbl I → Matrix (Fin (I.G.V.r - s)) (Fin (I.G.V.r - s - 1)) ℝ)
    (Lo : Set I.G.Mt) (Cl : ℝ) (Lt : Set I.G.Mt) (M Mt κt δ : ℝ) (j : ℕ) (ω : unitAreaLocus A) :
    Prop where
  low : LowV I FI Fl (ℓ + 1) lab Pc.D
    (DmL Pc.D (lineJ Pc I7 GD) (measurable_lineJ Pc I7 GD) Bq) Lo Cl δ j ω
  lift : LiftRel lab FI Fl Pc.D
    (DmL Pc.D (lineJ Pc I7 GD) (measurable_lineJ Pc I7 GD) Bq) (ℓ + 1) j ω
  pw : ∀ u, pairT I FI Fl hl ω (planeAt lab Pc.D (I.G.sec ω) *ᵥ u) = 0
  up : eucl (hatV lab Pc.D (DmL Pc.D (lineJ Pc I7 GD) (measurable_lineJ Pc I7 GD) Bq)
    (I.G.sec ω)) ≤ M
  tq : eucl (termQ I FI Fl hl ω) ≤ Mt * eucl (I.wCan FI
      (Fl (l + 1) (Nat.le_of_succ_le hl)) (Fl (l + 1 + 1) hl) (τB FI ω))
  trm : ∀ {top : Prop} {p : ℕ}
    {Wst : Measure (unitAreaLocus A) → I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)}
    (D : AtlasData I.G lab Wst p) (Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)),
    p = s + ℓ + 1 →
    ω ∈ SrcGood Pc.D (DmL Pc.D (lineJ Pc I7 GD) (measurable_lineJ Pc I7 GD) Bq) top Wst lab j →
      SrcTerm D Wf Pc (measurable_lineJ Pc I7 GD) Bq κt j ω
  term : I.G.sec ω ∈ Lt

variable {I7 : Sec7Inputs I.G} {GD : GeomData I} {FI : FlatInputs I.G}
  {Fl : ∀ k, k ≤ I.G.V.N - 2 → FlatBundle FI 0 → bSub FI k} {l : ℕ} {hl : l + 2 ≤ I.G.V.N - 2}
  {s ℓ : ℕ} {lab : unitAreaLocus A → Measure (unitAreaLocus A)}
  {Pc : CaseParam.PCoord I (Lbl I) (s + ℓ) (I.G.V.r - s)}
  {Bq : Lbl I → Matrix (Fin (I.G.V.r - s)) (Fin (I.G.V.r - s - 1)) ℝ}

/-- the terminal representative vanishes with its flat coordinates -/
lemma termQ_zero {ω : unitAreaLocus A} (h : eucl (I.wCan FI (Fl (l + 1) (Nat.le_of_succ_le hl))
    (Fl (l + 1 + 1) hl) (τB FI ω)) = 0) : eucl (termQ I FI Fl hl ω) = 0 := by
  have h1 : I.wCan FI (Fl (l + 1) (Nat.le_of_succ_le hl)) (Fl (l + 1 + 1) hl) (τB FI ω) = 0 := by
    by_contra hn
    exact Sat11Mix.eucl_ne_zero hn h
  rw [termQ, h1, mulVec_zero, mulVec_zero]
  simp [eucl]

/-- **The record `SrcHit` at a kept source** (tex 4137–4201), for `δ ≤ 1` -/
theorem SrcOk.srcHit {Wst : Measure (unitAreaLocus A) → I.G.Cmp →
      Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)} {p : ℕ} {D : AtlasData I.G lab Wst p}
    {Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)} {top : Prop} {Lo : Set I.G.Mt}
    (hLo : IsCompact Lo) {Cl : ℝ} {Lt : Set I.G.Mt} {M Mt κt δ : ℝ} (hδ : δ ≤ 1) {j : ℕ}
    {ω : unitAreaLocus A} (K : SrcOk I7 GD FI Fl hl lab Pc Bq Lo Cl Lt M Mt κt δ j ω)
    (hk : ℓ + 1 = I.G.V.N - 2 - (l + 1))
    (h : ω ∈ srcV I FI Fl lab Wst Pc.D
      (DmL Pc.D (lineJ Pc I7 GD) (measurable_lineJ Pc I7 GD) Bq) top (ℓ + 1) j)
    (hp : p = s + ℓ + 1) {na : ℕ} (hna : p + 1 + 1 + (I.G.V.r - s - 1) + na = I.G.V.dV)
    {Lq : ℝ} {hLq : 0 < Lq} {Cq δm : ℝ} {Bad : ℕ → Set (unitAreaLocus A)} (bad : ω ∉ Bad j)
    (qn : I.qnPin FI Fl hl j ω ≤ Cq)
    (marg : ∀ k, δm ≤ ((RdE D GD D.hlab Pc (measurable_lineJ Pc I7 GD) Bq hLq).r
        (secAtJ I.G j ω)).2 k ∧
      ((RdE D GD D.hlab Pc (measurable_lineJ Pc I7 GD) Bq hLq).r (secAtJ I.G j ω)).2 k ≤ 1 - δm) :
    SrcHit D Wf GD Pc (measurable_lineJ Pc I7 GD) Bq hLq FI Fl hl ℓ univ Lt Cq
      (Sat15Com.cRI I.G.V * Sat15Com.cRP I.G.V * (1 + 2 * κt)) (hatC I (lowC I Lo Cl) M Mt)
      (splC I (lowC I Lo Cl)) δm Bad j ω := by
  have hL := K.low.low hLo h.1.2.1
  rw [hk] at h hL
  exact srcHit_src (by omega) h hp hna hL (K.low.al.trans hδ) K.lift K.pw K.up K.tq
    (K.trm D Wf hp h.1) bad K.term qn marg

variable (I7 GD FI Fl hl) (Kc : ℕ → Set (unitAreaLocus A)) (Γm Γp : ℕ → ℝ)

set_option maxHeartbeats 1000000 in
/-- **The truncations lose arbitrarily little mass** (tex 4140–4150) -/
theorem exists_srcOk_mass [𝔐.CoverFacts] (hg : 2 ≤ g) (hκ : ∀ i, 1 ≤ κ i) (x₀ : unitAreaLocus A)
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
    (hSecR : Sat15Com.SecRegAt I.G ν)
    (hFlm : ∀ k hk, Measurable (Fl k hk)) (hFl : I.IsCanonFlag FI ν Fl)
    (LT : Sat8Rel.LiftTail I.G ν (I.canonFrames FI Fl (ℓ + 1)))
    (hdeck : I.G.DeckPermutesComponents)
    (hRd : FlagFlow.DiagCharts I FI Fl Kc Γm Γp)
    (hgap : ∀ i ≤ (I.G.V.N - 2) / 2, Γm i + Γp i < 2 * (I.Λ i + 1))
    (hℓ : ℓ < (I.G.V.N - 2) / 2) (hℓl : ℓ = I.G.V.N - 2 - (l + 1 + 1))
    (hlab : IsLabelling ν lab) (hL : StratumDisc2.LabelData ν lab)
    (hlabE : ∀ j : ℕ, IsLabelling (ν.map fun y => SL2.aSL (-(j : ℝ)) • y) lab)
    (hPc : Top38D.PosStageData FI Fl Kc Γm Γp (mixEarlier ν) lab s ℓ Pc.D)
    (hO : ∀ᵐ η ∂((mixEarlier ν).map lab), Module.finrank ℝ (I.relStab η) = s → OrthQ I η (Pc.D η))
    (hE : ∀ᵐ η ∂((mixEarlier ν).map lab), Module.finrank ℝ (I.relStab η) = s → OrthE I η (Pc.D η))
    {S : Set (Measure (unitAreaLocus A))} (hSm : MeasurableSet S) [Fact (ν (lab ⁻¹' S) ≠ 0)]
    (hSs : ∀ η ∈ S, Module.finrank ℝ (I.relStab η) = s)
    (hst : ∀ᵐ z ∂ν, lab z ∈ S → ∀ j : ℕ, MixStage FI Fl Kc Γm Γp (lab (SL2.aSL (-(j : ℝ)) • z))
      (Pc.D (lab (SL2.aSL (-(j : ℝ)) • z))))
    (hRν : ∀ᵐ z ∂(mixEarlier ν), ∀ᵐ x ∂(lab z), I.RdGood FI Fl (I.Gd57 FI Kc Γm Γp Fl) x)
    (hcν : ∀ᵐ z ∂(mixEarlier ν), ∀ᵐ x ∂(lab z), ∀ p : I.G.Mt, I.G.pr p = x →
      I.G.comp p ∈ I.G.completeC)
    (hνC : ∀ᵐ x ∂ν, ∀ q : I.G.Mt, I.G.pr q = x → I.G.comp q ∈ I.G.completeC)
    {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ (Lo : Set I.G.Mt) (Cl : ℝ) (Lt : Set I.G.Mt) (M Mt κt : ℝ), IsCompact Lo ∧ 0 ≤ Cl ∧
      IsCompact Lt ∧ Lt ⊆ interior (fdom I.G) ∧ 0 ≤ M ∧ 0 ≤ Mt ∧ 0 ≤ κt ∧
      ∀ δ : ℝ, 0 < δ → ∃ j₁ : ℕ, ∀ j, j₁ ≤ j → stageMeas ν lab S
        {ω | ¬ SrcOk I7 GD FI Fl hl lab Pc Bq Lo Cl Lt M Mt κt δ j ω} ≤ ε := by
  have h0 : ν (lab ⁻¹' S) ≠ 0 := Fact.out
  set e := ε / 5 with he
  have he0 : e ≠ 0 := (ENNReal.div_pos hε (by norm_num)).ne'
  have hsum : e + e + e + e + e = ε := by
    have h1 : e + e + e + e + e = 5 * e := by ring
    rw [h1, he]
    exact ENNReal.mul_div_cancel (by norm_num) (by norm_num)
  have hs1 : ν (lab ⁻¹' S) * e ≠ 0 := mul_ne_zero h0 he0
  have hF := ae_flagT (I := I) (FI := FI) (Fl := Fl) hg hκ x₀ ν hgν hU hheight hFl hl
  have hPc0 : Top38D.PosStageData FI Fl Kc Γm Γp ν lab s ℓ Pc.D :=
    Sat10Mix.posStageData_zero FI Fl Kc Γm Γp hlab.1 hPc
  obtain ⟨Lo, Cl, hLo, hCl, hlow⟩ := exists_lowV_mass I7 GD FI Fl Kc Γm Γp hg hκ x₀ hμ herg hsupp
    hdich huniq O ν hgν hU hheight hFlm hFl LT hdeck hRd hgap hℓ hlab hL hlabE Pc hPc hO hE Bq hSm
    hst hRν hcν he0
  obtain ⟨κt, hκt, htrm⟩ := exists_srcTerm_mass I7 GD FI Fl Kc Γm Γp hl hℓl hℓ hFlm hdeck hRd hgap ν
    hlab hL hlabE Pc hPc hO hE Bq hSm hSs hst hRν hcν hgν hF hνC he0
  obtain ⟨Ct₀, Lt, -, -, hLt, hLtf, hLts, hLtm⟩ := hSecR.exists_compact hgν hs1
  have hsec : Measurable I.G.sec := I.G.sec_meas
  have hm1 : Measurable fun ω => eucl (hatV lab Pc.D
      (DmL Pc.D (lineJ Pc I7 GD) (measurable_lineJ Pc I7 GD) Bq) (I.G.sec ω)) :=
    (continuous_eucl.measurable).comp ((measurable_hatV Pc _ _ Bq hL.meas).comp hsec)
  obtain ⟨nM, hnM⟩ := exists_bound_mass ν hm1 (pos_iff_ne_zero.2 hs1)
  have hm2 : Measurable fun ω => eucl (termQ I FI Fl hl ω) / eucl (I.wCan FI
      (Fl (l + 1) (Nat.le_of_succ_le hl)) (Fl (l + 1 + 1) hl) (τB FI ω)) :=
    ((continuous_eucl.measurable).comp (measurable_termQ I FI Fl hl hFlm)).div
      ((continuous_eucl.measurable).comp ((I.measurable_wCan FI (hFlm _ _) (hFlm _ _)).comp
        (measurable_τB FI)))
  obtain ⟨nT, hnT⟩ := exists_bound_mass ν hm2 (pos_iff_ne_zero.2 hs1)
  have hpw := ae_pair_stage I FI Fl Kc Γm Γp hl hℓl hℓ hFlm ν hlab hL Pc hPc0 _
    (measurable_lineJ Pc I7 GD) Bq hSm hSs hF hνC
  have hLR := ae_liftRel I7 GD FI Fl Kc Γm Γp hdeck hRd hgap hFlm hℓ ν hlab hL hlabE Pc hPc hO hE
    Bq hSm hst hRν hcν hgν
  refine ⟨Lo, Cl, Lt, nM, nT, κt, hLo, hCl, hLt, hLtf, Nat.cast_nonneg _, Nat.cast_nonneg _, hκt,
    fun δ hδ => ?_⟩
  obtain ⟨j₁, hj₁⟩ := hlow δ hδ
  refine ⟨j₁, fun j hj => ?_⟩
  have hsub : ∀ᵐ ω ∂(stageMeas ν lab S), ω ∈ {ω | ¬ SrcOk I7 GD FI Fl hl lab Pc Bq Lo Cl Lt nM nT κt
      δ j ω} → ω ∈ ({ω | ¬ LowV I FI Fl (ℓ + 1) lab Pc.D
        (DmL Pc.D (lineJ Pc I7 GD) (measurable_lineJ Pc I7 GD) Bq) Lo Cl δ j ω} ∪
      {ω | ¬ ∀ (j : ℕ) {top : Prop} {p : ℕ}
        {Wst : Measure (unitAreaLocus A) → I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)}
        (D : AtlasData I.G lab Wst p) (Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)),
        p = s + ℓ + 1 →
        ω ∈ SrcGood Pc.D (DmL Pc.D (lineJ Pc I7 GD) (measurable_lineJ Pc I7 GD) Bq) top Wst lab j →
          SrcTerm D Wf Pc (measurable_lineJ Pc I7 GD) Bq κt j ω} ∪
      {ω | ¬ I.G.sec ω ∈ Lt} ∪
      {ω | (nM : ℝ) < eucl (hatV lab Pc.D
        (DmL Pc.D (lineJ Pc I7 GD) (measurable_lineJ Pc I7 GD) Bq) (I.G.sec ω))} ∪
      {ω | (nT : ℝ) < eucl (termQ I FI Fl hl ω) / eucl (I.wCan FI
        (Fl (l + 1) (Nat.le_of_succ_le hl)) (Fl (l + 1 + 1) hl) (τB FI ω))}) := by
    filter_upwards [ae_stageMeas_of_ae ν hpw, ae_stageMeas_of_ae ν hLR,
      ae_stageMeas_lab_mem ν hL.meas hSm] with ω k1 k2 k3 hω
    by_contra hn
    simp only [mem_union, not_or, mem_ofPred_eq, not_not, not_lt] at hn
    obtain ⟨⟨⟨⟨n1, n2⟩, n3⟩, n4⟩, n5⟩ := hn
    refine hω ⟨n1, k2 k3 j, (k1 k3).1, n4, ?_, fun D Wf => n2 j D Wf, n3⟩
    rcases (eucl_nonneg (I.wCan FI (Fl (l + 1) (Nat.le_of_succ_le hl)) (Fl (l + 1 + 1) hl)
      (τB FI ω))).eq_or_lt with h5 | h5
    · rw [termQ_zero h5.symm, ← h5, mul_zero]
    · exact (div_le_iff₀ h5).1 n5
  refine (measure_mono_ae hsub).trans ?_
  refine (measure_union_le _ _).trans ((add_le_add ((measure_union_le _ _).trans
    (add_le_add ((measure_union_le _ _).trans (add_le_add ((measure_union_le _ _).trans
      (add_le_add (hj₁ j hj) htrm)) ?_)) ?_)) ?_).trans hsum.le)
  · refine Sat14Com.stage_share h0 _ ((measure_mono fun ω hω => ?_).trans hLtm.le)
    exact fun h => hω (hLts _ h)
  · exact Sat14Com.stage_share h0 _ hnM
  · exact Sat14Com.stage_share h0 _ hnT

end Sat17Mix
end RationalBilliards
