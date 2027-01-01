/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec08_Matching.TerminalEndsPositive
import RationalBilliards.Sec10_Mixed.ListFromNearness
import RationalBilliards.Sec10_Mixed.DevelopedDisplacement
import RationalBilliards.Sec10_Mixed.TerminalPointsNear

/-!
# The terminal points of the rows of a mixed stage are near

Paper, tex 4339–4344.  `MixRel22.StageMixPre.NearSteps` is **proved** (`StageMixPre.nearSteps`):

* `near_calc`: the two terminal rows, `X' = (X + w)/ω` with `w = d⁻¹ T v₀` near the parameter
`z ∈ Q`
  of the row, and `Y' - k Y = d T (y' - k y)` (tex 4256–4271, 4342);
* `RowYC`: `d T u` is small for `Ω(x, u) = 0`, off a set of small mass (Lemma 5.5 in degree one,
  `Sat17Com.exists_rowY`);
* the two terminal ends are joined by a lifted segment (a clause of `prSet`, from Lemma 8.5), so a
  compactness argument in the cover gives the distance downstairs (`Sat18Mix.exists_near_term`).

The averaged loss: all points of the finitely many early visits, and the set of `RowYC` afterwards.
-/

open MeasureTheory Set Filter Matrix ProbabilityTheory
open scoped ENNReal NNReal MatrixGroups CompactlySupported Topology BoundedContinuousFunction

namespace RationalBilliards
namespace MixRel22

open StageChartsV2 StageForecastV3
open StageMixedV7 StageMixedV8 StageGraphObjs LabelMeas
open MixedForecast MixedCase StratumMixed MixedAssembly StageMixedV6
open Dynamics Moduli StratumCharts StageCodingV3 StageIncV3 StageLossV4
open StratumSkel StratumDisc StratumDisc2 ExperimentCore DiscreteAssembly StratumExp Thm18
  Thm18.StratumInputs Meas77 StageTestsV4 StageGoodBlocks StageDiscV7
open ForecastWire StageMixRelV9 CDQ DiscreteBuilder
open DiscreteLoss PatchCharts DiscreteBuilder21 MixRel21 Sat7Mix Sat8Mix Sat9Mix Sat10Mix Sat11Mix
  Sat14Mix Sat15Mix Sat16Mix Sat17Mix
open Sat10Inc (atl)
open DiscreteBuilder22
open Thm18.CanonData Thm18.GeomCoords Thm18.Stage717 Sheets717 GeomIn717 Thm18.MixedLine

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)} {𝔐 : SurfaceModel g κ A}

open Sat17Mix RelLists76
open Sat10Inc (ELab bwd)
open Sat18Mix
open scoped InnerProductSpace

section Calc

variable {I : StratumInputs 𝔐 μ}

/-- **the second rows contract toward the line of `Y` off a set of small mass** (proved:
`Sat17Com.exists_rowY`; tex 1782–1810, 3143–3146, 4342): for `Ω(x, u) = 0`, `e^{-j} T u` is
exponentially small, for the earlier and the terminal lift in the compact set `L` -/
def RowYC (I : StratumInputs 𝔐 μ) (ν : Measure (unitAreaLocus A)) (L : Set I.G.Mt) : Prop :=
  ∀ ε : ℝ≥0∞, ε ≠ 0 → ∃ (Cy ε₂ : ℝ) (j₀ : ℕ) (Bad : ℕ → Set (unitAreaLocus A)), 0 ≤ Cy ∧ 0 < ε₂ ∧
    (∀ j, j₀ ≤ j → ν (Bad j) ≤ ε) ∧
    ∀ (j : ℕ) (Y : unitAreaLocus A), Y ∉ Bad j → ∀ p ∈ L, I.G.pr p ∈ I.G.good →
      Y = SL2.aSL (j : ℝ) • I.G.pr p → I.G.sec Y ∈ L →
      ∀ u, I.G.V.Ωf (I.G.dev p).1 u = 0 →
        Real.exp (-(j : ℝ)) * ‖I.G.ρ (Sat13Rel.trMat I.G j p)⁻¹ u‖ ≤
          Cy * Real.exp (-(ε₂ * j)) * ‖u‖

/-- **the terminal rows of a corrected pair** (tex 4256–4271, 4342) -/
theorem near_calc {K : DiscreteConstants} (hd : K.d = I.G.V.dV) {ω ω' : unitAreaLocus A} {j : ℕ}
    (hω : ω ∈ I.G.good) (hω' : ω' ∈ I.G.good)
    (hT : Sat13Rel.trMat I.G j (Sat10Inc.secAtJ I.G j ω') =
      Sat13Rel.trMat I.G j (Sat10Inc.secAtJ I.G j ω)) {v : Fin I.G.V.dV → ℝ} {om k : ℝ}
    (h1 : (I.G.dev (Sat10Inc.secAtJ I.G j ω')).1 =
      om⁻¹ • ((I.G.dev (Sat10Inc.secAtJ I.G j ω)).1 + v))
    {Q : Submodule ℝ (En K.d)} {T' : En K.d ≃L[ℝ] En K.d}
    (hT' : ∀ v, T' (toEn I.G hd v) = toEn I.G hd (I.G.ρ (γint I.G j 0 ω) v)) {f : En K.d}
    (hf : f ∈ Q) {e₁ r M : ℝ} (hfe : ‖(dj j)⁻¹ • T' (toEn I.G hd v) - f‖ ≤ e₁)
    (hom : |om - k| ≤ r) (hk1 : 1 / 2 ≤ k) (hk2 : k ≤ 3 / 2) (hr : r ≤ 1 / 4)
    (hM : eucl (I.G.dev (I.G.sec ω)).1 ≤ M) (hM' : eucl (I.G.dev (I.G.sec ω')).1 ≤ M)
    {z : Fin I.G.V.dV → ℝ} (hz : toEn I.G hd z = Q.starProjection
      (k • toEn I.G hd (I.G.dev (I.G.sec ω')).1 - toEn I.G hd (I.G.dev (I.G.sec ω)).1)) :
    ∃ w : Fin I.G.V.dV → ℝ,
      (I.G.dev (I.G.sec ω')).1 = om⁻¹ • ((I.G.dev (I.G.sec ω)).1 + w) ∧ ‖w‖ ≤ 3 * M ∧
      ‖w - z‖ ≤ e₁ + 2 * (r * M) ∧
      (I.G.dev (I.G.sec ω')).2 - k • (I.G.dev (I.G.sec ω)).2 =
        Real.exp (-(j : ℝ)) • I.G.ρ (Sat13Rel.trMat I.G j (Sat10Inc.secAtJ I.G j ω))⁻¹
          ((I.G.dev (Sat10Inc.secAtJ I.G j ω')).2 -
            k • (I.G.dev (Sat10Inc.secAtJ I.G j ω)).2) := by
  have hb : ∀ {x : unitAreaLocus A}, x ∈ I.G.good →
      I.G.pr (Sat10Inc.secAtJ I.G j x) = SL2.aSL (-(j : ℝ)) • x := fun {x} hx =>
    I.G.pr_sec _ ((I.G.smul_mem_good_iff _ _).2 hx).2
  have hb2 : ∀ {x : unitAreaLocus A}, x ∈ I.G.good →
      SL2.aSL (j : ℝ) • I.G.pr (Sat10Inc.secAtJ I.G j x) = x := fun {x} hx => by
    rw [hb hx, smul_smul, SL2.aSL_mul, add_neg_cancel, SL2.aSL_zero, one_smul]
  obtain ⟨r1, r2⟩ := Sat17Com.rows_pair (j := j) (p := Sat10Inc.secAtJ I.G j ω)
    (p' := Sat10Inc.secAtJ I.G j ω') (by rw [hb hω]; exact (I.G.smul_mem_good_iff _ _).2 hω)
    (by rw [hb hω']; exact (I.G.smul_mem_good_iff _ _).2 hω') hT h1 k
  rw [hb2 hω, hb2 hω'] at r1 r2
  set X := (I.G.dev (I.G.sec ω)).1 with hX
  set X' := (I.G.dev (I.G.sec ω')).1 with hX'
  set w := Real.exp j • I.G.ρ (Sat13Rel.trMat I.G j (Sat10Inc.secAtJ I.G j ω))⁻¹ v with hw
  have hom1 := abs_le.1 hom
  have hom0 : om ≠ 0 := by
    have : 0 < om := by linarith
    exact this.ne'
  have hM0 : 0 ≤ M := (eucl_nonneg _).trans hM
  have hr0 : 0 ≤ r := (abs_nonneg _).trans hom
  have hwX : w = om • X' - X := by
    rw [r1, smul_smul, mul_inv_cancel₀ hom0, one_smul, add_sub_cancel_left]
  have hn : ∀ u : Fin I.G.V.dV → ℝ, ‖u‖ ≤ ‖toEn I.G hd u‖ := fun u => by
    rw [Sat14Mix.norm_toEn]; exact Sat14Com.norm_le_eucl u
  have hnX : ‖toEn I.G hd X‖ ≤ M := by rw [Sat14Mix.norm_toEn]; exact hM
  have hnX' : ‖toEn I.G hd X'‖ ≤ M := by rw [Sat14Mix.norm_toEn]; exact hM'
  refine ⟨w, r1, ?_, ?_, r2⟩
  · refine (hn _).trans ?_
    rw [hwX, map_sub, map_smul]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, Real.norm_eq_abs]
    have : |om| ≤ 2 := abs_le.2 ⟨by linarith, by linarith⟩
    nlinarith [mul_le_mul this hnX' (norm_nonneg _) zero_le_two]
  · refine (hn _).trans ?_
    have e1 : toEn I.G hd w = (dj j)⁻¹ • T' (toEn I.G hd v) := by
      rw [hT', Sat16Mix.γint_visit hω, hw, map_smul]
      congr 1
      show Real.exp j = (Real.exp (-(j : ℝ)))⁻¹
      rw [Real.exp_neg, inv_inv]
    set U := k • toEn I.G hd X' - toEn I.G hd X with hU
    have e2 : ‖toEn I.G hd w - U‖ ≤ r * M := by
      have : toEn I.G hd w - U = (om - k) • toEn I.G hd X' := by
        rw [hwX, map_sub, map_smul, hU, sub_smul]; abel
      rw [this, norm_smul, Real.norm_eq_abs]
      exact mul_le_mul hom hnX' (norm_nonneg _) hr0
    have e3 := norm_sub_starProjection_le Q U hf
    have e4 : ‖U - f‖ ≤ r * M + e₁ := by
      have : U - f = -(toEn I.G hd w - U) + ((dj j)⁻¹ • T' (toEn I.G hd v) - f) := by
        rw [← e1]; abel
      rw [this]
      exact (norm_add_le _ _).trans (add_le_add (by rwa [norm_neg]) hfe)
    have e5 : toEn I.G hd (w - z) = (toEn I.G hd w - U) + (U - Q.starProjection U) := by
      rw [map_sub, hz]; abel
    rw [e5]
    refine (norm_add_le _ _).trans ?_
    linarith

/-- the exceptional points: all points at the visits before `J`, afterwards the points whose
terminal
point is in the exceptional set of `RowYC` (tex 4291–4293, 4343–4344) -/
noncomputable def excY {Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)} {p : ℕ}
    (P : PlaqueAtlas I.G Wf p) (ν : Measure (unitAreaLocus A)) (J : ℕ)
    (Bad : ℕ → Set (unitAreaLocus A)) (j : ℕ) : Set ((ℕ × P.𝒜) × (Fin p → ℝ)) :=
  if j < J then univ else PlaqueAtlasT.toZero P j ⁻¹' toMeasurable ν (Bad j)

lemma measurableSet_excY {Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)} {p : ℕ}
    (P : PlaqueAtlas I.G Wf p) (ν : Measure (unitAreaLocus A)) (J : ℕ)
    (Bad : ℕ → Set (unitAreaLocus A)) (j : ℕ) : MeasurableSet (excY P ν J Bad j) := by
  unfold excY
  split_ifs
  · exact MeasurableSet.univ
  · exact PlaqueAtlasT.measurable_toZero P j (measurableSet_toMeasurable _ _)

/-- **the averaged loss is small** (Convention 8.1): finitely many visits cost `o(1)` -/
theorem excY_mass {Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)} {p : ℕ}
    (P : PlaqueAtlas I.G Wf p) {ν : Measure (unitAreaLocus A)} [IsFiniteMeasure ν]
    (hνM : ν (μ.support)ᶜ = 0)
    (hνC : ∀ᵐ x ∂ν, ∀ q : I.G.Mt, I.G.pr q = x → I.G.comp q ∈ I.G.completeC)
    {ρ : Measure (unitAreaLocus A)} [IsFiniteMeasure ρ] {c₀ : ℝ≥0∞} (hρ : ρ ≤ c₀ • ν) (j₀ : ℕ)
    {J : ℕ} {Bad : ℕ → Set (unitAreaLocus A)} {ε : ℝ≥0∞} (hB : ∀ j, J ≤ j → ν (Bad j) ≤ ε)
    {m : ℝ} (hm : 0 < m) (hε : c₀ * ε ≤ ENNReal.ofReal (m / 2)) :
    ∀ᶠ N : ℕ in atTop, ∑ j ∈ (Finset.Icc 1 N).filter (fun j => j₀ ≤ j),
      ρ.map (PlaqueAtlasT.earlyPt P j) (excY P ν J Bad j) ≤ N * ENNReal.ofReal m := by
  have hm2 : ENNReal.ofReal (m / 2) ≠ 0 := (ENNReal.ofReal_pos.2 (half_pos hm)).ne'
  have hfin : (J : ℝ≥0∞) * ρ univ ≠ ∞ :=
    ENNReal.mul_ne_top (ENNReal.natCast_ne_top J) (measure_ne_top _ _)
  obtain ⟨N₀, hN₀⟩ := ENNReal.exists_nat_mul_gt hm2 hfin
  have h1 : ∀ j, ρ.map (PlaqueAtlasT.earlyPt P j) (excY P ν J Bad j) ≤
      (if j < J then ρ univ else 0) + ENNReal.ofReal (m / 2) := by
    intro j
    by_cases hj : j < J
    · rw [ite_eq_left hj]
      refine (measure_mono (subset_univ _)).trans ?_
      rw [Measure.map_apply (PlaqueAtlasT.measurable_earlyPt P j) MeasurableSet.univ, preimage_univ]
      exact le_self_add
    · rw [ite_eq_right hj, zero_add, Measure.map_apply (PlaqueAtlasT.measurable_earlyPt P j)
        (measurableSet_excY P ν J Bad j)]
      refine (hρ _).trans ?_
      rw [_root_.smul_apply, smul_eq_mul]
      refine (mul_le_mul_right ?_ c₀).trans hε
      have hsub : PlaqueAtlasT.earlyPt P j ⁻¹' excY P ν J Bad j ⊆ toMeasurable ν (Bad j) ∪
          {ω | PlaqueAtlasT.earlyPt P j ω ∉ PlaqueAtlasT.hitReg P j} := by
        intro ω hω
        by_cases h : PlaqueAtlasT.earlyPt P j ω ∈ PlaqueAtlasT.hitReg P j
        · refine Or.inl ?_
          change PlaqueAtlasT.earlyPt P j ω ∈ excY P ν J Bad j at hω
          rw [excY, ite_eq_right hj] at hω
          change PlaqueAtlasT.toZero P j (PlaqueAtlasT.earlyPt P j ω) ∈ toMeasurable ν (Bad j) at hω
          rwa [PlaqueAtlasT.toZero_earlyPt P j ω h] at hω
        · exact Or.inr h
      refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
      rw [show ν {ω | PlaqueAtlasT.earlyPt P j ω ∉ PlaqueAtlasT.hitReg P j} = 0 from
        PlaqueAtlasT.earlyPt_mem_ae P ν hνM hνC j, add_zero, measure_toMeasurable]
      exact hB j (not_lt.1 hj)
  filter_upwards [eventually_ge_atTop N₀] with N hN
  have h2 : ∑ j ∈ (Finset.Icc 1 N).filter (fun j => j₀ ≤ j), (if j < J then ρ univ else 0) ≤
      J * ρ univ := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    refine mul_le_mul_left ?_ _
    have : (((Finset.Icc 1 N).filter fun j => j₀ ≤ j).filter fun j => j < J) ⊆ Finset.range J :=
      fun j hj => Finset.mem_range.2 (Finset.mem_filter.1 hj).2
    exact_mod_cast (Finset.card_le_card this).trans (Finset.card_range J).le
  have h3 : ∑ _j ∈ (Finset.Icc 1 N).filter (fun j => j₀ ≤ j), ENNReal.ofReal (m / 2) ≤
      N * ENNReal.ofReal (m / 2) := by
    rw [Finset.sum_const, nsmul_eq_mul]
    refine mul_le_mul_left ?_ _
    exact_mod_cast (Finset.card_filter_le _ _).trans (by simp)
  calc _ ≤ ∑ j ∈ (Finset.Icc 1 N).filter (fun j => j₀ ≤ j),
        ((if j < J then ρ univ else 0) + ENNReal.ofReal (m / 2)) := Finset.sum_le_sum fun j _ => h1
            j
    _ ≤ J * ρ univ + N * ENNReal.ofReal (m / 2) := by
        rw [Finset.sum_add_distrib]; exact add_le_add h2 h3
    _ ≤ N * ENNReal.ofReal (m / 2) + N * ENNReal.ofReal (m / 2) := by
        refine add_le_add (hN₀.le.trans (mul_le_mul_left ?_ _)) le_rfl
        exact_mod_cast hN
    _ = _ := by
        rw [← mul_add, ← ENNReal.ofReal_add (half_pos hm).le (half_pos hm).le, add_halves]

end Calc

section Steps

variable {I : StratumInputs 𝔐 μ} {Fm : I.RelModelIn} {GD : GeomData I}
    {FI : FlatInputs I.G}
    {Fl : ∀ k, k ≤ I.G.V.N - 2 → Cover.FlatBundle FI 0 → Cover.FlatBundle.bSub FI k} {l : ℕ}
    {hl : l + 2 ≤ I.G.V.N - 2}
    {lab : unitAreaLocus A → Measure (unitAreaLocus A)}
    {Wst : Measure (unitAreaLocus A) → I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)} {p : ℕ}
    {D : GeomAtlas.AtlasData I.G lab Wst p}
    {Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)}
    {ν : Measure (unitAreaLocus A)} [IsFiniteMeasure ν] {hνM : ν (μ.support)ᶜ = 0}
    {hνC : ∀ᵐ x ∂ν, ∀ q : I.G.Mt, I.G.pr q = x → I.G.comp q ∈ I.G.completeC}
    {hL : LabelData ν lab}
    {S : Set (Measure (unitAreaLocus A))} {hS : MeasurableSet S} [Fact (ν (lab ⁻¹' S) ≠ 0)]
    {E : Set (unitAreaLocus A)} {K : MixedConstants} {Irt lamI lamJ γ bud : ℝ} {h : ℕ}
    {dw dq : ℕ} {Pc : CaseParam.PCoord I (Lbl I) dw dq}
    {lq : Lbl I → I.G.Cmp × (Fin I.G.V.dV → ℝ) → Fin dq → ℝ}
    {hlq : Measurable fun x : Lbl I × (I.G.Cmp × (Fin I.G.V.dV → ℝ)) => lq x.1 x.2}
    {Bq : Lbl I → Matrix (Fin dq) (Fin (dq - 1)) ℝ} {hBq : Measurable Bq} {UseFr : Prop}
    {εb : ℝ≥0∞} {εI Cret lamB Cm : ℝ} {Is7 : Sec7Inputs I.G} {hdw : p = dw + 1}
    {Gd : Set (unitAreaLocus A)}
    {HS : StageSrc D GD hL.meas Pc lq hlq Bq (¬ UseFr) ν S Gd} {εg : ℝ≥0∞}
    {Gr : Sat10Rel.StageGraph Fm ν lab S εg}
    (T : StageMixPre I Fm GD FI Fl hl D Wf ν hνM hνC hL S hS E K Irt lamI lamJ γ bud h Pc lq hlq
      Bq hBq UseFr εb εI Cret lamB Cm Is7 hdw Gd HS Gr)

variable {T}

set_option maxHeartbeats 3200000 in
/-- **one row** (tex 4339–4344): the correction is small (`r`), the approximation (mixeddisp) holds
at the
level `e₁`, the second rows contract by the factor `η`, and the two numbers are below the `δ` of the
compactness argument; then the terminal points of the row are near -/
theorem StageMixPre.nearRow_of {i : Fin T.Qp.Kp} {Eg : ℕ → Set ((ℕ × (atl D Wf).𝒜) × (Fin p → ℝ))}
    {Exc : ℕ → ℕ → Set ((ℕ × (atl D Wf).𝒜) × (Fin p → ℝ))} {N j : ℕ}
    {ll : (ℤ × (ℕ × ELab I p)) × (ℕ × (atl D Wf).𝒜)} {t : Fin (p + 1) → ℝ}
    (hBon : BadOn (atl D Wf) Gr T.Bad)
    (hGv : ∀ ω ∈ Gd, ∀ j, ω ∈ srcV I FI Fl lab Wst Pc.D (DmL Pc.D lq hlq Bq) (¬ UseFr)
      (iM I.G.V.N l) j)
    (h : (ll, t) ∈ T.Rows i Eg Exc N j) (hj : T.jl₀ ≤ j) (hp1 : p + 1 ≤ I.G.V.dV - 1)
    (hφM : ∀ N, T.Qp.Φg i N j = Sat16Com.PhiM D Wf GD Pc hlq Bq hp1 T.Qp.hLq j)
    (hiso : ∀ v ∈ I.G.V.K, ∀ w ∈ I.G.V.K,
      Sat10Len.relP I.G.V v ⬝ᵥ Sat10Len.relP I.G.V w = v ⬝ᵥ w)
    {T' : En K.d ≃L[ℝ] En K.d} {v₀ f : En K.d}
    (hT' : ∀ v, T' (toEn I.G T.hd v) =
      toEn I.G T.hd (I.G.ρ (γint I.G j 0 (zrP T.Qp.R j (ll.1.2, t))) v))
    (hv₀ : EqV (T.Geo j ((ll.1.1, glE D Wf Pc.D (DmL Pc.D lq hlq Bq) ll.1.2), ll.2))
          (T.Obj.Δ₀ j ((ll.1.1, glE D Wf Pc.D (DmL Pc.D lq hlq Bq) ll.1.2), ll.2))
          (T.Obj.α j (glE D Wf Pc.D (DmL Pc.D lq hlq Bq) ll.1.2)) (dj j)
          (cubeRow (T.Qp.X₀p ll.1.2) (T.Qp.Wrp ll.1.2) t) T' v₀)
    {b₀ e₁ r M η δ e Cw : ℝ} (hb : ‖v₀‖ ≤ b₀)
    (hf : f ∈ (T.Geo j ((ll.1.1, glE D Wf Pc.D (DmL Pc.D lq hlq Bq) ll.1.2), ll.2)).Qf)
    (hfe : ‖(dj j)⁻¹ • T' v₀ - f‖ ≤ e₁)
    (hr : ‖omCLM (omK (K := K.dc) I.G T.hd)‖ * b₀ * |T.y'B| ≤ r) (hr1 : r ≤ 1 / 4) (hrδ : r ≤ δ)
    (hδ1 : e₁ + 2 * (r * M) ≤ δ) (hCw : 3 * M ≤ Cw) (hη0 : 0 ≤ η) (hη : η * (|T.y'B| + 2 * M) ≤ δ)
    {L' : Set I.G.Mt} (hL1 : I.G.sec (zrP T.Qp.R j (ll.1.2, t)) ∈ L')
    (hL2 : I.G.sec (prP T.Qp i N j (zrP T.Qp.R j (ll.1.2, t), ll.2)) ∈ L')
    (hL3 : Sat10Inc.secAtJ I.G j (zrP T.Qp.R j (ll.1.2, t)) ∈ L')
    (hM : ∀ q ∈ L', eucl (I.G.dev q).1 ≤ M ∧ eucl (I.G.dev q).2 ≤ M)
    (hrow : ∀ u, I.G.V.Ωf (I.G.dev (Sat10Inc.secAtJ I.G j (zrP T.Qp.R j (ll.1.2, t)))).1 u = 0 →
      Real.exp (-(j : ℝ)) * ‖I.G.ρ (Sat13Rel.trMat I.G j
        (Sat10Inc.secAtJ I.G j (zrP T.Qp.R j (ll.1.2, t))))⁻¹ u‖ ≤ η * ‖u‖)
    (Hδ : ∀ q₁ ∈ L', ∀ q₂ ∈ L', I.G.pr q₁ ∈ Prod.snd '' Gr.Γg → Sat17Com.LiftSeg q₁ q₂ →
      ∀ (k ω : ℝ) (w : Fin I.G.V.dV → ℝ) (z : EuclideanSpace ℝ (Fin Fm.dk)),
        k ∈ Icc (1 / 2 : ℝ) 2 → |ω - k| ≤ δ → ‖w‖ ≤ Cw →
        (I.G.dev q₂).1 = ω⁻¹ • ((I.G.dev q₁).1 + w) → ‖(I.G.dev q₂).2 - k • (I.G.dev q₁).2‖ ≤ δ →
        ‖w - (Fm.eK z : I.G.V.K)‖ ≤ δ →
        Sat10Rel.dU (g := g) (κ := κ) A (SL2.aSL (-Real.log k) • Fm.J.map (Fm.eK z, I.G.pr q₁))
          (I.G.pr q₂) ≤ e) :
    T.NearRow i e N j ll t := by
  obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11⟩ := StageMixPre.row_facts hBon h
  have hz : (zrP T.Qp.R j (ll.1.2, t), ll.2) ∈ prSet T.Qp i N j := h.2.2.2.2.2.2.2.2.2.2
  obtain ⟨hg1, -⟩ := StageMixPre.row_graph hBon h
  have hpart := StageMixPre.row_partner hBon hGv h hj hp1 (hφM N) hiso (StageMixPre.row_cel h) hT'
    hv₀
  have hω : rowSrc T.Qp ll.1.2 t = zrP T.Qp.R j (ll.1.2, t) := by
    show zrP T.Qp.R ll.1.2.1 (ll.1.2, t) = _
    rw [f1]
  have hP : prP T.Qp i 0 ll.1.2.1 (rowSrc T.Qp ll.1.2 t, ll.2) =
      prP T.Qp i N j (zrP T.Qp.R j (ll.1.2, t), ll.2) := by
    rw [hω, f1, prP_congr ((hφM 0).trans (hφM N).symm)]
  have hs : Sat10Inc.secAtJ I.G j (prP T.Qp i N j (zrP T.Qp.R j (ll.1.2, t), ll.2)) =
    prQ T.Qp i N j (zrP T.Qp.R j (ll.1.2, t), ll.2) := secAtJ_prP hz
  have hlr : labRow I.G (atl D Wf) ll.2 = (I.G.dev (Sat10Inc.secAtJ I.G j
      (prP T.Qp i N j (zrP T.Qp.R j (ll.1.2, t), ll.2)))).2 := by
    rw [hs]; exact labRow_eq_prQ hz
  have hT2 : Sat13Rel.trMat I.G j (Sat10Inc.secAtJ I.G j
      (prP T.Qp i N j (zrP T.Qp.R j (ll.1.2, t), ll.2))) =
      Sat13Rel.trMat I.G j (Sat10Inc.secAtJ I.G j (zrP T.Qp.R j (ll.1.2, t))) := by
    rw [hs]; exact hz.2.2.1
  have hk0 := hz.2.2.2.2.2.2.2.1
  have hSeg := hz.2.2.2.2.2.2.2.2.2
  rw [← hs] at hk0
  set ω := zrP T.Qp.R j (ll.1.2, t) with hωd
  set ω' := prP T.Qp i N j (ω, ll.2) with hω'd
  set k := I.G.V.Ωf (rows I.G j ω).1 (I.G.dev (Sat10Inc.secAtJ I.G j ω')).2 with hk
  have hk1 := abs_le.1 hk0
  have hkp : 0 < k := by linarith
  have hform : omCLM (omK (K := K.dc) I.G T.hd) (cubeRow (T.Qp.X₀p ll.1.2) (T.Qp.Wrp ll.1.2) t)
      (toEn I.G T.hd (labRow I.G (atl D Wf) ll.2)) = k := by
    rw [f3, hlr, form_toEn]
  have hbk : Sat17Mix.rowB T.Qp ll.1.2 ll.2 t = -Real.log k := by
    unfold Sat17Mix.rowB
    exact congrArg (fun x => -Real.log x) hform
  have hexp : Real.exp (-Sat17Mix.rowB T.Qp ll.1.2 ll.2 t) = k := by
    rw [hbk, neg_neg, Real.exp_log hkp]
  have hlam : ‖toEn I.G T.hd (labRow I.G (atl D Wf) ll.2)‖ ≤ |T.y'B| := by
    rw [Sat14Mix.norm_toEn]; exact f11.trans (le_abs_self _)
  set om := omCLM (omK (K := K.dc) I.G T.hd)
    (cubeRow (T.Qp.X₀p ll.1.2) (T.Qp.Wrp ll.1.2) t + v₀)
      (toEn I.G T.hd (labRow I.G (atl D Wf) ll.2)) with hom
  have homk : |om - k| ≤ r := by
    have e1 : om - k = omCLM (omK (K := K.dc) I.G T.hd) v₀
        (toEn I.G T.hd (labRow I.G (atl D Wf) ll.2)) := by
      rw [hom, map_add, _root_.add_apply, hform, add_sub_cancel_left]
    have hb0 : 0 ≤ b₀ := (norm_nonneg v₀).trans hb
    rw [e1, ← Real.norm_eq_abs]
    refine (ContinuousLinearMap.le_opNorm₂ _ _ _).trans (le_trans ?_ hr)
    gcongr
  set v := (toEn I.G T.hd).symm v₀ with hv
  have hvv : toEn I.G T.hd v = v₀ := LinearEquiv.apply_symm_apply _ _
  have h1 : (I.G.dev (Sat10Inc.secAtJ I.G j ω')).1 =
      om⁻¹ • ((I.G.dev (Sat10Inc.secAtJ I.G j ω)).1 + v) := by
    refine (toEn I.G T.hd).injective ?_
    rw [map_smul, map_add, hvv]
    refine hpart.trans ?_
    rw [f3]
    rfl
  have hq : rowZq T.Qp i ll.1.2 ll.2 t ∈ QL D Wf Pc.D (DmL Pc.D lq hlq Bq) T.hd
      (glE D Wf Pc.D (DmL Pc.D lq hlq Bq) ll.1.2) := by
    rw [rowZq_eq]; exact Submodule.starProjection_apply_mem _ _
  obtain ⟨c, hc⟩ := mem_QL D Wf Pc.D (DmL Pc.D lq hlq Bq) T.hd hq
  have hKc : rowZq T.Qp i ll.1.2 ll.2 t ∈ StageGraphObjs.Kc I.G T.hd := by
    rw [hc]; exact ⟨_, ⟨_, MixGeo.qK f7 c, rfl⟩, rfl⟩
  have hzz : toEn I.G T.hd ((Fm.eK (mixPr T.Qp Fm i ll t).2 : I.G.V.K) : Fin I.G.V.dV → ℝ) =
      (QL D Wf Pc.D (DmL Pc.D lq hlq Bq) T.hd
        (glE D Wf Pc.D (DmL Pc.D lq hlq Bq) ll.1.2)).starProjection
        (k • toEn I.G T.hd (I.G.dev (I.G.sec ω')).1 - toEn I.G T.hd (I.G.dev (I.G.sec ω)).1) := by
    have e1 : Sat15Rel.incL Fm T.hd (mixPr T.Qp Fm i ll t).2 = rowZq T.Qp i ll.1.2 ll.2 t :=
      Sat15Rel.incL_prL Fm T.hd hKc
    rw [Sat15Rel.incL_apply] at e1
    refine Eq.trans e1 ?_
    rw [rowZq_eq]
    congr 1
    rw [rowD, hexp, hP, hω, Sat12Mix.rows_zero, Sat12Mix.rows_zero]
  obtain ⟨w, w1, w2, w3, w4⟩ := near_calc T.hd f4 f5 hT2 h1
    (Q := QL D Wf Pc.D (DmL Pc.D lq hlq Bq) T.hd (glE D Wf Pc.D (DmL Pc.D lq hlq Bq) ll.1.2)) hT'
    (f := f) (e₁ := e₁) (r := r) (by rw [QL_eq]; exact hf) (by rw [hvv]; exact hfe) homk
    (by linarith) (by linarith) hr1 (hM _ hL1).1 (hM _ hL2).1 hzz
  have hprω : I.G.pr (I.G.sec ω) = ω := I.G.pr_sec _ f4.2
  have hprω' : I.G.pr (I.G.sec ω') = ω' := I.G.pr_sec _ f5.2
  have hM0 : 0 ≤ M := (eucl_nonneg _).trans (hM _ hL1).1
  have hy2 : ‖(I.G.dev (I.G.sec ω')).2 - k • (I.G.dev (I.G.sec ω)).2‖ ≤ δ := by
    rw [w4, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
    refine (hrow _ ?_).trans (le_trans (mul_le_mul_of_nonneg_left ?_ hη0) hη)
    · have h6 : I.G.V.Ωf (I.G.dev (Sat10Inc.secAtJ I.G j ω)).1
        (I.G.dev (Sat10Inc.secAtJ I.G j ω)).2 = 1 := I.G.dev_area _
      rw [map_sub, map_smul, h6, smul_eq_mul, mul_one]
      exact sub_self _
    · refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
      · refine (Sat14Com.norm_le_eucl _).trans ?_
        rw [← hlr, ← Sat14Mix.norm_toEn (I := I) T.hd]; exact hlam
      · rw [norm_smul, Real.norm_of_nonneg hkp.le]
        have h7 := (Sat14Com.norm_le_eucl (I.G.dev (Sat10Inc.secAtJ I.G j ω)).2).trans (hM _ hL3).2
        have h8 : k ≤ 2 := by linarith
        exact mul_le_mul h8 h7 (norm_nonneg _) zero_le_two
  have hfin := Hδ _ hL1 _ hL2 (by rw [hprω]; exact ⟨_, hg1, rfl⟩) hSeg k om w
    (mixPr T.Qp Fm i ll t).2 ⟨by linarith, by linarith⟩ (homk.trans hrδ) (w2.trans hCw) w1 hy2
    (w3.trans hδ1)
  rw [hprω, hprω', ← hbk] at hfin
  refine ⟨?_, hfin⟩
  show |Sat17Mix.rowB T.Qp ll.1.2 ll.2 t| ≤ 1
  rw [hbk, abs_neg, abs_le]
  constructor
  · rw [Real.le_log_iff_exp_le hkp]
    have h3 : Real.exp (-1) ≤ 1 / 2 := by
      rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
      have := Real.add_one_le_exp (1 : ℝ)
      norm_num
      linarith
    linarith
  · have h3 := Real.log_le_sub_one_of_pos hkp
    linarith

set_option maxHeartbeats 3200000 in
/-- **the terminal comparison at the rows of a mixed stage** (tex 4339–4344): `NearSteps` holds.
Hypotheses, all proved at the top: the compact lifts (`hLift, hBon`), the good sources (`hGd`), the
frames (`hιs, hFA, hiso`), the angle (`hAng`), the partner map of the patches (`hφM`), the
contraction of
the second rows (`hY`).  Order of the constants: `L, Λ, G_c`; the level `e`; the loss `m`; then the
`δ` of the compactness argument, the errors `b₀, e₁`, and the first late visit; the bins of the
tests
are fixed before all of them -/
theorem StageMixPre.nearSteps {L : Set I.G.Mt} (hLc : IsCompact L) {Ct : TermNum}
    (hLift : ∀ j, T.jl₀ ≤ j → ∀ ω,
      (stageCR (atl D Wf) ν hνM hνC lab S (T.Z.toV2 T.Bst)).ι j ω ∈ PlaqueAtlasT.hitReg (atl D Wf) j
          →
      (stageCR (atl D Wf) ν hνM hνC lab S (T.Z.toV2 T.Bst)).ι j ω ∈
        (stageCR (atl D Wf) ν hνM hνC lab S (T.Z.toV2 T.Bst)).Rt →
      (stageCR (atl D Wf) ν hνM hνC lab S (T.Z.toV2 T.Bst)).ι j ω ∉ T.Bad →
        LiftBd I FI Fl hl T.hd lab Pc.D (DmL Pc.D lq hlq Bq) L Ct j ω)
    (hBon : BadOn (atl D Wf) Gr T.Bad) (hιs : Sat11Mix.SecIso I.G) (hGd : T.GdOK) (hFA : FirstAt D)
    (hiso : ∀ v ∈ I.G.V.K, ∀ w ∈ I.G.V.K,
      Sat10Len.relP I.G.V v ⬝ᵥ Sat10Len.relP I.G.V w = v ⬝ᵥ w)
    (hAng : T.AngOk) (hp1 : p + 1 ≤ I.G.V.dV - 1)
    (hφM : ∀ i N j, T.Qp.Φg i N j = Sat16Com.PhiM D Wf GD Pc hlq Bq hp1 T.Qp.hLq j)
    (hY : RowYC I ν L) : T.NearSteps hLc := by
  intro i Cc Λ Gc
  refine ⟨0, fun jl hjl u m _ hu hm e he => ?_⟩
  -- the compact sets of the terminal ends
  have hCg : IsCompact (Prod.snd '' Gr.Γg) := Gr.hΓ.image continuous_snd
  obtain ⟨Lk, hLk, hs⟩ := GD.sec_bdd _ hCg
  have hL' : IsCompact (L ∪ Lk) := hLc.union hLk
  obtain ⟨M₁, hM₁⟩ := hL'.exists_bound_of_continuousOn (f := fun q => eucl (I.G.dev q).1)
    ((Pencils115.continuous_eucl.comp (continuous_fst.comp I.G.dev_cont))).continuousOn
  obtain ⟨M₂, hM₂⟩ := hL'.exists_bound_of_continuousOn (f := fun q => eucl (I.G.dev q).2)
    ((Pencils115.continuous_eucl.comp (continuous_snd.comp I.G.dev_cont))).continuousOn
  set M := max (max M₁ M₂) 1 with hM
  have hM1 : 1 ≤ M := le_max_right _ _
  have hMb : ∀ q ∈ L ∪ Lk, eucl (I.G.dev q).1 ≤ M ∧ eucl (I.G.dev q).2 ≤ M := fun q hq =>
    ⟨((le_abs_self _).trans (hM₁ q hq)).trans ((le_max_left _ _).trans (le_max_left _ _)),
      ((le_abs_self _).trans (hM₂ q hq)).trans ((le_max_right _ _).trans (le_max_left _ _))⟩
  obtain ⟨δ, hδ, Hδ⟩ := exists_near_term Fm hL' hCg
    (by rintro _ ⟨q, hq, rfl⟩; exact (Gr.hΓg q hq).1)
    (fun q ⟨q', hq', he'⟩ => (Gr.hΓg q' hq').2.1 q he'.symm) (3 * M) he
  -- the errors
  set W := ‖omCLM (omK (K := K.dc) I.G T.hd)‖ with hW
  have hW0 : 0 ≤ W := norm_nonneg (omCLM (omK (K := K.dc) I.G T.hd))
  set c := W * |T.y'B| + 1 with hc
  have hc0 : 0 < c := by positivity
  set η₁ := min δ 1 with hη₁
  have hη₁0 : 0 < η₁ := lt_min hδ one_pos
  set b₀ := η₁ / (4 * c * M) with hb₀
  have hb₀0 : 0 < b₀ := by positivity
  set r := W * b₀ * |T.y'B| with hr
  have hrM : r * M ≤ η₁ / 4 := by
    have h1 : r ≤ c * b₀ := by rw [hr, hc]; nlinarith [hb₀0]
    calc r * M ≤ c * b₀ * M := by gcongr
      _ = η₁ / 4 := by rw [hb₀]; field_simp
  have hr0 : 0 ≤ r := by positivity
  have hrr : r ≤ η₁ / 4 := (le_mul_of_one_le_right hr0 hM1).trans hrM
  have hη1 : η₁ ≤ 1 := min_le_right _ _
  have hηδ : η₁ ≤ δ := min_le_left _ _
  obtain ⟨J₁, hJ₁⟩ := StageMixPre.row_corr (T := T) hLc hLift hιs hGd hFA hiso hAng i Cc Λ Gc hb₀0
    (half_pos hδ)
  -- the loss of the second rows
  have hcν : (ν (lab ⁻¹' S))⁻¹ ≠ ∞ := inv_mass_ne_top ν Fact.out
  obtain ⟨ε, hε0, hε⟩ := ENNReal.exists_nnreal_pos_mul_lt hcν
    (ENNReal.ofReal_pos.2 (half_pos hm)).ne'
  obtain ⟨Cy, ε₂, j₂, Bad, hCy, hε₂, hBad, hrowY⟩ := hY ε (by exact_mod_cast hε0.ne')
  have hlim : Tendsto (fun j : ℕ => Cy * Real.exp (-(ε₂ * j)) * (|T.y'B| + 2 * M)) atTop (𝓝 0) := by
    have h : Tendsto (fun j : ℕ => ε₂ * (j : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.const_mul_atTop hε₂
    simpa using ((Real.tendsto_exp_neg_atTop_nhds_zero.comp h).const_mul Cy).mul_const
      (|T.y'B| + 2 * M)
  obtain ⟨J₃, hJ₃⟩ := eventually_atTop.1 (hlim.eventually (ge_mem_nhds hδ))
  set J := max J₁ (max j₂ J₃) with hJ
  refine ⟨{
    N₀ := 0
    Exc := fun _ => excY (atl D Wf) ν J Bad
    hExcm := fun _ j => measurableSet_excY _ _ _ _ _
    hExc := excY_mass (atl D Wf) hνM hνC (stageMeas_le ν) _
      (fun j hj => hBad j ((le_max_left _ _).trans ((le_max_right _ _).trans hj))) hm
      (by rw [mul_comm]; exact hε.le)
    near := fun N j _ hj ll t h _ => ?_ }⟩
  have hj0 : T.jl₀ ≤ j := hjl.trans ((le_max_right _ _).trans hj)
  obtain ⟨hh, -⟩ := StageMixPre.row_growGood h
  have hEx : PlaqueAtlasT.earlyPt (atl D Wf) j (zrP T.Qp.R j (ll.1.2, t)) ∉
      excY (atl D Wf) ν J Bad j := h.2.2.2.2.2.2.2.1
  have hjJ : ¬ j < J := fun h' => hEx (by rw [excY, ite_eq_left h']; exact mem_univ _)
  rw [excY, ite_eq_right hjJ] at hEx
  change PlaqueAtlasT.toZero (atl D Wf) j _ ∉ toMeasurable ν (Bad j) at hEx
  rw [PlaqueAtlasT.toZero_earlyPt (atl D Wf) j _ hh] at hEx
  have hnB : zrP T.Qp.R j (ll.1.2, t) ∉ Bad j := fun h' => hEx (subset_toMeasurable _ _ h')
  have hjJ' : J ≤ j := not_lt.1 hjJ
  obtain ⟨T', v₀, f, k1, k2, -, k4, k5, k6⟩ := hJ₁ u N j _ ll t hj0 ((le_max_left _ _).trans hjJ') h
  obtain ⟨f1, f2, f3, f4, f5, f6, -⟩ := StageMixPre.row_facts hBon h
  have hLB := hLift j hj0 _ hh h.2.2.2.2.2.1 h.2.2.2.2.1
  have hpr : I.G.pr (earlierLift I j (zrP T.Qp.R j (ll.1.2, t))) =
      SL2.aSL (-(j : ℝ)) • zrP T.Qp.R j (ll.1.2, t) :=
    I.G.pr_sec _ ((I.G.smul_mem_good_iff _ _).2 f4).2
  refine StageMixPre.nearRow_of hBon hGd.1 h hj0 hp1 (fun N => hφM i N j) hiso k1 k2 k4 k5 k6
    (r := r) (M := M) (η := Cy * Real.exp (-(ε₂ * j))) le_rfl (by linarith) (by linarith)
    (by linarith) le_rfl (by positivity)
    (hJ₃ j ((le_max_right _ _).trans ((le_max_right _ _).trans hjJ')))
    (Or.inl hLB.h0) (Or.inr (hs _ f6 f5.2)) (Or.inl hLB.hj) hMb (fun u hu => ?_) Hδ
  exact hrowY j _ hnB _ hLB.hj (by rw [hpr]; exact (I.G.smul_mem_good_iff _ _).2 f4)
    (by rw [hpr, smul_smul, SL2.aSL_mul, add_neg_cancel, SL2.aSL_zero, one_smul]) hLB.h0 u hu

end Steps

end MixRel22
end RationalBilliards
