/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec10_Mixed.MixedForecastAssertion

/-!
# Lemma 10.2 on the constructed patches of a mixed stage

* `Sat22.MixTail`: the tests hold outside averaged loss `ε`, for one tolerance;
* `Sat22.mixTail_of`: it follows from the record `StageMixV25L` of a stage.

No `sorry`, no axiom of its own.
-/

open MeasureTheory Set Filter Matrix ProbabilityTheory
open scoped ENNReal NNReal MatrixGroups CompactlySupported Topology BoundedContinuousFunction

namespace RationalBilliards
namespace Sat22

section MixTailS

open StageChartsV2 StageForecastV3
open StageMixedV7 StageMixedV8 StageGraphObjs LabelMeas
open MixedForecast MixedCase StratumMixed MixedAssembly StageMixedV6
open Dynamics Moduli StratumCharts StageCodingV3 StageIncV3 StageLossV4
open StratumSkel StratumDisc StratumDisc2 ExperimentCore DiscreteAssembly StratumExp Thm18
  Thm18.StratumInputs Meas77 StageTestsV4 StageGoodBlocks StageDiscV7
open ForecastWire StageMixRelV9 CDQ DiscreteBuilder
open DiscreteLoss PatchCharts DiscreteBuilder21 MixRel21 Sat7Mix Sat8Mix Sat9Mix Sat10Mix Sat11Mix
  Sat14Mix Sat15Mix Sat16Mix Sat17Mix
open Sat10Inc (atl ELab)
open DiscreteBuilder22
open Thm18.CanonData Thm18.GeomCoords Thm18.Stage717 Sheets717 GeomIn717
variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)} {𝔐 : SurfaceModel g κ A}

open MixRel22 Sat17Mix GeomAtlas Sat12Rel

/-- (D) **the tests hold outside averaged loss `ε`, for the widths `c, c_r` and the tolerance `τ`**
(the assertion of Lemma 10.2 for one `τ`) for the plaque atlas `D`, the terminal law `ρ` and given
patches: the cubes of side `Lq` whose labels are in `Ap i`; `UseFr`: "`ℓ > 0`".  There are
experiments `E i` (`MixExp`) on these patches with the widths `c, c_r` (and a side `ρ_b` of the row
bins, which may depend on `τ`) and
retained densities `u i N j` on the hits of the patches, of sum at most one, such that

* at a source with `u i N j ω ≠ 0` the plaque label read in the patch has the ergodic label, the
  component and the enlarged plane of the label of the source (`SameEnl`), and `α ≠ 0`;
* for all large `N`,
  `∑_{j ≤ N} ( ∫ (1 - ∑ᵢ uᵢ) dρ + ∑ᵢ mass of the pairs of the experiment i that fail a test ) ≤ ε
  N`: the sources that are not retained are part of the loss. -/
def MixTail {I : StratumInputs 𝔐 μ} {lab : unitAreaLocus A → Measure (unitAreaLocus A)}
    {Wst : Measure (unitAreaLocus A) → I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)}
    {p dw dq : ℕ} (D : AtlasData I.G lab Wst p)
    (Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)) (GD : GeomData I) (hlab : Measurable lab)
    (Pc : CaseParam.PCoord I (Lbl I) dw dq)
    {lq : Lbl I → I.G.Cmp × (Fin I.G.V.dV → ℝ) → Fin dq → ℝ}
    (hlq : Measurable fun x : Lbl I × (I.G.Cmp × (Fin I.G.V.dV → ℝ)) => lq x.1 x.2)
    (Bq : Lbl I → Matrix (Fin dq) (Fin (dq - 1)) ℝ) (ρ : Measure (unitAreaLocus A))
    [IsFiniteMeasure ρ] (UseFr : Prop) (Lq : ℝ) {Kp : ℕ} (Ap : Fin Kp → Set (ELab I p))
    (c cr τ Cu Cw ε : ℝ) : Prop :=
  ∃ (E : Fin Kp → MixExp D Wf GD hlab Pc hlq Bq ρ)
    (u : Fin Kp → ℕ → ℕ → unitAreaLocus A → ℝ),
    (∀ i, (E i).Lq = Lq ∧ (E i).Ap = Ap i ∧ (E i).cz = c ∧ (E i).ct = cr) ∧
    (∀ i N j, Measurable (u i N j) ∧ ∀ ω, 0 ≤ u i N j ω ∧ (u i N j ω ≠ 0 → ω ∈ (E i).hit j ∧
      SameEnl D Wf Pc.D (DmL Pc.D lq hlq Bq) ((E i).gl ((E i).rd j ω).1)
        (PlaqueAtlasT.earlyPt (atl D Wf) j ω).1 ∧
      ofC D Wf Pc.D (αS Pc lq j) ((E i).gl ((E i).rd j ω).1) ≠ 0)) ∧
    (∀ N j ω, ∑ i, u i N j ω ≤ 1) ∧
    ∀ᶠ N : ℕ in atTop, ∑ j ∈ Finset.Icc 1 N,
      (∫⁻ ω, ENNReal.ofReal (1 - ∑ i, u i N j ω) ∂ρ +
        ∑ i, (E i).exper UseFr j (u i N j)
          {w | ¬ MixTestsOK D Wf Pc hlq Bq (K := (omK0 I).dc) rfl (¬ UseFr) c cr τ Cu Cw j
            ((E i).gl ((E i).rd j w.1).1) w.2}) ≤ N * ENNReal.ofReal ε

/-- the assertion depends on the patches only -/
theorem MixTail.congr_patches {I : StratumInputs 𝔐 μ}
    {lab : unitAreaLocus A → Measure (unitAreaLocus A)}
    {Wst : Measure (unitAreaLocus A) → I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)}
    {p dw dq : ℕ} {D : AtlasData I.G lab Wst p}
    {Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)} {GD : GeomData I} {hlab : Measurable lab}
    {Pc : CaseParam.PCoord I (Lbl I) dw dq}
    {lq : Lbl I → I.G.Cmp × (Fin I.G.V.dV → ℝ) → Fin dq → ℝ}
    {hlq : Measurable fun x : Lbl I × (I.G.Cmp × (Fin I.G.V.dV → ℝ)) => lq x.1 x.2}
    {Bq : Lbl I → Matrix (Fin dq) (Fin (dq - 1)) ℝ} {ρ : Measure (unitAreaLocus A)}
    [IsFiniteMeasure ρ] {UseFr : Prop} {Lq Lq' : ℝ} {Kp Kp' : ℕ} {Ap : Fin Kp → Set (ELab I p)}
    {Ap' : Fin Kp' → Set (ELab I p)} (hK : Kp' = Kp) (hA : ∀ i, Ap' i = Ap (Fin.cast hK i))
    (hL : Lq' = Lq) {c cr τ Cu Cw ε : ℝ} :
    MixTail D Wf GD hlab Pc hlq Bq ρ UseFr Lq' Ap' c cr τ Cu Cw ε ↔
      MixTail D Wf GD hlab Pc hlq Bq ρ UseFr Lq Ap c cr τ Cu Cw ε := by
  subst hK hL
  obtain rfl : Ap' = Ap := funext hA
  exact Iff.rfl

/-- a set of pairs whose sources have positive density decides the experiment -/
theorem experiment_le {X 𝒱 Pt : Type*} [MeasurableSpace X] [MeasurableSpace 𝒱] [MeasurableSpace Pt]
    (ρ : Measure X) [SFinite ρ] {u : X → ℝ} (hu : Measurable u) {v : X → 𝒱} (hv : Measurable v)
    (κ : Kernel 𝒱 Pt) [IsSFiniteKernel κ] {F F' : Set (X × Pt)}
    (h : ∀ w ∈ F, u w.1 ≠ 0 → w ∈ F') : experiment ρ u v hv κ F ≤ experiment ρ u v hv κ F' := by
  have h0 : experiment ρ u v hv κ {w | u w.1 = 0} = 0 := by
    have hm : MeasurableSet {w : X × Pt | u w.1 = 0} :=
      (hu.comp measurable_fst) (measurableSet_singleton 0)
    rw [experiment_apply ρ hu v hv κ hm]
    refine (lintegral_eq_zero_iff' ?_).2 (.of_forall fun ω => ?_)
    · exact (ENNReal.measurable_ofReal.comp hu).aemeasurable.mul
        ((Kernel.measurable_kernel_prodMk_left (κ := κ.comap v hv) hm).aemeasurable)
    · by_cases h1 : u ω = 0
      · simp [h1]
      · have e : (Prod.mk ω ⁻¹' {w : X × Pt | u w.1 = 0}) = ∅ := by ext a; simp [h1]
        simp [e]
  calc _ ≤ experiment ρ u v hv κ (F' ∪ {w | u w.1 = 0}) := measure_mono fun w hw => by
          by_cases h1 : u w.1 = 0
          · exact Or.inr h1
          · exact Or.inl (h w hw h1)
    _ ≤ _ := (measure_union_le _ _).trans (by rw [h0, add_zero])

variable {I : StratumInputs 𝔐 μ} {Fm : I.RelModelIn} {GD : GeomData I} {FI : FlatInputs I.G}
  {Fl : ∀ k, k ≤ I.G.V.N - 2 → Cover.FlatBundle FI 0 → Cover.FlatBundle.bSub FI k} {l : ℕ}
  {hl : l + 2 ≤ I.G.V.N - 2}
  {lab : unitAreaLocus A → Measure (unitAreaLocus A)}
  {Wst : Measure (unitAreaLocus A) → I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)} {p : ℕ}
  {D : GeomAtlas.AtlasData I.G lab Wst p}
  {Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)} {ν : Measure (unitAreaLocus A)}
      [IsFiniteMeasure ν]
  {hνM : ν (μ.support)ᶜ = 0}
  {hνC : ∀ᵐ x ∂ν, ∀ q : I.G.Mt, I.G.pr q = x → I.G.comp q ∈ I.G.completeC}
  {hL : LabelData ν lab}
  {S : Set (Measure (unitAreaLocus A))} {hS : MeasurableSet S} [Fact (ν (lab ⁻¹' S) ≠ 0)]
  {E : Set (unitAreaLocus A)} {K : MixedConstants} {Irt lamI lamJ γ bud : ℝ} {h : ℕ}
  {dw dq : ℕ} {Pc : CaseParam.PCoord I (Lbl I) dw dq}
  {lq : Lbl I → I.G.Cmp × (Fin I.G.V.dV → ℝ) → Fin dq → ℝ}
  {hlq : Measurable fun x : Lbl I × (I.G.Cmp × (Fin I.G.V.dV → ℝ)) => lq x.1 x.2}
  {Bq : Lbl I → Matrix (Fin dq) (Fin (dq - 1)) ℝ} {hBq : Measurable Bq} {UseFr : Prop}
  {εb : ℝ≥0∞} {εI Cret lamB Cm : ℝ}
  {Is7 : Sec7Inputs I.G} {hdw : p = dw + 1} {Gd : Set (unitAreaLocus A)}
  {HS : StageSrc D GD hL.meas Pc lq hlq Bq (¬ UseFr) ν S Gd} {εg : ℝ≥0∞}
  {Gr : Sat10Rel.StageGraph Fm ν lab S εg}

/-- the tests of a patch of the record are the tests of the paper -/
theorem mixTestsOK_of
    (T : StageMixV25L I Fm GD FI Fl hl D Wf ν hνM hνC hL S hS E K Irt lamI lamJ γ bud h Pc lq hlq
      Bq hBq UseFr εb εI Cret lamB Cm Is7 hdw Gd HS Gr) {τ : ℝ}
    (hTc : T.Tp.c = 1) (hTcr : T.Tp.cr = 1) (h1 : Real.exp (-(12 * (h : ℝ))) ≤ τ * T.cz)
    (h2 : Real.exp (-(12 * (h : ℝ))) ≤ τ * T.ct) (h3 : Real.exp (-(12 * (h : ℝ))) ≤ τ)
    (i : Fin T.M.Kp) (j : ℕ) (m : ℤ) (b : ℕ × ELab I p) (a' : ℕ × (atl D Wf).𝒜)
    (hα : T.αf j ((T.PB i).gl b) ≠ 0) (hok : T.OKp i j ((m, b), a')) :
    MixTestsOK D Wf Pc hlq Bq T.hd (¬ UseFr) T.cz T.ct τ (T.Tp.Cu / T.cz) (T.Tp.Cw / T.ct) j
      ((T.PB i).gl b) a' := by
  obtain ⟨hG, hR⟩ := hok
  have hG' := (mixObjP_GOK_iff I (atl D Wf) ν hνM hνC lab S (T.Z.toV2 T.Bst) T.hd
    (mvU I (atl D Wf) D.lbl Pc.D (DmL Pc.D lq hlq Bq) T.hd)
    (ZqF D Wf Pc.D (DmL Pc.D lq hlq Bq) T.hd) T.Nf T.ph T.αf T.SZ T.Tp j _).1 hG
  have hs : dj j * T.αf j ((T.PB i).gl b) ≠ 0 := mul_ne_zero (dj_pos j).ne' hα
  have hd0 := dj_pos j
  have hcz := T.hcz
  have hct := T.hct
  refine ⟨?_, fun ht => ?_⟩
  · have e1 : ∀ (s : ℝ) (M : Matrix (Fin K.d) (Fin K.d) ℝ), s ≠ 0 → rescM s M = M :=
      fun s M hs => by rw [rescM, smul_smul, mul_inv_cancel₀ hs, one_smul]
    have h4 : MixedForecast.MixedTests _ _ _ _ _ _ _ _ _ _ := hG'
    dsimp only [lwP] at h4
    rw [e1 _ _ hs, e1 _ _ hd0.ne', T.hτ, hTc, hTcr] at h4
    refine mixedTests_mono ?_ ?_ ?_ ?_ h4
    · show T.Tp.Cu * _ = _
      field_simp
    · field_simp
    · have h5 : 0 ≤ dj j * |T.αf j ((T.PB i).gl b)| := by positivity
      calc _ = Real.exp (-(12 * (h : ℝ))) * (dj j * |T.αf j ((T.PB i).gl b)|) := by
            show _ * (1 * dj j * |T.αf j ((T.PB i).gl b)|) = _
            ring
        _ ≤ τ * T.cz * (dj j * |T.αf j ((T.PB i).gl b)|) := mul_le_mul_of_nonneg_right h1 h5
        _ = _ := by
            show _ = τ * (T.cz * dj j * |T.αf j ((T.PB i).gl b)|)
            ring
    · calc _ = Real.exp (-(12 * (h : ℝ))) * dj j := by ring
        _ ≤ τ * T.ct * dj j := mul_le_mul_of_nonneg_right h2 hd0.le
        _ = _ := by ring
  · obtain ⟨c, hc⟩ := hR (T.htop.2 ht)
    exact ⟨c, hc.trans (T.hτr.le.trans h3)⟩

/-- **Lemma 10.2 from the record of a stage** -/
theorem mixTail_of
    (T : StageMixV25L I Fm GD FI Fl hl D Wf ν hνM hνC hL S hS univ K Irt lamI lamJ γ bud h Pc lq hlq
      Bq hBq UseFr εb εI Cret lamB Cm Is7 hdw Gd HS Gr) {τ : ℝ}
    (hTc : T.Tp.c = 1) (hTcr : T.Tp.cr = 1) (h1 : Real.exp (-(12 * (h : ℝ))) ≤ τ * T.cz)
    (h2 : Real.exp (-(12 * (h : ℝ))) ≤ τ * T.ct) (h3 : Real.exp (-(12 * (h : ℝ))) ≤ τ)
    (hLen : ∀ {K : DiscreteConstants} (hd : K.d = I.G.V.dV) (Ch : LenChart I l),
      Nonempty (LenConst I FI Fl hl hd ν Ch))
    (hGrow : Nonempty (GrowC I FI Fl hl ν)) (hιs : Sat11Mix.SecIso I.G) (hFA : FirstAt D)
    (hAl : SmallAl I ν lab S Pc.D (DmL Pc.D lq hlq Bq)) (hGd : T.GdOK) (jl : ℕ)
    (hjl : T.jl₀ ≤ jl)
    (hGb : ∀ j, stageMeas ν lab S
      (Gb7 I.G (atl D Wf) T.hd (K.KJ * Real.exp (-Cm)) lamB γ lamI εI Cret h jl j)ᶜ ≤ εb) :
    MixTail D Wf GD hL.meas Pc hlq Bq (stageMeas ν lab S) UseFr T.Qp.Lq T.Qp.Ap T.cz T.ct τ
      (T.Tp.Cu / T.cz) (T.Tp.Cw / T.ct) bud := by
  have hloss := mixLoss_ev T hLen hGrow hιs hFA hAl hGd hdw jl hjl hGb
  have hG : ∀ N j, MeasurableSet ((T.Sk0 jl T.hBadm).Ret N j) := (T.Sk0 jl T.hBadm).hRet
  have hu0 : ∀ i N j ω, selInd (T.M.A j) ((T.Sk0 jl T.hBadm).Ret N j) i ω ≠ 0 →
      ω ∈ patchHs (T.M.ιp i) (T.M.Hcp i) j := fun i N j ω hω => by
    by_contra hn
    exact hω (indicator_of_notMem (fun h =>
      hn ((mem_inter_iff _ _ _).1 ((mem_inter_iff _ _ _).1 h).1).2) _)
  have hα : ∀ i j ω, ω ∈ patchHs (T.M.ιp i) (T.M.Hcp i) j →
      T.αf j ((T.PB i).gl (T.M.ιp i j ω).1) ≠ 0 := fun i j ω hω => by
    have hsg := T.Qp.src_hit HS hω
    obtain ⟨-, -, -, g4, -⟩ := sameLab (K := K.dc) T.hd hsg hdw (T.hglS i j ω hω)
    have h6 : T.αf j ((T.PB i).gl (T.M.ιp i j ω).1) = T.αf j
      (PlaqueAtlasT.earlyPt (atl D Wf) j ω).1 := g4 (T.αE j)
    rw [h6]
    exact (pin_src (hd := T.hd) hsg hdw (T.hpinL j _)).1
  show MixTail D Wf GD hL.meas Pc hlq Bq (stageMeas ν lab S) UseFr T.Qp.Lq (Kp := T.M.Kp) T.Qp.Ap
    T.cz T.ct τ (T.Tp.Cu / T.cz) (T.Tp.Cw / T.ct) bud
  refine ⟨mixExp T.Qp HS hS T.hρb.1 T.hcz T.hct,
    fun i N j => selInd (T.M.A j) ((T.Sk0 jl T.hBadm).Ret N j) i, fun i => ⟨rfl, rfl, rfl, rfl⟩,
    fun i N j => ⟨measurable_selInd (T.M.measurableSet_A j) (hG N j) i, fun ω =>
      ⟨(selInd_mem_Icc _ _ i ω).1, fun hω => ⟨hu0 i N j ω hω, T.hglS i j ω (hu0 i N j ω hω),
        hα i j ω (hu0 i N j ω hω)⟩⟩⟩,
    fun N j ω => sum_selInd_le_one (T.M.A j) _ ω, ?_⟩
  filter_upwards [hloss] with N hN
  refine le_trans (Finset.sum_le_sum fun j _ => ?_) hN
  have hW0 : ∀ i, Measurable (W0 A i) := fun _ => measurable_const
  have hv : ∀ i, Measurable (T.M.v i N j) := fun i => T.M.measurable_v hW0 i N j
  refine le_trans (add_le_add le_rfl (Finset.sum_le_sum fun i _ => ?_))
    (loss_splitI T.M hW0 (stageMeas ν lab S) hG T.hOKp T.hBadm N j hv)
  rw [mixExp_exper T.Qp HS (hνM := hνM) (hνC := hνC) (T.Z.toV2 T.Bst) hS T.hρb.1 T.hcz T.hct hdw i
    N j _ (hv i)]
  refine experiment_le _ (measurable_selInd (T.M.measurableSet_A j) (hG N j) i) (hv i) _
    fun w hw hw0 hok => hw ?_
  have h5 : T.M.v i N j w.1 = ((0 : ℤ), (T.M.ιp i j w.1).1) := congrFun (v_W0 T.M i N j) w.1
  rw [h5] at hok
  exact mixTestsOK_K T.hd (mixTestsOK_of T hTc hTcr h1 h2 h3 i j 0 _ _
    (hα i j w.1 (hu0 i N j w.1 hw0)) hok)

end MixTailS

end Sat22
end RationalBilliards
