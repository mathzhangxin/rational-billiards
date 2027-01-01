/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec09_Counting.EarlierPointsTight
import RationalBilliards.Sec11_Relative.GraphLink
import RationalBilliards.Sec07_Leaves.L76_OnStratum

/-!
# The list model of Lemma 7.6 from a compact set of generic points

`modelOfGraph`: the rows of a relative stage satisfy the limit relation of Lemma 7.6 when their
terminal points lie in a compact set of generic points; `graphW` is the set of possible parameters
of a label; `exists_restriction`: such a restriction exists with small loss (tex 4785–4834).
-/

open MeasureTheory Set Filter Matrix ProbabilityTheory Metric
open scoped ENNReal NNReal MatrixGroups CompactlySupported Topology BoundedContinuousFunction

namespace RationalBilliards
namespace Sat6RelStage

section Order
open Dynamics Moduli StratumCharts StageChartsV2 StageLossV4 Thm18 DiscreteBuilder

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)}
  {G : Cover (g := g) (κ := κ) μ} {Wf : G.Cmp → Submodule ℝ (Fin (G.V.dV - 1) → ℝ)} {p : ℕ}

/-- **The restriction of the builder exists** (the fields `Kr, hKr, Gs, hGs, εK, hKrL` of
`Rel24.StageRelIn24`, with `Gs = univ`): for every share `ε_K ≠ 0` there is a compact set of plaque
data whose preimage loses at most `ε_K` on average over the visits.  Lower-level hypotheses:
`hheight` (D, the hypothesis of Theorem 1.10) and `hpp` (G, the plaque charts have compact closure
over compact sets, tex 2954–2955).  Proper orbit closures are included: only points of the support
of `μ` on complete components are read (`PlaqueProper`) -/
theorem exists_restriction (hg : 2 ≤ g) (hκ : ∀ i, 1 ≤ κ i) (𝔐 : SurfaceModel g κ A)
    [𝔐.CoverFacts] (x₀ : unitAreaLocus A) (P : PlaqueAtlas G Wf p) (hpp : PlaqueProper P)
    (ν : Measure (unitAreaLocus A)) [IsFiniteMeasure ν]
    (hheight : ∀ N ∈ 𝔐.excludedLoci x₀, ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ j : ℕ,
      ∫⁻ y, 𝔐.height hg hκ N y ∂(ν.map fun y => SL2.aSL (-(j : ℝ)) • y) ≤ C)
    (lab : unitAreaLocus A → Measure (unitAreaLocus A)) (S : Set (Measure (unitAreaLocus A)))
    [Fact (ν (lab ⁻¹' S) ≠ 0)] {εK : ℝ≥0∞} (hε : εK ≠ 0) :
    ∃ Kr : Set ((ℕ × P.𝒜) × (Fin p → ℝ)), RetCpt P Kr ∧ MeasurableSet Kr ∧
      ∀ N : ℕ, ∑ j ∈ Finset.Icc 1 N,
        StratumDisc2.stageMeas ν lab S (PlaqueAtlasT.earlyPt P j ⁻¹' Kr ∩ univ)ᶜ ≤ N * εK := by
  have htight : CesaroTightM (StratumDisc2.stageMeas ν lab S) (PlaqueAtlasT.earlyPt P)
      (RetCpt P) :=
    (CesaroTight.toM (cesaroTight_of_height hg hκ 𝔐 x₀ P hpp ν hheight)).mono
      (PlaqueAtlasT.measurable_earlyPt P) (StratumDisc2.inv_mass_ne_top ν Fact.out)
      (StratumDisc2.stageMeas_le ν)
  obtain ⟨Kr, h1, h2, h3⟩ := htight εK hε
  refine ⟨Kr, h1, h2, fun N => ?_⟩
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun j _ => ?_)) (h3 N)
  rw [inter_univ, Measure.map_apply (PlaqueAtlasT.measurable_earlyPt P j) h2.compl]
  rfl

end Order

section Thresholds
open Dynamics Moduli Thm18 CocyclePinS RelPrefix58 RelCocyclePin

/-- an exponential tail at the time `L m` is eventually below any positive number -/
lemma ev_tail {C c : ℝ} (hc : 0 < c) {L : ℕ} (hL : 1 ≤ L) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ mm : ℕ in atTop, C * Real.exp (-c * ((L * mm : ℕ) : ℝ)) < δ := by
  have h1 : Tendsto (fun mm : ℕ => ((L * mm : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_id.const_mul_atTop' (by omega))
  have h2 : Tendsto (fun mm : ℕ => C * Real.exp (-c * ((L * mm : ℕ) : ℝ))) atTop (𝓝 (C * 0)) :=
    (Real.tendsto_exp_atBot.comp (h1.const_mul_atTop_of_neg (by linarith))).const_mul C
  rw [mul_zero] at h2
  exact h2.eventually (gt_mem_nhds hδ)

/-- a finite density constant times a small tail is within a positive share -/
lemma mul_ofReal_le {Cd ε : ℝ≥0∞} (hCd : Cd ≠ ⊤) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x : ℝ, x ≤ δ → Cd * ENNReal.ofReal x ≤ ε := by
  obtain ⟨δ, h0, h1⟩ := ENNReal.exists_nnreal_pos_mul_lt hCd hε.ne'
  refine ⟨δ, h0, fun x hx => ?_⟩
  refine le_trans (mul_le_mul_right (ENNReal.ofReal_le_ofReal hx) Cd) ?_
  rw [ENNReal.ofReal_coe_nnreal, mul_comm]
  exact h1.le

variable {g : ℕ} {mS : ℕ} {κ : Fin mS → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g mS)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)}

end Thresholds

section Dims
open Dynamics Moduli Thm18 StratumCharts StageChartsV2 StageCodingV3 StageIncV3 StageGraphObjs
  StageRelV6 StageGoodBlocks DiscreteAssembly

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)}

/-- the planes of the test objects of the stage have dimension at most `p + 1`, for all labels -/
theorem finrank_Dsub_le (G : Cover (g := g) (κ := κ) μ)
    {Wf : G.Cmp → Submodule ℝ (Fin (G.V.dV - 1) → ℝ)} {p : ℕ} (P : PlaqueAtlas G Wf p)
    {K : DiscreteConstants} (hd : K.d = G.V.dV) {ρ : Measure (unitAreaLocus A)}
    [IsFiniteMeasure ρ] (hρM : ρ (μ.support)ᶜ = 0)
    (hρC : ∀ᵐ x ∂ρ, ∀ q : G.Mt, G.pr q = x → G.comp q ∈ G.completeC)
    {W : ℕ → unitAreaLocus A → ℝ} {Bst : ℝ} (R : ChartRestV2 P ρ W Bst) (s : ℕ)
    (Rf : ℕ × P.𝒜 → Matrix (Fin K.d) (Fin K.m) ℝ) (c Cz : ℝ) (j : ℕ)
    (w : (ℤ × (ℕ × P.𝒜)) × (ℕ × P.𝒜)) :
    Module.finrank ℝ ((relObj G P hd hρM hρC R s Rf c Cz).Dsub j w) ≤ p + 1 := by
  have e : (relObj G P hd hρM hρC R s Rf c Cz).Dsub j w = colSp (coneMatK G P hd w.1.2) :=
    (colSp_coneMatK G P hd w.1.2).symm
  rw [e, colSp, LinearEquiv.finrank_map_eq]
  refine (LinearMap.finrank_range_le _).trans ?_
  rw [Module.finrank_fin_fun]

end Dims

section Empty
open StageRelV6 StageRelV7 RelForecastTests MixedCase RelPins StageMixRelV9 StageChartsV2
  RelCocyclePin CocyclePinS StratumRel

/-- a frame of a subspace of dimension at most `p + 2` with coefficients bounded by the norm -/
lemma exists_frame {d p : ℕ} (D : Submodule ℝ (En d)) (hD : Module.finrank ℝ D ≤ p + 2) :
    ∃ (x₀ : En d) (w : Fin (p + 1) → En d), ∀ v ∈ D, ∃ (a₀ : ℝ) (a : Fin (p + 1) → ℝ),
      v = a₀ • x₀ + ∑ i, a i • w i ∧ |a₀| + ∑ i, |a i| ≤ ((p : ℝ) + 2) * ‖v‖ := by
  classical
  let n := Module.finrank ℝ D
  let b : OrthonormalBasis (Fin n) ℝ D := stdOrthonormalBasis ℝ D
  let W : Fin (p + 2) → En d := fun i => if h : (i : ℕ) < n then (b ⟨i, h⟩ : En d) else 0
  refine ⟨W 0, fun i => W i.succ, fun v hv => ?_⟩
  let c : Fin (p + 2) → ℝ := fun i => if h : (i : ℕ) < n then b.repr ⟨v, hv⟩ ⟨i, h⟩ else 0
  have hsum : v = ∑ i, c i • W i := by
    have h1 := congrArg (Subtype.val) (b.sum_repr ⟨v, hv⟩)
    simp only [Submodule.coe_sum, Submodule.coe_smul] at h1
    rw [← h1]
    have e : ∀ i : Fin (p + 2), c i • W i =
        if h : (i : ℕ) < n then b.repr ⟨v, hv⟩ ⟨i, h⟩ • (b ⟨i, h⟩ : En d) else 0 := fun i => by
      by_cases h : (i : ℕ) < n <;> simp [c, W, h]
    simp_rw [e]
    rw [Finset.sum_dite, Finset.sum_const_zero, add_zero]
    symm
    refine Finset.sum_bij (fun i _ => ⟨(i.1 : ℕ), (Finset.mem_filter.1 i.2).2⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun i _ j _ h => ?_) (fun j _ => ?_) (fun _ _ => rfl)
    · apply Subtype.ext
      apply Fin.ext
      exact Fin.mk.inj_iff.1 h
    · exact ⟨⟨⟨j, lt_of_lt_of_le j.2 hD⟩, by simp⟩, Finset.mem_attach _ _, rfl⟩
  have hc : ∀ i, |c i| ≤ ‖v‖ := fun i => by
    by_cases h : (i : ℕ) < n
    · simp only [c, h, dite_true]
      have h2 := PiLp.norm_apply_le (b.repr ⟨v, hv⟩) ⟨i, h⟩
      rw [LinearIsometryEquiv.norm_map] at h2
      exact h2
    · simp [c, h]
  refine ⟨c 0, fun i => c i.succ, ?_, ?_⟩
  · rw [← Fin.sum_univ_succ (fun i => c i • W i)]; exact hsum
  · rw [← Fin.sum_univ_succ (fun i => |c i|)]
    calc ∑ i, |c i| ≤ ∑ _i : Fin (p + 2), ‖v‖ := Finset.sum_le_sum fun i _ => hc i
      _ = ((p : ℝ) + 2) * ‖v‖ := by simp

/-- **The graph data are satisfiable at every pair of labels without retained rows** (labels off
the support, on non-complete components, or off the compact set): the fields of
`RelGraphDataUPS` that are asked without a row (`hdec`, `hbasis`, `hsG`, …) hold with constants
that depend on dimensions only (`C_ξ = 1`, `C_b = p + 2`), for every plane `D` of dimension
`≤ p + 2` (`finrank_Dsub_le` for the planes of the stage).  So the quantifier over **all**
labels in `RelFcInL.hGdU` asks nothing at such pairs -/
theorem graphData_of_empty {dd nB r nP : ℕ} {Λn lam ε Dl C₁ c₂ Ck : ℝ} {L m p : ℕ} {sG : ℝ≥0∞}
    (Dsub : Submodule ℝ (En dd)) (hD : Module.finrank ℝ Dsub ≤ p + 2) (πD Hd : En dd →L[ℝ] En dd)
    (φ : En dd →L[ℝ] ℝ) (Q : Submodule ℝ (En dd)) {τ c Cz : ℝ} {qk kq M₀ : ℕ} {ζ : ℝ}
    {dsp : (Fin (p + 1) → ℝ) → ℝ × ℝ × (Fin kq → ℝ)} (CL : CoverList ∅ dsp M₀ ζ) {δ : ℝ}
    (E : Exc115 Λn Dl δ L m dd (iPpin nB r))
    (ctr : (ℝ × ℝ × (Fin kq → ℝ)) → Fin qk → (Fin (p + 1) → ℝ) → E.Z)
    (act : SL(2, ℝ) → E.Z → E.Z) (Tr : SL(2, ℝ) → E.Z → Matrix (Fin dd) (Fin dd) ℝ) {qS : ℕ}
    (Sc : E.Z → Matrix (Fin dd) (Fin qS) ℝ) (Cθ : ℝ) (eV : Fin dd ≃ Fin (nB + r + 2))
    (Eh : E.Z → Matrix (Fin (nB + r)) (Fin nP) ℝ) (Kv : Submodule ℝ (En dd))
    (hτc : 0 < τ * c) (hC₁ : 0 ≤ C₁) (hCk : (qk : ℝ) + 1 ≤ Ck)
    (hsG : M₀ * (ENNReal.ofReal ((4 * ((p + 1 : ℕ) : ℝ) + 4) * Real.exp (-(m : ℝ)) /
      (τ * c / ((p : ℝ) + 2))) + qk * ((1 : ℕ) * ENNReal.ofReal (1 * δ))) ≤ sG) :
    Nonempty (RelGraphDataUPS dd nB r Λn lam ε Dl C₁ c₂ Ck L m p ∅ sG Dsub πD Hd φ Q τ c Cz qk CL
      δ E ctr act Tr Sc Cθ eV Eh Kv) := by
  classical
  have hno : ∀ i, i ∉ CL.alts := fun i hi => by
    obtain ⟨t, ht, -⟩ := CL.hctr i hi
    exact ht
  obtain ⟨x₀, w, hb⟩ := exists_frame Dsub hD
  exact ⟨{
    hRc := empty_subset _
    ιQ := 0
    Cι := 0
    hιn := fun q => by simp
    hιQ := fun q => Submodule.zero_mem _
    hdspz := fun t ht => absurd ht (notMem_empty _)
    K₀ := fun _ => ⊥
    cξ := fun _ => 0
    e := fun _ => 0
    ab := Dsubᗮ.starProjection
    hdec := fun v => by
      have h := Submodule.sub_starProjection_mem_orthogonal (K := Dsubᗮ) v
      rw [Submodule.orthogonal_orthogonal] at h
      simpa only [_root_.zero_apply, zero_smul, Finset.sum_const_zero, zero_add] using h
    hcD := fun _ _ _ => rfl
    hcK := fun _ _ _ => rfl
    habD := fun v hv => by
      rw [Submodule.starProjection_apply_eq_zero_iff, Submodule.orthogonal_orthogonal]
      exact hv
    habK := fun _ v hv => by rw [(Submodule.mem_bot ℝ).1 hv, map_zero]
    he := fun _ => by simp
    Cξ := 1
    hc := fun _ => by simp
    hab := Submodule.starProjection_norm_le _
    hCk := by rw [mul_one]; exact hCk
    hτc := hτc
    x₀ := x₀
    w := w
    Cb := (p : ℝ) + 2
    hCb := by positivity
    hbasis := hb
    hl := 1
    hhl := one_pos
    M := 1
    hM := by norm_num
    pen := fun _ _ _ => 0
    hpen := fun i hi => absurd hi (hno i)
    P0 := fun _ _ _ => 0
    hP0 := fun i hi => absurd hi (hno i)
    hP0E := fun _ i hi => absurd hi (hno i)
    hP0K := fun _ i hi => absurd hi (hno i)
    χ := fun _ _ _ => 0
    hχ := fun i hi => absurd hi (hno i)
    hP0ξ := fun _ i hi => absurd hi (hno i)
    Tc := fun i k x => E.T (ctr i k x)
    hTc := fun _ _ _ _ _ => rfl
    B₁ := fun _ _ _ => 0
    cd := fun _ _ _ _ => 0
    σd := fun _ _ _ _ => 0
    ud := fun _ _ _ _ => 0
    zs := fun _ _ _ _ => 0
    hdecw := fun i hi => absurd hi (hno i)
    hTz := fun i hi => absurd hi (hno i)
    hzs := fun i hi => absurd hi (hno i)
    hctrU := fun i hi => absurd hi (hno i)
    θd := fun _ _ _ _ => 0
    hθd := fun i hi => absurd hi (hno i)
    hσpin := fun i hi => absurd hi (hno i)
    lk := {
      hCι := le_rfl
      Cφ := 0
      hφ := fun t ht => absurd ht (notMem_empty _)
      γ := fun _ _ => 0
      Cγ := 0
      hγ := fun _ t ht => absurd ht (notMem_empty _)
      el := 0
      hlink := fun t ht => absurd ht (notMem_empty _)
      Cu := 0
      hCu := le_rfl
      hudγ := fun i hi => absurd hi (hno i)
      hsmall := by rw [zero_mul]; exact (Real.exp_pos _).le }
    hC₁ := hC₁
    hsG := hsG }⟩

/-- **The row data are satisfiable at every pair of labels without retained rows** (as
`graphData_of_empty`), with `C_b = p + 2` -/
theorem rowData_of_empty {d mR p kq : ℕ} {sR : ℝ≥0∞} (y y' : Fin d → ℝ)
    (Rf : Matrix (Fin d) (Fin mR) ℝ) {τ : ℝ} (hτ : 0 < τ)
    (dsp : (Fin (p + 1) → ℝ) → ℝ × ℝ × (Fin kq → ℝ)) {ζm : ℝ} (hζm : 0 ≤ ζm) (hζ1 : ζm ≤ 1)
    (hsR : ENNReal.ofReal ((4 * ((p + 1 : ℕ) : ℝ) + 4) * (2 * ζm) / (τ / ((p : ℝ) + 2))) ≤ sR) :
    Nonempty (RelRowDataT d mR p ∅ sR y y' Rf τ dsp ζm) := by
  classical
  set v : En d := WithLp.toLp 2 y' - WithLp.toLp 2 y with hv
  have hD : Module.finrank ℝ (Submodule.span ℝ {v}) ≤ p + 2 :=
    (finrank_span_le_card _).trans (by simp)
  obtain ⟨x₀, w, hb⟩ := exists_frame (p := p) (Submodule.span ℝ {v}) hD
  exact ⟨{
    Ω := innerSL ℝ
    Dsub := Submodule.span ℝ {v}
    R := ⊥
    hR := fun u hu => ⟨0, by rw [(Submodule.mem_bot ℝ).1 hu]; simp⟩
    u := v
    e := 0
    hu := Submodule.mem_span_singleton_self v
    hy' := by rw [add_zero]
    κ := 1
    δ := 0
    hκ := zero_le_one
    he := by simp
    hnd := fun u hu => by
      by_cases h0 : u = 0
      · refine ⟨0, Submodule.zero_mem _, by simp, ?_⟩
        rw [h0]; simp
      · have hn : ‖u‖ ≠ 0 := norm_ne_zero_iff.2 h0
        refine ⟨‖u‖⁻¹ • u, Submodule.smul_mem _ _ hu, ?_, ?_⟩
        · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn]
        · have h1 : innerSL ℝ (‖u‖⁻¹ • u) u = ‖u‖ := by
            rw [innerSL_apply_apply, real_inner_smul_left, real_inner_self_eq_norm_sq]
            field_simp
          rw [h1, abs_norm, one_mul]
          simp
    x₀ := x₀
    w := w
    Cb := (p : ℝ) + 2
    hCb := by positivity
    hbasis := fun x hx hx1 => by
      obtain ⟨a₀, a, h1, h2⟩ := hb x hx
      refine ⟨a₀, a, h1, h2.trans ?_⟩
      have : (0 : ℝ) ≤ (p : ℝ) + 2 := by positivity
      nlinarith
    hσ := by simpa using hτ
    ζ := ζm
    hζ0 := hζm
    hζ1 := hζ1
    hRet := fun t ht => absurd ht (notMem_empty _)
    el := 0
    htime := fun t ht => absurd ht (notMem_empty _)
    hζm := by rw [add_zero]
    hsR := by simpa using hsR }⟩

end Empty

section Model
open Dynamics Moduli Thm18 Thm18.StratumInputs

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)} {𝔐 : SurfaceModel g κ A}

/-- `a_t u_s = u_{e^{2t} s} a_t` -/
lemma aSL_mul_uSL_comm' (t s : ℝ) :
    SL2.aSL t * SL2.uSL s = SL2.uSL (Real.exp (2 * t) * s) * SL2.aSL t := by
  rw [BackwardMoments.uSL_mul_aSL', ← mul_assoc, ← Real.exp_add]
  congr 2
  rw [show -2 * t + 2 * t = 0 by ring, Real.exp_zero, one_mul]

/-- the translation downstairs commutes with the horocycle flow at good complete points -/
lemma relMap_uSL (I : StratumInputs 𝔐 μ) (J : I.G.RelTransJoint) (z : I.G.V.K)
    {y : unitAreaLocus A} (hy : y ∈ I.G.good)
    (hyC : ∀ p : I.G.Mt, I.G.pr p = y → I.G.comp p ∈ I.G.completeC) (s : ℝ) :
    J.map (z, SL2.uSL s • y) = SL2.uSL s • J.map (z, y) := by
  obtain ⟨p, rfl⟩ := I.G.pr_surj y hy.2
  have hp := hyC p rfl
  have hsp : I.G.comp (SL2.uSL s • p) ∈ I.G.completeC := by rw [I.G.comp_u]; exact hp
  have hsΩ : I.G.pr (SL2.uSL s • p) ∈ I.G.Ωs := by
    rw [I.G.pr_smul]; exact I.G.smul_Ωs _ _ hy.1
  rw [← I.G.pr_smul, J.map_of_mem (J.mem_D z _ hsp hsΩ), J.descend z _ hsp hsΩ,
    J.map_of_mem (J.mem_D z _ hp hy.1), J.descend z _ hp hy.1, I.G.Rw_uSL hp z.2, I.G.pr_smul]

/-- **The possible parameters defined from pairs of retained generic points** (D): `(q, z)` is
possible at the error level `e` and the label `η` if two points `y, y'` of the retained compact
graph over `η` satisfy `d(a_q R_z y, y') ≤ e` ("Include `S`, `Q`, `η` and the generic points in the
compact terminal graph", tex 4834; "the terminal points are related by the limit of
`a_{-log Ω(x,y')} R_{Γ_j(Hx/d)}`", tex 4813–4815) -/
def graphW (I : StratumInputs 𝔐 μ) (F : I.RelModelIn)
    (Γ : Set (ProbabilityMeasure (unitAreaLocus A) × unitAreaLocus A))
    (dX : unitAreaLocus A → unitAreaLocus A → ℝ) (e : ℝ)
    (η : ProbabilityMeasure (unitAreaLocus A)) : Set (ℝ × EuclideanSpace ℝ (Fin F.dk)) :=
  {q | ∃ y y' : unitAreaLocus A, (η, y) ∈ Γ ∧ (η, y') ∈ Γ ∧
    dX (SL2.aSL q.1 • F.J.map (F.eK q.2, y)) y' ≤ e}

/-- **The data of the list model of Lemma 7.6 from a compact set of generic points: the limit
relation `hlimG` is proved.**  Lower-level hypotheses: the compact set `C` of labels with the label
facts `hlab` and the semicontinuity `hQ` of the planes (C, Lusin); a compact set `Γ` of pairs
(label, point) whose points are single-branch points of the support with complete sheets and
generic for the label (C: inner regularity; "Take a compact set of generic points with their
exceptional labels", tex 2321–2322); a continuous function `dX` that separates points (any metric
of the topology); the joint continuity of the translations at complete points is the field `J` of
`RelModelIn` (G). Proper orbit closures are allowed: `I.G.good ⊆ μ.support` -/
noncomputable def modelOfGraph (I : StratumInputs 𝔐 μ) (F : I.RelModelIn) {Dat : Type} {pc k : ℕ}
    (C : Set (ProbabilityMeasure (unitAreaLocus A))) (hC : IsCompact C)
    (hlab : ∀ η ∈ C, I.LabelFacts (η : Measure (unitAreaLocus A)))
    (hQ : ∀ (η : ℕ → ProbabilityMeasure (unitAreaLocus A))
      (η₀ : ProbabilityMeasure (unitAreaLocus A)) (v : ℕ → EuclideanSpace ℝ (Fin F.dk))
      (v₀ : EuclideanSpace ℝ (Fin F.dk)),
      (∀ n, η n ∈ C) → η₀ ∈ C → Tendsto η atTop (𝓝 η₀) → Tendsto v atTop (𝓝 v₀) →
      (∀ n, v n ∈ (I.SK F.eK (η n : Measure (unitAreaLocus A)))ᗮ) →
      v₀ ∈ (I.SK F.eK (η₀ : Measure (unitAreaLocus A)))ᗮ)
    (Γ : Set (ProbabilityMeasure (unitAreaLocus A) × unitAreaLocus A)) (hΓ : IsCompact Γ)
    (hΓg : ∀ q ∈ Γ, q.2 ∈ I.G.good ∧
      (∀ p : I.G.Mt, I.G.pr p = q.2 → I.G.comp p ∈ I.G.completeC) ∧
      ∀ f : unitAreaLocus A →ᵇ ℝ, Tendsto (fun T : ℝ =>
        (∫ s in (0 : ℝ)..T, f (SL2.uSL s • q.2)) / T) atTop
        (𝓝 (∫ x, f x ∂(q.1 : Measure (unitAreaLocus A)))))
    (dX : unitAreaLocus A → unitAreaLocus A → ℝ) (hdc : Continuous fun q : _ × _ => dX q.1 q.2)
    (hd0 : ∀ a b, dX a b ≤ 0 → a = b)
    (B : Set (ℝ × EuclideanSpace ℝ (Fin F.dk))) (hB : IsCompact B)
    (lbl : Dat → ProbabilityMeasure (unitAreaLocus A))
    (par : Dat → (Fin (pc + 1) → ℝ) → ℝ × EuclideanSpace ℝ (Fin F.dk))
    (hpar : ∀ w, Measurable (par w))
    (crd : Dat → EuclideanSpace ℝ (Fin F.dk) →L[ℝ] (Fin k → ℝ))
    (hcrd : ∀ w z, ‖crd w z‖ ≤ ‖z‖) : I.RelModelData F Dat pc k where
  C := C
  hC := hC
  hlab := hlab
  hQ := hQ
  E := ℝ
  l := 𝓝[>] (0 : ℝ)
  W₀ := graphW I F Γ dX
  B := B
  hB := hB
  hlimG := by
    intro e η p η₀ p₀ he _ hp hη hpt
    have := Labels.polishSpace_unitAreaLocus (g := g) (κ := κ) (A := A)
    choose y y' hy hy' hd using fun n => (hp n).1.1
    have hK2 : IsCompact (Prod.snd '' Γ) := hΓ.image continuous_snd
    obtain ⟨⟨a, a'⟩, -, φ, hφ, hlim⟩ := (hK2.prod hK2).tendsto_subseq
      (x := fun n => (y n, y' n)) fun n => ⟨⟨_, hy n, rfl⟩, ⟨_, hy' n, rfl⟩⟩
    have ha : Tendsto (y ∘ φ) atTop (𝓝 a) := (continuous_fst.tendsto _).comp hlim
    have ha' : Tendsto (y' ∘ φ) atTop (𝓝 a') := (continuous_snd.tendsto _).comp hlim
    have hηφ : Tendsto (η ∘ φ) atTop (𝓝 η₀) := hη.comp hφ.tendsto_atTop
    have hpφ : Tendsto (p ∘ φ) atTop (𝓝 p₀) := hpt.comp hφ.tendsto_atTop
    have hΓc : IsClosed Γ := hΓ.isClosed
    have hm : (η₀, a) ∈ Γ := hΓc.mem_of_tendsto (hηφ.prodMk_nhds ha)
      (Eventually.of_forall fun n => hy (φ n))
    have hm' : (η₀, a') ∈ Γ := hΓc.mem_of_tendsto (hηφ.prodMk_nhds ha')
      (Eventually.of_forall fun n => hy' (φ n))
    obtain ⟨hag, haC, hagen⟩ := hΓg _ hm
    obtain ⟨-, -, hagen'⟩ := hΓg _ hm'
    -- continuity of the translation at the limit point
    have hmemD : (F.eK p₀.2, a) ∈ F.J.D := by
      obtain ⟨q, hq⟩ := I.G.pr_surj a hag.2
      rw [← hq]
      exact F.J.mem_D _ q (haC q hq) (by rw [hq]; exact hag.1)
    have h1 : Tendsto (fun n => F.J.map (F.eK (p (φ n)).2, y (φ n))) atTop
        (𝓝 (F.J.map (F.eK p₀.2, a))) := by
      refine (F.J.continuousAt_map hmemD).tendsto.comp ?_
      exact ((F.eK.continuous.tendsto _).comp ((continuous_snd.tendsto _).comp hpφ)).prodMk_nhds ha
    have h2 : Tendsto (fun n => SL2.aSL (p (φ n)).1 • F.J.map (F.eK (p (φ n)).2, y (φ n))) atTop
        (𝓝 (SL2.aSL p₀.1 • F.J.map (F.eK p₀.2, a))) :=
      ((SL2.continuous_aSL.tendsto _).comp ((continuous_fst.tendsto _).comp hpφ)).smul h1
    have h3 : Tendsto (fun n => dX (SL2.aSL (p (φ n)).1 • F.J.map (F.eK (p (φ n)).2, y (φ n)))
        (y' (φ n))) atTop (𝓝 (dX (SL2.aSL p₀.1 • F.J.map (F.eK p₀.2, a)) a')) :=
      (hdc.tendsto _).comp (h2.prodMk_nhds ha')
    have h4 : Tendsto (fun n => e (φ n)) atTop (𝓝 0) :=
      (he.mono_right nhdsWithin_le_nhds).comp hφ.tendsto_atTop
    have h5 := hd0 _ _ (le_of_tendsto_of_tendsto' h3 h4 fun n => hd (φ n))
    refine ⟨a, Real.exp (2 * p₀.1), Real.exp_pos _, fun s => ?_, hagen, ?_⟩
    · rw [relMap_uSL I F.J _ hag haC, ← mul_smul, aSL_mul_uSL_comm', mul_smul]
    · rw [h5]
      exact hagen'
  lbl := lbl
  par := par
  hpar := hpar
  crd := crd
  hcrd := hcrd

end Model

end Sat6RelStage
end RationalBilliards
