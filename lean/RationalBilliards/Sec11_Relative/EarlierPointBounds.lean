/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec11_Relative.SourceRestrictions
import RationalBilliards.Sec11_Relative.RetainedRows

/-!
# The splitting and the lift slopes at the earlier point

"A uniform moment controls its norm at the earlier center" (tex 4747–4749), "using compact lift
slopes" (tex 4861), Proposition 5.3 (iii) (tex 1743–1752): the retained rows of a relative patch
are those whose centre has a bounded splitting and bounded slopes, and the loss is small
(`RelFcGeoL0`).
-/

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology
namespace RationalBilliards
namespace Sat10Rel

open Dynamics Moduli Thm18 StratumCharts StageChartsV2 StageCodingV3 StageIncV3 StageGraphObjs
  StageGoodBlocks StageDiscV7 DiscreteAssembly StageMixedV7 LabelMeas StageTestsV4 RelLists76
open StageRelV6 StageRelV7 StratumRel RelForecastTests MixedCase RelPins StageMixRelV9
  RelCocyclePin CocyclePinS Pencils115 RelFlat RelPrefix58
open MixRel22 (lwP)
open Sat7Rel

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)} {𝔐 : SurfaceModel g κ A}

/-- **The slope bound in rank one from the bounds of the rows** (tex 4861, 4880–4881) -/
theorem _root_.RationalBilliards.Sat7Rel.RowGeo0.toRowGeo {I : StratumInputs 𝔐 μ}
    {Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)} {p s : ℕ} {P : PlaqueAtlas I.G Wf p}
    {K : DiscreteConstants} (hd : K.d = I.G.V.dV) (hN : I.G.V.N = 2)
    {Rf : ℕ × P.𝒜 → Matrix (Fin K.d) (Fin K.m) ℝ} {c Cπ Cb Cx CG CY : ℝ} {pc : ℕ}
    {b : ∀ a, OrthonormalBasis (Fin (Module.finrank ℝ I.G.V.K - s)) ℝ (relQ I.G P hd s a)}
    {j : ℕ} {a a' : ℕ × P.𝒜} {x₀ : En K.d} {w : Fin (pc + 1) → En K.d}
    {dsp : (Fin (pc + 1) → ℝ) → ℝ × ℝ × (Fin (Module.finrank ℝ I.G.V.K - s) → ℝ)}
    {t : Fin (pc + 1) → ℝ} (h : RowGeo0 I P hd Rf c Cb Cx CG CY b j a a' x₀ w dsp t)
    (hCY : 0 ≤ CY)
    (hCπ : 1 + 2 * ‖Sat6RelRankOne.formCLM (omK I.G hd)‖ * |Cx| * CY ≤ Cπ) :
    RowGeo I P hd Rf c Cπ Cb Cx CG CY b j a a' x₀ w dsp t := by
  obtain ⟨ha, hs, htr, hbas, hrk, hyn0, hyD, hyD', hyn, hH, ht, hx, hxn, hx1, hrest⟩ := h
  refine ⟨ha, hs, htr, fun v hv q hq => ?_, hbas, hrk, hyn0, hyD, hyD', hyn, hH, ht, hx, hxn, hx1,
    hrest⟩
  have hs' : Module.finrank ℝ (relQnat I.G P hd a) = Module.finrank ℝ I.G.V.K - s := by
    have := finrank_relQnat I.G P hd a
    omega
  exact (Sat11Com.hang_rankOne P hd hN hs' hx hyD hx1 (abs_nonneg Cx) (hxn.trans (le_abs_self _))
    hyn0 (fun u v => (Sat6RelRankOne.formCLM (omK I.G hd)).le_opNorm₂ u v)
    (ContinuousLinearMap.opNorm_nonneg _) v hv q hq).trans
      (mul_le_mul_of_nonneg_right hCπ (norm_nonneg _))

/-- **The data of Lemmas 11.5, 11.6 on one patch in rank at least two, as asked**: the record
`RelFcGeoL` (classes and quotes there) without the bounds `hSc`, `hang` of its rows and without
their losses; also `hCS₀, hCl₀` (C, order of choices) and the share `C_d ε_b` in `hmS` (C).

Classes, those of `RelFcGeoL`: `hRtG, hctrR, hctr, hρd` (D); `hpairG, hcovG, hsrc` (kept at the
unfavourable class: they carry the geometry of the matched pair, tex 4747–4812); `P57` (Lemma 5.7:
constructed on the stratum, `Sat11Rel.plane57`); `hJj, hεP0` (C); `hbd, hthr, hεs, hAthr, hεA, hTU,
hUthr, hεU, hεP, hthrS, hεS` (C, thresholds; jointly possible for all large `m`);
`hCdt, hmS, hCπ, hCb, hCX, hHl, hM, hCG, hCY, hCS` (C); `hCS₀, hCl₀` (C); `hCz, hCθ, hδj, hκn, hκ1,
hκc, hδr, hCk, hc₂X, hζ1, hsmall, hσ, hsG, hsR, hshare` (C). -/
structure RelFcGeoL0 (I : StratumInputs 𝔐 μ) (Fm : I.RelModelIn) (RW : RelWalk I.G) (BL : BaseLaw
  RW)
    {Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)} {p₁ : ℕ} (s : ℕ) {pc : ℕ}
    (P : PlaqueAtlas I.G Wf p₁) {K : DiscreteConstants} (hd : K.d = I.G.V.dV)
    {ρ : Measure (unitAreaLocus A)} [IsFiniteMeasure ρ] {W : ℕ → unitAreaLocus A → ℝ} {Bst : ℝ}
    (hρM : ρ (μ.support)ᶜ = 0)
    (hρC : ∀ᵐ x ∂ρ, ∀ q : I.G.Mt, I.G.pr q = x → I.G.comp q ∈ I.G.completeC)
    (R : ChartRestV2 P ρ W Bst) (Rf : ℕ × P.𝒜 → Matrix (Fin K.d) (Fin K.m) ℝ) (c Cz : ℝ) (h : ℕ)
    (Λn lam ε Dl C₁ c₂ Ck : ℝ) (L mm j₀ : ℕ) {𝒜p : Type} [MeasurableSpace 𝒜p]
    (H : ℕ → Set (unitAreaLocus A)) (labp : ℕ → ℕ → unitAreaLocus A → ℤ × 𝒜p)
    (hlab : ∀ N j, Measurable (labp N j))
    (κp : ℕ → ℕ → Kernel (ℤ × 𝒜p) (chartsROfAtlas P ρ hρM hρC R).𝒜)
    (cube : ℕ → unitAreaLocus A → Fin (pc + 1) → ℝ)
    (gl : 𝒜p → (chartsROfAtlas P ρ hρM hρC R).𝒜) (εF : ℝ≥0∞)
    {Yb : Type} [MeasurableSpace Yb]
    (Φ : ℕ → ℕ → unitAreaLocus A × (chartsROfAtlas P ρ hρM hρC R).𝒜 → Yb) (Bad : Set Yb)
    (GM : GraphModel I Fm ((ℤ × 𝒜p) × (chartsROfAtlas P ρ hρM hρC R).𝒜) pc
      (Module.finrank ℝ I.G.V.K - s)) (ζ : ℝ) (HL : L114 RW Λn)
    (HA : RelTailsUp I.G.relCocycle (backwardClass BL.ρ) Λn) (HU : ShearTailU I.G BL.ρ) {nP : ℕ}
    (PS : unitAreaLocus A → Matrix (Fin (I.G.V.N - 2)) (Fin nP) ℝ) (χ : ℝ)
    (HS : RelPrefixTail I.G PS BL.ρ χ) (hr : 1 ≤ I.G.V.r) (hnP : nP = (I.G.V.N - 2) / 2)
    (hPSm : Measurable PS) (hPSi : ∀ x, Function.Injective (PS x).mulVec)
    (VP : Sat8Rel.VisitPrem RW BL PS) (εSb : ℝ≥0∞) (CS₀ Cl₀ : ℝ) :
    Type 1 where
  b : ∀ a, OrthonormalBasis (Fin (Module.finrank ℝ I.G.V.K - s)) ℝ (relQ I.G P hd s a)
  RtG : ℕ → ℕ → Set (((ℤ × 𝒜p) × (chartsROfAtlas P ρ hρM hρC R).𝒜) × (Fin (pc + 1) → ℝ))
  hRtG : ∀ N j, MeasurableSet (RtG N j)
  sG : ℝ≥0∞
  sR : ℝ≥0∞
  m₀ : ℝ≥0∞
  εB : ℝ≥0∞
  N₀ : ℕ
  δ : ℝ
  Vd : VisitFree RW BL K.d Λn Dl δ L mm HL HA HU PS hr hnP hPSm hPSi VP
  ctrR : ∀ N j, ((ℤ × 𝒜p) × (chartsROfAtlas P ρ hρM hρC R).𝒜) × (Fin (pc + 1) → ℝ) →
    ((Vd.EX N j).toA.toInS.C.B.toIn.toExc HL).Z
  hctrR : ∀ N j, Measurable (ctrR N j)
  Cd : ℝ≥0∞
  hρd : ρ ≤ Cd • BL.ρ
  hctr : ∀ N j, j₀ ≤ j → ∀ᵐ ω ∂(ρ.restrict (H j)), ∀ a,
    (Vd.EX N j).toA.toInS.pz (ctrR N j ((labp N j ω, a), cube j ω)) =
      SL2.aSL (-((Vd.EX N j).toA.toInS.Jv : ℝ)) • ω
  hbd : ∀ N j, j₀ ≤ j →
    Cd * ENNReal.ofReal ((Vd.EX N j).toA.toInS.C.B.toIn.toExc HL).bound ≤ εB
  hthr : ∀ N j, j₀ ≤ j → (Vd.EX N j).toA.toInS.C.thrA * (Vd.EX N j).toA.toInS.C.thrU ≤
    C₁ * Real.exp ((Λn + ε) * (L * mm))
  εA : ℝ≥0∞
  εU : ℝ≥0∞
  εS : ℝ≥0∞
  εs : ℝ
  hεs : 0 < εs
  hAthr : ∀ N j, j₀ ≤ j → ((I.G.V.N - 2 + I.G.V.r + 2).choose (iPpin (I.G.V.N - 2) I.G.V.r) : ℝ) ^
    2 *
    Real.exp (((L * mm : ℕ) : ℝ) * (Λn + εs)) ≤ (Vd.EX N j).toA.toInS.C.thrA
  hεA : Cd * ENNReal.ofReal (tailA HA hεs (L * mm) (iPpin (I.G.V.N - 2) I.G.V.r)) ≤ εA
  TU : ℝ
  hTU : 1 ≤ TU
  hUthr : ∀ N j, j₀ ≤ j → 2 ^ (I.G.V.N - 2 + I.G.V.r + 2) * (((I.G.V.N - 2 + I.G.V.r + 2).factorial
    : ℝ) *
    TU ^ (I.G.V.N - 2 + I.G.V.r + 2)) ≤ (Vd.EX N j).toA.toInS.C.thrU
  hεU : Cd * ENNReal.ofReal (HU.bd TU) ≤ εU
  εP : ℝ
  hεP : 0 < εP
  hthrS : ∀ N j, j₀ ≤ j →
    (Vd.EX N j).toA.toInS.C.Cθ * Real.exp ((χ + εP) * ((L * mm : ℕ) : ℝ)) ≤
    Real.exp (-(lam - ε) * (L * mm))
  hεS : Cd * ENNReal.ofReal (tailS HS Vd.hMt hεP (L * mm)) ≤ εS
  Cπ : ℝ
  Cb : ℝ
  Cx : ℝ
  CG : ℝ
  CY : ℝ
  CS : ℝ
  CX : ℝ
  Hl : ℝ
  M : ℕ
  κn : ℝ
  δr : ℝ
  xr : ((ℤ × 𝒜p) × (chartsROfAtlas P ρ hρM hρC R).𝒜) → En K.d
  wr : ((ℤ × 𝒜p) × (chartsROfAtlas P ρ hρM hρC R).𝒜) → Fin (pc + 1) → En K.d
  hJj : ∀ N j, j₀ ≤ j → Vd.Jv N j = j
  hεP0 : χ + εP < 0
  P57 : Sat11Rel.Plane57 I.G PS
  hpairG : ∀ N j, N₀ ≤ N → j₀ ≤ j → ∀ l, {t | (l, t) ∈ RtG N j}.Nonempty →
    GM.lbl l ∈ GM.C ∧
    ∃ Q : PairGeo0 s P hd Rf c j (lwP gl l) (Vd.EX N j) HL P57 {t | (l, t) ∈ RtG N j}
      (b (gl l.1.2)) (GM.model.model.toRelDisp76.dsp l) (fun t => ctrR N j (l, t))
      Cb Cx CG CY CX Hl M,
    Q.x₀ = xr l ∧ Q.w = wr l ∧ ∀ t, (l, t) ∈ RtG N j → ParRow I Fm hd GM (b (gl l.1.2)) l t
  hCdt : Cd ≠ ⊤
  Gsr : ℕ → ℕ → Set (unitAreaLocus A)
  mS : ℝ≥0∞
  hsrc : ∀ᶠ N : ℕ in atTop, ∑ j ∈ (Finset.Icc 1 N).filter (fun j => j₀ ≤ j),
    ρ (H j ∩ (Gsr N j)ᶜ) ≤ N * mS
  hcovG : ∀ N j, j₀ ≤ j →
    ∀ᵐ q ∂((ρ.restrict (H j)) ⊗ₘ (κp N j).comap (labp N j) (hlab N j)),
      q.1 ∈ Gsr N j → Φ N j q ∉ Bad → ((labp N j q.1, q.2), cube j q.1) ∈ RtG N j
  hCS₀ : CS₀ ≤ CS
  hCl₀ : CX * ((1 + Cl₀) * CX) ≤ Cπ
  hmS : mS + Cd * εSb < m₀
  hCπ : 0 ≤ Cπ
  hCb : (pc : ℝ) + 2 ≤ Cb
  hCX : 1 ≤ CX
  hHl : 0 < Hl
  hM : 1 ≤ M * Hl
  hCG : 0 ≤ CG
  hCY : 0 ≤ CY
  hCS : 0 ≤ CS
  hCz : ((Module.finrank ℝ I.G.V.K - s : ℕ) : ℝ) *
    (Cπ * (1 + CX * (CS * CX)) * (CG * Cx)) ≤ Cz
  hCθ : ∀ N j, j₀ ≤ j → CX * (CG * c * Cx + Cz * c) ≤ (Vd.EX N j).toA.toInS.C.Cθ
  hδj : CG * c * Real.exp (-(j₀ : ℝ)) * CY ≤ δr
  hκn : 0 ≤ κn
  hκ1 : κn ≤ 1
  hκc : κn * (2 * (Cx * CY)) ≤ 1
  hδr : 0 ≤ δr
  hCk : (((Module.finrank ℝ I.G.V.K - s : ℕ) : ℝ) + 1) * (1 + Cπ) ≤ Ck
  hc₂X : c₂ * CX ≤ 1
  hζ1 : ζ ≤ 1
  hsmall : CX * (Cπ * (1 + CX * (CS * CX)) * (((Module.finrank ℝ I.G.V.K - s : ℕ) : ℝ) * (2 * ζ))) ≤
    Real.exp (-(Dl + 2) * mm)
  hσ : 0 < κn * (tauRel h - δr) - ‖Sat6RelRankOne.formCLM (omK I.G hd)‖ * δr
  hsG : GM.model.model.toRelDisp76.M₀ * (ENNReal.ofReal ((4 * ((pc + 1 : ℕ) : ℝ) + 4) * Real.exp
    (-(mm : ℝ)) /
    (tauRel h * c / Cb)) + (Module.finrank ℝ I.G.V.K - s : ℕ) *
      (M * ENNReal.ofReal (Hl * δ))) ≤ sG
  hsR : ENNReal.ofReal ((4 * ((pc + 1 : ℕ) : ℝ) + 4) * (2 * ζ) /
    ((κn * (tauRel h - δr) - ‖Sat6RelRankOne.formCLM (omK I.G hd)‖ * δr) / Cb)) ≤ sR
  hshare : ((m₀ + (εA + εU + εS)) + εB) + (sG + sR) ≤ εF

set_option maxHeartbeats 800000 in
/-- **The data of the retained rows with a bounded splitting**, see the module docstring; `hSb` is
`Sat11Com.exists_srcBd` -/
theorem RelFcGeoL0.exists_geoL {I : StratumInputs 𝔐 μ} {Fm : I.RelModelIn}
    {RW : RelWalk I.G} {BL : BaseLaw RW}
    {Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)} {p₁ s pc : ℕ}
    {P : PlaqueAtlas I.G Wf p₁} {K : DiscreteConstants} {hd : K.d = I.G.V.dV}
    {ρ : Measure (unitAreaLocus A)} [IsFiniteMeasure ρ] {W : ℕ → unitAreaLocus A → ℝ} {Bst : ℝ}
    {hρM : ρ (μ.support)ᶜ = 0}
    {hρC : ∀ᵐ x ∂ρ, ∀ q : I.G.Mt, I.G.pr q = x → I.G.comp q ∈ I.G.completeC}
    {R : ChartRestV2 P ρ W Bst} {Rf : ℕ × P.𝒜 → Matrix (Fin K.d) (Fin K.m) ℝ} {c Cz : ℝ} {h : ℕ}
    {Λn lam ε Dl C₁ c₂ Ck : ℝ} {L mm j₀ : ℕ} {𝒜p : Type} [MeasurableSpace 𝒜p]
    {H : ℕ → Set (unitAreaLocus A)}
    {labp : ℕ → ℕ → unitAreaLocus A → ℤ × 𝒜p}
    {hlab : ∀ N j, Measurable (labp N j)}
    {κp : ℕ → ℕ → Kernel (ℤ × 𝒜p) (chartsROfAtlas P ρ hρM hρC R).𝒜}
    {cube : ℕ → unitAreaLocus A → Fin (pc + 1) → ℝ}
    {gl : 𝒜p → (chartsROfAtlas P ρ hρM hρC R).𝒜} {εF : ℝ≥0∞}
    {Yb : Type} [MeasurableSpace Yb]
    {Φ : ℕ → ℕ → unitAreaLocus A × (chartsROfAtlas P ρ hρM hρC R).𝒜 → Yb} {Bad : Set Yb}
    {GM : GraphModel I Fm ((ℤ × 𝒜p) × (chartsROfAtlas P ρ hρM hρC R).𝒜) pc
      (Module.finrank ℝ I.G.V.K - s)} {ζ : ℝ} {HL : L114 RW Λn}
    {HA : RelTailsUp I.G.relCocycle (backwardClass BL.ρ) Λn} {HU : ShearTailU I.G BL.ρ} {nP : ℕ}
    {PS : unitAreaLocus A → Matrix (Fin (I.G.V.N - 2)) (Fin nP) ℝ} {χ : ℝ}
    {HS : RelPrefixTail I.G PS BL.ρ χ} {hr : 1 ≤ I.G.V.r} {hnP : nP = (I.G.V.N - 2) / 2}
    {hPSm : Measurable PS} {hPSi : ∀ x, Function.Injective (PS x).mulVec}
    {VP : Sat8Rel.VisitPrem RW BL PS}
    [hκ : ∀ N j, IsMarkovKernel (κp N j)] {εSb : ℝ≥0∞} {CS₀ Cl₀ : ℝ} (hCl₀0 : 0 ≤ Cl₀)
    (F : RelFcGeoL0 I Fm RW BL s P hd hρM hρC R Rf c Cz h Λn lam ε Dl C₁ c₂ Ck L mm j₀ H labp hlab
      κp
      cube gl εF Φ Bad GM ζ HL HA HU PS χ HS hr hnP hPSm hPSi VP εSb CS₀ Cl₀)
    (hSb : ∀ J : ℕ, BL.ρ (Sat11Com.SrcBd I.G PS F.Vd.Hc F.Vd.Kc CS₀ Cl₀ J)ᶜ ≤ εSb) :
    ∃ F' : RelFcGeoL I Fm RW BL s P hd hρM hρC R Rf c Cz h Λn lam ε Dl C₁ c₂ Ck L mm j₀ H labp hlab
      κp
      cube gl εF Φ Bad GM ζ HL HA HU PS χ HS hr hnP hPSm hPSi VP,
      F'.P57 = F.P57 ∧ F'.Vd.Hc = F.Vd.Hc ∧ F'.Vd.Kc = F.Vd.Kc ∧ F'.xr = F.xr ∧ F'.wr = F.wr ∧
        ∀ N j, F'.Gsr N j ⊆ F.Gsr N j := by
  set Sb : ℕ → Set (unitAreaLocus A) := fun J =>
    (toMeasurable BL.ρ (Sat11Com.SrcBd I.G PS F.Vd.Hc F.Vd.Kc CS₀ Cl₀ J)ᶜ)ᶜ with hSbd
  have hSbs : ∀ J, Sb J ⊆ Sat11Com.SrcBd I.G PS F.Vd.Hc F.Vd.Kc CS₀ Cl₀ J := fun J =>
    compl_subset_comm.1 (subset_toMeasurable _ _)
  have hSbm : ∀ J, MeasurableSet (Sb J) := fun J => (measurableSet_toMeasurable _ _).compl
  have hSbl : ∀ J, ρ (Sb J)ᶜ ≤ F.Cd * εSb := fun J => by
    refine (F.hρd _).trans ?_
    change F.Cd * BL.ρ (Sb J)ᶜ ≤ _
    rw [hSbd]
    simp only [compl_compl, measure_toMeasurable]
    exact mul_le_mul_right (hSb J) _
  have hpm : ∀ N j, MeasurableSet {q | SL2.aSL (j : ℝ) • (F.Vd.EX N j).toA.toInS.pz (F.ctrR N j q) ∈
      Sb j} := fun N j =>
    ((measurable_const_smul (SL2.aSL (j : ℝ))).comp
      ((F.Vd.EX N j).toA.toInS.hpz.comp (F.hctrR N j))) (hSbm j)
  have hJ : ∀ N j, j₀ ≤ j → (F.Vd.EX N j).toA.toInS.Jv = j := fun N j hj =>
    (F.Vd.EX_Jv N j).trans (F.hJj N j hj)
  have hCX : 0 ≤ F.CX := zero_le_one.trans F.hCX
  refine ⟨{
    RtG := fun N j => F.RtG N j ∩ {q | SL2.aSL (j : ℝ) • (F.Vd.EX N j).toA.toInS.pz (F.ctrR N j q) ∈
      Sb j}
    hRtG := fun N j => (F.hRtG N j).inter (hpm N j)
    hpairG := fun N j hN hj l hne => by
      have hss : {t | (l, t) ∈ F.RtG N j ∩ {q | SL2.aSL (j : ℝ) •
          (F.Vd.EX N j).toA.toInS.pz (F.ctrR N j q) ∈ Sb j}} ⊆ {t | (l, t) ∈ F.RtG N j} :=
        fun t ht => ht.1
      obtain ⟨hlC, Q, hx, hw, hpar⟩ := F.hpairG N j hN hj l (hne.mono hss)
      obtain ⟨t₀, ht₀⟩ := hne
      have hω : ∀ t, (l, t) ∈ F.RtG N j ∩ {q | SL2.aSL (j : ℝ) •
          (F.Vd.EX N j).toA.toInS.pz (F.ctrR N j q) ∈ Sb j} →
          SL2.aSL ((F.Vd.EX N j).toA.toInS.Jv : ℝ) • (F.Vd.EX N j).toA.toInS.pz (F.ctrR N j (l, t))
            ∈
            Sat11Com.SrcBd I.G PS F.Vd.Hc F.Vd.Kc CS₀ Cl₀ (F.Vd.EX N j).toA.toInS.Jv := fun t ht =>
              by
        rw [hJ N j hj]; exact hSbs j ht.2
      refine ⟨hlC, { Q.mono hss with hang := ?_, hSc := ?_ }, hx, hw, fun t ht => hpar t ht.1⟩
      · have h1 := Sat11Com.hang_of_srcBd P hd Q.ha Q.hs Q.hPD Q.hDP (F.Vd.EX N j).toA.toInS.eV
          (p := Q.pt t₀) (by rw [Q.hpt _ ht₀.1]; exact F.Vd.pz_good N j _) (Q.hptc _ ht₀.1) Q.hxs
          (Q.plane_eq _ ht₀.1) hCX hCl₀0 (Q.hXn _ ht₀.1) (Q.hXi _ ht₀.1) (hω t₀ ht₀) (by
            rw [Q.hpt _ ht₀.1, smul_smul, SL2.aSL_mul, neg_add_cancel, SL2.aSL_zero, one_smul])
        exact fun v hv q hq => (h1 v hv q hq).trans (mul_le_mul_of_nonneg_right F.hCl₀
          (norm_nonneg _))
      · intro t ht θ
        obtain ⟨Pn, h1, h2⟩ := visitFree_EP F.Vd N j
        have h3 := hω t ht
        rw [← h1, ← h2] at h3
        exact (Sat11Com.Sc_le_of_srcBd Pn h3 θ).trans (mul_le_mul_of_nonneg_right F.hCS₀
          (Real.sqrt_nonneg _))
    Gsr := fun N j => F.Gsr N j ∩ Sb j
    mS := F.mS + F.Cd * εSb
    hsrc := sum_loss2 ρ H F.Gsr Sb j₀ F.hsrc hSbl
    hcovG := fun N j hj => by
      have h0 := ae_compProd_fst ((κp N j).comap (labp N j) (hlab N j)) (F.hctr N j hj)
      filter_upwards [F.hcovG N j hj, h0] with q h1 h2 hs hb
      refine ⟨h1 hs.1 hb, ?_⟩
      show SL2.aSL (j : ℝ) • (F.Vd.EX N j).toA.toInS.pz _ ∈ Sb j
      rw [h2 q.2, hJ N j hj, smul_smul, SL2.aSL_mul, add_neg_cancel, SL2.aSL_zero, one_smul]
      exact hs.2
    hmS := F.hmS
    b := F.b
    sG := F.sG
    sR := F.sR
    m₀ := F.m₀
    εB := F.εB
    N₀ := F.N₀
    δ := F.δ
    Vd := F.Vd
    ctrR := F.ctrR
    hctrR := F.hctrR
    Cd := F.Cd
    hρd := F.hρd
    hctr := F.hctr
    hbd := F.hbd
    hthr := F.hthr
    εA := F.εA
    εU := F.εU
    εS := F.εS
    εs := F.εs
    hεs := F.hεs
    hAthr := F.hAthr
    hεA := F.hεA
    TU := F.TU
    hTU := F.hTU
    hUthr := F.hUthr
    hεU := F.hεU
    εP := F.εP
    hεP := F.hεP
    hthrS := F.hthrS
    hεS := F.hεS
    Cπ := F.Cπ
    Cb := F.Cb
    Cx := F.Cx
    CG := F.CG
    CY := F.CY
    CS := F.CS
    CX := F.CX
    Hl := F.Hl
    M := F.M
    κn := F.κn
    δr := F.δr
    xr := F.xr
    wr := F.wr
    hJj := F.hJj
    hεP0 := F.hεP0
    P57 := F.P57
    hCdt := F.hCdt
    hCπ := F.hCπ
    hCb := F.hCb
    hCX := F.hCX
    hHl := F.hHl
    hM := F.hM
    hCG := F.hCG
    hCY := F.hCY
    hCS := F.hCS
    hCz := F.hCz
    hCθ := F.hCθ
    hδj := F.hδj
    hκn := F.hκn
    hκ1 := F.hκ1
    hκc := F.hκc
    hδr := F.hδr
    hCk := F.hCk
    hc₂X := F.hc₂X
    hζ1 := F.hζ1
    hsmall := F.hsmall
    hσ := F.hσ
    hsG := F.hsG
    hsR := F.hsR
    hshare := F.hshare }, rfl, rfl, rfl, rfl, rfl, fun N j => inter_subset_left⟩

end Sat10Rel
end RationalBilliards
