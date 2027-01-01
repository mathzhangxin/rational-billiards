/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec08_Matching.LimitPositionPositive
import RationalBilliards.Sec08_Matching.TerminalPairsLimitStatements

/-!
# The frames of the positive stages at almost every source

The frame (7.3) of the label at the marked lift of almost every source of a positive stage
(`ae_frAt_pos`, tex 2457–2482), and the displacement of a retained pair in the coordinates of the
stage (`pairClose_of`, tex 3382–3403).
-/

open MeasureTheory Set Filter Topology Matrix
open scoped ENNReal NNReal MatrixGroups

namespace RationalBilliards
namespace Sat17Com

open MixedCase Dynamics Moduli Thm18 GeomAtlas Sat11Com StratumCharts StageChartsV2 Sat14Disc
open StageTestsV4 StageCodingV3 Sat10Len Sat10Geom Sat10Rel Sat14Com Sat15Com Sat13Disc
open Thm18.Cover Thm18.Cover.FlatBundle Thm18.GeomCoords Thm18.CaseQFree Thm18.CanonPlanes
open Thm18.CanonData Thm18.Sat6L717 Sat16Disc StratumDisc2 Sat8Depth Sat17Disc StratumInputs
open Sat8Limit SheetInputs

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)} {𝔐 : SurfaceModel g κ A}
  {I : StratumInputs 𝔐 μ}

section Fr

variable {dw dq : ℕ} {lab : unitAreaLocus A → Measure (unitAreaLocus A)}

/-- the Borel condition behind the frame (7.3): the columns of `A` in the plane of `Wt`, `e` in the
plane of `Wp` and off that of `Wt` -/
def frSet {n n' : ℕ} (Pc : CaseParam.PCoord I (Measure (unitAreaLocus A)) dw dq)
    (lab : unitAreaLocus A → Measure (unitAreaLocus A))
    (Wt : Measure (unitAreaLocus A) × I.G.Mt → Matrix (Fin I.G.V.dV) (Fin n) ℝ)
    (Wp : Measure (unitAreaLocus A) × I.G.Mt → Matrix (Fin I.G.V.dV) (Fin n') ℝ) : Set I.G.Mt :=
  {q | (∀ k : Fin dw, (Pc.D (lab (I.G.pr q))).A q *ᵥ Pi.single k 1 ∈
      LinearMap.range (Wt (lab (I.G.pr q), q)).mulVecLin) ∧
    (Pc.D (lab (I.G.pr q))).e q ∈ LinearMap.range (Wp (lab (I.G.pr q), q)).mulVecLin ∧
    (Pc.D (lab (I.G.pr q))).e q ∉ LinearMap.range (Wt (lab (I.G.pr q), q)).mulVecLin}

lemma measurableSet_frSet {n n' : ℕ} {Pc : CaseParam.PCoord I (Measure (unitAreaLocus A)) dw dq}
    (hlab : Measurable lab)
    {Wt : Measure (unitAreaLocus A) × I.G.Mt → Matrix (Fin I.G.V.dV) (Fin n) ℝ}
    {Wp : Measure (unitAreaLocus A) × I.G.Mt → Matrix (Fin I.G.V.dV) (Fin n') ℝ}
    (hWt : Measurable Wt) (hWp : Measurable Wp) : MeasurableSet (frSet Pc lab Wt Wp) := by
  have g2 : Measurable fun q : I.G.Mt => (lab (I.G.pr q), q) :=
    (hlab.comp I.G.pr_cont.measurable).prodMk measurable_id
  have m1 := Pc.measurable_A.comp g2
  have m2 := Pc.measurable_e.comp g2
  have a1 : ∀ k : Fin dw, MeasurableSet {q : I.G.Mt |
      (Pc.D (lab (I.G.pr q))).A q *ᵥ Pi.single k 1 ∈
        LinearMap.range (Wt (lab (I.G.pr q), q)).mulVecLin} := fun k =>
    Sat12Mix.measurableSet_mem_range.preimage
      ((CoordData.measurable_mulVec_gen m1 measurable_const).prodMk (hWt.comp g2))
  have a2 := Sat12Mix.measurableSet_mem_range.preimage (m2.prodMk (hWp.comp g2))
  have a3 := Sat12Mix.measurableSet_mem_range.preimage (m2.prodMk (hWt.comp g2))
  have e : frSet Pc lab Wt Wp = (⋂ k : Fin dw, {q : I.G.Mt |
      (Pc.D (lab (I.G.pr q))).A q *ᵥ Pi.single k 1 ∈
        LinearMap.range (Wt (lab (I.G.pr q), q)).mulVecLin}) ∩ (((fun q : I.G.Mt =>
          ((Pc.D (lab (I.G.pr q))).e q, Wp (lab (I.G.pr q), q))) ⁻¹'
            {x | x.1 ∈ LinearMap.range x.2.mulVecLin}) ∩ ((fun q : I.G.Mt =>
          ((Pc.D (lab (I.G.pr q))).e q, Wt (lab (I.G.pr q), q))) ⁻¹'
            {x | x.1 ∈ LinearMap.range x.2.mulVecLin})ᶜ) := by
    ext q
    simp only [frSet, mem_ofPred_eq, mem_inter_iff, mem_iInter, mem_preimage, mem_compl_iff]
  rw [e]
  exact (MeasurableSet.iInter a1).inter (a2.inter a3.compl)

/-- a frame whose columns lie in `R` has its values in `R` -/
lemma mulVec_mem_of_cols {n k : ℕ} {M : Matrix (Fin n) (Fin k) ℝ}
    {R : Submodule ℝ (Fin n → ℝ)} (h : ∀ i : Fin k, M *ᵥ Pi.single i 1 ∈ R) (u : Fin k → ℝ) :
    M *ᵥ u ∈ R := by
  have e : M.mulVecLin u = ∑ i, u i • (M *ᵥ Pi.single i 1) := by
    conv_lhs => rw [pi_eq_sum_univ' u]
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_smul, mulVecLin_apply]
  rw [← mulVecLin_apply, e]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (h i)

variable {FI : FlatInputs I.G} {Fl : ∀ k, k ≤ I.G.V.N - 2 → FlatBundle FI 0 → bSub FI k}
  {Kc : ℕ → Set (unitAreaLocus A)} {Γm Γp : ℕ → ℝ}
  {ν : Measure (unitAreaLocus A)} [IsProbabilityMeasure ν]

set_option maxHeartbeats 1600000 in
/-- **the frame (7.3) at almost every source of a positive stage** (tex 2457–2482) -/
theorem ae_frAt_pos (I7 : Sec7Inputs I.G) (GD : GeomData I) {s ℓ : ℕ}
    (hL : LabelData ν lab) (h₀ : IsLabelling ν lab)
    (hgood : ∀ᵐ x ∂ν, x ∈ I.G.good) (hνM : ν (μ.support)ᶜ = 0)
    (hνC : ∀ᵐ x ∂ν, ∀ q : I.G.Mt, I.G.pr q = x → I.G.comp q ∈ I.G.completeC)
    (hRd : FlagFlow.DiagCharts I FI Fl Kc Γm Γp)
    (hgap : ∀ i ≤ (I.G.V.N - 2) / 2, Γm i + Γp i < 2 * (I.Λ i + 1))
    (hFl : FlagE I FI ν Kc Γm Γp Fl) (hℓ : ℓ < (I.G.V.N - 2) / 2)
    {S : Set (Measure (unitAreaLocus A))} (hSm : MeasurableSet S)
    (hSs : ∀ η ∈ S, Module.finrank ℝ (I.relStab η) = s) :
    ∀ᵐ ω ∂ν, lab ω ∈ S →
      ((DlPos I7 GD FI Fl hFl.1.1 ν lab s ℓ).D (lab ω)).Full (I.G.sec ω) →
      FrAt FI Fl (lab ω) s ℓ ((DlPos I7 GD FI Fl hFl.1.1 ν lab s ℓ).D (lab ω)) (I.G.sec ω) := by
  have := countablyGenerated_idx GD
  have := measurableEq_idx GD
  have := Labels.polishSpace_unitAreaLocus (g := g) (κ := κ) (A := A)
  have hP : ∀ᵐ x ∂ν, IsProbabilityMeasure (lab x) := h₀.2.mono fun z hz => hz.1
  have hRν : ∀ᵐ x ∂ν, I.RdGood FI Fl (I.Gd57 FI Kc Γm Γp Fl) x := by
    have h := hFl.2.2 0
    have e : (fun y : unitAreaLocus A => SL2.aSL (-((0 : ℕ) : ℝ)) • y) = id := by
      funext y; simp [SL2.aSL_zero]
    rwa [e, Measure.map_id] at h
  have hRl := ae_ae_of_bind ν lab hL.meas hL.bind hRν
  have hcl := ae_ae_of_bind ν lab hL.meas hL.bind hνC
  set ρ := ν.map fun z => codeL I (lab z) with hρ
  have hPD := posDataQ_DposC I7 ρ GD FI Fl hFl.1.1 Kc Γm Γp hRd hgap hL.meas hρ hP hRl hcl
    (s := s) hℓ
  have hSf := ae_SfrC I7 ρ hL.meas hρ hP
  have hrW : ∀ {η : Measure (unitAreaLocus A)} (k : ℕ) (q : I.G.Mt),
      Module.finrank ℝ (I.relStab η) = s →
      LinearMap.range (SfrC I7 ρ s η).mulVecLin = I.relStab η →
      LinearMap.range (WposFC I7 ρ FI Fl s k (η, q)).mulVecLin =
        LinearMap.range (I.WposF FI Fl η s k q).mulVecLin := fun {η} k q hs h => by
    rw [WposFC, I.range_WposG, h, I.range_WposF FI Fl hs]
  set Pc := DlPos I7 GD FI Fl hFl.1.1 ν lab s ℓ with hPc
  have hset : ∀ᵐ z ∂ν, lab z ∈ S → ∀ᵐ q ∂(I.G.lift (lab z)),
      q ∈ frSet Pc lab (WposFC I7 ρ FI Fl s ℓ) (WposFC I7 ρ FI Fl s (ℓ + 1)) := by
    filter_upwards [hPD, hSf, hL.atom] with z h1 h2 h3 hz
    have h4 := (h1 (hSs _ hz)).2
    have h5 := (h2 s (hSs _ hz)).1.1
    filter_upwards [h4, ae_lift_lab_eq I.G lab h3] with q a1 a2
    refine ⟨fun k => ?_, ?_, ?_⟩
    · rw [a2, hrW ℓ q (hSs _ hz) h5]; exact a1.1.1 _
    · rw [a2, hrW (ℓ + 1) q (hSs _ hz) h5]; exact a1.1.2.2.2.1
    · rw [a2, hrW ℓ q (hSs _ hz) h5]; exact a1.1.2.2.2.2
  have hset' := ae_lifts_of_ae_lift I7 ν hνM hgood hL hSm (measurableSet_frSet (Pc := Pc)
    hL.meas (measurable_WposFC I7 ρ FI Fl hFl.1.1 s ℓ)
      (measurable_WposFC I7 ρ FI Fl hFl.1.1 s (ℓ + 1))) hset
  filter_upwards [hgood, hset', hPD, hSf] with ω a2 a4 a6 a7 hω hfull
  have hpr : I.G.pr (I.G.sec ω) = ω := I.G.pr_sec ω a2.2
  have hs := hSs _ hω
  have hSr := (a7 s hs).1.1
  obtain ⟨b1, b2, b3⟩ := a4 hω _ hpr
  rw [hpr] at b1 b2 b3
  rw [hrW (ℓ + 1) _ hs hSr] at b2
  rw [hrW ℓ _ hs hSr] at b3
  refine ⟨hs, fun v => ?_, b2, b3, (a6 hs).1, hfull⟩
  exact mulVec_mem_of_cols (fun k => by rw [← hrW ℓ _ hs hSr]; exact b1 k) v

end Fr

section Conv

variable {FI : FlatInputs I.G} {Fl : ∀ k, k ≤ I.G.V.N - 2 → FlatBundle FI 0 → bSub FI k}
  {r : ℕ} {hr1 : r + 1 ≤ I.G.V.N - 2} {dw dq : ℕ}
  {Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)} {p : ℕ} {P : PlaqueAtlas I.G Wf p}
  {Pc : CaseParam.PCoord I (Measure (unitAreaLocus A)) dw dq}
  {lab : unitAreaLocus A → Measure (unitAreaLocus A)}

/-- **the displacement in the coordinates of the stage** (tex 3382–3403): the displacement of
`exists_pos_close`, written with the parts `H, Δ` of the correction and the terminal representative
`f_Y`, is `𝒟_{γ₁} ξ` of `Sat17Disc.PairClose` -/
theorem pairClose_of {GD : GeomData I} {Pf : I.G.Mt → Matrix (Fin I.G.V.dV) (Fin I.G.V.dV) ℝ}
    {ln : ℕ × P.𝒜 → Fin I.G.V.N → ℝ} {e : ℝ} {mm : ℤ} {j : ℕ} {Y ω' : unitAreaLocus A}
    {a a' : ℕ × P.𝒜} {x : Fin p → ℝ} (hE : PlaqueAtlasT.earlyPt P j Y = (a, x))
    (ha : P.cmp a.2 ∈ I.G.completeC) (hpg : I.G.pr (P.plaqueEv (a.2, x)) ∈ I.G.good)
    (hps : I.G.sec (I.G.pr (P.plaqueEv (a.2, x))) = P.plaqueEv (a.2, x))
    (hYd : Y = SL2.aSL (j : ℝ) • I.G.pr (P.plaqueEv (a.2, x)))
    (hW : eucl (I.wCan FI (Fl r (Nat.le_of_succ_le hr1)) (Fl (r + 1) hr1) (τB FI Y)) ≠ 0)
    (hl : ln a ⬝ᵥ flatRep I FI (Fl r (Nat.le_of_succ_le hr1)) (Fl (r + 1) hr1) j Y ≠ 0)
    (hZ0 : (Pc.D (lab Y)).e (Z0 I (I.G.sec Y)) = (Pc.D (lab Y)).e (I.G.sec Y))
    (h : dist (cenCode I GD Pf lab (I.G.sec Y)) (cenCode I GD Pf lab (I.G.sec ω')) +
      dist (relC (coordsN (Pc.D (lab (I.G.pr (I.G.sec Y)))) (I.G.sec Y)).1
        (coordsN (Pc.D (lab (I.G.pr (I.G.sec ω')))) (I.G.sec ω')).1)
        (-Real.log (I.G.V.Ωf (rowX P a.2 x) (labRow I.G P a')),
          Real.exp j * I.G.V.Ωf (I.G.ρ (Sat13Rel.trMat I.G j
            (P.plaqueEv (a.2, x)))⁻¹ (HmB P a a' (rowX P a.2 x))) (fN I FI Fl hr1 Y) /
              I.G.V.Ωf ((Pc.D (lab Y)).e (I.G.sec Y)) (fN I FI Fl hr1 Y),
          zCo I.G.V (labFrame I.G P a) (Pc.D (lab Y)).ιQ
            (Real.exp j • DeB P a a' (rowX P a.2 x))) ≤ e) :
    PairClose P FI (Fl r (Nat.le_of_succ_le hr1)) (Fl (r + 1) hr1) Pc lab ln GD Pf e mm j Y a'
      ω' := by
  have h1 : labFrame I.G P a *ᵥ srcCone I.G P j Y = rowX P a.2 x := by
    rw [srcCone, hE, labFrame_cons I.G P ha]; rfl
  have h2 := parts_frame (P := P) (a := a) (a' := a') ha (srcCone I.G P j Y)
  rw [h1] at h2
  have h3 := scalar_eq (FI := FI) (Fl := Fl) (hr1 := hr1) hpg hps j hYd hW hl mm
    ((Pc.D (lab Y)).e (I.G.sec Y)) (HmB P a a' (rowX P a.2 x))
  have hg1 : (PlaqueAtlasT.earlyPt P j Y).1 = a := by rw [hE]
  unfold PairClose
  refine le_trans (le_of_eq ?_) h
  congr 2
  unfold dScale xiD
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · show -Real.log (I.G.V.Ωf (labFrame I.G P (PlaqueAtlasT.earlyPt P j Y).1 *ᵥ srcCone I.G P j Y)
      (labRow I.G P a')) = _
    rw [hg1, h1]
  · show gam I FI _ _ Pc lab mm j Y (ln (PlaqueAtlasT.earlyPt P j Y).1) *
      xi2 I FI _ _ P ln mm j Y a' = _
    rw [← h3]
    unfold gam xi2 pairE eT
    rw [hZ0, hg1, h2.1]
  · show (1 : ℝ) • linv (qEmb I.G.V (labFrame I.G P (PlaqueAtlasT.earlyPt P j Y).1)
      (Pc.D (lab Y)).ιQ) (Real.exp (j : ℝ) • (((1 - absProj I.G) *
        gIncL I.G P (PlaqueAtlasT.earlyPt P j Y).1 a') *ᵥ srcCone I.G P j Y)) = _
    rw [one_smul, hg1, ← h2.2]
    rfl

end Conv

end Sat17Com
end RationalBilliards
