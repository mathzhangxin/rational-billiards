/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec07_Leaves.PositiveStageFrames
import RationalBilliards.Sec08_Matching.NegativeVisitDisplacement

/-!
# The frame (7.3) at the sources of a negative stage

`Sat17Com.ae_frNeg`: at the marked lift of almost every source of a negative stage the frame of the
label has the properties of (7.3) (tex 2492–2499).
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

variable {lab : unitAreaLocus A → Measure (unitAreaLocus A)}
variable {FI : FlatInputs I.G} {Fl : ∀ k, k ≤ I.G.V.N - 2 → FlatBundle FI 0 → bSub FI k}
  {Kc : ℕ → Set (unitAreaLocus A)} {Γm Γp : ℕ → ℝ}
  {ν : Measure (unitAreaLocus A)} [IsProbabilityMeasure ν]

omit [IsProbabilityMeasure ν] in
set_option maxHeartbeats 1600000 in
/-- **the frame (7.3) at almost every source of a negative stage** (tex 2492–2499) -/
theorem ae_frNeg (I7 : Sec7Inputs I.G) (GD : GeomData I)
    (hL : LabelData ν lab) (h₀ : IsLabelling ν lab)
    (hgood : ∀ᵐ x ∂ν, x ∈ I.G.good) (hνM : ν (μ.support)ᶜ = 0)
    (hνC : ∀ᵐ x ∂ν, ∀ q : I.G.Mt, I.G.pr q = x → I.G.comp q ∈ I.G.completeC)
    (hRd : FlagFlow.DiagCharts I FI Fl Kc Γm Γp)
    (hgap : ∀ i ≤ (I.G.V.N - 2) / 2, Γm i + Γp i < 2 * (I.Λ i + 1))
    (hFl : FlagE I FI ν Kc Γm Γp Fl) {k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ (I.G.V.N - 2) / 2)
    {S : Set (Measure (unitAreaLocus A))} (hSm : MeasurableSet S) :
    ∀ᵐ ω ∂ν, lab ω ∈ S →
      ((DlNeg I7 GD FI Fl hFl.1.1 k).D (lab ω)).Full (I.G.sec ω) →
      FrNeg FI Fl k ((DlNeg I7 GD FI Fl hFl.1.1 k).D (lab ω)) (I.G.sec ω) := by
  have := countablyGenerated_idx GD
  have := measurableEq_idx GD
  have := Labels.polishSpace_unitAreaLocus (g := g) (κ := κ) (A := A)
  have hP : ∀ᵐ x ∂ν, IsProbabilityMeasure (lab x) := h₀.2.mono fun z hz => hz.1
  have hfin : ∀ᵐ z ∂ν, IsFiniteMeasure (lab z) := hP.mono fun _ _ => inferInstance
  have hRν : ∀ᵐ x ∂ν, I.RdGood FI Fl (I.Gd57 FI Kc Γm Γp Fl) x := by
    have h := hFl.2.2 0
    have e : (fun y : unitAreaLocus A => SL2.aSL (-((0 : ℕ) : ℝ)) • y) = id := by
      funext y; simp [SL2.aSL_zero]
    rwa [e, Measure.map_id] at h
  have hgoodL := Top38D.ae_map_goodLabels hL.meas hL.bind hfin (hRν.and hνC)
  have hPD : ∀ᵐ z ∂ν, I.NegData FI Kc Γm Γp Fl k (lab z)
      ((Top38D.DnegC I7 GD FI Fl hFl.1.1 k).D (lab z)) :=
    ae_of_ae_map hL.meas.aemeasurable
      (Top38D.negStageData_DnegC I7 GD FI Fl hFl.1.1 Kc Γm Γp hRd hgap hgoodL hk1 hkn)
  set Pc := DlNeg I7 GD FI Fl hFl.1.1 k with hPc
  have hset : ∀ᵐ z ∂ν, lab z ∈ S → ∀ᵐ q ∂(I.G.lift (lab z)),
      q ∈ frSet Pc lab (fun x => I.WnegF FI Fl (I.dwn k + 1) k x.2)
        (fun x => I.WnegF FI Fl (I.dwn k + 2) (k - 1) x.2) := by
    filter_upwards [hPD, hL.atom] with z h1 h3 hz
    filter_upwards [h1, ae_lift_lab_eq I.G lab h3] with q a1 a2
    refine ⟨fun j => ?_, ?_, ?_⟩
    · rw [a2]; exact a1.1.1 _
    · rw [a2]; exact a1.1.2.2.2.1
    · rw [a2]; exact a1.1.2.2.2.2
  have hset' := ae_lifts_of_ae_lift I7 ν hνM hgood hL hSm (measurableSet_frSet (Pc := Pc)
    hL.meas ((I.measurable_WnegF FI Fl hFl.1.1 _ _).comp measurable_snd)
      ((I.measurable_WnegF FI Fl hFl.1.1 _ _).comp measurable_snd)) hset
  filter_upwards [hgood, hset'] with ω a2 a4 hω hfull
  have hpr : I.G.pr (I.G.sec ω) = ω := I.G.pr_sec ω a2.2
  obtain ⟨b1, b2, b3⟩ := a4 hω _ hpr
  rw [hpr] at b1 b2 b3
  exact ⟨fun v => mulVec_mem_of_cols b1 v, b2, b3, hfull⟩

end Sat17Com
end RationalBilliards
