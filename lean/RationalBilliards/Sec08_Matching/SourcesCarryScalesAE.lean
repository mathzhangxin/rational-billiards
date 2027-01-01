/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec07_Leaves.DiscreteGenuineCentres
import RationalBilliards.Sec08_Matching.FlagPlanesFromLabels
import RationalBilliards.Sec07_Leaves.DeckTransportAE

/-!
# Almost every source of a discrete stage carries the scales

`ae_deckAt`: the deck group transports the coordinates (7.7) at the marked lift of almost every
source of a stage; the scales of tex 3368–3396 hold there.
-/

open MeasureTheory Set Filter Matrix ProbabilityTheory
open scoped ENNReal NNReal MatrixGroups Topology

namespace RationalBilliards
namespace Sat17Disc

open Dynamics Moduli Thm18 Thm18.StratumInputs Meas77 StageForecastV3 StageChartsV2 WitnessLimits
open Thm18.CanonData Thm18.GeomCoords Thm18.Stage717 Thm18.MixedLine SheetInputs Sat10Geom
  Sat8Limit StratumCharts StageTestsV4 StageCodingV3 Sat8Depth Sat13Disc Sat16Disc StratumDisc2
open Thm18.CanonPlanes Thm18.Sat6L717 GeomAtlas Sat10Inc Cover Cover.FlatBundle

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {𝔐 : SurfaceModel g κ A} {μ : Measure (unitAreaLocus A)}
  {I : StratumInputs 𝔐 μ}

section Deck

variable {dw dq : ℕ} {Pf : I.G.Mt → Matrix (Fin I.G.V.dV) (Fin I.G.V.dV) ℝ}
  {lab : unitAreaLocus A → Measure (unitAreaLocus A)}

/-- **the transport by the deck group at the marked lift of almost every source** -/
theorem ae_deckAt [IsProbabilityMeasure μ] (I7 : Sec7Inputs I.G) (GD : GeomData I)
    (hdeck : I.G.DeckPermutesComponents) {ν : Measure (unitAreaLocus A)}
    (hνM : ν (μ.support)ᶜ = 0) (hg : ∀ᵐ x ∂ν, x ∈ I.G.good) (hL : LabelData ν lab)
    (hP : ∀ᵐ x ∂ν, IsProbabilityMeasure (lab x))
    (hνC : ∀ᵐ x ∂ν, ∀ q : I.G.Mt, I.G.pr q = x → I.G.comp q ∈ I.G.completeC)
    {S : Set (Measure (unitAreaLocus A))} (hSm : MeasurableSet S)
    (P : CaseParam.PCoord I (Measure (unitAreaLocus A)) dw dq) (hPm : Measurable Pf)
    (RF : RayFacts I7 GD ν lab S P.D Pf hPm) :
    haveI := countablyGenerated_idx GD; haveI := measurableEq_idx GD
    ∀ᵐ x ∂ν, lab x ∈ S →
      DeckAt Pf P.D lab (bump (dw + 1)) (lcJ I I7 (measurable_qcP hPm)) (I.G.sec x) := by
  have := countablyGenerated_idx GD
  have := measurableEq_idx GD
  have hc : ∀ᵐ z ∂ν, lab z ∈ S → ∀ᵐ q ∂(I.G.lift (lab z)), I.G.comp q ∈ I.G.completeC := by
    filter_upwards [ae_ae_of_bind ν lab hL.meas hL.bind hνC] with z h _
    exact I.ae_lift_of_ae (lab z) (h.mono fun x hx p hp => hx p hp)
  have hfinS : ∀ᵐ z ∂ν, lab z ∈ S → IsFiniteMeasure (lab z) := hP.mono fun _ _ _ => inferInstance
  have h1 := ae_centerOK hPm hL GD I7 RF.in717S3 (Top38.coord77_toPsiCL RF.C77L) hfinS RF.hWc hc
  have h2 := ae_deckSet P I7 GD hdeck hPm RF.hPc hL (S := S) hP hc RF.in717S3
    (ae_cenSet P I7 GD hPm hL hP h1)
  have h3 := ae_lifts_of_ae_lift I7 ν hνM hg hL hSm
    (measurableSet_deckSet P I7 GD hL.meas hPm (measurable_bump _)) h2
  filter_upwards [h3, RF.in717S3, ae_iff.2 hνM] with x a1 a2 a3 hx
  have hpr : I.G.pr (I.G.sec x) = x := I.G.pr_sec x a3
  obtain ⟨H⟩ := a2 hx
  exact deckAt_of_mem (a1 hx _ hpr) (by rw [hpr]; exact H.hQK)

end Deck

section Planes

variable {FI : FlatInputs I.G} {Fl : ∀ k, k ≤ I.G.V.N - 2 → FlatBundle FI 0 → bSub FI k}

/-- the plane `G_Y` of a source in the flat coordinates of the marked lift is the plane of the
canonical flag -/
lemma Gp_eq_UB {r : ℕ} {hr : r + 1 ≤ I.G.V.N - 2}
    {Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)} {p : ℕ}
    {P : PlaqueAtlas I.G Wf p} {Kr : Set ((ℕ × P.𝒜) × (Fin p → ℝ))}
    (DL : FlagLabelIn I FI (Fl r (Nat.le_of_succ_le hr)) (Fl (r + 1) hr) P Kr)
    (hπ : ∀ k hk ω, piB FI k (Fl k hk ω).1 = ω) {ω : unitAreaLocus A} (h : ω ∈ DL.H 0) :
    DL.Gp (PlaqueAtlasT.earlyPt P 0 ω).1 = UB I FI Fl r ω := by
  have h1 := DL.hGp 0 ω h
  have e : SL2.aSL (-((0 : ℕ) : ℝ)) • ω = ω := by simp [SL2.aSL_zero]
  rw [e] at h1
  exact h1.unique (flatPlaneAt_UB I FI Fl hπ (Nat.le_of_succ_le hr) ω)

lemma secAtJ_zero (ω : unitAreaLocus A) : secAtJ I.G 0 ω = I.G.sec ω := by
  have e : SL2.aSL (-((0 : ℕ) : ℝ)) • ω = ω := by simp [SL2.aSL_zero]
  show I.G.sec (SL2.aSL (-((0 : ℕ) : ℝ)) • ω) = _
  rw [e]

/-- a frame `(y, A)` whose columns lie in `R` spans a part of `R` -/
lemma range_Mw_le {dw dq : ℕ} {D : I.CoordData dw dq} {q : I.G.Mt}
    {R : Submodule ℝ (Fin I.G.V.dV → ℝ)} (h : ∀ k : Fin (dw + 1), Mw D q *ᵥ Pi.single k 1 ∈ R) :
    LinearMap.range (Mw D q).mulVecLin ≤ R := by
  rintro _ ⟨u, rfl⟩
  have e : (Mw D q).mulVecLin u = ∑ k, u k • (Mw D q *ᵥ Pi.single k 1) := by
    conv_lhs => rw [pi_eq_sum_univ' u]
    rw [map_sum]
    exact Finset.sum_congr rfl fun k _ => by rw [map_smul, mulVecLin_apply]
  rw [e]
  exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (h k)

lemma Mw_mem {dw dq : ℕ} {D : I.CoordData dw dq} {q : I.G.Mt}
    {R : Submodule ℝ (Fin I.G.V.dV → ℝ)} (hy : (I.G.dev q).2 ∈ R) (hA : ∀ v, D.A (Z0 I q) *ᵥ v ∈ R)
    (u : Fin (dw + 1) → ℝ) : Mw D (Z0 I q) *ᵥ u ∈ R := by
  rw [Mw_mulVec, dev_Z0]
  exact add_mem (R.smul_mem _ (R.smul_mem _ hy)) (hA _)

end Planes

end Sat17Disc
end RationalBilliards
