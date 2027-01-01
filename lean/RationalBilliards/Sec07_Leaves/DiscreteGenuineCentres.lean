/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec08_Matching.LimitGeometry
import RationalBilliards.Sec07_Leaves.L717_LabelData
import RationalBilliards.Sec07_Leaves.LeafTransport

/-!
# Almost every centre of a stage is genuine

`Sat10Geom.ae_centerOK`: almost every centre of almost every label of a stage is genuine, so that
the compact family of terminal centres can be taken inside a conull set (tex 3359–3364).
-/

open MeasureTheory Set Filter
open scoped ENNReal MatrixGroups

namespace RationalBilliards
namespace Sat10Geom

open Dynamics Moduli StageChartsV2 Meas77 Thm18 Thm18.StratumInputs Thm18.GeomCoords
  Thm18.Stage717 Thm18.CanonData SheetInputs

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {𝔐 : SurfaceModel g κ A} {μ : Measure (unitAreaLocus A)}
  {I : StratumInputs 𝔐 μ} {dw dq : ℕ}

/-- **almost every centre of almost every label of the stage is genuine** -/
theorem ae_centerOK [IsProbabilityMeasure μ] [MeasurableEq (I.G.Cmp × (Fin I.G.V.dV → ℝ))]
    [MeasurableSpace.CountablyGenerated (I.G.Cmp × (Fin I.G.V.dV → ℝ))]
    {Pf : I.G.Mt → Matrix (Fin I.G.V.dV) (Fin I.G.V.dV) ℝ} (hPm : Measurable Pf)
    {Dl : Measure (unitAreaLocus A) → I.CoordData dw dq}
    {lab : unitAreaLocus A → Measure (unitAreaLocus A)} {φ : (Fin (dw + 1) → ℝ) → ℝ≥0∞}
    {ν : Measure (unitAreaLocus A)} (hL : StratumDisc2.LabelData ν lab)
    {S : Set (Measure (unitAreaLocus A))}
    {Wst : Measure (unitAreaLocus A) → I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)}
    (GD : GeomData I) (I7 : Sec7Inputs I.G)
    (in717S3 : ∀ᵐ z ∂ν, lab z ∈ S → Nonempty (Sat6L717.In717StageIn3 Pf Dl lab (lab z) φ))
    (C : F77.Coord77 I ν lab S Wst (qcP Pf) φ (PsiCL Dl lab))
    (hfinS : ∀ᵐ z ∂ν, lab z ∈ S → IsFiniteMeasure (lab z))
    (hsec : ∀ᵐ z ∂ν, lab z ∈ S → I.SecAt (Wst (lab z)) (lab z))
    (hc : ∀ᵐ z ∂ν, lab z ∈ S → ∀ᵐ q ∂(I.G.lift (lab z)), I.G.comp q ∈ I.G.completeC) :
    ∀ᵐ z ∂ν, lab z ∈ S → ∀ᵐ q ∂(I.G.lift (lab z)),
      CenterOK Pf Dl lab φ (lcJ I I7 (measurable_qcP hPm)) q := by
  filter_upwards [in717S3, C.h77S I7 (measurable_qcP hPm) hfinS hsec hc, hfinS, hL.atom]
    with z h1 h3 h4 h5 hz
  obtain ⟨H⟩ := h1 hz
  have := h4 hz
  have h6 := MixedLeaf.ae_h77_lcJ I7 (measurable_qcP hPm) (lab z) φ
    (Ψ := PsiCL Dl lab) (fun q => Top37.measurable_PsiCL GD Dl lab q) (h3 hz)
  filter_upwards [H.hG, h6, StratumCharts.ae_lift_lab_eq I.G lab h5] with q a1 a3 a4
  exact ⟨by rw [a4]; exact a1, by rw [a4]; exact a3⟩

end Sat10Geom
end RationalBilliards
