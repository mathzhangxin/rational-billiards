/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec05_Flags.PrefixRelativeRow
import RationalBilliards.Sec07_Leaves.L717_CentredCoordinates

/-!
# The facts of a label used by Lemma 7.17

`Top37.ae_label_facts717`: at almost every label the facts that the proof of Lemma 7.17 uses hold
together: Lemma 7.3, Corollary 4.5, the ergodicity of the label and the bounds of the lift (tex
2709–2830).
-/

open MeasureTheory Set Filter Matrix ProbabilityTheory
open scoped ENNReal NNReal MatrixGroups CompactlySupported Topology BoundedContinuousFunction

namespace RationalBilliards
namespace Thm18
namespace Top37

open Dynamics Moduli StratumInputs GeomCoords Stage717 SheetInputs

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ} [hS : IsAbelianStratum g κ A]
  {𝔐 : SurfaceModel g κ A} {μ : Measure (unitAreaLocus A)} {I : StratumInputs 𝔐 μ}

/-- the centred stage coordinates are measurable (`measurable_PsiN` composed with the affine
recentering (7.8), `cenG_smul`) -/
theorem measurable_PsiCL (GD : GeomData I) {dw dq : ℕ}
    (D : Measure (unitAreaLocus A) → I.CoordData dw dq)
    (lab : unitAreaLocus A → Measure (unitAreaLocus A)) (q : I.G.Mt) :
    Measurable (PsiCL D lab q) := by
  have h := measurable_PsiN GD (D (lab (I.G.pr q))) q
  have hc : Continuous fun x : (ℝ × ℝ × (Fin dq → ℝ)) × (Fin (dw + 1) → ℝ) =>
      (cenG (coordsN (D (lab (I.G.pr q))) q).1 • x.1,
        Real.exp (-(coordsN (D (lab (I.G.pr q))) q).1.1) • x.2 +
          (coordsN (D (lab (I.G.pr q))) q).2) := by
    simp only [cenG_smul]
    fun_prop
  exact h.comp hc.measurable

/-- **The label facts used to rebuild `In717F` at almost every label of a stage**, from the
stage data: `hlab` (Definition 2.4: labels are concentrated on their atoms, `LabelData.atom`),
`hcompl` (Lemma 7.2 a.s., from `hνC` and `ν = ν.bind lab`), `hsupp` (labels live on the support,
from `ν (supp μ)ᶜ = 0` and `ν = ν.bind lab`). -/
theorem ae_label_facts717 {ν : Measure (unitAreaLocus A)}
    {lab : unitAreaLocus A → Measure (unitAreaLocus A)} (hL : StratumDisc2.LabelData ν lab)
    (hνM : ν (μ.support)ᶜ = 0)
    (hνC : ∀ᵐ x ∂ν, ∀ q : I.G.Mt, I.G.pr q = x → I.G.comp q ∈ I.G.completeC) :
    ∀ᵐ z ∂ν, (∀ᵐ p ∂(I.G.lift (lab z)), lab (I.G.pr p) = lab z) ∧
      (∀ᵐ p ∂(I.G.lift (lab z)), I.G.comp p ∈ I.G.completeC) ∧ (lab z) (μ.support)ᶜ = 0 := by
  have hsν : ∀ᵐ x ∂ν, x ∈ μ.support := by
    rw [ae_iff]
    exact hνM
  filter_upwards [hL.atom, ae_ae_of_bind ν lab hL.meas hL.bind hνC,
    ae_ae_of_bind ν lab hL.meas hL.bind hsν] with z hat hc hs
  refine ⟨StratumCharts.ae_lift_lab_eq I.G lab hat, ?_, ae_iff.1 hs⟩
  exact (StratumCharts.ae_lift_of_ae I.G (lab z) hc).mono fun q hq => hq q rfl

end Top37
end Thm18
end RationalBilliards

open MeasureTheory Filter Topology Set Matrix
open scoped ENNReal NNReal MatrixGroups BoundedContinuousFunction
