/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec12_Closing.Equicontinuity
import RationalBilliards.Sec12_Closing.LiftedBox

/-!
# The product box of Section 12 exists

`exists_box`: on a marked cover that is proper modulo its deck group and satisfies the shear bound
(5.2), there is a product box with all properties `ProductBox.IsRegular`, the equicontinuity step
of Lemma 12.1 (`terminal`) included, and a lift of it with all properties `IsBoxLift`.
-/

open MeasureTheory Set Filter Topology Matrix
open scoped ENNReal NNReal MatrixGroups

namespace RationalBilliards
namespace Sat9Box

open Dynamics Moduli Thm18 SectionToBox

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)} {𝔐 : SurfaceModel g κ A}

/-- **The product box and its lift** (tex 4997–5036). -/
theorem exists_box (hlb : SysLB 𝔐 μ) (G : Cover (g := g) (κ := κ) μ)
    (hG : Sat7.ProperMod G) (hsh : ShearBound 𝔐 G)
    (hμ : IsAffineInvariantMeasure (abelianPeriodDim g m) A μ) :
    ∃ (B : Theorem18Top.ProductBox (unitAreaLocus A)) (Wt : Set G.Mt),
      B.IsRegular μ ∧ IsBoxLift G.toSectionData B Wt := by
  obtain ⟨b⟩ := exists_boxChart G hG hμ
  exact ⟨b.box, b.Wt, b.isRegular hG (b.terminal hlb hG hsh), b.isBoxLift hG⟩

end Sat9Box
end RationalBilliards
