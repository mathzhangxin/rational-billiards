/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec07_Leaves.MixedLineCoordinates

/-!
# The coordinates (7.7) at a genuine centre embed

`emb_of_goodF`: the centred coordinates (7.7) at a centre are a measurable embedding **because**
the frame conditions (7.3) hold there (tex 2676–2690: `Ψ_p` is the chart of the complete leaf read
in a direct frame, an injective continuous map; Lusin–Souslin).
-/

open MeasureTheory Set
open scoped MatrixGroups

namespace RationalBilliards
namespace Sat14Com

open Dynamics Moduli Thm18 Thm18.StratumInputs Thm18.GeomCoords Thm18.Stage717

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)} {𝔐 : SurfaceModel g κ A}

variable {I : StratumInputs 𝔐 μ} {dw dq : ℕ}

/-- **the coordinates (7.7) at a centre are a measurable embedding** (tex 2676–2690), because the
frame conditions (7.3) hold there -/
theorem emb_of_goodF (I7 : Sec7Inputs I.G) {Pf : I.G.Mt → Matrix (Fin I.G.V.dV) (Fin I.G.V.dV) ℝ}
    {Dl : Measure (unitAreaLocus A) → I.CoordData dw dq}
    {lab : unitAreaLocus A → Measure (unitAreaLocus A)} {q : I.G.Mt}
    (h : SlicePL.GoodF (Dl (lab (I.G.pr q))) Pf q) : MeasurableEmbedding (PsiCL Dl lab q) :=
  MixedLine.measurableEmbedding_PsiCp (Dp := fun _ => Dl (lab (I.G.pr q)))
    (h.1.measurableEmbedding_PsiN I7)

end Sat14Com
end RationalBilliards
