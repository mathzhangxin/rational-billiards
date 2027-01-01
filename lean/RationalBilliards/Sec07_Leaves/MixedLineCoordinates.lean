/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec07_Leaves.RecenteringOfStage

/-!
# Coordinates (7.7)–(7.8) for coordinate data that depend on the centre (mixed line)

The mixed line of Lemma 7.14 "depends only on `b` … The line can vary with `b`" (tex 2595–2596,
2610), where `b` contains the larger coset. This file gives the coordinates (7.7), (7.8)
(`MixedLine.PsiNp`) for frames that depend on the centre, with the flow part of Lemma 7.9 and the
compatibility of the frames with the deck group.
-/

open MeasureTheory Set Filter Matrix
open scoped ENNReal NNReal MatrixGroups

namespace RationalBilliards
namespace Thm18
namespace MixedLine

open Dynamics Moduli StratumInputs GeomCoords Stage717 SheetInputs Meas77 Top38 StageChartsV2

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ} [hS : IsAbelianStratum g κ A]
  {𝔐 : SurfaceModel g κ A} {μ : Measure (unitAreaLocus A)} {I : StratumInputs 𝔐 μ}
  {dw dq : ℕ}

/-! ## 1. Coordinates of centre-dependent data -/

/-- **the coordinates (7.7) of centre-dependent coordinate data**: at the centre `q`, the
coordinates `a_h H_{tv+z+Mu} Z_0` (tex 2680–2683) of the datum `Dp q`. -/
noncomputable def PsiNp (Dp : I.G.Mt → I.CoordData dw dq) (q : I.G.Mt) :
    (ℝ × ℝ × (Fin dq → ℝ)) × (Fin (dw + 1) → ℝ) → I.G.Mt :=
  PsiN (Dp q) q

/-- **the centred coordinates (7.8) of centre-dependent coordinate data** ("For almost every
center, use its centered ray", tex 2711). -/
noncomputable def PsiCp (Dp : I.G.Mt → I.CoordData dw dq) (q : I.G.Mt) :
    (ℝ × ℝ × (Fin dq → ℝ)) × (Fin (dw + 1) → ℝ) → I.G.Mt :=
  PsiC (Dp q) q

/-- the centred coordinates are the uncentred ones after the recentering (7.8) at the
coordinates of the centre -/
lemma PsiCp_eq_PsiNp_recH (Dp : I.G.Mt → I.CoordData dw dq) (q : I.G.Mt)
    (x : (ℝ × ℝ × (Fin dq → ℝ)) × (Fin (dw + 1) → ℝ)) :
    PsiCp Dp q x = PsiNp Dp q (recH (coordsN (Dp q) q) x) := rfl

variable {Dp : I.G.Mt → I.CoordData dw dq}

/-- the centred coordinates of a centre are a measurable embedding if the uncentred ones are -/
lemma measurableEmbedding_PsiCp {q : I.G.Mt} (h : MeasurableEmbedding (PsiNp Dp q)) :
    MeasurableEmbedding (PsiCp Dp q) :=
  measurableEmbedding_recenter (c := fun q => coordsN (Dp q) q) (PsiCp_eq_PsiNp_recH Dp) h

/-! ## 3. The requirement on the data at the two ends of a transport (finding 2) -/

/-- **Compatibility of the coordinate data at the two ends of a transport** (class C/D: a
requirement on the *choice* of the frames). `De` are the data used at the earlier point, `DY` the
data used at the terminal point `q_Y = γ a_j q_e`, `re`, `rY` the points at which the frames are
read (`Zs De q_e`, `Zs DY q_Y`), and `ρ γ` the action of the deck element on the developed rows.
The transport of Lemma 7.9 is `(t, z) ↦ (± e^j b_j⁻¹ t, e^j z)` (tex 2546–2549) **only if**
* `hQ`: the kernel frames at the two ends are equal ("Coordinate choices in the kernel are allowed
  to depend on `η`, in orthonormal frames", tex 4169–4170; "In comparisons on a common larger coset
  we always use the terminal convention", tex 2560–2561; the deck matrices fix the kernel) —
  otherwise `z ↦ e^j R z` with `R ≠ 1`;
* `he`: the scalar direction of the earlier data goes to a nonzero multiple of the terminal one
  modulo the free directions, with no kernel component ("the lifted splitting in (7.3) is
  transported without a shear", tex 2555–2556: the scalar direction must be chosen in the lifted
  plane `Ê_{ℓ+1}`);
* `hW`: the free directions go to the free directions (for the mixed stage: the mixed line of the
  larger coset is equivariant, tex 2609–2610, 2621–2622). It can be met by choosing the frames as
  functions of the equivariant subspaces. With the frame conditions at the two ends it gives the
  deck half of the transport rule (`MixedLine.deck_PsiC2` in `Sec07_Leaves/TransportRuleDeck.lean`);
  for the enlarged
  data of the mixed line it follows from the compatibility of the stage data, equal frames of `Q'`
  and the equivariance of the line. -/
structure FrameCompat (De DY : I.CoordData dw dq) (ργ : (Fin I.G.V.dV → ℝ) →ₗ[ℝ]
    (Fin I.G.V.dV → ℝ)) (re rY : I.G.Mt) where
  /-- (C/D) the kernel frames agree and the deck element fixes them -/
  hQ : ∀ z, ργ (De.ιQ *ᵥ z) = DY.ιQ *ᵥ z
  /-- the factor of the scalar direction (`± b_j⁻¹` up to the units of the two ends) -/
  a : ℝ
  /-- the free component of the image of the scalar direction -/
  ue : Fin (dw + 1) → ℝ
  /-- (C/D) no kernel component in the image of the scalar direction -/
  he : ργ (De.e re) = a • DY.e rY + Mw DY rY *ᵥ ue
  /-- the change of the free coordinate -/
  N : (Fin (dw + 1) → ℝ) →ₗ[ℝ] (Fin (dw + 1) → ℝ)
  /-- (D) the free directions go to the free directions -/
  hW : ∀ u, ργ (Mw De re *ᵥ u) = Mw DY rY *ᵥ N u

end MixedLine
end Thm18
end RationalBilliards
