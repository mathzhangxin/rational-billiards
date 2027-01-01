/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec07_Leaves.MixedLineCoordinates

/-!
# Frame compatibility for the mixed line

The enlarged free directions `W̃ = W ⊕ ℝ(e + ι_Q lq)` of the earlier end go into those of the
terminal end, because the mixed line of the larger coset is transported with the leaf measure (tex
2594–2596, 2609–2610, 2621–2622). `exists_frameCompat_stage`: hence the frames are compatible with
a deck element.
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
  {dw dq dq' : ℕ}

/-! ## 1. Frames are read on components -/

/-- **the points at which the frames are read can be moved inside their components** (the frame
`(y, A, e)` of a `CoordData` is constant on components: `const_e`, `Mw_eq_of_comp`) -/
def FrameCompat.congrComp {De DY : I.CoordData dw dq}
    {ργ : (Fin I.G.V.dV → ℝ) →ₗ[ℝ] (Fin I.G.V.dV → ℝ)} {re rY re' rY' : I.G.Mt}
    (F : FrameCompat De DY ργ re rY) (he : I.G.comp re = I.G.comp re')
    (hY : I.G.comp rY = I.G.comp rY') : FrameCompat De DY ργ re' rY' where
  hQ := F.hQ
  a := F.a
  ue := F.ue
  he := by
    rw [← De.const_e re re' he, ← DY.const_e rY rY' hY, ← Mw_eq_of_comp DY hY]
    exact F.he
  N := F.N
  hW u := by
    rw [← Mw_eq_of_comp De he, ← Mw_eq_of_comp DY hY]
    exact F.hW u

@[simp] lemma FrameCompat.congrComp_a {De DY : I.CoordData dw dq}
    {ργ : (Fin I.G.V.dV → ℝ) →ₗ[ℝ] (Fin I.G.V.dV → ℝ)} {re rY re' rY' : I.G.Mt}
    (F : FrameCompat De DY ργ re rY) (he : I.G.comp re = I.G.comp re')
    (hY : I.G.comp rY = I.G.comp rY') : (F.congrComp he hY).a = F.a := rfl

/-- **`FrameCompat` of one datum with itself under a deck element**, from the pointwise statements
`hQK`, `hW`, `he` (D/G: "the spaces `W`, `W⁺` and the splitting of `W⁺/W` are common to the regular
centers", tex 2675–2678; the deck matrices fix the kernel, `ρ_K`). The factor of the scalar
direction is the `a` of `he`. -/
theorem exists_frameCompat_stage (D : I.CoordData dw dq) (γ : I.G.Γ) {re rY : I.G.Mt}
    (hQK : ∀ v, D.ιQ *ᵥ v ∈ I.G.V.K)
    (hW : ∀ u, ∃ u', I.G.ρ γ (Mw D re *ᵥ u) = Mw D rY *ᵥ u')
    (a : ℝ) (ue : Fin (dw + 1) → ℝ)
    (he : I.G.ρ γ (D.e re) = a • D.e rY + Mw D rY *ᵥ ue) :
    ∃ F : FrameCompat D D (I.G.ρ γ).toLinearMap re rY, F.a = a := by
  obtain ⟨Tw, hTw⟩ := exists_mat_of_forall
    ((I.G.ρ γ).toLinearMap ∘ₗ (Mw D re).mulVecLin) (Mw D rY).mulVecLin hW
  exact ⟨{ hQ := fun z => I.G.ρ_K γ _ (hQK z)
           a := a
           ue := ue
           he := he
           N := Tw.mulVecLin
           hW := fun u => by
             simpa only [LinearMap.comp_apply, Matrix.mulVecLin_apply,
               LinearEquiv.coe_toLinearMap] using hTw u }, rfl⟩

variable {DL : Measure (unitAreaLocus A) → I.CoordData dw dq}
  {Dq : ∀ η, CDQ.CoordDataQ (DL η) dq'} {lab : unitAreaLocus A → Measure (unitAreaLocus A)}
  {η : Measure (unitAreaLocus A)}

end MixedLine
end Thm18
end RationalBilliards
