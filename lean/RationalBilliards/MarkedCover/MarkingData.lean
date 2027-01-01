/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.MarkedCover.SurfaceMarking
import RationalBilliards.Hodge.CoboundariesRadical

/-!
# The marking data of a stratum

`mkData`: the coordinates of the classes of relative paths in period charts, the coboundary, its
place in the radical of the area form, and the identifications on overlaps and along `SL(2, ℝ)`,
constructed for every stratum (tex 753–782, 985–990, 1645–1650).
-/

open MeasureTheory Set Filter Topology Matrix
open scoped ENNReal NNReal MatrixGroups Manifold

namespace RationalBilliards
namespace Sat19Com

open Dynamics Moduli Thm18 Sat11Top Sec13

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] (𝔐 : SurfaceModel g κ A)

/-- the period chart at a point -/
noncomputable def cht (x : X) : PCh 𝔐 x :=
  (exists_pCh 𝔐 (chart_mem_atlas (PeriodSpace (abelianPeriodDim g m)) x)
    (mem_chart_source (PeriodSpace (abelianPeriodDim g m)) x)).choose

/-- dual forms of the chart -/
noncomputable def tht (x : X) : Fin (abelianPeriodDim g m) → FF 𝔐.S₀ :=
  (exists_dual' (cht 𝔐 x)).choose

lemma tht_spec (x : X) : Dual (cht 𝔐 x) (tht 𝔐 x) := (exists_dual' (cht 𝔐 x)).choose_spec

/-- **the marking data of a stratum** -/
noncomputable def mkData : MkData 𝔐 where
  D := cht 𝔐
  co x := coV (tht 𝔐 x)
  kp x := kpV (cht 𝔐 x)
  per x _ _ _ hδ _ hy := per' (tht_spec 𝔐 x) hδ hy
  bd x _ _ _ hδ f := bd' (tht_spec 𝔐 x) hδ f
  inj x _ h := inj' (tht_spec 𝔐 x) h
  rad x T hA f u := by
    have h1 := rad' (cht 𝔐 x) (Ω := (stdOm (g := g) hS.admissible.2.1).compl₁₂
      (gl _ T).toLinearMap (gl _ T).toLinearMap) hA f
    have h2 := LinearMap.congr_fun h1 ((gl _ T).symm u)
    have h3 : stdOm (g := g) hS.admissible.2.1 (gl _ T (kpV (cht 𝔐 x) f))
      (gl _ T ((gl _ T).symm u)) = 0 := h2
    rwa [LinearEquiv.apply_symm_apply] at h3
  trans _ _ _ hy hy' := exists_trans _ _ hy hy'

end Sat19Com
end RationalBilliards
