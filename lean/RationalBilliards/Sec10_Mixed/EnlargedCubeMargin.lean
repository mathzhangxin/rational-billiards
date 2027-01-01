/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec10_Mixed.PatchesFromEnlargedPlaques

/-!
# The margin of the enlarged cubes

`margin_loss_E`: the sources whose enlarged cube coordinate is close to the boundary of the cube
have small mass at every visit (tex 2937–2955, 4279).
-/

open MeasureTheory Set Filter Matrix ProbabilityTheory
open scoped ENNReal NNReal MatrixGroups Topology

namespace RationalBilliards
namespace Sat16Com

open StageChartsV2 LabelMeas MixedCase Dynamics Moduli StratumCharts StageCodingV3 StratumDisc
  StratumDisc2 Thm18 Thm18.StratumInputs PatchCharts Sat9Mix Sat10Mix Sat11Mix Sat14Mix
  Sat10Inc GeomAtlas GeomCoords CoordData GeomCharts Sat10Inc.EnlIn Sat15Com Sat15Mix
  StageIncV3 DiscreteAssembly MixedAssembly Sat11Com Sat10Len CaseQFree Sat12Rel StageTestsV4
  Sat13Disc Sat14Com Sat9Box ChartRestStage
open Thm18.Cover Thm18.Cover.FlatBundle

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ} [hS : IsAbelianStratum g κ A]
  {𝔐 : SurfaceModel g κ A} {μ : Measure (unitAreaLocus A)} {dw dq : ℕ}
  {lab : unitAreaLocus A → Measure (unitAreaLocus A)} {p : ℕ}

variable {I : StratumInputs 𝔐 μ}
  {Wst : Measure (unitAreaLocus A) → I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)}

section Mar

variable {D : AtlasData I.G lab Wst p}
  {GD : GeomData I} {Pc : CaseParam.PCoord I (Lbl I) dw dq}
  {lq : Lbl I → I.G.Cmp × (Fin I.G.V.dV → ℝ) → Fin dq → ℝ}
  {hlq : Measurable fun x : Lbl I × (I.G.Cmp × (Fin I.G.V.dV → ℝ)) => lq x.1 x.2}
  {Bq : Lbl I → Matrix (Fin dq) (Fin (dq - 1)) ℝ}
  {ν : Measure (unitAreaLocus A)} [IsFiniteMeasure ν]
  {S : Set (Measure (unitAreaLocus A))} [Fact (ν (lab ⁻¹' S) ≠ 0)]

/-- **the loss of the margin of the enlarged cubes at one visit** (tex 2945, 4279) -/
theorem margin_loss_E {top : Prop} {Gd : Set (unitAreaLocus A)} (I7 : Sec7Inputs I.G)
    (H : StageSrc D GD D.hlab Pc lq hlq Bq top ν S Gd) (hL : LabelData ν lab)
    (hSm : MeasurableSet S) {Lq : ℝ} (hLq : 0 < Lq) (η : ℝ) (j : ℕ) :
    stageMeas ν lab S {ω | SL2.aSL (-(j : ℝ)) • ω ∈ (RdE D GD D.hlab Pc hlq Bq hLq).hitS
        (RdE D GD D.hlab Pc hlq Bq hLq).full ∧
      ¬ ∀ k, η ≤ ((RdE D GD D.hlab Pc hlq Bq hLq).r (secAtJ I.G j ω)).2 k ∧
        ((RdE D GD D.hlab Pc hlq Bq hLq).r (secAtJ I.G j ω)).2 k ≤ 1 - η} ≤
      ENNReal.ofReal (2 * (p + 1 : ℕ) * η) := by
  set R := RdE D GD D.hlab Pc hlq Bq hLq with hR
  have hrect : ∀ᵐ ζ ∂ν, lab ζ ∈ S → ∀ j : ℕ, RectS (liftC I.G (bwd j (lab ζ))) R.r := by
    filter_upwards [H.hEF Lq hLq] with ζ h hζ j
    exact (h hζ j).rectS I7
  have hAm := R.measurableSet_full
  have hfl := R.flat_sec hAm subset_rfl hL hSm hrect j
  have hr := R.measurable_rdS hAm j
  have hst := (Sat15Rel.measurableSet_marSet (p + 1) η).compl
  have h1 := congrArg (fun M => M (univ ×ˢ (Sat15Rel.marSet (p + 1) η)ᶜ)) hfl
  simp only at h1
  have hm2 : Measurable fun ω => ((R.rdS R.full j ω).1, (R.rdS R.full j ω).2) := hr
  rw [Measure.map_apply hm2 (MeasurableSet.univ.prod hst), Measure.prod_prod,
    Measure.map_apply hr.fst MeasurableSet.univ, Measure.restrict_apply hst, preimage_univ,
    Measure.restrict_apply_univ, Measure.restrict_apply (hm2 (MeasurableSet.univ.prod hst))] at h1
  calc _ ≤ stageMeas ν lab S ((fun ω => ((R.rdS R.full j ω).1, (R.rdS R.full j ω).2)) ⁻¹'
        (univ ×ˢ (Sat15Rel.marSet (p + 1) η)ᶜ) ∩ patchHs (R.rdS R.full) (R.hcS R.full) j) := by
        refine measure_mono ?_
        rintro ω ⟨h2, h3⟩
        refine ⟨⟨mem_univ _, ?_⟩, by rw [R.patchHs_rdS subset_rfl]; exact h2⟩
        show (R.rdS R.full j ω).2 ∉ _
        rw [R.rdS_of_hit h2]; exact h3
    _ = _ := h1
    _ ≤ 1 * ENNReal.ofReal (2 * (p + 1 : ℕ) * η) :=
        mul_le_mul' prob_le_one (Sat15Rel.vol_marSet η)
    _ = _ := one_mul _

end Mar

end Sat16Com
end RationalBilliards
