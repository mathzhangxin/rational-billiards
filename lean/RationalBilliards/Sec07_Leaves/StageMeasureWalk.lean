/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec05_Flags.RateSetting

/-!
# Lemma 4.2 on the stage measures

`liftHeights_of_base`: the height bounds (4.4) of a lift follow from "the lift projects to
`(a_{-j})_* ν`" and the moment hypothesis of Theorem 1.10 (tex 1308–1313, 1385–1397, 3638–3642,
3793–3794).
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal MatrixGroups BoundedContinuousFunction

namespace RationalBilliards
namespace BridgeData717

section PartA

open Dynamics Moduli Thm18 Thm18.Cover Thm18.Cover.FlatBundle StratumCharts StageChartsV2
  StageCodingV3 StageGoodBlocks StratumDisc2

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)} {𝔐 : SurfaceModel g κ A}

section Base

variable (hg : 2 ≤ g) (hκ : ∀ i, 1 ≤ κ i) (𝔐 : SurfaceModel g κ A) [𝔐.CoverFacts]
  (x₀ : unitAreaLocus A) (μ : Measure (unitAreaLocus A))
  (hμ : IsAffineInvariantMeasure (abelianPeriodDim g m) A μ)
  (herg : ErgodicSMul SL(2, ℝ) (unitAreaLocus A) μ)
  (hsupp : μ.support = closure (MulAction.orbit SL(2, ℝ) x₀))
  (ν : Measure (unitAreaLocus A))
  (hheight : ∀ N ∈ 𝔐.excludedLoci x₀, ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ j : ℕ,
    ∫⁻ y, 𝔐.height hg hκ N y ∂(ν.map fun y => SL2.aSL (-(j : ℝ)) • y) ≤ C)
  (hdich : BackwardMoments.SupportDichotomy g κ A 𝔐 x₀)
  (huniq : BackwardMoments.AffineUnique g κ A x₀ μ)
  (I : StratumInputs 𝔐 μ) (FI : FlatInputs I.G)
  (O : ∀ b, 2 * b ≤ I.G.V.N - 2 → OseledetsInput I b)

/-- **The height bounds (4.4) of a lift, from its base** (Lemma 4.2: "For any `U`-invariant lift of
`ρ_i` to `l`-planes", tex 1391; "Set `ρ_i = (a_{-i})_*ρ` … We require `sup_i ∫ f_𝒩 dρ_i < ∞`", tex
1308–1311): a measure on the `k`-planes of `B` whose projection to `M` is `ρ_j = (a_{-j})_* ν` has
the height bounds `LiftHeights` of the setting of Lemma 4.2 built from the data of Theorem 1.10,
since `(a_{-s})_* ρ_j = ρ_{s+j}`. -/
theorem liftHeights_of_base {k : ℕ} (νk : Measure (bSub FI k)) (j : ℕ)
    (hbase : νk.map (fun z => proj FI k z.1) = ν.map fun y => SL2.aSL (-(j : ℝ)) • y) :
    (Top10.rateSetting hg hκ 𝔐 x₀ μ hμ herg hsupp ν hheight hdich huniq I FI O).LiftHeights
      νk := by
  intro s a
  have hF : Measurable (𝔐.height hg hκ a.1) :=
    (𝔐.isRegularHeight_height hg hκ (a.2.imp id And.left)).lsc.measurable
  have hsm : ∀ t : ℝ, Measurable fun y : unitAreaLocus A => SL2.aSL t • y := fun t =>
    (continuous_const_smul _).measurable
  have hsmB : ∀ t : ℝ, Measurable fun x : FlatBundle FI 0 => SL2.aSL t • x := fun t =>
    (continuous_const_smul _).measurable
  have hpB : Measurable fun z : bSub FI k => piB FI k z.1 :=
    (continuous_piB FI k).measurable.comp measurable_subtypeVal
  have hpr : Measurable fun z : bSub FI k => proj FI k z.1 :=
    (continuous_proj FI k).measurable.comp measurable_subtypeVal
  have hp0 : Measurable (proj FI 0) := (continuous_proj FI 0).measurable
  change ∫⁻ x, 𝔐.height hg hκ a.1 (proj FI 0 x)
    ∂((νk.map fun z => piB FI k z.1).map fun x => SL2.aSL (-(s : ℝ)) • x) ≤
      (hheight a.1 a.2).choose
  have h1 : Measurable fun x => 𝔐.height hg hκ a.1 (proj FI 0 x) := hF.comp hp0
  have h2 : Measurable fun x => 𝔐.height hg hκ a.1 (proj FI 0 (SL2.aSL (-(s : ℝ)) • x)) :=
    h1.comp (hsmB _)
  have h3 : Measurable fun y => 𝔐.height hg hκ a.1 (SL2.aSL (-(s : ℝ)) • y) := hF.comp (hsm _)
  rw [lintegral_map h1 (hsmB _), lintegral_map h2 hpB]
  have e1 : ∀ z : bSub FI k, 𝔐.height hg hκ a.1 (proj FI 0 (SL2.aSL (-(s : ℝ)) • piB FI k z.1)) =
      (fun y => 𝔐.height hg hκ a.1 (SL2.aSL (-(s : ℝ)) • y)) (proj FI k z.1) := by
    intro z
    simp only [proj_smul, proj_piB]
  simp only [e1]
  rw [← lintegral_map h3 hpr, hbase, lintegral_map h3 (hsm _)]
  have e2 : ∀ y : unitAreaLocus A, SL2.aSL (-(s : ℝ)) • SL2.aSL (-(j : ℝ)) • y =
      SL2.aSL (-((s + j : ℕ) : ℝ)) • y := by
    intro y
    rw [← mul_smul, SL2.aSL_mul]
    congr 2
    push_cast; ring
  simp only [e2]
  rw [← lintegral_map hF (hsm _)]
  exact (hheight a.1 a.2).choose_spec.2 (s + j)

variable {Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)} {p : ℕ}
  {K : DiscreteAssembly.DiscreteConstants}

variable {hg hκ 𝔐 x₀ μ hμ herg hsupp ν hheight hdich huniq I FI O}

end Base

end PartA

end BridgeData717
end RationalBilliards
