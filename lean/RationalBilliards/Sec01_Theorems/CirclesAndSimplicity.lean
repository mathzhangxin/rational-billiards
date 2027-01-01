/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec12_Closing.BackwardCriterionStratum
import RationalBilliards.Sec02_Criterion.DenseOrbit

/-!
# Theorems 1.1 and 1.11 on a stratum

`theorem_1_11_of_class`: Theorem 1.11 (tex 499–505) for every ergodic affine measure of a stratum in
genus at least two. The marked cover, its Hodge data, the multiplicative ergodic theorem and the
Lyapunov spectrum are constructed or proved; the cited axioms are `Fi17.no_zero_exponents` and
`EFW18.hull_balanced`. `theorem_1_1_of_class`: Theorem 1.1 (tex 230–238) at every point, from the
finite normal level cover (`CoverGeom₁`).
-/

open MeasureTheory Filter Topology Set Matrix
open scoped ENNReal NNReal MatrixGroups BoundedContinuousFunction

namespace RationalBilliards
namespace Sat19Com

open Dynamics Moduli Thm18

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ} [hS : IsAbelianStratum g κ A]

/-- **Theorem 1.11** (simplicity of the Kontsevich–Zorich spectrum on the balanced space, `1 > λ₁`)
for every ergodic affine measure of the stratum; `𝔐` is any model of the stratum by surfaces -/
theorem theorem_1_11_of_class (hg : 2 ≤ g) (hκ : ∀ i, 1 ≤ κ i) (𝔐 : SurfaceModel g κ A)
    {μ : Measure (unitAreaLocus A)} (hμ : IsAffineInvariantMeasure (abelianPeriodDim g m) A μ)
    (herg : ErgodicSMul SL(2, ℝ) (unitAreaLocus A) μ) :
    KZ.SimpleSpectrum (g := g) (m := m) (κ := κ) A μ := by
  have hprob := hμ.isProbabilityMeasure
  obtain ⟨x₀, hsupp⟩ := exists_dense_orbit μ
  obtain ⟨C⟩ := exists_covDat (mkData 𝔐) hμ x₀ hsupp
  have hH := (starStatement hg hκ 𝔐 μ hμ herg C).ask
  set C₀ := C.geom hH hμ
  have hprop : Sat7.ProperMod C₀.G.toCover := C.properMod hH hμ
  have hRS : L57R.RowSplit C₀.G.toCover := C₀.per.rowSplit
  have hst : Sat7.StrictHodge C₀.G.toCover := fun p a ha hB _ =>
    (C₀.mc.harm C₀.harm).strict (C₀.mc.hodge_pos C₀.harm) (C₀.mc.dev_area C₀.harm) p a ha hB
  obtain ⟨Sp⟩ := Sat15.nonempty_spectrum Sat19Met.met hμ herg C₀.G.toCover hprop hRS
  exact Sat7.simpleSpectrum_of_cover hg hκ Sat19Met.met hμ herg C₀.G.toCover hprop hRS hst Sp

/-- **Theorem 1.1 (Individual circle limit)** at every point of the stratum, from the finite normal
level cover alone -/
theorem theorem_1_1_of_class (hg : 2 ≤ g) (hκ : ∀ i, 1 ≤ κ i) {𝔐 : SurfaceModel g κ A}
    (G : CoverGeom₁ 𝔐) (x₀ : unitAreaLocus A) :
    ∃ μ : Measure (unitAreaLocus A), IsAffineInvariantMeasure (abelianPeriodDim g m) A μ ∧
      ErgodicSMul SL(2, ℝ) (unitAreaLocus A) μ ∧
      μ.support = closure (MulAction.orbit SL(2, ℝ) x₀) ∧
      ∀ φ : unitAreaLocus A →ᵇ ℝ, Tendsto (fun t : ℝ => (2 * Real.pi)⁻¹ *
        ∫ θ in (0 : ℝ)..2 * Real.pi, φ ((SL2.aSL t * SL2.rSL θ) • x₀)) atTop (𝓝 (∫ x, φ x ∂μ)) := by
  have H := InputsCls.all11 ⟨G⟩
  obtain ⟨μ, hμ, herg, hsupp⟩ := H.emm21 hg hκ x₀
  exact ⟨μ, hμ, herg, hsupp, fun φ => theorem_1_1_X38 hg hκ x₀ μ hμ herg hsupp (H hg hκ x₀ μ) φ⟩

end Sat19Com
end RationalBilliards
