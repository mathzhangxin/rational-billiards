/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec14_Billiards.Continuity
import RationalBilliards.Sec12_Closing.BackwardCriterion

/-!
# Theorem 1.3 for surfaces marked at their zeros

`theorem_1_3_zeros`: Theorem 1.3 (tex 294–303) and Proposition 14.1 in situation (a) (tex
5300–5321) for a surface of genus at least two marked at its zeros and the affine measure of its
orbit closure, from Theorem 1.1. `CylAsymptotics` is the statement for a counting function. The
theorem for all marked surfaces is in `Main.lean`.
-/

open MeasureTheory Set Filter Topology Metric
open scoped Manifold MatrixGroups ENNReal Real

namespace RationalBilliards
namespace Sat18Cnt

open Dynamics Moduli

/-- (D) **the statement of Theorem 1.3** (tex 294–303) for a counting function `N` on a space of
surfaces with a measure `μ`, at the surface `x`; `ccyl μ N` is `c_cyl(μ)`,
`π c_cyl(μ) = ∫ N_Y(1) dμ(Y)` -/
structure CylAsymptotics {Y : Type*} [MeasurableSpace Y] (μ : Measure Y) (N : Y → ℝ → ℕ∞) (x : Y) :
    Prop where
  /-- `0 < c_cyl(μ_X)` -/
  pos : 0 < ccyl μ N
  /-- `c_cyl(μ_X) < ∞` -/
  lt_top : ccyl μ N < ⊤
  /-- the Siegel–Veech formula (1.2) -/
  mean : ∀ L : ℝ, 0 < L → ∫⁻ y, (N y L : ℝ≥0∞) ∂μ = ENNReal.ofReal (π * L ^ 2) * ccyl μ N
  /-- `N_X(L)` is finite -/
  finite : ∀ L : ℝ, N x L < ⊤
  /-- `N_X(L) ~ π c_cyl(μ_X) L²` -/
  asymptotic : Tendsto (fun L : ℝ => ((N x L).toNat : ℝ) / L ^ 2) atTop
    (𝓝 (π * (ccyl μ N).toReal))

variable {g m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X] [MulAction SL(2, ℝ) X]
  [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ} [hS : IsAbelianStratum g κ A] (𝔐 : SurfaceModel g κ A)

/-- the cylinders of `g' Y` are the images of those of `Y` (tex 5433) -/
lemma smul_cylinders (z : unitAreaLocus A) (g' : SL(2, ℝ)) :
    ∃ e : Cylinder (𝔐.α ((g' • z : unitAreaLocus A) : X)) ≃ Cylinder (𝔐.α (z : X)), ∀ i,
      i.vec = matAct g' (e i).vec ∨ i.vec = -matAct g' (e i).vec := by
  obtain ⟨f, hf⟩ := 𝔐.spec.2.2.1 g' (z : X)
  obtain ⟨e, he⟩ := Cylinder.exists_equiv (g := g') (f := f) hf
  exact ⟨e, fun i => (he i).2⟩

/-- **Theorem 1.3 for surfaces of genus at least two marked at their zeros** (tex 294–303,
5300–5321,
situation (a)), from Theorem 1.1 at `x₀` (`hlim`) and the linearity of periods in period
coordinates (`hper`, tex 758–760). -/
theorem theorem_1_3_zeros (hg : 2 ≤ g) (hκ : ∀ i, 1 ≤ κ i) (hper : PeriodsLinear 𝔐)
    (x₀ : unitAreaLocus A) (μ : Measure (unitAreaLocus A))
    (hμ : IsAffineInvariantMeasure (abelianPeriodDim g m) A μ)
    (herg : ErgodicSMul SL(2, ℝ) (unitAreaLocus A) μ)
    (hsupp : μ.support = closure (MulAction.orbit SL(2, ℝ) x₀))
    (hlim : Tendsto (fun t : ℝ => circleProb t x₀) atTop
      (𝓝 (⟨μ, hμ.isProbabilityMeasure⟩ : ProbabilityMeasure (unitAreaLocus A)))) :
    CylAsymptotics μ (fun y L => cylCount (𝔐.α (y : X)) L) x₀ := by
  have hm : Nonempty (Fin m) := ⟨⟨0, hS.admissible.2.1⟩⟩
  have hae : μ (closure (MulAction.orbit SL(2, ℝ) x₀))ᶜ = 0 := by
    rw [← hsupp]; exact Measure.measure_compl_support
  have hne : ∀ z ∈ closure (MulAction.orbit SL(2, ℝ) x₀), Nonempty (Cylinder (𝔐.α (z : X))) :=
    fun z _ => nonempty_cylinder 𝔐 hg hκ z
  obtain ⟨h1, h2, h3, h4, h5⟩ := prop141 hg hκ 𝔐 x₀ μ hμ hsupp herg hlim
    (fun z => Cylinder (𝔐.α (z : X))) (fun z => Cylinder.vec) (fun z i => i.vec_ne)
    (fun z _ g' => smul_cylinders 𝔐 z g') (fun z _ => persistAt_cylinders 𝔐 hne z)
    (by
      filter_upwards [ae_upperAt_cylinders 𝔐 hper μ hμ fun z _ => nonempty_cylinder 𝔐 hg hκ z,
        measure_eq_zero_iff_ae_notMem.1 hae] with z h1 h2
      rw [notMem_compl_iff, ← hsupp] at h2
      have := h1 h2
      rwa [hsupp] at this)
    (fun L => ⟨L, ((m * (∑ i, κ i + 1) : ℕ) : ℝ≥0∞), ENNReal.natCast_ne_top _, fun z _ => by
      have h := cylCount_le (α := 𝔐.α (z : X)) 𝔐.spec.1 L
      have h' := ENat.toENNReal_le.2 h
      rw [ENat.toENNReal_mul, mul_comm] at h'
      exact h'⟩) hne
  exact ⟨h1, h2, h3, h4, h5⟩

/-- **Theorem 1.3 for surfaces marked at their zeros**, with the inputs of Theorem 1.1 at the
stratum: `μ_X` exists, is unique, and is the measure of the statement -/
theorem theorem_1_3_zeros_X38 (hg : 2 ≤ g) (hκ : ∀ i, 1 ≤ κ i)
    (H : Thm11.AllInputs38X' (g := g) (κ := κ) A) (hper : PeriodsLinear 𝔐) (x₀ : unitAreaLocus A) :
    ∃! μ : Measure (unitAreaLocus A), IsAffineInvariantMeasure (abelianPeriodDim g m) A μ ∧
      ErgodicSMul SL(2, ℝ) (unitAreaLocus A) μ ∧
      μ.support = closure (MulAction.orbit SL(2, ℝ) x₀) ∧
      CylAsymptotics μ (fun y L => cylCount (𝔐.α (y : X)) L) x₀ := by
  obtain ⟨μ, hμ, herg, hsupp⟩ := H.emm21 hg hκ x₀
  have hlim := H.theorem11 hg hκ x₀ μ hμ herg hsupp
  refine ⟨μ, ⟨hμ, herg, hsupp, theorem_1_3_zeros 𝔐 hg hκ hper x₀ μ hμ herg hsupp hlim⟩, ?_⟩
  rintro ν ⟨hν, herg', hsupp', -⟩
  have hlim' := H.theorem11 hg hκ x₀ ν hν herg' hsupp'
  exact congrArg ProbabilityMeasure.toMeasure (tendsto_nhds_unique hlim' hlim)

end Sat18Cnt
end RationalBilliards
