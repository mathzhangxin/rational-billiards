/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec13_MarkedPoints.TripleCoverStratum

/-!
# Section 13 for every marked surface with at least two obstacles

`section13_exists`: every `X` of a stratum with `|Σ| ≥ 2` has a cyclic triple cover `X̃`, a
translation surface of area one with zeros of order `3 a + 2`, and at a point of a stratum with the
surface `X̃` Lemmas 13.1, 13.2 and Proposition 13.4 hold for `X`.  What it takes from outside:

* a point `z` of a stratum of ordinary surfaces with the surface `X̃` (`Realizes`): "`X̃` belongs to
  an ordinary stratum" (tex 5104–5105);
* the finite level cover downstairs (`CoverGeom`, tex 752–756, 985–990);
* the conclusion of Theorem 1.1 at `X̃` (tex 5109–5110): the orbit measure and the circle limit.
-/

open Set Filter Topology MeasureTheory Dynamics
open scoped MatrixGroups BoundedContinuousFunction Manifold

namespace RationalBilliards
namespace Sec13

open Moduli Sat13

variable {g m : ℕ} {κ : Fin m → ℕ}
  {X : Type} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X] [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ} [hS : IsAbelianStratum g κ A]
  {𝔐 : SurfaceModel g κ A}

/-- **Section 13 for every marked surface with at least two obstacles** (tex 5088–5262): there is a
translation surface `X̃` of area one, a cyclic triple cover of `X`, such that at every point `z`
with
the surface `X̃` of a stratum of ordinary surfaces at which Theorem 1.1 holds, the conclusions of
Lemmas 13.1, 13.2 and Proposition 13.4 hold for `X` -/
theorem section13_exists (hm : 2 ≤ m) (x : unitAreaLocus A) (G : 𝔐.CoverGeom) :
    ∃ (T₀ : Type) (_ : TopologicalSpace T₀) (_ : T2Space T₀) (_ : CompactSpace T₀)
      (_ : ConnectedSpace T₀) (_ : ChartedSpace ℂ T₀)
      (_ : IsManifold 𝓘(ℝ, ℂ) ((⊤ : ℕ∞) : WithTop ℕ∞) T₀) (q₀ : Fin m → T₀)
      (β : TranslationStructure T₀ q₀ (upOrder κ)) (π : T₀ → 𝔐.S₀) (τ : T₀ ≃ₜ T₀),
      Function.Injective q₀ ∧ IsTripleCover β (𝔐.α (x : X)) π τ ∧ flatArea β = 1 ∧
      ∀ (X' : Type) [TopologicalSpace X'] [T2Space X'] [LocallyCompactSpace X']
        [SecondCountableTopology X'] [MeasurableSpace X'] [BorelSpace X']
        [ChartedSpace (PeriodSpace (abelianPeriodDim (upGenus g m) m)) X']
        [MulAction SL(2, ℝ) X'] [MulAction {r : ℝ // 0 < r} X'] (A' : X' → ℝ)
        [IsAbelianStratum (upGenus g m) (upOrder κ) A']
        (𝔐' : SurfaceModel (upGenus g m) (upOrder κ) A') (z : X'), Realizes 𝔐' z β →
        ∃ x' : unitAreaLocus A', (x' : X') = z ∧ ∀ μ' : Measure (unitAreaLocus A'),
          IsOrbitMeasure (upGenus g m) (upOrder κ) x' μ' →
          CircleLimit (upGenus g m) (upOrder κ) x' μ' →
          (∀ y' : OrbCl x', UniqueDeckThree (𝔐'.α ((y' : unitAreaLocus A') : X'))) ∧
          ∃ q : OrbCl x' → 𝔐.Stratum, IsQuotMap 𝔐 𝔐' x' x q ∧ Lemma132_i q 𝔐' ∧ Lemma132_ii q ∧
            range q = closure (MulAction.orbit SL(2, ℝ) (𝔐.proj x)) ∧
            ErgodicSMul SL(2, ℝ) 𝔐.Stratum (muX q μ') ∧
            (muX q μ').support = closure (MulAction.orbit SL(2, ℝ) (𝔐.proj x)) ∧
            LocallyAffine (muX q μ') ∧
            ∀ φ : 𝔐.Stratum →ᵇ ℝ, Tendsto (fun t : ℝ => (2 * Real.pi)⁻¹ *
              ∫ θ in (0 : ℝ)..2 * Real.pi, φ ((SL2.aSL t * SL2.rSL θ) • 𝔐.proj x)) atTop
              (𝓝 (∫ z, φ z ∂(muX q μ'))) := by
  obtain ⟨T₀, i1, i2, i3, i4, i5, i6, q₀, β, π, τ, hq, hc⟩ :=
    exists_tripleCover 𝔐.S₀ m 𝔐.p₀ κ (𝔐.α (x : X)) 𝔐.spec.1 hm
  refine ⟨T₀, i1, i2, i3, i4, i5, i6, q₀, β, π, τ, hq, hc,
    hc.flatArea_eq.trans (Sat13.flatArea_unit 𝔐 x), ?_⟩
  intro X' _ _ _ _ _ _ _ _ _ A' _ 𝔐' z hz
  obtain ⟨x', hx', hcov⟩ := covers_of_realizes hc hz
  exact ⟨x', hx', fun μ' hμ hlim => section13 hcov G hμ hlim⟩

end Sec13
end RationalBilliards
