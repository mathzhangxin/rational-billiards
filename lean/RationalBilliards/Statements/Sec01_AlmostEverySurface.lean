/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec01_Theorems.AlmostEverySurfaceMarked

/-!
# Almost every surface of a component of a stratum

Tex 308–312: "For almost every surface of a connected component of a stratum, `μ_X` is the
Masur–Veech measure of the component, `c_cyl(μ_X)` is the Siegel–Veech constant computed in [EMZ03],
and the asymptotic is the theorem of Eskin and Masur [EMa01]".

* **`almost_every_surface`**: the first clause, for every stratum of the paper: zeros and regular
  marked points (tex 257–268), and the tori with one marked point.
-/

open MeasureTheory Set Filter Topology Dynamics Function
open scoped ENNReal MatrixGroups

namespace RationalBilliards
namespace Paper

open Moduli Sec13 Sat19 Generic

/-- **"For almost every surface of a connected component of a stratum, `μ_X` is the Masur–Veech
measure of the component"** (tex 308–310).

`P : StratumPt g κ` is a level cover of a component of the stratum with the orders `κ` (some of them
may be zero, tex 266–268), `P.𝔐.Stratum` is the component, with named marked points.

* The Masur–Veech probability measure `M` of the component is the image of the Masur–Veech measure
  `ν` of the level cover (`IsMasurVeech`: the affine invariant probability measure of full support).
  The cone over `ν` is Lebesgue measure in the period charts up to a constant, and there is exactly
  one `M`.
* `M` is an ergodic probability measure, and for `M`-almost every surface `z` the orbit is dense and
  `μ_X = M` for the surface `X` with the class `z`: for every point `y` of the level cover over `z`,
  a measure is `μ_X` (`IsMuX`) exactly when it is `M`.

Differences from the paper: the marked points have names; without names see
`almost_every_surface_unlabelled` (`Statements/Sec01_AlmostEverySurfaceUnlabelled.lean`).  The
other two clauses of the sentence are references to [EMZ03] and [EMa01]; the asymptotic is Theorem
1.3 for the surface `X`. -/
theorem almost_every_surface {g m : ℕ} {κ : Fin m → ℕ} (P : StratumPt g κ) :
    (∀ ν : Measure (unitAreaLocus P.A), IsMasurVeech g κ ν →
      ∃ (vol : Measure P.X) (c : ℝ≥0∞), Sat20.IsLeb (abelianPeriodDim g m) vol ∧ c ≠ 0 ∧ c ≠ ∞ ∧
        homogeneousConeMeasure P.A (abelianPeriodDim g m) ν = c • vol) ∧
    (∃! M : Measure P.𝔐.Stratum, ∃ ν, IsMasurVeech g κ ν ∧ ν.map P.𝔐.proj = M) ∧
    ∀ M : Measure P.𝔐.Stratum, (∃ ν, IsMasurVeech g κ ν ∧ ν.map P.𝔐.proj = M) →
      IsProbabilityMeasure M ∧ ErgodicSMul SL(2, ℝ) P.𝔐.Stratum M ∧
      ∀ᵐ z ∂M, closure (MulAction.orbit SL(2, ℝ) z) = univ ∧
        ∀ y : unitAreaLocus P.A, P.𝔐.proj y = z →
          ∀ ρ : Measure P.𝔐.Stratum, IsMuX (P.at y) ρ ↔ ρ = M := by
  have hprob : ∀ ν : Measure (unitAreaLocus P.A), IsMasurVeech g κ ν →
      IsProbabilityMeasure (ν.map P.𝔐.proj) := fun ν hν => by
    have := hν.1.isProbabilityMeasure
    exact (Measure.isProbabilityMeasure_map_iff P.𝔐.measurable_proj.aemeasurable).2 inferInstance
  obtain ⟨ν₀, hν₀⟩ := P.str.exists_masurVeechMeasure
  have hν₀ : IsMasurVeech g κ ν₀ := hν₀
  refine ⟨fun ν hν => exists_cone_eq hν, ?_⟩
  rcases cases_complete P.admissible with ho | ht | hm
  · obtain ⟨h1, h2⟩ := almost_every_muX P ho
    refine ⟨⟨_, ⟨ν₀, hν₀, rfl⟩, ?_⟩, ?_⟩
    · rintro _ ⟨ν, hν, rfl⟩
      rw [h1.unique hν hν₀]
    · rintro _ ⟨ν, hν, rfl⟩
      have := (h2 ν hν).1
      exact ⟨hprob ν hν, ergodicSMul_map P.𝔐.measurable_proj P.𝔐.proj_smul
        P.𝔐.measurable_const_smul_stratum, (h2 ν hν).2.2⟩
  · have key : ∀ ν, IsMasurVeech g κ ν → ∀ y : unitAreaLocus P.A,
        IsMuX (P.at y) (ν.map P.𝔐.proj) := fun ν hν y => by
      refine Or.inr (Or.inl ⟨ht, hprob ν hν, fun h => ⟨P.𝔐.measurable_const_smul_stratum h, ?_⟩⟩)
      rw [Measure.map_map (P.𝔐.measurable_const_smul_stratum h) P.𝔐.measurable_proj]
      have h2 : (fun z : P.𝔐.Stratum => h • z) ∘ P.𝔐.proj = P.𝔐.proj ∘ fun x => h • x :=
        funext fun x => (P.𝔐.proj_smul h x).symm
      rw [h2, ← Measure.map_map P.𝔐.measurable_proj (measurable_const_smul h),
        Thm18.hinvR_of_affine (g := g) (κ := κ) ν hν.1 h]
    refine ⟨⟨_, ⟨ν₀, hν₀, rfl⟩, ?_⟩, ?_⟩
    · rintro _ ⟨ν, hν, rfl⟩
      exact (key ν hν P.x).unique (key ν₀ hν₀ P.x)
    · rintro _ ⟨ν, hν, rfl⟩
      refine ⟨hprob ν hν, (key ν hν P.x).ergodic.1, Eventually.of_forall fun z => ?_⟩
      obtain ⟨hm1, h0⟩ := ht
      subst hm1
      obtain rfl : g = 1 := genus_one P.admissible h0
      refine ⟨eq_univ_of_forall fun w => subset_closure (Sat19.transitive_stratum P.𝔐 z w), ?_⟩
      exact fun y _ ρ => ⟨fun h => h.unique (key ν hν y), fun h => h ▸ key ν hν y⟩
  · obtain ⟨y₀, hy₀⟩ := exists_dense_marked P hm
    obtain ⟨ρ, hρ⟩ := exists_isMuX strataFacts (P.at y₀)
    refine ⟨⟨_, ⟨ν₀, hν₀, rfl⟩, ?_⟩, ?_⟩
    · rintro _ ⟨ν, hν, rfl⟩
      rw [muX_eq_of_dense P hm hν hy₀ hρ, muX_eq_of_dense P hm hν₀ hy₀ hρ]
    · rintro _ ⟨ν, hν, rfl⟩
      obtain ⟨h1, h2⟩ := almost_every_muX_marked P hm hν
      exact ⟨hprob ν hν, h1, h2⟩

end Paper
end RationalBilliards

