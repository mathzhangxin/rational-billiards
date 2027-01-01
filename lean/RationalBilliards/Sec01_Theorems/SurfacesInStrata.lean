/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec01_Theorems.BilliardCounting
import RationalBilliards.Sec15_LShape.TheoremsOnH2
import RationalBilliards.Strata.C35_Instances
import RationalBilliards.Strata.E9_EverySurface

/-!
# `StrataFacts` is a theorem

Paper v14, tex 219–222, 266–268, 752–776, 985–990.  `StrataFacts`
(`Sec01_Theorems/MarkedSurfaces.lean`): every
marked translation surface of area one is a point of a finite normal level cover of a component of
its stratum, a manifold with period coordinates whose Masur–Veech measure is finite.  The files
`Strata/*` construct these spaces; the volume is finite by a count of
square-tiled surfaces (`Strata/C35_Instances.lean`).  Here they are put together:

* `PeriodData Z g` (D): period data of a surface `Z`: an integral basis of `H₁(S₀, Σ)` made of
  paths, dual closed forms with integral periods (`Coord`), and the formula for the area by the
  periods of an integral basis (`Rb`);
* `PeriodData.exists_point`: with these `Z` is a point of the constructed stratum;
* `exists_periodData`: every marked translation surface has period data
  (`Sat20.exists_period_data`);
* **`strataFacts : StrataFacts`**;
* `lData`, `exists_point_lSurf`: explicit period data for the L-shaped surfaces of genus two (tex
  5656–5658).

No `sorry`, no axiom.
-/

open Set Filter Topology MeasureTheory Function Dynamics
open scoped ENNReal MatrixGroups Real Manifold

namespace RationalBilliards
namespace Sat19

open Sec13 Sat12Com Sat13

section Realize

variable {g m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X] [MulAction SL(2, ℝ) X]
  [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ} [IsAbelianStratum g κ A] {𝔐 : SurfaceModel g κ A}

/-- a structure on the surface of the model that is isomorphic to the one at `z` is realized -/
lemma realizes_of_equiv {z : X} {β : TranslationStructure 𝔐.S₀ 𝔐.p₀ κ}
    (h : (𝔐.α z).IsMarkedDiffeoEquiv β) : Realizes 𝔐 z β := by
  obtain ⟨f, h1, h2⟩ := h
  exact ⟨f.toHomeomorph, h1, f.contMDiff.contMDiffOn, f.symm.contMDiff.contMDiffOn,
    fun x _ v => h2 x v⟩

end Realize

/-- (D) **period data of a marked translation surface** of genus `g`: paths `γ` between marked
points that generate the relative periods over `ℤ`, closed forms `θ` dual to them (`Coord`), and a
period chart at a point `x₀` of the component of `Z` in the space of translation structures in which
the area is Riemann's bilinear form of an integral basis (`Rb`) (tex 756–776) -/
structure PeriodData (Z : MarkedSurface) (g : ℕ) where
  adm : IsAdmissibleAbelianStratum g Z.κ
  /-- paths between marked points -/
  γ : Fin (abelianPeriodDim g Z.m) → ℝ → Z.T₀
  /-- closed forms -/
  θ : Fin (abelianPeriodDim g Z.m) → FF Z.T₀
  C : Coord Z.q₀ γ θ
  /-- a point of the component -/
  x₀ : Sp Z.q₀ Z.κ
  /-- a period chart -/
  e₀ : OpenPartialHomeomorph (Sp Z.q₀ Z.κ) (Fin (abelianPeriodDim g Z.m) → ℂ)
  h2 : 2 * g ≤ abelianPeriodDim g Z.m
  he₀ : IsPC γ θ e₀
  hx₀ : x₀ ∈ e₀.source
  hr : Rb g h2 e₀
  mem : mkS Z.β ∈ connectedComponent x₀

namespace PeriodData

variable {Z : MarkedSurface} {g : ℕ} (D : PeriodData Z g)

include D in
/-- **a surface with period data is a point of its stratum**: the level cover, its charts, the
actions, the area, the finite deck group are constructed, its volume is finite -/
theorem exists_point : ∃ P : StratumPt g Z.κ, P.IsPt Z := by
  have hS := Sat20.isAbelianStratum_cp' D.adm D.C D.x₀ D.he₀ D.hx₀ D.hr
  let z : Cp D.C D.x₀ := ⟨mkS Z.β, D.mem⟩
  have hz : cpAr D.C D.x₀ z = 1 := by
    change ar (mkS Z.β) = 1
    rw [ar_mk, Z.area, ENNReal.toReal_one]
  let P : StratumPt g Z.κ :=
    { X := Cp D.C D.x₀
      A := cpAr D.C D.x₀
      𝔐 := cpModel D.adm D.C D.x₀ D.he₀ D.hx₀ D.hr
      x := ⟨z, hz⟩
      cover₁ := coverGeom_cp D.adm D.C D.x₀ D.he₀ D.hx₀ D.hr }
  refine ⟨P, ?_⟩
  refine realizes_of_equiv (𝔐 := cpModel D.adm D.C D.x₀ D.he₀ D.hx₀ D.hr) (z := z) ?_
  obtain ⟨f, hf, -⟩ := mkS_eq.1 (cpRep_spec D.C D.x₀ z)
  exact hf.isMarkedDiffeoEquiv

end PeriodData

/-- **`StrataFacts` from period data** -/
theorem strataFacts_of (h : ∀ Z : MarkedSurface, ∃ g : ℕ, Nonempty (PeriodData Z g)) :
    StrataFacts := fun Z => by
  obtain ⟨g, ⟨D⟩⟩ := h Z
  obtain ⟨P, hP⟩ := D.exists_point
  exact ⟨g, P, hP⟩

/-- every marked translation surface has period data -/
theorem exists_periodData (Z : MarkedSurface) : ∃ g : ℕ, Nonempty (PeriodData Z g) := by
  obtain ⟨g, hadm, h2, γ, θ, C, x₀, e₀, he₀, hx₀, hr, hm⟩ :=
    Sat20.exists_period_data Z.pos Z.inj Z.β
  exact ⟨g, ⟨⟨hadm, γ, θ, C, x₀, e₀, h2, he₀, hx₀, hr, hm⟩⟩⟩

/-- **every marked translation surface of area one is a point of its stratum**: no hypothesis, no
axiom -/
theorem strataFacts : StrataFacts := strataFacts_of exists_periodData

/-! ### The L-shaped surfaces -/

namespace LSurf

open PolySystem PolySystem.Dims

variable (D : PolySystem.Dims)

/-- the L of area one is a multiple of the L -/
lemma mkS_norm : mkS (LSurf.norm D) = rsm (κ := k2) D.coord_gam.inj
    ⟨(Real.sqrt (LSurf.ar D))⁻¹, inv_pos.2 (Real.sqrt_pos.2 (ar_pos D))⟩ (mkS D.trans) := by
  rw [rsm_mk]
  refine mkS_eq.2 ((Iso₀.of_cv ?_).isoL D.coord_gam.inj)
  rw [cv_scl]
  funext x
  refine ContinuousLinearMap.ext fun v => ?_
  exact ((exists_scaled D.trans (inv_pos.2 (Real.sqrt_pos.2 (ar_pos D)))).choose_spec.1 x v)

/-- (D) **period data of the L-shaped surfaces** -/
noncomputable def lData : PeriodData (lSurf D) 2 where
  adm := isAdmissibleAbelianStratum_genusTwo
  γ := D.gam
  θ := _
  C := D.coord_gam
  x₀ := mkS D.trans
  e₀ := D.e0
  h2 := by norm_num [abelianPeriodDim, lSurf]
  he₀ := D.e0_spec.1
  hx₀ := D.e0_spec.2
  hr := D.rb_e0
  mem := by
    change mkS (LSurf.norm D) ∈ _
    rw [mkS_norm]
    exact rsm_mem D.coord_gam _ mem_connectedComponent _

/-- **the L-shaped surfaces are points of `H(2)`** -/
theorem exists_point_lSurf : ∃ P : StratumPt 2 (lSurf D).κ, P.IsPt (lSurf D) :=
  (lData D).exists_point

end LSurf

end Sat19
end RationalBilliards
