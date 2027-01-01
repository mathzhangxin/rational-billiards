/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Main
import RationalBilliards.Strata.ProperOrbitClosureCircles
import RationalBilliards.Sec15_LShape.LSurfacePeriods

/-!
# Check: an explicit surface with a proper orbit closure

Paper v14, tex 222–238.  No theorem of the project depends on this file.

The theorems of the paper have their content when the orbit closure `M` is smaller than the stratum.
**`three_squares`**: for the L of three equal squares, a surface of genus two with one double zero,
the orbit closure is proper, the affine measure on it does not have full support, and Theorem 1.1
holds for it.  Two steps:

* `gauss_sq3`: the L of three unit squares has periods in `ℤ + ℤ i`, computed along its sides
  (`exists_coord_loops`, `per_loop` of `Sec15_LShape/LSurfacePeriods.lean`);
* a surface with such periods satisfies, with its whole orbit closure, the condition `KN` of
  `Strata/C36_ProperOrbitClosures.lean` (the areas spanned by two periods are rational multiples of
  the area with a fixed denominator), and no open set consists of such surfaces.

`gauss_sq3` uses no axiom; `three_squares` uses the cited axioms of Theorem 1.1.  No `sorry`.
-/

open Set Filter Topology Metric MeasureTheory Function Dynamics
open scoped ENNReal MatrixGroups Real Manifold BoundedContinuousFunction

namespace RationalBilliards
namespace Chk

open Moduli Sat21 Sec13 Sat12Com Sat13 Sat18 Sat19 Sat20 PolySystem PolySystem.Dims PolySystem.Three

section Periods

variable (D : PolySystem.Dims)

/-- an L with integral sides has Gaussian integral periods -/
theorem gauss_int (h : ∀ i k, ∃ x y : ℤ, (D.s i k).2 - (D.s i k).1 = x + y * Complex.I) :
    Sat20.Gauss D.trans := by
  obtain ⟨γ, θ, C, h1, h2⟩ := exists_coord_loops D
  intro δ hδ
  obtain ⟨n, hn⟩ := C.gens.gen δ hδ
  choose x y hxy using h
  refine ⟨∑ j, n j * x (Is j) (Ks j), ∑ j, n j * y (Is j) (Ks j), ?_⟩
  rw [hn _ (isCl_cv _)]
  push_cast
  rw [Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [per_loop D (h1 j) (h2 j), hxy]; ring

/-- (D) the L of three unit squares: widths and heights of the two columns and rows are one -/
def sq3 : PolySystem.Dims := ⟨1, 1, 1, 1, one_pos, one_pos, one_pos, one_pos⟩

/-- the L of three unit squares has Gaussian integral periods -/
theorem gauss_sq3 : Sat20.Gauss sq3.trans := by
  refine gauss_int sq3 fun i k => ?_
  have hw : sq3.wd i = 1 := by fin_cases i <;> rfl
  have hh : sq3.hg i = 1 := by fin_cases i <;> rfl
  fin_cases k
  · exact ⟨1, 0, by simp [Dims.s, hw, hh, Complex.ext_iff]⟩
  · exact ⟨0, 1, by simp [Dims.s, hw, hh, Complex.ext_iff]⟩
  · exact ⟨-1, 0, by simp [Dims.s, hw, hh, Complex.ext_iff]⟩
  · exact ⟨0, -1, by simp [Dims.s, hw, hh, Complex.ext_iff]⟩

end Periods

/-- the class of the L of three squares, scaled to area one -/
theorem kn_L : KN sq3.gam sq3.the (ar (mkS sq3.trans)) (mkS (LSurf.norm sq3)) := by
  rw [LSurf.mkS_norm]
  exact kn_rsm sq3.coord_gam (kn_gauss sq3.coord_gam gauss_sq3) _

/-- Theorem 1.1 at a point with a proper orbit closure -/
theorem average_of (Z : MarkedSurface) (hZ : ∀ i, 1 ≤ Z.κ i) (P : StratumPt 2 Z.κ) (hP : P.IsPt Z)
    (hp : closure (MulAction.orbit SL(2, ℝ) P.x) ≠ univ) :
    ∃ μ : Measure (unitAreaLocus P.A), IsOrbitMeasure 2 Z.κ P.x μ ∧ μ.support ≠ univ ∧
    ∀ φ : UStr P.𝔐 →ᵇ ℝ, Tendsto (fun t : ℝ => (2 * π)⁻¹ *
          ∫ θ in (0 : ℝ)..2 * π, φ ((SL2.aSL t * SL2.rSL θ) • uproj P.𝔐 P.x)) atTop
          (𝓝 (∫ z, φ z ∂(μ.map (uproj P.𝔐)))) := by
  obtain ⟨⟨μ, hμ, -⟩, h⟩ := (Main.theorem_1_1 Z hZ).2 2 P hP
  exact ⟨μ, hμ, by rw [hμ.support]; exact hp, (h μ hμ).1⟩

/-- **a proper orbit closure** (tex 222–238).  Let `X` be the L made of three equal squares, with
opposite sides identified by translations, of area one, marked at its double zero.  It is a point
`P` of a level cover of `H(2)`; the closure of its `SL(2, ℝ)`-orbit is not the whole space, so the
affine measure `μ` of the orbit closure does not have full support; and the circle averages of `X`
converge to `μ` (Theorem 1.1), on the stratum with unlabelled zeros. -/
theorem three_squares : ∃ (P : StratumPt 2 (LSurf.lSurf sq3).κ) (μ : Measure (unitAreaLocus P.A)),
    P.IsPt (LSurf.lSurf sq3) ∧ IsOrbitMeasure 2 (LSurf.lSurf sq3).κ P.x μ ∧
    closure (MulAction.orbit SL(2, ℝ) P.x) ≠ univ ∧ μ.support ≠ univ ∧
    ∀ φ : UStr P.𝔐 →ᵇ ℝ, Tendsto (fun t : ℝ => (2 * π)⁻¹ *
          ∫ θ in (0 : ℝ)..2 * π, φ ((SL2.aSL t * SL2.rSL θ) • uproj P.𝔐 P.x)) atTop
          (𝓝 (∫ z, φ z ∂(μ.map (uproj P.𝔐)))) := by
  have hmem : mkS (LSurf.norm sq3) ∈ connectedComponent (mkS sq3.trans : Sp sq3.zero k2) :=
    (LSurf.lData sq3).mem
  have hz : ar (mkS (LSurf.norm sq3)) = 1 := by
    rw [ar_mk]; exact (congrArg ENNReal.toReal (LSurf.lSurf sq3).area).trans ENNReal.toReal_one
  let x : unitAreaLocus sq3.arH := ⟨⟨mkS (LSurf.norm sq3), hmem⟩, hz⟩
  let P : StratumPt 2 k2 :=
    { X := sq3.H2, A := sq3.arH, 𝔐 := sq3.model, x := x, cover₁ := sq3.coverGeom }
  have hP : Realizes sq3.model x.1 (LSurf.norm sq3) := by
    obtain ⟨f, hf, -⟩ := mkS_eq.1 (cpRep_spec sq3.coord_gam _ x.1)
    exact realizes_of_equiv (𝔐 := sq3.model) hf.isMarkedDiffeoEquiv
  have hprop : closure (MulAction.orbit SL(2, ℝ) x) ≠ univ := by
    set N := ar (mkS sq3.trans : Sp sq3.zero k2)
    have hN : 0 < N := ar_pos _
    have hcl : IsClosed {u : unitAreaLocus sq3.arH | KN sq3.gam sq3.the N u.1.1} :=
      (isClosed_kn sq3.coord_gam N).preimage
        ((continuous_pt sq3.coord_gam _).comp continuous_subtypeVal)
    intro hu
    have h1 : closure (MulAction.orbit SL(2, ℝ) x) ⊆ {u | KN sq3.gam sq3.the N u.1.1} := by
      refine closure_minimal ?_ hcl
      rintro _ ⟨B, rfl⟩
      exact kn_slm sq3.coord_gam kn_L B
    obtain ⟨z, hz, hzn⟩ := exists_not_kn sq3.coord_gam (by norm_num [abelianPeriodDim]) hN
      (isOpen_cp sq3.coord_gam (mkS sq3.trans : Sp sq3.zero k2)) ⟨_, mem_connectedComponent⟩
    have hQ : IsQuadraticConeScaling sq3.arH :=
      (cpManifold sq3.coord_gam (mkS sq3.trans : Sp sq3.zero k2)).isQuadraticConeScaling
    let z' : sq3.H2 := ⟨z, hz⟩
    have hs := inv_sqrt_smul_mem_unitAreaLocus sq3.arH z'
    set r : {r : ℝ // 0 < r} := ⟨_, inv_pos.2 (Real.sqrt_pos.2 (hQ.area_pos z'))⟩
    have h2 : KN sq3.gam sq3.the N (rsm sq3.coord_gam.inj r z) :=
      h1 (hu.ge (mem_univ (⟨r • z', hs⟩ : unitAreaLocus sq3.arH)))
    have h4 := kn_rsm sq3.coord_gam h2 r⁻¹
    have h5 : rsm sq3.coord_gam.inj r⁻¹ (rsm sq3.coord_gam.inj r z) = z := by
      let _ := rsAct (κ := k2) sq3.coord_gam.inj
      exact inv_smul_smul r z
    rw [h5] at h4
    exact hzn h4
  have hP' : StratumPt.IsPt (LSurf.lSurf sq3) P := hP
  obtain ⟨μ, h1, h2, h3⟩ := average_of (LSurf.lSurf sq3) (LSurf.ordinary sq3).2 P hP' hprop
  exact ⟨P, μ, hP', h1, hprop, h2, h3⟩

end Chk
end RationalBilliards
