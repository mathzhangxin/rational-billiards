/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec01_Theorems.MarkedSurfaces
import RationalBilliards.Sec01_Theorems.FlatTori

/-!
# Check: the cylinders of a torus with one marked point

Paper v14, Lemma 14.2 (tex 5465–5471).  No theorem of the project depends on this file.

`MarkedSurface.N Z L` is the number `N_X(L)` of cylinders in the theorems of `Main.lean`.  For a
torus of area one with one marked point the number is known: **`torus`** says that it is half the
number of primitive vectors of length at most `L` of a lattice of covolume one, written with pairs
of integers, and that it is `~ (3/π) L²`.  So the definition of a cylinder (a maximal band of closed
geodesics that avoids the marked points), its circumference and the count "without orientation" have
the intended meaning.

No `sorry`, no axiom.
-/

open Set Filter Topology Complex Real
open Dynamics RationalBilliards.Sat19 RationalBilliards.Sat18Cnt

namespace RationalBilliards
namespace Chk

/-- **the cylinders of a torus** (tex 5465–5471).  Let `Z` be a surface of area one with one marked
point, of order zero.  There is a basis `v, w` of a lattice, of determinant one, such that for all
`L` twice the number of cylinders of circumference at most `L` is the number of coprime pairs
`(p, q)` of integers with `|p v + q w| ≤ L`; and `N_X(L)/L² → 3/π`. -/
theorem torus (Z : MarkedSurface) (hm : Z.m = 1) (hκ : ∀ i, Z.κ i = 0) :
    (∃ v w : ℂ, v.re * w.im - w.re * v.im = 1 ∧ ∀ L : ℝ, 2 * Z.N L =
      {p : ℤ × ℤ | Int.gcd p.1 p.2 = 1 ∧ ‖(p.1 : ℂ) * v + p.2 * w‖ ≤ L}.encard) ∧
    Tendsto (fun L : ℝ => ((Z.N L).toNat : ℝ) / L ^ 2) atTop (𝓝 (3 / π)) := by
  have hr : range Z.q₀ = {Z.q₀ ⟨0, Z.pos⟩} := by
    ext y; constructor
    · rintro ⟨i, rfl⟩
      have : i = ⟨0, Z.pos⟩ := Fin.ext (by have := i.2; omega)
      rw [this]; rfl
    · rintro rfl; exact ⟨_, rfl⟩
  obtain ⟨g, P, -, hT⟩ := exists_isTorus Z.β hκ hr Z.area
  refine ⟨⟨⟨g.val 0 0, g.val 1 0⟩, ⟨g.val 0 1, g.val 1 1⟩, det_eq g, fun L => ?_⟩,
    (Torus.tendsto_cylCount (v₁ := col g 0) (v₂ := col g 1)
      (by rw [planarBasisDet_col, abs_one])).congr fun L => by
      rw [MarkedSurface.N, (hT.toNat_cylCount L).2]⟩
  have h1 := hT.two_mul_cylCount L
  have hinj : Function.Injective fun p : ℤ × ℤ => planarLatticeVec (Sat18Cnt.col g 0)
      (Sat18Cnt.col g 1) p := fun p q hpq => by
    have a := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v.ofLp 0) hpq
    have b := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v.ofLp 1) hpq
    simp only [planarLatticeVec, Sat18Cnt.col, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      at a b
    have d := det_eq g
    have e1 : (p.1 : ℝ) = q.1 := by
      linear_combination g.val 1 1 * a - g.val 0 1 * b - (p.1 - q.1 : ℝ) * d
    have e2 : (p.2 : ℝ) = q.2 := by
      linear_combination g.val 0 0 * b - g.val 1 0 * a - (p.2 - q.2 : ℝ) * d
    exact Prod.ext (by exact_mod_cast e1) (by exact_mod_cast e2)
  refine h1.trans ?_
  rw [← hinj.encard_image]
  congr 1
  ext w
  have hn : ∀ p : ℤ × ℤ, ‖planarLatticeVec (Sat18Cnt.col g 0) (Sat18Cnt.col g 1) p‖ =
      ‖(p.1 : ℂ) * ⟨g.val 0 0, g.val 1 0⟩ + p.2 * ⟨g.val 0 1, g.val 1 1⟩‖ := fun p => by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, Complex.norm_def, Complex.normSq_apply]
    congr 1
    simp [planarLatticeVec, Sat18Cnt.col]
    ring
  constructor
  · rintro ⟨h2, h3⟩
    obtain ⟨p, hp, rfl⟩ := mem_planarLatticePrim_iff.1 h2
    refine ⟨p, ⟨hp, ?_⟩, rfl⟩
    rw [← hn]; simpa using h3
  · rintro ⟨p, ⟨hp, hL⟩, rfl⟩
    refine ⟨mem_planarLatticePrim_iff.2 ⟨p, hp, rfl⟩, ?_⟩
    rw [← hn] at hL; simpa using hL

end Chk
end RationalBilliards
