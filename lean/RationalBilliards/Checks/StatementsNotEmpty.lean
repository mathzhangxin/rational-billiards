/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Main

/-!
# Check: the statements on strata are about something, in every genus

Paper v14, tex 219–222, 440–447.  No theorem of the project depends on this file.

The axioms and the main theorems speak of points of strata of genus at least two all of whose marked
points are zeros.  **`exists_equal`**: for every `n ≥ 1` there is a point of a stratum of genus
`n + 1` whose surface has `n` zeros of order two and no other marked point.  So these statements are
not empty in any genus, nor for strata with several zeros of equal order, where the order of the
labels matters.

No `sorry`, no axiom.
-/

open MeasureTheory Set Filter Topology Dynamics Function

namespace RationalBilliards
namespace Chk

open Moduli Sat19 PolySystem

/-- **strata with `n` zeros of equal order two, of genus `n + 1`, have points**, for every
`n ≥ 1` -/
theorem exists_equal (n : ℕ) (hn : 1 ≤ n) :
    ∃ (Z : MarkedSurface) (P : StratumPt (n + 1) Z.κ), P.IsPt Z ∧ Z.m = n ∧ (∀ i, Z.κ i = 2) ∧
      IsOrdinary (n + 1) Z.κ := by
  obtain ⟨ι, _, S, hS, ha⟩ := exists_isDZ n hn
  have hne : Nonempty ι := by
    by_contra h
    rw [not_nonempty_iff] at h
    simp [PolySystem.area, finsum_of_isEmpty] at ha
  have hc : 0 < 1 / √S.area := by positivity
  have h1 := hS.scale (c := 1 / √S.area) hc
  have h2 : (S.scale (1 / √S.area)).area = 1 := by
    rw [PolySystem.area_scale, one_div, inv_pow, Real.sq_sqrt ha.le, inv_mul_cancel₀ ha.ne']
  obtain ⟨Z, h3, h4, -⟩ := exists_dzSurf (by omega) h1 h2
  obtain ⟨g, P, hP⟩ := strataFacts Z
  obtain rfl : g = n + 1 := by
    obtain ⟨-, -, h5⟩ := P.admissible
    rw [Finset.sum_congr rfl fun i _ => h4 i, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul] at h5
    omega
  exact ⟨Z, P, hP, by omega, h4, Main.isOrdinary_of P.admissible fun i => by rw [h4]; norm_num⟩

end Chk
end RationalBilliards
