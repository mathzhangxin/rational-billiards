/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Main
import RationalBilliards.Sec01_Theorems.ConstantOfComponent
import RationalBilliards.Sec01_Theorems.LSurfacesGeneric

/-!
# Remark 1.5 (4): `10/π²` is the cylinder constant of the stratum `H(2)`

Tex 368–371: "For the table of Theorem 1.8 the constant is `C_Q = 5/(4π)`, that is,
`c_cyl(μ_{X_Q}) = 20/π²`.  This is twice the cylinder Siegel–Veech constant `10/π²` of the stratum
`H(2)` [EMZ03, Example 14.7]."

* `ccyl_lX`: `c_cyl(μ_X) = 10/π²` for the L-shaped surface `X` of every table `Q(a, b)` outside the
  exceptions of [AEZ16, Theorem 1.7];
* `exists_constant`: the constant of the Masur–Veech measure is `10/π²`, in one level cover;
* **`remark_1_5_4_stratum`**: it is `10/π²` in every level cover that contains an L-shaped surface
  with one double zero.

The paper quotes the constant from [EMZ03].  Here it is derived from the other cited theorems: a
generic L-shaped surface has a dense orbit, so `μ_X` is the Masur–Veech measure for it, and its
constant is read off from the count of [AEZ16].
-/

open MeasureTheory Set Filter Topology Dynamics Function
open scoped Manifold MatrixGroups ENNReal Real

namespace RationalBilliards
namespace Paper

open Moduli Sec13 Sat13 Sat18Cnt Sat19 Generic PolySystem.Dims

/-- **`c_cyl(μ_X) = 10/π²` for the L-shaped surface `X` of every table `Q(a, b)`** whose side ratios
are not among the exceptions of [AEZ16, Theorem 1.7 (i)] -/
theorem ccyl_lX {a b : ℝ} (ha : 0 < a) (ha1 : a < 1) (hb : 0 < b) (hb1 : b < 1)
    (hex : ¬ LExceptional (1 / a) (1 / b)) {g : ℕ} (P : StratumPt g (lX ha ha1 hb hb1).κ)
    {ν : Measure P.𝔐.Stratum} (hP : P.IsPt (lX ha ha1 hb hb1)) (hν : IsMuX P ν) :
    ccyl ν (cylN P.𝔐) = ENNReal.ofReal (10 / π ^ 2) := by
  have hπ := Real.pi_pos
  obtain ⟨⟨g', P', ν', hP', hν'⟩, hall⟩ := Main.theorem_1_4 (Table.LShape a b)
    (Table.LShape_isPolygonalDomain a b ha ha1 hb hb1) (Table.LShape_isRational a b ha ha1 hb hb1)
  obtain ⟨-, -, c1, c2⟩ := hall g' P' ν' hP' hν'
  have c3 := Table.LShape_limit_eq lshape_diagonals₀ ha ha1 hb hb1 hex c2
  rw [c1, groupOrder_lshape ha hb ha1 hb1, area_lshape ha hb ha1 hb1] at c3
  have c4 : (ccyl ν' (cylN P'.𝔐)).toReal = 20 / π ^ 2 := by
    field_simp at c3 ⊢
    push_cast at c3
    nlinarith
  obtain ⟨-, -, -, -, -, -, -, -, c5⟩ := Main.remark_1_5_4 ha ha1 hb hb1
  obtain ⟨-, -, c6⟩ := c5 g' g P' P ν' ν hP' hP hν' hν
  rw [← ENNReal.ofReal_toReal hν'.theorem_1_3.lt_top.ne, c4,
    show 20 / π ^ 2 = 2 * (10 / π ^ 2) by ring, ENNReal.ofReal_mul zero_le_two,
    ENNReal.ofReal_ofNat] at c6
  exact ((ENNReal.mul_right_inj two_ne_zero ENNReal.ofNat_ne_top).1 c6).symm

/-- the exceptions of [AEZ16, Theorem 1.7 (i)] have countably many first ratios -/
lemma countable_exceptional : ∃ E : Set ℝ, E.Countable ∧ ∀ a b : ℝ, a ∉ E →
    ¬ LExceptional (1 / a) (1 / b) := by
  refine ⟨range (fun p : ℚ => 1 / (p : ℝ)) ∪
    range (fun q : ℕ × ℚ × ℚ => 1 / ((q.2.1 : ℝ) + q.2.2 * √q.1)),
    (countable_range _).union (countable_range _), fun a b ha h => ha ?_⟩
  rcases h with ⟨⟨p, hp⟩, -⟩ | ⟨D, -, -, p, q, -, -, h1, -⟩
  · exact Or.inl ⟨p, by dsimp only; rw [← hp, one_div_one_div]⟩
  · exact Or.inr ⟨(D, p, q), by dsimp only; rw [← h1, one_div_one_div]⟩

lemma isPt_congr {D D' : PolySystem.Dims} (e : D = D') {P : StratumPt 2 k2}
    (h : StratumPt.IsPt (LSurf.lSurf D) P) : StratumPt.IsPt (LSurf.lSurf D') P := by
  subst e; exact h

/-- for every `0 < a, b < 1` there is a level cover that contains `lX`, in which the constant of the
Masur–Veech measure is `10/π²` -/
theorem exists_constant {a b : ℝ} (ha : 0 < a) (ha1 : a < 1) (hb : 0 < b) (hb1 : b < 1) :
    ∃ P : StratumPt 2 (lX ha ha1 hb hb1).κ, P.IsPt (lX ha ha1 hb hb1) ∧
      (∃! ν : Measure (unitAreaLocus P.A), IsMasurVeech 2 (lX ha ha1 hb hb1).κ ν) ∧
      ∀ ν : Measure (unitAreaLocus P.A), IsMasurVeech 2 (lX ha ha1 hb hb1).κ ν →
        ccyl (ν.map P.𝔐.proj) (cylN P.𝔐) = ENNReal.ofReal (10 / π ^ 2) := by
  have ho : IsOrdinary 2 (lX ha ha1 hb hb1).κ := LSurf.ordinary _
  have h₀ : (a, b) ∈ lParams := ⟨⟨ha, ha1⟩, hb, hb1⟩
  obtain ⟨O, E, F, hO, hzO, hOs, hE, hF, h⟩ := exists_generic h₀
  obtain ⟨y₀, hy₀, -⟩ := h _ hzO
  refine ⟨(lE (a, b)).lCover y₀, isPt_congr (lE_eq h₀) hy₀, ?_⟩
  set P := (lE (a, b)).lCover y₀ with hPd
  obtain ⟨h1, h2⟩ := existsUnique_masurVeech P.𝔐 ho.1 ho.2 P.cover
  refine ⟨h1, fun ν hν => ?_⟩
  -- a generic L near the given one
  obtain ⟨E', hE', hex⟩ := countable_exceptional
  obtain ⟨z, hz, hz1, hz2⟩ : ∃ z ∈ O, z.1 ∉ E ∪ E' ∧ z.2 ∉ F := by
    obtain ⟨u, v, hu, hv, hau, hbv, huv⟩ := isOpen_prod_iff.1 hO a b hzO
    obtain ⟨x, hx, hx'⟩ := ((hE.union hE').dense_compl ℝ).inter_open_nonempty u hu ⟨a, hau⟩
    obtain ⟨w, hw, hw'⟩ := (hF.dense_compl ℝ).inter_open_nonempty v hv ⟨b, hbv⟩
    exact ⟨(x, w), huv ⟨hx, hw⟩, hx', hw'⟩
  obtain ⟨y, hy, hyd⟩ := h z hz
  have hyd := hyd (fun h => hz1 (Or.inl h)) hz2
  have hzp := hOs hz
  have hmu : IsMuX (P.at y) (ν.map P.𝔐.proj) :=
    Or.inl ⟨ho, ν, isOrbitMeasure_of_dense P.𝔐 ho.1 ho.2 P.cover hν hyd, rfl⟩
  exact ccyl_lX hzp.1.1 hzp.1.2 hzp.2.1 hzp.2.2 (hex _ _ fun h => hz1 (Or.inr h)) (P.at y)
    (isPt_congr (lE_eq hzp) hy) hmu

/-- **Remark 1.5 (4), last sentence** (tex 370–371): `10/π²` is "the cylinder Siegel–Veech constant
… of the stratum `H(2)` [EMZ03, Example 14.7]".

For every `0 < a, b < 1` let `lX` be the L-shaped surface of area one with one double zero that
underlies `X_Q`, `Q = Q(a, b)`.  Let `P` be any finite level cover of the component of `H(2)` that
contains `lX`, with `lX` as its point; there is one.  Then there is exactly one Masur–Veech
probability measure `ν` on its points of area one (`Generic.IsMasurVeech`; Lebesgue measure in
period coordinates by `Generic.exists_cone_eq`), and `c_cyl = 10/π²` for its image on the stratum.
`ccyl ν N` is defined by `π c_cyl(ν) = ∫ N_Y(1) dν(Y)` (tex 286–290).

*Differences from the paper.*  The paper quotes the constant; here it is proved, from the other
cited theorems.  The statement is about the component of `H(2)` that contains the L-shaped surfaces,
one component for all `a`, `b` (`remark_1_5_4_one_component`,
`Statements/Sec01_ConstantOfOneComponent.lean`);
that `H(2)` is connected is not used here; it is `h2_connected`, and `remark_1_5_4_H2` is the
statement for all of `H(2)` (`Statements/Sec01_ConstantOfWholeH2.lean`).  The surfaces of `H(2)` have
one zero, so there are no names of zeros to forget. -/
theorem remark_1_5_4_stratum {a b : ℝ} (ha : 0 < a) (ha1 : a < 1) (hb : 0 < b) (hb1 : b < 1) :
    (∃ P : StratumPt 2 (lX ha ha1 hb hb1).κ, P.IsPt (lX ha ha1 hb hb1)) ∧
    ∀ P : StratumPt 2 (lX ha ha1 hb hb1).κ, P.IsPt (lX ha ha1 hb hb1) →
      (∃! ν : Measure (unitAreaLocus P.A), IsMasurVeech 2 (lX ha ha1 hb hb1).κ ν) ∧
      ∀ ν : Measure (unitAreaLocus P.A), IsMasurVeech 2 (lX ha ha1 hb hb1).κ ν →
        ccyl (ν.map P.𝔐.proj) (cylN P.𝔐) = ENNReal.ofReal (10 / π ^ 2) := by
  have ho : IsOrdinary 2 (lX ha ha1 hb hb1).κ := LSurf.ordinary _
  obtain ⟨P₀, hP₀, ⟨ν₀, hν₀, -⟩, h⟩ := exists_constant ha ha1 hb hb1
  refine ⟨⟨P₀, hP₀⟩, fun P hP =>
    ⟨(existsUnique_masurVeech P.𝔐 ho.1 ho.2 P.cover).1, fun ν hν => ?_⟩⟩
  rw [ccyl_masurVeech_eq ho hP hP₀ hν hν₀]
  exact h ν₀ hν₀

end Paper
end RationalBilliards
