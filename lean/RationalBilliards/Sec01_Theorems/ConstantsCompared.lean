/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec14_Billiards.CylindersAndSaddlesEqual
import RationalBilliards.Sec14_Billiards.TorsionToriEquivalent
import RationalBilliards.Sec01_Theorems.DiagonalAsymptotics

/-!
# The constant of the cylinders and the constant of the saddle connections

Paper, Proposition 14.8, (1.6) and Remark 1.7 (from version 21 on): "Let `X` be a marked translation
surface.  Then `N_X(L) ≤ N^sc_X(L)` for every `L`, and `c_cyl(μ_X) ≤ c_sc(μ_X)`, with equality if
and only if `X` is a torus with one marked point.  For every rational polygon `Q`:
`lim D_Q(R)/N_Q(R) = c_sc(μ_{X_Q})/c_cyl(μ_{X_Q}) > 1`.  For the torus marked at its points of order
dividing `n`: `c_cyl = 3n/π²`, `c_sc = 3n⁴/π²`, so the quotient is `n³`."

* `MarkedSurface.N_le_Nsc`: `N_X(L) ≤ N^sc_X(L)`;
* `ccyl_le_csc`: `c_cyl(μ_X) ≤ c_sc(μ_X)`;
* **`ccyl_eq_csc_iff`**: equality holds if and only if `X` is a torus with one marked point;
* **`ccyl_lt_csc_table`**: the strict inequality and the limit of `D_Q(R)/N_Q(R)` for every rational
  polygonal domain, holes and slits allowed;
* `ccyl_torsion`, `csc_eq_cube_mul_ccyl`: the torus marked at its points of order dividing `n`.

`μ_X` is `ν` with `IsMuX P ν` for a point `P` of a level cover of the stratum of `X`; `c_cyl(ν)` is
`ccyl ν (cylN P.𝔐)` and `c_sc(ν)` is `csc ν`, elements of `[0, ∞]`, positive and finite by
Theorems 1.3 and 1.6.  No `sorry`, no axiom of its own.
-/

open MeasureTheory Set Filter Topology Dynamics Function
open scoped Manifold MatrixGroups ENNReal Real

namespace RationalBilliards
namespace Sat19

open Moduli Sec13 Sat13 Sat18Cnt

/-- **`N_X(L) ≤ N^sc_X(L)`** for every marked translation surface `X` and every `L`: a cylinder is
determined by a saddle connection on a fixed side of it, which is not longer than its circumference.
No cited theorem is used. -/
theorem MarkedSurface.N_le_Nsc (Z : MarkedSurface) (L : ℝ) : Z.N L ≤ Z.Nsc L :=
  have : Nonempty (Fin Z.m) := ⟨⟨0, Z.pos⟩⟩
  cylCount_le_sadCount Z.β L

section Stratum

variable {g m : ℕ} {κ : Fin m → ℕ} {P : StratumPt g κ} {ν : Measure P.𝔐.Stratum}

/-- the inequality of the counts at the points of the stratum -/
lemma cylN_le_sadN (P : StratumPt g κ) (Y : P.𝔐.Stratum) (L : ℝ) :
    cylN P.𝔐 Y L ≤ sadN P.𝔐 Y L :=
  have : Nonempty (Fin m) := ⟨⟨0, P.admissible.2.1⟩⟩
  cylCount_le_sadCount _ L

/-- the inequality for every measure on the stratum -/
theorem ccyl_le_csc' (ν : Measure P.𝔐.Stratum) : ccyl ν (cylN P.𝔐) ≤ csc ν :=
  ENNReal.div_le_div_right
    (lintegral_mono fun Y => ENat.toENNReal_le.2 (cylN_le_sadN P Y 1)) _

/-- **`c_cyl(μ_X) ≤ c_sc(μ_X)`** for every marked translation surface `X`.  (The hypothesis that `ν`
is `μ_X` is not needed: `ccyl_le_csc'`.) -/
theorem ccyl_le_csc (_hν : IsMuX P ν) : ccyl ν (cylN P.𝔐) ≤ csc ν := ccyl_le_csc' ν

/-- if the constants agree, then almost every surface has equal counts for all rational lengths -/
lemma ae_counts_eq (hν : IsMuX P ν) (h : ccyl ν (cylN P.𝔐) = csc ν) :
    ∀ᵐ Y ∂ν, ∀ L : ℚ, 0 < L → cylN P.𝔐 Y L = sadN P.𝔐 Y L := by
  have hc := hν.theorem_1_3
  have hs := hν.saddles
  refine ae_all_iff.2 fun L => ?_
  by_cases hL : 0 < L
  · have hL' : (0 : ℝ) < L := by exact_mod_cast hL
    have h1 := hc.mean L hL'
    have h2 := hs.mean L hL'
    have h3 := ae_eq_of_ae_le_of_lintegral_le
      (Eventually.of_forall fun Y => ENat.toENNReal_le.2 (cylN_le_sadN P Y L))
      (by rw [h1]; exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hc.lt_top.ne)
      (measurable_sadN P L).aemeasurable (by rw [h1, h2, h])
    filter_upwards [h3] with Y hY _ using ENat.toENNReal_inj.1 hY
  · exact Eventually.of_forall fun Y h => absurd h hL

/-- **`c_cyl(μ_X) = c_sc(μ_X)` if and only if `X` is a torus with one marked point** (that is, `X`
has one marked point, and it is regular).

`κ` is the list of the orders of the marked points of `X`, `P` is any point of a level cover of the
stratum of `κ`, and `ν = μ_X`.  If the constants agree, then by the mean formulas of Theorems 1.3
and 1.6 and the inequality `N_Y(L) ≤ N^sc_Y(L)` almost every surface `Y` of the orbit closure has
equal counts for all `L`, and `torus_of_counts` applies to one such `Y`, which has the same `κ`.
The converse is Remark 1.7. -/
theorem ccyl_eq_csc_iff (hν : IsMuX P ν) : ccyl ν (cylN P.𝔐) = csc ν ↔ IsTorusOne κ := by
  refine ⟨fun h => ?_, fun ht => (hν.ccyl_torus ht).trans (hν.csc_torus ht).symm⟩
  have i1 := hν.isProbabilityMeasure
  have : Nonempty (Fin m) := ⟨⟨0, P.admissible.2.1⟩⟩
  obtain ⟨Y, hY⟩ := (ae_counts_eq hν h).exists
  obtain ⟨d⟩ := nonempty_saddle P.𝔐 (rep P.𝔐 Y : P.X)
  exact torus_of_counts P.𝔐.spec.1 _ d hY

/-- the strict inequality for all other surfaces -/
theorem ccyl_lt_csc (hν : IsMuX P ν) (ht : ¬ IsTorusOne κ) : ccyl ν (cylN P.𝔐) < csc ν :=
  lt_of_le_of_ne (ccyl_le_csc hν) fun h => ht ((ccyl_eq_csc_iff hν).1 h)

end Stratum

/-! ### Rational billiards -/

/-- **`lim D_Q(R)/N_Q(R) = c_sc(μ_{X_Q})/c_cyl(μ_{X_Q}) > 1` for every rational polygonal domain
`Q`**, and `c_cyl(μ_{X_Q}) < c_sc(μ_{X_Q})`.  `D_Q(R)` is the number of generalized diagonals of
length at most `R` (Theorem 1.6), `N_Q(R)` the number of families of periodic trajectories of
length at most `R` (Theorem 1.4).  Holes and slits are allowed.  `X_Q` has at least two marked
points (`two_le_xqN`), so it is not a torus with one marked point. -/
theorem ccyl_lt_csc_table {Q : Table} (hQ : Q.IsPolygonalDomain) (hr : Q.IsRational) {g : ℕ}
    {P : StratumPt g (surfQ hQ hr).κ} {ν : Measure P.𝔐.Stratum} (hP : P.IsPt (surfQ hQ hr))
    (hν : IsMuX P ν) :
    ccyl ν (cylN P.𝔐) < csc ν ∧
    1 < (csc ν).toReal / (ccyl ν (cylN P.𝔐)).toReal ∧
    Tendsto (fun R : ℝ => ((Q.diagonalCount R).toNat : ℝ) / (Q.N R : ℝ)) atTop
      (𝓝 ((csc ν).toReal / (ccyl ν (cylN P.𝔐)).toReal)) := by
  have hlt : ccyl ν (cylN P.𝔐) < csc ν := ccyl_lt_csc hν fun ht => by
    have h1 : 2 ≤ (surfQ hQ hr).m := two_le_xqN hQ hr
    have h2 := ht.1
    omega
  have hc := hν.theorem_1_3
  have hs := hν.saddles
  have h0 : 0 < (ccyl ν (cylN P.𝔐)).toReal := ENNReal.toReal_pos hc.pos.ne' hc.lt_top.ne
  refine ⟨hlt, ?_, ?_⟩
  · rw [one_lt_div h0]
    exact (ENNReal.toReal_lt_toReal hc.lt_top.ne hs.lt_top.ne).2 hlt
  · obtain ⟨-, h1, h2⟩ := theorem_1_4_table hQ hr hP hν
    obtain ⟨h3, h4⟩ := generalized_diagonals hQ hr hP hν
    have h5 := h4.div h2 h1.ne'
    have hA := unitArea_pos hQ hr
    have hG : (Q.groupOrder : ℝ) ≠ 0 := fun h => by
      rw [h, zero_mul] at hA; exact lt_irrefl _ hA
    have hQA := (area_pos hQ).ne'
    have hπ := Real.pi_ne_zero
    have e : DQ Q (csc ν) / CQ Q (ccyl ν (cylN P.𝔐)) =
        (csc ν).toReal / (ccyl ν (cylN P.𝔐)).toReal := by
      rw [DQ, CQ]; field_simp
    rw [← e]
    refine h5.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with R hR
    exact div_div_div_cancel_right₀ (pow_ne_zero 2 hR.ne') _ _

/-! ### Tori marked at the points of finite order -/

section Torsion

variable {Z : MarkedSurface} {g n : ℕ} {k : SL(2, ℝ)} {T : ℂ → Z.T₀} {P : StratumPt g Z.κ}
  {ν : Measure P.𝔐.Stratum}

/-- **the constant `c_cyl` of a torus marked at its points of order dividing `n` is `3n/π²`**.  The
lattice, of covolume one, is spanned by the columns of `k`.  The companion for saddle connections is
`csc_torsion`. -/
theorem ccyl_torsion (hZ : IsTorusN Z.β (Sat18Cnt.col k 0) (Sat18Cnt.col k 1) T n)
    (hP : P.IsPt Z) (hν : IsMuX P ν) :
    ccyl ν (cylN P.𝔐) = ENNReal.ofReal (3 * n / π ^ 2) := by
  have : NeZero n := ⟨hZ.hn⟩
  have a1 := hν.theorem_1_3.lt_top
  have a2 := (asymptotic_surface hP hν).2
  obtain ⟨ν', -, -, h3, h4⟩ := theorem_1_3_torsion n
  have h5 := (h3 k).asymptotic
  have h6 : ∀ L, torCylN n (k : Haar.Lat) L = Z.N L := fun L => by
    rw [torCylN_coe, MarkedSurface.N, hZ.cylCount_congr (isTorusN_torTSN k hZ.hn)]
  simp only [h6, h4] at h5
  have h7 := mul_left_cancel₀ Real.pi_ne_zero (tendsto_nhds_unique a2 h5)
  exact (ENNReal.toReal_eq_toReal_iff' a1.ne ENNReal.ofReal_ne_top).1 h7

/-- **the quotient of the two constants is `n³`** for the torus marked at its points of order
dividing `n` -/
theorem csc_eq_cube_mul_ccyl (hZ : IsTorusN Z.β (Sat18Cnt.col k 0) (Sat18Cnt.col k 1) T n)
    (hP : P.IsPt Z) (hν : IsMuX P ν) :
    csc ν = (n : ℝ≥0∞) ^ 3 * ccyl ν (cylN P.𝔐) ∧
      (csc ν).toReal / (ccyl ν (cylN P.𝔐)).toReal = (n : ℝ) ^ 3 := by
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast hZ.hn
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hπ := Real.pi_ne_zero
  rw [csc_torsion hZ hP hν, ccyl_torsion hZ hP hν]
  constructor
  · rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_pow hn0, ← ENNReal.ofReal_mul (by positivity)]
    congr 1; ring
  · rw [ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity)]
    field_simp

end Torsion

end Sat19
end RationalBilliards
