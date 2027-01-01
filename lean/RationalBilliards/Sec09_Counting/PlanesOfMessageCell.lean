/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec08_Matching.GlobalCharts
import RationalBilliards.Sec09_Counting.DiscreteRowFrames

/-!
# The planes of one message cell at late visits

Paper, tex 2848 ("finite patches for the Grassmannians"), 2877 (plane cells of side `c e^{-m}`),
3778–3800 ("All `D_i` are within the mesh of the cell"), 4068 ("the starting index").

The bound `Rb` of the second rows is a parameter (`Sat12Disc.exists_rowBd`).

That candidates with one message have their planes within `c_l ρ_b e^{-4h}` is
a consequence of

* the coordinates `pc, gc` of the message code (the absolute plane and the graph of the full plane
over
  it) are Lipschitz coordinates of the plaque planes in each patch of the Grassmannian
  (`Sat12Disc.PlaneCode.hF`, G; it is the argument `hpc` of `PlaneLowC.toPlaneLow`), and
* the depth is large at the retained late visits, `W_j ≥ W_late`: the cell of side `c e^{-m}` with
  `W_j - m < 2` and the graph cell of side `c_r e^{-j}` are then small (`PlaneLowC.hnum`, C).

The depth tends to infinity almost surely, so the first visit can be taken so large
that this holds outside a set of small mass; the constants are fixed before the growth levels.
-/

open MeasureTheory Set Filter Matrix
open scoped ENNReal MatrixGroups Topology

namespace RationalBilliards
namespace Sat12Disc

open Dynamics Moduli Thm18 Thm18.StratumInputs StratumCharts StageChartsV2 StageCodingV3
  StageIncV3 StageTestsV4 StageGoodBlocks StageDiscV7 DiscreteAssembly StratumDisc RelPrefix58
  ChartRestStage Sat11Row

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)}
  (G : Cover (g := g) (κ := κ) μ) {Wf : G.Cmp → Submodule ℝ (Fin (G.V.dV - 1) → ℝ)} {p : ℕ}
  (P : PlaqueAtlas G Wf p) {K : DiscreteConstants} (hd : K.d = G.V.dV)

/-- two vectors in one cell of side `s` differ by at most `s` in each coordinate -/
lemma abs_sub_le_of_cellZ {r : ℕ} {s : ℝ} (hs : 0 < s) {v v' : Fin r → ℝ}
    (h : cellZ s v = cellZ s v') (k : Fin r) : |v k - v' k| ≤ s := by
  have h1 : ⌊v k / s⌋ = ⌊v' k / s⌋ := congrFun h k
  have h2 := Int.abs_sub_lt_one_of_floor_eq_floor h1
  rw [← sub_div, abs_div, abs_of_pos hs, div_lt_one hs] at h2
  exact h2.le

/-- **Data for the plane frames at `k < 2n`** (`Sat11Row.PlaneLow` without `hgap`), at the
candidates `Good`; `C` the message code, `Wl` the lower bound of the depth at the visits `j ≥ jl`
-/
structure PlaneLowC (h : ℕ) (Good : ℕ → ℕ → unitAreaLocus A → Prop) (C : CodeIn P) (Wl : ℝ)
    (jl : ℕ) (Rb Lp κQ : ℝ) where
  cl : ℝ
  /-- (C) -/
  hcl0 : 0 ≤ cl
  /-- (C) `W_late` and the first late visit large, chosen after `h` ("the starting index can depend
  on
  the widths", tex 4068) -/
  hnum : Lp * (C.c * Real.exp (2 - Wl) + κQ * (C.cr * Real.exp (-(jl : ℝ)))) ≤
    cl * K.ρb * Real.exp (-(4 * h))
  /-- (C) order of the constants -/
  hcl : cl * Rb < K.C₀
  /-- (C) `h` large -/
  hh : 2 * (max 1 K.C) ^ 2 * cl * K.ρb * Real.exp (-(2 * h)) ≤ 1

variable {G P hd}
variable {h : ℕ} {Good : ℕ → ℕ → unitAreaLocus A → Prop} {C : CodeIn P} {Wl : ℝ}
  {jl : ℕ} {Rb Lp κQ : ℝ}

/-- **the planes of one message cell are close at late visits** (tex 3778–3800): `PlaneLow` from the
Lipschitz coordinates and the late depth.  `hmsg`: what the message determines (a matching integer
`n`
with `W_j - n < 2`, the patch and the plane and graph cells at `n`, `j`) -/
def PlaneLowC.toPlaneLow (F : PlaneLowC (K := K) G P h Good C Wl jl Rb Lp κQ) {Mg : Type}
    (msg : ℕ → ℕ → unitAreaLocus A → Mg)
    (hLp : 0 ≤ Lp) (hκQ : 0 ≤ κQ)
    (hpc : ∀ N j ω ω', Good N j ω → Good N j ω' →
      C.pidx (PlaqueAtlasT.earlyPt P j ω).1 = C.pidx (PlaqueAtlasT.earlyPt P j ω').1 →
      ∀ s s' : ℝ, 0 ≤ s → 0 ≤ s' →
      (∀ k, |C.pc (PlaqueAtlasT.earlyPt P j ω).1 k - C.pc (PlaqueAtlasT.earlyPt P j ω').1 k| ≤ s) →
      (∀ k, |C.gc (PlaqueAtlasT.earlyPt P j ω).1 k - C.gc (PlaqueAtlasT.earlyPt P j ω').1 k| ≤ s') →
      ∀ v ∈ EplS G P hd N j ω', distTo (EplS G P hd N j ω) v ≤ Lp * (s + κQ * s') * eucl v)
    (hy : ∀ N j ω, Good N j ω → eucl (labRow G P (PlaqueAtlasT.earlyPt P j ω).1) ≤ Rb)
    (hj : ∀ N j ω, Good N j ω → jl ≤ j)
    (hyD : ∀ N j ω, Good N j ω → ∃ c, labRow G P (PlaqueAtlasT.earlyPt P j ω).1 =
      labFrame G P (PlaqueAtlasT.earlyPt P j ω).1 *ᵥ c)
    (hmsg : ∀ N j ω ω', Good N j ω → Good N j ω' → msg N j ω = msg N j ω' →
      C.pidx (PlaqueAtlasT.earlyPt P j ω).1 = C.pidx (PlaqueAtlasT.earlyPt P j ω').1 ∧
      cellZ (C.cr * Real.exp (-(j : ℝ))) (C.gc (PlaqueAtlasT.earlyPt P j ω).1) =
        cellZ (C.cr * Real.exp (-(j : ℝ))) (C.gc (PlaqueAtlasT.earlyPt P j ω').1) ∧
      ∃ n : ℤ, Wl - n < 2 ∧ cellZ (C.c * Real.exp (-(n : ℝ))) (C.pc (PlaqueAtlasT.earlyPt P j ω).1)
          =
        cellZ (C.c * Real.exp (-(n : ℝ))) (C.pc (PlaqueAtlasT.earlyPt P j ω').1)) :
    PlaneLow G P hd h Good msg where
  cl := F.cl
  Rb := Rb
  hcl0 := F.hcl0
  hyD := hyD
  hy := hy
  hgap := fun N j ω ω' hG hG' hm v hv => by
    obtain ⟨h1, h0, n, h2, h3⟩ := hmsg N j ω ω' hG hG' hm
    have hs : 0 < C.c * Real.exp (-(n : ℝ)) := mul_pos C.hc (Real.exp_pos _)
    have hs' : 0 < C.cr * Real.exp (-(j : ℝ)) := mul_pos C.hcr (Real.exp_pos _)
    have e1 : C.c * Real.exp (-(n : ℝ)) ≤ C.c * Real.exp (2 - Wl) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) C.hc.le
    have e2 : C.cr * Real.exp (-(j : ℝ)) ≤ C.cr * Real.exp (-(jl : ℝ)) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg (by exact_mod_cast hj N j ω hG)))
        C.hcr.le
    refine (hpc N j ω' ω hG' hG h1.symm _ _ hs.le hs'.le (abs_sub_le_of_cellZ hs h3.symm)
      (abs_sub_le_of_cellZ hs' h0.symm) v hv).trans ?_
    refine mul_le_mul_of_nonneg_right (le_trans ?_ F.hnum) (eucl_nonneg _)
    exact mul_le_mul_of_nonneg_left (add_le_add e1 (mul_le_mul_of_nonneg_left e2 hκQ)) hLp
  hcl := F.hcl
  hh := F.hh

end Sat12Disc
end RationalBilliards
