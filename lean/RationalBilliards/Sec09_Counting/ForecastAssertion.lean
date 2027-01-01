/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec09_Counting.DiscreteStageOrdered

/-!
# The assertion of Lemma 8.8 and its reading on the constructed patches

* `Setting.TestsOK`: the tests (eq:tests), (eq:rowtest);
* `Setting.Forecast`: the assertion of Lemma 8.8 for a plaque atlas;
* `loss_split`, `forecast_core`: the averaged loss of the constructed patches in these terms.

No `sorry`, no axiom.
-/

open MeasureTheory Filter Topology Set Matrix ProbabilityTheory
open scoped ENNReal NNReal MatrixGroups

namespace RationalBilliards
namespace Sat22

open DiscreteBuilder21 PatchCharts DiscreteLoss

/-- **the loss of the patch experiments**: the mass retained in no patch and the failure masses of
the experiments add up to at most the integral of `1 - s`, `s` the success density -/
theorem loss_split {X Msg Pt : Type} [MeasurableSpace X] [MeasurableSpace Pt] {W : ℕ → X → ℝ}
    {Bst : ℝ} {Hs : ℕ → Set X} {msg : ℕ → ℕ → X → Msg} {lab : X → Measure X} {p : ℕ} {Y : Type}
    [MeasurableSpace Y] (M : PatchMsg (Pt := Pt) W Bst Hs msg lab p Y) (hW : ∀ i, Measurable (W i))
    (ρ : Measure X) [IsFiniteMeasure ρ] {G : ℕ → ℕ → Set X} (hG : ∀ N j, MeasurableSet (G N j))
    {SucT : ℕ → ℕ → Set (X × Pt)} (hSucT : ∀ N j, MeasurableSet (SucT N j)) {Bad : Set Y}
    (hBad : MeasurableSet Bad) (N j : ℕ) (hv : ∀ i, Measurable (M.v i N j)) :
    ∫⁻ ω, ENNReal.ofReal (1 - ∑ i, selInd (M.A j) (G N j) i ω) ∂ρ +
      ∑ i, experiment ρ (selInd (M.A j) (G N j) i) (M.v i N j) (hv i) (M.κp i N j) (SucT N j)ᶜ ≤
        ∫⁻ ω, ENNReal.ofReal (1 - M.sP G SucT Bad N j ω) ∂ρ := by
  have hu : ∀ i, Measurable (selInd (M.A j) (G N j) i) := fun i =>
    measurable_selInd (M.measurableSet_A j) (hG N j) i
  have hq : ∀ i, Measurable (M.qP SucT Bad i N j) := fun i => M.measurable_qP hW hSucT hBad i N j
  have h1 : ∀ i, experiment ρ (selInd (M.A j) (G N j) i) (M.v i N j) (hv i) (M.κp i N j)
      (SucT N j)ᶜ ≤ ∫⁻ ω, ENNReal.ofReal (selInd (M.A j) (G N j) i ω *
        (1 - M.qP SucT Bad i N j ω)) ∂ρ := by
    intro i
    rw [experiment_apply ρ (hu i) _ (hv i) _ (hSucT N j).compl]
    refine lintegral_mono fun ω => ?_
    rw [ENNReal.ofReal_mul (selInd_mem_Icc _ _ i ω).1]
    gcongr
    have hSm : MeasurableSet (Prod.mk ω ⁻¹' M.SucP SucT Bad i N j) :=
      measurable_prodMk_left ((hSucT N j).inter ((M.hΦp i N j) hBad).compl)
    have h2 : ENNReal.ofReal (1 - M.qP SucT Bad i N j ω) =
        (M.κp i N j) (M.v i N j ω) (Prod.mk ω ⁻¹' M.SucP SucT Bad i N j)ᶜ := by
      rw [prob_compl_eq_one_sub hSm, PatchMsg.qP, ENNReal.ofReal_sub _ ENNReal.toReal_nonneg,
        ENNReal.ofReal_one, ENNReal.ofReal_toReal
          (ne_top_of_le_ne_top ENNReal.one_ne_top prob_le_one)]
    rw [h2]
    exact measure_mono fun a ha h => ha h.1
  calc _ ≤ ∫⁻ ω, ENNReal.ofReal (1 - ∑ i, selInd (M.A j) (G N j) i ω) ∂ρ +
        ∑ i, ∫⁻ ω, ENNReal.ofReal (selInd (M.A j) (G N j) i ω *
          (1 - M.qP SucT Bad i N j ω)) ∂ρ :=
        add_le_add le_rfl (Finset.sum_le_sum fun i _ => h1 i)
    _ = ∫⁻ ω, (ENNReal.ofReal (1 - ∑ i, selInd (M.A j) (G N j) i ω) +
        ∑ i, ENNReal.ofReal (selInd (M.A j) (G N j) i ω * (1 - M.qP SucT Bad i N j ω))) ∂ρ := by
        rw [lintegral_add_left, lintegral_finsetSum]
        · exact fun i _ => ENNReal.measurable_ofReal.comp ((hu i).mul (measurable_const.sub (hq i)))
        · exact ENNReal.measurable_ofReal.comp (measurable_const.sub
            (Finset.measurable_sum (s := Finset.univ)
              (f := fun i ω => selInd (M.A j) (G N j) i ω) fun i _ => hu i))
    _ = _ := by
        refine lintegral_congr fun ω => ?_
        have h3 : ∀ i, 0 ≤ selInd (M.A j) (G N j) i ω * (1 - M.qP SucT Bad i N j ω) := fun i =>
          mul_nonneg (selInd_mem_Icc _ _ i ω).1 (by linarith [(M.qP_mem SucT Bad i N j ω).2])
        rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => h3 i, ← ENNReal.ofReal_add
          (by linarith [sum_selInd_le_one (M.A j) (G N j) ω]) (Finset.sum_nonneg fun i _ => h3 i)]
        congr 1
        rw [PatchMsg.sP]
        simp only [mul_sub, mul_one, Finset.sum_sub_distrib]
        ring

end Sat22

namespace Sat21

open Dynamics Moduli Sat19 Sec13 Thm18 Thm18.Cover Thm18.Cover.FlatBundle Top10 Sat22
  Sat10Inc StageCodingV3 StratumCharts GeomAtlas StratumDisc2 Sat14Com Sat8Depth StageChartsV2
  StratumSkel StratumDisc PatchCharts DiscreteBuilder21 DiscreteBuilder24 Sat15Disc Sat15Com
  ChartRestStage Sat14Disc DiscreteBuilder22 StageTestsV4 Sat10Len

namespace Setting

variable {g m : ℕ} {κ : Fin m → ℕ} {S : Setting g κ} {ν : Measure (unitAreaLocus S.P.A)}

section Tests

variable {lab : unitAreaLocus S.P.A → Measure (unitAreaLocus S.P.A)}
  {Wst : Measure (unitAreaLocus S.P.A) → S.I.G.Cmp → Submodule ℝ (Fin (S.I.G.V.dV - 1) → ℝ)} {p : ℕ}

/-- (D) **the desired tests (eq:tests) and (eq:rowtest)** (tex 3318–3345) at the source `Y` and the
partner label `a'`, with the widths `c, c_r`, the tolerance `τ`, `D_j = e^{-W_j(Y)}`, `d = e^{-j}`:
in the frame `F = labFrame a` of the source plane `D` and with the graph increment `H + Δ` of `D'`
over `D` along `𝒩_a ⊕ Q'` (`gIncL`), `H` its absolute part and `Δ` its relative part,

* `H mod P` is within `τ c D_j` of a map `x ↦ Ω(x, y) v` with `v` on the line `G^⊥/P`, spanned by
  `J l`, `l = ln a` the unit vector of `F_j ∩ G_j^⊥` (`CgL`): such maps are those that kill
  `P ∩ (πy)^⊥`;
* if `Q ≠ 0`, `Δ` is within `τ c_r d` of a map `x ↦ Ω(x, y) v`, i.e. one that kills `D ∩ y^⊥`;
* at `k = 2n` (`top`), `dist(y', ℝy + S) ≤ τ`.

`B` bounds the vectors `v` and the coefficients of the approximant in `ℝy + S`. -/
def TestsOK (At : AtlasData S.I.G lab Wst p) (W : ℕ → unitAreaLocus S.P.A → ℝ)
    (ln : ℕ × (atlT At).𝒜 → Fin S.I.G.V.N → ℝ) (Qne top : Prop) (c cr τ B : ℝ) (j : ℕ)
    (Y : unitAreaLocus S.P.A) (a' : ℕ × (atlT At).𝒜) : Prop :=
  let a := (PlaqueAtlasT.earlyPt (atlT At) j Y).1
  let F := labFrame S.I.G (atlT At) a
  let y := labRow S.I.G (atlT At) a
  let M := Sat10Len.gIncL S.I.G (atlT At) a a'
  NearRank1 (ΩL S.I.G) B (τ * c * Real.exp (-W j Y)) F y (absProj S.I.G * M)
      (Sat10Len.CgL S.I.G.V (ln a)) ∧
    (Qne → NearRank1 (ΩL S.I.G) B (τ * cr * Real.exp (-(j : ℝ))) F y
      ((1 - absProj S.I.G) * M) (1 : Matrix (Fin S.I.G.V.dV) (Fin S.I.G.V.dV) ℝ)) ∧
    (top → RowOK S.I.G.V.absP B τ F y (labRow S.I.G (atlT At) a'))

/-- (D) `ln a` is, at almost every source with a visit at time `-j`, the unit vector of the line
`F_j ∩ G_j^⊥`, `F_j = F_{r+1}`, `G_j = F_r` at `a_{-j} Y`, in the flat coordinates of `B` at the
marked lift of `a_{-j} Y` -/
def IsLine (D : S.StageData ν) (ρ : Measure (unitAreaLocus S.P.A)) {r : ℕ} (hr : r + 1 ≤ S.dimB)
    (At : AtlasData S.I.G lab Wst p) (ln : ℕ × (atlT At).𝒜 → Fin S.I.G.V.N → ℝ) : Prop :=
  ∀ᵐ Y ∂ρ, ∀ j : ℕ, let l := ln (PlaqueAtlasT.earlyPt (atlT At) j Y).1
    l ⬝ᵥ l = 1 ∧ ∃ Gp : Submodule ℝ (Fin S.I.G.V.N → ℝ), (∀ u ∈ Gp, l ⬝ᵥ u = 0) ∧
      FlatPlaneAt S.FI (D.Fl r (Nat.le_of_succ_le hr) (τB S.FI (SL2.aSL (-(j : ℝ)) • Y))).1
        (S.I.G.sec (SL2.aSL (-(j : ℝ)) • Y)) Gp ∧
      FlatPlaneAt S.FI (D.Fl (r + 1) hr (τB S.FI (SL2.aSL (-(j : ℝ)) • Y))).1
        (S.I.G.sec (SL2.aSL (-(j : ℝ)) • Y)) (Gp ⊔ Submodule.span ℝ {l})

/-- (D) **the assertion of Lemma 8.8** at a stage for the plaque atlas `At` and the terminal law
`ρ`; `q`: "`Q ≠ 0`", `top`: "`k = 2n`".  For every loss `ε > 0` there are

* the depths `W_j` (with bounded error from `-log D_j` in Hodge norms over compact sets) and the
  unit vectors `ln` of the lines `F_j ∩ G_j^⊥`;
* the coarse patches: finitely many sets `Ap i` of cubes of side `L/(n+1)` and the patch indices
  `pix`, `pt` of the labels ("the common patch indices", tex 2898; `pix` may depend on `j`); the
  number `Bst > 0` of the matching integer (8.4) and a number `cw > 0`, the bound of the admissible
  widths,

such that for all widths `0 < c, c_r ≤ cw` and **every** tolerance `τ > 0` there are the experiments
(8.2) `E i` on the patches with these widths (`PartnerExp.IsOn`), a bound `B` and retained densities
`u i N j` on the hits of the patches, of sum at most one, for which, for all large `N`,

`∑_{j ≤ N} ( ∫ (1 - ∑ᵢ uᵢ) dρ + ∑ᵢ mass of the pairs of the experiment i that fail a test ) ≤ ε N`:

the tests hold outside averaged loss `ε`, the sources that are not retained included.

**What is chosen after `τ`**: "The coarse patches can be chosen before `τ`" (tex 3344).  The depths,
the lines, the patches, both patch indices and `Bst` are chosen before the widths and `τ`, so the
matching bins are determined before `τ` (`PartnerExp.ψ_of_isOn`): no index can record the row or the
plane at a scale that depends on `τ`.  After `τ` come only the regions of the experiments, which are
fixed up to null sets by the patch (the experiment as a measure does not depend on them,
`PartnerExp.exper_eq_of_isOn`), the retained densities `u`, functions of the source alone, whose
defect is part of the loss, and `B`, which only restricts the approximants. -/
def Forecast (D : S.StageData ν) (ρ : Measure (unitAreaLocus S.P.A)) [IsFiniteMeasure ρ]
    {r : ℕ} (hr : r + 1 ≤ S.dimB) (At : AtlasData S.I.G lab Wst p) (q : Bool) (top : Prop) : Prop :=
  ∀ ε : ℝ, 0 < ε →
  ∃ (W : ℕ → unitAreaLocus S.P.A → ℝ) (hW : ∀ j, Measurable (W j))
    (ln : ℕ × (atlT At).𝒜 → Fin S.I.G.V.N → ℝ),
    (∀ C₀ : Set (unitAreaLocus S.P.A), IsCompact C₀ → ∃ c : ℝ, ∀ᵐ Y ∂ρ, ∀ j : ℕ, 1 ≤ j →
      SL2.aSL (-(j : ℝ)) • Y ∈ C₀ → |W j Y - D.hodgeDepth hr j Y| ≤ c) ∧
    IsLine D ρ hr At ln ∧
  ∃ (Bst : ℝ) (Kp n : ℕ) (Ap : Fin Kp → Set (Code S.I.G)) (pix : ℕ × (atlT At).𝒜 → ℕ)
    (pt : Code S.I.G → ℕ) (cw : ℝ), 0 < Bst ∧ 0 < cw ∧
  ∀ c cr : ℝ, 0 < c → 0 < cr → c ≤ cw → cr ≤ cw → ∀ τ : ℝ, 0 < τ →
  ∃ (E : Fin Kp → PartnerExp At q ρ) (B : ℝ) (u : Fin Kp → ℕ → ℕ → unitAreaLocus S.P.A → ℝ),
    (∀ i, (E i).IsOn n (Ap i) pix pt c cr) ∧
    (∀ i N j, Measurable (u i N j) ∧ ∀ Y, 0 ≤ u i N j Y ∧ (Y ∉ (E i).hit j → u i N j Y = 0)) ∧
    (∀ N j Y, ∑ i, u i N j Y ≤ 1) ∧
    ∀ᶠ N : ℕ in atTop, ∑ j ∈ Finset.Icc 1 N,
      (∫⁻ Y, ENNReal.ofReal (1 - ∑ i, u i N j Y) ∂ρ +
        ∑ i, (E i).exper Bst hW N j (u i N j)
          {w | ¬ TestsOK At W ln (q = true) top c cr τ B j w.1 w.2}) ≤ N * ENNReal.ofReal ε

end Tests

end Setting

end Sat21
end RationalBilliards
