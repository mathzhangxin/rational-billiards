/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec11_Relative.RelativePatches
import RationalBilliards.Statements.Sec10_Lemma102
import RationalBilliards.Statements.Sec05_Lemmas55_58_Sec11_Estimate

/-!
# Lemma 11.6 (Relative forecast) for the points of a stratum

* `Setting.RelExp`: the experiment on one patch (tex 4783–4785, 8.2);
* `Setting.RelTestsOK`: the forecasts (11.6);
* `Setting.RelTail`: the assertion of Lemma 11.6 for one atlas, one width and one loss.

No `sorry`, no axiom of its own.
-/

open MeasureTheory Filter Topology Set Matrix ProbabilityTheory
open scoped ENNReal NNReal MatrixGroups

namespace RationalBilliards
namespace Sat21

open Dynamics Moduli Sat19 Sec13 Thm18 Thm18.StratumInputs Thm18.Cover Thm18.Cover.FlatBundle Top10
  Sat22 Sat10Inc StageCodingV3 StratumCharts GeomAtlas StratumDisc2 Sat14Com Sat8Depth
  StageChartsV2 StratumSkel StratumDisc PatchCharts Sat15Com ChartRestStage DiscreteBuilder24
  DiscreteBuilder21 StageRelV6 StageGoodBlocks StageDiscV7 StageGraphObjs StageTestsV4
  RelForecastTests DiscreteLoss PlaqueLabel StageIncV3

namespace Setting

variable {g m : ℕ} {κ : Fin m → ℕ} {S : Setting g κ} {ν : Measure (unitAreaLocus S.P.A)}

section Exp

variable {lab : unitAreaLocus S.P.A → Measure (unitAreaLocus S.P.A)}
  {Wst : Measure (unitAreaLocus S.P.A) → S.I.G.Cmp → Submodule ℝ (Fin (S.I.G.V.dV - 1) → ℝ)} {p : ℕ}

/-- (D) **the experiment of Section 11 on one patch** (tex 4783–4785: "At a fixed exact label and
fixed patches, resample from the outer plaque measure in the same cell of `D` of side `cd`, with no
random depth") for the plaque atlas `At` and the terminal law `ρ`:

* `Ap`: the labels of the cubes of the patch, the entire closed cubes inside the chart (`hfull`);
* `pix`: the common patch index (tex 2898), with finitely many values; `c`: the width;
* `Hc j`: the hit region at time `-j`: up to a null set of sources it consists of the earlier points
  whose cube label is in `Ap` (`hit_iff`).

The matching bins, the kernel and the experiment are defined from these data below. -/
structure RelExp (At : AtlasData S.I.G lab Wst p) (ρ : Measure (unitAreaLocus S.P.A)) where
  Ap : Set (Code S.I.G)
  hAp : MeasurableSet Ap
  hfull : Ap ⊆ (cubeReadD At).full
  LC : LabelCode (unitAreaLocus S.P.A)
  pix : Code S.I.G → ℕ
  hpix : Measurable pix
  Npix : ℕ
  hNpix : ∀ a, pix a < Npix
  c : ℝ
  hc : 0 < c
  r' : ℕ
  hr' : r' = S.I.G.V.dV * S.I.G.V.dV
  hpr : Measurable fun a : ℕ × (atlT At).𝒜 =>
    projCoord hr' (planeOf S.I.G (atlT At) rfl a)
  Hc : ℕ → Set ((ℕ × (atlT At).𝒜) × (Fin p → ℝ))
  hHc : ∀ j, MeasurableSet (Hc j)
  hit_iff : ∀ j, ∀ᵐ Y ∂ρ, PlaqueAtlasT.earlyPt (atlT At) j Y ∈ Hc j ↔
    (PlaqueAtlasT.earlyPt (atlT At) j Y).1.2 ∈ Ap

namespace RelExp

variable {At : AtlasData S.I.G lab Wst p} {ρ : Measure (unitAreaLocus S.P.A)} (E : RelExp At ρ)

/-- (D) **the matching bins at the visit `j`** (tex 4783–4784): the code of the ergodic label, the
patch index, and the cell of side `c e^{-j}` of the plane `D`, read by the entries of the orthogonal
projector onto it; `m` is the matching integer, which is zero in Section 11 -/
noncomputable def ψ (j : ℕ) (m : ℤ) (a : ℕ × (atlT At).𝒜) : ℝ × ℤ × ℕ :=
  (E.LC.code (lblR_of_atlas At.toLabelAtlasL a), m, Encodable.encode (Nat.pair a.1 (E.pix a.2),
    cellZ (E.c * Real.exp (-(j : ℝ))) (projCoord E.hr' (planeOf S.I.G (atlT At) rfl a))))

theorem hψ (j : ℕ) (m : ℤ) : Measurable (E.ψ j m) := by
  refine (E.LC.hcode.comp (measurable_lblR_of_atlas At.toLabelAtlasL)).prodMk
    (measurable_const.prodMk ?_)
  have h1 : Measurable fun a : ℕ × (atlT At).𝒜 => Nat.pair a.1 (E.pix a.2) :=
    (Measurable.of_discrete (f := fun q : ℕ × ℕ => Nat.pair q.1 q.2)).comp
      (measurable_fst.prodMk (E.hpix.comp measurable_snd))
  exact (Measurable.of_discrete (f := fun q : ℕ × (Fin E.r' → ℤ) => Encodable.encode q)).comp
    (h1.prodMk (measurable_cellZ _ E.hpr))

/-- (D) the hits of the patch -/
noncomputable def hit (j : ℕ) : Set (unitAreaLocus S.P.A) :=
  patchHs (fun j => PlaqueAtlasT.earlyPt (atlT At) j) E.Hc j

/-- (D) the message of the source: the matching integer `0` and the plaque label -/
noncomputable def v (_E : RelExp At ρ) (j : ℕ) (Y : unitAreaLocus S.P.A) :
    ℤ × (ℕ × (atlT At).𝒜) := (0, (PlaqueAtlasT.earlyPt (atlT At) j Y).1)

theorem measurable_v (j : ℕ) : Measurable (E.v j) :=
  measurable_const.prodMk (measurable_fst.comp (PlaqueAtlasT.measurable_earlyPt _ j))

/-- (D) **the kernel of the experiment**: the partner label is drawn from the label measure of the
patch, conditioned on the bin of the source -/
noncomputable def K [IsFiniteMeasure ρ] (j : ℕ) :
    Kernel (ℤ × (ℕ × (atlT At).𝒜)) (ℕ × (atlT At).𝒜) :=
  expKernel (outerLaw ρ (PlaqueAtlasT.earlyPt (atlT At) j) (E.Hc j)).fst (E.ψ j) (E.hψ j)

/-- (D) **the experiment** as a measure on pairs (source, partner label): the source has the law
`u ρ`, `u` the retained density -/
noncomputable def exper [IsFiniteMeasure ρ] (j : ℕ) (u : unitAreaLocus S.P.A → ℝ) :
    Measure (unitAreaLocus S.P.A × (ℕ × (atlT At).𝒜)) :=
  experiment ρ u (E.v j) (E.measurable_v j) (E.K j)

end RelExp

/-- (D) **the forecasts (11.6)** (tex 4817–4824) at the visit `j`, for the plaque labels `a` of the
source and `a'` of the partner, `d = e^{-j}`:

* `D` the plane of `a` (the span of `coneMatK a`), `H` the graph of the plane of `a'` over it,
  `relHm = H/d`; `relPm` the projection off `D`, which is `V → V/D`; `relFv = Ω(·, y)|_D`;
  `relQnat = K ⊖ (D ∩ K)`, which is `Q = K ⊖ S`;
* for some `z ∈ Q`, `|z| ≤ C_z c`: `‖[H/d]_{V/D} - φ ⊗ [z]_{V/D}‖ ≤ τ c`, that is the first estimate
  of (11.6), divided by `d`, with `w = d z`, `‖w‖ ≤ C_z c d`;
* `|y' - y - v| ≤ τ` for some `v` in the radical of the form `Ω` on `D`, which is `Ê_n + S` (tex
  4911–4917). -/
def RelTestsOK (At : AtlasData S.I.G lab Wst p) {K : DiscreteAssembly.DiscreteConstants}
    (hd : K.d = S.I.G.V.dV) (c Cz τ : ℝ) (j : ℕ) (a a' : ℕ × (atlT At).𝒜) : Prop :=
  RelGraphTest (mCLM (relHm S.I.G (atlT At) hd j a a')) (dotCLM (relFv S.I.G (atlT At) hd a))
      (mCLM (relPm S.I.G (atlT At) hd a)) (relQnat S.I.G (atlT At) hd a) τ c Cz ∧
    ∃ v ∈ LinearMap.range (coneMatK S.I.G (atlT At) hd a).mulVecLin,
      (∀ u ∈ LinearMap.range (coneMatK S.I.G (atlT At) hd a).mulVecLin,
        v ⬝ᵥ omK S.I.G hd *ᵥ u = 0) ∧
      eucl (rowCast S.I.G hd (labRow S.I.G (atlT At) a') -
        rowCast S.I.G hd (labRow S.I.G (atlT At) a) - v) ≤ τ

/-- the forecasts depend on the constants of the stage through the dimension only -/
theorem relTestsOK_K {At : AtlasData S.I.G lab Wst p} {K : DiscreteAssembly.DiscreteConstants}
    (hd : K.d = S.I.G.V.dV) {c Cz τ : ℝ} {j : ℕ} {a a' : ℕ × (atlT At).𝒜}
    (h : RelTestsOK At hd c Cz τ j a a') : RelTestsOK At (K := S.dimK) rfl c Cz τ j a a' := by
  cases K
  dsimp only at hd
  subst hd
  exact h

/-- (D) **the assertion of Lemma 11.6** for the plaque atlas `At` and the terminal law `ρ`, at the
width `c` and the loss `ε`: there are finitely many patches with their experiments `E i` of the
width `c`, and a constant `C_z`, such that for **every** `τ > 0` there are retained densities `u i N
j` on the hits of the patches, of sum at most one, for which, for all large `N`,

`∑_{j ≤ N} ( ∫ (1 - ∑ᵢ uᵢ) dρ + ∑ᵢ mass of the pairs of the experiment i that fail a test ) ≤ ε N`:

the forecasts hold outside averaged loss `ε`, the sources that are not retained included. -/
def RelTail (At : AtlasData S.I.G lab Wst p) (ρ : Measure (unitAreaLocus S.P.A))
    [IsFiniteMeasure ρ] (c ε : ℝ) : Prop :=
  ∃ (Kp : ℕ) (E : Fin Kp → RelExp At ρ) (Cz : ℝ), (∀ i, (E i).c = c) ∧ ∀ τ : ℝ, 0 < τ →
    ∃ u : Fin Kp → ℕ → ℕ → unitAreaLocus S.P.A → ℝ,
    (∀ i N j, Measurable (u i N j) ∧ ∀ Y, 0 ≤ u i N j Y ∧ (Y ∉ (E i).hit j → u i N j Y = 0)) ∧
    (∀ N j Y, ∑ i, u i N j Y ≤ 1) ∧
    ∀ᶠ N : ℕ in atTop, ∑ j ∈ Finset.Icc 1 N,
      (∫⁻ Y, ENNReal.ofReal (1 - ∑ i, u i N j Y) ∂ρ +
        ∑ i, (E i).exper j (u i N j)
          {w | ¬ RelTestsOK At (K := S.dimK) rfl c Cz τ j
            (PlaqueAtlasT.earlyPt (atlT At) j w.1).1 w.2}) ≤ N * ENNReal.ofReal ε

/-- a set of pairs whose sources have positive density, up to a null set of sources, decides the
experiment -/
theorem experiment_le_ae {X 𝒱 Pt : Type*} [MeasurableSpace X] [MeasurableSpace 𝒱]
    [MeasurableSpace Pt] (ρ : Measure X) [SFinite ρ] {u : X → ℝ} (hu : Measurable u) {v : X → 𝒱}
    (hv : Measurable v) (κ : Kernel 𝒱 Pt) [IsSFiniteKernel κ] {F F' : Set (X × Pt)}
    (h : ∀ᵐ x ∂ρ, u x ≠ 0 → ∀ a, (x, a) ∈ F → (x, a) ∈ F') :
    experiment ρ u v hv κ F ≤ experiment ρ u v hv κ F' := by
  obtain ⟨A, hA1, hA2, hA3⟩ := exists_measurable_superset_of_null (mem_ae_iff.1 h)
  have h0 : experiment ρ u v hv κ (Prod.fst ⁻¹' A) = 0 := by
    rw [experiment_apply ρ hu v hv κ (measurable_fst hA2)]
    refine (lintegral_congr_ae ?_).trans lintegral_zero
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 hA3] with x hx
    have e : (Prod.mk x ⁻¹' (Prod.fst ⁻¹' A : Set (X × Pt))) = ∅ := by ext a; simp [hx]
    simp [e]
  calc _ ≤ experiment ρ u v hv κ (F ∩ (Prod.fst ⁻¹' A)ᶜ) +
        experiment ρ u v hv κ (Prod.fst ⁻¹' A) := by
          refine (measure_mono fun w hw => ?_).trans (measure_union_le _ _)
          by_cases h1 : w.1 ∈ A
          · exact Or.inr h1
          · exact Or.inl ⟨hw, h1⟩
    _ = experiment ρ u v hv κ (F ∩ (Prod.fst ⁻¹' A)ᶜ) := by rw [h0, add_zero]
    _ ≤ _ := experiment_le ρ hu hv κ fun w hw hw0 => by
          have h2 := not_not.1 fun h3 => hw.2 (hA1 h3)
          exact h2 hw0 w.2 hw.1

end Exp

end Setting

end Sat21
end RationalBilliards
