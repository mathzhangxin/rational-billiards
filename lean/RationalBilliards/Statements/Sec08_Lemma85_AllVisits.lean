/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Statements.Sec08_Lemma85

/-!
# Lemma 8.5 with nothing retained before the first late visit

`Setting.lemma_8_5_all_visits` (tex 3213–3224): the domination of the corrected partner for every
`N` and every `j`, with no first visit `j₀`.  In `Setting.lemma_8_5` the two assertions are for
`j ≥ j₀`.  The visits before `j₀` are finitely many, so their part of the averaged loss tends to
zero: the retained sources at these visits are taken empty, and there the domination says nothing.

No `sorry`, no axiom of its own.
-/

open MeasureTheory Filter Topology Set Matrix ProbabilityTheory
open scoped ENNReal NNReal MatrixGroups

namespace RationalBilliards
namespace Sat21

open Dynamics Moduli Sat19 Sec13 Thm18 Thm18.Cover Thm18.Cover.FlatBundle Top10 Sat22
  Sat10Inc StageCodingV3 StratumCharts GeomAtlas StratumDisc2 Sat14Com Sat8Depth StageChartsV2
  StratumSkel StratumDisc PatchCharts Sat15Disc Sat15Com Sat14Disc

namespace Setting

variable {g m : ℕ} {κ : Fin m → ℕ} {S : Setting g κ} {ν : Measure (unitAreaLocus S.P.A)}

variable {lab : unitAreaLocus S.P.A → Measure (unitAreaLocus S.P.A)}
  {Wst : Measure (unitAreaLocus S.P.A) → S.I.G.Cmp → Submodule ℝ (Fin (S.I.G.V.dV - 1) → ℝ)} {p : ℕ}

/-- (D) **the assertion of Lemma 8.5 at every visit**: that of `Domination`, for every `j` and not
only for `j ≥ j₀`.  For every loss `ε > 0` there are depths `W_j`, finitely many patches, a bound of
the widths and, at all smaller widths, experiments on the patches, retained sources `Rt j` and a
constant `C₁` such that the averaged mass of the sources that are not retained hits is at most `ε`
for all large `N`, and for **all** `N` and `j`: almost every retained pair has a genuine partner
with comparable depth, and `λ'_j ≤ C₁ (2⌈C₂⌉ + 1) 𝔪_j`, `C₂ = 2 + log 2`, for every retained
density. -/
def DominationAll (D : S.StageData ν) (ρ : Measure (unitAreaLocus S.P.A)) [IsFiniteMeasure ρ]
    {r : ℕ} (hr : r + 1 ≤ S.dimB) (At : AtlasData S.I.G lab Wst p) (q : Bool) : Prop :=
  ∀ ε : ℝ≥0∞, ε ≠ 0 →
  ∃ (W : ℕ → unitAreaLocus S.P.A → ℝ) (hW : ∀ j, Measurable (W j)),
    (∀ C₀ : Set (unitAreaLocus S.P.A), IsCompact C₀ → ∃ c : ℝ, ∀ᵐ Y ∂ρ, ∀ j : ℕ, 1 ≤ j →
      SL2.aSL (-(j : ℝ)) • Y ∈ C₀ → |W j Y - D.hodgeDepth hr j Y| ≤ c) ∧
  ∃ (Bst : ℝ) (Kp n : ℕ) (Ap : Fin Kp → Set (Code S.I.G)) (pix : ℕ × (atlT At).𝒜 → ℕ)
    (pt : Code S.I.G → ℕ) (cw : ℝ), 0 < Bst ∧ 0 < cw ∧
  ∀ c cr : ℝ, 0 < c → 0 < cr → c ≤ cw → cr ≤ cw →
  ∃ (E : Fin Kp → PartnerExp At q ρ) (Rt : ℕ → Set (unitAreaLocus S.P.A)) (C₁ : ℝ≥0),
    (∀ i, (E i).IsOn n (Ap i) pix pt c cr) ∧ (∀ j, MeasurableSet (Rt j)) ∧
    (∀ᶠ N : ℕ in atTop, ∑ j ∈ Finset.Icc 1 N, ρ (⋃ i, (E i).hit j ∩ Rt j)ᶜ ≤ N * ε) ∧
    ∀ (i : Fin Kp) (N j : ℕ),
      (∀ᵐ w ∂((E i).pairs Bst hW N j Rt), w.1 ∈ (E i).hit j ∩ Rt j ∧
        ∃ Y', PlaqueAtlasT.earlyPt (atlT At) j Y' = (E i).Φ j w ∧
          |W j w.1 - W j Y'| ≤ Real.log 2 ∧
          |(((E i).v W Bst N j w.1).1 : ℝ) - W j Y'| ≤ 2 + Real.log 2) ∧
      ∀ u : unitAreaLocus S.P.A → ℝ, Measurable u → (∀ Y, u Y ∈ Icc (0 : ℝ) 1) →
        (∀ Y, u Y ≤ ((E i).hit j ∩ Rt j).indicator 1 Y) →
          ((E i).exper Bst hW N j u).map ((E i).Φ j) ≤
            ((C₁ : ℝ≥0∞) * ((2 * ⌈(2 + Real.log 2 : ℝ)⌉₊ + 1 : ℕ) : ℝ≥0∞)) •
              ρ.map (PlaqueAtlasT.earlyPt (atlT At) j)

/-- the finitely many visits before `j₀` are put into the loss -/
theorem Domination.all {D : S.StageData ν} {ρ : Measure (unitAreaLocus S.P.A)}
    [IsProbabilityMeasure ρ] {r : ℕ} {hr : r + 1 ≤ S.dimB} {At : AtlasData S.I.G lab Wst p}
    {q : Bool} (H : Domination D ρ hr At q) : DominationAll D ρ hr At q := by
  classical
  intro ε hε
  have hm0 : min ε 1 ≠ 0 := (lt_min (pos_iff_ne_zero.2 hε) one_pos).ne'
  have hmt : min ε 1 ≠ ⊤ := ((min_le_right _ _).trans_lt ENNReal.one_lt_top).ne
  have he0 : min ε 1 / 2 ≠ 0 := (ENNReal.half_pos hm0).ne'
  have het : min ε 1 / 2 ≠ ⊤ := (ENNReal.half_lt_self hm0 hmt).ne_top
  obtain ⟨W, hW, hWc, Bst, Kp, n, Ap, pix, pt, cw, hB, hcw, H⟩ := H _ he0
  refine ⟨W, hW, hWc, Bst, Kp, n, Ap, pix, pt, cw, hB, hcw, fun c cr hc hcr h1 h2 => ?_⟩
  obtain ⟨E, Rt, j₀, C₁, hE, hRt, hloss, H⟩ := H c cr hc hcr h1 h2
  obtain ⟨R, hR1, hR0⟩ : ∃ R : ℕ → Set (unitAreaLocus S.P.A),
      (∀ j, j₀ ≤ j → R j = Rt j) ∧ ∀ j, ¬ j₀ ≤ j → R j = ∅ :=
    ⟨fun j => if j₀ ≤ j then Rt j else ∅, fun j h => ite_eq_left h, fun j h => ite_eq_right h⟩
  refine ⟨E, R, C₁, hE, fun j => ?_, ?_, fun i N j => ?_⟩
  · by_cases h : j₀ ≤ j
    · rw [hR1 j h]; exact hRt j
    · rw [hR0 j h]; exact MeasurableSet.empty
  · -- `j₀ ≤ N (ε / 2)` for large `N`
    have hbig : ∀ᶠ N : ℕ in atTop, (j₀ : ℝ≥0∞) ≤ N * (min ε 1 / 2) := by
      obtain ⟨N₀, hN₀⟩ := ENNReal.exists_nat_gt (ENNReal.div_ne_top (ENNReal.natCast_ne_top j₀) he0)
      filter_upwards [eventually_ge_atTop N₀] with N hN
      refine (ENNReal.div_le_iff he0 het).1 (hN₀.le.trans ?_)
      exact_mod_cast hN
    filter_upwards [hloss, hbig] with N hN hN'
    have hj : ∀ j ∈ Finset.Icc 1 N,
        ρ (⋃ i, (E i).hit j ∩ R j)ᶜ ≤
          ρ (⋃ i, (E i).hit j ∩ Rt j)ᶜ + if j < j₀ then 1 else 0 := by
      intro j _
      by_cases h : j₀ ≤ j
      · rw [hR1 j h]; exact le_self_add
      · rw [ite_eq_left (not_le.1 h)]
        exact prob_le_one.trans le_add_self
    calc _ ≤ ∑ j ∈ Finset.Icc 1 N, (ρ (⋃ i, (E i).hit j ∩ Rt j)ᶜ +
          if j < j₀ then (1 : ℝ≥0∞) else 0) := Finset.sum_le_sum hj
      _ ≤ N * (min ε 1 / 2) + j₀ := by
          rw [Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_const, nsmul_one]
          refine add_le_add hN ?_
          have : ((Finset.Icc 1 N).filter (· < j₀)).card ≤ j₀ := by
            refine (Finset.card_le_card fun j hj => ?_).trans (Finset.card_range j₀).le
            exact Finset.mem_range.2 (Finset.mem_filter.1 hj).2
          exact_mod_cast this
      _ ≤ N * (min ε 1 / 2) + N * (min ε 1 / 2) := by gcongr
      _ = N * min ε 1 := by rw [← mul_add, ENNReal.add_halves]
      _ ≤ N * ε := by gcongr; exact min_le_left _ _
  · by_cases h : j₀ ≤ j
    · have h4 : (E i).pairs Bst hW N j R = (E i).pairs Bst hW N j Rt := by
        simp only [PartnerExp.pairs, DiscreteBuilder21.hitE, hR1 j h]
      rw [h4, hR1 j h]
      exact H i N j h
    · constructor
      · have h4 : (E i).pairs Bst hW N j R = 0 := by
          simp only [PartnerExp.pairs, DiscreteBuilder21.hitE, hR0 j h, inter_empty,
            Measure.restrict_empty, Measure.compProd_zero_left]
        rw [h4, ae_zero]
        exact eventually_bot
      · intro u hu hu01 hu0
        have h5 : (fun Y => ENNReal.ofReal (u Y)) = 0 := funext fun Y =>
          ENNReal.ofReal_of_nonpos (by simpa [hR0 j h] using hu0 Y)
        have h6 : (E i).exper Bst hW N j u = 0 := by
          simp only [PartnerExp.exper, DiscreteLoss.experiment, h5, withDensity_zero,
            Measure.compProd_zero_left]
        rw [h6, Measure.map_zero]
        exact Measure.zero_le _

/-- (D) **the assertion of Lemma 8.5 at all stages and all visits**: that of `DominationAt`, with
`DominationAll` in the place of `Domination` -/
def DominationAllAt (D : S.StageData ν) (hprob : IsProbabilityMeasure ν)
    (lab : unitAreaLocus S.P.A → Measure (unitAreaLocus S.P.A))
    (T : Set (Measure (unitAreaLocus S.P.A))) (h0 : ν (lab ⁻¹' T) ≠ 0) (s : ℕ) : Prop :=
  have : Fact (ν (lab ⁻¹' T) ≠ 0) := ⟨h0⟩
  (∀ (ℓ : ℕ) (hℓ : ℓ < D.n), (∀ η ∈ T, D.SecPos ℓ η) →
    ∀ At : AtlasData S.I.G lab (Sat8Rel.stgPlane S.i7 S.gd S.FI D.Fl ν lab s ℓ) (1 + s + ℓ),
      DominationAll D (stageMeas ν lab T) (S.I.rkP_succ_le hℓ) At
        (Sat13Disc.qB (S.I.G.V.r - s))) ∧
  ∀ (k : ℕ) (hk1 : 1 ≤ k) (hk : k ≤ D.n), (∀ η ∈ T, D.SecNeg k η) → s = S.I.G.V.r →
    ∀ At : AtlasData S.I.G lab (Sat17Disc.stgPlaneN S.i7 S.gd S.FI D.Fl ν k
      (S.I.G.V.dV - (k + 1))) (S.I.G.V.dV - (k + 1)),
      DominationAll D (stageMeas ν lab T) (S.I.rknP_succ_le hk1 hk) At false

/-- the first visits are put into the loss, at all stages -/
theorem DominationAt.all {D : S.StageData ν} {hprob : IsProbabilityMeasure ν}
    {T : Set (Measure (unitAreaLocus S.P.A))} {h0 : ν (lab ⁻¹' T) ≠ 0} {s : ℕ}
    (H : DominationAt D hprob lab T h0 s) : DominationAllAt D hprob lab T h0 s :=
  have : Fact (ν (lab ⁻¹' T) ≠ 0) := ⟨h0⟩
  ⟨fun ℓ hℓ hs At => (H.1 ℓ hℓ hs At).all, fun k hk1 hk hs hr At => (H.2 k hk1 hk hs hr At).all⟩

/-- **Lemma 8.5 (Domination of the corrected partner), at every visit** (tex 3213–3224): "In the
experiment (8.2) impose the compact, margin and operator bounds used for the correction above.  Let
`λ'_j` be the image under `(a, x, a') ↦ (a', x')`.  Then `λ'_j ≤ C₁ (2⌈C₂⌉ + 1) 𝔪_j`.  Here `C₁`
bounds the inverse section Jacobian times the ratio of the two normalizing volumes, and `C₂` bounds
`|m + log(d b'_j)|` on the good pairs.  Both are uniform in `N`."

The hypotheses are those of `lemma_8_5`, and the assertion is for every `N` and every `j`.

Differences that remain: the retained sources, whose averaged loss is as small as one likes, the
bound of the widths and the finitely many patches are asserted to exist ("impose the … bounds used
for the correction"); the bounds hold "at late visits" (tex 3179, 3207–3210), so nothing is
retained at the first finitely many visits, which costs nothing in the average; `C₂ = 2 + log 2`;
the constant `C₁` depends on the loss and the widths, and not on `N`, `j`, the patch or the
density. -/
theorem lemma_8_5_all_visits (h : S.Initial ν) (D : (S.atLaw ν).StageData ν)
    {lab : unitAreaLocus (S.atLaw ν).P.A → Measure (unitAreaLocus (S.atLaw ν).P.A)}
    (V : VisitLab (S := S.atLaw ν) D lab) (s : ℕ)
    {T : Set (Measure (unitAreaLocus (S.atLaw ν).P.A))}
    (hTm : MeasurableSet T) (hTs : ∀ η ∈ T, D.dimStab η = s) (h0 : ν (lab ⁻¹' T) ≠ 0) :
    DominationAllAt (S := S.atLaw ν) D h.atLaw.prob lab T h0 s :=
  (lemma_8_5 h D V s hTm hTs h0).all

end Setting

end Sat21
end RationalBilliards
