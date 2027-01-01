/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Statements.Sec08to11_Propositions98_103_111
import RationalBilliards.Sec01_Theorems.CircleLimit

/-!
# Section 2 for the points of a stratum: Lemma 2.3, Theorem 1.10 and the circle limit

For every orbit closure of every stratum (`Setting`) and every measure `ν` with the hypotheses of
Theorem 1.10 (`Setting.Initial`), with no further premise:

* `Setting.lemma_2_3` (tex 896–911): the backward averages, with its last sentence
  `Setting.lemma_2_3_lift`;
* `Setting.theorem_1_10` (tex 471–490, 880–890);
* `Setting.section_2_3` (tex 942–981): Theorem 1.1, by the argument of Section 2.3 from
  Theorem 1.10.

No `sorry`, no axiom of its own.
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups BoundedContinuousFunction

namespace RationalBilliards
namespace Sat21

open Dynamics Moduli Sat19 Sec13 Thm18 BackwardMoments

namespace Setting

variable {g m : ℕ} {κ : Fin m → ℕ} (S : Setting g κ) {ν : Measure (unitAreaLocus S.P.A)}

/-- `μ` as a probability measure -/
noncomputable abbrev μP : ProbabilityMeasure (unitAreaLocus S.P.A) := ⟨S.μ, S.isProb⟩

/-- **Lemma 2.3 (Backward averages)** (tex 896–911).  Let `ν` satisfy the hypotheses of Theorem
1.10, let `ρ` be a `U`-invariant probability measure dominated by a constant multiple `c ν` of `ν`
(for instance `ν`), and `ρ_s = (a_{-s})_* ρ` for **real** `s ≥ 0`.  Then

1. (2.3): `sup_{s ≥ 0} ∫ sys^{-3/2} dρ_s < ∞` (and the same for the heights `f_N`, `N ∈ 𝒜_M`);
2. (2.4): `N⁻¹ ∑_{j=1}^N ρ_j → μ` and `T⁻¹ ∫_0^T ρ_s ds → μ` weakly (`discAvgP`, `contAvgP`). -/
theorem lemma_2_3 (h : S.Initial ν) (ρ : Measure (unitAreaLocus S.P.A)) [IsProbabilityMeasure ρ]
    (hU : ∀ s : ℝ, ρ.map (fun y => SL2.uSL s • y) = ρ) {c : ℝ≥0∞} (hc : c ≠ ∞) (hρ : ρ ≤ c • ν) :
    (∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ s : ℝ, 0 ≤ s →
      ∫⁻ y, S.P.𝔐.sysInv (3 / 2) y ∂(ρ.map fun y => SL2.aSL (-s) • y) ≤ C) ∧
    (∀ a : S.Loci, ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ s : ℝ, 0 ≤ s →
      ∫⁻ y, S.ht a y ∂(ρ.map fun y => SL2.aSL (-s) • y) ≤ C) ∧
    Tendsto (discAvgP ρ) atTop (𝓝 S.μP) ∧ Tendsto (contAvgP ρ) atTop (𝓝 S.μP) := by
  have := S.coverFacts
  exact ⟨sysmoment S.hg S.hκ S.P.𝔐 (Sat6.hlen S.P.𝔐) ν h.sys ρ hc hρ,
    fun a => height_moment S.hg S.hκ S.P.𝔐 S.x₀ ν h.height ρ hc hρ a.1 a.2,
    ErgodicDecompositionP.tendsto_backward_averages'' S.hg S.hκ S.P.𝔐 S.x₀ S.μ S.hμ.affine
      S.hμ.ergodic S.hdich S.huniq ν h.carried h.height ρ hU hc hρ⟩

/-- **Lemma 2.3, last sentence** (tex 909–911): "The same assertions hold for projections of
invariant restrictions of the uniform finite lift, normalized to mass one."  `q : Y → M` is an
equivariant map with a `U`-invariant probability measure `ν̂` over `ν` (the uniform lift to a finite
cover), `B ⊂ Y` a `U`-invariant set of positive mass; the image `ρ` of `ν̂|_B / ν̂(B)` satisfies the
conclusions of `lemma_2_3`. -/
theorem lemma_2_3_lift (h : S.Initial ν) {Y : Type*} [MeasurableSpace Y] [MulAction SL(2, ℝ) Y]
    (hY : ∀ g : SL(2, ℝ), Measurable fun y : Y => g • y) (q : Y → unitAreaLocus S.P.A)
    (hq : Measurable q) (hqe : ∀ (g : SL(2, ℝ)) (y : Y), q (g • y) = g • q y) (νl : Measure Y)
    [IsProbabilityMeasure νl] (hνl : νl.map q = ν)
    (hU : ∀ s : ℝ, νl.map (fun y => SL2.uSL s • y) = νl) {B : Set Y} (hB : MeasurableSet B)
    (hBU : ∀ s : ℝ, (fun y => SL2.uSL s • y) ⁻¹' B = B) (hB0 : νl B ≠ 0) :
    ∃ (ρ : Measure (unitAreaLocus S.P.A)) (_ : IsProbabilityMeasure ρ),
      ρ = ((νl B)⁻¹ • νl.restrict B).map q ∧
      (∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ s : ℝ, 0 ≤ s →
        ∫⁻ y, S.P.𝔐.sysInv (3 / 2) y ∂(ρ.map fun y => SL2.aSL (-s) • y) ≤ C) ∧
      (∀ a : S.Loci, ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ s : ℝ, 0 ≤ s →
        ∫⁻ y, S.ht a y ∂(ρ.map fun y => SL2.aSL (-s) • y) ≤ C) ∧
      Tendsto (discAvgP ρ) atTop (𝓝 S.μP) ∧ Tendsto (contAvgP ρ) atTop (𝓝 S.μP) := by
  have hX : ∀ g : SL(2, ℝ), Measurable fun x : unitAreaLocus S.P.A => g • x := fun g =>
    (continuous_const_smul g).measurable
  have hBt : νl B ≠ ∞ := measure_ne_top _ _
  have hp : IsProbabilityMeasure ((νl B)⁻¹ • νl.restrict B) := ⟨by
    rw [smul_apply, Measure.restrict_apply_univ, smul_eq_mul,
      ENNReal.inv_mul_cancel hB0 hBt]⟩
  set ρ := ((νl B)⁻¹ • νl.restrict B).map q with hρdef
  have hρp : IsProbabilityMeasure ρ := (Measure.isProbabilityMeasure_map_iff hq.aemeasurable).2 hp
  have hρU : ∀ s : ℝ, ρ.map (fun y => SL2.uSL s • y) = ρ := by
    intro s
    have h1 : (νl.restrict B).map (fun y => SL2.uSL s • y) = νl.restrict B := by
      conv_rhs => rw [← hU s, Measure.restrict_map (hY _) hB, hBU s]
    have e : (fun x : unitAreaLocus S.P.A => SL2.uSL s • x) ∘ q = q ∘ fun y => SL2.uSL s • y :=
      funext fun y => (hqe _ _).symm
    rw [hρdef, Measure.map_map (hX _) hq, e, ← Measure.map_map hq (hY _),
      Measure.map_smul _ (hY _).aemeasurable, h1]
  have hdom : ρ ≤ (νl B)⁻¹ • ν := by
    rw [hρdef, Measure.map_smul _ hq.aemeasurable, ← hνl]
    gcongr
    exact Measure.restrict_le_self
  exact ⟨ρ, hρp, rfl, S.lemma_2_3 h ρ hρU (ENNReal.inv_ne_top.2 hB0) hdom⟩

/-- **Theorem 1.10 (Backward moment criterion)** (tex 471–490, 880–890), in the notation of the
setting: `ν = μ`.  The hypotheses `Setting.Initial` are asked for the loci and heights of the
surface model of `S`.  With `S.unlabelled hf` in the place of `S` they are asked for the loci of the
paper and any given heights (`Setting.exists_unlabelled`), and this is the theorem of the paper; it
is also
`Main.theorem_1_10_unlabelled`. -/
theorem theorem_1_10 (h : S.Initial ν) : ν = S.μ := by
  have := h.prob
  exact Inputs38X₀.conclusion (hg := S.hg) (hκ := S.hκ) (𝔐 := S.P.𝔐) (x₀ := S.x₀) (μ := S.μ)
    (hμ := S.hμ.affine) (herg := S.hμ.ergodic) (hsupp := S.hμ.support) (ν := ν)
    (hνM := h.carried) (hU := h.uInv) (hsys := h.sys) (hheight := h.height) ⟨S.T⟩

/-- **Section 2.3 (From rigidity to circles)** (tex 942–981): the proof of Theorem 1.1 from Theorem
1.10.  The circle measures `(2π)⁻¹ ∫_0^{2π} δ_{a_t r_θ x₀} dθ` of the point `x₀` converge weakly to
`μ` as `t → ∞`.  The argument is that of the section (`tendsto_circleProb`: tightness from the
moments of [NRW20], `U`-invariance and the moment bounds of every limit), and its premise, Theorem
1.10 for the orbit closure of `x₀`, is `theorem_1_10`. -/
theorem section_2_3 :
    Tendsto (fun t : ℝ => circleProb t S.x₀) atTop (𝓝 S.μP) ∧
    ∀ φ : unitAreaLocus S.P.A →ᵇ ℝ,
      Tendsto (fun t : ℝ => (2 * Real.pi)⁻¹ *
        ∫ θ in (0 : ℝ)..2 * Real.pi, φ ((SL2.aSL t * SL2.rSL θ) • S.x₀)) atTop
        (𝓝 (∫ x, φ x ∂S.μ)) := by
  have H18 : ∃ 𝔐 : SurfaceModel g κ S.P.A,
      𝔐.CoverFacts ∧ backward_moment_criterionStatement S.hg S.hκ 𝔐 S.x₀ S.μ :=
    ⟨S.P.𝔐, S.coverFacts, fun _ _ _ ν hν h1 h2 h3 h4 => S.theorem_1_10 ⟨hν, h1, h2, h3, h4⟩⟩
  exact ⟨tendsto_circleProb S.hg S.hκ S.x₀ S.μ S.hμ.affine S.hμ.ergodic S.hμ.support H18,
    circle_limit S.hg S.hκ S.x₀ S.μ S.hμ.affine S.hμ.ergodic S.hμ.support H18⟩

end Setting

end Sat21
end RationalBilliards
