/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec08_Matching.WitnessLimits

/-!
# The compact range of the parameters of the displacements

`parBox`: the compact range of `(ξ, γ₁, γ₂, c_S)`; the linear map `𝒟_{γ₂}⁻¹ 𝖢 𝒟_{γ₁}` of a
displacement depends continuously on them (`continuous_limG`), and the scales hold at every
prescribed integer (tex 3368–3415).
-/

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

namespace RationalBilliards
namespace Sat8OrigLimit

open StageChartsV2 StageForecastV3 WitnessLimits

/-! ## 1. The compact parameter range and continuity of `𝖫` -/

section Box

variable {k : ℕ}

/-- the values of a nonzero bounded scalar parameter: `g ≤ |t| ≤ g⁻¹` -/
noncomputable def scalarBand (g : ℝ) : Set ℝ := {t | g ≤ |t|} ∩ Icc (-g⁻¹) g⁻¹

lemma isCompact_scalarBand (g : ℝ) : IsCompact (scalarBand g) :=
  isCompact_Icc.inter_left (isClosed_le continuous_const continuous_abs)

lemma ne_zero_of_mem_scalarBand {g t : ℝ} (hg : 0 < g) (ht : t ∈ scalarBand g) : t ≠ 0 := by
  intro h0
  have := ht.1
  simp only [mem_ofPred_eq, h0, abs_zero] at this
  linarith

/-- **The compact parameter range** of the limit model: `(ξ, γ₁, γ₂, c_S)` with `‖ξ‖ ≤ B`,
`g₀ ≤ |γ_i| ≤ g₀⁻¹`, `c₀ ≤ |c_S| ≤ c₀⁻¹` ("Pass to convergent subsequences of all the bounded
data just listed, including … `ξ` and both `γ_i`", tex 3416–3418; "The two factors and their
inverses are bounded, by the depth choice and Lemma 8.4", tex 3395–3396; "including sign choices
for the terminal generator", tex 3449). -/
noncomputable def parBox (k : ℕ) (B g₀ c₀ : ℝ) : Set ((ℝ × ℝ × (Fin k → ℝ)) × ℝ × ℝ × ℝ) :=
  Metric.closedBall 0 B ×ˢ (scalarBand g₀ ×ˢ (scalarBand g₀ ×ˢ scalarBand c₀))

lemma isCompact_parBox (k : ℕ) (B g₀ c₀ : ℝ) : IsCompact (parBox k B g₀ c₀) :=
  (isCompact_closedBall _ _).prod ((isCompact_scalarBand _).prod
    ((isCompact_scalarBand _).prod (isCompact_scalarBand _)))

/-- the compact parameter range as a type -/
abbrev ParX (k : ℕ) (B g₀ c₀ : ℝ) : Type := parBox k B g₀ c₀

instance (k : ℕ) (B g₀ c₀ : ℝ) : CompactSpace (ParX k B g₀ c₀) :=
  isCompact_iff_compactSpace.1 (isCompact_parBox k B g₀ c₀)

variable {B g₀ c₀ : ℝ}

/-- the displacement coordinate `ξ` of a parameter -/
def ParX.ξ (x : ParX k B g₀ c₀) : ℝ × ℝ × (Fin k → ℝ) := x.1.1
/-- the source scale `γ₁` -/
def ParX.g₁ (x : ParX k B g₀ c₀) : ℝ := x.1.2.1
/-- the partner scale `γ₂` -/
def ParX.g₂ (x : ParX k B g₀ c₀) : ℝ := x.1.2.2.1
/-- the scalar generator `c_S` of the recentering -/
def ParX.cS (x : ParX k B g₀ c₀) : ℝ := x.1.2.2.2

lemma ParX.continuous_ξ : Continuous (ParX.ξ (k := k) (B := B) (g₀ := g₀) (c₀ := c₀)) :=
  continuous_fst.comp continuous_subtypeVal
lemma ParX.continuous_g₁ : Continuous (ParX.g₁ (k := k) (B := B) (g₀ := g₀) (c₀ := c₀)) :=
  continuous_fst.comp (continuous_snd.comp continuous_subtypeVal)
lemma ParX.continuous_g₂ : Continuous (ParX.g₂ (k := k) (B := B) (g₀ := g₀) (c₀ := c₀)) :=
  continuous_fst.comp (continuous_snd.comp (continuous_snd.comp continuous_subtypeVal))
lemma ParX.continuous_cS : Continuous (ParX.cS (k := k) (B := B) (g₀ := g₀) (c₀ := c₀)) :=
  continuous_snd.comp (continuous_snd.comp (continuous_snd.comp continuous_subtypeVal))

lemma ParX.g₁_ne (hg : 0 < g₀) (x : ParX k B g₀ c₀) : x.g₁ ≠ 0 :=
  ne_zero_of_mem_scalarBand hg x.2.2.1
lemma ParX.g₂_ne (hg : 0 < g₀) (x : ParX k B g₀ c₀) : x.g₂ ≠ 0 :=
  ne_zero_of_mem_scalarBand hg x.2.2.2.1
lemma ParX.cS_ne (hc : 0 < c₀) (x : ParX k B g₀ c₀) : x.cS ≠ 0 :=
  ne_zero_of_mem_scalarBand hc x.2.2.2.2

end Box

section Cont

variable {X : Type*} [TopologicalSpace X] {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q]

omit [NormedSpace ℝ Q] in
lemma continuous_dG {γ : X → ℝ} (hγ : Continuous γ) (h0 : ∀ x, γ x ≠ 0) :
    Continuous fun x => (dG (γ x) (h0 x) : GPar Q) := by
  refine continuous_induced_rng.2 ?_
  change Continuous fun x => ((0, γ x, 0, 0) : ℝ × ℝ × ℝ × Q)
  fun_prop

lemma continuous_recG {c₀ : X → ℝ × ℝ × Q} {c : X → ℝ} (hc₀ : Continuous c₀) (hc : Continuous c)
    (h0 : ∀ x, c x ≠ 0) : Continuous fun x => (recG (c₀ x) (c x) (h0 x) : GPar Q) := by
  refine continuous_induced_rng.2 ?_
  change Continuous fun x => recP (c₀ x) (c x)
  unfold recP
  have h1 : Continuous fun x => Real.exp (c₀ x).1 / c x :=
    ((Real.continuous_exp.comp (continuous_fst.comp hc₀))).div hc h0
  refine ((continuous_fst.comp hc₀).neg).prodMk (h1.prodMk ?_)
  refine (h1.mul (continuous_fst.comp (continuous_snd.comp hc₀))).neg.prodMk ?_
  exact ((Real.continuous_exp.comp (continuous_fst.comp hc₀)).smul
    (continuous_snd.comp (continuous_snd.comp hc₀))).neg

/-- **`𝖫 = 𝒟_{γ₂}⁻¹ 𝖢 𝒟_{γ₁}` depends continuously on `(ξ, γ₁, γ₂, c_S)`** (tex 3441;
"All possible limiting `𝖫` lie in a fixed compact subset of `𝒢`", tex 3445: the image of the
compact parameter range under this continuous map) -/
theorem continuous_limG {γ₁ γ₂ c : X → ℝ} {ξ : X → ℝ × ℝ × Q} (h₁ : Continuous γ₁)
    (h₂ : Continuous γ₂) (hc : Continuous c) (hξ : Continuous ξ) (h₁0 : ∀ x, γ₁ x ≠ 0)
    (h₂0 : ∀ x, γ₂ x ≠ 0) (hc0 : ∀ x, c x ≠ 0) :
    Continuous fun x => limG (h₁0 x) (h₂0 x) (hc0 x) (ξ x) := by
  unfold limG
  refine ((continuous_dG h₂ h₂0).inv.mul ?_).mul (continuous_dG h₁ h₁0)
  refine continuous_recG ?_ hc hc0
  unfold dScale
  fun_prop

end Cont

end Sat8OrigLimit
end RationalBilliards
