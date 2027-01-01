/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec08_Matching.JointTests

/-!
# The strips and rows of Lemma 8.8 on a patch

The steps "A bounded list of possible displacements" (tex 3398–3467), "Linear strips" (tex
3469–3478) and "Testing the second row at `k = 2n`" (tex 3480–3491) with constants uniform over the
patch: `RowCore` and "The strip estimate bounds the total fraction for this ball"
(`rowGeom_of_core`).
-/

open MeasureTheory Set Filter Matrix ProbabilityTheory Metric
open scoped ENNReal NNReal Topology

namespace RationalBilliards
namespace StripStage

open ExperimentCore DiscreteAssembly DiscreteLoss StratumDisc StratumSkel StageChartsV2
  StageTestsV4 StageForecastV3 Meas77

variable {Z : Type} [MeasurableSpace Z] {ρ : Measure Z} [IsFiniteMeasure ρ] {W : ℕ → Z → ℝ}
  {Bst : ℝ} {D : ChartsR ρ W Bst} {𝒜p : Type} [MeasurableSpace 𝒜p]
  (H : ℕ → Set Z) (v : ℕ → ℕ → Z → ℤ × 𝒜p) (dP : ℕ)
  (cell : (N : ℕ) → ℕ → Z → (Fin (dP + 1) → Fin (N + 1)))
  (Φ : ℕ → ℕ → Z × D.𝒜 → D.𝒜 × D.Xs) (Bad : Set (D.𝒜 × D.Xs))

/-! ## 2. The row geometry with uniform constants -/

section Row

/-- **The row geometry at a failing data value, with uniform constants** (`RowGeom` without its
last conjunct, which is the only one involving `ζ`, `N` and `s_R`, plus three uniform bounds).
All conjuncts of `RowGeom` are (G) ("If (rowtest) fails, the linear functional on `D`
`x ↦ Ω(x,y') − e^{-r_*}Ω(x,y)` has norm bounded below in terms of `τ` on late visits. Indeed,
`y' ∈ D'` is within `o(1)` of `D` by the graph meshes. Here `D = span(x,y,S)` has radical `S`,
with the induced form uniformly nondegenerate on `D/S`", tex 3482–3486); the uniform bounds (G,
same sentence, and "compact frame bounds", tex 3470): the basis constant `CbR ≤ CR`, the lower
bound `d₀` of the functional, and the bound `Cw` of the frame pairings over the bounded range
`|r| ≤ Lκ + 1` of `r_* = -log κ`. -/
def RowCore (O : TestObj D) (Brow τr Lκ CR d₀ Cw : ℝ) (p : ℕ) (c₀ : Fin O.k → ℝ)
    (cw : Fin p → Fin O.k → ℝ) (a a' : D.𝒜) : Prop :=
  ∃ (u e : Fin O.n → ℝ) (κ δ CbR : ℝ),
    O.yr a ∈ LinearMap.range (O.F a).mulVecLin ∧ u ∈ LinearMap.range (O.F a).mulVecLin ∧
    O.yr a' = u + e ∧ 0 ≤ κ ∧ ‖e‖ ≤ δ ∧
    (∀ v ∈ LinearMap.range (O.F a).mulVecLin, ∃ x ∈ LinearMap.range (O.F a).mulVecLin,
      ‖x‖ ≤ 1 ∧ κ * infDist v ((LinearMap.range (O.F a).mulVecLin ⊓ LinearMap.ker O.κP :
        Submodule ℝ (Fin O.n → ℝ)) : Set (Fin O.n → ℝ)) ≤ |O.Ω x v|) ∧
    0 < CbR ∧
    (∀ x ∈ LinearMap.range (O.F a).mulVecLin, ‖x‖ ≤ 1 → ∃ (a₀ : ℝ) (al : Fin p → ℝ),
      x = a₀ • (O.F a *ᵥ c₀) + ∑ i, al i • (O.F a *ᵥ cw i) ∧ |a₀| + ∑ i, |al i| ≤ CbR) ∧
    0 < κ * (τr / Real.sqrt O.n - δ) - ‖O.Ω‖ * δ ∧
    (∀ v ∈ (Submodule.span ℝ {O.yr a} ⊔ (LinearMap.range (O.F a).mulVecLin ⊓
        LinearMap.ker O.κP) : Submodule ℝ (Fin O.n → ℝ)),
      ‖O.yr a' - v‖ < τr / Real.sqrt O.n → ∃ (s : ℝ) (c : Fin O.k → ℝ), |s| ≤ Brow ∧
        ‖c‖ ≤ Brow ∧ O.κP (O.F a *ᵥ c) = 0 ∧ v = s • O.yr a + O.F a *ᵥ c) ∧
    CbR ≤ CR ∧ d₀ ≤ κ * (τr / Real.sqrt O.n - δ) - ‖O.Ω‖ * δ ∧
    ∀ r : ℝ, |r| ≤ Lκ + 1 →
      ∑ i, ‖O.Ω (O.F a *ᵥ cw i) (O.yr a') - Real.exp (-r) * O.Ω (O.F a *ᵥ cw i) (O.yr a)‖ ≤ Cw

/-- the row share obtained from the uniform constants -/
noncomputable def rowShare (p : ℕ) (Lκ CR d₀ Cw : ℝ) : ℝ :=
  (4 * (p : ℝ) + 4) * (2 * Real.exp (Lκ + 1) + |Cw|) * |CR| / d₀

lemma rowShare_nonneg (p : ℕ) (Lκ CR Cw : ℝ) {d₀ : ℝ} (hd₀ : 0 < d₀) :
    0 ≤ rowShare p Lκ CR d₀ Cw := by
  unfold rowShare
  have : 0 ≤ 2 * Real.exp (Lκ + 1) + |Cw| := by positivity
  positivity

/-- **"The strip estimate bounds the total fraction for this ball by `O_τ(ζ + N^{-1})`"**
(tex 3490–3491): the uniform row core gives `RowGeom` at the share
`s_R = C_s (ζ + 1/(N₀+1))` for every `ζ ∈ [0, 1]` and every `N ≥ N₀ + 1`, with
`C_s = rowShare`. -/
theorem rowGeom_of_core {O : TestObj D} {Brow τr Lκ CR d₀ Cw ζ : ℝ} {p : ℕ}
    {c₀ : Fin O.k → ℝ} {cw : Fin p → Fin O.k → ℝ} {a a' : D.𝒜}
    (h : RowCore O Brow τr Lκ CR d₀ Cw p c₀ cw a a') (hd₀ : 0 < d₀) (hζ0 : 0 ≤ ζ)
    (hζ1 : ζ ≤ 1) {N N₀ : ℕ} (hN : N₀ + 1 ≤ N) :
    RowGeom O (rowShare p Lκ CR d₀ Cw * (ζ + 1 / ((N₀ : ℝ) + 1))) Brow τr ζ Lκ N p c₀ cw a a' := by
  obtain ⟨u, e, κ, δ, CbR, h1, h2, h3, h4, h5, h6, hCbR, h8, hden, h10, hCR, hd, hS⟩ := h
  refine ⟨u, e, κ, δ, CbR, h1, h2, h3, h4, h5, h6, hCbR, h8, hden, h10, fun r hr => ?_⟩
  set den := κ * (τr / Real.sqrt O.n - δ) - ‖O.Ω‖ * δ with hden_def
  set S := ∑ i, ‖O.Ω (O.F a *ᵥ cw i) (O.yr a') - Real.exp (-r) * O.Ω (O.F a *ᵥ cw i) (O.yr a)‖
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun i _ => norm_nonneg _
  have hr1 : |r| ≤ Lκ + 1 := hr.trans (by linarith)
  have hSC : S ≤ |Cw| := (hS r hr1).trans (le_abs_self _)
  have hexp : Real.exp (-r) ≤ Real.exp (Lκ + 1) :=
    Real.exp_le_exp.2 (by have := neg_abs_le r; linarith [neg_le_abs r])
  have hNpos : (0 : ℝ) < N := by
    have : (1 : ℝ) ≤ N := by exact_mod_cast (Nat.succ_le_of_lt (Nat.lt_of_lt_of_le
      (Nat.succ_pos N₀) hN))
    linarith
  have hN' : ((N₀ : ℝ) + 1) ≤ N := by exact_mod_cast hN
  have hN0pos : (0 : ℝ) < (N₀ : ℝ) + 1 := by positivity
  have hSN : S / N ≤ |Cw| * (1 / ((N₀ : ℝ) + 1)) := by
    rw [div_le_iff₀ hNpos]
    have h1' : |Cw| * (1 / ((N₀ : ℝ) + 1)) * ((N₀ : ℝ) + 1) = |Cw| := by field_simp
    have : |Cw| * (1 / ((N₀ : ℝ) + 1)) * ((N₀ : ℝ) + 1) ≤ |Cw| * (1 / ((N₀ : ℝ) + 1)) * N :=
      mul_le_mul_of_nonneg_left hN' (by positivity)
    linarith
  set X := 2 * Real.exp (-r) * ζ + S / N with hX
  have hX0 : 0 ≤ X := by positivity
  have hXle : X ≤ (2 * Real.exp (Lκ + 1) + |Cw|) * (ζ + 1 / ((N₀ : ℝ) + 1)) := by
    have h1' : 2 * Real.exp (-r) * ζ ≤ 2 * Real.exp (Lκ + 1) * ζ :=
      mul_le_mul_of_nonneg_right (by linarith) hζ0
    have h2' : 0 ≤ 2 * Real.exp (Lκ + 1) * (1 / ((N₀ : ℝ) + 1)) := by positivity
    have h3' : 0 ≤ |Cw| * ζ := by positivity
    nlinarith
  have hden0 : 0 < den := hden
  have hdiv : X / (den / CbR) ≤ X * |CR| / d₀ := by
    rw [div_div_eq_mul_div, div_le_div_iff₀ hden0 hd₀]
    have hC : CbR ≤ |CR| := hCR.trans (le_abs_self _)
    have e1 : X * CbR * d₀ ≤ X * |CR| * d₀ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hC hX0) hd₀.le
    have e2 : X * |CR| * d₀ ≤ X * |CR| * den :=
      mul_le_mul_of_nonneg_left hd (mul_nonneg hX0 (abs_nonneg _))
    linarith
  have hp : (0 : ℝ) ≤ 4 * (p : ℝ) + 4 := by positivity
  calc (4 * (p : ℝ) + 4) * X / (den / CbR) = (4 * (p : ℝ) + 4) * (X / (den / CbR)) := by
        ring
    _ ≤ (4 * (p : ℝ) + 4) * (X * |CR| / d₀) := mul_le_mul_of_nonneg_left hdiv hp
    _ ≤ (4 * (p : ℝ) + 4) * ((2 * Real.exp (Lκ + 1) + |Cw|) * (ζ + 1 / ((N₀ : ℝ) + 1)) *
          |CR| / d₀) := by
        refine mul_le_mul_of_nonneg_left ?_ hp
        exact div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right hXle (abs_nonneg _)) hd₀.le
    _ = rowShare p Lκ CR d₀ Cw * (ζ + 1 / ((N₀ : ℝ) + 1)) := by
        unfold rowShare; ring

end Row

variable {H v dP cell Φ Bad}

variable (cell)

variable {cell}

variable {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]
  [MeasurableSpace Q] [BorelSpace Q]

end StripStage
end RationalBilliards
