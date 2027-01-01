/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Strata.SystoleCompactBound
import RationalBilliards.Sec12_Closing.Equicontinuity

/-!
# The full-space bound behind (7.9)

Paper, tex 2756–2761: "the norm of the inverse on a quotient is bounded by that on the full space",
which is `O(e^j)` between compact sets. It follows from Forni's bound on the absolute part (tex
809–810) and from the estimate (5.2) of the shear of the harmonic splitting (tex 1654–1658), used
with the systole bounded below **at the two ends only**.
-/

open MeasureTheory Set Filter Matrix
open scoped ENNReal MatrixGroups Topology

namespace RationalBilliards
namespace Sat11Floor

open Dynamics Moduli Thm18 Thm18.StratumInputs Sat10Top

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)} {𝔐 : SurfaceModel g κ A}

/-- **`GeomIn717.CocycleFloor` is a theorem** (tex 2756–2761) -/
theorem cocycleFloor (hg : 2 ≤ g) (hκ : ∀ i, 1 ≤ κ i)
    (hμ : IsAffineInvariantMeasure (abelianPeriodDim g m) A μ)
    (herg : ErgodicSMul SL(2, ℝ) (unitAreaLocus A) μ) (I : StratumInputs 𝔐 μ) :
    GeomIn717.CocycleFloor I.G := by
  obtain ⟨Cs, hCs⟩ := I.shear
  intro K₀ K₁ hK₀ hK₁
  have hcl : IsClosed μ.support := Measure.isClosed_support
  obtain ⟨c₀, hc₀, h₀⟩ := rsys_lb hg hκ 𝔐 hμ herg (K₀ ∩ μ.support) (hK₀.inter_right hcl)
    inter_subset_right
  obtain ⟨c₁, hc₁, h₁⟩ := rsys_lb hg hκ 𝔐 hμ herg (K₁ ∩ μ.support) (hK₁.inter_right hcl)
    inter_subset_right
  set c := min c₀ c₁ with hc
  have hc0 : 0 < c := lt_min hc₀ hc₁
  set M : ℝ := 2 + 8 * Cs ^ 2 / c ^ 6 with hM
  have hM0 : 0 < M := by positivity
  refine ⟨M⁻¹, inv_pos.2 hM0, fun j q hq0 hq1 w => ?_⟩
  set q₁ := SL2.aSL (-(j : ℝ)) • q with hq₁
  have hback : SL2.aSL (j : ℝ) • q₁ = q := by
    rw [hq₁, ← mul_smul, SL2.aSL_mul, add_neg_cancel, SL2.aSL_zero, one_smul]
  have hr : c ≤ rsys 𝔐 (I.G.pr q) := (min_le_left _ _).trans (h₀ _ ⟨hq0, I.G.pr_mem q⟩)
  have hr1 : c ≤ rsys 𝔐 (I.G.pr q₁) := (min_le_right _ _).trans
    (h₁ _ ⟨by rw [hq₁, I.G.pr_smul]; exact hq1, I.G.pr_mem _⟩)
  have hf := I.G.forni (j : ℝ) q₁ w
  rw [hback, abs_of_nonneg (Nat.cast_nonneg j)] at hf
  have hsh := hCs (SL2.aSL (j : ℝ)) q₁ (I.G.V.absP w)
  rw [hback] at hsh
  set a := I.G.V.absP w with ha
  set Q := I.G.V.quad (I.G.hodgeG q₁) w with hQ
  have hQe : a ⬝ᵥ (I.G.hodgeG q₁ *ᵥ a) = Q := rfl
  rw [hQe] at hsh
  have hQ0 : 0 ≤ Q := I.G.quad_hodgeG_nonneg q₁ w
  set D := (I.G.hs q₁ - I.G.hs q) *ᵥ a with hD
  set r := rsys 𝔐 (I.G.pr q)
  set r₁ := rsys 𝔐 (I.G.pr q₁)
  have hru : r ≤ 1 / 100 := rsys_le 𝔐 _
  have hr1u : r₁ ≤ 1 / 100 := rsys_le 𝔐 _
  set X := Real.exp (2 * (j : ℝ)) with hX
  have hX1 : 1 ≤ X := Real.one_le_exp (by positivity)
  have hEs : entrySum (SL2.aSL (j : ℝ)).val ^ 2 ≤ 4 * X := by
    have h1 : entrySum (SL2.aSL (j : ℝ)).val ≤ 2 * Real.exp (j : ℝ) := by
      have h2 : Real.exp (-(j : ℝ)) ≤ Real.exp (j : ℝ) := Real.exp_le_exp.2 (by
        have := Nat.cast_nonneg (α := ℝ) j; linarith)
      have h3 : entrySum (SL2.aSL (j : ℝ)).val = Real.exp (j : ℝ) + Real.exp (-(j : ℝ)) := by
        simp [entrySum, SL2.aSL, SL2.a, Fin.sum_univ_two, abs_of_pos, Real.exp_pos]
      rw [h3]; linarith
    calc _ ≤ (2 * Real.exp (j : ℝ)) ^ 2 := pow_le_pow_left₀ (entrySum_nonneg _) h1 2
      _ = 4 * X := by rw [hX, mul_pow, ← Real.exp_natCast_mul]; norm_num
  have hDD : D ⬝ᵥ D ≤ 4 * Cs ^ 2 / c ^ 6 * (X * Q) := by
    have h1 : c ^ 6 ≤ (r₁ * r ^ 2) ^ 2 := by
      have : c ^ 3 ≤ r₁ * r ^ 2 := by
        calc c ^ 3 = c * c ^ 2 := by ring
          _ ≤ r₁ * r ^ 2 := mul_le_mul hr1 (pow_le_pow_left₀ hc0.le hr 2) (by positivity)
              (hc0.le.trans hr1)
      calc c ^ 6 = (c ^ 3) ^ 2 := by ring
        _ ≤ _ := pow_le_pow_left₀ (by positivity) this 2
    have h2 : 0 ≤ D ⬝ᵥ D := FlatGr.dot_self_nonneg' _
    have h3 : (r₁ + r) ^ 2 ≤ 1 := by
      have : 0 ≤ r₁ + r := by linarith
      nlinarith
    have h4 : D ⬝ᵥ D * c ^ 6 ≤ 4 * Cs ^ 2 * (X * Q) := by
      calc D ⬝ᵥ D * c ^ 6 ≤ D ⬝ᵥ D * (r₁ * r ^ 2) ^ 2 := mul_le_mul_of_nonneg_left h1 h2
        _ ≤ (Cs * entrySum (SL2.aSL (j : ℝ)).val * (r₁ + r)) ^ 2 * Q := hsh
        _ = Cs ^ 2 * (entrySum (SL2.aSL (j : ℝ)).val ^ 2 * (r₁ + r) ^ 2) * Q := by ring
        _ ≤ Cs ^ 2 * (4 * X * 1) * Q := by gcongr
        _ = _ := by ring
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    exact h4
  set u := (I.G.V.adapt w).2 - I.G.hs q₁ *ᵥ a with hu
  have hu0 : 0 ≤ u ⬝ᵥ u := FlatGr.dot_self_nonneg' _
  have hres : (I.G.V.adapt w).2 - I.G.hs q *ᵥ a = u + D := by
    simp only [u, D, Matrix.sub_mulVec]; abel
  have hud : (u + D) ⬝ᵥ (u + D) ≤ 2 * (u ⬝ᵥ u) + 2 * (D ⬝ᵥ D) := Sat9Box.sq_add_dot u D
  have hmain : I.G.harmQ q w ≤ M * X * I.G.harmQ q₁ w := by
    have e0 : I.G.harmQ q w = I.G.V.quad (I.G.hodgeG q) w + (u + D) ⬝ᵥ (u + D) := by
      rw [← hres]; rfl
    have e1 : I.G.harmQ q₁ w = Q + u ⬝ᵥ u := rfl
    rw [e0, e1]
    have k1 : u ⬝ᵥ u ≤ X * (u ⬝ᵥ u) := le_mul_of_one_le_left hu0 hX1
    have k2 : 0 ≤ X * Q := by positivity
    have k3 : 0 ≤ 8 * Cs ^ 2 / c ^ 6 * (X * (u ⬝ᵥ u)) := by positivity
    have e2 : M * X * (Q + u ⬝ᵥ u) = 2 * (X * Q) + 2 * (X * (u ⬝ᵥ u)) +
        2 * (4 * Cs ^ 2 / c ^ 6 * (X * Q)) + 8 * Cs ^ 2 / c ^ 6 * (X * (u ⬝ᵥ u)) := by
      rw [hM]; ring
    rw [e2]
    linarith
  have hXi : Real.exp (-(2 * (j : ℝ))) * X = 1 := by
    rw [hX, ← Real.exp_add, neg_add_cancel, Real.exp_zero]
  calc M⁻¹ * Real.exp (-(2 * (j : ℝ))) * I.G.harmQ q w
      ≤ M⁻¹ * Real.exp (-(2 * (j : ℝ))) * (M * X * I.G.harmQ q₁ w) :=
        mul_le_mul_of_nonneg_left hmain (by positivity)
    _ = (M⁻¹ * M) * (Real.exp (-(2 * (j : ℝ))) * X) * I.G.harmQ q₁ w := by ring
    _ = I.G.harmQ q₁ w := by rw [inv_mul_cancel₀ hM0.ne', hXi, one_mul, one_mul]

end Sat11Floor
end RationalBilliards
