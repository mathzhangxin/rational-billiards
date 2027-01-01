/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec15_LShape.Scaling
import RationalBilliards.Sec14_Billiards.RectangleCounting

/-!
# Theorem 1.9 (ii) from Theorem 1.9 (i) and the unfolding

"Let `X` be the unfolding of `Q` with only its zero marked … By Lemma 15.2,
`Φ_Q(R) = Φ_X(R/2)/8 + O(R⁻²)`. If `Φ_X` converged at rate `r`, then so would `Φ_Q`" (tex
6222–6243; `noPrescribedRate_surfaces_of_table`). The unfolding (`LShapeUnfoldsStatement`) is
constructed in the files `Sec15_LShape/Folding.lean` and after.
-/

open Filter Asymptotics Topology

namespace RationalBilliards

/-- **The unfolding with only its zero marked** (tex 6222–6227), proved in
`Sec15_LShape/UnfoldingZeroMarked.lean`
(`lShapeUnfolds`) from the first equality of Lemma 15.2: for each table `Q(a, b)` a surface of
genus two with one double zero, of positive area, with `Φ_Q(R) = Φ_X(R/2)/8 + O(R⁻²)`. (The paper's
`X` has area one, which is not used.) -/
def LShapeUnfoldsStatement : Prop :=
  ∀ a b : ℝ, 0 < a → a < 1 → 0 < b → b < 1 →
    ∃ (ι : Type) (_ : Finite ι) (X : PolySystem ι), X.IsDZ 2 ∧ 0 < X.area ∧
      (fun R => ((Table.LShape a b).N R : ℝ) / R ^ 2 - 1 / 8 * X.rate (R / 2)) =O[atTop]
        fun R => (R ^ 2)⁻¹

/-- **Theorem 1.9 (ii)** (tex 440–446, 6222–6243) from Theorem 1.9 (i) and the unfolding of the
tables -/
theorem noPrescribedRate_surfaces_of_table
    (H : ∀ ρ : ℝ → ℝ, (∀ R, 1 ≤ R → 0 < ρ R ∧ ρ R ≤ 1) → Tendsto ρ atTop (𝓝 0) →
      ∃ a b : ℝ, 0 < a ∧ a < 1 ∧ 0 < b ∧ b < 1 ∧ ∀ c : ℝ,
        ¬ IsBoundedUnder (· ≤ ·) atTop
          (fun R => |((Table.LShape a b).N R : ℝ) / R ^ 2 - c| / ρ R))
    (hX : LShapeUnfoldsStatement) : PolySystem.noPrescribedRate_surfacesStatement := by
  refine noPrescribedRate_surfaces_of_genus_two fun ρ hρ hρ0 => ?_
  have hr : ∀ R, 1 ≤ R → 0 < majorant ρ R ∧ majorant ρ R ≤ 1 := fun R hR =>
    ⟨majorant_pos hρ R hR, majorant_le_one hρ R (by linarith)⟩
  obtain ⟨a, b, ha, ha1, hb, hb1, hbad⟩ :=
    H (majorant ρ) hr (majorant_tendsto_zero hρ hρ0)
  obtain ⟨ι, _, X, h1, h2, h3⟩ := hX a b ha ha1 hb hb1
  refine ⟨ι, inferInstance, X, h1, h2, fun ⟨c, hc⟩ => hbad (c / 8) ?_⟩
  have h4 : (fun R : ℝ => (R ^ 2)⁻¹) =O[atTop] majorant ρ := by
    refine IsBigO.of_bound (ρ 1)⁻¹ ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR
    have h5 := majorant_ge_inv hρ R hR
    have h6 := (hρ 1 le_rfl).1
    have hR0 : 0 < R := by linarith
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (by positivity),
      abs_of_pos (majorant_pos hρ R hR)]
    calc (R ^ 2)⁻¹ ≤ R⁻¹ := by
          apply inv_anti₀ hR0; nlinarith
      _ = (ρ 1)⁻¹ * (ρ 1 / R) := by field_simp
      _ ≤ (ρ 1)⁻¹ * majorant ρ R := by gcongr
  have h5 := IsBigO.majorant_comp_div hρ two_pos hc
  have h6 : (fun R => ((Table.LShape a b).N R : ℝ) / R ^ 2 - c / 8) =O[atTop] majorant ρ := by
    refine ((h3.trans h4).add (h5.const_mul_left (1 / 8))).congr_left fun R => ?_
    ring
  obtain ⟨K, hK⟩ := h6.bound
  refine ⟨K, ?_⟩
  rw [eventually_map]
  filter_upwards [hK, eventually_ge_atTop (1 : ℝ)] with R hR hR1
  have h7 := majorant_pos hρ R hR1
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos h7] at hR
  rwa [div_le_iff₀ h7]

end RationalBilliards
