/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec05_Flags.RelativeExtension
import RationalBilliards.Basic.FractionalMoment

/-!
# The prefix estimate (Lemma 5.8)

Along a backward orbit segment consider an exact sequence `0 → B₀ → B_* → B₁ → 0` of flatly
transported spaces. A splitting of `B_* → B₁` is `v ↦ (s v, v)` for a matrix `s`, and the pull-back
of a terminal splitting `s_*` over `j` steps is

## Probabilistic part

`prefix_moment`: if `a_l` (standing for `‖(T⁰_l)⁻¹‖ ‖T̄_l‖`) is at most `K e^{-2αl}` outside a set
of probability `K e^{-bl}`, the one-step factors `e_l` have polynomial tails, and crude moments of
order `p₀` grow at most exponentially, then a fractional moment of any quantity bounded by
`M a_j + ∑_{l<j} a_l e_l` is bounded independently of `j`.  The increments
`Δ_l = a_l e_l` exceed `K e^{-αl}` only if `a_l > K e^{-2αl}` or `e_l > e^{αl}`, so they have
exponential tails, and `exists_fractional_moment` applies to the `j + 1` terms
`Δ_0, …, Δ_{j-1}, M a_j`.
-/

open MeasureTheory
open scoped ENNReal

namespace RationalBilliards

/-! ### The entrywise `ℓ¹` norm of rectangular matrices -/

section EntrySum

variable {l m n : Type*} [Fintype l] [Fintype m] [Fintype n]

/-- the entrywise `ℓ¹` norm is submultiplicative -/
lemma entrySum_mul_le (X : Matrix l m ℝ) (Y : Matrix m n ℝ) :
    entrySum (X * Y) ≤ entrySum X * entrySum Y := by
  have hrow : ∀ k, ∑ j, |Y k j| ≤ entrySum Y := fun k =>
    Finset.single_le_sum (f := fun k => ∑ j, |Y k j|)
      (fun k _ => Finset.sum_nonneg fun j _ => abs_nonneg _) (Finset.mem_univ k)
  calc entrySum (X * Y) = ∑ i, ∑ j, |∑ k, X i k * Y k j| := by
        simp only [entrySum, Matrix.mul_apply]
    _ ≤ ∑ i, ∑ j, ∑ k, |X i k| * |Y k j| := by
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
        refine (Finset.abs_sum_le_sum_abs _ _).trans_eq ?_
        simp only [abs_mul]
    _ = ∑ i, ∑ k, |X i k| * ∑ j, |Y k j| := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_comm]
        simp only [Finset.mul_sum]
    _ ≤ ∑ i, ∑ k, |X i k| * entrySum Y := by
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun k _ => ?_
        exact mul_le_mul_of_nonneg_left (hrow k) (abs_nonneg _)
    _ = entrySum X * entrySum Y := by simp only [entrySum, Finset.sum_mul]

@[simp]
lemma entrySum_zero : entrySum (0 : Matrix m n ℝ) = 0 := by
  simp [entrySum]

end EntrySum

/-! ### The moment bound -/

/-- **Lemma 5.8 (prefix estimate), moment bound, abstract form.**  `a l ω` stands for
`‖(T⁰_l)⁻¹‖ ‖T̄_l‖`, `e l ω` for the one-step factor, `S ω` for the quantity bounded by
`M a_j + ∑_{l<j} a_l e_l`. -/
theorem prefix_moment {K α b A p₀ κ M : ℝ} (hK : 1 ≤ K) (hα : 0 < α) (hb : 0 < b) (hA : 0 ≤ A)
    (hp₀ : 0 < p₀) (hκ : 0 < κ) (hM : 0 ≤ M) :
    ∃ p C : ℝ, 0 < p ∧ p ≤ 1 ∧ 0 ≤ C ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (j : ℕ)
        (a e : ℕ → Ω → ℝ≥0∞) (S : Ω → ℝ≥0∞), (∀ l, Measurable (a l)) → (∀ l, Measurable (e l)) →
        Measurable S →
        (∀ ω, S ω ≤ ENNReal.ofReal M * a j ω + ∑ l ∈ Finset.range j, a l ω * e l ω) →
        -- exponential decay of `a l` outside exponentially small probability
        (∀ l, l ≤ j → μ {ω | ENNReal.ofReal (K * Real.exp (-2 * α * l)) < a l ω} ≤
          ENNReal.ofReal (K * Real.exp (-b * l))) →
        -- polynomial tails of the one-step factor (exponential logarithmic tails)
        (∀ l, l < j → ∀ t : ℝ, 1 ≤ t → μ {ω | ENNReal.ofReal t < e l ω} ≤
          ENNReal.ofReal (K * t ^ (-κ))) →
        -- crude moments
        (∀ l, l < j → ∫⁻ ω, (a l ω * e l ω) ^ p₀ ∂μ ≤ ENNReal.ofReal (K * Real.exp (A * l))) →
        (∫⁻ ω, a j ω ^ p₀ ∂μ ≤ ENNReal.ofReal (K * Real.exp (A * j))) →
        ∫⁻ ω, S ω ^ p ∂μ ≤ ENNReal.ofReal C := by
  have hK0 : 0 < K := by linarith
  have hMp : 0 ≤ M ^ p₀ := Real.rpow_nonneg hM p₀
  -- the constants for the fractional moment lemma
  obtain ⟨K', hK'def⟩ : ∃ K', K' = K * (2 + M + M ^ p₀) := ⟨_, rfl⟩
  obtain ⟨b', hb'def⟩ : ∃ b', b' = min b (κ * α) := ⟨_, rfl⟩
  have hK'1 : 1 ≤ K' := by
    rw [hK'def]
    nlinarith
  have hK'2 : 2 * K ≤ K' := by
    rw [hK'def]
    nlinarith
  have hK'M : M * K ≤ K' := by
    rw [hK'def]
    nlinarith
  have hK'Mp : M ^ p₀ * K ≤ K' := by
    rw [hK'def]
    nlinarith
  have hK'K : K ≤ K' := by linarith
  have hb' : 0 < b' := by
    rw [hb'def]
    exact lt_min hb (mul_pos hκ hα)
  obtain ⟨p, C, hp, hp1, -, hC, hmain⟩ := exists_fractional_moment hK'1 hα hb' hA hp₀
  refine ⟨p, C, hp, hp1, hC, ?_⟩
  intro Ω _ μ _ j a e S ha he hS hSle htail_a htail_e hmom hmom_j
  -- the `j + 1` terms `Δ_0, …, Δ_{j-1}, M a_j`
  obtain ⟨Δ, hΔdef⟩ : ∃ Δ : ℕ → Ω → ℝ≥0∞,
      Δ = fun l ω => if l < j then a l ω * e l ω else ENNReal.ofReal M * a l ω := ⟨_, rfl⟩
  have hΔlt : ∀ l, l < j → Δ l = fun ω => a l ω * e l ω := by
    intro l hl
    rw [hΔdef]
    funext ω
    simp [hl]
  have hΔj : Δ j = fun ω => ENNReal.ofReal M * a j ω := by
    rw [hΔdef]
    funext ω
    simp
  have hΔmeas : ∀ l, Measurable (Δ l) := by
    intro l
    by_cases hl : l < j
    · rw [hΔlt l hl]
      exact (ha l).mul (he l)
    · have : Δ l = fun ω => ENNReal.ofReal M * a l ω := by
        rw [hΔdef]
        funext ω
        simp [hl]
      rw [this]
      exact (ha l).const_mul _
  -- real exponential comparisons
  have hexp_b : ∀ l : ℕ, Real.exp (-b * l) ≤ Real.exp (-b' * l) := by
    intro l
    refine Real.exp_le_exp.2 ?_
    have h1 : b' ≤ b := by
      rw [hb'def]
      exact min_le_left _ _
    have h2 : (0 : ℝ) ≤ l := Nat.cast_nonneg l
    nlinarith
  have hexp_κ : ∀ l : ℕ, Real.exp (α * l) ^ (-κ) ≤ Real.exp (-b' * l) := by
    intro l
    rw [← Real.exp_mul]
    refine Real.exp_le_exp.2 ?_
    have h1 : b' ≤ κ * α := by
      rw [hb'def]
      exact min_le_right _ _
    have h2 : (0 : ℝ) ≤ l := Nat.cast_nonneg l
    nlinarith
  have hexp_α : ∀ l : ℕ, Real.exp (-2 * α * l) ≤ Real.exp (-α * l) := by
    intro l
    refine Real.exp_le_exp.2 ?_
    have h2 : (0 : ℝ) ≤ l := Nat.cast_nonneg l
    nlinarith
  -- tails of the terms
  have htail : ∀ l, l < j + 1 → μ {ω | ENNReal.ofReal (K' * Real.exp (-α * l)) < Δ l ω} ≤
      ENNReal.ofReal (K' * Real.exp (-b' * l)) := by
    intro l hl
    rcases Nat.lt_succ_iff_lt_or_eq.1 hl with hlj | rfl
    · -- `Δ_l = a_l e_l`
      rw [hΔlt l hlj]
      have hsub : {ω | ENNReal.ofReal (K' * Real.exp (-α * l)) < a l ω * e l ω} ⊆
          {ω | ENNReal.ofReal (K * Real.exp (-2 * α * l)) < a l ω} ∪
            {ω | ENNReal.ofReal (Real.exp (α * l)) < e l ω} := by
        intro ω hω
        have hω' : ENNReal.ofReal (K' * Real.exp (-α * l)) < a l ω * e l ω := hω
        by_contra hcon
        rw [Set.mem_union, not_or] at hcon
        have h1 : a l ω ≤ ENNReal.ofReal (K * Real.exp (-2 * α * l)) := not_lt.1 hcon.1
        have h2 : e l ω ≤ ENNReal.ofReal (Real.exp (α * l)) := not_lt.1 hcon.2
        have h3 : a l ω * e l ω ≤ ENNReal.ofReal (K' * Real.exp (-α * l)) := by
          refine (mul_le_mul' h1 h2).trans ?_
          rw [← ENNReal.ofReal_mul (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          have h4 : K * Real.exp (-2 * α * l) * Real.exp (α * l) = K * Real.exp (-α * l) := by
            rw [mul_assoc, ← Real.exp_add]
            congr 2
            ring
          rw [h4]
          exact mul_le_mul_of_nonneg_right hK'K (Real.exp_pos _).le
        exact absurd hω' (not_lt.2 h3)
      calc μ {ω | ENNReal.ofReal (K' * Real.exp (-α * l)) < a l ω * e l ω}
          ≤ μ ({ω | ENNReal.ofReal (K * Real.exp (-2 * α * l)) < a l ω} ∪
              {ω | ENNReal.ofReal (Real.exp (α * l)) < e l ω}) := measure_mono hsub
        _ ≤ μ {ω | ENNReal.ofReal (K * Real.exp (-2 * α * l)) < a l ω} +
              μ {ω | ENNReal.ofReal (Real.exp (α * l)) < e l ω} := measure_union_le _ _
        _ ≤ ENNReal.ofReal (K * Real.exp (-b * l)) +
              ENNReal.ofReal (K * Real.exp (α * l) ^ (-κ)) :=
            add_le_add (htail_a l hlj.le) (htail_e l hlj _ (Real.one_le_exp (by positivity)))
        _ = ENNReal.ofReal (K * Real.exp (-b * l) + K * Real.exp (α * l) ^ (-κ)) :=
            (ENNReal.ofReal_add (by positivity) (by positivity)).symm
        _ ≤ ENNReal.ofReal (K' * Real.exp (-b' * l)) := by
            refine ENNReal.ofReal_le_ofReal ?_
            have h1 : K * Real.exp (-b * l) ≤ K * Real.exp (-b' * l) :=
              mul_le_mul_of_nonneg_left (hexp_b l) hK0.le
            have h2 : K * Real.exp (α * l) ^ (-κ) ≤ K * Real.exp (-b' * l) :=
              mul_le_mul_of_nonneg_left (hexp_κ l) hK0.le
            have h3 : 2 * K * Real.exp (-b' * l) ≤ K' * Real.exp (-b' * l) :=
              mul_le_mul_of_nonneg_right hK'2 (Real.exp_pos _).le
            linarith
    · -- the last term `M a_j`
      rw [hΔj]
      have hsub : {ω | ENNReal.ofReal (K' * Real.exp (-α * l)) < ENNReal.ofReal M * a l ω} ⊆
          {ω | ENNReal.ofReal (K * Real.exp (-2 * α * l)) < a l ω} := by
        intro ω hω
        have hω' : ENNReal.ofReal (K' * Real.exp (-α * l)) < ENNReal.ofReal M * a l ω := hω
        by_contra hcon
        have h1 : a l ω ≤ ENNReal.ofReal (K * Real.exp (-2 * α * l)) := not_lt.1 hcon
        have h3 : ENNReal.ofReal M * a l ω ≤ ENNReal.ofReal (K' * Real.exp (-α * l)) := by
          refine (mul_le_mul' le_rfl h1).trans ?_
          rw [← ENNReal.ofReal_mul hM]
          refine ENNReal.ofReal_le_ofReal ?_
          calc M * (K * Real.exp (-2 * α * l)) = M * K * Real.exp (-2 * α * l) := by ring
            _ ≤ M * K * Real.exp (-α * l) :=
                mul_le_mul_of_nonneg_left (hexp_α l) (mul_nonneg hM hK0.le)
            _ ≤ K' * Real.exp (-α * l) :=
                mul_le_mul_of_nonneg_right hK'M (Real.exp_pos _).le
        exact absurd hω' (not_lt.2 h3)
      refine (measure_mono hsub).trans ((htail_a l le_rfl).trans ?_)
      refine ENNReal.ofReal_le_ofReal ?_
      exact (mul_le_mul_of_nonneg_left (hexp_b l) hK0.le).trans
        (mul_le_mul_of_nonneg_right hK'K (Real.exp_pos _).le)
  -- crude moments of the terms
  have hmomΔ : ∀ l, l < j + 1 → ∫⁻ ω, Δ l ω ^ p₀ ∂μ ≤ ENNReal.ofReal (K' * Real.exp (A * l)) := by
    intro l hl
    rcases Nat.lt_succ_iff_lt_or_eq.1 hl with hlj | rfl
    · rw [hΔlt l hlj]
      refine (hmom l hlj).trans (ENNReal.ofReal_le_ofReal ?_)
      exact mul_le_mul_of_nonneg_right hK'K (Real.exp_pos _).le
    · rw [hΔj]
      have h1 : ∀ ω, (ENNReal.ofReal M * a l ω) ^ p₀ = ENNReal.ofReal (M ^ p₀) * a l ω ^ p₀ := by
        intro ω
        rw [ENNReal.mul_rpow_of_nonneg _ _ hp₀.le, ENNReal.ofReal_rpow_of_nonneg hM hp₀.le]
      simp only [h1]
      rw [lintegral_const_mul _ ((ha l).pow_const p₀)]
      refine (mul_le_mul' le_rfl hmom_j).trans ?_
      rw [← ENNReal.ofReal_mul hMp]
      refine ENNReal.ofReal_le_ofReal ?_
      calc M ^ p₀ * (K * Real.exp (A * l)) = M ^ p₀ * K * Real.exp (A * l) := by ring
        _ ≤ K' * Real.exp (A * l) := mul_le_mul_of_nonneg_right hK'Mp (Real.exp_pos _).le
  -- conclusion
  have hfin := hmain μ (j + 1) Δ hΔmeas htail hmomΔ
  refine (lintegral_mono fun ω => ?_).trans hfin
  refine ENNReal.rpow_le_rpow ?_ hp.le
  rw [Finset.sum_range_succ, hΔj, add_comm]
  refine (hSle ω).trans (add_le_add le_rfl (le_of_eq ?_))
  refine Finset.sum_congr rfl fun l hl => ?_
  rw [hΔlt l (Finset.mem_range.1 hl)]

end RationalBilliards
