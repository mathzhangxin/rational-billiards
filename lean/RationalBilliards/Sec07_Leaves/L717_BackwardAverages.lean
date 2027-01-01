/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec07_Leaves.L717_NegativeExponent

/-!
# Corollary 4.5 for the discrete backward averages of a label

The step `r = 1`, `α < 0` of Lemma 7.17 averages over the integer times (tex 2823–2825).
`backAvg_of_hgen`: these averages converge for almost every label, from the continuous averages of
Corollary 4.5 and the ergodicity of `μ`, by the interpolation of Lemma 2.3 (tex 934–938).
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups Matrix CompactlySupported BoundedContinuousFunction

set_option linter.unusedSectionVars false

namespace RationalBilliards
namespace Sat6L717

section Abstract

attribute [local irreducible] SL2.aSL

variable {Y : Type*} [TopologicalSpace Y] [MulAction SL(2, ℝ) Y] [ContinuousSMul SL(2, ℝ) Y]

/-- "`‖h ∘ a_s - h‖ → 0` as `s → 0` by compact support" -/
theorem unif_aSL_of_compact {h : Y → ℝ} (hh : Continuous h) {K : Set Y} (hK : IsCompact K)
    (h0 : ∀ y ∉ K, h y = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ s : ℝ, |s| ≤ δ → ∀ y, |h (SL2.aSL s • y) - h y| ≤ ε := by
  obtain ⟨F, hF⟩ : ∃ F : ℝ × Y → ℝ, ∀ s y, F (s, y) = |h (SL2.aSL s • y) - h y| :=
    ⟨fun p => |h (SL2.aSL p.1 • p.2) - h p.2|, fun _ _ => rfl⟩
  have hc : Continuous F := by
    have e : F = fun p : ℝ × Y => |h (SL2.aSL p.1 • p.2) - h p.2| := funext fun p => hF p.1 p.2
    rw [e]
    exact ((hh.comp ((SL2.continuous_aSL.comp continuous_fst).smul continuous_snd)).sub
      (hh.comp continuous_snd)).abs
  have hopen : IsOpen {p : ℝ × Y | F p < ε} := isOpen_lt hc continuous_const
  have hsub : ({(0 : ℝ)} : Set ℝ) ×ˢ K ⊆ {p : ℝ × Y | F p < ε} := by
    rintro ⟨s, y⟩ ⟨hs, -⟩
    have hs0 : s = 0 := hs
    show F (s, y) < ε
    rw [hF, hs0, SL2.aSL_zero, one_smul, sub_self, abs_zero]
    exact hε
  obtain ⟨U, V, hU, -, hU0, hKV, hUV⟩ := generalized_tube_lemma isCompact_singleton hK hopen hsub
  obtain ⟨r, hr, hrU⟩ := Metric.isOpen_iff.1 hU 0 (hU0 rfl)
  have key : ∀ s : ℝ, |s| < r → ∀ y ∈ K, |h (SL2.aSL s • y) - h y| < ε := fun s hs y hy => by
    have hsU : s ∈ U := hrU (by rw [Metric.mem_ball, Real.dist_eq, sub_zero]; exact hs)
    have h1 : F (s, y) < ε := hUV (Set.mk_mem_prod hsU (hKV hy))
    rwa [hF] at h1
  refine ⟨r / 2, half_pos hr, fun s hs y => ?_⟩
  have hs' : |s| < r := lt_of_le_of_lt hs (half_lt_self hr)
  by_cases hy : y ∈ K
  · exact (key s hs' y hy).le
  · by_cases hy' : SL2.aSL s • y ∈ K
    · have := key (-s) (by rwa [abs_neg]) _ hy'
      rw [← mul_smul, SL2.aSL_mul, neg_add_cancel, SL2.aSL_zero, one_smul, abs_sub_comm] at this
      exact this.le
    · rw [h0 y hy, h0 _ hy', sub_zero, abs_zero]
      exact hε.le

variable [MeasurableSpace Y] [BorelSpace Y]

/-- shifting the summation window by `m` costs `2 b m` -/
lemma abs_sum_shift_le {u : ℤ → ℝ} {b : ℝ} (hu : ∀ k, |u k| ≤ b) (N m : ℕ) :
    |∑ i ∈ Finset.range N, u ((i : ℤ) + 1 - m) - ∑ i ∈ Finset.range N, u ((i : ℤ) + 1)| ≤
      2 * b * m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h1 : ∑ i ∈ Finset.range N, u ((i : ℤ) + 1 - m) -
        ∑ i ∈ Finset.range N, u ((i : ℤ) + 1 - (m + 1 : ℕ)) = u ((N : ℤ) - m) - u (0 - m) := by
      rw [← Finset.sum_sub_distrib]
      have := Finset.sum_range_sub (fun i : ℕ => u ((i : ℤ) - m)) N
      simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero] at this
      rw [← this]
      refine Finset.sum_congr rfl fun i _ => ?_
      congr 2
      push_cast
      ring
    have h2 := abs_le.1 (hu ((N : ℤ) - m))
    have h3 := abs_le.1 (hu (0 - m))
    have h4 := abs_le.1 ih
    push_cast at h1 ⊢
    rw [abs_le]
    constructor <;> nlinarith

set_option maxHeartbeats 400000 in
/-- **From continuous to discrete backward averages** (tex 934-938). -/
theorem tendsto_nat_of_real {μ η : Measure Y} [IsProbabilityMeasure μ] [IsProbabilityMeasure η]
    (herg : Ergodic (fun y : Y => SL2.aSL 1 • y) μ)
    (hgen : ∀ f : Y →ᵇ ℝ, Tendsto (fun T : ℝ =>
      (∫ t in (0 : ℝ)..T, ∫ x, f (SL2.aSL (-t) • x) ∂η) / T) atTop (𝓝 (∫ x, f x ∂μ)))
    {h : Y → ℝ} (hh : Continuous h) {K : Set Y} (hK : IsCompact K) (h0 : ∀ y ∉ K, h y = 0)
    {b : ℝ} (hb : ∀ y, |h y| ≤ b) :
    Tendsto (fun N : ℕ => (∑ i ∈ Finset.range N, ∫ x, h (SL2.aSL (-((i : ℝ) + 1)) • x) ∂η) / N)
      atTop (𝓝 (∫ x, h x ∂μ)) := by
  set T : Y → Y := fun y => SL2.aSL 1 • y with hT
  set c := ∫ y, h y ∂μ with hc
  have hT_iter : ∀ (m : ℕ) (y : Y), T^[m] y = SL2.aSL (m : ℝ) • y := by
    intro m
    induction m with
    | zero => intro y; simp [SL2.aSL_zero]
    | succ m ih =>
      intro y
      rw [Function.iterate_succ_apply', ih, hT]
      simp only [← mul_smul, SL2.aSL_mul]
      congr 2
      push_cast
      ring
  have hactc : Continuous fun p : ℝ × Y => SL2.aSL (-p.1) • p.2 :=
    (SL2.continuous_aSL.comp continuous_fst.neg).smul continuous_snd
  have hcs : ∀ g : SL(2, ℝ), Continuous fun y : Y => g • y := fun g => continuous_const_smul g
  have hc_le : |c| ≤ b := by
    have := norm_integral_le_of_norm_le_const (μ := μ) (C := b)
      (ae_of_all _ fun y => by rw [Real.norm_eq_abs]; exact hb y)
    simpa [Real.norm_eq_abs] using this
  have hb0 : 0 ≤ b := (abs_nonneg _).trans hc_le
  -- the Birkhoff averages and the function `g`
  set S : ℕ → Y → ℝ := fun M => birkhoffAverage ℝ T h M with hS
  have hSe : ∀ M y, S M y = (M : ℝ)⁻¹ * ∑ m ∈ Finset.range M, h (SL2.aSL (m : ℝ) • y) := by
    intro M y
    simp only [hS, birkhoffAverage, birkhoffSum, smul_eq_mul, hT_iter]
  have hSc : ∀ M, Continuous (S M) := by
    intro M
    have : S M = fun y => (M : ℝ)⁻¹ * ∑ m ∈ Finset.range M, h (SL2.aSL (m : ℝ) • y) :=
      funext (hSe M)
    rw [this]
    have e : Continuous fun y : Y => ∑ m ∈ Finset.range M, h (SL2.aSL (m : ℝ) • y) :=
      continuous_finsetSum (Finset.range M) fun m _ => hh.comp (hcs (SL2.aSL (m : ℝ)))
    exact continuous_const.mul e
  have hSb : ∀ M y, |S M y| ≤ b := fun M y => abs_birkhoffAverage_le hb M y
  set g : ℕ → Y → ℝ := fun M y => |S M y - c| with hg
  have hgc : ∀ M, Continuous (g M) := fun M => ((hSc M).sub continuous_const).abs
  have hg0 : ∀ M y, 0 ≤ g M y := fun M y => abs_nonneg _
  have hgb : ∀ M y, |g M y| ≤ 2 * b := fun M y => by
    rw [abs_of_nonneg (hg0 M y)]
    refine (abs_sub _ _).trans ?_
    linarith [hSb M y]
  have hbint : ∀ (ρ : Measure Y) [IsProbabilityMeasure ρ] (f : Y → ℝ) (C : ℝ), Continuous f →
      (∀ y, |f y| ≤ C) → Integrable f ρ := fun ρ _ f C hf hC =>
    Integrable.of_bound hf.measurable.aestronglyMeasurable C (ae_of_all _ fun y => by
      rw [Real.norm_eq_abs]; exact hC y)
  -- mean ergodic theorem in `L¹`
  have hL1 : Tendsto (fun M => ∫ y, g M y ∂μ) atTop (𝓝 0) := by
    have hbirk := ae_tendsto_birkhoffAverage_integral herg (hbint μ h b hh hb)
    have := tendsto_integral_of_dominated_convergence (μ := μ) (F := fun M y => g M y)
      (f := fun _ => (0 : ℝ)) (fun _ => 2 * b)
      (fun M => (hgc M).measurable.aestronglyMeasurable) (integrable_const _)
      (fun M => ae_of_all _ fun y => by rw [Real.norm_eq_abs]; exact hgb M y)
      (hbirk.mono fun y hy => by
        have := (hy.sub_const c).abs
        rwa [sub_self, abs_zero] at this)
    simpa using this
  -- the integrals along the orbit of `η`
  set u : ℤ → ℝ := fun k => ∫ x, h (SL2.aSL (-(k : ℝ)) • x) ∂η with hu
  have hub : ∀ k, |u k| ≤ b := fun k => by
    have := norm_integral_le_of_norm_le_const (μ := η) (C := b)
      (f := fun x => h (SL2.aSL (-(k : ℝ)) • x))
      (ae_of_all _ fun y => by rw [Real.norm_eq_abs]; exact hb _)
    simpa [Real.norm_eq_abs] using this
  set G : ℕ → ℝ → ℝ := fun M t => ∫ x, g M (SL2.aSL (-t) • x) ∂η with hG
  have hGc : ∀ M, Continuous (G M) := fun M => by
    refine continuous_of_dominated (bound := fun _ => 2 * b)
      (fun t => ((hgc M).comp (hcs _)).measurable.aestronglyMeasurable)
      (fun t => ae_of_all _ fun y => by rw [Real.norm_eq_abs]; exact hgb M _)
      (integrable_const _) (ae_of_all _ fun x => ?_)
    exact (hgc M).comp (hactc.comp (continuous_id.prodMk continuous_const))
  have hG0 : ∀ M t, 0 ≤ G M t := fun M t => integral_nonneg fun x => hg0 M _
  -- the discrete averages of `S_M h`
  have hSu : ∀ (M i : ℕ), ∫ x, S M (SL2.aSL (-((i : ℝ) + 1)) • x) ∂η =
      (M : ℝ)⁻¹ * ∑ m ∈ Finset.range M, u ((i : ℤ) + 1 - m) := by
    intro M i
    simp only [hSe]
    rw [integral_const_mul, integral_finsetSum _ fun (m : ℕ) _ =>
      hbint η (fun x => h (SL2.aSL (m : ℝ) • SL2.aSL (-((i : ℝ) + 1)) • x)) b
        (hh.comp ((hcs (SL2.aSL (m : ℝ))).comp (hcs (SL2.aSL (-((i : ℝ) + 1)))))) fun y => hb _]
    congr 1
    refine Finset.sum_congr rfl fun m _ => ?_
    simp only [hu, ← mul_smul, SL2.aSL_mul]
    congr 1
    funext x
    congr 3
    push_cast
    ring
  -- the first comparison
  have hA : ∀ (M N : ℕ), 0 < M → 0 < N →
      |(∑ i ∈ Finset.range N, u ((i : ℤ) + 1)) / N - c| ≤
        (∑ i ∈ Finset.range N, G M ((i : ℝ) + 1)) / N + 2 * b * M / N := by
    intro M N hM hN
    have hMr : (0 : ℝ) < M := Nat.cast_pos.2 hM
    have hNr : (0 : ℝ) < N := Nat.cast_pos.2 hN
    set A := ∑ i ∈ Finset.range N, u ((i : ℤ) + 1) with hAdef
    set B := ∑ i ∈ Finset.range N, ∫ x, S M (SL2.aSL (-((i : ℝ) + 1)) • x) ∂η with hBdef
    have h1 : |B - A| ≤ 2 * b * M := by
      have e : B - A = (M : ℝ)⁻¹ * ∑ m ∈ Finset.range M,
          (∑ i ∈ Finset.range N, u ((i : ℤ) + 1 - m) - A) := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_sub,
          ← mul_assoc, inv_mul_cancel₀ hMr.ne', one_mul, hBdef, Finset.sum_comm]
        congr 1
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => hSu M i
      rw [e, abs_mul, abs_of_nonneg (inv_nonneg.2 hMr.le), inv_mul_le_iff₀ hMr]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ m ∈ Finset.range M, |∑ i ∈ Finset.range N, u ((i : ℤ) + 1 - m) - A|
          ≤ ∑ m ∈ Finset.range M, 2 * b * M := Finset.sum_le_sum fun m hm => by
            refine (abs_sum_shift_le hub N m).trans ?_
            have : (m : ℝ) ≤ M := Nat.cast_le.2 (Finset.mem_range.1 hm).le
            nlinarith
        _ = M * (2 * b * M) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have h2 : |B - N * c| ≤ ∑ i ∈ Finset.range N, G M ((i : ℝ) + 1) := by
      have e : B - N * c = ∑ i ∈ Finset.range N,
          ∫ x, (S M (SL2.aSL (-((i : ℝ) + 1)) • x) - c) ∂η := by
        have : ∀ i : ℕ, ∫ x, (S M (SL2.aSL (-((i : ℝ) + 1)) • x) - c) ∂η =
            ∫ x, S M (SL2.aSL (-((i : ℝ) + 1)) • x) ∂η - c := fun i => by
          rw [integral_sub (hbint η (fun x => S M (SL2.aSL (-((i : ℝ) + 1)) • x)) b
            ((hSc M).comp (hcs _)) fun y => hSb M _)
            (integrable_const c)]
          simp
        simp only [this]
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      rw [e]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      exact abs_integral_le_integral_abs
    have h3 : A / N - c = (A - N * c) / N := by field_simp
    rw [h3, abs_div, abs_of_pos hNr, ← add_div]
    refine div_le_div_of_nonneg_right ?_ hNr.le
    have h4 : A - N * c = (B - N * c) - (B - A) := by ring
    rw [h4]
    refine (abs_sub _ _).trans ?_
    linarith
  -- the second comparison
  have hBB : ∀ {ε δ : ℝ}, 0 < δ → δ ≤ 1 →
      (∀ s : ℝ, |s| ≤ δ → ∀ y, |h (SL2.aSL s • y) - h y| ≤ ε) → ∀ (M N : ℕ), 0 < M →
      δ * ∑ i ∈ Finset.range N, G M ((i : ℝ) + 1) ≤
        (∫ t in (0 : ℝ)..((N : ℝ) + 1), G M t) + N * (δ * ε) := by
    intro ε δ hδ hδ1 hu' M N hM
    have hMr : (0 : ℝ) < M := Nat.cast_pos.2 hM
    have hSs : ∀ s : ℝ, |s| ≤ δ → ∀ y, |S M (SL2.aSL s • y) - S M y| ≤ ε := by
      intro s hs y
      rw [hSe, hSe, ← mul_sub, ← Finset.sum_sub_distrib, abs_mul,
        abs_of_nonneg (inv_nonneg.2 hMr.le), inv_mul_le_iff₀ hMr]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ m ∈ Finset.range M, |h (SL2.aSL (m : ℝ) • SL2.aSL s • y) -
            h (SL2.aSL (m : ℝ) • y)| ≤ ∑ m ∈ Finset.range M, ε :=
            Finset.sum_le_sum fun m _ => by
              have e : SL2.aSL (m : ℝ) • SL2.aSL s • y = SL2.aSL s • SL2.aSL (m : ℝ) • y := by
                rw [← mul_smul, ← mul_smul, SL2.aSL_mul, SL2.aSL_mul, add_comm]
              rw [e]
              exact hu' s hs _
        _ = M * ε := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hGs : ∀ t s : ℝ, 0 ≤ s → s ≤ δ → G M t ≤ G M (t + s) + ε := by
      intro t s hs0 hs1
      have e1 : G M (t + s) + ε = ∫ x, (g M (SL2.aSL (-(t + s)) • x) + ε) ∂η := by
        rw [integral_add (hbint η (fun x => g M (SL2.aSL (-(t + s)) • x)) (2 * b)
          ((hgc M).comp (hcs _)) fun y => hgb M _)
          (integrable_const ε), integral_const, probReal_univ, one_smul]
      rw [e1]
      refine integral_mono (hbint η _ (2 * b) ((hgc M).comp (hcs _)) fun y => hgb M _)
        ((hbint η _ (2 * b) ((hgc M).comp (hcs _)) fun y => hgb M _).add (integrable_const ε))
        fun x => ?_
      have h1 := hSs (-s) (by rw [abs_neg, abs_of_nonneg hs0]; exact hs1) (SL2.aSL (-t) • x)
      have e2 : SL2.aSL (-s) • SL2.aSL (-t) • x = SL2.aSL (-(t + s)) • x := by
        rw [← mul_smul, SL2.aSL_mul]
        congr 2
        ring
      rw [e2] at h1
      show |S M (SL2.aSL (-t) • x) - c| ≤ |S M (SL2.aSL (-(t + s)) • x) - c| + ε
      have h2 := abs_sub_abs_le_abs_sub (S M (SL2.aSL (-t) • x) - c)
        (S M (SL2.aSL (-(t + s)) • x) - c)
      rw [sub_sub_sub_cancel_right,
        abs_sub_comm (S M (SL2.aSL (-t) • x)) (S M (SL2.aSL (-(t + s)) • x))] at h2
      linarith
    have hint : ∀ a a' : ℝ, IntervalIntegrable (G M) volume a a' := fun a a' =>
      (hGc M).intervalIntegrable a a'
    have hstep : ∀ i : ℕ, δ * G M ((i : ℝ) + 1) ≤
        (∫ t in ((i : ℝ) + 1)..((i : ℝ) + 1 + 1), G M t) + δ * ε := by
      intro i
      have h1 : ∫ _t in ((i : ℝ) + 1)..((i : ℝ) + 1 + δ), (G M ((i : ℝ) + 1) - ε) ≤
          ∫ t in ((i : ℝ) + 1)..((i : ℝ) + 1 + δ), G M t := by
        refine intervalIntegral.integral_mono_on (by linarith)
          intervalIntegrable_const (hint _ _) fun t ht => ?_
        have := hGs ((i : ℝ) + 1) (t - ((i : ℝ) + 1)) (by linarith [ht.1]) (by linarith [ht.2])
        rw [add_sub_cancel] at this
        linarith
      rw [intervalIntegral.integral_const, smul_eq_mul, add_sub_cancel_left] at h1
      have h2 := intervalIntegral.integral_add_adjacent_intervals
        (hint ((i : ℝ) + 1) ((i : ℝ) + 1 + δ)) (hint ((i : ℝ) + 1 + δ) ((i : ℝ) + 1 + 1))
      have h3 : 0 ≤ ∫ t in ((i : ℝ) + 1 + δ)..((i : ℝ) + 1 + 1), G M t :=
        intervalIntegral.integral_nonneg (by linarith) fun t _ => hG0 M t
      nlinarith
    rw [Finset.mul_sum]
    have h1 : ∑ i ∈ Finset.range N, δ * G M ((i : ℝ) + 1) ≤
        (∫ t in (1 : ℝ)..((N : ℝ) + 1), G M t) + N * (δ * ε) := by
      refine (Finset.sum_le_sum fun i _ => hstep i).trans (le_of_eq ?_)
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      congr 1
      have := intervalIntegral.sum_integral_adjacent_intervals (f := G M) (μ := volume)
        (a := fun i : ℕ => (i : ℝ) + 1) (n := N) fun k _ => hint _ _
      simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, zero_add] at this
      exact this
    have h2 := intervalIntegral.integral_add_adjacent_intervals (hint 0 1) (hint 1 ((N : ℝ) + 1))
    have h3 : 0 ≤ ∫ t in (0 : ℝ)..1, G M t :=
      intervalIntegral.integral_nonneg zero_le_one fun t _ => hG0 M t
    linarith
  -- the conclusion
  have hgoal : ∀ N : ℕ, (∑ i ∈ Finset.range N, ∫ x, h (SL2.aSL (-((i : ℝ) + 1)) • x) ∂η) / N =
      (∑ i ∈ Finset.range N, u ((i : ℤ) + 1)) / N := by
    intro N
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [hu]
    push_cast
    rfl
  simp only [hgoal]
  rw [Metric.tendsto_atTop]
  intro ε₀ hε₀
  set ε := ε₀ / 4 with hεdef
  have hε : 0 < ε := by positivity
  obtain ⟨δ₀, hδ₀, hunif⟩ := unif_aSL_of_compact hh hK h0 hε
  set δ := min δ₀ 1 with hδdef
  have hδ : 0 < δ := lt_min hδ₀ one_pos
  have hunif' : ∀ s : ℝ, |s| ≤ δ → ∀ y, |h (SL2.aSL s • y) - h y| ≤ ε := fun s hs =>
    hunif s (hs.trans (min_le_left _ _))
  obtain ⟨M, hM, hMε⟩ : ∃ M : ℕ, 0 < M ∧ ∫ y, g M y ∂μ < δ * ε := by
    have h1 := (hL1.eventually (gt_mem_nhds (mul_pos hδ hε))).and (eventually_gt_atTop 0)
    obtain ⟨M, h2, h3⟩ := h1.exists
    exact ⟨M, h3, h2⟩
  have hlim : Tendsto (fun N : ℕ => (∫ t in (0 : ℝ)..((N : ℝ) + 1), G M t) / N) atTop
      (𝓝 (∫ y, g M y ∂μ)) := by
    have h1 := (hgen (BoundedContinuousFunction.ofNormedAddCommGroup (g M) (hgc M) (2 * b)
      fun y => by rw [Real.norm_eq_abs]; exact hgb M y)).comp
        (tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop)
    have h2 : Tendsto (fun N : ℕ => ((N : ℝ) + 1) / N) atTop (𝓝 1) := by
      have := (tendsto_const_nhds (x := (1 : ℝ))).add (tendsto_const_div_atTop_nhds_zero_nat 1)
      rw [add_zero] at this
      refine this.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with n hn
      have : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
      field_simp
    have h3 := h1.mul h2
    rw [mul_one] at h3
    refine h3.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
    have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
    simp only [Function.comp_apply, BoundedContinuousFunction.coe_ofNormedAddCommGroup]
    show (∫ t in (0 : ℝ)..((n : ℝ) + 1), G M t) / ((n : ℝ) + 1) * (((n : ℝ) + 1) / n) = _
    field_simp
  have hev1 := hlim.eventually (gt_mem_nhds hMε)
  have hev2 := (tendsto_const_div_atTop_nhds_zero_nat (2 * b * M)).eventually (gt_mem_nhds hε)
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 (hev1.and (hev2.and (eventually_gt_atTop 0)))
  refine ⟨N₀, fun N hN => ?_⟩
  obtain ⟨e1, e2, e3⟩ := hN₀ N hN
  have hNr : (0 : ℝ) < N := Nat.cast_pos.2 e3
  rw [Real.dist_eq]
  refine (hA M N hM e3).trans_lt ?_
  have h5 := hBB hδ (min_le_right _ _) hunif' M N hM
  have h6 : (∑ i ∈ Finset.range N, G M ((i : ℝ) + 1)) / N ≤ 2 * ε := by
    rw [div_lt_iff₀ hNr] at e1
    rw [div_le_iff₀ hNr]
    refine le_of_mul_le_mul_left ?_ hδ
    nlinarith
  have : (4 : ℝ) * ε = ε₀ := by rw [hεdef]; ring
  linarith

end Abstract

end Sat6L717

namespace Thm18
namespace Sat6L717

open Dynamics Moduli GeomCoords StratumInputs Sheets717
open _root_.RationalBilliards.Sat6L717

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {𝔐 : SurfaceModel g κ A} {μ : Measure (unitAreaLocus A)}
  {I : StratumInputs 𝔐 μ}

/-- **`BackAvg` is a consequence of Corollary 4.5 for the label** (`hgen`, tex 1605-1619: the
continuous averages) and the `SL(2, ℝ)`-ergodicity of the affine measure `μ`. -/
theorem backAvg_of_hgen {η : Measure (unitAreaLocus A)} [IsProbabilityMeasure η]
    [IsProbabilityMeasure μ] (hμerg : ErgodicSMul SL(2, ℝ) (unitAreaLocus A) μ)
    (hgen : ∀ f : unitAreaLocus A →ᵇ ℝ, Tendsto (fun T : ℝ =>
      (∫ t in (0 : ℝ)..T, ∫ x, f (SL2.aSL (-t) • x) ∂η) / T) atTop (𝓝 (∫ x, f x ∂μ))) :
    BackAvg I η := by
  intro f _
  have : LocallyCompactSpace (unitAreaLocus A) := locallyCompact_base (κ := κ) (g := g)
  have : TopologicalSpace.MetrizableSpace (unitAreaLocus A) :=
    TopologicalSpace.metrizableSpace_of_t3_secondCountable _
  have hK : IsCompact (tsupport f) := f.hasCompactSupport
  obtain ⟨b, hb⟩ := f.continuous.bounded_above_of_compact_support f.hasCompactSupport
  exact tendsto_nat_of_real (ergodic_aSL_one μ) hgen f.continuous hK
    (fun y hy => image_eq_zero_of_notMem_tsupport hy)
    (b := b) fun y => by rw [← Real.norm_eq_abs]; exact hb y

end Sat6L717
end Thm18
end RationalBilliards
