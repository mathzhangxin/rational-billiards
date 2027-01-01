/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-!
# Elementary asymptotic lemmas

Real-analysis steps of the paper that do not involve any geometry.

* `tendsto_div_sq_of_abs_sub_le` — the last step of the proof of Theorem 1.4 (Section 14.3):
  a bounded error does not change a quadratic asymptotic.
* `not_powerSaving_of_excess` — the "in particular" clause of Theorem 1.8.
* `majorant` — Lemma 15.12 (a regular majorant), items (i)–(iv).
-/

open Filter Topology Real

namespace RationalBilliards

/-- If `|f R - g R / k| ≤ K` for all `R` and `g R / R^2 → c`, then `f R / R^2 → c / k`.
This is the deduction of Theorem 1.4 from Theorem 1.3 and Proposition 14.3 (unfolding). -/
theorem tendsto_div_sq_of_abs_sub_le {f g : ℝ → ℝ} {k K c : ℝ}
    (hfg : ∀ R, |f R - g R / k| ≤ K) (hg : Tendsto (fun R => g R / R ^ 2) atTop (𝓝 c)) :
    Tendsto (fun R => f R / R ^ 2) atTop (𝓝 (c / k)) := by
  have h1 : Tendsto (fun R => g R / R ^ 2 / k) atTop (𝓝 (c / k)) := hg.div_const k
  have h2 : Tendsto (fun R : ℝ => (f R - g R / k) / R ^ 2) atTop (𝓝 0) := by
    have hK : Tendsto (fun R : ℝ => K / R ^ 2) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := K)).div_atTop
        (tendsto_pow_atTop (two_ne_zero) |>.comp tendsto_id)
    have hK' : Tendsto (fun R : ℝ => -(K / R ^ 2)) atTop (𝓝 0) := by simpa using hK.neg
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hK' hK ?_ ?_
    · filter_upwards [eventually_gt_atTop 0] with R hR
      have := (abs_le.1 (hfg R)).1
      rw [neg_le, ← neg_div]
      have hR2 : 0 < R ^ 2 := by positivity
      rw [div_le_div_iff_of_pos_right hR2]; linarith
    · filter_upwards [eventually_gt_atTop 0] with R hR
      have := (abs_le.1 (hfg R)).2
      have hR2 : 0 < R ^ 2 := by positivity
      exact div_le_div_of_nonneg_right this hR2.le
  have := h1.add h2
  simp only [add_zero] at this
  refine this.congr' ?_
  filter_upwards with R
  ring

/-- The last clause of Theorem 1.8: a quadratic count whose only possible limit is `c₀`
and which exceeds `(c₀ + 1/m) 4^m` at `R = 2^m` for infinitely many `m` has no power saving. -/
theorem not_powerSaving_of_excess {N : ℝ → ℝ} {c₀ : ℝ}
    (hlim : ∀ C, Tendsto (fun R => N R / R ^ 2) atTop (𝓝 C) → C = c₀)
    (hexc : ∃ᶠ m : ℕ in atTop, N (2 ^ m) > (c₀ + 1 / m) * 4 ^ m) :
    ¬ ∃ C δ : ℝ, 0 < δ ∧
      (fun R => N R - C * R ^ 2) =O[atTop] (fun R => R ^ (2 - δ)) := by
  rintro ⟨C, δ, hδ, hO⟩
  -- Step 1: `N R / R^2 - C = O(R^{-δ})`.
  obtain ⟨K, hK⟩ := hO.bound
  have hK' : ∀ᶠ R : ℝ in atTop, |N R / R ^ 2 - C| ≤ |K| * R ^ (-δ) := by
    filter_upwards [hK, eventually_gt_atTop 0] with R hR hRpos
    have hR2 : 0 < R ^ 2 := by positivity
    have e : N R / R ^ 2 - C = (N R - C * R ^ 2) / R ^ 2 := by field_simp
    rw [e, abs_div, abs_of_pos hR2, div_le_iff₀ hR2]
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hRpos _)] at hR
    have : R ^ (2 - δ) = R ^ (-δ) * R ^ 2 := by
      rw [← Real.rpow_natCast R 2, ← Real.rpow_add hRpos]; norm_num; ring_nf
    calc |N R - C * R ^ 2| ≤ K * R ^ (2 - δ) := hR
      _ ≤ |K| * R ^ (2 - δ) := by
        gcongr; exact le_abs_self K
      _ = |K| * R ^ (-δ) * R ^ 2 := by rw [this]; ring
  have hdecay : Tendsto (fun R : ℝ => |K| * R ^ (-δ)) atTop (𝓝 0) := by
    simpa using (tendsto_rpow_neg_atTop hδ).const_mul |K|
  -- Step 2: hence `N R / R^2 → C`, so `C = c₀`.
  have hconv : Tendsto (fun R => N R / R ^ 2) atTop (𝓝 C) := by
    have : Tendsto (fun R => N R / R ^ 2 - C) atTop (𝓝 0) := by
      refine squeeze_zero_norm' ?_ hdecay
      simpa [Real.norm_eq_abs] using hK'
    simpa using this.add_const C
  have hC := hlim C hconv
  subst hC
  -- Step 3: along `R = 2^m` the error `|K| 2^{-mδ}` is eventually `< 1/m`.
  have h2m : Tendsto (fun m : ℕ => (2 : ℝ) ^ m) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt one_lt_two
  have hev := h2m.eventually hK'
  have hsmall : ∀ᶠ m : ℕ in atTop, |K| * ((2 : ℝ) ^ m) ^ (-δ) < 1 / m := by
    -- `m · 2^{-mδ} → 0`
    have hlim0 : Tendsto (fun m : ℕ => (m : ℝ) * (|K| * ((2 : ℝ) ^ m) ^ (-δ))) atTop (𝓝 0) := by
      have hb : (0 : ℝ) < 2 ^ δ := by positivity
      have hb1 : 1 < (2 : ℝ) ^ δ := Real.one_lt_rpow one_lt_two hδ
      have key : ∀ m : ℕ, ((2 : ℝ) ^ m) ^ (-δ) = ((2 : ℝ) ^ δ)⁻¹ ^ m := by
        intro m
        rw [Real.rpow_neg (by positivity), ← Real.rpow_pow_comm (by norm_num), inv_pow]
      simp_rw [key]
      have hr : ((2 : ℝ) ^ δ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hb1
      have hr0 : 0 ≤ ((2 : ℝ) ^ δ)⁻¹ := by positivity
      have := (tendsto_self_mul_const_pow_of_lt_one hr0 hr).const_mul |K|
      simpa [mul_comm, mul_left_comm, mul_assoc] using this
    filter_upwards [hlim0.eventually (gt_mem_nhds one_pos), eventually_gt_atTop 0] with m hm hm0
    have hm' : (0 : ℝ) < m := by exact_mod_cast hm0
    rw [lt_div_iff₀ hm']; linarith
  obtain ⟨m, hm1, hm2, hm3⟩ := (hexc.and_eventually (hev.and hsmall)).exists
  have h4 : ((2 : ℝ) ^ m) ^ 2 = 4 ^ m := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have hpos : (0 : ℝ) < 4 ^ m := by positivity
  rw [h4] at hm2
  have := (abs_le.1 hm2).2
  have h5 : N (2 ^ m) / 4 ^ m > C + 1 / m := by rw [gt_iff_lt, lt_div_iff₀ hpos]; linarith
  linarith

/-! ### Lemma 15.12: a regular majorant -/

/-- The majorant `r(R) = sup_{t ≥ 1} ρ(t) min(1, t/R)` of Lemma 15.12. -/
noncomputable def majorant (ρ : ℝ → ℝ) (R : ℝ) : ℝ :=
  ⨆ t : Set.Ici (1 : ℝ), ρ t * min 1 (t / R)

section Majorant

variable {ρ : ℝ → ℝ} (hρ : ∀ t, 1 ≤ t → 0 < ρ t ∧ ρ t ≤ 1)
include hρ

lemma majorant_bdd (R : ℝ) (hR : 0 < R) :
    BddAbove (Set.range fun t : Set.Ici (1 : ℝ) => ρ t * min 1 (t / R)) := by
  refine ⟨1, ?_⟩
  rintro _ ⟨t, rfl⟩
  have h := hρ t t.2
  have h1 : min 1 ((t : ℝ) / R) ≤ 1 := min_le_left _ _
  have h2 : 0 ≤ min 1 ((t : ℝ) / R) :=
    le_min zero_le_one (div_nonneg (by linarith [Set.mem_Ici.1 t.2]) hR.le)
  nlinarith

lemma le_majorant (R : ℝ) (hR : 0 < R) (t : ℝ) (ht : 1 ≤ t) :
    ρ t * min 1 (t / R) ≤ majorant ρ R :=
  le_ciSup (f := fun t : Set.Ici (1 : ℝ) => ρ t * min 1 (t / R)) (majorant_bdd hρ R hR) ⟨t, ht⟩

lemma majorant_le_one (R : ℝ) (hR : 0 < R) : majorant ρ R ≤ 1 := by
  refine ciSup_le fun t => ?_
  have h := hρ t t.2
  have h1 : min 1 ((t : ℝ) / R) ≤ 1 := min_le_left _ _
  have h2 : 0 ≤ min 1 ((t : ℝ) / R) :=
    le_min zero_le_one (div_nonneg (by linarith [Set.mem_Ici.1 t.2]) hR.le)
  nlinarith

/-- Lemma 15.12 (iv): `r(R) ≥ ρ(1)/R` for `R ≥ 1`. -/
lemma majorant_ge_inv (R : ℝ) (hR : 1 ≤ R) : ρ 1 / R ≤ majorant ρ R := by
  have := le_majorant hρ R (by linarith) 1 le_rfl
  have hm : min 1 (1 / R) = 1 / R := min_eq_right (by rw [div_le_one (by linarith)]; exact hR)
  rw [hm] at this
  rwa [mul_one_div] at this

/-- Lemma 15.12 (i): `0 < r ≤ 1` on `[1, ∞)`. -/
lemma majorant_pos (R : ℝ) (hR : 1 ≤ R) : 0 < majorant ρ R :=
  lt_of_lt_of_le (div_pos (hρ 1 le_rfl).1 (by linarith)) (majorant_ge_inv hρ R hR)

/-- Lemma 15.12 (i): `r ≥ ρ` on `[1, ∞)`. -/
lemma le_majorant_self (R : ℝ) (hR : 1 ≤ R) : ρ R ≤ majorant ρ R := by
  have := le_majorant hρ R (by linarith) R hR
  rwa [div_self (by linarith : R ≠ 0), min_self, mul_one] at this

/-- Lemma 15.12 (i): `r` is nonincreasing on `(0, ∞)`. -/
lemma majorant_anti {R R' : ℝ} (hR : 0 < R) (hRR' : R ≤ R') :
    majorant ρ R' ≤ majorant ρ R := by
  refine ciSup_le fun t => ?_
  refine le_trans ?_ (le_majorant hρ R hR t t.2)
  have h := hρ t t.2
  gcongr
  · exact (h.1).le
  · linarith [Set.mem_Ici.1 t.2]

/-- Lemma 15.12 (iii): `r(R/a) ≤ a r(R)` for `a ≥ 1`, `R > 0`. -/
lemma majorant_div_le (R a : ℝ) (hR : 0 < R) (ha : 1 ≤ a) :
    majorant ρ (R / a) ≤ a * majorant ρ R := by
  refine ciSup_le fun t => ?_
  have ht : (0 : ℝ) ≤ t := by linarith [Set.mem_Ici.1 t.2]
  have h := hρ t t.2
  have key : min 1 ((t : ℝ) / (R / a)) ≤ a * min 1 (t / R) := by
    rw [div_div_eq_mul_div, mul_min_of_nonneg _ _ (by linarith : (0:ℝ) ≤ a), mul_one]
    refine min_le_min ha (le_of_eq ?_)
    ring
  calc ρ t * min 1 ((t : ℝ) / (R / a)) ≤ ρ t * (a * min 1 (t / R)) :=
        mul_le_mul_of_nonneg_left key h.1.le
    _ = a * (ρ t * min 1 (t / R)) := by ring
    _ ≤ a * majorant ρ R :=
        mul_le_mul_of_nonneg_left (le_majorant hρ R hR t t.2) (by linarith)

/-- Lemma 15.12 (ii): `r(R) → 0`. -/
lemma majorant_tendsto_zero (hρ0 : Tendsto ρ atTop (𝓝 0)) :
    Tendsto (majorant ρ) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  -- choose `T ≥ 1` with `ρ t < ε/2` for `t ≥ T`
  obtain ⟨T, hT⟩ := (Metric.tendsto_atTop.1 hρ0) (ε / 2) (by linarith)
  refine ⟨max (max T 1) (2 * max T 1 / ε), fun R hR => ?_⟩
  have hT1 : 1 ≤ max T 1 := le_max_right _ _
  have hRT : max T 1 ≤ R := le_trans (le_max_left _ _) hR
  have hR0 : 0 < R := by linarith
  have hR2 : 2 * max T 1 / ε ≤ R := le_trans (le_max_right _ _) hR
  rw [Real.dist_eq, sub_zero, abs_of_pos (majorant_pos hρ R (by linarith))]
  refine lt_of_le_of_lt (ciSup_le fun t => ?_) (half_lt_self hε)
  have h := hρ t t.2
  have hmin0 : 0 ≤ min 1 ((t : ℝ) / R) :=
    le_min zero_le_one (div_nonneg (by linarith [Set.mem_Ici.1 t.2]) hR0.le)
  by_cases htT : max T 1 ≤ (t : ℝ)
  · have hρt : ρ t < ε / 2 := by
      have := hT t (le_trans (le_max_left _ _) htT)
      rw [Real.dist_eq, sub_zero] at this
      exact lt_of_le_of_lt (le_abs_self _) this
    calc ρ t * min 1 ((t : ℝ) / R) ≤ ρ t * 1 :=
          mul_le_mul_of_nonneg_left (min_le_left _ _) h.1.le
      _ ≤ ε / 2 := by linarith
  · rw [not_le] at htT
    have hle : min 1 ((t : ℝ) / R) ≤ ε / 2 := by
      refine le_trans (min_le_right _ _) ?_
      rw [div_le_iff₀ hR0]
      have : 2 * max T 1 ≤ ε * R := by
        rw [div_le_iff₀ hε] at hR2; linarith
      nlinarith
    calc ρ t * min 1 ((t : ℝ) / R) ≤ 1 * min 1 ((t : ℝ) / R) :=
          mul_le_mul_of_nonneg_right h.2 hmin0
      _ ≤ ε / 2 := by linarith

end Majorant

end RationalBilliards
