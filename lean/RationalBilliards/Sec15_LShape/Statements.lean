/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec15_LShape.Asymptotics
import RationalBilliards.Axioms.External
import RationalBilliards.Sec15_LShape.Nested
import Mathlib.RingTheory.Localization.Integral

/-!
# Section 15: the L-shaped tables `Q(a, b)`

This file contains the logical skeleton of Section 15 of the paper.  Theorems 15.1 (= Theorem 1.8)
and 15.11 (i) (= Theorem 1.9 (i)) are **proved** here from

* the external theorem [AEZ16, Theorem 1.7 (ii)] (`AEZ16.weak_asymptotic_diagonals`, an axiom
  in `Axioms/External.lean`);
* Lemma 15.2 and the persistence of favorable models on open sets (the hypotheses `hdiag`,
  `hopen`, proved in other files).

What is proved here, following the paper:

* `tendsto_avg_of_tendsto` — a function with a limit has the same logarithmic (Cesàro) average;
* `Table.LShape_limit_eq` — Section 15.1: outside the exceptional parameters of [AEZ16], any
  limit of `N_Q(R)/R^2` equals `5/(4π)`;
* `not_lExceptional_of_liouville` — a Liouville parameter is outside the exceptions;
* `Table.LShape_exists_excess` — the nested construction of Section 15.3 (using
  `Nested.exists_liouville_pair`), with an arbitrary extra excess `s(m) → 0` as in Section 15.4;
* `Table.LShape_noPowerSaving_core'` — Theorem 15.1 (i), (ii);
* `Table.LShape_noPrescribedRate'` — Theorem 15.11, the table.
-/

open Filter Topology Real Set MeasureTheory

namespace RationalBilliards

/-! ### Two lemmas on averages -/

/-- If `h(t) → c` as `t → ∞`, then `(1/T) ∫₀^T h → c`. -/
lemma tendsto_avg_of_tendsto {h : ℝ → ℝ} {c : ℝ}
    (hint : ∀ T, 0 ≤ T → IntervalIntegrable h volume 0 T) (hc : Tendsto h atTop (𝓝 c)) :
    Tendsto (fun T => (1 / T) * ∫ t in (0 : ℝ)..T, h t) atTop (𝓝 c) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨T0', hT0'⟩ := (Metric.tendsto_atTop.1 hc) (ε / 2) (by linarith)
  obtain ⟨T0, hT0def⟩ : ∃ T0, T0 = max T0' 0 := ⟨_, rfl⟩
  have hT0 : 0 ≤ T0 := hT0def ▸ le_max_right _ _
  have hT0le : T0' ≤ T0 := hT0def ▸ le_max_left _ _
  obtain ⟨A, hA⟩ : ∃ A, A = |(∫ t in (0 : ℝ)..T0, h t) - c * T0| := ⟨_, rfl⟩
  have hA0 : 0 ≤ A := hA ▸ abs_nonneg _
  refine ⟨max (T0 + 1) (2 * A / ε + 1), fun T hT => ?_⟩
  have hT1 : T0 + 1 ≤ T := le_trans (le_max_left _ _) hT
  have hT2 : 2 * A / ε + 1 ≤ T := le_trans (le_max_right _ _) hT
  have hTpos : 0 < T := by linarith
  have hI2 : IntervalIntegrable h volume T0 T :=
    (hint T hTpos.le).mono_set (by
      rw [uIcc_of_le (by linarith), uIcc_of_le hTpos.le]
      exact Icc_subset_Icc hT0 le_rfl)
  have hsplit : ∫ t in (0 : ℝ)..T, h t = (∫ t in (0 : ℝ)..T0, h t) + ∫ t in T0..T, h t :=
    (intervalIntegral.integral_add_adjacent_intervals (hint T0 hT0) hI2).symm
  have hbound : |(∫ t in T0..T, h t) - c * (T - T0)| ≤ ε / 2 * (T - T0) := by
    have e : (∫ t in T0..T, h t) - c * (T - T0) = ∫ t in T0..T, (h t - c) := by
      rw [intervalIntegral.integral_sub hI2 intervalIntegrable_const,
        intervalIntegral.integral_const, smul_eq_mul]
      ring
    rw [e]
    have key := intervalIntegral.norm_integral_le_of_norm_le_const (a := T0) (b := T)
      (C := ε / 2) (f := fun t => h t - c) (fun t ht => by
        rw [uIoc_of_le (by linarith)] at ht
        have := hT0' t (le_trans hT0le ht.1.le)
        rw [Real.dist_eq] at this
        exact this.le)
    rwa [Real.norm_eq_abs, abs_of_nonneg (by linarith : 0 ≤ T - T0)] at key
  rw [Real.dist_eq, hsplit]
  have e2 : 1 / T * ((∫ t in (0 : ℝ)..T0, h t) + ∫ t in T0..T, h t) - c =
      1 / T * (((∫ t in (0 : ℝ)..T0, h t) - c * T0) + ((∫ t in T0..T, h t) - c * (T - T0))) := by
    field_simp
    ring
  rw [e2, abs_mul, abs_of_pos (one_div_pos.2 hTpos)]
  have h3 : |((∫ t in (0 : ℝ)..T0, h t) - c * T0) + ((∫ t in T0..T, h t) - c * (T - T0))| ≤
      A + ε / 2 * (T - T0) := by
    rw [hA]
    exact (abs_add_le _ _).trans (add_le_add le_rfl hbound)
  have h4 : 2 * A / ε < T := by linarith
  rw [div_lt_iff₀ hε] at h4
  calc 1 / T * |((∫ t in (0 : ℝ)..T0, h t) - c * T0) + ((∫ t in T0..T, h t) - c * (T - T0))|
      ≤ 1 / T * (A + ε / 2 * (T - T0)) := by gcongr
    _ < ε := by
        rw [one_div, inv_mul_lt_iff₀ hTpos]
        nlinarith

/-- If the averages `(1/T) ∫₀^T f` have a nonzero limit, then `f` is integrable on every
`[0, T]`.  (The interval integral of a non-integrable function is `0` by convention, so the
statement of a weak asymptotic formula with a nonzero constant contains this integrability.) -/
lemma intervalIntegrable_of_avg_tendsto {f : ℝ → ℝ} {c : ℝ} (hc : c ≠ 0)
    (h : Tendsto (fun T => (1 / T) * ∫ t in (0 : ℝ)..T, f t) atTop (𝓝 c)) :
    ∀ T, 0 ≤ T → IntervalIntegrable f volume 0 T := by
  by_contra hcon
  push Not at hcon
  obtain ⟨T0, hT0, hni⟩ := hcon
  have hev : ∀ᶠ T in atTop, (1 / T) * ∫ t in (0 : ℝ)..T, f t = 0 := by
    filter_upwards [eventually_ge_atTop T0] with T hT
    have : ¬ IntervalIntegrable f volume 0 T := fun hi =>
      hni (hi.mono_set (by
        rw [uIcc_of_le hT0, uIcc_of_le (hT0.trans hT)]
        exact Icc_subset_Icc le_rfl hT))
    rw [intervalIntegral.integral_undef this, mul_zero]
  have h0 : Tendsto (fun T => (1 / T) * ∫ t in (0 : ℝ)..T, f t) atTop (𝓝 0) :=
    tendsto_const_nhds.congr' (hev.mono fun _ h => h.symm)
  exact hc (tendsto_nhds_unique h h0)

/-! ### The two geometric statements (proved: `Main.lean`) -/

/-- The ten pairs `i < j` of convex vertices of the L-shaped table. -/
def lPairs : Finset (Fin 5 × Fin 5) := Finset.univ.filter fun p => p.1 < p.2

lemma card_lPairs : lPairs.card = 10 := by decide

/-- **Lemma 15.2.** For the L-shaped table `Q = Q(a, b)`, off the horizontal and vertical
directions `N_Q(R) = ∑_{i<j} D_ij(R/2)`, where `D_ij` counts the generalized diagonals joining
the convex vertices `i` and `j`; the excluded directions have bounded counts. -/
def Table.LShape_N_eq_diagonalsStatement : Prop :=
  ∀ {a b : ℝ} (_ha : 0 < a) (_ha1 : a < 1) (_hb : 0 < b) (_hb1 : b < 1),
    ∃ K : ℝ, ∀ R : ℝ, |((Table.LShape a b).N R : ℝ) -
      ∑ p ∈ lPairs, ((Table.LShape a b).diagCount (Table.LShapeCorner a b p.1)
        (Table.LShapeCorner a b p.2) (R / 2) : ℝ)| ≤ K

/-- **The favorable models persist on open sets** (proof of Theorem 15.1, step "A favorable
model").  In every open box of parameters there is a favorable square-tiled model (Proposition
15.9 and Lemma 15.10); by Lemma 15.5 its augmented count exceeds `(10/π + η) L^2` for some
`η > 0` and all large `L`; at each `L = 2^{m-1}` separately, Lemma 15.4 and Lemma 15.2 give more
than `4^m (5/(4π) + η/8)` nonaxial diagonals of length below `2^{m-1}` for L-shaped tables
arbitrarily close to the model, and a finite list of diagonals persists on an open subbox.
By Lemma 15.2 again, `N_Q(2^m) > 4^m (5/(4π) + η/8)` on this subbox. -/
def Table.LShape_open_excessStatement : Prop :=
  ∀ {U : Set (ℝ × ℝ)} (_hU : IsOpen U) (_hne : U.Nonempty)
    (_hsub : U ⊆ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1),
    ∃ η : ℝ, 0 < η ∧ ∃ M : ℕ, ∀ m : ℕ, M ≤ m → ∃ U' ⊆ U, IsOpen U' ∧ U'.Nonempty ∧
      ∀ z ∈ U', (4 : ℝ) ^ m * (5 / (4 * π) + η / 8) < ((Table.LShape z.1 z.2).N (2 ^ m) : ℝ)

/-! ### Section 15.1: the coefficient is forced -/

/-- A Liouville number is transcendental, hence is not one of the exceptional parameters of
[AEZ16, Theorem 1.7 (i)]. -/
lemma not_lExceptional_of_liouville {a b : ℝ} (ha : Liouville a) :
    ¬ LExceptional (1 / a) (1 / b) := by
  intro h
  have halg : IsAlgebraic ℚ (1 / a) := by
    rcases h with ⟨⟨p, hp⟩, -⟩ | ⟨D, -, -, p, q, -, -, hx, -, -⟩
    · rw [hp]
      exact isAlgebraic_algebraMap (R := ℚ) (A := ℝ) p
    · rw [hx]
      have hsq : IsAlgebraic ℚ (Real.sqrt D) := by
        refine IsAlgebraic.of_pow (n := 2) (by norm_num) ?_
        rw [Real.sq_sqrt (Nat.cast_nonneg D)]
        exact isAlgebraic_algebraMap (R := ℚ) (A := ℝ) (D : ℚ)
      exact (isAlgebraic_algebraMap (R := ℚ) (A := ℝ) p).add
        ((isAlgebraic_algebraMap (R := ℚ) (A := ℝ) q).mul hsq)
  rw [one_div, IsAlgebraic.inv_iff] at halg
  exact ha.transcendental ((IsFractionRing.isAlgebraic_iff ℤ ℚ ℝ).2 halg)

/-- **Section 15.1.** If the side ratios of `Q(a, b)` are outside the rational and quadratic
exceptions of [AEZ16, Theorem 1.7], then any limit of `N_Q(R)/R^2` equals `5/(4π)`:
by [AEZ16], each of the ten counts `D_ij` has logarithmic average `1/(2π)`; apply Lemma 15.2 at
`R = 2 e^t`; an ordinary limit equals its logarithmic average.  `hdiag`: Lemma 15.2. -/
theorem Table.LShape_limit_eq (hdiag : Table.LShape_N_eq_diagonalsStatement) {a b : ℝ}
    (ha : 0 < a) (ha1 : a < 1) (hb : 0 < b) (hb1 : b < 1)
    (hex : ¬ LExceptional (1 / a) (1 / b)) {C : ℝ}
    (hC : Tendsto (fun R => ((Table.LShape a b).N R : ℝ) / R ^ 2) atTop (𝓝 C)) :
    C = 5 / (4 * π) := by
  obtain ⟨D, hD⟩ : ∃ D : Fin 5 × Fin 5 → ℝ → ℝ, D = fun p t =>
      ((Table.LShape a b).diagCount (Table.LShapeCorner a b p.1) (Table.LShapeCorner a b p.2)
        (Real.exp t) : ℝ) * Real.exp (-2 * t) := ⟨_, rfl⟩
  have hax : ∀ p ∈ lPairs, Tendsto (fun T : ℝ => (1 / T) * ∫ t in (0 : ℝ)..T, D p t) atTop
      (𝓝 (1 / (2 * π))) := by
    intro p hp
    rw [hD]
    exact AEZ16.weak_asymptotic_diagonals a b ha ha1 hb hb1 hex p.1 p.2
      (ne_of_lt (Finset.mem_filter.1 hp).2)
  have hne : (1 / (2 * π) : ℝ) ≠ 0 := by positivity
  have hint : ∀ p ∈ lPairs, ∀ T, 0 ≤ T → IntervalIntegrable (D p) volume 0 T := fun p hp =>
    intervalIntegrable_of_avg_tendsto hne (hax p hp)
  -- the sum of the ten counts
  have hsumint : ∀ T, 0 ≤ T → IntervalIntegrable (fun t => ∑ p ∈ lPairs, D p t) volume 0 T :=
    fun T hT => IntervalIntegrable.sum lPairs fun p hp => hint p hp T hT
  have havg : Tendsto (fun T : ℝ => (1 / T) * ∫ t in (0 : ℝ)..T, ∑ p ∈ lPairs, D p t) atTop
      (𝓝 (∑ _p ∈ lPairs, 1 / (2 * π))) := by
    refine (tendsto_finsetSum lPairs hax).congr' ?_
    filter_upwards [eventually_ge_atTop 0] with T hT
    rw [intervalIntegral.integral_finsetSum fun p hp => hint p hp T hT, Finset.mul_sum]
  -- pointwise limit of the sum
  obtain ⟨K, hK⟩ := hdiag ha ha1 hb hb1
  have h2exp : Tendsto (fun t : ℝ => 2 * Real.exp t) atTop atTop :=
    Tendsto.const_mul_atTop (by norm_num) Real.tendsto_exp_atTop
  have hmain : Tendsto (fun t : ℝ => 4 * (((Table.LShape a b).N (2 * Real.exp t) : ℝ) /
      (2 * Real.exp t) ^ 2)) atTop (𝓝 (4 * C)) := (hC.comp h2exp).const_mul 4
  have herr : Tendsto (fun t : ℝ => (∑ p ∈ lPairs, D p t) -
      4 * (((Table.LShape a b).N (2 * Real.exp t) : ℝ) / (2 * Real.exp t) ^ 2)) atTop (𝓝 0) := by
    have hexp0 : Tendsto (fun t : ℝ => |K| * Real.exp (-2 * t)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun t : ℝ => -2 * t) atTop atBot :=
        Tendsto.const_mul_atTop_of_neg (by norm_num) tendsto_id
      simpa using (Real.tendsto_exp_atBot.comp h1).const_mul |K|
    refine squeeze_zero_norm (fun t => ?_) hexp0
    have hK' := hK (2 * Real.exp t)
    rw [mul_div_cancel_left₀ _ (two_ne_zero)] at hK'
    have hpos : 0 < Real.exp (-2 * t) := Real.exp_pos _
    have e1 : (∑ p ∈ lPairs, D p t) = (∑ p ∈ lPairs,
        ((Table.LShape a b).diagCount (Table.LShapeCorner a b p.1) (Table.LShapeCorner a b p.2)
          (Real.exp t) : ℝ)) * Real.exp (-2 * t) := by
      rw [hD, Finset.sum_mul]
    have e2 : 4 * (((Table.LShape a b).N (2 * Real.exp t) : ℝ) / (2 * Real.exp t) ^ 2) =
        ((Table.LShape a b).N (2 * Real.exp t) : ℝ) * Real.exp (-2 * t) := by
      have : Real.exp (-2 * t) = 1 / (Real.exp t) ^ 2 := by
        rw [← Real.exp_natCast_mul, one_div, ← Real.exp_neg]
        congr 1
        push_cast
        ring
      rw [this]
      have := (Real.exp_pos t).ne'
      field_simp
      ring
    rw [e1, e2, ← sub_mul, Real.norm_eq_abs, abs_mul, abs_of_pos hpos, abs_sub_comm]
    exact mul_le_mul_of_nonneg_right (hK'.trans (le_abs_self K)) hpos.le
  have hpt : Tendsto (fun t : ℝ => ∑ p ∈ lPairs, D p t) atTop (𝓝 (4 * C)) := by
    have := hmain.add herr
    simpa using this
  have hces := tendsto_avg_of_tendsto hsumint hpt
  have huniq := tendsto_nhds_unique hces havg
  rw [Finset.sum_const, card_lPairs, nsmul_eq_mul] at huniq
  have hπ : (0 : ℝ) < π := Real.pi_pos
  push_cast at huniq
  field_simp at huniq ⊢
  linarith

/-! ### Section 15.3: the nested construction -/

/-- The parameter box `(3/8, 5/16) + (0, 2^{-44})^2` of Theorem 15.1. -/
noncomputable def lBox : Set (ℝ × ℝ) :=
  Ioo (3 / 8 : ℝ) (3 / 8 + 2 ^ (-44 : ℤ)) ×ˢ Ioo (5 / 16 : ℝ) (5 / 16 + 2 ^ (-44 : ℤ))

lemma lBox_subset : lBox ⊆ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1 := by
  have h : (2 : ℝ) ^ (-44 : ℤ) < 1 / 2 := by
    rw [zpow_neg, ← one_div]
    apply one_div_lt_one_div_of_lt (by norm_num)
    norm_num
  rintro ⟨x, y⟩ ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
  simp only at h1 h2 h3 h4
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

/-- **The construction of Sections 15.3 and 15.4.** For every sequence `s(m) → 0` there are
Liouville numbers `a, b` in the box of Theorem 15.1 and integers `m_1 < m_2 < …` with
`N_{Q(a,b)}(2^{m_j}) > 4^{m_j} (5/(4π) + 1/m_j + s(m_j))` for every `j`.  `hopen`: the open
excess statement. -/
theorem Table.LShape_exists_excess (hopen : Table.LShape_open_excessStatement) (s : ℕ → ℝ)
    (hs : Tendsto s atTop (𝓝 0)) :
    ∃ a b : ℝ, Liouville a ∧ Liouville b ∧
      0 < a - 3 / 8 ∧ a - 3 / 8 < 2 ^ (-44 : ℤ) ∧ 0 < b - 5 / 16 ∧ b - 5 / 16 < 2 ^ (-44 : ℤ) ∧
      ∃ m : ℕ → ℕ, StrictMono m ∧ ∀ j,
        (4 : ℝ) ^ m j * (5 / (4 * π) + 1 / m j + s (m j)) <
          ((Table.LShape a b).N (2 ^ m j) : ℝ) := by
  have hV : IsOpen lBox := isOpen_Ioo.prod isOpen_Ioo
  have hVne : lBox.Nonempty := by
    have h : (0 : ℝ) < 2 ^ (-44 : ℤ) := by positivity
    exact ⟨(3 / 8 + 2 ^ (-44 : ℤ) / 2, 5 / 16 + 2 ^ (-44 : ℤ) / 2),
      ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  obtain ⟨z, hz, hL1, hL2, m, hm, hPm⟩ := Nested.exists_liouville_pair
    (P := fun m z => (4 : ℝ) ^ m * (5 / (4 * π) + 1 / m + s m) <
      ((Table.LShape z.1 z.2).N (2 ^ m) : ℝ)) hV hVne (by
    intro U hU hne hUV M
    obtain ⟨η, hη, M0, hM0⟩ := hopen hU hne (hUV.trans lBox_subset)
    have hlim : Tendsto (fun m : ℕ => 1 / (m : ℝ) + s m) atTop (𝓝 0) := by
      simpa using tendsto_one_div_atTop_nhds_zero_nat.add hs
    have hev : ∀ᶠ m : ℕ in atTop, 1 / (m : ℝ) + s m < η / 8 :=
      hlim.eventually (gt_mem_nhds (by linarith))
    obtain ⟨m, hm1, hm2⟩ := (hev.and (eventually_ge_atTop (max M M0))).exists
    obtain ⟨U', hU'U, hU', hne', hex⟩ := hM0 m (le_trans (le_max_right _ _) hm2)
    refine ⟨m, le_trans (le_max_left _ _) hm2, U', hU'U, hU', hne', fun z hz => ?_⟩
    refine lt_trans ?_ (hex z hz)
    have h4 : (0 : ℝ) < 4 ^ m := by positivity
    apply mul_lt_mul_of_pos_left _ h4
    linarith)
  obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ := hz
  exact ⟨z.1, z.2, hL1, hL2, by linarith, by linarith, by linarith, by linarith, m, hm, hPm⟩

/-! ### Theorem 15.1 and Theorem 15.11 (the table) -/

/-- **Theorem 15.1 (i), (ii)** (= Theorem 1.8 (i), (ii)), proved from [AEZ16, Theorem 1.7 (ii)],
Lemma 15.2 (`hdiag`) and the open excess statement (`hopen`). -/
theorem Table.LShape_noPowerSaving_core' (hdiag : Table.LShape_N_eq_diagonalsStatement)
    (hopen : Table.LShape_open_excessStatement) :
    ∃ a b : ℝ, Liouville a ∧ Liouville b ∧
      0 < a - 3 / 8 ∧ a - 3 / 8 < 2 ^ (-44 : ℤ) ∧ 0 < b - 5 / 16 ∧ b - 5 / 16 < 2 ^ (-44 : ℤ) ∧
      (∀ C, Tendsto (fun R => ((Table.LShape a b).N R : ℝ) / R ^ 2) atTop (𝓝 C) →
        C = 5 / (4 * π)) ∧
      (∃ᶠ m : ℕ in atTop,
        ((Table.LShape a b).N ((2 : ℝ) ^ m) : ℝ) > (5 / (4 * π) + 1 / m) * 4 ^ m) := by
  obtain ⟨a, b, hLa, hLb, h1, h2, h3, h4, m, hm, hex⟩ :=
    Table.LShape_exists_excess hopen (fun _ => 0) tendsto_const_nhds
  have hbox := lBox_subset (show (a, b) ∈ lBox from ⟨⟨by linarith, by linarith⟩,
    ⟨by linarith, by linarith⟩⟩)
  obtain ⟨⟨ha, ha1⟩, ⟨hb, hb1⟩⟩ := hbox
  refine ⟨a, b, hLa, hLb, h1, h2, h3, h4, fun C hC =>
    Table.LShape_limit_eq hdiag ha ha1 hb hb1 (not_lExceptional_of_liouville hLa) hC, ?_⟩
  rw [Filter.frequently_atTop]
  intro M
  refine ⟨m M, hm.le_apply, ?_⟩
  have := hex M
  simp only [add_zero] at this
  rw [gt_iff_lt, mul_comm]
  exact this

/-- **Theorem 15.11, the table** (= Theorem 1.9 (i)).  The proof is the step "The table" of the
proof of Theorem 15.11: the nested construction with the extra excess `√(r(2^m))`, where `r` is
the regular majorant of `ρ` (Lemma 15.12).  `hdiag`: Lemma 15.2; `hopen`: the open excess
statement. -/
theorem Table.LShape_noPrescribedRate' (hdiag : Table.LShape_N_eq_diagonalsStatement)
    (hopen : Table.LShape_open_excessStatement) (ρ : ℝ → ℝ) (hρ : ∀ R, 1 ≤ R → 0 < ρ R ∧ ρ R ≤ 1)
    (hρ0 : Tendsto ρ atTop (𝓝 0)) :
    ∃ a b : ℝ, 0 < a ∧ a < 1 ∧ 0 < b ∧ b < 1 ∧ ∀ c : ℝ,
      ¬ IsBoundedUnder (· ≤ ·) atTop
        (fun R => |((Table.LShape a b).N R : ℝ) / R ^ 2 - c| / ρ R) := by
  have hr0 : Tendsto (majorant ρ) atTop (𝓝 0) := majorant_tendsto_zero hρ hρ0
  have h2pow : Tendsto (fun m : ℕ => (2 : ℝ) ^ m) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  have hs : Tendsto (fun m : ℕ => Real.sqrt (majorant ρ (2 ^ m))) atTop (𝓝 0) := by
    have := (Real.continuous_sqrt.tendsto 0).comp (hr0.comp h2pow)
    simp only [Real.sqrt_zero] at this
    exact this
  obtain ⟨a, b, hLa, hLb, h1, h2, h3, h4, m, hm, hex⟩ := Table.LShape_exists_excess hopen _ hs
  have hbox := lBox_subset (show (a, b) ∈ lBox from ⟨⟨by linarith, by linarith⟩,
    ⟨by linarith, by linarith⟩⟩)
  obtain ⟨⟨ha, ha1⟩, ⟨hb, hb1⟩⟩ := hbox
  refine ⟨a, b, ha, ha1, hb, hb1, fun c hbdd => ?_⟩
  obtain ⟨K, hK⟩ := hbdd
  rw [eventually_map] at hK
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : ℝ → ℝ, Φ = fun R => ((Table.LShape a b).N R : ℝ) / R ^ 2 := ⟨_, rfl⟩
  -- `|Φ - c| ≤ K' r` eventually
  have hK' : ∀ᶠ R in atTop, |Φ R - c| ≤ max K 1 * majorant ρ R := by
    filter_upwards [hK, eventually_ge_atTop 1] with R hR hR1
    have hρR := hρ R hR1
    rw [hΦ]
    rw [div_le_iff₀ hρR.1] at hR
    have h5 : max K 1 * ρ R ≤ max K 1 * majorant ρ R :=
      mul_le_mul_of_nonneg_left (le_majorant_self hρ R hR1) (by positivity)
    have h6 : K * ρ R ≤ max K 1 * ρ R := mul_le_mul_of_nonneg_right (le_max_left _ _) hρR.1.le
    linarith
  -- so `Φ → c`, and `c = 5/(4π)`
  have hΦc : Tendsto Φ atTop (𝓝 c) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have h0 : Tendsto (fun R => max K 1 * majorant ρ R) atTop (𝓝 0) := by
      simpa using hr0.const_mul (max K 1)
    exact squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
      (hK'.mono fun R hR => by rwa [Real.norm_eq_abs]) h0
  have hc : c = 5 / (4 * π) :=
    Table.LShape_limit_eq hdiag ha ha1 hb hb1 (not_lExceptional_of_liouville hLa) (hΦ ▸ hΦc)
  -- contradiction along `R = 2^{m_j}`
  have hmtop : Tendsto m atTop atTop := hm.tendsto_atTop
  have hR : Tendsto (fun j => (2 : ℝ) ^ m j) atTop atTop := h2pow.comp hmtop
  have hsmall : ∀ᶠ j in atTop, max K 1 * Real.sqrt (majorant ρ (2 ^ m j)) < 1 := by
    have : Tendsto (fun j => max K 1 * Real.sqrt (majorant ρ (2 ^ m j))) atTop (𝓝 0) := by
      simpa using (hs.comp hmtop).const_mul (max K 1)
    exact this.eventually (gt_mem_nhds one_pos)
  obtain ⟨j, hj1, hj2, hj3⟩ :=
    ((hR.eventually hK').and (hsmall.and (hmtop.eventually (eventually_gt_atTop 0)))).exists
  have hpow1 : (1 : ℝ) ≤ 2 ^ m j := one_le_pow₀ (by norm_num)
  have hrpos : 0 < majorant ρ (2 ^ m j) := majorant_pos hρ _ hpow1
  have hsq : 0 < Real.sqrt (majorant ρ (2 ^ m j)) := Real.sqrt_pos.2 hrpos
  have h4pos : (0 : ℝ) < 4 ^ m j := by positivity
  have hmj : (0 : ℝ) < m j := by exact_mod_cast hj3
  have hΦj : Φ (2 ^ m j) > 5 / (4 * π) + 1 / m j + Real.sqrt (majorant ρ (2 ^ m j)) := by
    have h44 : ((2 : ℝ) ^ m j) ^ 2 = 4 ^ m j := by
      rw [← pow_mul, mul_comm, pow_mul]
      norm_num
    rw [hΦ]
    simp only
    rw [h44, gt_iff_lt, lt_div_iff₀ h4pos, mul_comm]
    exact hex j
  have h7 : Real.sqrt (majorant ρ (2 ^ m j)) < max K 1 * majorant ρ (2 ^ m j) := by
    have h8 := (abs_le.1 hj1).2
    have h9 : 0 < 1 / (m j : ℝ) := by positivity
    linarith
  have h7' : Real.sqrt (majorant ρ (2 ^ m j)) <
      max K 1 * Real.sqrt (majorant ρ (2 ^ m j)) * Real.sqrt (majorant ρ (2 ^ m j)) := by
    rw [mul_assoc, Real.mul_self_sqrt hrpos.le]
    exact h7
  have h11 : max K 1 * Real.sqrt (majorant ρ (2 ^ m j)) * Real.sqrt (majorant ρ (2 ^ m j)) <
      1 * Real.sqrt (majorant ρ (2 ^ m j)) := mul_lt_mul_of_pos_right hj2 hsq
  linarith

end RationalBilliards
