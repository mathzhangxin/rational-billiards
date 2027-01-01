/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Statements.Sec04_Lemmas41_42
import RationalBilliards.Sec05_Flags.SplittingAtStage

/-!
# Lemma 5.8 in the absolute case for every terminal inverse, and Corollary 5.9

* `Setting.Initial ν`: the hypotheses of Theorem 1.10 on `ν`; `Initial.exists_flag`: Proposition 5.3
  (i), `Initial.exists_law`: `ν` is one of the measures of Section 4;
* `Setting.lemma_5_8_absolute` (tex 1992–2012, first row of the table): the moment bound and the
  tail bound for the pull-back of **every** terminal right inverse of norm at most `M`, with
  constants that depend on `M` only, for all `k ≥ 1`;
* `Setting.corollary_5_9` (tex 2070–2087): all assertions, for the representative that is orthogonal
  in the terminal chart, with `k = 1`.

No `sorry`, no axiom of its own.
-/

open MeasureTheory Filter Topology Set Matrix
open scoped ENNReal NNReal MatrixGroups

namespace RationalBilliards
namespace Sat21

open Dynamics Moduli Sat19 Sec13 Thm18 Thm18.Cover Thm18.Cover.FlatBundle Cor59Alg MixedCase

/-! ### Algebra of a terminal representative `u = P c + s w` -/

section Alg

variable {d r : ℕ}

lemma res_smul (P : Matrix (Fin d) (Fin r) ℝ) (s : ℝ) (u : Fin d → ℝ) :
    res P (s • u) = s • res P u := by
  simp only [res, coef, Matrix.mulVec_smul, smul_sub]

lemma eucl_smul' (s : ℝ) (u : Fin d → ℝ) : eucl (s • u) = |s| * eucl u := by
  refine (pow_left_inj₀ (eucl_nonneg _) (mul_nonneg (abs_nonneg _) (eucl_nonneg _))
    two_ne_zero).1 ?_
  rw [eucl_sq, mul_pow, sq_abs, eucl_sq, smul_dotProduct, dotProduct_smul, smul_eq_mul,
    smul_eq_mul]
  ring

/-- two vectors that complete the frame `P` to frames of one space: the second is a combination -/
lemma exists_comb {P : Matrix (Fin d) (Fin r) ℝ} {P' : Matrix (Fin d) (Fin (r + 1)) ℝ}
    {u w : Fin d → ℝ} {E E' : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ}
    (hu : snocCol P u = P' * E) (hE' : IsUnit E'.det) (hw : snocCol P w = P' * E') :
    ∃ (c : Fin r → ℝ) (s : ℝ), u = P *ᵥ c + s • w := by
  have h1 : snocCol P u = snocCol P w * (E'⁻¹ * E) := by
    rw [hw, Matrix.mul_assoc, ← Matrix.mul_assoc E', Matrix.mul_nonsing_inv _ hE',
      Matrix.one_mul, hu]
  have hlast : snocCol P u *ᵥ Pi.single (Fin.last r) 1 = u := by
    rw [snocCol_mulVec]; ext i; simp [Matrix.mulVec, dotProduct]
  refine ⟨fun i => (E'⁻¹ * E) (Fin.castSucc i) (Fin.last r), (E'⁻¹ * E) (Fin.last r) (Fin.last r),
    ?_⟩
  rw [← hlast, h1, ← Matrix.mulVec_mulVec, snocCol_mulVec]
  simp

variable {Ω : Type*} [MeasurableSpace Ω] {A : ℕ → Ω → Matrix (Fin d) (Fin d) ℝ}
  {P : Ω → Matrix (Fin d) (Fin r) ℝ} {u w : Ω → Fin d → ℝ}

omit [MeasurableSpace Ω] in
/-- the quotient length depends on the class of `u` only -/
lemma DqΩ_comb {ω : Ω} {c : Fin r → ℝ} {s : ℝ} (hu : u ω = P ω *ᵥ c + s • w ω) (j : ℕ)
    (hpos : 0 < gramDet (A j ω * P ω)) : DqΩ A P u j ω = |s| * DqΩ A P w j ω := by
  change eucl (res (A j ω * P ω) (A j ω *ᵥ u ω)) = |s| * eucl (res (A j ω * P ω) (A j ω *ᵥ w ω))
  rw [hu, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_mulVec, add_comm, res_add hpos,
    res_smul, eucl_smul']

omit [MeasurableSpace Ω] in
/-- `|A_j u| / D_j ≤ |A_j w| / D_j + |A_j P c| / D_j` -/
lemma theta_comb_le {ω : Ω} {c : Fin r → ℝ} {s : ℝ} (hu : u ω = P ω *ᵥ c + s • w ω) (j : ℕ)
    (hpos : 0 < gramDet (A j ω * P ω)) :
    theta A P u j ω ≤ theta A P w j ω +
      eucl ((A j ω * P ω) *ᵥ c) / (|s| * DqΩ A P w j ω) := by
  rw [theta, DqΩ_comb hu j hpos, theta]
  rcases eq_or_ne s 0 with rfl | hs
  · simp only [abs_zero, zero_mul, div_zero, add_zero]
    exact div_nonneg (eucl_nonneg _) (DqΩ_nonneg j ω)
  have hs' : 0 < |s| := abs_pos.2 hs
  rcases (DqΩ_nonneg (A := A) (P := P) (w := w) j ω).lt_or_eq with hD | hD
  swap
  · rw [← hD]; simp
  have h1 : eucl (A j ω *ᵥ u ω) ≤ |s| * eucl (A j ω *ᵥ w ω) + eucl ((A j ω * P ω) *ᵥ c) := by
    rw [hu, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_mulVec, add_comm, ← eucl_smul']
    exact eucl_add_le _ _
  calc eucl (A j ω *ᵥ u ω) / (|s| * DqΩ A P w j ω)
      ≤ (|s| * eucl (A j ω *ᵥ w ω) + eucl ((A j ω * P ω) *ᵥ c)) / (|s| * DqΩ A P w j ω) :=
        div_le_div_of_nonneg_right h1 (by positivity)
    _ = _ := by rw [add_div, mul_div_mul_left _ _ hs'.ne']

end Alg

/-- **Lemma 5.8, absolute case, for an arbitrary terminal inverse, abstract form** (tex 2003–2055).
`A m ω` is the backward transport over `m` steps, `P ω` a frame of `G_Y`, `w ω ⟂ G_Y` a fixed
terminal representative of `F_Y / G_Y`, for which the fractional moment is bounded (`hmom`).  Then
there is `p > 0` such that for every `M` the `p`-th moments of `|A_j u| / D_j(u)` are bounded by one
constant, for all `j` and all terminal representatives `u` with `|u| ≤ M dist(u, G_Y)`.

Proof: `u = P c + s w`, so `|A_j u| / D_j(u) ≤ |A_j w| / D_j(w) + |A_j P c| / (|s| D_j(w))`; the
last quotient is at most `M` outside an event of mass `2 C e^{-cj}` and at most `M K^j` on it. -/
theorem moment_terminal {Ω : Type*} [MeasurableSpace Ω] {d r : ℕ} (μ : Measure Ω)
    [IsProbabilityMeasure μ] {A : ℕ → Ω → Matrix (Fin d) (Fin d) ℝ}
    {P : Ω → Matrix (Fin d) (Fin r) ℝ} {w : Ω → Fin d → ℝ}
    (hAm : ∀ m, Measurable (A m)) (hPm : Measurable P) (hwm : Measurable w)
    (hA0 : ∀ ω, A 0 ω = 1) (hpos : ∀ m ω, 0 < gramDet (A m ω * P ω))
    (hw0 : ∀ ω, (P ω).transpose *ᵥ w ω = 0) (hDpos : ∀ᵐ ω ∂μ, ∀ j, 0 < DqΩ A P w j ω)
    {K β γ C c : ℝ} (hK : 1 ≤ K) (hβγ : β + γ < 0) (hc : 0 < c) (hC : 0 ≤ C)
    (hbwd : ∀ ω N x, (A N ω *ᵥ x) ⬝ᵥ (A N ω *ᵥ x) ≤ K ^ N * (x ⬝ᵥ x))
    (hfwd : ∀ ω N x, x ⬝ᵥ x ≤ K ^ N * ((A N ω *ᵥ x) ⬝ᵥ (A N ω *ᵥ x)))
    (hG : ∀ l : ℕ, μ {ω | ∃ v, Real.exp (2 * l * β) * ((P ω *ᵥ v) ⬝ᵥ (P ω *ᵥ v)) <
        ((A l ω * P ω) *ᵥ v) ⬝ᵥ ((A l ω * P ω) *ᵥ v)} ≤ ENNReal.ofReal (C * Real.exp (-c * l)))
    (hD : ∀ N : ℕ, μ {ω | Real.exp (N * γ) * DqΩ A P w N ω < DqΩ A P w 0 ω} ≤
      ENNReal.ofReal (C * Real.exp (-c * N)))
    {p₀ C₀ : ℝ} (hp₀ : 0 < p₀) (hp₁ : p₀ ≤ 1)
    (hmom : ∀ j, ∫⁻ ω, ENNReal.ofReal (theta A P w j ω) ^ p₀ ∂μ ≤ ENNReal.ofReal C₀) :
    ∃ p : ℝ, 0 < p ∧ p ≤ 1 ∧ ∀ M : ℝ, 0 ≤ M → ∃ C' : ℝ, 0 ≤ C' ∧ ∀ u : Ω → Fin d → ℝ,
      (∀ᵐ ω ∂μ, ∃ (c : Fin r → ℝ) (s : ℝ), u ω = P ω *ᵥ c + s • w ω) →
      (∀ᵐ ω ∂μ, eucl (u ω) ≤ M * eucl (res (P ω) (u ω))) →
      ∀ j, ∫⁻ ω, ENNReal.ofReal (theta A P u j ω) ^ p ∂μ ≤ ENNReal.ofReal C' := by
  have hK0 : 0 < K := by linarith
  have hL : 0 ≤ Real.log K := Real.log_nonneg hK
  obtain ⟨p, hpdef⟩ : ∃ p, p = min p₀ (c / (Real.log K + 1)) := ⟨_, rfl⟩
  have hp : 0 < p := by rw [hpdef]; exact lt_min hp₀ (by positivity)
  have hpp₀ : p ≤ p₀ := by rw [hpdef]; exact min_le_left _ _
  have hpK : p * Real.log K ≤ c := by
    have h1 : p ≤ c / (Real.log K + 1) := by rw [hpdef]; exact min_le_right _ _
    calc p * Real.log K ≤ c / (Real.log K + 1) * (Real.log K + 1) :=
          mul_le_mul h1 (by linarith) hL (by positivity)
      _ = c := by field_simp
  refine ⟨p, hp, hpp₀.trans hp₁, fun M hM => ⟨(1 + max C₀ 0) + M ^ p * (1 + 2 * C), by positivity,
    fun u hu huM j => ?_⟩⟩
  -- the bad event
  set B₁ := {ω | ∃ v, Real.exp (2 * j * β) * ((P ω *ᵥ v) ⬝ᵥ (P ω *ᵥ v)) <
        ((A j ω * P ω) *ᵥ v) ⬝ᵥ ((A j ω * P ω) *ᵥ v)}
  set B₂ := {ω | Real.exp (j * γ) * DqΩ A P w j ω < DqΩ A P w 0 ω}
  have hBad : μ (B₁ ∪ B₂) ≤ ENNReal.ofReal (2 * C * Real.exp (-c * j)) := by
    refine (measure_union_le _ _).trans ((add_le_add (hG j) (hD j)).trans ?_)
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  -- the pointwise bound
  have hpt : ∀ᵐ ω ∂μ, ENNReal.ofReal (theta A P u j ω) ^ p ≤
      ENNReal.ofReal (theta A P w j ω) ^ p + (ENNReal.ofReal (M ^ p) +
        (B₁ ∪ B₂).indicator (fun _ => ENNReal.ofReal ((M * K ^ j) ^ p)) ω) := by
    filter_upwards [hu, huM, hDpos] with ω ⟨a, s, hus⟩ hωM hDω
    have hDj := hDω j
    have hP0 : 0 < gramDet (P ω) := by have := hpos 0 ω; rwa [hA0, Matrix.one_mul] at this
    have hD0 : DqΩ A P w 0 ω = eucl (w ω) := by
      change eucl (res (A 0 ω * P ω) (A 0 ω *ᵥ w ω)) = _
      rw [hA0, Matrix.one_mul, Matrix.one_mulVec, res_of_orth (hw0 ω)]
    have hres : res (P ω) (u ω) = s • w ω := by
      rw [hus, add_comm, res_add hP0, res_smul, res_of_orth (hw0 ω)]
    rw [hres, eucl_smul'] at hωM
    -- `|P a| ≤ M |s| |w|`
    have hPa : eucl (P ω *ᵥ a) ≤ M * (|s| * eucl (w ω)) := by
      refine le_trans ?_ hωM
      have h := eucl_sub_res_le hP0 (u ω)
      have e : u ω - res (P ω) (u ω) = P ω *ᵥ a := by rw [hres, hus]; abel
      rwa [e] at h
    have hq0 : 0 ≤ eucl ((A j ω * P ω) *ᵥ a) / (|s| * DqΩ A P w j ω) :=
      div_nonneg (eucl_nonneg _) (by positivity)
    have hth : ENNReal.ofReal (theta A P u j ω) ^ p ≤ ENNReal.ofReal (theta A P w j ω) ^ p +
        ENNReal.ofReal (eucl ((A j ω * P ω) *ᵥ a) / (|s| * DqΩ A P w j ω)) ^ p := by
      refine le_trans (ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal
        (theta_comb_le hus j (hpos j ω))) hp.le) ?_
      have hw' : 0 ≤ theta A P w j ω := div_nonneg (eucl_nonneg _) hDj.le
      rw [ENNReal.ofReal_add hw' hq0]
      exact ENNReal.rpow_add_le_add_rpow _ _ hp.le (hpp₀.trans hp₁)
    refine hth.trans (add_le_add le_rfl ?_)
    -- a bound `Q` for the ratio from bounds of the two factors
    have hratio : ∀ x y Q : ℝ, 0 ≤ x → 0 ≤ y → x * y ≤ Q →
        eucl ((A j ω * P ω) *ᵥ a) ≤ x * eucl (P ω *ᵥ a) → eucl (w ω) ≤ y * DqΩ A P w j ω →
        ENNReal.ofReal (eucl ((A j ω * P ω) *ᵥ a) / (|s| * DqΩ A P w j ω)) ^ p ≤
          ENNReal.ofReal ((M * Q) ^ p) := by
      intro x y Q hx hy hxy h1 h2
      have hQ : 0 ≤ Q := (mul_nonneg hx hy).trans hxy
      rw [← ENNReal.ofReal_rpow_of_nonneg (mul_nonneg hM hQ) hp.le]
      refine ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal ?_) hp.le
      refine div_le_of_le_mul₀ (by positivity) (mul_nonneg hM hQ) ?_
      calc eucl ((A j ω * P ω) *ᵥ a) ≤ x * (M * (|s| * (y * DqΩ A P w j ω))) :=
            h1.trans (mul_le_mul_of_nonneg_left (hPa.trans (by gcongr)) hx)
        _ = M * (x * y) * (|s| * DqΩ A P w j ω) := by ring
        _ ≤ M * Q * (|s| * DqΩ A P w j ω) := by gcongr
    by_cases hbad : ω ∈ B₁ ∪ B₂
    · refine le_trans ?_ (le_add_left le_rfl)
      rw [Set.indicator_of_mem hbad]
      have hsq : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → x ^ 2 ≤ K ^ j * y ^ 2 → x ≤ √(K ^ j) * y := by
        intro x y hx hy h
        refine (pow_le_pow_iff_left₀ hx (by positivity) two_ne_zero).1 ?_
        rwa [mul_pow, Real.sq_sqrt (by positivity)]
      refine hratio (√(K ^ j)) (√(K ^ j)) (K ^ j) (by positivity) (by positivity)
        (Real.mul_self_sqrt (by positivity)).le ?_ ?_
      · refine hsq _ _ (eucl_nonneg _) (eucl_nonneg _) ?_
        rw [eucl_sq, eucl_sq, ← Matrix.mulVec_mulVec]
        exact hbwd ω j _
      · refine hsq _ _ (eucl_nonneg _) hDj.le ?_
        set b := coef (A j ω * P ω) (A j ω *ᵥ w ω)
        have e : res (A j ω * P ω) (A j ω *ᵥ w ω) = A j ω *ᵥ (w ω - P ω *ᵥ b) := by
          rw [res, Matrix.mulVec_sub, Matrix.mulVec_mulVec]
        have h1 : eucl (w ω) ≤ eucl (w ω - P ω *ᵥ b) := by
          have := eucl_res_le hP0 (w ω) b
          rwa [res_of_orth (hw0 ω)] at this
        calc eucl (w ω) ^ 2 ≤ eucl (w ω - P ω *ᵥ b) ^ 2 :=
              pow_le_pow_left₀ (eucl_nonneg _) h1 2
          _ ≤ K ^ j * DqΩ A P w j ω ^ 2 := by
              change _ ≤ K ^ j * eucl (res (A j ω * P ω) (A j ω *ᵥ w ω)) ^ 2
              rw [e, eucl_sq, eucl_sq]
              exact hfwd ω j _
    · refine le_trans ?_ (le_add_right le_rfl)
      rw [mem_union, not_or] at hbad
      have h1 : ¬ ∃ v, Real.exp (2 * j * β) * ((P ω *ᵥ v) ⬝ᵥ (P ω *ᵥ v)) <
        ((A j ω * P ω) *ᵥ v) ⬝ᵥ ((A j ω * P ω) *ᵥ v) := hbad.1
      have h2 : ¬ Real.exp (j * γ) * DqΩ A P w j ω < DqΩ A P w 0 ω := hbad.2
      push Not at h1 h2
      have := hratio (Real.exp (j * β)) (Real.exp (j * γ)) 1 (Real.exp_pos _).le
        (Real.exp_pos _).le (by
          rw [← Real.exp_add, ← mul_add]
          exact Real.exp_le_one_iff.2 (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) hβγ.le))
        (by
          refine (pow_le_pow_iff_left₀ (eucl_nonneg _) (mul_nonneg (Real.exp_pos _).le
            (eucl_nonneg _)) two_ne_zero).1 ?_
          rw [mul_pow, eucl_sq, eucl_sq, ← Real.exp_natCast_mul]
          have := h1 a
          rwa [show ((2 : ℕ) : ℝ) * (j * β) = 2 * j * β by push_cast; ring])
        (hD0 ▸ h2)
      rwa [mul_one] at this
  -- integrate
  have hθm : Measurable fun ω => ENNReal.ofReal (theta A P w j ω) ^ p :=
    (ENNReal.measurable_ofReal.comp (measurable_theta hAm hPm hwm j)).pow_const p
  have h1 : ∫⁻ ω, ENNReal.ofReal (theta A P w j ω) ^ p ∂μ ≤ ENNReal.ofReal (1 + max C₀ 0) := by
    calc ∫⁻ ω, ENNReal.ofReal (theta A P w j ω) ^ p ∂μ
        ≤ ∫⁻ ω, (1 + ENNReal.ofReal (theta A P w j ω) ^ p₀) ∂μ := by
          refine lintegral_mono fun ω => ?_
          rcases le_total (ENNReal.ofReal (theta A P w j ω)) 1 with h | h
          · exact (ENNReal.rpow_le_one h hp.le).trans le_self_add
          · exact (ENNReal.rpow_le_rpow_of_exponent_le h hpp₀).trans le_add_self
      _ = 1 + ∫⁻ ω, ENNReal.ofReal (theta A P w j ω) ^ p₀ ∂μ := by
          rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
      _ ≤ 1 + ENNReal.ofReal (max C₀ 0) :=
          add_le_add le_rfl ((hmom j).trans (ENNReal.ofReal_le_ofReal (le_max_left _ _)))
      _ = _ := by rw [ENNReal.ofReal_add zero_le_one (le_max_right _ _), ENNReal.ofReal_one]
  have h2 : ENNReal.ofReal ((M * K ^ j) ^ p) * μ (B₁ ∪ B₂) ≤ ENNReal.ofReal (M ^ p * (2 * C)) := by
    refine (mul_le_mul' le_rfl hBad).trans ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [Real.mul_rpow hM (by positivity)]
    have e : (K ^ j) ^ p = Real.exp (p * Real.log K * j) := by
      rw [Real.rpow_def_of_pos (by positivity), Real.log_pow]; congr 1; ring
    have h3 : (K ^ j) ^ p * Real.exp (-c * j) ≤ 1 := by
      rw [e, ← Real.exp_add]
      refine Real.exp_le_one_iff.2 ?_
      have := mul_le_mul_of_nonneg_right hpK (Nat.cast_nonneg (α := ℝ) j)
      linarith
    calc M ^ p * (K ^ j) ^ p * (2 * C * Real.exp (-c * j))
        = M ^ p * (2 * C) * ((K ^ j) ^ p * Real.exp (-c * j)) := by ring
      _ ≤ M ^ p * (2 * C) * 1 := mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = _ := mul_one _
  calc ∫⁻ ω, ENNReal.ofReal (theta A P u j ω) ^ p ∂μ
      ≤ ∫⁻ ω, (ENNReal.ofReal (theta A P w j ω) ^ p + (ENNReal.ofReal (M ^ p) +
        (B₁ ∪ B₂).indicator (fun _ => ENNReal.ofReal ((M * K ^ j) ^ p)) ω)) ∂μ :=
        lintegral_mono_ae hpt
    _ = ∫⁻ ω, ENNReal.ofReal (theta A P w j ω) ^ p ∂μ + (ENNReal.ofReal (M ^ p) +
        ∫⁻ ω, (B₁ ∪ B₂).indicator (fun _ => ENNReal.ofReal ((M * K ^ j) ^ p)) ω ∂μ) := by
        rw [lintegral_add_left hθm,
          lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
    _ ≤ ENNReal.ofReal (1 + max C₀ 0) + (ENNReal.ofReal (M ^ p) +
        ENNReal.ofReal (M ^ p * (2 * C))) :=
        add_le_add h1 (add_le_add le_rfl ((lintegral_indicator_const_le _ _).trans h2))
    _ = _ := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1; ring

/-- **The cut at `R`** (tex 2057–2068): from the moment bound for the terminal representative `u`
to the tail of `T_R S^{[j]}`, `|T_R S^{[j]}| = |A_{j-R} u| / D_j(u)` -/
theorem tail_terminal {Ω : Type*} [MeasurableSpace Ω] {d r : ℕ} (μ : Measure Ω)
    [IsProbabilityMeasure μ] {A : ℕ → Ω → Matrix (Fin d) (Fin d) ℝ}
    {P : Ω → Matrix (Fin d) (Fin r) ℝ} {w u : Ω → Fin d → ℝ}
    (hAm : ∀ m, Measurable (A m)) (hPm : Measurable P) (hum : Measurable u)
    (hpos : ∀ m ω, 0 < gramDet (A m ω * P ω)) (hDpos : ∀ᵐ ω ∂μ, ∀ j, 0 < DqΩ A P w j ω)
    (hu : ∀ᵐ ω ∂μ, ∃ (c : Fin r → ℝ) (s : ℝ), u ω = P ω *ᵥ c + s • w ω)
    {lam ε C₂ c₂ p C' : ℝ} (hp : 0 < p)
    (hD : ∀ n N : ℕ, μ {ω | Real.exp (N * (lam + ε / 2)) * DqΩ A P w (n + N) ω < DqΩ A P w n ω} ≤
      ENNReal.ofReal (C₂ * Real.exp (-c₂ * N)))
    (hmom : ∀ j, ∫⁻ ω, ENNReal.ofReal (theta A P u j ω) ^ p ∂μ ≤ ENNReal.ofReal C') :
    ∀ j R : ℕ, R ≤ j →
      μ {ω | Real.exp ((lam + ε) * R) < eucl (A (j - R) ω *ᵥ u ω) / DqΩ A P u j ω} ≤
        ENNReal.ofReal ((max C₂ 0 + max C' 0) * Real.exp (-(min c₂ (p * ε / 2)) * R)) := by
  intro j R hR
  obtain ⟨i, rfl⟩ : ∃ i, j = i + R := ⟨j - R, by omega⟩
  rw [Nat.add_sub_cancel]
  have hg : μ {ω | ENNReal.ofReal (Real.exp ((lam + ε / 2) * R)) <
      ENNReal.ofReal (DqΩ A P w i ω / DqΩ A P w (i + R) ω)} ≤
      ENNReal.ofReal (C₂ * Real.exp (-c₂ * R)) := by
    refine le_trans (measure_mono_ae ?_) (hD i R)
    filter_upwards [hDpos] with ω hDω hω
    have hω' : ENNReal.ofReal (Real.exp ((lam + ε / 2) * R)) <
        ENNReal.ofReal (DqΩ A P w i ω / DqΩ A P w (i + R) ω) := hω
    rw [ENNReal.ofReal_lt_ofReal_iff_of_nonneg (Real.exp_pos _).le, lt_div_iff₀ (hDω _)] at hω'
    change Real.exp (R * (lam + ε / 2)) * DqΩ A P w (i + R) ω < DqΩ A P w i ω
    rw [mul_comm (R : ℝ)]
    exact hω'
  have hmain := measure_prod_gt_le μ (X := fun ω => ENNReal.ofReal (theta A P u i ω) *
      ENNReal.ofReal (DqΩ A P w i ω / DqΩ A P w (i + R) ω))
    (ENNReal.measurable_ofReal.comp (measurable_theta hAm hPm hum i)) (fun _ => le_rfl) hp
    (hmom i) (χ := lam) (ε := ε) (R := R) hg
  have hsub : {ω | Real.exp ((lam + ε) * R) < eucl (A i ω *ᵥ u ω) / DqΩ A P u (i + R) ω} ≤ᵐ[μ]
      {ω | ENNReal.ofReal (Real.exp ((lam + ε) * R)) < ENNReal.ofReal (theta A P u i ω) *
        ENNReal.ofReal (DqΩ A P w i ω / DqΩ A P w (i + R) ω)} := by
    filter_upwards [hDpos, hu] with ω hDω ⟨c, s, hus⟩ hω
    have hω1 : Real.exp ((lam + ε) * R) < eucl (A i ω *ᵥ u ω) / DqΩ A P u (i + R) ω := hω
    have h' := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (Real.exp_pos _).le).2 hω1
    have hs : s ≠ 0 := by
      rintro rfl
      rw [DqΩ_comb hus _ (hpos _ ω), abs_zero, zero_mul, div_zero] at hω1
      exact absurd hω1 (not_lt.2 (Real.exp_pos _).le)
    have hs' : 0 < |s| := abs_pos.2 hs
    have h1 := hDω i
    have h2 := hDω (i + R)
    have e : eucl (A i ω *ᵥ u ω) / DqΩ A P u (i + R) ω =
        theta A P u i ω * (DqΩ A P w i ω / DqΩ A P w (i + R) ω) := by
      rw [theta, DqΩ_comb hus _ (hpos _ ω), DqΩ_comb hus _ (hpos _ ω)]
      field_simp
    have h3 : 0 ≤ theta A P u i ω := div_nonneg (eucl_nonneg _) (DqΩ_nonneg i ω)
    rw [e, ENNReal.ofReal_mul h3] at h'
    exact h'
  refine (measure_mono_ae hsub).trans (hmain.trans ?_)
  rw [add_mul, ENNReal.ofReal_add (mul_nonneg (le_max_right _ _) (Real.exp_pos _).le)
    (mul_nonneg (le_max_right _ _) (Real.exp_pos _).le)]
  refine add_le_add (ofReal_exp_le (le_max_left _ _) (le_max_right _ _) (min_le_left _ _) R) ?_
  have e : Real.exp (-(p * ε * R / 2)) = Real.exp (-(p * ε / 2) * R) := by congr 1; ring
  rw [e]
  exact ofReal_exp_le (le_max_left _ _) (le_max_right _ _) (min_le_right _ _) R

/-! ### The initial measure of Theorem 1.10 -/

namespace Setting

variable {g m : ℕ} {κ : Fin m → ℕ} (S : Setting g κ)

/-- (D) **the hypotheses of Theorem 1.10 on the measure `ν`** (tex 471–490): a `U`-invariant
probability measure carried by `M`, with the two moment bounds of the theorem (tex 475–478, not
numbered in the paper), `sup_j ∫ sys^{-3/2} d(a_{-j})_* ν < ∞` and
`sup_j ∫ f_N d(a_{-j})_* ν < ∞` for every `N ∈ 𝒜_M`.  `𝒜_M` is the family of loci of the surface
model of `S`; for the family of the paper see `Setting.initial_unlabelled_iff`
(`Statements/Sec02_LociUnlabelledZeros.lean`). -/
structure Initial (ν : Measure (unitAreaLocus S.P.A)) : Prop where
  prob : IsProbabilityMeasure ν
  carried : ν (closure (MulAction.orbit SL(2, ℝ) S.x₀))ᶜ = 0
  uInv : ∀ s : ℝ, ν.map (fun y => SL2.uSL s • y) = ν
  sys : ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ j : ℕ,
    ∫⁻ y, S.P.𝔐.sysInv (3 / 2) y ∂(ν.map fun y => SL2.aSL (-(j : ℝ)) • y) ≤ C
  height : ∀ N ∈ S.P.𝔐.excludedLoci S.x₀, ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ j : ℕ,
    ∫⁻ y, S.P.𝔐.height S.hg S.hκ N y ∂(ν.map fun y => SL2.aSL (-(j : ℝ)) • y) ≤ C

theorem hmb : MultBranchInLoci S.P.𝔐 S.x₀ S.I.G :=
  Sat6.multBranchInLoci_of_closed S.T.cover S.x₀ S.μ S.hμ.affine S.hμ.ergodic S.hμ.support S.I.G
    (S.I.G.isClosed_multBranch S.FI.proper)

namespace Initial

variable {S} {ν : Measure (unitAreaLocus S.P.A)} (h : S.Initial ν)
include h

/-- the earlier laws `(a_{-j})_* ν` satisfy the same hypotheses -/
theorem earlier (j : ℕ) : S.Initial (ν.map fun y => SL2.aSL (-(j : ℝ)) • y) := by
  have := S.coverFacts
  have := h.prob
  obtain ⟨h1, h2, h3, h4⟩ := EarlierLaws.thm18Hyps_earlier S.I S.hg S.hκ S.x₀ S.hμ.support ν
    h.carried h.uInv h.sys h.height j
  exact ⟨(Measure.isProbabilityMeasure_map_iff
    (continuous_const_smul _).measurable.aemeasurable).2 inferInstance, h1, h2, h3, h4⟩

/-- `ν`-almost every point has one branch (tex 1006–1012) -/
theorem ae_good : ∀ᵐ x ∂ν, x ∈ S.I.G.good :=
  have := S.coverFacts
  have := h.prob
  ae_good_of_heights S.hg S.hκ S.P.𝔐 S.x₀ S.hμ.support S.I.G S.hmb
    (BackwardMoments.lociCountable S.hg S.hκ S.P.𝔐) ν h.carried h.height

/-- the lift of `ν` to `M̃ / Γ` is one of the measures of Section 4 -/
theorem exists_law : ∃ Cb : S.Loci → ℝ≥0∞, (∀ a, Cb a ≠ ∞) ∧ S.Law Cb (ν.map (τB S.FI)) := by
  have := S.coverFacts
  have := h.prob
  choose Cb hCb hH using fun a : S.Loci => h.height a.1 a.2
  refine ⟨Cb, hCb, (Measure.isProbabilityMeasure_map_iff (measurable_τB S.FI).aemeasurable).2
    inferInstance, map_τB_uSL S.FI ν h.uInv h.ae_good, fun s a => ?_⟩
  have hFm : Measurable (S.ht a) := (S.ht_reg a).lsc.measurable
  have hfπ : Measurable fun z : S.Base => S.ht a (S.pr z) :=
    hFm.comp (continuous_proj S.FI 0).measurable
  have hZ : ∀ g : SL(2, ℝ), Measurable fun z : S.Base => g • z := fun g =>
    (continuous_const_smul g).measurable
  have hX : ∀ g : SL(2, ℝ), Measurable fun z : unitAreaLocus S.P.A => g • z := fun g =>
    (continuous_const_smul g).measurable
  rw [Measure.map_map (hZ _) (measurable_τB S.FI),
    lintegral_map hfπ ((hZ _).comp (measurable_τB S.FI))]
  calc ∫⁻ x, S.ht a (S.pr (((fun z => SL2.aSL (-(s : ℝ)) • z) ∘ τB S.FI) x)) ∂ν
      = ∫⁻ x, S.ht a (SL2.aSL (-(s : ℝ)) • x) ∂ν := by
        refine lintegral_congr_ae (h.ae_good.mono fun x hx => ?_)
        refine congrArg (S.ht a) ?_
        change proj S.FI 0 (SL2.aSL (-(s : ℝ)) • τB S.FI x) = _
        rw [proj_smul, proj_τB S.FI hx]
    _ = ∫⁻ y, S.ht a y ∂(ν.map fun y => SL2.aSL (-(s : ℝ)) • y) :=
        (lintegral_map hFm (hX _)).symm
    _ ≤ Cb a := hH a s

/-- **Proposition 5.3 (i)**: one canonical flag `F_0 ⊂ F_1 ⊂ … ⊂ F_{2n} = B` for `ν` and all earlier
laws -/
theorem exists_flag : ∃ Fl : ∀ k, k ≤ S.dimB → S.Base → S.Planes k,
    ∀ j : ℕ, S.I.IsCanonFlag S.FI (ν.map fun y => SL2.aSL (-(j : ℝ)) • y) Fl :=
  have := S.coverFacts
  have := h.prob
  EarlierLaws.exists_canonFlag_earlier S.I S.FI S.hg S.hκ S.x₀ S.hμ.affine S.hμ.ergodic
    S.hμ.support S.hdich S.huniq (Sat6.hlen S.P.𝔐) S.hmb S.osel ν h.carried h.uInv h.sys h.height

end Initial

/-! ### Lemma 5.8, first row -/

/-- (D) `G_Y = F_{k-1}(Y)`, in a Hodge-orthonormal frame -/
noncomputable abbrev frG (Fl : ∀ k, k ≤ S.dimB → S.Base → S.Planes k) {r : ℕ}
    (hr : r + 1 ≤ S.dimB) (Y : S.Base) : Matrix (Fin S.dimB) (Fin r) ℝ :=
  frS S.FI r (Fl r (Nat.le_of_succ_le hr) Y).1

/-- (D) **A terminal right inverse `σ_*` of `F → F/G` of norm at most `M`** (tex 1994–2006), with
`G = F_{k-1} ⊂ F = F_k` for `k = r + 1`: it is given by the representative `u(Y) ∈ F_Y`, a
measurable function of the terminal point `Y`, of a generator of the line `F_Y / G_Y`, and
`σ_*(t u + G_Y) = t u`.  `frame`: `u(Y)` completes `G_Y` to `F_Y`; `bdd`: `‖σ_*‖ ≤ M` for the Hodge
norm on `F_Y` and the quotient norm `|u + G_Y| = dist(u, G_Y)`. -/
structure IsTerminal (Fl : ∀ k, k ≤ S.dimB → S.Base → S.Planes k) {r : ℕ} (hr : r + 1 ≤ S.dimB)
    (ρ : Measure S.Base) (M : ℝ) (u : S.Base → Fin S.dimB → ℝ) : Prop where
  meas : Measurable u
  frame : ∀ᵐ Y ∂ρ, ∃ E : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ, IsUnit E.det ∧
    snocCol (S.frG Fl hr Y) (u Y) = frS S.FI (r + 1) (Fl (r + 1) hr Y).1 * E
  bdd : ∀ᵐ Y ∂ρ, eucl (u Y) ≤ M * eucl (res (S.frG Fl hr Y) (u Y))

/-- (D) `D_j(u) = |u_j + G_j|`, the quotient norm at the earlier point `Z_j = a_{-j} Y` of the
class of the transported vector `u_j = A(a_{-j}, Y) u(Y)` -/
noncomputable abbrev quotLen (Fl : ∀ k, k ≤ S.dimB → S.Base → S.Planes k) {r : ℕ}
    (hr : r + 1 ≤ S.dimB) (u : S.Base → Fin S.dimB → ℝ) (j : ℕ) (Y : S.Base) : ℝ :=
  DqΩ (Abw S.FI) (S.frG Fl hr) u j Y

/-- (D) `‖T_R S^{[j]}‖` for `S^{[j]} = T_j^{-1} σ_* T̄_j` (tex 2004–2006): `S^{[j]}` maps the unit
vector of the line `F_j / G_j` at `Z_j` to `u_j / D_j(u)`, `u_j = A(a_{-j}, Y) u(Y)`, and
`T_R u_j = u_{j-R}`.  For `R = 0` this is `‖S^{[j]}‖`, and also the norm of the vector `q_j` of
Corollary 5.9 for the choice `u`. -/
noncomputable def pullNorm (Fl : ∀ k, k ≤ S.dimB → S.Base → S.Planes k) {r : ℕ}
    (hr : r + 1 ≤ S.dimB) (u : S.Base → Fin S.dimB → ℝ) (j R : ℕ) (Y : S.Base) : ℝ :=
  eucl (Abw S.FI (j - R) Y *ᵥ u Y) / S.quotLen Fl hr u j Y

/-- **Lemma 5.8 (Prefix estimate), first row of the table** (tex 1992–2012): `B_0 = G = F_{k-1}`,
`B_* = F = F_k`, `B_1 = F/G`, `χ = λ_k`, for every `1 ≤ k = r + 1 ≤ 2n` (the case `k = 1`, where
`G = 0`, is included).

`ν` satisfies the hypotheses of Theorem 1.10 (`Initial`), `F_•` is its canonical flag, and `Y ∼ ν`.
There is `p > 0` such that for every `M` there is `C_M` with (5.5): for **every** terminal right
inverse `σ_*` of norm at most `M`, `sup_{j ≥ 0} 𝔼 ‖S^{[j]}‖^p ≤ C_M`; and for every `ε > 0` there is
`c_ε > 0`, which does not depend on `M`, and for every `M` a `C_{ε,M}` with (5.6):
`ℙ{‖T_R S^{[j]}‖ > e^{(χ+ε)R}} ≤ C_{ε,M} e^{-c_ε R}` for all `R ≤ j`.  All constants are the same
for all these `σ_*`. -/
theorem lemma_5_8_absolute {ν : Measure (unitAreaLocus S.P.A)} (h : S.Initial ν)
    (Fl : ∀ k, k ≤ S.dimB → S.Base → S.Planes k) (hFl : S.I.IsCanonFlag S.FI ν Fl)
    {r : ℕ} (hr : r + 1 ≤ S.dimB) :
    (∃ p : ℝ, 0 < p ∧ ∀ M : ℝ, 0 ≤ M →
      ∃ C : ℝ, ∀ u, S.IsTerminal Fl hr (ν.map (τB S.FI)) M u → ∀ j : ℕ,
        ∫⁻ Y, ENNReal.ofReal (S.pullNorm Fl hr u j 0 Y) ^ p ∂(ν.map (τB S.FI)) ≤
          ENNReal.ofReal C) ∧
      ∀ ε : ℝ, 0 < ε → ∃ c : ℝ, 0 < c ∧ ∀ M : ℝ, 0 ≤ M → ∃ C : ℝ,
        ∀ u, S.IsTerminal Fl hr (ν.map (τB S.FI)) M u → ∀ j R : ℕ, R ≤ j →
          ν.map (τB S.FI) {Y | Real.exp ((S.lam (r + 1) + ε) * R) < S.pullNorm Fl hr u j R Y} ≤
            ENNReal.ofReal (C * Real.exp (-c * R)) := by
  have := S.coverFacts
  have := S.isProb
  have := h.prob
  obtain ⟨Cb, hCb, hL⟩ := h.exists_law
  set ρ := ν.map (τB S.FI) with hρdef
  have := hL.prob
  have hd : S.dimB = S.I.G.V.N - 2 := rfl
  obtain ⟨hm, hπ, hFU, -, hun, -⟩ := hFl
  have hr' : r ≤ S.dimB := Nat.le_of_succ_le hr
  set w := S.I.wCan S.FI (Fl r hr') (Fl (r + 1) hr) with hwdef
  have hnest := ae_nested_stratum S.FI r (fun a : S.Loci => a.1) S.ht S.ht_reg S.loc₀ hr Cb hCb ρ
    hL.uInv hL.height (hm r hr') (hπ r hr') (hun r hr') (hm (r + 1) hr) (hπ (r + 1) hr)
    (hun (r + 1) hr)
  have hwm : Measurable w := S.I.measurable_wCan S.FI (hm r hr') (hm (r + 1) hr)
  have hw0 : ∀ Y, (S.frG Fl hr Y).transpose *ᵥ w Y = 0 := fun Y =>
    termRep_orth (frS_pos S.FI r (Fl r hr' Y)) _
  have hwF : ∀ᵐ Y ∂ρ, ∃ E : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ, IsUnit E.det ∧
      snocCol (S.frG Fl hr Y) (w Y) = frS S.FI (r + 1) (Fl (r + 1) hr Y).1 * E := by
    filter_upwards [hnest] with Y ⟨c, hc⟩
    exact termRep_frame (frS_pos S.FI r (Fl r hr' Y)) (frS_pos S.FI (r + 1) (Fl (r + 1) hr Y)) hc
  have hPm : Measurable (S.frG Fl hr) :=
    (measurable_frS S.FI r).comp (measurable_subtypeVal.comp (hm r hr'))
  have hpos : ∀ n Y, 0 < gramDet (Abw S.FI n Y * S.frG Fl hr Y) := fun n Y =>
    gramDet_Abw_pos S.FI n Y (Fl r hr' Y)
  have hDpos : ∀ᵐ Y ∂ρ, ∀ j, 0 < DqΩ (Abw S.FI) (S.frG Fl hr) w j Y :=
    hwF.mono fun Y hY j => DqΩ_pos S.FI hY j
  have hlam : S.lam (r + 1) = S.I.Λ (r + 1) - S.I.Λ r := rfl
  have hcomb : ∀ M u, S.IsTerminal Fl hr ρ M u → ∀ᵐ Y ∂ρ, ∃ (c : Fin r → ℝ) (s : ℝ),
      u Y = S.frG Fl hr Y *ᵥ c + s • w Y := by
    intro M u hu
    filter_upwards [hu.frame, hwF] with Y ⟨E, _, hE⟩ ⟨E', hE'u, hE'⟩
    exact exists_comb hE hE'u hE'
  have htailD : ∀ ε : ℝ, 0 < ε → _ := fun ε hε =>
    tail_D S.I S.FI S.hg S.hκ S.x₀ S.hμ.affine S.hμ.ergodic S.hμ.support S.hdec S.hdich S.huniq
      S.ht S.ht_reg S.loc₀ S.osel Cb hCb ρ hL.height hr (hm r hr') (hπ r hr') (hFU r hr')
      (hm (r + 1) hr) (hπ (r + 1) hr) (hFU (r + 1) hr) hwF hε
  -- the moments
  have hmom : ∃ p : ℝ, 0 < p ∧ ∀ M : ℝ, 0 ≤ M → ∃ C' : ℝ, 0 ≤ C' ∧
      ∀ u, S.IsTerminal Fl hr ρ M u → ∀ j : ℕ,
        ∫⁻ Y, ENNReal.ofReal (theta (Abw S.FI) (S.frG Fl hr) u j Y) ^ p ∂ρ ≤
          ENNReal.ofReal C' := by
    rcases Nat.eq_zero_or_pos r with rfl | hr0
    · -- `k = 1`: `G = 0`
      refine ⟨1, one_pos, fun M _ => ⟨1, zero_le_one, fun u _ j => ?_⟩⟩
      calc ∫⁻ Y, ENNReal.ofReal (theta (Abw S.FI) (S.frG Fl hr) u j Y) ^ (1 : ℝ) ∂ρ
          ≤ ∫⁻ _, 1 ∂ρ := lintegral_mono fun Y => by
            rw [ENNReal.rpow_one, ← ENNReal.ofReal_one]
            exact ENNReal.ofReal_le_ofReal (StratumInputs.theta_le_one_of_zero _ _ _ j Y)
        _ = ENNReal.ofReal 1 := by rw [lintegral_const, measure_univ, mul_one, ENNReal.ofReal_one]
    have hgap := S.I.Λ_gap (S.I.G.V.N - 2 - r) (by omega) (by omega)
    rw [show S.I.G.V.N - 2 - (S.I.G.V.N - 2 - r) = r by omega] at hgap
    obtain ⟨p₀, C₀, hp₀, hp₁, hmom₀⟩ := prefix_moment_stratum S.I S.FI S.hg S.hκ S.x₀ S.hμ.affine
      S.hμ.ergodic S.hμ.support S.hdec S.hdich S.huniq S.ht S.ht_reg S.loc₀ S.osel Cb hCb ρ hL.uInv
      hL.height hr0 hr hgap (hm r hr') (hπ r hr') (hFU r hr') (hm (r + 1) hr) (hπ (r + 1) hr)
      (hFU (r + 1) hr) hwm hw0 hwF
    obtain ⟨ε, hεdef⟩ : ∃ ε, ε = (2 * S.I.Λ r - S.I.Λ (r - 1) - S.I.Λ (r + 1)) / 4 := ⟨_, rfl⟩
    have hε : 0 < ε := by rw [hεdef]; linarith
    obtain ⟨C₁, c₁, hc₁, hG⟩ := tail_G S.I S.FI S.hg S.hκ S.x₀ S.hμ.affine S.hμ.ergodic
      S.hμ.support S.hdec S.hdich S.huniq S.ht S.ht_reg S.loc₀ S.osel Cb hCb ρ hL.uInv hL.height
      hr0 hr' (hm r hr') (hπ r hr') (hFU r hr') hε
    obtain ⟨C₂, c₂, hc₂, hD⟩ := htailD ε hε
    have hC : max C₁ C₂ ≤ max (max C₁ C₂) 0 := le_max_left _ _
    obtain ⟨p, hp, -, H⟩ := moment_terminal ρ (measurable_Abw S.FI) hPm hwm
      (fun Y => Abw_zero S.FI Y) hpos hw0 hDpos (K := (81 : ℝ) ^ (S.I.G.V.N - 2))
      (β := S.I.Λ (r - 1) - S.I.Λ r + ε) (γ := S.I.Λ (r + 1) - S.I.Λ r + ε)
      (C := max (max C₁ C₂) 0) (c := min c₁ c₂) (one_le_pow₀ (by norm_num))
      (by rw [hεdef]; linarith) (lt_min hc₁ hc₂) (le_max_right _ _)
      (fun Y N x => by
        have := Abw_bwd S.FI Y 0 N x
        rwa [zero_add, Abw_zero, Matrix.one_mulVec] at this)
      (fun Y N x => by
        have := Abw_fwd S.FI Y 0 N x
        rwa [zero_add, Abw_zero, Matrix.one_mulVec] at this)
      (fun l => by
        have h1 := (hG 0 l).trans (ofReal_exp_le ((le_max_left _ _).trans hC)
          (le_max_right _ _) (min_le_left c₁ c₂) l)
        simpa only [zero_add, Abw_zero, Matrix.one_mul] using h1)
      (fun N => by
        have h1 := (hD 0 N).1.trans (ofReal_exp_le ((le_max_right _ _).trans hC)
          (le_max_right _ _) (min_le_right c₁ c₂) N)
        simpa only [zero_add] using h1)
      hp₀ hp₁ hmom₀
    refine ⟨p, hp, fun M hM => ?_⟩
    obtain ⟨C', hC', H'⟩ := H M hM
    exact ⟨C', hC', fun u hu j => H' u (hcomb M u hu) hu.bdd j⟩
  obtain ⟨p, hp, hmom⟩ := hmom
  refine ⟨⟨p, hp, fun M hM => ?_⟩, fun ε hε => ?_⟩
  · obtain ⟨C', -, H⟩ := hmom M hM
    exact ⟨C', fun u hu j => H u hu j⟩
  obtain ⟨C₂, c₂, hc₂, hD⟩ := htailD (ε / 2) (half_pos hε)
  refine ⟨min c₂ (p * ε / 2), lt_min hc₂ (by positivity), fun M hM => ?_⟩
  obtain ⟨C', -, H⟩ := hmom M hM
  refine ⟨max C₂ 0 + max C' 0, fun u hu j R hR => ?_⟩
  exact tail_terminal ρ (measurable_Abw S.FI) hPm hu.meas hpos hDpos (hcomb M u hu) hp
    (fun n N => (hD n N).1) (H u hu) j R hR

/-! ### Corollary 5.9 -/

/-- the canonical representative `wCan ⟂ G_Y` is a terminal inverse of norm one -/
theorem isTerminal_wCan {ν : Measure (unitAreaLocus S.P.A)} (h : S.Initial ν)
    (Fl : ∀ k, k ≤ S.dimB → S.Base → S.Planes k) (hFl : S.I.IsCanonFlag S.FI ν Fl)
    {r : ℕ} (hr : r + 1 ≤ S.dimB) :
    S.IsTerminal Fl hr (ν.map (τB S.FI)) 1
      (S.I.wCan S.FI (Fl r (Nat.le_of_succ_le hr)) (Fl (r + 1) hr)) := by
  have := S.coverFacts
  have := h.prob
  obtain ⟨Cb, hCb, hL⟩ := h.exists_law
  have := hL.prob
  obtain ⟨hm, hπ, hFU, -, hun, -⟩ := hFl
  have hr' : r ≤ S.dimB := Nat.le_of_succ_le hr
  have hnest := ae_nested_stratum S.FI r (fun a : S.Loci => a.1) S.ht S.ht_reg S.loc₀ hr Cb hCb
    (ν.map (τB S.FI)) hL.uInv hL.height (hm r hr') (hπ r hr') (hun r hr') (hm (r + 1) hr)
    (hπ (r + 1) hr) (hun (r + 1) hr)
  refine ⟨S.I.measurable_wCan S.FI (hm r hr') (hm (r + 1) hr), ?_, ae_of_all _ fun Y => ?_⟩
  · filter_upwards [hnest] with Y ⟨c, hc⟩
    exact termRep_frame (frS_pos S.FI r (Fl r hr' Y)) (frS_pos S.FI (r + 1) (Fl (r + 1) hr Y)) hc
  · rw [one_mul]
    exact (congrArg eucl (res_of_orth (termRep_orth (frS_pos S.FI r (Fl r hr' Y)) _))).ge

/-- (D) `b_j = ‖T_a : F_j / G_j → F_Y / G_Y‖` (tex 1964–1969), for the Hodge quotient norms: the
ratio of the quotient lengths of one class at `Y` and at `Z_j`.  It does not depend on the class
`u` (`bj_eq`). -/
noncomputable def bj (Fl : ∀ k, k ≤ S.dimB → S.Base → S.Planes k) {r : ℕ}
    (hr : r + 1 ≤ S.dimB) (u : S.Base → Fin S.dimB → ℝ) (j : ℕ) (Y : S.Base) : ℝ :=
  S.quotLen Fl hr u 0 Y / S.quotLen Fl hr u j Y

theorem bj_eq (Fl : ∀ k, k ≤ S.dimB → S.Base → S.Planes k) {r : ℕ} (hr : r + 1 ≤ S.dimB)
    {u u' : S.Base → Fin S.dimB → ℝ} {Y : S.Base}
    (hY : ∃ E : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ, IsUnit E.det ∧
      snocCol (S.frG Fl hr Y) (u Y) = frS S.FI (r + 1) (Fl (r + 1) hr Y).1 * E)
    (hY' : ∃ E : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ, IsUnit E.det ∧
      snocCol (S.frG Fl hr Y) (u' Y) = frS S.FI (r + 1) (Fl (r + 1) hr Y).1 * E) (j : ℕ) :
    S.bj Fl hr u j Y = S.bj Fl hr u' j Y := by
  have hpos : ∀ n, 0 < gramDet (Abw S.FI n Y * S.frG Fl hr Y) := fun n =>
    gramDet_Abw_pos S.FI n Y (Fl r (Nat.le_of_succ_le hr) Y)
  have hD := fun j => DqΩ_pos S.FI hY j
  have hD' := fun j => DqΩ_pos S.FI hY' j
  obtain ⟨E, _, hE⟩ := hY
  obtain ⟨E', hEu, hE'⟩ := hY'
  obtain ⟨c, s, hc⟩ := exists_comb hE hEu hE'
  have hs : |s| ≠ 0 := by
    intro h0
    have := hD 0
    rw [DqΩ_comb hc 0 (hpos 0), h0, zero_mul] at this
    exact lt_irrefl _ this
  have h0 := (hD' j).ne'
  simp only [bj, quotLen]
  rw [DqΩ_comb hc 0 (hpos 0), DqΩ_comb hc j (hpos j), mul_div_mul_left _ _ hs]

/-- **Corollary 5.9** (tex 2070–2087), for `G = F_{k-1} ⊂ F = F_k`, `1 ≤ k = r + 1 ≤ 2n`, under the
hypotheses of Theorem 1.10.

*The chosen representative.*  `Kc` is the set of terminal points in the working chart ("compact
terminal hits"), `nrm Y` the fixed flat norm of the chart, read on `B_Y`; on `Kc` it is comparable
to the Hodge norm with the constant `c₀` (`hcomp`; "uniformly comparable … on compact boxes", tex
1960–1962).  `u(Y) ∈ F_Y` is a measurable representative of a generator of `F_Y / G_Y` (`hframe`)
which on `Kc` is the orthogonal, that is the shortest, representative of its class for `nrm Y`
(`hmin`).  Then:

1. on terminal hits in `Kc` the splitting has Hodge norm at most `c₀²`;
2. `q_j` (norm `pullNorm … j 0`) is tight on these hits, uniformly in `j`;
3. for `ε > 0`, `‖T_R q_j‖ ≤ e^{(λ_k+ε)R}` outside mass `C e^{-cR}`, for all `R ≤ j`;
4. for `k = 1` the splitting is unique: `G_Y = 0`, a class has one representative;
5. (5.8): for `η > 0` there is `L` with `b_j ‖T_a^{-1}|_{F_Y}‖ ≤ L` outside mass `η`, for all large
   `j`; and `b_j ‖T_a^{-1}|_{G_Y}‖ → 0` in probability.

Here `b_j` is taken with the Hodge quotient norms at both ends; the paper (tex 1946–1960) takes a
fixed flat norm at the terminal end, which on compact terminal hits is comparable.  The flat `b_j`
and `log b_j = λ_k j + o_P(j)` are in `Statements/Sec05_LastQuotient_Growth.lean`
(`Setting.log_bj`, `Setting.log_bj_flat`). -/
theorem corollary_5_9 {ν : Measure (unitAreaLocus S.P.A)} (h : S.Initial ν)
    (Fl : ∀ k, k ≤ S.dimB → S.Base → S.Planes k) (hFl : S.I.IsCanonFlag S.FI ν Fl)
    {r : ℕ} (hr : r + 1 ≤ S.dimB) (Kc : Set S.Base) (hKc : MeasurableSet Kc)
    (nrm : S.Base → (Fin S.dimB → ℝ) → ℝ) {c₀ : ℝ}
    (hcomp : ∀ Y ∈ Kc, ∀ x, eucl x ≤ c₀ * nrm Y x ∧ nrm Y x ≤ c₀ * eucl x)
    (hc₀ : 0 ≤ c₀) (u : S.Base → Fin S.dimB → ℝ) (hum : Measurable u)
    (hframe : ∀ᵐ Y ∂(ν.map (τB S.FI)), ∃ E : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ, IsUnit E.det ∧
      snocCol (S.frG Fl hr Y) (u Y) = frS S.FI (r + 1) (Fl (r + 1) hr Y).1 * E)
    (hmin : ∀ᵐ Y ∂(ν.map (τB S.FI)), Y ∈ Kc → ∀ a : Fin r → ℝ,
      nrm Y (u Y) ≤ nrm Y (u Y + S.frG Fl hr Y *ᵥ a)) :
    (∀ᵐ Y ∂(ν.map (τB S.FI)), Y ∈ Kc → eucl (u Y) ≤ c₀ ^ 2 * S.quotLen Fl hr u 0 Y) ∧
    (∀ η : ℝ≥0∞, 0 < η → ∃ L : ℝ, ∀ j : ℕ,
      ν.map (τB S.FI) (Kc ∩ {Y | L < S.pullNorm Fl hr u j 0 Y}) ≤ η) ∧
    (∀ ε : ℝ, 0 < ε → ∃ C c : ℝ, 0 < c ∧ ∀ j R : ℕ, R ≤ j →
      ν.map (τB S.FI) (Kc ∩ {Y | Real.exp ((S.lam (r + 1) + ε) * R) < S.pullNorm Fl hr u j R Y}) ≤
        ENNReal.ofReal (C * Real.exp (-c * R))) ∧
    (r = 0 → ∀ Y (a : Fin r → ℝ), u Y + S.frG Fl hr Y *ᵥ a = u Y) ∧
    (∀ η : ℝ≥0∞, 0 < η → ∃ L : ℝ, ∀ᶠ j : ℕ in atTop,
      ν.map (τB S.FI) {Y | ∃ v : Fin (r + 1) → ℝ,
        L * eucl (frS S.FI (r + 1) (Fl (r + 1) hr Y).1 *ᵥ v) <
          S.bj Fl hr u j Y * eucl (Abw S.FI j Y *ᵥ (frS S.FI (r + 1) (Fl (r + 1) hr Y).1 *ᵥ v))} ≤
        η) ∧
    (∀ δ : ℝ, 0 < δ → Tendsto (fun j : ℕ => ν.map (τB S.FI) {Y | ∃ v : Fin r → ℝ,
        δ * eucl (S.frG Fl hr Y *ᵥ v) <
          S.bj Fl hr u j Y * eucl (Abw S.FI j Y *ᵥ (S.frG Fl hr Y *ᵥ v))}) atTop (𝓝 0)) := by
  classical
  have hd : S.dimB = S.I.G.V.N - 2 := rfl
  have := S.coverFacts
  have := S.isProb
  have := h.prob
  obtain ⟨Cb, hCb, hL⟩ := h.exists_law
  set ρ := ν.map (τB S.FI) with hρdef
  have := hL.prob
  have hr' : r ≤ S.dimB := Nat.le_of_succ_le hr
  have hq0 : ∀ v Y, S.quotLen Fl hr v 0 Y = eucl (res (S.frG Fl hr Y) (v Y)) := by
    intro v Y
    change eucl (res (Abw S.FI 0 Y * S.frG Fl hr Y) (Abw S.FI 0 Y *ᵥ v Y)) = _
    rw [Abw_zero, Matrix.one_mul, Matrix.one_mulVec]
  -- 1
  have h1 : ∀ᵐ Y ∂ρ, Y ∈ Kc → eucl (u Y) ≤ c₀ ^ 2 * S.quotLen Fl hr u 0 Y := by
    filter_upwards [hmin] with Y hY hYK
    have e : u Y + S.frG Fl hr Y *ᵥ (-coef (S.frG Fl hr Y) (u Y)) =
        res (S.frG Fl hr Y) (u Y) := by
      rw [res, Matrix.mulVec_neg, sub_eq_add_neg]
    have h2 := hY hYK (-coef (S.frG Fl hr Y) (u Y))
    rw [e] at h2
    rw [hq0]
    calc eucl (u Y) ≤ c₀ * nrm Y (u Y) := (hcomp Y hYK _).1
      _ ≤ c₀ * (c₀ * eucl (res (S.frG Fl hr Y) (u Y))) :=
          mul_le_mul_of_nonneg_left (h2.trans (hcomp Y hYK _).2) hc₀
      _ = _ := by ring
  -- the cut-off choice
  have hw := S.isTerminal_wCan h Fl hFl hr
  set w := S.I.wCan S.FI (Fl r hr') (Fl (r + 1) hr)
  set u' : S.Base → Fin S.dimB → ℝ := Kc.piecewise u w with hu'def
  have hw0 : ∀ Y, (S.frG Fl hr Y).transpose *ᵥ w Y = 0 := fun Y =>
    termRep_orth (frS_pos S.FI r (Fl r hr' Y)) _
  set M := max (c₀ ^ 2) 1
  have hM : 0 ≤ M := zero_le_one.trans (le_max_right _ _)
  have hu' : S.IsTerminal Fl hr ρ M u' := by
    refine ⟨hum.piecewise hKc hw.meas, ?_, ?_⟩
    · filter_upwards [hframe, hw.frame] with Y h2 h3
      by_cases hY : Y ∈ Kc
      · rwa [hu'def, Set.piecewise_eq_of_mem _ _ _ hY]
      · rwa [hu'def, Set.piecewise_eq_of_notMem _ _ _ hY]
    · filter_upwards [h1, hw.bdd] with Y h2 h3
      by_cases hY : Y ∈ Kc
      · rw [hu'def, Set.piecewise_eq_of_mem _ _ _ hY]
        refine (h2 hY).trans ?_
        rw [hq0]
        exact mul_le_mul_of_nonneg_right (le_max_left _ _) (eucl_nonneg _)
      · rw [hu'def, Set.piecewise_eq_of_notMem _ _ _ hY]
        exact h3.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (eucl_nonneg _))
  have heq : ∀ Y ∈ Kc, ∀ j R, S.pullNorm Fl hr u j R Y = S.pullNorm Fl hr u' j R Y := by
    intro Y hY j R
    have e : u' Y = u Y := Set.piecewise_eq_of_mem _ _ _ hY
    simp only [pullNorm, quotLen, DqΩ, e]
  obtain ⟨⟨p, hp, H⟩, htail⟩ := S.lemma_5_8_absolute h Fl hFl hr
  obtain ⟨C, hC⟩ := H M hM
  have hPm : Measurable (S.frG Fl hr) :=
    (measurable_frS S.FI r).comp (measurable_subtypeVal.comp (hFl.1 r hr'))
  have hbj : ∀ᵐ Y ∂ρ, ∀ j, S.bj Fl hr u j Y = S.bj Fl hr w j Y := by
    filter_upwards [hframe, hw.frame] with Y hY hY' j
    exact S.bj_eq Fl hr hY hY' j
  refine ⟨h1, fun η hη => ?_, fun ε hε => ?_, fun h0 Y a => ?_, fun η hη => ?_, fun δ hδ => ?_⟩
  · obtain ⟨L, hL⟩ := tight_of_moment ρ (measurable_theta (measurable_Abw S.FI) hPm hu'.meas) hp
      (hC u' hu') η hη
    refine ⟨L, fun j => (measure_mono ?_).trans (hL j)⟩
    rintro Y ⟨hY, hLY⟩
    have hLY' : L < S.pullNorm Fl hr u j 0 Y := hLY
    rw [heq Y hY] at hLY'
    exact hLY'
  · obtain ⟨c, hc, htail'⟩ := htail ε hε
    obtain ⟨C, H'⟩ := htail' M hM
    refine ⟨C, c, hc, fun j R hR => (measure_mono ?_).trans (H' u' hu' j R hR)⟩
    rintro Y ⟨hY, hLY⟩
    have hLY' : Real.exp ((S.lam (r + 1) + ε) * R) < S.pullNorm Fl hr u j R Y := hLY
    rw [heq Y hY] at hLY'
    exact hLY'
  · subst h0
    ext i
    simp
  · rcases Nat.eq_zero_or_pos r with rfl | hr0
    · -- `k = 1`: `F_Y = ℝ u` and `b_j |A_j v| = |v|`
      refine ⟨1, Eventually.of_forall fun j => ?_⟩
      refine le_trans (le_of_eq (measure_eq_zero_iff_ae_notMem.2 ?_)) hη.le
      filter_upwards [hframe] with Y hY hmem
      obtain ⟨v, hv⟩ := hmem
      have hD := DqΩ_pos S.FI hY j
      have hres : ∀ (P : Matrix (Fin S.dimB) (Fin 0) ℝ) x, res P x = x := fun P x =>
        res_of_orth (funext fun i => i.elim0)
      have hDj : S.quotLen Fl hr u j Y = eucl (Abw S.FI j Y *ᵥ u Y) := congrArg eucl (hres _ _)
      have hD0 : S.quotLen Fl hr u 0 Y = eucl (u Y) := by rw [hq0]; exact congrArg eucl (hres _ _)
      obtain ⟨E, hE, he⟩ := hY
      have hv' : frS S.FI (0 + 1) (Fl (0 + 1) hr Y).1 *ᵥ v = (E⁻¹ *ᵥ v) (Fin.last 0) • u Y := by
        have e1 : frS S.FI (0 + 1) (Fl (0 + 1) hr Y).1 = snocCol (S.frG Fl hr Y) (u Y) * E⁻¹ := by
          rw [he, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hE, Matrix.mul_one]
        rw [e1, ← Matrix.mulVec_mulVec, snocCol_mulVec]
        ext i
        simp [Matrix.mulVec]
      rw [hv', Matrix.mulVec_smul, eucl_smul', eucl_smul', bj, hDj, hD0, one_mul] at hv
      have hDj' : 0 < eucl (Abw S.FI j Y *ᵥ u Y) := hDj ▸ hD
      refine absurd hv (not_lt.2 (le_of_eq ?_))
      field_simp
    have hgap := S.I.Λ_gap (S.I.G.V.N - 2 - r) (by omega) (by omega)
    rw [show S.I.G.V.N - 2 - (S.I.G.V.N - 2 - r) = r by omega] at hgap
    obtain ⟨L, hLq⟩ := lastQuotient_F_stratum S.I S.FI S.hg S.hκ S.x₀ S.hμ.affine
      S.hμ.ergodic S.hμ.support S.hdec S.hdich S.huniq S.ht S.ht_reg S.loc₀ S.osel Cb hCb ρ hL.uInv
      hL.height hr0 hr hgap (hFl.1 r hr') (hFl.2.1 r hr') (hFl.2.2.1 r hr') (hFl.1 (r + 1) hr)
      (hFl.2.1 (r + 1) hr) (hFl.2.2.1 (r + 1) hr) hw.meas hw0 hw.frame η hη
    refine ⟨|L|, hLq.mono fun j hj => (measure_mono_ae ?_).trans hj⟩
    filter_upwards [hbj, hw.frame] with Y hY hYf hmem
    obtain ⟨v, hv⟩ := hmem
    refine ⟨v, ?_⟩
    have hb : S.bj Fl hr u j Y = eucl (w Y) / DqΩ (Abw S.FI) (S.frG Fl hr) w j Y := by
      rw [hY, bj, hq0, res_of_orth (hw0 Y)]
    rw [hb] at hv
    have h3 := pow_lt_pow_left₀ hv (mul_nonneg (abs_nonneg _) (eucl_nonneg _)) two_ne_zero
    rwa [mul_pow, mul_pow, eucl_sq, eucl_sq, sq_abs] at h3
  · rcases Nat.eq_zero_or_pos r with rfl | hr0
    · refine tendsto_const_nhds.congr fun j => ?_
      refine (measure_eq_zero_iff_ae_notMem.2 (ae_of_all _ fun Y hmem => ?_)).symm
      obtain ⟨v, hv⟩ := hmem
      have e : S.frG Fl hr Y *ᵥ v = 0 := by ext i; simp [Matrix.mulVec]
      have e0 : eucl (0 : Fin S.dimB → ℝ) = 0 := by simp [eucl]
      rw [e, Matrix.mulVec_zero, e0, mul_zero, mul_zero] at hv
      exact lt_irrefl _ hv
    have hgap := S.I.Λ_gap (S.I.G.V.N - 2 - r) (by omega) (by omega)
    rw [show S.I.G.V.N - 2 - (S.I.G.V.N - 2 - r) = r by omega] at hgap
    obtain ⟨C, c, hc, hLq⟩ := lastQuotient_G_stratum S.I S.FI S.hg S.hκ S.x₀ S.hμ.affine
      S.hμ.ergodic S.hμ.support S.hdec S.hdich S.huniq S.ht S.ht_reg S.loc₀ S.osel Cb hCb ρ hL.uInv
      hL.height hr0 hr hgap (hFl.1 r hr') (hFl.2.1 r hr') (hFl.2.2.1 r hr') (hFl.1 (r + 1) hr)
      (hFl.2.1 (r + 1) hr) (hFl.2.2.1 (r + 1) hr) hw0 hw.frame
    have hlim : Tendsto (fun j : ℕ => ENNReal.ofReal (C * Real.exp (-c * j))) atTop (𝓝 0) := by
      have h := ((Real.tendsto_exp_atBot.comp
        (tendsto_natCast_atTop_atTop.const_mul_atTop_of_neg (neg_neg_of_pos hc))).const_mul C)
      rw [mul_zero] at h
      have h' := ENNReal.tendsto_ofReal h
      rwa [ENNReal.ofReal_zero] at h'
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
      (Eventually.of_forall fun _ => zero_le) ((hLq δ hδ).mono fun j hj =>
        (measure_mono_ae ?_).trans hj)
    filter_upwards [hbj] with Y hY hmem
    obtain ⟨v, hv⟩ := hmem
    refine ⟨v, ?_⟩
    have hb : S.bj Fl hr u j Y = eucl (w Y) / DqΩ (Abw S.FI) (S.frG Fl hr) w j Y := by
      rw [hY, bj, hq0, res_of_orth (hw0 Y)]
    rw [hb] at hv
    have h3 := pow_lt_pow_left₀ hv (mul_nonneg hδ.le (eucl_nonneg _)) two_ne_zero
    rwa [mul_pow, mul_pow, eucl_sq, eucl_sq] at h3

end Setting

end Sat21
end RationalBilliards
