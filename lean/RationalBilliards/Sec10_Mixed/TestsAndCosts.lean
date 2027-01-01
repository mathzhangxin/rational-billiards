/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec09_Counting.PlaneGap

/-!
# The mixed case, II: tests, costs and Proposition 10.3 (Sections 10.4–10.5 of the paper)

The parts of Sections 10.4 and 10.5 that are linear algebra, measure theory or counting: the row
test of Lemma 10.2 for `ℓ = 0`, the choice of the test inputs (`test_coeff_choice`), the two
successor gaps of Section 10.5 (`mixed_successor_gap_proj`, `mixed_successor_gap_full`), the cost
of the matrix ("Matrices and rows", `mixed_matrix_count`), and the absorption of the polynomial
factors into the slack.
-/

open MeasureTheory Matrix

namespace RationalBilliards

namespace MixedCase

/-! ### Proposition 10.3 -/

/-- the incidence rate of Section 10.5: `D_* + Λ_ℓ`, with `D_* = 3 + ℓ + s` ("the incidence
exponent is `D_* + Λ_ℓ`"; for `ℓ = 0` this is `s + 3` since `Λ_0 = 0`) -/
def mixedIncRate (s : ℝ) (Λ : ℕ → ℝ) (ℓ : ℕ) : ℝ := (3 + ℓ + s) + Λ ℓ

/-- the description rate of Section 10.5: `D_* - Λ_ℓ` for `ℓ > 0` ("the number of matrix and
next-row pairs is at most `C e^{(D_* - Λ_ℓ + ε) h}`"), `s + 1` for `ℓ = 0` ("There are at most
`C e^{(s+1) h}` matrices and no second-row bins") -/
noncomputable def mixedDescRate (s : ℝ) (Λ : ℕ → ℝ) (ℓ : ℕ) : ℝ :=
  if ℓ = 0 then s + 1 else (3 + ℓ + s) - Λ ℓ

/-- "The strict differences between the incidence and description rates before losses are
`2Λ_ℓ` for `ℓ > 0`, and `2` for `ℓ = 0`." -/
theorem mixed_rate_gap (s : ℝ) (Λ : ℕ → ℝ) (hΛ0 : Λ 0 = 0) (ℓ : ℕ) :
    mixedIncRate s Λ ℓ - mixedDescRate s Λ ℓ = if ℓ = 0 then 2 else 2 * Λ ℓ := by
  unfold mixedIncRate mixedDescRate
  split_ifs with h
  · subst h
    rw [hΛ0]
    push_cast
    ring
  · ring

/-- **The polynomial factors are absorbed into the slack.** "There are `O(1+h)` choices of sign
and logarithmic bin": a count `C (1+h) e^{(R+γ) h}` is at most `e^{(R+2γ) h}` for all large `h`.
-/
theorem poly_exp_absorb {C R γ : ℝ} (hγ : 0 < γ) :
    ∀ᶠ h : ℕ in Filter.atTop,
      C * (1 + h) * Real.exp ((R + γ) * h) ≤ Real.exp ((R + 2 * γ) * h) := by
  set K := |C| * (1 + 2 / γ) + 1 with hK
  have hK1 : 1 ≤ K := by
    have : 0 ≤ |C| * (1 + 2 / γ) := by positivity
    linarith
  obtain ⟨N, hN⟩ := exists_nat_gt (2 / γ * Real.log K)
  refine Filter.eventually_atTop.2 ⟨N, fun h hh => ?_⟩
  have hh' : (2 / γ * Real.log K) < h := lt_of_lt_of_le hN (by exact_mod_cast hh)
  have hh0 : (0 : ℝ) ≤ h := Nat.cast_nonneg h
  -- `1 + h ≤ (1 + 2/γ) e^{γh/2}`
  have h1 : 1 + (h : ℝ) ≤ (1 + 2 / γ) * Real.exp (γ * h / 2) := by
    have he := Real.add_one_le_exp (γ * h / 2)
    have h1a : 1 + (h : ℝ) ≤ (1 + 2 / γ) * (γ * h / 2 + 1) := by
      have e : (1 + 2 / γ) * (γ * h / 2 + 1) = 1 + h + γ * h / 2 + 2 / γ := by
        field_simp
        ring
      rw [e]
      have : 0 ≤ 2 / γ := by positivity
      nlinarith
    exact h1a.trans (mul_le_mul_of_nonneg_left he (by positivity))
  -- `K ≤ e^{γh/2}`
  have h2 : K ≤ Real.exp (γ * h / 2) := by
    rw [← Real.exp_log (by linarith : (0 : ℝ) < K)]
    refine Real.exp_le_exp.2 ?_
    have hlog : Real.log K < γ * h / 2 :=
      calc Real.log K = γ / 2 * (2 / γ * Real.log K) := by field_simp
        _ < γ / 2 * h := mul_lt_mul_of_pos_left hh' (by positivity)
        _ = γ * h / 2 := by ring
    exact hlog.le
  have h3 : C * (1 + h) ≤ Real.exp (γ * h) := by
    calc C * (1 + h) ≤ |C| * (1 + h) := mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)
      _ ≤ |C| * ((1 + 2 / γ) * Real.exp (γ * h / 2)) :=
          mul_le_mul_of_nonneg_left h1 (abs_nonneg C)
      _ ≤ K * Real.exp (γ * h / 2) := by
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
      _ ≤ Real.exp (γ * h / 2) * Real.exp (γ * h / 2) :=
          mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
      _ = Real.exp (γ * h) := by rw [← Real.exp_add]; ring_nf
  calc C * (1 + h) * Real.exp ((R + γ) * h) ≤ Real.exp (γ * h) * Real.exp ((R + γ) * h) :=
        mul_le_mul_of_nonneg_right h3 (Real.exp_pos _).le
    _ = Real.exp ((R + 2 * γ) * h) := by rw [← Real.exp_add]; ring_nf

/-! ### Section 10.4: the choice of the coefficients in the tests -/

section Tests

variable {V Wq : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup Wq] [InnerProductSpace ℝ Wq]

/-- **The choice of `u` in the first test (10.x).**  `L = [H]_{D̄}` (the graph map followed by
passage to `V̄/D̄`), `g = [p̂]_{D̄} ≠ 0`, `φ = Ω(·, y)` with `φ(x) = 1`.  If `L` is within `κ` of
`φ ⊗ a g` for some proposed coefficient `a`, then it is within `κ (1 + ‖φ‖ ‖x‖)` of `φ ⊗ u g` for
the coefficient `u` of the orthogonal projection of `L x` onto `ℝ g`, and `|u| ‖g‖ ≤ ‖L x‖`.
Paper: "We may take `u` by projecting `[Hx]_{D̄}` orthogonally onto that generator.  Replacing a
proposed coefficient by this one … costs only a bounded factor in the tolerance, since
`φ(x) = 1`." -/
theorem test_coeff_choice (L : V →L[ℝ] Wq) (φ : V →L[ℝ] ℝ) {x : V} (hx : φ x = 1) {g : Wq}
    (hg : g ≠ 0) {a κ : ℝ} (hL : ∀ v, ‖L v - φ v • (a • g)‖ ≤ κ * ‖v‖) :
    (∀ v, ‖L v - φ v • ((inner ℝ (L x) g / ‖g‖ ^ 2) • g)‖ ≤ κ * (1 + ‖φ‖ * ‖x‖) * ‖v‖) ∧
      |inner ℝ (L x) g / ‖g‖ ^ 2| * ‖g‖ ≤ ‖L x‖ := by
  have hg0 : 0 < ‖g‖ := norm_pos_iff.2 hg
  set u := inner ℝ (L x) g / ‖g‖ ^ 2 with hu
  -- `|u - a| ‖g‖ ≤ ‖L x - a g‖ ≤ κ ‖x‖`
  have hdiff : |u - a| * ‖g‖ ≤ κ * ‖x‖ := by
    have h1 : u - a = inner ℝ (L x - a • g) g / ‖g‖ ^ 2 := by
      rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hu]
      field_simp
    have h2 : |u - a| * ‖g‖ ≤ ‖L x - a • g‖ := by
      rw [h1, abs_div, abs_of_pos (pow_pos hg0 2), div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      calc |inner ℝ (L x - a • g) g| * ‖g‖ ≤ ‖L x - a • g‖ * ‖g‖ * ‖g‖ :=
            mul_le_mul_of_nonneg_right (abs_real_inner_le_norm _ _) hg0.le
        _ = ‖L x - a • g‖ * ‖g‖ ^ 2 := by ring
    have h3 := hL x
    rw [hx, one_smul] at h3
    exact h2.trans h3
  refine ⟨fun v => ?_, ?_⟩
  · have hsplit : L v - φ v • (u • g) = (L v - φ v • (a • g)) + (φ v * (a - u)) • g := by
      rw [smul_smul, smul_smul, mul_sub, sub_smul]
      abel
    rw [hsplit]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_sub_comm a u, mul_assoc]
    have h4 : |φ v| ≤ ‖φ‖ * ‖v‖ := by
      rw [← Real.norm_eq_abs]; exact φ.le_opNorm v
    calc ‖L v - φ v • (a • g)‖ + |φ v| * (|u - a| * ‖g‖)
        ≤ κ * ‖v‖ + ‖φ‖ * ‖v‖ * (κ * ‖x‖) :=
          add_le_add (hL v) (mul_le_mul h4 hdiff (by positivity) (by positivity))
      _ = κ * (1 + ‖φ‖ * ‖x‖) * ‖v‖ := by ring
  · rw [hu, abs_div, abs_of_pos (pow_pos hg0 2), div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    calc |inner ℝ (L x) g| * ‖g‖ ≤ ‖L x‖ * ‖g‖ * ‖g‖ :=
          mul_le_mul_of_nonneg_right (abs_real_inner_le_norm _ _) hg0.le
      _ = ‖L x‖ * ‖g‖ ^ 2 := by ring

/-- **The choice of `w` in the second test (10.x)**: "Replacing … `w` by `Δ x` costs only a
bounded factor in the tolerance, since `φ(x) = 1`." -/
theorem test_vec_choice (Δ : V →L[ℝ] Wq) (φ : V →L[ℝ] ℝ) {x : V} (hx : φ x = 1) {w : Wq}
    {κ : ℝ} (hΔ : ∀ v, ‖Δ v - φ v • w‖ ≤ κ * ‖v‖) :
    ∀ v, ‖Δ v - φ v • Δ x‖ ≤ κ * (1 + ‖φ‖ * ‖x‖) * ‖v‖ := by
  have hdiff : ‖Δ x - w‖ ≤ κ * ‖x‖ := by
    have h := hΔ x
    rwa [hx, one_smul] at h
  intro v
  have hsplit : Δ v - φ v • Δ x = (Δ v - φ v • w) - φ v • (Δ x - w) := by
    rw [smul_sub]; abel
  rw [hsplit]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul, Real.norm_eq_abs]
  have h4 : |φ v| ≤ ‖φ‖ * ‖v‖ := by
    rw [← Real.norm_eq_abs]; exact φ.le_opNorm v
  calc ‖Δ v - φ v • w‖ + |φ v| * ‖Δ x - w‖ ≤ κ * ‖v‖ + ‖φ‖ * ‖v‖ * (κ * ‖x‖) :=
        add_le_add (hΔ v) (mul_le_mul h4 hdiff (norm_nonneg _) (by positivity))
    _ = κ * (1 + ‖φ‖ * ‖x‖) * ‖v‖ := by ring

end Tests

/-! ### Lemma 10.2, the row test for `ℓ = 0` -/

section RowTest

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- **The radical of the form on `D̃` (`ℓ = 0`), quantitatively.**  Write the row displacement
`y' - y = a x₀ + b y + s + c (α p̂ + z₀) + e` with `s ∈ S` and an error `e` (the decomposition along
`D̃ = span(x, y, S, α p̂ + z₀)`, `e` of size `dist(y', D̃)`).  Then
`dist(y' - y, S + ℝ z₀) ≤ ‖x₀‖ |Ω(y, y'-y)| + ‖y‖ |Ω(x₀, y'-y)| + |c| |α| ‖p̂‖`
`+ (1 + 2‖Ω‖‖x₀‖‖y‖) ‖e‖`.
Paper: "The radical of the form on `D̃` is then `S + ℝ(α p̂ + z₀)`, at distance `O(|α|)` from
`S + ℝ z₀`.  In fact, the mixed vector is perpendicular to both rows and the restricted form has
rank two."  Hypotheses: `hΩ` (D): `Ω` is alternating; `hS` (D): `S ⊆ K` lies in the radical of
the pulled-back form; `hxy` (D): `Ω(x₀, y) = 1` (unit area); `hmx`, `hmy` (G): "the mixed vector
is perpendicular to both rows". -/
theorem dist_rowDisp_le (Ω : V →L[ℝ] V →L[ℝ] ℝ) (hΩ : ∀ v, Ω v v = 0) (S : Submodule ℝ V)
    (hS : ∀ s ∈ S, ∀ v, Ω s v = 0) {x₀ y z₀ ph : V} {α : ℝ} (hxy : Ω x₀ y = 1)
    (hmx : Ω (α • ph + z₀) x₀ = 0) (hmy : Ω (α • ph + z₀) y = 0)
    {a b c : ℝ} {s e : V} (hs : s ∈ S) :
    Metric.infDist (a • x₀ + b • y + s + c • (α • ph + z₀) + e)
        ((S ⊔ Submodule.span ℝ {z₀} : Submodule ℝ V) : Set V) ≤
      ‖x₀‖ * |Ω y (a • x₀ + b • y + s + c • (α • ph + z₀) + e)| +
        ‖y‖ * |Ω x₀ (a • x₀ + b • y + s + c • (α • ph + z₀) + e)| +
        |c| * |α| * ‖ph‖ + (1 + 2 * ‖Ω‖ * ‖x₀‖ * ‖y‖) * ‖e‖ := by
  -- antisymmetry
  have hanti : ∀ u v, Ω u v = -Ω v u := by
    intro u v
    have h := hΩ (u + v)
    simp only [map_add, add_apply, hΩ, zero_add, add_zero] at h
    linarith
  set v' := a • x₀ + b • y + s + c • (α • ph + z₀) + e with hv'
  have hyv : Ω y v' = -a + Ω y e := by
    have h1 : Ω y s = 0 := by rw [hanti]; simp [hS s hs]
    have h2 : Ω y (α • ph + z₀) = 0 := by rw [hanti, hmy, neg_zero]
    have h3 : Ω y x₀ = -1 := by rw [hanti, hxy]
    simp only [hv', map_add, map_smul, smul_eq_mul, h1, h2, h3, hΩ]
    ring
  have hxv : Ω x₀ v' = b + Ω x₀ e := by
    have h1 : Ω x₀ s = 0 := by rw [hanti]; simp [hS s hs]
    have h2 : Ω x₀ (α • ph + z₀) = 0 := by rw [hanti, hmx, neg_zero]
    simp only [hv', map_add, map_smul, smul_eq_mul, h1, h2, hxy, hΩ]
    ring
  have hmem : s + c • z₀ ∈ (S ⊔ Submodule.span ℝ {z₀} : Submodule ℝ V) :=
    Submodule.add_mem _ (Submodule.mem_sup_left hs)
      (Submodule.mem_sup_right (Submodule.smul_mem _ c (Submodule.mem_span_singleton_self z₀)))
  refine (Metric.infDist_le_dist_of_mem hmem).trans ?_
  have hdiff : v' - (s + c • z₀) = a • x₀ + b • y + (c * α) • ph + e := by
    rw [hv', smul_add, smul_smul]
    abel
  rw [dist_eq_norm, hdiff]
  have hye : |Ω y e| ≤ ‖Ω‖ * ‖y‖ * ‖e‖ := by
    rw [← Real.norm_eq_abs]; exact Ω.le_opNorm₂ y e
  have hxe : |Ω x₀ e| ≤ ‖Ω‖ * ‖x₀‖ * ‖e‖ := by
    rw [← Real.norm_eq_abs]; exact Ω.le_opNorm₂ x₀ e
  have ha : |a| ≤ |Ω y v'| + ‖Ω‖ * ‖y‖ * ‖e‖ := by
    have : a = Ω y e - Ω y v' := by rw [hyv]; ring
    rw [this]
    refine (abs_sub _ _).trans ?_
    linarith
  have hb : |b| ≤ |Ω x₀ v'| + ‖Ω‖ * ‖x₀‖ * ‖e‖ := by
    have : b = Ω x₀ v' - Ω x₀ e := by rw [hxv]; ring
    rw [this]
    refine (abs_sub _ _).trans ?_
    linarith
  calc ‖a • x₀ + b • y + (c * α) • ph + e‖
      ≤ |a| * ‖x₀‖ + |b| * ‖y‖ + |c| * |α| * ‖ph‖ + ‖e‖ := by
        refine norm_add₄_le.trans ?_
        rw [norm_smul, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
          Real.norm_eq_abs, abs_mul]
    _ ≤ (|Ω y v'| + ‖Ω‖ * ‖y‖ * ‖e‖) * ‖x₀‖ + (|Ω x₀ v'| + ‖Ω‖ * ‖x₀‖ * ‖e‖) * ‖y‖ +
        |c| * |α| * ‖ph‖ + ‖e‖ := by
        gcongr
    _ = ‖x₀‖ * |Ω y v'| + ‖y‖ * |Ω x₀ v'| + |c| * |α| * ‖ph‖ +
        (1 + 2 * ‖Ω‖ * ‖x₀‖ * ‖y‖) * ‖e‖ := by ring

/-- **The row forecast for `ℓ = 0` (Lemma 10.2, test (10.y)), linear-strip step.**  The rows at
fixed `y` are parametrized by the cube, `x(t) = x₀ + ∑ t_k w_k`, and the direction `y` is a
bounded combination `y = ∑ c_k w_k`, `∑ |c_k| ≤ C_y` ((G): the section at fixed `y` is the flat
affine plane `{x ∈ D̃ : Ω(x, y) = 1} ∋ x₀ + ℝ y`, parametrized by the cube coordinate).  If the
row test fails, `dist(y' - y, S + ℝ z₀) ≥ τ`, while the decomposition error and the `O(|α|)`
term are at most `τ/2`, then the time conclusion `|Ω(x, y' - y)| ≤ ζ` holds only on a fraction
`≤ (4p+4) ζ (‖x₀‖ C_y + ‖y‖) / (τ/2)` of the cube.
Paper: "The linear strip argument in the proof of Lemma 8.8, applied to `Ω(·, y' - y)`, gives the
row forecast up to a fraction `O_τ(ζ)` once `|α| + r_j + t_j` is sufficiently small." -/
theorem mixed_row_forecast (Ω : V →L[ℝ] V →L[ℝ] ℝ) (hΩ : ∀ v, Ω v v = 0) (S : Submodule ℝ V)
    (hS : ∀ s ∈ S, ∀ v, Ω s v = 0) {x₀ y z₀ ph : V} {α : ℝ} (hxy : Ω x₀ y = 1)
    (hmx : Ω (α • ph + z₀) x₀ = 0) (hmy : Ω (α • ph + z₀) y = 0)
    {p : ℕ} (w : Fin p → V) (cy : Fin p → ℝ) {Cy : ℝ} (hy : y = ∑ k, cy k • w k)
    (hCy : ∑ k, |cy k| ≤ Cy)
    {a b c τ ζ : ℝ} {s e : V} (hs : s ∈ S) (hτ : 0 < τ) (hζ : 0 ≤ ζ)
    (hfail : τ ≤ Metric.infDist (a • x₀ + b • y + s + c • (α • ph + z₀) + e)
        ((S ⊔ Submodule.span ℝ {z₀} : Submodule ℝ V) : Set V))
    (hsmall : |c| * |α| * ‖ph‖ + (1 + 2 * ‖Ω‖ * ‖x₀‖ * ‖y‖) * ‖e‖ ≤ τ / 2) :
    MeasureTheory.volume {t : Fin p → ℝ | t ∈ Set.Icc (0 : Fin p → ℝ) 1 ∧
        |Ω (x₀ + ∑ k, t k • w k) (a • x₀ + b • y + s + c • (α • ph + z₀) + e)| ≤ ζ} ≤
      ENNReal.ofReal ((4 * p + 4) * ζ / ((τ / 2) / (‖x₀‖ * Cy + ‖y‖ + 1))) := by
  set v' := a • x₀ + b • y + s + c • (α • ph + z₀) + e with hv'
  have hd := dist_rowDisp_le Ω hΩ S hS hxy hmx hmy hs (a := a) (b := b) (c := c) (e := e)
  have hCy0 : 0 ≤ Cy := le_trans (Finset.sum_nonneg fun k _ => abs_nonneg _) hCy
  set K := ‖x₀‖ * Cy + ‖y‖ + 1 with hK
  have hK0 : 0 < K := by positivity
  have hs0 : 0 < (τ / 2) / K := by positivity
  -- the affine map in the cube coordinate
  have hset : {t : Fin p → ℝ | t ∈ Set.Icc (0 : Fin p → ℝ) 1 ∧
      |Ω (x₀ + ∑ k, t k • w k) v'| ≤ ζ} =
      {t : Fin p → ℝ | t ∈ Set.Icc (0 : Fin p → ℝ) 1 ∧
      ‖Ω x₀ v' + ∑ k, t k • Ω (w k) v'‖ ≤ ζ} := by
    ext t
    simp only [Set.mem_ofPred_eq, map_add, map_sum, map_smul, add_apply, sum_apply,
      smul_apply, Real.norm_eq_abs]
  rw [hset]
  refine strip_measure_le (Ω x₀ v') (fun k => Ω (w k) v') hs0 hζ ?_
  -- one coefficient is large
  by_contra hcon
  push Not at hcon
  obtain ⟨h0, hk⟩ := hcon
  rw [Real.norm_eq_abs] at h0
  have hy' : |Ω y v'| ≤ Cy * ((τ / 2) / K) := by
    rw [hy, map_sum]
    simp only [map_smul, sum_apply, smul_apply, smul_eq_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ k, |cy k * Ω (w k) v'| ≤ ∑ k, |cy k| * ((τ / 2) / K) := by
          refine Finset.sum_le_sum fun k _ => ?_
          rw [abs_mul]
          have := hk k
          rw [Real.norm_eq_abs] at this
          exact mul_le_mul_of_nonneg_left this.le (abs_nonneg _)
      _ = (∑ k, |cy k|) * ((τ / 2) / K) := by rw [Finset.sum_mul]
      _ ≤ Cy * ((τ / 2) / K) := mul_le_mul_of_nonneg_right hCy hs0.le
  have h1 : τ ≤ ‖x₀‖ * (Cy * ((τ / 2) / K)) + ‖y‖ * ((τ / 2) / K) + τ / 2 := by
    have := hfail.trans hd
    nlinarith [norm_nonneg x₀, norm_nonneg y]
  have h2 : (τ / 2) / K * K = τ / 2 := div_mul_cancel₀ _ hK0.ne'
  nlinarith

end RowTest

/-! ### Section 10.5: two simultaneous successor estimates -/

section Successor

variable {d : ℕ}

/-- **The successor estimate in the projected space `V̄` (first gap of Section 10.5).**
Lemma 9.6 (`dist_transport_le`) with main vector `u p̂` and error `τ r_j`, combined with
`A p̂ ≡ κ p̂₁ (mod A Ê_ℓ ⊆ A D̄)`, `κ = α₁/α`, `r_{j+h} = e^{-h} |κ| r_j`, `e^{-h} ≪ |κ|`,
`‖A‖, ‖A⁻¹‖ ≪ e^h` and `τ = e^{-12h}`, gives
`gap(Ā D̄, Ā D̄') ≤ 2 (c₁ C_u C_p + C_a C_b C_κ e^{-8h}) r_{j+h}`.
Hypotheses beyond those of Lemma 9.6:
* `hAp` (G): "`A` … carries the actual mixed vector to its next representative modulo
  `Ê_{ℓ,1}`": `A p̂ - κ p̂₁ ∈ A E`;
* `hu` (Lemma 10.2 test (10.x), with `test_coeff_choice`): `|u| ≤ C_u r_j`; `hH`: the first test
  with tolerance `τ r_j`;
* `hp₁` (G): bounded frames; `hκ` (G): "`e^{-h} ≪ |α₁/α|`" (absolute quotient by `E_ℓ` and both
  compact norm bounds); `ha`, `hb` (G): "the forward and inverse norms … are `O(e^h)`";
* `hr₁` (D): `r_{j+h} = e^{-h} |α₁/α| r_j` (definition of the mesh `r_j = c d |α|`). -/
theorem mixed_successor_gap_proj (A J : Matrix (Fin d) (Fin d) ℝ) (E : Submodule ℝ (Fin d → ℝ))
    (H : Matrix (Fin d) (Fin d) ℝ) (y ph ph₁ : Fin d → ℝ)
    {a b c₁ h u κ r r₁ Cu Cp Ca Cb Cκ : ℝ} (hc₁ : 0 ≤ c₁) (hr : 0 ≤ r)
    (hCa : 0 ≤ Ca) (hCb : 0 ≤ Cb)
    (ha0 : 0 ≤ a) (hb0 : 0 ≤ b) (ha : a ≤ Ca * Real.exp h) (hb : b ≤ Cb * Real.exp h)
    (hA : ∀ v : Fin d → ℝ, eucl (A *ᵥ v) ≤ a * eucl v)
    (hAinv : ∀ v : Fin d → ℝ, eucl v ≤ b * eucl (A *ᵥ v))
    (hJ : A.transpose * J * A = J)
    (hy₁ : ∀ v₁ : Fin d → ℝ, |v₁ ⬝ᵥ J *ᵥ (Real.exp h • (A *ᵥ y))| ≤ c₁ * eucl v₁)
    (hH : ∀ v ∈ E, distTo E (H *ᵥ v - (v ⬝ᵥ J *ᵥ y) • (u • ph)) ≤
      (Real.exp (-(12 * h)) * r) * eucl v)
    (hsmall : ∀ v ∈ E, eucl (A *ᵥ (H *ᵥ v)) ≤ eucl (A *ᵥ v) / 2)
    (hAp : A *ᵥ ph - κ • ph₁ ∈ E.map A.mulVecLin) (hp₁ : eucl ph₁ ≤ Cp)
    (hu : |u| ≤ Cu * r) (hκ : Real.exp (-h) ≤ Cκ * |κ|)
    (hr₁ : r₁ = Real.exp (-h) * |κ| * r) :
    ∀ v ∈ E, distTo (E.map A.mulVecLin) (A *ᵥ (v + H *ᵥ v)) ≤
      2 * (c₁ * Cu * Cp + Ca * Cb * Cκ * Real.exp (-(8 * h))) * r₁ *
        eucl (A *ᵥ (v + H *ᵥ v)) := by
  intro v hv
  have hδ : 0 ≤ Real.exp (-(12 * h)) * r := mul_nonneg (Real.exp_pos _).le hr
  have h1 := dist_transport_le A J E H y (u • ph) ha0 hb0 hc₁ hδ hA hAinv hJ hy₁ hH hsmall v hv
  refine h1.trans (mul_le_mul_of_nonneg_right ?_ (eucl_nonneg _))
  -- the main term: `dist(A(u p̂), A E) ≤ |u| |κ| ‖p̂₁‖`
  have hmain : distTo (E.map A.mulVecLin) (A *ᵥ (u • ph)) ≤ |u| * (|κ| * Cp) := by
    rw [Matrix.mulVec_smul]
    refine (distTo_smul_le _ u _).trans (mul_le_mul_of_nonneg_left ?_ (abs_nonneg u))
    have he : A *ᵥ ph = κ • ph₁ + (A *ᵥ ph - κ • ph₁) := by abel
    rw [he, distTo_add_mem _ _ hAp]
    refine (distTo_smul_le _ κ _).trans (mul_le_mul_of_nonneg_left ?_ (abs_nonneg κ))
    exact (distTo_le_eucl _ _).trans hp₁
  -- `r_j ≤ C_κ e^{2h} r_{j+h}`
  have hrr : r ≤ Cκ * Real.exp (2 * h) * r₁ := by
    rw [hr₁]
    have he : Real.exp (2 * h) * Real.exp (-h) = Real.exp h := by
      rw [← Real.exp_add]; ring_nf
    calc r = Real.exp h * (Real.exp (-h) * r) := by
          rw [← mul_assoc, ← Real.exp_add]; simp
      _ ≤ Real.exp h * (Cκ * |κ| * r) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hκ hr) (Real.exp_pos h).le
      _ = Cκ * Real.exp (2 * h) * (Real.exp (-h) * |κ| * r) := by
          rw [← he]; ring
  have hab : a * b ≤ Ca * Cb * Real.exp (2 * h) := by
    calc a * b ≤ (Ca * Real.exp h) * (Cb * Real.exp h) := mul_le_mul ha hb hb0 (by positivity)
      _ = Ca * Cb * Real.exp (2 * h) := by
          rw [show 2 * h = h + h by ring, Real.exp_add]; ring
  have hr₁0 : 0 ≤ r₁ := by rw [hr₁]; positivity
  have hfirst : Real.exp (-h) * c₁ * distTo (E.map A.mulVecLin) (A *ᵥ (u • ph)) ≤
      c₁ * Cu * Cp * r₁ := by
    have hCp : 0 ≤ Cp := le_trans (eucl_nonneg _) hp₁
    calc Real.exp (-h) * c₁ * distTo (E.map A.mulVecLin) (A *ᵥ (u • ph))
        ≤ Real.exp (-h) * c₁ * (|u| * (|κ| * Cp)) :=
          mul_le_mul_of_nonneg_left hmain (by positivity)
      _ ≤ Real.exp (-h) * c₁ * (Cu * r * (|κ| * Cp)) := by gcongr
      _ = c₁ * Cu * Cp * r₁ := by rw [hr₁]; ring
  have hsecond : a * b * (Real.exp (-(12 * h)) * r) ≤
      Ca * Cb * Cκ * Real.exp (-(8 * h)) * r₁ := by
    calc a * b * (Real.exp (-(12 * h)) * r)
        ≤ Ca * Cb * Real.exp (2 * h) * (Real.exp (-(12 * h)) * (Cκ * Real.exp (2 * h) * r₁)) :=
          mul_le_mul hab (mul_le_mul_of_nonneg_left hrr (Real.exp_pos _).le) hδ (by positivity)
      _ = Ca * Cb * Cκ * (Real.exp (2 * h) * Real.exp (-(12 * h)) * Real.exp (2 * h)) * r₁ := by
          ring
      _ = Ca * Cb * Cκ * Real.exp (-(8 * h)) * r₁ := by
          rw [← Real.exp_add, ← Real.exp_add]; ring_nf
  linarith

/-- **The successor estimate in `V` (second gap of Section 10.5, needed when `Q' ≠ 0`).** Lemma 9.6
with main vector `w ∈ Q'` alone, `A w = w`, and error `τ t_j + C_r r_j` ("In the latter quotient
the entire `H` term has norm `O(r_j)`"), with `τ = e^{-12h}`, `r_j ≤ e^{-10h} t_j` and
`t_{j+h} = e^{-h} t_j`, gives `gap(A D̃, A D̃') ≤ 2 (c₁ C_w + C_a C_b (e^{-9h} + C_r e^{-7h}))
t_{j+h}`. Hypotheses beyond Lemma 9.6: `hAw` (G): "`A w = w`" (transport fixes the labelled
kernel); `hw` (Lemma 10.2 second test): `‖w‖ ≤ C_w t_j`; `hrt` (D): "require `r_j/t_j ≤ e^{-10h}`
on late visits"; `ht₁` (D): `t_{j+h} = e^{-h} t_j`. -/
theorem mixed_successor_gap_full (A J : Matrix (Fin d) (Fin d) ℝ) (E : Submodule ℝ (Fin d → ℝ))
    (H : Matrix (Fin d) (Fin d) ℝ) (y w : Fin d → ℝ)
    {a b c₁ h r t t₁ Cw Cr Ca Cb : ℝ} (hc₁ : 0 ≤ c₁) (hr : 0 ≤ r) (ht : 0 ≤ t)
    (hCa : 0 ≤ Ca) (hCb : 0 ≤ Cb) (hCr : 0 ≤ Cr)
    (ha0 : 0 ≤ a) (hb0 : 0 ≤ b) (ha : a ≤ Ca * Real.exp h) (hb : b ≤ Cb * Real.exp h)
    (hA : ∀ v : Fin d → ℝ, eucl (A *ᵥ v) ≤ a * eucl v)
    (hAinv : ∀ v : Fin d → ℝ, eucl v ≤ b * eucl (A *ᵥ v))
    (hJ : A.transpose * J * A = J)
    (hy₁ : ∀ v₁ : Fin d → ℝ, |v₁ ⬝ᵥ J *ᵥ (Real.exp h • (A *ᵥ y))| ≤ c₁ * eucl v₁)
    (hH : ∀ v ∈ E, distTo E (H *ᵥ v - (v ⬝ᵥ J *ᵥ y) • w) ≤
      (Real.exp (-(12 * h)) * t + Cr * r) * eucl v)
    (hsmall : ∀ v ∈ E, eucl (A *ᵥ (H *ᵥ v)) ≤ eucl (A *ᵥ v) / 2)
    (hAw : A *ᵥ w = w) (hw : eucl w ≤ Cw * t) (hrt : r ≤ Real.exp (-(10 * h)) * t)
    (ht₁ : t₁ = Real.exp (-h) * t) :
    ∀ v ∈ E, distTo (E.map A.mulVecLin) (A *ᵥ (v + H *ᵥ v)) ≤
      2 * (c₁ * Cw + Ca * Cb * (Real.exp (-(9 * h)) + Cr * Real.exp (-(7 * h)))) * t₁ *
        eucl (A *ᵥ (v + H *ᵥ v)) := by
  intro v hv
  have hδ : 0 ≤ Real.exp (-(12 * h)) * t + Cr * r := by positivity
  have h1 := dist_transport_le A J E H y w ha0 hb0 hc₁ hδ hA hAinv hJ hy₁ hH hsmall v hv
  refine h1.trans (mul_le_mul_of_nonneg_right ?_ (eucl_nonneg _))
  have hab : a * b ≤ Ca * Cb * Real.exp (2 * h) := by
    calc a * b ≤ (Ca * Real.exp h) * (Cb * Real.exp h) := mul_le_mul ha hb hb0 (by positivity)
      _ = Ca * Cb * Real.exp (2 * h) := by
          rw [show 2 * h = h + h by ring, Real.exp_add]; ring
  have hfirst : Real.exp (-h) * c₁ * distTo (E.map A.mulVecLin) (A *ᵥ w) ≤ c₁ * Cw * t₁ := by
    rw [hAw]
    calc Real.exp (-h) * c₁ * distTo (E.map A.mulVecLin) w
        ≤ Real.exp (-h) * c₁ * (Cw * t) :=
          mul_le_mul_of_nonneg_left ((distTo_le_eucl _ _).trans hw) (by positivity)
      _ = c₁ * Cw * t₁ := by rw [ht₁]; ring
  have hsecond : a * b * (Real.exp (-(12 * h)) * t + Cr * r) ≤
      Ca * Cb * (Real.exp (-(9 * h)) + Cr * Real.exp (-(7 * h))) * t₁ := by
    have h2 : Real.exp (-(12 * h)) * t + Cr * r ≤
        (Real.exp (-(12 * h)) + Cr * Real.exp (-(10 * h))) * t := by
      have := mul_le_mul_of_nonneg_left hrt hCr
      nlinarith
    calc a * b * (Real.exp (-(12 * h)) * t + Cr * r)
        ≤ Ca * Cb * Real.exp (2 * h) *
          ((Real.exp (-(12 * h)) + Cr * Real.exp (-(10 * h))) * t) :=
          mul_le_mul hab h2 hδ (by positivity)
      _ = Ca * Cb * (Real.exp (2 * h) * Real.exp (-(12 * h)) +
          Cr * (Real.exp (2 * h) * Real.exp (-(10 * h)))) * t := by ring
      _ = Ca * Cb * (Real.exp (-(9 * h)) * Real.exp (-h) +
          Cr * (Real.exp (-(7 * h)) * Real.exp (-h))) * t := by
          simp only [← Real.exp_add]; ring_nf
      _ = Ca * Cb * (Real.exp (-(9 * h)) + Cr * Real.exp (-(7 * h))) * t₁ := by
          rw [ht₁]; ring
  linarith

/-- **"Matrices and rows" (Section 10.5): the description cost of the matrix.**  Lemma 9.4
(`row_packing`) for the second-row maps `L_i = e^h A_i`, with the Jacobian bound
`Jac_m(A_i|_R) ≤ K e^{(-Λ+ε)h}`, counts at most `C₁ K e^{(m - Λ + ε) h}` pairs (matrix, next row
bin).  For `ℓ > 0`: `m = D_*`, `Λ = Λ_ℓ` ("the number of matrix and next-row pairs is at most
`C e^{(D_* - Λ_ℓ + ε) h}`"); for `ℓ = 0`: `m = s + 1`, `Λ = ε = 0`, `K = 1` (`R = S + ℝ z₀` is
fixed by the transport: "There are at most `C e^{(s+1) h}` matrices").
Hypotheses: those of `row_packing` (with `ρ = ε_h` or `1`, `b = y₀` or `y'`, `R = D̃₀` or
`S + ℝ z₀`, the distance and radius assumptions "follow, since `y_i ∈ D̃_i` and all the rows are in
one bin"), and `hJacA` (G): "The same frame determinant as above at a backward block … gives
`Jac(A_i|_{D̃_i}) ≪ e^{(-Λ_ℓ+ε)h}` on good blocks" (after Remark 9.5, `gramDet_graph_le`). -/
theorem mixed_matrix_count {ι : Type*} [DecidableEq ι] (I : Finset ι) {m : ℕ}
    (A : ι → Matrix (Fin d) (Fin d) ℝ) (y : ι → Fin d → ℝ) (P : Matrix (Fin d) (Fin m) ℝ)
    (hP : P.transpose * P = 1) (b : Fin d → ℝ) {ρ a₀ C C₀ K Λ ε h : ℝ} (hρ : 0 < ρ)
    (ha₀ : 0 < a₀) (ha₀' : 2 * a₀ < 1) (hC : 0 ≤ C) (hC₀ : 0 ≤ C₀) (hK : 0 < K)
    (hdist : ∀ i ∈ I, ∀ j ∈ I, i ≠ j →
      (Real.exp h • A i, bin ρ ((Real.exp h • A i) *ᵥ y i)) ≠
        (Real.exp h • A j, bin ρ ((Real.exp h • A j) *ᵥ y j)))
    (hinv : ∀ i ∈ I, ∀ v : Fin d → ℝ,
      v ⬝ᵥ v ≤ C ^ 2 * (((Real.exp h • A i) *ᵥ v) ⬝ᵥ ((Real.exp h • A i) *ᵥ v)))
    (hyb : ∀ i ∈ I, (y i - b) ⬝ᵥ (y i - b) ≤ (C₀ * ρ) ^ 2)
    (hp : ∀ i ∈ I, ∃ w : Fin m → ℝ,
      ((Real.exp h • A i) *ᵥ (b + P *ᵥ w - y i)) ⬝ᵥ ((Real.exp h • A i) *ᵥ (b + P *ᵥ w - y i)) ≤
        (a₀ * ρ / 2) ^ 2)
    (hJacA : ∀ i ∈ I, Real.sqrt (gramDet (A i * P)) ≤ K * Real.exp ((-Λ + ε) * h))
    (hcont : ∀ i ∈ I, ∀ j ∈ I, ∀ w : Fin m → ℝ,
      ((Real.exp h • A i) *ᵥ (b + P *ᵥ w - y i)) ⬝ᵥ ((Real.exp h • A i) *ᵥ (b + P *ᵥ w - y i)) ≤
        (a₀ * ρ) ^ 2 →
      ((Real.exp h • A j) *ᵥ (b + P *ᵥ w - y j)) ⬝ᵥ ((Real.exp h • A j) *ᵥ (b + P *ᵥ w - y j)) ≤
        (a₀ * ρ) ^ 2 → Real.exp h • A i = Real.exp h • A j) :
    (I.card : ℝ) ≤ 2 ^ d * (2 * (C₀ + C * a₀) / a₀) ^ m * K * Real.exp (((m : ℝ) - Λ + ε) * h) := by
  have hJacL : ∀ i ∈ I, Real.sqrt (gramDet ((Real.exp h • A i) * P)) ≤
      K * Real.exp (((m : ℝ) - Λ + ε) * h) := by
    intro i hi
    have he : (Real.exp h • A i) * P = A i * P * (Real.exp h • (1 : Matrix (Fin m) (Fin m) ℝ)) := by
      rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]
    rw [he, gramDet_mul_right, Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin,
      Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity), ← Real.exp_natCast_mul]
    calc Real.exp (m * h) * Real.sqrt (gramDet (A i * P))
        ≤ Real.exp (m * h) * (K * Real.exp ((-Λ + ε) * h)) :=
          mul_le_mul_of_nonneg_left (hJacA i hi) (Real.exp_pos _).le
      _ = K * Real.exp (((m : ℝ) - Λ + ε) * h) := by
          rw [mul_left_comm, ← Real.exp_add]; ring_nf
  have hrp := row_packing I (fun i => Real.exp h • A i) y P hP b hρ ha₀ ha₀' hC hC₀
    (by positivity) hdist hinv hyb hp hJacL hcont
  calc (I.card : ℝ)
      ≤ 2 ^ d * (2 * (C₀ + C * a₀) / a₀) ^ m * (K * Real.exp (((m : ℝ) - Λ + ε) * h)) :=
        hrp
    _ = 2 ^ d * (2 * (C₀ + C * a₀) / a₀) ^ m * K * Real.exp (((m : ℝ) - Λ + ε) * h) := by ring

end Successor

end MixedCase

end RationalBilliards
