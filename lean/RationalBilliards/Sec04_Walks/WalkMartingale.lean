/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec04_Walks.WalkBasic

/-!
# Section 4.2: the exponential martingale inequality for the walk

For a bounded measurable `G : S → Z → ℝ` the centred sum
`M_N = ∑_{j<N} (G (s_j) (Z_j) - ∫ G (·) (Z_j) dσ)` along the walk `Z_j = walk W.T j s z` is a
martingale with differences bounded by `2 c` (`c` a bound for `|G|`).  This file proves the
exponential inequality of Azuma and Hoeffding for it, with a crude constant, and the consequence
that is used in the large deviation argument:

* `integral_exp_le_of_abs_le`: Hoeffding's lemma with a crude constant: a centred random variable
  with `|X| ≤ d` satisfies `∫ exp (t X) ≤ exp (t² d²)`.  This follows from the elementary
  inequality `exp x ≤ x + exp (x²)`.
* `WalkSetup.integral_exp_centredSum_le`: `∫ exp (t M_N) ≤ exp (4 t² c² N)`, by induction on `N`.
  The Markov property at time `N` (`WalkSetup.integral_law_splice`) writes the integral of
  `exp (t M_{N+1})` as the integral of `exp (t M_N)` times the one-step exponential moment of
  the increment given the position at time `N`, which is bounded by Hoeffding's lemma.
* `WalkSetup.setIntegral_le_of_integral_exp_le`: an exponential moment bound
  `∫ exp (t M) ≤ exp κ` controls the mean of `M` on an event `E`:
  `∫_E M ≤ P E * (κ + log (1 / P E)) / t`.  (Jensen's inequality for the conditional measure,
  proved directly from `1 + x ≤ exp x`.)
* `WalkSetup.abs_setIntegral_centredSum_le`: the two combined, for `M_N` and `-M_N`.
-/

open MeasureTheory
open scoped ENNReal

namespace RationalBilliards

/-! ### Hoeffding's lemma with a crude constant -/

/-- The elementary inequality `exp x ≤ x + exp (x ^ 2)`. -/
private lemma exp_le_add_exp_sq (x : ℝ) : Real.exp x ≤ x + Real.exp (x ^ 2) := by
  have h1 : x ^ 2 + 1 ≤ Real.exp (x ^ 2) := Real.add_one_le_exp (x ^ 2)
  rcases le_or_gt |x| 1 with hx | hx
  · have h2 := (abs_le.1 (Real.abs_exp_sub_one_sub_id_le hx)).2
    linarith
  · rcases lt_abs.1 hx with h | h
    · have h2 : Real.exp x ≤ Real.exp (x ^ 2) := Real.exp_le_exp.2 (by nlinarith)
      linarith
    · have h2 : Real.exp x ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
      nlinarith

/-- **Hoeffding's lemma** with a crude constant: a centred random variable bounded by `d` has
exponential moments `∫ exp (t X) ≤ exp (t² d²)`. -/
theorem integral_exp_le_of_abs_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {X : Ω → ℝ} (hX : Measurable X) {d : ℝ} (hd : ∀ ω, |X ω| ≤ d)
    (h0 : ∫ ω, X ω ∂μ = 0) (t : ℝ) :
    ∫ ω, Real.exp (t * X ω) ∂μ ≤ Real.exp (t ^ 2 * d ^ 2) := by
  have hXi : Integrable X μ := Integrable.of_mem_Icc (-d) d hX.aemeasurable
    (Filter.Eventually.of_forall fun ω => abs_le.1 (hd ω))
  have hsq : ∀ ω, (t * X ω) ^ 2 ≤ t ^ 2 * d ^ 2 := fun ω => by
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left (sq_le_sq' (abs_le.1 (hd ω)).1 (abs_le.1 (hd ω)).2)
      (sq_nonneg t)
  have hEm : Measurable fun ω => Real.exp ((t * X ω) ^ 2) :=
    Real.measurable_exp.comp ((hX.const_mul t).pow_const 2)
  have hEi : Integrable (fun ω => Real.exp ((t * X ω) ^ 2)) μ :=
    Integrable.of_mem_Icc 0 (Real.exp (t ^ 2 * d ^ 2)) hEm.aemeasurable
      (Filter.Eventually.of_forall fun ω => ⟨(Real.exp_pos _).le, Real.exp_le_exp.2 (hsq ω)⟩)
  calc ∫ ω, Real.exp (t * X ω) ∂μ
      ≤ ∫ ω, (t * X ω + Real.exp ((t * X ω) ^ 2)) ∂μ :=
        integral_mono_of_nonneg (Filter.Eventually.of_forall fun ω => (Real.exp_pos _).le)
          ((hXi.const_mul t).add hEi) (Filter.Eventually.of_forall fun ω => exp_le_add_exp_sq _)
    _ = ∫ ω, Real.exp ((t * X ω) ^ 2) ∂μ := by
        rw [integral_add (hXi.const_mul t) hEi, integral_const_mul, h0, mul_zero, zero_add]
    _ ≤ ∫ _ω, Real.exp (t ^ 2 * d ^ 2) ∂μ :=
        integral_mono hEi (integrable_const _) fun ω => Real.exp_le_exp.2 (hsq ω)
    _ = Real.exp (t ^ 2 * d ^ 2) := by simp

namespace WalkSetup

variable {Z S ι : Type*} [MetricSpace Z] [SecondCountableTopology Z]
  [MeasurableSpace Z] [BorelSpace Z] [TopologicalSpace S] [SecondCountableTopology S]
  [MeasurableSpace S] [BorelSpace S] (W : WalkSetup Z S ι)

/-! ### The centred sum -/

/-- the centred sum `∑_{j<N} (G (s_j) (Z_j) - ∫ G (·) (Z_j) dσ)`: a martingale with bounded
differences -/
noncomputable def centredSum (G : S → Z → ℝ) (N : ℕ) (p : (ℕ → S) × Z) : ℝ :=
  ∑ j ∈ Finset.range N,
    (G (p.1 j) (walk W.T j p.1 p.2) - ∫ s, G s (walk W.T j p.1 p.2) ∂W.σ)

@[simp]
lemma centredSum_zero (G : S → Z → ℝ) (p : (ℕ → S) × Z) : W.centredSum G 0 p = 0 := by
  simp [centredSum]

lemma centredSum_succ (G : S → Z → ℝ) (N : ℕ) (p : (ℕ → S) × Z) :
    W.centredSum G (N + 1) p = W.centredSum G N p +
      (G (p.1 N) (walk W.T N p.1 p.2) - ∫ s, G s (walk W.T N p.1 p.2) ∂W.σ) :=
  Finset.sum_range_succ _ N

/-- The centred sum of `-G` is minus the centred sum of `G`. -/
lemma centredSum_neg (G : S → Z → ℝ) (N : ℕ) (p : (ℕ → S) × Z) :
    W.centredSum (fun s z => -G s z) N p = -W.centredSum G N p := by
  unfold centredSum
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_neg]
  ring

/-- The centred sum up to time `N` depends only on the steps before time `N`. -/
lemma centredSum_splice (G : S → Z → ℝ) (N : ℕ) (p : (ℕ → S) × Z) (s' : ℕ → S) :
    W.centredSum G N (splice N p.1 s', p.2) = W.centredSum G N p := by
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' : j < N := Finset.mem_range.1 hj
  simp only [splice_apply_lt hj', walk_splice_le W.T hj'.le]

/-- The centred sum up to time `N + 1` of the spliced sequence: the centred sum up to time `N`
plus the centred increment of the first new step at the position at time `N`. -/
lemma centredSum_succ_splice (G : S → Z → ℝ) (N : ℕ) (p : (ℕ → S) × Z) (s' : ℕ → S) :
    W.centredSum G (N + 1) (splice N p.1 s', p.2) = W.centredSum G N p +
      (G (s' 0) (walk W.T N p.1 p.2) - ∫ s, G s (walk W.T N p.1 p.2) ∂W.σ) := by
  rw [centredSum_succ, centredSum_splice]
  simp only [walk_splice_le W.T le_rfl, splice_apply_ge le_rfl, Nat.sub_self]

/-- The one-step conditional mean of a jointly measurable function is measurable. -/
lemma measurable_integral_σ {G : S → Z → ℝ} (hG : Measurable fun q : S × Z => G q.1 q.2) :
    Measurable fun z => ∫ s, G s z ∂W.σ :=
  (hG.stronglyMeasurable.integral_prod_left' (μ := W.σ)).measurable

/-- The one-step conditional mean of a function bounded by `c` is bounded by `c`. -/
lemma abs_integral_σ_le {G : S → Z → ℝ} {c : ℝ} (hc : ∀ s z, |G s z| ≤ c) (z : Z) :
    |∫ s, G s z ∂W.σ| ≤ c := by
  have h := norm_integral_le_of_norm_le_const (μ := W.σ) (f := fun s => G s z) (C := c)
    (Filter.Eventually.of_forall fun s => by simpa [Real.norm_eq_abs] using hc s z)
  simpa [Real.norm_eq_abs] using h

lemma measurable_centredSum {G : S → Z → ℝ} (hG : Measurable fun q : S × Z => G q.1 q.2)
    (N : ℕ) : Measurable (W.centredSum G N) := by
  unfold centredSum
  refine Finset.measurable_sum _ fun j _ => ?_
  have h1 := hG.comp (((measurable_pi_apply j).comp measurable_fst).prodMk (W.measurable_walk j))
  have h2 := (W.measurable_integral_σ hG).comp (W.measurable_walk j)
  simp only [Function.comp_def] at h1 h2
  exact h1.sub h2

lemma abs_centredSum_le {G : S → Z → ℝ} {c : ℝ} (hc : ∀ s z, |G s z| ≤ c) (N : ℕ)
    (p : (ℕ → S) × Z) : |W.centredSum G N p| ≤ 2 * c * N := by
  unfold centredSum
  calc |∑ j ∈ Finset.range N,
        (G (p.1 j) (walk W.T j p.1 p.2) - ∫ s, G s (walk W.T j p.1 p.2) ∂W.σ)|
      ≤ ∑ j ∈ Finset.range N,
        |G (p.1 j) (walk W.T j p.1 p.2) - ∫ s, G s (walk W.T j p.1 p.2) ∂W.σ| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j ∈ Finset.range N, 2 * c := Finset.sum_le_sum fun j _ => by
        have h1 := abs_le.1 (hc (p.1 j) (walk W.T j p.1 p.2))
        have h2 := abs_le.1 (W.abs_integral_σ_le hc (walk W.T j p.1 p.2))
        exact abs_le.2 ⟨by linarith [h1.1, h2.2], by linarith [h1.2, h2.1]⟩
    _ = 2 * c * N := by simp [mul_comm]

/-- The exponential of a multiple of the centred sum is integrable, being bounded. -/
lemma integrable_exp_centredSum (ν : Measure Z) [IsProbabilityMeasure ν] {G : S → Z → ℝ}
    (hG : Measurable fun q : S × Z => G q.1 q.2) {c : ℝ} (hc : ∀ s z, |G s z| ≤ c) (t : ℝ)
    (N : ℕ) : Integrable (fun p => Real.exp (t * W.centredSum G N p)) (W.law ν) := by
  refine Integrable.of_mem_Icc 0 (Real.exp (|t| * (2 * c * N)))
    (Real.measurable_exp.comp ((W.measurable_centredSum hG N).const_mul t)).aemeasurable
    (Filter.Eventually.of_forall fun p => ⟨(Real.exp_pos _).le, Real.exp_le_exp.2 ?_⟩)
  calc t * W.centredSum G N p ≤ |t * W.centredSum G N p| := le_abs_self _
    _ = |t| * |W.centredSum G N p| := abs_mul _ _
    _ ≤ |t| * (2 * c * N) :=
        mul_le_mul_of_nonneg_left (W.abs_centredSum_le hc N p) (abs_nonneg t)

/-! ### The exponential martingale inequality -/

/-- The one-step exponential moment of the centred increment at the position `z`. -/
private lemma integral_exp_increment_le {G : S → Z → ℝ}
    (hG : Measurable fun q : S × Z => G q.1 q.2) {c : ℝ} (hc : ∀ s z, |G s z| ≤ c) (t : ℝ)
    (z : Z) :
    ∫ s', Real.exp (t * (G (s' 0) z - ∫ s, G s z ∂W.σ)) ∂W.seqMeasure ≤
      Real.exp (4 * t ^ 2 * c ^ 2) := by
  have hGz : Measurable fun s => G s z := hG.comp (measurable_id.prodMk measurable_const)
  have hX : Measurable fun s => G s z - ∫ s, G s z ∂W.σ := hGz.sub measurable_const
  have hGi : Integrable (fun s => G s z) W.σ := Integrable.of_mem_Icc (-c) c hGz.aemeasurable
    (Filter.Eventually.of_forall fun s => abs_le.1 (hc s z))
  have hd : ∀ s, |G s z - ∫ s, G s z ∂W.σ| ≤ 2 * c := fun s => by
    have h1 := abs_le.1 (hc s z)
    have h2 := abs_le.1 (W.abs_integral_σ_le hc z)
    exact abs_le.2 ⟨by linarith [h1.1, h2.2], by linarith [h1.2, h2.1]⟩
  have h0 : ∫ s, (G s z - ∫ s, G s z ∂W.σ) ∂W.σ = 0 := by
    rw [integral_sub hGi (integrable_const _)]
    simp
  have hmap : W.seqMeasure.map (fun s' : ℕ → S => s' 0) = W.σ :=
    Measure.infinitePi_map_eval (fun _ : ℕ => W.σ) 0
  have hF : Measurable fun s => Real.exp (t * (G s z - ∫ s, G s z ∂W.σ)) :=
    Real.measurable_exp.comp (hX.const_mul t)
  calc ∫ s', Real.exp (t * (G (s' 0) z - ∫ s, G s z ∂W.σ)) ∂W.seqMeasure
      = ∫ s₁, Real.exp (t * (G s₁ z - ∫ s, G s z ∂W.σ))
          ∂(W.seqMeasure.map (fun s' : ℕ → S => s' 0)) :=
        (integral_map (φ := fun s' : ℕ → S => s' 0) (measurable_pi_apply 0).aemeasurable
          hF.aestronglyMeasurable).symm
    _ = ∫ s₁, Real.exp (t * (G s₁ z - ∫ s, G s z ∂W.σ)) ∂W.σ := by rw [hmap]
    _ ≤ Real.exp (t ^ 2 * (2 * c) ^ 2) := integral_exp_le_of_abs_le W.σ hX hd h0 t
    _ = Real.exp (4 * t ^ 2 * c ^ 2) := by
        congr 1
        ring

/-- **Exponential martingale inequality** (Azuma–Hoeffding, with a crude constant). -/
theorem integral_exp_centredSum_le (ν : Measure Z) [IsProbabilityMeasure ν] {G : S → Z → ℝ}
    (hG : Measurable fun q : S × Z => G q.1 q.2) {c : ℝ} (hc : ∀ s z, |G s z| ≤ c) (t : ℝ)
    (N : ℕ) :
    ∫ p, Real.exp (t * W.centredSum G N p) ∂(W.law ν) ≤ Real.exp (4 * t ^ 2 * c ^ 2 * N) := by
  induction N with
  | zero => simp
  | succ N ih =>
    have hinner : ∀ p : (ℕ → S) × Z,
        ∫ s', Real.exp (t * W.centredSum G (N + 1) (splice N p.1 s', p.2)) ∂W.seqMeasure ≤
          Real.exp (t * W.centredSum G N p) * Real.exp (4 * t ^ 2 * c ^ 2) := by
      intro p
      have h1 : ∀ s' : ℕ → S,
          Real.exp (t * W.centredSum G (N + 1) (splice N p.1 s', p.2)) =
            Real.exp (t * W.centredSum G N p) *
              Real.exp (t * (G (s' 0) (walk W.T N p.1 p.2) -
                ∫ s, G s (walk W.T N p.1 p.2) ∂W.σ)) := fun s' => by
        rw [centredSum_succ_splice, mul_add, Real.exp_add]
      simp only [h1]
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left (W.integral_exp_increment_le hG hc t _) (Real.exp_pos _).le
    calc ∫ p, Real.exp (t * W.centredSum G (N + 1) p) ∂(W.law ν)
        = ∫ p, (∫ s', Real.exp (t * W.centredSum G (N + 1) (splice N p.1 s', p.2))
            ∂W.seqMeasure) ∂(W.law ν) :=
          W.integral_law_splice ν N (W.integrable_exp_centredSum ν hG hc t (N + 1))
      _ ≤ ∫ p, Real.exp (t * W.centredSum G N p) * Real.exp (4 * t ^ 2 * c ^ 2) ∂(W.law ν) :=
          integral_mono_of_nonneg
            (Filter.Eventually.of_forall fun p => integral_nonneg fun _ => (Real.exp_pos _).le)
            ((W.integrable_exp_centredSum ν hG hc t N).mul_const _)
            (Filter.Eventually.of_forall hinner)
      _ = (∫ p, Real.exp (t * W.centredSum G N p) ∂(W.law ν)) * Real.exp (4 * t ^ 2 * c ^ 2) :=
          integral_mul_const _ _
      _ ≤ Real.exp (4 * t ^ 2 * c ^ 2 * N) * Real.exp (4 * t ^ 2 * c ^ 2) :=
          mul_le_mul_of_nonneg_right ih (Real.exp_pos _).le
      _ = Real.exp (4 * t ^ 2 * c ^ 2 * (N + 1 : ℕ)) := by
          rw [← Real.exp_add]
          congr 1
          push_cast
          ring

/-! ### From an exponential moment to the mean on an event -/

-- the proof does not use measurability of `E`; the hypothesis is kept for the callers
set_option linter.unusedVariables false in
/-- a general consequence of an exponential moment bound: the mean on an event -/
theorem setIntegral_le_of_integral_exp_le {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {M : Ω → ℝ} (hM : Measurable M) {b : ℝ} (hb : ∀ ω, |M ω| ≤ b)
    {t κ : ℝ} (ht : 0 < t) (h : ∫ ω, Real.exp (t * M ω) ∂P ≤ Real.exp κ)
    {E : Set Ω} (hE : MeasurableSet E) (hpos : 0 < P.real E) :
    ∫ ω in E, M ω ∂P ≤ P.real E * ((κ + Real.log (1 / P.real E)) / t) := by
  have hMi : Integrable M P := Integrable.of_mem_Icc (-b) b hM.aemeasurable
    (Filter.Eventually.of_forall fun ω => abs_le.1 (hb ω))
  have hEi : Integrable (fun ω => Real.exp (t * M ω)) P :=
    Integrable.of_mem_Icc 0 (Real.exp (t * b))
      (Real.measurable_exp.comp (hM.const_mul t)).aemeasurable
      (Filter.Eventually.of_forall fun ω => ⟨(Real.exp_pos _).le,
        Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (le_of_abs_le (hb ω)) ht.le)⟩)
  -- `y` is `t` times the conditional mean of `M` on `E`
  obtain ⟨y, hy⟩ : ∃ y : ℝ, y * P.real E = t * ∫ ω in E, M ω ∂P :=
    ⟨t * (∫ ω in E, M ω ∂P) / P.real E, div_mul_cancel₀ _ hpos.ne'⟩
  -- Jensen's inequality, from `1 + x ≤ exp x` at `x = t M - y`
  have hpt : ∀ ω, Real.exp y * (1 + (t * M ω - y)) ≤ Real.exp (t * M ω) := fun ω => by
    calc Real.exp y * (1 + (t * M ω - y)) ≤ Real.exp y * Real.exp (t * M ω - y) :=
          mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (t * M ω - y)])
            (Real.exp_pos _).le
      _ = Real.exp (t * M ω) := by
          rw [← Real.exp_add]
          congr 1
          ring
  have hlin : Integrable (fun ω => Real.exp y * (1 + (t * M ω - y))) (P.restrict E) :=
    (((integrable_const (1 : ℝ)).add
      ((hMi.const_mul t).sub (integrable_const y))).const_mul _).restrict
  have hval : ∫ ω in E, Real.exp y * (1 + (t * M ω - y)) ∂P = Real.exp y * P.real E := by
    rw [integral_const_mul, integral_add (f := fun _ => (1 : ℝ)) (g := fun ω => t * M ω - y)
      (integrable_const _) ((hMi.restrict.const_mul t).sub (integrable_const y)),
      integral_sub (f := fun ω => t * M ω) (g := fun _ => y) (hMi.restrict.const_mul t)
      (integrable_const y), integral_const_mul, setIntegral_const, setIntegral_const, ← hy]
    simp only [smul_eq_mul, mul_one]
    ring
  have hlow : Real.exp y * P.real E ≤ Real.exp κ :=
    calc Real.exp y * P.real E = ∫ ω in E, Real.exp y * (1 + (t * M ω - y)) ∂P := hval.symm
      _ ≤ ∫ ω in E, Real.exp (t * M ω) ∂P := integral_mono hlin hEi.restrict hpt
      _ ≤ ∫ ω, Real.exp (t * M ω) ∂P :=
          setIntegral_le_integral hEi (Filter.Eventually.of_forall fun ω => (Real.exp_pos _).le)
      _ ≤ Real.exp κ := h
  have hlog : y + Real.log (P.real E) ≤ κ := by
    have h1 := Real.log_le_log (mul_pos (Real.exp_pos y) hpos) hlow
    rwa [Real.log_mul (Real.exp_pos y).ne' hpos.ne', Real.log_exp, Real.log_exp] at h1
  have hyle : y ≤ κ + Real.log (1 / P.real E) := by
    rw [one_div, Real.log_inv]
    linarith
  have hEq : ∫ ω in E, M ω ∂P = P.real E * (y / t) := by
    field_simp
    linarith [hy]
  rw [hEq]
  exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hyle ht.le) hpos.le

/-- the mean of the centred sum on an event of not too small probability -/
theorem abs_setIntegral_centredSum_le (ν : Measure Z) [IsProbabilityMeasure ν] {G : S → Z → ℝ}
    (hG : Measurable fun q : S × Z => G q.1 q.2) {c : ℝ} (hc : ∀ s z, |G s z| ≤ c) {t : ℝ}
    (ht : 0 < t) (N : ℕ) {E : Set ((ℕ → S) × Z)} (hE : MeasurableSet E)
    (hpos : 0 < (W.law ν).real E) :
    |∫ p in E, W.centredSum G N p ∂(W.law ν)| ≤
      (W.law ν).real E * (4 * t * c ^ 2 * N + Real.log (1 / (W.law ν).real E) / t) := by
  have hG' : Measurable fun q : S × Z => -G q.1 q.2 := hG.neg
  have hc' : ∀ s z, |(-G s z)| ≤ c := fun s z => by
    rw [abs_neg]
    exact hc s z
  have hup := setIntegral_le_of_integral_exp_le (W.law ν) (W.measurable_centredSum hG N)
    (W.abs_centredSum_le hc N) ht (W.integral_exp_centredSum_le ν hG hc t N) hE hpos
  have hlow := setIntegral_le_of_integral_exp_le (W.law ν) (W.measurable_centredSum hG' N)
    (W.abs_centredSum_le hc' N) ht (W.integral_exp_centredSum_le ν hG' hc' t N) hE hpos
  simp only [centredSum_neg, integral_neg] at hlow
  have hkey : (4 * t ^ 2 * c ^ 2 * N + Real.log (1 / (W.law ν).real E)) / t =
      4 * t * c ^ 2 * N + Real.log (1 / (W.law ν).real E) / t := by
    field_simp
  rw [hkey] at hup hlow
  exact abs_le.2 ⟨by linarith, hup⟩

end WalkSetup

end RationalBilliards
