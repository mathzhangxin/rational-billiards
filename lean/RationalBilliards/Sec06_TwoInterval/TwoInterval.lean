/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Basic.HyperplaneVolumes
import RationalBilliards.Sec05_Flags.FlagRates
import RationalBilliards.Basic.Compound
import RationalBilliards.Sec04_Walks.GrowthShear

/-!
# Proposition 6.1: the two-interval estimate, integrated bound for a tested pencil

Let `z` be a `k`-plane with law `ν` over `x = π z`, where `ν` is a `U`-invariant lift of
`ρ_J = (a_{-J})_* ρ₀`, and let `W(s) = v + s w` be a pencil of covectors of the plane, chosen
measurably (`Θ z = (v, w)`, normalised by `‖v‖ + ‖w‖ = 1`).  With `R = L m ≤ J`, the squared
norm of the `(k-1)`-vector dual to `W(s)` transported by `a_R u_s` is
`hypVolSq (A (a_R u_s, x) * frame z) (v + s w)`.  The main theorem `two_interval_tested` says
that the set of `(z, s)`, `s` uniform in `[-1, 1]`, where it is smaller than
`e^{2 (Λ_l R - D_loss m)}` has probability at most `C e^{-c m}`.

The proof follows the paper.

* **Randomisation** (`randomise`): write `s = b + e^{-2m} t` with `b` uniform in `[-2, 2]` and `t`
  uniform in `[-1, 1]`, independent; the law of `s` dominates half the uniform law on `[-1, 1]`.
  Then `a_R u_s = (a_N u_t) (a_m u_b)` with `N = R - m` (`aSL_uSL_split`).
* **First interval** (`first_two_intervals`): the `k`-volume of `Y = A (a_m u_b, x) * frame z`
  is at least `e^{2 m (Λ_k - ε)}` (backward volume bound, `vol_event`), the operator norm of
  `A (a_m u_b, x)` is at most `e^{m (λ_1 + ε)}` (`norm_fibre`), so the `(k-1)`-vector dual to
  `φ_b = v + b w` has norm at least `e^{m (Λ_k - λ_1 - 2ε)} ‖φ_b‖`; and `‖φ_b‖ ≥ e^{-εm}` outside a
  short interval of parameters `b` (`small_event`, from `pencil_small_set`).
* **Second interval** (`second_event`): the hyperplane `φ_b^⊥` of the plane `Y` is a point `ζ`
  of the bundle of `l`-planes over `a_m u_b x`, whose law is admissible; by the growth lemma with
  a single shear its volume grows by `e^{N (Λ_l - ε)}` under `a_N u_t`.  Instead of selecting
  measurably a coordinate `i` with `φ_b i ≠ 0`, we ask for the growth of the planes spanned by
  the frames `hypFrame φ_b i` for all `i : Fin k` (a union bound over `k` events).
* **The difference** (`third_interval`): `φ_s - φ_b = e^{-2m} t w` and the norm of
  `∧^l A (a_R u_s, x)` is at most `e^{R (Λ_l + ε)}` (`norm_fibre` again).
* **Conclusion**: `pointwise_bound` (deterministic, from `final_real`), `tested_core` (the union
  bound over the exceptional events) and the choice of the constants in `two_interval_tested`.

The events for the exterior norms are not known to be measurable, which is a problem for
Fubini's theorem.  We use the measurable surrogate `sumSq l M`, the sum of the squares of the
`l × l` minors of `M`, which is comparable with `extNormSq l M`.
-/

open MeasureTheory
open scoped ENNReal MatrixGroups

namespace RationalBilliards

/-! ### Generic measure theory -/

section Generic

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

private lemma measure_le_ofReal_of_real_le {μ : Measure X} [IsFiniteMeasure μ] {S : Set X}
    {r : ℝ} (h : μ.real S ≤ r) : μ S ≤ ENNReal.ofReal r := by
  rw [← ofReal_measureReal (measure_ne_top _ _)]
  exact ENNReal.ofReal_le_ofReal h

/-- a bound for all the fibres over the first factor gives a bound for the product measure -/
private lemma prod_real_le_left (μ : Measure X) (ν : Measure Y) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {S : Set (X × Y)} (hS : MeasurableSet S) {r : ℝ}
    (h : ∀ x, ν.real {y | (x, y) ∈ S} ≤ r) : (μ.prod ν).real S ≤ r := by
  have hr : 0 ≤ r := by
    obtain ⟨x⟩ := nonempty_of_isProbabilityMeasure μ
    exact measureReal_nonneg.trans (h x)
  rw [measureReal_def]
  refine ENNReal.toReal_le_of_le_ofReal hr ?_
  rw [Measure.prod_apply hS]
  calc ∫⁻ x, ν (Prod.mk x ⁻¹' S) ∂μ ≤ ∫⁻ _, ENNReal.ofReal r ∂μ :=
        lintegral_mono fun x => measure_le_ofReal_of_real_le (h x)
    _ = ENNReal.ofReal r := by simp

/-- a bound for all the fibres over the second factor gives a bound for the product measure -/
private lemma prod_real_le_right (μ : Measure X) (ν : Measure Y) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {S : Set (X × Y)} (hS : MeasurableSet S) {r : ℝ}
    (h : ∀ y, μ.real {x | (x, y) ∈ S} ≤ r) : (μ.prod ν).real S ≤ r := by
  have hr : 0 ≤ r := by
    obtain ⟨y⟩ := nonempty_of_isProbabilityMeasure ν
    exact measureReal_nonneg.trans (h y)
  rw [measureReal_def]
  refine ENNReal.toReal_le_of_le_ofReal hr ?_
  rw [Measure.prod_apply_symm hS]
  calc ∫⁻ y, μ ((fun x => (x, y)) ⁻¹' S) ∂ν ≤ ∫⁻ _, ENNReal.ofReal r ∂ν :=
        lintegral_mono fun y => measure_le_ofReal_of_real_le (h y)
    _ = ENNReal.ofReal r := by simp

end Generic

/-! ### Randomisation of the shear -/

private lemma ae_unifShear_mem : ∀ᵐ a ∂unifShear, a ∈ Set.Icc (-1 : ℝ) 1 :=
  Measure.ae_smul_measure (ae_restrict_mem measurableSet_Icc) _

private lemma two_inv_eq' : (2 : ℝ≥0∞)⁻¹ = 2 * (4 : ℝ≥0∞)⁻¹ := by
  have h4 : (4 : ℝ≥0∞) = 2 * 2 := by norm_num
  rw [h4, ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)), ← mul_assoc,
    ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]

/-- the uniform law on `[-1, 1]` is dominated by twice any translate by `|r| ≤ 1` of the uniform
law on `[-2, 2]` -/
private lemma unifShear_le_unifStep_add {E : Set ℝ} (hE : MeasurableSet E) {r : ℝ}
    (hr : |r| ≤ 1) : unifShear E ≤ 2 * unifStep {b | b + r ∈ E} := by
  have hE' : MeasurableSet {b : ℝ | b + r ∈ E} := (measurable_id.add_const r) hE
  obtain ⟨hr1, hr2⟩ := abs_le.1 hr
  have hsub : (fun b : ℝ => b + r) ⁻¹' (E ∩ Set.Icc (-1 : ℝ) 1) ⊆
      {b : ℝ | b + r ∈ E} ∩ Set.Icc (-2 : ℝ) 2 := by
    rintro b ⟨hb1, hb2, hb3⟩
    exact ⟨hb1, by linarith, by linarith⟩
  calc unifShear E = 2 * ((4 : ℝ≥0∞)⁻¹ * volume (E ∩ Set.Icc (-1 : ℝ) 1)) := by
        rw [unifShear, smul_apply, Measure.restrict_apply hE, smul_eq_mul, two_inv_eq', mul_assoc]
    _ = 2 * ((4 : ℝ≥0∞)⁻¹ * volume ((fun b : ℝ => b + r) ⁻¹' (E ∩ Set.Icc (-1 : ℝ) 1))) := by
        rw [measure_preimage_add_right]
    _ ≤ 2 * ((4 : ℝ≥0∞)⁻¹ * volume ({b : ℝ | b + r ∈ E} ∩ Set.Icc (-2 : ℝ) 2)) := by
        gcongr
    _ = 2 * unifStep {b | b + r ∈ E} := by
        rw [unifStep, smul_apply, Measure.restrict_apply hE', smul_eq_mul]

/-- **randomisation**: a uniform shear `s ∈ [-1, 1]` is dominated by twice the law of
`b + η t`, `b` uniform in `[-2, 2]`, `t` uniform in `[-1, 1]` (jointly with an independent
point), for `|η| ≤ 1` -/
private lemma randomise {Z : Type*} [MeasurableSpace Z] (ν : Measure Z) [IsProbabilityMeasure ν]
    {B : Set (Z × ℝ)} (hB : MeasurableSet B) {η : ℝ} (hη : |η| ≤ 1) :
    (ν.prod unifShear) B ≤
      2 * (unifShear.prod (ν.prod unifStep)) {p | (p.2.1, p.2.2 + η * p.1) ∈ B} := by
  have hmap : Measurable fun p : ℝ × (Z × ℝ) => (p.2.1, p.2.2 + η * p.1) :=
    (measurable_fst.comp measurable_snd).prodMk
      ((measurable_snd.comp measurable_snd).add (measurable_fst.const_mul η))
  have hB' : MeasurableSet {p : ℝ × (Z × ℝ) | (p.2.1, p.2.2 + η * p.1) ∈ B} := hmap hB
  rw [Measure.prod_apply hB']
  have key : ∀ᵐ t ∂unifShear, (2 : ℝ≥0∞)⁻¹ * (ν.prod unifShear) B ≤
      (ν.prod unifStep) (Prod.mk t ⁻¹' {p : ℝ × (Z × ℝ) | (p.2.1, p.2.2 + η * p.1) ∈ B}) := by
    filter_upwards [ae_unifShear_mem] with t ht
    have ht' : |η * t| ≤ 1 := by
      rw [abs_mul]
      calc |η| * |t| ≤ 1 * 1 :=
            mul_le_mul hη (abs_le.2 ht) (abs_nonneg _) zero_le_one
        _ = 1 := one_mul 1
    have hBt : MeasurableSet
        (Prod.mk t ⁻¹' {p : ℝ × (Z × ℝ) | (p.2.1, p.2.2 + η * p.1) ∈ B}) :=
      measurable_prodMk_left hB'
    rw [Measure.prod_apply hBt, Measure.prod_apply hB,
      ← lintegral_const_mul' _ _ (by norm_num)]
    refine lintegral_mono fun z => ?_
    have h := unifShear_le_unifStep_add (measurable_prodMk_left (x := z) hB) ht'
    calc (2 : ℝ≥0∞)⁻¹ * unifShear (Prod.mk z ⁻¹' B)
        ≤ (2 : ℝ≥0∞)⁻¹ * (2 * unifStep {b | b + η * t ∈ Prod.mk z ⁻¹' B}) := by gcongr
      _ = unifStep {b | b + η * t ∈ Prod.mk z ⁻¹' B} := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul]
      _ = _ := rfl
  calc (ν.prod unifShear) B
      = 2 * ∫⁻ _, (2 : ℝ≥0∞)⁻¹ * (ν.prod unifShear) B ∂unifShear := by
        rw [lintegral_const, measure_univ, mul_one, ← mul_assoc,
          ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]
    _ ≤ _ := by
        gcongr 2 * ?_
        exact lintegral_mono_ae key

/-! ### Linear algebra and measurability -/

section LinearAlgebra

variable {d k l : ℕ}

private lemma norm_sq_le_dotProduct (φ : Fin k → ℝ) : ‖φ‖ ^ 2 ≤ φ ⬝ᵥ φ := by
  have h0 : 0 ≤ φ ⬝ᵥ φ := Finset.sum_nonneg fun i _ => mul_self_nonneg (φ i)
  have h : ‖φ‖ ≤ Real.sqrt (φ ⬝ᵥ φ) := by
    rw [pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)]
    intro i
    rw [Real.norm_eq_abs]
    refine Real.abs_le_sqrt ?_
    rw [sq]
    exact Finset.single_le_sum (f := fun j => φ j * φ j) (fun j _ => mul_self_nonneg (φ j))
      (Finset.mem_univ i)
  calc ‖φ‖ ^ 2 ≤ Real.sqrt (φ ⬝ᵥ φ) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h 2
    _ = φ ⬝ᵥ φ := Real.sq_sqrt h0

private lemma dotProduct_le_card_mul (w : Fin k → ℝ) : w ⬝ᵥ w ≤ k * ‖w‖ ^ 2 := by
  calc w ⬝ᵥ w ≤ ∑ _i : Fin k, ‖w‖ ^ 2 := by
        refine Finset.sum_le_sum fun i _ => ?_
        have h := norm_le_pi_norm w i
        rw [Real.norm_eq_abs] at h
        calc w i * w i = |w i| ^ 2 := by rw [sq_abs, sq]
          _ ≤ ‖w‖ ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h 2
    _ = k * ‖w‖ ^ 2 := by simp

/-- the sum of the squares of the `q × q` minors: a measurable surrogate of `extNormSq q` -/
private def sumSq (q : ℕ) (M : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  ∑ S', ∑ S, compound q M S' S ^ 2

private lemma extNormSq_le_sumSq (q : ℕ) (M : Matrix (Fin d) (Fin d) ℝ) :
    extNormSq q M ≤ sumSq q M :=
  extNormSq_le_sum_compound_sq M

private lemma sumSq_le (q : ℕ) (M : Matrix (Fin d) (Fin d) ℝ) :
    sumSq q M ≤ (d.choose q : ℝ) ^ 2 * extNormSq q M := by
  calc sumSq q M ≤ ∑ _S' : {S : Finset (Fin d) // S.card = q},
        ∑ _S : {S : Finset (Fin d) // S.card = q}, extNormSq q M :=
        Finset.sum_le_sum fun S' _ => Finset.sum_le_sum fun S _ =>
          compound_sq_le_extNormSq M S' S
    _ = (d.choose q : ℝ) ^ 2 * extNormSq q M := by
        simp only [Finset.sum_const, Finset.card_univ, card_subsets, nsmul_eq_mul]
        ring

private lemma measurable_sumSq (q : ℕ) :
    Measurable (sumSq q : Matrix (Fin d) (Fin d) ℝ → ℝ) := by
  have h : Continuous (sumSq q : Matrix (Fin d) (Fin d) ℝ → ℝ) := by
    unfold sumSq
    refine continuous_finsetSum _ fun S' _ => continuous_finsetSum _ fun S _ => ?_
    exact ((continuous_id.matrix_submatrix _ _).matrix_det).pow 2
  exact h.measurable

private lemma measurable_hypVolSq :
    Measurable fun p : Matrix (Fin d) (Fin k) ℝ × (Fin k → ℝ) => hypVolSq p.1 p.2 := by
  have h : Continuous fun p : Matrix (Fin d) (Fin k) ℝ × (Fin k → ℝ) => hypVolSq p.1 p.2 := by
    unfold hypVolSq
    exact continuous_snd.dotProduct
      (((continuous_fst.matrix_transpose.matrix_mul continuous_fst).matrix_adjugate).matrix_mulVec
        continuous_snd)
  exact h.measurable

private lemma measurable_hypFrame (hkl : l + 1 = k) (i : Fin k) :
    Measurable fun φ : Fin k → ℝ => hypFrame hkl φ i := by
  refine Measurable.of_eval_matrix _ fun p q => ?_
  have h2 : Measurable fun φ : Fin k → ℝ =>
      if p = i then φ (Fin.cast hkl ((Fin.cast hkl.symm i).succAbove q)) / φ i else 0 := by
    by_cases hp : p = i
    · simp only [hp, ite_true]
      exact (measurable_pi_apply _).div (measurable_pi_apply _)
    · simp only [hp, ite_false]
      exact measurable_const
  exact measurable_const.sub h2

/-- `a_{m+N} u_{b + e^{-2m} t} = (a_N u_t) (a_m u_b)` -/
private lemma aSL_uSL_split (m N b t : ℝ) :
    SL2.aSL (m + N) * SL2.uSL (b + Real.exp (-(2 * m)) * t) =
      (SL2.aSL N * SL2.uSL t) * (SL2.aSL m * SL2.uSL b) := by
  rw [mul_assoc (SL2.aSL N), ← mul_assoc (SL2.uSL t), SL2.uSL_mul_aSL, mul_assoc (SL2.aSL m),
    SL2.uSL_mul, ← mul_assoc, SL2.aSL_mul, add_comm N, add_comm b, neg_mul]

private lemma final_real {hs hb hw K₁ K₂ e₀ e₁ e₂ : ℝ} (hK₁ : 0 < K₁) (hK₂ : 0 ≤ K₂)
    (hsub : Real.sqrt hb ≤ Real.sqrt hs + Real.sqrt hw)
    (h1 : Real.exp (2 * e₁) ≤ K₁ * hb) (h2 : hw ≤ K₂ * Real.exp (2 * e₂)) (he₂ : e₂ ≤ e₀)
    (hbig : Real.sqrt K₁ * (1 + Real.sqrt K₂) * Real.exp e₀ ≤ Real.exp e₁) :
    Real.exp (2 * e₀) ≤ hs := by
  have hexp : ∀ e : ℝ, Real.exp (2 * e) = Real.exp e ^ 2 := fun e => by
    rw [sq, ← Real.exp_add, two_mul]
  have hsK : 0 < Real.sqrt K₁ := Real.sqrt_pos.2 hK₁
  have a1 : Real.exp e₁ ≤ Real.sqrt K₁ * Real.sqrt hb := by
    rw [← Real.sqrt_mul hK₁.le]
    refine Real.le_sqrt_of_sq_le ?_
    rw [← hexp]
    exact h1
  have a2 : Real.sqrt hw ≤ Real.sqrt K₂ * Real.exp e₀ := by
    calc Real.sqrt hw ≤ Real.sqrt (K₂ * Real.exp (2 * e₂)) := Real.sqrt_le_sqrt h2
      _ = Real.sqrt K₂ * Real.exp e₂ := by
          rw [Real.sqrt_mul hK₂, hexp, Real.sqrt_sq (Real.exp_pos _).le]
      _ ≤ Real.sqrt K₂ * Real.exp e₀ :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 he₂) (Real.sqrt_nonneg _)
  have a3 : Real.sqrt K₁ * Real.exp e₀ ≤ Real.sqrt K₁ * Real.sqrt hs := by
    have h := mul_le_mul_of_nonneg_left (hsub.trans (add_le_add_right a2 _)) hsK.le
    nlinarith
  have a4 : Real.exp e₀ ≤ Real.sqrt hs := le_of_mul_le_mul_left a3 hsK
  rw [hexp]
  exact (Real.le_sqrt' (Real.exp_pos _)).1 a4

end LinearAlgebra

/-! ### The pointwise estimates -/

section Pointwise

variable {Ω Zk Zl ι : Type*} [MetricSpace Ω] [MeasurableSpace Ω] [BorelSpace Ω]
  [MulAction SL(2, ℝ) Ω] [MetricSpace Zk] [SecondCountableTopology Zk] [MeasurableSpace Zk]
  [BorelSpace Zk] [MulAction SL(2, ℝ) Zk] [MetricSpace Zl] [SecondCountableTopology Zl]
  [MeasurableSpace Zl] [BorelSpace Zl] [MulAction SL(2, ℝ) Zl] {d k l : ℕ}
  (Bk : PlaneBundle Ω Zk ι d k) (Bl : PlaneBundle Ω Zl ι d l)

private lemma aSL_neg_eq_inv (n : ℕ) : SL2.aSL (-(n : ℝ)) = (SL2.aSL n)⁻¹ :=
  eq_inv_of_mul_eq_one_left (SL2.aSL_neg_mul_aSL _)

/-- the exterior norm of `A (a_n u_s, x)` in terms of the measurable surrogate of the backward
transport -/
private lemma extNormSq_le_of_sumSq (q n : ℕ) {s thr : ℝ} (hs : |s| ≤ 4) (x : Ω)
    (h : sumSq q (Bk.A (SL2.aSL (-(n : ℝ))) (SL2.aSL n • SL2.uSL s • x)) ≤ thr) :
    extNormSq q (Bk.A (SL2.aSL n * SL2.uSL s) x) ≤ thr * max Bk.Cu 1 := by
  have e : extNormSq q (Bk.A (SL2.aSL n) (SL2.uSL s • x)) =
      extNormSq q (Bk.A (SL2.aSL (-(n : ℝ))) (SL2.aSL n • SL2.uSL s • x)) := by
    rw [aSL_neg_eq_inv, extNormSq_cocycle_inv Bk.A_mul Bk.A_one Bk.J_orth Bk.A_symp]
  have h1 : extNormSq q (Bk.A (SL2.aSL n) (SL2.uSL s • x)) ≤ thr := by
    rw [e]
    exact (extNormSq_le_sumSq _ _).trans h
  rw [Bk.A_mul]
  calc extNormSq q (Bk.A (SL2.aSL n) (SL2.uSL s • x) * Bk.A (SL2.uSL s) x)
      ≤ extNormSq q (Bk.A (SL2.aSL n) (SL2.uSL s • x)) * extNormSq q (Bk.A (SL2.uSL s) x) :=
        extNormSq_mul_le _ _
    _ ≤ thr * max Bk.Cu 1 :=
        mul_le_mul h1 ((Bk.A_bdd_u q s hs x).trans (le_max_left _ _)) (extNormSq_nonneg _)
          ((extNormSq_nonneg _).trans h1)

/-- **first and second intervals**: on the good event, a lower bound for the `(k-1)`-vector dual
to `φ` (in the paper `φ = φ_b = v + b w`) transported by `(a_N u_t) (a_m u_b)` -/
private lemma first_two_intervals (hkl : l + 1 = k) (hA : Bl.A = Bk.A)
    (z : Zk) (horth : (Bk.frame z).transpose * Bk.frame z = 1) (φ : Fin k → ℝ)
    (m N : ℕ) {b t ε Λk Λl lam1 : ℝ} (hb : b ∈ Set.Icc (-2 : ℝ) 2)
    (h1 : |Bk.c (SL2.aSL (-(m : ℝ))) (SL2.aSL m • SL2.uSL b • z) + m * Λk| ≤ ε * m)
    (h2 : sumSq 1 (Bk.A (SL2.aSL (-(m : ℝ))) (SL2.aSL m • SL2.uSL b • Bk.π z)) ≤
      (d.choose 1 : ℝ) ^ 2 * Real.exp (2 * (m * (lam1 + ε))))
    (h3 : Real.exp (-(ε * m)) < ‖φ‖)
    (h4 : ∀ i : Fin k, |Bl.c (SL2.aSL N * SL2.uSL t)
      (Bl.ofFrame (SL2.aSL m • SL2.uSL b • Bk.π z)
        (Bk.A (SL2.aSL m * SL2.uSL b) (Bk.π z) * Bk.frame z * hypFrame hkl φ i)) - N * Λl| ≤
      ε * N) :
    Real.exp (2 * (m * (Λk - lam1 - 3 * ε) + N * (Λl - ε))) ≤
      (d.choose 1 : ℝ) ^ 2 * max Bk.Cu 1 * Real.exp (2 * Bk.Cc) *
        hypVolSq (Bk.A ((SL2.aSL N * SL2.uSL t) * (SL2.aSL m * SL2.uSL b)) (Bk.π z) *
          Bk.frame z) φ := by
  have hk : 0 < k := by omega
  have hb4 : |b| ≤ 4 := abs_le.2 ⟨by linarith [hb.1], by linarith [hb.2]⟩
  have hop := extNormSq_le_of_sumSq Bk 1 m hb4 (Bk.π z) h2
  have hc : Bk.c (SL2.aSL m * SL2.uSL b) z =
      logJac (Bk.A (SL2.aSL m * SL2.uSL b) (Bk.π z)) (Bk.frame z) := Bk.c_eq _ _
  obtain ⟨x, hx⟩ : ∃ x, x = Bk.π z := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P, P = Bk.frame z := ⟨_, rfl⟩
  obtain ⟨T₁, hT₁⟩ : ∃ T₁, T₁ = Bk.A (SL2.aSL m * SL2.uSL b) x := ⟨_, rfl⟩
  obtain ⟨T₂, hT₂⟩ : ∃ T₂, T₂ = Bk.A (SL2.aSL N * SL2.uSL t) (SL2.aSL m • SL2.uSL b • x) :=
    ⟨_, rfl⟩
  rw [← hx, ← hP, ← hT₁] at h4 hc
  rw [← hx, ← hT₁] at hop
  rw [← hP] at horth
  rw [← hx, ← hP, Bk.A_mul, mul_smul, ← hT₁, ← hT₂, Matrix.mul_assoc]
  have hT₁u : IsUnit T₁.det := hT₁ ▸ Bk.A_isUnit_det _ _
  have hT₂u : IsUnit T₂.det := hT₂ ▸ Bk.A_isUnit_det _ _
  -- the first interval: the volume of `Y = T₁ P`
  have hgP : gramDet P = 1 := by rw [gramDet, horth, Matrix.det_one]
  have hPinj : Function.Injective P.mulVec :=
    (gramDet_pos_iff P).1 (by rw [hgP]; exact one_pos)
  have hY : 0 < gramDet (T₁ * P) := gramDet_mul_left_pos hT₁u hPinj
  rw [logJac, hgP, Real.log_one, sub_zero] at hc
  have hc1 : Bk.c (SL2.aSL m * SL2.uSL b) z =
      Bk.c (SL2.aSL m) (SL2.uSL b • z) + Bk.c (SL2.uSL b) z := Bk.c_mul _ _ _
  have hc2 : Bk.c (SL2.aSL (-(m : ℝ))) (SL2.aSL m • SL2.uSL b • z) +
      Bk.c (SL2.aSL m) (SL2.uSL b • z) = 0 := by
    rw [← Bk.c_mul, SL2.aSL_neg_mul_aSL, Bk.toGrowthSetup.c_one]
  have hc3 := abs_le.1 (Bk.c_bdd_u b hb z)
  have h1' := abs_le.1 h1
  have hvol : Real.exp (2 * (m * (Λk - ε) - Bk.Cc)) ≤ gramDet (T₁ * P) := by
    rw [← Real.le_log_iff_exp_le hY]
    linarith [hc3.1, h1'.2]
  -- the covector is not small
  have hφφ : Real.exp (-(ε * m)) ^ 2 ≤ φ ⬝ᵥ φ :=
    (pow_le_pow_left₀ (Real.exp_pos _).le h3.le 2).trans (norm_sq_le_dotProduct φ)
  have hφpos : 0 < φ ⬝ᵥ φ := lt_of_lt_of_le (by positivity) hφφ
  obtain ⟨i, hi⟩ : ∃ i, φ i ≠ 0 := by
    by_contra h
    push Not at h
    have h0 : φ = 0 := funext h
    rw [h0, dotProduct_zero] at hφpos
    exact lt_irrefl _ hφpos
  -- the second interval: the hyperplane `φ^⊥`
  obtain ⟨H, hH⟩ : ∃ H, H = hypFrame hkl φ i := ⟨_, rfl⟩
  have hgH : 0 < gramDet H := by
    rw [hH, gramDet_hypFrame hkl φ i hi]
    exact div_pos hφpos (by positivity)
  have hQ : 0 < gramDet (T₁ * P * H) := by
    refine (gramDet_pos_iff _).2 fun u u' h => ?_
    have h' : (T₁ * P).mulVec (H.mulVec u) = (T₁ * P).mulVec (H.mulVec u') := by
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
      exact h
    exact (gramDet_pos_iff H).1 hgH ((gramDet_pos_iff _).1 hY h')
  have hTQ : 0 < gramDet (T₂ * (T₁ * P * H)) :=
    gramDet_mul_left_pos hT₂u ((gramDet_pos_iff _).1 hQ)
  have htr := hypVolSq_mul_left hkl T₂ (T₁ * P) φ H (hH ▸ vecMul_hypFrame hkl φ i hi) hQ
  obtain ⟨c, hcu, hfr⟩ := Bl.frame_ofFrame (SL2.aSL m • SL2.uSL b • x) (T₁ * P * H) hQ
  have hcl : Bl.c (SL2.aSL N * SL2.uSL t) (Bl.ofFrame (SL2.aSL m • SL2.uSL b • x)
      (T₁ * P * H)) =
      (Real.log (gramDet (T₂ * (T₁ * P * H))) - Real.log (gramDet (T₁ * P * H))) / 2 := by
    rw [Bl.c_eq, Bl.π_ofFrame, hfr, hA, ← hT₂, logJac_mul_right hT₂u _ hcu, logJac]
  have h4' := abs_le.1 (h4 i)
  rw [← hH, hcl] at h4'
  have hratio : Real.exp (2 * (N * (Λl - ε))) ≤
      gramDet (T₂ * (T₁ * P * H)) / gramDet (T₁ * P * H) := by
    rw [← Real.le_log_iff_exp_le (div_pos hTQ hQ), Real.log_div hTQ.ne' hQ.ne']
    linarith [h4'.1]
  -- combination
  have hfi := gramDet_mul_dotProduct_le_hypVolSq hk T₁ horth φ
  have hh0 : 0 ≤ hypVolSq (T₂ * (T₁ * P)) φ := hypVolSq_nonneg _ _
  have hE4 : 0 < Real.exp (2 * (m * (lam1 + ε))) := Real.exp_pos _
  have key : Real.exp (2 * (m * (Λk - ε) - Bk.Cc)) * Real.exp (-(ε * m)) ^ 2 *
      Real.exp (2 * (N * (Λl - ε))) ≤ hypVolSq (T₂ * (T₁ * P)) φ *
        ((d.choose 1 : ℝ) ^ 2 * Real.exp (2 * (m * (lam1 + ε))) * max Bk.Cu 1) := by
    calc Real.exp (2 * (m * (Λk - ε) - Bk.Cc)) * Real.exp (-(ε * m)) ^ 2 *
          Real.exp (2 * (N * (Λl - ε)))
        ≤ gramDet (T₁ * P) * (φ ⬝ᵥ φ) *
            (gramDet (T₂ * (T₁ * P * H)) / gramDet (T₁ * P * H)) :=
          mul_le_mul (mul_le_mul hvol hφφ (by positivity) hY.le) hratio (Real.exp_pos _).le
            (mul_nonneg hY.le hφpos.le)
      _ ≤ hypVolSq (T₁ * P) φ * extNormSq 1 T₁ *
            (gramDet (T₂ * (T₁ * P * H)) / gramDet (T₁ * P * H)) :=
          mul_le_mul_of_nonneg_right hfi (div_pos hTQ hQ).le
      _ = hypVolSq (T₂ * (T₁ * P)) φ * extNormSq 1 T₁ := by rw [htr]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hop hh0
  have hid : Real.exp (2 * (m * (Λk - lam1 - 3 * ε) + N * (Λl - ε))) *
      Real.exp (2 * (m * (lam1 + ε))) =
      Real.exp (2 * (m * (Λk - ε) - Bk.Cc)) * Real.exp (-(ε * m)) ^ 2 *
        Real.exp (2 * (N * (Λl - ε))) * Real.exp (2 * Bk.Cc) := by
    rw [sq, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  refine le_of_mul_le_mul_right ?_ hE4
  rw [hid]
  calc Real.exp (2 * (m * (Λk - ε) - Bk.Cc)) * Real.exp (-(ε * m)) ^ 2 *
        Real.exp (2 * (N * (Λl - ε))) * Real.exp (2 * Bk.Cc)
      ≤ hypVolSq (T₂ * (T₁ * P)) φ *
          ((d.choose 1 : ℝ) ^ 2 * Real.exp (2 * (m * (lam1 + ε))) * max Bk.Cu 1) *
          Real.exp (2 * Bk.Cc) := mul_le_mul_of_nonneg_right key (Real.exp_pos _).le
    _ = _ := by ring

/-- **the difference step**: on the good event, an upper bound for the `(k-1)`-vector dual to a
small multiple of `w` -/
private lemma third_interval (hkl : l + 1 = k) (z : Zk)
    (horth : (Bk.frame z).transpose * Bk.frame z = 1) (w : Fin k → ℝ) (hw : ‖w‖ ≤ 1)
    (m R : ℕ) {s r ε Λl : ℝ} (hs : |s| ≤ 4) (hr : |r| ≤ Real.exp (-(2 * m)))
    (h5 : sumSq l (Bk.A (SL2.aSL (-(R : ℝ))) (SL2.aSL R • SL2.uSL s • Bk.π z)) ≤
      (d.choose l : ℝ) ^ 2 * Real.exp (2 * (R * (Λl + ε)))) :
    hypVolSq (Bk.A (SL2.aSL R * SL2.uSL s) (Bk.π z) * Bk.frame z) (r • w) ≤
      k * max Bk.Cu 1 * (d.choose l : ℝ) ^ 2 * Real.exp (2 * (R * (Λl + ε) - 2 * m)) := by
  have hop := extNormSq_le_of_sumSq Bk l R hs (Bk.π z) h5
  obtain ⟨T, hT⟩ : ∃ T, T = Bk.A (SL2.aSL R * SL2.uSL s) (Bk.π z) := ⟨_, rfl⟩
  rw [← hT] at hop ⊢
  have hww0 : 0 ≤ w ⬝ᵥ w := Finset.sum_nonneg fun i _ => mul_self_nonneg (w i)
  have hww : w ⬝ᵥ w ≤ k := by
    refine (dotProduct_le_card_mul w).trans ?_
    have h1 : ‖w‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) hw
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    nlinarith
  have hr2 : r ^ 2 ≤ Real.exp (-(2 * m)) ^ 2 := by
    rw [← sq_abs r]
    exact pow_le_pow_left₀ (abs_nonneg r) hr 2
  have hE : Real.exp (2 * (R * (Λl + ε) - 2 * m)) =
      Real.exp (2 * (R * (Λl + ε))) * Real.exp (-(2 * m)) ^ 2 := by
    rw [sq, ← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  rw [hypVolSq_smul, hE]
  calc r ^ 2 * hypVolSq (T * Bk.frame z) w
      ≤ Real.exp (-(2 * m)) ^ 2 * (extNormSq l T * (w ⬝ᵥ w)) :=
        mul_le_mul hr2 (hypVolSq_le_extNormSq hkl T horth w) (hypVolSq_nonneg _ _)
          (sq_nonneg _)
    _ ≤ Real.exp (-(2 * m)) ^ 2 * (((d.choose l : ℝ) ^ 2 * Real.exp (2 * (R * (Λl + ε))) *
          max Bk.Cu 1) * k) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul hop hww hww0 ((extNormSq_nonneg _).trans hop)) (sq_nonneg _)
    _ = _ := by ring

end Pointwise

/-! ### Measures along the flow -/

section Flow

variable {X : Type*} [MeasurableSpace X] [MulAction SL(2, ℝ) X]

/-- two successive push-forwards by diagonal elements -/
private lemma map_aSL_map_aSL' (hX : ∀ g : SL(2, ℝ), Measurable fun x : X => g • x)
    (ν : Measure X) (r s : ℝ) :
    (ν.map fun x => SL2.aSL r • x).map (fun x => SL2.aSL s • x) =
      ν.map fun x => SL2.aSL (s + r) • x := by
  rw [Measure.map_map (hX _) (hX _)]
  congr 1
  funext x
  simp only [Function.comp_apply, ← mul_smul, SL2.aSL_mul]

private lemma cast_add_neg_eq {n J : ℕ} (hnJ : n ≤ J) :
    (n : ℝ) + -(J : ℝ) = -(((J - n : ℕ) : ℝ)) := by
  rw [Nat.cast_sub hnJ]
  ring

/-- if `x` has law `(a_{-J})_* ρ₀` with `ρ₀` invariant under `U`, then `a_n u_s x` has law
`(a_{-(J-n)})_* ρ₀` -/
private lemma map_aSL_uSL_shift (hX : ∀ g : SL(2, ℝ), Measurable fun x : X => g • x)
    (ρ₀ : Measure X) (hρ₀ : ∀ t : ℝ, ρ₀.map (fun x => SL2.uSL t • x) = ρ₀) {n J : ℕ}
    (hnJ : n ≤ J) (s : ℝ) :
    (ρ₀.map fun x => SL2.aSL (-(J : ℝ)) • x).map (fun x => SL2.aSL n • SL2.uSL s • x) =
      ρ₀.map fun x => SL2.aSL (-((J - n : ℕ) : ℝ)) • x := by
  have h1 : (fun x : X => SL2.aSL n • SL2.uSL s • x) =
      (fun x => SL2.aSL n • x) ∘ fun x => SL2.uSL s • x := rfl
  rw [h1, ← Measure.map_map (hX _) (hX _), PlaneBundle.map_aSL_invariant hX ρ₀ hρ₀,
    map_aSL_map_aSL' hX, cast_add_neg_eq hnJ]

end Flow

/-! ### The exceptional events -/

section Events

variable {Ω Z ι : Type*} [MetricSpace Ω] [MeasurableSpace Ω] [BorelSpace Ω]
  [MulAction SL(2, ℝ) Ω] [MetricSpace Z] [SecondCountableTopology Z] [MeasurableSpace Z]
  [BorelSpace Z] [MulAction SL(2, ℝ) Z] {d k : ℕ} (B : PlaneBundle Ω Z ι d k)

private lemma heightBound_shift {Cb : ι → ℝ≥0∞} {ρ₀ : Measure Ω} (hH : B.HeightBound Cb ρ₀)
    (n : ℕ) : B.HeightBound Cb (ρ₀.map fun x => SL2.aSL (-(n : ℝ)) • x) := by
  intro s a
  have e : -(s : ℝ) + -(n : ℝ) = -((s + n : ℕ) : ℝ) := by
    push_cast
    ring
  rw [map_aSL_map_aSL' B.actΩ_meas, e]
  exact hH (s + n) a

/-- the projection of the push-forward of a measure on the bundle -/
private lemma map_smul_map_π' (ν : Measure Z) (g : SL(2, ℝ)) :
    (ν.map fun z => g • z).map B.π = (ν.map B.π).map fun x => g • x := by
  rw [Measure.map_map B.π_cont.measurable (B.act_cont g).measurable,
    Measure.map_map (B.actΩ_meas g) B.π_cont.measurable]
  congr 1
  funext z
  exact B.π_eq g z

private lemma measurable_A_mul_uSL (g : SL(2, ℝ)) :
    Measurable fun p : ℝ × Ω => B.A (g * SL2.uSL p.1) p.2 := by
  simp only [B.A_mul]
  have h := (B.A_meas g).comp B.actΩ_meas_u
  simp only [Function.comp_def] at h
  exact measurable_matrix_mul h B.A_meas_u

/-- the transported frame depends measurably on the parameters -/
private lemma measurable_transport (g : SL(2, ℝ)) {Y : Type*} [MeasurableSpace Y] {s : Y → ℝ}
    {zf : Y → Z} (hs : Measurable s) (hz : Measurable zf) :
    Measurable fun y => B.A (g * SL2.uSL (s y)) (B.π (zf y)) * B.frame (zf y) := by
  have h1 := (measurable_A_mul_uSL B g).comp (hs.prodMk (B.π_cont.measurable.comp hz))
  have h2 := B.frame_meas.comp hz
  simp only [Function.comp_def] at h1 h2
  exact measurable_matrix_mul h1 h2

omit [MetricSpace Z] [SecondCountableTopology Z] [BorelSpace Z] [MulAction SL(2, ℝ) Z] in
private lemma measurable_pencil {Y : Type*} [MeasurableSpace Y] {s : Y → ℝ} {zf : Y → Z}
    (hs : Measurable s) (hz : Measurable zf) {Θ : Z → (Fin k → ℝ) × (Fin k → ℝ)}
    (hΘ : Measurable Θ) : Measurable fun y => (Θ (zf y)).1 + s y • (Θ (zf y)).2 :=
  (measurable_fst.comp (hΘ.comp hz)).add (hs.smul (measurable_snd.comp (hΘ.comp hz)))

private lemma measurable_backward_sumSq (q n : ℕ) {Y : Type*} [MeasurableSpace Y] {s : Y → ℝ}
    {x : Y → Ω} (hs : Measurable s) (hx : Measurable x) :
    Measurable fun y =>
      sumSq q (B.A (SL2.aSL (-(n : ℝ))) (SL2.aSL n • SL2.uSL (s y) • x y)) := by
  have h := (measurable_sumSq q).comp ((B.A_meas (SL2.aSL (-(n : ℝ)))).comp
    ((B.actΩ_meas (SL2.aSL n)).comp (B.actΩ_meas_u.comp (hs.prodMk hx))))
  simp only [Function.comp_def] at h
  exact h

private lemma measurableSet_vol_event (m : ℕ) (ε Λ : ℝ) :
    MeasurableSet {p : Z × ℝ |
      ε * m < |B.c (SL2.aSL (-(m : ℝ))) (SL2.aSL m • SL2.uSL p.2 • p.1) + m * Λ|} := by
  have hcont : Continuous fun p : Z × ℝ =>
      B.c (SL2.aSL (-(m : ℝ))) (SL2.aSL m • SL2.uSL p.2 • p.1) := by
    have h := (B.c_cont (SL2.aSL (-(m : ℝ)))).comp ((B.act_cont (SL2.aSL m)).comp
      (B.act_cont_u.comp continuous_swap))
    simp only [Function.comp_def, Prod.fst_swap, Prod.snd_swap] at h
    exact h
  exact measurableSet_lt measurable_const
    (continuous_abs.comp (hcont.add continuous_const)).measurable

/-- **the volume event of the first interval**: outside an exponentially small set of `(z, b)`,
the backward volume from `a_m u_b z` over time `m` is controlled -/
private lemma vol_event {Cb : ι → ℝ≥0∞} {C c ε Λ : ℝ}
    (h : ∀ (N : ℕ) (ρ : Measure Ω), IsProbabilityMeasure ρ → B.HeightBound Cb ρ →
      ∀ ν : Measure Z, IsProbabilityMeasure ν →
      (∀ t : ℝ, ν.map (fun z => SL2.uSL t • z) = ν) → ν.map B.π = ρ →
      ν.real {z | ε * N < |B.c (SL2.aSL (-(N : ℝ))) z + N * Λ|} ≤ C * Real.exp (-c * N))
    {m J : ℕ} (hmJ : m ≤ J) (ρ₀ : Measure Ω) [IsProbabilityMeasure ρ₀]
    (hH : B.HeightBound Cb ρ₀) (ν : Measure Z) [IsProbabilityMeasure ν]
    (hU : ∀ t : ℝ, ν.map (fun z => SL2.uSL t • z) = ν)
    (hνρ : ν.map B.π = ρ₀.map fun x => SL2.aSL (-(J : ℝ)) • x) :
    (ν.prod unifStep).real {p : Z × ℝ |
      ε * m < |B.c (SL2.aSL (-(m : ℝ))) (SL2.aSL m • SL2.uSL p.2 • p.1) + m * Λ|} ≤
      C * Real.exp (-c * m) := by
  have hZ : ∀ g : SL(2, ℝ), Measurable fun z : Z => g • z := fun g =>
    (B.act_cont g).measurable
  refine prod_real_le_right ν unifStep (measurableSet_vol_event B m ε Λ) fun b => ?_
  have hS' : MeasurableSet {z : Z | ε * m < |B.c (SL2.aSL (-(m : ℝ))) z + m * Λ|} :=
    measurableSet_lt measurable_const
      (continuous_abs.comp ((B.c_cont _).add continuous_const)).measurable
  have hmap : ν.map (fun z => SL2.aSL m • SL2.uSL b • z) = ν.map fun z => SL2.aSL m • z := by
    have h1 : (fun z : Z => SL2.aSL m • SL2.uSL b • z) =
        (fun z => SL2.aSL m • z) ∘ fun z => SL2.uSL b • z := rfl
    rw [h1, ← Measure.map_map (hZ _) (hZ _), hU]
  have hprob : IsProbabilityMeasure (ν.map fun z => SL2.aSL m • z) :=
    (Measure.isProbabilityMeasure_map_iff (hZ _).aemeasurable).2 inferInstance
  have hprob' : IsProbabilityMeasure (ρ₀.map fun x => SL2.aSL (-((J - m : ℕ) : ℝ)) • x) :=
    (Measure.isProbabilityMeasure_map_iff (B.actΩ_meas _).aemeasurable).2 inferInstance
  have hπ : (ν.map fun z => SL2.aSL m • z).map B.π =
      ρ₀.map fun x => SL2.aSL (-((J - m : ℕ) : ℝ)) • x := by
    rw [map_smul_map_π' B, hνρ, map_aSL_map_aSL' B.actΩ_meas, cast_add_neg_eq hmJ]
  have key := h m _ hprob' (heightBound_shift B hH (J - m)) _ hprob
    (fun t => PlaneBundle.map_aSL_invariant hZ ν hU m t) hπ
  have hmeas : Measurable fun z : Z => SL2.aSL m • SL2.uSL b • z := (hZ _).comp (hZ _)
  rw [← hmap, map_measureReal_apply hmeas hS'] at key
  exact key

/-- **the norm events**: for `x = π z` with law `(a_{-J})_* ρ₀`, the measurable surrogate of the
exterior norm of the backward transport from `a_n u_s x` over time `n` is controlled outside an
exponentially small set -/
private lemma norm_fibre (q : ℕ) {Cb : ι → ℝ≥0∞} {C c ε Λ : ℝ}
    (h : ∀ (N : ℕ) (ρ : Measure Ω), IsProbabilityMeasure ρ →
      (∀ t : ℝ, ρ.map (fun x => SL2.uSL t • x) = ρ) → B.HeightBound Cb ρ →
      ρ.real {x | ε * N <
        |Real.log (extNormSq q (B.A (SL2.aSL (-(N : ℝ))) x)) / 2 - N * Λ|} ≤
        C * Real.exp (-c * N))
    {n J : ℕ} (hnJ : n ≤ J) (ρ₀ : Measure Ω) [IsProbabilityMeasure ρ₀]
    (hρ₀ : ∀ t : ℝ, ρ₀.map (fun x => SL2.uSL t • x) = ρ₀) (hH : B.HeightBound Cb ρ₀)
    (ν : Measure Z) [IsProbabilityMeasure ν]
    (hνρ : ν.map B.π = ρ₀.map fun x => SL2.aSL (-(J : ℝ)) • x) (s : ℝ) :
    ν.real {z | (d.choose q : ℝ) ^ 2 * Real.exp (2 * (n * (Λ + ε))) <
      sumSq q (B.A (SL2.aSL (-(n : ℝ))) (SL2.aSL n • SL2.uSL s • B.π z))} ≤
      C * Real.exp (-c * n) := by
  have hS : MeasurableSet {x : Ω | (d.choose q : ℝ) ^ 2 * Real.exp (2 * (n * (Λ + ε))) <
      sumSq q (B.A (SL2.aSL (-(n : ℝ))) x)} :=
    measurableSet_lt measurable_const ((measurable_sumSq q).comp (B.A_meas _))
  have hmeas : Measurable fun z : Z => SL2.aSL n • SL2.uSL s • B.π z :=
    (B.actΩ_meas _).comp ((B.actΩ_meas _).comp B.π_cont.measurable)
  have hlaw : ν.map (fun z : Z => SL2.aSL n • SL2.uSL s • B.π z) =
      ρ₀.map fun x => SL2.aSL (-((J - n : ℕ) : ℝ)) • x := by
    have h1 : (fun z : Z => SL2.aSL n • SL2.uSL s • B.π z) =
        (fun x : Ω => SL2.aSL n • SL2.uSL s • x) ∘ B.π := rfl
    have h2 : Measurable fun x : Ω => SL2.aSL n • SL2.uSL s • x :=
      (B.actΩ_meas _).comp (B.actΩ_meas _)
    rw [h1, ← Measure.map_map h2 B.π_cont.measurable, hνρ,
      map_aSL_uSL_shift B.actΩ_meas ρ₀ hρ₀ hnJ s]
  have hprob : IsProbabilityMeasure (ρ₀.map fun x => SL2.aSL (-((J - n : ℕ) : ℝ)) • x) :=
    (Measure.isProbabilityMeasure_map_iff (B.actΩ_meas _).aemeasurable).2 inferInstance
  have key := h n _ hprob
    (fun t => PlaneBundle.map_aSL_invariant B.actΩ_meas ρ₀ hρ₀ _ t)
    (heightBound_shift B hH (J - n))
  have e : ν.real {z | (d.choose q : ℝ) ^ 2 * Real.exp (2 * (n * (Λ + ε))) <
      sumSq q (B.A (SL2.aSL (-(n : ℝ))) (SL2.aSL n • SL2.uSL s • B.π z))} =
      (ρ₀.map fun x => SL2.aSL (-((J - n : ℕ) : ℝ)) • x).real
        {x : Ω | (d.choose q : ℝ) ^ 2 * Real.exp (2 * (n * (Λ + ε))) <
          sumSq q (B.A (SL2.aSL (-(n : ℝ))) x)} := by
    rw [← hlaw, map_measureReal_apply hmeas hS]
    rfl
  rw [e]
  refine (measureReal_mono ?_).trans key
  intro x hx
  have hx' : (d.choose q : ℝ) ^ 2 * Real.exp (2 * (n * (Λ + ε))) <
      sumSq q (B.A (SL2.aSL (-(n : ℝ))) x) := hx
  have h2 : Real.exp (2 * (n * (Λ + ε))) < extNormSq q (B.A (SL2.aSL (-(n : ℝ))) x) :=
    lt_of_mul_lt_mul_left (hx'.trans_le (sumSq_le q _)) (sq_nonneg _)
  have h3 : 2 * (n * (Λ + ε)) < Real.log (extNormSq q (B.A (SL2.aSL (-(n : ℝ))) x)) :=
    (Real.lt_log_iff_exp_lt ((Real.exp_pos _).trans h2)).2 h2
  have h4 : ε * n < Real.log (extNormSq q (B.A (SL2.aSL (-(n : ℝ))) x)) / 2 - n * Λ := by
    linarith
  exact lt_of_lt_of_le h4 (le_abs_self _)

/-- **the small event**: the parameters `b` at which the pencil is small -/
private lemma small_event (v w : Fin k → ℝ) (hvw : ‖v‖ + ‖w‖ = 1) {r : ℝ} (hr : 0 < r) :
    unifStep.real {b : ℝ | ‖v + b • w‖ ≤ r} ≤ 4 * r := by
  rcases le_or_gt r (1 / 4) with hr4 | hr4
  · obtain ⟨b₀, hb₀⟩ := pencil_small_set v w hvw hr hr4
    have h4 : (4 : ℝ≥0∞)⁻¹ = ENNReal.ofReal (1 / 4) := by
      rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat]
    have h1 : unifStep {b : ℝ | ‖v + b • w‖ ≤ r} ≤ ENNReal.ofReal (4 * r) := by
      rw [unifStep, smul_apply, Measure.restrict_apply' measurableSet_Icc, smul_eq_mul]
      calc (4 : ℝ≥0∞)⁻¹ * volume ({b : ℝ | ‖v + b • w‖ ≤ r} ∩ Set.Icc (-2 : ℝ) 2)
          ≤ (4 : ℝ≥0∞)⁻¹ * volume (Set.Icc (b₀ - 8 * r) (b₀ + 8 * r)) := by
            gcongr
            rintro b ⟨hb1, hb2⟩
            exact hb₀ ⟨hb2, hb1⟩
        _ = ENNReal.ofReal (4 * r) := by
            rw [Real.volume_Icc, h4, ← ENNReal.ofReal_mul (by norm_num)]
            congr 1
            ring
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) h1
  · exact measureReal_le_one.trans (by linarith)

end Events

/-! ### The second interval and the conclusion -/

section Main

variable {Ω Zk Zl ι : Type*} [MetricSpace Ω] [MeasurableSpace Ω] [BorelSpace Ω]
  [MulAction SL(2, ℝ) Ω] [MetricSpace Zk] [SecondCountableTopology Zk] [MeasurableSpace Zk]
  [BorelSpace Zk] [MulAction SL(2, ℝ) Zk] [MetricSpace Zl] [SecondCountableTopology Zl]
  [MeasurableSpace Zl] [BorelSpace Zl] [MulAction SL(2, ℝ) Zl] {d k l : ℕ}
  (Bk : PlaneBundle Ω Zk ι d k) (Bl : PlaneBundle Ω Zl ι d l)

/-- **the event of the second interval**: a measurably chosen `l`-plane `ζ` over the point
`a_m u_b π z` has an admissible law, so the growth lemma with a single shear applies -/
private lemma second_event (hfΩ : Bl.fΩ = Bk.fΩ) {Cb : ι → ℝ≥0∞} {C c ε Λl : ℝ}
    (h : ∀ (N : ℕ) (ν : Measure Zl), IsProbabilityMeasure ν →
      Bl.toGrowthSetup.toWalkSetup.Admissible Cb N ν →
      (unifShear.prod ν).real
        {p : ℝ × Zl | ε * N < |Bl.c (SL2.aSL N * SL2.uSL p.1) p.2 - N * Λl|} ≤
          C * Real.exp (-c * N))
    {m N J : ℕ} (hJ : m + N ≤ J) (ρ₀ : Measure Ω) [IsProbabilityMeasure ρ₀]
    (hρ₀ : ∀ t : ℝ, ρ₀.map (fun x => SL2.uSL t • x) = ρ₀) (hH : Bk.HeightBound Cb ρ₀)
    (ν : Measure Zk) [IsProbabilityMeasure ν]
    (hνρ : ν.map Bk.π = ρ₀.map fun x => SL2.aSL (-(J : ℝ)) • x)
    (Q : Zk × ℝ → Matrix (Fin d) (Fin l) ℝ) (hQ : Measurable Q) :
    (unifShear.prod (ν.prod unifStep)).real {p : ℝ × (Zk × ℝ) |
      ε * N < |Bl.c (SL2.aSL N * SL2.uSL p.1)
        (Bl.ofFrame (SL2.aSL m • SL2.uSL p.2.2 • Bk.π p.2.1) (Q p.2)) - N * Λl|} ≤
      C * Real.exp (-c * N) := by
  have hmJ : m ≤ J := by omega
  obtain ⟨ζ, hζ⟩ : ∃ ζ : Zk × ℝ → Zl,
      ζ = fun y => Bl.ofFrame (SL2.aSL m • SL2.uSL y.2 • Bk.π y.1) (Q y) := ⟨_, rfl⟩
  have hbase : Measurable fun y : Zk × ℝ => SL2.aSL m • SL2.uSL y.2 • Bk.π y.1 := by
    have h := (Bk.actΩ_meas (SL2.aSL m)).comp (Bk.actΩ_meas_u.comp
      (measurable_snd.prodMk (Bk.π_cont.measurable.comp measurable_fst)))
    simp only [Function.comp_def] at h
    exact h
  have hζm : Measurable ζ := by
    rw [hζ]
    have h := Bl.ofFrame_meas.comp (hbase.prodMk hQ)
    simp only [Function.comp_def] at h
    exact h
  have hπζ : (fun y => Bl.π (ζ y)) = fun y : Zk × ℝ => SL2.aSL m • SL2.uSL y.2 • Bk.π y.1 := by
    funext y
    rw [hζ]
    exact Bl.π_ofFrame _ _
  have hprob' : IsProbabilityMeasure (ρ₀.map fun x => SL2.aSL (-((J - m : ℕ) : ℝ)) • x) :=
    (Measure.isProbabilityMeasure_map_iff (Bk.actΩ_meas _).aemeasurable).2 inferInstance
  have hU' : ∀ t : ℝ, (ρ₀.map fun x => SL2.aSL (-((J - m : ℕ) : ℝ)) • x).map
      (fun x => SL2.uSL t • x) = ρ₀.map fun x => SL2.aSL (-((J - m : ℕ) : ℝ)) • x := fun t =>
    PlaneBundle.map_aSL_invariant Bk.actΩ_meas ρ₀ hρ₀ _ t
  -- the law of the base point
  have hlawbase : (ν.prod unifStep).map
      (fun y : Zk × ℝ => SL2.aSL m • SL2.uSL y.2 • Bk.π y.1) =
      ρ₀.map fun x => SL2.aSL (-((J - m : ℕ) : ℝ)) • x := by
    refine Measure.ext fun S hS => ?_
    rw [Measure.map_apply hbase hS, Measure.prod_apply_symm (hbase hS)]
    have hb : ∀ b : ℝ, ν ((fun z => (z, b)) ⁻¹'
        ((fun y : Zk × ℝ => SL2.aSL m • SL2.uSL y.2 • Bk.π y.1) ⁻¹' S)) =
        (ρ₀.map fun x => SL2.aSL (-((J - m : ℕ) : ℝ)) • x) S := by
      intro b
      have h2 : Measurable fun x : Ω => SL2.aSL m • SL2.uSL b • x :=
        (Bk.actΩ_meas _).comp (Bk.actΩ_meas _)
      rw [← map_aSL_uSL_shift Bk.actΩ_meas ρ₀ hρ₀ hmJ b, ← hνρ,
        Measure.map_map h2 Bk.π_cont.measurable,
        Measure.map_apply (h2.comp Bk.π_cont.measurable) hS]
      rfl
    simp only [hb, lintegral_const, measure_univ, mul_one]
  have hprobl : IsProbabilityMeasure ((ν.prod unifStep).map ζ) :=
    (Measure.isProbabilityMeasure_map_iff hζm.aemeasurable).2 inferInstance
  have hlπ : ((ν.prod unifStep).map ζ).map Bl.π =
      ρ₀.map fun x => SL2.aSL (-((J - m : ℕ) : ℝ)) • x := by
    rw [Measure.map_map Bl.π_cont.measurable hζm, ← hlawbase]
    congr 1
  -- admissibility
  have hadm : Bl.toGrowthSetup.toWalkSetup.Admissible Cb N ((ν.prod unifStep).map ζ) := by
    intro j hj a
    have hR : Measurable fun s : ℕ → ℝ => shearSum j fun i => clamp2 (s i) :=
      (measurable_shearSum j).comp
        (Measurable.of_eval fun i => continuous_clamp2.measurable.comp (measurable_pi_apply i))
    have hpair : Measurable fun q : (ℕ → ℝ) × Ω =>
        ((shearSum j fun i => clamp2 (q.1 i)), q.2) :=
      (hR.comp measurable_fst).prodMk measurable_snd
    have hF : Measurable fun q : (ℕ → ℝ) × Ω =>
        Bl.fΩ a (stepProd j (fun i => clamp2 (q.1 i)) • q.2) := by
      have h := (Bl.fΩ_meas a).comp ((Bl.actΩ_meas (SL2.aSL j)).comp
        (Bl.actΩ_meas_u.comp hpair))
      simp only [Function.comp_def] at h
      simp only [stepProd_eq, mul_smul]
      exact h
    have hprodmap : (Measure.infinitePi fun _ : ℕ => unifStep).prod
        (((ν.prod unifStep).map ζ).map Bl.π) =
        ((Measure.infinitePi fun _ : ℕ => unifStep).prod ((ν.prod unifStep).map ζ)).map
          (Prod.map id Bl.π) := by
      conv_lhs => rw [← Measure.map_id (μ := Measure.infinitePi fun _ : ℕ => unifStep)]
      exact Measure.map_prod_map _ _ measurable_id Bl.π_cont.measurable
    have hjJ : j ≤ J - m := by omega
    calc ∫⁻ p, Bl.toGrowthSetup.toWalkSetup.f a
          (walk Bl.toGrowthSetup.toWalkSetup.T j p.1 p.2)
          ∂(Bl.toGrowthSetup.toWalkSetup.law ((ν.prod unifStep).map ζ))
        = ∫⁻ p, Bl.fΩ a (stepProd j (fun i => clamp2 (p.1 i)) • Bl.π p.2)
          ∂((Measure.infinitePi fun _ : ℕ => unifStep).prod ((ν.prod unifStep).map ζ)) := by
          refine lintegral_congr fun p => ?_
          rw [Bl.toGrowthSetup.walk_toWalkSetup, ← Bl.π_eq]
          exact Bl.f_eq a _
      _ = ∫⁻ q, Bl.fΩ a (stepProd j (fun i => clamp2 (q.1 i)) • q.2)
          ∂((Measure.infinitePi fun _ : ℕ => unifStep).prod
            (ρ₀.map fun x => SL2.aSL (-((J - m : ℕ) : ℝ)) • x)) := by
          rw [← hlπ, hprodmap,
            lintegral_map hF (measurable_id.prodMap Bl.π_cont.measurable)]
          rfl
      _ = ∫⁻ x, Bl.fΩ a x ∂((ρ₀.map fun x => SL2.aSL (-((J - m : ℕ) : ℝ)) • x).map
            fun x => SL2.aSL j • x) := Bl.lintegral_base_walk _ hU' j a
      _ ≤ Cb a := by
          rw [map_aSL_map_aSL' Bk.actΩ_meas, cast_add_neg_eq hjJ, hfΩ]
          exact hH (J - m - j) a
  -- transfer
  have hSm : MeasurableSet
      {p : ℝ × Zl | ε * N < |Bl.c (SL2.aSL N * SL2.uSL p.1) p.2 - N * Λl|} := by
    have hc : Continuous fun p : ℝ × Zl => Bl.c (SL2.aSL N * SL2.uSL p.1) p.2 := by
      simp only [Bl.c_mul]
      have h1 := (Bl.c_cont (SL2.aSL N)).comp Bl.act_cont_u
      simp only [Function.comp_def] at h1
      exact h1.add Bl.c_cont_u
    exact measurableSet_lt measurable_const
      (continuous_abs.comp (hc.sub continuous_const)).measurable
  have hprod : unifShear.prod ((ν.prod unifStep).map ζ) =
      (unifShear.prod (ν.prod unifStep)).map (Prod.map id ζ) := by
    conv_lhs => rw [← Measure.map_id (μ := unifShear)]
    exact Measure.map_prod_map _ _ measurable_id hζm
  have key := h N _ hprobl hadm
  rw [hprod, map_measureReal_apply (measurable_id.prodMap hζm) hSm, hζ] at key
  exact key

/-- **the deterministic conclusion**: on the good event the transported `(k-1)`-vector dual to
`v + s w`, `s = b + e^{-2m} t`, is large -/
private lemma pointwise_bound (hkl : l + 1 = k) (hkd : k ≤ d) (hA : Bl.A = Bk.A) (z : Zk)
    (horth : (Bk.frame z).transpose * Bk.frame z = 1) (v w : Fin k → ℝ) (hw : ‖w‖ ≤ 1)
    (m N R : ℕ) (hR : R = m + N) {b t ε Λk Λl lam1 e₀ : ℝ}
    (hb : b ∈ Set.Icc (-2 : ℝ) 2) (ht : t ∈ Set.Icc (-1 : ℝ) 1)
    (h1 : |Bk.c (SL2.aSL (-(m : ℝ))) (SL2.aSL m • SL2.uSL b • z) + m * Λk| ≤ ε * m)
    (h2 : sumSq 1 (Bk.A (SL2.aSL (-(m : ℝ))) (SL2.aSL m • SL2.uSL b • Bk.π z)) ≤
      (d.choose 1 : ℝ) ^ 2 * Real.exp (2 * (m * (lam1 + ε))))
    (h3 : Real.exp (-(ε * m)) < ‖v + b • w‖)
    (h4 : ∀ i : Fin k, |Bl.c (SL2.aSL N * SL2.uSL t)
      (Bl.ofFrame (SL2.aSL m • SL2.uSL b • Bk.π z)
        (Bk.A (SL2.aSL m * SL2.uSL b) (Bk.π z) * Bk.frame z * hypFrame hkl (v + b • w) i)) -
          N * Λl| ≤ ε * N)
    (h5 : sumSq l (Bk.A (SL2.aSL (-(R : ℝ)))
        (SL2.aSL R • SL2.uSL (b + Real.exp (-(2 * m)) * t) • Bk.π z)) ≤
      (d.choose l : ℝ) ^ 2 * Real.exp (2 * (R * (Λl + ε))))
    (he₂ : R * (Λl + ε) - 2 * m ≤ e₀)
    (hbig : Real.sqrt ((d.choose 1 : ℝ) ^ 2 * max Bk.Cu 1 * Real.exp (2 * Bk.Cc)) *
        (1 + Real.sqrt (k * max Bk.Cu 1 * (d.choose l : ℝ) ^ 2)) * Real.exp e₀ ≤
      Real.exp (m * (Λk - lam1 - 3 * ε) + N * (Λl - ε))) :
    Real.exp (2 * e₀) ≤
      hypVolSq (Bk.A (SL2.aSL R * SL2.uSL (b + Real.exp (-(2 * m)) * t)) (Bk.π z) * Bk.frame z)
        (v + (b + Real.exp (-(2 * m)) * t) • w) := by
  have hd : 0 < d.choose 1 := Nat.choose_pos (by omega)
  have hCu : (0 : ℝ) < max Bk.Cu 1 := lt_max_of_lt_right one_pos
  have hK₁ : 0 < (d.choose 1 : ℝ) ^ 2 * max Bk.Cu 1 * Real.exp (2 * Bk.Cc) := by positivity
  have hK₂ : 0 ≤ (k : ℝ) * max Bk.Cu 1 * (d.choose l : ℝ) ^ 2 := by positivity
  have hη0 : 0 < Real.exp (-(2 * (m : ℝ))) := Real.exp_pos _
  have hη1 : Real.exp (-(2 * (m : ℝ))) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    linarith
  have hηt : |Real.exp (-(2 * (m : ℝ))) * t| ≤ Real.exp (-(2 * (m : ℝ))) := by
    rw [abs_mul, abs_of_pos hη0]
    exact mul_le_of_le_one_right hη0.le (abs_le.2 ht)
  have hf := first_two_intervals Bk Bl hkl hA z horth (v + b • w) m N hb h1 h2 h3 h4
  rw [← aSL_uSL_split, ← Nat.cast_add, ← hR] at hf
  obtain ⟨s, hs⟩ : ∃ s, s = b + Real.exp (-(2 * (m : ℝ))) * t := ⟨_, rfl⟩
  rw [← hs] at h5 hf ⊢
  have hs4 : |s| ≤ 4 := by
    have h := abs_le.1 hηt
    have h' := abs_le.1 (hηt.trans hη1)
    rw [hs]
    exact abs_le.2 ⟨by linarith [hb.1, h'.1], by linarith [hb.2, h'.2]⟩
  have ht3 := third_interval Bk hkl z horth w hw m R (s := s)
    (r := -(Real.exp (-(2 * (m : ℝ))) * t)) hs4 (by rw [abs_neg]; exact hηt) h5
  have hsub := sqrt_hypVolSq_add_le (Bk.A (SL2.aSL R * SL2.uSL s) (Bk.π z) * Bk.frame z)
    (v + s • w) (-(Real.exp (-(2 * (m : ℝ))) * t) • w)
  have e : v + s • w + -(Real.exp (-(2 * (m : ℝ))) * t) • w = v + b • w := by
    rw [hs]
    module
  rw [e] at hsub
  exact final_real hK₁ hK₂ hsub hf ht3 he₂ hbig

/-- a union bound for seven events -/
private lemma real_le_of_subset_union {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsFiniteMeasure μ] {S A₁ A₂ A₃ A₄ A₅ A₆ A₇ : Set X} {r₁ r₂ r₃ r₄ r₅ r₆ r₇ : ℝ}
    (hsub : S ⊆ A₁ ∪ (A₂ ∪ (A₃ ∪ (A₄ ∪ (A₅ ∪ (A₆ ∪ A₇))))))
    (h₁ : μ.real A₁ ≤ r₁) (h₂ : μ.real A₂ ≤ r₂) (h₃ : μ.real A₃ ≤ r₃) (h₄ : μ.real A₄ ≤ r₄)
    (h₅ : μ.real A₅ ≤ r₅) (h₆ : μ.real A₆ ≤ r₆) (h₇ : μ.real A₇ ≤ r₇) :
    μ.real S ≤ r₁ + (r₂ + (r₃ + (r₄ + (r₅ + (r₆ + r₇))))) := by
  have u₁ := measureReal_union_le (μ := μ) A₁ (A₂ ∪ (A₃ ∪ (A₄ ∪ (A₅ ∪ (A₆ ∪ A₇)))))
  have u₂ := measureReal_union_le (μ := μ) A₂ (A₃ ∪ (A₄ ∪ (A₅ ∪ (A₆ ∪ A₇))))
  have u₃ := measureReal_union_le (μ := μ) A₃ (A₄ ∪ (A₅ ∪ (A₆ ∪ A₇)))
  have u₄ := measureReal_union_le (μ := μ) A₄ (A₅ ∪ (A₆ ∪ A₇))
  have u₅ := measureReal_union_le (μ := μ) A₅ (A₆ ∪ A₇)
  have u₆ := measureReal_union_le (μ := μ) A₆ A₇
  have u₀ := measureReal_mono (μ := μ) hsub
  linarith

/-- **the probabilistic core**: the bound for the tested pencil in terms of the exceptional
probabilities of the five events -/
private lemma tested_core (hkl : l + 1 = k) (hkd : k ≤ d) (hA : Bl.A = Bk.A)
    (hfΩ : Bl.fΩ = Bk.fΩ) (horth : ∀ z, (Bk.frame z).transpose * Bk.frame z = 1)
    {Cb : ι → ℝ≥0∞} {ε Λk Λl lam1 C₁ c₁ C₂ c₂ C₄ c₄ C₅ c₅ e₀ : ℝ}
    (H₁ : ∀ (N : ℕ) (ρ : Measure Ω), IsProbabilityMeasure ρ → Bk.HeightBound Cb ρ →
      ∀ ν : Measure Zk, IsProbabilityMeasure ν →
      (∀ t : ℝ, ν.map (fun z => SL2.uSL t • z) = ν) → ν.map Bk.π = ρ →
      ν.real {z | ε * N < |Bk.c (SL2.aSL (-(N : ℝ))) z + N * Λk|} ≤ C₁ * Real.exp (-c₁ * N))
    (H₂ : ∀ (N : ℕ) (ρ : Measure Ω), IsProbabilityMeasure ρ →
      (∀ t : ℝ, ρ.map (fun x => SL2.uSL t • x) = ρ) → Bk.HeightBound Cb ρ →
      ρ.real {x | ε * N <
        |Real.log (extNormSq 1 (Bk.A (SL2.aSL (-(N : ℝ))) x)) / 2 - N * lam1|} ≤
        C₂ * Real.exp (-c₂ * N))
    (H₄ : ∀ (N : ℕ) (ν : Measure Zl), IsProbabilityMeasure ν →
      Bl.toGrowthSetup.toWalkSetup.Admissible Cb N ν →
      (unifShear.prod ν).real
        {p : ℝ × Zl | ε * N < |Bl.c (SL2.aSL N * SL2.uSL p.1) p.2 - N * Λl|} ≤
          C₄ * Real.exp (-c₄ * N))
    (H₅ : ∀ (N : ℕ) (ρ : Measure Ω), IsProbabilityMeasure ρ →
      (∀ t : ℝ, ρ.map (fun x => SL2.uSL t • x) = ρ) → Bk.HeightBound Cb ρ →
      ρ.real {x | ε * N <
        |Real.log (extNormSq l (Bk.A (SL2.aSL (-(N : ℝ))) x)) / 2 - N * Λl|} ≤
        C₅ * Real.exp (-c₅ * N))
    (m N R J : ℕ) (hR : R = m + N) (hRJ : R ≤ J)
    (he₂ : R * (Λl + ε) - 2 * m ≤ e₀)
    (hbig : Real.sqrt ((d.choose 1 : ℝ) ^ 2 * max Bk.Cu 1 * Real.exp (2 * Bk.Cc)) *
        (1 + Real.sqrt (k * max Bk.Cu 1 * (d.choose l : ℝ) ^ 2)) * Real.exp e₀ ≤
      Real.exp (m * (Λk - lam1 - 3 * ε) + N * (Λl - ε)))
    (ρ₀ : Measure Ω) [IsProbabilityMeasure ρ₀]
    (hρ₀ : ∀ t : ℝ, ρ₀.map (fun x => SL2.uSL t • x) = ρ₀) (hH : Bk.HeightBound Cb ρ₀)
    (ν : Measure Zk) [IsProbabilityMeasure ν]
    (hU : ∀ t : ℝ, ν.map (fun z => SL2.uSL t • z) = ν)
    (hνρ : ν.map Bk.π = ρ₀.map fun x => SL2.aSL (-(J : ℝ)) • x)
    (Θ : Zk → (Fin k → ℝ) × (Fin k → ℝ)) (hΘ : Measurable Θ)
    (hΘn : ∀ z, ‖(Θ z).1‖ + ‖(Θ z).2‖ = 1) :
    (ν.prod unifShear).real {p : Zk × ℝ |
      hypVolSq (Bk.A (SL2.aSL R * SL2.uSL p.2) (Bk.π p.1) * Bk.frame p.1)
        ((Θ p.1).1 + p.2 • (Θ p.1).2) < Real.exp (2 * e₀)} ≤
      2 * (0 + (0 + (C₅ * Real.exp (-c₅ * R) + (4 * Real.exp (-(ε * m)) +
        (C₂ * Real.exp (-c₂ * m) + (C₁ * Real.exp (-c₁ * m) +
          k * (C₄ * Real.exp (-c₄ * N)))))))) := by
  have hmJ : m ≤ J := by omega
  obtain ⟨η, hη⟩ : ∃ η : ℝ, η = Real.exp (-(2 * (m : ℝ))) := ⟨_, rfl⟩
  have hηabs : |η| ≤ 1 := by
    rw [hη, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
    have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    linarith
  -- measurability of the bad set
  have hBm : MeasurableSet {p : Zk × ℝ |
      hypVolSq (Bk.A (SL2.aSL R * SL2.uSL p.2) (Bk.π p.1) * Bk.frame p.1)
        ((Θ p.1).1 + p.2 • (Θ p.1).2) < Real.exp (2 * e₀)} := by
    have h := measurable_hypVolSq.comp
      ((measurable_transport Bk (SL2.aSL R) (measurable_snd (α := Zk) (β := ℝ))
        measurable_fst).prodMk (measurable_pencil measurable_snd measurable_fst hΘ))
    simp only [Function.comp_def] at h
    exact measurableSet_lt h measurable_const
  have hrand := randomise ν hBm hηabs
  have hreal : (ν.prod unifShear).real {p : Zk × ℝ |
      hypVolSq (Bk.A (SL2.aSL R * SL2.uSL p.2) (Bk.π p.1) * Bk.frame p.1)
        ((Θ p.1).1 + p.2 • (Θ p.1).2) < Real.exp (2 * e₀)} ≤
      2 * (unifShear.prod (ν.prod unifStep)).real {p : ℝ × (Zk × ℝ) | (p.2.1, p.2.2 + η * p.1) ∈
        {p : Zk × ℝ | hypVolSq (Bk.A (SL2.aSL R * SL2.uSL p.2) (Bk.π p.1) * Bk.frame p.1)
          ((Θ p.1).1 + p.2 • (Θ p.1).2) < Real.exp (2 * e₀)}} := by
    rw [measureReal_def, measureReal_def]
    have h2 := ENNReal.toReal_mono
      (ENNReal.mul_ne_top (by norm_num) (measure_ne_top _ _)) hrand
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofNat] at h2
  refine hreal.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  -- measurable coordinates on `ℝ × (Zk × ℝ)`
  have hz : Measurable fun p : ℝ × (Zk × ℝ) => p.2.1 := measurable_fst.comp measurable_snd
  have hbm : Measurable fun p : ℝ × (Zk × ℝ) => p.2.2 := measurable_snd.comp measurable_snd
  have hsm : Measurable fun p : ℝ × (Zk × ℝ) => p.2.2 + η * p.1 :=
    hbm.add (measurable_fst.const_mul η)
  have hxm : Measurable fun p : ℝ × (Zk × ℝ) => Bk.π p.2.1 := Bk.π_cont.measurable.comp hz
  -- the seven events
  have hE7 : MeasurableSet {p : ℝ × (Zk × ℝ) | p.1 ∉ Set.Icc (-1 : ℝ) 1} :=
    measurable_fst measurableSet_Icc.compl
  have hb7 : (unifShear.prod (ν.prod unifStep)).real
      {p : ℝ × (Zk × ℝ) | p.1 ∉ Set.Icc (-1 : ℝ) 1} ≤ 0 := by
    refine prod_real_le_right _ _ hE7 fun y => ?_
    have h0 : unifShear {t : ℝ | t ∉ Set.Icc (-1 : ℝ) 1} = 0 := ae_iff.1 ae_unifShear_mem
    exact le_of_eq (by rw [measureReal_def]; exact (ENNReal.toReal_eq_zero_iff _).2 (Or.inl h0))
  have hE6 : MeasurableSet {p : ℝ × (Zk × ℝ) | p.2.2 ∉ Set.Icc (-2 : ℝ) 2} :=
    hbm measurableSet_Icc.compl
  have hb6 : (unifShear.prod (ν.prod unifStep)).real
      {p : ℝ × (Zk × ℝ) | p.2.2 ∉ Set.Icc (-2 : ℝ) 2} ≤ 0 := by
    refine prod_real_le_left _ _ hE6 fun t => ?_
    refine prod_real_le_left _ _ (measurable_prodMk_left hE6) fun z => ?_
    have h0 : unifStep {b : ℝ | b ∉ Set.Icc (-2 : ℝ) 2} = 0 := ae_iff.1 ae_unifStep_mem
    exact le_of_eq (by rw [measureReal_def]; exact (ENNReal.toReal_eq_zero_iff _).2 (Or.inl h0))
  have hE5 : MeasurableSet {p : ℝ × (Zk × ℝ) |
      (d.choose l : ℝ) ^ 2 * Real.exp (2 * (R * (Λl + ε))) <
        sumSq l (Bk.A (SL2.aSL (-(R : ℝ)))
          (SL2.aSL R • SL2.uSL (p.2.2 + η * p.1) • Bk.π p.2.1))} :=
    measurableSet_lt measurable_const (measurable_backward_sumSq Bk l R hsm hxm)
  have hb5 : (unifShear.prod (ν.prod unifStep)).real {p : ℝ × (Zk × ℝ) |
      (d.choose l : ℝ) ^ 2 * Real.exp (2 * (R * (Λl + ε))) <
        sumSq l (Bk.A (SL2.aSL (-(R : ℝ)))
          (SL2.aSL R • SL2.uSL (p.2.2 + η * p.1) • Bk.π p.2.1))} ≤
      C₅ * Real.exp (-c₅ * R) := by
    refine prod_real_le_left _ _ hE5 fun t => ?_
    refine prod_real_le_right _ _ (measurable_prodMk_left hE5) fun b => ?_
    exact norm_fibre Bk l H₅ hRJ ρ₀ hρ₀ hH ν hνρ (b + η * t)
  have hE3 : MeasurableSet {p : ℝ × (Zk × ℝ) |
      ‖(Θ p.2.1).1 + p.2.2 • (Θ p.2.1).2‖ ≤ Real.exp (-(ε * m))} :=
    measurableSet_le (measurable_pencil hbm hz hΘ).norm measurable_const
  have hb3 : (unifShear.prod (ν.prod unifStep)).real {p : ℝ × (Zk × ℝ) |
      ‖(Θ p.2.1).1 + p.2.2 • (Θ p.2.1).2‖ ≤ Real.exp (-(ε * m))} ≤
      4 * Real.exp (-(ε * m)) := by
    refine prod_real_le_left _ _ hE3 fun t => ?_
    refine prod_real_le_left _ _ (measurable_prodMk_left hE3) fun z => ?_
    exact small_event _ _ (hΘn z) (Real.exp_pos _)
  have hE2 : MeasurableSet {p : ℝ × (Zk × ℝ) |
      (d.choose 1 : ℝ) ^ 2 * Real.exp (2 * (m * (lam1 + ε))) <
        sumSq 1 (Bk.A (SL2.aSL (-(m : ℝ))) (SL2.aSL m • SL2.uSL p.2.2 • Bk.π p.2.1))} :=
    measurableSet_lt measurable_const (measurable_backward_sumSq Bk 1 m hbm hxm)
  have hb2 : (unifShear.prod (ν.prod unifStep)).real {p : ℝ × (Zk × ℝ) |
      (d.choose 1 : ℝ) ^ 2 * Real.exp (2 * (m * (lam1 + ε))) <
        sumSq 1 (Bk.A (SL2.aSL (-(m : ℝ))) (SL2.aSL m • SL2.uSL p.2.2 • Bk.π p.2.1))} ≤
      C₂ * Real.exp (-c₂ * m) := by
    refine prod_real_le_left _ _ hE2 fun t => ?_
    refine prod_real_le_right _ _ (measurable_prodMk_left hE2) fun b => ?_
    exact norm_fibre Bk 1 H₂ hmJ ρ₀ hρ₀ hH ν hνρ b
  have hE1 : MeasurableSet {p : ℝ × (Zk × ℝ) | ε * m <
      |Bk.c (SL2.aSL (-(m : ℝ))) (SL2.aSL m • SL2.uSL p.2.2 • p.2.1) + m * Λk|} :=
    measurable_snd (measurableSet_vol_event Bk m ε Λk)
  have hb1 : (unifShear.prod (ν.prod unifStep)).real {p : ℝ × (Zk × ℝ) | ε * m <
      |Bk.c (SL2.aSL (-(m : ℝ))) (SL2.aSL m • SL2.uSL p.2.2 • p.2.1) + m * Λk|} ≤
      C₁ * Real.exp (-c₁ * m) := by
    refine prod_real_le_left _ _ hE1 fun t => ?_
    exact vol_event Bk H₁ hmJ ρ₀ hH ν hU hνρ
  have hQ : ∀ i : Fin k, Measurable fun y : Zk × ℝ =>
      Bk.A (SL2.aSL m * SL2.uSL y.2) (Bk.π y.1) * Bk.frame y.1 *
        hypFrame hkl ((Θ y.1).1 + y.2 • (Θ y.1).2) i := fun i =>
    measurable_matrix_mul
      (measurable_transport Bk (SL2.aSL m) (measurable_snd (α := Zk) (β := ℝ)) measurable_fst)
      ((measurable_hypFrame hkl i).comp (measurable_pencil measurable_snd measurable_fst hΘ))
  have hb4 : (unifShear.prod (ν.prod unifStep)).real (⋃ i : Fin k, {p : ℝ × (Zk × ℝ) |
      ε * N < |Bl.c (SL2.aSL N * SL2.uSL p.1)
        (Bl.ofFrame (SL2.aSL m • SL2.uSL p.2.2 • Bk.π p.2.1)
          (Bk.A (SL2.aSL m * SL2.uSL p.2.2) (Bk.π p.2.1) * Bk.frame p.2.1 *
            hypFrame hkl ((Θ p.2.1).1 + p.2.2 • (Θ p.2.1).2) i)) - N * Λl|}) ≤
      k * (C₄ * Real.exp (-c₄ * N)) := by
    refine (measureReal_iUnion_fintype_le _).trans ?_
    calc _ ≤ ∑ _i : Fin k, C₄ * Real.exp (-c₄ * N) :=
          Finset.sum_le_sum fun i _ =>
            second_event Bk Bl hfΩ H₄ (hR ▸ hRJ) ρ₀ hρ₀ hH ν hνρ _ (hQ i)
      _ = k * (C₄ * Real.exp (-c₄ * N)) := by simp
  refine real_le_of_subset_union _ ?_ hb7 hb6 hb5 hb3 hb2 hb1 hb4
  -- the good event
  intro p hp
  by_cases h7 : p.1 ∉ Set.Icc (-1 : ℝ) 1
  · exact Or.inl h7
  refine Or.inr ?_
  by_cases h6 : p.2.2 ∉ Set.Icc (-2 : ℝ) 2
  · exact Or.inl h6
  refine Or.inr ?_
  by_cases h5 : (d.choose l : ℝ) ^ 2 * Real.exp (2 * (R * (Λl + ε))) <
      sumSq l (Bk.A (SL2.aSL (-(R : ℝ)))
        (SL2.aSL R • SL2.uSL (p.2.2 + η * p.1) • Bk.π p.2.1))
  · exact Or.inl h5
  refine Or.inr ?_
  by_cases h3 : ‖(Θ p.2.1).1 + p.2.2 • (Θ p.2.1).2‖ ≤ Real.exp (-(ε * m))
  · exact Or.inl h3
  refine Or.inr ?_
  by_cases h2 : (d.choose 1 : ℝ) ^ 2 * Real.exp (2 * (m * (lam1 + ε))) <
      sumSq 1 (Bk.A (SL2.aSL (-(m : ℝ))) (SL2.aSL m • SL2.uSL p.2.2 • Bk.π p.2.1))
  · exact Or.inl h2
  refine Or.inr ?_
  by_cases h1 : ε * m <
      |Bk.c (SL2.aSL (-(m : ℝ))) (SL2.aSL m • SL2.uSL p.2.2 • p.2.1) + m * Λk|
  · exact Or.inl h1
  refine Or.inr ?_
  by_contra h4
  have h4' : ∀ i : Fin k, |Bl.c (SL2.aSL N * SL2.uSL p.1)
      (Bl.ofFrame (SL2.aSL m • SL2.uSL p.2.2 • Bk.π p.2.1)
        (Bk.A (SL2.aSL m * SL2.uSL p.2.2) (Bk.π p.2.1) * Bk.frame p.2.1 *
          hypFrame hkl ((Θ p.2.1).1 + p.2.2 • (Θ p.2.1).2) i)) - N * Λl| ≤ ε * N :=
    fun i => not_lt.1 fun hi => h4 (Set.mem_iUnion.2 ⟨i, hi⟩)
  have hw : ‖(Θ p.2.1).2‖ ≤ 1 := by
    have := hΘn p.2.1
    linarith [norm_nonneg (Θ p.2.1).1]
  rw [hη] at h5
  have hpw := pointwise_bound Bk Bl hkl hkd hA p.2.1 (horth p.2.1) (Θ p.2.1).1 (Θ p.2.1).2 hw
    m N R hR (not_not.1 h6) (not_not.1 h7) (not_lt.1 h1) (not_lt.1 h2) (not_le.1 h3) h4'
    (not_lt.1 h5) he₂ hbig
  have hp' : hypVolSq (Bk.A (SL2.aSL R * SL2.uSL (p.2.2 + η * p.1)) (Bk.π p.2.1) *
      Bk.frame p.2.1) ((Θ p.2.1).1 + (p.2.2 + η * p.1) • (Θ p.2.1).2) <
      Real.exp (2 * e₀) := hp
  rw [hη] at hp'
  exact absurd hp' (not_lt.2 hpw)

private lemma exp_bound_aux {C c c' : ℝ} {m n : ℕ} (hc : 0 ≤ c) (hcc : c ≤ c') (hmn : m ≤ n) :
    C * Real.exp (-c' * n) ≤ |C| * Real.exp (-c * m) := by
  have hmn' : (m : ℝ) ≤ n := by exact_mod_cast hmn
  have h0 : c * m ≤ c' * n := mul_le_mul hcc hmn' (Nat.cast_nonneg m) (hc.trans hcc)
  have h1 : Real.exp (-c' * n) ≤ Real.exp (-c * m) := Real.exp_le_exp.2 (by linarith)
  calc C * Real.exp (-c' * n) ≤ |C| * Real.exp (-c' * n) :=
        mul_le_mul_of_nonneg_right (le_abs_self C) (Real.exp_pos _).le
    _ ≤ |C| * Real.exp (-c * m) := mul_le_mul_of_nonneg_left h1 (abs_nonneg C)

/-- **Proposition 6.1, integrated bound for a tested pencil.**  Let `z` be a `k`-plane with law
`ν`, a `U`-invariant lift of `(a_{-J})_* ρ₀`, `J ≥ R = L m`, and let `v + s w` be a pencil of
covectors of the plane, chosen measurably and normalised by `‖v‖ + ‖w‖ = 1`.  The set of
`(z, s)`, `s` uniform in `[-1, 1]`, where the `(k-1)`-vector dual to `v + s w`, transported by
`a_R u_s`, has norm less than `e^{Λ_l R - D_loss m}`, has probability at most `C e^{-c m}`. -/
theorem two_interval_tested (hkl : l + 1 = k) (hkd : k ≤ d) (hA : Bl.A = Bk.A)
    (hfΩ : Bl.fΩ = Bk.fΩ)
    (horth : ∀ z, (Bk.frame z).transpose * Bk.frame z = 1)
    (Λk Λl lam1 : ℝ) (hratek : Bk.HasRate Λk) (hratel : Bl.HasRate Λl)
    (Cb : ι → ℝ≥0∞) (hCb : ∀ a, Cb a ≠ ∞)
    (hnorm1 : ∀ ε : ℝ, 0 < ε → ∃ C c : ℝ, 0 < c ∧ ∀ (N : ℕ) (ρ : Measure Ω),
      IsProbabilityMeasure ρ → (∀ t : ℝ, ρ.map (fun x => SL2.uSL t • x) = ρ) →
      Bk.HeightBound Cb ρ →
      ρ.real {x | ε * N <
        |Real.log (extNormSq 1 (Bk.A (SL2.aSL (-(N : ℝ))) x)) / 2 - N * lam1|} ≤
        C * Real.exp (-c * N))
    {Dloss : ℝ} (hD1 : lam1 - (Λk - Λl) < Dloss) (hD2 : Dloss < 2) (L : ℕ) (hL : 2 ≤ L) :
    ∃ C c : ℝ, 0 < c ∧ ∀ (m J : ℕ) (ρ₀ : Measure Ω), IsProbabilityMeasure ρ₀ →
      (∀ t : ℝ, ρ₀.map (fun x => SL2.uSL t • x) = ρ₀) → Bk.HeightBound Cb ρ₀ → L * m ≤ J →
      ∀ ν : Measure Zk, IsProbabilityMeasure ν →
      (∀ t : ℝ, ν.map (fun z => SL2.uSL t • z) = ν) →
      ν.map Bk.π = ρ₀.map (fun x => SL2.aSL (-(J : ℝ)) • x) →
      ∀ Θ : Zk → (Fin k → ℝ) × (Fin k → ℝ), Measurable Θ →
      (∀ z, ‖(Θ z).1‖ + ‖(Θ z).2‖ = 1) →
      (ν.prod unifShear).real {p : Zk × ℝ |
        hypVolSq (Bk.A (SL2.aSL ((L * m : ℕ) : ℝ) * SL2.uSL p.2) (Bk.π p.1) * Bk.frame p.1)
          ((Θ p.1).1 + p.2 • (Θ p.1).2) <
        Real.exp (2 * (Λl * (L * m : ℕ) - Dloss * m))} ≤ C * Real.exp (-c * m) := by
  have hld : l ≤ d := by omega
  obtain ⟨γ, hγ⟩ : ∃ γ : ℝ, γ = lam1 - (Λk - Λl) := ⟨_, rfl⟩
  rw [← hγ] at hD1
  have hL0 : (0 : ℝ) < (L : ℝ) + 2 := by positivity
  have hmin : 0 < min (Dloss - γ) (2 - Dloss) := lt_min (by linarith) (by linarith)
  -- the choice of `ε`
  obtain ⟨ε, hε, hε1⟩ : ∃ ε : ℝ, 0 < ε ∧
      ε * ((L : ℝ) + 2) * 3 = min (Dloss - γ) (2 - Dloss) :=
    ⟨min (Dloss - γ) (2 - Dloss) / (3 * ((L : ℝ) + 2)), by positivity, by field_simp⟩
  have hεa : ε * ((L : ℝ) + 2) * 3 ≤ Dloss - γ := hε1.le.trans (min_le_left _ _)
  have hεb : ε * ((L : ℝ) + 2) * 3 ≤ 2 - Dloss := hε1.le.trans (min_le_right _ _)
  have hεL0 : 0 < ε * ((L : ℝ) + 2) := by positivity
  -- the four probabilistic inputs
  obtain ⟨C₁, c₁, hc₁, H₁⟩ := Bk.backward_volume_bound Λk hratek hε Cb hCb
  obtain ⟨C₂, c₂, hc₂, H₂⟩ := hnorm1 ε hε
  obtain ⟨C₄, c₄, hc₄, H₄⟩ := Bl.toGrowthSetup.growth_single_shear Λl hratel hε Cb hCb
  obtain ⟨C₅, c₅, hc₅, H₅'⟩ := Bl.backward_norm_bound hld Λl hratel hε Cb hCb
  have H₅ : ∀ (N : ℕ) (ρ : Measure Ω), IsProbabilityMeasure ρ →
      (∀ t : ℝ, ρ.map (fun x => SL2.uSL t • x) = ρ) → Bk.HeightBound Cb ρ →
      ρ.real {x | ε * N <
        |Real.log (extNormSq l (Bk.A (SL2.aSL (-(N : ℝ))) x)) / 2 - N * Λl|} ≤
        C₅ * Real.exp (-c₅ * N) := by
    intro N ρ hρ hU hH
    have hH' : Bl.HeightBound Cb ρ := by
      intro s a
      rw [hfΩ]
      exact hH s a
    have h := H₅' N ρ hρ hU hH'
    rw [hA] at h
    exact h
  -- the constants
  obtain ⟨K, hK⟩ : ∃ K : ℝ,
      K = Real.sqrt ((d.choose 1 : ℝ) ^ 2 * max Bk.Cu 1 * Real.exp (2 * Bk.Cc)) *
        (1 + Real.sqrt (k * max Bk.Cu 1 * (d.choose l : ℝ) ^ 2)) := ⟨_, rfl⟩
  have hKpos : 0 < K := by
    have hd : 0 < d.choose 1 := Nat.choose_pos (by omega)
    have hCu : (0 : ℝ) < max Bk.Cu 1 := lt_max_of_lt_right one_pos
    have h1 : 0 < Real.sqrt ((d.choose 1 : ℝ) ^ 2 * max Bk.Cu 1 * Real.exp (2 * Bk.Cc)) :=
      Real.sqrt_pos.2 (by positivity)
    rw [hK]
    positivity
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = Dloss - γ - ε * ((L : ℝ) + 2) := ⟨_, rfl⟩
  have hδpos : 0 < δ := by
    rw [hδ]
    linarith
  obtain ⟨m₀, hm₀⟩ : ∃ m₀ : ℕ, Real.log K / δ ≤ m₀ := exists_nat_ge _
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = min (min c₁ c₂) (min ε (min c₄ c₅)) := ⟨_, rfl⟩
  have hcpos : 0 < c := by
    rw [hc]
    exact lt_min (lt_min hc₁ hc₂) (lt_min hε (lt_min hc₄ hc₅))
  have hcc₁ : c ≤ c₁ := by
    rw [hc]
    exact (min_le_left _ _).trans (min_le_left _ _)
  have hcc₂ : c ≤ c₂ := by
    rw [hc]
    exact (min_le_left _ _).trans (min_le_right _ _)
  have hccε : c ≤ ε := by
    rw [hc]
    exact (min_le_right _ _).trans (min_le_left _ _)
  have hcc₄ : c ≤ c₄ := by
    rw [hc]
    exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hcc₅ : c ≤ c₅ := by
    rw [hc]
    exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨2 * (|C₁| + |C₂| + 4 + k * |C₄| + |C₅|) + Real.exp (c * m₀), c, hcpos, ?_⟩
  intro m J ρ₀ hρ₀ hρ₀U hH hLJ ν hν hνU hνρ Θ hΘ hΘn
  have hexp : 0 < Real.exp (-c * m) := Real.exp_pos _
  have hCs : 0 ≤ 2 * (|C₁| + |C₂| + 4 + k * |C₄| + |C₅|) := by positivity
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  rw [add_mul]
  rcases lt_or_ge m m₀ with hm | hm
  · -- small `m`: the trivial bound
    have hm' : (m : ℝ) ≤ m₀ := by exact_mod_cast hm.le
    have h1 : (1 : ℝ) ≤ Real.exp (c * m₀) * Real.exp (-c * m) := by
      rw [← Real.exp_add]
      exact Real.one_le_exp (by nlinarith)
    have h2 := mul_nonneg hCs hexp.le
    exact measureReal_le_one.trans (by linarith)
  · obtain ⟨R, hR⟩ : ∃ R : ℕ, R = L * m := ⟨_, rfl⟩
    have hmR : 2 * m ≤ R := by
      rw [hR]
      exact Nat.mul_le_mul_right m hL
    obtain ⟨N, hN⟩ : ∃ N : ℕ, R = m + N := ⟨R - m, by omega⟩
    have hmN : m ≤ N := by omega
    have hmRle : m ≤ R := by omega
    have hRJ : R ≤ J := hR ▸ hLJ
    have hRr : (R : ℝ) = L * m := by
      rw [hR]
      push_cast
      ring
    have hNr : (N : ℝ) = L * m - m := by
      have h : (R : ℝ) = m + N := by
        rw [hN]
        push_cast
        ring
      linarith
    have hm' : (m₀ : ℝ) ≤ m := by exact_mod_cast hm
    have he₂ : R * (Λl + ε) - 2 * m ≤ Λl * R - Dloss * m := by
      have h : ε * L ≤ 2 - Dloss := by nlinarith
      have h' := mul_le_mul_of_nonneg_right h hm0
      rw [hRr]
      nlinarith
    have hlogK : Real.log K ≤ m * δ := by
      have h := (div_le_iff₀ hδpos).1 hm₀
      nlinarith
    have hbig : K * Real.exp (Λl * R - Dloss * m) ≤
        Real.exp (m * (Λk - lam1 - 3 * ε) + N * (Λl - ε)) := by
      have e : m * (Λk - lam1 - 3 * ε) + N * (Λl - ε) = m * δ + (Λl * R - Dloss * m) := by
        rw [hNr, hRr, hδ, hγ]
        ring
      rw [e, Real.exp_add]
      refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
      calc K = Real.exp (Real.log K) := (Real.exp_log hKpos).symm
        _ ≤ Real.exp (m * δ) := Real.exp_le_exp.2 hlogK
    rw [hK] at hbig
    have core := tested_core Bk Bl hkl hkd hA hfΩ horth H₁ H₂ H₄ H₅ m N R J hN hRJ he₂ hbig
      ρ₀ hρ₀U hH ν hνU hνρ Θ hΘ hΘn
    rw [← hR]
    have e₁ := exp_bound_aux (C := C₁) hcpos.le hcc₁ (le_refl m)
    have e₂ := exp_bound_aux (C := C₂) hcpos.le hcc₂ (le_refl m)
    have e₃ : Real.exp (-(ε * m)) ≤ Real.exp (-c * m) := by
      refine Real.exp_le_exp.2 ?_
      have := mul_le_mul_of_nonneg_right hccε hm0
      linarith
    have e₄ := mul_le_mul_of_nonneg_left (exp_bound_aux (C := C₄) hcpos.le hcc₄ hmN)
      (Nat.cast_nonneg k)
    have e₅ := exp_bound_aux (C := C₅) hcpos.le hcc₅ hmRle
    have e₆ : 0 ≤ Real.exp (c * m₀) * Real.exp (-c * m) := by positivity
    have e₇ : 2 * (|C₁| + |C₂| + 4 + k * |C₄| + |C₅|) * Real.exp (-c * m) =
        2 * (|C₅| * Real.exp (-c * m) + (4 * Real.exp (-c * m) +
          (|C₂| * Real.exp (-c * m) + (|C₁| * Real.exp (-c * m) +
            k * (|C₄| * Real.exp (-c * m)))))) := by ring
    rw [e₇]
    refine core.trans ?_
    linarith

end Main

end RationalBilliards
