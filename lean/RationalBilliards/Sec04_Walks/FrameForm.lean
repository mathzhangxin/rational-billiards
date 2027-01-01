/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec04_Walks.FrameSubst
import Mathlib.Analysis.Matrix.MeasurableSpace
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Topology.Algebra.Module.Cardinality
import Mathlib.Topology.Algebra.MvPolynomial

/-!
# A measurable family of bilinear forms with kernel the vanishing set

Let `Ψ : ℝ → Ω → frames` be a jointly measurable family of frames (`N × (m + k)` matrices).
For `x : Ω` we construct a positive semidefinite symmetric bilinear form `frameForm Ψ x` on the
polynomials on frames such that

* `x ↦ frameForm Ψ x f g` is measurable (`measurable_frameForm`), and
* `frameForm Ψ x f f = 0` iff `f` vanishes at every adapted frame of the flag of `Ψ ξ x` for
  almost every `ξ`, i.e. iff `f ∈ vanishSet volume (fun ξ => Ψ ξ x)`
  (`frameForm_self_eq_zero_iff`).

The form is a weighted `L²` inner product of the evaluations at adapted frames,

`frameForm Ψ x f g = ∫ w(ξ, c) f(Ψ ξ x · γ(c)) g(Ψ ξ x · γ(c)) dξ dc`,

where `c` runs through the parameter space `Par m k` of the adapted frame changes
`γ(c) = parFrame c = [[gh, y], [0, gl]]` (with *arbitrary* square blocks `gh`, `gl`) with
Lebesgue measure, and the weight `w = frameWeight` is a product of Gaussians in `ξ`, in `c` and in
the entries of the frame `Ψ ξ x · γ(c)`.  The last factor makes
`M ↦ exp(-‖M‖²) f(M) g(M)` bounded, so that the integrand is dominated by the integrable
Gaussian in `(ξ, c)`.

If the form vanishes at `f` then, for almost every `ξ`, the continuous function
`c ↦ f(Ψ ξ x · γ(c))` vanishes almost everywhere, hence everywhere (Lebesgue measure is positive
on open sets).  Conversely the frame changes with invertible blocks are dense among the `γ(c)`:
`gh + t`, `gl + t` are invertible for all but finitely many `t`.
-/

open MeasureTheory Matrix

namespace RationalBilliards

variable {N m k : ℕ}

/-! ### Polynomials are dominated by Gaussians -/

/-- A polynomial function is bounded by a multiple of `exp (a ‖v‖²)`, for every `a > 0`. -/
private lemma exists_abs_eval_le {σ : Type*} [Fintype σ] (h : MvPolynomial σ ℝ) :
    ∀ a : ℝ, 0 < a → ∃ C : ℝ, 0 ≤ C ∧ ∀ v : σ → ℝ,
      |MvPolynomial.eval v h| ≤ C * Real.exp (a * ∑ i, v i ^ 2) := by
  induction h using MvPolynomial.induction_on with
  | C c =>
    intro a ha
    refine ⟨|c|, abs_nonneg c, fun v => ?_⟩
    rw [MvPolynomial.eval_C]
    have h0 : 0 ≤ a * ∑ i, v i ^ 2 :=
      mul_nonneg ha.le (Finset.sum_nonneg fun i _ => sq_nonneg _)
    have h1 : 1 ≤ Real.exp (a * ∑ i, v i ^ 2) := Real.one_le_exp h0
    nlinarith [abs_nonneg c]
  | add p q hp hq =>
    intro a ha
    obtain ⟨C₁, hC₁, h₁⟩ := hp a ha
    obtain ⟨C₂, hC₂, h₂⟩ := hq a ha
    refine ⟨C₁ + C₂, add_nonneg hC₁ hC₂, fun v => ?_⟩
    rw [map_add, add_mul]
    exact (abs_add_le _ _).trans (add_le_add (h₁ v) (h₂ v))
  | mul_X p i hp =>
    intro a ha
    obtain ⟨C, hC, h₁⟩ := hp (a / 2) (half_pos ha)
    refine ⟨C * (1 + 2 / a), by positivity, fun v => ?_⟩
    rw [map_mul, MvPolynomial.eval_X, abs_mul]
    set S := ∑ i, v i ^ 2 with hSdef
    have hS : v i ^ 2 ≤ S :=
      Finset.single_le_sum (f := fun j => v j ^ 2) (fun j _ => sq_nonneg (v j))
        (Finset.mem_univ i)
    have hS0 : 0 ≤ S := (sq_nonneg _).trans hS
    have hvi : |v i| ≤ (1 + 2 / a) * Real.exp (a / 2 * S) := by
      have h1 : 1 + a / 2 * S ≤ Real.exp (a / 2 * S) := by
        linarith [Real.add_one_le_exp (a / 2 * S)]
      have h2 : |v i| ≤ 1 + v i ^ 2 := by
        nlinarith [sq_abs (v i), sq_nonneg (|v i| - 1)]
      have h3 : (1 + 2 / a) * (1 + a / 2 * S) = 1 + a / 2 * S + 2 / a + S := by
        field_simp
        ring
      have h4 : 0 ≤ a / 2 * S := by positivity
      have h5 : 0 ≤ 2 / a := by positivity
      calc |v i| ≤ (1 + 2 / a) * (1 + a / 2 * S) := by rw [h3]; linarith
        _ ≤ (1 + 2 / a) * Real.exp (a / 2 * S) := by gcongr
    have hexp : Real.exp (a * S) = Real.exp (a / 2 * S) * Real.exp (a / 2 * S) := by
      rw [← Real.exp_add]
      congr 1
      ring
    calc |MvPolynomial.eval v p| * |v i|
        ≤ (C * Real.exp (a / 2 * S)) * ((1 + 2 / a) * Real.exp (a / 2 * S)) :=
          mul_le_mul (h₁ v) hvi (abs_nonneg _) (by positivity)
      _ = C * (1 + 2 / a) * Real.exp (a * S) := by rw [hexp]; ring

/-! ### The parameter space and the weight -/

/-- The index set of the entries of the three blocks `gh`, `y`, `gl` of an adapted frame change
`[[gh, y], [0, gl]]`. -/
abbrev ParIdx (m k : ℕ) : Type :=
  Fin m × Fin m ⊕ Fin m × Fin k ⊕ Fin k × Fin k

/-- The parameter space of the adapted frame changes `[[gh, y], [0, gl]]`: the entries of the
three blocks.  It carries the Lebesgue measure `volume`. -/
abbrev Par (m k : ℕ) : Type :=
  ParIdx m k → ℝ

/-- The adapted frame change `[[gh, y], [0, gl]]` with the given entries. -/
def parFrame (c : Par m k) : Matrix (Fin m ⊕ Fin k) (Fin m ⊕ Fin k) ℝ :=
  frameChange (Matrix.of fun i j => c (Sum.inl (i, j)))
    (Matrix.of fun i j => c (Sum.inr (Sum.inl (i, j))))
    (Matrix.of fun i j => c (Sum.inr (Sum.inr (i, j))))

/-- The parameter of the adapted frame change with blocks `gh`, `y`, `gl`. -/
def parOf (gh : Matrix (Fin m) (Fin m) ℝ) (y : Matrix (Fin m) (Fin k) ℝ)
    (gl : Matrix (Fin k) (Fin k) ℝ) : Par m k :=
  Sum.elim (fun p => gh p.1 p.2) (Sum.elim (fun p => y p.1 p.2) fun p => gl p.1 p.2)

/-- The Gaussian weight `exp (-ξ²) exp (-‖c‖²)` on `ℝ × Par m k`. -/
noncomputable def parWeight (p : ℝ × Par m k) : ℝ :=
  Real.exp (-p.1 ^ 2) * ∏ i, Real.exp (-p.2 i ^ 2)

/-- The Gaussian damping factor `exp (-‖M‖²)` on frames. -/
noncomputable def frameDamp (M : Matrix (Fin N) (Fin m ⊕ Fin k) ℝ) : ℝ :=
  Real.exp (-∑ p : Fin N × (Fin m ⊕ Fin k), M p.1 p.2 ^ 2)

/-- The weight in the definition of `frameForm`: Gaussian in the parameters `p = (ξ, c)` and in
the entries of the frame `M * parFrame c`. -/
noncomputable def frameWeight (M : Matrix (Fin N) (Fin m ⊕ Fin k) ℝ) (p : ℝ × Par m k) : ℝ :=
  parWeight p * frameDamp (M * parFrame p.2)

lemma parWeight_pos (p : ℝ × Par m k) : 0 < parWeight p :=
  mul_pos (Real.exp_pos _) (Finset.prod_pos fun _ _ => Real.exp_pos _)

lemma frameDamp_pos (M : Matrix (Fin N) (Fin m ⊕ Fin k) ℝ) : 0 < frameDamp M :=
  Real.exp_pos _

/-- The weight is strictly positive. -/
lemma frameWeight_pos (M : Matrix (Fin N) (Fin m ⊕ Fin k) ℝ) (p : ℝ × Par m k) :
    0 < frameWeight M p :=
  mul_pos (parWeight_pos p) (frameDamp_pos _)

private lemma continuous_parWeight : Continuous (parWeight : ℝ × Par m k → ℝ) :=
  (Real.continuous_exp.comp (continuous_fst.pow 2).neg).mul
    (continuous_finsetProd _ fun i _ =>
      Real.continuous_exp.comp (((continuous_apply i).comp continuous_snd).pow 2).neg)

private lemma integrable_parWeight : Integrable (parWeight : ℝ × Par m k → ℝ) := by
  have h1 : Integrable (fun t : ℝ => Real.exp (-t ^ 2)) := by
    simpa using integrable_exp_neg_mul_sq one_pos
  have h2 : Integrable (fun c : Par m k => ∏ i, Real.exp (-c i ^ 2))
      (Measure.pi fun _ : ParIdx m k => (volume : Measure ℝ)) :=
    Integrable.fintype_prod (f := fun _ t => Real.exp (-t ^ 2)) fun _ => h1
  exact h1.mul_prod h2

/-! ### Continuity and measurability -/

private lemma continuous_frameEval (f : MvPolynomial (Fin N × (Fin m ⊕ Fin k)) ℝ) :
    Continuous fun M : Matrix (Fin N) (Fin m ⊕ Fin k) ℝ => frameEval M f :=
  (MvPolynomial.continuous_eval f).comp
    (continuous_pi fun p => continuous_id.matrix_elem p.1 p.2)

private lemma continuous_frameDamp :
    Continuous (frameDamp : Matrix (Fin N) (Fin m ⊕ Fin k) ℝ → ℝ) :=
  Real.continuous_exp.comp
    (continuous_finsetSum _ fun p _ => (continuous_id.matrix_elem p.1 p.2).pow 2).neg

private lemma continuous_parFrame :
    Continuous (parFrame : Par m k → Matrix (Fin m ⊕ Fin k) (Fin m ⊕ Fin k) ℝ) := by
  unfold parFrame frameChange
  exact Continuous.matrix_fromBlocks (continuous_matrix fun i j => continuous_apply _)
    (continuous_matrix fun i j => continuous_apply _) continuous_const
    (continuous_matrix fun i j => continuous_apply _)

/-- A continuous function of the frame `A a * parFrame (c a)` is measurable. -/
private lemma measurable_comp_mul_parFrame {α : Type*} [MeasurableSpace α]
    {F : Matrix (Fin N) (Fin m ⊕ Fin k) ℝ → ℝ} (hF : Continuous F)
    {A : α → Matrix (Fin N) (Fin m ⊕ Fin k) ℝ} (hA : Measurable A) {c : α → Par m k}
    (hc : Measurable c) : Measurable fun a => F (A a * parFrame (c a)) := by
  have hcont : Continuous fun q : (Fin N → (Fin m ⊕ Fin k) → ℝ) × Par m k =>
      F (Matrix.of q.1 * parFrame q.2) :=
    hF.comp (Continuous.matrix_mul continuous_fst (continuous_parFrame.comp continuous_snd))
  exact hcont.measurable.comp (hA.prodMk hc)

/-! ### The integrand -/

/-- The bounded factor of the integrand. -/
private noncomputable def kern (f g : MvPolynomial (Fin N × (Fin m ⊕ Fin k)) ℝ)
    (M : Matrix (Fin N) (Fin m ⊕ Fin k) ℝ) : ℝ :=
  frameDamp M * frameEval M f * frameEval M g

private lemma continuous_kern (f g : MvPolynomial (Fin N × (Fin m ⊕ Fin k)) ℝ) :
    Continuous (kern f g) :=
  (continuous_frameDamp.mul (continuous_frameEval f)).mul (continuous_frameEval g)

private lemma exists_abs_kern_le (f g : MvPolynomial (Fin N × (Fin m ⊕ Fin k)) ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ M, |kern f g M| ≤ C := by
  obtain ⟨C₁, hC₁, h₁⟩ := exists_abs_eval_le f (1 / 2) (by norm_num)
  obtain ⟨C₂, hC₂, h₂⟩ := exists_abs_eval_le g (1 / 2) (by norm_num)
  refine ⟨C₁ * C₂, mul_nonneg hC₁ hC₂, fun M => ?_⟩
  have e₁ := h₁ fun p => M p.1 p.2
  have e₂ := h₂ fun p => M p.1 p.2
  simp only [kern, frameDamp, frameEval, abs_mul, abs_of_pos (Real.exp_pos _)]
  set S := ∑ p : Fin N × (Fin m ⊕ Fin k), M p.1 p.2 ^ 2
  have hexp : Real.exp (-S) * (Real.exp (1 / 2 * S) * Real.exp (1 / 2 * S)) = 1 := by
    rw [← Real.exp_add, ← Real.exp_add]
    simp only [Real.exp_eq_one_iff]
    ring
  calc Real.exp (-S) * |MvPolynomial.eval (fun p => M p.1 p.2) f|
        * |MvPolynomial.eval (fun p => M p.1 p.2) g|
      ≤ Real.exp (-S) * (C₁ * Real.exp (1 / 2 * S)) * (C₂ * Real.exp (1 / 2 * S)) := by
        gcongr
    _ = C₁ * C₂ * (Real.exp (-S) * (Real.exp (1 / 2 * S) * Real.exp (1 / 2 * S))) := by ring
    _ = C₁ * C₂ := by rw [hexp, mul_one]

/-- The integrand in the definition of `flagForm`. -/
private noncomputable def integrand (Φ : ℝ → Matrix (Fin N) (Fin m ⊕ Fin k) ℝ)
    (f g : MvPolynomial (Fin N × (Fin m ⊕ Fin k)) ℝ) (p : ℝ × Par m k) : ℝ :=
  frameWeight (Φ p.1) p * frameEval (Φ p.1 * parFrame p.2) f *
    frameEval (Φ p.1 * parFrame p.2) g

private lemma integrand_eq (Φ : ℝ → Matrix (Fin N) (Fin m ⊕ Fin k) ℝ)
    (f g : MvPolynomial (Fin N × (Fin m ⊕ Fin k)) ℝ) (p : ℝ × Par m k) :
    integrand Φ f g p = parWeight p * kern f g (Φ p.1 * parFrame p.2) := by
  simp only [integrand, frameWeight, kern]
  ring

private lemma integrand_self_nonneg (Φ : ℝ → Matrix (Fin N) (Fin m ⊕ Fin k) ℝ)
    (f : MvPolynomial (Fin N × (Fin m ⊕ Fin k)) ℝ) (p : ℝ × Par m k) :
    0 ≤ integrand Φ f f p := by
  rw [integrand, mul_assoc]
  exact mul_nonneg (frameWeight_pos _ _).le (mul_self_nonneg _)

private lemma integrand_comm (Φ : ℝ → Matrix (Fin N) (Fin m ⊕ Fin k) ℝ)
    (f g : MvPolynomial (Fin N × (Fin m ⊕ Fin k)) ℝ) (p : ℝ × Par m k) :
    integrand Φ f g p = integrand Φ g f p := by
  simp only [integrand]
  ring

private lemma integrable_integrand {Φ : ℝ → Matrix (Fin N) (Fin m ⊕ Fin k) ℝ}
    (hΦ : Measurable Φ) (f g : MvPolynomial (Fin N × (Fin m ⊕ Fin k)) ℝ) :
    Integrable (integrand Φ f g) := by
  obtain ⟨C, hC, hb⟩ := exists_abs_kern_le f g
  have hm : Measurable (integrand Φ f g) := by
    have : integrand Φ f g = fun p => parWeight p * kern f g (Φ p.1 * parFrame p.2) :=
      funext (integrand_eq Φ f g)
    rw [this]
    exact continuous_parWeight.measurable.mul
      (measurable_comp_mul_parFrame (continuous_kern f g) (hΦ.comp measurable_fst)
        measurable_snd)
  refine Integrable.mono' (integrable_parWeight.mul_const C) hm.aestronglyMeasurable
    (Filter.Eventually.of_forall fun p => ?_)
  rw [integrand_eq, Real.norm_eq_abs, abs_mul, abs_of_pos (parWeight_pos p)]
  exact mul_le_mul_of_nonneg_left (hb _) (parWeight_pos p).le

private lemma integral_integrand_add_left {Φ : ℝ → Matrix (Fin N) (Fin m ⊕ Fin k) ℝ}
    (hΦ : Measurable Φ) (f₁ f₂ g : MvPolynomial (Fin N × (Fin m ⊕ Fin k)) ℝ) :
    ∫ p, integrand Φ (f₁ + f₂) g p =
      (∫ p, integrand Φ f₁ g p) + ∫ p, integrand Φ f₂ g p := by
  rw [← integral_add (integrable_integrand hΦ f₁ g) (integrable_integrand hΦ f₂ g)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
  simp only [integrand, frameEval, map_add]
  ring

private lemma integral_integrand_smul_left (Φ : ℝ → Matrix (Fin N) (Fin m ⊕ Fin k) ℝ)
    (c : ℝ) (f g : MvPolynomial (Fin N × (Fin m ⊕ Fin k)) ℝ) :
    ∫ p, integrand Φ (c • f) g p = c • ∫ p, integrand Φ f g p := by
  rw [smul_eq_mul, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
  simp only [integrand, frameEval, MvPolynomial.smul_eval]
  ring

/-! ### The form of a family of frames -/

open scoped Classical in
/-- The bilinear form of a measurable family of frames `Φ : ℝ → frames` (zero if `Φ` is not
measurable): a weighted `L²` inner product of the evaluations at the adapted frames of the
flags of the family. -/
noncomputable def flagForm (Φ : ℝ → Matrix (Fin N) (Fin m ⊕ Fin k) ℝ) :
    LinearMap.BilinForm ℝ (MvPolynomial (Fin N × (Fin m ⊕ Fin k)) ℝ) :=
  if hΦ : Measurable Φ then
    LinearMap.mk₂ ℝ (fun f g => ∫ p, integrand Φ f g p)
      (fun f₁ f₂ g => integral_integrand_add_left hΦ f₁ f₂ g)
      (fun c f g => integral_integrand_smul_left Φ c f g)
      (fun f g₁ g₂ => by
        simp only [integrand_comm Φ f]
        exact integral_integrand_add_left hΦ g₁ g₂ f)
      (fun c f g => by
        simp only [integrand_comm Φ f]
        exact integral_integrand_smul_left Φ c g f)
  else 0

private lemma flagForm_apply_aux {Φ : ℝ → Matrix (Fin N) (Fin m ⊕ Fin k) ℝ}
    (hΦ : Measurable Φ) (f g : MvPolynomial (Fin N × (Fin m ⊕ Fin k)) ℝ) :
    flagForm Φ f g = ∫ p, integrand Φ f g p := by
  rw [flagForm, dite_eq_left hΦ]
  rfl

theorem flagForm_self_nonneg (Φ : ℝ → Matrix (Fin N) (Fin m ⊕ Fin k) ℝ)
    (f : MvPolynomial (Fin N × (Fin m ⊕ Fin k)) ℝ) : 0 ≤ flagForm Φ f f := by
  by_cases hΦ : Measurable Φ
  · rw [flagForm_apply_aux hΦ]
    exact integral_nonneg fun p => integrand_self_nonneg Φ f p
  · simp [flagForm, hΦ]

theorem flagForm_symm (Φ : ℝ → Matrix (Fin N) (Fin m ⊕ Fin k) ℝ)
    (f g : MvPolynomial (Fin N × (Fin m ⊕ Fin k)) ℝ) : flagForm Φ f g = flagForm Φ g f := by
  by_cases hΦ : Measurable Φ
  · rw [flagForm_apply_aux hΦ, flagForm_apply_aux hΦ]
    exact integral_congr_ae (Filter.Eventually.of_forall fun p => integrand_comm Φ f g p)
  · simp [flagForm, hΦ]

/-! ### Frame changes with invertible blocks are dense -/

private lemma finite_not_isUnit_det {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    {t : ℝ | ¬ IsUnit (A + t • (1 : Matrix (Fin n) (Fin n) ℝ)).det}.Finite := by
  refine (Polynomial.finite_setOfPred_isRoot (Matrix.charpoly_monic (-A)).ne_zero).subset
    fun t ht => ?_
  have hs : Matrix.scalar (Fin n) t - -A = A + t • (1 : Matrix (Fin n) (Fin n) ℝ) := by
    rw [Matrix.scalar_apply, ← Matrix.smul_one_eq_diagonal]
    abel
  show Polynomial.eval t (-A).charpoly = 0
  rw [Matrix.eval_charpoly, hs]
  by_contra h
  exact ht (isUnit_iff_ne_zero.2 h)

/-- A polynomial vanishing at the frames `M * frameChange gh y gl` with invertible `gh`, `gl`
vanishes at all the frames `M * parFrame c`. -/
private lemma frameEval_mul_parFrame_eq_zero (M : Matrix (Fin N) (Fin m ⊕ Fin k) ℝ)
    (f : MvPolynomial (Fin N × (Fin m ⊕ Fin k)) ℝ)
    (h : ∀ (gh : Matrix (Fin m) (Fin m) ℝ) (y : Matrix (Fin m) (Fin k) ℝ)
      (gl : Matrix (Fin k) (Fin k) ℝ), IsUnit gh.det → IsUnit gl.det →
      frameEval (M * frameChange gh y gl) f = 0) (c : Par m k) :
    frameEval (M * parFrame c) f = 0 := by
  set gh : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun i j => c (Sum.inl (i, j)) with hgh
  set y : Matrix (Fin m) (Fin k) ℝ := Matrix.of fun i j => c (Sum.inr (Sum.inl (i, j))) with hy
  set gl : Matrix (Fin k) (Fin k) ℝ := Matrix.of fun i j => c (Sum.inr (Sum.inr (i, j)))
    with hgl
  set φ : ℝ → ℝ := fun t => frameEval (M * frameChange
    (gh + t • (1 : Matrix (Fin m) (Fin m) ℝ)) y
    (gl + t • (1 : Matrix (Fin k) (Fin k) ℝ))) f with hφ
  have hcont : Continuous φ := by
    refine (continuous_frameEval f).comp (continuous_const.matrix_mul ?_)
    unfold frameChange
    exact Continuous.matrix_fromBlocks (continuous_const.add (continuous_id.smul continuous_const))
      continuous_const continuous_const
      (continuous_const.add (continuous_id.smul continuous_const))
  have hfin := (finite_not_isUnit_det gh).union (finite_not_isUnit_det gl)
  have hdense := hfin.countable.dense_compl ℝ
  have hzero : φ = fun _ => 0 := by
    refine Continuous.ext_on hdense hcont continuous_const fun t ht => ?_
    simp only [Set.mem_compl_iff, Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at ht
    exact h _ _ _ ht.1 ht.2
  have h0 := congrFun hzero 0
  simp only [hφ, zero_smul, add_zero] at h0
  exact h0

/-- The kernel of `flagForm Φ` is the vanishing set of the family `Φ`. -/
theorem flagForm_self_eq_zero_iff {Φ : ℝ → Matrix (Fin N) (Fin m ⊕ Fin k) ℝ}
    (hΦ : Measurable Φ) (f : MvPolynomial (Fin N × (Fin m ⊕ Fin k)) ℝ) :
    flagForm Φ f f = 0 ↔ f ∈ vanishSet (volume : Measure ℝ) Φ := by
  rw [flagForm_apply_aux hΦ, integral_eq_zero_iff_of_nonneg
    (fun p => integrand_self_nonneg Φ f p) (integrable_integrand hΦ f f)]
  have hmeas : Measurable fun p : ℝ × Par m k => frameEval (Φ p.1 * parFrame p.2) f :=
    measurable_comp_mul_parFrame (continuous_frameEval f) (hΦ.comp measurable_fst)
      measurable_snd
  have hset : MeasurableSet {p : ℝ × Par m k | frameEval (Φ p.1 * parFrame p.2) f = 0} :=
    measurableSet_eq_fun hmeas measurable_const
  have h1 : (integrand Φ f f =ᵐ[volume] 0) ↔
      ∀ᵐ p : ℝ × Par m k, frameEval (Φ p.1 * parFrame p.2) f = 0 := by
    refine Filter.eventually_congr (Filter.Eventually.of_forall fun p => ?_)
    simp [integrand, (frameWeight_pos (Φ p.1) p).ne']
  rw [h1, Measure.volume_eq_prod, Measure.ae_prod_iff_ae_ae hset]
  change _ ↔ ∀ᵐ ξ ∂(volume : Measure ℝ), ∀ (gh : Matrix (Fin m) (Fin m) ℝ)
    (y : Matrix (Fin m) (Fin k) ℝ) (gl : Matrix (Fin k) (Fin k) ℝ), IsUnit gh.det →
      IsUnit gl.det → frameEval (Φ ξ * frameChange gh y gl) f = 0
  refine Filter.eventually_congr (Filter.Eventually.of_forall fun ξ => ?_)
  constructor
  · intro h gh y gl _ _
    have hc : Continuous fun c : Par m k => frameEval (Φ ξ * parFrame c) f :=
      (continuous_frameEval f).comp (continuous_const.matrix_mul continuous_parFrame)
    have hae : (fun c : Par m k => frameEval (Φ ξ * parFrame c) f) =ᵐ[volume]
        fun _ => (0 : ℝ) := h
    have h0 : (fun c : Par m k => frameEval (Φ ξ * parFrame c) f) = fun _ => (0 : ℝ) :=
      (Continuous.ae_eq_iff_eq (volume : Measure (Par m k)) hc continuous_const).1 hae
    exact congrFun h0 (parOf gh y gl)
  · intro h
    have hall : ∀ c : Par m k, frameEval (Φ ξ * parFrame c) f = 0 :=
      frameEval_mul_parFrame_eq_zero (Φ ξ) f h
    exact Filter.Eventually.of_forall hall

/-! ### The form of a family of frames depending on a parameter -/

variable {Ω : Type*}

/-- The bilinear form of the family of frames `ξ ↦ Ψ ξ x`, for a family `Ψ : ℝ → Ω → frames`
and a point `x : Ω`.  It is positive semidefinite and symmetric, measurable in `x`, and its
kernel is the vanishing set of the family `ξ ↦ Ψ ξ x`. -/
noncomputable def frameForm (Ψ : ℝ → Ω → Matrix (Fin N) (Fin m ⊕ Fin k) ℝ) (x : Ω) :
    LinearMap.BilinForm ℝ (MvPolynomial (Fin N × (Fin m ⊕ Fin k)) ℝ) :=
  flagForm fun ξ => Ψ ξ x

private lemma measurable_section [MeasurableSpace Ω]
    {Ψ : ℝ → Ω → Matrix (Fin N) (Fin m ⊕ Fin k) ℝ}
    (hΨ : Measurable fun p : ℝ × Ω => Ψ p.1 p.2) (x : Ω) : Measurable fun ξ => Ψ ξ x :=
  hΨ.comp (measurable_id.prodMk measurable_const)

/-- The forms `frameForm Ψ x` depend measurably on `x`. -/
theorem measurable_frameForm [MeasurableSpace Ω]
    {Ψ : ℝ → Ω → Matrix (Fin N) (Fin m ⊕ Fin k) ℝ}
    (hΨ : Measurable fun p : ℝ × Ω => Ψ p.1 p.2)
    (f g : MvPolynomial (Fin N × (Fin m ⊕ Fin k)) ℝ) :
    Measurable fun x => frameForm Ψ x f g := by
  have hm : Measurable fun q : Ω × (ℝ × Par m k) =>
      parWeight q.2 * kern f g (Ψ q.2.1 q.1 * parFrame q.2.2) :=
    (continuous_parWeight.measurable.comp measurable_snd).mul
      (measurable_comp_mul_parFrame (continuous_kern f g)
        (hΨ.comp (measurable_snd.fst.prodMk measurable_fst)) measurable_snd.snd)
  have h1 : (fun x => frameForm Ψ x f g) = fun x => ∫ p : ℝ × Par m k,
      (fun q : Ω × (ℝ × Par m k) =>
        parWeight q.2 * kern f g (Ψ q.2.1 q.1 * parFrame q.2.2)) (x, p) := by
    funext x
    rw [frameForm, flagForm_apply_aux (measurable_section hΨ x)]
    exact integral_congr_ae (Filter.Eventually.of_forall fun p => integrand_eq _ f g p)
  rw [h1]
  exact hm.stronglyMeasurable.integral_prod_right'.measurable

/-- The forms `frameForm Ψ x` are positive semidefinite. -/
theorem frameForm_self_nonneg (Ψ : ℝ → Ω → Matrix (Fin N) (Fin m ⊕ Fin k) ℝ) (x : Ω)
    (f : MvPolynomial (Fin N × (Fin m ⊕ Fin k)) ℝ) : 0 ≤ frameForm Ψ x f f :=
  flagForm_self_nonneg _ f

/-- The forms `frameForm Ψ x` are symmetric. -/
theorem frameForm_symm (Ψ : ℝ → Ω → Matrix (Fin N) (Fin m ⊕ Fin k) ℝ) (x : Ω)
    (f g : MvPolynomial (Fin N × (Fin m ⊕ Fin k)) ℝ) :
    frameForm Ψ x f g = frameForm Ψ x g f :=
  flagForm_symm _ f g

/-- The kernel of `frameForm Ψ x` is the set of the polynomials vanishing at all adapted frames
of almost every flag of the family `ξ ↦ Ψ ξ x`. -/
theorem frameForm_self_eq_zero_iff [MeasurableSpace Ω]
    {Ψ : ℝ → Ω → Matrix (Fin N) (Fin m ⊕ Fin k) ℝ}
    (hΨ : Measurable fun p : ℝ × Ω => Ψ p.1 p.2) (x : Ω)
    (f : MvPolynomial (Fin N × (Fin m ⊕ Fin k)) ℝ) :
    frameForm Ψ x f f = 0 ↔ f ∈ vanishSet (volume : Measure ℝ) (fun ξ => Ψ ξ x) :=
  flagForm_self_eq_zero_iff (measurable_section hΨ x) f

end RationalBilliards
