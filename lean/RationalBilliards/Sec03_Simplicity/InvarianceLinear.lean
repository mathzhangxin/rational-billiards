/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec03_Simplicity.InvarianceLemma
import RationalBilliards.Sec03_Simplicity.SphereAction

/-!
# The invariance lemma (Lemma 3.2) for linear cocycles

`Sec03_Simplicity/InvarianceLemma.lean` proves Lemma 3.2 of the paper for a cocycle of Lipschitz
maps of a compact
metric space with polynomial covering numbers.  Here we specialise it to the situation of the
paper: a linear cocycle, written in measurable frames as matrices `Dd t x`, `Dh s x` over the
diagonal flow `d_t` and the unipotent flow `h_s`, acting on the projectivized fibres.

A probability measure on the projective space `ℙ(ℝ^q)` is represented by a probability measure on
the unit sphere `Sph q`, and the projective action of a matrix `M` by `sphAct M`
(`u ↦ M u / ‖M u‖`).  The Lipschitz constant of `sphAct M` is at most twice the condition number
`absSum M * absSum M⁻¹` (`lipschitzWith_sphAct`), so that

* a uniform bound for the condition numbers of `Dh s x`, `0 ≤ s ≤ 1`, gives the uniform Lipschitz
  bound along the unipotent flow, and
* subexponential growth of the condition numbers of `Dd (t_j) x` gives the subexponential growth
  of the Lipschitz constants along the diagonal flow.

Main declarations:

* `LinearInvarianceSetup` — the setting;
* `LinearInvarianceSetup.toInvarianceSetup` — the associated `InvarianceSetup Ω (Sph q)`;
* `LinearInvarianceSetup.invariance` — Lemma 3.2: a `d_t`-equivariant measurable family of
  probability measures on the projectivized fibres is `h_s`-equivariant.
-/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal

namespace RationalBilliards

/-- The setting of Lemma 3.2 of the paper for a linear cocycle, written in measurable frames:
a probability space with a measure-preserving diagonal flow `d` and unipotent flow `h`,
`d_t h_s d_{-t} = h_{e^{2t} s}`, and matrices `Dd t x`, `Dh s x` of a cocycle over these flows. -/
structure LinearInvarianceSetup (Ω : Type*) [MeasurableSpace Ω] (q : ℕ) where
  /-- the base probability measure -/
  μ : Measure Ω
  prob : IsProbabilityMeasure μ
  /-- the diagonal flow -/
  d : ℝ → Ω → Ω
  /-- the unipotent flow -/
  h : ℝ → Ω → Ω
  d_pres : ∀ t, MeasurePreserving (d t) μ μ
  d_zero : ∀ x, d 0 x = x
  d_add : ∀ t t' x, d (t + t') x = d t (d t' x)
  h_meas : Measurable fun p : ℝ × Ω => h p.1 p.2
  h_pres : ∀ s, MeasurePreserving (h s) μ μ
  h_zero : ∀ x, h 0 x = x
  h_add : ∀ s s' x, h (s + s') x = h s (h s' x)
  comm : ∀ t s x, d t (h s x) = h (Real.exp (2 * t) * s) (d t x)
  /-- the matrix of the cocycle over `d t` at `x` -/
  Dd : ℝ → Ω → Matrix (Fin q) (Fin q) ℝ
  /-- the matrix of the cocycle over `h s` at `x` -/
  Dh : ℝ → Ω → Matrix (Fin q) (Fin q) ℝ
  Dd_meas : ∀ t, Measurable (Dd t)
  Dh_meas : Measurable fun p : ℝ × Ω => Dh p.1 p.2
  Dd_det : ∀ t x, IsUnit (Dd t x).det
  Dh_zero : ∀ x, Dh 0 x = 1
  Dh_add : ∀ s s' x, Dh (s + s') x = Dh s (h s' x) * Dh s' x
  D_comm : ∀ t s x, Dd t (h s x) * Dh s x = Dh (Real.exp (2 * t) * s) (d t x) * Dd t x
  /-- a bound for the condition numbers along the unipotent flow -/
  K : ℝ
  Dh_cond : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ x, absSum (Dh s x) * absSum (Dh (-s) (h s x)) ≤ K
  /-- subexponential growth of the condition numbers along the diagonal flow -/
  Dd_sub : ∀ᵐ x ∂μ, Tendsto (fun j : ℕ =>
    Real.log (absSum (Dd (tj j) x) * absSum (Dd (tj j) x)⁻¹) / j) atTop (𝓝 0)
  /-- the family of probability measures on the (spheres of the) fibres -/
  ν : ProbabilityTheory.Kernel Ω (Sph q)
  markov : ProbabilityTheory.IsMarkovKernel ν
  ν_equiv : ∀ j : ℕ, ∀ᵐ x ∂μ, (ν x).map (sphAct (Dd (tj j) x)) = ν (d (tj j) x)

attribute [instance] LinearInvarianceSetup.prob LinearInvarianceSetup.markov

/-- `absSum` is measurable. -/
private lemma measurable_absSum {q : ℕ} :
    Measurable (absSum : Matrix (Fin q) (Fin q) ℝ → ℝ) := by
  unfold absSum
  exact Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ =>
    continuous_abs.measurable.comp (Matrix.measurable_apply (i := i) (j := j))

/-- The inverse of a real matrix is a measurable function of the matrix. -/
private lemma measurable_matrix_inv {q : ℕ} :
    Measurable fun M : Matrix (Fin q) (Fin q) ℝ => M⁻¹ := by
  refine Measurable.of_eval_matrix _ fun i j => ?_
  have hdet : Measurable fun M : Matrix (Fin q) (Fin q) ℝ => M.det :=
    (continuous_id.matrix_det).measurable
  have hadj : Measurable fun M : Matrix (Fin q) (Fin q) ℝ => M.adjugate :=
    (continuous_id.matrix_adjugate).measurable
  have e : (fun M : Matrix (Fin q) (Fin q) ℝ => M⁻¹ i j) =
      fun M => (M.det)⁻¹ * M.adjugate i j := by
    funext M
    rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv']
  rw [e]
  exact hdet.inv.mul (hadj.eval_matrix (i := i) (j := j))

/-- `log (2 c)` and `log c` differ by at most `log 2`, for every real `c`. -/
private lemma abs_log_two_mul_sub_le (c : ℝ) :
    |Real.log (2 * c) - Real.log c| ≤ Real.log 2 := by
  have h2 : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
  rcases eq_or_ne c 0 with rfl | hc
  · simpa using h2
  · rw [Real.log_mul two_ne_zero hc, add_sub_cancel_right, abs_of_nonneg h2]

namespace LinearInvarianceSetup

variable {Ω : Type*} [MeasurableSpace Ω] {q : ℕ} (S : LinearInvarianceSetup Ω q)

/-- `Dh (-s) (h s x)` is a left inverse of `Dh s x`. -/
lemma Dh_neg_mul (s : ℝ) (x : Ω) : S.Dh (-s) (S.h s x) * S.Dh s x = 1 := by
  rw [← S.Dh_add, neg_add_cancel, S.Dh_zero]

/-- The matrices of the cocycle along the unipotent flow are invertible. -/
lemma Dh_det (s : ℝ) (x : Ω) : IsUnit (S.Dh s x).det :=
  Matrix.isUnit_det_of_left_inverse (S.Dh_neg_mul s x)

/-- The logarithmic Lipschitz bound along the diagonal flow: the logarithm of twice the
condition number of `Dd (t_j) x`. -/
private noncomputable def Ld (j : ℕ) (x : Ω) : ℝ :=
  Real.log (2 * absSum (S.Dd (tj j) x) * absSum (S.Dd (tj j) x)⁻¹)

private lemma Ld_meas (j : ℕ) : Measurable (S.Ld j) := by
  unfold Ld
  have h1 : Measurable fun x => absSum (S.Dd (tj j) x) := measurable_absSum.comp (S.Dd_meas _)
  have h2 : Measurable fun x => absSum (S.Dd (tj j) x)⁻¹ :=
    measurable_absSum.comp (measurable_matrix_inv.comp (S.Dd_meas _))
  exact Real.measurable_log.comp ((measurable_const.mul h1).mul h2)

private lemma Ld_sub : ∀ᵐ x ∂S.μ, Tendsto (fun j : ℕ => S.Ld j x / j) atTop (𝓝 0) := by
  filter_upwards [S.Dd_sub] with x hx
  -- the difference with the hypothesis is bounded by `log 2 / j`
  have hdiff : Tendsto (fun j : ℕ => (S.Ld j x -
      Real.log (absSum (S.Dd (tj j) x) * absSum (S.Dd (tj j) x)⁻¹)) / j) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun j => ?_)
      (tendsto_const_div_atTop_nhds_zero_nat (Real.log 2))
    rw [Real.norm_eq_abs, abs_div, Nat.abs_cast]
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg j)
    unfold Ld
    rw [mul_assoc]
    exact abs_log_two_mul_sub_le _
  have hsum := hdiff.add hx
  rw [add_zero] at hsum
  refine hsum.congr fun j => ?_
  rw [← add_div, sub_add_cancel]

/-- The setting of the general invariance lemma associated with a linear cocycle: the fibre maps
are the projective actions `sphAct` of the matrices of the cocycle on the unit sphere. -/
noncomputable def toInvarianceSetup : InvarianceSetup Ω (Sph q) where
  μ := S.μ
  prob := S.prob
  d := S.d
  h := S.h
  d_pres := S.d_pres
  d_zero := S.d_zero
  d_add := S.d_add
  h_meas := S.h_meas
  h_pres := S.h_pres
  h_zero := S.h_zero
  h_add := S.h_add
  comm := S.comm
  φd t x := sphAct (S.Dd t x)
  φh s x := sphAct (S.Dh s x)
  φd_meas t := measurable_sphAct.comp (((S.Dd_meas t).comp measurable_fst).prodMk measurable_snd)
  φh_meas := measurable_sphAct.comp
    ((S.Dh_meas.comp (measurable_fst.prodMk measurable_snd.fst)).prodMk measurable_snd.snd)
  φh_zero x y := by rw [S.Dh_zero, sphAct_one]
  φh_add s s' x y := by rw [S.Dh_add, sphAct_mul (S.Dh_det _ _) (S.Dh_det _ _)]
  φ_comm t s x y := by
    rw [← sphAct_mul (S.Dd_det _ _) (S.Dh_det _ _), ← sphAct_mul (S.Dh_det _ _) (S.Dd_det _ _),
      S.D_comm]
  K := Real.toNNReal (2 * S.K)
  φh_lip s hs x := by
    refine (lipschitzWith_sphAct (S.Dh_neg_mul s x)).weaken (Real.toNNReal_le_toNNReal ?_)
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (S.Dh_cond s hs x) zero_le_two
  Ld := S.Ld
  Ld_meas := S.Ld_meas
  φd_lip j x :=
    (lipschitzWith_sphAct (Matrix.nonsing_inv_mul _ (S.Dd_det (tj j) x))).weaken
      (Real.toNNReal_le_toNNReal (Real.le_exp_log _))
  Ld_sub := S.Ld_sub
  ν := S.ν
  markov := S.markov
  ν_equiv := S.ν_equiv

/-- **Lemma 3.2 (Invariance), linear form.** If the condition numbers of the cocycle are
uniformly bounded along `h_s`, `0 ≤ s ≤ 1`, and grow subexponentially along `d_t`, then any
measurable family of probability measures on the projectivized fibres that is equivariant under
`d_t` is equivariant under `h_s`. -/
theorem invariance :
    ∀ s : ℝ, ∀ᵐ x ∂S.μ, (S.ν x).map (sphAct (S.Dh s x)) = S.ν (S.h s x) :=
  S.toInvarianceSetup.invariance_lemma (sph_polyCover q)

end LinearInvarianceSetup

end RationalBilliards
