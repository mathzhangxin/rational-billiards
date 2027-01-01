/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec02_Criterion.CircleMeasure
import RationalBilliards.Sec03_Simplicity.InvarianceLinear
import RationalBilliards.Sec03_Simplicity.Basic

/-!
# Section 3: equivariance of the measures `β` under the lower triangular group

In the setting of `SimplicitySetup`, `κ x` is a family of probability measures on `ℙ(L/H)`,
equivariant under the diagonal flow `a_t` and the centre `-1`, and
`β x = T(F_x, F'_x)_* κ x` is its image on `ℙ((L'/H')^*)` under the pairing `τ x` between `L/H`
and `L'/H'`.  The natural cocycle on `(L'/H')^*` is the inverse transpose
`E' g x = (D' g x)⁻¹ᵀ` of the quotient cocycle `D'` on `L'/H'`; it is defined over the lower
triangular group.

* `SimplicitySetup.β_a`, `SimplicitySetup.β_neg`: `β` is equivariant under `a_t` and `-1`.  This
  follows from the transformation rule `τ x = c • (D(g, x)ᵀ * τ (g x) * D'(g, x))` of the pairing
  under diagonal elements (`τ_diag`): `τ (g x)ᵀ * D(g, x) = c⁻¹ • (E'(g, x) * (τ x)ᵀ)`, and the
  scalar `c⁻¹` acts trivially on antipodally symmetric measures.
* `SimplicitySetup.linUbar`: the data of Lemma 3.2 (`LinearInvarianceSetup`) for the cocycle `E'`
  over the flows `a_{-t}` and `ū_s` (note `a_{-t} ū_s a_t = ū_{e^{2t} s}`), with the family `β`.
* `SimplicitySetup.β_ubar`: by Lemma 3.2, `β` is equivariant under the unipotent flow `ū_s`.
* `SimplicitySetup.β_tri`: hence `β` is equivariant under the whole lower triangular group.
-/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped MatrixGroups

namespace RationalBilliards

/-! ### The sphere action and scalars -/

section Sphere

variable {q : ℕ}

private lemma measurable_sphAct_fixed (M : Matrix (Fin q) (Fin q) ℝ) : Measurable (sphAct M) :=
  measurable_sphAct.comp measurable_prodMk_left

/-- Positive scalars act trivially on the sphere. -/
private lemma sphAct_smul_pos {c : ℝ} (hc : 0 < c) (M : Matrix (Fin q) (Fin q) ℝ) (u : Sph q) :
    sphAct (c • M) u = sphAct M u := by
  by_cases h : M.mulVec (u : Fin q → ℝ) = 0
  · simp [sphAct, Matrix.smul_mulVec, h]
  · have h' : (c • M).mulVec (u : Fin q → ℝ) ≠ 0 := by
      rw [Matrix.smul_mulVec]
      exact smul_ne_zero hc.ne' h
    apply Subtype.ext
    rw [sphAct_coe_of_ne h', sphAct_coe_of_ne h, Matrix.smul_mulVec, norm_smul,
      Real.norm_of_nonneg hc.le, smul_smul, mul_inv, mul_right_comm, inv_mul_cancel₀ hc.ne',
      one_mul]

private lemma isUnit_det_neg_one : IsUnit (-1 : Matrix (Fin q) (Fin q) ℝ).det :=
  Matrix.isUnit_det_of_left_inverse (B := -1) (by simp)

/-- Composition of the push-forwards under the actions of invertible matrices. -/
private lemma map_sphAct_map {M N : Matrix (Fin q) (Fin q) ℝ} (hM : IsUnit M.det)
    (hN : IsUnit N.det) (ν : Measure (Sph q)) :
    (ν.map (sphAct N)).map (sphAct M) = ν.map (sphAct (M * N)) := by
  rw [Measure.map_map (measurable_sphAct_fixed M) (measurable_sphAct_fixed N)]
  congr 1
  funext u
  exact (sphAct_mul hM hN u).symm

/-- On antipodally symmetric measures, `-M` acts as `M`. -/
private lemma map_sphAct_neg {M : Matrix (Fin q) (Fin q) ℝ} (hM : IsUnit M.det)
    {ν : Measure (Sph q)} (hν : ν.map (sphAct (-1 : Matrix (Fin q) (Fin q) ℝ)) = ν) :
    ν.map (sphAct (-M)) = ν.map (sphAct M) := by
  have e : -M = M * (-1) := by rw [Matrix.mul_neg, Matrix.mul_one]
  rw [e, ← map_sphAct_map hM isUnit_det_neg_one, hν]

/-- On antipodally symmetric measures, nonzero scalars act trivially. -/
private lemma map_sphAct_smul {c : ℝ} (hc : c ≠ 0) {M : Matrix (Fin q) (Fin q) ℝ}
    (hM : IsUnit M.det) {ν : Measure (Sph q)}
    (hν : ν.map (sphAct (-1 : Matrix (Fin q) (Fin q) ℝ)) = ν) :
    ν.map (sphAct (c • M)) = ν.map (sphAct M) := by
  rcases lt_or_gt_of_ne hc with h | h
  · have e : c • M = (-c) • (-M) := by rw [smul_neg, neg_smul, neg_neg]
    have e' : sphAct ((-c) • (-M)) = sphAct (-M) := funext (sphAct_smul_pos (neg_pos.2 h) _)
    rw [e, e', map_sphAct_neg hM hν]
  · have e' : sphAct (c • M) = sphAct M := funext (sphAct_smul_pos h _)
    rw [e']

private lemma absSum_transpose (M : Matrix (Fin q) (Fin q) ℝ) :
    absSum M.transpose = absSum M := by
  unfold absSum
  simp only [Matrix.transpose_apply]
  exact Finset.sum_comm

end Sphere

/-! ### Entries of the generators -/

namespace SL2

private lemma aSL_apply_one_zero (t : ℝ) : (aSL t).1 1 0 = 0 := by simp [aSL, a]

private lemma aSL_apply_zero_one (t : ℝ) : (aSL t).1 0 1 = 0 := by simp [aSL, a]

private lemma ubarSL_apply_zero_one (s : ℝ) : (ubarSL s).1 0 1 = 0 := by simp [ubarSL, ubar]

private lemma neg_one_apply_one_zero : (-1 : SL(2, ℝ)).1 1 0 = 0 := by simp

private lemma neg_one_apply_zero_one : (-1 : SL(2, ℝ)).1 0 1 = 0 := by simp

private lemma aSL_mul_ubarSL_apply_zero_one (t s : ℝ) : (aSL t * ubarSL s).1 0 1 = 0 := by
  rw [aSL_mul_ubarSL_val]
  simp

end SL2

namespace SimplicitySetup

variable {N m k : ℕ} {Ω : Type*} [MeasurableSpace Ω] [MulAction SL(2, ℝ) Ω]
  (S : SimplicitySetup Ω N m k)

/-! ### The cocycle on `(L'/H')^*` -/

/-- the inverse transpose of the quotient cocycle on `L'/H'`: the cocycle on `(L'/H')^*` -/
noncomputable def E' (g : SL(2, ℝ)) (x : Ω) : Matrix (Fin k) (Fin k) ℝ :=
  ((S.D' g x)⁻¹).transpose

lemma E'_det (g : SL(2, ℝ)) (hg : g.1 0 1 = 0) (x : Ω) : IsUnit (S.E' g x).det := by
  rw [E', Matrix.det_transpose]
  exact Matrix.isUnit_nonsing_inv_det _ (S.D'_det g hg x)

lemma E'_one (x : Ω) : S.E' 1 x = 1 := by
  rw [E', S.D'_one, inv_one, Matrix.transpose_one]

/-- `E'` is a cocycle over the lower triangular group. -/
lemma E'_mul (g h : SL(2, ℝ)) (hg : g.1 0 1 = 0) (hh : h.1 0 1 = 0) (x : Ω) :
    S.E' (g * h) x = S.E' g (h • x) * S.E' h x := by
  rw [E', E', E', S.D'_mul g h hg hh, Matrix.mul_inv_rev, Matrix.transpose_mul]

/-- The inverse of `E'` is the transpose of `D'`. -/
lemma E'_inv (g : SL(2, ℝ)) (hg : g.1 0 1 = 0) (x : Ω) :
    (S.E' g x)⁻¹ = (S.D' g x).transpose := by
  have h : IsUnit (S.D' g x).transpose.det := by
    rw [Matrix.det_transpose]
    exact S.D'_det g hg x
  rw [E', Matrix.transpose_nonsing_inv, Matrix.nonsing_inv_nonsing_inv _ h]

/-- `E'` and `D'` have the same condition numbers. -/
lemma absSum_E'_mul (g : SL(2, ℝ)) (hg : g.1 0 1 = 0) (x : Ω) :
    absSum (S.E' g x) * absSum (S.E' g x)⁻¹ = absSum (S.D' g x) * absSum (S.D' g x)⁻¹ := by
  rw [S.E'_inv g hg, E', absSum_transpose, absSum_transpose, mul_comm]

private lemma D'_ubar_neg_mul (s : ℝ) (x : Ω) :
    S.D' (SL2.ubarSL (-s)) (SL2.ubarSL s • x) * S.D' (SL2.ubarSL s) x = 1 := by
  rw [← S.D'_mul _ _ (SL2.ubarSL_apply_zero_one _) (SL2.ubarSL_apply_zero_one _),
    SL2.ubarSL_mul, neg_add_cancel, SL2.ubarSL_zero, S.D'_one]

private lemma E'_ubar (s : ℝ) (x : Ω) :
    S.E' (SL2.ubarSL s) x = (S.D' (SL2.ubarSL (-s)) (SL2.ubarSL s • x)).transpose := by
  rw [E', Matrix.inv_eq_left_inv (S.D'_ubar_neg_mul s x)]

private lemma E'_ubar_neg (s : ℝ) (x : Ω) :
    S.E' (SL2.ubarSL (-s)) (SL2.ubarSL s • x) = (S.D' (SL2.ubarSL s) x).transpose := by
  rw [E', Matrix.inv_eq_right_inv (S.D'_ubar_neg_mul s x)]

private lemma D'_ubar_neg (s : ℝ) (x : Ω) (hr : x ∈ S.reg') :
    S.D' (SL2.ubarSL (-s)) (SL2.ubarSL s • x) =
      qCoc (S.A (SL2.ubarSL (-s)) (SL2.ubarSL s • x)) (S.Φ' (SL2.ubarSL s • x)) (S.Φ' x) := by
  have hx : SL2.ubarSL (-s) • SL2.ubarSL s • x = x := by
    rw [← mul_smul, SL2.ubarSL_mul, neg_add_cancel, SL2.ubarSL_zero, one_smul]
  rw [S.D'_of_mem (S.reg'_ubar s x hr), hx]

/-! ### The family `β` -/

private lemma measurable_βfun :
    Measurable fun p : Ω × Sph k => sphAct (S.τ p.1).transpose p.2 := by
  have h1 : Measurable fun p : Ω × Sph k => S.τ p.1 := S.measurable_τ.comp measurable_fst
  have h2 : Measurable fun p : Ω × Sph k => ((S.τ p.1).transpose, p.2) :=
    (measurable_matrix_transpose h1).prodMk measurable_snd
  have h := measurable_sphAct.comp h2
  simp only [Function.comp_def] at h
  exact h

/-- `β` as a kernel -/
noncomputable def βker : Kernel Ω (Sph k) :=
  (Kernel.id ×ₖ S.κ).map fun p : Ω × Sph k => sphAct (S.τ p.1).transpose p.2

lemma βker_apply (x : Ω) : S.βker x = S.β x := by
  unfold βker β
  rw [Kernel.map_apply _ S.measurable_βfun, Kernel.prod_apply, Kernel.id_apply,
    Measure.dirac_prod, Measure.map_map S.measurable_βfun measurable_prodMk_left]
  rfl

instance : IsMarkovKernel S.βker := by
  unfold βker
  exact Kernel.IsMarkovKernel.map _ S.measurable_βfun

/-- Equivariance of `β` under a diagonal element under which `κ` is equivariant. -/
private lemma β_diag (g : SL(2, ℝ)) (h10 : g.1 1 0 = 0) (h01 : g.1 0 1 = 0)
    (hκ : ∀ᵐ x ∂S.μ, (S.κ x).map (sphAct (S.D g x)) = S.κ (g • x)) :
    ∀ᵐ x ∂S.μ, (S.β x).map (sphAct (S.E' g x)) = S.β (g • x) := by
  filter_upwards [hκ, S.transverse, S.reg_ae, S.reg'_ae] with x hx htr hr hr'
  have hτ : IsUnit (S.τ x).det := htr.2
  obtain ⟨c, hc, e⟩ := S.τ_diag g h10 h01 x hr hr'
  have hD := S.D_det g h10 x
  have hD' := S.D'_det g h01 x
  have hτ' : IsUnit (S.τ (g • x)).det := by
    refine isUnit_iff_ne_zero.2 fun h0 => hτ.ne_zero ?_
    rw [e, Matrix.det_smul, Matrix.det_mul, Matrix.det_mul, h0, mul_zero, zero_mul, mul_zero]
  have hτt : IsUnit (S.τ x).transpose.det := by rwa [Matrix.det_transpose]
  have hτ't : IsUnit (S.τ (g • x)).transpose.det := by rwa [Matrix.det_transpose]
  have hprod : IsUnit ((S.τ (g • x)).transpose * S.D g x).det := by
    rw [Matrix.det_mul]
    exact hτ't.mul hD
  -- `E'(g, x) * (τ x)ᵀ = c • (τ (g x)ᵀ * D(g, x))`
  have key : S.E' g x * (S.τ x).transpose = c • ((S.τ (g • x)).transpose * S.D g x) := by
    have h1 : ((S.D' g x)⁻¹).transpose * (S.D' g x).transpose = 1 := by
      rw [← Matrix.transpose_mul, Matrix.mul_nonsing_inv _ hD', Matrix.transpose_one]
    rw [e, E', Matrix.transpose_smul, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose, Matrix.mul_smul, ← Matrix.mul_assoc, h1, Matrix.one_mul]
  unfold β
  rw [map_sphAct_map (S.E'_det g h01 x) hτt, key, map_sphAct_smul hc hprod (S.κ_symm x),
    ← map_sphAct_map hτ't hD, hx]

/-- `β` is equivariant under the diagonal flow. -/
theorem β_a (t : ℝ) : ∀ᵐ x ∂S.μ,
    (S.β x).map (sphAct (S.E' (SL2.aSL t) x)) = S.β (SL2.aSL t • x) :=
  S.β_diag (SL2.aSL t) (SL2.aSL_apply_one_zero t) (SL2.aSL_apply_zero_one t) (S.κ_a' t)

/-- `β` is equivariant under the centre `-1`. -/
theorem β_neg : ∀ᵐ x ∂S.μ,
    (S.β x).map (sphAct (S.E' (-1) x)) = S.β ((-1 : SL(2, ℝ)) • x) :=
  S.β_diag (-1) SL2.neg_one_apply_one_zero SL2.neg_one_apply_zero_one S.κ_neg'

/-! ### Lemma 3.2 for `β` -/

private lemma measurable_E'_a (t : ℝ) : Measurable fun x : Ω => S.E' (SL2.aSL (-t)) x := by
  have h1 : Measurable fun x : Ω => (-t, x) := measurable_const.prodMk measurable_id
  have h := S.measurable_D'_a.comp h1
  simp only [Function.comp_def] at h
  exact measurable_matrix_transpose (measurable_matrix_inv h)

private lemma measurable_E'_ubar : Measurable fun p : ℝ × Ω => S.E' (SL2.ubarSL p.1) p.2 :=
  measurable_matrix_transpose (measurable_matrix_inv S.measurable_D'_ubar)

/-- The condition numbers of `E'` are bounded along the unipotent flow (on `reg'` by the
hypothesis `D'_ubar_bdd`; off `reg'` the cocycle is `1`). -/
private lemma E'_ubar_cond (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1) (x : Ω) :
    absSum (S.E' (SL2.ubarSL s) x) * absSum (S.E' (SL2.ubarSL (-s)) (SL2.ubarSL s • x)) ≤
      max (Classical.choose S.D'_ubar_bdd)
        (absSum (1 : Matrix (Fin k) (Fin k) ℝ) * absSum (1 : Matrix (Fin k) (Fin k) ℝ)) := by
  rw [S.E'_ubar, S.E'_ubar_neg, absSum_transpose, absSum_transpose, mul_comm]
  by_cases hr : x ∈ S.reg'
  · rw [S.D'_ubar_neg s x hr, S.D'_of_mem hr]
    exact le_max_of_le_left (Classical.choose_spec S.D'_ubar_bdd s hs x hr)
  · have hr' : SL2.ubarSL s • x ∉ S.reg' := fun h =>
      hr ((S.reg'_tri_iff _ (SL2.ubarSL_apply_zero_one s) x).1 h)
    rw [S.D'_of_not_mem hr, S.D'_of_not_mem hr']
    exact le_max_right _ _

/-- The condition numbers of `E'` grow subexponentially along the flow `a_{-t}`. -/
private lemma E'_a_sub : ∀ᵐ x ∂S.μ, Tendsto (fun j : ℕ =>
    Real.log (absSum (S.E' (SL2.aSL (-tj j)) x) * absSum (S.E' (SL2.aSL (-tj j)) x)⁻¹) / j)
    atTop (𝓝 0) := by
  filter_upwards [S.D'_a_sub, S.reg'_ae] with x hx hr
  refine hx.congr fun j => ?_
  rw [S.absSum_E'_mul _ (SL2.aSL_apply_zero_one _) x, S.D'_of_mem hr]

private lemma βker_a (t : ℝ) : ∀ᵐ x ∂S.μ,
    (S.βker x).map (sphAct (S.E' (SL2.aSL t) x)) = S.βker (SL2.aSL t • x) := by
  simp only [βker_apply]
  exact S.β_a t

/-- The data of Lemma 3.2 for the cocycle on `(L'/H')^*`, the flow `a_{-t}` and the
unipotent flow `ū_s`. -/
noncomputable def linUbar : LinearInvarianceSetup Ω k where
  μ := S.μ
  prob := S.prob
  d t x := SL2.aSL (-t) • x
  h s x := SL2.ubarSL s • x
  d_pres t := S.pres (SL2.aSL (-t))
  d_zero x := by rw [neg_zero, SL2.aSL_zero, one_smul]
  d_add t t' x := by rw [neg_add, ← SL2.aSL_mul, mul_smul]
  h_meas := S.meas_ubar
  h_pres s := S.pres (SL2.ubarSL s)
  h_zero x := by rw [SL2.ubarSL_zero, one_smul]
  h_add s s' x := by rw [← SL2.ubarSL_mul, mul_smul]
  comm t s x := by rw [← mul_smul, SL2.aSL_neg_mul_ubarSL_comm, mul_smul]
  Dd t x := S.E' (SL2.aSL (-t)) x
  Dh s x := S.E' (SL2.ubarSL s) x
  Dd_meas t := S.measurable_E'_a t
  Dh_meas := S.measurable_E'_ubar
  Dd_det t x := S.E'_det _ (SL2.aSL_apply_zero_one _) x
  Dh_zero x := by rw [SL2.ubarSL_zero, S.E'_one]
  Dh_add s s' x := by
    rw [← SL2.ubarSL_mul,
      S.E'_mul _ _ (SL2.ubarSL_apply_zero_one s) (SL2.ubarSL_apply_zero_one s')]
  D_comm t s x := by
    rw [← S.E'_mul _ _ (SL2.aSL_apply_zero_one _) (SL2.ubarSL_apply_zero_one _),
      ← S.E'_mul _ _ (SL2.ubarSL_apply_zero_one _) (SL2.aSL_apply_zero_one _),
      SL2.aSL_neg_mul_ubarSL_comm]
  K := max (Classical.choose S.D'_ubar_bdd)
    (absSum (1 : Matrix (Fin k) (Fin k) ℝ) * absSum (1 : Matrix (Fin k) (Fin k) ℝ))
  Dh_cond := S.E'_ubar_cond
  Dd_sub := S.E'_a_sub
  ν := S.βker
  markov := inferInstance
  ν_equiv j := S.βker_a (-tj j)

/-- **Lemma 3.2 for `β`**: `β` is equivariant under the unipotent flow `ū_s`. -/
theorem β_ubar (s : ℝ) : ∀ᵐ x ∂S.μ,
    (S.β x).map (sphAct (S.E' (SL2.ubarSL s) x)) = S.β (SL2.ubarSL s • x) := by
  have h : ∀ᵐ x ∂S.μ, (S.βker x).map (sphAct (S.E' (SL2.ubarSL s) x)) =
      S.βker (SL2.ubarSL s • x) := S.linUbar.invariance s
  simpa only [βker_apply] using h

/-! ### The lower triangular group -/

/-- Equivariance of `β` under `g` and under `h` gives equivariance under `g * h`. -/
private lemma β_mul {g h : SL(2, ℝ)} (hg : g.1 0 1 = 0) (hh : h.1 0 1 = 0)
    (Hg : ∀ᵐ x ∂S.μ, (S.β x).map (sphAct (S.E' g x)) = S.β (g • x))
    (Hh : ∀ᵐ x ∂S.μ, (S.β x).map (sphAct (S.E' h x)) = S.β (h • x)) :
    ∀ᵐ x ∂S.μ, (S.β x).map (sphAct (S.E' (g * h) x)) = S.β ((g * h) • x) := by
  have Hg' : ∀ᵐ x ∂S.μ, (S.β (h • x)).map (sphAct (S.E' g (h • x))) = S.β (g • h • x) :=
    (S.pres h).quasiMeasurePreserving.ae Hg
  filter_upwards [Hg', Hh] with x h1 h2
  rw [S.E'_mul g h hg hh, ← map_sphAct_map (S.E'_det g hg _) (S.E'_det h hh x), h2, h1,
    mul_smul]

/-- `β` is equivariant under the whole lower triangular group -/
theorem β_tri (g : SL(2, ℝ)) (hg : g.1 0 1 = 0) : ∀ᵐ x ∂S.μ,
    (S.β x).map (sphAct (S.E' g x)) = S.β (g • x) := by
  have hau := S.β_mul (SL2.aSL_apply_zero_one (Real.log |g.1 0 0|))
    (SL2.ubarSL_apply_zero_one (g.1 0 0 * g.1 1 0)) (S.β_a _) (S.β_ubar _)
  rcases SL2.lower_eq g hg with h | h
  · rw [h]
    exact hau
  · rw [h, ← neg_one_mul]
    exact S.β_mul SL2.neg_one_apply_zero_one (SL2.aSL_mul_ubarSL_apply_zero_one _ _) S.β_neg hau

end SimplicitySetup

end RationalBilliards
