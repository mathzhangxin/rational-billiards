/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec02_Criterion.CircleMeasure
import RationalBilliards.Sec03_Simplicity.InvarianceLinear
import RationalBilliards.Sec03_Simplicity.Basic

/-!
# Section 3: equivariance of `κ` under the upper triangular group

`SimplicitySetup.κ_u` (Lemma 3.2): the family `κ`, constructed as an equivariant family for `a_t`,
is equivariant under `u_s` too, hence under the whole upper triangular group.
-/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped MatrixGroups

namespace RationalBilliards

namespace SL2

lemma aSL_lower (t : ℝ) : (aSL t).1 1 0 = 0 := by
  change a t 1 0 = 0
  simp [a]

lemma uSL_lower (s : ℝ) : (uSL s).1 1 0 = 0 := by
  change u s 1 0 = 0
  simp [u]

lemma neg_one_lower : (-1 : SL(2, ℝ)).1 1 0 = 0 := by
  simp [Matrix.SpecialLinearGroup.coe_neg]

/-- The product of upper triangular elements is upper triangular. -/
lemma mul_lower {g h : SL(2, ℝ)} (hg : g.1 1 0 = 0) (hh : h.1 1 0 = 0) :
    (g * h).1 1 0 = 0 := by
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two, hg, hh, zero_mul,
    mul_zero, add_zero]

end SL2

namespace SimplicitySetup

variable {N m k : ℕ} {Ω : Type*} [MeasurableSpace Ω] [MulAction SL(2, ℝ) Ω]
  (S : SimplicitySetup Ω N m k)

omit [MeasurableSpace Ω] in
/-- `u_{-s}` undoes `u_s`. -/
private lemma uSL_neg_smul (s : ℝ) (x : Ω) : SL2.uSL (-s) • SL2.uSL s • x = x := by
  rw [← mul_smul, SL2.uSL_mul, neg_add_cancel, SL2.uSL_zero, one_smul]

/-- The data of Lemma 3.2 for the quotient cocycle on `L/H`, the diagonal flow `a_t` and the
unipotent flow `u_s`. -/
noncomputable def linU : LinearInvarianceSetup Ω k where
  μ := S.μ
  prob := S.prob
  d t x := SL2.aSL t • x
  h s x := SL2.uSL s • x
  d_pres t := S.pres (SL2.aSL t)
  d_zero x := by rw [SL2.aSL_zero, one_smul]
  d_add t t' x := by rw [← SL2.aSL_mul, mul_smul]
  h_meas := S.meas_u
  h_pres s := S.pres (SL2.uSL s)
  h_zero x := by rw [SL2.uSL_zero, one_smul]
  h_add s s' x := by rw [← SL2.uSL_mul, mul_smul]
  comm t s x := by rw [← mul_smul, SL2.aSL_mul_uSL_comm, mul_smul]
  Dd t x := S.D (SL2.aSL t) x
  Dh s x := S.D (SL2.uSL s) x
  Dd_meas t := by
    have h := S.measurable_D_a.comp (measurable_const.prodMk measurable_id :
      Measurable fun x : Ω => (t, x))
    simp only [Function.comp_def] at h
    exact h
  Dh_meas := S.measurable_D_u
  Dd_det t x := S.D_det _ (SL2.aSL_lower t) x
  Dh_zero x := by rw [SL2.uSL_zero, S.D_one]
  Dh_add s s' x := by
    rw [← SL2.uSL_mul, S.D_mul _ _ (SL2.uSL_lower s) (SL2.uSL_lower s')]
  D_comm t s x := by
    rw [← S.D_mul _ _ (SL2.aSL_lower t) (SL2.uSL_lower s), SL2.aSL_mul_uSL_comm,
      S.D_mul _ _ (SL2.uSL_lower _) (SL2.aSL_lower t)]
  K := max (Classical.choose S.D_u_bdd) (absSum (1 : Matrix (Fin k) (Fin k) ℝ) *
    absSum (1 : Matrix (Fin k) (Fin k) ℝ))
  Dh_cond s hs x := by
    by_cases hx : x ∈ S.reg
    · have h := Classical.choose_spec S.D_u_bdd s hs x hx
      have hx' : SL2.uSL s • x ∈ S.reg := S.reg_u s x hx
      have e : S.D (SL2.uSL (-s)) (SL2.uSL s • x) =
          qCoc (S.A (SL2.uSL (-s)) (SL2.uSL s • x)) (S.Φ (SL2.uSL s • x)) (S.Φ x) := by
        rw [S.D_of_mem hx', uSL_neg_smul]
      change absSum (S.D (SL2.uSL s) x) * absSum (S.D (SL2.uSL (-s)) (SL2.uSL s • x)) ≤ _
      rw [e, S.D_of_mem hx]
      exact le_max_of_le_left h
    · have hx' : SL2.uSL s • x ∉ S.reg := fun h => hx (S.reg_tri_iff _ (SL2.uSL_lower s) x |>.1 h)
      change absSum (S.D (SL2.uSL s) x) * absSum (S.D (SL2.uSL (-s)) (SL2.uSL s • x)) ≤ _
      rw [S.D_of_not_mem hx, S.D_of_not_mem hx']
      exact le_max_right _ _
  Dd_sub := by
    filter_upwards [S.D_a_sub, S.reg_ae] with x hx hr
    refine hx.congr fun j => ?_
    rw [S.D_of_mem hr]
  ν := S.κ
  markov := S.markov
  ν_equiv j := S.κ_a' (tj j)

@[simp] lemma linU_μ : S.linU.μ = S.μ := rfl

@[simp] lemma linU_h (s : ℝ) (x : Ω) : S.linU.h s x = SL2.uSL s • x := rfl

@[simp] lemma linU_Dh (s : ℝ) (x : Ω) : S.linU.Dh s x = S.D (SL2.uSL s) x := rfl

@[simp] lemma linU_ν : S.linU.ν = S.κ := rfl

/-- **Lemma 3.2 for `κ`**: the family `κ` is equivariant under the unipotent flow `u_s`. -/
theorem κ_u (s : ℝ) : ∀ᵐ x ∂S.μ,
    (S.κ x).map (sphAct (S.D (SL2.uSL s) x)) = S.κ (SL2.uSL s • x) :=
  S.linU.invariance s

/-- The action of a fixed matrix on the sphere is measurable. -/
private lemma measurable_sphAct_left (M : Matrix (Fin k) (Fin k) ℝ) :
    Measurable (sphAct M) := by
  have h := (measurable_sphAct (q := k)).comp (measurable_const.prodMk measurable_id :
    Measurable fun u : Sph k => (M, u))
  simp only [Function.comp_def] at h
  exact h

/-- The equivariance of `κ` under two upper triangular elements gives the equivariance under
their product. -/
lemma κ_mul {g h : SL(2, ℝ)} (hg : g.1 1 0 = 0) (hh : h.1 1 0 = 0)
    (Hg : ∀ᵐ x ∂S.μ, (S.κ x).map (sphAct (S.D g x)) = S.κ (g • x))
    (Hh : ∀ᵐ x ∂S.μ, (S.κ x).map (sphAct (S.D h x)) = S.κ (h • x)) :
    ∀ᵐ x ∂S.μ, (S.κ x).map (sphAct (S.D (g * h) x)) = S.κ ((g * h) • x) := by
  have Hg' : ∀ᵐ x ∂S.μ, (S.κ (h • x)).map (sphAct (S.D g (h • x))) = S.κ (g • h • x) :=
    (S.pres h).quasiMeasurePreserving.tendsto_ae.eventually Hg
  filter_upwards [Hh, Hg'] with x hx hx'
  have e : sphAct (S.D (g * h) x) = sphAct (S.D g (h • x)) ∘ sphAct (S.D h x) := by
    funext u
    rw [S.D_mul g h hg hh, sphAct_mul (S.D_det g hg _) (S.D_det h hh _), Function.comp_apply]
  rw [e, ← Measure.map_map (measurable_sphAct_left _) (measurable_sphAct_left _), hx, hx',
    mul_smul]

/-- The family `κ` is equivariant under the whole upper triangular group. -/
theorem κ_tri (g : SL(2, ℝ)) (hg : g.1 1 0 = 0) : ∀ᵐ x ∂S.μ,
    (S.κ x).map (sphAct (S.D g x)) = S.κ (g • x) := by
  obtain ⟨t, s, h⟩ : ∃ t s : ℝ, g = SL2.aSL t * SL2.uSL s ∨ g = -(SL2.aSL t * SL2.uSL s) :=
    ⟨_, _, SL2.upper_eq g hg⟩
  have hau := S.κ_mul (SL2.aSL_lower t) (SL2.uSL_lower s) (S.κ_a' t) (S.κ_u s)
  rcases h with rfl | rfl
  · exact hau
  · rw [← SL2.neg_one_mul_eq]
    exact S.κ_mul SL2.neg_one_lower (SL2.mul_lower (SL2.aSL_lower t) (SL2.uSL_lower s))
      S.κ_neg' hau

end SimplicitySetup

end RationalBilliards
