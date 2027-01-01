/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec10_Mixed.PythagorasAndDisplacement
import RationalBilliards.Sec05_Flags.PrefixEstimate
import RationalBilliards.Sec05_Flags.PrefixTail
import RationalBilliards.Sec05_Flags.FlagOnStratum

/-!
# Lemma 5.8 and Corollary 5.9 on the stratum (absolute case)

For the canonical flag on the flat bundle and the cocycle on `B`, with frames adapted to `G ⊂ F`
along the cocycle: the two estimates of (5.11) (`lastQuotient_G_stratum`, `lastQuotient_F_stratum`:
"`b_j ‖T_a⁻¹|_{F_Y}‖ ≪ 1`"), and "base times height" for the volumes (`gramDet_snocCol_res`).
-/
open MeasureTheory Filter Topology Set Matrix
open scoped ENNReal MatrixGroups

namespace RationalBilliards

namespace Cor59Alg

open MixedCase

variable {d r : ℕ}

/-- the coefficients of the orthogonal projection of `u` onto the column span of `P` -/
noncomputable def coef (P : Matrix (Fin d) (Fin r) ℝ) (u : Fin d → ℝ) : Fin r → ℝ :=
  (P.transpose * P)⁻¹ *ᵥ (P.transpose *ᵥ u)

/-- the orthogonal residual of `u` with respect to the columns of `P` -/
noncomputable def res (P : Matrix (Fin d) (Fin r) ℝ) (u : Fin d → ℝ) : Fin d → ℝ :=
  u - P *ᵥ coef P u

lemma res_orth {P : Matrix (Fin d) (Fin r) ℝ} (hP : 0 < gramDet P) (u : Fin d → ℝ) :
    P.transpose *ᵥ res P u = 0 := by
  have hdet : IsUnit (P.transpose * P).det := isUnit_iff_ne_zero.2 hP.ne'
  rw [res, coef, Matrix.mulVec_sub, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec, sub_self]

lemma coef_add {P : Matrix (Fin d) (Fin r) ℝ} (hP : 0 < gramDet P) (u : Fin d → ℝ)
    (c : Fin r → ℝ) : coef P (u + P *ᵥ c) = coef P u + c := by
  have hdet : IsUnit (P.transpose * P).det := isUnit_iff_ne_zero.2 hP.ne'
  have e : (P.transpose * P)⁻¹ *ᵥ (P.transpose *ᵥ (P *ᵥ c)) = c := by
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc,
      Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]
  rw [coef, coef, Matrix.mulVec_add, Matrix.mulVec_add, e]

lemma res_add {P : Matrix (Fin d) (Fin r) ℝ} (hP : 0 < gramDet P) (u : Fin d → ℝ)
    (c : Fin r → ℝ) : res P (u + P *ᵥ c) = res P u := by
  rw [res, res, coef_add hP, Matrix.mulVec_add]
  abel

lemma res_dot_mulVec {P : Matrix (Fin d) (Fin r) ℝ} (hP : 0 < gramDet P) (u : Fin d → ℝ)
    (c : Fin r → ℝ) : res P u ⬝ᵥ (P *ᵥ c) = 0 := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, res_orth hP, zero_dotProduct]

/-- Pythagoras: `|u - P c|² = |res|² + |P (coef - c)|²` -/
lemma eucl_sq_sub_eq {P : Matrix (Fin d) (Fin r) ℝ} (hP : 0 < gramDet P) (u : Fin d → ℝ)
    (c : Fin r → ℝ) :
    eucl (u - P *ᵥ c) ^ 2 = eucl (res P u) ^ 2 + eucl (P *ᵥ (coef P u - c)) ^ 2 := by
  have e : u - P *ᵥ c = res P u + P *ᵥ (coef P u - c) := by
    rw [res, Matrix.mulVec_sub]; abel
  rw [e, eucl_sq, eucl_sq, eucl_sq, add_dotProduct, dotProduct_add, dotProduct_add,
    res_dot_mulVec hP, dotProduct_comm (P *ᵥ _) (res P u), res_dot_mulVec hP]
  ring

/-- the residual is the shortest representative -/
lemma eucl_res_le {P : Matrix (Fin d) (Fin r) ℝ} (hP : 0 < gramDet P) (u : Fin d → ℝ)
    (c : Fin r → ℝ) : eucl (res P u) ≤ eucl (u - P *ᵥ c) := by
  have h := eucl_sq_sub_eq hP u c
  have h2 : eucl (res P u) ^ 2 ≤ eucl (u - P *ᵥ c) ^ 2 := by
    rw [h]; nlinarith [sq_nonneg (eucl (P *ᵥ (coef P u - c)))]
  exact (pow_le_pow_iff_left₀ (eucl_nonneg _) (eucl_nonneg _) two_ne_zero).1 h2

/-- the projection is shorter than the vector -/
lemma eucl_sub_res_le {P : Matrix (Fin d) (Fin r) ℝ} (hP : 0 < gramDet P) (u : Fin d → ℝ) :
    eucl (u - res P u) ≤ eucl u := by
  have h := eucl_sq_sub_eq hP u 0
  rw [Matrix.mulVec_zero, sub_zero, sub_zero] at h
  have e : u - res P u = P *ᵥ coef P u := by rw [res]; abel
  have h2 : eucl (u - res P u) ^ 2 ≤ eucl u ^ 2 := by
    rw [e, h]; nlinarith [sq_nonneg (eucl (res P u))]
  exact (pow_le_pow_iff_left₀ (eucl_nonneg _) (eucl_nonneg _) two_ne_zero).1 h2

/-- **base times height**: `vol([P | u])² = vol(P)² |res(P, u)|²` -/
lemma gramDet_snocCol_res {P : Matrix (Fin d) (Fin r) ℝ} (hP : 0 < gramDet P)
    (u : Fin d → ℝ) : gramDet (snocCol P u) = gramDet P * eucl (res P u) ^ 2 := by
  rw [← gramDet_snocCol_sub P u (coef P u)]
  change gramDet (snocCol P (res P u)) = _
  rw [gramDet_snocCol_of_orth _ _ (res_orth hP u), eucl_sq]

lemma measurable_coef {α : Type*} [MeasurableSpace α] {P : α → Matrix (Fin d) (Fin r) ℝ}
    {u : α → Fin d → ℝ} (hP : Measurable P) (hu : Measurable u) :
    Measurable fun x => coef (P x) (u x) := by
  have h1 : Measurable fun x => ((P x).transpose * P x)⁻¹ :=
    measurable_matrix_inv (measurable_matrix_mul (measurable_matrix_transpose hP) hP)
  have h2 : Measurable fun x => (P x).transpose *ᵥ u x := by
    refine measurable_pi_iff.2 fun i => ?_
    simp only [Matrix.mulVec, dotProduct]
    exact Finset.measurable_sum _ fun l _ =>
      (measurable_matrix_transpose hP).eval_matrix.mul (measurable_pi_apply l |>.comp hu)
  refine measurable_pi_iff.2 fun i => ?_
  simp only [coef, Matrix.mulVec, dotProduct]
  exact Finset.measurable_sum _ fun l _ => h1.eval_matrix.mul ((measurable_pi_apply l).comp h2)

lemma measurable_mulVec' {α : Type*} [MeasurableSpace α] {k : ℕ}
    {M : α → Matrix (Fin d) (Fin k) ℝ} {u : α → Fin k → ℝ} (hM : Measurable M)
    (hu : Measurable u) : Measurable fun x => M x *ᵥ u x := by
  refine measurable_pi_iff.2 fun i => ?_
  simp only [Matrix.mulVec, dotProduct]
  exact Finset.measurable_sum _ fun l _ => hM.eval_matrix.mul ((measurable_pi_apply l).comp hu)

lemma measurable_eucl' {α : Type*} [MeasurableSpace α] {u : α → Fin d → ℝ}
    (hu : Measurable u) : Measurable fun x => eucl (u x) := by
  simp only [eucl, dotProduct]
  exact (Finset.measurable_sum _ fun l _ =>
    ((measurable_pi_apply l).comp hu).mul ((measurable_pi_apply l).comp hu)).sqrt

lemma measurable_res {α : Type*} [MeasurableSpace α] {P : α → Matrix (Fin d) (Fin r) ℝ}
    {u : α → Fin d → ℝ} (hP : Measurable P) (hu : Measurable u) :
    Measurable fun x => res (P x) (u x) :=
  hu.sub (measurable_mulVec' hP (measurable_coef hP hu))

/-! ### The telescoping along a transported segment -/

section Telescope

variable (A : ℕ → Matrix (Fin d) (Fin d) ℝ) (P : Matrix (Fin d) (Fin r) ℝ) (w : Fin d → ℝ)

/-- coefficients of the orthogonal projection at time `m` -/
noncomputable def kap (m : ℕ) : Fin r → ℝ := coef (A m * P) (A m *ᵥ w)

/-- the residual at time `m` (the orthogonal representative of the class of `A_m w`) -/
noncomputable def resT (m : ℕ) : Fin d → ℝ := res (A m * P) (A m *ᵥ w)

/-- the quotient length `D_m = dist(A_m w, A_m G)` -/
noncomputable def Dq (m : ℕ) : ℝ := eucl (resT A P w m)

lemma mulVec_sub_kap (m : ℕ) : A m *ᵥ (w - P *ᵥ kap A P w m) = resT A P w m := by
  rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, resT, res, kap]

/-- `A_j w = R_j + ∑_{m<j} A_j P (κ_{m+1} - κ_m)` when `A_0 = 1` and `w ⊥ P` -/
lemma telescope (hA0 : A 0 = 1) (hw : P.transpose *ᵥ w = 0) (j : ℕ) :
    A j *ᵥ w = resT A P w j +
      ∑ m ∈ Finset.range j, (A j * P) *ᵥ (kap A P w (m + 1) - kap A P w m) := by
  have h0 : kap A P w 0 = 0 := by
    rw [kap, coef, hA0, Matrix.one_mul, Matrix.one_mulVec, hw, Matrix.mulVec_zero]
  rw [← Matrix.mulVec_sum, Finset.sum_range_sub (kap A P w) j, h0, sub_zero, resT, res, kap]
  abel

/-- one increment: `|A_{m+1} P (κ_{m+1} - κ_m)| ≤ |A_{m+1} (w - P κ_m)|` -/
lemma eucl_incr_le {m : ℕ} (hpos : 0 < gramDet (A (m + 1) * P)) :
    eucl ((A (m + 1) * P) *ᵥ (kap A P w (m + 1) - kap A P w m)) ≤
      eucl (A (m + 1) *ᵥ (w - P *ᵥ kap A P w m)) := by
  set Q := A (m + 1) * P
  set u := A (m + 1) *ᵥ (w - P *ᵥ kap A P w m) with hu
  have hw' : A (m + 1) *ᵥ w = u + Q *ᵥ kap A P w m := by
    rw [hu, Matrix.mulVec_sub, Matrix.mulVec_mulVec]; abel
  have hR : resT A P w (m + 1) = res Q u := by
    rw [resT, hw', res_add hpos]
  have hR' : res Q u = A (m + 1) *ᵥ w - Q *ᵥ kap A P w (m + 1) := by rw [← hR]; rfl
  have hu' : u = A (m + 1) *ᵥ w - Q *ᵥ kap A P w m := eq_sub_of_add_eq hw'.symm
  have e : Q *ᵥ (kap A P w (m + 1) - kap A P w m) = u - res Q u := by
    rw [hR', hu', Matrix.mulVec_sub]
    abel
  rw [e]
  exact eucl_sub_res_le hpos u

lemma eucl_sum_le {ι : Type*} (s : Finset ι) (f : ι → Fin d → ℝ) :
    eucl (∑ i ∈ s, f i) ≤ ∑ i ∈ s, eucl (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [eucl]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (eucl_add_le _ _).trans (add_le_add_right ih _)

/-- **the deterministic telescoping bound**:
`|A_j w| ≤ D_j + ∑_{m<j} |A_j P (κ_{m+1} - κ_m)|` -/
lemma eucl_le_telescope (hA0 : A 0 = 1) (hw : P.transpose *ᵥ w = 0) (j : ℕ) :
    eucl (A j *ᵥ w) ≤ Dq A P w j +
      ∑ m ∈ Finset.range j, eucl ((A j * P) *ᵥ (kap A P w (m + 1) - kap A P w m)) := by
  rw [telescope A P w hA0 hw j]
  exact (eucl_add_le _ _).trans (add_le_add le_rfl (eucl_sum_le _ _))

/-- `D_m ≤ |A_m x|` for any representative `x ∈ w + G` -/
lemma Dq_le {m : ℕ} (hpos : 0 < gramDet (A m * P)) (c : Fin r → ℝ) :
    Dq A P w m ≤ eucl (A m *ᵥ (w - P *ᵥ c)) := by
  have h := eucl_res_le hpos (A m *ᵥ w) c
  rwa [Matrix.mulVec_sub, Matrix.mulVec_mulVec]

/-- the representative is at least as long as the residual: `D_j ≤ |A_j w|` -/
lemma Dq_le_eucl {m : ℕ} (hpos : 0 < gramDet (A m * P)) : Dq A P w m ≤ eucl (A m *ᵥ w) := by
  have h := Dq_le A P w hpos 0
  rwa [Matrix.mulVec_zero, sub_zero] at h

/-- squared form of a vector bound -/
lemma eucl_le_of_sq {x y : Fin d → ℝ} {K : ℝ} (hK : 0 ≤ K) (h : x ⬝ᵥ x ≤ K ^ 2 * (y ⬝ᵥ y)) :
    eucl x ≤ K * eucl y := by
  rw [eucl_le_iff x (mul_nonneg hK (eucl_nonneg y)), mul_pow, eucl_sq]
  exact h

/-- **one increment outside the bad events**: if `|A_j P v|² ≤ e^{2lβ} |A_{m+1} P v|²` for all
`v` (backward norm on `G` over `l` steps), `|A_{m+1} x|² ≤ K |A_m x|²` (one step) and
`D_m ≤ e^{(l+1)γ} D_j` (quotient), then `|A_j P (κ_{m+1} - κ_m)| ≤ K e^{lβ + (l+1)γ} D_j`. -/
lemma incr_le_of_good {m l : ℕ} {K β γ : ℝ} (hK : 1 ≤ K)
    (hpos : ∀ n, 0 < gramDet (A n * P))
    (hG : ∀ v, ((A (m + 1 + l) * P) *ᵥ v) ⬝ᵥ ((A (m + 1 + l) * P) *ᵥ v) ≤
      Real.exp (2 * l * β) * (((A (m + 1) * P) *ᵥ v) ⬝ᵥ ((A (m + 1) * P) *ᵥ v)))
    (hone : ∀ x, (A (m + 1) *ᵥ x) ⬝ᵥ (A (m + 1) *ᵥ x) ≤ K * ((A m *ᵥ x) ⬝ᵥ (A m *ᵥ x)))
    (hD : Dq A P w m ≤ Real.exp ((l + 1) * γ) * Dq A P w (m + 1 + l)) :
    eucl ((A (m + 1 + l) * P) *ᵥ (kap A P w (m + 1) - kap A P w m)) ≤
      K * Real.exp (l * β + (l + 1) * γ) * Dq A P w (m + 1 + l) := by
  set v := kap A P w (m + 1) - kap A P w m
  set x := w - P *ᵥ kap A P w m
  have h1 : eucl ((A (m + 1 + l) * P) *ᵥ v) ≤ Real.exp (l * β) * eucl ((A (m + 1) * P) *ᵥ v) := by
    refine eucl_le_of_sq (Real.exp_pos _).le ((hG v).trans_eq ?_)
    rw [← Real.exp_natCast_mul]
    congr 2
    push_cast
    ring
  have h2 : eucl ((A (m + 1) * P) *ᵥ v) ≤ eucl (A (m + 1) *ᵥ x) := eucl_incr_le A P w (hpos _)
  have hK0 : 0 ≤ K := by linarith
  have h3 : eucl (A (m + 1) *ᵥ x) ≤ K * eucl (A m *ᵥ x) := by
    refine eucl_le_of_sq hK0 ((hone x).trans ?_)
    exact mul_le_mul_of_nonneg_right (by nlinarith) (dotProduct_self_nonneg' _)
  have h4 : eucl (A m *ᵥ x) = Dq A P w m := by rw [mulVec_sub_kap]; rfl
  calc eucl ((A (m + 1 + l) * P) *ᵥ v) ≤ Real.exp (l * β) * (K * Dq A P w m) := by
        rw [← h4]
        exact h1.trans (mul_le_mul_of_nonneg_left (h2.trans h3) (Real.exp_pos _).le)
    _ ≤ Real.exp (l * β) * (K * (Real.exp ((l + 1) * γ) * Dq A P w (m + 1 + l))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hD hK0) (Real.exp_pos _).le
    _ = K * Real.exp (l * β + (l + 1) * γ) * Dq A P w (m + 1 + l) := by
        rw [Real.exp_add]; ring

/-- **crude bound**: with `|A_{n+N} x|² ≤ K^N |A_n x|²` and `|A_n x|² ≤ K^N |A_{n+N} x|²`,
`|A_j P (κ_{m+1} - κ_m)| ≤ K^{2(l+1)} D_j` (`j = m + 1 + l`) -/
lemma incr_le_crude {m l : ℕ} {K : ℝ} (hK : 1 ≤ K) (hpos : ∀ n, 0 < gramDet (A n * P))
    (hbwd : ∀ n N x, (A (n + N) *ᵥ x) ⬝ᵥ (A (n + N) *ᵥ x) ≤ K ^ N * ((A n *ᵥ x) ⬝ᵥ (A n *ᵥ x)))
    (hfwd : ∀ n N x, (A n *ᵥ x) ⬝ᵥ (A n *ᵥ x) ≤ K ^ N * ((A (n + N) *ᵥ x) ⬝ᵥ (A (n + N) *ᵥ x))) :
    eucl ((A (m + 1 + l) * P) *ᵥ (kap A P w (m + 1) - kap A P w m)) ≤
      K ^ (2 * (l + 1)) * Dq A P w (m + 1 + l) := by
  have hK0 : 0 ≤ K := by linarith
  set v := kap A P w (m + 1) - kap A P w m
  set x := w - P *ᵥ kap A P w m
  have hKl : ∀ n : ℕ, K ^ n ≤ (K ^ n) ^ 2 := fun n => by
    have : 1 ≤ K ^ n := one_le_pow₀ hK
    nlinarith
  have h1 : eucl ((A (m + 1 + l) * P) *ᵥ v) ≤ K ^ l * eucl ((A (m + 1) * P) *ᵥ v) := by
    refine eucl_le_of_sq (pow_nonneg hK0 _) ?_
    have := hbwd (m + 1) l (P *ᵥ v)
    simp only [← Matrix.mulVec_mulVec] at this ⊢
    exact this.trans (mul_le_mul_of_nonneg_right (hKl l) (dotProduct_self_nonneg' _))
  have h2 : eucl ((A (m + 1) * P) *ᵥ v) ≤ eucl (A (m + 1) *ᵥ x) := eucl_incr_le A P w (hpos _)
  have h3 : eucl (A (m + 1) *ᵥ x) ≤ K ^ 1 * eucl (A m *ᵥ x) := by
    refine eucl_le_of_sq (pow_nonneg hK0 _) ((hbwd m 1 x).trans ?_)
    exact mul_le_mul_of_nonneg_right (hKl 1) (dotProduct_self_nonneg' _)
  have h4 : eucl (A m *ᵥ x) = Dq A P w m := by rw [mulVec_sub_kap]; rfl
  -- `D_m ≤ |A_m (w - P κ_j)| ≤ K^{(l+1)} ... D_j`
  have h5 : Dq A P w m ≤ K ^ (l + 1) * Dq A P w (m + 1 + l) := by
    refine (Dq_le A P w (hpos m) (kap A P w (m + 1 + l))).trans ?_
    have e : Dq A P w (m + 1 + l) = eucl (A (m + 1 + l) *ᵥ (w - P *ᵥ kap A P w (m + 1 + l))) := by
      rw [mulVec_sub_kap]; rfl
    rw [e]
    refine eucl_le_of_sq (pow_nonneg hK0 _) ?_
    have := hfwd m (l + 1) (w - P *ᵥ kap A P w (m + 1 + l))
    rw [show m + (l + 1) = m + 1 + l by omega] at this
    exact this.trans (mul_le_mul_of_nonneg_right (hKl _) (dotProduct_self_nonneg' _))
  calc eucl ((A (m + 1 + l) * P) *ᵥ v) ≤ K ^ l * (K ^ 1 * Dq A P w m) := by
        rw [← h4]
        exact h1.trans (mul_le_mul_of_nonneg_left (h2.trans h3) (pow_nonneg hK0 _))
    _ ≤ K ^ l * (K ^ 1 * (K ^ (l + 1) * Dq A P w (m + 1 + l))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h5 (pow_nonneg hK0 _))
          (pow_nonneg hK0 _)
    _ = K ^ (2 * (l + 1)) * Dq A P w (m + 1 + l) := by ring

end Telescope

/-- **the quotient length through volumes**: if `[P | w] = P' E` (`w` completes the frame `P` of
`G` to a frame of `F`), then `D = dist(A w, A G)` satisfies
`log D = log |det E| + (log vol(A P')² - log vol(A P)²) / 2`, and `D > 0` -/
lemma log_eucl_res_eq {A : Matrix (Fin d) (Fin d) ℝ} {P : Matrix (Fin d) (Fin r) ℝ}
    {P' : Matrix (Fin d) (Fin (r + 1)) ℝ} {w : Fin d → ℝ} {E : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ}
    (hE : IsUnit E.det) (hwE : snocCol P w = P' * E) (hAP : 0 < gramDet (A * P))
    (hAP' : 0 < gramDet (A * P')) :
    0 < eucl (res (A * P) (A *ᵥ w)) ∧ Real.log (eucl (res (A * P) (A *ᵥ w))) =
      Real.log |E.det| + (Real.log (gramDet (A * P')) - Real.log (gramDet (A * P))) / 2 := by
  set x := eucl (res (A * P) (A *ᵥ w))
  have hid : gramDet (A * P) * x ^ 2 = E.det ^ 2 * gramDet (A * P') := by
    rw [← gramDet_snocCol_res hAP, ← mul_snocCol, hwE, ← Matrix.mul_assoc, gramDet_mul_right]
  have hE0 : E.det ≠ 0 := hE.ne_zero
  have hR : 0 < E.det ^ 2 * gramDet (A * P') := mul_pos (pow_pos (abs_pos.2 hE0) 2 |>.trans_eq
    (sq_abs _)) hAP'
  have hx : 0 < x := by
    rcases (eucl_nonneg (res (A * P) (A *ᵥ w))).lt_or_eq with h | h
    · exact h
    · exfalso
      have h0 : x = 0 := h.symm
      rw [h0] at hid
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero] at hid
      linarith
  refine ⟨hx, ?_⟩
  have hlog := congrArg Real.log hid
  rw [Real.log_mul hAP.ne' (pow_pos hx 2).ne', Real.log_mul (pow_ne_zero 2 hE0) hAP'.ne',
    Real.log_pow, Real.log_pow, ← Real.log_abs E.det] at hlog
  push_cast at hlog
  linarith

/-! ### The moment bound along a transported segment (Lemma 5.8, absolute case) -/

section Prob

variable {Ω : Type*} [MeasurableSpace Ω]

/-- `D_m(ω)`, the quotient length at time `m` -/
noncomputable def DqΩ (A : ℕ → Ω → Matrix (Fin d) (Fin d) ℝ) (P : Ω → Matrix (Fin d) (Fin r) ℝ)
    (w : Ω → Fin d → ℝ) (m : ℕ) (ω : Ω) : ℝ :=
  Dq (fun n => A n ω) (P ω) (w ω) m

/-- `θ_j(ω) = |A_j w| / D_j`: the norm of the representative `q_j` for the terminal choice `w` -/
noncomputable def theta (A : ℕ → Ω → Matrix (Fin d) (Fin d) ℝ) (P : Ω → Matrix (Fin d) (Fin r) ℝ)
    (w : Ω → Fin d → ℝ) (j : ℕ) (ω : Ω) : ℝ :=
  eucl (A j ω *ᵥ w ω) / DqΩ A P w j ω

/-- the `m`-th increment of the telescoping sum at time `j` -/
noncomputable def incrΩ (A : ℕ → Ω → Matrix (Fin d) (Fin d) ℝ) (P : Ω → Matrix (Fin d) (Fin r) ℝ)
    (w : Ω → Fin d → ℝ) (j m : ℕ) (ω : Ω) : ℝ :=
  eucl ((A j ω * P ω) *ᵥ
    (kap (fun n => A n ω) (P ω) (w ω) (m + 1) - kap (fun n => A n ω) (P ω) (w ω) m))

/-- the normalized increments, indexed by the distance `l` from the earlier end -/
noncomputable def aSeq (A : ℕ → Ω → Matrix (Fin d) (Fin d) ℝ) (P : Ω → Matrix (Fin d) (Fin r) ℝ)
    (w : Ω → Fin d → ℝ) (j l : ℕ) (ω : Ω) : ℝ≥0∞ :=
  if l < j then ENNReal.ofReal (incrΩ A P w j (j - 1 - l) ω / DqΩ A P w j ω) else 0

variable {A : ℕ → Ω → Matrix (Fin d) (Fin d) ℝ} {P : Ω → Matrix (Fin d) (Fin r) ℝ}
  {w : Ω → Fin d → ℝ}

lemma measurable_kapΩ (hA : ∀ m, Measurable (A m)) (hP : Measurable P) (hw : Measurable w)
    (m : ℕ) : Measurable fun ω => kap (fun n => A n ω) (P ω) (w ω) m :=
  measurable_coef (measurable_matrix_mul (hA m) hP) (measurable_mulVec' (hA m) hw)

lemma measurable_DqΩ (hA : ∀ m, Measurable (A m)) (hP : Measurable P) (hw : Measurable w)
    (m : ℕ) : Measurable (DqΩ A P w m) :=
  measurable_eucl' (measurable_res (measurable_matrix_mul (hA m) hP) (measurable_mulVec' (hA m) hw))

lemma measurable_theta (hA : ∀ m, Measurable (A m)) (hP : Measurable P) (hw : Measurable w)
    (j : ℕ) : Measurable (theta A P w j) :=
  (measurable_eucl' (measurable_mulVec' (hA j) hw)).div (measurable_DqΩ hA hP hw j)

lemma measurable_incrΩ (hA : ∀ m, Measurable (A m)) (hP : Measurable P) (hw : Measurable w)
    (j m : ℕ) : Measurable (incrΩ A P w j m) :=
  measurable_eucl' (measurable_mulVec' (measurable_matrix_mul (hA j) hP)
    ((measurable_kapΩ hA hP hw (m + 1)).sub (measurable_kapΩ hA hP hw m)))

lemma measurable_aSeq (hA : ∀ m, Measurable (A m)) (hP : Measurable P) (hw : Measurable w)
    (j l : ℕ) : Measurable (aSeq A P w j l) := by
  unfold aSeq
  split_ifs
  · exact ENNReal.measurable_ofReal.comp
      ((measurable_incrΩ hA hP hw j _).div (measurable_DqΩ hA hP hw j))
  · exact measurable_const

omit [MeasurableSpace Ω] in
lemma DqΩ_nonneg (j : ℕ) (ω : Ω) : 0 ≤ DqΩ A P w j ω := eucl_nonneg _

omit [MeasurableSpace Ω] in
/-- `θ_j - 1 ≤ ∑_{l<j} incr_{j-1-l} / D_j` -/
lemma theta_sub_one_le (hA0 : ∀ ω, A 0 ω = 1) (hw0 : ∀ ω, (P ω).transpose *ᵥ w ω = 0)
    (j : ℕ) (ω : Ω) :
    theta A P w j ω - 1 ≤
      ∑ l ∈ Finset.range j, incrΩ A P w j (j - 1 - l) ω / DqΩ A P w j ω := by
  have hsum0 : 0 ≤ ∑ l ∈ Finset.range j, incrΩ A P w j (j - 1 - l) ω / DqΩ A P w j ω :=
    Finset.sum_nonneg fun l _ => div_nonneg (eucl_nonneg _) (DqΩ_nonneg j ω)
  rcases (DqΩ_nonneg (A := A) (P := P) (w := w) j ω).lt_or_eq with hD | hD
  · have h := eucl_le_telescope (fun n => A n ω) (P ω) (w ω) (hA0 ω) (hw0 ω) j
    have hrefl := Finset.sum_range_reflect
      (fun m => incrΩ A P w j m ω / DqΩ A P w j ω) j
    rw [hrefl, theta, ← Finset.sum_div, div_sub_one hD.ne', div_le_div_iff_of_pos_right hD]
    have e : ∀ m, incrΩ A P w j m ω = eucl ((A j ω * P ω) *ᵥ
        (kap (fun n => A n ω) (P ω) (w ω) (m + 1) - kap (fun n => A n ω) (P ω) (w ω) m)) :=
      fun m => rfl
    simp only [e]
    change eucl (A j ω *ᵥ w ω) - Dq (fun n => A n ω) (P ω) (w ω) j ≤ _
    linarith
  · have h0 : theta A P w j ω = 0 := by rw [theta, ← hD, div_zero]
    linarith

/-- **Lemma 5.8 (absolute case), moment bound for a transported segment, abstract form.**
`A m ω` is the backward transport over `m` steps from the terminal point, `P ω` a frame of the
terminal `G`, `w ω` the terminal orthogonal representative of `F/G`.  Hypotheses: the backward
norm on `G` over `l` steps from the intermediate point `m + 1` has rate `β` outside mass
`C e^{-cl}` (`hG`), the quotient lengths have the forward rate `γ` outside mass `C e^{-cN}`
(`hD`), `β + γ < 0` (the gap), and crude one-step bounds (`hbwd`, `hfwd`).  Conclusion: a
fractional moment of `θ_j = ‖q_j‖` is bounded uniformly in `j`. -/
theorem moment_theta (μ : Measure Ω) [IsProbabilityMeasure μ]
    (hAm : ∀ m, Measurable (A m)) (hPm : Measurable P) (hwm : Measurable w)
    (hA0 : ∀ ω, A 0 ω = 1) (hpos : ∀ m ω, 0 < gramDet (A m ω * P ω))
    (hw0 : ∀ ω, (P ω).transpose *ᵥ w ω = 0)
    {K β γ C c : ℝ} (hK : 1 ≤ K) (hβγ : β + γ < 0) (hc : 0 < c)
    (hbwd : ∀ ω n N x, (A (n + N) ω *ᵥ x) ⬝ᵥ (A (n + N) ω *ᵥ x) ≤
      K ^ N * ((A n ω *ᵥ x) ⬝ᵥ (A n ω *ᵥ x)))
    (hfwd : ∀ ω n N x, (A n ω *ᵥ x) ⬝ᵥ (A n ω *ᵥ x) ≤
      K ^ N * ((A (n + N) ω *ᵥ x) ⬝ᵥ (A (n + N) ω *ᵥ x)))
    (hG : ∀ m l : ℕ, μ {ω | ∃ v, Real.exp (2 * l * β) *
      (((A (m + 1) ω * P ω) *ᵥ v) ⬝ᵥ ((A (m + 1) ω * P ω) *ᵥ v)) <
        ((A (m + 1 + l) ω * P ω) *ᵥ v) ⬝ᵥ ((A (m + 1 + l) ω * P ω) *ᵥ v)} ≤
      ENNReal.ofReal (C * Real.exp (-c * l)))
    (hD : ∀ m N : ℕ, μ {ω | Real.exp (N * γ) * DqΩ A P w (m + N) ω < DqΩ A P w m ω} ≤
      ENNReal.ofReal (C * Real.exp (-c * N))) :
    ∃ p C' : ℝ, 0 < p ∧ p ≤ 1 ∧
      ∀ j, ∫⁻ ω, ENNReal.ofReal (theta A P w j ω) ^ p ∂μ ≤ ENNReal.ofReal C' := by
  have hK0 : 0 < K := by linarith
  obtain ⟨α, hαdef⟩ : ∃ α, α = -(β + γ) / 2 := ⟨_, rfl⟩
  have hα : 0 < α := by rw [hαdef]; linarith
  obtain ⟨K', hK'def⟩ : ∃ K', K' = K ^ 2 + K * Real.exp |γ| + 2 * max C 0 + 1 := ⟨_, rfl⟩
  have hCm : 0 ≤ max C 0 := le_max_right _ _
  have hK'1 : 1 ≤ K' := by
    rw [hK'def]; nlinarith [Real.exp_pos |γ|, sq_nonneg K, mul_pos hK0 (Real.exp_pos |γ|)]
  have hK'2 : K ^ 2 ≤ K' := by rw [hK'def]; nlinarith [Real.exp_pos |γ|]
  have hK'3 : K * Real.exp γ ≤ K' := by
    have : K * Real.exp γ ≤ K * Real.exp |γ| :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (le_abs_self γ)) hK0.le
    rw [hK'def]; nlinarith
  have hK'4 : 2 * max C 0 ≤ K' := by rw [hK'def]; nlinarith [Real.exp_pos |γ|]
  obtain ⟨p, C₀, hp, hp1, hC₀, hmain⟩ := prefix_moment (K := K') (α := α) (b := c)
    (A := 2 * Real.log K) (p₀ := 1) (κ := 1) (M := 0) hK'1 hα hc
    (mul_nonneg zero_le_two (Real.log_nonneg hK)) one_pos one_pos le_rfl
  refine ⟨p, 1 + C₀, hp, hp1, fun j => ?_⟩
  set S : Ω → ℝ≥0∞ := fun ω => ENNReal.ofReal (theta A P w j ω - 1) with hSdef
  have hSm : Measurable S := ENNReal.measurable_ofReal.comp
    ((measurable_theta hAm hPm hwm j).sub measurable_const)
  -- the hypotheses of `prefix_moment`
  have hSle : ∀ ω, S ω ≤ ENNReal.ofReal 0 * aSeq A P w j j ω +
      ∑ l ∈ Finset.range j, aSeq A P w j l ω * (fun _ _ => (1 : ℝ≥0∞)) l ω := by
    intro ω
    rw [ENNReal.ofReal_zero, zero_mul, zero_add]
    have e : ∑ l ∈ Finset.range j, aSeq A P w j l ω * (fun _ _ => (1 : ℝ≥0∞)) l ω =
        ∑ l ∈ Finset.range j, ENNReal.ofReal (incrΩ A P w j (j - 1 - l) ω / DqΩ A P w j ω) := by
      refine Finset.sum_congr rfl fun l hl => ?_
      rw [mul_one, aSeq]; simp only [Finset.mem_range.1 hl, ↓reduceIte]
    rw [e, ← ENNReal.ofReal_sum_of_nonneg
      (f := fun l => incrΩ A P w j (j - 1 - l) ω / DqΩ A P w j ω) fun l _ =>
      div_nonneg (eucl_nonneg _) (DqΩ_nonneg j ω)]
    exact ENNReal.ofReal_le_ofReal (theta_sub_one_le hA0 hw0 j ω)
  have htail : ∀ l, l ≤ j → μ {ω | ENNReal.ofReal (K' * Real.exp (-2 * α * l)) <
      aSeq A P w j l ω} ≤ ENNReal.ofReal (K' * Real.exp (-c * l)) := by
    intro l hl
    rcases hl.lt_or_eq with hl | hlj
    · obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 + l := ⟨j - 1 - l, by omega⟩
      have hml : m + 1 + l - 1 - l = m := by omega
      set SG := {ω | ∃ v, Real.exp (2 * l * β) *
        (((A (m + 1) ω * P ω) *ᵥ v) ⬝ᵥ ((A (m + 1) ω * P ω) *ᵥ v)) <
          ((A (m + 1 + l) ω * P ω) *ᵥ v) ⬝ᵥ ((A (m + 1 + l) ω * P ω) *ᵥ v)}
      set SD := {ω | Real.exp ((l + 1 : ℕ) * γ) * DqΩ A P w (m + (l + 1)) ω < DqΩ A P w m ω}
      have hsub : {ω | ENNReal.ofReal (K' * Real.exp (-2 * α * l)) <
          aSeq A P w (m + 1 + l) l ω} ⊆ SG ∪ SD := by
        intro ω hω
        have hω' : ENNReal.ofReal (K' * Real.exp (-2 * α * l)) <
            aSeq A P w (m + 1 + l) l ω := hω
        by_contra hcon
        rw [mem_union, not_or] at hcon
        have hGω : ∀ v, ((A (m + 1 + l) ω * P ω) *ᵥ v) ⬝ᵥ ((A (m + 1 + l) ω * P ω) *ᵥ v) ≤
            Real.exp (2 * l * β) * (((A (m + 1) ω * P ω) *ᵥ v) ⬝ᵥ ((A (m + 1) ω * P ω) *ᵥ v)) := by
          intro v
          by_contra hv
          exact hcon.1 ⟨v, not_le.1 hv⟩
        have hDω : DqΩ A P w m ω ≤
            Real.exp ((l + 1) * γ) * DqΩ A P w (m + 1 + l) ω := by
          have h2 : ¬ (Real.exp ((l + 1 : ℕ) * γ) * DqΩ A P w (m + (l + 1)) ω <
              DqΩ A P w m ω) := hcon.2
          have := not_lt.1 h2
          rw [show m + (l + 1) = m + 1 + l by omega] at this
          push_cast at this
          exact this
        have hinc := incr_le_of_good (fun n => A n ω) (P ω) (w ω) (m := m) (l := l) hK
          (fun n => hpos n ω) hGω (fun x => by simpa using hbwd ω m 1 x) hDω
        have hlt : l < m + 1 + l := by omega
        rw [aSeq] at hω'
        simp only [hlt, ↓reduceIte, hml] at hω'
        have hle : incrΩ A P w (m + 1 + l) m ω / DqΩ A P w (m + 1 + l) ω ≤
            K' * Real.exp (-2 * α * l) := by
          rcases (DqΩ_nonneg (A := A) (P := P) (w := w) (m + 1 + l) ω).lt_or_eq with hD0 | hD0
          · rw [div_le_iff₀ hD0]
            refine hinc.trans ?_
            refine mul_le_mul_of_nonneg_right ?_ hD0.le
            have e : K * Real.exp (l * β + (l + 1) * γ) =
                K * Real.exp γ * Real.exp (-2 * α * l) := by
              rw [mul_assoc, ← Real.exp_add, hαdef]; congr 2; ring
            rw [e]
            exact mul_le_mul_of_nonneg_right hK'3 (Real.exp_pos _).le
          · rw [← hD0, div_zero]; positivity
        exact absurd hω' (not_lt.2 (ENNReal.ofReal_le_ofReal hle))
      refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
      have h1 := hG m l
      have h2 := hD m (l + 1)
      refine (add_le_add h1 h2).trans ?_
      have hx : 0 ≤ max C 0 * Real.exp (-c * l) := mul_nonneg hCm (Real.exp_pos _).le
      have h3 : ENNReal.ofReal (C * Real.exp (-c * l)) ≤
          ENNReal.ofReal (max C 0 * Real.exp (-c * l)) :=
        ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
      have h4 : ENNReal.ofReal (C * Real.exp (-c * ((l + 1 : ℕ) : ℝ))) ≤
          ENNReal.ofReal (max C 0 * Real.exp (-c * l)) := by
        refine ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_right (le_max_left _ _)
          (Real.exp_pos _).le).trans (mul_le_mul_of_nonneg_left ?_ hCm))
        refine Real.exp_le_exp.2 ?_
        push_cast
        nlinarith
      refine (add_le_add h3 h4).trans ?_
      rw [← ENNReal.ofReal_add hx hx]
      refine ENNReal.ofReal_le_ofReal ?_
      have := mul_le_mul_of_nonneg_right hK'4 (Real.exp_pos (-c * l)).le
      linarith
    · -- `a_j = 0`
      have hnl : ¬ l < j := by omega
      clear hlj
      have e : {ω | ENNReal.ofReal (K' * Real.exp (-2 * α * l)) < aSeq A P w j l ω} = ∅ := by
        ext ω
        simp [aSeq, hnl]
      rw [e, measure_empty]
      exact zero_le
  have he_tail : ∀ l, l < j → ∀ t : ℝ, 1 ≤ t → μ {ω | ENNReal.ofReal t <
      (fun _ _ => (1 : ℝ≥0∞)) l ω} ≤ ENNReal.ofReal (K' * t ^ (-(1 : ℝ))) := by
    intro l _ t ht
    have e : {ω : Ω | ENNReal.ofReal t < (fun _ _ => (1 : ℝ≥0∞)) l ω} = ∅ := by
      ext ω
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_lt]
      exact ENNReal.one_le_ofReal.2 ht
    rw [e, measure_empty]
    exact zero_le
  have hcrude : ∀ l, l < j → ∀ ω, aSeq A P w j l ω ≤
      ENNReal.ofReal (K' * Real.exp (2 * Real.log K * l)) := by
    intro l hl ω
    obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 + l := ⟨j - 1 - l, by omega⟩
    have hml : m + 1 + l - 1 - l = m := by omega
    rw [aSeq]
    simp only [hl, ↓reduceIte, hml]
    refine ENNReal.ofReal_le_ofReal ?_
    have hinc := incr_le_crude (fun n => A n ω) (P ω) (w ω) (m := m) (l := l) hK
      (fun n => hpos n ω) (hbwd ω) (hfwd ω)
    have hKe : K ^ (2 * (l + 1)) ≤ K' * Real.exp (2 * Real.log K * l) := by
      have e : K ^ (2 * (l + 1)) = K ^ 2 * Real.exp (2 * Real.log K * l) := by
        rw [show 2 * Real.log K * l = (2 * l : ℕ) * Real.log K by push_cast; ring,
          Real.exp_natCast_mul, Real.exp_log hK0, ← pow_add]
        congr 1
        ring
      rw [e]
      exact mul_le_mul_of_nonneg_right hK'2 (Real.exp_pos _).le
    rcases (DqΩ_nonneg (A := A) (P := P) (w := w) (m + 1 + l) ω).lt_or_eq with hD0 | hD0
    · rw [div_le_iff₀ hD0]
      exact hinc.trans (mul_le_mul_of_nonneg_right hKe hD0.le)
    · rw [← hD0, div_zero]; positivity
  have hmom : ∀ l, l < j → ∫⁻ ω, (aSeq A P w j l ω * (fun _ _ => (1 : ℝ≥0∞)) l ω) ^ (1 : ℝ) ∂μ ≤
      ENNReal.ofReal (K' * Real.exp (2 * Real.log K * l)) := by
    intro l hl
    simp only [mul_one, ENNReal.rpow_one]
    refine (lintegral_mono fun ω => hcrude l hl ω).trans ?_
    rw [lintegral_const, measure_univ, mul_one]
  have hmomj : ∫⁻ ω, aSeq A P w j j ω ^ (1 : ℝ) ∂μ ≤
      ENNReal.ofReal (K' * Real.exp (2 * Real.log K * j)) := by
    have e : ∀ ω, aSeq A P w j j ω = 0 := fun ω => by simp [aSeq]
    simp only [e, ENNReal.rpow_one, lintegral_zero]
    exact zero_le
  have hS := hmain μ j (aSeq A P w j) (fun _ _ => (1 : ℝ≥0∞)) S (measurable_aSeq hAm hPm hwm j)
    (fun _ => measurable_const) hSm hSle htail he_tail hmom hmomj
  have hpt : ∀ ω, ENNReal.ofReal (theta A P w j ω) ^ p ≤ 1 + S ω ^ p := by
    intro ω
    have h1 : ENNReal.ofReal (theta A P w j ω) ≤ 1 + S ω := by
      have := ENNReal.ofReal_add_le (p := 1) (q := theta A P w j ω - 1)
      rw [ENNReal.ofReal_one, add_sub_cancel] at this
      exact this
    refine (ENNReal.rpow_le_rpow h1 hp.le).trans ?_
    have := ENNReal.rpow_add_le_add_rpow 1 (S ω) hp.le hp1
    rwa [ENNReal.one_rpow] at this
  calc ∫⁻ ω, ENNReal.ofReal (theta A P w j ω) ^ p ∂μ ≤ ∫⁻ ω, (1 + S ω ^ p) ∂μ :=
        lintegral_mono hpt
    _ = 1 + ∫⁻ ω, S ω ^ p ∂μ := by
        rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
    _ ≤ 1 + ENNReal.ofReal C₀ := add_le_add le_rfl hS
    _ = ENNReal.ofReal (1 + C₀) := by rw [ENNReal.ofReal_add zero_le_one hC₀, ENNReal.ofReal_one]

end Prob

/-! ### Deterministic facts for Corollary 5.9 -/

/-- at the terminal time the quotient length is `|w|` (orthogonal representative) -/
lemma res_of_orth {P : Matrix (Fin d) (Fin r) ℝ} {w : Fin d → ℝ} (hw : P.transpose *ᵥ w = 0) :
    res P w = w := by
  rw [res, coef, hw, Matrix.mulVec_zero, Matrix.mulVec_zero, sub_zero]

/-- columns of `[P | w]` -/
lemma snocCol_mulVec (P : Matrix (Fin d) (Fin r) ℝ) (w : Fin d → ℝ) (x : Fin (r + 1) → ℝ) :
    snocCol P w *ᵥ x = P *ᵥ (fun k => x k.castSucc) + x (Fin.last r) • w := by
  ext a
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc, mul_comm]

/-- **(5.11), first estimate, deterministic part** ("adjoin the fixed terminal
representative"): on `F_Y = span[P | w]` with `w ⊥ P`, if `b |A P c| ≤ |P c|` for all `c` and
`b |A w| ≤ θ |w|`, then `b |A v| ≤ (1 + θ) |v|`. -/
lemma norm_le_of_orth_split {A : Matrix (Fin d) (Fin d) ℝ} {P : Matrix (Fin d) (Fin r) ℝ}
    {w : Fin d → ℝ} (hw : P.transpose *ᵥ w = 0) {b θ : ℝ} (hb : 0 ≤ b) (hθ : 0 ≤ θ)
    (hG : ∀ c, b * eucl (A *ᵥ (P *ᵥ c)) ≤ eucl (P *ᵥ c))
    (hW : b * eucl (A *ᵥ w) ≤ θ * eucl w) (x : Fin (r + 1) → ℝ) :
    b * eucl (A *ᵥ (snocCol P w *ᵥ x)) ≤ (1 + θ) * eucl (snocCol P w *ᵥ x) := by
  set c : Fin r → ℝ := fun k => x k.castSucc
  set t := x (Fin.last r)
  rw [snocCol_mulVec]
  have horth : (P *ᵥ c) ⬝ᵥ w = 0 := by
    rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hw,
      zero_dotProduct]
  have hpy : eucl (P *ᵥ c + t • w) ^ 2 = eucl (P *ᵥ c) ^ 2 + eucl (t • w) ^ 2 := by
    rw [eucl_sq, eucl_sq, eucl_sq, add_dotProduct, dotProduct_add, dotProduct_add,
      dotProduct_smul, horth, smul_dotProduct, dotProduct_comm w (P *ᵥ c), horth]
    simp
  have h1 : eucl (P *ᵥ c) ≤ eucl (P *ᵥ c + t • w) := by
    refine (pow_le_pow_iff_left₀ (eucl_nonneg _) (eucl_nonneg _) two_ne_zero).1 ?_
    rw [hpy]; nlinarith [sq_nonneg (eucl (t • w))]
  have h2 : eucl (t • w) ≤ eucl (P *ᵥ c + t • w) := by
    refine (pow_le_pow_iff_left₀ (eucl_nonneg _) (eucl_nonneg _) two_ne_zero).1 ?_
    rw [hpy]; nlinarith [sq_nonneg (eucl (P *ᵥ c))]
  rw [eucl_smul] at h2
  rw [Matrix.mulVec_add, Matrix.mulVec_smul]
  calc b * eucl (A *ᵥ (P *ᵥ c) + t • (A *ᵥ w))
      ≤ b * (eucl (A *ᵥ (P *ᵥ c)) + |t| * eucl (A *ᵥ w)) := by
        refine mul_le_mul_of_nonneg_left ((eucl_add_le _ _).trans ?_) hb
        rw [eucl_smul]
    _ = b * eucl (A *ᵥ (P *ᵥ c)) + |t| * (b * eucl (A *ᵥ w)) := by ring
    _ ≤ eucl (P *ᵥ c) + |t| * (θ * eucl w) :=
        add_le_add (hG c) (mul_le_mul_of_nonneg_left hW (abs_nonneg t))
    _ = eucl (P *ᵥ c) + θ * (|t| * eucl w) := by ring
    _ ≤ eucl (P *ᵥ c + t • w) + θ * eucl (P *ᵥ c + t • w) :=
        add_le_add h1 (mul_le_mul_of_nonneg_left h2 hθ)
    _ = (1 + θ) * eucl (P *ᵥ c + t • w) := by ring

/-- tightness from a uniform fractional moment (Markov) -/
lemma tight_of_moment {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {f : ℕ → Ω → ℝ}
    (hf : ∀ j, Measurable (f j)) {p C : ℝ} (hp : 0 < p)
    (hmom : ∀ j, ∫⁻ ω, ENNReal.ofReal (f j ω) ^ p ∂μ ≤ ENNReal.ofReal C) :
    ∀ η : ℝ≥0∞, 0 < η → ∃ K : ℝ, ∀ j, μ {ω | K < f j ω} ≤ η := by
  intro η hη
  rcases eq_or_ne η ∞ with rfl | hηtop
  · exact ⟨0, fun j => le_top⟩
  have hη' : 0 < η.toReal := ENNReal.toReal_pos hη.ne' hηtop
  have hlim : Tendsto (fun t : ℝ => C * t ^ (-p)) atTop (𝓝 0) := by
    have h := (tendsto_rpow_neg_atTop hp).const_mul C
    rwa [mul_zero] at h
  obtain ⟨t, ht⟩ := ((hlim.eventually (gt_mem_nhds hη')).and (eventually_ge_atTop 1)).exists
  have ht0 : 0 < t := by linarith [ht.2]
  refine ⟨t, fun j => ?_⟩
  have hsub : {ω | t < f j ω} ⊆ {ω | ENNReal.ofReal t < ENNReal.ofReal (f j ω)} :=
    fun ω hω => (ENNReal.ofReal_lt_ofReal_iff_of_nonneg ht0.le).2 hω
  refine (measure_mono hsub).trans ?_
  refine (measure_gt_le_of_fractional_moment μ (ENNReal.measurable_ofReal.comp (hf j)) hp
    (hmom j) ht0).trans ?_
  rw [div_eq_mul_inv, ← Real.rpow_neg ht0.le]
  exact (ENNReal.ofReal_le_ofReal ht.1.le).trans_eq (ENNReal.ofReal_toReal hηtop)

/-! ### A terminal orthogonal representative of `F/G` -/

section TermRep

/-- `P' [c | u] = [P' c | P' u]` for a rectangular `P'` -/
lemma mul_snocCol_rect {k : ℕ} (P' : Matrix (Fin d) (Fin k) ℝ) (c : Matrix (Fin k) (Fin r) ℝ)
    (u : Fin k → ℝ) : P' * snocCol c u = snocCol (P' * c) (P' *ᵥ u) := by
  ext a l
  refine Fin.lastCases ?_ (fun l => ?_) l
  · simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]
  · simp [Matrix.mul_apply]

open Classical in
/-- the orthogonal residual of the `i`-th column of `P'` with respect to `P` -/
noncomputable def colRes (P : Matrix (Fin d) (Fin r) ℝ) (P' : Matrix (Fin d) (Fin (r + 1)) ℝ)
    (i : Fin (r + 1)) : Fin d → ℝ :=
  res P (P' *ᵥ Pi.single i 1)

open Classical in
/-- **the terminal orthogonal representative**: the first nonzero residual of a column of
the frame `P'` of `F` modulo the frame `P` of `G` (zero if there is none) -/
noncomputable def termRep (P : Matrix (Fin d) (Fin r) ℝ) (P' : Matrix (Fin d) (Fin (r + 1)) ℝ) :
    Fin d → ℝ :=
  ∑ i, if (∀ i' < i, colRes P P' i' = 0) ∧ colRes P P' i ≠ 0 then colRes P P' i else 0

lemma termRep_orth {P : Matrix (Fin d) (Fin r) ℝ} (hP : 0 < gramDet P)
    (P' : Matrix (Fin d) (Fin (r + 1)) ℝ) : P.transpose *ᵥ termRep P P' = 0 := by
  classical
  rw [termRep, Matrix.mulVec_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  split_ifs
  · exact res_orth hP _
  · exact Matrix.mulVec_zero _

/-- if `G ⊂ F` (`P = P' c`) and `P'` has full rank, some column has a nonzero residual -/
lemma exists_colRes_ne {P : Matrix (Fin d) (Fin r) ℝ} {P' : Matrix (Fin d) (Fin (r + 1)) ℝ}
    (hP' : 0 < gramDet P') {c : Matrix (Fin (r + 1)) (Fin r) ℝ}
    (hc : P = P' * c) : ∃ i, colRes P P' i ≠ 0 := by
  classical
  by_contra hcon
  push Not at hcon
  have hinj := (gramDet_pos_iff P').1 hP'
  -- every basis vector is in the range of `c`
  have he : ∀ i : Fin (r + 1), c *ᵥ coef P (P' *ᵥ Pi.single i 1) = Pi.single i 1 := by
    intro i
    have h0 := hcon i
    rw [colRes, res, sub_eq_zero] at h0
    have h1 : P' *ᵥ Pi.single i 1 = P' *ᵥ (c *ᵥ coef P (P' *ᵥ Pi.single i 1)) := by
      rw [Matrix.mulVec_mulVec, ← hc]; exact h0
    exact (hinj h1).symm
  have htop : LinearMap.range c.mulVecLin = ⊤ := by
    refine eq_top_iff.2 fun x _ => ⟨∑ i, x i • coef P (P' *ᵥ Pi.single i 1), ?_⟩
    rw [Matrix.mulVecLin_apply, Matrix.mulVec_sum]
    simp only [Matrix.mulVec_smul, he]
    ext a
    simp [Finset.sum_apply, Pi.single_apply]
  have h1 := LinearMap.finrank_range_le c.mulVecLin
  rw [htop, finrank_top, Module.finrank_fin_fun, Module.finrank_fin_fun] at h1
  omega

/-- **the terminal representative completes the frame of `G` to a frame of `F`**:
`[P | termRep] = P' E` with `E` invertible -/
lemma termRep_frame {P : Matrix (Fin d) (Fin r) ℝ} {P' : Matrix (Fin d) (Fin (r + 1)) ℝ}
    (hP : 0 < gramDet P) (hP' : 0 < gramDet P') {c : Matrix (Fin (r + 1)) (Fin r) ℝ}
    (hc : P = P' * c) :
    ∃ E : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ, IsUnit E.det ∧
      snocCol P (termRep P P') = P' * E := by
  classical
  obtain ⟨i₀, hi₀, hmin⟩ : ∃ i₀, colRes P P' i₀ ≠ 0 ∧ ∀ i, colRes P P' i ≠ 0 → i₀ ≤ i := by
    obtain ⟨i, hi⟩ := exists_colRes_ne hP' hc
    refine ⟨Finset.min' (Finset.univ.filter fun i => colRes P P' i ≠ 0) ⟨i, by simp [hi]⟩,
      ?_, fun i' hi' => Finset.min'_le _ _ (by simp [hi'])⟩
    have := Finset.min'_mem (Finset.univ.filter fun i => colRes P P' i ≠ 0) ⟨i, by simp [hi]⟩
    simpa using this
  have hw : termRep P P' = colRes P P' i₀ := by
    rw [termRep, Finset.sum_eq_single i₀]
    · have hcond : (∀ i' < i₀, colRes P P' i' = 0) ∧ colRes P P' i₀ ≠ 0 :=
        ⟨fun i' hi' => by by_contra h; exact absurd (hmin i' h) (not_le.2 hi'), hi₀⟩
      exact ite_eq_left_iff.2 fun h => absurd hcond h
    · intro i _ hne
      have hcond : ¬ ((∀ i' < i, colRes P P' i' = 0) ∧ colRes P P' i ≠ 0) := by
        rintro ⟨hlt, hi⟩
        rcases lt_or_gt_of_ne hne with h | h
        · exact absurd (hmin i hi) (not_le.2 h)
        · exact hi₀ (hlt i₀ h)
      exact ite_eq_right_iff.2 fun h => absurd h hcond
    · simp
  set u : Fin (r + 1) → ℝ := Pi.single i₀ 1 - c *ᵥ coef P (P' *ᵥ Pi.single i₀ 1)
  have hwu : termRep P P' = P' *ᵥ u := by
    rw [hw, colRes, res, Matrix.mulVec_sub, hc, Matrix.mulVec_mulVec]
  refine ⟨snocCol c u, ?_, ?_⟩
  · have hw0 : termRep P P' ≠ 0 := hw ▸ hi₀
    have hpos : 0 < gramDet (snocCol P (termRep P P')) := by
      rw [gramDet_snocCol_res hP, res_of_orth (termRep_orth hP P')]
      refine mul_pos hP (pow_pos ?_ 2)
      rcases (eucl_nonneg (termRep P P')).lt_or_eq with h | h
      · exact h
      · exfalso
        have h2 : termRep P P' ⬝ᵥ termRep P P' = 0 := by rw [← eucl_sq, ← h]; ring
        exact hw0 (dotProduct_self_eq_zero.1 h2)
    have e : snocCol P (termRep P P') = P' * snocCol c u := by
      rw [mul_snocCol_rect, ← hc, hwu]
    rw [e, gramDet_mul_right] at hpos
    refine isUnit_iff_ne_zero.2 fun h0 => ?_
    rw [h0] at hpos
    simp at hpos
  · rw [mul_snocCol_rect, ← hc, hwu]

end TermRep

end Cor59Alg

/-! ## On the stratum -/

lemma SL2.aSL_neg_nat_add (n N : ℕ) :
    SL2.aSL (-((n + N : ℕ) : ℝ)) = SL2.aSL (-(N : ℝ)) * SL2.aSL (-(n : ℝ)) := by
  rw [SL2.aSL_mul]; congr 1; push_cast; ring

namespace Thm18

open Dynamics Moduli FlatGr Cor59Alg MixedCase

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type*} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}

namespace Cover

variable [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)}
  {G : Cover (g := g) (κ := κ) μ}

namespace FlatBundle

section Transport

variable (I : FlatInputs G)

/-- the backward transport `A(a_{-n}, Y)` in Hodge-orthonormal coordinates of `B` -/
noncomputable def Abw (n : ℕ) (ω : FlatBundle I 0) : Matrix (Fin (G.V.N - 2)) (Fin (G.V.N - 2)) ℝ :=
  cocB I (SL2.aSL (-(n : ℝ))) ω

/-- cocycle: `A_{n+N} = A(a_{-N}, a_{-n} Y) A_n` -/
lemma Abw_add (n N : ℕ) (ω : FlatBundle I 0) :
    Abw I (n + N) ω = cocB I (SL2.aSL (-(N : ℝ))) (SL2.aSL (-(n : ℝ)) • ω) * Abw I n ω := by
  rw [Abw, SL2.aSL_neg_nat_add, cocB_mul]; rfl

lemma Abw_zero (ω : FlatBundle I 0) : Abw I 0 ω = 1 := by
  rw [Abw, Nat.cast_zero, neg_zero, SL2.aSL_zero, cocB_one]

lemma isUnit_cocB (h : SL(2, ℝ)) (ω : FlatBundle I 0) : IsUnit (cocB I h ω).det :=
  isUnit_det_of_symp G.V.Jb_orth (cocB_symp I h ω)

lemma measurable_Abw (n : ℕ) : Measurable (Abw I n) := measurable_cocB I _

/-- the Hodge norm grows at most exponentially along the backward flow (one-step bound
`A_bdd_a` iterated) -/
lemma extNormSq_cocB_le (N : ℕ) (ω : FlatBundle I 0) :
    extNormSq 1 (cocB I (SL2.aSL (-(N : ℝ))) ω) ≤ ((81 : ℝ) ^ (G.V.N - 2)) ^ N := by
  induction N with
  | zero =>
    rw [Nat.cast_zero, neg_zero, SL2.aSL_zero, cocB_one, pow_zero]
    refine extNormSq_le_of_forall zero_le_one fun P => ?_
    rw [Matrix.one_mul, one_mul]
  | succ N ih =>
    have e : SL2.aSL (-((N + 1 : ℕ) : ℝ)) = SL2.aSL (-1) * SL2.aSL (-(N : ℝ)) := by
      rw [SL2.aSL_mul]; congr 1; push_cast; ring
    rw [e, cocB_mul, pow_succ, mul_comm (((81 : ℝ) ^ (G.V.N - 2)) ^ N)]
    exact (extNormSq_mul_le _ _).trans (mul_le_mul (extNormSq_cocB_aSL_le I 1 _) ih
      (extNormSq_nonneg _) (by positivity))

/-- crude backward bound `|A_{n+N} x|² ≤ K^N |A_n x|²` -/
lemma Abw_bwd (ω : FlatBundle I 0) (n N : ℕ) (x : Fin (G.V.N - 2) → ℝ) :
    (Abw I (n + N) ω *ᵥ x) ⬝ᵥ (Abw I (n + N) ω *ᵥ x) ≤
      ((81 : ℝ) ^ (G.V.N - 2)) ^ N * ((Abw I n ω *ᵥ x) ⬝ᵥ (Abw I n ω *ᵥ x)) := by
  rw [Abw_add, ← Matrix.mulVec_mulVec]
  exact (dot_mulVec_le_extNormSq_one _ _).trans
    (mul_le_mul_of_nonneg_right (extNormSq_cocB_le I N _) (dotProduct_self_nonneg' _))

/-- crude forward bound `|A_n x|² ≤ K^N |A_{n+N} x|²` (symplectic inverse) -/
lemma Abw_fwd (ω : FlatBundle I 0) (n N : ℕ) (x : Fin (G.V.N - 2) → ℝ) :
    (Abw I n ω *ᵥ x) ⬝ᵥ (Abw I n ω *ᵥ x) ≤
      ((81 : ℝ) ^ (G.V.N - 2)) ^ N * ((Abw I (n + N) ω *ᵥ x) ⬝ᵥ (Abw I (n + N) ω *ᵥ x)) := by
  set B := cocB I (SL2.aSL (-(N : ℝ))) (SL2.aSL (-(n : ℝ)) • ω)
  set y := Abw I n ω *ᵥ x
  have hB : IsUnit B.det := isUnit_cocB I _ _
  have e : y = B⁻¹ *ᵥ (B *ᵥ y) := by
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hB, Matrix.one_mulVec]
  rw [Abw_add, ← Matrix.mulVec_mulVec]
  change y ⬝ᵥ y ≤ _ * ((B *ᵥ y) ⬝ᵥ (B *ᵥ y))
  conv_lhs => rw [e]
  refine (dot_mulVec_le_extNormSq_one _ _).trans ?_
  rw [extNormSq_inv_of_symplectic G.V.Jb_orth (cocB_symp I _ _)]
  exact mul_le_mul_of_nonneg_right (extNormSq_cocB_le I N _) (dotProduct_self_nonneg' _)

/-- the frame of a pushed plane: `frS(h • z) = cocB(h, π z) frS(z) c` -/
lemma frS_smul_bSub {k : ℕ} (h : SL(2, ℝ)) (z : bSub I k) :
    ∃ c : Matrix (Fin k) (Fin k) ℝ, IsUnit c.det ∧
      frS I k (h • z).1 = cocB I h (piB I k z.1) * frS I k z.1 * c := by
  obtain ⟨z, hz⟩ := z
  obtain ⟨⟨p, P⟩, rfl⟩ := mk_surjective I k z
  exact frL_smul I k h ((mem_bSub_mk I k _).1 hz)

lemma gramDet_Abw_pos {k : ℕ} (n : ℕ) (ω : FlatBundle I 0) (z : bSub I k) :
    0 < gramDet (Abw I n ω * frS I k z.1) :=
  gramDet_mul_left_pos (isUnit_cocB I _ _) ((gramDet_pos_iff _).1 (frS_pos I k z))

/-- `log` of the backward volume ratio along a pushed plane: for `z = a_{-n} F(Y)` the growth
cocycle over `N` more steps is `(log vol(A_{n+N} P)² - log vol(A_n P)²)/2` -/
lemma logJac_pushed {k : ℕ} (n N : ℕ) (ω : FlatBundle I 0) (z : bSub I k)
    (hz : piB I k z.1 = ω) :
    logJac (cocB I (SL2.aSL (-(N : ℝ))) (piB I k (SL2.aSL (-(n : ℝ)) • z).1))
        (frS I k (SL2.aSL (-(n : ℝ)) • z).1) =
      (Real.log (gramDet (Abw I (n + N) ω * frS I k z.1)) -
        Real.log (gramDet (Abw I n ω * frS I k z.1))) / 2 := by
  obtain ⟨c, hc, hfr⟩ := frS_smul_bSub I (SL2.aSL (-(n : ℝ))) z
  have hpi : piB I k (SL2.aSL (-(n : ℝ)) • z).1 = SL2.aSL (-(n : ℝ)) • ω := by
    change piB I k (SL2.aSL (-(n : ℝ)) • z.1) = _
    rw [piB_smul, hz]
  rw [hfr, hpi, hz, logJac_mul_right (isUnit_cocB I _ _) _ hc, logJac, Abw_add]
  simp only [Abw, Matrix.mul_assoc]

/-- the quotient lengths are positive -/
lemma DqΩ_pos {r : ℕ} {Fg : FlatBundle I 0 → bSub I r} {Fk : FlatBundle I 0 → bSub I (r + 1)}
    {w : FlatBundle I 0 → Fin (G.V.N - 2) → ℝ}
    {ω : FlatBundle I 0} (hwF : ∃ E : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ, IsUnit E.det ∧
      snocCol (frS I r (Fg ω).1) (w ω) = frS I (r + 1) (Fk ω).1 * E) (n : ℕ) :
    0 < DqΩ (Abw I) (fun ω => frS I r (Fg ω).1) w n ω := by
  obtain ⟨E, hE, hwE⟩ := hwF
  exact (log_eucl_res_eq (A := Abw I n ω) hE hwE (gramDet_Abw_pos I n ω (Fg ω))
    (gramDet_Abw_pos I n ω (Fk ω))).1

/-- at the terminal point the quotient length is `|w|` (orthogonal representative) -/
lemma DqΩ_zero {r : ℕ} {Fg : FlatBundle I 0 → bSub I r} {w : FlatBundle I 0 → Fin (G.V.N - 2) → ℝ}
    (hw0 : ∀ ω, (frS I r (Fg ω).1).transpose *ᵥ w ω = 0) (ω : FlatBundle I 0) :
    DqΩ (Abw I) (fun ω => frS I r (Fg ω).1) w 0 ω = eucl (w ω) := by
  change eucl (res (Abw I 0 ω * frS I r (Fg ω).1) (Abw I 0 ω *ᵥ w ω)) = _
  rw [Abw_zero, Matrix.one_mul, Matrix.one_mulVec, res_of_orth (hw0 ω)]

end Transport

/-! ### Pushing lifts along the backward flow -/

section Push

variable {I : FlatInputs G}

lemma map_bwd_uInv (ρ : Measure (FlatBundle I 0))
    (hρ : ∀ t : ℝ, ρ.map (fun x => SL2.uSL t • x) = ρ) (n : ℕ) (t : ℝ) :
    (ρ.map fun x => SL2.aSL (-(n : ℝ)) • x).map (fun x => SL2.uSL t • x) =
      ρ.map fun x => SL2.aSL (-(n : ℝ)) • x :=
  BackwardMoments.map_uSL_bwd ρ hρ n t

lemma map_bwd_heights {ι : Type*} (ρ : Measure (FlatBundle I 0))
    (F : ι → unitAreaLocus A → ℝ≥0∞) (Cb : ι → ℝ≥0∞)
    (hH : ∀ (s : ℕ) (a : ι), ∫⁻ x, F a (proj I 0 x) ∂(ρ.map fun x => SL2.aSL (-(s : ℝ)) • x) ≤
      Cb a) (n : ℕ) :
    ∀ (s : ℕ) (a : ι), ∫⁻ x, F a (proj I 0 x) ∂((ρ.map fun x => SL2.aSL (-(n : ℝ)) • x).map
      fun x => SL2.aSL (-(s : ℝ)) • x) ≤ Cb a := by
  intro s a
  rw [Measure.map_map (BackwardMoments.measurable_smul_const _)
    (BackwardMoments.measurable_smul_const _)]
  have e : ((fun x : FlatBundle I 0 => SL2.aSL (-(s : ℝ)) • x) ∘
      fun x => SL2.aSL (-(n : ℝ)) • x) = fun x => SL2.aSL (-((n + s : ℕ) : ℝ)) • x := by
    funext x
    simp only [Function.comp_apply, ← mul_smul, SL2.aSL_neg_nat_add]
  rw [e]
  exact hH (n + s) a

/-- **the pushed lift**: `ρ{ω | a_{-n} F(ω) ∈ S} ≤ B` whenever every `U`-invariant
probability lift of `(a_{-n})_* ρ` gives `S` mass at most `B` -/
lemma measure_pushed_le {k : ℕ} (ρ : Measure (FlatBundle I 0)) [IsProbabilityMeasure ρ]
    {Fk : FlatBundle I 0 → bSub I k} (hFk : Measurable Fk) (hπ : ∀ ω, piB I k (Fk ω).1 = ω)
    (hFU : ∀ t : ℝ, (ρ.map Fk).map (fun z => SL2.uSL t • z) = ρ.map Fk) (n : ℕ)
    (S : Set (bSub I k)) {B : ℝ}
    (hB : ∀ ν : Measure (bSub I k), IsProbabilityMeasure ν →
      (∀ t : ℝ, ν.map (fun z => SL2.uSL t • z) = ν) →
      ν.map (fun z => piB I k z.1) = ρ.map (fun x => SL2.aSL (-(n : ℝ)) • x) → ν.real S ≤ B) :
    ρ ((fun ω => SL2.aSL (-(n : ℝ)) • Fk ω) ⁻¹' S) ≤ ENNReal.ofReal B := by
  set h := SL2.aSL (-(n : ℝ))
  have hf : Measurable fun ω => h • Fk ω := (BackwardMoments.measurable_smul_const h).comp hFk
  set ν := ρ.map fun ω => h • Fk ω
  have hνdef : ν = (ρ.map Fk).map (fun z => h • z) := by
    rw [Measure.map_map (BackwardMoments.measurable_smul_const h) hFk]; rfl
  have hνU : ∀ t : ℝ, ν.map (fun z => SL2.uSL t • z) = ν := by
    rw [hνdef]; exact fun t => BackwardMoments.map_uSL_bwd (ρ.map Fk) hFU n t
  have hmπ : Measurable fun z : bSub I k => piB I k z.1 :=
    (continuous_piB I k).measurable.comp measurable_subtypeVal
  have hνπ : ν.map (fun z => piB I k z.1) = ρ.map (fun x => h • x) := by
    rw [Measure.map_map hmπ hf]
    congr 1
    funext ω
    change piB I k (h • (Fk ω).1) = h • ω
    rw [piB_smul, hπ]
  have hb := hB ν inferInstance hνU hνπ
  calc ρ ((fun ω => h • Fk ω) ⁻¹' S) ≤ ν S := Measure.le_map_apply hf.aemeasurable S
    _ = ENNReal.ofReal (ν.real S) := (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
    _ ≤ ENNReal.ofReal B := ENNReal.ofReal_le_ofReal hb

end Push

/-! ### Exponential tails along the backward orbit, from the Oseledets input -/

lemma ofReal_exp_le {C C' c c' : ℝ} (hC : C ≤ C') (hC' : 0 ≤ C') (hc : c' ≤ c) (l : ℕ) :
    ENNReal.ofReal (C * Real.exp (-c * l)) ≤ ENNReal.ofReal (C' * Real.exp (-c' * l)) := by
  refine ENNReal.ofReal_le_ofReal ?_
  have h1 : Real.exp (-c * l) ≤ Real.exp (-c' * l) :=
    Real.exp_le_exp.2 (by nlinarith [(Nat.cast_nonneg l : (0 : ℝ) ≤ l)])
  calc C * Real.exp (-c * l) ≤ C' * Real.exp (-c * l) :=
        mul_le_mul_of_nonneg_right hC (Real.exp_pos _).le
    _ ≤ C' * Real.exp (-c' * l) := mul_le_mul_of_nonneg_left h1 hC'

section Tails

variable {𝔐 : SurfaceModel g κ A} (SI : StratumInputs 𝔐 μ) (FI : FlatInputs SI.G) (hg : 2 ≤ g)
  (hκ : ∀ i, 1 ≤ κ i) (x₀ : unitAreaLocus A)
  (hμ : IsAffineInvariantMeasure (abelianPeriodDim g m) A μ)
  (herg : ErgodicSMul SL(2, ℝ) (unitAreaLocus A) μ)
  (hsupp : μ.support = closure (MulAction.orbit SL(2, ℝ) x₀))
  (hdec : BackwardMoments.HasErgodicDecomposition g κ A SL2.upperTriangular)
  (hdich : BackwardMoments.SupportDichotomy g κ A 𝔐 x₀)
  (huniq : BackwardMoments.AffineUnique g κ A x₀ μ)
  (F : 𝔐.excludedLoci x₀ → unitAreaLocus A → ℝ≥0∞)
  (hF : ∀ a, IsRegularHeight a.1 (F a)) (a₀ : 𝔐.excludedLoci x₀)
  (O : ∀ b, 2 * b ≤ SI.G.V.N - 2 → OseledetsInput SI b)
  (Cb : 𝔐.excludedLoci x₀ → ℝ≥0∞) (hCb : ∀ a, Cb a ≠ ∞) (ρ : Measure (FlatBundle FI 0))
  [IsProbabilityMeasure ρ] (hρ : ∀ t : ℝ, ρ.map (fun x => SL2.uSL t • x) = ρ)
  (hH : ∀ (s : ℕ) (a : 𝔐.excludedLoci x₀),
    ∫⁻ x, F a (proj FI 0 x) ∂(ρ.map fun x => SL2.aSL (-(s : ℝ)) • x) ≤ Cb a)

include hg hκ hμ herg hsupp hdec hdich huniq hF a₀ O hCb hρ hH

/-- **Backward norm on `G = F_r` along the orbit** (Proposition 5.3 (ii), operator norm, read
at the intermediate point `Z = a_{-n} Y` over `l` more steps): outside `ρ`-mass `C e^{-cl}`,
`|A_{n+l} P v|² ≤ e^{2l(-λ_r+ε)} |A_n P v|²` for all `v`, uniformly in `n`.  The plane at
`a_{-n} Y` is the transport `A_n G_Y`, and the law of `a_{-n} G_Y` is the `U`-invariant lift
`(a_{-n})_*(ρ.map Fg)` of `(a_{-n})_* ρ`, so `backward_opNorm_of_oseledets` applies to it. -/
theorem tail_G [𝔐.CoverFacts] {r : ℕ} (hr : 0 < r) (hrN : r ≤ SI.G.V.N - 2)
    {Fg : FlatBundle FI 0 → bSub FI r} (hFg : Measurable Fg)
    (hπFg : ∀ ω, piB FI r (Fg ω).1 = ω)
    (hFU : ∀ t : ℝ, (ρ.map Fg).map (fun z => SL2.uSL t • z) = ρ.map Fg) {ε : ℝ} (hε : 0 < ε) :
    ∃ C c : ℝ, 0 < c ∧ ∀ n l : ℕ, ρ {ω | ∃ v : Fin r → ℝ,
      Real.exp (2 * l * (SI.Λ (r - 1) - SI.Λ r + ε)) *
        (((Abw FI n ω * frS FI r (Fg ω).1) *ᵥ v) ⬝ᵥ ((Abw FI n ω * frS FI r (Fg ω).1) *ᵥ v)) <
      ((Abw FI (n + l) ω * frS FI r (Fg ω).1) *ᵥ v) ⬝ᵥ
        ((Abw FI (n + l) ω * frS FI r (Fg ω).1) *ᵥ v)} ≤
      ENNReal.ofReal (C * Real.exp (-c * l)) := by
  obtain ⟨C, c, hc, hop⟩ := backward_opNorm_of_oseledets SI FI hg hκ x₀ hμ herg hsupp hdec
    hdich huniq F hF a₀ O r hr hrN Cb hCb hε
  refine ⟨C, c, hc, fun n l => ?_⟩
  set S : Set (bSub FI r) := {z | ∃ v : Fin r → ℝ,
    Real.exp (2 * l * (SI.Λ (r - 1) - SI.Λ r + ε)) *
      ((frS FI r z.1 *ᵥ v) ⬝ᵥ (frS FI r z.1 *ᵥ v)) <
    (cocB FI (SL2.aSL (-(l : ℝ))) (piB FI r z.1) *ᵥ (frS FI r z.1 *ᵥ v)) ⬝ᵥ
      (cocB FI (SL2.aSL (-(l : ℝ))) (piB FI r z.1) *ᵥ (frS FI r z.1 *ᵥ v))} with hSdef
  have hS := measure_pushed_le ρ hFg hπFg hFU n S (B := C * Real.exp (-c * l))
    fun ν hν hνU hνπ => hop l _ inferInstance (map_bwd_uInv ρ hρ n)
      (map_bwd_heights ρ F Cb hH n) ν hν hνU hνπ
  refine le_trans (measure_mono ?_) hS
  rintro ω ⟨v, hv⟩
  obtain ⟨c', hc', hfr⟩ := frS_smul_bSub FI (SL2.aSL (-(n : ℝ))) (Fg ω)
  have hpi : piB FI r (SL2.aSL (-(n : ℝ)) • Fg ω).1 = SL2.aSL (-(n : ℝ)) • ω := by
    change piB FI r (SL2.aSL (-(n : ℝ)) • (Fg ω).1) = _
    rw [piB_smul, hπFg]
  have e1 : frS FI r (SL2.aSL (-(n : ℝ)) • Fg ω).1 *ᵥ (c'⁻¹ *ᵥ v) =
      (Abw FI n ω * frS FI r (Fg ω).1) *ᵥ v := by
    rw [hfr, hπFg, Matrix.mulVec_mulVec, Matrix.mul_assoc _ c', Matrix.mul_nonsing_inv _ hc',
      Matrix.mul_one]
    rfl
  have e2 : cocB FI (SL2.aSL (-(l : ℝ))) (piB FI r (SL2.aSL (-(n : ℝ)) • Fg ω).1) *ᵥ
      ((Abw FI n ω * frS FI r (Fg ω).1) *ᵥ v) = (Abw FI (n + l) ω * frS FI r (Fg ω).1) *ᵥ v := by
    rw [hpi, Abw_add, Matrix.mulVec_mulVec, Matrix.mul_assoc]
  have key : Real.exp (2 * l * (SI.Λ (r - 1) - SI.Λ r + ε)) *
      ((frS FI r (SL2.aSL (-(n : ℝ)) • Fg ω).1 *ᵥ (c'⁻¹ *ᵥ v)) ⬝ᵥ
        (frS FI r (SL2.aSL (-(n : ℝ)) • Fg ω).1 *ᵥ (c'⁻¹ *ᵥ v))) <
      (cocB FI (SL2.aSL (-(l : ℝ))) (piB FI r (SL2.aSL (-(n : ℝ)) • Fg ω).1) *ᵥ
        (frS FI r (SL2.aSL (-(n : ℝ)) • Fg ω).1 *ᵥ (c'⁻¹ *ᵥ v))) ⬝ᵥ
      (cocB FI (SL2.aSL (-(l : ℝ))) (piB FI r (SL2.aSL (-(n : ℝ)) • Fg ω).1) *ᵥ
        (frS FI r (SL2.aSL (-(n : ℝ)) • Fg ω).1 *ᵥ (c'⁻¹ *ᵥ v))) := by
    rw [e1, e2]; exact hv
  exact ⟨c'⁻¹ *ᵥ v, key⟩

omit hρ in
/-- **Two-sided exponential tails of the quotient lengths** (`log b_j = λ_k j + o_ℙ(j)` along
the orbit, with exponential exceptions).  `D_n = dist(A_n w, A_n G_Y)` is the length of the
transported terminal class at `a_{-n} Y`; by base times height,
`log D_n = log |det E| + (log vol(A_n F_Y)² - log vol(A_n G_Y)²) / 2`
(`Cor59Alg.log_eucl_res_eq`), and the growth cocycle of the pushed lifts of `F_{r+1}` and `F_r`
(`growth_jac_stratum`, estimate (4.2) of Lemma 4.2) gives
`e^{N(λ-ε)} D_{n+N} ≤ D_n ≤ e^{N(λ+ε)} D_{n+N}` outside mass `C e^{-cN}`, `λ = Λ_{r+1} - Λ_r`.
Hypotheses on `w` (D): `[G_Y-frame | w] = F_Y-frame · E` with `E` invertible ("the chosen
terminal representative" of `F_Y/G_Y`). -/
theorem tail_D [𝔐.CoverFacts] {r : ℕ} (hr1 : r + 1 ≤ SI.G.V.N - 2)
    {Fg : FlatBundle FI 0 → bSub FI r} (hFg : Measurable Fg) (hπFg : ∀ ω, piB FI r (Fg ω).1 = ω)
    (hFgU : ∀ t : ℝ, (ρ.map Fg).map (fun z => SL2.uSL t • z) = ρ.map Fg)
    {Fk : FlatBundle FI 0 → bSub FI (r + 1)} (hFk : Measurable Fk)
    (hπFk : ∀ ω, piB FI (r + 1) (Fk ω).1 = ω)
    (hFkU : ∀ t : ℝ, (ρ.map Fk).map (fun z => SL2.uSL t • z) = ρ.map Fk)
    {w : FlatBundle FI 0 → Fin (SI.G.V.N - 2) → ℝ}
    (hwF : ∀ᵐ ω ∂ρ, ∃ E : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ, IsUnit E.det ∧
      snocCol (frS FI r (Fg ω).1) (w ω) = frS FI (r + 1) (Fk ω).1 * E)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C c : ℝ, 0 < c ∧ ∀ n N : ℕ,
      ρ {ω | Real.exp (N * (SI.Λ (r + 1) - SI.Λ r + ε)) *
          DqΩ (Abw FI) (fun ω => frS FI r (Fg ω).1) w (n + N) ω <
        DqΩ (Abw FI) (fun ω => frS FI r (Fg ω).1) w n ω} ≤ ENNReal.ofReal (C * Real.exp (-c * N)) ∧
      ρ {ω | DqΩ (Abw FI) (fun ω => frS FI r (Fg ω).1) w n ω <
        Real.exp (N * (SI.Λ (r + 1) - SI.Λ r - ε)) *
          DqΩ (Abw FI) (fun ω => frS FI r (Fg ω).1) w (n + N) ω} ≤
        ENNReal.ofReal (C * Real.exp (-c * N)) := by
  have hall := hrate_all_of_oseledets SI FI hg hκ x₀ hμ herg hsupp hdec hdich huniq F hF a₀ O
  have hrN : r ≤ SI.G.V.N - 2 := by omega
  obtain ⟨C₁, c₁, hc₁, hk⟩ := growth_jac_stratum FI (r + 1) (fun a => a.1) F hF a₀ hr1
    (SI.Λ (r + 1)) (hall (r + 1) hr1) (half_pos hε) Cb hCb
  obtain ⟨C₂, c₂, hc₂, hgr⟩ := growth_jac_stratum FI r (fun a => a.1) F hF a₀ hrN
    (SI.Λ r) (hall r hrN) (half_pos hε) Cb hCb
  set Ck := max C₁ 0
  set Cg := max C₂ 0
  refine ⟨Ck + Cg, min c₁ c₂, lt_min hc₁ hc₂, fun n N => ?_⟩
  set D := DqΩ (Abw FI) (fun ω => frS FI r (Fg ω).1) w
  set Sk : Set (bSub FI (r + 1)) := {z | ε / 2 * N <
    |(bGrowthSetup FI (r + 1) (fun a => a.1) F hF a₀).c (SL2.aSL (-(N : ℝ))) z + N * SI.Λ (r + 1)|}
  set Sg : Set (bSub FI r) := {z | ε / 2 * N <
    |(bGrowthSetup FI r (fun a => a.1) F hF a₀).c (SL2.aSL (-(N : ℝ))) z + N * SI.Λ r|}
  have hSk := measure_pushed_le ρ hFk hπFk hFkU n Sk (B := C₁ * Real.exp (-c₁ * N))
    fun ν hν hνU hνπ => hk N _ inferInstance (map_bwd_heights ρ F Cb hH n) ν hν hνU hνπ
  have hSg := measure_pushed_le ρ hFg hπFg hFgU n Sg (B := C₂ * Real.exp (-c₂ * N))
    fun ν hν hνU hνπ => hgr N _ inferInstance (map_bwd_heights ρ F Cb hH n) ν hν hνU hνπ
  set Bad := (fun ω => SL2.aSL (-(n : ℝ)) • Fk ω) ⁻¹' Sk ∪
    (fun ω => SL2.aSL (-(n : ℝ)) • Fg ω) ⁻¹' Sg
  have hBad : ρ Bad ≤ ENNReal.ofReal ((Ck + Cg) * Real.exp (-(min c₁ c₂) * N)) := by
    refine (measure_union_le _ _).trans ((add_le_add hSk hSg).trans ?_)
    rw [add_mul, ENNReal.ofReal_add (mul_nonneg (le_max_right _ _) (Real.exp_pos _).le)
      (mul_nonneg (le_max_right _ _) (Real.exp_pos _).le)]
    exact add_le_add (ofReal_exp_le (le_max_left _ _) (le_max_right _ _) (min_le_left _ _) N)
      (ofReal_exp_le (le_max_left _ _) (le_max_right _ _) (min_le_right _ _) N)
  -- outside `Bad`: `|log D_n - log D_{n+N} - N λ| ≤ ε N`
  have hgood : ∀ ω, ω ∉ Bad → (∃ E : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ, IsUnit E.det ∧
      snocCol (frS FI r (Fg ω).1) (w ω) = frS FI (r + 1) (Fk ω).1 * E) →
      0 < D n ω ∧ 0 < D (n + N) ω ∧
      |Real.log (D n ω) - Real.log (D (n + N) ω) - N * (SI.Λ (r + 1) - SI.Λ r)| ≤ ε * N := by
    intro ω hω hωF
    rw [Set.mem_union, not_or] at hω
    obtain ⟨E, hE, hwE⟩ := hωF
    have hk' : ¬ (ε / 2 * N < |(bGrowthSetup FI (r + 1) (fun a => a.1) F hF a₀).c
        (SL2.aSL (-(N : ℝ))) (SL2.aSL (-(n : ℝ)) • Fk ω) + N * SI.Λ (r + 1)|) := hω.1
    have hg' : ¬ (ε / 2 * N < |(bGrowthSetup FI r (fun a => a.1) F hF a₀).c
        (SL2.aSL (-(N : ℝ))) (SL2.aSL (-(n : ℝ)) • Fg ω) + N * SI.Λ r|) := hω.2
    have ek := (stratumPlaneBundle FI (r + 1) (fun a => a.1) F hF a₀ hr1).c_eq
      (SL2.aSL (-(N : ℝ))) (SL2.aSL (-(n : ℝ)) • Fk ω)
    change (bGrowthSetup FI (r + 1) (fun a => a.1) F hF a₀).c (SL2.aSL (-(N : ℝ)))
        (SL2.aSL (-(n : ℝ)) • Fk ω) = logJac (cocB FI (SL2.aSL (-(N : ℝ)))
          (piB FI (r + 1) (SL2.aSL (-(n : ℝ)) • Fk ω).1))
          (frS FI (r + 1) (SL2.aSL (-(n : ℝ)) • Fk ω).1) at ek
    have eg := (stratumPlaneBundle FI r (fun a => a.1) F hF a₀ hrN).c_eq
      (SL2.aSL (-(N : ℝ))) (SL2.aSL (-(n : ℝ)) • Fg ω)
    change (bGrowthSetup FI r (fun a => a.1) F hF a₀).c (SL2.aSL (-(N : ℝ)))
        (SL2.aSL (-(n : ℝ)) • Fg ω) = logJac (cocB FI (SL2.aSL (-(N : ℝ)))
          (piB FI r (SL2.aSL (-(n : ℝ)) • Fg ω).1))
          (frS FI r (SL2.aSL (-(n : ℝ)) • Fg ω).1) at eg
    rw [ek, logJac_pushed FI n N ω (Fk ω) (hπFk ω)] at hk'
    rw [eg, logJac_pushed FI n N ω (Fg ω) (hπFg ω)] at hg'
    obtain ⟨hDn, hlogn⟩ := log_eucl_res_eq (A := Abw FI n ω) hE hwE
      (gramDet_Abw_pos FI n ω (Fg ω)) (gramDet_Abw_pos FI n ω (Fk ω))
    obtain ⟨hDnN, hlognN⟩ := log_eucl_res_eq (A := Abw FI (n + N) ω) hE hwE
      (gramDet_Abw_pos FI (n + N) ω (Fg ω)) (gramDet_Abw_pos FI (n + N) ω (Fk ω))
    refine ⟨hDn, hDnN, ?_⟩
    change |Real.log (eucl (res (Abw FI n ω * frS FI r (Fg ω).1) (Abw FI n ω *ᵥ w ω))) -
      Real.log (eucl (res (Abw FI (n + N) ω * frS FI r (Fg ω).1) (Abw FI (n + N) ω *ᵥ w ω))) -
      N * (SI.Λ (r + 1) - SI.Λ r)| ≤ ε * N
    rw [hlogn, hlognN]
    rw [not_lt, abs_le] at hk' hg'
    rw [abs_le]
    constructor <;> nlinarith [hk'.1, hk'.2, hg'.1, hg'.2]
  constructor
  · refine le_trans (measure_mono_ae ?_) hBad
    filter_upwards [hwF] with ω hωF hω
    by_contra hcon
    obtain ⟨h1, h2, h3⟩ := hgood ω hcon hωF
    have hω' : Real.exp (N * (SI.Λ (r + 1) - SI.Λ r + ε)) * D (n + N) ω < D n ω := hω
    have h4 : Real.log (D n ω) ≤ N * (SI.Λ (r + 1) - SI.Λ r + ε) + Real.log (D (n + N) ω) := by
      have := (abs_le.1 h3).2; nlinarith
    have h5 : D n ω ≤ Real.exp (N * (SI.Λ (r + 1) - SI.Λ r + ε)) * D (n + N) ω := by
      rw [← Real.exp_log h1, ← Real.exp_log h2, ← Real.exp_add]
      exact Real.exp_le_exp.2 h4
    linarith
  · refine le_trans (measure_mono_ae ?_) hBad
    filter_upwards [hwF] with ω hωF hω
    by_contra hcon
    obtain ⟨h1, h2, h3⟩ := hgood ω hcon hωF
    have hω' : D n ω < Real.exp (N * (SI.Λ (r + 1) - SI.Λ r - ε)) * D (n + N) ω := hω
    have h4 : N * (SI.Λ (r + 1) - SI.Λ r - ε) + Real.log (D (n + N) ω) ≤ Real.log (D n ω) := by
      have := (abs_le.1 h3).1; nlinarith
    have h5 : Real.exp (N * (SI.Λ (r + 1) - SI.Λ r - ε)) * D (n + N) ω ≤ D n ω := by
      rw [← Real.exp_log h1, ← Real.exp_log h2, ← Real.exp_add]
      exact Real.exp_le_exp.2 h4
    linarith

/-- **Lemma 5.8 on the stratum, absolute case (moment bound (5.9))** for `B₀ = G = F_r`,
`B_* = F = F_{r+1}`, `B₁ = F/G`. With `θ_j = |A_j w| / D_j = ‖q_j‖` (`q_j` is the multiple of the
pull-back of the terminal representative `w` with unit earlier quotient), there are `p > 0` and `C`
with `∫ θ_j^p dρ ≤ C` for all `j`.

Proof: the telescoping of the pulled-back orthogonal splittings (`Cor59Alg.moment_theta`: the
increments are bounded by the backward norm on `G` over `l` steps times the forward quotient
norm over `l + 1` steps times a one-step factor), with the tails `tail_G` (exponent
`-λ_r + ε`) and `tail_D` (exponent `λ_{r+1} + ε`), whose sum is negative by the gap.

Hypotheses: those of `backward_opNorm_of_oseledets` (Theorem 1.10 setting, (4.4)); `hgap` (Theorem
3.1, "`λ_i > λ_{i+1}`", here `λ_r > λ_{r+1}`); `Fg, Fk` with `hπ…`, `h…U` (Proposition 5.3 (i),
conclusions of `canonical_plane_of_oseledets`: `U`-invariant lifts); `w, hwm, hw0, hwF` (D: "the
chosen terminal orthogonal representative" of `F_Y/G_Y`, measurable in `Y`). -/
theorem prefix_moment_stratum [𝔐.CoverFacts] {r : ℕ} (hr : 0 < r) (hr1 : r + 1 ≤ SI.G.V.N - 2)
    (hgap : SI.Λ (r - 1) + SI.Λ (r + 1) < 2 * SI.Λ r)
    {Fg : FlatBundle FI 0 → bSub FI r} (hFg : Measurable Fg) (hπFg : ∀ ω, piB FI r (Fg ω).1 = ω)
    (hFgU : ∀ t : ℝ, (ρ.map Fg).map (fun z => SL2.uSL t • z) = ρ.map Fg)
    {Fk : FlatBundle FI 0 → bSub FI (r + 1)} (hFk : Measurable Fk)
    (hπFk : ∀ ω, piB FI (r + 1) (Fk ω).1 = ω)
    (hFkU : ∀ t : ℝ, (ρ.map Fk).map (fun z => SL2.uSL t • z) = ρ.map Fk)
    {w : FlatBundle FI 0 → Fin (SI.G.V.N - 2) → ℝ} (hwm : Measurable w)
    (hw0 : ∀ ω, (frS FI r (Fg ω).1).transpose *ᵥ w ω = 0)
    (hwF : ∀ᵐ ω ∂ρ, ∃ E : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ, IsUnit E.det ∧
      snocCol (frS FI r (Fg ω).1) (w ω) = frS FI (r + 1) (Fk ω).1 * E) :
    ∃ p C : ℝ, 0 < p ∧ p ≤ 1 ∧ ∀ j : ℕ,
      ∫⁻ ω, ENNReal.ofReal (theta (Abw FI) (fun ω => frS FI r (Fg ω).1) w j ω) ^ p ∂ρ ≤
        ENNReal.ofReal C := by
  obtain ⟨ε, hεdef⟩ : ∃ ε, ε = (2 * SI.Λ r - SI.Λ (r - 1) - SI.Λ (r + 1)) / 4 := ⟨_, rfl⟩
  have hε : 0 < ε := by rw [hεdef]; linarith
  obtain ⟨C₁, c₁, hc₁, hG⟩ := tail_G SI FI hg hκ x₀ hμ herg hsupp hdec hdich huniq F hF a₀ O Cb
    hCb ρ hρ hH hr (by omega) hFg hπFg hFgU hε
  obtain ⟨C₂, c₂, hc₂, hD⟩ := tail_D SI FI hg hκ x₀ hμ herg hsupp hdec hdich huniq F hF a₀ O Cb
    hCb ρ hH hr1 hFg hπFg hFgU hFk hπFk hFkU hwF hε
  have hmeasP : Measurable fun ω => frS FI r (Fg ω).1 :=
    (measurable_frS FI r).comp (measurable_subtypeVal.comp hFg)
  have hC : max C₁ C₂ ≤ max (max C₁ C₂) 0 := le_max_left _ _
  exact moment_theta ρ (measurable_Abw FI) hmeasP hwm (fun ω => Abw_zero FI ω)
    (fun n ω => gramDet_Abw_pos FI n ω (Fg ω)) hw0 (K := ((81 : ℝ) ^ (SI.G.V.N - 2)))
    (β := SI.Λ (r - 1) - SI.Λ r + ε) (γ := SI.Λ (r + 1) - SI.Λ r + ε)
    (C := max (max C₁ C₂) 0) (c := min c₁ c₂) (one_le_pow₀ (by norm_num))
    (by rw [hεdef]; linarith) (lt_min hc₁ hc₂) (Abw_bwd FI) (Abw_fwd FI)
    (fun n l => (hG (n + 1) l).trans (ofReal_exp_le ((le_max_left _ _).trans hC)
      (le_max_right _ _) (min_le_left _ _) l))
    (fun n N => (hD n N).1.trans (ofReal_exp_le ((le_max_right _ _).trans hC)
      (le_max_right _ _) (min_le_right _ _) N))

/-- **Corollary 5.9: `q_j` is tight** ("`q_j` is tight on compact earlier hits"; here on the whole
space, the norms being Hodge norms): for every `η > 0` there is `K` with `ρ{θ_j > K} ≤ η` for all
`j`, where `θ_j = ‖q_j‖`.  Markov's inequality on the fractional moment of `prefix_moment_stratum`.
Hypotheses as there. -/
theorem qj_tight_stratum [𝔐.CoverFacts] {r : ℕ} (hr : 0 < r) (hr1 : r + 1 ≤ SI.G.V.N - 2)
    (hgap : SI.Λ (r - 1) + SI.Λ (r + 1) < 2 * SI.Λ r)
    {Fg : FlatBundle FI 0 → bSub FI r} (hFg : Measurable Fg) (hπFg : ∀ ω, piB FI r (Fg ω).1 = ω)
    (hFgU : ∀ t : ℝ, (ρ.map Fg).map (fun z => SL2.uSL t • z) = ρ.map Fg)
    {Fk : FlatBundle FI 0 → bSub FI (r + 1)} (hFk : Measurable Fk)
    (hπFk : ∀ ω, piB FI (r + 1) (Fk ω).1 = ω)
    (hFkU : ∀ t : ℝ, (ρ.map Fk).map (fun z => SL2.uSL t • z) = ρ.map Fk)
    {w : FlatBundle FI 0 → Fin (SI.G.V.N - 2) → ℝ} (hwm : Measurable w)
    (hw0 : ∀ ω, (frS FI r (Fg ω).1).transpose *ᵥ w ω = 0)
    (hwF : ∀ᵐ ω ∂ρ, ∃ E : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ, IsUnit E.det ∧
      snocCol (frS FI r (Fg ω).1) (w ω) = frS FI (r + 1) (Fk ω).1 * E) :
    ∀ η : ℝ≥0∞, 0 < η → ∃ K : ℝ, ∀ j : ℕ,
      ρ {ω | K < theta (Abw FI) (fun ω => frS FI r (Fg ω).1) w j ω} ≤ η := by
  obtain ⟨p, C, hp, -, hmom⟩ := prefix_moment_stratum SI FI hg hκ x₀ hμ herg hsupp hdec hdich
    huniq F hF a₀ O Cb hCb ρ hρ hH hr hr1 hgap hFg hπFg hFgU hFk hπFk hFkU hwm hw0 hwF
  have hmeasP : Measurable fun ω => frS FI r (Fg ω).1 :=
    (measurable_frS FI r).comp (measurable_subtypeVal.comp hFg)
  exact tight_of_moment ρ (measurable_theta (measurable_Abw FI) hmeasP hwm) hp hmom

omit hρ in
/-- **The rate of `b_j`** (§5.5, eq. (5.8): "`log b_j = λ_k j + o_ℙ(j)` on compact hits"; here
*derived*). With the Hodge quotient norms, `b_j = ‖T_a : F_j/G_j → F_Y/G_Y‖ = |w| / D_j`
(`D_j = dist(A_j w, A_j G_Y)`, `w ⊥ G_Y`), and both halves hold with exponential exceptions:
`ρ{b_j > e^{(λ+ε)j}} ≤ C e^{-cj}`, `ρ{b_j < e^{(λ-ε)j}} ≤ C e^{-cj}`, `λ = Λ_{r+1} - Λ_r`. "`b_j`
is a ratio of backward volumes on `F_Y` and `G_Y` (base times height)": `tail_D` at `n = 0`.
Hypotheses as in `tail_D`, plus `hw0` (D: `w` orthogonal to `G_Y`). -/
theorem hb_stratum [𝔐.CoverFacts] {r : ℕ} (hr1 : r + 1 ≤ SI.G.V.N - 2)
    {Fg : FlatBundle FI 0 → bSub FI r} (hFg : Measurable Fg) (hπFg : ∀ ω, piB FI r (Fg ω).1 = ω)
    (hFgU : ∀ t : ℝ, (ρ.map Fg).map (fun z => SL2.uSL t • z) = ρ.map Fg)
    {Fk : FlatBundle FI 0 → bSub FI (r + 1)} (hFk : Measurable Fk)
    (hπFk : ∀ ω, piB FI (r + 1) (Fk ω).1 = ω)
    (hFkU : ∀ t : ℝ, (ρ.map Fk).map (fun z => SL2.uSL t • z) = ρ.map Fk)
    {w : FlatBundle FI 0 → Fin (SI.G.V.N - 2) → ℝ}
    (hw0 : ∀ ω, (frS FI r (Fg ω).1).transpose *ᵥ w ω = 0)
    (hwF : ∀ᵐ ω ∂ρ, ∃ E : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ, IsUnit E.det ∧
      snocCol (frS FI r (Fg ω).1) (w ω) = frS FI (r + 1) (Fk ω).1 * E)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C c : ℝ, 0 < c ∧ ∀ j : ℕ,
      ρ {ω | Real.exp ((SI.Λ (r + 1) - SI.Λ r + ε) * j) <
        eucl (w ω) / DqΩ (Abw FI) (fun ω => frS FI r (Fg ω).1) w j ω} ≤
        ENNReal.ofReal (C * Real.exp (-c * j)) ∧
      ρ {ω | eucl (w ω) / DqΩ (Abw FI) (fun ω => frS FI r (Fg ω).1) w j ω <
        Real.exp ((SI.Λ (r + 1) - SI.Λ r - ε) * j)} ≤ ENNReal.ofReal (C * Real.exp (-c * j)) := by
  obtain ⟨C, c, hc, hD⟩ := tail_D SI FI hg hκ x₀ hμ herg hsupp hdec hdich huniq F hF a₀ O Cb
    hCb ρ hH hr1 hFg hπFg hFgU hFk hπFk hFkU hwF hε
  refine ⟨C, c, hc, fun j => ⟨?_, ?_⟩⟩
  · refine le_trans (measure_mono_ae ?_) (hD 0 j).1
    filter_upwards [hwF] with ω hωF hω
    have hω' : Real.exp ((SI.Λ (r + 1) - SI.Λ r + ε) * j) <
        eucl (w ω) / DqΩ (Abw FI) (fun ω => frS FI r (Fg ω).1) w j ω := hω
    have hpos := DqΩ_pos FI hωF j
    rw [lt_div_iff₀ hpos, ← DqΩ_zero FI hw0 ω] at hω'
    change Real.exp (j * (SI.Λ (r + 1) - SI.Λ r + ε)) *
      DqΩ (Abw FI) (fun ω => frS FI r (Fg ω).1) w (0 + j) ω <
      DqΩ (Abw FI) (fun ω => frS FI r (Fg ω).1) w 0 ω
    rw [zero_add, mul_comm (j : ℝ)]
    exact hω'
  · refine le_trans (measure_mono_ae ?_) (hD 0 j).2
    filter_upwards [hwF] with ω hωF hω
    have hω' : eucl (w ω) / DqΩ (Abw FI) (fun ω => frS FI r (Fg ω).1) w j ω <
        Real.exp ((SI.Λ (r + 1) - SI.Λ r - ε) * j) := hω
    have hpos := DqΩ_pos FI hωF j
    rw [div_lt_iff₀ hpos, ← DqΩ_zero FI hw0 ω] at hω'
    change DqΩ (Abw FI) (fun ω => frS FI r (Fg ω).1) w 0 ω <
      Real.exp (j * (SI.Λ (r + 1) - SI.Λ r - ε)) *
        DqΩ (Abw FI) (fun ω => frS FI r (Fg ω).1) w (0 + j) ω
    rw [zero_add, mul_comm (j : ℝ)]
    exact hω'

omit hρ in
/-- the rate of `b_j` (`k = r + 1`): `ρ{b_j > e^{(λ_k + ε) j}} → 0` -/
theorem hb_tendsto_stratum [𝔐.CoverFacts] {r : ℕ} (hr1 : r + 1 ≤ SI.G.V.N - 2)
    {Fg : FlatBundle FI 0 → bSub FI r} (hFg : Measurable Fg) (hπFg : ∀ ω, piB FI r (Fg ω).1 = ω)
    (hFgU : ∀ t : ℝ, (ρ.map Fg).map (fun z => SL2.uSL t • z) = ρ.map Fg)
    {Fk : FlatBundle FI 0 → bSub FI (r + 1)} (hFk : Measurable Fk)
    (hπFk : ∀ ω, piB FI (r + 1) (Fk ω).1 = ω)
    (hFkU : ∀ t : ℝ, (ρ.map Fk).map (fun z => SL2.uSL t • z) = ρ.map Fk)
    {w : FlatBundle FI 0 → Fin (SI.G.V.N - 2) → ℝ}
    (hw0 : ∀ ω, (frS FI r (Fg ω).1).transpose *ᵥ w ω = 0)
    (hwF : ∀ᵐ ω ∂ρ, ∃ E : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ, IsUnit E.det ∧
      snocCol (frS FI r (Fg ω).1) (w ω) = frS FI (r + 1) (Fk ω).1 * E) :
    ∀ ε > 0, Tendsto (fun j : ℕ => ρ {ω | Real.exp ((SI.Λ (r + 1) - SI.Λ r + ε) * j) <
      eucl (w ω) / DqΩ (Abw FI) (fun ω => frS FI r (Fg ω).1) w j ω}) atTop (𝓝 0) := by
  intro ε hε
  obtain ⟨C, c, hc, hb⟩ := hb_stratum SI FI hg hκ x₀ hμ herg hsupp hdec hdich huniq F hF a₀ O Cb
    hCb ρ hH hr1 hFg hπFg hFgU hFk hπFk hFkU hw0 hwF hε
  have hlim : Tendsto (fun j : ℕ => ENNReal.ofReal (C * Real.exp (-c * j))) atTop (𝓝 0) := by
    have h := ((Real.tendsto_exp_atBot.comp
      (tendsto_natCast_atTop_atTop.const_mul_atTop_of_neg (neg_neg_of_pos hc))).const_mul C)
    rw [mul_zero] at h
    have h' := ENNReal.tendsto_ofReal h
    rwa [ENNReal.ofReal_zero] at h'
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun j => zero_le) fun j => (hb j).1

/-- **Corollary 5.9, growth of the transported representative** (5.10 for `q_j`:
"`‖T_R q_j‖ ≪ e^{(λ_k+ε)R}` outside exponentially small mass in `R ≤ j`").  `T_R q_j` is the
transport of `q_j = A_j w / D_j` from `a_{-j} Y` to `a_{-(j-R)} Y`, i.e. `A_{j-R} w / D_j`.
Proof (the cut identity): `|T_R q_j| = θ_{j-R} · D_{j-R}/D_j`, the first factor has the
fractional moment of `prefix_moment_stratum` (shorter pull-back with the same endpoint
choice) and the second is the forward quotient norm over `R` steps (`tail_D`);
`measure_prod_gt_le`.  No independence at the cut is used.  Hypotheses as in
`prefix_moment_stratum`. -/
theorem prefix_tail_stratum [𝔐.CoverFacts] {r : ℕ} (hr : 0 < r) (hr1 : r + 1 ≤ SI.G.V.N - 2)
    (hgap : SI.Λ (r - 1) + SI.Λ (r + 1) < 2 * SI.Λ r)
    {Fg : FlatBundle FI 0 → bSub FI r} (hFg : Measurable Fg) (hπFg : ∀ ω, piB FI r (Fg ω).1 = ω)
    (hFgU : ∀ t : ℝ, (ρ.map Fg).map (fun z => SL2.uSL t • z) = ρ.map Fg)
    {Fk : FlatBundle FI 0 → bSub FI (r + 1)} (hFk : Measurable Fk)
    (hπFk : ∀ ω, piB FI (r + 1) (Fk ω).1 = ω)
    (hFkU : ∀ t : ℝ, (ρ.map Fk).map (fun z => SL2.uSL t • z) = ρ.map Fk)
    {w : FlatBundle FI 0 → Fin (SI.G.V.N - 2) → ℝ} (hwm : Measurable w)
    (hw0 : ∀ ω, (frS FI r (Fg ω).1).transpose *ᵥ w ω = 0)
    (hwF : ∀ᵐ ω ∂ρ, ∃ E : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ, IsUnit E.det ∧
      snocCol (frS FI r (Fg ω).1) (w ω) = frS FI (r + 1) (Fk ω).1 * E)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C c : ℝ, 0 < c ∧ ∀ j R : ℕ, R ≤ j →
      ρ {ω | Real.exp ((SI.Λ (r + 1) - SI.Λ r + ε) * R) <
        eucl (Abw FI (j - R) ω *ᵥ w ω) / DqΩ (Abw FI) (fun ω => frS FI r (Fg ω).1) w j ω} ≤
        ENNReal.ofReal (C * Real.exp (-c * R)) := by
  obtain ⟨p, C', hp, -, hmom⟩ := prefix_moment_stratum SI FI hg hκ x₀ hμ herg hsupp hdec hdich
    huniq F hF a₀ O Cb hCb ρ hρ hH hr hr1 hgap hFg hπFg hFgU hFk hπFk hFkU hwm hw0 hwF
  obtain ⟨C₂, c₂, hc₂, hD⟩ := tail_D SI FI hg hκ x₀ hμ herg hsupp hdec hdich huniq F hF a₀ O Cb
    hCb ρ hH hr1 hFg hπFg hFgU hFk hπFk hFkU hwF (half_pos hε)
  have hmeasP : Measurable fun ω => frS FI r (Fg ω).1 :=
    (measurable_frS FI r).comp (measurable_subtypeVal.comp hFg)
  set D := DqΩ (Abw FI) (fun ω => frS FI r (Fg ω).1) w
  set lam := SI.Λ (r + 1) - SI.Λ r
  refine ⟨max C₂ 0 + max C' 0, min c₂ (p * ε / 2), lt_min hc₂ (by positivity),
    fun j R hR => ?_⟩
  obtain ⟨i, rfl⟩ : ∃ i, j = i + R := ⟨j - R, by omega⟩
  rw [Nat.add_sub_cancel]
  have hX : ∀ ω, (fun ω => ENNReal.ofReal (theta (Abw FI) (fun ω => frS FI r (Fg ω).1) w i ω) *
      ENNReal.ofReal (D i ω / D (i + R) ω)) ω ≤
      ENNReal.ofReal (theta (Abw FI) (fun ω => frS FI r (Fg ω).1) w i ω) *
        ENNReal.ofReal (D i ω / D (i + R) ω) := fun ω => le_rfl
  have hXae : ∀ᵐ ω ∂ρ, ENNReal.ofReal (eucl (Abw FI i ω *ᵥ w ω) / D (i + R) ω) =
      ENNReal.ofReal (theta (Abw FI) (fun ω => frS FI r (Fg ω).1) w i ω) *
        ENNReal.ofReal (D i ω / D (i + R) ω) := by
    filter_upwards [hwF] with ω hωF
    have h1 : 0 < D i ω := DqΩ_pos FI hωF i
    have h2 : 0 < D (i + R) ω := DqΩ_pos FI hωF (i + R)
    have e : eucl (Abw FI i ω *ᵥ w ω) / D (i + R) ω =
        theta (Abw FI) (fun ω => frS FI r (Fg ω).1) w i ω * (D i ω / D (i + R) ω) := by
      simp only [theta]
      change _ = eucl (Abw FI i ω *ᵥ w ω) / D i ω * (D i ω / D (i + R) ω)
      field_simp
    rw [e, ENNReal.ofReal_mul (show 0 ≤ theta (Abw FI) (fun ω => frS FI r (Fg ω).1) w i ω from
      div_nonneg (eucl_nonneg _) (DqΩ_nonneg i ω))]
  have hg : ρ {ω | ENNReal.ofReal (Real.exp ((lam + ε / 2) * R)) <
      ENNReal.ofReal (D i ω / D (i + R) ω)} ≤ ENNReal.ofReal (C₂ * Real.exp (-c₂ * R)) := by
    refine le_trans (measure_mono_ae ?_) (hD i R).1
    filter_upwards [hwF] with ω hωF hω
    have hω' : ENNReal.ofReal (Real.exp ((lam + ε / 2) * R)) <
        ENNReal.ofReal (D i ω / D (i + R) ω) := hω
    rw [ENNReal.ofReal_lt_ofReal_iff_of_nonneg (Real.exp_pos _).le,
      lt_div_iff₀ (DqΩ_pos FI hωF (i + R))] at hω'
    change Real.exp (R * (lam + ε / 2)) * D (i + R) ω < D i ω
    rw [mul_comm (R : ℝ)]
    exact hω'
  have hmain := measure_prod_gt_le ρ (X := fun ω =>
      ENNReal.ofReal (theta (Abw FI) (fun ω => frS FI r (Fg ω).1) w i ω) *
        ENNReal.ofReal (D i ω / D (i + R) ω))
    (ENNReal.measurable_ofReal.comp (measurable_theta (measurable_Abw FI) hmeasP hwm i)) hX hp
    (hmom i) (χ := lam) (ε := ε) (R := R) hg
  have hsub : {ω | Real.exp ((lam + ε) * R) <
      eucl (Abw FI i ω *ᵥ w ω) / D (i + R) ω} ≤ᵐ[ρ] {ω | ENNReal.ofReal (Real.exp ((lam + ε) * R)) <
        ENNReal.ofReal (theta (Abw FI) (fun ω => frS FI r (Fg ω).1) w i ω) *
          ENNReal.ofReal (D i ω / D (i + R) ω)} := by
    filter_upwards [hXae] with ω hωe hω
    have h' := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (Real.exp_pos _).le).2 hω
    rw [hωe] at h'
    exact h'
  refine (measure_mono_ae hsub).trans (hmain.trans ?_)
  rw [add_mul, ENNReal.ofReal_add (mul_nonneg (le_max_right _ _) (Real.exp_pos _).le)
    (mul_nonneg (le_max_right _ _) (Real.exp_pos _).le)]
  refine add_le_add (ofReal_exp_le (le_max_left _ _) (le_max_right _ _) (min_le_left _ _) R) ?_
  have e : Real.exp (-(p * ε * R / 2)) = Real.exp (-(p * ε / 2) * R) := by congr 1; ring
  rw [e]
  exact ofReal_exp_le (le_max_left _ _) (le_max_right _ _) (min_le_right _ _) R

/-- **(5.11), second estimate, on the stratum, with `b_j` derived**: for every `δ > 0`,
eventually `ρ{∃ v ∈ G_Y, δ |v| < b_j |A_j v|} ≤ C e^{-cj}` (in particular
`b_j ‖T_a⁻¹|_{G_Y}‖ = o(1)` in probability), `b_j = |w| / D_j`.  Proof: "the backward norm on
`G_Y` is at most `exp(-jλ_{k-1}+o_ℙ(j))`" (`tail_G` at `n = 0`), the rate of `b_j`
(`tail_D` at `n = 0`, i.e. `hb_stratum`) and "the gap `λ_{k-1} > λ_k`". -/
theorem lastQuotient_G_stratum [𝔐.CoverFacts] {r : ℕ} (hr : 0 < r) (hr1 : r + 1 ≤ SI.G.V.N - 2)
    (hgap : SI.Λ (r - 1) + SI.Λ (r + 1) < 2 * SI.Λ r)
    {Fg : FlatBundle FI 0 → bSub FI r} (hFg : Measurable Fg) (hπFg : ∀ ω, piB FI r (Fg ω).1 = ω)
    (hFgU : ∀ t : ℝ, (ρ.map Fg).map (fun z => SL2.uSL t • z) = ρ.map Fg)
    {Fk : FlatBundle FI 0 → bSub FI (r + 1)} (hFk : Measurable Fk)
    (hπFk : ∀ ω, piB FI (r + 1) (Fk ω).1 = ω)
    (hFkU : ∀ t : ℝ, (ρ.map Fk).map (fun z => SL2.uSL t • z) = ρ.map Fk)
    {w : FlatBundle FI 0 → Fin (SI.G.V.N - 2) → ℝ}
    (hw0 : ∀ ω, (frS FI r (Fg ω).1).transpose *ᵥ w ω = 0)
    (hwF : ∀ᵐ ω ∂ρ, ∃ E : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ, IsUnit E.det ∧
      snocCol (frS FI r (Fg ω).1) (w ω) = frS FI (r + 1) (Fk ω).1 * E) :
    ∃ C c : ℝ, 0 < c ∧ ∀ δ > 0, ∀ᶠ j : ℕ in atTop,
      ρ {ω | ∃ v : Fin r → ℝ, δ ^ 2 * ((frS FI r (Fg ω).1 *ᵥ v) ⬝ᵥ (frS FI r (Fg ω).1 *ᵥ v)) <
        (eucl (w ω) / DqΩ (Abw FI) (fun ω => frS FI r (Fg ω).1) w j ω) ^ 2 *
          ((Abw FI j ω *ᵥ (frS FI r (Fg ω).1 *ᵥ v)) ⬝ᵥ (Abw FI j ω *ᵥ (frS FI r (Fg ω).1 *ᵥ v)))} ≤
        ENNReal.ofReal (C * Real.exp (-c * j)) := by
  obtain ⟨ε, hεdef⟩ : ∃ ε, ε = (2 * SI.Λ r - SI.Λ (r - 1) - SI.Λ (r + 1)) / 4 := ⟨_, rfl⟩
  have hε : 0 < ε := by rw [hεdef]; linarith
  obtain ⟨C₁, c₁, hc₁, hG⟩ := tail_G SI FI hg hκ x₀ hμ herg hsupp hdec hdich huniq F hF a₀ O Cb
    hCb ρ hρ hH hr (by omega) hFg hπFg hFgU hε
  obtain ⟨C₂, c₂, hc₂, hD⟩ := tail_D SI FI hg hκ x₀ hμ herg hsupp hdec hdich huniq F hF a₀ O Cb
    hCb ρ hH hr1 hFg hπFg hFgU hFk hπFk hFkU hwF hε
  refine ⟨max C₁ 0 + max C₂ 0, min c₁ c₂, lt_min hc₁ hc₂, fun δ hδ => ?_⟩
  set D := DqΩ (Abw FI) (fun ω => frS FI r (Fg ω).1) w
  have hlim : Tendsto (fun j : ℕ => Real.exp (-(4 * ε) * j)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_natCast_atTop_atTop.const_mul_atTop_of_neg
      (by linarith))
  filter_upwards [hlim.eventually (ge_mem_nhds (by positivity : (0 : ℝ) < δ ^ 2))] with j hj
  set SG := {ω | ∃ v : Fin r → ℝ,
      Real.exp (2 * j * (SI.Λ (r - 1) - SI.Λ r + ε)) *
        (((Abw FI 0 ω * frS FI r (Fg ω).1) *ᵥ v) ⬝ᵥ ((Abw FI 0 ω * frS FI r (Fg ω).1) *ᵥ v)) <
      ((Abw FI (0 + j) ω * frS FI r (Fg ω).1) *ᵥ v) ⬝ᵥ
        ((Abw FI (0 + j) ω * frS FI r (Fg ω).1) *ᵥ v)}
  set SD := {ω | Real.exp (j * (SI.Λ (r + 1) - SI.Λ r + ε)) * D (0 + j) ω < D 0 ω}
  have hsub : {ω | ∃ v : Fin r → ℝ, δ ^ 2 * ((frS FI r (Fg ω).1 *ᵥ v) ⬝ᵥ
      (frS FI r (Fg ω).1 *ᵥ v)) < (eucl (w ω) / D j ω) ^ 2 *
        ((Abw FI j ω *ᵥ (frS FI r (Fg ω).1 *ᵥ v)) ⬝ᵥ
          (Abw FI j ω *ᵥ (frS FI r (Fg ω).1 *ᵥ v)))} ≤ᵐ[ρ] (SG ∪ SD : Set (FlatBundle FI 0)) := by
    filter_upwards [hwF] with ω hωF hω
    obtain ⟨v, hv⟩ := hω
    by_contra hcon
    rw [Set.mem_union, not_or] at hcon
    have h1 : ¬ ∃ v : Fin r → ℝ, Real.exp (2 * j * (SI.Λ (r - 1) - SI.Λ r + ε)) *
        (((Abw FI 0 ω * frS FI r (Fg ω).1) *ᵥ v) ⬝ᵥ ((Abw FI 0 ω * frS FI r (Fg ω).1) *ᵥ v)) <
        ((Abw FI (0 + j) ω * frS FI r (Fg ω).1) *ᵥ v) ⬝ᵥ
          ((Abw FI (0 + j) ω * frS FI r (Fg ω).1) *ᵥ v) := hcon.1
    have h2 : ¬ (Real.exp (j * (SI.Λ (r + 1) - SI.Λ r + ε)) * D (0 + j) ω < D 0 ω) := hcon.2
    push Not at h1 h2
    have h1v := h1 v
    rw [zero_add, Abw_zero, Matrix.one_mul, ← Matrix.mulVec_mulVec] at h1v
    have hD0 : D 0 ω = eucl (w ω) := DqΩ_zero FI hw0 ω
    rw [zero_add, hD0] at h2
    have hDpos := DqΩ_pos FI hωF j
    set x := frS FI r (Fg ω).1 *ᵥ v
    set y := Abw FI j ω *ᵥ x
    have hb : eucl (w ω) / D j ω ≤ Real.exp (j * (SI.Λ (r + 1) - SI.Λ r + ε)) := by
      rw [div_le_iff₀ hDpos]; exact h2
    have hb0 : 0 ≤ eucl (w ω) / D j ω := div_nonneg (eucl_nonneg _) hDpos.le
    have hb2 : (eucl (w ω) / D j ω) ^ 2 ≤ Real.exp (j * (SI.Λ (r + 1) - SI.Λ r + ε)) ^ 2 :=
      pow_le_pow_left₀ hb0 hb 2
    have hexp : Real.exp (j * (SI.Λ (r + 1) - SI.Λ r + ε)) ^ 2 *
        Real.exp (2 * j * (SI.Λ (r - 1) - SI.Λ r + ε)) = Real.exp (-(4 * ε) * j) := by
      rw [← Real.exp_natCast_mul, ← Real.exp_add]
      congr 1
      rw [hεdef]
      push_cast
      ring
    have hxx : 0 ≤ x ⬝ᵥ x := dotProduct_self_nonneg' x
    have hyy : 0 ≤ y ⬝ᵥ y := dotProduct_self_nonneg' y
    have h3 : (eucl (w ω) / D j ω) ^ 2 * (y ⬝ᵥ y) ≤ δ ^ 2 * (x ⬝ᵥ x) :=
      calc (eucl (w ω) / D j ω) ^ 2 * (y ⬝ᵥ y)
          ≤ Real.exp (j * (SI.Λ (r + 1) - SI.Λ r + ε)) ^ 2 *
            (Real.exp (2 * j * (SI.Λ (r - 1) - SI.Λ r + ε)) * (x ⬝ᵥ x)) :=
            mul_le_mul hb2 h1v hyy (by positivity)
        _ = Real.exp (-(4 * ε) * j) * (x ⬝ᵥ x) := by rw [← mul_assoc, hexp]
        _ ≤ δ ^ 2 * (x ⬝ᵥ x) := mul_le_mul_of_nonneg_right hj hxx
    exact absurd hv (not_lt.2 h3)
  refine (measure_mono_ae hsub).trans ((measure_union_le _ _).trans ?_)
  refine (add_le_add (hG 0 j) (hD 0 j).1).trans ?_
  rw [add_mul, ENNReal.ofReal_add (mul_nonneg (le_max_right _ _) (Real.exp_pos _).le)
    (mul_nonneg (le_max_right _ _) (Real.exp_pos _).le)]
  exact add_le_add (ofReal_exp_le (le_max_left _ _) (le_max_right _ _) (min_le_left _ _) j)
    (ofReal_exp_le (le_max_left _ _) (le_max_right _ _) (min_le_right _ _) j)

/-- **(5.11), first estimate, on the stratum**: "`b_j ‖T_a⁻¹|_{F_Y}‖ ≪ 1` on restrictions of
arbitrarily high probability": for every `η > 0` there is `K` with, eventually,
`ρ{∃ v ∈ F_Y, K |v| < b_j |A_j v|} ≤ η`.  Proof: "adjoin the fixed terminal representative":
`F_Y = G_Y ⊕ ℝ w` orthogonally, `b_j |A_j w| = θ_j |w|` (`θ_j = ‖q_j‖` tight,
`qj_tight_stratum`) and `b_j ‖A_j|_{G_Y}‖ ≤ 1` outside small mass (`lastQuotient_G_stratum`);
`Cor59Alg.norm_le_of_orth_split`.  With the Hodge-orthogonal terminal representative the
terminal splitting has norm one, so the input "on compact terminal hits the chosen
representative gives a splitting of bounded Hodge norm" is not needed.  Hypotheses as in
`prefix_moment_stratum`. -/
theorem lastQuotient_F_stratum [𝔐.CoverFacts] {r : ℕ} (hr : 0 < r) (hr1 : r + 1 ≤ SI.G.V.N - 2)
    (hgap : SI.Λ (r - 1) + SI.Λ (r + 1) < 2 * SI.Λ r)
    {Fg : FlatBundle FI 0 → bSub FI r} (hFg : Measurable Fg) (hπFg : ∀ ω, piB FI r (Fg ω).1 = ω)
    (hFgU : ∀ t : ℝ, (ρ.map Fg).map (fun z => SL2.uSL t • z) = ρ.map Fg)
    {Fk : FlatBundle FI 0 → bSub FI (r + 1)} (hFk : Measurable Fk)
    (hπFk : ∀ ω, piB FI (r + 1) (Fk ω).1 = ω)
    (hFkU : ∀ t : ℝ, (ρ.map Fk).map (fun z => SL2.uSL t • z) = ρ.map Fk)
    {w : FlatBundle FI 0 → Fin (SI.G.V.N - 2) → ℝ} (hwm : Measurable w)
    (hw0 : ∀ ω, (frS FI r (Fg ω).1).transpose *ᵥ w ω = 0)
    (hwF : ∀ᵐ ω ∂ρ, ∃ E : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ, IsUnit E.det ∧
      snocCol (frS FI r (Fg ω).1) (w ω) = frS FI (r + 1) (Fk ω).1 * E) :
    ∀ η : ℝ≥0∞, 0 < η → ∃ K : ℝ, ∀ᶠ j : ℕ in atTop,
      ρ {ω | ∃ u : Fin (r + 1) → ℝ, K ^ 2 * ((frS FI (r + 1) (Fk ω).1 *ᵥ u) ⬝ᵥ
        (frS FI (r + 1) (Fk ω).1 *ᵥ u)) <
        (eucl (w ω) / DqΩ (Abw FI) (fun ω => frS FI r (Fg ω).1) w j ω) ^ 2 *
          ((Abw FI j ω *ᵥ (frS FI (r + 1) (Fk ω).1 *ᵥ u)) ⬝ᵥ
            (Abw FI j ω *ᵥ (frS FI (r + 1) (Fk ω).1 *ᵥ u)))} ≤ η := by
  intro η hη
  have hη2 : 0 < η / 2 := ENNReal.half_pos hη.ne'
  obtain ⟨K₁, hK₁⟩ := qj_tight_stratum SI FI hg hκ x₀ hμ herg hsupp hdec hdich huniq F hF a₀ O
    Cb hCb ρ hρ hH hr hr1 hgap hFg hπFg hFgU hFk hπFk hFkU hwm hw0 hwF (η / 2) hη2
  obtain ⟨C, c, hc, hGq⟩ := lastQuotient_G_stratum SI FI hg hκ x₀ hμ herg hsupp hdec hdich huniq
    F hF a₀ O Cb hCb ρ hρ hH hr hr1 hgap hFg hπFg hFgU hFk hπFk hFkU hw0 hwF
  set θ' := max K₁ 0
  refine ⟨1 + θ', ?_⟩
  have hlim : Tendsto (fun j : ℕ => ENNReal.ofReal (C * Real.exp (-c * j))) atTop (𝓝 0) := by
    have h := ((Real.tendsto_exp_atBot.comp
      (tendsto_natCast_atTop_atTop.const_mul_atTop_of_neg (neg_neg_of_pos hc))).const_mul C)
    rw [mul_zero] at h
    have h' := ENNReal.tendsto_ofReal h
    rwa [ENNReal.ofReal_zero] at h'
  filter_upwards [hGq 1 one_pos, hlim.eventually (gt_mem_nhds hη2)] with j hj1 hj2
  set D := DqΩ (Abw FI) (fun ω => frS FI r (Fg ω).1) w
  set SG := {ω | ∃ v : Fin r → ℝ, (1 : ℝ) ^ 2 * ((frS FI r (Fg ω).1 *ᵥ v) ⬝ᵥ
      (frS FI r (Fg ω).1 *ᵥ v)) < (eucl (w ω) / D j ω) ^ 2 *
        ((Abw FI j ω *ᵥ (frS FI r (Fg ω).1 *ᵥ v)) ⬝ᵥ (Abw FI j ω *ᵥ (frS FI r (Fg ω).1 *ᵥ v)))}
  set ST := {ω | K₁ < theta (Abw FI) (fun ω => frS FI r (Fg ω).1) w j ω}
  have hsub : {ω | ∃ u : Fin (r + 1) → ℝ, (1 + θ') ^ 2 * ((frS FI (r + 1) (Fk ω).1 *ᵥ u) ⬝ᵥ
      (frS FI (r + 1) (Fk ω).1 *ᵥ u)) < (eucl (w ω) / D j ω) ^ 2 *
        ((Abw FI j ω *ᵥ (frS FI (r + 1) (Fk ω).1 *ᵥ u)) ⬝ᵥ
          (Abw FI j ω *ᵥ (frS FI (r + 1) (Fk ω).1 *ᵥ u)))} ≤ᵐ[ρ]
        (SG ∪ ST : Set (FlatBundle FI 0)) := by
    filter_upwards [hwF] with ω hωF hω
    obtain ⟨u, hu⟩ := hω
    by_contra hcon
    rw [Set.mem_union, not_or] at hcon
    have h1 : ¬ ∃ v : Fin r → ℝ, (1 : ℝ) ^ 2 * ((frS FI r (Fg ω).1 *ᵥ v) ⬝ᵥ
        (frS FI r (Fg ω).1 *ᵥ v)) < (eucl (w ω) / D j ω) ^ 2 *
          ((Abw FI j ω *ᵥ (frS FI r (Fg ω).1 *ᵥ v)) ⬝ᵥ
            (Abw FI j ω *ᵥ (frS FI r (Fg ω).1 *ᵥ v))) := hcon.1
    have h2 : ¬ (K₁ < theta (Abw FI) (fun ω => frS FI r (Fg ω).1) w j ω) := hcon.2
    push Not at h1 h2
    have hDpos := DqΩ_pos FI hωF j
    set b := eucl (w ω) / D j ω
    have hb0 : 0 ≤ b := div_nonneg (eucl_nonneg _) hDpos.le
    have hθ0 : 0 ≤ θ' := le_max_right _ _
    have hG' : ∀ c, b * eucl (Abw FI j ω *ᵥ (frS FI r (Fg ω).1 *ᵥ c)) ≤
        eucl (frS FI r (Fg ω).1 *ᵥ c) := by
      intro c
      have := h1 c
      rw [one_pow, one_mul] at this
      refine (pow_le_pow_iff_left₀ (mul_nonneg hb0 (eucl_nonneg _)) (eucl_nonneg _)
        two_ne_zero).1 ?_
      rw [mul_pow, eucl_sq, eucl_sq]
      exact this
    have hW : b * eucl (Abw FI j ω *ᵥ w ω) ≤ θ' * eucl (w ω) := by
      have e : b * eucl (Abw FI j ω *ᵥ w ω) =
          theta (Abw FI) (fun ω => frS FI r (Fg ω).1) w j ω * eucl (w ω) := by
        rw [theta]
        change eucl (w ω) / D j ω * eucl (Abw FI j ω *ᵥ w ω) =
          eucl (Abw FI j ω *ᵥ w ω) / D j ω * eucl (w ω)
        ring
      rw [e]
      exact mul_le_mul_of_nonneg_right (h2.trans (le_max_left _ _)) (eucl_nonneg _)
    obtain ⟨E, hE, hwE⟩ := hωF
    have hPk : frS FI (r + 1) (Fk ω).1 = snocCol (frS FI r (Fg ω).1) (w ω) * E⁻¹ := by
      rw [hwE, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hE, Matrix.mul_one]
    have hsplit := norm_le_of_orth_split (A := Abw FI j ω) (hw0 ω) hb0 hθ0 hG' hW (E⁻¹ *ᵥ u)
    have e : snocCol (frS FI r (Fg ω).1) (w ω) *ᵥ (E⁻¹ *ᵥ u) = frS FI (r + 1) (Fk ω).1 *ᵥ u := by
      rw [hPk, Matrix.mulVec_mulVec]
    rw [e] at hsplit
    have hsq : b ^ 2 * ((Abw FI j ω *ᵥ (frS FI (r + 1) (Fk ω).1 *ᵥ u)) ⬝ᵥ
        (Abw FI j ω *ᵥ (frS FI (r + 1) (Fk ω).1 *ᵥ u))) ≤ (1 + θ') ^ 2 *
          ((frS FI (r + 1) (Fk ω).1 *ᵥ u) ⬝ᵥ (frS FI (r + 1) (Fk ω).1 *ᵥ u)) := by
      have := pow_le_pow_left₀ (mul_nonneg hb0 (eucl_nonneg _)) hsplit 2
      rwa [mul_pow, mul_pow, eucl_sq, eucl_sq] at this
    exact absurd hu (not_lt.2 hsq)
  calc ρ _ ≤ ρ SG + ρ ST := (measure_mono_ae hsub).trans (measure_union_le _ _)
    _ ≤ η / 2 + η / 2 := add_le_add (hj1.trans hj2.le) (hK₁ j)
    _ = η := ENNReal.add_halves η

end Tails

end FlatBundle

end Cover

end Thm18

end RationalBilliards
