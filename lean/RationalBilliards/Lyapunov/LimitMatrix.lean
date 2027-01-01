/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Lyapunov.Exponents

/-!
# The limit matrix and the slow spaces

For the multiplicative ergodic theorem [Ru79].  `LimP.Fl a`: the projection onto the space of the
vectors with exponent at most `a`; `Fl_iff`: it is characterised by the growth.  `tendsto_gram`: the
limit `Λ` of `(Aₙᵀ Aₙ)^{1/2n}` ([Ru79], Theorem 1.6 a)), with its eigenspaces.
-/

open Set Filter Topology MeasureTheory Matrix Ruelle79
open scoped InnerProductSpace RealInnerProductSpace

namespace RationalBilliards
namespace Sat19Met

section Abs

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {ι : Type*} [Fintype ι] [DecidableEq ι]
  {A : ℕ → E →L[ℝ] E} {b : ℕ → OrthonormalBasis ι ℝ E} {σ : ℕ → ι → ℝ} {χ : ι → ℝ}
  {P : ℝ → E →L[ℝ] E}

/-- the projection onto the vectors with exponent at most `a` -/
noncomputable def Fl (χ : ι → ℝ) (P : ℝ → E →L[ℝ] E) (a : ℝ) : E →L[ℝ] E :=
  ∑ w ∈ (vals χ).filter (· ≤ a), P w

namespace LimP

variable (L : LimP A b χ P)

include L

lemma P_P (v w : ℝ) (hv : v ∈ vals χ) (hw : w ∈ vals χ) (x : E) :
    P v (P w x) = if v = w then P w x else 0 := by
  split_ifs with h
  · subst h; exact congrArg (fun F : E →L[ℝ] E => F x) (L.mul_self hv)
  · exact congrArg (fun F : E →L[ℝ] E => F x) (L.mul_ne hv hw h)

lemma P_Fl (a : ℝ) {v : ℝ} (hv : v ∈ vals χ) (x : E) :
    P v (Fl χ P a x) = if v ≤ a then P v x else 0 := by
  rw [Fl, _root_.sum_apply, map_sum]
  rw [Finset.sum_congr rfl fun w hw => L.P_P v w hv (Finset.mem_filter.1 hw).1 x]
  rw [Finset.sum_ite_eq]
  simp [hv]

lemma ext_P {x y : E} (h : ∀ v ∈ vals χ, P v x = P v y) : x = y := by
  rw [← L.decomp x, ← L.decomp y]; exact Finset.sum_congr rfl h

lemma Fl_eq_iff (a : ℝ) (x : E) : Fl χ P a x = x ↔ ∀ w ∈ vals χ, a < w → P w x = 0 := by
  constructor
  · intro h w hw hwa
    rw [← h, L.P_Fl a hw, ite_eq_right (not_le.2 hwa)]
  · intro h
    refine L.ext_P fun v hv => ?_
    rw [L.P_Fl a hv]
    split_ifs with h1
    · rfl
    · exact (h v hv (not_le.1 h1)).symm

lemma Fl_idem (a : ℝ) (x : E) : Fl χ P a (Fl χ P a x) = Fl χ P a x := by
  rw [L.Fl_eq_iff]
  intro w hw h
  rw [L.P_Fl a hw, ite_eq_right (not_le.2 h)]

lemma Fl_symm (a : ℝ) (x y : E) : ⟪Fl χ P a x, y⟫ = ⟪x, Fl χ P a y⟫ := by
  rw [Fl, _root_.sum_apply, _root_.sum_apply, sum_inner, inner_sum]
  exact Finset.sum_congr rfl fun w hw => L.symm (Finset.mem_filter.1 hw).1 x y

lemma mem_range_P {v : ℝ} (hv : v ∈ vals χ) (x : E) :
    x ∈ LinearMap.range (P v).toLinearMap ↔ P v x = x :=
  ⟨by rintro ⟨y, rfl⟩; exact (L.P_P v v hv hv y).trans (ite_eq_left rfl), fun h => ⟨x, h⟩⟩

lemma finrank_Fl (a : ℝ) : Module.finrank ℝ (LinearMap.range (Fl χ P a).toLinearMap) =
    (Finset.univ.filter fun i => χ i ≤ a).card := by
  have h1 : LinearMap.IsProj (LinearMap.range (Fl χ P a).toLinearMap) (Fl χ P a).toLinearMap :=
    ⟨fun x => ⟨x, rfl⟩, by rintro _ ⟨y, rfl⟩; exact L.Fl_idem a y⟩
  have h2 : ∀ v ∈ vals χ, LinearMap.trace ℝ E (P v).toLinearMap = ((gp χ v).card : ℝ) :=
    fun v hv => by
      have h3 : LinearMap.IsProj (LinearMap.range (P v).toLinearMap) (P v).toLinearMap :=
        ⟨fun x => ⟨x, rfl⟩, by
          rintro _ ⟨y, rfl⟩; exact (L.P_P v v hv hv y).trans (ite_eq_left rfl)⟩
      rw [h3.trace, L.finrank_range hv]
  have h4 : (Fl χ P a).toLinearMap = ∑ w ∈ (vals χ).filter (· ≤ a), (P w).toLinearMap := by
    ext x; simp [Fl]
  have h5 := h1.trace
  rw [h4, map_sum, Finset.sum_congr rfl fun w hw => h2 w (Finset.mem_filter.1 hw).1, ← h4] at h5
  have h6 : (Finset.univ.filter fun i => χ i ≤ a).card =
      ∑ w ∈ (vals χ).filter (· ≤ a), (gp χ w).card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := χ) (t := (vals χ).filter (· ≤ a))]
    · refine Finset.sum_congr rfl fun w hw => congrArg Finset.card ?_
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_gp]
      exact ⟨fun h => h.2, fun h => ⟨h ▸ (Finset.mem_filter.1 hw).2, h⟩⟩
    · intro i hi
      have hi' := (Finset.mem_filter.1 (Finset.mem_coe.1 hi)).2
      exact Finset.mem_coe.2 (Finset.mem_filter.2 ⟨mem_vals.2 ⟨i, rfl⟩, hi'⟩)
  rw [h6]
  exact_mod_cast h5.symm

/-- **the slow spaces and the growth** -/
theorem Fl_iff (H : Reg A b σ χ) (a : ℝ) (x : E) : Fl χ P a x = x ↔
    ∀ δ > 0, ∃ C : ℝ, ∀ n : ℕ, ‖A n x‖ ≤ C * Real.exp (n * (a + δ)) := by
  rw [L.Fl_eq_iff]
  constructor
  · intro h δ hδ
    obtain ⟨C, hC, hCn⟩ := L.upper H a hδ
    refine ⟨C * ‖x‖, fun n => (hCn n x h).trans (le_of_eq (by ring))⟩
  · intro h w hw haw
    by_contra h0
    set δ := (w - a) / 4 with hδ
    have hδ0 : 0 < δ := by rw [hδ]; linarith
    obtain ⟨C, hC⟩ := h δ hδ0
    have h1 := L.lower H hw h0 hδ0
    have h2 : Tendsto (fun n : ℕ => Real.exp ((n : ℝ) * δ)) atTop atTop :=
      Real.tendsto_exp_atTop.comp (tendsto_natCast_atTop_atTop.atTop_mul_const hδ0)
    obtain ⟨n, h3, h4⟩ := (h1.and (h2.eventually_gt_atTop C)).exists
    have h5 := h3.trans (hC n)
    have h6 : Real.exp (n * (w - δ)) =
        Real.exp (n * δ) * Real.exp (n * δ) * Real.exp (n * (a + δ)) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; rw [hδ]; ring
    rw [h6] at h5
    have h7 := le_of_mul_le_mul_right h5 (Real.exp_pos _)
    have h8 : 1 ≤ Real.exp ((n : ℝ) * δ) := Real.one_le_exp (by positivity)
    nlinarith

/-- functions of the singular values converge -/
lemma tendsto_fun {c : ℕ → ι → ℝ} {f : ℝ → ℝ}
    (hc : ∀ i, Tendsto (fun n => c n i) atTop (𝓝 (f (χ i)))) :
    Tendsto (fun n : ℕ => ∑ i, c n i • pj (b n) {i}) atTop (𝓝 (∑ v ∈ vals χ, f v • P v)) := by
  have h1 : Tendsto (fun n => ∑ v ∈ vals χ, f v • pj (b n) (gp χ v)) atTop
      (𝓝 (∑ v ∈ vals χ, f v • P v)) :=
    tendsto_finsetSum _ fun v hv => (L.conv v hv).const_smul _
  have h2 : Tendsto (fun n : ℕ => ∑ i, (c n i - f (χ i)) • pj (b n) {i}) atTop (𝓝 0) := by
    refine squeeze_zero_norm (a := fun n : ℕ => ∑ i, |c n i - f (χ i)|) (fun n => ?_) ?_
    · refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_of_le_one_right (abs_nonneg _) (norm_pj_le_one _ _)
    · have : Tendsto (fun n : ℕ => ∑ i, |c n i - f (χ i)|) atTop
          (𝓝 (∑ i : ι, (0 : ℝ))) := by
        refine tendsto_finsetSum _ fun i _ => ?_
        have h3 := ((hc i).sub (tendsto_const_nhds (x := f (χ i)))).abs
        rw [sub_self, abs_zero] at h3
        exact h3
      simpa using this
  have h3 := h2.add h1
  rw [zero_add] at h3
  refine h3.congr fun n => ?_
  have h4 : ∑ v ∈ vals χ, f v • pj (b n) (gp χ v) = ∑ i, f (χ i) • pj (b n) {i} := by
    refine Eq.symm ?_
    rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := vals χ) (g := χ)
      fun i _ => mem_vals.2 ⟨i, rfl⟩]
    refine Finset.sum_congr rfl fun v _ => ?_
    have : Finset.univ.filter (fun i => χ i = v) = gp χ v := by ext i; simp [mem_gp]
    rw [this, pj, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [mem_gp.1 hi, pj, Finset.sum_singleton]
  rw [h4, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← add_smul, sub_add_cancel]

/-- the limit operator -/
lemma tendsto_exp (H : Reg A b σ χ) :
    Tendsto (fun n : ℕ => ∑ i, Real.exp (Real.log (σ n i) / n) • pj (b n) {i}) atTop
      (𝓝 (∑ v ∈ vals χ, Real.exp v • P v)) :=
  L.tendsto_fun fun i => (Real.continuous_exp.tendsto _).comp (H.lim i)

/-- the resolvents converge to the projection onto the slow space -/
lemma tendsto_res (H : Reg A b σ χ) {a : ℝ} (ha : ∀ i, χ i ≠ a) :
    Tendsto (fun n : ℕ => ∑ i, (1 + Real.exp (-(2 * n * a)) * σ n i ^ 2)⁻¹ • pj (b n) {i}) atTop
      (𝓝 (Fl χ P a)) := by
  have h1 := L.tendsto_fun (c := fun n i => (1 + Real.exp (-(2 * n * a)) * σ n i ^ 2)⁻¹)
    (f := fun v => if v ≤ a then 1 else 0) fun i => ?_
  · have : ∑ v ∈ vals χ, (if v ≤ a then (1 : ℝ) else 0) • P v = Fl χ P a := by
      rw [Fl, Finset.sum_filter]
      exact Finset.sum_congr rfl fun v _ => by split_ifs <;> simp
    rwa [this] at h1
  have h2 : ∀ᶠ n : ℕ in atTop, Real.exp (n * (2 * (Real.log (σ n i) / n - a))) =
      Real.exp (-(2 * n * a)) * σ n i ^ 2 := by
    filter_upwards [eventually_gt_atTop 0] with n hn
    have h3 : (n : ℝ) ≠ 0 := by positivity
    have h4 : σ n i ^ 2 = Real.exp (2 * Real.log (σ n i)) := by
      rw [two_mul, Real.exp_add, Real.exp_log ((H.sv n).pos i)]; ring
    rw [h4, ← Real.exp_add]
    congr 1
    field_simp
    ring
  have h5 : Tendsto (fun n : ℕ => 2 * (Real.log (σ n i) / n - a)) atTop (𝓝 (2 * (χ i - a))) :=
    ((H.lim i).sub_const a).const_mul 2
  have h6 := tendsto_natCast_atTop_atTop (R := ℝ)
  rcases lt_or_gt_of_ne (ha i) with h | h
  · have h7 := Real.tendsto_exp_atBot.comp (h6.atTop_mul_neg (by linarith) h5)
    have h8 : Tendsto (fun n : ℕ => Real.exp (-(2 * n * a)) * σ n i ^ 2) atTop (𝓝 0) :=
      h7.congr' h2
    have h9 := (h8.const_add 1).inv₀ (by norm_num)
    simpa [h.le] using h9
  · have h7 := Real.tendsto_exp_atTop.comp (h6.atTop_mul_pos (by linarith) h5)
    have h8 : Tendsto (fun n : ℕ => Real.exp (-(2 * n * a)) * σ n i ^ 2) atTop atTop :=
      h7.congr' h2
    have h9 := tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_left _ (1 : ℝ) h8)
    simp only [not_le.2 h, ite_false]
    exact h9

lemma Lam_apply {v : ℝ} (hv : v ∈ vals χ) (x : E) :
    P v ((∑ v ∈ vals χ, Real.exp v • P v) x) = Real.exp v • P v x := by
  rw [_root_.sum_apply, map_sum]
  have : ∀ w ∈ vals χ, P v ((Real.exp w • P w) x) = if v = w then Real.exp w • P w x else 0 :=
    fun w hw => by
      rw [_root_.smul_apply, map_smul, L.P_P v w hv hw]
      split_ifs <;> simp
  rw [Finset.sum_congr rfl this, Finset.sum_ite_eq, ite_eq_left hv]

lemma eigen_iff (t : ℝ) (x : E) : (∑ v ∈ vals χ, Real.exp v • P v) x = t • x ↔
    ∀ v ∈ vals χ, Real.exp v ≠ t → P v x = 0 := by
  constructor
  · intro h v hv hvt
    have h1 := L.Lam_apply hv x
    rw [h, map_smul] at h1
    have h2 : (t - Real.exp v) • P v x = 0 := by rw [sub_smul, h1, sub_self]
    exact (smul_eq_zero.1 h2).resolve_left fun h3 => hvt (by linarith)
  · intro h
    refine L.ext_P fun v hv => ?_
    rw [L.Lam_apply hv, map_smul]
    by_cases hvt : Real.exp v = t
    · rw [hvt]
    · rw [h v hv hvt, smul_zero, smul_zero]

end LimP

end Abs

variable {m : ℕ}

/-- the matrix of an operator -/
noncomputable def mE (F : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m)) :
    Matrix (Fin m) (Fin m) ℝ := (Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ)).symm F

lemma eM_mE (F : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m)) : eM (mE F) = F :=
  (Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ)).apply_symm_apply F

lemma mE_eM (A : Matrix (Fin m) (Fin m) ℝ) : mE (eM A) = A :=
  (Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ)).symm_apply_apply A

lemma eM_inj {A B : Matrix (Fin m) (Fin m) ℝ} (h : eM A = eM B) : A = B := by
  rw [← mE_eM A, h, mE_eM]

lemma mE_mul (F G : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m)) :
    mE (F * G) = mE F * mE G := eM_inj (by rw [eM_mul, eM_mE, eM_mE, eM_mE])

/-- `mE` as a linear map -/
noncomputable def mEl : (EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m)) →ₗ[ℝ]
    Matrix (Fin m) (Fin m) ℝ :=
  (Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ)).symm.toLinearEquiv.toLinearMap

lemma continuous_mE : Continuous (mE (m := m)) :=
  LinearMap.continuous_of_finiteDimensional (mEl (m := m))

lemma mE_mulVec (F : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin m)) : mE F *ᵥ ⇑x = ⇑(F x) := by
  conv_rhs => rw [← eM_mE F]
  rfl

/-- the functional calculus on an eigenvector -/
lemma cfc_eigen {H : Matrix (Fin m) (Fin m) ℝ} (hH : H.IsHermitian) (f : ℝ → ℝ) {u : Fin m → ℝ}
    {t : ℝ} (hu : H *ᵥ u = t • u) : hH.cfc f *ᵥ u = f t • u := by
  set U : Matrix (Fin m) (Fin m) ℝ := (hH.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℝ) with hU
  have h1 : star U * U = 1 := Unitary.coe_star_mul_self hH.eigenvectorUnitary
  have h2 : U * star U = 1 := Unitary.coe_mul_star_self hH.eigenvectorUnitary
  have hs : H = U * diagonal hH.eigenvalues * star U := by
    have := hH.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at this
    exact this
  have hf : hH.cfc f = U * diagonal (f ∘ hH.eigenvalues) * star U := by
    rw [IsHermitian.cfc, Unitary.conjStarAlgAut_apply]; rfl
  set w := star U *ᵥ u with hw
  have h3 : ∀ i, hH.eigenvalues i * w i = t * w i := fun i => by
    have h4 : star U *ᵥ (H *ᵥ u) = diagonal hH.eigenvalues *ᵥ w := by
      conv_lhs => rw [hs]
      rw [mulVec_mulVec, ← Matrix.mul_assoc, ← Matrix.mul_assoc, h1, Matrix.one_mul,
        ← mulVec_mulVec]
    rw [hu, mulVec_smul] at h4
    have := congrFun h4 i
    rw [mulVec_diagonal] at this
    exact this.symm
  have h5 : diagonal (f ∘ hH.eigenvalues) *ᵥ w = f t • w := by
    ext i
    rw [mulVec_diagonal, Pi.smul_apply, smul_eq_mul, Function.comp_apply]
    by_cases hi : w i = 0
    · rw [hi]; simp
    · rw [mul_right_cancel₀ hi (h3 i)]
  rw [hf, ← mulVec_mulVec, ← mulVec_mulVec, ← hw, h5, mulVec_smul, hw, mulVec_mulVec, h2,
      one_mulVec]

lemma gram_eq {A : Matrix (Fin m) (Fin m) ℝ}
    {b : OrthonormalBasis (Fin m) ℝ (EuclideanSpace ℝ (Fin m))} {σ : Fin m → ℝ}
    (hσ : ∀ i, 0 < σ i) (he : ∀ i, (Aᵀ * A) *ᵥ ⇑(b i) = σ i ^ 2 • ⇑(b i)) (n : ℕ) :
    gramRoot A n = mE (∑ i, Real.exp (Real.log (σ i) / n) • pj b {i}) := by
  refine eM_inj ?_
  rw [eM_mE]
  refine ContinuousLinearMap.coe_injective (b.toBasis.ext fun i => ?_)
  rw [OrthonormalBasis.coe_toBasis]
  show eM (gramRoot A n) (b i) = (∑ i, Real.exp (Real.log (σ i) / n) • pj b {i}) (b i)
  have h1 : (∑ i, Real.exp (Real.log (σ i) / n) • pj b {i}) (b i) =
      Real.exp (Real.log (σ i) / n) • b i := by
    rw [_root_.sum_apply, Finset.sum_eq_single i]
    · rw [_root_.smul_apply, pj_apply, Finset.sum_singleton, OrthonormalBasis.inner_eq_ite]; simp
    · intro j _ hj
      rw [_root_.smul_apply, pj_apply, Finset.sum_singleton, OrthonormalBasis.inner_eq_ite]
      simp [hj]
    · simp
  rw [h1]
  have h2 := cfc_eigen (isHermitian_conjTranspose_mul_self A)
    (fun t => t ^ ((2 * (n : ℝ))⁻¹)) (u := ⇑(b i)) (t := σ i ^ 2) (by
      exact (congrArg (fun B : Matrix (Fin m) (Fin m) ℝ => (B * A) *ᵥ ⇑(b i))
        (conjTranspose_eq_transpose_of_trivial A)).trans (he i))
  have h3 : (σ i ^ 2) ^ ((2 * (n : ℝ))⁻¹) = Real.exp (Real.log (σ i) / n) := by
    rw [Real.rpow_def_of_pos (pow_pos (hσ i) 2), Real.log_pow]
    congr 1
    push_cast
    rw [mul_inv]; ring
  rw [← h3]
  ext k
  exact congrFun h2 k

lemma eM_eig {A : Matrix (Fin m) (Fin m) ℝ} {u : EuclideanSpace ℝ (Fin m)} {t : ℝ}
    (h : A *ᵥ ⇑u = t • ⇑u) : eM A u = t • u := by
  ext k; exact congrFun h k

lemma res_eq {A : Matrix (Fin m) (Fin m) ℝ}
    {b : OrthonormalBasis (Fin m) ℝ (EuclideanSpace ℝ (Fin m))} {σ : Fin m → ℝ}
    (he : ∀ i, (Aᵀ * A) *ᵥ ⇑(b i) = σ i ^ 2 • ⇑(b i)) {c : ℝ} (hc : 0 ≤ c) :
    (1 + c • (Aᵀ * A))⁻¹ = mE (∑ i, (1 + c * σ i ^ 2)⁻¹ • pj b {i}) := by
  have h1 : ∀ i, (∑ i, (1 + c * σ i ^ 2)⁻¹ • pj b {i}) (b i) = (1 + c * σ i ^ 2)⁻¹ • b i := by
    intro i
    rw [_root_.sum_apply, Finset.sum_eq_single i]
    · rw [_root_.smul_apply, pj_apply, Finset.sum_singleton, OrthonormalBasis.inner_eq_ite]; simp
    · intro j _ hj
      rw [_root_.smul_apply, pj_apply, Finset.sum_singleton, OrthonormalBasis.inner_eq_ite]
      simp [hj]
    · simp
  have h2 : ∀ i, eM (1 + c • (Aᵀ * A)) (b i) = (1 + c * σ i ^ 2) • b i := fun i => eM_eig (by
    rw [Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, he, add_smul, one_smul,
      smul_smul])
  generalize (∑ i, (1 + c * σ i ^ 2)⁻¹ • pj b {i}) = S at h1
  refine Matrix.inv_eq_right_inv ?_
  generalize 1 + c • (Aᵀ * A) = B at h2
  refine eM_inj ?_
  rw [eM_mul, eM_mE, eM_one]
  have key : ∀ i, (eM B * S) (b i) = (1 : EuclideanSpace ℝ (Fin m) →L[ℝ] _) (b i) := fun i => by
    have h3 : 1 + c * σ i ^ 2 ≠ 0 := by positivity
    show eM B (S (b i)) = b i
    rw [h1, map_smul, h2, smul_smul, inv_mul_cancel₀ h3, one_smul]
  refine ContinuousLinearMap.coe_injective (b.toBasis.ext fun i => ?_)
  rw [OrthonormalBasis.coe_toBasis]
  exact key i

/-- the limit matrix `Λ` -/
noncomputable def Lam (χ : Fin m → ℝ)
    (P : ℝ → EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m)) :
    Matrix (Fin m) (Fin m) ℝ := mE (∑ v ∈ vals χ, Real.exp v • P v)

theorem tendsto_gram {A : ℕ → Matrix (Fin m) (Fin m) ℝ}
    {b : ℕ → OrthonormalBasis (Fin m) ℝ (EuclideanSpace ℝ (Fin m))} {σ : ℕ → Fin m → ℝ}
    {χ : Fin m → ℝ} {P : ℝ → EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m)}
    (H : Reg (fun n => eM (A n)) b σ χ) (L : LimP (fun n => eM (A n)) b χ P)
    (he : ∀ n i, ((A n)ᵀ * A n) *ᵥ ⇑(b n i) = σ n i ^ 2 • ⇑(b n i)) :
    Tendsto (fun n => gramRoot (A n) n) atTop (𝓝 (Lam χ P)) := by
  refine ((continuous_mE.tendsto _).comp (L.tendsto_exp H)).congr fun n => ?_
  exact (gram_eq (H.sv n).pos (he n) n).symm

/-- the subspace of `ℝ^m` of a subspace of the Euclidean space -/
noncomputable def dn (S : Submodule ℝ (EuclideanSpace ℝ (Fin m))) : Submodule ℝ (Fin m → ℝ) :=
  S.map (WithLp.linearEquiv 2 ℝ (Fin m → ℝ)).toLinearMap

lemma mem_dn {S : Submodule ℝ (EuclideanSpace ℝ (Fin m))} {u : Fin m → ℝ} :
    u ∈ dn S ↔ WithLp.toLp 2 u ∈ S := by
  constructor
  · rintro ⟨x, hx, rfl⟩; exact hx
  · intro h; exact ⟨_, h, rfl⟩

lemma finrank_dn (S : Submodule ℝ (EuclideanSpace ℝ (Fin m))) :
    Module.finrank ℝ (dn S) = Module.finrank ℝ S :=
  LinearEquiv.finrank_map_eq (WithLp.linearEquiv 2 ℝ (Fin m → ℝ)) S

lemma eigenspace_Lam {A : ℕ → EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m)}
    {b : ℕ → OrthonormalBasis (Fin m) ℝ (EuclideanSpace ℝ (Fin m))} {χ : Fin m → ℝ}
    {P : ℝ → EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m)} (L : LimP A b χ P)
    (t : ℝ) (u : Fin m → ℝ) : u ∈ Module.End.eigenspace (Matrix.toLin' (Lam χ P)) t ↔
      ∀ v ∈ vals χ, Real.exp v ≠ t → P v (WithLp.toLp 2 u) = 0 := by
  rw [Module.End.mem_eigenspace_iff, ← L.eigen_iff t, Matrix.toLin'_apply']
  have h1 := mE_mulVec (∑ v ∈ vals χ, Real.exp v • P v) (WithLp.toLp 2 u)
  constructor
  · intro h
    ext i
    exact (congrFun h1 i).symm.trans (congrFun h i)
  · intro h
    refine h1.trans ?_
    rw [h]; rfl

lemma eigenspace_Lam_eq {A : ℕ → EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m)}
    {b : ℕ → OrthonormalBasis (Fin m) ℝ (EuclideanSpace ℝ (Fin m))} {χ : Fin m → ℝ}
    {P : ℝ → EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m)} (L : LimP A b χ P)
    {v : ℝ} (hv : v ∈ vals χ) : Module.End.eigenspace (Matrix.toLin' (Lam χ P)) (Real.exp v) =
      dn (LinearMap.range (P v).toLinearMap) := by
  ext u
  rw [eigenspace_Lam L, mem_dn, L.mem_range_P hv]
  constructor
  · intro h
    refine L.ext_P fun w hw => ?_
    rw [L.P_P w v hw hv]
    split_ifs with h1
    · rw [h1]
    · exact (h w hw fun h2 => h1 (Real.exp_injective h2)).symm
  · intro h w hw h1
    rw [← h, L.P_P w v hw hv, ite_eq_right fun h2 => h1 (by rw [h2])]

end Sat19Met
end RationalBilliards
