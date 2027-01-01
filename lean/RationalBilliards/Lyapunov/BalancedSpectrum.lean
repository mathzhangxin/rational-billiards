/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec04_Walks.GrowthFromErgodicTheorem

/-!
# The spectrum on `B` from the chart spectrum on `𝒱_a`

If `P T(y) = A(y) P` for a norm-nonincreasing `P` whose kernel is spanned by orthonormal vectors
`z_j` with `T(y) z_j = e^{κ_j} z_j`, the spectrum of `T` is that of `A` together with the `κ_j`
(`SpecBridge.block_spectrum`). Hence the spectrum on `B` from the spectrum on `𝒱_a` in period
charts (`Thm18.bSpectrum_of_chartSpectrum`). Paper: tex 787–795.
-/

open MeasureTheory Filter Topology Matrix
open scoped MatrixGroups

noncomputable section

namespace Ruelle79

namespace SpecBridge

/-! ### Euclidean helpers -/

section Eucl

variable {m : ℕ}

private lemma eucl_eq_norm' (v : Fin m → ℝ) :
    eucl v = ‖(WithLp.toLp 2 v : EuclideanSpace ℝ (Fin m))‖ := by
  rw [EuclideanSpace.norm_eq, eucl]
  congr 1
  simp only [dotProduct, Real.norm_eq_abs, sq_abs]
  exact Finset.sum_congr rfl fun i _ => (sq (v i)).symm

lemma eucl_add_le' (u v : Fin m → ℝ) : eucl (u + v) ≤ eucl u + eucl v := by
  simp only [eucl_eq_norm', WithLp.toLp_add]
  exact norm_add_le _ _

lemma eucl_neg' (v : Fin m → ℝ) : eucl (-v) = eucl v := by
  simp only [eucl, neg_dotProduct, dotProduct_neg, neg_neg]

lemma eucl_zero' : eucl (0 : Fin m → ℝ) = 0 := by simp [eucl]

lemma eucl_sum_le {ι : Type*} (s : Finset ι) (f : ι → Fin m → ℝ) :
    eucl (∑ i ∈ s, f i) ≤ ∑ i ∈ s, eucl (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [eucl]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (eucl_add_le' _ _).trans (by linarith)

lemma abs_dot_le_eucl (u v : Fin m → ℝ) : |u ⬝ᵥ v| ≤ eucl u * eucl v := by
  have h := abs_real_inner_le_norm (WithLp.toLp 2 v : EuclideanSpace ℝ (Fin m))
    (WithLp.toLp 2 u)
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial] at h
  rw [eucl_eq_norm', eucl_eq_norm', mul_comm]
  exact h

end Eucl

/-! ### Exponential rates -/

lemma ev_le_exp {y : ℕ → ℝ} {c θ : ℝ} (hc : c < θ)
    (h : Tendsto (fun n : ℕ => Real.log (y n) / ((n : ℝ) + 1)) atTop (𝓝 c)) :
    ∀ᶠ n : ℕ in atTop, y n ≤ Real.exp (θ * ((n : ℝ) + 1)) := by
  filter_upwards [h.eventually (gt_mem_nhds hc)] with n hn
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  rcases le_or_gt (y n) 0 with h0 | h0
  · exact h0.trans (Real.exp_pos _).le
  · rw [div_lt_iff₀ hn1] at hn
    calc y n = Real.exp (Real.log (y n)) := (Real.exp_log h0).symm
      _ ≤ _ := Real.exp_le_exp.2 hn.le

lemma ev_ge_exp {y : ℕ → ℝ} {c θ : ℝ} (hc : θ < c) (hpos : ∀ n, 0 < y n)
    (h : Tendsto (fun n : ℕ => Real.log (y n) / ((n : ℝ) + 1)) atTop (𝓝 c)) :
    ∀ᶠ n : ℕ in atTop, Real.exp (θ * ((n : ℝ) + 1)) ≤ y n := by
  filter_upwards [h.eventually (lt_mem_nhds hc)] with n hn
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  rw [lt_div_iff₀ hn1] at hn
  calc Real.exp (θ * ((n : ℝ) + 1)) ≤ Real.exp (Real.log (y n)) := Real.exp_le_exp.2 hn.le
    _ = y n := Real.exp_log (hpos n)

lemma exists_uniform {ι : Type*} (F : Finset ι) {cs : ℝ} (P : ι → ℝ → Prop)
    (hmono : ∀ i θ θ', θ ≤ θ' → P i θ → P i θ') (h : ∀ i ∈ F, ∃ θ < cs, P i θ) :
    ∃ θ < cs, ∀ i ∈ F, P i θ := by
  classical
  induction F using Finset.induction_on with
  | empty => exact ⟨cs - 1, by linarith, by simp⟩
  | insert a s ha ih =>
    obtain ⟨θ1, h1, hs⟩ := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    obtain ⟨θ2, h2, ha'⟩ := h a (Finset.mem_insert_self a s)
    refine ⟨max θ1 θ2, max_lt h1 h2, fun i hi => ?_⟩
    rcases Finset.mem_insert.1 hi with rfl | hi
    · exact hmono _ _ _ (le_max_right _ _) ha'
    · exact hmono _ _ _ (le_max_left _ _) (hs i hi)

/-- **No domination by slower terms.**  A sequence `X ≥ x₀ - ∑ x_j`, where `x₀` has exponential
rate `c*` and every `x_j` has a rate `< c*` (or vanishes), cannot be bounded by `∑ y_i` with every
`y_i` of rate `< c*` (or vanishing). -/
theorem dom_false {ι ι' : Type*} (F : Finset ι) (G : Finset ι') {X Y x0 : ℕ → ℝ}
    {y : ι → ℕ → ℝ} {x : ι' → ℕ → ℝ} {cs : ℝ}
    (hXY : ∀ n, X n ≤ Y n) (hY : ∀ n, Y n ≤ ∑ i ∈ F, y i n)
    (hy : ∀ i ∈ F, (∀ n, y i n = 0) ∨ ∃ c < cs,
      Tendsto (fun n : ℕ => Real.log (y i n) / ((n : ℝ) + 1)) atTop (𝓝 c))
    (hX : ∀ n, x0 n - ∑ j ∈ G, x j n ≤ X n)
    (hx : ∀ j ∈ G, (∀ n, x j n = 0) ∨ ∃ c < cs,
      Tendsto (fun n : ℕ => Real.log (x j n) / ((n : ℝ) + 1)) atTop (𝓝 c))
    (hx0 : ∀ n, 0 < x0 n)
    (hx0r : Tendsto (fun n : ℕ => Real.log (x0 n) / ((n : ℝ) + 1)) atTop (𝓝 cs)) : False := by
  have hP : ∀ f : ℕ → ℝ, ((∀ n, f n = 0) ∨ ∃ c < cs,
      Tendsto (fun n : ℕ => Real.log (f n) / ((n : ℝ) + 1)) atTop (𝓝 c)) →
      ∃ θ < cs, ∀ᶠ n : ℕ in atTop, f n ≤ Real.exp (θ * ((n : ℝ) + 1)) := by
    rintro f (h0 | ⟨c, hc, hr⟩)
    · exact ⟨cs - 1, by linarith, Eventually.of_forall fun n => by
        rw [h0 n]; exact (Real.exp_pos _).le⟩
    · exact ⟨(c + cs) / 2, by linarith, ev_le_exp (by linarith) hr⟩
  have hmono : ∀ (f : ℕ → ℝ) (θ θ' : ℝ), θ ≤ θ' →
      (∀ᶠ n : ℕ in atTop, f n ≤ Real.exp (θ * ((n : ℝ) + 1))) →
      ∀ᶠ n : ℕ in atTop, f n ≤ Real.exp (θ' * ((n : ℝ) + 1)) := fun f θ θ' hθ h =>
    h.mono fun n hn => hn.trans (Real.exp_le_exp.2
      (mul_le_mul_of_nonneg_right hθ (by positivity)))
  obtain ⟨θa, hθa, hFa⟩ := exists_uniform F (cs := cs)
    (fun i θ => ∀ᶠ n : ℕ in atTop, y i n ≤ Real.exp (θ * ((n : ℝ) + 1)))
    (fun i => hmono (y i)) (fun i hi => hP _ (hy i hi))
  obtain ⟨θb, hθb, hGb⟩ := exists_uniform G (cs := cs)
    (fun j θ => ∀ᶠ n : ℕ in atTop, x j n ≤ Real.exp (θ * ((n : ℝ) + 1)))
    (fun j => hmono (x j)) (fun j hj => hP _ (hx j hj))
  set θ1 := max θa θb with hθ1def
  have hθ1 : θ1 < cs := max_lt hθa hθb
  set θ2 := (θ1 + cs) / 2 with hθ2def
  have hF : ∀ᶠ n : ℕ in atTop, ∀ i ∈ F, y i n ≤ Real.exp (θ1 * ((n : ℝ) + 1)) :=
    (Filter.eventually_all_finset F).2 fun i hi => hmono _ _ _ (le_max_left _ _) (hFa i hi)
  have hG : ∀ᶠ n : ℕ in atTop, ∀ j ∈ G, x j n ≤ Real.exp (θ1 * ((n : ℝ) + 1)) :=
    (Filter.eventually_all_finset G).2 fun j hj => hmono _ _ _ (le_max_right _ _) (hGb j hj)
  have h0 : ∀ᶠ n : ℕ in atTop, Real.exp (θ2 * ((n : ℝ) + 1)) ≤ x0 n :=
    ev_ge_exp (by linarith) hx0 hx0r
  have hbig : ∀ᶠ n : ℕ in atTop,
      ((F.card : ℝ) + G.card) < Real.exp ((θ2 - θ1) * ((n : ℝ) + 1)) := by
    have ht : Tendsto (fun n : ℕ => (θ2 - θ1) * ((n : ℝ) + 1)) atTop atTop :=
      Tendsto.const_mul_atTop (by linarith)
        (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
    exact (Real.tendsto_exp_atTop.comp ht).eventually_gt_atTop _
  obtain ⟨n, hFn, hGn, h0n, hbn⟩ := (hF.and (hG.and (h0.and hbig))).exists
  have e1 : Y n ≤ F.card * Real.exp (θ1 * ((n : ℝ) + 1)) := by
    refine (hY n).trans ?_
    calc ∑ i ∈ F, y i n ≤ ∑ _i ∈ F, Real.exp (θ1 * ((n : ℝ) + 1)) := Finset.sum_le_sum hFn
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  have e2 : ∑ j ∈ G, x j n ≤ G.card * Real.exp (θ1 * ((n : ℝ) + 1)) := by
    calc ∑ j ∈ G, x j n ≤ ∑ _j ∈ G, Real.exp (θ1 * ((n : ℝ) + 1)) := Finset.sum_le_sum hGn
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  have e3 : Real.exp (θ2 * ((n : ℝ) + 1)) = Real.exp ((θ2 - θ1) * ((n : ℝ) + 1)) *
      Real.exp (θ1 * ((n : ℝ) + 1)) := by
    rw [← Real.exp_add]; ring_nf
  have hpos := Real.exp_pos (θ1 * ((n : ℝ) + 1))
  have h4 := hX n
  have h5 := hXY n
  nlinarith

/-! ### Iterates of an intertwined pair of cocycles -/

section Iter

variable {Ω : Type*} {m d : ℕ} {T : Ω → Matrix (Fin m) (Fin m) ℝ}
  {A : Ω → Matrix (Fin d) (Fin d) ℝ} (P : (Fin m → ℝ) →ₗ[ℝ] (Fin d → ℝ))

lemma iter_intertwine (f : Ω → Ω) (hP1 : ∀ y w, P (T y *ᵥ w) = A y *ᵥ P w) :
    ∀ n x w, P (iter f T n x *ᵥ w) = iter f A n x *ᵥ P w
  | 0, x, w => by simp [iter]
  | n + 1, x, w => by
    simp only [iter]
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hP1, iter_intertwine f hP1 n x w]

lemma iterInv_intertwine (τ : Ω ≃ Ω) (hP1 : ∀ y w, P (T y *ᵥ w) = A y *ᵥ P w)
    (hdetT : ∀ y, IsUnit (T y).det) (hdetA : ∀ y, IsUnit (A y).det) :
    ∀ n x w, P (iterInv τ T n x *ᵥ w) = iterInv τ A n x *ᵥ P w
  | 0, x, w => by simp [iterInv]
  | n + 1, x, w => by
    simp only [iterInv]
    set y := τ.symm^[n + 1] x
    have hstep : ∀ w' : Fin m → ℝ, P ((T y)⁻¹ *ᵥ w') = (A y)⁻¹ *ᵥ P w' := by
      intro w'
      have h := hP1 y ((T y)⁻¹ *ᵥ w')
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (hdetT _), Matrix.one_mulVec] at h
      rw [h, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (hdetA _), Matrix.one_mulVec]
    calc P (((T y)⁻¹ * iterInv τ T n x) *ᵥ w) = P ((T y)⁻¹ *ᵥ (iterInv τ T n x *ᵥ w)) := by
          rw [Matrix.mulVec_mulVec]
      _ = (A y)⁻¹ *ᵥ (iterInv τ A n x *ᵥ P w) := by
          rw [hstep, iterInv_intertwine τ hP1 hdetT hdetA n x w]
      _ = _ := by rw [Matrix.mulVec_mulVec]

lemma iterZ_intertwine (τ : Ω ≃ Ω) (hP1 : ∀ y w, P (T y *ᵥ w) = A y *ᵥ P w)
    (hdetT : ∀ y, IsUnit (T y).det) (hdetA : ∀ y, IsUnit (A y).det) (k : ℤ) (x : Ω)
    (w : Fin m → ℝ) : P (iterZ τ T k x *ᵥ w) = iterZ τ A k x *ᵥ P w := by
  cases k with
  | ofNat n => exact iter_intertwine P τ hP1 n x w
  | negSucc n => exact iterInv_intertwine P τ hP1 hdetT hdetA (n + 1) x w

lemma iter_eigen (f : Ω → Ω) {z : Fin m → ℝ} {c : ℝ} (hz1 : ∀ y, T y *ᵥ z = Real.exp c • z) :
    ∀ n x, iter f T n x *ᵥ z = Real.exp (c * n) • z
  | 0, x => by simp [iter]
  | n + 1, x => by
    simp only [iter]
    rw [← Matrix.mulVec_mulVec, iter_eigen f hz1 n x, Matrix.mulVec_smul, hz1, smul_smul,
      ← Real.exp_add]
    congr 2
    push_cast; ring

lemma inv_eigen {M : Matrix (Fin m) (Fin m) ℝ} (hM : IsUnit M.det) {z : Fin m → ℝ} {c : ℝ}
    (h : M *ᵥ z = Real.exp c • z) : M⁻¹ *ᵥ z = Real.exp (-c) • z := by
  have h' := congrArg (fun v => M⁻¹ *ᵥ v) h
  simp only [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hM, Matrix.one_mulVec,
    Matrix.mulVec_smul] at h'
  conv_rhs => rw [h']
  rw [smul_smul, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_smul]

lemma iterInv_eigen (τ : Ω ≃ Ω) (hdetT : ∀ y, IsUnit (T y).det) {z : Fin m → ℝ} {c : ℝ}
    (hz1 : ∀ y, T y *ᵥ z = Real.exp c • z) :
    ∀ n x, iterInv τ T n x *ᵥ z = Real.exp (-(c * n)) • z
  | 0, x => by simp [iterInv]
  | n + 1, x => by
    simp only [iterInv]
    rw [← Matrix.mulVec_mulVec, iterInv_eigen τ hdetT hz1 n x, Matrix.mulVec_smul,
      inv_eigen (hdetT _) (hz1 _), smul_smul, ← Real.exp_add]
    congr 2
    push_cast; ring

lemma iterZ_eigen (τ : Ω ≃ Ω) (hdetT : ∀ y, IsUnit (T y).det) {z : Fin m → ℝ} {c : ℝ}
    (hz1 : ∀ y, T y *ᵥ z = Real.exp c • z) (k : ℤ) (x : Ω) :
    iterZ τ T k x *ᵥ z = Real.exp (c * k) • z := by
  cases k with
  | ofNat n =>
    have h := iter_eigen τ hz1 n x
    rw [show iterZ τ T (Int.ofNat n) x = iter τ T n x from rfl, h]
    congr 2
  | negSucc n =>
    have h := iterInv_eigen τ hdetT hz1 (n + 1) x
    rw [Int.cast_negSucc]
    refine h.trans ?_
    congr 2
    push_cast; ring

lemma isUnit_det_iterZ (τ : Ω ≃ Ω) (hdetT : ∀ y, IsUnit (T y).det) (k : ℤ) (x : Ω) :
    IsUnit (iterZ τ T k x).det := by
  have hinv : ∀ n x, IsUnit (iterInv τ T n x).det := by
    intro n
    induction n with
    | zero => intro x; simp [iterInv]
    | succ n ih =>
      intro x
      simp only [iterInv, det_mul]
      exact (isUnit_nonsing_inv_det _ (hdetT _)).mul (ih x)
  cases k with
  | ofNat n => exact isUnit_det_iter τ hdetT n x
  | negSucc n => exact hinv (n + 1) x

lemma mulVec_ne_zero_of_isUnit {M : Matrix (Fin m) (Fin m) ℝ} (hM : IsUnit M.det)
    {v : Fin m → ℝ} (hv : v ≠ 0) : M *ᵥ v ≠ 0 := by
  intro h
  have := congrArg (fun w => M⁻¹ *ᵥ w) h
  simp only [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hM, Matrix.one_mulVec,
    Matrix.mulVec_zero] at this
  exact hv this

end Iter

/-! ### Sums of Oseledets summands with exponents in a set -/

section Spec

variable {Ω : Type*} [MeasurableSpace Ω] {ρ : Measure Ω} {τ : Ω ≃ᵐ Ω} {m : ℕ}
  {T : Ω → Matrix (Fin m) (Fin m) ℝ}

/-- `⊕_{λ_x^{(r)} ∈ L} W_x^{(r)}`: the sum of the Oseledets summands at `x` whose exponent lies
in `L`. -/
def specSub (D : METData ρ τ T) (x : Ω) (L : Set ℝ) : Submodule ℝ (Fin m → ℝ) :=
  ⨆ (r : ℕ) (_ : r < D.s x) (_ : D.lam x r ∈ L), D.W x r

open Classical in
/-- The total dimension of the Oseledets summands at `x` whose exponent lies in `L`. -/
def specCnt (D : METData ρ τ T) (x : Ω) (L : Set ℝ) : ℕ :=
  ∑ r ∈ Finset.range (D.s x), if D.lam x r ∈ L then Module.finrank ℝ (D.W x r) else 0

open Classical in
/-- The multiplicity of `v` as an exponent at `x` (`0` if `v` is not an exponent). -/
def specMult (D : METData ρ τ T) (x : Ω) (v : ℝ) : ℕ :=
  ∑ r ∈ Finset.range (D.s x), if D.lam x r = v then Module.finrank ℝ (D.W x r) else 0

lemma finrank_specSub (D : METData ρ τ T) {x : Ω} (hx : x ∈ D.Δ) (L : Set ℝ) :
    Module.finrank ℝ (specSub D x L) = specCnt D x L := by
  classical
  have h := finrank_iSup_lt (fun r => ⨆ (_ : D.lam x r ∈ L), D.W x r) (D.s x) fun r hr => by
    refine (D.indep x hx r).symm.mono ?_ (iSup_le fun _ => le_rfl)
    refine iSup₂_le fun r' hr' => iSup_le fun _ => ?_
    exact le_iSup₂_of_le (f := fun j (_ : j ≠ r) => D.W x j) r' hr'.ne le_rfl
  unfold specSub specCnt
  rw [h]
  refine Finset.sum_congr rfl fun r _ => ?_
  by_cases hL : D.lam x r ∈ L
  · rw [iSup_pos hL]; simp [hL]
  · rw [iSup_neg hL]; simp [hL]

lemma specCnt_add_compl (D : METData ρ τ T) {x : Ω} (hx : x ∈ D.Δ) (L : Set ℝ) :
    specCnt D x L + specCnt D x Lᶜ = m := by
  classical
  unfold specCnt
  rw [← Finset.sum_add_distrib]
  refine Eq.trans (Finset.sum_congr rfl fun r _ => ?_) (D.sum_finrank_W hx)
  by_cases h : D.lam x r ∈ L
  · simp [h]
  · simp [h]

lemma specCnt_Iic (D : METData ρ τ T) (x : Ω) (v : ℝ) :
    specCnt D x (Set.Iic v) = specCnt D x (Set.Iio v) + specMult D x v := by
  classical
  unfold specCnt specMult
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r _ => ?_
  rcases lt_trichotomy (D.lam x r) v with h | h | h
  · simp [h, h.le, h.ne]
  · simp [h]
  · simp [not_le.2 h, not_lt.2 h.le, h.ne']

/-- Every vector is a sum of vectors of the Oseledets summands. -/
lemma exists_decomp (D : METData ρ τ T) {x : Ω} (hx : x ∈ D.Δ) (u : Fin m → ℝ) :
    ∃ w : ℕ → Fin m → ℝ, (∀ r ∈ Finset.range (D.s x), w r ∈ D.W x r) ∧
      ∑ r ∈ Finset.range (D.s x), w r = u := by
  have hu : u ∈ ⨆ r ∈ Finset.range (D.s x), D.W x r := by
    have htop : (⨆ r ∈ Finset.range (D.s x), D.W x r) = ⊤ := by
      rw [eq_top_iff, ← D.iSup_eq_top x hx]
      refine iSup_le fun r => ?_
      by_cases hr : r < D.s x
      · exact le_iSup₂_of_le (f := fun r (_ : r ∈ Finset.range (D.s x)) => D.W x r) r
          (Finset.mem_range.2 hr) le_rfl
      · rw [D.W_eq_bot x hx r (not_lt.1 hr)]; exact bot_le
    rw [htop]; trivial
  obtain ⟨μ, hμ⟩ := (Submodule.mem_iSup_finset_iff_exists_sum _ u).1 hu
  exact ⟨fun r => μ r, fun r _ => (μ r).2, hμ⟩

/-- A vector of `specSub` is a sum of vectors of the summands with exponent in `L`. -/
lemma exists_decomp_specSub (D : METData ρ τ T) {x : Ω} {L : Set ℝ} {u : Fin m → ℝ}
    (hu : u ∈ specSub D x L) :
    ∃ w : ℕ → Fin m → ℝ, (∀ r ∈ Finset.range (D.s x), w r ∈ D.W x r ∧
      (w r ≠ 0 → D.lam x r ∈ L)) ∧ ∑ r ∈ Finset.range (D.s x), w r = u := by
  have e : specSub D x L =
      ⨆ r ∈ Finset.range (D.s x), (⨆ (_ : D.lam x r ∈ L), D.W x r) := by
    unfold specSub; simp only [Finset.mem_range]
  rw [e] at hu
  obtain ⟨μ, hμ⟩ := (Submodule.mem_iSup_finset_iff_exists_sum _ u).1 hu
  refine ⟨fun r => μ r, fun r _ => ?_, hμ⟩
  have h : (μ r : Fin m → ℝ) ∈ ⨆ (_ : D.lam x r ∈ L), D.W x r := (μ r).2
  by_cases hL : D.lam x r ∈ L
  · exact ⟨(iSup_le fun _ => le_rfl : (⨆ (_ : D.lam x r ∈ L), D.W x r) ≤ D.W x r) h,
      fun _ => hL⟩
  · have h0 : ((μ r : Fin m → ℝ)) = 0 := (Submodule.mem_bot ℝ).1
      ((iSup_le fun h' => absurd h' hL : (⨆ (_ : D.lam x r ∈ L), D.W x r) ≤ ⊥) h)
    exact ⟨by simp only [h0]; exact Submodule.zero_mem _, fun hne => absurd h0 hne⟩

lemma sum_mem_specSub (D : METData ρ τ T) {x : Ω} {L : Set ℝ} {w : ℕ → Fin m → ℝ}
    (hw : ∀ r ∈ Finset.range (D.s x), w r ∈ D.W x r ∧ (w r ≠ 0 → D.lam x r ∈ L)) :
    ∑ r ∈ Finset.range (D.s x), w r ∈ specSub D x L := by
  refine Submodule.sum_mem _ fun r hr => ?_
  obtain ⟨h1, h2⟩ := hw r hr
  by_cases h0 : w r = 0
  · rw [h0]; exact Submodule.zero_mem _
  · exact Submodule.mem_iSup_of_mem r (Submodule.mem_iSup_of_mem (Finset.mem_range.1 hr)
      (Submodule.mem_iSup_of_mem (h2 h0) h1))

variable {d : ℕ} {A : Ω → Matrix (Fin d) (Fin d) ℝ}

/-- **Images of slow (or fast) summands.**  Let `P` be a norm-nonincreasing linear map with
`P B_n = B'_n P`, where `B_n`, `B'_n` are the iterates (forward if `σ = 1`, backward if `σ = -1`)
of two cocycles with Oseledets data `D`, `DA` at `x`, so that vectors of `W^{(r)}` have rate
`σ λ^{(r)}`.  If `L` is a lower set for the order `σ a ≤ σ b`, then `P` maps
`⊕_{λ ∈ L} W_D` into `⊕_{λ ∈ L} W_{DA}`: otherwise the image would have a component of rate
larger than all rates of the source (`dom_false`). -/
theorem core_map (D : METData ρ τ T) (DA : METData ρ τ A) {x : Ω} (hxA : x ∈ DA.Δ)
    (P : (Fin m → ℝ) →ₗ[ℝ] (Fin d → ℝ)) (hPn : ∀ w, eucl (P w) ≤ eucl w)
    (BT : ℕ → Matrix (Fin m) (Fin m) ℝ) (BA : ℕ → Matrix (Fin d) (Fin d) ℝ)
    (hP : ∀ n w, P (BT n *ᵥ w) = BA n *ᵥ P w) (hinjA : ∀ n v, v ≠ 0 → BA n *ᵥ v ≠ 0)
    (σ : ℝ) (hσ : σ ≠ 0)
    (hrT : ∀ r, ∀ w ∈ D.W x r, w ≠ 0 → Tendsto (fun n : ℕ =>
      Real.log (eucl (BT n *ᵥ w)) / ((n : ℝ) + 1)) atTop (𝓝 (σ * D.lam x r)))
    (hrA : ∀ r, ∀ w ∈ DA.W x r, w ≠ 0 → Tendsto (fun n : ℕ =>
      Real.log (eucl (BA n *ᵥ w)) / ((n : ℝ) + 1)) atTop (𝓝 (σ * DA.lam x r)))
    (L : Set ℝ) (hL : ∀ a b, σ * a ≤ σ * b → b ∈ L → a ∈ L) {u : Fin m → ℝ}
    (hu : u ∈ specSub D x L) : P u ∈ specSub DA x L := by
  classical
  by_contra hnot
  obtain ⟨w, hw, rfl⟩ := exists_decomp_specSub D hu
  obtain ⟨v, hv, hsum⟩ := exists_decomp DA hxA (P (∑ r ∈ Finset.range (D.s x), w r))
  have hne : ((Finset.range (DA.s x)).filter
      (fun r => v r ≠ 0 ∧ DA.lam x r ∉ L)).Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    apply hnot
    rw [← hsum]
    refine sum_mem_specSub DA fun r hr => ⟨hv r hr, fun h0 => ?_⟩
    by_contra hL'
    have hmem : r ∈ (Finset.range (DA.s x)).filter (fun r => v r ≠ 0 ∧ DA.lam x r ∉ L) :=
      Finset.mem_filter.2 ⟨hr, h0, hL'⟩
    rw [h] at hmem
    exact Finset.notMem_empty _ hmem
  obtain ⟨rs, hrsB, hmax⟩ := Finset.exists_max_image _ (fun r => σ * DA.lam x r) hne
  obtain ⟨hrs, hvs, hLs⟩ := Finset.mem_filter.1 hrsB
  have hlt_other : ∀ r ∈ (Finset.range (DA.s x)).erase rs, v r ≠ 0 →
      σ * DA.lam x r < σ * DA.lam x rs := by
    intro r hr hvr
    obtain ⟨hrne, hr'⟩ := Finset.mem_erase.1 hr
    by_cases hLr : DA.lam x r ∈ L
    · by_contra h
      exact hLs (hL _ _ (not_lt.1 h) hLr)
    · have hle := hmax r (Finset.mem_filter.2 ⟨hr', hvr, hLr⟩)
      refine lt_of_le_of_ne hle fun heq => hrne ?_
      exact DA.lam_injOn hxA (Finset.mem_range.1 hr') (Finset.mem_range.1 hrs)
        (mul_left_cancel₀ hσ heq)
  have hlt_T : ∀ r ∈ Finset.range (D.s x), w r ≠ 0 → σ * D.lam x r < σ * DA.lam x rs := by
    intro r hr hwr
    by_contra h
    exact hLs (hL _ _ (not_lt.1 h) ((hw r hr).2 hwr))
  have hsplit : P (∑ r ∈ Finset.range (D.s x), w r) =
      v rs + ∑ r ∈ (Finset.range (DA.s x)).erase rs, v r := by
    rw [← hsum, Finset.add_sum_erase _ _ hrs]
  refine dom_false (Finset.range (D.s x)) ((Finset.range (DA.s x)).erase rs)
    (X := fun n => eucl (BA n *ᵥ P (∑ r ∈ Finset.range (D.s x), w r)))
    (Y := fun n => eucl (BT n *ᵥ ∑ r ∈ Finset.range (D.s x), w r))
    (x0 := fun n => eucl (BA n *ᵥ v rs)) (y := fun r n => eucl (BT n *ᵥ w r))
    (x := fun r n => eucl (BA n *ᵥ v r)) (cs := σ * DA.lam x rs) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro n
    rw [← hP]; exact hPn _
  · intro n
    rw [Matrix.mulVec_sum]; exact eucl_sum_le _ _
  · intro r hr
    by_cases h0 : w r = 0
    · left; intro n; simp [h0, eucl_zero']
    · exact Or.inr ⟨_, hlt_T r hr h0, hrT r (w r) (hw r hr).1 h0⟩
  · intro n
    have h1 : eucl (BA n *ᵥ v rs) ≤ eucl (BA n *ᵥ P (∑ r ∈ Finset.range (D.s x), w r)) +
        eucl (BA n *ᵥ ∑ r ∈ (Finset.range (DA.s x)).erase rs, v r) := by
      have e : BA n *ᵥ v rs = BA n *ᵥ P (∑ r ∈ Finset.range (D.s x), w r) +
          -(BA n *ᵥ ∑ r ∈ (Finset.range (DA.s x)).erase rs, v r) := by
        rw [hsplit, Matrix.mulVec_add]; abel
      rw [e]
      exact (eucl_add_le' _ _).trans (by rw [eucl_neg'])
    have h2 := eucl_sum_le ((Finset.range (DA.s x)).erase rs) (fun r => BA n *ᵥ v r)
    rw [← Matrix.mulVec_sum] at h2
    linarith
  · intro r hr
    by_cases h0 : v r = 0
    · left; intro n; simp [h0, eucl_zero']
    · exact Or.inr ⟨_, hlt_other r hr h0, hrA r (v r) (hv r (Finset.mem_of_mem_erase hr)) h0⟩
  · intro n; exact eucl_pos (hinjA n _ hvs)
  · exact hrA rs (v rs) (hv rs hrs) hvs

/-- **Kernel vectors.**  If the kernel of `P` is spanned by orthonormal vectors `z_j` with
`B_n z_j = e^{κ_j σ (n+1)} z_j`, a vector of `⊕_{λ ∈ L} W_D` in that span is a combination of the
`z_j` with `κ_j ∈ L` (`L` a lower set for the order `σ a ≤ σ b`). -/
theorem core_ker (D : METData ρ τ T) {x : Ω} {r' : ℕ}
    (BT : ℕ → Matrix (Fin m) (Fin m) ℝ) (σ : ℝ)
    (hrT : ∀ r, ∀ w ∈ D.W x r, w ≠ 0 → Tendsto (fun n : ℕ =>
      Real.log (eucl (BT n *ᵥ w)) / ((n : ℝ) + 1)) atTop (𝓝 (σ * D.lam x r)))
    (z : Fin r' → Fin m → ℝ) (hzo : ∀ i j, z i ⬝ᵥ z j = if i = j then 1 else 0)
    (κ : Fin r' → ℝ) (hz : ∀ n j, BT n *ᵥ z j = Real.exp (κ j * (σ * ((n : ℝ) + 1))) • z j)
    (L : Set ℝ) (hL : ∀ a b, σ * a ≤ σ * b → b ∈ L → a ∈ L) {u : Fin m → ℝ}
    (hu : u ∈ specSub D x L) (huz : u ∈ Submodule.span ℝ (Set.range z)) :
    u ∈ Submodule.span ℝ ((open Classical in
      (Finset.univ.filter fun j => κ j ∈ L).image z : Finset (Fin m → ℝ)) :
        Set (Fin m → ℝ)) := by
  classical
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 huz
  have hc0 : ∀ j, κ j ∉ L → c j = 0 := by
    intro j0 hj0
    by_contra hcj
    obtain ⟨w, hw, hwsum⟩ := exists_decomp_specSub D hu
    have hlt : ∀ r ∈ Finset.range (D.s x), w r ≠ 0 → σ * D.lam x r < σ * κ j0 := by
      intro r hr hwr
      by_contra h
      exact hj0 (hL _ _ (not_lt.1 h) ((hw r hr).2 hwr))
    have hdot : ∀ n : ℕ, z j0 ⬝ᵥ (BT n *ᵥ u) =
        c j0 * Real.exp (κ j0 * (σ * ((n : ℝ) + 1))) := by
      intro n
      rw [← hc, Matrix.mulVec_sum, dotProduct_sum]
      simp only [Matrix.mulVec_smul, hz, smul_smul, dotProduct_smul, hzo, smul_eq_mul,
        mul_ite, mul_one, mul_zero]
      rw [Finset.sum_ite_eq Finset.univ j0]
      simp
    have hz1 : eucl (z j0) = 1 := by rw [eucl, hzo]; simp
    refine dom_false (Finset.range (D.s x)) (∅ : Finset (Fin 1))
      (X := fun n => |c j0| * Real.exp (κ j0 * (σ * ((n : ℝ) + 1))))
      (Y := fun n => eucl (BT n *ᵥ u))
      (x0 := fun n => |c j0| * Real.exp (κ j0 * (σ * ((n : ℝ) + 1))))
      (y := fun r n => eucl (BT n *ᵥ w r)) (x := fun _ _ => 0) (cs := σ * κ j0)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · intro n
      have h1 := abs_dot_le_eucl (z j0) (BT n *ᵥ u)
      rw [hdot, hz1, one_mul, abs_mul, abs_of_pos (Real.exp_pos _)] at h1
      exact h1
    · intro n
      rw [← hwsum, Matrix.mulVec_sum]; exact eucl_sum_le _ _
    · intro r hr
      by_cases h0 : w r = 0
      · left; intro n; simp [h0, eucl_zero']
      · exact Or.inr ⟨_, hlt r hr h0, hrT r (w r) (hw r hr).1 h0⟩
    · intro n; simp
    · intro j hj; simp at hj
    · intro n; exact mul_pos (abs_pos.2 hcj) (Real.exp_pos _)
    · have e : ∀ n : ℕ, Real.log (|c j0| * Real.exp (κ j0 * (σ * ((n : ℝ) + 1)))) /
          ((n : ℝ) + 1) = Real.log |c j0| / ((n : ℝ) + 1) + σ * κ j0 := by
        intro n
        have hn : ((n : ℝ) + 1) ≠ 0 := by positivity
        rw [Real.log_mul (abs_pos.2 hcj).ne' (Real.exp_pos _).ne', Real.log_exp]
        field_simp
      have h0 : Tendsto (fun n : ℕ => Real.log |c j0| / ((n : ℝ) + 1)) atTop (𝓝 0) :=
        Tendsto.div_atTop tendsto_const_nhds
          (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
      have h1 := h0.add_const (σ * κ j0)
      rw [zero_add] at h1
      exact h1.congr fun n => (e n).symm
  rw [← hc]
  refine Submodule.sum_mem _ fun j _ => ?_
  by_cases hj : κ j ∈ L
  · refine Submodule.smul_mem _ _ (Submodule.subset_span ?_)
    exact Finset.mem_coe.2 (Finset.mem_image_of_mem z (Finset.mem_filter.2 ⟨Finset.mem_univ _, hj⟩))
  · rw [hc0 j hj, zero_smul]; exact Submodule.zero_mem _

open Classical in
/-- The number of indices `j` with `κ_j ∈ L`. -/
def kerCnt {r' : ℕ} (κ : Fin r' → ℝ) (L : Set ℝ) : ℕ := (Finset.univ.filter fun j => κ j ∈ L).card

lemma kerCnt_add_compl {r' : ℕ} (κ : Fin r' → ℝ) (L : Set ℝ) :
    kerCnt κ L + kerCnt κ Lᶜ = r' := by
  classical
  unfold kerCnt
  rw [Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib]
  refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_) (by simp : ∑ _j : Fin r', 1 = r')
  by_cases h : κ j ∈ L
  · simp [h]
  · simp [h]

lemma kerCnt_Iic {r' : ℕ} (κ : Fin r' → ℝ) (v : ℝ) :
    kerCnt κ (Set.Iic v) = kerCnt κ (Set.Iio v) + kerCnt κ {v} := by
  classical
  unfold kerCnt
  simp only [Finset.card_filter]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rcases lt_trichotomy (κ j) v with h | h | h
  · simp [h, h.le, h.ne]
  · simp [h]
  · simp [not_le.2 h, not_lt.2 h.le, h.ne']

/-- **Dimension count**: `dim ⊕_{λ ∈ L} W_D ≤ dim ⊕_{λ ∈ L} W_{DA} + #{j : κ_j ∈ L}` (rank-nullity
for `P` on `⊕_{λ ∈ L} W_D`, with `core_map` for the image and `core_ker` for the kernel). -/
theorem specCnt_le (D : METData ρ τ T) (DA : METData ρ τ A) {x : Ω} (hx : x ∈ D.Δ)
    (hxA : x ∈ DA.Δ) (P : (Fin m → ℝ) →ₗ[ℝ] (Fin d → ℝ)) (hPn : ∀ w, eucl (P w) ≤ eucl w)
    (BT : ℕ → Matrix (Fin m) (Fin m) ℝ) (BA : ℕ → Matrix (Fin d) (Fin d) ℝ)
    (hP : ∀ n w, P (BT n *ᵥ w) = BA n *ᵥ P w) (hinjA : ∀ n v, v ≠ 0 → BA n *ᵥ v ≠ 0)
    (σ : ℝ) (hσ : σ ≠ 0)
    (hrT : ∀ r, ∀ w ∈ D.W x r, w ≠ 0 → Tendsto (fun n : ℕ =>
      Real.log (eucl (BT n *ᵥ w)) / ((n : ℝ) + 1)) atTop (𝓝 (σ * D.lam x r)))
    (hrA : ∀ r, ∀ w ∈ DA.W x r, w ≠ 0 → Tendsto (fun n : ℕ =>
      Real.log (eucl (BA n *ᵥ w)) / ((n : ℝ) + 1)) atTop (𝓝 (σ * DA.lam x r)))
    {r' : ℕ} (z : Fin r' → Fin m → ℝ) (hzo : ∀ i j, z i ⬝ᵥ z j = if i = j then 1 else 0)
    (hker : ∀ w, P w = 0 → w ∈ Submodule.span ℝ (Set.range z)) (κ : Fin r' → ℝ)
    (hz : ∀ n j, BT n *ᵥ z j = Real.exp (κ j * (σ * ((n : ℝ) + 1))) • z j)
    (L : Set ℝ) (hL : ∀ a b, σ * a ≤ σ * b → b ∈ L → a ∈ L) :
    specCnt D x L ≤ specCnt DA x L + kerCnt κ L := by
  classical
  rw [← finrank_specSub D hx, ← finrank_specSub DA hxA]
  unfold kerCnt
  let f : specSub D x L →ₗ[ℝ] (Fin d → ℝ) := P.domRestrict (specSub D x L)
  have h1 := LinearMap.finrank_range_add_finrank_ker f
  have h2 : Module.finrank ℝ (LinearMap.range f) ≤ Module.finrank ℝ (specSub DA x L) := by
    refine Submodule.finrank_mono ?_
    rintro _ ⟨u, rfl⟩
    exact core_map D DA hxA P hPn BT BA hP hinjA σ hσ hrT hrA L hL u.2
  have h3 : Module.finrank ℝ (LinearMap.ker f) ≤
      (Finset.univ.filter fun j => κ j ∈ L).card := by
    rw [(Submodule.equivMapOfInjective (specSub D x L).subtype
      (specSub D x L).injective_subtype (LinearMap.ker f)).finrank_eq]
    refine (Submodule.finrank_mono ?_).trans
      ((finrank_span_finset_le_card ((Finset.univ.filter fun j => κ j ∈ L).image z)).trans
        Finset.card_image_le)
    rintro _ ⟨u, hu, rfl⟩
    exact core_ker D BT σ hrT z hzo κ hz L hL u.2 (hker _ (LinearMap.mem_ker.1 hu))
  omega

private lemma sum_eq_sum_mult {ι : Type*} (I : Finset ι) (S : Finset ℝ) (lam : ι → ℝ)
    (dim : ι → ℕ) (φ : ℝ → ℝ) (hS : ∀ i ∈ I, lam i ∈ S) :
    ∑ i ∈ I, (dim i : ℝ) * φ (lam i) =
      ∑ v ∈ S, φ v * ((∑ i ∈ I, if lam i = v then dim i else 0 : ℕ) : ℝ) := by
  classical
  simp only [Nat.cast_sum, Nat.cast_ite, Nat.cast_zero, Finset.mul_sum, mul_ite, mul_zero]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.sum_ite_eq]
  simp only [hS i hi, ite_true]
  ring

/-- **The spectrum of an intertwined pair of cocycles.**  Let `T` (on `ℝ^m`) and `A` (on `ℝ^d`)
be invertible cocycles over `τ` with Oseledets data `D`, `DA`, regular at `x`, and `P : ℝ^m → ℝ^d`
a norm-nonincreasing linear map with `P T(y) = A(y) P`, whose kernel is spanned by orthonormal
vectors `z_1, …, z_{r'}` with `T(y) z_j = e^{κ_j} z_j` (`m = d + r'`).  Then the Lyapunov
spectrum of `T` at `x`, with multiplicities, is that of `A` together with the `κ_j`: for every
`φ`, `∑ dim W_D^{(i)} φ(λ_D^{(i)}) = ∑ dim W_{DA}^{(i)} φ(λ_{DA}^{(i)}) + ∑ φ(κ_j)`.

Proof: for a lower set `L` of exponents, `P` maps `⊕_{λ ∈ L} W_D` into `⊕_{λ ∈ L} W_{DA}`
(forward rates, `core_map` with `σ = 1`) with kernel in `span{z_j : κ_j ∈ L}` (`core_ker`); for an
upper set the same holds with backward rates (`σ = -1`).  Rank-nullity gives `≤` for `L` and for
its complement; the totals agree, so equality holds; taking `L = (-∞, v]` and `(-∞, v)` gives the
multiplicities. -/
theorem block_spectrum (D : METData ρ τ T) (DA : METData ρ τ A) {x : Ω} (hx : x ∈ D.Δ)
    (hxA : x ∈ DA.Δ) (hdetT : ∀ y, IsUnit (T y).det) (hdetA : ∀ y, IsUnit (A y).det)
    (P : (Fin m → ℝ) →ₗ[ℝ] (Fin d → ℝ)) (hPn : ∀ w, eucl (P w) ≤ eucl w)
    (hP1 : ∀ y w, P (T y *ᵥ w) = A y *ᵥ P w) {r' : ℕ} (z : Fin r' → Fin m → ℝ)
    (hzo : ∀ i j, z i ⬝ᵥ z j = if i = j then 1 else 0)
    (hker : ∀ w, P w = 0 → w ∈ Submodule.span ℝ (Set.range z)) (κ : Fin r' → ℝ)
    (hz1 : ∀ y j, T y *ᵥ z j = Real.exp (κ j) • z j) (hdim : m = d + r') (φ : ℝ → ℝ) :
    ∑ i ∈ Finset.range (D.s x), (Module.finrank ℝ (D.W x i) : ℝ) * φ (D.lam x i) =
      ∑ i ∈ Finset.range (DA.s x), (Module.finrank ℝ (DA.W x i) : ℝ) * φ (DA.lam x i) +
        ∑ j, φ (κ j) := by
  classical
  have hPZ := iterZ_intertwine P τ.toEquiv hP1 hdetT hdetA
  have hinjZ : ∀ (k : ℤ) v, v ≠ 0 → iterZ τ.toEquiv A k x *ᵥ v ≠ 0 := fun k v hv =>
    mulVec_ne_zero_of_isUnit (isUnit_det_iterZ τ.toEquiv hdetA k x) hv
  have hzZ : ∀ (k : ℤ) j, iterZ τ.toEquiv T k x *ᵥ z j = Real.exp (κ j * k) • z j :=
    fun k j => iterZ_eigen τ.toEquiv hdetT (fun y => hz1 y j) k x
  have hcnt : ∀ L : Set ℝ, (∀ a b, a ≤ b → b ∈ L → a ∈ L) →
      specCnt D x L = specCnt DA x L + kerCnt κ L := by
    intro L hL
    have hf := specCnt_le D DA hx hxA P hPn
      (fun n => iterZ τ.toEquiv T ((n : ℤ) + 1) x) (fun n => iterZ τ.toEquiv A ((n : ℤ) + 1) x)
      (fun n w => hPZ _ x w) (fun n v hv => hinjZ _ v hv) 1 one_ne_zero
      (fun r w hw hw0 => by simpa only [one_mul] using D.rate_succ hx hw hw0)
      (fun r w hw hw0 => by simpa only [one_mul] using DA.rate_succ hxA hw hw0)
      z hzo hker κ (fun n j => by rw [hzZ]; congr 2; push_cast; ring) L
      (fun a b hab hb => hL a b (by linarith) hb)
    have hb := specCnt_le D DA hx hxA P hPn
      (fun n => iterZ τ.toEquiv T (-((n : ℤ) + 1)) x)
      (fun n => iterZ τ.toEquiv A (-((n : ℤ) + 1)) x)
      (fun n w => hPZ _ x w) (fun n v hv => hinjZ _ v hv) (-1) (by norm_num)
      (fun r w hw hw0 => by simpa only [neg_one_mul] using D.rate_neg_succ hx hw hw0)
      (fun r w hw hw0 => by simpa only [neg_one_mul] using DA.rate_neg_succ hxA hw hw0)
      z hzo hker κ (fun n j => by rw [hzZ]; congr 2; push_cast; ring) Lᶜ
      (fun a b hab hb ha => hb (hL b a (by linarith) ha))
    have hcT := specCnt_add_compl D hx L
    have hcA := specCnt_add_compl DA hxA L
    have hcK := kerCnt_add_compl κ L
    omega
  have hmult : ∀ v : ℝ, specMult D x v = specMult DA x v + kerCnt κ {v} := by
    intro v
    have h1 := hcnt (Set.Iic v) (fun a b hab hb => le_trans hab hb)
    have h2 := hcnt (Set.Iio v) (fun a b hab hb => lt_of_le_of_lt hab hb)
    rw [specCnt_Iic, specCnt_Iic DA, kerCnt_Iic] at h1
    omega
  set S : Finset ℝ := (Finset.range (D.s x)).image (D.lam x) ∪
    (Finset.range (DA.s x)).image (DA.lam x) ∪ Finset.univ.image κ with hSdef
  have hS1 : ∀ i ∈ Finset.range (D.s x), D.lam x i ∈ S := fun i hi => by
    rw [hSdef]; simp only [Finset.mem_union, Finset.mem_image]; exact Or.inl (Or.inl ⟨i, hi, rfl⟩)
  have hS2 : ∀ i ∈ Finset.range (DA.s x), DA.lam x i ∈ S := fun i hi => by
    rw [hSdef]; simp only [Finset.mem_union, Finset.mem_image]; exact Or.inl (Or.inr ⟨i, hi, rfl⟩)
  have hS3 : ∀ j ∈ (Finset.univ : Finset (Fin r')), κ j ∈ S := fun j _ => by
    rw [hSdef]; simp only [Finset.mem_union, Finset.mem_image]
    exact Or.inr ⟨j, Finset.mem_univ _, rfl⟩
  rw [sum_eq_sum_mult _ S _ _ φ hS1, sum_eq_sum_mult _ S _ _ φ hS2]
  have hK : ∑ j, φ (κ j) = ∑ v ∈ S, φ v * (kerCnt κ {v} : ℝ) := by
    have h := sum_eq_sum_mult Finset.univ S κ (fun _ => 1) φ hS3
    simp only [Nat.cast_one, one_mul] at h
    rw [h]
    refine Finset.sum_congr rfl fun v _ => ?_
    unfold kerCnt
    rw [Finset.card_filter]
    simp
  rw [hK, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun v _ => ?_
  have := hmult v
  unfold specMult at this
  rw [this]
  push_cast
  ring

end Spec
end SpecBridge

end Ruelle79

namespace RationalBilliards

open Dynamics Moduli Ruelle79
open scoped MatrixGroups Manifold

namespace KZ

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A]

private lemma tendsto_div_of_bounded' {f t : ℕ → ℝ} {B : ℝ} (hf : ∀ᶠ k in atTop, |f k| ≤ B)
    (ht : Tendsto t atTop atTop) : Tendsto (fun k => f k / t k) atTop (𝓝 0) := by
  have h0 : Tendsto (fun k => B / t k) atTop (𝓝 0) := tendsto_const_nhds.div_atTop ht
  refine squeeze_zero_norm' ?_ h0
  filter_upwards [hf, ht.eventually_gt_atTop 0] with k hk htk
  rw [Real.norm_eq_abs, abs_div, abs_of_pos htk]
  exact div_le_div_of_nonneg_right hk htk.le

/-- Two nonnegative quantities comparable up to `Cc` have logarithms within `|log Cc|`. -/
private lemma abs_log_sub_le' {a b Cc : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h1 : b ≤ Cc * a)
    (h2 : a ≤ Cc * b) : |Real.log b - Real.log a| ≤ |Real.log Cc| := by
  rcases ha.lt_or_eq with ha | ha
  · rcases hb.lt_or_eq with hb | hb
    · have hC : 0 < Cc := by
        by_contra hC; push Not at hC; nlinarith
      have l1 : Real.log b ≤ Real.log Cc + Real.log a := by
        rw [← Real.log_mul hC.ne' ha.ne']; exact Real.log_le_log hb h1
      have l2 : Real.log a ≤ Real.log Cc + Real.log b := by
        rw [← Real.log_mul hC.ne' hb.ne']; exact Real.log_le_log ha h2
      rw [abs_le]
      constructor <;> linarith [le_abs_self (Real.log Cc), neg_abs_le (Real.log Cc)]
    · rw [← hb] at h2; simp at h2; linarith
  · rw [← ha] at h1; simp at h1
    have : b = 0 := le_antisymm h1 hb
    rw [this, ← ha]; simp

/-- **The chart spectrum is the Oseledets spectrum of the Hodge frame cocycle**, almost
everywhere: for every Oseledets data `D` of the frame cocycle `H.T` of `HodgeFrames` over `a_1`,
at almost every `x` the exponents `λ_x^{(r)}` of `D` are exactly the exponents `χ_i` of the
chart formulation `Sp` (`KZ.Spectrum`), with `dim W_x^{(r)} = k_i`.  This is the argument of
`KZ.symm_of_met` (Poincaré recurrence turns chart exponents into forward rates of `H.T`, and
`METData.match_filtration` identifies the filtrations), run at almost every point. -/
theorem match_ae {μ : Measure (unitAreaLocus A)}
    (hμ : IsAffineInvariantMeasure (abelianPeriodDim g m) A μ)
    (Sp : Spectrum (g := g) (m := m) (κ := κ) A μ) (H : HodgeFrames A μ Sp)
    (D : METData μ (MeasurableEquiv.smul (SL2.aSL 1) : unitAreaLocus A ≃ᵐ unitAreaLocus A) H.T) :
    ∀ᵐ x ∂μ, (∀ i : Fin Sp.p, ∃ r < D.s x, D.lam x r = Sp.χ i ∧
      Module.finrank ℝ (D.W x r) = Sp.k i) ∧ ∀ r < D.s x, ∃ i : Fin Sp.p, Sp.χ i = D.lam x r := by
  classical
  have hprob : IsProbabilityMeasure μ := hμ.2.1
  let τ : unitAreaLocus A ≃ᵐ unitAreaLocus A := MeasurableEquiv.smul (SL2.aSL 1)
  have hτfun : (⇑τ : unitAreaLocus A → unitAreaLocus A) = fun y => SL2.aSL 1 • y := rfl
  have hτ : MeasurePreserving τ μ μ :=
    ⟨τ.measurable, Thm18.hinvR_of_affine (g := g) (κ := κ) μ hμ _⟩
  have hrec := ae_frequently_mem_nhds hτ
  have hΔ : ∀ᵐ x ∂μ, x ∈ D.Δ := by rw [ae_iff]; exact D.null_compl
  filter_upwards [hΔ, Sp.filtration, H.chart, hrec] with x hxΔ hfil hch hrx
  set e := chartAt (PeriodSpace (abelianPeriodDim g m)) (x : X) with he_def
  have he : e ∈ atlas (PeriodSpace (abelianPeriodDim g m)) X := chart_mem_atlas _ _
  have hxe : (x : X) ∈ e.source := mem_chart_source _ _
  obtain ⟨-, hE0, hElast, hEmono, hEdim, hErate⟩ := hfil e he hxe
  obtain ⟨π, U, Cc, hU, hxU, hπV, hπK, hcmp⟩ := hch e he hxe
  -- a return-time sequence
  obtain ⟨B, hB⟩ := (𝓝 x).exists_antitone_basis
  have hret : ∀ k : ℕ, ∃ n, k ≤ n ∧ τ^[n] x ∈ B k := fun k =>
    Filter.frequently_atTop.1 (hrx (B k) (hB.mem k)) k
  choose nseq hnge hnmem using hret
  have htend : Tendsto (fun k => τ^[nseq k] x) atTop (𝓝 x) := hB.tendsto hnmem
  have hnat : Tendsto nseq atTop atTop := tendsto_atTop_mono hnge tendsto_id
  have htR : Tendsto (fun k => (nseq k : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hnat
  have htendX : Tendsto (fun k => SL2.aSL (nseq k : ℝ) • (x : X)) atTop (𝓝 (x : X)) := by
    have h := (continuous_subtypeVal.tendsto x).comp htend
    refine h.congr fun k => ?_
    simp only [Function.comp_apply, hτfun, iterate_aSL_one, coe_smul]
  have hevU : ∀ᶠ k in atTop, SL2.aSL (nseq k : ℝ) • (x : X) ∈ U :=
    htendX.eventually (hU.mem_nhds hxU)
  let Mk : ℕ → Matrix (Fin (abelianPeriodDim g m)) (Fin (abelianPeriodDim g m)) ℝ := fun k =>
    if h : SL2.aSL (nseq k : ℝ) • (x : X) ∈ U then Classical.choose ((hcmp _ h).1) else 0
  have hMk : ∀ᶠ k in atTop, SL2.aSL (nseq k : ℝ) • (x : X) ∈ U ∧
      IsCocycleMatrix e e (SL2.aSL (nseq k : ℝ)) (x : X) (Mk k) := by
    filter_upwards [hevU] with k hk
    refine ⟨hk, ?_⟩
    simp only [Mk, hk, ↓reduceDIte]
    exact Classical.choose_spec ((hcmp _ hk).1)
  -- the chart exponents are forward rates of the frame cocycle
  have hrate_of : ∀ (v : Fin (abelianPeriodDim g m) → ℝ) (χ' : ℝ), v ∈ Sp.V x e → π v ≠ 0 →
      HasForwardExponent A e (x : X) v χ' → HasRate τ H.T x (π v) χ' := by
    intro v χ' hv hπv hfe
    obtain ⟨r0, -, -, -, hr0⟩ := D.exists_rate hxΔ hπv
    have h1 := hfe (fun k => (nseq k : ℝ)) Mk htR htendX (hMk.mono fun k hk => hk.2)
    have hsub : Tendsto (fun k => Real.log (eucl (iter τ H.T (nseq k) x *ᵥ π v)) /
        (nseq k : ℝ)) atTop (𝓝 (D.lam x r0)) := hr0.comp hnat
    have hdiff : Tendsto (fun k => (Real.log (eucl (iter τ H.T (nseq k) x *ᵥ π v)) -
        Real.log (Metric.infDist ((Mk k).mulVec v) (relDirections A e (x : X) : Set _))) /
        (nseq k : ℝ)) atTop (𝓝 0) := by
      refine tendsto_div_of_bounded' (B := |Real.log Cc|) ?_ htR
      filter_upwards [hMk] with k hk
      obtain ⟨c1, c2⟩ := (hcmp (nseq k) hk.1).2 (Mk k) hk.2 v hv hπv
      exact abs_log_sub_le' Metric.infDist_nonneg (eucl_nonneg _) c1 c2
    have h2 := h1.add hdiff
    simp only [add_zero] at h2
    have h3 : χ' = D.lam x r0 := by
      refine tendsto_nhds_unique (h2.congr fun k => ?_) hsub
      rw [← add_div]; ring_nf
    rw [h3]; exact hr0
  -- `ℕ`-indexed filtration
  set p := Sp.p
  let Ee : ℕ → Submodule ℝ (Fin (abelianPeriodDim g m) → ℝ) := fun j =>
    if h : j ≤ p then Sp.E x e ⟨j, Nat.lt_succ_of_le h⟩ else Sp.V x e
  let ψ : ℕ → ℝ := fun j => if h : j < p then Sp.χ (Fin.rev ⟨j, h⟩) else 0
  let kk : ℕ → ℕ := fun j => if h : j < p then Sp.k (Fin.rev ⟨j, h⟩) else 1
  have hEe : ∀ j (h : j ≤ p), Ee j = Sp.E x e ⟨j, Nat.lt_succ_of_le h⟩ := fun j h => by
    simp only [Ee, h, ↓reduceDIte]
  have hψ' : ∀ j (h : j < p), ψ j = Sp.χ (Fin.rev ⟨j, h⟩) := fun j h => by
    simp only [ψ, h, ↓reduceDIte]
  have hkk' : ∀ j (h : j < p), kk j = Sp.k (Fin.rev ⟨j, h⟩) := fun j h => by
    simp only [kk, h, ↓reduceDIte]
  set K := Sp.V x e ⊓ relDirections A e (x : X)
  have hπK' : ∀ v ∈ Sp.V x e, π v = 0 ↔ v ∈ K := fun v hv =>
    ⟨fun h => ⟨hv, (hπK v hv).1 h⟩, fun h => (hπK v hv).2 h.2⟩
  have h0 : Ee 0 = K := by rw [hEe 0 (Nat.zero_le _)]; exact hE0
  have hp : Ee p = Sp.V x e := by rw [hEe p le_rfl]; exact hElast
  have hmono : ∀ a b, a ≤ b → b ≤ p → Ee a ≤ Ee b := fun a b hab hb => by
    rw [hEe a (hab.trans hb), hEe b hb]; exact hEmono (Fin.mk_le_mk.2 hab)
  have hEV : ∀ j ≤ p, Ee j ≤ Sp.V x e := fun j hj => hp ▸ hmono j p hj le_rfl
  have hdim : ∀ j < p, Module.finrank ℝ (Ee (j + 1)) = Module.finrank ℝ (Ee j) + kk j :=
    fun j hj => by
      rw [hEe (j + 1) hj, hEe j hj.le, hkk' j hj]
      exact hEdim ⟨j, hj⟩
  have hkkpos : ∀ j < p, 1 ≤ kk j := fun j hj => by rw [hkk' j hj]; exact Sp.k_pos _
  have hψmono : ∀ a b, a < b → b < p → ψ a < ψ b := fun a b hab hb => by
    rw [hψ' a (hab.trans hb), hψ' b hb]
    exact Sp.χ_anti (Fin.rev_lt_rev.2 (Fin.mk_lt_mk.2 hab))
  have hrate : ∀ j < p, ∀ v ∈ Ee (j + 1), v ∉ Ee j → HasRate τ H.T x (π v) (ψ j) := by
    intro j hj v hv1 hv0
    have hv : v ∈ Sp.V x e := hEV (j + 1) hj hv1
    have hπv : π v ≠ 0 := fun h => hv0 (hmono 0 j (Nat.zero_le _) hj.le (h0 ▸ (hπK' v hv).1 h))
    rw [hψ' j hj]
    refine hrate_of v _ hv hπv (hErate ⟨j, hj⟩ v ?_ ?_)
    · rw [hEe (j + 1) hj] at hv1; exact hv1
    · rw [hEe j hj.le] at hv0; exact hv0
  obtain ⟨hmatch1, hmatch2⟩ := D.match_filtration hxΔ (Sp.V x e) K π hπV hπK' inf_le_left p Ee ψ
    kk h0 hp hmono hdim hkkpos hψmono hrate
  refine ⟨fun i => ?_, fun r hr => ?_⟩
  · obtain ⟨r, hr, hlr, hkr⟩ := hmatch1 (Fin.rev i) (Fin.rev i).2
    refine ⟨r, hr, ?_, ?_⟩
    · rw [hlr, hψ' _ (Fin.rev i).2]; simp only [Fin.eta, Fin.rev_rev]
    · rw [hkr, hkk' _ (Fin.rev i).2]; simp only [Fin.eta, Fin.rev_rev]
  · obtain ⟨j, hj, hψj⟩ := hmatch2 r hr
    exact ⟨Fin.rev ⟨j, hj⟩, by rw [← hψj, hψ' j hj]⟩

end KZ

end RationalBilliards

namespace RationalBilliards

namespace Thm18

open Dynamics Moduli Ruelle79 Ruelle79.SpecBridge AssemblyLambda
open scoped MatrixGroups

/-! ### The cocycle on `𝒱_a` in the frame `(πx, πy, Ψ_B)` -/

section BlockDiag

variable {Ω : Type*} {n d : ℕ} (e : Fin 2 ⊕ Fin d ≃ Fin n)

private lemma mulVec_reindex (M : Matrix (Fin 2 ⊕ Fin d) (Fin 2 ⊕ Fin d) ℝ) (w : Fin n → ℝ)
    (s : Fin 2 ⊕ Fin d) : (Matrix.reindex e e M *ᵥ w) (e s) = (M *ᵥ (w ∘ e)) s := by
  rw [Matrix.reindex_apply, Matrix.submatrix_mulVec_equiv, Equiv.symm_symm]
  simp

/-- the projection of `𝒱_a = taut ⊕ B` onto `B` in the frame indexed by `e` -/
def projB : (Fin n → ℝ) →ₗ[ℝ] (Fin d → ℝ) := LinearMap.funLeft ℝ ℝ (e ∘ Sum.inr)

/-- the frame vectors of the tautological plane -/
def tautVec (j : Fin 2) : Fin n → ℝ := Pi.single (e (Sum.inl j)) 1

private lemma tautVec_comp (j : Fin 2) : tautVec e j ∘ e = Pi.single (Sum.inl j) 1 := by
  ext s
  simp only [tautVec, Function.comp_apply, Pi.single_apply, e.injective.eq_iff]

lemma projB_mulVec (D2 : Matrix (Fin 2) (Fin 2) ℝ) (B : Matrix (Fin d) (Fin d) ℝ)
    (w : Fin n → ℝ) :
    projB e (Matrix.reindex e e (Matrix.fromBlocks D2 0 0 B) *ᵥ w) = B *ᵥ projB e w := by
  ext i
  change (Matrix.reindex e e (Matrix.fromBlocks D2 0 0 B) *ᵥ w) (e (Sum.inr i)) = _
  rw [mulVec_reindex, Matrix.fromBlocks_mulVec]
  simp [projB, LinearMap.funLeft]
  rfl

lemma tautVec_mulVec (c : Fin 2 → ℝ) (B : Matrix (Fin d) (Fin d) ℝ) (j : Fin 2) :
    Matrix.reindex e e (Matrix.fromBlocks (Matrix.diagonal c) 0 0 B) *ᵥ tautVec e j =
      c j • tautVec e j := by
  ext k
  obtain ⟨s, rfl⟩ := e.surjective k
  rw [mulVec_reindex, tautVec_comp, Matrix.mulVec_single_one]
  rcases s with a | b
  · simp only [Pi.smul_apply, smul_eq_mul, tautVec, Pi.single_apply, e.injective.eq_iff,
      Sum.inl.injEq, Matrix.col_apply, Matrix.fromBlocks_apply₁₁,
      Matrix.diagonal_apply]
    by_cases h : a = j
    · subst h; simp
    · simp [h]
  · simp [tautVec, e.injective.eq_iff]

lemma tautVec_dot (i j : Fin 2) : tautVec e i ⬝ᵥ tautVec e j = if i = j then 1 else 0 := by
  rw [tautVec, tautVec, single_dotProduct]
  simp [Pi.single_apply, e.injective.eq_iff]

lemma mem_span_tautVec (w : Fin n → ℝ) (hw : projB e w = 0) :
    w ∈ Submodule.span ℝ (Set.range (tautVec e)) := by
  have e1 : w = ∑ s, w (e s) • Pi.single (e s) (1 : ℝ) := by
    ext k
    obtain ⟨t, rfl⟩ := e.surjective k
    simp [Finset.sum_apply, Pi.single_apply, e.injective.eq_iff]
  rw [e1, Fintype.sum_sum_type]
  refine Submodule.add_mem _ (Submodule.sum_mem _ fun j _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)) (Submodule.sum_mem _ fun b _ => ?_)
  have : w (e (Sum.inr b)) = 0 := congrFun hw b
  rw [this, zero_smul]; exact Submodule.zero_mem _

lemma eucl_projB_le (w : Fin n → ℝ) : eucl (projB e w) ≤ eucl w := by
  refine Real.sqrt_le_sqrt ?_
  have h : w ⬝ᵥ w = ∑ s, w (e s) * w (e s) :=
    (Equiv.sum_comp e fun k => w k * w k).symm
  rw [h, Fintype.sum_sum_type]
  have : 0 ≤ ∑ a : Fin 2, w (e (Sum.inl a)) * w (e (Sum.inl a)) :=
    Finset.sum_nonneg fun a _ => mul_self_nonneg _
  simp only [dotProduct, projB, LinearMap.funLeft_apply, Function.comp_apply]
  linarith

end BlockDiag

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)}

lemma psum_eq_succ {p : ℕ} (χ : Fin p → ℝ) (l : ℕ) :
    psum χ (l + 1) = (if h : 0 < p then χ ⟨0, h⟩ else 0) +
      ∑ i ∈ Finset.range l, if h : i + 1 < p then χ ⟨i + 1, h⟩ else 0 := by
  induction l with
  | zero =>
    rw [psum_succ]
    have : psum χ 0 = 0 := by unfold psum; simp
    simp [this]
  | succ l ih =>
    rw [psum_succ, ih, Finset.sum_range_succ]
    ring

/-- **The spectrum on `B` from the chart spectrum on `𝒱_a`** (`BSpectrum`, tex 785–795). Here the
hypotheses are
* `hMET`, the multiplicative ergodic theorem as a statement;
* `Sp` with `hk`, `htop`, `hsymm`: the chart spectrum on `𝒱_a` (`KZ.Spectrum`), simple, with
  largest exponent `1`, symmetric. This is Theorem 1.11: **simplicity is a hypothesis here, not a
  result**;
* `hΛ` (D): `Λ_l = λ_1 + ⋯ + λ_l`;
* `H`, `htie`: the cocycle on `𝒱_a` in the Hodge-orthonormal frame `(πx, πy, Ψ_B)` is
  `diag(e^{-1}, e) ⊕ A_B(a_1, ·)` (tex 763, 800–807). Proof: at almost every `x` the Oseledets
  spectrum of `H.T` is the chart spectrum (`KZ.match_ae`), and it is the spectrum of `A_B` together
  with `±1` (`SpecBridge.block_spectrum`). -/
theorem bSpectrum_of_chartSpectrum (hMET : METStatement)
    (hμ : IsAffineInvariantMeasure (abelianPeriodDim g m) A μ) (G : Cover (g := g) (κ := κ) μ)
    (Sp : KZ.Spectrum (g := g) (m := m) (κ := κ) A μ) (hk : ∀ i, Sp.k i = 1)
    (htop : ∃ h : 0 < Sp.p, Sp.χ ⟨0, h⟩ = 1) (hsymm : ∀ i, Sp.χ (Fin.rev i) = -Sp.χ i)
    (Λ : ℕ → ℝ) (hΛ : ∀ l, Λ l = psum Sp.χ (l + 1) - 1)
    (H : KZ.HodgeFrames A μ Sp) (e : Fin 2 ⊕ Fin (G.V.N - 2) ≃ Fin H.n)
    (htie : ∀ y, H.T y = Matrix.reindex e e (Matrix.fromBlocks
      (Matrix.diagonal ![Real.exp (-1), Real.exp 1]) 0 0 (G.balCocycle (SL2.aSL 1) y))) :
    BSpectrum G Λ := by
  classical
  have hprob : IsProbabilityMeasure μ := hμ.2.1
  set τ : unitAreaLocus A ≃ᵐ unitAreaLocus A := MeasurableEquiv.smul (SL2.aSL 1) with hτdef
  have hτ : MeasurePreserving τ μ μ :=
    ⟨τ.measurable, Thm18.hinvR_of_affine (g := g) (κ := κ) μ hμ _⟩
  obtain ⟨DT⟩ := hMET (unitAreaLocus A) μ τ hτ H.n H.T H.measurable_T H.det_T
    (integrable_logPlusNorm H.measurable_T H.bound)
    (integrable_logPlusNorm (measurable_inv_comp H.measurable_T) H.bound_inv)
  have hΔT : ∀ᵐ x ∂μ, x ∈ DT.Δ := by rw [ae_iff]; exact DT.null_compl
  have hmatch := KZ.match_ae hμ Sp H DT
  -- Theorem 1.11 and the shape of the chart spectrum
  have hk1 : ∀ i, Sp.k i = 1 := hk
  obtain ⟨hp0, htop1⟩ := htop
  have hχinj := Sp.χ_anti.injective
  have hlast : Sp.χ (Fin.rev ⟨0, hp0⟩) = -1 := by rw [hsymm, htop1]
  have hp2 : 2 ≤ Sp.p := by
    by_contra h
    have e0 : Fin.rev (⟨0, hp0⟩ : Fin Sp.p) = ⟨0, hp0⟩ := Fin.ext (by simp; omega)
    rw [e0, htop1] at hlast
    norm_num at hlast
  -- the cocycle on `B` and the block structure of `H.T`
  have hdetA : ∀ y, IsUnit (G.balCocycle (SL2.aSL 1) y).det := fun y =>
    isUnit_det_of_symp' G.V.Jb_orth (G.balCocycle_symp _ y)
  have hP1 : ∀ y w, projB e (H.T y *ᵥ w) = G.balCocycle (SL2.aSL 1) y *ᵥ projB e w :=
    fun y w => by rw [htie]; exact projB_mulVec e _ _ w
  have hz1 : ∀ y j, H.T y *ᵥ tautVec e j = Real.exp (![-1, 1] j) • tautVec e j := by
    intro y j
    rw [htie, tautVec_mulVec]
    fin_cases j <;> simp
  have hdimn : H.n = (G.V.N - 2) + 2 := by
    have := Fintype.card_congr e
    simp only [Fintype.card_sum, Fintype.card_fin] at this
    omega
  have key : ∀ DB : METData μ τ (G.balCocycle (SL2.aSL 1)), ∀ x, x ∈ DT.Δ → x ∈ DB.Δ →
      ((∀ i : Fin Sp.p, ∃ r < DT.s x, DT.lam x r = Sp.χ i ∧
        Module.finrank ℝ (DT.W x r) = Sp.k i) ∧
        ∀ r < DT.s x, ∃ i : Fin Sp.p, Sp.χ i = DT.lam x r) →
      DB.s x = (G.V.N - 2) ∧ ∀ l (hl : l ≤ (G.V.N - 2)), ∑ i : Fin l,
        DB.lam x (Fin.rev (Fin.castLE hl i)) = Λ l := by
    intro DB x hxT hxB ⟨hm1, hm2⟩
    have hblk := fun φ => block_spectrum DT DB hxT hxB H.det_T hdetA (projB e)
      (eucl_projB_le e) hP1 (tautVec e) (tautVec_dot e) (mem_span_tautVec e) ![-1, 1] hz1
      hdimn φ
    -- the spectrum of `H.T` at `x` is the chart spectrum, with multiplicities one
    choose rT hrT hlT hkT using hm1
    have hTsum : ∀ φ : ℝ → ℝ, ∑ r ∈ Finset.range (DT.s x),
        (Module.finrank ℝ (DT.W x r) : ℝ) * φ (DT.lam x r) = ∑ i, φ (Sp.χ i) := by
      intro φ
      symm
      refine Finset.sum_bij (fun i _ => rT i) (fun i _ => Finset.mem_range.2 (hrT i))
        (fun i _ j _ hij => hχinj (by rw [← hlT i, ← hlT j, hij])) (fun r hr => ?_)
        (fun i _ => by rw [hkT, hk1, hlT]; simp)
      obtain ⟨i, hi⟩ := hm2 r (Finset.mem_range.1 hr)
      exact ⟨i, Finset.mem_univ _, DT.lam_injOn hxT (hrT i) (Finset.mem_range.1 hr)
        (by rw [hlT, hi])⟩
    have hB : ∀ φ : ℝ → ℝ, ∑ r ∈ Finset.range (DB.s x),
        (Module.finrank ℝ (DB.W x r) : ℝ) * φ (DB.lam x r) =
          ∑ i, φ (Sp.χ i) - φ (-1) - φ 1 := by
      intro φ
      have h := hblk φ
      rw [hTsum, Fin.sum_univ_two] at h
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h
      linarith
    -- the exponents on `B` are simple and are the `χ_i`, `0 < i < p - 1`
    have hone : ∀ c : ℝ, (∑ i, (if Sp.χ i = c then (1 : ℝ) else 0)) =
        if ∃ i, Sp.χ i = c then 1 else 0 := by
      intro c
      by_cases hex : ∃ i, Sp.χ i = c
      · obtain ⟨i0, hi0⟩ := hex
        rw [ite_eq_left ⟨i0, hi0⟩, Finset.sum_eq_single i0]
        · simp [hi0]
        · intro j _ hj
          have : Sp.χ j ≠ c := fun h => hj (hχinj (h.trans hi0.symm))
          simp [this]
        · simp
      · rw [ite_eq_right hex]
        refine Finset.sum_eq_zero fun i _ => ?_
        have : Sp.χ i ≠ c := fun h => hex ⟨i, h⟩
        simp [this]
    have hBr : ∀ r < DB.s x, Module.finrank ℝ (DB.W x r) = 1 ∧
        ∃ i : Fin Sp.p, Sp.χ i = DB.lam x r ∧ Sp.χ i ≠ 1 ∧
          Sp.χ i ≠ -1 := by
      intro r hr
      have h := hB fun v => if v = DB.lam x r then 1 else 0
      rw [Finset.sum_eq_single r, hone] at h
      · have hpos : 1 ≤ Module.finrank ℝ (DB.W x r) := Nat.one_le_iff_ne_zero.2 fun h0 =>
          DB.W_ne_bot hxB hr (Submodule.finrank_eq_zero.1 h0)
        have hpos' : (1 : ℝ) ≤ Module.finrank ℝ (DB.W x r) := by exact_mod_cast hpos
        simp only [ite_true, mul_one] at h
        by_cases hex : ∃ i, Sp.χ i = DB.lam x r
        · obtain ⟨i0, hi0⟩ := hex
          rw [ite_eq_left ⟨i0, hi0⟩] at h
          have h1 : DB.lam x r ≠ 1 := fun h1 => by
            have : (-1 : ℝ) = DB.lam x r → False := fun h2 => by rw [← h2] at h1; norm_num at h1
            rw [ite_eq_right (fun h2 => this h2), ite_eq_left h1.symm] at h; linarith
          have h2 : DB.lam x r ≠ -1 := fun h2 => by
            rw [ite_eq_left h2.symm, ite_eq_right (fun h3 => h1 h3.symm)] at h; linarith
          rw [ite_eq_right (fun h3 => h2 h3.symm), ite_eq_right (fun h3 => h1 h3.symm)] at h
          refine ⟨by exact_mod_cast (show (Module.finrank ℝ (DB.W x r) : ℝ) = 1 by linarith),
            i0, hi0, hi0 ▸ h1, hi0 ▸ h2⟩
        · rw [ite_eq_right hex] at h
          split_ifs at h <;> linarith
      · intro r' hr' hne
        have : DB.lam x r' ≠ DB.lam x r := fun h' =>
          hne (DB.lam_injOn hxB (Finset.mem_range.1 hr') hr h')
        simp [this]
      · intro h'; exact absurd (Finset.mem_range.2 hr) h'
    have hBχ : ∀ i : Fin Sp.p, Sp.χ i ≠ 1 → Sp.χ i ≠ -1 →
        ∃ r < DB.s x, DB.lam x r = Sp.χ i := by
      intro i h1 h2
      by_contra hno
      push Not at hno
      have h := hB fun v => if v = Sp.χ i then 1 else 0
      rw [hone, ite_eq_left ⟨i, rfl⟩, ite_eq_right (fun h3 => h2 h3.symm),
        ite_eq_right (fun h3 => h1 h3.symm),
        Finset.sum_eq_zero fun r hr => by simp [hno r (Finset.mem_range.1 hr)]] at h
      norm_num at h
    -- the number of exponents
    have hsB : DB.s x = (G.V.N - 2) := by
      have h := DB.sum_finrank_W hxB
      rw [Finset.sum_congr rfl fun r hr => (hBr r (Finset.mem_range.1 hr)).1] at h
      simpa using h
    have hpN : Sp.p = (G.V.N - 2) + 2 := by
      have h := hB fun _ => 1
      simp only [mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul] at h
      rw [Finset.sum_congr rfl fun r hr => by rw [(hBr r (Finset.mem_range.1 hr)).1],
        Finset.sum_const, Finset.card_range, hsB] at h
      simp only [nsmul_eq_mul, mul_one, Nat.cast_one] at h
      have : (Sp.p : ℝ) = ((G.V.N - 2 : ℕ) : ℝ) + 2 := by linarith
      exact_mod_cast this
    -- the exponents on `B` in increasing order are `χ_{N-2} < ⋯ < χ_1`
    set χn : ℕ → ℝ := fun i => if h : i < Sp.p then Sp.χ ⟨i, h⟩ else 0 with hχn
    have hχ1 : ∀ i : Fin Sp.p, Sp.χ i = 1 ↔ (i : ℕ) = 0 := fun i => by
      constructor
      · intro h; exact congrArg Fin.val (hχinj (h.trans htop1.symm))
      · intro h; rw [show i = ⟨0, hp0⟩ from Fin.ext h, htop1]
    have hχm1 : ∀ i : Fin Sp.p, Sp.χ i = -1 ↔ (i : ℕ) = Sp.p - 1 :=
        fun i => by
      constructor
      · intro h
        have := congrArg Fin.val (hχinj (h.trans hlast.symm))
        simpa using this
      · intro h
        rw [show i = Fin.rev ⟨0, hp0⟩ from Fin.ext (by simp; omega), hlast]
    have hlamB : ∀ j < (G.V.N - 2), DB.lam x j = χn ((G.V.N - 2) - j) := by
      have hf : StrictMono fun j : Fin (G.V.N - 2) => DB.lam x j := fun a b hab =>
        DB.lam_strictMono x hxB a b hab (by rw [hsB]; exact b.2)
      have hg : StrictMono fun j : Fin (G.V.N - 2) => χn ((G.V.N - 2) - j) := fun a b hab => by
        have ha : (G.V.N - 2) - (a : ℕ) < Sp.p := by omega
        have hb : (G.V.N - 2) - (b : ℕ) < Sp.p := by omega
        simp only [hχn, ha, hb, ↓reduceDIte]
        exact Sp.χ_anti (Fin.mk_lt_mk.2 (by have := Fin.lt_def.1 hab; omega))
      have hrange : Set.range (fun j : Fin (G.V.N - 2) => DB.lam x j) =
          Set.range (fun j : Fin (G.V.N - 2) => χn ((G.V.N - 2) - j)) := by
        ext t
        constructor
        · rintro ⟨j, rfl⟩
          obtain ⟨-, i, hi, h1, h2⟩ := hBr j (by rw [hsB]; exact j.2)
          have hi0 : (i : ℕ) ≠ 0 := fun h => h1 ((hχ1 i).2 h)
          have hi1 : (i : ℕ) ≠ Sp.p - 1 := fun h => h2 ((hχm1 i).2 h)
          have hip := i.2
          refine ⟨⟨(G.V.N - 2) - i, by omega⟩, ?_⟩
          simp only [hχn]
          rw [dite_eq_left (by omega)]
          rw [← hi]
          congr 1
          ext; simp; omega
        · rintro ⟨j, rfl⟩
          have hjp : (G.V.N - 2) - (j : ℕ) < Sp.p := by omega
          have hj := j.2
          obtain ⟨r, hr, hlr⟩ := hBχ ⟨(G.V.N - 2) - j, hjp⟩
            (fun h => by have := (hχ1 _).1 h; simp at this; omega)
            (fun h => by have := (hχm1 _).1 h; simp at this; omega)
          refine ⟨⟨r, by rw [← hsB]; exact hr⟩, ?_⟩
          simp only [hχn, hjp, ↓reduceDIte]
          exact hlr
      have heq := (StrictMono.range_inj_of_wellFoundedLT hf hg).1 hrange
      intro j hj
      exact congr_fun heq ⟨j, hj⟩
    refine ⟨hsB, fun l hl => ?_⟩
    have e1 : ∑ i : Fin l, DB.lam x (Fin.rev (Fin.castLE hl i)) =
        ∑ i ∈ Finset.range l, DB.lam x ((G.V.N - 2) - 1 - i) := by
      rw [← Fin.sum_univ_eq_sum_range (fun i => DB.lam x ((G.V.N - 2) - 1 - i)) l]
      refine Finset.sum_congr rfl fun i _ => ?_
      congr 1
      simp only [Fin.val_rev, Fin.val_castLE]
      omega
    rw [e1, hΛ, psum_eq_succ, dite_eq_left hp0, htop1, add_sub_cancel_left]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.mem_range] at hi
    rw [hlamB _ (by omega)]
    have hidx : (G.V.N - 2) - ((G.V.N - 2) - 1 - i) = i + 1 := by omega
    simp only [hχn, hidx]
  refine ⟨fun DB => ?_, fun DB => ?_⟩
  · have hΔB : ∀ᵐ x ∂μ, x ∈ DB.Δ := by rw [ae_iff]; exact DB.null_compl
    filter_upwards [hΔT, hΔB, hmatch] with x h1 h2 h3
    exact (key DB x h1 h2 h3).1
  · have hΔB : ∀ᵐ x ∂μ, x ∈ DB.Δ := by rw [ae_iff]; exact DB.null_compl
    filter_upwards [hΔT, hΔB, hmatch] with x h1 h2 h3
    exact (key DB x h1 h2 h3).2

end Thm18

end RationalBilliards
