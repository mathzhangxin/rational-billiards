/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec05_Flags.FlagRates
import RationalBilliards.Basic.SingularPlanes

/-!
# Section 5: the backward operator norm on a plane (Proposition 5.3 (ii))

Let `B : PlaneBundle Ω Z ι d k` be the bundle of `k`-planes over the base `Ω`.  The last assertion
of part (ii) of Proposition 5.3 of the paper says that on the plane `F_i` the backward operator
norm is at most `exp(-jλ_i + o(j))`, "by dividing the volume by the least `(i-1)`-volume".  This
file proves it, in the following form.

* `dotProduct_mulVec_le_on_plane'`: for `det T = ±1` and an arbitrary injective `k`-frame `P`,
  `|T w|² vol(P)² ≤ vol(T P)² ‖∧^{d-k+1} T‖² |w|²` for all `w` in the plane spanned by `P`.  This
  is `dotProduct_mulVec_le_on_plane` (orthonormal frames) after orthonormalising `P`
  (`exists_mul_transpose_mul_eq_one`, from the spectral decomposition of `PᵀP`).
* `PlaneBundle.backward_vec_le`: in the bundle, with `T = A(a_{-N}, π z)` and `P = frame z`, the
  ratio of the volumes is `exp(2 c(a_{-N}, z))`, so
  `|T w|² ≤ exp(2 c(a_{-N}, z)) ‖∧^{d-k+1} T‖² |w|²` for `w` in the plane `z`.
* `PlaneBundle.backward_opNorm_bound`: if the bundle has rate `Λ` and the exterior norm of
  degree `d - k + 1` has backward rate `Λ'` with exponentially small exceptional probabilities
  (as given by `PlaneBundle.backward_norm_bound` for the bundle of `(d-k+1)`-planes), then
  outside a set of probability `C e^{-cN}` the operator norm of `A(a_{-N})` on the plane `z` is
  at most `exp(N(Λ' - Λ + ε))`.  The exceptional set is contained in the union of the
  exceptional set of `PlaneBundle.backward_volume_bound` and of the preimage of that of the
  norm.
* `PlaneBundle.ae_backward_opNorm`: the almost sure version, from
  `PlaneBundle.ae_tendsto_backward_volume` and the almost sure convergence of the norms.

In the paper `Λ = Λ_k` and `Λ' = Λ_{k-1}` (by duality the norm of `∧^{d-k+1}` of the symplectic
cocycle is that of `∧^{k-1}`), so that `Λ' - Λ = -λ_k`.
-/

open MeasureTheory Filter Topology Matrix
open scoped ENNReal MatrixGroups

namespace RationalBilliards

/-! ### Linear algebra -/

/-- an injective frame can be orthonormalised -/
private lemma exists_mul_transpose_mul_eq_one {d k : ℕ} {P : Matrix (Fin d) (Fin k) ℝ}
    (hP : 0 < gramDet P) :
    ∃ c : Matrix (Fin k) (Fin k) ℝ, (P * c).transpose * (P * c) = 1 := by
  obtain ⟨W, τ, hW, hτ, -, hG⟩ := exists_orthogonal_diag_sorted_of_gram P
  have hprod : gramDet P = ∏ i, τ i := by
    have h2 : W.det * W.transpose.det = 1 := by
      rw [← Matrix.det_mul, mul_eq_one_comm.1 hW, Matrix.det_one]
    rw [gramDet, hG, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, mul_right_comm, h2,
      one_mul]
  have hτpos : ∀ i, 0 < τ i := fun i => lt_of_le_of_ne (hτ i) fun h0 => by
    rw [hprod] at hP
    exact hP.ne' (Finset.prod_eq_zero (Finset.mem_univ i) h0.symm)
  refine ⟨W * Matrix.diagonal fun i => (√(τ i))⁻¹, ?_⟩
  have e : (P * (W * Matrix.diagonal fun i => (√(τ i))⁻¹)).transpose *
      (P * (W * Matrix.diagonal fun i => (√(τ i))⁻¹)) =
      (Matrix.diagonal fun i => (√(τ i))⁻¹) *
        (W.transpose * (P.transpose * P) * W) * Matrix.diagonal fun i => (√(τ i))⁻¹ := by
    simp only [Matrix.transpose_mul, Matrix.diagonal_transpose, Matrix.mul_assoc]
  have e' : W.transpose * (W * Matrix.diagonal τ * W.transpose) * W = Matrix.diagonal τ := by
    calc W.transpose * (W * Matrix.diagonal τ * W.transpose) * W
        = (W.transpose * W) * Matrix.diagonal τ * (W.transpose * W) := by
          simp only [Matrix.mul_assoc]
      _ = Matrix.diagonal τ := by rw [hW, Matrix.one_mul, Matrix.mul_one]
  rw [e, hG, e', Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal,
    ← Matrix.diagonal_one]
  congr 1
  funext i
  have hs : (√(τ i)) ≠ 0 := (Real.sqrt_pos.2 (hτpos i)).ne'
  have hsq : √(τ i) * √(τ i) = τ i := Real.mul_self_sqrt (hτ i)
  field_simp
  rw [sq, hsq]

/-- **operator norm on the plane spanned by an arbitrary injective frame**:
`|T P v|² vol(P)² ≤ vol(T P)² ‖∧^{d-k+1} T‖² |P v|²` when `det T = ±1` -/
theorem dotProduct_mulVec_le_on_plane' {d k : ℕ} (hk : 0 < k) (hkd : k ≤ d)
    {T : Matrix (Fin d) (Fin d) ℝ} (hdet : T.det ^ 2 = 1)
    {P : Matrix (Fin d) (Fin k) ℝ} (hP : 0 < gramDet P) (v : Fin k → ℝ) :
    (T.mulVec (P.mulVec v)) ⬝ᵥ (T.mulVec (P.mulVec v)) * gramDet P ≤
      gramDet (T * P) * extNormSq (d - k + 1) T * ((P.mulVec v) ⬝ᵥ (P.mulVec v)) := by
  obtain ⟨c, hc⟩ := exists_mul_transpose_mul_eq_one hP
  have h1 : c.det ^ 2 * gramDet P = 1 := by
    rw [← gramDet_mul_right, gramDet, hc, Matrix.det_one]
  have hcu : IsUnit c.det := isUnit_iff_ne_zero.2 fun h0 => by
    rw [h0] at h1
    simp at h1
  obtain ⟨v₀, hv₀⟩ : ∃ v₀ : Fin k → ℝ, v₀ = c⁻¹.mulVec v := ⟨_, rfl⟩
  have hv : (P * c).mulVec v₀ = P.mulVec v := by
    rw [hv₀, Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hcu,
      Matrix.mul_one]
  have hn : (P.mulVec v) ⬝ᵥ (P.mulVec v) = v₀ ⬝ᵥ v₀ := by
    have e : ∀ A : Matrix (Fin d) (Fin k) ℝ,
        A.mulVec v₀ ⬝ᵥ A.mulVec v₀ = v₀ ⬝ᵥ (A.transpose * A).mulVec v₀ := fun A => by
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec v₀, Matrix.vecMul_transpose]
    rw [← hv, e, hc, Matrix.one_mulVec]
  have h := dotProduct_mulVec_le_on_plane hk hkd hdet hc v₀
  rw [hv, ← Matrix.mul_assoc, gramDet_mul_right, ← hn] at h
  calc (T.mulVec (P.mulVec v)) ⬝ᵥ (T.mulVec (P.mulVec v)) * gramDet P
      ≤ c.det ^ 2 * gramDet (T * P) * extNormSq (d - k + 1) T *
          ((P.mulVec v) ⬝ᵥ (P.mulVec v)) * gramDet P :=
        mul_le_mul_of_nonneg_right h hP.le
    _ = gramDet (T * P) * extNormSq (d - k + 1) T * ((P.mulVec v) ⬝ᵥ (P.mulVec v)) *
          (c.det ^ 2 * gramDet P) := by ring
    _ = gramDet (T * P) * extNormSq (d - k + 1) T * ((P.mulVec v) ⬝ᵥ (P.mulVec v)) := by
        rw [h1, mul_one]

private lemma dotProduct_self_nonneg' {n : ℕ} (w : Fin n → ℝ) : 0 ≤ w ⬝ᵥ w := by
  rw [dotProduct]
  exact Finset.sum_nonneg fun i _ => mul_self_nonneg _

/-- the product of the volume ratio and of the exterior norm, from bounds on the logarithms -/
private lemma exp_two_mul_mul_le {c E a b : ℝ} (hE : 0 < E) (h1 : c ≤ a)
    (h2 : Real.log E / 2 ≤ b) : Real.exp (2 * c) * E ≤ Real.exp (2 * (a + b)) := by
  calc Real.exp (2 * c) * E = Real.exp (2 * c + Real.log E) := by
        rw [Real.exp_add, Real.exp_log hE]
    _ ≤ Real.exp (2 * (a + b)) := Real.exp_le_exp.2 (by linarith)

namespace PlaneBundle

variable {Ω Z ι : Type*} [MetricSpace Ω] [MeasurableSpace Ω] [BorelSpace Ω]
  [MulAction SL(2, ℝ) Ω] [MetricSpace Z] [SecondCountableTopology Z] [MeasurableSpace Z]
  [BorelSpace Z] [MulAction SL(2, ℝ) Z] {d k : ℕ} (B : PlaneBundle Ω Z ι d k)

/-! ### The deterministic bound -/

/-- the symplectic cocycle has determinant `±1` -/
private lemma A_det_sq' (g : SL(2, ℝ)) (x : Ω) : (B.A g x).det ^ 2 = 1 := by
  have h := congrArg Matrix.det (B.A_symp g x)
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose] at h
  have hJ : B.J.det ≠ 0 := by
    have h' := congrArg Matrix.det B.J_orth
    rw [Matrix.det_mul, Matrix.det_one] at h'
    exact right_ne_zero_of_mul_eq_one h'
  have h2 : (B.A g x).det ^ 2 * B.J.det = 1 * B.J.det := by linear_combination h
  exact mul_right_cancel₀ hJ h2

/-- the exterior norms of the cocycle are positive -/
private lemma extNormSq_A_pos (hk : 0 < k) (hkd : k ≤ d) (g : SL(2, ℝ)) (x : Ω) :
    0 < extNormSq (d - k + 1) (B.A g x) :=
  extNormSq_pos (by omega) (B.A_isUnit_det g x)

/-- the deterministic bound in the bundle: with `T = A(a_{-N}, π z)` and `P = frame z`,
`|T w|² ≤ exp(2 c(a_{-N}, z)) ‖∧^{d-k+1} T‖² |w|²` for `w = P v` in the plane `z` -/
theorem backward_vec_le (hk : 0 < k) (hkd : k ≤ d) (N : ℕ) (z : Z) (v : Fin k → ℝ) :
    ((B.A (SL2.aSL (-(N : ℝ))) (B.π z)).mulVec ((B.frame z).mulVec v)) ⬝ᵥ
        ((B.A (SL2.aSL (-(N : ℝ))) (B.π z)).mulVec ((B.frame z).mulVec v)) ≤
      Real.exp (2 * B.c (SL2.aSL (-(N : ℝ))) z) *
        extNormSq (d - k + 1) (B.A (SL2.aSL (-(N : ℝ))) (B.π z)) *
        (((B.frame z).mulVec v) ⬝ᵥ ((B.frame z).mulVec v)) := by
  obtain ⟨T, hT⟩ : ∃ T : Matrix (Fin d) (Fin d) ℝ, T = B.A (SL2.aSL (-(N : ℝ))) (B.π z) :=
    ⟨_, rfl⟩
  have hP : 0 < gramDet (B.frame z) := B.frame_pos z
  have hTu : IsUnit T.det := by
    rw [hT]
    exact B.A_isUnit_det _ _
  have hTP : 0 < gramDet (T * B.frame z) :=
    gramDet_mul_left_pos hTu ((gramDet_pos_iff _).1 hP)
  have hexp : Real.exp (2 * B.c (SL2.aSL (-(N : ℝ))) z) =
      gramDet (T * B.frame z) / gramDet (B.frame z) := by
    rw [B.c_eq, ← hT, logJac, mul_div_cancel₀ _ (two_ne_zero' ℝ), Real.exp_sub,
      Real.exp_log hTP, Real.exp_log hP]
  have hdet : T.det ^ 2 = 1 := by
    rw [hT]
    exact B.A_det_sq' _ _
  have h := dotProduct_mulVec_le_on_plane' hk hkd hdet hP v
  rw [← hT, hexp, div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ hP]
  exact h

/-! ### Exponential exceptions -/

/-- **Proposition 5.3 (ii), operator norm, with exponential exceptions.**  `Λ` is the rate of the
bundle of `k`-planes and `Λ'` the rate of the exterior norm of degree `d - k + 1` (in the paper
`Λ = Λ_k`, `Λ' = Λ_{k-1}`, so `Λ' - Λ = -λ_k`). -/
theorem backward_opNorm_bound (hk : 0 < k) (hkd : k ≤ d) (Λ Λ' : ℝ) (hrate : B.HasRate Λ)
    (Cb : ι → ℝ≥0∞) (hCb : ∀ a, Cb a ≠ ∞)
    (hnorm : ∀ ε : ℝ, 0 < ε → ∃ C c : ℝ, 0 < c ∧ ∀ (N : ℕ) (ρ : Measure Ω),
      IsProbabilityMeasure ρ → (∀ t : ℝ, ρ.map (fun x => SL2.uSL t • x) = ρ) →
      B.HeightBound Cb ρ →
      ρ.real {x | ε * N <
        |Real.log (extNormSq (d - k + 1) (B.A (SL2.aSL (-(N : ℝ))) x)) / 2 - N * Λ'|} ≤
        C * Real.exp (-c * N))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C c : ℝ, 0 < c ∧ ∀ (N : ℕ) (ρ : Measure Ω), IsProbabilityMeasure ρ →
      (∀ t : ℝ, ρ.map (fun x => SL2.uSL t • x) = ρ) → B.HeightBound Cb ρ →
      ∀ ν : Measure Z, IsProbabilityMeasure ν →
      (∀ t : ℝ, ν.map (fun z => SL2.uSL t • z) = ν) → ν.map B.π = ρ →
      ν.real {z | ∃ v : Fin k → ℝ,
        Real.exp (2 * N * (Λ' - Λ + ε)) * (((B.frame z).mulVec v) ⬝ᵥ ((B.frame z).mulVec v)) <
        ((B.A (SL2.aSL (-(N : ℝ))) (B.π z)).mulVec ((B.frame z).mulVec v)) ⬝ᵥ
          ((B.A (SL2.aSL (-(N : ℝ))) (B.π z)).mulVec ((B.frame z).mulVec v))} ≤
        C * Real.exp (-c * N) := by
  obtain ⟨C₁, c₁, hc₁, h₁⟩ := B.backward_volume_bound Λ hrate (half_pos hε) Cb hCb
  obtain ⟨C₂, c₂, hc₂, h₂⟩ := hnorm (ε / 2) (half_pos hε)
  refine ⟨max C₁ 0 + max C₂ 0, min c₁ c₂, lt_min hc₁ hc₂,
    fun N ρ hρ hU hH ν hν hνU hνρ => ?_⟩
  obtain ⟨S₁, hS₁⟩ : ∃ S₁ : Set Z,
      S₁ = {z | ε / 2 * N < |B.c (SL2.aSL (-(N : ℝ))) z + N * Λ|} := ⟨_, rfl⟩
  obtain ⟨S₂, hS₂⟩ : ∃ S₂ : Set Ω, S₂ = {x | ε / 2 * N <
      |Real.log (extNormSq (d - k + 1) (B.A (SL2.aSL (-(N : ℝ))) x)) / 2 - N * Λ'|} := ⟨_, rfl⟩
  have hb₁ : ν.real S₁ ≤ C₁ * Real.exp (-c₁ * N) := by
    rw [hS₁]
    exact h₁ N ρ hρ hH ν hν hνU hνρ
  have hb₂ : ν.real (B.π ⁻¹' S₂) ≤ C₂ * Real.exp (-c₂ * N) := by
    have hle : ν (B.π ⁻¹' S₂) ≤ ρ S₂ := by
      rw [← hνρ]
      exact Measure.le_map_apply B.π_cont.measurable.aemeasurable S₂
    refine (ENNReal.toReal_mono (measure_ne_top ρ S₂) hle).trans ?_
    rw [hS₂]
    exact h₂ N ρ hρ hU hH
  have hsub : {z | ∃ v : Fin k → ℝ,
      Real.exp (2 * N * (Λ' - Λ + ε)) * (((B.frame z).mulVec v) ⬝ᵥ ((B.frame z).mulVec v)) <
      ((B.A (SL2.aSL (-(N : ℝ))) (B.π z)).mulVec ((B.frame z).mulVec v)) ⬝ᵥ
        ((B.A (SL2.aSL (-(N : ℝ))) (B.π z)).mulVec ((B.frame z).mulVec v))} ⊆
      S₁ ∪ B.π ⁻¹' S₂ := by
    rintro z ⟨v, hv⟩
    by_contra hz
    have hz₁ : ¬ (ε / 2 * N < |B.c (SL2.aSL (-(N : ℝ))) z + N * Λ|) := fun h =>
      hz (Or.inl (by rw [hS₁]; exact h))
    have hz₂ : ¬ (ε / 2 * N <
        |Real.log (extNormSq (d - k + 1) (B.A (SL2.aSL (-(N : ℝ))) (B.π z))) / 2 - N * Λ'|) :=
      fun h => hz (Or.inr (by rw [hS₂]; exact h))
    have hc : B.c (SL2.aSL (-(N : ℝ))) z ≤ -(N * Λ) + ε / 2 * N := by
      have := (le_abs_self _).trans (not_lt.1 hz₁)
      linarith
    have hl : Real.log (extNormSq (d - k + 1) (B.A (SL2.aSL (-(N : ℝ))) (B.π z))) / 2 ≤
        N * Λ' + ε / 2 * N := by
      have := (le_abs_self _).trans (not_lt.1 hz₂)
      linarith
    have hprod := exp_two_mul_mul_le (B.extNormSq_A_pos hk hkd _ _) hc hl
    have hvec := B.backward_vec_le hk hkd N z v
    have hY0 := dotProduct_self_nonneg' ((B.frame z).mulVec v)
    have hlt := hv.trans_le (hvec.trans (mul_le_mul_of_nonneg_right hprod hY0))
    have he : 2 * (-(N * Λ) + ε / 2 * N + (N * Λ' + ε / 2 * N)) = 2 * N * (Λ' - Λ + ε) := by
      ring
    rw [he] at hlt
    exact lt_irrefl _ hlt
  have hexp₁ : Real.exp (-c₁ * N) ≤ Real.exp (-min c₁ c₂ * N) := by
    refine Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg N))
    exact neg_le_neg (min_le_left _ _)
  have hexp₂ : Real.exp (-c₂ * N) ≤ Real.exp (-min c₁ c₂ * N) := by
    refine Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg N))
    exact neg_le_neg (min_le_right _ _)
  calc ν.real _ ≤ ν.real (S₁ ∪ B.π ⁻¹' S₂) := measureReal_mono hsub (measure_ne_top _ _)
    _ ≤ ν.real S₁ + ν.real (B.π ⁻¹' S₂) := measureReal_union_le _ _
    _ ≤ C₁ * Real.exp (-c₁ * N) + C₂ * Real.exp (-c₂ * N) := add_le_add hb₁ hb₂
    _ ≤ max C₁ 0 * Real.exp (-min c₁ c₂ * N) + max C₂ 0 * Real.exp (-min c₁ c₂ * N) :=
        add_le_add
          (mul_le_mul (le_max_left _ _) hexp₁ (Real.exp_pos _).le (le_max_right _ _))
          (mul_le_mul (le_max_left _ _) hexp₂ (Real.exp_pos _).le (le_max_right _ _))
    _ = (max C₁ 0 + max C₂ 0) * Real.exp (-min c₁ c₂ * N) := by ring

/-! ### Almost sure bound -/

/-- **Proposition 5.3 (ii), operator norm, almost surely.** -/
theorem ae_backward_opNorm (hk : 0 < k) (hkd : k ≤ d) (Λ Λ' : ℝ) (hrate : B.HasRate Λ)
    (Cb : ι → ℝ≥0∞) (hCb : ∀ a, Cb a ≠ ∞) (ρ : Measure Ω) [IsProbabilityMeasure ρ]
    (hH : B.HeightBound Cb ρ)
    (hnorm : ∀ᵐ x ∂ρ, Filter.Tendsto
      (fun N : ℕ => Real.log (extNormSq (d - k + 1) (B.A (SL2.aSL (-(N : ℝ))) x)) / (2 * N))
      Filter.atTop (nhds Λ'))
    (ν : Measure Z) [IsProbabilityMeasure ν]
    (hν : ∀ t : ℝ, ν.map (fun z => SL2.uSL t • z) = ν) (hνρ : ν.map B.π = ρ) :
    ∀ᵐ z ∂ν, ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in Filter.atTop, ∀ v : Fin k → ℝ,
      ((B.A (SL2.aSL (-(N : ℝ))) (B.π z)).mulVec ((B.frame z).mulVec v)) ⬝ᵥ
          ((B.A (SL2.aSL (-(N : ℝ))) (B.π z)).mulVec ((B.frame z).mulVec v)) ≤
        Real.exp (2 * N * (Λ' - Λ + ε)) *
          (((B.frame z).mulVec v) ⬝ᵥ ((B.frame z).mulVec v)) := by
  have h1 := B.ae_tendsto_backward_volume Λ hrate Cb hCb ρ hH ν hν hνρ
  have h2 : ∀ᵐ z ∂ν, Tendsto (fun N : ℕ =>
      Real.log (extNormSq (d - k + 1) (B.A (SL2.aSL (-(N : ℝ))) (B.π z))) / (2 * N))
      atTop (𝓝 Λ') := by
    have h : ∀ᵐ x ∂(ν.map B.π), Tendsto (fun N : ℕ =>
        Real.log (extNormSq (d - k + 1) (B.A (SL2.aSL (-(N : ℝ))) x)) / (2 * N))
        atTop (𝓝 Λ') := by
      rw [hνρ]
      exact hnorm
    exact ae_of_ae_map B.π_cont.measurable.aemeasurable h
  filter_upwards [h1, h2] with z hz1 hz2
  intro ε hε
  have e1 : ∀ᶠ N : ℕ in atTop, B.c (SL2.aSL (-(N : ℝ))) z / N < -Λ + ε / 2 :=
    (tendsto_order.1 hz1).2 _ (by linarith)
  have e2 : ∀ᶠ N : ℕ in atTop,
      Real.log (extNormSq (d - k + 1) (B.A (SL2.aSL (-(N : ℝ))) (B.π z))) / (2 * N) <
        Λ' + ε / 2 :=
    (tendsto_order.1 hz2).2 _ (by linarith)
  filter_upwards [e1, e2, eventually_gt_atTop 0] with N hN1 hN2 hN0 v
  have hN : (0 : ℝ) < N := by exact_mod_cast hN0
  have hc : B.c (SL2.aSL (-(N : ℝ))) z ≤ (-Λ + ε / 2) * N := ((div_lt_iff₀ hN).1 hN1).le
  have hl : Real.log (extNormSq (d - k + 1) (B.A (SL2.aSL (-(N : ℝ))) (B.π z))) / 2 ≤
      (Λ' + ε / 2) * N := by
    have h := (div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * N)).1 hN2
    linarith
  have hprod := exp_two_mul_mul_le (B.extNormSq_A_pos hk hkd _ _) hc hl
  have he : 2 * ((-Λ + ε / 2) * N + (Λ' + ε / 2) * N) = 2 * N * (Λ' - Λ + ε) := by ring
  rw [he] at hprod
  exact (B.backward_vec_le hk hkd N z v).trans
    (mul_le_mul_of_nonneg_right hprod (dotProduct_self_nonneg' _))

end PlaneBundle

end RationalBilliards
