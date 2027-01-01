/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Strata.SystoleDistortion
import RationalBilliards.Sec11_Relative.FlatBundle

/-!
# The Cartan decomposition and the systole under a general element of `SL(2, ℝ)`

`exists_kak`: `h = r_α a_t r_β` with `t ≥ 0` and `e^t ≤ ‖h‖`. Hence `r_{gZ} ≥ r_Z / ‖g‖` (tex 4645)
for the systole and for the truncated systole (`sys_smul_le`, `rsys_le_smul`).
-/

open Real
open scoped MatrixGroups Manifold
namespace RationalBilliards
namespace Sat10Top

/-- the size `sz` dominates the Euclidean operator norm -/
lemma sq_mulVec_le_sz (h : SL(2, ℝ)) (x y : ℝ) :
    (h.val 0 0 * x + h.val 0 1 * y) ^ 2 + (h.val 1 0 * x + h.val 1 1 * y) ^ 2 ≤
      RelFlat.sz h ^ 2 * (x ^ 2 + y ^ 2) := by
  set a := h.val 0 0
  set b := h.val 0 1
  set c := h.val 1 0
  set d := h.val 1 1
  set s := RelFlat.sz h
  have h1 : |a| + |b| ≤ s := (le_max_left _ _).trans (le_max_left _ _)
  have h2 : |c| + |d| ≤ s := (le_max_right _ _).trans (le_max_left _ _)
  have h3 : |a| + |c| ≤ s := (le_max_left _ _).trans (le_max_right _ _)
  have h4 : |b| + |d| ≤ s := (le_max_right _ _).trans (le_max_right _ _)
  have cs : ∀ p q : ℝ, (p * x + q * y) ^ 2 ≤ (|p| + |q|) * (|p| * x ^ 2 + |q| * y ^ 2) := by
    intro p q
    have e : (|p| + |q|) * (|p| * x ^ 2 + |q| * y ^ 2) =
        p ^ 2 * x ^ 2 + q ^ 2 * y ^ 2 + |p| * |q| * (x ^ 2 + y ^ 2) := by
      rw [← sq_abs p, ← sq_abs q]; ring
    have h5 : 2 * (p * x) * (q * y) ≤ |p| * |q| * (x ^ 2 + y ^ 2) := by
      calc 2 * (p * x) * (q * y) ≤ |2 * (p * x) * (q * y)| := le_abs_self _
        _ = |p| * |q| * (2 * |x| * |y|) := by simp only [abs_mul, abs_two]; ring
        _ ≤ _ := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          nlinarith [sq_nonneg (|x| - |y|), sq_abs x, sq_abs y]
    rw [e]; nlinarith
  have hs : 0 ≤ s := (by positivity : (0 : ℝ) ≤ |a| + |b|).trans h1
  have k1 := (cs a b).trans (mul_le_mul_of_nonneg_right h1 (by positivity))
  have k2 := (cs c d).trans (mul_le_mul_of_nonneg_right h2 (by positivity))
  calc _ ≤ s * ((|a| + |c|) * x ^ 2 + (|b| + |d|) * y ^ 2) := by linarith
    _ ≤ s * (s * x ^ 2 + s * y ^ 2) := by gcongr
    _ = _ := by ring

/-- **The Cartan decomposition** `h = r_α a_t r_β`, `t ≥ 0`, with `e^t ≤ ‖h‖`. -/
theorem exists_kak (h : SL(2, ℝ)) : ∃ α t β : ℝ, 0 ≤ t ∧
    h = SL2.rSL α * SL2.aSL t * SL2.rSL β ∧ exp t ≤ RelFlat.sz h := by
  set a := h.val 0 0 with ha
  set b := h.val 0 1 with hb
  set c := h.val 1 0 with hc
  set d := h.val 1 1 with hd
  have hdet : a * d - b * c = 1 := by have := h.2; rwa [Matrix.det_fin_two] at this
  let z : ℂ := ⟨a + d, c - b⟩
  let w : ℂ := ⟨a - d, b + c⟩
  have hzw : ‖z‖ ^ 2 = ‖w‖ ^ 2 + 4 := by
    rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
    simp only [z, w]; linear_combination 4 * hdet
  set t := arsinh (‖w‖ / 2) with ht
  have ht0 : 0 ≤ t := arsinh_nonneg_iff.2 (by positivity)
  have hs : exp t - exp (-t) = ‖w‖ := by
    have := sinh_arsinh (‖w‖ / 2); rw [sinh_eq] at this; linarith
  have hee : exp t * exp (-t) = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]
  have hcs : exp t + exp (-t) = ‖z‖ := by
    refine (pow_left_inj₀ (by positivity) (norm_nonneg _) two_ne_zero).1 ?_
    rw [hzw, ← hs]; linear_combination 4 * hee
  have z1 : ‖z‖ * cos z.arg = a + d := Complex.norm_mul_cos_arg z
  have z2 : ‖z‖ * sin z.arg = c - b := Complex.norm_mul_sin_arg z
  have w1 : ‖w‖ * cos w.arg = a - d := Complex.norm_mul_cos_arg w
  have w2 : ‖w‖ * sin w.arg = b + c := Complex.norm_mul_sin_arg w
  set α := (z.arg + w.arg) / 2 with hα
  set β := (z.arg - w.arg) / 2 with hβ
  have eab : α + β = z.arg := by rw [hα, hβ]; ring
  have eab' : α - β = w.arg := by rw [hα, hβ]; ring
  rw [← hcs, ← eab, cos_add] at z1
  rw [← hcs, ← eab, sin_add] at z2
  rw [← hs, ← eab', cos_sub] at w1
  rw [← hs, ← eab', sin_sub] at w2
  have key : h.val = SL2.r α * SL2.a t * SL2.r β := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [SL2.r, SL2.a, Matrix.mul_apply, Fin.sum_univ_two]
    · change a = _; linear_combination (-1 / 2) * z1 + (-1 / 2) * w1
    · change b = _; linear_combination (1 / 2) * z2 + (-1 / 2) * w2
    · change c = _; linear_combination (-1 / 2) * z2 + (-1 / 2) * w2
    · change d = _; linear_combination (-1 / 2) * z1 + (1 / 2) * w1
  refine ⟨α, t, β, ht0, Subtype.ext key, ?_⟩
  have h1 := sq_mulVec_le_sz h (cos β) (-sin β)
  have e00 : h.val 0 0 * cos β + h.val 0 1 * (-sin β) = exp t * cos α := by
    rw [key]; simp [SL2.r, SL2.a, Matrix.mul_apply, Fin.sum_univ_two]
    linear_combination exp t * cos α * sin_sq_add_cos_sq β
  have e10 : h.val 1 0 * cos β + h.val 1 1 * (-sin β) = exp t * sin α := by
    rw [key]; simp [SL2.r, SL2.a, Matrix.mul_apply, Fin.sum_univ_two]
    linear_combination exp t * sin α * sin_sq_add_cos_sq β
  rw [e00, e10] at h1
  have h2 : exp t ^ 2 ≤ RelFlat.sz h ^ 2 := by
    have e1 : (exp t * cos α) ^ 2 + (exp t * sin α) ^ 2 = exp t ^ 2 := by
      linear_combination exp t ^ 2 * sin_sq_add_cos_sq α
    have e2 : cos β ^ 2 + (-sin β) ^ 2 = 1 := by linear_combination sin_sq_add_cos_sq β
    rwa [e1, e2, mul_one] at h1
  exact (pow_le_pow_iff_left₀ (exp_pos _).le (zero_le_one.trans (RelFlat.one_le_sz h))
    two_ne_zero).1 h2

/-! ### The systole under a general element -/

section Surface

open Dynamics Set

variable {S₀ : Type} [TopologicalSpace S₀] [T2Space S₀] [CompactSpace S₀] [ConnectedSpace S₀]
  [ChartedSpace ℂ S₀] [IsManifold 𝓘(ℝ, ℂ) ((⊤ : ℕ∞) : WithTop ℕ∞) S₀] {m : ℕ}
  {p₀ : Fin m → S₀} {κ : Fin m → ℕ}

/-- saddle connections under an affine homeomorphism: `c' = B c` with `‖c'‖ ≤ ‖B‖ ‖c‖` -/
theorem deform_general {α β : TranslationStructure S₀ p₀ κ} (h : SL(2, ℝ)) {f : S₀ ≃ₜ S₀}
    (hB : IsAffineHomeo α β h.val f) {γ : ℝ → S₀} {c : ℂ} (hγ : IsSaddleConnection α γ c) :
    ∃ c' : ℂ, IsSaddleConnection β (f ∘ γ) c' ∧ ‖c'‖ ≤ RelFlat.sz h * ‖c‖ := by
  refine ⟨_, hγ.affine hB (by rw [h.2]; exact isUnit_one), ?_⟩
  rw [Complex.norm_eq_sqrt_sq_add_sq, Complex.norm_eq_sqrt_sq_add_sq]
  refine Real.sqrt_le_iff.2 ⟨mul_nonneg (zero_le_one.trans (RelFlat.one_le_sz h))
    (Real.sqrt_nonneg _), ?_⟩
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  exact sq_mulVec_le_sz h c.re c.im

end Surface

section Sys

open Dynamics Moduli Set Thm18

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type*} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A]

theorem exists_length_le' (𝔐 : SurfaceModel g κ A) (h : SL(2, ℝ)) (x : X) {ℓ : ℝ}
    (hℓ : ℓ ∈ saddleLengths (𝔐.α x)) :
    ∃ ℓ' ∈ saddleLengths (𝔐.α (h • x)), ℓ' ≤ RelFlat.sz h * ℓ := by
  obtain ⟨γ, c, hγ, rfl⟩ := hℓ
  obtain ⟨f, hf⟩ := 𝔐.spec.2.2.1 h x
  obtain ⟨c', hc', hle⟩ := deform_general h hf hγ
  exact ⟨_, ⟨_, _, hc', rfl⟩, hle⟩

/-- **`r_{gZ} ≥ r_Z / ‖g‖`** (tex 4645), for the systole: `sys(h x) ≤ ‖h‖ sys(x)` -/
theorem sys_smul_le (𝔐 : SurfaceModel g κ A) (h : SL(2, ℝ)) (x : X) :
    𝔐.sys (h • x) ≤ RelFlat.sz h * 𝔐.sys x := by
  have hbdd : ∀ y : X, BddBelow (saddleLengths (𝔐.α y)) := fun y =>
    ⟨0, by rintro ℓ ⟨γ, c, -, rfl⟩; exact norm_nonneg c⟩
  have hs : 0 < RelFlat.sz h := zero_lt_one.trans_le (RelFlat.one_le_sz h)
  rcases (saddleLengths (𝔐.α x)).eq_empty_or_nonempty with he | hne
  · have hx : saddleLengths (𝔐.α (h • x)) = ∅ := by
      by_contra h0
      obtain ⟨ℓ, hℓ⟩ := ne_empty_iff_nonempty.1 h0
      obtain ⟨ℓ', hℓ', -⟩ := exists_length_le' 𝔐 h⁻¹ _ hℓ
      rw [inv_smul_smul, he] at hℓ'
      exact hℓ'
    simp [SurfaceModel.sys, systole, he, hx]
  · rw [← div_le_iff₀' hs]
    refine le_csInf hne fun ℓ hℓ => ?_
    obtain ⟨ℓ', hℓ', hle⟩ := exists_length_le' 𝔐 h x hℓ
    rw [div_le_iff₀' hs]
    exact (csInf_le (hbdd _) hℓ').trans hle

/-- the reverse bound `sys(x) ≤ ‖h‖ sys(h x)` -/
theorem sys_le_smul (𝔐 : SurfaceModel g κ A) (h : SL(2, ℝ)) (x : X) :
    𝔐.sys x ≤ RelFlat.sz h * 𝔐.sys (h • x) := by
  have := sys_smul_le 𝔐 h⁻¹ (h • x)
  rwa [inv_smul_smul, RelFlat.sz_inv] at this

/-- **`r_{gZ} ≥ r_Z/‖g‖`** (tex 4645) -/
theorem rsys_le_smul (𝔐 : SurfaceModel g κ A) (h : SL(2, ℝ)) (x : unitAreaLocus A) :
    rsys 𝔐 x ≤ RelFlat.sz h * rsys 𝔐 (h • x) := by
  have h1 := RelFlat.one_le_sz h
  have h2 := sys_le_smul 𝔐 h (x : X)
  unfold rsys
  rw [mul_div_assoc']
  refine div_le_div_of_nonneg_right ?_ (by norm_num)
  rw [coe_smul]
  rcases le_total 1 (𝔐.sys (h • (x : X))) with h3 | h3
  · rw [min_eq_left h3, mul_one]; exact (min_le_left _ _).trans h1
  · rw [min_eq_right h3]; exact (min_le_right _ _).trans h2

end Sys

end Sat10Top
end RationalBilliards
