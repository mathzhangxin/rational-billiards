/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec14_Billiards.CountingConstants
import RationalBilliards.Sec14_Billiards.RectAsymptotic

/-!
# The constant of Theorem 1.4 for a rectangle

A test of the normalization of `C_Q` (Remark 1.5 (3), Example 14.4, tex 360–363, 5603–5613): "For an
`a × b` rectangle, `|G_Q| = 4`" (`groupOrder_rect`), and with the value `c_cyl(μ_{X_Q}) = 6/π²` that
the paper computes for the torus with four marked points, the formula
`C_Q = π c_cyl / (|G_Q|² area Q)` gives `3/(8πab)` (`CQ_rect`), the constant that `rect_asymptotic`
proves by counting coprime pairs, without Theorem 1.3 (`rect_tendsto_CQ`).

The value `c_cyl(μ_{X_Q}) = 6/π²` itself is proved in `Sec14_Billiards/TorusTorsionPoints.lean`,
`Sec14_Billiards/RectangleUnfolding.lean`.
-/

open Set Filter Topology MeasureTheory
open scoped ENNReal Real ComplexConjugate

namespace RationalBilliards
namespace Sat18Cnt

/-- the reflection in a real direction -/
lemma linRefl_real {r : ℝ} (hr : r ≠ 0) (z : ℂ) : linRefl (r : ℂ) z = conj z := by
  have h1 : linRefl (r : ℂ) = linRefl 1 := by
    have h : Submodule.span ℝ {(r : ℂ)} = Submodule.span ℝ {(1 : ℂ)} := by
      have := Submodule.span_singleton_smul_eq (R := ℝ) (IsUnit.mk0 r hr) (1 : ℂ)
      rwa [Complex.real_smul, mul_one] at this
    unfold linRefl; simp only [h]
  have a1 := linRefl_self 1
  have a2 := linRefl_I_mul 1
  rw [mul_one] at a2
  have hz : z = z.re • (1 : ℂ) + z.im • Complex.I := by
    rw [Complex.real_smul, Complex.real_smul, mul_one, Complex.re_add_im]
  rw [h1]; conv_lhs => rw [hz]
  rw [map_add, LinearIsometryEquiv.map_smul, LinearIsometryEquiv.map_smul, a1, a2]
  apply Complex.ext <;> simp

/-- the reflection in an imaginary direction -/
lemma linRefl_imag {r : ℝ} (hr : r ≠ 0) (z : ℂ) : linRefl (r * Complex.I) z = -conj z := by
  have h1 : linRefl (r * Complex.I) = linRefl Complex.I := by
    have h : Submodule.span ℝ {(r : ℂ) * Complex.I} = Submodule.span ℝ {Complex.I} := by
      have := Submodule.span_singleton_smul_eq (R := ℝ) (IsUnit.mk0 r hr) Complex.I
      rwa [Complex.real_smul] at this
    unfold linRefl; simp only [h]
  have a1 := linRefl_self Complex.I
  have a2 := linRefl_I_mul Complex.I
  rw [Complex.I_mul_I, map_neg, neg_neg] at a2
  have a3 : linRefl Complex.I 1 = -1 := by rw [← neg_eq_iff_eq_neg]; exact a2
  have hz : z = z.re • (1 : ℂ) + z.im • Complex.I := by
    rw [Complex.real_smul, Complex.real_smul, mul_one, Complex.re_add_im]
  rw [h1]; conv_lhs => rw [hz]
  rw [map_add, LinearIsometryEquiv.map_smul, LinearIsometryEquiv.map_smul, a1, a3]
  apply Complex.ext <;> simp

variable {a b : ℝ}

/-- (D) the element `z ↦ ± z` or `z ↦ ± z̄` -/
noncomputable def el (p : Bool × Bool) : ℂ ≃ₗᵢ[ℝ] ℂ :=
  (if p.1 then linRefl ((1 : ℝ) : ℂ) else 1) * (if p.2 then linRefl ((1 : ℝ) * Complex.I) else 1)

lemma el_apply (p : Bool × Bool) (z : ℂ) : el p z =
    (if p.2 then -1 else 1) * (if xor p.1 p.2 then conj z else z) := by
  obtain ⟨x, y⟩ := p
  have h1 : ∀ z : ℂ, linRefl 1 z = conj z := fun z => by
    have := linRefl_real one_ne_zero z; rwa [Complex.ofReal_one] at this
  have h2 : ∀ z : ℂ, linRefl Complex.I z = -conj z := fun z => by
    have := linRefl_imag one_ne_zero z; rwa [Complex.ofReal_one, one_mul] at this
  cases x <;> cases y <;>
    simp only [el, Complex.ofReal_one, one_mul, ite_true, ite_false, Bool.false_eq_true, mul_one,
      Bool.xor_false, Bool.xor_true, Bool.not_true, Bool.not_false, LinearIsometryEquiv.coe_mul,
      Function.comp_apply, h1, h2, map_neg, Complex.conj_conj, neg_mul]
  rfl

lemma el_injective : Function.Injective el := by
  intro p q h
  have h1 := congrArg (fun f : ℂ ≃ₗᵢ[ℝ] ℂ => f 1) h
  have h2 := congrArg (fun f : ℂ ≃ₗᵢ[ℝ] ℂ => f Complex.I) h
  simp only [el_apply] at h1 h2
  obtain ⟨x, y⟩ := p
  obtain ⟨x', y'⟩ := q
  cases x <;> cases y <;> cases x' <;> cases y' <;>
    first | rfl | (exfalso; norm_num [Complex.ext_iff] at h1; done) |
      (exfalso; norm_num [Complex.ext_iff] at h2)

/-- the reflection group of a rectangle -/
lemma reflGroup_rect (ha : 0 < a) (hb : 0 < b) :
    ((Table.rect a b).reflGroup : Set (ℂ ≃ₗᵢ[ℝ] ℂ)) = range el := by
  have e1 : (⟨a, 0⟩ : ℂ) - ⟨0, 0⟩ = (a : ℂ) := by apply Complex.ext <;> simp
  have e2 : (⟨a, b⟩ : ℂ) - ⟨a, 0⟩ = (b : ℂ) * Complex.I := by apply Complex.ext <;> simp
  have e3 : (⟨0, b⟩ : ℂ) - ⟨a, b⟩ = ((-a : ℝ) : ℂ) := by apply Complex.ext <;> simp
  have e4 : (⟨0, 0⟩ : ℂ) - ⟨0, b⟩ = ((-b : ℝ) : ℂ) * Complex.I := by apply Complex.ext <;> simp
  have hR : ∀ r : ℝ, r ≠ 0 → linRefl (r : ℂ) = el (true, false) := fun r hr =>
    LinearIsometryEquiv.ext fun z => by rw [linRefl_real hr, el_apply]; simp
  have hI : ∀ r : ℝ, r ≠ 0 → linRefl (r * Complex.I) = el (false, true) := fun r hr =>
    LinearIsometryEquiv.ext fun z => by rw [linRefl_imag hr, el_apply]; simp
  have hmul : ∀ p q, el p * el q = el (xor p.1 q.1, xor p.2 q.2) := fun p q =>
    LinearIsometryEquiv.ext fun z => by
      obtain ⟨x, y⟩ := p
      obtain ⟨x', y'⟩ := q
      rw [LinearIsometryEquiv.coe_mul, Function.comp_apply, el_apply, el_apply, el_apply]
      cases x <;> cases y <;> cases x' <;> cases y' <;> simp
  have hone : el (false, false) = 1 := by simp [el]
  apply Set.Subset.antisymm
  · intro g hg
    replace hg : g ∈ (Table.rect a b).reflGroup := hg
    unfold Table.reflGroup at hg
    induction hg using Subgroup.closure_induction with
    | mem x hx =>
      obtain ⟨e, he, rfl⟩ := hx
      simp only [Table.rect, Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl | rfl | rfl
      · rw [e1, hR a ha.ne']; exact mem_range_self _
      · rw [e2, hI b hb.ne']; exact mem_range_self _
      · rw [e3, hR (-a) (neg_ne_zero.2 ha.ne')]; exact mem_range_self _
      · rw [e4, hI (-b) (neg_ne_zero.2 hb.ne')]; exact mem_range_self _
    | one => exact ⟨_, hone⟩
    | mul x y _ _ hx hy =>
      obtain ⟨p, rfl⟩ := hx
      obtain ⟨q, rfl⟩ := hy
      exact ⟨_, (hmul p q).symm⟩
    | inv x _ hx =>
      obtain ⟨p, rfl⟩ := hx
      refine ⟨p, (inv_eq_of_mul_eq_one_left ?_).symm⟩
      rw [hmul]; simpa using hone
  · have h1 : el (true, false) ∈ (Table.rect a b).reflGroup := by
      rw [← hR a ha.ne', ← e1]
      exact (Table.rect a b).linRefl_mem (e := (⟨0, 0⟩, ⟨a, 0⟩)) (by simp [Table.rect])
    have h2 : el (false, true) ∈ (Table.rect a b).reflGroup := by
      rw [← hI b hb.ne', ← e2]
      exact (Table.rect a b).linRefl_mem (e := (⟨a, 0⟩, ⟨a, b⟩)) (by simp [Table.rect])
    rintro _ ⟨⟨x, y⟩, rfl⟩
    cases x <;> cases y
    · rw [hone]; exact one_mem _
    · exact h2
    · exact h1
    · have := mul_mem h1 h2
      rw [hmul] at this; exact this

/-- "For an `a × b` rectangle, `|G_Q| = 4`" (tex 360) -/
theorem groupOrder_rect (ha : 0 < a) (hb : 0 < b) : (Table.rect a b).groupOrder = 4 := by
  have h1 : Nat.card (Table.rect a b).reflGroup = (range el).ncard := by
    rw [← reflGroup_rect ha hb]; rfl
  rw [Table.groupOrder, h1, ← image_univ, ncard_image_of_injective _ el_injective, ncard_univ]
  simp

lemma area_rect (ha : 0 < a) (hb : 0 < b) : (Table.rect a b).area = a * b := by
  have h : volume (Ioo 0 a ×ℂ Ioo 0 b) = ENNReal.ofReal a * ENNReal.ofReal b := by
    have h1 := Complex.volume_preserving_equiv_real_prod.measure_preimage
      ((measurableSet_Ioo (a := (0 : ℝ)) (b := a)).prod
        (measurableSet_Ioo (a := (0 : ℝ)) (b := b))).nullMeasurableSet
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo, Real.volume_Ioo, sub_zero,
      sub_zero] at h1
    exact h1
  change (volume (Ioo 0 a ×ℂ Ioo 0 b)).toReal = _
  rw [h, ENNReal.toReal_mul, ENNReal.toReal_ofReal ha.le, ENNReal.toReal_ofReal hb.le]

/-- **the value of the formula for `C_Q`** at `c_cyl = 6/π²` (tex 360–363, 5603–5613) -/
theorem CQ_rect (ha : 0 < a) (hb : 0 < b) :
    CQ (Table.rect a b) (ENNReal.ofReal (6 / π ^ 2)) = 3 / (8 * π * a * b) := by
  have hπ := Real.pi_pos
  rw [CQ, groupOrder_rect ha hb, area_rect ha hb, ENNReal.toReal_ofReal (by positivity)]
  push_cast; field_simp; ring

/-- **`N_Q(R)/R² → C_Q` for the rectangle**, with the value of `c_cyl(μ_{X_Q})` of the paper; proved
by counting coprime pairs -/
theorem rect_tendsto_CQ (ha : 0 < a) (hb : 0 < b) :
    Tendsto (fun R => ((Table.rect a b).N R : ℝ) / R ^ 2) atTop
      (𝓝 (CQ (Table.rect a b) (ENNReal.ofReal (6 / π ^ 2)))) := by
  rw [CQ_rect ha hb]; exact Rect.rect_asymptotic ha hb

end Sat18Cnt
end RationalBilliards
