/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec14_Billiards.Examples

/-!
# Rationality of tables with horizontal and vertical sides

If every side of a table is horizontal or vertical, the group `G_Q` is contained in the Klein
four-group `{1, z ↦ z̄, z ↦ -z̄, -1}`, so `Q` is rational. This applies to the rectangle and
to the L-shaped tables `Q(a, b)` (Remark 1.5 (3), (4)). Everything here is proved.
-/

open Complex ComplexConjugate

namespace RationalBilliards

/-- A reflection is determined by a vector `u` it fixes and a vector `w` it negates,
when `u, w` form a real basis `1, I` up to real factors. -/
lemma linRefl_eq_of (d : ℂ) (f : ℂ ≃ₗᵢ[ℝ] ℂ) (h1 : linRefl d 1 = f 1) (hI : linRefl d I = f I)
    (z : ℂ) : linRefl d z = f z := by
  have hz : z = (z.re : ℝ) • (1 : ℂ) + (z.im : ℝ) • I := by
    apply Complex.ext <;> simp
  rw [hz, map_add, map_add, map_smul, map_smul, map_smul, map_smul, h1, hI]

/-- Reflection in a horizontal line: `z ↦ z̄`. -/
lemma linRefl_ofReal (x : ℝ) (hx : x ≠ 0) (z : ℂ) : linRefl (x : ℂ) z = conj z := by
  refine linRefl_eq_of (x : ℂ) Complex.conjLIE ?_ ?_ z
  · have hmem : (1 : ℂ) ∈ Submodule.span ℝ {(x : ℂ)} := by
      rw [Submodule.mem_span_singleton]
      exact ⟨x⁻¹, by rw [Complex.real_smul, ← Complex.ofReal_mul, inv_mul_cancel₀ hx,
        Complex.ofReal_one]⟩
    rw [linRefl, Submodule.reflection_mem_subspace_eq_self hmem]; simp
  · have hmem : I ∈ (Submodule.span ℝ {(x : ℂ)})ᗮ := by
      rw [Submodule.mem_orthogonal_singleton_iff_inner_right, Complex.inner]; simp
    rw [linRefl, Submodule.reflection_mem_subspace_orthogonalComplement_eq_neg hmem]; simp

/-- Reflection in a vertical line: `z ↦ -z̄`. -/
lemma linRefl_ofReal_mul_I (x : ℝ) (hx : x ≠ 0) (z : ℂ) :
    linRefl ((x : ℂ) * I) z = -conj z := by
  have := linRefl_eq_of ((x : ℂ) * I)
    (Complex.conjLIE.trans (LinearIsometryEquiv.neg ℝ)) ?_ ?_ z
  · simpa using this
  · have hmem : (1 : ℂ) ∈ (Submodule.span ℝ {(x : ℂ) * I})ᗮ := by
      rw [Submodule.mem_orthogonal_singleton_iff_inner_right, Complex.inner]; simp
    rw [linRefl, Submodule.reflection_mem_subspace_orthogonalComplement_eq_neg hmem]; simp
  · have hmem : I ∈ Submodule.span ℝ {(x : ℂ) * I} := by
      rw [Submodule.mem_span_singleton]
      exact ⟨x⁻¹, by rw [Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul,
        inv_mul_cancel₀ hx, Complex.ofReal_one, one_mul]⟩
    rw [linRefl, Submodule.reflection_mem_subspace_eq_self hmem]; simp

/-- `z ↦ z̄` as a linear isometry equivalence. -/
noncomputable abbrev cnj : ℂ ≃ₗᵢ[ℝ] ℂ := Complex.conjLIE

/-- `z ↦ -z̄`. -/
noncomputable abbrev ncnj : ℂ ≃ₗᵢ[ℝ] ℂ := Complex.conjLIE.trans (LinearIsometryEquiv.neg ℝ)

/-- `z ↦ -z`. -/
noncomputable abbrev nid : ℂ ≃ₗᵢ[ℝ] ℂ := LinearIsometryEquiv.neg ℝ

/-- The Klein four-group `{1, z̄, -z̄, -1}`, as a set. -/
noncomputable def klein : Set (ℂ ≃ₗᵢ[ℝ] ℂ) := {1, cnj, ncnj, nid}

lemma klein_mul_mem {f g : ℂ ≃ₗᵢ[ℝ] ℂ} (hf : f ∈ klein) (hg : g ∈ klein) : f * g ∈ klein := by
  simp only [klein, Set.mem_insert_iff, Set.mem_singleton_iff] at hf hg ⊢
  rcases hf with rfl | rfl | rfl | rfl <;> rcases hg with rfl | rfl | rfl | rfl <;>
    first
    | (left; ext1 z; simp; done)
    | (right; left; ext1 z; simp; done)
    | (right; right; left; ext1 z; simp; done)
    | (right; right; right; ext1 z; simp)

lemma klein_inv_mem {f : ℂ ≃ₗᵢ[ℝ] ℂ} (hf : f ∈ klein) : f⁻¹ ∈ klein := by
  have : f * f = 1 := by
    simp only [klein, Set.mem_insert_iff, Set.mem_singleton_iff] at hf
    rcases hf with rfl | rfl | rfl | rfl <;> ext1 z <;> simp
  have hinv : f⁻¹ = f := by
    rw [inv_eq_iff_mul_eq_one]; exact this
  rw [hinv]; exact hf

/-- A table all of whose sides are horizontal or vertical (and nondegenerate) is rational. -/
theorem Table.isRational_of_axisParallel (Q : Table)
    (h : ∀ e ∈ Q.sides, (∃ x : ℝ, x ≠ 0 ∧ e.2 - e.1 = x) ∨ (∃ x : ℝ, x ≠ 0 ∧ e.2 - e.1 = x * I)) :
    Q.IsRational := by
  have hsub : (Q.reflGroup : Set (ℂ ≃ₗᵢ[ℝ] ℂ)) ⊆ klein := by
    intro f hf
    induction hf using Subgroup.closure_induction with
    | mem r hr =>
      obtain ⟨e, he, rfl⟩ := hr
      rcases h e he with ⟨x, hx, hd⟩ | ⟨x, hx, hd⟩
      · rw [hd]
        have : linRefl (x : ℂ) = cnj := by ext1 z; exact linRefl_ofReal x hx z
        rw [this]; simp [klein]
      · rw [hd]
        have : linRefl ((x : ℂ) * I) = ncnj := by
          ext1 z; rw [linRefl_ofReal_mul_I x hx z]; simp
        rw [this]; simp [klein]
    | one => simp [klein]
    | mul f g _ _ hf hg => exact klein_mul_mem hf hg
    | inv f _ hf => exact klein_inv_mem hf
  have hfin : klein.Finite := by
    simp only [klein]; exact Set.toFinite _
  exact hfin.subset hsub

/-- The rectangle is rational. -/
theorem Table.rect_isRational (a b : ℝ) (ha : 0 < a) (hb : 0 < b) : (Table.rect a b).IsRational := by
  apply Table.isRational_of_axisParallel
  intro e he
  simp only [Table.rect, Finset.mem_insert, Finset.mem_singleton] at he
  rcases he with rfl | rfl | rfl | rfl
  · left; exact ⟨a, ha.ne', by apply Complex.ext <;> simp⟩
  · right; exact ⟨b, hb.ne', by apply Complex.ext <;> simp⟩
  · left; exact ⟨-a, by linarith, by apply Complex.ext <;> simp⟩
  · right; exact ⟨-b, by linarith, by apply Complex.ext <;> simp⟩

/-- The L-shaped table `Q(a, b)` is rational for `0 < a, b < 1`. -/
theorem Table.LShape_isRational (a b : ℝ) (ha : 0 < a) (ha1 : a < 1) (hb : 0 < b) (hb1 : b < 1) :
    (Table.LShape a b).IsRational := by
  apply Table.isRational_of_axisParallel
  have hA : 0 < b + a * (1 - b) := by nlinarith
  have hs : 0 < Table.lScale a b := by
    unfold Table.lScale; exact div_pos one_pos (Real.sqrt_pos.2 hA)
  intro e he
  simp only [Table.LShape, Finset.mem_insert, Finset.mem_singleton] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl
  · left; exact ⟨Table.lScale a b, hs.ne', by apply Complex.ext <;> simp⟩
  · right; exact ⟨Table.lScale a b * b, by positivity, by apply Complex.ext <;> simp⟩
  · left; exact ⟨Table.lScale a b * a - Table.lScale a b, by nlinarith, by apply Complex.ext <;> simp⟩
  · right; exact ⟨Table.lScale a b - Table.lScale a b * b, by nlinarith, by apply Complex.ext <;> simp⟩
  · left; exact ⟨-(Table.lScale a b * a), by nlinarith, by apply Complex.ext <;> simp⟩
  · right; exact ⟨-Table.lScale a b, by linarith, by apply Complex.ext <;> simp⟩

end RationalBilliards
