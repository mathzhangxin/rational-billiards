/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec08_Matching.LT09_Covectors

/-!
# The length test of the mixed case: the initial normalization

"At every remaining row the absolute covector `Ω(H₀x+ap,·)|_{F(x)}` has norm `≫ e^{-u}` … Finally
`F(x) = P_ℓ(x)^⊥`, with compact norm comparisons" (tex 4381–4392). `exists_dist_le_covCoord`: for
frames `E` in a compact set the distance of `z` to the symplectic complement of the span of `E` is
at most a constant times the norm of `Ω(z, ·)` in the frame.
-/

open Set Matrix Topology

namespace RationalBilliards
namespace Thm18.Sat9Len

open MixedCase

/-- the distance of `z` to `{v : Ω(v, E e_i) = 0 for all i}`, the symplectic complement of the span
of the columns of `E` (`J` the matrix of `Ω`), in the Euclidean norm of the coordinates -/
noncomputable def distPerp {N k : ℕ} (J : Matrix (Fin N) (Fin N) ℝ) (E : Matrix (Fin N) (Fin k) ℝ)
    (z : Fin N → ℝ) : ℝ :=
  sInf {r : ℝ | ∃ v : Fin N → ℝ, (∀ t, v ⬝ᵥ (J *ᵥ (E *ᵥ t)) = 0) ∧ r = eucl (z - v)}

lemma distPerp_le {N k : ℕ} {J : Matrix (Fin N) (Fin N) ℝ} {E : Matrix (Fin N) (Fin k) ℝ}
    {z v : Fin N → ℝ} (hv : ∀ t, v ⬝ᵥ (J *ᵥ (E *ᵥ t)) = 0) : distPerp J E z ≤ eucl (z - v) :=
  csInf_le ⟨0, by rintro r ⟨v, -, rfl⟩; exact eucl_nonneg _⟩ ⟨v, hv, rfl⟩

private lemma eucl_mulVec_le {n k : ℕ} {M : Matrix (Fin n) (Fin k) ℝ} {B : ℝ}
    (hB : ∀ i j, |M i j| ≤ B) (v : Fin k → ℝ) : eucl (M *ᵥ v) ≤ (n : ℝ) * (k * B) * eucl v := by
  rcases isEmpty_or_nonempty (Fin n) with hn | hn
  · have h0 : M *ᵥ v = 0 := by funext i; exact isEmptyElim i
    rw [h0]
    have h1 : eucl (0 : Fin n → ℝ) = 0 := by simp [eucl]
    have h2 : (n : ℝ) = 0 := by
      have := Fin.isEmpty_iff.1 hn; exact_mod_cast this
    rw [h1, h2]; simp
  rcases isEmpty_or_nonempty (Fin k) with hk | hk
  · have h0 : M *ᵥ v = 0 := by funext i; simp [Matrix.mulVec, dotProduct]
    have h1 : eucl (0 : Fin n → ℝ) = 0 := by simp [eucl]
    have h2 : (k : ℝ) = 0 := by
      have := Fin.isEmpty_iff.1 hk; exact_mod_cast this
    rw [h0, h1, h2]; simp
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB hn.some hk.some)
  have hv0 := eucl_nonneg v
  have hve : ∀ i, |v i| ≤ eucl v := fun i => by
    have h := norm_le_pi_norm v i
    rw [Real.norm_eq_abs] at h
    exact h.trans (norm_le_eucl v)
  have hn1 : (1 : ℝ) ≤ n := by
    have : 0 < n := Fin.pos_iff_nonempty.2 hn
    exact_mod_cast this
  have hc : ∀ i, |(M *ᵥ v) i| ≤ k * B * eucl v := fun i => by
    rw [Matrix.mulVec, dotProduct]
    calc _ ≤ ∑ j, |M i j * v j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j : Fin k, B * eucl v := by
          refine Finset.sum_le_sum fun j _ => ?_
          rw [abs_mul]
          exact mul_le_mul (hB i j) (hve j) (abs_nonneg _) hB0
      _ = _ := by simp [mul_assoc]
  refine (eucl_le_iff _ (by positivity)).2 ?_
  rw [dotProduct]
  calc ∑ i, (M *ᵥ v) i * (M *ᵥ v) i ≤ ∑ _i : Fin n, (k * B * eucl v) ^ 2 := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [← abs_mul_abs_self, ← sq]
        exact pow_le_pow_left₀ (abs_nonneg _) (hc i) 2
    _ = n * (k * B * eucl v) ^ 2 := by simp
    _ ≤ n * n * (k * B * eucl v) ^ 2 := by
        refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
        nlinarith
    _ = _ := by ring

/-- **The initial normalization**: `dist(z, F^⊥) ≤ C |Ω(z, ·)|_F|`, uniformly for the flat frames
of a compact set of independent frames (tex 4391–4392) -/
theorem exists_dist_le_covCoord {N k : ℕ} {J : Matrix (Fin N) (Fin N) ℝ}
    (hJ : J.transpose * J = 1) {KE : Set (Fin N → Fin k → ℝ)} (hKE : IsCompact KE)
    (hinj : ∀ E ∈ KE, Function.Injective (Matrix.of E).mulVec) :
    ∃ C : ℝ, 0 < C ∧ ∀ E ∈ KE, ∀ (f : (Fin N → ℝ) →ₗ[ℝ] ℝ) (z : Fin N → ℝ),
      (∀ v, f v = z ⬝ᵥ (J *ᵥ v)) → distPerp J (Matrix.of E) z ≤ C * ‖covCoord f (Matrix.of E)‖ := by
  -- `Mm = J E`, and the matrix `S = Mm (Mmᵀ Mm)⁻¹`
  have hcE : Continuous fun E : Fin N → Fin k → ℝ => (Matrix.of E : Matrix (Fin N) (Fin k) ℝ) :=
    continuous_id
  set Mm : (Fin N → Fin k → ℝ) → Matrix (Fin N) (Fin k) ℝ := fun E => J * Matrix.of E with hMm
  have hcM : Continuous Mm := continuous_const.matrix_mul hcE
  have hdet : ∀ E ∈ KE, ((Mm E).transpose * Mm E).det ≠ 0 := fun E hE => by
    have hu : IsUnit J.det := Matrix.isUnit_det_of_left_inverse hJ
    exact (gramDet_mul_left_pos hu (hinj E hE)).ne'
  have hcG : Continuous fun E => (Mm E).transpose * Mm E := hcM.matrix_transpose.matrix_mul hcM
  have hcS : ContinuousOn (fun E => Mm E * ((Mm E).transpose * Mm E)⁻¹) KE := by
    have h1 : ContinuousOn (fun E => ((Mm E).transpose * Mm E).det⁻¹) KE :=
      hcG.matrix_det.continuousOn.inv₀ hdet
    have h2 : ContinuousOn (fun E => ((Mm E).transpose * Mm E).det⁻¹ •
        ((Mm E).transpose * Mm E).adjugate) KE := h1.smul hcG.matrix_adjugate.continuousOn
    have h3 : ContinuousOn (fun E => ((Mm E).transpose * Mm E)⁻¹) KE := by
      refine h2.congr fun E _ => ?_
      rw [Matrix.inv_def, Ring.inverse_eq_inv']
    rw [continuousOn_iff_continuous_domRestrict] at h3 ⊢
    exact (hcM.comp continuous_subtypeVal).matrix_mul h3
  have hent : ∀ i j, ∃ B, ∀ E ∈ KE, ‖(Mm E * ((Mm E).transpose * Mm E)⁻¹) i j‖ ≤ B := fun i j =>
    hKE.exists_bound_of_continuousOn (Continuous.comp_continuousOn
      (g := fun S : Matrix (Fin N) (Fin k) ℝ => S i j)
      ((continuous_apply j).comp (continuous_apply i)) hcS)
  choose Bb hBb using hent
  set B := ∑ i, ∑ j, |Bb i j| with hB
  have hB0 : 0 ≤ B := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hBe : ∀ E ∈ KE, ∀ i j, |(Mm E * ((Mm E).transpose * Mm E)⁻¹) i j| ≤ B := by
    intro E hE i j
    have h1 := hBb i j E hE
    rw [Real.norm_eq_abs] at h1
    refine h1.trans ((le_abs_self _).trans ?_)
    exact (Finset.single_le_sum (f := fun j => |Bb i j|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ j)).trans (Finset.single_le_sum (f := fun i => ∑ j, |Bb i j|)
        (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ i))
  refine ⟨(N : ℝ) * (k * B) + 1, by positivity, fun E hE f z hf => ?_⟩
  set S := Mm E * ((Mm E).transpose * Mm E)⁻¹ with hS
  set c := (covCoord f (Matrix.of E)).ofLp with hc
  -- the coordinates are `Mmᵀ z`
  have hcz : c = (Mm E).transpose *ᵥ z := by
    funext i
    change f (Matrix.of E *ᵥ Pi.single i 1) = _
    rw [hf, Matrix.mulVec_mulVec, Matrix.mulVec_single_one, dotProduct_comm]
    rfl
  set v := z - S *ᵥ c with hv
  have hu : IsUnit ((Mm E).transpose * Mm E).det := (hdet E hE).isUnit
  have hMv : (Mm E).transpose *ᵥ v = 0 := by
    rw [hv, Matrix.mulVec_sub, ← hcz, Matrix.mulVec_mulVec, hS, ← Matrix.mul_assoc,
      Matrix.mul_nonsing_inv _ hu, Matrix.one_mulVec, sub_self]
  have hperp : ∀ t, v ⬝ᵥ (J *ᵥ (Matrix.of E *ᵥ t)) = 0 := fun t => by
    rw [Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
    change ((Mm E).transpose *ᵥ v) ⬝ᵥ t = 0
    rw [hMv, zero_dotProduct]
  have e1 : z - v = S *ᵥ c := by rw [hv]; abel
  have e2 : eucl c = ‖covCoord f (Matrix.of E)‖ := by rw [eucl_eq_norm]
  have h0 := norm_nonneg (covCoord f (Matrix.of E))
  calc distPerp J (Matrix.of E) z ≤ eucl (z - v) := distPerp_le hperp
    _ ≤ (N : ℝ) * (k * B) * eucl c := by rw [e1]; exact eucl_mulVec_le (hBe E hE) c
    _ ≤ _ := by rw [e2]; linarith

end Thm18.Sat9Len
end RationalBilliards
