/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Basic.HyperplaneVolumes
import PaperLib.Dynamics.HomogeneousTeichmullerRigidity.EskinMirzakhaniMohammadi

/-!
# Proposition 6.1 as the length test of Lemma 8.8

The squared hyperplane volume of a pencil is a squared Euclidean norm (`exists_hypVol_factor`), so
Proposition 6.1 gives operators on Euclidean space with the length test (`exists_Tq_of_hypVol`).
Paper: tex 3496–3560, 3541–3550.
-/

open MeasureTheory Set Filter Matrix ProbabilityTheory Topology Metric
open scoped ENNReal NNReal MatrixGroups

namespace RationalBilliards
namespace Sat8OrigTwoInt

/-- a symmetric matrix with nonnegative quadratic form is a Gram matrix -/
theorem exists_transpose_mul_self_eq {k : ℕ} (Q : Matrix (Fin k) (Fin k) ℝ)
    (hsym : Q.transpose = Q) (hpsd : ∀ x : Fin k → ℝ, 0 ≤ x ⬝ᵥ Q *ᵥ x) :
    ∃ B : Matrix (Fin k) (Fin k) ℝ, B.transpose * B = Q := by
  have hA : Q.IsHermitian := by
    unfold Matrix.IsHermitian
    rw [Matrix.conjTranspose_eq_transpose_of_trivial]
    exact hsym
  have hP : Q.PosSemidef := Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hA
    (fun x => by simpa using hpsd x)
  obtain ⟨U, hU⟩ : ∃ U : Matrix (Fin k) (Fin k) ℝ,
      U = (hA.eigenvectorUnitary : Matrix (Fin k) (Fin k) ℝ) := ⟨_, rfl⟩
  obtain ⟨σ, hσ⟩ : ∃ σ : Fin k → ℝ, σ = hA.eigenvalues := ⟨_, rfl⟩
  have hspec : Q = U * Matrix.diagonal σ * U.transpose := by
    have h := hA.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply, ← hU, Matrix.star_eq_conjTranspose,
      RCLike.ofReal_real_eq_id, Function.id_comp, ← hσ] at h
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using h
  have hnn : ∀ i, 0 ≤ σ i := fun i => by
    rw [hσ]
    exact hP.eigenvalues_nonneg i
  refine ⟨Matrix.diagonal (fun i => Real.sqrt (σ i)) * U.transpose, ?_⟩
  rw [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.diagonal_transpose, hspec,
    Matrix.mul_assoc, ← Matrix.mul_assoc (Matrix.diagonal _) (Matrix.diagonal _),
    Matrix.diagonal_mul_diagonal, ← Matrix.mul_assoc]
  congr 3
  funext i
  exact Real.mul_self_sqrt (hnn i)

/-- **the squared hyperplane volume is a squared Euclidean norm** -/
theorem exists_hypVol_factor {d k : ℕ} (M : Matrix (Fin d) (Fin k) ℝ) :
    ∃ B : Matrix (Fin k) (Fin k) ℝ, ∀ φ, hypVolSq M φ = (B *ᵥ φ) ⬝ᵥ (B *ᵥ φ) := by
  obtain ⟨B, hB⟩ := exists_transpose_mul_self_eq (M.transpose * M).adjugate
    (by rw [Matrix.adjugate_transpose, Matrix.transpose_mul, Matrix.transpose_transpose])
    (fun x => hypVolSq_nonneg M x)
  refine ⟨B, fun φ => ?_⟩
  rw [hypVolSq, ← hB, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]

private lemma norm_le_sqrt_mul_sup {k : ℕ} (v : EuclideanSpace ℝ (Fin k)) :
    ‖v‖ ≤ Real.sqrt k * ‖v.ofLp‖ := by
  have h1 : ‖v‖ ^ 2 ≤ (k : ℝ) * ‖v.ofLp‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    calc ∑ i, v i ^ 2 ≤ ∑ _i : Fin k, ‖v.ofLp‖ ^ 2 := by
          refine Finset.sum_le_sum fun i _ => ?_
          have h := norm_le_pi_norm v.ofLp i
          rw [Real.norm_eq_abs] at h
          have h0 : 0 ≤ |v.ofLp i| := abs_nonneg _
          calc v i ^ 2 = |v.ofLp i| ^ 2 := (sq_abs _).symm
            _ ≤ ‖v.ofLp‖ ^ 2 := pow_le_pow_left₀ h0 h 2
      _ = (k : ℝ) * ‖v.ofLp‖ ^ 2 := by simp
  have h2 : 0 ≤ Real.sqrt k * ‖v.ofLp‖ := mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)
  refine abs_le_of_sq_le_sq' ?_ h2 |>.2
  rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  exact h1

/-- **Proposition 6.1 read as the length test of Lemma 8.8** (algebra and measure theory): if for
every pencil `v + s w` with `‖v‖_∞ + ‖w‖_∞ = 1` the set of `s ∈ [-1, 1]` where the squared
hyperplane volume `hypVolSq (M s) (v + s w)` is `< a` has length `≤ δ` (the conclusion of
`TwoIntervalFinal.two_interval` at a good point, `a = e^{2(Λ_l R - D m)}`), then the operators
`T s = c · B_s` on Euclidean space, with `‖B_s x‖² = hypVolSq (M s) x` (`exists_hypVol_factor`),
satisfy the length test for Euclidean pencils at the threshold `θ` with `k θ² ≤ c² a` (the passage
from the sup norms of Proposition 6.1 to the Euclidean norm costs the factor `√k`). -/
theorem exists_Tq_of_hypVol {d k : ℕ} (Mσ : ℝ → Matrix (Fin d) (Fin k) ℝ) {a c θ δ : ℝ}
    (hc : 0 < c) (hθ : (k : ℝ) * θ ^ 2 ≤ c ^ 2 * a)
    (h2 : ∀ v w : Fin k → ℝ, ‖v‖ + ‖w‖ = 1 →
      (volume {s : ℝ | s ∈ Icc (-1 : ℝ) 1 ∧ hypVolSq (Mσ s) (v + s • w) < a}).toReal ≤ δ) :
    ∃ Tq : ℝ → EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin k),
      (∀ s x, ‖Tq s x‖ ^ 2 = c ^ 2 * hypVolSq (Mσ s) x.ofLp) ∧
      ∀ v u : EuclideanSpace ℝ (Fin k), ‖v‖ + ‖u‖ = 1 →
        volume {σ' : ℝ | σ' ∈ Icc (-1 : ℝ) 1 ∧ ‖Tq σ' (v + σ' • u)‖ < θ} ≤ ENNReal.ofReal δ := by
  choose B hB using fun s => exists_hypVol_factor (Mσ s)
  let Tq : ℝ → EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin k) := fun s =>
    c • LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin (B s))
  have hTq : ∀ s x, ‖Tq s x‖ ^ 2 = c ^ 2 * hypVolSq (Mσ s) x.ofLp := by
    intro s x
    have e : ∀ i, (Tq s x) i = c * (B s *ᵥ x.ofLp) i := fun i => by
      simp [Tq, Matrix.toEuclideanLin]
    rw [hB s, EuclideanSpace.real_norm_sq_eq, dotProduct, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [e i]; ring
  refine ⟨Tq, hTq, fun v u hvu => ?_⟩
  set s := ‖v.ofLp‖ + ‖u.ofLp‖ with hs
  have hks : 1 ≤ Real.sqrt k * s := by
    rw [← hvu, hs, mul_add]
    exact add_le_add (norm_le_sqrt_mul_sup v) (norm_le_sqrt_mul_sup u)
  have hs0 : 0 < s := by
    by_contra h
    push Not at h
    have : Real.sqrt k * s ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Real.sqrt_nonneg _) h
    linarith
  have hk2 : 1 ≤ (k : ℝ) * s ^ 2 := by
    have h := pow_le_pow_left₀ zero_le_one hks 2
    rwa [one_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)] at h
  have hsub : {σ' : ℝ | σ' ∈ Icc (-1 : ℝ) 1 ∧ ‖Tq σ' (v + σ' • u)‖ < θ} ⊆
      {σ' : ℝ | σ' ∈ Icc (-1 : ℝ) 1 ∧
        hypVolSq (Mσ σ') (s⁻¹ • v.ofLp + σ' • (s⁻¹ • u.ofLp)) < a} := by
    rintro σ' ⟨hσ, hlt⟩
    refine ⟨hσ, ?_⟩
    have e : s⁻¹ • v.ofLp + σ' • (s⁻¹ • u.ofLp) = s⁻¹ • (v + σ' • u).ofLp := by
      simp only [WithLp.ofLp_add, WithLp.ofLp_smul, smul_add, smul_comm σ' s⁻¹]
    rw [e, hypVolSq_smul]
    have hq : c ^ 2 * hypVolSq (Mσ σ') (v + σ' • u).ofLp < θ ^ 2 := by
      rw [← hTq]
      exact pow_lt_pow_left₀ hlt (norm_nonneg _) two_ne_zero
    have hθ2 : θ ^ 2 ≤ c ^ 2 * a * s ^ 2 := by
      calc θ ^ 2 ≤ θ ^ 2 * ((k : ℝ) * s ^ 2) := le_mul_of_one_le_right (sq_nonneg _) hk2
        _ = (k * θ ^ 2) * s ^ 2 := by ring
        _ ≤ (c ^ 2 * a) * s ^ 2 := mul_le_mul_of_nonneg_right hθ (sq_nonneg _)
    have hc2 : 0 < c ^ 2 := pow_pos hc 2
    have hs2 : 0 < s ^ 2 := pow_pos hs0 2
    rw [inv_pow]
    rw [inv_mul_lt_iff₀ hs2]
    have : hypVolSq (Mσ σ') (v + σ' • u).ofLp < θ ^ 2 / c ^ 2 := by
      rw [lt_div_iff₀ hc2]; linarith
    calc hypVolSq (Mσ σ') (v + σ' • u).ofLp < θ ^ 2 / c ^ 2 := this
      _ ≤ s ^ 2 * a := by
        rw [div_le_iff₀ hc2]; nlinarith
  have hnorm : ‖s⁻¹ • v.ofLp‖ + ‖s⁻¹ • u.ofLp‖ = 1 := by
    rw [norm_smul, norm_smul, ← mul_add, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hs0), ← hs,
      inv_mul_cancel₀ hs0.ne']
  have hfin : volume {σ' : ℝ | σ' ∈ Icc (-1 : ℝ) 1 ∧
      hypVolSq (Mσ σ') (s⁻¹ • v.ofLp + σ' • (s⁻¹ • u.ofLp)) < a} ≠ ⊤ :=
    ne_top_of_le_ne_top (by simp) (measure_mono (fun x hx => hx.1 : {σ' : ℝ | σ' ∈ Icc (-1 : ℝ) 1 ∧
      hypVolSq (Mσ σ') (s⁻¹ • v.ofLp + σ' • (s⁻¹ • u.ofLp)) < a} ⊆ Icc (-1 : ℝ) 1))
  calc volume {σ' : ℝ | σ' ∈ Icc (-1 : ℝ) 1 ∧ ‖Tq σ' (v + σ' • u)‖ < θ}
      ≤ volume {σ' : ℝ | σ' ∈ Icc (-1 : ℝ) 1 ∧
          hypVolSq (Mσ σ') (s⁻¹ • v.ofLp + σ' • (s⁻¹ • u.ofLp)) < a} := measure_mono hsub
    _ = ENNReal.ofReal (volume {σ' : ℝ | σ' ∈ Icc (-1 : ℝ) 1 ∧
          hypVolSq (Mσ σ') (s⁻¹ • v.ofLp + σ' • (s⁻¹ • u.ofLp)) < a}).toReal :=
        (ENNReal.ofReal_toReal hfin).symm
    _ ≤ ENNReal.ofReal δ := ENNReal.ofReal_le_ofReal (h2 _ _ hnorm)

end Sat8OrigTwoInt
end RationalBilliards
