/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Axioms.ExternalCited
import RationalBilliards.Sec11_Relative.FlatBundle
import RationalBilliards.Lyapunov.ErgodicTheoremStatement

/-!
# The relative cocycle: dimensions and integrability

A matrix with `Jᵀ = -J`, `Jᵀ J = 1` has even size (`even_of_anti`), so `dim B` is even;
`log⁺ sys⁻¹` is integrable ([NRW20, Theorem 2.3]; `integrable_logSysInv_pos`); the inverse of the
cocycle matrix is the cocycle of the inverse (`relM_inv`). So the multiplicative ergodic theorem
applies to the relative cocycle.
-/

open MeasureTheory Filter Topology Set Matrix
open scoped ENNReal NNReal MatrixGroups

namespace RationalBilliards
namespace Sat6

open Dynamics Moduli Thm18 StageRelV6 Ruelle79

/-- a square matrix `J` with `Jᵀ = -J`, `Jᵀ J = 1` has even size -/
theorem even_of_anti {n : ℕ} (J : Matrix (Fin n) (Fin n) ℝ) (h1 : Jᵀ = -J) (h2 : Jᵀ * J = 1) :
    Even n := by
  have hd : J.det ≠ 0 := by
    intro h0
    have := congrArg Matrix.det h2
    rw [Matrix.det_mul, h0, mul_zero, Matrix.det_one] at this
    exact zero_ne_one this
  have h3 : J.det = (-1) ^ n * J.det := by
    have := congrArg Matrix.det h1
    rwa [Matrix.det_transpose, Matrix.det_neg, Fintype.card_fin] at this
  by_contra hn
  rw [Nat.not_even_iff_odd] at hn
  rw [hn.neg_one_pow] at h3
  exact hd (by linarith)

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)}

/-- the dimension count `n + d₀ = dim 𝓑` (tex 4541), `n = dim B / 2`, `d₀ = n + r` -/
theorem dim_count (V : VModel) :
    (V.N - 2) / 2 + ((V.N - 2) / 2 + V.r) = V.N - 2 + V.r := by
  obtain ⟨k, hk⟩ := even_of_anti V.Jb V.Jb_anti V.Jb_orth
  omega

/-- the operator bound of Lemma 5.2 bounds `log⁺` of the entry norm -/
theorem logPlusNorm_rel_le {G : Cover (g := g) (κ := κ) μ} {ℓr : unitAreaLocus A → ℝ} {C₁ q₁ : ℝ}
    (hq₁ : 0 ≤ q₁)
    (hMg : ∀ (h : SL(2, ℝ)), ∀ z ∈ G.good, ∀ w : Vrel G,
      ‖relArel G h z w‖ ≤ C₁ * Real.exp (q₁ * ℓr z) * RelFlat.sz h ^ 3 * ‖w‖)
    (h : SL(2, ℝ)) {x : unitAreaLocus A} (hx : x ∈ G.good) :
    logPlusNorm (G.relCocycle.M h x) ≤
      Real.log (max 1 (((G.V.N - 2 + G.V.r : ℕ) : ℝ) ^ 2 * (|C₁| * RelFlat.sz h ^ 3))) +
        q₁ * max (ℓr x) 0 := by
  set D := G.V.N - 2 + G.V.r with hD
  set K : ℝ := (D : ℝ) ^ 2 * (|C₁| * RelFlat.sz h ^ 3) with hK
  have hsz : 0 ≤ RelFlat.sz h := by
    unfold RelFlat.sz RelFlat.szM
    exact le_max_of_le_left (le_max_of_le_left (by positivity))
  have hE : 1 ≤ Real.exp (q₁ * max (ℓr x) 0) :=
    Real.one_le_exp (mul_nonneg hq₁ (le_max_right _ _))
  have hent : ∀ i j, |G.relCocycle.M h x i j| ≤
      (|C₁| * RelFlat.sz h ^ 3) * Real.exp (q₁ * max (ℓr x) 0) := by
    intro i j
    have h1 := hMg h x hx (Pi.single j 1)
    rw [relArel_apply] at h1
    have h2 : |G.relCocycle.M h x i j| ≤ ‖G.relCocycle.M h x *ᵥ Pi.single j 1‖ := by
      have := norm_le_pi_norm (G.relCocycle.M h x *ᵥ Pi.single j 1) i
      rwa [Real.norm_eq_abs, show (G.relCocycle.M h x *ᵥ Pi.single j 1) i = G.relCocycle.M h x i j
        from by rw [Matrix.mulVec_single_one]; rfl] at this
    have h3 : ‖(Pi.single j 1 : Vrel G)‖ = 1 := by
      rw [Pi.norm_single, norm_one]
    rw [h3, mul_one] at h1
    refine h2.trans (h1.trans ?_)
    have h4 : Real.exp (q₁ * ℓr x) ≤ Real.exp (q₁ * max (ℓr x) 0) :=
      Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (le_max_left _ _) hq₁)
    calc C₁ * Real.exp (q₁ * ℓr x) * RelFlat.sz h ^ 3
        ≤ |C₁| * Real.exp (q₁ * max (ℓr x) 0) * RelFlat.sz h ^ 3 := by
          refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hsz 3)
          exact mul_le_mul (le_abs_self _) h4 (Real.exp_pos _).le (abs_nonneg _)
      _ = _ := by ring
  have hsum : ∑ i, ∑ j, |G.relCocycle.M h x i j| ≤ K * Real.exp (q₁ * max (ℓr x) 0) := by
    calc ∑ i, ∑ j, |G.relCocycle.M h x i j|
        ≤ ∑ _i : Fin D, ∑ _j : Fin D,
          (|C₁| * RelFlat.sz h ^ 3) * Real.exp (q₁ * max (ℓr x) 0) :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hent i j
      _ = K * Real.exp (q₁ * max (ℓr x) 0) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hK]
          ring
  have hmax : max 1 (∑ i, ∑ j, |G.relCocycle.M h x i j|) ≤
      max 1 K * Real.exp (q₁ * max (ℓr x) 0) := by
    refine max_le ?_ (hsum.trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
      (Real.exp_pos _).le))
    nlinarith [le_max_left 1 K]
  unfold logPlusNorm
  refine (Real.log_le_log (lt_of_lt_of_le one_pos (le_max_left _ _)) hmax).trans (le_of_eq ?_)
  rw [Real.log_mul (lt_of_lt_of_le one_pos (le_max_left _ _)).ne' (Real.exp_pos _).ne',
    Real.log_exp]

/-- `log⁺ sys⁻¹` is `μ`-integrable ([NRW20, Theorem 2.3]) -/
theorem integrable_logSysInv_pos (hg : 2 ≤ g) (hκ : ∀ i, 1 ≤ κ i) (𝔐 : SurfaceModel g κ A)
    (hμ : IsAffineInvariantMeasure (abelianPeriodDim g m) A μ)
    (herg : ErgodicSMul SL(2, ℝ) (unitAreaLocus A) μ) :
    Integrable (fun x => max (𝔐.logSysInv x) 0) μ := by
  have hm : Measurable 𝔐.logSysInv := by
    simpa [SL2.aSL_zero] using 𝔐.measurable_logSysInv_smul hg hκ 0
  refine ⟨(hm.max measurable_const).aestronglyMeasurable, ?_⟩
  refine lt_of_le_of_lt (lintegral_mono fun x => ?_)
    (NRW20.systole_integrable hg hκ 𝔐 μ hμ herg 1 le_rfl one_lt_two).lt_top
  refine le_trans ?_ (𝔐.ofReal_exp_logSysInv_le x)
  rw [one_mul, Real.eNorm_eq_ofReal (le_max_right _ _)]
  refine ENNReal.ofReal_le_ofReal (max_le ?_ (Real.exp_pos _).le)
  linarith [Real.add_one_le_exp (𝔐.logSysInv x)]

variable {𝔐 : SurfaceModel g κ A}

/-- the inverse matrix is the cocycle of the inverse element at the image point -/
theorem relM_inv (G : Cover (g := g) (κ := κ) μ) (h : SL(2, ℝ)) (x : unitAreaLocus A) :
    (G.relCocycle.M h x)⁻¹ = G.relCocycle.M h⁻¹ (h • x) := by
  refine Matrix.inv_eq_left_inv ?_
  rw [← RelCocycle.M_mul, inv_mul_cancel, RelCocycle.M_one]

end Sat6
end RationalBilliards
