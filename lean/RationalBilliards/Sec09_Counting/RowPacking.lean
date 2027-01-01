/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Basic.SingularPlanes
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Row packing (Lemma 9.4): the linear-algebra and measure core

Lemma 9.4 of the paper bounds the number of candidates `(A_i, next row bin)` whose rows `y_i`
lie near a common affine `m`-plane `b + R`.  The proof is a volume packing argument inside the
plane, and this file formalizes it in coordinates.

Vectors are functions `Fin d → ℝ`, Euclidean lengths are expressed through `dotProduct`
(`eucl v = sqrt (v ⬝ᵥ v)`; the default sup norm of `Fin d → ℝ` is never used), the plane `R` is
the range of a frame `P : Matrix (Fin d) (Fin m) ℝ` with orthonormal columns, and volumes in
the plane are Lebesgue volumes in the parameter space `Fin m → ℝ`.

* `card_mul_le_of_multiplicity`: the abstract packing bound.  Finitely many measurable sets of
  measure at least `c` inside `B`, with pointwise multiplicity at most `K`, number at most
  `K μ(B) / c`.
* `volume_ellipsoid`: the volume of `{w : ‖M (w - w₀)‖ ≤ r}` is the volume of the ball of
  radius `r` divided by `sqrt (gramDet M)` (the `m`-dimensional Jacobian of `M`).  The Gram
  matrix `MᵀM` is written as `NᵀN` with `N` square (spectral theorem), and the change of
  variables formula for linear maps is applied to `N`.
* `volume_dotProduct_ball`, `volume_dotProduct_unitBall_pos`, `volume_dotProduct_unitBall_lt_top`:
  scaling, positivity and finiteness of the volume of Euclidean balls.
* `bin`, `card_bins_le`: half-open bins of side `ρ`; points which are pairwise closer than `ρ` in
  every coordinate occupy at most `2 ^ d` bins (the bin indices differ by at most one in each
  coordinate, so they are determined by their parities).
* `row_packing`: the packing bound of Lemma 9.4.  The test sets
  `ℰ_i = {z ∈ b + R : ‖L_i (z - y_i)‖ ≤ a₀ρ}` contain ellipsoids of volume at least
  `v_m (a₀ρ/2)^m / J`, lie in the ball of radius `(C₀ + C a₀)ρ` about `b`, and cover every point
  at most `2 ^ d` times (candidates through a common point have the same matrix, hence distinct
  bins, and their next rows are within `2a₀ρ < ρ` of each other).

**Degenerate cases.**  `C = 0` is allowed in `row_packing`: the inverse bound then forces
`d = 0` (if there is a candidate at all) and the argument goes through unchanged.  `m = 0` is
allowed as well (the plane is a point and the volume is the counting measure of a point).
-/

open Matrix MeasureTheory
open scoped ENNReal

namespace RationalBilliards

/-! ### The abstract packing bound -/

/-- abstract packing: finitely many measurable sets of measure `≥ c` inside a set `B`, with
pointwise multiplicity at most `K`, number at most `K μ(B) / c` -/
theorem card_mul_le_of_multiplicity {X : Type*} [MeasurableSpace X] (μ : Measure X) {ι : Type*}
    (I : Finset ι) (S : ι → Set X) (hS : ∀ i ∈ I, MeasurableSet (S i)) (B : Set X)
    (hB : MeasurableSet B) (hSB : ∀ i ∈ I, S i ⊆ B) (c : ℝ≥0∞) (hc : ∀ i ∈ I, c ≤ μ (S i)) (K : ℕ)
    [∀ x, DecidablePred fun i => x ∈ S i]
    (hK : ∀ x, (I.filter fun i => x ∈ S i).card ≤ K) :
    (I.card : ℝ≥0∞) * c ≤ K * μ B := by
  calc (I.card : ℝ≥0∞) * c = ∑ _i ∈ I, c := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ i ∈ I, μ (S i) := Finset.sum_le_sum hc
    _ = ∑ i ∈ I, ∫⁻ x, (S i).indicator 1 x ∂μ :=
        Finset.sum_congr rfl fun i hi => (lintegral_indicator_one (hS i hi)).symm
    _ = ∫⁻ x, ∑ i ∈ I, (S i).indicator 1 x ∂μ :=
        (lintegral_finsetSum I fun i hi => measurable_one.indicator (hS i hi)).symm
    _ ≤ ∫⁻ x, B.indicator (fun _ => (K : ℝ≥0∞)) x ∂μ := by
        refine lintegral_mono fun x => ?_
        have hsum : ∑ i ∈ I, (S i).indicator (1 : X → ℝ≥0∞) x =
            ((I.filter fun i => x ∈ S i).card : ℝ≥0∞) := by
          simp only [Set.indicator_apply, Pi.one_apply, Finset.sum_boole]
        rw [hsum]
        by_cases hx : x ∈ B
        · rw [Set.indicator_of_mem hx]
          exact_mod_cast hK x
        · have hempty : (I.filter fun i => x ∈ S i) = ∅ :=
            Finset.filter_eq_empty_iff.2 fun i hi hxi => hx (hSB i hi hxi)
          rw [hempty]
          simp
    _ = K * μ B := by rw [lintegral_indicator_const hB]

/-! ### Euclidean lengths through `dotProduct` -/

/-- the Euclidean length of a vector of `ℝ^d` -/
noncomputable def eucl {d : ℕ} (v : Fin d → ℝ) : ℝ := Real.sqrt (v ⬝ᵥ v)

lemma eucl_eq_norm {d : ℕ} (v : Fin d → ℝ) : eucl v = ‖WithLp.toLp 2 v‖ := by
  rw [EuclideanSpace.norm_eq, eucl]
  congr 1
  simp only [dotProduct, Real.norm_eq_abs, sq_abs]
  exact Finset.sum_congr rfl fun i _ => (sq (v i)).symm

lemma dotProduct_self_nonneg' {d : ℕ} (v : Fin d → ℝ) : 0 ≤ v ⬝ᵥ v :=
  Finset.sum_nonneg fun i _ => mul_self_nonneg (v i)

lemma eucl_nonneg {d : ℕ} (v : Fin d → ℝ) : 0 ≤ eucl v := Real.sqrt_nonneg _

/-- the triangle inequality -/
lemma eucl_add_le {d : ℕ} (u v : Fin d → ℝ) : eucl (u + v) ≤ eucl u + eucl v := by
  simp only [eucl_eq_norm, WithLp.toLp_add]
  exact norm_add_le _ _

lemma eucl_neg {d : ℕ} (v : Fin d → ℝ) : eucl (-v) = eucl v := by
  simp only [eucl, neg_dotProduct, dotProduct_neg, neg_neg]

lemma eucl_le_iff {d : ℕ} (v : Fin d → ℝ) {r : ℝ} (hr : 0 ≤ r) :
    eucl v ≤ r ↔ v ⬝ᵥ v ≤ r ^ 2 := Real.sqrt_le_left hr

/-- coordinates are bounded by the Euclidean length -/
lemma abs_apply_le_eucl {d : ℕ} (v : Fin d → ℝ) (k : Fin d) : |v k| ≤ eucl v := by
  refine Real.abs_le_sqrt ?_
  rw [dotProduct, sq]
  exact Finset.single_le_sum (f := fun i => v i * v i) (fun i _ => mul_self_nonneg (v i))
    (Finset.mem_univ k)

/-- the quadratic form of a Gram matrix -/
lemma mulVec_dotProduct_mulVec_self {d m : ℕ} (A : Matrix (Fin d) (Fin m) ℝ) (u : Fin m → ℝ) :
    (A *ᵥ u) ⬝ᵥ (A *ᵥ u) = u ⬝ᵥ ((A.transpose * A) *ᵥ u) := by
  rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec u, Matrix.vecMul_transpose]

/-- a frame with orthonormal columns is an isometry -/
lemma mulVec_dotProduct_mulVec_of_orthonormal {d m : ℕ} {P : Matrix (Fin d) (Fin m) ℝ}
    (hP : P.transpose * P = 1) (w : Fin m → ℝ) : (P *ᵥ w) ⬝ᵥ (P *ᵥ w) = w ⬝ᵥ w := by
  rw [mulVec_dotProduct_mulVec_self, hP, Matrix.one_mulVec]

/-! ### Volumes of ellipsoids and balls -/

/-- a Gram matrix `MᵀM` is the Gram matrix of a square matrix -/
private lemma exists_square_gram {d m : ℕ} (M : Matrix (Fin d) (Fin m) ℝ) :
    ∃ N : Matrix (Fin m) (Fin m) ℝ, N.transpose * N = M.transpose * M := by
  obtain ⟨W, τ, -, hτ, -, hG⟩ := exists_orthogonal_diag_sorted_of_gram M
  refine ⟨Matrix.diagonal (fun i => Real.sqrt (τ i)) * W.transpose, ?_⟩
  have hdiag : Matrix.diagonal (fun i => Real.sqrt (τ i)) *
      Matrix.diagonal (fun i => Real.sqrt (τ i)) = Matrix.diagonal τ := by
    rw [Matrix.diagonal_mul_diagonal]
    congr 1
    funext i
    exact Real.mul_self_sqrt (hτ i)
  rw [hG, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.diagonal_transpose,
    Matrix.mul_assoc, ← Matrix.mul_assoc (Matrix.diagonal _), hdiag, Matrix.mul_assoc]

/-- volume of an ellipsoid `{w : ‖M (w - w₀)‖ ≤ r}` for an injective `M` (`d × m`): its volume
times `sqrt (gramDet M)` is the volume of the Euclidean ball of radius `r` in `ℝ^m` -/
theorem volume_ellipsoid {d m : ℕ} (M : Matrix (Fin d) (Fin m) ℝ) (hM : 0 < gramDet M)
    (w₀ : Fin m → ℝ) (r : ℝ) :
    volume {w : Fin m → ℝ | (M *ᵥ (w - w₀)) ⬝ᵥ (M *ᵥ (w - w₀)) ≤ r ^ 2} *
        ENNReal.ofReal (Real.sqrt (gramDet M)) =
      volume {w : Fin m → ℝ | w ⬝ᵥ w ≤ r ^ 2} := by
  obtain ⟨N, hN⟩ := exists_square_gram M
  have hdet : N.det ^ 2 = gramDet M := by
    rw [gramDet, ← hN, Matrix.det_mul, Matrix.det_transpose, sq]
  have hdet0 : N.det ≠ 0 := by
    intro h
    rw [h] at hdet
    have : gramDet M = 0 := by rw [← hdet]; ring
    exact hM.ne' this
  have habs : Real.sqrt (gramDet M) = |N.det| := by rw [← hdet, Real.sqrt_sq_eq_abs]
  have hset : {w : Fin m → ℝ | (M *ᵥ (w - w₀)) ⬝ᵥ (M *ᵥ (w - w₀)) ≤ r ^ 2} =
      (fun w => w + (-w₀)) ⁻¹' (Matrix.mulVecLin N ⁻¹' {w | w ⬝ᵥ w ≤ r ^ 2}) := by
    ext w
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, Matrix.mulVecLin_apply, ← sub_eq_add_neg]
    rw [mulVec_dotProduct_mulVec_self M, mulVec_dotProduct_mulVec_self N, hN]
  have hdetlin : LinearMap.det (Matrix.mulVecLin N) ≠ 0 := by rwa [Matrix.det_mulVecLin]
  rw [hset, measure_preimage_add_right, Measure.addHaar_preimage_linearMap _ hdetlin,
    Matrix.det_mulVecLin, habs, mul_right_comm, ← ENNReal.ofReal_mul (abs_nonneg _), abs_inv,
    inv_mul_cancel₀ (abs_ne_zero.2 hdet0), ENNReal.ofReal_one, one_mul]

/-- scaling of Euclidean balls -/
theorem volume_dotProduct_ball {m : ℕ} (r : ℝ) (hr : 0 ≤ r) :
    volume {w : Fin m → ℝ | w ⬝ᵥ w ≤ r ^ 2} =
      ENNReal.ofReal (r ^ m) * volume {w : Fin m → ℝ | w ⬝ᵥ w ≤ 1} := by
  rcases hr.eq_or_lt with rfl | hr
  · rcases Nat.eq_zero_or_pos m with rfl | hm
    · have h1 : {w : Fin 0 → ℝ | w ⬝ᵥ w ≤ (0 : ℝ) ^ 2} = Set.univ := by
        ext w
        simp [dotProduct]
      have h2 : {w : Fin 0 → ℝ | w ⬝ᵥ w ≤ 1} = Set.univ := by
        ext w
        simp [dotProduct]
      rw [h1, h2, pow_zero, ENNReal.ofReal_one, one_mul]
    · have h1 : {w : Fin m → ℝ | w ⬝ᵥ w ≤ (0 : ℝ) ^ 2} = {0} := by
        ext w
        simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, ne_eq, OfNat.ofNat_ne_zero,
          not_false_eq_true, zero_pow]
        constructor
        · intro h
          exact dotProduct_self_eq_zero.1 (le_antisymm h (dotProduct_self_nonneg' w))
        · rintro rfl
          simp
      have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
      rw [h1, measure_singleton, zero_pow hm.ne', ENNReal.ofReal_zero, zero_mul]
  · have hset : {w : Fin m → ℝ | w ⬝ᵥ w ≤ r ^ 2} =
        (fun w => r⁻¹ • w) ⁻¹' {w | w ⬝ᵥ w ≤ 1} := by
      ext w
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, smul_dotProduct, dotProduct_smul,
        smul_eq_mul]
      rw [← mul_assoc, ← sq, inv_pow, inv_mul_le_iff₀ (by positivity), mul_one]
    rw [hset, Measure.addHaar_preimage_smul _ (inv_ne_zero hr.ne'), Module.finrank_fin_fun,
      inv_pow, inv_inv, abs_of_pos (pow_pos hr m)]

private lemma continuous_dotProduct_self (m : ℕ) : Continuous fun w : Fin m → ℝ => w ⬝ᵥ w :=
  Continuous.dotProduct continuous_id continuous_id

/-- the Euclidean unit ball has positive volume -/
theorem volume_dotProduct_unitBall_pos (m : ℕ) : 0 < volume {w : Fin m → ℝ | w ⬝ᵥ w ≤ 1} := by
  have hopen : IsOpen {w : Fin m → ℝ | w ⬝ᵥ w < 1} :=
    isOpen_lt (continuous_dotProduct_self m) continuous_const
  have hne : {w : Fin m → ℝ | w ⬝ᵥ w < 1}.Nonempty := ⟨0, by simp⟩
  exact (hopen.measure_pos volume hne).trans_le (measure_mono fun w (hw : w ⬝ᵥ w < 1) => hw.le)

/-- the Euclidean unit ball has finite volume -/
theorem volume_dotProduct_unitBall_lt_top (m : ℕ) :
    volume {w : Fin m → ℝ | w ⬝ᵥ w ≤ 1} < ∞ := by
  refine (measure_mono ?_).trans_lt (measure_closedBall_lt_top (x := (0 : Fin m → ℝ)) (r := 1))
  intro w hw
  have hw' : w ⬝ᵥ w ≤ 1 := hw
  rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
  intro k
  rw [Real.norm_eq_abs]
  refine (abs_apply_le_eucl w k).trans ?_
  rw [eucl_le_iff w zero_le_one]
  simpa using hw'

/-! ### Bins -/

/-- half-open bins of side `ρ` in the standard coordinates -/
noncomputable def bin {d : ℕ} (ρ : ℝ) (v : Fin d → ℝ) : Fin d → ℤ := fun k => ⌊v k / ρ⌋

private lemma floor_eq_of_parity {ρ : ℝ} (hρ : 0 < ρ) {x y : ℝ} (h : |x - y| < ρ)
    (hpar : ⌊x / ρ⌋ % 2 = ⌊y / ρ⌋ % 2) : ⌊x / ρ⌋ = ⌊y / ρ⌋ := by
  have h1 : |x / ρ - y / ρ| < 1 := by
    rw [← sub_div, abs_div, abs_of_pos hρ, div_lt_one hρ]
    exact h
  have h2 := abs_lt.1 h1
  have a1 := Int.floor_le (x / ρ)
  have a2 := Int.lt_floor_add_one (x / ρ)
  have b1 := Int.floor_le (y / ρ)
  have b2 := Int.lt_floor_add_one (y / ρ)
  have c1 : (⌊x / ρ⌋ : ℝ) < ⌊y / ρ⌋ + 2 := by linarith
  have c2 : (⌊y / ρ⌋ : ℝ) < ⌊x / ρ⌋ + 2 := by linarith
  have c1' : ⌊x / ρ⌋ < ⌊y / ρ⌋ + 2 := by exact_mod_cast c1
  have c2' : ⌊y / ρ⌋ < ⌊x / ρ⌋ + 2 := by exact_mod_cast c2
  omega

/-- points pairwise closer than the bin side in every coordinate occupy at most `2^d` bins -/
theorem card_bins_le {d : ℕ} {ρ : ℝ} (hρ : 0 < ρ) (T : Finset (Fin d → ℝ))
    (hT : ∀ u ∈ T, ∀ v ∈ T, ∀ k, |u k - v k| < ρ) : (T.image (bin ρ)).card ≤ 2 ^ d := by
  have h := Finset.card_le_card_of_injOn (s := T.image (bin ρ))
    (t := (Finset.univ : Finset (Fin d → Bool))) (fun z k => decide (z k % 2 = 0))
    (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _)) ?_
  · simpa using h
  · intro z hz z' hz' hzz'
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hz)
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hz')
    funext k
    have hk : decide (⌊u k / ρ⌋ % 2 = 0) = decide (⌊v k / ρ⌋ % 2 = 0) := congrFun hzz' k
    rw [decide_eq_decide] at hk
    refine floor_eq_of_parity hρ (hT u hu v hv k) ?_
    omega

/-! ### Row packing -/

section RowPacking

variable {d m : ℕ}

/-- the test sets are closed, hence measurable -/
private lemma measurableSet_testSet (A : Matrix (Fin d) (Fin d) ℝ) (P : Matrix (Fin d) (Fin m) ℝ)
    (b y : Fin d → ℝ) (s : ℝ) :
    MeasurableSet {w : Fin m → ℝ |
      (A *ᵥ (b + P *ᵥ w - y)) ⬝ᵥ (A *ᵥ (b + P *ᵥ w - y)) ≤ s} := by
  have h : Continuous fun w : Fin m → ℝ => A *ᵥ (b + P *ᵥ w - y) :=
    Continuous.matrix_mulVec continuous_const
      ((continuous_const.add (Continuous.matrix_mulVec continuous_const continuous_id)).sub
        continuous_const)
  exact (isClosed_le (Continuous.dotProduct h h) continuous_const).measurableSet

/-- the inverse bound makes the restriction of `A` to the plane injective -/
private lemma gramDet_mul_frame_pos {A : Matrix (Fin d) (Fin d) ℝ} {P : Matrix (Fin d) (Fin m) ℝ}
    (hP : P.transpose * P = 1) {C : ℝ}
    (hinv : ∀ v : Fin d → ℝ, v ⬝ᵥ v ≤ C ^ 2 * ((A *ᵥ v) ⬝ᵥ (A *ᵥ v))) :
    0 < gramDet (A * P) := by
  rw [gramDet_pos_iff]
  intro w w' hww'
  have h0 : A *ᵥ (P *ᵥ (w - w')) = 0 := by
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_sub, hww', sub_self]
  have h1 := hinv (P *ᵥ (w - w'))
  rw [h0, mulVec_dotProduct_mulVec_of_orthonormal hP] at h1
  simp only [dotProduct_zero, mul_zero] at h1
  exact sub_eq_zero.1 (dotProduct_self_eq_zero.1 (le_antisymm h1 (dotProduct_self_nonneg' _)))

/-- the test set lies in the ball of radius `(C₀ + C a₀) ρ` -/
private lemma testSet_subset_ball {A : Matrix (Fin d) (Fin d) ℝ} {P : Matrix (Fin d) (Fin m) ℝ}
    (hP : P.transpose * P = 1) {b y : Fin d → ℝ} {ρ a₀ C C₀ : ℝ} (hρ : 0 < ρ) (ha₀ : 0 < a₀)
    (hC : 0 ≤ C) (hC₀ : 0 ≤ C₀)
    (hinv : ∀ v : Fin d → ℝ, v ⬝ᵥ v ≤ C ^ 2 * ((A *ᵥ v) ⬝ᵥ (A *ᵥ v)))
    (hyb : (y - b) ⬝ᵥ (y - b) ≤ (C₀ * ρ) ^ 2) {w : Fin m → ℝ}
    (hw : (A *ᵥ (b + P *ᵥ w - y)) ⬝ᵥ (A *ᵥ (b + P *ᵥ w - y)) ≤ (a₀ * ρ) ^ 2) :
    w ⬝ᵥ w ≤ ((C₀ + C * a₀) * ρ) ^ 2 := by
  have h1 : eucl (b + P *ᵥ w - y) ≤ C * (a₀ * ρ) := by
    rw [eucl_le_iff _ (by positivity), mul_pow]
    exact (hinv _).trans (mul_le_mul_of_nonneg_left hw (sq_nonneg C))
  have h2 : eucl (y - b) ≤ C₀ * ρ := (eucl_le_iff _ (by positivity)).2 hyb
  have h3 : eucl (P *ᵥ w) ≤ eucl (b + P *ᵥ w - y) + eucl (y - b) := by
    have h := eucl_add_le (b + P *ᵥ w - y) (y - b)
    rwa [show b + P *ᵥ w - y + (y - b) = P *ᵥ w by abel] at h
  rw [← mulVec_dotProduct_mulVec_of_orthonormal hP, ← eucl_le_iff _ (by positivity)]
  linarith

/-- the test set contains an ellipsoid of half the radius -/
private lemma ellipsoid_subset_testSet {A : Matrix (Fin d) (Fin d) ℝ}
    {P : Matrix (Fin d) (Fin m) ℝ} {b y : Fin d → ℝ} {ρ a₀ : ℝ} (hρ : 0 < ρ) (ha₀ : 0 < a₀)
    {w₀ : Fin m → ℝ}
    (h0 : (A *ᵥ (b + P *ᵥ w₀ - y)) ⬝ᵥ (A *ᵥ (b + P *ᵥ w₀ - y)) ≤ (a₀ * ρ / 2) ^ 2)
    {w : Fin m → ℝ}
    (hw : ((A * P) *ᵥ (w - w₀)) ⬝ᵥ ((A * P) *ᵥ (w - w₀)) ≤ (a₀ * ρ / 2) ^ 2) :
    (A *ᵥ (b + P *ᵥ w - y)) ⬝ᵥ (A *ᵥ (b + P *ᵥ w - y)) ≤ (a₀ * ρ) ^ 2 := by
  have e : A *ᵥ (b + P *ᵥ w - y) = (A * P) *ᵥ (w - w₀) + A *ᵥ (b + P *ᵥ w₀ - y) := by
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_add]
    congr 1
    rw [Matrix.mulVec_sub]
    abel
  have h1 := (eucl_le_iff _ (by positivity)).2 h0
  have h2 := (eucl_le_iff _ (by positivity)).2 hw
  rw [← eucl_le_iff _ (by positivity), e]
  have h3 := eucl_add_le ((A * P) *ᵥ (w - w₀)) (A *ᵥ (b + P *ᵥ w₀ - y))
  linarith

/-- the multiplicity of the test sets: candidates through a common point of the plane have the
same matrix, pairwise distinct bins, and next rows within `2 a₀ ρ < ρ` of each other -/
private lemma card_le_of_common_point {ι : Type*} [DecidableEq ι] (I : Finset ι)
    (L : ι → Matrix (Fin d) (Fin d) ℝ) (y : ι → Fin d → ℝ) (P : Matrix (Fin d) (Fin m) ℝ)
    (b : Fin d → ℝ) {ρ a₀ : ℝ} (hρ : 0 < ρ) (ha₀ : 0 < a₀) (ha₀' : 2 * a₀ < 1)
    (hdist : ∀ i ∈ I, ∀ j ∈ I, i ≠ j →
      (L i, bin ρ (L i *ᵥ y i)) ≠ (L j, bin ρ (L j *ᵥ y j)))
    (hcont : ∀ i ∈ I, ∀ j ∈ I, ∀ w : Fin m → ℝ,
      (L i *ᵥ (b + P *ᵥ w - y i)) ⬝ᵥ (L i *ᵥ (b + P *ᵥ w - y i)) ≤ (a₀ * ρ) ^ 2 →
      (L j *ᵥ (b + P *ᵥ w - y j)) ⬝ᵥ (L j *ᵥ (b + P *ᵥ w - y j)) ≤ (a₀ * ρ) ^ 2 → L i = L j)
    (w : Fin m → ℝ) (F : Finset ι) (hF : F ⊆ I)
    (hFw : ∀ i ∈ F,
      (L i *ᵥ (b + P *ᵥ w - y i)) ⬝ᵥ (L i *ᵥ (b + P *ᵥ w - y i)) ≤ (a₀ * ρ) ^ 2) :
    F.card ≤ 2 ^ d := by
  have hinj : Set.InjOn (fun i => bin ρ (L i *ᵥ y i)) (F : Set ι) := by
    intro i hi j hj hij
    by_contra hne
    exact hdist i (hF hi) j (hF hj) hne
      (Prod.ext (hcont i (hF hi) j (hF hj) w (hFw i hi) (hFw j hj)) hij)
  have himage : F.image (fun i => bin ρ (L i *ᵥ y i)) =
      (F.image fun i => L i *ᵥ y i).image (bin ρ) := by
    rw [Finset.image_image]
    rfl
  rw [← Finset.card_image_of_injOn hinj, himage]
  refine card_bins_le hρ _ ?_
  intro u hu v hv k
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hu
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hv
  have hL := hcont i (hF hi) j (hF hj) w (hFw i hi) (hFw j hj)
  have e : L i *ᵥ y i - L j *ᵥ y j =
      L j *ᵥ (b + P *ᵥ w - y j) + -(L i *ᵥ (b + P *ᵥ w - y i)) := by
    rw [hL, ← Matrix.mulVec_neg, ← Matrix.mulVec_add, ← Matrix.mulVec_sub]
    congr 1
    abel
  have h1 := (eucl_le_iff _ (by positivity)).2 (hFw i hi)
  have h2 := (eucl_le_iff _ (by positivity)).2 (hFw j hj)
  have h3 := eucl_add_le (L j *ᵥ (b + P *ᵥ w - y j)) (-(L i *ᵥ (b + P *ᵥ w - y i)))
  rw [eucl_neg, ← e] at h3
  have h4 := abs_apply_le_eucl (L i *ᵥ y i - L j *ᵥ y j) k
  rw [Pi.sub_apply] at h4
  nlinarith

/-- **Lemma 9.4 (row packing), linear-algebra core.**  A finite list of candidates `i ∈ I` with
second-row maps `L i` and rows `y i`, whose pairs `(L i, bin ρ (L i *ᵥ y i))` are pairwise
distinct; a common affine `m`-plane `b + range P`; the hypotheses of the lemma; and the
continuation input `hcont` (two candidates whose test sets meet have the same matrix).  Then the
number of candidates is at most `2^d (2 (C₀ + C a₀) / a₀)^m J`. -/
theorem row_packing {ι : Type*} [DecidableEq ι] (I : Finset ι)
    (L : ι → Matrix (Fin d) (Fin d) ℝ) (y : ι → Fin d → ℝ) (P : Matrix (Fin d) (Fin m) ℝ)
    (hP : P.transpose * P = 1) (b : Fin d → ℝ) {ρ a₀ C C₀ J : ℝ} (hρ : 0 < ρ) (ha₀ : 0 < a₀)
    (ha₀' : 2 * a₀ < 1) (hC : 0 ≤ C) (hC₀ : 0 ≤ C₀) (hJ : 0 < J)
    (hdist : ∀ i ∈ I, ∀ j ∈ I, i ≠ j →
      (L i, bin ρ (L i *ᵥ y i)) ≠ (L j, bin ρ (L j *ᵥ y j)))
    -- the inverse bound `‖v‖ ≤ C ‖L i v‖`
    (hinv : ∀ i ∈ I, ∀ v : Fin d → ℝ, v ⬝ᵥ v ≤ C ^ 2 * ((L i *ᵥ v) ⬝ᵥ (L i *ᵥ v)))
    -- rows within `C₀ ρ` of `b`
    (hyb : ∀ i ∈ I, (y i - b) ⬝ᵥ (y i - b) ≤ (C₀ * ρ) ^ 2)
    -- a point `p i = b + P w` of the plane with `‖L i (p i - y i)‖ ≤ a₀ ρ / 2`
    (hp : ∀ i ∈ I, ∃ w : Fin m → ℝ,
      (L i *ᵥ (b + P *ᵥ w - y i)) ⬝ᵥ (L i *ᵥ (b + P *ᵥ w - y i)) ≤ (a₀ * ρ / 2) ^ 2)
    -- the Jacobian bound `Jac_m (L i | R) ≤ J`
    (hJac : ∀ i ∈ I, Real.sqrt (gramDet (L i * P)) ≤ J)
    -- continuation: candidates whose test sets share a point of the plane have the same matrix
    (hcont : ∀ i ∈ I, ∀ j ∈ I, ∀ w : Fin m → ℝ,
      (L i *ᵥ (b + P *ᵥ w - y i)) ⬝ᵥ (L i *ᵥ (b + P *ᵥ w - y i)) ≤ (a₀ * ρ) ^ 2 →
      (L j *ᵥ (b + P *ᵥ w - y j)) ⬝ᵥ (L j *ᵥ (b + P *ᵥ w - y j)) ≤ (a₀ * ρ) ^ 2 → L i = L j) :
    (I.card : ℝ) ≤ 2 ^ d * (2 * (C₀ + C * a₀) / a₀) ^ m * J := by
  classical
  have hr : 0 < a₀ * ρ / 2 := by positivity
  have hR : 0 ≤ (C₀ + C * a₀) * ρ := by positivity
  have hU0 := volume_dotProduct_unitBall_pos m
  have hUtop := volume_dotProduct_unitBall_lt_top m
  -- the volume of each test set
  have hc : ∀ i ∈ I, ENNReal.ofReal ((a₀ * ρ / 2) ^ m / J) * volume {w : Fin m → ℝ | w ⬝ᵥ w ≤ 1} ≤
      volume {w : Fin m → ℝ |
        (L i *ᵥ (b + P *ᵥ w - y i)) ⬝ᵥ (L i *ᵥ (b + P *ᵥ w - y i)) ≤ (a₀ * ρ) ^ 2} := by
    intro i hi
    obtain ⟨w₀, hw₀⟩ := hp i hi
    have hg := gramDet_mul_frame_pos hP (hinv i hi)
    have hs : 0 < Real.sqrt (gramDet (L i * P)) := Real.sqrt_pos.2 hg
    have hvol := volume_ellipsoid (L i * P) hg w₀ (a₀ * ρ / 2)
    rw [volume_dotProduct_ball _ hr.le] at hvol
    have hsub : {w : Fin m → ℝ | ((L i * P) *ᵥ (w - w₀)) ⬝ᵥ ((L i * P) *ᵥ (w - w₀)) ≤
        (a₀ * ρ / 2) ^ 2} ⊆ {w : Fin m → ℝ |
        (L i *ᵥ (b + P *ᵥ w - y i)) ⬝ᵥ (L i *ᵥ (b + P *ᵥ w - y i)) ≤ (a₀ * ρ) ^ 2} :=
      fun w hw => ellipsoid_subset_testSet hρ ha₀ hw₀ hw
    refine le_trans ?_ (measure_mono hsub)
    rw [← ENNReal.mul_le_mul_iff_left (ENNReal.ofReal_pos.2 hs).ne' ENNReal.ofReal_ne_top, hvol,
      mul_right_comm, ← ENNReal.ofReal_mul (by positivity)]
    gcongr
    rw [div_mul_eq_mul_div, div_le_iff₀ hJ]
    exact mul_le_mul_of_nonneg_left (hJac i hi) (by positivity)
  -- the multiplicity of the test sets
  have hK : ∀ w : Fin m → ℝ, (I.filter fun i => w ∈ {w : Fin m → ℝ |
      (L i *ᵥ (b + P *ᵥ w - y i)) ⬝ᵥ (L i *ᵥ (b + P *ᵥ w - y i)) ≤ (a₀ * ρ) ^ 2}).card ≤
      2 ^ d := by
    intro w
    refine card_le_of_common_point I L y P b hρ ha₀ ha₀' hdist hcont w _
      (Finset.filter_subset _ _) fun i hi => (Finset.mem_filter.1 hi).2
  have key := card_mul_le_of_multiplicity volume I
    (fun i => {w : Fin m → ℝ |
      (L i *ᵥ (b + P *ᵥ w - y i)) ⬝ᵥ (L i *ᵥ (b + P *ᵥ w - y i)) ≤ (a₀ * ρ) ^ 2})
    (fun i _ => measurableSet_testSet (L i) P b (y i) _)
    {w : Fin m → ℝ | w ⬝ᵥ w ≤ ((C₀ + C * a₀) * ρ) ^ 2}
    (isClosed_le (continuous_dotProduct_self m) continuous_const).measurableSet
    (fun i hi w hw => testSet_subset_ball hP hρ ha₀ hC hC₀ (hinv i hi) (hyb i hi) hw)
    _ hc (2 ^ d) hK
  rw [volume_dotProduct_ball _ hR, ← mul_assoc, ← mul_assoc,
    ENNReal.mul_le_mul_iff_left hU0.ne' hUtop.ne, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_natCast (2 ^ d), ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_le_ofReal_iff (by positivity)] at key
  push_cast at key
  -- the arithmetic
  have hratio : 2 * (C₀ + C * a₀) / a₀ = (C₀ + C * a₀) * ρ / (a₀ * ρ / 2) := by
    field_simp
  have hrm : 0 < (a₀ * ρ / 2) ^ m := pow_pos hr m
  rw [hratio, div_pow]
  calc (I.card : ℝ) = I.card * ((a₀ * ρ / 2) ^ m / J) * (J / (a₀ * ρ / 2) ^ m) := by
        field_simp
    _ ≤ 2 ^ d * ((C₀ + C * a₀) * ρ) ^ m * (J / (a₀ * ρ / 2) ^ m) :=
        mul_le_mul_of_nonneg_right key (by positivity)
    _ = 2 ^ d * (((C₀ + C * a₀) * ρ) ^ m / (a₀ * ρ / 2) ^ m) * J := by ring

end RowPacking

end RationalBilliards
