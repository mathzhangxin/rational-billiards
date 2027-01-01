/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec08_Matching.ForecastOnPatchDiscrete
import RationalBilliards.Sec08_Matching.GraphIncrementSplit
import RationalBilliards.Sec09_Counting.GoodVisits

/-!
# The increment along `𝒩_a ⊕ Q'` is measurable in the two frames

`Sat10Len.gIncN` contains the orthogonal projection `prS` to `S = D ∩ K`, a subspace whose dimension
may jump with `D`.  The projection to the range of a matrix `M` is the limit of
`M (MᵀM + ε)⁻¹ Mᵀ` (`tendsto_tik`), and `S` is the range of a matrix built from the frame by one
such
projection, so `gIncN` is a Borel function of the frames (`measurable_gIncN`).

`gIncLK`, `planeOf_graphN`, `stratum_rankOneN`: the same increment in the coordinates `Fin K.d` and
Lemma 9.6 through success for it (the full plane, tex 3889–3897: "The absolute increment costs
`O(cD_j)` in the full graph"); `objN`, `sucDN`, `measurableSet_sucDN`: the objects and the success
set of a stage.
-/

open MeasureTheory Set Filter Matrix
open scoped Topology MatrixGroups

namespace RationalBilliards
namespace Sat10Len

open Dynamics Moduli Thm18 StratumCharts StageChartsV2 StageTestsV4 MixedCase

lemma dot_le_eucl₀ {n : ℕ} (u v : Fin n → ℝ) : |u ⬝ᵥ v| ≤ eucl u * eucl v := by
  rw [eucl_eq_norm, eucl_eq_norm]
  have h := abs_real_inner_le_norm (WithLp.toLp 2 v : EuclideanSpace ℝ (Fin n)) (WithLp.toLp 2 u)
  rw [EuclideanSpace.inner_toLp_toLp] at h
  rw [mul_comm]
  simpa using h

section Tik

variable {d q : ℕ}

/-- the matrix `M (MᵀM + ε)⁻¹ Mᵀ` -/
noncomputable def tik (ε : ℝ) (M : Matrix (Fin d) (Fin q) ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  M * (M.transpose * M + ε • (1 : Matrix (Fin q) (Fin q) ℝ))⁻¹ * M.transpose

lemma tik_quad (ε : ℝ) (M : Matrix (Fin d) (Fin q) ℝ) (x : Fin q → ℝ) :
    x ⬝ᵥ ((M.transpose * M + ε • (1 : Matrix (Fin q) (Fin q) ℝ)) *ᵥ x) =
      (M *ᵥ x) ⬝ᵥ (M *ᵥ x) + ε * (x ⬝ᵥ x) := by
  rw [Matrix.add_mulVec, dotProduct_add, ← mulVec_mulVec, dotProduct_mulVec x, vecMul_transpose,
    Matrix.smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul]

lemma tik_unit {ε : ℝ} (hε : 0 < ε) (M : Matrix (Fin d) (Fin q) ℝ) :
    IsUnit (M.transpose * M + ε • (1 : Matrix (Fin q) (Fin q) ℝ)).det := by
  rw [← Matrix.isUnit_iff_isUnit_det, ← Matrix.mulVec_injective_iff_isUnit]
  refine (injective_iff_map_eq_zero (Matrix.mulVecLin _)).2 fun x hx => ?_
  have h1 := tik_quad ε M x
  have h2 : (M.transpose * M + ε • (1 : Matrix (Fin q) (Fin q) ℝ)) *ᵥ x = 0 := hx
  rw [h2, dotProduct_zero] at h1
  have h3 : 0 ≤ (M *ᵥ x) ⬝ᵥ (M *ᵥ x) := dotProduct_self_nonneg _
  have h4 : 0 ≤ x ⬝ᵥ x := dotProduct_self_nonneg _
  exact dotProduct_self_eq_zero.1 (by nlinarith)

/-- **the projection is the limit**: if `y = M c + w` with `w` orthogonal to the range of `M` -/
theorem tendsto_tik (M : Matrix (Fin d) (Fin q) ℝ) (c : Fin q → ℝ) {w : Fin d → ℝ}
    (hw : M.transpose *ᵥ w = 0) :
    Tendsto (fun n : ℕ => tik (1 / ((n : ℝ) + 1)) M *ᵥ (M *ᵥ c + w)) atTop (𝓝 (M *ᵥ c)) := by
  have hb : ∀ n : ℕ, ∀ i, |(tik (1 / ((n : ℝ) + 1)) M *ᵥ (M *ᵥ c + w)) i - (M *ᵥ c) i| ≤
      Real.sqrt (1 / ((n : ℝ) + 1)) * eucl c := by
    intro n i
    set ε : ℝ := 1 / ((n : ℝ) + 1) with hεd
    have hε : 0 < ε := by positivity
    set B := M.transpose * M + ε • (1 : Matrix (Fin q) (Fin q) ℝ) with hB
    set x := B⁻¹ *ᵥ c with hx
    have hBx : B *ᵥ x = c := by
      rw [hx, mulVec_mulVec, Matrix.mul_nonsing_inv _ (tik_unit hε M), one_mulVec]
    have h1 : tik ε M *ᵥ (M *ᵥ c + w) - M *ᵥ c = -(ε • (M *ᵥ x)) := by
      have h2 : M.transpose *ᵥ (M *ᵥ c + w) = B *ᵥ c - ε • c := by
        rw [mulVec_add, hw, add_zero, hB, Matrix.add_mulVec, Matrix.smul_mulVec, one_mulVec,
          mulVec_mulVec, add_sub_cancel_right]
      have h3 : tik ε M *ᵥ (M *ᵥ c + w) = M *ᵥ (B⁻¹ *ᵥ (B *ᵥ c - ε • c)) := by
        rw [tik, ← mulVec_mulVec, h2, ← mulVec_mulVec]
      rw [h3, mulVec_sub, mulVec_mulVec, Matrix.nonsing_inv_mul _ (tik_unit hε M), one_mulVec,
        mulVec_smul, ← hx, mulVec_sub, mulVec_smul, sub_sub_cancel_left]
    have h4 := tik_quad ε M x
    rw [← hB, hBx, ← MixedCase.eucl_sq, ← MixedCase.eucl_sq] at h4
    have h5 := (abs_le.1 (dot_le_eucl₀ x c)).2
    have h6 := eucl_nonneg x
    have h7 := eucl_nonneg (M *ᵥ x)
    have h8 := eucl_nonneg c
    -- `ε |x| ≤ |c|` and `|Mx|² ≤ |x| |c|`
    have h9 : ε * eucl x ≤ eucl c := by
      rcases h6.eq_or_lt with h | h
      · rw [← h, mul_zero]; exact h8
      · have : ε * eucl x * eucl x ≤ eucl c * eucl x := by nlinarith [sq_nonneg (eucl (M *ᵥ x))]
        exact le_of_mul_le_mul_right this h
    have h10 : (ε * eucl (M *ᵥ x)) ^ 2 ≤ (Real.sqrt ε * eucl c) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt hε.le]
      have h11 : eucl (M *ᵥ x) ^ 2 ≤ eucl x * eucl c := by nlinarith [sq_nonneg (eucl x)]
      calc ε ^ 2 * eucl (M *ᵥ x) ^ 2 ≤ ε ^ 2 * (eucl x * eucl c) := by gcongr
        _ = ε * ((ε * eucl x) * eucl c) := by ring
        _ ≤ ε * (eucl c * eucl c) := by gcongr
        _ = ε * eucl c ^ 2 := by ring
    have h12 := (pow_le_pow_iff_left₀ (mul_nonneg hε.le h7)
      (mul_nonneg (Real.sqrt_nonneg _) h8) two_ne_zero).1 h10
    have h13 : |(M *ᵥ x) i| ≤ eucl (M *ᵥ x) := by
      have h14 : (M *ᵥ x) i ^ 2 ≤ eucl (M *ᵥ x) ^ 2 := by
        rw [MixedCase.eucl_sq, dotProduct, sq]
        exact Finset.single_le_sum (f := fun i => (M *ᵥ x) i * (M *ᵥ x) i)
          (fun i _ => mul_self_nonneg _) (Finset.mem_univ i)
      exact abs_le_of_sq_le_sq h14 h7
    have h15 := congrFun h1 i
    simp only [Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul] at h15
    rw [h15, abs_neg, abs_mul, abs_of_pos hε]
    exact (mul_le_mul_of_nonneg_left h13 hε.le).trans h12
  rw [tendsto_pi_nhds]
  intro i
  rw [tendsto_iff_dist_tendsto_zero]
  have h0 : Tendsto (fun n : ℕ => Real.sqrt (1 / ((n : ℝ) + 1)) * eucl c) atTop (𝓝 0) := by
    have h1 := (Real.continuous_sqrt.tendsto 0).comp tendsto_one_div_add_atTop_nhds_zero_nat
    rw [Real.sqrt_zero] at h1
    simpa using h1.mul_const (eucl c)
  exact squeeze_zero (fun n => dist_nonneg) (fun n => hb n i) h0

lemma measurable_mmul {a b c : ℕ} : Measurable fun p : Matrix (Fin a) (Fin b) ℝ ×
    Matrix (Fin b) (Fin c) ℝ => p.1 * p.2 := by
  have : Continuous fun p : Matrix (Fin a) (Fin b) ℝ × Matrix (Fin b) (Fin c) ℝ =>
    p.1 * p.2 := continuous_fst.matrix_mul continuous_snd
  exact this.measurable

lemma measurable_madd {a b : ℕ} : Measurable fun p : Matrix (Fin a) (Fin b) ℝ ×
    Matrix (Fin a) (Fin b) ℝ => p.1 + p.2 := by
  have : Continuous fun p : Matrix (Fin a) (Fin b) ℝ × Matrix (Fin a) (Fin b) ℝ =>
    p.1 + p.2 := continuous_fst.add continuous_snd
  exact this.measurable

lemma measurable_msub {a b : ℕ} : Measurable fun p : Matrix (Fin a) (Fin b) ℝ ×
    Matrix (Fin a) (Fin b) ℝ => p.1 - p.2 := by
  have : Continuous fun p : Matrix (Fin a) (Fin b) ℝ × Matrix (Fin a) (Fin b) ℝ =>
    p.1 - p.2 := continuous_fst.sub continuous_snd
  exact this.measurable

lemma measurable_mtr {a b : ℕ} : Measurable fun M : Matrix (Fin a) (Fin b) ℝ => M.transpose := by
  have : Continuous fun M : Matrix (Fin a) (Fin b) ℝ => M.transpose :=
    continuous_id.matrix_transpose
  exact this.measurable

lemma measurable_tik (ε : ℝ) : Measurable (tik (d := d) (q := q) ε) := by
  have h1 : Measurable fun M : Matrix (Fin d) (Fin q) ℝ => M.transpose * M :=
    measurable_mmul.comp (measurable_mtr.prodMk measurable_id)
  have h2 : Measurable fun M : Matrix (Fin d) (Fin q) ℝ =>
      (M.transpose * M + ε • (1 : Matrix (Fin q) (Fin q) ℝ))⁻¹ :=
    StageTestsV4.measurable_matrix_inv.comp (h1.add_const _)
  have h3 : Measurable fun M : Matrix (Fin d) (Fin q) ℝ =>
      M * (M.transpose * M + ε • (1 : Matrix (Fin q) (Fin q) ℝ))⁻¹ :=
    measurable_mmul.comp (measurable_id.prodMk h2)
  exact measurable_mmul.comp (h3.prodMk measurable_mtr)

/-- the range of a matrix in the Euclidean model -/
def colR (M : Matrix (Fin d) (Fin q) ℝ) : Submodule ℝ (EuclideanSpace ℝ (Fin d)) :=
  (LinearMap.range M.mulVecLin).map (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).symm.toLinearMap

lemma mem_colR {M : Matrix (Fin d) (Fin q) ℝ} {v : EuclideanSpace ℝ (Fin d)} :
    v ∈ colR M ↔ ∃ c, v = WithLp.toLp 2 (M *ᵥ c) := by
  constructor
  · rintro ⟨_, ⟨c, rfl⟩, rfl⟩; exact ⟨c, rfl⟩
  · rintro ⟨c, rfl⟩; exact ⟨_, ⟨c, rfl⟩, rfl⟩

lemma toLp_mem_colR (M : Matrix (Fin d) (Fin q) ℝ) (c : Fin q → ℝ) :
    (WithLp.toLp 2 (M *ᵥ c) : EuclideanSpace ℝ (Fin d)) ∈ colR M := mem_colR.2 ⟨c, rfl⟩

/-- the orthogonal projection to the range of `M` -/
noncomputable def prR (M : Matrix (Fin d) (Fin q) ℝ) (y : Fin d → ℝ) : Fin d → ℝ :=
  ((colR M).starProjection (WithLp.toLp 2 y)).ofLp

/-- `y = pr y + w` with `pr y` in the range and `w` orthogonal to it -/
lemma prR_split (M : Matrix (Fin d) (Fin q) ℝ) (y : Fin d → ℝ) :
    (∃ c, prR M y = M *ᵥ c) ∧ M.transpose *ᵥ (y - prR M y) = 0 := by
  refine ⟨?_, ?_⟩
  · obtain ⟨c, hc⟩ := mem_colR.1
      ((colR M).starProjection_apply_mem (WithLp.toLp 2 y))
    exact ⟨c, congrArg WithLp.ofLp hc⟩
  · ext k
    have h := Submodule.starProjection_inner_eq_zero (K := colR M) (WithLp.toLp 2 y) _
      (toLp_mem_colR M (Pi.single k 1))
    rw [EuclideanSpace.inner_eq_star_dotProduct] at h
    have h1 : (M *ᵥ Pi.single k 1) ⬝ᵥ (y - prR M y) = 0 := by
      simpa [prR] using h
    rw [mulVec_single_one] at h1
    simpa [mulVec, dotProduct, Matrix.col] using h1

theorem tendsto_prR (M : Matrix (Fin d) (Fin q) ℝ) (y : Fin d → ℝ) :
    Tendsto (fun n : ℕ => tik (1 / ((n : ℝ) + 1)) M *ᵥ y) atTop (𝓝 (prR M y)) := by
  obtain ⟨⟨c, hc⟩, hw⟩ := prR_split M y
  have h := tendsto_tik M c hw
  rwa [← hc, add_sub_cancel] at h

/-- the matrix of the projection -/
noncomputable def pM (M : Matrix (Fin d) (Fin q) ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j => prR M (Pi.single j 1) i

lemma measurable_pM : Measurable (pM (d := d) (q := q)) := by
  refine measurable_pi_iff.2 fun i => measurable_pi_iff.2 fun j => ?_
  refine measurable_of_tendsto_metrizable (f := fun (n : ℕ) (M : Matrix (Fin d) (Fin q) ℝ) =>
    (tik (1 / ((n : ℝ) + 1)) M *ᵥ Pi.single j 1) i) (fun n => ?_) ?_
  · simp only [mulVec_single_one]
    exact (measurable_pi_apply j).comp ((measurable_pi_apply i).comp (measurable_tik _))
  · exact tendsto_pi_nhds.2 fun M => (tendsto_pi_nhds.1 (tendsto_prR M (Pi.single j 1))) i

lemma pM_mulVec (M : Matrix (Fin d) (Fin q) ℝ) (y : Fin d → ℝ) : pM M *ᵥ y = prR M y := by
  have h1 : Tendsto (fun n : ℕ => tik (1 / ((n : ℝ) + 1)) M *ᵥ y) atTop (𝓝 (pM M *ᵥ y)) := by
    refine tendsto_pi_nhds.2 fun i => ?_
    simp only [mulVec, dotProduct]
    refine tendsto_finsetSum _ fun j _ => Tendsto.mul_const _ ?_
    have h := (tendsto_pi_nhds.1 (tendsto_prR M (Pi.single j 1))) i
    simp only [mulVec_single_one] at h
    exact h
  exact tendsto_nhds_unique h1 (tendsto_prR M y)

/-- the kernel of `B` is the range of `1 - pM Bᵀ` -/
lemma ker_eq_range {r : ℕ} (B : Matrix (Fin r) (Fin q) ℝ) (c : Fin q → ℝ) :
    B *ᵥ c = 0 ↔ ∃ c', c = (1 - pM B.transpose) *ᵥ c' := by
  constructor
  · intro h
    refine ⟨c, ?_⟩
    obtain ⟨⟨e, he⟩, hw⟩ := prR_split B.transpose c
    rw [transpose_transpose, mulVec_sub, h, zero_sub, neg_eq_zero] at hw
    have h1 : prR B.transpose c = 0 := by
      refine dotProduct_self_eq_zero.1 ?_
      nth_rewrite 1 [he]
      rw [mulVec_transpose, ← dotProduct_mulVec, hw, dotProduct_zero]
    rw [Matrix.sub_mulVec, one_mulVec, pM_mulVec, h1, sub_zero]
  · rintro ⟨c', rfl⟩
    have hw := (prR_split B.transpose c').2
    rw [transpose_transpose, ← pM_mulVec] at hw
    rwa [Matrix.sub_mulVec, one_mulVec]

end Tik

section Inc

variable (V : VModel) {q : ℕ}

/-- the matrix of `π F` -/
noncomputable def absM (F : Matrix (Fin V.dV) (Fin q) ℝ) : Matrix (Fin V.N) (Fin q) ℝ :=
  LinearMap.toMatrix' V.absP * F

/-- the matrix of the kernel part of `F` -/
noncomputable def relM (F : Matrix (Fin V.dV) (Fin q) ℝ) : Matrix (Fin V.r) (Fin q) ℝ :=
  LinearMap.toMatrix' (relP V) * F

lemma absM_mulVec (F : Matrix (Fin V.dV) (Fin q) ℝ) (c : Fin q → ℝ) :
    absM V F *ᵥ c = V.absP (F *ᵥ c) := by
  rw [absM, ← mulVec_mulVec, LinearMap.toMatrix'_mulVec]

lemma relM_mulVec (F : Matrix (Fin V.dV) (Fin q) ℝ) (c : Fin q → ℝ) :
    relM V F *ᵥ c = relP V (F *ᵥ c) := by
  rw [relM, ← mulVec_mulVec, LinearMap.toMatrix'_mulVec]

/-- a matrix with range `S = D ∩ K` -/
noncomputable def sM (F : Matrix (Fin V.dV) (Fin q) ℝ) : Matrix (Fin V.r) (Fin q) ℝ :=
  relM V F * (1 - pM (absM V F).transpose)

lemma kerS_eq (F : Matrix (Fin V.dV) (Fin q) ℝ) : kerS V F = colR (sM V F) := by
  ext v
  rw [mem_colR]
  constructor
  · rintro ⟨_, ⟨c, hc, rfl⟩, rfl⟩
    have h1 : absM V F *ᵥ c = 0 := by rw [absM_mulVec]; exact hc
    obtain ⟨c', hc'⟩ := (ker_eq_range (absM V F) c).1 h1
    refine ⟨c', ?_⟩
    rw [sM, ← mulVec_mulVec, ← hc', relM_mulVec]
    rfl
  · rintro ⟨c', rfl⟩
    refine ⟨_, ⟨(1 - pM (absM V F).transpose) *ᵥ c', ?_, rfl⟩, ?_⟩
    · show V.absP (F *ᵥ _) = 0
      rw [← absM_mulVec]
      exact (ker_eq_range (absM V F) _).2 ⟨c', rfl⟩
    · rw [sM, ← mulVec_mulVec, relM_mulVec]
      rfl

lemma prS_eq (F : Matrix (Fin V.dV) (Fin q) ℝ) (y : Fin V.r → ℝ) :
    prS V F y = pM (sM V F) *ᵥ y := by
  rw [pM_mulVec, prR, prS]
  simp only [kerS_eq]

lemma annL_eq (F F' : Matrix (Fin V.dV) (Fin q) ℝ) : annL V F F' =
    (absM V F).transpose * absM V F' + (pM (sM V F) * relM V F).transpose * relM V F' := by
  ext i j
  have h : ∀ {r : ℕ} (M M' : Matrix (Fin r) (Fin q) ℝ), (M.transpose * M') i j =
      (M *ᵥ Pi.single i 1) ⬝ᵥ (M' *ᵥ Pi.single j 1) := fun M M' => by
    simp only [mulVec_single_one, Matrix.mul_apply, dotProduct, Matrix.col, transpose_apply]
  rw [Matrix.add_apply, h, h, absM_mulVec, absM_mulVec, relM_mulVec, ← mulVec_mulVec, relM_mulVec,
    ← prS_eq]
  rfl

lemma measurable_absM : Measurable (absM V (q := q)) := by
  unfold absM
  exact measurable_mmul.comp (measurable_const.prodMk measurable_id)

lemma measurable_relM : Measurable (relM V (q := q)) := by
  unfold relM
  exact measurable_mmul.comp (measurable_const.prodMk measurable_id)

lemma measurable_sM : Measurable (sM V (q := q)) := by
  have h1 : Measurable fun F : Matrix (Fin V.dV) (Fin q) ℝ => pM (absM V F).transpose :=
    measurable_pM.comp (measurable_mtr.comp (measurable_absM V))
  have h2 : Measurable fun F : Matrix (Fin V.dV) (Fin q) ℝ =>
      (1 : Matrix (Fin q) (Fin q) ℝ) - pM (absM V F).transpose :=
    measurable_msub.comp (measurable_const.prodMk h1)
  unfold sM
  exact measurable_mmul.comp ((measurable_relM V).prodMk h2)

section Meas

variable {Y : Type*} [MeasurableSpace Y]

lemma meas_mul {a b c : ℕ} {M : Y → Matrix (Fin a) (Fin b) ℝ} {M' : Y → Matrix (Fin b) (Fin c) ℝ}
    (h : Measurable M) (h' : Measurable M') : Measurable fun y => M y * M' y :=
  measurable_mmul.comp (h.prodMk h')

lemma meas_tr {a b : ℕ} {M : Y → Matrix (Fin a) (Fin b) ℝ} (h : Measurable M) :
    Measurable fun y => (M y).transpose := measurable_mtr.comp h

end Meas

/-- `annL` is a Borel function of two frames depending measurably on a parameter -/
lemma measurable_annL {Y : Type*} [MeasurableSpace Y] {F F' : Y → Matrix (Fin V.dV) (Fin q) ℝ}
    (hF : Measurable F) (hF' : Measurable F') : Measurable fun y => annL V (F y) (F' y) := by
  have a1 : Measurable fun y => absM V (F y) := (measurable_absM V).comp hF
  have a2 : Measurable fun y => absM V (F' y) := (measurable_absM V).comp hF'
  have r1 : Measurable fun y => relM V (F y) := (measurable_relM V).comp hF
  have r2 : Measurable fun y => relM V (F' y) := (measurable_relM V).comp hF'
  have s1 : Measurable fun y => sM V (F y) := (measurable_sM V).comp hF
  have s2 : Measurable fun y => pM (sM V (F y)) := measurable_pM.comp s1
  have h1 := meas_mul (meas_tr a1) a2
  have h2 := meas_mul (meas_tr (meas_mul s2 r1)) r2
  have h3 := measurable_madd.comp (h1.prodMk h2)
  have e : (fun y => annL V (F y) (F' y)) = fun y => (absM V (F y)).transpose * absM V (F' y) +
      (pM (sM V (F y)) * relM V (F y)).transpose * relM V (F' y) :=
    funext fun y => annL_eq V (F y) (F' y)
  rw [e]
  exact h3

/-- **the increment along `𝒩_a ⊕ Q'` is a Borel function of the two frames** -/
theorem measurable_gIncN {Y : Type*} [MeasurableSpace Y]
    {F F' : Y → Matrix (Fin V.dV) (Fin q) ℝ} (hF : Measurable F) (hF' : Measurable F') :
    Measurable fun y => gIncN V (F y) (F' y) := by
  have h1 : Measurable fun y => (annL V (F y) (F' y))⁻¹ :=
    measurable_matrix_inv (measurable_annL V hF hF')
  have h2 : Measurable fun y => F' y * (annL V (F y) (F' y))⁻¹ :=
    meas_mul hF' h1
  have h3 : Measurable fun y => F' y * (annL V (F y) (F' y))⁻¹ * annL V (F y) (F y) :=
    meas_mul h2 (measurable_annL V hF hF)
  unfold gIncN
  exact measurable_msub.comp (h3.prodMk hF)

end Inc

section Obj

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)}
  (G : Cover (g := g) (κ := κ) μ)
  {Wf : G.Cmp → Submodule ℝ (Fin (G.V.dV - 1) → ℝ)} {p : ℕ} (P : PlaqueAtlas G Wf p)

/-- the increment `H + Δ` of the partner plane along `𝒩_a ⊕ Q'`, in the frames of the labels -/
noncomputable def gIncL (a a' : ℕ × P.𝒜) : Matrix (Fin G.V.dV) (Fin (p + 1)) ℝ :=
  gIncN G.V (labFrame G P a) (labFrame G P a')

lemma measurable_gIncL : Measurable fun aa : (ℕ × P.𝒜) × (ℕ × P.𝒜) => gIncL G P aa.1 aa.2 :=
  measurable_gIncN G.V ((measurable_labFrame G P).comp measurable_fst)
    ((measurable_labFrame G P).comp measurable_snd)

variable {ρ : Measure (unitAreaLocus A)} [IsFiniteMeasure ρ] {W : ℕ → unitAreaLocus A → ℝ}
  {Bst : ℝ} (hρM : ρ (μ.support)ᶜ = 0)
  (hρC : ∀ᵐ x ∂ρ, ∀ q : G.Mt, G.pr q = x → G.comp q ∈ G.completeC) (R : ChartRestV2 P ρ W Bst)

/-- **The objects of the joint tests of the discrete case, with the complement of the paper** (tex
3063–3080, 3318–3322): `StageTestsV4.stratumTestObj` with the increment along `𝒩_a ⊕ Q'`: `Hm` is
the graph `H` of `P'` over `P` into `𝒩_a` composed with `π`, `Dm` is `Δ`. -/
noncomputable def stratumTestObjN {gq : ℕ} (Cg : ℕ × P.𝒜 → Matrix (Fin G.V.dV) (Fin gq) ℝ)
    (hCg : Measurable Cg) : TestObj (chartsROfAtlas P ρ hρM hρC R) where
  n := G.V.dV
  k := p + 1
  r := G.V.N
  g := gq
  Ω := ΩL G
  κP := G.V.absP
  F := labFrame G P
  hF := measurable_labFrame G P
  yr := labRow G P
  hyr := measurable_labRow G P
  Hm := fun aa => absProj G * gIncL G P aa.1 aa.2
  hHm := meas_mul measurable_const (measurable_gIncL G P)
  Dm := fun aa => (1 - absProj G) * gIncL G P aa.1 aa.2
  hDm := meas_mul measurable_const (measurable_gIncL G P)
  Cg := Cg
  hCg := hCg

section InK

open DiscreteAssembly StageDiscV7 StageIncV3 DiscreteBuilder23 StratumDisc StageCodingV3
  StageGoodBlocks

variable {K : DiscreteConstants} (hd : K.d = G.V.dV)

/-- the increment along `𝒩_a ⊕ Q'` in the coordinates `Fin K.d` -/
noncomputable def gIncLK (a a' : ℕ × P.𝒜) : Matrix (Fin K.d) (Fin (p + 1)) ℝ :=
  (gIncL G P a a').submatrix (finCongr hd) id

lemma gIncLK_mulVec (a a' : ℕ × P.𝒜) (c : Fin (p + 1) → ℝ) :
    gIncLK G P hd a a' *ᵥ c = rowCast G hd (gIncL G P a a' *ᵥ c) :=
  submatrix_id_mulVec7 G hd _ c

/-- **The partner plane is the graph of `gIncL` over the source plane** (tex 3063–3071), when it is
transversal to `𝒩_a ⊕ Q'` -/
lemma planeOf_graphN {a a' : ℕ × P.𝒜} (ha : P.cmp a.2 ∈ G.completeC)
    (htr : IsUnit (annL G.V (labFrame G P a) (labFrame G P a')).det) :
    ∀ x ∈ planeOf G P hd a', ∃ c, x = coneMatK G P hd a *ᵥ c + gIncLK G P hd a a' *ᵥ c := by
  intro x hx
  obtain ⟨c', rfl⟩ := (mem_planeOf_iff G P hd a' x).1 hx
  by_cases ha' : P.cmp a'.2 ∈ G.completeC
  · set F := labFrame G P a with hF
    set F' := labFrame G P a' with hF'
    have hFF : IsUnit (annL G.V F F).det := isUnit_annL_self G.V fun u v huv => by
      have h1 : F *ᵥ (u - v) = 0 := by rw [mulVec_sub, sub_eq_zero]; exact huv
      exact sub_eq_zero.1 (labFrame_injective G P ha _ h1)
    refine ⟨((annL G.V F F)⁻¹ * annL G.V F F') *ᵥ c', ?_⟩
    rw [coneMatK_eq_labFrame G P hd ha, gIncLK_mulVec, coneMatK_eq_labFrame G P hd ha',
      ← rowCast_add7]
    congr 1
    have e : ((annL G.V F F')⁻¹ * annL G.V F F) *ᵥ (((annL G.V F F)⁻¹ * annL G.V F F') *ᵥ c') =
        c' := by
      rw [mulVec_mulVec, ← Matrix.mul_assoc, Matrix.mul_assoc _ (annL G.V F F),
        Matrix.mul_nonsing_inv _ hFF, Matrix.mul_one, Matrix.nonsing_inv_mul _ htr, one_mulVec]
    have h1 := gIncN_graph G.V F F' (((annL G.V F F)⁻¹ * annL G.V F F') *ᵥ c')
    rw [e] at h1
    exact h1.symm
  · have h0 : coneMatK G P hd a' *ᵥ c' = 0 := by
      rw [coneMatK_mulVec7, coneV_eq_zero G P ha']; rfl
    exact ⟨0, by rw [h0, Matrix.mulVec_zero, Matrix.mulVec_zero, add_zero]⟩

/-- **The two graph tests at the actual depth give the rank-one form of the increment** `H + Δ`
(Lemma 9.6, hypothesis "`[H_*v] = Ω(v, y)[w] + 𝖤v`"; the full plane, tex 3886–3892), within `τ ρ_s`,
`ρ_s = c D_j + c_r e^{-j}` -/
theorem stratum_rankOneN {gq : ℕ} (Cg : ℕ × P.𝒜 → Matrix (Fin G.V.dV) (Fin gq) ℝ)
    (hCg : Measurable Cg) (T : TestPar) {N j : ℕ} {ω : unitAreaLocus A} {a : ℕ × P.𝒜}
    (hω : ω ∈ (chartsROfAtlas P ρ hρM hρC R).Hs j)
    (hok : OKd (stratumTestObjN G P hρM hρC R Cg hCg) T j ω a) :
    ∃ w : Fin K.d → ℝ, ∀ c, eucl (gIncLK G P hd ((chartsROfAtlas P ρ hρM hρC R).ι j ω).1 a *ᵥ c -
      ((coneMatK G P hd ((chartsROfAtlas P ρ hρM hρC R).ι j ω).1 *ᵥ c) ⬝ᵥ
        omK G hd *ᵥ rowCast G hd (labRow G P ((chartsROfAtlas P ρ hρM hρC R).ι j ω).1)) • w) ≤
      T.τ * testScaleD W T N j ω *
        eucl (coneMatK G P hd ((chartsROfAtlas P ρ hρM hρC R).ι j ω).1 *ᵥ c) := by
  set src := ((chartsROfAtlas P ρ hρM hρC R).ι j ω).1 with hsrc
  have hc : P.cmp src.2 ∈ G.completeC := hω.2
  obtain ⟨a₁, -, h1⟩ : ∃ a₁ : Fin gq → ℝ, ‖a₁‖ ≤ T.B ∧ ∀ c : Fin (p + 1) → ℝ,
      eucl ((absProj G * gIncL G P src a) *ᵥ c -
        G.V.Ωf (labFrame G P src *ᵥ c) (labRow G P src) • (Cg src *ᵥ a₁)) ≤
      T.τ * T.c * Real.exp (-W j ω) *
        eucl (labFrame G P src *ᵥ c) := hok.1
  obtain ⟨b, -, h2⟩ : ∃ b : Fin G.V.dV → ℝ, ‖b‖ ≤ T.B ∧ ∀ c : Fin (p + 1) → ℝ,
      eucl (((1 - absProj G) * gIncL G P src a) *ᵥ c -
        G.V.Ωf (labFrame G P src *ᵥ c) (labRow G P src) •
          ((1 : Matrix (Fin G.V.dV) (Fin G.V.dV) ℝ) *ᵥ b)) ≤
      T.τ * T.cr * Real.exp (-(j : ℝ)) * eucl (labFrame G P src *ᵥ c) := hok.2.1
  refine ⟨rowCast G hd (Cg src *ᵥ a₁ + b), fun c => ?_⟩
  have h1c := h1 c
  have h2c := h2 c
  rw [Matrix.one_mulVec] at h2c
  rw [coneMatK_eq_labFrame G P hd hc, omK_apply, gIncLK_mulVec G P hd src a c, ← rowCast_smul7,
    ← rowCast_sub7, eucl_rowCast7, eucl_rowCast7]
  set s := G.V.Ωf (labFrame G P src *ᵥ c) (labRow G P src)
  have e : gIncL G P src a *ᵥ c - s • (Cg src *ᵥ a₁ + b) =
      ((absProj G * gIncL G P src a) *ᵥ c - s • (Cg src *ᵥ a₁)) +
        (((1 - absProj G) * gIncL G P src a) *ᵥ c - s • b) := by
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec,
      smul_add]
    abel
  rw [e]
  refine (eucl_add_le _ _).trans ((add_le_add h1c h2c).trans (le_of_eq ?_))
  simp only [testScaleD]
  ring

end InK

end Obj

section Stage

open Dynamics Moduli StratumCharts StageChartsV2 StageCodingV3 Thm18 Thm18.StratumInputs
  StageTestsV4 StageForecastV3 DiscreteBuilder21 DiscreteBuilder23 StratumDisc2 StratumExp

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)} {𝔐 : SurfaceModel g κ A}
  (I : StratumInputs 𝔐 μ)
  {Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)} {p : ℕ} (P : PlaqueAtlas I.G Wf p)
  (ν : Measure (unitAreaLocus A)) [IsFiniteMeasure ν] (hνM : ν (μ.support)ᶜ = 0)
  (hνC : ∀ᵐ x ∂ν, ∀ q : I.G.Mt, I.G.pr q = x → I.G.comp q ∈ I.G.completeC)
  (lab : unitAreaLocus A → Measure (unitAreaLocus A)) (S : Set (Measure (unitAreaLocus A)))
  [Fact (ν (lab ⁻¹' S) ≠ 0)] {W : ℕ → unitAreaLocus A → ℝ} {Bst : ℝ}
  (R : ChartRestV2 P (stageMeas ν lab S) W Bst) {gq : ℕ}
  (Cg : ℕ × P.𝒜 → Matrix (Fin I.G.V.dV) (Fin gq) ℝ) (hCg : Measurable Cg)

/-- the test objects of a discrete stage (`stratumTestObjN` on the stage charts) -/
noncomputable abbrev objN : TestObj (stageCR P ν hνM hνC lab S R) :=
  stratumTestObjN I.G P (stageMeas_ac ν hνM) (ae_stageMeas_of_ae ν hνC) R Cg hCg

/-- **The success set of a discrete stage** (Definition 9.1(d), tex 3610–3612): the partners for
which all joint tests (tex 3318–3322, at the actual depth) succeed -/
noncomputable abbrev sucDN (Tp : TestPar) : ℕ → ℕ → Set (unitAreaLocus A × (ℕ × P.𝒜)) :=
  testSucD (objN I P ν hνM hνC lab S R Cg hCg) Tp

theorem measurableSet_sucDN (Tp : TestPar) (N j : ℕ) :
    MeasurableSet (sucDN I P ν hνM hνC lab S R Cg hCg Tp N j) := measurableSet_testSucD _ _ N j

end Stage

end Sat10Len
end RationalBilliards
