/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Basic.SingularPlanes
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Linear strips and the growth of volumes under bounded maps

Two elementary estimates used in Sections 8–9 of the paper.

* `strip_measure_le` ("linear strips", in the proof of Lemma 8.8): an affine map
  `t ↦ w₀ + ∑ i, t i • w i` from the unit cube `[0,1]^p` to an inner product space, one of whose
  coefficients has norm at least `s > 0`, has norm at most `v` on a set of measure at most
  `(4p+4) v / s`.  If some `‖w i‖ ≥ s/(2p+2)` we integrate along the coordinate `i`: on every
  line in this direction the map is small on an interval of length at most `2v/‖w i‖`
  (project on the direction of `w i`).  Otherwise the constant term dominates, the norm is at
  least `s/2` on the whole cube, and the bound is trivial.

* `gramDet_mul_le_of_opNorm`, `le_gramDet_mul_of_lower` (used in Remark 9.5): if
  `‖X v‖ ≤ c ‖v‖` (resp. `≥`) for all `v`, then `X` multiplies the squared volumes of
  `m`-frames by at most (resp. at least) `c^(2m)`.  Writing `XᵀX = O diag(σ) Oᵀ`, the
  Cauchy–Binet formula gives `gramDet (X M) = ∑_S (∏_{i ∈ S} σ i) minor (Oᵀ M) S ^ 2`, the
  sum over the `m`-subsets `S`, while `gramDet M = ∑_S minor (Oᵀ M) S ^ 2`; and every `σ i` is
  at most (resp. at least) `c ^ 2`.
-/

open MeasureTheory Matrix

namespace RationalBilliards

/-! ### Linear strips -/

section Strips

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- an affine map `x ↦ c + x • u` of the line is small on an interval of length `2v/‖u‖` -/
private lemma volume_norm_add_smul_le (c u : E) (hu : u ≠ 0) (v : ℝ) :
    volume {x : ℝ | ‖c + x • u‖ ≤ v} ≤ ENNReal.ofReal (2 * v / ‖u‖) := by
  have hr : 0 < ‖u‖ := norm_pos_iff.2 hu
  have hsub : {x : ℝ | ‖c + x • u‖ ≤ v} ⊆
      Set.Icc ((-(v * ‖u‖) - inner ℝ c u) / ‖u‖ ^ 2) ((v * ‖u‖ - inner ℝ c u) / ‖u‖ ^ 2) := by
    intro x hx
    have hx' : ‖c + x • u‖ ≤ v := hx
    have h1 : |inner ℝ (c + x • u) u| ≤ ‖c + x • u‖ * ‖u‖ := abs_real_inner_le_norm _ _
    have h2 : inner ℝ (c + x • u) u = inner ℝ c u + x * ‖u‖ ^ 2 := by
      rw [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
    rw [h2] at h1
    have h3 := h1.trans (mul_le_mul_of_nonneg_right hx' hr.le)
    rw [abs_le] at h3
    rw [Set.mem_Icc, div_le_iff₀ (by positivity), le_div_iff₀ (by positivity)]
    constructor <;> linarith [h3.1, h3.2]
  refine (measure_mono hsub).trans ?_
  rw [Real.volume_Icc]
  refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
  field_simp
  ring

/-- **linear strips**: an affine map `t ↦ w₀ + ∑ i, t i • w i` on the unit cube `[0,1]^p` with
one coefficient of norm at least `s > 0` is small (`≤ v`) on a set of measure at most
`(4p+4) v / s`. -/
theorem strip_measure_le {p : ℕ} (w₀ : E) (w : Fin p → E) {s v : ℝ} (hs : 0 < s) (hv : 0 ≤ v)
    (hbig : s ≤ ‖w₀‖ ∨ ∃ i, s ≤ ‖w i‖) :
    volume {t : Fin p → ℝ | t ∈ Set.Icc (0 : Fin p → ℝ) 1 ∧ ‖w₀ + ∑ i, t i • w i‖ ≤ v} ≤
      ENNReal.ofReal ((4 * p + 4) * v / s) := by
  have hp : (0 : ℝ) ≤ p := Nat.cast_nonneg p
  have hp0 : (0 : ℝ) < 2 * p + 2 := by positivity
  by_cases hcase : ∃ i, s / (2 * p + 2) ≤ ‖w i‖
  · -- integrate along the coordinate `i`
    obtain ⟨i, hi⟩ := hcase
    have hwi : 0 < ‖w i‖ := lt_of_lt_of_le (div_pos hs hp0) hi
    have hbound : ENNReal.ofReal (2 * v / ‖w i‖) ≤ ENNReal.ofReal ((4 * p + 4) * v / s) := by
      refine ENNReal.ofReal_le_ofReal ?_
      rw [div_le_div_iff₀ hwi hs]
      rw [div_le_iff₀ hp0] at hi
      nlinarith [mul_le_mul_of_nonneg_left hi hv]
    refine le_trans ?_ hbound
    obtain ⟨n, rfl⟩ : ∃ n, p = n + 1 := ⟨p - 1, by have := i.pos; omega⟩
    obtain ⟨A, hA⟩ : ∃ A : Set (Fin (n + 1) → ℝ), A =
        {t | t ∈ Set.Icc (0 : Fin (n + 1) → ℝ) 1 ∧ ‖w₀ + ∑ i, t i • w i‖ ≤ v} := ⟨_, rfl⟩
    rw [← hA]
    have hAmeas : MeasurableSet A := by
      have hA' : A = Set.Icc (0 : Fin (n + 1) → ℝ) 1 ∩ {t | ‖w₀ + ∑ i, t i • w i‖ ≤ v} := by
        rw [hA]
        rfl
      rw [hA']
      exact (isClosed_Icc.inter (isClosed_le (by fun_prop) continuous_const)).measurableSet
    obtain ⟨e, he⟩ : ∃ e : (Fin (n + 1) → ℝ) ≃ᵐ ℝ × (Fin n → ℝ),
        e = MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) i := ⟨_, rfl⟩
    have hmp : MeasurePreserving e := by
      rw [he]
      exact volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) i
    have hsymm : ∀ x y, e.symm (x, y) = i.insertNth x y := fun x y => by
      rw [he]
      rfl
    rw [← (hmp.symm e).measure_preimage_equiv A, Measure.volume_eq_prod,
      Measure.prod_apply_symm (e.symm.measurable hAmeas)]
    calc ∫⁻ y, volume ((fun x => (x, y)) ⁻¹' (e.symm ⁻¹' A))
        ≤ ∫⁻ y : Fin n → ℝ, (Set.Icc (0 : Fin n → ℝ) 1).indicator
            (fun _ => ENNReal.ofReal (2 * v / ‖w i‖)) y := by
          refine lintegral_mono fun y => ?_
          by_cases hy : y ∈ Set.Icc (0 : Fin n → ℝ) 1
          · rw [Set.indicator_of_mem hy]
            refine le_trans (measure_mono fun x hx => ?_) (volume_norm_add_smul_le
              (w₀ + ∑ j, y j • w (i.succAbove j)) (w i) (norm_pos_iff.1 hwi) v)
            have hx' : e.symm (x, y) ∈ A := hx
            rw [hsymm, hA] at hx'
            have h2 := hx'.2
            rw [Fin.sum_univ_succAbove _ i] at h2
            simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove] at h2
            have h3 : w₀ + ∑ j, y j • w (i.succAbove j) + x • w i =
                w₀ + (x • w i + ∑ j, y j • w (i.succAbove j)) := by abel
            change ‖w₀ + ∑ j, y j • w (i.succAbove j) + x • w i‖ ≤ v
            rw [h3]
            exact h2
          · rw [Set.indicator_of_notMem hy]
            refine le_of_eq ?_
            convert measure_empty (μ := (volume : Measure ℝ))
            refine Set.eq_empty_of_forall_notMem fun x hx => hy ?_
            have hx' : e.symm (x, y) ∈ A := hx
            rw [hsymm, hA] at hx'
            have h1 := hx'.1
            exact ⟨fun j => by simpa using h1.1 (i.succAbove j),
              fun j => by simpa using h1.2 (i.succAbove j)⟩
      _ = ENNReal.ofReal (2 * v / ‖w i‖) := by
          rw [lintegral_indicator measurableSet_Icc, lintegral_const,
            Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, Real.volume_Icc_pi]
          simp
  · -- the constant term dominates
    push Not at hcase
    have hw0 : s ≤ ‖w₀‖ := by
      rcases hbig with h | ⟨i, hi⟩
      · exact h
      · exfalso
        have h1 := hcase i
        have h2 : s / (2 * p + 2) ≤ s := div_le_self hs.le (by linarith)
        linarith
    by_cases hvs : v < s / 2
    · have hempty : {t : Fin p → ℝ |
          t ∈ Set.Icc (0 : Fin p → ℝ) 1 ∧ ‖w₀ + ∑ i, t i • w i‖ ≤ v} = ∅ := by
        refine Set.eq_empty_of_forall_notMem fun t ht => ?_
        have ht' : t ∈ Set.Icc (0 : Fin p → ℝ) 1 ∧ ‖w₀ + ∑ i, t i • w i‖ ≤ v := ht
        have hsum : ‖∑ i, t i • w i‖ ≤ s / 2 := by
          calc ‖∑ i, t i • w i‖ ≤ ∑ i, ‖t i • w i‖ := norm_sum_le _ _
            _ ≤ ∑ _i : Fin p, s / (2 * p + 2) := Finset.sum_le_sum fun i _ => by
                rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (ht'.1.1 i)]
                calc t i * ‖w i‖ ≤ 1 * ‖w i‖ :=
                      mul_le_mul_of_nonneg_right (ht'.1.2 i) (norm_nonneg _)
                  _ ≤ s / (2 * p + 2) := by
                      rw [one_mul]
                      exact (hcase i).le
            _ = p * (s / (2 * p + 2)) := by simp
            _ ≤ s / 2 := by
                rw [← mul_div_assoc, div_le_div_iff₀ hp0 two_pos]
                nlinarith
        have h3 : ‖w₀‖ ≤ ‖w₀ + ∑ i, t i • w i‖ + ‖∑ i, t i • w i‖ := by
          have h := norm_sub_le (w₀ + ∑ i, t i • w i) (∑ i, t i • w i)
          simpa using h
        linarith [ht'.2]
      rw [hempty, measure_empty]
      exact zero_le
    · push Not at hvs
      refine le_trans (measure_mono fun t ht => ht.1) ?_
      rw [Real.volume_Icc_pi]
      simp only [Pi.one_apply, Pi.zero_apply, sub_zero, ENNReal.ofReal_one,
        Finset.prod_const_one]
      rw [← ENNReal.ofReal_one]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [le_div_iff₀ hs]
      nlinarith [mul_nonneg hp hv]

end Strips

/-! ### Volumes under maps with bounded norm -/

section Volumes

variable {d e m : ℕ}

/-- `(A u) ⬝ (A u') = u ⬝ (AᵀA u')` -/
private lemma mulVec_dotProduct_mulVec (A : Matrix (Fin e) (Fin d) ℝ) (u u' : Fin d → ℝ) :
    (A *ᵥ u) ⬝ᵥ (A *ᵥ u') = u ⬝ᵥ ((A.transpose * A) *ᵥ u') := by
  rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec u, Matrix.vecMul_transpose]

/-- the eigenvalues of `XᵀX` are values of `‖X v‖²` at unit vectors -/
private lemma exists_unit_dotProduct_eq (X : Matrix (Fin e) (Fin d) ℝ)
    {O : Matrix (Fin d) (Fin d) ℝ} {σ : Fin d → ℝ} (hO : O.transpose * O = 1)
    (hG : X.transpose * X = O * Matrix.diagonal σ * O.transpose) (i : Fin d) :
    ∃ v : Fin d → ℝ, v ⬝ᵥ v = 1 ∧ (X *ᵥ v) ⬝ᵥ (X *ᵥ v) = σ i := by
  refine ⟨O *ᵥ Pi.single i 1, ?_, ?_⟩
  · rw [mulVec_dotProduct_mulVec, hO, Matrix.one_mulVec]
    simp
  · have h : (O * Matrix.diagonal σ * O.transpose) *ᵥ (O *ᵥ Pi.single i 1) =
        O *ᵥ (Matrix.diagonal σ *ᵥ Pi.single i 1) := by
      rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, hO, Matrix.mul_one, Matrix.mulVec_mulVec]
    rw [mulVec_dotProduct_mulVec, hG, h, mulVec_dotProduct_mulVec, hO, Matrix.one_mulVec]
    simp

/-- the volume of `X * M` through the eigenvalues of `XᵀX` (Cauchy–Binet) -/
private lemma gramDet_mul_eq_sum (X : Matrix (Fin e) (Fin d) ℝ) (M : Matrix (Fin d) (Fin m) ℝ)
    {O : Matrix (Fin d) (Fin d) ℝ} {σ : Fin d → ℝ}
    (hG : X.transpose * X = O * Matrix.diagonal σ * O.transpose) :
    gramDet (X * M) = ∑ S : {S : Finset (Fin d) // S.card = m},
      (∏ i, σ (subsetEmb S i)) * minor (O.transpose * M) S ^ 2 := by
  have h1 : (X * M).transpose * (X * M) =
      ((O.transpose * M).transpose * Matrix.diagonal σ) * (O.transpose * M) := by
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose]
    calc M.transpose * X.transpose * (X * M) = M.transpose * (X.transpose * X) * M := by
          simp only [Matrix.mul_assoc]
      _ = M.transpose * O * Matrix.diagonal σ * (O.transpose * M) := by
          rw [hG]
          simp only [Matrix.mul_assoc]
  rw [gramDet, h1, det_mul_eq_sum_minors]
  refine Finset.sum_congr rfl fun S _ => ?_
  have h2 : ((O.transpose * M).transpose * Matrix.diagonal σ).submatrix id (subsetEmb S) =
      ((O.transpose * M).submatrix (subsetEmb S) id).transpose *
        Matrix.diagonal (σ ∘ subsetEmb S) := by
    ext i j
    simp only [Matrix.submatrix_apply, Matrix.mul_diagonal, Matrix.transpose_apply, id,
      Function.comp_apply]
  rw [h2, Matrix.det_mul, Matrix.det_transpose, Matrix.det_diagonal, minor]
  simp only [Function.comp_apply]
  ring

/-- volumes of `m`-frames grow at most by `c^m` under a map of Euclidean operator norm `≤ c` -/
theorem gramDet_mul_le_of_opNorm (X : Matrix (Fin e) (Fin d) ℝ)
    (M : Matrix (Fin d) (Fin m) ℝ) {c : ℝ} (_hc : 0 ≤ c)
    (hX : ∀ v : Fin d → ℝ, (X *ᵥ v) ⬝ᵥ (X *ᵥ v) ≤ c ^ 2 * (v ⬝ᵥ v)) :
    gramDet (X * M) ≤ c ^ (2 * m) * gramDet M := by
  obtain ⟨O, σ, hO, hσ, -, hG⟩ := exists_orthogonal_diag_sorted_of_gram X
  have hO' : O.transpose.transpose * O.transpose = 1 := by
    rw [Matrix.transpose_transpose]
    exact mul_eq_one_comm.1 hO
  have hσc : ∀ i, σ i ≤ c ^ 2 := fun i => by
    obtain ⟨v, hv1, hv2⟩ := exists_unit_dotProduct_eq X hO hG i
    have h := hX v
    rwa [hv1, hv2, mul_one] at h
  rw [gramDet_mul_eq_sum X M hG, ← gramDet_orthogonal_mul hO' M, gramDet,
    det_transpose_mul_self_eq_sum_sq, Finset.mul_sum]
  refine Finset.sum_le_sum fun S _ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  calc ∏ i, σ (subsetEmb S i) ≤ ∏ _i : Fin m, c ^ 2 :=
        Finset.prod_le_prod₀ (fun i _ => hσ _) fun i _ => hσc _
    _ = c ^ (2 * m) := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, pow_mul]

/-- and from below: if `‖X v‖ ≥ c ‖v‖` then volumes grow at least by `c^m` -/
theorem le_gramDet_mul_of_lower (X : Matrix (Fin e) (Fin d) ℝ)
    (M : Matrix (Fin d) (Fin m) ℝ) {c : ℝ} (_hc : 0 ≤ c)
    (hX : ∀ v : Fin d → ℝ, c ^ 2 * (v ⬝ᵥ v) ≤ (X *ᵥ v) ⬝ᵥ (X *ᵥ v)) :
    c ^ (2 * m) * gramDet M ≤ gramDet (X * M) := by
  obtain ⟨O, σ, hO, -, -, hG⟩ := exists_orthogonal_diag_sorted_of_gram X
  have hO' : O.transpose.transpose * O.transpose = 1 := by
    rw [Matrix.transpose_transpose]
    exact mul_eq_one_comm.1 hO
  have hσc : ∀ i, c ^ 2 ≤ σ i := fun i => by
    obtain ⟨v, hv1, hv2⟩ := exists_unit_dotProduct_eq X hO hG i
    have h := hX v
    rwa [hv1, hv2, mul_one] at h
  rw [gramDet_mul_eq_sum X M hG, ← gramDet_orthogonal_mul hO' M, gramDet,
    det_transpose_mul_self_eq_sum_sq, Finset.mul_sum]
  refine Finset.sum_le_sum fun S _ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  calc c ^ (2 * m) = ∏ _i : Fin m, c ^ 2 := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, pow_mul]
    _ ≤ ∏ i, σ (subsetEmb S i) :=
        Finset.prod_le_prod₀ (fun i _ => sq_nonneg c) fun i _ => hσc _

end Volumes

end RationalBilliards
