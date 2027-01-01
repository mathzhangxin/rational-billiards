/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec14_Billiards.TorusOnePoint
import Mathlib.NumberTheory.Modular

/-!
# The invariant probability measure on the space of tori

"If `X` is a torus with one marked point, then `μ_X` is the invariant probability measure on the
space `SL(2,ℝ)/SL(2,ℤ)` of such tori" (tex 277–278).  Its existence, that is, the finiteness of the
covolume of `SL(2,ℤ)`, is proved here with Lebesgue measure on the matrices:

* `Haar.exists_red`: every matrix has a multiple by `SL(2,ℤ)` whose second column `v` is short,
  `‖v‖² ≤ 2`, and whose first column `u` satisfies `|⟨u, v⟩| ≤ ‖v‖² / 2`; `Haar.μ_red_lt_top`: these
  matrices have finite measure;
* **`Haar.exists_measure`**: the invariant probability measure on `SL(2,ℝ)/SL(2,ℤ)` and a
  measurable choice of a matrix in each class.
-/

open Set Filter Topology MeasureTheory Function Dynamics Matrix
open scoped ENNReal MatrixGroups Real

namespace RationalBilliards
namespace Sat18Cnt
namespace Haar

/-- (D) pairs of columns -/
abbrev Col : Type := (Fin 2 → ℝ) × (Fin 2 → ℝ)

/-- (D) the matrix with these columns -/
def mat (e : Col) : Matrix (Fin 2) (Fin 2) ℝ := !![e.1 0, e.2 0; e.1 1, e.2 1]

/-- (D) the determinant -/
def dt (e : Col) : ℝ := e.1 0 * e.2 1 - e.2 0 * e.1 1

lemma det_mat (e : Col) : (mat e).det = dt e := by rw [mat, det_fin_two_of, dt]

lemma continuous_dt : Continuous dt := by unfold dt; fun_prop

/-- (D) the action from the left on the columns -/
noncomputable def act (g : Matrix (Fin 2) (Fin 2) ℝ) (e : Col) : Col :=
  (g.mulVec e.1, g.mulVec e.2)

lemma mat_act (g : Matrix (Fin 2) (Fin 2) ℝ) (e : Col) : mat (act g e) = g * mat e := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [mat, act, Matrix.mul_apply]

lemma dt_act (g : SL(2, ℝ)) (e : Col) : dt (act g.val e) = dt e := by
  rw [← det_mat, mat_act, det_mul, g.det_coe, one_mul, det_mat]

lemma measurePreserving_act (g : SL(2, ℝ)) : MeasurePreserving (act g.val) := by
  have h : MeasurePreserving (fun u : Fin 2 → ℝ => g.val.mulVec u) := by
    refine ⟨by fun_prop, ?_⟩
    have h1 := Real.map_matrix_volume_pi_eq_smul_volume_pi (M := g.val) (by simp)
    have h2 : |(g.val.det)⁻¹| = 1 := by simp
    rw [h2] at h1
    exact (by simpa only [ENNReal.ofReal_one, one_smul] using h1 :
      Measure.map (⇑g.val.mulVecLin) volume = volume)
  exact h.prod h

/-- (D) the transposition, on the columns -/
noncomputable def tr : Col →ₗ[ℝ] Col where
  toFun e := (![e.1 0, e.2 0], ![e.1 1, e.2 1])
  map_add' x y := by ext i <;> fin_cases i <;> simp
  map_smul' c x := by ext i <;> fin_cases i <;> simp

lemma tr_tr (e : Col) : tr (tr e) = e := by
  ext i <;> fin_cases i <;> simp [tr]

lemma mat_tr (e : Col) : mat (tr e) = (mat e)ᵀ := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [mat, tr]

lemma measurePreserving_tr : MeasurePreserving (tr : Col → Col) := by
  have h : LinearMap.det tr * LinearMap.det tr = 1 := by
    rw [← LinearMap.det_comp, show tr ∘ₗ tr = LinearMap.id from LinearMap.ext tr_tr,
      LinearMap.det_id]
  have h0 : LinearMap.det tr ≠ 0 := fun h0 => by simp [h0] at h
  have _ : (volume : Measure Col).IsAddHaarMeasure :=
    Measure.prod.instIsAddHaarMeasure (volume : Measure (Fin 2 → ℝ)) (volume : Measure (Fin 2 → ℝ))
  refine ⟨tr.continuous_of_finiteDimensional.measurable, ?_⟩
  rw [Measure.map_linearMap_addHaar_eq_smul_addHaar _ h0]
  have h1 : |(LinearMap.det tr)⁻¹| = 1 := by
    have h2 := congrArg abs h
    rw [abs_mul, abs_one] at h2
    have h3 : |LinearMap.det tr| = 1 := by nlinarith [abs_nonneg (LinearMap.det tr)]
    rw [abs_inv, h3, inv_one]
  rw [h1]; simp

/-- (D) the action from the right on the columns -/
noncomputable def ract (g : SL(2, ℝ)) (e : Col) : Col := tr (act g.valᵀ (tr e))

lemma mat_ract (g : SL(2, ℝ)) (e : Col) : mat (ract g e) = mat e * g.val := by
  rw [ract, mat_tr, mat_act, mat_tr, ← transpose_mul, transpose_transpose]

lemma dt_ract (g : SL(2, ℝ)) (e : Col) : dt (ract g e) = dt e := by
  rw [← det_mat, mat_ract, det_mul, g.det_coe, mul_one, det_mat]

lemma measurePreserving_ract (g : SL(2, ℝ)) : MeasurePreserving (ract g) :=
  measurePreserving_tr.comp ((measurePreserving_act g.transpose).comp measurePreserving_tr)

/-- (D) the matrices with `0 < det ≤ 1` -/
def W : Set Col := {e | 0 < dt e ∧ dt e ≤ 1}

lemma measurableSet_W : MeasurableSet W :=
  (measurableSet_lt (f := fun _ => (0 : ℝ)) measurable_const continuous_dt.measurable).inter
    (measurableSet_le (g := fun _ => (1 : ℝ)) continuous_dt.measurable measurable_const)

open Classical in
/-- (D) the matrix of determinant one on the ray of a matrix of positive determinant -/
noncomputable def nrm (e : Col) : SL(2, ℝ) :=
  if h : 0 < dt e then ⟨(√(dt e))⁻¹ • mat e, by
    rw [det_smul, det_mat, Fintype.card_fin, inv_pow, Real.sq_sqrt h.le, inv_mul_cancel₀ h.ne']⟩
  else 1

lemma nrm_val {e : Col} (h : 0 < dt e) : (nrm e).val = (√(dt e))⁻¹ • mat e := by
  simp only [nrm, h, ↓reduceDIte]

lemma measurable_nrm : Measurable nrm := by
  refine Measurable.subtype_mk (p := fun A : Matrix (Fin 2) (Fin 2) ℝ => A.det = 1)
    (f := fun e => (nrm e).val) ?_ (h := fun e => (nrm e).2)
  have h : (fun e => (nrm e).val) = fun e => if 0 < dt e then (√(dt e))⁻¹ • mat e else 1 := by
    funext e; split_ifs with h
    · exact nrm_val h
    · simp [nrm, h]
  rw [h]
  refine Measurable.ite (measurableSet_lt measurable_const continuous_dt.measurable) ?_
    measurable_const
  have h1 := continuous_dt.measurable
  have h2 : Continuous mat := by unfold mat; fun_prop
  exact Measurable.smul (f := fun e => (√(dt e))⁻¹) (by fun_prop) h2.measurable

/-- (D) the invariant measure on `SL(2, ℝ)` -/
noncomputable def μ : Measure SL(2, ℝ) := (volume.restrict W).map nrm

lemma μ_apply {B : Set SL(2, ℝ)} (hB : MeasurableSet B) : μ B = volume (nrm ⁻¹' B ∩ W) := by
  rw [μ, Measure.map_apply measurable_nrm hB, Measure.restrict_apply (measurable_nrm hB)]

lemma map_of {f : Col → Col} {k : SL(2, ℝ) → SL(2, ℝ)} (hf : MeasurePreserving f)
    (hk : Measurable k) (hd : ∀ e, dt (f e) = dt e) (h : ∀ e ∈ W, k (nrm e) = nrm (f e)) :
    μ.map k = μ := by
  have h1 : f ⁻¹' W = W := by ext e; simp only [W, mem_preimage, mem_ofPred_eq, hd]
  have h2 := hf.restrict_preimage measurableSet_W
  rw [h1] at h2
  rw [μ, Measure.map_map hk measurable_nrm, ← h2.map_eq,
    Measure.map_map measurable_nrm h2.measurable, h2.map_eq]
  refine Measure.map_congr ?_
  filter_upwards [ae_restrict_mem measurableSet_W] with e he
  exact h e he

instance : μ.IsMulLeftInvariant := ⟨fun g => map_of (measurePreserving_act g)
  (measurable_const_mul g) (dt_act g) fun e he => by
    apply Subtype.ext
    change g.val * (nrm e).val = _
    rw [nrm_val he.1, nrm_val (by rw [dt_act]; exact he.1), dt_act, mat_act, mul_smul_comm]⟩

instance : μ.IsMulRightInvariant := ⟨fun g => map_of (measurePreserving_ract g)
  (measurable_mul_const g) (dt_ract g) fun e he => by
    apply Subtype.ext
    change (nrm e).val * g.val = _
    rw [nrm_val he.1, nrm_val (by rw [dt_ract]; exact he.1), dt_ract, mat_ract, smul_mul_assoc]⟩

/-! ### Short matrices -/

/-- (D) the second column is short and the first one is nearly orthogonal to it -/
def Red : Set SL(2, ℝ) := {g | g.val 0 1 ^ 2 + g.val 1 1 ^ 2 ≤ 2 ∧
  |g.val 0 0 * g.val 0 1 + g.val 1 0 * g.val 1 1| ≤ (g.val 0 1 ^ 2 + g.val 1 1 ^ 2) / 2}

/-- **reduction**: every class of `SL(2, ℝ) / SL(2, ℤ)` has a short matrix -/
theorem exists_red (g : SL(2, ℝ)) : ∃ γ ∈ specialLinearIntSubgroup 2, g * γ ∈ Red := by
  obtain ⟨γ, hγ⟩ := ModularGroup.exists_smul_mem_fd (g.transpose • UpperHalfPlane.I)
  refine ⟨(SpecialLinearGroup.map (Int.castRingHom ℝ) γ).transpose, ⟨γ.transpose, ?_⟩, ?_⟩
  · exact Subtype.ext (by ext i j; rfl)
  set h : SL(2, ℝ) := SpecialLinearGroup.map (Int.castRingHom ℝ) γ * g.transpose with hh
  have h1 : γ • g.transpose • UpperHalfPlane.I = h • UpperHalfPlane.I := by
    rw [hh, mul_smul]; rfl
  have h2 : g * (SpecialLinearGroup.map (Int.castRingHom ℝ) γ).transpose = h.transpose := by
    apply Subtype.ext
    change g.val * (SpecialLinearGroup.map (Int.castRingHom ℝ) γ).valᵀ =
      ((SpecialLinearGroup.map (Int.castRingHom ℝ) γ).val * g.valᵀ)ᵀ
    rw [transpose_mul, transpose_transpose]
  rw [h1] at hγ
  rw [h2]
  have hdet : h.val 0 0 * h.val 1 1 - h.val 0 1 * h.val 1 0 = 1 := by
    rw [← det_fin_two]; exact h.2
  set r : ℝ := h.val 1 0 ^ 2 + h.val 1 1 ^ 2 with hr
  have hr0 : 0 < r := by
    rcases eq_or_ne (h.val 1 0) 0 with h3 | h3
    · have h4 : h.val 1 1 ≠ 0 := fun h4 => by rw [h3, h4] at hdet; simp at hdet
      have := sq_pos_of_ne_zero h4
      nlinarith [sq_nonneg (h.val 1 0)]
    · have := sq_pos_of_ne_zero h3
      nlinarith [sq_nonneg (h.val 1 1)]
  have h3 : ((h • UpperHalfPlane.I : UpperHalfPlane) : ℂ) =
      ⟨(h.val 0 0 * h.val 1 0 + h.val 0 1 * h.val 1 1) / r, 1 / r⟩ := by
    rw [UpperHalfPlane.coe_specialLinearGroup_apply, div_eq_iff]
    · apply Complex.ext
      · simp; field_simp; rw [hr]; linear_combination -h.val 1 0 * hdet
      · simp; field_simp; rw [hr]; linear_combination h.val 1 1 * hdet
    · intro h0
      have h5 := congrArg Complex.re h0
      have h6 := congrArg Complex.im h0
      simp at h5 h6
      rw [hr, h5, h6] at hr0; simp at hr0
  obtain ⟨h4, h5⟩ := hγ
  have h6 : (h • UpperHalfPlane.I : UpperHalfPlane).re =
      (h.val 0 0 * h.val 1 0 + h.val 0 1 * h.val 1 1) / r := congrArg Complex.re h3
  rw [h3, Complex.normSq_mk] at h4
  rw [h6, abs_div, abs_of_pos hr0, div_le_iff₀ hr0] at h5
  have h7 : ((h.val 0 0 * h.val 1 0 + h.val 0 1 * h.val 1 1) / r) ^ 2 ≤ 1 / 4 := by
    rw [div_pow, div_le_iff₀ (by positivity), ← sq_abs]
    nlinarith [abs_nonneg (h.val 0 0 * h.val 1 0 + h.val 0 1 * h.val 1 1)]
  have h8 : 3 / 4 ≤ (1 / r) ^ 2 := by nlinarith
  have h9 : r ≤ 2 := by
    rw [div_pow, one_pow, div_le_div_iff₀ (by norm_num) (by positivity)] at h8
    nlinarith
  refine ⟨?_, ?_⟩
  · simpa [SpecialLinearGroup.transpose, hr] using h9
  · have h10 : h.transpose.val 0 0 * h.transpose.val 0 1 + h.transpose.val 1 0 *
        h.transpose.val 1 1 = h.val 0 0 * h.val 1 0 + h.val 0 1 * h.val 1 1 := by
      simp [SpecialLinearGroup.transpose]
    rw [h10]
    refine h5.trans (le_of_eq ?_)
    simp [SpecialLinearGroup.transpose, hr]; ring

lemma measurableSet_red : MeasurableSet Red := by
  have h : ∀ i j, Continuous fun g : SL(2, ℝ) => g.val i j := fun i j =>
    (continuous_apply_apply i j).comp continuous_subtypeVal
  have h1 := h 0 0
  have h2 := h 0 1
  have h3 := h 1 0
  have h4 := h 1 1
  have h5 : IsClosed {g : SL(2, ℝ) | g.val 0 1 ^ 2 + g.val 1 1 ^ 2 ≤ 2} :=
    isClosed_le (by fun_prop) (by fun_prop)
  have h6 : IsClosed {g : SL(2, ℝ) | |g.val 0 0 * g.val 0 1 + g.val 1 0 * g.val 1 1| ≤
      (g.val 0 1 ^ 2 + g.val 1 1 ^ 2) / 2} := isClosed_le (by fun_prop) (by fun_prop)
  exact (h5.inter h6).measurableSet

/-- for a given second column the first columns fill a rectangle of area one -/
lemma volume_slice {v : Fin 2 → ℝ} (hv : 0 < v 0 ^ 2 + v 1 ^ 2) :
    volume {u : Fin 2 → ℝ | |u 0 * v 0 + u 1 * v 1| ≤ (v 0 ^ 2 + v 1 ^ 2) / 2 ∧
      0 < u 0 * v 1 - v 0 * u 1 ∧ u 0 * v 1 - v 0 * u 1 ≤ 1} ≤ 1 := by
  set r := v 0 ^ 2 + v 1 ^ 2 with hr
  set M : Matrix (Fin 2) (Fin 2) ℝ := !![v 0, v 1; v 1, -v 0] with hM
  have hdet : M.det = -r := by rw [hM, det_fin_two_of]; ring
  have h1 : {u : Fin 2 → ℝ | |u 0 * v 0 + u 1 * v 1| ≤ r / 2 ∧
      0 < u 0 * v 1 - v 0 * u 1 ∧ u 0 * v 1 - v 0 * u 1 ≤ 1} ⊆
      M.mulVecLin ⁻¹' (Set.pi univ ![Icc (-(r / 2)) (r / 2), Icc 0 1]) := by
    rintro u ⟨h1, h2, h3⟩
    rw [abs_le] at h1
    rw [mem_preimage, mem_univ_pi]
    have h4 : M.mulVecLin u 0 = u 0 * v 0 + u 1 * v 1 := by
      simp [hM, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
    have h5 : M.mulVecLin u 1 = u 0 * v 1 - v 0 * u 1 := by
      simp [hM, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
    intro i
    fin_cases i
    · change M.mulVecLin u 0 ∈ Icc _ _
      rw [h4]; exact h1
    · change M.mulVecLin u 1 ∈ Icc _ _
      rw [h5]; exact ⟨h2.le, h3⟩
  refine (measure_mono h1).trans ?_
  have h2 : LinearMap.det M.mulVecLin = -r := by rw [Matrix.det_mulVecLin, hdet]
  rw [Measure.addHaar_preimage_linearMap _ (by rw [h2]; exact neg_ne_zero.2 hv.ne'), h2,
    volume_pi_pi, Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Real.volume_Icc]
  rw [← ENNReal.ofReal_mul (by linarith), ← ENNReal.ofReal_mul (by positivity), abs_inv, abs_neg,
    abs_of_pos hv, show r⁻¹ * ((r / 2 - -(r / 2)) * (1 - 0)) = 1 by field_simp; ring]
  simp

/-- **the short matrices have finite measure** -/
theorem μ_red_lt_top : μ Red < ∞ := by
  rw [μ_apply measurableSet_red]
  set B : Set Col := {e | (0 < dt e ∧ dt e ≤ 1) ∧ e.2 0 ^ 2 + e.2 1 ^ 2 ≤ 2 ∧
    |e.1 0 * e.2 0 + e.1 1 * e.2 1| ≤ (e.2 0 ^ 2 + e.2 1 ^ 2) / 2} with hB
  have hBm : MeasurableSet B := by
    have h5 : IsClosed {e : Col | e.2 0 ^ 2 + e.2 1 ^ 2 ≤ 2} :=
      isClosed_le (by fun_prop) (by fun_prop)
    have h6 : IsClosed {e : Col | |e.1 0 * e.2 0 + e.1 1 * e.2 1| ≤
        (e.2 0 ^ 2 + e.2 1 ^ 2) / 2} := isClosed_le (by fun_prop) (by fun_prop)
    exact measurableSet_W.inter (h5.inter h6).measurableSet
  have h1 : nrm ⁻¹' Red ∩ W ⊆ B := by
    rintro e ⟨⟨h1, h2⟩, h3⟩
    have hd := h3.1
    set t := (√(dt e))⁻¹ with ht
    have ht2 : t ^ 2 * dt e = 1 := by
      rw [ht, inv_pow, Real.sq_sqrt hd.le, inv_mul_cancel₀ hd.ne']
    have ht0 : 0 < t ^ 2 := by
      rcases (sq_nonneg t).eq_or_lt with h | h
      · rw [← h] at ht2; simp at ht2
      · exact h
    rw [nrm_val hd, ← ht] at h1 h2
    change (t * e.2 0) ^ 2 + (t * e.2 1) ^ 2 ≤ 2 at h1
    change |t * e.1 0 * (t * e.2 0) + t * e.1 1 * (t * e.2 1)| ≤
      ((t * e.2 0) ^ 2 + (t * e.2 1) ^ 2) / 2 at h2
    refine ⟨h3, ?_, ?_⟩
    · have h4 : t ^ 2 * (e.2 0 ^ 2 + e.2 1 ^ 2) ≤ t ^ 2 * (2 * dt e) := by
        calc t ^ 2 * (e.2 0 ^ 2 + e.2 1 ^ 2) = (t * e.2 0) ^ 2 + (t * e.2 1) ^ 2 := by ring
          _ ≤ 2 := h1
          _ = _ := by linear_combination -2 * ht2
      have h5 := le_of_mul_le_mul_left h4 ht0
      linarith [h3.2]
    · refine le_of_mul_le_mul_left ?_ ht0
      rw [← abs_of_pos ht0, ← abs_mul, abs_of_pos ht0]
      calc |t ^ 2 * (e.1 0 * e.2 0 + e.1 1 * e.2 1)|
          = |t * e.1 0 * (t * e.2 0) + t * e.1 1 * (t * e.2 1)| := by congr 1; ring
        _ ≤ _ := h2
        _ = _ := by ring
  refine (measure_mono h1).trans_lt ?_
  rw [Measure.volume_eq_prod, Measure.prod_apply_symm hBm]
  have h2 : ∀ᵐ v : Fin 2 → ℝ, volume ((fun u => (u, v)) ⁻¹' B) ≤
      (Set.pi univ fun _ : Fin 2 => Icc (-2 : ℝ) 2).indicator 1 v := by
    filter_upwards [compl_mem_ae_iff.2 (measure_singleton (0 : Fin 2 → ℝ))] with v hv
    by_cases h3 : v 0 ^ 2 + v 1 ^ 2 ≤ 2
    · have h4 : v ∈ Set.pi univ fun _ : Fin 2 => Icc (-2 : ℝ) 2 := by
        intro i _
        fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one] <;> constructor <;>
          nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
      rw [indicator_of_mem h4, Pi.one_apply]
      have h5 : 0 < v 0 ^ 2 + v 1 ^ 2 := by
        rcases (add_nonneg (sq_nonneg (v 0)) (sq_nonneg (v 1))).eq_or_lt with h | h
        · refine absurd ?_ hv
          rw [mem_singleton_iff]; ext i
          fin_cases i <;> simp <;> nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
        · exact h
      refine (measure_mono ?_).trans (volume_slice h5)
      exact fun u hu => ⟨hu.2.2, hu.1.1, hu.1.2⟩
    · have h4 : (fun u => (u, v)) ⁻¹' B = ∅ :=
        eq_empty_of_forall_notMem fun u hu => h3 hu.2.1
      rw [h4, measure_empty]; exact zero_le
  refine (lintegral_mono_ae h2).trans_lt ?_
  rw [lintegral_indicator_one (MeasurableSet.univ_pi fun _ => measurableSet_Icc), volume_pi_pi]
  simp

lemma μ_ne_zero : μ univ ≠ 0 := by
  rw [μ_apply MeasurableSet.univ, preimage_univ, univ_inter]
  have h1 : IsOpen {e : Col | 0 < dt e ∧ dt e < 1} :=
    (isOpen_lt (f := fun _ => (0 : ℝ)) continuous_const continuous_dt).inter
      (isOpen_lt (g := fun _ => (1 : ℝ)) continuous_dt continuous_const)
  have h2 : {e : Col | 0 < dt e ∧ dt e < 1}.Nonempty := ⟨(![1, 0], ![0, 1 / 2]), by
    simp [dt]; norm_num⟩
  have h3 : {e : Col | 0 < dt e ∧ dt e < 1} ⊆ W := fun e he => ⟨he.1, he.2.le⟩
  have _ : (volume : Measure Col).IsAddHaarMeasure :=
    Measure.prod.instIsAddHaarMeasure (volume : Measure (Fin 2 → ℝ)) (volume : Measure (Fin 2 → ℝ))
  exact ((h1.measure_pos _ h2).trans_le (measure_mono h3)).ne'

/-! ### The space of lattices of covolume one -/

/-- (D) the space `SL(2, ℝ) / SL(2, ℤ)` (tex 277) -/
abbrev Lat : Type := SL(2, ℝ) ⧸ specialLinearIntSubgroup 2

/-- **the invariant probability measure on `SL(2, ℝ) / SL(2, ℤ)`** and a measurable choice of a
matrix in each class -/
theorem exists_measure : ∃ (ν : Measure Lat) (s : Lat → SL(2, ℝ)), IsProbabilityMeasure ν ∧
    (∀ g : SL(2, ℝ), MeasurePreserving (g • ·) ν ν) ∧ Measurable s ∧ ∀ y, (s y : Lat) = y := by
  set Γ := specialLinearIntSubgroup 2 with hΓ
  have _ : DiscreteTopology Γ := discreteTopology_specialLinearIntSubgroup 2
  have _ : Countable Γ := Γ.countable_of_discreteTopology
  obtain ⟨FL, hFLm, hFL, -, -, -⟩ := Γ.exists_borel_fundamentalDomain_of_discreteTopology
  set F : Set SL(2, ℝ) := Inv.inv ⁻¹' FL with hF
  have hFm : MeasurableSet F := continuous_inv.measurable hFLm
  have hFe : ∀ g : SL(2, ℝ), ∃ γ : Γ, g * γ ∈ F := fun g => by
    obtain ⟨γ, hγ, -⟩ := hFL g⁻¹
    refine ⟨γ⁻¹, ?_⟩
    rw [hF, mem_preimage, Subgroup.coe_inv, _root_.mul_inv_rev, inv_inv]
    exact hγ
  have hFu : ∀ g ∈ F, ∀ γ : Γ, g * γ ∈ F → γ = 1 := fun g hg γ hγ => by
    obtain ⟨γ₀, -, h⟩ := hFL g⁻¹
    have h1 : (1 : Γ) = γ₀ := h 1 (by
      change (1 : Γ) • g⁻¹ ∈ FL
      rw [one_smul]; exact hg)
    have h2 : γ⁻¹ = γ₀ := h γ⁻¹ (by
      rw [hF, mem_preimage, _root_.mul_inv_rev] at hγ
      exact hγ)
    rw [← h1] at h2
    exact inv_eq_one.1 h2
  have hFD : IsFundamentalDomain Γ.op F μ := by
    refine IsFundamentalDomain.mk' hFm.nullMeasurableSet fun g => ?_
    obtain ⟨γ, hγ⟩ := hFe g
    refine ⟨⟨MulOpposite.op γ, γ.2⟩, hγ, fun δ hδ => ?_⟩
    have h1 : g * γ * ((γ : SL(2, ℝ))⁻¹ * δ.1.unop) ∈ F := by
      rw [mul_assoc, mul_inv_cancel_left]; exact hδ
    have h2 := hFu _ hγ ⟨(γ : SL(2, ℝ))⁻¹ * δ.1.unop, Γ.mul_mem (Γ.inv_mem γ.2) δ.2⟩ h1
    have h3 := congrArg Subtype.val h2
    apply Subtype.ext
    apply MulOpposite.unop_injective
    exact (inv_mul_eq_one.1 h3).symm
  have hlt : μ F ≠ ∞ := by
    refine ne_top_of_le_ne_top μ_red_lt_top.ne ?_
    rw [hFD.measure_eq_tsum Red]
    refine (measure_mono ?_).trans (measure_iUnion_le _)
    intro x hx
    obtain ⟨γ, hγ, h⟩ := exists_red x
    refine mem_iUnion.2 ⟨⟨MulOpposite.op γ, hγ⟩⁻¹, ?_, hx⟩
    rw [mem_smul_set_iff_inv_smul_mem, inv_inv]
    exact h
  have h0 : μ F ≠ 0 := hFD.measure_ne_zero fun h => μ_ne_zero (by rw [h]; rfl)
  have hinv := QuotientGroup.smulInvariantMeasure_quotientProbMeasure hFD
  choose γ hγ using hFe
  set r : SL(2, ℝ) → SL(2, ℝ) := fun g => g * γ g with hr
  have hrc : ∀ (g : SL(2, ℝ)) (δ : Γ), r (g * δ) = r g := fun g δ => by
    have h1 : g * γ g * ((γ g : SL(2, ℝ))⁻¹ * (δ * γ (g * δ))) ∈ F := by
      rw [mul_assoc, mul_inv_cancel_left, ← mul_assoc]; exact hγ (g * δ)
    have h2 := congrArg Subtype.val (hFu _ (hγ g) ((γ g)⁻¹ * (δ * γ (g * δ))) h1)
    have h3 : (δ : SL(2, ℝ)) * γ (g * δ) = γ g := (inv_mul_eq_one.1 h2).symm
    simp only [hr]
    rw [mul_assoc, h3]
  have hrm : Measurable r := by
    intro B hB
    have h1 : r ⁻¹' B = ⋃ δ : Γ, (· * (δ : SL(2, ℝ))) ⁻¹' (F ∩ B) := by
      ext g
      simp only [mem_preimage, mem_iUnion]
      constructor
      · exact fun h => ⟨γ g, hγ g, h⟩
      · rintro ⟨δ, h1, h2⟩
        have h3 : γ (g * δ) = 1 := hFu _ h1 _ (hγ _)
        have h4 : r (g * δ) = g * δ := by simp only [hr]; rw [h3]; simp
        rw [← hrc g δ, h4]; exact h2
    rw [h1]
    exact MeasurableSet.iUnion fun δ => (measurable_mul_const _) (hFm.inter hB)
  refine ⟨QuotientGroup.quotientProbMeasure Γ μ F, fun y => Quotient.liftOn' y r ?_,
    QuotientGroup.isProbabilityMeasure_quotientProbMeasure h0 hlt, fun g => ?_, ?_, ?_⟩
  · intro a b hab
    have h1 := hrc a ⟨a⁻¹ * b, QuotientGroup.leftRel_apply.1 hab⟩
    rw [← h1]; simp
  · exact measurePreserving_smul g _
  · exact QuotientGroup.measurable_from_quotient.2 hrm
  · intro y
    induction y using QuotientGroup.induction_on with
    | H g =>
      change ((g * γ g : SL(2, ℝ)) : Lat) = g
      exact QuotientGroup.mk_mul_of_mem g (γ g).2

end Haar
end Sat18Cnt
end RationalBilliards
