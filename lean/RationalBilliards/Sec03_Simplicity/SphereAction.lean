/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec03_Simplicity.ProjMeasure
import Mathlib.Analysis.Matrix.MeasurableSpace
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric

/-!
# The projective action of matrices on the unit sphere

We realise the projective action of an invertible matrix `M` on the unit sphere `Sph q` of `ℝ^q`
(for the sup norm, i.e. the norm of the pi-type `Fin q → ℝ`) by `u ↦ M u / ‖M u‖`.

* `sphAct M` — the action (extended by `u ↦ u` where `M u = 0`, which does not happen for
  invertible `M`);
* `sphAct_one`, `sphAct_mul` — the action property for invertible matrices;
* `lipschitzWith_sphAct` — `sphAct M` is Lipschitz with constant `2 * absSum M * absSum N`
  whenever `N * M = 1`, where `absSum` is the sum of the absolute values of the entries
  (twice a condition number);
* `measurable_sphAct` — joint measurability in the matrix and the point;
* `sph_polyCover` — the sphere is covered by at most `5 ^ q * r ^ (-q)` balls of radius `r`
  (the fibres of a grid map with mesh `1 / ⌈1 / r⌉`);
* `sphAct_mem_cone_iff` — cones do not see the normalisation.
-/

namespace RationalBilliards

/-- The unit sphere of `ℝ^q` for the sup norm. -/
abbrev Sph (q : ℕ) : Type := Metric.sphere (0 : Fin q → ℝ) 1

/-- The sum of the absolute values of the entries of a matrix. -/
def absSum {q : ℕ} (M : Matrix (Fin q) (Fin q) ℝ) : ℝ := ∑ i, ∑ j, |M i j|

/-- The action of a matrix on the unit sphere: `u ↦ M u / ‖M u‖` (and `u ↦ u` where
`M u = 0`). -/
noncomputable def sphAct {q : ℕ} (M : Matrix (Fin q) (Fin q) ℝ) (u : Sph q) : Sph q :=
  if h : M.mulVec (u : Fin q → ℝ) = 0 then u
  else ⟨‖M.mulVec (u : Fin q → ℝ)‖⁻¹ • M.mulVec (u : Fin q → ℝ), by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.2 h)]⟩

lemma absSum_nonneg {q : ℕ} (M : Matrix (Fin q) (Fin q) ℝ) : 0 ≤ absSum M :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _

lemma norm_mulVec_le {q : ℕ} (M : Matrix (Fin q) (Fin q) ℝ) (u : Fin q → ℝ) :
    ‖M.mulVec u‖ ≤ absSum M * ‖u‖ := by
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg (absSum_nonneg M) (norm_nonneg u))).2 fun i => ?_
  rw [Real.norm_eq_abs]
  calc |M.mulVec u i| = |∑ j, M i j * u j| := rfl
    _ ≤ ∑ j, |M i j * u j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j, |M i j| * ‖u‖ := Finset.sum_le_sum fun j _ => by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (by simpa using norm_le_pi_norm u j) (abs_nonneg _)
    _ = (∑ j, |M i j|) * ‖u‖ := (Finset.sum_mul ..).symm
    _ ≤ absSum M * ‖u‖ :=
        mul_le_mul_of_nonneg_right
          (Finset.single_le_sum (f := fun i => ∑ j, |M i j|)
            (fun i _ => Finset.sum_nonneg fun j _ => abs_nonneg _) (Finset.mem_univ i))
          (norm_nonneg u)

lemma sphAct_coe_of_ne {q : ℕ} {M : Matrix (Fin q) (Fin q) ℝ} {u : Sph q}
    (h : M.mulVec (u : Fin q → ℝ) ≠ 0) :
    (sphAct M u : Fin q → ℝ) = ‖M.mulVec (u : Fin q → ℝ)‖⁻¹ • M.mulVec (u : Fin q → ℝ) := by
  simp [sphAct, h]

lemma sphAct_one {q : ℕ} (u : Sph q) : sphAct (1 : Matrix (Fin q) (Fin q) ℝ) u = u := by
  have hu : (u : Fin q → ℝ) ≠ 0 := ne_zero_of_mem_unit_sphere u
  have h1 : (1 : Matrix (Fin q) (Fin q) ℝ).mulVec (u : Fin q → ℝ) ≠ 0 := by
    rwa [Matrix.one_mulVec]
  apply Subtype.ext
  rw [sphAct_coe_of_ne h1, Matrix.one_mulVec, norm_eq_of_mem_sphere u, inv_one, one_smul]

/-- Normalising a positive multiple of a vector gives the normalised vector. -/
private lemma normalize_smul {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E] {c : ℝ}
    (hc : 0 < c) (w : E) : ‖c • w‖⁻¹ • c • w = ‖w‖⁻¹ • w := by
  rw [norm_smul, Real.norm_of_nonneg hc.le, smul_smul, mul_inv, mul_right_comm,
    inv_mul_cancel₀ hc.ne', one_mul]

/-- The action of a product of invertible matrices. -/
lemma sphAct_mul {q : ℕ} {M N : Matrix (Fin q) (Fin q) ℝ} (hM : IsUnit M.det)
    (hN : IsUnit N.det) (u : Sph q) : sphAct (M * N) u = sphAct M (sphAct N u) := by
  have hu : (u : Fin q → ℝ) ≠ 0 := ne_zero_of_mem_unit_sphere u
  have hNu : N.mulVec (u : Fin q → ℝ) ≠ 0 := fun h =>
    hu (Matrix.eq_zero_of_mulVec_eq_zero hN.ne_zero h)
  have hMNu : M.mulVec (N.mulVec (u : Fin q → ℝ)) ≠ 0 := fun h =>
    hNu (Matrix.eq_zero_of_mulVec_eq_zero hM.ne_zero h)
  have hMN : (M * N).mulVec (u : Fin q → ℝ) ≠ 0 := by rwa [← Matrix.mulVec_mulVec]
  have h1 := sphAct_coe_of_ne hNu
  have h2 : M.mulVec (sphAct N u : Fin q → ℝ) ≠ 0 := by
    rw [h1, Matrix.mulVec_smul]
    exact smul_ne_zero (inv_ne_zero (norm_ne_zero_iff.2 hNu)) hMNu
  apply Subtype.ext
  rw [sphAct_coe_of_ne hMN, sphAct_coe_of_ne h2, h1, Matrix.mulVec_smul,
    ← Matrix.mulVec_mulVec, normalize_smul (inv_pos.2 (norm_pos_iff.2 hNu))]

/-- The normalisation map `a ↦ a / ‖a‖` is Lipschitz with constant `2 / ‖a‖` at `a`. -/
private lemma norm_normalize_sub_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b : E} (ha : a ≠ 0) (hb : b ≠ 0) :
    ‖‖a‖⁻¹ • a - ‖b‖⁻¹ • b‖ ≤ 2 * ‖a - b‖ * ‖a‖⁻¹ := by
  have ha' : 0 < ‖a‖ := norm_pos_iff.2 ha
  have hb' : 0 < ‖b‖ := norm_pos_iff.2 hb
  have key : ‖a‖⁻¹ • a - ‖b‖⁻¹ • b = ‖a‖⁻¹ • (a - b) + (‖a‖⁻¹ - ‖b‖⁻¹) • b := by
    rw [smul_sub, sub_smul]; abel
  have h2 : |‖a‖⁻¹ - ‖b‖⁻¹| * ‖b‖ ≤ ‖a - b‖ * ‖a‖⁻¹ := by
    have e : ‖a‖⁻¹ - ‖b‖⁻¹ = (‖b‖ - ‖a‖) * ‖a‖⁻¹ * ‖b‖⁻¹ := by
      field_simp
    rw [e, abs_mul, abs_mul, abs_of_pos (inv_pos.2 ha'), abs_of_pos (inv_pos.2 hb'),
      inv_mul_cancel_right₀ hb'.ne']
    exact mul_le_mul_of_nonneg_right
      ((abs_norm_sub_norm_le b a).trans_eq (norm_sub_rev b a)) (inv_pos.2 ha').le
  calc ‖‖a‖⁻¹ • a - ‖b‖⁻¹ • b‖ ≤ ‖‖a‖⁻¹ • (a - b)‖ + ‖(‖a‖⁻¹ - ‖b‖⁻¹) • b‖ := by
        rw [key]; exact norm_add_le _ _
    _ = ‖a - b‖ * ‖a‖⁻¹ + |‖a‖⁻¹ - ‖b‖⁻¹| * ‖b‖ := by
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_pos (inv_pos.2 ha'), mul_comm]
    _ ≤ 2 * ‖a - b‖ * ‖a‖⁻¹ := by linarith

/-- If `N * M = 1` then `M` does not kill unit vectors, with a quantitative lower bound. -/
private lemma one_le_absSum_mul_norm {q : ℕ} {M N : Matrix (Fin q) (Fin q) ℝ} (h : N * M = 1)
    (u : Sph q) : 1 ≤ absSum N * ‖M.mulVec (u : Fin q → ℝ)‖ := by
  have := norm_mulVec_le N (M.mulVec (u : Fin q → ℝ))
  rwa [Matrix.mulVec_mulVec, h, Matrix.one_mulVec, norm_eq_of_mem_sphere u] at this

/-- The projective action is Lipschitz with constant twice the condition number. -/
lemma lipschitzWith_sphAct {q : ℕ} {M N : Matrix (Fin q) (Fin q) ℝ} (h : N * M = 1) :
    LipschitzWith (Real.toNNReal (2 * absSum M * absSum N)) (sphAct M) := by
  refine LipschitzWith.of_dist_le_mul fun u v => ?_
  rw [Real.coe_toNNReal _
    (mul_nonneg (mul_nonneg zero_le_two (absSum_nonneg M)) (absSum_nonneg N))]
  have pos : ∀ w : Sph q, 0 < ‖M.mulVec (w : Fin q → ℝ)‖ := fun w => by
    have h1 := one_le_absSum_mul_norm h w
    rcases (norm_nonneg (M.mulVec (w : Fin q → ℝ))).eq_or_lt with h0 | h0
    · rw [← h0, mul_zero] at h1; linarith
    · exact h0
  have hu := norm_pos_iff.1 (pos u)
  have hv := norm_pos_iff.1 (pos v)
  have hinv : ‖M.mulVec (u : Fin q → ℝ)‖⁻¹ ≤ absSum N := by
    rw [inv_le_iff_one_le_mul₀ (pos u)]
    exact one_le_absSum_mul_norm h u
  rw [Subtype.dist_eq, sphAct_coe_of_ne hu, sphAct_coe_of_ne hv, dist_eq_norm, Subtype.dist_eq,
    dist_eq_norm]
  calc ‖‖M.mulVec (u : Fin q → ℝ)‖⁻¹ • M.mulVec (u : Fin q → ℝ)
        - ‖M.mulVec (v : Fin q → ℝ)‖⁻¹ • M.mulVec (v : Fin q → ℝ)‖
      ≤ 2 * ‖M.mulVec (u : Fin q → ℝ) - M.mulVec (v : Fin q → ℝ)‖
          * ‖M.mulVec (u : Fin q → ℝ)‖⁻¹ := norm_normalize_sub_le hu hv
    _ ≤ 2 * (absSum M * ‖(u : Fin q → ℝ) - v‖) * absSum N := by
        rw [← Matrix.mulVec_sub]
        exact mul_le_mul (mul_le_mul_of_nonneg_left (norm_mulVec_le M _) zero_le_two) hinv
          (inv_nonneg.2 (norm_nonneg _))
          (mul_nonneg zero_le_two (mul_nonneg (absSum_nonneg M) (norm_nonneg _)))
    _ = 2 * absSum M * absSum N * ‖(u : Fin q → ℝ) - v‖ := by ring

/-- The projective action is jointly measurable in the matrix and the point. -/
lemma measurable_sphAct {q : ℕ} :
    Measurable fun p : Matrix (Fin q) (Fin q) ℝ × Sph q => sphAct p.1 p.2 := by
  have hmul : Measurable fun p : Matrix (Fin q) (Fin q) ℝ × Sph q =>
      p.1.mulVec (p.2 : Fin q → ℝ) := by
    refine measurable_pi_iff.2 fun i => ?_
    change Measurable fun p : Matrix (Fin q) (Fin q) ℝ × Sph q =>
      ∑ j, p.1 i j * (p.2 : Fin q → ℝ) j
    exact Finset.measurable_sum _ fun j _ =>
      (measurable_fst.eval_matrix (i := i) (j := j)).mul
        ((measurable_pi_apply j).comp (measurable_subtypeVal.comp measurable_snd))
  have hcoe : Measurable fun p : Matrix (Fin q) (Fin q) ℝ × Sph q =>
      ((sphAct p.1 p.2 : Sph q) : Fin q → ℝ) := by
    have e : (fun p : Matrix (Fin q) (Fin q) ℝ × Sph q =>
        ((sphAct p.1 p.2 : Sph q) : Fin q → ℝ)) = fun p =>
        if p.1.mulVec (p.2 : Fin q → ℝ) = 0 then (p.2 : Fin q → ℝ)
        else ‖p.1.mulVec (p.2 : Fin q → ℝ)‖⁻¹ • p.1.mulVec (p.2 : Fin q → ℝ) := by
      funext p
      by_cases hp : p.1.mulVec (p.2 : Fin q → ℝ) = 0 <;> simp [sphAct, hp]
    rw [e]
    exact Measurable.ite (hmul (measurableSet_singleton 0))
      (measurable_subtypeVal.comp measurable_snd) (hmul.norm.inv.smul hmul)
  exact hcoe.subtype_mk

/-- Polynomial covering numbers of the sphere. -/
theorem sph_polyCover (q : ℕ) : ∃ C Dim : ℝ, ∀ r : ℝ, 0 < r → r ≤ 1 →
    ∃ F : Finset (Sph q), (F.card : ℝ) ≤ C * r ^ (-Dim) ∧ ∀ y, ∃ z ∈ F, dist y z ≤ r := by
  classical
  refine ⟨5 ^ q, q, fun r hr hr1 => ?_⟩
  -- the mesh
  set m : ℕ := ⌈1 / r⌉₊ with hm
  have h1r : 1 ≤ 1 / r := by rw [le_div_iff₀ hr]; linarith
  have hmge : 1 / r ≤ (m : ℝ) := Nat.le_ceil _
  have hmlt : (m : ℝ) < 1 / r + 1 := Nat.ceil_lt_add_one (by positivity)
  have hmpos : (0 : ℝ) < m := lt_of_lt_of_le (by positivity) hmge
  have hinvm : 1 / (m : ℝ) ≤ r := by
    rw [div_le_iff₀ hmpos]
    have := (div_le_iff₀ hr).1 hmge
    linarith [mul_comm (m : ℝ) r]
  -- the grid map and the box containing its range
  let g : Sph q → Fin q → ℤ := fun u i => ⌊(u : Fin q → ℝ) i * m⌋
  let S : Finset (Fin q → ℤ) := Fintype.piFinset fun _ => Finset.Icc (-(m : ℤ)) m
  have hgS : ∀ u, g u ∈ S := fun u => by
    refine Fintype.mem_piFinset.2 fun i => Finset.mem_Icc.2 ?_
    have hi : |(u : Fin q → ℝ) i| ≤ 1 := by
      have := norm_le_pi_norm (u : Fin q → ℝ) i
      rwa [norm_eq_of_mem_sphere u, Real.norm_eq_abs] at this
    obtain ⟨hlo, hhi⟩ := abs_le.1 hi
    constructor
    · refine Int.le_floor.2 ?_
      push_cast
      nlinarith
    · have h2 : (⌊(u : Fin q → ℝ) i * m⌋ : ℝ) ≤ m :=
        (Int.floor_le _).trans (by nlinarith)
      exact_mod_cast h2
  let f : (Fin q → ℤ) → Finset (Sph q) := fun idx =>
    if h : ∃ u, g u = idx then {h.choose} else ∅
  refine ⟨S.biUnion f, ?_, fun y => ?_⟩
  · -- cardinality
    have hcard : (S.biUnion f).card ≤ S.card * 1 :=
      Finset.card_biUnion_le_card_mul _ _ _ fun idx _ => by
        by_cases h : ∃ u, g u = idx
        · rw [show f idx = {h.choose} from dite_eq_left h, Finset.card_singleton]
        · rw [show f idx = ∅ from dite_eq_right h, Finset.card_empty]
          exact zero_le_one
    have hS : S.card = (2 * m + 1) ^ q := by
      simp only [S, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin, Int.card_Icc]
      congr 1
      omega
    have h5 : ((2 * m + 1 : ℕ) : ℝ) ≤ 5 / r := by
      push_cast
      have : 5 / r = 5 * (1 / r) := by ring
      rw [this]
      linarith
    calc ((S.biUnion f).card : ℝ) ≤ ((2 * m + 1 : ℕ) : ℝ) ^ q := by
          rw [mul_one, hS] at hcard
          exact_mod_cast hcard
      _ ≤ (5 / r) ^ q := pow_le_pow_left₀ (Nat.cast_nonneg _) h5 q
      _ = 5 ^ q * r ^ (-(q : ℝ)) := by
          rw [div_pow, Real.rpow_neg hr.le, Real.rpow_natCast, div_eq_mul_inv]
  · -- every point is close to the chosen point of its fibre
    have hy : ∃ u, g u = g y := ⟨y, rfl⟩
    refine ⟨hy.choose, Finset.mem_biUnion.2 ⟨g y, hgS y, ?_⟩, ?_⟩
    · rw [show f (g y) = {hy.choose} from dite_eq_left hy]
      exact Finset.mem_singleton_self _
    have hz : g hy.choose = g y := hy.choose_spec
    rw [Subtype.dist_eq, dist_pi_le_iff hr.le]
    intro i
    have hfl : ⌊(y : Fin q → ℝ) i * m⌋ = ⌊(hy.choose : Fin q → ℝ) i * m⌋ :=
      (congrFun hz i).symm
    have hlt := Int.abs_sub_lt_one_of_floor_eq_floor hfl
    rw [← sub_mul, abs_mul, abs_of_pos hmpos] at hlt
    rw [Real.dist_eq]
    have h3 : |(y : Fin q → ℝ) i - (hy.choose : Fin q → ℝ) i| < 1 / (m : ℝ) := by
      rw [lt_div_iff₀ hmpos]; exact hlt
    exact (h3.trans_le hinvm).le

/-- Cones do not see the normalisation. -/
lemma sphAct_mem_cone_iff {q : ℕ} {C : Set (Fin q → ℝ)} (hC : IsCone C)
    {M : Matrix (Fin q) (Fin q) ℝ} {u : Sph q} (h : M.mulVec (u : Fin q → ℝ) ≠ 0) :
    (sphAct M u : Fin q → ℝ) ∈ C ↔ M.mulVec (u : Fin q → ℝ) ∈ C := by
  have hn : ‖M.mulVec (u : Fin q → ℝ)‖ ≠ 0 := norm_ne_zero_iff.2 h
  rw [sphAct_coe_of_ne h]
  refine ⟨fun hmem => ?_, fun hmem => hC _ (inv_ne_zero hn) _ hmem⟩
  have := hC _ hn _ hmem
  rwa [smul_smul, mul_inv_cancel₀ hn, one_smul] at this

end RationalBilliards
