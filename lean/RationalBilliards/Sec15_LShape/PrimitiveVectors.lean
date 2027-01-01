/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec15_LShape.ThinTriangles
import RationalBilliards.Sec14_Billiards.TorusSpace

/-!
# The count of all primitive vectors in a ball (for Veech's lattice orbit formula)

`PrimP`: the primitive integer vectors.  `Nn P g R`, the number of the `p ∈ P` with `|g p| ≤ R`, is
finite for `P ⊆ PrimP`, monotone, at most `18 max(R, 1)²`, and `Nn PrimP g R ~ (6/π) R²`
(`tendsto_prim`; the count is `Torus.ncard_prim_le` and
`Dynamics.tendsto_ncard_planarLatticePrim_div_pi_sq`).
-/

open Set Filter Topology MeasureTheory Function Matrix Dynamics
open scoped ENNReal MatrixGroups Real

namespace RationalBilliards
namespace Sat20

/-- (D) the primitive integer vectors -/
def PrimP : Set (ℤ × ℤ) := {p | Int.gcd p.1 p.2 = 1}

lemma zero_notMem_prim : (0 : ℤ × ℤ) ∉ PrimP := by simp [PrimP]

/-- the `p ∈ P` with `|g p| ≤ R` -/
def cnt (P : Set (ℤ × ℤ)) (g : SL(2, ℝ)) (R : ℝ) : Set (ℤ × ℤ) :=
  {p | p ∈ P ∧ √(nq (ap g (iv p))) ≤ R}

lemma Nn_eq (P : Set (ℤ × ℤ)) (g : SL(2, ℝ)) (R : ℝ) :
    Nn P g R = ((cnt P g R).encard : ℝ≥0∞) := by
  classical
  rw [← ENNReal.tsum_set_one, tsum_subtype (cnt P g R) fun _ => (1 : ℝ≥0∞)]
  refine tsum_congr fun p => ?_
  simp only [cnt, indicator, mem_ofPred_eq]
  congr

lemma vec_eq (g : SL(2, ℝ)) (p : ℤ × ℤ) :
    ‖planarLatticeVec (Sat18Cnt.col g 0) (Sat18Cnt.col g 1) p‖ = √(nq (ap g (iv p))) := by
  rw [planarLatticeVec_def, EuclideanSpace.norm_eq, Fin.sum_univ_two]
  congr 1
  simp only [Real.norm_eq_abs, sq_abs, nq, ap, iv, Sat18Cnt.col, PiLp.add_apply, PiLp.smul_apply,
    smul_eq_mul]
  ring

lemma det_ne (g : SL(2, ℝ)) : planarBasisDet (Sat18Cnt.col g 0) (Sat18Cnt.col g 1) ≠ 0 := by
  rw [Sat18Cnt.planarBasisDet_col]; exact one_ne_zero

lemma image_cnt (g : SL(2, ℝ)) (R : ℝ) :
    planarLatticeVec (Sat18Cnt.col g 0) (Sat18Cnt.col g 1) '' cnt PrimP g R =
      planarLatticePrim (Sat18Cnt.col g 0) (Sat18Cnt.col g 1) ∩ Metric.closedBall 0 R := by
  ext w
  simp only [mem_image, mem_inter_iff, mem_planarLatticePrim_iff, mem_closedBall_zero_iff, cnt,
    PrimP, mem_ofPred_eq]
  constructor
  · rintro ⟨p, ⟨h1, h2⟩, rfl⟩; exact ⟨⟨p, h1, rfl⟩, by rw [vec_eq]; exact h2⟩
  · rintro ⟨⟨p, h1, rfl⟩, h2⟩; exact ⟨p, ⟨h1, by rw [← vec_eq]; exact h2⟩, rfl⟩

lemma finite_cnt_prim (g : SL(2, ℝ)) (R : ℝ) : (cnt PrimP g R).Finite := by
  have h := finite_planarLatticePrim_inter_closedBall (det_ne g) R
  rw [← image_cnt] at h
  exact h.of_finite_image (planarLatticeVec_injective (det_ne g)).injOn

lemma ncard_cnt_prim (g : SL(2, ℝ)) (R : ℝ) : (cnt PrimP g R).ncard =
    (planarLatticePrim (Sat18Cnt.col g 0) (Sat18Cnt.col g 1) ∩ Metric.closedBall 0 R).ncard := by
  rw [← image_cnt, ncard_image_of_injective _ (planarLatticeVec_injective (det_ne g))]

variable {P : Set (ℤ × ℤ)}

lemma finite_cnt (hP : P ⊆ PrimP) (g : SL(2, ℝ)) (R : ℝ) : (cnt P g R).Finite :=
  (finite_cnt_prim g R).subset fun _ h => ⟨hP h.1, h.2⟩

/-- (D) the number of the `p ∈ P` with `|g p| ≤ R` as a real number -/
noncomputable def Nr (P : Set (ℤ × ℤ)) (g : SL(2, ℝ)) (R : ℝ) : ℝ := (cnt P g R).ncard

lemma Nn_eq_ofReal (hP : P ⊆ PrimP) (g : SL(2, ℝ)) (R : ℝ) :
    Nn P g R = ENNReal.ofReal (Nr P g R) := by
  rw [Nn_eq, Nr, ENNReal.ofReal_natCast, ← (finite_cnt hP g R).cast_ncard_eq]; rfl

lemma Nr_nonneg (P : Set (ℤ × ℤ)) (g : SL(2, ℝ)) (R : ℝ) : 0 ≤ Nr P g R := Nat.cast_nonneg _

lemma Nr_le_of (hP : P ⊆ PrimP) {g g' : SL(2, ℝ)} {R R' : ℝ}
    (h : ∀ p ∈ P, √(nq (ap g (iv p))) ≤ R → √(nq (ap g' (iv p))) ≤ R') : Nr P g R ≤ Nr P g' R' := by
  have h1 : cnt P g R ⊆ cnt P g' R' := fun p hp => ⟨hp.1, h p hp.1 hp.2⟩
  unfold Nr
  exact_mod_cast ncard_le_ncard h1 (finite_cnt hP g' R')

lemma Nr_le (hP : P ⊆ PrimP) (g : SL(2, ℝ)) (R : ℝ) : Nr P g R ≤ 18 * max R 1 ^ 2 := by
  have h1 : Nr P g R ≤ Nr PrimP g R := by
    have h2 : cnt P g R ⊆ cnt PrimP g R := fun p hp => ⟨hP hp.1, hp.2⟩
    unfold Nr
    exact_mod_cast ncard_le_ncard h2 (finite_cnt_prim g R)
  refine h1.trans ?_
  rw [Nr, ncard_cnt_prim]
  exact Torus.ncard_prim_le (by rw [Sat18Cnt.planarBasisDet_col, abs_one]) R

/-- the count of all primitive vectors -/
theorem tendsto_prim (g : SL(2, ℝ)) :
    Tendsto (fun R => Nr PrimP g R / R ^ 2) atTop (𝓝 (6 / π)) := by
  have h := (tendsto_ncard_planarLatticePrim_div_pi_sq (v₁ := Sat18Cnt.col g 0)
    (v₂ := Sat18Cnt.col g 1) (by rw [Sat18Cnt.planarBasisDet_col, abs_one])).mul_const π
  have hπ := Real.pi_ne_zero
  rw [show 6 / π ^ 2 * π = 6 / π by field_simp] at h
  refine h.congr fun R => ?_
  rw [Nr, ncard_cnt_prim]
  field_simp

/-- the triangle contains at most 72 vectors `g p`, `p` primitive -/
lemma Th_le (hP : P ⊆ PrimP) (g : SL(2, ℝ)) : Th P g ≤ ENNReal.ofReal 72 := by
  classical
  have h1 : Th P g ≤ Nn P g 2 := by
    refine tsum_le_tsum fun p => ?_
    split_ifs with h2 h3
    · exact le_rfl
    · refine absurd ⟨h2.1, ?_⟩ h3
      have := nq_le_of_tri h2.2
      exact Real.sqrt_le_iff.2 ⟨by norm_num, by linarith⟩
    · exact zero_le
    · exact le_rfl
  refine h1.trans ?_
  rw [Nn_eq_ofReal hP]
  refine ENNReal.ofReal_le_ofReal ((Nr_le hP g 2).trans ?_)
  norm_num

end Sat20
end RationalBilliards
