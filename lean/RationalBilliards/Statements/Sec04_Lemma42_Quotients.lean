/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Statements.Sec04_Lemmas41_42
import RationalBilliards.Sec07_Leaves.CoordinateData

/-!
# Lemma 4.2 on nested flags: the quotient estimates

"On nested equivariant flags, subtraction gives the corresponding quotient estimates" (tex 1397):
`Setting.lemma_4_2_quotient`.  The Jacobian of a linear map on a quotient `F'/F` is taken for the
Hodge quotient norms (`logJacQuot`), and it is the difference of the Jacobians on `F'` and on `F`
(`logJacQuot_eq`, base times height).

No `sorry`, no axiom of its own.
-/

open MeasureTheory Filter Topology Set Matrix
open scoped ENNReal NNReal MatrixGroups

namespace RationalBilliards
namespace Sat21

open Dynamics Moduli Sat19 Sec13 Thm18 Thm18.Cover Thm18.Cover.FlatBundle Cor59Alg

variable {d l q : ℕ}

/-- (D) the frame of the Hodge-orthogonal representatives modulo the span of `P` of the columns of
`W` -/
noncomputable def resFr (P : Matrix (Fin d) (Fin l) ℝ) (W : Matrix (Fin d) (Fin q) ℝ) :
    Matrix (Fin d) (Fin q) ℝ := W - P * ((Pᵀ * P)⁻¹ * (Pᵀ * W))

/-- (D) `log Jac(A : F'/F → AF'/AF)` for the quotient norms: `P` is a frame of `F` and the classes
of the columns of `W` are a basis of `F'/F`; the volume of these classes for the quotient norm is
the volume of the shortest representatives. -/
noncomputable def logJacQuot (A : Matrix (Fin d) (Fin d) ℝ) (P : Matrix (Fin d) (Fin l) ℝ)
    (W : Matrix (Fin d) (Fin q) ℝ) : ℝ :=
  (Real.log (gramDet (resFr (A * P) (A * W))) - Real.log (gramDet (resFr P W))) / 2

/-- the columns of `resFr` are the shortest representatives -/
theorem resFr_mulVec_single (P : Matrix (Fin d) (Fin l) ℝ) (W : Matrix (Fin d) (Fin q) ℝ)
    (i : Fin q) : (fun a => resFr P W a i) = res P (fun a => W a i) := by
  have e : ∀ {k : ℕ} (M : Matrix (Fin d) (Fin k) ℝ) (j : Fin k),
      (fun a => M a j) = M *ᵥ Pi.single j 1 := fun M j => by rw [Matrix.mulVec_single_one]; rfl
  rw [e, e W, resFr, Matrix.sub_mulVec, res, coef]
  simp only [← Matrix.mulVec_mulVec]

/-- **base times height**: `vol(P, W)² = vol(P)² vol(W mod P)²` -/
theorem gramDet_appendCols {P : Matrix (Fin d) (Fin l) ℝ} (hP : 0 < gramDet P)
    (W : Matrix (Fin d) (Fin q) ℝ) :
    gramDet (CD2.appendCols P W) = gramDet P * gramDet (resFr P W) := by
  have hu : IsUnit (Pᵀ * P).det := isUnit_iff_ne_zero.2 hP.ne'
  have hu' : IsUnit (Pᵀ * P) := (Matrix.isUnit_iff_isUnit_det _).2 hu
  obtain ⟨hi⟩ := hu'.nonempty_invertible
  have hinv : (Pᵀ * P)⁻¹ᵀ = (Pᵀ * P)⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, Matrix.transpose_mul, Matrix.transpose_transpose]
  have e1 : (CD2.appendCols P W)ᵀ * CD2.appendCols P W =
      (Matrix.fromBlocks (Pᵀ * P) (Pᵀ * W) (Wᵀ * P) (Wᵀ * W)).submatrix
        finSumFinEquiv.symm finSumFinEquiv.symm := by
    ext i j
    rw [Matrix.submatrix_apply]
    refine Fin.addCases (fun a => ?_) (fun a => ?_) i <;>
      refine Fin.addCases (fun b => ?_) (fun b => ?_) j <;>
      simp [Matrix.mul_apply, CD2.appendCols, Function.swap]
  rw [gramDet, e1, Matrix.det_submatrix_equiv_self, Matrix.det_fromBlocks₁₁, gramDet, gramDet]
  congr 2
  rw [Matrix.invOf_eq_nonsing_inv, resFr, Matrix.transpose_sub, Matrix.sub_mul, Matrix.mul_sub,
    Matrix.mul_sub, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_mul, hinv,
    Matrix.transpose_transpose]
  have h1 : Wᵀ * P * (Pᵀ * P)⁻¹ * Pᵀ * (P * ((Pᵀ * P)⁻¹ * (Pᵀ * W))) =
      Wᵀ * P * (Pᵀ * P)⁻¹ * (Pᵀ * W) := by
    calc _ = Wᵀ * P * (Pᵀ * P)⁻¹ * ((Pᵀ * P) * (Pᵀ * P)⁻¹) * (Pᵀ * W) := by
          simp only [Matrix.mul_assoc]
      _ = _ := by rw [Matrix.mul_nonsing_inv _ hu, Matrix.mul_one]
  rw [h1]
  simp only [Matrix.mul_assoc, sub_self, sub_zero]

/-- the Jacobian on the quotient is the difference of the Jacobians -/
theorem logJacQuot_eq {A : Matrix (Fin d) (Fin d) ℝ} (hA : IsUnit A.det)
    {P : Matrix (Fin d) (Fin l) ℝ} (hP : 0 < gramDet P) {P' : Matrix (Fin d) (Fin (l + q)) ℝ}
    (hP' : 0 < gramDet P') {W : Matrix (Fin d) (Fin q) ℝ}
    {E : Matrix (Fin (l + q)) (Fin (l + q)) ℝ} (hE : IsUnit E.det)
    (hW : CD2.appendCols P W = P' * E) : logJacQuot A P W = logJac A P' - logJac A P := by
  have hAP : 0 < gramDet (A * P) := gramDet_mul_left_pos hA ((gramDet_pos_iff _).1 hP)
  have hAP' : 0 < gramDet (A * P') := gramDet_mul_left_pos hA ((gramDet_pos_iff _).1 hP')
  have hAW : CD2.appendCols (A * P) (A * W) = A * P' * E := by
    rw [Matrix.mul_assoc, ← hW]
    ext i j
    refine Fin.addCases (fun a => ?_) (fun a => ?_) j <;> simp [Matrix.mul_apply, CD2.appendCols]
  have hE0 : 0 < E.det ^ 2 := by
    have := hE.ne_zero
    positivity
  have h1 := gramDet_appendCols hP W
  have h2 := gramDet_appendCols hAP (A * W)
  rw [hW, gramDet_mul_right] at h1
  rw [hAW, gramDet_mul_right] at h2
  have h3 : gramDet (resFr P W) = gramDet P' * E.det ^ 2 / gramDet P := by
    rw [mul_comm (gramDet P'), h1, mul_div_cancel_left₀ _ hP.ne']
  have h4 : gramDet (resFr (A * P) (A * W)) = gramDet (A * P') * E.det ^ 2 / gramDet (A * P) := by
    rw [mul_comm (gramDet (A * P')), h2, mul_div_cancel_left₀ _ hAP.ne']
  rw [logJacQuot, h3, h4, logJac, logJac, Real.log_div (by positivity) hP.ne',
    Real.log_div (by positivity) hAP.ne', Real.log_mul hP'.ne' hE0.ne',
    Real.log_mul hAP'.ne' hE0.ne']
  ring

namespace Setting

variable {g m : ℕ} {κ : Fin m → ℕ} (S : Setting g κ)

/-- **Lemma 4.2, quotient estimates** (tex 1395-1398): "On nested equivariant flags, subtraction
gives the corresponding quotient estimates."

`0 ≤ l ≤ l + q ≤ 2n`, `ρ_i = (a_{-i})_* ρ`, and `σ` is a `U`-invariant lift of `ρ_i` to pairs of
planes `F ⊂ F'` of `B_Y` of dimensions `l` and `l + q`.  Then
`|log Jac(A_a(a_{-N}, Y) : F'/F) + N (Λ_{l+q} - Λ_l)| ≤ ε N` outside a set of probability
`C e^{-cN}`; the constants do not depend on `i`, `N`, the lift, or `ρ`.  For `q = 1` this is the
estimate of the line `F'/F` with the exponent `λ_{l+1}`.

The Jacobian is the one of the Hodge quotient norms (`logJacQuot`), read on any classes `W` that
complete the frame of `F` to a frame of `F'`. -/
theorem lemma_4_2_quotient {l q : ℕ} (hq : l + q ≤ S.dimB) {ε : ℝ} (hε : 0 < ε)
    (Cb : S.Loci → ℝ≥0∞) (hCb : ∀ a, Cb a ≠ ∞) :
    ∃ C c : ℝ, 0 < c ∧ ∀ ρ : Measure S.Base, S.Law Cb ρ → ∀ i N : ℕ, 1 ≤ N →
      ∀ σ : Measure (S.Planes l × S.Planes (l + q)), IsProbabilityMeasure σ →
        (∀ t : ℝ, σ.map (fun z => SL2.uSL t • z) = σ) →
        (∀ᵐ z ∂σ, S.base z.2 = S.base z.1) →
        σ.map (fun z => S.base z.1) = ρ.map (fun x => SL2.aSL (-(i : ℝ)) • x) →
        σ {z | ¬ ∀ (W : Matrix (Fin S.dimB) (Fin q) ℝ)
            (E : Matrix (Fin (l + q)) (Fin (l + q)) ℝ), IsUnit E.det →
            CD2.appendCols (frS S.FI l z.1.1) W = frS S.FI (l + q) z.2.1 * E →
            |logJacQuot (cocB S.FI (SL2.aSL (-(N : ℝ))) (S.base z.1)) (frS S.FI l z.1.1) W +
              N * (S.Λ (l + q) - S.Λ l)| ≤ ε * N} ≤
          ENNReal.ofReal (C * Real.exp (-c * N)) := by
  obtain ⟨C₁, c₁, hc₁, h₁⟩ := S.lemma_4_2 (l := l) (by omega) (half_pos hε) Cb hCb
  obtain ⟨C₂, c₂, hc₂, h₂⟩ := S.lemma_4_2 (l := l + q) hq (half_pos hε) Cb hCb
  refine ⟨max C₁ 0 + max C₂ 0, min c₁ c₂, lt_min hc₁ hc₂, fun ρ hρ i N hN σ hσ hU hb hσρ => ?_⟩
  have hbm : ∀ k : ℕ, Measurable fun z : S.Planes k => S.base z := fun k =>
    ((continuous_piB S.FI k).comp continuous_subtypeVal).measurable
  have hsS : ∀ (k : ℕ) (b : SL(2, ℝ)), Measurable fun z : S.Planes k => b • z := fun k b =>
    (((continuous_const_smul b).comp continuous_subtypeVal).subtype_mk _).measurable
  have hUm : ∀ t : ℝ, Measurable fun z : S.Planes l × S.Planes (l + q) => SL2.uSL t • z := fun t =>
    ((hsS l _).comp measurable_fst).prodMk ((hsS (l + q) _).comp measurable_snd)
  have hp1 : IsProbabilityMeasure (σ.map Prod.fst) :=
    (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).2 hσ
  have hp2 : IsProbabilityMeasure (σ.map Prod.snd) :=
    (Measure.isProbabilityMeasure_map_iff measurable_snd.aemeasurable).2 hσ
  have g1 := (h₁ ρ hρ i N hN).2.1 (σ.map Prod.fst) hp1 (fun t => by
      conv_rhs => rw [← hU t]
      rw [Measure.map_map (hsS l _) measurable_fst, Measure.map_map measurable_fst (hUm t)]
      rfl) (by
      rw [← hσρ, Measure.map_map (hbm l) measurable_fst]; rfl)
  have g2 := (h₂ ρ hρ i N hN).2.1 (σ.map Prod.snd) hp2 (fun t => by
      conv_rhs => rw [← hU t]
      rw [Measure.map_map (hsS (l + q) _) measurable_snd,
        Measure.map_map measurable_snd (hUm t)]
      rfl) (by
      rw [← hσρ, Measure.map_map (hbm (l + q)) measurable_snd]
      exact Measure.map_congr hb)
  set T₁ := {z : S.Planes l | ε / 2 * N < |S.logJacB (SL2.aSL (-(N : ℝ))) z + N * S.Λ l|}
  set T₂ := {z : S.Planes (l + q) |
    ε / 2 * N < |S.logJacB (SL2.aSL (-(N : ℝ))) z + N * S.Λ (l + q)|}
  have hexp : ∀ {C' c' : ℝ}, min c₁ c₂ ≤ c' →
      C' * Real.exp (-c' * N) ≤ max C' 0 * Real.exp (-(min c₁ c₂) * N) := by
    intro C' c' hc
    have hl0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    exact (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le).trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by nlinarith)) (le_max_right _ _))
  have m1 : σ (Prod.fst ⁻¹' T₁) ≤
      ENNReal.ofReal (max C₁ 0 * Real.exp (-(min c₁ c₂) * N)) := by
    refine (Measure.le_map_apply measurable_fst.aemeasurable _).trans ?_
    rw [← ofReal_measureReal (measure_ne_top _ _)]
    exact ENNReal.ofReal_le_ofReal (g1.trans (hexp (min_le_left _ _)))
  have m2 : σ (Prod.snd ⁻¹' T₂) ≤
      ENNReal.ofReal (max C₂ 0 * Real.exp (-(min c₁ c₂) * N)) := by
    refine (Measure.le_map_apply measurable_snd.aemeasurable _).trans ?_
    rw [← ofReal_measureReal (measure_ne_top _ _)]
    exact ENNReal.ofReal_le_ofReal (g2.trans (hexp (min_le_right _ _)))
  calc _ ≤ σ (Prod.fst ⁻¹' T₁ ∪ Prod.snd ⁻¹' T₂) := by
        refine measure_mono_ae ?_
        filter_upwards [hb] with z hz hbad
        by_contra hno
        have hno' : z ∉ Prod.fst ⁻¹' T₁ ∪ Prod.snd ⁻¹' T₂ := hno
        rw [Set.mem_union, not_or, Set.mem_preimage, Set.mem_preimage, Set.mem_ofPred_eq,
          Set.mem_ofPred_eq, not_lt, not_lt] at hno'
        obtain ⟨b1, b2⟩ := hno'
        refine hbad fun W E hE hW => ?_
        rw [logJacQuot_eq (isUnit_cocB S.FI _ _) (frS_pos S.FI l z.1)
          (frS_pos S.FI (l + q) z.2) hE hW]
        have e1 : S.logJacB (SL2.aSL (-(N : ℝ))) z.1 =
            logJac (cocB S.FI (SL2.aSL (-(N : ℝ))) (S.base z.1)) (frS S.FI l z.1.1) :=
          (stratumPlaneBundle S.FI l (fun a : S.Loci => a.1) S.ht S.ht_reg S.loc₀
            (show l ≤ S.I.G.V.N - 2 by have : l + q ≤ S.I.G.V.N - 2 := hq; omega)).c_eq _ z.1
        have e2 : S.logJacB (SL2.aSL (-(N : ℝ))) z.2 =
            logJac (cocB S.FI (SL2.aSL (-(N : ℝ))) (S.base z.1)) (frS S.FI (l + q) z.2.1) := by
          have hz' : S.base z.2 = S.base z.1 := hz
          rw [← hz']
          exact (stratumPlaneBundle S.FI (l + q) (fun a : S.Loci => a.1) S.ht S.ht_reg S.loc₀
            hq).c_eq _ z.2
        rw [← e1, ← e2]
        rw [abs_le] at b1 b2 ⊢
        constructor <;> nlinarith [b1.1, b1.2, b2.1, b2.2]
    _ ≤ _ := (measure_union_le _ _).trans (add_le_add m1 m2)
    _ = _ := by rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_mul]

end Setting

end Sat21
end RationalBilliards
