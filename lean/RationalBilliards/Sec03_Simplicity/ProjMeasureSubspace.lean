/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec03_Simplicity.ProjMeasure
import RationalBilliards.Sec03_Simplicity.ProjZariski

/-!
# Invariant measures on projective space: a proper subspace of positive mass

This is the first case of Lemma 3.5 of the paper.  As in `RationalBilliards.ProjMeasure`, a
probability measure on `ℙ(ℝ^k)` is represented by a probability measure `ν` on `ℝ^k` with
`ν {0} = 0`, of which only the values on cones matter.

* `not_projZariskiDense_of_subspace` — if `ν` is projectively invariant under a subgroup
  `Γ ⊆ GL_k(ℝ)` and gives positive mass to a proper linear subspace, then `Γ` is not
  projectively Zariski dense.

## Idea of the proof

Let `W₁` be a subspace of positive mass of the least possible dimension `d`; then `0 < d < k`.
Two distinct subspaces of dimension `d` meet in a subspace of smaller dimension, which is a null
set.  The subspaces `g W₁`, `g ∈ Γ`, all have dimension `d` and mass `ν W₁ > 0`, so there are
only finitely many of them, since `ν` has total mass `1`.  Choose `0 ≠ w ∈ W₁` and, for each `U`
in this finite orbit, a nonzero vector `a U` orthogonal to `U`.  The product over the orbit of
the linear forms `M ↦ a U ⬝ᵥ M w` in the matrix entries is a nonzero homogeneous polynomial,
and it vanishes on `Γ` because `g w ∈ g W₁`.
-/

open MvPolynomial MeasureTheory

namespace RationalBilliards

variable {k : ℕ}

/-- The linear automorphism `v ↦ g v` of `ℝ^k` defined by `g ∈ GL_k(ℝ)`. -/
private noncomputable def glEquiv (g : GL (Fin k) ℝ) : (Fin k → ℝ) ≃ₗ[ℝ] (Fin k → ℝ) :=
  LinearEquiv.ofLinearMap (Matrix.mulVecLin (g : Matrix (Fin k) (Fin k) ℝ))
    (Matrix.mulVecLin ((g⁻¹ : GL (Fin k) ℝ) : Matrix (Fin k) (Fin k) ℝ))
    (by rw [← Matrix.mulVecLin_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one,
      Matrix.mulVecLin_one])
    (by rw [← Matrix.mulVecLin_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one,
      Matrix.mulVecLin_one])

/-- As a set, the image `g U` of a subspace is the preimage of `U` under `g⁻¹`. -/
private lemma coe_map_glEquiv (g : GL (Fin k) ℝ) (U : Submodule ℝ (Fin k → ℝ)) :
    ((U.map (glEquiv g).toLinearMap : Submodule ℝ (Fin k → ℝ)) : Set (Fin k → ℝ)) =
      (fun v => ((g⁻¹ : GL (Fin k) ℝ) : Matrix (Fin k) (Fin k) ℝ).mulVec v) ⁻¹' U := by
  rw [Submodule.map_equiv_eq_comap_symm]
  rfl

/-- The linear form `M ↦ a ⬝ᵥ M w` in the matrix entries. -/
private noncomputable def linPoly (a w : Fin k → ℝ) : MvPolynomial (Fin k × Fin k) ℝ :=
  ∑ i, ∑ j, C (a i * w j) * X (i, j)

private lemma linPoly_isHomogeneous (a w : Fin k → ℝ) : (linPoly a w).IsHomogeneous 1 :=
  IsHomogeneous.sum _ _ _ fun i _ => IsHomogeneous.sum _ _ _ fun j _ =>
    isHomogeneous_C_mul_X (a i * w j) (i, j)

private lemma matEval_linPoly (M : Matrix (Fin k) (Fin k) ℝ) (a w : Fin k → ℝ) :
    matEval M (linPoly a w) = a ⬝ᵥ M.mulVec w := by
  simp only [linPoly, matEval_sum, matEval_mul, matEval_C, matEval_X, dotProduct, Matrix.mulVec,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

private lemma linPoly_ne_zero {a w : Fin k → ℝ} (ha : a ≠ 0) (hw : w ≠ 0) : linPoly a w ≠ 0 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 ha
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hw
  intro h
  have hval : matEval (Matrix.single i j (1 : ℝ)) (linPoly a w) = a i * w j := by
    rw [matEval_linPoly, Matrix.single_mulVec_eq, dotProduct_smul, dotProduct_single_one, one_mul,
      smul_eq_mul, mul_comm]
  rw [h, matEval_zero] at hval
  exact mul_ne_zero hi hj hval.symm

/-- A proper subspace of `ℝ^k` is annihilated by a nonzero vector. -/
private lemma exists_annihilator (U : Submodule ℝ (Fin k → ℝ)) :
    ∃ a : Fin k → ℝ, U ≠ ⊤ → a ≠ 0 ∧ ∀ v ∈ U, a ⬝ᵥ v = 0 := by
  by_cases hU : U = ⊤
  · exact ⟨0, fun h => (h hU).elim⟩
  obtain ⟨f, hf0, hf⟩ := U.exists_le_ker_of_lt_top (lt_top_iff_ne_top.2 hU)
  have hfv : ∀ v, f v = (fun i => f (fun j => if i = j then 1 else 0)) ⬝ᵥ v := by
    intro v
    rw [LinearMap.pi_apply_eq_sum_univ f v]
    simp [dotProduct, mul_comm]
  refine ⟨fun i => f (fun j => if i = j then 1 else 0),
    fun _ => ⟨fun h0 => hf0 ?_, fun v hv => ?_⟩⟩
  · refine LinearMap.ext fun v => ?_
    rw [hfv, h0]
    simp
  · rw [← hfv]
    exact hf hv

/-- If a probability measure on projective space, invariant under the subgroup `Γ`, gives positive
mass to a proper projective subspace, then `Γ` is not projectively Zariski dense. -/
theorem not_projZariskiDense_of_subspace {k : ℕ} (Γ : Subgroup (GL (Fin k) ℝ))
    (ν : MeasureTheory.Measure (Fin k → ℝ)) [MeasureTheory.IsProbabilityMeasure ν]
    (h0 : ν {0} = 0) (hinv : ProjInvariant ν (Γ : Set (GL (Fin k) ℝ)))
    (W : Submodule ℝ (Fin k → ℝ)) (hW : W ≠ ⊤) (hpos : 0 < ν (W : Set (Fin k → ℝ))) :
    ¬ ProjZariskiDense (Γ : Set (GL (Fin k) ℝ)) := by
  classical
  intro hdense
  -- a subspace `W₁` of positive mass of the least possible dimension `d`
  have hex : ∃ d, ∃ U : Submodule ℝ (Fin k → ℝ),
      Module.finrank ℝ U = d ∧ 0 < ν (U : Set (Fin k → ℝ)) := ⟨_, W, rfl, hpos⟩
  obtain ⟨W₁, hW₁d, hW₁pos⟩ := Nat.find_spec hex
  set d := Nat.find hex with hd
  have hnull : ∀ U : Submodule ℝ (Fin k → ℝ), Module.finrank ℝ U < d →
      ν (U : Set (Fin k → ℝ)) = 0 := by
    intro U hU
    by_contra h
    exact Nat.find_min hex hU ⟨U, rfl, pos_iff_ne_zero.2 h⟩
  have hdk : d < k := by
    have h1 : d ≤ Module.finrank ℝ W := Nat.find_min' hex ⟨W, rfl, hpos⟩
    have h2 := Submodule.finrank_lt hW
    rw [Module.finrank_fin_fun] at h2
    omega
  have hproper : ∀ U : Submodule ℝ (Fin k → ℝ), Module.finrank ℝ U = d → U ≠ ⊤ := by
    rintro U hU rfl
    rw [finrank_top, Module.finrank_fin_fun] at hU
    omega
  obtain ⟨w, hwW, hw0⟩ : ∃ w ∈ W₁, w ≠ 0 := by
    apply Submodule.exists_mem_ne_zero_of_ne_bot
    rintro rfl
    rw [Submodule.bot_coe, h0] at hW₁pos
    exact lt_irrefl _ hW₁pos
  -- the orbit of `W₁` under `Γ`
  let orb : Γ → Submodule ℝ (Fin k → ℝ) :=
    fun g => W₁.map (glEquiv (g : GL (Fin k) ℝ)).toLinearMap
  have horb_rank : ∀ U ∈ Set.range orb, Module.finrank ℝ U = d := by
    rintro _ ⟨g, rfl⟩
    exact (LinearEquiv.finrank_map_eq _ _).trans hW₁d
  have horb_meas : ∀ U ∈ Set.range orb,
      ν (U : Set (Fin k → ℝ)) = ν (W₁ : Set (Fin k → ℝ)) := by
    rintro _ ⟨g, rfl⟩
    rw [coe_map_glEquiv]
    exact hinv _ (Γ.inv_mem g.2) _ (measurableSet_submodule _) (isCone_submodule _)
  -- distinct subspaces of dimension `d` meet in a null set
  have hdisj : ∀ U U' : Submodule ℝ (Fin k → ℝ), Module.finrank ℝ U = d →
      Module.finrank ℝ U' = d → U ≠ U' → ν ((U : Set (Fin k → ℝ)) ∩ U') = 0 := by
    intro U U' hU hU' hne
    rw [← Submodule.coe_inf]
    apply hnull
    rw [← hU]
    refine Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne inf_le_left fun h => hne ?_)
    exact Submodule.eq_of_le_of_finrank_eq (inf_eq_left.1 h) (hU.trans hU'.symm)
  -- so the orbit is finite
  have hfin : (Set.range orb).Finite := by
    by_contra hinf
    obtain ⟨n, hn⟩ := ENNReal.exists_nat_mul_gt hW₁pos.ne' ENNReal.one_ne_top
    obtain ⟨T, hT, hTn⟩ := Set.Infinite.exists_subset_card_eq hinf n
    have hsum : ν (⋃ U ∈ T, (U : Set (Fin k → ℝ))) = ∑ U ∈ T, ν (U : Set (Fin k → ℝ)) := by
      apply measure_biUnion_finset₀
      · intro U hU U' hU' hne
        exact hdisj U U' (horb_rank U (hT hU)) (horb_rank U' (hT hU')) hne
      · intro U _
        exact (measurableSet_submodule U).nullMeasurableSet
    rw [Finset.sum_congr rfl fun U hU => horb_meas U (hT hU), Finset.sum_const, hTn,
      nsmul_eq_mul] at hsum
    exact absurd (hsum ▸ prob_le_one) (not_le.2 hn)
  -- the product of linear forms vanishing on `g ↦ g w`, one for each member of the orbit
  choose a ha using exists_annihilator (k := k)
  set p : MvPolynomial (Fin k × Fin k) ℝ := ∏ U ∈ hfin.toFinset, linPoly (a U) w with hp
  have hp_hom : p.IsHomogeneous hfin.toFinset.card := by
    have := IsHomogeneous.prod hfin.toFinset (fun U => linPoly (a U) w) (fun _ => 1)
      (fun U _ => linPoly_isHomogeneous _ _)
    simpa using this
  have hp_ne : p ≠ 0 := by
    rw [hp, Finset.prod_ne_zero_iff]
    intro U hU
    rw [Set.Finite.mem_toFinset] at hU
    exact linPoly_ne_zero (ha U (hproper U (horb_rank U hU))).1 hw0
  refine hp_ne (hdense _ p hp_hom fun g hg => ?_)
  rw [hp, matEval_prod]
  refine Finset.prod_eq_zero (i := orb ⟨g, hg⟩) (hfin.mem_toFinset.2 ⟨_, rfl⟩) ?_
  rw [matEval_linPoly]
  exact (ha _ (hproper _ (horb_rank _ ⟨_, rfl⟩))).2 _ (Submodule.mem_map_of_mem hwW)

end RationalBilliards
