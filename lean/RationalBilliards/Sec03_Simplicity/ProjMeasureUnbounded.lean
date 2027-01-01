/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec03_Simplicity.BoundedGroup
import RationalBilliards.Sec03_Simplicity.ProjMeasure

/-!
# Invariant measures on projective space: unbounded groups

This is the second case of Lemma 3.5 of the paper.

* `exists_subspace_of_unbounded` — if a probability measure `ν` on projective space is invariant
  under a set `Γ ⊆ GL_k(ℝ)` that is unbounded modulo scalars (for every `B` there is `g ∈ Γ`
  with `B * det g ^ 2 < sqSum g ^ k`), then some proper projective subspace has positive mass.

## Idea of the proof

Suppose every proper subspace is `ν`-null.  Choose `g n ∈ Γ` with
`(n + 1) * det (g n) ^ 2 < sqSum (g n) ^ k` and normalise: `A n = (sqSum (g n))^(-1/2) • g n` has
`sqSum (A n) = 1` and `det (A n) ^ 2 < 1 / (n + 1)`.  By compactness of `{sqSum = 1}`, along a
subsequence `A n → P` with `sqSum P = 1` and `det P = 0` (`exists_singular_limit`).  So the
kernel of `P` is a proper subspace, and the image of `P` lies in a hyperplane `H = {a ⬝ᵥ v = 0}`
with `a ≠ 0`.  For `ε > 0` let `C_ε = {v | |a ⬝ᵥ v| ≤ ε * ‖v‖}`, a closed cone around `H`.  If
`P v ≠ 0` then `g n v ∈ C_ε` for all large `n`; since `ν (g n ⁻¹' C_ε) = ν C_ε` by invariance
and the kernel of `P` is null, continuity from below gives `ν C_ε = 1`
(`measure_nearCone_eq_one`).  As the complement of `H` is the union of the complements of the
`C_{1/(m+1)}`, it is null; but `H` is null as well, a contradiction.
-/

open MeasureTheory Filter Topology
open scoped Matrix

namespace RationalBilliards

variable {k : ℕ}

private lemma continuous_sqSum' : Continuous (sqSum : Matrix (Fin k) (Fin k) ℝ → ℝ) := by
  unfold sqSum
  fun_prop

private lemma sq_entry_le_sqSum (M : Matrix (Fin k) (Fin k) ℝ) (i j : Fin k) :
    M i j ^ 2 ≤ sqSum M :=
  (Finset.single_le_sum (f := fun j => M i j ^ 2) (fun _ _ => sq_nonneg _)
    (Finset.mem_univ j)).trans
    (Finset.single_le_sum (f := fun i => ∑ j, M i j ^ 2)
      (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ i))

private lemma isCompact_sqSum_eq_one :
    IsCompact {M : Matrix (Fin k) (Fin k) ℝ | sqSum M = 1} := by
  have hbox : IsCompact {Q : Matrix (Fin k) (Fin k) ℝ | ∀ i j, Q i j ∈ Set.Icc (-1 : ℝ) 1} := by
    have h : IsCompact (Set.pi Set.univ fun _ : Fin k =>
        Set.pi Set.univ fun _ : Fin k => Set.Icc (-1 : ℝ) 1) :=
      isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc
    have e : {Q : Fin k → Fin k → ℝ | ∀ i j, Q i j ∈ Set.Icc (-1 : ℝ) 1} =
        Set.pi Set.univ fun _ : Fin k => Set.pi Set.univ fun _ : Fin k => Set.Icc (-1 : ℝ) 1 := by
      ext Q
      simp only [Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, forall_const]
    rw [← e] at h
    exact h
  refine hbox.of_isClosed_subset (isClosed_eq continuous_sqSum' continuous_const) ?_
  intro M hM i j
  have h := sq_entry_le_sqSum M i j
  rw [show sqSum M = 1 from hM] at h
  exact abs_le.1 (abs_le_one_iff_mul_self_le_one.2 (by rwa [← sq]))

/-- A set of invertible matrices that is unbounded modulo scalars contains a sequence which,
suitably rescaled, converges to a nonzero singular matrix. -/
private lemma exists_singular_limit (Γ : Set (GL (Fin k) ℝ))
    (hunb : ∀ B : ℝ, ∃ g ∈ Γ, B * (g : Matrix (Fin k) (Fin k) ℝ).det ^ 2 <
      sqSum (g : Matrix (Fin k) (Fin k) ℝ) ^ k) :
    ∃ (P : Matrix (Fin k) (Fin k) ℝ) (g : ℕ → GL (Fin k) ℝ) (c : ℕ → ℝ),
      sqSum P = 1 ∧ P.det = 0 ∧ (∀ n, g n ∈ Γ) ∧ (∀ n, c n ≠ 0) ∧
      Tendsto (fun n => c n • (g n : Matrix (Fin k) (Fin k) ℝ)) atTop (𝓝 P) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · obtain ⟨g, -, hg⟩ := hunb 1
    simp at hg
  have hk0 : k ≠ 0 := hk.ne'
  choose g hgΓ hg using fun n : ℕ => hunb ((n : ℝ) + 1)
  have hs : ∀ n, 0 < sqSum (g n : Matrix (Fin k) (Fin k) ℝ) := by
    intro n
    refine lt_of_le_of_ne (sqSum_nonneg _) fun h0 => ?_
    have h := hg n
    rw [← h0, zero_pow hk0] at h
    have : 0 ≤ ((n : ℝ) + 1) * (g n : Matrix (Fin k) (Fin k) ℝ).det ^ 2 := by positivity
    linarith
  set c : ℕ → ℝ := fun n => (Real.sqrt (sqSum (g n : Matrix (Fin k) (Fin k) ℝ)))⁻¹ with hc
  have hc0 : ∀ n, c n ≠ 0 := fun n => inv_ne_zero (Real.sqrt_pos.2 (hs n)).ne'
  have hc2 : ∀ n, c n ^ 2 = (sqSum (g n : Matrix (Fin k) (Fin k) ℝ))⁻¹ := fun n => by
    rw [hc, inv_pow, Real.sq_sqrt (hs n).le]
  set A : ℕ → Matrix (Fin k) (Fin k) ℝ := fun n => c n • (g n : Matrix (Fin k) (Fin k) ℝ)
    with hA
  have hA1 : ∀ n, sqSum (A n) = 1 := fun n => by
    rw [hA, sqSum_smul, hc2, inv_mul_cancel₀ (hs n).ne']
  have hAdet : ∀ n, (A n).det ^ 2 < 1 / ((n : ℝ) + 1) := by
    intro n
    have e : (A n).det ^ 2 = (g n : Matrix (Fin k) (Fin k) ℝ).det ^ 2 /
        sqSum (g n : Matrix (Fin k) (Fin k) ℝ) ^ k := by
      rw [hA, Matrix.det_smul, Fintype.card_fin, mul_pow, ← pow_mul, mul_comm k 2, pow_mul,
        hc2, inv_pow, div_eq_inv_mul]
    rw [e, div_lt_div_iff₀ (pow_pos (hs n) k) (by positivity)]
    linarith [hg n]
  have : FirstCountableTopology (Matrix (Fin k) (Fin k) ℝ) :=
    inferInstanceAs (FirstCountableTopology (Fin k → Fin k → ℝ))
  obtain ⟨P, hP, φ, hφ, hlim⟩ := isCompact_sqSum_eq_one.tendsto_subseq hA1
  have hdet : Tendsto (fun n => (A (φ n)).det ^ 2) atTop (𝓝 (P.det ^ 2)) :=
    ((continuous_id.matrix_det.pow 2).tendsto P).comp hlim
  have hzero : Tendsto (fun n => (A (φ n)).det ^ 2) atTop (𝓝 0) :=
    squeeze_zero (fun n => sq_nonneg _) (fun n => (hAdet (φ n)).le)
      ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hφ.tendsto_atTop)
  refine ⟨P, fun n => g (φ n), fun n => c (φ n), hP, ?_, fun n => hgΓ _, fun n => hc0 _, hlim⟩
  exact pow_eq_zero_iff (two_ne_zero) |>.1 (tendsto_nhds_unique hdet hzero)

/-- The cone of the vectors `v` at angle at most (about) `ε` from the hyperplane `a ⬝ᵥ v = 0`. -/
private def nearCone (a : Fin k → ℝ) (ε : ℝ) : Set (Fin k → ℝ) :=
  {v | |a ⬝ᵥ v| ≤ ε * ‖v‖}

private lemma isClosed_nearCone (a : Fin k → ℝ) (ε : ℝ) : IsClosed (nearCone a ε) :=
  isClosed_le (continuous_abs.comp (continuous_const.dotProduct continuous_id))
    (continuous_const.mul continuous_norm)

private lemma isCone_nearCone (a : Fin k → ℝ) (ε : ℝ) : IsCone (nearCone a ε) := by
  intro c _ v hv
  simp only [nearCone, Set.mem_ofPred_eq] at hv ⊢
  rw [dotProduct_smul, smul_eq_mul, abs_mul, norm_smul, Real.norm_eq_abs]
  calc |c| * |a ⬝ᵥ v| ≤ |c| * (ε * ‖v‖) := mul_le_mul_of_nonneg_left hv (abs_nonneg c)
    _ = ε * (|c| * ‖v‖) := by ring

/-- If rescaled elements of `Γ` converge to a matrix `P` whose image lies in the hyperplane
`a ⬝ᵥ v = 0` and whose kernel is null, then every cone around that hyperplane has full measure
for a `Γ`-invariant probability measure. -/
private lemma measure_nearCone_eq_one (Γ : Set (GL (Fin k) ℝ))
    (ν : Measure (Fin k → ℝ)) [IsProbabilityMeasure ν] (hinv : ProjInvariant ν Γ)
    (P : Matrix (Fin k) (Fin k) ℝ) (g : ℕ → GL (Fin k) ℝ) (c : ℕ → ℝ)
    (hg : ∀ n, g n ∈ Γ) (hc : ∀ n, c n ≠ 0)
    (hlim : Tendsto (fun n => c n • (g n : Matrix (Fin k) (Fin k) ℝ)) atTop (𝓝 P))
    (hK : ν {v | P *ᵥ v = 0} = 0) (a : Fin k → ℝ) (ha : a ᵥ* P = 0) {ε : ℝ} (hε : 0 < ε) :
    ν (nearCone a ε) = 1 := by
  -- the vectors sent into the cone by all `g n`, `n ≥ N`
  set T : ℕ → Set (Fin k → ℝ) :=
    fun N => {v | ∀ n, N ≤ n → (g n : Matrix (Fin k) (Fin k) ℝ) *ᵥ v ∈ nearCone a ε}
  have hT : Monotone T := fun N N' h v hv n hn => hv n (h.trans hn)
  have hTle : ∀ N, ν (T N) ≤ ν (nearCone a ε) := fun N => by
    rw [← hinv (g N) (hg N) _ (isClosed_nearCone a ε).measurableSet (isCone_nearCone a ε)]
    exact measure_mono fun v hv => hv N le_rfl
  have hsub : {v | P *ᵥ v = 0}ᶜ ⊆ ⋃ N, T N := by
    intro v hv
    have hv0 : P *ᵥ v ≠ 0 := hv
    have hcont : Continuous fun M : Matrix (Fin k) (Fin k) ℝ =>
        ε * ‖M *ᵥ v‖ - |a ⬝ᵥ M *ᵥ v| := by fun_prop
    have hpos : 0 < ε * ‖P *ᵥ v‖ - |a ⬝ᵥ P *ᵥ v| := by
      rw [Matrix.dotProduct_mulVec, ha, zero_dotProduct, abs_zero, sub_zero]
      exact mul_pos hε (norm_pos_iff.2 hv0)
    obtain ⟨N, hN⟩ := eventually_atTop.1
      (((hcont.tendsto P).comp hlim).eventually (lt_mem_nhds hpos))
    refine Set.mem_iUnion.2 ⟨N, fun n hn => ?_⟩
    have h1 : (c n • (g n : Matrix (Fin k) (Fin k) ℝ)) *ᵥ v ∈ nearCone a ε :=
      sub_nonneg.1 (hN n hn).le
    have h2 := isCone_nearCone a ε (c n)⁻¹ (inv_ne_zero (hc n)) _ h1
    rwa [Matrix.smul_mulVec, smul_smul, inv_mul_cancel₀ (hc n), one_smul] at h2
  have hmeas : MeasurableSet {v : Fin k → ℝ | P *ᵥ v = 0} :=
    (isClosed_eq (continuous_const.matrix_mulVec continuous_id) continuous_const).measurableSet
  refine le_antisymm prob_le_one ?_
  calc (1 : ENNReal) = ν {v | P *ᵥ v = 0}ᶜ := ((prob_compl_eq_one_iff hmeas).2 hK).symm
    _ ≤ ν (⋃ N, T N) := measure_mono hsub
    _ = ⨆ N, ν (T N) := hT.measure_iUnion
    _ ≤ ν (nearCone a ε) := iSup_le hTle

/-- If a probability measure on projective space is invariant under a set `Γ ⊆ GL_k(ℝ)` that is
unbounded modulo scalars, then some proper projective subspace has positive mass. -/
theorem exists_subspace_of_unbounded {k : ℕ} (Γ : Set (GL (Fin k) ℝ))
    (ν : MeasureTheory.Measure (Fin k → ℝ)) [MeasureTheory.IsProbabilityMeasure ν]
    (hinv : ProjInvariant ν Γ)
    (hunb : ∀ B : ℝ, ∃ g ∈ Γ, B * (g : Matrix (Fin k) (Fin k) ℝ).det ^ 2 <
      sqSum (g : Matrix (Fin k) (Fin k) ℝ) ^ k) :
    ∃ W : Submodule ℝ (Fin k → ℝ), W ≠ ⊤ ∧ 0 < ν (W : Set (Fin k → ℝ)) := by
  by_contra hcon
  have hzero : ∀ W : Submodule ℝ (Fin k → ℝ), W ≠ ⊤ → ν (W : Set (Fin k → ℝ)) = 0 :=
    fun W hW => by
      by_contra h
      exact hcon ⟨W, hW, pos_iff_ne_zero.2 h⟩
  -- a nonzero singular limit `P` of rescaled elements of `Γ`
  obtain ⟨P, g, c, hP1, hPdet, hg, hc, hlim⟩ := exists_singular_limit Γ hunb
  obtain ⟨a, ha0, ha⟩ := Matrix.exists_vecMul_eq_zero_iff.2 hPdet
  -- the kernel of `P` is a proper subspace
  have hK : ν {v | P *ᵥ v = 0} = 0 := by
    have hne : LinearMap.ker (Matrix.mulVecLin P) ≠ ⊤ := by
      intro htop
      have hP0 : P = 0 := by
        ext i j
        have hmem : Pi.single j 1 ∈ LinearMap.ker (Matrix.mulVecLin P) :=
          htop ▸ Submodule.mem_top
        simpa using congrFun (LinearMap.mem_ker.1 hmem) i
      rw [hP0] at hP1
      simp [sqSum] at hP1
    have e : (LinearMap.ker (Matrix.mulVecLin P) : Set (Fin k → ℝ)) = {v | P *ᵥ v = 0} := by
      ext v
      simp
    rw [← e]
    exact hzero _ hne
  -- the hyperplane orthogonal to `a`, which contains the image of `P`, is a proper subspace
  let H : Submodule ℝ (Fin k → ℝ) :=
    { carrier := {v | a ⬝ᵥ v = 0}
      add_mem' := fun {v w} hv hw => by
        simp only [Set.mem_ofPred_eq] at hv hw ⊢
        rw [dotProduct_add, hv, hw, add_zero]
      zero_mem' := dotProduct_zero a
      smul_mem' := fun r v hv => by
        simp only [Set.mem_ofPred_eq] at hv ⊢
        rw [dotProduct_smul, hv, smul_zero] }
  have hH : ν (H : Set (Fin k → ℝ)) = 0 := by
    refine hzero H fun htop => ha0 ?_
    have hmem : a ∈ H := htop ▸ Submodule.mem_top
    exact dotProduct_self_eq_zero.1 hmem
  -- every cone around `H` has full measure
  have hcone : ∀ m : ℕ, ν (nearCone a (1 / ((m : ℝ) + 1)))ᶜ = 0 := fun m =>
    (prob_compl_eq_zero_iff (isClosed_nearCone a _).measurableSet).2
      (measure_nearCone_eq_one Γ ν hinv P g c hg hc hlim hK a ha (by positivity))
  -- but these cones shrink to `H`
  have hcover : (Set.univ : Set (Fin k → ℝ)) ⊆
      (H : Set (Fin k → ℝ)) ∪ ⋃ m : ℕ, (nearCone a (1 / ((m : ℝ) + 1)))ᶜ := by
    intro v _
    by_cases hv : a ⬝ᵥ v = 0
    · exact Or.inl hv
    · refine Or.inr (Set.mem_iUnion.2 ?_)
      obtain ⟨m, hm⟩ := exists_nat_gt (‖v‖ / |a ⬝ᵥ v|)
      refine ⟨m, fun hmem => ?_⟩
      have hpos : 0 < |a ⬝ᵥ v| := abs_pos.2 hv
      rw [div_lt_iff₀ hpos] at hm
      have hle : |a ⬝ᵥ v| ≤ 1 / ((m : ℝ) + 1) * ‖v‖ := hmem
      rw [one_div, le_inv_mul_iff₀ (by positivity)] at hle
      nlinarith
  have h1 := measure_mono (μ := ν) hcover
  have h2 := measure_union_le (μ := ν) (H : Set (Fin k → ℝ))
    (⋃ m : ℕ, (nearCone a (1 / ((m : ℝ) + 1)))ᶜ)
  rw [hH, measure_iUnion_null hcone, add_zero] at h2
  rw [measure_univ] at h1
  exact one_ne_zero (le_antisymm (h1.trans h2) zero_le_one)

end RationalBilliards
