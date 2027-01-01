/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec04_Walks.GrowthWalk
import RationalBilliards.Basic.ExtNorm

/-!
# The growth lemma: the norm of the exterior power of the diagonal transport

This file proves estimate (4.1) of the growth lemma ("return to the deterministic segment").
Let `A` be a matrix cocycle over an action of `SL(2, ℝ)` on a base `Ω`, symplectic for a
compatible form, and let `Z → Ω` be a bundle (the bundle of `l`-planes) carrying a
`GrowthSetup`, whose additive cocycle restricts on the coordinate sections `e S`
(`S` an `l`-subset of the coordinates) to the logarithmic Jacobian of `A` on the coordinate
plane `S`.  If every invariant measure on `Z` has diagonal growth rate `Λ`, then for `x`
distributed according to a `U`-invariant measure `ν₀` on the base with bounded mean heights,
`log ‖∧^l A (a_{-N}, a_N x)‖` is within `εN` of `NΛ` outside a set of exponentially small
probability (`GrowthSetup.growth_norm`).

The proof:

* `A (a_{-N}, a_N x) = A (a_N, x)⁻¹`, and inversion does not change the exterior norm of a
  symplectic matrix (`extNormSq_cocycle_inv`);
* the norm of `A (a_N, u_R x)` is comparable to that of `M = A (a_N u_R, x)` when `|R| ≤ 4`
  (`extNormSq_cocycle_mul_uSL_le`, `extNormSq_cocycle_uSL_smul_le`);
* the norm of `∧^l M` is comparable to the largest volume of the image of a coordinate plane
  (`abs_log_extNormSq_sub_le`); hence a deviation of the norm forces a deviation on one of
  the finitely many coordinate planes, as soon as `N` is large (`abs_log_extNormSq_cocycle_le`);
* for every coordinate section, the deviation of `c (a_N u_{R_N}) (e S x)` has exponentially
  small probability by the walk estimate `GrowthSetup.growth_walk`, the image of `ν₀` under the
  section being admissible;
* the shear `R_N` is removed by the `U`-invariance of `ν₀` and Tonelli's theorem.

The set of `x` where the norm deviates is not known to be measurable (the norm is a supremum
over all frames); the statement is about its outer measure, and the proof only uses
monotonicity of the measure and the measurability of the coordinate events.
-/

open MeasureTheory Filter Topology Matrix
open scoped ENNReal MatrixGroups

namespace RationalBilliards

/-! ### Coordinate planes -/

section Matrix

variable {d l : ℕ}

private lemma submatrix_eq_mul_coord (M : Matrix (Fin d) (Fin d) ℝ)
    (S : {S : Finset (Fin d) // S.card = l}) :
    M.submatrix id (subsetEmb S) =
      M * (1 : Matrix (Fin d) (Fin d) ℝ).submatrix id (subsetEmb S) := by
  ext i j
  simp [Matrix.mul_apply, Matrix.one_apply]

private lemma gramDet_coord (S : {S : Finset (Fin d) // S.card = l}) :
    gramDet ((1 : Matrix (Fin d) (Fin d) ℝ).submatrix id (subsetEmb S)) = 1 := by
  have h : ((1 : Matrix (Fin d) (Fin d) ℝ).submatrix id (subsetEmb S)).transpose *
      (1 : Matrix (Fin d) (Fin d) ℝ).submatrix id (subsetEmb S) = 1 := by
    ext i j
    simp [Matrix.mul_apply, Matrix.one_apply, (subsetEmb_injective S).eq_iff]
  rw [gramDet, h, Matrix.det_one]

/-- the logarithmic Jacobian on a coordinate plane -/
lemma logJac_coord (M : Matrix (Fin d) (Fin d) ℝ) (S : {S : Finset (Fin d) // S.card = l}) :
    logJac M ((1 : Matrix (Fin d) (Fin d) ℝ).submatrix id (subsetEmb S)) =
      Real.log (gramDet (M.submatrix id (subsetEmb S))) / 2 := by
  rw [logJac, gramDet_coord, Real.log_one, sub_zero, ← submatrix_eq_mul_coord]

/-- an invertible matrix does not degenerate the coordinate planes -/
lemma gramDet_submatrix_pos {M : Matrix (Fin d) (Fin d) ℝ} (hM : IsUnit M.det)
    (S : {S : Finset (Fin d) // S.card = l}) : 0 < gramDet (M.submatrix id (subsetEmb S)) := by
  rw [submatrix_eq_mul_coord]
  refine gramDet_mul_left_pos hM ((gramDet_pos_iff _).1 ?_)
  rw [gramDet_coord]
  exact one_pos

lemma nonempty_subsets (hl : l ≤ d) : Nonempty {S : Finset (Fin d) // S.card = l} := by
  rw [← Fintype.card_pos_iff, card_subsets]
  exact Nat.choose_pos hl

/-- the exterior norm of an invertible matrix is positive (in degrees `l ≤ d`) -/
lemma extNormSq_pos (hl : l ≤ d) {M : Matrix (Fin d) (Fin d) ℝ} (hM : IsUnit M.det) :
    0 < extNormSq l M := by
  obtain ⟨S⟩ := nonempty_subsets hl
  exact (gramDet_submatrix_pos hM S).trans_le (gramDet_submatrix_le_extNormSq M S)

/-- If the logarithmic Jacobians of `M` on all coordinate `l`-planes are within `δ` of `t`, then
the logarithm of the norm of `∧^l M` is within `δ + log C(d, l) / 2` of `t`. -/
theorem abs_log_extNormSq_sub_le (hl : l ≤ d) {M : Matrix (Fin d) (Fin d) ℝ}
    (hM : IsUnit M.det) {t δ : ℝ}
    (h : ∀ S : {S : Finset (Fin d) // S.card = l},
      |logJac M ((1 : Matrix (Fin d) (Fin d) ℝ).submatrix id (subsetEmb S)) - t| ≤ δ) :
    |Real.log (extNormSq l M) / 2 - t| ≤ δ + Real.log (d.choose l) / 2 := by
  have hch : (1 : ℝ) ≤ (d.choose l : ℝ) := by exact_mod_cast Nat.choose_pos hl
  have hlogch : 0 ≤ Real.log (d.choose l) := Real.log_nonneg hch
  have hE := extNormSq_pos hl hM
  have hup : extNormSq l M ≤ (d.choose l : ℝ) * Real.exp (2 * (t + δ)) := by
    refine extNormSq_le_choose_mul (Real.exp_pos _).le fun S => ?_
    have hS := (abs_le.1 (h S)).2
    rw [logJac_coord] at hS
    rw [← Real.log_le_iff_le_exp (gramDet_submatrix_pos hM S)]
    linarith
  have hup' : Real.log (extNormSq l M) ≤ Real.log (d.choose l) + 2 * (t + δ) := by
    have h1 := Real.log_le_log hE hup
    rwa [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp] at h1
  obtain ⟨S⟩ := nonempty_subsets hl
  have hS := (abs_le.1 (h S)).1
  rw [logJac_coord] at hS
  have hlow := Real.log_le_log (gramDet_submatrix_pos hM S) (gramDet_submatrix_le_extNormSq M S)
  exact abs_le.2 ⟨by linarith, by linarith⟩

end Matrix

private lemma abs_log_sub_log_le {a b C : ℝ} (ha : 0 < a) (hb : 0 < b) (hC : 1 ≤ C)
    (h1 : a ≤ b * C) (h2 : b ≤ a * C) : |Real.log a - Real.log b| ≤ Real.log C := by
  have hC0 : (0 : ℝ) < C := lt_of_lt_of_le one_pos hC
  have e1 := Real.log_le_log ha h1
  have e2 := Real.log_le_log hb h2
  rw [Real.log_mul hb.ne' hC0.ne'] at e1
  rw [Real.log_mul ha.ne' hC0.ne'] at e2
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-! ### The shear of the truncated walk is bounded -/

private lemma exp_neg_two_mul_le' (i : ℕ) : Real.exp (-2 * i) ≤ (1 / 2) ^ i := by
  have h1 : (2 : ℝ) ≤ Real.exp 1 := by
    have := Real.add_one_le_exp 1
    linarith
  have h2 : (4 : ℝ) ≤ Real.exp 2 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
    nlinarith
  have h3 : Real.exp (-2) ≤ 1 / 2 := by
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ (by norm_num) (by linarith)
  rw [mul_comm, Real.exp_natCast_mul]
  exact pow_le_pow_left₀ (Real.exp_pos _).le h3 i

private lemma abs_shearSum_clamp2_le (j : ℕ) (s : ℕ → ℝ) :
    |shearSum j (fun i => clamp2 (s i))| ≤ 4 := by
  have key : |shearSum j (fun i => clamp2 (s i))| ≤ 4 * (1 - (1 / 2) ^ j) := by
    induction j with
    | zero => simp [shearSum]
    | succ j ih =>
      rw [shearSum_succ]
      have hc : |clamp2 (s j)| ≤ 2 := abs_le.2 (clamp2_mem (s j))
      have h1 : |Real.exp (-2 * j) * clamp2 (s j)| ≤ (1 / 2) ^ j * 2 := by
        rw [abs_mul, abs_of_pos (Real.exp_pos _)]
        exact mul_le_mul (exp_neg_two_mul_le' j) hc (abs_nonneg _) (by positivity)
      calc |shearSum j (fun i => clamp2 (s i)) + Real.exp (-2 * j) * clamp2 (s j)|
          ≤ |shearSum j (fun i => clamp2 (s i))| + |Real.exp (-2 * j) * clamp2 (s j)| :=
            abs_add_le _ _
        _ ≤ 4 * (1 - (1 / 2) ^ j) + (1 / 2) ^ j * 2 := add_le_add ih h1
        _ = 4 * (1 - (1 / 2) ^ (j + 1)) := by ring
  have h0 : (0 : ℝ) ≤ (1 / 2) ^ j := by positivity
  linarith

/-! ### Matrix cocycles over the action -/

section Cocycle

variable {Ω : Type*} [MulAction SL(2, ℝ) Ω] {d l : ℕ}
  {A : SL(2, ℝ) → Ω → Matrix (Fin d) (Fin d) ℝ}

private lemma cocycle_inv_mul (hA_mul : ∀ g h x, A (g * h) x = A g (h • x) * A h x)
    (hA_one : ∀ x, A 1 x = 1) (g : SL(2, ℝ)) (x : Ω) : A g⁻¹ (g • x) * A g x = 1 := by
  rw [← hA_mul, inv_mul_cancel, hA_one]

/-- the values of a matrix cocycle are invertible -/
lemma cocycle_isUnit_det (hA_mul : ∀ g h x, A (g * h) x = A g (h • x) * A h x)
    (hA_one : ∀ x, A 1 x = 1) (g : SL(2, ℝ)) (x : Ω) : IsUnit (A g x).det :=
  Matrix.isUnit_det_of_left_inverse (cocycle_inv_mul hA_mul hA_one g x)

/-- the backward transport has the same exterior norms as the forward transport, for a
symplectic cocycle -/
lemma extNormSq_cocycle_inv (hA_mul : ∀ g h x, A (g * h) x = A g (h • x) * A h x)
    (hA_one : ∀ x, A 1 x = 1) {J : Matrix (Fin d) (Fin d) ℝ} (hJ : J.transpose * J = 1)
    (hA_symp : ∀ g x, (A g x).transpose * J * A g x = J) (g : SL(2, ℝ)) (x : Ω) :
    extNormSq l (A g⁻¹ (g • x)) = extNormSq l (A g x) := by
  rw [← Matrix.inv_eq_left_inv (cocycle_inv_mul hA_mul hA_one g x),
    extNormSq_inv_of_symplectic hJ (hA_symp g x)]

lemma extNormSq_cocycle_mul_uSL_le (hA_mul : ∀ g h x, A (g * h) x = A g (h • x) * A h x)
    {Cu : ℝ} (hCu : ∀ s : ℝ, |s| ≤ 4 → ∀ x, extNormSq l (A (SL2.uSL s) x) ≤ Cu)
    (g : SL(2, ℝ)) {R : ℝ} (hR : |R| ≤ 4) (x : Ω) :
    extNormSq l (A (g * SL2.uSL R) x) ≤ extNormSq l (A g (SL2.uSL R • x)) * max Cu 1 := by
  rw [hA_mul]
  exact (extNormSq_mul_le _ _).trans (mul_le_mul_of_nonneg_left
    ((hCu R hR x).trans (le_max_left _ _)) (extNormSq_nonneg _))

lemma extNormSq_cocycle_uSL_smul_le (hA_mul : ∀ g h x, A (g * h) x = A g (h • x) * A h x)
    {Cu : ℝ} (hCu : ∀ s : ℝ, |s| ≤ 4 → ∀ x, extNormSq l (A (SL2.uSL s) x) ≤ Cu)
    (g : SL(2, ℝ)) {R : ℝ} (hR : |R| ≤ 4) (x : Ω) :
    extNormSq l (A g (SL2.uSL R • x)) ≤ extNormSq l (A (g * SL2.uSL R) x) * max Cu 1 := by
  have h1 : g * SL2.uSL R * SL2.uSL (-R) = g := by
    rw [mul_assoc, SL2.uSL_mul, add_neg_cancel, SL2.uSL_zero, mul_one]
  have h2 : SL2.uSL (-R) • SL2.uSL R • x = x := by
    rw [← mul_smul, SL2.uSL_mul, neg_add_cancel, SL2.uSL_zero, one_smul]
  have h3 := hA_mul (g * SL2.uSL R) (SL2.uSL (-R)) (SL2.uSL R • x)
  rw [h1, h2] at h3
  rw [h3]
  have hR' : |-R| ≤ 4 := by rwa [abs_neg]
  exact (extNormSq_mul_le _ _).trans (mul_le_mul_of_nonneg_left
    ((hCu (-R) hR' _).trans (le_max_left _ _)) (extNormSq_nonneg _))

/-- If the logarithmic Jacobians of `A (a_N u_R, x)` on all coordinate planes are within `δ` of
`NΛ`, and `|R| ≤ 4`, then the logarithm of the norm of `∧^l A (a_{-N}, a_N u_R x)` is within
`δ + (log C(d, l) + log Cu) / 2` of `NΛ`. -/
theorem abs_log_extNormSq_cocycle_le (hl : l ≤ d)
    (hA_mul : ∀ g h x, A (g * h) x = A g (h • x) * A h x) (hA_one : ∀ x, A 1 x = 1)
    {J : Matrix (Fin d) (Fin d) ℝ} (hJ : J.transpose * J = 1)
    (hA_symp : ∀ g x, (A g x).transpose * J * A g x = J)
    {Cu : ℝ} (hCu : ∀ s : ℝ, |s| ≤ 4 → ∀ x, extNormSq l (A (SL2.uSL s) x) ≤ Cu)
    (N : ℕ) {R : ℝ} (hR : |R| ≤ 4) (x : Ω) {t δ : ℝ}
    (h : ∀ S : {S : Finset (Fin d) // S.card = l},
      |logJac (A (SL2.aSL N * SL2.uSL R) x)
        ((1 : Matrix (Fin d) (Fin d) ℝ).submatrix id (subsetEmb S)) - t| ≤ δ) :
    |Real.log (extNormSq l (A (SL2.aSL (-(N : ℝ))) (SL2.aSL N • SL2.uSL R • x))) / 2 - t| ≤
      δ + (Real.log (d.choose l) + Real.log (max Cu 1)) / 2 := by
  have hinv : SL2.aSL (-(N : ℝ)) = (SL2.aSL N)⁻¹ :=
    eq_inv_of_mul_eq_one_left (SL2.aSL_neg_mul_aSL _)
  rw [hinv, extNormSq_cocycle_inv hA_mul hA_one hJ hA_symp]
  have hM := cocycle_isUnit_det hA_mul hA_one (SL2.aSL N * SL2.uSL R) x
  have h1 := abs_log_extNormSq_sub_le hl hM h
  have h2 := abs_log_sub_log_le
    (extNormSq_pos hl (cocycle_isUnit_det hA_mul hA_one (SL2.aSL N) (SL2.uSL R • x)))
    (extNormSq_pos hl hM) (le_max_right Cu 1)
    (extNormSq_cocycle_uSL_smul_le hA_mul hCu (SL2.aSL N) hR x)
    (extNormSq_cocycle_mul_uSL_le hA_mul hCu (SL2.aSL N) hR x)
  rw [abs_le] at h1 h2 ⊢
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

end Cocycle

/-! ### The measure-theoretic part -/

/-- the deviation events of the walk on a section are measurable -/
private lemma GrowthSetup.measurableSet_dev {Z ι : Type*} [MetricSpace Z]
    [SecondCountableTopology Z] [MeasurableSpace Z] [BorelSpace Z] [MulAction SL(2, ℝ) Z]
    (G : GrowthSetup Z ι) {Ω : Type*} [MeasurableSpace Ω] {e : Ω → Z} (he : Measurable e)
    (N : ℕ) (t δ : ℝ) :
    MeasurableSet {q : (ℕ → ℝ) × Ω | δ <
      |G.c (SL2.aSL N * SL2.uSL (shearSum N fun i => clamp2 (q.1 i))) (e q.2) - t|} := by
  have hR : Measurable fun s : ℕ → ℝ => shearSum N fun i => clamp2 (s i) :=
    (measurable_shearSum N).comp
      (Measurable.of_eval fun i => continuous_clamp2.measurable.comp (measurable_pi_apply i))
  have hpair : Measurable fun q : (ℕ → ℝ) × Ω =>
      ((shearSum N fun i => clamp2 (q.1 i)), e q.2) :=
    (hR.comp measurable_fst).prodMk (he.comp measurable_snd)
  have h1 := (G.c_cont (SL2.aSL N)).measurable.comp (G.act_cont_u.measurable.comp hpair)
  have h2 := G.c_cont_u.measurable.comp hpair
  simp only [Function.comp_def] at h1 h2
  simp only [G.c_mul]
  exact measurableSet_lt measurable_const
    (continuous_abs.measurable.comp ((h1.add h2).sub measurable_const))

/-- a `U`-invariant measure gives the same (outer) measure to a set and to its translates, also
for sets which are not measurable -/
private lemma measure_uSL_preimage {Ω : Type*} [MeasurableSpace Ω] [MulAction SL(2, ℝ) Ω]
    (hΩ : ∀ g : SL(2, ℝ), Measurable fun x : Ω => g • x) {ν₀ : Measure Ω}
    (hU : ∀ t : ℝ, ν₀.map (fun x => SL2.uSL t • x) = ν₀) (r : ℝ) (B : Set Ω) :
    ν₀ ((fun x => SL2.uSL r • x) ⁻¹' B) = ν₀ B := by
  let φ : Ω ≃ᵐ Ω :=
    { toFun := fun x => SL2.uSL r • x
      invFun := fun x => SL2.uSL (-r) • x
      left_inv := fun x => by
        change SL2.uSL (-r) • SL2.uSL r • x = x
        rw [← mul_smul, SL2.uSL_mul, neg_add_cancel, SL2.uSL_zero, one_smul]
      right_inv := fun x => by
        change SL2.uSL r • SL2.uSL (-r) • x = x
        rw [← mul_smul, SL2.uSL_mul, add_neg_cancel, SL2.uSL_zero, one_smul]
      measurable_toFun := hΩ _
      measurable_invFun := hΩ _ }
  have h : (ν₀.map fun x => SL2.uSL r • x) B = ν₀ ((fun x => SL2.uSL r • x) ⁻¹' B) :=
    φ.map_apply (μ := ν₀) B
  rw [hU r] at h
  exact h.symm

/-- **Estimate (4.1) of the growth lemma.**  For `x` distributed according to a `U`-invariant
measure `ν₀` on the base whose walk has bounded mean heights for `N` steps, the logarithm of the
norm of `∧^l A (a_{-N}, a_N x)` is within `εN` of `NΛ` outside a set of (outer) measure
`C e^{-cN}`.  (`extNormSq` is the square of the exterior norm, hence the division by `2`.)

The hypotheses `_hΩ_u`, `_hπ`, `_hfΩ`, `_hA_meas` are not used. -/
theorem GrowthSetup.growth_norm {Z ι : Type*} [MetricSpace Z] [SecondCountableTopology Z]
    [MeasurableSpace Z] [BorelSpace Z] [MulAction SL(2, ℝ) Z] (G : GrowthSetup Z ι)
    {Ω : Type*} [MeasurableSpace Ω] [MulAction SL(2, ℝ) Ω] {d l : ℕ} (hl : l ≤ d)
    -- the base and the projection of the plane bundle
    (hΩ : ∀ g : SL(2, ℝ), Measurable fun x : Ω => g • x)
    (_hΩ_u : Measurable fun p : ℝ × Ω => SL2.uSL p.1 • p.2)
    (π : Z → Ω) (_hπ : Measurable π) (hπ_eq : ∀ (g : SL(2, ℝ)) (z : Z), π (g • z) = g • π z)
    -- the heights are pulled back from the base
    (fΩ : ι → Ω → ℝ≥0∞) (_hfΩ : ∀ a, Measurable (fΩ a)) (hf : ∀ a z, G.f a z = fΩ a (π z))
    -- the matrix cocycle on the base, symplectic for a compatible form
    (A : SL(2, ℝ) → Ω → Matrix (Fin d) (Fin d) ℝ)
    (hA_mul : ∀ g h x, A (g * h) x = A g (h • x) * A h x) (hA_one : ∀ x, A 1 x = 1)
    (_hA_meas : ∀ g, Measurable (A g))
    (J : Matrix (Fin d) (Fin d) ℝ) (hJ : J.transpose * J = 1)
    (hA_symp : ∀ g x, (A g x).transpose * J * A g x = J)
    -- bounded distortion along bounded unipotent parameters
    (Cu : ℝ) (hCu : ∀ s : ℝ, |s| ≤ 4 → ∀ x, extNormSq l (A (SL2.uSL s) x) ≤ Cu)
    -- the coordinate planes as sections of the plane bundle
    (e : {S : Finset (Fin d) // S.card = l} → Ω → Z) (he : ∀ S, Measurable (e S))
    (he_π : ∀ S x, π (e S x) = x)
    (he_c : ∀ (S : {S : Finset (Fin d) // S.card = l}) (g : SL(2, ℝ)) (x : Ω),
      G.c g (e S x) = logJac (A g x) ((1 : Matrix (Fin d) (Fin d) ℝ).submatrix id (subsetEmb S)))
    (Λ : ℝ)
    (hrate : ∀ ν : Measure Z, IsProbabilityMeasure ν →
      (∀ t : ℝ, ν.map (fun z => SL2.uSL t • z) = ν) → ν.map (fun z => SL2.aSL 1 • z) = ν →
      (∀ a, ν {z | G.f a z = ∞} = 0) →
      ∀ᵐ z ∂ν, Tendsto (fun n : ℕ => G.c (SL2.aSL n) z / n) atTop (𝓝 Λ))
    {ε : ℝ} (hε : 0 < ε) (Cb : ι → ℝ≥0∞) (hCb : ∀ a, Cb a ≠ ∞) :
    ∃ C c : ℝ, 0 < c ∧ ∀ (N : ℕ) (ν₀ : Measure Ω), IsProbabilityMeasure ν₀ →
      (∀ t : ℝ, ν₀.map (fun x => SL2.uSL t • x) = ν₀) →
      -- the base walk started from `ν₀` has bounded mean heights for `N` steps
      (∀ j ≤ N, ∀ a, ∫⁻ p, fΩ a (stepProd j (fun i => clamp2 (p.1 i)) • p.2)
        ∂((Measure.infinitePi fun _ : ℕ => unifStep).prod ν₀) ≤ Cb a) →
      ν₀.real {x | ε * N <
        |Real.log (extNormSq l (A (SL2.aSL (-(N : ℝ))) (SL2.aSL N • x))) / 2 - N * Λ|} ≤
        C * Real.exp (-c * N) := by
  obtain ⟨C₀, c₀, hc₀, hwalk⟩ := G.growth_walk Λ hrate (half_pos hε) Cb hCb
  obtain ⟨K, hKdef⟩ : ∃ K : ℝ, K = (Real.log (d.choose l) + Real.log (max Cu 1)) / 2 := ⟨_, rfl⟩
  have hK0 : 0 ≤ K := by
    have h1 : (1 : ℝ) ≤ (d.choose l : ℝ) := by exact_mod_cast Nat.choose_pos hl
    have h2 := Real.log_nonneg h1
    have h3 := Real.log_nonneg (le_max_right Cu 1)
    rw [hKdef]
    positivity
  refine ⟨(d.choose l : ℝ) * |C₀| + Real.exp (c₀ * (2 * K / ε)), c₀, hc₀,
    fun N ν₀ hν₀ hU hadm => ?_⟩
  have hexp : 0 < Real.exp (-c₀ * N) := Real.exp_pos _
  have hC0 : 0 ≤ (d.choose l : ℝ) * |C₀| := by positivity
  rcases lt_or_ge (N : ℝ) (2 * K / ε) with hN | hN
  · -- small `N`: the trivial bound
    calc ν₀.real _ ≤ 1 := measureReal_le_one
      _ ≤ Real.exp (c₀ * (2 * K / ε)) * Real.exp (-c₀ * N) := by
          rw [← Real.exp_add]
          refine Real.one_le_exp ?_
          nlinarith
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) hexp.le
  · -- large `N`: the additive constant `K` is at most `(ε / 2) N`
    have hKN : K ≤ ε / 2 * N := by
      have := (div_le_iff₀ hε).1 hN
      linarith
    set B : Set Ω := {x | ε * N <
      |Real.log (extNormSq l (A (SL2.aSL (-(N : ℝ))) (SL2.aSL N • x))) / 2 - N * Λ|} with hB
    -- the coordinate events
    obtain ⟨Bad, hBad⟩ : ∃ Bad : {S : Finset (Fin d) // S.card = l} → Set ((ℕ → ℝ) × Ω),
        Bad = fun S => {q | ε / 2 * N <
          |G.c (SL2.aSL N * SL2.uSL (shearSum N fun i => clamp2 (q.1 i))) (e S q.2)
            - N * Λ|} := ⟨_, rfl⟩
    have hBad_meas : ∀ S, MeasurableSet (Bad S) := fun S => by
      rw [hBad]
      exact G.measurableSet_dev (he S) N _ _
    -- each of them has small probability, by the walk estimate on the section `e S`
    have hBad_le : ∀ S, ((Measure.infinitePi fun _ : ℕ => unifStep).prod ν₀) (Bad S) ≤
        ENNReal.ofReal (|C₀| * Real.exp (-c₀ * N)) := by
      intro S
      have hmS : Measurable (Prod.map (id : (ℕ → ℝ) → (ℕ → ℝ)) (e S)) :=
        measurable_id.prodMap (he S)
      have hprob : IsProbabilityMeasure (ν₀.map (e S)) := inferInstance
      have hlaw : G.toWalkSetup.law (ν₀.map (e S)) =
          ((Measure.infinitePi fun _ : ℕ => unifStep).prod ν₀).map (Prod.map id (e S)) := by
        rw [← Measure.map_prod_map _ _ measurable_id (he S), Measure.map_id]
        rfl
      have hadmS : G.toWalkSetup.Admissible Cb N (ν₀.map (e S)) := by
        intro j hj a
        rw [hlaw]
        refine (lintegral_map_le _ hmS.aemeasurable).trans ?_
        refine le_of_eq_of_le (lintegral_congr fun p => ?_) (hadm j hj a)
        change G.f a (walk G.toWalkSetup.T j p.1 (e S p.2)) = _
        rw [G.walk_toWalkSetup, hf, hπ_eq, he_π]
      have hw := hwalk N (ν₀.map (e S)) hprob hadmS
      rw [hlaw] at hw
      have hpre : ((Measure.infinitePi fun _ : ℕ => unifStep).prod ν₀) (Bad S) ≤
          (((Measure.infinitePi fun _ : ℕ => unifStep).prod ν₀).map (Prod.map id (e S)))
            {p | ε / 2 * N <
              |G.c (SL2.aSL N * SL2.uSL (shearSum N fun i => clamp2 (p.1 i))) p.2 - N * Λ|} := by
        have hBadS : Bad S = Prod.map id (e S) ⁻¹' {p : (ℕ → ℝ) × Z | ε / 2 * N <
            |G.c (SL2.aSL N * SL2.uSL (shearSum N fun i => clamp2 (p.1 i))) p.2 - N * Λ|} := by
          rw [hBad]
          rfl
        rw [hBadS]
        exact Measure.le_map_apply hmS.aemeasurable _
      refine hpre.trans ((ENNReal.ofReal_toReal (measure_ne_top _ _)).symm.trans_le
        (ENNReal.ofReal_le_ofReal (hw.trans ?_)))
      exact mul_le_mul_of_nonneg_right (le_abs_self _) hexp.le
    -- every section of the union of the coordinate events contains a translate of `B`
    have hsec : ∀ s : ℕ → ℝ, ν₀ B ≤ ν₀ (Prod.mk s ⁻¹' ⋃ S, Bad S) := by
      intro s
      have hR := abs_shearSum_clamp2_le N s
      rw [← measure_uSL_preimage hΩ hU (shearSum N fun i => clamp2 (s i)) B]
      refine measure_mono fun x hx => ?_
      by_contra hnot
      have hall : ∀ S : {S : Finset (Fin d) // S.card = l},
          |logJac (A (SL2.aSL N * SL2.uSL (shearSum N fun i => clamp2 (s i))) x)
            ((1 : Matrix (Fin d) (Fin d) ℝ).submatrix id (subsetEmb S)) - N * Λ| ≤
            ε / 2 * N := by
        intro S
        rw [← he_c]
        by_contra hS
        refine hnot (Set.mem_iUnion.2 ⟨S, ?_⟩)
        rw [hBad]
        exact not_le.1 hS
      have hfin := abs_log_extNormSq_cocycle_le hl hA_mul hA_one hJ hA_symp hCu N hR x hall
      have hx' : ε * N < |Real.log (extNormSq l (A (SL2.aSL (-(N : ℝ)))
          (SL2.aSL N • SL2.uSL (shearSum N fun i => clamp2 (s i)) • x))) / 2 - N * Λ| := hx
      rw [← hKdef] at hfin
      linarith
    -- Tonelli and the union bound
    have hmain : ν₀ B ≤ ENNReal.ofReal ((d.choose l : ℝ) * (|C₀| * Real.exp (-c₀ * N))) := by
      calc ν₀ B = ∫⁻ _ : ℕ → ℝ, ν₀ B ∂(Measure.infinitePi fun _ : ℕ => unifStep) := by
            rw [lintegral_const, measure_univ, mul_one]
        _ ≤ ∫⁻ s, ν₀ (Prod.mk s ⁻¹' ⋃ S, Bad S) ∂(Measure.infinitePi fun _ : ℕ => unifStep) :=
            lintegral_mono hsec
        _ = ((Measure.infinitePi fun _ : ℕ => unifStep).prod ν₀) (⋃ S, Bad S) :=
            (Measure.prod_apply (MeasurableSet.iUnion hBad_meas)).symm
        _ ≤ ∑ S, ((Measure.infinitePi fun _ : ℕ => unifStep).prod ν₀) (Bad S) :=
            measure_iUnion_fintype_le _ _
        _ ≤ ∑ _S : {S : Finset (Fin d) // S.card = l},
              ENNReal.ofReal (|C₀| * Real.exp (-c₀ * N)) :=
            Finset.sum_le_sum fun S _ => hBad_le S
        _ = ENNReal.ofReal ((d.choose l : ℝ) * (|C₀| * Real.exp (-c₀ * N))) := by
            rw [Finset.sum_const, Finset.card_univ, card_subsets, nsmul_eq_mul,
              ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    calc ν₀.real B ≤ (d.choose l : ℝ) * (|C₀| * Real.exp (-c₀ * N)) :=
          ENNReal.toReal_le_of_le_ofReal (by positivity) hmain
      _ = (d.choose l : ℝ) * |C₀| * Real.exp (-c₀ * N) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
          (by linarith [Real.exp_pos (c₀ * (2 * K / ε))]) hexp.le

end RationalBilliards
