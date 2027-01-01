/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.LinearAlgebra.Trace
import Mathlib.Analysis.InnerProductSpace.Trace

/-!
# Convergence of spectral projections ([Ru79, Proposition 1.3])

`A n` is a product of invertible maps of a Euclidean space whose factors grow subexponentially; the
singular values of `A n` have the exponents `χ i`.  `SV A b σ`: `b` is an orthonormal basis of
eigenvectors of `Aᵀ A`, with singular values `σ`.  `pj b J` is the projection onto the span of the
`b i`, `i ∈ J`.

* `step`: one factor turns the eigenspaces of the exponents `v`, `w` by at most `e^{-n (|v-w| -
  δ)}`;
* `multi`: the same for many factors;
* `exists_lim`: the projections onto the eigenspaces of one exponent converge, with this rate.
-/

open Set Filter Topology
open scoped InnerProductSpace RealInnerProductSpace

namespace RationalBilliards
namespace Sat19Met

set_option linter.unusedSectionVars false

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- the projection onto the span of the vectors `b i`, `i ∈ J` -/
noncomputable def pj (b : OrthonormalBasis ι ℝ E) (J : Finset ι) : E →L[ℝ] E :=
  ∑ i ∈ J, (innerSL ℝ (b i)).smulRight (b i)

lemma pj_apply (b : OrthonormalBasis ι ℝ E) (J : Finset ι) (x : E) :
    pj b J x = ∑ i ∈ J, ⟪b i, x⟫ • b i := by
  simp [pj, sum_apply]

lemma inner_pj (b : OrthonormalBasis ι ℝ E) (J : Finset ι) (x : E) (i : ι) :
    ⟪b i, pj b J x⟫ = if i ∈ J then ⟪b i, x⟫ else 0 := by
  rw [pj_apply, inner_sum]
  simp only [inner_smul_right, b.inner_eq_ite]
  simp

lemma pj_univ (b : OrthonormalBasis ι ℝ E) : pj b Finset.univ = 1 := by
  ext x
  rw [pj_apply]; exact b.sum_repr' x

lemma ext_b (b : OrthonormalBasis ι ℝ E) {x y : E} (h : ∀ i, ⟪b i, x⟫ = ⟪b i, y⟫) : x = y :=
  b.repr.injective (by ext i; rw [b.repr_apply_apply, b.repr_apply_apply, h i])

lemma pj_mul (b : OrthonormalBasis ι ℝ E) (J K : Finset ι) : pj b J * pj b K = pj b (J ∩ K) := by
  refine ContinuousLinearMap.ext fun x => ext_b b fun i => ?_
  show ⟪b i, pj b J (pj b K x)⟫ = _
  rw [inner_pj, inner_pj, inner_pj]
  by_cases h1 : i ∈ J <;> by_cases h2 : i ∈ K <;> simp [h1, h2]

lemma pj_symm (b : OrthonormalBasis ι ℝ E) (J : Finset ι) (x y : E) :
    ⟪pj b J x, y⟫ = ⟪x, pj b J y⟫ := by
  rw [pj_apply, pj_apply, sum_inner, inner_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [real_inner_smul_left, real_inner_smul_right, real_inner_comm x (b i)]; ring

lemma pj_adjoint (b : OrthonormalBasis ι ℝ E) (J : Finset ι) :
    ContinuousLinearMap.adjoint (pj b J) = pj b J :=
  ((ContinuousLinearMap.eq_adjoint_iff _ _).2 fun x y => pj_symm b J x y).symm

lemma norm_pj_sq (b : OrthonormalBasis ι ℝ E) (J : Finset ι) (x : E) :
    ‖pj b J x‖ ^ 2 = ∑ i ∈ J, ⟪b i, x⟫ ^ 2 := by
  have h1 : pj b J (pj b J x) = pj b J x := by
    show (pj b J * pj b J) x = _
    rw [pj_mul, Finset.inter_self]
  rw [← real_inner_self_eq_norm_sq, pj_symm, h1, pj_apply, inner_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [real_inner_smul_right, real_inner_comm]; ring

lemma norm_pj_le (b : OrthonormalBasis ι ℝ E) (J : Finset ι) (x : E) : ‖pj b J x‖ ≤ ‖x‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [norm_pj_sq]
  have h1 := norm_pj_sq b Finset.univ x
  rw [pj_univ] at h1
  refine (Finset.sum_le_univ_sum_of_nonneg fun i => sq_nonneg _).trans h1.symm.le

lemma norm_pj_le_one (b : OrthonormalBasis ι ℝ E) (J : Finset ι) : ‖pj b J‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by rw [one_mul]; exact norm_pj_le b J x

/-- the norm of the product in the other order -/
lemma norm_swap (b b' : OrthonormalBasis ι ℝ E) (J K : Finset ι) :
    ‖pj b J * pj b' K‖ = ‖pj b' K * pj b J‖ := by
  refine ((LinearIsometryEquiv.norm_map ContinuousLinearMap.adjoint
      (pj b J * pj b' K)).symm.trans ?_)
  congr 1
  have := ContinuousLinearMap.adjoint_comp (pj b J) (pj b' K)
  rw [pj_adjoint, pj_adjoint] at this
  exact this

/-- (D) an orthonormal basis of right singular vectors with the singular values `σ` -/
structure SV (A : E →L[ℝ] E) (b : OrthonormalBasis ι ℝ E) (σ : ι → ℝ) : Prop where
  pos : ∀ i, 0 < σ i
  orth : ∀ i j, ⟪A (b i), A (b j)⟫ = if i = j then σ i ^ 2 else 0

section SVlem

variable {A : E →L[ℝ] E} {b : OrthonormalBasis ι ℝ E} {σ : ι → ℝ}

lemma SV.norm_sq (h : SV A b σ) (J : Finset ι) (x : E) :
    ‖A (pj b J x)‖ ^ 2 = ∑ i ∈ J, σ i ^ 2 * ⟪b i, x⟫ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, pj_apply, map_sum, sum_inner]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [inner_sum, Finset.sum_eq_single i]
  · rw [map_smul, real_inner_smul_left, real_inner_smul_right, h.orth, ite_eq_left rfl]; ring
  · intro j _ hj
    rw [map_smul, map_smul, real_inner_smul_left, real_inner_smul_right, h.orth,
      ite_eq_right (Ne.symm hj)]; ring
  · exact fun h' => absurd hi h'

lemma SV.le (h : SV A b σ) {J : Finset ι} {t : ℝ} (ht : 0 ≤ t) (hJ : ∀ i ∈ J, σ i ≤ t) (x : E) :
    ‖A (pj b J x)‖ ≤ t * ‖pj b J x‖ := by
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [h.norm_sq, mul_pow, norm_pj_sq, Finset.mul_sum]
  refine Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  exact pow_le_pow_left₀ (h.pos i).le (hJ i hi) 2

lemma SV.ge (h : SV A b σ) {J : Finset ι} {t : ℝ} (ht : 0 ≤ t) (hJ : ∀ i ∈ J, t ≤ σ i) (x : E) :
    t * ‖pj b J x‖ ≤ ‖A x‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  have h1 := h.norm_sq Finset.univ x
  rw [pj_univ] at h1
  have h2 : ‖A x‖ ^ 2 = ∑ i, σ i ^ 2 * ⟪b i, x⟫ ^ 2 := h1
  rw [h2, mul_pow, norm_pj_sq, Finset.mul_sum]
  refine (Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)).trans
    (Finset.sum_le_univ_sum_of_nonneg fun i => by positivity)
  exact pow_le_pow_left₀ ht (hJ i hi) 2

end SVlem

/-- the hypotheses: a sequence of products, with exponents `χ` -/
structure Reg (A : ℕ → E →L[ℝ] E) (b : ℕ → OrthonormalBasis ι ℝ E) (σ : ℕ → ι → ℝ)
    (χ : ι → ℝ) : Prop where
  sv : ∀ n, SV (A n) (b n) (σ n)
  lim : ∀ i, Tendsto (fun n : ℕ => Real.log (σ n i) / n) atTop (𝓝 (χ i))
  fac : ∀ δ > 0, ∀ᶠ n : ℕ in atTop, ∀ x, ‖A (n + 1) x‖ ≤ Real.exp (n * δ) * ‖A n x‖ ∧
    ‖A n x‖ ≤ Real.exp (n * δ) * ‖A (n + 1) x‖

variable {A : ℕ → E →L[ℝ] E} {b : ℕ → OrthonormalBasis ι ℝ E} {σ : ℕ → ι → ℝ} {χ : ι → ℝ}

/-- the indices of the exponent `v` -/
noncomputable def gp (χ : ι → ℝ) (v : ℝ) : Finset ι := by
  classical exact Finset.univ.filter fun i => χ i = v

omit [DecidableEq ι] in
lemma mem_gp {v : ℝ} {i : ι} : i ∈ gp χ v ↔ χ i = v := by simp [gp]

/-- the values of the exponents -/
noncomputable def vals (χ : ι → ℝ) : Finset ℝ := by classical exact Finset.univ.image χ

omit [DecidableEq ι] in
lemma mem_vals {v : ℝ} : v ∈ vals χ ↔ ∃ i, χ i = v := by simp [vals]

lemma gp_inter {v w : ℝ} (h : v ≠ w) : gp χ v ∩ gp χ w = ∅ := by
  ext i
  simp only [Finset.mem_inter, mem_gp, Finset.notMem_empty, iff_false, not_and]
  exact fun h1 h2 => h (h1.symm.trans h2)

lemma pj_empty (b : OrthonormalBasis ι ℝ E) : pj b ∅ = 0 := by simp [pj]

lemma sum_pj (b : OrthonormalBasis ι ℝ E) : ∑ v ∈ vals χ, pj b (gp χ v) = 1 := by
  classical
  rw [← pj_univ b]
  unfold pj
  rw [← Finset.sum_biUnion]
  · congr 1
    ext i
    simp [mem_vals, mem_gp]
  · intro v _ w _ hvw
    exact Finset.disjoint_iff_inter_eq_empty.2 (gp_inter hvw)

/-- a lower bound for the gaps -/
lemma exists_gap (χ : ι → ℝ) : ∃ g > 0, ∀ v ∈ vals χ, ∀ w ∈ vals χ, v ≠ w → g ≤ |w - v| := by
  classical
  let T : Finset ℝ := ((vals χ ×ˢ vals χ).filter fun p => p.1 ≠ p.2).image fun p => |p.2 - p.1|
  rcases T.eq_empty_or_nonempty with h | h
  · refine ⟨1, one_pos, fun v hv w hw hvw => ?_⟩
    have : |w - v| ∈ T := Finset.mem_image.2 ⟨(v, w), by simp [hv, hw, hvw], rfl⟩
    rw [h] at this; exact absurd this (Finset.notMem_empty _)
  · refine ⟨T.min' h, ?_, fun v hv w hw hvw => T.min'_le _
      (Finset.mem_image.2 ⟨(v, w), by simp [hv, hw, hvw], rfl⟩)⟩
    obtain ⟨p, hp, hp'⟩ := Finset.mem_image.1 (T.min'_mem h)
    rw [← hp']
    simp only [Finset.mem_filter, Finset.mem_product] at hp
    exact abs_pos.2 (sub_ne_zero.2 (Ne.symm hp.2))

namespace Reg

variable (H : Reg A b σ χ)

include H

lemma ev {δ : ℝ} (hδ : 0 < δ) : ∀ᶠ n : ℕ in atTop, ∀ i, Real.exp (n * (χ i - δ)) ≤ σ n i ∧
    σ n i ≤ Real.exp (n * (χ i + δ)) := by
  refine Filter.eventually_all.2 fun i => ?_
  filter_upwards [(H.lim i).eventually (Icc_mem_nhds (sub_lt_self _ hδ) (lt_add_of_pos_right _ hδ)),
    eventually_gt_atTop 0] with n h1 hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have h2 := (H.sv n).pos i
  constructor
  · rw [← Real.le_log_iff_exp_le h2, mul_comm]
    exact (le_div_iff₀ hn0).1 h1.1
  · rw [← Real.log_le_iff_le_exp h2, mul_comm]
    exact (div_le_iff₀ hn0).1 h1.2

/-- **one factor** -/
theorem step {δ : ℝ} (hδ : 0 < δ) : ∀ᶠ n : ℕ in atTop, ∀ v ∈ vals χ, ∀ w ∈ vals χ, v ≠ w →
    ‖pj (b (n + 1)) (gp χ w) * pj (b n) (gp χ v)‖ ≤ Real.exp (-(n * (|w - v| - δ))) := by
  have hd : 0 < δ / 4 := by positivity
  -- a bound for the exponents
  obtain ⟨M, hM⟩ : ∃ M : ℝ, ∀ v ∈ vals χ, |v| ≤ M :=
    ⟨∑ v ∈ vals χ, |v|, fun v hv => Finset.single_le_sum (fun v _ => abs_nonneg v) hv⟩
  have hbig : ∀ᶠ n : ℕ in atTop, M + δ ≤ n * (δ / 4) := by
    have h1 : Tendsto (fun n : ℕ => (n : ℝ) * (δ / 4)) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_mul_const hd
    exact h1.eventually_ge_atTop _
  filter_upwards [H.ev hd, (tendsto_add_atTop_nat 1).eventually (H.ev hd), H.fac _ hd, hbig]
    with n h1 h2 h3 h4 v hv w hw hvw
  have hMv := abs_le.1 (hM v hv)
  have hMw := abs_le.1 (hM w hw)
  have hn0 : (0 : ℝ) ≤ n := n.cast_nonneg
  rcases lt_or_gt_of_ne hvw with h | h
  · -- `v < w`
    refine ContinuousLinearMap.opNorm_le_bound _ (Real.exp_pos _).le fun x => ?_
    show ‖pj (b (n + 1)) (gp χ w) (pj (b n) (gp χ v) x)‖ ≤ _
    set y := pj (b n) (gp χ v) x with hy
    have e1 := (H.sv (n + 1)).ge (J := gp χ w) (t := Real.exp (((n + 1 : ℕ) : ℝ) * (w - δ / 4)))
      (Real.exp_pos _).le (fun i hi => by rw [← mem_gp.1 hi]; exact (h2 i).1) y
    have e2 := (H.sv n).le (J := gp χ v) (t := Real.exp (n * (v + δ / 4)))
      (Real.exp_pos _).le (fun i hi => by rw [← mem_gp.1 hi]; exact (h1 i).2) x
    have e3 := norm_pj_le (b n) (gp χ v) x
    have e4 : Real.exp (((n + 1 : ℕ) : ℝ) * (w - δ / 4)) * ‖pj (b (n + 1)) (gp χ w) y‖ ≤
        Real.exp (n * (δ / 4)) * (Real.exp (n * (v + δ / 4)) * ‖x‖) := by
      refine (e1.trans (h3 y).1).trans (mul_le_mul_of_nonneg_left (e2.trans ?_) (Real.exp_pos _).le)
      exact mul_le_mul_of_nonneg_left e3 (Real.exp_pos _).le
    rw [← mul_assoc, ← Real.exp_add] at e4
    have e5 : ‖pj (b (n + 1)) (gp χ w) y‖ ≤ Real.exp (-(((n + 1 : ℕ) : ℝ) * (w - δ / 4))) *
        (Real.exp (n * (δ / 4) + n * (v + δ / 4)) * ‖x‖) := by
      rw [Real.exp_neg, ← div_eq_inv_mul, le_div_iff₀ (Real.exp_pos _), mul_comm]; exact e4
    refine e5.trans ?_
    rw [← mul_assoc, ← Real.exp_add, abs_of_pos (sub_pos.2 h)]
    refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (norm_nonneg _)
    push_cast
    nlinarith
  · -- `w < v`
    rw [norm_swap]
    refine ContinuousLinearMap.opNorm_le_bound _ (Real.exp_pos _).le fun x => ?_
    show ‖pj (b n) (gp χ v) (pj (b (n + 1)) (gp χ w) x)‖ ≤ _
    set y := pj (b (n + 1)) (gp χ w) x with hy
    have e1 := (H.sv n).ge (J := gp χ v) (t := Real.exp (n * (v - δ / 4)))
      (Real.exp_pos _).le (fun i hi => by rw [← mem_gp.1 hi]; exact (h1 i).1) y
    have e2 := (H.sv (n + 1)).le (J := gp χ w) (t := Real.exp (((n + 1 : ℕ) : ℝ) * (w + δ / 4)))
      (Real.exp_pos _).le (fun i hi => by rw [← mem_gp.1 hi]; exact (h2 i).2) x
    have e3 := norm_pj_le (b (n + 1)) (gp χ w) x
    have e4 : Real.exp (n * (v - δ / 4)) * ‖pj (b n) (gp χ v) y‖ ≤
        Real.exp (n * (δ / 4)) * (Real.exp (((n + 1 : ℕ) : ℝ) * (w + δ / 4)) * ‖x‖) := by
      refine (e1.trans (h3 y).2).trans (mul_le_mul_of_nonneg_left (e2.trans ?_) (Real.exp_pos _).le)
      exact mul_le_mul_of_nonneg_left e3 (Real.exp_pos _).le
    rw [← mul_assoc, ← Real.exp_add] at e4
    have e5 : ‖pj (b n) (gp χ v) y‖ ≤ Real.exp (-(n * (v - δ / 4))) *
        (Real.exp (n * (δ / 4) + ((n + 1 : ℕ) : ℝ) * (w + δ / 4)) * ‖x‖) := by
      rw [Real.exp_neg, ← div_eq_inv_mul, le_div_iff₀ (Real.exp_pos _), mul_comm]; exact e4
    refine e5.trans ?_
    rw [← mul_assoc, ← Real.exp_add, abs_of_neg (sub_neg.2 h)]
    refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (norm_nonneg _)
    push_cast
    nlinarith

/-- **many factors** ([Ru79, Proposition 1.3]) -/
theorem multi {c : ℝ} (hc : 0 < c) (hc1 : c < 1) : ∃ N : ℕ, ∀ n ≥ N, ∀ k : ℕ, ∀ v ∈ vals χ,
    ∀ w ∈ vals χ, ‖pj (b (n + k)) (gp χ w) * pj (b n) (gp χ v)‖ ≤
      2 * Real.exp (-(n * ((1 - c) * |w - v|))) := by
  classical
  obtain ⟨g, hg, hgap⟩ := exists_gap χ
  set δ : ℝ := c * g / 2 with hδ
  have hδ0 : 0 < δ := by positivity
  have hδg : δ < g := by rw [hδ]; nlinarith
  set q : ℝ := Real.exp (-(g - δ)) with hq
  have hq0 : 0 < q := Real.exp_pos _
  have hq1 : q < 1 := Real.exp_lt_one_iff.2 (by linarith)
  set s : ℝ := ((vals χ).card : ℝ) with hs
  have hsmall : ∀ᶠ n : ℕ in atTop, 2 * s * Real.exp (-(n * δ)) / (1 - q) ≤ 1 := by
    have h1 : Tendsto (fun n : ℕ => Real.exp (-((n : ℝ) * δ))) atTop (𝓝 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero.comp
        (tendsto_natCast_atTop_atTop.atTop_mul_const hδ0)
    have h2 := (h1.const_mul (2 * s)).div_const (1 - q)
    rw [mul_zero, zero_div] at h2
    exact h2.eventually (ge_mem_nhds one_pos)
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.1 (H.step hδ0)
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.1 hsmall
  refine ⟨max N₁ N₂, fun n hn k v hv => ?_⟩
  have hn0 : (0 : ℝ) ≤ n := n.cast_nonneg
  let M : ℝ → ℝ := fun w => Real.exp (-(n * ((1 - c) * |w - v|)))
  have hM : ∀ w, 0 < M w := fun w => Real.exp_pos _
  -- the sum of the errors
  have hgeo : ∀ k : ℕ, 1 + 2 * s * Real.exp (-(n * δ)) * ∑ l ∈ Finset.range k, q ^ l ≤ 2 :=
      fun k => by
    have h1 : ∑ l ∈ Finset.range k, q ^ l ≤ (1 - q)⁻¹ := by
      rw [← tsum_geometric_of_lt_one hq0.le hq1]
      exact (summable_geometric_of_lt_one hq0.le hq1).sum_le_tsum _ fun i _ => by positivity
    have h2 := hN₂ n (le_of_max_le_right hn)
    have h3 : 2 * s * Real.exp (-(n * δ)) * ∑ l ∈ Finset.range k, q ^ l ≤
        2 * s * Real.exp (-(n * δ)) * (1 - q)⁻¹ :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    rw [← div_eq_mul_inv] at h3
    linarith
  have key : ∀ k : ℕ, ∀ w ∈ vals χ, ‖pj (b (n + k)) (gp χ w) * pj (b n) (gp χ v)‖ ≤
      M w * (1 + 2 * s * Real.exp (-(n * δ)) * ∑ l ∈ Finset.range k, q ^ l) := by
    intro k
    induction k with
    | zero =>
      intro w hw
      rw [add_zero, pj_mul, Finset.sum_range_zero, mul_zero, add_zero, mul_one]
      by_cases h : w = v
      · subst h
        have : M w = 1 := by simp [M]
        rw [this]; exact norm_pj_le_one _ _
      · rw [gp_inter h, pj_empty, norm_zero]; exact (hM w).le
    | succ k ih =>
      intro w hw
      -- insert the projections at time `n + k`
      have e1 : pj (b (n + (k + 1))) (gp χ w) * pj (b n) (gp χ v) =
          ∑ u ∈ vals χ, pj (b (n + k + 1)) (gp χ w) * pj (b (n + k)) (gp χ u) *
            (pj (b (n + k)) (gp χ u) * pj (b n) (gp χ v)) := by
        have e2 : ∀ u, pj (b (n + k + 1)) (gp χ w) * pj (b (n + k)) (gp χ u) *
            (pj (b (n + k)) (gp χ u) * pj (b n) (gp χ v)) =
            pj (b (n + k + 1)) (gp χ w) * pj (b (n + k)) (gp χ u) * pj (b n) (gp χ v) := fun u => by
          rw [mul_assoc, ← mul_assoc (pj (b (n + k)) (gp χ u)), pj_mul, Finset.inter_self,
            ← mul_assoc]
        simp only [e2]
        rw [← Finset.sum_mul, ← Finset.mul_sum, sum_pj, mul_one]; rfl
      rw [e1]
      refine (norm_sum_le _ _).trans ?_
      have hstep := hN₁ (n + k) (by omega)
      have e3 : ∀ u ∈ vals χ, ‖pj (b (n + k + 1)) (gp χ w) * pj (b (n + k)) (gp χ u) *
          (pj (b (n + k)) (gp χ u) * pj (b n) (gp χ v))‖ ≤
          (if u = w then ‖pj (b (n + k)) (gp χ w) * pj (b n) (gp χ v)‖ else 0) +
            M w * (2 * Real.exp (-(n * δ)) * q ^ k) := by
        intro u hu
        refine (norm_mul_le _ _).trans ?_
        by_cases huw : u = w
        · subst huw
          rw [ite_eq_left rfl]
          have e4 : ‖pj (b (n + k + 1)) (gp χ u) * pj (b (n + k)) (gp χ u)‖ ≤ 1 :=
            (norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _)
              (norm_pj_le_one _ _)).trans (norm_pj_le_one _ _))
          have e5 := hM u
          have e6 : 0 ≤ M u * (2 * Real.exp (-(n * δ)) * q ^ k) := by positivity
          exact (mul_le_of_le_one_left (norm_nonneg _) e4).trans (le_add_of_nonneg_right e6)
        · rw [ite_eq_right huw, zero_add]
          have e4 := hstep u hu w hw huw
          have e5 := (ih u hu).trans (mul_le_mul_of_nonneg_left (hgeo k) (hM u).le)
          refine (mul_le_mul e4 e5 (norm_nonneg _) (Real.exp_pos _).le).trans ?_
          have e7 : Real.exp (-(((n + k : ℕ) : ℝ) * (|w - u| - δ))) * M u ≤
              M w * (Real.exp (-(n * δ)) * q ^ k) := by
            rw [hq, ← Real.exp_natCast_mul, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
            refine Real.exp_le_exp.2 ?_
            have t1 := hgap u hu w hw huw
            have t2 : |w - v| ≤ |w - u| + |u - v| := abs_sub_le _ _ _
            have t3 : |u - v| ≤ |w - u| + |w - v| := by
              have := abs_sub_le u w v
              rwa [abs_sub_comm u w] at this
            have t4 : 2 * δ ≤ |w - u| + (1 - c) * (|u - v| - |w - v|) := by
              have t5 : c * g = 2 * δ := by rw [hδ]; ring
              have t6 : 0 < 1 - c := by linarith
              nlinarith
            have t7 : (0 : ℝ) ≤ k := k.cast_nonneg
            push_cast
            nlinarith [mul_le_mul_of_nonneg_left t4 hn0, mul_le_mul_of_nonneg_left t1 t7]
          calc _ = 2 * (Real.exp (-(((n + k : ℕ) : ℝ) * (|w - u| - δ))) * M u) := by ring
            _ ≤ 2 * (M w * (Real.exp (-(n * δ)) * q ^ k)) := mul_le_mul_of_nonneg_left e7 two_pos.le
            _ = _ := by ring
      refine (Finset.sum_le_sum e3).trans ?_
      rw [Finset.sum_add_distrib, Finset.sum_ite_eq' (vals χ) w, ite_eq_left hw, Finset.sum_const,
        nsmul_eq_mul, Finset.sum_range_succ]
      have e8 := ih w hw
      calc _ ≤ M w * (1 + 2 * s * Real.exp (-(n * δ)) * ∑ l ∈ Finset.range k, q ^ l) +
            s * (M w * (2 * Real.exp (-(n * δ)) * q ^ k)) := add_le_add e8 le_rfl
        _ = _ := by ring
  intro w hw
  refine (key k w hw).trans ?_
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right (hgeo k) (hM w).le

/-- **the projections converge** -/
theorem exists_lim : ∃ P : ℝ → E →L[ℝ] E,
    (∀ v ∈ vals χ, Tendsto (fun n => pj (b n) (gp χ v)) atTop (𝓝 (P v))) ∧
    ∀ c : ℝ, 0 < c → c < 1 → ∃ N : ℕ, ∀ n ≥ N, ∀ v ∈ vals χ, ∀ w ∈ vals χ,
      ‖pj (b n) (gp χ w) * P v‖ ≤ 2 * Real.exp (-(n * ((1 - c) * |w - v|))) := by
  classical
  obtain ⟨g, hg, hgap⟩ := exists_gap χ
  obtain ⟨N, hN⟩ := H.multi (c := 1 / 2) (by norm_num) (by norm_num)
  set s : ℝ := ((vals χ).card : ℝ) with hs
  -- the projections form a Cauchy sequence
  have h1 : ∀ v ∈ vals χ, ∀ n ≥ N, ∀ k, ‖pj (b (n + k)) (gp χ v) - pj (b n) (gp χ v)‖ ≤
      4 * s * Real.exp (-(n * (g / 2))) := by
    intro v hv n hn k
    have hn0 : (0 : ℝ) ≤ n := n.cast_nonneg
    have hb : ∀ u ∈ vals χ, u ≠ v → ∀ p ∈ ({v, u} : Finset ℝ), True := fun _ _ _ _ _ => trivial
    have e0 : ∀ u ∈ vals χ, ∀ w ∈ vals χ, u ≠ w →
        ‖pj (b (n + k)) (gp χ w) * pj (b n) (gp χ u)‖ ≤ 2 * Real.exp (-(n * (g / 2))) :=
      fun u hu w hw huw => by
        refine (hN n hn k u hu w hw).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_)
          two_pos.le)
        have := hgap u hu w hw huw
        nlinarith
    have e1 : pj (b (n + k)) (gp χ v) - pj (b n) (gp χ v) =
        ∑ u ∈ (vals χ).erase v, pj (b (n + k)) (gp χ v) * pj (b n) (gp χ u) -
          ∑ u ∈ (vals χ).erase v, pj (b (n + k)) (gp χ u) * pj (b n) (gp χ v) := by
      have e2 : pj (b (n + k)) (gp χ v) = pj (b (n + k)) (gp χ v) * pj (b n) (gp χ v) +
          ∑ u ∈ (vals χ).erase v, pj (b (n + k)) (gp χ v) * pj (b n) (gp χ u) := by
        rw [Finset.add_sum_erase _ (fun u => pj (b (n + k)) (gp χ v) * pj (b n) (gp χ u)) hv,
          ← Finset.mul_sum, sum_pj, mul_one]
      have e3 : pj (b n) (gp χ v) = pj (b (n + k)) (gp χ v) * pj (b n) (gp χ v) +
          ∑ u ∈ (vals χ).erase v, pj (b (n + k)) (gp χ u) * pj (b n) (gp χ v) := by
        rw [Finset.add_sum_erase _ (fun u => pj (b (n + k)) (gp χ u) * pj (b n) (gp χ v)) hv,
          ← Finset.sum_mul, sum_pj, one_mul]
      refine (congrArg₂ (· - ·) e2 e3).trans ?_
      show _ + _ - (_ + _) = _
      abel
    rw [e1]
    refine (norm_sub_le _ _).trans ?_
    have e4 : ∀ F : ℝ → E →L[ℝ] E, (∀ u ∈ (vals χ).erase v, ‖F u‖ ≤ 2 * Real.exp (-(n * (g / 2)))) →
        ‖∑ u ∈ (vals χ).erase v, F u‖ ≤ s * (2 * Real.exp (-(n * (g / 2)))) := fun F hF => by
      refine (norm_sum_le_of_le _ hF).trans ?_
      rw [Finset.sum_const, nsmul_eq_mul]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      exact Nat.cast_le.2 (Finset.card_le_card (Finset.erase_subset _ _))
    have e5 := e4 (fun u => pj (b (n + k)) (gp χ v) * pj (b n) (gp χ u)) fun u hu =>
      e0 u (Finset.mem_of_mem_erase hu) v hv (Finset.ne_of_mem_erase hu)
    have e6 := e4 (fun u => pj (b (n + k)) (gp χ u) * pj (b n) (gp χ v)) fun u hu =>
      e0 v hv u (Finset.mem_of_mem_erase hu) (Finset.ne_of_mem_erase hu).symm
    linarith
  have hexp : Tendsto (fun n : ℕ => 4 * s * Real.exp (-((n : ℝ) * (g / 2)))) atTop (𝓝 0) := by
    have h2 : Tendsto (fun n : ℕ => Real.exp (-((n : ℝ) * (g / 2)))) atTop (𝓝 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero.comp
        (tendsto_natCast_atTop_atTop.atTop_mul_const (half_pos hg))
    simpa using h2.const_mul (4 * s)
  have h3 : ∀ v ∈ vals χ, ∃ P, Tendsto (fun n => pj (b n) (gp χ v)) atTop (𝓝 P) := fun v hv => by
    refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff'.2 fun ε hε => ?_)
    obtain ⟨n, hn, hn'⟩ := ((hexp.eventually (gt_mem_nhds hε)).and (eventually_ge_atTop N)).exists
    refine ⟨n, fun k hk => ?_⟩
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
    rw [dist_eq_norm]
    exact (h1 v hv n hn' j).trans_lt hn
  choose! P hP using h3
  refine ⟨P, hP, fun c hc hc1 => ?_⟩
  obtain ⟨N', hN'⟩ := H.multi hc hc1
  refine ⟨N', fun n hn v hv w hw => ?_⟩
  have h4 : Tendsto (fun k => pj (b n) (gp χ w) * pj (b (n + k)) (gp χ v)) atTop
      (𝓝 (pj (b n) (gp χ w) * P v)) := by
    refine Tendsto.const_mul _ ((hP v hv).comp ?_)
    exact tendsto_atTop_mono (fun k => Nat.le_add_left k n) tendsto_id
  refine le_of_tendsto' h4.norm fun k => ?_
  rw [norm_swap, abs_sub_comm]
  exact hN' n hn k w hw v hv

end Reg

/-- the properties of the limits of `exists_lim` -/
structure LimP (A : ℕ → E →L[ℝ] E) (b : ℕ → OrthonormalBasis ι ℝ E) (χ : ι → ℝ)
    (P : ℝ → E →L[ℝ] E) : Prop where
  conv : ∀ v ∈ vals χ, Tendsto (fun n => pj (b n) (gp χ v)) atTop (𝓝 (P v))
  rate : ∀ c : ℝ, 0 < c → c < 1 → ∃ N : ℕ, ∀ n ≥ N, ∀ v ∈ vals χ, ∀ w ∈ vals χ,
      ‖pj (b n) (gp χ w) * P v‖ ≤ 2 * Real.exp (-(n * ((1 - c) * |w - v|)))

namespace LimP

variable {P : ℝ → E →L[ℝ] E} (L : LimP A b χ P)

include L

lemma mul_self {v : ℝ} (hv : v ∈ vals χ) : P v * P v = P v := by
  have h1 := (L.conv v hv).mul (L.conv v hv)
  simp only [pj_mul, Finset.inter_self] at h1
  exact tendsto_nhds_unique h1 (L.conv v hv)

lemma mul_ne {v w : ℝ} (hv : v ∈ vals χ) (hw : w ∈ vals χ) (h : v ≠ w) : P v * P w = 0 := by
  have h1 := (L.conv v hv).mul (L.conv w hw)
  simp only [pj_mul, gp_inter h, pj_empty] at h1
  exact tendsto_nhds_unique h1 tendsto_const_nhds

lemma symm {v : ℝ} (hv : v ∈ vals χ) (x y : E) : ⟪P v x, y⟫ = ⟪x, P v y⟫ := by
  have h1 : ∀ z, Tendsto (fun n => pj (b n) (gp χ v) z) atTop (𝓝 (P v z)) := fun z =>
    ((ContinuousLinearMap.apply ℝ E z).continuous.tendsto _).comp (L.conv v hv)
  have h2 := Filter.Tendsto.inner (𝕜 := ℝ) (h1 x) (tendsto_const_nhds (x := y))
  have h3 := Filter.Tendsto.inner (𝕜 := ℝ) (tendsto_const_nhds (x := x)) (h1 y)
  simp only [pj_symm] at h2
  exact tendsto_nhds_unique h2 h3

lemma sum_eq : ∑ v ∈ vals χ, P v = 1 := by
  have h1 := tendsto_finsetSum (vals χ) L.conv
  simp only [sum_pj] at h1
  exact tendsto_nhds_unique h1 tendsto_const_nhds

lemma finrank_range {v : ℝ} (hv : v ∈ vals χ) :
    Module.finrank ℝ (LinearMap.range (P v).toLinearMap) = (gp χ v).card := by
  let T : (E →L[ℝ] E) →ₗ[ℝ] ℝ := (LinearMap.trace ℝ E) ∘ₗ (ContinuousLinearMap.coeLM ℝ)
  have hT : Continuous T := LinearMap.continuous_of_finiteDimensional T
  have h1 : ∀ n, T (pj (b n) (gp χ v)) = (gp χ v).card := fun n => by
    have h2 : T (pj (b n) (gp χ v)) = ∑ i, ⟪b n i, pj (b n) (gp χ v) (b n i)⟫ :=
      LinearMap.trace_eq_sum_inner _ (b n)
    rw [h2]
    simp only [inner_pj, OrthonormalBasis.inner_eq_ite, ite_true]
    simp
  have h3 : T (P v) = (gp χ v).card := by
    have h4 := (hT.tendsto _).comp (L.conv v hv)
    have h5 : (T ∘ fun n => pj (b n) (gp χ v)) = fun _ => ((gp χ v).card : ℝ) := funext h1
    rw [h5] at h4
    exact tendsto_nhds_unique h4 tendsto_const_nhds
  have h6 : LinearMap.IsProj (LinearMap.range (P v).toLinearMap) (P v).toLinearMap :=
    ⟨fun x => ⟨x, rfl⟩, by
      rintro _ ⟨y, rfl⟩
      exact congrArg (fun F : E →L[ℝ] E => F y) (L.mul_self hv)⟩
  have h7 := h6.trace
  have h8 : ((Module.finrank ℝ (LinearMap.range (P v).toLinearMap) : ℕ) : ℝ) =
      (gp χ v).card := h7.symm.trans h3
  exact_mod_cast h8

lemma decomp (x : E) : ∑ v ∈ vals χ, P v x = x := by
  have h1 := congrArg (fun F : E →L[ℝ] E => F x) L.sum_eq
  simpa [sum_apply] using h1

/-- **the upper bound of the growth** on the slow spaces -/
theorem upper (H : Reg A b σ χ) (v : ℝ) {δ : ℝ} (hδ : 0 < δ) : ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (x : E),
    (∀ w ∈ vals χ, v < w → P w x = 0) → ‖A n x‖ ≤ C * Real.exp (n * (v + δ)) * ‖x‖ := by
  classical
  obtain ⟨D, hD0, hD⟩ : ∃ D : ℝ, 0 < D ∧ ∀ w ∈ vals χ, |w - v| ≤ D :=
    ⟨∑ w ∈ vals χ, |w - v| + 1, add_pos_of_nonneg_of_pos
      (Finset.sum_nonneg fun w _ => abs_nonneg _) one_pos, fun w hw => by
      have := Finset.single_le_sum (f := fun w => |w - v|) (fun w _ => abs_nonneg _) hw
      linarith⟩
  set c : ℝ := min (1 / 2) (δ / 2 / D) with hc
  have hc0 : 0 < c := lt_min (by norm_num) (by positivity)
  have hc1 : c < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have hcD : c * D ≤ δ / 2 := by
    rw [← le_div_iff₀ hD0]; exact min_le_right _ _
  obtain ⟨N₁, hN₁⟩ := L.rate c hc0 hc1
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.1 (H.ev (half_pos hδ))
  set s : ℝ := ((vals χ).card : ℝ) with hs
  set N := max N₁ N₂ with hN
  -- large `n`
  have hlarge : ∀ n ≥ N, ∀ x, (∀ w ∈ vals χ, v < w → P w x = 0) →
      ‖A n x‖ ≤ s * (2 * s + 1) * Real.exp (n * (v + δ)) * ‖x‖ := by
    intro n hn x hx
    have hn0 : (0 : ℝ) ≤ n := n.cast_nonneg
    have e0 : x = ∑ w ∈ vals χ, pj (b n) (gp χ w) x := by
      have h1 := congrArg (fun F : E →L[ℝ] E => F x) (sum_pj (χ := χ) (b n))
      simpa [sum_apply] using h1.symm
    have e1 : ‖A n x‖ ≤ ∑ w ∈ vals χ, ‖A n (pj (b n) (gp χ w) x)‖ := by
      conv_lhs => rw [e0, map_sum]
      exact norm_sum_le _ _
    refine e1.trans ?_
    have e2 : ∀ w ∈ vals χ, ‖A n (pj (b n) (gp χ w) x)‖ ≤
        (2 * s + 1) * Real.exp (n * (v + δ)) * ‖x‖ := by
      intro w hw
      have e3 := (H.sv n).le (J := gp χ w) (t := Real.exp (n * (w + δ / 2))) (Real.exp_pos _).le
        (fun i hi => by rw [← mem_gp.1 hi]; exact (hN₂ n (le_of_max_le_right hn) i).2) x
      refine e3.trans ?_
      rcases le_or_gt w v with hwv | hwv
      · have e4 : Real.exp (n * (w + δ / 2)) ≤ Real.exp (n * (v + δ)) :=
          Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (by linarith) hn0)
        have e5 : (1 : ℝ) ≤ 2 * s + 1 := by
          have : (0 : ℝ) ≤ s := Nat.cast_nonneg _
          linarith
        refine mul_le_mul ?_ (norm_pj_le _ _ _) (norm_nonneg _) (by positivity)
        exact e4.trans (le_mul_of_one_le_left (Real.exp_pos _).le e5)
      · have e4 : ‖pj (b n) (gp χ w) x‖ ≤
          s * (2 * Real.exp (-(n * ((1 - c) * (w - v)))) * ‖x‖) := by
          conv_lhs => rw [← L.decomp x, map_sum]
          refine (norm_sum_le_of_le (f := fun u => pj (b n) (gp χ w) (P u x))
            (n := fun _ => 2 * Real.exp (-(n * ((1 - c) * (w - v)))) * ‖x‖) _ fun u hu =>
                ?_).trans ?_
          · rcases le_or_gt u v with huv | huv
            · have e5 := (pj (b n) (gp χ w) * P u).le_of_opNorm_le
                (hN₁ n (le_of_max_le_left hn) u hu w hw) x
              refine e5.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
                (Real.exp_le_exp.2 ?_) two_pos.le) (norm_nonneg _))
              have e6 : w - v ≤ |w - u| := (by linarith : w - v ≤ w - u).trans (le_abs_self _)
              have e7 := mul_le_mul_of_nonneg_left e6 (by linarith : (0 : ℝ) ≤ 1 - c)
              nlinarith
            · rw [hx u hu huv, map_zero, norm_zero]; positivity
          · rw [Finset.sum_const, nsmul_eq_mul]
        have e5 : Real.exp (n * (w + δ / 2)) * Real.exp (-(n * ((1 - c) * (w - v)))) ≤
            Real.exp (n * (v + δ)) := by
          rw [← Real.exp_add]
          refine Real.exp_le_exp.2 ?_
          have e6 : c * (w - v) ≤ δ / 2 := by
            have := hD w hw
            rw [abs_of_pos (sub_pos.2 hwv)] at this
            exact (mul_le_mul_of_nonneg_left this hc0.le).trans hcD
          nlinarith
        have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg _
        calc _ ≤ Real.exp (n * (w + δ / 2)) *
              (s * (2 * Real.exp (-(n * ((1 - c) * (w - v)))) * ‖x‖)) :=
              mul_le_mul_of_nonneg_left e4 (Real.exp_pos _).le
          _ = 2 * s * (Real.exp (n * (w +
              δ / 2)) * Real.exp (-(n * ((1 - c) * (w - v))))) * ‖x‖ := by
              ring
          _ ≤ 2 * s * Real.exp (n * (v + δ)) * ‖x‖ := by gcongr
          _ ≤ _ := by gcongr; linarith
    refine (Finset.sum_le_sum e2).trans (le_of_eq ?_)
    rw [Finset.sum_const, nsmul_eq_mul]; ring
  -- all `n`
  set C₀ : ℝ := ∑ n ∈ Finset.range N, ‖A n‖ * Real.exp (-(n * (v + δ))) with hC₀
  have hC₀0 : 0 ≤ C₀ := Finset.sum_nonneg fun n _ => by positivity
  have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg _
  refine ⟨C₀ + s * (2 * s + 1) + 1, by positivity, fun n x hx => ?_⟩
  rcases lt_or_ge n N with hn | hn
  · have h1 : ‖A n‖ * Real.exp (-(n * (v + δ))) ≤ C₀ :=
      Finset.single_le_sum (f := fun n : ℕ => ‖A n‖ * Real.exp (-(n * (v + δ))))
        (fun n _ => by positivity) (Finset.mem_range.2 hn)
    have h2 : ‖A n‖ ≤ C₀ * Real.exp (n * (v + δ)) := by
      rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)] at h1
      exact h1
    refine ((A n).le_of_opNorm_le h2 x).trans ?_
    gcongr
    nlinarith
  · refine (hlarge n hn x hx).trans ?_
    gcongr
    linarith

/-- **the lower bound of the growth** -/
theorem lower (H : Reg A b σ χ) {v : ℝ} (hv : v ∈ vals χ) {x : E} (hx : P v x ≠ 0) {δ : ℝ}
    (hδ : 0 < δ) : ∀ᶠ n : ℕ in atTop, Real.exp (n * (v - δ)) ≤ ‖A n x‖ := by
  have h1 : Tendsto (fun n => ‖pj (b n) (gp χ v) x‖) atTop (𝓝 ‖P v x‖) :=
    (((ContinuousLinearMap.apply ℝ E x).continuous.tendsto _).comp (L.conv v hv)).norm
  have h2 : 0 < ‖P v x‖ := norm_pos_iff.2 hx
  have h3 : Tendsto (fun n : ℕ => Real.exp ((n : ℝ) * (δ / 2))) atTop atTop :=
    Real.tendsto_exp_atTop.comp (tendsto_natCast_atTop_atTop.atTop_mul_const (half_pos hδ))
  filter_upwards [H.ev (half_pos hδ), h1.eventually (lt_mem_nhds (half_lt_self h2)),
    h3.eventually_ge_atTop (2 / ‖P v x‖)] with n e1 e2 e3
  have e4 := (H.sv n).ge (J := gp χ v) (t := Real.exp (n * (v - δ / 2))) (Real.exp_pos _).le
    (fun i hi => by rw [← mem_gp.1 hi]; exact (e1 i).1) x
  refine le_trans ?_ e4
  have e5 : 1 ≤ Real.exp ((n : ℝ) * (δ / 2)) * ‖pj (b n) (gp χ v) x‖ := by
    calc (1 : ℝ) = 2 / ‖P v x‖ * (‖P v x‖ / 2) := by field_simp
      _ ≤ _ := mul_le_mul e3 e2.le (by positivity) (Real.exp_pos _).le
  calc Real.exp (n * (v - δ)) = Real.exp (n * (v - δ)) * 1 := (mul_one _).symm
    _ ≤ Real.exp (n * (v - δ)) * (Real.exp ((n : ℝ) * (δ / 2)) * ‖pj (b n) (gp χ v) x‖) :=
      mul_le_mul_of_nonneg_left e5 (Real.exp_pos _).le
    _ = _ := by rw [← mul_assoc, ← Real.exp_add]; congr 2; ring

/-- **the exact rate** -/
theorem rate_eq (H : Reg A b σ χ) {v : ℝ} (hv : v ∈ vals χ) {x : E} (hx : P v x ≠ 0)
    (hx' : ∀ w ∈ vals χ, v < w → P w x = 0) :
    Tendsto (fun n : ℕ => Real.log ‖A n x‖ / n) atTop (𝓝 v) := by
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  obtain ⟨C, hC, hCn⟩ := L.upper H v (half_pos hε)
  have hx0 : 0 < ‖x‖ := norm_pos_iff.2 fun h => hx (by rw [h, map_zero])
  have h1 : Tendsto (fun n : ℕ => Real.log (C * ‖x‖) / n) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat _
  filter_upwards [L.lower H hv hx (half_pos hε), h1.eventually (gt_mem_nhds (half_pos hε)),
    eventually_gt_atTop 0] with n h2 h3 hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have h4 : 0 < ‖A n x‖ := (Real.exp_pos _).trans_le h2
  have h5 := hCn n x hx'
  have h6 : Real.log ‖A n x‖ ≤ Real.log (C * ‖x‖) + n * (v + ε / 2) := by
    refine (Real.log_le_log h4 h5).trans (le_of_eq ?_)
    rw [mul_right_comm, Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp]
  have h7 : n * (v - ε / 2) ≤ Real.log ‖A n x‖ := (Real.le_log_iff_exp_le h4).2 h2
  rw [Real.dist_eq, abs_lt]
  constructor
  · have : v - ε / 2 ≤ Real.log ‖A n x‖ / n := by rw [le_div_iff₀ hn0]; linarith
    linarith
  · have : Real.log ‖A n x‖ / n ≤ Real.log (C * ‖x‖) / n + (v + ε / 2) := by
      rw [div_add' _ _ _ hn0.ne', div_le_div_iff_of_pos_right hn0]; linarith
    linarith

end LimP

end Sat19Met
end RationalBilliards
