/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Basic.OccupiedCells
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Probability.Kernel.Composition.MeasureComp

/-!
# The depth at the partner and the domination of the corrected partner (Lemmas 8.4 and 8.5)

Abstract forms of the steps of the proofs of Lemma 8.4 ("Depth comparison") and Lemma 8.5
("Domination of the corrected partner") of the paper, Section 8.

## Lemma 8.4

Distances to subspaces are `Metric.infDist`. Instead of the gap of the paper (the norm of the
difference of the orthogonal projections) the hypotheses use the weaker one-sided relation
`SubspaceNear A B g` (every `a ∈ A` is within `g ‖a‖` of `B`); All statements hold in arbitrary
real normed spaces.

* `infDist_le_of_subspaceNear`, `abs_infDist_sup_sub_le`, `angle_of_subspaceNear`: the distance
  from a vector to a subspace, and to the sum of two subspaces making a definite angle, changes
  by at most a multiple of the gaps ("The angle bound controls the perturbation of the sum of the
  two subspaces in the numerator").
* `subspaceNear_map_of_graph`: the step `gap(Ta G', G_Y) ≪ γ`.
* `depth_ratio_sub_one_le`: **Lemma 8.4** — from "the exact ratio"
  `b'/b = dist(p + e, Ta G' + L') / dist((I + H_*) q_j, G')` the bound
  `|b'/b - 1| ≤ 2 (C_q (2 gap(G', G) + ‖H_*‖) + ε + 4 κ C_p (γ₁ + gap(L', L)))`.
* `abs_log_le_of_abs_sub_one_le`: `b' ≍ b` in the logarithmic form used for `C₂` in Lemma 8.5.

## Lemma 8.5

Labels live in a measurable space `𝒜`, first rows in `X`; `L` is the label measure `L_j`, the
kernel `ℓ` gives the normalized section volumes `ℓ_a`, so that `𝔪_j = L ⊗ₘ ℓ`, and `K m` is the
matching kernel at the prescribed integer `m`.

* `bind_comap_eq_of_disintegration`: "both marginals equal `L_j`" — the kernel
  `K_m(a, ·) = κ_{m, ψ_m(a)}` built from a disintegration of `L_j` over `ψ_m` preserves `L_j`.
* `measure_iUnion_inter_preimage_le`: the sum over the transport matrices `T`: branch maps with
  disjoint images and density at most `C₁` give density at most
  `C₁ ∑_T 1_{Φ_T(D_{m,T})} ≤ C₁`.
* `partner_map_le_of_slice`: the "first bound" — at one prescribed integer the law of the
  corrected partner is at most `C₁ 𝔪_j` (also the statement for "a single kernel with no adaptive
  depth").
* `encard_int_abs_add_le`: at most `2 ⌈C₂⌉ + 1` integers `m` satisfy `|m + t| ≤ C₂`.
* `corrected_partner_le`: **Lemma 8.5**, `λ_j' ≤ C₁ (2 ⌈C₂⌉ + 1) 𝔪_j`, using
  `sum_restrict_le_of_bounded_overlap` of `Basic/OccupiedCells.lean`.
-/

open MeasureTheory Set ProbabilityTheory Metric
open scoped ENNReal

namespace RationalBilliards

/-! ## Lemma 8.4: the depth at the partner -/

section Depth

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- `SubspaceNear A B g`: every vector of `A` is within relative distance `g` of `B`.  This is
implied by `gap(A, B) ≤ g` for the gap of the paper, "the norm of the difference of orthogonal
projections", and it is all that the proof of Lemma 8.4 uses. -/
def SubspaceNear (A B : Submodule ℝ E) (g : ℝ) : Prop :=
  ∀ a ∈ A, ∃ b ∈ B, ‖a - b‖ ≤ g * ‖a‖

lemma SubspaceNear.mono {A B : Submodule ℝ E} {g g' : ℝ} (h : SubspaceNear A B g)
    (hg : g ≤ g') : SubspaceNear A B g' := fun a ha => by
  obtain ⟨b, hb, hab⟩ := h a ha
  exact ⟨b, hb, hab.trans (mul_le_mul_of_nonneg_right hg (norm_nonneg a))⟩

lemma subspaceNear_bot (B : Submodule ℝ E) (g : ℝ) : SubspaceNear ⊥ B g := fun a ha => by
  rw [Submodule.mem_bot] at ha
  exact ⟨0, B.zero_mem, by simp [ha]⟩

/-! ### Distances to subspaces -/

private lemma infDist_le_norm_sub (A : Submodule ℝ E) (v : E) {a : E} (ha : a ∈ A) :
    infDist v (A : Set E) ≤ ‖v - a‖ := by
  rw [← dist_eq_norm]
  exact infDist_le_dist_of_mem ha

/-- an almost nearest point of a subspace, of norm at most `2 ‖v‖` -/
private lemma exists_near_bdd (A : Submodule ℝ E) (v : E) {ε : ℝ} (hε : 0 < ε) :
    ∃ a ∈ A, ‖v - a‖ < infDist v (A : Set E) + ε ∧ ‖v - a‖ ≤ ‖v‖ ∧ ‖a‖ ≤ 2 * ‖v‖ := by
  obtain ⟨a, ha, hav⟩ := (infDist_lt_iff (s := (A : Set E)) ⟨0, A.zero_mem⟩).1
    (lt_add_of_pos_right (infDist v (A : Set E)) hε)
  rw [dist_eq_norm] at hav
  by_cases h : ‖v - a‖ ≤ ‖v‖
  · refine ⟨a, ha, hav, h, ?_⟩
    calc ‖a‖ = ‖v - (v - a)‖ := by rw [sub_sub_cancel]
      _ ≤ ‖v‖ + ‖v - a‖ := norm_sub_le _ _
      _ ≤ 2 * ‖v‖ := by linarith
  · refine ⟨0, A.zero_mem, ?_, by simp, by simp⟩
    rw [sub_zero]
    exact (not_le.1 h).trans hav

private lemma infDist_add_le (A : Submodule ℝ E) (u w : E) :
    infDist (u + w) (A : Set E) ≤ infDist u (A : Set E) + infDist w (A : Set E) := by
  refine le_of_forall_pos_lt_add fun ε hε => ?_
  obtain ⟨a, ha, hau, -⟩ := exists_near_bdd A u (half_pos hε)
  obtain ⟨b, hb, hbw, -⟩ := exists_near_bdd A w (half_pos hε)
  calc infDist (u + w) (A : Set E) ≤ ‖u + w - (a + b)‖ := infDist_le_norm_sub A _ (A.add_mem ha hb)
    _ = ‖(u - a) + (w - b)‖ := by congr 1; abel
    _ ≤ ‖u - a‖ + ‖w - b‖ := norm_add_le _ _
    _ < infDist u (A : Set E) + infDist w (A : Set E) + ε := by linarith

private lemma infDist_neg (A : Submodule ℝ E) (w : E) :
    infDist (-w) (A : Set E) = infDist w (A : Set E) := by
  have key : ∀ w : E, infDist (-w) (A : Set E) ≤ infDist w (A : Set E) := fun w => by
    refine le_of_forall_pos_lt_add fun ε hε => ?_
    obtain ⟨a, ha, haw, -⟩ := exists_near_bdd A w hε
    calc infDist (-w) (A : Set E) ≤ ‖-w - -a‖ := infDist_le_norm_sub A _ (A.neg_mem ha)
      _ = ‖w - a‖ := by rw [← neg_sub', norm_neg]
      _ < infDist w (A : Set E) + ε := haw
  refine le_antisymm (key w) ?_
  have := key (-w)
  rwa [neg_neg] at this

/-- adding `w` changes the distance to a subspace by at most the distance of `w` to it -/
lemma abs_infDist_add_sub_le (A : Submodule ℝ E) (u w : E) :
    |infDist (u + w) (A : Set E) - infDist u (A : Set E)| ≤ infDist w (A : Set E) := by
  rw [abs_le]
  constructor
  · have := infDist_add_le A (u + w) (-w)
    rw [add_neg_cancel_right, infDist_neg] at this
    linarith
  · have := infDist_add_le A u w
    linarith

/-- **Perturbation of a subspace.**  If every vector of `A` is within relative distance `g` of
`A'`, then `dist(v, A') ≤ dist(v, A) + 2 g ‖v‖`: an almost nearest point `a` of `A` may be taken
with `‖a‖ ≤ 2 ‖v‖`, and is moved into `A'` at cost `g ‖a‖`.  (In the proof of Lemma 8.4: "The
denominator differs from one by `O(gap(G', G) + ‖H_*‖)`".) -/
theorem infDist_le_of_subspaceNear {A A' : Submodule ℝ E} {g : ℝ} (hg : 0 ≤ g)
    (h : SubspaceNear A A' g) (v : E) :
    infDist v (A' : Set E) ≤ infDist v (A : Set E) + 2 * g * ‖v‖ := by
  refine le_of_forall_pos_lt_add fun ε hε => ?_
  obtain ⟨a, ha, hav, -, han⟩ := exists_near_bdd A v hε
  obtain ⟨a', ha', haa'⟩ := h a ha
  calc infDist v (A' : Set E) ≤ ‖v - a'‖ := infDist_le_norm_sub A' v ha'
    _ = ‖(v - a) + (a - a')‖ := by congr 1; abel
    _ ≤ ‖v - a‖ + ‖a - a'‖ := norm_add_le _ _
    _ ≤ ‖v - a‖ + g * (2 * ‖v‖) :=
        add_le_add le_rfl (haa'.trans (mul_le_mul_of_nonneg_left han hg))
    _ < infDist v (A : Set E) + 2 * g * ‖v‖ + ε := by linarith

/-- **Perturbation of the sum of two subspaces under an angle bound** (one direction).  The
angle bound is `‖a‖ + ‖b‖ ≤ κ ‖a + b‖` for `a ∈ A`, `b ∈ B`. -/
theorem infDist_sup_le_of_subspaceNear {A B A' B' : Submodule ℝ E} {gA gB κ : ℝ}
    (hgA : 0 ≤ gA) (hgB : 0 ≤ gB) (hκ0 : 0 ≤ κ) (hA : SubspaceNear A A' gA)
    (hB : SubspaceNear B B' gB)
    (hangle : ∀ a ∈ A, ∀ b ∈ B, ‖a‖ + ‖b‖ ≤ κ * ‖a + b‖) (v : E) :
    infDist v ((A' ⊔ B' : Submodule ℝ E) : Set E) ≤
      infDist v ((A ⊔ B : Submodule ℝ E) : Set E) + 2 * κ * (gA + gB) * ‖v‖ := by
  refine le_of_forall_pos_lt_add fun ε hε => ?_
  obtain ⟨w, hw, hwv, -, hwn⟩ := exists_near_bdd (A ⊔ B) v hε
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hw
  obtain ⟨a', ha', haa'⟩ := hA a ha
  obtain ⟨b', hb', hbb'⟩ := hB b hb
  have hab := hangle a ha b hb
  have h1 : gA * ‖a‖ + gB * ‖b‖ ≤ (gA + gB) * (κ * ‖a + b‖) := by
    have h2 : gA * ‖a‖ + gB * ‖b‖ ≤ (gA + gB) * (‖a‖ + ‖b‖) := by
      nlinarith [norm_nonneg a, norm_nonneg b]
    exact h2.trans (mul_le_mul_of_nonneg_left hab (add_nonneg hgA hgB))
  have h3 : (gA + gB) * (κ * ‖a + b‖) ≤ 2 * κ * (gA + gB) * ‖v‖ := by
    have := mul_le_mul_of_nonneg_left hwn (mul_nonneg (add_nonneg hgA hgB) hκ0)
    nlinarith
  calc infDist v ((A' ⊔ B' : Submodule ℝ E) : Set E) ≤ ‖v - (a' + b')‖ :=
        infDist_le_norm_sub _ v (Submodule.add_mem_sup ha' hb')
    _ = ‖(v - (a + b)) + ((a - a') + (b - b'))‖ := by congr 1; abel
    _ ≤ ‖v - (a + b)‖ + (‖a - a'‖ + ‖b - b'‖) :=
        (norm_add_le _ _).trans (add_le_add le_rfl (norm_add_le _ _))
    _ ≤ ‖v - (a + b)‖ + (gA * ‖a‖ + gB * ‖b‖) := by gcongr
    _ < infDist v ((A ⊔ B : Submodule ℝ E) : Set E) + 2 * κ * (gA + gB) * ‖v‖ + ε := by
        linarith

/-- **The angle bound passes to nearby subspaces**: if `‖a‖ + ‖b‖ ≤ κ ‖a + b‖` on `A × B`
and `A'`, `B'` are within `gA`, `gB` of `A`, `B` with `(κ + 1)(gA + gB) ≤ 1/2`, then
`‖a'‖ + ‖b'‖ ≤ 2 κ ‖a' + b'‖` on `A' × B'`. -/
theorem angle_of_subspaceNear {A B A' B' : Submodule ℝ E} {gA gB κ : ℝ}
    (hgA : 0 ≤ gA) (hgB : 0 ≤ gB) (hκ0 : 0 ≤ κ) (hA : SubspaceNear A' A gA)
    (hB : SubspaceNear B' B gB) (hangle : ∀ a ∈ A, ∀ b ∈ B, ‖a‖ + ‖b‖ ≤ κ * ‖a + b‖)
    (hsmall : (κ + 1) * (gA + gB) ≤ 1 / 2) :
    ∀ a' ∈ A', ∀ b' ∈ B', ‖a'‖ + ‖b'‖ ≤ 2 * κ * ‖a' + b'‖ := by
  intro a' ha' b' hb'
  obtain ⟨a, ha, haa'⟩ := hA a' ha'
  obtain ⟨b, hb, hbb'⟩ := hB b' hb'
  have hab := hangle a ha b hb
  have h1 : ‖a'‖ ≤ ‖a‖ + ‖a' - a‖ := by
    calc ‖a'‖ = ‖a + (a' - a)‖ := by rw [add_sub_cancel]
      _ ≤ ‖a‖ + ‖a' - a‖ := norm_add_le _ _
  have h2 : ‖b'‖ ≤ ‖b‖ + ‖b' - b‖ := by
    calc ‖b'‖ = ‖b + (b' - b)‖ := by rw [add_sub_cancel]
      _ ≤ ‖b‖ + ‖b' - b‖ := norm_add_le _ _
  have h3 : ‖a + b‖ ≤ ‖a' + b'‖ + (‖a' - a‖ + ‖b' - b‖) := by
    calc ‖a + b‖ = ‖(a' + b') - ((a' - a) + (b' - b))‖ := by congr 1; abel
      _ ≤ ‖a' + b'‖ + ‖(a' - a) + (b' - b)‖ := norm_sub_le _ _
      _ ≤ ‖a' + b'‖ + (‖a' - a‖ + ‖b' - b‖) := add_le_add le_rfl (norm_add_le _ _)
  set s := ‖a'‖ + ‖b'‖ with hs
  have hs0 : 0 ≤ s := add_nonneg (norm_nonneg _) (norm_nonneg _)
  have h4 : ‖a' - a‖ + ‖b' - b‖ ≤ (gA + gB) * s := by
    nlinarith [norm_nonneg a', norm_nonneg b']
  have h5 : κ * ‖a + b‖ ≤ κ * (‖a' + b'‖ + (gA + gB) * s) :=
    mul_le_mul_of_nonneg_left (h3.trans (add_le_add le_rfl h4)) hκ0
  have h6 : (κ + 1) * (gA + gB) * s ≤ 1 / 2 * s := mul_le_mul_of_nonneg_right hsmall hs0
  nlinarith

/-- **Perturbation of the sum of two subspaces under an angle bound** (both directions).
Proof of Lemma 8.4: "The angle bound controls the perturbation of the sum of the two subspaces in
the numerator." -/
theorem abs_infDist_sup_sub_le {A B A' B' : Submodule ℝ E} {gA gB κ : ℝ}
    (hgA : 0 ≤ gA) (hgB : 0 ≤ gB) (hκ0 : 0 ≤ κ)
    (hA : SubspaceNear A A' gA) (hA' : SubspaceNear A' A gA)
    (hB : SubspaceNear B B' gB) (hB' : SubspaceNear B' B gB)
    (hangle : ∀ a ∈ A, ∀ b ∈ B, ‖a‖ + ‖b‖ ≤ κ * ‖a + b‖)
    (hsmall : (κ + 1) * (gA + gB) ≤ 1 / 2) (v : E) :
    |infDist v ((A' ⊔ B' : Submodule ℝ E) : Set E) - infDist v ((A ⊔ B : Submodule ℝ E) : Set E)|
      ≤ 4 * κ * (gA + gB) * ‖v‖ := by
  have h1 := infDist_sup_le_of_subspaceNear hgA hgB hκ0 hA hB hangle v
  have h2 := infDist_sup_le_of_subspaceNear hgA hgB (mul_nonneg zero_le_two hκ0) hA' hB'
    (angle_of_subspaceNear hgA hgB hκ0 hA' hB' hangle hsmall) v
  have h3 : 0 ≤ κ * (gA + gB) * ‖v‖ :=
    mul_nonneg (mul_nonneg hκ0 (add_nonneg hgA hgB)) (norm_nonneg v)
  rw [abs_le]
  constructor <;> nlinarith

/-- **Lemma 8.4 (depth comparison), abstract form.**

Paper: "On the retained sources,
`|b_j'/b_j - 1| ≪ gap(G', G) + ‖H_*‖ + γ + cσ + gap(L', L)`, with zero for the terms involving the
zero plane when `k = 1`."

Roles: `E₀` is the absolute space at the earlier end and `E` at the terminal end, `T = Ta`,
`H = H_*`, `q = q_j`, `G`, `G'` the earlier planes, `GY = G_Y`, `GY' = Ta G'`, `LL = 𝖫 = ℝ π Y₂`,
`LL' = 𝖫'`, `b = b_j`, `b' = b_j'`.

Hypotheses:
* `hq`, `hb` (D): "We have `dist(q_j, G) = dist(p, G_Y + 𝖫) = 1`" with `p = Ta q_j / b_j`; this is
  the definition (5.4) (`eq:bj`) of `b_j` with the flat Euclidean quotient norms of
  Section 5.5, since `q_j ∈ v_j + G_j` for a unit quotient frame `v_j`.
* `hb'` (D): "The exact ratio is
  `b_j'/b_j = dist(p + e, Ta G' + 𝖫') / dist((I + H_*) q_j, G')`", i.e. the same definition of
  `b_j'` for the partner, evaluated on the representative `(I + H_*) q_j` of the line `F'/G'`,
  `F' = (I + H_*) F`.  (Here `T (q + H q) = b (p + e)`.)
* `hCq` (Corollary 5.9): "`‖p‖ + ‖q_j‖` is bounded on retained sources"; `hCp`: the same for
  `p + e`, where "`e = Ta H_* q_j / b_j` has norm `O(c)`".
* `hε` (G): `e` has "distance `O(cσ)` to `𝖫`.  Indeed, its input first-row component contracts by
  `d`, the second-row component maps into `𝖫`, and the remaining component uses the balanced
  operator bound."
* `hG`, `hG'`, `hL`, `hL'`: the gaps `gap(G', G) ≤ g₀`, `gap(𝖫', 𝖫) ≤ gL` of the statement.
* `hGY`, `hGY'`: "`gap(Ta G', G_Y) ≪ γ`", proved in `subspaceNear_map_of_graph`.
* `hangle` (G): "When `G_Y ≠ 0` its angle with `𝖫` is bounded away from zero, by the bounded
  terminal tautological frame."
* `hsmall₁`, `hsmall₂`: the smallness of the patches ("Take the initial `G` patches small relative
  to the fixed bound on `‖q_j‖`"; "a fixed small common row patch").

For `k = 1` take `G = G' = ⊥`, `GY = GY' = ⊥`, `g₀ = γ₁ = 0` (`subspaceNear_bot`).

The proof is that of the paper: the numerator differs from `b` by at most
`(ε + 4 κ C_p (γ₁ + gL)) b`, "the denominator differs from one by `O(gap(G', G) + ‖H_*‖)` and
stays bounded below". -/
theorem depth_ratio_sub_one_le {E₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀]
    (T : E₀ →ₗ[ℝ] E) (H : E₀ →L[ℝ] E₀) (G G' : Submodule ℝ E₀) (GY GY' LL LL' : Submodule ℝ E)
    (q : E₀) {b b' : ℝ} (hbpos : 0 < b)
    (hq : infDist q (G : Set E₀) = 1)
    (hb : infDist (T q) ((GY ⊔ LL : Submodule ℝ E) : Set E) = b)
    (hb' : infDist (T (q + H q)) ((GY' ⊔ LL' : Submodule ℝ E) : Set E) =
      b' * infDist (q + H q) (G' : Set E₀))
    {Cq Cp g₀ γ₁ gL ε κ : ℝ} (hg₀ : 0 ≤ g₀) (hγ₁ : 0 ≤ γ₁) (hgL : 0 ≤ gL) (hκ0 : 0 ≤ κ)
    (hCq : ‖q‖ ≤ Cq) (hCp : ‖T (q + H q)‖ ≤ Cp * b)
    (hε : infDist (T (H q)) (LL : Set E) ≤ ε * b)
    (hG : SubspaceNear G G' g₀) (hG' : SubspaceNear G' G g₀)
    (hGY : SubspaceNear GY GY' γ₁) (hGY' : SubspaceNear GY' GY γ₁)
    (hL : SubspaceNear LL LL' gL) (hL' : SubspaceNear LL' LL gL)
    (hangle : ∀ u ∈ GY, ∀ l ∈ LL, ‖u‖ + ‖l‖ ≤ κ * ‖u + l‖)
    (hsmall₁ : (κ + 1) * (γ₁ + gL) ≤ 1 / 2) (hsmall₂ : Cq * (‖H‖ + 2 * g₀) ≤ 1 / 2) :
    |b' / b - 1| ≤ 2 * (Cq * (2 * g₀ + ‖H‖) + ε + 4 * κ * Cp * (γ₁ + gL)) := by
  have hq0 : 0 ≤ ‖q‖ := norm_nonneg q
  have hCq0 : 0 ≤ Cq := hq0.trans hCq
  have hH0 : 0 ≤ ‖H‖ := norm_nonneg H
  -- the denominator
  set D' := infDist (q + H q) (G' : Set E₀) with hD'
  have hHq : ‖H q‖ ≤ ‖H‖ * Cq :=
    (H.le_opNorm q).trans (mul_le_mul_of_nonneg_left hCq hH0)
  have hd1 : |D' - infDist q (G' : Set E₀)| ≤ ‖H‖ * Cq :=
    (abs_infDist_add_sub_le G' q (H q)).trans
      (((infDist_le_norm_sub G' (H q) G'.zero_mem).trans (by rw [sub_zero])).trans hHq)
  have hd2 : infDist q (G' : Set E₀) ≤ 1 + 2 * g₀ * Cq := by
    have := infDist_le_of_subspaceNear hg₀ hG q
    rw [hq] at this
    exact this.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hCq (by positivity)))
  have hd3 : 1 ≤ infDist q (G' : Set E₀) + 2 * g₀ * Cq := by
    have := infDist_le_of_subspaceNear hg₀ hG' q
    rw [hq] at this
    exact this.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hCq (by positivity)))
  have hD : |D' - 1| ≤ Cq * (2 * g₀ + ‖H‖) := by
    obtain ⟨h1, h2⟩ := abs_le.1 hd1
    rw [abs_le]
    constructor <;> nlinarith
  have hDpos : 1 / 2 ≤ D' := by
    obtain ⟨h1, -⟩ := abs_le.1 hD
    nlinarith
  -- the numerator
  set N' := infDist (T (q + H q)) ((GY' ⊔ LL' : Submodule ℝ E) : Set E) with hN'
  have hn1 : |infDist (T (q + H q)) ((GY ⊔ LL : Submodule ℝ E) : Set E) - b| ≤ ε * b := by
    have h1 := abs_infDist_add_sub_le (GY ⊔ LL) (T q) (T (H q))
    rw [hb, ← map_add] at h1
    refine h1.trans (le_trans ?_ hε)
    exact infDist_le_infDist_of_subset (SetLike.coe_subset_coe.2 le_sup_right) ⟨0, LL.zero_mem⟩
  have hn2 : |N' - infDist (T (q + H q)) ((GY ⊔ LL : Submodule ℝ E) : Set E)| ≤
      4 * κ * (γ₁ + gL) * (Cp * b) :=
    (abs_infDist_sup_sub_le hγ₁ hgL hκ0 hGY hGY' hL hL' hangle hsmall₁ _).trans
      (mul_le_mul_of_nonneg_left hCp (by positivity))
  have hN : |N' - b| ≤ (ε + 4 * κ * Cp * (γ₁ + gL)) * b := by
    obtain ⟨h1, h2⟩ := abs_le.1 hn1
    obtain ⟨h3, h4⟩ := abs_le.1 hn2
    rw [abs_le]
    constructor <;> nlinarith
  -- the ratio
  have hratio : b' / b - 1 = (N' - b - b * (D' - 1)) / (b * D') := by
    have hD0 : D' ≠ 0 := by linarith
    rw [hb']
    field_simp
    ring
  have hbD : 0 < b * D' := mul_pos hbpos (by linarith)
  rw [hratio, abs_div, abs_of_pos hbD, div_le_iff₀ hbD]
  have h1 : |N' - b - b * (D' - 1)| ≤ |N' - b| + b * |D' - 1| := by
    calc |N' - b - b * (D' - 1)| ≤ |N' - b| + |b * (D' - 1)| := abs_sub _ _
      _ = |N' - b| + b * |D' - 1| := by rw [abs_mul, abs_of_pos hbpos]
  have h2 : b * |D' - 1| ≤ b * (Cq * (2 * g₀ + ‖H‖)) := mul_le_mul_of_nonneg_left hD hbpos.le
  have hpos : 0 ≤ Cq * (2 * g₀ + ‖H‖) + ε + 4 * κ * Cp * (γ₁ + gL) := by
    have ha := (abs_nonneg _).trans hN
    have hb0 := (abs_nonneg _).trans hD
    nlinarith
  have h3 : (Cq * (2 * g₀ + ‖H‖) + ε + 4 * κ * Cp * (γ₁ + gL)) * b ≤
      2 * (Cq * (2 * g₀ + ‖H‖) + ε + 4 * κ * Cp * (γ₁ + gL)) * (b * D') := by
    have := mul_le_mul_of_nonneg_left hDpos (mul_nonneg hpos hbpos.le)
    nlinarith
  nlinarith

/-- **The step `gap(Ta G', G_Y) ≪ γ` of the proof of Lemma 8.4.**

Hypotheses:
* `hG'` (G): "`(I + H_*)⁻¹ G'` consists of the vectors `g + ℓ(g) q_j` for `g ∈ G`, with `ℓ` a
  bounded linear functional, by uniform transversality" (`lam` is this functional).
* `hγ` (D): "`‖g‖ ≤ γ ‖u‖ / b_j`" for `u = Ta g`, where `γ = b_j ‖Ta⁻¹|_{G_Y}‖`.
* `hη`: `η` bounds `γ (‖Ta‖ ‖H_*‖ / b_j + ‖ℓ‖ ‖p + e‖)`; with "`‖Ta‖ ≪ d⁻¹`", `‖H_*‖ ≪ c d b_j`
  and the bounds on `p`, `e` this is `≪ γ`.

Conclusion: "For `u = Ta g` the corresponding vector of `Ta G'` is
`u + Ta H_* g + ℓ(g)(Ta q_j + Ta H_* q_j)`.  The added terms are `O(γ ‖u‖)`", hence every vector
of `G_Y = Ta G` is within `η` of `Ta G'`, and conversely within `η / (1 - η)`. -/
theorem subspaceNear_map_of_graph {E₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀]
    (T : E₀ →L[ℝ] E) (H : E₀ →L[ℝ] E₀) (lam : E₀ →L[ℝ] ℝ) (q : E₀) (G G' : Submodule ℝ E₀)
    (hG' : ∀ x, x ∈ G' ↔ ∃ g ∈ G, x = (g + lam g • q) + H (g + lam g • q))
    {b γ η : ℝ} (hb : 0 < b) (hγ : ∀ g ∈ G, b * ‖g‖ ≤ γ * ‖T g‖)
    (hη : γ * (‖T‖ * ‖H‖ + ‖lam‖ * ‖T (q + H q)‖) / b ≤ η) :
    SubspaceNear (G.map (T : E₀ →ₗ[ℝ] E)) (G'.map (T : E₀ →ₗ[ℝ] E)) η ∧
      (η < 1 → SubspaceNear (G'.map (T : E₀ →ₗ[ℝ] E)) (G.map (T : E₀ →ₗ[ℝ] E)) (η / (1 - η))) := by
  -- the basic estimate for corresponding vectors
  have key : ∀ g ∈ G, ‖T ((g + lam g • q) + H (g + lam g • q)) - T g‖ ≤ η * ‖T g‖ := by
    intro g hg
    have h1 : T ((g + lam g • q) + H (g + lam g • q)) - T g =
        T (H g) + lam g • T (q + H q) := by
      simp only [map_add, map_smul, smul_add]
      abel
    have h2 : ‖T (H g)‖ ≤ ‖T‖ * ‖H‖ * ‖g‖ := by
      calc ‖T (H g)‖ ≤ ‖T‖ * ‖H g‖ := T.le_opNorm _
        _ ≤ ‖T‖ * (‖H‖ * ‖g‖) := mul_le_mul_of_nonneg_left (H.le_opNorm g) (norm_nonneg T)
        _ = ‖T‖ * ‖H‖ * ‖g‖ := by ring
    have h3 : ‖lam g • T (q + H q)‖ ≤ ‖lam‖ * ‖T (q + H q)‖ * ‖g‖ := by
      rw [norm_smul, Real.norm_eq_abs]
      calc |lam g| * ‖T (q + H q)‖ ≤ ‖lam‖ * ‖g‖ * ‖T (q + H q)‖ :=
            mul_le_mul_of_nonneg_right (lam.le_opNorm g) (norm_nonneg _)
        _ = ‖lam‖ * ‖T (q + H q)‖ * ‖g‖ := by ring
    set c := ‖T‖ * ‖H‖ + ‖lam‖ * ‖T (q + H q)‖ with hc
    have hc0 : 0 ≤ c := by positivity
    have h4 : ‖g‖ ≤ γ * ‖T g‖ / b := by
      rw [le_div_iff₀ hb, mul_comm]
      exact hγ g hg
    calc ‖T ((g + lam g • q) + H (g + lam g • q)) - T g‖
        ≤ ‖T (H g)‖ + ‖lam g • T (q + H q)‖ := by rw [h1]; exact norm_add_le _ _
      _ ≤ c * ‖g‖ := by rw [hc, add_mul]; exact add_le_add h2 h3
      _ ≤ c * (γ * ‖T g‖ / b) := mul_le_mul_of_nonneg_left h4 hc0
      _ = γ * c / b * ‖T g‖ := by ring
      _ ≤ η * ‖T g‖ := mul_le_mul_of_nonneg_right hη (norm_nonneg _)
  constructor
  · rintro u ⟨g, hg, rfl⟩
    refine ⟨T ((g + lam g • q) + H (g + lam g • q)),
      Submodule.mem_map_of_mem ((hG' _).2 ⟨g, hg, rfl⟩), ?_⟩
    rw [← norm_neg, neg_sub]
    exact key g hg
  · intro hη1
    rintro u' ⟨x, hx, rfl⟩
    obtain ⟨g, hg, rfl⟩ := (hG' x).1 hx
    refine ⟨T g, Submodule.mem_map_of_mem hg, ?_⟩
    have hk := key g hg
    set u' := T ((g + lam g • q) + H (g + lam g • q)) with hu'
    have h1 : ‖T g‖ ≤ ‖u'‖ + η * ‖T g‖ := by
      calc ‖T g‖ = ‖u' - (u' - T g)‖ := by rw [sub_sub_cancel]
        _ ≤ ‖u'‖ + ‖u' - T g‖ := norm_sub_le _ _
        _ ≤ ‖u'‖ + η * ‖T g‖ := add_le_add le_rfl hk
    have h1η : 0 < 1 - η := by linarith
    have h2 : ‖T g‖ ≤ ‖u'‖ / (1 - η) := by
      rw [le_div_iff₀ h1η]
      linarith
    have hη0 : 0 ≤ η ∨ ‖T g‖ = 0 := by
      by_cases h0 : ‖T g‖ = 0
      · exact Or.inr h0
      · left
        have hpos : 0 < ‖T g‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
        by_contra hneg
        have := mul_neg_of_neg_of_pos (not_le.1 hneg) hpos
        linarith [norm_nonneg (u' - T g)]
    change ‖u' - T g‖ ≤ η / (1 - η) * ‖u'‖
    rcases hη0 with hη0 | h0
    · calc ‖u' - T g‖ ≤ η * ‖T g‖ := hk
        _ ≤ η * (‖u'‖ / (1 - η)) := mul_le_mul_of_nonneg_left h2 hη0
        _ = η / (1 - η) * ‖u'‖ := by ring
    · have h3 : ‖u' - T g‖ ≤ 0 := by rw [h0, mul_zero] at hk; exact hk
      have h4 : u' = T g := sub_eq_zero.1 (norm_le_zero_iff.1 h3)
      rw [h4, sub_self, norm_zero, h0, mul_zero]

/-- "In particular `b_j' ≍ b_j`": if `|b'/b - 1| ≤ 1/2` then `|log (b'/b)| ≤ log 2`.  This is
the form in which Lemma 8.4 enters the constant `C₂ = 2 + log 2` of Lemma 8.5. -/
theorem abs_log_le_of_abs_sub_one_le {r : ℝ} (h : |r - 1| ≤ 1 / 2) : |Real.log r| ≤ Real.log 2 := by
  obtain ⟨h1, h2⟩ := abs_le.1 h
  have hr : 0 < r := by linarith
  rw [abs_le]
  constructor
  · rw [← Real.log_inv]
    exact Real.log_le_log (by norm_num) (by linarith)
  · exact Real.log_le_log hr (by linarith)

end Depth

/-! ## Lemma 8.5: domination of the corrected partner -/

section Domination

variable {𝒜 X : Type*} [MeasurableSpace 𝒜] [MeasurableSpace X]

/-- **The matching kernel preserves the label measure.**  Paper (the joint measure at one
visit): "With `σ_m = (ψ_m)_* L_j`, choose conditional probability measures `κ_{m,v}` and put
`K_m(a, ·) = κ_{m, ψ_m(a)}` … In particular both marginals equal `L_j`."

`hdis` (D) is the disintegration `L_j = ∫ κ_{m,v} dσ_m(v)`.  The second marginal of
`L_j(da) K_m(a, da')` is `L.bind K_m`; it equals `L_j` by the change of variables `v = ψ_m(a)`. -/
theorem bind_comap_eq_of_disintegration {𝒱 : Type*} [MeasurableSpace 𝒱] (L : Measure 𝒜)
    (ψ : 𝒜 → 𝒱) (hψ : Measurable ψ) (κ : Kernel 𝒱 𝒜) (hdis : (L.map ψ).bind κ = L) :
    L.bind (κ.comap ψ hψ) = L := by
  refine Measure.ext fun E hE => ?_
  rw [Measure.bind_apply hE (Kernel.measurable _).aemeasurable]
  conv_rhs => rw [← hdis]
  rw [Measure.bind_apply hE κ.measurable.aemeasurable,
    lintegral_map (κ.measurable_coe hE) hψ]
  rfl

/-- **The sum over the transport matrices.**  Paper (proof of Lemma 8.5): "The change of
variables at fixed `a, a', m` gives a density relative to `ℓ_{a'}` bounded by
`C₁ ∑_T 1_{Φ_T(𝖣_{m,T}(a,a'))}(x')`, which is at most `C₁`."

Here `μ = ℓ_a`, `μ' = ℓ_{a'}`, `ι` is the countable set of transport matrices, `Dom T` the
retained source domain on the branch `T` and `Φ T` the projective section map of that branch.
* `[Countable ι]` (G): "the time-`j` map with target in the terminal chart has a countable Borel
  partition by the transport matrix".
* `hIm`, `hmaps`, `hdisj` (G): `Im T` is a measurable set containing `Φ_T(𝖣_{m,T})`; "The images
  of the retained domains for distinct `T` are disjoint" (the interpolation argument), "The branch
  images can be tested by the explicit inverse on its domain, so their indicators are jointly
  measurable".
* `hJac`: the bound of the section Jacobian on one branch, proved in
  `Sec08_Matching/LinearCorrection.lean`. -/
theorem measure_iUnion_inter_preimage_le {X' ι : Type*} [MeasurableSpace X'] [Countable ι]
    (μ : Measure X) (μ' : Measure X') (C₁ : ℝ≥0∞)
    (Dom : ι → Set X) (Φ : ι → X → X') (Im : ι → Set X') (hIm : ∀ T, MeasurableSet (Im T))
    (hdisj : Pairwise (Function.onFun Disjoint Im))
    (hmaps : ∀ T, MapsTo (Φ T) (Dom T) (Im T))
    (hJac : ∀ T (E : Set X'), MeasurableSet E → μ (Dom T ∩ Φ T ⁻¹' E) ≤ C₁ * μ' E)
    (E : Set X') (hE : MeasurableSet E) :
    μ (⋃ T, Dom T ∩ Φ T ⁻¹' E) ≤ C₁ * μ' E := by
  have hsub : ∀ T, Dom T ∩ Φ T ⁻¹' E ⊆ Dom T ∩ Φ T ⁻¹' (E ∩ Im T) :=
    fun T x hx => ⟨hx.1, hx.2, hmaps T hx.1⟩
  calc μ (⋃ T, Dom T ∩ Φ T ⁻¹' E)
      ≤ ∑' T, μ (Dom T ∩ Φ T ⁻¹' E) := measure_iUnion_le _
    _ ≤ ∑' T, C₁ * μ' (E ∩ Im T) :=
        tsum_le_tsum fun T =>
          (measure_mono (hsub T)).trans (hJac T _ (hE.inter (hIm T)))
    _ = C₁ * ∑' T, μ' (E ∩ Im T) := ENNReal.tsum_mul_left
    _ = C₁ * μ' (⋃ T, E ∩ Im T) := by
        rw [measure_iUnion (fun i j hij => (hdisj hij).mono inter_subset_right inter_subset_right)
          fun T => hE.inter (hIm T)]
    _ ≤ C₁ * μ' E := by
        gcongr
        exact iUnion_subset fun T => inter_subset_left

/-- **The first bound in the proof of Lemma 8.5** (one prescribed integer; this is also the
lemma for "a single kernel with no adaptive depth", where "the factor in parentheses is
unnecessary").

Roles: `L = L_j`, `ℓ a = ℓ_a`, `L ⊗ₘ ℓ = 𝔪_j`, `K = K_m`; a point of `(𝒜 × X) × 𝒜` is
`((a, x), a')`, and `Φ ((a, x), a') = x'` is the corrected partner.  The measure
`((L ⊗ₘ ℓ) ⊗ₘ K.prodMkRight X).withDensity u` is one term of the experiment (8.1),
`1_{H_j}(ω) u(ω) 1_{m_j(ω) = m} 𝔪_j(dω) K_m(a, da')`, after the further restrictions.

Hypotheses:
* `hK`: the second marginal of `L_j(da) K_m(a, da')` is `L_j`
  (`bind_comap_eq_of_disintegration`).
* `hu` (D): the density of the retained part of the experiment is at most one and vanishes
  outside the retained set `Ret` (hit, chosen depth `m`, "the compact, margin and operator bounds
  used for the correction"): "Further restrictions of the joint measure have density at most
  one."
* `hΦ`, `hRet` (G): Borel versions of the partner map and of the retained domain.
* `hslice`: for almost every pair of labels, the image of `ℓ_a` restricted to the retained
  slice has density at most `C₁` relative to `ℓ_{a'}` — the conclusion of
  `measure_iUnion_inter_preimage_le`.

Conclusion: the law of `(a', x')` is at most `C₁ 𝔪_j`.  The proof exchanges the integrations in
`x` and `a'` (the kernel `K_m` depends on `a` only), applies the slice bound, and uses "the second
marginal of `L_j K_m`". -/
theorem partner_map_le_of_slice (L : Measure 𝒜) [SFinite L] (ℓ : Kernel 𝒜 X)
    [IsSFiniteKernel ℓ] (K : Kernel 𝒜 𝒜) [IsSFiniteKernel K] (hK : L.bind K = L)
    (Ret : Set ((𝒜 × X) × 𝒜)) (hRet : MeasurableSet Ret)
    (Φ : (𝒜 × X) × 𝒜 → X) (hΦ : Measurable Φ)
    (u : (𝒜 × X) × 𝒜 → ℝ≥0∞) (hu : ∀ p, u p ≤ Ret.indicator 1 p) (C₁ : ℝ≥0∞)
    (hslice : ∀ᵐ p ∂(L ⊗ₘ K), ∀ E : Set X, MeasurableSet E →
      ℓ p.1 {x | ((p.1, x), p.2) ∈ Ret ∧ Φ ((p.1, x), p.2) ∈ E} ≤ C₁ * ℓ p.2 E) :
    (((L ⊗ₘ ℓ) ⊗ₘ (K.prodMkRight X)).withDensity u).map (fun p => (p.2, Φ p)) ≤
      C₁ • (L ⊗ₘ ℓ) := by
  have hpart : Measurable fun p : (𝒜 × X) × 𝒜 => (p.2, Φ p) := measurable_snd.prodMk hΦ
  refine Measure.le_iff.2 fun E hE => ?_
  set S : Set ((𝒜 × X) × 𝒜) := Ret ∩ (fun p => (p.2, Φ p)) ⁻¹' E with hSdef
  have hS : MeasurableSet S := hRet.inter (hpart hE)
  -- the slice function of the pair of labels
  set F : 𝒜 × 𝒜 → ℝ≥0∞ := fun p => ℓ p.1 {x | ((p.1, x), p.2) ∈ S} with hFdef
  have hF : Measurable F := by
    have hS' : MeasurableSet {r : (𝒜 × 𝒜) × X | ((r.1.1, r.2), r.1.2) ∈ S} :=
      ((measurable_fst.fst.prodMk measurable_snd).prodMk measurable_fst.snd) hS
    exact Kernel.measurable_kernel_prodMk_left (κ := ℓ.prodMkRight 𝒜) hS'
  set g : 𝒜 → ℝ≥0∞ := fun a' => ℓ a' (Prod.mk a' ⁻¹' E) with hgdef
  have hg : Measurable g := Kernel.measurable_kernel_prodMk_left hE
  -- step 1: the mass of the retained part of the experiment
  have h1 : ((L ⊗ₘ ℓ) ⊗ₘ (K.prodMkRight X)).withDensity u ((fun p => (p.2, Φ p)) ⁻¹' E) ≤
      ((L ⊗ₘ ℓ) ⊗ₘ (K.prodMkRight X)) S := by
    rw [withDensity_apply _ (hpart hE)]
    calc ∫⁻ p in (fun p => (p.2, Φ p)) ⁻¹' E, u p ∂((L ⊗ₘ ℓ) ⊗ₘ (K.prodMkRight X))
        ≤ ∫⁻ p in (fun p => (p.2, Φ p)) ⁻¹' E, Ret.indicator 1 p
            ∂((L ⊗ₘ ℓ) ⊗ₘ (K.prodMkRight X)) := lintegral_mono fun p => hu p
      _ = ((L ⊗ₘ ℓ) ⊗ₘ (K.prodMkRight X)) S := by
          rw [lintegral_indicator hRet]
          simp only [Pi.one_apply]
          rw [setLIntegral_one, Measure.restrict_apply hRet]
  -- step 2: exchange of the order of integration
  have h2 : ((L ⊗ₘ ℓ) ⊗ₘ (K.prodMkRight X)) S = ∫⁻ p, F p ∂(L ⊗ₘ K) := by
    rw [Measure.compProd_apply hS, Measure.lintegral_compProd
      (Kernel.measurable_kernel_prodMk_left hS), Measure.lintegral_compProd hF]
    refine lintegral_congr fun a => ?_
    have hSa : MeasurableSet {r : X × 𝒜 | ((a, r.1), r.2) ∈ S} :=
      ((measurable_const.prodMk measurable_fst).prodMk measurable_snd) hS
    calc ∫⁻ x, (K.prodMkRight X) (a, x) (Prod.mk (a, x) ⁻¹' S) ∂(ℓ a)
        = ((ℓ a).prod (K a)) {r : X × 𝒜 | ((a, r.1), r.2) ∈ S} := by
          rw [Measure.prod_apply hSa]
          rfl
      _ = ∫⁻ a', F (a, a') ∂(K a) := by
          rw [Measure.prod_apply_symm hSa]
          rfl
  -- step 3: the slice bound and the second marginal
  have h3 : ∫⁻ p, F p ∂(L ⊗ₘ K) ≤ C₁ * (L ⊗ₘ ℓ) E := by
    calc ∫⁻ p, F p ∂(L ⊗ₘ K) ≤ ∫⁻ p, C₁ * g p.2 ∂(L ⊗ₘ K) := by
          refine lintegral_mono_ae ?_
          filter_upwards [hslice] with p hp
          exact hp _ (measurable_prodMk_left hE)
      _ = C₁ * ∫⁻ p, g p.2 ∂(L ⊗ₘ K) := lintegral_const_mul _ (hg.comp measurable_snd)
      _ = C₁ * ∫⁻ a', g a' ∂((L ⊗ₘ K).snd) := by
          rw [Measure.snd, lintegral_map hg measurable_snd]
      _ = C₁ * (L ⊗ₘ ℓ) E := by
          rw [Measure.snd_compProd, hK, Measure.compProd_apply hE]
  calc (((L ⊗ₘ ℓ) ⊗ₘ (K.prodMkRight X)).withDensity u).map (fun p => (p.2, Φ p)) E
      = ((L ⊗ₘ ℓ) ⊗ₘ (K.prodMkRight X)).withDensity u ((fun p => (p.2, Φ p)) ⁻¹' E) :=
        Measure.map_apply hpart hE
    _ ≤ C₁ * (L ⊗ₘ ℓ) E := h1.trans (h2.le.trans h3)
    _ = (C₁ • (L ⊗ₘ ℓ)) E := by rw [smul_apply, smul_eq_mul]

/-- the number of integers `m` with `|m + t| ≤ C₂` is at most `2 ⌈C₂⌉ + 1` -/
theorem encard_int_abs_add_le (t C₂ : ℝ) :
    {m : ℤ | |(m : ℝ) + t| ≤ C₂}.encard ≤ ((2 * ⌈C₂⌉₊ + 1 : ℕ) : ℕ∞) := by
  set c : ℕ := ⌈C₂⌉₊ with hc
  have hC : C₂ ≤ c := Nat.le_ceil C₂
  have hsub : {m : ℤ | |(m : ℝ) + t| ≤ C₂} ⊆
      ((Finset.Icc (⌈-t⌉ - c) (⌈-t⌉ + c) : Finset ℤ) : Set ℤ) := by
    intro m hm
    have hm' : |(m : ℝ) + t| ≤ C₂ := hm
    obtain ⟨h1, h2⟩ := abs_le.1 (hm'.trans hC)
    rw [Finset.coe_Icc, mem_Icc]
    constructor
    · have : ⌈-t⌉ ≤ m + c := by
        apply Int.ceil_le.2
        push_cast
        linarith
      linarith
    · have h3 : (m : ℝ) ≤ ((⌈-t⌉ + c : ℤ) : ℝ) := by
        push_cast
        have := Int.le_ceil (-t)
        linarith
      exact_mod_cast h3
  calc {m : ℤ | |(m : ℝ) + t| ≤ C₂}.encard
      ≤ ((Finset.Icc (⌈-t⌉ - c) (⌈-t⌉ + c) : Finset ℤ) : Set ℤ).encard := encard_mono hsub
    _ = ((2 * c + 1 : ℕ) : ℕ∞) := by
        rw [encard_coe_eq_coe_finsetCard, Int.card_Icc]
        congr 1
        omega

/-- a measure dominated by `C • μ` and carried by `G` up to a `μ`-null set is dominated by
`C • μ.restrict G` -/
theorem le_smul_restrict_of_null {Y : Type*} [MeasurableSpace Y] {ν μ : Measure Y} {C : ℝ≥0∞}
    (hle : ν ≤ C • μ) {G N : Set Y} (hμN : μ N = 0) (hν : ν (Gᶜ ∩ Nᶜ) = 0) :
    ν ≤ C • μ.restrict G := by
  refine Measure.le_iff.2 fun E hE => ?_
  have hsub : E ⊆ (E ∩ G) ∪ (N ∪ Gᶜ ∩ Nᶜ) := by
    intro x hx
    by_cases hxG : x ∈ G
    · exact Or.inl ⟨hx, hxG⟩
    · by_cases hxN : x ∈ N
      · exact Or.inr (Or.inl hxN)
      · exact Or.inr (Or.inr ⟨hxG, hxN⟩)
  have hνN : ν N = 0 := by
    have := Measure.le_iff'.1 hle N
    rw [smul_apply, hμN, smul_zero] at this
    exact le_antisymm this zero_le
  calc ν E ≤ ν (E ∩ G) + (ν N + ν (Gᶜ ∩ Nᶜ)) :=
        (measure_mono hsub).trans
          ((measure_union_le _ _).trans (add_le_add le_rfl (measure_union_le _ _)))
    _ = ν (E ∩ G) := by rw [hνN, hν, add_zero, add_zero]
    _ ≤ (C • μ) (E ∩ G) := Measure.le_iff'.1 hle _
    _ = (C • μ.restrict G) E := by
        rw [smul_apply, smul_apply, Measure.restrict_apply hE]

/-- **Lemma 8.5 (domination of the corrected partner), abstract form.**

Paper: "In the experiment (8.1) impose the compact, margin and operator bounds used for the
correction above.  Let `λ_j'` be the image under `(a, x, a') ↦ (a', x')`.  Then
`λ_j' ≤ C₁ (2 ⌈C₂⌉ + 1) 𝔪_j`.  Here `C₁` bounds the inverse section Jacobian times the ratio of
the two normalizing volumes, and `C₂` bounds `|m + log(d b_j')|` on the good pairs."

The experiment is the sum over `m ∈ ℤ` of the measures of `partner_map_le_of_slice` (with
`Ret m`, `u m`, `K m`), see there for `hK`, `hRet`, `hΦ`, `hu`, `hslice`.  Further:
* `W ω = W_j(ω) = -log(d b_j)` at the source and `hW` (the matching rule (8.2)): on the pairs
  retained at the integer `m` one has `m_j = m` and "`0 ≤ W_j - m < 2`".
* `β (a', x') = log(d b_j'(a', x'))` (G): "Here `b_j'` is computed on the actual partner orbit in
  the fixed frames … It is independent of the source once the partner is specified."
* `N`, `hN`: an `𝔪_j`-null set of partners outside which the genuine flags are defined: "This
  first bound suffices to pull back any exceptional partner set of zero section volume."
* `hdepth` (Lemma 8.4): `|log(b_j'/b_j)| ≤ C₂ - 2` on the good pairs, so that
  "`|m + log(d b_j')| ≤ 2 + |log(b_j'/b_j)| ≤ C₂`".

Proof, as in the paper: with `g_m = 1_{|m + log(d b_j')| ≤ C₂}` "the density bound is now
`C₁ g_m`" (`partner_map_le_of_slice` and `le_smul_restrict_of_null`), and every partner lies in at
most `2 ⌈C₂⌉ + 1` of the windows (`encard_int_abs_add_le`,
`sum_restrict_le_of_bounded_overlap`). -/
theorem corrected_partner_le (L : Measure 𝒜) [SFinite L] (ℓ : Kernel 𝒜 X) [IsSFiniteKernel ℓ]
    (K : ℤ → Kernel 𝒜 𝒜) [∀ m, IsSFiniteKernel (K m)] (hK : ∀ m, L.bind (K m) = L)
    (Ret : ℤ → Set ((𝒜 × X) × 𝒜)) (hRet : ∀ m, MeasurableSet (Ret m))
    (Φ : (𝒜 × X) × 𝒜 → X) (hΦ : Measurable Φ)
    (u : ℤ → (𝒜 × X) × 𝒜 → ℝ≥0∞) (hu : ∀ m p, u m p ≤ (Ret m).indicator 1 p) (C₁ : ℝ≥0∞)
    (hslice : ∀ m, ∀ᵐ p ∂(L ⊗ₘ K m), ∀ E : Set X, MeasurableSet E →
      ℓ p.1 {x | ((p.1, x), p.2) ∈ Ret m ∧ Φ ((p.1, x), p.2) ∈ E} ≤ C₁ * ℓ p.2 E)
    (W : 𝒜 × X → ℝ) (hW : ∀ m p, p ∈ Ret m → 0 ≤ W p.1 - m ∧ W p.1 - m < 2)
    (β : 𝒜 × X → ℝ) (hβ : Measurable β) (N : Set (𝒜 × X)) (hN : (L ⊗ₘ ℓ) N = 0) (C₂ : ℝ)
    (hdepth : ∀ m p, p ∈ Ret m → (p.2, Φ p) ∉ N → |W p.1 + β (p.2, Φ p)| ≤ C₂ - 2) :
    Measure.sum (fun m : ℤ => (((L ⊗ₘ ℓ) ⊗ₘ ((K m).prodMkRight X)).withDensity (u m)).map
        (fun p => (p.2, Φ p))) ≤
      (C₁ * ((2 * ⌈C₂⌉₊ + 1 : ℕ) : ℝ≥0∞)) • (L ⊗ₘ ℓ) := by
  have hpart : Measurable fun p : (𝒜 × X) × 𝒜 => (p.2, Φ p) := measurable_snd.prodMk hΦ
  -- the depth windows at the partner
  set G : ℤ → Set (𝒜 × X) := fun m => {r | |(m : ℝ) + β r| ≤ C₂} with hGdef
  have hG : ∀ m, MeasurableSet (G m) := fun m =>
    measurableSet_le (continuous_abs.measurable.comp (measurable_const.add hβ)) measurable_const
  -- a measurable null set containing the exceptional partners
  set N' : Set (𝒜 × X) := toMeasurable (L ⊗ₘ ℓ) N with hN'def
  have hN'm : MeasurableSet N' := measurableSet_toMeasurable _ _
  have hN'0 : (L ⊗ₘ ℓ) N' = 0 := by rw [hN'def, measure_toMeasurable, hN]
  refine sum_restrict_le_of_bounded_overlap (L ⊗ₘ ℓ) _ G hG C₁ (2 * ⌈C₂⌉₊ + 1) (fun m => ?_)
    fun r => encard_int_abs_add_le (β r) C₂
  refine le_smul_restrict_of_null (partner_map_le_of_slice L ℓ (K m) (hK m) (Ret m) (hRet m) Φ hΦ
    (u m) (hu m) C₁ (hslice m)) hN'0 ?_
  -- the retained pairs with partner outside the null set land in the window
  have hset : MeasurableSet ((G m)ᶜ ∩ N'ᶜ) := (hG m).compl.inter hN'm.compl
  rw [Measure.map_apply hpart hset, withDensity_apply _ (hpart hset)]
  refine le_antisymm ?_ zero_le
  calc ∫⁻ p in (fun p => (p.2, Φ p)) ⁻¹' ((G m)ᶜ ∩ N'ᶜ), u m p
        ∂((L ⊗ₘ ℓ) ⊗ₘ ((K m).prodMkRight X))
      ≤ ∫⁻ p in (fun p => (p.2, Φ p)) ⁻¹' ((G m)ᶜ ∩ N'ᶜ), 0
        ∂((L ⊗ₘ ℓ) ⊗ₘ ((K m).prodMkRight X)) := by
        refine setLIntegral_mono' (hpart hset) fun p hp => ?_
        by_cases hpR : p ∈ Ret m
        · exfalso
          have hpN : (p.2, Φ p) ∉ N := fun h => hp.2 (subset_toMeasurable _ _ h)
          have h1 := hdepth m p hpR hpN
          obtain ⟨h2, h3⟩ := hW m p hpR
          refine hp.1 ?_
          show |(m : ℝ) + β (p.2, Φ p)| ≤ C₂
          have h4 : (m : ℝ) + β (p.2, Φ p) = (W p.1 + β (p.2, Φ p)) - (W p.1 - m) := by ring
          rw [h4, abs_le]
          obtain ⟨h5, h6⟩ := abs_le.1 h1
          constructor <;> linarith
        · exact (hu m p).trans (by rw [indicator_of_notMem hpR])
    _ = 0 := by simp

end Domination

end RationalBilliards
