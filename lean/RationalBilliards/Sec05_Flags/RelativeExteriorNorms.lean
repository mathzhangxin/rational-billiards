/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec05_Flags.RelativeExtension
import RationalBilliards.Sec04_Walks.GrowthNorm

/-!
# Lemma 5.5: relative exterior norms (probabilistic assembly)

For the block-triangular cocycle `M = [[A, 0], [C, 1]]` of `Sec05_Flags/RelativeExtension.lean`, the
logarithmic
exterior norm of degree `i` of the transport over a backward orbit segment of length `j` differs
from `j * relRate Λ d r i` by at most `ε j` outside an event of probability `C' e^{-c' j}`
(`RelCocycle.ext_norm_bound`), uniformly over the class `Good` of base measures; the same holds
for the inverse transport `M (a_j, a_{-j} x)` (`RelCocycle.ext_norm_bound_inv`).  As a
consequence, if the rates in degrees `0` and `1` are `< 1`, the first exterior norm of the
transport over time `l` is at most `e^{(1 - δ) l}` outside exponentially small probability
(`RelCocycle.ext_norm_one_contraction`, the abstract form of Lemma 5.6).

## Idea of the proof

* `segProd_stepA`, `segProd_M`: the transports over backward segments are the ordered products
  of the one-step transports, by the cocycle identities.
* The deterministic step `exists_abs_log_extNormSq_M_le` (and `exists_abs_log_extNormSq_M_inv_le`
  for the inverse transport, whose one-step shears are controlled by the backward ones): if
  the absolute exterior norms over all
  *long* sub-segments (length `≥ δ j`) are within `γ len` of their rates, and all one-step
  shears along the segment are at most `e^{γ j / (i + 1)}`, then the bound holds with an error
  `(2 i + 1) γ j + i log (j + 1) + const`.  Short sub-segments are controlled by the Hodge bound
  (`1 ≤ ‖∧^b A‖² ≤ Cu^len`); the upper bound is the block expansion
  `sqrt_extNormSq_segProd_extMat_le`, the lower bound is `sqrt_extNormSq_le_extMat`.
* The union bound: there are at most `(j + 1)² (d + 1)` sub-segment events and `j` one-step
  events, each of exponentially small probability for the push-forwards of the base measure
  along the backward orbit (which are `Good` again); the polynomial factor is absorbed by
  halving the exponential rate.
-/

open MeasureTheory
open scoped ENNReal MatrixGroups

namespace RationalBilliards

namespace RelCocycle

variable {Ω : Type*} [MeasurableSpace Ω] [MulAction SL(2, ℝ) Ω] {d r : ℕ} (R : RelCocycle Ω d r)

/-! ### Transports over backward segments -/

private lemma aSL_neg_succ (n : ℕ) :
    SL2.aSL (-((n + 1 : ℕ) : ℝ)) = SL2.aSL (-1) * SL2.aSL (-(n : ℝ)) := by
  rw [SL2.aSL_mul]
  congr 1
  push_cast
  ring

omit [MeasurableSpace Ω] in
private lemma aSL_neg_smul_smul (s len : ℕ) (x : Ω) :
    SL2.aSL (-(len : ℝ)) • SL2.aSL (-(s : ℝ)) • x = SL2.aSL (-((s + len : ℕ) : ℝ)) • x := by
  rw [← mul_smul, SL2.aSL_mul]
  congr 2
  push_cast
  ring

/-- the absolute transport over a sub-segment of the backward orbit -/
lemma segProd_stepA (x : Ω) (s len : ℕ) :
    segProd (R.stepA x) s len = R.A (SL2.aSL (-(len : ℝ))) (SL2.aSL (-(s : ℝ)) • x) := by
  induction len with
  | zero => rw [segProd_zero, Nat.cast_zero, neg_zero, SL2.aSL_zero, R.A_one]
  | succ len ih =>
    rw [segProd_succ, ih, aSL_neg_succ, R.A_mul, aSL_neg_smul_smul]
    rfl

/-- the shear of the identity vanishes -/
lemma C_one (x : Ω) : R.C 1 x = 0 := by
  have h := R.C_mul 1 1 x
  rw [mul_one, one_smul, R.A_one, Matrix.mul_one] at h
  simpa using h

/-- the extended cocycle is trivial at the identity -/
lemma M_one (x : Ω) : R.M 1 x = 1 := by
  unfold M
  rw [R.A_one, R.C_one, extMat_one]

/-- the extended transport over the backward orbit segment of length `j` -/
lemma segProd_M (x : Ω) (j : ℕ) :
    segProd (fun t => extMat (R.stepA x t) (R.stepC x t)) 0 j = R.M (SL2.aSL (-(j : ℝ))) x := by
  induction j with
  | zero => rw [segProd_zero, Nat.cast_zero, neg_zero, SL2.aSL_zero, R.M_one]
  | succ j ih =>
    rw [segProd_succ, ih, aSL_neg_succ, R.M_mul, zero_add]
    rfl

/-! ### The rate in degree `i` -/

lemma le_relRate {Λ : ℕ → ℝ} {i b : ℕ} (hb : b ≤ d) (hbi : b ≤ i) (hir : i - b ≤ r) :
    Λ b ≤ relRate Λ d r i := by
  have hmem : b ∈ (Finset.range (d + 1)).filter fun b => b ≤ i ∧ i - b ≤ r :=
    Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), hbi, hir⟩
  unfold relRate
  rw [dite_eq_left ⟨b, hmem⟩]
  exact Finset.le_sup' Λ hmem

lemma exists_eq_relRate {Λ : ℕ → ℝ} {i : ℕ} (hi : i ≤ d + r) :
    ∃ b, b ≤ d ∧ b ≤ i ∧ i - b ≤ r ∧ relRate Λ d r i = Λ b := by
  have hne : ((Finset.range (d + 1)).filter fun b => b ≤ i ∧ i - b ≤ r).Nonempty :=
    ⟨min i d, Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), by omega, by omega⟩⟩
  obtain ⟨b, hb, hsup⟩ := Finset.exists_mem_eq_sup' hne Λ
  obtain ⟨hb1, hb2, hb3⟩ := Finset.mem_filter.1 hb
  refine ⟨b, by have := Finset.mem_range.1 hb1; omega, hb2, hb3, ?_⟩
  unfold relRate
  rw [dite_eq_left hne, hsup]

/-! ### Hodge bounds for the absolute cocycle -/

private lemma extNormSq_one_le (b : ℕ) : extNormSq b (1 : Matrix (Fin d) (Fin d) ℝ) ≤ 1 :=
  extNormSq_le_of_forall zero_le_one fun P => by rw [Matrix.one_mul, one_mul]

private lemma one_le_extNormSq_one {b : ℕ} (hb : b ≤ d) :
    1 ≤ extNormSq b (1 : Matrix (Fin d) (Fin d) ℝ) := by
  obtain ⟨S⟩ := nonempty_subsets hb
  have h1 : gramDet ((1 : Matrix (Fin d) (Fin d) ℝ).submatrix id (subsetEmb S)) = 1 := by
    have h : ((1 : Matrix (Fin d) (Fin d) ℝ).submatrix id (subsetEmb S)).transpose *
        (1 : Matrix (Fin d) (Fin d) ℝ).submatrix id (subsetEmb S) = 1 := by
      ext i j
      simp [Matrix.mul_apply, Matrix.one_apply, (subsetEmb_injective S).eq_iff]
    rw [gramDet, h, Matrix.det_one]
  have h2 := gramDet_submatrix_le_extNormSq (1 : Matrix (Fin d) (Fin d) ℝ) S
  rwa [h1] at h2

/-- the exterior norms of a symplectic cocycle are at least `1` -/
lemma one_le_extNormSq_A {b : ℕ} (hb : b ≤ d) (g : SL(2, ℝ)) (x : Ω) :
    1 ≤ extNormSq b (R.A g x) := by
  have hdet := cocycle_isUnit_det R.A_mul R.A_one g x
  have h1 : (R.A g x)⁻¹ * R.A g x = 1 := Matrix.nonsing_inv_mul _ hdet
  have h2 := extNormSq_mul_le (l := b) (R.A g x)⁻¹ (R.A g x)
  rw [h1, extNormSq_inv_of_symplectic R.J_orth (R.A_symp g x)] at h2
  have h3 := one_le_extNormSq_one (d := d) hb
  have h4 : 0 ≤ extNormSq b (R.A g x) := extNormSq_nonneg _
  by_contra hlt
  rw [not_le] at hlt
  nlinarith

/-- the Hodge bound over a backward segment of length `len` -/
lemma extNormSq_A_le (b len : ℕ) (y : Ω) :
    extNormSq b (R.A (SL2.aSL (-(len : ℝ))) y) ≤ max R.Cu 1 ^ len := by
  induction len with
  | zero =>
    rw [Nat.cast_zero, neg_zero, SL2.aSL_zero, R.A_one, pow_zero]
    exact extNormSq_one_le b
  | succ len ih =>
    rw [aSL_neg_succ, R.A_mul, pow_succ, mul_comm]
    refine (extNormSq_mul_le _ _).trans ?_
    exact mul_le_mul ((R.A_bdd_a b _).trans (le_max_left _ _)) ih (extNormSq_nonneg _)
      (zero_le_one.trans (le_max_right _ _))

/-- the entries of a matrix are bounded by its operator norm -/
private lemma abs_le_sqrt_extNormSq_one (X : Matrix (Fin d) (Fin d) ℝ) (p q : Fin d) :
    |X p q| ≤ Real.sqrt (extNormSq 1 X) := by
  refine Real.abs_le_sqrt ?_
  obtain ⟨P, hP⟩ : ∃ P : Matrix (Fin d) (Fin 1) ℝ, P = Matrix.of fun p' _ =>
    if p' = q then 1 else 0 := ⟨_, rfl⟩
  have h1 : gramDet P = 1 := by
    rw [gramDet, Matrix.det_fin_one, hP]
    simp [Matrix.mul_apply]
  have h2 : gramDet (X * P) = ∑ p', X p' q ^ 2 := by
    rw [gramDet, Matrix.det_fin_one, hP]
    simp [Matrix.mul_apply, sq]
  have h3 := gramDet_mul_le_extNormSq X P
  rw [h1, h2, mul_one] at h3
  exact le_trans (Finset.single_le_sum (f := fun p' => X p' q ^ 2) (fun _ _ => sq_nonneg _)
    (Finset.mem_univ p)) h3

/-- the forward transport back along a backward segment has the same exterior norms as the
backward transport -/
lemma extNormSq_A_fwd (b : ℕ) (t : ℝ) (z : Ω) :
    extNormSq b (R.A (SL2.aSL t) (SL2.aSL (-t) • z)) = extNormSq b (R.A (SL2.aSL (-t)) z) := by
  have h := extNormSq_cocycle_inv (l := b) R.A_mul R.A_one R.J_orth R.A_symp (SL2.aSL (-t)) z
  rwa [← eq_inv_of_mul_eq_one_right (SL2.aSL_neg_mul_aSL t)] at h

/-- the entries of a product are bounded by the entry sum of the first factor times a bound
for the entries of the second factor -/
private lemma abs_mul_apply_le (X : Matrix (Fin r) (Fin d) ℝ) {Y : Matrix (Fin d) (Fin d) ℝ}
    {m : ℝ} (hm : 0 ≤ m) (hY : ∀ k q, |Y k q| ≤ m) (p : Fin r) (q : Fin d) :
    |(X * Y) p q| ≤ entrySum X * m := by
  have hrow : ∑ k, |X p k| ≤ entrySum X :=
    Finset.single_le_sum (f := fun p => ∑ k, |X p k|)
      (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ p)
  rw [Matrix.mul_apply]
  calc |∑ k, X p k * Y k q| ≤ ∑ k, |X p k * Y k q| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k, |X p k| * m := Finset.sum_le_sum fun k _ => by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (hY k q) (abs_nonneg _)
    _ = (∑ k, |X p k|) * m := (Finset.sum_mul _ _ _).symm
    _ ≤ entrySum X * m := mul_le_mul_of_nonneg_right hrow hm

omit [MeasurableSpace Ω] in
/-- ordered products of the forward steps along a backward orbit segment, for any cocycle -/
private lemma segProd_fwd {n : ℕ} (F : SL(2, ℝ) → Ω → Matrix (Fin n) (Fin n) ℝ)
    (hmul : ∀ g h x, F (g * h) x = F g (h • x) * F h x) (hone : ∀ x, F 1 x = 1) (x : Ω)
    (j s len : ℕ) (h : s + len ≤ j) :
    segProd (fun t => F (SL2.aSL 1) (SL2.aSL (-((j - t : ℕ) : ℝ)) • x)) s len =
      F (SL2.aSL len) (SL2.aSL (-((j - s : ℕ) : ℝ)) • x) := by
  induction len with
  | zero => rw [segProd_zero, Nat.cast_zero, SL2.aSL_zero, hone]
  | succ len ih =>
    rw [segProd_succ, ih (by omega)]
    have h1 : SL2.aSL ((len + 1 : ℕ) : ℝ) = SL2.aSL 1 * SL2.aSL len := by
      rw [SL2.aSL_mul]
      congr 1
      push_cast
      ring
    have h2 : SL2.aSL (len : ℝ) • SL2.aSL (-((j - s : ℕ) : ℝ)) • x =
        SL2.aSL (-((j - (s + len) : ℕ) : ℝ)) • x := by
      rw [← mul_smul, SL2.aSL_mul]
      congr 2
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
      push_cast
      ring
    rw [h1, hmul, h2]

/-! ### The deterministic step -/

private lemma sqrt_le_exp_of_log_le {E t : ℝ} (hE : 0 < E) (h : Real.log E / 2 ≤ t) :
    Real.sqrt E ≤ Real.exp t := by
  rw [Real.sqrt_le_iff]
  refine ⟨(Real.exp_pos t).le, ?_⟩
  calc E = Real.exp (Real.log E) := (Real.exp_log hE).symm
    _ ≤ Real.exp (t + t) := Real.exp_le_exp.2 (by linarith)
    _ = Real.exp t ^ 2 := by rw [Real.exp_add, sq]

/-- The deterministic step for abstract sequences of blocks: `As t` with exterior norms between
`1` and `Cu₁ ^ len` on sub-segments and entries at most `m₀`, and `Cs t` with entries at most
`m₀ (1 + S)`, `log (1 + S) ≤ γ j / (i + 1)`. -/
private theorem exists_abs_log_extNormSq_segProd_le {Cu₁ m₀ : ℝ} (hCu1 : 1 ≤ Cu₁)
    (hm1 : 1 ≤ m₀) (Λ : ℕ → ℝ) (hΛ : ∀ b, 0 ≤ Λ b) {i b : ℕ} (hbd : b ≤ d) (hbi : b ≤ i)
    (hir : i - b ≤ r) (hrate : relRate Λ d r i = Λ b) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ γ δ : ℝ, 0 ≤ γ → δ ≤ 1 → δ * (Real.log Cu₁ / 2) ≤ γ →
      ∀ (As : ℕ → Matrix (Fin d) (Fin d) ℝ) (Cs : ℕ → Matrix (Fin r) (Fin d) ℝ) (j : ℕ),
      (∀ s len : ℕ, s + len ≤ j → ∀ b' ≤ d, 1 ≤ extNormSq b' (segProd As s len) ∧
        extNormSq b' (segProd As s len) ≤ Cu₁ ^ len) →
      (∀ s len : ℕ, s + len ≤ j → δ * j ≤ len → ∀ b' ≤ d,
        |Real.log (extNormSq b' (segProd As s len)) / 2 - len * Λ b'| ≤ γ * len) →
      (∀ t : ℕ, t < j → ∃ S : ℝ, 0 ≤ S ∧ Real.log (1 + S) ≤ γ * j / (i + 1) ∧
        (∀ p q, |As t p q| ≤ m₀) ∧ ∀ p q, |Cs t p q| ≤ m₀ * (1 + S)) →
      |Real.log (extNormSq i (segProd (fun t => extMat (As t) (Cs t)) 0 j)) / 2 -
        j * relRate Λ d r i| ≤ (2 * i + 1) * γ * j + i * Real.log (j + 1) + D := by
  have hi : i ≤ d + r := by omega
  have hch : (1 : ℝ) ≤ ((d + r).choose i : ℝ) := by exact_mod_cast Nat.choose_pos hi
  have hchb : (1 : ℝ) ≤ (d.choose b : ℝ) := by exact_mod_cast Nat.choose_pos hbd
  obtain ⟨K₀, hK₀⟩ : ∃ K₀ : ℝ,
    K₀ = (2 : ℝ) ^ i * (((d + r).choose i : ℝ) ^ 2) ^ (i + 1) := ⟨_, rfl⟩
  have hK₀1 : 1 ≤ K₀ := by
    rw [hK₀]
    exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ one_le_two)
      (one_le_pow₀ (one_le_pow₀ hch))
  obtain ⟨K₁, hK₁⟩ : ∃ K₁ : ℝ,
    K₁ = ((d + r).choose i : ℝ) ^ 2 * (i.factorial : ℝ) * m₀ ^ i := ⟨_, rfl⟩
  have hK₁1 : 1 ≤ K₁ := by
    rw [hK₁]
    have hf : (1 : ℝ) ≤ (i.factorial : ℝ) := by exact_mod_cast i.factorial_pos
    exact one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hch) hf) (one_le_pow₀ hm1)
  obtain ⟨κ, hκ⟩ : ∃ κ : ℝ, κ = Real.log K₁ := ⟨_, rfl⟩
  have hκ0 : 0 ≤ κ := hκ ▸ Real.log_nonneg hK₁1
  have hexpκ : Real.exp κ = K₁ := by rw [hκ, Real.exp_log (by linarith)]
  have hlogK := Real.log_nonneg hK₀1
  have hlogch := Real.log_nonneg hchb
  have hi0 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
  refine ⟨Real.log K₀ + (2 * i + 1) * κ + Real.log (d.choose b), by positivity, ?_⟩
  intro γ δ hγ hδ hδL As Cs j hH h1 h2
  have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have hgj : 0 ≤ γ * j := mul_nonneg hγ hj0
  have hMr : 0 ≤ relRate Λ d r i := hrate ▸ hΛ b
  obtain ⟨τ, hτ⟩ : ∃ τ : ℝ, τ = γ * j + κ := ⟨_, rfl⟩
  have hτ0 : 0 ≤ τ := by rw [hτ]; positivity
  have hL0 : 0 ≤ Real.log Cu₁ := Real.log_nonneg hCu1
  -- the sub-segments
  have hseg : ∀ s len, s + len ≤ j → ∀ b' ≤ d, b' ≤ i → i - b' ≤ r →
      Real.sqrt (extNormSq b' (segProd As s len)) ≤
        Real.exp (relRate Λ d r i * len + τ) := by
    intro s len hsl b' hb'd hb'i hb'r
    obtain ⟨hE1, hup⟩ := hH s len hsl b' hb'd
    have hE0 : 0 < extNormSq b' (segProd As s len) := by linarith
    refine sqrt_le_exp_of_log_le hE0 ?_
    have hlen0 : (0 : ℝ) ≤ len := Nat.cast_nonneg len
    have hlenj : (len : ℝ) ≤ j := by exact_mod_cast (by omega : len ≤ j)
    have hΛb' := le_relRate (Λ := Λ) hb'd hb'i hb'r
    have hMl : 0 ≤ relRate Λ d r i * len := mul_nonneg hMr hlen0
    rcases le_or_gt (δ * j) len with hlong | hshort
    · have h := (abs_le.1 (h1 s len hsl hlong b' hb'd)).2
      have e1 : (len : ℝ) * Λ b' ≤ relRate Λ d r i * len := by
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_right hΛb' hlen0
      have e2 : γ * len ≤ γ * j := mul_le_mul_of_nonneg_left hlenj hγ
      rw [hτ]
      linarith
    · have h := Real.log_le_log hE0 hup
      rw [Real.log_pow] at h
      have e1 : (len : ℝ) * (Real.log Cu₁ / 2) ≤ δ * j * (Real.log Cu₁ / 2) :=
        mul_le_mul_of_nonneg_right hshort.le (by linarith)
      have e2 : δ * j * (Real.log Cu₁ / 2) ≤ γ * j := by
        calc δ * j * (Real.log Cu₁ / 2) = δ * (Real.log Cu₁ / 2) * j := by ring
          _ ≤ γ * j := mul_le_mul_of_nonneg_right hδL hj0
      rw [hτ]
      linarith
  -- the single steps
  have hstep : ∀ t, t < j →
      n1 (compound i (extMat (As t) (Cs t))) ≤ Real.exp τ := by
    intro t ht
    obtain ⟨S, hS0, hlog, hA, hC⟩ := h2 t ht
    have hm : 1 ≤ m₀ * (1 + S) := one_le_mul_of_one_le_of_one_le hm1 (by linarith)
    have hA' : ∀ p q, |As t p q| ≤ m₀ * (1 + S) := fun p q =>
      (hA p q).trans (le_mul_of_one_le_right (by linarith) (by linarith))
    refine (n1_compound_extMat_le _ _ hm hA' hC).trans ?_
    have hS1 : (1 + S) ^ i ≤ Real.exp (γ * j) := by
      have e1 : 1 + S ≤ Real.exp (γ * j / (i + 1)) := by
        rwa [← Real.log_le_iff_le_exp (by linarith)]
      calc (1 + S) ^ i ≤ Real.exp (γ * j / (i + 1)) ^ i := pow_le_pow_left₀ (by linarith) e1 i
        _ = Real.exp (i * (γ * j / (i + 1))) := by rw [← Real.exp_natCast_mul]
        _ ≤ Real.exp (γ * j) := Real.exp_le_exp.2 (by
            rw [mul_div_assoc', div_le_iff₀ (by linarith)]
            nlinarith)
    calc ((d + r).choose i : ℝ) ^ 2 * (i.factorial : ℝ) * (m₀ * (1 + S)) ^ i
        = K₁ * (1 + S) ^ i := by rw [hK₁, mul_pow]; ring
      _ ≤ K₁ * Real.exp (γ * j) := mul_le_mul_of_nonneg_left hS1 (by linarith)
      _ = Real.exp τ := by rw [hτ, add_comm, Real.exp_add, hexpκ]
  have hup := sqrt_extNormSq_segProd_extMat_le As Cs hMr hτ0 j hseg hstep
  rw [← hK₀] at hup
  -- the lower bound
  have hA := h1 0 j (by omega) (by have := mul_le_mul_of_nonneg_right hδ hj0; linarith) b hbd
  have hlow := sqrt_extNormSq_le_extMat (i := i) (segProd As 0 j)
    (∑ l ∈ Finset.range j, Cs (0 + l) * segProd As 0 l) hbi hir
  rw [← segProd_extMat] at hlow
  obtain ⟨EA, hEA⟩ : ∃ EA : ℝ, EA = extNormSq b (segProd As 0 j) := ⟨_, rfl⟩
  obtain ⟨EM, hEM⟩ : ∃ EM : ℝ,
    EM = extNormSq i (segProd (fun t => extMat (As t) (Cs t)) 0 j) := ⟨_, rfl⟩
  rw [← hEA] at hA hlow
  rw [← hEM] at hlow hup ⊢
  have hEA1 : 1 ≤ EA := hEA ▸ (hH 0 j (by omega) b hbd).1
  have hsA : 1 ≤ Real.sqrt EA := Real.one_le_sqrt.2 hEA1
  have hsM : 0 < Real.sqrt EM := by
    by_contra hcon
    have h0 : Real.sqrt EM = 0 := le_antisymm (not_lt.1 hcon) (Real.sqrt_nonneg _)
    rw [h0, mul_zero] at hlow
    linarith
  have hEM0 : 0 < EM := Real.sqrt_pos.1 hsM
  have hlogA : Real.log EA / 2 ≤ Real.log (d.choose b) + Real.log EM / 2 := by
    have h := Real.log_le_log (by linarith) hlow
    rwa [Real.log_mul (by linarith) hsM.ne', Real.log_sqrt (by linarith),
      Real.log_sqrt hEM0.le] at h
  have hlogM : Real.log EM / 2 ≤
      Real.log K₀ + i * Real.log (j + 1) + (2 * i + 1) * τ + relRate Λ d r i * j := by
    have h := Real.log_le_log hsM hup
    rwa [Real.log_sqrt hEM0.le, Real.log_mul (by positivity) (Real.exp_pos _).ne',
      Real.log_mul (by positivity) (Real.exp_pos _).ne',
      Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_exp,
      Real.log_exp] at h
  have hA1 := (abs_le.1 hA).1
  have hlogj : 0 ≤ Real.log ((j : ℝ) + 1) := Real.log_nonneg (by linarith)
  have e1 : 0 ≤ (i : ℝ) * Real.log ((j : ℝ) + 1) := mul_nonneg hi0 hlogj
  have e2 : 0 ≤ (i : ℝ) * (γ * j) := mul_nonneg hi0 hgj
  have e3 : 0 ≤ (i : ℝ) * κ := mul_nonneg hi0 hκ0
  rw [hτ] at hlogM
  rw [← hrate] at hA1
  rw [abs_le]
  constructor <;> nlinarith

/-- **Lemma 5.5, deterministic step.**  Let `b` realize the rate in degree `i`.  If along the
backward orbit segment of length `j` of `x` the absolute exterior norms over all sub-segments
of length `len ≥ δ j` are within `γ len` of `len Λ b'`, and all one-step shears are at most
`e^{γ j / (i + 1)}`, then the logarithmic exterior norm of degree `i` of the extended transport
is within `(2 i + 1) γ j + i log (j + 1) + D` of `j * relRate Λ d r i`, with a constant `D`
depending only on the cocycle and on `i`, `b`. -/
theorem exists_abs_log_extNormSq_M_le (Λ : ℕ → ℝ) (hΛ : ∀ b, 0 ≤ Λ b) {i b : ℕ} (hbd : b ≤ d)
    (hbi : b ≤ i) (hir : i - b ≤ r) (hrate : relRate Λ d r i = Λ b) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ γ δ : ℝ, 0 ≤ γ → δ ≤ 1 → δ * (Real.log (max R.Cu 1) / 2) ≤ γ →
      ∀ (x : Ω) (j : ℕ),
      (∀ s len : ℕ, s + len ≤ j → δ * j ≤ len → ∀ b' ≤ d,
        |Real.log (extNormSq b' (R.A (SL2.aSL (-(len : ℝ))) (SL2.aSL (-(s : ℝ)) • x))) / 2 -
          len * Λ b'| ≤ γ * len) →
      (∀ t : ℕ, t < j →
        Real.log (1 + entrySum (R.C (SL2.aSL (-1)) (SL2.aSL (-(t : ℝ)) • x))) ≤
          γ * j / (i + 1)) →
      |Real.log (extNormSq i (R.M (SL2.aSL (-(j : ℝ))) x)) / 2 - j * relRate Λ d r i| ≤
        (2 * i + 1) * γ * j + i * Real.log (j + 1) + D := by
  have hm1 : 1 ≤ Real.sqrt (max R.Cu 1) := Real.one_le_sqrt.2 (le_max_right _ _)
  obtain ⟨D, hD, h⟩ := exists_abs_log_extNormSq_segProd_le (d := d) (r := r)
    (le_max_right R.Cu 1) hm1 Λ hΛ hbd hbi hir hrate
  refine ⟨D, hD, fun γ δ hγ hδ hδL x j h1 h2 => ?_⟩
  have key := h γ δ hγ hδ hδL (R.stepA x) (R.stepC x) j ?_ ?_ ?_
  · rwa [R.segProd_M] at key
  · intro s len _ b' hb'
    rw [segProd_stepA]
    exact ⟨R.one_le_extNormSq_A hb' _ _, R.extNormSq_A_le b' len _⟩
  · intro s len hsl hlong b' hb'
    rw [segProd_stepA]
    exact h1 s len hsl hlong b' hb'
  · intro t ht
    refine ⟨entrySum (R.stepC x t), entrySum_nonneg _, h2 t ht, fun p q => ?_, fun p q => ?_⟩
    · exact (abs_le_sqrt_extNormSq_one _ p q).trans
        (Real.sqrt_le_sqrt ((R.A_bdd_a 1 _).trans (le_max_left _ _)))
    · have e1 := abs_le_entrySum (R.stepC x t) p q
      have e2 := entrySum_nonneg (R.stepC x t)
      have e3 : 1 + entrySum (R.stepC x t) ≤
          Real.sqrt (max R.Cu 1) * (1 + entrySum (R.stepC x t)) :=
        le_mul_of_one_le_left (by linarith) hm1
      linarith

/-- **Lemma 5.5, deterministic step, forward direction**: under the same hypotheses as in
`exists_abs_log_extNormSq_M_le`, the same bound holds for the inverse transport
`M (a_j, a_{-j} x) = M (a_{-j}, x)⁻¹`.  (The forward one-step shears are controlled by the
backward ones, `C (a_1, a_{-1} w) = -C (a_{-1}, w) A (a_1, a_{-1} w)`.) -/
theorem exists_abs_log_extNormSq_M_inv_le (Λ : ℕ → ℝ) (hΛ : ∀ b, 0 ≤ Λ b) {i b : ℕ}
    (hbd : b ≤ d) (hbi : b ≤ i) (hir : i - b ≤ r) (hrate : relRate Λ d r i = Λ b) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ γ δ : ℝ, 0 ≤ γ → δ ≤ 1 → δ * (Real.log (max R.Cu 1) / 2) ≤ γ →
      ∀ (x : Ω) (j : ℕ),
      (∀ s len : ℕ, s + len ≤ j → δ * j ≤ len → ∀ b' ≤ d,
        |Real.log (extNormSq b' (R.A (SL2.aSL (-(len : ℝ))) (SL2.aSL (-(s : ℝ)) • x))) / 2 -
          len * Λ b'| ≤ γ * len) →
      (∀ t : ℕ, t < j →
        Real.log (1 + entrySum (R.C (SL2.aSL (-1)) (SL2.aSL (-(t : ℝ)) • x))) ≤
          γ * j / (i + 1)) →
      |Real.log (extNormSq i (R.M (SL2.aSL j) (SL2.aSL (-(j : ℝ)) • x))) / 2 -
        j * relRate Λ d r i| ≤ (2 * i + 1) * γ * j + i * Real.log (j + 1) + D := by
  have hm0 : 0 ≤ Real.sqrt (max R.Cu 1) := Real.sqrt_nonneg _
  have hm1 : 1 ≤ Real.sqrt (max R.Cu 1) := Real.one_le_sqrt.2 (le_max_right _ _)
  obtain ⟨D, hD, h⟩ := exists_abs_log_extNormSq_segProd_le (d := d) (r := r)
    (le_max_right R.Cu 1) hm1 Λ hΛ hbd hbi hir hrate
  refine ⟨D, hD, fun γ δ hγ hδ hδL x j h1 h2 => ?_⟩
  have hsegA : ∀ s len, s + len ≤ j → ∀ b',
      extNormSq b' (segProd
        (fun t => R.A (SL2.aSL 1) (SL2.aSL (-((j - t : ℕ) : ℝ)) • x)) s len) =
      extNormSq b' (R.A (SL2.aSL (-(len : ℝ))) (SL2.aSL (-((j - s - len : ℕ) : ℝ)) • x)) := by
    intro s len hsl b'
    have hpt : SL2.aSL (-((j - s : ℕ) : ℝ)) • x =
        SL2.aSL (-(len : ℝ)) • SL2.aSL (-((j - s - len : ℕ) : ℝ)) • x := by
      rw [aSL_neg_smul_smul, Nat.sub_add_cancel (by omega)]
    rw [segProd_fwd R.A R.A_mul R.A_one x j s len hsl, hpt, R.extNormSq_A_fwd]
  have key := h γ δ hγ hδ hδL (fun t => R.A (SL2.aSL 1) (SL2.aSL (-((j - t : ℕ) : ℝ)) • x))
    (fun t => R.C (SL2.aSL 1) (SL2.aSL (-((j - t : ℕ) : ℝ)) • x)) j ?_ ?_ ?_
  · have hM := segProd_fwd R.M R.M_mul R.M_one x j 0 j (by omega)
    rw [Nat.sub_zero] at hM
    rw [← hM]
    exact key
  · intro s len hsl b' hb'
    rw [hsegA s len hsl b']
    exact ⟨R.one_le_extNormSq_A hb' _ _, R.extNormSq_A_le b' len _⟩
  · intro s len hsl hlong b' hb'
    rw [hsegA s len hsl b']
    exact h1 (j - s - len) len (by omega) hlong b' hb'
  · intro t ht
    obtain ⟨w, hw⟩ : ∃ w : Ω, w = SL2.aSL (-((j - t - 1 : ℕ) : ℝ)) • x := ⟨_, rfl⟩
    have hy : SL2.aSL (-((j - t : ℕ) : ℝ)) • x = SL2.aSL (-1) • w := by
      have h3 := aSL_neg_smul_smul (j - t - 1) 1 x
      rw [Nat.cast_one, Nat.sub_add_cancel (by omega)] at h3
      rw [hw, h3]
    have hA : ∀ p q, |R.A (SL2.aSL 1) (SL2.aSL (-1) • w) p q| ≤ Real.sqrt (max R.Cu 1) := by
      intro p q
      refine (abs_le_sqrt_extNormSq_one _ p q).trans (Real.sqrt_le_sqrt ?_)
      rw [R.extNormSq_A_fwd]
      exact (R.A_bdd_a 1 _).trans (le_max_left _ _)
    have hC : R.C (SL2.aSL 1) (SL2.aSL (-1) • w) =
        -(R.C (SL2.aSL (-1)) w * R.A (SL2.aSL 1) (SL2.aSL (-1) • w)) := by
      have h4 := R.C_mul (SL2.aSL (-1)) (SL2.aSL 1) (SL2.aSL (-1) • w)
      rw [SL2.aSL_neg_mul_aSL, R.C_one, ← mul_smul, SL2.aSL_mul, add_neg_cancel, SL2.aSL_zero,
        one_smul] at h4
      exact eq_neg_of_add_eq_zero_right h4.symm
    refine ⟨entrySum (R.C (SL2.aSL (-1)) w), entrySum_nonneg _, ?_, fun p q => ?_,
      fun p q => ?_⟩
    · rw [hw]
      exact h2 (j - t - 1) (by omega)
    · rw [hy]
      exact hA p q
    · rw [hy, hC, Matrix.neg_apply, abs_neg]
      have e1 := abs_mul_apply_le (R.C (SL2.aSL (-1)) w) hm0 hA p q
      have e2 := entrySum_nonneg (R.C (SL2.aSL (-1)) w)
      nlinarith

/-! ### Exceptional events and the union bound -/

private lemma mul_exp_le_mul_exp {C C' c c' t : ℝ} (hC : C ≤ C') (hC' : 0 ≤ C') (hc : c' ≤ c)
    (ht : 0 ≤ t) : C * Real.exp (-c * t) ≤ C' * Real.exp (-c' * t) :=
  calc C * Real.exp (-c * t) ≤ C' * Real.exp (-c * t) :=
        mul_le_mul_of_nonneg_right hC (Real.exp_pos _).le
    _ ≤ C' * Real.exp (-c' * t) := by
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hC'
        have := mul_le_mul_of_nonneg_right hc ht
        linarith

/-- the polynomial factor of the union bound is absorbed by halving the exponential rate -/
private lemma sq_mul_exp_le {a : ℝ} (ha : 0 < a) (j : ℕ) :
    ((j : ℝ) + 1) ^ 2 * Real.exp (-a * j) ≤ max 1 (4 / a) ^ 2 * Real.exp (-(a / 2) * j) := by
  have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have hm1 : 1 ≤ max 1 (4 / a) := le_max_left _ _
  have hm2 : 4 / a ≤ max 1 (4 / a) := le_max_right _ _
  have h1 : (j : ℝ) + 1 ≤ max 1 (4 / a) * Real.exp (a * j / 4) := by
    have e1 : a * j / 4 + 1 ≤ Real.exp (a * j / 4) := Real.add_one_le_exp _
    have e4 : 0 ≤ a * j / 4 := by positivity
    have e2 : (j : ℝ) + 1 ≤ max 1 (4 / a) * (a * j / 4 + 1) := by
      have e3 : (j : ℝ) = 4 / a * (a * j / 4) := by field_simp
      have e5 := mul_le_mul_of_nonneg_right hm2 e4
      linarith
    exact e2.trans (mul_le_mul_of_nonneg_left e1 (by linarith))
  have h2 : ((j : ℝ) + 1) ^ 2 ≤ max 1 (4 / a) ^ 2 * Real.exp (a * j / 2) := by
    calc ((j : ℝ) + 1) ^ 2 ≤ (max 1 (4 / a) * Real.exp (a * j / 4)) ^ 2 :=
          pow_le_pow_left₀ (by linarith) h1 2
      _ = max 1 (4 / a) ^ 2 * Real.exp (a * j / 2) := by
          rw [mul_pow, sq (Real.exp _), ← Real.exp_add]
          congr 2
          ring
  calc ((j : ℝ) + 1) ^ 2 * Real.exp (-a * j)
      ≤ max 1 (4 / a) ^ 2 * Real.exp (a * j / 2) * Real.exp (-a * j) :=
        mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
    _ = max 1 (4 / a) ^ 2 * Real.exp (-(a / 2) * j) := by
        rw [mul_assoc, ← Real.exp_add]
        congr 2
        ring

omit [MulAction SL(2, ℝ) Ω] in
private lemma measureReal_preimage_le (ρ : Measure Ω) [IsFiniteMeasure ρ] {f : Ω → Ω}
    (hf : Measurable f) (S : Set Ω) : ρ.real (f ⁻¹' S) ≤ (ρ.map f).real S :=
  ENNReal.toReal_mono (measure_ne_top _ _) (Measure.le_map_apply hf.aemeasurable S)

/-- the constants of `NormRates` can be chosen uniformly in the degree -/
private lemma exists_uniform_normRates {Good : Measure Ω → Prop} {Λ : ℕ → ℝ}
    (hnorm : R.NormRates Good Λ) {γ : ℝ} (hγ : 0 < γ) :
    ∃ C₀ c₀ : ℝ, 0 ≤ C₀ ∧ 0 < c₀ ∧ ∀ b ≤ d, ∀ (N : ℕ) (ρ : Measure Ω), Good ρ →
      ρ.real {x | γ * N <
        |Real.log (extNormSq b (R.A (SL2.aSL (-(N : ℝ))) x)) / 2 - N * Λ b|} ≤
        C₀ * Real.exp (-c₀ * N) := by
  have key : ∀ n : ℕ, n ≤ d + 1 → ∃ C₀ c₀ : ℝ, 0 ≤ C₀ ∧ 0 < c₀ ∧
      ∀ b < n, ∀ (N : ℕ) (ρ : Measure Ω), Good ρ →
        ρ.real {x | γ * N <
          |Real.log (extNormSq b (R.A (SL2.aSL (-(N : ℝ))) x)) / 2 - N * Λ b|} ≤
          C₀ * Real.exp (-c₀ * N) := by
    intro n
    induction n with
    | zero => exact fun _ => ⟨0, 1, le_rfl, one_pos, fun b hb => absurd hb (Nat.not_lt_zero b)⟩
    | succ n ih =>
      intro hn
      obtain ⟨C, c, hC, hc, h⟩ := ih (by omega)
      obtain ⟨C', c', hc', h'⟩ := hnorm n (by omega) γ hγ
      refine ⟨max C C', min c c', le_max_of_le_left hC, lt_min hc hc', fun b hb N ρ hρ => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hb with hlt | rfl
      · exact (h b hlt N ρ hρ).trans (mul_exp_le_mul_exp (le_max_left _ _)
          (le_max_of_le_left hC) (min_le_left _ _) (Nat.cast_nonneg N))
      · exact (h' N ρ hρ).trans (mul_exp_le_mul_exp (le_max_right _ _)
          (le_max_of_le_left hC) (min_le_right _ _) (Nat.cast_nonneg N))
  obtain ⟨C₀, c₀, hC, hc, h⟩ := key (d + 1) le_rfl
  exact ⟨C₀, c₀, hC, hc, fun b hb => h b (by omega)⟩

/-- the exceptional event of the sub-segment `(s, len)` in degree `b` -/
private def segBad (Λ : ℕ → ℝ) (γ : ℝ) (s len b : ℕ) : Set Ω :=
  {x | γ * len < |Real.log (extNormSq b (R.A (SL2.aSL (-(len : ℝ)))
    (SL2.aSL (-(s : ℝ)) • x))) / 2 - len * Λ b|}

/-- the exceptional event of the step `t` -/
private def stepBad (τ : ℝ) (t : ℕ) : Set Ω :=
  {x | τ < Real.log (1 + entrySum (R.C (SL2.aSL (-1)) (SL2.aSL (-(t : ℝ)) • x)))}

private lemma measureReal_segBad_le (hΩ : ∀ g : SL(2, ℝ), Measurable fun x : Ω => g • x)
    (Good : Measure Ω → Prop) (hGood_prob : ∀ ρ, Good ρ → IsProbabilityMeasure ρ)
    (hGood_map : ∀ ρ, Good ρ → ∀ s : ℕ, Good (ρ.map fun x => SL2.aSL (-(s : ℝ)) • x))
    {Λ : ℕ → ℝ} {γ C₀ c₀ : ℝ}
    (hN : ∀ b ≤ d, ∀ (N : ℕ) (ρ : Measure Ω), Good ρ →
      ρ.real {x | γ * N <
        |Real.log (extNormSq b (R.A (SL2.aSL (-(N : ℝ))) x)) / 2 - N * Λ b|} ≤
        C₀ * Real.exp (-c₀ * N))
    (ρ : Measure Ω) (hρ : Good ρ) (s len b : ℕ) (hb : b ≤ d) :
    ρ.real (R.segBad Λ γ s len b) ≤ C₀ * Real.exp (-c₀ * len) := by
  have := hGood_prob ρ hρ
  have h := measureReal_preimage_le ρ (hΩ (SL2.aSL (-(s : ℝ)))) {y | γ * len <
    |Real.log (extNormSq b (R.A (SL2.aSL (-(len : ℝ))) y)) / 2 - len * Λ b|}
  exact h.trans (hN b hb len _ (hGood_map ρ hρ s))

private lemma measureReal_stepBad_le (hΩ : ∀ g : SL(2, ℝ), Measurable fun x : Ω => g • x)
    (Good : Measure Ω → Prop) (hGood_prob : ∀ ρ, Good ρ → IsProbabilityMeasure ρ)
    (hGood_map : ∀ ρ, Good ρ → ∀ s : ℕ, Good (ρ.map fun x => SL2.aSL (-(s : ℝ)) • x))
    {C₁ c₁ : ℝ}
    (hT : ∀ ρ : Measure Ω, Good ρ → ∀ t : ℝ, 0 ≤ t →
      ρ.real {x | t < Real.log (1 + entrySum (R.C (SL2.aSL (-1)) x))} ≤
        C₁ * Real.exp (-c₁ * t))
    (ρ : Measure Ω) (hρ : Good ρ) (t : ℕ) {τ : ℝ} (hτ : 0 ≤ τ) :
    ρ.real (R.stepBad τ t) ≤ C₁ * Real.exp (-c₁ * τ) := by
  have := hGood_prob ρ hρ
  have h := measureReal_preimage_le ρ (hΩ (SL2.aSL (-(t : ℝ))))
    {y | τ < Real.log (1 + entrySum (R.C (SL2.aSL (-1)) y))}
  exact h.trans (hT _ (hGood_map ρ hρ t) τ hτ)

private lemma measureReal_segUnion_le (ρ : Measure Ω) [IsProbabilityMeasure ρ] {Λ : ℕ → ℝ}
    {γ δ c : ℝ} (j : ℕ) (hc : 0 ≤ c)
    (h : ∀ s len b, s + len ≤ j → δ * j ≤ len → b ≤ d → ρ.real (R.segBad Λ γ s len b) ≤ c) :
    ρ.real {x | ∃ s len b, s + len ≤ j ∧ δ * j ≤ len ∧ b ≤ d ∧ x ∈ R.segBad Λ γ s len b} ≤
      ((j : ℝ) + 1) ^ 2 * (d + 1) * c := by
  have hsub : {x | ∃ s len b, s + len ≤ j ∧ δ * j ≤ len ∧ b ≤ d ∧ x ∈ R.segBad Λ γ s len b} ⊆
      ⋃ p ∈ Finset.range (j + 1) ×ˢ Finset.range (j + 1) ×ˢ Finset.range (d + 1),
        {x | p.1 + p.2.1 ≤ j ∧ δ * j ≤ p.2.1 ∧ p.2.2 ≤ d ∧
          x ∈ R.segBad Λ γ p.1 p.2.1 p.2.2} := by
    rintro x ⟨s, len, b, h1, h2, h3, hx⟩
    have hmem : (s, len, b) ∈
        Finset.range (j + 1) ×ˢ Finset.range (j + 1) ×ˢ Finset.range (d + 1) := by
      simp only [Finset.mem_product, Finset.mem_range]
      omega
    exact Set.mem_biUnion hmem ⟨h1, h2, h3, hx⟩
  refine (measureReal_mono hsub (measure_ne_top _ _)).trans
    ((measureReal_biUnion_finset_le _ _).trans ?_)
  refine (Finset.sum_le_card_nsmul _ _ c fun p _ => ?_).trans ?_
  · by_cases hp : p.1 + p.2.1 ≤ j ∧ δ * j ≤ p.2.1 ∧ p.2.2 ≤ d
    · have hsub' : {x | p.1 + p.2.1 ≤ j ∧ δ * j ≤ p.2.1 ∧ p.2.2 ≤ d ∧
          x ∈ R.segBad Λ γ p.1 p.2.1 p.2.2} ⊆ R.segBad Λ γ p.1 p.2.1 p.2.2 :=
        fun x hx => hx.2.2.2
      exact (measureReal_mono hsub' (measure_ne_top _ _)).trans (h _ _ _ hp.1 hp.2.1 hp.2.2)
    · have hempty : {x | p.1 + p.2.1 ≤ j ∧ δ * j ≤ p.2.1 ∧ p.2.2 ≤ d ∧
          x ∈ R.segBad Λ γ p.1 p.2.1 p.2.2} = ∅ :=
        Set.eq_empty_of_forall_notMem fun x hx => hp ⟨hx.1, hx.2.1, hx.2.2.1⟩
      rw [hempty, measureReal_empty]
      exact hc
  · rw [nsmul_eq_mul, Finset.card_product, Finset.card_product, Finset.card_range,
      Finset.card_range]
    push_cast
    exact le_of_eq (by ring)

private lemma measureReal_stepUnion_le (ρ : Measure Ω) [IsProbabilityMeasure ρ] {τ c : ℝ}
    (j : ℕ) (h : ∀ t < j, ρ.real (R.stepBad τ t) ≤ c) :
    ρ.real {x | ∃ t < j, x ∈ R.stepBad τ t} ≤ j * c := by
  have hsub : {x | ∃ t < j, x ∈ R.stepBad τ t} ⊆ ⋃ t ∈ Finset.range j, R.stepBad τ t := by
    rintro x ⟨t, ht, hx⟩
    exact Set.mem_biUnion (Finset.mem_range.2 ht) hx
  refine (measureReal_mono hsub (measure_ne_top _ _)).trans
    ((measureReal_biUnion_finset_le _ _).trans ?_)
  refine (Finset.sum_le_card_nsmul _ _ c fun t ht => h t (Finset.mem_range.1 ht)).trans ?_
  rw [nsmul_eq_mul, Finset.card_range]

/-! ### Lemma 5.5 -/

/-- the conclusion of the deterministic step, for a family `F j x` of logarithmic norms -/
private def DetBound (Λ : ℕ → ℝ) (i : ℕ) (F : ℕ → Ω → ℝ) (Mr : ℝ) : Prop :=
  ∃ D : ℝ, 0 ≤ D ∧ ∀ γ δ : ℝ, 0 ≤ γ → δ ≤ 1 → δ * (Real.log (max R.Cu 1) / 2) ≤ γ →
      ∀ (x : Ω) (j : ℕ),
      (∀ s len : ℕ, s + len ≤ j → δ * j ≤ len → ∀ b' ≤ d,
        |Real.log (extNormSq b' (R.A (SL2.aSL (-(len : ℝ))) (SL2.aSL (-(s : ℝ)) • x))) / 2 -
          len * Λ b'| ≤ γ * len) →
      (∀ t : ℕ, t < j →
        Real.log (1 + entrySum (R.C (SL2.aSL (-1)) (SL2.aSL (-(t : ℝ)) • x))) ≤
          γ * j / (i + 1)) →
      |F j x - j * Mr| ≤ (2 * i + 1) * γ * j + i * Real.log (j + 1) + D

/-- the probabilistic assembly: a deterministic bound on the complement of the exceptional
events gives exponentially small exceptional probabilities -/
private theorem ext_norm_bound_aux (hΩ : ∀ g : SL(2, ℝ), Measurable fun x : Ω => g • x)
    (Good : Measure Ω → Prop) (hGood_prob : ∀ ρ, Good ρ → IsProbabilityMeasure ρ)
    (hGood_map : ∀ ρ, Good ρ → ∀ s : ℕ, Good (ρ.map fun x => SL2.aSL (-(s : ℝ)) • x))
    {Λ : ℕ → ℝ} (hnorm : R.NormRates Good Λ) (hstep : R.StepTails Good)
    {i : ℕ} (F : ℕ → Ω → ℝ) (Mr : ℝ) (hdet : R.DetBound Λ i F Mr) {ε : ℝ} (hε : 0 < ε) :
    ∃ C' c' : ℝ, 0 < c' ∧ ∀ (j : ℕ) (ρ : Measure Ω), Good ρ →
      ρ.real {x | ε * j < |F j x - j * Mr|} ≤ C' * Real.exp (-c' * j) := by
  obtain ⟨D, hD0, hdet⟩ := hdet
  have hi0 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
  obtain ⟨γ, hγdef⟩ : ∃ γ : ℝ, γ = ε / (4 * i + 4) := ⟨_, rfl⟩
  have hγ : 0 < γ := by rw [hγdef]; positivity
  obtain ⟨L, hL⟩ : ∃ L : ℝ, L = Real.log (max R.Cu 1) / 2 := ⟨_, rfl⟩
  have hL0 : 0 ≤ L := by
    rw [hL]
    exact div_nonneg (Real.log_nonneg (le_max_right _ _)) zero_le_two
  obtain ⟨δ, hδdef⟩ : ∃ δ : ℝ, δ = γ / (L + 1 + γ) := ⟨_, rfl⟩
  have hδ0 : 0 < δ := by rw [hδdef]; positivity
  have hδ1 : δ ≤ 1 := by
    rw [hδdef, div_le_one (by positivity)]
    linarith
  have hδL : δ * L ≤ γ := by
    rw [hδdef, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith
  obtain ⟨C₀, c₀, hC₀, hc₀, hN⟩ := R.exists_uniform_normRates hnorm hγ
  obtain ⟨C₁, c₁, hc₁, hT⟩ := hstep
  obtain ⟨C₁p, hC₁p⟩ : ∃ C₁p : ℝ, C₁p = max C₁ 0 := ⟨_, rfl⟩
  have hC₁p0 : 0 ≤ C₁p := hC₁p ▸ le_max_right _ _
  have hC₁le : C₁ ≤ C₁p := hC₁p ▸ le_max_left _ _
  obtain ⟨D', hD'⟩ : ∃ D' : ℝ, D' = i * γ + i * |Real.log γ| + D := ⟨_, rfl⟩
  have hD'0 : 0 ≤ D' := by rw [hD']; positivity
  obtain ⟨J₀, hJ₀⟩ : ∃ J₀ : ℝ, J₀ = 4 * D' / ε := ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = min (c₀ * δ) (c₁ * (γ / (i + 1))) := ⟨_, rfl⟩
  have ha0 : 0 < a := by
    rw [ha]
    exact lt_min (by positivity) (by positivity)
  obtain ⟨C'', hC''⟩ : ∃ C'' : ℝ, C'' = ((d + 1) * C₀ + C₁p) * max 1 (4 / a) ^ 2 := ⟨_, rfl⟩
  refine ⟨C'' + Real.exp (a / 2 * J₀), a / 2, by positivity, fun j ρ hρ => ?_⟩
  have hprob := hGood_prob ρ hρ
  have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have hC''0 : 0 ≤ C'' * Real.exp (-(a / 2) * j) := by rw [hC'']; positivity
  rcases lt_or_ge (j : ℝ) J₀ with hsmall | hlarge
  · -- small `j`: the trivial bound
    calc ρ.real {x | ε * j <
          |F j x - j * Mr|}
        ≤ 1 := measureReal_le_one
      _ ≤ Real.exp (a / 2 * J₀) * Real.exp (-(a / 2) * j) := by
          rw [← Real.exp_add]
          refine Real.one_le_exp ?_
          have := mul_nonneg (half_pos ha0).le (sub_nonneg.2 hsmall.le)
          linarith
      _ ≤ (C'' + Real.exp (a / 2 * J₀)) * Real.exp (-(a / 2) * j) := by
          rw [add_mul]
          linarith
  · -- large `j`: the deterministic error is at most `ε j`
    have hdetj : (2 * i + 1) * γ * j + i * Real.log (j + 1) + D ≤ ε * j := by
      have hlog : Real.log ((j : ℝ) + 1) ≤ γ * (j + 1) + |Real.log γ| := by
        have h1 := Real.log_le_sub_one_of_pos (x := γ * ((j : ℝ) + 1)) (by positivity)
        rw [Real.log_mul hγ.ne' (by positivity)] at h1
        have h2 := neg_abs_le (Real.log γ)
        linarith
      have h3 : (i : ℝ) * Real.log (j + 1) ≤ i * (γ * (j + 1) + |Real.log γ|) :=
        mul_le_mul_of_nonneg_left hlog hi0
      have h4 : (3 * i + 1) * γ ≤ 3 / 4 * ε := by
        rw [hγdef, mul_div_assoc', div_le_iff₀ (by positivity)]
        nlinarith
      have h5 : D' ≤ ε * j / 4 := by
        rw [hJ₀, div_le_iff₀ hε] at hlarge
        linarith
      have h6 := mul_le_mul_of_nonneg_right h4 hj0
      rw [hD'] at h5
      linarith
    have hsub : {x | ε * j <
        |F j x - j * Mr|} ⊆
        {x | ∃ s len b', s + len ≤ j ∧ δ * j ≤ len ∧ b' ≤ d ∧ x ∈ R.segBad Λ γ s len b'} ∪
          {x | ∃ t < j, x ∈ R.stepBad (γ * j / (i + 1)) t} := by
      intro x hx
      by_contra hnot
      rw [Set.mem_union, not_or] at hnot
      obtain ⟨hn1, hn2⟩ := hnot
      have hx' : ε * j <
        |F j x - j * Mr| := hx
      refine absurd ((hdet γ δ hγ.le hδ1 (hL ▸ hδL) x j ?_ ?_).trans hdetj) (not_le.2 hx')
      · intro s len hsl hlong b' hb'
        by_contra hcon
        exact hn1 ⟨s, len, b', hsl, hlong, hb', not_le.1 hcon⟩
      · intro t ht
        by_contra hcon
        exact hn2 ⟨t, ht, not_le.1 hcon⟩
    have hseg : ∀ s len b', s + len ≤ j → δ * j ≤ len → b' ≤ d →
        ρ.real (R.segBad Λ γ s len b') ≤ C₀ * Real.exp (-a * j) := by
      intro s len b' _ hlong hb'
      refine (R.measureReal_segBad_le hΩ Good hGood_prob hGood_map hN ρ hρ s len b' hb').trans ?_
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hC₀
      have e1 : a ≤ c₀ * δ := ha ▸ min_le_left _ _
      have e2 := mul_le_mul_of_nonneg_right e1 hj0
      have e3 := mul_le_mul_of_nonneg_left hlong hc₀.le
      linarith
    have hstp : ∀ t < j, ρ.real (R.stepBad (γ * j / (i + 1)) t) ≤ C₁p * Real.exp (-a * j) := by
      intro t _
      refine (R.measureReal_stepBad_le hΩ Good hGood_prob hGood_map hT ρ hρ t
        (by positivity)).trans ?_
      refine (mul_le_mul_of_nonneg_right hC₁le (Real.exp_pos _).le).trans
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hC₁p0)
      have e1 : a ≤ c₁ * (γ / (i + 1)) := ha ▸ min_le_right _ _
      have e2 := mul_le_mul_of_nonneg_right e1 hj0
      have e3 : c₁ * (γ / (i + 1)) * j = c₁ * (γ * j / (i + 1)) := by ring
      linarith
    have hjsq : (j : ℝ) ≤ ((j : ℝ) + 1) ^ 2 := by nlinarith
    have hC₁e : 0 ≤ C₁p * Real.exp (-a * j) := mul_nonneg hC₁p0 (Real.exp_pos _).le
    calc ρ.real {x | ε * j <
          |F j x - j * Mr|}
        ≤ ρ.real ({x | ∃ s len b', s + len ≤ j ∧ δ * j ≤ len ∧ b' ≤ d ∧
            x ∈ R.segBad Λ γ s len b'} ∪ {x | ∃ t < j, x ∈ R.stepBad (γ * j / (i + 1)) t}) :=
          measureReal_mono hsub (measure_ne_top _ _)
      _ ≤ ((j : ℝ) + 1) ^ 2 * (d + 1) * (C₀ * Real.exp (-a * j)) +
            j * (C₁p * Real.exp (-a * j)) :=
          (measureReal_union_le _ _).trans (add_le_add
            (R.measureReal_segUnion_le ρ j (by positivity) hseg)
            (R.measureReal_stepUnion_le ρ j hstp))
      _ ≤ ((d + 1) * C₀ + C₁p) * (((j : ℝ) + 1) ^ 2 * Real.exp (-a * j)) := by
          have := mul_le_mul_of_nonneg_right hjsq hC₁e
          linarith
      _ ≤ ((d + 1) * C₀ + C₁p) * (max 1 (4 / a) ^ 2 * Real.exp (-(a / 2) * j)) :=
          mul_le_mul_of_nonneg_left (sq_mul_exp_le ha0 j) (by positivity)
      _ = C'' * Real.exp (-(a / 2) * j) := by rw [hC'']; ring
      _ ≤ (C'' + Real.exp (a / 2 * J₀)) * Real.exp (-(a / 2) * j) := by
          rw [add_mul]
          have := mul_pos (Real.exp_pos (a / 2 * J₀)) (Real.exp_pos (-(a / 2) * j))
          linarith

/-- **Lemma 5.5 (relative exterior norms)**, backward direction. -/
theorem ext_norm_bound (hΩ : ∀ g : SL(2, ℝ), Measurable fun x : Ω => g • x)
    (Good : Measure Ω → Prop) (hGood_prob : ∀ ρ, Good ρ → IsProbabilityMeasure ρ)
    (hGood_map : ∀ ρ, Good ρ → ∀ s : ℕ, Good (ρ.map fun x => SL2.aSL (-(s : ℝ)) • x))
    (Λ : ℕ → ℝ) (hΛ : ∀ b, 0 ≤ Λ b) (hnorm : R.NormRates Good Λ) (hstep : R.StepTails Good)
    {i : ℕ} (hi : i ≤ d + r) {ε : ℝ} (hε : 0 < ε) :
    ∃ C' c' : ℝ, 0 < c' ∧ ∀ (j : ℕ) (ρ : Measure Ω), Good ρ →
      ρ.real {x | ε * j <
        |Real.log (extNormSq i (R.M (SL2.aSL (-(j : ℝ))) x)) / 2 - j * relRate Λ d r i|} ≤
        C' * Real.exp (-c' * j) := by
  obtain ⟨b, hbd, hbi, hir, hrate⟩ := exists_eq_relRate (Λ := Λ) hi
  have hdet : R.DetBound Λ i
      (fun j x => Real.log (extNormSq i (R.M (SL2.aSL (-(j : ℝ))) x)) / 2)
      (relRate Λ d r i) := R.exists_abs_log_extNormSq_M_le Λ hΛ hbd hbi hir hrate
  exact R.ext_norm_bound_aux hΩ Good hGood_prob hGood_map hnorm hstep _ _ hdet hε

/-- **Lemma 5.5 (relative exterior norms)**, forward direction: the same bound for the inverse
transport `M (a_j, a_{-j} x) = M (a_{-j}, x)⁻¹`.  No further hypothesis is needed. -/
theorem ext_norm_bound_inv (hΩ : ∀ g : SL(2, ℝ), Measurable fun x : Ω => g • x)
    (Good : Measure Ω → Prop) (hGood_prob : ∀ ρ, Good ρ → IsProbabilityMeasure ρ)
    (hGood_map : ∀ ρ, Good ρ → ∀ s : ℕ, Good (ρ.map fun x => SL2.aSL (-(s : ℝ)) • x))
    (Λ : ℕ → ℝ) (hΛ : ∀ b, 0 ≤ Λ b) (hnorm : R.NormRates Good Λ) (hstep : R.StepTails Good)
    {i : ℕ} (hi : i ≤ d + r) {ε : ℝ} (hε : 0 < ε) :
    ∃ C' c' : ℝ, 0 < c' ∧ ∀ (j : ℕ) (ρ : Measure Ω), Good ρ →
      ρ.real {x | ε * j <
        |Real.log (extNormSq i (R.M (SL2.aSL j) (SL2.aSL (-(j : ℝ)) • x))) / 2 -
          j * relRate Λ d r i|} ≤ C' * Real.exp (-c' * j) := by
  obtain ⟨b, hbd, hbi, hir, hrate⟩ := exists_eq_relRate (Λ := Λ) hi
  have hdet : R.DetBound Λ i
      (fun j x => Real.log (extNormSq i (R.M (SL2.aSL j) (SL2.aSL (-(j : ℝ)) • x))) / 2)
      (relRate Λ d r i) := R.exists_abs_log_extNormSq_M_inv_le Λ hΛ hbd hbi hir hrate
  exact R.ext_norm_bound_aux hΩ Good hGood_prob hGood_map hnorm hstep _ _ hdet hε

/-! ### Lemma 5.6, abstract form -/

/-- **Lemma 5.6 (contraction), abstract form**: if `Λ 1 < 1` (and `Λ 0 < 1`), then
`e^{-l} ‖M(a_{-l}, x)‖ ≤ e^{-δ l}` outside probability `C e^{-cl}`. -/
theorem ext_norm_one_contraction (hΩ : ∀ g : SL(2, ℝ), Measurable fun x : Ω => g • x)
    (Good : Measure Ω → Prop) (hGood_prob : ∀ ρ, Good ρ → IsProbabilityMeasure ρ)
    (hGood_map : ∀ ρ, Good ρ → ∀ s : ℕ, Good (ρ.map fun x => SL2.aSL (-(s : ℝ)) • x))
    (Λ : ℕ → ℝ) (hΛ : ∀ b, 0 ≤ Λ b) (hnorm : R.NormRates Good Λ) (hstep : R.StepTails Good)
    (hΛ0 : Λ 0 < 1) (hΛ1 : Λ 1 < 1) (hdr : 1 ≤ d + r) :
    ∃ δ C' c' : ℝ, 0 < δ ∧ 0 < c' ∧ ∀ (l : ℕ) (ρ : Measure Ω), Good ρ →
      ρ.real {x | Real.exp ((1 - δ) * l) <
        Real.sqrt (extNormSq 1 (R.M (SL2.aSL (-(l : ℝ))) x))} ≤ C' * Real.exp (-c' * l) := by
  obtain ⟨b, hbd, hbi, hir, hrate⟩ := exists_eq_relRate (Λ := Λ) (i := 1) hdr
  have hMr : relRate Λ d r 1 < 1 := by
    rw [hrate]
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hbi with rfl | rfl
    · exact hΛ0
    · exact hΛ1
  obtain ⟨ε, hεdef⟩ : ∃ ε : ℝ, ε = (1 - relRate Λ d r 1) / 3 := ⟨_, rfl⟩
  have hε : 0 < ε := by rw [hεdef]; linarith
  obtain ⟨C', c', hc', h⟩ :=
    R.ext_norm_bound hΩ Good hGood_prob hGood_map Λ hΛ hnorm hstep hdr hε
  refine ⟨ε, C', c', hε, hc', fun l ρ hρ => ?_⟩
  have := hGood_prob ρ hρ
  refine (measureReal_mono ?_ (measure_ne_top _ _)).trans (h l ρ hρ)
  intro x hx
  have hx' : Real.exp ((1 - ε) * l) <
    Real.sqrt (extNormSq 1 (R.M (SL2.aSL (-(l : ℝ))) x)) := hx
  have hs : 0 < Real.sqrt (extNormSq 1 (R.M (SL2.aSL (-(l : ℝ))) x)) :=
    (Real.exp_pos _).trans hx'
  have hE := Real.sqrt_pos.1 hs
  have hlog := (Real.lt_log_iff_exp_lt hs).2 hx'
  rw [Real.log_sqrt hE.le] at hlog
  have hl0 : (0 : ℝ) ≤ l := Nat.cast_nonneg l
  have h1 : 1 - relRate Λ d r 1 = 3 * ε := by rw [hεdef]; ring
  have h3 : (1 - relRate Λ d r 1) * l = 3 * ε * l := by rw [h1]
  have h4 := mul_nonneg hε.le hl0
  change ε * l < |Real.log (extNormSq 1 (R.M (SL2.aSL (-(l : ℝ))) x)) / 2 -
    l * relRate Λ d r 1|
  refine lt_of_lt_of_le ?_ (le_abs_self _)
  linarith

end RelCocycle

end RationalBilliards
