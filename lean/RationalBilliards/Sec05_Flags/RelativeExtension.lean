/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec05_Flags.DecayingLift
import RationalBilliards.Sec05_Flags.ExtMat
import RationalBilliards.Strata.Moduli

/-!
# Section 5: the relative extension of the cocycle (setup)

In the harmonic splitting the transport on relative cohomology is triangular,
`(v, z) ↦ (A v, z + C v)` (Section 5.1 of the paper; in the `J` coordinates of Section 5.3 the
shear is `pr_K C`).  `RelCocycle Ω d r` collects the data: the symplectic absolute cocycle `A`
(with the Hodge bound on the unit diagonal steps) and the shear `C`, with the cocycle identity
`C (g h) x = C g (h x) A h x + C h x`.

The probabilistic inputs are formulated for a class `Good` of probability measures on the base
which is stable under push-back by `a_{-s}` (in the paper: the measures `ρ_s`, which are
`U`-invariant with uniformly bounded mean heights):

* `RelCocycle.NormRates Good Λ`: the absolute exterior norms of the backward transport over
  time `N` grow at the rates `Λ b`, with exponentially small exceptional probabilities
  (Lemma 4.2; proved in `PlaneBundle.backward_norm_bound`);
* `RelCocycle.StepTails Good`: the one-step logarithmic norm of the shear has uniform
  exponential tails (the consequence of Lemma 5.2 used in the paper; an input).
-/

open MeasureTheory
open scoped ENNReal MatrixGroups

namespace RationalBilliards

/-- the sum of the absolute values of the entries of a matrix -/
def entrySum {m n : Type*} [Fintype m] [Fintype n] (X : Matrix m n ℝ) : ℝ := ∑ i, ∑ j, |X i j|

lemma entrySum_nonneg {m n : Type*} [Fintype m] [Fintype n] (X : Matrix m n ℝ) :
    0 ≤ entrySum X :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _

lemma abs_le_entrySum {m n : Type*} [Fintype m] [Fintype n] (X : Matrix m n ℝ) (i : m) (j : n) :
    |X i j| ≤ entrySum X := by
  unfold entrySum
  refine le_trans ?_ (Finset.single_le_sum (f := fun i => ∑ j, |X i j|)
    (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ i))
  exact Finset.single_le_sum (f := fun j => |X i j|) (fun _ _ => abs_nonneg _)
    (Finset.mem_univ j)

/-- The relative extension of a symplectic cocycle by a shear. -/
structure RelCocycle (Ω : Type*) [MeasurableSpace Ω] [MulAction SL(2, ℝ) Ω] (d r : ℕ) where
  /-- the absolute cocycle -/
  A : SL(2, ℝ) → Ω → Matrix (Fin d) (Fin d) ℝ
  A_mul : ∀ g h x, A (g * h) x = A g (h • x) * A h x
  A_one : ∀ x, A 1 x = 1
  A_meas : ∀ g, Measurable (A g)
  /-- the symplectic form, compatible with the Euclidean structure -/
  J : Matrix (Fin d) (Fin d) ℝ
  J_orth : J.transpose * J = 1
  A_symp : ∀ g x, (A g x).transpose * J * A g x = J
  /-- the Hodge bound for the unit diagonal step, in every exterior degree -/
  Cu : ℝ
  A_bdd_a : ∀ b : ℕ, ∀ x, extNormSq b (A (SL2.aSL (-1)) x) ≤ Cu
  /-- the shear -/
  C : SL(2, ℝ) → Ω → Matrix (Fin r) (Fin d) ℝ
  C_mul : ∀ g h x, C (g * h) x = C g (h • x) * A h x + C h x
  C_meas : ∀ g, Measurable (C g)

namespace RelCocycle

variable {Ω : Type*} [MeasurableSpace Ω] [MulAction SL(2, ℝ) Ω] {d r : ℕ}

/-- the extended cocycle `[[A, 0], [C, 1]]` -/
def M (R : RelCocycle Ω d r) (g : SL(2, ℝ)) (x : Ω) : Matrix (Fin (d + r)) (Fin (d + r)) ℝ :=
  extMat (R.A g x) (R.C g x)

lemma M_mul (R : RelCocycle Ω d r) (g h : SL(2, ℝ)) (x : Ω) :
    R.M (g * h) x = R.M g (h • x) * R.M h x := by
  unfold M
  rw [extMat_mul, R.A_mul, R.C_mul]

/-- the absolute one-step transports along the backward orbit of `x` -/
noncomputable def stepA (R : RelCocycle Ω d r) (x : Ω) (l : ℕ) : Matrix (Fin d) (Fin d) ℝ :=
  R.A (SL2.aSL (-1)) (SL2.aSL (-(l : ℝ)) • x)

/-- the one-step shears along the backward orbit of `x` -/
noncomputable def stepC (R : RelCocycle Ω d r) (x : Ω) (l : ℕ) : Matrix (Fin r) (Fin d) ℝ :=
  R.C (SL2.aSL (-1)) (SL2.aSL (-(l : ℝ)) • x)

/-- the kernel coordinate of the backward decaying lift of the plane with frame `P` at `x`
(the series (5.3) of the paper) -/
noncomputable def lift (R : RelCocycle Ω d r) (x : Ω) {n : ℕ} (P : Matrix (Fin d) (Fin n) ℝ) :
    Matrix (Fin r) (Fin n) ℝ :=
  kerLift (R.stepA x) (R.stepC x) P

/-- the largest rate `Λ b` over the numbers `b` of absolute slots possible in degree `i` -/
noncomputable def relRate (Λ : ℕ → ℝ) (d r i : ℕ) : ℝ :=
  if h : ((Finset.range (d + 1)).filter fun b => b ≤ i ∧ i - b ≤ r).Nonempty then
    ((Finset.range (d + 1)).filter fun b => b ≤ i ∧ i - b ≤ r).sup' h Λ
  else 0

/-- exponentially small exceptional probabilities for the absolute exterior norms of the
backward transport, uniformly over the class `Good` -/
def NormRates (R : RelCocycle Ω d r) (Good : Measure Ω → Prop) (Λ : ℕ → ℝ) : Prop :=
  ∀ b ≤ d, ∀ ε : ℝ, 0 < ε → ∃ C₀ c₀ : ℝ, 0 < c₀ ∧ ∀ (N : ℕ) (ρ : Measure Ω), Good ρ →
    ρ.real {x | ε * N <
      |Real.log (extNormSq b (R.A (SL2.aSL (-(N : ℝ))) x)) / 2 - N * Λ b|} ≤
      C₀ * Real.exp (-c₀ * N)

/-- uniform exponential tails of the one-step logarithmic norm of the shear -/
def StepTails (R : RelCocycle Ω d r) (Good : Measure Ω → Prop) : Prop :=
  ∃ C₁ c₁ : ℝ, 0 < c₁ ∧ ∀ ρ : Measure Ω, Good ρ → ∀ t : ℝ, 0 ≤ t →
    ρ.real {x | t < Real.log (1 + entrySum (R.C (SL2.aSL (-1)) x))} ≤ C₁ * Real.exp (-c₁ * t)

end RelCocycle

end RationalBilliards
