/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import Mathlib.Probability.ProductMeasure

/-!
# Section 4.2: a bounded random walk and its additive functionals (definitions)

The proof of the growth lemma (Lemma 4.2) runs a random walk with independent steps on the
bundle of `l`-planes: a state `z` moves to `T s z` (in the paper `a_1 u_s z`), with `s` drawn
from a fixed probability measure `σ` (uniform on `[-2, 2]`).  The quantity to be controlled is
an additive functional `∑_{j<N} φ (s_j) (Z_j)` (the logarithmic volume increments).  The proof
is a large deviation argument: if exponential concentration around `Λ` fails, the occupation
measures conditioned on the deviation have a stationary limit, which avoids the proper loci by
the height functions, and on which the mean increment is not `Λ`.

This file contains the definitions for the abstract form of that argument:

* `walk T j s z`: the state after `j` steps driven by the sequence `s : ℕ → S`;
* `walkSum T φ N s z = ∑_{j<N} φ (s j) (walk T j s z)`;
* `WalkSetup Z S ι`: the walk, a bounded continuous increment `φ`, and height functions
  `f a` (`a : ι`) that are lower semicontinuous, one of them proper, each satisfying a drift
  inequality `P^m f ≤ f / 4 + B`;
* `WalkSetup.IsStationary ν`: `ν P = ν`.
-/

open MeasureTheory
open scoped ENNReal

namespace RationalBilliards

/-- The state after `j` steps of the walk driven by `s`, started at `z`. -/
def walk {Z S : Type*} (T : S → Z → Z) : ℕ → (ℕ → S) → Z → Z
  | 0, _, z => z
  | j + 1, s, z => T (s j) (walk T j s z)

/-- The additive functional `∑_{j<N} φ (s_j) (Z_j)` of the walk. -/
def walkSum {Z S : Type*} (T : S → Z → Z) (φ : S → Z → ℝ) (N : ℕ) (s : ℕ → S) (z : Z) : ℝ :=
  ∑ j ∈ Finset.range N, φ (s j) (walk T j s z)

/-- The data of the bounded walk of Section 4.2 in abstract form. -/
structure WalkSetup (Z S ι : Type*) [MetricSpace Z] [SecondCountableTopology Z]
    [MeasurableSpace Z] [BorelSpace Z] [TopologicalSpace S] [SecondCountableTopology S]
    [MeasurableSpace S] [BorelSpace S] where
  /-- the distribution of one step -/
  σ : Measure S
  prob : IsProbabilityMeasure σ
  /-- the action of one step -/
  T : S → Z → Z
  T_cont : Continuous fun p : S × Z => T p.1 p.2
  /-- the increment of the additive functional -/
  φ : S → Z → ℝ
  φ_cont : Continuous fun p : S × Z => φ p.1 p.2
  /-- a bound for the increments -/
  Cφ : ℝ
  φ_bdd : ∀ s z, |φ s z| ≤ Cφ
  /-- the height functions -/
  f : ι → Z → ℝ≥0∞
  f_lsc : ∀ (a : ι) (L : ℝ≥0∞), IsOpen {z | L < f a z}
  /-- the index of a proper height function -/
  a₀ : ι
  f_proper : ∀ L : ℝ≥0∞, L ≠ ∞ → IsCompact {z | f a₀ z ≤ L}
  /-- the drift inequality `P^m f ≤ f / 4 + B` -/
  drift : ∀ a : ι, ∃ m : ℕ, 1 ≤ m ∧ ∃ B : ℝ≥0∞, B ≠ ∞ ∧ ∀ z : Z,
    ∫⁻ s, f a (walk T m s z) ∂(Measure.infinitePi fun _ : ℕ => σ) ≤ f a z / 4 + B

attribute [instance] WalkSetup.prob

namespace WalkSetup

variable {Z S ι : Type*} [MetricSpace Z] [SecondCountableTopology Z]
  [MeasurableSpace Z] [BorelSpace Z] [TopologicalSpace S] [SecondCountableTopology S]
  [MeasurableSpace S] [BorelSpace S] (W : WalkSetup Z S ι)

/-- The law of the sequence of independent steps. -/
noncomputable def seqMeasure : Measure (ℕ → S) := Measure.infinitePi fun _ : ℕ => W.σ

instance : IsProbabilityMeasure W.seqMeasure := by
  unfold seqMeasure; infer_instance

/-- The joint law of the steps and the starting point, for a starting distribution `ν`. -/
noncomputable def law (ν : Measure Z) : Measure ((ℕ → S) × Z) := W.seqMeasure.prod ν

/-- The one-step conditional mean of the increment. -/
noncomputable def D₁ (z : Z) : ℝ := ∫ s, W.φ s z ∂W.σ

/-- `ν` is stationary for the walk: `ν P = ν`. -/
def IsStationary (ν : Measure Z) : Prop :=
  (W.σ.prod ν).map (fun p : S × Z => W.T p.1 p.2) = ν

/-- `ν` is admissible for `N` steps with the bounds `Cb`: the mean heights at the first `N`
steps are bounded by `Cb`. -/
def Admissible (Cb : ι → ℝ≥0∞) (N : ℕ) (ν : Measure Z) : Prop :=
  ∀ j ≤ N, ∀ a : ι, ∫⁻ p, W.f a (walk W.T j p.1 p.2) ∂(W.law ν) ≤ Cb a

end WalkSetup

end RationalBilliards
