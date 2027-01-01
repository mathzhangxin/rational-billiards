/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Basic.FiniteEntropy
import RationalBilliards.Sec03_Simplicity.InvarianceDefs

/-!
# The invariance lemma (Lemma 3.2): the information quantities

Notation of `Sec03_Simplicity/InvarianceDefs.lean`.  For a finite measurable partition `𝒟 : Y → Fin
n` and a block
length `b`, the proof of Lemma 3.2 uses the following conditional mutual informations, computed
under the conditional law `S.kap x` of `(s, v)` given `X = x`:

* `S.info0 b 𝒟 x = I(⌊2^b s⌋ ; 𝒟(v))` — its integral over `x` is the number
  `c = I(⌊2^b s⌋ ; 𝒟(v) | X)` of the paper;
* `S.infoD b 𝒟 j x = I(J_j ; 𝒟(v_j) | p)` — `J_j` the block of `b` digits of `s` after the first
  `j` digits `p`, and `v_j = D(d_{t_j} h_p, x) v`;
* `S.infoW b W j x = I(J_j ; W(v) | p)` for a second finite partition `W`.

`bdry 𝒟 ρ` is the set of points within distance `ρ` of another cell of `𝒟` (the
`ρ`-neighbourhood of the partition boundary).
-/

open MeasureTheory ProbabilityTheory

namespace RationalBilliards

variable {Y : Type*} [MetricSpace Y]

/-- The points of `Y` that are within distance `ρ` of the complement of their own cell. -/
def bdry {n : ℕ} (𝒟 : Y → Fin n) (ρ : ℝ) : Set Y :=
  ⋃ i : Fin n, 𝒟 ⁻¹' {i} ∩ Metric.cthickening ρ (𝒟 ⁻¹' {i})ᶜ

namespace InvarianceSetup

variable {Ω : Type*} [MeasurableSpace Ω] [MeasurableSpace Y] (S : InvarianceSetup Ω Y)

/-- `I(⌊2^b s⌋ ; 𝒟(v))` under the conditional law of `(s, v)` given `X = x`. -/
noncomputable def info0 (b : ℕ) {n : ℕ} (𝒟 : Y → Fin n) (x : Ω) : ℝ :=
  cmi (S.kap x) (fun p : ℝ × Y => dig b 0 p.1) (fun p : ℝ × Y => 𝒟 p.2) (fun _ => ())

/-- `I(J_j ; 𝒟(v_j) | p)` under the conditional law of `(s, v)` given `X = x`. -/
noncomputable def infoD (b : ℕ) {n : ℕ} (𝒟 : Y → Fin n) (j : ℕ) (x : Ω) : ℝ :=
  cmi (S.kap x) (fun p : ℝ × Y => dig b j p.1) (fun p : ℝ × Y => 𝒟 (S.vj j x p.1 p.2))
    (fun p : ℝ × Y => pref j p.1)

/-- `I(J_j ; W(v) | p)` under the conditional law of `(s, v)` given `X = x`. -/
noncomputable def infoW (b : ℕ) {L : ℕ} (W : Y → Fin L) (j : ℕ) (x : Ω) : ℝ :=
  cmi (S.kap x) (fun p : ℝ × Y => dig b j p.1) (fun p : ℝ × Y => W p.2)
    (fun p : ℝ × Y => pref j p.1)

end InvarianceSetup

end RationalBilliards
