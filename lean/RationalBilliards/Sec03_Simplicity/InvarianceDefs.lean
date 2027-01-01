/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Probability.Kernel.Composition.MeasureCompProd
import Mathlib.Probability.Kernel.Composition.Prod

/-!
# The invariance lemma (Lemma 3.2): setting and definitions

Lemma 3.2 of the paper concerns a probability space `(Ω, μ)` with a measure-preserving diagonal
flow `d_t` and a measure-preserving one-parameter group `h_s` such that
`d_t h_s d_{-t} = h_{e^{2t} s}`, a measurable bundle with a cocycle over these actions, and a
measurable family of probability measures `ν_X` on the projectivized fibres that is equivariant
under `d_t`.  If the cocycle is uniformly bounded along `h_s`, `0 ≤ s ≤ 1`, and has subexponential
growth along `d_t`, then `ν` is equivariant under `h_s`.

The proof only uses the action on the projectivized fibres through its Lipschitz constants, so we
formalize it for a cocycle of Lipschitz maps of a compact metric space `Y` whose covering numbers
grow polynomially (`Y = ℙ(ℝ^q)` in the paper): see `InvarianceSetup`.

* The fibre maps over `d_t` and `h_s` are `φd t x`, `φh s x : Y → Y` (from the fibre at `x` to the
  fibre at `d t x`, resp. `h s x`), satisfying the cocycle identities for all points.  (An
  identity valid on an invariant measurable set of full measure reduces to this case by
  restricting `Ω`.)
* `K` bounds the Lipschitz constants of `φh s x`, `0 ≤ s ≤ 1`; the Lipschitz constant of
  `φd (t_j) x` at the times `t_j = (j/2) log 2` is at most `exp (Ld j x)` with `Ld j x = o(j)`
  almost surely.
* `ν` is equivariant under `d` at the times `t_j`, almost everywhere.

The objects of the proof:

* `S.ψ s x = (φh s x)⁻¹ = φh (-s) (h s x)`;
* `S.mker (x, s) = (S.ψ s x)_* ν_{h_s x}` — the measure `D(h_s, X)^{-1}_* ν_{h_s X}` of the paper;
* `S.kap x` — the joint law of `(s, v)` given `X = x`: `s` uniform on `[0, 1)` and `v` drawn
  from `S.mker (x, s)`;
* `S.mbar` — the law of `v`;
* `pref j s = ⌊2^j s⌋` and `dig b j s` — the first `j` binary digits of `s` and the next block of
  `b` digits; `pval j s = 2^{-j} ⌊2^j s⌋`;
* `S.vj j x s v = D(d_{t_j} h_p, x) v`, `p = pval j s`.
-/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal

namespace RationalBilliards

/-- The times `t_j = (j/2) log 2`, for which `e^{2 t_j} = 2^j`. -/
noncomputable def tj (j : ℕ) : ℝ := j * Real.log 2 / 2

lemma exp_two_mul_tj (j : ℕ) : Real.exp (2 * tj j) = 2 ^ j := by
  unfold tj
  rw [show 2 * ((j : ℝ) * Real.log 2 / 2) = (j : ℝ) * Real.log 2 by ring, Real.exp_natCast_mul,
    Real.exp_log (by norm_num)]

/-- The setting of the invariance lemma. -/
structure InvarianceSetup (Ω Y : Type*) [MeasurableSpace Ω] [MetricSpace Y] [MeasurableSpace Y]
    where
  /-- the base probability measure -/
  μ : Measure Ω
  prob : IsProbabilityMeasure μ
  /-- the diagonal flow -/
  d : ℝ → Ω → Ω
  /-- the unipotent flow -/
  h : ℝ → Ω → Ω
  d_pres : ∀ t, MeasurePreserving (d t) μ μ
  d_zero : ∀ x, d 0 x = x
  d_add : ∀ t t' x, d (t + t') x = d t (d t' x)
  h_meas : Measurable fun p : ℝ × Ω => h p.1 p.2
  h_pres : ∀ s, MeasurePreserving (h s) μ μ
  h_zero : ∀ x, h 0 x = x
  h_add : ∀ s s' x, h (s + s') x = h s (h s' x)
  comm : ∀ t s x, d t (h s x) = h (Real.exp (2 * t) * s) (d t x)
  /-- the fibre maps over the diagonal flow -/
  φd : ℝ → Ω → Y → Y
  /-- the fibre maps over the unipotent flow -/
  φh : ℝ → Ω → Y → Y
  φd_meas : ∀ t, Measurable fun p : Ω × Y => φd t p.1 p.2
  φh_meas : Measurable fun p : ℝ × Ω × Y => φh p.1 p.2.1 p.2.2
  φh_zero : ∀ x y, φh 0 x y = y
  φh_add : ∀ s s' x y, φh (s + s') x y = φh s (h s' x) (φh s' x y)
  φ_comm : ∀ t s x y, φd t (h s x) (φh s x y) = φh (Real.exp (2 * t) * s) (d t x) (φd t x y)
  /-- the Lipschitz bound along the unipotent flow -/
  K : ℝ≥0
  φh_lip : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ x, LipschitzWith K (φh s x)
  /-- logarithmic Lipschitz bounds along the diagonal flow at the times `t_j` -/
  Ld : ℕ → Ω → ℝ
  Ld_meas : ∀ j, Measurable (Ld j)
  φd_lip : ∀ j x, LipschitzWith (Real.toNNReal (Real.exp (Ld j x))) (φd (tj j) x)
  Ld_sub : ∀ᵐ x ∂μ, Tendsto (fun j : ℕ => Ld j x / j) atTop (𝓝 0)
  /-- the family of probability measures on the fibres -/
  ν : Kernel Ω Y
  markov : IsMarkovKernel ν
  ν_equiv : ∀ j : ℕ, ∀ᵐ x ∂μ, (ν x).map (φd (tj j) x) = ν (d (tj j) x)

attribute [instance] InvarianceSetup.prob InvarianceSetup.markov

/-- The first `j` binary digits of `s ∈ [0, 1)`, as the integer `⌊2^j s⌋`. -/
noncomputable def pref (j : ℕ) (s : ℝ) : Fin (2 ^ j) :=
  ⟨⌊(2 : ℝ) ^ j * s⌋₊ % 2 ^ j, Nat.mod_lt _ (by positivity)⟩

/-- The block of `b` binary digits of `s ∈ [0, 1)` after the first `j` digits. -/
noncomputable def dig (b j : ℕ) (s : ℝ) : Fin (2 ^ b) :=
  ⟨⌊(2 : ℝ) ^ (j + b) * s⌋₊ % 2 ^ b, Nat.mod_lt _ (by positivity)⟩

/-- The dyadic number `2^{-j} ⌊2^j s⌋`. -/
noncomputable def pval (j : ℕ) (s : ℝ) : ℝ := (pref j s : ℕ) / 2 ^ j

/-- The uniform distribution on `[0, 1)`. -/
noncomputable def lam : Measure ℝ := volume.restrict (Set.Ico 0 1)

instance : IsProbabilityMeasure lam := ⟨by simp [lam]⟩

namespace InvarianceSetup

variable {Ω Y : Type*} [MeasurableSpace Ω] [MetricSpace Y] [MeasurableSpace Y]
  (S : InvarianceSetup Ω Y)

/-- The inverse of `φh s x`, a map from the fibre at `h s x` to the fibre at `x`. -/
def ψ (s : ℝ) (x : Ω) (y : Y) : Y := S.φh (-s) (S.h s x) y

lemma h_neg (s : ℝ) (x : Ω) : S.h (-s) (S.h s x) = x := by
  rw [← S.h_add, neg_add_cancel, S.h_zero]

lemma h_neg' (s : ℝ) (x : Ω) : S.h s (S.h (-s) x) = x := by
  rw [← S.h_add, add_neg_cancel, S.h_zero]

lemma ψ_φh (s : ℝ) (x : Ω) (y : Y) : S.ψ s x (S.φh s x y) = y := by
  unfold ψ
  rw [← S.φh_add, neg_add_cancel, S.φh_zero]

lemma φh_ψ (s : ℝ) (x : Ω) (y : Y) : S.φh s x (S.ψ s x y) = y := by
  unfold ψ
  have := S.φh_add s (-s) (S.h s x) y
  rw [add_neg_cancel, S.φh_zero, S.h_neg] at this
  exact this.symm

lemma measurable_h (s : ℝ) : Measurable (S.h s) :=
  S.h_meas.comp (measurable_const.prodMk measurable_id)

lemma measurable_φh (s : ℝ) (x : Ω) : Measurable (S.φh s x) :=
  S.φh_meas.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))

lemma measurable_φd (t : ℝ) (x : Ω) : Measurable (S.φd t x) :=
  (S.φd_meas t).comp (measurable_const.prodMk measurable_id)

lemma measurable_ψ_uncurry :
    Measurable fun q : (Ω × ℝ) × Y => S.ψ q.1.2 q.1.1 q.2 := by
  unfold ψ
  have h1 : Measurable fun q : (Ω × ℝ) × Y => (-q.1.2, S.h q.1.2 q.1.1, q.2) :=
    (measurable_fst.snd.neg).prodMk
      ((S.h_meas.comp (measurable_fst.snd.prodMk measurable_fst.fst)).prodMk measurable_snd)
  exact S.φh_meas.comp h1

lemma measurable_ψ (s : ℝ) (x : Ω) : Measurable (S.ψ s x) :=
  S.measurable_φh _ _

/-- The kernel `(x, s) ↦ (ψ s x)_* ν_{h_s x}`: the conditional law of `v` given `(X, s)`. -/
noncomputable def mker : Kernel (Ω × ℝ) Y :=
  (Kernel.id ×ₖ S.ν.comap (fun p : Ω × ℝ => S.h p.2 p.1)
    (S.h_meas.comp (measurable_snd.prodMk measurable_fst))).map
    fun q : (Ω × ℝ) × Y => S.ψ q.1.2 q.1.1 q.2

lemma mker_apply (x : Ω) (s : ℝ) : S.mker (x, s) = (S.ν (S.h s x)).map (S.ψ s x) := by
  unfold mker
  rw [Kernel.map_apply _ S.measurable_ψ_uncurry, Kernel.prod_apply, Kernel.id_apply,
    Kernel.comap_apply, Measure.dirac_prod, Measure.map_map S.measurable_ψ_uncurry
      measurable_prodMk_left]
  rfl

instance : IsMarkovKernel S.mker := by
  unfold mker
  exact Kernel.IsMarkovKernel.map _ S.measurable_ψ_uncurry

/-- The joint law of `(s, v)` given `X = x`: `s` is uniform on `[0, 1)` and, given `s`, `v` has
the law `S.mker (x, s)`. -/
noncomputable def kap : Kernel Ω (ℝ × Y) := Kernel.const Ω lam ⊗ₖ S.mker

instance : IsMarkovKernel S.kap := by unfold kap; infer_instance

/-- The law of `v`. -/
noncomputable def mbar : Measure Y := (S.μ ⊗ₘ S.kap).map fun p : Ω × ℝ × Y => p.2.2

/-- The transported point `v_j = D(d_{t_j} h_p, x) v`, where `p = 2^{-j} ⌊2^j s⌋`. -/
noncomputable def vj (j : ℕ) (x : Ω) (s : ℝ) (v : Y) : Y :=
  S.φd (tj j) (S.h (pval j s) x) (S.φh (pval j s) x v)

end InvarianceSetup

end RationalBilliards
