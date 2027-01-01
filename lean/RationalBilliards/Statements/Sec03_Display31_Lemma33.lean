/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec03_Simplicity.TwoFlagsWithoutHull
import RationalBilliards.Statements.SmallStatements

/-!
# The display (3.1) and Lemma 3.3, for exponents of every multiplicity

* `eq_3_1_flagPair` (tex 1146–1181): the two projections of one measure on `ℙ(E^λ)` correspond
  under `T(F, F')`;
* `lemma_3_3` (tex 1196–1199): the decorated flags `(F, κ)` and `(F', β)` are equivariant under the
  upper and the lower triangular group;
* `flagPairSetup_exists`: the hypotheses of the two statements can be satisfied for every
  multiplicity `k ≥ 1`.

`Sat21.eq_3_1` and `SimplicitySetup.κ_tri`, `SimplicitySetup.β_tri` say the same for a
`SimplicitySetup`.  That structure contains the hull property, from which Section 3 derives `k ≤ 1`;
so for `k ≥ 2` it has no instance, and those forms are only steps of the proof by
contradiction.  The statements here do not have this defect.

**They ask more than the paper.**  In the paper the bundle is the balanced part `B` of the Hodge
bundle of an orbit closure, `F` and `F'` are its growth filtrations for an exponent `λ`, and tex
1183–1195 proves that they are equivariant and that the quotient cocycles are bounded and have a
single exponent.  Here the bundle is any symplectic cocycle over `SL(2, ℝ)`, and these properties of
the two families of isotropic flags are fields of `FlagPairSetup`, that is hypotheses.  The
statement of the paper, for an exponent of `B` and with these properties proved, is
`Setting.lemma_3_3` in `Statements/Sec03_Lemma33_ExponentOfB.lean`.

No `sorry`, no axiom.
-/

open MeasureTheory Filter Topology Matrix
open scoped MatrixGroups

namespace RationalBilliards
namespace Sat21

variable {N m k : ℕ} {Ω : Type*} [MeasurableSpace Ω] [MulAction SL(2, ℝ) Ω]

/-- **(3.1)** (tex 1146–1181), `T(F_X, F'_X)_* κ_X = β_X`.  `S` consists of the objects of Sections
3.2 and 3.3 (`FlagPairSetup`): a symplectic cocycle, the backward flag `F = (H ⊂ L)` with the
frame `Φ = (h | l)`, the forward flag `F' = (H' ⊂ L')` with the frame `Φ' = (h' | l')`,
`dim H = m`, `dim L / H = k`, and the family `κ`.

For almost every `X`: `E = L ∩ (H')^⊥`, which is the summand `E^λ`, has a frame `e` in which the
projection to `L/H` is the identity in the frame `l`; let `M` be the matrix of the projection
`E → (L'/H')^*`, `v ↦ Ω(v, ·)`.  Then `κ_X` and `β_X` are the two projections of one probability
measure on `ℙ(E^λ)`: this measure is, in the frame `e`, the measure `κ_X`, and
`β_X = M_* κ_X`.  The composition of the second projection with the inverse of the first is
`T(F_X, F'_X)`, whose matrix is `τ` up to transposition and a factor that is not zero;
so `β_X = T(F_X, F'_X)_* κ_X`.

Differences from the paper: measures on a projective space are written as antipodally symmetric
measures on the unit sphere, and the family on `ℙ(E^λ)` is given by its first projection `κ` (the
projection is an isomorphism, so this is no restriction).  In Lean `β` is **defined** by (3.1), as
`τ^T_* κ` (`FlagPairSetup.β`), so the last clause is the definition; the content is the clause
before it, with the matrix `M` of the projection of `E^λ`.  The flags and their transversality are
hypotheses here; they are proved in `Setting.lemma_3_3`. -/
theorem eq_3_1_flagPair (S : FlagPairSetup Ω N m k) :
    ∀ᵐ x ∂S.μ, ∃ (e : Matrix (Fin N) (Fin k) ℝ) (Y : Matrix (Fin m) (Fin k) ℝ)
        (M : Matrix (Fin k) (Fin k) ℝ),
      Function.Injective e.mulVec ∧
      (∀ v : Fin N → ℝ, (∃ c, v = e *ᵥ c) ↔
        (∃ w, v = S.Φ x *ᵥ w) ∧ ∀ i : Fin m, v ⬝ᵥ S.J *ᵥ (S.Φ' x).col (Sum.inl i) = 0) ∧
      e = S.Φ x * Matrix.fromRows Y 1 ∧
      (∀ (c : Fin k → ℝ) (j : Fin k),
        (M *ᵥ c) j = (e *ᵥ c) ⬝ᵥ S.J *ᵥ (S.Φ' x).col (Sum.inr j)) ∧
      IsUnit M.det ∧
      (∃ c : ℝ, c ≠ 0 ∧ (S.τ x).transpose = c • M) ∧
      IsProbabilityMeasure (S.κ x) ∧
      S.β x = (S.κ x).map (sphAct M) ∧ S.β x = (S.κ x).map (sphAct (S.τ x).transpose) := by
  filter_upwards [S.transverse] with x hx
  obtain ⟨e, Y, M, h1, h2, h3, h4, h5⟩ :=
    exists_frame_two_projections S.J (S.Φ x) (S.Φ' x) (S.Φ_inj x) hx.1
  have hτ : (S.τ x).transpose = (gram S.J (S.Φ x) (S.Φ' x)).toBlocks₁₁.det • M := h5.symm
  have hM : IsUnit M.det := by
    have h6 := hx.2
    rw [← Matrix.det_transpose, ← h5, Matrix.det_smul] at h6
    exact isUnit_of_mul_isUnit_right h6
  refine ⟨e, Y, M, h1, h2, h3, h4, hM, ⟨_, hx.1.ne_zero, hτ⟩, inferInstance, ?_, rfl⟩
  rw [FlagPairSetup.β, hτ, map_sphAct_smul (S.κ_symm x) hx.1.ne_zero hM]

/-- **Lemma 3.3** (tex 1196–1199): "The decorated flags `(F, κ)` and `(F', β)` are equivariant under
the full upper and lower triangular groups, respectively, including the center."

For every upper triangular `g` and almost every `X`: `A(g, X)` maps the flag `F_X` to `F_{gX}`
(`frameChange gh y gl` is an invertible change of frame that preserves `H ⊂ L`), and the induced
map `D(g, X)` of `L/H` maps `κ_X` to `κ_{gX}`.  For every lower triangular `g` the same for `F'`
and `β`, with the induced map `E'(g, X) = (D'(g, X)⁻¹)ᵀ` of `(L'/H')^*`.

**General form, which asks more than the paper**: the equivariance of the flags `F`, `F'` under the
one-parameter groups and `-1`, that is the half of the lemma about the undecorated flags, is a
hypothesis (fields `Φ_a`, `Φ_u`, `Φ_neg`, `Φ'_a`, `Φ'_ubar`, `Φ'_neg`), and so are the bounds and
the single exponent of the quotient cocycles and the transversality.  What is proved here is the
equivariance of `κ` and `β`.  For the Oseledets flags of an exponent of `B` all of it is proved:
`Setting.lemma_3_3` (`Statements/Sec03_Lemma33_ExponentOfB.lean`). -/
theorem lemma_3_3 (S : FlagPairSetup Ω N m k) :
    (∀ g : SL(2, ℝ), g.1 1 0 = 0 → ∀ᵐ x ∂S.μ,
      (∃ gh y, IsUnit (gh : Matrix (Fin m) (Fin m) ℝ).det ∧ IsUnit (S.D g x).det ∧
        S.A g x * S.Φ x = S.Φ (g • x) * frameChange gh y (S.D g x)) ∧
      (S.κ x).map (sphAct (S.D g x)) = S.κ (g • x)) ∧
    (∀ g : SL(2, ℝ), g.1 0 1 = 0 → ∀ᵐ x ∂S.μ,
      (∃ gh y, IsUnit (gh : Matrix (Fin m) (Fin m) ℝ).det ∧ IsUnit (S.D' g x).det ∧
        S.A g x * S.Φ' x = S.Φ' (g • x) * frameChange gh y (S.D' g x)) ∧
      (S.β x).map (sphAct ((S.D' g x)⁻¹).transpose) = S.β (g • x)) := by
  refine ⟨fun g hg => ?_, fun g hg => ?_⟩
  · filter_upwards [S.κ_tri g hg, S.reg_ae] with x h1 hx
    obtain ⟨gh, y, h2, h3⟩ := S.A_mul_Φ g hg x hx
    exact ⟨⟨gh, y, h2, S.D_det g hg x, h3⟩, h1⟩
  · filter_upwards [S.β_tri g hg, S.reg'_ae] with x h1 hx
    obtain ⟨gh, y, h2, h3⟩ := S.A_mul_Φ' g hg x hx
    exact ⟨⟨gh, y, h2, S.D'_det g hg x, h3⟩, h1⟩

/-- **The two statements are not empty**: for every `k ≥ 1` there is a `FlagPairSetup` in which
`L/H` has dimension `k`, over a point; and so over every probability space with a measure
preserving action (`FlagPairSetup.tensor`).  The exponent is `1`, with multiplicity `k`. -/
theorem flagPairSetup_exists {k : ℕ} (hk : 1 ≤ k) :
    Nonempty (FlagPairSetup PUnit (k + k) 0 k) := by
  have h : ‖(Pi.single ⟨0, hk⟩ 1 : Fin k → ℝ)‖ = 1 := by rw [Pi.norm_single, norm_one]
  exact ⟨FlagPairSetup.tensor (Measure.dirac PUnit.unit) inferInstance
    (fun g => MeasurePreserving.id _) measurable_const measurable_const measurable_const k
    ⟨_, by simpa using h⟩⟩

end Sat21
end RationalBilliards
