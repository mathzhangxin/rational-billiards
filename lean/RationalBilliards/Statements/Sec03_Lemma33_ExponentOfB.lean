/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec03_Simplicity.FlagsOfExponent
import RationalBilliards.Statements.Sec03_Display31_Lemma33
import RationalBilliards.Statements.Sec05_Lemma58_Corollary59

/-!
# (3.1) and Lemma 3.3 for the Oseledets flags of an exponent of `B`

`Sat21.eq_3_1_flagPair` and `Sat21.lemma_3_3` are about any two families of flags with the
properties of tex 1146–1195 (`FlagPairSetup`); there the equivariance of the flags, their
transversality and the bounds of the quotient cocycles are premises.  Here is the statement of the
paper: the flags are the growth filtrations of the Kontsevich–Zorich cocycle on the balanced space
`B` of an orbit closure (`Setting`), for an exponent `λ > 0` of `B`, and those properties are proved
(`Sat7.exists_flagFrames`).

* `Setting.flagH`, `flagL`, `flagH'`, `flagL'`: the flags `F = (H ⊂ L)`, `F' = (H' ⊂ L')`;
  `Setting.summand`: the summand `E^λ`;
* `Setting.flags_equivariant`: `F` is equivariant under the upper and `F'` under the lower
  triangular group, at every point (tex 1183–1187);
* `Setting.lemma_3_3`: (3.1) and Lemma 3.3 (tex 1146–1199).

No `sorry`, no axiom of its own.
-/

open MeasureTheory ProbabilityTheory Filter Topology Set Matrix
open scoped MatrixGroups

namespace RationalBilliards
namespace Sat21
namespace Setting

open Dynamics Moduli Sat7

variable {g m : ℕ} {κ : Fin m → ℕ} (S : Setting g κ)

/-- (D) the distinct exponents `χ_i` of `𝒱_a` with their multiplicities `k_i`.  The exponents of `B`
are the `χ_i` other than `±1` (tex 785–793). -/
noncomputable abbrev spec : KZ.Spectrum (g := g) (m := m) (κ := κ) S.P.A S.μ := S.I.kzI.spec

/-- the hypotheses of `lemma_3_3` hold for `λ₁, …, λ_n` when `n > 0`: `λ_l` is one of the `χ_i`, and
`0 < λ_l < 1` for `1 ≤ l ≤ n` -/
theorem exists_spec_eq_lam {l : ℕ} (hl : 0 < l) (h2l : 2 * l ≤ S.dimB) :
    ∃ i : Fin S.spec.p, S.spec.χ i = S.lam l ∧ 0 < S.spec.χ i ∧ S.spec.χ i < 1 := by
  have := S.isProb
  obtain ⟨l, rfl⟩ : ∃ l', l = l' + 1 := ⟨l - 1, by omega⟩
  have hp : l + 1 < S.I.kzI.spec.p := by
    have := S.I.le_p
    have hd : S.dimB = S.I.G.V.N - 2 := rfl
    omega
  have e : S.spec.χ ⟨l + 1, hp⟩ = S.lam (l + 1) := (Sat6.Λ_succ_sub' S.I l hp).symm
  refine ⟨⟨l + 1, hp⟩, e, ?_, ?_⟩
  · rw [e]
    exact sub_pos.2 (Thm18.L57R.Λ_lt_succ S.I (l := l) (by
      have hd : S.dimB = S.I.G.V.N - 2 := rfl
      omega))
  · obtain ⟨h0, h1, -⟩ := S.I.kzI.top
    rw [← h1]
    exact S.spec.χ_anti (Fin.mk_lt_mk.2 (Nat.succ_pos l))

/-- (D) `L = ⊕_{α ≥ λ} E^α` (tex 1150): the vectors of `B` whose backward growth has exponent at
most `-λ` ("the backward growth filtration", tex 1183).  In formulas: `mem_flagL_iff`. -/
noncomputable def flagL (lam : ℝ) (x : unitAreaLocus S.P.A) : Submodule ℝ (Fin S.dimB → ℝ) :=
  bslowSub S.I.G (-lam) x

/-- (D) `H = ⊕_{α > λ} E^α`: the vectors of `B` whose backward growth has an exponent `< -λ` -/
noncomputable def flagH (lam : ℝ) (x : unitAreaLocus S.P.A) : Submodule ℝ (Fin S.dimB → ℝ) :=
  bslowLt S.I.G (-lam) x

/-- (D) `L' = ⊕_{α ≤ -λ} E^α`: the vectors of `B` whose forward growth has exponent at most `-λ` -/
noncomputable def flagL' (lam : ℝ) (x : unitAreaLocus S.P.A) : Submodule ℝ (Fin S.dimB → ℝ) :=
  slowSub S.I.G (-lam) x

/-- (D) `H' = ⊕_{α < -λ} E^α`: the vectors of `B` whose forward growth has an exponent `< -λ` -/
noncomputable def flagH' (lam : ℝ) (x : unitAreaLocus S.P.A) : Submodule ℝ (Fin S.dimB → ℝ) :=
  slowLt S.I.G (-lam) x

/-- (D) the Oseledets summand `E^λ` of `B` (tex 1147): the vectors whose forward growth has exponent
at most `λ` and whose backward growth has exponent at most `-λ` -/
noncomputable def summand (lam : ℝ) (x : unitAreaLocus S.P.A) : Submodule ℝ (Fin S.dimB → ℝ) :=
  slowSub S.I.G lam x ⊓ bslowSub S.I.G (-lam) x

/-- `v ∈ L_x`: `‖A(a_{-t}, x) v‖ ≤ C e^{(-λ + ε) t}` for large `t`, for every `ε > 0`;
`balCocycle` is the cocycle on `B` in Hodge-orthonormal coordinates, so that `eucl` is the Hodge
norm -/
theorem mem_flagL_iff {lam : ℝ} {x : unitAreaLocus S.P.A} {v : Fin S.dimB → ℝ} :
    v ∈ S.flagL lam x ↔ ∀ ε > 0, ∃ C : ℝ, ∀ᶠ t : ℝ in atTop,
      Ruelle79.eucl (S.I.G.balCocycle (SL2.aSL (-t)) x *ᵥ v) ≤ C * Real.exp ((-lam + ε) * t) :=
  mem_bslowSub_iff

/-- `v ∈ L'_x`: `‖A(a_t, x) v‖ ≤ C e^{(-λ + ε) t}` for large `t`, for every `ε > 0` -/
theorem mem_flagL'_iff {lam : ℝ} {x : unitAreaLocus S.P.A} {v : Fin S.dimB → ℝ} :
    v ∈ S.flagL' lam x ↔ ∀ ε > 0, ∃ C : ℝ, ∀ᶠ t : ℝ in atTop,
      Ruelle79.eucl (S.I.G.balCocycle (SL2.aSL t) x *ᵥ v) ≤ C * Real.exp ((-lam + ε) * t) :=
  mem_slowSub_iff

/-- **The equivariance of the flags** (tex 1183–1187): "The backward growth filtration `F` is
equivariant under upper unipotents, by conjugation into a bounded set in backward time and the Hodge
bound.  The forward filtration `F'` is equivariant under lower unipotents".  Here for the full
triangular groups with the center, and at every point. -/
theorem flags_equivariant (lam : ℝ) (h : SL(2, ℝ)) (x : unitAreaLocus S.P.A)
    (v : Fin S.dimB → ℝ) :
    (h.1 1 0 = 0 →
      (S.I.G.balCocycle h x *ᵥ v ∈ S.flagH lam (h • x) ↔ v ∈ S.flagH lam x) ∧
      (S.I.G.balCocycle h x *ᵥ v ∈ S.flagL lam (h • x) ↔ v ∈ S.flagL lam x)) ∧
    (h.1 0 1 = 0 →
      (S.I.G.balCocycle h x *ᵥ v ∈ S.flagH' lam (h • x) ↔ v ∈ S.flagH' lam x) ∧
      (S.I.G.balCocycle h x *ᵥ v ∈ S.flagL' lam (h • x) ↔ v ∈ S.flagL' lam x)) :=
  ⟨fun hh => ⟨mulVec_mem_bslowLt_iff hh, mulVec_mem_bslowSub_iff hh⟩,
    fun hh => ⟨mulVec_mem_slowLt_iff hh, mulVec_mem_slowSub_iff hh⟩⟩

/-- **(3.1) and Lemma 3.3** (tex 1146–1199) for the flags of an exponent `λ = χ_i`, `0 < λ < 1`, of
the cocycle on `B`, of multiplicity `k = k_i`.  `Ω` is the symplectic form of `B` (matrix `Jb`).
There are measurable frames `Φ` of `F = (H ⊂ L)` and `Φ'` of `F' = (H' ⊂ L')`: orthonormal, the
first `m'` columns span `H` (`H'`) and all `m' + k` columns span `L` (`L'`), almost everywhere.
There is a family `κ` as in tex 1168–1177 (`IsDirectionFamily`), that is an `a_t`-equivariant family
of probability measures on `ℙ(E^λ)`, equivariant also under `-1`, read on `ℙ(L/H)`; and for
**every** such family, with `β_x = T(F_x, F'_x)_* κ_x`:

1. (3.1): for almost every `x`, `E^λ = L ∩ (H')^⊥` ("only opposite exponents pair nontrivially"),
   and this space has a frame `e` in which the projection to `L/H` is the identity; `M` is the
   matrix of its projection to `(L'/H')^*`; both are isomorphisms, and `κ_x`, `β_x = M_* κ_x` are
   the two projections of one probability measure on `ℙ(E^λ)`;
2. Lemma 3.3, first half: for every upper triangular `h` and almost every `x`, `A(h, x)` maps
   `F_x` to `F_{hx}`, and the induced map of `L/H` maps `κ_x` to `κ_{hx}`;
3. Lemma 3.3, second half: the same for every lower triangular `h`, `F'` and `β`; the induced map of
   `(L'/H')^*` is the inverse transpose of the one of `L'/H'`.

The matrix `schurAdj` of `T(F, F')` is the pairing of `L/H` and `L'/H'` up to a factor that is not
zero.  Measures on a projective space are written as antipodally symmetric measures on the sphere.

**The case `k > 1` does not occur.**  By Theorem 3.1 every `k_i` is `1`, and then the projective
space is a point and the assertions on `κ`, `β` say nothing.  This is how the paper argues: it
assumes `k > 1` and refutes it.  The proof here does not use Theorem 3.1 or the hull theorem
(`Sat7.exists_flagFrames` has no axiom; the two that `#print axioms` shows come with the object
`S.I`), and does not distinguish `k = 1`; that the assertions have content for `k > 1` is seen in
the general form (`Sat21.lemma_3_3`, with examples for every `k` by `Sat21.flagPairSetup_exists`).
The assertions on the flags have content for `k = 1`. -/
theorem lemma_3_3 (i : Fin S.spec.p) (h0 : 0 < S.spec.χ i) (h1 : S.spec.χ i < 1) :
    ∃ (m' : ℕ) (Φ Φ' : unitAreaLocus S.P.A →
        Matrix (Fin S.dimB) (Fin m' ⊕ Fin (S.spec.k i)) ℝ),
      Measurable Φ ∧ Measurable Φ' ∧
      (∀ᵐ x ∂S.μ, IsFlagFrame (Φ x) (S.flagH (S.spec.χ i) x) (S.flagL (S.spec.χ i) x)) ∧
      (∀ᵐ x ∂S.μ, IsFlagFrame (Φ' x) (S.flagH' (S.spec.χ i) x) (S.flagL' (S.spec.χ i) x)) ∧
      (∃ κ' : Kernel (unitAreaLocus S.P.A) (Sph (S.spec.k i)),
        IsDirectionFamily S.μ S.I.G.balCocycle Φ κ') ∧
      ∀ κ' : Kernel (unitAreaLocus S.P.A) (Sph (S.spec.k i)),
        IsDirectionFamily S.μ S.I.G.balCocycle Φ κ' →
        ∃ β : unitAreaLocus S.P.A → Measure (Sph (S.spec.k i)),
          (∀ x, β x = (κ' x).map (sphAct (schurAdj S.I.G.V.Jb (Φ x) (Φ' x))ᵀ)) ∧
          (∀ᵐ x ∂S.μ, ∃ (e : Matrix (Fin S.dimB) (Fin (S.spec.k i)) ℝ)
            (Y : Matrix (Fin m') (Fin (S.spec.k i)) ℝ)
            (M : Matrix (Fin (S.spec.k i)) (Fin (S.spec.k i)) ℝ),
            Function.Injective e.mulVec ∧
            (∀ v, (∃ c, v = e *ᵥ c) ↔ v ∈ S.summand (S.spec.χ i) x) ∧
            (∀ v, v ∈ S.summand (S.spec.χ i) x ↔ v ∈ S.flagL (S.spec.χ i) x ∧
              ∀ w ∈ S.flagH' (S.spec.χ i) x, v ⬝ᵥ S.I.G.V.Jb *ᵥ w = 0) ∧
            e = Φ x * Matrix.fromRows Y 1 ∧
            (∀ (c : Fin (S.spec.k i) → ℝ) (j : Fin (S.spec.k i)),
              (M *ᵥ c) j = (e *ᵥ c) ⬝ᵥ S.I.G.V.Jb *ᵥ (Φ' x).col (Sum.inr j)) ∧
            IsUnit M.det ∧ β x = (κ' x).map (sphAct M)) ∧
          (∀ h : SL(2, ℝ), h.1 1 0 = 0 → ∀ᵐ x ∂S.μ,
            (∀ v, S.I.G.balCocycle h x *ᵥ v ∈ S.flagH (S.spec.χ i) (h • x) ↔
              v ∈ S.flagH (S.spec.χ i) x) ∧
            (∀ v, S.I.G.balCocycle h x *ᵥ v ∈ S.flagL (S.spec.χ i) (h • x) ↔
              v ∈ S.flagL (S.spec.χ i) x) ∧
            (κ' x).map (sphAct (qCoc (S.I.G.balCocycle h x) (Φ x) (Φ (h • x)))) = κ' (h • x)) ∧
          ∀ h : SL(2, ℝ), h.1 0 1 = 0 → ∀ᵐ x ∂S.μ,
            (∀ v, S.I.G.balCocycle h x *ᵥ v ∈ S.flagH' (S.spec.χ i) (h • x) ↔
              v ∈ S.flagH' (S.spec.χ i) x) ∧
            (∀ v, S.I.G.balCocycle h x *ᵥ v ∈ S.flagL' (S.spec.χ i) (h • x) ↔
              v ∈ S.flagL' (S.spec.χ i) x) ∧
            (β x).map (sphAct ((qCoc (S.I.G.balCocycle h x) (Φ' x) (Φ' (h • x)))⁻¹)ᵀ) =
              β (h • x) := by
  have hc : S.I.G.ChartComparison S.spec :=
    S.T.C.G.chartComparison_of S.spec S.T.hRS (chartInputs S.T.C.G S.T.hprop S.spec)
  obtain ⟨m', Φ, Φ', hm, hm', hf, hf', hE, hex, H⟩ :=
    exists_flagFrames S.T.hMET S.hμ.affine S.I.G S.spec hc i h0 h1
  refine ⟨m', Φ, Φ', hm, hm', hf, hf', hex, fun κ' hκ => ?_⟩
  obtain ⟨P, eμ, eJ, eA, eΦ, eΦ', eκ⟩ := H κ' hκ
  have hβ : ∀ x, P.β x = (κ' x).map (sphAct (schurAdj S.I.G.V.Jb (Φ x) (Φ' x))ᵀ) := fun x => by
    rw [FlagPairSetup.β, FlagPairSetup.τ, eκ, eJ, eΦ, eΦ']
  have h31 := eq_3_1_flagPair P
  obtain ⟨h33, h33'⟩ := Sat21.lemma_3_3 P
  refine ⟨P.β, hβ, ?_, fun h hh => ?_, fun h hh => ?_⟩
  · rw [eμ] at h31
    filter_upwards [h31, hf, hf', hE] with x hx hx1 hx2 hx3
    obtain ⟨e, Y, M, a1, a2, a3, a4, a5, -, -, a8, -⟩ := hx
    rw [eΦ, eJ, eΦ'] at a2
    rw [eJ, eΦ'] at a4
    rw [eΦ] at a3
    rw [eκ] at a8
    refine ⟨e, Y, M, a1, fun v => (a2 v).trans (Iff.trans ?_ (hx3 v).symm), hx3, a3,
      a4, a5, a8⟩
    refine and_congr ?_ ?_
    · rw [← hx1.spanL]
      exact ⟨fun ⟨w, hw⟩ => ⟨w, hw.symm⟩, fun ⟨w, hw⟩ => ⟨w, hw.symm⟩⟩
    · rw [← hx2.spanH]
      constructor
      · rintro hv _ ⟨c, rfl⟩
        have e1 : ((Φ' x).submatrix id Sum.inl).mulVecLin c =
            ∑ j, c j • (Φ' x).col (Sum.inl j) := by
          rw [Matrix.mulVecLin_apply]
          funext a
          simp [Matrix.mulVec, dotProduct, mul_comm]
        rw [e1, Matrix.mulVec_sum, dotProduct_sum]
        refine Finset.sum_eq_zero fun j _ => ?_
        rw [Matrix.mulVec_smul, dotProduct_smul, hv j, smul_zero]
      · intro hv j
        refine hv _ ⟨Pi.single j 1, ?_⟩
        rw [Matrix.mulVecLin_apply, Matrix.mulVec_single_one]
        rfl
  · have h2 := h33 h hh
    have h3 := P.reg_ae
    rw [eμ] at h2 h3
    filter_upwards [h2, h3] with x hx hr
    refine ⟨fun v => ((S.flags_equivariant _ h x v).1 hh).1,
      fun v => ((S.flags_equivariant _ h x v).1 hh).2, ?_⟩
    have h4 := hx.2
    rwa [P.D_of_mem hr, eκ, eA, eΦ] at h4
  · have h2 := h33' h hh
    have h3 := P.reg'_ae
    rw [eμ] at h2 h3
    filter_upwards [h2, h3] with x hx hr
    refine ⟨fun v => ((S.flags_equivariant _ h x v).2 hh).1,
      fun v => ((S.flags_equivariant _ h x v).2 hh).2, ?_⟩
    have h4 := hx.2
    rwa [P.D'_of_mem hr, eA, eΦ'] at h4

end Setting
end Sat21
end RationalBilliards
