/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.OrbitClosure.QuotientMapOnM
import RationalBilliards.Statements.Sec13

/-!
# Lemmas 13.1 and 13.2 for the paper's `M̃`

Paper v14, tex 5110–5113: "We write `M̃` for the orbit closure of `X̃`, regarded as the source of
its proper immersion in the stratum as in Section 2, and `μ̃` for the affine probability measure on
`M̃`."  `Statements/Sec13.lean` states the two lemmas for the orbit closure in the finite level
cover of the stratum.  Here `M̃ = Sat22M.MSp P'` is the source of the immersion
(`OrbitClosure/Theorems.lean`), and `H₁(κ) = UStr P.𝔐` is the stratum without names of the
obstacles.

`P` is the surface `X` with at least two obstacles, `P'` a triple cover `X̃` as in Section 13.1
(`hc`).  `n.imm` is the surface at the point `n` of `M̃`.

No `sorry`.  The cited theorem [EMM15, Theorem 2.1] is used for the space `M̃` only.
-/

open MeasureTheory Set Filter Topology Dynamics
open scoped MatrixGroups ENNReal

namespace RationalBilliards
namespace Paper

open Moduli Sec13 Sat13 Sat19 Sat20U Sat21 Sat22M

variable {g m : ℕ} {κ : Fin m → ℕ} {P : StratumPt g κ}
  {P' : StratumPt (upGenus g m) (upOrder κ)}

/-- **Lemma 13.1 (the quotient) on `M̃`** (tex 5117–5128): "Every surface `Ỹ ∈ M̃` has a unique such
group.  The quotient of `Ỹ` by this group, with lengths multiplied by `√3` and with the images of
the zeros as obstacles, is a marked surface `q(Ỹ)`.  The map `q : M̃ → H₁(κ)` is continuous and
`SL(2, ℝ)`-equivariant, and `q(X̃) = X`."  The first sentence of the lemma, on `X̃` alone, is the
first clause of `lemma_13_1`.

The first clause is for every surface `y` of the level cover that is, without names of the zeros,
the surface of a point of `M̃`.  `IsQuotM P P' q` says that `n.imm` is the cyclic triple cover of
`q n`, as in Section 13.1. -/
theorem lemma_13_1_M (hm : 2 ≤ m) (hc : Covers P.𝔐 P'.𝔐 P'.x P.x) :
    (∀ (n : MSp P') (y : unitAreaLocus P'.A), uproj P'.𝔐 y = n.imm →
      UniqueDeckThree (P'.𝔐.α (y : P'.X))) ∧
    (∃! q : MSp P' → UStr P.𝔐, IsQuotM P P' q) ∧
    ∀ q : MSp P' → UStr P.𝔐, IsQuotM P P' q → Continuous q ∧
      (∀ (h : SL(2, ℝ)) (n : MSp P'), q (h • n) = h • q n) ∧
      ∀ n : MSp P', n.imm = uproj P'.𝔐 P'.x → q n = uproj P.𝔐 P.x := by
  have hm0 : Nonempty (Fin m) := ⟨⟨0, P.admissible.2.1⟩⟩
  obtain ⟨μ', hμ'⟩ := exists_affine P' (isOrdinary_up P.admissible.1 hm)
  obtain ⟨q, hq, hu⟩ := exists_unique_quotM hμ' hc
  refine ⟨fun n y hy => ?_, ⟨q, hq, hu⟩, fun q hq =>
    ⟨hq.continuous hμ' hc, hq.equivariant, fun n hn => hq.base hc hn⟩⟩
  obtain ⟨y', z, h1, ⟨π, τ, h2⟩, -⟩ := hq n
  obtain ⟨σ, f, hf⟩ := (uproj_eq_iff P'.𝔐).1 (hy.trans h1.symm)
  exact (h2.deck.conj_perm hf).unique

variable {q : MSp P' → UStr P.𝔐}

/-- **Lemma 13.2 (i) on `M̃`** (tex 5166–5169): "In period charts, `q` is the restriction of a
linear isomorphism between the part of relative cohomology upstairs that is invariant under the deck
group and `H¹(S, Σ; ℂ)`.  In particular `q` is linear and injective on each branch of the cone over
`M̃`."

For a point `n` of `M̃` take a suitable surface `y` of the level cover at `n` (one in the orbit
closure there; it is the triple cover of some surface `z`), any period chart `e'` at `y` and any period chart `e` at a surface `z` of which `y`
is the triple cover.  Then
* the branch `n` is the germ (`sheetF`) of a linear subspace `V` in the chart `e'`, `V ≤ J`;
* `J` is the invariant part: the surfaces near `y` with a group of order three as in Lemma 13.1 are
  those with periods in `J ⊗ ℂ`;
* `T` maps `J` isomorphically onto `H¹(S, Σ; ℝ)`; so `T` is injective on `V`;
* for `y'` near `y` with periods in `V ⊗ ℂ`, the value of `q` at the points of `M̃` over `y'` is the
  surface `ℓ y'`, near `z`, and in the charts `ℓ` is `T ⊗ ℂ`. -/
theorem lemma_13_2_i_M (hm : 2 ≤ m) (hc : Covers P.𝔐 P'.𝔐 P'.x P.x) (hq : IsQuotM P P' q)
    (n : MSp P') :
    ∃ y : unitAreaLocus P'.A, uproj P'.𝔐 y = n.imm ∧
    (∃ z, Covers P.𝔐 P'.𝔐 y z) ∧
    ∀ e' ∈ atlas (PeriodSpace (abelianPeriodDim (upGenus g m) m)) P'.X, (y : P'.X) ∈ e'.source →
    ∀ z : unitAreaLocus P.A, Covers P.𝔐 P'.𝔐 y z →
    ∀ e ∈ atlas (PeriodSpace (abelianPeriodDim g m)) P.X, (z : P.X) ∈ e.source →
    ∃ (V J : Submodule ℝ (Fin (abelianPeriodDim (upGenus g m) m) → ℝ))
      (T : (Fin (abelianPeriodDim (upGenus g m) m) → ℝ) →ₗ[ℝ] (Fin (abelianPeriodDim g m) → ℝ))
      (ℓ : unitAreaLocus P'.A → unitAreaLocus P.A),
      e' (y : P'.X) ∈ complexifiedSubspace V ∧ n.br = sheetF P'.𝔐 e' V y ∧ V ≤ J ∧
      (∀ᶠ x in 𝓝 (y : P'.X), e' x ∈ complexifiedSubspace J ↔ ∃ τ, IsDeckThree (P'.𝔐.α x) τ) ∧
      InjOn T J ∧ J.map T = ⊤ ∧ ℓ y = z ∧
      Tendsto ℓ (𝓝[{y' | e' (y' : P'.X) ∈ complexifiedSubspace V}] y) (𝓝 z) ∧
      ∀ᶠ y' in 𝓝[{y' : unitAreaLocus P'.A | e' (y' : P'.X) ∈ complexifiedSubspace V}] y,
        (∀ n' : MSp P', n'.imm = uproj P'.𝔐 y' → q n' = uproj P.𝔐 (ℓ y')) ∧
        e (ℓ y' : P.X) = (T (e' (y' : P'.X)).1, T (e' (y' : P'.X)).2) := by
  obtain ⟨μ', hμ'⟩ := exists_affine P' (isOrdinary_up P.admissible.1 hm)
  exact hq.linear hμ' hc n

/-- **Lemma 13.2 (ii) on `M̃`** (tex 5170): "`q` is proper and has finite fibres" -/
theorem lemma_13_2_ii_M (hm : 2 ≤ m) (hc : Covers P.𝔐 P'.𝔐 P'.x P.x) (hq : IsQuotM P P' q) :
    IsProperMap q ∧ ∀ w, (q ⁻¹' {w}).Finite := by
  obtain ⟨μ', hμ'⟩ := exists_affine P' (isOrdinary_up P.admissible.1 hm)
  exact ⟨hq.isProperMap hμ' hc, hq.finite_fibre hμ' hc⟩

/-- **Lemma 13.2 (iii) on `M̃`** (tex 5171–5172): "`q(M̃)` is the orbit closure of `X` in
`H₁(κ)`" -/
theorem lemma_13_2_iii_M (hm : 2 ≤ m) (hc : Covers P.𝔐 P'.𝔐 P'.x P.x) (hq : IsQuotM P P' q) :
    range q = closure (MulAction.orbit SL(2, ℝ) (uproj P.𝔐 P.x)) := by
  obtain ⟨μ', hμ'⟩ := exists_affine P' (isOrdinary_up P.admissible.1 hm)
  exact hq.range_eq hμ' hc

/-- **Definition 13.3 on `M̃`** (tex 5210–5216): `q_* μ̃` for the affine measure `ν = μ̃` of `M̃` is
the measure `μ_X` of the introduction (`IsMuX`), seen in the stratum without names of the
obstacles -/
theorem definition_13_3_M (hm : 2 ≤ m) (hc : Covers P.𝔐 P'.𝔐 P'.x P.x) (hq : IsQuotM P P' q)
    {μ' : Measure (unitAreaLocus P'.A)} (hμ' : IsOrbitMeasure (upGenus g m) (upOrder κ) P'.x μ')
    {ν : Measure (MSp P')} (hν : ν.map OrbitSrc.imm = μ'.map (uproj P'.𝔐)) :
    ∃ ρ : Measure P.𝔐.Stratum, IsMuX P ρ ∧ ν.map q = ρ.map (forget P.𝔐) := by
  obtain ⟨-, q₀, h₀⟩ := lemma131 hc
  exact ⟨muX q₀ μ', Or.inr (Or.inr ⟨hm, P', q₀, μ', h₀, hμ', rfl⟩), hq.map_measure hμ' hc h₀ hν⟩

end Paper
end RationalBilliards
