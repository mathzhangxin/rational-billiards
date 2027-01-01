/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec01_Theorems.SurfacesInStrata

/-!
# Section 13: marked points and ordinary strata, the numbered statements

Paper v14, tex 5077–5273.  One theorem for each numbered statement of Section 13, with the number of
the paper in its name and no hypothesis besides those of the paper.  The proofs are in the files
`Sec13_MarkedPoints/*.lean`, `Sec13_MarkedPoints/AffineMeasure.lean`,
`Sec13_MarkedPoints/QuotientMapCharts.lean`, `Sec13_MarkedPoints/QuotientProper.lean`.

How the objects are read:

* `P : StratumPt g κ` is the marked surface `X`, of genus `g`, a point of its stratum `H₁(κ)`
  (`κ i = 0` for a regular marked point; every marked translation surface is such a point,
  `Sat19.strataFacts`).  `P.𝔐.Stratum` is `H₁(κ)` and `P.pt` is `X` in it.  The obstacles are
  numbered; the statements for unordered obstacles are the images under forgetting the numbers.
  "At least two obstacles" is `2 ≤ m`.
* `P' : StratumPt (upGenus g m) (upOrder κ)` with `Covers P.𝔐 P'.𝔐 P'.x P.x` is a cover `X̃` as in
  Section 13.1: a cyclic cover of `X` of degree three, totally ramified at each obstacle and
  unramified elsewhere, with lengths divided by `√3`.
* `OrbCl P'.x` is the closure of the orbit of `X̃` in the finite level cover of its stratum, and
  `μ'` with `IsOrbitMeasure _ _ P'.x μ'` is its affine measure `μ̃`.  This is a difference from the
  paper, whose `M̃` is the source of the proper immersion of the orbit closure in the stratum (tex
  5110–5113).  The surface `q Ỹ` is determined by the surface `Ỹ` alone, so the map `q` of the paper
  is the immersion followed by the map on surfaces of which `q` here is the pull back to the level
  cover.  The immersion is proper with finite fibres (`Sat22M.space`), and so is the projection of
  the level cover; hence properness, finite fibres and the image do not depend on the choice.
  Lemmas 13.1 and 13.2 on the paper's `M̃` are `lemma_13_1_M`, `lemma_13_2_i_M`, `lemma_13_2_ii_M`
  and `lemma_13_2_iii_M` (`Statements/Sec13_Lemmas131_132_OnM.lean`).
* `q` with `IsQuotMap P.𝔐 P'.𝔐 P'.x P.x q` is the quotient map: `q Ỹ` is the point of the surface
  of which `Ỹ` is the triple cover; `q` is continuous and equivariant, and `q X̃ = X`.

| paper | theorem |
|---|---|
| Section 13.1 (the cyclic cover) | `section_13_1` |
| Lemma 13.1 | `lemma_13_1` |
| Lemma 13.2 | `lemma_13_2_i`, `lemma_13_2_ii`, `lemma_13_2_iii` |
| Definition 13.3 | `definition_13_3` |
| Proposition 13.4 | `proposition_13_4_i`, `proposition_13_4_ii`, `proposition_13_4_iii` |

Lemmas 13.1 and 13.2 use no axiom; from Definition 13.3 on the cited theorems on orbit closures and
Theorem 1.1 enter.  No `sorry`.
-/

open MeasureTheory Set Filter Topology Dynamics
open scoped MatrixGroups ENNReal BoundedContinuousFunction Real

namespace RationalBilliards
namespace Paper

open Moduli Sec13 Sat13 Sat19

variable {g m : ℕ} {κ : Fin m → ℕ} (P : StratumPt g κ)

/-- **The cyclic cover** (tex 5094–5113).  A marked surface `X` with at least two obstacles has a
cyclic cover `X̃` of degree three, totally ramified at each obstacle and unramified elsewhere, a
point of a stratum.  "A point above an obstacle of order `a` is a zero of order `3a + 2`, and there
are no other zeros", its genus is `3 g(X) - 2 + |Σ| ≥ 3`, so "`X̃` belongs to an ordinary stratum".
Its orbit closure has a unique affine measure `μ̃`, and "Theorem 1.1 applies to `X̃`": the circle
averages of `X̃` converge to `μ̃`. -/
theorem section_13_1 (hm : 2 ≤ m) :
    ∃ P' : StratumPt (upGenus g m) (upOrder κ), Covers P.𝔐 P'.𝔐 P'.x P.x ∧
      upGenus g m = 3 * g - 2 + m ∧ 3 ≤ upGenus g m ∧ (∀ i, upOrder κ i = 3 * κ i + 2) ∧
      (∃! μ', IsOrbitMeasure (upGenus g m) (upOrder κ) P'.x μ') ∧
      ∀ μ', IsOrbitMeasure (upGenus g m) (upOrder κ) P'.x μ' →
        CircleLimit (upGenus g m) (upOrder κ) P'.x μ' := by
  obtain ⟨P', hc⟩ := exists_covers strataFacts P hm
  have ho := isOrdinary_up P.admissible.1 hm (κ := κ)
  obtain ⟨μ', hμ'⟩ := P'.exists_orbitMeasure ho
  refine ⟨P', hc, ?_, three_le_upGenus P.admissible.1 hm, fun i => rfl,
    ⟨μ', hμ', fun η hη => Sat15.affineUnique P'.x μ' hμ'.affine hμ'.ergodic
      hμ'.support η hη.affine hη.ergodic hη.support⟩, fun μ' hμ' => P'.circleLimit ho hμ'⟩
  have := P.admissible.1
  unfold upGenus; omega

variable {P} {P' : StratumPt (upGenus g m) (upOrder κ)}

/-- **Lemma 13.1 (the quotient)** (tex 5117–5128), for every cover `X̃` of `X`:
* the deck group `{1, τ, τ⁻¹}` of `X̃ → X` is the unique group of order three of translation
  automorphisms of `X̃` fixing each zero;
* every surface `Ỹ ∈ M̃` has a unique such group (`UniqueDeckThree`);
* there is exactly one map `q : M̃ → H₁(κ)` such that `Ỹ` is a cover of `q(Ỹ)` as above, that is,
  `q(Ỹ)` is the quotient of `Ỹ` by the group with lengths multiplied by `√3` and with the images of
  the zeros as obstacles; it is continuous and `SL(2, ℝ)`-equivariant, and `q(X̃) = X`.

`M̃` is here the orbit closure in the level cover; on the source of the immersion the lemma is
`lemma_13_1_M`. -/
theorem lemma_13_1 (hc : Covers P.𝔐 P'.𝔐 P'.x P.x) :
    (∀ pr τ, IsTripleCover (P'.𝔐.α (P'.x : P'.X)) (P.𝔐.α (P.x : P.X)) pr τ →
      IsDeckThree (P'.𝔐.α (P'.x : P'.X)) τ ∧
      ∀ τ', IsDeckThree (P'.𝔐.α (P'.x : P'.X)) τ' → τ' = τ ∨ τ' = τ.symm) ∧
    (∀ y' : OrbCl P'.x, UniqueDeckThree (P'.𝔐.α ((y' : unitAreaLocus P'.A) : P'.X))) ∧
    ∃! q : OrbCl P'.x → P.𝔐.Stratum, IsQuotMap P.𝔐 P'.𝔐 P'.x P.x q := by
  have hm : Nonempty (Fin m) := ⟨⟨0, P.admissible.2.1⟩⟩
  obtain ⟨h1, q, hq⟩ := lemma131 hc
  refine ⟨fun _ τ h => ⟨h.deck, fun τ' h' => h.deck.eq_or_eq h'⟩, h1, q, hq, fun q' hq' => ?_⟩
  funext y'
  obtain ⟨y, hy, e⟩ := hq.quot y'
  obtain ⟨z, hz, e'⟩ := hq'.quot y'
  rw [e, e']
  exact hz.proj_eq hy

variable {q : OrbCl P'.x → P.𝔐.Stratum}

/-- **Lemma 13.2 (i)** (tex 5166–5169): "In period charts, `q` is the restriction of a linear
isomorphism between the part of relative cohomology upstairs that is invariant under the deck group
and `H¹(S, Σ; ℂ)`.  In particular `q` is linear and injective on each branch of the cone over `M̃`."

`e'` is a period chart at `Ỹ = y'` and `e` one at a point `y` of the level cover over `q(Ỹ)`.  `J`
is the invariant part: the points near `Ỹ` whose surface has a group of order three as above are
those with periods in `J ⊗ ℂ`, and the orbit closure near `Ỹ` is among them.  `T` maps `J`
isomorphically onto `H¹(S, Σ; ℝ)`, and the lift `ℓ` of `q` near `Ỹ` with `ℓ Ỹ = y` is `T ⊗ ℂ` in the
charts. -/
theorem lemma_13_2_i (hq : IsQuotMap P.𝔐 P'.𝔐 P'.x P.x q) :
    ∀ (y' : OrbCl P'.x) (y : unitAreaLocus P.A), P.𝔐.proj y = q y' →
    ∀ e' ∈ atlas (PeriodSpace (abelianPeriodDim (upGenus g m) m)) P'.X,
      ((y' : unitAreaLocus P'.A) : P'.X) ∈ e'.source →
    ∀ e ∈ atlas (PeriodSpace (abelianPeriodDim g m)) P.X, (y : P.X) ∈ e.source →
    ∃ (J : Submodule ℝ (Fin (abelianPeriodDim (upGenus g m) m) → ℝ))
      (T : (Fin (abelianPeriodDim (upGenus g m) m) → ℝ) →ₗ[ℝ] (Fin (abelianPeriodDim g m) → ℝ))
      (ℓ : OrbCl P'.x → unitAreaLocus P.A),
      (∀ᶠ z in 𝓝 ((y' : unitAreaLocus P'.A) : P'.X),
        e' z ∈ complexifiedSubspace J ↔ ∃ τ, IsDeckThree (P'.𝔐.α z) τ) ∧
      InjOn T J ∧ J.map T = ⊤ ∧ ContinuousAt ℓ y' ∧ ℓ y' = y ∧
      ∀ᶠ z in 𝓝 y', P.𝔐.proj (ℓ z) = q z ∧
        e' ((z : unitAreaLocus P'.A) : P'.X) ∈ complexifiedSubspace J ∧
        e (ℓ z : P.X) = (T (e' ((z : unitAreaLocus P'.A) : P'.X)).1,
          T (e' ((z : unitAreaLocus P'.A) : P'.X)).2) :=
  lemma132_i hq

/-- **Lemma 13.2 (ii)** (tex 5170): "`q` is proper and has finite fibres".  `q` is defined on the
orbit closure in the level cover; on the source of the immersion the lemma is `lemma_13_2_ii_M`. -/
theorem lemma_13_2_ii (hq : IsQuotMap P.𝔐 P'.𝔐 P'.x P.x q) :
    IsProperMap q ∧ ∀ z, (q ⁻¹' {z}).Finite :=
  ⟨(lemma132_ii P.cover.toCoverGeom hq).proper, (lemma132_ii P.cover.toCoverGeom hq).finite_fibres⟩

/-- **Lemma 13.2 (iii)** (tex 5171–5172): "`q(M̃)` is the orbit closure of `X` in `H₁(κ)`" -/
theorem lemma_13_2_iii (hq : IsQuotMap P.𝔐 P'.𝔐 P'.x P.x q) :
    range q = closure (MulAction.orbit SL(2, ℝ) P.pt) :=
  lemma132_iii hq (lemma_13_2_ii hq).1

variable {μ' : Measure (unitAreaLocus P'.A)}

/-- **Definition 13.3** (tex 5210–5216): `μ_X = q_* μ̃`, "a Borel probability measure on `H₁(κ)`".
For at least two obstacles there is exactly one measure that arises in this way: it exists, and it
depends neither on the cover `X̃` (tex 5232) nor on the level cover in which `M̃` is taken.  In the
last clause `IsMuX P ν` is the definition of `μ_X` in the introduction (tex 266–286). -/
theorem definition_13_3 (P : StratumPt g κ) (hm : 2 ≤ m) :
    ∃! ν : Measure P.𝔐.Stratum, IsProbabilityMeasure ν ∧ IsMuX P ν ∧
      ∀ (P' : StratumPt (upGenus g m) (upOrder κ)) (q : OrbCl P'.x → P.𝔐.Stratum)
        (μ' : Measure (unitAreaLocus P'.A)), IsQuotMap P.𝔐 P'.𝔐 P'.x P.x q →
        IsOrbitMeasure (upGenus g m) (upOrder κ) P'.x μ' →
        ν = Measure.map q (μ'.comap Subtype.val) := by
  obtain ⟨ν, hν⟩ := exists_isMuX strataFacts P
  exact ⟨ν, ⟨hν.isProbabilityMeasure, hν, fun P' q μ' hq hμ' =>
    hν.unique (Or.inr (Or.inr ⟨hm, P', q, μ', hq, hμ', rfl⟩))⟩, fun ν' h => h.2.1.unique hν⟩

/-- **Proposition 13.4 (i)** (tex 5221–5225): `μ_X` is a probability measure, "`SL(2, ℝ)`-invariant
and ergodic, and its support is the orbit closure of `X` in `H₁(κ)`.  It is affine in the following
sense: every point of the support has a neighborhood on which the cone over `μ_X` is, in period
coordinates, a finite sum of multiples of Lebesgue measures on linear subspaces" (`LocallyAffine`,
`AffineNear`). -/
theorem proposition_13_4_i (hq : IsQuotMap P.𝔐 P'.𝔐 P'.x P.x q)
    (hμ' : IsOrbitMeasure (upGenus g m) (upOrder κ) P'.x μ') :
    IsProbabilityMeasure (muX q μ') ∧
    (∀ h : SL(2, ℝ), MeasurePreserving (h • ·) (muX q μ') (muX q μ')) ∧
    ErgodicSMul SL(2, ℝ) P.𝔐.Stratum (muX q μ') ∧
    (muX q μ').support = closure (MulAction.orbit SL(2, ℝ) P.pt) ∧
    ∀ z ∈ (muX q μ').support, AffineNear (muX q μ') z := by
  have h2 := lemma132_ii P.cover.toCoverGeom hq
  obtain ⟨h3, h4⟩ := prop134_i hq h2.proper hμ'
  exact ⟨isProbabilityMeasure_muX hq hμ', fun h =>
    ⟨P.𝔐.measurable_const_smul_stratum h, Measure.ext fun s hs => by
      rw [Measure.map_apply (P.𝔐.measurable_const_smul_stratum h) hs]
      exact h3.measure_preimage_smul h hs⟩, h3, h4,
    locallyAffine_muX hq (lemma132_i hq) h2 hμ'⟩

/-- **Proposition 13.4 (ii)**, (13.1) (tex 5226–5232): "For every bounded continuous function `φ` on
`H₁(κ)`" the averages of `φ` over the circles `a_t r_θ X` converge to `∫ φ dμ_X`.  "In particular
`μ_X` does not depend on the choice of the cover `X̃`": for a second cover `P''`, with quotient map
`q''` and affine measure `μ''`, the measures agree. -/
theorem proposition_13_4_ii (hm : 2 ≤ m) (hq : IsQuotMap P.𝔐 P'.𝔐 P'.x P.x q)
    (hμ' : IsOrbitMeasure (upGenus g m) (upOrder κ) P'.x μ') :
    (∀ φ : P.𝔐.Stratum →ᵇ ℝ, Tendsto (fun t : ℝ => (2 * π)⁻¹ *
      ∫ θ in (0 : ℝ)..2 * π, φ ((SL2.aSL t * SL2.rSL θ) • P.pt)) atTop
      (𝓝 (∫ z, φ z ∂(muX q μ')))) ∧
    ∀ (P'' : StratumPt (upGenus g m) (upOrder κ)) (q'' : OrbCl P''.x → P.𝔐.Stratum)
      (μ'' : Measure (unitAreaLocus P''.A)), IsQuotMap P.𝔐 P''.𝔐 P''.x P.x q'' →
      IsOrbitMeasure (upGenus g m) (upOrder κ) P''.x μ'' → muX q'' μ'' = muX q μ' := by
  refine ⟨prop134_ii hq hμ' (P'.circleLimit (isOrdinary_up P.admissible.1 hm) hμ'),
    fun P'' q'' μ'' hq'' hμ'' => ?_⟩
  have a : IsMuX P (muX q μ') := Or.inr (Or.inr ⟨hm, P', q, μ', hq, hμ', rfl⟩)
  have b : IsMuX P (muX q'' μ'') := Or.inr (Or.inr ⟨hm, P'', q'', μ'', hq'', hμ'', rfl⟩)
  exact b.unique a

/-- **Proposition 13.4 (iii)** (tex 5233–5235): "If every obstacle of `X` is a zero and `X` has
genus at least two" (`IsOrdinary`), "then `μ_X` is the image in the stratum of the affine measure on
the orbit closure of `X`" -/
theorem proposition_13_4_iii (hm : 2 ≤ m) (ho : IsOrdinary g κ)
    (hq : IsQuotMap P.𝔐 P'.𝔐 P'.x P.x q)
    (hμ' : IsOrbitMeasure (upGenus g m) (upOrder κ) P'.x μ') {μ : Measure (unitAreaLocus P.A)}
    (hμ : IsOrbitMeasure g κ P.x μ) : muX q μ' = μ.map P.𝔐.proj := by
  have a : IsMuX P (muX q μ') := Or.inr (Or.inr ⟨hm, P', q, μ', hq, hμ', rfl⟩)
  exact a.unique (Or.inl ⟨ho, μ, hμ, rfl⟩)

end Paper
end RationalBilliards
