/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec13_MarkedPoints.DeckGroupUnique
import RationalBilliards.Sec13_MarkedPoints.OrbitClosureMeasures
import RationalBilliards.Sec14_Billiards.CountingStatements

/-!
# Section 13: the quotient map from the orbit closure of the triple cover

Setting of tex 5077–5113: `x` is a point of the unit-area locus of a stratum of marked surfaces,
and `x'` one of an ordinary stratum whose surface is a cyclic triple cover of that of `x`. `M̃` is
the closure of `SL(2, ℝ) x'` in the finite level cover. `Lemma131` (tex 5117–5128): every surface
of `M̃` has a unique group of order three of translation automorphisms fixing the zeros; the
quotient by it is the map `q : M̃ → H₁(κ)`, continuous and equivariant (Lemma 13.2).
-/

open MeasureTheory Set Filter Topology Dynamics
open scoped MatrixGroups BoundedContinuousFunction ENNReal Manifold

namespace RationalBilliards
namespace Sec13

open Moduli

section Setting

variable {g m : ℕ} {κ : Fin m → ℕ}
  -- the stratum of marked surfaces
  {X : Type} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X] [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ} [hS : IsAbelianStratum g κ A]
  -- the ordinary stratum of the triple covers
  {X' : Type} [TopologicalSpace X'] [T2Space X'] [LocallyCompactSpace X']
  [SecondCountableTopology X'] [MeasurableSpace X'] [BorelSpace X']
  [ChartedSpace (PeriodSpace (abelianPeriodDim (upGenus g m) m)) X']
  [MulAction SL(2, ℝ) X'] [MulAction {r : ℝ // 0 < r} X'] {A' : X' → ℝ}
  [hS' : IsAbelianStratum (upGenus g m) (upOrder κ) A']
  (𝔐 : SurfaceModel g κ A) (𝔐' : SurfaceModel (upGenus g m) (upOrder κ) A')

/-- (D) the surface of `x'` is a cyclic triple cover of that of `x`, lengths divided by `√3`
(tex 5096–5102) -/
def Covers (x' : unitAreaLocus A') (x : unitAreaLocus A) : Prop :=
  ∃ π τ, IsTripleCover (𝔐'.α (x' : X')) (𝔐.α (x : X)) π τ

/-! ## Lemma 13.1 -/

/-- (D) **the quotient map** of Lemma 13.1 (tex 5120–5127): `q y'` is the point of the stratum of
the quotient of the surface `y'` by its deck group, "with lengths multiplied by `√3` and with the
images of the zeros as … obstacles"; `q` is continuous and equivariant, `q(X̃) = X` -/
structure IsQuotMap (x' : unitAreaLocus A') (x : unitAreaLocus A) (q : OrbCl x' → 𝔐.Stratum) :
    Prop where
  quot : ∀ y' : OrbCl x', ∃ y : unitAreaLocus A, Covers 𝔐 𝔐' y'.1 y ∧ q y' = 𝔐.proj y
  continuous : Continuous q
  equivariant : ∀ (h : SL(2, ℝ)) y', q (h • y') = h • q y'
  base : q (base x') = 𝔐.proj x

/-- **Lemma 13.1 (the quotient), statement** (tex 5117–5128). "Every surface `Ỹ ∈ M̃` has a unique
such group", and the quotient map exists. -/
def Lemma131 (x' : unitAreaLocus A') (x : unitAreaLocus A) : Prop :=
  (∀ y' : OrbCl x', UniqueDeckThree (𝔐'.α ((y' : unitAreaLocus A') : X'))) ∧
    ∃ q, IsQuotMap 𝔐 𝔐' x' x q

/-- **Lemma 13.1 from the quotient map**: the first clause follows from the second, since the deck
group of a triple cover is the only group of order three (`IsTripleCover.uniqueDeckThree`,
proved) -/
theorem lemma131_of_quotMap {x' : unitAreaLocus A'} {x : unitAreaLocus A}
    (h : ∃ q, IsQuotMap 𝔐 𝔐' x' x q) : Lemma131 𝔐 𝔐' x' x := by
  refine ⟨fun y' => ?_, h⟩
  obtain ⟨q, hq⟩ := h
  obtain ⟨y, ⟨π, τ, hc⟩, -⟩ := hq.quot y'
  have : Nonempty (Fin m) := ⟨⟨0, hS.admissible.2.1⟩⟩
  exact hc.uniqueDeckThree

/-! ## Lemma 13.2 -/

variable {𝔐 𝔐'}

/-- **Lemma 13.2 (i), statement** (tex 5166–5169): "In period charts, `q` is the restriction of a
linear isomorphism between the part of relative cohomology upstairs that is invariant under the deck
group and `H¹(S, Σ; ℂ)`."  In charts `e'` at `y'` and `e` at a point `y` over `q y'`:
* `J` is the invariant part; it is determined by the clause that the surfaces near `y'` with a group
  of order three of translation automorphisms are those with periods in `J ⊗ ℂ` ("Their fixed loci
  are closed and locally linear in periods", tex 5142–5143);
* `T` maps `J` isomorphically onto `H¹(S, Σ; ℝ)`;
* a continuous lift `ℓ` of `q` near `y'` to the finite cover, `ℓ y' = y`, reads `T ⊗ ℂ`.
Class (E)/(G); proved in `Sec13_MarkedPoints/QuotientMapCharts.lean` (`lemma132_i`). -/
def Lemma132_i {x' : unitAreaLocus A'} (q : OrbCl x' → 𝔐.Stratum) (𝔐' : SurfaceModel (upGenus g m)
    (upOrder κ) A') : Prop :=
  ∀ (y' : OrbCl x') (y : unitAreaLocus A), 𝔐.proj y = q y' →
    ∀ e' ∈ atlas (PeriodSpace (abelianPeriodDim (upGenus g m) m)) X',
      ((y' : unitAreaLocus A') : X') ∈ e'.source →
    ∀ e ∈ atlas (PeriodSpace (abelianPeriodDim g m)) X, (y : X) ∈ e.source →
    ∃ (J : Submodule ℝ (Fin (abelianPeriodDim (upGenus g m) m) → ℝ))
      (T : (Fin (abelianPeriodDim (upGenus g m) m) → ℝ) →ₗ[ℝ] (Fin (abelianPeriodDim g m) → ℝ))
      (ℓ : OrbCl x' → unitAreaLocus A),
      (∀ᶠ z in 𝓝 ((y' : unitAreaLocus A') : X'),
        e' z ∈ complexifiedSubspace J ↔ ∃ τ, IsDeckThree (𝔐'.α z) τ) ∧
      InjOn T J ∧ J.map T = ⊤ ∧ ContinuousAt ℓ y' ∧ ℓ y' = y ∧
      ∀ᶠ z in 𝓝 y', 𝔐.proj (ℓ z) = q z ∧ e' ((z : unitAreaLocus A') : X') ∈ complexifiedSubspace J ∧
        e (ℓ z : X) = (T (e' ((z : unitAreaLocus A') : X')).1,
          T (e' ((z : unitAreaLocus A') : X')).2)

/-- **Lemma 13.2 (ii), statement** (tex 5170): "`q` is proper and has finite fibres."  Class
(E)/(G); proved in `Sec13_MarkedPoints/QuotientProper.lean` (`lemma132_ii`), from the quotient map
and the finite level
cover. -/
structure Lemma132_ii {x' : unitAreaLocus A'} (q : OrbCl x' → 𝔐.Stratum) : Prop where
  proper : IsProperMap q
  finite_fibres : ∀ z, (q ⁻¹' {z}).Finite

variable {x' : unitAreaLocus A'} {x : unitAreaLocus A} {q : OrbCl x' → 𝔐.Stratum}

/-- **Lemma 13.2 (iii)** (tex 5171–5172, proof 5202–5205): `q(M̃)` is the orbit closure of `X` in
`H₁(κ)` -/
theorem lemma132_iii (hq : IsQuotMap 𝔐 𝔐' x' x q) (h2 : IsProperMap q) :
    range q = closure (MulAction.orbit SL(2, ℝ) (𝔐.proj x)) := by
  have h := MarkedPoints.range_eq_closure_orbit q hq.continuous hq.equivariant h2.isClosedMap
    (base x') (dense_orbit x')
  rw [hq.base] at h
  exact h

/-! ## Definition 13.3 and Proposition 13.4 -/

/-- **Definition 13.3** (tex 5210–5216): `μ_X = q_* μ̃`, for the affine measure `μ̃` on the orbit
closure of `X̃` -/
noncomputable def muX (q : OrbCl x' → 𝔐.Stratum) (μ' : Measure (unitAreaLocus A')) :
    Measure 𝔐.Stratum := MarkedPoints.muX q (onOrbCl x' μ')

/-- (D) `μ'` is the affine probability measure on the orbit closure of `x'` (tex 5110–5113; it
exists and is unique by [EMM15, Theorem 2.1], tex 224–227) -/
structure IsOrbitMeasure (g : ℕ) {m : ℕ} (κ : Fin m → ℕ) {X : Type} [TopologicalSpace X] [T2Space X]
    [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X] [MulAction SL(2, ℝ) X]
    [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ} [IsAbelianStratum g κ A] (x : unitAreaLocus A)
    (μ : Measure (unitAreaLocus A)) : Prop where
  affine : IsAffineInvariantMeasure (abelianPeriodDim g m) A μ
  ergodic : ErgodicSMul SL(2, ℝ) (unitAreaLocus A) μ
  support : μ.support = closure (MulAction.orbit SL(2, ℝ) x)

/-- **The conclusion of Theorem 1.1 at a point** (tex 231–238), for bounded continuous functions -/
def CircleLimit (g : ℕ) {m : ℕ} (κ : Fin m → ℕ) {X : Type} [TopologicalSpace X] [T2Space X]
    [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X] [MulAction SL(2, ℝ) X]
    [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ} [IsAbelianStratum g κ A] (x : unitAreaLocus A)
    (μ : Measure (unitAreaLocus A)) : Prop :=
  ∀ φ : unitAreaLocus A →ᵇ ℝ, Tendsto (fun t : ℝ => (2 * Real.pi)⁻¹ *
    ∫ θ in (0 : ℝ)..2 * Real.pi, φ ((SL2.aSL t * SL2.rSL θ) • x)) atTop (𝓝 (∫ y, φ y ∂μ))

omit hS in
/-- Theorem 1.1 for ordinary strata gives the circle limit at each point -/
theorem circleLimit_of_theorem11 {g m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X]
    [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X]
    [BorelSpace X] [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X] [MulAction SL(2, ℝ) X]
    [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ} [IsAbelianStratum g κ A] (h11 : Theorem11)
    (hg : 2 ≤ g) (hκ : ∀ i, 1 ≤ κ i) {x : unitAreaLocus A} {μ : Measure (unitAreaLocus A)}
    (h : IsOrbitMeasure g κ x μ) : CircleLimit g κ x μ := fun φ => by
  have h1 := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1
    (h11 g m κ X A hg hκ x μ h.affine h.ergodic h.support) φ
  refine h1.congr fun t => ?_
  exact integral_circleMeasure φ t x

/-- **"In particular Theorem 1.1 applies to `X̃`"** (tex 5109–5110): the genus of the cover is at
least three and all its marked points are zeros -/
theorem circleLimit_cover (h11 : Theorem11) (hg : 1 ≤ g) (hm : 2 ≤ m)
    {μ' : Measure (unitAreaLocus A')} (h : IsOrbitMeasure (upGenus g m) (upOrder κ) x' μ') :
    CircleLimit (upGenus g m) (upOrder κ) x' μ' :=
  circleLimit_of_theorem11 h11 (by have := three_le_upGenus hg hm; omega) (one_le_upOrder κ) h

variable {μ' : Measure (unitAreaLocus A')}

theorem isProbabilityMeasure_muX (hq : IsQuotMap 𝔐 𝔐' x' x q)
    (hμ : IsOrbitMeasure (upGenus g m) (upOrder κ) x' μ') : IsProbabilityMeasure (muX q μ') := by
  have h1 : IsProbabilityMeasure μ' := hμ.affine.isProbabilityMeasure
  have h2 := isProbabilityMeasure_onOrbCl (y₀ := x') (compl_null hμ.support)
  exact (Measure.isProbabilityMeasure_map_iff hq.continuous.measurable.aemeasurable).2 h2

/-- **Proposition 13.4 (i), without the affine structure** (tex 5221–5222; proof 5240–5244): `μ_X`
is `SL(2, ℝ)`-invariant and ergodic, and its support is the orbit closure of `X` in `H₁(κ)` -/
theorem prop134_i (hq : IsQuotMap 𝔐 𝔐' x' x q) (h2 : IsProperMap q)
    (hμ : IsOrbitMeasure (upGenus g m) (upOrder κ) x' μ') :
    ErgodicSMul SL(2, ℝ) 𝔐.Stratum (muX q μ') ∧
      (muX q μ').support = closure (MulAction.orbit SL(2, ℝ) (𝔐.proj x)) := by
  have h1 := ergodicSMul_onOrbCl (compl_null hμ.support) hμ.ergodic
  have h3 := isOpenPosMeasure_onOrbCl hμ.support
  refine ⟨MarkedPoints.ergodicSMul_muX hq.continuous.measurable hq.equivariant
    𝔐.measurable_const_smul_stratum _, ?_⟩
  have h := MarkedPoints.support_muX_eq_closure_orbit hq.continuous hq.continuous.measurable
    hq.equivariant h2.isClosedMap (base x') (dense_orbit x') (onOrbCl x' μ')
  rw [hq.base] at h
  exact h

/-- **Proposition 13.4 (ii)** (tex 5226–5231; proof 5253–5261): for every bounded continuous
function `φ` on `H₁(κ)` the circle averages of `φ` through `X` converge to its mean for `μ_X` -/
theorem prop134_ii (hq : IsQuotMap 𝔐 𝔐' x' x q)
    (hμ : IsOrbitMeasure (upGenus g m) (upOrder κ) x' μ')
    (hlim : CircleLimit (upGenus g m) (upOrder κ) x' μ') (φ : 𝔐.Stratum →ᵇ ℝ) :
    Tendsto (fun t : ℝ => (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..2 * Real.pi,
      φ ((SL2.aSL t * SL2.rSL θ) • 𝔐.proj x)) atTop (𝓝 (∫ z, φ z ∂(muX q μ'))) := by
  have h1 : IsProbabilityMeasure μ' := hμ.affine.isProbabilityMeasure
  have hpol := Labels.polishSpace_unitAreaLocus (g := upGenus g m) (κ := upOrder κ) (A := A')
  let _ := TopologicalSpace.upgradeIsCompletelyMetrizable (unitAreaLocus A')
  have h2 := tendsto_circle_orbCl (compl_null hμ.support) hlim
    (φ.compContinuous ⟨q, hq.continuous⟩)
  have h3 : ∫ z, φ z ∂(muX q μ') =
      ∫ y, φ.compContinuous ⟨q, hq.continuous⟩ y ∂(onOrbCl x' μ') := by
    rw [muX, MarkedPoints.muX, integral_map hq.continuous.measurable.aemeasurable
      φ.continuous.measurable.aestronglyMeasurable]
    rfl
  rw [h3]
  refine h2.congr fun t => ?_
  congr 1
  refine intervalIntegral.integral_congr fun θ _ => ?_
  show φ (q ((SL2.aSL t * SL2.rSL θ) • base x')) = _
  rw [hq.equivariant, hq.base]

section Unique

/-- two finite measures on the stratum with the same integrals of bounded continuous functions are
equal; the level cover has a finite deck group (tex 752–756) -/
theorem ext_stratum (G : 𝔐.CoverGeom) {ν₁ ν₂ : Measure 𝔐.Stratum} [IsFiniteMeasure ν₁]
    (h : ∀ φ : 𝔐.Stratum →ᵇ ℝ, ∫ z, φ z ∂ν₁ = ∫ z, φ z ∂ν₂) [IsFiniteMeasure ν₂] : ν₁ = ν₂ := by
  have hpol := Labels.polishSpace_unitAreaLocus (g := g) (κ := κ) (A := A)
  let _ := TopologicalSpace.upgradeIsCompletelyMetrizable (unitAreaLocus A)
  have := hasOuterApproxClosed_of_deck 𝔐.isQuotientMap_proj G.continuous_deck
    fun a b => (𝔐.proj_eq_proj_iff).trans (G.equiv_iff a b)
  exact ext_of_forall_integral_eq_of_IsFiniteMeasure h

/-- **`μ_X` is the only measure with the circle limit** (tex 5232, "In particular `μ_X` does not
depend on the choice of the cover"): any probability measure on `H₁(κ)` to which the circle averages
of `X` converge is `μ_X` -/
theorem muX_eq_of_circle (G : 𝔐.CoverGeom) (hq : IsQuotMap 𝔐 𝔐' x' x q)
    (hμ : IsOrbitMeasure (upGenus g m) (upOrder κ) x' μ')
    (hlim : CircleLimit (upGenus g m) (upOrder κ) x' μ') {ν : Measure 𝔐.Stratum}
    [IsProbabilityMeasure ν]
    (hν : ∀ φ : 𝔐.Stratum →ᵇ ℝ, Tendsto (fun t : ℝ => (2 * Real.pi)⁻¹ *
      ∫ θ in (0 : ℝ)..2 * Real.pi, φ ((SL2.aSL t * SL2.rSL θ) • 𝔐.proj x)) atTop
      (𝓝 (∫ z, φ z ∂ν))) : muX q μ' = ν := by
  have := isProbabilityMeasure_muX hq hμ
  exact ext_stratum G fun φ => tendsto_nhds_unique (prop134_ii hq hμ hlim φ) (hν φ)

/-- **Proposition 13.4 (iii)** (tex 5233–5235; proof 5263–5265): if every obstacle of `X` is a zero
and `X` has genus at least two, then `μ_X` is the image in the stratum of the affine measure on the
orbit closure of `X` -/
theorem prop134_iii (h11 : Theorem11) (G : 𝔐.CoverGeom) (hg : 2 ≤ g) (hκ : ∀ i, 1 ≤ κ i)
    (hm : 2 ≤ m) (hq : IsQuotMap 𝔐 𝔐' x' x q)
    (hμ' : IsOrbitMeasure (upGenus g m) (upOrder κ) x' μ') {μ : Measure (unitAreaLocus A)}
    (hμ : IsOrbitMeasure g κ x μ) : muX q μ' = μ.map 𝔐.proj := by
  have h1 : IsProbabilityMeasure μ := hμ.affine.isProbabilityMeasure
  have h2 : IsProbabilityMeasure (μ.map 𝔐.proj) :=
    (Measure.isProbabilityMeasure_map_iff 𝔐.measurable_proj.aemeasurable).2 h1
  refine muX_eq_of_circle G hq hμ' (circleLimit_cover h11 (by omega) hm hμ') fun φ => ?_
  have h3 := circleLimit_of_theorem11 h11 hg hκ hμ (φ.compContinuous ⟨𝔐.proj, 𝔐.continuous_proj⟩)
  rw [integral_map 𝔐.measurable_proj.aemeasurable φ.continuous.measurable.aestronglyMeasurable]
  exact h3

end Unique

/-! ## The affine structure of `μ_X`: statement -/

/-- (D) **`μ` is affine near `pr y`, read at the point `y`** (tex 5222–5225), for a measure `μ` on a
space `Y` with a map `pr` from the unit-area locus of the level cover (`𝔐.proj` or `uproj 𝔐`), with
subspaces of dimension `d`.  "The cone over `μ_X` is, in period coordinates, a finite sum of
multiples of Lebesgue measures on linear subspaces": near `pr y` the measure is the image of a
finite measure `ν` on the level cover, carried by a neighbourhood `U` of `y`, whose cone
(`homogeneousConeMeasure`, for the real dimension `2 d` of the cone) is in a period chart `e` a
finite sum of multiples of Lebesgue measures on subspaces `V_j ⊗ ℂ`, `dim V_j = d`, restricted to
`e(U)`.

The set `U` is asked for **inside every neighbourhood `W` of `y`**.  For one `U` alone the clause
would be too weak: `U` could contain, besides a neighbourhood of `y`, a part of another sheet of
`pr` with `pr y` on the boundary of its image, and the image measure would jump there.  With `W`
small the only point of `U` that can lie over `pr y` is `y`, and then all of `μ` near `pr y` comes
from an arbitrarily small neighbourhood of `y`
(`Sec13.AffineNearAt.exists_eq_map_restrict`, `Checks/AffineNearSmallNeighbourhoods.lean`). -/
def AffineNearAt (g m : ℕ) {X : Type} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X] [MulAction {r : ℝ // 0 < r} X]
    {A : X → ℝ} {Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y] (d : ℕ)
    (pr : unitAreaLocus A → Y) (μ : Measure Y) (y : unitAreaLocus A) : Prop :=
  ∀ W ∈ 𝓝 (y : X), ∃ (O : Set Y) (ν : Measure (unitAreaLocus A)) (U : Set X),
    IsFiniteMeasure ν ∧ IsOpen O ∧ pr y ∈ O ∧ IsOpen U ∧ (y : X) ∈ U ∧ U ⊆ W ∧
    μ.restrict O = (ν.map pr).restrict O ∧ ν {w | (w : X) ∉ U} = 0 ∧
    ∃ e ∈ atlas (PeriodSpace (abelianPeriodDim g m)) X, U ⊆ e.source ∧
      ∃ (k : ℕ) (V : Fin k → Submodule ℝ (Fin (abelianPeriodDim g m) → ℝ)) (c : Fin k → ℝ≥0∞)
        (μV : (j : Fin k) → Measure (complexifiedSubspace (V j))),
        (∀ j, Module.finrank ℝ (V j) = d ∧ c j ≠ ⊤ ∧ (μV j).IsAddHaarMeasure) ∧
        ((homogeneousConeMeasure A d ν).restrict U).map e =
          ∑ j : Fin k, c j • (Measure.map Subtype.val (μV j)).restrict (e '' U)

/-- (D) **`μ` is affine near `z`** (tex 5222–5225), for a measure on a space `Y` with a map `pr`
from the unit-area locus of the level cover: `z` lies in the image of `pr`, and there is one
dimension `d ≥ 1` such that `μ` is affine near `z`, read at every point `y` over `z`
(`AffineNearAt`).  All `V_j` have the dimension `d`, as in PaperLib's `IsAffineInvariantMeasure`:
they are the images of the branches of `M̃` under linear maps injective on them (tex 5244–5251).
`1 ≤ d` is asked because for `d = 0` the cone measure is zero and the clause would say nothing. -/
def AffineNearOf (g m : ℕ) {X : Type} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X] [MulAction {r : ℝ // 0 < r} X]
    {A : X → ℝ} {Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y]
    (pr : unitAreaLocus A → Y) (μ : Measure Y) (z : Y) : Prop :=
  (∃ y, pr y = z) ∧ ∃ d : ℕ, 1 ≤ d ∧ ∀ y, pr y = z → AffineNearAt g m d pr μ y

/-- (D) **`μ` is affine near `z`** (tex 5222–5225), for a measure on the stratum with labelled
marked points: `AffineNearOf` for the projection `𝔐.proj` of the level cover.  In words: there is a
dimension `d ≥ 1` such that for every `y` over `z` and every neighbourhood `W` of `y` in the level
cover, `μ` is near `z` the image of a finite measure carried by a neighbourhood `U ⊆ W` of `y`,
whose cone is in a period chart a finite sum of multiples of Lebesgue measures on `d`-dimensional
subspaces, restricted to the image of `U`. -/
def AffineNear (μ : Measure 𝔐.Stratum) (z : 𝔐.Stratum) : Prop := AffineNearOf g m 𝔐.proj μ z

/-- **Proposition 13.4 (i), last clause, statement** (tex 5222–5225): `μ_X` is affine near every
point of its support. Proved in `Sec13_MarkedPoints/AffineMeasure.lean` (`locallyAffine_muX`), from
the quotient map and
Lemma 13.2 (i), (ii); the argument (tex 5244–5251) in abstract form is in
`Sec13_MarkedPoints/QuotientAbstract.lean`. -/
def LocallyAffine (μ : Measure 𝔐.Stratum) : Prop := ∀ z ∈ μ.support, AffineNear μ z

end Setting

end Sec13
end RationalBilliards
