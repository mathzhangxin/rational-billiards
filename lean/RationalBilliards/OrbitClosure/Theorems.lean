/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.OrbitClosure.AffineMeasure
import RationalBilliards.OrbitClosure.OrbifoldCharts
import RationalBilliards.Main

/-!
# The paper's `M`, and Theorems 1.1, 1.2 and 1.10 on it

Paper v14, tex 227–228: "We always regard `M` as the source of its proper immersion into the
stratum"; tex 749–752: "An affine invariant manifold is the image of a proper immersion of an
orbifold into a stratum [EMM15, Definitions 1.1–1.2].  By `M` we mean the source of this immersion,
the *intrinsic* orbit closure, and `μ` is the affine probability measure on its unit-area locus."

`P : StratumPt g κ` is the point `X_0` of the stratum, `uproj P.𝔐 P.x ∈ UStr P.𝔐` in the paper's
stratum `H₁(κ)` (zeros without names).

* (D) `MSp P`: **`M`**, the space of the branches of the orbit closure of `X_0`
  (`OrbitClosure/Branches.lean`): its points are the pairs (a point `z` of the orbit closure, a
  branch at `z`), and a branch is the germ in the stratum of a maximal linear subspace, in an
  integral period chart, that lies in the orbit closure ([EMM15, Definition 1.1]; tex 768–769,
  1008–1010).  The definition uses the orbit closure and the stratum alone;
* (D) `imm : MSp P → UStr P.𝔐`: the immersion, `(z, 𝓕) ↦ z`;
* **`space`**: `M` is a locally compact Hausdorff space with countable basis, `SL(2, ℝ)` acts
  continuously, the immersion is continuous, equivariant, proper and finite to one, its image is the
  orbit closure; near a point `(z, 𝓕)` it covers exactly the branch `𝓕`, and near `z` the orbit
  closure is the union of the finitely many branches at `z`;
* **`space_unique`**: `M` with its immersion is determined by these properties, up to a unique
  homeomorphism over the stratum;
* **`orbifold`**: near each point `M` is the quotient of an open set of the area-one locus of pairs
  of rows in `V` by a finite group of linear bijections of `V` that preserve `Ω` (tex 768–777);
* **`measure`**: exactly one measure `μ` on `M` has as image in the stratum the affine measure of
  the
  orbit closure; it is an ergodic invariant probability measure of full support (tex 225–227), and
  the immersion is injective over almost every point (tex 1004–1011);
* **`theorem_1_1_M`**, **`corollary_1_2_M`**, **`theorem_1_10_M`**: the theorems for functions and
  measures on `M`, with this `μ`; `X_0` is any point of `M` over the given surface.

In other files:
* `OrbitClosure/ConnectedOneDimension.lean`: `M` is connected (`connectedSpace_M`), the orbit of
  `X_0` is dense in it (`dense_orbit_M`), and all branches have one dimension (`one_dimension`);
* `OrbitClosure/MeasureInOrbifoldCharts.lean`: in linear charts as in `orbifold` the measure on `M`
  is a constant multiple of Lebesgue measure of the cone in `V × V` (`orbifold_with_measure`);
* `OrbitClosure/OrbifoldAtlas.lean`: these charts form an atlas: the transition maps are linear
  bijections of `V` that preserve `Ω` (`orbifold_atlas`);
* `OrbitClosure/Exponents.lean`: Theorem 1.11 on `M`;
* `Statements/Sec13_Lemmas131_132_OnM.lean`, `Statements/Sec14_Proposition141_OnM.lean`: Lemmas
  13.1, 13.2 and Proposition 14.1 on `M`.

Not said here: that `P.𝔐` and `UStr` are orbifolds themselves and that the immersion is an immersion
of orbifolds in the sense of an orbifold atlas on both sides; `M` has an atlas of linear charts with
linear transition maps (`orbifold_atlas`), in them the immersion is linear in period charts of the
level cover, and by `IsBranch` in a period chart the image of the chart is a linear subspace.

The statements on `M` itself use no Hodge theory: `space`, `space_unique` and `orbifold` depend on
one cited theorem, the existence of the affine measure of the orbit closure
(`EMM15.Stratum.orbit_closure_affine`), and `measure` on none.  The axioms of the three theorems of
the introduction on `M` are those of `Sec01_Theorems/SourceOfImmersion.lean`.  No `sorry`.
-/

open Set Filter Topology MeasureTheory Dynamics
open scoped ENNReal MatrixGroups BoundedContinuousFunction Dynamics

namespace RationalBilliards
namespace Sat22M

open RationalBilliards.Main Moduli Sat19 Sat21 Sat20U Sec13 Thm18 CoverProper

variable {g m : ℕ} {κ : Fin m → ℕ}

/-- (D) **the paper's `M`** for the surface `X_0 = P` -/
abbrev MSp (P : StratumPt g κ) : Type := OrbitSrc P.𝔐 (uproj P.𝔐 P.x)

/-- the marked cover of the orbit closure, with its Hodge data -/
theorem exists_setup (P : StratumPt g κ) (ho : IsOrdinary g κ) {μ : Measure (unitAreaLocus P.A)}
    (hμ : IsOrbitMeasure g κ P.x μ) :
    ∃ G : Thm18.Cover (g := g) (κ := κ) μ, Setup P.𝔐 (.ofCover G) (uproj P.𝔐 P.x) := by
  obtain ⟨G, hG⟩ := exists_cover P ho hμ
  refine ⟨G, hG, ?_⟩
  rw [← Source.range_stratum (G := G) P.cover.toCoverGeom hμ.support]
  ext z
  constructor
  · rintro ⟨p, rfl⟩; exact ⟨Quotient.mk _ p, rfl⟩
  · rintro ⟨n, rfl⟩
    induction n using Quotient.inductionOn with
    | h p => exact ⟨p, rfl⟩

/-- **a cover of the orbit closure with period rows, without Hodge data**: the statements on the
space `M` and its measure use this one, and of the cited theorems only the existence of the affine
measure [EMM15, Theorem 2.1] -/
theorem exists_dev (P : StratumPt g κ) {μ : Measure (unitAreaLocus P.A)}
    (hμ : IsOrbitMeasure g κ P.x μ) :
    ∃ G : DevCover (g := g) (κ := κ) μ, Setup P.𝔐 G (uproj P.𝔐 P.x) := by
  obtain ⟨G, hG⟩ := exists_devCover P.𝔐 hμ.affine P.x hμ.support
  have H := P.cover.toCoverGeom
  refine ⟨G, hG, ?_⟩
  have h1 : range (F P.𝔐 G) = uproj P.𝔐 '' μ.support := by
    ext z
    constructor
    · rintro ⟨p, rfl⟩; exact ⟨_, G.pr_mem p, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨p, rfl⟩ := G.pr_surj x hx
      exact ⟨p, rfl⟩
  rw [h1, hμ.support]
  refine subset_antisymm ?_ (closure_minimal ?_ ((isProperMap_uproj H).isClosedMap _
    isClosed_closure))
  · refine (image_closure_subset_closure_image (continuous_uproj P.𝔐)).trans (closure_mono ?_)
    rintro _ ⟨_, ⟨h, rfl⟩, rfl⟩
    exact ⟨h, rfl⟩
  · rintro _ ⟨h, rfl⟩
    exact ⟨h • P.x, subset_closure ⟨h, rfl⟩, rfl⟩

/-- the affine measure of the orbit closure exists [EMM15, Theorem 2.1] -/
theorem exists_affine (P : StratumPt g κ) (ho : IsOrdinary g κ) :
    ∃ μ, IsOrbitMeasure g κ P.x μ := by
  have hcov : P.𝔐.CoverFacts := SurfaceModel.CoverFacts.ofGeom P.cover.toCoverGeom
  obtain ⟨μ, h1, h2, h3⟩ := EMM15.orbit_closure_affine ho.1 ho.2 P.𝔐 P.x
  exact ⟨μ, h1, h2, h3⟩

/-- **The space `M` and its proper immersion** (tex 227–228, 749–756, 1004–1012) -/
theorem space (P : StratumPt g κ) (ho : IsOrdinary g κ) :
    T2Space (MSp P) ∧ LocallyCompactSpace (MSp P) ∧ SecondCountableTopology (MSp P) ∧
    ContinuousSMul SL(2, ℝ) (MSp P) ∧
    (∀ (h : SL(2, ℝ)) (n : MSp P), (h • n).imm = h • n.imm) ∧
    IsProperMap (OrbitSrc.imm : MSp P → UStr P.𝔐) ∧
    range (OrbitSrc.imm : MSp P → UStr P.𝔐) =
      closure (MulAction.orbit SL(2, ℝ) (uproj P.𝔐 P.x)) ∧
    (∀ z, (OrbitSrc.imm ⁻¹' {z} : Set (MSp P)).Finite) ∧
    (∀ n : MSp P, Filter.map OrbitSrc.imm (𝓝 n) = n.br) ∧
    ∀ z, 𝓝[closure (MulAction.orbit SL(2, ℝ) (uproj P.𝔐 P.x))] z =
      ⨆ n : {n : MSp P // n.imm = z}, n.1.br := by
  obtain ⟨μ, hμ⟩ := exists_affine P ho
  obtain ⟨G, hG⟩ := exists_dev P hμ
  have H := P.cover.toCoverGeom
  exact ⟨t2Space H hG, locallyCompact H hG, secondCountable H hG, continuousSMul H hG,
    OrbitSrc.imm_smul, isProperMap_imm H hG, range_imm H hG, finite_fibre H hG,
    map_imm_nhds H hG, nhdsWithin_eq H hG⟩

/-- **`M` is unique**: a space with a proper map to the stratum whose local images are the branches
of the orbit closure, each of them once, is `M` -/
theorem space_unique (P : StratumPt g κ) (ho : IsOrdinary g κ) {N : Type*} [TopologicalSpace N]
    {j : N → UStr P.𝔐} (hj : IsProperMap j)
    (hb : ∀ n, IsBranch P.𝔐 (closure (MulAction.orbit SL(2, ℝ) (uproj P.𝔐 P.x))) (j n)
      (Filter.map j (𝓝 n)))
    (hinj : ∀ n n', j n = j n' → Filter.map j (𝓝 n) = Filter.map j (𝓝 n') → n = n')
    (hsurj : ∀ z 𝓕, IsBranch P.𝔐 (closure (MulAction.orbit SL(2, ℝ) (uproj P.𝔐 P.x))) z 𝓕 →
      ∃ n, j n = z ∧ Filter.map j (𝓝 n) = 𝓕) :
    ∃! Φ : N ≃ₜ MSp P, ∀ n, (Φ n).imm = j n := by
  obtain ⟨μ, hμ⟩ := exists_affine P ho
  obtain ⟨G, hG⟩ := exists_dev P hμ
  exact unique P.cover.toCoverGeom hG hj hb hinj hsurj

/-- **`M` is an orbifold with linear charts** (tex 749–756, 768–777): near every point it is `O/Δ`,
`O` an open set of the area-one locus `{Ω(x, y) = 1}` of `V × V`, `V = ℝ^d`, and `Δ` a finite
group of
linear bijections of `V` that preserve `Ω` -/
theorem orbifold (P : StratumPt g κ) (ho : IsOrdinary g κ) (n : MSp P) :
    ∃ (d : ℕ) (Om : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ) →ₗ[ℝ] ℝ) (z : PeriodSpace d)
      (Δ : Subgroup ((Fin d → ℝ) ≃ₗ[ℝ] (Fin d → ℝ))) (O : Set (PeriodSpace d))
      (ψ : PeriodSpace d → MSp P),
      Om z.1 z.2 = 1 ∧ Finite Δ ∧
      (∀ B ∈ Δ, Sat19Com.pm B z = z ∧ ∀ u v, Om (B u) (B v) = Om u v) ∧
      O ⊆ {y | Om y.1 y.2 = 1} ∧ (∀ y ∈ O, O ∈ 𝓝[{y | Om y.1 y.2 = 1}] y) ∧ z ∈ O ∧
      (∀ B ∈ Δ, ∀ y ∈ O, Sat19Com.pm B y ∈ O) ∧ ψ z = n ∧
      (∀ y ∈ O, Filter.map ψ (𝓝[O] y) = 𝓝 (ψ y)) ∧
      ∀ y ∈ O, ∀ y' ∈ O, ψ y = ψ y' ↔ ∃ B ∈ Δ, y' = Sat19Com.pm B y := by
  obtain ⟨μ, hμ⟩ := exists_affine P ho
  obtain ⟨G, hG⟩ := exists_dev P hμ
  exact orbifold_chart P.cover.toCoverGeom hG n

/-- **The affine measure on `M`** (tex 225–227, 751–752) -/
theorem measure (P : StratumPt g κ) {μ : Measure (unitAreaLocus P.A)}
    (hμ : IsOrbitMeasure g κ P.x μ) :
    (∃! ν : Measure (MSp P), ν.map OrbitSrc.imm = μ.map (uproj P.𝔐)) ∧
    ∀ ν : Measure (MSp P), ν.map OrbitSrc.imm = μ.map (uproj P.𝔐) →
      IsProbabilityMeasure ν ∧ ErgodicSMul SL(2, ℝ) (MSp P) ν ∧ ν.support = univ ∧
      ∀ᵐ n ∂ν, ∀ n' : MSp P, n'.imm = n.imm → n' = n := by
  obtain ⟨G, hG⟩ := exists_dev P hμ
  have H := P.cover.toCoverGeom
  have := hμ.affine.isProbabilityMeasure
  obtain ⟨ν₀, h0⟩ := exists_meas H hG
  exact ⟨⟨ν₀, h0, fun ν hν => meas_unique H hG hμ.affine hν h0⟩, fun ν hν =>
    ⟨isProbabilityMeasure_meas H hG hν, ergodic_meas H hG hμ.affine hν hμ.ergodic,
      support_meas H hG hν, ae_injective H hG hμ.affine hν⟩⟩

/-- the same orbit closure from another surface of the level cover over `X_0` -/
lemma orbitMeasure_of_imm (P : StratumPt g κ) {μ : Measure (unitAreaLocus P.A)}
    (hμ : IsOrbitMeasure g κ P.x μ) {y : unitAreaLocus P.A} (hy : y ∈ μ.support)
    (h : uproj P.𝔐 y = uproj P.𝔐 P.x) : IsOrbitMeasure g κ y μ := by
  refine ⟨hμ.affine, hμ.ergodic, ?_⟩
  rw [hμ.support]
  exact (closure_eq_of_mem_uLocus P.cover.toCoverGeom (hμ.support ▸ hy)
    ⟨y, subset_closure (MulAction.mem_orbit_self y), (uproj_eq_iff P.𝔐).1 h⟩).symm

/-- **Theorem 1.1 (Individual circle limit) on `M`** (tex 230–237) -/
theorem theorem_1_1_M (P : StratumPt g κ) (ho : IsOrdinary g κ) {μ : Measure (unitAreaLocus P.A)}
    (hμ : IsOrbitMeasure g κ P.x μ) {ν : Measure (MSp P)}
    (hν : ν.map OrbitSrc.imm = μ.map (uproj P.𝔐)) {X₀ : MSp P} (hX : X₀.imm = uproj P.𝔐 P.x)
    (φ : MSp P →ᵇ ℝ) :
    Tendsto (fun t : ℝ => (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..2 * Real.pi,
      φ ((SL2.aSL t * SL2.rSL θ) • X₀)) atTop (𝓝 (∫ n, φ n ∂ν)) := by
  obtain ⟨G, hG⟩ := exists_setup P ho hμ
  have H := P.cover.toCoverGeom
  rw [meas_unique H hG hμ.affine hν (map_imm_meas H hG)]
  obtain ⟨p, rfl⟩ := surjective_toM H hG X₀
  let P' : StratumPt g κ := { P with x := G.pr p }
  exact (source H hG).circle P' ho.1 ho.2 (orbitMeasure_of_imm P hμ (G.pr_mem p) hX) hG.prop
    (p₀ := p) rfl φ

/-- **Corollary 1.2 (Arcs) on `M`** (tex 246–252): `w` is the density on the arc `s ↦ k s`,
`k = r` or `k = u` -/
theorem corollary_1_2_M (P : StratumPt g κ) (ho : IsOrdinary g κ) {μ : Measure (unitAreaLocus P.A)}
    (hμ : IsOrbitMeasure g κ P.x μ) {ν : Measure (MSp P)}
    (hν : ν.map OrbitSrc.imm = μ.map (uproj P.𝔐)) {X₀ : MSp P} (hX : X₀.imm = uproj P.𝔐 P.x)
    {α β : ℝ} (hαβ : α < β) {w : ℝ → ℝ} (hw0 : ∀ s, 0 ≤ w s)
    (hwi : IntervalIntegrable w volume α β) (hw1 : ∫ s in α..β, w s = 1) {k : ℝ → SL(2, ℝ)}
    (hk : k = SL2.rSL ∧ β ≤ α + 2 * Real.pi ∨ k = SL2.uSL) (φ : MSp P →ᵇ ℝ) :
    Tendsto (fun t : ℝ => ∫ s in α..β, w s * φ ((SL2.aSL t * k s) • X₀)) atTop
      (𝓝 (∫ n, φ n ∂ν)) := by
  obtain ⟨G, hG⟩ := exists_setup P ho hμ
  have H := P.cover.toCoverGeom
  rw [meas_unique H hG hμ.affine hν (map_imm_meas H hG)]
  obtain ⟨p, rfl⟩ := surjective_toM H hG X₀
  let P' : StratumPt g κ := { P with x := G.pr p }
  exact (source H hG).arcs P' ho.1 ho.2 (orbitMeasure_of_imm P hμ (G.pr_mem p) hX) hG.prop
    (p₀ := p) rfl hαβ hw0 hwi hw1 hk φ

/-- **Theorem 1.10 (Backward moment criterion) on `M`** (tex 471–480): a `U`-invariant probability
measure `ρ` on `M` with the backward moments is `μ`.  The loci are the affine invariant manifolds of
the stratum that do not contain the image of `M` (`BackwardMoments`), `f` is any family of heights
for them -/
theorem theorem_1_10_M (P : StratumPt g κ) (ho : IsOrdinary g κ) {μ : Measure (unitAreaLocus P.A)}
    (hμ : IsOrbitMeasure g κ P.x μ) {ν : Measure (MSp P)}
    (hν : ν.map OrbitSrc.imm = μ.map (uproj P.𝔐)) {f : Set (UStr P.𝔐) → UStr P.𝔐 → ℝ≥0∞}
    (hf : ∀ L ∈ Loci P.𝔐, IsRegularHeight L (f L)) (ρ : Measure (MSp P)) [IsProbabilityMeasure ρ]
    (hb : BackwardMoments P.𝔐 OrbitSrc.imm f (uproj P.𝔐 P.x) ρ) : ρ = ν := by
  obtain ⟨G, hG⟩ := exists_setup P ho hμ
  have H := P.cover.toCoverGeom
  have := t2Space H hG
  rw [meas_unique H hG hμ.affine hν (map_imm_meas H hG)]
  exact (source H hG).backward P ho.1 ho.2 hμ hG.prop hf ρ
    (by rw [(surjective_π H hG).range_eq, compl_univ, measure_empty]) hb

/-- **The paper's `M` with the theorems of the introduction on it.**  For every surface `Z` of area
one with zeros of positive order: `Z` is a point `P` of a stratum, and for every such `P` there is
exactly one ergodic affine measure `μ` on the orbit closure and exactly one measure `ν` on `M` over
it; `M` is locally compact, Hausdorff, with countable basis, properly immersed with image the orbit
closure and finite to one; the image of a small neighbourhood of a point of `M` over `z` is a branch
of the orbit closure at `z`, that is, the germ of a maximal linear subspace in a period chart that
lies in the orbit closure ([EMM15, Definition 1.1], `IsBranch`), and every branch at `z` belongs to
exactly one point of `M` over `z`; `ν` is an ergodic invariant probability measure of full support
and the immersion is injective over `ν`-almost every point; the circle averages of every bounded
continuous function on `M` converge to its mean (Theorem 1.1), so do the arcs (Corollary 1.2), and
the backward moment criterion holds on `M` (Theorem 1.10).

Not in this theorem, but proved: near every point `M` is the quotient of an open set of the area-one
locus of `V × V` by a finite linear group (`orbifold`); `M` is connected and all branches have one
dimension (`connectedSpace_M`, `one_dimension`); `ν` is in linear charts a constant multiple of
Lebesgue measure of the cone (`orbifold_with_measure`); Theorem 1.11 holds on `M`
(`theorem_1_11_M`). -/
theorem main (Z : MarkedSurface) (hZ : ∀ i, 1 ≤ Z.κ i) :
    (∃ (g : ℕ) (P : StratumPt g Z.κ), P.IsPt Z) ∧
    ∀ (g : ℕ) (P : StratumPt g Z.κ), P.IsPt Z →
      (T2Space (MSp P) ∧ LocallyCompactSpace (MSp P) ∧ SecondCountableTopology (MSp P) ∧
        ContinuousSMul SL(2, ℝ) (MSp P)) ∧
      (IsProperMap (OrbitSrc.imm : MSp P → UStr P.𝔐) ∧
        range (OrbitSrc.imm : MSp P → UStr P.𝔐) =
          closure (MulAction.orbit SL(2, ℝ) (uproj P.𝔐 P.x)) ∧
        ∀ z, (OrbitSrc.imm ⁻¹' {z} : Set (MSp P)).Finite) ∧
      ((∀ n : MSp P, IsBranch P.𝔐 (closure (MulAction.orbit SL(2, ℝ) (uproj P.𝔐 P.x))) n.imm
          (Filter.map OrbitSrc.imm (𝓝 n))) ∧
        ∀ z 𝓕, IsBranch P.𝔐 (closure (MulAction.orbit SL(2, ℝ) (uproj P.𝔐 P.x))) z 𝓕 →
          ∃! n : MSp P, n.imm = z ∧ Filter.map OrbitSrc.imm (𝓝 n) = 𝓕) ∧
      (∃! μ, IsOrbitMeasure g Z.κ P.x μ) ∧
      ∀ μ : Measure (unitAreaLocus P.A), IsOrbitMeasure g Z.κ P.x μ →
        (∃! ν : Measure (MSp P), ν.map OrbitSrc.imm = μ.map (uproj P.𝔐)) ∧
        ∀ ν : Measure (MSp P), ν.map OrbitSrc.imm = μ.map (uproj P.𝔐) →
          (IsProbabilityMeasure ν ∧ ErgodicSMul SL(2, ℝ) (MSp P) ν ∧ ν.support = univ ∧
            ∀ᵐ n ∂ν, ∀ n' : MSp P, n'.imm = n.imm → n' = n) ∧
          (∀ X₀ : MSp P, X₀.imm = uproj P.𝔐 P.x → ∀ φ : MSp P →ᵇ ℝ,
            Tendsto (fun t : ℝ => (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..2 * Real.pi,
              φ ((SL2.aSL t * SL2.rSL θ) • X₀)) atTop (𝓝 (∫ n, φ n ∂ν))) ∧
          (∀ X₀ : MSp P, X₀.imm = uproj P.𝔐 P.x → ∀ (α β : ℝ), α < β → ∀ w : ℝ → ℝ,
            (∀ s, 0 ≤ w s) → IntervalIntegrable w volume α β → ∫ s in α..β, w s = 1 →
            ∀ k : ℝ → SL(2, ℝ), (k = SL2.rSL ∧ β ≤ α + 2 * Real.pi ∨ k = SL2.uSL) →
            ∀ φ : MSp P →ᵇ ℝ,
              Tendsto (fun t : ℝ => ∫ s in α..β, w s * φ ((SL2.aSL t * k s) • X₀)) atTop
                (𝓝 (∫ n, φ n ∂ν))) ∧
          ∀ f : Set (UStr P.𝔐) → UStr P.𝔐 → ℝ≥0∞, (∀ L ∈ Loci P.𝔐, IsRegularHeight L (f L)) →
            ∀ ρ : Measure (MSp P), IsProbabilityMeasure ρ →
              BackwardMoments P.𝔐 OrbitSrc.imm f (uproj P.𝔐 P.x) ρ → ρ = ν := by
  refine ⟨strataFacts Z, fun g P _ => ?_⟩
  have ho := isOrdinary_of P.admissible hZ
  obtain ⟨a1, a2, a3, a4, -, a5, a6, a7, a8, -⟩ := space P ho
  refine ⟨⟨a1, a2, a3, a4⟩, ⟨a5, a6, a7⟩, ⟨fun n => a8 n ▸ n.2, fun z 𝓕 h =>
    ⟨⟨(z, 𝓕), h⟩, ⟨rfl, a8 _⟩, fun n hn => OrbitSrc.ext hn.1 ((a8 n).symm.trans hn.2)⟩⟩,
    orbitMeasure P ho, fun μ hμ => ?_⟩
  obtain ⟨b1, b2⟩ := measure P hμ
  exact ⟨b1, fun ν hν => ⟨b2 ν hν, fun X₀ hX φ => theorem_1_1_M P ho hμ hν hX φ,
    fun X₀ hX α β hαβ w h0 hi h1 k hk φ => corollary_1_2_M P ho hμ hν hX hαβ h0 hi h1 hk φ,
    fun f hf ρ _ hb => theorem_1_10_M P ho hμ hν hf ρ hb⟩⟩

end Sat22M
end RationalBilliards
