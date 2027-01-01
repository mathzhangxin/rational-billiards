/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec01_Theorems.BilliardCounting
import RationalBilliards.Sec14_Billiards.RectangleCounting
import RationalBilliards.Sec01_Theorems.DoubleZeroSurfaces
import RationalBilliards.Sec01_Theorems.SurfacesInStrata
import RationalBilliards.Sec01_Theorems.RationalAngles
import RationalBilliards.Sec15_LShape.VeechFormula
import RationalBilliards.Sec15_LShape.BirthOfCylinders
import RationalBilliards.Sec15_LShape.McMullenClassification
import RationalBilliards.Sec01_Theorems.SourceOfImmersion
import RationalBilliards.Sec01_Theorems.ExponentsOneList
import RationalBilliards.Sec01_Theorems.CoversOfOneSurface
import RationalBilliards.Sec01_Theorems.CylinderCountingUnlabelled
import RationalBilliards.Sec01_Theorems.LShapeCylindersCut
import RationalBilliards.Sec01_Theorems.ConstantsCompared

/-!
# The theorems of the introduction

Paper v14, "Expanding circles and periodic families in rational billiards", Section 1.2 (tex
211–505).  "tex N" is a line of version 14.  The numbers of the theorems are those of version 21 of
the paper, which has the new Theorem 1.6 and Remark 1.7 (saddle connections, Sections 1.2 and 14.4):
Theorems 1.8, 1.9, 1.10, 1.11 are Theorems 1.6, 1.7, 1.8, 1.9 of the versions 14 to 20.  Each
theorem has its number and its lines.

## Hypotheses

**None**, beyond those of the paper.  The axioms are the cited theorems of
`Axioms/ExternalCited.lean` and `Axioms/External.lean`; the list for each theorem is printed at the
end of the file.  Three classical facts that the paper uses are theorems of this project, without an
axiom:

* `Sat19.strataFacts` (`Sec01_Theorems/SurfacesInStrata.lean`): "We regard `X_0` as a point of the
  unit-area locus of its stratum" (tex 221–224).  Every marked translation surface of area one is a
  point of a finite normal level cover of a component of its stratum, a manifold with period
  coordinates whose Masur–Veech measure is finite.  The space, its charts, the actions, the area,
  the measure and the deck group are constructed in `Strata/*`;
* `Sq.mcMullenDistinct`: the part of McMullen's classification of the square-tiled surfaces of
  `H(2)` that Theorems 1.8 and 1.9 use (tex 5967–5969);
* `Sq.veechFormula`: Veech's orbit formula for square-tiled surfaces (tex 5782–5787).

## How the objects of the paper are read

* **Surfaces.**  A marked translation surface is a `MarkedSurface` (tex 255–260), of area one; `X_0`
  of Theorem 1.1 is one all of whose marked points are zeros (`∀ i, 1 ≤ Z.κ i`); then its genus is
  at least two (`isOrdinary_of`).  `Z.κ` is the list `κ` of the orders.
* **Points of the stratum.**  `P : StratumPt g κ` is a finite level cover `P.X` of a component of
  the stratum with a point `P.x` of its unit area locus; `P.IsPt Z` says that this point is the
  surface `Z`.  Such a `P` exists for every `Z` (`exists_point`), and the conclusions hold for every
  one.
* **Labels.**  Three spaces belong to `P`.  The zeros of the paper have orders and no names.
  - `UStr P.𝔐` is the **stratum `H₁(κ)` of the paper** (the component of `X_0`): surfaces of area
    one up to isomorphisms that may permute the zeros; `uproj P.𝔐 P.x` is `X_0` as a point of it.
    Theorems 1.1, 1.2 and 1.10 are stated there.
  - `P.𝔐.Stratum` is the stratum with *labelled* zeros, a finite cover; `P.pt` is `X` as a point of
    it.  The measure `μ_X` and Theorems 1.3 and 1.4 are stated with it.  The paper has the image of
    this measure under forgetting the labels, `forget P.𝔐`; `muX_unlabelled` says that the image
    has the properties of `μ_X` (the clause on period coordinates is in `Paper.muX_unlabelled`,
    `Statements/Sec01_MeasuresWithoutNames.lean`), that `N_Y(L)` and `c_cyl(μ_X)` do not depend on
    the labels, and that Theorem 1.3 holds there.
  - `unitAreaLocus P.A` is the unit area locus of the level cover.
* **`M` and `μ`.**  `IsOrbitMeasure g κ P.x μ` says that `μ` is the ergodic affine probability
  measure of the closure of the orbit of `P.x` in the level cover; it exists and is unique
  (`orbitMeasure`). The paper regards `M` "as the source of its proper immersion into the stratum"
  (tex 227–228).  This space is constructed in `OrbitClosure/Branches.lean` (`Sat22M.MSp P`: the
  points of the orbit closure in the stratum with the branches at them), and
  `OrbitClosure/Theorems.lean` states Theorems 1.1, 1.2 and 1.10 for it (`Sat22M.main`),
  `OrbitClosure/Exponents.lean` Theorem 1.11 (`Sat22M.theorem_1_11_M`).  In this file the
  statements on `M` are for **every** space `N` between `M̃/Γ` and the stratum
  (`Source P.𝔐 G N`: the immersion of `M̃/Γ` is a composition `M̃/Γ → N → H₁(κ)` of continuous
  equivariant maps).  Here `M̃` is the marked cover of the orbit closure (`G : Thm18.Cover μ`), and
  its quotient `M̃/Γ = CoverProper.OrbitSp G` by the deck group is the source of the immersion over
  the level cover, a finite cover of `M` (tex 752–754).  `M` is such a space (`Sat22M.source`);
  others are `M̃/Γ`, the level cover and the stratum.  The measure `μ` on `N` is `S.meas`.
* `μ_X` is `IsMuX`, proved to exist and to be unique (`measure_muX`).
* "`limsup = ∞`" is "not bounded for large `R`".
-/

open MeasureTheory Set Filter Topology Dynamics Function
open scoped Manifold MatrixGroups ENNReal BoundedContinuousFunction Real

namespace RationalBilliards
namespace Main

open Moduli Sec13 Sat13 Sat18Cnt Sat19 CoverProper Sat21

/-- (D) `X` is a point of its stratum: "We regard `X_0` as a point of the unit-area locus of its
stratum" (tex 221–224) -/
theorem exists_point (Z : MarkedSurface) :
    ∃ (g : ℕ) (P : StratumPt g Z.κ), P.IsPt Z := strataFacts Z

/-- a surface all of whose marked points are zeros has genus at least two -/
lemma isOrdinary_of {g m : ℕ} {κ : Fin m → ℕ} (h : IsAdmissibleAbelianStratum g κ)
    (hκ : ∀ i, 1 ≤ κ i) : IsOrdinary g κ := by
  refine ⟨?_, hκ⟩
  obtain ⟨hg, hm, hs⟩ := h
  have h1 : κ ⟨0, hm⟩ ≤ ∑ i, κ i := Finset.single_le_sum (fun i _ => Nat.zero_le _)
    (Finset.mem_univ _)
  have h2 := hκ ⟨0, hm⟩
  omega

/-- **The affine measure of the orbit closure exists and is unique** (tex 225–227; [EMM15, Theorem
2.1]) -/
theorem orbitMeasure {g m : ℕ} {κ : Fin m → ℕ} (P : StratumPt g κ)
    (ho : IsOrdinary g κ) : ∃! μ, IsOrbitMeasure g κ P.x μ := by
  obtain ⟨μ, hμ⟩ := P.exists_orbitMeasure ho
  exact ⟨μ, hμ, fun η hη => Sat15.affineUnique P.x μ hμ.affine hμ.ergodic hμ.support η
    hη.affine hη.ergodic hη.support⟩

/-! ### Theorem 1.1 and Corollary 1.2 -/

/-- **the marked cover of an orbit closure**, constructed: `G` is proper over the closure of the
orbit in the level cover, so `M̃/Γ` is the source of its proper immersion -/
theorem exists_cover {g m : ℕ} {κ : Fin m → ℕ} (P : StratumPt g κ) (ho : IsOrdinary g κ)
    {μ : Measure (unitAreaLocus P.A)} (hμ : IsOrbitMeasure g κ P.x μ) :
    ∃ G : Thm18.Cover (g := g) (κ := κ) μ, Sat7.ProperMod G := by
  obtain ⟨⟨-, C, hC⟩⟩ := P.base ho.1 ho.2 hμ
  exact ⟨C.G.toCover, hC⟩

/-- **Theorem 1.1 (Individual circle limit)** (tex 230–237).  For `X_0` of area one, genus at least
two, marked at its zeros, `μ` the affine measure of its orbit closure `M`: the circle averages of
every bounded continuous function converge to its mean, along all times.

* First statement: functions on the stratum `H₁(κ)`; the measure is the image of `μ`.
* Second statement: functions on `M`.  The marked cover `M̃` of the orbit closure exists; for every
  one, proper over the orbit closure, and every space `N` between `M̃/Γ` and the stratum, for
  instance `M` (see the head of the file), the averages of `φ : N → ℝ` over the circle through the
  image of `p₀ ∈ M̃`, a point over `X_0`, converge to the mean for `μ` on `N`. -/
theorem theorem_1_1 (Z : MarkedSurface) (hZ : ∀ i, 1 ≤ Z.κ i) :
    (∃ (g : ℕ) (P : StratumPt g Z.κ), P.IsPt Z) ∧
    ∀ (g : ℕ) (P : StratumPt g Z.κ), P.IsPt Z → (∃! μ, IsOrbitMeasure g Z.κ P.x μ) ∧
      ∀ μ : Measure (unitAreaLocus P.A), IsOrbitMeasure g Z.κ P.x μ →
        (∀ φ : UStr P.𝔐 →ᵇ ℝ, Tendsto (fun t : ℝ => (2 * π)⁻¹ *
          ∫ θ in (0 : ℝ)..2 * π, φ ((SL2.aSL t * SL2.rSL θ) • uproj P.𝔐 P.x)) atTop
          (𝓝 (∫ z, φ z ∂(μ.map (uproj P.𝔐))))) ∧
        (∃ G : Thm18.Cover (g := g) (κ := Z.κ) μ, Sat7.ProperMod G) ∧
        ∀ G : Thm18.Cover (g := g) (κ := Z.κ) μ, Sat7.ProperMod G →
          ∀ (N : Type) [TopologicalSpace N] [MulAction SL(2, ℝ) N] [MeasurableSpace N]
            [BorelSpace N] (S : Source P.𝔐 G N) (p₀ : G.Mt), G.pr p₀ = P.x → ∀ φ : N →ᵇ ℝ,
              Tendsto (fun t : ℝ => (2 * π)⁻¹ * ∫ θ in (0 : ℝ)..2 * π,
                φ ((SL2.aSL t * SL2.rSL θ) • S.π (Quotient.mk _ p₀))) atTop
                (𝓝 (∫ n, φ n ∂S.meas)) := by
  refine ⟨strataFacts Z, fun g P _ => ?_⟩
  have ho := isOrdinary_of P.admissible hZ
  refine ⟨orbitMeasure P ho, fun μ hμ => ⟨fun φ => ?_, exists_cover P ho hμ,
    fun G hG N _ _ _ _ S p₀ hp₀ φ => S.circle P ho.1 ho.2 hμ hG hp₀ φ⟩⟩
  obtain ⟨G, hG⟩ := exists_cover P ho hμ
  obtain ⟨p₀, hp₀⟩ := G.pr_surj P.x
    (by rw [hμ.support]; exact subset_closure (MulAction.mem_orbit_self _))
  have h := (Source.stratum P.𝔐 G).circle P ho.1 ho.2 hμ hG hp₀ φ
  rw [Source.meas_stratum] at h
  rw [← hp₀]
  exact h

/-- **Corollary 1.2 (Arcs)** (tex 246–252).  `λ` is the measure with density `w` on the circle arc
`{r_θ X_0 : α ≤ θ ≤ β}` or on the horocycle arc `{u_s X_0 : α ≤ s ≤ β}`: `(a_t)_* λ → μ`, tested on
the bounded continuous functions on the stratum, and on `M` in the sense of Theorem 1.1.  An arc of
the circle is an interval of length at most `2 π`. -/
theorem corollary_1_2 (Z : MarkedSurface) (hZ : ∀ i, 1 ≤ Z.κ i) :
    (∃ (g : ℕ) (P : StratumPt g Z.κ), P.IsPt Z) ∧
    ∀ (g : ℕ) (P : StratumPt g Z.κ), P.IsPt Z →
      ∀ μ : Measure (unitAreaLocus P.A), IsOrbitMeasure g Z.κ P.x μ →
      ∀ (α β : ℝ), α < β → ∀ w : ℝ → ℝ, (∀ s, 0 ≤ w s) → IntervalIntegrable w volume α β →
        ∫ s in α..β, w s = 1 → ∀ k : ℝ → SL(2, ℝ),
        (k = SL2.rSL ∧ β ≤ α + 2 * π ∨ k = SL2.uSL) →
        (∀ φ : UStr P.𝔐 →ᵇ ℝ, Tendsto (fun t : ℝ => ∫ s in α..β,
          w s * φ ((SL2.aSL t * k s) • uproj P.𝔐 P.x)) atTop
          (𝓝 (∫ z, φ z ∂(μ.map (uproj P.𝔐))))) ∧
        ∀ G : Thm18.Cover (g := g) (κ := Z.κ) μ, Sat7.ProperMod G →
          ∀ (N : Type) [TopologicalSpace N] [MulAction SL(2, ℝ) N] [MeasurableSpace N]
            [BorelSpace N] (S : Source P.𝔐 G N) (p₀ : G.Mt), G.pr p₀ = P.x → ∀ φ : N →ᵇ ℝ,
              Tendsto (fun t : ℝ => ∫ s in α..β,
                w s * φ ((SL2.aSL t * k s) • S.π (Quotient.mk _ p₀))) atTop
                (𝓝 (∫ n, φ n ∂S.meas)) := by
  refine ⟨strataFacts Z, fun g P _ μ hμ α β hαβ w hw0 hwi hw1 k hk => ?_⟩
  have ho := isOrdinary_of P.admissible hZ
  refine ⟨fun φ => ?_, fun G hG N _ _ _ _ S p₀ hp₀ φ =>
    S.arcs P ho.1 ho.2 hμ hG hp₀ hαβ hw0 hwi hw1 hk φ⟩
  obtain ⟨G, hG⟩ := exists_cover P ho hμ
  obtain ⟨p₀, hp₀⟩ := G.pr_surj P.x
    (by rw [hμ.support]; exact subset_closure (MulAction.mem_orbit_self _))
  have h := (Source.stratum P.𝔐 G).arcs P ho.1 ho.2 hμ hG hp₀ hαβ hw0 hwi hw1 hk φ
  rw [Source.meas_stratum] at h
  rw [← hp₀]
  exact h

/-! ### The measure `μ_X` and Theorem 1.3 -/

/-- **The measure `μ_X`** (tex 269–286), on the stratum with labelled marked points.  For every
marked translation surface `X`: `μ_X` exists and is unique (it does not depend on the cover, and the
cases agree); it is an ergodic `SL(2, ℝ)`-invariant probability measure whose support is the closure
of the orbit of `X` in the stratum; if `X` is not a torus with one marked point it is the limit of
the circle averages of `X`; for at least two marked points it is affine in period coordinates; every
surface falls under one of the three cases. -/
theorem measure_muX (Z : MarkedSurface) :
    (∃ (g : ℕ) (P : StratumPt g Z.κ), P.IsPt Z) ∧
    ∀ (g : ℕ) (P : StratumPt g Z.κ), P.IsPt Z →
      (IsOrdinary g Z.κ ∨ IsTorusOne Z.κ ∨ 2 ≤ Z.m) ∧ (∃! ν, IsMuX P ν) ∧
      ∀ ν, IsMuX P ν → IsProbabilityMeasure ν ∧ ErgodicSMul SL(2, ℝ) P.𝔐.Stratum ν ∧
        ν.support = closure (MulAction.orbit SL(2, ℝ) P.pt) ∧
        (¬ IsTorusOne Z.κ → ∀ φ : P.𝔐.Stratum →ᵇ ℝ, Tendsto (fun t : ℝ => (2 * π)⁻¹ *
          ∫ θ in (0 : ℝ)..2 * π, φ ((SL2.aSL t * SL2.rSL θ) • P.pt)) atTop (𝓝 (∫ z, φ z ∂ν))) ∧
        (2 ≤ Z.m → LocallyAffine ν) := by
  refine ⟨strataFacts Z, fun g P _ => ⟨cases_complete P.admissible, ?_, fun ν hν => ?_⟩⟩
  · obtain ⟨ν, hν⟩ := exists_isMuX strataFacts P
    exact ⟨ν, hν, fun ν' hν' => hν'.unique hν⟩
  · exact ⟨hν.isProbabilityMeasure, hν.ergodic.1, hν.ergodic.2, fun ht => hν.circle ht,
      hν.locallyAffine strataFacts ⟩

/-- **`μ_X` and Theorem 1.3 on the stratum of the paper**, without names of the marked points (tex
269–303).  The image `μ'` of `μ_X` under forgetting the names is an ergodic `SL(2, ℝ)`-invariant
probability measure whose support is the closure of the orbit of `X`; if `X` is not a torus with one
marked point it is the limit of the circle averages of `X`.  The number `N_Y(L)` of cylinders is a
Borel function `uN` of the point `Y` of this stratum, `c_cyl(μ')` is `c_cyl(μ_X)`, and Theorem 1.3
holds for `μ'`: `CylAsymptotics μ' N X` says `0 < c_cyl(μ') < ∞`, `N_X(L) < ∞`,
`N_X(L) ~ π c_cyl(μ') L²`, and `∫ N_Y(L) dμ'(Y) = π c_cyl(μ') L²` for all `L > 0`. -/
theorem muX_unlabelled (Z : MarkedSurface) {g : ℕ} (P : StratumPt g Z.κ)
    {ν : Measure P.𝔐.Stratum} (hν : IsMuX P ν) :
    IsProbabilityMeasure (ν.map (forget P.𝔐)) ∧
    ErgodicSMul SL(2, ℝ) (UStr P.𝔐) (ν.map (forget P.𝔐)) ∧
    (ν.map (forget P.𝔐)).support = closure (MulAction.orbit SL(2, ℝ) (uproj P.𝔐 P.x)) ∧
    (¬ IsTorusOne Z.κ → ∀ φ : UStr P.𝔐 →ᵇ ℝ, Tendsto (fun t : ℝ => (2 * π)⁻¹ *
      ∫ θ in (0 : ℝ)..2 * π, φ ((SL2.aSL t * SL2.rSL θ) • uproj P.𝔐 P.x)) atTop
      (𝓝 (∫ z, φ z ∂(ν.map (forget P.𝔐))))) ∧
    (∀ (y : P.𝔐.Stratum) (L : ℝ), uN P.𝔐 (forget P.𝔐 y) L = cylN P.𝔐 y L) ∧
    (∀ L, Measurable fun y => (uN P.𝔐 y L : ℝ≥0∞)) ∧
    ccyl (ν.map (forget P.𝔐)) (uN P.𝔐) = ccyl ν (cylN P.𝔐) ∧
    CylAsymptotics (ν.map (forget P.𝔐)) (uN P.𝔐) (uproj P.𝔐 P.x) := by
  obtain ⟨h1, h2, h3, h4⟩ := muX_forget P hν
  exact ⟨h1, h2, h3, h4, uN_forget P.𝔐, measurable_uN P, ccyl_forget ν, cylAsymptotics_forget hν⟩

/-- **Theorem 1.3 (Cylinders on individual translation surfaces)** (tex 294–303).  Let `X` be a
marked translation surface.  Then `0 < c_cyl(μ_X) < ∞`, `N_X(L) ~ π c_cyl(μ_X) L²`, and
`∫ N_Y(L) dμ_X(Y) = π c_cyl(μ_X) L²` for all `L > 0`.

`Z.N L = N_X(L)` is the number of cylinders of `X` itself; `cylN P.𝔐 y L = N_Y(L)` for a point `y`
of the stratum; `ccyl ν N` is defined by `π c_cyl(ν) = ∫ N_Y(1) dν(Y)` (tex 286–290).  The marked
points are labelled here; for the stratum without labels see `muX_unlabelled`. -/
theorem theorem_1_3 (Z : MarkedSurface) :
    (∃ (g : ℕ) (P : StratumPt g Z.κ) (ν : Measure P.𝔐.Stratum), P.IsPt Z ∧ IsMuX P ν) ∧
    ∀ (g : ℕ) (P : StratumPt g Z.κ) (ν : Measure P.𝔐.Stratum), P.IsPt Z → IsMuX P ν →
      0 < ccyl ν (cylN P.𝔐) ∧ ccyl ν (cylN P.𝔐) < ⊤ ∧
      (∀ L, Z.N L < ⊤) ∧
      Tendsto (fun L : ℝ => ((Z.N L).toNat : ℝ) / L ^ 2) atTop
        (𝓝 (π * (ccyl ν (cylN P.𝔐)).toReal)) ∧
      ∀ L : ℝ, 0 < L → ∫⁻ y, (cylN P.𝔐 y L : ℝ≥0∞) ∂ν =
        ENNReal.ofReal (π * L ^ 2) * ccyl ν (cylN P.𝔐) := by
  constructor
  · obtain ⟨g, P, hP⟩ := strataFacts Z
    obtain ⟨ν, hν⟩ := exists_isMuX strataFacts P
    exact ⟨g, P, ν, hP, hν⟩
  · intro g P ν hP hν
    have h := hν.theorem_1_3
    obtain ⟨h1, h2⟩ := asymptotic_surface hP hν
    exact ⟨h.pos, h.lt_top, h1, h2, h.mean⟩

/-! ### Theorem 1.4 and Remark 1.5 -/

/-- **Theorem 1.4 (Periodic families in rational billiards)** (tex 324–331), for every rational
polygonal domain, "any bounded connected open polygonal domain with finitely many straight edges
whose reflections generate a finite group", slits allowed (Remark 1.5 (1), tex 345–349):
`N_Q(R) ~ C_Q R²` with `C_Q = π c_cyl(μ_{X_Q}) / (|G_Q|² area(Q))` (`CQ`), `0 < C_Q < ∞`.

`surfQ hQ hr` is `X_Q`, constructed (tex 316–322).  The case of the definition of `μ_{X_Q}` is not a
hypothesis: `X_Q` has at least two marked points (`two_le_xqN`), so it is never a torus with one. -/
theorem theorem_1_4 (Q : Table)
    (hQ : Q.IsPolygonalDomain) (hr : Q.IsRational) :
    (∃ (g : ℕ) (P : StratumPt g (surfQ hQ hr).κ) (ν : Measure P.𝔐.Stratum),
      P.IsPt (surfQ hQ hr) ∧ IsMuX P ν) ∧
    ∀ (g : ℕ) (P : StratumPt g (surfQ hQ hr).κ) (ν : Measure P.𝔐.Stratum),
      P.IsPt (surfQ hQ hr) → IsMuX P ν →
      (∀ R, (Q.billiard.familiesUpTo R).Finite) ∧ 0 < CQ Q (ccyl ν (cylN P.𝔐)) ∧
      CQ Q (ccyl ν (cylN P.𝔐)) =
        π * (ccyl ν (cylN P.𝔐)).toReal / ((Q.groupOrder : ℝ) ^ 2 * Q.area) ∧
      Tendsto (fun R => (Q.N R : ℝ) / R ^ 2) atTop (𝓝 (CQ Q (ccyl ν (cylN P.𝔐)))) := by
  refine ⟨(theorem_1_3 (surfQ hQ hr)).1, fun g P ν hP hν => ?_⟩
  obtain ⟨h1, h2, h3⟩ := theorem_1_4_table hQ hr hP hν
  exact ⟨h1, h2, rfl, h3⟩

/-- **The unfolding identity** (1.3) (tex 333–338, Proposition 14.3), for every rational polygonal
domain: `N_Q(R)` is finite and `N_Q(R) = |G_Q|⁻¹ N_{X_Q}(R/√A) + O_Q(1)`, `A = |G_Q| area(Q)`,
`X_Q = surfQ hQ hr`.  No hypothesis on strata and no cited theorem is used. -/
theorem unfolding_identity (Q : Table) (hQ : Q.IsPolygonalDomain) (hr : Q.IsRational) :
    (∀ R, (Q.billiard.familiesUpTo R).Finite) ∧
    ∃ K, ∀ R, |(Q.N R : ℝ) - ((surfQ hQ hr).N (R / √(Q.groupOrder * Q.area))).toNat /
      Q.groupOrder| ≤ K := by
  obtain ⟨hf, K, hK⟩ := Table.unfolding_identityG hQ hr
  refine ⟨hf, K, fun R => ?_⟩
  rw [← surfQ_count hQ hr R, ENat.toNat_natCast]
  exact hK R

/-- **Remark 1.5 (1)**, last sentence (tex 348–349): "This includes all simple polygons whose angles
are rational multiples of `π`".  `v 0, …, v (n - 1)` are the vertices of the polygon in their order;
the sides of the table are the segments between consecutive vertices, a side being stored as the
pair of its ends in either order; the angle at a vertex is the one between the two sides that meet
there (the interior angle `α` or `2 π - α`).  The other sentences are the definitions
`Table.IsPolygonalDomain`, `Table.IsRational`.
-/
theorem remark_1_5_1 (Q : Table) (hQ : Q.IsPolygonalDomain) {n : ℕ} (hn : 0 < n) (v : ℕ → ℂ)
    (hs : ∀ e ∈ Q.sides, ∃ i < n, e = (v i, v (i + 1)) ∨ e = (v (i + 1), v i))
    (hs' : ∀ i < n, (v i, v (i + 1)) ∈ Q.sides ∨ (v (i + 1), v i) ∈ Q.sides)
    (hv : ∀ i, v (i + n) = v i)
    (ha : ∀ i, ∃ q : ℚ,
      InnerProductGeometry.angle (v i - v (i + 1)) (v (i + 2) - v (i + 1)) = q * π) :
    Q.IsRational := Sat20.isRational_of_angles Q hQ hn v hs hs' hv ha

/-- **Remark 1.5 (2)** (tex 351–352): `C_Q` "is also the constant of the weak asymptotic formula"
(1.1), `lim (1/T) ∫₀ᵀ N_Q(eᵗ) e^{-2t} dt = C_Q` (tex 195–199) -/
theorem remark_1_5_2 (Q : Table) (hQ : Q.IsPolygonalDomain) (hr : Q.IsRational)
    {g : ℕ} {P : StratumPt g (surfQ hQ hr).κ} {ν : Measure P.𝔐.Stratum}
    (hP : P.IsPt (surfQ hQ hr)) (hν : IsMuX P ν) :
    Tendsto (fun T : ℝ => T⁻¹ * ∫ t in (0 : ℝ)..T, (Q.N (Real.exp t) : ℝ) * Real.exp (-2 * t))
      atTop (𝓝 (CQ Q (ccyl ν (cylN P.𝔐)))) := by
  obtain ⟨h1, -, -, h2⟩ := (theorem_1_4 Q hQ hr).2 g P ν hP hν
  have hm : Monotone fun t : ℝ => (Q.N (Real.exp t) : ℝ) := fun a b hab => by
    have h3 : Q.billiard.familiesUpTo (Real.exp a) ⊆ Q.billiard.familiesUpTo (Real.exp b) :=
      fun c hc x hx => (hc x hx).trans (Real.exp_le_exp.2 hab)
    exact Nat.cast_le.2 (ncard_le_ncard h3 (h1 _))
  exact Sat20.tendsto_log_average (f := fun R => (Q.N R : ℝ)) (fun T =>
    hm.intervalIntegrable.mul_continuousOn (by fun_prop)) h2

/-- a torus with one marked point has `c_cyl(μ_X) = 3/π²` (tex 361–362, Lemma 14.2) -/
theorem ccyl_torus_one {Z : MarkedSurface} {g : ℕ} {P : StratumPt g Z.κ} {ν : Measure P.𝔐.Stratum}
    (ht : IsTorusOne Z.κ) (hν : IsMuX P ν) : ccyl ν (cylN P.𝔐) = ENNReal.ofReal (3 / π ^ 2) :=
  hν.ccyl_torus ht

/-- **the count for a rectangle** (tex 363, Example 14.4): `N_Q(R)` is finite and
`N_Q(R)/R² → 3/(8πab)`.  No cited theorem is used. -/
theorem rectangle_asymptotic {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (∀ R, ((Table.rect a b).billiard.familiesUpTo R).Finite) ∧
    Tendsto (fun R => ((Table.rect a b).N R : ℝ) / R ^ 2) atTop (𝓝 (3 / (8 * π * a * b))) :=
  ⟨(unfolding_identity _ (Table.rect_isPolygonalDomain a b ha hb)
    (Table.rect_isRational a b ha hb)).1, Table.rect_asymptotic a b ha hb⟩

/-- **Remark 1.5 (3)** (tex 360–363): "For an `a × b` rectangle, `|G_Q| = 4` and `X_Q` is a torus
with four marked points.  Here `c_cyl(μ_{X_Q}) = 6/π²`, which is twice the constant `3/π²` of a
torus with one marked point (`ccyl_torus_one`), and `C_Q = 3/(8πab)`".  The limit of `N_Q(R)/R²` is
proved without a cited theorem (`rectangle_asymptotic`). -/
theorem remark_1_5_3 {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    let Z := surfQ (Table.rect_isPolygonalDomain a b ha hb) (Table.rect_isRational a b ha hb)
    (Table.rect a b).groupOrder = 4 ∧ Z.m = 4 ∧ (∀ i, Z.κ i = 0) ∧
    Tendsto (fun R => ((Table.rect a b).N R : ℝ) / R ^ 2) atTop (𝓝 (3 / (8 * π * a * b))) ∧
    (∃ (g : ℕ) (P : StratumPt g Z.κ) (ν : Measure P.𝔐.Stratum), P.IsPt Z ∧ IsMuX P ν) ∧
    ∀ (g : ℕ) (P : StratumPt g Z.κ) (ν : Measure P.𝔐.Stratum), P.IsPt Z → IsMuX P ν →
      g = 1 ∧ ccyl ν (cylN P.𝔐) = ENNReal.ofReal (6 / π ^ 2) ∧
        CQ (Table.rect a b) (ccyl ν (cylN P.𝔐)) = 3 / (8 * π * a * b) := by
  intro Z
  obtain ⟨hm, hκ⟩ := xq_rect ha hb (Table.rect_isPolygonalDomain a b ha hb)
    (Table.rect_isRational a b ha hb)
  obtain ⟨h1, h2⟩ := theorem_1_4 (Table.rect a b) (Table.rect_isPolygonalDomain a b ha hb)
    (Table.rect_isRational a b ha hb)
  have h3 := Table.rect_asymptotic a b ha hb
  refine ⟨groupOrder_rect ha hb, hm, hκ, h3, h1, fun g P ν hP hν => ?_⟩
  obtain ⟨-, -, h4, h5⟩ := h2 g P ν hP hν
  have h6 := tendsto_nhds_unique h5 h3
  refine ⟨genus_one P.admissible hκ, ?_, h6⟩
  have hfin := hν.theorem_1_3.lt_top.ne
  rw [h4, groupOrder_rect ha hb, area_rect ha hb] at h6
  have hπ := Real.pi_pos
  have h7 : (ccyl ν (cylN P.𝔐)).toReal = 6 / π ^ 2 := by
    field_simp at h6 ⊢
    push_cast at h6
    nlinarith
  rw [← h7, ENNReal.ofReal_toReal hfin]

/-! ### Theorem 1.6: saddle connections and generalized diagonals

It is not in version 14 of the paper, whose lines are cited elsewhere in this file; see Sections 1.2
and 14.4 of version 21. -/

/-- **Theorem 1.6 (i) (Saddle connections on individual translation surfaces)**.  Let `X` be a
marked translation surface.  Then `0 < c_sc(μ_X) < ∞`, `N^sc_X(L) ~ π c_sc(μ_X) L²`, and
`∫ N^sc_Y(L) dμ_X(Y) = π c_sc(μ_X) L²` for all `L > 0`.

`Z.Nsc L = N^sc_X(L)` is the number of saddle connections of `X` of length at most `L`: straight
segments that join marked points (the same one allowed) without a marked point inside, counted once,
without orientation; different ones with the same holonomy are counted separately, and the marked
points may be regular (`Sat18Cnt.Saddle`, `sadCount`).  `sadN P.𝔐 y L = N^sc_Y(L)` for a point `y`
of the stratum, a Borel function of `y` (`Sat19.measurable_sadN`), and `csc ν` is defined by
`π c_sc(ν) = ∫ N^sc_Y(1) dν(Y)`.  The marked points are labelled here; for the stratum of the paper,
without labels, see `Sat21.saddle_connections_unlabelled`. -/
theorem theorem_1_6 (Z : MarkedSurface) :
    (∃ (g : ℕ) (P : StratumPt g Z.κ) (ν : Measure P.𝔐.Stratum), P.IsPt Z ∧ IsMuX P ν) ∧
    ∀ (g : ℕ) (P : StratumPt g Z.κ) (ν : Measure P.𝔐.Stratum), P.IsPt Z → IsMuX P ν →
      0 < csc ν ∧ csc ν < ⊤ ∧
      (∀ L, Z.Nsc L < ⊤) ∧
      Tendsto (fun L : ℝ => ((Z.Nsc L).toNat : ℝ) / L ^ 2) atTop
        (𝓝 (π * (csc ν).toReal)) ∧
      ∀ L : ℝ, 0 < L → ∫⁻ y, (sadN P.𝔐 y L : ℝ≥0∞) ∂ν =
        ENNReal.ofReal (π * L ^ 2) * csc ν := saddle_connections Z

/-- **The unfolding identity for generalized diagonals** (Proposition 14.6), for every rational
polygonal domain: `D_Q(R)` is finite and `D_Q(R) = |G_Q|⁻¹ N^sc_{X_Q}(R/√A) + O_Q(1)`,
`A = |G_Q| area(Q)`, `X_Q = surfQ hQ hr`.  `D_Q(R) = Q.diagonalCount R` is the number of generalized
diagonals of `Q` of length at most `R`: billiard trajectories in `Q` that start and end at vertices
and meet no vertex in between, counted without orientation.  A diagonal that is its own reverse
counts once.  The sides of `Q` are not counted: a trajectory starts into the open set `Q`.  The
vertices are the ends of all sides of `Q`, also those of slits and holes and those of angle `π`
where a side is subdivided; they stop trajectories and are marked on `X_Q`.  No cited theorem is
used. -/
theorem diagonal_unfolding_identity (Q : Table) (hQ : Q.IsPolygonalDomain) (hr : Q.IsRational) :
    (∀ R, Q.diagonalCount R < ⊤) ∧
    ∃ K : ℝ, ∀ R, |((Q.diagonalCount R).toNat : ℝ) -
      (((surfQ hQ hr).Nsc (R / √(Q.groupOrder * Q.area))).toNat : ℝ) / Q.groupOrder| ≤ K :=
  ⟨(diagonal_identity hQ hr).1, (diagonal_identity hQ hr).2.2⟩

/-- **Theorem 1.6 (ii) (Generalized diagonals of rational polygons)**: for every rational polygonal
domain `D_Q(R) ~ c R²` with the constant `c = π c_sc(μ_{X_Q}) / (|G_Q|² area(Q))` (`DQ`), which is
positive and finite.  For `D_Q(R)`, the vertices and the sides see `diagonal_unfolding_identity`. -/
theorem theorem_1_6_billiards (Q : Table) (hQ : Q.IsPolygonalDomain) (hr : Q.IsRational) :
    (∃ (g : ℕ) (P : StratumPt g (surfQ hQ hr).κ) (ν : Measure P.𝔐.Stratum),
      P.IsPt (surfQ hQ hr) ∧ IsMuX P ν) ∧
    ∀ (g : ℕ) (P : StratumPt g (surfQ hQ hr).κ) (ν : Measure P.𝔐.Stratum),
      P.IsPt (surfQ hQ hr) → IsMuX P ν →
      0 < DQ Q (csc ν) ∧
      DQ Q (csc ν) = π * (csc ν).toReal / ((Q.groupOrder : ℝ) ^ 2 * Q.area) ∧
      Tendsto (fun R : ℝ => ((Q.diagonalCount R).toNat : ℝ) / R ^ 2) atTop
        (𝓝 (DQ Q (csc ν))) :=
  ⟨(theorem_1_6 (surfQ hQ hr)).1, fun _ _ _ hP hν =>
    ⟨(generalized_diagonals hQ hr hP hν).1, rfl, (generalized_diagonals hQ hr hP hν).2⟩⟩

/-- **Remark 1.7**: a torus with one marked point has `c_sc(μ_X) = c_cyl(μ_X) = 3/π²` -/
theorem csc_torus_one {Z : MarkedSurface} {g : ℕ} {P : StratumPt g Z.κ} {ν : Measure P.𝔐.Stratum}
    (ht : IsTorusOne Z.κ) (hν : IsMuX P ν) :
    csc ν = ENNReal.ofReal (3 / π ^ 2) ∧ ccyl ν (cylN P.𝔐) = ENNReal.ofReal (3 / π ^ 2) :=
  ⟨hν.csc_torus ht, hν.ccyl_torus ht⟩

/-- **Remark 1.7, the rectangle**: `D_Q(R)` is twice the number of the coprime pairs `m, n ≥ 1`
with `|(a m, b n)| ≤ R`, `D_Q(R)/R² → 3/(π a b)`, and `c_sc(μ_{X_Q}) = 48/π²` -/
theorem rectangle_generalized_diagonals {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    let Z := surfQ (Table.rect_isPolygonalDomain a b ha hb) (Table.rect_isRational a b ha hb)
    (∀ R, ((Table.rect a b).diagonalCount R).toNat = 2 * {p : ℕ × ℕ | 0 < p.1 ∧ 0 < p.2 ∧
      Nat.Coprime p.1 p.2 ∧ √((a * p.1) ^ 2 + (b * p.2) ^ 2) ≤ R}.ncard) ∧
    Tendsto (fun R : ℝ => (((Table.rect a b).diagonalCount R).toNat : ℝ) / R ^ 2) atTop
      (𝓝 (3 / (π * a * b))) ∧
    ∀ (g : ℕ) (P : StratumPt g Z.κ) (ν : Measure P.𝔐.Stratum), P.IsPt Z → IsMuX P ν →
      csc ν = ENNReal.ofReal (48 / π ^ 2) ∧ DQ (Table.rect a b) (csc ν) = 3 / (π * a * b) :=
  ⟨(rectangle_diagonals ha hb).2.1, (rectangle_diagonals ha hb).2.2,
    fun _ _ _ hP hν => csc_rectangle ha hb hP hν⟩

/-- **The relation between the two constants** ((1.5), Proposition 14.8): `N_X(L) ≤ N^sc_X(L)` for
all `L`, `c_cyl(μ_X) ≤ c_sc(μ_X)`, and equality holds if and only if `X` is a torus with one marked
point -/
theorem constants_compared (Z : MarkedSurface) :
    (∀ L, Z.N L ≤ Z.Nsc L) ∧
    ∀ (g : ℕ) (P : StratumPt g Z.κ) (ν : Measure P.𝔐.Stratum), P.IsPt Z → IsMuX P ν →
      ccyl ν (cylN P.𝔐) ≤ csc ν ∧ (ccyl ν (cylN P.𝔐) = csc ν ↔ IsTorusOne Z.κ) :=
  ⟨Z.N_le_Nsc, fun _ _ _ _ hν => ⟨ccyl_le_csc hν, ccyl_eq_csc_iff hν⟩⟩

/-- **(1.6)**: `D_Q(R)/N_Q(R) → c_sc(μ_{X_Q})/c_cyl(μ_{X_Q})`, and this limit is greater than one,
for every rational polygonal domain -/
theorem diagonals_per_family (Q : Table) (hQ : Q.IsPolygonalDomain) (hr : Q.IsRational)
    {g : ℕ} {P : StratumPt g (surfQ hQ hr).κ} {ν : Measure P.𝔐.Stratum}
    (hP : P.IsPt (surfQ hQ hr)) (hν : IsMuX P ν) :
    1 < (csc ν).toReal / (ccyl ν (cylN P.𝔐)).toReal ∧
    Tendsto (fun R : ℝ => ((Q.diagonalCount R).toNat : ℝ) / (Q.N R : ℝ)) atTop
      (𝓝 ((csc ν).toReal / (ccyl ν (cylN P.𝔐)).toReal)) := (ccyl_lt_csc_table hQ hr hP hν).2

/-! ### The L-shaped tables: Theorems 1.8 and 1.9 -/

/-- the families of an L-shaped table up to a given length are finite in number -/
lemma lshape_finite {a b : ℝ} (ha : 0 < a) (ha1 : a < 1) (hb : 0 < b) (hb1 : b < 1) (R : ℝ) :
    ((Table.LShape a b).billiard.familiesUpTo R).Finite :=
  (unfolding_identity _ (Table.LShape_isPolygonalDomain a b ha ha1 hb hb1)
    (Table.LShape_isRational a b ha ha1 hb hb1)).1 R

/-- **Theorem 1.8 (No power saving)** (tex 400–412): Liouville numbers `a`, `b` with
`0 < a - 3/8 < 2^{-44}`, `0 < b - 5/16 < 2^{-44}` such that `Q = Q(a, b)` (tex 376–381), whose
counts `N_Q(R)` are finite, satisfies (i) if `N_Q(R)/R²` converges then its limit is `5/(4π)`; (ii)
`N_Q(2^m) > (5/(4π) + 1/m) 4^m` for infinitely many `m`; in particular no
`N_Q(R) = C R² + O(R^{2-δ})`. -/
theorem theorem_1_8 :
    ∃ a b : ℝ, Liouville a ∧ Liouville b ∧
      0 < a - 3 / 8 ∧ a - 3 / 8 < 2 ^ (-44 : ℤ) ∧ 0 < b - 5 / 16 ∧ b - 5 / 16 < 2 ^ (-44 : ℤ) ∧
      (∀ R, ((Table.LShape a b).billiard.familiesUpTo R).Finite) ∧
      (∀ C, Tendsto (fun R => ((Table.LShape a b).N R : ℝ) / R ^ 2) atTop (𝓝 C) →
        C = 5 / (4 * π)) ∧
      (∃ᶠ m : ℕ in atTop,
        ((Table.LShape a b).N ((2 : ℝ) ^ m) : ℝ) > (5 / (4 * π) + 1 / m) * 4 ^ m) ∧
      ¬ ∃ C δ : ℝ, 0 < δ ∧ (fun R => ((Table.LShape a b).N R : ℝ) - C * R ^ 2) =O[atTop]
        (fun R => R ^ (2 - δ)) := by
  obtain ⟨a, b, l1, l2, h1, h2, h3, h4, h5⟩ :=
    theorem_1_8_of_inputs₄ ⟨Sq.mcMullenDistinct, Sq.veechFormula⟩
  have e : (2 : ℝ) ^ (-44 : ℤ) < 1 / 2 := by norm_num
  exact ⟨a, b, l1, l2, h1, h2, h3, h4,
    lshape_finite (by linarith) (by linarith) (by linarith) (by linarith), h5⟩

/-- **Theorem 1.9 (No prescribed rate)** (tex 432–447), (i) for an L-shaped table, (ii) for a
marked translation surface (area one is part of `MarkedSurface`) of every genus `g ≥ 2` with `g - 1`
double zeros and no other marked points.  The counts `N_Q(R)`, `N_Y(L)` are finite. -/
theorem theorem_1_9 (ρ : ℝ → ℝ)
    (hρ : ∀ R, 1 ≤ R → 0 < ρ R ∧ ρ R ≤ 1) (hρ0 : Tendsto ρ atTop (𝓝 0)) :
    (∃ a b : ℝ, 0 < a ∧ a < 1 ∧ 0 < b ∧ b < 1 ∧
      (∀ R, ((Table.LShape a b).billiard.familiesUpTo R).Finite) ∧
      ∀ c : ℝ, ¬ IsBoundedUnder (· ≤ ·) atTop
        (fun R => |((Table.LShape a b).N R : ℝ) / R ^ 2 - c| / ρ R)) ∧
    ∀ g : ℕ, 2 ≤ g → ∃ Z : MarkedSurface, IsAdmissibleAbelianStratum g Z.κ ∧ Z.m = g - 1 ∧
      (∀ i, Z.κ i = 2) ∧ (∀ L, Z.N L < ⊤) ∧ ∀ c : ℝ, ¬ IsBoundedUnder (· ≤ ·) atTop
        (fun L => |((Z.N L).toNat : ℝ) / L ^ 2 - c| / ρ L) := by
  have H := theorem_1_9_i_of_inputs₄ ⟨Sq.mcMullenDistinct, Sq.veechFormula⟩
  obtain ⟨a, b, h1, h2, h3, h4, h5⟩ := H ρ hρ hρ0
  exact ⟨⟨a, b, h1, h2, h3, h4, lshape_finite h1 h2 h3 h4, h5⟩, fun _ hg =>
    noPrescribedRate_marked H hρ hρ0 hg⟩

/-- **Theorem 15.11** (tex 6052–6063), "Theorem 1.9 in the following more precise form": one table
`Q = Q(a, b)` for all genera, and the surfaces are covers of one surface, "obtained from the
unfolding of the single table `Q` by forgetting the regular marked points, taking an unbranched
cover and rescaling".

`lX ha ha1 hb hb1` is the surface of genus two under `X_Q`, `Q = Q(a, b)`: area one, marked at its
double zero only (tex 5656–5663).  "Forgetting the regular marked points":
`ForgetsRegular X_Q (lX …) F` says that the homeomorphism `F` takes the form of `X_Q` to the form of
`lX`, also at the forgotten points, that the marked point of `lX` is a marked point of `X_Q` of the
same order, and that the other marked points of `X_Q` are regular.
`IsUnbranchedCover Z (lX …) (g - 1) f` says that `f : Z → lX` is a covering map with `g - 1` points
over each point, that the marked points of `Z` are the points over the zero of `lX`, and that off
them `f` pulls the form of `lX` back to `√(g - 1)` times the form of `Z`. -/
theorem theorem_15_11 (ρ : ℝ → ℝ)
    (hρ : ∀ R, 1 ≤ R → 0 < ρ R ∧ ρ R ≤ 1) (hρ0 : Tendsto ρ atTop (𝓝 0)) :
    ∃ (a b : ℝ) (ha : 0 < a) (ha1 : a < 1) (hb : 0 < b) (hb1 : b < 1),
      (∀ R, ((Table.LShape a b).billiard.familiesUpTo R).Finite) ∧
      (∀ c : ℝ, ¬ IsBoundedUnder (· ≤ ·) atTop
        (fun R => |((Table.LShape a b).N R : ℝ) / R ^ 2 - c| / ρ R)) ∧
      (∃ F, ForgetsRegular (surfQ (Table.LShape_isPolygonalDomain a b ha ha1 hb hb1)
        (Table.LShape_isRational a b ha ha1 hb hb1)) (lX ha ha1 hb hb1) F) ∧
      ∀ g : ℕ, 2 ≤ g → ∃ (Z : MarkedSurface) (f : Z.T₀ → (lX ha ha1 hb hb1).T₀),
        IsUnbranchedCover Z (lX ha ha1 hb hb1) (g - 1) f ∧
        IsAdmissibleAbelianStratum g Z.κ ∧ Z.m = g - 1 ∧ (∀ i, Z.κ i = 2) ∧ (∀ L, Z.N L < ⊤) ∧
        ∀ c : ℝ, ¬ IsBoundedUnder (· ≤ ·) atTop
          (fun L => |((Z.N L).toNat : ℝ) / L ^ 2 - c| / ρ L) := by
  obtain ⟨a, b, ha, ha1, hb, hb1, h1, h2⟩ := noPrescribedRate_cover
    (theorem_1_9_i_of_inputs₄ ⟨Sq.mcMullenDistinct, Sq.veechFormula⟩) hρ hρ0
  exact ⟨a, b, ha, ha1, hb, hb1, lshape_finite ha ha1 hb hb1, h1,
    ⟨_, forgetsRegular_lshape ha ha1 hb hb1 _ _⟩, h2⟩

/-! ### Theorems 1.10 and 1.11 -/

/-- **The heights of Theorem 1.10 exist** (tex 461–466; Lemma 2.1 with [EMM15, Proposition 2.13]):
there is a family `f` of functions `f N : H₁(κ) → [1, ∞]`, for `N = ∅` and for every affine
invariant manifold `N` of the stratum (`Loci`), that are "proper on the complement of `N`, infinite
exactly on `N`, and contracted by circle averages" (`IsRegularHeight N (f N)`, all properties of
Lemma 2.1).  Each `f N` is bounded on the compact subsets of the complement of `N`, as in the
source ("all three estimates of [EMM15, Proposition 2.13]", tex 847–851). -/
theorem exists_heights {g m : ℕ} {κ : Fin m → ℕ} (P : StratumPt g κ) (ho : IsOrdinary g κ) :
    ∃ f : Set (UStr P.𝔐) → UStr P.𝔐 → ℝ≥0∞, ∀ N ∈ Loci P.𝔐, IsRegularHeight N (f N) ∧
      ∀ K : Set (UStr P.𝔐), IsCompact K → Disjoint K N →
        ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ z ∈ K, f N z ≤ C :=
  Sat21.exists_heights ho.1 ho.2 P.cover.toCoverGeom

/-- **Theorem 1.10 (Backward moment criterion)** (tex 461–480), for the orbit closure `M` of every
surface of area one and genus at least two, marked at its zeros.

`f N`, for `N = ∅` and the affine invariant manifolds `N` of the stratum, are any functions on the
stratum with the properties of Lemma 2.1; they exist (`exists_heights`).  The hypotheses on `ν` are
`BackwardMoments P.𝔐 j f z₀ ν`, written out in `Sec01_Theorems/SourceOfImmersion.lean`: `ν` is
invariant under `U`, and
for `ν_k = (a_{-k})_* ν`, `k ≥ 0`: `sup_k ∫ sys^{-3/2} dν_k < ∞` and `sup_k ∫ f_N dν_k < ∞` for all
`N ∈ A_M`, that is, for `N = ∅` and the affine invariant manifolds that do not contain the image of
`M`, which is the closure of the orbit of `z₀ = X_0`.  `j` is the map of the space on which `ν`
lives to the stratum; `sys` and `f_N` are functions on the stratum.

The conclusion `ν = μ` holds for a probability measure `ν`

* on the stratum `H₁(κ)`, carried by the closure of the orbit of `X_0`;
* on the level cover, carried by the closure of the orbit there;
* on `M`: for every marked cover `M̃` of the orbit closure, proper over it, and every Hausdorff
  space `N` between `M̃/Γ` and the stratum, for instance `M` (see the head of the file); `ν` is
  carried by the image of `M̃/Γ`, which for `M` is no condition, as `M̃/Γ → M` is onto. -/
theorem theorem_1_10 (Z : MarkedSurface) (hZ : ∀ i, 1 ≤ Z.κ i) :
    (∃ (g : ℕ) (P : StratumPt g Z.κ), P.IsPt Z) ∧
    ∀ (g : ℕ) (P : StratumPt g Z.κ), P.IsPt Z →
      ∀ μ : Measure (unitAreaLocus P.A), IsOrbitMeasure g Z.κ P.x μ →
      ∀ f : Set (UStr P.𝔐) → UStr P.𝔐 → ℝ≥0∞, (∀ N ∈ Loci P.𝔐, IsRegularHeight N (f N)) →
        (∀ ν : Measure (UStr P.𝔐), IsProbabilityMeasure ν →
          ν (closure (MulAction.orbit SL(2, ℝ) (uproj P.𝔐 P.x)))ᶜ = 0 →
          BackwardMoments P.𝔐 id f (uproj P.𝔐 P.x) ν → ν = μ.map (uproj P.𝔐)) ∧
        (∀ ν : Measure (unitAreaLocus P.A), IsProbabilityMeasure ν →
          ν (closure (MulAction.orbit SL(2, ℝ) P.x))ᶜ = 0 →
          BackwardMoments P.𝔐 (uproj P.𝔐) f (uproj P.𝔐 P.x) ν → ν = μ) ∧
        ∀ G : Thm18.Cover (g := g) (κ := Z.κ) μ, Sat7.ProperMod G →
          ∀ (N : Type) [TopologicalSpace N] [T2Space N] [MulAction SL(2, ℝ) N]
            [ContinuousConstSMul SL(2, ℝ) N] [MeasurableSpace N] [BorelSpace N]
            (S : Source P.𝔐 G N) (ν : Measure N), IsProbabilityMeasure ν → ν (range S.π)ᶜ = 0 →
              BackwardMoments P.𝔐 S.j f (uproj P.𝔐 P.x) ν → ν = S.meas := by
  refine ⟨strataFacts Z, fun g P _ μ hμ f hf => ?_⟩
  have ho := isOrdinary_of P.admissible hZ
  have H := P.cover.toCoverGeom
  obtain ⟨G, hG⟩ := exists_cover P ho hμ
  refine ⟨fun ν _ h1 h2 => ?_, fun ν _ h1 h2 => ?_, fun G hG N _ _ _ _ _ _ S ν _ h1 h2 =>
    S.backward P ho.1 ho.2 hμ hG hf ν h1 h2⟩
  · have := t2Space_uStr H
    rw [← Source.range_stratum (G := G) H hμ.support] at h1
    exact ((Source.stratum P.𝔐 G).backward P ho.1 ho.2 hμ hG hf ν h1 h2).trans
      Source.meas_stratum
  · rw [← hμ.support, ← Source.range_level (𝔐 := P.𝔐) G] at h1
    exact ((Source.level P.𝔐 G).backward P ho.1 ho.2 hμ hG hf ν h1 h2).trans Source.meas_level

/-- **Theorem 1.11 (Simplicity)** (tex 494–505): for the orbit closure of every surface of area one
and genus at least two, marked at its zeros, the Lyapunov spectrum of the Kontsevich–Zorich cocycle
on the absolute part `𝒱_a` of the tangent bundle is simple,
`1 > λ₁ > … > λ_n > 0 > -λ_n > … > -λ₁ > -1`, `2 n + 2 = dim 𝒱_a`.  There is one list of numbers
`χ = (1, λ₁, …, λ_n, -λ_n, …, -λ₁, -1)`, strictly decreasing and symmetric, that are the exponents

* in period charts (`SimpleWith`, `Sec01_Theorems/ExponentsOneList.lean`), along the times at which
  the geodesic returns
  to its starting point, with a full flag of the tangent space over the relative directions;
* for the Hodge norm: `C.mc` is the marked cover of the support of `μ`, constructed, `σ x` a point
  over `x`, `Sat19St.nq C p a` the Hodge norm of `a ∈ 𝒱_a` at the marked surface `p`,
  `C.mc.V₀.N = dim 𝒱_a`; for almost every `x` the norm of *every* nonzero class grows at one of the
  rates `χ i`, and *each* `χ i` is the rate of a nonzero class.  As there are `dim 𝒱_a` rates, each
  has multiplicity one. -/
theorem theorem_1_11 (Z : MarkedSurface) (hZ : ∀ i, 1 ≤ Z.κ i) :
    (∃ (g : ℕ) (P : StratumPt g Z.κ), P.IsPt Z) ∧
    ∀ (g : ℕ) (P : StratumPt g Z.κ), P.IsPt Z →
      ∀ μ : Measure (unitAreaLocus P.A), IsOrbitMeasure g Z.κ P.x μ →
        ∃ (n : ℕ) (χ : Fin (2 * n + 2) → ℝ), StrictAnti χ ∧ χ 0 = 1 ∧
          (∀ i, χ (Fin.rev i) = -χ i) ∧ SimpleWith (g := g) (m := Z.m) (κ := Z.κ) P.A μ χ ∧
          ∃ (C : Sat19Com.CovDat (Sat19Com.mkData P.𝔐) μ) (σ : unitAreaLocus P.A → C.mc.Mt),
            2 * n + 2 = C.mc.V₀.N ∧ Measurable σ ∧ (∀ x ∈ μ.support, C.mc.pr (σ x) = x) ∧
            ∀ᵐ x ∂μ,
              (∀ a : Fin C.mc.V₀.N → ℝ, a ≠ 0 → ∃ i, Tendsto (fun k : ℕ =>
                Real.log (Sat19St.nq C (SL2.aSL k • σ x) a) / k) atTop (𝓝 (χ i))) ∧
              ∀ i, ∃ a : Fin C.mc.V₀.N → ℝ, a ≠ 0 ∧ Tendsto (fun k : ℕ =>
                Real.log (Sat19St.nq C (SL2.aSL k • σ x) a) / k) atTop (𝓝 (χ i)) := by
  refine ⟨strataFacts Z, fun g P _ μ hμ => ?_⟩
  have ho := isOrdinary_of P.admissible hZ
  exact Sat21.theorem_1_11 ho.1 ho.2 P.𝔐 hμ.affine hμ.ergodic

/-! ### Explicit objects: the L-shaped tables and surfaces -/

/-- **Theorem 1.4 for the L-shaped table `Q(a, b)`**, `0 < a, b < 1` (tex 376–381) -/
theorem theorem_1_4_lshape {a b : ℝ} (ha : 0 < a)
    (ha1 : a < 1) (hb : 0 < b) (hb1 : b < 1) :
    ∃ C : ℝ, 0 < C ∧
      Tendsto (fun R => ((Table.LShape a b).N R : ℝ) / R ^ 2) atTop (𝓝 C) := by
  obtain ⟨⟨g, P, ν, hP, hν⟩, h⟩ := theorem_1_4 (Table.LShape a b)
    (Table.LShape_isPolygonalDomain a b ha ha1 hb hb1) (Table.LShape_isRational a b ha ha1 hb hb1)
  obtain ⟨-, h1, -, h2⟩ := h g P ν hP hν
  exact ⟨_, h1, h2⟩

/-- **"Combined with Theorem 1.4, this gives a table with `N_Q(R) ~ 5/(4π) R²` for which
`N_Q(R) - 5/(4π) R² > R²/log₂ R` along an unbounded set of `R`"** (tex 414–416).  It is the table of
Theorem 1.8: the clauses before the limit are those of `theorem_1_8` on it; clause (i) there, "if
`N_Q(R)/R²` converges then its limit is `5/(4π)`", is part of the limit here. -/
theorem exact_constant_no_rate :
    ∃ a b : ℝ, Liouville a ∧ Liouville b ∧
      0 < a - 3 / 8 ∧ a - 3 / 8 < 2 ^ (-44 : ℤ) ∧ 0 < b - 5 / 16 ∧ b - 5 / 16 < 2 ^ (-44 : ℤ) ∧
      (∀ R, ((Table.LShape a b).billiard.familiesUpTo R).Finite) ∧
      (∃ᶠ m : ℕ in atTop,
        ((Table.LShape a b).N ((2 : ℝ) ^ m) : ℝ) > (5 / (4 * π) + 1 / m) * 4 ^ m) ∧
      (¬ ∃ C δ : ℝ, 0 < δ ∧ (fun R => ((Table.LShape a b).N R : ℝ) - C * R ^ 2) =O[atTop]
        (fun R => R ^ (2 - δ))) ∧
      Tendsto (fun R => ((Table.LShape a b).N R : ℝ) / R ^ 2) atTop (𝓝 (5 / (4 * π))) ∧
      ∃ᶠ R : ℝ in atTop, ((Table.LShape a b).N R : ℝ) - 5 / (4 * π) * R ^ 2 >
        R ^ 2 / Real.logb 2 R := by
  obtain ⟨a, b, l1, l2, h1, h2, h3, h4, h0, h5, h6, h7⟩ := theorem_1_8
  have e : (2 : ℝ) ^ (-44 : ℤ) < 1 / 2 := by norm_num
  have ha : 0 < a := by linarith
  have ha1 : a < 1 := by linarith
  have hb : 0 < b := by linarith
  have hb1 : b < 1 := by linarith
  obtain ⟨C, -, hC⟩ := theorem_1_4_lshape ha ha1 hb hb1
  have hC' := h5 C hC
  refine ⟨a, b, l1, l2, h1, h2, h3, h4, h0, h6, h7, hC' ▸ hC, ?_⟩
  refine (tendsto_pow_atTop_atTop_of_one_lt (one_lt_two : (1 : ℝ) < 2)).frequently
    (h6.mono fun m hm => ?_)
  have e1 : ((2 : ℝ) ^ m) ^ 2 = 4 ^ m := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  rw [e1, Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one]
  have e2 : (5 / (4 * π) + 1 / (m : ℝ)) * 4 ^ m = 5 / (4 * π) * 4 ^ m + 4 ^ m / m := by ring
  rw [e2] at hm
  linarith

/-- **Remark 1.5 (4)**, first part (tex 365–367), for every table `Q(a, b)`, `0 < a, b < 1`:
`|G_Q| = 4`, the area is one, "the marked points of `X_Q` are a double zero and five regular points,
which cut every cylinder of the underlying surface of genus two into two (Lemma 15.2)".

The underlying surface `X = lX` is `X_Q` with the five regular marked points forgotten: `F` is the
identification of the two surfaces (`ForgetsRegular`).  The last clause of the sentence: `f` takes a
cylinder `d` of `X_Q` to a cylinder of `X` that contains it, with the same core vector (up to sign,
`Cylinder.vec` is one of the two), and every cylinder of `X`, in every direction, comes from exactly
two cylinders of `X_Q`.  So `N_{X_Q}(L) = 2 N_X(L)` for every `L`, and
`c_cyl(μ_{X_Q}) = 2 c_cyl(μ_X)`.  That the two are what is left of the cylinder without its middle
circle, on which two of the marked points lie, is `Paper.cylinders_cut_in_two`
(`Statements/Sec01_CylindersCutInTwo.lean`). -/
theorem remark_1_5_4 {a b : ℝ} (ha : 0 < a)
    (ha1 : a < 1) (hb : 0 < b) (hb1 : b < 1) :
    let Z := surfQ (Table.LShape_isPolygonalDomain a b ha ha1 hb hb1)
      (Table.LShape_isRational a b ha ha1 hb hb1)
    let X := lX ha ha1 hb hb1
    (Table.LShape a b).groupOrder = 4 ∧ (Table.LShape a b).area = 1 ∧
    (Z.m = 6 ∧ ∃ i₀, Z.κ i₀ = 2 ∧ ∀ i, i ≠ i₀ → Z.κ i = 0) ∧
    (X.m = 1 ∧ ∀ i, X.κ i = 2) ∧
    (∃ (F : Z.T₀ ≃ₜ X.T₀) (f : Cylinder Z.β → Cylinder X.β), ForgetsRegular Z X F ∧
      (∀ d, (f d).vec = d.vec ∧ F '' d.band ⊆ (f d).band) ∧ ∀ c, {d | f d = c}.ncard = 2) ∧
    (∀ L, Z.N L = 2 * X.N L) ∧
    (∃ (g : ℕ) (P : StratumPt g Z.κ) (ν : Measure P.𝔐.Stratum), P.IsPt Z ∧ IsMuX P ν) ∧
    (∃ (g : ℕ) (P : StratumPt g X.κ) (ν : Measure P.𝔐.Stratum), P.IsPt X ∧ IsMuX P ν) ∧
    ∀ (g g' : ℕ) (P : StratumPt g Z.κ) (P' : StratumPt g' X.κ) (ν : Measure P.𝔐.Stratum)
      (ν' : Measure P'.𝔐.Stratum), P.IsPt Z → P'.IsPt X → IsMuX P ν → IsMuX P' ν' →
      g = 2 ∧ g' = 2 ∧ ccyl ν (cylN P.𝔐) = 2 * ccyl ν' (cylN P'.𝔐) := by
  intro Z X
  have hG := groupOrder_lshape ha hb ha1 hb1
  have hz := xq_lshape ha hb ha1 hb1 hG (Table.LShape_isPolygonalDomain a b ha ha1 hb hb1)
    (Table.LShape_isRational a b ha ha1 hb hb1)
  obtain ⟨f, hf1, hf2⟩ := lshape_cylinders ha ha1 hb hb1
    (Table.LShape_isPolygonalDomain a b ha ha1 hb hb1) (Table.LShape_isRational a b ha ha1 hb hb1)
  have hN : ∀ L, Z.N L = 2 * X.N L := lshape_count ha ha1 hb hb1 _ _
  have hX : ∀ i, X.κ i = 2 := fun i => by change Fin 1 at i; rw [Subsingleton.elim i 0]; rfl
  refine ⟨hG, area_lshape ha hb ha1 hb1, hz, ⟨rfl, hX⟩, ⟨_, f,
    forgetsRegular_lshape ha ha1 hb hb1 _ _, hf1, fun c => (hf2 c).1⟩, hN, (theorem_1_3 Z).1,
    (theorem_1_3 X).1, fun g g' P P' ν ν' hP hP' hν hν' => ⟨?_, ?_, ?_⟩⟩
  · obtain ⟨-, i₀, h1, h2⟩ := hz
    obtain ⟨-, -, h3⟩ := P.admissible
    have h4 : ∑ i, Z.κ i = 2 := (Finset.sum_eq_single i₀ (fun i _ hi => h2 i hi)
      fun h => absurd (Finset.mem_univ _) h).trans h1
    omega
  · exact genus_unique P'.admissible PolySystem.Dims.admissible
  · have h1 := (asymptotic_surface hP hν).2
    have h2 := (asymptotic_surface hP' hν').2
    have h3 : ∀ L, ((Z.N L).toNat : ℝ) = 2 * ((X.N L).toNat : ℝ) := fun L => by
      rw [hN, ENat.toNat_mul]; push_cast; rfl
    have h6 := tendsto_nhds_unique h1 ((h2.const_mul 2).congr fun L => by rw [h3]; ring)
    have h7 : (ccyl ν (cylN P.𝔐)).toReal = 2 * (ccyl ν' (cylN P'.𝔐)).toReal := by
      have hπ := Real.pi_pos
      nlinarith
    rw [← ENNReal.ofReal_toReal hν.theorem_1_3.lt_top.ne, h7, ENNReal.ofReal_mul zero_le_two,
      ENNReal.ofReal_toReal hν'.theorem_1_3.lt_top.ne, ENNReal.ofReal_ofNat]

/-- **Remark 1.5 (4)**, second part (tex 368–371): "For the table of Theorem 1.8 the constant is
`C_Q = 5/(4π)`, that is, `c_cyl(μ_{X_Q}) = 20/π²`.  This is twice … `10/π²`".  The
clauses before `let Z` are all that `theorem_1_8` says of its table.  Here `10/π²` is the constant
`c_cyl(μ_X)` of the underlying surface `X ∈ H(2)` of this table, marked at its zero (`μ_X` exists by
`remark_1_5_4`); that it is the constant of the stratum `H(2)`, [EMZ03, Example 14.7], is
`Paper.remark_1_5_4_H2` (`Statements/Sec01_ConstantOfWholeH2.lean`). -/
theorem remark_1_5_4_constant :
    ∃ (a b : ℝ) (ha : 0 < a) (ha1 : a < 1) (hb : 0 < b) (hb1 : b < 1),
      Liouville a ∧ Liouville b ∧
      0 < a - 3 / 8 ∧ a - 3 / 8 < 2 ^ (-44 : ℤ) ∧ 0 < b - 5 / 16 ∧ b - 5 / 16 < 2 ^ (-44 : ℤ) ∧
      (∀ R, ((Table.LShape a b).billiard.familiesUpTo R).Finite) ∧
      (∀ C, Tendsto (fun R => ((Table.LShape a b).N R : ℝ) / R ^ 2) atTop (𝓝 C) →
        C = 5 / (4 * π)) ∧
      (∃ᶠ m : ℕ in atTop,
        ((Table.LShape a b).N ((2 : ℝ) ^ m) : ℝ) > (5 / (4 * π) + 1 / m) * 4 ^ m) ∧
      (¬ ∃ C δ : ℝ, 0 < δ ∧ (fun R => ((Table.LShape a b).N R : ℝ) - C * R ^ 2) =O[atTop]
        (fun R => R ^ (2 - δ))) ∧
      let Z := surfQ (Table.LShape_isPolygonalDomain a b ha ha1 hb hb1)
        (Table.LShape_isRational a b ha ha1 hb hb1)
      (∃ (g : ℕ) (P : StratumPt g Z.κ) (ν : Measure P.𝔐.Stratum), P.IsPt Z ∧ IsMuX P ν) ∧
      (∀ (g : ℕ) (P : StratumPt g Z.κ) (ν : Measure P.𝔐.Stratum), P.IsPt Z → IsMuX P ν →
        CQ (Table.LShape a b) (ccyl ν (cylN P.𝔐)) = 5 / (4 * π) ∧
          ccyl ν (cylN P.𝔐) = ENNReal.ofReal (20 / π ^ 2)) ∧
      ∀ (g : ℕ) (P : StratumPt g (lX ha ha1 hb hb1).κ) (ν : Measure P.𝔐.Stratum),
        P.IsPt (lX ha ha1 hb hb1) → IsMuX P ν →
          ccyl ν (cylN P.𝔐) = ENNReal.ofReal (10 / π ^ 2) := by
  obtain ⟨a, b, l1, l2, h1, h2, h3, h4, h0, h5, h6, h7⟩ := theorem_1_8
  have e : (2 : ℝ) ^ (-44 : ℤ) < 1 / 2 := by norm_num
  have ha : 0 < a := by linarith
  have ha1 : a < 1 := by linarith
  have hb : 0 < b := by linarith
  have hb1 : b < 1 := by linarith
  obtain ⟨hex, hall⟩ := theorem_1_4 (Table.LShape a b)
    (Table.LShape_isPolygonalDomain a b ha ha1 hb hb1) (Table.LShape_isRational a b ha ha1 hb hb1)
  have hπ := Real.pi_pos
  have key : ∀ (g : ℕ) (P : StratumPt g (surfQ (Table.LShape_isPolygonalDomain a b ha ha1 hb hb1)
      (Table.LShape_isRational a b ha ha1 hb hb1)).κ) (ν : Measure P.𝔐.Stratum),
      P.IsPt (surfQ (Table.LShape_isPolygonalDomain a b ha ha1 hb hb1)
        (Table.LShape_isRational a b ha ha1 hb hb1)) → IsMuX P ν →
      CQ (Table.LShape a b) (ccyl ν (cylN P.𝔐)) = 5 / (4 * π) ∧
        ccyl ν (cylN P.𝔐) = ENNReal.ofReal (20 / π ^ 2) := fun g P ν hP hν => by
    obtain ⟨-, -, c1, c2⟩ := hall g P ν hP hν
    have c3 := h5 _ c2
    refine ⟨c3, ?_⟩
    rw [c1, groupOrder_lshape ha hb ha1 hb1, area_lshape ha hb ha1 hb1] at c3
    have c4 : (ccyl ν (cylN P.𝔐)).toReal = 20 / π ^ 2 := by
      field_simp at c3 ⊢
      push_cast at c3
      nlinarith
    rw [← c4, ENNReal.ofReal_toReal hν.theorem_1_3.lt_top.ne]
  refine ⟨a, b, ha, ha1, hb, hb1, l1, l2, h1, h2, h3, h4, h0, h5, h6, h7, hex, key,
    fun g' P' ν' hP' hν' => ?_⟩
  obtain ⟨g, P, ν, hP, hν⟩ := hex
  obtain ⟨-, -, -, -, -, -, -, -, c5⟩ := remark_1_5_4 ha ha1 hb hb1
  obtain ⟨-, -, c6⟩ := c5 g g' P P' ν ν' hP hP' hν hν'
  rw [(key g P ν hP hν).2, show 20 / π ^ 2 = 2 * (10 / π ^ 2) by ring,
    ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat] at c6
  exact ((ENNReal.mul_right_inj two_ne_zero ENNReal.ofNat_ne_top).1 c6).symm

/-- **Theorems 1.1 and 1.3 for an explicit point of `H(2)`, without any hypothesis**: the L-shaped
surface `lSurf D` with any side lengths, sides identified by translations, one double zero (genus
two).  The cited theorems used are the axioms listed at the end of the file. -/
theorem lshape_surface (D : PolySystem.Dims) :
    ∃ (P : StratumPt 2 (LSurf.lSurf D).κ) (μ : Measure (unitAreaLocus P.A)),
      P.IsPt (LSurf.lSurf D) ∧ IsOrbitMeasure 2 (LSurf.lSurf D).κ P.x μ ∧
      (∀ φ : P.𝔐.Stratum →ᵇ ℝ, Tendsto (fun t : ℝ => (2 * π)⁻¹ *
        ∫ θ in (0 : ℝ)..2 * π, φ ((SL2.aSL t * SL2.rSL θ) • P.pt)) atTop
        (𝓝 (∫ z, φ z ∂(μ.map P.𝔐.proj)))) ∧
      0 < ccyl (μ.map P.𝔐.proj) (cylN P.𝔐) ∧ ccyl (μ.map P.𝔐.proj) (cylN P.𝔐) < ⊤ ∧
      Tendsto (fun L : ℝ => (((LSurf.lSurf D).N L).toNat : ℝ) / L ^ 2) atTop
        (𝓝 (π * (ccyl (μ.map P.𝔐.proj) (cylN P.𝔐)).toReal)) := by
  obtain ⟨P, hP⟩ := LSurf.exists_point_lSurf D
  have ho := LSurf.ordinary D
  obtain ⟨μ, hμ⟩ := P.exists_orbitMeasure ho
  have hν : IsMuX P (μ.map P.𝔐.proj) := Or.inl ⟨ho, μ, hμ, rfl⟩
  have h := hν.theorem_1_3
  exact ⟨P, μ, hP, hμ, hν.circle (IsMuX.not_torus_of (Or.inl ho) P.admissible.2.1), h.pos,
    h.lt_top, (asymptotic_surface hP hν).2⟩

end Main
end RationalBilliards

/-! ### Axioms

The output of `#print axioms` for each theorem of this file (lines joined, the prefix
`RationalBilliards.` left out).  `propext`, `Classical.choice`, `Quot.sound` are the axioms of Lean;
the others are the cited theorems of `Axioms/ExternalCited.lean` and `Axioms/External.lean`.

* `Sat19.strataFacts`: propext, Classical.choice, Quot.sound
* `Main.exists_point`: propext, Classical.choice, Quot.sound
* `Main.isOrdinary_of`: propext, Classical.choice, Quot.sound
* `Main.orbitMeasure`: propext, Classical.choice, Quot.sound, Fi17.no_zero_exponents,
  EMM15.Stratum.exists_height, EMM15.Stratum.orbit_closure_affine
* `Main.exists_cover`: propext, Classical.choice, Quot.sound, Fi17.no_zero_exponents
* `Main.theorem_1_1`: propext, Classical.choice, Quot.sound, EFW18.hull_balanced, EFW18.shear_hull,
  Fi17.no_zero_exponents, NRW20.systole_circle_moment, EM18.Stratum.P_invariant_SL2_invariant,
  EMM15.Stratum.countable_affine_submanifolds, EM18.Stratum.ergodic_P_invariant_affine,
  EMM15.Stratum.exists_height, EMM15.Stratum.orbit_closure_affine
* `Main.corollary_1_2`: propext, Classical.choice, Quot.sound, EFW18.hull_balanced,
  EFW18.shear_hull, Fi17.no_zero_exponents, NRW20.systole_circle_moment,
  EM18.Stratum.P_invariant_SL2_invariant, EMM15.Stratum.countable_affine_submanifolds,
  EM18.Stratum.ergodic_P_invariant_affine, EMM15.Stratum.exists_height,
  EMM15.Stratum.orbit_closure_affine
* `Main.measure_muX`: propext, Classical.choice, Quot.sound, EFW18.hull_balanced, EFW18.shear_hull,
  Fi17.no_zero_exponents, NRW20.systole_circle_moment, EM18.Stratum.P_invariant_SL2_invariant,
  EMM15.Stratum.countable_affine_submanifolds, EM18.Stratum.ergodic_P_invariant_affine,
  EMM15.Stratum.exists_height, EMM15.Stratum.orbit_closure_affine
* `Main.muX_unlabelled`: propext, Classical.choice, Quot.sound, EFW18.hull_balanced,
  EFW18.shear_hull, Fi17.no_zero_exponents, NRW20.saddle_count_bound, NRW20.systole_circle_moment,
  Vo03.exists_closed_geodesic, EM18.Stratum.P_invariant_SL2_invariant,
  EMM15.Stratum.countable_affine_submanifolds, EM18.Stratum.ergodic_P_invariant_affine,
  EMM15.Stratum.exists_height, EMM15.Stratum.orbit_closure_affine
* `Main.theorem_1_3`: propext, Classical.choice, Quot.sound, EFW18.hull_balanced, EFW18.shear_hull,
  Fi17.no_zero_exponents, NRW20.saddle_count_bound, NRW20.systole_circle_moment,
  Vo03.exists_closed_geodesic, EM18.Stratum.P_invariant_SL2_invariant,
  EMM15.Stratum.countable_affine_submanifolds, EM18.Stratum.ergodic_P_invariant_affine,
  EMM15.Stratum.exists_height, EMM15.Stratum.orbit_closure_affine
* `Main.theorem_1_4`: propext, Classical.choice, Quot.sound, EFW18.hull_balanced, EFW18.shear_hull,
  Fi17.no_zero_exponents, NRW20.saddle_count_bound, NRW20.systole_circle_moment,
  Vo03.exists_closed_geodesic, EM18.Stratum.P_invariant_SL2_invariant,
  EMM15.Stratum.countable_affine_submanifolds, EM18.Stratum.ergodic_P_invariant_affine,
  EMM15.Stratum.exists_height, EMM15.Stratum.orbit_closure_affine
* `Main.unfolding_identity`: propext, Classical.choice, Quot.sound
* `Main.remark_1_5_1`: propext, Classical.choice, Quot.sound
* `Main.remark_1_5_2`: propext, Classical.choice, Quot.sound, EFW18.hull_balanced, EFW18.shear_hull,
  Fi17.no_zero_exponents, NRW20.saddle_count_bound, NRW20.systole_circle_moment,
  Vo03.exists_closed_geodesic, EM18.Stratum.P_invariant_SL2_invariant,
  EMM15.Stratum.countable_affine_submanifolds, EM18.Stratum.ergodic_P_invariant_affine,
  EMM15.Stratum.exists_height, EMM15.Stratum.orbit_closure_affine
* `Main.ccyl_torus_one`: propext, Classical.choice, Quot.sound
* `Main.rectangle_asymptotic`: propext, Classical.choice, Quot.sound
* `Main.remark_1_5_3`: propext, Classical.choice, Quot.sound, EFW18.hull_balanced, EFW18.shear_hull,
  Fi17.no_zero_exponents, NRW20.saddle_count_bound, NRW20.systole_circle_moment,
  Vo03.exists_closed_geodesic, EM18.Stratum.P_invariant_SL2_invariant,
  EMM15.Stratum.countable_affine_submanifolds, EM18.Stratum.ergodic_P_invariant_affine,
  EMM15.Stratum.exists_height, EMM15.Stratum.orbit_closure_affine
* `Main.lshape_finite`: propext, Classical.choice, Quot.sound
* `Main.theorem_1_8`: propext, Classical.choice, Quot.sound, AEZ16.weak_asymptotic_diagonals
* `Main.theorem_1_9`: propext, Classical.choice, Quot.sound, AEZ16.weak_asymptotic_diagonals
* `Main.theorem_15_11`: propext, Classical.choice, Quot.sound, AEZ16.weak_asymptotic_diagonals
* `Main.exists_heights`: propext, Classical.choice, Quot.sound, EMM15.Stratum.exists_height,
  EMM15.Stratum.orbit_closure_affine
* `Main.theorem_1_10`: propext, Classical.choice, Quot.sound, EFW18.hull_balanced, EFW18.shear_hull,
  Fi17.no_zero_exponents, NRW20.systole_circle_moment, EM18.Stratum.P_invariant_SL2_invariant,
  EMM15.Stratum.countable_affine_submanifolds, EM18.Stratum.ergodic_P_invariant_affine,
  EMM15.Stratum.exists_height, EMM15.Stratum.orbit_closure_affine
* `Main.theorem_1_11`: propext, Classical.choice, Quot.sound, EFW18.hull_balanced,
  Fi17.no_zero_exponents
* `Main.theorem_1_6`: propext, Classical.choice, Quot.sound,
  EFW18.hull_balanced, EFW18.shear_hull, Fi17.no_zero_exponents, NRW20.saddle_count_bound,
  NRW20.systole_circle_moment,
  EM18.Stratum.P_invariant_SL2_invariant, EMM15.Stratum.countable_affine_submanifolds,
  EM18.Stratum.ergodic_P_invariant_affine, EMM15.Stratum.exists_height,
  EMM15.Stratum.orbit_closure_affine
* `Main.theorem_1_6_billiards`: propext, Classical.choice, Quot.sound,
  EFW18.hull_balanced, EFW18.shear_hull, Fi17.no_zero_exponents, NRW20.saddle_count_bound,
  NRW20.systole_circle_moment,
  EM18.Stratum.P_invariant_SL2_invariant, EMM15.Stratum.countable_affine_submanifolds,
  EM18.Stratum.ergodic_P_invariant_affine, EMM15.Stratum.exists_height,
  EMM15.Stratum.orbit_closure_affine
* `Main.rectangle_generalized_diagonals`: propext, Classical.choice, Quot.sound,
  EFW18.hull_balanced, EFW18.shear_hull, Fi17.no_zero_exponents, NRW20.saddle_count_bound,
  NRW20.systole_circle_moment,
  EM18.Stratum.P_invariant_SL2_invariant, EMM15.Stratum.countable_affine_submanifolds,
  EM18.Stratum.ergodic_P_invariant_affine, EMM15.Stratum.exists_height,
  EMM15.Stratum.orbit_closure_affine
* `Main.constants_compared`: propext, Classical.choice, Quot.sound,
  EFW18.hull_balanced, EFW18.shear_hull, Fi17.no_zero_exponents, NRW20.saddle_count_bound,
  NRW20.systole_circle_moment, Vo03.exists_closed_geodesic,
  EM18.Stratum.P_invariant_SL2_invariant, EMM15.Stratum.countable_affine_submanifolds,
  EM18.Stratum.ergodic_P_invariant_affine, EMM15.Stratum.exists_height,
  EMM15.Stratum.orbit_closure_affine
* `Main.diagonals_per_family`: propext, Classical.choice, Quot.sound,
  EFW18.hull_balanced, EFW18.shear_hull, Fi17.no_zero_exponents, NRW20.saddle_count_bound,
  NRW20.systole_circle_moment, Vo03.exists_closed_geodesic,
  EM18.Stratum.P_invariant_SL2_invariant, EMM15.Stratum.countable_affine_submanifolds,
  EM18.Stratum.ergodic_P_invariant_affine, EMM15.Stratum.exists_height,
  EMM15.Stratum.orbit_closure_affine
* `Main.diagonal_unfolding_identity`, `Main.csc_torus_one`: propext, Classical.choice, Quot.sound
* `Main.theorem_1_4_lshape`: propext, Classical.choice, Quot.sound, EFW18.hull_balanced,
  EFW18.shear_hull, Fi17.no_zero_exponents, NRW20.saddle_count_bound, NRW20.systole_circle_moment,
  Vo03.exists_closed_geodesic, EM18.Stratum.P_invariant_SL2_invariant,
  EMM15.Stratum.countable_affine_submanifolds, EM18.Stratum.ergodic_P_invariant_affine,
  EMM15.Stratum.exists_height, EMM15.Stratum.orbit_closure_affine
* `Main.exact_constant_no_rate`: propext, Classical.choice, Quot.sound,
  AEZ16.weak_asymptotic_diagonals, EFW18.hull_balanced, EFW18.shear_hull, Fi17.no_zero_exponents,
  NRW20.saddle_count_bound, NRW20.systole_circle_moment, Vo03.exists_closed_geodesic,
  EM18.Stratum.P_invariant_SL2_invariant, EMM15.Stratum.countable_affine_submanifolds,
  EM18.Stratum.ergodic_P_invariant_affine, EMM15.Stratum.exists_height,
  EMM15.Stratum.orbit_closure_affine
* `Main.remark_1_5_4`: propext, Classical.choice, Quot.sound, EFW18.hull_balanced, EFW18.shear_hull,
  Fi17.no_zero_exponents, NRW20.saddle_count_bound, NRW20.systole_circle_moment,
  Vo03.exists_closed_geodesic, EM18.Stratum.P_invariant_SL2_invariant,
  EMM15.Stratum.countable_affine_submanifolds, EM18.Stratum.ergodic_P_invariant_affine,
  EMM15.Stratum.exists_height, EMM15.Stratum.orbit_closure_affine
* `Main.remark_1_5_4_constant`: propext, Classical.choice, Quot.sound,
  AEZ16.weak_asymptotic_diagonals, EFW18.hull_balanced, EFW18.shear_hull, Fi17.no_zero_exponents,
  NRW20.saddle_count_bound, NRW20.systole_circle_moment, Vo03.exists_closed_geodesic,
  EM18.Stratum.P_invariant_SL2_invariant, EMM15.Stratum.countable_affine_submanifolds,
  EM18.Stratum.ergodic_P_invariant_affine, EMM15.Stratum.exists_height,
  EMM15.Stratum.orbit_closure_affine
* `Main.lshape_surface`: propext, Classical.choice, Quot.sound, EFW18.hull_balanced,
  EFW18.shear_hull, Fi17.no_zero_exponents, NRW20.saddle_count_bound, NRW20.systole_circle_moment,
  Vo03.exists_closed_geodesic, EM18.Stratum.P_invariant_SL2_invariant,
  EMM15.Stratum.countable_affine_submanifolds, EM18.Stratum.ergodic_P_invariant_affine,
  EMM15.Stratum.exists_height, EMM15.Stratum.orbit_closure_affine
-/
