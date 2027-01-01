/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec14_Billiards.CountingConstants
import RationalBilliards.Sec13_MarkedPoints.TripleCoverStratum
import RationalBilliards.Strata.Dilations
import RationalBilliards.Sec14_Billiards.StatementsFromCover
import RationalBilliards.Sec14_Billiards.CountingFromLevelCover

/-!
# Marked translation surfaces and points of strata

The main theorems of the introduction speak of a marked translation surface `X`, of the stratum in
which it lies, and of the orbit closure and the measure `μ_X` there.  This file has the objects and
the **one** fact on strata that is used, a theorem (`Sat19.strataFacts`,
`Sec01_Theorems/SurfacesInStrata.lean`):

* `MarkedSurface`: (D) a marked translation surface of area one (tex 255–260);
* `StratumPt g κ`: a finite normal level cover of a component of the stratum `H(κ)` with labelled
  marked points, and a point of it;
* **`StrataFacts`**: every marked translation surface of area one is a point of such a cover.  Its
  docstring says which clause is a definition and which is a theorem of Masur or Veech.

Nothing else is used: the marked cover of an orbit closure, its Hodge data, [Fi16a, Theorem 1.3]
and the multiplicative ergodic theorem are constructed or proved in the
files `MarkedCover/*.lean`, `Lyapunov/*.lean`.

Proved here: the input of Theorems 1.1, 1.10, 1.11 (`StratumPt.inputsCls`), the genus of the stratum
(`StratumPt.admissible`), the number of cylinders is that of the surface (`cylCount_of_realizes`),
and the triple cover of Section 13 is a point of a stratum (`exists_covers`).

No `sorry`, no axiom of its own.
-/

open MeasureTheory Set Filter Topology Dynamics Function
open scoped Manifold MatrixGroups ENNReal

namespace RationalBilliards
namespace Sat19

open Moduli Sec13 Sat13

/-! ### Marked translation surfaces -/

/-- (D) **A marked translation surface** (tex 255–260): "a compact connected translation surface `X`
of area one together with a nonempty finite set `Σ` of marked points containing all the zeros of
`X`; the remaining marked points are regular points of the flat metric".

The marked points are numbered (tex 752–753, "labelled zeros"), `κ i` is the order of the `i`-th
one, zero for a regular marked point; that all zeros are marked is the clause `divisor_eq` of
`TranslationStructure`. -/
structure MarkedSurface where
  /-- the surface, a compact connected smooth surface -/
  T₀ : Type
  [top : TopologicalSpace T₀]
  [t2 : T2Space T₀]
  [compact : CompactSpace T₀]
  [conn : ConnectedSpace T₀]
  [charted : ChartedSpace ℂ T₀]
  [mfd : IsManifold 𝓘(ℝ, ℂ) ((⊤ : ℕ∞) : WithTop ℕ∞) T₀]
  /-- the number of marked points -/
  m : ℕ
  /-- their orders -/
  κ : Fin m → ℕ
  /-- the marked points -/
  q₀ : Fin m → T₀
  /-- the complex structure and the holomorphic form -/
  β : TranslationStructure T₀ q₀ κ
  inj : Injective q₀
  /-- "a nonempty finite set" -/
  pos : 1 ≤ m
  /-- "of area one" -/
  area : flatArea β = 1

attribute [instance] MarkedSurface.top MarkedSurface.t2 MarkedSurface.compact MarkedSurface.conn
  MarkedSurface.charted MarkedSurface.mfd

/-- (D) **`N_X(L)`**, the number of cylinders of circumference at most `L` (tex 259–264) -/
noncomputable def MarkedSurface.N (Z : MarkedSurface) (L : ℝ) : ℕ∞ := Sat18Cnt.cylCount Z.β L

/-! ### Points of strata -/

/-- **A point of the stratum `H₁(κ)` of genus `g`, read on a finite level cover** (tex 266–268,
752–756, 985–990; `κ i = 0` for a regular marked point).

| field | what it is | class |
|---|---|---|
| `X`, `A`, `str` | the level cover (below) | (D), (G): tex 752–776 |
| `𝔐` | the surfaces of the points of `X` (they exist by `str`; one choice) | (D) |
| `x` | the point | (D) |
| `cover₁` | the cover is normal (below) | (G): tex 752–756, 985–988 |

The level cover is a connected finite cover of a component of the stratum: a manifold with period
coordinates, the action of `SL(2, ℝ)`, the area, the Masur–Veech measure (`IsAbelianStratum`).  It
is normal: a finite group of homeomorphisms has the isomorphism classes of surfaces as its orbits
("a normal torsion-free level structure").
-/
structure StratumPt (g : ℕ) {m : ℕ} (κ : Fin m → ℕ) where
  /-- the level cover -/
  X : Type
  [top : TopologicalSpace X]
  [t2 : T2Space X]
  [lc : LocallyCompactSpace X]
  [sc : SecondCountableTopology X]
  [meas : MeasurableSpace X]
  [borel : BorelSpace X]
  [charted : ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [sl2 : MulAction SL(2, ℝ) X]
  [scale : MulAction {r : ℝ // 0 < r} X]
  /-- the area -/
  A : X → ℝ
  [str : IsAbelianStratum g κ A]
  /-- the surfaces -/
  𝔐 : SurfaceModel g κ A
  /-- the point -/
  x : unitAreaLocus A
  /-- (G) the level cover is finite and normal -/
  cover₁ : Sat19Com.CoverGeom₁ 𝔐

attribute [instance] StratumPt.top StratumPt.t2 StratumPt.lc StratumPt.sc StratumPt.meas
  StratumPt.borel StratumPt.charted StratumPt.sl2 StratumPt.scale StratumPt.str

/-- (D) the point `P` of the stratum is the surface `Z` -/
def StratumPt.IsPt {g : ℕ} (Z : MarkedSurface) (P : StratumPt g Z.κ) : Prop :=
  Realizes P.𝔐 (P.x : P.X) Z.β

/-- **The one fact on strata**: *every marked translation surface of area one is a point of a finite
normal level cover of a component of its stratum; this cover is a manifold with period coordinates,
and its Masur–Veech measure on the unit area locus is finite.*

It is standard, and the paper uses it as known (tex 219–222, 266–268, 752–776, 985–990).  PaperLib
has no construction of strata; this project has one, and the statement is a **theorem** without a
cited axiom: `Sat19.strataFacts` (`Sec01_Theorems/SurfacesInStrata.lean`).  Its parts, for `Z` a
marked translation
surface with orders `κ`, with the names under which they are known:

* *definitions*: the genus `g`, `2 g - 2 = ∑ κ`; the level cover `X` of the component of `H(κ)` that
  contains `Z`; the area `A`; the actions of `SL(2, ℝ)` and of the scalings; `x`: the surface `Z`.
  In the construction (`Strata/C07_Space.lean`) `X` is a component of the space of the translation
  structures on the smooth surface of `Z` with the marked points and orders of `Z`, up to
  isomorphisms that are trivial on `H₁(S₀, Σ; ℤ/3)` ("a normal torsion-free level structure", tex
  752–756, 985–988);
* *Masur, Veech*: the periods along a basis of `H₁(S₀, Σ; ℤ)` are local coordinates of `X`, with
  integral changes of coordinates (`IsAbelianStratum.periodManifold`, and the clause on charts of
  `surfaceModel`), and the measure on the unit area locus given by Lebesgue measure in them is
  finite (`exists_masurVeechMeasure`, normalized to mass one);
* *classical*: a continuous family of translation structures with the given orders is a continuous
  path in the stratum and lifts to the cover (the path clause of `surfaceModel`); the area is
  Riemann's bilinear expression in the absolute periods; the group of the cover is finite, hence so
  are the fibres, and its orbits are the isomorphism classes (`CoverGeom₁.equiv_iff`).

Regular marked points and tori (`κ i = 0`) are included; no surface is excluded.  Not contained:
anything on orbit closures, their immersion and measures, on Hodge theory, on cylinders or on
dynamics. -/
def StrataFacts : Prop := ∀ Z : MarkedSurface, ∃ (g : ℕ) (P : StratumPt g Z.κ), P.IsPt Z

section Point

variable {g m : ℕ} {κ : Fin m → ℕ} (P : StratumPt g κ)

namespace StratumPt

include P in
lemma admissible : IsAdmissibleAbelianStratum g κ := P.str.admissible

/-- (D) the point in the stratum `H₁(κ)` itself, the quotient of the level cover -/
noncomputable def pt : P.𝔐.Stratum := P.𝔐.proj P.x

/-- the level cover, with linear deck transformations (proved) -/
def cover : Sat15.CoverGeom₀ P.𝔐 := P.cover₁.toCoverGeom₀

/-- the input of Theorems 1.1, 1.3, 1.10 -/
def inputsCls : Sat19Com.InputsCls P.𝔐 := ⟨P.cover₁⟩

/-- **the marked cover of an orbit closure**, constructed (`Sat19Com.InputsCls.base`) -/
theorem base (hg : 2 ≤ g) (hκ : ∀ i, 1 ≤ κ i)
    {x₀ : unitAreaLocus P.A} {μ : Measure (unitAreaLocus P.A)} (hμ : IsOrbitMeasure g κ x₀ μ) :
    Nonempty (Thm18.Inputs38XBase P.𝔐 hμ.affine) :=
  P.inputsCls.base hg hκ hμ.affine hμ.ergodic hμ.support

theorem family (hg : 2 ≤ g) (hκ : ∀ i, 1 ≤ κ i)
    (x₀ : unitAreaLocus P.A) (μ : Measure (unitAreaLocus P.A)) :
    Thm18.FamilyInputs38X hg hκ P.𝔐 x₀ μ := P.inputsCls.family hg hκ x₀ μ

/-- **the inputs of Theorem 1.1 at the stratum** -/
theorem allInputs : Thm11.AllInputs38X' (g := g) (κ := κ) P.A := P.inputsCls.all11

theorem inputs (hg : 2 ≤ g) (hκ : ∀ i, 1 ≤ κ i)
    (x₀ : unitAreaLocus P.A) (μ : Measure (unitAreaLocus P.A)) :
    Thm11.Inputs38X hg hκ x₀ μ := P.allInputs hg hκ x₀ μ

end StratumPt

end Point

/-! ### The surface of a point -/

section Realize

variable {g m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X] [MulAction SL(2, ℝ) X]
  [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ} [IsAbelianStratum g κ A] {𝔐 : SurfaceModel g κ A}
  {T₀ : Type} [TopologicalSpace T₀] [T2Space T₀] [CompactSpace T₀] [ConnectedSpace T₀]
  [ChartedSpace ℂ T₀] [IsManifold 𝓘(ℝ, ℂ) ((⊤ : ℕ∞) : WithTop ℕ∞) T₀] {q₀ : Fin m → T₀}
  {β : TranslationStructure T₀ q₀ κ} {z : X}

lemma ofReal2_eq {a b : ℂ} (h : (![a.re, a.im] : Fin 2 → ℝ) = ![b.re, b.im]) : a = b :=
  Complex.ext (congrFun h 0) (congrFun h 1)

/-- the isomorphism carries the geodesics to each other -/
theorem exists_geoEquiv (h : Realizes 𝔐 z β) :
    ∃ Φ : 𝔐.S₀ ≃ₜ T₀, Sat18.GeoEquiv (𝔐.α z) β Φ (LinearEquiv.refl ℝ ℂ) := by
  obtain ⟨Φ, h1, h2, h3, h4⟩ := h
  have hn : ∀ x, x ∉ range 𝔐.p₀ → Φ x ∉ range q₀ := fun x hx ⟨i, hi⟩ =>
    hx ⟨i, Φ.injective ((h1 i).trans hi)⟩
  have hn' : ∀ y, y ∉ range q₀ → Φ.symm y ∉ range 𝔐.p₀ := fun y hy ⟨i, hi⟩ =>
    hy ⟨i, by rw [← h1, hi, Φ.apply_symm_apply]⟩
  have c2 : ∀ x, x ∉ range 𝔐.p₀ → MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Φ x := fun x hx =>
    (h2.contMDiffAt ((isOpen_unmarked 𝔐.p₀).mem_nhds hx)).mdifferentiableAt one_ne_zero
  have c3 : ∀ y, y ∉ range q₀ → MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Φ.symm y := fun y hy =>
    (h3.contMDiffAt ((isOpen_unmarked q₀).mem_nhds hy)).mdifferentiableAt one_ne_zero
  have hf : ∀ x, x ∉ range 𝔐.p₀ → ∀ v : ℂ, β.complexCovector (Φ x)
      ((show ℂ →L[ℝ] ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Φ x) v) = (𝔐.α z).complexCovector x v :=
    fun x hx v => ofReal2_eq (h4 x hx v)
  have hf' : ∀ y, y ∉ range q₀ → ∀ v : ℂ, (𝔐.α z).complexCovector (Φ.symm y)
      ((show ℂ →L[ℝ] ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Φ.symm y) v) = β.complexCovector y v := by
    intro y hy v
    have hx := hn' y hy
    rw [← hf _ hx]
    have e : (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Φ (Φ.symm y)).comp
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Φ.symm y) = mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (id : T₀ → T₀) y := by
      rw [← mfderiv_comp y (c2 _ hx) (c3 y hy)]
      congr 1
      exact funext Φ.apply_symm_apply
    have e1 : ((mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Φ (Φ.symm y) : ℂ →L[ℝ] ℂ)
        ((mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Φ.symm y : ℂ →L[ℝ] ℂ) v) : ℂ) = v := by
      have := congrArg (fun L : ℂ →L[ℝ] ℂ => L v) e
      rw [mfderiv_id] at this
      exact this
    have e2 : ∀ (y y' : T₀) (a a' : ℂ), y = y' → a = a' →
        β.complexCovector y a = β.complexCovector y' a' := by
      rintro y _ a _ rfl rfl; rfl
    exact e2 _ _ _ _ (Φ.apply_symm_apply y) e1
  exact ⟨Φ, fun γ c hγ t => (hγ t).map (c2 _ (hγ t).avoid) (hn _ (hγ t).avoid) _
      (hf _ (hγ t).avoid),
    fun γ c hγ t => (hγ t).map (c3 _ (hγ t).avoid) (hn' _ (hγ t).avoid) _ (hf' _ (hγ t).avoid)⟩

/-- **the point of the stratum has the cylinders of the surface** -/
theorem cylCount_of_realizes (h : Realizes 𝔐 z β) (L : ℝ) :
    Sat18Cnt.cylCount (𝔐.α z) L = Sat18Cnt.cylCount β L := by
  obtain ⟨Φ, h⟩ := exists_geoEquiv h
  rw [Sat18Cnt.cylCount_eq, Sat18Cnt.cylCount_eq, ← h.cylEquiv.injective.encard_image]
  have hn : ∀ C, ‖Sat18.cvec (h.cylEquiv C)‖ = ‖Sat18.cvec C‖ := fun C => by
    rcases h.cvec_cylEquiv C with h2 | h2
    · exact congrArg _ h2
    · exact (congrArg _ h2).trans (norm_neg _)
  congr 1
  ext C
  constructor
  · rintro ⟨C, hC, rfl⟩
    rw [mem_ofPred_eq, hn]; exact hC
  · intro hC
    refine ⟨h.cylEquiv.symm C, ?_, Equiv.apply_symm_apply _ _⟩
    have h3 := hn (h.cylEquiv.symm C)
    rw [Equiv.apply_symm_apply] at h3
    rw [mem_ofPred_eq, h3] at hC
    exact hC

end Realize

lemma StratumPt.IsPt.count {g : ℕ} {Z : MarkedSurface} {P : StratumPt g Z.κ} (h : P.IsPt Z)
    (L : ℝ) : Sat18Cnt.cylN P.𝔐 P.pt L = Z.N L := by
  rw [StratumPt.pt, Sat18Cnt.cylN_proj]; exact cylCount_of_realizes h L

/-! ### The triple cover -/

/-- the genus is determined by the orders -/
lemma genus_unique {g g' m : ℕ} {κ : Fin m → ℕ} (h : IsAdmissibleAbelianStratum g κ)
    (h' : IsAdmissibleAbelianStratum g' κ) : g = g' := by
  obtain ⟨h1, -, h2⟩ := h
  obtain ⟨h3, -, h4⟩ := h'
  omega

/-- **The triple cover of Section 13 is a point of a stratum** (tex 5095–5110): for a surface with
at least two marked points, `StrataFacts` gives the ordinary stratum with a point `X̃` that covers
`X` -/
theorem exists_covers (F : StrataFacts) {g m : ℕ} {κ : Fin m → ℕ} (P : StratumPt g κ)
    (hm : 2 ≤ m) : ∃ P' : StratumPt (upGenus g m) (upOrder κ), Covers P.𝔐 P'.𝔐 P'.x P.x := by
  obtain ⟨T₀, i1, i2, i3, i4, i5, i6, q₀, α', π, τ, hinj, hc⟩ :=
    exists_tripleCover P.𝔐.S₀ m P.𝔐.p₀ κ (P.𝔐.α (P.x : P.X)) P.𝔐.spec.1 hm
  have hA : flatArea α' = 1 := by
    rw [hc.flatArea_eq, Sat13.flatArea_eq, show P.A P.x = 1 from P.x.2, ENNReal.ofReal_one]
  let Z : MarkedSurface := ⟨T₀, m, upOrder κ, q₀, α', hinj, by omega, hA⟩
  obtain ⟨g', P', hP'⟩ := F Z
  obtain rfl : g' = upGenus g m := genus_unique P'.admissible (isAdmissible_up P.admissible)
  obtain ⟨x', hx', h⟩ := covers_of_realizes (𝔐 := P.𝔐) (𝔐' := P'.𝔐) hc hP'
  have : x' = P'.x := Subtype.ext hx'
  exact ⟨P', this ▸ h⟩

end Sat19
end RationalBilliards
