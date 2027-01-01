/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Strata.PermutedZeros
import RationalBilliards.Sec02_Criterion.SL2
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-!
# Strata, the `SL(2, ℝ)` action, systoles and affine loci

This file sets up the objects in which Theorems 1.1, 1.2, 1.10 and 1.11 of the paper are stated.
The translation structures, period coordinates and affine invariant measures are taken from
DeepMind's PaperLib (`Dynamics.TranslationStructure`, `Dynamics.IsIntegralPeriodManifold`,
`Dynamics.IsAffineInvariantMeasure`, ...).  The class of strata is
`RationalBilliards.IsAbelianStratum` (file `Strata/AbelianStratum.lean`): PaperLib's class with its
clause
on `SL(2, ℝ)` corrected, because PaperLib's own class is empty for `g ≥ 2`
(`Strata/PaperLibClassEmpty.lean`).  On top of them we define

* `SurfaceModel`: a choice of the marked surface model whose existence is part of the class
  `IsAbelianStratum` (the class only asserts that one exists);
* `SurfaceModel.Equiv`: two points of the space `X` represent the same point of the
  stratum (their translation structures differ by a marked diffeomorphism);
* saddle connections and the systole `sys` (length of a shortest saddle connection);
* the elements `a_t`, `r_θ`, `u_s`, `ū_b` of `SL(2, ℝ)` and circle averages;
* `SurfaceModel.IsStratumLocus`: the preimage in `X` of an affine invariant submanifold of the
  stratum, and the family `𝒜_M` of Section 1.6 of the paper.

## Modelling choices (flagged in the README)

* The class `IsAbelianStratum g κ A` is a list of properties of a connected finite-sheeted
  manifold cover `X` of a component of the stratum `H(κ)` with labelled zeros, such as the "finite
  manifold cover given by a level structure with labelled zeros" of Section 1.7 of the paper.  It
  does not say which level is used; the spaces constructed in this project have level three.
   The stratum itself is the quotient of `X` by
  `SurfaceModel.Equiv`.  Spaces with these properties are constructed in `Strata/*.lean`; every
  marked translation surface of area one is a point
  of one of them (`Sat19.strataFacts`, `Sec01_Theorems/SurfacesInStrata.lean`).
* The paper's `M` is the *intrinsic* orbit closure (the source of the immersion).  Here the
  orbit closure is the closed subset `closure (SL(2, ℝ) • x₀)` of the unit-area locus of `X`.
-/

open MeasureTheory Filter Topology Real BoundedContinuousFunction Set
open scoped Dynamics ENNReal Manifold MatrixGroups

namespace RationalBilliards

open Dynamics

/-! ### The group elements -/

/-- `a_t` as an element of `SL(2, ℝ)`. -/
noncomputable def SL2.aSL (t : ℝ) : SL(2, ℝ) := ⟨SL2.a t, SL2.det_a t⟩

/-- `r_θ` as an element of `SL(2, ℝ)`. -/
noncomputable def SL2.rSL (θ : ℝ) : SL(2, ℝ) := ⟨SL2.r θ, SL2.det_r θ⟩

/-- `u_s` as an element of `SL(2, ℝ)`. -/
def SL2.uSL (s : ℝ) : SL(2, ℝ) := ⟨SL2.u s, SL2.det_u s⟩

/-- `ū_b` as an element of `SL(2, ℝ)`. -/
def SL2.ubarSL (b : ℝ) : SL(2, ℝ) := ⟨SL2.ubar b, SL2.det_ubar b⟩

/-! ### Saddle connections and the systole of a translation structure -/

section Saddle

variable {S₀ : Type} [TopologicalSpace S₀] [T2Space S₀] [CompactSpace S₀] [ConnectedSpace S₀]
  [ChartedSpace ℂ S₀] [IsManifold 𝓘(ℝ, ℂ) ((⊤ : ℕ∞) : WithTop ℕ∞) S₀] {m : ℕ}
  {p₀ : Fin m → S₀} {κ : Fin m → ℕ}

/-- The velocity `ω(γ'(t)) ∈ ℂ` of a path `γ` in the flat structure `α`.  This is the integrand
of PaperLib's `TranslationStructure.pathPeriod`. -/
noncomputable def pathVelocity (α : TranslationStructure S₀ p₀ κ) (γ : ℝ → S₀) (t : ℝ) : ℂ :=
  α.complexCovector (γ t) (mfderiv 𝓘(ℝ) 𝓘(ℝ, ℂ) γ t ((NormedSpace.fromTangentSpace t).symm 1))

/-- `γ` restricted to `[0, 1]` is a **saddle connection** of `α` with holonomy `c`: a straight
segment (constant velocity `c ≠ 0` in the flat structure) joining two marked points, with no
marked point in its interior.  For a stratum in which all marked points are zeros these are the
saddle connections of the translation surface. -/
structure IsSaddleConnection (α : TranslationStructure S₀ p₀ κ) (γ : ℝ → S₀) (c : ℂ) : Prop where
  continuousOn : ContinuousOn γ (Icc 0 1)
  left : γ 0 ∈ range p₀
  right : γ 1 ∈ range p₀
  interior : ∀ t ∈ Ioo (0 : ℝ) 1, γ t ∉ range p₀
  ne_zero : c ≠ 0
  mdifferentiableAt : ∀ t ∈ Ioo (0 : ℝ) 1, MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ, ℂ) γ t
  velocity : ∀ t ∈ Ioo (0 : ℝ) 1, pathVelocity α γ t = c

/-- The lengths of the saddle connections of `α`. -/
def saddleLengths (α : TranslationStructure S₀ p₀ κ) : Set ℝ :=
  {ℓ | ∃ (γ : ℝ → S₀) (c : ℂ), IsSaddleConnection α γ c ∧ ℓ = ‖c‖}

/-- The **systole** `sys`: the length of a shortest saddle connection. -/
noncomputable def systole (α : TranslationStructure S₀ p₀ κ) : ℝ := sInf (saddleLengths α)

lemma systole_nonneg (α : TranslationStructure S₀ p₀ κ) : 0 ≤ systole α := by
  apply Real.sInf_nonneg
  rintro ℓ ⟨γ, c, -, rfl⟩
  exact norm_nonneg c

end Saddle

/-! ### Surface models of a stratum -/

section Model

variable (g : ℕ) {m : ℕ} (κ : Fin m → ℕ) {X : Type*} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] (A : X → ℝ)

/-- A **surface model** of the stratum `(X, A)`: a topological surface `S₀` with marked
points `p₀` and a map `α` from `X` to marked translation structures on `(S₀, p₀)` with the
properties listed in the field `surfaceModel` of the class `IsAbelianStratum` (finite fibres up to
marked diffeomorphism, equivariance for `SL(2, ℝ)` by affine homeomorphisms that are `C¹` off the
marked points, equivariance for scaling, period charts given by path periods, area given by the
Riemann bilinear relation, path lifting, `A` is the flat area).  The class asserts that such a model
exists; `SurfaceModel.nonempty` records this. -/
structure SurfaceModel [hS : IsAbelianStratum g κ A] where
  /-- The underlying surface. -/
  S₀ : Type
  [instTop : TopologicalSpace S₀]
  [instT2 : T2Space S₀]
  [instCompact : CompactSpace S₀]
  [instConn : ConnectedSpace S₀]
  [instCharted : ChartedSpace ℂ S₀]
  [instMfd : IsManifold 𝓘(ℝ, ℂ) ((⊤ : ℕ∞) : WithTop ℕ∞) S₀]
  /-- The marked points (the zeros). -/
  p₀ : Fin m → S₀
  /-- The translation structure of a point of `X`. -/
  α : X → TranslationStructure S₀ p₀ κ
  /-- The properties required by the class. -/
  spec : Function.Injective p₀ ∧
      (∀ q : TranslationStructure S₀ p₀ κ, {x : X | (α x).IsMarkedDiffeoEquiv q}.Finite) ∧
      (∀ (B : SL(2, ℝ)) (x : X), ∃ f : S₀ ≃ₜ S₀, IsAffineHomeo (α x) (α (B • x)) B.val f) ∧
      (∀ (r : {r : ℝ // 0 < r}) (x : X), ∃ β : TranslationStructure S₀ p₀ κ,
        (α x).IsLinearlyDeformedBy ((r : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) β ∧
        (α (r • x)).IsMarkedDiffeoEquiv β) ∧
      (∀ e ∈ atlas (PeriodSpace (abelianPeriodDim g m)) X, ∀ x₀ ∈ e.source,
        ∃ (U : Set X) (β : U → TranslationStructure S₀ p₀ κ)
          (γ : Fin (abelianPeriodDim g m) → (ℝ → S₀))
          (P : Matrix.GeneralLinearGroup (Fin (abelianPeriodDim g m)) ℤ),
          IsOpen U ∧ x₀ ∈ U ∧ U ⊆ e.source ∧ TranslationStructure.IsContinuousFamily β ∧
          (∀ y : U, (β y).IsMarkedDiffeoEquiv (α y)) ∧
          (∀ j, ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) 1 (γ j) ∧ γ j 0 ∈ Set.range p₀ ∧ γ j 1 ∈ Set.range p₀) ∧
          ∀ y : U, (∀ j, periodSpaceToComplex (abelianPeriodDim g m) (e y) j =
              (β y).pathPeriod (γ j)) ∧
            let q := periodSpaceToComplex (abelianPeriodDim g m)
              ((P.map (Int.castRingHom ℝ)).val.mulVec (e y).1,
                (P.map (Int.castRingHom ℝ)).val.mulVec (e y).2)
            A y = riemannBilinearArea
              (fun k : Fin g ↦
                q ⟨k.val, by have := hS.admissible.2.1; dsimp [abelianPeriodDim]; omega⟩)
              (fun k : Fin g ↦
                q ⟨g + k.val, by have := hS.admissible.2.1; dsimp [abelianPeriodDim]; omega⟩)) ∧
      (∀ (x₀ : X) (β : unitInterval → TranslationStructure S₀ p₀ κ),
        TranslationStructure.IsContinuousFamily β → (β 0).IsMarkedDiffeoEquiv (α x₀) →
        ∃ c : unitInterval → X, Continuous c ∧ c 0 = x₀ ∧
          ∀ t : unitInterval, (α (c t)).IsMarkedDiffeoEquiv (β t)) ∧
      ∀ x : X, Sat13.flatArea (α x) = ENNReal.ofReal (A x)
  /-- (D) Optional data for Theorem 1.10, used by no field above and by no cited axiom: a family of
  loci together with a function for each of them.  `none`, the default: the loci are the affine
  invariant submanifolds of the stratum of the paper (`IsStratumLocus`, tex 219–222, 461–469) and
  the heights are those of [EMM15].  `some o`: if the family has the properties
  `SurfaceModel.OwnOK`, Theorem 1.10 is about the loci and the heights of `o`, for instance the same
  loci with arbitrary functions that have the properties of Lemma 2.1. -/
  own : Option (Set (Set (unitAreaLocus A)) ×
    (Set (unitAreaLocus A) → unitAreaLocus A → ℝ≥0∞)) := none

attribute [instance] SurfaceModel.instTop SurfaceModel.instT2 SurfaceModel.instCompact
  SurfaceModel.instConn SurfaceModel.instCharted SurfaceModel.instMfd

/-- The class asserts that a surface model exists. -/
theorem SurfaceModel.nonempty [hS : IsAbelianStratum g κ A] : Nonempty (SurfaceModel g κ A) := by
  obtain ⟨S₀, i1, i2, i3, i4, i5, i6, p₀, α, h⟩ := hS.surfaceModel
  exact ⟨⟨S₀, p₀, α, h, none⟩⟩

end Model

/-! ### The action on the unit-area locus -/

namespace Moduli

/-- The circle average `(A_t f)(x) = (1/2π) ∫₀^{2π} f(a_t r_θ x) dθ` of a `[0, ∞]`-valued
function on a space with an action of `SL(2, ℝ)`, as in [EMM15, §2] and [NRW20, §2]. -/
noncomputable def circleAvg {Y : Type*} [SMul SL(2, ℝ) Y] (t : ℝ) (f : Y → ℝ≥0∞) (x : Y) : ℝ≥0∞ :=
  (ENNReal.ofReal (2 * π))⁻¹ * ∫⁻ θ in Ioc 0 (2 * π), f ((SL2.aSL t * SL2.rSL θ) • x)

section Action

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type*} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A]

set_option synthInstance.checkSynthOrder false in
/-- The period-manifold structure of a stratum, as a (scoped) instance. -/
scoped instance instPeriodManifold : IsIntegralPeriodManifold (abelianPeriodDim g m) X A :=
  hS.periodManifold

set_option synthInstance.checkSynthOrder false in
/-- The action of `SL(2, ℝ)` on the unit-area locus.  This is PaperLib's
`Dynamics.unitAreaSpecialLinearAct`, registered as a (scoped) instance. -/
scoped instance unitAreaAction : MulAction SL(2, ℝ) (unitAreaLocus A) :=
  unitAreaSpecialLinearAct A hS.periodManifold.area_sl2_invariant

@[simp] lemma coe_smul (h : SL(2, ℝ)) (x : unitAreaLocus A) :
    ((h • x : unitAreaLocus A) : X) = h • (x : X) := rfl

set_option synthInstance.checkSynthOrder false in
scoped instance instContinuousSMul : ContinuousSMul SL(2, ℝ) (unitAreaLocus A) := by
  have _ : ContinuousSMul SL(2, ℝ) X := hS.periodManifold.continuousSMul_sl2
  exact ⟨(continuous_fst.smul (continuous_subtypeVal.comp continuous_snd)).subtype_mk _⟩

end Action

end Moduli

/-! ### Regularized heights -/

section Regular

open Moduli

variable {Y : Type*} [TopologicalSpace Y] [MulAction SL(2, ℝ) Y]

/-- The conclusion of **Lemma 2.1**: `F` is a regularized height for the locus `N`. -/
structure IsRegularHeight (N : Set Y) (F : Y → ℝ≥0∞) : Prop where
  lsc : LowerSemicontinuous F
  one_le : ∀ x, 1 ≤ F x
  rot : ∀ (θ : ℝ) (x : Y), F (SL2.rSL θ • x) = F x
  eq_top_iff : ∀ x, F x = ∞ ↔ x ∈ N
  compact_sublevel : ∀ ℓ : ℝ≥0∞, ℓ ≠ ∞ → IsCompact {x | F x ≤ ℓ} ∧ Disjoint {x | F x ≤ ℓ} N
  contraction : ∃ b : ℝ≥0∞, b ≠ ∞ ∧ ∀ c : ℝ, 0 < c → c < 1 → ∃ t₀ : ℝ, 0 < t₀ ∧
    ∀ x : Y, x ∉ N → ∀ t : ℝ, t₀ < t → circleAvg t F x ≤ ENNReal.ofReal c * F x + b
  distortion : ∃ σ : ℝ≥0∞, 1 < σ ∧ σ ≠ ∞ ∧ ∀ᶠ h : SL(2, ℝ) in 𝓝 1,
    ∀ x : Y, σ⁻¹ * F x ≤ F (h • x) ∧ F (h • x) ≤ σ * F x

end Regular

/-! ### Points of the stratum, the systole and affine loci -/

namespace SurfaceModel

open Moduli

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type*} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] (𝔐 : SurfaceModel g κ A)

/-- Two points of `X` are **equivalent** if they represent the same point of the stratum: their
translation structures differ by a `C¹` diffeomorphism fixing every marked point. -/
def Equiv (x y : X) : Prop := (𝔐.α x).IsMarkedDiffeoEquiv (𝔐.α y)

lemma Equiv.refl (x : X) : 𝔐.Equiv x x := TranslationStructure.IsMarkedDiffeoEquiv.refl _

variable {𝔐} in
lemma Equiv.symm {x y : X} (h : 𝔐.Equiv x y) : 𝔐.Equiv y x :=
  TranslationStructure.IsMarkedDiffeoEquiv.symm h

variable {𝔐} in
lemma Equiv.trans {x y z : X} (h : 𝔐.Equiv x y) (h' : 𝔐.Equiv y z) : 𝔐.Equiv x z :=
  TranslationStructure.IsMarkedDiffeoEquiv.trans h h'

variable {𝔐} in
/-- The `SL(2, ℝ)` action descends to the stratum. -/
lemma Equiv.smul {x y : X} (h : 𝔐.Equiv x y) (B : SL(2, ℝ)) : 𝔐.Equiv (B • x) (B • y) := by
  obtain ⟨fx, hx⟩ := 𝔐.spec.2.2.1 B x
  obtain ⟨fy, hy⟩ := 𝔐.spec.2.2.1 B y
  obtain ⟨f, hf⟩ := IsAffineHomeo.of_markedDiffeo h
  have hB : IsUnit B.val.det := by rw [B.2]; exact isUnit_one
  have h1 := ((hx.symm hB).trans hf).trans hy
  rw [Matrix.one_mul, Matrix.mul_nonsing_inv _ hB] at h1
  exact h1.isMarkedDiffeoEquiv

end SurfaceModel

/-! ### Points of the stratum of the paper: the zeros have no names -/

namespace Sat20U

open Moduli

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type*} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] (𝔐 : SurfaceModel g κ A) {σ : Equiv.Perm (Fin m)}

/-- (D) `y` is the surface `x` with the zeros permuted by `σ` -/
def Partner (σ : Equiv.Perm (Fin m)) (x y : X) : Prop := PIso σ (𝔐.α x) (𝔐.α y)

/-- (D) **the surfaces `x` and `y` are the same point of the stratum with unlabelled zeros** -/
def UEquiv (x y : X) : Prop := ∃ σ, Partner 𝔐 σ x y

variable {𝔐}

lemma Partner.symm {x y : X} (h : Partner 𝔐 σ x y) : Partner 𝔐 σ⁻¹ y x := PIso.symm h

lemma Partner.unique {x y z : X} (h : Partner 𝔐 σ x y) (h' : Partner 𝔐 σ x z) : 𝔐.Equiv y z :=
  PIso.unique h h'

lemma Partner.congr_right {x y z : X} (h : Partner 𝔐 σ x y) (h' : 𝔐.Equiv y z) :
    Partner 𝔐 σ x z := PIso.congr_right h h'

lemma UEquiv.of_equiv {x y : X} (h : 𝔐.Equiv x y) : UEquiv 𝔐 x y := ⟨1, pIso_one.2 h⟩

lemma UEquiv.symm {x y : X} (h : UEquiv 𝔐 x y) : UEquiv 𝔐 y x := by
  obtain ⟨σ, h⟩ := h; exact ⟨_, h.symm⟩

lemma UEquiv.trans {x y z : X} (h : UEquiv 𝔐 x y) (h' : UEquiv 𝔐 y z) : UEquiv 𝔐 x z := by
  obtain ⟨σ, h⟩ := h; obtain ⟨τ, h'⟩ := h'; exact ⟨_, PIso.trans h h'⟩

/-- the action of `SL(2, ℝ)` respects partners -/
lemma Partner.smul {x y : X} (h : Partner 𝔐 σ x y) (B : SL(2, ℝ)) :
    Partner 𝔐 σ (B • x) (B • y) := by
  obtain ⟨f, hf⟩ := h
  obtain ⟨fx, hx⟩ := 𝔐.spec.2.2.1 B x
  obtain ⟨fy, hy⟩ := 𝔐.spec.2.2.1 B y
  have hB : IsUnit B.val.det := by rw [B.2]; exact isUnit_one
  have h1 := (((PermHomeo.of_affine hx).symm hB).trans hf).trans (PermHomeo.of_affine hy)
  rw [Matrix.one_mul, Matrix.mul_nonsing_inv _ hB, inv_one, mul_one, one_mul] at h1
  exact ⟨_, h1⟩

variable (𝔐) in
/-- (D) **the affine invariant submanifold of the stratum `H₁(κ)` of the paper that belongs to
`y`**, as a subset of the level cover: the points that represent the same point of the stratum as a
point of the closure of the orbit of `y` (affine invariant submanifolds are orbit closures, [EMM15,
Theorem 2.1]).  It is the preimage of the orbit closure in the stratum (`uLocus_eq`). -/
def uLocus (y : unitAreaLocus A) : Set (unitAreaLocus A) :=
  {z | ∃ x ∈ closure (MulAction.orbit SL(2, ℝ) y), UEquiv 𝔐 (x : X) (z : X)}

lemma mem_uLocus (y : unitAreaLocus A) : y ∈ uLocus 𝔐 y :=
  ⟨y, subset_closure (MulAction.mem_orbit_self y), .of_equiv (.refl 𝔐 _)⟩

lemma smul_mem_uLocus {y z : unitAreaLocus A} (hz : z ∈ uLocus 𝔐 y) (B : SL(2, ℝ)) :
    B • z ∈ uLocus 𝔐 y := by
  obtain ⟨x, hx, σ, h⟩ := hz
  refine ⟨B • x, ?_, σ, h.smul B⟩
  have hmaps : MapsTo (fun w : unitAreaLocus A => B • w) (MulAction.orbit SL(2, ℝ) y)
      (MulAction.orbit SL(2, ℝ) y) := by
    rintro _ ⟨h, rfl⟩
    exact ⟨B * h, by simp [mul_smul]⟩
  exact hmaps.closure (continuous_const_smul B) hx

end Sat20U

namespace SurfaceModel

open Moduli

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type*} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] (𝔐 : SurfaceModel g κ A)

/-- The systole `sys` of a point of `X`: the length of a shortest saddle connection. -/
noncomputable def sys (x : X) : ℝ := systole (𝔐.α x)

lemma sys_nonneg (x : X) : 0 ≤ 𝔐.sys x := systole_nonneg _

/-- The **saturation** of a subset of the unit-area locus: the preimage of its image in the
stratum. -/
def saturate (s : Set (unitAreaLocus A)) : Set (unitAreaLocus A) :=
  {y | ∃ x ∈ s, 𝔐.Equiv (x : X) (y : X)}

lemma subset_saturate (s : Set (unitAreaLocus A)) : s ⊆ 𝔐.saturate s :=
  fun x hx => ⟨x, hx, Equiv.refl 𝔐 _⟩

/-- A subset of the unit-area locus of `X` is the preimage of an **affine invariant submanifold
of the stratum** `H₁(κ)` of the paper, whose zeros have no names.  By [EMM15, Theorem 2.1 and
Definitions 1.1–1.2] the affine invariant submanifolds of the stratum are exactly the orbit closures
`closure (SL(2, ℝ) • y)`; the preimage in `X` of such an orbit closure is `Sat20U.uLocus 𝔐 y`, and
it is closed because `X` is a finite cover of the stratum. -/
structure IsStratumLocus (N : Set (unitAreaLocus A)) : Prop where
  isClosed : IsClosed N
  exists_orbit : ∃ y : unitAreaLocus A, N = Sat20U.uLocus 𝔐 y

variable {𝔐} in
/-- A stratum locus is invariant under `SL(2, ℝ)`. -/
lemma IsStratumLocus.smul_mem {N : Set (unitAreaLocus A)} (hN : 𝔐.IsStratumLocus N)
    (B : SL(2, ℝ)) {x : unitAreaLocus A} (hx : x ∈ N) : B • x ∈ N := by
  obtain ⟨y, rfl⟩ := hN.exists_orbit
  exact Sat20U.smul_mem_uLocus hx B

/-- (D) What a family `o` of loci `N` and functions `f_N` has to satisfy to be used in Theorem 1.10
in place of the affine invariant submanifolds of the stratum and their heights in [EMM15].

* the family is countable ([EMM15, Proposition 2.16]);
* its members are closed and invariant, and `f_N` is a regularized height for `N` (Lemma 2.1) that
  is a function on the stratum; the same for `f_∅`;
* `cover`: if the orbit closure of a point `y` of `M = closure (SL(2, ℝ) • x)` is not `M`, then `y`
  lies in a member of the family that does not contain `x`.

The affine invariant submanifolds of the stratum of the paper, whose zeros have no names, satisfy
this (`Sat20U.ownOK_uLocus`). -/
structure OwnOK (o : Set (Set (unitAreaLocus A)) ×
    (Set (unitAreaLocus A) → unitAreaLocus A → ℝ≥0∞)) : Prop where
  countable : o.1.Countable
  isClosed : ∀ N ∈ o.1, IsClosed N
  smul_mem : ∀ N ∈ o.1, ∀ (B : SL(2, ℝ)) (x : unitAreaLocus A), x ∈ N → B • x ∈ N
  height : ∀ N, N = ∅ ∨ N ∈ o.1 → IsRegularHeight N (o.2 N)
  equiv : ∀ N, N = ∅ ∨ N ∈ o.1 → ∀ x y : unitAreaLocus A, 𝔐.Equiv (x : X) (y : X) →
    o.2 N x = o.2 N y
  cover : ∀ x y : unitAreaLocus A, y ∈ closure (MulAction.orbit SL(2, ℝ) x) →
    closure (MulAction.orbit SL(2, ℝ) y) ≠ closure (MulAction.orbit SL(2, ℝ) x) →
    ∃ N ∈ o.1, y ∈ N ∧ x ∉ N

open Classical in
/-- The own family of `𝔐`, if it has the properties `OwnOK`. -/
noncomputable def goodOwn : Option (Set (Set (unitAreaLocus A)) ×
    (Set (unitAreaLocus A) → unitAreaLocus A → ℝ≥0∞)) :=
  𝔐.own.filter fun o => decide (𝔐.OwnOK o)

variable {𝔐} in
lemma ownOK_of_goodOwn {o : Set (Set (unitAreaLocus A)) ×
    (Set (unitAreaLocus A) → unitAreaLocus A → ℝ≥0∞)} (h : 𝔐.goodOwn = some o) : 𝔐.OwnOK o := by
  classical
  have := (Option.filter_eq_some_iff.1 h).2
  simpa using this

lemma goodOwn_eq_none (h : 𝔐.own = none) : 𝔐.goodOwn = none := by
  unfold goodOwn; rw [h]; rfl

lemma goodOwn_eq_some {o : Set (Set (unitAreaLocus A)) ×
    (Set (unitAreaLocus A) → unitAreaLocus A → ℝ≥0∞)} (h : 𝔐.own = some o) (ho : 𝔐.OwnOK o) :
    𝔐.goodOwn = some o := by
  classical
  unfold goodOwn
  rw [h]
  exact Option.filter_eq_some_iff.2 ⟨rfl, by simpa using ho⟩

/-- **The loci of Theorem 1.10**: the preimages of the affine invariant submanifolds of the stratum
(`IsStratumLocus`), or the members of the own family of `𝔐` if it has one. -/
def IsLocus (N : Set (unitAreaLocus A)) : Prop :=
  match 𝔐.goodOwn with
  | none => 𝔐.IsStratumLocus N
  | some o => N ∈ o.1

variable {𝔐} in
lemma isLocus_iff_of_none (h : 𝔐.goodOwn = none) {N : Set (unitAreaLocus A)} :
    𝔐.IsLocus N ↔ 𝔐.IsStratumLocus N := by unfold IsLocus; rw [h]

variable {𝔐} in
lemma isLocus_iff_of_some {o : Set (Set (unitAreaLocus A)) ×
    (Set (unitAreaLocus A) → unitAreaLocus A → ℝ≥0∞)} (h : 𝔐.goodOwn = some o)
    {N : Set (unitAreaLocus A)} : 𝔐.IsLocus N ↔ N ∈ o.1 := by unfold IsLocus; rw [h]

variable {𝔐} in
lemma IsLocus.isClosed {N : Set (unitAreaLocus A)} (hN : 𝔐.IsLocus N) : IsClosed N := by
  rcases h : 𝔐.goodOwn with _ | o
  · exact ((isLocus_iff_of_none h).1 hN).isClosed
  · exact (ownOK_of_goodOwn h).isClosed N ((isLocus_iff_of_some h).1 hN)

variable {𝔐} in
lemma IsLocus.smul_mem {N : Set (unitAreaLocus A)} (hN : 𝔐.IsLocus N) (B : SL(2, ℝ))
    {x : unitAreaLocus A} (hx : x ∈ N) : B • x ∈ N := by
  rcases h : 𝔐.goodOwn with _ | o
  · exact ((isLocus_iff_of_none h).1 hN).smul_mem B hx
  · exact (ownOK_of_goodOwn h).smul_mem N ((isLocus_iff_of_some h).1 hN) B x hx

/-- The family `𝒜_M` of Section 1.6 of the paper, for `M = closure (SL(2, ℝ) • x₀)`: the empty
set together with the affine invariant submanifolds of the stratum that do not contain (the image
of) `M`.  The loci are represented by their preimages in `X` (`IsLocus`). -/
def excludedLoci (x₀ : unitAreaLocus A) : Set (Set (unitAreaLocus A)) :=
  {N | N = ∅ ∨ (𝔐.IsLocus N ∧ ¬ closure (MulAction.orbit SL(2, ℝ) x₀) ⊆ N)}

variable {𝔐} in
/-- The base point lies outside every locus of `𝒜_M`, because its orbit is dense in `M`. -/
lemma not_mem_of_mem_excludedLoci {x₀ : unitAreaLocus A} {N : Set (unitAreaLocus A)}
    (hN : N ∈ 𝔐.excludedLoci x₀) : x₀ ∉ N := by
  rcases hN with rfl | ⟨hN, hM⟩
  · exact notMem_empty _
  · intro hx
    apply hM
    apply closure_minimal _ hN.isClosed
    rintro _ ⟨h, rfl⟩
    exact hN.smul_mem h hx

/-- `f` is a **height function** for the locus `N` in the sense of [EMM15, Proposition 2.13]:
an `SO(2)`-invariant function `f : H₁(κ) → [1, ∞]` on the stratum (here: a function on `X` that
is constant on equivalence classes) such that

* (a) `f x = ∞` iff `x ∈ N`, `f` is bounded on compact sets disjoint from `N`, and for every
  finite `ℓ` the closure of `{f ≤ ℓ}` is compact and disjoint from `N`;
* (b) there is `b` such that for every `0 < c < 1` there is `t₀ > 0` with
  `(A_t f)(x) ≤ c f(x) + b` for all `x ∉ N` and all `t > t₀`;
* (c) there is `σ > 1` such that `σ⁻¹ f(x) ≤ f(h x) ≤ σ f(x)` for all `h` in a neighbourhood of
  the identity of `SL(2, ℝ)` and all `x`. -/
structure IsHeight (N : Set (unitAreaLocus A)) (f : unitAreaLocus A → ℝ≥0∞) : Prop where
  one_le : ∀ x, 1 ≤ f x
  equiv : ∀ x y : unitAreaLocus A, 𝔐.Equiv (x : X) (y : X) → f x = f y
  rot : ∀ (θ : ℝ) (x : unitAreaLocus A), f (SL2.rSL θ • x) = f x
  eq_top_iff : ∀ x, f x = ∞ ↔ x ∈ N
  bounded_on_compact : ∀ K : Set (unitAreaLocus A), IsCompact K → Disjoint K N →
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ x ∈ K, f x ≤ C
  compact_sublevel : ∀ ℓ : ℝ≥0∞, ℓ ≠ ∞ →
    IsCompact (closure {x | f x ≤ ℓ}) ∧ Disjoint (closure {x | f x ≤ ℓ}) N
  contraction : ∃ b : ℝ≥0∞, b ≠ ∞ ∧ ∀ c : ℝ, 0 < c → c < 1 → ∃ t₀ : ℝ, 0 < t₀ ∧
    ∀ x : unitAreaLocus A, x ∉ N → ∀ t : ℝ, t₀ < t →
      circleAvg t f x ≤ ENNReal.ofReal c * f x + b
  distortion : ∃ σ : ℝ≥0∞, 1 < σ ∧ σ ≠ ∞ ∧ ∀ᶠ h : SL(2, ℝ) in 𝓝 1,
    ∀ x : unitAreaLocus A, σ⁻¹ * f x ≤ f (h • x) ∧ f (h • x) ≤ σ * f x

end SurfaceModel

end RationalBilliards
