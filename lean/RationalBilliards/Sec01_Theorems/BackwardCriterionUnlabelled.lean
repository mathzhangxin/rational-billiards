/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec01_Theorems.UnlabelledStratum
import RationalBilliards.Sec01_Theorems.MarkedSurfaces

/-!
# Theorem 1.10 for the stratum with unlabelled zeros

Paper v14, tex 219–224, 461–480.  The hypothesis on the measure `ν` is made for the loci of the
stratum of the paper, where the zeros of a surface have no labels (`Sat20U.uLocus`, the preimages of
the orbit closures in that stratum, `Sat20U.uLocus_eq`), and for arbitrary functions `f N` with the
properties of Lemma 2.1.  Such functions exist (`Sat20U.exists_uHeight` for one
locus, `Sat21.exists_heights` for all).  The measure `ν` lives on the level cover; for measures on
the stratum and on the source `M` of the immersion see `Main.theorem_1_10`.

The proof is Theorem 1.10 for the same surface model with this family of loci
(`SurfaceModel.withOwn`).
-/

open Set Filter Topology MeasureTheory Dynamics
open scoped ENNReal MatrixGroups Dynamics

namespace RationalBilliards
namespace Sat20U

open Moduli Sat19 Sec13 Sat18Cnt

section

variable {g m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X] [MulAction SL(2, ℝ) X]
  [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ} [hS : IsAbelianStratum g κ A]
  {𝔐 : SurfaceModel g κ A}

/-- (D) `f` gives a height for `∅` and for each locus of the stratum with unlabelled zeros: a
function on the stratum with the properties of Lemma 2.1.  Only the invariance under isomorphisms
that fix the zeros is asked; a function on the stratum with unlabelled zeros has it. -/
def IsUHeight (𝔐 : SurfaceModel g κ A) (f : Set (unitAreaLocus A) → unitAreaLocus A → ℝ≥0∞) :
    Prop := ∀ N, N = ∅ ∨ N ∈ range (uLocus 𝔐) → IsRegularHeight N (f N) ∧
      ∀ x y : unitAreaLocus A, 𝔐.Equiv (x : X) (y : X) → f N x = f N y

/-- **the loci of the stratum with unlabelled zeros can be used in Theorem 1.10** -/
theorem ownOK_uLocus (hg : 2 ≤ g) (hκ : ∀ i, 1 ≤ κ i) (G : 𝔐.CoverGeom)
    {f : Set (unitAreaLocus A) → unitAreaLocus A → ℝ≥0∞} (hf : IsUHeight 𝔐 f) :
    𝔐.OwnOK (range (uLocus 𝔐), f) where
  countable := countable_uLocus hg hκ G
  isClosed := by rintro _ ⟨y, rfl⟩; exact isClosed_uLocus G y
  smul_mem := by rintro _ ⟨y, rfl⟩ B x hx; exact smul_mem_uLocus hx B
  height N hN := (hf N hN).1
  equiv N hN x y h := (hf N hN).2 x y h
  cover x y hy hne := ⟨_, ⟨y, rfl⟩, mem_uLocus y, fun hx => hne (closure_eq_of_mem_uLocus G hy hx)⟩

end

/-- the point `P` with another family of loci -/
def withOwn {g m : ℕ} {κ : Fin m → ℕ} (P : StratumPt g κ) (o : Set (Set (unitAreaLocus P.A)) ×
    (Set (unitAreaLocus P.A) → unitAreaLocus P.A → ℝ≥0∞)) : StratumPt g κ :=
  { P with
    𝔐 := P.𝔐.withOwn o
    cover₁ :=
      { Γ := P.cover₁.Γ
        continuous_deck := P.cover₁.continuous_deck
        equiv_iff := P.cover₁.equiv_iff } }

/-- **Theorem 1.10 (Backward moment criterion)** (tex 471–480) for the loci of the stratum with
unlabelled zeros: `μ` the measure of `M = closure (SL(2, ℝ) • x)`, `ν` a probability measure on `M`,
invariant under the horocycle flow, with `ν_j = (a_{-j})_* ν`, `sup_j ∫ sys^{-3/2} dν_j < ∞` and
`sup_j ∫ f_N dν_j < ∞` for `N = ∅` and for every affine invariant submanifold `N` of the stratum
that does not contain `M`.  Then `ν = μ`. -/
theorem theorem_1_10_unlabelled {g m : ℕ} {κ : Fin m → ℕ} (P : StratumPt g κ) (hg : 2 ≤ g)
    (hκ : ∀ i, 1 ≤ κ i) {μ : Measure (unitAreaLocus P.A)} (hμ : IsOrbitMeasure g κ P.x μ)
    {f : Set (unitAreaLocus P.A) → unitAreaLocus P.A → ℝ≥0∞} (hf : IsUHeight P.𝔐 f)
    (ν : Measure (unitAreaLocus P.A)) [IsProbabilityMeasure ν]
    (hM : ν (closure (MulAction.orbit SL(2, ℝ) P.x))ᶜ = 0)
    (hU : ∀ s : ℝ, ν.map (fun y => SL2.uSL s • y) = ν)
    (hsys : ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ j : ℕ,
      ∫⁻ y : unitAreaLocus P.A, (ENNReal.ofReal (P.𝔐.sys (y : P.X)))⁻¹ ^ (3 / 2 : ℝ)
        ∂(ν.map fun y => SL2.aSL (-(j : ℝ)) • y) ≤ C)
    (hN : ∀ N, N = ∅ ∨ (N ∈ range (uLocus P.𝔐) ∧
        ¬ closure (MulAction.orbit SL(2, ℝ) P.x) ⊆ N) →
      ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ j : ℕ, ∫⁻ y, f N y ∂(ν.map fun y => SL2.aSL (-(j : ℝ)) • y) ≤ C) :
    ν = μ := by
  have hok := ownOK_uLocus hg hκ P.cover.toCoverGeom hf
  let P' := withOwn P (range (uLocus P.𝔐), f)
  have : (P.𝔐.withOwn (range (uLocus P.𝔐), f)).CoverFacts :=
    SurfaceModel.CoverFacts.ofGeom P'.cover.toCoverGeom
  refine theorem_1_10_family hg hκ P.x μ hok
    (by
      intro _ _ _ ν _ h1 h2 h3 h4
      exact theorem_1_10_X38 hg hκ (P.𝔐.withOwn (range (uLocus P.𝔐), f)) P.x μ
        (P'.family hg hκ P.x μ) hμ.affine hμ.ergodic
        hμ.support ν h1 h2 h3 h4)
    hμ.affine hμ.ergodic hμ.support ν hM hU hsys fun N h => hN N (h.imp id fun k => ⟨k.1, ?_⟩)
  exact fun hsub => k.2 (hsub (subset_closure (MulAction.mem_orbit_self P.x)))

end Sat20U
end RationalBilliards
