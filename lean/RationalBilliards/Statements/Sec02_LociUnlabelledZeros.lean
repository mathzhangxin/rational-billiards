/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Statements.Sec02_Lemma23
import RationalBilliards.Sec01_Theorems.BackwardCriterionUnlabelled

/-!
# The setting of Sections 2 to 12 with exactly the loci of the paper

Paper, tex 461–469 and 844–845: `𝒜_M` consists of `∅` and of the affine invariant submanifolds
of the stratum `H(κ)` that do not contain `M`.  In `H(κ)` the zeros of a surface have no labels.

A `Setting` carries a surface model, and the model decides which loci are used
(`SurfaceModel.IsLocus`).  A model without a family of its own takes the affine invariant
submanifolds of this stratum and, as heights, the regularized functions of [EMM15, Proposition 2.13]
(`SurfaceModel.IsStratumLocus`, `SurfaceModel.heightEMM`).

This file does the same for given heights.  For every `Setting` and every family `f` of heights
for the loci of the paper there is a `Setting` for the same orbit closure and the same measure,
`Setting.unlabelled`, whose loci are exactly those of the paper (`mem_loci_unlabelled`) and whose
heights are the given `f` (`ht_unlabelled`); such a family `f` exists (`exists_isUHeight`).

**How to read the statements over a `Setting`.**  Each of them holds for every `Setting`, so also
for `S.unlabelled hf`.  Read there, `Loci`, `Law` and `Initial` are those of the paper:
`Initial` is written out in `initial_unlabelled_iff`, `Law` in `law_unlabelled_iff`.

Axioms: the heights [EMM15, Proposition 2.13], and the axioms used in the construction of the
surface model (orbit closures, countability of the affine invariant submanifolds, no zero
exponents).
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups

namespace RationalBilliards
namespace Sat21

open Dynamics Moduli Sat19 Sat20U Sec13

namespace Setting

variable {g m : ℕ} {κ : Fin m → ℕ} (S : Setting g κ)

/-- **the heights for the loci of the paper exist** (Lemma 2.1, tex 847–870): one family `f` with a
regularized height `f N` for `N = ∅` and for each affine invariant submanifold `N` of the stratum
with unlabelled zeros; `f N` is a function on the stratum -/
theorem exists_isUHeight : ∃ f : Set (unitAreaLocus S.P.A) → unitAreaLocus S.P.A → ℝ≥0∞,
    IsUHeight S.P.𝔐 f := by
  classical
  have := S.coverFacts
  have h : ∀ N : Set (unitAreaLocus S.P.A), ∃ F : unitAreaLocus S.P.A → ℝ≥0∞,
      N = ∅ ∨ N ∈ range (uLocus S.P.𝔐) → IsRegularHeight N F ∧
        ∀ x y : unitAreaLocus S.P.A, S.P.𝔐.Equiv (x : S.P.X) (y : S.P.X) → F x = F y := fun N => by
    by_cases hN : N ∈ range (uLocus S.P.𝔐)
    · obtain ⟨y, rfl⟩ := hN
      obtain ⟨F, h1, h2⟩ := exists_uHeight S.hg S.hκ S.P.cover.toCoverGeom y
      exact ⟨F, fun _ => ⟨h1, h2⟩⟩
    · by_cases h0 : N = ∅
      · subst h0
        exact ⟨S.P.𝔐.heightEMM S.hg S.hκ ∅, fun _ =>
          ⟨isRegularHeight_heightEMM S.hg S.hκ (Or.inl rfl), fun x y e =>
            Sat20.heightEMM_equiv S.P.𝔐 S.hg S.hκ S.P.cover.toCoverGeom _ e⟩⟩
      · exact ⟨fun _ => ∞, fun h => (h.elim h0 hN).elim⟩
  choose f hf using h
  exact ⟨f, fun N hN => hf N hN⟩

variable {f : Set (unitAreaLocus S.P.A) → unitAreaLocus S.P.A → ℝ≥0∞}

/-- (D) **the setting with the loci of the paper**: the same stratum, orbit closure `M` and measure
`μ` as in `S`; the loci are the affine invariant submanifolds of the stratum with unlabelled zeros
and the heights are `f` -/
noncomputable def unlabelled (_hf : IsUHeight S.P.𝔐 f) : Setting g κ :=
  Setting.of (withOwn S.P (range (uLocus S.P.𝔐), f)) S.hg S.hκ (x₀ := S.x₀) (μ := S.μ) S.hμ

variable (hf : IsUHeight S.P.𝔐 f)

private theorem goodOwn_unlabelled :
    (S.unlabelled hf).P.𝔐.goodOwn = some (range (uLocus S.P.𝔐), f) :=
  SurfaceModel.OwnOK.withOwn (ownOK_uLocus S.hg S.hκ S.P.cover.toCoverGeom hf)

/-- **the loci are those of the paper**: `𝒜_M` consists of `∅` and of the affine invariant
submanifolds `N` of the stratum with unlabelled zeros with `M ⊄ N`.  They are given by their
preimages `uLocus y` on the level cover (`Sat20U.uLocus_eq`: `uLocus y` is the preimage of the
closure of the orbit of the image of `y`). -/
theorem mem_loci_unlabelled (N : Set (unitAreaLocus S.P.A)) :
    N ∈ (S.unlabelled hf).Loci ↔ N = ∅ ∨ (N ∈ range (uLocus S.P.𝔐) ∧
      ¬ closure (MulAction.orbit SL(2, ℝ) S.x₀) ⊆ N) :=
  or_congr_right (and_congr_left' (SurfaceModel.isLocus_iff_of_some (S.goodOwn_unlabelled hf)))

/-- the heights are the given functions `f N` -/
theorem ht_unlabelled (a : (S.unlabelled hf).Loci) : (S.unlabelled hf).ht a = f a.1 :=
  haveI := (S.unlabelled hf).coverFacts
  SurfaceModel.height_own S.hg S.hκ _ (S.goodOwn_unlabelled hf)
    (a.2.imp id fun h => (SurfaceModel.isLocus_iff_of_some (S.goodOwn_unlabelled hf)).1 h.1)

/-- **`Initial` for the setting with unlabelled zeros is the hypothesis of Theorem 1.10 in the
paper** (tex 471–480): `ν` is a `U`-invariant probability measure carried by `M`, and for
`ν_j = (a_{-j})_* ν`, `sup_j ∫ sys^{-3/2} dν_j < ∞` and `sup_j ∫ f_N dν_j < ∞` for every `N ∈ 𝒜_M`,
where `𝒜_M` has no other members than in the paper. -/
theorem initial_unlabelled_iff (ν : Measure (unitAreaLocus S.P.A)) :
    (S.unlabelled hf).Initial ν ↔
      IsProbabilityMeasure ν ∧ ν (closure (MulAction.orbit SL(2, ℝ) S.x₀))ᶜ = 0 ∧
      (∀ s : ℝ, ν.map (fun y => SL2.uSL s • y) = ν) ∧
      (∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ j : ℕ, ∫⁻ y, S.P.𝔐.sysInv (3 / 2) y
        ∂(ν.map fun y => SL2.aSL (-(j : ℝ)) • y) ≤ C) ∧
      ∀ N, N = ∅ ∨ (N ∈ range (uLocus S.P.𝔐) ∧
          ¬ closure (MulAction.orbit SL(2, ℝ) S.x₀) ⊆ N) →
        ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ j : ℕ,
          ∫⁻ y, f N y ∂(ν.map fun y => SL2.aSL (-(j : ℝ)) • y) ≤ C := by
  have key : ∀ N (hN : N ∈ (S.unlabelled hf).Loci),
      (S.unlabelled hf).P.𝔐.height (S.unlabelled hf).hg (S.unlabelled hf).hκ N = f N :=
    fun N hN => S.ht_unlabelled hf ⟨N, hN⟩
  constructor
  · intro h
    refine ⟨h.prob, h.carried, h.uInv, h.sys, fun N hN => ?_⟩
    have hN' := (S.mem_loci_unlabelled hf N).2 hN
    have := h.height N hN'
    rw [key N hN'] at this
    exact this
  · rintro ⟨h1, h2, h3, h4, h5⟩
    refine ⟨h1, h2, h3, h4, fun N hN => ?_⟩
    rw [key N hN]
    exact h5 N ((S.mem_loci_unlabelled hf N).1 hN)

/-- **`Law` for the setting with unlabelled zeros** (tex 1306–1312): the measures `ρ` of Section 4,
with (4.1) for the loci of the paper and the heights `f N` -/
theorem law_unlabelled_iff (Cb : (S.unlabelled hf).Loci → ℝ≥0∞)
    (ρ : Measure (S.unlabelled hf).Base) :
    (S.unlabelled hf).Law Cb ρ ↔ IsProbabilityMeasure ρ ∧
      (∀ t : ℝ, ρ.map (fun x => SL2.uSL t • x) = ρ) ∧
      ∀ (i : ℕ) (a : (S.unlabelled hf).Loci), ∫⁻ x, f a.1 ((S.unlabelled hf).pr x)
        ∂(ρ.map fun x => SL2.aSL (-(i : ℝ)) • x) ≤ Cb a := by
  constructor
  · intro h
    refine ⟨h.prob, h.uInv, fun i a => ?_⟩
    have := h.height i a
    rwa [S.ht_unlabelled hf a] at this
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, h2, fun i a => ?_⟩
    rw [S.ht_unlabelled hf a]
    exact h3 i a

/-- **For every orbit closure `M` with its measure `μ` there is a `Setting` with exactly the loci of
the paper**, with no hypothesis: `x₀`, `μ` and the space are the given ones, and `N` is a locus if
and only if it is empty or an affine invariant submanifold of the stratum with unlabelled zeros that
does not contain `M`. -/
theorem exists_unlabelled (P : StratumPt g κ) (hg : 2 ≤ g) (hκ : ∀ i, 1 ≤ κ i)
    {x₀ : unitAreaLocus P.A} {μ : Measure (unitAreaLocus P.A)} (hμ : IsOrbitMeasure g κ x₀ μ) :
    ∃ (f : Set (unitAreaLocus P.A) → unitAreaLocus P.A → ℝ≥0∞) (hf : IsUHeight P.𝔐 f),
      ∀ N : Set (unitAreaLocus P.A), N ∈ ((Setting.of P hg hκ hμ).unlabelled hf).Loci ↔
        N = ∅ ∨ (N ∈ range (uLocus P.𝔐) ∧ ¬ closure (MulAction.orbit SL(2, ℝ) x₀) ⊆ N) := by
  obtain ⟨f, hf⟩ := (Setting.of P hg hκ hμ).exists_isUHeight
  exact ⟨f, hf, (Setting.of P hg hκ hμ).mem_loci_unlabelled hf⟩

end Setting

end Sat21
end RationalBilliards
