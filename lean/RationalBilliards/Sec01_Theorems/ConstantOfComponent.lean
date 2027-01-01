/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec01_Theorems.AlmostEverySurface
import RationalBilliards.Sec01_Theorems.BilliardCounting
import RationalBilliards.Sec01_Theorems.LSurfacesNearby
import RationalBilliards.Sec13_MarkedPoints.SameSurfaceNearby

/-!
# The cylinder constant of the Masur–Veech measure does not depend on the level cover

Two level covers `P₁`, `P₂` of a component of a stratum contain a common surface with a dense orbit
in both: near a common surface they are homeomorphic with the same surfaces, and the surfaces
without a dense orbit are a meagre set in both.  For such a surface `μ_X` is the Masur–Veech measure
in both, and `c_cyl(μ_X)` depends on the surface only.

* `exists_common_dense`: the common surface with a dense orbit;
* **`ccyl_masurVeech_eq`**.

All marked points are zeros and the genus is at least two.  No `sorry`; the cited theorems are those
of `Sec01_Theorems/DenseOrbits.lean` and of Theorem 1.3.
-/

open MeasureTheory Set Filter Topology Dynamics
open scoped ENNReal Manifold MatrixGroups Real

namespace RationalBilliards
namespace Generic

open Sat13 Sat18Cnt Sat19 Sec13 Moduli

variable {g m : ℕ} {κ : Fin m → ℕ} {P₁ P₂ : StratumPt g κ}

/-- **a common surface with a dense orbit in both level covers** -/
theorem exists_common_dense (ho : IsOrdinary g κ) {Φ : P₁.𝔐.S₀ ≃ₜ P₂.𝔐.S₀}
    (h : IsoTS (P₁.𝔐.α (P₁.x : P₁.X)) (P₂.𝔐.α (P₂.x : P₂.X)) Φ) :
    ∃ (y₁ : unitAreaLocus P₁.A) (y₂ : unitAreaLocus P₂.A) (Ψ : P₁.𝔐.S₀ ≃ₜ P₂.𝔐.S₀),
      closure (MulAction.orbit SL(2, ℝ) y₁) = univ ∧
      closure (MulAction.orbit SL(2, ℝ) y₂) = univ ∧
      IsoTS (P₁.𝔐.α (y₁ : P₁.X)) (P₂.𝔐.α (y₂ : P₂.X)) Ψ := by
  have hQ := P₁.str.periodManifold.isQuadraticConeScaling
  have : LocallyCompactSpace (unitAreaLocus P₁.A) :=
    (isClosed_unitAreaLocus P₁.A).isClosedEmbedding_subtypeVal.locallyCompactSpace
  obtain ⟨φ, hφ, hev⟩ := exists_local_homeo h
  obtain ⟨O, hOs, hO, hxO⟩ := eventually_nhds_iff.1 (hev.and (φ.open_source.mem_nhds hφ))
  have harea : ∀ u ∈ O, P₂.A (φ u) = 1 ↔ P₁.A u = 1 := fun u hu => by
    obtain ⟨⟨Ψ, hΨ⟩, -⟩ := hOs u hu
    have h1 := flatArea_iso Ψ hΨ.smooth hΨ.form
    rw [Sat13.flatArea_eq P₁.𝔐, Sat13.flatArea_eq P₂.𝔐] at h1
    rw [← ENNReal.ofReal_eq_one, h1, ENNReal.ofReal_eq_one]
  obtain ⟨𝒞₁, hc₁, a1, b1⟩ := exists_family P₁.𝔐 ho.1 ho.2 P₁.cover
  obtain ⟨𝒞₂, hc₂, a2, b2⟩ := exists_family P₂.𝔐 ho.1 ho.2 P₂.cover
  let U : Set (unitAreaLocus P₁.A) := (↑) ⁻¹' O
  have hU : IsOpen U := hO.preimage continuous_subtypeVal
  let B : Set (unitAreaLocus P₂.A) → Set (unitAreaLocus P₁.A) := fun M =>
    {y | y ∈ U ∧ ∃ z ∈ M, (z : P₂.X) = φ y}
  have hn1 : ∀ M ∈ 𝒞₁, IsMeagre M := fun M hM => by
    have hcl := (a1 M hM).1.2.1
    refine IsNowhereDense.isMeagre ?_
    rw [hcl.isNowhereDense_iff]
    by_contra hi
    exact (a1 M hM).2 (eq_univ_of_interior (g := g) (κ := κ) (a1 M hM).1
      (ne_empty_iff_nonempty.1 hi))
  have hn2 : ∀ M ∈ 𝒞₂, IsMeagre (B M) := fun M hM => by
    have hcl := (a2 M hM).1.2.1
    refine IsNowhereDense.isMeagre ?_
    by_contra hi
    refine (a2 M hM).2 (eq_univ_of_interior (g := g) (κ := κ) (a2 M hM).1 ?_)
    obtain ⟨w, hw⟩ := ne_empty_iff_nonempty.1 hi
    obtain ⟨w', hw', hwB⟩ := mem_closure_iff.1 (interior_subset hw) _ isOpen_interior hw
    -- `B M` is closed in `U`
    have hBcl : ∀ y ∈ U, y ∈ closure (B M) → y ∈ B M := fun y hy hyc => by
      obtain ⟨C, hC, hCM⟩ := isClosed_induced_iff.1 hcl
      have h1 : ContinuousAt (fun y : unitAreaLocus P₁.A => φ y) y :=
        (φ.continuousAt (hOs _ hy).2).comp continuous_subtypeVal.continuousAt
      have h2 : φ y ∈ closure C := h1.continuousWithinAt.mem_closure hyc (by
        rintro y' ⟨-, z, hz, e⟩
        rw [← hCM] at hz
        change φ y' ∈ C
        rw [← e]; exact hz)
      rw [hC.closure_eq] at h2
      exact ⟨hy, ⟨φ y, (harea _ hy).2 y.2⟩, by rw [← hCM]; exact h2, rfl⟩
    -- an open set of `P₁` in it is carried to an open set in `M`
    obtain ⟨W, hW, hWe⟩ := isOpen_induced_iff.1 (isOpen_interior (s := closure (B M)))
    refine ⟨⟨φ w', (harea _ hwB.1).2 w'.2⟩, mem_interior.2
      ⟨{z | (z : P₂.X) ∈ φ.target ∩ φ.symm ⁻¹' (W ∩ O)}, ?_,
        (φ.isOpen_inter_preimage_symm (hW.inter hO)).preimage continuous_subtypeVal, ?_⟩⟩
    · rintro z ⟨hz, hzW, hzO⟩
      have h1 : P₁.A (φ.symm z) = 1 := by
        rw [← harea _ hzO, φ.right_inv hz]; exact z.2
      have h2 : (⟨φ.symm z, h1⟩ : unitAreaLocus P₁.A) ∈ interior (closure (B M)) := by
        rw [← hWe]; exact hzW
      obtain ⟨-, z', hz', e⟩ := hBcl _ hzO (interior_subset h2)
      have : z' = z := Subtype.ext (e.trans (φ.right_inv hz))
      exact this ▸ hz'
    · have hs := (hOs _ hwB.1).2
      refine ⟨φ.map_source hs, ?_⟩
      rw [mem_preimage, φ.left_inv hs]
      refine ⟨?_, hwB.1⟩
      rw [← hWe] at hw'; exact hw'
  have hmeag : IsMeagre ((⋃ M ∈ 𝒞₁, M) ∪ ⋃ M ∈ 𝒞₂, B M) :=
    (isMeagre_biUnion hc₁ hn1).union (isMeagre_biUnion hc₂ hn2)
  obtain ⟨y, hyU, hy⟩ := (dense_of_mem_residual hmeag).inter_open_nonempty U hU ⟨P₁.x, hxO⟩
  rw [compl_union] at hy
  obtain ⟨Ψ, hΨ⟩ := (hOs _ hyU).1
  refine ⟨y, ⟨φ y, (harea _ hyU).2 y.2⟩, Ψ, ?_, ?_, hΨ⟩
  · by_contra hcon
    obtain ⟨M, hM, h1⟩ := b1 y hcon
    exact hy.1 (mem_iUnion₂.2 ⟨M, hM, h1⟩)
  · by_contra hcon
    obtain ⟨M, hM, h1⟩ := b2 _ hcon
    exact hy.2 (mem_iUnion₂.2 ⟨M, hM, hyU, _, h1, rfl⟩)

/-- (D) the surface of a point of a level cover -/
noncomputable def surfaceAt (P : StratumPt g κ) (hm : 1 ≤ m) (y : unitAreaLocus P.A) :
    MarkedSurface where
  T₀ := P.𝔐.S₀
  m := m
  κ := κ
  q₀ := P.𝔐.p₀
  β := P.𝔐.α (y : P.X)
  inj := P.𝔐.spec.1
  pos := hm
  area := Sat13.flatArea_unit P.𝔐 y

lemma isPt_of_iso {P P' : StratumPt g κ} (hm : 1 ≤ m) {y : unitAreaLocus P.A}
    {y' : unitAreaLocus P'.A} {Ψ : P'.𝔐.S₀ ≃ₜ P.𝔐.S₀}
    (h : IsoTS (P'.𝔐.α (y' : P'.X)) (P.𝔐.α (y : P.X)) Ψ) :
    StratumPt.IsPt (surfaceAt P hm y) (P'.at y') := by
  refine ⟨Ψ, h.marks, h.smooth, h.smooth_symm, fun x hx v => ?_⟩
  have e : (P.𝔐.α (y : P.X)).complexCovector (Ψ x) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Ψ x v) =
    (P'.𝔐.α (y' : P'.X)).complexCovector x v := h.form x hx v
  change (P.𝔐.α (y : P.X)).realCovector (Ψ x) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Ψ x v) =
    (P'.𝔐.α (y' : P'.X)).realCovector x v
  rw [TranslationStructure.realCovector_def, TranslationStructure.realCovector_def, e]

/-- two points of level covers that are the same surface -/
lemma exists_iso {Z : MarkedSurface} {P₁ P₂ : StratumPt g Z.κ} (h₁ : P₁.IsPt Z)
    (h₂ : P₂.IsPt Z) :
    ∃ Φ, IsoTS (P₁.𝔐.α (P₁.x : P₁.X)) (P₂.𝔐.α (P₂.x : P₂.X)) Φ := by
  have key : ∀ P : StratumPt g Z.κ, P.IsPt Z → ∃ Φ, IsoTS (P.𝔐.α (P.x : P.X)) Z.β Φ := by
    rintro P ⟨Φ, a, b, c, d⟩
    refine ⟨Φ, a, b, c, fun x hx v => ?_⟩
    have e : ![(cv Z.β (Φ x) (dm Φ x v)).re, (cv Z.β (Φ x) (dm Φ x v)).im] =
        ![(cv (P.𝔐.α (P.x : P.X)) x v).re, (cv (P.𝔐.α (P.x : P.X)) x v).im] := by
      have e := d x hx v
      rw [TranslationStructure.realCovector_def] at e
      exact e.trans (TranslationStructure.realCovector_def _ _ _)
    exact Complex.ext (congrFun e 0) (congrFun e 1)
  obtain ⟨Φ₁, k₁⟩ := key P₁ h₁
  obtain ⟨Φ₂, k₂⟩ := key P₂ h₂
  exact ⟨_, k₁.trans k₂.symm⟩

/-- **the cylinder constant of the Masur–Veech measure is the same for all level covers that contain
a given surface** -/
theorem ccyl_masurVeech_eq {Z : MarkedSurface} {P₁ P₂ : StratumPt g Z.κ} (ho : IsOrdinary g Z.κ)
    (h₁ : P₁.IsPt Z) (h₂ : P₂.IsPt Z) {ν₁ : Measure (unitAreaLocus P₁.A)}
    {ν₂ : Measure (unitAreaLocus P₂.A)} (hν₁ : IsMasurVeech g Z.κ ν₁)
    (hν₂ : IsMasurVeech g Z.κ ν₂) :
    ccyl (ν₁.map P₁.𝔐.proj) (cylN P₁.𝔐) = ccyl (ν₂.map P₂.𝔐.proj) (cylN P₂.𝔐) := by
  obtain ⟨Φ, h⟩ := exists_iso h₁ h₂
  obtain ⟨y₁, y₂, Ψ, hy₁, hy₂, hΨ⟩ := exists_common_dense ho h
  have hr : IsoTS (P₁.𝔐.α (y₁ : P₁.X)) (P₁.𝔐.α (y₁ : P₁.X)) _ := hΨ.trans hΨ.symm
  exact ccyl_indep (Z := surfaceAt P₁ Z.pos y₁) (P := P₁.at y₁) (P' := P₂.at y₂)
    (isPt_of_iso Z.pos hr) (isPt_of_iso Z.pos hΨ.symm)
    (Or.inl ⟨ho, ν₁, isOrbitMeasure_of_dense P₁.𝔐 ho.1 ho.2 P₁.cover hν₁ hy₁, rfl⟩)
    (Or.inl ⟨ho, ν₂, isOrbitMeasure_of_dense P₂.𝔐 ho.1 ho.2 P₂.cover hν₂ hy₂, rfl⟩)

end Generic
end RationalBilliards
