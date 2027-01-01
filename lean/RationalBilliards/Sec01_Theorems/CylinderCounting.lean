/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec01_Theorems.MarkedSurfaces
import RationalBilliards.Sec01_Theorems.TorusCounting
import RationalBilliards.Sec02_Criterion.DenseOrbit

/-!
# The measure `μ_X` and Theorem 1.3 for every marked translation surface

Paper v14, tex 266–291 and Theorem 1.3 (tex 294–303).  For a point `P = [X]` of a stratum:

* `IsMuX P ν`: (D) `ν` is the measure `μ_X` of tex 268–284, by its three cases;
* `cases_complete`: "Every marked surface falls under one of these cases" (tex 285);
* `exists_isMuX`, `IsMuX.unique`: `μ_X` exists and is unique; in particular "the first and the third
  agree when both apply" (tex 285–286) and `μ_X` does not depend on the cover (tex 281–282);
* `IsMuX.ergodic`: it is an ergodic `SL(2, ℝ)`-invariant probability measure whose support is the
  orbit closure of `X` in the stratum (tex 268–270);
* `IsMuX.circle`: outside the torus case it is the limit of the circle averages of `X` (tex 283);
* **`IsMuX.theorem_1_3`**: Theorem 1.3.

No `sorry`.  The premise `StrataFacts` of two statements is the theorem `Sat19.strataFacts`.
-/

open MeasureTheory Set Filter Topology Dynamics Function
open scoped Manifold MatrixGroups ENNReal BoundedContinuousFunction Real

namespace RationalBilliards
namespace Sat19

open Moduli Sec13 Sat13 Sat18Cnt

variable {g m : ℕ} {κ : Fin m → ℕ}

/-! ### The definition -/

/-- (D) first case: "every marked point of `X` is a zero and `X` has genus at least two"
(tex 273) -/
def IsOrdinary (g : ℕ) {m : ℕ} (κ : Fin m → ℕ) : Prop := 2 ≤ g ∧ ∀ i, 1 ≤ κ i

/-- (D) second case: "a torus with one marked point" (tex 277); a zero of order zero only, so
`∑ κ = 0` and the genus is one -/
def IsTorusOne {m : ℕ} (κ : Fin m → ℕ) : Prop := m = 1 ∧ ∀ i, κ i = 0

/-- **"Every marked surface falls under one of these cases"** (tex 285) -/
theorem cases_complete (h : IsAdmissibleAbelianStratum g κ) :
    IsOrdinary g κ ∨ IsTorusOne κ ∨ 2 ≤ m := by
  obtain ⟨hg, hm, hs⟩ := h
  rcases Nat.lt_or_ge m 2 with h2 | h2
  · obtain rfl : m = 1 := by omega
    rw [Fin.sum_univ_one] at hs
    rcases Nat.eq_zero_or_pos (κ 0) with h0 | h0
    · exact Or.inr (Or.inl ⟨rfl, fun i => by rw [Subsingleton.elim i 0]; exact h0⟩)
    · exact Or.inl ⟨by omega, fun i => by rw [Subsingleton.elim i 0]; exact h0⟩
  · exact Or.inr (Or.inr h2)

lemma genus_one (h : IsAdmissibleAbelianStratum g κ) (h0 : ∀ i, κ i = 0) : g = 1 := by
  obtain ⟨h1, -, h2⟩ := h
  rw [Finset.sum_eq_zero fun i _ => h0 i] at h2
  omega

/-- (D) **`ν = μ_X`** (tex 268–284) for the point `P = [X]` of the stratum:
* all marked points are zeros and the genus is at least two: the image in the stratum of the affine
  measure on the orbit closure of `X`;
* `X` is a torus with one marked point: the `SL(2, ℝ)`-invariant probability measure on the stratum,
  the space of such tori;
* `X` has at least two marked points: the image `q_* μ̃` of the affine measure on the orbit closure
  of a triple cover `X̃` of `X` (Definition 13.3, `Sec13.muX`), for some cover and quotient map. -/
def IsMuX (P : StratumPt g κ) (ν : Measure P.𝔐.Stratum) : Prop :=
  (IsOrdinary g κ ∧ ∃ μ : Measure (unitAreaLocus P.A), IsOrbitMeasure g κ P.x μ ∧
    ν = μ.map P.𝔐.proj) ∨
  (IsTorusOne κ ∧ IsProbabilityMeasure ν ∧ ∀ h : SL(2, ℝ), MeasurePreserving (h • ·) ν ν) ∨
  (2 ≤ m ∧ ∃ (P' : StratumPt (upGenus g m) (upOrder κ)) (q : OrbCl P'.x → P.𝔐.Stratum)
    (μ' : Measure (unitAreaLocus P'.A)), IsQuotMap P.𝔐 P'.𝔐 P'.x P.x q ∧
      IsOrbitMeasure (upGenus g m) (upOrder κ) P'.x μ' ∧ ν = muX q μ')

/-! ### The circle limit upstairs -/

/-- Theorem 1.1 at a point of an ordinary stratum -/
theorem StratumPt.weakLimit (P : StratumPt g κ)
    (ho : IsOrdinary g κ) {μ : Measure (unitAreaLocus P.A)} (hμ : IsOrbitMeasure g κ P.x μ) :
    Tendsto (fun t : ℝ => circleProb t P.x) atTop (𝓝 (⟨μ, hμ.affine.isProbabilityMeasure⟩ :
      ProbabilityMeasure (unitAreaLocus P.A))) :=
  (P.allInputs).theorem11 ho.1 ho.2 P.x μ hμ.affine hμ.ergodic hμ.support

theorem StratumPt.circleLimit (P : StratumPt g κ)
    (ho : IsOrdinary g κ) {μ : Measure (unitAreaLocus P.A)} (hμ : IsOrbitMeasure g κ P.x μ) :
    CircleLimit g κ P.x μ := fun φ => by
  refine (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1
    (P.weakLimit ho hμ) φ).congr fun t => ?_
  exact integral_circleMeasure φ t P.x

/-- the affine measure of the orbit closure exists [EMM15, Theorem 2.1] -/
theorem StratumPt.exists_orbitMeasure (P : StratumPt g κ)
    (ho : IsOrdinary g κ) : ∃ μ, IsOrbitMeasure g κ P.x μ := by
  obtain ⟨μ, h1, h2, h3⟩ := (P.allInputs).emm21 ho.1 ho.2 P.x
  exact ⟨μ, h1, h2, h3⟩

lemma isOrdinary_up (hg : 1 ≤ g) (hm : 2 ≤ m) : IsOrdinary (upGenus g m) (upOrder κ) :=
  ⟨by have := three_le_upGenus hg hm; omega, one_le_upOrder κ⟩

/-! ### Existence -/

/-- **the measure `μ_X` exists** (tex 266–284) -/
theorem exists_isMuX (F : StrataFacts) (P : StratumPt g κ) :
    ∃ ν, IsMuX P ν := by
  rcases cases_complete P.admissible with ho | ht | hm
  · obtain ⟨μ, hμ⟩ := P.exists_orbitMeasure ho
    exact ⟨_, Or.inl ⟨ho, μ, hμ, rfl⟩⟩
  · have ht' := ht
    obtain ⟨hm1, h0⟩ := ht'
    subst hm1
    obtain rfl : g = 1 := genus_one P.admissible h0
    obtain ⟨ν, ⟨h1, h2⟩, -⟩ := existsUnique_torus P.𝔐
    exact ⟨ν, Or.inr (Or.inl ⟨ht, h1, h2⟩)⟩
  · obtain ⟨P', hc⟩ := exists_covers F P hm
    obtain ⟨-, q, hq⟩ := lemma131 hc
    obtain ⟨μ', hμ'⟩ := P'.exists_orbitMeasure (isOrdinary_up P.admissible.1 hm)
    exact ⟨_, Or.inr (Or.inr ⟨hm, P', q, μ', hq, hμ', rfl⟩)⟩

namespace IsMuX

variable {P : StratumPt g κ} {ν ν' : Measure P.𝔐.Stratum}

lemma isProbabilityMeasure (h : IsMuX P ν) : IsProbabilityMeasure ν := by
  rcases h with ⟨-, μ, hμ, rfl⟩ | ⟨-, h, -⟩ | ⟨-, P', q, μ', hq, hμ', rfl⟩
  · exact (Measure.isProbabilityMeasure_map_iff P.𝔐.measurable_proj.aemeasurable).2
      hμ.affine.isProbabilityMeasure
  · exact h
  · exact isProbabilityMeasure_muX hq hμ'

/-- the torus case is separate from the two others -/
lemma not_torus_of (h : IsOrdinary g κ ∨ 2 ≤ m) (hm : 1 ≤ m) : ¬ IsTorusOne κ := by
  rintro ⟨h1, h2⟩
  rcases h with h | h
  · have := h.2 ⟨0, hm⟩
    rw [h2] at this; omega
  · omega

/-- **`μ_X` is the limit of the circle averages of `X`** (tex 283), if `X` is not a torus with one
marked point -/
theorem circle (h : IsMuX P ν) (ht : ¬ IsTorusOne κ)
    (φ : P.𝔐.Stratum →ᵇ ℝ) : Tendsto (fun t : ℝ => (2 * Real.pi)⁻¹ *
      ∫ θ in (0 : ℝ)..2 * Real.pi, φ ((SL2.aSL t * SL2.rSL θ) • P.pt)) atTop
      (𝓝 (∫ z, φ z ∂ν)) := by
  rcases h with ⟨ho, μ, hμ, rfl⟩ | ⟨h, -⟩ | ⟨hm, P', q, μ', hq, hμ', rfl⟩
  · have h3 := P.circleLimit ho hμ (φ.compContinuous ⟨P.𝔐.proj, P.𝔐.continuous_proj⟩)
    rw [integral_map P.𝔐.measurable_proj.aemeasurable φ.continuous.measurable.aestronglyMeasurable]
    exact h3
  · exact absurd h ht
  · exact prop134_ii hq hμ' (P'.circleLimit (isOrdinary_up P.admissible.1 hm) hμ') φ

/-- **`μ_X` is unique**: "It does not depend on the cover" and "the first and the third agree when
both apply" (tex 281–286) -/
theorem unique (h : IsMuX P ν) (h' : IsMuX P ν') : ν = ν' := by
  have i1 := h.isProbabilityMeasure
  have i2 := h'.isProbabilityMeasure
  by_cases ht : IsTorusOne κ
  · have hn : ∀ {ν : Measure P.𝔐.Stratum}, IsMuX P ν →
        ∀ h : SL(2, ℝ), MeasurePreserving (h • ·) ν ν := fun {ν} h => by
      rcases h with ⟨ho, -⟩ | ⟨-, -, h⟩ | ⟨hm, -⟩
      · exact absurd ht (not_torus_of (Or.inl ho) P.admissible.2.1)
      · exact h
      · exact absurd ht (not_torus_of (g := g) (Or.inr hm) P.admissible.2.1)
    have a1 := hn h
    have a2 := hn h'
    obtain ⟨hm1, h0⟩ := ht
    subst hm1
    obtain rfl : g = 1 := genus_one P.admissible h0
    exact (existsUnique_torus P.𝔐).unique ⟨i1, a1⟩ ⟨i2, a2⟩
  · exact ext_stratum P.cover.toCoverGeom fun φ =>
      tendsto_nhds_unique (h.circle ht φ) (h'.circle ht φ)

/-- the image of the affine measure of an orbit closure has the orbit closure below as support -/
lemma support_map {μ : Measure (unitAreaLocus P.A)} (hμ : IsOrbitMeasure g κ P.x μ) :
    (μ.map P.𝔐.proj).support = closure (MulAction.orbit SL(2, ℝ) P.pt) := by
  have := hμ.affine.isProbabilityMeasure
  have hxs : ∀ h : SL(2, ℝ), h • P.x ∈ μ.support := fun h => by
    rw [hμ.support]; exact subset_closure ⟨h, rfl⟩
  refine subset_antisymm (Measure.support_subset_of_isClosed isClosed_closure ?_)
    (closure_minimal ?_ Measure.isClosed_support)
  · rw [mem_ae_map_iff P.𝔐.measurable_proj.aemeasurable isClosed_closure.measurableSet]
    refine mem_of_superset Measure.support_mem_ae fun y hy => ?_
    rw [hμ.support] at hy
    refine map_mem_closure P.𝔐.continuous_proj hy ?_
    rintro _ ⟨h, rfl⟩
    exact ⟨h, (P.𝔐.proj_smul h P.x).symm⟩
  · rintro _ ⟨h, rfl⟩
    rw [Measure.mem_support_iff_forall]
    intro V hV
    obtain ⟨W, hWV, hW, hxW⟩ := mem_nhds_iff.1 hV
    refine lt_of_lt_of_le ?_ (measure_mono hWV)
    rw [Measure.map_apply P.𝔐.measurable_proj hW.measurableSet]
    refine (Measure.mem_support_iff_forall _).1 (hxs h) _
      ((hW.preimage P.𝔐.continuous_proj).mem_nhds ?_)
    change P.𝔐.proj (h • P.x) ∈ W
    rw [P.𝔐.proj_smul]; exact hxW

/-- **`μ_X` is ergodic and `SL(2, ℝ)`-invariant, and its support is the closure of the orbit of `X`
in the stratum** (tex 267–270) -/
theorem ergodic (h : IsMuX P ν) : ErgodicSMul SL(2, ℝ) P.𝔐.Stratum ν ∧
    ν.support = closure (MulAction.orbit SL(2, ℝ) P.pt) := by
  have i1 := h.isProbabilityMeasure
  rcases h with ⟨-, μ, hμ, rfl⟩ | ⟨⟨hm1, h0⟩, -, h⟩ | ⟨-, P', q, μ', hq, hμ', rfl⟩
  · have := hμ.ergodic
    exact ⟨ergodicSMul_map P.𝔐.measurable_proj P.𝔐.proj_smul P.𝔐.measurable_const_smul_stratum,
      support_map hμ⟩
  · subst hm1
    obtain rfl : g = 1 := genus_one P.admissible h0
    refine ⟨ergodicSMul_of_transitive (measurable_act P.𝔐) (transitive_stratum P.𝔐) ν h, ?_⟩
    rw [support_of_transitive (continuous_act P.𝔐) (measurable_act P.𝔐)
      (transitive_stratum P.𝔐) ν h]
    refine (eq_univ_of_forall fun z => subset_closure ?_).symm
    exact transitive_stratum P.𝔐 P.pt z
  · exact prop134_i hq (isProperMap_quot' P.cover.toCoverGeom hq) hμ'

/-- **`μ_X` is affine in period coordinates** (tex 282–283, Proposition 13.4 (i)), for at least two
marked points -/
theorem locallyAffine (F : StrataFacts) (h : IsMuX P ν)
    (hm : 2 ≤ m) : LocallyAffine ν := by
  obtain ⟨P', hc⟩ := exists_covers F P hm
  obtain ⟨-, q, hq⟩ := lemma131 hc
  obtain ⟨μ', hμ'⟩ := P'.exists_orbitMeasure (isOrdinary_up P.admissible.1 hm)
  rw [h.unique (Or.inr (Or.inr ⟨hm, P', q, μ', hq, hμ', rfl⟩))]
  exact locallyAffine_muX hq (lemma132_i hq) (lemma132_ii P.cover.toCoverGeom hq) hμ'

/-- **Theorem 1.3 (cylinders on individual translation surfaces)** (tex 294–303), on the stratum:
`0 < c_cyl(μ_X) < ∞`, `N_X(L) ~ π c_cyl(μ_X) L²`, and `∫ N_Y(L) dμ_X(Y) = π c_cyl(μ_X) L²` for all
`L > 0` -/
theorem theorem_1_3 (h : IsMuX P ν) :
    CylAsymptotics ν (cylN P.𝔐) P.pt := by
  rcases h with ⟨ho, μ, hμ, rfl⟩ | ⟨⟨hm1, h0⟩, hp, h⟩ | ⟨hm, P', q, μ', hq, hμ', rfl⟩
  · exact theorem_1_3_zeros_stratum P.𝔐 ho.1 ho.2 P.cover.toCoverGeom P.x μ hμ.affine hμ.ergodic
      hμ.support (P.weakLimit ho hμ)
  · subst hm1
    obtain rfl : g = 1 := genus_one P.admissible h0
    exact (theorem_1_3_torus_stratum P.𝔐 h0 ν h P.pt).1
  · exact theorem_1_3_marked P.admissible.1 hm
      (fun s hs => P.cover.toCoverGeom.deckQuotient.isOpen_image hs) (periodsLinear P'.𝔐) hq
      (isProperMap_quot' P.cover.toCoverGeom hq) hμ'
      (P'.weakLimit (isOrdinary_up P.admissible.1 hm) hμ')

/-- the constant in the torus case: `c_cyl(μ_X) = 3/π²` (Lemma 14.2, tex 5465–5480) -/
theorem ccyl_torus (h : IsMuX P ν) (ht : IsTorusOne κ) :
    ccyl ν (cylN P.𝔐) = ENNReal.ofReal (3 / π ^ 2) := by
  rcases h with ⟨ho, -⟩ | ⟨-, hp, h⟩ | ⟨hm, -⟩
  · exact absurd ht (not_torus_of (Or.inl ho) P.admissible.2.1)
  · obtain ⟨hm1, h0⟩ := ht
    subst hm1
    obtain rfl : g = 1 := genus_one P.admissible h0
    exact (theorem_1_3_torus_stratum P.𝔐 h0 ν h P.pt).2
  · exact absurd ht (not_torus_of (g := g) (Or.inr hm) P.admissible.2.1)

end IsMuX

end Sat19
end RationalBilliards
