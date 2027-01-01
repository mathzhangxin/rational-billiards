/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec01_Theorems.FullSupport
import RationalBilliards.Sec13_MarkedPoints.CoversNearby
import RationalBilliards.Sec01_Theorems.SurfacesInStrata

/-!
# Almost every surface, for every stratum

Tex 308–312: "For almost every surface of a connected component of a stratum, `μ_X` is the
Masur–Veech measure of the component".  The strata of the paper may have regular marked points (tex
266–268).  `Sec01_Theorems/AlmostEverySurface.lean` has the statement for the strata whose marked
points are zeros; here it is proved for at least two marked points of any orders.

For at least two marked points `μ_X` is the image of an affine measure on a stratum of triple covers
(Definition 13.3).

* `exists_countable_covers`: countably many level covers upstairs contain triple covers of all
  surfaces of the component;
* **`countable_closures`**: the orbit closures in the component are countably many, because they are
  the images of the orbit closures upstairs, which are countably many ([EMM15, Proposition 2.16]);
* `exists_dense_marked`: so there is a dense orbit, by Baire's theorem and `support_eq_univ`;
* **`almost_every_muX_marked`**.

`Statements/Sec01_AlmostEverySurface.lean` states the sentence of the paper for every stratum.
-/

open MeasureTheory Set Filter Topology Dynamics Function
open scoped ENNReal MatrixGroups Manifold

namespace RationalBilliards
namespace Generic

open Moduli Sat19 Sat20 Sec13 Sat22M

variable {g m : ℕ} {κ : Fin m → ℕ} (P : StratumPt g κ)

/-! ### The orbit closures are countably many -/

/-- (D) the surfaces of the component with a triple cover in the set `N` of a level cover
upstairs -/
def below (P' : StratumPt (upGenus g m) (upOrder κ)) (N : Set (unitAreaLocus P'.A)) :
    Set P.𝔐.Stratum :=
  {v | ∃ z ∈ N, ∃ y, Covers P.𝔐 P'.𝔐 z y ∧ P.𝔐.proj y = v}

/-- countably many level covers upstairs contain triple covers of all surfaces of the component -/
theorem exists_countable_covers (hm : 2 ≤ m) :
    ∃ 𝒮 : Set (StratumPt (upGenus g m) (upOrder κ)), 𝒮.Countable ∧
      ∀ y : unitAreaLocus P.A, ∃ P' ∈ 𝒮, ∃ z, Covers P.𝔐 P'.𝔐 z y := by
  choose P' hP' using fun y : unitAreaLocus P.A => exists_covers strataFacts (P.at y) hm
  obtain ⟨T, hTc, hT⟩ := TopologicalSpace.countable_cover_nhds fun y =>
    exists_covers_near_unit (𝔐 := P.𝔐) (𝔐' := (P' y).𝔐) (hP' y)
  refine ⟨P' '' T, hTc.image _, fun y => ?_⟩
  obtain ⟨y₀, hy₀, hy⟩ := mem_iUnion₂.1 (hT.symm.subset (mem_univ y))
  exact ⟨_, mem_image_of_mem _ hy₀, hy⟩

/-- the quotient map from the orbit closure of a triple cover (Lemma 13.1) -/
lemma exists_quot {P' : StratumPt (upGenus g m) (upOrder κ)} {z : unitAreaLocus P'.A}
    {y : unitAreaLocus P.A} (h : Covers P.𝔐 P'.𝔐 z y) :
    ∃ q : OrbCl z → P.𝔐.Stratum, IsQuotMap P.𝔐 P'.𝔐 z y q :=
  (lemma131 h).2

/-- the orbit closure of a surface is the set of the surfaces below the orbit closure of a triple
cover (Lemma 13.2 (iii), tex 5171–5172) -/
lemma closure_eq_below {P' : StratumPt (upGenus g m) (upOrder κ)} {z : unitAreaLocus P'.A}
    {y : unitAreaLocus P.A} (h : Covers P.𝔐 P'.𝔐 z y) :
    closure (MulAction.orbit SL(2, ℝ) (P.𝔐.proj y)) =
      below P P' (P'.𝔐.saturate (closure (MulAction.orbit SL(2, ℝ) z))) := by
  obtain ⟨q, hq⟩ := exists_quot P h
  rw [← lemma132_iii hq (isProperMap_quot' P.cover.toCoverGeom hq)]
  ext v
  constructor
  · rintro ⟨z', rfl⟩
    obtain ⟨y', hy', e⟩ := hq.quot z'
    exact ⟨z'.1, P'.𝔐.subset_saturate _ z'.2, y', hy', e.symm⟩
  · rintro ⟨z', ⟨z₁, hz₁, hzz⟩, y', ⟨π, τ, hc⟩, rfl⟩
    refine ⟨⟨z₁, hz₁⟩, ?_⟩
    obtain ⟨y₁, hy₁, e⟩ := hq.quot ⟨z₁, hz₁⟩
    rw [e]
    have h1 : CovX P.𝔐 P'.𝔐 (z₁ : P'.X) (y' : P.X) :=
      hc.congr hzz.symm (TranslationStructure.IsMarkedDiffeoEquiv.refl _)
    exact P.𝔐.proj_eq_proj_iff.2 (CovX.equiv hy₁ h1)

/-- **the orbit closures in a component of a stratum with at least two marked points are countably
many** ([EMM15, Proposition 2.16] upstairs) -/
theorem countable_closures (hm : 2 ≤ m) :
    {D : Set P.𝔐.Stratum | ∃ v, D = closure (MulAction.orbit SL(2, ℝ) v)}.Countable := by
  obtain ⟨𝒮, hc, h𝒮⟩ := exists_countable_covers P hm
  have ho := isOrdinary_up (κ := κ) P.admissible.1 hm
  refine (hc.biUnion fun P' _ =>
    (countable_saturate P'.𝔐 ho.1 ho.2 P'.cover).image (below P P')).mono ?_
  rintro _ ⟨v, rfl⟩
  obtain ⟨y, rfl⟩ := P.𝔐.isQuotientMap_proj.surjective v
  obtain ⟨P', hP', z, hz⟩ := h𝒮 y
  exact mem_iUnion₂.2 ⟨P', hP', _, ⟨z, rfl⟩, (closure_eq_below P hz).symm⟩

/-! ### Dense orbits -/

/-- `μ_X` is affine near every point, with one dimension and through every point of the level
cover -/
theorem muX_affineNearAt (hm : 2 ≤ m) {ρ : Measure P.𝔐.Stratum} (h : IsMuX P ρ) :
    ∃ d, 1 ≤ d ∧ ∀ y, AffineNearAt g m d P.𝔐.proj ρ y := by
  obtain ⟨P', hc⟩ := exists_covers strataFacts P hm
  obtain ⟨-, q, hq⟩ := lemma131 hc
  obtain ⟨μ', hμ'⟩ := P'.exists_orbitMeasure (isOrdinary_up P.admissible.1 hm)
  rw [h.unique (Or.inr (Or.inr ⟨hm, P', q, μ', hq, hμ', rfl⟩))]
  have h2 := lemma132_ii P.cover.toCoverGeom hq
  refine affineNearAt_map (κ := κ) h2.proper h2.finite_fibres
    (fun y' y hy e' he' hye' e he hye => ?_)
    P.𝔐.continuous_proj hμ'
  obtain ⟨J, T, ℓ, -, a1, -, a2, a3, a4⟩ := lemma132_i hq y' y hy e' he' hye' e he hye
  exact ⟨J, T, ℓ, a1, a2, a3, a4⟩

lemma muX_support {y : unitAreaLocus P.A} {ρ : Measure P.𝔐.Stratum} (h : IsMuX (P.at y) ρ) :
    ρ.support = closure (MulAction.orbit SL(2, ℝ) (P.𝔐.proj y)) := h.ergodic.2

/-- **there is a dense orbit** -/
theorem exists_dense_marked (hm : 2 ≤ m) :
    ∃ y : unitAreaLocus P.A, closure (MulAction.orbit SL(2, ℝ) (P.𝔐.proj y)) = univ := by
  have hQ := P.str.periodManifold.isQuadraticConeScaling
  have : LocallyCompactSpace (unitAreaLocus P.A) :=
    (isClosed_unitAreaLocus P.A).isClosedEmbedding_subtypeVal.locallyCompactSpace
  have := P.str.connected_unitArea
  have := (countable_closures P hm).to_subtype
  obtain ⟨⟨D, v, hD⟩, hint⟩ := nonempty_interior_of_iUnion_of_closed
    (f := fun D : {D : Set P.𝔐.Stratum | ∃ v, D = closure (MulAction.orbit SL(2, ℝ) v)} =>
      P.𝔐.proj ⁻¹' D.1)
    (fun D => by
      obtain ⟨D, v, rfl⟩ := D
      exact isClosed_closure.preimage P.𝔐.continuous_proj)
    (eq_univ_of_forall fun z => mem_iUnion.2 ⟨⟨_, P.𝔐.proj z, rfl⟩,
      subset_closure (MulAction.mem_orbit_self _)⟩)
  obtain ⟨y, rfl⟩ := P.𝔐.isQuotientMap_proj.surjective v
  obtain ⟨ρ, hρ⟩ := exists_isMuX strataFacts (P.at y)
  obtain ⟨d, hd, haff⟩ := muX_affineNearAt (P.at y) hm hρ
  have hs := muX_support P hρ
  refine ⟨y, ?_⟩
  rw [← hs]
  refine support_eq_univ P.cover hd isOpen_interior hint (fun x hx => ?_) haff
  rw [hs, ← hD]
  exact interior_subset (s := P.𝔐.proj ⁻¹' D) hx

/-- if the orbit of `X` is dense, `μ_X` is the Masur–Veech measure -/
theorem muX_eq_of_dense (hm : 2 ≤ m) {ν : Measure (unitAreaLocus P.A)} (hν : IsMasurVeech g κ ν)
    {y : unitAreaLocus P.A} (hy : closure (MulAction.orbit SL(2, ℝ) (P.𝔐.proj y)) = univ)
    {ρ : Measure P.𝔐.Stratum} (hρ : IsMuX (P.at y) ρ) : ν.map P.𝔐.proj = ρ := by
  obtain ⟨d, hd, haff⟩ := muX_affineNearAt (P.at y) hm hρ
  have hac := masurVeech_ac P.cover hν hd ((muX_support P hρ).trans hy) haff
  have := hν.1.isProbabilityMeasure
  have : IsProbabilityMeasure (ν.map P.𝔐.proj) :=
    (Measure.isProbabilityMeasure_map_iff P.𝔐.measurable_proj.aemeasurable).2 inferInstance
  have : IsProbabilityMeasure ρ := hρ.isProbabilityMeasure
  have : ErgodicSMul SL(2, ℝ) P.𝔐.Stratum ρ := hρ.ergodic.1
  have : MeasurableConstSMul SL(2, ℝ) P.𝔐.Stratum := ⟨P.𝔐.measurable_const_smul_stratum⟩
  refine eq_of_absolutelyContinuous_of_ergodicSMul (G := SL(2, ℝ)) (fun h => ?_) hac
  have h1 : Measurable fun z : P.𝔐.Stratum => h • z := P.𝔐.measurable_const_smul_stratum h
  rw [Measure.map_map h1 P.𝔐.measurable_proj]
  have h2 : (fun z : P.𝔐.Stratum => h • z) ∘ P.𝔐.proj = P.𝔐.proj ∘ fun x => h • x :=
    funext fun x => (P.𝔐.proj_smul h x).symm
  rw [h2, ← Measure.map_map P.𝔐.measurable_proj (measurable_const_smul h),
    Thm18.hinvR_of_affine (g := g) (κ := κ) ν hν.1 h]

/-- the support of the Masur–Veech measure is the whole component -/
lemma support_masurVeech {ν : Measure (unitAreaLocus P.A)} (hν : IsMasurVeech g κ ν) :
    (ν.map P.𝔐.proj).support = univ := by
  refine eq_univ_of_forall fun z => ?_
  obtain ⟨x, rfl⟩ := P.𝔐.isQuotientMap_proj.surjective z
  rw [Measure.mem_support_iff_forall]
  intro V hV
  obtain ⟨W, hWV, hW, hxW⟩ := mem_nhds_iff.1 hV
  refine lt_of_lt_of_le ?_ (measure_mono hWV)
  rw [Measure.map_apply P.𝔐.measurable_proj hW.measurableSet]
  exact (Measure.mem_support_iff_forall _).1 (hν.2.ge (mem_univ x)) _
    ((hW.preimage P.𝔐.continuous_proj).mem_nhds hxW)

/-- **Almost every surface, at least two marked points** (tex 308–312): the Masur–Veech measure of
the component is ergodic, and for almost every surface `X` the orbit is dense and `μ_X` is the
Masur–Veech measure -/
theorem almost_every_muX_marked (hm : 2 ≤ m) {ν : Measure (unitAreaLocus P.A)}
    (hν : IsMasurVeech g κ ν) : ErgodicSMul SL(2, ℝ) P.𝔐.Stratum (ν.map P.𝔐.proj) ∧
      ∀ᵐ z ∂(ν.map P.𝔐.proj), closure (MulAction.orbit SL(2, ℝ) z) = univ ∧
        ∀ y : unitAreaLocus P.A, P.𝔐.proj y = z →
          ∀ ν' : Measure P.𝔐.Stratum, IsMuX (P.at y) ν' ↔ ν' = ν.map P.𝔐.proj := by
  obtain ⟨y₀, hy₀⟩ := exists_dense_marked P hm
  obtain ⟨ρ, hρ⟩ := exists_isMuX strataFacts (P.at y₀)
  have he : ErgodicSMul SL(2, ℝ) P.𝔐.Stratum (ν.map P.𝔐.proj) := by
    rw [muX_eq_of_dense P hm hν hy₀ hρ]; exact hρ.ergodic.1
  refine ⟨he, ?_⟩
  have := hν.1.isProbabilityMeasure
  have : IsProbabilityMeasure (ν.map P.𝔐.proj) :=
    (Measure.isProbabilityMeasure_map_iff P.𝔐.measurable_proj.aemeasurable).2 inferInstance
  have hnull : ν.map P.𝔐.proj (⋃ D ∈ {D : Set P.𝔐.Stratum |
      ∃ v, D = closure (MulAction.orbit SL(2, ℝ) v)} \ {univ}, D) = 0 := by
    refine (measure_biUnion_null_iff ((countable_closures P hm).mono sdiff_subset)).2 ?_
    rintro _ ⟨⟨v, rfl⟩, hD⟩
    set D := closure (MulAction.orbit SL(2, ℝ) v) with hDd
    have hcl : IsClosed D := isClosed_closure
    have hinv : ∀ (h : SL(2, ℝ)), ∀ z ∈ D, h • z ∈ D := fun h z hz => by
      refine map_mem_closure (P.𝔐.continuous_const_smul_stratum h) hz ?_
      rintro _ ⟨k, rfl⟩
      exact ⟨h * k, mul_smul h k v⟩
    have h3 : ∀ h : SL(2, ℝ), (h • ·) ⁻¹' D = D := fun h => by
      ext x
      refine ⟨fun hx => ?_, hinv h x⟩
      have := hinv h⁻¹ _ (show h • x ∈ D from hx)
      rwa [inv_smul_smul] at this
    have h4 := he.aeconst_of_forall_preimage_smul_ae_eq hcl.measurableSet fun h => by rw [h3 h]
    rcases eventuallyEmptyOrUniv_iff.1 h4 with h5 | h5
    · refine absurd (univ_subset_iff.1 ?_) hD
      rw [← support_masurVeech P hν]
      exact Measure.support_subset_of_isClosed hcl h5
    · exact measure_eq_zero_iff_ae_notMem.2 h5
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 hnull] with z hz
  have hd : closure (MulAction.orbit SL(2, ℝ) z) = univ := by
    by_contra h
    exact hz (mem_iUnion₂.2 ⟨_, ⟨⟨z, rfl⟩, h⟩, subset_closure (MulAction.mem_orbit_self z)⟩)
  refine ⟨hd, ?_⟩
  rintro y rfl ν'
  refine ⟨fun h => (muX_eq_of_dense P hm hν hd h).symm, fun h => ?_⟩
  obtain ⟨ρ', hρ'⟩ := exists_isMuX strataFacts (P.at y)
  rw [h, muX_eq_of_dense P hm hν hd hρ']
  exact hρ'

end Generic
end RationalBilliards
