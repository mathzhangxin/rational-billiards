/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec13_MarkedPoints.AffineImageMeasure
import RationalBilliards.Sec01_Theorems.CylinderCountingUnlabelled
import RationalBilliards.OrbitClosure.Space

/-!
# `μ_X` is affine in period coordinates on the stratum of the paper

Paper v14, tex 282–283 ("it is affine in period coordinates"), 5222–5225.  The marked points of the
paper have orders and no names, so `μ_X` is a measure on `UStr 𝔐`: the image of `Sat19.IsMuX` under
`Sat21.forget` (`Sat21.muX_forget`).

* (D) `UAffineNear μ z`, `ULocallyAffine μ`: `Sec13.AffineNear` and `Sec13.LocallyAffine` for a
  measure on `UStr 𝔐`, in the period coordinates of the level cover;
* `linearLift_uproj`: a map to `UStr 𝔐` that has near every point one lift that is linear in period
  charts has a linear lift through every point of the level cover over the image;
* **`muX_affine`**: the image of `μ_X` on `UStr 𝔐` is locally affine, if `X` is not a torus with one
  marked point.
-/

open MeasureTheory Set Filter Topology Dynamics Function
open scoped ENNReal MatrixGroups

namespace RationalBilliards
namespace Sat21

open Moduli Sat20U Sat19 Sat22M Sec13 Sat19Com

section Lift

variable {g m : ℕ} {κ : Fin m → ℕ}
  {X : Type} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X] [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ} [hS : IsAbelianStratum g κ A]
  {𝔐 : SurfaceModel g κ A}

/-- (D) **`μ` is affine near the point `z` of the stratum of the paper** (tex 5222–5225): there is a
dimension `d ≥ 1` such that, for every point `y` of the level cover over `z` and every neighbourhood
`W` of `y`, near `z` the measure is the image of a finite measure on the level cover, carried by a
neighbourhood `U ⊆ W` of `y`, whose cone is in a period chart a finite sum of multiples of Lebesgue
measures on subspaces `V_j ⊗ ℂ` of dimension `d`, restricted to the image of `U`
(`Sec13.AffineNearOf`, with `uproj 𝔐` for `𝔐.proj`) -/
def UAffineNear (μ : Measure (UStr 𝔐)) (z : UStr 𝔐) : Prop := AffineNearOf g m (uproj 𝔐) μ z

/-- (D) **`μ` is affine in period coordinates** (tex 282–283, 5222–5225): it is affine near every
point of its support -/
def ULocallyAffine (μ : Measure (UStr 𝔐)) : Prop := ∀ z ∈ μ.support, UAffineNear μ z

variable {g' m' : ℕ} {κ' : Fin m' → ℕ}
  {X' : Type} [TopologicalSpace X'] [T2Space X'] [LocallyCompactSpace X']
  [SecondCountableTopology X'] [MeasurableSpace X'] [BorelSpace X']
  [ChartedSpace (PeriodSpace (abelianPeriodDim g' m')) X']
  [MulAction SL(2, ℝ) X'] [MulAction {r : ℝ // 0 < r} X'] {A' : X' → ℝ}
  [hS' : IsAbelianStratum g' κ' A'] {x' : unitAreaLocus A'}

/-- **one linear lift near `y'` gives one through each point over `q y'`**: two points of the level
cover with the same surface are identified by a linear bijection of the period charts
(`Sat22M.near_iso`) -/
theorem linearLift_uproj (G : 𝔐.CoverGeom) {q : OrbCl x' → UStr 𝔐}
    (h : ∀ y' : OrbCl x', ∀ e' ∈ atlas (PeriodSpace (abelianPeriodDim g' m')) X',
      ((y' : unitAreaLocus A') : X') ∈ e'.source →
      ∃ (y : unitAreaLocus A), ∃ e ∈ atlas (PeriodSpace (abelianPeriodDim g m)) X,
      (y : X) ∈ e.source ∧
      ∃ (J : Submodule ℝ (Fin (abelianPeriodDim g' m') → ℝ))
      (T : (Fin (abelianPeriodDim g' m') → ℝ) →ₗ[ℝ] (Fin (abelianPeriodDim g m) → ℝ))
      (ℓ : OrbCl x' → unitAreaLocus A),
      InjOn T J ∧ ContinuousAt ℓ y' ∧ ℓ y' = y ∧
      ∀ᶠ z in 𝓝 y', uproj 𝔐 (ℓ z) = q z ∧
        e' ((z : unitAreaLocus A') : X') ∈ complexifiedSubspace J ∧
        e (ℓ z : X) = (T (e' ((z : unitAreaLocus A') : X')).1,
          T (e' ((z : unitAreaLocus A') : X')).2)) :
    LinearLift g m g' m' (uproj 𝔐) q := by
  classical
  intro y' y hy e' he' hye' e he hye
  obtain ⟨y₁, e₁, he₁, hye₁, J, T, ℓ, hTJ, hℓc, hℓy, hℓ⟩ := h y' e' he' hye'
  have hu : UEquiv 𝔐 (y₁ : X) (y : X) := by
    rw [← uproj_eq_iff, hy, ← hℓy]; exact hℓ.self_of_nhds.1
  obtain ⟨𝒯, -, hgood, hnear⟩ := near_iso G he₁ hye₁ he hye
  obtain ⟨B, hB, -⟩ := hnear.self_of_nhds hu
  have hg := hgood B hB
  obtain ⟨ht1, ht2⟩ := hg.tendsto hye₁ hye
  have hℓt : Tendsto (fun z => (ℓ z : X)) (𝓝 y') (𝓝 (y₁ : X)) := by
    have h1 : Tendsto ℓ (𝓝 y') (𝓝 y₁) := by have := hℓc.tendsto; rwa [hℓy] at this
    exact (continuous_subtypeVal.tendsto y₁).comp h1
  set f : OrbCl x' → X := fun z => e.symm (pm B (e₁ (ℓ z : X))) with hf
  have hft : Tendsto f (𝓝 y') (𝓝 (y : X)) := ht1.comp hℓt
  have hfy : f y' = y := by rw [hf]; simp only; rw [hℓy, ← hg.1, e.left_inv hye]
  have hfu : ∀ᶠ z in 𝓝 y', UEquiv 𝔐 (ℓ z : X) (f z) := hℓt.eventually hg.2
  have hfA : ∀ᶠ z in 𝓝 y', A (f z) = 1 := hfu.mono fun z ⟨_, hz⟩ =>
    Partner.area hz (ℓ z).2
  set ℓ₁ : OrbCl x' → unitAreaLocus A := fun z => if hz : A (f z) = 1 then ⟨f z, hz⟩ else y with hℓ₁
  have hv : ∀ z, A (f z) = 1 → (ℓ₁ z : X) = f z := fun z hz => by
    rw [hℓ₁]; simp only [dite_eq_left hz]
  have hy1 : ℓ₁ y' = y := Subtype.ext (by rw [hv y' hfA.self_of_nhds, hfy])
  refine ⟨J, B.toLinearMap ∘ₗ T, ℓ₁, fun a ha b hb hab => hTJ ha hb (B.injective hab), ?_, hy1, ?_⟩
  · refine IsInducing.subtypeVal.continuousAt_iff.2 ?_
    have h1 : ContinuousAt f y' := by rw [ContinuousAt, hfy]; exact hft
    exact h1.congr (hfA.mono fun z hz => (hv z hz).symm)
  · filter_upwards [hℓ, hfu, hfA, hℓt.eventually ht2] with z a1 a2 a3 a4
    refine ⟨?_, a1.2.1, ?_⟩
    · rw [← a1.1]
      exact ((uproj_eq_iff 𝔐).2 (by rw [hv z a3]; exact a2)).symm
    · rw [hv z a3]
      change e (e.symm _) = _
      rw [e.right_inv a4, a1.2.2]
      rfl

end Lift

section Mu

variable {g m : ℕ} {κ : Fin m → ℕ}

/-- **`μ_X` is affine in period coordinates, on the stratum of the paper** (tex 282–283,
5222–5225): the image of `μ_X` under forgetting the names of the marked points is locally affine -/
theorem muX_affine (P : StratumPt g κ) {ν : Measure P.𝔐.Stratum} (hν : IsMuX P ν)
    (ht : ¬ IsTorusOne κ) : ULocallyAffine (ν.map (forget P.𝔐)) := by
  have H := P.cover.toCoverGeom
  have hfm := (continuous_forget P.𝔐).measurable
  have hff : ∀ z, (forget P.𝔐 ⁻¹' {z}).Finite := fun z => by
    refine ((finite_uproj H z).image P.𝔐.proj).subset fun w hw => ?_
    obtain ⟨x, rfl⟩ := P.𝔐.isQuotientMap_proj.surjective w
    exact ⟨x, hw, rfl⟩
  have hfp : IsProperMap (forget P.𝔐) :=
    isProperMap_of_comp_of_surj P.𝔐.continuous_proj (continuous_forget P.𝔐)
      (isProperMap_uproj H) P.𝔐.isQuotientMap_proj.surjective
  intro z _
  rcases cases_complete P.admissible with ho | h1 | hm
  · obtain ⟨μ, hμ⟩ := P.exists_orbitMeasure ho
    rw [hν.unique (Or.inl ⟨ho, μ, hμ, rfl⟩), Measure.map_map hfm P.𝔐.measurable_proj]
    set q : OrbCl P.x → UStr P.𝔐 := uproj P.𝔐 ∘ Subtype.val with hq
    have hqc : IsProperMap q :=
      (isProperMap_uproj H).comp (isClosed_closure.isClosedEmbedding_subtypeVal).isProperMap
    have hqf : ∀ z, (q ⁻¹' {z}).Finite := fun z =>
      by
      rw [hq, preimage_comp]
      exact (finite_uproj H z).preimage Subtype.val_injective.injOn
    have h2 : μ.map (forget P.𝔐 ∘ P.𝔐.proj) = (onOrbCl P.x μ).map q := by
      rw [hq, ← Measure.map_map (continuous_uproj P.𝔐).measurable measurable_subtypeVal,
        onOrbCl_map (compl_null hμ.support)]
      rfl
    rw [h2]
    refine affineNearOf_map (κ := κ) hqc hqf (linearLift_uproj H fun y' e' he' hye' => ?_)
      (continuous_uproj P.𝔐) (isQuotientMap_uproj P.𝔐).surjective hμ z
    exact ⟨y', e', he', hye', ⊤, LinearMap.id, Subtype.val, injOn_id _,
      continuous_subtypeVal.continuousAt, rfl, Eventually.of_forall fun w =>
        ⟨rfl, ⟨trivial, trivial⟩, rfl⟩⟩
  · exact absurd h1 ht
  · obtain ⟨P', hc⟩ := exists_covers strataFacts P hm
    obtain ⟨-, q, hq⟩ := lemma131 hc
    obtain ⟨μ', hμ'⟩ := P'.exists_orbitMeasure (isOrdinary_up P.admissible.1 hm)
    rw [hν.unique (Or.inr (Or.inr ⟨hm, P', q, μ', hq, hμ', rfl⟩))]
    have h2 := lemma132_ii H hq
    have h3 : (muX q μ').map (forget P.𝔐) = (onOrbCl P'.x μ').map (forget P.𝔐 ∘ q) :=
      Measure.map_map hfm hq.continuous.measurable
    rw [h3]
    refine affineNearOf_map (κ := κ) (hfp.comp h2.proper) (fun z => ?_)
      (linearLift_uproj H fun y' e' he' hye' => ?_)
      (continuous_uproj P.𝔐) (isQuotientMap_uproj P.𝔐).surjective hμ' z
    · rw [preimage_comp]
      exact (hff z).preimage' fun b _ => h2.finite_fibres b
    · obtain ⟨y, hy⟩ := P.𝔐.isQuotientMap_proj.surjective (q y')
      obtain ⟨J, T, ℓ, -, a1, -, a2, a3, a4⟩ := lemma132_i hq y' y hy e' he' hye' _
        (chart_mem_atlas (PeriodSpace (abelianPeriodDim g m)) (y : P.X)) (mem_chart_source _ _)
      exact ⟨y, _, chart_mem_atlas _ _, mem_chart_source _ _, J, T, ℓ, a1, a2, a3,
        a4.mono fun w hw => ⟨congrArg (forget P.𝔐) hw.1, hw.2⟩⟩

end Mu

end Sat21
end RationalBilliards
