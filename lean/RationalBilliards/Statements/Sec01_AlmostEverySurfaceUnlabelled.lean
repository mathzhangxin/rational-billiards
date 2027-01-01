/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Statements.Sec01_AlmostEverySurface
import RationalBilliards.OrbitClosure.Exponents
import RationalBilliards.Sec01_Theorems.AffineWithoutLabels

/-!
# Almost every surface of a component of the stratum without names

Paper v14, tex 308–312: "For almost every surface of a connected component of a stratum, `μ_X` is
the Masur–Veech measure".  `Paper.almost_every_surface` says this for marked points with names;
`Paper.almost_every_surface_unlabelled` says it in the stratum `H₁(κ)` of the paper (`UStr`), whose
points are surfaces up to isomorphisms that may permute the marked points.  "Almost every" refers to
the image of the Masur–Veech probability measure in `UStr`; for almost every point the orbit is
dense, and the measure `μ_X`, without names, is that image.

No axiom of its own; the cited axioms are those of `almost_every_surface`.
-/

open MeasureTheory Set Filter Topology Dynamics Function
open scoped ENNReal MatrixGroups BoundedContinuousFunction
namespace RationalBilliards
namespace Paper
open Moduli Sec13 Sat19 Generic Sat20U Sat21 Sat22M Sat19Com CoverProper

variable {g m : ℕ} {κ : Fin m → ℕ}

lemma open_uproj (P : StratumPt g κ) : IsOpenMap (uproj P.𝔐) := by
  have H := P.cover.toCoverGeom
  intro U hU
  rw [← (isQuotientMap_uproj P.𝔐).isOpen_preimage, isOpen_iff_mem_nhds]
  rintro y ⟨x, hx, hxy⟩
  have hu : UEquiv P.𝔐 (y : P.X) (x : P.X) := ((uproj_eq_iff P.𝔐).1 hxy).symm
  have he := chart_mem_atlas (PeriodSpace (abelianPeriodDim g m)) (y : P.X)
  have hey := mem_chart_source (PeriodSpace (abelianPeriodDim g m)) (y : P.X)
  have he' := chart_mem_atlas (PeriodSpace (abelianPeriodDim g m)) (x : P.X)
  have hex := mem_chart_source (PeriodSpace (abelianPeriodDim g m)) (x : P.X)
  obtain ⟨𝒯, -, hgood, hnear⟩ := near_iso H he hey he' hex
  obtain ⟨B, hB, -⟩ := hnear.self_of_nhds hu
  obtain ⟨ht, -⟩ := (hgood B hB).tendsto hey hex
  obtain ⟨W, hW, hWU⟩ := isOpen_induced_iff.1 hU
  have h1 := ht.comp (continuous_subtypeVal.tendsto y)
  have hxW : (x : P.X) ∈ W := by have : x ∈ Subtype.val ⁻¹' W := hWU ▸ hx
                                 exact this
  filter_upwards [h1.eventually (hW.mem_nhds hxW),
    (continuous_subtypeVal.tendsto y).eventually (hgood B hB).2] with z a1 a2
  obtain ⟨σ, hz⟩ := a2
  refine ⟨⟨_, Partner.area hz z.2⟩, ?_, ((uproj_eq_iff P.𝔐).2 ⟨σ, hz⟩).symm⟩
  rw [← hWU]; exact a1

lemma ext_U (P : StratumPt g κ) {μ ν : Measure (UStr P.𝔐)} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (h : ∀ φ : UStr P.𝔐 →ᵇ ℝ, ∫ z, φ z ∂μ = ∫ z, φ z ∂ν) : μ = ν := by
  have H := P.cover.toCoverGeom
  have := t2Space_uStr H
  have := weaklyLocallyCompact_uStr H
  have : SecondCountableTopology (UStr P.𝔐) := (IsOpenQuotientMap.mk
    (isQuotientMap_uproj P.𝔐).surjective (continuous_uproj P.𝔐)
      (open_uproj P)).secondCountableTopology
  have : TopologicalSpace.MetrizableSpace (UStr P.𝔐) :=
    TopologicalSpace.metrizableSpace_of_t3_secondCountable _
  letI := TopologicalSpace.metrizableSpaceMetric (UStr P.𝔐)
  exact ext_of_forall_integral_eq_of_IsFiniteMeasure h

/-- **"For almost every surface of a component of a stratum `μ_X` is the Masur-Veech measure"**, in
the stratum of the paper, without names.  A measure `μ_X` (`IsMuX`) exists for every surface and is
unique (`Main.measure_muX`). -/
theorem almost_every_surface_unlabelled (P : StratumPt g κ)
    {ν : Measure (unitAreaLocus P.A)} (hν : IsMasurVeech g κ ν) :
    ∀ᵐ w ∂(ν.map (uproj P.𝔐)), closure (MulAction.orbit SL(2, ℝ) w) = univ ∧
      ∀ y : unitAreaLocus P.A, uproj P.𝔐 y = w → ∀ ρ : Measure P.𝔐.Stratum, IsMuX (P.at y) ρ →
        ρ.map (forget P.𝔐) = ν.map (uproj P.𝔐) := by
  have H := P.cover.toCoverGeom
  have hp := hν.1.isProbabilityMeasure
  obtain ⟨-, -, h⟩ := Paper.almost_every_surface P
  obtain ⟨-, -, h⟩ := h _ ⟨ν, hν, rfl⟩
  have hfc := continuous_forget P.𝔐
  have hmap : (ν.map P.𝔐.proj).map (forget P.𝔐) = ν.map (uproj P.𝔐) :=
    Measure.map_map hfc.measurable P.𝔐.measurable_proj
  refine ae_stratum H ?_
  filter_upwards [ae_of_ae_map P.𝔐.measurable_proj.aemeasurable h] with x hx
  have hμx : IsMuX (P.at x) (ν.map P.𝔐.proj) := (hx.2 x rfl _).2 rfl
  obtain ⟨b1, -, b3, b4⟩ := muX_forget (P.at x) hμx
  refine ⟨?_, fun y hy ρ hρ => ?_⟩
  · refine univ_subset_iff.1 fun w _ => ?_
    obtain ⟨z, rfl⟩ := (isQuotientMap_uproj P.𝔐).surjective w
    change forget P.𝔐 (P.𝔐.proj z) ∈ _
    refine map_mem_closure hfc (hx.1.ge (mem_univ (P.𝔐.proj z))) ?_
    rintro _ ⟨k, rfl⟩
    exact ⟨k, (forget_smul P.𝔐 k (P.𝔐.proj x)).symm⟩
  · obtain ⟨a1, -, -, a4⟩ := muX_forget (P.at y) hρ
    by_cases ht : IsTorusOne κ
    · obtain ⟨hm1, h0⟩ := ht
      subst hm1
      have h1 : P.𝔐.proj y = P.𝔐.proj x := by
        obtain ⟨σ, hσ⟩ := (uproj_eq_iff P.𝔐).1 hy
        rw [Subsingleton.elim σ 1] at hσ
        exact P.𝔐.proj_eq_proj_iff.2 (pIso_one.1 hσ)
      rw [(hx.2 y h1 ρ).1 hρ, hmap]
    · rw [← hmap]
      refine ext_U P (μ := ρ.map (forget P.𝔐)) (ν := (ν.map P.𝔐.proj).map (forget P.𝔐)) fun φ => ?_
      have c1 := a4 ht φ
      have c2 := b4 ht φ
      have e : uproj P.𝔐 (P.at y).x = uproj P.𝔐 (P.at x).x := hy
      change Tendsto (fun t : ℝ => (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..2 * Real.pi,
        φ ((SL2.aSL t * SL2.rSL θ) • uproj P.𝔐 y)) atTop _ at c1
      change Tendsto (fun t : ℝ => (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..2 * Real.pi,
        φ ((SL2.aSL t * SL2.rSL θ) • uproj P.𝔐 x)) atTop _ at c2
      rw [hy] at c1
      exact tendsto_nhds_unique c1 c2
end Paper
end RationalBilliards
