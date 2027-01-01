/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.OrbitClosure.Space

/-!
# The affine measure on `M`

Paper v14, tex 225–227: the orbit closure "carries a unique ergodic `SL(2, ℝ)`-invariant affine
probability measure `μ` of full support", a measure on the source `M` of the immersion.  Here `μ` is
the affine measure of the orbit closure in the level cover and `M = OrbitSrc 𝔐 z₀`.  The measure on
`M` is the one whose image in the stratum is the image `μ.map uproj` of `μ`:

* **`exists_meas`**, **`meas_unique`**: there is exactly one, because the immersion is injective
  over almost every point (`multiple_null`, `ae_injective`);
* `smulInvariant_meas`, `ergodic_meas`, `support_meas`: it is invariant, ergodic, of full support.

These statements use the period rows of the marked cover and no Hodge theory (`DevCover`).

* `source`: `M` lies between `M̃/Γ` and the stratum, for a marked cover with Hodge data, so the
  theorems of `Sec01_Theorems/SourceOfImmersion.lean` hold; `map_imm_meas`: the measure of that file
  on `M` is the measure `ν` above.

No `sorry`, no axiom of its own.
-/

open Set Filter Topology Metric MeasureTheory Dynamics
open scoped ENNReal MatrixGroups Matrix Dynamics

namespace RationalBilliards
namespace Sat22M

open Sec13 Moduli Sat19Com Sat20U Sat21 Thm18 CoverProper

set_option linter.unusedSectionVars false

variable {g m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X] [MulAction SL(2, ℝ) X]
  [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ} [hS : IsAbelianStratum g κ A]
  {𝔐 : SurfaceModel g κ A} {μ : Measure (unitAreaLocus A)} {z₀ : UStr 𝔐}

section Measure

variable {G : DevCover (g := g) (κ := κ) μ} (H : 𝔐.CoverGeom) (hG : Setup 𝔐 G z₀)
  {ν : Measure (OrbitSrc 𝔐 z₀)}

include H hG in
/-- the points of the stratum with several branches are null -/
lemma multiple_null (hμ : IsAffineInvariantMeasure (abelianPeriodDim g m) A μ)
    (hν : ν.map OrbitSrc.imm = μ.map (uproj 𝔐)) :
    ν (multiple 𝔐 z₀) = 0 ∧ (μ.map (uproj 𝔐)) (OrbitSrc.imm '' multiple 𝔐 z₀) = 0 := by
  have := t2Space_uStr H
  have hc := continuous_imm H hG
  have hm : MeasurableSet (OrbitSrc.imm '' multiple 𝔐 z₀) :=
    measurableSet_of_sigmaCompact ((isSigmaCompact_multiple H hG).image hc)
  have h3 : (μ.map (uproj 𝔐)) (OrbitSrc.imm '' multiple 𝔐 z₀) = 0 := by
    rw [Measure.map_apply (continuous_uproj 𝔐).measurable hm]
    refine measure_eq_zero_iff_ae_notMem.2 ?_
    filter_upwards [ae_germ (𝔐 := 𝔐) hμ H hG.prop, Measure.support_mem_ae (μ := μ)] with x hx hxs
    rintro ⟨n₁, ⟨n₂, h1, h2⟩, h4⟩
    obtain ⟨p, hp⟩ := G.pr_surj x hxs
    obtain ⟨q₁, rfl⟩ := surjective_toM H hG n₁
    obtain ⟨q₂, rfl⟩ := surjective_toM H hG n₂
    have a0 : F 𝔐 G p = uproj 𝔐 x := congrArg (uproj 𝔐) hp
    have a1 : F 𝔐 G q₁ = F 𝔐 G p := h4.trans a0.symm
    have a2 : F 𝔐 G q₂ = F 𝔐 G p := Eq.trans h1 a1
    exact h2 ((toM_eq_iff H hG).2 ((hx p q₂ hp a2).symm.trans (hx p q₁ hp a1)))
  refine ⟨measure_mono_null (subset_preimage_image OrbitSrc.imm _) ?_, h3⟩
  rw [← Measure.map_apply hc.measurable hm, hν, h3]

include H hG in
/-- **the immersion is injective over almost every point** (tex 1004–1011) -/
theorem ae_injective (hμ : IsAffineInvariantMeasure (abelianPeriodDim g m) A μ)
    (hν : ν.map OrbitSrc.imm = μ.map (uproj 𝔐)) :
    ∀ᵐ n ∂ν, ∀ n' : OrbitSrc 𝔐 z₀, n'.imm = n.imm → n' = n := by
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 (multiple_null H hG hμ hν).1] with n hn n' hn'
  by_contra hne
  exact hn ⟨n', hn', hne⟩

include H hG in
/-- a Borel choice of points of `M` over the orbit closure -/
lemma exists_section [IsProbabilityMeasure μ] : ∃ s : UStr 𝔐 → OrbitSrc 𝔐 z₀, Measurable s ∧
    ∀ᵐ z ∂(μ.map (uproj 𝔐)), (s z).imm = z := by
  have := t2Space H hG
  have := locallyCompact H hG
  have := secondCountable H hG
  have := t2Space_uStr H
  have hne : Nonempty (OrbitSrc 𝔐 z₀) := by
    obtain ⟨x, hx⟩ := Measure.nonempty_support (IsProbabilityMeasure.ne_zero μ)
    obtain ⟨p, -⟩ := G.pr_surj x hx
    exact ⟨toM H hG p⟩
  obtain ⟨s, hs, hsi⟩ := exists_borel_section (isProperMap_imm H hG)
  have hae : ∀ᵐ z ∂(μ.map (uproj 𝔐)), z ∈ range (OrbitSrc.imm : OrbitSrc 𝔐 z₀ → UStr 𝔐) := by
    refine (ae_map_iff (continuous_uproj 𝔐).measurable.aemeasurable
      (by rw [range_imm H hG]; exact isClosed_closure.measurableSet)).2 ?_
    filter_upwards [Measure.support_mem_ae (μ := μ)] with x hx
    obtain ⟨p, rfl⟩ := G.pr_surj x hx
    exact ⟨toM H hG p, rfl⟩
  exact ⟨s, hs, hae.mono fun z hz => hsi z hz⟩

include H hG in
/-- **there is a measure on `M` whose image in the stratum is the affine measure** (tex 225–227,
751–752) -/
theorem exists_meas [IsProbabilityMeasure μ] :
    ∃ ν : Measure (OrbitSrc 𝔐 z₀), ν.map OrbitSrc.imm = μ.map (uproj 𝔐) := by
  obtain ⟨s, hs, hsi⟩ := exists_section H hG
  refine ⟨(μ.map (uproj 𝔐)).map s, ?_⟩
  rw [Measure.map_map (continuous_imm H hG).measurable hs]
  exact (Measure.map_congr (g := id) hsi).trans Measure.map_id

include H hG in
/-- **the measure on `M` is determined by its image in the stratum** -/
theorem meas_unique (hμ : IsAffineInvariantMeasure (abelianPeriodDim g m) A μ)
    (hν : ν.map OrbitSrc.imm = μ.map (uproj 𝔐)) {ν' : Measure (OrbitSrc 𝔐 z₀)}
    (hν' : ν'.map OrbitSrc.imm = μ.map (uproj 𝔐)) : ν = ν' := by
  have hprob := hμ.isProbabilityMeasure
  have := t2Space_uStr H
  obtain ⟨s, hs, hsi⟩ := exists_section H hG
  have hB := (multiple_null H hG hμ hν).2
  have key : ∀ ρ : Measure (OrbitSrc 𝔐 z₀), ρ.map OrbitSrc.imm = μ.map (uproj 𝔐) →
      ρ = (μ.map (uproj 𝔐)).map s := fun ρ hρ => by
    refine Sat20.measure_lift_unique (continuous_imm H hG) hs hsi ?_ hρ
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 hB] with z hz n n' h1 h2
    by_contra h3
    exact hz ⟨n, ⟨n', h2.trans h1.symm, fun h => h3 h.symm⟩, h1⟩
  rw [key ν hν, key _ hν']

include H hG in
/-- it is a probability measure -/
theorem isProbabilityMeasure_meas [IsProbabilityMeasure μ]
    (hν : ν.map OrbitSrc.imm = μ.map (uproj 𝔐)) : IsProbabilityMeasure ν := by
  have h1 : IsProbabilityMeasure (μ.map (uproj 𝔐)) :=
    (Measure.isProbabilityMeasure_map_iff (continuous_uproj 𝔐).measurable.aemeasurable).2
      inferInstance
  rw [← hν] at h1
  exact (Measure.isProbabilityMeasure_map_iff (continuous_imm H hG).measurable.aemeasurable).1 h1

include H hG in
/-- the measure on `M` is invariant under `SL(2, ℝ)` -/
theorem smulInvariant_meas (hμ : IsAffineInvariantMeasure (abelianPeriodDim g m) A μ)
    (hν : ν.map OrbitSrc.imm = μ.map (uproj 𝔐))
    (herg : ErgodicSMul SL(2, ℝ) (unitAreaLocus A) μ) (h : SL(2, ℝ)) :
    ν.map (fun n => h • n) = ν := by
  have hc := (continuous_imm H hG).measurable
  have h1 : Measurable fun n : OrbitSrc 𝔐 z₀ => h • n := (continuous_const_smul h).measurable
  have h2 : Measurable fun z : UStr 𝔐 => h • z := (continuous_const_smul h).measurable
  refine meas_unique H hG hμ ?_ hν
  have h3 : OrbitSrc.imm ∘ (fun n : OrbitSrc 𝔐 z₀ => h • n) =
      (fun z => h • z) ∘ OrbitSrc.imm := rfl
  rw [Measure.map_map hc h1, h3, ← Measure.map_map h2 hc, hν,
    Measure.map_map h2 (continuous_uproj 𝔐).measurable]
  have h4 : (fun z : UStr 𝔐 => h • z) ∘ uproj 𝔐 = uproj 𝔐 ∘ fun x => h • x := rfl
  rw [h4, ← Measure.map_map (continuous_uproj 𝔐).measurable (measurable_const_smul h),
    (measurePreserving_smul h μ).map_eq]

include H hG in
/-- **the measure on `M` is ergodic** (tex 225–227) -/
theorem ergodic_meas (hμ : IsAffineInvariantMeasure (abelianPeriodDim g m) A μ)
    (hν : ν.map OrbitSrc.imm = μ.map (uproj 𝔐))
    (herg : ErgodicSMul SL(2, ℝ) (unitAreaLocus A) μ) :
    ErgodicSMul SL(2, ℝ) (OrbitSrc 𝔐 z₀) ν := by
  have := t2Space H hG
  have := locallyCompact H hG
  have := secondCountable H hG
  have := t2Space_uStr H
  have : PolishSpace (OrbitSrc 𝔐 z₀) := Labels.polishSpace_of_locallyCompact _
  have hc := continuous_imm H hG
  have hmN := measurableSet_multiple H hG
  have hU : ErgodicSMul SL(2, ℝ) (UStr 𝔐) (μ.map (uproj 𝔐)) :=
    ergodicSMul_map (continuous_uproj 𝔐).measurable (fun c x => uproj_smul 𝔐 c x)
      fun c => (continuous_const_smul c).measurable
  have hinv := smulInvariant_meas H hG hμ hν herg
  have hm1 : ∀ h : SL(2, ℝ), Measurable fun n : OrbitSrc 𝔐 z₀ => h • n := fun h =>
    (continuous_const_smul h).measurable
  have hsm : SMulInvariantMeasure SL(2, ℝ) (OrbitSrc 𝔐 z₀) ν :=
    ⟨fun h s hs => by rw [← Measure.map_apply (hm1 h) hs, hinv]⟩
  refine { hsm with aeconst_of_forall_preimage_smul_ae_eq := fun {s} hs hinvs => ?_ }
  have hN : ν (multiple 𝔐 z₀) = 0 := (multiple_null H hG hμ hν).1
  -- the image of `s` without the points with several branches
  set t : Set (UStr 𝔐) := OrbitSrc.imm '' (s \ multiple 𝔐 z₀) with ht
  have htm : MeasurableSet t := (hs.diff hmN).image_of_continuousOn_injOn hc.continuousOn (by
    rintro n hn n' hn' h
    by_contra h1
    exact hn'.2 ⟨n, h, h1⟩)
  have hts : (OrbitSrc.imm ⁻¹' t : Set (OrbitSrc 𝔐 z₀)) =ᵐ[ν] s := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 hN] with n hn
    refine ⟨?_, fun h => ⟨n, ⟨h, hn⟩, rfl⟩⟩
    rintro ⟨n', ⟨h1, h2⟩, h3⟩
    by_cases h4 : n' = n
    · exact h4 ▸ h1
    · exact absurd ⟨n', h3, h4⟩ hn
  have h1 : EventuallyEmptyOrUniv t (ae (μ.map (uproj 𝔐))) := by
    refine hU.aeconst_of_forall_preimage_smul_ae_eq htm fun h => ?_
    have h2 : MeasurableSet {z : UStr 𝔐 | (h • z ∈ t) ↔ z ∈ t} := by
      have h3 : MeasurableSet {z : UStr 𝔐 | h • z ∈ t} := (continuous_const_smul h).measurable htm
      exact h3.iff htm
    have h4 : ∀ᵐ n ∂ν, (h • (OrbitSrc.imm n) ∈ t) ↔ OrbitSrc.imm n ∈ t := by
      have h5 : ∀ᵐ n ∂ν, h • n ∈ (OrbitSrc.imm ⁻¹' t : Set (OrbitSrc 𝔐 z₀)) ↔ h • n ∈ s := by
        have h6 : ν.map (fun n => h • n) = ν := hinv h
        have h7 := hts
        rw [← h6] at h7
        exact ae_of_ae_map (hm1 h).aemeasurable h7
      filter_upwards [h5, hts, hinvs h] with n a1 a2 a3
      exact a1.trans (a3.trans a2.symm)
    rw [← hν]
    exact ((ae_map_iff hc.measurable.aemeasurable h2).2 h4).mono fun z hz => hz
  rw [← hν] at h1
  rcases eventuallyEmptyOrUniv_iff.1 h1 with h2 | h2
  · have h3 := ae_of_ae_map hc.measurable.aemeasurable h2
    refine eventuallyEmptyOrUniv_iff.2 (Or.inl ?_)
    filter_upwards [h3, hts] with n a1 a2 using a2.1 a1
  · have h3 := ae_of_ae_map hc.measurable.aemeasurable h2
    refine eventuallyEmptyOrUniv_iff.2 (Or.inr ?_)
    filter_upwards [h3, hts] with n a1 a2 using fun h => a1 (a2.2 h)

include H hG in
/-- **the measure on `M` has full support** (tex 225–227) -/
theorem support_meas (hν : ν.map OrbitSrc.imm = μ.map (uproj 𝔐)) : ν.support = univ := by
  have := secondCountable H hG
  have hc := continuous_imm H hG
  refine eq_univ_of_image H hG Measure.isClosed_support ?_
  rw [← hG.range_eq]
  have hcl : IsClosed (OrbitSrc.imm '' ν.support) :=
    (isProperMap_imm H hG).isClosedMap _ Measure.isClosed_support
  rintro _ ⟨p, rfl⟩
  by_contra h
  have h1 : uproj 𝔐 ⁻¹' (OrbitSrc.imm '' ν.support)ᶜ ∈ 𝓝 (G.pr p) :=
    (continuous_uproj 𝔐).continuousAt.preimage_mem_nhds (hcl.isOpen_compl.mem_nhds h)
  have h2 := (Measure.mem_support_iff_forall _).1 (G.pr_mem p) _ h1
  rw [← Measure.map_apply (continuous_uproj 𝔐).measurable hcl.isOpen_compl.measurableSet,
    ← hν, Measure.map_apply hc.measurable hcl.isOpen_compl.measurableSet] at h2
  refine h2.ne' (measure_mono_null ?_ (Measure.measure_compl_support (μ := ν)))
  intro n hn hns
  exact hn ⟨n, hns, rfl⟩

end Measure

section Source

variable {G : Cover (g := g) (κ := κ) μ} (H : 𝔐.CoverGeom) (hG : Setup 𝔐 (.ofCover G) z₀)

/-- (D) **`M` lies between `M̃/Γ` and the stratum** (tex 752–754) -/
noncomputable def source : Source 𝔐 G (OrbitSrc 𝔐 z₀) where
  π := Quotient.lift (toM H hG) fun p q hpq => by
    obtain ⟨γ, hγ⟩ := MulAction.orbitRel_apply.1 hpq
    have h1 : γ • q = p := hγ
    rw [← h1]; exact (toM_eq_iff H hG).2 (germ_deck 𝔐 (.ofCover G) γ q)
  continuous_π := (continuous_toM H hG).quotient_lift _
  π_smul h e := Quotient.inductionOn e fun p => toM_smul H hG h p
  j := OrbitSrc.imm
  continuous_j := continuous_imm H hG
  j_π _ := rfl

@[simp] lemma source_π (p : G.Mt) : (source H hG).π (Quotient.mk _ p) = toM H hG p := rfl

@[simp] lemma source_j : (source H hG).j = OrbitSrc.imm := rfl

lemma surjective_π : Function.Surjective (source H hG).π := fun n => by
  obtain ⟨p, rfl⟩ := surjective_toM H hG n
  exact ⟨Quotient.mk _ p, rfl⟩

/-- the image of the measure in the stratum -/
theorem map_imm_meas : (source H hG).meas.map OrbitSrc.imm = μ.map (uproj 𝔐) := by
  rw [Source.meas, Measure.map_map (continuous_imm H hG).measurable
    (source H hG).measurable_lift]
  refine Measure.map_congr ?_
  filter_upwards [Measure.support_mem_ae (μ := μ)] with x hx
  exact congrArg (uproj 𝔐) (G.pr_sec x hx)

end Source

end Sat22M
end RationalBilliards
