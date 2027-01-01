/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.MarkedCover.CoverLifts
import RationalBilliards.Sec07_Leaves.SeveralBranches
import RationalBilliards.Sec13_MarkedPoints.SurfacesWithoutNames

/-!
# The support dichotomy and the loci of several branches

The support of an ergodic probability measure is an orbit closure
(`exists_support_eq_orbitClosure`). So an ergodic affine measure on `M` has support `M` or lives on
an excluded locus (`supportDichotomy_of_cover`, Lemma 2.3), and the points where `M` has several
branches lie on excluded loci (`multBranchInLoci_of_closed`). Paper: tex 920–922, 1008–1012, 1009.
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups

namespace RationalBilliards
namespace Sat6

open CoverLifts Dynamics Moduli

section Abstract

variable {Z : Type*} [TopologicalSpace Z] [PolishSpace Z] [MeasurableSpace Z] [BorelSpace Z]
  [MulAction SL(2, ℝ) Z] [ContinuousSMul SL(2, ℝ) Z]

omit [TopologicalSpace Z] [PolishSpace Z] [BorelSpace Z] [ContinuousSMul SL(2, ℝ) Z] in
/-- an invariant measurable set of positive mass for an ergodic measure is conull -/
theorem ae_mem_of_invariant {μ₀ : Measure Z} [IsProbabilityMeasure μ₀]
    [ErgodicSMul SL(2, ℝ) Z μ₀] {T : Set Z} (hTm : MeasurableSet T)
    (hTinv : ∀ h : SL(2, ℝ), (fun y : Z => h • y) ⁻¹' T = T) (hpos : μ₀ T ≠ 0) :
    ∀ᵐ y ∂μ₀, y ∈ T := by
  have hTae : ∀ h : SL(2, ℝ), (fun y : Z => h • y) ⁻¹' T =ᵐ[μ₀] T := fun h => by rw [hTinv h]
  have hconst := aeconst_of_forall_preimage_smul_ae_eq (μ := μ₀) SL(2, ℝ)
    hTm.nullMeasurableSet hTae
  rcases eventuallyEmptyOrUniv_iff'.1 hconst with h | h
  · exact absurd (ae_eq_empty.1 h) hpos
  · exact eventuallyEqSet_univ.1 h

/-- **The support of an ergodic probability measure is an orbit closure**: the orbit of almost
every point is dense in the support. -/
theorem exists_support_eq_orbitClosure (η : Measure Z) [IsProbabilityMeasure η]
    [ErgodicSMul SL(2, ℝ) Z η] :
    ∃ y ∈ η.support, η.support = closure (MulAction.orbit SL(2, ℝ) y) := by
  set 𝓑 := TopologicalSpace.countableBasis Z with h𝓑
  have hB := TopologicalSpace.isBasis_countableBasis Z
  have hall : ∀ᵐ y ∂η, ∀ U ∈ 𝓑, η U ≠ 0 → ∃ h : SL(2, ℝ), h • y ∈ U := by
    refine (ae_ball_iff (TopologicalSpace.countable_countableBasis Z)).2 fun U hU => ?_
    by_cases h0 : η U = 0
    · exact Eventually.of_forall fun y h => absurd h0 h
    set T : Set Z := ⋃ h : SL(2, ℝ), (fun y : Z => h • y) ⁻¹' U with hT
    have hTo : IsOpen T :=
      isOpen_iUnion fun h => (hB.isOpen hU).preimage (continuous_const_smul h)
    have hTinv : ∀ h : SL(2, ℝ), (fun y : Z => h • y) ⁻¹' T = T := by
      intro h
      ext y
      simp only [hT, mem_preimage, mem_iUnion]
      constructor
      · rintro ⟨k, hk⟩
        exact ⟨k * h, by rwa [mul_smul]⟩
      · rintro ⟨k, hk⟩
        exact ⟨k * h⁻¹, by rwa [mul_smul, inv_smul_smul]⟩
    have hUT : U ⊆ T := fun y hy => mem_iUnion.2 ⟨1, by simpa using hy⟩
    have hTpos : η T ≠ 0 := fun h => h0 (measure_mono_null hUT h)
    filter_upwards [ae_mem_of_invariant hTo.measurableSet hTinv hTpos] with y hy _
    obtain ⟨h, hh⟩ := mem_iUnion.1 hy
    exact ⟨h, hh⟩
  obtain ⟨y, hyB, hys⟩ := (hall.and (Measure.support_mem_ae (μ := η))).exists
  refine ⟨y, hys, subset_antisymm (fun z hz => ?_) ?_⟩
  · refine hB.mem_closure_iff.2 fun U hU hzU => ?_
    have hpos : η U ≠ 0 :=
      ((Measure.mem_support_iff_forall _).1 hz U ((hB.isOpen hU).mem_nhds hzU)).ne'
    obtain ⟨h, hh⟩ := hyB U hU hpos
    exact ⟨h • y, hh, h, rfl⟩
  · refine closure_minimal ?_ Measure.isClosed_support
    rintro _ ⟨h, rfl⟩
    exact smul_mem_support h hys

end Abstract

section Stratum

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type*} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {𝔐 : SurfaceModel g κ A}

/-- the preimage of an orbit closure of the stratum is a stratum locus -/
theorem isStratumLocus_uLocus (H : 𝔐.CoverGeom) (y : unitAreaLocus A) :
    𝔐.IsStratumLocus (Sat20U.uLocus 𝔐 y) := ⟨Sat20U.isClosed_uLocus H y, y, rfl⟩

/-- **The orbit closure of a point of `M` lies in a locus of `𝒜_M` unless it is `M`.** -/
theorem exists_mem_excludedLoci (H : 𝔐.CoverGeom) (x₀ : unitAreaLocus A)
    (μ : Measure (unitAreaLocus A)) (_herg : ErgodicSMul SL(2, ℝ) (unitAreaLocus A) μ)
    (hsupp : μ.support = closure (MulAction.orbit SL(2, ℝ) x₀)) (y : unitAreaLocus A)
    (hy : closure (MulAction.orbit SL(2, ℝ) y) ⊆ μ.support)
    (hne : closure (MulAction.orbit SL(2, ℝ) y) ≠ μ.support) :
    ∃ N ∈ 𝔐.excludedLoci x₀, closure (MulAction.orbit SL(2, ℝ) y) ⊆ N := by
  rcases ho : 𝔐.goodOwn with _ | o
  · refine ⟨_, Or.inr ⟨(SurfaceModel.isLocus_iff_of_none ho).2 (isStratumLocus_uLocus H y),
      fun hM => hne ?_⟩, fun z hz => ⟨z, hz, .of_equiv (.refl 𝔐 _)⟩⟩
    rw [hsupp] at hy ⊢
    exact Sat20U.closure_eq_of_mem_uLocus H (hy (subset_closure (MulAction.mem_orbit_self y)))
      (hM (subset_closure (MulAction.mem_orbit_self x₀)))
  · have hok := SurfaceModel.ownOK_of_goodOwn ho
    rw [hsupp] at hy hne
    obtain ⟨N, hN, hyN, hx⟩ := hok.cover x₀ y
      (hy (subset_closure (MulAction.mem_orbit_self y))) hne
    refine ⟨N, Or.inr ⟨(SurfaceModel.isLocus_iff_of_some ho).2 hN, fun hM =>
      hx (hM (subset_closure (MulAction.mem_orbit_self x₀)))⟩, closure_minimal ?_
      (hok.isClosed N hN)⟩
    rintro _ ⟨h, rfl⟩
    exact hok.smul_mem N hN h y hyN

/-- **The support dichotomy** (hypothesis `hdich` of Theorem 1.10), proved from the finite normal
level cover and ergodicity. -/
theorem supportDichotomy_of_cover (H : 𝔐.CoverGeom) (x₀ : unitAreaLocus A)
    (μ : Measure (unitAreaLocus A)) (hμ : IsAffineInvariantMeasure (abelianPeriodDim g m) A μ)
    (herg : ErgodicSMul SL(2, ℝ) (unitAreaLocus A) μ)
    (hsupp : μ.support = closure (MulAction.orbit SL(2, ℝ) x₀)) :
    BackwardMoments.SupportDichotomy g κ A 𝔐 x₀ := by
  intro η hη hηerg hηM
  have := Labels.polishSpace_unitAreaLocus (g := g) (κ := κ) (A := A)
  have := hμ.isProbabilityMeasure
  have := hη.isProbabilityMeasure
  obtain ⟨y, -, hyη⟩ := exists_support_eq_orbitClosure η
  have hsub : closure (MulAction.orbit SL(2, ℝ) y) ⊆ μ.support := by
    rw [← hyη, hsupp]
    exact Measure.support_subset_of_isClosed isClosed_closure (ae_iff.2 hηM)
  by_cases hne : closure (MulAction.orbit SL(2, ℝ) y) = μ.support
  · exact Or.inl (by rw [hyη, hne, hsupp])
  · obtain ⟨N, hN, hyN⟩ := exists_mem_excludedLoci H x₀ μ herg hsupp y hsub hne
    refine Or.inr ⟨N, hN, ?_⟩
    refine measure_mono_null (compl_subset_compl.2 ?_) (Measure.measure_compl_support (μ := η))
    rwa [hyη]

/-- **The multiple-branch set lies in the loci of `𝒜_M`** (hypothesis `hmb` of Theorem 1.10), from
its closedness in `M` (tex 1008–1012; `Cover.isClosed_multBranch`). -/
theorem multBranchInLoci_of_closed (H : 𝔐.CoverGeom) (x₀ : unitAreaLocus A)
    (μ : Measure (unitAreaLocus A)) (hμ : IsAffineInvariantMeasure (abelianPeriodDim g m) A μ)
    (herg : ErgodicSMul SL(2, ℝ) (unitAreaLocus A) μ)
    (hsupp : μ.support = closure (MulAction.orbit SL(2, ℝ) x₀))
    (G : Thm18.Cover (g := g) (κ := κ) μ) (hcl : IsClosed G.multBranch) :
    Thm18.MultBranchInLoci 𝔐 x₀ G := by
  intro x hx hxΩ
  have := hμ.isProbabilityMeasure
  have hmb : ∀ {y}, y ∉ G.Ωs → y ∈ G.multBranch := fun h => not_not.1 h
  have hsub : closure (MulAction.orbit SL(2, ℝ) x) ⊆ G.multBranch := by
    refine closure_minimal ?_ hcl
    rintro _ ⟨h, rfl⟩
    exact hmb fun h' => hxΩ ((G.smul_mem_Ωs_iff h x).1 h')
  have hne : closure (MulAction.orbit SL(2, ℝ) x) ≠ μ.support := fun heq => by
    obtain ⟨z, hz, hzs⟩ := (G.ae_Ωs.and (Measure.support_mem_ae (μ := μ))).exists
    exact hz (hsub (heq.symm.subset hzs))
  obtain ⟨N, hN, hxN⟩ := exists_mem_excludedLoci H x₀ μ herg hsupp x
    (hsub.trans G.multBranch_subset_support) hne
  exact ⟨N, hN, hxN (subset_closure (MulAction.mem_orbit_self x))⟩

end Stratum

end Sat6
end RationalBilliards
