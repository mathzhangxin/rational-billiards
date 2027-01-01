/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.MarkedCover.MultipleBranchNull
import RationalBilliards.Hodge.ClassesAsForms

/-!
# One branch almost everywhere, without the symplectic form

`MarkedCover/MultipleBranchNull.lean` proves that `M = supp μ` has one branch at `μ`-almost every
point (tex
1006–1011) for covers with a symplectic model `VModel`.  On the constructed marked cover the
nondegeneracy of `Ω` on `𝒱_a` is known only after the theorem on the Hodge star [Fi16a, Theorem
1.3], whose proof (`Hodge/StarFlat.lean`) uses the statement on almost every point.  So the two
theorems are
proved again for an arbitrary bilinear form (same proofs), and then:

* `Sng`: the points with one branch: invariant (`Sng.smul`), of full measure (`ae_sng`); the lifts
  of such a point are one deck orbit (`Sng.fib`);
* `Sng.tangent`: at such a point the tangent space of `M` in a chart is the developed row space.
-/

open MeasureTheory Set Filter Topology Matrix
open scoped ENNReal MatrixGroups

namespace RationalBilliards
namespace Sat19Br

open Dynamics Moduli Thm18 Sat7 Sat15 Sat18Com Sat13

section Sheets

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)}

lemma cont_form {dV : ℕ} (Om : (Fin dV → ℝ) →ₗ[ℝ] (Fin dV → ℝ) →ₗ[ℝ] ℝ) :
    Continuous fun z : (Fin dV → ℝ) × (Fin dV → ℝ) => Om z.1 z.2 := by
  have h1 : Continuous ((LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := Fin dV → ℝ)
    (F' := ℝ)).toLinearMap ∘ₗ Om) :=
    LinearMap.continuous_of_finiteDimensional _
  exact (h1.comp continuous_fst).clm_apply continuous_snd

include hS in
/-- the points near `pr p` whose rows lie in the developed row space are multiples of points of the
sheet through `p` (tex 766–769) -/
theorem mem_sheet_near {dV : ℕ} {Om : (Fin dV → ℝ) →ₗ[ℝ] (Fin dV → ℝ) →ₗ[ℝ] ℝ}
    {Mt : Type} [TopologicalSpace Mt] {pr : Mt → unitAreaLocus A}
    (hpr : Continuous pr) {dev : Mt → (Fin dV → ℝ) × (Fin dV → ℝ)}
    (harea : ∀ p, Om (dev p).1 (dev p).2 = 1)
    (hloc : IsLocalHomeomorph fun p : Mt =>
      (⟨dev p, harea p⟩ : {q : (Fin dV → ℝ) × (Fin dV → ℝ) // Om q.1 q.2 = 1}))
    (p : Mt) {e : OpenPartialHomeomorph X (PeriodSpace (abelianPeriodDim g m))}
    (he : e ∈ atlas (PeriodSpace (abelianPeriodDim g m)) X) (hxe : (pr p : X) ∈ e.source)
    {ι : (Fin dV → ℝ) →ₗ[ℝ] (Fin (abelianPeriodDim g m) → ℝ)} (hinj : Function.Injective ι)
    (hι : ∀ᶠ q in 𝓝 p, e (pr q : X) = (ι (dev q).1, ι (dev q).2)) {O : Set Mt} (hO : O ∈ 𝓝 p) :
    ∀ᶠ z in 𝓝 (pr p : X), e z ∈ complexifiedSubspace (LinearMap.range ι) →
      ∃ r : {r : ℝ // 0 < r}, ∃ q ∈ O, z = r • (pr q : X) := by
  have hP := hS.periodManifold
  have hQ : IsQuadraticConeScaling A := hP.isQuadraticConeScaling
  have hcs : ContinuousSMul {r : ℝ // 0 < r} X := hQ.continuousSMul
  let W := {q : (Fin dV → ℝ) × (Fin dV → ℝ) // Om q.1 q.2 = 1}
  let F : Mt → W := fun q => ⟨dev q, harea q⟩
  have hF : IsOpenMap F := hloc.isOpenMap
  have hcpr : Continuous fun q : Mt => (pr q : X) := continuous_subtypeVal.comp hpr
  have h1 : ∀ᶠ y : {r : ℝ // 0 < r} × Mt in 𝓝 (1, p),
      (e (y.1 • (pr y.2 : X)) = (y.1 : ℝ) • (ι (dev y.2).1, ι (dev y.2).2) ∧
        y.1 • (pr y.2 : X) ∈ e.source) ∧ y.2 ∈ O := by
    have t1 : Tendsto (fun y : {r : ℝ // 0 < r} × Mt => (y.1, (pr y.2 : X))) (𝓝 (1, p))
        (𝓝 (1, (pr p : X))) :=
      (continuous_fst.prodMk (hcpr.comp continuous_snd)).tendsto (1, p)
    have t2 : Tendsto (fun y : {r : ℝ // 0 < r} × Mt => y.2) (𝓝 (1, p)) (𝓝 p) :=
      continuous_snd.tendsto (1, p)
    have t3 : Tendsto (fun y : {r : ℝ // 0 < r} × Mt => y.1 • (pr y.2 : X)) (𝓝 (1, p))
        (𝓝 (pr p : X)) := by
      have h1 : Continuous fun y : {r : ℝ // 0 < r} × Mt => y.1 • (pr y.2 : X) :=
        continuous_fst.smul (hcpr.comp continuous_snd)
      have h2 : Tendsto (fun y : {r : ℝ // 0 < r} × Mt => y.1 • (pr y.2 : X)) (𝓝 (1, p))
        (𝓝 ((1 : {r : ℝ // 0 < r}) • (pr p : X))) := h1.tendsto (1, p)
      rwa [one_smul] at h2
    filter_upwards [t1.eventually (scale_linear_near hP he hxe), t2.eventually hι,
      t3.eventually (e.open_source.mem_nhds hxe), t2.eventually hO] with y e1 e2 e3 e4
    exact ⟨⟨by rw [e1, e2], e3⟩, e4⟩
  have h2 := (IsOpenMap.id.prodMap hF).image_mem_nhds h1
  have hind : IsInducing (Prod.map (Subtype.val : {r : ℝ // 0 < r} → ℝ) (Subtype.val : W → _)) :=
    IsEmbedding.subtypeVal.isInducing.prodMap IsEmbedding.subtypeVal.isInducing
  rw [hind.nhds_eq_comap] at h2
  obtain ⟨T, hT, hTs⟩ := Filter.mem_comap.1 h2
  obtain ⟨ιl, hιl⟩ := ι.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 hinj)
  have hl : ∀ w, ιl (ι w) = w := fun w => by
    rw [← LinearMap.comp_apply ιl ι, hιl, LinearMap.id_apply]
  have hlc : Continuous ιl := ιl.continuous_of_finiteDimensional
  let ab : X → (Fin dV → ℝ) × (Fin dV → ℝ) := fun z => (ιl (e z).1, ιl (e z).2)
  have hex : ab (pr p) = dev p := by
    simp only [ab, hι.self_of_nhds, hl]
  have hec : ContinuousAt (fun z : X => e z) (pr p : X) := e.continuousAt hxe
  have habc : ContinuousAt ab (pr p : X) :=
    (hlc.continuousAt.comp (continuous_fst.continuousAt.comp hec)).prodMk
      (hlc.continuousAt.comp (continuous_snd.continuousAt.comp hec))
  let s : X → ℝ := fun z => Om (ab z).1 (ab z).2
  have hsx : s (pr p) = 1 := by simp only [s, hex]; exact harea p
  have hsc : ContinuousAt s (pr p : X) := (cont_form Om).continuousAt.comp habc
  have hrc : ContinuousAt (fun z => √(s z)) (pr p : X) :=
    Real.continuous_sqrt.continuousAt.comp hsc
  have hr1 : √(s (pr p)) = 1 := by rw [hsx, Real.sqrt_one]
  have hric : ContinuousAt (fun z => (√(s z))⁻¹) (pr p : X) :=
    hrc.inv₀ (by rw [hr1]; exact one_ne_zero)
  have hθ : Tendsto (fun z => (√(s z), (√(s z))⁻¹ • ab z)) (𝓝 (pr p : X))
      (𝓝 ((1 : ℝ), dev p)) := by
    have := (hrc.prodMk (hric.smul habc)).tendsto
    have h1 : ((fun z => (√(s z))⁻¹) • ab) (pr p : X) = dev p := by
      show (√(s (pr p)))⁻¹ • ab (pr p) = _
      rw [hr1, hex, inv_one, one_smul]
    rw [h1, hr1] at this
    exact this
  have hpos : ∀ᶠ z in 𝓝 (pr p : X), 0 < s z :=
    hsc.eventually (lt_mem_nhds (by rw [hsx]; exact one_pos))
  filter_upwards [hθ.eventually hT, hpos, e.open_source.mem_nhds hxe] with z hz hsz hze hzV
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := hzV
  have hab : ab z = (a, b) := by simp only [ab, ← ha, ← hb, hl]
  set r : ℝ := √(s z) with hr
  have hrp : 0 < r := Real.sqrt_pos.2 hsz
  have hrr : r * r = Om a b := by
    rw [hr, Real.mul_self_sqrt hsz.le]; simp only [s, hab]
  have hw : Om (r⁻¹ • a) (r⁻¹ • b) = 1 := by
    rw [map_smul, LinearMap.map_smul₂, smul_eq_mul, smul_eq_mul, ← hrr]
    field_simp
  have hmem : ((⟨r, hrp⟩, ⟨(r⁻¹ • a, r⁻¹ • b), hw⟩) : {r : ℝ // 0 < r} × W) ∈
      Prod.map id F '' {y : {r : ℝ // 0 < r} × Mt | (e (y.1 • (pr y.2 : X)) =
        (y.1 : ℝ) • (ι (dev y.2).1, ι (dev y.2).2) ∧ y.1 • (pr y.2 : X) ∈ e.source) ∧
          y.2 ∈ O} := by
    apply hTs
    show (r, (r⁻¹ • a, r⁻¹ • b)) ∈ T
    rw [hab] at hz
    exact hz
  obtain ⟨⟨r', q⟩, ⟨⟨hq1, hq2⟩, hqO⟩, hq⟩ := hmem
  have hr' : r' = ⟨r, hrp⟩ := congrArg Prod.fst hq
  have hdq : dev q = (r⁻¹ • a, r⁻¹ • b) := congrArg (fun y => (y.2 : W).1) hq
  subst hr'
  refine ⟨⟨r, hrp⟩, q, hqO, (e.injOn hq2 hze ?_).symm⟩
  simp only [] at hq1
  rw [hq1, hdq]
  refine Prod.ext ?_ ?_
  · simp only [Prod.smul_mk, map_smul, smul_smul, mul_inv_cancel₀ hrp.ne', one_smul, ha]
  · simp only [Prod.smul_mk, map_smul, smul_smul, mul_inv_cancel₀ hrp.ne', one_smul, hb]

/-- **`M` has one branch at `μ`-almost every point** (tex 1006–1011): for almost every `x`, every
lift `p` of `x` to a cover whose period rows are local coordinates (tex 766–769) is a point where
the projection is a local homeomorphism onto `M = supp μ`. -/
theorem ae_map_nhds (hμ : IsAffineInvariantMeasure (abelianPeriodDim g m) A μ) {dV : ℕ}
    {Om : (Fin dV → ℝ) →ₗ[ℝ] (Fin dV → ℝ) →ₗ[ℝ] ℝ}
    {Mt : Type} [TopologicalSpace Mt] [SecondCountableTopology Mt] {pr : Mt → unitAreaLocus A}
    (hpr : Continuous pr) (hmem : ∀ p, pr p ∈ μ.support) (hsurj : ∀ x ∈ μ.support, ∃ p, pr p = x)
    {dev : Mt → (Fin dV → ℝ) × (Fin dV → ℝ)} (harea : ∀ p, Om (dev p).1 (dev p).2 = 1)
    (hloc : IsLocalHomeomorph fun p : Mt =>
      (⟨dev p, harea p⟩ : {q : (Fin dV → ℝ) × (Fin dV → ℝ) // Om q.1 q.2 = 1}))
    (hchart : ∀ p : Mt, ∀ e ∈ atlas (PeriodSpace (abelianPeriodDim g m)) X,
      (pr p : X) ∈ e.source → ∃ ι : (Fin dV → ℝ) →ₗ[ℝ] (Fin (abelianPeriodDim g m) → ℝ),
        Function.Injective ι ∧ ∀ᶠ q in 𝓝 p, e (pr q : X) = (ι (dev q).1, ι (dev q).2)) :
    ∀ᵐ x ∂μ, ∀ p, pr p = x → Filter.map pr (𝓝 p) = 𝓝[μ.support] x := by
  have hP := hS.periodManifold
  have hA : IsQuadraticConeScaling A := hP.isQuadraticConeScaling
  have hprob := hμ.isProbabilityMeasure
  obtain ⟨-, -, -, -, n, hn, -, hbr⟩ := hμ
  set M := μ.support with hM
  set Cone : Set X := radialConeMap A '' (univ ×ˢ M) with hCone
  have hMC : ∀ x : unitAreaLocus A, x ∈ M → (x : X) ∈ Cone := fun x hx =>
    ⟨(1, x), ⟨trivial, hx⟩, one_smul _ _⟩
  -- the row space has at most the dimension of the branches, and at least it
  have hdim : n ≤ dV := by
    by_contra hlt
    push Not at hlt
    have hnull : ∀ p : Mt, ∃ O ∈ 𝓝 p, μ (pr '' O) = 0 := by
      intro p
      obtain ⟨e, he, hxe, k, W, U, c, μW, -, hfr, hUo, hxU, hUe, hc, -, hmap⟩ :=
        hbr _ (hMC _ (hmem p))
      obtain ⟨ι, hι, hev⟩ := hchart p e he hxe
      obtain ⟨N, hN, hN0⟩ := null_subspace hP hn he hUo hxU hUe hc hmap (LinearMap.range ι)
        fun j hj => by
          have h1 := Submodule.finrank_mono hj
          have h2 := LinearMap.finrank_range_le ι
          rw [hfr, ] at h1
          rw [Module.finrank_fin_fun] at h2
          omega
      refine ⟨_, Filter.inter_mem hev (hpr.continuousAt.preimage_mem_nhds hN), ?_⟩
      refine measure_mono_null ?_ hN0
      rintro _ ⟨q, ⟨hq1, hq2⟩, rfl⟩
      refine ⟨hq2, ?_⟩
      rw [show e (pr q : X) = _ from hq1]
      exact ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩
    choose O hO hO0 using hnull
    obtain ⟨T, hTc, hT⟩ := TopologicalSpace.countable_cover_nhds hO
    have h1 : μ M = 0 := by
      refine measure_mono_null (t := ⋃ p ∈ T, pr '' O p) (fun x hx => ?_)
        ((measure_biUnion_null_iff hTc).2 fun p _ => hO0 p)
      obtain ⟨p, rfl⟩ := hsurj x hx
      obtain ⟨q, hq, hpq⟩ := mem_iUnion₂.1 (hT.symm.subset (mem_univ p))
      exact mem_iUnion₂.2 ⟨q, hq, p, hpq, rfl⟩
    have h2 : μ univ = 0 := by
      rw [← union_compl_self M]
      exact measure_union_null h1 Measure.measure_compl_support
    rw [measure_univ] at h2
    exact one_ne_zero h2
  -- the statement near one point of `M`
  have key : ∀ x₀ ∈ M, ∃ N ∈ 𝓝 x₀, ∃ S : Set (unitAreaLocus A), μ S = 0 ∧
      ∀ x ∈ N, x ∈ M → x ∉ S → ∀ p, pr p = x → Filter.map pr (𝓝 p) = 𝓝[M] x := by
    intro x₀ hx₀
    obtain ⟨e, he, hxe, k, W, U, c, μW, hk, hfr, hUo, hxU, hUe, hc, himg, hmap⟩ :=
      hbr _ (hMC _ hx₀)
    have hUC : ∀ z ∈ U, z ∈ Cone ↔ ∃ j, e z ∈ complexifiedSubspace (W j) := by
      intro z hz
      constructor
      · intro hzC
        have h1 : e z ∈ e '' (U ∩ Cone) := ⟨z, ⟨hz, hzC⟩, rfl⟩
        rw [himg] at h1
        exact mem_iUnion.1 h1.2
      · intro h
        have h1 : e z ∈ e '' (U ∩ Cone) := by
          rw [himg]; exact ⟨⟨z, hz, rfl⟩, mem_iUnion.2 h⟩
        obtain ⟨z', ⟨hz', hC⟩, hzz⟩ := h1
        rwa [← e.injOn (hUe hz') (hUe hz) hzz]
    have hpair : ∀ i j, ∃ N ∈ 𝓝 x₀, W i ≠ W j →
        μ {x | x ∈ N ∧ e (x : X) ∈ complexifiedSubspace (W i ⊓ W j)} = 0 := by
      intro i j
      by_cases hij : W i = W j
      · exact ⟨univ, univ_mem, fun h => absurd hij h⟩
      obtain ⟨N, hN, h0⟩ := null_subspace hP hn he hUo hxU hUe hc hmap (W i ⊓ W j) fun l hl => by
        have h1 := Submodule.eq_of_le_of_finrank_eq (hl.trans inf_le_left) (by rw [hfr, hfr])
        have h2 := Submodule.eq_of_le_of_finrank_eq (hl.trans inf_le_right) (by rw [hfr, hfr])
        exact hij (h1.symm.trans h2)
      exact ⟨N, hN, fun _ => h0⟩
    choose N hN hN0 using hpair
    refine ⟨(Subtype.val ⁻¹' U) ∩ ⋂ i, ⋂ j, N i j,
      Filter.inter_mem (continuous_subtypeVal.continuousAt.preimage_mem_nhds (hUo.mem_nhds hxU))
        (Filter.iInter_mem.2 fun i => Filter.iInter_mem.2 fun j => hN i j),
      ⋃ i, ⋃ j, ⋃ _ : W i ≠ W j, {x | x ∈ N i j ∧ e (x : X) ∈ complexifiedSubspace (W i ⊓ W j)},
      measure_iUnion_null fun i => measure_iUnion_null fun j => measure_iUnion_null fun h =>
        hN0 i j h, ?_⟩
    rintro x ⟨hxU', hxN⟩ hxM hxS p rfl
    have hxU' : (pr p : X) ∈ U := hxU'
    simp only [mem_iUnion, not_exists] at hxS
    obtain ⟨j₀, hj₀⟩ := (hUC _ hxU').1 (hMC _ hxM)
    -- all branches through the point are one subspace
    have hone : ∀ j, e (pr p : X) ∈ complexifiedSubspace (W j) → W j = W j₀ := by
      intro j hj
      by_contra hne
      refine hxS j j₀ hne ⟨mem_iInter.1 (mem_iInter.1 hxN j) j₀, ?_⟩
      exact ⟨⟨hj.1, hj₀.1⟩, ⟨hj.2, hj₀.2⟩⟩
    -- near the point the cone lies in it
    have hnear : ∀ᶠ z in 𝓝 (pr p : X), z ∈ Cone → e z ∈ complexifiedSubspace (W j₀) := by
      have h1 : ∀ᶠ z in 𝓝 (pr p : X), ∀ j, e (pr p : X) ∉ complexifiedSubspace (W j) →
          e z ∉ complexifiedSubspace (W j) := by
        refine eventually_all.2 fun j => ?_
        by_cases hj : e (pr p : X) ∈ complexifiedSubspace (W j)
        · exact Eventually.of_forall fun z h => absurd hj h
        · have hcl : IsClosed (complexifiedSubspace (W j) :
            Set (PeriodSpace (abelianPeriodDim g m))) := Submodule.isClosed_of_finiteDimensional _
          filter_upwards [(e.continuousAt (hUe hxU')).preimage_mem_nhds
            (hcl.isOpen_compl.mem_nhds hj)] with z hz _
          exact hz
      filter_upwards [h1, hUo.mem_nhds hxU'] with z hz hzU hzC
      obtain ⟨j, hj⟩ := (hUC z hzU).1 hzC
      by_cases h : e (pr p : X) ∈ complexifiedSubspace (W j)
      · rwa [hone j h] at hj
      · exact absurd hj (hz j h)
    obtain ⟨ι, hι, hev⟩ := hchart p e he (hUe hxU')
    -- the developed row space is this subspace
    have hle : LinearMap.range ι ≤ W j₀ := by
      have h1 : ∀ᶠ z in 𝓝 (pr p : X), e z ∈ complexifiedSubspace (LinearMap.range ι) →
          e z ∈ complexifiedSubspace (W j₀) := by
        filter_upwards [mem_sheet_near (κ := κ) hpr harea hloc p he (hUe hxU') hι hev univ_mem,
          hnear]
          with z hz1 hz2 hz
        obtain ⟨r, q, -, rfl⟩ := hz1 hz
        exact hz2 ⟨(r, pr q), ⟨trivial, hmem q⟩, rfl⟩
      obtain ⟨O, hO, hOo, hxO⟩ := mem_nhds_iff.1 (Filter.inter_mem h1
        (e.open_source.mem_nhds (hUe hxU')))
      have hO' : IsOpen (e '' O) := e.isOpen_image_of_subset_source hOo fun z hz => (hO hz).2
      have h2 : e (pr p : X) ∈ complexifiedSubspace (LinearMap.range ι) := by
        rw [hev.self_of_nhds]; exact ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩
      obtain ⟨-, h3⟩ := exists_le_of_nhds (complexifiedSubspace (LinearMap.range ι))
        (fun _ : Unit => complexifiedSubspace (W j₀)) hO' ⟨_, hxO, rfl⟩ h2 (by
          rintro _ ⟨z, hz, rfl⟩ hzV
          exact ⟨(), (hO hz).1 hzV⟩)
      intro v hv
      exact (h3 (show ((v, 0) : PeriodSpace (abelianPeriodDim g m)) ∈
        complexifiedSubspace (LinearMap.range ι) from ⟨hv, Submodule.zero_mem _⟩)).1
    have hEq : LinearMap.range ι = W j₀ := Submodule.eq_of_le_of_finrank_le hle (by
      rw [hfr, LinearMap.finrank_range_of_inj hι, Module.finrank_fin_fun]; exact hdim)
    refine le_antisymm ?_ ?_
    · refine le_inf hpr.continuousAt ?_
      exact Filter.le_principal_iff.2 (Filter.mem_map.2 (Filter.univ_mem' hmem))
    · intro B hB
      have hB' : pr ⁻¹' B ∈ 𝓝 p := hB
      have h1 : ∀ᶠ z in 𝓝 (pr p), z ∈ M → z ∈ B := by
        have hv : Tendsto (Subtype.val : unitAreaLocus A → X) (𝓝 (pr p)) (𝓝 (pr p : X)) :=
          continuous_subtypeVal.continuousAt
        filter_upwards [hv.eventually
            (mem_sheet_near (κ := κ) hpr harea hloc p he (hUe hxU') hι hev hB'),
          hv.eventually hnear] with z hz1 hz2 hzM
        obtain ⟨r, q, hq, hzq⟩ := hz1 (by rw [hEq]; exact hz2 (hMC z hzM))
        have h2 := IsQuadraticConeScaling.area_smul (A := A) r (pr q : X)
        rw [← hzq, show A (z : X) = 1 from z.2, show A (pr q : X) = 1 from (pr q).2, mul_one] at h2
        have h3 : (r : ℝ) = 1 := by
          have := r.2
          nlinarith [sq_nonneg ((r : ℝ) - 1), sq_nonneg ((r : ℝ) + 1)]
        have h4 : r = 1 := Subtype.ext h3
        rw [h4, one_smul] at hzq
        have h5 : z = pr q := Subtype.ext hzq
        rw [h5]; exact hq
      exact mem_nhdsWithin_iff_eventually.2 h1
  -- a countable cover
  rw [ae_iff]
  refine measure_null_of_locally_null _ fun x hx => ?_
  by_cases hxM : x ∈ M
  · obtain ⟨N, hN, S, hS0, h⟩ := key x hxM
    refine ⟨_, inter_mem_nhdsWithin _ hN, measure_mono_null (t := S ∪ Mᶜ) ?_
      (measure_union_null hS0 Measure.measure_compl_support)⟩
    rintro y ⟨hy, hyN⟩
    by_contra hyS
    rw [mem_union, not_or, notMem_compl_iff] at hyS
    exact hy (h y hyN hyS.2 hyS.1)
  · exact absurd (fun p hp => absurd (hp ▸ hmem p) hxM) hx

/-! ### The marked cover -/

section Cov

variable (G : MarkedCover (g := g) (κ := κ) μ)

lemma area (p : G.Mt) : G.V₀.Ωf (G.dev p).1 (G.dev p).2 = 1 := by
  have h := mem_of_map_nhds (G.dev_coord p).2
  rwa [mem_ofPred_eq] at h

lemma locHom : IsLocalHomeomorph fun p : G.Mt => (⟨G.dev p, area G p⟩ :
    {q : (Fin G.V₀.dV → ℝ) × (Fin G.V₀.dV → ℝ) // G.V₀.Ωf q.1 q.2 = 1}) :=
  isLocalHomeomorph_of_coord G.dev_coord (area G)

/-- the points of `M` with one branch -/
def Sng (x : unitAreaLocus A) : Prop :=
  x ∈ μ.support ∧ ∀ p, G.pr p = x → Filter.map G.pr (𝓝 p) = 𝓝[μ.support] x

theorem ae_sng (hμ : IsAffineInvariantMeasure (abelianPeriodDim g m) A μ) : ∀ᵐ x ∂μ, Sng G x := by
  filter_upwards [ae_map_nhds (κ := κ) hμ G.pr_cont G.pr_mem G.pr_surj (area G) (locHom G)
    fun p e he hp => (G.chart p e he hp).imp fun ι h => ⟨h.1, h.2.1⟩,
    Measure.support_mem_ae (μ := μ)] with x hx hx' using ⟨hx', hx⟩

variable {G}

lemma Sng.fib {x : unitAreaLocus A} (hx : Sng G x) {p p' : G.Mt} (hp : G.pr p = x)
    (hp' : G.pr p' = x) : ∃ γ : G.Γ, γ • p = p' :=
  G.branch_deck p p' (hp.trans hp'.symm) ((hx.2 p hp).trans (hx.2 p' hp').symm)

lemma supp_smul (h : SL(2, ℝ)) {x : unitAreaLocus A} (hx : x ∈ μ.support)
    (G : MarkedCover (g := g) (κ := κ) μ) : h • x ∈ μ.support := by
  obtain ⟨p, rfl⟩ := G.pr_surj x hx
  rw [← G.pr_smul]; exact G.pr_mem _

lemma Sng.smul (h : SL(2, ℝ)) {x : unitAreaLocus A} (hx : Sng G x) : Sng G (h • x) := by
  refine ⟨supp_smul h hx.1 G, fun p hp => ?_⟩
  have hc : ∀ h : SL(2, ℝ), Continuous fun p : G.Mt => h • p := fun h =>
    G.act_cont.comp (continuous_const.prodMk continuous_id)
  have hcx : ∀ h : SL(2, ℝ), Continuous fun x : unitAreaLocus A => h • x := fun h =>
    continuous_const_smul h
  have h1 : G.pr (h⁻¹ • p) = x := by rw [G.pr_smul, hp, inv_smul_smul]
  have h2 := hx.2 _ h1
  refine le_antisymm ?_ ?_
  · refine le_inf (hp ▸ G.pr_cont.continuousAt) ?_
    exact Filter.le_principal_iff.2 (Filter.mem_map.2 (Filter.univ_mem' G.pr_mem))
  · intro B hB
    have hB1 : (fun q : G.Mt => h • q) ⁻¹' (G.pr ⁻¹' B) ∈ 𝓝 (h⁻¹ • p) :=
      (hc h).continuousAt.preimage_mem_nhds (by rw [smul_inv_smul]; exact hB)
    have hB2 : (fun y : unitAreaLocus A => h • y) ⁻¹' B ∈ 𝓝[μ.support] x := by
      rw [← h2]
      refine Filter.mem_map.2 (Filter.mem_of_superset hB1 fun q hq => ?_)
      show h • G.pr q ∈ B
      rw [← G.pr_smul]; exact hq
    have hB3 := mem_nhdsWithin_iff_eventually.1 hB2
    refine mem_nhdsWithin_iff_eventually.2 ?_
    have h4 : Tendsto (fun y : unitAreaLocus A => h⁻¹ • y) (𝓝 (h • x)) (𝓝 x) := by
      have := (hcx h⁻¹).tendsto (h • x); rwa [inv_smul_smul] at this
    filter_upwards [h4.eventually hB3] with y hy hyM
    have := hy (supp_smul _ hyM G)
    rwa [mem_preimage, smul_inv_smul] at this

lemma Sng.lift {p : G.Mt} (hx : Sng G (G.pr p)) {O : Set G.Mt} (hO : O ∈ 𝓝 p) :
    ∀ᶠ y in 𝓝 (G.pr p), y ∈ μ.support → ∃ q ∈ O, G.pr q = y := by
  have h : G.pr '' O ∈ 𝓝[μ.support] (G.pr p) := by
    rw [← hx.2 p rfl]; exact Filter.image_mem_map hO
  exact mem_nhdsWithin_iff_eventually.1 h

/-- **the tangent space of `M` in a chart is the developed row space** (tex 766–769, 1006–1012) -/
theorem Sng.tangent {p : G.Mt} (hx : Sng G (G.pr p))
    {e : OpenPartialHomeomorph X (PeriodSpace (abelianPeriodDim g m))}
    (he : e ∈ atlas (PeriodSpace (abelianPeriodDim g m)) X) (hxe : (G.pr p : X) ∈ e.source)
    {ι : (Fin G.V₀.dV → ℝ) →ₗ[ℝ] (Fin (abelianPeriodDim g m) → ℝ)} (hinj : Function.Injective ι)
    (hι : ∀ᶠ q in 𝓝 p, e (G.pr q : X) = (ι (G.dev q).1, ι (G.dev q).2)) :
    KZ.IsTangentSpace A μ.support e (G.pr p : X) (LinearMap.range ι) := by
  have hP := hS.periodManifold
  have hQ : IsQuadraticConeScaling A := hP.isQuadraticConeScaling
  have hc : ∀ᶠ z in 𝓝 (G.pr p : X), z ∈ radialConeMap A '' (univ ×ˢ μ.support) →
      e z ∈ complexifiedSubspace (LinearMap.range ι) := by
    have h1 := hx.lift hι
    let H := radialConeHomeomorph A
    have hH : ∀ q, H q = q.1 • (q.2 : X) := fun _ => rfl
    have hHx : H.symm (G.pr p : X) = (1, G.pr p) := by
      rw [Homeomorph.symm_apply_eq, hH, one_smul]
    have h2 : Tendsto H.symm (𝓝 (G.pr p : X)) (𝓝 (1, G.pr p)) := by
      have := H.symm.continuous.tendsto (G.pr p : X); rwa [hHx] at this
    have h3 : Tendsto (fun q : {r : ℝ // 0 < r} × unitAreaLocus A => (q.1, (q.2 : X)))
        (𝓝 (1, G.pr p)) (𝓝 (1, (G.pr p : X))) :=
      (continuous_fst.prodMk (continuous_subtypeVal.comp continuous_snd)).tendsto (1, G.pr p)
    have h4 : Tendsto (fun q : {r : ℝ // 0 < r} × unitAreaLocus A => q.2)
        (𝓝 (1, G.pr p)) (𝓝 (G.pr p)) := continuous_snd.tendsto (1, G.pr p)
    filter_upwards [(h3.comp h2).eventually (scale_linear_near hP he hxe),
      (h4.comp h2).eventually h1] with z hz1 hz2 hz
    obtain ⟨⟨r, y⟩, ⟨-, hy⟩, rfl⟩ := hz
    have h5 : H.symm (radialConeMap A (r, y)) = (r, y) := H.symm_apply_apply (r, y)
    simp only [Function.comp_apply, h5] at hz1 hz2
    obtain ⟨q, hq, rfl⟩ := hz2 hy
    rw [radialConeMap_apply, hz1, hq]
    exact Submodule.smul_mem _ _ ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩
  have hd := mem_sheet_near (κ := κ) G.pr_cont (area G) (locHom G) p he hxe hinj hι univ_mem
  obtain ⟨U, hU, hUo, hxU⟩ := mem_nhds_iff.1 (hc.and (hd.and (e.open_source.mem_nhds hxe)))
  refine ⟨hxe, U, hUo, hxU, fun z hz => (hU hz).2.2, Set.Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨z, ⟨hzU, hzC⟩, rfl⟩
    exact ⟨⟨z, hzU, rfl⟩, (hU hzU).1 hzC⟩
  · rintro _ ⟨⟨z, hzU, rfl⟩, hzV⟩
    obtain ⟨r, q, -, h⟩ := (hU hzU).2.1 hzV
    exact ⟨z, ⟨hzU, ⟨(r, G.pr q), ⟨trivial, G.pr_mem q⟩, h.symm⟩⟩, rfl⟩

end Cov

end Sheets

end Sat19Br
end RationalBilliards
