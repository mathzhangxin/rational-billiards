/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec07_Leaves.LebesgueOnLeaves
import RationalBilliards.Lyapunov.CocycleInCover

/-!
# The multiple-branch set is null for the affine measure

Paper, tex 1004–1011: "The intrinsic immersion is proper.  Its multiple-branch set can be
discarded on every limit considered here.  Indeed, this set is closed, invariant, and locally a
finite union of proper intersections in the period charts."

Here the part on the affine measure `μ` is proved from the definition of an affine measure
([EMM15, Definition 1.1], PaperLib's `IsAffineInvariantMeasure`): near a point of `M = supp μ` the
cone over `M` is a finite union of complexified subspaces of one dimension, and the cone measure is
a sum of Haar measures on them.  Off the intersections of different subspaces, which are null, `M`
is one sheet, and every lift is a local homeomorphism onto it.

* `null_subspace`: rows in a subspace that contains no branch are null near a point of `M`;
* `mem_sheet_near`: the sheet of a lift fills the developed row space near its projection;
* **`ae_map_nhds`**: for `μ`-almost every `x`, every lift `p` of `x` has
  `pr_* 𝓝 p = 𝓝[M] x`: `M` has one branch at `x`.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal MatrixGroups

namespace RationalBilliards
namespace Sat18Com

open Dynamics Moduli Thm18 Sat7 Sat15

section Period

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X] [ChartedSpace (PeriodSpace d) X] [MulAction SL(2, ℝ) X]
  [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}

/-- an interval that ends at `1` has positive radial weight -/
lemma radial_ne_zero {m : ℕ} (hm : 1 ≤ m) {I : Set {r : ℝ // 0 < r}} (hI : I ∈ 𝓝 1) :
    radialWeightMeasure m I ≠ 0 := by
  obtain ⟨ε, hε, hεI⟩ := Metric.mem_nhds_iff.1 hI
  set b : ℝ := 1 - min ε 1 / 2 with hb
  have hm1 : 0 < min ε 1 := lt_min hε one_pos
  have hb0 : 0 < b := by have := min_le_right ε 1; rw [hb]; linarith
  have hb1 : b < 1 := by rw [hb]; linarith
  let a : {r : ℝ // 0 < r} := ⟨b, hb0⟩
  intro h0
  have h1 : Iic (1 : {r : ℝ // 0 < r}) ⊆ Iic a ∪ I := by
    intro r hr
    by_cases h : r ≤ a
    · exact Or.inl h
    · refine Or.inr (hεI ?_)
      have h2 : b < r := not_le.1 h
      have h3 : (r : ℝ) ≤ 1 := hr
      rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, abs_lt]
      have := min_le_left ε 1
      constructor
      · show -ε < (r : ℝ) - 1; rw [hb] at h2; linarith
      · show (r : ℝ) - 1 < ε; linarith
  have h2 := (measure_mono (μ := radialWeightMeasure m) h1).trans (measure_union_le _ _)
  rw [h0, add_zero, radialWeightMeasure_apply_Iic hm, radialWeightMeasure_apply_Iic hm] at h2
  have h3 : ((1 : {r : ℝ // 0 < r}) : ℝ) ^ (2 * m) ≤ b ^ (2 * m) :=
    (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h2
  have h4 : b ^ (2 * m) < 1 := pow_lt_one₀ hb0.le hb1 (by omega)
  have h5 : ((1 : {r : ℝ // 0 < r}) : ℝ) = 1 := rfl
  rw [h5, one_pow] at h3
  linarith

/-- **"proper intersections" are null** (tex 1008–1011): near a point `x₀` where the cone measure is
in a chart a finite sum of Haar measures of complexified subspaces `V j`, the points whose rows lie
in a subspace `Q` that contains no `V j` are null -/
theorem null_subspace (hP : IsIntegralPeriodManifold d X A) {μ : Measure (unitAreaLocus A)}
    [SFinite μ] {n : ℕ} (hn : 1 ≤ n) {e : OpenPartialHomeomorph X (PeriodSpace d)}
    (he : e ∈ atlas (PeriodSpace d) X) {x₀ : unitAreaLocus A} {k : ℕ}
    {V : Fin k → Submodule ℝ (Fin d → ℝ)} {U : Set X} {c : Fin k → ℝ≥0∞}
    {μV : (j : Fin k) → Measure (complexifiedSubspace (V j))} (hUo : IsOpen U)
    (hxU : (x₀ : X) ∈ U) (hUe : U ⊆ e.source)
    (hc : ∀ j, c j ≠ 0 ∧ c j ≠ ⊤ ∧ (μV j).IsAddHaarMeasure)
    (hmap : Measure.map e ((homogeneousConeMeasure A n μ).restrict U) =
      ∑ j : Fin k, c j • (Measure.map Subtype.val (μV j)).restrict (e '' U))
    (Q : Submodule ℝ (Fin d → ℝ)) (hQ : ∀ j, ¬ V j ≤ Q) :
    ∃ N ∈ 𝓝 x₀, μ {x | x ∈ N ∧ e (x : X) ∈ complexifiedSubspace Q} = 0 := by
  have hA : IsQuadraticConeScaling A := hP.isQuadraticConeScaling
  have hcs : ContinuousSMul {r : ℝ // 0 < r} X := hA.continuousSMul
  let QC : Set (PeriodSpace d) := complexifiedSubspace Q
  have hQc : IsClosed QC := Submodule.isClosed_of_finiteDimensional _
  let F : Set X := {z | z ∈ U ∧ e z ∈ QC}
  have hFm : MeasurableSet F := by
    have h1 : IsOpen (e.source ∩ e ⁻¹' QCᶜ) := e.isOpen_inter_preimage hQc.isOpen_compl
    have h2 : F = U \ (e.source ∩ e ⁻¹' QCᶜ) := by
      ext z
      constructor
      · rintro ⟨h, h'⟩; exact ⟨h, fun h'' => h''.2 h'⟩
      · rintro ⟨h, h'⟩; exact ⟨h, by_contra fun h'' => h' ⟨hUe h, h''⟩⟩
    rw [h2]; exact hUo.measurableSet.diff h1.measurableSet
  have hF0 : homogeneousConeMeasure A n μ F = 0 := by
    rw [cone_null_iff hUo hUe (fun j => (hc j).1) hmap hFm fun z hz => hz.1]
    intro j
    have := (hc j).2.2
    have h1 : (complexifiedSubspace Q).comap (complexifiedSubspace (V j)).subtype ≠ ⊤ := fun h => by
      refine hQ j fun v hv => ?_
      have h2 : (⟨(v, 0), ⟨hv, (V j).zero_mem⟩⟩ : complexifiedSubspace (V j)) ∈
          (complexifiedSubspace Q).comap (complexifiedSubspace (V j)).subtype := by
        rw [h]; trivial
      exact h2.1
    refine measure_mono_null ?_ (Measure.addHaar_submodule (μV j) _ h1)
    rintro ⟨v, hv⟩ ⟨z, hz, hzv⟩
    simp only at hzv
    show v ∈ complexifiedSubspace Q
    rw [← hzv]; exact hz.2
  -- the cone near `x₀` is linear in the chart
  have h1 : ∀ᶠ q : {r : ℝ // 0 < r} × unitAreaLocus A in 𝓝 (1, x₀),
      e (q.1 • (q.2 : X)) = (q.1 : ℝ) • e q.2 ∧ q.1 • (q.2 : X) ∈ U := by
    have t1 : Tendsto (fun q : {r : ℝ // 0 < r} × unitAreaLocus A => (q.1, (q.2 : X)))
        (𝓝 (1, x₀)) (𝓝 (1, (x₀ : X))) :=
      (continuous_fst.prodMk (continuous_subtypeVal.comp continuous_snd)).tendsto (1, x₀)
    have t2 : Tendsto (fun q : {r : ℝ // 0 < r} × unitAreaLocus A => q.1 • (q.2 : X))
        (𝓝 (1, x₀)) (𝓝 (x₀ : X)) := by
      have h : Continuous fun q : {r : ℝ // 0 < r} × unitAreaLocus A => q.1 • (q.2 : X) :=
        continuous_fst.smul (continuous_subtypeVal.comp continuous_snd)
      have h' := h.tendsto (1, x₀)
      simp only [one_smul] at h'
      exact h'
    exact (t1.eventually (scale_linear_near hP he (hUe hxU))).and
      (t2.eventually (hUo.mem_nhds hxU))
  rw [nhds_prod_eq] at h1
  obtain ⟨I, hI, N, hN, hIN⟩ := Filter.mem_prod_iff.1 h1
  refine ⟨N, hN, ?_⟩
  have h2 : I ×ˢ {x | x ∈ N ∧ e (x : X) ∈ complexifiedSubspace Q} ⊆ radialConeMap A ⁻¹' F := by
    rintro ⟨r, x⟩ ⟨hr, hx, hxQ⟩
    obtain ⟨h3, h4⟩ := hIN (show (r, x) ∈ I ×ˢ N from ⟨hr, hx⟩)
    refine ⟨h4, ?_⟩
    show e (r • (x : X)) ∈ complexifiedSubspace Q
    rw [h3]
    exact Submodule.smul_mem _ _ hxQ
  have h3 : ((radialWeightMeasure n).prod μ) (radialConeMap A ⁻¹' F) = 0 := by
    have hcm : Continuous (radialConeMap A) := (radialConeHomeomorph A).continuous
    rwa [homogeneousConeMeasure, Measure.map_apply hcm.measurable hFm] at hF0
  have h4 := measure_mono_null h2 h3
  rw [Measure.prod_prod, mul_eq_zero] at h4
  exact h4.resolve_left (radial_ne_zero hn hI)

end Period

section Sheets

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)}

include hS in
/-- the points near `pr p` whose rows lie in the developed row space are multiples of points of the
sheet through `p` (tex 766–769) -/
theorem mem_sheet_near {V : VModel} {Mt : Type} [TopologicalSpace Mt] {pr : Mt → unitAreaLocus A}
    (hpr : Continuous pr) {dev : Mt → (Fin V.dV → ℝ) × (Fin V.dV → ℝ)}
    (harea : ∀ p, V.Ωf (dev p).1 (dev p).2 = 1)
    (hloc : IsLocalHomeomorph fun p : Mt =>
      (⟨dev p, harea p⟩ : {q : (Fin V.dV → ℝ) × (Fin V.dV → ℝ) // V.Ωf q.1 q.2 = 1}))
    (p : Mt) {e : OpenPartialHomeomorph X (PeriodSpace (abelianPeriodDim g m))}
    (he : e ∈ atlas (PeriodSpace (abelianPeriodDim g m)) X) (hxe : (pr p : X) ∈ e.source)
    {ι : (Fin V.dV → ℝ) →ₗ[ℝ] (Fin (abelianPeriodDim g m) → ℝ)} (hinj : Function.Injective ι)
    (hι : ∀ᶠ q in 𝓝 p, e (pr q : X) = (ι (dev q).1, ι (dev q).2)) {O : Set Mt} (hO : O ∈ 𝓝 p) :
    ∀ᶠ z in 𝓝 (pr p : X), e z ∈ complexifiedSubspace (LinearMap.range ι) →
      ∃ r : {r : ℝ // 0 < r}, ∃ q ∈ O, z = r • (pr q : X) := by
  have hP := hS.periodManifold
  have hQ : IsQuadraticConeScaling A := hP.isQuadraticConeScaling
  have hcs : ContinuousSMul {r : ℝ // 0 < r} X := hQ.continuousSMul
  let W := {q : (Fin V.dV → ℝ) × (Fin V.dV → ℝ) // V.Ωf q.1 q.2 = 1}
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
  let ab : X → (Fin V.dV → ℝ) × (Fin V.dV → ℝ) := fun z => (ιl (e z).1, ιl (e z).2)
  have hex : ab (pr p) = dev p := by
    simp only [ab, hι.self_of_nhds, hl]
  have hec : ContinuousAt (fun z : X => e z) (pr p : X) := e.continuousAt hxe
  have habc : ContinuousAt ab (pr p : X) :=
    (hlc.continuousAt.comp (continuous_fst.continuousAt.comp hec)).prodMk
      (hlc.continuousAt.comp (continuous_snd.continuousAt.comp hec))
  let s : X → ℝ := fun z => V.Ωf (ab z).1 (ab z).2
  have hsx : s (pr p) = 1 := by simp only [s, hex]; exact harea p
  have hsc : ContinuousAt s (pr p : X) := (continuous_Ωf V).continuousAt.comp habc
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
  have hrr : r * r = V.Ωf a b := by
    rw [hr, Real.mul_self_sqrt hsz.le]; simp only [s, hab]
  have hw : V.Ωf (r⁻¹ • a) (r⁻¹ • b) = 1 := by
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
theorem ae_map_nhds (hμ : IsAffineInvariantMeasure (abelianPeriodDim g m) A μ) {V : VModel}
    {Mt : Type} [TopologicalSpace Mt] [SecondCountableTopology Mt] {pr : Mt → unitAreaLocus A}
    (hpr : Continuous pr) (hmem : ∀ p, pr p ∈ μ.support) (hsurj : ∀ x ∈ μ.support, ∃ p, pr p = x)
    {dev : Mt → (Fin V.dV → ℝ) × (Fin V.dV → ℝ)} (harea : ∀ p, V.Ωf (dev p).1 (dev p).2 = 1)
    (hloc : IsLocalHomeomorph fun p : Mt =>
      (⟨dev p, harea p⟩ : {q : (Fin V.dV → ℝ) × (Fin V.dV → ℝ) // V.Ωf q.1 q.2 = 1}))
    (hchart : ∀ p : Mt, ∀ e ∈ atlas (PeriodSpace (abelianPeriodDim g m)) X,
      (pr p : X) ∈ e.source → ∃ ι : (Fin V.dV → ℝ) →ₗ[ℝ] (Fin (abelianPeriodDim g m) → ℝ),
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
  have hdim : n ≤ V.dV := by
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

end Sheets

end Sat18Com
end RationalBilliards
