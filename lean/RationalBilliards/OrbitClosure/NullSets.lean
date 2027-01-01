/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.OrbitClosure.OneBranchAlmostEverywhere

/-!
# Null sets of the affine measure do not depend on the choice of the lift

Paper v14, tex 752–755: "Local computations are carried out on a finite manifold cover of `M` given
by a normal torsion-free level structure with labelled zeros; measures on `M` are lifted to it by
counting sheets with orbifold multiplicity."  A point of the stratum has several points of the level
cover over it.  Here: a set of the level cover that is null for the affine measure `μ` stays null if
one adds all points of the support of `μ` with the same image in the stratum.  Two points with the
same image are identified, together with their neighbourhoods, by a linear bijection of the period
charts (`Sat22M.near_iso`), and `μ` is near a point with one branch equivalent to Lebesgue measure
of the row space.

* `null_near`: near a point of the marked cover, a set of points with rows in the row space is null
  for the cone over `μ` exactly when its image in the chart is null for Lebesgue measure on the row
  space;
* `pos_nhds`: the image of a neighbourhood in the marked cover is not null;
* **`ae_partner`**: if `P x` holds for `μ`-almost every `x`, then for `μ`-almost every `x` it holds
  for every point of the support with the same image in the stratum as `x`.
-/

open Set Filter Topology Metric MeasureTheory Dynamics
open scoped ENNReal MatrixGroups Matrix Dynamics

namespace RationalBilliards
namespace Sat22M

open Sec13 Moduli Sat19Com Sat20U Sat21 Thm18 CoverProper

set_option linter.unusedSectionVars false

/-- a Borel set in a chart, over an open part of the domain -/
lemma measurableSet_chart {α β : Type*} [TopologicalSpace α] [MeasurableSpace α] [BorelSpace α]
    [TopologicalSpace β] [MeasurableSpace β] [BorelSpace β] {f : α → β} {U : Set α}
    (hU : IsOpen U) (hf : ContinuousOn f U) {S : Set β} (hS : MeasurableSet S) :
    MeasurableSet (U ∩ f ⁻¹' S) := by
  have h1 : Measurable (U.domRestrict f) :=
    (continuousOn_iff_continuous_domRestrict.1 hf).measurable
  have h2 := hU.measurableSet.subtype_image (h1 hS)
  convert h2 using 1
  ext x
  exact ⟨fun h => ⟨⟨x, h.1⟩, h.2, rfl⟩, by rintro ⟨w, hw, rfl⟩; exact ⟨w.2, hw⟩⟩

/-- a linear bijection between two subspaces identifies the null sets of Lebesgue measure -/
lemma haar_null {d : ℕ} (T : (Fin d → ℝ) ≃ₗ[ℝ] (Fin d → ℝ)) {R R' : Submodule ℝ (Fin d → ℝ)}
    (hT : ∀ v, v ∈ R ↔ T v ∈ R') (ρ : Measure (complexifiedSubspace R)) [ρ.IsAddHaarMeasure]
    (ρ' : Measure (complexifiedSubspace R')) [ρ'.IsAddHaarMeasure] {S : Set (PeriodSpace d)}
    (h : ρ' {v | (v : PeriodSpace d) ∈ S} = 0) :
    ρ {v | pm T (v : PeriodSpace d) ∈ S} = 0 := by
  let L₀ : complexifiedSubspace R →ₗ[ℝ] complexifiedSubspace R' :=
    ((T.toLinearMap.prodMap T.toLinearMap).domRestrict (complexifiedSubspace R)).codRestrict _
      fun v => ⟨(hT _).1 v.2.1, (hT _).1 v.2.2⟩
  have hinj : Function.Injective L₀ := fun a b hab => by
    have h1 : pm T (a : PeriodSpace d) = pm T (b : PeriodSpace d) := congrArg Subtype.val hab
    exact Subtype.ext (pm_injective T h1)
  have hsurj : Function.Surjective L₀ := by
    rintro ⟨⟨w₁, w₂⟩, h1, h2⟩
    refine ⟨⟨(T.symm w₁, T.symm w₂), (hT _).2 (by simpa using h1), (hT _).2 (by simpa using h2)⟩,
      Subtype.ext (Prod.ext (T.apply_symm_apply w₁) (T.apply_symm_apply w₂))⟩
  let L : complexifiedSubspace R ≃L[ℝ] complexifiedSubspace R' :=
    (LinearEquiv.ofBijective L₀ ⟨hinj, hsurj⟩).toContinuousLinearEquiv
  have hL : (ρ.map L).IsAddHaarMeasure := L.isAddHaarMeasure_map ρ
  have h1 : (ρ.map L) {v | (v : PeriodSpace d) ∈ S} = 0 :=
    Measure.absolutelyContinuous_isAddHaarMeasure (ρ.map L) ρ' h
  have h2 := (L.toHomeomorph.toMeasurableEquiv.map_apply (μ := ρ)
    {v : complexifiedSubspace R' | (v : PeriodSpace d) ∈ S}).symm.trans h1
  exact h2

variable {g m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X] [MulAction SL(2, ℝ) X]
  [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ} [hS : IsAbelianStratum g κ A]
  {𝔐 : SurfaceModel g κ A} {μ : Measure (unitAreaLocus A)} {G : DevCover (g := g) (κ := κ) μ}

/-- the cone over a null set is null -/
lemma cone_null [IsQuadraticConeScaling A] [SFinite μ] {n : ℕ} {B : Set (unitAreaLocus A)}
    (hB : MeasurableSet B) (h : μ B = 0) :
    MeasurableSet (radialConeMap A '' (univ ×ˢ B)) ∧
      homogeneousConeMeasure A n μ (radialConeMap A '' (univ ×ˢ B)) = 0 := by
  have hm : MeasurableSet (radialConeMap A '' (univ ×ˢ B)) :=
    (radialConeHomeomorph A).toMeasurableEquiv.measurableSet_image.2 (MeasurableSet.univ.prod hB)
  refine ⟨hm, ?_⟩
  have hcm : Continuous (radialConeMap A) := (radialConeHomeomorph A).continuous
  have h1 : radialConeMap A ⁻¹' (radialConeMap A '' (univ ×ˢ B)) = univ ×ˢ B :=
    preimage_image_eq _ (radialConeHomeomorph A).injective
  rw [homogeneousConeMeasure, Measure.map_apply hcm.measurable hm, h1, Measure.prod_prod, h,
    mul_zero]

/-- a set whose cone near `x₀` is null is null near `x₀` -/
lemma null_of_cone [IsQuadraticConeScaling A] [SFinite μ] {n : ℕ} (hn : 1 ≤ n) {F : Set X}
    (hF : MeasurableSet F) (h : homogeneousConeMeasure A n μ F = 0) {x₀ : unitAreaLocus A}
    {S : Set (unitAreaLocus A)} (hS' : ∀ᶠ q : {r : ℝ // 0 < r} × unitAreaLocus A in 𝓝 (1, x₀),
      q.2 ∈ S → q.1 • (q.2 : X) ∈ F) : ∃ N ∈ 𝓝 x₀, μ (N ∩ S) = 0 := by
  rw [nhds_prod_eq] at hS'
  obtain ⟨I, hI, N, hN, hIN⟩ := Filter.mem_prod_iff.1 hS'
  refine ⟨N, hN, ?_⟩
  have hcm : Continuous (radialConeMap A) := (radialConeHomeomorph A).continuous
  rw [homogeneousConeMeasure, Measure.map_apply hcm.measurable hF] at h
  have h2 : I ×ˢ (N ∩ S) ⊆ radialConeMap A ⁻¹' F := by
    rintro ⟨r, x⟩ ⟨hr, hx, hxS⟩
    exact hIN (show (r, x) ∈ I ×ˢ N from ⟨hr, hx⟩) hxS
  have h4 := measure_mono_null h2 h
  rw [Measure.prod_prod, mul_eq_zero] at h4
  exact h4.resolve_left (Sat18Com.radial_ne_zero hn hI)

/-- (D) the affine structure of `μ` near the points of its support, with cone dimension `2 n`
([EMM15, Definition 1.1], the clause of `IsAffineInvariantMeasure`) -/
def Loc (A : X → ℝ) (μ : Measure (unitAreaLocus A)) (n : ℕ) : Prop :=
  ∀ w ∈ radialConeMap A '' (univ ×ˢ μ.support),
    ∃ e ∈ atlas (PeriodSpace (abelianPeriodDim g m)) X, w ∈ e.source ∧
      ∃ (k : ℕ) (V : Fin k → Submodule ℝ (Fin (abelianPeriodDim g m) → ℝ)) (U : Set X)
        (c : Fin k → ℝ≥0∞) (μV : (j : Fin k) → Measure (complexifiedSubspace (V j))),
        0 < k ∧ (∀ j, Module.finrank ℝ (V j) = n) ∧ IsOpen U ∧ w ∈ U ∧ U ⊆ e.source ∧
        (∀ j, c j ≠ 0 ∧ c j ≠ ⊤ ∧ (μV j).IsAddHaarMeasure) ∧
        e '' (U ∩ radialConeMap A '' (univ ×ˢ μ.support)) =
          e '' U ∩ ⋃ j : Fin k, (complexifiedSubspace (V j) : Set (PeriodSpace _)) ∧
        Measure.map e ((homogeneousConeMeasure A n μ).restrict U) =
          ∑ j : Fin k, c j • (Measure.map Subtype.val (μV j)).restrict (e '' U)

lemma mem_coneSupp (r : G.Mt) : (G.pr r : X) ∈ radialConeMap A '' (univ ×ˢ μ.support) :=
  ⟨(1, G.pr r), ⟨trivial, G.pr_mem r⟩, one_smul _ _⟩

/-- the row space has at least the dimension of the branches -/
lemma dim_le [IsProbabilityMeasure μ] (G : DevCover (g := g) (κ := κ) μ) {n : ℕ} (hn : 1 ≤ n)
    (hloc : Loc (g := g) (m := m) A μ n) : n ≤ G.V.dV := by
  by_contra hlt
  push Not at hlt
  have hnull : ∀ p : G.Mt, ∃ O ∈ 𝓝 p, μ (G.pr '' O) = 0 := by
    intro p
    obtain ⟨e, he, hxe, k, W, U, c, μW, -, hfr, hUo, hxU, hUe, hc, -, hmap⟩ :=
      hloc _ (mem_coneSupp p)
    obtain ⟨ι, hι, hev⟩ := G.chart p e he hxe
    obtain ⟨N, hN, hN0⟩ := Sat18Com.null_subspace hS.periodManifold hn he hUo hxU hUe hc hmap
      (LinearMap.range ι) fun j hj => by
        have h1 := Submodule.finrank_mono hj
        have h2 := LinearMap.finrank_range_le ι
        rw [hfr] at h1
        rw [Module.finrank_fin_fun] at h2
        omega
    refine ⟨_, Filter.inter_mem hev (G.pr_cont.continuousAt.preimage_mem_nhds hN), ?_⟩
    refine measure_mono_null ?_ hN0
    rintro _ ⟨q, ⟨hq1, hq2⟩, rfl⟩
    refine ⟨hq2, ?_⟩
    rw [show e (G.pr q : X) = _ from hq1]
    exact ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩
  choose O hO hO0 using hnull
  obtain ⟨T, hTc, hT⟩ := TopologicalSpace.countable_cover_nhds hO
  have h1 : μ μ.support = 0 := by
    refine measure_mono_null (t := ⋃ p ∈ T, G.pr '' O p) (fun x hx => ?_)
      ((measure_biUnion_null_iff hTc).2 fun p _ => hO0 p)
    obtain ⟨p, rfl⟩ := G.pr_surj x hx
    obtain ⟨q, hq, hpq⟩ := mem_iUnion₂.1 (hT.symm.subset (mem_univ p))
    exact mem_iUnion₂.2 ⟨q, hq, p, hpq, rfl⟩
  have h2 : μ univ = 0 := by
    rw [← union_compl_self μ.support]
    exact measure_union_null h1 Measure.measure_compl_support
  rw [measure_univ] at h2
  exact one_ne_zero h2

/-- **near a point of the marked cover the cone over `μ`, on the points with rows in the row space,
has the null sets of Lebesgue measure on the row space** (tex 766–769) -/
theorem null_near [IsProbabilityMeasure μ] {n : ℕ} (hn : 1 ≤ n)
    (hloc : Loc (g := g) (m := m) A μ n) (p : G.Mt) :
    ∃ e ∈ atlas (PeriodSpace (abelianPeriodDim g m)) X, (G.pr p : X) ∈ e.source ∧
    ∃ ι : (Fin G.V.dV → ℝ) →ₗ[ℝ] (Fin (abelianPeriodDim g m) → ℝ), Function.Injective ι ∧
      (∀ᶠ q in 𝓝 p, e (G.pr q : X) = (ι (G.dev q).1, ι (G.dev q).2)) ∧
    ∃ (R : Submodule ℝ (Fin (abelianPeriodDim g m) → ℝ)) (ρ : Measure (complexifiedSubspace R))
      (U : Set X), R = LinearMap.range ι ∧ ρ.IsAddHaarMeasure ∧ IsOpen U ∧ (G.pr p : X) ∈ U ∧
      U ⊆ e.source ∧ ∀ F : Set X, MeasurableSet F → F ⊆ U →
        (∀ z ∈ F, e z ∈ complexifiedSubspace R) →
        (homogeneousConeMeasure A n μ F = 0 ↔ ρ {v | (v : PeriodSpace _) ∈ e '' F} = 0) := by
  have hd := dim_le G hn hloc
  obtain ⟨e, he, hx, k, V, U, c, μW, hk, hfr, hUo, hxU, hUe, hc, himg, hmap⟩ :=
    hloc _ (mem_coneSupp p)
  obtain ⟨ι, hιi, hι⟩ := G.chart p _ he hx
  have hpr : Tendsto (fun r : G.Mt => (G.pr r : X)) (𝓝 p) (𝓝 (G.pr p : X)) :=
    (continuous_subtypeVal.comp G.pr_cont).tendsto p
  obtain ⟨i, hi⟩ : ∃ i, LinearMap.range ι ≤ V i := by
    obtain ⟨i, hi⟩ := exists_top (G := G) (p := p) (V := fun j => (V j).comap ι) (by
      filter_upwards [hι, hpr.eventually (hUo.mem_nhds hxU)] with r a1 a2
      have h1 : e (G.pr r : X) ∈ e '' (U ∩ radialConeMap A '' (univ ×ˢ μ.support)) :=
        ⟨_, ⟨a2, mem_coneSupp r⟩, rfl⟩
      rw [himg] at h1
      obtain ⟨j, hj⟩ := mem_iUnion.1 h1.2
      rw [a1] at hj
      exact ⟨j, hj.1, hj.2⟩)
    refine ⟨i, ?_⟩
    rintro _ ⟨v, rfl⟩
    have h1 : v ∈ (V i).comap ι := by rw [show (V i).comap ι = ⊤ from hi]; trivial
    exact h1
  have hEq : LinearMap.range ι = V i := Submodule.eq_of_le_of_finrank_le hi (by
    rw [hfr, LinearMap.finrank_range_of_inj hιi, Module.finrank_fin_fun]; exact hd)
  refine ⟨e, he, hx, ι, hιi, hι, V i, μW i, U, hEq.symm, (hc i).2.2, hUo, hxU, hUe,
    fun F hF hFU hFV => ?_⟩
  rw [Sat15.cone_null_iff hUo hUe (fun j => (hc j).1) hmap hF hFU]
  refine ⟨fun h => h i, fun h j => ?_⟩
  by_cases hij : V i ≤ V j
  · have h1 : V i = V j := Submodule.eq_of_le_of_finrank_eq hij (by rw [hfr, hfr])
    have h2 := (hc j).2.2
    have h3 := (hc i).2.2
    have h4 := haar_null (LinearEquiv.refl ℝ _) (R := V j) (R' := V i)
      (fun v => by rw [h1]; rfl) (μW j) (μW i) h
    exact h4
  · have h2 := (hc j).2.2
    have h1 : (complexifiedSubspace (V i)).comap (complexifiedSubspace (V j)).subtype ≠ ⊤ :=
      fun h => by
        refine hij (Submodule.eq_of_le_of_finrank_eq (fun v hv => ?_) (by rw [hfr, hfr])).symm.le
        have h2 : (⟨(v, 0), ⟨hv, (V j).zero_mem⟩⟩ : complexifiedSubspace (V j)) ∈
            (complexifiedSubspace (V i)).comap (complexifiedSubspace (V j)).subtype := by
          rw [h]; trivial
        exact h2.1
    refine measure_mono_null ?_ (Measure.addHaar_submodule (μW j) _ h1)
    rintro ⟨v, hv⟩ ⟨z, hz, hzv⟩
    simp only at hzv
    show v ∈ complexifiedSubspace (V i)
    rw [← hzv]; exact hFV z hz

/-- **the image of a neighbourhood in the marked cover is not null** -/
theorem pos_nhds (G : DevCover (g := g) (κ := κ) μ)
    (hμ : IsAffineInvariantMeasure (abelianPeriodDim g m) A μ) (p : G.Mt) {O : Set G.Mt}
    (hO : O ∈ 𝓝 p) : μ (G.pr '' O) ≠ 0 := by
  have hQ : IsQuadraticConeScaling A := hS.periodManifold.isQuadraticConeScaling
  have hprob := hμ.isProbabilityMeasure
  obtain ⟨-, -, -, -, n, hn, -, hloc⟩ := hμ
  intro h0
  obtain ⟨e, he, hx, ι, hιi, hι, R, ρ, U, rfl, hρ, hUo, hxU, hUe, hnull⟩ := null_near hn hloc p
  have hsh := Sat19Br.mem_sheet_near (κ := κ) G.pr_cont G.dev_area G.dev_local p he hx hιi hι hO
  obtain ⟨N, hN, hNo, hxN⟩ := mem_nhds_iff.1 (Filter.inter_mem hsh (hUo.mem_nhds hxU))
  have hNe : N ⊆ e.source := fun z hz => hUe (hN hz).2
  have hxι : e (G.pr p : X) ∈ complexifiedSubspace (LinearMap.range ι) := by
    rw [hι.self_of_nhds]; exact ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩
  set QC : Set (PeriodSpace (abelianPeriodDim g m)) :=
    (complexifiedSubspace (LinearMap.range ι) : Set (PeriodSpace (abelianPeriodDim g m)))
  have hQc : IsClosed QC := Submodule.isClosed_of_finiteDimensional _
  have hFm : MeasurableSet (N ∩ e ⁻¹' QC) :=
    measurableSet_chart hNo (e.continuousOn.mono hNe) hQc.measurableSet
  have hB0 : μ (toMeasurable μ (G.pr '' O)) = 0 := by rw [measure_toMeasurable, h0]
  have h1 := (hnull _ hFm (fun z hz => (hN hz.1).2) fun z hz => hz.2).1
    (measure_mono_null (fun z hz => ?_) (cone_null (n := n) (measurableSet_toMeasurable _ _) hB0).2)
  · have h2 : IsOpen (Subtype.val ⁻¹' (e '' N) :
        Set (complexifiedSubspace (LinearMap.range ι))) :=
      (e.isOpen_image_of_subset_source hNo hNe).preimage continuous_subtypeVal
    refine (h2.measure_pos ρ ⟨⟨e (G.pr p : X), hxι⟩, ⟨_, hxN, rfl⟩⟩).ne' (measure_mono_null ?_ h1)
    rintro ⟨v, hv⟩ ⟨z, hz, hzv⟩
    exact ⟨z, ⟨hz, by show e z ∈ QC; rw [hzv]; exact hv⟩, hzv⟩
  · obtain ⟨r, q, hq, hzq⟩ := (hN hz.1).1 hz.2
    exact ⟨(r, G.pr q), ⟨trivial, subset_toMeasurable _ _ ⟨q, hq, rfl⟩⟩, hzq.symm⟩

/-- near a pair of points of the marked cover, the points over which the second one meets a null set
are null -/
theorem near_partner_null (hμ : IsAffineInvariantMeasure (abelianPeriodDim g m) A μ)
    (H : 𝔐.CoverGeom) {B : Set (unitAreaLocus A)} (hBm : MeasurableSet B) (hB0 : μ B = 0)
    (p q : G.Mt) : ∃ O ∈ 𝓝 p, ∃ W ∈ 𝓝 q, μ (G.pr '' {p' | p' ∈ O ∧ ∃ q' ∈ W,
      F 𝔐 G q' = F 𝔐 G p' ∧ G.pr q' ∈ B}) = 0 := by
  have hP := hS.periodManifold
  have hQ : IsQuadraticConeScaling A := hP.isQuadraticConeScaling
  have hcs : ContinuousSMul {r : ℝ // 0 < r} X := hQ.continuousSMul
  have hprob := hμ.isProbabilityMeasure
  obtain ⟨-, -, -, -, n, hn, -, hloc⟩ := hμ
  obtain ⟨e, he, hx, ι, hιi, hι, R, ρ, U, hR, hρ, hUo, hxU, hUe, hnull⟩ := null_near hn hloc p
  obtain ⟨e', he', hy, ι', hι'i, hι', R', ρ', U', hR', hρ', hUo', hyU, hUe', hnull'⟩ :=
    null_near hn hloc q
  obtain ⟨𝒯, hfin, hgood, hlist⟩ := near_iso H he hx he' hy
  have hpr : Tendsto (fun r : G.Mt => (G.pr r : X)) (𝓝 p) (𝓝 (G.pr p : X)) :=
    (continuous_subtypeVal.comp G.pr_cont).tendsto p
  have h1 : Tendsto (fun r : G.Mt × G.Mt => r.1) (𝓝 (p, q)) (𝓝 p) := continuous_fst.tendsto _
  have h2 : Tendsto (fun r : G.Mt × G.Mt => r.2) (𝓝 (p, q)) (𝓝 q) := continuous_snd.tendsto _
  obtain ⟨hCm, hC0⟩ := cone_null (n := n) hBm hB0
  set BX : Set X := radialConeMap A '' (univ ×ˢ B) with hBX
  -- one map of the list
  have key : ∀ T ∈ 𝒯, ∃ S : Set (unitAreaLocus A), μ S = 0 ∧
      ∀ᶠ r : G.Mt × G.Mt in 𝓝 (p, q), e' (G.pr r.2 : X) = pm T (e (G.pr r.1 : X)) →
        G.pr r.2 ∈ B → G.pr r.1 ∈ S := by
    intro T hT
    by_cases hW : ∀ v, T (ι v) ∈ LinearMap.range ι'
    · obtain ⟨ht1, ht2⟩ := (hgood T hT).tendsto hx hy
      have hRR : ∀ v, v ∈ R ↔ T v ∈ R' := fun v => by
        rw [hR, hR']
        refine ⟨?_, ?_⟩
        · rintro ⟨w, rfl⟩; exact hW w
        · rintro ⟨w, hw⟩
          have := range_symm (G := G) (G' := G) rfl hιi hι'i hW w
          rwa [hw, T.symm_apply_apply] at this
      set QC : Set (PeriodSpace (abelianPeriodDim g m)) :=
        (complexifiedSubspace R : Set (PeriodSpace (abelianPeriodDim g m))) with hQC
      set QC' : Set (PeriodSpace (abelianPeriodDim g m)) :=
        (complexifiedSubspace R' : Set (PeriodSpace (abelianPeriodDim g m))) with hQC'
      have hQm : MeasurableSet QC := (Submodule.isClosed_of_finiteDimensional _).measurableSet
      have hQm' : MeasurableSet QC' := (Submodule.isClosed_of_finiteDimensional _).measurableSet
      set F' : Set X := BX ∩ (U' ∩ e' ⁻¹' QC') with hF'
      have hFm' : MeasurableSet F' :=
        hCm.inter (measurableSet_chart hUo' (e'.continuousOn.mono hUe') hQm')
      have hF0' := (hnull' F' hFm' (fun z hz => hz.2.1) fun z hz => hz.2.2).1
        (measure_mono_null inter_subset_left hC0)
      have h3 := haar_null T hRR ρ ρ' hF0'
      have hem : MeasurableSet (e' '' F') :=
        Sat15.measurableSet_chart_image e' hFm' fun z hz => hUe' hz.2.1
      set F₀ : Set X := U ∩ e ⁻¹' (QC ∩ pm T ⁻¹' (e' '' F')) with hF₀
      have hFm : MeasurableSet F₀ := measurableSet_chart hUo (e.continuousOn.mono hUe)
        (hQm.inter ((continuous_pm T).measurable hem))
      have hF0 : homogeneousConeMeasure A n μ F₀ = 0 := by
        refine (hnull F₀ hFm (fun z hz => hz.1) fun z hz => hz.2.1).2 (measure_mono_null ?_ h3)
        rintro v ⟨z, hz, hzv⟩
        show pm T (v : PeriodSpace _) ∈ e' '' F'
        rw [← hzv]; exact hz.2.2
      let S : Set (unitAreaLocus A) := {x | e (x : X) ∈ QC ∧
        ∃ y ∈ B, e' (y : X) = pm T (e (x : X)) ∧ (y : X) = e'.symm (pm T (e (x : X)))}
      obtain ⟨N, hN, hN0⟩ := null_of_cone (S := S) hn hFm hF0 (x₀ := G.pr p) (by
        have t1 : Tendsto (fun s : {r : ℝ // 0 < r} × unitAreaLocus A => (s.1, (s.2 : X)))
            (𝓝 (1, G.pr p)) (𝓝 (1, (G.pr p : X))) :=
          (continuous_fst.prodMk (continuous_subtypeVal.comp continuous_snd)).tendsto (1, G.pr p)
        have t0 : ∀ z : X, Tendsto (fun s : {r : ℝ // 0 < r} × X => s.1 • s.2)
            (𝓝 (1, z)) (𝓝 z) := fun z => by
          have h := (continuous_smul (M := {r : ℝ // 0 < r}) (X := X)).tendsto (1, z)
          simpa using h
        have t2 : Tendsto (fun s : {r : ℝ // 0 < r} × X => (s.1, e'.symm (pm T (e s.2))))
            (𝓝 (1, (G.pr p : X))) (𝓝 (1, (G.pr q : X))) := by
          rw [nhds_prod_eq, nhds_prod_eq]; exact tendsto_id.prodMap ht1
        filter_upwards [t1.eventually (Sat7.scale_linear_near hP he hx),
          t1.eventually ((t0 _).eventually (hUo.mem_nhds hxU)),
          t1.eventually (t2.eventually (Sat7.scale_linear_near hP he' hy)),
          t1.eventually (t2.eventually ((t0 _).eventually (hUo'.mem_nhds hyU)))]
          with s a1 a2 a3 a4
        rintro ⟨b1, y, b2, b3, b4⟩
        rw [← b4] at a3 a4
        have hpT : pm T (e (s.1 • (s.2 : X))) = e' (s.1 • (y : X)) := by
          rw [a1, a3, b3]
          exact Prod.ext (map_smul T _ _) (map_smul T _ _)
        have b5 : e (s.1 • (s.2 : X)) ∈ QC := by
          rw [a1]; exact Submodule.smul_mem _ _ b1
        refine ⟨a2, b5, ?_⟩
        show pm T (e (s.1 • (s.2 : X))) ∈ e' '' F'
        rw [hpT]
        refine ⟨_, ⟨⟨(s.1, y), ⟨trivial, b2⟩, rfl⟩, a4, ?_⟩, rfl⟩
        show e' (s.1 • (y : X)) ∈ QC'
        rw [← hpT]
        exact ⟨(hRR _).1 b5.1, (hRR _).1 b5.2⟩)
      refine ⟨_, hN0, ?_⟩
      filter_upwards [h1.eventually hι, h1.eventually (G.pr_cont.continuousAt.preimage_mem_nhds hN),
        h2.eventually (((continuous_subtypeVal.comp G.pr_cont).tendsto q).eventually
          (e'.open_source.mem_nhds hy))] with r a1 a2 a3 h hB
      refine ⟨a2, ?_, G.pr r.2, hB, h, ?_⟩
      · show e (G.pr r.1 : X) ∈ QC
        rw [a1, hQC, hR]; exact ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩
      · rw [← h]; exact (e'.left_inv a3).symm
    · -- the points that `T` carries into the row space at `q` lie in a proper subspace
      set Q := R ⊓ (LinearMap.range ι').comap T.toLinearMap with hQd
      have hQm : MeasurableSet
          (complexifiedSubspace Q : Set (PeriodSpace (abelianPeriodDim g m))) :=
        (Submodule.isClosed_of_finiteDimensional _).measurableSet
      have hFm : MeasurableSet
          (U ∩ e ⁻¹' (complexifiedSubspace Q : Set (PeriodSpace (abelianPeriodDim g m)))) :=
        measurableSet_chart hUo (e.continuousOn.mono hUe) hQm
      have hF0 : homogeneousConeMeasure A n μ
          (U ∩ e ⁻¹' (complexifiedSubspace Q : Set (PeriodSpace (abelianPeriodDim g m)))) = 0 := by
        refine (hnull _ hFm (fun z hz => hz.1) fun z hz => ⟨hz.2.1.1, hz.2.2.1⟩).2 ?_
        have h3 : (complexifiedSubspace Q).comap (complexifiedSubspace R).subtype ≠ ⊤ :=
          fun h => by
            refine hW fun v => ?_
            have hv : ι v ∈ R := by rw [hR]; exact ⟨v, rfl⟩
            have h4 : (⟨(ι v, 0), ⟨hv, R.zero_mem⟩⟩ : complexifiedSubspace R) ∈
                (complexifiedSubspace Q).comap (complexifiedSubspace R).subtype := by
              rw [h]; trivial
            exact h4.1.2
        refine measure_mono_null ?_ (Measure.addHaar_submodule ρ _ h3)
        rintro v ⟨z, hz, hzv⟩
        show (v : PeriodSpace _) ∈ complexifiedSubspace Q
        rw [← hzv]; exact hz.2
      obtain ⟨N, hN, hN0⟩ := null_of_cone (S := {x | e (x : X) ∈ complexifiedSubspace Q}) hn hFm
        hF0 (x₀ := G.pr p) (by
          have t1 : Tendsto (fun s : {r : ℝ // 0 < r} × unitAreaLocus A => (s.1, (s.2 : X)))
              (𝓝 (1, G.pr p)) (𝓝 (1, (G.pr p : X))) :=
            (continuous_fst.prodMk (continuous_subtypeVal.comp continuous_snd)).tendsto (1, G.pr p)
          have t0 : Tendsto (fun s : {r : ℝ // 0 < r} × X => s.1 • s.2)
              (𝓝 (1, (G.pr p : X))) (𝓝 (G.pr p : X)) := by
            have h := (continuous_smul (M := {r : ℝ // 0 < r}) (X := X)).tendsto (1, (G.pr p : X))
            simpa using h
          filter_upwards [t1.eventually (Sat7.scale_linear_near hP he hx),
            t1.eventually (t0.eventually (hUo.mem_nhds hxU))] with s a1 a2 hs
          refine ⟨a2, ?_⟩
          show e (s.1 • (s.2 : X)) ∈ complexifiedSubspace Q
          rw [a1]; exact Submodule.smul_mem _ _ hs)
      refine ⟨_, hN0, ?_⟩
      filter_upwards [h1.eventually hι, h2.eventually hι',
        h1.eventually (G.pr_cont.continuousAt.preimage_mem_nhds hN)] with r a1 a2 a3 h _
      refine ⟨a3, ?_⟩
      show e (G.pr r.1 : X) ∈ complexifiedSubspace Q
      rw [a2] at h
      rw [a1] at h ⊢
      have hι2 : ∀ v, ι v ∈ R := fun v => by rw [hR]; exact ⟨v, rfl⟩
      exact ⟨⟨hι2 _, ⟨_, congrArg Prod.fst h⟩⟩, ⟨hι2 _, ⟨_, congrArg Prod.snd h⟩⟩⟩
  choose! S hS0 hSB using key
  have h3 : Tendsto (fun r : G.Mt × G.Mt => (G.pr r.1, G.pr r.2)) (𝓝 (p, q))
      (𝓝 (G.pr p, G.pr q)) :=
    ((G.pr_cont.comp continuous_fst).prodMk (G.pr_cont.comp continuous_snd)).tendsto _
  have h4 : ∀ᶠ r : G.Mt × G.Mt in 𝓝 (p, q), F 𝔐 G r.2 = F 𝔐 G r.1 → G.pr r.2 ∈ B →
      G.pr r.1 ∈ ⋃ T ∈ 𝒯, S T := by
    filter_upwards [h3.eventually hlist, (eventually_all_finite hfin).2 hSB] with r a1 a2 h hB
    obtain ⟨T, hT, h5⟩ := a1 ((uproj_eq_iff 𝔐).1 h.symm)
    exact mem_iUnion₂.2 ⟨T, hT, a2 T hT h5 hB⟩
  rw [nhds_prod_eq] at h4
  obtain ⟨P, hP', Q, hQ', hPQ⟩ := Filter.eventually_prod_iff.1 h4
  refine ⟨_, hP', _, hQ', measure_mono_null ?_ ((measure_biUnion_null_iff hfin.countable).2 hS0)⟩
  rintro _ ⟨p', ⟨a1, q', a2, a3, a4⟩, rfl⟩
  exact hPQ a1 a2 a3 a4

/-- **a property of `μ`-almost every point holds for all points with the same image in the
stratum**: if `P x` holds for `μ`-almost every `x`, then for `μ`-almost every `x` it holds for every
point `y` of the support of `μ` that is the same surface as `x`, with other names of the zeros and
another level structure -/
theorem ae_partner (hμ : IsAffineInvariantMeasure (abelianPeriodDim g m) A μ) (H : 𝔐.CoverGeom)
    (hG : G.ProperMod) {P : unitAreaLocus A → Prop} (hP : ∀ᵐ x ∂μ, P x) :
    ∀ᵐ x ∂μ, ∀ y ∈ μ.support, uproj 𝔐 y = uproj 𝔐 x → P y := by
  have := G.locallyCompactSpace_Mt
  have hprob := hμ.isProbabilityMeasure
  set B := toMeasurable μ {x | ¬ P x} with hB
  have hBm : MeasurableSet B := measurableSet_toMeasurable _ _
  have hB0 : μ B = 0 := by rw [hB, measure_toMeasurable]; exact hP
  have hnull : ∀ p : G.Mt, ∃ O ∈ 𝓝 p, μ (G.pr '' {p' | p' ∈ O ∧ ∃ q',
      F 𝔐 G q' = F 𝔐 G p' ∧ G.pr q' ∈ B}) = 0 := by
    intro p
    obtain ⟨K, hK, hKp⟩ := exists_compact_mem_nhds p
    obtain ⟨L, hL, hLK⟩ := hG _ ((isProperMap_uproj H).isCompact_preimage
      (hK.image (continuous_F 𝔐 G)))
    choose O hO W hW h0 using fun q => near_partner_null (𝔐 := 𝔐) hμ H hBm hB0 p q
    obtain ⟨t, -, ht⟩ := hL.elim_nhds_subcover W fun q _ => hW q
    refine ⟨K ∩ ⋂ q ∈ t, O q, Filter.inter_mem hKp ((biInter_finset_mem t).2 fun q _ => hO q),
      measure_mono_null ?_ ((measure_biUnion_null_iff t.countable_toSet).2 fun q _ => h0 q)⟩
    rintro _ ⟨p', ⟨⟨a1, a2⟩, q', a3, a4⟩, rfl⟩
    obtain ⟨γ, hγ⟩ := hLK q' ⟨p', a1, a3.symm⟩
    obtain ⟨q, hq, hγq⟩ := mem_iUnion₂.1 (ht hγ)
    refine mem_iUnion₂.2 ⟨q, hq, p', ⟨mem_iInter₂.1 a2 q hq, γ • q', hγq, ?_, ?_⟩, rfl⟩
    · rw [F_deck, a3]
    · rwa [G.pr_deck]
  choose O hO h0 using hnull
  obtain ⟨T, hTc, hT⟩ := TopologicalSpace.countable_cover_nhds hO
  have hall : ∀ᵐ x ∂μ, ∀ p q : G.Mt, G.pr p = x → F 𝔐 G q = F 𝔐 G p → G.pr q ∉ B := by
    refine measure_mono_null ?_ ((measure_biUnion_null_iff hTc).2 fun p _ => h0 p)
    intro x hx
    simp only [mem_compl_iff, mem_ofPred_eq, not_forall, not_not] at hx
    obtain ⟨p', q', rfl, h1, h2⟩ := hx
    obtain ⟨p, hp, hpp⟩ := mem_iUnion₂.1 (hT.symm.subset (mem_univ p'))
    exact mem_iUnion₂.2 ⟨p, hp, p', ⟨hpp, q', h1, h2⟩, rfl⟩
  filter_upwards [hall, Measure.support_mem_ae (μ := μ)] with x hx hxs y hy hyx
  obtain ⟨p, rfl⟩ := G.pr_surj x hxs
  obtain ⟨q, rfl⟩ := G.pr_surj y hy
  by_contra h
  exact hx p q rfl hyx (subset_toMeasurable _ _ h)

end Sat22M
end RationalBilliards
