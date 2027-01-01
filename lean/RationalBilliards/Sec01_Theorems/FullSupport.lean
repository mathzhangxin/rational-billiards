/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec01_Theorems.AlmostEverySurface
import RationalBilliards.Sec13_MarkedPoints.AffineImageMeasure
import RationalBilliards.OrbitClosure.NullSets

/-!
# Measures on a stratum that are affine in period coordinates, and the Masur–Veech measure

For a measure `ρ` on the stratum `𝔐.Stratum` that is affine near every point with subspaces of one
dimension `d` (`Sec13.AffineNearAt`; tex 5222–5225), and the Masur–Veech measure `ν` of the level
cover:

* `dim_full`: if the support of `ρ` contains an open set, then `d` is the dimension of the stratum;
* `null_nhds`: if `d` is the dimension of the stratum, then near each point over the support of `ρ`
  a set that is null for `ρ` is null for `ν`;
* **`support_eq_univ`**: if the support of `ρ` contains an open set, it is everything;
* **`masurVeech_ac`**: if the support of `ρ` is everything, the image of `ν` is absolutely
  continuous with respect to `ρ`.
-/

open MeasureTheory Set Filter Topology Dynamics Function
open scoped ENNReal MatrixGroups Manifold

namespace RationalBilliards
namespace Generic

open Moduli Sat19 Sec13 Sat22M

section Core

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : RationalBilliards.IsAbelianStratum g κ A]

include hS in
lemma tendsto_smul_one (y : unitAreaLocus A) :
    Tendsto (fun s : {r : ℝ // 0 < r} × unitAreaLocus A => s.1 • (s.2 : X)) (𝓝 (1, y))
      (𝓝 (y : X)) := by
  have hQ := hS.periodManifold.isQuadraticConeScaling
  have hc : ContinuousSMul {r : ℝ // 0 < r} X := hQ.continuousSMul
  have h : Continuous fun s : {r : ℝ // 0 < r} × unitAreaLocus A => s.1 • (s.2 : X) :=
    continuous_fst.smul (continuous_subtypeVal.comp continuous_snd)
  simpa using h.tendsto (1, y)

include hS in
/-- an open set that is null for the cone over `ν` contains no mass of `ν` -/
lemma null_of_open {ν : Measure (unitAreaLocus A)} [IsFiniteMeasure ν] {n : ℕ} (hn : 1 ≤ n)
    {U : Set X} (hU : IsOpen U) (h : homogeneousConeMeasure A n ν U = 0) :
    ν {x | (x : X) ∈ U} = 0 := by
  have hQ := hS.periodManifold.isQuadraticConeScaling
  refine measure_null_of_locally_null _ fun x hx => ?_
  obtain ⟨N, hN, h0⟩ := null_of_cone (S := {x : unitAreaLocus A | (x : X) ∈ U}) hn
    hU.measurableSet h (x₀ := x)
    (((tendsto_smul_one (g := g) (κ := κ) x).eventually (hU.mem_nhds hx)).mono fun s hs _ => hs)
  exact ⟨_, inter_mem_nhdsWithin _ hN, by rwa [inter_comm]⟩

variable {𝔐 : SurfaceModel g κ A} (G : Sat15.CoverGeom₀ 𝔐) {ρ : Measure 𝔐.Stratum} {d : ℕ}

include G in
/-- **if the support of `ρ` contains an open set, the subspaces are everything** -/
theorem dim_full (hd : 1 ≤ d) {W : Set (unitAreaLocus A)} (hW : IsOpen W) {y : unitAreaLocus A}
    (hyW : y ∈ W) (hWs : ∀ x ∈ W, 𝔐.proj x ∈ ρ.support) (h : AffineNearAt g m d 𝔐.proj ρ y) :
    d = abelianPeriodDim g m := by
  classical
  have hP := hS.periodManifold
  have hQ := hP.isQuadraticConeScaling
  by_contra hne
  obtain ⟨O, ν, U, hνf, hO, hyO, hU, hyU, -, hrestr, hUc, e, he, hUe, k, V, c, μV, hV, hmap⟩ :=
    h univ univ_mem
  have hVt : ∀ j, V j ≠ ⊤ := fun j hj => hne (by
    rw [← (hV j).1, hj, finrank_top, Module.finrank_fin_fun])
  set Q : Set (PeriodSpace (abelianPeriodDim g m)) :=
    ⋃ j, (complexifiedSubspace (V j) : Set (PeriodSpace (abelianPeriodDim g m))) with hQd
  have hQc : IsClosed Q := isClosed_iUnion_of_finite fun j =>
    Submodule.isClosed_of_finiteDimensional _
  -- the part of `U` off the subspaces
  set U₀ : Set X := U ∩ e ⁻¹' Qᶜ with hU₀
  have hU₀o : IsOpen U₀ := by
    have h1 := e.isOpen_inter_preimage hQc.isOpen_compl
    have h2 : U₀ = U ∩ (e.source ∩ e ⁻¹' Qᶜ) := by
      ext z; exact ⟨fun h => ⟨h.1, hUe h.1, h.2⟩, fun h => ⟨h.1, h.2.2⟩⟩
    rw [h2]; exact hU.inter h1
  have h0 : ν {x | (x : X) ∈ U₀} = 0 := by
    refine null_of_open (g := g) (κ := κ) hd hU₀o ?_
    rw [hU₀, ← map_chart_apply hU hUe _ hQc.isOpen_compl.measurableSet, hmap, sum_apply]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [smul_apply, smul_eq_mul]
    refine mul_eq_zero_of_right _ (measure_mono_null (subset_refl _) ?_)
    refine le_antisymm ((Measure.restrict_apply_le _ _).trans ?_) bot_le
    rw [Measure.map_apply measurable_subtypeVal hQc.isOpen_compl.measurableSet]
    refine (measure_mono_null (t := ∅) (fun v hv => ?_) measure_empty).le
    exact hv (mem_iUnion.2 ⟨j, v.2⟩)
  -- an open set does not lie in the subspaces
  have hsub : ∀ E : Set (unitAreaLocus A), IsOpen E → E.Nonempty → (∀ x ∈ E, (x : X) ∈ U) →
      ∃ x ∈ E, (x : X) ∈ U₀ := by
    intro E hE ⟨x₀, hx₀⟩ hEU
    by_contra hcon
    push Not at hcon
    have hEQ : ∀ x ∈ E, e (x : X) ∈ Q := fun x hx => by
      by_contra h1; exact hcon x hx ⟨hEU x hx, h1⟩
    have h1 : ∀ᶠ s : {r : ℝ // 0 < r} × unitAreaLocus A in 𝓝 (1, x₀),
        s.2 ∈ E ∧ e (s.1 • (s.2 : X)) = (s.1 : ℝ) • e s.2 ∧ s.1 • (s.2 : X) ∈ U := by
      have t1 : Tendsto (fun s : {r : ℝ // 0 < r} × unitAreaLocus A => (s.1, (s.2 : X)))
          (𝓝 (1, x₀)) (𝓝 (1, (x₀ : X))) :=
        (continuous_fst.prodMk (continuous_subtypeVal.comp continuous_snd)).tendsto (1, x₀)
      exact ((continuous_snd.tendsto _).eventually (hE.mem_nhds hx₀)).and
        ((t1.eventually (Sat7.scale_linear_near hP he (hUe (hEU x₀ hx₀)))).and
          ((tendsto_smul_one (g := g) (κ := κ) x₀).eventually (hU.mem_nhds (hEU x₀ hx₀))))
    obtain ⟨B, hBs, hB, hxB⟩ := mem_nhds_iff.1 h1
    have h2 : IsOpen (radialConeMap A '' B) := (radialConeHomeomorph A).isOpenMap _ hB
    have h3 : radialConeMap A '' B ⊆ e.source := by
      rintro _ ⟨s, hs, rfl⟩; exact hUe (hBs hs).2.2
    obtain ⟨j, hj⟩ := top_of_open (V := V) (e.isOpen_image_of_subset_source h2 h3)
      ⟨_, _, ⟨_, hxB, rfl⟩, rfl⟩ (by
        rintro _ ⟨_, ⟨s, hs, rfl⟩, rfl⟩
        obtain ⟨a1, a2, -⟩ := hBs hs
        obtain ⟨j, hj⟩ := mem_iUnion.1 (hEQ _ a1)
        refine mem_iUnion.2 ⟨j, ?_⟩
        show e (s.1 • (s.2 : X)) ∈ complexifiedSubspace (V j)
        rw [a2]; exact Submodule.smul_mem _ _ hj)
    exact hVt j hj
  -- shrink `W` so that no translate meets the subspaces
  have key : ∀ s : Finset G.Γ, ∃ E : Set (unitAreaLocus A), IsOpen E ∧ E.Nonempty ∧
      E ⊆ W ∩ 𝔐.proj ⁻¹' O ∧ ∀ γ ∈ s, ∀ x ∈ E, ((γ • x : unitAreaLocus A) : X) ∈ U →
        ((γ • x : unitAreaLocus A) : X) ∈ U₀ := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨W ∩ 𝔐.proj ⁻¹' O, hW.inter (hO.preimage 𝔐.continuous_proj), ⟨y, hyW, hyO⟩,
        subset_rfl, fun _ h => absurd h (Finset.notMem_empty _)⟩
    | insert γ s hγ ih =>
      obtain ⟨E, hE, hEne, hEW, hEs⟩ := ih
      by_cases h1 : ∃ x ∈ E, ((γ • x : unitAreaLocus A) : X) ∈ U
      · have hc := G.continuous_deck γ
        have hc' := G.continuous_deck γ⁻¹
        set E₁ : Set (unitAreaLocus A) := (fun x => γ⁻¹ • x) ⁻¹' E ∩ {x | (x : X) ∈ U} with hE₁
        obtain ⟨z, ⟨hz1, hz2⟩, hz⟩ := hsub E₁ ((hE.preimage hc').inter
          (hU.preimage continuous_subtypeVal)) (by
            obtain ⟨x, hx, hxU⟩ := h1
            exact ⟨γ • x, by rw [mem_preimage, inv_smul_smul]; exact hx, hxU⟩) fun x hx => hx.2
        refine ⟨E ∩ (fun x : unitAreaLocus A => ((γ • x : unitAreaLocus A) : X)) ⁻¹' U₀,
          hE.inter (hU₀o.preimage (continuous_subtypeVal.comp hc)), ⟨γ⁻¹ • z, hz1, ?_⟩,
          inter_subset_left.trans hEW, fun δ hδ x hx hxU => ?_⟩
        · rw [mem_preimage, smul_inv_smul]; exact hz
        · rcases Finset.mem_insert.1 hδ with rfl | hδ
          · exact hx.2
          · exact hEs δ hδ x hx.1 hxU
      · refine ⟨E, hE, hEne, hEW, fun δ hδ x hx hxU => ?_⟩
        rcases Finset.mem_insert.1 hδ with rfl | hδ
        · exact absurd ⟨x, hx, hxU⟩ h1
        · exact hEs δ hδ x hx hxU
  obtain ⟨E, hE, ⟨x₀, hx₀⟩, hEW, hEs⟩ := key Finset.univ
  have ho : IsOpen (𝔐.proj '' E) := G.toCoverGeom.deckQuotient.isOpen_image hE
  have hpos := (Measure.mem_support_iff_forall _).1 (hWs x₀ (hEW hx₀).1) _
    (ho.mem_nhds (mem_image_of_mem _ hx₀))
  have hsO : 𝔐.proj '' E ⊆ O := by rintro _ ⟨x, hx, rfl⟩; exact (hEW hx).2
  have h1 : ρ (𝔐.proj '' E) = ν (𝔐.proj ⁻¹' (𝔐.proj '' E)) := by
    have h2 := congrArg (fun m : Measure 𝔐.Stratum => m (𝔐.proj '' E)) hrestr
    simp only [Measure.restrict_apply ho.measurableSet, inter_eq_left.2 hsO] at h2
    rw [h2, Measure.map_apply 𝔐.measurable_proj ho.measurableSet]
  rw [h1] at hpos
  refine hpos.ne' (measure_mono_null (fun x hx => ?_) (measure_union_null hUc h0))
  obtain ⟨x', hx', hxx⟩ := hx
  obtain ⟨γ, rfl⟩ := (G.equiv_iff x' x).1 (𝔐.proj_eq_proj_iff.1 hxx)
  by_cases hxU : ((γ • x' : unitAreaLocus A) : X) ∈ U
  · exact Or.inr (hEs γ (Finset.mem_univ _) x' hx' hxU)
  · exact Or.inl hxU

/-- **near a point over the support of `ρ` the Masur–Veech measure is absolutely continuous with
respect to `ρ`**, if the subspaces are everything -/
theorem null_nhds {ν : Measure (unitAreaLocus A)} (hν : IsMasurVeech g κ ν) {y : unitAreaLocus A}
    (hy : 𝔐.proj y ∈ ρ.support) (h : AffineNearAt g m (abelianPeriodDim g m) 𝔐.proj ρ y)
    {N : Set 𝔐.Stratum} (hN : MeasurableSet N) (hN0 : ρ N = 0) :
    ∃ W ∈ 𝓝 y, ν (W ∩ 𝔐.proj ⁻¹' N) = 0 := by
  have hP := hS.periodManifold
  have hQ := hP.isQuadraticConeScaling
  have hd : 1 ≤ abelianPeriodDim g m := by
    have := hS.admissible.1; have := hS.admissible.2.1
    unfold abelianPeriodDim; omega
  have hνp := hν.1.isProbabilityMeasure
  obtain ⟨vol, a, hvol, ha0, ha1, hcone⟩ := exists_cone_eq hν
  obtain ⟨O, η, U, hηf, hO, hyO, hU, hyU, -, hrestr, hUc, e, he, hUe, k, V, c, μV, hV, hmap⟩ :=
    h univ univ_mem
  have hVt : ∀ j, V j = ⊤ := fun j => Submodule.eq_top_of_finrank_eq (by
    rw [(hV j).1, Module.finrank_fin_fun])
  choose b hb0 hbt hb using fun j => haar_top (hVt j) (μV j) (hV j).2.2
  obtain ⟨M, hM, hMv⟩ := Sat20.exists_haar_top (abelianPeriodDim g m)
  set C : ℝ≥0∞ := ∑ j, c j * b j with hC
  have hmap' : Measure.map e ((homogeneousConeMeasure A (abelianPeriodDim g m) η).restrict U) =
      ∑ _j : Fin 1, C • (Measure.map Subtype.val M).restrict (e '' U) := by
    rw [hmap, Fin.sum_univ_one, hMv, hC, Finset.sum_smul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hb j, Measure.restrict_smul, smul_smul]
  have hC0 : C ≠ 0 := by
    intro h0
    have hae : AEMeasurable e ((homogeneousConeMeasure A (abelianPeriodDim g m) η).restrict U) :=
      (e.continuousOn.mono hUe).aemeasurable hU.measurableSet
    rw [h0, Fin.sum_univ_one, zero_smul, Measure.map_eq_zero_iff hae,
      Measure.restrict_eq_zero] at hmap'
    have h1 := null_of_open (g := g) (κ := κ) hd hU hmap'
    have h2 : η = 0 := by
      refine Measure.measure_univ_eq_zero.1 (measure_mono_null (fun x _ => ?_)
        (measure_union_null h1 hUc))
      exact em ((x : X) ∈ U)
    have h3 := (Measure.mem_support_iff_forall _).1 hy _ (hO.mem_nhds hyO)
    rw [h2, Measure.map_zero, Measure.restrict_zero, Measure.restrict_eq_zero] at hrestr
    exact h3.ne' hrestr
  have hBm : MeasurableSet (𝔐.proj ⁻¹' (N ∩ O)) :=
    𝔐.measurable_proj (hN.inter hO.measurableSet)
  have hB0 : η (𝔐.proj ⁻¹' (N ∩ O)) = 0 := by
    rw [← Measure.map_apply 𝔐.measurable_proj (hN.inter hO.measurableSet),
      ← Measure.restrict_apply hN, ← hrestr, Measure.restrict_apply hN]
    exact measure_mono_null inter_subset_left hN0
  obtain ⟨hCm, hC1⟩ := cone_null (n := abelianPeriodDim g m) hBm hB0
  set F : Set X := radialConeMap A '' (univ ×ˢ (𝔐.proj ⁻¹' (N ∩ O))) ∩ U with hF
  have hFm : MeasurableSet F := hCm.inter hU.measurableSet
  have hFe : MeasurableSet (e '' F) :=
    Sat15.measurableSet_chart_image e hFm fun z hz => hUe hz.2
  have h1 := (Sat15.cone_null_iff (V := fun _ : Fin 1 => ⊤) (c := fun _ => C) (μV := fun _ => M)
    hU hUe (fun _ => hC0) hmap' hFm fun z hz => hz.2).1 (measure_mono_null inter_subset_left hC1) 0
  rw [← Measure.map_apply measurable_subtypeVal hFe, hMv] at h1
  have h2 : homogeneousConeMeasure A (abelianPeriodDim g m) ν F = 0 := by
    rw [hcone, smul_apply, hvol e he F hFm fun z hz => hUe hz.2, h1, smul_zero]
  obtain ⟨W, hW, hW0⟩ := null_of_cone (S := 𝔐.proj ⁻¹' (N ∩ O)) hd hFm h2 (x₀ := y)
    (by
      filter_upwards [(tendsto_smul_one (g := g) (κ := κ) y).eventually (hU.mem_nhds hyU)]
        with s hs hsB
      exact ⟨mem_image_of_mem (radialConeMap A) (mk_mem_prod (mem_univ s.1) hsB), hs⟩)
  refine ⟨W ∩ 𝔐.proj ⁻¹' O, Filter.inter_mem hW ((hO.preimage 𝔐.continuous_proj).mem_nhds hyO),
    measure_mono_null ?_ hW0⟩
  exact fun x hx => ⟨hx.1.1, hx.2, hx.1.2⟩

include G in
/-- **if the support of `ρ` contains an open set, it is everything** -/
theorem support_eq_univ (hd : 1 ≤ d) {W : Set (unitAreaLocus A)} (hW : IsOpen W)
    (hWne : W.Nonempty) (hWs : ∀ x ∈ W, 𝔐.proj x ∈ ρ.support)
    (h : ∀ y, AffineNearAt g m d 𝔐.proj ρ y) : ρ.support = univ := by
  obtain ⟨y₀, hy₀⟩ := hWne
  obtain rfl := dim_full G hd hW hy₀ hWs (h y₀)
  obtain ⟨ν, hν⟩ := hS.exists_masurVeechMeasure
  have hν : IsMasurVeech g κ ν := hν
  have : SecondCountableTopology 𝔐.Stratum :=
    (Sat20.isOpenQuotientMap G.toCoverGeom.deckQuotient).secondCountableTopology
  have hcl : IsClosed (𝔐.proj ⁻¹' ρ.support) :=
    Measure.isClosed_support.preimage 𝔐.continuous_proj
  have hop : IsOpen (𝔐.proj ⁻¹' ρ.support) := isOpen_iff_mem_nhds.2 fun y hy => by
    obtain ⟨W', hW', h0⟩ := null_nhds hν hy (h y) (N := ρ.supportᶜ)
      Measure.isClosed_support.isOpen_compl.measurableSet Measure.measure_compl_support
    obtain ⟨W₁, hW₁, hW₁o, hyW₁⟩ := mem_nhds_iff.1 hW'
    filter_upwards [hW₁o.mem_nhds hyW₁] with x hx
    by_contra hxs
    have h1 : W₁ ∩ 𝔐.proj ⁻¹' ρ.supportᶜ ∈ 𝓝 x := Filter.inter_mem (hW₁o.mem_nhds hx)
      ((Measure.isClosed_support.isOpen_compl.preimage 𝔐.continuous_proj).mem_nhds hxs)
    have h2 := (Measure.mem_support_iff_forall _).1 (hν.2.ge (mem_univ x)) _ h1
    exact h2.ne' (measure_mono_null (inter_subset_inter_left _ hW₁) h0)
  have := hS.connected_unitArea
  have h1 := IsClopen.eq_univ ⟨hcl, hop⟩ ⟨y₀, hWs y₀ hy₀⟩
  refine eq_univ_of_forall fun z => ?_
  obtain ⟨x, rfl⟩ := 𝔐.isQuotientMap_proj.surjective z
  exact h1.ge (mem_univ x)

include G in
/-- **if the support of `ρ` is everything, the Masur–Veech measure of the stratum is absolutely
continuous with respect to `ρ`** -/
theorem masurVeech_ac {ν : Measure (unitAreaLocus A)} (hν : IsMasurVeech g κ ν) (hd : 1 ≤ d)
    (hs : ρ.support = univ) (h : ∀ y, AffineNearAt g m d 𝔐.proj ρ y) : ν.map 𝔐.proj ≪ ρ := by
  have hP := hS.periodManifold
  have hne : (univ : Set (unitAreaLocus A)).Nonempty := by
    rw [← hν.2]
    have := hν.1.isProbabilityMeasure
    exact Measure.nonempty_support (IsProbabilityMeasure.ne_zero ν)
  obtain ⟨y₀, -⟩ := hne
  obtain rfl := dim_full G hd isOpen_univ (mem_univ y₀) (fun x _ => by rw [hs]; trivial) (h y₀)
  refine Measure.AbsolutelyContinuous.mk fun N hN hN0 => ?_
  rw [Measure.map_apply 𝔐.measurable_proj hN]
  refine measure_null_of_locally_null _ fun y _ => ?_
  obtain ⟨W, hW, h0⟩ := null_nhds hν (hs.ge (mem_univ (𝔐.proj y))) (h y) hN hN0
  exact ⟨_, inter_mem_nhdsWithin _ hW, by rwa [inter_comm]⟩

end Core

end Generic
end RationalBilliards
