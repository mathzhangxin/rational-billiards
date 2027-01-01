/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec14_Billiards.Continuity
import RationalBilliards.Sec14_Billiards.SaddlesConvergeDistinctly
import RationalBilliards.Sec14_Billiards.SaddlesPersist

/-!
# The step "Continuity" of the count of saddle connections, on a stratum

The analogue of the step "Continuity" of Proposition 14.1 (tex 5344–5405), with cylinders replaced
by saddle connections, for the surfaces `𝔐.α z` of a stratum.  The marked points may be regular.

* `persistAt_saddles`: finitely many saddle connections persist to different ones on nearby
  surfaces: the hypothesis `hpers` of `prop141`, at every point;
* `ae_upperAt_saddles`: at almost every point of the support of an affine measure the saddle
  connections of bounded length of nearby surfaces are close to those of the surface, different ones
  to different ones: the hypothesis `hupp` of `prop141`.  The exceptional set consists of the points
  at which the determinant of the periods of two arcs between marked points vanishes, but not
  identically near the point in the support.  It is null, and countably many charts and pairs of
  arcs suffice, as in tex 5366–5373 for the collapsing cylinders.
-/

open MeasureTheory Set Filter Topology Metric Dynamics RationalBilliards.PolyNull
open scoped Manifold MatrixGroups ENNReal

namespace RationalBilliards
namespace Sat18Cnt

open Moduli Sat11Top Sat12Com Sat13 Sec13 TauCeti.RiemannSurface SaddleLimits

variable {g m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X] [MulAction SL(2, ℝ) X]
  [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ} [hS : IsAbelianStratum g κ A] (𝔐 : SurfaceModel g κ A)

namespace SaddleLimits

/-- every surface of the stratum has a saddle connection -/
lemma nonempty_sad (x : X) : Nonempty (Saddle (𝔐.α x)) := by
  obtain ⟨_, γ, c, hγ, -⟩ := Usc.Sys.saddleLengths_nonempty 𝔐 x
  obtain ⟨s, -⟩ := exists_saddle hγ
  exact ⟨s⟩

/-- the saddle connections of structures that represent a convergent sequence are bounded below -/
lemma exists_thick_seq {y : ℕ → X} {y₀ : X} (h : Tendsto y atTop (𝓝 y₀))
    {b : ℕ → TranslationStructure 𝔐.S₀ 𝔐.p₀ κ} {b₀ : TranslationStructure 𝔐.S₀ 𝔐.p₀ κ}
    (hb : ∀ᶠ n in atTop, (b n).IsMarkedDiffeoEquiv (𝔐.α (y n)))
    (hb₀ : b₀.IsMarkedDiffeoEquiv (𝔐.α y₀)) :
    ∃ η > 0, (∀ᶠ n in atTop, Thick (b n) η) ∧ Thick b₀ η := by
  obtain ⟨η, hη, hlb⟩ := Sat10Top.exists_nhds_saddle_lb 𝔐 y₀
  refine ⟨η, hη, ?_, Thick.congr hlb.self_of_nhds
    (TranslationStructure.IsMarkedDiffeoEquiv.symm hb₀)⟩
  filter_upwards [h.eventually hlb, hb] with n h1 h2
  exact Thick.congr h1 (TranslationStructure.IsMarkedDiffeoEquiv.symm h2)

/-- saddle connections persist, distinctly, along a sequence -/
theorem exists_lower_seq {y : ℕ → unitAreaLocus A} {z : unitAreaLocus A}
    (hyz : Tendsto y atTop (𝓝 z)) (F : Finset (Saddle (𝔐.α (z : X)))) {ε : ℝ} (hε : 0 < ε) :
    ∃ n, ∃ j : Saddle (𝔐.α (z : X)) → Saddle (𝔐.α (y n : X)), InjOn j F ∧
      ∀ i ∈ F, Near (j i).vec i.vec ε := by
  classical
  have hyz' : Tendsto (fun n => (y n : X)) atTop (𝓝 (z : X)) :=
    (continuous_subtypeVal.tendsto z).comp hyz
  obtain ⟨b, b₀, hb, hbn, hb₀⟩ := exists_conv 𝔐 hyz'
  obtain ⟨η, hη, hth, -⟩ := exists_thick_seq 𝔐 hyz' hbn hb₀
  obtain ⟨e₀, he₀⟩ := exists_sad_equiv hb₀
  have hnb : ∀ᶠ n in atTop, Nonempty (Saddle (b n)) := by
    filter_upwards [hbn] with n h2
    obtain ⟨e, -⟩ := exists_sad_equiv h2
    exact (nonempty_sad 𝔐 (y n : X)).map e
  obtain ⟨n, ⟨j, hj, hjn⟩, hn⟩ := ((saddles_lower hb hη hth hnb (F.image e₀) hε).and hbn).exists
  obtain ⟨e, he⟩ := exists_sad_equiv hn
  refine ⟨n, fun c => e.symm (j (e₀ c)), fun c hc c' hc' hcc => ?_, fun c hc => ?_⟩
  · refine e₀.injective (hj ?_ ?_ (e.symm.injective hcc))
    · exact Finset.mem_coe.2 (Finset.mem_image_of_mem _ (Finset.mem_coe.1 hc))
    · exact Finset.mem_coe.2 (Finset.mem_image_of_mem _ (Finset.mem_coe.1 hc'))
  · have h1 := hjn (e₀ c) (Finset.mem_image_of_mem _ hc)
    rw [he₀ c, he (e.symm (j (e₀ c))), e.apply_symm_apply]
    exact h1

end SaddleLimits

/-- **saddle connections persist, distinctly**: for finitely many saddle connections of `z` and
`ε > 0`, every surface close to `z` has as many different saddle connections with holonomies within
`ε` of the given ones, up to sign.  The analogue of tex 5375–5391 for saddle connections (it holds
at every point, for every set `M`); the hypothesis `hpers` of `prop141`.  The marked points may be
regular. -/
theorem persistAt_saddles [Nonempty (Fin m)] {M : Set (unitAreaLocus A)} (z : unitAreaLocus A) :
    PersistAt M (fun z : unitAreaLocus A => Saddle.vec (α := 𝔐.α (z : X))) z := by
  intro F ε hε
  by_contra hcon
  obtain ⟨y, hy, hyP⟩ := Filter.exists_seq_forall_of_frequently (not_eventually.1 hcon)
  obtain ⟨n, h⟩ := SaddleLimits.exists_lower_seq 𝔐 (tendsto_nhdsWithin_iff.1 hy).1 F hε
  exact hyP n h

/-- **saddle connections of bounded length converge, different ones to different ones, at almost
every point** of the support of an affine measure.  The analogue of tex 5354–5373 and 5394–5405 for
saddle connections; the hypothesis `hupp` of `prop141`.  The marked points may be regular.  Instead
of the relative homology classes of the consecutive pieces of a limit we use two arcs that pass
through one marked point of the limit; `hper` says that periods of arcs are linear in the
coordinates of a period chart (tex 758–760). -/
theorem ae_upperAt_saddles [Nonempty (Fin m)] (hper : PeriodsLinear 𝔐)
    (μ : Measure (unitAreaLocus A)) (hμ : IsAffineInvariantMeasure (abelianPeriodDim g m) A μ) :
    ∀ᵐ z ∂μ, z ∈ μ.support →
      UpperAt μ.support (fun z : unitAreaLocus A => Saddle.vec (α := 𝔐.α (z : X))) z := by
  classical
  obtain ⟨𝒟, h𝒟c, h𝒟a, h𝒟r⟩ := exists_countable_arcs (p₀ := 𝔐.p₀) (κ := κ)
  -- the charts
  have hdata : ∀ z : unitAreaLocus A,
      ∃ (e : OpenPartialHomeomorph X (PeriodSpace (abelianPeriodDim g m))) (U : Set X)
      (β : U → TranslationStructure 𝔐.S₀ 𝔐.p₀ κ), e ∈ atlas (PeriodSpace (abelianPeriodDim g m))
          X ∧ IsOpen U ∧
      (z : X) ∈ U ∧ U ⊆ e.source ∧ TranslationStructure.IsContinuousFamily β ∧
      (∀ y : U, (β y).IsMarkedDiffeoEquiv (𝔐.α y)) ∧ ∀ δ, IsArc 𝔐.p₀ δ →
          ∃ c : Fin (abelianPeriodDim g m) → ℝ, ∀ y : U,
        (β y).pathPeriod δ = ∑ j, (c j : ℂ) * periodSpaceToComplex (abelianPeriodDim g m) (e y)
            j := fun z => by
    obtain ⟨U, β, γ, P, h1, h2, h3, h4, h5, h6, h7⟩ := 𝔐.spec.2.2.2.2.1
      (chartAt (PeriodSpace (abelianPeriodDim g m)) (z : X)) (chart_mem_atlas _ _)
          z (mem_chart_source _ _)
    refine ⟨_, U, β, chart_mem_atlas _ _, h1, h2, h3, h4, h5, fun δ hδ => ?_⟩
    obtain ⟨c, hc⟩ := hper _ (chart_mem_atlas _ _) U β γ h1 ⟨z, h2⟩ h3 h4 h5
      (fun j => ⟨(h6 j).1, (h6 j).2.1, (h6 j).2.2⟩) (fun y => (h7 y).1) δ hδ
    exact ⟨c, fun y => (hc y).trans (Finset.sum_congr rfl fun j _ => by rw [(h7 y).1 j])⟩
  choose e U β he hU hzU hUe hβ hβα hlin using hdata
  choose! c hc using hlin
  -- countably many charts
  obtain ⟨T₀, hT₀c, hT₀⟩ := TopologicalSpace.isOpen_iUnion_countable
    (fun z : unitAreaLocus A => (Subtype.val ⁻¹' U z : Set (unitAreaLocus A)))
    fun z => (hU z).preimage continuous_subtypeVal
  -- the exceptional set
  let N : unitAreaLocus A → (ℝ → 𝔐.S₀) → (ℝ → 𝔐.S₀) → Set (unitAreaLocus A) := fun t δ δ' =>
    {z | z ∈ μ.support ∧ (z : X) ∈ U t ∧ detForm (c t δ') (c t δ) (e t z) = 0 ∧
      z ∈ closure {y | y ∈ μ.support ∧ (y : X) ∈ U t ∧ detForm (c t δ') (c t δ) (e t y) ≠ 0}}
  have hN : μ (⋃ t ∈ T₀, ⋃ δ ∈ 𝒟, ⋃ δ' ∈ 𝒟, N t δ δ') = 0 := by
    refine (measure_biUnion_null_iff hT₀c).2 fun t _ => (measure_biUnion_null_iff h𝒟c).2 fun δ _ =>
      (measure_biUnion_null_iff h𝒟c).2 fun δ' _ => ?_
    exact chart_polyZero_null (hP := hS.periodManifold) μ hμ (he t) (hU t) (hUe t)
      (isPolyFun_detForm _ _) (detForm_smul _ _)
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 hN] with z hz hzM B ε hε
  by_contra hcon
  obtain ⟨y, hy, hyP⟩ := Filter.exists_seq_forall_of_frequently (not_eventually.1 hcon)
  obtain ⟨hyz, hyM⟩ := tendsto_nhdsWithin_iff.1 hy
  have hyz' : Tendsto (fun n => (y n : X)) atTop (𝓝 (z : X)) :=
    (continuous_subtypeVal.tendsto z).comp hyz
  -- a chart
  obtain ⟨t, ht, hzt⟩ : ∃ t ∈ T₀, (z : X) ∈ U t := by
    have : z ∈ ⋃ z : unitAreaLocus A, (Subtype.val ⁻¹' U z : Set (unitAreaLocus A)) :=
      mem_iUnion.2 ⟨z, hzU z⟩
    rw [← hT₀] at this
    simpa using this
  obtain ⟨s, hs, hsy⟩ := exists_seq_family 𝔐 (hU t) (hβ t) hzt hyz'
  set a : ℕ → TranslationStructure 𝔐.S₀ 𝔐.p₀ κ := fun n => β t (s n) with ha
  have hae : ∀ᶠ n in atTop, (a n).IsMarkedDiffeoEquiv (𝔐.α (y n : X)) := by
    filter_upwards [hsy] with n hn
    have := hβα t (s n)
    rwa [hn] at this
  obtain ⟨η, hη, hth, hth₀⟩ := exists_thick_seq 𝔐 hyz' hae (hβα t ⟨z, hzt⟩)
  obtain ⟨e₀, he₀⟩ := exists_sad_equiv (hβα t ⟨z, hzt⟩)
  have : Nonempty (Saddle (β t ⟨z, hzt⟩)) := (nonempty_sad 𝔐 (z : X)).map e₀
  let l : Ultrafilter ℕ := Ultrafilter.of atTop
  have hl : (l : Filter ℕ) ≤ atTop := Ultrafilter.of_le atTop
  by_cases hnd : Degenerates 𝒟 a (l : Filter ℕ)
  · -- the point is in the exceptional set
    obtain ⟨δ, hδ, δ', hδ', hne, hlim⟩ := hnd
    have hQ : ∀ n, cross ((a n).pathPeriod δ') ((a n).pathPeriod δ) =
        detForm (c t δ') (c t δ) (e t (s n)) := fun n => by
      rw [ha]; simp only
      rw [hc t δ' (h𝒟a δ' hδ') (s n), hc t δ (h𝒟a δ hδ) (s n), cross_eq_detForm]
    simp_rw [hQ] at hne hlim
    have hQc : Tendsto (fun n => detForm (c t δ') (c t δ) (e t (y n))) atTop
        (𝓝 (detForm (c t δ') (c t δ) (e t z))) :=
      ((continuous_detForm _ _).tendsto _).comp
        (((e t).continuousAt (hUe t hzt)).tendsto.comp hyz')
    have h0 : detForm (c t δ') (c t δ) (e t z) = 0 := by
      refine tendsto_nhds_unique ((hQc.mono_left hl).congr' ?_) hlim
      filter_upwards [hl hsy] with n hn
      rw [hn]
    refine hz (mem_biUnion ht (mem_biUnion hδ (mem_biUnion hδ' ⟨hzM, hzt, h0, ?_⟩)))
    refine mem_closure_of_frequently_of_tendsto (b := (l : Filter ℕ)) (f := y) ?_
      (hyz.mono_left hl)
    refine Eventually.frequently ?_
    filter_upwards [hne, hl hsy, hl hyM] with n h1 h2 h4
    have h3 : (s n : X) = (y n : X) := h2
    rw [h3] at h1
    exact ⟨h4, h3 ▸ (s n).2, h1⟩
  · obtain ⟨n, ⟨j, hj, hjn⟩, hn⟩ :=
      ((saddles_upper hs hl hη hth hth₀ h𝒟r hnd B hε).and (hl hae)).exists
    obtain ⟨e₁, he₁⟩ := exists_sad_equiv hn
    refine hyP n ⟨fun c => e₀.symm (j (e₁ c)), fun c hc c' hc' hcc => ?_, fun c hc => ?_⟩
    · refine e₁.injective (hj ?_ ?_ (e₀.symm.injective hcc))
      · show ‖(e₁ c).vec‖ ≤ B
        rw [← he₁]; exact hc
      · show ‖(e₁ c').vec‖ ≤ B
        rw [← he₁]; exact hc'
    · have h1 := hjn (e₁ c) (by rw [← he₁]; exact hc)
      show Near c.vec (e₀.symm (j (e₁ c))).vec ε
      rw [he₁ c, he₀ (e₀.symm (j (e₁ c))), e₀.apply_symm_apply]
      exact h1

end Sat18Cnt
end RationalBilliards
