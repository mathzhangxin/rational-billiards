/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Strata.FlatDistance

/-!
# Geodesics of a translation structure and their parallel translates

* `FlatChart α e`: a chart off the marked points in which the form is `dz`; `exists_flatChart`;
* `IsGeo.eq_of_eq`: a geodesic is determined by one point and its velocity;
* `exists_tube`: **the parallel translates of a closed geodesic**: if `γ` has period one, there are
  `r > 0` and a continuous `F(δ, t)`, `|δ| < r`, such that `F(0, ·) = γ` and every `F(δ, ·)` is a
  geodesic of the same velocity with the same periods, displaced by `δ` in every flat chart.
-/

open Set Filter Topology Dynamics Metric
open scoped Manifold Dynamics

namespace RationalBilliards
namespace Sat18

open Sat12Com

variable {S₀ : Type} [TopologicalSpace S₀] [T2Space S₀] [CompactSpace S₀] [ConnectedSpace S₀]
  [bc : ChartedSpace ℂ S₀] [IsManifold 𝓘(ℝ, ℂ) ((⊤ : ℕ∞) : WithTop ℕ∞) S₀] {m : ℕ}
  {p₀ : Fin m → S₀} {κ : Fin m → ℕ}

/-! ### Flat charts -/

/-- (D) a chart off the marked points in which the form of `α` is `dz` -/
structure FlatChart (α : TranslationStructure S₀ p₀ κ) (e : OpenPartialHomeomorph S₀ ℂ) : Prop where
  prim : ∀ y ∈ e.source, IsPrimAt α e y
  avoid : ∀ y ∈ e.source, y ∉ range p₀
  symm : ∀ z ∈ e.target, MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e.symm z

/-- a primitive has an invertible differential in the charts -/
lemma fderiv_prim_inj (α : TranslationStructure S₀ p₀ κ) {c : OpenPartialHomeomorph S₀ ℂ}
    (hc : c ∈ atlas ℂ S₀) {f : S₀ → ℂ} {z : ℂ} (hz : z ∈ c.target) (hx : c.symm z ∉ range p₀)
    (hp : IsPrimAt α f (c.symm z)) {v : ℂ} (hv : fderiv ℝ (f ∘ c.symm) z v = 0) : v = 0 := by
  obtain ⟨L, hL, hLv⟩ := hp
  have h1 : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) c.symm z := mdifferentiableAt_atlas_symm hc hz
  let L' : ℂ →L[ℝ] ℂ := L
  let D : ℂ →L[ℝ] ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) c.symm z
  have h2 : HasFDerivAt (f ∘ c.symm) (L'.comp D) z :=
    (HasMFDerivAt.comp z hL h1.hasMFDerivAt).hasFDerivAt
  rw [h2.fderiv] at hv
  exact Sat10Top.mfderiv_symm_inj hc hz (Sat10Top.covector_inj α hx ((hLv (D v)).symm.trans hv))

/-- **flat charts exist off the marked points** -/
theorem exists_flatChart (α : TranslationStructure S₀ p₀ κ) {x : S₀} (hx : x ∉ range p₀) :
    ∃ e, FlatChart α e ∧ x ∈ e.source := by
  obtain ⟨f, hf, hp⟩ := exists_c1_prim α x
  set c := chartAt ℂ x with hc
  have hca : c ∈ atlas ℂ S₀ := chart_mem_atlas ℂ x
  have hxc : x ∈ c.source := mem_chart_source ℂ x
  have hcm : c ∈ IsManifold.maximalAtlas 𝓘(ℝ, ℂ) 1 S₀ := IsManifold.subset_maximalAtlas hca
  have hz : c x ∈ c.target := c.map_source hxc
  have hcs : ∀ z ∈ c.target, ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 c.symm z := fun z hz =>
    contMDiffAt_symm_of_mem_maximalAtlas hcm hz
  have hreg : ∀ᶠ y in 𝓝 x, y ∉ range p₀ := (isOpen_unmarked p₀).mem_nhds hx
  have hf' : ∀ᶠ y in 𝓝 x, ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 f y :=
    (contMDiffAt_iff_contMDiffAt_nhds (by simp)).1 hf
  have hN : ∀ᶠ z in 𝓝 (c x), z ∈ c.target ∧ IsPrimAt α f (c.symm z) ∧ c.symm z ∉ range p₀ ∧
      ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 f (c.symm z) := by
    have h1 : Tendsto c.symm (𝓝 (c x)) (𝓝 x) := by
      have := c.continuousAt_symm hz
      rwa [ContinuousAt, c.left_inv hxc] at this
    filter_upwards [c.open_target.mem_nhds hz, h1.eventually hp, h1.eventually hreg,
      h1.eventually hf'] with z a1 a2 a3 a4 using ⟨a1, a2, a3, a4⟩
  obtain ⟨ρ, hρ, hB⟩ := Metric.eventually_nhds_iff_ball.1 hN
  let g : ℂ → ℂ := f ∘ c.symm
  have hg : ∀ z ∈ ball (c x) ρ, ContDiffAt ℝ 1 g z := fun z hz =>
    (((hB z hz).2.2.2).comp z (hcs z (hB z hz).1)).contDiffAt
  have hDex : ∀ z ∈ ball (c x) ρ, ∃ D : ℂ ≃L[ℝ] ℂ, HasFDerivAt g (D : ℂ →L[ℝ] ℂ) z := by
    intro z hz
    obtain ⟨a1, a2, a3, -⟩ := hB z hz
    have hinj : LinearMap.ker (fderiv ℝ g z : ℂ →ₗ[ℝ] ℂ) = ⊥ :=
      LinearMap.ker_eq_bot'.2 fun v hv => fderiv_prim_inj α hca a1 a3 a2 hv
    have hsurj : LinearMap.range (fderiv ℝ g z : ℂ →ₗ[ℝ] ℂ) = ⊤ :=
      LinearMap.range_eq_top.2 (LinearMap.injective_iff_surjective.1 (LinearMap.ker_eq_bot.1 hinj))
    refine ⟨ContinuousLinearEquiv.ofBijective (fderiv ℝ g z) hinj hsurj, ?_⟩
    have := ((hg z hz).differentiableAt one_ne_zero).hasFDerivAt
    rwa [ContinuousLinearEquiv.coe_ofBijective]
  have h0 : c x ∈ ball (c x) ρ := mem_ball_self hρ
  obtain ⟨D, hD⟩ := hDex _ h0
  let E := (hg _ h0).toOpenPartialHomeomorph g hD one_ne_zero
  have hEc : ∀ z, E z = g z := fun z => rfl
  have hEx : c x ∈ E.source := (hg _ h0).mem_toOpenPartialHomeomorph_source hD one_ne_zero
  let e := (c.trans E).restrOpen (c.source ∩ c ⁻¹' ball (c x) ρ)
      (c.isOpen_inter_preimage isOpen_ball)
  have hes : ∀ y ∈ e.source, y ∈ c.source ∧ c y ∈ ball (c x) ρ ∧ c y ∈ E.source := by
    intro y hy
    rw [OpenPartialHomeomorph.restrOpen_source, OpenPartialHomeomorph.trans_source] at hy
    exact ⟨hy.2.1, hy.2.2, hy.1.2⟩
  have hef : ∀ y ∈ e.source, e y = f y := fun y hy => by
    change f (c.symm (c y)) = f y
    rw [c.left_inv (hes y hy).1]
  refine ⟨e, ⟨fun y hy => ?_, fun y hy => ?_, fun w hw => ?_⟩, ?_⟩
  · obtain ⟨a1, a2, -⟩ := hes y hy
    obtain ⟨-, ⟨L, hL, hLv⟩, -⟩ := hB _ a2
    rw [c.left_inv a1] at hL hLv
    refine ⟨L, hL.congr_of_eventuallyEq ?_, hLv⟩
    filter_upwards [e.open_source.mem_nhds hy] with y' hy' using hef y' hy'
  · obtain ⟨a1, a2, -⟩ := hes y hy
    have := (hB _ a2).2.2.1
    rwa [c.left_inv a1] at this
  · have hy := e.map_target hw
    obtain ⟨a1, a2, a3⟩ := hes _ hy
    set y := e.symm w with hyw
    have h1 : w = E (c y) := (e.right_inv hw).symm
    have h2 : E.symm w = c y := by rw [h1, E.left_inv a3]
    obtain ⟨D', hD'⟩ := hDex _ a2
    have h3 : ContDiffAt ℝ 1 E.symm w := by
      refine E.contDiffAt_symm (f₀' := D') (by rw [h1]; exact E.map_source a3) ?_ ?_
      · rw [h2]; exact hD'
      · rw [h2]; exact hg _ a2
    have h4 : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) c.symm (E.symm w) := by
      rw [h2]; exact mdifferentiableAt_atlas_symm hca (c.map_source a1)
    exact h4.comp w (h3.differentiableAt one_ne_zero).mdifferentiableAt
  · rw [OpenPartialHomeomorph.restrOpen_source, OpenPartialHomeomorph.trans_source]
    exact ⟨⟨hxc, hEx⟩, hxc, h0⟩

/-! ### Geodesics -/

/-- (D) at the time `t` the path `γ` is off the marked points and has the velocity `c` -/
structure GeoAt (α : TranslationStructure S₀ p₀ κ) (γ : ℝ → S₀) (c : ℂ) (t : ℝ) : Prop where
  avoid : γ t ∉ range p₀
  diff : MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ, ℂ) γ t
  vel : pathVelocity α γ t = c

/-- (D) a complete geodesic off the marked points -/
def IsGeo (α : TranslationStructure S₀ p₀ κ) (γ : ℝ → S₀) (c : ℂ) : Prop := ∀ t, GeoAt α γ c t

variable {α : TranslationStructure S₀ p₀ κ} {γ γ' : ℝ → S₀} {c : ℂ}

lemma GeoAt.continuousAt {t : ℝ} (h : GeoAt α γ c t) : ContinuousAt γ t := h.diff.continuousAt
lemma IsGeo.continuous (h : IsGeo α γ c) : Continuous γ :=
  continuous_iff_continuousAt.2 fun t => (h t).continuousAt

/-- in a flat chart a geodesic is a line -/
theorem line_of_geo {e : OpenPartialHomeomorph S₀ ℂ} (he : FlatChart α e) {t : ℝ}
    (h : ∀ᶠ s in 𝓝 t, GeoAt α γ c s) (ht : γ t ∈ e.source) :
    ∀ᶠ s in 𝓝 t, γ s ∈ e.source ∧ e (γ s) = e (γ t) + ((s - t : ℝ) : ℂ) * c := by
  have h1 : ∀ᶠ s in 𝓝 t, γ s ∈ e.source ∧ GeoAt α γ c s :=
    (h.self_of_nhds.continuousAt.eventually (e.open_source.mem_nhds ht)).and h
  obtain ⟨ρ, hρ, hB⟩ := Metric.eventually_nhds_iff_ball.1 h1
  have h2 : ∀ s ∈ ball t ρ, HasDerivAt (fun s => e (γ s) - ((s - t : ℝ) : ℂ) * c) 0 s := by
    intro s hs
    have a1 := hasDerivAt_prim (he.prim _ (hB s hs).1) (hB s hs).2.diff
    rw [(hB s hs).2.vel] at a1
    have a2 : HasDerivAt (fun s : ℝ => ((s - t : ℝ) : ℂ) * c) c s := by
      have := ((hasDerivAt_id s).sub_const t).ofReal_comp.mul_const c
      simpa using this
    have a3 := a1.sub a2
    rw [sub_self] at a3; exact a3
  filter_upwards [ball_mem_nhds t hρ] with s hs
  refine ⟨(hB s hs).1, ?_⟩
  have h3 := isOpen_ball.is_const_of_deriv_eq_zero (convex_ball t ρ).isPreconnected
    (fun s hs => (h2 s hs).differentiableAt.differentiableWithinAt)
    (fun s hs => (h2 s hs).deriv) hs (mem_ball_self hρ)
  simp only [sub_self, Complex.ofReal_zero, zero_mul, sub_zero] at h3
  linear_combination h3

/-- a line in a flat chart is a geodesic -/
theorem geo_of_line {e : OpenPartialHomeomorph S₀ ℂ} (he : FlatChart α e) {t : ℝ}
    (ht : γ t ∈ e.source) (h : ∀ᶠ s in 𝓝 t, γ s ∈ e.source ∧
      e (γ s) = e (γ t) + ((s - t : ℝ) : ℂ) * c) : GeoAt α γ c t := by
  have h1 : HasDerivAt (fun s : ℝ => e (γ t) + ((s - t : ℝ) : ℂ) * c) c t := by
    have := (((hasDerivAt_id t).sub_const t).ofReal_comp.mul_const c).const_add (e (γ t))
    simpa using this
  have h2 : γ =ᶠ[𝓝 t] e.symm ∘ fun s : ℝ => e (γ t) + ((s - t : ℝ) : ℂ) * c := by
    filter_upwards [h] with s hs
    rw [Function.comp_apply, ← hs.2, e.left_inv hs.1]
  have h3 : MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ, ℂ) γ t := by
    refine MDifferentiableAt.congr_of_eventuallyEq ?_ h2
    refine MDifferentiableAt.comp t (I' := 𝓘(ℝ, ℂ)) (he.symm _ ?_)
      h1.differentiableAt.mdifferentiableAt
    simp only [sub_self, Complex.ofReal_zero, zero_mul, add_zero]
    exact e.map_source ht
  refine ⟨he.avoid _ ht, h3, ?_⟩
  refine (hasDerivAt_prim (he.prim _ ht) h3).unique (h1.congr_of_eventuallyEq ?_)
  filter_upwards [h] with s hs using hs.2

/-- **a geodesic is determined by one point and its velocity** -/
theorem eqOn_of_geo {J : Set ℝ} (hJ : IsOpen J) (hJ' : IsPreconnected J)
    (h : ∀ t ∈ J, GeoAt α γ c t) (h' : ∀ t ∈ J, GeoAt α γ' c t) {t₀ : ℝ} (ht₀ : t₀ ∈ J)
    (h0 : γ t₀ = γ' t₀) : EqOn γ γ' J := by
  have hc : ∀ t ∈ J, ContinuousAt γ t ∧ ContinuousAt γ' t := fun t ht =>
    ⟨(h t ht).continuousAt, (h' t ht).continuousAt⟩
  have hu : IsOpen {t | t ∈ J ∧ γ t = γ' t} := by
    rw [isOpen_iff_mem_nhds]
    rintro t ⟨ht, hh⟩
    obtain ⟨e, he, hte⟩ := exists_flatChart α (h t ht).avoid
    have hJt := hJ.mem_nhds ht
    have a1 := line_of_geo he (Filter.mem_of_superset hJt h) hte
    have a2 := line_of_geo he (Filter.mem_of_superset hJt h') (hh ▸ hte)
    filter_upwards [a1, a2, hJt] with s b1 b2 b3
    refine ⟨b3, e.injOn b1.1 b2.1 ?_⟩
    rw [b1.2, b2.2, hh]
  have h1 := hJ'.subset_of_closure_inter_subset hu ⟨t₀, ht₀, ht₀, h0⟩ (by
    rintro t ⟨ht, htJ⟩
    refine ⟨htJ, ?_⟩
    have a1 : Tendsto (fun s => (γ s, γ' s)) (𝓝[{t | t ∈ J ∧ γ t = γ' t}] t) (𝓝 (γ t, γ' t)) :=
      ((hc t htJ).1.prodMk (hc t htJ).2).tendsto.mono_left nhdsWithin_le_nhds
    have _ : (𝓝[{t | t ∈ J ∧ γ t = γ' t}] t).NeBot := mem_closure_iff_nhdsWithin_neBot.1 ht
    have a2 : (γ t, γ' t) ∈ diagonal S₀ := isClosed_diagonal.mem_of_tendsto a1
      (Filter.mem_of_superset self_mem_nhdsWithin fun s hs => hs.2)
    exact a2)
  exact fun t ht => (h1 ht).2

theorem IsGeo.eq_of_eq (h : IsGeo α γ c) (h' : IsGeo α γ' c) {t₀ : ℝ} (h0 : γ t₀ = γ' t₀) :
    γ = γ' :=
  funext fun t => eqOn_of_geo isOpen_univ isPreconnected_univ (fun t _ => h t) (fun t _ => h' t)
    (mem_univ t₀) h0 (mem_univ t)

/-- change of the parameter -/
lemma GeoAt.affine {a b t : ℝ} (h : GeoAt α γ c (a * t + b)) :
    GeoAt α (fun t => γ (a * t + b)) (a * c) t := by
  have h1 : HasDerivAt (fun t => a * t + b) a t := by
    simpa using ((hasDerivAt_id t).const_mul a).add_const b
  have h3 : MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ, ℂ) (γ ∘ fun t => a * t + b) t :=
    MDifferentiableAt.comp t (I' := 𝓘(ℝ)) h.diff h1.differentiableAt.mdifferentiableAt
  refine ⟨h.avoid, h3, ?_⟩
  obtain ⟨e, he, hte⟩ := exists_flatChart α h.avoid
  have a1 := (hasDerivAt_prim (he.prim _ hte) h.diff).scomp t h1
  rw [h.vel] at a1
  have a2 := (hasDerivAt_prim (γ := γ ∘ fun t => a * t + b) (he.prim _ hte) h3).unique a1
  rw [Complex.real_smul] at a2
  exact a2

lemma IsGeo.affine (h : IsGeo α γ c) (a b : ℝ) : IsGeo α (fun t => γ (a * t + b)) (a * c) :=
  fun _ => (h _).affine

/-! ### Parallel translates -/

/-- (D) `y` is `p` displaced by `δ` in a flat disc -/
def Disp (α : TranslationStructure S₀ p₀ κ) (p : S₀) (δ : ℂ) (y : S₀) : Prop :=
  ∃ (e : OpenPartialHomeomorph S₀ ℂ) (ρ : ℝ), FlatChart α e ∧ p ∈ e.source ∧ ‖δ‖ < ρ ∧
    ball (e p) ρ ⊆ e.target ∧ y = e.symm (e p + δ)

/-- the segment of a flat disc is a geodesic -/
lemma geo_segment {e : OpenPartialHomeomorph S₀ ℂ} (he : FlatChart α e) {p : S₀}
    {δ : ℂ} {t : ℝ} (ht : e p + t * δ ∈ e.target) :
    GeoAt α (fun s : ℝ => e.symm (e p + s * δ)) δ t := by
  refine geo_of_line he (e.map_target ht) ?_
  have h1 : Continuous fun s : ℝ => e p + s * δ := by fun_prop
  filter_upwards [h1.continuousAt.eventually (e.open_target.mem_nhds ht)] with s hs
  refine ⟨e.map_target hs, ?_⟩
  rw [e.right_inv hs, e.right_inv ht]; push_cast; ring

lemma Disp.unique {p : S₀} {δ : ℂ} {y y' : S₀} (h : Disp α p δ y) (h' : Disp α p δ y') : y = y' :=
    by
  obtain ⟨e, ρ, he, hp, hδ, hb, rfl⟩ := h
  obtain ⟨e', ρ', he', hp', hδ', hb', rfl⟩ := h'
  let J : Set ℝ := {s : ℝ | ‖(s : ℂ) * δ‖ < min ρ ρ'}
  have hJ : IsOpen J := isOpen_lt (by fun_prop) continuous_const
  have hJ' : Convex ℝ J := by
    have h1 : J = LinearMap.toSpanSingleton ℝ ℂ δ ⁻¹' ball 0 (min ρ ρ') := by
      ext s; simp [J, LinearMap.toSpanSingleton_apply]
    rw [h1]; exact (convex_ball _ _).linear_preimage _
  have hmem : ∀ s ∈ J, e p + s * δ ∈ e.target ∧ e' p + s * δ ∈ e'.target := fun s hs => by
    have hs : ‖(s : ℂ) * δ‖ < min ρ ρ' := hs
    exact ⟨hb (by rw [mem_ball_iff_norm, add_sub_cancel_left]; exact hs.trans_le (min_le_left _ _)),
      hb' (by rw [mem_ball_iff_norm, add_sub_cancel_left]; exact hs.trans_le (min_le_right _ _))⟩
  have h0 : (0 : ℝ) ∈ J := by
    simp only [J, mem_ofPred_eq, Complex.ofReal_zero, zero_mul, norm_zero]
    exact lt_min ((norm_nonneg δ).trans_lt hδ) ((norm_nonneg δ).trans_lt hδ')
  have h1 : (1 : ℝ) ∈ J := by
    simp only [J, mem_ofPred_eq, Complex.ofReal_one, one_mul]; exact lt_min hδ hδ'
  have h2 := eqOn_of_geo hJ hJ'.isPreconnected (fun s hs => geo_segment he (hmem s hs).1)
    (fun s hs => geo_segment he' (hmem s hs).2) h0 (by
      simp [e.left_inv hp, e'.left_inv hp']) h1
  simpa using h2

lemma Disp.symm {p : S₀} {δ : ℂ} {e : OpenPartialHomeomorph S₀ ℂ} {ρ : ℝ} (he : FlatChart α e)
    (hp : p ∈ e.source) (hδ : ‖δ‖ < ρ / 2) (hb : ball (e p) ρ ⊆ e.target) :
    Disp α (e.symm (e p + δ)) (-δ) p := by
  have h1 : e p + δ ∈ e.target := hb (by
    rw [mem_ball_iff_norm, add_sub_cancel_left]; linarith [norm_nonneg δ])
  refine ⟨e, ρ / 2, he, e.map_target h1, by rwa [norm_neg], ?_, ?_⟩
  · rw [e.right_inv h1]
    refine Subset.trans (fun z hz => ?_) hb
    rw [mem_ball_iff_norm] at hz ⊢
    calc ‖z - e p‖ = ‖(z - (e p + δ)) + δ‖ := by congr 1; ring
      _ ≤ _ := norm_add_le _ _
      _ < ρ := by linarith
  · rw [e.right_inv h1, add_neg_cancel_right, e.left_inv hp]

/-- a compact set off the marked points has flat discs of one radius -/
lemma exists_uniform_radius {K : Set S₀} (hK : IsCompact K) (h : ∀ p ∈ K, p ∉ range p₀) :
    ∃ r > 0, ∀ p ∈ K, ∃ e, FlatChart α e ∧ p ∈ e.source ∧ ball (e p) r ⊆ e.target := by
  have h1 : ∀ x ∈ K, ∃ U ∈ 𝓝 x, ∃ r > 0, ∀ p ∈ U, ∃ e, FlatChart α e ∧ p ∈ e.source ∧
      ball (e p) r ⊆ e.target := by
    intro x hx
    obtain ⟨e, he, hxe⟩ := exists_flatChart α (h x hx)
    obtain ⟨R, hR, hb⟩ := Metric.isOpen_iff.1 e.open_target _ (e.map_source hxe)
    refine ⟨e.source ∩ e ⁻¹' ball (e x) (R / 2), ?_, R / 2, half_pos hR, fun p hp =>
      ⟨e, he, hp.1, fun z hz => hb ?_⟩⟩
    · exact (e.isOpen_inter_preimage isOpen_ball).mem_nhds ⟨hxe, mem_ball_self (x :=
        e x) (half_pos hR)⟩
    · have a1 := hp.2
      rw [mem_preimage, mem_ball] at a1
      rw [mem_ball] at hz ⊢
      linarith [dist_triangle z (e p) (e x)]
  choose! U hU r hr h2 using h1
  obtain ⟨t, htK, ht⟩ := hK.elim_nhds_subcover U hU
  rcases t.eq_empty_or_nonempty with rfl | hne
  · exact ⟨1, one_pos, fun p hp => by simpa using ht hp⟩
  refine ⟨t.inf' hne r, (Finset.lt_inf'_iff hne).2 fun x hx => hr x (htK x hx), fun p hp => ?_⟩
  obtain ⟨x, hx, hpx⟩ := mem_iUnion₂.1 (ht hp)
  obtain ⟨e, he, a1, a2⟩ := h2 x (htK x hx) p hpx
  exact ⟨e, he, a1, (ball_subset_ball (Finset.inf'_le r hx)).trans a2⟩

open Classical in
/-- (D) the displaced point (`p` itself, if the displacement is not defined) -/
noncomputable def dsp (α : TranslationStructure S₀ p₀ κ) (p : S₀) (δ : ℂ) : S₀ :=
  if h : ∃ y, Disp α p δ y then h.choose else p

lemma dsp_eq {p : S₀} {δ : ℂ} {y : S₀} (h : Disp α p δ y) : dsp α p δ = y := by
  have h1 : ∃ y, Disp α p δ y := ⟨y, h⟩
  have h2 : dsp α p δ = h1.choose := dite_eq_left h1
  rw [h2]; exact h1.choose_spec.unique h

lemma dsp_chart {e : OpenPartialHomeomorph S₀ ℂ} (he : FlatChart α e) {p : S₀} (hp : p ∈ e.source)
    {ρ : ℝ} (hb : ball (e p) ρ ⊆ e.target) {δ : ℂ} (hδ : ‖δ‖ < ρ) :
    dsp α p δ = e.symm (e p + δ) := dsp_eq ⟨e, ρ, he, hp, hδ, hb, rfl⟩

/-- near a point the displacement is read in one chart -/
lemma dsp_eventually {e : OpenPartialHomeomorph S₀ ℂ} (he : FlatChart α e) {p : S₀}
    (hp : p ∈ e.source) {ρ : ℝ} (hb : ball (e p) ρ ⊆ e.target) {δ : ℂ} (hδ : ‖δ‖ < ρ) :
    ∀ᶠ q : S₀ × ℂ in 𝓝 (p, δ), q.1 ∈ e.source ∧ e q.1 + q.2 ∈ e.target ∧
      dsp α q.1 q.2 = e.symm (e q.1 + q.2) := by
  have h1 : ContinuousAt (fun q : S₀ × ℂ => ‖q.2‖ + ‖e q.1 - e p‖) (p, δ) := by
    have a1 : ContinuousAt (fun q : S₀ × ℂ => e q.1) (p, δ) :=
      ContinuousAt.comp (f := Prod.fst) (x := (p, δ)) (e.continuousAt hp) continuousAt_fst
    exact continuousAt_snd.norm.add (a1.sub continuousAt_const).norm
  have h2 : ∀ᶠ q : S₀ × ℂ in 𝓝 (p, δ), ‖q.2‖ + ‖e q.1 - e p‖ < ρ :=
    h1.eventually (Iio_mem_nhds (by simpa using hδ))
  have h3 : ∀ᶠ q : S₀ × ℂ in 𝓝 (p, δ), q.1 ∈ e.source :=
    continuousAt_fst.eventually (e.open_source.mem_nhds hp)
  filter_upwards [h2, h3] with q a1 a2
  have h4 : ball (e q.1) (ρ - ‖e q.1 - e p‖) ⊆ e.target := by
    refine Subset.trans (fun z hz => ?_) hb
    rw [mem_ball_iff_norm] at hz ⊢
    calc ‖z - e p‖ = ‖(z - e q.1) + (e q.1 - e p)‖ := by congr 1; ring
      _ ≤ _ := norm_add_le _ _
      _ < ρ := by linarith
  have h5 : ‖q.2‖ < ρ - ‖e q.1 - e p‖ := by linarith
  exact ⟨a2, h4 (by rwa [mem_ball_iff_norm, add_sub_cancel_left]), dsp_chart he a2 h4 h5⟩

/-- **the parallel translates of a geodesic with compact image** -/
theorem exists_tube (h : IsGeo α γ c) (hK : IsCompact (range γ)) : ∃ r > 0,
    ContinuousOn (fun q : ℂ × ℝ => dsp α (γ q.2) q.1) (ball 0 r ×ˢ univ) ∧
      (∀ t, dsp α (γ t) 0 = γ t) ∧
      (∀ δ ∈ ball (0 : ℂ) r, IsGeo α (fun t => dsp α (γ t) δ) c) ∧
      (∀ δ ∈ ball (0 : ℂ) r, ∀ t t', dsp α (γ t) δ = dsp α (γ t') δ → γ t = γ t') := by
  obtain ⟨r, hr, hrad⟩ := exists_uniform_radius (α := α) hK (by
    rintro _ ⟨t, rfl⟩; exact (h t).avoid)
  have hrad' : ∀ t, ∃ e, FlatChart α e ∧ γ t ∈ e.source ∧ ball (e (γ t)) r ⊆ e.target :=
    fun t => hrad _ (mem_range_self t)
  have hlt : ∀ δ ∈ ball (0 : ℂ) (r / 2), ‖δ‖ < r := fun δ hδ => by
    rw [mem_ball_zero_iff] at hδ; linarith
  refine ⟨r / 2, half_pos hr, ?_, fun t => ?_, fun δ hδ t => ?_, fun δ hδ t t' htt => ?_⟩
  · rintro ⟨δ, t⟩ ⟨hδ, -⟩
    refine ContinuousAt.continuousWithinAt ?_
    obtain ⟨e, he, a1, a2⟩ := hrad' t
    have a3 := dsp_eventually he a1 a2 (hlt δ hδ)
    have a4 : ContinuousAt (fun q : ℂ × ℝ => (γ q.2, q.1)) (δ, t) :=
      (h.continuous.comp continuous_snd).continuousAt.prodMk continuousAt_fst
    have a5 := a4.eventually a3
    have hin : e (γ t) + δ ∈ e.target := a3.self_of_nhds.2.1
    have a6 : ContinuousAt (fun q : ℂ × ℝ => e.symm (e (γ q.2) + q.1)) (δ, t) := by
      have b1 : ContinuousAt (fun q : ℂ × ℝ => e (γ q.2) + q.1) (δ, t) :=
        (ContinuousAt.comp (f := fun q : ℂ × ℝ => γ q.2) (x := (δ, t)) (g := e) (e.continuousAt a1)
          (h.continuous.comp continuous_snd).continuousAt).add continuousAt_fst
      exact ContinuousAt.comp (f := fun q : ℂ × ℝ => e (γ q.2) + q.1) (x := (δ, t)) (g := e.symm)
        (e.continuousAt_symm hin) b1
    refine a6.congr ?_
    filter_upwards [a5] with q hq using hq.2.2.symm
  · obtain ⟨e, he, a1, a2⟩ := hrad' t
    rw [dsp_chart he a1 a2 (by simpa using hr), add_zero, e.left_inv a1]
  · obtain ⟨e, he, a1, a2⟩ := hrad' t
    have a3 := dsp_eventually he a1 a2 (hlt δ hδ)
    have a4 : ContinuousAt (fun s : ℝ => (γ s, δ)) t :=
      h.continuous.continuousAt.prodMk continuousAt_const
    have a5 := a4.eventually a3
    have b1 := a3.self_of_nhds
    have b2 := line_of_geo he (Eventually.of_forall h) a1
    refine geo_of_line he (by rw [b1.2.2]; exact e.map_target b1.2.1) ?_
    filter_upwards [a5, b2] with s c1 c2
    rw [c1.2.2, b1.2.2]
    refine ⟨e.map_target c1.2.1, ?_⟩
    rw [e.right_inv c1.2.1, e.right_inv b1.2.1, c2.2]; ring
  · have key : ∀ t, Disp α (dsp α (γ t) δ) (-δ) (γ t) := fun t => by
      obtain ⟨e, he, a1, a2⟩ := hrad' t
      rw [dsp_chart he a1 a2 (hlt δ hδ)]
      exact Disp.symm he a1 (mem_ball_zero_iff.1 hδ) a2
    have h1 := key t
    rw [htt] at h1
    exact h1.unique (key t')

end Sat18
end RationalBilliards
