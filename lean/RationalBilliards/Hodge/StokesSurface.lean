/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Hodge.StokesChart
import RationalBilliards.Strata.FlatArea

/-!
# Stokes' formula on a compact Riemann surface, against a holomorphic form

On a compact Riemann surface `X` with a holomorphic form `η`, not zero off a finite set `P`, and its
area measure `ν = (i/2) η ∧ η̄`:

* `rat ϑ η`: the function `ϑ / η`;
* `gr η f`: the function `e` with `df = Re (e η)`, for a real function `f`;
* `integral_chart`, `integrable_chart`: integrals against `ν` in a chart;
* `stokes`: for a holomorphic form `ϑ` and a continuous real function `u`, differentiable off `P`,
  with `(ϑ/η) conj(gr u)` integrable: `∫ (ϑ/η) conj(gr u) dν = 0`; that is `∫ ϑ ∧ du = 0`.  The
  function `u` need not be differentiable at the points of `P`.
-/

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal Manifold Real ComplexConjugate

namespace RationalBilliards
namespace Sat17

set_option linter.unusedSectionVars false

open TauCeti.RiemannSurface IsManifold Sat13

/-! ## Real-linear forms on the plane -/

/-- the complex number `e` with `df = Re (e dw)` -/
noncomputable def cg (f : ℂ → ℝ) (w : ℂ) : ℂ :=
  (fderiv ℝ f w 1 : ℝ) - Complex.I * (fderiv ℝ f w Complex.I : ℝ)

lemma lin_apply (L : ℂ →L[ℝ] ℝ) (v : ℂ) : L v = v.re * L 1 + v.im * L Complex.I := by
  have h : v = v.re • (1 : ℂ) + v.im • Complex.I := by
    apply Complex.ext <;> simp
  conv_lhs => rw [h]
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]

lemma fderiv_eq_cg (f : ℂ → ℝ) (w v : ℂ) : fderiv ℝ f w v = (cg f w * v).re := by
  rw [lin_apply]; simp [cg]; ring

lemma stokes_integrand (f : ℂ → ℝ) (w : ℂ) :
    Complex.I * (fderiv ℝ f w 1 : ℝ) - (fderiv ℝ f w Complex.I : ℝ) =
      Complex.I * conj (cg f w) := by
  apply Complex.ext <;> simp [cg]

lemma cg_congr {f f' : ℂ → ℝ} {w : ℂ} (h : f =ᶠ[𝓝 w] f') : cg f w = cg f' w := by
  unfold cg; rw [h.fderiv_eq]

lemma cg_of_hasFDerivAt {f : ℂ → ℝ} {w e : ℂ} {L : ℂ →L[ℝ] ℝ} (h : HasFDerivAt f L w)
    (hL : ∀ v, L v = (e * v).re) : cg f w = e := by
  unfold cg; rw [h.fderiv, hL, hL]
  apply Complex.ext <;> simp

/-- the chain rule for a holomorphic change of the coordinate -/
lemma cg_comp {f : ℂ → ℝ} {τ : ℂ → ℂ} {w τ' : ℂ} (hτ : HasDerivAt τ τ' w)
    (hf : DifferentiableAt ℝ f (τ w)) : cg (fun w => f (τ w)) w = cg f (τ w) * τ' := by
  refine cg_of_hasFDerivAt (hf.hasFDerivAt.comp w (hτ.hasFDerivAt.restrictScalars ℝ)) fun v => ?_
  rw [ContinuousLinearMap.comp_apply, fderiv_eq_cg]
  simp only [ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.toSpanSingleton_apply,
    smul_eq_mul]
  ring_nf

lemma cg_mul {f g : ℂ → ℝ} {w : ℂ} (hf : DifferentiableAt ℝ f w) (hg : DifferentiableAt ℝ g w) :
    cg (fun w => f w * g w) w = f w * cg g w + g w * cg f w := by
  refine cg_of_hasFDerivAt (hf.hasFDerivAt.mul hg.hasFDerivAt) fun v => ?_
  simp only [add_apply, smul_apply, smul_eq_mul, fderiv_eq_cg, add_mul,
    Complex.add_re, mul_assoc, Complex.re_ofReal_mul]

lemma cg_sum {ι : Type*} (s : Finset ι) {f : ι → ℂ → ℝ} {w : ℂ}
    (hf : ∀ i ∈ s, DifferentiableAt ℝ (f i) w) :
    cg (fun w => ∑ i ∈ s, f i w) w = ∑ i ∈ s, cg (f i) w := by
  refine cg_of_hasFDerivAt (HasFDerivAt.fun_sum fun i hi => (hf i hi).hasFDerivAt) fun v => ?_
  simp only [sum_apply, fderiv_eq_cg, Finset.sum_mul, Complex.re_sum]

lemma continuousOn_cg {f : ℂ → ℝ} {V : Set ℂ} (hV : IsOpen V) (hf : ContDiffOn ℝ 1 f V) :
    ContinuousOn (cg f) V := by
  have h := hf.continuousOn_fderiv_of_isOpen hV le_rfl
  unfold cg
  exact (Complex.continuous_ofReal.comp_continuousOn (h.clm_apply continuousOn_const)).sub
    (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn
      (h.clm_apply continuousOn_const)))

/-! ## The surface -/

section General

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]

/-- the function `ϑ / η` -/
noncomputable def rat (ϑ η : OneForm X) (x : X) : ℂ :=
  ϑ.coeff (chartAt ℂ x) (chartAt ℂ x x) / η.coeff (chartAt ℂ x) (chartAt ℂ x x)

/-- the function `e` with `df = Re (e η)` -/
noncomputable def gr (η : OneForm X) (f : X → ℝ) (x : X) : ℂ :=
  cg (fun w => f ((chartAt ℂ x).symm w)) (chartAt ℂ x x) / η.coeff (chartAt ℂ x) (chartAt ℂ x x)

variable [IsManifold 𝓘(ℂ) 1 X]

lemma coeff_ne_zero {η : OneForm X} {c : OpenPartialHomeomorph X ℂ}
    (hc : c ∈ maximalAtlas 𝓘(ℂ) 1 X) {x : X} (hx : x ∈ c.source) (h0 : η x ≠ 0) :
    η.coeff c (c x) ≠ 0 := fun h => by
  have h3 := (η.coeff_eq_iff hc hx).1 h
  rw [zero_smul] at h3
  exact h0 h3.symm

lemma rat_spec {ϑ η : OneForm X} {c : OpenPartialHomeomorph X ℂ}
    (hc : c ∈ maximalAtlas 𝓘(ℂ) 1 X) {x : X} (hx : x ∈ c.source) (h0 : η x ≠ 0) :
    ϑ.coeff c (c x) = rat ϑ η x * η.coeff c (c x) := by
  have h1 := chart_mem_maximalAtlas (I := 𝓘(ℂ)) (n := 1) x
  have h2 := mem_chart_source ℂ x
  rw [OneForm.coeff_eq_coeff_mul_deriv ϑ h1 hc h2 hx,
      OneForm.coeff_eq_coeff_mul_deriv η h1 hc h2 hx,
    rat, ← mul_assoc, div_mul_cancel₀ _ (coeff_ne_zero h1 h2 h0)]

lemma rat_eq {ϑ η : OneForm X} {c : OpenPartialHomeomorph X ℂ}
    (hc : c ∈ maximalAtlas 𝓘(ℂ) 1 X) {x : X} (hx : x ∈ c.source) (h0 : η x ≠ 0) :
    rat ϑ η x = ϑ.coeff c (c x) / η.coeff c (c x) := by
  rw [rat_spec hc hx h0, mul_div_cancel_right₀ _ (coeff_ne_zero hc hx h0)]

/-- a function in two charts -/
lemma chart_change_eventually (f : X → ℝ) {c c' : OpenPartialHomeomorph X ℂ} {x : X}
    (hx : x ∈ c.source) (hx' : x ∈ c'.source) :
    (fun w => f (c.symm w)) =ᶠ[𝓝 (c x)] fun w => f (c'.symm ((c' ∘ c.symm) w)) := by
  have h1 : Tendsto c.symm (𝓝 (c x)) (𝓝 x) := by
    have := (c.continuousAt_symm (c.map_source hx)).tendsto
    rwa [c.left_inv hx] at this
  filter_upwards [h1.eventually (c'.open_source.mem_nhds hx')] with w hw
  rw [Function.comp_apply, c'.left_inv hw]

lemma differentiableAt_change {f : X → ℝ} {c c' : OpenPartialHomeomorph X ℂ}
    (hc : c ∈ maximalAtlas 𝓘(ℂ) 1 X) (hc' : c' ∈ maximalAtlas 𝓘(ℂ) 1 X) {x : X}
    (hx : x ∈ c.source) (hx' : x ∈ c'.source)
    (hf : DifferentiableAt ℝ (fun w => f (c'.symm w)) (c' x)) :
    DifferentiableAt ℝ (fun w => f (c.symm w)) (c x) := by
  have h1 := (TauCeti.analyticAt_symm_trans hc hc' hx hx').differentiableAt.restrictScalars ℝ
  refine DifferentiableAt.congr_of_eventuallyEq ?_ (chart_change_eventually f hx hx')
  refine DifferentiableAt.comp (g := fun w => f (c'.symm w)) (c x) ?_ h1
  rwa [Function.comp_apply, c.left_inv hx]

lemma gr_spec {η : OneForm X} {f : X → ℝ} {c : OpenPartialHomeomorph X ℂ}
    (hc : c ∈ maximalAtlas 𝓘(ℂ) 1 X) {x : X} (hx : x ∈ c.source) (h0 : η x ≠ 0)
    (hf : DifferentiableAt ℝ (fun w => f (c.symm w)) (c x)) :
    cg (fun w => f (c.symm w)) (c x) = gr η f x * η.coeff c (c x) := by
  have h1 := chart_mem_maximalAtlas (I := 𝓘(ℂ)) (n := 1) x
  have h2 := mem_chart_source ℂ x
  have hd := differentiableAt_change h1 hc h2 hx hf
  have hτ := (TauCeti.analyticAt_symm_trans hc h1 hx h2).differentiableAt.hasDerivAt
  rw [cg_congr (chart_change_eventually f hx h2), cg_comp (f := fun w =>
      f ((chartAt ℂ x).symm w)) hτ
    (by rwa [Function.comp_apply, c.left_inv hx]), Function.comp_apply, c.left_inv hx,
    OneForm.coeff_eq_coeff_mul_deriv η h1 hc h2 hx, gr, ← mul_assoc,
    div_mul_cancel₀ _ (coeff_ne_zero h1 h2 h0)]

lemma gr_eq {η : OneForm X} {f : X → ℝ} {c : OpenPartialHomeomorph X ℂ}
    (hc : c ∈ maximalAtlas 𝓘(ℂ) 1 X) {x : X} (hx : x ∈ c.source) (h0 : η x ≠ 0)
    (hf : DifferentiableAt ℝ (fun w => f (c.symm w)) (c x)) :
    gr η f x = cg (fun w => f (c.symm w)) (c x) / η.coeff c (c x) := by
  rw [gr_spec hc hx h0 hf, mul_div_cancel_right₀ _ (coeff_ne_zero hc hx h0)]

omit [IsManifold 𝓘(ℂ) 1 X] in
lemma gr_eq_zero {η : OneForm X} {f : X → ℝ} {x : X} (hf : f =ᶠ[𝓝 x] fun _ => 0) :
    gr η f x = 0 := by
  have h1 : Tendsto (chartAt ℂ x).symm (𝓝 (chartAt ℂ x x)) (𝓝 x) := by
    have := ((chartAt ℂ x).continuousAt_symm
      ((chartAt ℂ x).map_source (mem_chart_source ℂ x))).tendsto
    rwa [(chartAt ℂ x).left_inv (mem_chart_source ℂ x)] at this
  have h2 : (fun w => f ((chartAt ℂ x).symm w)) =ᶠ[𝓝 (chartAt ℂ x x)] fun _ => 0 := h1.eventually hf
  rw [gr, cg_congr h2]
  simp [cg]

/-! ### Integrals in a chart -/

variable [MeasurableSpace X] [BorelSpace X] {η : OneForm X} {ν : Measure X}

lemma continuousOn_coeff {ϑ : OneForm X} (hϑ : ∀ x, ϑ.HolomorphicAt x)
    {c : OpenPartialHomeomorph X ℂ} (hc : c ∈ maximalAtlas 𝓘(ℂ) 1 X) :
    DifferentiableOn ℂ (ϑ.coeff c) c.target := fun _ hw =>
  ((OneForm.holomorphicAt_symm_iff_of_mem_maximalAtlas hc hw).1
    (hϑ _)).differentiableAt.differentiableWithinAt

omit [IsManifold 𝓘(ℂ) 1 X] in
/-- the area measure in a chart, as an image measure -/
lemma restrict_eq (h : IsEnergy η ν) {c : OpenPartialHomeomorph X ℂ}
    (hc : c ∈ maximalAtlas 𝓘(ℂ) 1 X) :
    ν.restrict c.source = Measure.map (c.symm.source.domRestrict c.symm)
      ((volume.withDensity fun w => ‖η.coeff c w‖ₑ ^ 2).comap Subtype.val) := by
  have hi := c.symm.isOpenEmbedding_restrict
  refine Measure.ext fun s hs => ?_
  rw [Measure.restrict_apply hs, Measure.map_apply hi.continuous.measurable hs,
    (MeasurableEmbedding.subtypeVal c.symm.open_source.measurableSet).comap_apply,
    h c hc _ inter_subset_right (hs.inter c.open_source.measurableSet)]
  have e : (Subtype.val '' (c.symm.source.domRestrict c.symm ⁻¹' s) : Set ℂ) =
      c '' (s ∩ c.source) := by
    ext w
    constructor
    · rintro ⟨⟨w, hw⟩, hws, rfl⟩
      exact ⟨c.symm w, ⟨hws, c.map_target hw⟩, c.right_inv hw⟩
    · rintro ⟨x, ⟨hx, hxc⟩, rfl⟩
      refine ⟨⟨c x, c.map_source hxc⟩, ?_, rfl⟩
      change c.symm (c x) ∈ s
      rwa [c.left_inv hxc]
  rw [e, withDensity_apply _ (measurableSet_image c inter_subset_right
    (hs.inter c.open_source.measurableSet))]

variable (hη : ∀ x, η.HolomorphicAt x)

include hη

lemma aemeasurable_density {c : OpenPartialHomeomorph X ℂ} (hc : c ∈ maximalAtlas 𝓘(ℂ) 1 X) :
    AEMeasurable (fun w => ‖η.coeff c w‖ₑ ^ 2) (volume.restrict c.target) :=
  (((continuousOn_coeff hη hc).continuousOn.aemeasurable
    c.open_target.measurableSet).eNorm).pow_const 2

/-- **integrals against the area measure in a chart** -/
lemma integral_chart (h : IsEnergy η ν) {c : OpenPartialHomeomorph X ℂ}
    (hc : c ∈ maximalAtlas 𝓘(ℂ) 1 X) {f : X → ℂ} (hf : ∀ x ∉ c.source, f x = 0) :
    ∫ x, f x ∂ν = ∫ w in c.target, (‖η.coeff c w‖ ^ 2 : ℝ) • f (c.symm w) := by
  have hi := c.symm.isOpenEmbedding_restrict.measurableEmbedding
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := c.source) fun x hx => hf x hx,
    restrict_eq h hc, hi.integral_map]
  have e1 := integral_subtype_comap (μ := volume.withDensity fun w => ‖η.coeff c w‖ₑ ^ 2)
    (c.symm.open_source.measurableSet) fun w => f (c.symm w)
  refine e1.trans ?_
  change ∫ w in c.target, _ ∂_ = _
  rw [setIntegral_withDensity_eq_setIntegral_toReal_smul₀ (aemeasurable_density hη hc)
    (Eventually.of_forall fun w => by finiteness) _ c.open_target.measurableSet]
  refine integral_congr_ae (Eventually.of_forall fun w => ?_)
  simp

lemma integrable_chart (h : IsEnergy η ν) {c : OpenPartialHomeomorph X ℂ}
    (hc : c ∈ maximalAtlas 𝓘(ℂ) 1 X) {f : X → ℂ} (hf : ∀ x ∉ c.source, f x = 0) :
    Integrable f ν ↔
      IntegrableOn (fun w => (‖η.coeff c w‖ ^ 2 : ℝ) • f (c.symm w)) c.target := by
  have hi := c.symm.isOpenEmbedding_restrict.measurableEmbedding
  have e0 : Integrable f ν ↔ IntegrableOn f c.source ν := by
    refine (integrableOn_iff_integrable_of_support_subset fun x hx => ?_).symm
    by_contra h'
    exact hx (hf x h')
  rw [e0, IntegrableOn, restrict_eq h hc, hi.integrable_map_iff]
  have e1 := integrableOn_iff_comap_subtypeVal (f := fun w => f (c.symm w))
    (μ := volume.withDensity fun w => ‖η.coeff c w‖ₑ ^ 2) (c.symm.open_source.measurableSet)
  refine e1.symm.trans ?_
  change IntegrableOn (fun w => f (c.symm w)) c.target _ ↔ _
  rw [IntegrableOn, restrict_withDensity c.open_target.measurableSet,
    integrable_withDensity_iff_integrable_smul₀' (aemeasurable_density hη hc)
    (Eventually.of_forall fun w => by finiteness), IntegrableOn]
  refine integrable_congr (Eventually.of_forall fun w => ?_)
  simp

/-! ### Stokes -/

variable [T2Space X]

omit hη in
/-- a finite set is null -/
lemma ae_notMem (h : IsEnergy η ν) {P : Set X} (hP : P.Finite) : ∀ᵐ x ∂ν, x ∉ P := by
  refine measure_eq_zero_iff_ae_notMem.1 ?_
  rw [← biUnion_of_singleton P, measure_biUnion_null_iff hP.countable]
  intro x _
  have h1 := h (chartAt ℂ x) (IsManifold.chart_mem_maximalAtlas x) {x}
    (singleton_subset_iff.2 (mem_chart_source ℂ x)) (measurableSet_singleton x)
  rw [h1, image_singleton]
  exact setLIntegral_measure_zero _ _ (measure_singleton _)

/-- **one piece**: for a `C¹` function `ρ` with support in the chart `c`, the form
`(ϑ/η) conj(gr (ρ u))` is integrable and its integral is zero -/
lemma stokes_piece [CompactSpace X] (h : IsEnergy η ν) {P : Set X} (hP : P.Finite)
    (hP0 : ∀ x ∉ P, η x ≠ 0) {ϑ : OneForm X} (hϑ : ∀ x, ϑ.HolomorphicAt x) {u : X → ℝ}
    (hu : Continuous u)
    (hud : ∀ x ∉ P, DifferentiableAt ℝ (fun w => u ((chartAt ℂ x).symm w)) (chartAt ℂ x x))
    (hi : Integrable (fun x => rat ϑ η x * conj (gr η u x)) ν)
    {c : OpenPartialHomeomorph X ℂ} (hc : c ∈ maximalAtlas 𝓘(ℂ) 1 X) {ρ : X → ℝ}
    (hρc : Continuous ρ) (hρ : ContDiffOn ℝ 1 (fun w => ρ (c.symm w)) c.target)
    (hρs : tsupport ρ ⊆ c.source) :
    Integrable (fun x => rat ϑ η x * conj (gr η (fun x => ρ x * u x) x)) ν ∧
      ∫ x, rat ϑ η x * conj (gr η (fun x => ρ x * u x) x) ∂ν = 0 := by
  classical
  have hνP := ae_notMem h hP
  set K : Set ℂ := c '' tsupport ρ with hK
  have hKc : IsCompact K := (isClosed_tsupport ρ).isCompact.image_of_continuousOn
    (c.continuousOn.mono hρs)
  have hKt : K ⊆ c.target := by rintro _ ⟨x, hx, rfl⟩; exact c.map_source (hρs hx)
  have hoff : ∀ w ∈ c.target, w ∉ K → c.symm w ∉ tsupport ρ := fun w hw hwK hx =>
    hwK ⟨_, hx, c.right_inv hw⟩
  have hρ0 : ∀ x ∉ tsupport ρ, ρ =ᶠ[𝓝 x] fun _ => 0 := fun x hx =>
    notMem_tsupport_iff_eventuallyEq.1 hx
  have hρd : ∀ w ∈ c.target, DifferentiableAt ℝ (fun w => ρ (c.symm w)) w := fun w hw =>
    (hρ.contDiffAt (c.open_target.mem_nhds hw)).differentiableAt one_ne_zero
  -- the product rule
  have hprod : ∀ x ∈ c.source, x ∉ P →
      gr η (fun x => ρ x * u x) x = ρ x * gr η u x + u x * gr η ρ x := by
    intro x hx hxP
    have hcx := c.map_source hx
    have d1 := hρd _ hcx
    have d2 := differentiableAt_change hc (chart_mem_maximalAtlas x) hx (mem_chart_source ℂ x)
      (hud x hxP)
    rw [gr_eq hc hx (hP0 x hxP) (d1.mul d2), cg_mul d1 d2, gr_spec hc hx (hP0 x hxP) d1,
      gr_spec hc hx (hP0 x hxP) d2]
    have := coeff_ne_zero hc hx (hP0 x hxP)
    simp only [c.left_inv hx]
    field_simp
  have hprod' : ∀ x ∉ P, gr η (fun x => ρ x * u x) x = ρ x * gr η u x + u x * gr η ρ x := by
    intro x hxP
    by_cases hx : x ∈ c.source
    · exact hprod x hx hxP
    · have h0 := hρ0 x fun h => hx (hρs h)
      rw [gr_eq_zero h0, gr_eq_zero (h0.mono fun y hy => by simp [show ρ y = 0 from hy]),
        show ρ x = 0 from h0.self_of_nhds]
      simp
  obtain ⟨Cρ, hCρ⟩ := (isCompact_univ (X := X)).exists_bound_of_continuousOn hρc.continuousOn
  obtain ⟨Cu, hCu⟩ := (isCompact_univ (X := X)).exists_bound_of_continuousOn hu.continuousOn
  have hsupp : ∀ x ∉ c.source, rat ϑ η x * conj (gr η ρ x) = 0 := fun x hx => by
    rw [gr_eq_zero (hρ0 x fun h => hx (hρs h))]; simp
  -- the exceptional set in the chart
  have hEc : (c '' (P ∩ c.source)).Finite := (hP.inter_of_left _).image _
  have hE : ∀ w ∈ c.target, w ∉ c '' (P ∩ c.source) → c.symm w ∉ P := fun w hw hwE hx =>
    hwE ⟨_, ⟨hx, c.map_target hw⟩, c.right_inv hw⟩
  have haeE : ∀ᵐ w : ℂ, w ∉ c '' (P ∩ c.source) :=
    measure_eq_zero_iff_ae_notMem.1 (hEc.countable.measure_zero volume)
  -- the plane integrand
  have hplane : ∀ f : X → ℝ, ∀ w ∈ c.target, w ∉ c '' (P ∩ c.source) →
      DifferentiableAt ℝ (fun w => f (c.symm w)) w →
      (‖η.coeff c w‖ ^ 2 : ℝ) • (rat ϑ η (c.symm w) * conj (gr η f (c.symm w))) =
        ϑ.coeff c w * conj (cg (fun w => f (c.symm w)) w) := by
    intro f w hw hwE hd
    have hx := c.map_target hw
    have hr := c.right_inv hw
    have e1 := rat_spec (ϑ := ϑ) hc hx (hP0 _ (hE w hw hwE))
    have e2 := gr_spec hc hx (hP0 _ (hE w hw hwE)) (by rwa [hr])
    rw [hr] at e1 e2
    rw [e1, e2, map_mul, Complex.real_smul, Complex.ofReal_pow, ← Complex.mul_conj']
    ring
  have hint1 : Integrable (fun x => rat ϑ η x * conj (gr η ρ x)) ν := by
    rw [integrable_chart hη h hc hsupp]
    have a1 : IntegrableOn (fun w => ϑ.coeff c w * conj (cg (fun w => ρ (c.symm w)) w)) K :=
      (((continuousOn_coeff hϑ hc).continuousOn.mono hKt).mul
        (Complex.continuous_conj.comp_continuousOn
          ((continuousOn_cg c.open_target hρ).mono hKt))).integrableOn_compact hKc
    have a2 : IntegrableOn (fun w => ϑ.coeff c w * conj (cg (fun w => ρ (c.symm w)) w))
        c.target := by
      refine IntegrableOn.of_forall_sdiff_eq_zero a1 c.open_target.measurableSet fun w hw => ?_
      have b1 : (fun w => ρ (c.symm w)) =ᶠ[𝓝 w] fun _ => 0 :=
        ((c.continuousAt_symm hw.1).tendsto).eventually (hρ0 _ (hoff w hw.1 hw.2))
      rw [cg_congr b1]
      simp [cg]
    refine a2.congr ?_
    filter_upwards [ae_restrict_mem c.open_target.measurableSet, ae_restrict_of_ae haeE]
      with w hw hwE using (hplane ρ w hw hwE (hρd w hw)).symm
  have hint : Integrable (fun x => rat ϑ η x * conj (gr η (fun x => ρ x * u x) x)) ν := by
    have a1 := hi.bdd_mul (f := fun x => (ρ x : ℂ)) (c := Cρ)
      (Complex.continuous_ofReal.comp hρc).aestronglyMeasurable
      (Eventually.of_forall fun x => by simpa using hCρ x (mem_univ x))
    have a2 := hint1.bdd_mul (f := fun x => (u x : ℂ)) (c := Cu)
      (Complex.continuous_ofReal.comp hu).aestronglyMeasurable
      (Eventually.of_forall fun x => by simpa using hCu x (mem_univ x))
    refine (a1.add a2).congr ?_
    filter_upwards [hνP] with x hx
    rw [Pi.add_apply, hprod' x hx, map_add, map_mul, map_mul, Complex.conj_ofReal,
      Complex.conj_ofReal]
    ring
  refine ⟨hint, ?_⟩
  have hsupp' : ∀ x ∉ c.source, rat ϑ η x * conj (gr η (fun x => ρ x * u x) x) = 0 := fun x hx => by
    rw [gr_eq_zero ((hρ0 x fun h => hx (hρs h)).mono fun y hy => by
      simp [show ρ y = 0 from hy])]
    simp
  -- the function in the plane
  let Q : ℂ → ℝ := fun w => if w ∈ c.target then ρ (c.symm w) * u (c.symm w) else 0
  have hQt : ∀ w ∈ c.target, Q =ᶠ[𝓝 w] fun w => ρ (c.symm w) * u (c.symm w) := fun w hw => by
    filter_upwards [c.open_target.mem_nhds hw] with y hy
    simp only [Q, hy, ↓reduceIte]
  have hQK : ∀ w ∉ K, Q w = 0 := fun w hw => by
    by_cases hwt : w ∈ c.target
    · simp only [Q, hwt, ↓reduceIte, (show ρ (c.symm w) = 0 from
        (hρ0 _ (hoff w hwt hw)).self_of_nhds), zero_mul]
    · simp only [Q, hwt, ↓reduceIte]
  have hQc : Continuous Q := by
    refine continuous_iff_continuousAt.2 fun w => ?_
    by_cases hwt : w ∈ c.target
    · exact ((hρc.continuousAt.comp (c.continuousAt_symm hwt)).mul
        (hu.continuousAt.comp (c.continuousAt_symm hwt))).congr (hQt w hwt).symm
    · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
      filter_upwards [hKc.isClosed.isOpen_compl.mem_nhds fun h => hwt (hKt h)] with y hy
        using (hQK y hy).symm
  have hud' : ∀ w ∈ c.target, w ∉ c '' (P ∩ c.source) →
      DifferentiableAt ℝ (fun w => ρ (c.symm w) * u (c.symm w)) w := fun w hw hwE => by
    refine (hρd w hw).mul ?_
    have := differentiableAt_change hc (chart_mem_maximalAtlas _) (c.map_target hw)
      (mem_chart_source ℂ _) (hud _ (hE w hw hwE))
    rwa [c.right_inv hw] at this
  -- comparison of the integrands
  have hcmp : ∀ w ∈ c.target, w ∉ c '' (P ∩ c.source) →
      (‖η.coeff c w‖ ^ 2 : ℝ) • (rat ϑ η (c.symm w) *
        conj (gr η (fun x => ρ x * u x) (c.symm w))) =
      -Complex.I * (ϑ.coeff c w * (Complex.I * (fderiv ℝ Q w 1 : ℝ) -
        (fderiv ℝ Q w Complex.I : ℝ))) := fun w hw hwE => by
    rw [hplane (fun x => ρ x * u x) w hw hwE (hud' w hw hwE), stokes_integrand,
      cg_congr (hQt w hw)]
    linear_combination ((ϑ.coeff c w * conj (cg (fun w => ρ (c.symm w) * u (c.symm w)) w))) *
      Complex.I_mul_I
  have hoffK : ∀ w ∉ c.target, ϑ.coeff c w * (Complex.I * (fderiv ℝ Q w 1 : ℝ) -
        (fderiv ℝ Q w Complex.I : ℝ)) = 0 := fun w hw => by
    have : Q =ᶠ[𝓝 w] fun _ => 0 := by
      filter_upwards [hKc.isClosed.isOpen_compl.mem_nhds fun h => hw (hKt h)] with y hy
        using hQK y hy
    rw [this.fderiv_eq]; simp
  have hcae : (fun w => (‖η.coeff c w‖ ^ 2 : ℝ) • (rat ϑ η (c.symm w) *
        conj (gr η (fun x => ρ x * u x) (c.symm w)))) =ᵐ[volume.restrict c.target] fun w =>
      -Complex.I * (ϑ.coeff c w * (Complex.I * (fderiv ℝ Q w 1 : ℝ) -
        (fderiv ℝ Q w Complex.I : ℝ))) := by
    filter_upwards [ae_restrict_mem c.open_target.measurableSet, ae_restrict_of_ae haeE]
      with w hw hwE using hcmp w hw hwE
  have hQi : Integrable fun w => ϑ.coeff c w * (Complex.I * (fderiv ℝ Q w 1 : ℝ) -
        (fderiv ℝ Q w Complex.I : ℝ)) := by
    have a1 := ((integrable_chart hη h hc hsupp').1 hint).congr hcae
    have a2 := a1.const_mul Complex.I
    have a3 : IntegrableOn (fun w => ϑ.coeff c w * (Complex.I * (fderiv ℝ Q w 1 : ℝ) -
        (fderiv ℝ Q w Complex.I : ℝ))) c.target := by
      refine a2.congr (Eventually.of_forall fun w => ?_)
      dsimp only
      rw [← mul_assoc, mul_neg, Complex.I_mul_I, neg_neg, one_mul]
    refine (integrableOn_iff_integrable_of_support_subset fun w hw => ?_).1 a3
    by_contra h'
    exact hw (hoffK w h')
  rw [integral_chart hη h hc hsupp', integral_congr_ae hcae, integral_const_mul,
    setIntegral_eq_integral_of_forall_compl_eq_zero fun w hw => hoffK w hw,
    plane_stokes c.open_target hKc hKt hEc.countable (continuousOn_coeff hϑ hc) hQc hQK
      (fun w hw hwE => ((hud' w hw hwE).congr_of_eventuallyEq (hQt w hw))) hQi, mul_zero]

/-- **Stokes' formula**: `∫ ϑ ∧ du = 0` for a holomorphic form `ϑ` and a continuous function `u`
with exceptional points -/
theorem stokes [CompactSpace X] (h : IsEnergy η ν) {P : Set X} (hP : P.Finite)
    (hP0 : ∀ x ∉ P, η x ≠ 0) {ϑ : OneForm X} (hϑ : ∀ x, ϑ.HolomorphicAt x) {u : X → ℝ}
    (hu : Continuous u)
    (hud : ∀ x ∉ P, DifferentiableAt ℝ (fun w => u ((chartAt ℂ x).symm w)) (chartAt ℂ x x))
    (hi : Integrable (fun x => rat ϑ η x * conj (gr η u x)) ν)
    {ι : Type*} [Fintype ι] {c : ι → OpenPartialHomeomorph X ℂ}
    (hc : ∀ i, c i ∈ maximalAtlas 𝓘(ℂ) 1 X) {ρ : ι → X → ℝ}
    (hρc : ∀ i, Continuous (ρ i))
    (hρ : ∀ i, ∀ c ∈ maximalAtlas 𝓘(ℂ) 1 X, ContDiffOn ℝ 1 (fun w => ρ i (c.symm w)) c.target)
    (hρs : ∀ i, tsupport (ρ i) ⊆ (c i).source) (hρ1 : ∀ x, ∑ i, ρ i x = 1) :
    ∫ x, rat ϑ η x * conj (gr η u x) ∂ν = 0 := by
  have hp := fun i => stokes_piece hη h hP hP0 hϑ hu hud hi (hc i) (hρc i) (hρ i _ (hc i)) (hρs i)
  have h1 : ∫ x, ∑ i, rat ϑ η x * conj (gr η (fun x => ρ i x * u x) x) ∂ν = 0 := by
    rw [integral_finsetSum _ fun i _ => (hp i).1]
    exact Finset.sum_eq_zero fun i _ => (hp i).2
  rw [← h1]
  refine integral_congr_ae ?_
  have hνP := ae_notMem h hP
  filter_upwards [hνP] with x hx
  rw [← Finset.mul_sum, ← map_sum]
  congr 2
  have hcx := chart_mem_maximalAtlas (I := 𝓘(ℂ)) (n := 1) x
  have hs := mem_chart_source ℂ x
  have hd : ∀ i, DifferentiableAt ℝ (fun w => ρ i ((chartAt ℂ x).symm w) *
      u ((chartAt ℂ x).symm w)) (chartAt ℂ x x) := fun i =>
    (((hρ i _ hcx).contDiffAt ((chartAt ℂ x).open_target.mem_nhds
      ((chartAt ℂ x).map_source hs))).differentiableAt one_ne_zero).mul (hud x hx)
  unfold gr
  rw [← Finset.sum_div, ← cg_sum _ fun i _ => hd i]
  congr 2
  ext w
  rw [← Finset.sum_mul, hρ1, one_mul]

end General

end Sat17
end RationalBilliards
