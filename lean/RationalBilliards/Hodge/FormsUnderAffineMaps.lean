/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Strata.FlatAreaAffine
import RationalBilliards.Strata.RelativePaths

/-!
# Holomorphic forms under affine homeomorphisms with conformal linear part

An affine homeomorphism `f : (S₀, α) → (S₀, β)` with linear part `1` is a biholomorphic map of the
two Riemann surfaces, the marked points included (removable singularities).  So a holomorphic form
`ϑ` of `β` has a pullback `f^* ϑ`, a holomorphic form of `α`:

* `mdifferentiableAt_of_affine`: `f` is holomorphic at every point;
* `exists_pull`: `f^* ϑ` is holomorphic, has the periods `∫_γ f^* ϑ = ∫_{f γ} ϑ` along relative
  paths, and the energy of `ϑ`;
* `smulS α c`: the translation structure `c ω` on the same Riemann surface;
* `exists_pull_rot`: the same for a linear part that is a rotation: "the isometric action of
  rotations" (tex 1045–1047) on the surfaces;
* `pathPeriod_affine`: the period of `β` along `f γ` is `B` times that of `α` along `γ`.
-/

open MeasureTheory Set Filter Topology Metric Dynamics
open scoped ENNReal Manifold Real MatrixGroups

namespace RationalBilliards
namespace Sat14

open TauCeti.RiemannSurface

/-! ## Pullback of one-forms -/

namespace Pull

open TauCeti.RiemannSurface.OneForm IsManifold

variable {X Y : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [TopologicalSpace Y]
  [ChartedSpace ℂ Y]

/-- pullback of a complex covector field by a map -/
noncomputable def pullback (ω : OneForm Y) (f : X → Y) : OneForm X :=
  fun x => (ω (f x)).comp (mfderiv 𝓘(ℂ) 𝓘(ℂ) f x)

/-- in coordinates, `f^*(h dw) = h(f) f' dz` -/
theorem coeff_pullback (ω : OneForm Y) {f : X → Y} {x : X}
    {e : OpenPartialHomeomorph X ℂ} {d : OpenPartialHomeomorph Y ℂ}
    (he : e ∈ maximalAtlas 𝓘(ℂ) 1 X) (hd : d ∈ maximalAtlas 𝓘(ℂ) 1 Y)
    (hx : x ∈ e.source) (hfx : f x ∈ d.source) (hf : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f x) :
    (pullback ω f).coeff e (e x) =
      ω.coeff d (d (f x)) * deriv ((d ∘ f) ∘ e.symm) (e x) := by
  have hω := ω.coeff_smul_mvfderiv hd (d.map_source hfx)
  rw [d.left_inv hfx] at hω
  have hdf := mdifferentiableAt_of_mem_maximalAtlas hd hfx
  rw [coeff_eq_iff _ he hx, mul_smul, ← mvfderiv_eq_deriv_smul he hx]
  apply ContinuousLinearMap.ext
  intro v
  change _ = ω (f x) (mfderiv 𝓘(ℂ) 𝓘(ℂ) f x v)
  rw [← hω]
  simp only [smul_apply, mvfderiv_comp_apply x hdf hf]

variable [IsManifold 𝓘(ℂ) 1 X] [IsManifold 𝓘(ℂ) 1 Y]

/-- pullback by a holomorphic map preserves holomorphic forms -/
theorem holomorphicAt {ω : OneForm Y} {f : X → Y} {x : X} (hω : ω.HolomorphicAt (f x))
    (hf : ∀ y, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f y)
    (hg : AnalyticAt ℂ ((chartAt ℂ (f x) ∘ f) ∘ (chartAt ℂ x).symm) (chartAt ℂ x x)) :
    (pullback ω f).HolomorphicAt x := by
  have hω' : AnalyticAt ℂ (ω.coeff (chartAt ℂ (f x)))
      (((chartAt ℂ (f x) ∘ f) ∘ (chartAt ℂ x).symm) (chartAt ℂ x x)) := by
    simpa only [Function.comp_apply, (chartAt ℂ x).left_inv (mem_chart_source ℂ x)] using
      (holomorphicAt_def ω (f x)).mp hω
  refine (holomorphicAt_def _ x).mpr (((hω'.comp hg).mul hg.deriv).congr ?_)
  let e := chartAt ℂ x
  let d := chartAt ℂ (f x)
  have hfx : ∀ᶠ y in 𝓝 x, f y ∈ d.source :=
    (hf x).continuousAt.eventually (d.open_source.mem_nhds (mem_chart_source ℂ (f x)))
  have he := e.continuousAt_symm (e.map_source (mem_chart_source ℂ x))
  filter_upwards [e.open_target.mem_nhds (e.map_source (mem_chart_source ℂ x)),
    he.eventually (by simpa only [e.left_inv (mem_chart_source ℂ x)] using hfx)] with z hz hzf
  have h := coeff_pullback ω (chart_mem_maximalAtlas x) (chart_mem_maximalAtlas (f x))
    (e.map_target hz) hzf (hf _)
  simpa only [e, d, (chartAt ℂ x).right_inv hz, Pi.mul_apply, Function.comp_apply] using h.symm

end Pull

/-! ## Translation surfaces -/

section Surface

variable {S₀ : Type} [TopologicalSpace S₀] [T2Space S₀] [CompactSpace S₀] [ConnectedSpace S₀]
  [bc : ChartedSpace ℂ S₀] [IsManifold 𝓘(ℝ, ℂ) ((⊤ : ℕ∞) : WithTop ℕ∞) S₀] {m : ℕ}
  {p₀ : Fin m → S₀} {κ : Fin m → ℕ}

open Cx Sat13

/-- a map of the surface as a map of the two Riemann surfaces -/
def mapC (α β : TranslationStructure S₀ p₀ κ) (f : S₀ → S₀) : Cx α → Cx β := f

/-- **in complex coordinates an affine homeomorphism with linear part `1` is holomorphic**, also at
the marked points -/
theorem analyticAt_affine {α β : TranslationStructure S₀ p₀ κ} {f : S₀ ≃ₜ S₀}
    (h : IsAffineHomeo α β 1 f) {z : OpenPartialHomeomorph (Cx α) ℂ} (hz : z ∈ atlas ℂ (Cx α))
    {w : OpenPartialHomeomorph (Cx β) ℂ} (hw : w ∈ atlas ℂ (Cx β)) {x : S₀}
    (hzx : toC α x ∈ z.source) (hwx : toC β (f x) ∈ w.source) :
    AnalyticAt ℂ (fun u => Z β w (f (Zs α z u))) (Z α z x) := by
  have hrel : ∀ y, y ∉ range p₀ → ∀ v : ℂ, β.complexCovector (f y)
      ((show ℂ →L[ℝ] ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f y) v) = α.complexCovector y v := by
    intro y hy v
    have h1 := h.form y hy v
    rw [Matrix.one_mulVec] at h1
    exact Complex.ext (congrFun h1 0) (congrFun h1 1)
  set u₀ : ℂ := Z α z x with hu₀
  have hu₀t : u₀ ∈ z.target := z.map_source hzx
  have hx₀ : Zs α z u₀ = x := Zs_Z hzx
  let F : ℂ → ℂ := fun u => Z β w (f (Zs α z u))
  have hZsc : ContinuousAt (Zs α z) u₀ := (contMDiffAt_Zs hz hu₀t).continuousAt
  have hZst : Tendsto (Zs α z) (𝓝 u₀) (𝓝 x) := by
    have := hZsc.tendsto; rwa [hx₀] at this
  have hfst : Tendsto (fun u => f (Zs α z u)) (𝓝 u₀) (𝓝 (f x)) :=
    (f.continuous.tendsto x).comp hZst
  have hN : ∀ᶠ u in 𝓝 u₀, u ∈ z.target ∧ toC β (f (Zs α z u)) ∈ w.source ∧
      Zs α z u ∉ range p₀ \ {x} := by
    have a1 : ∀ᶠ u in 𝓝 u₀, toC β (f (Zs α z u)) ∈ w.source :=
      hfst.eventually (IsOpen.mem_nhds (X := S₀) (s := toC β ⁻¹' w.source)
        (w.open_source) hwx)
    have a2 : ∀ᶠ u in 𝓝 u₀, Zs α z u ∉ range p₀ \ {x} :=
      hZst.eventually (((finite_range p₀).subset sdiff_subset).isClosed.isOpen_compl.mem_nhds
        fun hh => hh.2 rfl)
    filter_upwards [z.open_target.mem_nhds hu₀t, a1, a2] with u b1 b2 b3 using ⟨b1, b2, b3⟩
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1 hN
  have hpt : ∀ u ∈ Metric.ball u₀ r \ {u₀}, Zs α z u ∉ range p₀ := by
    rintro u ⟨hu, hne⟩ hmem
    refine (hball u hu).2.2 ⟨hmem, fun h1 => hne ?_⟩
    have h2 : Zs α z u = x := h1
    rw [mem_singleton_iff, hu₀, ← h2, Z_Zs (hball u hu).1]
  have hder : ∀ u ∈ Metric.ball u₀ r \ {u₀}, DifferentiableAt ℂ F u := by
    intro u hu
    have hp := hpt u hu
    obtain ⟨hut, hws, -⟩ := hball u hu.1
    obtain ⟨D, hD, hDv⟩ := chart_rel hz hw hut (h.mdifferentiableAt hp) hws (hrel _ hp)
    have hc : (om β).coeff w (F u) ≠ 0 := coeff_ne_zero hw hws (h.notMem hp)
    have hD' : HasDerivAt F ((om α).coeff z u / (om β).coeff w (F u)) u := by
      rw [hasDerivAt_iff_hasFDerivAt]
      refine hasFDerivAt_of_restrictScalars ℝ hD (ContinuousLinearMap.ext fun v => ?_)
      have e := hDv v
      simp only [ContinuousLinearMap.coe_restrictScalars',
        ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]
      rw [mul_div_assoc', eq_comm, eq_div_iff hc, mul_comm, e, mul_comm]
    exact hD'.differentiableAt
  have hFc : ContinuousAt F u₀ := by
    have a1 : ContinuousAt (Z β w) (f (Zs α z u₀)) := by
      rw [hx₀]; exact (contMDiffAt_Z hw hwx).continuousAt
    exact a1.comp (f := fun u => f (Zs α z u)) (f.continuous.continuousAt.comp hZsc)
  have hFd : DifferentiableOn ℂ F (Metric.ball u₀ r) :=
    (Complex.differentiableOn_compl_singleton_and_continuousAt_iff (Metric.ball_mem_nhds _ hr)).1
      ⟨fun u hu => (hder u hu).differentiableWithinAt, hFc⟩
  exact hFd.analyticAt (Metric.ball_mem_nhds _ hr)

/-- **an affine homeomorphism with linear part `1` is a holomorphic map** -/
theorem mdifferentiableAt_of_affine {α β : TranslationStructure S₀ p₀ κ} {f : S₀ ≃ₜ S₀}
    (h : IsAffineHomeo α β 1 f) (x : Cx α) :
    MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (mapC α β f) x := by
  rw [mdifferentiableAt_iff]
  refine ⟨(f.continuous.continuousAt : ContinuousAt f x), ?_⟩
  have h1 := analyticAt_affine h (chart_mem_atlas ℂ x) (chart_mem_atlas ℂ (mapC α β f x))
    (x := x) (mem_chart_source ℂ x) (mem_chart_source ℂ (mapC α β f x))
  have h2 := h1.differentiableAt.differentiableWithinAt (s := univ)
  simp only [writtenInExtChartAt, extChartAt, mfld_simps]
  exact h2

/-- the real derivative of a holomorphic map is its complex derivative -/
lemma hasMFDerivAt_restrict {X Y : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    [TopologicalSpace Y] [ChartedSpace ℂ Y] {f : X → Y} {x : X}
    (hf : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f x) :
    HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f x
      ((show ℂ →L[ℂ] ℂ from mfderiv 𝓘(ℂ) 𝓘(ℂ) f x).restrictScalars ℝ : ℂ →L[ℝ] ℂ) := by
  have h := hf.hasMFDerivAt
  exact ⟨h.1, h.2.restrictScalars ℝ⟩

/-- the pullback of a form of `β` -/
noncomputable def pull {α β : TranslationStructure S₀ p₀ κ} (f : S₀ ≃ₜ S₀)
    (ϑ : @OneForm S₀ _ β.complexCharts) : @OneForm S₀ _ α.complexCharts :=
  Pull.pullback (X := Cx α) (Y := Cx β) ϑ (mapC α β f)

/-- the value of the pullback on a tangent vector of the base surface -/
lemma pull_apply {α β : TranslationStructure S₀ p₀ κ} {f : S₀ ≃ₜ S₀} (h : IsAffineHomeo α β 1 f)
    (ϑ : @OneForm S₀ _ β.complexCharts) {y : S₀} (hf : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f y)
    (v : ℂ) :
    (show ℂ →L[ℂ] ℂ from pull (α := α) f ϑ y)
        ((show ℂ →L[ℝ] ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (toC α) y) v) =
      (show ℂ →L[ℂ] ℂ from ϑ (f y))
        ((show ℂ →L[ℝ] ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (toC β) (f y))
          ((show ℂ →L[ℝ] ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f y) v)) := by
  have h1 := hasMFDerivAt_restrict (mdifferentiableAt_of_affine h (toC α y))
  have h2 := ((contMDiff_toC α y).mdifferentiableAt one_ne_zero).hasMFDerivAt
  have h3 := ((contMDiff_toC β (f y)).mdifferentiableAt one_ne_zero).hasMFDerivAt
  have h4 := HasMFDerivAt.comp y h1 h2
  have h5 := HasMFDerivAt.comp y h3 hf.hasMFDerivAt
  have h6 := congrArg (fun L : ℂ →L[ℝ] ℂ => L v) (hasMFDerivAt_unique h4 h5)
  exact congrArg (show ℂ →L[ℂ] ℂ from ϑ (f y)) h6

/-- a form of the Riemann surface of `α`, as a form on `Cx α` -/
def asC (α : TranslationStructure S₀ p₀ κ) (ϑ : @OneForm S₀ _ α.complexCharts) : OneForm (Cx α) := ϑ

/-- the pullback has the energy of the form -/
theorem energy_pull {α β : TranslationStructure S₀ p₀ κ} {f : S₀ ≃ₜ S₀} (h : IsAffineHomeo α β 1 f)
    (ϑ : @OneForm S₀ _ β.complexCharts) : energy β ϑ = energy α (pull f ϑ) := by
  have h1 : IsEnergy (X := Cx α) (asC α (pull (S₀ := S₀) (α := α) f ϑ))
      (energyMeas (S₀ := S₀) α (pull f ϑ)) := energyMeas_spec α _
  have h2 : IsEnergy (X := Cx β) (asC β ϑ) (energyMeas (S₀ := S₀) β ϑ) := energyMeas_spec β ϑ
  have h3 := energy_homeo (X := Cx α) (Y := Cx β) h1 h2 f finite_empty zero_le_one ?_
  · rw [ENNReal.ofReal_one, one_mul] at h3; exact h3
  intro z hz w hw u hu _ hfu
  have hzu : toC α (Zs α z u) ∈ z.source := Zs_mem hu
  have ha := analyticAt_affine h hz hw (x := Zs α z u) hzu hfu
  rw [Z_Zs hu] at ha
  have hd := ha.differentiableAt.hasDerivAt
  refine ⟨_, hd.hasFDerivAt.restrictScalars ℝ, ?_⟩
  have hc := Pull.coeff_pullback (X := Cx α) (Y := Cx β) (asC β ϑ) (f := mapC α β f)
    (x := toC α (Zs (S₀ := S₀) α z u))
    (IsManifold.subset_maximalAtlas hz) (IsManifold.subset_maximalAtlas hw) hzu hfu
    (mdifferentiableAt_of_affine h _)
  have e1 : z (toC α (Zs (S₀ := S₀) α z u)) = u := Z_Zs hu
  rw [e1] at hc
  have e2 := det_mul_complex (deriv (fun u => Z β w (f (Zs α z u))) u)
  refine (congrArg₂ (· * ·) (congrArg abs e2) rfl).trans ?_
  refine Eq.trans ?_ (congrArg (fun a : ℂ => 1 * ‖a‖ ^ 2) hc).symm
  rw [abs_of_nonneg (sq_nonneg _), norm_mul, mul_pow, one_mul, mul_comm]
  rfl

/-- **Pullback of a holomorphic form**: it is holomorphic, has the periods of `ϑ` on the image
paths, and the energy of `ϑ` -/
theorem exists_pull {α β : TranslationStructure S₀ p₀ κ} {f : S₀ ≃ₜ S₀} (h : IsAffineHomeo α β 1 f)
    (ϑ : @OneForm S₀ _ β.complexCharts)
    (hϑ : ∀ x, @OneForm.HolomorphicAt S₀ _ β.complexCharts ϑ x) :
    ∃ η : @OneForm S₀ _ α.complexCharts,
      (∀ x, @OneForm.HolomorphicAt S₀ _ α.complexCharts η x) ∧
      (∀ i j γ, Sat11Top.IsRelPath p₀ κ i j γ →
        Sat11Top.formPeriod α η γ = Sat11Top.formPeriod β ϑ (f ∘ γ)) ∧
      energy β ϑ = energy α η := by
  refine ⟨pull f ϑ, fun x => ?_, fun i j γ hγ => ?_, ?_⟩
  · exact Pull.holomorphicAt (X := Cx α) (Y := Cx β) (f := mapC α β f) (x := x) (hϑ (f x))
      (mdifferentiableAt_of_affine h) (analyticAt_affine h (chart_mem_atlas ℂ (toC α x))
        (chart_mem_atlas ℂ (toC β (f x))) (mem_chart_source ℂ (toC α x))
        (mem_chart_source ℂ (toC β (f x))))
  · unfold Sat11Top.formPeriod
    rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
    have hp := hγ.interior t ht
    have hf := h.mdifferentiableAt hp
    have hg := (hγ.contMDiffAt t ht).mdifferentiableAt one_ne_zero
    have h1 := pull_apply h ϑ hf
      (mfderiv 𝓘(ℝ) 𝓘(ℝ, ℂ) γ t ((NormedSpace.fromTangentSpace t).symm 1))
    rw [mfderiv_comp t hf hg]
    exact h1
  · exact energy_pull h ϑ

/-- the translation structure `c ω`, on the same Riemann surface -/
noncomputable def smulS (α : TranslationStructure S₀ p₀ κ) (c : ℂ) (hc : c ≠ 0) :
    TranslationStructure S₀ p₀ κ :=
  have hα : ∀ x, (om α).HolomorphicAt x := α.holomorphic
  have hol : ∀ x, (c • om α).HolomorphicAt x := fun x => (hα x).const_smul c
  ⟨α.complexCharts, α.isRiemannSurface, α.contMDiff_id_toComplex,
    α.contMDiff_id_fromComplex, c • om α, hol,
    (let ⟨y, hy⟩ := α.ne_zero; ⟨y, fun h => hy ((smul_eq_zero.1 h).resolve_left hc)⟩),
    (by
      refine Eq.trans ?_ α.divisor_eq
      refine (?_ : (c • om α).divisor = (om α).divisor)
      ext x
      rw [OneForm.coeff_divisor (fun y => (hol y).meromorphicAt),
        OneForm.coeff_divisor (fun y => (hα y).meromorphicAt), OneForm.order_const_smul hc])⟩

/-- **Pullback under an affine homeomorphism whose linear part is a rotation** -/
theorem exists_pull_rot {α β : TranslationStructure S₀ p₀ κ} {B : Matrix (Fin 2) (Fin 2) ℝ}
    {f : S₀ ≃ₜ S₀} (h : IsAffineHomeo α β B f) {c : ℂ} (hc : c ≠ 0)
    (hB : ∀ v : ℂ, B.mulVec ![v.re, v.im] = ![(c * v).re, (c * v).im])
    (ϑ : @OneForm S₀ _ β.complexCharts)
    (hϑ : ∀ x, @OneForm.HolomorphicAt S₀ _ β.complexCharts ϑ x) :
    ∃ η : @OneForm S₀ _ α.complexCharts,
      (∀ x, @OneForm.HolomorphicAt S₀ _ α.complexCharts η x) ∧
      (∀ i j γ, Sat11Top.IsRelPath p₀ κ i j γ →
        Sat11Top.formPeriod α η γ = Sat11Top.formPeriod β ϑ (f ∘ γ)) ∧
      energy β ϑ = energy α η := by
  have h1 : IsAffineHomeo (smulS α c hc) β 1 f :=
    ⟨h.map_marked, h.smooth, h.smooth_symm, fun x hx v => by
      rw [h.form x hx v, Matrix.one_mulVec, TranslationStructure.realCovector_def, hB]
      rfl⟩
  exact exists_pull h1 ϑ hϑ

/-- **The period along an image path** is the image of the period under the linear part -/
theorem pathPeriod_affine {α β : TranslationStructure S₀ p₀ κ} {B : Matrix (Fin 2) (Fin 2) ℝ}
    {f : S₀ ≃ₜ S₀} (h : IsAffineHomeo α β B f) (hB : B.det ≠ 0) {i j : Fin m} {γ : ℝ → S₀}
    (hγ : Sat11Top.IsRelPath p₀ κ i j γ) :
    β.pathPeriod (f ∘ γ) = matC B (α.pathPeriod γ) := by
  have hinj : Function.Injective (matC B).toLinearMap := by
    refine LinearMap.ker_eq_bot.1 (not_not.1 fun hk => hB ?_)
    rw [← matC_det]
    exact LinearMap.det_eq_zero_iff_ker_ne_bot.2 hk
  let L : ℂ ≃L[ℝ] ℂ := ContinuousLinearEquiv.ofBijective (matC B)
    (LinearMap.ker_eq_bot.2 hinj)
    (LinearMap.range_eq_top.2 (LinearMap.surjective_of_injective hinj))
  have hL : ∀ v, matC B v = L v := fun v => rfl
  rw [TranslationStructure.pathPeriod_def, TranslationStructure.pathPeriod_def, hL,
    intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one,
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo, ← L.integral_comp_comm]
  refine setIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
  have hp := hγ.interior t ht
  have hf := h.mdifferentiableAt hp
  have hg := (hγ.contMDiffAt t ht).mdifferentiableAt one_ne_zero
  rw [mfderiv_comp t hf hg, ← hL]
  exact (matC_apply B (h.form (γ t) hp _)).symm

end Surface

end Sat14
end RationalBilliards
