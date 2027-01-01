/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Strata.Moduli
import RationalBilliards.Strata.NaturalCoordinates
import RationalBilliards.Strata.EmbeddedDisks
import RationalBilliards.Strata.FormNearPoint
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# The systole is upper semicontinuous, from the modules below `Axioms/External.lean`

Paper v14, Section 2.3 uses this implicitly.  **`Usc.upperSemicontinuous_sys`** proves it; the theorem
`Background.upperSemicontinuous_sys` of `Axioms/External.lean` quotes it (it was an axiom up to
round 20).
This file imports nothing that depends on `Axioms/External.lean`.  For this reason it contains
copies, in the namespace `Usc`, of about seventy lemmas of later files (named at
the head of each section).  The new part is the last section:

* `period_eq_zero`: let every saddle connection of `b` have length at least `s`.  If a relative path
  `δ` satisfies `|∫₀ᵗ δ^* ω_b| < s` for all `t`, its period is zero.  (The exponential map of the
  cone disk of radius `s` at `δ 0` exists, `Sat13.cone_exp`; the path lifts to it, and only the
  centre of the disk lies over a marked point.)
* `saddle_start`, `exists_saddle_path`: a saddle connection with holonomy `c` is, after a change of
  time, a relative path of class `C¹` with velocity `θ'(τ) c`;
* `exists_saddle`: every structure with a nonzero period has a saddle connection;
* `eventually_saddle`: a saddle connection leaves one of nearly the same length on nearby
  structures;
* **`upperSemicontinuous_sys`**.

No `sorry`, no axiom.
-/

open Set Filter Topology Metric MeasureTheory Dynamics
open scoped Manifold MatrixGroups ENNReal ContDiff

namespace RationalBilliards
namespace Usc

set_option linter.unusedSectionVars false

/-! ### From `Strata/SystoleDistortion.lean` -/

namespace Sat6

section

open RationalBilliards.Sat13 RationalBilliards.Sat10Top Cx TauCeti.RiemannSurface
  Sat6

variable {S₀ : Type} [TopologicalSpace S₀] [T2Space S₀] [CompactSpace S₀] [ConnectedSpace S₀]
  [ChartedSpace ℂ S₀] [IsManifold 𝓘(ℝ, ℂ) ((⊤ : ℕ∞) : WithTop ℕ∞) S₀] {m : ℕ}
  {p₀ : Fin m → S₀} {κ : Fin m → ℕ}

/-- **an affine homeomorphism maps saddle connections to saddle connections**, and multiplies the
holonomy by its linear part.  The interior of a saddle connection avoids the marked points, so the
derivative at the zeros does not matter. -/
theorem saddle_affine {α β : TranslationStructure S₀ p₀ κ}
    {B : Matrix (Fin 2) (Fin 2) ℝ} {f : S₀ ≃ₜ S₀} (h : IsAffineHomeo α β B f)
    (hB : IsUnit B.det) {γ : ℝ → S₀} {c : ℂ} (hγ : IsSaddleConnection α γ c) :
    IsSaddleConnection β (f ∘ γ) ⟨B 0 0 * c.re + B 0 1 * c.im, B 1 0 * c.re + B 1 1 * c.im⟩ := by
  refine ⟨f.continuous.comp_continuousOn hγ.continuousOn, ?_, ?_,
    fun t ht => h.notMem (hγ.interior t ht), fun h0 => hγ.ne_zero ?_,
    fun t ht => (h.mdifferentiableAt (hγ.interior t ht)).comp t (hγ.mdifferentiableAt t ht),
    fun t ht => ?_⟩
  · obtain ⟨i, hi⟩ := hγ.left
    exact ⟨i, by rw [Function.comp_apply, ← hi, h.map_marked]⟩
  · obtain ⟨i, hi⟩ := hγ.right
    exact ⟨i, by rw [Function.comp_apply, ← hi, h.map_marked]⟩
  · have h1 : B 0 0 * c.re + B 0 1 * c.im = 0 := congrArg Complex.re h0
    have h2 : B 1 0 * c.re + B 1 1 * c.im = 0 := congrArg Complex.im h0
    rw [Matrix.det_fin_two] at hB
    refine Complex.ext ((mul_eq_zero.1 ?_).resolve_left hB.ne_zero)
      ((mul_eq_zero.1 ?_).resolve_left hB.ne_zero)
    · linear_combination B 1 1 * h1 - B 0 1 * h2
    · linear_combination B 0 0 * h2 - B 1 0 * h1
  · have hv := hγ.velocity t ht
    have hd := hγ.mdifferentiableAt t ht
    have hdf := h.mdifferentiableAt (hγ.interior t ht)
    have h1 := h.form (γ t) (hγ.interior t ht)
      (mfderiv 𝓘(ℝ) 𝓘(ℝ, ℂ) γ t ((NormedSpace.fromTangentSpace t).symm 1))
    have e0 := congrFun h1 0
    have e1 := congrFun h1 1
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at e0 e1
    have hβ : pathVelocity β (f ∘ γ) t = β.complexCovector (f (γ t))
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f (γ t)
          (mfderiv 𝓘(ℝ) 𝓘(ℝ, ℂ) γ t ((NormedSpace.fromTangentSpace t).symm 1))) := by
      simp only [pathVelocity]
      rw [mfderiv_comp t hdf hd]
      rfl
    rw [← hv, hβ]
    exact Complex.ext e0 e1

end

end Sat6

/-! ### From `Strata/SystoleCompactBound.lean` -/

namespace Sat10Top

section

open RationalBilliards.Sat13 RationalBilliards.Sat10Top Cx TauCeti.RiemannSurface
  Sat6 Sat10Top

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type*} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)}

/-- a marked diffeomorphism maps saddle connections to saddle connections with the same holonomy -/
theorem saddle_map {S₀ : Type} [TopologicalSpace S₀]
    [T2Space S₀] [CompactSpace S₀] [ConnectedSpace S₀] [ChartedSpace ℂ S₀]
    [IsManifold 𝓘(ℝ, ℂ) ((⊤ : ℕ∞) : WithTop ℕ∞) S₀] {p₀ : Fin m → S₀}
    {α₁ α₂ : TranslationStructure S₀ p₀ κ} (h : α₁.IsMarkedDiffeoEquiv α₂) {γ : ℝ → S₀} {c : ℂ}
    (hγ : IsSaddleConnection α₁ γ c) : ∃ γ' : ℝ → S₀, IsSaddleConnection α₂ γ' c := by
  obtain ⟨f, hf⟩ := IsAffineHomeo.of_markedDiffeo h
  have h1 := Sat6.saddle_affine hf (by simp) hγ
  have e : (⟨(1 : Matrix (Fin 2) (Fin 2) ℝ) 0 0 * c.re + (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 1 * c.im,
      (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 0 * c.re + (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 1 * c.im⟩ : ℂ) =
        c := by
    apply Complex.ext <;> simp
  rw [e] at h1
  exact ⟨_, h1⟩

end

end Sat10Top

/-! ### From `Strata/FlatDistance.lean` -/

namespace Sat12Com

section

open RationalBilliards.Sat13 RationalBilliards.Sat10Top Cx TauCeti.RiemannSurface
  Sat6 Sat10Top Sat12Com

variable {S₀ : Type} [TopologicalSpace S₀] [T2Space S₀] [CompactSpace S₀] [ConnectedSpace S₀]
  [bc : ChartedSpace ℂ S₀] [IsManifold 𝓘(ℝ, ℂ) ((⊤ : ℕ∞) : WithTop ℕ∞) S₀] {m : ℕ}
  {p₀ : Fin m → S₀} {κ : Fin m → ℕ}

/-- `f` is a primitive of `ω` at `y` -/
def IsPrimAt (α : TranslationStructure S₀ p₀ κ) (f : S₀ → ℂ) (y : S₀) : Prop :=
  ∃ L : TangentSpace 𝓘(ℝ, ℂ) y →L[ℝ] ℂ,
    HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f y L ∧ ∀ v, L v = α.complexCovector y v

/-- the velocity of a path is the derivative of a primitive along it -/
theorem hasDerivAt_prim {α : TranslationStructure S₀ p₀ κ} {f : S₀ → ℂ} {γ : ℝ → S₀} {t : ℝ}
    (hf : IsPrimAt α f (γ t)) (hγ : MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ, ℂ) γ t) :
    HasDerivAt (fun s => f (γ s)) (pathVelocity α γ t) t := by
  obtain ⟨L, hL, hLv⟩ := hf
  let D : ℝ →L[ℝ] ℂ := mfderiv 𝓘(ℝ) 𝓘(ℝ, ℂ) γ t
  let L' : ℂ →L[ℝ] ℂ := L
  have h1 : HasFDerivAt (f ∘ γ) (L'.comp D) t :=
    (HasMFDerivAt.comp t hL hγ.hasMFDerivAt).hasFDerivAt
  exact h1.hasDerivAt.congr_deriv (hLv _)

/-- the velocity depends on the germ of the path only -/
theorem pathVelocity_congr (α : TranslationStructure S₀ p₀ κ) {γ γ' : ℝ → S₀} {t : ℝ}
    (h : γ =ᶠ[𝓝 t] γ') : pathVelocity α γ t = pathVelocity α γ' t := by
  have h1 := h.self_of_nhds
  have h2 := h.mfderiv_eq (I := 𝓘(ℝ)) (I' := 𝓘(ℝ, ℂ))
  let C : S₀ → ℂ → ℂ := fun x v => α.complexCovector x v
  change C (γ t) ((show ℝ →L[ℝ] ℂ from mfderiv 𝓘(ℝ) 𝓘(ℝ, ℂ) γ t) 1) =
    C (γ' t) ((show ℝ →L[ℝ] ℂ from mfderiv 𝓘(ℝ) 𝓘(ℝ, ℂ) γ' t) 1)
  rw [h1]
  exact congrArg (fun L : ℝ →L[ℝ] ℂ => C (γ' t) (L 1)) h2

variable (α : TranslationStructure S₀ p₀ κ)

/-- a function that is holomorphic near a point of a Riemann surface is `C¹` there -/
lemma contMDiffAt_real_of_holo {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
    [IsManifold 𝓘(ℂ) 1 S] {f : S → ℂ} {x : S}
    (h : ∀ᶠ y in 𝓝 x, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f y) :
    ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 f x := by
  set c := chartAt ℂ x with hc
  have hx : x ∈ c.source := mem_chart_source ℂ x
  have h1 : ∀ᶠ z in 𝓝 (c x), DifferentiableAt ℂ (f ∘ c.symm) z := by
    have h2 : Tendsto c.symm (𝓝 (c x)) (𝓝 x) := by
      have := c.continuousAt_symm (c.map_source hx)
      rwa [ContinuousAt, c.left_inv hx] at this
    filter_upwards [h2.eventually h, c.open_target.mem_nhds (c.map_source hx)] with z hz hzt
    exact mdifferentiableAt_iff_differentiableAt.1
      (hz.comp z (mdifferentiableAt_atlas_symm (chart_mem_atlas ℂ x) hzt))
  have h3 : ContDiffAt ℝ 1 (f ∘ c.symm) (c x) :=
    ((Complex.analyticAt_iff_eventually_differentiableAt.2 h1).contDiffAt (n := 1)).restrict_scalars
      ℝ
  rw [contMDiffAt_iff]
  refine ⟨h.self_of_nhds.continuousAt, ?_⟩
  simpa [extChartAt, hc] using h3.contDiffWithinAt

/-- **`C¹` primitives of `ω`** in the base smooth structure -/
theorem exists_c1_prim (x : S₀) : ∃ f : S₀ → ℂ, ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 f x ∧
    ∀ᶠ y in 𝓝 x, IsPrimAt α f y := by
  obtain ⟨f, hf, hdf⟩ := @Sat10Top.OneFormAux.exists_mvfderiv_eventuallyEq
    S₀ _ α.complexCharts α.isRiemannSurface α.ω x (α.holomorphic x)
  refine ⟨f, ?_, ?_⟩
  · have h1 := @contMDiffAt_real_of_holo S₀ _ α.complexCharts α.isRiemannSurface f x hf
    exact @ContMDiffAt.comp ℝ _ ℂ _ _ ℂ _ 𝓘(ℝ, ℂ) S₀ _ ℂ _ _ ℂ _ 𝓘(ℝ, ℂ) S₀ _
      ℂ _ _ ℂ _ 𝓘(ℝ, ℂ) ℂ _ bc α.complexCharts _ id 1 f x h1 (α.contMDiff_id_toComplex x)
  · filter_upwards [hf, hdf] with y h1 h2
    obtain ⟨L, hL, hLv⟩ := @Sat10Top.hasMFDerivAt_real S₀ _ α.complexCharts f y h1
    have h3 := @ContMDiffAt.mdifferentiableAt ℝ _ ℂ _ _ ℂ _ 𝓘(ℝ, ℂ) S₀ _ bc ℂ _ _ ℂ _ 𝓘(ℝ, ℂ) S₀ _
      α.complexCharts id y 1 (α.contMDiff_id_toComplex y) one_ne_zero
    have h5 := @MDifferentiableAt.hasMFDerivAt ℝ _ ℂ _ _ ℂ _ 𝓘(ℝ, ℂ) S₀ _ bc ℂ _ _ ℂ _ 𝓘(ℝ, ℂ) S₀
      _ α.complexCharts id y h3
    have h4 := @HasMFDerivAt.comp ℝ _ ℂ _ _ ℂ _ 𝓘(ℝ, ℂ) S₀ _ bc ℂ _ _ ℂ _ 𝓘(ℝ, ℂ) S₀ _
      α.complexCharts ℂ _ _ ℂ _ 𝓘(ℝ, ℂ) ℂ _ _ id y f _ _ hL h5
    refine ⟨_, h4, fun v => ?_⟩
    rw [TranslationStructure.complexCovector_def, ← h2]
    exact hLv _

end

end Sat12Com

/-! ### From `Sec14_Billiards/Cylinders.lean` -/

namespace Sat18Cnt

section

open RationalBilliards.Sat13 RationalBilliards.Sat10Top Cx TauCeti.RiemannSurface
  Sat6 Sat10Top Sat12Com Sat18Cnt

variable {S₀ : Type} [TopologicalSpace S₀] [T2Space S₀] [CompactSpace S₀] [ConnectedSpace S₀]
  [ChartedSpace ℂ S₀] [IsManifold 𝓘(ℝ, ℂ) ((⊤ : ℕ∞) : WithTop ℕ∞) S₀] {m : ℕ}
  {p₀ : Fin m → S₀} {κ : Fin m → ℕ}

/-- reparametrization at one time -/
lemma velocity_comp (α : TranslationStructure S₀ p₀ κ) {γ : ℝ → S₀} {σ : ℝ → ℝ} {t s' : ℝ}
    (hγ : MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ, ℂ) γ (σ t)) (hσ : HasDerivAt σ s' t) :
    pathVelocity α (γ ∘ σ) t = s' • pathVelocity α γ (σ t) := by
  obtain ⟨f, hf⟩ := Sat10Top.exists_local_prim α (γ (σ t))
  have h2 := (Sat12Com.hasDerivAt_prim (t := σ t) hf.self_of_nhds hγ).scomp t hσ
  exact (Sat12Com.hasDerivAt_prim (γ := γ ∘ σ) hf.self_of_nhds
    (hγ.comp t hσ.differentiableAt.mdifferentiableAt)).unique h2

end

end Sat18Cnt

/-! ### From `Hodge/SmallRepresentative.lean` -/

namespace Sat12Com

section

open RationalBilliards.Sat13 RationalBilliards.Sat10Top Cx TauCeti.RiemannSurface
  Sat6 Sat10Top Sat12Com Sat18Cnt

variable {S₀ : Type} [TopologicalSpace S₀] [T2Space S₀] [CompactSpace S₀] [ConnectedSpace S₀]
  [bc : ChartedSpace ℂ S₀] [IsManifold 𝓘(ℝ, ℂ) ((⊤ : ℕ∞) : WithTop ℕ∞) S₀] {m : ℕ}
  {p₀ : Fin m → S₀} {κ : Fin m → ℕ}

omit [T2Space S₀] [CompactSpace S₀] [ConnectedSpace S₀] bc
  [IsManifold 𝓘(ℝ, ℂ) ((⊤ : ℕ∞) : WithTop ℕ∞) S₀] in
/-- a form in a chart of the maximal atlas -/
lemma form_apply [ChartedSpace ℂ S₀] {c : OpenPartialHomeomorph S₀ ℂ}
    (hc : c ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 S₀) {y : S₀} (hy : y ∈ c.source) :
    MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) c y ∧ ∀ (η : OneForm S₀) (v : TangentSpace 𝓘(ℂ) y),
      η y v = η.coeff c (c y) * mvfderiv 𝓘(ℂ) c y v := by
  refine ⟨(TauCeti.mdifferentiable_of_mem_maximalAtlas hc).mdifferentiableAt hy, fun η v => ?_⟩
  have h := (OneForm.coeff_eq_iff η hc hy).1 rfl
  rw [← h]
  rfl

/-- the velocity of a path as a tangent vector of the Riemann surface of `α` -/
noncomputable def vecC (α : TranslationStructure S₀ p₀ κ) (γ : ℝ → S₀) (t : ℝ) :
    @TangentSpace ℂ _ ℂ _ _ ℂ _ 𝓘(ℂ) S₀ _ α.complexCharts (γ t) :=
  (@tangentSpaceCastModel ℂ _ ℂ _ _ ℂ _ 𝓘(ℂ) S₀ _ α.complexCharts (γ t)).symm
    ((@tangentSpaceCastModel ℝ _ ℂ _ _ ℂ _ 𝓘(ℝ, ℂ) S₀ _ α.complexCharts (γ t))
      (@mfderiv ℝ _ ℂ _ _ ℂ _ 𝓘(ℝ, ℂ) S₀ _ _ ℂ _ _ ℂ _ 𝓘(ℝ, ℂ) S₀ _ α.complexCharts id (γ t)
        (mfderiv 𝓘(ℝ) 𝓘(ℝ, ℂ) γ t ((NormedSpace.fromTangentSpace t).symm 1))))

/-- the value of a form on the velocity: the integrand of `Sat11Top.formPeriod` -/
noncomputable def formVel (α : TranslationStructure S₀ p₀ κ)
    (η : @OneForm S₀ _ α.complexCharts) (γ : ℝ → S₀) (t : ℝ) : ℂ := η (γ t) (vecC α γ t)

lemma formVel_ω (α : TranslationStructure S₀ p₀ κ) (γ : ℝ → S₀) (t : ℝ) :
    formVel α α.ω γ t = pathVelocity α γ t := rfl

/-- the derivative of a holomorphic function along a path -/
theorem hasDerivAt_holo (α : TranslationStructure S₀ p₀ κ) {f : S₀ → ℂ} {γ : ℝ → S₀} {t : ℝ}
    (hf : @MDifferentiableAt ℂ _ ℂ _ _ ℂ _ 𝓘(ℂ) S₀ _ α.complexCharts ℂ _ _ ℂ _ 𝓘(ℂ) ℂ _ _ f (γ t))
    (hγ : MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ, ℂ) γ t) :
    HasDerivAt (fun s => f (γ s))
      (@mvfderiv ℂ _ ℂ _ _ ℂ _ 𝓘(ℂ) S₀ _ α.complexCharts ℂ _ _ f (γ t) (vecC α γ t)) t := by
  obtain ⟨L, hL, hLv⟩ := @Sat10Top.hasMFDerivAt_real S₀ _ α.complexCharts f (γ t) hf
  have h3 := @ContMDiffAt.mdifferentiableAt ℝ _ ℂ _ _ ℂ _ 𝓘(ℝ, ℂ) S₀ _ bc ℂ _ _ ℂ _ 𝓘(ℝ, ℂ) S₀ _
    α.complexCharts id (γ t) 1 (α.contMDiff_id_toComplex (γ t)) one_ne_zero
  have h5 := @MDifferentiableAt.hasMFDerivAt ℝ _ ℂ _ _ ℂ _ 𝓘(ℝ, ℂ) S₀ _ bc ℂ _ _ ℂ _ 𝓘(ℝ, ℂ) S₀ _
    α.complexCharts id (γ t) h3
  have h4 := @HasMFDerivAt.comp ℝ _ ℂ _ _ ℂ _ 𝓘(ℝ, ℂ) S₀ _ bc ℂ _ _ ℂ _ 𝓘(ℝ, ℂ) S₀ _
    α.complexCharts ℂ _ _ ℂ _ 𝓘(ℝ, ℂ) ℂ _ _ id (γ t) f _ _ hL h5
  let D : ℝ →L[ℝ] ℂ := mfderiv 𝓘(ℝ) 𝓘(ℝ, ℂ) γ t
  let L' : ℂ →L[ℝ] ℂ := L.comp (@mfderiv ℝ _ ℂ _ _ ℂ _ 𝓘(ℝ, ℂ) S₀ _ bc ℂ _ _ ℂ _ 𝓘(ℝ, ℂ) S₀ _
    α.complexCharts id (γ t))
  have h1 : HasFDerivAt (f ∘ γ) (L'.comp D) t :=
    (HasMFDerivAt.comp t h4 hγ.hasMFDerivAt).hasFDerivAt
  exact h1.hasDerivAt.congr_deriv (hLv _)

/-- **the velocity in a chart**: `η(γ') = h(w) w'` for `η = h dw` -/
theorem exists_vel_chart (α : TranslationStructure S₀ p₀ κ) {c : OpenPartialHomeomorph S₀ ℂ}
    (hc : c ∈ @IsManifold.maximalAtlas ℂ _ ℂ _ _ ℂ _ 𝓘(ℂ) 1 S₀ _ α.complexCharts) {γ : ℝ → S₀}
    {t : ℝ} (hγ : MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ, ℂ) γ t) (ht : γ t ∈ c.source) :
    ∃ w' : ℂ, HasDerivAt (fun s => c (γ s)) w' t ∧ ∀ η : @OneForm S₀ _ α.complexCharts,
      formVel α η γ t = @OneForm.coeff S₀ _ α.complexCharts η c (c (γ t)) * w' := by
  obtain ⟨h1, h2⟩ := @form_apply S₀ _ α.complexCharts c hc (γ t) ht
  exact ⟨_, hasDerivAt_holo α h1 hγ, fun η => h2 η _⟩

end

end Sat12Com

/-! ### From `Hodge/DisksFromCharts.lean` -/

namespace Sat12Com

section

open RationalBilliards.Sat13 RationalBilliards.Sat10Top Cx TauCeti.RiemannSurface
  Sat6 Sat10Top Sat12Com Sat18Cnt

variable {S₀ : Type} [TopologicalSpace S₀] [T2Space S₀] [CompactSpace S₀] [ConnectedSpace S₀]
  [bc : ChartedSpace ℂ S₀] [IsManifold 𝓘(ℝ, ℂ) ((⊤ : ℕ∞) : WithTop ℕ∞) S₀] {m : ℕ}
  {p₀ : Fin m → S₀} {κ : Fin m → ℕ}

omit [T2Space S₀] [CompactSpace S₀] [ConnectedSpace S₀] bc
  [IsManifold 𝓘(ℝ, ℂ) ((⊤ : ℕ∞) : WithTop ℕ∞) S₀] in
/-- the inverse of a complex chart is `C¹` over the reals -/
lemma contMDiffAt_symm_real [ChartedSpace ℂ S₀] [IsManifold 𝓘(ℂ) 1 S₀]
    {c : OpenPartialHomeomorph S₀ ℂ} (hc : c ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 S₀) {z : ℂ}
    (hz : z ∈ c.target) : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 c.symm z := by
  have h1 : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) 1 c.symm z :=
    (contMDiffOn_symm_of_mem_maximalAtlas hc).contMDiffAt (c.open_target.mem_nhds hz)
  rw [contMDiffAt_iff] at h1 ⊢
  refine ⟨h1.1, ?_⟩
  have h2 := h1.2
  simp only [extChartAt, mfld_simps, contDiffWithinAt_univ] at h2 ⊢
  exact h2.restrict_scalars ℝ

end

end Sat12Com

/-! ### From `Strata/NaturalChartsSystole.lean` -/

namespace Sat13

section

open RationalBilliards.Sat13 RationalBilliards.Sat10Top Cx TauCeti.RiemannSurface
  Sat6 Sat10Top Sat12Com Sat18Cnt Sat13

variable {S₀ : Type} [TopologicalSpace S₀] [T2Space S₀] [CompactSpace S₀] [ConnectedSpace S₀]
  [bc : ChartedSpace ℂ S₀] [IsManifold 𝓘(ℝ, ℂ) ((⊤ : ℕ∞) : WithTop ℕ∞) S₀] {m : ℕ}
  {p₀ : Fin m → S₀} {κ : Fin m → ℕ}

open Classical in
/-- the order of `ω` at a point: the sum of the orders of the marked points there -/
theorem order_eq_sum (α : TranslationStructure S₀ p₀ κ) (x : S₀) :
    @OneForm.order S₀ _ α.complexCharts α.ω x =
      (((∑ i, if p₀ i = x then κ i else 0 : ℕ) : ℤ) : WithTop ℤ) := by
  have hmer : ∀ y, @OneForm.MeromorphicAt S₀ _ α.complexCharts α.ω y :=
    fun y => @OneForm.HolomorphicAt.meromorphicAt S₀ _ α.complexCharts α.ω y (α.holomorphic y)
  have h1 := @OneForm.coeff_divisor S₀ _ α.complexCharts α.isRiemannSurface α.ω _ hmer x
  have h2 : @OneForm.order S₀ _ α.complexCharts α.ω x ≠ ⊤ := fun h => by
    obtain ⟨y, hy⟩ := α.ne_zero
    have h3 := (@Sat10Top.OneFormAux.order_eq_top_iff_eq_zero S₀ _ α.complexCharts
      α.isRiemannSurface α.ω _ α.holomorphic x).1 h
    exact hy (congrFun h3 y)
  rw [α.divisor_eq] at h1
  have hadd : ∀ s : Finset (Fin m), TauCeti.AlgebraicGeometry.WeilDivisor.coeff
      (∑ i ∈ s, (κ i : ℤ) • TauCeti.AlgebraicGeometry.WeilDivisor.ofPoint (p₀ i)) x =
        ((∑ i ∈ s, if p₀ i = x then κ i else 0 : ℕ) : ℤ) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih =>
      rw [Finset.sum_insert hi, TauCeti.AlgebraicGeometry.WeilDivisor.coeff_add, ih,
        TauCeti.AlgebraicGeometry.WeilDivisor.coeff_zsmul, Finset.sum_insert hi]
      push_cast
      congr 1
      by_cases h : p₀ i = x
      · subst h; simp
      · simp [h, Ne.symm h]
  rw [hadd] at h1
  rw [← WithTop.coe_untop₀_of_ne_top h2, ← h1]

open Classical in
/-- the order as a function -/
noncomputable def ordFun (p₀ : Fin m → S₀) (κ : Fin m → ℕ) (x : S₀) : ℕ :=
  ∑ i, if p₀ i = x then κ i else 0

omit [TopologicalSpace S₀] [T2Space S₀] [CompactSpace S₀] [ConnectedSpace S₀] bc
  [IsManifold 𝓘(ℝ, ℂ) ((⊤ : ℕ∞) : WithTop ℕ∞) S₀] in
lemma ordFun_unmarked {x : S₀} (hx : x ∉ range p₀) : ordFun p₀ κ x = 0 :=
  Finset.sum_eq_zero fun i _ => ite_eq_right fun h => hx ⟨i, h⟩

/-- the natural coordinates of `α` -/
def IsNatural (α : TranslationStructure S₀ p₀ κ) (𝓛 : FlatLoc S₀ (range p₀)) : Prop :=
  𝓛.k = ordFun p₀ κ ∧ ∀ x,
    𝓛.c x ∈ @IsManifold.maximalAtlas ℂ _ ℂ _ _ ℂ _ 𝓘(ℂ) 1 S₀ _ α.complexCharts ∧
      ∀ w ∈ ball (0 : ℂ) (𝓛.δ x),
        @OneForm.coeff S₀ _ α.complexCharts α.ω (𝓛.c x) w = (𝓛.k x + 1 : ℂ) * w ^ 𝓛.k x

theorem exists_natural (α : TranslationStructure S₀ p₀ κ) :
    ∃ 𝓛 : FlatLoc S₀ (range p₀), IsNatural α 𝓛 := by
  obtain ⟨𝓛, h1, h2⟩ := @exists_flatLoc S₀ _ α.complexCharts α.isRiemannSurface α.ω _
    α.holomorphic (range p₀) (finite_range p₀) (ordFun p₀ κ) (order_eq_sum α)
    fun x hx => ordFun_unmarked hx
  exact ⟨𝓛, h1, fun x => ⟨(h2 x).1, by rw [h1]; exact (h2 x).2⟩⟩

/-- **a radial path that joins two zeros is a saddle connection** -/
theorem saddle_of_bad {α : TranslationStructure S₀ p₀ κ} {𝓛 : FlatLoc S₀ (range p₀)}
    (h𝓛 : IsNatural α 𝓛) {p : S₀} (hp : p ∈ range p₀) {e : ℂ → S₀} {ζ : ℂ} (hζ : ζ ≠ 0)
    (he : Exp 𝓛 p e ‖ζ‖) (hb : Bad 𝓛 p e ζ) :
    ∃ γ, IsSaddleConnection α γ (ζ ^ (𝓛.k p + 1)) := by
  obtain ⟨y, hy, hev⟩ := hb
  have hζn := norm_pos_iff.2 hζ
  set n := 𝓛.k p with hn
  let γ : ℝ → S₀ := fun t => if t < 1 then e (ray n ζ t) else y
  have hγ : ∀ t < 1, γ =ᶠ[𝓝 t] fun t => e (ray n ζ t) := fun t ht => by
    filter_upwards [Iio_mem_nhds ht] with s hs
    simp only [γ, show s < 1 from hs, ↓reduceIte]
  have hγ1 : γ 1 = y := by simp [γ]
  have hsol : ∀ t ∈ Ioo (0 : ℝ) 1,
      Sol 𝓛 γ (fun t => (t : ℂ) * ζ ^ (n + 1)) t := fun t ht =>
    (he.sol_ray hζ le_rfl ht).congr (hγ t ht.2)
  -- the local expression of the path
  have hloc : ∀ t ∈ Ioo (0 : ℝ) 1, MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ, ℂ) γ t ∧
      pathVelocity α γ t = ζ ^ (n + 1) := fun t ht => by
    have hs := hsol t ht
    set c := 𝓛.c (γ t) with hc
    obtain ⟨hcm, hco⟩ := h𝓛.2 (γ t)
    have h0 : (0 : ℂ) ∈ c.target := 𝓛.ball_sub _ (mem_ball_self (𝓛.δ_pos _))
    have hsrc : ∀ᶠ s in 𝓝 t, γ s ∈ c.source :=
      hs.cont.eventually (c.open_source.mem_nhds (𝓛.mem _))
    have h1 : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 c.symm (0 : ℂ) := by
      have h2 := @contMDiffAt_symm_real S₀ _ α.complexCharts α.isRiemannSurface c hcm 0 h0
      exact @ContMDiffAt.comp ℝ _ ℂ _ _ ℂ _ 𝓘(ℝ, ℂ) ℂ _ ℂ _ _ ℂ _ 𝓘(ℝ, ℂ) S₀ _
        ℂ _ _ ℂ _ 𝓘(ℝ, ℂ) S₀ _ _ α.complexCharts bc c.symm 1 id 0
        (α.contMDiff_id_fromComplex (c.symm 0)) h2
    let θ : ℝ → ℂ := fun s => ((s - t : ℝ) : ℂ) * ζ ^ (n + 1)
    have hθ0 : θ t = 0 := by simp [θ]
    have hθ : HasDerivAt θ (ζ ^ (n + 1)) t := by
      have h2 : HasDerivAt (fun s : ℝ => ((s - t : ℝ) : ℂ)) ((1 : ℝ) : ℂ) t :=
        ((hasDerivAt_id t).sub_const t).ofReal_comp
      exact (h2.mul_const _).congr_deriv (by simp)
    have hcγ : (fun s => c (γ s)) =ᶠ[𝓝 t] θ := by
      filter_upwards [hs.dev] with s h2
      rw [h2]; simp only [θ]; push_cast; ring
    have hmd : MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ, ℂ) γ t := by
      have h2 : MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ, ℂ) (fun s => c.symm (θ s)) t :=
        MDifferentiableAt.comp (I' := 𝓘(ℝ, ℂ)) t (g := c.symm) (f := θ)
          (by rw [hθ0]; exact h1.mdifferentiableAt one_ne_zero)
          hθ.differentiableAt.mdifferentiableAt
      refine h2.congr_of_eventuallyEq ?_
      filter_upwards [hcγ, hsrc] with s h3 h4
      rw [← h3, c.left_inv h4]
    refine ⟨hmd, ?_⟩
    obtain ⟨w', hw', hη⟩ := exists_vel_chart α hcm hmd (𝓛.mem _)
    have h3 := hη α.ω
    rw [formVel_ω, 𝓛.c_self, hco 0 (mem_ball_self (𝓛.δ_pos _)), 𝓛.k_zero _ hs.notMem] at h3
    rw [h3, (hw'.congr_of_eventuallyEq hcγ.symm).unique hθ]
    simp
  refine ⟨γ, ⟨?_, ?_, ?_, fun t ht => (hsol t ht).notMem, pow_ne_zero _ hζ,
    fun t ht => (hloc t ht).1, fun t ht => (hloc t ht).2⟩⟩
  · intro t ht
    rcases ht.2.lt_or_eq with h1 | h1
    · refine ContinuousAt.continuousWithinAt ?_
      have h2 : ContinuousAt (fun t => e (ray n ζ t)) t := by
        refine ContinuousAt.comp (g := e) (he.continuousAt (mem_ball_zero_iff.2 ?_))
          (continuous_ray n ζ).continuousAt
        exact norm_ray_lt n hζ ht.1 h1
      exact h2.congr (hγ t h1).symm
    · subst h1
      obtain ⟨a, ha⟩ := hev.choice
      have h2 : Tendsto (fun τ => a τ ^ (𝓛.k y + 1)) (𝓝[<] 1) (𝓝 0) := by
        have h3 : ContinuousAt (fun τ : ℝ => ((τ - 1 : ℝ) : ℂ) * ζ ^ (n + 1)) 1 := by fun_prop
        have h4 := h3.tendsto
        simp only [sub_self, Complex.ofReal_zero, zero_mul] at h4
        exact (h4.mono_left nhdsWithin_le_nhds).congr' (ha.mono fun τ h => h.2.2.symm)
      have h5 : Tendsto γ (𝓝[<] 1) (𝓝 (γ 1)) := by
        rw [hγ1]
        refine (tendsto_center (𝓛 := 𝓛) y h2).congr' ?_
        filter_upwards [ha, self_mem_nhdsWithin] with τ h3 h4
        simp only [γ, show τ < 1 from h4, ↓reduceIte]
        exact h3.2.1.symm
      have h6 : ContinuousWithinAt γ (Iic 1) 1 := by
        rw [← insert_Iio, continuousWithinAt_insert_self]; exact h5
      exact h6.mono fun s hs => hs.2
  · have : γ 0 = p := by simp only [γ, zero_lt_one, ↓reduceIte, ray_zero, he.zero]
    rw [this]; exact hp
  · rw [hγ1]; exact hy

/-- the root of a positive number of order `k + 1` -/
noncomputable def rt (k : ℕ) (s : ℝ) : ℝ := s ^ (((k + 1 : ℕ) : ℝ)⁻¹)

lemma rt_pow (k : ℕ) {s : ℝ} (hs : 0 ≤ s) : rt k s ^ (k + 1) = s :=
  Real.rpow_inv_natCast_pow hs (Nat.succ_ne_zero k)

lemma rt_pos (k : ℕ) {s : ℝ} (hs : 0 < s) : 0 < rt k s := Real.rpow_pos_of_pos hs _

lemma lt_rt (k : ℕ) {s : ℝ} (hs : 0 ≤ s) {w : ℂ} : ‖w‖ < rt k s ↔ ‖w‖ ^ (k + 1) < s := by
  conv_rhs => rw [← rt_pow k hs]
  exact (pow_lt_pow_iff_left₀ (norm_nonneg _) (Real.rpow_nonneg hs _) (Nat.succ_ne_zero k)).symm

end

end Sat13

/-! ### From `Sec14_Billiards/CylindersSaddles.lean` -/

namespace Sat18Cnt

section

open RationalBilliards.Sat13 RationalBilliards.Sat10Top Cx TauCeti.RiemannSurface
  Sat6 Sat10Top Sat12Com Sat18Cnt Sat13

variable {S₀ : Type} [TopologicalSpace S₀] [T2Space S₀] [CompactSpace S₀] [ConnectedSpace S₀]
  [bc : ChartedSpace ℂ S₀] [IsManifold 𝓘(ℝ, ℂ) ((⊤ : ℕ∞) : WithTop ℕ∞) S₀] {m : ℕ}
  {p₀ : Fin m → S₀} {κ : Fin m → ℕ} {α : TranslationStructure S₀ p₀ κ}
  {𝓛 : FlatLoc S₀ (range p₀)}

/-- **a path with flat coordinate `t v` is a geodesic with velocity `v`** -/
theorem vel_of_sol (h𝓛 : IsNatural α 𝓛) {γ : ℝ → S₀} {v : ℂ} {t : ℝ}
    (hs : Sol 𝓛 γ (fun t => (t : ℂ) * v) t) :
    MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ, ℂ) γ t ∧ pathVelocity α γ t = v := by
  set c := 𝓛.c (γ t) with hc
  obtain ⟨hcm, hco⟩ := h𝓛.2 (γ t)
  have h0 : (0 : ℂ) ∈ c.target := 𝓛.ball_sub _ (mem_ball_self (𝓛.δ_pos _))
  have hsrc : ∀ᶠ s in 𝓝 t, γ s ∈ c.source :=
    hs.cont.eventually (c.open_source.mem_nhds (𝓛.mem _))
  have h1 : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 c.symm (0 : ℂ) := by
    have h2 := @contMDiffAt_symm_real S₀ _ α.complexCharts α.isRiemannSurface c hcm 0 h0
    exact @ContMDiffAt.comp ℝ _ ℂ _ _ ℂ _ 𝓘(ℝ, ℂ) ℂ _ ℂ _ _ ℂ _ 𝓘(ℝ, ℂ) S₀ _
      ℂ _ _ ℂ _ 𝓘(ℝ, ℂ) S₀ _ _ α.complexCharts bc c.symm 1 id 0
      (α.contMDiff_id_fromComplex (c.symm 0)) h2
  let θ : ℝ → ℂ := fun s => ((s - t : ℝ) : ℂ) * v
  have hθ0 : θ t = 0 := by simp [θ]
  have hθ : HasDerivAt θ v t := by
    have h2 : HasDerivAt (fun s : ℝ => ((s - t : ℝ) : ℂ)) ((1 : ℝ) : ℂ) t :=
      ((hasDerivAt_id t).sub_const t).ofReal_comp
    exact (h2.mul_const _).congr_deriv (by simp)
  have hcγ : (fun s => c (γ s)) =ᶠ[𝓝 t] θ := by
    filter_upwards [hs.dev] with s h2
    rw [h2]; simp only [θ]; push_cast; ring
  have hmd : MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ, ℂ) γ t := by
    have h2 : MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ, ℂ) (fun s => c.symm (θ s)) t :=
      MDifferentiableAt.comp (I' := 𝓘(ℝ, ℂ)) t (g := c.symm) (f := θ)
        (by rw [hθ0]; exact h1.mdifferentiableAt one_ne_zero)
        hθ.differentiableAt.mdifferentiableAt
    refine h2.congr_of_eventuallyEq ?_
    filter_upwards [hcγ, hsrc] with s h3 h4
    rw [← h3, c.left_inv h4]
  refine ⟨hmd, ?_⟩
  obtain ⟨w', hw', hη⟩ := exists_vel_chart α hcm hmd (𝓛.mem _)
  have h3 := hη α.ω
  rw [formVel_ω, 𝓛.c_self, hco 0 (mem_ball_self (𝓛.δ_pos _)), 𝓛.k_zero _ hs.notMem] at h3
  rw [h3, (hw'.congr_of_eventuallyEq hcγ.symm).unique hθ]
  simp

/-- **a regular geodesic with velocity `v` has flat coordinate `t v`** -/
theorem sol_of_vel (h𝓛 : IsNatural α 𝓛) {γ : ℝ → S₀} {v : ℂ} {t : ℝ} (hc : ContinuousAt γ t)
    (hreg : γ t ∉ range p₀) (hd : ∀ᶠ s in 𝓝 t, MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ, ℂ) γ s ∧
      pathVelocity α γ s = v) : Sol 𝓛 γ (fun t => (t : ℂ) * v) t := by
  refine ⟨hc, hreg, ?_⟩
  set c := 𝓛.c (γ t) with hcd
  obtain ⟨hcm, hco⟩ := h𝓛.2 (γ t)
  have hk : 𝓛.k (γ t) = 0 := 𝓛.k_zero _ hreg
  have h1 : ∀ᶠ s in 𝓝 t, γ s ∈ c.source ∧ c (γ s) ∈ ball (0 : ℂ) (𝓛.δ (γ t)) := by
    refine (hc.eventually (c.open_source.mem_nhds (𝓛.mem _))).and ?_
    refine ((c.continuousAt (𝓛.mem _)).comp hc).eventually (isOpen_ball.mem_nhds ?_)
    show c (γ t) ∈ _
    rw [𝓛.c_self]; exact mem_ball_self (𝓛.δ_pos _)
  obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff_ball.1 (h1.and hd)
  have hder : ∀ s ∈ ball t ε, HasDerivAt (fun s => c (γ s) - (s : ℂ) * v) 0 s := fun s hs => by
    obtain ⟨⟨h2, h3⟩, h4, h5⟩ := hb s hs
    obtain ⟨w', hw', hη⟩ := exists_vel_chart α hcm h4 h2
    have h6 := hη α.ω
    rw [formVel_ω, hco _ h3, hk, h5] at h6
    simp only [Nat.cast_zero, zero_add, pow_zero, mul_one, one_mul] at h6
    have h7 : HasDerivAt (fun s : ℝ => (s : ℂ) * v) v s := by
      have := ((hasDerivAt_id s).ofReal_comp).mul_const v
      simpa using this
    have := hw'.sub h7
    rwa [← h6, sub_self] at this
  have hconst := (convex_ball t ε).isPreconnected
  filter_upwards [ball_mem_nhds t hε] with s hs
  have h8 := isOpen_ball.is_const_of_deriv_eq_zero hconst
    (fun s hs => (hder s hs).differentiableAt.differentiableWithinAt)
    (fun s hs => (hder s hs).deriv) hs (mem_ball_self hε)
  have h9 : c (γ t) = 0 := 𝓛.c_self _
  rw [h9] at h8
  linear_combination h8

end

end Sat18Cnt

/-! ### From `Sec13_MarkedPoints/ConvergingStructures.lean` -/

namespace Sec13

section

open RationalBilliards.Sat13 RationalBilliards.Sat10Top Cx TauCeti.RiemannSurface
  Sat6 Sat10Top Sat12Com Sat18Cnt Sat13 Sec13

variable {S₀ : Type} [TopologicalSpace S₀] [T2Space S₀] [CompactSpace S₀] [ConnectedSpace S₀]
  [bc : ChartedSpace ℂ S₀] [IsManifold 𝓘(ℝ, ℂ) ((⊤ : ℕ∞) : WithTop ℕ∞) S₀] {m : ℕ}
  {p₀ : Fin m → S₀} {κ : Fin m → ℕ}

/-- (D) the form of `a` in the smooth chart `c`, at the point with coordinate `z` -/
noncomputable def cvL (a : TranslationStructure S₀ p₀ κ) (c : OpenPartialHomeomorph S₀ ℂ) (z : ℂ) :
    ℂ →L[ℝ] ℂ :=
  ((show ℂ →L[ℂ] ℂ from om a (toC a (c.symm z))).restrictScalars ℝ).comp
    ((show ℂ →L[ℝ] ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (toC a) (c.symm z)).comp
      (show ℂ →L[ℝ] ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) c.symm z))

lemma isManifold_one : IsManifold 𝓘(ℝ, ℂ) 1 S₀ :=
  IsManifold.of_le (n := ((⊤ : ℕ∞) : WithTop ℕ∞)) (by simp)

lemma contMDiffAt_c {c : OpenPartialHomeomorph S₀ ℂ} (hc : c ∈ atlas ℂ S₀) {y : S₀}
    (hy : y ∈ c.source) : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 c y := by
  have := isManifold_one (S₀ := S₀)
  exact contMDiffAt_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas hc) hy

lemma contMDiffAt_cs {c : OpenPartialHomeomorph S₀ ℂ} (hc : c ∈ atlas ℂ S₀) {z : ℂ}
    (hz : z ∈ c.target) : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 c.symm z := by
  have := isManifold_one (S₀ := S₀)
  exact contMDiffAt_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas hc) hz

/-- (D) **the forms of `a n` converge to that of `a₀`**, uniformly on compact sets of the smooth
charts -/
def Conv (a : ℕ → TranslationStructure S₀ p₀ κ) (a₀ : TranslationStructure S₀ p₀ κ) : Prop :=
  ∀ c ∈ atlas ℂ S₀, ∀ K ⊆ c.target, IsCompact K → ∀ ε > 0, ∀ᶠ n in atTop, ∀ z ∈ K, ∀ v,
    ‖cvL (a n) c z v - cvL a₀ c z v‖ ≤ ε * ‖v‖

/-- a real-linear map is small if it is small on `1` and `i` -/
lemma lin_le {L : ℂ →L[ℝ] ℂ} {ε : ℝ} (h1 : ‖L 1‖ ≤ ε / 2) (h2 : ‖L Complex.I‖ ≤ ε / 2) (v : ℂ) :
    ‖L v‖ ≤ ε * ‖v‖ := by
  have hv : v = v.re • (1 : ℂ) + v.im • Complex.I := by apply Complex.ext <;> simp
  have h0 : 0 ≤ ε / 2 := (norm_nonneg _).trans h1
  calc ‖L v‖ = ‖v.re • L 1 + v.im • L Complex.I‖ := by
        conv_lhs => rw [hv, map_add, map_smul, map_smul]
    _ ≤ |v.re| * ‖L 1‖ + |v.im| * ‖L Complex.I‖ := by
        refine (norm_add_le _ _).trans_eq ?_
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
    _ ≤ ‖v‖ * (ε / 2) + ‖v‖ * (ε / 2) := add_le_add
        (mul_le_mul (Complex.abs_re_le_norm v) h1 (norm_nonneg _) (norm_nonneg _))
        (mul_le_mul (Complex.abs_im_le_norm v) h2 (norm_nonneg _) (norm_nonneg _))
    _ = ε * ‖v‖ := by ring

/-- **a continuous family of structures** (PaperLib's `IsContinuousFamily`) converges in this
sense -/
theorem Conv.of_family {T : Type*} [TopologicalSpace T] {b : T → TranslationStructure S₀ p₀ κ}
    (hb : TranslationStructure.IsContinuousFamily b) {t : ℕ → T} {t₀ : T}
    (ht : Tendsto t atTop (𝓝 t₀)) : Conv (fun n => b (t n)) (b t₀) := by
  intro c hc K hKt hK ε hε
  have key : ∀ v : ℂ, ∀ᶠ n in atTop, ∀ z ∈ K, ‖cvL (b (t n)) c z v - cvL (b t₀) c z v‖ ≤ ε / 2 := by
    intro v
    let f : T → ℂ → ℂ := fun t z => cvL (b t) c z v
    have hf : ContinuousOn (Function.uncurry f) (univ ×ˢ K) := by
      have h1 := (hb c hc v).mono (prod_mono_right (s := (univ : Set T)) hKt)
      have h2 : ContinuousOn (fun q : T × ℂ => ((⟨(b q.1).realCovector (c.symm q.2)
          (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) c.symm q.2 ((NormedSpace.fromTangentSpace q.2).symm v)) 0,
          (b q.1).realCovector (c.symm q.2)
          (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) c.symm q.2 ((NormedSpace.fromTangentSpace q.2).symm v)) 1⟩ : ℂ)))
          (univ ×ˢ K) := by
        have a0 := (continuousOn_pi.1 h1) 0
        have a1 := (continuousOn_pi.1 h1) 1
        exact Complex.equivRealProdCLM.symm.continuous.comp_continuousOn (a0.prodMk a1)
      exact h2
    obtain ⟨u, hu, hu2⟩ := hK.mem_uniformity_of_prod hf (mem_univ t₀)
      (Metric.dist_mem_uniformity (half_pos hε))
    rw [nhdsWithin_univ] at hu
    filter_upwards [ht hu] with n hn z hz
    have := hu2 (t n) hn z hz
    have h3 : dist (f (t n) z) (f t₀ z) < ε / 2 := this
    rw [dist_eq_norm] at h3
    exact h3.le
  filter_upwards [key 1, key Complex.I] with n h1 h2 z hz v
  exact lin_le (L := cvL (b (t n)) c z - cvL (b t₀) c z) (h1 z hz) (h2 z hz) v

end

end Sec13

/-! ### From `Sec13_MarkedPoints/PeriodsAlongPaths.lean` -/

namespace Sec13

section

open RationalBilliards.Sat13 RationalBilliards.Sat10Top Cx TauCeti.RiemannSurface
  Sat6 Sat10Top Sat12Com Sat18Cnt Sat13 Sec13

variable {S₀ : Type} [TopologicalSpace S₀] [T2Space S₀] [CompactSpace S₀] [ConnectedSpace S₀]
  [bc : ChartedSpace ℂ S₀] [IsManifold 𝓘(ℝ, ℂ) ((⊤ : ℕ∞) : WithTop ℕ∞) S₀] {m : ℕ}
  {p₀ : Fin m → S₀} {κ : Fin m → ℕ}

/-- the velocity of a `C¹` path is continuous -/
lemma continuous_pathVelocity (α : TranslationStructure S₀ p₀ κ) {γ : ℝ → S₀}
    (hγ : ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) 1 γ) : Continuous (pathVelocity α γ) := by
  refine continuous_iff_continuousAt.2 fun t => ?_
  obtain ⟨f, hf, hfp⟩ := exists_c1_prim α (γ t)
  have h1 : ContDiffAt ℝ 1 (fun s => f (γ s)) t := contMDiffAt_iff_contDiffAt.1 (hf.comp t (hγ t))
  have h2 : ContinuousAt (deriv fun s => f (γ s)) t :=
    (h1.continuousAt_fderiv one_ne_zero).clm_apply continuousAt_const
  refine h2.congr ?_
  filter_upwards [hγ.continuous.continuousAt.eventually hfp] with s hs
  exact (hasDerivAt_prim hs (hγ.mdifferentiable one_ne_zero s)).deriv

end

end Sec13

/-! ### From `Sec13_MarkedPoints/ClosedForms.lean` -/

namespace Sec13

section

open RationalBilliards.Sat13 RationalBilliards.Sat10Top Cx TauCeti.RiemannSurface
  Sat6 Sat10Top Sat12Com Sat18Cnt Sat13 Sec13

/-- (D) a field of real-linear maps to `ℂ` on the tangent planes -/
abbrev FF (S : Type) := S → ℂ →L[ℝ] ℂ

variable {S T : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [TopologicalSpace T]
  [ChartedSpace ℂ T]

/-- (D) `f` has the derivative `L` at `x` -/
def HD (f : S → T) (L : ℂ →L[ℝ] ℂ) (x : S) : Prop := HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f x L

/-- the derivative -/
noncomputable def dm (f : S → T) (x : S) : ℂ →L[ℝ] ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f x

lemma HD.of_contMDiffAt {f : S → T} {x : S} (h : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 f x) :
    HD f (dm f x) x := (h.mdifferentiableAt one_ne_zero).hasMFDerivAt

lemma HD.unique {f : S → T} {L M : ℂ →L[ℝ] ℂ} {x : S} (h : HD f L x) (h' : HD f M x) : L = M :=
  hasMFDerivAt_unique h h'

lemma HD.congr {f g : S → T} {L : ℂ →L[ℝ] ℂ} {x : S} (h : HD f L x) (hg : g =ᶠ[𝓝 x] f) :
    HD g L x := HasMFDerivAt.congr_of_eventuallyEq h hg

lemma HD.comp {R : Type} [TopologicalSpace R] [ChartedSpace ℂ R] {g : T → R} {f : S → T}
    {L M : ℂ →L[ℝ] ℂ} {x : S} (hg : HD g M (f x)) (hf : HD f L x) :
    HD (fun x => g (f x)) (M.comp L) x := HasMFDerivAt.comp x hg hf

lemma HD.id (x : S) : HD (fun x : S => x) (ContinuousLinearMap.id ℝ ℂ) x := hasMFDerivAt_id x

lemma hd_iff {f : ℂ → ℂ} {L : ℂ →L[ℝ] ℂ} {x : ℂ} : HD f L x ↔ HasFDerivAt f L x :=
  hasMFDerivAt_iff_hasFDerivAt

lemma HD.outer {f : S → ℂ} {L M : ℂ →L[ℝ] ℂ} {x : S} {φ : ℂ → ℂ} (hφ : HasFDerivAt φ M (f x))
    (hf : HD f L x) : HD (fun x => φ (f x)) (M.comp L) x := HD.comp (hd_iff.2 hφ) hf

/-- (D) **closed forms**: near every point there is a `C¹` primitive -/
def IsCl (η : FF S) : Prop :=
  ∀ x, ∃ f : S → ℂ, ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 f x ∧ ∀ᶠ y in 𝓝 x, HD f (η y) y

/-- the velocity of a path measured by a form -/
noncomputable def fv (η : FF S) (δ : ℝ → S) (t : ℝ) : ℂ :=
  η (δ t) ((show ℝ →L[ℝ] ℂ from mfderiv 𝓘(ℝ) 𝓘(ℝ, ℂ) δ t) 1)

/-- (D) the integral of a form along a path -/
noncomputable def fP (η : FF S) (δ : ℝ → S) : ℂ := ∫ t in (0 : ℝ)..1, fv η δ t

lemma hasDerivAt_fv {η : FF S} {f : S → ℂ} {δ : ℝ → S} {t : ℝ} (hf : HD f (η (δ t)) (δ t))
    (hδ : MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ, ℂ) δ t) : HasDerivAt (fun s => f (δ s)) (fv η δ t) t := by
  let D : ℝ →L[ℝ] ℂ := mfderiv 𝓘(ℝ) 𝓘(ℝ, ℂ) δ t
  have h1 : HasFDerivAt (f ∘ δ) ((η (δ t)).comp D) t :=
    (HasMFDerivAt.comp t hf hδ.hasMFDerivAt).hasFDerivAt
  exact h1.hasDerivAt

lemma IsCl.continuous_fv {η : FF S} (h : IsCl η) {δ : ℝ → S}
    (hδ : ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) 1 δ) : Continuous (fv η δ) := by
  refine continuous_iff_continuousAt.2 fun t => ?_
  obtain ⟨f, hf, hfp⟩ := h (δ t)
  have h1 : ContDiffAt ℝ 1 (fun s => f (δ s)) t := contMDiffAt_iff_contDiffAt.1 (hf.comp t (hδ t))
  have h2 : ContinuousAt (deriv fun s => f (δ s)) t :=
    (h1.continuousAt_fderiv one_ne_zero).clm_apply continuousAt_const
  refine h2.congr ?_
  filter_upwards [hδ.continuous.continuousAt.eventually hfp] with s hs
  exact (hasDerivAt_fv hs (hδ.mdifferentiable one_ne_zero s)).deriv

variable {S₀ : Type} [TopologicalSpace S₀] [T2Space S₀] [CompactSpace S₀] [ConnectedSpace S₀]
  [bc : ChartedSpace ℂ S₀] [IsManifold 𝓘(ℝ, ℂ) ((⊤ : ℕ∞) : WithTop ℕ∞) S₀] {m : ℕ}
  {p₀ : Fin m → S₀} {κ : Fin m → ℕ}

/-- (D) the form of a structure as a field of linear maps -/
noncomputable def cv (a : TranslationStructure S₀ p₀ κ) : FF S₀ := fun x =>
  ((show ℂ →L[ℂ] ℂ from om a (toC a x)).restrictScalars ℝ).comp
    (show ℂ →L[ℝ] ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (toC a) x)

lemma isPrimAt_iff {a : TranslationStructure S₀ p₀ κ} {f : S₀ → ℂ} {y : S₀} :
    IsPrimAt a f y ↔ HD f (cv a y) y :=
  ⟨fun ⟨L, hL, h⟩ => by
    have : (show ℂ →L[ℝ] ℂ from L) = cv a y := ContinuousLinearMap.ext h
    exact this ▸ (hL : HD f L y), fun h => ⟨_, h, fun _ => rfl⟩⟩

lemma isCl_cv (a : TranslationStructure S₀ p₀ κ) : IsCl (cv a) := fun x => by
  obtain ⟨f, hf, hfp⟩ := exists_c1_prim a x
  exact ⟨f, hf, hfp.mono fun y hy => isPrimAt_iff.1 hy⟩

/-- the form in a smooth chart -/
noncomputable def ch (η : FF S₀) (c : OpenPartialHomeomorph S₀ ℂ) (z : ℂ) : ℂ →L[ℝ] ℂ :=
  (η (c.symm z)).comp (dm c.symm z)

lemma ch_cv (a : TranslationStructure S₀ p₀ κ) (c : OpenPartialHomeomorph S₀ ℂ) (z : ℂ) :
    ch (cv a) c z = cvL a c z := rfl

/-- a relative path: `C¹`, with ends at marked points -/
def Adm (p₀ : Fin m → S₀) (δ : ℝ → S₀) : Prop :=
  ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) 1 δ ∧ δ 0 ∈ range p₀ ∧ δ 1 ∈ range p₀

end

end Sec13

/-! ### From `Sec13_MarkedPoints/SmallFormChange.lean` -/

namespace Sec13

section

open RationalBilliards.Sat13 RationalBilliards.Sat10Top Cx TauCeti.RiemannSurface
  Sat6 Sat10Top Sat12Com Sat18Cnt Sat13 Sec13

variable {S₀ : Type} [TopologicalSpace S₀] [T2Space S₀] [CompactSpace S₀] [ConnectedSpace S₀]
  [bc : ChartedSpace ℂ S₀] [IsManifold 𝓘(ℝ, ℂ) ((⊤ : ℕ∞) : WithTop ℕ∞) S₀] {m : ℕ}
  {p₀ : Fin m → S₀} {κ : Fin m → ℕ}

lemma dm_cs_c {c : OpenPartialHomeomorph S₀ ℂ} (hc : c ∈ atlas ℂ S₀) {y : S₀} (hy : y ∈ c.source)
    (v : ℂ) : dm c.symm (c y) (dm c y v) = v := by
  have h1 := HD.of_contMDiffAt (contMDiffAt_c hc hy)
  have h2 := HD.of_contMDiffAt (contMDiffAt_cs hc (c.map_source hy))
  have h3 : HD (fun y => c.symm (c y)) (ContinuousLinearMap.id ℝ ℂ) y :=
    (HD.id y).congr (by filter_upwards [c.open_source.mem_nhds hy] with z hz using c.left_inv hz)
  exact congrArg (fun L : ℂ →L[ℝ] ℂ => L v) ((h2.comp h1).unique h3)

/-- the derivative of a power of a chart -/
lemma hd_pow {f : S₀ → ℂ} {L : ℂ →L[ℝ] ℂ} {y : S₀} (h : HD f L y) (n : ℕ) :
    HD (fun y => f y ^ n) (((n : ℂ) * f y ^ (n - 1)) • L) y := by
  have h1 : HasFDerivAt (fun z : ℂ => z ^ n)
      (((n : ℂ) * f y ^ (n - 1)) • ContinuousLinearMap.id ℝ ℂ) (f y) := by
    refine ((hasDerivAt_pow n (f y)).hasFDerivAt.restrictScalars ℝ).congr_fderiv ?_
    ext v; simp [mul_comm]
  have h2 := h.outer h1
  have e : (((n : ℂ) * f y ^ (n - 1)) • ContinuousLinearMap.id ℝ ℂ).comp L =
      ((n : ℂ) * f y ^ (n - 1)) • L := by ext; simp
  rwa [e] at h2

/-- the power of the natural chart is a primitive -/
lemma hd_natural {a : TranslationStructure S₀ p₀ κ} {𝓛 : FlatLoc S₀ (range p₀)}
    (h𝓛 : IsNatural a 𝓛) (x : S₀) {y : S₀} (hy : y ∈ (𝓛.c x).source)
    (hyb : 𝓛.c x y ∈ ball (0 : ℂ) (𝓛.δ x)) :
    HD (fun y => 𝓛.c x y ^ (𝓛.k x + 1)) (cv a y) y := by
  obtain ⟨hcm, hco⟩ := h𝓛.2 x
  set c := 𝓛.c x
  obtain ⟨h1, h2⟩ := @form_apply S₀ _ a.complexCharts c hcm y hy
  obtain ⟨L, hL, hLv⟩ := @Sat10Top.hasMFDerivAt_real S₀ _ a.complexCharts c y h1
  have h3 := ((contMDiff_toC a y).mdifferentiableAt one_ne_zero).hasMFDerivAt
  let L' : ℂ →L[ℝ] ℂ := L
  let D : ℂ →L[ℝ] ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (toC a) y
  have h4 : HD c (L'.comp D) y := HasMFDerivAt.comp (g := fun y : Cx a => c y) y hL h3
  have h5 := hd_pow h4 (𝓛.k x + 1)
  have e : (((𝓛.k x + 1 : ℕ) : ℂ) * c y ^ (𝓛.k x + 1 - 1)) • L'.comp D = cv a y := by
    ext v
    have h6 := h2 a.ω (D v)
    rw [hco _ hyb] at h6
    have h7 : cv a y v = ((𝓛.k x : ℂ) + 1) * c y ^ 𝓛.k x * L' (D v) := by
      refine (show cv a y v = _ from h6).trans ?_
      exact congrArg (fun t : ℂ => ((𝓛.k x : ℂ) + 1) * c y ^ 𝓛.k x * t) (hLv (D v)).symm
    rw [h7]
    simp
  rwa [e] at h5

end

end Sec13

/-! ### From `Sec14_Billiards/TransverseArcs.lean` -/

namespace Sat18Cnt

section

open RationalBilliards.Sat13 RationalBilliards.Sat10Top Cx TauCeti.RiemannSurface
  Sat6 Sat10Top Sat12Com Sat18Cnt Sat13 Sec13

local notation "θ" => Real.smoothTransition

/-- (D) the root of order `K` of the time change -/
noncomputable def root (K : ℕ) (x : ℝ) : ℝ := θ x ^ ((K : ℝ)⁻¹)

lemma root_eq {K : ℕ} (hK : 0 < K) (x : ℝ) : root K x =
    expNegInvGlue (K * x) * (expNegInvGlue x + expNegInvGlue (1 - x)) ^ (-(K : ℝ)⁻¹) := by
  have hKR : (0 : ℝ) < K := by exact_mod_cast hK
  have hd := Real.smoothTransition.pos_denom x
  rw [root, Real.smoothTransition, Real.div_rpow (expNegInvGlue.nonneg x) hd.le,
    Real.rpow_neg hd.le, div_eq_mul_inv]
  congr 1
  rcases le_or_gt x 0 with h | h
  · rw [expNegInvGlue.zero_of_nonpos h,
      expNegInvGlue.zero_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hKR.le h),
      Real.zero_rpow (inv_ne_zero hKR.ne')]
  · have h' : ¬ (K : ℝ) * x ≤ 0 := not_le.2 (mul_pos hKR h)
    simp only [expNegInvGlue, not_le.2 h, h', ↓reduceIte]
    rw [← Real.exp_mul]
    congr 1
    field_simp

lemma contDiff_root {K : ℕ} (hK : 0 < K) : ContDiff ℝ 1 (root K) := by
  have : root K = fun x => expNegInvGlue (K * x) *
      (expNegInvGlue x + expNegInvGlue (1 - x)) ^ (-(K : ℝ)⁻¹) := funext (root_eq hK)
  rw [this]
  have h1 : ContDiff ℝ 1 expNegInvGlue := expNegInvGlue.contDiff (n := 1)
  refine (h1.comp (by fun_prop)).mul (ContDiff.rpow_const_of_ne ?_ fun x =>
    (Real.smoothTransition.pos_denom x).ne')
  exact h1.add (h1.comp (by fun_prop))

lemma root_zero {K : ℕ} (hK : 0 < K) {x : ℝ} (hx : x ≤ 0) : root K x = 0 := by
  have hKR : (0 : ℝ) < K := by exact_mod_cast hK
  rw [root, Real.smoothTransition.zero_of_nonpos hx, Real.zero_rpow (inv_ne_zero hKR.ne')]

lemma theta_one_sub (x : ℝ) : 1 - θ x = θ (1 - x) := by
  have hd := Real.smoothTransition.pos_denom x
  rw [Real.smoothTransition, Real.smoothTransition, sub_sub_cancel,
      add_comm (expNegInvGlue (1 - x))]
  field_simp
  ring

variable {S₀ : Type} [TopologicalSpace S₀] [T2Space S₀] [CompactSpace S₀] [ConnectedSpace S₀]
  [bc : ChartedSpace ℂ S₀] [IsManifold 𝓘(ℝ, ℂ) ((⊤ : ℕ∞) : WithTop ℕ∞) S₀] {m : ℕ}
  {p₀ : Fin m → S₀} {κ : Fin m → ℕ} {α : TranslationStructure S₀ p₀ κ}
  {𝓛 : FlatLoc S₀ (range p₀)}

/-- natural coordinates are `C¹` coordinates of the surface -/
lemma cdiff_natural (h𝓛 : IsNatural α 𝓛) (y : S₀) :
    ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 (𝓛.c y).symm (0 : ℂ) := by
  obtain ⟨hcm, hco⟩ := h𝓛.2 y
  have h0 : (0 : ℂ) ∈ (𝓛.c y).target := 𝓛.ball_sub _ (mem_ball_self (𝓛.δ_pos _))
  have h2 := @contMDiffAt_symm_real S₀ _ α.complexCharts α.isRiemannSurface (𝓛.c y) hcm 0 h0
  exact @ContMDiffAt.comp ℝ _ ℂ _ _ ℂ _ 𝓘(ℝ, ℂ) ℂ _ ℂ _ _ ℂ _ 𝓘(ℝ, ℂ) S₀ _
    ℂ _ _ ℂ _ 𝓘(ℝ, ℂ) S₀ _ _ α.complexCharts bc (𝓛.c y).symm 1 id 0
    (α.contMDiff_id_fromComplex ((𝓛.c y).symm 0)) h2

/-- a map with a smooth flat coordinate is `C¹` -/
lemma cdiff_of_sol (h𝓛 : IsNatural α 𝓛) {q : ℝ → S₀} {Φ : ℝ → ℂ} {t : ℝ} (hs : Sol 𝓛 q Φ t)
    (hΦ : ContDiffAt ℝ 1 Φ t) : ContMDiffAt 𝓘(ℝ) 𝓘(ℝ, ℂ) 1 q t := by
  have h1 := cdiff_natural h𝓛 (q t)
  have h2 : ContMDiffAt 𝓘(ℝ) 𝓘(ℝ, ℂ) 1 (fun s => (𝓛.c (q t)).symm (Φ s - Φ t)) t :=
    ContMDiffAt.comp (I' := 𝓘(ℝ, ℂ)) t (g := (𝓛.c (q t)).symm) (f := fun s => Φ s - Φ t)
      (by rw [sub_self]; exact h1) (hΦ.sub contDiffAt_const).contMDiffAt
  refine h2.congr_of_eventuallyEq ?_
  filter_upwards [hs.dev, hs.cont.eventually ((𝓛.c (q t)).open_source.mem_nhds (𝓛.mem _))]
    with s h3 h4
  rw [← h3, (𝓛.c (q t)).left_inv h4]

end

end Sat18Cnt

/-! ### From `Strata/C05_NearStructures.lean` -/

namespace Sat19

section

open RationalBilliards.Sat13 RationalBilliards.Sat10Top Cx TauCeti.RiemannSurface
  Sat6 Sat10Top Sat12Com Sat18Cnt Sat13 Sec13 Sat19

variable {S₀ : Type} [TopologicalSpace S₀] [T2Space S₀] [CompactSpace S₀] [ConnectedSpace S₀]
  [bc : ChartedSpace ℂ S₀] [IsManifold 𝓘(ℝ, ℂ) ((⊤ : ℕ∞) : WithTop ℕ∞) S₀] {m : ℕ}
  {p₀ : Fin m → S₀} {κ : Fin m → ℕ} {a : TranslationStructure S₀ p₀ κ}
  {b c : ℕ → TranslationStructure S₀ p₀ κ}

/-- the velocity in a smooth chart -/
lemma fv_chart (η : FF S₀) {e : OpenPartialHomeomorph S₀ ℂ} (he : e ∈ atlas ℂ S₀) {δ : ℝ → S₀}
    {t : ℝ} (hδ : MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ, ℂ) δ t) (ht : δ t ∈ e.source) :
    fv η δ t = ch η e (e (δ t)) (deriv (fun s => e (δ s)) t) := by
  let D : ℝ →L[ℝ] ℂ := mfderiv 𝓘(ℝ) 𝓘(ℝ, ℂ) δ t
  have h1 : HasFDerivAt (e ∘ δ) ((dm e (δ t)).comp D) t :=
    (HasMFDerivAt.comp t (HD.of_contMDiffAt (contMDiffAt_c he ht)) hδ.hasMFDerivAt).hasFDerivAt
  have h2 : deriv (fun s => e (δ s)) t = dm e (δ t) (D 1) := h1.hasDerivAt.deriv
  rw [h2]
  simp only [ch, ContinuousLinearMap.comp_apply, dm_cs_c he ht, e.left_inv ht]
  rfl

end

end Sat19

/-! ### The systole -/

namespace Sys

open RationalBilliards.Sat13 RationalBilliards.Sat10Top Cx Sat12Com Sat13 Sec13 Sat18Cnt Sat19

local notation "θ" => Real.smoothTransition

variable {S₀ : Type} [TopologicalSpace S₀] [T2Space S₀] [CompactSpace S₀] [ConnectedSpace S₀]
  [bc : ChartedSpace ℂ S₀] [IsManifold 𝓘(ℝ, ℂ) ((⊤ : ℕ∞) : WithTop ℕ∞) S₀] {m : ℕ}
  {p₀ : Fin m → S₀} {κ : Fin m → ℕ} {b : TranslationStructure S₀ p₀ κ}
  {𝓛 : FlatLoc S₀ (range p₀)}

/-! ### A path of small period from an obstacle to an obstacle -/

/-- the power of the natural coordinate is a primitive near the point -/
lemma ev_natural (h𝓛 : IsNatural b 𝓛) (x : S₀) :
    ∀ᶠ y in 𝓝 x, HD (fun y => 𝓛.c x y ^ (𝓛.k x + 1)) (cv b y) y := by
  have h1 : ∀ᶠ y in 𝓝 x, 𝓛.c x y ∈ ball (0 : ℂ) (𝓛.δ x) :=
    ((𝓛.c x).continuousAt (𝓛.mem x)).eventually (isOpen_ball.mem_nhds (by
      rw [𝓛.c_self]; exact mem_ball_self (𝓛.δ_pos x)))
  filter_upwards [h1, (𝓛.c x).open_source.mem_nhds (𝓛.mem x)] with y h2 h3
  exact hd_natural h𝓛 x h3 h2

/-- the development of a `C¹` path in the natural coordinates -/
lemma dev_path (h𝓛 : IsNatural b 𝓛) {δ : ℝ → S₀} (hδ : ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) 1 δ) (t₀ : ℝ) :
    ∀ᶠ t in 𝓝 t₀, 𝓛.c (δ t₀) (δ t) ^ (𝓛.k (δ t₀) + 1) =
      (∫ s in (0 : ℝ)..t, fv (cv b) δ s) - ∫ s in (0 : ℝ)..t₀, fv (cv b) δ s := by
  have h1 := hδ.continuous.continuousAt.eventually (ev_natural h𝓛 (δ t₀))
  obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff_ball.1 h1
  have hc := (isCl_cv b).continuous_fv hδ
  filter_upwards [ball_mem_nhds t₀ hε] with t ht
  rw [intervalIntegral.integral_interval_sub_left (hc.intervalIntegrable _ _)
    (hc.intervalIntegrable _ _), intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun s => 𝓛.c (δ t₀) (δ s) ^ (𝓛.k (δ t₀) + 1)) (fun s hs => ?_)
    (hc.intervalIntegrable _ _), 𝓛.c_self, zero_pow (Nat.succ_ne_zero _), sub_zero]
  refine hasDerivAt_fv (hb s ?_) (hδ.mdifferentiable one_ne_zero s)
  have h2 : uIcc t₀ t ⊆ ball t₀ ε := (convex_ball t₀ ε).ordConnected.uIcc_subset
    (mem_ball_self hε) ht
  exact h2 hs

/-- **a relative path that stays short has period zero** -/
theorem period_eq_zero (b : TranslationStructure S₀ p₀ κ) {s : ℝ}
    (hs : ∀ ℓ ∈ saddleLengths b, s ≤ ℓ) {δ : ℝ → S₀} (hδ : Adm p₀ δ)
    (hsm : ∀ t ∈ Icc (0 : ℝ) 1, ‖∫ r in (0 : ℝ)..t, fv (cv b) δ r‖ < s) : fP (cv b) δ = 0 := by
  obtain ⟨𝓛, h𝓛⟩ := exists_natural b
  obtain ⟨hδs, hδ0, hδ1⟩ := hδ
  set D : ℝ → ℂ := fun t => ∫ r in (0 : ℝ)..t, fv (cv b) δ r with hD
  have hfc := (isCl_cv b).continuous_fv hδs
  have hDc : Continuous D := intervalIntegral.continuous_primitive
    (fun _ _ => hfc.intervalIntegrable _ _) 0
  have hD0 : D 0 = 0 := intervalIntegral.integral_same
  have hs0 : 0 < s := by
    have := hsm 0 ⟨le_rfl, zero_le_one⟩
    exact (norm_nonneg _).trans_lt this
  set p := δ 0 with hp
  set K := 𝓛.k p with hK
  -- the exponential map of the cone disk of radius `s`
  obtain ⟨e, he⟩ : ∃ e, Exp 𝓛 p e (rt K s) := by
    refine cone_exp (σ := s) (fun p hpZ R e ζ hR he hζ hb => ?_) hδ0 (rt_pos _ hs0)
      (rt_pow _ hs0.le).le
    subst hζ
    obtain ⟨γ, hγ⟩ := saddle_of_bad h𝓛 hpZ (norm_pos_iff.1 hR) he hb
    exact (hs _ ⟨γ, _, hγ, rfl⟩).trans (norm_pow _ _).le
  -- the times at which the path is developed
  let A : Set ℝ := {t | ∃ w : ℂ, w ^ (K + 1) = D t ∧ e w = δ t}
  have hball : ∀ t ∈ Icc (0 : ℝ) 1, ∀ w : ℂ, w ^ (K + 1) = D t → ‖w‖ < rt K s := fun t ht w hw => by
    rw [lt_rt K hs0.le, ← norm_pow, hw]; exact hsm t ht
  have hopen : ∀ t ∈ Icc (0 : ℝ) 1, t ∈ A → ∀ᶠ t' in 𝓝 t, t' ∈ A := by
    rintro t ht ⟨w₀, hw₀, hew₀⟩
    have hwb := hball t ht w₀ hw₀
    have hdev := dev_path h𝓛 hδs t
    by_cases h0 : w₀ = 0
    · -- at the centre
      subst h0
      have hpt : δ t = p := by rw [← hew₀, he.zero]
      have hDt : D t = 0 := by rw [← hw₀, zero_pow (Nat.succ_ne_zero _)]
      have h1 : Tendsto (fun t' => 𝓛.c p (δ t')) (𝓝 t) (𝓝 0) := by
        have h2 : ContinuousAt (fun t' => 𝓛.c p (δ t')) t :=
          ((𝓛.c p).continuousAt (by rw [hpt]; exact 𝓛.mem p)).comp hδs.continuous.continuousAt
        have h3 := h2.tendsto
        rwa [hpt, 𝓛.c_self] at h3
      have h4 : ∀ᶠ t' in 𝓝 t, δ t' ∈ (𝓛.c p).source :=
        hδs.continuous.continuousAt.eventually
          ((𝓛.c p).open_source.mem_nhds (by rw [hpt]; exact 𝓛.mem p))
      filter_upwards [hdev, h1.eventually he.germ, h4] with t' h5 h6 h7
      refine ⟨𝓛.c p (δ t'), ?_, by rw [h6, (𝓛.c p).left_inv h7]⟩
      rw [hpt] at h5
      rw [hK, h5]
      change D t' - D t = D t'
      rw [hDt, sub_zero]
    · -- off the centre
      have hsol := he.sol w₀ (mem_ball_zero_iff.2 hwb) h0
      have hy : e w₀ ∉ range p₀ := hsol.notMem
      have hW0 : w₀ ^ (K + 1) ≠ 0 := pow_ne_zero _ h0
      let r : ℝ → ℂ := fun t' => w₀ * (D t' / w₀ ^ (K + 1)) ^ (((K + 1 : ℕ) : ℂ)⁻¹)
      have hr : ∀ t', r t' ^ (K + 1) = D t' := fun t' => by
        simp only [r]
        rw [mul_pow, Complex.cpow_nat_inv_pow _ (Nat.succ_ne_zero K)]
        field_simp
      have hr0 : r t = w₀ := by
        simp only [r]; rw [← hw₀, div_self hW0, Complex.one_cpow, mul_one]
      have hrc : ContinuousAt r t := by
        refine continuousAt_const.mul (ContinuousAt.cpow (hDc.continuousAt.div_const _)
          continuousAt_const ?_)
        rw [← hw₀, div_self hW0]; exact Complex.one_mem_slitPlane
      have h1 : Tendsto r (𝓝 t) (𝓝 w₀) := by have := hrc.tendsto; rwa [hr0] at this
      have hsrc : (𝓛.c (e w₀)).source ∈ 𝓝 (e w₀) := (𝓛.c _).open_source.mem_nhds (𝓛.mem _)
      filter_upwards [hdev, h1.eventually hsol.dev, h1.eventually (hsol.cont.eventually hsrc),
        hδs.continuous.continuousAt.eventually (by rw [← hew₀]; exact hsrc)] with t' h2 h3 h4 h5
      refine ⟨r t', hr t', (𝓛.c (e w₀)).injOn h4 h5 ?_⟩
      rw [← hew₀, 𝓛.k_zero _ hy, zero_add, pow_one] at h2
      rw [h3, h2, hr, hw₀]
  have hclosed : IsClosed (Icc (0 : ℝ) 1 ∩ A) := by
    refine isSeqClosed_iff_isClosed.1 fun u t hu hut => ?_
    have ht : t ∈ Icc (0 : ℝ) 1 := isClosed_Icc.mem_of_tendsto hut (Eventually.of_forall
      fun n => (hu n).1)
    refine ⟨ht, ?_⟩
    choose w hw hew using fun n => (hu n).2
    obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_isMaxOn
      ⟨0, le_rfl, zero_le_one⟩ hDc.norm.continuousOn
    have hwM : ∀ n, w n ∈ closedBall (0 : ℂ) (rt K ‖D M‖) := fun n => by
      rw [mem_closedBall_zero_iff]
      refine le_of_pow_le_pow_left₀ (Nat.succ_ne_zero K)
        (Real.rpow_nonneg (norm_nonneg _) _) ?_
      rw [Nat.succ_eq_add_one, ← norm_pow, hw, rt_pow K (norm_nonneg _)]
      exact hM.2 (hu n).1
    obtain ⟨w', -, φ, hφ, hφw⟩ := (isCompact_closedBall _ _).tendsto_subseq hwM
    have h1 : w' ^ (K + 1) = D t := by
      refine tendsto_nhds_unique (hφw.pow (K + 1)) ?_
      have h2 := (hDc.tendsto t).comp (hut.comp hφ.tendsto_atTop)
      exact h2.congr fun n => (hw (φ n)).symm
    refine ⟨w', h1, ?_⟩
    have h2 := (he.continuousAt (mem_ball_zero_iff.2 (hball t ht w' h1))).tendsto.comp hφw
    have h3 := (hδs.continuous.tendsto t).comp (hut.comp hφ.tendsto_atTop)
    exact tendsto_nhds_unique h2 (h3.congr fun n => (hew (φ n)).symm)
  have hall : Icc (0 : ℝ) 1 ⊆ A := by
    have h0 : (0 : ℝ) ∈ A := ⟨0, by rw [hD0, zero_pow (Nat.succ_ne_zero _)], he.zero⟩
    have := (hclosed.preimage continuous_id)
    refine (IsClosed.Icc_subset_of_forall_mem_nhdsWithin (s := A) (by rwa [inter_comm] at hclosed)
      h0 fun t ht => ?_)
    exact mem_nhdsWithin_of_mem_nhds (hopen t ⟨ht.2.1, ht.2.2.le⟩ ht.1)
  obtain ⟨w, hw, hew⟩ := hall ⟨zero_le_one, le_rfl⟩
  have hw0 : w = 0 := by
    by_contra h0
    exact (he.sol w (mem_ball_zero_iff.2 (hball 1 ⟨zero_le_one, le_rfl⟩ w hw)) h0).notMem
      (by rw [hew]; exact hδ1)
  change D 1 = 0
  rw [← hw, hw0, zero_pow (Nat.succ_ne_zero _)]

/-! ### A saddle connection as a relative path -/

/-- **a straight path starts at an obstacle as a ray of the natural coordinate** -/
lemma saddle_start {γ : ℝ → S₀} {c : ℂ}
    (h0 : ContinuousWithinAt γ (Ioi 0) 0) (hp : γ 0 ∈ range p₀)
    (hsol : ∀ t ∈ Ioo (0 : ℝ) 1, Sol 𝓛 γ (fun t => (t : ℂ) * c) t) :
    ∃ C : ℂ, ∃ ε > 0, ∀ t ∈ Ioo (0 : ℝ) ε,
      γ t = (𝓛.c (γ 0)).symm (C * ((t ^ (((𝓛.k (γ 0) + 1 : ℕ) : ℝ)⁻¹) : ℝ) : ℂ)) := by
  set y := γ 0 with hy
  set K := 𝓛.k y + 1 with hK
  have hK0 : K ≠ 0 := Nat.succ_ne_zero _
  have h1 : Tendsto (fun t => 𝓛.c y (γ t)) (𝓝[>] 0) (𝓝 0) := by
    have := ((𝓛.c y).continuousAt (𝓛.mem y)).tendsto.comp h0
    rwa [𝓛.c_self] at this
  have h2 : ∀ᶠ t in 𝓝[>] (0 : ℝ), γ t ∈ (𝓛.c y).source ∧
      𝓛.c y (γ t) ∈ ball (0 : ℂ) (𝓛.δ y) ∧ t < 1 :=
    (h0.eventually ((𝓛.c y).open_source.mem_nhds (𝓛.mem y))).and
      ((h1.eventually (ball_mem_nhds _ (𝓛.δ_pos y))).and
        (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds zero_lt_one)))
  obtain ⟨ε, hε, hb⟩ := (mem_nhdsGT_iff_exists_Ioo_subset).1 h2
  have hε' : (0 : ℝ) < ε := hε
  let u : ℝ → ℂ := fun t => 𝓛.c y (γ t)
  have hu : ∀ t ∈ Ioo (0 : ℝ) ε, γ t = (𝓛.c y).symm (u t) := fun t ht =>
    ((𝓛.c y).left_inv (hb ht).1).symm
  have h01 : ∀ t ∈ Ioo (0 : ℝ) ε, t ∈ Ioo (0 : ℝ) 1 := fun t ht => ⟨ht.1, (hb ht).2.2⟩
  have hu0 : ∀ t ∈ Ioo (0 : ℝ) ε, u t ≠ 0 := fun t ht h => by
    refine (hsol t (h01 t ht)).notMem ?_
    rw [hu t ht, h, 𝓛.symm_zero]; exact hp
  have huc : ∀ t ∈ Ioo (0 : ℝ) ε, ContinuousAt u t := fun t ht =>
    ((𝓛.c y).continuousAt (hb ht).1).comp (hsol t (h01 t ht)).cont
  -- the power of the coordinate
  have hloc : ∀ t ∈ Ioo (0 : ℝ) ε, (fun s => u s ^ K - (s : ℂ) * c) =ᶠ[𝓝 t]
      fun _ => u t ^ K - (t : ℂ) * c := fun t ht => by
    have h3 := (huc t ht).tendsto.eventually (𝓛.trans y (u t) (hb ht).2.1 (hu0 t ht))
    filter_upwards [h3, (hsol t (h01 t ht)).dev, Ioo_mem_nhds ht.1 ht.2] with s h4 h5 h6
    rw [← hu t ht, ← hu s h6, h5] at h4
    linear_combination -h4
  have hconst : ∀ t ∈ Ioo (0 : ℝ) ε, u t ^ K = (t : ℂ) * c := by
    have h3 : ∀ t ∈ Ioo (0 : ℝ) ε, ∀ s ∈ Ioo (0 : ℝ) ε,
        u t ^ K - (t : ℂ) * c = u s ^ K - (s : ℂ) * c := fun t ht s hs => by
      have hd : ∀ r ∈ Ioo (0 : ℝ) ε, HasDerivAt (fun s => u s ^ K - (s : ℂ) * c) 0 r :=
        fun r hr => (hasDerivAt_const r _).congr_of_eventuallyEq (hloc r hr)
      exact isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
        (fun r hr => (hd r hr).differentiableAt.differentiableWithinAt)
        (fun r hr => (hd r hr).deriv) ht hs
    intro t ht
    have h4 : Tendsto (fun s : ℝ => u s ^ K - (s : ℂ) * c) (𝓝[>] 0) (𝓝 0) := by
      have h5 : Tendsto (fun s : ℝ => (s : ℂ) * c) (𝓝[>] 0) (𝓝 0) := by
        have : ContinuousAt (fun s : ℝ => (s : ℂ) * c) 0 := by fun_prop
        have := this.tendsto
        simp only [Complex.ofReal_zero, zero_mul] at this
        exact this.mono_left nhdsWithin_le_nhds
      have := (h1.pow K).sub h5
      rwa [zero_pow hK0, sub_zero] at this
    have h5 : Tendsto (fun s : ℝ => u s ^ K - (s : ℂ) * c) (𝓝[>] 0)
        (𝓝 (u t ^ K - (t : ℂ) * c)) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT hε'] with s hs using h3 t ht s hs
    exact sub_eq_zero.1 (tendsto_nhds_unique h5 h4)
  -- the quotient by the root is constant
  let ρ : ℝ → ℂ := fun t => ((t ^ ((K : ℝ)⁻¹) : ℝ) : ℂ)
  have hρ0 : ∀ t ∈ Ioo (0 : ℝ) ε, ρ t ≠ 0 := fun t ht =>
    Complex.ofReal_ne_zero.2 (Real.rpow_pos_of_pos ht.1 _).ne'
  have hρK : ∀ t ∈ Ioo (0 : ℝ) ε, ρ t ^ K = t := fun t ht => by
    simp only [ρ]
    rw [← Complex.ofReal_pow, Real.rpow_inv_natCast_pow ht.1.le hK0]
  have hfin : {C : ℂ | C ^ K = c}.Finite := by
    refine ((Polynomial.nthRoots K c).toFinset.finite_toSet).subset fun C hC => ?_
    rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_nthRoots (Nat.pos_of_ne_zero hK0)]
    exact hC
  have hmaps : MapsTo (fun t => u t / ρ t) (Ioo 0 ε) {C : ℂ | C ^ K = c} := fun t ht => by
    change (u t / ρ t) ^ K = c
    have h6 : (t : ℂ) ≠ 0 := by exact_mod_cast ht.1.ne'
    rw [div_pow, hconst t ht, hρK t ht, mul_div_cancel_left₀ _ h6]
  have hcont : ContinuousOn (fun t => u t / ρ t) (Ioo 0 ε) := fun t ht => by
    refine ContinuousAt.continuousWithinAt ((huc t ht).div ?_ (hρ0 t ht))
    exact Complex.continuous_ofReal.continuousAt.comp
      (Real.continuousAt_rpow_const _ _ (Or.inl ht.1.ne'))
  have hmid : ε / 2 ∈ Ioo (0 : ℝ) ε := ⟨by linarith, by linarith⟩
  refine ⟨u (ε / 2) / ρ (ε / 2), ε, hε', fun t ht => ?_⟩
  have h7 : u t / ρ t = u (ε / 2) / ρ (ε / 2) := by
    have h8 := hfin.countable.isTotallyDisconnected _ (image_subset_iff.2 hmaps)
      (isPreconnected_Ioo.image _ hcont)
    exact h8 (mem_image_of_mem _ ht) (mem_image_of_mem _ hmid)
  rw [hu t ht, ← h7, div_mul_cancel₀ _ (hρ0 t ht)]

/-- the start of a saddle connection after the change of time -/
lemma saddle_half (h𝓛 : IsNatural b 𝓛) {γ : ℝ → S₀} {c : ℂ}
    (h0 : ContinuousWithinAt γ (Ioi 0) 0) (hp : γ 0 ∈ range p₀)
    (hsol : ∀ t ∈ Ioo (0 : ℝ) 1, Sol 𝓛 γ (fun t => (t : ℂ) * c) t) :
    ∃ g : ℝ → S₀, (∀ x ≤ 0, ContMDiffAt 𝓘(ℝ) 𝓘(ℝ, ℂ) 1 g x ∧ g x = γ 0) ∧
      ∃ ε > 0, ∀ x, 0 < x → x < ε → g x = γ (θ x) := by
  obtain ⟨C, ε₀, hε₀, hC⟩ := saddle_start h0 hp hsol
  set K := 𝓛.k (γ 0) + 1 with hK
  have hK0 : 0 < K := Nat.succ_pos _
  refine ⟨fun x => (𝓛.c (γ 0)).symm (C * root K x), fun x hx => ⟨?_, ?_⟩, ?_⟩
  · refine ContMDiffAt.comp (I' := 𝓘(ℝ, ℂ)) x (g := (𝓛.c (γ 0)).symm)
      (f := fun x => C * root K x) ?_ ?_
    · simp only [root_zero hK0 hx, Complex.ofReal_zero, mul_zero]
      exact cdiff_natural h𝓛 (γ 0)
    · have h1 : ContDiff ℝ 1 fun x : ℝ => C * ((root K x : ℝ) : ℂ) :=
        contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (contDiff_root hK0))
      exact h1.contDiffAt.contMDiffAt
  · simp only [root_zero hK0 hx, Complex.ofReal_zero, mul_zero]
    exact 𝓛.symm_zero (γ 0)
  · have h1 : ∀ᶠ x in 𝓝 (0 : ℝ), θ x < ε₀ :=
      Real.smoothTransition.continuous.continuousAt.eventually_lt_const (by
        rw [Real.smoothTransition.zero]; exact hε₀)
    obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff_ball.1 h1
    refine ⟨ε, hε, fun x hx hxε => ?_⟩
    have h2 := hb x (by rw [mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_pos hx]; exact hxε)
    exact (hC (θ x) ⟨Real.smoothTransition.pos_of_pos hx, h2⟩).symm

/-- **a saddle connection is a relative path after a change of time** -/
theorem exists_saddle_path {γ : ℝ → S₀} {c : ℂ} (hγ : IsSaddleConnection b γ c) :
    ∃ δ : ℝ → S₀, Adm p₀ δ ∧ ∀ τ, fv (cv b) δ τ = deriv θ τ • c := by
  obtain ⟨𝓛, h𝓛⟩ := exists_natural b
  have hsol : ∀ t ∈ Ioo (0 : ℝ) 1, Sol 𝓛 γ (fun t => (t : ℂ) * c) t := fun t ht =>
    sol_of_vel h𝓛 (hγ.mdifferentiableAt t ht).continuousAt (hγ.interior t ht) (by
      filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs using
        ⟨hγ.mdifferentiableAt s hs, hγ.velocity s hs⟩)
  have hsol' : ∀ t ∈ Ioo (0 : ℝ) 1, Sol 𝓛 (fun s : ℝ => γ (1 - s)) (fun t => (t : ℂ) * -c) t :=
    fun t ht => by
      have h1 := Sol.comp (g := fun s : ℝ => 1 - s) (t' := t)
        (hsol (1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩) (by fun_prop)
      exact h1.congr_coord (-c) (Eventually.of_forall fun s => by
        simp only [Function.comp_apply]; push_cast; ring)
  have h01 : ContinuousWithinAt γ (Ioi 0) 0 := by
    have h1 := hγ.continuousOn 0 ⟨le_rfl, zero_le_one⟩
    refine h1.mono_of_mem_nhdsWithin ?_
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with s hs using ⟨hs.1.le, hs.2.le⟩
  have h11 : ContinuousWithinAt (fun s : ℝ => γ (1 - s)) (Ioi 0) 0 := by
    have h1 := hγ.continuousOn 1 ⟨zero_le_one, le_rfl⟩
    have h2 : ContinuousWithinAt (fun s : ℝ => 1 - s) (Icc 0 1) 0 := by fun_prop
    have h3 : ContinuousWithinAt (γ ∘ fun s : ℝ => 1 - s) (Icc 0 1) 0 :=
      ContinuousWithinAt.comp (t := Icc 0 1) (by simpa using h1) h2
        fun s hs => ⟨by linarith [hs.2], by linarith [hs.1]⟩
    refine h3.mono_of_mem_nhdsWithin ?_
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with s hs using ⟨hs.1.le, hs.2.le⟩
  obtain ⟨g', hg', ε', hε', hgE'⟩ := saddle_half h𝓛 h01 hγ.left hsol
  obtain ⟨g, hg, ε, hε, hgE⟩ := saddle_half h𝓛 h11
    (by simpa using hγ.right) hsol'
  simp only [sub_zero] at hg
  set δ : ℝ → S₀ := fun τ => if τ ≤ 0 then γ 0 else if 1 ≤ τ then γ 1 else γ (θ τ) with hδ
  have hδ0 : ∀ τ ≤ 0, δ τ = γ 0 := fun τ h => by simp only [hδ, h, ↓reduceIte]
  have hδ1 : ∀ τ, 1 ≤ τ → δ τ = γ 1 := fun τ h => by
    simp only [hδ, h, not_le.2 (zero_lt_one.trans_le h), ↓reduceIte]
  have hδm : ∀ τ, 0 < τ → τ < 1 → δ τ = γ (θ τ) := fun τ h h' => by
    simp only [hδ, not_le.2 h, not_le.2 h', ↓reduceIte]
  have hloc : ∀ τ ∈ Ioo (0 : ℝ) 1, δ =ᶠ[𝓝 τ] γ ∘ θ := fun τ hτ => by
    filter_upwards [Ioo_mem_nhds hτ.1 hτ.2] with s hs using hδm s hs.1 hs.2
  have hθm : ∀ τ ∈ Ioo (0 : ℝ) 1, θ τ ∈ Ioo (0 : ℝ) 1 := fun τ hτ =>
    ⟨Real.smoothTransition.pos_of_pos hτ.1, Real.smoothTransition.lt_one_of_lt_one hτ.2⟩
  have hθc : ContDiff ℝ 1 θ := Real.smoothTransition.contDiff (n := 1)
  have hsm : ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) 1 δ := by
    intro τ
    rcases le_or_gt τ 0 with h0 | h0
    · refine (hg' τ h0).1.congr_of_eventuallyEq ?_
      filter_upwards [Iio_mem_nhds (h0.trans_lt (lt_min hε' one_pos))] with s hs
      rcases le_or_gt s 0 with h1 | h1
      · rw [hδ0 s h1, (hg' s h1).2]
      · rw [hδm s h1 (lt_of_lt_of_le hs (min_le_right _ _)),
          hgE' s h1 (lt_of_lt_of_le hs (min_le_left _ _))]
    rcases le_or_gt 1 τ with h1 | h1
    · have h2 : ContMDiffAt 𝓘(ℝ) 𝓘(ℝ, ℂ) 1 (fun s => g (1 - s)) τ :=
        ContMDiffAt.comp (I' := 𝓘(ℝ)) τ (g := g) (f := fun s : ℝ => 1 - s) (hg _ (by linarith)).1
          (contDiff_const.sub contDiff_id).contDiffAt.contMDiffAt
      refine h2.congr_of_eventuallyEq ?_
      have h3 : 1 - min ε 1 < τ := by linarith [lt_min hε (one_pos (α := ℝ))]
      filter_upwards [Ioi_mem_nhds h3] with s hs
      have hs' : 1 - min ε 1 < s := hs
      rcases le_or_gt 1 s with h4 | h4
      · rw [hδ1 s h4, (hg _ (by linarith)).2]
      · rw [hδm s (by linarith [min_le_right ε 1]) h4,
          hgE _ (by linarith) (by linarith [min_le_left ε 1]), ← theta_one_sub, sub_sub_cancel]
    · have h2 := cdiff_of_sol h𝓛 (hsol _ (hθm τ ⟨h0, h1⟩))
        ((Complex.ofRealCLM.contDiff.mul contDiff_const).contDiffAt)
      exact (ContMDiffAt.comp (I' := 𝓘(ℝ)) τ (g := γ) (f := θ) h2
        hθc.contDiffAt.contMDiffAt).congr_of_eventuallyEq (hloc τ ⟨h0, h1⟩)
  refine ⟨δ, ⟨hsm, by rw [hδ0 0 le_rfl]; exact hγ.left, by rw [hδ1 1 le_rfl]; exact hγ.right⟩, ?_⟩
  -- the velocity
  have hθd : ∀ τ, HasDerivAt θ (deriv θ τ) τ := fun τ =>
    (hθc.differentiable one_ne_zero τ).hasDerivAt
  have hconst : ∀ (y : S₀) (τ : ℝ), pathVelocity b (fun _ => y) τ = 0 := fun y τ => by
    have h1 : pathVelocity b ((fun _ : ℝ => y) ∘ fun _ => (0 : ℝ)) τ = _ :=
      velocity_comp b (γ := fun _ : ℝ => y) (σ := fun _ => (0 : ℝ)) (s' := 0)
        mdifferentiableAt_const (hasDerivAt_const _ _)
    rw [zero_smul] at h1
    exact h1
  have hden : ∀ τ ∈ ({0, 1} : Set ℝ)ᶜ, pathVelocity b δ τ = deriv θ τ • c := by
    intro τ hτ
    simp only [mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or] at hτ
    rcases lt_or_gt_of_ne hτ.1 with h0 | h0
    · have e1 : δ =ᶠ[𝓝 τ] fun _ => γ 0 := by
        filter_upwards [Iio_mem_nhds h0] with s hs using hδ0 s (le_of_lt hs)
      have e2 : θ =ᶠ[𝓝 τ] fun _ => 0 := by
        filter_upwards [Iio_mem_nhds h0] with s hs using
          Real.smoothTransition.zero_of_nonpos (le_of_lt hs)
      rw [pathVelocity_congr b e1, hconst, e2.deriv_eq, deriv_const, zero_smul]
    rcases lt_or_gt_of_ne hτ.2 with h1 | h1
    · obtain ⟨h2, h3⟩ := vel_of_sol h𝓛 (hsol _ (hθm τ ⟨h0, h1⟩))
      rw [pathVelocity_congr b (hloc τ ⟨h0, h1⟩), velocity_comp b h2 (hθd τ), h3]
    · have e1 : δ =ᶠ[𝓝 τ] fun _ => γ 1 := by
        filter_upwards [Ioi_mem_nhds h1] with s hs using hδ1 s (le_of_lt hs)
      have e2 : θ =ᶠ[𝓝 τ] fun _ => 1 := by
        filter_upwards [Ioi_mem_nhds h1] with s hs using
          Real.smoothTransition.one_of_one_le (le_of_lt hs)
      rw [pathVelocity_congr b e1, hconst, e2.deriv_eq, deriv_const, zero_smul]
  have hcont : Continuous fun τ => pathVelocity b δ τ := continuous_pathVelocity b hsm
  have hcont' : Continuous fun τ => deriv θ τ • c :=
    (hθc.continuous_deriv le_rfl).smul continuous_const
  have hdense : Dense ({0, 1} : Set ℝ)ᶜ := (Set.toFinite _).countable.dense_compl ℝ
  exact fun τ => congrFun (hcont.ext_on hdense hcont' hden) τ

/-- the period of this path up to the time `t` -/
lemma saddle_path_int {δ : ℝ → S₀} {c : ℂ} (h : ∀ τ, fv (cv b) δ τ = deriv θ τ • c) (t : ℝ) :
    ∫ r in (0 : ℝ)..t, fv (cv b) δ r = θ t • c := by
  have hθc : ContDiff ℝ 1 θ := Real.smoothTransition.contDiff (n := 1)
  simp_rw [h]
  rw [intervalIntegral.integral_smul_const, intervalIntegral.integral_deriv_eq_sub
    (fun τ _ => hθc.differentiable one_ne_zero τ)
    ((hθc.continuous_deriv le_rfl).intervalIntegrable _ _), Real.smoothTransition.zero, sub_zero]

/-! ### Nearby structures -/

/-- **the periods along a path up to the time `t` converge**, uniformly in `t` -/
theorem tendsto_int {a : ℕ → TranslationStructure S₀ p₀ κ} {a₀ : TranslationStructure S₀ p₀ κ}
    (h : Conv a a₀) {δ : ℝ → S₀} (hδ : ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) 1 δ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖(∫ r in (0 : ℝ)..t, fv (cv (a n)) δ r) - ∫ r in (0 : ℝ)..t, fv (cv a₀) δ r‖ ≤ ε := by
  have hloc : ∀ t₀ : ℝ, ∃ V ∈ 𝓝 t₀, ∀ᶠ n in atTop, ∀ t ∈ V,
      ‖fv (cv (a n)) δ t - fv (cv a₀) δ t‖ ≤ ε := by
    intro t₀
    set e := chartAt ℂ (δ t₀) with he
    have hea : e ∈ atlas ℂ S₀ := chart_mem_atlas ℂ _
    have hs : δ t₀ ∈ e.source := mem_chart_source ℂ _
    obtain ⟨R, hR, hb⟩ := Metric.nhds_basis_closedBall.mem_iff.1
      (e.open_target.mem_nhds (e.map_source hs))
    have h1 : ContDiffAt ℝ 1 (fun s => e (δ s)) t₀ :=
      contMDiffAt_iff_contDiffAt.1 ((contMDiffAt_c hea hs).comp t₀ (hδ t₀))
    have h2 : ContinuousAt (deriv fun s => e (δ s)) t₀ :=
      (h1.continuousAt_fderiv one_ne_zero).clm_apply continuousAt_const
    set M := ‖deriv (fun s => e (δ s)) t₀‖ + 1 with hM
    have hM0 : 0 < M := by positivity
    refine ⟨{t | (δ t ∈ e.source ∧ e (δ t) ∈ closedBall (e (δ t₀)) R) ∧
      ‖deriv (fun s => e (δ s)) t‖ < M}, ?_, ?_⟩
    · refine inter_mem ((hδ.continuous.continuousAt.eventually
        (e.open_source.mem_nhds hs)).and ?_) (h2.norm.eventually (gt_mem_nhds (lt_add_one _)))
      exact ((e.continuousAt hs).comp (f := δ) hδ.continuous.continuousAt).eventually
        (closedBall_mem_nhds _ hR)
    · filter_upwards [h e hea _ hb (isCompact_closedBall _ _) (ε / M) (by positivity)]
        with n hn t ht
      have hmd := hδ.mdifferentiable one_ne_zero t
      rw [fv_chart _ hea hmd ht.1.1, fv_chart _ hea hmd ht.1.1, ch_cv, ch_cv]
      refine (hn _ ht.1.2 _).trans ?_
      calc ε / M * ‖deriv (fun s => e (δ s)) t‖ ≤ ε / M * M :=
            mul_le_mul_of_nonneg_left (le_of_lt ht.2) (by positivity)
        _ = ε := by field_simp
  choose V hV hVn using hloc
  obtain ⟨T, -, hT⟩ := isCompact_Icc.elim_nhds_subcover (s := Icc (0 : ℝ) 1) V fun t _ => hV t
  filter_upwards [(Filter.eventually_all_finset T).2 fun t _ => hVn t] with n hn t ht
  rw [← intervalIntegral.integral_sub
    (((isCl_cv _).continuous_fv hδ).intervalIntegrable _ _)
    (((isCl_cv _).continuous_fv hδ).intervalIntegrable _ _)]
  have h3 := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := t)
    (C := ε) (f := fun t => fv (cv (a n)) δ t - fv (cv a₀) δ t) fun r hr => by
      rw [uIoc_of_le ht.1] at hr
      obtain ⟨s, hs, hst⟩ := mem_iUnion₂.1 (hT ⟨hr.1.le, hr.2.trans ht.2⟩)
      exact hn s hs r hst
  refine h3.trans ?_
  rw [sub_zero, abs_of_nonneg ht.1]
  exact mul_le_of_le_one_right hε.le ht.2

/-- **a saddle connection leaves a saddle connection of nearly the same length on the nearby
structures** -/
theorem eventually_saddle {a : ℕ → TranslationStructure S₀ p₀ κ}
    {a₀ : TranslationStructure S₀ p₀ κ} (h : Conv a a₀) {γ : ℝ → S₀} {c : ℂ}
    (hγ : IsSaddleConnection a₀ γ c) {s : ℝ} (hs : ‖c‖ < s) :
    ∀ᶠ n in atTop, ∃ ℓ ∈ saddleLengths (a n), ℓ < s := by
  obtain ⟨δ, hδ, hv⟩ := exists_saddle_path hγ
  have hc := norm_pos_iff.2 hγ.ne_zero
  have hε : 0 < min ((s - ‖c‖) / 2) (‖c‖ / 2) := lt_min (by linarith) (by linarith)
  filter_upwards [tendsto_int h hδ.1 hε] with n hn
  by_contra hcon
  push Not at hcon
  have h1 := period_eq_zero (a n) hcon hδ fun t ht => by
    have h2 := hn t ht
    rw [saddle_path_int hv] at h2
    have h3 : ‖θ t • c‖ ≤ ‖c‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.smoothTransition.nonneg t)]
      exact mul_le_of_le_one_left hc.le (Real.smoothTransition.le_one t)
    have h4 := norm_le_norm_add_norm_sub' (∫ r in (0 : ℝ)..t, fv (cv (a n)) δ r) (θ t • c)
    have h5 := min_le_left ((s - ‖c‖) / 2) (‖c‖ / 2)
    linarith
  have h2 := hn 1 ⟨zero_le_one, le_rfl⟩
  rw [saddle_path_int hv, Real.smoothTransition.one, one_smul] at h2
  change ‖fP (cv (a n)) δ - c‖ ≤ _ at h2
  rw [h1, zero_sub, norm_neg] at h2
  have h5 := min_le_right ((s - ‖c‖) / 2) (‖c‖ / 2)
  linarith

/-- **a structure with a nonzero relative period has a saddle connection** -/
theorem exists_saddle (b : TranslationStructure S₀ p₀ κ) {δ : ℝ → S₀} (hδ : Adm p₀ δ)
    (h : b.pathPeriod δ ≠ 0) : (saddleLengths b).Nonempty := by
  by_contra hcon
  rw [not_nonempty_iff_eq_empty] at hcon
  have hc : Continuous fun t => ∫ r in (0 : ℝ)..t, fv (cv b) δ r :=
    intervalIntegral.continuous_primitive
      (fun _ _ => ((isCl_cv b).continuous_fv hδ.1).intervalIntegrable _ _) 0
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (0 : ℝ) 1)
    hc.continuousOn
  exact h (period_eq_zero b (s := M + 1) (by rw [hcon]; exact fun _ h => h.elim) hδ
    fun t ht => (hM t ht).trans_lt (lt_add_one M))

/-! ### The systole -/

section Stratum

open Moduli

variable {g : ℕ} {X : Type*} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X] [MulAction SL(2, ℝ) X]
  [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ} [hS : IsAbelianStratum g κ A] (𝔐 : SurfaceModel g κ A)

/-- every surface of the stratum has a saddle connection -/
theorem saddleLengths_nonempty (x : X) : (saddleLengths (𝔐.α x)).Nonempty := by
  obtain ⟨U, β, γ, P, -, hxU, -, -, hβ, hγ, h⟩ := 𝔐.spec.2.2.2.2.1
    (chartAt (PeriodSpace (abelianPeriodDim g m)) x) (chart_mem_atlas _ _) x (mem_chart_source _ _)
  obtain ⟨h1, h2⟩ := h ⟨x, hxU⟩
  have h3 : ∃ j, (β ⟨x, hxU⟩).pathPeriod (γ j) ≠ 0 := by
    by_contra hcon
    push Not at hcon
    have hA := hS.periodManifold.isQuadraticConeScaling.area_pos x
    have h3 : periodSpaceToComplex (abelianPeriodDim g m)
        (chartAt (PeriodSpace (abelianPeriodDim g m)) x x) = 0 := funext fun j => by
      rw [h1 j, hcon j]; rfl
    have h4 : chartAt (PeriodSpace (abelianPeriodDim g m)) x x = 0 := by
      refine Prod.ext (funext fun j => ?_) (funext fun j => ?_)
      · have := congrArg Complex.re (congrFun h3 j)
        simpa [periodSpaceToComplex_apply] using this
      · have := congrArg Complex.im (congrFun h3 j)
        simpa [periodSpaceToComplex_apply] using this
    refine hA.ne' (h2.trans ?_)
    rw [riemannBilinearArea_def]
    refine Finset.sum_eq_zero fun k _ => ?_
    simp only [periodSpaceToComplex_apply]
    rw [h4]
    simp
  obtain ⟨j, hj⟩ := h3
  have h4 := exists_saddle _ ⟨(hγ j).1, (hγ j).2.1, (hγ j).2.2⟩ hj
  obtain ⟨_, γ', c, hγ', rfl⟩ := h4
  obtain ⟨γ'', h5⟩ := Sat10Top.saddle_map (hβ ⟨x, hxU⟩) hγ'
  exact ⟨_, γ'', c, h5, rfl⟩

/-- **the systole is upper semicontinuous on the stratum** -/
theorem upperSemicontinuous_sys :
    UpperSemicontinuous fun x : unitAreaLocus A => 𝔐.sys x := by
  intro x r hr
  by_contra hcon
  obtain ⟨y, hy, hyr⟩ := Filter.exists_seq_forall_of_frequently (not_eventually.1 hcon)
  obtain ⟨U, β, -, -, hU, hxU, -, hβc, hβ, -⟩ := 𝔐.spec.2.2.2.2.1
    (chartAt (PeriodSpace (abelianPeriodDim g m)) (x : X)) (chart_mem_atlas _ _) x
    (mem_chart_source _ _)
  -- the surfaces of the sequence on the fixed surface
  have hy' : Tendsto (fun n => (y n : X)) atTop (𝓝 (x : X)) :=
    (continuous_subtypeVal.tendsto x).comp hy
  classical
  let t : ℕ → U := fun n => if h : (y n : X) ∈ U then ⟨y n, h⟩ else ⟨x, hxU⟩
  have h2 : ∀ᶠ n in atTop, (t n : X) = y n := by
    filter_upwards [hy'.eventually (hU.mem_nhds hxU)] with n hn
    have h3 : (y n : X) ∈ U := hn
    simp only [t, h3, ↓reduceDIte]
  have ht : Tendsto t atTop (𝓝 ⟨x, hxU⟩) :=
    tendsto_subtype_rng.2 (hy'.congr' (h2.mono fun n hn => hn.symm))
  have hconv : Conv (fun n => β (t n)) (β ⟨x, hxU⟩) := Conv.of_family hβc ht
  -- a short saddle connection of `x` leaves one of `y n`
  obtain ⟨_, ⟨γ, c, hγ, rfl⟩, hlt⟩ :=
    exists_lt_of_csInf_lt (saddleLengths_nonempty 𝔐 (x : X)) hr
  obtain ⟨γ₀, hγ₀⟩ := Sat10Top.saddle_map (hβ ⟨x, hxU⟩).symm hγ
  obtain ⟨n, ⟨_, ⟨γ₁, c₁, hγ₁, rfl⟩, h3⟩, h4⟩ := ((eventually_saddle hconv hγ₀ hlt).and h2).exists
  obtain ⟨γ₂, hγ₂⟩ := Sat10Top.saddle_map (hβ (t n)) hγ₁
  rw [h4] at hγ₂
  refine hyr n (lt_of_le_of_lt (csInf_le ⟨0, ?_⟩ ⟨γ₂, c₁, hγ₂, rfl⟩) h3)
  rintro ℓ ⟨-, c, -, rfl⟩
  exact norm_nonneg c

end Stratum

end Sys

/-- **the systole is upper semicontinuous on the stratum** (the statement of the axiom
`Background.upperSemicontinuous_sys`) -/
theorem upperSemicontinuous_sys {g m : ℕ} {κ : Fin m → ℕ} {X : Type*} [TopologicalSpace X]
    [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X]
    [BorelSpace X] [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X] [MulAction SL(2, ℝ) X]
    [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ} [IsAbelianStratum g κ A]
    (𝔐 : SurfaceModel g κ A) :
    UpperSemicontinuous fun x : unitAreaLocus A => 𝔐.sys x :=
  Sys.upperSemicontinuous_sys 𝔐

end Usc
end RationalBilliards
