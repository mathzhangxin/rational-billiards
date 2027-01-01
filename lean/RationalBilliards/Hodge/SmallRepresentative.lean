/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Hodge.InteriorEstimates
import RationalBilliards.Strata.FlatDistance

/-!
# The representative of small sup norm of Lemma 5.2, along a path

Paper, proof of Lemma 5.2 (tex 1673–1685).

* `NatCharts α r` (proved in `Sat13TopChart` at the scale `r_Z`): the natural
  coordinates of the flat structure ("disjoint embedded cone
  disks of radius `10 r_Z` at the zeros, and embedded flat disks of radius `r_Z` at distance at
  least `2 r_Z` from them", tex 1661–1664; "the conformal root coordinate", tex 1676): complex
  charts in which `ω = (k+1) w^k dw`, resp. `ω = dw`.
* `EnergyLe α ϑ E` (from the total energy, `Sat13TopEnergy`): the energy of the
  form `ϑ` in every chart disk is at most `E²` ("energy is
  conformally invariant in dimension two", tex 1679).
-/

open MeasureTheory Set Filter Topology Metric Dynamics
open scoped ENNReal Manifold ContDiff MatrixGroups Real

namespace RationalBilliards
namespace Sat12Com

open Sat11Top TauCeti.RiemannSurface

variable {S₀ : Type} [TopologicalSpace S₀] [T2Space S₀] [CompactSpace S₀] [ConnectedSpace S₀]
  [bc : ChartedSpace ℂ S₀] [IsManifold 𝓘(ℝ, ℂ) ((⊤ : ℕ∞) : WithTop ℕ∞) S₀] {m : ℕ}
  {p₀ : Fin m → S₀} {κ : Fin m → ℕ}

/-! ## 1. Velocities in a complex chart -/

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

lemma formPeriod_eq (α : TranslationStructure S₀ p₀ κ) (η : @OneForm S₀ _ α.complexCharts)
    (γ : ℝ → S₀) : formPeriod α η γ = ∫ t in (0 : ℝ)..1, formVel α η γ t := rfl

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

/-- a holomorphic function on a closed disk has a primitive on the open disk with value `0` at the
centre -/
theorem exists_prim_zero {h : ℂ → ℂ} {R : ℝ} (hR : 0 < R)
    (hh : ∀ z ∈ closedBall (0 : ℂ) R, AnalyticAt ℂ h z) :
    ∃ F : ℂ → ℂ, F 0 = 0 ∧ ∀ w ∈ ball (0 : ℂ) R, HasDerivAt F (h w) w := by
  let η : ℂ → ℂ →L[ℝ] ℂ := fun w =>
    (ContinuousLinearMap.toSpanSingleton ℂ (h w)).restrictScalars ℝ
  have hloc : ∀ z ∈ closedBall (0 : ℂ) R, ∃ F, ∀ᶠ w in 𝓝 z, HasFDerivAt F (η w) w := by
    intro z hz
    obtain ⟨ρ, hρ, hb⟩ := Metric.eventually_nhds_iff_ball.1 (hh z hz).eventually_analyticAt
    obtain ⟨F, hF⟩ := Sat10Top.exists_prim_ray (f := h) (c := z) (r := ρ)
      fun w hw => (hb w hw).differentiableAt.differentiableWithinAt
    refine ⟨F, ?_⟩
    filter_upwards [ball_mem_nhds z (half_pos hρ)] with w hw
    exact (hF w hw).hasFDerivAt.restrictScalars ℝ
  obtain ⟨F, hF⟩ := Sat10Top.exists_prim_ball hR hloc
  refine ⟨fun w => F w - F 0, sub_self _, fun w hw => ?_⟩
  have h1 : HasFDerivAt F (ContinuousLinearMap.toSpanSingleton ℂ (h w)) w :=
    hasFDerivAt_of_restrictScalars ℝ (hF w hw) rfl
  exact (h1.hasDerivAt.congr_deriv (by simp)).sub_const _

/-! ## 2. The natural charts and the cut-off primitive -/

/-- (D) **the natural coordinates of the flat structure at scale `r`** (tex 1661–1664, 1676): around
every zero a closed cone disk of radius `10 r`, in the root coordinate `w` with
`ω = (k + 1) w^k dw` (flat distance `|w|^{k+1}` to the zero), the disks being disjoint; around every
point at distance at least `2 r` from the zeros a flat disk of radius `r`, in a coordinate with
`ω = dw`.  The charts are charts of the Riemann surface; nothing on other forms is in it.
A theorem at the scale `r_Z`: `Sat13.natCharts_of_rsys` -/
structure NatCharts (α : TranslationStructure S₀ p₀ κ) (r : ℝ) where
  c : Fin m → OpenPartialHomeomorph S₀ ℂ
  R : Fin m → ℝ
  hc : ∀ i, c i ∈ @IsManifold.maximalAtlas ℂ _ ℂ _ _ ℂ _ 𝓘(ℂ) 1 S₀ _ α.complexCharts
  hp : ∀ i, p₀ i ∈ (c i).source
  hp0 : ∀ i, c i (p₀ i) = 0
  hR : ∀ i, 0 < R i
  hRr : ∀ i, R i ^ (κ i + 1) = 10 * r
  hball : ∀ i, closedBall 0 (R i) ⊆ (c i).target
  hω : ∀ i, ∀ w ∈ ball (0 : ℂ) (R i),
    @OneForm.coeff S₀ _ α.complexCharts α.ω (c i) w = (κ i + 1 : ℂ) * w ^ κ i
  disj : ∀ i j, i ≠ j → ∀ y, y ∈ (c i).source → ‖c i y‖ < R i → y ∈ (c j).source →
    ¬ ‖c j y‖ < R j
  flat : ∀ y, (∀ i, y ∈ (c i).source → ‖c i y‖ < R i → 2 * r ≤ ‖c i y‖ ^ (κ i + 1)) →
    ∃ c' ∈ @IsManifold.maximalAtlas ℂ _ ℂ _ _ ℂ _ 𝓘(ℂ) 1 S₀ _ α.complexCharts,
      y ∈ c'.source ∧ c' y = 0 ∧ ball 0 r ⊆ c'.target ∧
        ∀ w ∈ ball (0 : ℂ) r, @OneForm.coeff S₀ _ α.complexCharts α.ω c' w = 1

/-- (D) **the energy of `ϑ` is at most `E²`** in every disk of a chart ("energy is conformally
invariant in dimension two", tex 1679): `∫ |h|² dA` for `ϑ = h dw` -/
def EnergyLe (α : TranslationStructure S₀ p₀ κ) (ϑ : @OneForm S₀ _ α.complexCharts) (E : ℝ) :
    Prop :=
  ∀ c ∈ @IsManifold.maximalAtlas ℂ _ ℂ _ _ ℂ _ 𝓘(ℂ) 1 S₀ _ α.complexCharts, ∀ R : ℝ,
    ball 0 R ⊆ c.target →
      ∫⁻ w in ball (0 : ℂ) R, ‖@OneForm.coeff S₀ _ α.complexCharts ϑ c w‖ₑ ^ 2 ≤
        ENNReal.ofReal (E ^ 2)

/-- the cut-off function of the square of the relative flat distance: `1` up to distance `2 r`, `0`
from distance `5 r` (tex 1680–1682) -/
noncomputable def cut (u : ℝ) : ℝ := Real.smoothTransition ((25 - u) / 21)

lemma cut_contDiff : ContDiff ℝ 1 cut :=
  Real.smoothTransition.contDiff.comp (by fun_prop)

lemma cut_mem (u : ℝ) : cut u ∈ Icc (0 : ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

lemma cut_one {u : ℝ} (h : u ≤ 4) : cut u = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

lemma cut_zero {u : ℝ} (h : 25 ≤ u) : cut u = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

lemma exists_cut_bound : ∃ M : ℝ, 0 ≤ M ∧ ∀ u ∈ Icc (0 : ℝ) 25, |deriv cut u| ≤ M := by
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 25)).exists_bound_of_continuousOn
    (cut_contDiff.continuous_deriv le_rfl).continuousOn
  exact ⟨max M 0, le_max_right _ _, fun u hu => (hM u hu).trans (le_max_left _ _)⟩

lemma deriv_cut_zero {u : ℝ} (h : 25 < u) : deriv cut u = 0 := by
  have : cut =ᶠ[𝓝 u] fun _ => 0 := by
    filter_upwards [Ioi_mem_nhds h] with v hv using cut_zero (le_of_lt hv)
  rw [this.deriv_eq, deriv_const]

/-- **the derivative of the cut-off primitive** in one cone disk: `P` the flat coordinate, `F` the
primitive of the form; velocities `v` of `ω` and `u` of the form -/
theorem hasDerivAt_cut {P F : ℝ → ℂ} {t r M B : ℝ} {v u : ℂ} (hr : 0 < r) (hP : HasDerivAt P v t)
    (hF : HasDerivAt F u t) (hM : ∀ u ∈ Icc (0 : ℝ) 25, |deriv cut u| ≤ M) (hM0 : 0 ≤ M)
    (hB : ‖P t‖ ≤ 5 * r → ‖F t‖ ≤ B) (hB0 : 0 ≤ B) :
    ∃ g : ℂ, HasDerivAt (fun s => ((cut (‖P s‖ ^ 2 / r ^ 2) : ℝ) : ℂ) * F s) g t ∧
      ‖g - ((cut (‖P t‖ ^ 2 / r ^ 2) : ℝ) : ℂ) * u‖ ≤ 10 * M * B / r * ‖v‖ := by
  have h1 : HasDerivAt (fun s => ‖P s‖ ^ 2) (2 * inner ℝ (P t) v) t := hP.norm_sq
  have h2 := h1.div_const (r ^ 2)
  have h3 := ((cut_contDiff.differentiable one_ne_zero _).hasDerivAt.comp t h2).ofReal_comp.mul hF
  refine ⟨_, h3, ?_⟩
  set q := ‖P t‖ ^ 2 / r ^ 2 with hq
  have hq0 : 0 ≤ q := by positivity
  have e : ∀ a b c d : ℂ, a * b + c * d - c * d = a * b := fun a b c d => by ring
  simp only [Function.comp_apply]
  rw [e, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul]
  by_cases h25 : 25 < q
  · rw [deriv_cut_zero h25]; simp only [abs_zero, zero_mul]; positivity
  have hP5 : ‖P t‖ ≤ 5 * r := by
    have h4 : ‖P t‖ ^ 2 ≤ (5 * r) ^ 2 := by
      have := not_lt.1 h25
      rw [hq, div_le_iff₀ (by positivity)] at this
      nlinarith
    exact le_of_sq_le_sq h4 (by positivity)
  have h5 : |2 * inner ℝ (P t) v / r ^ 2| ≤ 10 / r * ‖v‖ := by
    rw [abs_div, abs_mul, abs_two, abs_of_pos (by positivity : 0 < r ^ 2),
      div_le_iff₀ (by positivity)]
    calc 2 * |inner ℝ (P t) v| ≤ 2 * (‖P t‖ * ‖v‖) := by gcongr; exact abs_real_inner_le_norm _ _
      _ ≤ 2 * (5 * r * ‖v‖) := by gcongr
      _ = 10 / r * ‖v‖ * r ^ 2 := by field_simp; ring
  calc |deriv cut q| * |2 * inner ℝ (P t) v / r ^ 2| * ‖F t‖ ≤ M * (10 / r * ‖v‖) * B := by
        gcongr
        · exact hM q ⟨hq0, not_lt.1 h25⟩
        · exact hB hP5
    _ = _ := by ring

/-! ## 3. The period along a path -/

/-- the velocity of a holomorphic form along a path is continuous where the path is `C¹` -/
theorem continuousAt_formVel (α : TranslationStructure S₀ p₀ κ) {η : @OneForm S₀ _ α.complexCharts}
    (hη : ∀ x, @OneForm.HolomorphicAt S₀ _ α.complexCharts η x) {γ : ℝ → S₀} {t : ℝ}
    (hγ : ContMDiffAt 𝓘(ℝ) 𝓘(ℝ, ℂ) 1 γ t) : ContinuousAt (formVel α η γ) t := by
  obtain ⟨f, hf, hdf⟩ := @Sat10Top.OneFormAux.exists_mvfderiv_eventuallyEq
    S₀ _ α.complexCharts α.isRiemannSurface η (γ t) (hη (γ t))
  have h1 := @contMDiffAt_real_of_holo S₀ _ α.complexCharts α.isRiemannSurface f (γ t) hf
  have h2 : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 f (γ t) :=
    @ContMDiffAt.comp ℝ _ ℂ _ _ ℂ _ 𝓘(ℝ, ℂ) S₀ _ ℂ _ _ ℂ _ 𝓘(ℝ, ℂ) S₀ _
      ℂ _ _ ℂ _ 𝓘(ℝ, ℂ) ℂ _ bc α.complexCharts _ id 1 f (γ t) h1 (α.contMDiff_id_toComplex (γ t))
  have h3 : ContDiffAt ℝ 1 (fun s => f (γ s)) t :=
    contMDiffAt_iff_contDiffAt.1 (h2.comp t hγ)
  have h4 : ContinuousAt (deriv fun s => f (γ s)) t := by
    have h5 := h3.continuousAt_fderiv one_ne_zero
    have h6 : (deriv fun s => f (γ s)) = fun s => fderiv ℝ (fun s => f (γ s)) s 1 := by
      ext s; exact fderiv_apply_one_eq_deriv.symm
    rw [h6]
    exact h5.clm_apply continuousAt_const
  refine h4.congr ?_
  have hM : IsManifold 𝓘(ℝ, ℂ) 1 S₀ := IsManifold.of_le (n := ((⊤ : ℕ∞) : WithTop ℕ∞)) (by simp)
  filter_upwards [(hγ.continuousAt.tendsto).eventually (hf.and hdf),
    (contMDiffAt_iff_contMDiffAt_nhds (by simp)).1 hγ] with s hs hs'
  rw [(hasDerivAt_holo α hs.1 (hs'.mdifferentiableAt one_ne_zero)).deriv, hs.2]
  rfl

/-- **the pointwise bound off the zeros** (tex 1673–1675) -/
theorem norm_formVel_le {α : TranslationStructure S₀ p₀ κ} {r E : ℝ} (N : NatCharts α r)
    (hr : 0 < r) (hE : 0 ≤ E) {ϑ : @OneForm S₀ _ α.complexCharts}
    (hϑ : ∀ x, @OneForm.HolomorphicAt S₀ _ α.complexCharts ϑ x) (hen : EnergyLe α ϑ E)
    {γ : ℝ → S₀} {t : ℝ} (hγ : MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ, ℂ) γ t)
    (hy : ∀ i, γ t ∈ (N.c i).source → ‖N.c i (γ t)‖ < N.R i →
      2 * r ≤ ‖N.c i (γ t)‖ ^ (κ i + 1)) :
    ‖formVel α ϑ γ t‖ ≤ E / (√π * r) * ‖formVel α α.ω γ t‖ := by
  obtain ⟨c', hc', hs, h0, hb, hω⟩ := N.flat _ hy
  obtain ⟨w', -, hv⟩ := exists_vel_chart α hc' hγ hs
  rw [hv ϑ, hv α.ω, h0, hω 0 (mem_ball_self hr), one_mul, norm_mul]
  gcongr
  have hd : DifferentiableOn ℂ (@OneForm.coeff S₀ _ α.complexCharts ϑ c') (ball 0 r) := fun w hw =>
    ((@OneForm.holomorphicAt_symm_iff_of_mem_maximalAtlas S₀ _ α.complexCharts ϑ c'
      α.isRiemannSurface hc' w (hb hw)).1 (hϑ _)).differentiableAt.differentiableWithinAt
  have := norm_le_of_energy hd hE (hen c' hc' r hb) (w := 0) (by simpa using hr)
  simpa using this

/-- the constant of the representative: it depends on the orders of the zeros only -/
noncomputable def harmConst (κ : Fin m → ℕ) : ℝ :=
  (√π)⁻¹ + 10 * exists_cut_bound.choose * ∑ i, (√π * (2 ^ ((κ i + 1 : ℝ)⁻¹) - 1))⁻¹

lemma root_pos (k : ℕ) : 0 < √π * (2 ^ ((k + 1 : ℝ)⁻¹) - 1) := by
  have : (1 : ℝ) < 2 ^ ((k + 1 : ℝ)⁻¹) := Real.one_lt_rpow (by norm_num) (by positivity)
  exact mul_pos (Real.sqrt_pos.2 Real.pi_pos) (by linarith)

lemma harmConst_nonneg (κ : Fin m → ℕ) : 0 ≤ harmConst κ := by
  have h1 := exists_cut_bound.choose_spec.1
  have h2 : 0 ≤ ∑ i, (√π * (2 ^ ((κ i + 1 : ℝ)⁻¹) - 1))⁻¹ :=
    Finset.sum_nonneg fun i _ => (inv_pos.2 (root_pos (κ i))).le
  unfold harmConst
  positivity

/-- **The cut-off primitives of all zeros along the path** (tex 1675–1685): a function `G` on the
surface that vanishes at the zeros and is continuous there, such that along every path, at every
time where it is differentiable, the velocity of
`ϑ - dG` is at most `C E r⁻¹` times the flat velocity -/
theorem exists_cutoff {α : TranslationStructure S₀ p₀ κ} {r E : ℝ} (N : NatCharts α r) (hr : 0 < r)
    (hE : 0 ≤ E) {ϑ : @OneForm S₀ _ α.complexCharts}
    (hϑ : ∀ x, @OneForm.HolomorphicAt S₀ _ α.complexCharts ϑ x) (hen : EnergyLe α ϑ E) :
    ∃ G : S₀ → ℂ, (∀ i, G (p₀ i) = 0) ∧ (∀ i, ContinuousAt G (p₀ i)) ∧
      ∀ (γ : ℝ → S₀) (t : ℝ), MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ, ℂ) γ t →
        ∃ g : ℂ, HasDerivAt (fun s => G (γ s)) g t ∧
          ‖formVel α ϑ γ t - g‖ ≤ harmConst κ * E / r * ‖formVel α α.ω γ t‖ := by
  classical
  have hM0 := exists_cut_bound.choose_spec.1
  have hM := exists_cut_bound.choose_spec.2
  have hHC : harmConst κ = (√π)⁻¹ + 10 * exists_cut_bound.choose *
    ∑ i, (√π * (2 ^ ((κ i + 1 : ℝ)⁻¹) - 1))⁻¹ := rfl
  set M := exists_cut_bound.choose with hMd
  -- the coefficients and their primitives
  let h : Fin m → ℂ → ℂ := fun i => @OneForm.coeff S₀ _ α.complexCharts ϑ (N.c i)
  have han : ∀ i, ∀ z ∈ closedBall (0 : ℂ) (N.R i), AnalyticAt ℂ (h i) z := fun i z hz =>
    (@OneForm.holomorphicAt_symm_iff_of_mem_maximalAtlas S₀ _ α.complexCharts ϑ (N.c i)
      α.isRiemannSurface (N.hc i) z (N.hball i hz)).1 (hϑ _)
  choose F hF0 hF using fun i => exists_prim_zero (N.hR i) (han i)
  let U : Fin m → Set S₀ := fun i => {y | y ∈ (N.c i).source ∧ ‖N.c i y‖ < N.R i}
  have hUo : ∀ i, IsOpen (U i) := fun i =>
    (N.c i).continuousOn.norm.isOpen_inter_preimage (N.c i).open_source isOpen_Iio
  let q : Fin m → S₀ → ℝ := fun i y => ‖N.c i y ^ (κ i + 1)‖ ^ 2 / r ^ 2
  let G : Fin m → S₀ → ℂ := fun i y =>
    if y ∈ U i then ((cut (q i y) : ℝ) : ℂ) * F i (N.c i y) else 0
  -- the compact support
  have hsupp : ∀ i, ∀ y ∉ U i, ∀ᶠ y' in 𝓝 y, G i y' = 0 := by
    intro i y hy
    let Q : Set ℂ := {w | ‖w‖ ^ (κ i + 1) ≤ 5 * r}
    have hQ : Q ⊆ ball 0 (N.R i) := fun w hw => by
      rw [mem_ball_zero_iff]
      by_contra hcon
      have h1 := pow_le_pow_left₀ (N.hR i).le (not_lt.1 hcon) (κ i + 1)
      rw [N.hRr i] at h1
      have h2 : ‖w‖ ^ (κ i + 1) ≤ 5 * r := hw
      linarith
    have hQc : IsCompact Q := Metric.isCompact_of_isClosed_isBounded
      (isClosed_le (by fun_prop) continuous_const) (isBounded_ball.subset hQ)
    have hK : IsCompact ((N.c i).symm '' Q) := hQc.image_of_continuousOn
      ((N.c i).continuousOn_symm.mono
        ((hQ.trans ball_subset_closedBall).trans (N.hball i)))
    have hyK : y ∉ (N.c i).symm '' Q := by
      rintro ⟨w, hw, rfl⟩
      have hwt := N.hball i (ball_subset_closedBall (hQ hw))
      exact hy ⟨(N.c i).map_target hwt, by
        rw [(N.c i).right_inv hwt]; exact mem_ball_zero_iff.1 (hQ hw)⟩
    filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hyK] with y' hy'
    by_cases hU : y' ∈ U i
    · have h5 : 5 * r < ‖N.c i y'‖ ^ (κ i + 1) := by
        by_contra hcon
        exact hy' ⟨N.c i y', not_lt.1 hcon, (N.c i).left_inv hU.1⟩
      have h6 : 25 ≤ q i y' := by
        show 25 ≤ ‖N.c i y' ^ (κ i + 1)‖ ^ 2 / r ^ 2
        rw [norm_pow, le_div_iff₀ (by positivity)]
        nlinarith
      simp only [G, hU, ↓reduceIte, cut_zero h6, Complex.ofReal_zero, zero_mul]
    · simp only [G, hU, ↓reduceIte]
  refine ⟨fun y => ∑ i, G i y, fun j => ?_, fun j => ?_, fun γ t hγd => ?_⟩
  · refine Finset.sum_eq_zero fun i _ => ?_
    by_cases hij : i = j
    · subst hij
      simp only [G, N.hp0 i, hF0, mul_zero, ite_self]
    · have : p₀ j ∉ U i := fun hU => N.disj i j hij _ hU.1 hU.2 (N.hp j) (by
        rw [N.hp0 j, norm_zero]; exact N.hR j)
      simp only [G, this, ↓reduceIte]
  · refine tendsto_finsetSum _ fun i _ => ?_
    change ContinuousAt (G i) (p₀ j)
    by_cases hij : i = j
    · subst hij
      have hU : p₀ i ∈ U i := ⟨N.hp i, by rw [N.hp0 i, norm_zero]; exact N.hR i⟩
      have hci : ContinuousAt (N.c i) (p₀ i) := (N.c i).continuousAt (N.hp i)
      have hFi : ContinuousAt (F i) (N.c i (p₀ i)) :=
        (hF i _ (by rw [N.hp0 i]; exact mem_ball_self (N.hR i))).continuousAt
      have hqi : ContinuousAt (q i) (p₀ i) := ((hci.pow (κ i + 1)).norm.pow 2).div_const _
      have h1 : ContinuousAt (fun y => ((cut (q i y) : ℝ) : ℂ) * F i (N.c i y)) (p₀ i) :=
        (Complex.continuous_ofReal.continuousAt.comp
          (cut_contDiff.continuous.continuousAt.comp hqi)).mul (hFi.comp hci)
      refine h1.congr ?_
      filter_upwards [(hUo i).mem_nhds hU] with y hy
      simp only [G, hy, ↓reduceIte]
    · have : p₀ j ∉ U i := fun hU => N.disj i j hij _ hU.1 hU.2 (N.hp j) (by
        rw [N.hp0 j, norm_zero]; exact N.hR j)
      refine (continuousAt_const (y := (0 : ℂ))).congr ?_
      filter_upwards [hsupp i _ this] with y hy using hy.symm
  have hγc := hγd.continuousAt.tendsto
  -- the velocity of the cut-off primitive of one zero
  let Ki : Fin m → ℝ := fun i => (√π * (2 ^ ((κ i + 1 : ℝ)⁻¹) - 1))⁻¹
  have hKi : ∀ i, 0 ≤ Ki i := fun i => (inv_pos.2 (root_pos (κ i))).le
  have hone : ∀ i, ∃ g : ℂ, HasDerivAt (fun s => G i (γ s)) g t ∧ (γ t ∉ U i → g = 0) ∧
      (γ t ∈ U i → ‖g - ((cut (q i (γ t)) : ℝ) : ℂ) * formVel α ϑ γ t‖ ≤
        10 * M * (E * Ki i) / r * ‖formVel α α.ω γ t‖) := by
    intro i
    by_cases hU : γ t ∈ U i
    · obtain ⟨w', hw, hv⟩ := exists_vel_chart α (N.hc i) hγd hU.1
      have hwb : N.c i (γ t) ∈ ball (0 : ℂ) (N.R i) := mem_ball_zero_iff.2 hU.2
      have hP : HasDerivAt (fun s => N.c i (γ s) ^ (κ i + 1)) (formVel α α.ω γ t) t := by
        rw [hv α.ω, N.hω i _ hwb]
        exact (hw.fun_pow (κ i + 1)).congr_deriv (by push_cast; simp)
      have hFd : HasDerivAt (fun s => F i (N.c i (γ s))) (formVel α ϑ γ t) t := by
        rw [hv ϑ, mul_comm]
        exact ((hF i _ hwb).scomp t hw).congr_deriv (smul_eq_mul _ _)
      obtain ⟨g, hg, hgb⟩ := hasDerivAt_cut (M := M) (B := E * Ki i) hr hP hFd hM hM0 (fun h5 => by
        rw [norm_pow] at h5
        have hdiff : DifferentiableOn ℂ (h i) (ball 0 (N.R i)) := fun z hz =>
          (han i z (ball_subset_closedBall hz)).differentiableAt.differentiableWithinAt
        have := prim_root_le (κ i) (N.hR i) hdiff hE (hen _ (N.hc i) _
          (ball_subset_closedBall.trans (N.hball i))) (hF i) (hF0 i) (w := N.c i (γ t)) (by
            rw [N.hRr i]; linarith)
        rwa [div_eq_mul_inv] at this) (mul_nonneg hE (hKi i))
      refine ⟨g, hg.congr_of_eventuallyEq ?_, fun h => absurd hU h, fun _ => hgb⟩
      filter_upwards [hγc.eventually ((hUo i).mem_nhds hU)] with s hs
      have hs' : γ s ∈ U i := hs
      simp only [G, hs', ↓reduceIte, q]
    · refine ⟨0, ?_, fun _ => rfl, fun h => absurd h hU⟩
      refine (hasDerivAt_const t (0 : ℂ)).congr_of_eventuallyEq ?_
      exact hγc.eventually (hsupp i _ hU)
  choose g hg hg0 hgU using hone
  refine ⟨∑ i, g i, HasDerivAt.fun_sum fun i _ => hg i, ?_⟩
  have hπ : 0 < √π := Real.sqrt_pos.2 Real.pi_pos
  have hv0 := norm_nonneg (formVel α α.ω γ t)
  have hS : 0 ≤ ∑ i, Ki i := Finset.sum_nonneg fun i _ => hKi i
  by_cases hex : ∃ i, γ t ∈ U i
  · obtain ⟨i, hi⟩ := hex
    have hoth : ∀ j, j ≠ i → γ t ∉ U j := fun j hj hU =>
      N.disj i j (Ne.symm hj) _ hi.1 hi.2 hU.1 hU.2
    have hsum : ∑ j, g j = g i := Finset.sum_eq_single i (fun j _ hj => hg0 j (hoth j hj)) (by simp)
    rw [hsum]
    set ψ := cut (q i (γ t)) with hψ
    have hψm := cut_mem (q i (γ t))
    -- the part of the form that is not cut off
    have h1 : ‖(1 - (ψ : ℂ)) * formVel α ϑ γ t‖ ≤ E / (√π * r) * ‖formVel α α.ω γ t‖ := by
      have hn : ‖(1 - (ψ : ℂ))‖ ≤ 1 := by
        rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (by linarith [hψm.2])]
        linarith [hψm.1]
      by_cases h2 : 2 * r ≤ ‖N.c i (γ t)‖ ^ (κ i + 1)
      · rw [norm_mul]
        refine (mul_le_of_le_one_left (norm_nonneg _) hn).trans
          (norm_formVel_le N hr hE hϑ hen hγd fun j hj hjR => ?_)
        by_cases hji : j = i
        · subst hji; exact h2
        · exact absurd ⟨hj, hjR⟩ (hoth j hji)
      · have h3 : ψ = 1 := by
          refine cut_one ?_
          show ‖N.c i (γ t) ^ (κ i + 1)‖ ^ 2 / r ^ 2 ≤ 4
          rw [norm_pow, div_le_iff₀ (by positivity)]
          have h4 := (not_le.1 h2).le
          have h5 : 0 ≤ ‖N.c i (γ t)‖ ^ (κ i + 1) := by positivity
          nlinarith
        rw [h3]; simp only [Complex.ofReal_one, sub_self, zero_mul, norm_zero]; positivity
    have h2 := hgU i hi
    have e : formVel α ϑ γ t - g i = (1 - (ψ : ℂ)) * formVel α ϑ γ t -
        (g i - (ψ : ℂ) * formVel α ϑ γ t) := by ring
    rw [e]
    refine (norm_sub_le _ _).trans ((add_le_add h1 h2).trans ?_)
    rw [← add_mul]
    refine mul_le_mul_of_nonneg_right ?_ hv0
    have h3 : Ki i ≤ ∑ j, Ki j := Finset.single_le_sum (fun j _ => hKi j) (Finset.mem_univ i)
    rw [hHC]
    calc E / (√π * r) + 10 * M * (E * Ki i) / r = ((√π)⁻¹ + 10 * M * Ki i) * E / r := by
          field_simp
      _ ≤ _ := by gcongr
  · push Not at hex
    have hsum : ∑ j, g j = 0 := Finset.sum_eq_zero fun j _ => hg0 j (hex j)
    rw [hsum, sub_zero]
    refine (norm_formVel_le N hr hE hϑ hen hγd fun j hj hjR => absurd ⟨hj, hjR⟩ (hex j)).trans ?_
    refine mul_le_mul_of_nonneg_right ?_ hv0
    rw [hHC]
    calc E / (√π * r) = ((√π)⁻¹ + 0) * E / r := by field_simp; ring
      _ ≤ _ := by gcongr; positivity

/-- **The period of a holomorphic form along a `C¹` path between zeros** (tex 1673–1690): at most
`C E r⁻¹` times the flat length of the path -/
theorem norm_formPeriod_le {α : TranslationStructure S₀ p₀ κ} {r E : ℝ} (N : NatCharts α r)
    (hr : 0 < r) (hE : 0 ≤ E) {ϑ : @OneForm S₀ _ α.complexCharts}
    (hϑ : ∀ x, @OneForm.HolomorphicAt S₀ _ α.complexCharts ϑ x) (hen : EnergyLe α ϑ E)
    {i j : Fin m} {γ : ℝ → S₀} (hγ : IsRelPath p₀ κ i j γ) {L : ℝ} (hL : 0 ≤ L)
    (hlen : pathLen α γ ≤ ENNReal.ofReal L) :
    ‖formPeriod α ϑ γ‖ ≤ harmConst κ * E / r * L := by
  obtain ⟨G, hG0, hGc, hG⟩ := exists_cutoff N hr hE hϑ hen
  have hG' := fun t (ht : t ∈ Ioo (0 : ℝ) 1) =>
    hG γ t ((hγ.contMDiffAt t ht).mdifferentiableAt one_ne_zero)
  have hcϑ : ContinuousOn (formVel α ϑ γ) (Ioo 0 1) := fun t ht =>
    (continuousAt_formVel α hϑ (hγ.contMDiffAt t ht)).continuousWithinAt
  have hcω : ContinuousOn (formVel α α.ω γ) (Ioo 0 1) := fun t ht =>
    (continuousAt_formVel α α.holomorphic (hγ.contMDiffAt t ht)).continuousWithinAt
  set B := harmConst κ * E / r with hB
  have hB0 : 0 ≤ B := div_nonneg (mul_nonneg (harmConst_nonneg κ) hE) hr.le
  rw [formPeriod_eq]
  by_cases hiϑ : IntervalIntegrable (formVel α ϑ γ) volume 0 1
  swap
  · rw [intervalIntegral.integral_undef hiϑ, norm_zero]; positivity
  have hlen' : ∫⁻ t in Ioo (0 : ℝ) 1, ‖formVel α α.ω γ t‖ₑ ≤ ENNReal.ofReal L := by
    rw [restrict_Ioo_eq_restrict_Icc]; exact hlen
  have hiω : IntegrableOn (formVel α α.ω γ) (Ioo 0 1) :=
    ⟨hcω.aestronglyMeasurable measurableSet_Ioo, hlen'.trans_lt ENNReal.ofReal_lt_top⟩
  have hiϑ' := (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).1 hiϑ
  let g : ℝ → ℂ := deriv fun s => G (γ s)
  have hg : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt (fun s => G (γ s)) (g t) t := fun t ht => by
    obtain ⟨g', h1, -⟩ := hG' t ht
    exact h1.differentiableAt.hasDerivAt
  have hgb : ∀ t ∈ Ioo (0 : ℝ) 1, ‖formVel α ϑ γ t - g t‖ ≤ B * ‖formVel α α.ω γ t‖ :=
    fun t ht => by
      obtain ⟨g', h1, h2⟩ := hG' t ht
      rwa [(hg t ht).unique h1]
  have hgi' : IntegrableOn g (Ioo 0 1) := by
    refine ((hiω.norm.const_mul B).add hiϑ'.norm).mono' (measurable_deriv _).aestronglyMeasurable
      ((ae_restrict_mem measurableSet_Ioo).mono fun t ht => ?_)
    have := norm_sub_le (formVel α ϑ γ t) (formVel α ϑ γ t - g t)
    rw [sub_sub_cancel] at this
    refine this.trans ?_
    rw [add_comm]
    exact add_le_add (hgb t ht) le_rfl
  have hgi := (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).2 hgi'
  have hcont : ContinuousOn (fun s => G (γ s)) (Icc 0 1) := by
    intro t ht
    rcases ht.1.eq_or_lt with h0 | h0
    · subst h0
      have h1 := hGc i
      rw [← hγ.left] at h1
      exact (ContinuousAt.comp h1 hγ.continuous.continuousAt).continuousWithinAt
    rcases ht.2.eq_or_lt with h2 | h2
    · subst h2
      have h1 := hGc j
      rw [← hγ.right] at h1
      exact (ContinuousAt.comp h1 hγ.continuous.continuousAt).continuousWithinAt
    · exact (hg t ⟨h0, h2⟩).continuousAt.continuousWithinAt
  have h0 : ∫ t in (0 : ℝ)..1, g t = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hcont hg hgi, hγ.left,
      hγ.right, hG0, hG0, sub_zero]
  have h1 : ∫ t in (0 : ℝ)..1, formVel α ϑ γ t = ∫ t in Ioo (0 : ℝ) 1, (formVel α ϑ γ t - g t) := by
    rw [integral_sub hiϑ' hgi', ← integral_Ioc_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le zero_le_one, ← intervalIntegral.integral_of_le zero_le_one,
      h0, sub_zero]
  have h2 : ∫ t in Ioo (0 : ℝ) 1, ‖formVel α α.ω γ t‖ ≤ L := by
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ => norm_nonneg _)
      hiω.norm.aestronglyMeasurable]
    refine ENNReal.toReal_le_of_le_ofReal hL (le_trans (le_of_eq ?_) hlen')
    exact lintegral_congr fun t => ofReal_norm _
  rw [h1]
  calc _ ≤ ∫ t in Ioo (0 : ℝ) 1, B * ‖formVel α α.ω γ t‖ :=
        norm_integral_le_of_norm_le (hiω.norm.const_mul B)
          ((ae_restrict_mem measurableSet_Ioo).mono hgb)
    _ = B * ∫ t in Ioo (0 : ℝ) 1, ‖formVel α α.ω γ t‖ := integral_const_mul _ _
    _ ≤ B * L := by gcongr

section Stratum

open Moduli Thm18
open scoped Matrix

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)}

/-- **The bound `harm_le` of `Sat11Top.HarmPeriods`** (tex 1673–1685), from
* `hspec`: the relative class `harm p a` has the periods of the real part of a holomorphic form
  (the second half of `HarmPeriods.harm_spec`), whose energy is the square of the Hodge norm of `a`
  (the Hodge norm of a class is the `L²` norm of its harmonic representative, tex 799–807, 1673);
* `hN`: the natural charts of the flat structure at the scale `r_Z` (`Sat13.natCharts_of_rsys`). -/
theorem harm_le_of_charts (𝔐 : SurfaceModel g κ A) (G : Cover (g := g) (κ := κ) μ) {H : Type*}
    (ev : G.Mt → (ℝ → 𝔐.S₀) → H → ℝ) (harm : G.Mt → (Fin G.V.N → ℝ) → H)
    (hspec : ∀ p a, ∃ ϑ : @OneForm 𝔐.S₀ _ (𝔐.α (G.pr p)).complexCharts,
      (∀ x, @OneForm.HolomorphicAt 𝔐.S₀ _ (𝔐.α (G.pr p)).complexCharts ϑ x) ∧
      EnergyLe (𝔐.α (G.pr p)) ϑ (√(a ⬝ᵥ (G.hodgeG p *ᵥ a))) ∧
      ∀ i j γ, IsRelPath 𝔐.p₀ κ i j γ →
        ev p γ (harm p a) = (formPeriod (𝔐.α (G.pr p)) ϑ γ).re)
    (hN : ∀ x ∈ μ.support, 0 < rsys 𝔐 x → Nonempty (NatCharts (𝔐.α x) (rsys 𝔐 x))) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p a i j γ, IsRelPath 𝔐.p₀ κ i j γ → ∀ L : ℝ, 0 ≤ L →
      pathLen (𝔐.α (G.pr p)) γ ≤ ENNReal.ofReal L →
        |ev p γ (harm p a)| * rsys 𝔐 (G.pr p) ≤ C * L * √(a ⬝ᵥ (G.hodgeG p *ᵥ a)) := by
  refine ⟨harmConst κ, harmConst_nonneg κ, fun p a i j γ hγ L hL hlen => ?_⟩
  have hC := harmConst_nonneg κ
  rcases (HarmPeriods.rsys_nonneg 𝔐 (G.pr p)).eq_or_lt with h0 | hr
  · rw [← h0, mul_zero]; positivity
  obtain ⟨N⟩ := hN (G.pr p) (G.pr_mem p) hr
  obtain ⟨ϑ, h1, h2, h3⟩ := hspec p a
  have h4 := norm_formPeriod_le N hr (Real.sqrt_nonneg _) h1 h2 hγ hL hlen
  rw [h3 i j γ hγ]
  calc _ ≤ harmConst κ * √(a ⬝ᵥ (G.hodgeG p *ᵥ a)) / rsys 𝔐 (G.pr p) * L * rsys 𝔐 (G.pr p) := by
        gcongr
        exact (Complex.abs_re_le_norm _).trans h4
    _ = _ := by field_simp

end Stratum

end Sat12Com
end RationalBilliards
