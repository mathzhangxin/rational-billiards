/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec14_Billiards.CountingStatements
import RationalBilliards.Strata.DiskPacking
import RationalBilliards.Strata.RelativePaths
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# The flat distance of a translation surface, and the diameter bound of Lemma 5.2

Paper, proof of Lemma 5.2 (tex 1661–1671).

* `flatDist α y y'`: the infimum of the flat lengths `∫ |ω(γ')|` of the `C¹` paths from `y` to `y'`
  (`Sat11Top.pathLen`).  Proved: `flatDist_self`, `flatDist_comm`, `flatDist_triangle` (smooth
  concatenation), `isOpen_flatBall` (short paths in a chart, through a `C¹` primitive of `ω`),
  `flatDist_ne_top`.
* `flatDist_le_of_disks`: two zeros have distance at most `6 r (1/(c r²) + m)` if every point at
  distance `≥ 2 r` from the zeros is the centre of a set of area `≥ c r²` in its flat ball of radius
  `r` (`Sat12Com.dist_le_of_disks`).
* `chain_le`: a `C¹` path between two zeros is a chain of relative paths (no zero in the interior).
* `joins_of_disks`: two zeros are joined by a `C¹` path of length `O(r_Z^{-1})`, from this statement
  on **embedded flat disks** alone ("embedded flat disks of radius `r_Z` at distance at least
  `2 r_Z` from them", tex 1663–1664).
-/

open MeasureTheory Set Filter Topology Dynamics
open scoped ENNReal Manifold ContDiff MatrixGroups

namespace RationalBilliards
namespace Sat12Com

open Sat11Top

variable {S₀ : Type} [TopologicalSpace S₀] [T2Space S₀] [CompactSpace S₀] [ConnectedSpace S₀]
  [bc : ChartedSpace ℂ S₀] [IsManifold 𝓘(ℝ, ℂ) ((⊤ : ℕ∞) : WithTop ℕ∞) S₀] {m : ℕ}
  {p₀ : Fin m → S₀} {κ : Fin m → ℕ}

/-! ## 1. The velocity through a primitive -/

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

/-- **reparametrization** -/
theorem pathVelocity_comp (α : TranslationStructure S₀ p₀ κ) {γ : ℝ → S₀}
    (hγ : ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) 1 γ) {σ : ℝ → ℝ} {t s' : ℝ} (hσ : HasDerivAt σ s' t) :
    pathVelocity α (γ ∘ σ) t = s' • pathVelocity α γ (σ t) := by
  obtain ⟨f, hf⟩ := Sat10Top.exists_local_prim α (γ (σ t))
  have h1 := hasDerivAt_prim (t := σ t) hf.self_of_nhds (hγ.mdifferentiable one_ne_zero _)
  have h2 := h1.scomp t hσ
  have h3 : MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ, ℂ) (γ ∘ σ) t :=
    (hγ.mdifferentiable one_ne_zero _).comp t hσ.differentiableAt.mdifferentiableAt
  exact (hasDerivAt_prim (γ := γ ∘ σ) hf.self_of_nhds h3).unique h2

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

/-- the flat length does not grow under a monotone reparametrization of `[0, 1]` into itself -/
theorem pathLen_comp_le (α : TranslationStructure S₀ p₀ κ) {γ : ℝ → S₀}
    (hγ : ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) 1 γ) {σ : ℝ → ℝ} (hσ : Differentiable ℝ σ)
    (hm : MonotoneOn σ (Icc 0 1) ∨ AntitoneOn σ (Icc 0 1)) (hI : MapsTo σ (Icc 0 1) (Icc 0 1)) :
    pathLen α (γ ∘ σ) ≤ pathLen α γ := by
  have e : ∀ t, ‖pathVelocity α (γ ∘ σ) t‖ₑ = ‖deriv σ t‖ₑ * ‖pathVelocity α γ (σ t)‖ₑ :=
    fun t => by rw [pathVelocity_comp α hγ (hσ t).hasDerivAt, eNorm_smul]
  have hd : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt σ (deriv σ t) (Icc 0 1) t :=
    fun t _ => (hσ t).hasDerivAt.hasDerivWithinAt
  unfold pathLen
  simp_rw [e]
  rcases hm with hm | hm
  · have h1 := lintegral_image_eq_lintegral_deriv_mul_of_monotoneOn measurableSet_Icc hd hm
      fun s => ‖pathVelocity α γ s‖ₑ
    calc _ = ∫⁻ t in Icc (0 : ℝ) 1, ENNReal.ofReal (deriv σ t) * ‖pathVelocity α γ (σ t)‖ₑ := by
          rw [← restrict_Ioo_eq_restrict_Icc]
          refine setLIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
          have h2 : 0 ≤ deriv σ t := by
            have := hm.derivWithin_nonneg (x := t)
            rwa [derivWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2)] at this
          rw [Real.eNorm_of_nonneg h2]
      _ = ∫⁻ s in σ '' Icc 0 1, ‖pathVelocity α γ s‖ₑ := h1.symm
      _ ≤ _ := lintegral_mono_set hI.image_subset
  · have h1 := lintegral_image_eq_lintegral_deriv_mul_of_antitoneOn measurableSet_Icc hd hm
      fun s => ‖pathVelocity α γ s‖ₑ
    calc _ = ∫⁻ t in Icc (0 : ℝ) 1, ENNReal.ofReal (-deriv σ t) * ‖pathVelocity α γ (σ t)‖ₑ := by
          rw [← restrict_Ioo_eq_restrict_Icc]
          refine setLIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
          have h2 : deriv σ t ≤ 0 := by
            have := hm.derivWithin_nonpos (x := t)
            rwa [derivWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2)] at this
          rw [← Real.eNorm_of_nonneg (neg_nonneg.2 h2), eNorm_neg]
      _ = ∫⁻ s in σ '' Icc 0 1, ‖pathVelocity α γ s‖ₑ := h1.symm
      _ ≤ _ := lintegral_mono_set hI.image_subset

/-! ## 2. The flat distance -/

/-- (D) a `C¹` path from `y` to `y'` -/
structure IsC1Path (y y' : S₀) (γ : ℝ → S₀) : Prop where
  smooth : ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) 1 γ
  left : γ 0 = y
  right : γ 1 = y'

/-- (D) **the flat distance** of the surface: the infimum of the flat lengths of `C¹` paths -/
noncomputable def flatDist (α : TranslationStructure S₀ p₀ κ) (y y' : S₀) : ℝ≥0∞ :=
  ⨅ (γ : ℝ → S₀) (_ : IsC1Path y y' γ), pathLen α γ

variable (α : TranslationStructure S₀ p₀ κ)

lemma flatDist_le {y y' : S₀} {γ : ℝ → S₀} (h : IsC1Path y y' γ) :
    flatDist α y y' ≤ pathLen α γ := iInf₂_le γ h

lemma exists_path_of_lt {y y' : S₀} {s : ℝ≥0∞} (h : flatDist α y y' < s) :
    ∃ γ, IsC1Path y y' γ ∧ pathLen α γ < s := by
  obtain ⟨γ, hγ⟩ := iInf_lt_iff.1 h
  obtain ⟨h1, h2⟩ := iInf_lt_iff.1 hγ
  exact ⟨γ, h1, h2⟩

lemma flatDist_self (y : S₀) : flatDist α y y = 0 := by
  refine le_antisymm ((flatDist_le α (γ := fun _ => y) ⟨contMDiff_const, rfl, rfl⟩).trans ?_) bot_le
  have h : ∀ t, pathVelocity α (fun _ => y) t = 0 := fun t => by
    have h1 := pathVelocity_comp α (γ := fun _ => y) contMDiff_const (hasDerivAt_const t (0 : ℝ))
    rw [zero_smul] at h1
    exact h1
  simp [pathLen, h]

lemma flatDist_symm_le (y y' : S₀) : flatDist α y' y ≤ flatDist α y y' := by
  refine le_iInf₂ fun γ hγ => ?_
  have hd : Differentiable ℝ fun t : ℝ => 1 - t := by fun_prop
  have hs : ContDiff ℝ 1 fun t : ℝ => 1 - t := by fun_prop
  refine (flatDist_le α (γ := γ ∘ fun t => 1 - t) ⟨hγ.smooth.comp hs.contMDiff, ?_, ?_⟩).trans
    (pathLen_comp_le α hγ.smooth hd (Or.inr fun a _ b _ h => by dsimp only; linarith)
      fun t ht => ⟨by linarith [ht.2], by linarith [ht.1]⟩)
  · simp [hγ.right]
  · simp [hγ.left]

lemma flatDist_comm (y y' : S₀) : flatDist α y y' = flatDist α y' y :=
  le_antisymm (flatDist_symm_le α y' y) (flatDist_symm_le α y y')

/-- **smooth concatenation** -/
theorem exists_concat {y y' y'' : S₀} {γ₁ γ₂ : ℝ → S₀} (h₁ : IsC1Path y y' γ₁)
    (h₂ : IsC1Path y' y'' γ₂) :
    ∃ γ, IsC1Path y y'' γ ∧ pathLen α γ ≤ pathLen α γ₁ + pathLen α γ₂ := by
  classical
  let σ₁ : ℝ → ℝ := fun t => Real.smoothTransition (4 * t)
  let σ₂ : ℝ → ℝ := fun t => Real.smoothTransition (4 * t - 2)
  have hc₁ : ContDiff ℝ 1 σ₁ := Real.smoothTransition.contDiff.comp (by fun_prop)
  have hc₂ : ContDiff ℝ 1 σ₂ := Real.smoothTransition.contDiff.comp (by fun_prop)
  have hm₁ : Monotone σ₁ := Real.smoothTransition.monotone.comp fun a b h => by linarith
  have hm₂ : Monotone σ₂ := Real.smoothTransition.monotone.comp fun a b h => by linarith
  have hI : ∀ x, Real.smoothTransition x ∈ Icc (0 : ℝ) 1 := fun x =>
    ⟨Real.smoothTransition.nonneg x, Real.smoothTransition.le_one x⟩
  have s1 : ∀ t : ℝ, 1 / 4 ≤ t → γ₁ (σ₁ t) = y' := fun t ht => by
    show γ₁ (Real.smoothTransition (4 * t)) = y'
    rw [Real.smoothTransition.one_of_one_le (by linarith), h₁.right]
  have s2 : ∀ t : ℝ, t ≤ 1 / 2 → γ₂ (σ₂ t) = y' := fun t ht => by
    show γ₂ (Real.smoothTransition (4 * t - 2)) = y'
    rw [Real.smoothTransition.zero_of_nonpos (by linarith), h₂.left]
  let γ : ℝ → S₀ := fun t => if t ≤ 3 / 8 then γ₁ (σ₁ t) else γ₂ (σ₂ t)
  have e1 : ∀ t < 3 / 8, γ =ᶠ[𝓝 t] γ₁ ∘ σ₁ := fun t ht => by
    filter_upwards [Iio_mem_nhds ht] with s hs
    simp only [γ, le_of_lt (show s < 3 / 8 from hs), ↓reduceIte, Function.comp_apply]
  have e2 : ∀ t > 1 / 4, γ =ᶠ[𝓝 t] γ₂ ∘ σ₂ := fun t ht => by
    filter_upwards [Ioi_mem_nhds ht] with s hs
    have hs' : 1 / 4 < s := hs
    by_cases h : s ≤ 3 / 8
    · simp only [γ, h, ↓reduceIte, Function.comp_apply]
      rw [s1 s hs'.le, s2 s (by linarith)]
    · simp only [γ, h, ↓reduceIte, Function.comp_apply]
  have hs₁ : ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) 1 (γ₁ ∘ σ₁) := h₁.smooth.comp hc₁.contMDiff
  have hs₂ : ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) 1 (γ₂ ∘ σ₂) := h₂.smooth.comp hc₂.contMDiff
  refine ⟨γ, ⟨fun t => ?_, ?_, ?_⟩, ?_⟩
  · by_cases ht : t < 3 / 8
    · exact (hs₁ t).congr_of_eventuallyEq (e1 t ht)
    · exact (hs₂ t).congr_of_eventuallyEq (e2 t (by linarith [not_lt.1 ht]))
  · have : (0 : ℝ) ≤ 3 / 8 := by norm_num
    simp only [γ, this, ↓reduceIte, σ₁, mul_zero, Real.smoothTransition.zero, h₁.left]
  · have : ¬ (1 : ℝ) ≤ 3 / 8 := by norm_num
    simp only [γ, this, ↓reduceIte, σ₂]
    rw [Real.smoothTransition.one_of_one_le (by norm_num), h₂.right]
  · calc pathLen α γ = (∫⁻ t in Icc (0 : ℝ) 1 ∩ Iio (3 / 8), ‖pathVelocity α γ t‖ₑ) +
            ∫⁻ t in Icc (0 : ℝ) 1 \ Iio (3 / 8), ‖pathVelocity α γ t‖ₑ :=
          (lintegral_inter_add_sdiff _ _ measurableSet_Iio).symm
      _ = (∫⁻ t in Icc (0 : ℝ) 1 ∩ Iio (3 / 8), ‖pathVelocity α (γ₁ ∘ σ₁) t‖ₑ) +
            ∫⁻ t in Icc (0 : ℝ) 1 \ Iio (3 / 8), ‖pathVelocity α (γ₂ ∘ σ₂) t‖ₑ := by
          congr 1
          · refine setLIntegral_congr_fun (measurableSet_Icc.inter measurableSet_Iio)
              fun t ht => ?_
            rw [pathVelocity_congr α (e1 t ht.2)]
          · refine setLIntegral_congr_fun (measurableSet_Icc.diff measurableSet_Iio)
              fun t ht => ?_
            have h8 : ¬ t < 3 / 8 := ht.2
            rw [pathVelocity_congr α (e2 t (by linarith [not_lt.1 h8]))]
      _ ≤ pathLen α (γ₁ ∘ σ₁) + pathLen α (γ₂ ∘ σ₂) :=
          add_le_add (lintegral_mono_set inter_subset_left) (lintegral_mono_set sdiff_subset)
      _ ≤ _ := add_le_add
          (pathLen_comp_le α h₁.smooth (hc₁.differentiable one_ne_zero) (Or.inl (hm₁.monotoneOn _))
            fun t _ => hI _)
          (pathLen_comp_le α h₂.smooth (hc₂.differentiable one_ne_zero) (Or.inl (hm₂.monotoneOn _))
            fun t _ => hI _)

lemma flatDist_triangle (y y' y'' : S₀) :
    flatDist α y y'' ≤ flatDist α y y' + flatDist α y' y'' := by
  refine ENNReal.le_of_forall_pos_le_add fun ε hε hfin => ?_
  have hε2 : ((ε : ℝ≥0∞) / 2) ≠ 0 := by simpa using hε.ne'
  have h1 := ENNReal.lt_add_right (ENNReal.add_ne_top.1 hfin.ne).1 hε2
  have h2 := ENNReal.lt_add_right (ENNReal.add_ne_top.1 hfin.ne).2 hε2
  obtain ⟨γ₁, hγ₁, hl₁⟩ := exists_path_of_lt α h1
  obtain ⟨γ₂, hγ₂, hl₂⟩ := exists_path_of_lt α h2
  obtain ⟨γ, hγ, hl⟩ := exists_concat α hγ₁ hγ₂
  calc flatDist α y y'' ≤ pathLen α γ := flatDist_le α hγ
    _ ≤ _ := hl.trans (add_le_add hl₁.le hl₂.le)
    _ = _ := by rw [add_add_add_comm, ENNReal.add_halves]

/-! ## 3. Flat balls are neighbourhoods -/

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

/-- **points near `y` are at small flat distance** -/
theorem flatBall_mem_nhds (y : S₀) {δ : ℝ≥0∞} (hδ : δ ≠ 0) :
    {y' | flatDist α y y' < δ} ∈ 𝓝 y := by
  obtain ⟨f, hf, hfp⟩ := exists_c1_prim α y
  set c := chartAt ℂ y with hc
  have hy : y ∈ c.source := mem_chart_source ℂ y
  have hz₀ : c y ∈ c.target := c.map_source hy
  have hcs : Tendsto c.symm (𝓝 (c y)) (𝓝 y) := by
    have := c.continuousAt_symm hz₀
    rwa [ContinuousAt, c.left_inv hy] at this
  have hM : IsManifold 𝓘(ℝ, ℂ) 1 S₀ := IsManifold.of_le (n := ((⊤ : ℕ∞) : WithTop ℕ∞)) (by simp)
  have hsm : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 c.symm c.target := contMDiffOn_chart_symm
  have hg : ContDiffAt ℝ 1 (f ∘ c.symm) (c y) := by
    refine contMDiffAt_iff_contDiffAt.1 ?_
    refine ContMDiffAt.comp (c y) ?_ (hsm.contMDiffAt (c.open_target.mem_nhds hz₀))
    rwa [c.left_inv hy]
  -- a bound of the derivative near `c y`
  set K := ‖fderiv ℝ (f ∘ c.symm) (c y)‖ + 1 with hK
  have hK0 : 0 < K := by positivity
  have h1 : ∀ᶠ z in 𝓝 (c y), ‖fderiv ℝ (f ∘ c.symm) z‖ < K :=
    ((hg.continuousAt_fderiv one_ne_zero).norm).eventually_lt_const (by linarith)
  have h2 : ∀ᶠ z in 𝓝 (c y), DifferentiableAt ℝ (f ∘ c.symm) z :=
    (hg.eventually (by simp)).mono fun z hz => hz.differentiableAt one_ne_zero
  obtain ⟨ρ, hρ, hball⟩ := Metric.mem_nhds_iff.1
    ((h1.and h2).and ((hcs.eventually hfp).and (c.open_target.mem_nhds hz₀)))
  -- the cut-off function
  have hσc : ContDiff ℝ 1 Real.smoothTransition := Real.smoothTransition.contDiff
  obtain ⟨M, hMb⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    (hσc.continuous_deriv le_rfl).continuousOn
  have hlim : Tendsto (fun y' => ENNReal.ofReal (K * (M * ‖c y' - c y‖))) (𝓝 y) (𝓝 0) := by
    have h3 : Tendsto (fun y' => K * (M * ‖c y' - c y‖)) (𝓝 y) (𝓝 0) := by
      have h4 : Tendsto (fun y' => ‖c y' - c y‖) (𝓝 y) (𝓝 0) :=
        tendsto_iff_norm_sub_tendsto_zero.1 (c.continuousAt hy)
      simpa using (h4.const_mul M).const_mul K
    simpa using ENNReal.tendsto_ofReal h3
  filter_upwards [hlim.eventually_lt_const (pos_iff_ne_zero.2 hδ), c.open_source.mem_nhds hy,
    (c.continuousAt hy) (Metric.ball_mem_nhds _ hρ)] with y' h5 h6 h7
  refine lt_of_le_of_lt ?_ h5
  let ζ : ℝ → ℂ := fun t => c y + Real.smoothTransition t • (c y' - c y)
  have hζc : ContDiff ℝ 1 ζ := contDiff_const.add (hσc.smul contDiff_const)
  have hζb : ∀ t, ζ t ∈ Metric.ball (c y) ρ := fun t => by
    rw [Metric.mem_ball, dist_eq_norm, show ζ t - c y = Real.smoothTransition t • (c y' - c y) from
      add_sub_cancel_left _ _, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (Real.smoothTransition.nonneg t)]
    refine lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _)
      (Real.smoothTransition.le_one t)) ?_
    rw [← dist_eq_norm]; exact h7
  have hγ : IsC1Path y y' (c.symm ∘ ζ) := by
    refine ⟨fun t => ?_, ?_, ?_⟩
    · exact (hsm.contMDiffAt (c.open_target.mem_nhds (hball (hζb t)).2.2)).comp t
        hζc.contMDiff.contMDiffAt
    · simp [ζ, c.left_inv hy]
    · simp [ζ, c.left_inv h6]
  refine (flatDist_le α hγ).trans ?_
  have hv : ∀ t ∈ Icc (0 : ℝ) 1, ‖pathVelocity α (c.symm ∘ ζ) t‖ₑ ≤
      ENNReal.ofReal (K * (M * ‖c y' - c y‖)) := fun t ht => by
    have e1 := hasDerivAt_prim (hball (hζb t)).2.1 (hγ.smooth.mdifferentiable one_ne_zero t)
    have e2 : HasDerivAt ζ (deriv Real.smoothTransition t • (c y' - c y)) t :=
      (((hσc.differentiable one_ne_zero t).hasDerivAt).smul_const _).const_add _
    have e3 := (hball (hζb t)).1.2.hasFDerivAt.comp_hasDerivAt t e2
    rw [e1.unique e3, ← ofReal_norm]
    refine ENNReal.ofReal_le_ofReal ((ContinuousLinearMap.le_opNorm _ _).trans ?_)
    refine mul_le_mul (hball (hζb t)).1.1.le ?_ (norm_nonneg _) hK0.le
    rw [norm_smul]
    gcongr
    exact hMb t ht
  calc pathLen α (c.symm ∘ ζ) ≤ ∫⁻ _t in Icc (0 : ℝ) 1, ENNReal.ofReal (K * (M * ‖c y' - c y‖)) :=
        setLIntegral_mono' measurableSet_Icc hv
    _ = _ := by simp

theorem isOpen_flatBall (y : S₀) (s : ℝ≥0∞) : IsOpen {y' | flatDist α y y' < s} := by
  refine isOpen_iff_mem_nhds.2 fun y' hy' => ?_
  have hy : flatDist α y y' < s := hy'
  filter_upwards [flatBall_mem_nhds α y' (tsub_pos_of_lt hy).ne'] with y'' h
  exact (flatDist_triangle α y y' y'').trans_lt
    ((ENNReal.add_lt_add_left (hy.trans_le le_top).ne h).trans_le
      (add_tsub_cancel_of_le hy.le).le)

/-- any two points of the surface are joined by a `C¹` path of finite length -/
theorem flatDist_ne_top (y y' : S₀) : flatDist α y y' ≠ ⊤ := by
  have h1 : IsClopen {y' | flatDist α y y' < ⊤} := by
    refine ⟨isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 fun w hw => ?_), isOpen_flatBall α y ⊤⟩
    filter_upwards [flatBall_mem_nhds α w (one_ne_zero)] with w' h h'
    refine hw ?_
    have h2 : flatDist α y w' < ⊤ := h'
    refine (flatDist_triangle α y w' w).trans_lt (ENNReal.add_lt_top.2 ⟨h2, ?_⟩)
    rw [flatDist_comm]
    exact (show flatDist α w w' < 1 from h).trans ENNReal.one_lt_top
  have h2 := h1.eq_univ
    ⟨y, by show flatDist α y y < ⊤; rw [flatDist_self]; exact ENNReal.zero_lt_top⟩
  have h3 : y' ∈ {y' | flatDist α y y' < ⊤} := h2 ▸ mem_univ y'
  exact h3.ne

/-! ## 4. The diameter bound -/

/-- **the zeros are at distance `O(r⁻¹)`** (tex 1668–1671), from the embedded flat disks -/
theorem flatDist_le_of_disks [MeasurableSpace S₀] (vol : Measure S₀) (hv : vol univ ≤ 1)
    {r a : ℝ≥0∞} (hr : r ≠ 0) (hrt : r ≠ ⊤) (ha : a ≠ 0) (hat : a ≠ ⊤)
    (hD : ∀ y, (∀ i, 2 * r ≤ flatDist α (p₀ i) y) → ∃ D : Set S₀, MeasurableSet D ∧
      D ⊆ {y' | flatDist α y y' < r} ∧ a ≤ vol D) (i j : Fin m) :
    flatDist α (p₀ i) (p₀ j) ≤ (a⁻¹ + m) * (6 * r) :=
  dist_le_of_disks vol hv p₀ (flatDist α) (flatDist_self α) (flatDist_comm α)
    (flatDist_triangle α) (isOpen_flatBall α) hr hrt ha hat hD i j

/-! ## 5. A path between two zeros is a chain of relative paths -/

/-- the flat length of the part of a path between the times `a` and `b` -/
lemma pathLen_part {γ : ℝ → S₀} (hγ : ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) 1 γ) {a b : ℝ} (hab : a ≤ b) :
    ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) 1 (γ ∘ fun t => a + (b - a) * t) ∧
      pathLen α (γ ∘ fun t => a + (b - a) * t) ≤ ∫⁻ t in Icc a b, ‖pathVelocity α γ t‖ₑ := by
  have hd : ∀ t, HasDerivAt (fun t : ℝ => a + (b - a) * t) (b - a) t := fun t =>
    (((hasDerivAt_id t).const_mul (b - a)).const_add a).congr_deriv (by simp)
  have hs : ContDiff ℝ 1 fun t : ℝ => a + (b - a) * t := by fun_prop
  refine ⟨hγ.comp hs.contMDiff, ?_⟩
  have e : ∀ t, ‖pathVelocity α (γ ∘ fun t => a + (b - a) * t) t‖ₑ =
      ENNReal.ofReal (b - a) * ‖pathVelocity α γ (a + (b - a) * t)‖ₑ := fun t => by
    rw [pathVelocity_comp α hγ (hd t), eNorm_smul, Real.eNorm_of_nonneg (sub_nonneg.2 hab)]
  have h1 := lintegral_image_eq_lintegral_deriv_mul_of_monotoneOn (measurableSet_Icc (a := (0 : ℝ))
    (b := 1)) (fun t _ => (hd t).hasDerivWithinAt) (fun x _ y _ h => by
      have := mul_le_mul_of_nonneg_left h (sub_nonneg.2 hab); dsimp only; linarith)
    fun s => ‖pathVelocity α γ s‖ₑ
  unfold pathLen
  simp_rw [e]
  rw [← h1]
  refine lintegral_mono_set ?_
  rintro _ ⟨t, ht, rfl⟩
  have h2 := sub_nonneg.2 hab
  exact ⟨by have := mul_nonneg h2 ht.1; dsimp only; linarith,
    by have := mul_le_of_le_one_right h2 ht.2; dsimp only; linarith⟩

/-- **a bound along relative paths, linear in the length, holds along every `C¹` path between
zeros**, which may pass through other zeros: cut the path at the last visit of its first zero and at
the next visit of another one -/
theorem chain_le (hp : Function.Injective p₀) {f : Fin m → ℝ} {K : ℝ} (hK : 0 ≤ K)
    (h : ∀ i j γ, IsRelPath p₀ κ i j γ → ∀ L : ℝ, 0 ≤ L → pathLen α γ ≤ ENNReal.ofReal L →
      |f j - f i| ≤ K * L)
    {i j : Fin m} {γ : ℝ → S₀} (hγ : IsC1Path (p₀ i) (p₀ j) γ) {L : ℝ} (hL : 0 ≤ L)
    (hlen : pathLen α γ ≤ ENNReal.ofReal L) : |f j - f i| ≤ K * L := by
  classical
  have hc : Continuous γ := hγ.smooth.continuous
  let ℓ : ℝ → ℝ → ℝ≥0∞ := fun a b => ∫⁻ t in Icc a b, ‖pathVelocity α γ t‖ₑ
  have key : ∀ n : ℕ, ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ 1 → ∀ i j, γ a = p₀ i → γ b = p₀ j →
      (Finset.univ.filter fun k => ∃ u ∈ Icc a b, γ u = p₀ k).card ≤ n →
        |f j - f i| ≤ K * (ℓ a b).toReal := by
    intro n
    induction n with
    | zero =>
      intro a b _ hab _ i j hi _ hn
      have h1 := Finset.card_eq_zero.1 (Nat.le_zero.1 hn)
      have h2 : i ∈ Finset.univ.filter fun k => ∃ u ∈ Icc a b, γ u = p₀ k :=
        Finset.mem_filter.2 ⟨Finset.mem_univ _, a, ⟨le_rfl, hab⟩, hi⟩
      rw [h1] at h2
      exact absurd h2 (Finset.notMem_empty _)
    | succ n ih =>
      intro a b ha hab hb i j hi hj hn
      by_cases hij : i = j
      · subst hij; rw [sub_self, abs_zero]; positivity
      -- the last visit of the zero `i`
      obtain ⟨s, ⟨hs, hsi⟩, hsg⟩ := (isCompact_Icc.inter_right
        (isClosed_singleton.preimage hc : IsClosed (γ ⁻¹' {p₀ i}))).exists_isGreatest
        ⟨a, ⟨le_rfl, hab⟩, hi⟩
      have hsi' : γ s = p₀ i := hsi
      -- the next visit of another zero
      obtain ⟨t, ⟨ht, htz⟩, htl⟩ := (isCompact_Icc.inter_right
        (((finite_range p₀).subset sdiff_subset).isClosed.preimage hc :
          IsClosed (γ ⁻¹' (range p₀ \ {p₀ i})))).exists_isLeast
        ⟨b, ⟨hs.2, le_rfl⟩, by
          show γ b ∈ range p₀ \ {p₀ i}
          rw [hj]; exact ⟨⟨j, rfl⟩, fun h1 => hij (hp h1).symm⟩⟩
      obtain ⟨⟨k, hk⟩, hne⟩ := htz
      have hst : s < t := ht.1.lt_of_ne fun h1 => hne (by rw [← h1]; exact hsi)
      have hav : ∀ u ∈ Ioo s t, γ u ∉ range p₀ := by
        rintro u hu ⟨l, hl⟩
        by_cases hli : γ u = p₀ i
        · exact absurd (hsg ⟨⟨hs.1.trans hu.1.le, hu.2.le.trans ht.2⟩, hli⟩) (not_le.2 hu.1)
        · exact absurd (htl ⟨⟨hu.1.le, hu.2.le.trans ht.2⟩, ⟨l, hl⟩, hli⟩) (not_le.2 hu.2)
      have hsub : ∀ a' b', a ≤ a' → b' ≤ b → ℓ a' b' ≤ ℓ a b := fun a' b' h1 h2 =>
        lintegral_mono_set (Icc_subset_Icc h1 h2)
      have hfin : ℓ a b ≠ ⊤ := ((lintegral_mono_set (Icc_subset_Icc ha hb)).trans_lt
        (hlen.trans_lt ENNReal.ofReal_lt_top)).ne
      -- the first piece
      obtain ⟨p1, p2⟩ := pathLen_part α hγ.smooth hst.le
      have hrel : IsRelPath p₀ κ i k (γ ∘ fun u => s + (t - s) * u) := by
        refine .arc p1 ?_ ?_ fun u hu => hav _ ?_
        · simp [hsi']
        · simp [hk]
        · have h1 := sub_pos.2 hst
          have h2 := mul_pos h1 hu.1
          have h3 := mul_lt_of_lt_one_right h1 hu.2
          constructor <;> linarith
      have f1 := h i k _ hrel (ℓ s t).toReal ENNReal.toReal_nonneg (by
        rw [ENNReal.ofReal_toReal (ne_top_of_le_ne_top hfin (hsub s t hs.1 ht.2))]; exact p2)
      -- the rest
      have f2 := ih t b (ha.trans (hs.1.trans hst.le)) ht.2 hb k j hk.symm hj (by
        refine Nat.le_of_lt_succ (lt_of_lt_of_le (Finset.card_lt_card ?_) hn)
        refine Finset.ssubset_iff_subset_ne.2 ⟨fun l hl => ?_, fun he => ?_⟩
        · obtain ⟨-, u, hu, hul⟩ := Finset.mem_filter.1 hl
          exact Finset.mem_filter.2 ⟨Finset.mem_univ _, u,
            ⟨(hs.1.trans hst.le).trans hu.1, hu.2⟩, hul⟩
        · have h1 : i ∈ Finset.univ.filter fun k => ∃ u ∈ Icc a b, γ u = p₀ k :=
            Finset.mem_filter.2 ⟨Finset.mem_univ _, a, ⟨le_rfl, hab⟩, hi⟩
          rw [← he] at h1
          obtain ⟨-, u, hu, hul⟩ := Finset.mem_filter.1 h1
          exact absurd (hsg ⟨⟨(hs.1.trans hst.le).trans hu.1, hu.2⟩, hul⟩)
            (not_le.2 (hst.trans_le hu.1)))
      have hadd : ℓ s t + ℓ t b ≤ ℓ a b := by
        have h1 : ℓ s t = ∫⁻ u in Ico s t, ‖pathVelocity α γ u‖ₑ := by
          simp only [ℓ]; rw [restrict_Ico_eq_restrict_Icc]
        rw [h1]
        simp only [ℓ]
        rw [← lintegral_union measurableSet_Icc (Set.disjoint_left.2
          fun u (h1 : u ∈ Ico s t) (h2 : u ∈ Icc t b) => absurd h2.1 (not_le.2 h1.2))]
        refine lintegral_mono_set (union_subset (fun u hu => ?_) fun u hu => ?_)
        · exact ⟨hs.1.trans hu.1, hu.2.le.trans ht.2⟩
        · exact ⟨(hs.1.trans hst.le).trans hu.1, hu.2⟩
      have hadd' : (ℓ s t).toReal + (ℓ t b).toReal ≤ (ℓ a b).toReal := by
        rw [← ENNReal.toReal_add (ne_top_of_le_ne_top hfin (hsub s t hs.1 ht.2))
          (ne_top_of_le_ne_top hfin (hsub t b (hs.1.trans hst.le) le_rfl))]
        exact ENNReal.toReal_mono hfin hadd
      calc |f j - f i| = |(f j - f k) + (f k - f i)| := by congr 1; ring
        _ ≤ |f j - f k| + |f k - f i| := abs_add_le _ _
        _ ≤ K * (ℓ t b).toReal + K * (ℓ s t).toReal := add_le_add f2 f1
        _ = K * ((ℓ s t).toReal + (ℓ t b).toReal) := by ring
        _ ≤ _ := by gcongr
  refine (key _ 0 1 le_rfl zero_le_one le_rfl i j hγ.left hγ.right le_rfl).trans ?_
  gcongr
  exact ENNReal.toReal_le_of_le_ofReal hL hlen

section Stratum

open Moduli Thm18

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A]

/-- (G) **embedded flat disks** on the surface of `x` (tex 1661–1666): "embedded flat disks of
radius `r_Z` at distance at least `2 r_Z` from" the zeros: every point `y` at flat distance `≥ 2
r_x` from the zeros is the centre of a set of points at distance `< r_x` of area at least `c r_x²`,
for a measure of total mass at most one (the flat area; the surface has area one).  For the paper's
surface `c = π`, the disk being the image of the Euclidean disk under the flat chart.  It is
asked with `c` before `x`; nothing on geodesics, paths between zeros or the diameter is in it -/
def FlatDisks (𝔐 : SurfaceModel g κ A) (c : ℝ) (x : unitAreaLocus A) : Prop :=
  ∃ (_ : MeasurableSpace 𝔐.S₀) (vol : Measure 𝔐.S₀), vol univ ≤ 1 ∧
    ∀ y, (∀ i, 2 * ENNReal.ofReal (rsys 𝔐 x) ≤ flatDist (𝔐.α x) (𝔐.p₀ i) y) →
      ∃ D : Set 𝔐.S₀, MeasurableSet D ∧
        D ⊆ {y' | flatDist (𝔐.α x) y y' < ENNReal.ofReal (rsys 𝔐 x)} ∧
          ENNReal.ofReal (c * rsys 𝔐 x ^ 2) ≤ vol D

/-- **Two zeros are joined by a `C¹` path of length `O(r_Z^{-1})`** (tex 1661–1671):
"Packing disjoint small disks along a minimizing geodesic bounds the diameter by
`O(r_Z^{-1})`", from the embedded flat disks -/
theorem joins_of_disks (𝔐 : SurfaceModel g κ A) (μ : Measure (unitAreaLocus A)) {c : ℝ} (hc : 0 < c)
    (hD : ∀ x ∈ μ.support, 0 < rsys 𝔐 x → FlatDisks 𝔐 c x) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ μ.support, ∀ i j, ∃ γ, IsC1Path (𝔐.p₀ i) (𝔐.p₀ j) γ ∧
      ∃ L : ℝ, 0 ≤ L ∧ pathLen (𝔐.α x) γ ≤ ENNReal.ofReal L ∧ L * rsys 𝔐 x ≤ C := by
  refine ⟨(c⁻¹ + m) * 6 + 1, by positivity, fun x hx i j => ?_⟩
  set r := rsys 𝔐 x with hr
  have hr0 : 0 ≤ r := HarmPeriods.rsys_nonneg 𝔐 x
  have hr1 : r ≤ 1 := by
    have h1 : min 1 (𝔐.sys (x : X)) ≤ 1 := min_le_left _ _
    rw [hr, rsys]; linarith
  rcases hr0.eq_or_lt with h0 | hrp
  · -- a degenerate value of `r`: any path of finite length
    obtain ⟨γ, hγ, hl⟩ := exists_path_of_lt (𝔐.α x) (lt_top_iff_ne_top.2
      (flatDist_ne_top (𝔐.α x) (𝔐.p₀ i) (𝔐.p₀ j)))
    refine ⟨γ, hγ, (pathLen (𝔐.α x) γ).toReal, ENNReal.toReal_nonneg,
      (ENNReal.ofReal_toReal hl.ne).ge, ?_⟩
    rw [← h0, mul_zero]; positivity
  obtain ⟨_, vol, hv, hdisk⟩ := hD x hx hrp
  have ha : 0 < c * r ^ 2 := by positivity
  have h1 := flatDist_le_of_disks (𝔐.α x) vol hv (r := ENNReal.ofReal r)
    (a := ENNReal.ofReal (c * r ^ 2)) (ENNReal.ofReal_pos.2 hrp).ne' ENNReal.ofReal_ne_top
    (ENNReal.ofReal_pos.2 ha).ne' ENNReal.ofReal_ne_top hdisk i j
  have h2 : (ENNReal.ofReal (c * r ^ 2))⁻¹ + (m : ℝ≥0∞) = ENNReal.ofReal ((c * r ^ 2)⁻¹ + m) := by
    rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_inv_of_pos ha,
      ENNReal.ofReal_natCast]
  rw [h2, show (6 : ℝ≥0∞) = ENNReal.ofReal 6 by simp, ← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_mul (by positivity)] at h1
  obtain ⟨γ, hγ, hl⟩ := exists_path_of_lt (𝔐.α x) (h1.trans_lt
    ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).2
      (lt_add_one (((c * r ^ 2)⁻¹ + m) * (6 * r)))))
  refine ⟨γ, hγ, _, by positivity, hl.le, ?_⟩
  have h3 : (((c * r ^ 2)⁻¹ + m) * (6 * r) + 1) * r = c⁻¹ * 6 + m * 6 * r ^ 2 + r := by
    field_simp
  rw [h3]
  have h4 : (m : ℝ) * 6 * r ^ 2 ≤ m * 6 := mul_le_of_le_one_right (by positivity)
    (pow_le_one₀ hr0 hr1)
  linarith

end Stratum

end Sat12Com
end RationalBilliards
