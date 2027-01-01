/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec13_MarkedPoints.ConvergingStructures
import RationalBilliards.Sec13_MarkedPoints.DeckGroupUnique

/-!
# Section 13: maps that multiply the form by a constant

`IsScale r a b F`: a continuous map `F` between two translation surfaces, `C¹` off the marked points
of the source, sending regular points to regular points, with `F^* b = r a`.  The two examples are a
translation automorphism (`r = 1`, `IsScale.of_affine`) and a cyclic triple cover (`r = √3`,
`IsTripleCover.isScale`).

* `IsScale.contMDiff`: **removable singularities**: `F` is `C¹` everywhere, with `F^* b = r a` at
  every point (as in `IsAffineHomeo.contMDiff_of_one`, for maps between different surfaces);
* `IsScale.flatDist_le`: `F` multiplies flat distances by at most `r`.
-/

open Set Filter Topology Metric MeasureTheory Dynamics
open scoped ENNReal Manifold

namespace RationalBilliards
namespace Sec13

open Sat11Top Sat12Com Cx

set_option linter.unusedSectionVars false

variable {T₀ S₀ : Type} [TopologicalSpace T₀] [T2Space T₀] [CompactSpace T₀] [ConnectedSpace T₀]
  [ChartedSpace ℂ T₀] [IsManifold 𝓘(ℝ, ℂ) ((⊤ : ℕ∞) : WithTop ℕ∞) T₀]
  [TopologicalSpace S₀] [T2Space S₀] [CompactSpace S₀] [ConnectedSpace S₀]
  [ChartedSpace ℂ S₀] [IsManifold 𝓘(ℝ, ℂ) ((⊤ : ℕ∞) : WithTop ℕ∞) S₀] {m m' : ℕ}
  {q₀ : Fin m' → T₀} {p₀ : Fin m → S₀} {κ : Fin m → ℕ} {κ' : Fin m' → ℕ}

/-- (D) **`F` multiplies the form by `r`** -/
structure IsScale (r : ℝ) (α : TranslationStructure T₀ q₀ κ') (β : TranslationStructure S₀ p₀ κ)
    (F : T₀ → S₀) : Prop where
  continuous : Continuous F
  smooth : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 F (range q₀)ᶜ
  notMem : ∀ x, x ∉ range q₀ → F x ∉ range p₀
  form : ∀ x, x ∉ range q₀ → ∀ v : ℂ, β.complexCovector (F x)
    ((show ℂ →L[ℝ] ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) F x) v) = r * α.complexCovector x v

lemma IsScale.of_affine {α β : TranslationStructure S₀ p₀ κ} {f : S₀ ≃ₜ S₀}
    (h : IsAffineHomeo α β 1 f) : IsScale 1 α β f where
  continuous := f.continuous
  smooth := h.smooth
  notMem _ hx := h.notMem hx
  form x hx v := by
    have h1 := h.form x hx v
    rw [Matrix.one_mulVec] at h1
    rw [Complex.ofReal_one, one_mul]
    exact Complex.ext (congrFun h1 0) (congrFun h1 1)

lemma IsTripleCover.isScale {q₀ : Fin m → T₀} {α' : TranslationStructure T₀ q₀ (upOrder κ)}
    {α : TranslationStructure S₀ p₀ κ} {π : T₀ → S₀} {τ : T₀ ≃ₜ T₀} (h : IsTripleCover α' α π τ) :
    IsScale √3 α' α π where
  continuous := h.continuous
  smooth := h.smooth
  notMem _ hx := h.notMem hx
  form x hx v := by
    have h1 := h.form x hx v
    refine Complex.ext ?_ ?_
    · rw [Complex.re_ofReal_mul]; exact congrFun h1 0
    · rw [Complex.im_ofReal_mul]; exact congrFun h1 1

variable {r : ℝ} {α : TranslationStructure T₀ q₀ κ'} {β : TranslationStructure S₀ p₀ κ}
  {f : T₀ → S₀}

lemma IsScale.mdifferentiableAt (h : IsScale r α β f) {x : T₀} (hx : x ∉ range q₀) :
    MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f x :=
  (h.smooth.contMDiffAt ((isOpen_unmarked q₀).mem_nhds hx)).mdifferentiableAt one_ne_zero

/-- in complex coordinates the map has a derivative `D` with `c_β D = r c_α` -/
lemma chart_rel_scale {z : OpenPartialHomeomorph (Cx α) ℂ} (hz : z ∈ atlas ℂ (Cx α))
    {w : OpenPartialHomeomorph (Cx β) ℂ} (hw : w ∈ atlas ℂ (Cx β)) {u : ℂ} (hu : u ∈ z.target)
    (hf : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f (Zs α z u)) (hfu : toC β (f (Zs α z u)) ∈ w.source)
    (hrel : ∀ v : ℂ, β.complexCovector (f (Zs α z u))
      ((show ℂ →L[ℝ] ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f (Zs α z u)) v) =
        r * α.complexCovector (Zs α z u) v) :
    ∃ D : ℂ →L[ℝ] ℂ, HasFDerivAt (fun u => Z β w (f (Zs α z u))) D u ∧
      ∀ v, (om β).coeff w (Z β w (f (Zs α z u))) * D v = r * (om α).coeff z u * v := by
  have h1 := ((contMDiffAt_Zs hz hu).mdifferentiableAt one_ne_zero).hasMFDerivAt
  have h2 := ((contMDiffAt_Z hw hfu).mdifferentiableAt one_ne_zero).hasMFDerivAt
  have h3 := HasMFDerivAt.comp u (HasMFDerivAt.comp (Zs α z u) h2 hf.hasMFDerivAt) h1
  refine ⟨_, h3.hasFDerivAt, fun v => ?_⟩
  have e1 := hrel ((show ℂ →L[ℝ] ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (Zs α z) u) v)
  rw [cov_coeff hw hfu, cov_coeff hz (Zs_mem hu), mfderiv_Z_Zs hz hu, Z_Zs hu, ← mul_assoc] at e1
  exact e1

/-- **removable singularities** for a map that multiplies the form by a constant -/
theorem IsScale.contMDiff (h : IsScale r α β f) : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 f ∧
    ∀ (x : T₀) (v : ℂ), β.complexCovector (f x)
      ((show ℂ →L[ℝ] ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f x) v) = r * α.complexCovector x v := by
  suffices H : ∀ x : T₀, ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 f x ∧ ∀ v : ℂ, β.complexCovector (f x)
      ((show ℂ →L[ℝ] ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f x) v) = r * α.complexCovector x v from
    ⟨fun x => (H x).1, fun x => (H x).2⟩
  intro x
  let z : OpenPartialHomeomorph (Cx α) ℂ := chartAt ℂ (toC α x)
  let w : OpenPartialHomeomorph (Cx β) ℂ := chartAt ℂ (toC β (f x))
  have hz : z ∈ atlas ℂ (Cx α) := chart_mem_atlas ℂ _
  have hw : w ∈ atlas ℂ (Cx β) := chart_mem_atlas ℂ _
  have hzx : toC α x ∈ z.source := mem_chart_source ℂ (toC α x)
  have hwx : toC β (f x) ∈ w.source := mem_chart_source ℂ (toC β (f x))
  set u₀ : ℂ := Z α z x with hu₀
  have hu₀t : u₀ ∈ z.target := z.map_source hzx
  have hx₀ : Zs α z u₀ = x := Zs_Z hzx
  let F : ℂ → ℂ := fun u => Z β w (f (Zs α z u))
  have hZsc : ContinuousAt (Zs α z) u₀ := (contMDiffAt_Zs hz hu₀t).continuousAt
  have hZst : Tendsto (Zs α z) (𝓝 u₀) (𝓝 x) := by
    have := hZsc.tendsto; rwa [hx₀] at this
  have hfst : Tendsto (fun u => f (Zs α z u)) (𝓝 u₀) (𝓝 (f x)) :=
    (h.continuous.tendsto x).comp hZst
  -- the good neighbourhood
  have hN : ∀ᶠ u in 𝓝 u₀, u ∈ z.target ∧ toC β (f (Zs α z u)) ∈ w.source ∧
      Zs α z u ∉ range q₀ \ {x} := by
    have a1 : ∀ᶠ u in 𝓝 u₀, toC β (f (Zs α z u)) ∈ w.source :=
      hfst.eventually (IsOpen.mem_nhds (X := S₀) (s := toC β ⁻¹' w.source)
        (w.open_source) hwx)
    have a2 : ∀ᶠ u in 𝓝 u₀, Zs α z u ∉ range q₀ \ {x} :=
      hZst.eventually (((finite_range q₀).subset sdiff_subset).isClosed.isOpen_compl.mem_nhds
        fun hh => hh.2 rfl)
    filter_upwards [z.open_target.mem_nhds hu₀t, a1, a2] with u b1 b2 b3 using ⟨b1, b2, b3⟩
  obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff_ball.1 hN
  -- holomorphic off the centre
  have hpt : ∀ u ∈ Metric.ball u₀ ρ \ {u₀}, Zs α z u ∉ range q₀ := by
    rintro u ⟨hu, hne⟩ hmem
    refine (hball u hu).2.2 ⟨hmem, fun h1 => hne ?_⟩
    have h2 : Zs α z u = x := h1
    rw [mem_singleton_iff, hu₀, ← h2, Z_Zs (hball u hu).1]
  have hder : ∀ u ∈ Metric.ball u₀ ρ \ {u₀}, DifferentiableAt ℂ F u ∧
      (om β).coeff w (F u) * deriv F u = r * (om α).coeff z u := by
    intro u hu
    have hp := hpt u hu
    obtain ⟨hut, hws, -⟩ := hball u hu.1
    obtain ⟨D, hD, hDv⟩ := chart_rel_scale hz hw hut (h.mdifferentiableAt hp) hws (h.form _ hp)
    have hc : (om β).coeff w (F u) ≠ 0 := coeff_ne_zero hw hws (h.notMem _ hp)
    have hD' : HasDerivAt F (r * (om α).coeff z u / (om β).coeff w (F u)) u := by
      rw [hasDerivAt_iff_hasFDerivAt]
      refine hasFDerivAt_of_restrictScalars ℝ hD (ContinuousLinearMap.ext fun v => ?_)
      have e := hDv v
      simp only [ContinuousLinearMap.coe_restrictScalars',
        ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]
      rw [mul_div_assoc', eq_comm, eq_div_iff hc, mul_comm, e, mul_comm]
    exact ⟨hD'.differentiableAt, by rw [hD'.deriv, mul_div_cancel₀ _ hc]⟩
  have hFc : ContinuousAt F u₀ := by
    have a1 : ContinuousAt (Z β w) (f (Zs α z u₀)) := by
      rw [hx₀]; exact (contMDiffAt_Z hw hwx).continuousAt
    exact a1.comp (f := fun u => f (Zs α z u)) (h.continuous.continuousAt.comp hZsc)
  have hFd : DifferentiableOn ℂ F (Metric.ball u₀ ρ) :=
    (Complex.differentiableOn_compl_singleton_and_continuousAt_iff (Metric.ball_mem_nhds _ hρ)).1
      ⟨fun u hu => (hder u hu).1.differentiableWithinAt, hFc⟩
  have hFa : AnalyticAt ℂ F u₀ := hFd.analyticAt (Metric.ball_mem_nhds _ hρ)
  have hev : f =ᶠ[𝓝 x] fun y => Zs β w (F (Z α z y)) := by
    have a1 : ∀ᶠ y in 𝓝 x, toC α y ∈ z.source :=
      IsOpen.mem_nhds (X := T₀) (s := toC α ⁻¹' z.source) z.open_source hzx
    have a2 : ∀ᶠ y in 𝓝 x, toC β (f y) ∈ w.source :=
      (h.continuous.tendsto x).eventually
        (IsOpen.mem_nhds (X := S₀) (s := toC β ⁻¹' w.source) w.open_source hwx)
    filter_upwards [a1, a2] with y b1 b2
    simp only [F]
    rw [Zs_Z b1, Zs_Z b2]
  have hFu₀ : F u₀ = Z β w (f x) := by simp only [F]; rw [hx₀]
  have hF1 : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 F u₀ :=
    ((hFa.contDiffAt (n := 1)).restrict_scalars ℝ).contMDiffAt
  have hC1 : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 f x := by
    refine ContMDiffAt.congr_of_eventuallyEq ?_ hev
    have b1 : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 (Zs β w) (F u₀) := by
      rw [hFu₀]; exact contMDiffAt_Zs hw (w.map_source hwx)
    exact ContMDiffAt.comp (I' := 𝓘(ℝ, ℂ)) (g := Zs β w) (f := fun y => F (Z α z y)) x b1
      (ContMDiffAt.comp (I' := 𝓘(ℝ, ℂ)) (g := F) (f := Z α z) x hF1 (contMDiffAt_Z hz hzx))
  refine ⟨hC1, fun v => ?_⟩
  -- the relation of the coefficients at the centre, by continuity
  have hα : AnalyticAt ℂ ((om α).coeff z) u₀ := α.holomorphic x
  have hβ : AnalyticAt ℂ ((om β).coeff w) (F u₀) := by rw [hFu₀]; exact β.holomorphic (f x)
  have hcoef : (om β).coeff w (F u₀) * deriv F u₀ = r * (om α).coeff z u₀ := by
    have c1 : ContinuousAt (fun u => (om β).coeff w (F u) * deriv F u) u₀ :=
      (hβ.continuousAt.comp hFa.continuousAt).mul hFa.deriv.continuousAt
    have c2 : (fun u => (om β).coeff w (F u) * deriv F u) =ᶠ[𝓝[≠] u₀]
        fun u => r * (om α).coeff z u := by
      filter_upwards [inter_mem_nhdsWithin {u₀}ᶜ (Metric.ball_mem_nhds u₀ hρ)] with u hu
      exact (hder u ⟨hu.2, hu.1⟩).2
    exact tendsto_nhds_unique ((c1.tendsto.mono_left nhdsWithin_le_nhds).congr' c2)
      ((continuousAt_const.mul hα.continuousAt).tendsto.mono_left nhdsWithin_le_nhds)
  have hd1 : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) F u₀
      ((ContinuousLinearMap.toSpanSingleton ℂ (deriv F u₀)).restrictScalars ℝ : ℂ →L[ℝ] ℂ) :=
    ((hFa.differentiableAt.hasDerivAt.hasFDerivAt).restrictScalars ℝ).hasMFDerivAt
  have hdZ := ((contMDiffAt_Z hz hzx).mdifferentiableAt one_ne_zero).hasMFDerivAt
  have hdW := ((contMDiffAt_Z hw hwx).mdifferentiableAt one_ne_zero).hasMFDerivAt
  have hL := HasMFDerivAt.comp x hdW (hC1.mdifferentiableAt one_ne_zero).hasMFDerivAt
  have hR := HasMFDerivAt.comp x hd1 hdZ
  have hWF : (Z β w ∘ f) =ᶠ[𝓝 x] F ∘ Z α z := by
    have a1 : ∀ᶠ y in 𝓝 x, toC α y ∈ z.source :=
      IsOpen.mem_nhds (X := T₀) (s := toC α ⁻¹' z.source) z.open_source hzx
    filter_upwards [a1] with y b1
    simp only [F, Function.comp_apply]
    rw [Zs_Z b1]
  have hLR := hasMFDerivAt_unique hL (hR.congr_of_eventuallyEq hWF)
  have e1 := congrArg (fun L : ℂ →L[ℝ] ℂ => L v) hLR
  have e2 : (show ℂ →L[ℝ] ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (Z β w) (f x))
      ((show ℂ →L[ℝ] ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f x) v) =
      (show ℂ →L[ℝ] ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (Z α z) x) v * deriv F u₀ := e1
  rw [cov_coeff hw hwx, cov_coeff hz hzx, e2, ← hFu₀, ← hu₀, ← mul_assoc (r : ℂ), ← hcoef]
  ring

/-- **flat distances are multiplied by at most `r`** -/
theorem IsScale.flatDist_le (h : IsScale r α β f) (x y : T₀) :
    flatDist β (f x) (f y) ≤ ‖(r : ℂ)‖ₑ * flatDist α x y := by
  obtain ⟨h1, h2⟩ := h.contMDiff
  have key : ∀ γ, IsC1Path x y γ → flatDist β (f x) (f y) ≤ ‖(r : ℂ)‖ₑ * pathLen α γ := by
    intro γ hγ
    refine (Sat12Com.flatDist_le β (γ := f ∘ γ)
      ⟨h1.comp hγ.smooth, by simp [hγ.left], by simp [hγ.right]⟩).trans ?_
    unfold pathLen
    rw [← lintegral_const_mul' _ _ eNorm_ne_top]
    refine lintegral_mono fun s => ?_
    have h5 := h2 (γ s) (mfderiv 𝓘(ℝ) 𝓘(ℝ, ℂ) γ s ((NormedSpace.fromTangentSpace s).symm 1))
    have h3 : pathVelocity β (f ∘ γ) s = r * pathVelocity α γ s := by
      refine Eq.trans ?_ h5
      simp only [pathVelocity]
      rw [mfderiv_comp s (h1.mdifferentiable one_ne_zero _)
        (hγ.smooth.mdifferentiable one_ne_zero _)]
      rfl
    rw [h3, eNorm_mul]
  rcases eq_or_ne r 0 with hr | hr
  · obtain ⟨γ, hγ, -⟩ := exists_path_of_lt α (lt_top_iff_ne_top.2 (flatDist_ne_top α x y))
    have := key γ hγ
    simpa [hr] using this
  · have h0 : ‖(r : ℂ)‖ₑ ≠ 0 := by simpa using hr
    rw [mul_comm, ← ENNReal.div_le_iff h0 eNorm_ne_top]
    refine le_iInf₂ fun γ hγ => ?_
    rw [ENNReal.div_le_iff h0 eNorm_ne_top, mul_comm]
    exact key γ hγ

end Sec13
end RationalBilliards
