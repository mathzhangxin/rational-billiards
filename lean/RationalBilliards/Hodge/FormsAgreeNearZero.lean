/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Hodge.PoincareInequality
import RationalBilliards.Hodge.FormsUnderAffineMaps

/-!
# Forms of two structures that agree near a zero

`a`, `b` are translation structures with the same form near a point.  The complex coordinates of the
two surfaces are holomorphic functions of each other there, also at a zero (`trans_near`); so a
holomorphic form of `b` is a holomorphic form of `a` near the point (`holo_near`), and a real
function
whose differential is the real part of such a form is the real part of a holomorphic function
(`harm_near`).
-/

open Set Filter Topology Metric MeasureTheory Dynamics
open scoped ENNReal Manifold ComplexConjugate

namespace RationalBilliards
namespace Sat19Com

open Sec13 Sat11Top Sat12Com Cx Sat13 TauCeti.RiemannSurface

set_option linter.unusedSectionVars false

variable {S₀ : Type} [TopologicalSpace S₀] [T2Space S₀] [CompactSpace S₀] [ConnectedSpace S₀]
  [bc : ChartedSpace ℂ S₀] [IsManifold 𝓘(ℝ, ℂ) ((⊤ : ℕ∞) : WithTop ℕ∞) S₀] {m : ℕ}
  {p₀ : Fin m → S₀} {κ : Fin m → ℕ} {a b : TranslationStructure S₀ p₀ κ}

/-- **the change of the complex coordinates is holomorphic where the forms agree** -/
theorem trans_near {z : OpenPartialHomeomorph (Cx a) ℂ} (hz : z ∈ atlas ℂ (Cx a))
    {w : OpenPartialHomeomorph (Cx b) ℂ} (hw : w ∈ atlas ℂ (Cx b)) {x : S₀}
    (hzx : toC a x ∈ z.source) (hwx : toC b x ∈ w.source) (hab : ∀ᶠ y in 𝓝 x, cv b y = cv a y) :
    AnalyticAt ℂ (fun u => Z b w (Zs a z u)) (Z a z x) := by
  set u₀ : ℂ := Z a z x with hu₀
  have hu₀t : u₀ ∈ z.target := z.map_source hzx
  have hx₀ : Zs a z u₀ = x := Zs_Z hzx
  let F : ℂ → ℂ := fun u => Z b w (Zs a z u)
  have hZsc : ContinuousAt (Zs a z) u₀ := (contMDiffAt_Zs hz hu₀t).continuousAt
  have hZst : Tendsto (Zs a z) (𝓝 u₀) (𝓝 x) := by
    have := hZsc.tendsto; rwa [hx₀] at this
  have hN : ∀ᶠ u in 𝓝 u₀, u ∈ z.target ∧ toC b (Zs a z u) ∈ w.source ∧
      Zs a z u ∉ range p₀ \ {x} ∧ cv b (Zs a z u) = cv a (Zs a z u) := by
    have a1 : ∀ᶠ u in 𝓝 u₀, toC b (Zs a z u) ∈ w.source :=
      hZst.eventually (IsOpen.mem_nhds (X := S₀) (s := toC b ⁻¹' w.source) (w.open_source) hwx)
    have a2 : ∀ᶠ u in 𝓝 u₀, Zs a z u ∉ range p₀ \ {x} :=
      hZst.eventually (((finite_range p₀).subset sdiff_subset).isClosed.isOpen_compl.mem_nhds
        fun hh => hh.2 rfl)
    filter_upwards [z.open_target.mem_nhds hu₀t, a1, a2, hZst.eventually hab] with u b1 b2 b3 b4
      using ⟨b1, b2, b3, b4⟩
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1 hN
  have hpt : ∀ u ∈ Metric.ball u₀ r \ {u₀}, Zs a z u ∉ range p₀ := by
    rintro u ⟨hu, hne⟩ hmem
    refine (hball u hu).2.2.1 ⟨hmem, fun h1 => hne ?_⟩
    have h2 : Zs a z u = x := h1
    rw [mem_singleton_iff, hu₀, ← h2, Z_Zs (hball u hu).1]
  have hder : ∀ u ∈ Metric.ball u₀ r \ {u₀}, DifferentiableAt ℂ F u := by
    intro u hu
    have hp := hpt u hu
    obtain ⟨hut, hws, -, hcv⟩ := hball u hu.1
    have hid : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun y : S₀ => y) (Zs a z u)
      (ContinuousLinearMap.id ℝ ℂ) := hasMFDerivAt_id _
    obtain ⟨D, hD, hDv⟩ := chart_rel (f := fun y : S₀ => y) hz hw hut hid.mdifferentiableAt
      hws (fun v => by
        have h1 : (show ℂ →L[ℝ] ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun y : S₀ => y) (Zs a z u)) v =
            v :=
          congrArg (fun L : ℂ →L[ℝ] ℂ => L v) hid.mfderiv
        rw [h1]
        exact congrArg (fun L : ℂ →L[ℝ] ℂ => L v) hcv)
    have hc : (om b).coeff w (F u) ≠ 0 := coeff_ne_zero hw hws hp
    have hD' : HasDerivAt F ((om a).coeff z u / (om b).coeff w (F u)) u := by
      rw [hasDerivAt_iff_hasFDerivAt]
      refine hasFDerivAt_of_restrictScalars ℝ hD (ContinuousLinearMap.ext fun v => ?_)
      have e := hDv v
      simp only [ContinuousLinearMap.coe_restrictScalars',
        ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]
      rw [mul_div_assoc', eq_comm, eq_div_iff hc, mul_comm, e, mul_comm]
    exact hD'.differentiableAt
  have hFc : ContinuousAt F u₀ := by
    have a1 : ContinuousAt (Z b w) (Zs a z u₀) := by
      rw [hx₀]; exact (contMDiffAt_Z hw hwx).continuousAt
    exact a1.comp (f := fun u => Zs a z u) hZsc
  have hFd : DifferentiableOn ℂ F (Metric.ball u₀ r) :=
    (Complex.differentiableOn_compl_singleton_and_continuousAt_iff (Metric.ball_mem_nhds _ hr)).1
      ⟨fun u hu => (hder u hu).differentiableWithinAt, hFc⟩
  exact hFd.analyticAt (Metric.ball_mem_nhds _ hr)

/-- **a holomorphic form of `b` in a coordinate of `a`**, where the two forms agree -/
theorem holo_near {ϑ : OneForm (Cx b)} (hϑ : ∀ x, ϑ.HolomorphicAt x)
    {z : OpenPartialHomeomorph (Cx a) ℂ} (hz : z ∈ atlas ℂ (Cx a)) {O : Set ℂ}
    (hOt : O ⊆ z.target) (hab : ∀ u ∈ O, ∀ᶠ y in 𝓝 (Zs a z u), cv b y = cv a y) :
    ∃ k : ℂ → ℂ, DifferentiableOn ℂ k O ∧ ∀ u ∈ O, ∀ v,
      foF b ϑ (Zs a z u) v = k u * dm (Z a z) (Zs a z u) v := by
  refine ⟨fun u => foF b ϑ (Zs a z u) (dm (Zs a z) u 1), ?_, ?_⟩
  all_goals
    intro u₀ hu₀
    set x := Zs a z u₀ with hx
    have hut := hOt hu₀
    have hzx : toC a x ∈ z.source := Zs_mem hut
    have hZx : Z a z x = u₀ := Z_Zs hut
    set w : OpenPartialHomeomorph (Cx b) ℂ := chartAt ℂ (toC b x)
    have hw : w ∈ atlas ℂ (Cx b) := chart_mem_atlas ℂ _
    have hwx : toC b x ∈ w.source := mem_chart_source ℂ _
    have hτ := trans_near hz hw hzx hwx (hab u₀ hu₀)
    set τ : ℂ → ℂ := fun u => Z b w (Zs a z u) with hτd
    rw [hZx] at hτ
    -- the form in the coordinate `w`
    have key : ∀ y, toC a y ∈ z.source → toC b y ∈ w.source → DifferentiableAt ℂ τ (Z a z y) →
        ∀ v, foF b ϑ y v = ϑ.coeff w (τ (Z a z y)) * deriv τ (Z a z y) * dm (Z a z) y v := by
      intro y h1 h2 h3 v
      have h4 : HD (Z a z) (dm (Z a z) y) y := HD.of_contMDiffAt (contMDiffAt_Z hz h1)
      have h5 := h4.outer (h3.hasDerivAt.hasFDerivAt.restrictScalars ℝ)
      have h6 : HD (Z b w) _ y := h5.congr (by
        filter_upwards [(contMDiff_toC a).continuous.continuousAt.eventually
          (z.open_source.mem_nhds h1)] with y' hy'
        show Z b w y' = Z b w (Zs a z (Z a z y'))
        rw [Zs_Z hy'])
      have h7 : τ (Z a z y) = Z b w y := by
        show Z b w (Zs a z (Z a z y)) = _
        rw [Zs_Z h1]
      rw [foF_coeff ϑ hw h2, h6.dm_eq, h7]
      show _ * (dm (Z a z) y v • deriv τ (Z a z y)) = _
      rw [smul_eq_mul]; ring
  · have hsy : Tendsto (Zs a z) (𝓝 u₀) (𝓝 x) := (contMDiffAt_Zs hz hut).continuousAt.tendsto
    have h1 : AnalyticAt ℂ (fun u => ϑ.coeff w (τ u) * deriv τ u) u₀ := by
      refine AnalyticAt.mul ?_ hτ.deriv
      have h2 : AnalyticAt ℂ (ϑ.coeff w) (τ u₀) :=
        (Sat17.continuousOn_coeff hϑ (IsManifold.subset_maximalAtlas hw)).analyticAt
          (w.open_target.mem_nhds (w.map_source hwx))
      exact h2.comp hτ
    refine (h1.differentiableAt.congr_of_eventuallyEq ?_).differentiableWithinAt
    filter_upwards [hsy.eventually (IsOpen.mem_nhds (X := S₀) (s := toC b ⁻¹' w.source)
      (w.open_source) hwx), z.open_target.mem_nhds hut, hτ.eventually_analyticAt] with u h2 h3 h4
    have h5 := key (Zs a z u) (Zs_mem h3) h2 (by rw [Z_Zs h3]; exact h4.differentiableAt)
      (dm (Zs a z) u 1)
    have h6 : dm (Z a z) (Zs a z u) (dm (Zs a z) u 1) = 1 := by
      have h7 : HD (fun u => Z a z (Zs a z u)) _ u :=
        HD.comp (g := Z a z) (HD.of_contMDiffAt (contMDiffAt_Z hz (Zs_mem h3)))
          (HD.of_contMDiffAt (contMDiffAt_Zs hz h3))
      have h8 : HD (fun u : ℂ => u) _ u := h7.congr (by
        filter_upwards [z.open_target.mem_nhds h3] with u' hu' using (Z_Zs hu').symm)
      exact congrArg (fun L : ℂ →L[ℝ] ℂ => L 1) (h8.unique (HD.id u))
    show foF b ϑ (Zs a z u) (dm (Zs a z) u 1) = _
    rw [h5, h6, mul_one, Z_Zs h3]
  · intro v
    have h1 := key x hzx hwx (by rw [hZx]; exact hτ.differentiableAt)
    have h6 : dm (Z a z) (Zs a z u₀) (dm (Zs a z) u₀ 1) = 1 := by
      have h7 : HD (fun u => Z a z (Zs a z u)) _ u₀ :=
        HD.comp (g := Z a z) (HD.of_contMDiffAt (contMDiffAt_Z hz (Zs_mem hut)))
          (HD.of_contMDiffAt (contMDiffAt_Zs hz hut))
      have h8 : HD (fun u : ℂ => u) _ u₀ := h7.congr (by
        filter_upwards [z.open_target.mem_nhds hut] with u' hu' using (Z_Zs hu').symm)
      exact congrArg (fun L : ℂ →L[ℝ] ℂ => L 1) (h8.unique (HD.id u₀))
    show foF b ϑ x v = foF b ϑ x (dm (Zs a z) u₀ 1) * dm (Z a z) x v
    rw [h1, h1 (dm (Zs a z) u₀ 1), show dm (Z a z) x (dm (Zs a z) u₀ 1) = 1 from h6, mul_one]

/-- **a real function whose differential is the real part of a holomorphic form near a point is the
real part of a holomorphic function** -/
theorem harm_near {G : S₀ → ℂ} (hG : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 G)
    {z : OpenPartialHomeomorph (Cx a) ℂ} (hz : z ∈ atlas ℂ (Cx a)) {c : ℂ} {R : ℝ} (hR : 0 < R)
    (hRt : ball c R ⊆ z.target) {k : ℂ → ℂ} (hk : DifferentiableOn ℂ k (ball c R))
    (hGk : ∀ u ∈ ball c R, ∀ v, (dm G (Zs a z u) v).re = (k u * dm (Z a z) (Zs a z u) v).re) :
    ∃ F : ℂ → ℂ, DifferentiableOn ℂ F (ball c (R / 2)) ∧
      ∀ w ∈ ball c (R / 2), (G (Zs a z w)).re = (F w).re := by
  have hsub : ball c (R / 2) ⊆ ball c R := ball_subset_ball (by linarith)
  obtain ⟨F₀, hF₀0, hF₀⟩ := exists_prim_zero (h := fun w => k (w + c)) (half_pos hR) fun w hw => by
    have h1 : w + c ∈ ball c R := by
      rw [mem_ball_iff_norm, add_sub_cancel_right]
      exact (mem_closedBall_zero_iff.1 hw).trans_lt (half_lt_self hR)
    exact (hk.analyticAt (isOpen_ball.mem_nhds h1)).comp_of_eq
      (analyticAt_id.add analyticAt_const) rfl
  have hF : ∀ w ∈ ball c (R / 2), HasDerivAt (fun w => F₀ (w - c)) (k w) w := fun w hw => by
    have h1 := hF₀ (w - c) (mem_ball_zero_iff.2 (mem_ball_iff_norm.1 hw))
    rw [sub_add_cancel] at h1
    exact h1.comp_sub_const w c
  let D : ℂ → ℝ := fun w => (G (Zs a z w)).re - (F₀ (w - c)).re
  have hD : ∀ w ∈ ball c (R / 2), HasFDerivAt D (0 : ℂ →L[ℝ] ℝ) w := fun w hw => by
    have hwt := hRt (hsub hw)
    have h1 : HD (fun w => G (Zs a z w)) ((dm G (Zs a z w)).comp (dm (Zs a z) w)) w :=
      HD.comp (g := G) (HD.of_contMDiffAt (hG _)) (HD.of_contMDiffAt (contMDiffAt_Zs hz hwt))
    have h2 := Complex.reCLM.hasFDerivAt.comp w (hd_iff.1 h1)
    have h3 := Complex.reCLM.hasFDerivAt.comp w ((hF w hw).hasFDerivAt.restrictScalars ℝ)
    refine (h2.sub h3).congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
    show (dm G (Zs a z w) (dm (Zs a z) w v)).re - (v • k w).re = 0
    have h6 : dm (Z a z) (Zs a z w) (dm (Zs a z) w v) = v := by
      have h7 : HD (fun u => Z a z (Zs a z u)) _ w :=
        HD.comp (g := Z a z) (HD.of_contMDiffAt (contMDiffAt_Z hz (Zs_mem hwt)))
          (HD.of_contMDiffAt (contMDiffAt_Zs hz hwt))
      have h8 : HD (fun u : ℂ => u) _ w := h7.congr (by
        filter_upwards [z.open_target.mem_nhds hwt] with u' hu' using (Z_Zs hu').symm)
      exact congrArg (fun L : ℂ →L[ℝ] ℂ => L v) (h8.unique (HD.id w))
    rw [hGk w (hsub hw), h6, smul_eq_mul, mul_comm, sub_self]
  have hc : ∀ w ∈ ball c (R / 2), D w = D c := fun w hw =>
    (convex_ball c (R / 2)).is_const_of_fderivWithin_eq_zero (𝕜 := ℝ)
      (fun w hw => (hD w hw).differentiableAt.differentiableWithinAt)
      (fun w hw => (hD w hw).hasFDerivWithinAt.fderivWithin
        (isOpen_ball.uniqueDiffWithinAt hw)) hw (mem_ball_self (half_pos hR))
  refine ⟨fun w => F₀ (w - c) + (D c : ℂ), fun w hw =>
    ((hF w hw).differentiableAt.add_const _).differentiableWithinAt, fun w hw => ?_⟩
  have h1 : (G (Zs a z w)).re - (F₀ (w - c)).re = D c := hc w hw
  rw [Complex.add_re, Complex.ofReal_re, ← h1]; ring

end Sat19Com
end RationalBilliards
