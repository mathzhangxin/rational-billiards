/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec15_LShape.PolynomialZeroSets

/-!
# Zero sets of quadratic polynomials in one period chart

Paper, Proposition 14.1, step "Continuity" (tex 5368–5373): "The determinant vanishes at the
limit but is nonzero at the approximating points on the same local branch.  Its zero set is thus
null for the affine volume, by homogeneity on the cone and polynomiality in periods."

Here this is derived for a homogeneous polynomial `Q` of degree two in the coordinates of **one**
chart `e`.

* `radial_local`: near a point `e (r • y) = r e(y)`, uniformly in `y`;
* `radial_chart`: for every `r > 0` and every chart `e'` at `r • y₀`, `e y` is a linear function of
  `e' (r • y)` for `y` near `y₀` (continuation along the ray);
* `chart_polyZero_null`: the zeros of `Q ∘ e` on the support of an affine measure that are limits
  of non-zeros are a null set.
-/

open MeasureTheory Set Filter Topology Dynamics RationalBilliards.PolyNull
open scoped MatrixGroups ENNReal

namespace RationalBilliards
namespace Sat18Cnt

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (PeriodSpace d) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}

/-- **the radial action is linear in a chart**, uniformly near a point -/
lemma radial_local [hP : IsIntegralPeriodManifold d X A] {e : OpenPartialHomeomorph X (PeriodSpace
    d)}
    (he : e ∈ atlas (PeriodSpace d) X) {x : X} (hx : x ∈ e.source) :
    ∃ ε > 0, ∀ᶠ y in 𝓝 x, ∀ r : {r : ℝ // 0 < r}, |(r : ℝ) - 1| < ε →
      r • y ∈ e.source ∧ e (r • y) = (r : ℝ) • e y := by
  have hcs : ContinuousSMul {r : ℝ // 0 < r} X := hP.isQuadraticConeScaling.continuousSMul
  have h1 : Tendsto (fun q : {r : ℝ // 0 < r} × X => q.1 • q.2) (𝓝 (1, x)) (𝓝 x) := by
    have := (continuous_smul (M := {r : ℝ // 0 < r}) (X := X)).tendsto (1, x)
    simpa using this
  have h2 := h1.eventually (e.open_source.mem_nhds hx)
  rw [nhds_prod_eq] at h2
  obtain ⟨u, hu, w, hw, huw⟩ := Filter.eventually_prod_iff.1 h2
  obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff_ball.1 hu
  refine ⟨min ε (1 / 2), lt_min hε (by norm_num), hw.mono fun y hy r hr => ?_⟩
  set η := min ε (1 / 2) with hη
  have hη1 : η ≤ 1 / 2 := min_le_right _ _
  have hη0 : 0 < η := lt_min hε (by norm_num)
  have hmem : ∀ r : {r : ℝ // 0 < r}, |(r : ℝ) - 1| < η → r • y ∈ e.source := fun r hr =>
    huw (hb r (by
      rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq]; exact hr.trans_le (min_le_left _ _))) hy
  refine ⟨hmem r hr, ?_⟩
  -- the ray as an interval
  have hpos : ∀ s : Ioo (1 - η) (1 + η), (0 : ℝ) < s := fun s => by linarith [s.2.1]
  let ρ : Ioo (1 - η) (1 + η) → {r : ℝ // 0 < r} := fun s => ⟨s, hpos s⟩
  have hρ : ∀ s, |((ρ s : {r : ℝ // 0 < r}) : ℝ) - 1| < η := fun s =>
    abs_lt.2 ⟨by linarith [s.2.1], by linarith [s.2.2]⟩
  let F : Ioo (1 - η) (1 + η) → PeriodSpace d := fun s => (s : ℝ)⁻¹ • e (ρ s • y)
  have hF : IsLocallyConstant F := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro s
    have h3 := hP.local_posReal_linear e he (ρ s • y) (hmem _ (hρ s))
    have h4 : Tendsto (fun s' : Ioo (1 - η) (1 + η) =>
        (⟨(s' : ℝ) / s, div_pos (hpos s') (hpos s)⟩ : {r : ℝ // 0 < r})) (𝓝 s) (𝓝 1) := by
      have h5 : Continuous fun s' : Ioo (1 - η) (1 + η) =>
          (⟨(s' : ℝ) / s, div_pos (hpos s') (hpos s)⟩ : {r : ℝ // 0 < r}) :=
        (continuous_subtypeVal.div_const _).subtype_mk _
      have h6 := h5.tendsto s
      rwa [show (⟨(s : ℝ) / s, div_pos (hpos s) (hpos s)⟩ : {r : ℝ // 0 < r}) = 1 from
        Subtype.ext (div_self (hpos s).ne')] at h6
    filter_upwards [h4.eventually h3] with s' hs'
    have h7 : (⟨(s' : ℝ) / s, div_pos (hpos s') (hpos s)⟩ : {r : ℝ // 0 < r}) • ρ s • y =
        ρ s' • y := by
      rw [smul_smul]
      congr 1
      exact Subtype.ext (div_mul_cancel₀ _ (hpos s).ne')
    have h8 : e (ρ s' • y) = ((s' : ℝ) / s) • e (ρ s • y) := by rw [← h7]; exact hs'.2
    show (s' : ℝ)⁻¹ • e (ρ s' • y) = (s : ℝ)⁻¹ • e (ρ s • y)
    rw [h8, smul_smul]
    congr 1
    have := (hpos s').ne'
    field_simp
  have hpc : PreconnectedSpace (Ioo (1 - η) (1 + η)) := Subtype.preconnectedSpace isPreconnected_Ioo
  rw [abs_lt] at hr
  have h9 := hF.apply_eq_of_preconnectedSpace ⟨(r : ℝ), by linarith [hr.1], by linarith [hr.2]⟩
    ⟨1, by linarith, by linarith⟩
  have h10 : (r : ℝ)⁻¹ • e (r • y) = (1 : ℝ)⁻¹ • e ((1 : {r : ℝ // 0 < r}) • y) := h9
  rw [one_smul, inv_one, one_smul] at h10
  rw [← h10, smul_smul, mul_inv_cancel₀ r.2.ne', one_smul]

/-- the transition maps are linear near a point -/
lemma transition_linear [hP : IsIntegralPeriodManifold d X A]
    {e₁ e₂ : OpenPartialHomeomorph X (PeriodSpace d)} (he₁ : e₁ ∈ atlas (PeriodSpace d) X)
    (he₂ : e₂ ∈ atlas (PeriodSpace d) X) {x : X} (h₁ : x ∈ e₁.source) (h₂ : x ∈ e₂.source) :
    ∃ T : PeriodSpace d →ₗ[ℝ] PeriodSpace d, ∀ᶠ y in 𝓝 x, e₂ y = T (e₁ y) := by
  obtain ⟨U, γ, hU, hxU, -, h⟩ := hP.integral_transitions e₁ e₂ he₁ he₂ x ⟨h₁, h₂⟩
  refine ⟨(Matrix.mulVecLin (γ.map (Int.castRingHom ℝ)).val).prodMap
    (Matrix.mulVecLin (γ.map (Int.castRingHom ℝ)).val), ?_⟩
  filter_upwards [hU.mem_nhds hxU] with y hy
  rw [h y hy]; rfl

/-- **continuation of the chart along a ray** -/
theorem radial_chart [hP : IsIntegralPeriodManifold d X A]
    {e : OpenPartialHomeomorph X (PeriodSpace d)} (he : e ∈ atlas (PeriodSpace d) X) {y₀ : X}
    (hy₀ : y₀ ∈ e.source) (r : {r : ℝ // 0 < r}) :
    ∀ e' ∈ atlas (PeriodSpace d) X, r • y₀ ∈ e'.source →
      ∃ T : PeriodSpace d →ₗ[ℝ] PeriodSpace d, ∀ᶠ y in 𝓝 y₀, e y = T (e' (r • y)) := by
  have hcs : ContinuousSMul {r : ℝ // 0 < r} X := hP.isQuadraticConeScaling.continuousSMul
  set Pr : {r : ℝ // 0 < r} → Prop := fun r => ∀ e' ∈ atlas (PeriodSpace d) X, r • y₀ ∈ e'.source →
    ∃ T : PeriodSpace d →ₗ[ℝ] PeriodSpace d, ∀ᶠ y in 𝓝 y₀, e y = T (e' (r • y)) with hPr
  have h1 : Pr 1 := fun e' he' h' => by
    rw [one_smul] at h'
    obtain ⟨T, hT⟩ := transition_linear (A := A) he' he h' hy₀
    exact ⟨T, hT.mono fun y hy => by rw [one_smul]; exact hy⟩
  have hcont : ∀ r : {r : ℝ // 0 < r}, Tendsto (fun y : X => r • y) (𝓝 y₀) (𝓝 (r • y₀)) := fun r =>
    (continuous_const_smul r).tendsto y₀
  -- the property is locally constant
  have key : ∀ r₁, ∀ᶠ r in 𝓝 r₁, (Pr r ↔ Pr r₁) := by
    intro r₁
    set e₁ := chartAt (PeriodSpace d) (r₁ • y₀) with he₁d
    have he₁ : e₁ ∈ atlas (PeriodSpace d) X := chart_mem_atlas _ _
    obtain ⟨ε, hε, hloc⟩ := radial_local (A := A) he₁ (mem_chart_source (PeriodSpace d) (r₁ • y₀))
    have h2 : ∀ᶠ r : {r : ℝ // 0 < r} in 𝓝 r₁, |(r : ℝ) / r₁ - 1| < ε := by
      have h3 : Continuous fun r : {r : ℝ // 0 < r} => |(r : ℝ) / r₁ - 1| := by fun_prop
      have h4 := h3.tendsto r₁
      rw [div_self r₁.2.ne', sub_self, abs_zero] at h4
      exact h4.eventually (gt_mem_nhds hε)
    filter_upwards [h2] with r hr
    set s : {r : ℝ // 0 < r} := ⟨(r : ℝ) / r₁, div_pos r.2 r₁.2⟩ with hs
    have hsr : ∀ y : X, s • r₁ • y = r • y := fun y => by
      rw [smul_smul]; congr 1; exact Subtype.ext (div_mul_cancel₀ _ r₁.2.ne')
    have h5 : ∀ᶠ y in 𝓝 y₀, r • y ∈ e₁.source ∧ e₁ (r • y) = (s : ℝ) • e₁ (r₁ • y) := by
      filter_upwards [(hcont r₁).eventually hloc] with y hy
      have := hy s hr
      rwa [hsr] at this
    have h6 : r • y₀ ∈ e₁.source := h5.self_of_nhds.1
    constructor
    · intro hp e' he' h'
      obtain ⟨T, hT⟩ := hp e₁ he₁ h6
      obtain ⟨T', hT'⟩ := transition_linear (A := A) he' he₁ h' (mem_chart_source (PeriodSpace d)
          (r₁ • y₀))
      refine ⟨T.comp ((s : ℝ) • T'), ?_⟩
      filter_upwards [hT, h5, (hcont r₁).eventually hT'] with y k1 k2 k3
      rw [k1, k2.2, k3]; rfl
    · intro hp e' he' h'
      obtain ⟨T, hT⟩ := hp e₁ he₁ (mem_chart_source (PeriodSpace d) (r₁ • y₀))
      obtain ⟨T', hT'⟩ := transition_linear (A := A) he' he₁ h' h6
      refine ⟨T.comp ((s : ℝ)⁻¹ • T'), ?_⟩
      filter_upwards [hT, h5, (hcont r).eventually hT'] with y k1 k2 k3
      rw [k1]
      show T (e₁ (r₁ • y)) = T ((s : ℝ)⁻¹ • T' (e' (r • y)))
      rw [← k3, k2.2, smul_smul, inv_mul_cancel₀ s.2.ne', one_smul]
  have hcl : IsClopen {r | Pr r} := by
    constructor
    · refine ⟨isOpen_iff_mem_nhds.2 fun r₁ hr₁ => ?_⟩
      filter_upwards [key r₁] with r hr h using hr₁ (hr.1 h)
    · refine isOpen_iff_mem_nhds.2 fun r₁ hr₁ => ?_
      filter_upwards [key r₁] with r hr using hr.2 hr₁
  have hpc : PreconnectedSpace {r : ℝ // 0 < r} :=
    Subtype.preconnectedSpace (isPreconnected_Ioi (a := (0 : ℝ)))
  have h := mem_univ r
  rw [← hcl.eq_univ ⟨1, h1⟩] at h
  exact h

/-- **the zeros of a quadratic polynomial in one period chart that are limits of non-zeros are
null** (tex 5368–5373) -/
theorem chart_polyZero_null [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    [hP : IsIntegralPeriodManifold d X A] (μ : Measure (unitAreaLocus A))
    (hμ : IsAffineInvariantMeasure d A μ) {e : OpenPartialHomeomorph X (PeriodSpace d)}
    (he : e ∈ atlas (PeriodSpace d) X) {U : Set X} (hU : IsOpen U) (hUe : U ⊆ e.source)
    {Q : PeriodSpace d → ℝ} (hQ : IsPolyFun Q) (hQ2 : ∀ (r : ℝ) w, Q (r • w) = r ^ 2 * Q w) :
    μ {z | z ∈ μ.support ∧ (z : X) ∈ U ∧ Q (e z) = 0 ∧
      z ∈ closure {y | y ∈ μ.support ∧ (y : X) ∈ U ∧ Q (e y) ≠ 0}} = 0 := by
  have hCone : IsQuadraticConeScaling A := hP.isQuadraticConeScaling
  have hcs : ContinuousSMul {r : ℝ // 0 < r} X := hCone.continuousSMul
  refine measure_null_of_locally_null _ fun z₀ hz₀ => ?_
  have hz₀e : (z₀ : X) ∈ e.source := hUe hz₀.2.1
  -- a small neighbourhood on the unit area locus
  let V : Set (unitAreaLocus A) := Subtype.val ⁻¹' U
  have hV : IsOpen V := hU.preimage continuous_subtypeVal
  let nrm : X → {r : ℝ // 0 < r} × unitAreaLocus A := (radialConeHomeomorph A).symm
  have hnc : Continuous nrm := (radialConeHomeomorph A).symm.continuous
  have hnr : ∀ x : X, (nrm x).1 • ((nrm x).2 : X) = x := (radialConeHomeomorph A).apply_symm_apply
  have hnl : ∀ (r : {r : ℝ // 0 < r}) (y : unitAreaLocus A), nrm (r • (y : X)) = (r, y) :=
    fun r y => (radialConeHomeomorph A).symm_apply_apply (r, y)
  have hns : ∀ (r : {r : ℝ // 0 < r}) (x : X), nrm (r • x) = (r * (nrm x).1, (nrm x).2) := by
    intro r x
    conv_lhs => rw [← hnr x, smul_smul]
    exact hnl _ _
  let O : Set X := {x | (nrm x).2 ∈ V}
  let Φ : X → ℝ := fun x => ((nrm x).1 : ℝ) ^ 2 * Q (e (nrm x).2)
  have hn1 : ∀ y : unitAreaLocus A, nrm (y : X) = (1, y) := fun y => by
    have := hnl 1 y; rwa [one_smul] at this
  have hΦ1 : ∀ y : unitAreaLocus A, Φ (y : X) = Q (e y) := fun y => by
    simp only [Φ, hn1]; simp
  have hO1 : ∀ y : unitAreaLocus A, (y : X) ∈ O ↔ (y : X) ∈ U := fun y => by
    show (nrm (y : X)).2 ∈ V ↔ _
    rw [hn1]; rfl
  have hmain := measure_polyZero_null (A := A) μ hμ O (fun r x hx => by
      show (nrm (r • x)).2 ∈ V; rw [hns]; exact hx) Φ (fun r x _ => by
      simp only [Φ, hns]
      show ((r : ℝ) * ((nrm x).1 : ℝ)) ^ 2 * _ = _
      ring) (by
    intro x hx e' he' hxe'
    -- `x = r₀ • y₀`
    set r₀ := (nrm x).1 with hr₀
    set y₀ := (nrm x).2 with hy₀
    have hxr : r₀ • (y₀ : X) = x := hnr x
    have hy₀U : (y₀ : X) ∈ U := hx
    have hy₀e := hUe hy₀U
    obtain ⟨T, hT⟩ := radial_chart (A := A) he hy₀e r₀ e' he' (by rw [hxr]; exact hxe')
    obtain ⟨ε, hε, hloc⟩ := radial_local (A := A) he hy₀e
    have hc1 : Tendsto (fun y : X => r₀⁻¹ • y) (𝓝 x) (𝓝 (y₀ : X)) := by
      have := (continuous_const_smul r₀⁻¹ (T := X)).tendsto x
      have h2 : r₀⁻¹ • x = (y₀ : X) := by rw [← hxr, inv_smul_smul]
      rwa [h2] at this
    have hc2 : Tendsto (fun y : X => ((nrm (r₀⁻¹ • y)).2 : X)) (𝓝 x) (𝓝 (y₀ : X)) := by
      have h1 := ((continuous_subtypeVal.comp (continuous_snd.comp hnc)).tendsto (y₀ : X)).comp hc1
      simp only [Function.comp_def, hn1] at h1
      exact h1
    have hc3 : Tendsto (fun y : X => |((nrm (r₀⁻¹ • y)).1 : ℝ) - 1|) (𝓝 x) (𝓝 0) := by
      have h1 : Continuous fun y : X => |((nrm y).1 : ℝ) - 1| :=
        ((continuous_subtypeVal.comp (continuous_fst.comp hnc)).sub continuous_const).abs
      have h2 := (h1.tendsto (y₀ : X)).comp hc1
      simp only [Function.comp_def, hn1] at h2
      simpa using h2
    refine ⟨{y | Φ y = (r₀ : ℝ) ^ 2 * Q (T (e' y))}, ?_,
      fun w => (r₀ : ℝ) ^ 2 * Q (T w), ?_, fun y hy => hy⟩
    · filter_upwards [hc1.eventually hT, hc2.eventually hloc, hc3.eventually (gt_mem_nhds hε)]
        with y k1 k2 k3
      rw [smul_inv_smul] at k1
      have k4 := (k2 _ k3).2
      rw [hnr (r₀⁻¹ • y)] at k4
      have k5 : nrm y = (r₀ * (nrm (r₀⁻¹ • y)).1, (nrm (r₀⁻¹ • y)).2) := by
        rw [← hns, smul_inv_smul]
      show Φ y = _
      rw [← k1, k4, hQ2]
      simp only [Φ]
      rw [k5]
      show ((r₀ : ℝ) * ((nrm (r₀⁻¹ • y)).1 : ℝ)) ^ 2 * _ = _
      ring
    · obtain ⟨k, L, p, hp⟩ := hQ.comp_linear T
      refine ⟨k, L, MvPolynomial.C ((r₀ : ℝ) ^ 2) * p, fun w => ?_⟩
      rw [map_mul, MvPolynomial.eval_C, ← hp]; rfl)
  simp only [hO1, hΦ1] at hmain
  exact ⟨_, self_mem_nhdsWithin, hmain⟩

end Sat18Cnt
end RationalBilliards
