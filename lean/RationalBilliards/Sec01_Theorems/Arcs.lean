/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec01_Theorems.CircleLimit
import RationalBilliards.Sec01_Theorems.ArcDensity
import RationalBilliards.Sec01_Theorems.HorocycleErgodicity

/-!
# Corollary 1.2 (arcs)

Let `λ` be a probability measure, absolutely continuous with respect to Lebesgue measure, on a
circle arc `{r_θ x₀ : θ ∈ I}` or on a bounded horocycle arc `{u_s x₀ : s ∈ I}`.  Then
`(a_t)_* λ → μ` weakly as `t → ∞`.

Such a measure is the push-forward of `w(θ) dθ` for a non-negative integrable density `w` on the
interval `I = [α, β]` with integral one, and `∫ φ d(a_t)_* λ = ∫_α^β w(θ) φ(a_t r_θ x₀) dθ`.
For a circle arc the interval of angles has length at most `2π`.

* `arc_limit_circle`: circle arcs, **proved** from Theorem 1.1 as in Section 2.3 of the paper:
  limits of arc measures are dominated by a multiple of `μ` and are `U`-invariant, and `μ` is
  `U`-ergodic by the Mautner phenomenon.  The paper first treats uniform measures on intervals
  and then approximates by step functions; here the dense class is continuous densities.
* Horocycle arcs are in `Sec01_Theorems/HorocycleArcs.lean`.
-/

open MeasureTheory Filter Topology Set Real BoundedContinuousFunction
open scoped Dynamics ENNReal Manifold MatrixGroups

namespace RationalBilliards

open Dynamics Moduli

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type*} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A]

/-- A `U`-invariant probability measure that is absolutely continuous with respect to an ergodic
affine invariant measure `μ` equals `μ` (Mautner phenomenon). -/
theorem eq_of_horocycle_invariant (μ : Measure (unitAreaLocus A))
    (hμ : IsAffineInvariantMeasure (abelianPeriodDim g m) A μ)
    (herg : ErgodicSMul SL(2, ℝ) (unitAreaLocus A) μ)
    (ν : Measure (unitAreaLocus A)) [IsProbabilityMeasure ν] (hac : ν ≪ μ)
    (hU : ∀ s : ℝ, ν.map (fun y => SL2.uSL s • y) = ν) : ν = μ := by
  have := hμ.isProbabilityMeasure
  have : IsQuadraticConeScaling A := hS.periodManifold.isQuadraticConeScaling
  have : LocallyCompactSpace (unitAreaLocus A) :=
    (isClosed_unitAreaLocus A).isClosedEmbedding_subtypeVal.locallyCompactSpace
  have : TopologicalSpace.MetrizableSpace (unitAreaLocus A) :=
    TopologicalSpace.metrizableSpace_of_t3_secondCountable (unitAreaLocus A)
  have : μ.InnerRegularCompactLTTop := inferInstance
  have := herg
  have : ErgodicSMul horocycleSubgroup (unitAreaLocus A) μ := ergodicSMul_horocycleSubgroup
  have hmeas : ∀ h : SL(2, ℝ), Measurable fun y : unitAreaLocus A => h • y := fun h =>
    (continuous_const_smul h).measurable
  have hinv : ∀ h ∈ horocycleSubgroup, ν.map (fun y => h • y) = ν := by
    intro h hh
    induction hh using Subgroup.closure_induction with
    | mem x hx =>
      obtain ⟨s, rfl⟩ := hx
      exact hU s
    | one => simp
    | mul x y _ _ hx hy =>
      have : (fun z : unitAreaLocus A => (x * y) • z) = (fun z => x • z) ∘ fun z => y • z := by
        ext z
        simp [mul_smul]
      rw [this, ← Measure.map_map (hmeas x) (hmeas y), hy, hx]
    | inv x _ hx =>
      have h1 : (ν.map fun z => x • z).map (fun z => x⁻¹ • z) = ν := by
        rw [Measure.map_map (hmeas _) (hmeas _)]
        have : ((fun z : unitAreaLocus A => x⁻¹ • z) ∘ fun z => x • z) = id := by
          ext z
          simp
        rw [this, Measure.map_id]
      rw [hx] at h1
      exact h1
  exact eq_of_absolutelyContinuous_of_ergodicSMul (G := horocycleSubgroup)
    (fun h => hinv h.1 h.2) hac

/-- The circle-arc limit for a continuous compactly supported density on one period. -/
theorem arc_core (hg : 2 ≤ g) (hκ : ∀ i, 1 ≤ κ i) (x₀ : unitAreaLocus A)
    (μ : Measure (unitAreaLocus A)) (hμ : IsAffineInvariantMeasure (abelianPeriodDim g m) A μ)
    (herg : ErgodicSMul SL(2, ℝ) (unitAreaLocus A) μ)
    (hsupp : μ.support = closure (MulAction.orbit SL(2, ℝ) x₀))
    (H18 : ∃ 𝔐 : SurfaceModel g κ A,
      𝔐.CoverFacts ∧ backward_moment_criterionStatement hg hκ 𝔐 x₀ μ)
    {gd : ℝ → ℝ} (hgd : Continuous gd) (hgc : HasCompactSupport gd) (hg0 : ∀ θ, 0 ≤ gd θ)
    (α : ℝ) (φ : unitAreaLocus A →ᵇ ℝ) :
    Tendsto (fun t : ℝ => ∫ θ in α..α + 2 * π, gd θ * φ ((SL2.aSL t * SL2.rSL θ) • x₀)) atTop
      (𝓝 ((∫ θ in α..α + 2 * π, gd θ) * ∫ x, φ x ∂μ)) := by
  have hle : α ≤ α + 2 * π := by linarith [Real.pi_pos]
  set mg := ∫ θ in α..α + 2 * π, gd θ with hmg
  have hmg0 : 0 ≤ mg := intervalIntegral.integral_nonneg hle fun θ _ => hg0 θ
  rcases hmg0.eq_or_lt with hzero | hpos
  · -- zero mass: all integrals vanish
    have hall : ∀ t : ℝ, ∫ θ in α..α + 2 * π, gd θ * φ ((SL2.aSL t * SL2.rSL θ) • x₀) = 0 := by
      intro t
      have hc : Continuous fun θ : ℝ => gd θ * φ ((SL2.aSL t * SL2.rSL θ) • x₀) :=
        hgd.mul (φ.continuous.comp (continuous_circle t x₀))
      have h1 : |∫ θ in α..α + 2 * π, gd θ * φ ((SL2.aSL t * SL2.rSL θ) • x₀)| ≤
          ∫ θ in α..α + 2 * π, gd θ * ‖φ‖ := by
        calc |∫ θ in α..α + 2 * π, gd θ * φ ((SL2.aSL t * SL2.rSL θ) • x₀)|
            ≤ ∫ θ in α..α + 2 * π, |gd θ * φ ((SL2.aSL t * SL2.rSL θ) • x₀)| :=
              intervalIntegral.abs_integral_le_integral_abs hle
          _ ≤ ∫ θ in α..α + 2 * π, gd θ * ‖φ‖ := by
              refine intervalIntegral.integral_mono_on hle (hc.abs.intervalIntegrable _ _)
                ((hgd.mul continuous_const).intervalIntegrable _ _) fun θ _ => ?_
              rw [abs_mul, abs_of_nonneg (hg0 θ)]
              exact mul_le_mul_of_nonneg_left (φ.norm_coe_le_norm _) (hg0 θ)
      rw [intervalIntegral.integral_mul_const, ← hmg, ← hzero, zero_mul] at h1
      exact abs_eq_zero.1 (le_antisymm h1 (abs_nonneg _))
    simp only [hall, ← hzero, zero_mul]
    exact tendsto_const_nhds
  · obtain ⟨𝔐, hcov, -⟩ := id H18
    have := isProbabilityMeasure_densityMeasure hgd hg0 α hpos
    obtain ⟨G₀, hG₀⟩ : ∃ G₀ : ℝ, ∀ θ, gd θ ≤ G₀ := by
      obtain ⟨C, hC⟩ := hgc.exists_bound_of_continuous hgd
      exact ⟨C, fun θ => (le_abs_self _).trans (by simpa using hC θ)⟩
    have hC : (ENNReal.ofReal mg)⁻¹ * ENNReal.ofReal G₀ ≠ ∞ :=
      ENNReal.mul_ne_top (ENNReal.inv_ne_top.2 (by simpa using hpos)) ENNReal.ofReal_ne_top
    have h := tendsto_arcProb x₀ ⟨μ, hμ.isProbabilityMeasure⟩
      (tendsto_circleProb hg hκ x₀ μ hμ herg hsupp H18)
      (exists_tight_circleMeasure (𝔐.isRegularHeight_height hg hκ (Or.inl rfl)) x₀)
      (fun ν hν hac hU => eq_of_horocycle_invariant μ hμ herg ν hac hU)
      (densityMeasure gd α) hC (densityMeasure_le α hG₀)
      (translationContinuous_densityMeasure hgd hg0 α hgc hpos)
    have h2 := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 h φ
    have hrw : ∀ t : ℝ, ∫ y, φ y ∂((arcProb (densityMeasure gd α) t x₀ :
        ProbabilityMeasure (unitAreaLocus A)) : Measure (unitAreaLocus A)) =
        mg⁻¹ * ∫ θ in α..α + 2 * π, gd θ * φ ((SL2.aSL t * SL2.rSL θ) • x₀) := fun t => by
      rw [integral_arcProb, integral_densityMeasure hgd hg0 α]
    simp only [hrw] at h2
    have h3 := h2.const_mul mg
    have hsimp : ∀ I : ℝ, mg * (mg⁻¹ * I) = I := fun I => by field_simp
    simp only [hsimp] at h3
    exact h3

/-- The circle-arc limit for a non-negative integrable density of arbitrary mass on an interval
of angles of length at most `2π`. -/
theorem arc_limit_circle_mass (hg : 2 ≤ g) (hκ : ∀ i, 1 ≤ κ i) (x₀ : unitAreaLocus A)
    (μ : Measure (unitAreaLocus A)) (hμ : IsAffineInvariantMeasure (abelianPeriodDim g m) A μ)
    (herg : ErgodicSMul SL(2, ℝ) (unitAreaLocus A) μ)
    (hsupp : μ.support = closure (MulAction.orbit SL(2, ℝ) x₀))
    (H18 : ∃ 𝔐 : SurfaceModel g κ A,
      𝔐.CoverFacts ∧ backward_moment_criterionStatement hg hκ 𝔐 x₀ μ)
    {α β : ℝ} (hαβ : α < β) (hβ : β ≤ α + 2 * π) (w : ℝ → ℝ) (hw0 : ∀ θ, 0 ≤ w θ)
    (hwi : IntervalIntegrable w volume α β) (φ : unitAreaLocus A →ᵇ ℝ) :
    Tendsto (fun t : ℝ => ∫ θ in α..β, w θ * φ ((SL2.aSL t * SL2.rSL θ) • x₀)) atTop
      (𝓝 ((∫ θ in α..β, w θ) * ∫ x, φ x ∂μ)) := by
  have := hμ.isProbabilityMeasure
  have hle : α ≤ α + 2 * π := by linarith [Real.pi_pos]
  set J : Set ℝ := Ioc α (α + 2 * π) with hJ
  set V : ℝ → ℝ := (Ioc α β).indicator w with hV
  have hV0 : ∀ θ, 0 ≤ V θ := fun θ => indicator_nonneg (fun θ _ => hw0 θ) θ
  have hVi : Integrable V volume :=
    (integrable_indicator_iff measurableSet_Ioc).2
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hαβ.le).1 hwi)
  have hsub : Ioc α β ⊆ J := Ioc_subset_Ioc_right hβ
  -- integrals against `w` on `[α, β]` are integrals against `V` on the period
  have hwV : ∀ ψ : ℝ → ℝ, ∫ θ in α..β, w θ * ψ θ = ∫ θ in J, V θ * ψ θ := by
    intro ψ
    rw [intervalIntegral.integral_of_le hαβ.le]
    have : (fun θ => V θ * ψ θ) = (Ioc α β).indicator fun θ => w θ * ψ θ := by
      ext θ
      by_cases hθ : θ ∈ Ioc α β <;> simp [hV, hθ]
    rw [this, setIntegral_indicator measurableSet_Ioc, inter_eq_self_of_subset_right hsub]
  set Φ : ℝ := ∫ x, φ x ∂μ with hΦ
  have hΦle : |Φ| ≤ ‖φ‖ := by
    have := φ.norm_integral_le_norm μ
    simpa [Real.norm_eq_abs] using this
  rw [Metric.tendsto_atTop]
  intro ε hε
  set η : ℝ := ε / (3 * (‖φ‖ + 1)) with hη
  have hnφ : 0 ≤ ‖φ‖ := norm_nonneg _
  have hηpos : 0 < η := by positivity
  have hηφ : ‖φ‖ * η < ε / 3 := by
    rw [hη, mul_div_assoc', div_lt_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  obtain ⟨gd₀, hgd₀c, hgd₀η, hgd₀cont, -⟩ := hVi.exists_hasCompactSupport_integral_sub_le hηpos
  set gd : ℝ → ℝ := fun θ => max (gd₀ θ) 0 with hgd
  have hgdcont : Continuous gd := hgd₀cont.max continuous_const
  have hgdc : HasCompactSupport gd := hgd₀c.comp_left (g := fun y : ℝ => max y 0) (by simp)
  have hgd0 : ∀ θ, 0 ≤ gd θ := fun θ => le_max_right _ _
  have hgdi : Integrable gd volume := hgdcont.integrable_of_hasCompactSupport hgdc
  have hpt : ∀ θ, |V θ - gd θ| ≤ ‖V θ - gd₀ θ‖ := by
    intro θ
    rw [Real.norm_eq_abs, hgd]
    rcases le_total 0 (gd₀ θ) with h | h
    · simp [max_eq_left h]
    · simp only [max_eq_right h, sub_zero]
      rw [abs_of_nonneg (hV0 θ)]
      exact (le_abs_self _).trans' (by linarith)
  have hdiff : ∫ θ, |V θ - gd θ| ≤ η := by
    refine le_trans (integral_mono (hVi.sub hgdi).abs ?_ hpt) hgd₀η
    exact (hVi.sub (hgd₀cont.integrable_of_hasCompactSupport hgd₀c)).norm
  have hdiffJ : ∫ θ in J, |V θ - gd θ| ≤ η :=
    le_trans (setIntegral_le_integral (hVi.sub hgdi).abs (Eventually.of_forall fun θ =>
      abs_nonneg _)) hdiff
  set mg := ∫ θ in α..α + 2 * π, gd θ with hmg
  -- the mass of `gd` on the period is close to one
  set M : ℝ := ∫ θ in α..β, w θ with hM
  have hmass : |mg - M| ≤ η := by
    have h1 : M = ∫ θ in J, V θ := by
      have := hwV fun _ => 1
      simpa using this
    rw [hmg, intervalIntegral.integral_of_le hle, h1, ← integral_sub hgdi.integrableOn
      hVi.integrableOn]
    calc |∫ θ in J, (gd θ - V θ)| ≤ ∫ θ in J, |gd θ - V θ| := abs_integral_le_integral_abs
      _ = ∫ θ in J, |V θ - gd θ| := by simp only [abs_sub_comm]
      _ ≤ η := hdiffJ
  have hcore := arc_core hg hκ x₀ μ hμ herg hsupp H18 hgdcont hgdc hgd0 α φ
  obtain ⟨T, hT⟩ := Metric.tendsto_atTop.1 hcore (ε / 3) (by positivity)
  refine ⟨T, fun t ht => ?_⟩
  set ψ : ℝ → ℝ := fun θ => φ ((SL2.aSL t * SL2.rSL θ) • x₀) with hψ
  have hψc : Continuous ψ := φ.continuous.comp (continuous_circle t x₀)
  have hψb : ∀ θ, |ψ θ| ≤ ‖φ‖ := fun θ => φ.norm_coe_le_norm _
  have hψm : AEStronglyMeasurable ψ (volume.restrict J) := hψc.aestronglyMeasurable
  have hVψ : IntegrableOn (fun θ => V θ * ψ θ) J :=
    (hVi.integrableOn.mul_bdd hψm (Eventually.of_forall fun θ => by
      simpa [Real.norm_eq_abs] using hψb θ) : Integrable (fun θ => V θ * ψ θ) (volume.restrict J))
  have hgψ : IntegrableOn (fun θ => gd θ * ψ θ) J :=
    (hgdi.integrableOn.mul_bdd hψm (Eventually.of_forall fun θ => by
      simpa [Real.norm_eq_abs] using hψb θ) : Integrable (fun θ => gd θ * ψ θ) (volume.restrict J))
  have hA : |(∫ θ in α..β, w θ * ψ θ) - ∫ θ in α..α + 2 * π, gd θ * ψ θ| ≤ ‖φ‖ * η := by
    rw [hwV ψ, intervalIntegral.integral_of_le hle, ← integral_sub hVψ hgψ]
    calc |∫ θ in J, (V θ * ψ θ - gd θ * ψ θ)| ≤ ∫ θ in J, |V θ * ψ θ - gd θ * ψ θ| :=
          abs_integral_le_integral_abs
      _ ≤ ∫ θ in J, ‖φ‖ * |V θ - gd θ| := by
          refine integral_mono (hVψ.sub hgψ).abs
            ((hVi.sub hgdi).abs.integrableOn.const_mul _) fun θ => ?_
          have : V θ * ψ θ - gd θ * ψ θ = (V θ - gd θ) * ψ θ := by ring
          rw [this, abs_mul, mul_comm]
          exact mul_le_mul_of_nonneg_right (hψb θ) (abs_nonneg _)
      _ = ‖φ‖ * ∫ θ in J, |V θ - gd θ| := integral_const_mul _ _
      _ ≤ ‖φ‖ * η := mul_le_mul_of_nonneg_left hdiffJ hnφ
  have hBc : |(∫ θ in α..α + 2 * π, gd θ * ψ θ) - mg * Φ| < ε / 3 := by
    have := hT t ht
    rwa [Real.dist_eq] at this
  have hCc : |mg * Φ - M * Φ| ≤ ‖φ‖ * η := by
    have : mg * Φ - M * Φ = (mg - M) * Φ := by ring
    rw [this, abs_mul, mul_comm]
    exact mul_le_mul hΦle hmass (abs_nonneg _) hnφ
  rw [Real.dist_eq]
  calc |(∫ θ in α..β, w θ * ψ θ) - M * Φ|
      = |((∫ θ in α..β, w θ * ψ θ) - ∫ θ in α..α + 2 * π, gd θ * ψ θ) +
          ((∫ θ in α..α + 2 * π, gd θ * ψ θ) - mg * Φ) + (mg * Φ - M * Φ)| := by ring_nf
    _ ≤ |(∫ θ in α..β, w θ * ψ θ) - ∫ θ in α..α + 2 * π, gd θ * ψ θ| +
          |(∫ θ in α..α + 2 * π, gd θ * ψ θ) - mg * Φ| + |mg * Φ - M * Φ| := abs_add_three _ _ _
    _ < ε := by linarith

/-- **Corollary 1.2, circle arcs.** Let `w ≥ 0` be an integrable density with integral one on an
interval of angles `[α, β]` of length at most `2π`. Then `∫_α^β w(θ) φ(a_t r_θ x₀) dθ → ∫ φ dμ` for
every bounded continuous `φ`. `H18`: Theorem 1.10 for some surface model (which is proved:
`Main.lean`). -/
theorem arc_limit_circle (hg : 2 ≤ g) (hκ : ∀ i, 1 ≤ κ i) (x₀ : unitAreaLocus A)
    (μ : Measure (unitAreaLocus A)) (hμ : IsAffineInvariantMeasure (abelianPeriodDim g m) A μ)
    (herg : ErgodicSMul SL(2, ℝ) (unitAreaLocus A) μ)
    (hsupp : μ.support = closure (MulAction.orbit SL(2, ℝ) x₀))
    (H18 : ∃ 𝔐 : SurfaceModel g κ A,
      𝔐.CoverFacts ∧ backward_moment_criterionStatement hg hκ 𝔐 x₀ μ)
    {α β : ℝ} (hαβ : α < β) (hβ : β ≤ α + 2 * π) (w : ℝ → ℝ) (hw0 : ∀ θ, 0 ≤ w θ)
    (hwi : IntervalIntegrable w volume α β) (hw1 : ∫ θ in α..β, w θ = 1)
    (φ : unitAreaLocus A →ᵇ ℝ) :
    Tendsto (fun t : ℝ => ∫ θ in α..β, w θ * φ ((SL2.aSL t * SL2.rSL θ) • x₀)) atTop
      (𝓝 (∫ x, φ x ∂μ)) := by
  have h := arc_limit_circle_mass hg hκ x₀ μ hμ herg hsupp H18 hαβ hβ w hw0 hwi φ
  rwa [hw1, one_mul] at h

end RationalBilliards
