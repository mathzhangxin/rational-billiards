/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec01_Theorems.CirclesIntrinsic
import RationalBilliards.Sec14_Billiards.StatementsFromCover

/-!
# Corollary 1.2 and Theorem 1.10 on the source `M̃/Γ` of the immersion into the level cover

"We always regard `M` as the source of its proper immersion into the stratum" (tex 227–228).
`M̃/Γ` (`CoverProper.OrbitSp`) is the source of the immersion of the orbit closure into the finite
level cover of the stratum, a finite cover of `M` (tex 752–754).
`Sec01_Theorems/CirclesIntrinsic.lean` has
Theorem 1.1 for functions on `M̃/Γ`.  Here the other two statements of the introduction that speak
of `M`, for `M̃/Γ`; for `M` itself see `Sec01_Theorems/SourceOfImmersion.lean`:

* `limit_lift`: weak convergence of the images of one probability measure under a family of maps
  lifts along a closed map that is injective over almost every point of the limit;
* `arcs_intrinsic`: Corollary 1.2 for functions on `M̃/Γ`, circle arcs and horocycle arcs;
* `measure_lift_unique`: a probability measure on `M̃/Γ` with image `μ` is the lift of `μ`; so
  Theorem 1.10 for measures on `M̃/Γ` follows from the one for their images.

No `sorry`, no axiom of its own.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal MatrixGroups BoundedContinuousFunction

namespace RationalBilliards
namespace Sat20

open Sat8

section Lift

variable {Y N T : Type*} [TopologicalSpace Y] [TopologicalSpace.PseudoMetrizableSpace Y]
  [MeasurableSpace Y] [BorelSpace Y] [TopologicalSpace N] [MeasurableSpace N] [BorelSpace N]
  [MeasurableSpace T]

/-- **weak convergence of images lifts** along a closed map `j : N → Y` that is injective over
almost every point of the limit `μ`; `s` is a Borel section -/
theorem limit_lift {j : N → Y} (hj : Continuous j) (hcl : IsClosedMap j) {μ : Measure Y}
    [hμ : IsProbabilityMeasure μ] {U : Measure T} [hU : IsProbabilityMeasure U] {c : ℝ → T → N}
    (hc : ∀ t, Measurable (c t)) {s : Y → N} (hs : Measurable s) (hjs : ∀ᵐ y ∂μ, j (s y) = y)
    (hinj : ∀ᵐ y ∂μ, ∀ n n', j n = y → j n' = y → n = n')
    (h : ∀ φ : Y →ᵇ ℝ, Tendsto (fun t => ∫ θ, φ (j (c t θ)) ∂U) atTop (𝓝 (∫ y, φ y ∂μ)))
    (φ : N →ᵇ ℝ) : Tendsto (fun t => ∫ θ, φ (c t θ) ∂U) atTop (𝓝 (∫ y, φ (s y) ∂μ)) := by
  let μ' : ProbabilityMeasure Y := ⟨μ, hμ⟩
  let ms : ℝ → ProbabilityMeasure N := fun t =>
    ⟨U.map (c t), (Measure.isProbabilityMeasure_map_iff (hc t).aemeasurable).2 hU⟩
  let m : ProbabilityMeasure N :=
    ⟨μ.map s, (Measure.isProbabilityMeasure_map_iff hs.aemeasurable).2 hμ⟩
  have hmj : (μ.map s).map j = μ := by
    rw [Measure.map_map hj.measurable hs]
    conv_rhs => rw [← Measure.map_id (μ := μ)]
    exact Measure.map_congr hjs
  have h1 : Tendsto ms atTop (𝓝 m) := by
    refine tendsto_of_isClosedMap hj hcl (by
      change ∀ᵐ y ∂((μ.map s).map j), _; rw [hmj]; exact hinj) ?_
    refine ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.2 fun ψ => ?_
    have e1 : ∀ t, ∫ y, ψ y ∂((U.map (c t)).map j) = ∫ θ, ψ (j (c t θ)) ∂U := fun t => by
      rw [Measure.map_map hj.measurable (hc t)]
      exact integral_map (hj.measurable.comp (hc t)).aemeasurable
        ψ.continuous.aestronglyMeasurable
    have e2 : ∫ y, ψ y ∂((μ.map s).map j) = ∫ y, ψ y ∂μ := by rw [hmj]
    change Tendsto (fun t => ∫ y, ψ y ∂((U.map (c t)).map j)) atTop
      (𝓝 (∫ y, ψ y ∂((μ.map s).map j)))
    simp only [e1, e2]
    exact h ψ
  have h2 := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 h1 φ
  have h3 : ∫ n, φ n ∂(μ.map s) = ∫ y, φ (s y) ∂μ :=
    integral_map hs.aemeasurable φ.continuous.aestronglyMeasurable
  have h4 : ∀ t, ∫ n, φ n ∂(U.map (c t)) = ∫ θ, φ (c t θ) ∂U := fun t =>
    integral_map (hc t).aemeasurable φ.continuous.aestronglyMeasurable
  change Tendsto (fun t => ∫ n, φ n ∂(U.map (c t))) atTop (𝓝 (∫ n, φ n ∂(μ.map s))) at h2
  simpa only [h3, h4] using h2

omit [TopologicalSpace.PseudoMetrizableSpace Y] in
/-- **a measure on the source with image `μ` is the lift of `μ`** -/
theorem measure_lift_unique {j : N → Y} (hj : Continuous j) {μ : Measure Y} {s : Y → N}
    (hs : Measurable s) (hjs : ∀ᵐ y ∂μ, j (s y) = y)
    (hinj : ∀ᵐ y ∂μ, ∀ n n', j n = y → j n' = y → n = n') {ν : Measure N}
    (h : ν.map j = μ) : ν = μ.map s := by
  have h1 : ∀ᵐ n ∂ν, (s ∘ j) n = id n := by
    rw [← h] at hjs hinj
    filter_upwards [ae_of_ae_map hj.measurable.aemeasurable hjs,
      ae_of_ae_map hj.measurable.aemeasurable hinj] with n a1 a2
    exact a2 _ _ a1 rfl
  rw [← h, Measure.map_map hs hj.measurable, Measure.map_congr h1, Measure.map_id]

end Lift

/-! ### The source over the level cover -/

open Dynamics Moduli Thm18 CoverProper

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)}

/-- almost every point has one branch -/
lemma single_branch (G : Cover (g := g) (κ := κ) μ) :
    ∀ᵐ y ∂μ, ∀ n n' : OrbitSp G, prQ G n = y → prQ G n' = y → n = n' := by
  filter_upwards [G.ae_single] with x hx n n'
  induction n using Quotient.inductionOn with
  | h p =>
    induction n' using Quotient.inductionOn with
    | h p' =>
      intro h1 h2
      obtain ⟨γ, hγ⟩ := hx p p' h1 h2
      exact Quotient.sound (MulAction.orbitRel_apply.2 ⟨γ⁻¹, by
        change γ⁻¹ • p' = p
        rw [← hγ, inv_smul_smul]⟩)

lemma prQ_sec (G : Cover (g := g) (κ := κ) μ) :
    ∀ᵐ y ∂μ, prQ G (Quotient.mk _ (G.sec y)) = y := by
  filter_upwards [Measure.support_mem_ae (μ := μ)] with x hx
  exact G.pr_sec x hx

/-- **arcs on `M̃/Γ`** (tex 246–252): if the averages with the density `w` over
the arc `k` (`k = r` or `k = u`) through `x₀ = pr p₀` converge downstairs, they converge for the
bounded continuous functions on `M̃/Γ` -/
theorem arcs_intrinsic (G : Cover (g := g) (κ := κ) μ) (hG : Sat7.ProperMod G)
    [IsProbabilityMeasure μ] (p₀ : G.Mt) {k : ℝ → SL(2, ℝ)} (hk : Continuous k) {α β : ℝ}
    (hαβ : α < β) {w : ℝ → ℝ} (hw0 : ∀ s, 0 ≤ w s) (hwi : IntervalIntegrable w volume α β)
    (hw1 : ∫ s in α..β, w s = 1)
    (h : ∀ φ : unitAreaLocus A →ᵇ ℝ, Tendsto (fun t : ℝ => ∫ s in α..β,
      w s * φ ((SL2.aSL t * k s) • G.pr p₀)) atTop (𝓝 (∫ y, φ y ∂μ)))
    (φ : OrbitSp G →ᵇ ℝ) :
    Tendsto (fun t : ℝ => ∫ s in α..β, w s * φ (Quotient.mk _ ((SL2.aSL t * k s) • p₀))) atTop
      (𝓝 (∫ x, φ (Quotient.mk _ (G.sec x)) ∂μ)) := by
  let _ : MeasurableSpace (OrbitSp G) := borel _
  have _ : BorelSpace (OrbitSp G) := ⟨rfl⟩
  have hmk : Continuous (Quotient.mk (MulAction.orbitRel G.Γ G.Mt)) := continuous_quotient_mk'
  have hwi' : IntegrableOn w (Ioc α β) volume := (intervalIntegrable_iff_integrableOn_Ioc_of_le
    hαβ.le).1 hwi
  -- the probability measure with density `w`
  let U : Measure ℝ := (volume.restrict (Ioc α β)).withDensity fun s => ENNReal.ofReal (w s)
  have hUint : ∀ f : ℝ → ℝ, ∫ s, f s ∂U = ∫ s in α..β, w s * f s := fun f => by
    have h1 : AEMeasurable (fun s => (w s).toNNReal) (volume.restrict (Ioc α β)) :=
      hwi'.aestronglyMeasurable.aemeasurable.real_toNNReal
    have h2 := integral_withDensity_eq_integral_smul₀ (μ := volume.restrict (Ioc α β)) h1 f
    rw [intervalIntegral.integral_of_le hαβ.le]
    refine h2.trans (integral_congr_ae (Eventually.of_forall fun s => ?_))
    change ((w s).toNNReal : ℝ) • f s = _
    rw [Real.coe_toNNReal _ (hw0 s), smul_eq_mul]
  have hU : IsProbabilityMeasure U := by
    constructor
    have h1 : ∫⁻ s in Ioc α β, ENNReal.ofReal (w s) = 1 := by
      rw [← ofReal_integral_eq_lintegral_ofReal hwi' (Eventually.of_forall hw0),
        ← intervalIntegral.integral_of_le hαβ.le, hw1, ENNReal.ofReal_one]
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, h1]
  have h1 := limit_lift (U := U) (μ := μ) (continuous_prQ G) (isClosedMap_prQ G hG)
    (c := fun t s => Quotient.mk _ ((SL2.aSL t * k s) • p₀)) (fun t => (hmk.comp (G.act_cont.comp
      ((continuous_const.mul hk).prodMk continuous_const))).measurable)
    (s := fun x => Quotient.mk _ (G.sec x)) (hmk.measurable.comp G.sec_meas) (prQ_sec G)
    (single_branch G) (fun ψ => by
      have h2 : ∀ t s, prQ G (Quotient.mk _ ((SL2.aSL t * k s) • p₀)) =
        (SL2.aSL t * k s) • G.pr p₀ := fun t s => G.pr_smul _ _
      simp only [h2, hUint]; exact h ψ) φ
  simpa only [hUint] using h1

/-- **a probability measure on `M̃/Γ` whose image is `μ` is the lift of `μ`** -/
theorem lift_unique (G : Cover (g := g) (κ := κ) μ) (ν : @Measure (OrbitSp G) (borel _))
    (h : @Measure.map _ _ (borel _) _ (prQ G) ν = μ) :
    ν = @Measure.map _ _ _ (borel _) (fun x => Quotient.mk _ (G.sec x)) μ := by
  let _ : MeasurableSpace (OrbitSp G) := borel _
  have _ : BorelSpace (OrbitSp G) := ⟨rfl⟩
  have hmk : Continuous (Quotient.mk (MulAction.orbitRel G.Γ G.Mt)) := continuous_quotient_mk'
  exact measure_lift_unique (continuous_prQ G) (hmk.measurable.comp G.sec_meas) (prQ_sec G)
    (single_branch G) h

/-! ### Logarithmic averages -/

/-- "A function that converges has the same limit as its logarithmic averages" (tex 351): if
`f(R)/R² → C` then `(1/T) ∫₀ᵀ f(eᵗ) e^{-2t} dt → C` -/
theorem tendsto_log_average {f : ℝ → ℝ} {C : ℝ}
    (hi : ∀ T, IntervalIntegrable (fun t => f (Real.exp t) * Real.exp (-2 * t)) volume 0 T)
    (h : Tendsto (fun R => f R / R ^ 2) atTop (𝓝 C)) :
    Tendsto (fun T : ℝ => T⁻¹ * ∫ t in (0 : ℝ)..T, f (Real.exp t) * Real.exp (-2 * t)) atTop
      (𝓝 C) := by
  set F : ℝ → ℝ := fun t => f (Real.exp t) * Real.exp (-2 * t) with hF
  have h1 : Tendsto F atTop (𝓝 C) := by
    refine (h.comp Real.tendsto_exp_atTop).congr fun t => ?_
    simp only [hF, Function.comp_apply]
    rw [div_eq_mul_inv, ← Real.exp_natCast_mul, ← Real.exp_neg]
    congr 2; push_cast; ring
  rw [Metric.tendsto_atTop] at h1 ⊢
  intro ε hε
  obtain ⟨T₀, hT₀⟩ := h1 (ε / 2) (half_pos hε)
  set T₁ := max T₀ 1
  have hT₁ : 0 < T₁ := one_pos.trans_le (le_max_right _ _)
  set M := |∫ t in (0 : ℝ)..T₁, (F t - C)| with hM
  refine ⟨max T₁ (2 * M / ε + 1), fun T hT => ?_⟩
  have hTT : T₁ ≤ T := (le_max_left _ _).trans hT
  have hTM : 2 * M / ε < T := (lt_add_one _).trans_le ((le_max_right _ _).trans hT)
  have hT0 : 0 < T := hT₁.trans_le hTT
  have hi' : ∀ a b : ℝ, 0 ≤ a → IntervalIntegrable (fun t => F t - C) volume a b := fun a b ha =>
    (((hi a).symm.trans (hi b))).sub intervalIntegrable_const
  have e1 : T⁻¹ * (∫ t in (0 : ℝ)..T, F t) - C = T⁻¹ * ∫ t in (0 : ℝ)..T, (F t - C) := by
    rw [intervalIntegral.integral_sub (hi T) intervalIntegrable_const,
      intervalIntegral.integral_const, smul_eq_mul]
    field_simp; ring
  have e2 := intervalIntegral.integral_add_adjacent_intervals (hi' 0 T₁ le_rfl)
    (hi' T₁ T hT₁.le)
  have e3 : ‖∫ t in T₁..T, (F t - C)‖ ≤ ε / 2 * |T - T₁| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun t ht => ?_
    rw [uIoc_of_le hTT] at ht
    exact (hT₀ t ((le_max_left _ _).trans ht.1.le)).le
  rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 hTT)] at e3
  rw [Real.dist_eq, e1, ← e2, abs_mul, abs_of_pos (inv_pos.2 hT0), inv_mul_lt_iff₀ hT0]
  have e4 := abs_add_le (∫ t in (0 : ℝ)..T₁, (F t - C)) (∫ t in T₁..T, (F t - C))
  rw [div_lt_iff₀ hε] at hTM
  nlinarith

end Sat20
end RationalBilliards
