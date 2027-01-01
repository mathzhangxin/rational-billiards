/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec01_Theorems.Arcs

/-!
# Corollary 1.2 for horocycle arcs

The proof follows Section 2.3 of the paper.  By the exact identity

`a_t u_s = ū_{e^{-2t} s / (1 + s²)} a_{log √(1 + s²)} a_t r_{-arctan s}`  (`SL2.a_mul_u_eq`)

the point `a_t u_s x₀` is obtained from the point `a_t r_{-arctan s} x₀` of a circle arc by a
bounded diagonal element depending on `s` and a lower unipotent element tending to the identity.
We change variables to `θ = -arctan s` (`integral_tan_substitution`), apply the circle-arc case
on each piece of a fine partition of the interval of `s` on which the diagonal factor is nearly
constant, and use the invariance of `μ` under the diagonal group.
-/

open MeasureTheory Filter Topology Set Real BoundedContinuousFunction
open scoped Dynamics ENNReal Manifold MatrixGroups

namespace RationalBilliards

open Dynamics Moduli

/-! ### The substitution `s = -tan θ` -/

section Substitution

variable {a b : ℝ}

private lemma neg_arctan_mem_Ioo (s : ℝ) : -arctan s ∈ Ioo (-(π / 2)) (π / 2) :=
  ⟨by linarith [arctan_lt_pi_div_two s], by linarith [neg_pi_div_two_lt_arctan s]⟩

private lemma Icc_neg_arctan_subset (a b : ℝ) :
    Icc (-arctan b) (-arctan a) ⊆ Ioo (-(π / 2)) (π / 2) := fun θ hθ =>
  ⟨lt_of_lt_of_le (neg_arctan_mem_Ioo b).1 hθ.1, lt_of_le_of_lt hθ.2 (neg_arctan_mem_Ioo a).2⟩

private lemma image_neg_tan (hab : a ≤ b) :
    (fun θ : ℝ => -tan θ) '' Icc (-arctan b) (-arctan a) = Icc a b := by
  ext s
  constructor
  · rintro ⟨θ, hθ, rfl⟩
    have hθ' := Icc_neg_arctan_subset a b hθ
    have h1 : arctan (tan θ) = θ := arctan_tan hθ'.1 hθ'.2
    constructor
    · have : θ ≤ arctan (-a) := by rw [arctan_neg]; exact hθ.2
      rw [← h1] at this
      linarith [arctan_strictMono.le_iff_le.1 this]
    · have : arctan (-b) ≤ θ := by rw [arctan_neg]; exact hθ.1
      rw [← h1] at this
      linarith [arctan_strictMono.le_iff_le.1 this]
  · intro hs
    refine ⟨-arctan s, ⟨?_, ?_⟩, ?_⟩
    · linarith [arctan_strictMono.monotone hs.2]
    · linarith [arctan_strictMono.monotone hs.1]
    · simp [tan_neg, tan_arctan]

private lemma hasDeriv_neg_tan (a b : ℝ) : ∀ θ ∈ Icc (-arctan b) (-arctan a),
    HasDerivWithinAt (fun θ : ℝ => -tan θ) (-(1 / cos θ ^ 2)) (Icc (-arctan b) (-arctan a)) θ :=
  fun θ hθ => ((hasDerivAt_tan (cos_pos_of_mem_Ioo (Icc_neg_arctan_subset a b hθ)).ne').neg
    ).hasDerivWithinAt

private lemma injOn_neg_tan (a b : ℝ) :
    InjOn (fun θ : ℝ => -tan θ) (Icc (-arctan b) (-arctan a)) := fun θ₁ h₁ θ₂ h₂ h =>
  injOn_tan (Icc_neg_arctan_subset a b h₁) (Icc_neg_arctan_subset a b h₂) (neg_injective h)

/-- Change of variables `s = -tan θ`. -/
lemma integral_tan_substitution (hab : a ≤ b) (G : ℝ → ℝ) :
    ∫ s in a..b, G s = ∫ θ in (-arctan b)..(-arctan a), (1 / cos θ ^ 2) * G (-tan θ) := by
  have hθ : -arctan b ≤ -arctan a := by linarith [arctan_strictMono.monotone hab]
  rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hθ,
    ← integral_Icc_eq_integral_Ioc, ← integral_Icc_eq_integral_Ioc, ← image_neg_tan hab,
    integral_image_eq_integral_abs_deriv_smul measurableSet_Icc (hasDeriv_neg_tan a b)
      (injOn_neg_tan a b) G]
  refine setIntegral_congr_fun measurableSet_Icc fun θ _ => ?_
  simp only [abs_neg, smul_eq_mul]
  rw [abs_of_nonneg (by positivity)]

lemma intervalIntegrable_tan_substitution (hab : a ≤ b) {G : ℝ → ℝ}
    (hG : IntervalIntegrable G volume a b) :
    IntervalIntegrable (fun θ => (1 / cos θ ^ 2) * G (-tan θ)) volume (-arctan b) (-arctan a) := by
  have hθ : -arctan b ≤ -arctan a := by linarith [arctan_strictMono.monotone hab]
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le hθ]
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab, ← image_neg_tan hab,
    integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Icc (hasDeriv_neg_tan a b)
      (injOn_neg_tan a b) G] at hG
  refine hG.congr_fun (fun θ _ => ?_) measurableSet_Icc
  simp only [abs_neg, smul_eq_mul]
  rw [abs_of_nonneg (by positivity)]

end Substitution

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type*} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A]

/-- The circle-arc limit in the parameter `s = -tan θ` of the horocycle. -/
theorem arc_limit_tan (hg : 2 ≤ g) (hκ : ∀ i, 1 ≤ κ i) (x₀ : unitAreaLocus A)
    (μ : Measure (unitAreaLocus A)) (hμ : IsAffineInvariantMeasure (abelianPeriodDim g m) A μ)
    (herg : ErgodicSMul SL(2, ℝ) (unitAreaLocus A) μ)
    (hsupp : μ.support = closure (MulAction.orbit SL(2, ℝ) x₀))
    (H18 : ∃ 𝔐 : SurfaceModel g κ A,
      𝔐.CoverFacts ∧ backward_moment_criterionStatement hg hκ 𝔐 x₀ μ)
    {a b : ℝ} (hab : a < b) (w : ℝ → ℝ) (hw0 : ∀ s, 0 ≤ w s)
    (hwi : IntervalIntegrable w volume a b) (f : unitAreaLocus A →ᵇ ℝ) :
    Tendsto (fun t : ℝ => ∫ s in a..b, w s * f ((SL2.aSL t * SL2.rSL (-arctan s)) • x₀)) atTop
      (𝓝 ((∫ s in a..b, w s) * ∫ x, f x ∂μ)) := by
  set wt : ℝ → ℝ := fun θ => (1 / cos θ ^ 2) * w (-tan θ) with hwt
  have hwt0 : ∀ θ, 0 ≤ wt θ := fun θ => mul_nonneg (by positivity) (hw0 _)
  have hθ : -arctan b < -arctan a := by linarith [arctan_strictMono hab]
  have hlen : -arctan a ≤ -arctan b + 2 * π := by
    linarith [(neg_arctan_mem_Ioo a).2, (neg_arctan_mem_Ioo b).1, Real.pi_pos]
  have hwti : IntervalIntegrable wt volume (-arctan b) (-arctan a) :=
    intervalIntegrable_tan_substitution hab.le hwi
  have h := arc_limit_circle_mass hg hκ x₀ μ hμ herg hsupp H18 hθ hlen wt hwt0 hwti f
  have hmass : ∫ θ in (-arctan b)..(-arctan a), wt θ = ∫ s in a..b, w s :=
    (integral_tan_substitution hab.le w).symm
  have hrw : ∀ t : ℝ, ∫ θ in (-arctan b)..(-arctan a),
      wt θ * f ((SL2.aSL t * SL2.rSL θ) • x₀) =
      ∫ s in a..b, w s * f ((SL2.aSL t * SL2.rSL (-arctan s)) • x₀) := by
    intro t
    rw [integral_tan_substitution hab.le
      (fun s => w s * f ((SL2.aSL t * SL2.rSL (-arctan s)) • x₀))]
    have hle : -arctan b ≤ -arctan a := hθ.le
    refine intervalIntegral.integral_congr fun θ hθ' => ?_
    rw [uIcc_of_le hle] at hθ'
    have hθ'' := Icc_neg_arctan_subset a b hθ'
    have h1 : -arctan (-tan θ) = θ := by
      rw [arctan_neg, neg_neg, arctan_tan hθ''.1 hθ''.2]
    simp only [hwt, h1]
    ring
  simp only [hrw, hmass] at h
  exact h

namespace SL2

lemma continuous_ubarSL : Continuous ubarSL := by
  refine Continuous.subtype_mk (continuous_matrix fun i j => ?_) _
  fin_cases i <;> fin_cases j <;> simp [ubar] <;> fun_prop

lemma ubarSL_zero : ubarSL 0 = 1 := by
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;> simp [ubarSL, ubar]

/-- The identity `a_t u_s = ū_{e^{-2t} s/(1+s²)} a_{log √(1+s²)} a_t r_{-arctan s}` in
`SL(2, ℝ)`. -/
lemma aSL_mul_uSL (t s : ℝ) : aSL t * uSL s =
    ubarSL (exp (-2 * t) * s / (1 + s ^ 2)) * aSL (log (sqrt (1 + s ^ 2))) * aSL t *
      rSL (-arctan s) :=
  Subtype.ext (a_mul_u_eq t s)

end SL2

/-- **Corollary 1.2, horocycle arcs.** Let `w ≥ 0` be an integrable density with integral one on a
bounded interval `[α, β]`. Then `∫_α^β w(s) φ(a_t u_s x₀) ds → ∫ φ dμ` for every bounded continuous
`φ`. `H18`: Theorem 1.10 for some surface model (which is proved: `Main.lean`). -/
theorem arc_limit_horocycle (hg : 2 ≤ g) (hκ : ∀ i, 1 ≤ κ i) (x₀ : unitAreaLocus A)
    (μ : Measure (unitAreaLocus A)) (hμ : IsAffineInvariantMeasure (abelianPeriodDim g m) A μ)
    (herg : ErgodicSMul SL(2, ℝ) (unitAreaLocus A) μ)
    (hsupp : μ.support = closure (MulAction.orbit SL(2, ℝ) x₀))
    (H18 : ∃ 𝔐 : SurfaceModel g κ A,
      𝔐.CoverFacts ∧ backward_moment_criterionStatement hg hκ 𝔐 x₀ μ)
    {α β : ℝ} (hαβ : α < β) (w : ℝ → ℝ) (hw0 : ∀ s, 0 ≤ w s)
    (hwi : IntervalIntegrable w volume α β) (hw1 : ∫ s in α..β, w s = 1)
    (φ : unitAreaLocus A →ᵇ ℝ) :
    Tendsto (fun t : ℝ => ∫ s in α..β, w s * φ ((SL2.aSL t * SL2.uSL s) • x₀)) atTop
      (𝓝 (∫ x, φ x ∂μ)) := by
  have hprob := hμ.isProbabilityMeasure
  have : IsQuadraticConeScaling A := hS.periodManifold.isQuadraticConeScaling
  have : LocallyCompactSpace (unitAreaLocus A) :=
    (isClosed_unitAreaLocus A).isClosedEmbedding_subtypeVal.locallyCompactSpace
  have : TopologicalSpace.MetrizableSpace (unitAreaLocus A) :=
    TopologicalSpace.metrizableSpace_of_t3_secondCountable (unitAreaLocus A)
  have : μ.InnerRegularCompactLTTop := inferInstance
  have hinvμ : SMulInvariantMeasure SL(2, ℝ) (unitAreaLocus A) μ := herg.toSMulInvariantMeasure
  set Φ : ℝ := ∫ x, φ x ∂μ with hΦ
  set cf : ℝ → ℝ := fun s => log (sqrt (1 + s ^ 2)) with hcf
  set y : ℝ → ℝ → unitAreaLocus A := fun t s => (SL2.aSL t * SL2.rSL (-arctan s)) • x₀ with hy
  have hcfc : Continuous cf :=
    (continuous_sqrt.comp (by fun_prop)).log fun s => (sqrt_pos.2 (by positivity)).ne'
  have hyc : ∀ t, Continuous (y t) := fun t =>
    (continuous_const.mul (SL2.continuous_rSL.comp continuous_arctan.neg)).smul continuous_const
  have hid : ∀ t s, (SL2.aSL t * SL2.uSL s) • x₀ =
      (SL2.ubarSL (exp (-2 * t) * s / (1 + s ^ 2)) * SL2.aSL (cf s)) • y t s := by
    intro t s
    rw [SL2.aSL_mul_uSL, hy]
    simp only [← mul_smul, mul_assoc]
    rfl
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hnφ : 0 ≤ ‖φ‖ := norm_nonneg φ
  set ε₁ : ℝ := ε / (8 * (‖φ‖ + 1)) with hε₁def
  have hε₁ : 0 < ε₁ := by positivity
  have hε₁' : (2 + 2 * ‖φ‖) * ε₁ < ε := by
    rw [hε₁def, mul_div_assoc', div_lt_iff₀ (by positivity)]
    nlinarith
  -- a compact set carrying most of `μ`, and a cut-off function
  obtain ⟨K₀, -, hK₀, hK₀μ⟩ := MeasurableSet.exists_lt_isCompact_of_ne_top (μ := μ)
    MeasurableSet.univ (measure_ne_top _ _) (r := 1 - ENNReal.ofReal ε₁) (by
      rw [measure_univ]
      exact ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero (by simpa using hε₁))
  obtain ⟨U, hUo, hK₀U, hUc⟩ := exists_isOpen_superset_and_isCompact_closure hK₀
  obtain ⟨χ₀, hχ0, hχ1, hχ01⟩ := exists_continuous_zero_one_of_isClosed hUo.isClosed_compl
    hK₀.isClosed (disjoint_left.2 fun x hxU hxK => hxU (hK₀U hxK))
  let χc : unitAreaLocus A →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun x => 1 - χ₀ x) (continuous_const.sub χ₀.continuous) 1 (fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (by linarith [(hχ01 x).2])]
      linarith [(hχ01 x).1])
  have hχc_apply : ∀ x, χc x = 1 - χ₀ x := fun x => rfl
  have hχc0 : ∀ x, 0 ≤ χc x := fun x => by rw [hχc_apply]; linarith [(hχ01 x).2]
  have hχint : ∫ x, χc x ∂μ < ε₁ := by
    have hK₀m : MeasurableSet K₀ᶜ := hK₀.measurableSet.compl
    have h1 : ∫ x, χc x ∂μ ≤ ∫ x, K₀ᶜ.indicator (fun _ => (1 : ℝ)) x ∂μ := by
      refine integral_mono (χc.integrable μ) ((integrable_const (1 : ℝ)).indicator hK₀m) fun x => ?_
      by_cases hx : x ∈ K₀
      · have : χ₀ x = 1 := hχ1 hx
        simp [hχc_apply, this, hx]
      · have : x ∈ K₀ᶜ := hx
        simp only [indicator_of_mem this, hχc_apply]
        linarith [(hχ01 x).1]
    have h2 : ∫ x, K₀ᶜ.indicator (fun _ => (1 : ℝ)) x ∂μ = μ.real K₀ᶜ := by
      rw [integral_indicator_const _ hK₀m]; simp
    have h3 : μ K₀ᶜ < ENNReal.ofReal ε₁ := by
      rw [measure_compl hK₀.measurableSet (measure_ne_top _ _), measure_univ]
      refine ENNReal.sub_lt_of_lt_add prob_le_one ?_
      rw [add_comm]
      exact ENNReal.lt_add_of_sub_lt_right (Or.inl ENNReal.one_ne_top) hK₀μ
    have h4 : μ.real K₀ᶜ < ε₁ := ENNReal.toReal_lt_of_lt_ofReal h3
    linarith
  -- uniform continuity on the compact set `closure U`
  obtain ⟨C₀, hC₀⟩ : ∃ C₀ : ℝ, ∀ s ∈ Icc α β, |cf s| ≤ C₀ := by
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (hcfc.continuousOn (s := Icc α β))
    exact ⟨C, fun s hs => by simpa using hC s hs⟩
  have hKcc : CompactSpace (closure U) := isCompact_iff_compactSpace.1 hUc
  let H : C((ℝ × ℝ) × closure U, ℝ) :=
    ⟨fun q => φ ((SL2.ubarSL q.1.1 * SL2.aSL q.1.2) • (q.2 : unitAreaLocus A)),
      φ.continuous.comp ((((SL2.continuous_ubarSL.comp (continuous_fst.comp continuous_fst)).mul
        (SL2.continuous_aSL.comp (continuous_snd.comp continuous_fst)))).smul
          (continuous_subtypeVal.comp continuous_snd))⟩
  have hHuc : UniformContinuousOn H.curry (Icc (-1 : ℝ) 1 ×ˢ Icc (-C₀) C₀) :=
    (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous
      H.curry.continuous.continuousOn
  obtain ⟨δ, hδ, hHδ⟩ := Metric.uniformContinuousOn_iff.1 hHuc ε₁ hε₁
  have hunif : ∀ b c c' : ℝ, |b| < min δ 1 → |c| ≤ C₀ → |c'| ≤ C₀ → |c - c'| < δ →
      ∀ x : unitAreaLocus A, |φ ((SL2.ubarSL b * SL2.aSL c) • x) - φ (SL2.aSL c' • x)| ≤
        ε₁ + 2 * ‖φ‖ * χc x := by
    intro b c c' hb hc hc' hcc x
    by_cases hx : x ∈ closure U
    · have hb1 : |b| < 1 := lt_of_lt_of_le hb (min_le_right _ _)
      have hbδ : |b| < δ := lt_of_lt_of_le hb (min_le_left _ _)
      have h1 := hHδ (b, c) ⟨abs_le.1 hb1.le, abs_le.1 hc⟩ (0, c')
        ⟨by constructor <;> norm_num, abs_le.1 hc'⟩ (by
          rw [Prod.dist_eq]
          exact max_lt (by simpa [Real.dist_eq] using hbδ) (by simpa [Real.dist_eq] using hcc))
      have h2 := ContinuousMap.dist_apply_le_dist (f := H.curry (b, c)) (g := H.curry (0, c'))
        (⟨x, hx⟩ : closure U)
      have h3 : |φ ((SL2.ubarSL b * SL2.aSL c) • x) - φ ((SL2.ubarSL 0 * SL2.aSL c') • x)| ≤ ε₁ := by
        simpa [H, Real.dist_eq] using h2.trans h1.le
      rw [SL2.ubarSL_zero, one_mul] at h3
      linarith [mul_nonneg (mul_nonneg two_pos.le hnφ) (hχc0 x)]
    · have hxU : x ∈ Uᶜ := fun h => hx (subset_closure h)
      have hχx : χc x = 1 := by
        have : χ₀ x = 0 := hχ0 hxU
        rw [hχc_apply, this, sub_zero]
      rw [hχx, mul_one]
      calc |φ ((SL2.ubarSL b * SL2.aSL c) • x) - φ (SL2.aSL c' • x)|
          ≤ |φ ((SL2.ubarSL b * SL2.aSL c) • x)| + |φ (SL2.aSL c' • x)| := abs_sub _ _
        _ ≤ ‖φ‖ + ‖φ‖ := add_le_add (φ.norm_coe_le_norm _) (φ.norm_coe_le_norm _)
        _ ≤ ε₁ + 2 * ‖φ‖ := by linarith
  -- a partition of `[α, β]` on which `cf` oscillates less than `δ`
  obtain ⟨δ', hδ', hcfδ⟩ := Metric.uniformContinuousOn_iff.1
    (isCompact_Icc.uniformContinuousOn_of_continuous (hcfc.continuousOn (s := Icc α β))) δ hδ
  obtain ⟨N, hN⟩ := exists_nat_gt ((β - α) / δ')
  have hβα : 0 < β - α := sub_pos.2 hαβ
  have hNpos : (0 : ℝ) < N := lt_trans (by positivity) hN
  have hNne : (N : ℝ) ≠ 0 := hNpos.ne'
  set stepN : ℝ := (β - α) / N with hstep
  have hstep0 : 0 < stepN := by positivity
  have hstepδ : stepN < δ' := by
    rw [hstep, div_lt_iff₀ hNpos]
    rw [div_lt_iff₀ hδ'] at hN
    linarith
  set p : ℕ → ℝ := fun k => α + k * stepN with hp
  have hp0 : p 0 = α := by simp [hp]
  have hpN : p N = β := by
    simp only [hp, hstep]
    field_simp
    ring
  have hpsucc : ∀ k, p (k + 1) = p k + stepN := fun k => by
    simp only [hp]; push_cast; ring
  have hpmono : ∀ k, p k < p (k + 1) := fun k => by rw [hpsucc]; linarith
  have hpα : ∀ k, α ≤ p k := fun k => by
    simp only [hp]; nlinarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  have hpβ : ∀ k, k ≤ N → p k ≤ β := fun k hk => by
    rw [← hpN]
    simp only [hp]
    have : (k : ℝ) ≤ N := by exact_mod_cast hk
    nlinarith
  have hpiece : ∀ k, k < N → Icc (p k) (p (k + 1)) ⊆ Icc α β := fun k hk s hs =>
    ⟨(hpα k).trans hs.1, hs.2.trans (hpβ (k + 1) hk)⟩
  have hcfk : ∀ k, k < N → ∀ s ∈ Icc (p k) (p (k + 1)), |cf s - cf (p k)| < δ := by
    intro k hk s hs
    have h1 := hcfδ s (hpiece k hk hs) (p k) (hpiece k hk ⟨le_rfl, (hpmono k).le⟩) (by
      rw [Real.dist_eq, abs_of_nonneg (by linarith [hs.1])]
      have := hs.2
      rw [hpsucc] at this
      linarith)
    simpa [Real.dist_eq] using h1
  -- integrability on the pieces
  have hwk : ∀ k, k < N → IntervalIntegrable w volume (p k) (p (k + 1)) := fun k hk =>
    hwi.mono_set (by
      rw [uIcc_of_le (hpmono k).le, uIcc_of_le hαβ.le]
      exact hpiece k hk)
  have hint : ∀ (f : ℝ → ℝ), Continuous f → ∀ a b : ℝ, IntervalIntegrable w volume a b →
      IntervalIntegrable (fun s => w s * f s) volume a b := fun f hf a b hab =>
    hab.mul_continuousOn hf.continuousOn
  -- the three families of integrands
  have hFc : ∀ t, Continuous fun s : ℝ => φ ((SL2.aSL t * SL2.uSL s) • x₀) := fun t =>
    φ.continuous.comp ((continuous_const.mul SL2.continuous_uSL).smul continuous_const)
  have hGc : ∀ t (c : ℝ), Continuous fun s : ℝ => φ (SL2.aSL c • y t s) := fun t c =>
    φ.continuous.comp ((continuous_const_smul _).comp (hyc t))
  have hRc : ∀ t, Continuous fun s : ℝ => ε₁ + 2 * ‖φ‖ * χc (y t s) := fun t =>
    continuous_const.add (continuous_const.mul (χc.continuous.comp (hyc t)))
  -- limits from the circle-arc case
  have hlimχ := arc_limit_tan hg hκ x₀ μ hμ herg hsupp H18 hαβ w hw0 hwi χc
  rw [hw1, one_mul] at hlimχ
  have hevχ : ∀ᶠ t in atTop, ∫ s in α..β, w s * χc (y t s) < ε₁ :=
    hlimχ.eventually (gt_mem_nhds hχint)
  have hlimk : ∀ k, k < N → Tendsto (fun t : ℝ => ∫ s in p k..p (k + 1),
      w s * φ (SL2.aSL (cf (p k)) • y t s)) atTop (𝓝 ((∫ s in p k..p (k + 1), w s) * Φ)) := by
    intro k hk
    let φk : unitAreaLocus A →ᵇ ℝ := φ.compContinuous
      ⟨fun x => SL2.aSL (cf (p k)) • x, continuous_const_smul _⟩
    have h := arc_limit_tan hg hκ x₀ μ hμ herg hsupp H18 (hpmono k) w hw0 (hwk k hk) φk
    have hφk : ∫ x, φk x ∂μ = Φ := integral_smul_eq_self (μ := μ) φ
    rw [hφk] at h
    exact h
  have hsumw : ∑ k ∈ Finset.range N, ∫ s in p k..p (k + 1), w s = 1 := by
    rw [intervalIntegral.sum_integral_adjacent_intervals hwk, hp0, hpN, hw1]
  have hlimsum : Tendsto (fun t : ℝ => ∑ k ∈ Finset.range N, ∫ s in p k..p (k + 1),
      w s * φ (SL2.aSL (cf (p k)) • y t s)) atTop (𝓝 Φ) := by
    have h := tendsto_finsetSum (Finset.range N) fun k hk =>
      hlimk k (Finset.mem_range.1 hk)
    rw [← Finset.sum_mul, hsumw, one_mul] at h
    exact h
  have hevsum := (Metric.tendsto_nhds.1 hlimsum) ε₁ hε₁
  -- the lower unipotent factor tends to the identity, uniformly on `[α, β]`
  set S₀ : ℝ := max |α| |β| with hS₀
  have hevb : ∀ᶠ t in atTop, exp (-2 * t) * S₀ < min δ 1 := by
    have h1 : Tendsto (fun t : ℝ => exp (-2 * t) * S₀) atTop (𝓝 (0 * S₀)) :=
      (tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by norm_num))).mul_const S₀
    rw [zero_mul] at h1
    exact h1.eventually (gt_mem_nhds (lt_min hδ one_pos))
  filter_upwards [hevχ, hevsum, hevb] with t htχ htsum htb
  have hbbound : ∀ s ∈ Icc α β, |exp (-2 * t) * s / (1 + s ^ 2)| < min δ 1 := by
    intro s hs
    have hsS : |s| ≤ S₀ := abs_le_max_abs_abs hs.1 hs.2
    have h1 : |exp (-2 * t) * s / (1 + s ^ 2)| ≤ exp (-2 * t) * |s| := by
      rw [abs_div, abs_mul, abs_of_pos (exp_pos _), abs_of_pos (by positivity : (0 : ℝ) < 1 + s ^ 2)]
      exact div_le_self (by positivity) (by nlinarith [sq_nonneg s])
    exact lt_of_le_of_lt (h1.trans (mul_le_mul_of_nonneg_left hsS (exp_pos _).le)) htb
  -- pointwise comparison on each piece
  have hpw : ∀ k, k < N → ∀ s ∈ Icc (p k) (p (k + 1)),
      |w s * φ ((SL2.aSL t * SL2.uSL s) • x₀) - w s * φ (SL2.aSL (cf (p k)) • y t s)| ≤
        w s * (ε₁ + 2 * ‖φ‖ * χc (y t s)) := by
    intro k hk s hs
    have hsI := hpiece k hk hs
    have hpkI := hpiece k hk ⟨le_rfl, (hpmono k).le⟩
    rw [← mul_sub, abs_mul, abs_of_nonneg (hw0 s), hid t s]
    exact mul_le_mul_of_nonneg_left
      (hunif _ _ _ (hbbound s hsI) (hC₀ s hsI) (hC₀ _ hpkI) (hcfk k hk s hs) (y t s)) (hw0 s)
  have hkbound : ∀ k, k < N →
      |(∫ s in p k..p (k + 1), w s * φ ((SL2.aSL t * SL2.uSL s) • x₀)) -
        ∫ s in p k..p (k + 1), w s * φ (SL2.aSL (cf (p k)) • y t s)| ≤
      ∫ s in p k..p (k + 1), w s * (ε₁ + 2 * ‖φ‖ * χc (y t s)) := by
    intro k hk
    have i1 := hint _ (hFc t) _ _ (hwk k hk)
    have i2 := hint _ (hGc t (cf (p k))) _ _ (hwk k hk)
    have i3 := hint _ (hRc t) _ _ (hwk k hk)
    rw [← intervalIntegral.integral_sub i1 i2]
    calc |∫ s in p k..p (k + 1), (w s * φ ((SL2.aSL t * SL2.uSL s) • x₀) -
          w s * φ (SL2.aSL (cf (p k)) • y t s))|
        ≤ ∫ s in p k..p (k + 1), |w s * φ ((SL2.aSL t * SL2.uSL s) • x₀) -
          w s * φ (SL2.aSL (cf (p k)) • y t s)| :=
          intervalIntegral.abs_integral_le_integral_abs (hpmono k).le
      _ ≤ ∫ s in p k..p (k + 1), w s * (ε₁ + 2 * ‖φ‖ * χc (y t s)) :=
          intervalIntegral.integral_mono_on (hpmono k).le (i1.sub i2).abs i3 (hpw k hk)
  have hsumF : ∑ k ∈ Finset.range N, ∫ s in p k..p (k + 1),
      w s * φ ((SL2.aSL t * SL2.uSL s) • x₀) =
      ∫ s in α..β, w s * φ ((SL2.aSL t * SL2.uSL s) • x₀) := by
    rw [intervalIntegral.sum_integral_adjacent_intervals fun k hk =>
      hint _ (hFc t) _ _ (hwk k hk), hp0, hpN]
  have hsumR : ∑ k ∈ Finset.range N, ∫ s in p k..p (k + 1),
      w s * (ε₁ + 2 * ‖φ‖ * χc (y t s)) = ε₁ + 2 * ‖φ‖ * ∫ s in α..β, w s * χc (y t s) := by
    rw [intervalIntegral.sum_integral_adjacent_intervals fun k hk =>
      hint _ (hRc t) _ _ (hwk k hk), hp0, hpN]
    have e : (fun s => w s * (ε₁ + 2 * ‖φ‖ * χc (y t s))) =
        fun s => ε₁ * w s + 2 * ‖φ‖ * (w s * χc (y t s)) := by
      ext s; ring
    have hadd := intervalIntegral.integral_add (μ := volume) (a := α) (b := β)
      (f := fun s => ε₁ * w s) (g := fun s => 2 * ‖φ‖ * (w s * χc (y t s))) (hwi.const_mul _)
      ((hint (fun s => χc (y t s)) (χc.continuous.comp (hyc t)) _ _ hwi).const_mul _)
    rw [e, hadd, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hw1,
      mul_one]
  rw [Real.dist_eq] at htsum ⊢
  rw [← hsumF]
  calc |(∑ k ∈ Finset.range N, ∫ s in p k..p (k + 1),
        w s * φ ((SL2.aSL t * SL2.uSL s) • x₀)) - Φ|
      = |(∑ k ∈ Finset.range N, ((∫ s in p k..p (k + 1),
          w s * φ ((SL2.aSL t * SL2.uSL s) • x₀)) -
          ∫ s in p k..p (k + 1), w s * φ (SL2.aSL (cf (p k)) • y t s))) +
        ((∑ k ∈ Finset.range N, ∫ s in p k..p (k + 1),
          w s * φ (SL2.aSL (cf (p k)) • y t s)) - Φ)| := by
        rw [Finset.sum_sub_distrib]; ring_nf
    _ ≤ |∑ k ∈ Finset.range N, ((∫ s in p k..p (k + 1),
          w s * φ ((SL2.aSL t * SL2.uSL s) • x₀)) -
          ∫ s in p k..p (k + 1), w s * φ (SL2.aSL (cf (p k)) • y t s))| +
        |(∑ k ∈ Finset.range N, ∫ s in p k..p (k + 1),
          w s * φ (SL2.aSL (cf (p k)) • y t s)) - Φ| := abs_add_le _ _
    _ ≤ (∑ k ∈ Finset.range N, ∫ s in p k..p (k + 1),
          w s * (ε₁ + 2 * ‖φ‖ * χc (y t s))) + ε₁ := by
        refine add_le_add ?_ htsum.le
        exact (Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun k hk => hkbound k (Finset.mem_range.1 hk))
    _ = ε₁ + 2 * ‖φ‖ * (∫ s in α..β, w s * χc (y t s)) + ε₁ := by rw [hsumR]
    _ < ε := by nlinarith [mul_lt_mul_of_pos_left htχ (by positivity : (0 : ℝ) < 2 * ‖φ‖ + 1)]

end RationalBilliards
