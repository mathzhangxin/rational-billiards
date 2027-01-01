/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec12_Closing.Closing
import RationalBilliards.Sec02_Criterion.BackwardAveragesFromAxioms
import RationalBilliards.Sec01_Theorems.Mixing

/-!
# Theorem 1.10 from the section conclusion

`backward_moment_criterion_of_sections`: Theorem 1.10 when the conditional measures of the backward
translates of almost every exceptional label on a regular product box are the normalized section
volumes. The proof is Sections 2.4 and 12.2: `ν` is the barycentre of its labels
(`eq_bind_of_ae_generic`), Lemma 2.3 gives the box positive mass along the backward times, and
Lemma 12.1 (mixing of `a_t`, `koopman_hyps`) gives the contradiction.
-/

open MeasureTheory Filter Topology Set Real BoundedContinuousFunction
open scoped ENNReal NNReal MatrixGroups Dynamics

namespace RationalBilliards
namespace Theorem18Top

open BackwardMoments

section Labels

variable {Z : Type*} [TopologicalSpace Z] [MulAction SL(2, ℝ) Z] [ContinuousSMul SL(2, ℝ) Z]
  [MeasurableSpace Z] [BorelSpace Z]

omit [BorelSpace Z] in
/-- Positive-time genericity is preserved along the horocycle orbit: if `z` is generic for `η`
then so is `u_s z`. -/
theorem isPositiveGeneric_smul_uSL {η : Measure Z} {z : Z} (h : IsPositiveGeneric η z) (s : ℝ) :
    IsPositiveGeneric η (SL2.uSL s • z) := by
  intro φ
  set g : ℝ → ℝ := fun t => φ (SL2.uSL t • z) with hg
  have hgc : Continuous g := φ.continuous.comp (SL2.continuous_uSL.smul continuous_const)
  have hii : ∀ a b : ℝ, IntervalIntegrable g volume a b := fun a b => hgc.intervalIntegrable a b
  have hshift : ∀ T : ℝ, ∫ t in (0 : ℝ)..T, φ (SL2.uSL t • SL2.uSL s • z) =
      (∫ t in (0 : ℝ)..T, g t) + ((∫ t in s..0, g t) - ∫ t in T + s..T, g t) := by
    intro T
    have e : ∀ t : ℝ, φ (SL2.uSL t • SL2.uSL s • z) = g (t + s) := by
      intro t
      rw [hg, smul_smul, SL2.uSL_mul]
    simp_rw [e]
    rw [intervalIntegral.integral_comp_add_right g s, zero_add,
      ← intervalIntegral.integral_interval_sub_interval_comm (hii _ _) (hii _ _) (hii _ _)]
    ring
  have hbd : ∀ a b : ℝ, |∫ t in a..b, g t| ≤ ‖φ‖ * |b - a| := fun a b => by
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := b) (f := g)
      (C := ‖φ‖) (fun t _ => φ.norm_coe_le_norm _)
    simpa [Real.norm_eq_abs] using this
  have herr : Tendsto (fun T : ℝ => T⁻¹ * ((∫ t in s..0, g t) - ∫ t in T + s..T, g t)) atTop
      (𝓝 0) := by
    have h0 : Tendsto (fun T : ℝ => T⁻¹ * (2 * ‖φ‖ * |s|)) atTop (𝓝 0) := by
      simpa using tendsto_inv_atTop_zero.mul_const (2 * ‖φ‖ * |s|)
    refine squeeze_zero_norm' ?_ h0
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.2 hT)]
    gcongr
    calc |(∫ t in s..0, g t) - ∫ t in T + s..T, g t|
        ≤ |∫ t in s..0, g t| + |∫ t in T + s..T, g t| := abs_sub _ _
      _ ≤ ‖φ‖ * |0 - s| + ‖φ‖ * |T - (T + s)| := add_le_add (hbd _ _) (hbd _ _)
      _ = 2 * ‖φ‖ * |s| := by
        rw [zero_sub, abs_neg, sub_add_cancel_left, abs_neg]; ring
  have := (h φ).add herr
  rw [add_zero] at this
  refine this.congr fun T => ?_
  rw [hshift T, mul_add]

/-- Labels are invariant along the horocycle orbits: for a `U`-invariant measure `ζ` almost every
point of which has a label, `lab (u_s z) = lab z` for `ζ`-almost every `z`. -/
theorem ae_lab_smul_eq [TopologicalSpace.PseudoMetrizableSpace Z] {ζ : Measure Z}
    (hU : ∀ s : ℝ, ζ.map (fun z => SL2.uSL s • z) = ζ) (lab : Z → Measure Z)
    (hlab : ∀ᵐ z ∂ζ, IsProbabilityMeasure (lab z) ∧ IsPositiveGeneric (lab z) z) (s : ℝ) :
    ∀ᵐ z ∂ζ, lab (SL2.uSL s • z) = lab z := by
  have h1 : ∀ᵐ z ∂ζ, IsProbabilityMeasure (lab (SL2.uSL s • z)) ∧
      IsPositiveGeneric (lab (SL2.uSL s • z)) (SL2.uSL s • z) := by
    refine ae_of_ae_map (μ := ζ) (p := fun w => IsProbabilityMeasure (lab w) ∧
      IsPositiveGeneric (lab w) w)
      (BackwardMoments.measurable_smul_const (Y := Z) (SL2.uSL s)).aemeasurable ?_
    rw [hU s]
    exact hlab
  filter_upwards [hlab, h1] with z hz hz'
  have := hz.1
  have := hz'.1
  exact IsPositiveGeneric.unique hz'.2 (isPositiveGeneric_smul_uSL hz.2 s)

/-- The time averages `n⁻¹ ∫_0^n φ(u_t z) dt` along the horocycle orbit. -/
private lemma integral_avg_eq {ζ : Measure Z} [IsFiniteMeasure ζ]
    (hU : ∀ s : ℝ, ζ.map (fun z => SL2.uSL s • z) = ζ) (φ : Z →ᵇ ℝ) {T : ℝ} (hT : 0 < T) :
    ∫ z, T⁻¹ * (∫ t in (0 : ℝ)..T, φ (SL2.uSL t • z)) ∂ζ = ∫ z, φ z ∂ζ := by
  have : IsFiniteMeasure (volume.restrict (Ioc (0 : ℝ) T)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
  have hc : Continuous fun p : Z × ℝ => φ (SL2.uSL p.2 • p.1) :=
    φ.continuous.comp ((SL2.continuous_uSL.comp continuous_snd).smul continuous_fst)
  have hint : Integrable (Function.uncurry fun (z : Z) (t : ℝ) => φ (SL2.uSL t • z))
      (ζ.prod (volume.restrict (Ioc (0 : ℝ) T))) :=
    Integrable.of_bound (C := ‖φ‖) hc.aestronglyMeasurable
      (Eventually.of_forall fun p => φ.norm_coe_le_norm _)
  rw [integral_const_mul]
  simp_rw [intervalIntegral.integral_of_le hT.le]
  rw [integral_integral_swap hint]
  have hinner : ∀ t : ℝ, ∫ z, φ (SL2.uSL t • z) ∂ζ = ∫ z, φ z ∂ζ := fun t => by
    conv_rhs => rw [← hU t]
    rw [integral_map (BackwardMoments.measurable_smul_const (Y := Z) _).aemeasurable
      φ.continuous.aestronglyMeasurable]
  simp_rw [hinner]
  rw [setIntegral_const, Measure.real, Real.volume_Ioc, ENNReal.toReal_ofReal (by linarith),
    sub_zero, smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hT.ne', one_mul]

/-- **Barycentre of the labels.**  If `ζ` is a `U`-invariant probability measure and
`ζ`-almost every point `z` is generic in positive time for a probability measure `lab z`
depending measurably on `z`, then `ζ = ∫ lab z dζ(z)`.  (This is the identity behind "To prove
Theorem 1.10 it suffices to exclude positive invariant restrictions on which the projected label
differs from `μ`": Fubini, the invariance of `ζ` and dominated convergence.) -/
theorem eq_bind_of_ae_generic [TopologicalSpace.PseudoMetrizableSpace Z] (ζ : Measure Z)
    [IsProbabilityMeasure ζ] (hU : ∀ s : ℝ, ζ.map (fun z => SL2.uSL s • z) = ζ)
    (lab : Z → Measure Z) (hlabm : Measurable lab)
    (hlab : ∀ᵐ z ∂ζ, IsProbabilityMeasure (lab z) ∧ IsPositiveGeneric (lab z) z) :
    ζ = ζ.bind lab := by
  -- the identity for bounded continuous real functions
  have key : ∀ φ : Z →ᵇ ℝ, ∫ z, φ z ∂ζ = ∫ z, (∫ x, φ x ∂(lab z)) ∂ζ := by
    intro φ
    set A : ℕ → Z → ℝ := fun n z => (n : ℝ)⁻¹ * ∫ t in (0 : ℝ)..n, φ (SL2.uSL t • z) with hA
    have hAc : ∀ n, Continuous (A n) := fun n => by
      refine continuous_const.mul ?_
      exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
        (f := fun z t => φ (SL2.uSL t • z))
        (φ.continuous.comp ((SL2.continuous_uSL.comp continuous_snd).smul continuous_fst))
        continuous_const
    have hAb : ∀ n z, ‖A n z‖ ≤ ‖φ‖ := by
      intro n z
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp [hA]
      have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
      have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := (n : ℝ))
        (f := fun t => φ (SL2.uSL t • z)) (C := ‖φ‖) (fun t _ => φ.norm_coe_le_norm _)
      rw [sub_zero, abs_of_pos hn'] at h1
      rw [hA, norm_mul, norm_inv, Real.norm_eq_abs (n : ℝ), abs_of_pos hn']
      calc (n : ℝ)⁻¹ * ‖∫ t in (0 : ℝ)..n, φ (SL2.uSL t • z)‖ ≤ (n : ℝ)⁻¹ * (‖φ‖ * n) := by
            gcongr
        _ = ‖φ‖ := by field_simp
    have hlim : Tendsto (fun n => ∫ z, A n z ∂ζ) atTop
        (𝓝 (∫ z, (∫ x, φ x ∂(lab z)) ∂ζ)) := by
      refine tendsto_integral_of_dominated_convergence (fun _ => ‖φ‖)
        (fun n => (hAc n).aestronglyMeasurable) (integrable_const _)
        (fun n => Eventually.of_forall (hAb n)) ?_
      filter_upwards [hlab] with z hz
      exact (hz.2 φ).comp tendsto_natCast_atTop_atTop
    have hconst : ∀ᶠ n : ℕ in atTop, ∫ z, A n z ∂ζ = ∫ z, φ z ∂ζ := by
      filter_upwards [eventually_gt_atTop 0] with n hn
      exact integral_avg_eq hU φ (Nat.cast_pos.2 hn)
    exact tendsto_nhds_unique ((tendsto_congr' hconst).2 tendsto_const_nhds) hlim
  -- the measure `ζ.bind lab` is finite
  have hfin : IsFiniteMeasure (ζ.bind lab) := by
    constructor
    rw [Measure.bind_apply MeasurableSet.univ hlabm.aemeasurable]
    calc ∫⁻ z, lab z univ ∂ζ = ∫⁻ _, 1 ∂ζ := lintegral_congr_ae (hlab.mono fun z hz => by
            have := hz.1
            exact measure_univ)
      _ < ∞ := by simp
  refine ext_of_forall_lintegral_eq_of_IsFiniteMeasure fun f => ?_
  have hfm : Measurable fun x => (f x : ℝ≥0∞) :=
    measurable_coe_nnreal_ennreal.comp f.continuous.measurable
  rw [Measure.lintegral_bind hlabm.aemeasurable hfm.aemeasurable]
  set φ : Z →ᵇ ℝ := ⟨⟨fun x => (f x).toReal, Continuous.comp' NNReal.continuous_coe f.continuous⟩,
      f.map_bounded'⟩ with hφ
  have h0 : ∀ η : Measure Z, (∫⁻ x, f x ∂η).toReal = ∫ x, φ x ∂η := fun η =>
    toReal_lintegral_coe_eq_integral f η
  have h1 : ∀ η : Measure Z, IsFiniteMeasure η → ∫⁻ x, f x ∂η = ENNReal.ofReal (∫ x, φ x ∂η) := by
    intro η hη
    rw [← h0 η, ENNReal.ofReal_toReal (lintegral_lt_top_of_nnreal η f).ne]
  rw [h1 ζ inferInstance, lintegral_congr_ae (hlab.mono fun z hz => by
    have := hz.1
    exact h1 (lab z) inferInstance), key φ]
  have hmeas : Measurable fun z => ∫ x, φ x ∂(lab z) := by
    have := ((Measure.measurable_lintegral hfm).comp hlabm).ennreal_toReal
    simpa [Function.comp_def, h0] using this
  have hint : Integrable (fun z => ∫ x, φ x ∂(lab z)) ζ := by
    refine Integrable.of_bound hmeas.aestronglyMeasurable ‖φ‖ ?_
    filter_upwards [hlab] with z hz
    have := hz.1
    have h := norm_integral_le_of_norm_le_const (μ := lab z) (C := ‖φ‖)
      (f := fun x => φ x) (Eventually.of_forall fun x => φ.norm_coe_le_norm x)
    simpa using h
  refine ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun z => ?_)
  exact integral_nonneg fun x => (f x).2

end Labels

/-- A restriction of an invariant measure to an almost invariant set is invariant. -/
lemma map_restrict_of_ae_preimage {Y : Type*} [MeasurableSpace Y] {ζ : Measure Y} {T : Y → Y}
    (hT : Measurable T) (hζ : ζ.map T = ζ) {E : Set Y} (hE : MeasurableSet E)
    (hinv : T ⁻¹' E =ᵐ[ζ] E) : (ζ.restrict E).map T = ζ.restrict E := by
  ext F hF
  rw [Measure.map_apply hT hF, Measure.restrict_apply (hT hF), Measure.restrict_apply hF]
  calc ζ (T ⁻¹' F ∩ E) = ζ (T ⁻¹' F ∩ T ⁻¹' E) :=
        measure_congr (by
          filter_upwards [hinv] with z hz
          simp only [mem_inter_iff, mem_preimage] at hz ⊢
          tauto)
    _ = (ζ.map T) (F ∩ E) := by rw [Measure.map_apply hT (hF.inter hE), preimage_inter]
    _ = ζ (F ∩ E) := by rw [hζ]

/-- The normalized restriction `ζ(E)⁻¹ ζ|_E` of a `U`-invariant measure to a `U`-almost
invariant set of positive finite measure is a `U`-invariant probability measure. -/
lemma normRestrict_invariant {Y : Type*} [MeasurableSpace Y] [MulAction SL(2, ℝ) Y]
    {ζ : Measure Y} (hmeas : ∀ s : ℝ, Measurable fun y : Y => SL2.uSL s • y)
    (hU : ∀ s : ℝ, ζ.map (fun y => SL2.uSL s • y) = ζ) {E : Set Y} (hE : MeasurableSet E)
    (hinv : ∀ s : ℝ, (fun y => SL2.uSL s • y) ⁻¹' E =ᵐ[ζ] E) (hE0 : ζ E ≠ 0) (hEt : ζ E ≠ ∞) :
    IsProbabilityMeasure ((ζ E)⁻¹ • ζ.restrict E) ∧
      ∀ s : ℝ, ((ζ E)⁻¹ • ζ.restrict E).map (fun y => SL2.uSL s • y) = (ζ E)⁻¹ • ζ.restrict E := by
  refine ⟨⟨?_⟩, fun s => ?_⟩
  · rw [smul_apply, Measure.restrict_apply_univ, smul_eq_mul, ENNReal.inv_mul_cancel hE0 hEt]
  · rw [Measure.map_smul,
      map_restrict_of_ae_preimage (hmeas s) (hU s) hE (hinv s)]
    exact (hmeas s).aemeasurable

/-- **The product box of Section 12.2.**  `Z p y = (p / Ω(p, y), y)` are the product coordinates,
for `p` in a small open set `O` of the reference section `{Ω(p, y₀) = 1}` (with Lebesgue measure
`vol`) and `y` in a small open ball `I` of second rows; `dens p y` is the normalized density of
the section volume in the coordinate `p` (proportional to `Ω(p, y)^{-dim V}`); `W = Z(O × I)` is
the box and `yc` the second-row coordinate on it; `I₀ ⋐ I` is the smaller transverse ball of the
proof of Theorem 1.10.  The properties of these data are listed in `ProductBox.IsRegular`. -/
structure ProductBox (X : Type*) where
  /-- The coordinate `p` (first rows on the reference section). -/
  P : Type
  [instMP : MeasurableSpace P]
  /-- The transverse coordinate `y` (second rows). -/
  T : Type
  [instDT : PseudoMetricSpace T]
  [instMT : MeasurableSpace T]
  [instBT : BorelSpace T]
  /-- Lebesgue measure on the reference section. -/
  vol : Measure P
  /-- The open set of first rows. -/
  O : Set P
  /-- The open transverse ball. -/
  I : Set T
  /-- The smaller transverse ball `I₀ ⋐ I`. -/
  I₀ : Set T
  /-- The product coordinates `Z(p, y)`. -/
  Z : P → T → X
  /-- The normalized density of the section volume `dL_y` in the coordinate `p`. -/
  dens : P → T → ℝ≥0
  /-- The box `Z(O × I)`. -/
  W : Set X
  /-- The second-row coordinate on the box. -/
  yc : X → T

attribute [instance] ProductBox.instMP ProductBox.instDT ProductBox.instMT ProductBox.instBT

namespace ProductBox

variable {X : Type*} [MeasurableSpace X] (B : ProductBox X)

/-- The normalized section volume `dL_y`, as a measure on `X`: the push-forward by `p ↦ Z(p, y)`
of `dens(p, y) dvol(p)` on `O`. -/
noncomputable def L (y : B.T) : Measure X :=
  ((B.vol.restrict B.O).withDensity fun p => (B.dens p y : ℝ≥0∞)).map fun p => B.Z p y

/-- The transverse marginal of `ρ` on the box: the image of `ρ|_W` under the second-row
coordinate. -/
noncomputable def marg (ρ : Measure X) : Measure B.T := (ρ.restrict B.W).map B.yc

/-- **The conditional measures of `ρ` on the box are the normalized section volumes**:
`ρ|_W = ∫ L_y dβ(y)` where `β` is the transverse marginal of `ρ`, i.e.
`∫_W g dρ = ∫ (∫ g dL_y) dβ(y)` for every measurable `g ≥ 0`. -/
def Disintegrates (ρ : Measure X) : Prop :=
  ∀ g : X → ℝ≥0∞, Measurable g →
    ∫⁻ x in B.W, g x ∂ρ = ∫⁻ y, ∫⁻ x, g x ∂(B.L y) ∂(B.marg ρ)

variable [TopologicalSpace X] [MulAction SL(2, ℝ) X]

/-- **The geometric properties of a regular product box** (Section 12.2), for the affine
measure `μ`.  See the docstrings of the fields for the sentences of the paper they encode. -/
structure IsRegular (μ : Measure X) : Prop where
  /-- (D) product coordinates and densities are measurable. -/
  measurable_Z : Measurable (Function.uncurry B.Z)
  measurable_dens : Measurable (Function.uncurry B.dens)
  measurable_yc : Measurable B.yc
  sFinite_vol : SFinite B.vol
  measurableSet_O : MeasurableSet B.O
  /-- (D) "`O` and `I` are small bounded open convex sets". -/
  vol_O : B.vol B.O ≠ ∞
  isOpen_I : IsOpen B.I
  isOpen_W : IsOpen B.W
  /-- (G) "Use product coordinates `Z(p, y) = (p / Ω(p, y), y)`": the second row of `Z(p, y)` is
  `y`, and the box is `Z(O × I)`. -/
  mapsTo : ∀ y ∈ B.I, ∀ p ∈ B.O, B.Z p y ∈ B.W ∧ B.yc (B.Z p y) = y
  yc_mem : ∀ x ∈ B.W, B.yc x ∈ B.I
  /-- (G) "Write `dL_y(p)` for normalized section volume.  Its density in `p` is proportional
  to `Ω(p, y)^{-dim V}`, by the radial Jacobian, hence is smooth, uniformly continuous and
  positive up to the boundary." -/
  dens_normalized : ∀ y ∈ B.I, ∫⁻ p in B.O, (B.dens p y : ℝ≥0∞) ∂B.vol = 1
  dens_bdd : ∃ C : ℝ, ∀ p y, (B.dens p y : ℝ) ≤ C
  dens_unif : ∀ ε > 0, ∃ δ > 0, ∀ p ∈ B.O, ∀ y ∈ B.I, ∀ y' ∈ B.I, dist y y' < δ →
    |(B.dens p y : ℝ) - B.dens p y'| < ε
  /-- (G) "The affine measure has the same conditional measures, since slicing the coned
  Lebesgue measure at area one contributes a factor depending only on `y`." -/
  affine : B.Disintegrates μ
  /-- (G) "Its transverse marginal has full support on `I`." -/
  transverse_support : ∀ y ∈ B.I, ∀ r > 0, 0 < B.marg μ (Metric.ball y r ∩ B.I)
  /-- (G) The terminal-chart comparison of the equicontinuity step of Lemma 12.1: "Compare
  `y, y'` at the same `p`. … the change of the terminal second row in its chart is at most
  `C e^{-t} e^{t} ‖y - y'‖`.  The first row merely changes by a scalar `1 + O(‖y - y'‖)` … Thus
  continuation in a finite collection of enlarged terminal charts justifies the comparison
  uniformly.  If both test values vanish, no comparison is needed."  Stated with the uniform
  continuity of the compactly supported test function already applied. -/
  terminal : ∀ f : X → ℝ, Continuous f → HasCompactSupport f → ∀ ε > 0, ∃ δ > 0,
    ∀ t : ℝ, 0 ≤ t → ∀ p ∈ B.O, ∀ y ∈ B.I, ∀ y' ∈ B.I, dist y y' < δ →
      |f (SL2.aSL t • B.Z p y) - f (SL2.aSL t • B.Z p y')| < ε
  /-- (D) "Choose a smaller transverse ball `I₀ ⋐ I`." -/
  isOpen_I₀ : IsOpen B.I₀
  nonempty_I₀ : B.I₀.Nonempty
  isCompact_closure_I₀ : IsCompact (closure B.I₀)
  closure_I₀_subset : closure B.I₀ ⊆ B.I
  /-- (G) the sub-box over `I₀` is open (product coordinates are a homeomorphism). -/
  isOpen_sub : IsOpen (B.W ∩ B.yc ⁻¹' B.I₀)

end ProductBox

namespace ProductBox

section Lemmas

variable {X : Type*} [MeasurableSpace X] [TopologicalSpace X]
  [MulAction SL(2, ℝ) X] {B : ProductBox X} {μ : Measure X}

lemma IsRegular.measurable_Z_left (hB : B.IsRegular μ) (y : B.T) :
    Measurable fun p => B.Z p y :=
  hB.measurable_Z.comp (measurable_id.prodMk measurable_const)

lemma IsRegular.measurable_dens_left (hB : B.IsRegular μ) (y : B.T) :
    Measurable fun p => B.dens p y :=
  hB.measurable_dens.comp (measurable_id.prodMk measurable_const)

/-- The section volumes are finite measures. -/
lemma IsRegular.isFiniteMeasure_L (hB : B.IsRegular μ) (y : B.T) : IsFiniteMeasure (B.L y) := by
  constructor
  rw [L, Measure.map_apply (hB.measurable_Z_left y) MeasurableSet.univ, preimage_univ,
    withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  obtain ⟨C, hC⟩ := hB.dens_bdd
  calc ∫⁻ p in B.O, (B.dens p y : ℝ≥0∞) ∂B.vol ≤ ∫⁻ _ in B.O, ENNReal.ofReal C ∂B.vol := by
        refine lintegral_mono fun p => ?_
        rw [← ENNReal.ofReal_coe_nnreal]
        exact ENNReal.ofReal_le_ofReal (hC p y)
    _ = ENNReal.ofReal C * B.vol B.O := by rw [lintegral_const, Measure.restrict_apply_univ]
    _ < ∞ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hB.vol_O.lt_top

/-- Integrals against `dL_y` in the coordinate `p`. -/
lemma IsRegular.lintegral_L (hB : B.IsRegular μ) {g : X → ℝ≥0∞} (hg : Measurable g) (y : B.T) :
    ∫⁻ x, g x ∂(B.L y) = ∫⁻ p in B.O, (B.dens p y : ℝ≥0∞) * g (B.Z p y) ∂B.vol := by
  rw [L, lintegral_map hg (hB.measurable_Z_left y)]
  exact lintegral_withDensity_eq_lintegral_mul _ (measurable_coe_nnreal_ennreal.comp
      (hB.measurable_dens_left y)) (hg.comp (hB.measurable_Z_left y))

lemma IsRegular.integral_L (hB : B.IsRegular μ) {f : X → ℝ} (hf : Measurable f) (y : B.T) :
    ∫ x, f x ∂(B.L y) = ∫ p in B.O, (B.dens p y : ℝ) * f (B.Z p y) ∂B.vol := by
  rw [L, integral_map (hB.measurable_Z_left y).aemeasurable hf.aestronglyMeasurable,
    integral_withDensity_eq_integral_smul (hB.measurable_dens_left y)]
  rfl

/-- The transverse marginal of `ρ` gives `I₀` the mass of the sub-box. -/
lemma IsRegular.marg_apply (hB : B.IsRegular μ) (ρ : Measure X) {I' : Set B.T}
    (hI' : MeasurableSet I') : B.marg ρ I' = ρ (B.yc ⁻¹' I' ∩ B.W) := by
  rw [marg, Measure.map_apply hB.measurable_yc hI', Measure.restrict_apply (hB.measurable_yc hI')]

omit [TopologicalSpace X] [MulAction SL(2, ℝ) X] in
/-- The domination used in the conclusion from one box: on the sub-box over `I₀`, a measure
whose conditional measures are the section volumes dominates `∫_{I₀} L_y dβ(y)`. -/
lemma Disintegrates.lintegral_le {ρ : Measure X} (hρ : B.Disintegrates ρ) {g : X → ℝ≥0∞}
    (hg : Measurable g) :
    ∫⁻ y in B.I₀, ∫⁻ x, g x ∂(B.L y) ∂(B.marg ρ) ≤ ∫⁻ x, g x ∂ρ :=
  calc ∫⁻ y in B.I₀, ∫⁻ x, g x ∂(B.L y) ∂(B.marg ρ)
      ≤ ∫⁻ y, ∫⁻ x, g x ∂(B.L y) ∂(B.marg ρ) := setLIntegral_le_lintegral _ _
    _ = ∫⁻ x in B.W, g x ∂ρ := (hρ g hg).symm
    _ ≤ ∫⁻ x, g x ∂ρ := setLIntegral_le_lintegral _ _

/-- The transverse marginal is carried by `I`. -/
lemma IsRegular.marg_compl_I (hB : B.IsRegular μ) (ρ : Measure X) : B.marg ρ B.Iᶜ = 0 := by
  rw [hB.marg_apply ρ hB.isOpen_I.measurableSet.compl]
  have : B.yc ⁻¹' B.Iᶜ ∩ B.W = ∅ := by
    ext x
    simp only [mem_inter_iff, mem_preimage, mem_compl_iff, mem_empty_iff_false, iff_false,
      not_and]
    intro hx hxW
    exact hx (hB.yc_mem x hxW)
  rw [this, measure_empty]

/-- Integrating a function of the leaves over a set `I'` of second rows is integrating over the
sub-box `Z(O × I')`. -/
lemma IsRegular.setLIntegral_marg (hB : B.IsRegular μ) {ρ : Measure X} (hρ : B.Disintegrates ρ)
    {h : X → ℝ≥0∞} (hh : Measurable h) {I' : Set B.T} (hI' : MeasurableSet I') :
    ∫⁻ y in I', ∫⁻ x, h x ∂(B.L y) ∂(B.marg ρ) = ∫⁻ x in B.yc ⁻¹' I' ∩ B.W, h x ∂ρ := by
  classical
  have hS : MeasurableSet (B.yc ⁻¹' I') := hB.measurable_yc hI'
  have hg : Measurable ((B.yc ⁻¹' I').indicator h) := hh.indicator hS
  have h1 := hρ _ hg
  rw [lintegral_indicator hS, Measure.restrict_restrict hS] at h1
  rw [h1, ← lintegral_indicator hI']
  refine lintegral_congr_ae ?_
  have hI : ∀ᵐ y ∂(B.marg ρ), y ∈ B.I := by
    rw [ae_iff]
    have := hB.marg_compl_I ρ
    simpa [compl_def] using this
  filter_upwards [hI] with y hy
  rw [hB.lintegral_L hg, Set.indicator_apply]
  split_ifs with hyI
  · rw [hB.lintegral_L hh]
    refine setLIntegral_congr_fun hB.measurableSet_O fun p hp => ?_
    rw [Set.indicator_of_mem]
    rw [mem_preimage, (hB.mapsTo y hy p hp).2]
    exact hyI
  · symm
    calc ∫⁻ p in B.O, (B.dens p y : ℝ≥0∞) * (B.yc ⁻¹' I').indicator h (B.Z p y) ∂B.vol
        = ∫⁻ _ in B.O, 0 ∂B.vol := setLIntegral_congr_fun hB.measurableSet_O fun p hp => by
          rw [Set.indicator_of_notMem, mul_zero]
          rw [mem_preimage, (hB.mapsTo y hy p hp).2]
          exact hyI
      _ = 0 := lintegral_zero

/-- The integrals `y ↦ ∫ g dL_y` depend measurably on `y`. -/
lemma IsRegular.measurable_lintegral_L (hB : B.IsRegular μ) {g : X → ℝ≥0∞} (hg : Measurable g) :
    Measurable fun y => ∫⁻ x, g x ∂(B.L y) := by
  have : SFinite B.vol := hB.sFinite_vol
  have hfun : (fun y => ∫⁻ x, g x ∂(B.L y)) = fun y =>
      ∫⁻ p, (B.dens p y : ℝ≥0∞) * g (B.Z p y) ∂(B.vol.restrict B.O) :=
    funext fun y => hB.lintegral_L hg y
  rw [hfun]
  exact Measurable.lintegral_prod_right' (ν := B.vol.restrict B.O)
    (f := fun q : B.T × B.P => (B.dens q.2 q.1 : ℝ≥0∞) * g (B.Z q.2 q.1))
    ((measurable_coe_nnreal_ennreal.comp (hB.measurable_dens.comp measurable_swap)).mul
      (hg.comp (hB.measurable_Z.comp measurable_swap)))

lemma IsRegular.measurable_marg_comp [OpensMeasurableSpace X] (hB : B.IsRegular μ)
    {κ : X → Measure X} (hκ : Measurable κ) : Measurable fun z => B.marg (κ z) := by
  refine Measure.measurable_of_measurable_coe _ fun T hT => ?_
  simp_rw [hB.marg_apply _ hT]
  exact (Measure.measurable_coe ((hB.measurable_yc hT).inter hB.isOpen_W.measurableSet)).comp hκ

/-- The transverse marginal of a mixture is the mixture of the transverse marginals. -/
lemma IsRegular.marg_bind [OpensMeasurableSpace X] (hB : B.IsRegular μ) (ζ : Measure X)
    {κ : X → Measure X} (hκ : Measurable κ) : B.marg (ζ.bind κ) = ζ.bind fun z => B.marg (κ z) := by
  ext T hT
  rw [hB.marg_apply _ hT, Measure.bind_apply ((hB.measurable_yc hT).inter
    hB.isOpen_W.measurableSet) hκ.aemeasurable,
    Measure.bind_apply hT (hB.measurable_marg_comp hκ).aemeasurable]
  simp_rw [hB.marg_apply _ hT]

/-- **Integrating out the labels preserves the conditional measures** (Section 12.2: "Integrating
out the labels and summing sheets preserves the same normalized conditional measure"): a mixture
`∫ κ_z dζ(z)` of measures whose conditional measures on the box are the section volumes has the
same conditional measures. -/
theorem IsRegular.disintegrates_bind [OpensMeasurableSpace X] (hB : B.IsRegular μ)
    (ζ : Measure X) {κ : X → Measure X} (hκ : Measurable κ)
    (h : ∀ᵐ z ∂ζ, B.Disintegrates (κ z)) : B.Disintegrates (ζ.bind κ) := by
  intro g hg
  have hW := hB.isOpen_W.measurableSet
  rw [hB.marg_bind ζ hκ, Measure.lintegral_bind (hB.measurable_marg_comp hκ).aemeasurable
    (hB.measurable_lintegral_L hg).aemeasurable, ← lintegral_indicator hW,
    Measure.lintegral_bind hκ.aemeasurable (hg.indicator hW).aemeasurable]
  refine lintegral_congr_ae (h.mono fun z hz => ?_)
  change ∫⁻ x, B.W.indicator g x ∂(κ z) = _
  rw [lintegral_indicator hW]
  exact hz g hg

end Lemmas

/-! ### Lemma 12.1 -/

section Equicont

variable {X : Type*} [MeasurableSpace X] [TopologicalSpace X] [BorelSpace X]
  [MulAction SL(2, ℝ) X] {B : ProductBox X} {μ : Measure X}

/-- The leaf averages `F_t(y) = ∫_O f(a_t Z(p, y)) dL_y(p)` of Lemma 12.1. -/
noncomputable def leafAvg (B : ProductBox X) (f : X → ℝ) (t : ℝ) (y : B.T) : ℝ :=
  ∫ x, f (SL2.aSL t • x) ∂(B.L y)

variable (hmeas : ∀ g : SL(2, ℝ), Measurable fun x : X => g • x)
include hmeas

omit [BorelSpace X] in
lemma IsRegular.leafAvg_eq (hB : B.IsRegular μ) {f : X → ℝ} (hf : Measurable f) (t : ℝ)
    (y : B.T) :
    B.leafAvg f t y = ∫ p in B.O, (B.dens p y : ℝ) * f (SL2.aSL t • B.Z p y) ∂B.vol :=
  hB.integral_L (hf.comp (hmeas _)) y

omit [BorelSpace X] in
lemma IsRegular.measurable_leafAvg (hB : B.IsRegular μ) {f : X → ℝ} (hf : Measurable f)
    (t : ℝ) : Measurable (B.leafAvg f t) := by
  have : SFinite B.vol := hB.sFinite_vol
  have hfun : B.leafAvg f t = fun y => ∫ p, (B.dens p y : ℝ) * f (SL2.aSL t • B.Z p y)
      ∂(B.vol.restrict B.O) := funext fun y => hB.leafAvg_eq hmeas hf t y
  rw [hfun]
  have hm : Measurable (Function.uncurry fun (y : B.T) (p : B.P) =>
      (B.dens p y : ℝ) * f (SL2.aSL t • B.Z p y)) :=
    (NNReal.continuous_coe.measurable.comp (hB.measurable_dens.comp measurable_swap)).mul
      (hf.comp ((hmeas _).comp (hB.measurable_Z.comp measurable_swap)))
  exact (hm.stronglyMeasurable.integral_prod_right (ν := B.vol.restrict B.O)).measurable

omit [BorelSpace X] in
/-- Bounds for the leaf averages. -/
lemma IsRegular.abs_leafAvg_le (hB : B.IsRegular μ) {f : X → ℝ} (hf : Measurable f) {M : ℝ}
    (hM : ∀ x, |f x| ≤ M) : ∃ D : ℝ, ∀ t y, |B.leafAvg f t y| ≤ D := by
  obtain ⟨C, hC⟩ := hB.dens_bdd
  refine ⟨max C 0 * max M 0 * B.vol.real B.O, fun t y => ?_⟩
  rw [hB.leafAvg_eq hmeas hf t y, ← Real.norm_eq_abs]
  refine norm_setIntegral_le_of_norm_le_const hB.vol_O.lt_top fun p _ => ?_
  rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, NNReal.abs_eq]
  exact mul_le_mul ((hC p y).trans (le_max_left _ _)) ((hM _).trans (le_max_left _ _))
    (abs_nonneg _) (le_max_right _ _)

/-- **Lemma 12.1, equicontinuity**: from the terminal-chart comparison (`IsRegular.terminal`)
and the uniform continuity of the densities, by integration.  Times are truncated at `0`. -/
lemma IsRegular.equicontinuous_leafAvg (hB : B.IsRegular μ) {f : X → ℝ} (hf : Continuous f)
    (hfs : HasCompactSupport f) :
    ∀ y ∈ B.I, ∀ ε > 0, ∃ δ > 0, ∀ t : ℝ, ∀ y' ∈ B.I, dist y y' < δ →
      |B.leafAvg f (max t 0) y - B.leafAvg f (max t 0) y'| < ε := by
  intro y hy ε hε
  obtain ⟨C, hC⟩ := hB.dens_bdd
  obtain ⟨M, hM⟩ := hf.bounded_above_of_compact_support hfs
  set C' := max C 0
  set M' := max M 0
  set V := B.vol.real B.O
  have hC' : 0 ≤ C' := le_max_right _ _
  have hM' : 0 ≤ M' := le_max_right _ _
  have hV : 0 ≤ V := measureReal_nonneg
  set η := ε / (2 * (V + 1) * (C' + M' + 1)) with hη
  have hη0 : 0 < η := by positivity
  obtain ⟨δ₁, hδ₁, h₁⟩ := hB.terminal f hf hfs η hη0
  obtain ⟨δ₂, hδ₂, h₂⟩ := hB.dens_unif η hη0
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun t y' hy' hyy' => ?_⟩
  have : IsFiniteMeasure (B.vol.restrict B.O) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hB.vol_O.lt_top⟩
  set t' := max t 0
  have ht' : 0 ≤ t' := le_max_right _ _
  have hint : ∀ z : B.T, Integrable (fun p => (B.dens p z : ℝ) * f (SL2.aSL t' • B.Z p z))
      (B.vol.restrict B.O) := by
    intro z
    refine Integrable.of_bound (C := max C 0 * max M 0) ?_ (Eventually.of_forall fun p => ?_)
    · exact ((NNReal.continuous_coe.measurable.comp (hB.measurable_dens_left z)).mul
        (hf.measurable.comp ((hmeas _).comp (hB.measurable_Z_left z)))).aestronglyMeasurable
    · rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, NNReal.abs_eq]
      have := hM (SL2.aSL t' • B.Z p z)
      rw [Real.norm_eq_abs] at this
      exact mul_le_mul ((hC p z).trans (le_max_left _ _)) (this.trans (le_max_left _ _))
        (abs_nonneg _) (le_max_right _ _)
  rw [hB.leafAvg_eq hmeas hf.measurable, hB.leafAvg_eq hmeas hf.measurable,
    ← integral_sub (hint y) (hint y'), ← Real.norm_eq_abs]
  have hpt : ∀ p ∈ B.O, ‖(B.dens p y : ℝ) * f (SL2.aSL t' • B.Z p y) -
      (B.dens p y' : ℝ) * f (SL2.aSL t' • B.Z p y')‖ ≤ (C' + M') * η := by
    intro p hp
    have e : (B.dens p y : ℝ) * f (SL2.aSL t' • B.Z p y) -
        (B.dens p y' : ℝ) * f (SL2.aSL t' • B.Z p y') =
        (B.dens p y : ℝ) * (f (SL2.aSL t' • B.Z p y) - f (SL2.aSL t' • B.Z p y')) +
        f (SL2.aSL t' • B.Z p y') * ((B.dens p y : ℝ) - B.dens p y') := by ring
    have hf1 := h₁ t' ht' p hp y hy y' hy' (hyy'.trans_le (min_le_left _ _))
    have hd1 := h₂ p hp y hy y' hy' (hyy'.trans_le (min_le_right _ _))
    have hMy : |f (SL2.aSL t' • B.Z p y')| ≤ M' := by
      have := hM (SL2.aSL t' • B.Z p y')
      rw [Real.norm_eq_abs] at this
      exact this.trans (le_max_left _ _)
    rw [e, Real.norm_eq_abs]
    calc _ ≤ |(B.dens p y : ℝ) * (f (SL2.aSL t' • B.Z p y) - f (SL2.aSL t' • B.Z p y'))| +
          |f (SL2.aSL t' • B.Z p y') * ((B.dens p y : ℝ) - B.dens p y')| := abs_add_le _ _
      _ ≤ C' * η + M' * η := by
        rw [abs_mul, abs_mul, NNReal.abs_eq]
        exact add_le_add (mul_le_mul ((hC p y).trans (le_max_left _ _)) hf1.le (abs_nonneg _)
          hC') (mul_le_mul hMy hd1.le (abs_nonneg _) hM')
      _ = (C' + M') * η := by ring
  refine (norm_setIntegral_le_of_norm_le_const hB.vol_O.lt_top hpt).trans_lt ?_
  have key : (C' + M') * V ≤ (V + 1) * (C' + M' + 1) := by nlinarith
  calc (C' + M') * η * V = (C' + M') * V * η := by ring
    _ ≤ (V + 1) * (C' + M' + 1) * η := by gcongr
    _ = ε / 2 := by rw [hη]; field_simp
    _ < ε := half_lt_self hε

/-- **Lemma 12.1, the averages over sub-boxes**: for `t ≥ 0` and a measurable set `I'` of second
rows, `∫_{I'} F_t dm = ∫ f(a_t x) 1_{Z(O × I')}(x) dμ(x)`, where `m` is the transverse marginal
of `μ` ("the affine measure has the same conditional measures"). -/
lemma IsRegular.setIntegral_leafAvg (hB : B.IsRegular μ) [IsFiniteMeasure μ] {f : X → ℝ}
    (hf : Continuous f) (hfs : HasCompactSupport f) (hf0 : ∀ x, 0 ≤ f x) (t : ℝ)
    {I' : Set B.T} (hI' : MeasurableSet I') :
    ∫ y in I', B.leafAvg f t y ∂(B.marg μ) =
      ∫ x, f (SL2.aSL t • x) * (B.yc ⁻¹' I' ∩ B.W).indicator 1 x ∂μ := by
  obtain ⟨M, hM⟩ := hf.bounded_above_of_compact_support hfs
  have hfa : Measurable fun x => f (SL2.aSL t • x) := hf.measurable.comp (hmeas _)
  have hS : MeasurableSet (B.yc ⁻¹' I' ∩ B.W) :=
    (hB.measurable_yc hI').inter hB.isOpen_W.measurableSet
  -- the leaf average is the integral of the nonnegative function `ofReal (f ∘ a_t)`
  have h1 : ∀ y, ENNReal.ofReal (B.leafAvg f t y) =
      ∫⁻ x, ENNReal.ofReal (f (SL2.aSL t • x)) ∂(B.L y) := by
    intro y
    have := hB.isFiniteMeasure_L y
    refine ofReal_integral_eq_lintegral_ofReal ?_ (Eventually.of_forall fun x => hf0 _)
    exact Integrable.of_bound hfa.aestronglyMeasurable M (Eventually.of_forall fun x => hM _)
  have hnn : ∀ y, 0 ≤ B.leafAvg f t y := fun y => integral_nonneg fun x => hf0 _
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hnn)
    (hB.measurable_leafAvg hmeas hf.measurable t).aestronglyMeasurable]
  simp_rw [h1]
  rw [hB.setLIntegral_marg hB.affine (h := fun x => ENNReal.ofReal (f (SL2.aSL t • x)))
    (ENNReal.measurable_ofReal.comp hfa) hI']
  have e : (fun x => f (SL2.aSL t • x) * (B.yc ⁻¹' I' ∩ B.W).indicator 1 x) =
      (B.yc ⁻¹' I' ∩ B.W).indicator fun x => f (SL2.aSL t • x) := by
    funext x
    by_cases hx : x ∈ B.yc ⁻¹' I' ∩ B.W <;> simp [hx]
  rw [e, integral_indicator hS, integral_eq_lintegral_of_nonneg_ae
    (Eventually.of_forall fun x => hf0 _) hfa.aestronglyMeasurable]

/-- **Lemma 12.1, mixing**: the averages of `F_t` over sub-boxes converge, as `t → ∞`, to `μ(f)`
times the transverse mass ("Taking as `g` the indicator of each fixed subbox `O × I'` shows that
`F_t` converges to `μ(f)` when integrated against the normalized affine transverse measure").
Mixing of `a_t` comes from `U`-ergodicity (`tendsto_integral_mul_of_ergodic`). -/
lemma IsRegular.tendsto_setIntegral_leafAvg (hB : B.IsRegular μ) [IsProbabilityMeasure μ]
    (hinv : ∀ g : SL(2, ℝ), μ.map (fun x => g • x) = μ)
    (hcont : ∀ φ : Lp ℝ 2 μ, Continuous fun s : ℝ => koopman μ hmeas hinv (SL2.uSL s) φ)
    (herg : ∀ φ : Lp ℝ 2 μ, (∀ s, koopman μ hmeas hinv (SL2.uSL s) φ = φ) →
      ∃ c : ℝ, φ =ᵐ[μ] fun _ => c)
    {f : X → ℝ} (hf : Continuous f) (hfs : HasCompactSupport f) (hf0 : ∀ x, 0 ≤ f x)
    {I' : Set B.T} (hI' : MeasurableSet I') :
    Tendsto (fun t => ∫ y in I', B.leafAvg f (max t 0) y ∂(B.marg μ)) atTop
      (𝓝 ((∫ x, f x ∂μ) * (B.marg μ I').toReal)) := by
  obtain ⟨M, hM⟩ := hf.bounded_above_of_compact_support hfs
  have hS : MeasurableSet (B.yc ⁻¹' I' ∩ B.W) :=
    (hB.measurable_yc hI').inter hB.isOpen_W.measurableSet
  have hφ : MemLp f 2 μ :=
    MemLp.of_bound hf.measurable.aestronglyMeasurable M (Eventually.of_forall hM)
  have hψ : MemLp ((B.yc ⁻¹' I' ∩ B.W).indicator (1 : X → ℝ)) 2 μ := by
    refine MemLp.of_bound (measurable_const.indicator hS).aestronglyMeasurable 1
      (Eventually.of_forall fun x => ?_)
    by_cases hx : x ∈ B.yc ⁻¹' I' ∩ B.W <;> simp [hx]
  have hmix := tendsto_integral_mul_of_ergodic μ hmeas hinv hcont herg f _ hφ hψ
  rw [integral_indicator_one hS, measureReal_def, ← hB.marg_apply μ hI'] at hmix
  refine hmix.congr' ?_
  filter_upwards [eventually_ge_atTop 0] with t ht
  rw [max_eq_left ht, hB.setIntegral_leafAvg hmeas hf hfs hf0 t hI']

/-- **Lemma 12.1** (for nonnegative test functions, which is what the proof of Theorem 1.10
uses): for every nonnegative continuous compactly supported `f`, the leaf averages
`F_j(y) = ∫ f(a_j z) dL_y(z)` converge to `μ(f)` uniformly on `I₀ ⋐ I`.  Proof as in the paper:
equicontinuity (`equicontinuous_leafAvg`), convergence of the averages over small balls
(`tendsto_setIntegral_leafAvg`), and full transverse support give uniform convergence on
compact subsets of `I` (`tendstoUniformlyOn_of_equicontinuous_of_averages`). -/
theorem IsRegular.tendstoUniformlyOn_leafAvg (hB : B.IsRegular μ) [IsProbabilityMeasure μ]
    (hinv : ∀ g : SL(2, ℝ), μ.map (fun x => g • x) = μ)
    (hcont : ∀ φ : Lp ℝ 2 μ, Continuous fun s : ℝ => koopman μ hmeas hinv (SL2.uSL s) φ)
    (herg : ∀ φ : Lp ℝ 2 μ, (∀ s, koopman μ hmeas hinv (SL2.uSL s) φ = φ) →
      ∃ c : ℝ, φ =ᵐ[μ] fun _ => c)
    {f : X → ℝ} (hf : Continuous f) (hfs : HasCompactSupport f) (hf0 : ∀ x, 0 ≤ f x) :
    TendstoUniformlyOn (fun (j : ℕ) y => ∫ z, f (SL2.aSL (j : ℝ) • z) ∂(B.L y))
      (fun _ => ∫ x, f x ∂μ) atTop B.I₀ := by
  obtain ⟨M, hM⟩ := hf.bounded_above_of_compact_support hfs
  obtain ⟨D, hD⟩ := hB.abs_leafAvg_le hmeas hf.measurable (M := M) fun x => by
    have := hM x
    rwa [Real.norm_eq_abs] at this
  have hfinm : IsFiniteMeasure (B.marg μ) := by
    unfold marg
    infer_instance
  have hunif := tendstoUniformlyOn_of_equicontinuous_of_averages (B.marg μ)
    hB.transverse_support (fun t y => B.leafAvg f (max t 0) y) (∫ x, f x ∂μ)
    (fun t y _ r _ => by
      refine Integrable.of_bound
        (hB.measurable_leafAvg hmeas hf.measurable _).aestronglyMeasurable D
        (Eventually.of_forall fun z => ?_)
      rw [Real.norm_eq_abs]
      exact hD _ _)
    (hB.equicontinuous_leafAvg hmeas hf hfs)
    (fun y _ => ⟨1, one_pos, fun r _ _ => ⟨measure_ne_top _ _,
      hB.tendsto_setIntegral_leafAvg hmeas hinv hcont herg hf hfs hf0
        (measurableSet_ball.inter hB.isOpen_I.measurableSet)⟩⟩)
    hB.isCompact_closure_I₀ hB.closure_I₀_subset
  rw [Metric.tendstoUniformlyOn_iff] at hunif ⊢
  intro ε hε
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (hunif ε hε)] with j hj y hy
  have := hj y (subset_closure hy)
  simp only [max_eq_left (Nat.cast_nonneg j)] at this
  exact this

end Equicont

end ProductBox

/-! ### On the stratum -/

section Stratum

open Dynamics Moduli

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type*} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A]

lemma measurable_smul_unit (h : SL(2, ℝ)) : Measurable fun y : unitAreaLocus A => h • y :=
  (continuous_const_smul h).measurable

/-- An `SL(2, ℝ)`-ergodic measure is invariant under each element of `SL(2, ℝ)`. -/
lemma map_uSL_of_ergodic (μ : Measure (unitAreaLocus A))
    [herg : ErgodicSMul SL(2, ℝ) (unitAreaLocus A) μ] (h : SL(2, ℝ)) :
    μ.map (fun y => h • y) = μ := by
  ext F hF
  rw [Measure.map_apply (measurable_smul_unit h) hF]
  exact SMulInvariantMeasure.measure_preimage_smul h hF

/-- **No positive mass of labels can avoid a set of values, for the ergodic measure `μ`.**  If
`μ`-almost every point is generic for its label `lab z`, then for every measurable `B` the value
`lab z B` cannot differ from `μ B` at `μ`-almost every point.  The proof: `μ = ∫ lab z dμ(z)`
(`eq_bind_of_ae_generic`), so `μ B` is the mean of the `U`-invariant function `z ↦ lab z B`; if
this function avoided its mean, both `{lab z B < μ B}` and `{lab z B > μ B}` would have positive
mass, and the normalized restriction of `μ` to the first would be a `U`-invariant probability
measure absolutely continuous with respect to `μ` and different from it, contradicting the
`U`-ergodicity of `μ` (Mautner, `eq_of_horocycle_invariant`). -/
theorem false_of_ae_label_ne (μ : Measure (unitAreaLocus A))
    (hμ : IsAffineInvariantMeasure (abelianPeriodDim g m) A μ)
    (herg : ErgodicSMul SL(2, ℝ) (unitAreaLocus A) μ)
    (lab : unitAreaLocus A → Measure (unitAreaLocus A)) (hlabm : Measurable lab)
    (hlab : ∀ᵐ z ∂μ, IsProbabilityMeasure (lab z) ∧ IsPositiveGeneric (lab z) z)
    {B : Set (unitAreaLocus A)} (hB : MeasurableSet B) (hne : ∀ᵐ z ∂μ, lab z B ≠ μ B) :
    False := by
  have := hμ.isProbabilityMeasure
  have : IsQuadraticConeScaling A := hS.periodManifold.isQuadraticConeScaling
  have : LocallyCompactSpace (unitAreaLocus A) :=
    (isClosed_unitAreaLocus A).isClosedEmbedding_subtypeVal.locallyCompactSpace
  have : TopologicalSpace.MetrizableSpace (unitAreaLocus A) :=
    TopologicalSpace.metrizableSpace_of_t3_secondCountable (unitAreaLocus A)
  have hU : ∀ s : ℝ, μ.map (fun z => SL2.uSL s • z) = μ := fun s => map_uSL_of_ergodic μ _
  have hbind := eq_bind_of_ae_generic μ hU lab hlabm hlab
  set F : unitAreaLocus A → ℝ≥0∞ := fun z => lab z B with hF
  have hFm : Measurable F := (Measure.measurable_coe hB).comp hlabm
  have hmean : ∫⁻ z, F z ∂μ = μ B := by
    rw [hF, ← Measure.bind_apply hB hlabm.aemeasurable, ← hbind]
  have hFinv : ∀ s : ℝ, ∀ᵐ z ∂μ, F (SL2.uSL s • z) = F z := fun s => by
    filter_upwards [ae_lab_smul_eq hU lab hlab s] with z hz
    simp only [hF, hz]
  have hμ0 : μ ≠ 0 := IsProbabilityMeasure.ne_zero μ
  have hBt : μ B ≠ ∞ := measure_ne_top μ B
  set Gm : Set (unitAreaLocus A) := {z | F z < μ B} with hGm
  set Gp : Set (unitAreaLocus A) := {z | μ B < F z} with hGp
  have hGmm : MeasurableSet Gm := measurableSet_lt hFm measurable_const
  have hGpm : MeasurableSet Gp := measurableSet_lt measurable_const hFm
  -- both sides of the mean have positive mass
  have hGm0 : μ Gm ≠ 0 := by
    intro h0
    have hgt : ∀ᵐ z ∂μ, μ B < F z := by
      filter_upwards [hne, measure_eq_zero_iff_ae_notMem.1 h0] with z hz hz'
      exact lt_of_le_of_ne (not_lt.1 hz') (Ne.symm hz)
    have := lintegral_strict_mono hμ0 hFm.aemeasurable (by simp [hBt]) hgt
    rw [lintegral_const, measure_univ, mul_one, hmean] at this
    exact lt_irrefl _ this
  have hGp0 : μ Gp ≠ 0 := by
    intro h0
    have hlt : ∀ᵐ z ∂μ, F z < μ B := by
      filter_upwards [hne, measure_eq_zero_iff_ae_notMem.1 h0] with z hz hz'
      exact lt_of_le_of_ne (not_lt.1 hz') hz
    have := lintegral_strict_mono hμ0 measurable_const.aemeasurable (by rw [hmean]; exact hBt)
      hlt
    rw [lintegral_const, measure_univ, mul_one, hmean] at this
    exact lt_irrefl _ this
  -- the normalized restriction to `Gm`
  have hinvG : ∀ s : ℝ, (fun z => SL2.uSL s • z) ⁻¹' Gm =ᵐ[μ] Gm := fun s => by
    filter_upwards [hFinv s] with z hz
    simp only [hGm, mem_preimage, mem_ofPred_eq, hz]
  obtain ⟨hprob, hinv'⟩ := normRestrict_invariant (fun s => measurable_smul_unit _) hU hGmm
    hinvG hGm0 (measure_ne_top μ Gm)
  have hac : (μ Gm)⁻¹ • μ.restrict Gm ≪ μ :=
    (Measure.absolutelyContinuous_of_le Measure.restrict_le_self).smul_left _
  have heq := eq_of_horocycle_invariant μ hμ herg _ hac hinv'
  have hval : ((μ Gm)⁻¹ • μ.restrict Gm) Gp = 0 := by
    rw [smul_apply, Measure.restrict_apply hGpm]
    have : Gp ∩ Gm = ∅ := by
      ext z
      simp only [hGp, hGm, mem_inter_iff, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
      intro h1 h2
      exact lt_irrefl _ (h1.trans h2)
    rw [this, measure_empty, smul_zero]
  rw [heq] at hval
  exact hGp0 hval

/-- **Mixing hypotheses on the stratum**: the Koopman representation of `μ` is strongly
continuous along `U`, and the `U`-invariant `L²` functions are constant (Mautner). -/
theorem koopman_hyps (μ : Measure (unitAreaLocus A))
    (hμ : IsAffineInvariantMeasure (abelianPeriodDim g m) A μ)
    (herg : ErgodicSMul SL(2, ℝ) (unitAreaLocus A) μ) :
    (∀ φ : Lp ℝ 2 μ, Continuous fun s : ℝ =>
      koopman μ measurable_smul_unit (map_uSL_of_ergodic μ) (SL2.uSL s) φ) ∧
    (∀ φ : Lp ℝ 2 μ, (∀ s, koopman μ measurable_smul_unit (map_uSL_of_ergodic μ)
      (SL2.uSL s) φ = φ) → ∃ c : ℝ, φ =ᵐ[μ] fun _ => c) := by
  have := hμ.isProbabilityMeasure
  have : IsQuadraticConeScaling A := hS.periodManifold.isQuadraticConeScaling
  have : LocallyCompactSpace (unitAreaLocus A) :=
    (isClosed_unitAreaLocus A).isClosedEmbedding_subtypeVal.locallyCompactSpace
  have : TopologicalSpace.MetrizableSpace (unitAreaLocus A) :=
    TopologicalSpace.metrizableSpace_of_t3_secondCountable (unitAreaLocus A)
  have : μ.InnerRegularCompactLTTop := inferInstance
  have heq : ∀ (h : SL(2, ℝ)) (φ : Lp ℝ 2 μ),
      koopman μ measurable_smul_unit (map_uSL_of_ergodic μ) h φ = koopmanRep SL(2, ℝ) μ ℝ ℝ h φ :=
    fun h φ => by rw [koopmanRep_apply]; rfl
  refine ⟨fun φ => ?_, fun φ hφ => ?_⟩
  · simp_rw [heq]
    exact (continuous_koopmanRep_apply μ φ).comp SL2.continuous_uSL
  · have : ErgodicSMul horocycleSubgroup (unitAreaLocus A) μ := ergodicSMul_horocycleSubgroup
    have hall : ∀ h ∈ horocycleSubgroup,
        koopman μ measurable_smul_unit (map_uSL_of_ergodic μ) h φ = φ := by
      intro h hh
      induction hh using Subgroup.closure_induction with
      | mem x hx =>
        obtain ⟨s, rfl⟩ := hx
        exact hφ s
      | one => simp
      | mul x y _ _ hx hy =>
        have e : koopman μ measurable_smul_unit (map_uSL_of_ergodic μ) (x * y) φ =
            koopman μ measurable_smul_unit (map_uSL_of_ergodic μ) x
              (koopman μ measurable_smul_unit (map_uSL_of_ergodic μ) y φ) := by
          rw [map_mul]; rfl
        rw [e, hy, hx]
      | inv x _ hx =>
        calc koopman μ measurable_smul_unit (map_uSL_of_ergodic μ) x⁻¹ φ
            = koopman μ measurable_smul_unit (map_uSL_of_ergodic μ) x⁻¹
              (koopman μ measurable_smul_unit (map_uSL_of_ergodic μ) x φ) := by rw [hx]
          _ = koopman μ measurable_smul_unit (map_uSL_of_ergodic μ) (x⁻¹ * x) φ := by
            rw [map_mul]; rfl
          _ = φ := by rw [inv_mul_cancel, map_one]; rfl
    obtain ⟨c, hc⟩ := ae_eq_const_of_mem_invariants_koopmanRep (G := horocycleSubgroup) μ
      (𝕜 := ℝ) (φ := φ) (by
        rw [ContRepresentation.mem_invariants]
        intro h
        rw [koopmanRep_apply]
        exact hall h.1 h.2)
    exact ⟨c, hc⟩

end Stratum

/-! ### The backward averages charge the sub-box infinitely often -/

section Averages

variable {Y : Type*} [TopologicalSpace Y] [TopologicalSpace.PseudoMetrizableSpace Y]
  [MeasurableSpace Y] [BorelSpace Y] [MulAction SL(2, ℝ) Y]

/-- If the discrete backward averages `N⁻¹ ∑_{j=1}^N ρ_j` converge weakly to `μ` and the open
set `W` has positive `μ`-measure, then `ρ_j(W) ≥ μ(W)/2` for arbitrarily large integers `j`
(proof of Theorem 1.10: "By (2.3) there are arbitrarily large integers `j` with
`ρ̄_j(O × I₀) ≥ c₀ > 0`"; portmanteau for open sets). -/
theorem frequently_le_bwd_of_tendsto (ρ : Measure Y) [IsProbabilityMeasure ρ]
    {μ : ProbabilityMeasure Y} (h : Tendsto (discAvgP ρ) atTop (𝓝 μ)) {W : Set Y}
    (hW : IsOpen W) (hpos : 0 < (μ : Measure Y) W) :
    ∃ᶠ j : ℕ in atTop, (μ : Measure Y) W / 2 ≤ bwd ρ (j : ℝ) W := by
  set c := (μ : Measure Y) W / 2 with hc
  by_contra hcon
  rw [not_frequently] at hcon
  obtain ⟨J, hJ⟩ := eventually_atTop.1 hcon
  -- an upper bound for the averages
  have hbd : ∀ N : ℕ, 0 < N → (discAvgP ρ N : Measure Y) W ≤ (N : ℝ≥0∞)⁻¹ * J + c := by
    intro N hN
    rw [coe_discAvgP ρ hN, discAvg, smul_apply, sum_apply, smul_eq_mul]
    have hterm : ∀ j ∈ Finset.range N, bwd ρ ((j : ℝ) + 1) W ≤
        (if j < J then 1 else 0) + c := by
      intro j _
      split_ifs with hj
      · calc bwd ρ ((j : ℝ) + 1) W ≤ 1 := by
              have : IsProbabilityMeasure (bwd ρ ((j : ℝ) + 1)) := by
                unfold bwd
                infer_instance
              exact prob_le_one
          _ ≤ 1 + c := le_self_add
      · have := hJ (j + 1) (by omega)
        rw [not_le] at this
        rw [zero_add]
        exact_mod_cast this.le
    have hsum : ∑ j ∈ Finset.range N, ((if j < J then (1 : ℝ≥0∞) else 0) + c) ≤ J + N * c := by
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      gcongr
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
        mul_one]
      norm_cast
      calc (Finset.filter (fun j => j < J) (Finset.range N)).card
          ≤ (Finset.range J).card := Finset.card_le_card fun j hj => by
            simp only [Finset.mem_filter, Finset.mem_range] at hj
            exact Finset.mem_range.2 hj.2
        _ = J := Finset.card_range J
    calc (N : ℝ≥0∞)⁻¹ * ∑ j ∈ Finset.range N, bwd ρ ((j : ℝ) + 1) W
        ≤ (N : ℝ≥0∞)⁻¹ * (J + N * c) := by
          gcongr
          exact (Finset.sum_le_sum hterm).trans hsum
      _ = (N : ℝ≥0∞)⁻¹ * J + c := by
          rw [mul_add, ← mul_assoc, ENNReal.inv_mul_cancel (by exact_mod_cast hN.ne')
            (ENNReal.natCast_ne_top N), one_mul]
  have hlim : Tendsto (fun N : ℕ => (N : ℝ≥0∞)⁻¹ * J + c) atTop (𝓝 c) := by
    have h1 := (ENNReal.Tendsto.mul_const ENNReal.tendsto_inv_nat_nhds_zero
      (Or.inr (ENNReal.natCast_ne_top J))).add_const c
    simpa using h1
  have hle := ProbabilityMeasure.le_liminf_measure_open_of_tendsto h hW
  have h2 : atTop.liminf (fun N => (discAvgP ρ N : Measure Y) W) ≤ c := by
    calc atTop.liminf (fun N => (discAvgP ρ N : Measure Y) W)
        ≤ atTop.liminf (fun N : ℕ => (N : ℝ≥0∞)⁻¹ * J + c) := by
          refine liminf_le_liminf ?_
          filter_upwards [eventually_gt_atTop 0] with N hN
          exact hbd N hN
      _ = c := hlim.liminf_eq
  have h3 := hle.trans h2
  rw [hc] at h3
  exact (ENNReal.half_lt_self hpos.ne' (measure_ne_top _ _)).not_ge h3

end Averages

/-! ### Theorem 1.10 from the section conclusion -/

section Main

open Dynamics Moduli

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type*} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A]

/-- The normalized restriction `ν(lab⁻¹ S)⁻¹ ν|_{lab⁻¹ S}` of `ν` to the points whose label lies
in the set `S` of measures: a restriction "by whole ergodic labels". -/
noncomputable def labelRestrict {Z : Type*} [MeasurableSpace Z] (ν : Measure Z)
    (lab : Z → Measure Z) (S : Set (Measure Z)) : Measure Z :=
  (ν (lab ⁻¹' S))⁻¹ • ν.restrict (lab ⁻¹' S)

/-- **Theorem 1.10 (Backward moment criterion), from the section conclusion.** The statement of
Theorem 1.10 (`Sec01_Theorems/CircleLimit.lean`), with the following additional hypotheses.

* `hdec`, `hdich`, `huniq`: the hypotheses of Lemma 2.3 left in
  `Sec02_Criterion/BackwardAveragesFromAxioms.lean`
  (`tendsto_backward_averages'`): the ergodic decomposition for the upper triangular group
  (standard), the support dichotomy and the uniqueness of the affine measure of `M`.
* `lab`, `hlabm`, `hlab` — (E)/(standard) **existence of labels**: "The *label* of a point of the
  cover is the `U`-ergodic probability measure `η` on the cover for which the point is generic in
  positive time" (Definition 2.4).  The paper uses that `ν`-almost every point has a label; this
  is the pointwise ergodic theorem for the horocycle flow together with the ergodic
  decomposition (not in Mathlib), stated with measurable dependence on the point.
* `B`, `hB` — (G) **a regular product box**: "Choose such a small box over a regular open subset
  of the intrinsic branch, of positive affine measure. … Use product coordinates
  `Z(p, y) = (p/Ω(p, y), y)`" and the facts listed in `ProductBox.IsRegular`.
* `hsection` — **the section conclusion, for each exceptional label** (Section 12.1: "the
  conditional measure at fixed `y` is flat volume on `{Ω(x, y) = 1}`", obtained for almost every
  label of a positive restriction to exceptional labels, together with Section 12.2: "By the
  section conclusion and transport, on any regular product box their first-row conditional
  measures are the normalized flat volumes on the entire local sections"): for `ν`-almost every
  point `z` whose label `η = lab z` is exceptional, and every integer `j ≥ 0`, the backward
  translate `η_j = (a_{-j})_* η` disintegrates on the box `W` along the second-row coordinate with
  conditional measures the section volumes `L_y`: `∫_W g dη_j = ∫ (∫ g dL_y) dβ(y)`, `β` the
  transverse marginal of `η_j`.  This says nothing about the transverse marginal, and it is
  vacuous if the exceptional labels are `ν`-null.  It is the output that the lower layers must
  derive from `closing_induction` (whose conclusion is of the form `∀ᵐ η ∂P, Neg 0 η` over the
  exceptional labels).  "Integrating out the labels … preserves the same normalized conditional
  measure" is proved here (`ProductBox.IsRegular.disintegrates_bind`).

`hsys` and `hsupp` are not used in this layer (the systole bound enters the lower layers, i.e.
`hsection`). -/
theorem backward_moment_criterion_of_sections (hg : 2 ≤ g) (hκ : ∀ i, 1 ≤ κ i)
    (𝔐 : SurfaceModel g κ A) [𝔐.CoverFacts]
    (x₀ : unitAreaLocus A) (μ : Measure (unitAreaLocus A))
    (hμ : IsAffineInvariantMeasure (abelianPeriodDim g m) A μ)
    (herg : ErgodicSMul SL(2, ℝ) (unitAreaLocus A) μ)
    (_hsupp : μ.support = closure (MulAction.orbit SL(2, ℝ) x₀))
    (ν : Measure (unitAreaLocus A)) [IsProbabilityMeasure ν]
    (hνM : ν (closure (MulAction.orbit SL(2, ℝ) x₀))ᶜ = 0)
    (hU : ∀ s : ℝ, ν.map (fun y => SL2.uSL s • y) = ν)
    (_hsys : ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ j : ℕ,
      ∫⁻ y, 𝔐.sysInv (3 / 2) y ∂(ν.map fun y => SL2.aSL (-(j : ℝ)) • y) ≤ C)
    (hheight : ∀ N ∈ 𝔐.excludedLoci x₀, ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ j : ℕ,
      ∫⁻ y, 𝔐.height hg hκ N y ∂(ν.map fun y => SL2.aSL (-(j : ℝ)) • y) ≤ C)
    -- the hypotheses of Lemma 2.3 (`Sec02_Criterion/BackwardAveragesFromAxioms.lean`)
    (hdec : HasErgodicDecomposition g κ A SL2.upperTriangular)
    (hdich : SupportDichotomy g κ A 𝔐 x₀)
    (huniq : AffineUnique g κ A x₀ μ)
    -- (E)/(standard) existence of labels almost everywhere
    (lab : unitAreaLocus A → Measure (unitAreaLocus A)) (hlabm : Measurable lab)
    (hlab : ∀ᵐ z ∂ν, IsLabel (lab z) z)
    -- (G) a regular product box
    (B : ProductBox (unitAreaLocus A)) (hB : B.IsRegular μ)
    -- the section conclusion, transported to the backward translates
    (hsection : ∀ᵐ z ∂ν, IsExceptional id μ (lab z) →
      ∀ j : ℕ, B.Disintegrates (bwd (lab z) (j : ℝ))) :
    ν = μ := by
  have := hμ.isProbabilityMeasure
  have : IsQuadraticConeScaling A := hS.periodManifold.isQuadraticConeScaling
  have : LocallyCompactSpace (unitAreaLocus A) :=
    (isClosed_unitAreaLocus A).isClosedEmbedding_subtypeVal.locallyCompactSpace
  have : TopologicalSpace.MetrizableSpace (unitAreaLocus A) :=
    TopologicalSpace.metrizableSpace_of_t3_secondCountable (unitAreaLocus A)
  by_contra hne
  -- a measurable set on which `ν` and `μ` differ
  obtain ⟨B', hB', hνB'⟩ : ∃ B' : Set (unitAreaLocus A), MeasurableSet B' ∧ ν B' ≠ μ B' := by
    by_contra h
    push Not at h
    exact hne (Measure.ext h)
  have hlab' : ∀ᵐ z ∂ν, IsProbabilityMeasure (lab z) ∧ IsPositiveGeneric (lab z) z :=
    hlab.mono fun z hz => ⟨hz.1, hz.2.2⟩
  -- `ν` is the barycentre of its labels
  have hbind := eq_bind_of_ae_generic ν hU lab hlabm hlab'
  -- the labels that see the difference: a positive restriction to exceptional labels
  set S : Set (Measure (unitAreaLocus A)) := {η | η B' ≠ μ B'} with hSdef
  have hSm : MeasurableSet S := (Measure.measurable_coe hB') (measurableSet_singleton _).compl
  set E := lab ⁻¹' S with hEdef
  have hEm : MeasurableSet E := hlabm hSm
  have hexc : ∀ η ∈ S, IsExceptional id μ η := by
    intro η hη heq
    rw [Measure.map_id] at heq
    exact hη (by rw [heq])
  have hE0 : ν E ≠ 0 := by
    intro h0
    have hae : ∀ᵐ z ∂ν, lab z B' = μ B' := by
      filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0] with z hz
      by_contra hz'
      exact hz hz'
    apply hνB'
    conv_lhs => rw [hbind]
    rw [Measure.bind_apply hB' hlabm.aemeasurable, lintegral_congr_ae hae, lintegral_const,
      measure_univ, mul_one]
  set ρ := labelRestrict ν lab S with hρdef
  have hinvE : ∀ s : ℝ, (fun z => SL2.uSL s • z) ⁻¹' E =ᵐ[ν] E := fun s => by
    filter_upwards [ae_lab_smul_eq hU lab hlab' s] with z hz
    simp only [hEdef, mem_preimage, hz]
  obtain ⟨hρprob, hρU⟩ := normRestrict_invariant (fun s => measurable_smul_unit _) hU hEm hinvE
    hE0 (measure_ne_top ν E)
  have hρν : ρ ≤ (ν E)⁻¹ • ν := by
    intro F
    rw [hρdef, labelRestrict, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul]
    gcongr
    exact Measure.restrict_le_self
  have : IsProbabilityMeasure ρ := hρprob
  have hacν : ρ ≪ ν := (Measure.absolutelyContinuous_of_le Measure.restrict_le_self).smul_left _
  have hρE : ρ Eᶜ = 0 := by
    rw [hρdef, labelRestrict, smul_apply, Measure.restrict_apply hEm.compl, compl_inter_self,
      measure_empty, smul_zero]
  -- the section conclusion for `ρ_j`, by integrating out the labels
  have hsecρ : ∀ j : ℕ, B.Disintegrates (bwd ρ (j : ℝ)) := by
    intro j
    have hρbind : ρ = ρ.bind lab := eq_bind_of_ae_generic ρ hρU lab hlabm (hacν.ae_le hlab')
    have e : bwd ρ (j : ℝ) = ρ.bind fun z => bwd (lab z) (j : ℝ) := by
      rw [bwd, hρbind, Measure.map_bind hlabm.aemeasurable
        (measurable_smul_unit _).aemeasurable, ← hρbind]
      rfl
    rw [e]
    refine hB.disintegrates_bind ρ ((Measure.measurable_map _ (measurable_smul_unit _)).comp
      hlabm) ?_
    filter_upwards [hacν.ae_le hsection, measure_eq_zero_iff_ae_notMem.1 hρE] with z hz hzE
    exact hz (hexc _ (not_not.1 hzE)) j
  -- Lemma 2.3: the backward averages of `ρ` converge to `μ`
  have hconv := (BackwardMoments.tendsto_backward_averages' hg hκ 𝔐 x₀ μ hμ herg hdec hdich huniq
    ν hνM hheight ρ hρU (ENNReal.inv_ne_top.2 hE0) hρν).1
  -- the sub-box over `I₀` has positive affine measure
  set W₀ := B.yc ⁻¹' B.I₀ ∩ B.W with hW₀
  have hW₀o : IsOpen W₀ := by rw [hW₀, inter_comm]; exact hB.isOpen_sub
  have hI₀m : MeasurableSet B.I₀ := hB.isOpen_I₀.measurableSet
  have hμW₀ : 0 < μ W₀ := by
    obtain ⟨y, hy⟩ := hB.nonempty_I₀
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hB.isOpen_I₀ y hy
    have hyI : y ∈ B.I := hB.closure_I₀_subset (subset_closure hy)
    calc 0 < B.marg μ (Metric.ball y r ∩ B.I) := hB.transverse_support y hyI r hr
      _ ≤ B.marg μ B.I₀ := measure_mono (inter_subset_left.trans hball)
      _ = μ W₀ := hB.marg_apply μ hI₀m
  have hmass := frequently_le_bwd_of_tendsto ρ (μ := ⟨μ, hμ.isProbabilityMeasure⟩) hconv hW₀o
    hμW₀
  -- the conclusion from one box: `ρ` dominates `c₀ μ`
  obtain ⟨hcont, hergL⟩ := koopman_hyps μ hμ herg
  have hle : (μ W₀ / 2) • μ ≤ ρ := by
    refine smul_le_of_box μ ρ (fun j => bwd ρ (j : ℝ)) (fun j z => SL2.aSL (j : ℝ) • z)
      (fun j => measurable_smul_unit _) (fun j => ?_) B.L (fun j => B.marg (bwd ρ (j : ℝ)))
      hI₀m (fun j g hg => (hsecρ j).lintegral_le hg)
      (fun f hf hfs hf0 => hB.tendstoUniformlyOn_leafAvg measurable_smul_unit
        (map_uSL_of_ergodic μ) hcont hergL hf hfs hf0) ?_
    · rw [bwd, Measure.map_map (measurable_smul_unit _) (measurable_smul_unit _)]
      have : ((fun z : unitAreaLocus A => SL2.aSL (j : ℝ) • z) ∘
          fun z => SL2.aSL (-(j : ℝ)) • z) = id := by
        funext z
        simp [smul_smul, SL2.aSL_mul, SL2.aSL_zero]
      rw [this, Measure.map_id]
    · refine hmass.mono fun j hj => ?_
      rw [hB.marg_apply _ hI₀m]
      exact hj
  -- hence `μ` is carried by `E` and absolutely continuous with respect to `ν`
  have hc₀ : μ W₀ / 2 ≠ 0 := by
    simp [ENNReal.div_eq_zero_iff, hμW₀.ne']
  have hc₀' : μ W₀ / 2 ≠ ∞ := ENNReal.div_ne_top (measure_ne_top _ _) two_ne_zero
  have hμρ : μ ≤ (μ W₀ / 2)⁻¹ • ρ := by
    intro F
    have h1 := hle F
    rw [smul_apply, smul_eq_mul] at h1 ⊢
    calc μ F = (μ W₀ / 2)⁻¹ * ((μ W₀ / 2) * μ F) := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel hc₀ hc₀', one_mul]
      _ ≤ (μ W₀ / 2)⁻¹ * ρ F := by gcongr
  have hμE : μ Eᶜ = 0 := by
    have h1 := hμρ Eᶜ
    rw [smul_apply, hρdef, labelRestrict, smul_apply, Measure.restrict_apply hEm.compl,
      compl_inter_self, measure_empty, smul_zero, smul_zero] at h1
    exact nonpos_iff_eq_zero.1 h1
  have hacρ : μ ≪ ρ := Measure.absolutelyContinuous_of_le_smul hμρ
  have hac : μ ≪ ν := hacρ.trans hacν
  have hlabμ := hac.ae_le hlab'
  have hneμ : ∀ᵐ z ∂μ, lab z B' ≠ μ B' := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 hμE] with z hz
    exact not_not.1 hz
  exact false_of_ae_label_ne μ hμ herg lab hlabm hlabμ hB' hneμ

end Main

end Theorem18Top
end RationalBilliards
