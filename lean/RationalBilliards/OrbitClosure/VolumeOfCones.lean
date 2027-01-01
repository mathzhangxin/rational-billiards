/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.OrbitClosure.NullSets

/-!
# Lebesgue measure of cones over the area-one locus

Paper v14, tex 225–227 ("affine probability measure"), tex 768–777: a set `E` of the area-one locus
`{Ω(x, y) = 1}` of `V × V` is measured by the Lebesgue measure of the cone
`{r y | 0 < r ≤ 1, y ∈ E}` ([EMM15, p. 2]).

* `coneOn a E`: the part `a < r ≤ 1` of the cone; `coneOn 0 E` is the cone;
* `volume_coneOn`: its measure is the part `1 - a ^ dim` of the measure of the cone;
* `haar_image`: a linear bijection onto a subspace multiplies Lebesgue measure by a constant.

No `sorry`, no axiom of its own.
-/

open Set Filter Topology Metric MeasureTheory Dynamics
open scoped ENNReal Dynamics Pointwise

namespace RationalBilliards
namespace Sat22M

variable {d : ℕ}

instance : (volume : Measure (PeriodSpace d)).IsAddHaarMeasure :=
  Measure.prod.instIsAddHaarMeasure (volume : Measure (Fin d → ℝ)) (volume : Measure (Fin d → ℝ))

/-- (D) the points `r y` with `a < r ≤ 1` and `y ∈ E`; for `a = 0` the cone over `E` -/
def coneOn (a : ℝ) (E : Set (PeriodSpace d)) : Set (PeriodSpace d) :=
  {z | ∃ r : ℝ, a < r ∧ r ≤ 1 ∧ ∃ y ∈ E, z = r • y}

variable {Om : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ) →ₗ[ℝ] ℝ}

lemma continuous_form (Om : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ) →ₗ[ℝ] ℝ) :
    Continuous fun z : PeriodSpace d => Om z.1 z.2 := by
  have h1 : Continuous fun a : Fin d → ℝ => LinearMap.toContinuousLinearMap (Om a) :=
    (LinearMap.toContinuousLinearMap.toLinearMap ∘ₗ Om).continuous_of_finiteDimensional
  exact (h1.comp continuous_fst).clm_apply continuous_snd

lemma form_smul (r : ℝ) (y : PeriodSpace d) : Om (r • y).1 (r • y).2 = r ^ 2 * Om y.1 y.2 := by
  simp only [Prod.smul_fst, Prod.smul_snd, map_smul, LinearMap.smul_apply, smul_eq_mul]; ring

lemma measurableSet_coneOn {a : ℝ} (ha : 0 ≤ a) {E : Set (PeriodSpace d)} (hE : MeasurableSet E)
    (h1 : E ⊆ {y | Om y.1 y.2 = 1}) : MeasurableSet (coneOn a E) := by
  have hc := (continuous_form Om).measurable
  have h2 : coneOn a E = {z | a < √(Om z.1 z.2)} ∩ {z | √(Om z.1 z.2) ≤ 1} ∩
      (fun z : PeriodSpace d => (√(Om z.1 z.2))⁻¹ • z) ⁻¹' E := by
    ext z
    constructor
    · rintro ⟨r, hr, hr1, y, hy, rfl⟩
      have h3 : √(Om (r • y).1 (r • y).2) = r := by
        rw [form_smul, show Om y.1 y.2 = 1 from h1 hy, mul_one, Real.sqrt_sq (ha.trans hr.le)]
      refine ⟨⟨by rw [mem_ofPred_eq, h3]; exact hr, by rw [mem_ofPred_eq, h3]; exact hr1⟩, ?_⟩
      rw [mem_preimage, h3, inv_smul_smul₀ (ha.trans_lt hr).ne']
      exact hy
    · rintro ⟨⟨h3, h4⟩, h5⟩
      exact ⟨_, h3, h4, _, h5, (smul_inv_smul₀ (ha.trans_lt h3).ne' z).symm⟩
  rw [h2]
  refine ((measurableSet_lt measurable_const hc.sqrt).inter
    (measurableSet_le hc.sqrt measurable_const)).inter ?_
  exact (hc.sqrt.inv.smul measurable_id) hE

/-- **the part `a < r ≤ 1` of a cone has the part `1 - a ^ dim` of its Lebesgue measure** -/
lemma volume_coneOn {a : ℝ} (ha : 0 < a) (ha1 : a < 1) {E : Set (PeriodSpace d)}
    (hE : MeasurableSet E) (h1 : E ⊆ {y | Om y.1 y.2 = 1}) {R : ℝ} (hR : E ⊆ closedBall 0 R) :
    volume (coneOn a E) = ENNReal.ofReal (1 - a ^ Module.finrank ℝ (PeriodSpace d)) *
      volume (coneOn 0 E) := by
  set D := Module.finrank ℝ (PeriodSpace d)
  have hfin : volume (coneOn 0 E) ≠ ⊤ := by
    refine ((measure_mono fun z hz => ?_).trans_lt
      (measure_closedBall_lt_top (x := (0 : PeriodSpace d)) (r := R))).ne
    obtain ⟨r, hr, hr1, y, hy, rfl⟩ := hz
    have h2 := mem_closedBall_zero_iff.1 (hR hy)
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg hr.le]
    nlinarith [norm_nonneg y]
  have hun : coneOn 0 E = coneOn a E ∪ a • coneOn 0 E := by
    ext z
    constructor
    · rintro ⟨r, hr, hr1, y, hy, rfl⟩
      rcases lt_or_ge a r with h | h
      · exact Or.inl ⟨r, h, hr1, y, hy, rfl⟩
      · exact Or.inr ⟨(r / a) • y, ⟨r / a, div_pos hr ha, (div_le_one ha).2 h, y, hy, rfl⟩, by
          show a • (r / a) • y = r • y
          rw [smul_smul, mul_div_cancel₀ _ ha.ne']⟩
    · rintro (⟨r, hr, hr1, y, hy, rfl⟩ | ⟨_, ⟨r, hr, hr1, y, hy, rfl⟩, rfl⟩)
      · exact ⟨r, ha.trans hr, hr1, y, hy, rfl⟩
      · exact ⟨a * r, mul_pos ha hr, by nlinarith, y, hy, smul_smul _ _ _⟩
  have hdis : Disjoint (coneOn a E) (a • coneOn 0 E) := by
    refine Set.disjoint_left.2 ?_
    rintro _ ⟨r, hr, hr1, y, hy, rfl⟩ ⟨_, ⟨s, hs, hs1, w, hw, rfl⟩, h⟩
    have h2 : (a * s) • w = r • y := (smul_smul a s w).symm.trans h
    have h3 := congrArg (fun z : PeriodSpace d => Om z.1 z.2) h2
    simp only [form_smul, show Om y.1 y.2 = 1 from h1 hy, show Om w.1 w.2 = 1 from h1 hw,
      mul_one] at h3
    have h4 : a * s = r := (pow_left_inj₀ (by positivity) (ha.trans hr).le two_ne_zero).1 h3
    nlinarith
  have h2 : volume (coneOn 0 E) =
      volume (coneOn a E) + ENNReal.ofReal (a ^ D) * volume (coneOn 0 E) := by
    conv_lhs => rw [hun]
    rw [measure_union' hdis (measurableSet_coneOn ha.le hE h1), Measure.addHaar_smul,
      abs_of_nonneg (by positivity)]
  have h3 : a ^ D ≤ 1 := pow_le_one₀ ha.le ha1.le
  have h4 : ENNReal.ofReal (1 - a ^ D) * volume (coneOn 0 E) +
      ENNReal.ofReal (a ^ D) * volume (coneOn 0 E) = volume (coneOn 0 E) := by
    rw [← add_mul, ← ENNReal.ofReal_add (by linarith) (by positivity), sub_add_cancel,
      ENNReal.ofReal_one, one_mul]
  exact (ENNReal.add_left_inj (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin)).1
    (h2.symm.trans h4.symm)

/-- **a linear bijection onto a subspace multiplies Lebesgue measure by a constant** -/
lemma haar_image {n : ℕ} {L : PeriodSpace d →ₗ[ℝ] PeriodSpace n} (hL : Function.Injective L)
    {S : Submodule ℝ (PeriodSpace n)} (hS : LinearMap.range L = S) (ρ : Measure S)
    [ρ.IsAddHaarMeasure] : ∃ h : ℝ≥0∞, h ≠ ⊤ ∧ ∀ C : Set (PeriodSpace d), MeasurableSet C →
      ρ (Subtype.val ⁻¹' (L '' C)) = h * volume C := by
  subst hS
  let Λ : PeriodSpace d ≃L[ℝ] LinearMap.range L :=
    (LinearEquiv.ofInjective L hL).toContinuousLinearEquiv
  have h1 : (ρ.map Λ.symm).IsAddHaarMeasure := Λ.symm.isAddHaarMeasure_map ρ
  refine ⟨Measure.addHaarScalarFactor (ρ.map Λ.symm) volume, ENNReal.coe_ne_top, fun C hC => ?_⟩
  have h2 := Measure.isAddLeftInvariant_eq_smul (ρ.map Λ.symm) (volume : Measure (PeriodSpace d))
  have h3 := congrArg (fun m : Measure (PeriodSpace d) => m C) h2
  rw [Measure.map_apply Λ.symm.continuous.measurable hC] at h3
  have h4 : (Λ.symm ⁻¹' C) = (Subtype.val ⁻¹' (L '' C) : Set (LinearMap.range L)) := by
    ext v
    constructor
    · intro hv
      exact ⟨_, hv, congrArg Subtype.val (Λ.apply_symm_apply v)⟩
    · rintro ⟨w, hw, hwv⟩
      have h5 : Λ w = v := Subtype.ext hwv
      rw [mem_preimage, ← h5, Λ.symm_apply_apply]; exact hw
  rw [← h4]
  exact h3

/-- the weight of `a < r ≤ 1` -/
lemma radial_Ioc {n : ℕ} (hn : 1 ≤ n) {a : {r : ℝ // 0 < r}} (ha : (a : ℝ) < 1) :
    radialWeightMeasure n (Ioc a 1) ≠ 0 ∧ radialWeightMeasure n (Ioc a 1) ≠ ⊤ := by
  constructor
  · intro h0
    have h1 : Iic (1 : {r : ℝ // 0 < r}) ⊆ Iic a ∪ Ioc a 1 := fun r hr =>
      (le_or_gt r a).imp id fun h => ⟨h, hr⟩
    have h2 := (measure_mono (μ := radialWeightMeasure n) h1).trans (measure_union_le _ _)
    rw [h0, add_zero, radialWeightMeasure_apply_Iic hn, radialWeightMeasure_apply_Iic hn] at h2
    have h3 : ((1 : {r : ℝ // 0 < r}) : ℝ) ^ (2 * n) ≤ (a : ℝ) ^ (2 * n) :=
      (ENNReal.ofReal_le_ofReal_iff (pow_nonneg a.2.le _)).1 h2
    have h4 : (a : ℝ) ^ (2 * n) < 1 := pow_lt_one₀ a.2.le ha (by omega)
    have h5 : ((1 : {r : ℝ // 0 < r}) : ℝ) = 1 := rfl
    rw [h5, one_pow] at h3
    linarith
  · refine ((measure_mono Ioc_subset_Iic_self).trans_lt ?_).ne
    rw [radialWeightMeasure_apply_Iic hn]; exact ENNReal.ofReal_lt_top

end Sat22M
end RationalBilliards
