/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import PaperLib.Dynamics.HomogeneousTeichmullerRigidity.EskinMirzakhaniMohammadi

/-!
# Lebesgue measure on a cone in projective coordinates

"Use product coordinates `Z(p, y) = (p / Ω(p, y), y)` … Its density in `p` is proportional to
`Ω(p, y)^{-dim V}`, by the radial Jacobian … slicing the coned Lebesgue measure at area one
contributes a factor depending only on `y`."

* `lintegral_radial`: polar coordinates `X = s (x₀ + ι u)` on a half space of a vector space of
  dimension `n + 1`: `dX = κ sⁿ ds du`.
* `lintegral_cone`: on pairs, `(Y, X) = (r y, (r / D(u, y)) (x₀ + ι u))`, `D(u, y) = Ω(x₀ + ι u,
  y)`: `dX dY = κ 2 r^{2n+1} D(u, y)^{-(n+1)} dr du dy`.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace RationalBilliards
namespace Sat9Box

/-- two Haar measures are proportional -/
theorem haar_eq_smul {G : Type*} [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
    [MeasurableSpace G] [BorelSpace G] [LocallyCompactSpace G] [SecondCountableTopology G]
    (μ ν : Measure G) [μ.IsAddHaarMeasure] [ν.IsAddHaarMeasure] :
    ∃ κ : ℝ≥0∞, κ ≠ 0 ∧ κ ≠ ∞ ∧ μ = κ • ν :=
  ⟨(Measure.addHaarScalarFactor μ ν : ℝ≥0∞),
    by simpa using (Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure μ ν).ne',
    ENNReal.coe_ne_top, Measure.isAddLeftInvariant_eq_smul μ ν⟩

variable {n N : ℕ}

/-- scaling of an integral over `ℝⁿ` -/
lemma lintegral_smul_eq {s : ℝ} (hs : 0 < s) (f : (Fin n → ℝ) → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ v, f v = ENNReal.ofReal (s ^ n) * ∫⁻ u, f (s • u) := by
  have h1 : ∫⁻ u, f (s • u) = ∫⁻ v, f v ∂((volume : Measure (Fin n → ℝ)).map fun u => s • u) :=
    (lintegral_map hf (measurable_const_smul s)).symm
  have h2 := Measure.map_addHaar_smul (volume : Measure (Fin n → ℝ)) hs.ne'
  rw [Module.finrank_fin_fun] at h2
  rw [h1, h2, lintegral_smul_measure, smul_eq_mul, ← mul_assoc,
    ← ENNReal.ofReal_mul (by positivity), abs_of_pos (by positivity), mul_inv_cancel₀ (by
    positivity), ENNReal.ofReal_one, one_mul]

/-- **Polar coordinates in projective form** -/
theorem lintegral_radial (hN : N = n + 1) {x₀ : Fin N → ℝ} {ι : (Fin n → ℝ) →ₗ[ℝ] (Fin N → ℝ)}
    (hι : Function.Injective ι) {l : (Fin N → ℝ) →ₗ[ℝ] ℝ} (hlx : l x₀ = 1)
    (hlι : ∀ u, l (ι u) = 0) :
    ∃ κ : ℝ≥0∞, κ ≠ 0 ∧ κ ≠ ∞ ∧ ∀ h : (Fin N → ℝ) → ℝ≥0∞, Measurable h →
      (∀ X, h X ≠ 0 → 0 < l X) →
      ∫⁻ X, h X = κ * ∫⁻ u, ∫⁻ s in Ioi (0 : ℝ),
        ENNReal.ofReal (s ^ n) * h (s • (x₀ + ι u)) := by
  let L₀ : (ℝ × (Fin n → ℝ)) →ₗ[ℝ] (Fin N → ℝ) :=
    (LinearMap.toSpanSingleton ℝ _ x₀) ∘ₗ LinearMap.fst ℝ _ _ + ι ∘ₗ LinearMap.snd ℝ _ _
  have hL₀ : ∀ z, L₀ z = z.1 • x₀ + ι z.2 := fun z => rfl
  have hlL : ∀ z, l (L₀ z) = z.1 := fun z => by
    rw [hL₀, map_add, map_smul, hlx, hlι, smul_eq_mul, mul_one, add_zero]
  have hinj : Function.Injective L₀ := by
    intro z z' h
    have h1 : z.1 = z'.1 := by rw [← hlL, ← hlL, h]
    rw [hL₀, hL₀, h1] at h
    exact Prod.ext h1 (hι (add_left_cancel h))
  have hdim : Module.finrank ℝ (ℝ × (Fin n → ℝ)) = Module.finrank ℝ (Fin N → ℝ) := by
    rw [Module.finrank_prod, Module.finrank_self, Module.finrank_fin_fun, Module.finrank_fin_fun,
      hN, add_comm]
  let L : (ℝ × (Fin n → ℝ)) ≃L[ℝ] (Fin N → ℝ) :=
    (LinearEquiv.ofInjectiveOfFinrankEq L₀ hinj hdim).toContinuousLinearEquiv
  have hL : ∀ z, L z = z.1 • x₀ + ι z.2 := fun z => rfl
  have hH : (volume : Measure (ℝ × (Fin n → ℝ))).IsAddHaarMeasure :=
    Measure.prod.instIsAddHaarMeasure _ _
  have hH2 : (volume.map L).IsAddHaarMeasure := L.isAddHaarMeasure_map volume
  obtain ⟨κ, hκ0, hκt, hκ⟩ := haar_eq_smul
    (volume : Measure (Fin N → ℝ)) (volume.map L)
  refine ⟨κ, hκ0, hκt, fun h hh hsupp => ?_⟩
  have hιm : Measurable ι := ι.continuous_of_finiteDimensional.measurable
  have hm2 : Measurable fun z : ℝ × (Fin n → ℝ) => h (z.1 • x₀ + ι z.2) := hh.comp (by fun_prop)
  have hz : ∀ s ≤ (0 : ℝ), ∀ v, h (s • x₀ + ι v) = 0 := fun s hs v => by
    by_contra hcon
    have h1 := hsupp _ hcon
    rw [map_add, map_smul, hlx, hlι, smul_eq_mul, mul_one, add_zero] at h1
    exact absurd h1 (not_lt.2 hs)
  have hm3 : Measurable fun z : (Fin n → ℝ) × ℝ =>
      ENNReal.ofReal (z.2 ^ n) * h (z.2 • (x₀ + ι z.1)) :=
    (ENNReal.measurable_ofReal.comp (measurable_snd.pow_const n)).mul (hh.comp (by fun_prop))
  conv_lhs => rw [hκ, lintegral_smul_measure, lintegral_map hh L.continuous.measurable]
  rw [smul_eq_mul]
  congr 1
  calc ∫⁻ z, h (L z) = ∫⁻ s : ℝ, ∫⁻ v, h (s • x₀ + ι v) := by
        rw [Measure.volume_eq_prod]
        exact lintegral_prod _ hm2.aemeasurable
    _ = ∫⁻ s in Ioi (0 : ℝ), ∫⁻ v, h (s • x₀ + ι v) := by
        rw [← lintegral_indicator measurableSet_Ioi]
        refine lintegral_congr fun s => ?_
        by_cases hs : s ∈ Ioi (0 : ℝ)
        · rw [indicator_of_mem hs]
        · rw [indicator_of_notMem hs]
          simp only [hz s (not_lt.1 hs), lintegral_zero]
    _ = ∫⁻ s in Ioi (0 : ℝ), ∫⁻ u, ENNReal.ofReal (s ^ n) * h (s • (x₀ + ι u)) := by
        refine setLIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
        have h1 : Measurable fun v => h (s • x₀ + ι v) := hh.comp (by fun_prop)
        have h2 : Measurable fun u => h (s • (x₀ + ι u)) := hh.comp (by fun_prop)
        show ∫⁻ v, h (s • x₀ + ι v) = _
        rw [lintegral_smul_eq hs _ h1, lintegral_const_mul _ h2]
        simp only [map_smul, smul_add]
    _ = _ := by
        rw [lintegral_lintegral_swap]
        exact (hm3.comp measurable_swap).aemeasurable

/-- the substitution `s = r² / D` on the half line -/
lemma lintegral_sq_div {D : ℝ} (hD : 0 < D) (f : ℝ → ℝ≥0∞) :
    ∫⁻ s in Ioi (0 : ℝ), f s =
      ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (2 * r / D) * f (r ^ 2 / D) := by
  have himg : (fun r : ℝ => r ^ 2 / D) '' Ioi 0 = Ioi 0 := by
    ext s
    constructor
    · rintro ⟨r, hr, rfl⟩
      exact div_pos (pow_pos hr 2) hD
    · intro hs
      have hs' : 0 < s := hs
      exact ⟨√(s * D), Real.sqrt_pos.2 (mul_pos hs' hD), by
        simp only [Real.sq_sqrt (mul_pos hs' hD).le]; field_simp⟩
  have hinj : InjOn (fun r : ℝ => r ^ 2 / D) (Ioi 0) := by
    intro r hr r' hr' h
    have h1 : r ^ 2 = r' ^ 2 := by
      have := congrArg (· * D) h
      simpa [div_mul_cancel₀ _ hD.ne'] using this
    exact (sq_eq_sq₀ (le_of_lt hr) (le_of_lt hr')).1 h1
  have hd : ∀ r ∈ Ioi (0 : ℝ), HasDerivWithinAt (fun r : ℝ => r ^ 2 / D) (2 * r / D) (Ioi 0) r := by
    intro r _
    have h := ((hasDerivAt_pow 2 r).div_const D).hasDerivWithinAt (s := Ioi 0)
    simpa using h
  have h := lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi hd hinj f
  rw [himg] at h
  rw [h]
  refine setLIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
  have hr' : 0 < r := hr
  rw [abs_of_pos (by positivity)]

/-- **Coned Lebesgue measure in the coordinates `(r, u, y)`** (tex 5000–5012). -/
theorem lintegral_cone (hN : N = n + 1) {x₀ : Fin N → ℝ}
    {ι : (Fin n → ℝ) →ₗ[ℝ] (Fin N → ℝ)} (hι : Function.Injective ι)
    {Ω : (Fin N → ℝ) →ₗ[ℝ] (Fin N → ℝ) →ₗ[ℝ] ℝ} {y₀ : Fin N → ℝ} (hx₀ : Ω x₀ y₀ = 1)
    (hιy : ∀ u, Ω (ι u) y₀ = 0) :
    ∃ κ : ℝ≥0∞, κ ≠ 0 ∧ κ ≠ ∞ ∧ ∀ g : (Fin N → ℝ) × (Fin N → ℝ) → ℝ≥0∞, Measurable g →
      (∀ z, g z ≠ 0 → 0 < Ω z.2 y₀ ∧ 0 < Ω z.2 z.1) →
      ∫⁻ z, g z = κ * ∫⁻ u, ∫⁻ r in Ioi (0 : ℝ), ∫⁻ y in {y | 0 < Ω (x₀ + ι u) y},
        ENNReal.ofReal (2 * r ^ (2 * n + 1)) * ENNReal.ofReal ((Ω (x₀ + ι u) y ^ (n + 1))⁻¹) *
          g (r • y, (r / Ω (x₀ + ι u) y) • (x₀ + ι u)) := by
  obtain ⟨κ, hκ0, hκt, hκ⟩ := lintegral_radial hN hι (l := Ω.flip y₀) hx₀ hιy
  refine ⟨κ, hκ0, hκt, fun g hg hsupp => ?_⟩
  have hιm : Measurable ι := ι.continuous_of_finiteDimensional.measurable
  have hΩc : ∀ x, Measurable (Ω x) := fun x => (Ω x).continuous_of_finiteDimensional.measurable
  have hg1 : Measurable fun z : ((Fin N → ℝ) × (Fin n → ℝ)) × ℝ =>
      ENNReal.ofReal (z.2 ^ n) * g (z.1.1, z.2 • (x₀ + ι z.1.2)) :=
    (ENNReal.measurable_ofReal.comp (measurable_snd.pow_const n)).mul (hg.comp (by fun_prop))
  rw [Measure.volume_eq_prod, lintegral_prod _ hg.aemeasurable]
  have h1 : ∀ Y, ∫⁻ X, g (Y, X) = κ * ∫⁻ u, ∫⁻ s in Ioi (0 : ℝ),
      ENNReal.ofReal (s ^ n) * g (Y, s • (x₀ + ι u)) := fun Y =>
    hκ (fun X => g (Y, X)) (hg.comp (by fun_prop)) fun X hX => (hsupp _ hX).1
  simp only [h1]
  rw [lintegral_const_mul' _ _ hκt]
  congr 1
  rw [lintegral_lintegral_swap hg1.lintegral_prod_right'.aemeasurable]
  refine lintegral_congr fun u => ?_
  set p := x₀ + ι u with hp
  set S : Set (Fin N → ℝ) := {y | 0 < Ω p y} with hS
  have hSm : MeasurableSet S := measurableSet_lt measurable_const (hΩc p)
  have h2 : ∀ Y, ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (s ^ n) * g (Y, s • p) =
      ∫⁻ r in Ioi (0 : ℝ), S.indicator (fun Y => ENNReal.ofReal (2 * r / Ω p Y) *
        (ENNReal.ofReal ((r ^ 2 / Ω p Y) ^ n) * g (Y, (r ^ 2 / Ω p Y) • p))) Y := by
    intro Y
    by_cases hY : Y ∈ S
    · rw [lintegral_sq_div hY]
      refine setLIntegral_congr_fun measurableSet_Ioi fun r _ => ?_
      simp only [indicator_of_mem hY]
      rfl
    · simp only [indicator_of_notMem hY, lintegral_zero]
      rw [setLIntegral_congr_fun measurableSet_Ioi (g := fun _ => 0), lintegral_zero]
      intro s hs
      have h3 : g (Y, s • p) = 0 := by
        by_contra hcon
        have h4 := (hsupp _ hcon).2
        simp only [map_smul, LinearMap.smul_apply, smul_eq_mul] at h4
        exact hY ((mul_pos_iff_of_pos_left hs).1 h4)
      simp only [h3, mul_zero]
  simp only [h2]
  have hG : Measurable fun z : (Fin N → ℝ) × ℝ => S.indicator (fun Y =>
      ENNReal.ofReal (2 * z.2 / Ω p Y) * (ENNReal.ofReal ((z.2 ^ 2 / Ω p Y) ^ n) *
        g (Y, (z.2 ^ 2 / Ω p Y) • p))) z.1 := by
    have h5 : (fun z : (Fin N → ℝ) × ℝ => S.indicator (fun Y =>
        ENNReal.ofReal (2 * z.2 / Ω p Y) * (ENNReal.ofReal ((z.2 ^ 2 / Ω p Y) ^ n) *
          g (Y, (z.2 ^ 2 / Ω p Y) • p))) z.1) =
        (Prod.fst ⁻¹' S).indicator fun z : (Fin N → ℝ) × ℝ =>
          ENNReal.ofReal (2 * z.2 / Ω p z.1) * (ENNReal.ofReal ((z.2 ^ 2 / Ω p z.1) ^ n) *
            g (z.1, (z.2 ^ 2 / Ω p z.1) • p)) := by
      ext z; by_cases hz : z.1 ∈ S
      · rw [indicator_of_mem hz, indicator_of_mem (show z ∈ Prod.fst ⁻¹' S from hz)]
      · rw [indicator_of_notMem hz, indicator_of_notMem (show z ∉ Prod.fst ⁻¹' S from hz)]
    rw [h5]
    have h6 : Measurable fun z : (Fin N → ℝ) × ℝ => Ω p z.1 := (hΩc p).comp measurable_fst
    refine Measurable.indicator ?_ (measurable_fst hSm)
    exact (ENNReal.measurable_ofReal.comp ((measurable_snd.const_mul 2).div h6)).mul
      ((ENNReal.measurable_ofReal.comp (((measurable_snd.pow_const 2).div h6).pow_const n)).mul
        (hg.comp (measurable_fst.prodMk (((measurable_snd.pow_const 2).div h6).smul_const p))))
  rw [lintegral_lintegral_swap hG.aemeasurable]
  refine setLIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
  have hr' : 0 < r := hr
  have h7 := hG.comp (measurable_id.prodMk (measurable_const (a := r)))
  simp only [Function.comp_def, id_eq] at h7
  rw [lintegral_smul_eq hr' _ h7, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_indicator hSm]
  refine lintegral_congr fun y => ?_
  have h8 : r • y ∈ S ↔ y ∈ S := by
    simp only [hS, mem_ofPred_eq, map_smul, smul_eq_mul]
    exact mul_pos_iff_of_pos_left hr'
  by_cases hy : y ∈ S
  · simp only [indicator_of_mem (h8.2 hy), indicator_of_mem hy]
    have hy' : 0 < Ω p y := hy
    have h9 : r ^ 2 / Ω p (r • y) = r / Ω p y := by
      rw [map_smul, smul_eq_mul]; field_simp
    have h10 : Ω p (r • y) = r * Ω p y := by rw [map_smul, smul_eq_mul]
    have h11 : r ^ N = r ^ (n + 1) := by rw [hN]
    rw [h9, h10, h11, ← mul_assoc, ← mul_assoc]
    congr 1
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [div_pow]
    field_simp
    ring
  · simp only [indicator_of_notMem (fun h => hy (h8.1 h)),
      indicator_of_notMem hy, mul_zero]

end Sat9Box
end RationalBilliards
