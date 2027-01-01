/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec02_Criterion.CircleMeasure
import RationalBilliards.Sec14_Billiards.PlaneInvariant
import RationalBilliards.Sec14_Billiards.Squeeze

/-!
# Counting from circle limits (Proposition 14.1, abstract form)

`mean_measure_eq_smul_volume`: the Siegel–Veech formula of Proposition 14.1: the mean of the
measures `ξ z`, equivariant under `SL(2, ℝ)`, is a multiple of Lebesgue measure on the plane.
-/

open MeasureTheory Filter Topology Set Real
open scoped ENNReal MatrixGroups

namespace RationalBilliards

open Squeeze

/-! ### The asymptotic -/

lemma Squeeze.xi_nonneg {ι : Type*} (w : ι → ℂ) : 0 ≤ xi w := by
  unfold xi
  positivity

section Asymptotic

variable {Y : Type*} [TopologicalSpace Y] [MulAction SL(2, ℝ) Y] [ContinuousSMul SL(2, ℝ) Y]
  [MeasurableSpace Y] [BorelSpace Y]

/-- The circular mean `I(L)` of the exact squeeze is the first moment of `Ξ = ξ_·(W)` for the
circle measure at time `log L`. -/
lemma circleMean_eq_toReal_lintegral (z₀ : Y) {ι : Type*} (v : ι → ℂ) (Ξ : Y → ℝ≥0∞)
    (hΞ : Measurable Ξ)
    (hequiv : ∀ t θ : ℝ, Ξ ((SL2.aSL t * SL2.rSL θ) • z₀) =
      ENNReal.ofReal (xi fun i => aAct t (Complex.exp (θ * Complex.I) * v i)))
    (L : ℝ) :
    circleMean v L = (∫⁻ z, Ξ z ∂(circleMeasure (Real.log L) z₀)).toReal := by
  have hG : Measurable fun θ : ℝ => Ξ ((SL2.aSL (Real.log L) * SL2.rSL θ) • z₀) :=
    hΞ.comp (continuous_circle (Real.log L) z₀).measurable
  have hf : ∀ θ : ℝ, xi (fun i => aAct (Real.log L) (Complex.exp (θ * Complex.I) * v i)) =
      (Ξ ((SL2.aSL (Real.log L) * SL2.rSL θ) • z₀)).toReal := fun θ => by
    rw [hequiv, ENNReal.toReal_ofReal (xi_nonneg _)]
  have hπ : (0 : ℝ) ≤ 2 * π := by positivity
  rw [lintegral_circleMeasure hΞ, Moduli.circleAvg, circleMean]
  simp only [hf]
  rw [intervalIntegral.integral_of_le hπ, integral_toReal hG.aemeasurable
    (ae_of_all _ fun θ => by rw [hequiv]; exact ENNReal.ofReal_lt_top), ENNReal.toReal_mul,
    ENNReal.toReal_inv, ENNReal.toReal_ofReal hπ, one_div]

end Asymptotic

/-! ### The Siegel–Veech formula -/

/-- **Proposition 14.1, the Siegel–Veech formula (abstract form).**  `ξ z` is the (symmetrized)
measure of the cylinder vectors of `z`, on `ℝ × ℝ`.  If `ξ` is equivariant under the two shear
groups, `m` is invariant under them, the mean measure is finite on compacts and `ξ z` has no
atom at the origin, then the mean measure is `c • volume`; and `c > 0` as soon as `ξ z ≠ 0` on a
set of positive measure. -/
theorem mean_measure_eq_smul_volume {Y : Type*} [MeasurableSpace Y] [MulAction SL(2, ℝ) Y]
    (m : Measure Y) [IsProbabilityMeasure m] (ξ : Y → Measure (ℝ × ℝ))
    (hξ : ∀ E, MeasurableSet E → Measurable fun z => ξ z E)
    (hu_meas : ∀ s : ℝ, Measurable fun z : Y => SL2.uSL s • z)
    (hubar_meas : ∀ s : ℝ, Measurable fun z : Y => SL2.ubarSL s • z)
    (hmu : ∀ s : ℝ, m.map (fun z => SL2.uSL s • z) = m)
    (hmubar : ∀ s : ℝ, m.map (fun z => SL2.ubarSL s • z) = m)
    (hξu : ∀ s z, ξ (SL2.uSL s • z) = (ξ z).map fun p : ℝ × ℝ => (p.1 + s * p.2, p.2))
    (hξubar : ∀ s z, ξ (SL2.ubarSL s • z) = (ξ z).map fun p : ℝ × ℝ => (p.1, p.2 + s * p.1))
    (hfin : ∀ K : Set (ℝ × ℝ), IsCompact K → ∫⁻ z, ξ z K ∂m ≠ ⊤)
    (h0 : ∀ z, ξ z {(0, 0)} = 0) :
    ∃ c : ℝ≥0∞, c ≠ ⊤ ∧ (∀ E, MeasurableSet E → ∫⁻ z, ξ z E ∂m = c * volume E) ∧
      (0 < m {z | ξ z ≠ 0} → 0 < c) := by
  have hξm : Measurable ξ := Measure.measurable_of_measurable_coe ξ hξ
  -- the mean measure
  obtain ⟨M, hM⟩ : ∃ M : Measure (ℝ × ℝ), M = Measure.bind m ξ := ⟨_, rfl⟩
  have hMapp : ∀ E, MeasurableSet E → M E = ∫⁻ z, ξ z E ∂m := fun E hE => by
    rw [hM, Measure.bind_apply hE hξm.aemeasurable]
  -- equivariance of `ξ` and invariance of `m` make the mean measure invariant
  have hinv : ∀ (f : ℝ × ℝ → ℝ × ℝ) (g : Y → Y), Measurable f → Measurable g → m.map g = m →
      (∀ z, ξ (g z) = (ξ z).map f) → M.map f = M := by
    intro f g hf hg hmg hξg
    ext E hE
    rw [Measure.map_apply hf hE, hMapp _ (hf hE), hMapp E hE]
    conv_rhs => rw [← hmg, lintegral_map (hξ E hE) hg]
    refine lintegral_congr fun z => ?_
    rw [hξg, Measure.map_apply hf hE]
  have hfc : IsFiniteMeasureOnCompacts M := ⟨fun K hK => by
    rw [hMapp K hK.isClosed.measurableSet]
    exact (hfin K hK).lt_top⟩
  have h0' : M {(0, 0)} = 0 := by
    rw [hMapp _ (measurableSet_singleton _)]
    simp only [h0, lintegral_zero]
  obtain ⟨c, hc, hMc⟩ := eq_smul_volume_of_shear_invariant M
    (fun s => hinv _ _ (by fun_prop) (hu_meas s) (hmu s) (hξu s))
    (fun s => hinv _ _ (by fun_prop) (hubar_meas s) (hmubar s) (hξubar s)) h0'
  refine ⟨c, hc, fun E hE => ?_, fun hpos => ?_⟩
  · rw [← hMapp E hE, hMc, smul_apply, smul_eq_mul]
  · -- if `c = 0`, the mean measure vanishes, so `ξ z = 0` almost everywhere
    by_contra hc0
    have hc0' : c = 0 := le_antisymm (not_lt.1 hc0) bot_le
    have hz : ∫⁻ z, ξ z univ ∂m = 0 := by
      rw [← hMapp _ MeasurableSet.univ, hMc, hc0', zero_smul]
      rfl
    have hae := (lintegral_eq_zero_iff (hξ univ MeasurableSet.univ)).1 hz
    have hnull : m {z | ξ z ≠ 0} = 0 := by
      refine measure_mono_null (fun z hz => ?_) (ae_iff.1 hae)
      have hz' : ξ z ≠ 0 := hz
      exact fun h => hz' (Measure.measure_univ_eq_zero.1 h)
    exact hpos.ne' hnull

end RationalBilliards
