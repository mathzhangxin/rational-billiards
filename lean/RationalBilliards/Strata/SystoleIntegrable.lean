/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec04_Walks.FrameMapOnStratum
import RationalBilliards.Sec02_Criterion.Labels

/-!
# The inverse systole is integrable: from the circle averages

`sys^{-α} ∈ L¹(μ)` for an ergodic probability measure `μ` ([NRW20, Theorem 2.3], last sentence),
from the bound for the circle averages: by Birkhoff's theorem for `a_1` an ergodic measure is
controlled by the circle averages (`Sat15.lintegral_le_of_circleAvg`,
`Sat15.systole_integrable_of_circle`).
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal MatrixGroups

namespace RationalBilliards
namespace Sat15

open Dynamics Moduli

section Abstract

variable {Y : Type*} [TopologicalSpace Y] [SecondCountableTopology Y] [T2Space Y]
  [MeasurableSpace Y] [BorelSpace Y] [MulAction SL(2, ℝ) Y] [ContinuousSMul SL(2, ℝ) Y]

omit [TopologicalSpace Y] [SecondCountableTopology Y] [T2Space Y] [MeasurableSpace Y]
  [BorelSpace Y] [ContinuousSMul SL(2, ℝ) Y] in
lemma aSL_one_iterate (k : ℕ) (y : Y) :
    (fun y : Y => SL2.aSL 1 • y)^[k] y = SL2.aSL k • y := by
  induction k with
  | zero => simp [SL2.aSL_zero]
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, smul_smul, SL2.aSL_mul, Nat.cast_succ, add_comm]

/-- **An ergodic measure is controlled by circle averages**: if the circle averages of `f ≥ 0` are
at most `C` at the points of a set of positive measure, then `∫ f ≤ C` -/
theorem lintegral_le_of_circleAvg (μ : Measure Y) [IsProbabilityMeasure μ]
    [μ.InnerRegularCompactLTTop] [ErgodicSMul SL(2, ℝ) Y μ] {f : Y → ℝ≥0∞} (hf : Measurable f)
    {K : Set Y} (hK : μ K ≠ 0) {C : ℝ≥0∞} (h : ∀ x ∈ K, ∀ t : ℝ, 0 < t → circleAvg t f x ≤ C) :
    ∫⁻ y, f y ∂μ ≤ C := by
  -- the bounded case
  suffices H : ∀ M : ℕ, ∫⁻ y, min (f y) M ∂μ ≤ C by
    have h1 : ∀ y, f y = ⨆ M : ℕ, min (f y) M := fun y => by
      refine le_antisymm ?_ (iSup_le fun M => min_le_left _ _)
      refine le_of_forall_lt fun c hc => ?_
      obtain ⟨M, hM⟩ := ENNReal.exists_nat_gt (hc.trans_le le_top).ne
      exact lt_iSup_iff.2 ⟨M, lt_min hc hM⟩
    calc ∫⁻ y, f y ∂μ = ∫⁻ y, ⨆ M : ℕ, min (f y) M ∂μ := lintegral_congr h1
      _ = ⨆ M : ℕ, ∫⁻ y, min (f y) M ∂μ := lintegral_iSup (fun M => hf.min measurable_const)
          fun M N hMN y => min_le_min le_rfl (by exact_mod_cast hMN)
      _ ≤ C := iSup_le H
  intro M
  set F : Y → ℝ≥0∞ := fun y => min (f y) M with hF
  have hFm : Measurable F := hf.min measurable_const
  have hFM : ∀ y, F y ≤ M := fun y => min_le_right _ _
  have hFt : ∀ y, F y ≠ ∞ := fun y => ((hFM y).trans_lt (ENNReal.natCast_lt_top M)).ne
  set G : Y → ℝ := fun y => (F y).toReal with hG
  have hGm : Measurable G := hFm.ennreal_toReal
  have hGi : Integrable G μ := Integrable.of_bound hGm.aestronglyMeasurable M
    (ae_of_all _ fun y => by
    rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
    exact ENNReal.toReal_le_of_le_ofReal (Nat.cast_nonneg M) (by simpa using hFM y))
  have hint : ENNReal.ofReal (∫ y, G y ∂μ) = ∫⁻ y, F y ∂μ := by
    rw [ofReal_integral_eq_lintegral_ofReal hGi (ae_of_all _ fun y => ENNReal.toReal_nonneg)]
    exact lintegral_congr fun y => ENNReal.ofReal_toReal (hFt y)
  -- Birkhoff averages in `[0, ∞]`
  set S : ℕ → Y → ℝ≥0∞ := fun n y =>
    (n : ℝ≥0∞)⁻¹ * ∑ k ∈ Finset.range n, F (SL2.aSL k • y) with hS
  have hSm : ∀ n, Measurable (S n) := fun n => measurable_const.mul
    (Finset.measurable_sum _ fun k _ => hFm.comp (measurable_const_smul _))
  set E : Set Y := {y | Tendsto (fun n => S n y) atTop (𝓝 (∫⁻ y, F y ∂μ))} with hE
  have hEm : MeasurableSet E := measurableSet_tendsto (𝓝 _) hSm
  have hE0 : ∀ᵐ y ∂μ, y ∈ E := by
    filter_upwards [ae_tendsto_birkhoffAverage_integral (ergodic_aSL_one μ) hGi] with y hy
    have h2 := (ENNReal.continuous_ofReal.tendsto _).comp hy
    rw [hint] at h2
    refine h2.congr fun n => ?_
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [S, birkhoffAverage]
    simp only [Function.comp_apply, S, birkhoffAverage, birkhoffSum, smul_eq_mul]
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_inv_of_pos (by exact_mod_cast hn),
      ENNReal.ofReal_natCast, ENNReal.ofReal_sum_of_nonneg fun _ _ => ENNReal.toReal_nonneg]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [aSL_one_iterate]
    exact ENNReal.ofReal_toReal (hFt _)
  -- almost every point is generic in almost every direction
  let I : Measure ℝ := volume.restrict (Ioc 0 (2 * Real.pi))
  have hrot : Continuous fun q : Y × ℝ => SL2.rSL q.2 • q.1 :=
    (SL2.continuous_rSL.comp continuous_snd).smul continuous_fst
  have hae : ∀ᵐ x ∂μ, ∀ᵐ θ ∂I, SL2.rSL θ • x ∈ E := by
    have h3 : ∀ᵐ q ∂(μ.prod I), SL2.rSL q.2 • q.1 ∈ E := by
      rw [ae_iff]
      have hm : MeasurableSet {q : Y × ℝ | ¬ SL2.rSL q.2 • q.1 ∈ E} := hrot.measurable hEm.compl
      rw [Measure.prod_apply_symm hm]
      refine (lintegral_congr fun θ => ?_).trans lintegral_zero
      have h4 := (measurePreserving_smul (SL2.rSL θ) μ).measure_preimage hEm.compl.nullMeasurableSet
      exact h4.trans (ae_iff.1 hE0)
    exact Measure.ae_ae_of_ae_prod h3
  obtain ⟨x, hxK, hx⟩ : ∃ x ∈ K, ∀ᵐ θ ∂I, SL2.rSL θ • x ∈ E := by
    by_contra hne
    have h5 : K ⊆ {x | ¬ ∀ᵐ θ ∂I, SL2.rSL θ • x ∈ E} := fun x hx h => hne ⟨x, hx, h⟩
    exact hK (measure_mono_null h5 (ae_iff.1 hae))
  -- Fatou
  have hpi : ENNReal.ofReal (2 * Real.pi) ≠ 0 := by
    simp only [ne_eq, ENNReal.ofReal_eq_zero, not_le]; positivity
  have hI : I univ = ENNReal.ofReal (2 * Real.pi) := by simp [I]
  have hk : ∀ k : ℕ, 0 < k → (ENNReal.ofReal (2 * Real.pi))⁻¹ *
      ∫⁻ θ, F (SL2.aSL k • SL2.rSL θ • x) ∂I ≤ C := fun k hk => by
    refine le_trans ?_ (h x hxK k (by exact_mod_cast hk))
    unfold circleAvg
    gcongr with θ
    rw [smul_smul]
    exact min_le_left _ _
  have hk0 : (ENNReal.ofReal (2 * Real.pi))⁻¹ *
      ∫⁻ θ, F (SL2.aSL (0 : ℕ) • SL2.rSL θ • x) ∂I ≤ M := by
    calc _ ≤ (ENNReal.ofReal (2 * Real.pi))⁻¹ * ∫⁻ _, M ∂I := by gcongr; exact hFM _
      _ = M := by
        rw [lintegral_const, hI, mul_left_comm, ENNReal.inv_mul_cancel hpi ENNReal.ofReal_ne_top,
          mul_one]
  have hrx : Measurable fun θ : ℝ => SL2.rSL θ • x :=
    (SL2.continuous_rSL.smul continuous_const).measurable
  have hFk : ∀ k : ℕ, Measurable fun θ : ℝ => F (SL2.aSL k • SL2.rSL θ • x) := fun k =>
    hFm.comp ((measurable_const_smul (SL2.aSL (k : ℝ))).comp hrx)
  have hbound : ∀ n : ℕ, 0 < n → (ENNReal.ofReal (2 * Real.pi))⁻¹ *
      ∫⁻ θ, S n (SL2.rSL θ • x) ∂I ≤ (n : ℝ≥0∞)⁻¹ * M + C := fun n hn => by
    simp only [S]
    rw [lintegral_const_mul _ (Finset.measurable_sum _ fun k _ => hFk k),
      lintegral_finsetSum _ fun k _ => hFk k, mul_left_comm, Finset.mul_sum]
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    rw [Finset.sum_range_succ', mul_add, add_comm]
    refine add_le_add (mul_le_mul' le_rfl hk0) ?_
    calc _ ≤ ((n.succ : ℕ) : ℝ≥0∞)⁻¹ * ∑ _k ∈ Finset.range n, C :=
          mul_le_mul' le_rfl (Finset.sum_le_sum fun k _ => hk (k + 1) k.succ_pos)
      _ ≤ ((n.succ : ℕ) : ℝ≥0∞)⁻¹ * ((n.succ : ℕ) * C) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          gcongr
          exact n.le_succ
      _ = C := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel (by simp) (ENNReal.natCast_ne_top _), one_mul]
  have hlim : Tendsto (fun n : ℕ => (n : ℝ≥0∞)⁻¹ * M + C) atTop (𝓝 C) := by
    have h5 : Tendsto (fun n : ℕ => (n : ℝ≥0∞)⁻¹ * M) atTop (𝓝 (0 * M)) :=
      ENNReal.Tendsto.mul_const ENNReal.tendsto_inv_nat_nhds_zero
        (Or.inr (ENNReal.natCast_ne_top M))
    rw [zero_mul] at h5
    simpa using h5.add (tendsto_const_nhds (x := C))
  calc ∫⁻ y, F y ∂μ = (ENNReal.ofReal (2 * Real.pi))⁻¹ * ∫⁻ _, (∫⁻ y, F y ∂μ) ∂I := by
        rw [lintegral_const, hI, mul_left_comm, ENNReal.inv_mul_cancel hpi ENNReal.ofReal_ne_top,
          mul_one]
    _ = (ENNReal.ofReal (2 * Real.pi))⁻¹ *
          ∫⁻ θ, liminf (fun n => S n (SL2.rSL θ • x)) atTop ∂I := by
        congr 1
        refine lintegral_congr_ae ?_
        filter_upwards [hx] with θ hθ using (Tendsto.liminf_eq hθ).symm
    _ ≤ (ENNReal.ofReal (2 * Real.pi))⁻¹ *
          liminf (fun n => ∫⁻ θ, S n (SL2.rSL θ • x) ∂I) atTop := by
        gcongr
        exact lintegral_liminf_le fun n => (hSm n).comp hrx
    _ = liminf (fun n => (ENNReal.ofReal (2 * Real.pi))⁻¹ * ∫⁻ θ, S n (SL2.rSL θ • x) ∂I) atTop :=
        (ENNReal.liminf_const_mul_of_ne_top (ENNReal.inv_ne_top.2 hpi)).symm
    _ ≤ liminf (fun n : ℕ => (n : ℝ≥0∞)⁻¹ * M + C) atTop :=
        liminf_le_liminf (eventually_atTop.2 ⟨1, fun n hn => hbound n hn⟩)
    _ = C := hlim.liminf_eq

end Abstract

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type*} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A]

/-- **`sys^{-α} ∈ L¹(μ)`** ([NRW20, Theorem 2.3], last sentence), from the first sentence of the
same theorem (`NRW20.systole_circle_moment`) -/
theorem systole_integrable_of_circle (hg : 2 ≤ g) (hκ : ∀ i, 1 ≤ κ i) (𝔐 : SurfaceModel g κ A)
    (μ : Measure (unitAreaLocus A)) (hμ : IsAffineInvariantMeasure (abelianPeriodDim g m) A μ)
    (herg : ErgodicSMul SL(2, ℝ) (unitAreaLocus A) μ) (α₂ : ℝ) (h1 : 1 ≤ α₂) (h2 : α₂ < 2) :
    ∫⁻ x, 𝔐.sysInv α₂ x ∂μ ≠ ∞ := by
  have := hμ.2.1
  have hpol := Labels.polishSpace_unitAreaLocus (g := g) (κ := κ) (A := A)
  obtain ⟨K, -, hK, hK0⟩ : ∃ K ⊆ (univ : Set (unitAreaLocus A)), IsCompact K ∧ 0 < μ K :=
    MeasurableSet.univ.exists_lt_isCompact_of_ne_top (measure_ne_top μ _)
      (by rw [measure_univ]; exact one_pos)
  obtain ⟨C, hC, hb⟩ := NRW20.systole_circle_moment hg hκ 𝔐 K hK α₂ h1 h2
  exact ne_top_of_le_ne_top hC (lintegral_le_of_circleAvg μ
    (𝔐.lowerSemicontinuous_sysInv hg hκ (by linarith)).measurable hK0.ne' hb)

end Sat15
end RationalBilliards
