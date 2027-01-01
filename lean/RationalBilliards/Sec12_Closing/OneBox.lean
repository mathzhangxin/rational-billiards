/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import Mathlib.Dynamics.Ergodic.RadonNikodym
import Mathlib.Topology.Metrizable.Urysohn

/-!
# A direct conclusion from one box

The last step of the paper (Section 12.2, end of the proof of Lemma 12.1 and the proof of
Theorem 1.10) uses three general facts, proved here.

* `tendstoUniformlyOn_of_equicontinuous_of_averages`: an equicontinuous family `F t` on `I` whose
  integrals over all small balls converge to `c` times the mass of the ball converges to `c`
  uniformly on compact subsets of `I` ("Equicontinuity and full transverse support give uniform
  convergence on each compact subset of `I`").
* `smul_le_of_forall_integral_le`: on a second-countable locally compact Hausdorff space, the
  inequalities `c₀ μ(f) ≤ ρ(f)` for nonnegative compactly supported continuous `f` give
  `c₀ • μ ≤ ρ` ("Thus `ρ̄` dominates `c₀ μ`").  The proof is Urysohn's lemma together with outer
  regularity of `ρ` and inner regularity of `μ`.
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal

namespace RationalBilliards

/-! ### (a) Equicontinuity and averages over small balls -/

/-- The pointwise step, uniform on a small ball: around each point `y` of `I` there is a ball on
which `F t` is eventually within `ε` of `c`. -/
private lemma exists_eventually_abs_sub_lt {Y : Type*} [PseudoMetricSpace Y]
    [MeasurableSpace Y] (m : Measure Y) {I : Set Y}
    (hsupp : ∀ y ∈ I, ∀ r > 0, 0 < m (Metric.ball y r ∩ I))
    (F : ℝ → Y → ℝ) (c : ℝ)
    (hint : ∀ t, ∀ y ∈ I, ∀ r > 0, IntegrableOn (F t) (Metric.ball y r ∩ I) m)
    (hequi : ∀ y ∈ I, ∀ ε > 0, ∃ δ > 0, ∀ t, ∀ y' ∈ I, dist y y' < δ → |F t y - F t y'| < ε)
    (havg : ∀ y ∈ I, ∃ r₀ > 0, ∀ r, 0 < r → r < r₀ →
      m (Metric.ball y r ∩ I) ≠ ⊤ ∧
      Tendsto (fun t => ∫ z in Metric.ball y r ∩ I, F t z ∂m) atTop
        (𝓝 (c * (m (Metric.ball y r ∩ I)).toReal)))
    {y : Y} (hy : y ∈ I) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ᶠ t in atTop, ∀ y' ∈ I, dist y y' < δ → |F t y' - c| < ε := by
  obtain ⟨δ, hδ, hosc⟩ := hequi y hy (ε / 3) (by positivity)
  obtain ⟨r₀, hr₀, hav⟩ := havg y hy
  obtain ⟨r, hr, hrδ, hrr₀⟩ : ∃ r, 0 < r ∧ r < δ ∧ r < r₀ :=
    ⟨min δ r₀ / 2, by positivity, (half_lt_self (lt_min hδ hr₀)).trans_le (min_le_left _ _),
      (half_lt_self (lt_min hδ hr₀)).trans_le (min_le_right _ _)⟩
  obtain ⟨hfin, hlim⟩ := hav r hr hrr₀
  have hM : 0 < (m (Metric.ball y r ∩ I)).toReal :=
    ENNReal.toReal_pos (hsupp y hy r hr).ne' hfin
  refine ⟨δ, hδ, ?_⟩
  filter_upwards [Metric.tendsto_nhds.1 hlim (ε / 3 * (m (Metric.ball y r ∩ I)).toReal)
    (by positivity)] with t ht y' hy' hyy'
  rw [Real.dist_eq] at ht
  -- the average of `F t` over the ball is within `ε / 3` of `F t y`
  have h1 : |(∫ z in Metric.ball y r ∩ I, F t z ∂m) - F t y * (m (Metric.ball y r ∩ I)).toReal|
      ≤ ε / 3 * (m (Metric.ball y r ∩ I)).toReal := by
    have hsub : ∫ z in Metric.ball y r ∩ I, (F t z - F t y) ∂m
        = (∫ z in Metric.ball y r ∩ I, F t z ∂m)
          - F t y * (m (Metric.ball y r ∩ I)).toReal := by
      have hc : IntegrableOn (fun _ : Y => F t y) (Metric.ball y r ∩ I) m :=
        integrableOn_const hfin
      rw [integral_sub (hint t y hy r hr) hc, setIntegral_const, smul_eq_mul, mul_comm]
      rfl
    have hbd := norm_setIntegral_le_of_norm_le_const (μ := m) (s := Metric.ball y r ∩ I)
      (f := fun z => F t z - F t y) (C := ε / 3) hfin.lt_top (fun z hz => by
        have hz1 : dist y z < δ := by
          have := Metric.mem_ball'.1 hz.1
          exact this.trans hrδ
        have := hosc t z hz.2 hz1
        rw [Real.norm_eq_abs, abs_sub_comm]
        exact this.le)
    rw [hsub, Real.norm_eq_abs] at hbd
    exact hbd
  -- hence `F t y` is within `2 ε / 3` of `c`
  have h2 : |F t y - c| < 2 * ε / 3 := by
    have h3 : |F t y - c| * (m (Metric.ball y r ∩ I)).toReal
        < 2 * ε / 3 * (m (Metric.ball y r ∩ I)).toReal := by
      rw [← abs_of_pos hM, ← abs_mul, abs_of_pos hM]
      have heq : (F t y - c) * (m (Metric.ball y r ∩ I)).toReal
          = -((∫ z in Metric.ball y r ∩ I, F t z ∂m)
              - F t y * (m (Metric.ball y r ∩ I)).toReal)
            + ((∫ z in Metric.ball y r ∩ I, F t z ∂m)
              - c * (m (Metric.ball y r ∩ I)).toReal) := by ring
      rw [heq]
      calc _ ≤ |(-((∫ z in Metric.ball y r ∩ I, F t z ∂m)
              - F t y * (m (Metric.ball y r ∩ I)).toReal))|
            + |(∫ z in Metric.ball y r ∩ I, F t z ∂m)
              - c * (m (Metric.ball y r ∩ I)).toReal| := abs_add_le _ _
        _ < ε / 3 * (m (Metric.ball y r ∩ I)).toReal
            + ε / 3 * (m (Metric.ball y r ∩ I)).toReal := by
          rw [abs_neg]
          exact add_lt_add_of_le_of_lt h1 ht
        _ = 2 * ε / 3 * (m (Metric.ball y r ∩ I)).toReal := by ring
    exact lt_of_mul_lt_mul_right h3 hM.le
  have h4 := hosc t y' hy' hyy'
  calc |F t y' - c| = |-(F t y - F t y') + (F t y - c)| := by ring_nf
    _ ≤ |-(F t y - F t y')| + |F t y - c| := abs_add_le _ _
    _ < ε / 3 + 2 * ε / 3 := by
      rw [abs_neg]
      exact add_lt_add h4 h2
    _ = ε := by ring

/-- **Equicontinuity and convergence of averages over small balls give locally uniform
convergence** (last step of the proof of Lemma 12.1).  Here `I` is the open transverse ball, `m`
the affine transverse measure, which gives positive mass to every ball centred in `I`, and
`hequi` is the equicontinuity of the family `F t` on `I`. -/
theorem tendstoUniformlyOn_of_equicontinuous_of_averages {Y : Type*} [PseudoMetricSpace Y]
    [MeasurableSpace Y] (m : Measure Y) {I : Set Y}
    (hsupp : ∀ y ∈ I, ∀ r > 0, 0 < m (Metric.ball y r ∩ I))
    (F : ℝ → Y → ℝ) (c : ℝ)
    (hint : ∀ t, ∀ y ∈ I, ∀ r > 0, IntegrableOn (F t) (Metric.ball y r ∩ I) m)
    (hequi : ∀ y ∈ I, ∀ ε > 0, ∃ δ > 0, ∀ t, ∀ y' ∈ I, dist y y' < δ → |F t y - F t y'| < ε)
    (havg : ∀ y ∈ I, ∃ r₀ > 0, ∀ r, 0 < r → r < r₀ →
      m (Metric.ball y r ∩ I) ≠ ⊤ ∧
      Filter.Tendsto (fun t => ∫ z in Metric.ball y r ∩ I, F t z ∂m) Filter.atTop
        (nhds (c * (m (Metric.ball y r ∩ I)).toReal)))
    {K : Set Y} (hK : IsCompact K) (hKI : K ⊆ I) :
    TendstoUniformlyOn F (fun _ => c) Filter.atTop K := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have key : ∀ y : K, ∃ δ > 0, ∀ᶠ t in atTop, ∀ y' ∈ I, dist (y : Y) y' < δ → |F t y' - c| < ε :=
    fun y => exists_eventually_abs_sub_lt m hsupp F c hint hequi havg (hKI y.2) hε
  choose δ hδ hev using key
  obtain ⟨T, hT⟩ := hK.elim_nhds_subcover' (fun y hy => Metric.ball y (δ ⟨y, hy⟩))
    (fun y hy => Metric.ball_mem_nhds y (hδ ⟨y, hy⟩))
  filter_upwards [(eventually_all_finset T).2 fun i _ => hev i] with t ht x hx
  obtain ⟨i, hiT, hxi⟩ := mem_iUnion₂.1 (hT hx)
  rw [Real.dist_eq, abs_sub_comm]
  exact ht i hiT x (hKI hx) (Metric.mem_ball'.1 hxi)

/-! ### (b) Domination tested on compactly supported functions -/

/-- **A lower bound for the integrals of nonnegative compactly supported continuous functions is
a domination of measures** (proof of Theorem 1.10: "Thus `ρ̄` dominates `c₀ μ`"). -/
theorem smul_le_of_forall_integral_le {X : Type*} [TopologicalSpace X] [T2Space X]
    [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    (μ ρ : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ρ] (c₀ : ℝ≥0∞) (hc₀ : c₀ ≠ ⊤)
    (h : ∀ f : X → ℝ, Continuous f → HasCompactSupport f → (∀ x, 0 ≤ f x) →
      c₀.toReal * ∫ x, f x ∂μ ≤ ∫ x, f x ∂ρ) :
    c₀ • μ ≤ ρ := by
  -- Urysohn: a compact set inside an open set
  have hKU : ∀ K U : Set X, IsCompact K → IsOpen U → K ⊆ U → c₀ * μ K ≤ ρ U := by
    intro K U hK hU hKU
    obtain ⟨f, hf1, hf0, hfc, hf01⟩ := exists_continuous_one_zero_of_isCompact hK
      hU.isClosed_compl (disjoint_compl_right_iff_subset.2 hKU)
    have hfμ : Integrable f μ := f.continuous.integrable_of_hasCompactSupport hfc
    have hfρ : Integrable f ρ := f.continuous.integrable_of_hasCompactSupport hfc
    have h1 : μ.real K ≤ ∫ x, f x ∂μ := by
      rw [← integral_indicator_one hK.measurableSet]
      refine integral_mono ((integrable_const (1 : ℝ)).indicator hK.measurableSet) hfμ fun x => ?_
      by_cases hx : x ∈ K
      · simp [hx, hf1 hx]
      · simp [hx, (hf01 x).1]
    have h2 : ∫ x, f x ∂ρ ≤ ρ.real U := by
      rw [← integral_indicator_one hU.measurableSet]
      refine integral_mono hfρ ((integrable_const (1 : ℝ)).indicator hU.measurableSet) fun x => ?_
      by_cases hx : x ∈ U
      · simp [hx, (hf01 x).2]
      · have : f x = 0 := hf0 hx
        simp [hx, this]
    have h3 : c₀.toReal * μ.real K ≤ ρ.real U :=
      (mul_le_mul_of_nonneg_left h1 ENNReal.toReal_nonneg).trans
        ((h f f.continuous hfc fun x => (hf01 x).1).trans h2)
    rw [← ENNReal.toReal_le_toReal (ENNReal.mul_ne_top hc₀ (measure_ne_top _ _))
      (measure_ne_top _ _), ENNReal.toReal_mul]
    exact h3
  -- outer regularity of `ρ`
  have hK : ∀ K : Set X, IsCompact K → c₀ * μ K ≤ ρ K := by
    intro K hK
    rw [K.measure_eq_iInf_isOpen ρ]
    exact le_iInf fun U => le_iInf fun hKU' => le_iInf fun hU => hKU K U hK hU hKU'
  -- inner regularity of `μ`
  refine Measure.le_iff.2 fun E hE => ?_
  rw [smul_apply, smul_eq_mul, hE.measure_eq_iSup_isCompact_of_ne_top (measure_ne_top _ _)]
  simp only [ENNReal.mul_iSup]
  exact iSup_le fun K => iSup_le fun hKE => iSup_le fun hKc => (hK K hKc).trans (measure_mono hKE)

end RationalBilliards
