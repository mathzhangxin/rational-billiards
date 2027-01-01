/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec03_Simplicity.InvarianceChainRule
import RationalBilliards.Sec03_Simplicity.InvarianceCoarseCells
import RationalBilliards.Sec03_Simplicity.InvarianceConst
import RationalBilliards.Sec03_Simplicity.InvarianceFinal

/-!
# The invariance lemma (Lemma 3.2)

Notation of `Sec03_Simplicity/InvarianceDefs.lean` and `Sec03_Simplicity/InvarianceInfo.lean`.  This
file assembles the proof of
Lemma 3.2 of the paper, `InvarianceSetup.invariance_lemma`: in the setting `InvarianceSetup`, with
`Y` a compact metric space whose covering numbers grow polynomially (`PolyCover`), a family of
probability measures on the fibres which is equivariant under the diagonal flow is equivariant
under the unipotent flow.

The heart is the entropy argument, `InvarianceSetup.integral_info0_eq_zero`: for a finite
partition `𝒟` of `Y` whose cells have null boundary, the number
`c = I(⌊2^b s⌋ ; 𝒟(v) | X)` vanishes.  Indeed:

* by rescaling (`integral_infoD`), `c = ∫ I(J_j ; 𝒟(v_j) | p) dμ` for every `j`;
* if `W` is a partition of `Y` into cells of radius `e^{-ε N}`, then for `j ≤ N` the cell
  `𝒟(v_j)` is predicted by `W(v)` up to an error of small probability (`lintegral_errSet_le`,
  `tendsto_measure_Ld`, `exists_bdry_lt`), so that, by the Fano-type inequality
  `infoD_le_infoW_add`, `c ≤ ∫ I(J_j ; W(v) | p) dμ + c/4`;
* by the chain rule (`sum_infoW_le`), summing over `j = 0, b, 2b, …, (M - 1) b` with
  `M = ⌊N / b⌋` gives `M c ≤ log |W| + M c / 4`;
* by `PolyCover`, `log |W| ≤ log C + Dim ε N ≤ log C + M c / 4` if `ε` is small.

Hence `M c / 2 ≤ log C` for all large `M`, which forces `c = 0`.

Vanishing mutual information gives the conditional independence of the digits of `s` and of `v`
given `X` (`InvarianceSetup.indep_dig`), and `ae_const_of_indep`, `equivariant_of_ae_const`
conclude.
-/

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

namespace RationalBilliards

/-- Polynomial growth of covering numbers: `r`-nets of size at most `C r^{-Dim}`. -/
def PolyCover (Y : Type*) [MetricSpace Y] : Prop :=
  ∃ C Dim : ℝ, ∀ r : ℝ, 0 < r → r ≤ 1 →
    ∃ F : Finset Y, (F.card : ℝ) ≤ C * r ^ (-Dim) ∧ ∀ y, ∃ z ∈ F, dist y z ≤ r

/-- In `PolyCover`, the constants can be taken with `1 ≤ C` and `0 ≤ Dim`. -/
private lemma PolyCover.exists_normalized {Y : Type*} [MetricSpace Y] (h : PolyCover Y) :
    ∃ C Dim : ℝ, 1 ≤ C ∧ 0 ≤ Dim ∧ ∀ r : ℝ, 0 < r → r ≤ 1 →
      ∃ F : Finset Y, (F.card : ℝ) ≤ C * r ^ (-Dim) ∧ ∀ y, ∃ z ∈ F, dist y z ≤ r := by
  obtain ⟨C, Dim, hC⟩ := h
  refine ⟨max C 1, max Dim 0, le_max_right _ _, le_max_right _ _, fun r hr0 hr1 => ?_⟩
  obtain ⟨F, hF, hnet⟩ := hC r hr0 hr1
  refine ⟨F, hF.trans ?_, hnet⟩
  have h1 : r ^ (-Dim) ≤ r ^ (-max Dim 0) :=
    Real.rpow_le_rpow_of_exponent_ge hr0 hr1 (neg_le_neg (le_max_left _ _))
  exact mul_le_mul (le_max_left _ _) h1 (Real.rpow_nonneg hr0.le _)
    (zero_le_one.trans (le_max_right _ _))

/-- A finite `r`-net gives a measurable finite partition with representative points. -/
lemma exists_net_partition {Y : Type*} [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    (F : Finset Y) {r : ℝ} (hF : ∀ y, ∃ z ∈ F, dist y z ≤ r) :
    ∃ (W : Y → Fin F.card) (w : Fin F.card → Y), Measurable W ∧ ∀ v, dist v (w (W v)) ≤ r := by
  classical
  obtain ⟨w, hw⟩ : ∃ w : Fin F.card → Y, ∀ v, ∃ i, dist v (w i) ≤ r := by
    refine ⟨fun i => (F.equivFin.symm i : Y), fun v => ?_⟩
    obtain ⟨z, hz, hd⟩ := hF v
    exact ⟨F.equivFin ⟨z, hz⟩, by simpa using hd⟩
  refine ⟨fun v => Fin.find (fun i => dist v (w i) ≤ r) (hw v), w, ?_,
    fun v => Fin.find_spec (p := fun i => dist v (w i) ≤ r) (hw v)⟩
  refine measurable_to_countable' fun i => ?_
  have hset : (fun v => Fin.find (fun i => dist v (w i) ≤ r) (hw v)) ⁻¹' {i} =
      Metric.closedBall (w i) r ∩
        ⋂ i' : Fin F.card, ⋂ _ : i' < i, (Metric.closedBall (w i') r)ᶜ := by
    ext v
    simp only [mem_preimage, mem_singleton_iff, mem_inter_iff, Metric.mem_closedBall, mem_iInter,
      mem_compl_iff]
    constructor
    · rintro rfl
      exact ⟨Fin.find_spec (p := fun i => dist v (w i) ≤ r) (hw v),
        fun i' hi' => Fin.find_min (p := fun i => dist v (w i) ≤ r) (hw v) hi'⟩
    · rintro ⟨h1, h2⟩
      refine le_antisymm (Fin.find_le_of_pos (p := fun i => dist v (w i) ≤ r) (hw v) h1) ?_
      by_contra hlt
      exact h2 _ (not_le.1 hlt) (Fin.find_spec (p := fun i => dist v (w i) ≤ r) (hw v))
  rw [hset]
  exact Metric.isClosed_closedBall.measurableSet.inter
    (MeasurableSet.iInter fun i' => MeasurableSet.iInter fun _ =>
      Metric.isClosed_closedBall.measurableSet.compl)

/-- A linear bound for the binary entropy near `0`: `binEnt δ ≤ η + B δ` on `[0, 1]`. -/
private lemma exists_binEnt_le {η : ℝ} (hη : 0 < η) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ δ ∈ Icc (0 : ℝ) 1, binEnt δ ≤ η + B * δ := by
  have hev : ∀ᶠ δ in 𝓝 (0 : ℝ), binEnt δ < η := by
    have h := continuous_binEnt.continuousAt (x := 0)
    rw [ContinuousAt, binEnt_zero] at h
    exact h.eventually_lt_const hη
  obtain ⟨θ, hθ, hball⟩ := Metric.eventually_nhds_iff.1 hev
  have hlog : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  refine ⟨Real.log 2 / θ, div_nonneg hlog hθ.le, fun δ hδ => ?_⟩
  have hB : 0 ≤ Real.log 2 / θ * δ := mul_nonneg (div_nonneg hlog hθ.le) hδ.1
  by_cases hlt : δ < θ
  · have h := hball (y := δ) (by rwa [Real.dist_eq, sub_zero, abs_of_nonneg hδ.1])
    linarith
  · have h1 := binEnt_le_log_two hδ.1 hδ.2
    have h2 : Real.log 2 = Real.log 2 / θ * θ := by field_simp
    have h3 : Real.log 2 / θ * θ ≤ Real.log 2 / θ * δ :=
      mul_le_mul_of_nonneg_left (not_lt.1 hlt) (div_nonneg hlog hθ.le)
    linarith

namespace InvarianceSetup

variable {Ω Y : Type*} [MeasurableSpace Ω] [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
  (S : InvarianceSetup Ω Y)

/-! ### The prediction error is small -/

/-- For `N` large, a partition `W` into cells of radius `e^{-ε N}` predicts the cell `𝒟(v_j)`,
`j ≤ N`, with error probability at most `τ`. -/
private lemma exists_errSet_le {n : ℕ} {𝒟 : Y → Fin n} (h𝒟 : Measurable 𝒟)
    (hbd : ∀ i, S.mbar (frontier (𝒟 ⁻¹' {i})) = 0) {ε τ : ℝ} (hε : 0 < ε) (hτ : 0 < τ) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ j ≤ N, ∀ (L : ℕ) (W : Y → Fin L) (w : Fin L → Y), Measurable W →
      (∀ v, dist v (w (W v)) ≤ Real.exp (-(ε * N))) →
      ∫⁻ x, S.kap x (S.errSet 𝒟 W w j x) ∂S.μ ≤ ENNReal.ofReal τ := by
  have hτ2 : (0 : ℝ≥0∞) < ENNReal.ofReal (τ / 2) := ENNReal.ofReal_pos.2 (by positivity)
  obtain ⟨ρ₀, hρ₀, hbdry⟩ := exists_bdry_lt h𝒟 S.mbar hbd hτ2
  -- the radius `K e^{a} r = K e^{-ε N / 2}` tends to `0`
  have hρ : Tendsto (fun N : ℕ => (S.K : ℝ) * Real.exp (-(ε / 2 * N))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun N : ℕ => -(ε / 2 * (N : ℝ))) atTop atBot :=
      tendsto_neg_atTop_atBot.comp
        (tendsto_natCast_atTop_atTop.const_mul_atTop (by positivity : 0 < ε / 2))
    have h2 := (Real.tendsto_exp_atBot.comp h1).const_mul (S.K : ℝ)
    simp only [Function.comp_def, mul_zero] at h2
    exact h2
  have hLd := (S.tendsto_measure_Ld (ε := ε / 2) (by positivity)).eventually_lt_const hτ2
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 ((hρ.eventually_le_const hρ₀).and hLd)
  refine ⟨N₀, fun N hN j hj L W w hW hr => ?_⟩
  obtain ⟨h1, h2⟩ := hN₀ N hN
  have hmain := S.lintegral_errSet_le h𝒟 hW w hr j (ε / 2 * N)
  have hrad : (S.K : ℝ) * Real.exp (ε / 2 * N) * Real.exp (-(ε * N)) =
      (S.K : ℝ) * Real.exp (-(ε / 2 * N)) := by
    rw [mul_assoc, ← Real.exp_add]
    congr 2
    ring
  rw [hrad] at hmain
  have h3 : S.μ {x | ε / 2 * N < S.Ld j x} ≤ S.μ {x | ∃ k ≤ N, ε / 2 * N < S.Ld k x} :=
    measure_mono fun x hx => ⟨j, hj, hx⟩
  have h4 : S.mbar (bdry 𝒟 ((S.K : ℝ) * Real.exp (-(ε / 2 * N)))) ≤ S.mbar (bdry 𝒟 ρ₀) :=
    measure_mono (bdry_mono 𝒟 h1)
  calc ∫⁻ x, S.kap x (S.errSet 𝒟 W w j x) ∂S.μ
      ≤ S.μ {x | ε / 2 * N < S.Ld j x} +
          S.mbar (bdry 𝒟 ((S.K : ℝ) * Real.exp (-(ε / 2 * N)))) := hmain
    _ ≤ ENNReal.ofReal (τ / 2) + ENNReal.ofReal (τ / 2) :=
        add_le_add (h3.trans h2.le) (h4.trans hbdry.le)
    _ = ENNReal.ofReal τ := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves]

/-! ### The integrated Fano inequality -/

omit [BorelSpace Y] in
/-- If the prediction error of `𝒟(v_j)` from `W(v)` has probability at most `τ`, then
`∫ I(J_j ; 𝒟(v_j) | p) ≤ ∫ I(J_j ; W(v) | p) + η + (B + log n) τ`, where `binEnt δ ≤ η + B δ`. -/
private lemma integral_infoD_le (b : ℕ) {n L : ℕ} {𝒟 : Y → Fin n} (h𝒟 : Measurable 𝒟)
    {W : Y → Fin L} (hW : Measurable W) (w : Fin L → Y) (j : ℕ) {η B τ : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ δ ∈ Icc (0 : ℝ) 1, binEnt δ ≤ η + B * δ) (hτ : 0 ≤ τ)
    (herr : ∫⁻ x, S.kap x (S.errSet 𝒟 W w j x) ∂S.μ ≤ ENNReal.ofReal τ) :
    ∫ x, S.infoD b 𝒟 j x ∂S.μ ≤ ∫ x, S.infoW b W j x ∂S.μ + (η + (B + Real.log n) * τ) := by
  have hδm : Measurable fun x => S.kap x (S.errSet 𝒟 W w j x) :=
    Kernel.measurable_kernel_prodMk_left (S.measurable_errSet_uncurry h𝒟 hW w j)
  have hδm' : Measurable fun x => (S.kap x).real (S.errSet 𝒟 W w j x) := hδm.ennreal_toReal
  have hδ : ∀ x, (S.kap x).real (S.errSet 𝒟 W w j x) ∈ Icc (0 : ℝ) 1 :=
    fun x => ⟨measureReal_nonneg, measureReal_le_one⟩
  have hδint : ∫ x, (S.kap x).real (S.errSet 𝒟 W w j x) ∂S.μ ≤ τ := by
    have h := integral_toReal (μ := S.μ) hδm.aemeasurable
      (Eventually.of_forall fun x => measure_lt_top (S.kap x) _)
    simp only [measureReal_def]
    rw [h]
    exact ENNReal.toReal_le_of_le_ofReal hτ herr
  have hint1 : Integrable (S.infoD b 𝒟 j) S.μ :=
    Integrable.of_mem_Icc 0 (Real.log n) (S.measurable_infoD b h𝒟 j).aemeasurable
      (Eventually.of_forall fun x => ⟨S.infoD_nonneg b h𝒟 j x, S.infoD_le b h𝒟 j x⟩)
  have hint2 : Integrable (S.infoW b W j) S.μ :=
    Integrable.of_mem_Icc 0 (Real.log L) (S.measurable_infoW b hW j).aemeasurable
      (Eventually.of_forall fun x => ⟨S.infoW_nonneg b hW j x, S.infoW_le b hW j x⟩)
  have hint3 : Integrable (fun x => (S.kap x).real (S.errSet 𝒟 W w j x)) S.μ :=
    Integrable.of_mem_Icc 0 1 hδm'.aemeasurable (Eventually.of_forall hδ)
  have hint4 : Integrable
      (fun x => η + (B + Real.log n) * (S.kap x).real (S.errSet 𝒟 W w j x)) S.μ :=
    (integrable_const η).add (hint3.const_mul _)
  have hpt : ∀ x, S.infoD b 𝒟 j x ≤
      S.infoW b W j x + (η + (B + Real.log n) * (S.kap x).real (S.errSet 𝒟 W w j x)) := by
    intro x
    have h1 := S.infoD_le_infoW_add b h𝒟 hW w j x
    have h2 := hB _ (hδ x)
    linarith
  calc ∫ x, S.infoD b 𝒟 j x ∂S.μ
      ≤ ∫ x, (S.infoW b W j x +
          (η + (B + Real.log n) * (S.kap x).real (S.errSet 𝒟 W w j x))) ∂S.μ :=
        integral_mono hint1 (hint2.add hint4) hpt
    _ = ∫ x, S.infoW b W j x ∂S.μ +
          (η + (B + Real.log n) * ∫ x, (S.kap x).real (S.errSet 𝒟 W w j x) ∂S.μ) := by
        rw [integral_add hint2 hint4, integral_add (integrable_const η) (hint3.const_mul _),
          integral_const_mul, integral_const, probReal_univ, one_smul]
    _ ≤ ∫ x, S.infoW b W j x ∂S.μ + (η + (B + Real.log n) * τ) := by
        gcongr

/-! ### The entropy argument -/

omit [BorelSpace Y] in
/-- The trivial case `b = 0` of the entropy argument. -/
private lemma info0_zero {n : ℕ} {𝒟 : Y → Fin n} (h𝒟 : Measurable 𝒟) (x : Ω) :
    S.info0 0 𝒟 x = 0 := by
  refine le_antisymm ?_ (S.info0_nonneg 0 h𝒟 x)
  have h := cmi_le_log_card (κ := S.kap x) (A := fun p : ℝ × Y => 𝒟 p.2)
    (B := fun p : ℝ × Y => dig 0 0 p.1) (h𝒟.comp measurable_snd)
    ((measurable_dig 0 0).comp measurable_fst) (measurable_const (a := ()))
  rw [Fintype.card_fin, cmi_comm] at h
  simpa [info0] using h

omit [BorelSpace Y] in
/-- The counting step: `M c ≤ log L + M e` if `c ≤ ∫ I(J_{ib} ; W(v) | p) + e` for `i < M`. -/
private lemma mul_integral_info0_le (b : ℕ) {n L : ℕ} (𝒟 : Y → Fin n)
    {W : Y → Fin L} (hW : Measurable W) (M : ℕ) {e : ℝ}
    (hle : ∀ i < M, ∫ x, S.info0 b 𝒟 x ∂S.μ ≤ ∫ x, S.infoW b W (i * b) x ∂S.μ + e) :
    M * ∫ x, S.info0 b 𝒟 x ∂S.μ ≤ Real.log L + M * e := by
  have hint : ∀ i ∈ Finset.range M, Integrable (S.infoW b W (i * b)) S.μ := fun i _ =>
    Integrable.of_mem_Icc 0 (Real.log L) (S.measurable_infoW b hW _).aemeasurable
      (Eventually.of_forall fun x => ⟨S.infoW_nonneg b hW _ x, S.infoW_le b hW _ x⟩)
  have h1 : M * ∫ x, S.info0 b 𝒟 x ∂S.μ ≤
      ∑ i ∈ Finset.range M, (∫ x, S.infoW b W (i * b) x ∂S.μ + e) := by
    have h := Finset.sum_le_sum fun i (hi : i ∈ Finset.range M) => hle i (Finset.mem_range.1 hi)
    simpa using h
  have h2 : ∑ i ∈ Finset.range M, ∫ x, S.infoW b W (i * b) x ∂S.μ ≤ Real.log L := by
    rw [← integral_finsetSum _ hint]
    have h := integral_mono (μ := S.μ) (integrable_finsetSum _ hint) (integrable_const _)
      fun x => S.sum_infoW_le b hW M x
    simpa using h
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h1
  linarith

/-- **The entropy argument.** For a finite partition `𝒟` of `Y` whose cells have `S.mbar`-null
boundary, the block of digits `⌊2^b s⌋` carries no information about the cell of `v`, given `X`. -/
theorem integral_info0_eq_zero (hcov : PolyCover Y) (b : ℕ) {n : ℕ} {𝒟 : Y → Fin n}
    (h𝒟 : Measurable 𝒟) (hbd : ∀ i, S.mbar (frontier (𝒟 ⁻¹' {i})) = 0) :
    ∫ x, S.info0 b 𝒟 x ∂S.μ = 0 := by
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · simp [S.info0_zero h𝒟]
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = ∫ x, S.info0 b 𝒟 x ∂S.μ := ⟨_, rfl⟩
  rw [← hc]
  have hc0 : 0 ≤ c := hc ▸ integral_nonneg fun x => S.info0_nonneg b h𝒟 x
  by_contra hne
  have hcpos : 0 < c := lt_of_le_of_ne hc0 (Ne.symm hne)
  have hbR : (0 : ℝ) < b := by exact_mod_cast hb
  have hn : 0 ≤ Real.log n := Real.log_natCast_nonneg n
  obtain ⟨C, Dim, hC1, hDim, hcover⟩ := hcov.exists_normalized
  have hlogC : 0 ≤ Real.log C := Real.log_nonneg hC1
  -- the constants
  obtain ⟨ε, hεdef⟩ : ∃ ε : ℝ, ε = c / (8 * b * (Dim + 1)) := ⟨_, rfl⟩
  have hε : 0 < ε := by rw [hεdef]; positivity
  obtain ⟨B, hB0, hB⟩ := exists_binEnt_le (η := c / 12) (by positivity)
  obtain ⟨τ, hτdef⟩ : ∃ τ : ℝ, τ = c / 6 / (B + Real.log n + 1) := ⟨_, rfl⟩
  have hΛ : 0 < B + Real.log n + 1 := by positivity
  have hτ : 0 < τ := by rw [hτdef]; positivity
  have hτle : (B + Real.log n) * τ ≤ c / 6 := by
    have h1 : (B + Real.log n + 1) * τ = c / 6 := by rw [hτdef]; field_simp
    nlinarith
  obtain ⟨N₀, hN₀⟩ := S.exists_errSet_le h𝒟 hbd hε hτ
  -- the choice of `N` and `M`
  obtain ⟨K, hK⟩ : ∃ K : ℕ, K = ⌈2 * Real.log C / c⌉₊ := ⟨_, rfl⟩
  obtain ⟨N, hNdef⟩ : ∃ N : ℕ, N = max N₀ (b * (K + 1)) := ⟨_, rfl⟩
  have hNN₀ : N₀ ≤ N := hNdef ▸ le_max_left _ _
  have hNb : b * (K + 1) ≤ N := hNdef ▸ le_max_right _ _
  obtain ⟨M, hMdef⟩ : ∃ M : ℕ, M = N / b := ⟨_, rfl⟩
  have hKM : K + 1 ≤ M := by
    rw [hMdef, Nat.le_div_iff_mul_le hb, mul_comm]
    exact hNb
  have hMN : M * b ≤ N := hMdef ▸ Nat.div_mul_le_self N b
  have hNM : N ≤ 2 * b * M := by
    have h1 : N < b * (N / b + 1) := Nat.lt_mul_div_succ N hb
    rw [← hMdef] at h1
    nlinarith
  -- the coarse partition
  have hr0 : 0 < Real.exp (-(ε * N)) := Real.exp_pos _
  have hr1 : Real.exp (-(ε * N)) ≤ 1 := Real.exp_le_one_iff.2 (by simp; positivity)
  obtain ⟨F, hFcard, hFnet⟩ := hcover _ hr0 hr1
  obtain ⟨W, w, hW, hWw⟩ := exists_net_partition F hFnet
  -- the counting inequality
  have hle : ∀ i < M, ∫ x, S.info0 b 𝒟 x ∂S.μ ≤ ∫ x, S.infoW b W (i * b) x ∂S.μ + c / 4 := by
    intro i hi
    have hib : i * b ≤ N := (Nat.mul_le_mul_right b hi.le).trans hMN
    have h := S.integral_infoD_le b h𝒟 hW w (i * b) hB0 hB hτ.le
      (hN₀ N hNN₀ (i * b) hib F.card W w hW hWw)
    rw [S.integral_infoD b h𝒟] at h
    linarith
  have hcount := S.mul_integral_info0_le b 𝒟 hW M hle
  rw [← hc] at hcount
  -- the size of the partition
  have hlogL : Real.log (F.card : ℝ) ≤ Real.log C + Dim * (ε * N) := by
    rcases Nat.eq_zero_or_pos F.card with h0 | hpos
    · rw [h0, Nat.cast_zero, Real.log_zero]
      positivity
    · have hposR : (0 : ℝ) < F.card := by exact_mod_cast hpos
      have h1 := Real.log_le_log hposR hFcard
      rw [Real.log_mul (by positivity) (Real.rpow_pos_of_pos hr0 _).ne',
        Real.log_rpow hr0, Real.log_exp] at h1
      linarith
  -- `Dim ε N ≤ M c / 4`
  have hMR : (N : ℝ) ≤ 2 * b * M := by exact_mod_cast hNM
  have hDε : Dim * (ε * N) ≤ M * c / 4 := by
    obtain ⟨u, hu⟩ : ∃ u : ℝ, u = c * M / (4 * (Dim + 1)) := ⟨_, rfl⟩
    have hu0 : 0 ≤ u := by rw [hu]; positivity
    have hu1 : u * (Dim + 1) = M * c / 4 := by rw [hu]; field_simp
    have hu2 : ε * (2 * b * M) = u := by rw [hu, hεdef]; field_simp; ring
    have h1 : ε * N ≤ u := hu2 ▸ mul_le_mul_of_nonneg_left hMR hε.le
    have h2 : Dim * (ε * N) ≤ Dim * u := mul_le_mul_of_nonneg_left h1 hDim
    nlinarith
  -- conclusion
  have hKlt : 2 * Real.log C / c < M := by
    have h1 : 2 * Real.log C / c ≤ K := hK ▸ Nat.le_ceil _
    have h2 : (K : ℝ) + 1 ≤ M := by exact_mod_cast hKM
    linarith
  have hfin : 2 * Real.log C < M * c := (div_lt_iff₀ hcpos).1 hKlt
  linarith

/-- Conditional independence of the digits of `s` and of `v` given `X`. -/
theorem indep_dig (hcov : PolyCover Y) (b : ℕ) (A : Set Y) (hA : MeasurableSet A)
    (hfr : S.mbar (frontier A) = 0) (i : Fin (2 ^ b)) :
    ∀ᵐ x ∂S.μ, S.kap x ({p : ℝ × Y | dig b 0 p.1 = i} ∩ {p | p.2 ∈ A}) =
      S.kap x {p : ℝ × Y | dig b 0 p.1 = i} * S.kap x {p : ℝ × Y | p.2 ∈ A} := by
  classical
  obtain ⟨𝒟, h𝒟def⟩ : ∃ 𝒟 : Y → Fin 2, 𝒟 = fun y => if y ∈ A then 1 else 0 := ⟨_, rfl⟩
  have hpre1 : 𝒟 ⁻¹' {1} = A := by
    ext y
    by_cases hy : y ∈ A <;> simp [h𝒟def, hy]
  have hpre0 : 𝒟 ⁻¹' {0} = Aᶜ := by
    ext y
    by_cases hy : y ∈ A <;> simp [h𝒟def, hy]
  have h𝒟 : Measurable 𝒟 := by
    refine measurable_to_countable' fun k => ?_
    fin_cases k
    · exact hpre0 ▸ hA.compl
    · exact hpre1 ▸ hA
  have hbd : ∀ k, S.mbar (frontier (𝒟 ⁻¹' {k})) = 0 := by
    intro k
    fin_cases k
    · change S.mbar (frontier (𝒟 ⁻¹' {0})) = 0
      rw [hpre0, frontier_compl]
      exact hfr
    · change S.mbar (frontier (𝒟 ⁻¹' {1})) = 0
      rw [hpre1]
      exact hfr
  have hint : Integrable (S.info0 b 𝒟) S.μ :=
    Integrable.of_mem_Icc 0 (Real.log 2) (S.measurable_info0 b h𝒟).aemeasurable
      (Eventually.of_forall fun x => ⟨S.info0_nonneg b h𝒟 x, by
        simpa using S.info0_le b h𝒟 x⟩)
  have hae := (integral_eq_zero_iff_of_nonneg (fun x => S.info0_nonneg b h𝒟 x) hint).1
    (S.integral_info0_eq_zero hcov b h𝒟 hbd)
  filter_upwards [hae] with x hx
  have h := indep_of_cmi_eq_zero (κ := S.kap x) (A := fun p : ℝ × Y => dig b 0 p.1)
    (B := fun p : ℝ × Y => 𝒟 p.2) ((measurable_dig b 0).comp measurable_fst)
    (h𝒟.comp measurable_snd) hx i 1
  have hs1 : (fun p : ℝ × Y => dig b 0 p.1) ⁻¹' {i} = {p : ℝ × Y | dig b 0 p.1 = i} := rfl
  have hs2 : (fun p : ℝ × Y => 𝒟 p.2) ⁻¹' {1} = {p : ℝ × Y | p.2 ∈ A} := by
    ext p
    have hp : p.2 ∈ 𝒟 ⁻¹' {1} ↔ p.2 ∈ A := by rw [hpre1]
    exact hp
  rw [hs1, hs2, measureReal_def, measureReal_def, measureReal_def, ← ENNReal.toReal_mul] at h
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _)
    (ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _))).1 h

/-- **Lemma 3.2 (Invariance).** In the setting `InvarianceSetup`, with `Y` a compact metric space
with polynomially growing covering numbers: a family of probability measures on the fibres that is
equivariant under the diagonal flow is equivariant under the unipotent flow. -/
theorem invariance_lemma [CompactSpace Y] (hcov : PolyCover Y) :
    ∀ s : ℝ, ∀ᵐ x ∂S.μ, (S.ν x).map (S.φh s x) = S.ν (S.h s x) := by
  obtain ⟨M, hM⟩ := S.ae_const_of_indep fun b A hA hfr i => S.indep_dig hcov b A hA hfr i
  exact S.equivariant_of_ae_const M hM

end InvarianceSetup

end RationalBilliards
