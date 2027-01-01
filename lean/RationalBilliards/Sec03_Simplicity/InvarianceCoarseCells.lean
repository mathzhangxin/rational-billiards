/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec03_Simplicity.InvarianceInfo
import RationalBilliards.Sec03_Simplicity.InvarianceRescale

/-!
# The invariance lemma (Lemma 3.2): predicting the transported cell from a coarse cell

Notation of `Sec03_Simplicity/InvarianceDefs.lean` and `Sec03_Simplicity/InvarianceInfo.lean`.  The
transported point
`v_j = D(d_{t_j} h_p, x) v` depends on `v` in a Lipschitz way, with constant at most
`K exp (Ld j (h_p x))`.  Hence, if `W` is a finite partition of `Y` into cells of radius `r` with
representative points `w`, the cell `𝒟(v_j)` is determined by the coarse cell `W(v)` (and the
prefix `p`) unless the Lipschitz constant is large or `v_j` is close to the boundary of `𝒟`.

* `bdry 𝒟 ρ` is measurable, monotone in `ρ`, and its mass tends to `0` as `ρ → 0` when the cells
  of `𝒟` have null boundary (`exists_bdry_lt`).
* `S.errSet 𝒟 W w j x` is the event that the prediction of `𝒟(v_j)` from `W(v)` fails.
* `infoD_le_infoW_add`: by the Fano-type inequality `cmi_le_add_fano` and data processing,
  `I(J_j ; 𝒟(v_j) | p) ≤ I(J_j ; W(v) | p) + h(P(err)) + P(err) log n`.
* `lintegral_errSet_le`: the error probability is at most
  `μ {Ld j > a} + mbar (bdry 𝒟 (K e^a r))`, since `h_p x` has the law `μ` and `v_j` the law
  `mbar`.
* `tendsto_measure_Ld`: `μ {∃ k ≤ N, Ld k > ε N} → 0`, by the almost sure subexponential growth.
-/

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

namespace RationalBilliards

/-! ### Neighbourhoods of the boundary of a partition -/

section Bdry

variable {Y : Type*} [MetricSpace Y]

lemma bdry_mono {n : ℕ} (𝒟 : Y → Fin n) {ρ ρ' : ℝ} (h : ρ ≤ ρ') : bdry 𝒟 ρ ⊆ bdry 𝒟 ρ' :=
  iUnion_mono fun _ => inter_subset_inter_right _ (Metric.cthickening_mono h _)

/-- Two points in different cells at distance at most `ρ`: the first is in `bdry 𝒟 ρ`. -/
lemma mem_bdry_of_dist_le {n : ℕ} (𝒟 : Y → Fin n) {ρ : ℝ} {y y' : Y} (hd : dist y y' ≤ ρ)
    (hne : 𝒟 y ≠ 𝒟 y') : y ∈ bdry 𝒟 ρ :=
  mem_iUnion.2 ⟨𝒟 y, rfl,
    Metric.mem_cthickening_of_dist_le y y' ρ _ (fun h : 𝒟 y' = 𝒟 y => hne h.symm) hd⟩

/-- A point of `bdry 𝒟 ρ` is within `ρ` of the complement of its own cell. -/
private lemma mem_cthickening_of_mem_bdry {n : ℕ} {𝒟 : Y → Fin n} {ρ : ℝ} {y : Y}
    (hy : y ∈ bdry 𝒟 ρ) : y ∈ Metric.cthickening ρ (𝒟 ⁻¹' {𝒟 y})ᶜ := by
  obtain ⟨i, hi, hc⟩ := mem_iUnion.1 hy
  have hi' : 𝒟 y = i := hi
  rw [hi']
  exact hc

variable [MeasurableSpace Y] [BorelSpace Y]

lemma measurableSet_bdry {n : ℕ} {𝒟 : Y → Fin n} (h𝒟 : Measurable 𝒟) (ρ : ℝ) :
    MeasurableSet (bdry 𝒟 ρ) :=
  MeasurableSet.iUnion fun i =>
    (h𝒟 (measurableSet_singleton i)).inter Metric.isClosed_cthickening.measurableSet

/-- If the cells of `𝒟` have null boundary for the finite measure `m`, the neighbourhoods
`bdry 𝒟 ρ` have small mass for small `ρ`. -/
lemma exists_bdry_lt {n : ℕ} {𝒟 : Y → Fin n} (h𝒟 : Measurable 𝒟) (m : Measure Y)
    [IsFiniteMeasure m] (h0 : ∀ i, m (frontier (𝒟 ⁻¹' {i})) = 0) {η : ENNReal} (hη : 0 < η) :
    ∃ ρ > 0, m (bdry 𝒟 ρ) < η := by
  have hanti : Antitone fun k : ℕ => bdry 𝒟 (1 / ((k : ℝ) + 1)) := fun k l hkl =>
    bdry_mono 𝒟 (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hkl))
  have hsub : ⋂ k : ℕ, bdry 𝒟 (1 / ((k : ℝ) + 1)) ⊆ ⋃ i, frontier (𝒟 ⁻¹' {i}) := by
    intro y hy
    refine mem_iUnion.2 ⟨𝒟 y, ?_⟩
    rw [frontier_eq_closure_inter_closure]
    refine ⟨subset_closure rfl, Metric.mem_closure_iff_infEDist_zero.2 ?_⟩
    have hle : ∀ k : ℕ, Metric.infEDist y (𝒟 ⁻¹' {𝒟 y})ᶜ ≤ ENNReal.ofReal (1 / ((k : ℝ) + 1)) :=
      fun k => Metric.mem_cthickening_iff.1 (mem_cthickening_of_mem_bdry (mem_iInter.1 hy k))
    have ht : Tendsto (fun k : ℕ => ENNReal.ofReal (1 / ((k : ℝ) + 1))) atTop (𝓝 0) := by
      have h := ENNReal.tendsto_ofReal (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      rwa [ENNReal.ofReal_zero] at h
    exact le_antisymm (ge_of_tendsto' ht hle) zero_le
  have hnull : m (⋂ k : ℕ, bdry 𝒟 (1 / ((k : ℝ) + 1))) = 0 :=
    measure_mono_null hsub (measure_iUnion_null h0)
  have ht := tendsto_measure_iInter_atTop (μ := m)
    (fun k : ℕ => (measurableSet_bdry h𝒟 (1 / ((k : ℝ) + 1))).nullMeasurableSet) hanti
    ⟨0, measure_ne_top _ _⟩
  rw [hnull] at ht
  obtain ⟨k, hk⟩ := (ht.eventually_lt_const hη).exists
  exact ⟨1 / ((k : ℝ) + 1), by positivity, hk⟩

end Bdry

/-- The dyadic number `pval j s` lies in `[0, 1]`. -/
lemma pval_mem_Icc (j : ℕ) (s : ℝ) : pval j s ∈ Icc (0 : ℝ) 1 := by
  unfold pval
  refine ⟨by positivity, (div_le_one (by positivity)).2 ?_⟩
  exact_mod_cast (pref j s).2.le

namespace InvarianceSetup

variable {Ω Y : Type*} [MeasurableSpace Ω] [MetricSpace Y] [MeasurableSpace Y]
  (S : InvarianceSetup Ω Y)

instance isProbabilityMeasure_mbar : IsProbabilityMeasure S.mbar := by
  unfold mbar
  exact (Measure.isProbabilityMeasure_map_iff measurable_snd.snd.aemeasurable).2 inferInstance

/-! ### The prediction error -/

/-- The set where the transported cell `𝒟(v_j)` differs from its prediction from the coarse
cell `W(v)` (with representative points `w`). -/
def errSet {n L : ℕ} (𝒟 : Y → Fin n) (W : Y → Fin L) (w : Fin L → Y) (j : ℕ) (x : Ω) :
    Set (ℝ × Y) :=
  {p | 𝒟 (S.vj j x p.1 p.2) ≠ 𝒟 (S.vj j x p.1 (w (W p.2)))}

/-- The predicted cell is a measurable function of `(x, s, v)`. -/
private lemma measurable_pred {n L : ℕ} {𝒟 : Y → Fin n} (h𝒟 : Measurable 𝒟)
    {W : Y → Fin L} (hW : Measurable W) (w : Fin L → Y) (j : ℕ) :
    Measurable fun q : Ω × ℝ × Y => 𝒟 (S.vj j q.1 q.2.1 (w (W q.2.2))) := by
  have hg : Measurable fun q : Ω × ℝ × Y => (q.1, q.2.1, w (W q.2.2)) :=
    measurable_fst.prodMk (measurable_snd.fst.prodMk
      ((Measurable.of_discrete (f := w)).comp (hW.comp measurable_snd.snd)))
  have h := (S.measurable_vj j).comp hg
  simp only [Function.comp_def] at h
  exact h𝒟.comp h

lemma measurable_errSet_uncurry {n L : ℕ} {𝒟 : Y → Fin n} (h𝒟 : Measurable 𝒟)
    {W : Y → Fin L} (hW : Measurable W) (w : Fin L → Y) (j : ℕ) :
    MeasurableSet {q : Ω × ℝ × Y | q.2 ∈ S.errSet 𝒟 W w j q.1} :=
  (measurableSet_eq_fun (h𝒟.comp (S.measurable_vj j)) (S.measurable_pred h𝒟 hW w j)).compl

/-- **Prediction from a coarse cell (information form).** -/
theorem infoD_le_infoW_add (b : ℕ) {n L : ℕ} {𝒟 : Y → Fin n} (h𝒟 : Measurable 𝒟)
    {W : Y → Fin L} (hW : Measurable W) (w : Fin L → Y) (j : ℕ) (x : Ω) :
    S.infoD b 𝒟 j x ≤ S.infoW b W j x + binEnt ((S.kap x).real (S.errSet 𝒟 W w j x))
      + (S.kap x).real (S.errSet 𝒟 W w j x) * Real.log n := by
  have hA : Measurable fun p : ℝ × Y => dig b j p.1 := (measurable_dig b j).comp measurable_fst
  have hC : Measurable fun p : ℝ × Y => pref j p.1 := (measurable_pref j).comp measurable_fst
  have hx : Measurable fun p : ℝ × Y => (x, p) := measurable_const.prodMk measurable_id
  have hD : Measurable fun p : ℝ × Y => 𝒟 (S.vj j x p.1 p.2) := by
    have h := (h𝒟.comp (S.measurable_vj j)).comp hx
    simp only [Function.comp_def] at h
    exact h
  have hD' : Measurable fun p : ℝ × Y => 𝒟 (S.vj j x p.1 (w (W p.2))) := by
    have h := (S.measurable_pred h𝒟 hW w j).comp hx
    simp only [Function.comp_def] at h
    exact h
  have h1 := cmi_le_add_fano (κ := S.kap x) hA hC hD hD'
  have h2 : cmi (S.kap x) (fun p : ℝ × Y => dig b j p.1)
      (fun p : ℝ × Y => 𝒟 (S.vj j x p.1 (w (W p.2)))) (fun p : ℝ × Y => pref j p.1) ≤
      S.infoW b W j x :=
    cmi_comp_le hA (hW.comp measurable_snd) hC fun i q =>
      𝒟 (S.φd (tj j) (S.h ((q : ℕ) / 2 ^ j) x) (S.φh ((q : ℕ) / 2 ^ j) x (w i)))
  rw [Fintype.card_fin] at h1
  have h3 : S.infoD b 𝒟 j x ≤
      cmi (S.kap x) (fun p : ℝ × Y => dig b j p.1)
        (fun p : ℝ × Y => 𝒟 (S.vj j x p.1 (w (W p.2)))) (fun p : ℝ × Y => pref j p.1)
      + binEnt ((S.kap x).real (S.errSet 𝒟 W w j x))
      + (S.kap x).real (S.errSet 𝒟 W w j x) * Real.log n := h1
  linarith

section Borel

variable [BorelSpace Y]

/-- **Prediction from a coarse cell (error probability).** If every point is within `r` of the
representative of its `W`-cell, the prediction error has probability at most the probability
that the Lipschitz bound exceeds `exp a`, plus the mass of the `K e^a r`-neighbourhood of the
boundary of `𝒟`. -/
theorem lintegral_errSet_le {n L : ℕ} {𝒟 : Y → Fin n} (h𝒟 : Measurable 𝒟)
    {W : Y → Fin L} (hW : Measurable W) (w : Fin L → Y) {r : ℝ}
    (hr : ∀ v, dist v (w (W v)) ≤ r) (j : ℕ) (a : ℝ) :
    ∫⁻ x, S.kap x (S.errSet 𝒟 W w j x) ∂S.μ ≤
      S.μ {x | a < S.Ld j x} + S.mbar (bdry 𝒟 ((S.K : ℝ) * Real.exp a * r)) := by
  -- (the measurability of `W` is not needed for this upper bound)
  have _ := hW
  have hEm : MeasurableSet {x | a < S.Ld j x} := measurableSet_lt measurable_const (S.Ld_meas j)
  have hBm : MeasurableSet (bdry 𝒟 ((S.K : ℝ) * Real.exp a * r)) := measurableSet_bdry h𝒟 _
  have hsub : ∀ x, S.errSet 𝒟 W w j x ⊆
      {p : ℝ × Y | S.h (pval j p.1) x ∈ {x | a < S.Ld j x}} ∪
        {p : ℝ × Y | S.vj j x p.1 p.2 ∈ bdry 𝒟 ((S.K : ℝ) * Real.exp a * r)} := by
    rintro x ⟨s, v⟩ hp
    by_cases hx : S.h (pval j s) x ∈ {x | a < S.Ld j x}
    · exact Or.inl hx
    · refine Or.inr (mem_bdry_of_dist_le 𝒟 ?_ hp)
      have hLd : S.Ld j (S.h (pval j s) x) ≤ a := not_lt.1 hx
      have h1 := (S.φd_lip j (S.h (pval j s) x)).dist_le_mul (S.φh (pval j s) x v)
        (S.φh (pval j s) x (w (W v)))
      rw [Real.coe_toNNReal _ (Real.exp_pos _).le] at h1
      have h2 : dist (S.φh (pval j s) x v) (S.φh (pval j s) x (w (W v))) ≤ (S.K : ℝ) * r :=
        ((S.φh_lip _ (pval_mem_Icc j s) x).dist_le_mul v (w (W v))).trans
          (mul_le_mul_of_nonneg_left (hr v) S.K.coe_nonneg)
      calc dist (S.vj j x s v) (S.vj j x s (w (W v)))
          ≤ Real.exp (S.Ld j (S.h (pval j s) x)) *
              dist (S.φh (pval j s) x v) (S.φh (pval j s) x (w (W v))) := h1
        _ ≤ Real.exp a * ((S.K : ℝ) * r) :=
            mul_le_mul (Real.exp_le_exp.2 hLd) h2 dist_nonneg (Real.exp_pos _).le
        _ = (S.K : ℝ) * Real.exp a * r := by ring
  have hm2 : Measurable fun x =>
      S.kap x {p : ℝ × Y | S.vj j x p.1 p.2 ∈ bdry 𝒟 ((S.K : ℝ) * Real.exp a * r)} :=
    Kernel.measurable_kernel_prodMk_left (S.measurable_vj j hBm)
  calc ∫⁻ x, S.kap x (S.errSet 𝒟 W w j x) ∂S.μ
      ≤ ∫⁻ x, (S.kap x {p : ℝ × Y | S.h (pval j p.1) x ∈ {x | a < S.Ld j x}} +
          S.kap x {p : ℝ × Y | S.vj j x p.1 p.2 ∈ bdry 𝒟 ((S.K : ℝ) * Real.exp a * r)}) ∂S.μ :=
        lintegral_mono fun x => (measure_mono (hsub x)).trans (measure_union_le _ _)
    _ = S.μ {x | a < S.Ld j x} + S.mbar (bdry 𝒟 ((S.K : ℝ) * Real.exp a * r)) := by
        rw [lintegral_add_right _ hm2, S.law_base j hEm, S.law_vj j hBm]

end Borel

/-! ### Subexponential growth in probability -/

/-- If `Ld j x = o(j)`, then eventually `Ld k x ≤ ε N` for all `k ≤ N`. -/
private lemma exists_forall_Ld_le {ε : ℝ} (hε : 0 < ε) {x : Ω}
    (hx : Tendsto (fun j : ℕ => S.Ld j x / j) atTop (𝓝 0)) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ k ≤ N, S.Ld k x ≤ ε * N := by
  obtain ⟨j₀, hj₀⟩ := eventually_atTop.1 (hx.eventually_lt_const hε)
  have hsmall : ∀ᶠ N : ℕ in atTop, ∀ k ∈ Finset.range (j₀ + 1), S.Ld k x ≤ ε * N := by
    rw [eventually_all_finset]
    intro k _
    exact (tendsto_natCast_atTop_atTop.const_mul_atTop hε).eventually_ge_atTop _
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 hsmall
  refine ⟨N₀, fun N hN k hk => ?_⟩
  by_cases hkj : k < j₀ + 1
  · exact hN₀ N hN k (Finset.mem_range.2 hkj)
  · have hk0 : (0 : ℝ) < k := by exact_mod_cast (Nat.succ_pos j₀).trans_le (not_lt.1 hkj)
    have h1 : S.Ld k x < ε * k := (div_lt_iff₀ hk0).1 (hj₀ k (by omega))
    have h2 : ε * (k : ℝ) ≤ ε * N := mul_le_mul_of_nonneg_left (by exact_mod_cast hk) hε.le
    exact h1.le.trans h2

/-- The Lipschitz bounds along the diagonal flow are subexponential in probability. -/
theorem tendsto_measure_Ld {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun N : ℕ => S.μ {x | ∃ k ≤ N, ε * N < S.Ld k x}) atTop (𝓝 0) := by
  have hGm : ∀ N : ℕ, MeasurableSet {x | ∃ k ≤ N, ε * N < S.Ld k x} := by
    intro N
    have h : {x | ∃ k ≤ N, ε * N < S.Ld k x} =
        ⋃ k ∈ Finset.range (N + 1), {x | ε * N < S.Ld k x} := by
      ext x
      simp only [mem_ofPred_eq, mem_iUnion, Finset.mem_range, Nat.lt_succ_iff, exists_prop]
    rw [h]
    exact Finset.measurableSet_biUnion _ fun k _ =>
      measurableSet_lt measurable_const (S.Ld_meas k)
  have hTm : ∀ M : ℕ, MeasurableSet (⋃ N ∈ Ici M, {x | ∃ k ≤ N, ε * N < S.Ld k x}) :=
    fun M => MeasurableSet.iUnion fun N => MeasurableSet.iUnion fun _ => hGm N
  have hTanti : Antitone fun M : ℕ => ⋃ N ∈ Ici M, {x | ∃ k ≤ N, ε * N < S.Ld k x} :=
    fun M M' h => biUnion_subset_biUnion_left (Ici_subset_Ici.2 h)
  have hnull : S.μ (⋂ M : ℕ, ⋃ N ∈ Ici M, {x | ∃ k ≤ N, ε * N < S.Ld k x}) = 0 := by
    refine measure_mono_null (fun x hx => ?_) (ae_iff.1 S.Ld_sub)
    intro htend
    obtain ⟨N₀, hN₀⟩ := S.exists_forall_Ld_le hε htend
    obtain ⟨N, hN, k, hk, hlt⟩ := mem_iUnion₂.1 (mem_iInter.1 hx N₀)
    exact absurd (hN₀ N hN k hk) (not_le.2 hlt)
  have ht := tendsto_measure_iInter_atTop (μ := S.μ) (fun M : ℕ => (hTm M).nullMeasurableSet)
    hTanti ⟨0, measure_ne_top _ _⟩
  rw [hnull] at ht
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht (fun _ => zero_le)
    fun M => measure_mono (subset_biUnion_of_mem (u := fun N : ℕ => {x | ∃ k ≤ N, ε * N < S.Ld k x})
      (mem_Ici.2 le_rfl))

end InvarianceSetup

end RationalBilliards
