/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec09_Counting.DiscreteAssembly
import RationalBilliards.Sec08_Matching.FirstRowEstimate
import RationalBilliards.Sec08_Matching.Forecast
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# The averaged loss and the counts of the discrete experiment (Sections 8–9)

The experiment (8.1) at one visit as a measure on pairs (source, partner label) (`experiment`); the
averaged error of Lemma 8.2 (`tv_mean_small`) and the loss of the forecasts of Lemma 8.8 through
Lemma 8.7; the counts of Section 9.3: successors, initialization and gaps (`rest_count`,
`init_count`, `gap_count`).
-/

open MeasureTheory Set Filter Matrix
open scoped ENNReal Topology

namespace RationalBilliards

namespace DiscreteLoss

/-- the residue class `c` modulo `b` among the indices `1 ≤ j ≤ N` -/
def cls (b N c : ℕ) : Finset ℕ := (Finset.Icc 1 N).filter fun j => j % b = c

lemma sum_cls {M : Type*} [AddCommMonoid M] {b : ℕ} (hb : 0 < b) (N : ℕ) (f : ℕ → M) :
    ∑ c ∈ Finset.range b, ∑ j ∈ cls b N c, f j = ∑ j ∈ Finset.Icc 1 N, f j :=
  Finset.sum_fiberwise_of_maps_to (fun j _ => Finset.mem_range.2 (Nat.mod_lt j hb)) f

lemma sum_card_cls {b : ℕ} (hb : 0 < b) (N : ℕ) :
    ∑ c ∈ Finset.range b, ((cls b N c).card : ℝ) = N := by
  have h := sum_cls hb N (fun _ => (1 : ℝ))
  simpa [Finset.sum_const] using h

/-- Cauchy–Schwarz over the classes: `∑_c √(n_c X) ≤ √(b N X)` -/
lemma sum_sqrt_cls_le {b : ℕ} (hb : 0 < b) (N : ℕ) {X : ℝ} (hX : 0 ≤ X) :
    ∑ c ∈ Finset.range b, Real.sqrt ((cls b N c).card * X) ≤ Real.sqrt (b * N * X) := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range b) (fun _ => (1 : ℝ))
    (fun c => Real.sqrt ((cls b N c).card * X))
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at hcs
  have hsq : ∀ c ∈ Finset.range b, Real.sqrt ((cls b N c).card * X) ^ 2 =
      (cls b N c).card * X := fun c _ => Real.sq_sqrt (by positivity)
  rw [Finset.sum_congr rfl hsq, ← Finset.sum_mul, sum_card_cls hb] at hcs
  refine Real.le_sqrt_of_sq_le ?_
  calc (∑ c ∈ Finset.range b, Real.sqrt ((cls b N c).card * X)) ^ 2 ≤ b * (N * X) := hcs
    _ = b * N * X := by ring

/-- the number of residue classes, `b = ⌈B_* log (N + 2)⌉` -/
noncomputable def nb (Bst : ℝ) (N : ℕ) : ℕ := ⌈Bst * Real.log (N + 2)⌉₊

lemma log_N2_pos (N : ℕ) : 0 < Real.log ((N : ℝ) + 2) :=
  Real.log_pos (by have := Nat.cast_nonneg (α := ℝ) N; linarith)

lemma half_le_log_N2 (N : ℕ) : 1 / 2 ≤ Real.log ((N : ℝ) + 2) := by
  have h2 : Real.log 2 ≤ Real.log ((N : ℝ) + 2) :=
    Real.log_le_log (by norm_num) (by have := Nat.cast_nonneg (α := ℝ) N; linarith)
  have := Real.log_two_gt_d9
  linarith

lemma nb_pos {Bst : ℝ} (hB : 0 < Bst) (N : ℕ) : 0 < nb Bst N :=
  Nat.ceil_pos.2 (mul_pos hB (log_N2_pos N))

/-- `(log (N + 2))² / N → 0` -/
lemma eventually_log_sq_le {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ N : ℕ in atTop, Real.log ((N : ℝ) + 2) ^ 2 ≤ δ * N := by
  have ht := (Real.tendsto_pow_log_div_mul_add_atTop 1 (-2) 2 one_ne_zero).comp
    (tendsto_atTop_add_const_right atTop (2 : ℝ) tendsto_natCast_atTop_atTop)
  have hev := ht.eventually (gt_mem_nhds hδ)
  filter_upwards [hev, eventually_ge_atTop 1] with N hN hN1
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN1
  simp only [Function.comp_apply] at hN
  have e : 1 * ((N : ℝ) + 2) + -2 = N := by ring
  rw [e, div_lt_iff₀ hN'] at hN
  exact hN.le

/-- **Lemma 8.2, the averaged error** ("Here entropy is in natural units ... the mean cost ... is
at most `(∑_classes H(𝖡) / 2N)^{1/2} ≪ √(b log(N+2) / N)`", and (8.3):
`N⁻¹ ∑_{j ≤ N} ‖…‖_TV ≪ log(N+2)/√N`).

Inputs, for every `N ≥ 1`:
* `hclass` (Lemma 8.2 `first_row_estimate`, applied to the indices of one residue class modulo
  `b = ⌈B_* log(N+2)⌉`, reindexed from the largest to the smallest): the errors `e N j` of the
  classes sum to at most `√(n_c log|𝔅| / 2) + ∑ ε_j`;
* `hrec` (G): "Hodge distortion, compact comparison at a hit and the terminal norm convention
  give `|W_J| ≤ 2N + O(1)`", so the record `𝖡 = ⌊W_J⌋` takes at most `C (N + 2)` values;
* `hεh` (G, step "Comparison with the history alone"): `Pr(H_j, f_j ≠ f̃_j) ≪ N^{-2}`, "uniform
  in `j`".
Conclusion: the mean error tends to zero. -/
theorem tv_mean_small {Bst Crec Chist : ℝ} (hB : 0 < Bst) (hCrec : 1 ≤ Crec)
    (hChist : 0 ≤ Chist) (nrec : ℕ → ℕ) (hrec1 : ∀ N, 1 ≤ nrec N)
    (hrec : ∀ N, (nrec N : ℝ) ≤ Crec * (N + 2)) (e εh : ℕ → ℕ → ℝ≥0∞)
    (hεh : ∀ N j, 1 ≤ N → εh N j ≤ ENNReal.ofReal (Chist / N ^ 2))
    (hclass : ∀ N, 1 ≤ N → ∀ c < nb Bst N, ∑ j ∈ cls (nb Bst N) N c, e N j ≤
      ENNReal.ofReal (Real.sqrt ((cls (nb Bst N) N c).card * (Real.log (nrec N) / 2))) +
        ∑ j ∈ cls (nb Bst N) N c, εh N j) :
    ∀ ε > 0, ∀ᶠ N : ℕ in atTop, ∑ j ∈ Finset.Icc 1 N, e N j ≤ ENNReal.ofReal (ε * N) := by
  intro ε hε
  set c₀ : ℝ := Real.log Crec with hc₀
  have hc₀0 : 0 ≤ c₀ := Real.log_nonneg hCrec
  set Kc : ℝ := (Bst + 2) * (2 * c₀ + 1) with hKc
  have hKc0 : 0 < Kc := by positivity
  have ev1 := eventually_log_sq_le (δ := ε ^ 2 / (4 * Kc)) (by positivity)
  have ev2 : ∀ᶠ N : ℕ in atTop, Chist ≤ ε / 2 * N := by
    obtain ⟨n, hn⟩ := exists_nat_ge (2 * Chist / ε)
    refine eventually_atTop.2 ⟨n, fun N hN => ?_⟩
    have : 2 * Chist / ε ≤ N := hn.trans (by exact_mod_cast hN)
    rw [div_le_iff₀ hε] at this
    linarith
  filter_upwards [ev1, ev2, eventually_ge_atTop 1] with N h1 h2 hN1
  have hN : (0 : ℝ) < N := by exact_mod_cast hN1
  set b := nb Bst N with hbdef
  have hb := nb_pos hB N
  set L : ℝ := Real.log ((N : ℝ) + 2) with hL
  have hL2 := half_le_log_N2 N
  set X : ℝ := Real.log (nrec N) / 2 with hXdef
  have hX0 : 0 ≤ X := by
    have : (1 : ℝ) ≤ nrec N := by exact_mod_cast hrec1 N
    rw [hXdef]; exact div_nonneg (Real.log_nonneg this) (by norm_num)
  -- the bound for each class, summed
  have hsum : ∑ j ∈ Finset.Icc 1 N, e N j ≤
      ENNReal.ofReal (Real.sqrt (b * N * X)) + ∑ j ∈ Finset.Icc 1 N, εh N j := by
    rw [← sum_cls hb N, ← sum_cls hb N]
    calc ∑ c ∈ Finset.range b, ∑ j ∈ cls b N c, e N j
        ≤ ∑ c ∈ Finset.range b, (ENNReal.ofReal (Real.sqrt ((cls b N c).card * X)) +
            ∑ j ∈ cls b N c, εh N j) :=
          Finset.sum_le_sum fun c hc => hclass N hN1 c (Finset.mem_range.1 hc)
      _ = ENNReal.ofReal (∑ c ∈ Finset.range b, Real.sqrt ((cls b N c).card * X)) +
            ∑ c ∈ Finset.range b, ∑ j ∈ cls b N c, εh N j := by
          rw [Finset.sum_add_distrib, ENNReal.ofReal_sum_of_nonneg fun c _ => Real.sqrt_nonneg _]
      _ ≤ _ := by gcongr; exact sum_sqrt_cls_le hb N hX0
  -- the history errors
  have hεsum : ∑ j ∈ Finset.Icc 1 N, εh N j ≤ ENNReal.ofReal (Chist / N) := by
    calc ∑ j ∈ Finset.Icc 1 N, εh N j ≤ ∑ _j ∈ Finset.Icc 1 N, ENNReal.ofReal (Chist / N ^ 2) :=
          Finset.sum_le_sum fun j _ => hεh N j hN1
      _ = ENNReal.ofReal (N * (Chist / N ^ 2)) := by
          rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, ENNReal.ofReal_mul (by positivity),
            ENNReal.ofReal_natCast]
          simp
      _ = ENNReal.ofReal (Chist / N) := by
          congr 1
          field_simp
  -- the arithmetic: `b X ≤ K L²`
  have hbL : (b : ℝ) ≤ (Bst + 2) * L := by
    have := (Nat.ceil_lt_add_one (by positivity : 0 ≤ Bst * L)).le
    rw [hbdef, nb]
    calc (⌈Bst * L⌉₊ : ℝ) ≤ Bst * L + 1 := this
      _ ≤ (Bst + 2) * L := by nlinarith
  have hXL : X ≤ (2 * c₀ + 1) * L := by
    have hpos : (0 : ℝ) < nrec N := by exact_mod_cast hrec1 N
    have h3 : Real.log (nrec N) ≤ c₀ + L := by
      rw [hc₀, hL, ← Real.log_mul (by linarith) (by linarith)]
      exact Real.log_le_log hpos (hrec N)
    rw [hXdef]
    nlinarith
  have hbX : (b : ℝ) * X ≤ Kc * L ^ 2 := by
    calc (b : ℝ) * X ≤ ((Bst + 2) * L) * ((2 * c₀ + 1) * L) :=
          mul_le_mul hbL hXL hX0 (by positivity)
      _ = Kc * L ^ 2 := by rw [hKc]; ring
  have hsq : Real.sqrt (b * N * X) ≤ ε / 2 * N := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    calc (b : ℝ) * N * X = (b * X) * N := by ring
      _ ≤ Kc * L ^ 2 * N := mul_le_mul_of_nonneg_right hbX hN.le
      _ ≤ Kc * (ε ^ 2 / (4 * Kc) * N) * N := by gcongr
      _ = (ε / 2 * N) ^ 2 := by field_simp; ring
  have hCN : Chist / N ≤ ε / 2 * N := by
    rw [div_le_iff₀ hN]
    have : (1 : ℝ) ≤ N := by exact_mod_cast hN1
    nlinarith
  calc ∑ j ∈ Finset.Icc 1 N, e N j
      ≤ ENNReal.ofReal (Real.sqrt (b * N * X)) + ENNReal.ofReal (Chist / N) :=
        hsum.trans (by gcongr)
    _ ≤ ENNReal.ofReal (ε / 2 * N) + ENNReal.ofReal (ε / 2 * N) := by gcongr
    _ = ENNReal.ofReal (ε * N) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1; ring

/-! ### The experiment at one visit -/

section Visit

open ProbabilityTheory

variable {X Pt 𝒱 : Type*} [MeasurableSpace X] [MeasurableSpace Pt] [MeasurableSpace 𝒱]

/-- **the experiment (8.1) at one visit**, as a measure on pairs (source, partner label):
`u(ω) ρ(dω) K(ω, da')`, where the retained density `u` already contains `1_{H_j}` and the depth
condition, and the partner label is drawn by a kernel from the data `v(ω)` revealed at the visit
("At a hit draw any data `R_j` by a probability kernel depending only on `(a, j, N, m_j)`"). -/
noncomputable def experiment (ρ : Measure X) (u : X → ℝ) (v : X → 𝒱) (hv : Measurable v)
    (κ : Kernel 𝒱 Pt) : Measure (X × Pt) :=
  (ρ.withDensity fun ω => ENNReal.ofReal (u ω)) ⊗ₘ (κ.comap v hv)

lemma experiment_apply (ρ : Measure X) [SFinite ρ] {u : X → ℝ} (hu : Measurable u) (v : X → 𝒱)
    (hv : Measurable v) (κ : Kernel 𝒱 Pt) [IsSFiniteKernel κ] {F : Set (X × Pt)}
    (hF : MeasurableSet F) :
    experiment ρ u v hv κ F = ∫⁻ ω, ENNReal.ofReal (u ω) * κ (v ω) (Prod.mk ω ⁻¹' F) ∂ρ := by
  rw [experiment, Measure.compProd_apply hF]
  exact lintegral_withDensity_eq_lintegral_mul ρ (ENNReal.measurable_ofReal.comp hu)
    (Kernel.measurable_kernel_prodMk_left (κ := κ.comap v hv) hF)

/-- **Adjoining the partner draw to the first-row estimate** (Lemma 8.2: "adjoining the kernel
data and forgetting the history proves (8.3)"; `TVLe.prod_compProd`): if the law of `(C_j, v_j)`
on the hits is within `e` of `Unif ⊗ law(v_j)`, then so is the law of `(C_j, (v_j, a'))` under the
unrestricted hit experiment, `a'` drawn by a kernel from `v_j`. -/
theorem tvLe_adjoin_partner {𝒞 : Type*} [Fintype 𝒞] [Nonempty 𝒞] [MeasurableSpace 𝒞]
    [MeasurableSingletonClass 𝒞] (μ : Measure X) [IsFiniteMeasure μ] (C : X → 𝒞)
    (hC : Measurable C) (v : X → 𝒱) (hv : Measurable v) (κ : Kernel 𝒱 Pt) [IsMarkovKernel κ]
    {e : ℝ≥0∞} (h : TVLe (μ.map fun ω => (C ω, v ω)) ((unifFin 𝒞).prod (μ.map v)) e) :
    TVLe ((μ ⊗ₘ κ.comap v hv).map fun q => (C q.1, (v q.1, q.2)))
      ((unifFin 𝒞).prod ((μ.map v) ⊗ₘ κ)) e := by
  have h1 := h.prod_compProd κ
  have h2 := h1.map (MeasurableEquiv.prodAssoc (α := 𝒞) (β := 𝒱) (γ := Pt)).measurable
  rw [MeasurableEquiv.map_map_symm] at h2
  have hG : Measurable fun q : X × Pt => (C q.1, (v q.1, q.2)) :=
    (hC.comp measurable_fst).prodMk ((hv.comp measurable_fst).prodMk measurable_snd)
  have e1 : ((μ.map fun ω => (C ω, v ω)) ⊗ₘ (κ.comap Prod.snd measurable_snd)).map
      MeasurableEquiv.prodAssoc = (μ ⊗ₘ κ.comap v hv).map fun q => (C q.1, (v q.1, q.2)) := by
    ext S hS
    have hS' := MeasurableEquiv.prodAssoc.measurable hS
    rw [Measure.map_apply MeasurableEquiv.prodAssoc.measurable hS, Measure.map_apply hG hS,
      Measure.compProd_apply hS', Measure.compProd_apply (hG hS),
      lintegral_map (Kernel.measurable_kernel_prodMk_left hS') (hC.prodMk hv)]
    rfl
  rw [e1] at h2
  exact h2

/-- **The forecast failures at one visit** (Lemma 8.8, step "Returning to the experiment", with
Lemma 8.7): the experiment mass of the forecast failures is at most `(M₀ + 1) s + e`.

* `huH` (D): the retained density lives on the hit event ("`u(ω) ∈ [0,1]` the density of the
  retained source within the hit event `H_j`"); so the experiment is dominated by the
  unrestricted hit experiment ("Here one bounds the joint event by the unrestricted ...");
* `htv` (Lemma 8.2 `first_row_estimate`): the law of `(C_j, V_j)` on the hits;
* `hFR` (Lemma 8.7): the failures lie, almost surely, in the relation `R` of the occupied failing
  cells ("the relation `C_j ∈ I(V_j)` ... holds almost surely on the event");
* `hcover`, `hstrip` (E: `row_test_cells_le`, `graph_test_cells_le`): "at each exact data value
  assign one retained failing witness per occupied cell to one ball", and each of the `M₀ + 1`
  alternatives occupies a proportion at most `s` of the cells. The proof is `failure_mass_le`
  (Lemma 8.7) applied to the law of `(C_j, V_j)`. -/
theorem forecast_mass_le (ρ : Measure X) [IsFiniteMeasure ρ] (hρ1 : ρ univ ≤ 1) {H : Set X}
    (hH : MeasurableSet H) {u : X → ℝ} (hu : Measurable u) (hu01 : ∀ ω, u ω ∈ Icc (0 : ℝ) 1)
    (huH : ∀ ω, u ω ≤ H.indicator 1 ω) (v : X → 𝒱) (hv : Measurable v) (κ : Kernel 𝒱 Pt)
    [IsMarkovKernel κ] {𝒞 : Type*} [Fintype 𝒞] [Nonempty 𝒞] [MeasurableSpace 𝒞]
    [MeasurableSingletonClass 𝒞] (C : X → 𝒞) (hC : Measurable C) {e : ℝ≥0∞}
    (htv : TVLe ((ρ.restrict H).map fun ω => (C ω, v ω))
      ((unifFin 𝒞).prod ((ρ.restrict H).map v)) e)
    {F : Set (X × Pt)} (hF : MeasurableSet F) {R : Set (𝒞 × (𝒱 × Pt))} (hR : MeasurableSet R)
    (hFR : ((ρ.restrict H) ⊗ₘ κ.comap v hv) (F \ (fun q => (C q.1, (v q.1, q.2))) ⁻¹' R) = 0)
    (M₀ : ℕ) (A : Fin (M₀ + 1) → 𝒱 × Pt → Finset 𝒞)
    (hcover : ∀ w c, (c, w) ∈ R → ∃ i, c ∈ A i w) {sF : ℝ≥0∞}
    (hstrip : ∀ i w, ((A i w).card : ℝ≥0∞) / (Fintype.card 𝒞 : ℝ≥0∞) ≤ sF) :
    experiment ρ u v hv κ F ≤ (M₀ + 1) * sF + e := by
  classical
  have hG : Measurable fun q : X × Pt => (C q.1, (v q.1, q.2)) :=
    (hC.comp measurable_fst).prodMk ((hv.comp measurable_fst).prodMk measurable_snd)
  have hk : Measurable fun ω => κ (v ω) (Prod.mk ω ⁻¹' F) :=
    Kernel.measurable_kernel_prodMk_left (κ := κ.comap v hv) hF
  -- the experiment is dominated by the unrestricted hit experiment
  have h1 : experiment ρ u v hv κ F ≤ ((ρ.restrict H) ⊗ₘ κ.comap v hv) F := by
    rw [experiment_apply ρ hu v hv κ hF, Measure.compProd_apply hF,
      ← lintegral_indicator hH]
    refine lintegral_mono fun ω => ?_
    by_cases hω : ω ∈ H
    · rw [indicator_of_mem hω]
      have : ENNReal.ofReal (u ω) ≤ 1 := ENNReal.ofReal_le_one.2 (hu01 ω).2
      calc ENNReal.ofReal (u ω) * κ (v ω) (Prod.mk ω ⁻¹' F) ≤ 1 * κ (v ω) (Prod.mk ω ⁻¹' F) := by
            gcongr
        _ = _ := one_mul _
    · have h0 : u ω = 0 := le_antisymm (by simpa [indicator_of_notMem hω] using huH ω) (hu01 ω).1
      rw [h0, ENNReal.ofReal_zero, zero_mul]
      exact zero_le
  -- the failures are charged to the occupied cells
  have h2 : ((ρ.restrict H) ⊗ₘ κ.comap v hv) F ≤
      (((ρ.restrict H) ⊗ₘ κ.comap v hv).map fun q => (C q.1, (v q.1, q.2))) R := by
    rw [Measure.map_apply hG hR]
    calc ((ρ.restrict H) ⊗ₘ κ.comap v hv) F
        ≤ ((ρ.restrict H) ⊗ₘ κ.comap v hv) ((fun q => (C q.1, (v q.1, q.2))) ⁻¹' R ∪
            (F \ (fun q => (C q.1, (v q.1, q.2))) ⁻¹' R)) :=
          measure_mono fun q hq => by
            by_cases h : q ∈ (fun q => (C q.1, (v q.1, q.2))) ⁻¹' R
            · exact Or.inl h
            · exact Or.inr ⟨hq, h⟩
      _ ≤ _ := (measure_union_le _ _).trans (by rw [hFR, add_zero])
  have hlam : ((ρ.restrict H).map v ⊗ₘ κ) univ ≤ 1 := by
    rw [Measure.compProd_apply_univ, Measure.map_apply hv MeasurableSet.univ, preimage_univ,
      Measure.restrict_apply_univ]
    exact (measure_mono (subset_univ H)).trans hρ1
  have h3 := failure_mass_le _ _ hlam
    (tvLe_adjoin_partner (ρ.restrict H) C hC v hv κ htv) hR M₀ A hcover
    (s := sF) hstrip
  exact h1.trans (h2.trans h3)

end Visit

/-! ### Lemma 8.5 in the coordinates of the experiment -/

section Domination

open ProbabilityTheory

variable {X : Type*} [MeasurableSpace X]

/-- **Lemma 8.5 for the experiment on the sources.**  `ι` sends a source to its earlier point
`(a, x)` (plaque label and first row) at time `-j`; in these coordinates the experiment is the
experiment (8.1) of `corrected_partner_le`, "`∑_m 1_{H_j} u 1_{m_j = m} 𝔪_j(dω) K_m(a, da')`"
(`hexp`, D), and `𝔪_j = L_j ⊗ ℓ` is the disintegration of "the restriction of `ρ_j` to the outer
sections" (`hm`, D).  Then the law of the corrected partner `(a', x')` is at most `C` times the
law `ρ_j` of the earlier point.  `hlemma` is the conclusion of `corrected_partner_le`
(Lemma 8.5), in exactly the form that theorem produces. -/
theorem partner_law_le {𝒜 Xs : Type*} [MeasurableSpace 𝒜] [MeasurableSpace Xs]
    (Exp : Measure (X × 𝒜)) (ι : X → 𝒜 × Xs) (hι : Measurable ι) (ρ : Measure X)
    (L : Measure 𝒜) (ℓ : Kernel 𝒜 Xs) (K : ℤ → Kernel 𝒜 𝒜)
    (um : ℤ → (𝒜 × Xs) × 𝒜 → ℝ≥0∞) (Φ' : (𝒜 × Xs) × 𝒜 → Xs) (hΦ' : Measurable Φ')
    (C : ℝ≥0∞)
    (hlemma : Measure.sum (fun m : ℤ => (((L ⊗ₘ ℓ) ⊗ₘ ((K m).prodMkRight Xs)).withDensity
        (um m)).map (fun p => (p.2, Φ' p))) ≤ C • (L ⊗ₘ ℓ))
    (hexp : Exp.map (fun q => (ι q.1, q.2)) =
      Measure.sum (fun m : ℤ => ((L ⊗ₘ ℓ) ⊗ₘ ((K m).prodMkRight Xs)).withDensity (um m)))
    (hm : L ⊗ₘ ℓ ≤ ρ.map ι) :
    Exp.map (fun q => (q.2, Φ' (ι q.1, q.2))) ≤ C • ρ.map ι := by
  have hg : Measurable fun q : X × 𝒜 => (ι q.1, q.2) :=
    (hι.comp measurable_fst).prodMk measurable_snd
  have hf : Measurable fun p : (𝒜 × Xs) × 𝒜 => (p.2, Φ' p) := measurable_snd.prodMk hΦ'
  have e : Exp.map (fun q => (q.2, Φ' (ι q.1, q.2))) =
      (Exp.map fun q => (ι q.1, q.2)).map fun p => (p.2, Φ' p) := by
    rw [Measure.map_map hf hg]
    rfl
  rw [e, hexp, Measure.map_sum hf.aemeasurable]
  refine hlemma.trans ?_
  refine Measure.le_iff.2 fun S hS => ?_
  rw [smul_apply, smul_apply, smul_eq_mul, smul_eq_mul]
  gcongr

end Domination

end DiscreteLoss

/-! ## The counts -/

namespace DiscreteLoss

/-! ### Counting cells -/

/-- **cells met by a set of bounded diameter**: points within `R r` of a common point (in each
coordinate) lie in at most `(2R + 2)^n` cells of side `r` ("Smooth coordinates with bounded
derivatives give boundedly many successor cells"; "by covering an ordinary Euclidean ball") -/
theorem card_image_bin_le {n : ℕ} {r R : ℝ} (hr : 0 < r) (hR : 0 ≤ R)
    (T : Finset (Fin n → ℝ)) (c : Fin n → ℝ) (hT : ∀ z ∈ T, ∀ k, |z k - c k| ≤ R * r) :
    ((T.image (bin r)).card : ℝ) ≤ (2 * R + 2) ^ n := by
  classical
  set lo : Fin n → ℤ := fun k => ⌊c k / r - R⌋ with hlo
  set hi : Fin n → ℤ := fun k => ⌊c k / r + R⌋ with hhi
  have hsub : T.image (bin r) ⊆ Fintype.piFinset fun k => Finset.Icc (lo k) (hi k) := by
    intro b hb
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hb
    rw [Fintype.mem_piFinset]
    intro k
    have h := abs_le.1 (hT z hz k)
    have h1 : c k / r - R ≤ z k / r := by
      rw [sub_le_iff_le_add, div_add' _ _ _ hr.ne', div_le_div_iff_of_pos_right hr]; linarith
    have h2 : z k / r ≤ c k / r + R := by
      rw [div_add' _ _ _ hr.ne', div_le_div_iff_of_pos_right hr]; linarith
    exact Finset.mem_Icc.2 ⟨Int.floor_mono h1, Int.floor_mono h2⟩
  have hk : ∀ k, (((Finset.Icc (lo k) (hi k)).card : ℕ) : ℝ) ≤ 2 * R + 2 := by
    intro k
    rw [Int.card_Icc]
    rcases le_or_gt (hi k + 1 - lo k) 0 with h | h
    · rw [Int.toNat_of_nonpos h]; simp only [Nat.cast_zero]; linarith
    · have e : ((hi k + 1 - lo k).toNat : ℝ) = ((hi k + 1 - lo k : ℤ) : ℝ) := by
        exact_mod_cast Int.toNat_of_nonneg h.le
      rw [e]
      push_cast
      have h1 := Int.floor_le (c k / r + R)
      have h2 := Int.lt_floor_add_one (c k / r - R)
      linarith
  calc ((T.image (bin r)).card : ℝ)
      ≤ ((Fintype.piFinset fun k => Finset.Icc (lo k) (hi k)).card : ℝ) := by
        exact_mod_cast Finset.card_le_card hsub
    _ = ∏ k, (((Finset.Icc (lo k) (hi k)).card : ℕ) : ℝ) := by
        rw [Fintype.card_piFinset]; push_cast; rfl
    _ ≤ ∏ _k : Fin n, (2 * R + 2) :=
        Finset.prod_le_prod₀ (fun k _ => Nat.cast_nonneg _) fun k _ => hk k
    _ = (2 * R + 2) ^ n := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- **the count of next messages from keys and cells**: a finite list on which the pair (key,
cell) is injective, with at most `c` keys and, for each key `a`, all points within `R r_a` of a
common point, has at most `c (2R + 2)^n` elements -/
theorem card_le_of_keys_bins {ι α : Type*} [DecidableEq ι] [DecidableEq α] {n : ℕ}
    (S : Finset ι) (key : ι → α) (z : ι → Fin n → ℝ) (r : α → ℝ) (hr : ∀ a, 0 < r a) {R c : ℝ}
    (hR : 0 ≤ R) (hinj : Set.InjOn (fun i => (key i, bin (r (key i)) (z i))) S)
    (hkey : ((S.image key).card : ℝ) ≤ c)
    (hnear : ∀ a, ∃ ctr : Fin n → ℝ, ∀ i ∈ S, key i = a → ∀ k, |z i k - ctr k| ≤ R * r a) :
    (S.card : ℝ) ≤ c * (2 * R + 2) ^ n := by
  classical
  have h := DiscreteAssembly.card_le_of_fibers S key (X := (2 * R + 2) ^ n) (Y := c)
    (by positivity) (fun U hU hconst => ?_) (fun U hU hinjU => ?_)
  · linarith [h, mul_comm ((2 * R + 2) ^ n) c]
  · -- one key: the cells are injective
    rcases U.eq_empty_or_nonempty with hU0 | ⟨i₀, hi₀⟩
    · subst hU0; simp only [Finset.card_empty, Nat.cast_zero]; positivity
    obtain ⟨ctr, hctr⟩ := hnear (key i₀)
    have hkey' : ∀ i ∈ U, key i = key i₀ := fun i hi => hconst i hi i₀ hi₀
    have hinjU : Set.InjOn (fun i => bin (r (key i₀)) (z i)) U := by
      intro i hi j hj e
      refine hinj (hU hi) (hU hj) ?_
      simp only at e ⊢
      rw [hkey' i hi, hkey' j hj, e]
    have hcard : U.card = ((U.image z).image (bin (r (key i₀)))).card := by
      rw [Finset.image_image]
      exact (Finset.card_image_of_injOn hinjU).symm
    rw [hcard]
    refine card_image_bin_le (hr _) hR _ ctr fun w hw k => ?_
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hw
    exact hctr i (hU hi) (hkey' i hi) k
  · -- injective keys
    rw [← Finset.card_image_of_injOn hinjU]
    exact le_trans (by exact_mod_cast Finset.card_le_card (Finset.image_subset_image hU)) hkey

/-- a set of outcomes realized by witnesses has cardinality at most `c` if every finite list of
witnesses with distinct outcomes has at most `c` elements -/
theorem encard_image_le {X O : Type*} (W : Set X) (f : X → O) {c : ℝ}
    (h : ∀ S : Finset X, (∀ ω ∈ S, ω ∈ W) → Set.InjOn f S → (S.card : ℝ) ≤ c) :
    ((f '' W).encard : ℝ≥0∞) ≤ ENNReal.ofReal c := by
  classical
  have hc0 : 0 ≤ c := by simpa using h ∅ (by simp) (by simp)
  have hfin : (f '' W).encard ≤ (⌊c⌋₊ : ℕ∞) := by
    by_contra hlt
    push Not at hlt
    obtain ⟨t, ht, htc⟩ := Set.exists_subset_encard_eq (Order.add_one_le_of_lt hlt)
    have htf : t.Finite := Set.finite_of_encard_eq_coe htc
    -- witnesses
    have hw : ∀ o ∈ htf.toFinset, ∃ ω ∈ W, f ω = o := fun o ho =>
      ht ((Set.Finite.mem_toFinset htf).1 ho)
    choose g hgW hgf using hw
    set S := htf.toFinset.attach.image fun o => g o.1 o.2 with hS
    have hSinj : Set.InjOn f S := by
      intro ω hω ω' hω' e
      obtain ⟨o, _, rfl⟩ := Finset.mem_image.1 hω
      obtain ⟨o', _, rfl⟩ := Finset.mem_image.1 hω'
      rw [hgf, hgf] at e
      have : o = o' := Subtype.ext e
      rw [this]
    have hScard : S.card = htf.toFinset.card := by
      rw [hS, Finset.card_image_of_injOn, Finset.card_attach]
      intro o _ o' _ e
      have := congrArg f e
      simp only [hgf] at this
      exact Subtype.ext this
    have htcard : (htf.toFinset.card : ℕ∞) = ⌊c⌋₊ + 1 := by
      rw [← htc, htf.encard_eq_coe_toFinset_card]
    have h1 := h S (fun ω hω => by
      obtain ⟨o, _, rfl⟩ := Finset.mem_image.1 hω
      exact hgW _ _) hSinj
    rw [hScard] at h1
    have h2 : htf.toFinset.card = ⌊c⌋₊ + 1 := by exact_mod_cast htcard
    rw [h2] at h1
    push_cast at h1
    linarith [Nat.lt_floor_add_one c]
  calc ((f '' W).encard : ℝ≥0∞) ≤ ((⌊c⌋₊ : ℕ∞) : ℝ≥0∞) := by exact_mod_cast hfin
    _ = ENNReal.ofReal (⌊c⌋₊ : ℝ) := by rw [ENNReal.ofReal_natCast]; rfl
    _ ≤ ENNReal.ofReal c := ENNReal.ofReal_le_ofReal (Nat.floor_le hc0)

/-! ### The three counts of the discrete experiment -/

/-- **next messages per matrix** (Section 9.3, "Ordinary successor count"): the field `hrest` of
`DiscreteExperiment` at one message, label and index.  For a fixed partner and a fixed block
matrix, the successful candidates with distinct outcomes number at most `C_ks (2R + 2)^n (1 + h)`.

Hypotheses:
* `hout`, `hmsg` (D, Definition 9.1(c),(e)): an outcome is the pair of the block matrix and the
  next message; the next message is its key (next patch and scale index) together with its cell,
  the cell of side `r` (fixed by the key: "Use dyadic plane cells by rounding the depths") of the
  smooth coordinates `z` of the next planes;
* `hkey` (G): "For each matrix allowed by the row estimate there are `O(1+h)` next scale
  indices", and finitely many patches;
* `hnear` (Lemma 9.6, `dist_transport_le`; G: smooth coordinates): for almost every partner, "For a
  fixed partner label and a fixed block matrix, `AE'` is a single linear image ... all occupied
  successor planes are within twice that bound of one another, for a given next patch and scale
  bin": the coordinates are within `R r` of those of the common image. The proof is the cell count
  `card_le_of_keys_bins` ("Smooth coordinates with bounded derivatives give boundedly many
  successor cells"). -/
theorem rest_count {X O Msg Pt α : Type*} [MeasurableSpace Pt] [DecidableEq X] [DecidableEq α]
    {d n : ℕ} (κ : Measure Pt) (Cand : X → Prop) (out : X → O) (Suc : X → Set Pt)
    (A : O → Matrix (Fin d) (Fin d) ℝ) (msgOf : O → Msg) (key : Msg → α) (z : Msg → Fin n → ℝ)
    (r : α → ℝ) (hr : ∀ a, 0 < r a) {R Cks h : ℝ} (hR : 0 ≤ R)
    (hout : ∀ o o', A o = A o' → msgOf o = msgOf o' → o = o')
    (hmsg : ∀ μ μ', key μ = key μ' → bin (r (key μ)) (z μ) = bin (r (key μ')) (z μ') → μ = μ')
    (hkey : ∀ T : Finset X, (∀ ω ∈ T, Cand ω) → (∀ ω ∈ T, ∀ ω' ∈ T, A (out ω) = A (out ω')) →
      ((T.image fun ω => key (msgOf (out ω))).card : ℝ) ≤ Cks * (1 + h))
    (hnear : ∀ᵐ a ∂κ, ∀ B : Matrix (Fin d) (Fin d) ℝ, ∀ k : α, ∃ ctr : Fin n → ℝ, ∀ ω, Cand ω →
      a ∈ Suc ω → A (out ω) = B → key (msgOf (out ω)) = k →
        ∀ i, |z (msgOf (out ω)) i - ctr i| ≤ R * r k) :
    ∀ S : Finset X, (∀ ω ∈ S, Cand ω) → Set.InjOn out S →
      (∀ ω ∈ S, ∀ ω' ∈ S, A (out ω) = A (out ω')) →
      ∀ᵐ a ∂κ, (∀ ω ∈ S, a ∈ Suc ω) → (S.card : ℝ) ≤ Cks * (2 * R + 2) ^ n * (1 + h) := by
  intro S hS hinj hA
  filter_upwards [hnear] with a ha hsuc
  have hinj' : Set.InjOn (fun ω => (key (msgOf (out ω)),
      bin (r (key (msgOf (out ω)))) (z (msgOf (out ω))))) S := by
    intro ω hω ω' hω' e
    simp only [Prod.mk.injEq] at e
    exact hinj hω hω' (hout _ _ (hA ω hω ω' hω') (hmsg _ _ e.1 e.2))
  have hnear' : ∀ k, ∃ ctr : Fin n → ℝ, ∀ ω ∈ S, key (msgOf (out ω)) = k →
      ∀ i, |z (msgOf (out ω)) i - ctr i| ≤ R * r k := by
    intro k
    rcases S.eq_empty_or_nonempty with h0 | ⟨ω₀, hω₀⟩
    · exact ⟨0, fun ω hω => by simp [h0] at hω⟩
    obtain ⟨ctr, hctr⟩ := ha (A (out ω₀)) k
    exact ⟨ctr, fun ω hω hk => hctr ω (hS ω hω) (hsuc ω hω) (hA ω hω ω₀ hω₀) hk⟩
  have := card_le_of_keys_bins S (fun ω => key (msgOf (out ω))) (fun ω => z (msgOf (out ω))) r hr
    hR hinj' (hkey S hS hA) hnear'
  linarith

/-- **initialization** (Section 9.3, "Gaps and parameters"): the field `hinitc` of
`DiscreteExperiment` at one label and index `l`.

Hypotheses:
* `hcode` (D + G, Convention 7.1): "send the initial cells outright and subdivide the two
  terminal rows at scale `O(e^{-2l})` to specify the first matrix by continuation": an
  initialization is determined by its initial key and the cell of side `c_r e^{-2l}` of the
  terminal rows `zt`;
* `hkey` (G): at most `C_st (1 + l) e^{B_k l}` initial keys, the initial cells "sent outright"
  ("The plane depths are `O(l+1)` on the compact bounds"; "This costs the same linear rate, plus
  a fixed parameter cost once"; "Only `C_*` may depend on the eventual fine widths, and it must
  be independent of `N`");
* `hbox` (G): the terminal rows lie in a fixed compact box (radius `R_t` about `ctr`).
Conclusion: at most `C_st (2R_t/c_r + 2)^n (1+l)^q e^{Bl}` initializations, for `B_k + 2n ≤ B`
and `q ≥ 1`. -/
theorem init_count {X O α : Type*} [DecidableEq X] [DecidableEq α] {n q : ℕ} (W : Set X)
    (init : X → O) (key : O → α) (zt : O → Fin n → ℝ) (l : ℕ) {cr Rt Cst Bk B : ℝ}
    (hcr : 0 < cr) (hRt : 0 ≤ Rt) (hB : Bk + 2 * n ≤ B) (hq : 1 ≤ q)
    (hcode : ∀ o o', key o = key o' →
      bin (cr * Real.exp (-(2 * l))) (zt o) = bin (cr * Real.exp (-(2 * l))) (zt o') → o = o')
    (hkey : ∀ T : Finset X, (∀ ω ∈ T, ω ∈ W) →
      ((T.image fun ω => key (init ω)).card : ℝ) ≤ Cst * (1 + l) * Real.exp (Bk * l))
    (ctr : Fin n → ℝ) (hbox : ∀ ω ∈ W, ∀ i, |zt (init ω) i - ctr i| ≤ Rt) :
    {o | ∃ ω ∈ W, init ω = o}.encard ≤
      ENNReal.ofReal (Cst * (2 * Rt / cr + 2) ^ n * (1 + l) ^ q * Real.exp (B * l)) := by
  classical
  set r : ℝ := cr * Real.exp (-(2 * l)) with hrdef
  have hr : 0 < r := by positivity
  set R : ℝ := Rt / r with hRdef
  have hR : 0 ≤ R := by positivity
  have hRr : R * r = Rt := by rw [hRdef]; field_simp
  have hcount : ∀ S : Finset X, (∀ ω ∈ S, ω ∈ W) → Set.InjOn init S →
      (S.card : ℝ) ≤ Cst * (1 + l) * Real.exp (Bk * l) * (2 * R + 2) ^ n := by
    intro S hS hinj
    refine card_le_of_keys_bins S (fun ω => key (init ω)) (fun ω => zt (init ω)) (fun _ => r)
      (fun _ => hr) hR (fun ω hω ω' hω' e => ?_) (hkey S hS)
      (fun k => ⟨ctr, fun ω hω _ i => by rw [hRr]; exact hbox ω (hS ω hω) i⟩)
    simp only [Prod.mk.injEq] at e
    exact hinj hω hω' (hcode _ _ e.1 e.2)
  have h1 := encard_image_le W init hcount
  refine h1.trans (ENNReal.ofReal_le_ofReal ?_)
  have hl : (0 : ℝ) ≤ l := Nat.cast_nonneg l
  have hCst : 0 ≤ Cst := by
    have := hkey ∅ (by simp)
    simp only [Finset.image_empty, Finset.card_empty, Nat.cast_zero] at this
    by_contra hneg
    push Not at hneg
    have : Cst * (1 + l) * Real.exp (Bk * l) < 0 :=
      mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hneg (by linarith)) (Real.exp_pos _)
    linarith
  have he : 2 * R + 2 ≤ (2 * Rt / cr + 2) * Real.exp (2 * l) := by
    have h1e : 1 ≤ Real.exp (2 * l) := Real.one_le_exp (by positivity)
    have hRe : R = Rt / cr * Real.exp (2 * l) := by
      rw [hRdef, hrdef, Real.exp_neg]; field_simp
    rw [hRe, mul_div_assoc]
    nlinarith [div_nonneg hRt hcr.le]
  have hq' : 1 + (l : ℝ) ≤ (1 + l) ^ q := by
    calc 1 + (l : ℝ) = (1 + l) ^ 1 := (pow_one _).symm
      _ ≤ (1 + l) ^ q := pow_le_pow_right₀ (by linarith) hq
  have hexp : Real.exp (Bk * l) * Real.exp (2 * n * l) ≤ Real.exp (B * l) := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.2 (by nlinarith)
  calc Cst * (1 + l) * Real.exp (Bk * l) * (2 * R + 2) ^ n
      ≤ Cst * (1 + l) * Real.exp (Bk * l) * ((2 * Rt / cr + 2) * Real.exp (2 * l)) ^ n := by
        gcongr
    _ = Cst * (2 * Rt / cr + 2) ^ n * (1 + l) * (Real.exp (Bk * l) * Real.exp (2 * n * l)) := by
        rw [mul_pow, ← Real.exp_natCast_mul]; ring_nf
    _ ≤ Cst * (2 * Rt / cr + 2) ^ n * (1 + l) ^ q * Real.exp (B * l) := by
        have : 0 ≤ Cst * (2 * Rt / cr + 2) ^ n := by
          have : 0 ≤ 2 * Rt / cr := by positivity
          positivity
        gcongr

/-- **gaps** (Section 9.3, "Gaps and parameters"): the field `hgapc` of `DiscreteExperiment` at one
label, index, gap length `l` and current message `m₀`.  "Lemma 9.4, with `l` in place of `h` and
`J ≤ (Ce^l)^{dim V}`, bounds the number of matrix and next-row pairs by `O(e^{2l dim V})`"; for each
matrix "there are `O(1+l)` scale indices", and "the projected planes have diameter at most
`O(e^{4l})` in units of their new mesh"; "Smooth graph coordinates on the fixed patches give the
corresponding bounds on occupied cells".

Hypotheses (for every finite list of witnesses):
* `hout`, `hmsg` (D): outcome = (block matrix, next message), next message = (key, cell);
* `hkey` (G): at most `C_kl (1 + l)` keys for one matrix;
* `hnear` (G): for one matrix and one key, the coordinates of the next planes lie within
  `R_g e^{4l}` meshes of a common point;
* `hpack` (G, the inputs of Lemma 9.4 with `R = V`): "put `R = V` and center the ball at one
  current candidate row ... All current rows are in this ball, up to a compact factor.  The
  distance to the affine plane is zero": the inverse bound of `L = e^l A`, the radius bound, the
  Jacobian bound `Jac(L) ≤ (C_j e^l)^d` and the continuation convention.
The proof combines `row_packing` (Lemma 9.4) with the cell count of `card_le_of_keys_bins`
through the fiber count `card_le_of_fibers`. -/
theorem gap_count {X O Msg Msg' α : Type*} [DecidableEq X] [DecidableEq α] {d n q : ℕ}
    (W : Set X) (msgX : X → Msg') (m₀ : Msg') (out : X → O) (A : O → Matrix (Fin d) (Fin d) ℝ)
    (y : X → Fin d → ℝ) (msgOf : O → Msg) (key : Msg → α) (z : Msg → Fin n → ℝ) (r : α → ℝ)
    (hr : ∀ a, 0 < r a) (l : ℕ) {ρb a₀ C C₀ Cj Ckl Rg B : ℝ} (hρb : 0 < ρb) (ha₀ : 0 < a₀)
    (ha₀' : 2 * a₀ < 1) (hC : 0 ≤ C) (hC₀ : 0 ≤ C₀) (hCj : 0 < Cj) (hRg : 0 ≤ Rg)
    (hB : 4 * n + 2 * d ≤ B) (hq : 1 ≤ q)
    (hout : ∀ o o', A o = A o' → msgOf o = msgOf o' → o = o')
    (hmsg : ∀ μ μ', key μ = key μ' → bin (r (key μ)) (z μ) = bin (r (key μ')) (z μ') → μ = μ')
    (hkey : ∀ T : Finset X, (∀ ω ∈ T, ω ∈ W ∧ msgX ω = m₀) →
      (∀ ω ∈ T, ∀ ω' ∈ T, A (out ω) = A (out ω')) →
      ((T.image fun ω => key (msgOf (out ω))).card : ℝ) ≤ Ckl * (1 + l))
    (hnear : ∀ T : Finset X, (∀ ω ∈ T, ω ∈ W ∧ msgX ω = m₀) →
      (∀ ω ∈ T, ∀ ω' ∈ T, A (out ω) = A (out ω')) → ∀ k, ∃ ctr : Fin n → ℝ, ∀ ω ∈ T,
        key (msgOf (out ω)) = k → ∀ i, |z (msgOf (out ω)) i - ctr i| ≤ Rg * Real.exp (4 * l) * r k)
    (hpack : ∀ T : Finset X, (∀ ω ∈ T, ω ∈ W ∧ msgX ω = m₀) → ∃ b : Fin d → ℝ,
      (∀ ω ∈ T, ∀ v : Fin d → ℝ, v ⬝ᵥ v ≤
        C ^ 2 * (((Real.exp l • A (out ω)) *ᵥ v) ⬝ᵥ ((Real.exp l • A (out ω)) *ᵥ v))) ∧
      (∀ ω ∈ T, (y ω - b) ⬝ᵥ (y ω - b) ≤ (C₀ * ρb) ^ 2) ∧
      (∀ ω ∈ T, Real.sqrt (gramDet (Real.exp l • A (out ω))) ≤ (Cj * Real.exp (2 * l)) ^ d) ∧
      (∀ ω ∈ T, ∀ ω' ∈ T, ∀ w : Fin d → ℝ,
        ((Real.exp l • A (out ω)) *ᵥ (b + w - y ω)) ⬝ᵥ
          ((Real.exp l • A (out ω)) *ᵥ (b + w - y ω)) ≤ (a₀ * ρb) ^ 2 →
        ((Real.exp l • A (out ω')) *ᵥ (b + w - y ω')) ⬝ᵥ
          ((Real.exp l • A (out ω')) *ᵥ (b + w - y ω')) ≤ (a₀ * ρb) ^ 2 →
        Real.exp l • A (out ω) = Real.exp l • A (out ω'))) :
    {o | ∃ ω ∈ W, msgX ω = m₀ ∧ out ω = o}.encard ≤
      ENNReal.ofReal (Ckl * (2 * Rg + 2) ^ n * (2 ^ d * (2 * (C₀ + C * a₀) / a₀) ^ d * Cj ^ d) *
        (1 + l) ^ q * Real.exp (B * l)) := by
  classical
  set W' : Set X := {ω | ω ∈ W ∧ msgX ω = m₀} with hW'
  have hset : {o | ∃ ω ∈ W, msgX ω = m₀ ∧ out ω = o} = out '' W' := by
    ext o
    simp only [mem_ofPred_eq, mem_image, hW']
    constructor
    · rintro ⟨ω, hω, hm, rfl⟩; exact ⟨ω, ⟨hω, hm⟩, rfl⟩
    · rintro ⟨ω, ⟨hω, hm⟩, rfl⟩; exact ⟨ω, hω, hm, rfl⟩
  have hl : (0 : ℝ) ≤ l := Nat.cast_nonneg l
  have hel : 0 < Real.exp l := Real.exp_pos _
  have hCkl : 0 ≤ Ckl := by
    have := hkey ∅ (by simp) (by simp)
    simp only [Finset.image_empty, Finset.card_empty, Nat.cast_zero] at this
    by_contra hneg
    push Not at hneg
    have : Ckl * (1 + l) < 0 := mul_neg_of_neg_of_pos hneg (by linarith)
    linarith
  set L : X → Matrix (Fin d) (Fin d) ℝ := fun ω => Real.exp l • A (out ω) with hL
  set Xb : ℝ := Ckl * (1 + l) * (2 * (Rg * Real.exp (4 * l)) + 2) ^ n with hXb
  set Yb : ℝ := 2 ^ d * (2 * (C₀ + C * a₀) / a₀) ^ d * (Cj * Real.exp (2 * l)) ^ d with hYb
  have hcount : ∀ S : Finset X, (∀ ω ∈ S, ω ∈ W') → Set.InjOn out S → (S.card : ℝ) ≤ Xb * Yb := by
    intro S hS hinj
    refine DiscreteAssembly.card_le_of_fibers S (fun ω => (L ω, bin ρb (L ω *ᵥ y ω)))
      (by positivity) (fun U hU hc => ?_) (fun U hU hinjU => ?_)
    · -- one matrix and row bin: the next messages
      have hUW : ∀ ω ∈ U, ω ∈ W ∧ msgX ω = m₀ := fun ω hω => hS ω (hU hω)
      have hA : ∀ ω ∈ U, ∀ ω' ∈ U, A (out ω) = A (out ω') := by
        intro ω hω ω' hω'
        have e := congrArg Prod.fst (hc ω hω ω' hω')
        simp only [hL] at e
        have := congrArg (fun M => (Real.exp l)⁻¹ • M) e
        simpa [smul_smul, inv_mul_cancel₀ hel.ne'] using this
      refine card_le_of_keys_bins U (fun ω => key (msgOf (out ω))) (fun ω => z (msgOf (out ω)))
        r hr (by positivity) (fun ω hω ω' hω' e => ?_) (hkey U hUW hA) ?_
      · simp only [Prod.mk.injEq] at e
        exact hinj (hU hω) (hU hω') (hout _ _ (hA ω hω ω' hω') (hmsg _ _ e.1 e.2))
      · intro k
        obtain ⟨ctr, hctr⟩ := hnear U hUW hA k
        exact ⟨ctr, fun ω hω hk i => hctr ω hω hk i⟩
    · -- distinct pairs of matrix and row bin: Lemma 9.4 with `R = V`
      obtain ⟨b, hinv, hyb, hJac, hcont⟩ := hpack U fun ω hω => hS ω (hU hω)
      refine row_packing U L y (1 : Matrix (Fin d) (Fin d) ℝ) (by simp) b hρb ha₀ ha₀' hC hC₀
        (by positivity) (fun i hi j hj hij e => hij (hinjU hi hj e)) hinv hyb
        (fun i _ => ⟨y i - b, ?_⟩) (fun i hi => by rw [mul_one]; exact hJac i hi)
        (fun i hi j hj w h1 h2 => ?_)
      · simp only [Matrix.one_mulVec, add_sub_cancel, sub_self, Matrix.mulVec_zero,
          dotProduct_zero]
        positivity
      · rw [Matrix.one_mulVec] at h1 h2
        exact hcont i hi j hj w h1 h2
  have h1 := encard_image_le W' out hcount
  rw [hset]
  refine h1.trans (ENNReal.ofReal_le_ofReal ?_)
  -- the arithmetic
  have he4 : 1 ≤ Real.exp (4 * l) := Real.one_le_exp (by positivity)
  have hX : Xb ≤ Ckl * (2 * Rg + 2) ^ n * ((1 + l) * Real.exp (4 * n * l)) := by
    rw [hXb]
    have : 2 * (Rg * Real.exp (4 * l)) + 2 ≤ (2 * Rg + 2) * Real.exp (4 * l) := by nlinarith
    calc Ckl * (1 + l) * (2 * (Rg * Real.exp (4 * l)) + 2) ^ n
        ≤ Ckl * (1 + l) * ((2 * Rg + 2) * Real.exp (4 * l)) ^ n := by gcongr
      _ = Ckl * (2 * Rg + 2) ^ n * ((1 + l) * Real.exp (4 * n * l)) := by
          rw [mul_pow, ← Real.exp_natCast_mul]; ring_nf
  have hY : Yb = 2 ^ d * (2 * (C₀ + C * a₀) / a₀) ^ d * Cj ^ d * Real.exp (2 * d * l) := by
    rw [hYb, mul_pow, ← Real.exp_natCast_mul]; ring_nf
  have hq' : 1 + (l : ℝ) ≤ (1 + l) ^ q := by
    calc 1 + (l : ℝ) = (1 + l) ^ 1 := (pow_one _).symm
      _ ≤ (1 + l) ^ q := pow_le_pow_right₀ (by linarith) hq
  have hexp : Real.exp (4 * n * l) * Real.exp (2 * d * l) ≤ Real.exp (B * l) := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.2 (by nlinarith)
  have hY0 : 0 ≤ Yb := by rw [hYb]; positivity
  calc Xb * Yb ≤ Ckl * (2 * Rg + 2) ^ n * ((1 + l) * Real.exp (4 * n * l)) * Yb :=
        mul_le_mul_of_nonneg_right hX hY0
    _ = Ckl * (2 * Rg + 2) ^ n * (2 ^ d * (2 * (C₀ + C * a₀) / a₀) ^ d * Cj ^ d) *
          (1 + l) * (Real.exp (4 * n * l) * Real.exp (2 * d * l)) := by rw [hY]; ring
    _ ≤ Ckl * (2 * Rg + 2) ^ n * (2 ^ d * (2 * (C₀ + C * a₀) / a₀) ^ d * Cj ^ d) *
          (1 + l) ^ q * Real.exp (B * l) := by
        have h0 : 0 ≤ Ckl * (2 * Rg + 2) ^ n * (2 ^ d * (2 * (C₀ + C * a₀) / a₀) ^ d * Cj ^ d) := by
          have : 0 ≤ (2 * (C₀ + C * a₀) / a₀) := by positivity
          positivity
        gcongr

end DiscreteLoss

end RationalBilliards
