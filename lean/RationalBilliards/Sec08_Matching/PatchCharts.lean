/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec09_Counting.LossMixedRelative
import RationalBilliards.Sec08_Matching.DepthsPlanesRows

/-!
# The per-patch chart layer: one experiment per patch, combined by submeasures

"Use one fixed patch at a time … Given the label at a hit, `z` is uniform on `I`" (tex 2937–2945)
and "form the hit processes and the integers (8.4) separately in a finite family of cube patches"
(tex 3682–3687). Finitely many patch experiments with disjoint retained hits add up to one
experiment (`PatchCore`, `PatchCore.visit_loss_le`), and Lemma 8.2 holds on the hits of one patch
(`PatchFirstRow.exists_eTV`).
-/

open MeasureTheory Set Filter ProbabilityTheory
open scoped ENNReal

namespace RationalBilliards
namespace PatchCharts

open DiscreteLoss

section Core

variable {X : Type*} [MeasurableSpace X]

/-- the pointwise form of the combination: if `s ≥ ∑ᵢ uᵢ qᵢ` with `∑ᵢ uᵢ ≤ 1`, then
`1 - s ≤ (1 - ∑ᵢ uᵢ) + ∑ᵢ uᵢ (1 - qᵢ)` -/
theorem ofReal_one_sub_le_patches {K : ℕ} (u q : Fin K → ℝ) (s : ℝ) (hu0 : ∀ i, 0 ≤ u i)
    (hsel : ∑ i, u i ≤ 1) (hq1 : ∀ i, q i ≤ 1) (hs : ∑ i, u i * q i ≤ s) :
    ENNReal.ofReal (1 - s) ≤
      ENNReal.ofReal (1 - ∑ i, u i) + ∑ i, ENNReal.ofReal (u i * (1 - q i)) := by
  have hnn : ∀ i, 0 ≤ u i * (1 - q i) := fun i => mul_nonneg (hu0 i) (by linarith [hq1 i])
  rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => hnn i,
    ← ENNReal.ofReal_add (by linarith) (Finset.sum_nonneg fun i _ => hnn i)]
  refine ENNReal.ofReal_le_ofReal ?_
  have e : ∑ i, u i * (1 - q i) = ∑ i, u i - ∑ i, u i * q i := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [e]
  linarith

/-- **The combination of finitely many patch experiments (core).**  The averaged loss of the
sources `ρ` on the terminal event `E`, with success indicators `s N j`, when the visits are taken
in `K` patches, each with its own experiment.

* `u i` (D): the density of the retained source within the hit event of the patch `i` ("Use one
  box at each retained visit"; "Any further choice of patch among hits is a restriction"):
  `hsel`, the selection among overlaps, `∑ᵢ uᵢ ≤ 1`;
* `q i` (D): the probability of the success set of the patch `i`, "computed with the prescribed
  kernel for that candidate's message"; `hs_ge` (D): `s ≥ ∑ᵢ uᵢ qᵢ` (Definition 9.1(b,c): "a
  visit at index `j` is a hit in a selected patch", the message contains "the chart and frame
  patches, including the choice among overlaps");
* `hvisit`: the failure mass of the experiment of the patch `i` at a late visit is at most
  `x i N j + c i`; `hx`: its averaged part `x` is eventually at most `ex i` per visit plus an
  arbitrarily small averaged error;
* `hsrc`: the averaged source loss, the mass not retained in any patch;
* `hbud` (order of choices): "The number of patches is fixed before the fine scales are chosen,
  so arbitrarily small subsequent errors may be summed over this family" — the shares of all
  patches together are below the budget. -/
structure PatchCore (ρ : Measure X) (E : Set X) (s : ℕ → ℕ → X → ℝ) (bud : ℝ) where
  /-- (D) the number of patches, fixed before `N` -/
  K : ℕ
  /-- (D) the retained densities of the patches -/
  u : Fin K → ℕ → ℕ → X → ℝ
  hu : ∀ i N j, Measurable (u i N j)
  hu0 : ∀ i N j ω, 0 ≤ u i N j ω
  /-- (D) the selection among overlaps -/
  hsel : ∀ N j ω, ∑ i, u i N j ω ≤ 1
  /-- (D) the success probabilities of the patches -/
  q : Fin K → ℕ → ℕ → X → ℝ
  hq : ∀ i N j, Measurable (q i N j)
  hq1 : ∀ i N j ω, q i N j ω ≤ 1
  /-- (D) `s ≥ ∑ᵢ uᵢ qᵢ` on the terminal event -/
  hs_ge : ∀ N j, ∀ ω ∈ E, ∑ i, u i N j ω * q i N j ω ≤ s N j ω
  /-- (D) the first late visit and the first cutoff of the estimates -/
  j₀ : ℕ
  N₀ : ℕ
  /-- The failure mass of the experiment of one patch at a late visit -/
  x : Fin K → ℕ → ℕ → ℝ≥0∞
  c : Fin K → ℝ≥0∞
  hvisit : ∀ i N j, N₀ ≤ N → j₀ ≤ j →
    ∫⁻ ω in E, ENNReal.ofReal (u i N j ω * (1 - q i N j ω)) ∂ρ ≤ x i N j + c i
  /-- The averaged part of the failure mass -/
  ex : Fin K → ℝ≥0∞
  hx : ∀ i, ∀ ε > (0 : ℝ), ∀ᶠ N : ℕ in atTop,
    ∑ j ∈ (Finset.Icc 1 N).filter (fun j => j₀ ≤ j), x i N j ≤ N * ex i + ENNReal.ofReal (ε * N)
  /-- The source loss: the mass retained in no patch -/
  εsrc : ℝ≥0∞
  hsrc : ∀ᶠ N : ℕ in atTop, ∑ j ∈ (Finset.Icc 1 N).filter (fun j => j₀ ≤ j),
    ∫⁻ ω in E, ENNReal.ofReal (1 - ∑ i, u i N j ω) ∂ρ ≤ N * εsrc
  /-- the order of choices: the shares of all patches are below the budget -/
  hbud : εsrc + ∑ i, (ex i + c i) < ENNReal.ofReal bud

namespace PatchCore

variable {ρ : Measure X} {E : Set X} {s : ℕ → ℕ → X → ℝ} {bud : ℝ} (D : PatchCore ρ E s bud)

/-- the share of the budget used by the fixed choices of all patches -/
noncomputable def share : ℝ≥0∞ := D.εsrc + ∑ i, (D.ex i + D.c i)

/-- **the loss at one late visit**:
`∫_E (1 - s_j) ≤ ∫_E (1 - ∑ᵢ uᵢ) + ∑ᵢ (xᵢ + cᵢ)` -/
theorem visit_loss_le (hE : MeasurableSet E) {N j : ℕ} (hN : D.N₀ ≤ N) (hj : D.j₀ ≤ j) :
    ∫⁻ ω in E, ENNReal.ofReal (1 - s N j ω) ∂ρ ≤
      ∫⁻ ω in E, ENNReal.ofReal (1 - ∑ i, D.u i N j ω) ∂ρ + ∑ i, (D.x i N j + D.c i) := by
  have hm1 : Measurable fun ω => ENNReal.ofReal (1 - ∑ i, D.u i N j ω) :=
    ENNReal.measurable_ofReal.comp (measurable_const.sub
      (Finset.measurable_sum (s := Finset.univ) (f := fun i ω => D.u i N j ω)
        fun i _ => D.hu i N j))
  have hm2 : ∀ i ∈ (Finset.univ : Finset (Fin D.K)),
      Measurable fun ω => ENNReal.ofReal (D.u i N j ω * (1 - D.q i N j ω)) := fun i _ =>
    ENNReal.measurable_ofReal.comp ((D.hu i N j).mul (measurable_const.sub (D.hq i N j)))
  calc ∫⁻ ω in E, ENNReal.ofReal (1 - s N j ω) ∂ρ
      ≤ ∫⁻ ω in E, (ENNReal.ofReal (1 - ∑ i, D.u i N j ω) +
          ∑ i, ENNReal.ofReal (D.u i N j ω * (1 - D.q i N j ω))) ∂ρ :=
        setLIntegral_mono' hE fun ω hω => ofReal_one_sub_le_patches _ _ _
          (fun i => D.hu0 i N j ω) (D.hsel N j ω) (fun i => D.hq1 i N j ω) (D.hs_ge N j ω hω)
    _ = ∫⁻ ω in E, ENNReal.ofReal (1 - ∑ i, D.u i N j ω) ∂ρ +
          ∑ i, ∫⁻ ω in E, ENNReal.ofReal (D.u i N j ω * (1 - D.q i N j ω)) ∂ρ := by
        rw [lintegral_add_left hm1, lintegral_finsetSum _ hm2]
    _ ≤ _ := by
        gcongr with i
        exact D.hvisit i N j hN hj

/-- **the summed loss**: for every `δ > 0`, for all large `N`,
`∑_{j ≤ N} ∫_E (1 - s_j) ≤ j₀ + N · share + δ N` (early indices; the patch errors summed over the
fixed finite family) -/
theorem eventually_sum_loss_le (hρ1 : ρ univ ≤ 1) (hE : MeasurableSet E)
    (hs01 : ∀ N j ω, s N j ω ∈ Icc (0 : ℝ) 1) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ N : ℕ in atTop, ∑ j ∈ Finset.Icc 1 N, ∫⁻ ω in E, ENNReal.ofReal (1 - s N j ω) ∂ρ ≤
      D.j₀ + N * D.share + ENNReal.ofReal (δ * N) := by
  set ε' : ℝ := δ / (D.K + 1) with hε'
  have hε'0 : 0 < ε' := by positivity
  have hxall : ∀ᶠ N : ℕ in atTop, ∀ i, ∑ j ∈ (Finset.Icc 1 N).filter (fun j => D.j₀ ≤ j),
      D.x i N j ≤ N * D.ex i + ENNReal.ofReal (ε' * N) :=
    Filter.eventually_all.2 fun i => D.hx i ε' hε'0
  filter_upwards [hxall, D.hsrc, eventually_ge_atTop D.N₀] with N hX hS hN
  classical
  set late := (Finset.Icc 1 N).filter (fun j => D.j₀ ≤ j) with hlate_def
  set loss : ℕ → ℝ≥0∞ := fun j => ∫⁻ ω in E, ENNReal.ofReal (1 - s N j ω) ∂ρ with hloss
  have hle1 : ∀ j, loss j ≤ 1 := by
    intro j
    calc loss j ≤ ∫⁻ _ω in E, 1 ∂ρ := lintegral_mono fun ω => by
          rw [ENNReal.ofReal_le_one]; linarith [(hs01 N j ω).1]
      _ ≤ 1 := by rw [setLIntegral_const, one_mul]; exact (measure_mono (subset_univ E)).trans hρ1
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 N) (fun j => D.j₀ ≤ j)]
  have hearly : ∑ j ∈ (Finset.Icc 1 N).filter (fun j => ¬ D.j₀ ≤ j), loss j ≤ D.j₀ := by
    have hsub : (Finset.Icc 1 N).filter (fun j => ¬ D.j₀ ≤ j) ⊆ Finset.range D.j₀ := by
      intro j hj
      rw [Finset.mem_range]
      exact not_le.1 (Finset.mem_filter.1 hj).2
    calc ∑ j ∈ (Finset.Icc 1 N).filter (fun j => ¬ D.j₀ ≤ j), loss j
        ≤ ∑ _j ∈ (Finset.Icc 1 N).filter (fun j => ¬ D.j₀ ≤ j), (1 : ℝ≥0∞) :=
          Finset.sum_le_sum fun j _ => hle1 j
      _ = ((Finset.Icc 1 N).filter (fun j => ¬ D.j₀ ≤ j)).card := by simp
      _ ≤ D.j₀ := by
          exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_range D.j₀).le
  have hcard : (late.card : ℝ≥0∞) ≤ N := by
    have := Finset.card_le_card (Finset.filter_subset (fun j => D.j₀ ≤ j) (Finset.Icc 1 N))
    rw [Nat.card_Icc] at this
    exact_mod_cast this.trans (by omega)
  have hKe : (D.K : ℝ≥0∞) * ENNReal.ofReal (ε' * N) ≤ ENNReal.ofReal (δ * N) := by
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hK1 : (0 : ℝ) < D.K + 1 := by positivity
    have e : (D.K : ℝ) * (ε' * N) = ((D.K : ℝ) / (D.K + 1)) * (δ * N) := by
      rw [hε']; field_simp
    rw [e]
    have h1 : (D.K : ℝ) / (D.K + 1) ≤ 1 := by rw [div_le_one hK1]; linarith
    have h2 : 0 ≤ δ * N := by positivity
    nlinarith
  have hlate : ∑ j ∈ late, loss j ≤ N * D.share + ENNReal.ofReal (δ * N) := by
    calc ∑ j ∈ late, loss j
        ≤ ∑ j ∈ late, (∫⁻ ω in E, ENNReal.ofReal (1 - ∑ i, D.u i N j ω) ∂ρ +
            ∑ i, (D.x i N j + D.c i)) :=
          Finset.sum_le_sum fun j hj => D.visit_loss_le hE hN (Finset.mem_filter.1 hj).2
      _ = ∑ j ∈ late, ∫⁻ ω in E, ENNReal.ofReal (1 - ∑ i, D.u i N j ω) ∂ρ +
            (∑ i, ∑ j ∈ late, D.x i N j + ∑ i, (late.card : ℝ≥0∞) * D.c i) := by
          rw [Finset.sum_add_distrib, Finset.sum_comm, ← Finset.sum_add_distrib]
          congr 1
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
      _ ≤ N * D.εsrc + (∑ i, (N * D.ex i + ENNReal.ofReal (ε' * N)) + ∑ i, (N : ℝ≥0∞) * D.c i) := by
          exact add_le_add hS (add_le_add (Finset.sum_le_sum fun i _ => hX i)
            (Finset.sum_le_sum fun i _ => by gcongr))
      _ = N * D.share + (D.K : ℝ≥0∞) * ENNReal.ofReal (ε' * N) := by
          unfold share
          simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul, mul_add, Finset.mul_sum]
          ring
      _ ≤ N * D.share + ENNReal.ofReal (δ * N) := by gcongr
  calc ∑ j ∈ late, loss j + ∑ j ∈ (Finset.Icc 1 N).filter (fun j => ¬ D.j₀ ≤ j), loss j
      ≤ (N * D.share + ENNReal.ofReal (δ * N)) + D.j₀ := add_le_add hlate hearly
    _ = D.j₀ + N * D.share + ENNReal.ofReal (δ * N) := by ring

include D in
/-- **The averaged loss is below the budget for all large `N`** (Convention 8.1: "make the upper
limit as `N → ∞` of the mean discarded mass at most that budget"), for the visits taken patch by
patch. -/
theorem eventually_meanLossN_lt [IsFiniteMeasure ρ] (hρ1 : ρ univ ≤ 1) (hE : MeasurableSet E)
    (hs : ∀ N j, Measurable (s N j)) (hs01 : ∀ N j ω, s N j ω ∈ Icc (0 : ℝ) 1) :
    ∀ᶠ N : ℕ in atTop, DiscreteAssembly.meanLossN ρ E s N < bud := by
  have hA : D.share < ENNReal.ofReal bud := D.hbud
  have hAtop : D.share ≠ ∞ := ne_top_of_lt hA
  have hlt : D.share.toReal < bud := ENNReal.toReal_lt_of_lt_ofReal hA
  set δ : ℝ := (bud - D.share.toReal) / 2 with hδ
  have hδ0 : 0 < δ := by rw [hδ]; linarith
  have hA' : D.share + ENNReal.ofReal δ < ENNReal.ofReal bud := by
    rw [← ENNReal.ofReal_toReal hAtop, ← ENNReal.ofReal_add ENNReal.toReal_nonneg hδ0.le]
    refine (ENNReal.ofReal_lt_ofReal_iff (by linarith [ENNReal.toReal_nonneg (a := D.share)])).2 ?_
    rw [hδ]; linarith
  refine MixedRelLoss.eventually_meanLossN_lt_of_sum ρ s hs hs01 hA' D.j₀ ?_
  filter_upwards [D.eventually_sum_loss_le hρ1 hE hs01 hδ0] with N hN
  refine hN.trans (le_of_eq ?_)
  rw [mul_add, ENNReal.ofReal_mul hδ0.le, ENNReal.ofReal_natCast, mul_comm (ENNReal.ofReal δ),
    add_assoc]

include D in
/-- the field `hbudget` of the experiments: arbitrarily large `N` with mean loss below the budget,
from the patch experiments -/
theorem frequently_meanLossN_lt [IsFiniteMeasure ρ] (hρ1 : ρ univ ≤ 1) (hE : MeasurableSet E)
    (hs : ∀ N j, Measurable (s N j)) (hs01 : ∀ N j ω, s N j ω ∈ Icc (0 : ℝ) 1) :
    ∃ᶠ N : ℕ in atTop, DiscreteAssembly.meanLossN ρ E s N < bud :=
  (D.eventually_meanLossN_lt hρ1 hE hs hs01).frequently

end PatchCore

/-- **The failure mass of one patch experiment** (proof of Lemma 9.7: "On `E` let `s_j` be the
pre-draw retention probability times `q_j^suc`"): `∫_E u (1 - q^suc)` is at most the experiment
mass of the partner-restriction failures plus that of the forecast failures, when a retained source
whose partner is unsuccessful fails one of them (`hfail`, D + G: "Its success set in partner-label
space consists of the partners for which the correction of Section 8.3 and all joint tests
succeed"). The pointwise step of the bound of the loss, for one patch. -/
theorem fail_lintegral_le {Pt 𝒱 : Type*} [MeasurableSpace Pt] [MeasurableSpace 𝒱]
    (ρ : Measure X) [SFinite ρ] (E : Set X) {u : X → ℝ} (hu : Measurable u)
    (hu01 : ∀ ω, u ω ∈ Icc (0 : ℝ) 1) (v : X → 𝒱) (hv : Measurable v) (κ : Kernel 𝒱 Pt)
    [IsMarkovKernel κ] {Suc Fp Ff : Set (X × Pt)} (hSuc : MeasurableSet Suc)
    (hFp : MeasurableSet Fp) (hFf : MeasurableSet Ff)
    (hfail : ∀ ω a, 0 < u ω → (ω, a) ∉ Suc → (ω, a) ∈ Fp ∪ Ff) :
    ∫⁻ ω in E, ENNReal.ofReal (u ω * (1 - (κ (v ω) (Prod.mk ω ⁻¹' Suc)).toReal)) ∂ρ ≤
      experiment ρ u v hv κ Fp + experiment ρ u v hv κ Ff := by
  have hpt : ∀ ω, ENNReal.ofReal (u ω * (1 - (κ (v ω) (Prod.mk ω ⁻¹' Suc)).toReal)) ≤
      ENNReal.ofReal (u ω) * κ (v ω) (Prod.mk ω ⁻¹' Fp) +
      ENNReal.ofReal (u ω) * κ (v ω) (Prod.mk ω ⁻¹' Ff) := by
    intro ω
    obtain ⟨hu0, -⟩ := hu01 ω
    set q := κ (v ω) (Prod.mk ω ⁻¹' Suc) with hq
    have hqm : MeasurableSet (Prod.mk ω ⁻¹' Suc) := measurable_prodMk_left hSuc
    have hq1 : q ≤ 1 := prob_le_one
    have hq0 : 0 ≤ q.toReal := ENNReal.toReal_nonneg
    have h2 : ENNReal.ofReal (1 - q.toReal) = κ (v ω) (Prod.mk ω ⁻¹' Suc)ᶜ := by
      rw [prob_compl_eq_one_sub hqm, ENNReal.ofReal_sub _ hq0, ENNReal.ofReal_one,
        ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top hq1)]
    rw [ENNReal.ofReal_mul hu0, h2]
    rcases (lt_or_eq_of_le hu0) with hpos | hzero
    · rw [← mul_add]
      gcongr
      calc κ (v ω) (Prod.mk ω ⁻¹' Suc)ᶜ ≤ κ (v ω) (Prod.mk ω ⁻¹' Fp ∪ Prod.mk ω ⁻¹' Ff) :=
            measure_mono fun a ha => hfail ω a hpos ha
        _ ≤ _ := measure_union_le _ _
    · rw [← hzero, ENNReal.ofReal_zero, zero_mul]
      exact zero_le
  have hmFf : Measurable fun ω => κ (v ω) (Prod.mk ω ⁻¹' Ff) :=
    Kernel.measurable_kernel_prodMk_left (κ := κ.comap v hv) hFf
  have hmu : Measurable fun ω => ENNReal.ofReal (u ω) := ENNReal.measurable_ofReal.comp hu
  calc ∫⁻ ω in E, ENNReal.ofReal (u ω * (1 - (κ (v ω) (Prod.mk ω ⁻¹' Suc)).toReal)) ∂ρ
      ≤ ∫⁻ ω, ENNReal.ofReal (u ω * (1 - (κ (v ω) (Prod.mk ω ⁻¹' Suc)).toReal)) ∂ρ :=
        setLIntegral_le_lintegral _ _
    _ ≤ ∫⁻ ω, (ENNReal.ofReal (u ω) * κ (v ω) (Prod.mk ω ⁻¹' Fp) +
          ENNReal.ofReal (u ω) * κ (v ω) (Prod.mk ω ⁻¹' Ff)) ∂ρ := lintegral_mono hpt
    _ = experiment ρ u v hv κ Fp + experiment ρ u v hv κ Ff := by
        rw [lintegral_add_right _ (by exact hmu.mul hmFf :
          Measurable fun ω => ENNReal.ofReal (u ω) * κ (v ω) (Prod.mk ω ⁻¹' Ff)),
          experiment_apply ρ hu v hv κ hFp,
          experiment_apply ρ hu v hv κ hFf]

end Core

/-! ## 2. One experiment per patch (Section 8): `PatchVisit` -/

section Discrete

variable {X : Type*} [MeasurableSpace X]

open ProbabilityTheory in
/-- **The matching experiment (8.1) of one patch, and its losses**, at every cutoff `N` and visit
`j`, for the sources `X` with the original terminal measure `ρ`. The hit events `H` are the hits of
**this** patch ("Use one fixed patch at a time … A hit `H_j` requires that the earlier label
belongs to the patch and `z ∈ I`", tex 2937–2945), the partner kernel uses "the associated outer
label measure in each one" (tex 3684), and the first-row estimate `htv`, `hclass` (Lemma 8.2) is
that of the hits of this patch, with the original measure `ρ` ("Start with the original terminal
probability measure `ρ`", tex 2989). Not here: the terminal event, the success indicators, the
source loss and the budget, which concern all patches together. `j₀`, `N₀` (D): the first late
visit and the first cutoff, common to the finitely many patches. -/
structure PatchVisit (ρ : Measure X) (j₀ N₀ : ℕ) where
  /-- (D) partner labels -/
  Pt : Type
  [mPt : MeasurableSpace Pt]
  /-- (D) the data revealed at a visit before the cell -/
  𝒱 : Type
  [m𝒱 : MeasurableSpace 𝒱]
  /-- (D) earlier points read in this patch -/
  Y : Type
  [mY : MeasurableSpace Y]
  /-- (D) the hit events of this patch -/
  H : ℕ → ℕ → Set X
  hH : ∀ N j, MeasurableSet (H N j)
  /-- (D) "the density of the retained source within the hit event `H_j`" -/
  u : ℕ → ℕ → X → ℝ
  hu : ∀ N j, Measurable (u N j)
  hu01 : ∀ N j ω, u N j ω ∈ Icc (0 : ℝ) 1
  huH : ∀ N j ω, u N j ω ≤ (H N j).indicator 1 ω
  /-- (D) the data at a visit and the partner kernel of this patch -/
  v : ℕ → ℕ → X → 𝒱
  hv : ∀ N j, Measurable (v N j)
  κ : ℕ → ℕ → Kernel 𝒱 Pt
  [κmk : ∀ N j, IsMarkovKernel (κ N j)]
  /-- (D) the success sets (Definition 9.1(d)) -/
  Suc : ℕ → ℕ → Set (X × Pt)
  hSuc : ∀ N j, MeasurableSet (Suc N j)
  /-- (D) the failures of the partner restrictions and of the forecast tests -/
  Fpart : ℕ → ℕ → Set (X × Pt)
  Ffore : ℕ → ℕ → Set (X × Pt)
  hFpart : ∀ N j, MeasurableSet (Fpart N j)
  hFfore : ∀ N j, MeasurableSet (Ffore N j)
  /-- (D + G) at late visits a retained source whose partner fails fails a partner restriction or
  a forecast test -/
  hfail : ∀ N j, j₀ ≤ j → ∀ ω a, 0 < u N j ω → (ω, a) ∉ Suc N j →
    (ω, a) ∈ Fpart N j ∪ Ffore N j
  /-- (D) the earlier point of the source and of the corrected partner, and the earlier points
  outside the retained compact set of this patch ("The compact sets … can be chosen separately
  for each of these finitely many patches", tex 4063–4064) -/
  τ : ℕ → X → Y
  hτ : ∀ j, Measurable (τ j)
  Φ : ℕ → ℕ → X × Pt → Y
  hΦ : ∀ N j, Measurable (Φ N j)
  Bad : Set Y
  hBad : MeasurableSet Bad
  hFpart_sub : ∀ N j, Fpart N j ⊆ Φ N j ⁻¹' Bad
  /-- **Lemma 8.5** for this patch -/
  Cdom : ℝ≥0∞
  hdom : ∀ N j, j₀ ≤ j →
    (experiment ρ (u N j) (v N j) (hv N j) (κ N j)).map (Φ N j) ≤ Cdom • ρ.map (τ j)
  /-- (D) the cells of the first-row grid of this patch -/
  𝒞 : ℕ → Type
  [f𝒞 : ∀ N, Fintype (𝒞 N)]
  [n𝒞 : ∀ N, Nonempty (𝒞 N)]
  [m𝒞 : ∀ N, MeasurableSpace (𝒞 N)]
  [s𝒞 : ∀ N, MeasurableSingletonClass (𝒞 N)]
  cell : (N : ℕ) → ℕ → X → 𝒞 N
  hcell : ∀ N j, Measurable (cell N j)
  /-- **Lemma 8.2** on the hits of this patch -/
  eTV : ℕ → ℕ → ℝ≥0∞
  htv : ∀ N j, TVLe ((ρ.restrict (H N j)).map fun ω => (cell N j ω, v N j ω))
    ((unifFin (𝒞 N)).prod ((ρ.restrict (H N j)).map (v N j))) (eTV N j)
  /-- (Lemma 8.7) the relation of the occupied failing cells -/
  Rel : (N : ℕ) → ℕ → Set (𝒞 N × (𝒱 × Pt))
  hRel : ∀ N j, MeasurableSet (Rel N j)
  hFR : ∀ N j, ((ρ.restrict (H N j)) ⊗ₘ (κ N j).comap (v N j) (hv N j))
    (Ffore N j \ (fun q => (cell N j q.1, (v N j q.1, q.2))) ⁻¹' Rel N j) = 0
  /-- (D) the alternatives of Lemma 8.8 -/
  M₀ : ℕ
  Alt : (N : ℕ) → ℕ → Fin (M₀ + 1) → 𝒱 × Pt → Finset (𝒞 N)
  hcover : ∀ N j w c, (c, w) ∈ Rel N j → ∃ i, c ∈ Alt N j i w
  /-- (Lemma 8.8) the proportion of cells charged to one alternative -/
  sF : ℝ≥0∞
  hstrip : ∀ N j, N₀ ≤ N → j₀ ≤ j → ∀ i w,
    ((Alt N j i w).card : ℝ≥0∞) / (Fintype.card (𝒞 N) : ℝ≥0∞) ≤ sF
  /-- (D) the residue classes and (G) the size of the record and the history comparison of this
  patch ("form the hit processes and the integers (8.4) separately in a finite family of cube
  patches", tex 3683) -/
  Bst : ℝ
  hBst : 0 < Bst
  nrec : ℕ → ℕ
  Crec : ℝ
  hCrec : 1 ≤ Crec
  hrec1 : ∀ N, 1 ≤ nrec N
  hrec : ∀ N, (nrec N : ℝ) ≤ Crec * (N + 2)
  εh : ℕ → ℕ → ℝ≥0∞
  Chist : ℝ
  hChist : 0 ≤ Chist
  hεh : ∀ N j, 1 ≤ N → εh N j ≤ ENNReal.ofReal (Chist / N ^ 2)
  /-- **Lemma 8.2** for each residue class, on the hits of this patch -/
  hclass : ∀ N, 1 ≤ N → ∀ c < nb Bst N, ∑ j ∈ cls (nb Bst N) N c, eTV N j ≤
    ENNReal.ofReal (Real.sqrt ((cls (nb Bst N) N c).card * (Real.log (nrec N) / 2))) +
      ∑ j ∈ cls (nb Bst N) N c, εh N j
  /-- The earlier points outside the retained compact set of this patch -/
  εcpt : ℝ≥0∞
  hcpt : ∀ᶠ N : ℕ in atTop, ∑ j ∈ Finset.Icc 1 N, ρ.map (τ j) Bad ≤ N * εcpt

attribute [instance] PatchVisit.mPt PatchVisit.m𝒱 PatchVisit.mY PatchVisit.κmk PatchVisit.f𝒞
  PatchVisit.n𝒞 PatchVisit.m𝒞 PatchVisit.s𝒞

namespace PatchVisit

variable {ρ : Measure X} {j₀ N₀ : ℕ} (P : PatchVisit ρ j₀ N₀)

/-- the probability of the success set, computed with the prescribed kernel -/
noncomputable def q (N j : ℕ) (ω : X) : ℝ := (P.κ N j (P.v N j ω) (Prod.mk ω ⁻¹' P.Suc N j)).toReal

/-- **the failure mass of the patch at one late visit**:
`∫_E u (1 - q^suc) ≤ C_dom ρ_j(Bad) + (M₀ + 1) s_F + e_j` (`fail_lintegral_le`, Lemma 8.5 through
`hdom`, and `forecast_mass_le` with the first-row estimate of this patch) -/
theorem visit_le [IsFiniteMeasure ρ] (hρ1 : ρ univ ≤ 1) (E : Set X) {N j : ℕ} (hN : N₀ ≤ N)
    (hj : j₀ ≤ j) :
    ∫⁻ ω in E, ENNReal.ofReal (P.u N j ω * (1 - P.q N j ω)) ∂ρ ≤
      P.Cdom * ρ.map (P.τ j) P.Bad + ((P.M₀ + 1) * P.sF + P.eTV N j) := by
  refine (fail_lintegral_le ρ E (P.hu N j) (P.hu01 N j) (P.v N j) (P.hv N j) (P.κ N j)
    (P.hSuc N j) (P.hFpart N j) (P.hFfore N j) (P.hfail N j hj)).trans ?_
  gcongr
  · calc experiment ρ (P.u N j) (P.v N j) (P.hv N j) (P.κ N j) (P.Fpart N j)
        ≤ experiment ρ (P.u N j) (P.v N j) (P.hv N j) (P.κ N j) (P.Φ N j ⁻¹' P.Bad) :=
          measure_mono (P.hFpart_sub N j)
      _ = (experiment ρ (P.u N j) (P.v N j) (P.hv N j) (P.κ N j)).map (P.Φ N j) P.Bad :=
          (Measure.map_apply (P.hΦ N j) P.hBad).symm
      _ ≤ (P.Cdom • ρ.map (P.τ j)) P.Bad := Measure.le_iff'.1 (P.hdom N j hj) _
      _ = P.Cdom * ρ.map (P.τ j) P.Bad := by rw [smul_apply, smul_eq_mul]
  · exact forecast_mass_le ρ hρ1 (P.hH N j) (P.hu N j) (P.hu01 N j) (P.huH N j) (P.v N j)
      (P.hv N j) (P.κ N j) (P.cell N j) (P.hcell N j) (P.htv N j) (P.hFfore N j)
      (P.hRel N j) (P.hFR N j) P.M₀ (P.Alt N j) (P.hcover N j) (P.hstrip N j hN hj)

/-- **the averaged part of the failure mass of the patch**: for every `ε > 0`, eventually
`∑_{late j ≤ N} (C_dom ρ_j(Bad) + e_j) ≤ N C_dom ε_cpt + ε N` (`hcpt` and the averaged first-row
error `tv_mean_small` of this patch) -/
theorem eventually_sum_le {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∑ j ∈ (Finset.Icc 1 N).filter (fun j => j₀ ≤ j),
      (P.Cdom * ρ.map (P.τ j) P.Bad + P.eTV N j) ≤
        N * (P.Cdom * P.εcpt) + ENNReal.ofReal (ε * N) := by
  have htv := tv_mean_small P.hBst P.hCrec P.hChist P.nrec P.hrec1 P.hrec P.eTV P.εh P.hεh
    P.hclass ε hε
  filter_upwards [htv, P.hcpt] with N h1 h3
  rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  have e : (N : ℝ≥0∞) * (P.Cdom * P.εcpt) = P.Cdom * (N * P.εcpt) := by ring
  rw [e]
  gcongr
  · exact (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)).trans h3
  · exact (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)).trans h1

end PatchVisit

end Discrete

end PatchCharts

namespace PatchCharts

open DiscreteAssembly MixedAssembly

/-! ## 5. Selection among overlaps -/

section Selection

variable {X : Type*}

/-- **Selection among overlapping patches** ("Use one box at each retained visit"; "Any further
choice of patch among hits is a restriction", tex 3682–3685): the retained density of the patch
`i` is the indicator of the retained points `G` that are hits `A i` of the patch `i` and of no
patch `i' < i`. -/
noncomputable def selInd {K : ℕ} (A : Fin K → Set X) (G : Set X) (i : Fin K) : X → ℝ :=
  (G ∩ A i ∩ ⋂ i' : Fin K, ⋂ (_ : i' < i), (A i')ᶜ).indicator 1

lemma measurable_selInd [MeasurableSpace X] {K : ℕ} {A : Fin K → Set X} {G : Set X}
    (hA : ∀ i, MeasurableSet (A i)) (hG : MeasurableSet G) (i : Fin K) :
    Measurable (selInd A G i) :=
  measurable_const.indicator ((hG.inter (hA i)).inter
    (MeasurableSet.iInter fun i' => MeasurableSet.iInter fun _ => (hA i').compl))

lemma selInd_mem_Icc {K : ℕ} (A : Fin K → Set X) (G : Set X) (i : Fin K) (ω : X) :
    selInd A G i ω ∈ Icc (0 : ℝ) 1 := by
  unfold selInd
  by_cases h : ω ∈ G ∩ A i ∩ ⋂ i' : Fin K, ⋂ (_ : i' < i), (A i')ᶜ
  · rw [indicator_of_mem h]; simp
  · rw [indicator_of_notMem h]; simp

/-- the selected density lives on the hits of its patch (the field `huH`) -/
lemma selInd_le_indicator {K : ℕ} (A : Fin K → Set X) (G : Set X) (i : Fin K) (ω : X) :
    selInd A G i ω ≤ (A i).indicator 1 ω := by
  unfold selInd
  by_cases h : ω ∈ G ∩ A i ∩ ⋂ i' : Fin K, ⋂ (_ : i' < i), (A i')ᶜ
  · rw [indicator_of_mem h, indicator_of_mem h.1.2]
  · rw [indicator_of_notMem h]
    exact indicator_nonneg (fun _ _ => zero_le_one) ω

/-- **The selected densities sum to the indicator of the retained hits**: at most one patch is
selected, and one is selected at every retained point hit by some patch. -/
theorem sum_selInd {K : ℕ} (A : Fin K → Set X) (G : Set X) (ω : X) :
    ∑ i, selInd A G i ω = (G ∩ ⋃ i, A i).indicator 1 ω := by
  classical
  by_cases h : ω ∈ G ∩ ⋃ i, A i
  · rw [indicator_of_mem h]
    obtain ⟨hG, hA⟩ := h
    have hne : (Finset.univ.filter fun i : Fin K => ω ∈ A i).Nonempty := by
      obtain ⟨i, hi⟩ := mem_iUnion.1 hA
      exact ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩⟩
    set i₀ := (Finset.univ.filter fun i : Fin K => ω ∈ A i).min' hne with hi₀
    have hi₀A : ω ∈ A i₀ := (Finset.mem_filter.1 (Finset.min'_mem _ hne)).2
    have hmin : ∀ i', i' < i₀ → ω ∉ A i' := fun i' hlt hA' =>
      absurd (Finset.min'_le _ i' (Finset.mem_filter.2 ⟨Finset.mem_univ _, hA'⟩))
        (not_le.2 hlt)
    rw [Finset.sum_eq_single i₀]
    · unfold selInd
      exact indicator_of_mem
        (⟨⟨hG, hi₀A⟩, mem_iInter.2 fun i' => mem_iInter.2 fun hlt => hmin i' hlt⟩ :
          ω ∈ G ∩ A i₀ ∩ ⋂ i' : Fin K, ⋂ (_ : i' < i₀), (A i')ᶜ) (1 : X → ℝ)
    · intro i _ hne'
      unfold selInd
      refine indicator_of_notMem ?_ _
      rintro ⟨⟨-, hiA⟩, hI⟩
      rcases lt_or_gt_of_ne hne' with hlt | hgt
      · exact hmin i hlt hiA
      · exact (mem_iInter.1 (mem_iInter.1 hI i₀) hgt) hi₀A
    · intro h'; exact absurd (Finset.mem_univ i₀) h'
  · rw [indicator_of_notMem h]
    refine Finset.sum_eq_zero fun i _ => ?_
    unfold selInd
    refine indicator_of_notMem ?_ _
    rintro ⟨⟨hG, hiA⟩, -⟩
    exact h ⟨hG, mem_iUnion.2 ⟨i, hiA⟩⟩

/-- the selection among overlaps is a restriction (the field `hsel`) -/
theorem sum_selInd_le_one {K : ℕ} (A : Fin K → Set X) (G : Set X) (ω : X) :
    ∑ i, selInd A G i ω ≤ 1 := by
  rw [sum_selInd]
  exact indicator_le_self' (fun _ _ => zero_le_one) ω

end Selection

/-! ## 6. The first-row estimate on the hits of one patch (Lemma 8.2 per patch) -/

section FirstRow

open StratumSkel StratumDisc DiscreteLoss

variable {X 𝒜 Xs : Type} [mX : MeasurableSpace X] [MeasurableSpace 𝒜] [MeasurableSpace Xs]
  [StandardBorelSpace Xs] [Nonempty Xs]

/-- the hit events of one patch -/
def patchHs (ι : ℕ → X → 𝒜 × Xs) (Hc : ℕ → Set (𝒜 × Xs)) (j : ℕ) : Set X := ι j ⁻¹' Hc j

/-- the data revealed at a visit of the patch: the matching integer (8.4), computed from the hits
of **this** patch ("form the hit processes and the integers (8.4) separately in a finite family
of cube patches", tex 3683), and the plaque label -/
noncomputable def patchV (W : ℕ → X → ℝ) (Bst : ℝ) (ι : ℕ → X → 𝒜 × Xs)
    (Hc : ℕ → Set (𝒜 × Xs)) (N j : ℕ) (ω : X) : ℤ × 𝒜 :=
  (mjOf W Bst (patchHs ι Hc) N j ω, (ι j ω).1)

/-- **The inputs of the first-row estimate on the hits of one patch** (Lemma 8.2: "Use one fixed
patch at a time", tex 2937). The fields are the hypotheses of Lemma 8.2 for the earlier point `ι j`
read **in this patch** and its hit region `Hc j`; the hits are not assumed almost sure (a point may
be hit by several patches, or by none). The uniformity `huni` is not a field: it is the hypothesis
of `exists_eTV`, and on the stratum it is proved patch by patch. -/
structure PatchFirstRow (ρ : Measure X) [IsFiniteMeasure ρ] (W : ℕ → X → ℝ) (Bst : ℝ)
    (ι : ℕ → X → 𝒜 × Xs) (Hc : ℕ → Set (𝒜 × Xs)) (d : ℕ) where
  /-- (D) measurability of the reading and of the hit region of the patch -/
  hι : ∀ j, Measurable (ι j)
  hHc : ∀ j, MeasurableSet (Hc j)
  /-- (G) "At a source `ω = (a,x)` the trajectory, hence its history, is determined by transport
  to time zero" (the inverse of the reading on the hits of the patch) -/
  θ : ℕ → 𝒜 × Xs → X
  hθm : ∀ j, Measurable (θ j)
  hθ : ∀ j, ∀ ω ∈ ι j ⁻¹' Hc j, θ j (ι j ω) = ω
  /-- (D) sources are the pairs `(a, x)` -/
  hιθ : ∀ j, ∀ q ∈ Hc j, ι j (θ j q) = q
  /-- (D) the depths are measurable -/
  hW : ∀ i, Measurable (W i)
  /-- (D) "Subdivide `I` into `N^p` equal cubes and call the cell at a hit `C_j`" -/
  cell : (N : ℕ) → ℕ → X → (Fin d → Fin (N + 1))
  hcell : ∀ N j, Measurable (cell N j)
  /-- (D, G) the record `𝖡 = ⌊W_J⌋` of a class of this patch and its finite range -/
  nrec : ℕ → ℕ
  hrec1 : ∀ N, 1 ≤ nrec N
  dec : (N : ℕ) → Fin (nrec N) → ℤ
  B : (N : ℕ) → ℕ → X → Fin (nrec N)
  hBm : ∀ N c, Measurable (B N c)
  hBW : ∀ N c ω, dec N (B N c ω) = ⌊W (firstHit (cls (nb Bst N) N c) (patchHs ι Hc) ω) ω⌋
  Crec : ℝ
  hCrec : 1 ≤ Crec
  hrec : ∀ N, (nrec N : ℝ) ≤ Crec * (N + 2)
  /-- (D) the residue classes, "from largest to smallest" -/
  jc : ℕ → ℕ → ℕ → ℕ
  hjc : ∀ N c, c < nb Bst N → Set.BijOn (jc N c)
    ((Finset.range (cls (nb Bst N) N c).card : Finset ℕ) : Set ℕ) (cls (nb Bst N) N c : Set ℕ)
  /-- (D) the histories of a class -/
  Fh : ℕ → ℕ → ℕ → MeasurableSpace X
  hFmono : ∀ N c, Monotone (Fh N c)
  hFle : ∀ N c k, Fh N c k ≤ mX
  hHF : ∀ N c k, k < (cls (nb Bst N) N c).card →
    MeasurableSet[Fh N c k] (patchHs ι Hc (jc N c k))
  hCF : ∀ N c k, k < (cls (nb Bst N) N c).card →
    Measurable[Fh N c (k + 1)] (cell N (jc N c k))
  /-- (D + G (8.5)) the difference (8.5) and the label are revealed **on the hits**: "on a hit the
exact current label and the transition matrix from the preceding hit … using dummy values on
misses" (tex 2989–2992); "The norms at both earlier ends use the local frames of this same patch"
(tex 2995–2996). -/
  hvF : ∀ N c k (b : Fin (nrec N)), k < (cls (nb Bst N) N c).card →
    ∀ s : Set (ℤ × 𝒜), MeasurableSet s → MeasurableSet[Fh N c k]
      (patchHs ι Hc (jc N c k) ∩ dataOf W Bst (patchHs ι Hc) ι N (jc N c k) (dec N b) ⁻¹' s)
  /-- (D) the cell at a hit is the cube of the hit coordinate -/
  cc : (N : ℕ) → ℕ → Xs → (Fin d → Fin (N + 1))
  hcc : ∀ N j, Measurable (cc N j)
  hcellcc : ∀ N j, ∀ ω ∈ patchHs ι Hc j, cell N j ω = cc N j (ι j ω).2
  /-- (D) the history records -/
  Rec : Type
  [mRec : MeasurableSpace Rec]
  recd : ℕ → ℕ → X → Rec
  hFrec : ∀ N c k, k < (cls (nb Bst N) N c).card →
    Fh N c k ≤ MeasurableSpace.comap (recd N (jc N c k)) inferInstance
  /-- (not G) `Pr(H_j, f_j ≠ f̃_j) ≪ N^{-2}`, uniform in `j`, on the hits of this patch: the first
step of the proof of Lemma 8.2 ("Comparison with the history alone", tex 3003–3041), a statement
about the stage measure that follows from the moment bounds, not a geometric fact of the stratum -/
  Chist : ℝ
  hChist : 0 ≤ Chist
  hdiff : ∀ N j, 1 ≤ N →
    resampleMeasure ρ (hι j) (Hc j) (resampleDiff (ι j) (θ j) (recd N j)) ≤
      ENNReal.ofReal (Chist / N ^ 2)

attribute [instance] PatchFirstRow.mRec

namespace PatchFirstRow

variable {ρ : Measure X} [IsFiniteMeasure ρ] {W : ℕ → X → ℝ} {Bst : ℝ} {ι : ℕ → X → 𝒜 × Xs}
  {Hc : ℕ → Set (𝒜 × Xs)} {d : ℕ} (R : PatchFirstRow ρ W Bst ι Hc d)

/-- the coupling error `Pr(H_j, f_j ≠ f̃_j)` of this patch -/
noncomputable def εh (N j : ℕ) : ℝ≥0∞ :=
  resampleMeasure ρ (R.hι j) (Hc j) (resampleDiff (ι j) (R.θ j) (R.recd N j))

lemma hεh (N j : ℕ) (hN : 1 ≤ N) : R.εh N j ≤ ENNReal.ofReal (R.Chist / N ^ 2) := R.hdiff N j hN

include R in
lemma measurable_patchV (N j : ℕ) : Measurable (patchV W Bst ι Hc N j) :=
  (measurable_mjOf R.hW Bst (fun i => R.hι i (R.hHc i)) N j).prodMk
    (measurable_fst.comp (R.hι j))

/-- **Lemma 8.2 on the hits of one patch** (the fields `htv`, `hclass` of `PatchVisit`): the
history comparison by resampling at a single hit of the patch (`historyTV_of_resample`, with the
uniformity `huni` of the hit coordinate of this patch given the label) and the information budget
class by class (`exists_htv_hclass`).  Only the hits of this patch enter; the hits are not assumed
to be almost sure. -/
theorem exists_eTV [IsProbabilityMeasure ρ] [Nonempty 𝒜]
    (huni : ∀ N j, ∀ᵐ a ∂(hitLaw ρ (ι j) (Hc j)).fst, ∀ c,
      (hitLaw ρ (ι j) (Hc j)).condKernel a (R.cc N j ⁻¹' {c}) =
        (Fintype.card (Fin d → Fin (N + 1)) : ℝ≥0∞)⁻¹) :
    ∃ eTV : ℕ → ℕ → ℝ≥0∞,
      (∀ N j, TVLe ((ρ.restrict (patchHs ι Hc j)).map
          fun ω => (R.cell N j ω, patchV W Bst ι Hc N j ω))
        ((unifFin (Fin d → Fin (N + 1))).prod
          ((ρ.restrict (patchHs ι Hc j)).map (patchV W Bst ι Hc N j))) (eTV N j)) ∧
      ∀ N, 1 ≤ N → ∀ c < nb Bst N, ∑ j ∈ cls (nb Bst N) N c, eTV N j ≤
        ENNReal.ofReal (Real.sqrt ((cls (nb Bst N) N c).card * (Real.log (R.nrec N) / 2))) +
          ∑ j ∈ cls (nb Bst N) N c, R.εh N j := by
  classical
  have : ∀ N, Nonempty (Fin (R.nrec N)) := fun N => ⟨⟨0, R.hrec1 N⟩⟩
  have hhist : ∀ N c k, k < (cls (nb Bst N) N c).card →
      HistoryTV (R.Fh N c k) ρ (patchHs ι Hc (R.jc N c k)) (R.cell N (R.jc N c k))
        (R.εh N (R.jc N c k)) := fun N c k hk =>
    historyTV_of_resample ρ (R.hι _) (R.hHc _) (R.hθm _) (R.hθ _) (R.hιθ _) (R.hcell N _)
      (R.hcc N _) (R.hcellcc N _) (huni N _) (R.recd N _) le_rfl (R.Fh N c k) (R.hFrec N c k hk)
      (R.hFle N c k)
  -- the revealed data, with a dummy value on the misses
  let d₀ : ℤ × 𝒜 := (0, Classical.arbitrary 𝒜)
  let vb : (N : ℕ) → ℕ → Fin (R.nrec N) → X → ℤ × 𝒜 := fun N j b ω =>
    if ω ∈ patchHs ι Hc j then dataOf W Bst (patchHs ι Hc) ι N j (R.dec N b) ω else d₀
  have hvb : ∀ N c k (b : Fin (R.nrec N)), k < (cls (nb Bst N) N c).card →
      Measurable[R.Fh N c k] (vb N (R.jc N c k) b) := by
    intro N c k b hk s hs
    have e : vb N (R.jc N c k) b ⁻¹' s =
        (patchHs ι Hc (R.jc N c k) ∩
          dataOf W Bst (patchHs ι Hc) ι N (R.jc N c k) (R.dec N b) ⁻¹' s) ∪
        ((patchHs ι Hc (R.jc N c k))ᶜ ∩ {_ω | d₀ ∈ s}) := by
      ext ω
      by_cases h : ω ∈ patchHs ι Hc (R.jc N c k) <;> simp [vb, h]
    rw [e]
    exact @MeasurableSet.union _ (R.Fh N c k) _ _ (R.hvF N c k b hk s hs)
      (@MeasurableSet.inter _ (R.Fh N c k) _ _
        (@MeasurableSet.compl _ _ (R.Fh N c k) (R.hHF N c k hk))
        (@MeasurableSet.const _ (R.Fh N c k) _))
  obtain ⟨eTV, htv, hcl⟩ := exists_htv_hclass ρ (𝒞 := fun N => Fin d → Fin (N + 1))
    (𝔅 := fun N => Fin (R.nrec N)) (𝒱 := ℤ × 𝒜) Bst (fun _ j => patchHs ι Hc j) R.cell R.B
    R.hBm vb R.jc R.hjc R.Fh R.hFmono R.hFle R.hHF R.hCF hvb R.εh hhist
  refine ⟨eTV, fun N j => ?_, fun N _ c hc => ?_⟩
  · have e : patchV W Bst ι Hc N j =
        fun ω => dataOf W Bst (patchHs ι Hc) ι N j (R.dec N (R.B N (j % nb Bst N) ω)) ω :=
      funext fun ω => by simp only [patchV, mjOf, matchIdx, dataOf, R.hBW]
    have hHm : MeasurableSet (patchHs ι Hc j) := R.hι j (R.hHc j)
    have e1 : ∀ᵐ ω ∂(ρ.restrict (patchHs ι Hc j)),
        vb N j (R.B N (j % nb Bst N) ω) ω = patchV W Bst ι Hc N j ω := by
      filter_upwards [ae_restrict_mem hHm] with ω hω
      rw [e]
      simp only [vb, hω, ↓reduceIte]
    have h1 := htv N j
    rw [Measure.map_congr e1, Measure.map_congr (g := fun ω => (R.cell N j ω,
      patchV W Bst ι Hc N j ω)) (e1.mono fun ω h => by simp only [h])] at h1
    exact h1
  · have := hcl N c hc
    simpa [Fintype.card_fin] using this

end PatchFirstRow

end FirstRow

end PatchCharts
end RationalBilliards
