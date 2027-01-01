/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec10_Mixed.TerminalVector

/-!
# The rates in Lemma 8.3

Paper, tex 1782–1810 (Lemma 5.5), 1717–1734 (Prop. 5.3), 2003–2077 (Cor. 5.9), 3104–3117.

* `ext_tail`: `‖∧^i M_j‖ = exp(j Λ_i^rel + o(j))` with exponential exceptions, at the exact rate
  `RelCocycle.relRate`;
* `vol_tail`: the backward volume on `F_k(Y)` is `exp(-j Λ_k + o(j))` with exponential exceptions;
* `relRate_le`: `Λ^rel_{ℓ+2} ≤ max(Λ_{ℓ+1}, Λ_{ℓ+2})` for `ℓ + 1 ≤ n`;
* `ratio_tail`: `b_j ‖∧^{ℓ+2} M_j‖ / Jac(T|Ê_{ℓ+1}) ≤ e^{-ε j}` ("`= o_P(1/b_j)`", tex 3111) with
  exponential exceptions.
-/

open MeasureTheory Set Filter Topology Matrix
open scoped ENNReal NNReal MatrixGroups

namespace RationalBilliards
namespace Sat15Com

open MixedCase Cor59Alg RelPrefix58
open Dynamics Moduli Thm18 GeomAtlas Sat11Com StratumCharts StageCodingV3 Sat10Inc
open Thm18.Cover Thm18.Cover.FlatBundle

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)} {𝔐 : SurfaceModel g κ A}

/-- **Lemma 5.5 forward on `π⁻¹B` at the visits, at the exact rate** (tex 1782–1810): proof of
`Thm18.relTailsUp_stratum` without the last estimate of the rate -/
theorem ext_tail [𝔐.CoverFacts] (hg : 2 ≤ g)
    (hκ : ∀ i, 1 ≤ κ i) (x₀ : unitAreaLocus A)
    (hμ : IsAffineInvariantMeasure (abelianPeriodDim g m) A μ)
    (herg : ErgodicSMul SL(2, ℝ) (unitAreaLocus A) μ)
    (hsupp : μ.support = closure (MulAction.orbit SL(2, ℝ) x₀))
    (hdich : BackwardMoments.SupportDichotomy g κ A 𝔐 x₀)
    (huniq : BackwardMoments.AffineUnique g κ A x₀ μ)
    (hlen : ∀ x : unitAreaLocus A, ∀ r ∈ Icc (0 : ℝ) 1,
      Real.exp (-1) * 𝔐.sys (x : X) ≤ 𝔐.sys ((SL2.aSL (-r) • x : unitAreaLocus A) : X))
    (I : StratumInputs 𝔐 μ) (FI : FlatInputs I.G)
    (O : ∀ b, 2 * b ≤ I.G.V.N - 2 → OseledetsInput I b)
    (ν : Measure (unitAreaLocus A)) [IsProbabilityMeasure ν]
    (hU : ∀ s : ℝ, ν.map (fun y => SL2.uSL s • y) = ν)
    (hsys : ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ j : ℕ,
      ∫⁻ y, 𝔐.sysInv (3 / 2) y ∂(ν.map fun y => SL2.aSL (-(j : ℝ)) • y) ≤ C)
    (hheight : ∀ N ∈ 𝔐.excludedLoci x₀, ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ j : ℕ,
      ∫⁻ y, 𝔐.height hg hκ N y ∂(ν.map fun y => SL2.aSL (-(j : ℝ)) • y) ≤ C)
    (hgood : ∀ᵐ x ∂ν, x ∈ I.G.good) {i : ℕ} (hi : i ≤ I.G.V.N - 2 + I.G.V.r) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ C c : ℝ, 0 < c ∧ ∀ j : ℕ, ν {x | ε * j < |Real.log (extNormSq i
      (I.G.relCocycle.M (SL2.aSL j) (SL2.aSL (-(j : ℝ)) • x))) / 2 -
        j * RelCocycle.relRate I.Λ (I.G.V.N - 2) I.G.V.r i|} ≤
          ENNReal.ofReal (C * Real.exp (-c * j)) := by
  have : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
  have hdec := ErgodicDecompositionP.hasErgodicDecomposition_upperTriangular (A := A) hg hκ 𝔐
  let F : 𝔐.excludedLoci x₀ → unitAreaLocus A → ℝ≥0∞ := fun a => 𝔐.height hg hκ a.1
  have hF : ∀ a : 𝔐.excludedLoci x₀, IsRegularHeight a.1 (F a) := fun a =>
    𝔐.isRegularHeight_height hg hκ (a.2.imp id And.left)
  choose Cb hCb hH using fun a : 𝔐.excludedLoci x₀ => hheight a.1 a.2
  obtain ⟨C, hC, hCs⟩ := BackwardMoments.sysmoment hg hκ 𝔐 hlen ν hsys ν ENNReal.one_ne_top
    (by rw [one_smul])
  let Λ' : ℕ → ℝ := fun b => if b ≤ I.G.V.N - 2 then I.Λ b else 0
  have hΛ' : ∀ b, 0 ≤ Λ' b := fun b => by
    by_cases hb : b ≤ I.G.V.N - 2
    · simp only [Λ', hb, ↓reduceIte]; exact I.Λ_nonneg hb
    · simp only [Λ', hb, ↓reduceIte, le_refl]
  have hΛΛ' : ∀ b ≤ I.G.V.N - 2, I.Λ b = Λ' b := fun b hb => by simp only [Λ', hb, ↓reduceIte]
  have hnorm := RelCocycle.normRates_congr (Λ := I.Λ) (Λ' := Λ') _ _ hΛΛ'
    (Cover.normRates_backwardClass_of_oseledets I FI hg hκ x₀ hμ herg hsupp hdec hdich huniq F
      hF ⟨∅, Or.inl rfl⟩ O ν hU hgood Cb hCb (fun j a => hH a j))
  have hstep := I.stepTails_backwardClass hg hκ ν ⟨C, hC, hCs⟩
  have hrate : RelCocycle.relRate Λ' (I.G.V.N - 2) I.G.V.r i =
      RelCocycle.relRate I.Λ (I.G.V.N - 2) I.G.V.r i := by
    unfold RelCocycle.relRate
    split_ifs with hne
    · refine Finset.sup'_congr hne rfl fun b hb => (hΛΛ' b ?_).symm
      have := (Finset.mem_filter.1 hb).1
      rw [Finset.mem_range] at this; omega
    · rfl
  obtain ⟨C', c', hc', hbd⟩ := I.G.relCocycle.ext_norm_bound_inv measurable_smul_unitArea
    (backwardClass ν) (fun ρ h => backwardClass_prob measurable_smul_unitArea ν h)
    (fun ρ h s => backwardClass_map measurable_smul_unitArea h (Nat.cast_nonneg s)) Λ' hΛ'
    hnorm hstep hi hε
  refine ⟨C', c', hc', fun j => ?_⟩
  have h1 := hbd j ν ⟨0, le_rfl, by simp only [neg_zero, SL2.aSL_zero, one_smul, Measure.map_id']⟩
  rw [hrate] at h1
  rw [← ENNReal.ofReal_toReal (measure_ne_top ν _)]
  exact ENNReal.ofReal_le_ofReal h1

/-- **the backward volume on `F_k(Y)`** (tex 1717–1734): `c = -j Λ_k + o(j)` with exponential
exceptions (`growth_jac_stratum` for the canonical flag) -/
theorem vol_tail [𝔐.CoverFacts] (hg : 2 ≤ g)
    (hκ : ∀ i, 1 ≤ κ i) (x₀ : unitAreaLocus A)
    (hμ : IsAffineInvariantMeasure (abelianPeriodDim g m) A μ)
    (herg : ErgodicSMul SL(2, ℝ) (unitAreaLocus A) μ)
    (hsupp : μ.support = closure (MulAction.orbit SL(2, ℝ) x₀))
    (hdich : BackwardMoments.SupportDichotomy g κ A 𝔐 x₀)
    (huniq : BackwardMoments.AffineUnique g κ A x₀ μ)
    (I : StratumInputs 𝔐 μ) (FI : FlatInputs I.G)
    (O : ∀ b, 2 * b ≤ I.G.V.N - 2 → OseledetsInput I b)
    (ν : Measure (unitAreaLocus A)) [IsProbabilityMeasure ν]
    (hU : ∀ s : ℝ, ν.map (fun y => SL2.uSL s • y) = ν)
    (hheight : ∀ N ∈ 𝔐.excludedLoci x₀, ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ j : ℕ,
      ∫⁻ y, 𝔐.height hg hκ N y ∂(ν.map fun y => SL2.aSL (-(j : ℝ)) • y) ≤ C)
    (hgood : ∀ᵐ x ∂ν, x ∈ I.G.good)
    {Fl : ∀ k, k ≤ I.G.V.N - 2 → FlatBundle FI 0 → bSub FI k} (hFl : I.IsCanonFlag FI ν Fl)
    {k : ℕ} (hk : k ≤ I.G.V.N - 2) {ε : ℝ} (hε : 0 < ε) :
    ∃ C c₀ : ℝ, 0 < c₀ ∧ ∀ j : ℕ, ν {x | ε * j <
      |c FI k (SL2.aSL (-(j : ℝ))) (Fl k hk (τB FI x)).1 + j * I.Λ k|} ≤
        ENNReal.ofReal (C * Real.exp (-c₀ * j)) := by
  have hdec := ErgodicDecompositionP.hasErgodicDecomposition_upperTriangular (A := A) hg hκ 𝔐
  obtain ⟨F, hF, Cb, hCb, hρp, hρ, hHB⟩ := Sat10Mix.flat_heights hg hκ x₀ I FI ν hgood hU hheight
  have hall := hrate_all_of_oseledets I FI hg hκ x₀ hμ herg hsupp hdec hdich huniq F hF
    ⟨∅, Or.inl rfl⟩ O
  obtain ⟨C, c₀, hc₀, hgr⟩ := growth_jac_stratum FI k (fun a => a.1) F hF ⟨∅, Or.inl rfl⟩ hk
    (I.Λ k) (hall k hk) hε Cb hCb
  obtain ⟨hm, hπ, hFU, -, -, -⟩ := hFl
  refine ⟨C, c₀, hc₀, fun j => ?_⟩
  have h1 := measure_pushed_le (ν.map (τB FI)) (hm k hk) (hπ k hk) (hFU k hk) 0
    {z | ε * j < |(bGrowthSetup FI k (fun a : 𝔐.excludedLoci x₀ => a.1) F hF ⟨∅, Or.inl rfl⟩).c
      (SL2.aSL (-(j : ℝ))) z + j * I.Λ k|} (B := C * Real.exp (-c₀ * j))
    fun ν' hν hνU hνπ => hgr j _ inferInstance
      (map_bwd_heights (ν.map (τB FI)) F Cb hHB 0) ν' hν hνU hνπ
  refine le_trans ?_ ((Measure.le_map_apply (μ := ν) (measurable_τB FI).aemeasurable _).trans h1)
  refine measure_mono fun x hx => ?_
  have e : SL2.aSL (-((0 : ℕ) : ℝ)) • Fl k hk (τB FI x) = Fl k hk (τB FI x) := by
    rw [Nat.cast_zero, neg_zero, SL2.aSL_zero, one_smul]
  show ε * j < |(bGrowthSetup FI k (fun a : 𝔐.excludedLoci x₀ => a.1) F hF ⟨∅, Or.inl rfl⟩).c
      (SL2.aSL (-(j : ℝ))) (SL2.aSL (-((0 : ℕ) : ℝ)) • Fl k hk (τB FI x)) + j * I.Λ k|
  rw [e]
  exact hx

/-- the exterior rate in degree `ℓ + 2` on `π⁻¹B` (tex 3108–3111: `Λ_{ℓ+1} + max(λ_{ℓ+2}, 0)`) -/
theorem relRate_le (I : StratumInputs 𝔐 μ) [IsProbabilityMeasure μ] {ℓ : ℕ}
    (hℓ : 2 * (ℓ + 1) ≤ I.G.V.N - 2) :
    RelCocycle.relRate I.Λ (I.G.V.N - 2) I.G.V.r (ℓ + 2) ≤ max (I.Λ (ℓ + 1)) (I.Λ (ℓ + 2)) := by
  unfold RelCocycle.relRate
  split_ifs with h
  · refine Finset.sup'_le _ _ fun b hb => ?_
    obtain ⟨-, h1, -⟩ := Finset.mem_filter.1 hb
    rcases Nat.lt_or_ge b (ℓ + 2) with h2 | h2
    · exact (L57R.Λ_mono I (by omega) hℓ).trans (le_max_left _ _)
    · rw [le_antisymm h1 h2]; exact le_max_right _ _
  · exact (I.Λ_nonneg (by omega)).trans (le_max_left _ _)

/-- **the terminal quotient factor `b_j`** (tex 1946–1956) at the source `Y`: `‖w‖ / D_j`, `w` the
terminal representative of `F_{r+1}/F_r`, `D_j` the length of its class at the visit `j` -/
noncomputable def bT (I : StratumInputs 𝔐 μ) (FI : FlatInputs I.G)
    (Fl : ∀ k, k ≤ I.G.V.N - 2 → FlatBundle FI 0 → bSub FI k) {r : ℕ} (hr1 : r + 1 ≤ I.G.V.N - 2)
    (j : ℕ) (Y : unitAreaLocus A) : ℝ :=
  eucl (I.wCan FI (Fl r (Nat.le_of_succ_le hr1)) (Fl (r + 1) hr1) (τB FI Y)) /
    DqΩ (Abw FI) (fun ω => frS FI r (Fl r (Nat.le_of_succ_le hr1) ω).1)
      (I.wCan FI (Fl r (Nat.le_of_succ_le hr1)) (Fl (r + 1) hr1)) j (τB FI Y)

/-- the rate of `b_j` (tex 1956, 2003–2010) with exponential exceptions, and `0 < D_j` -/
theorem bT_tail [𝔐.CoverFacts] (hg : 2 ≤ g)
    (hκ : ∀ i, 1 ≤ κ i) (x₀ : unitAreaLocus A)
    (hμ : IsAffineInvariantMeasure (abelianPeriodDim g m) A μ)
    (herg : ErgodicSMul SL(2, ℝ) (unitAreaLocus A) μ)
    (hsupp : μ.support = closure (MulAction.orbit SL(2, ℝ) x₀))
    (hdich : BackwardMoments.SupportDichotomy g κ A 𝔐 x₀)
    (huniq : BackwardMoments.AffineUnique g κ A x₀ μ)
    (I : StratumInputs 𝔐 μ) (FI : FlatInputs I.G)
    (O : ∀ b, 2 * b ≤ I.G.V.N - 2 → OseledetsInput I b)
    (ν : Measure (unitAreaLocus A)) [IsProbabilityMeasure ν]
    (hU : ∀ s : ℝ, ν.map (fun y => SL2.uSL s • y) = ν)
    (hheight : ∀ N ∈ 𝔐.excludedLoci x₀, ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ j : ℕ,
      ∫⁻ y, 𝔐.height hg hκ N y ∂(ν.map fun y => SL2.aSL (-(j : ℝ)) • y) ≤ C)
    (hgood : ∀ᵐ x ∂ν, x ∈ I.G.good)
    {Fl : ∀ k, k ≤ I.G.V.N - 2 → FlatBundle FI 0 → bSub FI k} (hFl : I.IsCanonFlag FI ν Fl)
    {r : ℕ} (hr1 : r + 1 ≤ I.G.V.N - 2) {ε : ℝ} (hε : 0 < ε) :
    (∃ C c₀ : ℝ, 0 < c₀ ∧ ∀ j : ℕ, ν {x | Real.exp ((I.Λ (r + 1) - I.Λ r + ε) * j) <
      bT I FI Fl hr1 j x} ≤ ENNReal.ofReal (C * Real.exp (-c₀ * j))) ∧
    ∀ᵐ x ∂ν, (0 < eucl (I.wCan FI (Fl r (Nat.le_of_succ_le hr1)) (Fl (r + 1) hr1) (τB FI x)) ∧
      (frS FI r (Fl r (Nat.le_of_succ_le hr1) (τB FI x)).1).transpose *ᵥ
        I.wCan FI (Fl r (Nat.le_of_succ_le hr1)) (Fl (r + 1) hr1) (τB FI x) = 0) ∧
      (∀ j, 0 < DqΩ (Abw FI) (fun ω => frS FI r (Fl r (Nat.le_of_succ_le hr1) ω).1)
        (I.wCan FI (Fl r (Nat.le_of_succ_le hr1)) (Fl (r + 1) hr1)) j (τB FI x)) ∧
      ∃ u, I.wCan FI (Fl r (Nat.le_of_succ_le hr1)) (Fl (r + 1) hr1) (τB FI x) =
        frS FI (r + 1) (Fl (r + 1) hr1 (τB FI x)).1 *ᵥ u := by
  have hdec := ErgodicDecompositionP.hasErgodicDecomposition_upperTriangular (A := A) hg hκ 𝔐
  obtain ⟨F, hF, Cb, hCb, hρp, hρ, hHB⟩ := Sat10Mix.flat_heights hg hκ x₀ I FI ν hgood hU hheight
  obtain ⟨hm, hπ, hFU, -, hun, -⟩ := hFl
  have hr' : r ≤ I.G.V.N - 2 := Nat.le_of_succ_le hr1
  have hnest := ae_nested_stratum FI r (fun a : 𝔐.excludedLoci x₀ => a.1) F hF
    ⟨∅, Or.inl rfl⟩ hr1 Cb hCb (ν.map (τB FI)) hρ hHB (hm _ hr') (hπ _ hr') (hun _ hr')
    (hm _ hr1) (hπ _ hr1) (hun _ hr1)
  set w := I.wCan FI (Fl r hr') (Fl (r + 1) hr1) with hw
  have hw0 : ∀ ω, (frS FI r (Fl r hr' ω).1).transpose *ᵥ w ω = 0 := fun ω =>
    termRep_orth (frS_pos FI r (Fl r hr' ω)) _
  have hwF : ∀ᵐ ω ∂(ν.map (τB FI)), ∃ E : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ, IsUnit E.det ∧
      snocCol (frS FI r (Fl r hr' ω).1) (w ω) = frS FI (r + 1) (Fl (r + 1) hr1 ω).1 * E := by
    filter_upwards [hnest] with ω ⟨c, hc⟩
    exact termRep_frame (frS_pos FI r (Fl r hr' ω)) (frS_pos FI (r + 1) (Fl (r + 1) hr1 ω)) hc
  obtain ⟨C, c₀, hc₀, h⟩ := hb_stratum I FI hg hκ x₀ hμ herg hsupp hdec hdich huniq F hF
    ⟨∅, Or.inl rfl⟩ O Cb hCb (ν.map (τB FI)) hHB hr1 (hm _ hr') (hπ _ hr') (hFU _ hr')
    (hm _ hr1) (hπ _ hr1) (hFU _ hr1) hw0 hwF hε
  refine ⟨⟨C, c₀, hc₀, fun j => (Measure.le_map_apply (μ := ν)
    (measurable_τB FI).aemeasurable _).trans (h j).1⟩, ?_⟩
  filter_upwards [ae_of_ae_map (measurable_τB FI).aemeasurable hwF] with x hx
  have hD := fun j => DqΩ_pos FI hx j
  refine ⟨⟨?_, hw0 _⟩, hD, ?_⟩
  · have h0 := hD 0
    rwa [DqΩ_zero FI hw0] at h0
  · obtain ⟨E, -, hE⟩ := hx
    refine ⟨E *ᵥ Pi.single (Fin.last r) 1, ?_⟩
    rw [mulVec_mulVec, ← hE, Cor59Alg.snocCol_mulVec]
    have e : (fun k : Fin r => (Pi.single (Fin.last r) (1 : ℝ) : Fin (r + 1) → ℝ) k.castSucc) = 0 :=
      funext fun k => Pi.single_eq_of_ne (Fin.castSucc_lt_last k).ne _
    rw [e, mulVec_zero, Pi.single_eq_same, one_smul, zero_add]

/-- **`b_j ‖∧^{ℓ+2} M_j‖ / Jac(T|Ê_{ℓ+1}) ≤ e^{-ε j}`** (tex 3107–3111: "`= o_P(1/b_j)`") with
exponential exceptions, for the stage `ℓ < n`, `r = 2n - ℓ - 1` -/
theorem ratio_tail [𝔐.CoverFacts] (hg : 2 ≤ g)
    (hκ : ∀ i, 1 ≤ κ i) (x₀ : unitAreaLocus A)
    (hμ : IsAffineInvariantMeasure (abelianPeriodDim g m) A μ)
    (herg : ErgodicSMul SL(2, ℝ) (unitAreaLocus A) μ)
    (hsupp : μ.support = closure (MulAction.orbit SL(2, ℝ) x₀))
    (hdich : BackwardMoments.SupportDichotomy g κ A 𝔐 x₀)
    (huniq : BackwardMoments.AffineUnique g κ A x₀ μ)
    (hlen : ∀ x : unitAreaLocus A, ∀ r ∈ Icc (0 : ℝ) 1,
      Real.exp (-1) * 𝔐.sys (x : X) ≤ 𝔐.sys ((SL2.aSL (-r) • x : unitAreaLocus A) : X))
    (I : StratumInputs 𝔐 μ) (FI : FlatInputs I.G)
    (O : ∀ b, 2 * b ≤ I.G.V.N - 2 → OseledetsInput I b)
    (ν : Measure (unitAreaLocus A)) [IsProbabilityMeasure ν]
    (hU : ∀ s : ℝ, ν.map (fun y => SL2.uSL s • y) = ν)
    (hsys : ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ j : ℕ,
      ∫⁻ y, 𝔐.sysInv (3 / 2) y ∂(ν.map fun y => SL2.aSL (-(j : ℝ)) • y) ≤ C)
    (hheight : ∀ N ∈ 𝔐.excludedLoci x₀, ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ j : ℕ,
      ∫⁻ y, 𝔐.height hg hκ N y ∂(ν.map fun y => SL2.aSL (-(j : ℝ)) • y) ≤ C)
    (hgood : ∀ᵐ x ∂ν, x ∈ I.G.good)
    {Fl : ∀ k, k ≤ I.G.V.N - 2 → FlatBundle FI 0 → bSub FI k} (hFl : I.IsCanonFlag FI ν Fl)
    {ℓ r : ℕ} (hℓ : 2 * (ℓ + 1) ≤ I.G.V.N - 2) (hr : r + (ℓ + 1) = I.G.V.N - 2)
    (hr1 : r + 1 ≤ I.G.V.N - 2) (hℓ1 : ℓ + 1 ≤ I.G.V.N - 2) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ C c₀ : ℝ, 0 < c₀ ∧ ∀ j : ℕ, ν {x | Real.exp (-(ε * j)) *
      Real.exp (-(c FI (ℓ + 1) (SL2.aSL (-(j : ℝ))) (Fl (ℓ + 1) hℓ1 (τB FI x)).1)) <
        bT I FI Fl hr1 j x * Real.sqrt (extNormSq (ℓ + 2)
          (I.G.relCocycle.M (SL2.aSL j) (SL2.aSL (-(j : ℝ)) • x)))} ≤
      ENNReal.ofReal (C * Real.exp (-c₀ * j)) := by
  have : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
  set R := RelCocycle.relRate I.Λ (I.G.V.N - 2) I.G.V.r (ℓ + 2) with hR
  have hRle := relRate_le I hℓ
  -- the gap
  have hgap := I.Λ_gap (I.G.V.N - 2 - (ℓ + 1)) (by omega) (by omega)
  have e1 : I.G.V.N - 2 - (I.G.V.N - 2 - (ℓ + 1)) = ℓ + 1 := by omega
  rw [e1, Nat.add_sub_cancel] at hgap
  have hlt := L57R.Λ_lt_succ I hℓ
  have s1 : I.Λ (r + 1) = I.Λ ℓ := by
    rw [L57R.Λ_eq_compl I hr1]; congr 1; omega
  have s2 : I.Λ r = I.Λ (ℓ + 1) := by
    rw [L57R.Λ_eq_compl I (by omega)]; congr 1; omega
  set Δ := 2 * I.Λ (ℓ + 1) - I.Λ ℓ - R with hΔ
  have hΔ0 : 0 < Δ := by
    rcases le_total (I.Λ (ℓ + 1)) (I.Λ (ℓ + 2)) with h | h
    · rw [max_eq_right h] at hRle; linarith
    · rw [max_eq_left h] at hRle; linarith
  have hε : 0 < Δ / 4 := by positivity
  have hdeg : ℓ + 2 ≤ I.G.V.N - 2 + I.G.V.r := by
    obtain ⟨n, hn⟩ := I.even_dimB
    rcases Nat.lt_or_ge (ℓ + 1) (I.G.V.N - 2) with h | h
    · omega
    · omega
  obtain ⟨C₁, c₁, hc₁, h1⟩ := ext_tail hg hκ x₀ hμ herg hsupp hdich huniq hlen I FI O ν hU hsys
    hheight hgood hdeg hε
  obtain ⟨C₂, c₂, hc₂, h2⟩ := vol_tail hg hκ x₀ hμ herg hsupp hdich huniq I FI O ν hU
    hheight hgood hFl hℓ1 hε
  obtain ⟨⟨C₃, c₃, hc₃, h3⟩, -⟩ := bT_tail hg hκ x₀ hμ herg hsupp hdich huniq I FI O ν hU
    hheight hgood hFl hr1 hε
  refine ⟨Δ / 4, hε, max C₁ 0 + max C₂ 0 + max C₃ 0, min c₁ (min c₂ c₃),
    lt_min hc₁ (lt_min hc₂ hc₃), fun j => ?_⟩
  have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  refine (measure_mono (t := {x | Δ / 4 * j < |Real.log (extNormSq (ℓ + 2)
      (I.G.relCocycle.M (SL2.aSL j) (SL2.aSL (-(j : ℝ)) • x))) / 2 - j * R|} ∪
      {x | Δ / 4 * j < |c FI (ℓ + 1) (SL2.aSL (-(j : ℝ))) (Fl (ℓ + 1) hℓ1 (τB FI x)).1 +
        j * I.Λ (ℓ + 1)|} ∪ {x | Real.exp ((I.Λ (r + 1) - I.Λ r + Δ / 4) * j) <
      bT I FI Fl hr1 j x}) fun x hx => ?_).trans ?_
  · by_contra hcon
    simp only [mem_union, mem_ofPred_eq, not_or, not_lt] at hcon
    obtain ⟨⟨k1, k2⟩, k3⟩ := hcon
    rw [mem_ofPred_eq, ← not_le] at hx
    refine hx ?_
    set E := extNormSq (ℓ + 2) (I.G.relCocycle.M (SL2.aSL j) (SL2.aSL (-(j : ℝ)) • x)) with hE
    have hE0 : 0 ≤ E := extNormSq_nonneg _
    have k4 : Real.sqrt E ≤ Real.exp ((R + Δ / 4) * j) := by
      rcases hE0.eq_or_lt with h | h
      · rw [← h, Real.sqrt_zero]; exact (Real.exp_pos _).le
      · rw [← Real.exp_log (Real.sqrt_pos.2 h), Real.log_sqrt hE0]
        exact Real.exp_le_exp.2 (by have := (abs_le.1 k1).2; linarith)
    calc _ ≤ Real.exp ((I.Λ (r + 1) - I.Λ r + Δ / 4) * j) * Real.exp ((R + Δ / 4) * j) :=
          mul_le_mul k3 k4 (Real.sqrt_nonneg _) (Real.exp_pos _).le
      _ ≤ _ := by
          rw [← Real.exp_add, ← Real.exp_add, s1, s2]
          refine Real.exp_le_exp.2 ?_
          have := (abs_le.1 k2).2
          nlinarith
  · have key : ∀ (C c' : ℝ), min c₁ (min c₂ c₃) ≤ c' → ENNReal.ofReal (C * Real.exp (-c' * j)) ≤
        ENNReal.ofReal (max C 0 * Real.exp (-min c₁ (min c₂ c₃) * j)) := fun C c' h => by
      refine ENNReal.ofReal_le_ofReal (mul_le_mul (le_max_left _ _) (Real.exp_le_exp.2 ?_)
        (Real.exp_pos _).le (le_max_right _ _))
      nlinarith
    refine (measure_union_le _ _).trans ((add_le_add ((measure_union_le _ _).trans
      (add_le_add ((h1 j).trans (key _ _ (min_le_left _ _)))
        ((h2 j).trans (key _ _ ((min_le_right _ _).trans (min_le_left _ _))))))
      ((h3 j).trans (key _ _ ((min_le_right _ _).trans (min_le_right _ _))))).trans ?_)
    rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add
      (by positivity) (by positivity), add_mul, add_mul]

end Sat15Com
end RationalBilliards
