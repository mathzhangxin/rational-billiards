/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec08_Matching.LiftedLine

/-!
# Eq:FYGY for `G_Y` and the terminal representative at the negative stages

Paper, tex 1946–1956, 2073–2077, 3101–3104.

* `RepN`: `F_Y = G_Y ⊕ ℝ f_Y`, `f_Y` a unit vector orthogonal to `G_Y`, at a terminal point;
* `ae_repN`: it holds almost everywhere;
* `exists_GY`: `b_j ‖T⁻¹ g‖ ≤ θ ‖g‖` on `G_Y`, off small mass at every late visit, for every
  `θ > 0`.
-/

open MeasureTheory Set Filter Topology Matrix
open scoped ENNReal NNReal MatrixGroups

namespace RationalBilliards
namespace Sat17Com

open MixedCase Cor59Alg Sat14Com RelPrefix58 Sat15Com
open Dynamics Moduli Thm18 GeomAtlas Sat11Com StratumCharts StageCodingV3 Sat10Inc Sat10Rel Sat13Rel
open Thm18.Cover Thm18.Cover.FlatBundle

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)} {𝔐 : SurfaceModel g κ A}

/-- **the terminal representative of `F_Y/G_Y`** (tex 1946–1956) at the flag indices `r`, `r + 1`:
the plane `F_Y` is the orthogonal sum of `G_Y` and the line of the unit vector `wN` -/
structure RepN (I : StratumInputs 𝔐 μ) (FI : FlatInputs I.G)
    (Fl : ∀ k, k ≤ I.G.V.N - 2 → FlatBundle FI 0 → bSub FI k) {r : ℕ} (hr1 : r + 1 ≤ I.G.V.N - 2)
    (Y : unitAreaLocus A) : Prop where
  unit : eucl (wN I FI Fl hr1 Y) = 1
  perp : ∀ u, wN I FI Fl hr1 Y ⬝ᵥ (I.canonFrames FI Fl r Y *ᵥ u) = 0
  split : ∀ u, ∃ (c : Fin r → ℝ) (s : ℝ), I.canonFrames FI Fl (r + 1) Y *ᵥ u =
    I.canonFrames FI Fl r Y *ᵥ c + s • wN I FI Fl hr1 Y
  memG : ∀ c, ∃ u, I.canonFrames FI Fl (r + 1) Y *ᵥ u = I.canonFrames FI Fl r Y *ᵥ c
  memw : ∃ u, I.canonFrames FI Fl (r + 1) Y *ᵥ u = wN I FI Fl hr1 Y

/-- `F_Y = G_Y ⊕ ℝ f_Y` at almost every terminal point -/
theorem ae_repN [𝔐.CoverFacts] (hg : 2 ≤ g)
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
    {r : ℕ} (hr1 : r + 1 ≤ I.G.V.N - 2) : ∀ᵐ Y ∂ν, RepN I FI Fl hr1 Y := by
  have : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
  have hr' : r ≤ I.G.V.N - 2 := Nat.le_of_succ_le hr1
  obtain ⟨F, hF, Cb, hCb, hρp, hρ, hHB⟩ := Sat10Mix.flat_heights hg hκ x₀ I FI ν hgood hU hheight
  have hpos := (bT_tail hg hκ x₀ hμ herg hsupp hdich huniq I FI O ν hU hheight hgood hFl hr1
    one_pos).2
  obtain ⟨hm, hπ, hFU, -, hun, -⟩ := hFl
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
  filter_upwards [hpos, ae_of_ae_map (measurable_τB FI).aemeasurable hwF] with Y ⟨⟨a1, a2⟩, _, _⟩ hE
  obtain ⟨E, hEu, hE⟩ := hE
  have q1 : orthB FI Y * (orthB FI Y).transpose = 1 := orthB_mul_transpose FI Y
  set W := I.wCan FI (Fl r hr') (Fl (r + 1) hr1) (τB FI Y) with hW
  have hsn : ∀ c : Fin (r + 1) → ℝ, frS FI (r + 1) (Fl (r + 1) hr1 (τB FI Y)).1 *ᵥ (E *ᵥ c) =
      frS FI r (Fl r hr' (τB FI Y)).1 *ᵥ (fun k => c k.castSucc) + c (Fin.last r) • W := fun c => by
    rw [mulVec_mulVec, ← hE, Cor59Alg.snocCol_mulVec]
  have hwNd : wN I FI Fl hr1 Y = (eucl W)⁻¹ • ((orthB FI Y).transpose *ᵥ W) := rfl
  have hcF : ∀ u, I.canonFrames FI Fl (r + 1) Y *ᵥ u = (orthB FI Y).transpose *ᵥ
      (frS FI (r + 1) (Fl (r + 1) hr1 (τB FI Y)).1 *ᵥ u) := fun u => by
    rw [Sat13Disc.canonFrames_eq I FI Fl hr1, mulVec_mulVec]
  have hcG : ∀ u, I.canonFrames FI Fl r Y *ᵥ u = (orthB FI Y).transpose *ᵥ
      (frS FI r (Fl r hr' (τB FI Y)).1 *ᵥ u) := fun u => by
    rw [Sat13Disc.canonFrames_eq I FI Fl hr', mulVec_mulVec]
  refine ⟨?_, fun u => ?_, fun u => ?_, fun c => ?_, ?_⟩
  · rw [hwNd, eucl_smul, RelPrefix58.eucl_orth_mulVec (by rw [transpose_transpose]; exact q1),
      abs_of_pos (inv_pos.2 a1), inv_mul_cancel₀ a1.ne']
  · rw [hwNd, hcG, smul_dotProduct, dot_mulVec_l, transpose_transpose, mulVec_mulVec, q1,
      one_mulVec, dotProduct_mulVec, ← mulVec_transpose, a2, zero_dotProduct, smul_zero]
  · refine ⟨fun k => (E⁻¹ *ᵥ u) k.castSucc, eucl W * (E⁻¹ *ᵥ u) (Fin.last r), ?_⟩
    have h1 : u = E *ᵥ (E⁻¹ *ᵥ u) := by
      rw [mulVec_mulVec, Matrix.mul_nonsing_inv _ hEu, one_mulVec]
    conv_lhs => rw [h1]
    rw [hcF, hsn, mulVec_add, hcG, hwNd, mulVec_smul, smul_smul, mul_right_comm,
      mul_inv_cancel₀ a1.ne', one_mul]
  · refine ⟨E *ᵥ Fin.snoc c 0, ?_⟩
    rw [hcF, hsn, hcG]
    simp
  · refine ⟨E *ᵥ Fin.snoc 0 (eucl W)⁻¹, ?_⟩
    rw [hcF, hsn, hwNd]
    simp only [Fin.snoc_castSucc, Fin.snoc_last]
    rw [show (fun k : Fin r => (0 : Fin r → ℝ) k) = 0 from rfl, mulVec_zero, zero_add, mulVec_smul]

/-- **eq:FYGY for `G_Y`** (tex 2073–2077): for every `θ > 0`, off mass `ε` at every late visit,
`b_j ‖A(a_{-j}, Y) g‖ ≤ θ ‖g‖` for all `g` in the plane `G_Y = F_r(Y)` -/
theorem exists_GY [𝔐.CoverFacts] (hg : 2 ≤ g)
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
    {r : ℕ} (hr1 : r + 1 ≤ I.G.V.N - 2) {θ : ℝ} (hθ : 0 < θ) {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ j₀ : ℕ, ∀ j, j₀ ≤ j → ν {Y | ¬ ∀ u,
      bT I FI Fl hr1 j Y * eucl (I.G.balCocycle (SL2.aSL (-(j : ℝ))) Y *ᵥ
        (I.canonFrames FI Fl r Y *ᵥ u)) ≤ θ * eucl (I.canonFrames FI Fl r Y *ᵥ u)} ≤ ε := by
  have : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
  have hr' : r ≤ I.G.V.N - 2 := Nat.le_of_succ_le hr1
  -- the two sides in the frames of the flat bundle
  have key : ∀ Y ∈ I.G.good, ∀ (j : ℕ) u, eucl (I.G.balCocycle (SL2.aSL (-(j : ℝ))) Y *ᵥ
      (I.canonFrames FI Fl r Y *ᵥ u)) =
        eucl (Abw FI j (τB FI Y) *ᵥ (frS FI r (Fl r hr' (τB FI Y)).1 *ᵥ u)) ∧
      eucl (I.canonFrames FI Fl r Y *ᵥ u) =
        eucl (frS FI r (Fl r hr' (τB FI Y)).1 *ᵥ u) := fun Y hY j u => by
    have q1 : orthB FI Y * (orthB FI Y).transpose = 1 := orthB_mul_transpose FI Y
    have hcan : I.canonFrames FI Fl r Y *ᵥ u = (orthB FI Y).transpose *ᵥ
        (frS FI r (Fl r hr' (τB FI Y)).1 *ᵥ u) := by
      rw [Sat13Disc.canonFrames_eq I FI Fl hr', mulVec_mulVec]
    have hb : I.G.balCocycle (SL2.aSL (-(j : ℝ))) Y = (orthB FI (SL2.aSL (-(j : ℝ)) •
        Y)).transpose *
        (Abw FI j (τB FI Y) * orthB FI Y) := by
      rw [Abw, cocB_mul_orthB FI _ hY, ← Matrix.mul_assoc, orthB_orth, Matrix.one_mul]
    constructor
    · rw [hcan, hb, ← mulVec_mulVec, ← mulVec_mulVec, RelPrefix58.eucl_orth_mulVec (by
        rw [transpose_transpose]; exact orthB_mul_transpose FI _), mulVec_mulVec _ (orthB FI Y),
        q1, one_mulVec]
    · rw [hcan, RelPrefix58.eucl_orth_mulVec (by rw [transpose_transpose]; exact q1)]
  rcases Nat.eq_zero_or_pos r with h0 | hr
  · subst h0
    refine ⟨0, fun j _ => le_trans (le_of_eq ?_) (zero_le (a := ε))⟩
    have e : ∀ (Y : unitAreaLocus A) (u : Fin 0 → ℝ), I.canonFrames FI Fl 0 Y *ᵥ u = 0 :=
      fun Y u => by ext i; simp [mulVec, dotProduct]
    have hz : eucl (0 : Fin (I.G.V.N - 2) → ℝ) = 0 := by simp [eucl]
    rw [← measure_empty (μ := ν)]
    congr 1
    refine Set.eq_empty_iff_forall_notMem.2 fun Y hY => hY fun u => ?_
    rw [e, mulVec_zero, hz, mul_zero, mul_zero]
  · have hdec := ErgodicDecompositionP.hasErgodicDecomposition_upperTriangular (A := A) hg hκ 𝔐
    obtain ⟨F, hF, Cb, hCb, hρp, hρ, hHB⟩ := Sat10Mix.flat_heights hg hκ x₀ I FI ν hgood hU hheight
    have hgap := I.Λ_gap (I.G.V.N - 2 - r) (by omega) (by omega)
    have e : I.G.V.N - 2 - (I.G.V.N - 2 - r) = r := by omega
    rw [e] at hgap
    have hpos := (bT_tail hg hκ x₀ hμ herg hsupp hdich huniq I FI O ν hU hheight hgood hFl hr1
      one_pos).2
    obtain ⟨hm, hπ, hFU, -, hun, -⟩ := hFl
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
    obtain ⟨C, c, hc, hG⟩ := lastQuotient_G_stratum I FI hg hκ x₀ hμ herg hsupp hdec hdich huniq F
      hF ⟨∅, Or.inl rfl⟩ O Cb hCb (ν.map (τB FI)) hρ hHB hr hr1 hgap (hm _ hr') (hπ _ hr')
      (hFU _ hr') (hm _ hr1) (hπ _ hr1) (hFU _ hr1) hw0 hwF
    have hlim : Tendsto (fun j : ℕ => ENNReal.ofReal (C * Real.exp (-c * j))) atTop (𝓝 0) := by
      have h := ((Real.tendsto_exp_atBot.comp
        (tendsto_natCast_atTop_atTop.const_mul_atTop_of_neg (neg_neg_of_pos hc))).const_mul C)
      rw [mul_zero] at h
      have h' := ENNReal.tendsto_ofReal h
      rwa [ENNReal.ofReal_zero] at h'
    obtain ⟨j₀, hj₀⟩ := eventually_atTop.1 ((hG θ hθ).and
      (hlim.eventually (ge_mem_nhds (pos_iff_ne_zero.2 hε))))
    refine ⟨j₀, fun j hj => ?_⟩
    refine le_trans ?_ ((Measure.le_map_apply (μ := ν) (measurable_τB FI).aemeasurable _).trans
      ((hj₀ j hj).1.trans (hj₀ j hj).2))
    refine measure_mono_ae ?_
    filter_upwards [hgood] with Y hY hYn
    obtain ⟨u, hu⟩ := not_forall.1 hYn
    obtain ⟨k1, k2⟩ := key Y hY j u
    rw [k1, k2, not_le] at hu
    refine ⟨u, ?_⟩
    have h2 := pow_lt_pow_left₀ hu (mul_nonneg hθ.le (eucl_nonneg _)) two_ne_zero
    rw [mul_pow, mul_pow, eucl_sq (frS FI r _ *ᵥ u), eucl_sq (Abw FI j _ *ᵥ _)] at h2
    exact h2

end Sat17Com
end RationalBilliards
