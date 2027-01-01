/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec05_Flags.PrefixRelativeRow
import RationalBilliards.Sec11_Relative.AveragedCost

/-!
# The approximation errors at late visits (Section 11.4)

The terminal points of a matched pair differ from the limiting relation by errors that tend to
zero: `d⁻¹ T v_C = o(1)`, because "taking `R = j` in (5.10) gives `‖T|_{C_j}‖ = o_P(1)`" (tex
4532), and the growth of the second rows (`growTail_stratum`, Lemma 5.5 forward in degree one, tex
1808). The exceptional events have summable cost (`events_mass`).
-/

open MeasureTheory Set Filter Matrix ProbabilityTheory
open scoped ENNReal NNReal MatrixGroups Topology

namespace RationalBilliards
namespace Sat9Rel

section Cost

/-- a summable sequence of masses has mean zero -/
theorem eventually_sum_le_of_tsum {f : ℕ → ℝ≥0∞} (hf : ∑' j, f j ≠ ⊤) {m : ℝ≥0∞} (hm : 0 < m)
    (S : ℕ → Finset ℕ) : ∀ᶠ N : ℕ in atTop, ∑ j ∈ S N, f j ≤ N * m := by
  obtain ⟨n₀, hn₀⟩ := ENNReal.exists_nat_mul_gt hm.ne' hf
  filter_upwards [eventually_ge_atTop n₀] with N hN
  calc ∑ j ∈ S N, f j ≤ ∑' j, f j := sum_le_tsum _
    _ ≤ n₀ * m := hn₀.le
    _ ≤ N * m := by gcongr

variable {Z 𝓛 Pt Y T : Type} [MeasurableSpace Z] [MeasurableSpace 𝓛] [MeasurableSpace Pt]

/-- **What is asked of the cost of one patch**, see the module docstring. `Gd j` are the source
events whose cost is proved separately. `Gsr, mS, hsrc` (Convention 8.1, tex 2926–2932): the source
restrictions and their mean loss; `j₁` (C) the late visit from which the errors are below the level
of the lists ("then sufficiently late visits", tex 4891); `hcov` (D/G): from `j₁` on **almost
every** hit of the experiment with a good source and a partner outside `Bad` is retained (almost
every: the partner is drawn from the kernel, so it lies in the cell of the source, tex 4783–4784;
asked for every pair of labels the statement would be false at a non-transverse one). -/
structure LateSrc (ρ : Measure Z) (H : ℕ → Set Z) (labp : ℕ → ℕ → Z → 𝓛)
    (hlab : ∀ N j, Measurable (labp N j)) (κp : ℕ → ℕ → Kernel 𝓛 Pt) (cube : ℕ → Z → T)
    (Φ : ℕ → ℕ → Z × Pt → Y) (Bad : Set Y) (j₀ : ℕ) (Rt₀ : ℕ → ℕ → Set ((𝓛 × Pt) × T))
    (m₀ : ℝ≥0∞) (Gd : ℕ → Set Z) : Type where
  Gsr : ℕ → ℕ → Set Z
  mS : ℝ≥0∞
  hsrc : ∀ᶠ N : ℕ in atTop, ∑ j ∈ (Finset.Icc 1 N).filter (fun j => j₀ ≤ j),
    ρ (H j ∩ (Gsr N j)ᶜ) ≤ N * mS
  j₁ : ℕ
  hcov : ∀ N j, j₀ ≤ j → j₁ ≤ j →
    ∀ᵐ q ∂((ρ.restrict (H j)) ⊗ₘ (κp N j).comap (labp N j) (hlab N j)),
      q.1 ∈ Gsr N j → q.1 ∈ Gd j → Φ N j q ∉ Bad →
        ((labp N j q.1, q.2), cube j q.1) ∈ Rt₀ N j
  hm : mS < m₀

/-- **The parts of the averaged cost, with the errors of the late visits proved** -/
theorem LateSrc.toLateCost {ρ : Measure Z} [IsFiniteMeasure ρ] {H : ℕ → Set Z}
    {labp : ℕ → ℕ → Z → 𝓛} {hlab : ∀ N j, Measurable (labp N j)} {κp : ℕ → ℕ → Kernel 𝓛 Pt}
    [∀ N j, IsMarkovKernel (κp N j)] {cube : ℕ → Z → T}
    {Φ : ℕ → ℕ → Z × Pt → Y} {Bad : Set Y} {j₀ : ℕ} {Rt₀ : ℕ → ℕ → Set ((𝓛 × Pt) × T)}
    {m₀ : ℝ≥0∞} {Gd : ℕ → Set Z} (C : LateSrc ρ H labp hlab κp cube Φ Bad j₀ Rt₀ m₀ Gd)
    (hGd : ∑' j, ρ (Gd j)ᶜ ≠ ⊤) :
    Nonempty (Sat7Rel.LateCost ρ H labp hlab κp cube Φ Bad j₀ Rt₀ m₀) := by
  have hmE : 0 < m₀ - C.mS := tsub_pos_of_lt C.hm
  set P : ℕ → ℕ → Z × Pt → Prop := fun N j q => q.1 ∈ C.Gsr N j → q.1 ∈ Gd j → Φ N j q ∉ Bad →
    ((labp N j q.1, q.2), cube j q.1) ∈ Rt₀ N j with hP
  refine ⟨{ Gsr := C.Gsr, mS := C.mS, hsrc := C.hsrc
            Er := fun N j => Prod.fst ⁻¹' ((Gd j)ᶜ ∪ {_x | j < C.j₁}) ∪
              {q | C.j₁ ≤ j ∧ ¬ P N j q}
            mE := m₀ - C.mS
            herr := ?_, hcov := ?_, hm := (add_tsub_cancel_of_le C.hm.le).le }⟩
  · have hf : ∑' j, (ρ (Gd j)ᶜ + if j < C.j₁ then ρ univ else 0) ≠ ⊤ := by
      rw [tsum_add]
      refine ENNReal.add_ne_top.2 ⟨hGd, ?_⟩
      rw [tsum_eq_sum (s := Finset.range C.j₁) fun j hj => ite_eq_right (by simpa using hj)]
      exact ENNReal.sum_ne_top.2 fun j _ => by
        split_ifs
        · exact measure_ne_top _ _
        · exact ENNReal.zero_ne_top
    filter_upwards [eventually_sum_le_of_tsum hf hmE
      fun N => (Finset.Icc 1 N).filter fun j => j₀ ≤ j] with N hN
    refine le_trans (Finset.sum_le_sum fun j hj => ?_) hN
    have h0 : ((ρ.restrict (H j)) ⊗ₘ (κp N j).comap (labp N j) (hlab N j))
        {q | C.j₁ ≤ j ∧ ¬ P N j q} = 0 := by
      by_cases hj1 : C.j₁ ≤ j
      · refine measure_mono_null (fun q hq => hq.2)
          (ae_iff.1 (C.hcov N j (Finset.mem_filter.1 hj).2 hj1))
      · simp [hj1]
    refine (measure_union_le _ _).trans ?_
    rw [h0, add_zero]
    refine (Sat7Rel.compProd_fst_le _ _ _).trans ((Measure.restrict_apply_le _ _).trans
      ((measure_union_le _ _).trans (add_le_add le_rfl ?_)))
    split_ifs with h
    · exact measure_mono (subset_univ _)
    · simp [h]
  · intro N j hj q _ h2 h3 h4
    rw [mem_union, not_or] at h4
    have h5 : ¬ (q.1 ∈ (Gd j)ᶜ ∪ {_x | j < C.j₁}) := h4.1
    rw [mem_union, not_or] at h5
    have h6 : P N j q := by
      by_contra h7
      exact h4.2 ⟨not_lt.1 h5.2, h7⟩
    exact h6 h2 (not_not.1 h5.1) h3

end Cost

section Events

open Dynamics Moduli Thm18 MixedCase StageRelV7 RelPrefix58 CocyclePinS StratumRel RelFlat

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)}

/-- the terminal points `Y` at which the splitting of the index `j`, pushed to time zero, is small:
"`‖T|_{C_j}‖ = o_P(1)`" (tex 4532; (5.10) with `R = j`) -/
def PrefixGood (G : Cover (g := g) (κ := κ) μ) {n : ℕ}
    (P : unitAreaLocus A → Matrix (Fin (G.V.N - 2)) (Fin n) ℝ)
    (Hc : unitAreaLocus A → Matrix (Fin n) (Fin n) ℝ)
    (Kc : unitAreaLocus A → Matrix (Fin G.V.r) (Fin n) ℝ) (a : ℝ) (j : ℕ) :
    Set (unitAreaLocus A) :=
  {Y | ∀ b : Fin n → ℝ, NY G P Hc Kc 0 Y b ≤ Real.exp (a * j) * qY G P j Y b}

/-- the terminal points `Y` at which the forward transport on `𝓑` over time `j` is subunit: "subunit
balanced growth with its relative shears" (tex 4807) -/
def GrowGood (G : Cover (g := g) (κ := κ) μ) (δ : ℝ) (j : ℕ) : Set (unitAreaLocus A) :=
  {Y | Real.sqrt (extNormSq 1 (G.relCocycle.M (SL2.aSL j) (SL2.aSL (-(j : ℝ)) • Y))) ≤
    Real.exp ((1 - δ) * j)}

/-- **the forward growth on `𝓑` is subunit off an exponentially small set** (Lemmas 5.5, 5.6 forward
in degree one, `λ₁ < 1`) -/
def GrowTail (G : Cover (g := g) (κ := κ) μ) (ρ : Measure (unitAreaLocus A)) : Prop :=
  ∃ δ C c : ℝ, 0 < δ ∧ 0 < c ∧ ∀ j : ℕ,
    ρ (GrowGood G δ j)ᶜ ≤ ENNReal.ofReal (C * Real.exp (-c * j))

lemma tsum_exp_ne_top {C c : ℝ} (hc : 0 < c) {f : ℕ → ℝ≥0∞}
    (hf : ∀ j : ℕ, f j ≤ ENNReal.ofReal (C * Real.exp (-c * j))) : ∑' j, f j ≠ ⊤ := by
  have hs : Summable fun j : ℕ => max C 0 * Real.exp (-c * j) := by
    refine Summable.mul_left _ ?_
    have h : (fun j : ℕ => Real.exp (-c * j)) = fun j : ℕ => Real.exp (-c) ^ j := by
      funext j; rw [← Real.exp_natCast_mul]; ring_nf
    rw [h]
    exact summable_geometric_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.2 (by linarith))
  refine ne_top_of_le_ne_top hs.tsum_ofReal_ne_top (tsum_le_tsum fun j => (hf j).trans ?_)
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_left _ _)
    (Real.exp_pos _).le)

/-- **the cost of the prefix events is summable** -/
theorem prefix_mass {G : Cover (g := g) (κ := κ) μ} {n : ℕ}
    {P : unitAreaLocus A → Matrix (Fin (G.V.N - 2)) (Fin n) ℝ} {ρ : Measure (unitAreaLocus A)}
    {χ : ℝ} (HS : RelPrefixTail G P ρ χ) {M : ℝ} (hM : 0 ≤ M) {ε : ℝ} (hε : 0 < ε)
    {Hc : unitAreaLocus A → Matrix (Fin n) (Fin n) ℝ}
    {Kc : unitAreaLocus A → Matrix (Fin G.V.r) (Fin n) ℝ}
    (hcorr : ∀ Y b, eucl (P Y *ᵥ (Hc Y *ᵥ b)) ≤ M * qY G P 0 Y b ∧
      eucl (Kc Y *ᵥ b) ≤ M * qY G P 0 Y b) :
    ∑' j, ρ (PrefixGood G P Hc Kc (χ + ε) j)ᶜ ≠ ⊤ := by
  refine tsum_exp_ne_top (C := (HS.2 M hM ε hε).choose)
    (HS.2 M hM ε hε).choose_spec.choose_spec.1 fun j => ?_
  refine le_trans (measure_mono fun Y hY => ?_) (tailS_spec HS hM hε Hc Kc hcorr j j le_rfl)
  simp only [PrefixGood, mem_compl_iff, mem_ofPred_eq, not_forall, not_le] at hY
  obtain ⟨b, hb⟩ := hY
  exact ⟨b, by rw [Nat.sub_self]; exact hb⟩

/-- **the cost of the two source events is summable**, for a law dominated by the base law -/
theorem events_mass {G : Cover (g := g) (κ := κ) μ} {n : ℕ}
    {P : unitAreaLocus A → Matrix (Fin (G.V.N - 2)) (Fin n) ℝ} {ρ₀ ρ : Measure (unitAreaLocus A)}
    {Cd : ℝ≥0∞} (hCd : Cd ≠ ⊤) (hρ : ρ ≤ Cd • ρ₀)
    {χ : ℝ} (HS : RelPrefixTail G P ρ₀ χ) {M : ℝ} (hM : 0 ≤ M) {ε : ℝ} (hε : 0 < ε)
    {Hc : unitAreaLocus A → Matrix (Fin n) (Fin n) ℝ}
    {Kc : unitAreaLocus A → Matrix (Fin G.V.r) (Fin n) ℝ}
    (hcorr : ∀ Y b, eucl (P Y *ᵥ (Hc Y *ᵥ b)) ≤ M * qY G P 0 Y b ∧
      eucl (Kc Y *ᵥ b) ≤ M * qY G P 0 Y b) (hG : GrowTail G ρ₀) :
    ∑' j, ρ (PrefixGood G P Hc Kc (χ + ε) j ∩ GrowGood G hG.choose j)ᶜ ≠ ⊤ := by
  obtain ⟨C, c, -, hc, hb⟩ := hG.choose_spec
  have h2 : ∑' j, ρ₀ (GrowGood G hG.choose j)ᶜ ≠ ⊤ := tsum_exp_ne_top hc hb
  refine ne_top_of_le_ne_top (ENNReal.mul_ne_top hCd (ENNReal.add_ne_top.2
    ⟨prefix_mass HS hM hε hcorr, h2⟩)) ?_
  rw [← tsum_add, ← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun j => (hρ _).trans ?_
  rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, compl_inter]
  gcongr
  exact measure_union_le _ _

/-- **`GrowTail` on the stratum** (Lemma 5.5 forward in degree one, tex 1808–1810, with `λ₁ < 1`,
`StratumInputs.Λ_one_lt`): the proof of `relTailsUp_stratum` with the rate of degree one -/
theorem growTail_stratum {𝔐 : SurfaceModel g κ A} [𝔐.CoverFacts] (hg : 2 ≤ g)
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
    (hgood : ∀ᵐ x ∂ν, x ∈ I.G.good) (hdr : 1 ≤ I.G.V.N - 2 + I.G.V.r) :
    GrowTail I.G ν := by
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
  have h0 : Λ' 0 < 1 := by
    simp only [Λ', Nat.zero_le, ↓reduceIte, I.Λ_zero]; exact one_pos
  have h1 : Λ' 1 < 1 := by
    by_cases h : 1 ≤ I.G.V.N - 2
    · simp only [Λ', h, ↓reduceIte]; exact I.Λ_one_lt
    · simp only [Λ', h, ↓reduceIte]; exact one_pos
  have hMr : RelCocycle.relRate Λ' (I.G.V.N - 2) I.G.V.r 1 < 1 := by
    unfold RelCocycle.relRate
    split_ifs with hne
    · refine (Finset.sup'_lt_iff _).2 fun b hb => ?_
      rcases Nat.le_one_iff_eq_zero_or_eq_one.1 (Finset.mem_filter.1 hb).2.1 with rfl | rfl
      · exact h0
      · exact h1
    · exact one_pos
  set δ : ℝ := (1 - RelCocycle.relRate Λ' (I.G.V.N - 2) I.G.V.r 1) / 3 with hδ
  have hδ0 : 0 < δ := by rw [hδ]; linarith
  obtain ⟨C', c', hc', hbd⟩ := I.G.relCocycle.ext_norm_bound_inv measurable_smul_unitArea
    (backwardClass ν) (fun ρ h => backwardClass_prob measurable_smul_unitArea ν h)
    (fun ρ h s => backwardClass_map measurable_smul_unitArea h (Nat.cast_nonneg s)) Λ' hΛ'
    hnorm hstep hdr hδ0
  refine ⟨δ, max C' 1, c', hδ0, hc', fun j => ?_⟩
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · refine prob_le_one.trans ?_
    rw [Nat.cast_zero, mul_zero, Real.exp_zero, mul_one, ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (le_max_right _ _)
  have hcl : backwardClass ν ν := by
    refine ⟨0, le_rfl, ?_⟩
    simp only [neg_zero, SL2.aSL_zero, one_smul, Measure.map_id']
  rw [← ofReal_measureReal (measure_ne_top _ _)]
  refine ENNReal.ofReal_le_ofReal ((measureReal_mono ?_ (measure_ne_top _ _)).trans
    ((hbd j _ hcl).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)))
  intro x hx
  have hx' : Real.exp ((1 - δ) * j) < Real.sqrt (extNormSq 1
      (I.G.relCocycle.M (SL2.aSL j) (SL2.aSL (-(j : ℝ)) • x))) := not_le.1 hx
  have hs := (Real.exp_pos _).trans hx'
  have hE := Real.sqrt_pos.1 hs
  have hlog := (Real.lt_log_iff_exp_lt hs).2 hx'
  rw [Real.log_sqrt hE.le] at hlog
  change δ * j < |Real.log (extNormSq 1 (I.G.relCocycle.M (SL2.aSL j)
      (SL2.aSL (-(j : ℝ)) • x))) / 2 - j * RelCocycle.relRate Λ' (I.G.V.N - 2) I.G.V.r 1|
  have hj0 : (0 : ℝ) < j := Nat.cast_pos.2 hj
  refine lt_of_lt_of_le ?_ (le_abs_self _)
  have h3 : RelCocycle.relRate Λ' (I.G.V.N - 2) I.G.V.r 1 = 1 - 3 * δ := by rw [hδ]; ring
  rw [h3]
  nlinarith

end Events

end Sat9Rel
end RationalBilliards
