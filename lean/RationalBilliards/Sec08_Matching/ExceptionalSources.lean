/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec02_Criterion.ErgodicDecomposition
import RationalBilliards.Sec08_Matching.ExperimentSources

/-!
# The exceptional sources of Lemma 5.6, uniformly in the visit

"Uniformly in `j` there are constants `C, c, δ > 0` such that, outside a set of mass `C e^{-cl}`, …
`≤ C e^{-δl}`" (tex 1854–1864, 3018–3020): `yBad I δ j l` is the set of sources where the transport
of the frames from the visit `j` to the visit `j + l` is too large, and `exists_yperp_tail` bounds
its mass under `ν`, uniformly in `j`.
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups Manifold Matrix

namespace RationalBilliards
namespace Sat14Disc

open Thm18 Dynamics Moduli Thm18.StratumInputs Thm18.Cover StratumDisc2

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)} {𝔐 : SurfaceModel g κ A}

/-- **the exceptional sources of the pair of visits `(j, j + l)`** (D; tex 1854–1864, 3018–3020):
the
transport of the complement of the area plane from `a_{-j}ω` to `a_{-(j+l)}ω` has norm above
`e^{(1-δ)l}` -/
def yBad (I : StratumInputs 𝔐 μ) (δ : ℝ) (j l : ℕ) : Set (unitAreaLocus A) :=
  {ω | Real.exp ((1 - δ) * l) < Real.sqrt (extNormSq 1
    (I.G.relCocycle.M (SL2.aSL (-(l : ℝ))) (SL2.aSL (-(j : ℝ)) • ω)))}

/-- **Lemma `yperp`, the mass bound for a measure** (tex 1862, 3020): the exceptional sources of the
pairs of visits have mass `≤ C e^{-cl}` -/
def YTail (I : StratumInputs 𝔐 μ) (ρ : Measure (unitAreaLocus A)) (δ c : {c : ℝ // 0 < c})
    (C : ℝ≥0) : Prop :=
  ∀ j l : ℕ, ρ (yBad I δ j l) ≤ ENNReal.ofReal (C * Real.exp (-(c.1 * l)))

/-- **Lemma `yperp`, the mass of the exceptional sources**, uniformly in the visit (tex 1854–1864)
-/
theorem exists_yperp_tail (I : StratumInputs 𝔐 μ) [𝔐.CoverFacts] (hg : 2 ≤ g)
    (hκ : ∀ i, 1 ≤ κ i) (x₀ : unitAreaLocus A)
    (hμ : IsAffineInvariantMeasure (abelianPeriodDim g m) A μ)
    (herg : ErgodicSMul SL(2, ℝ) (unitAreaLocus A) μ)
    (hsupp : μ.support = closure (MulAction.orbit SL(2, ℝ) x₀))
    (hdich : BackwardMoments.SupportDichotomy g κ A 𝔐 x₀)
    (huniq : BackwardMoments.AffineUnique g κ A x₀ μ)
    (hlen : ∀ x : unitAreaLocus A, ∀ r ∈ Icc (0 : ℝ) 1,
      Real.exp (-1) * 𝔐.sys (x : X) ≤ 𝔐.sys ((SL2.aSL (-r) • x : unitAreaLocus A) : X))
    (hmb : MultBranchInLoci 𝔐 x₀ I.G)
    (FI : FlatInputs I.G) (O : ∀ b, 2 * b ≤ I.G.V.N - 2 → OseledetsInput I b)
    (ν : Measure (unitAreaLocus A)) [IsProbabilityMeasure ν]
    (hνM : ν (closure (MulAction.orbit SL(2, ℝ) x₀))ᶜ = 0)
    (hU : ∀ s : ℝ, ν.map (fun y => SL2.uSL s • y) = ν)
    (hsys : ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ j : ℕ,
      ∫⁻ y, 𝔐.sysInv (3 / 2) y ∂(ν.map fun y => SL2.aSL (-(j : ℝ)) • y) ≤ C)
    (hheight : ∀ N ∈ 𝔐.excludedLoci x₀, ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ j : ℕ,
      ∫⁻ y, 𝔐.height hg hκ N y ∂(ν.map fun y => SL2.aSL (-(j : ℝ)) • y) ≤ C) :
    ∃ (δ c : {c : ℝ // 0 < c}) (C : ℝ≥0), YTail I ν δ c C := by
  have : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
  have hdec := ErgodicDecompositionP.hasErgodicDecomposition_upperTriangular (A := A) hg hκ 𝔐
  have hgoodν := ae_good_of_heights hg hκ 𝔐 x₀ hsupp I.G hmb
    (BackwardMoments.lociCountable hg hκ 𝔐) ν hνM hheight
  by_cases hdr : 1 ≤ I.G.V.N - 2 + I.G.V.r
  swap
  · -- `dim B + dim K = 0`: the contraction hypothesis holds trivially (as in
    -- `ae_complete_of_dim_zero`)
    have : IsEmpty (Fin (I.G.V.N - 2 + I.G.V.r)) := ⟨fun i => by have := i.2; omega⟩
    have hext : ∀ (h : SL(2, ℝ)) (x : unitAreaLocus A),
        extNormSq 1 (I.G.relCocycle.M h x) = 0 := by
      intro h x
      have hempty : {r : ℝ | ∃ P : Matrix (Fin (I.G.V.N - 2 + I.G.V.r)) (Fin 1) ℝ,
          gramDet P = 1 ∧ r = gramDet (I.G.relCocycle.M h x * P)} = ∅ := by
        refine Set.eq_empty_iff_forall_notMem.2 fun r ⟨P, hP, _⟩ => ?_
        have h0 : gramDet P = 0 := by
          rw [gramDet, Matrix.det_unique]
          simp [Matrix.mul_apply]
        rw [h0] at hP
        exact zero_ne_one hP
      unfold extNormSq
      rw [hempty, Real.sSup_empty]
    refine ⟨⟨1, one_pos⟩, ⟨1, one_pos⟩, 0, fun j l => ?_⟩
    have e : yBad I 1 j l = ∅ := by
      refine Set.eq_empty_iff_forall_notMem.2 fun ω h => ?_
      rw [yBad, Set.mem_ofPred_eq, hext, Real.sqrt_zero] at h
      exact absurd h (Real.exp_pos _).not_gt
    show ν (yBad I 1 j l) ≤ _
    rw [e, measure_empty]
    exact bot_le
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
  have hΛ0 : Λ' 0 < 1 := by
    simp only [Λ', Nat.zero_le, ↓reduceIte, I.Λ_zero, zero_lt_one]
  have hΛ1 : Λ' 1 < 1 := by
    by_cases h1 : 1 ≤ I.G.V.N - 2
    · simp only [Λ', h1, ↓reduceIte]; exact I.Λ_one_lt
    · simp only [Λ', h1, ↓reduceIte, zero_lt_one]
  have hnorm := RelCocycle.normRates_congr (Λ := I.Λ) (Λ' := Λ') _ _
    (fun b hb => by simp only [Λ', hb, ↓reduceIte])
    (Cover.normRates_backwardClass_of_oseledets I FI hg hκ x₀ hμ herg hsupp hdec hdich huniq F
      hF ⟨∅, Or.inl rfl⟩ O ν hU hgoodν Cb hCb (fun j a => hH a j))
  obtain ⟨δ, C₁, c, hδ, hc, hbd, -⟩ := I.ae_eventually_contraction hg hκ (backwardClass ν)
    (fun ρ h => backwardClass_prob measurable_smul_unitArea ν h)
    (fun ρ h s => backwardClass_map measurable_smul_unitArea h (Nat.cast_nonneg s)) hC
    (by rintro ρ ⟨s, hs, rfl⟩; exact hCs s hs) Λ' hΛ' hnorm hΛ0 hΛ1 hdr
  refine ⟨⟨δ, hδ⟩, ⟨c, hc⟩, C₁.toNNReal, fun j l => ?_⟩
  have hm : Measurable fun x : unitAreaLocus A => SL2.aSL (-(j : ℝ)) • x :=
    measurable_smul_unitArea _
  have hρ : backwardClass ν (ν.map fun x => SL2.aSL (-(j : ℝ)) • x) := ⟨j, Nat.cast_nonneg j, rfl⟩
  have := backwardClass_prob measurable_smul_unitArea ν hρ
  refine (Measure.le_map_apply hm.aemeasurable {x | Real.exp ((1 - δ) * l) <
    Real.sqrt (extNormSq 1 (I.G.relCocycle.M (SL2.aSL (-(l : ℝ))) x))}).trans ?_
  rw [← ofReal_measureReal (measure_ne_top _ _)]
  refine ENNReal.ofReal_le_ofReal ((hbd l _ hρ).trans ?_)
  rw [neg_mul]
  exact mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal _) (Real.exp_pos _).le

/-- from `ν` to the stage measures (same rates; tex 3018–3020) -/
theorem YTail.stage {I : StratumInputs 𝔐 μ} {ν : Measure (unitAreaLocus A)}
    {δ c : {c : ℝ // 0 < c}} {C : ℝ≥0} (h : YTail I ν δ c C)
    (lab : unitAreaLocus A → Measure (unitAreaLocus A)) {S : Set (Measure (unitAreaLocus A))}
    (h0 : ν (lab ⁻¹' S) ≠ 0) :
    YTail I (stageMeas ν lab S) δ c ((ν (lab ⁻¹' S))⁻¹.toNNReal * C) := by
  have ht : (ν (lab ⁻¹' S))⁻¹ ≠ ∞ := ENNReal.inv_ne_top.2 h0
  intro j l
  refine (stageMeas_le ν _).trans ?_
  rw [_root_.smul_apply, smul_eq_mul, NNReal.coe_mul, mul_assoc,
    ENNReal.ofReal_mul NNReal.zero_le_coe, ENNReal.ofReal_coe_nnreal, ENNReal.coe_toNNReal ht]
  exact mul_le_mul_right (h j l) _

end Sat14Disc
end RationalBilliards
