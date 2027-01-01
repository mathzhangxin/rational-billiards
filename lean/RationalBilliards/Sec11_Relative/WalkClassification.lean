/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec11_Relative.WalkAndLabels

/-!
# The classification of Lemma 2.3 on the relative walk space

`Top18.hclass_relWalkPin`: a probability measure on the walk space of Lemma 11.4 that is invariant
under `U` and the diagonal group and gives no mass to the sets where the pulled-back heights of the
proper loci are infinite projects to `μ` (Lemma 2.3, tex 896–940, as used at tex 1496–1501 and
4672–4679). The projection is equivariant; the classification of Lemma 2.3 is applied to the image
measure.
-/

open MeasureTheory Set
open scoped ENNReal MatrixGroups

namespace RationalBilliards
namespace Top18

open Dynamics Moduli Thm18 StratumRel RelDirections StageRelV6 StageRelV7

section Class

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ} [hS : IsAbelianStratum g κ A]

/-- **Lemma 2.3's classification on the walk space of Lemma 11.4 (E2, `hclass`).**  For the
pinned walk `relWalkPin` (bundle of `d₀`-planes of `𝓑`, loci `𝒜_M`, heights of Lemma 2.1), a
probability measure `ν'` invariant under `U`, the diagonal group and `-1`, giving no mass to
`{f_𝒩 ∘ proj = ∞}` for every `𝒩 ∈ 𝒜_M`, projects to `μ` ("By the classification, countability
and the avoidance of proper loci, this average projects to `μ`", tex 1497–1498; "Any stationary
limit … projects to the affine measure downstairs", tex 4677–4678).

Hypotheses: `hμ, herg, hsupp` (D: setting of Theorem 1.10, `μ` the ergodic affine measure of
`M = closure (SL(2, ℝ) x₀)`), `hdich` (G: support dichotomy, "A proper component would give full
mass to the excluded union", tex 929–930), `huniq` (X: [EMM15, Defs 1.1–1.2], "the projection is
the affine measure", tex 930–931), `[𝔐.CoverFacts]` (for [EMM15 Thm 1.3]); `ν, hheight, I, FI, SI`
only determine the walk.  Proof: push forward along the equivariant projection and apply
`BackwardMoments.classification` (proved; [EMM15 Thm 1.3, Prop 2.16] are axioms). -/
theorem hclass_relWalkPin (hg : 2 ≤ g) (hκ : ∀ i, 1 ≤ κ i)
    (𝔐 : SurfaceModel g κ A) [𝔐.CoverFacts] (x₀ : unitAreaLocus A) (μ : Measure (unitAreaLocus A))
    (hμ : IsAffineInvariantMeasure (abelianPeriodDim g m) A μ)
    (herg : ErgodicSMul SL(2, ℝ) (unitAreaLocus A) μ)
    (hsupp : μ.support = closure (MulAction.orbit SL(2, ℝ) x₀))
    (ν : Measure (unitAreaLocus A))
    (hheight : ∀ N ∈ 𝔐.excludedLoci x₀, ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ j : ℕ,
      ∫⁻ y, 𝔐.height hg hκ N y ∂(ν.map fun y => SL2.aSL (-(j : ℝ)) • y) ≤ C)
    (hdich : BackwardMoments.SupportDichotomy g κ A 𝔐 x₀)
    (huniq : BackwardMoments.AffineUnique g κ A x₀ μ)
    (I : StratumInputs 𝔐 μ) (FI : FlatInputs I.G)
    (SI : RelFlat.StarInputs I.G ((I.G.V.N - 2) / 2 + I.G.V.r)) :
    ∀ ν' : Measure (relWalkPin hg hκ 𝔐 x₀ ν hheight I FI SI).Z, IsProbabilityMeasure ν' →
      (∀ t : ℝ, ν'.map (fun z => SL2.uSL t • z) = ν') →
      (∀ t : ℝ, ν'.map (fun z => SL2.aSL t • z) = ν') →
      ν'.map (fun z => (-1 : SL(2, ℝ)) • z) = ν' →
      (∀ a, ν' {z | (relWalkPin hg hκ 𝔐 x₀ ν hheight I FI SI).Gw.f a z = ⊤} = 0) →
        ν'.map (RelFlat.RelBundle.projW FI _) = μ := by
  intro ν' hν' hU hA _ hN
  set d := (I.G.V.N - 2) / 2 + I.G.V.r
  have hpm : Measurable (RelFlat.RelBundle.projW FI d) :=
    (RelFlat.RelBundle.continuous_projW FI d).measurable
  have hmapsmul : ∀ h : SL(2, ℝ), ν'.map (fun z => h • z) = ν' →
      (ν'.map (RelFlat.RelBundle.projW FI d)).map (fun y => h • y) =
        ν'.map (RelFlat.RelBundle.projW FI d) := by
    intro h hh
    rw [Measure.map_map (continuous_const_smul h).measurable hpm]
    have e : ((fun y : unitAreaLocus A => h • y) ∘ RelFlat.RelBundle.projW FI d) =
        RelFlat.RelBundle.projW FI d ∘ fun z => h • z :=
      funext fun z => (RelFlat.RelBundle.projW_smul FI d h z).symm
    rw [e, ← Measure.map_map hpm (continuous_const_smul h).measurable, hh]
  have hprob : IsProbabilityMeasure (ν'.map (RelFlat.RelBundle.projW FI d)) :=
    inferInstance
  refine BackwardMoments.classification 𝔐 x₀ μ hμ herg SL2.upperTriangular (fun _ hp => hp)
    (BackwardMoments.emm15Thm13_upperTriangular hg hκ 𝔐)
    (ErgodicDecompositionP.hasErgodicDecomposition_upperTriangular hg hκ 𝔐)
    (BackwardMoments.lociCountable hg hκ 𝔐) hdich huniq _ ?_
    (fun σ => hmapsmul _ (hU σ)) (fun t => hmapsmul _ (hA t)) ?_
  · rw [Measure.map_apply hpm (isClosed_closure.measurableSet.compl)]
    have e : RelFlat.RelBundle.projW FI d ⁻¹' (closure (MulAction.orbit SL(2, ℝ) x₀))ᶜ = ∅ := by
      ext z
      simp only [mem_preimage, mem_compl_iff, mem_empty_iff_false, iff_false, not_not, ← hsupp]
      obtain ⟨w, -, hw⟩ := RelFlat.RelBundle.exists_rep FI d z
      change RelFlat.RelBundle.proj FI d z.1 ∈ μ.support
      rw [← hw]
      exact I.G.pr_mem w.1
    rw [e, measure_empty]
  · intro N hNmem
    have hF := 𝔐.isRegularHeight_height hg hκ (hNmem.imp id And.left)
    have hsub : N ⊆ {y | 𝔐.height hg hκ N y = ∞} := fun y hy => (hF.eq_top_iff y).2 hy
    refine le_antisymm ((measure_mono hsub).trans ?_) zero_le
    have hme : MeasurableSet {y | 𝔐.height hg hκ N y = ∞} :=
      hF.lsc.measurable (measurableSet_singleton ∞)
    rw [Measure.map_apply hpm hme]
    exact (hN ⟨N, hNmem⟩).le

end Class

end Top18

end RationalBilliards
