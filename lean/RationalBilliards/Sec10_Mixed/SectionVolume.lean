/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec10_Mixed.EnlargedSectionVolume
import RationalBilliards.Sec05_Flags.SplittingIndex

/-!
# The section volume of the mixed case from the setting of Theorem 1.10

`Sat10Mix.secVolE_top`: section volume along the enlarged planes at the labels of all visits
(`SecVolE`), for the marked cover of the orbit closure; `lenIdx` is the index `k` of the length
test at the positive stage `ℓ`.
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups Matrix

namespace RationalBilliards
namespace Sat10Mix

open Dynamics Moduli Thm18 Thm18.StratumInputs CaseParam Sat8Rel Thm18.BoxFlow

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ} [hS : IsAbelianStratum g κ A]
  {𝔐 : SurfaceModel g κ A} {μ : Measure (unitAreaLocus A)} {I : StratumInputs 𝔐 μ}

/-- **(D) the index of the length test at the positive stage `ℓ`**: `k = l + 2 = r + 1` with `r =
rkP ℓ`, the index of the pin `qnPin`; "For `0 ≤ ℓ < n`, take `k = 2n − ℓ`, `F = F_k`, `G = F_{k−1}`"
(tex 2459–2461), `F(x) = P_ℓ(x)^⊥` (tex 4377–4379) -/
def lenIdx (I : StratumInputs 𝔐 μ) (ℓ : ℕ) : ℕ := I.rkP ℓ - 1

theorem lenIdx_succ (I : StratumInputs 𝔐 μ) {ℓ : ℕ} (hℓ : ℓ < (I.G.V.N - 2) / 2) :
    lenIdx I ℓ + 1 = I.rkP ℓ := by
  have := I.rkP_pos hℓ
  unfold lenIdx; omega

theorem lenIdx_le (I : StratumInputs 𝔐 μ) {ℓ : ℕ} (hℓ : ℓ < (I.G.V.N - 2) / 2) :
    lenIdx I ℓ + 2 ≤ I.G.V.N - 2 := by
  have h1 := lenIdx_succ I hℓ
  have h2 := I.rkP_succ_le hℓ
  omega

/-- an almost sure statement on the labels of all earlier laws -/
theorem ae_map_mixEarlier_iff {ν : Measure (unitAreaLocus A)}
    {lab : unitAreaLocus A → Measure (unitAreaLocus A)} (hlab : Measurable lab)
    {P : Measure (unitAreaLocus A) → Prop} :
    (∀ᵐ η ∂((mixEarlier ν).map lab), P η) ↔
      ∀ j : ℕ, ∀ᵐ η ∂((ν.map fun y => SL2.aSL (-(j : ℝ)) • y).map lab), P η := by
  rw [mixEarlier, Measure.map_sum hlab.aemeasurable, Measure.ae_sum_iff]
  refine forall_congr' fun j => ?_
  rw [Measure.map_smul _ hlab.aemeasurable, Measure.ae_ennreal_smul_measure_iff
    (ne_of_gt (ENNReal.pow_pos (by simp) _))]

variable {ν : Measure (unitAreaLocus A)} [IsProbabilityMeasure ν]
  {lab : unitAreaLocus A → Measure (unitAreaLocus A)}

/-- the labelling disintegrates every earlier law -/
theorem bind_earlier (hU : ∀ s : ℝ, ν.map (fun y => SL2.uSL s • y) = ν)
    (hlabE : ∀ j : ℕ, IsLabelling (ν.map fun y => SL2.aSL (-(j : ℝ)) • y) lab) (j : ℕ) :
    (ν.map fun y => SL2.aSL (-(j : ℝ)) • y) = (ν.map fun y => SL2.aSL (-(j : ℝ)) • y).bind lab := by
  have := Labels.polishSpace_unitAreaLocus (g := g) (κ := κ) (A := A)
  have : IsProbabilityMeasure (ν.map fun y : unitAreaLocus A => SL2.aSL (-(j : ℝ)) • y) :=
    ⟨by rw [Measure.map_apply (continuous_const_smul _).measurable MeasurableSet.univ,
      preimage_univ, measure_univ]⟩
  exact (labelData_of_isLabelling _ (fun s => BackwardMoments.map_uSL_bwd ν hU j s) lab
    (hlabE j)).bind

/-- an almost sure statement for every earlier law holds almost surely for almost every label of
every earlier law -/
theorem ae_ae_mixEarlier (hU : ∀ s : ℝ, ν.map (fun y => SL2.uSL s • y) = ν)
    (hlabE : ∀ j : ℕ, IsLabelling (ν.map fun y => SL2.aSL (-(j : ℝ)) • y) lab)
    {P : unitAreaLocus A → Prop}
    (h : ∀ j : ℕ, ∀ᵐ x ∂(ν.map fun y => SL2.aSL (-(j : ℝ)) • y), P x) :
    ∀ᵐ z ∂(mixEarlier ν), ∀ᵐ x ∂(lab z), P x :=
  ae_mixEarlier_iff.2 fun j => ae_ae_of_bind _ lab (hlabE j).1 (bind_earlier hU hlabE j) (h j)

variable (I7 : Sec7Inputs I.G) (GD : GeomData I) (FI : FlatInputs I.G)
  (Fl : ∀ k, k ≤ I.G.V.N - 2 → Cover.FlatBundle FI 0 → Cover.FlatBundle.bSub FI k)
  (Kc : ℕ → Set (unitAreaLocus A)) (Γm Γp : ℕ → ℝ) {s ℓ : ℕ}

omit [IsProbabilityMeasure ν] in
/-- data at the labels of every visit are data at the labels of `ν` (the visit `j = 0`) -/
theorem posStageData_zero (hlab : Measurable lab)
    {Dl : Lbl I → I.CoordData (s + ℓ) (I.G.V.r - s)}
    (h : Top38D.PosStageData FI Fl Kc Γm Γp (mixEarlier ν) lab s ℓ Dl) :
    Top38D.PosStageData FI Fl Kc Γm Γp ν lab s ℓ Dl := by
  have h0 := (ae_map_mixEarlier_iff hlab).1 h 0
  have e : (ν.map fun y : unitAreaLocus A => SL2.aSL (-((0 : ℕ) : ℝ)) • y) = ν := by
    simp [SL2.aSL_zero]
  rw [e] at h0
  exact h0

/-- **The premise `SecVolE` of the mixed clause from the inputs of the top theorem**
(`secVolE_stage`): the almost sure statements at the labels of every visit come from the same
statements for the earlier laws (`EarlierLaws.ae_yperp_earlier`, `ae_good_earlier`,
`Sat8Rel.ae_complete_earlier`, the third part of `FlagE`) and from tightness along a subsequence at
every earlier law (`EarlierLaws.thm18Hyps_earlier`). -/
theorem secVolE_top [𝔐.CoverFacts] (hg : 2 ≤ g) (hκ : ∀ i, 1 ≤ κ i) (x₀ : unitAreaLocus A)
    (hμ : IsAffineInvariantMeasure (abelianPeriodDim g m) A μ)
    (herg : ErgodicSMul SL(2, ℝ) (unitAreaLocus A) μ)
    (hsupp : μ.support = closure (MulAction.orbit SL(2, ℝ) x₀))
    (hdich : BackwardMoments.SupportDichotomy g κ A 𝔐 x₀)
    (huniq : BackwardMoments.AffineUnique g κ A x₀ μ)
    (hlen : ∀ x : unitAreaLocus A, ∀ r ∈ Icc (0 : ℝ) 1,
      Real.exp (-1) * 𝔐.sys (x : X) ≤ 𝔐.sys ((SL2.aSL (-r) • x : unitAreaLocus A) : X))
    (hmb : MultBranchInLoci 𝔐 x₀ I.G) (O : ∀ b, 2 * b ≤ I.G.V.N - 2 → OseledetsInput I b)
    (hrow : ∀ q : I.G.Mt, I.G.harmQ q (I.G.dev q).2 ≤ 1)
    (hdeck : I.G.DeckPermutesComponents) (hRd : FlagFlow.DiagCharts I FI Fl Kc Γm Γp)
    (hgap : ∀ i ≤ (I.G.V.N - 2) / 2, Γm i + Γp i < 2 * (I.Λ i + 1))
    (hνM : ν (closure (MulAction.orbit SL(2, ℝ) x₀))ᶜ = 0)
    (hU : ∀ s : ℝ, ν.map (fun y => SL2.uSL s • y) = ν)
    (hsys : ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ j : ℕ,
      ∫⁻ y, 𝔐.sysInv (3 / 2) y ∂(ν.map fun y => SL2.aSL (-(j : ℝ)) • y) ≤ C)
    (hheight : ∀ N ∈ 𝔐.excludedLoci x₀, ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ j : ℕ,
      ∫⁻ y, 𝔐.height hg hκ N y ∂(ν.map fun y => SL2.aSL (-(j : ℝ)) • y) ≤ C)
    (hgoodν : ∀ᵐ x ∂ν, x ∈ I.G.good)
    (hνC : ∀ᵐ x ∂ν, ∀ q : I.G.Mt, I.G.pr q = x → I.G.comp q ∈ I.G.completeC)
    (hlab : IsLabelling ν lab)
    (hlabE : ∀ j : ℕ, IsLabelling (ν.map fun y => SL2.aSL (-(j : ℝ)) • y) lab)
    (hRν : ∀ j : ℕ, ∀ᵐ x ∂(ν.map fun y => SL2.aSL (-(j : ℝ)) • y),
      I.RdGood FI Fl (I.Gd57 FI Kc Γm Γp Fl) x)
    (hℓ : ℓ < (I.G.V.N - 2) / 2) (Pc : PCoord I (Lbl I) (s + ℓ) (I.G.V.r - s))
    (hPc : Top38D.PosStageData FI Fl Kc Γm Γp (mixEarlier ν) lab s ℓ Pc.D)
    (Bq : Lbl I → Matrix (Fin (I.G.V.r - s)) (Fin (I.G.V.r - s - 1)) ℝ)
    (S : Set (Measure (unitAreaLocus A)))
    (hS' : S ⊆ {η | MixStage FI Fl Kc Γm Γp η (Pc.D η)}) :
    SecVolE I7 GD FI Fl Kc Γm Γp ν lab Pc Bq S := by
  refine secVolE_stage I7 GD FI Fl Kc Γm Γp hdeck hRd (fun h => ?_) hgap hℓ ν lab hlab hlabE Pc hPc
    Bq S hS'
    (ae_ae_mixEarlier hU hlabE hRν) (ae_ae_mixEarlier hU hlabE (ae_complete_earlier ν hνC))
    (ae_ae_mixEarlier hU hlabE fun j => EarlierLaws.ae_yperp_earlier I FI hg hκ x₀ hμ herg hsupp
      hdich huniq
      hlen hmb O hrow ν hνM hU hsys hheight j)
    (ae_ae_mixEarlier hU hlabE fun j => EarlierLaws.ae_good_earlier I ν hgoodν _)
    (ae_mixEarlier_iff.2 fun j => ?_)
  · have := herg.toSMulInvariantMeasure
    exact (measurePreserving_smul h μ).map_eq
  · have : IsProbabilityMeasure (ν.map fun y : unitAreaLocus A => SL2.aSL (-(j : ℝ)) • y) :=
      ⟨by rw [Measure.map_apply (continuous_const_smul _).measurable MeasurableSet.univ,
        preimage_univ, measure_univ]⟩
    obtain ⟨-, h2, -, h4⟩ := EarlierLaws.thm18Hyps_earlier I hg hκ x₀ hsupp ν hνM hU hsys hheight j
    exact ae_label_subseq_tight hg hκ 𝔐 x₀ _ h2 lab (hlabE j) h4

end Sat10Mix
end RationalBilliards
