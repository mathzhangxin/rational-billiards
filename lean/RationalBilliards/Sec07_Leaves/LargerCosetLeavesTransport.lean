/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec07_Leaves.LeafTransport
import RationalBilliards.Sec07_Leaves.TransportRule
import RationalBilliards.Sec07_Leaves.CanonicalProjections

/-!
# The transport of the leaves of the larger cosets of the mixed case

Lemma 7.9 for the leaves over the larger cosets: at almost every earlier point the leaf is carried
by `a_t` to a positive multiple of the leaf at the terminal point (`MixedLeaf.ae_hleaf_qcP`), and
the labels of the two ends of a retained pair correspond (`MixedLeaf.ae_hlab_of_isLabelling`).
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups Matrix

namespace RationalBilliards
namespace MixedLeaf

open Dynamics Moduli Thm18 Thm18.GeomCoords Thm18.StratumInputs Thm18.CanonData

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)} {𝔐 : SurfaceModel g κ A}
  {I : StratumInputs 𝔐 μ} {Pf : I.G.Mt → Matrix (Fin I.G.V.dV) (Fin I.G.V.dV) ℝ}

/-- **The input `hleaf` of the transport rule at almost every earlier point, for the joint leaves
over the index `qcP Pf`.** Hypotheses: `I7` (G), `GD` (G), `hdeck` (G), `hPm`, `hPc` (D: `Pf`
measurable and constant on components); `hlab`: the terminal label is the image of the earlier
label under `a_t` ("At earlier integer times the same identity follows by the linear push-forward
on each coset", tex 2609–2610); `hcompl`, `hPidem`, `hPeq` (D): the facts on `Pf` at the terminal
label that give the deck action on the index. Conclusion ("equivariance of the coordinates and of
the disintegrations", tex 2621–2622): for almost every `q` of the lift of the earlier label, `lcJ
η_Y (qcP Pf (γ a_t q)) = r • (lcJ η_e (qcP Pf q)).map (γ a_t ·)`, `0 < r < ∞`. -/
theorem ae_hleaf_qcP [MeasurableSpace.CountablyGenerated (I.G.Cmp × (Fin I.G.V.dV → ℝ))]
    [MeasurableEq (I.G.Cmp × (Fin I.G.V.dV → ℝ))]
    (I7 : Sec7Inputs I.G) (GD : GeomData I) (hdeck : I.G.DeckPermutesComponents)
    (hPm : Measurable Pf) (hPc : ∀ q q', I.G.comp q = I.G.comp q' → Pf q = Pf q')
    (ηe ηY : Measure (unitAreaLocus A)) [IsFiniteMeasure ηe] [IsFiniteMeasure ηY]
    (γ : I.G.Γ) (t : ℝ) (hlab : ηe.map (fun x => SL2.aSL t • x) = ηY)
    (hcompl : ∀ᵐ p ∂(I.G.lift ηY), I.G.comp p ∈ I.G.completeC)
    (hPidem : ∀ᵐ p ∂(I.G.lift ηY), Pf (Z0 I p) * Pf (Z0 I p) = Pf (Z0 I p))
    (hPeq : ∀ γ : I.G.Γ, ∀ᵐ p ∂(I.G.lift ηY), ∀ v, Pf (Z0 I p) *ᵥ v = 0 →
      Pf (Z0 I (γ • p)) *ᵥ I.G.ρ γ v = 0) :
    ∀ᵐ q ∂(I.G.lift ηe), ∃ r : ℝ≥0∞, r ≠ 0 ∧ r ≠ ∞ ∧
      lcJ I I7 (measurable_qcP hPm) ηY (qcP Pf (γ • SL2.aSL t • q)) =
        r • (lcJ I I7 (measurable_qcP hPm) ηe (qcP Pf q)).map fun q => γ • SL2.aSL t • q := by
  have hdk := Top36.ae_qcP_deckD Pf GD hdeck hPm hPc ηY hcompl hPidem hPeq γ
  have ha : Measurable fun q : I.G.Mt => SL2.aSL t • q :=
    I.G.act_cont.measurable.comp (measurable_const.prodMk measurable_id)
  have hTφ : ∀ᵐ q ∂(I.G.lift ηe), qcP Pf (γ • SL2.aSL t • q) =
      Top36.τdD Pf GD hdeck hPm γ (qcP Pf q) := by
    rw [← hlab, I.G.lift_map_smul] at hdk
    refine (ae_of_ae_map ha.aemeasurable hdk).mono fun q hq => ?_
    rw [hq, MixedTransport.qcP_aSL]
  refine ae_hleaf_lcJ I7 (measurable_qcP hPm) ηe ηY γ t (c := 1) ENNReal.one_ne_top
    (by rw [one_smul]; exact map_lift_of_label γ t hlab)
    (Top36.τdD Pf GD hdeck hPm γ).measurable (Top36.τdD Pf GD hdeck hPm γ).symm.measurable hTφ
    (hTφ.mono fun q hq => ?_)
  rw [hq, MeasurableEquiv.symm_apply_apply]

/-- **The labels of the two ends of a retained pair** (the hypothesis `hlab` of `ae_hleaf_qcP`):
if `lab` labels `ν` **and the earlier law** `(a_{-t})_* ν` (Definition 2.4), then for
`ν`-almost every `ω` the label read at the earlier point `a_{-t} ω` is carried by `a_t` to the
label of `ω`.  (From `BoxFlow.isLabelling_map_iff`: a labelling of the earlier law agrees almost
everywhere with the transported labelling.)  The second hypothesis is **not** a consequence of
the first: `IsLabelling ν lab` constrains `lab` only `ν`-almost everywhere, and `(a_{-t})_* ν`
may be singular to `ν`. -/
theorem ae_hlab_of_isLabelling {Z : Type*} [TopologicalSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    [TopologicalSpace.PseudoMetrizableSpace Z] [MulAction SL(2, ℝ) Z] [ContinuousSMul SL(2, ℝ) Z]
    {ν : Measure Z} {lab : Z → Measure Z} (h₀ : IsLabelling ν lab) (t : ℝ)
    (ht : IsLabelling (ν.map fun y => SL2.aSL (-t) • y) lab) :
    ∀ᵐ ω ∂ν, (lab (SL2.aSL (-t) • ω)).map (fun x => SL2.aSL t • x) = lab ω := by
  have hm : ∀ g : SL(2, ℝ), Measurable fun y : Z => g • y :=
    fun g => (continuous_const_smul g).measurable
  have h1 := (BoxFlow.isLabelling_map_iff (-t) h₀ ht.1).1 ht
  have h2 := ae_of_ae_map (hm _).aemeasurable h1
  filter_upwards [h2] with ω hω
  have e1 : SL2.aSL (- -t) • SL2.aSL (-t) • ω = ω := by
    rw [smul_smul, SL2.aSL_mul, neg_neg, add_neg_cancel, SL2.aSL_zero, one_smul]
  have e2 : ((fun x : Z => SL2.aSL t • x) ∘ fun y : Z => SL2.aSL (-t) • y) = id := by
    funext x
    simp only [Function.comp_apply, id_eq]
    rw [smul_smul, SL2.aSL_mul, add_neg_cancel, SL2.aSL_zero, one_smul]
  rw [hω, e1, Measure.map_map (hm _) (hm _), e2, Measure.map_id]

end MixedLeaf
end RationalBilliards
