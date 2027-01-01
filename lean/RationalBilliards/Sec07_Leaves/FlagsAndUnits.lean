/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec07_Leaves.L716_PerUnit

/-!
# The flags of the stages and the unit data of Lemma 7.16

`FlagE`: the canonical flags of Proposition 5.3 (i), (ii) for `ν` and all earlier laws (tex
1708–1731); `DeckFrameAt`, `UnitInputs`: the action of a deck map on the frames at a centre, and
the unit of the stage line at a label, as Lemma 7.16 uses them (tex 2634–2657).
-/

open MeasureTheory Filter Topology Set Matrix
open scoped ENNReal NNReal MatrixGroups

namespace RationalBilliards
namespace Thm18

open Dynamics Moduli Centered LabelMeas Units2 SectionToBox StratumDisc2 DiscreteAssembly
open StratumCharts StratumInputs

/-! ## 1. Flags canonical for every earlier law; per-unit inputs of Lemma 7.16 -/

section Defs

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ} [hS : IsAbelianStratum g κ A]
  {𝔐 : SurfaceModel g κ A} {μ : Measure (unitAreaLocus A)}

/-- **(D) The flags of the stages** (Proposition 5.3 (i)–(ii), tex 1708–1731; Lemma 5.6 "Uniformly
in `j`", tex 1856–1860; Lemma 5.7, conull set): a flag `Fl` canonical for `ν` and for every
earlier law `(a_{-j})_* ν`, with the reading predicate of Lemma 5.7 almost surely under each of
them.  Such a flag exists under the hypotheses of Theorem 1.10 and `L57Est` at the earlier laws
(`EarlierLaws.exists_flag_rdGood_earlier`); the paper's `F_i` is one pointwise object, canonical
for all these laws at once ("The flags at negative times are the flat transports of these flags",
tex 1730–1731). -/
def FlagE (I : StratumInputs 𝔐 μ) (FI : FlatInputs I.G) (ν : Measure (unitAreaLocus A))
    (Kc : ℕ → Set (unitAreaLocus A)) (Γm Γp : ℕ → ℝ)
    (Fl : ∀ k, k ≤ I.G.V.N - 2 → Cover.FlatBundle FI 0 → Cover.FlatBundle.bSub FI k) : Prop :=
  I.IsCanonFlag FI ν Fl ∧
    (∀ j : ℕ, I.IsCanonFlag FI (ν.map fun y => SL2.aSL (-(j : ℝ)) • y) Fl) ∧
    ∀ j : ℕ, ∀ᵐ x ∂(ν.map fun y => SL2.aSL (-(j : ℝ)) • y), I.RdGood FI Fl (I.Gd57 FI Kc Γm Γp Fl) x

/-- **The deck relation at a center, per unit** (input `hfd` of
`EquivStageClass.ae_Mmes_eq_zero_perUnit`, with the finiteness of the leaf factor): the deck matrix
`ρ_γ` carries the stage subspace `W(p)` into `W(γp)` and the frame vector `e_p` to `λ e_{γp}`
modulo `W(γp)` (`ShortDirBoxes.FrameDeck`: deck equivariance of the stage subspaces, Lemma 5.7 and
the flag, tex 2470–2471, 2623), and the larger-coset leaf at `γ p` is a finite positive multiple of
the leaf at `p` pushed by a change of coordinates whose scalar part is the same `λ` ("equivariance
of the coordinates and of the disintegrations", tex 2623, 2532–2560, 2700–2702).  No relation of
the stage *direction* (`csc`) across deck maps is asked. -/
def DeckFrameAt {I : StratumInputs 𝔐 μ} {dw dq : ℕ} (D : I.CoordData dw dq)
    (η : Measure (unitAreaLocus A)) (γ : I.G.Γ) (p : I.G.Mt) : Prop :=
  ∃ lam : ℝ, lam ≠ 0 ∧ ShortDirBoxes.FrameDeck D p γ lam ∧
    ∃ (r : ℝ≥0∞) (N₁ : Ew dw ≃ₗ[ℝ] Ew dw) (N₂ : Tq dq →ₗ[ℝ] Ew dw), r ≠ 0 ∧ r ≠ ∞ ∧
      D.θc η (γ • p) = r • (D.θc η p).map (fun z => (N₁ z.1 + N₂ z.2, dilS lam z.2))

/-- **(D) The per-unit facts of the stage line at a label** (the (D) inputs `he`, `hcsc`, `hWF`,
`hW`, `hnd` of `EquivStageClass.ae_Mmes_eq_zero_perUnit`): the stage direction `e` is measurable
on components; its scalar coordinate `csc e` in the coordinates (7.3) is a.e. measurable; the
subspace `W = span(y, A)` of the coordinate data is read by a measurable frame `WF` of the
component ("All these parallel spaces are fixed on the component, since we include `y`", tex
2470–2471; `EquivStageClass.WFeq`); and `e ∉ W` at the complete centers ("`W⁺ = W + ℝ e`", tex
2466–2467). -/
def UnitInputs (I : StratumInputs 𝔐 μ) {dw dq : ℕ} (D : I.CoordData dw dq)
    (η : Measure (unitAreaLocus A)) (e : I.G.Cmp → Fin (I.G.V.dV - 1) → ℝ) : Prop :=
  Measurable e ∧ AEMeasurable (D.csc e) (I.G.lift η) ∧
    (∃ (k : ℕ) (WF : I.G.Cmp → Matrix (Fin I.G.V.dV) (Fin k) ℝ), Measurable WF ∧
      ∀ᵐ p ∂(I.G.lift η), EquivStageClass.WFeq D WF p) ∧
    ∀ᵐ p ∂(I.G.lift η), I.G.comp p ∈ I.G.completeC → D.csc e p ≠ 0

end Defs

end Thm18
end RationalBilliards

open MeasureTheory Filter Topology Set Matrix
open scoped ENNReal NNReal MatrixGroups BoundedContinuousFunction
