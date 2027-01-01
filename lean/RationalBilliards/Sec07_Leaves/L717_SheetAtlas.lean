/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec07_Leaves.GeometricData
import RationalBilliards.Sec07_Leaves.CommonUnits

/-!
# The sheet atlas of Lemma 7.17

The proof of Lemma 7.17 (tex 2709–2832) uses inner sheets of the marked cover with compact closure,
inside outer sheets on which the projection is injective, with a first-row margin: "some inner
sheet", "the enlarged injective sheet" (tex 2783–2790), "fits in the margin" (tex 2794–2797), "a
finite atlas" (tex 2800). `SheetAtlas` is a countable family of such sheets; it depends on the
cover only (`Sat14.nonempty_sheetAtlas`).
-/

open MeasureTheory Filter Topology Set Matrix Module
open scoped ENNReal NNReal MatrixGroups

namespace RationalBilliards
namespace Thm18
namespace Sheets717Atlas

open Dynamics Moduli

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {𝔐 : SurfaceModel g κ A} {μ : Measure (unitAreaLocus A)}

/-- The points of the marked cover all of whose deck translates lie on complete components.
(`Cover` does not record that deck maps preserve completeness; almost every point of a lifted
label has this property, `ae_deckComplete`.) -/
def deckComplete (G : Cover (g := g) (κ := κ) μ) : Set G.Mt :=
  {p | ∀ γ : G.Γ, G.comp (γ • p) ∈ G.completeC}

lemma mem_deckComplete {G : Cover (g := g) (κ := κ) μ} {p : G.Mt} (hp : p ∈ deckComplete G) :
    G.comp p ∈ G.completeC := by
  have := hp 1
  rwa [one_smul] at this

/-- **Lemma 7.2 almost surely, deck-saturated** (tex 2206–2258): if almost every point of the lift
of `η` lies on a complete component, then almost every point has all its deck translates on
complete components (the deck group is countable and the lift is deck invariant). -/
theorem ae_deckComplete (I : StratumInputs 𝔐 μ) (η : Measure (unitAreaLocus A))
    (hc : ∀ᵐ q ∂(I.G.lift η), I.G.comp q ∈ I.G.completeC) :
    ∀ᵐ q ∂(I.G.lift η), q ∈ deckComplete I.G := by
  have h := ae_all_iff.2 fun γ : I.G.Γ => I.ae_deck_of_ae η γ hc
  filter_upwards [h] with p hp γ using hp γ

/-- **The sheet atlas** (G; tex 2783–2790, 2794–2800, 2809–2816; boxes and margins: tex
2638–2647, 2943–2955).  Stage-free and label-free. -/
structure SheetAtlas (G : Cover (g := g) (κ := κ) μ) where
  /-- the index set of the sheets -/
  ι : Type
  /-- countably many sheets -/
  cι : Countable ι
  /-- inner sheets -/
  In : ι → Set G.Mt
  /-- outer ("enlarged injective") sheets -/
  Out : ι → Set G.Mt
  mIn : ∀ i, MeasurableSet (In i)
  mOut : ∀ i, MeasurableSet (Out i)
  sub : ∀ i, In i ⊆ Out i
  /-- "the enlarged injective sheet" (tex 2789–2790) -/
  inj : ∀ i, InjOn G.pr (Out i)
  /-- "frame patches of compact closure" (tex 2955) -/
  cpt : ∀ i, ∃ L : Set G.Mt, IsCompact L ∧ Out i ⊆ L
  /-- the first-row margin of the sheet -/
  δ : ι → ℝ
  hδ : ∀ i, 0 < δ i
  /-- **the margin** (tex 2645–2647, 2943–2944): a point of the component of a point `x` of the
  inner sheet whose developed first row differs from that of `x` by at most `δ i` lies in the
  outer sheet (asked at points all of whose deck translates lie on complete components) -/
  margin : ∀ i, ∀ x ∈ In i, x ∈ deckComplete G → ∀ q : G.Mt, G.comp q = G.comp x →
    ‖(G.dev q).1 - (G.dev x).1‖ ≤ δ i → q ∈ Out i
  /-- "a finite atlas" (tex 2800), "properness of the finite cover" (tex 2783): the good points of
  a compact subset of the cover lie in finitely many inner sheets -/
  cover : ∀ C : Set G.Mt, IsCompact C → ∃ F : Finset ι, C ∩ G.pr ⁻¹' G.good ⊆ ⋃ i ∈ F, In i

end Sheets717Atlas
end Thm18
end RationalBilliards
