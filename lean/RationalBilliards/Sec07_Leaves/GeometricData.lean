/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec07_Leaves.L716_OneBox

/-!
# The geometric data of the marked cover that no stage enters

`Thm18.GeomData I`: the facts about the marked cover from which the experiment of each stage is
built and which are not already in `Cover` or `StratumInputs`. They are constructed for the marked
cover of an orbit closure (`Sat9Top.geomData`).
-/

open MeasureTheory Filter Topology Set Matrix Module
open scoped ENNReal NNReal MatrixGroups

namespace RationalBilliards
namespace Thm18

open Dynamics Moduli Centered LabelMeas SectionToBox DiscreteAssembly

section GeomStratumDef

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ} [hS : IsAbelianStratum g κ A]
  {μ : Measure (unitAreaLocus A)} {𝔐 : SurfaceModel g κ A}

/-- **The stage-independent geometric data of the construction of the experiment.**  Every field
is a statement about the marked cover `I.G` of the support of `μ` (its flat charts `Φ`, developing
map `dev`, projection `pr`, marked section `sec`, components `Cmp`); none mentions a measure `ν`,
a labelling, a stage set, a stage subspace or a coordinate frame.  Classes: (G) geometric input,
(D) part of the choice of the objects of the cover.

*Degeneracy argument* (why no field can carry a stage conclusion): the structure has no binder
of type `Measure (unitAreaLocus A)` other than the fixed `μ`, no labelling and no set of labels;
each field holds for the flat structure of any affine invariant manifold with a marked cover
chosen as in the paper (§7.1, §8.2), independently of which backward limit `ν` is considered.
The stage conclusions ("`ν (lab⁻¹ S) = 0`") are statements about `ν`, so they cannot follow from
these fields alone.

Fields:
* `jointΦ` (D/G): the flat charts are jointly measurable in the component and the first-row
  coordinate. The coordinates of §7 are "`a_h H_{tv+z+Mu} Z_0`" (tex 2680–2683), read at a
  measurable family of centers; this needs `(b, w) ↦ Φ_b w` measurable, a property of the choice of
  the parametrizations `Φ_b` (tex 2184–2190: "a connected marked covering with globally defined
  period rows").
* `stdCmp` (D/G): the component space is standard Borel (components of the second-row fibers are
  parametrized by the second row and a countable marking; needed for measurable selections and for
  the Lusin–Souslin inverse of `jointΦ`).
* `sec_bdd` (D/G): the marked section maps compact sets of the support into compact sets of the
  cover: "A finite family suffices on the retained compact sets, using frame patches of compact
  closure" (tex 2954–2955); "Statements in a particular box use the unique marked lift of that box"
  (tex 2524). It holds for the section chosen in a locally finite fundamental domain
  (`FlatInputs.proper`, `Sheets717.ProperModDeck` give the compact sets meeting every fiber).
* `inner, outer, hinF, hinC, hout, hio, hcov, s, hsm, hspr, hsimg, hsbd` (G): a countable system of
  boxes covering the support, with marked local sections: "Cover a compact set of sufficiently high
  earlier mass by finitely many inner boxes" (tex 2638–2640); "Use a small ball of inner centers …
  Use a still larger region for the outer sections" (tex 2946–2952). These are the facts of the
  boxes of Lemma 7.16 and of the patches of §8.2 that no stage enters.
* `δ, hδ, hmargin` (G): one first-row margin per box, in developed coordinates: a point of the
  marked lift of an inner box translated inside its flat leaf by a first-row vector of developed
  size `≤ δ_i` stays in the marked lift of the outer box: "translate by `δ` times the …
  representative of the unit class … This stays in the outer chart" (tex 2645–2647); "The entire
  closed cube has a fixed margin inside the chart" (tex 2943–2944). The time-`j`, direction-`e`
  margins follow by flat transport (`Cover.flat_transport`), which scales first-row displacements
  by `e^{-j}`. -/
structure GeomData (I : StratumInputs 𝔐 μ) where
  /-- (D/G) joint measurability of the flat charts (tex 2680–2683, 2184–2190) -/
  jointΦ : Measurable fun q : I.G.Cmp × (Fin (I.G.V.dV - 1) → ℝ) => I.G.Φ q.1 q.2
  /-- (D/G) the component space is standard Borel -/
  stdCmp : StandardBorelSpace I.G.Cmp
  /-- (D/G) the marked section is bounded on compact sets (tex 2954–2955, 2524) -/
  sec_bdd : ∀ C : Set (unitAreaLocus A), IsCompact C → ∃ L : Set I.G.Mt, IsCompact L ∧
    ∀ x ∈ C, x ∈ μ.support → I.G.sec x ∈ L
  /-- (G) inner boxes (tex 2638–2640, 2946–2952) -/
  inner : ℕ → Set (unitAreaLocus A)
  /-- (G) outer boxes -/
  outer : ℕ → Set (unitAreaLocus A)
  /-- (G) the inner boxes are measurable and cover the support, finitely many on each compact set
  ("Cover a compact set of sufficiently high earlier mass by finitely many inner boxes", tex
  2638–2640).  Not asked relatively open in the support: a box is the image of one marked sheet,
  and the support may have several branches at a point (tex 1008–1012); relatively open boxes with
  the margin `hmargin` would exclude crossings of complete branches. -/
  hinF : Box716.FinCover μ.support inner
  /-- (G) inner boxes have compact closure ("frame patches of compact closure", tex 2955) -/
  hinC : ∀ i, IsCompact (closure (inner i))
  /-- (G) outer boxes are measurable -/
  hout : ∀ i, MeasurableSet (outer i)
  /-- (G) inner boxes lie in their outer boxes -/
  hio : ∀ i, inner i ⊆ outer i
  /-- (G) the inner boxes cover the support -/
  hcov : μ.support ⊆ ⋃ i, inner i
  /-- (G) the marked lift of each outer box ("the unique marked lift of that box", tex 2524) -/
  s : ℕ → unitAreaLocus A → I.G.Mt
  /-- (G) the marked lifts are measurable -/
  hsm : ∀ i, Measurable (s i)
  /-- (G) the marked lifts are sections of `pr` over the outer box -/
  hspr : ∀ i, ∀ x ∈ outer i, I.G.pr (s i x) = x
  /-- (G) images of measurable sets under a marked lift are measurable -/
  hsimg : ∀ i E, MeasurableSet E → E ⊆ outer i → MeasurableSet (s i '' E)
  /-- (G) the marked lift of an outer box is bounded over compact sets -/
  hsbd : ∀ i, ∀ K : Set (unitAreaLocus A), IsCompact K → ∃ L : Set I.G.Mt, IsCompact L ∧
    ∀ x ∈ K ∩ outer i, s i x ∈ L
  /-- (G) one margin per box -/
  δ : ℕ → ℝ
  /-- (G) the margins are positive -/
  hδ : ∀ i, 0 < δ i
  /-- (G) **the first-row margin** (tex 2645–2647, 2943–2944): within the flat leaf `Φ_b` through
  the marked lift of a point of an inner box, every first-row displacement of developed size
  `≤ δ_i` stays in the marked lift of the outer box -/
  hmargin : ∀ i, ∀ x ∈ inner i, ∀ b ∈ I.G.completeC, ∀ w, I.G.Φ b w = s i x →
    ∀ v : Fin (I.G.V.dV - 1) → ℝ,
      ‖(I.G.dev (I.G.Φ b (w + v))).1 - (I.G.dev (s i x)).1‖ ≤ δ i →
        I.G.Φ b (w + v) ∈ s i '' outer i

/-- **The stage-independent geometric hypothesis of Theorem 1.10** (a proposition about
`(𝔐, μ, I)` only): the geometric data of `GeomData` exist. -/
def GeomStratum (I : StratumInputs 𝔐 μ) : Prop := Nonempty (GeomData I)

end GeomStratumDef

end Thm18
end RationalBilliards
