/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec09_Counting.EarlierPointsTight
import RationalBilliards.Sec07_Leaves.L717_ProjectAndReturn

/-!
# Properness of the marked cover modulo deck changes, and the plaque charts over compact sets

Let `M̃/Γ` be the orbit space of the marked cover (`OrbitSp`) and `prQ : M̃/Γ → M` the induced map.
The deck group acts properly over compact sets if and only if `prQ` is proper (`OrbitProper`,
`orbitProper_of_properModDeck`). Then every locally bounded plaque atlas has compact charts over
compact sets (`plaqueProper_of_locBdd`). Paper: tex 2783, 2954, 1006–1007, 749–750, 752–755.
-/

open MeasureTheory Filter Topology Set
open scoped MatrixGroups

namespace RationalBilliards
namespace CoverProper

open Dynamics Moduli Thm18

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)}

/-! ## 2. `ProperModDeck` is the properness of the orbit map -/

section Orbit

variable (G : Cover (g := g) (κ := κ) μ)

instance instContinuousConstSMulDeck : ContinuousConstSMul G.Γ G.Mt := ⟨G.deck_cont⟩

/-- The orbit space `M̃/Γ` of the deck group (quotient topology). -/
abbrev OrbitSp : Type := Quotient (MulAction.orbitRel G.Γ G.Mt)

/-- The map `M̃/Γ → M` induced by `pr` (deck changes preserve `pr`). -/
def prQ : OrbitSp G → unitAreaLocus A :=
  Quotient.lift G.pr fun p p' h => by
    obtain ⟨γ, hγ⟩ := (MulAction.orbitRel_apply.1 h)
    rw [← hγ, G.pr_deck]

theorem prQ_mk (p : G.Mt) : prQ G (Quotient.mk _ p) = G.pr p := rfl

theorem continuous_prQ : Continuous (prQ G) :=
  continuous_quot_lift _ G.pr_cont

/-- **(G) The orbit map of the marked cover is proper**: the map `M̃/Γ → M` induced by `pr` has
compact preimages of compact sets.  On the paper's objects `M̃` is "a connected marked covering
with globally defined period rows, for example a universal cover", with deck group `Γ` (tex
2184–2187), so `M̃/Γ` (quotient topology) is the base of this normal covering: the intrinsic
branch, or its finite level cover ("a finite manifold cover of `𝓜` given by a normal torsion-free
level structure", tex 752–755), which is finite, hence proper, over it.  The map to the stratum is
then "the intrinsic immersion", which "is proper [EMM15, Definitions 1.1–1.2]" (tex 1006–1007; "An
affine invariant manifold is the image of a proper immersion of an orbifold into a stratum", tex
749–750), restricted to the closed unit-area loci.  This is "properness of the finite cover" (tex
2783).  It is equivalent to `ProperModDeck G`. -/
def OrbitProper : Prop :=
  ∀ K : Set (unitAreaLocus A), IsCompact K → IsCompact (prQ G ⁻¹' K)

/-- **The converse**: `ProperModDeck G` gives the properness of the orbit map (`prQ` is
continuous and `M` is Hausdorff, so the preimage of `K` is a closed subset of the compact image
of `C`). -/
theorem orbitProper_of_properModDeck (hP : Sheets717.ProperModDeck G) : OrbitProper G := by
  intro K hK
  obtain ⟨C, hC, hCK⟩ := hP K hK
  have hcl : IsClosed (prQ G ⁻¹' K) := hK.isClosed.preimage (continuous_prQ G)
  refine (hC.image (continuous_quotient_mk' (s := MulAction.orbitRel G.Γ G.Mt))).of_isClosed_subset
    hcl ?_
  intro o ho
  induction o using Quotient.inductionOn with
  | h p =>
    obtain ⟨γ, hγ⟩ := hCK p (by rw [← prQ_mk G p]; exact ho)
    refine ⟨γ • p, hγ, ?_⟩
    exact Quotient.sound (MulAction.orbitRel_apply.2 ⟨γ, rfl⟩)

end Orbit

/-! ## 4. `PlaqueProper` from the local boundedness of the plaque reading -/

section Plaque

variable {G : Cover (g := g) (κ := κ) μ} {Wf : G.Cmp → Submodule ℝ (Fin (G.V.dV - 1) → ℝ)}
  {p : ℕ}

/-- **(G) The plaque reading is locally bounded on the cover**: every compact set `C` of `M̃`
has its complete points read into one compact set of plaque data.  Paper: "A finite family
suffices on the retained compact sets, using frame patches of compact closure" (tex 2954–2955),
with the section coordinate `z ∈ I = [0,1)^p` and "The entire closed cube has a fixed margin
inside the chart" (tex 2932–2942).  This is a property of the plaque atlas (the flat charts),
independent of the choice of the section `sec`. -/
def PlaqueLocBdd (P : StratumCharts.PlaqueAtlas G Wf p) : Prop :=
  ∀ C : Set G.Mt, IsCompact C → ∃ K₀ : Set (P.𝒜 × (Fin p → ℝ)), IsCompact K₀ ∧
    ∀ q ∈ C, G.comp q ∈ G.completeC → P.rd q ∈ K₀

/-- **`PlaqueProper` holds for every locally bounded plaque atlas on a cover whose section maps
compact sets into compact sets.** -/
theorem plaqueProper_of_locBdd (P : StratumCharts.PlaqueAtlas G Wf p) (hrd : PlaqueLocBdd P)
    (hsec : ∀ K : Set (unitAreaLocus A), IsCompact K →
      ∃ C : Set G.Mt, IsCompact C ∧ ∀ x ∈ K, x ∈ μ.support → G.sec x ∈ C) :
    DiscreteBuilder.PlaqueProper P := by
  intro K hK
  obtain ⟨C, hC, hCK⟩ := hsec K hK
  obtain ⟨K₀, hK₀, hK₀C⟩ := hrd C hC
  exact ⟨K₀, hK₀, fun x hx hxs hcomp => hK₀C _ (hCK x hx hxs) hcomp⟩

end Plaque

end CoverProper
end RationalBilliards
