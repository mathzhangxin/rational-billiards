/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.MarkedCover.MarkedCover
import RationalBilliards.Sec07_Leaves.BoxesAndLifts
import RationalBilliards.MarkedCover.DataFromGeometry

/-!
# The data of the marked cover of an orbit closure

`StratumGeom`: the marked cover with its harmonic splitting. From it the frames, the deck action
and the geometric data `GeomData` that all stages use (`Sat9Top.geomStratum`, `Sat9Top.geomData`).
-/

open MeasureTheory Set Filter Topology Matrix
open scoped ENNReal NNReal MatrixGroups

namespace RationalBilliards
namespace Sat9Top

open Dynamics Moduli Thm18 AssemblyLambda

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ} [hS : IsAbelianStratum g κ A]
  {μ : Measure (unitAreaLocus A)}

/-- **The geometric part of the stratum inputs** on the geometry of the marked cover. -/
structure StratumGeom (𝔐 : SurfaceModel g κ A) {μ : Measure (unitAreaLocus A)}
    (hμ : IsAffineInvariantMeasure (abelianPeriodDim g m) A μ) where
  /-- (G) the marked cover (tex 753–812, 985–1012, 1640–1659, 2184–2187); its Hodge frames are
  constructed in `MarkedCover/MarkedCover.lean` -/
  mc : Sat13.MarkedCover (g := g) (κ := κ) μ
  /-- (G) the marking of the surfaces, the Hodge theorem and `Ω` as the intersection form (tex
  774–775, 1645–1649). -/
  harm : Sat18Com.HarmAsk 𝔐 mc.V₀ mc.pr mc.dev
  /-- (D) **a deck transformation is a change of the marking** (`Sat18Com.Marking.DeckMarking`; tex
  782, 986, 2187): the change of marking is a linear map of `H¹(S, Σ; ℝ)` that restricts to the
  deck matrix on `V`, fixes the classes of the full kernel, and preserves the pairing with paths.
  Since `dev_deck`, `ρ_K`, `ρ_symp`, `hodge_deck`, `hs_deck`, fields of the marked cover before,
  are theorems (`MarkedCover/CoverFromPeriods.lean`), and so are `dev_smul` and `hodge_rot`, without
  this field -/
  deck : harm.DeckMarking mc.ρ

variable {hμ : IsAffineInvariantMeasure (abelianPeriodDim g m) A μ}

/-- the same geometry with the section of the constructed cover chosen for the law `ν` of the
terminal points (tex 2926–2955) -/
noncomputable def StratumGeom.forLaw {𝔐 : SurfaceModel g κ A} (C : StratumGeom 𝔐 hμ)
    (ν : Measure (unitAreaLocus A)) : StratumGeom 𝔐 hμ where
  mc := { C.mc with reg := ν }
  harm := C.harm
  deck := C.deck

/-- the marked cover with its Hodge frames -/
noncomputable def StratumGeom.G {𝔐 : SurfaceModel g κ A} (C : StratumGeom 𝔐 hμ) :
    CoverCore (g := g) (κ := κ) μ := C.mc.toCoverCore C.harm C.deck hμ

/-- the harmonic splitting, for the constructed cover -/
noncomputable def StratumGeom.per {𝔐 : SurfaceModel g κ A} (C : StratumGeom 𝔐 hμ) :
    Sat11Top.HarmPeriods 𝔐 C.G.toCover := C.mc.harm C.harm

/-- **Lemma 5.2, estimate (5.2)** (tex 1654–1658), proved
(`Sat11Top.HarmPeriods.shear`, tex 1687–1694) -/
theorem StratumGeom.shear {𝔐 : SurfaceModel g κ A} (C : StratumGeom 𝔐 hμ) :
    ∃ Cs : ℝ, ∀ (h : SL(2, ℝ)) (p : C.G.Mt) (a : Fin C.G.V.N → ℝ),
    ((C.G.hs p - C.G.hs (h • p)) *ᵥ a) ⬝ᵥ ((C.G.hs p - C.G.hs (h • p)) *ᵥ a) *
        (rsys 𝔐 (C.G.pr p) * rsys 𝔐 (C.G.pr (h • p)) ^ 2) ^ 2 ≤
      (Cs * entrySum h.val * (rsys 𝔐 (C.G.pr p) + rsys 𝔐 (C.G.pr (h • p)))) ^ 2 *
        (a ⬝ᵥ (C.G.hodgeG p *ᵥ a)) :=
  C.per.shear

/-- the stratum core of the constructed cover -/
noncomputable def StratumGeom.toCore {𝔐 : SurfaceModel g κ A} (C : StratumGeom 𝔐 hμ) :
    Sat7.StratumCore 𝔐 μ where
  G := C.G.toCover
  shear := C.shear

/-- the choice of the section does not enter `Sat7.ProperMod` -/
theorem StratumGeom.properMod_forLaw {𝔐 : SurfaceModel g κ A} (C : StratumGeom 𝔐 hμ)
    (ν : Measure (unitAreaLocus A)) (h : Sat7.ProperMod C.G.toCover) :
    Sat7.ProperMod (C.forLaw ν).G.toCover := by
  unfold Sat7.ProperMod at h ⊢
  exact h

/-- **`GeomData` for the constructed cover** -/
theorem geomStratum {𝔐 : SurfaceModel g κ A} (I : StratumInputs 𝔐 μ)
    (G : CoverCore (g := g) (κ := κ) μ) (hI : I.G = G.toCover) (hG : Sat7.ProperMod G.toCover) :
    GeomStratum I := by
  obtain ⟨GI, kzI, Λ, hΛ, rates, hull, shear, co, Rc, lR⟩ := I
  subst hI
  exact Sat6.geomStratum_of_cover _ (Sat8.sec7Inputs G.toCover G.stdCmp)
    (Sat8.flatInputs G.toCover hG) G.measurable_joint_Φ G.stdCmp (G.sec_bdd hG)

/-- **`GeomData` for the constructed cover**, chosen -/
noncomputable def geomData {𝔐 : SurfaceModel g κ A} (I : StratumInputs 𝔐 μ)
    (G : CoverCore (g := g) (κ := κ) μ) (hI : I.G = G.toCover) (hG : Sat7.ProperMod G.toCover) :
    GeomData I := (geomStratum I G hI hG).some

end Sat9Top
end RationalBilliards
