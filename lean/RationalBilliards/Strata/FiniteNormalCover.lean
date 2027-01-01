/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Strata.C25_Components
import RationalBilliards.Strata.LevelGroup
import RationalBilliards.MarkedCover.IsomorphismsLinear

/-!
# The constructed components are finite normal covers

Paper v14, tex 752–756, 985–990.  `Cp C x₀` is a component of the space of translation structures
with a level structure of level three.  The transformations of the space by diffeomorphisms of the
surface (`Dif.pbS`) that preserve the component act on its unit area locus.

* `deckGroup`: the group of the permutations of the unit area locus that are given by such
  transformations;
* `finite_deckGroup`: it is finite (a transformation depends on a matrix over `ℤ/3` only);
* **`coverGeom_cp`**: `Sat19Com.CoverGeom₁` holds for the surface model of the component: the
  transformations are continuous and their orbits are the isomorphism classes of surfaces.

So the finite normal level cover of Theorem 1.10 is a theorem for the constructed spaces.
No `sorry`, no axiom.
-/

open Set Filter Topology Metric MeasureTheory Dynamics
open scoped Manifold MatrixGroups ENNReal

namespace RationalBilliards
namespace Sat19

open Sec13 Sat12Com Sat13

set_option linter.unusedSectionVars false

variable {S₀ : Type} [TopologicalSpace S₀] [T2Space S₀] [CompactSpace S₀] [ConnectedSpace S₀]
  [bc : ChartedSpace ℂ S₀] [IsManifold 𝓘(ℝ, ℂ) ((⊤ : ℕ∞) : WithTop ℕ∞) S₀] {m : ℕ}
  {p₀ : Fin m → S₀} {κ : Fin m → ℕ}

/-- the area is the same -/
lemma Dif.ar_pbS (hinj : Function.Injective p₀) {f : S₀ ≃ₜ S₀} (h : Dif p₀ f) (x : Sp p₀ κ) :
    ar (h.pbS hinj x) = ar x := by
  obtain ⟨a, rfl⟩ := mkS_surj x
  rw [Dif.pbS_mk, ar_mk, ar_mk]
  have h1 := flatArea_affine (h.aff_pb hinj a)
  simp only [Matrix.det_one, abs_one, ENNReal.ofReal_one, one_mul] at h1
  rw [h1]

section Deck

variable {d : ℕ} {γ : Fin d → ℝ → S₀} {θ : Fin d → FF S₀} (C : Coord p₀ γ θ) (x₀ : Sp p₀ κ)

/-- the point of the space of a point of the unit area locus -/
abbrev lpt (x : unitAreaLocus (cpAr C x₀)) : Sp p₀ κ := x.1.1

lemma lpt_inj {x y : unitAreaLocus (cpAr C x₀)} (h : lpt C x₀ x = lpt C x₀ y) : x = y :=
  Subtype.ext (Subtype.ext h)

/-- (D) **the deck group**: the permutations of the unit area locus of the component that are given
by diffeomorphisms of the surface -/
def deckGroup : Subgroup (Equiv.Perm (unitAreaLocus (cpAr C x₀))) where
  carrier := {φ | ∃ (f : S₀ ≃ₜ S₀) (h : Dif p₀ f), ∀ x, lpt C x₀ (φ x) = h.pbS C.inj (lpt C x₀ x)}
  one_mem' := ⟨_, Dif.refl, fun x => (Dif.refl.pbS_id C.inj _).symm⟩
  mul_mem' := by
    rintro φ ψ ⟨f, h, hf⟩ ⟨g, h', hg⟩
    refine ⟨_, h.trans h', fun x => ?_⟩
    exact (hf (ψ x)).trans ((congrArg _ (hg x)).trans (Dif.pbS_comp C.inj h h' _).symm)
  inv_mem' := by
    rintro φ ⟨f, h, hf⟩
    refine ⟨_, h.symm, fun x => ?_⟩
    have h1 := hf (φ⁻¹ x)
    rw [show φ (φ⁻¹ x) = x from φ.apply_symm_apply x] at h1
    rw [h1, Dif.pbS_symm]

/-- **the deck group is finite** -/
theorem finite_deckGroup : Finite (deckGroup C x₀) := by
  choose f h hf using fun φ : deckGroup C x₀ => φ.2
  let M : deckGroup C x₀ → Fin d → Fin d → ZMod 3 := fun φ i j => ((Mt γ θ (f φ) i j : ℤ) : ZMod 3)
  refine Finite.of_injective M fun φ ψ hφψ => ?_
  have h2 : Dv 3 (Mt γ θ (f φ) - Mt γ θ (f ψ)) := fun i j => by
    rw [Matrix.sub_apply]
    exact (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ 3).1 (congrFun (congrFun hφψ i) j).symm
  refine Subtype.ext (Equiv.ext fun x => lpt_inj C x₀ ?_)
  rw [hf φ x, hf ψ x, Dif.pbS_congr C (h φ) (h ψ) h2]

/-- a transformation that maps one point of the component into it preserves it -/
lemma pbS_mem {f : S₀ ≃ₜ S₀} (h : Dif p₀ f) {x : Sp p₀ κ} (hx : x ∈ connectedComponent x₀)
    (hy : h.pbS C.inj x ∈ connectedComponent x₀) {z : Sp p₀ κ} (hz : z ∈ connectedComponent x₀) :
    h.pbS C.inj z ∈ connectedComponent x₀ := by
  have h1 : IsPreconnected (h.pbS C.inj '' connectedComponent x₀) :=
    isPreconnected_connectedComponent.image _ (h.continuous_pbS C.inj).continuousOn
  have h2 := h1.subset_connectedComponent (mem_image_of_mem _ hx) (mem_image_of_mem _ hz)
  rw [connectedComponent_eq hy]; exact h2

/-- (D) the permutation given by a diffeomorphism that preserves the component -/
noncomputable def deckOf {f : S₀ ≃ₜ S₀} (h : Dif p₀ f)
    (h1 : ∀ z ∈ connectedComponent x₀, h.pbS C.inj z ∈ connectedComponent x₀)
    (h2 : ∀ z ∈ connectedComponent x₀, h.symm.pbS C.inj z ∈ connectedComponent x₀) :
    Equiv.Perm (unitAreaLocus (cpAr C x₀)) where
  toFun x := ⟨⟨h.pbS C.inj x.1.1, h1 _ x.1.2⟩, (h.ar_pbS C.inj _).trans x.2⟩
  invFun x := ⟨⟨h.symm.pbS C.inj x.1.1, h2 _ x.1.2⟩, (h.symm.ar_pbS C.inj _).trans x.2⟩
  left_inv _ := lpt_inj C x₀ (h.pbS_symm C.inj _)
  right_inv _ := lpt_inj C x₀ (h.pbS_symm' C.inj _)

/-- **the orbits are the isomorphism classes** -/
theorem deck_iff (x y : unitAreaLocus (cpAr C x₀)) :
    (cpRep C x₀ x.1).IsMarkedDiffeoEquiv (cpRep C x₀ y.1) ↔
      ∃ φ : deckGroup C x₀, φ.1 x = y := by
  have hx := cpRep_spec C x₀ x.1
  have hy := cpRep_spec C x₀ y.1
  constructor
  · intro hxy
    obtain ⟨g, hg⟩ := IsAffineHomeo.of_markedDiffeo hxy
    have h := dif_of_aff (aff_symm hg)
    have h1 : h.pbS C.inj x.1.1 = y.1.1 := by
      rw [← hx, ← hy]; exact exists_dif C.inj (aff_symm hg)
    have h1' : h.symm.pbS C.inj y.1.1 = x.1.1 := by rw [← h1, Dif.pbS_symm]
    refine ⟨⟨deckOf C x₀ h
      (fun z hz => pbS_mem C x₀ h x.1.2 (by rw [h1]; exact y.1.2) hz)
      (fun z hz => pbS_mem C x₀ h.symm y.1.2 (by rw [h1']; exact x.1.2) hz), _, h, fun z => rfl⟩,
      lpt_inj C x₀ h1⟩
  · rintro ⟨⟨φ, f, h, hf⟩, rfl⟩
    have h1 := hf x
    obtain ⟨g, hg⟩ := h.equiv_pbS C.inj (a := cpRep C x₀ x.1) (b := cpRep C x₀ (φ x).1) (by
      rw [hx, hy]; exact h1)
    exact (aff_symm hg).isMarkedDiffeoEquiv

lemma continuous_deck (φ : deckGroup C x₀) : Continuous φ.1 := by
  obtain ⟨φ, f, h, hf⟩ := φ
  refine Continuous.subtype_mk (f := fun x => (φ x).1) (Continuous.subtype_mk
    (f := fun x => lpt C x₀ (φ x)) ?_ _) _
  rw [show (fun x => lpt C x₀ (φ x)) = fun x => h.pbS C.inj (lpt C x₀ x) from funext hf]
  exact (h.continuous_pbS C.inj).comp ((continuous_pt C x₀).comp continuous_subtypeVal)

end Deck

variable {g : ℕ} {γ : Fin (abelianPeriodDim g m) → ℝ → S₀} {θ : Fin (abelianPeriodDim g m) → FF S₀}

/-- **the level cover of the paper exists for the constructed spaces**: `CoverGeom₁` is a theorem
for the surface model of a component -/
noncomputable def coverGeom_cp (hadm : IsAdmissibleAbelianStratum g κ) (C : Coord p₀ γ θ)
    (x₀ : Sp p₀ κ) [IsAbelianStratum g κ (cpAr C x₀)] {h2 : 2 * g ≤ abelianPeriodDim g m}
    {e₀ : OpenPartialHomeomorph (Sp p₀ κ) (Fin (abelianPeriodDim g m) → ℂ)} (he₀ : IsPC γ θ e₀)
    (hx₀ : x₀ ∈ e₀.source) (hr : Rb g h2 e₀) :
    Sat19Com.CoverGeom₁ (cpModel hadm C x₀ he₀ hx₀ hr) :=
  have := finite_deckGroup C x₀
  { Γ := deckGroup C x₀
    instFintype := Fintype.ofFinite _
    continuous_deck := continuous_deck C x₀
    equiv_iff := deck_iff C x₀ }

end Sat19
end RationalBilliards
