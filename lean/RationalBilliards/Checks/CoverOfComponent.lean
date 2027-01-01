/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec01_Theorems.SurfacesInStrata

/-!
# Check: the level cover is a cover of a whole component of the stratum

Paper v14, tex 219–222, 266–268, 752–756.  No theorem of the project depends on this file.

The space of a point `P : StratumPt g κ` is "a finite level cover of a component of the stratum".
In the construction (`Strata/C07_Space.lean`, `Strata/C25_Components.lean`) it is a connected
component of

  `Sp p₀ κ`: the translation structures on a smooth surface `S₀` with the marked points `p₀` and the
  orders `κ`, up to the isomorphisms that fix the marked points and act trivially on
  `H₁(S₀, Σ; ℤ/3)`, with the final topology for the continuous families of structures.

The stratum itself is the quotient by all isomorphisms that fix the marked points one by one:

* `isoS`: this equivalence relation on `Sp p₀ κ`; `isoS_iff`: it is isomorphism of structures;
* **`covers_component`**: the image of a component of `Sp p₀ κ` is a whole component of the
  quotient, not a part of it;
* **`exists_whole_component`**: for a surface `Z` there is a point `P` of a level cover such that
  the surfaces of the points of this cover are exactly the structures in the component of `Z`.

That each isomorphism class is the orbit of a finite group is the field `P.cover₁`.  The structures
compared here live on the smooth surface of `Z`; every compact surface of the same genus is
diffeomorphic to it (classification of surfaces, not used and not proved here).

No `sorry`, no axiom.
-/

open Set Filter Topology MeasureTheory Function Dynamics
open scoped Manifold MatrixGroups ENNReal

namespace RationalBilliards
namespace Chk

open Sat19 Sec13 Sat13 Sat12Com

section Space

variable {S₀ : Type} [TopologicalSpace S₀] [T2Space S₀] [CompactSpace S₀] [ConnectedSpace S₀]
  [bc : ChartedSpace ℂ S₀] [IsManifold 𝓘(ℝ, ℂ) ((⊤ : ℕ∞) : WithTop ℕ∞) S₀] {m : ℕ}
  {p₀ : Fin m → S₀} {κ : Fin m → ℕ}

/-- (D) **isomorphism of the surfaces of two points of `Sp`**, without the level structure: a
diffeomorphism that fixes the marked points pulls one structure back to the other -/
def isoS (hinj : Injective p₀) : Setoid (Sp p₀ κ) where
  r x y := ∃ (f : S₀ ≃ₜ S₀) (h : Dif p₀ f), h.pbS hinj x = y
  iseqv := ⟨fun x => ⟨_, Dif.refl, Dif.refl.pbS_id hinj x⟩,
    fun ⟨f, h, e⟩ => ⟨_, h.symm, by rw [← e, Dif.pbS_symm]⟩,
    fun ⟨f, h, e⟩ ⟨g, h', e'⟩ => ⟨_, h'.trans h, by rw [Dif.pbS_comp hinj h' h, e, e']⟩⟩

/-- two structures are related exactly when they are isomorphic as marked translation surfaces -/
theorem isoS_iff (hinj : Injective p₀) (a b : TranslationStructure S₀ p₀ κ) :
    (isoS hinj).r (mkS a) (mkS b) ↔ a.IsMarkedDiffeoEquiv b := by
  constructor
  · rintro ⟨f, h, e⟩
    obtain ⟨g, hg⟩ := h.equiv_pbS hinj e.symm
    exact (aff_symm hg).isMarkedDiffeoEquiv
  · intro hab
    obtain ⟨g, hg⟩ := IsAffineHomeo.of_markedDiffeo hab
    exact ⟨_, dif_of_aff (aff_symm hg), exists_dif hinj (aff_symm hg)⟩

/-- **a component of the level cover covers a whole component of the stratum**: if the class of `y`
is in the component of the class of `x₀` in the quotient of `Sp p₀ κ` by isomorphism, then `y` is
isomorphic to a point of the component of `x₀` in `Sp p₀ κ` -/
theorem covers_component {d : ℕ} {γ : Fin d → ℝ → S₀} {θ : Fin d → FF S₀} (C : Coord p₀ γ θ)
    (x₀ y : Sp p₀ κ)
    (hy : Quotient.mk (isoS C.inj) y ∈ connectedComponent (Quotient.mk (isoS C.inj) x₀)) :
    ∃ x : Cp C x₀, (isoS C.inj).r x.1 y := by
  let sat : Set (Sp p₀ κ) := {y | ∃ x ∈ connectedComponent x₀, (isoS C.inj).r x y}
  have ho : IsOpen sat := isOpen_iff_mem_nhds.2 fun y ⟨x, hx, f, h, e⟩ => by
    have h1 : IsOpen (h.symm.pbS C.inj ⁻¹' connectedComponent x₀) :=
      (isOpen_cp C x₀).preimage (h.symm.continuous_pbS C.inj)
    filter_upwards [h1.mem_nhds (show h.symm.pbS C.inj y ∈ _ by rw [← e, Dif.pbS_symm]; exact hx)]
      with z hz
    exact ⟨_, hz, f, h, h.pbS_symm' C.inj z⟩
  have hc : IsClosed sat := isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 fun z hz => by
    filter_upwards [(isOpen_cp C z).mem_nhds mem_connectedComponent] with w hw
    rintro ⟨x, hx, f, h, e⟩
    refine hz ⟨_, ?_, f, h, h.pbS_symm' C.inj z⟩
    have h1 : h.symm.pbS C.inj w ∈ connectedComponent x₀ := by rw [← e, Dif.pbS_symm]; exact hx
    have h2 : IsPreconnected (h.symm.pbS C.inj '' connectedComponent z) :=
      isPreconnected_connectedComponent.image _ (h.symm.continuous_pbS C.inj).continuousOn
    have h3 := h2.subset_connectedComponent (mem_image_of_mem _ hw)
      (mem_image_of_mem _ mem_connectedComponent)
    rwa [← connectedComponent_eq h1] at h3)
  let Q : Set (Quotient (isoS C.inj)) :=
    {q | ∃ x ∈ connectedComponent x₀, Quotient.mk (isoS C.inj) x = q}
  have hpre : Quotient.mk (isoS C.inj) ⁻¹' Q = sat := by
    ext z; exact exists_congr fun x => and_congr_right fun _ => Quotient.eq (r := isoS C.inj)
  have hQ : IsClopen Q := by
    have hq : IsQuotientMap (Quotient.mk (isoS (κ := κ) C.inj)) := isQuotientMap_quot_mk
    exact ⟨hq.isClosed_preimage.1 (hpre ▸ hc), hq.isOpen_preimage.1 (hpre ▸ ho)⟩
  obtain ⟨x, hx, e⟩ := hQ.connectedComponent_subset ⟨x₀, mem_connectedComponent, rfl⟩ hy
  exact ⟨⟨x, hx⟩, Quotient.exact e⟩

end Space

/-- **the points of the cover are the whole component** (tex 219–222, 752–756).  For every marked
translation surface `Z` of area one there is a point `P` of a finite level cover with `P.IsPt Z`,
such that a structure `β` of area one on the smooth surface of `Z`, with the same marked points and
orders, is the surface of a point of the cover exactly when its class is in the connected component
of the class of `Z` in the space of structures modulo isomorphism. -/
theorem exists_whole_component (Z : MarkedSurface) : ∃ (g : ℕ) (P : StratumPt g Z.κ), P.IsPt Z ∧
    ∀ β : TranslationStructure Z.T₀ Z.q₀ Z.κ, flatArea β = 1 →
      ((∃ x : unitAreaLocus P.A, Realizes P.𝔐 (x : P.X) β) ↔
        Quotient.mk (isoS Z.inj) (mkS β) ∈
          connectedComponent (Quotient.mk (isoS Z.inj) (mkS Z.β))) := by
  obtain ⟨g, ⟨D⟩⟩ := exists_periodData Z
  have hS := Sat20.isAbelianStratum_cp' D.adm D.C D.x₀ D.he₀ D.hx₀ D.hr
  let z : Cp D.C D.x₀ := ⟨mkS Z.β, D.mem⟩
  have hz : cpAr D.C D.x₀ z = 1 := by
    change ar (mkS Z.β) = 1
    rw [ar_mk, Z.area, ENNReal.toReal_one]
  let P : StratumPt g Z.κ :=
    { X := Cp D.C D.x₀
      A := cpAr D.C D.x₀
      𝔐 := cpModel D.adm D.C D.x₀ D.he₀ D.hx₀ D.hr
      x := ⟨z, hz⟩
      cover₁ := coverGeom_cp D.adm D.C D.x₀ D.he₀ D.hx₀ D.hr }
  -- a point realizes a structure when the classes agree
  have key : ∀ (x : Cp D.C D.x₀) (β : TranslationStructure Z.T₀ Z.q₀ Z.κ),
      Realizes P.𝔐 x β ↔ (isoS Z.inj).r x.1 (mkS β) := fun x β => by
    have h1 : (isoS Z.inj).r x.1 (mkS β) ↔ (cpRep D.C D.x₀ x).IsMarkedDiffeoEquiv β := by
      rw [← isoS_iff Z.inj, cpRep_spec]
    rw [h1]
    constructor
    · rintro ⟨Φ, a1, a2, a3, a4⟩
      have h : IsAffineHomeo (cpRep D.C D.x₀ x) β 1 Φ :=
        ⟨a1, a2, a3, fun y hy v => by rw [Matrix.one_mulVec]; exact a4 y hy v⟩
      exact h.isMarkedDiffeoEquiv
    · exact fun h =>
        realizes_of_equiv (𝔐 := cpModel D.adm D.C D.x₀ D.he₀ D.hx₀ D.hr) (z := x) h
  have hq : Continuous (Quotient.mk (isoS (κ := Z.κ) Z.inj)) := continuous_quot_mk
  -- the component of the level cover maps into the component
  have hcomp : ∀ x : Cp D.C D.x₀, Quotient.mk (isoS Z.inj) x.1 ∈
      connectedComponent (Quotient.mk (isoS Z.inj) D.x₀) := fun x =>
    (isPreconnected_connectedComponent.image _ hq.continuousOn).subset_connectedComponent
      (mem_image_of_mem _ mem_connectedComponent) (mem_image_of_mem _ x.2)
  refine ⟨g, P, (key z Z.β).2 ((isoS Z.inj).refl _), fun β hβ => ?_⟩
  rw [← connectedComponent_eq (hcomp z)]
  constructor
  · rintro ⟨x, hx⟩
    have h1 : Quotient.mk (isoS Z.inj) x.1.1 = Quotient.mk (isoS Z.inj) (mkS β) :=
      Quotient.sound ((key x.1 β).1 hx)
    rw [← h1]; exact hcomp x.1
  · intro h
    obtain ⟨x, f, hf, e⟩ := covers_component D.C D.x₀ (mkS β) h
    have h2 : cpAr D.C D.x₀ x = 1 := by
      change ar x.1 = 1
      rw [← hf.ar_pbS Z.inj, e, ar_mk, hβ, ENNReal.toReal_one]
    exact ⟨⟨x, h2⟩, (key x β).2 ⟨f, hf, e⟩⟩

end Chk
end RationalBilliards
