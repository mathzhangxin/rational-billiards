/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Strata.C14_MovedStructures

/-!
# The level group acts on the constructed space

`Sp p₀ κ` is the space of the translation structures on `S₀` up to isomorphisms that are trivial on
`H₁(S₀, Σ; ℤ/3)` (`Strata/C07_Space.lean`).  A `C¹` diffeomorphism `f` of `S₀` that fixes the marked
points (`Dif`) acts on the space by the pull-back of structures (`Dif.pbS`):

* `Dif.pbS_mk`, `Dif.pbS_comp`, `Dif.pbS_id`: it is a right action;
* `Dif.continuous_pbS`: by homeomorphisms;
* `Dif.pbS_congr`: it depends only on the matrix of `f` on `H₁(S₀, Σ; ℤ)` modulo three, so only
  finitely many transformations occur (tex 752–756: "a finite manifold cover");
* `exists_dif`: two points of the space are the same surface if and only if one of these
  transformations maps one to the other (tex 985–990: the cover is normal).

No `sorry`, no axiom.
-/

open Set Filter Topology Metric MeasureTheory Dynamics
open scoped Manifold

namespace RationalBilliards
namespace Sat19

open Sec13 Sat12Com

set_option linter.unusedSectionVars false

variable {S₀ : Type} [TopologicalSpace S₀] [T2Space S₀] [CompactSpace S₀] [ConnectedSpace S₀]
  [bc : ChartedSpace ℂ S₀] [IsManifold 𝓘(ℝ, ℂ) ((⊤ : ℕ∞) : WithTop ℕ∞) S₀] {m : ℕ}
  {p₀ : Fin m → S₀} {κ : Fin m → ℕ} {a b c : TranslationStructure S₀ p₀ κ}

/-- (D) a `C¹` diffeomorphism that fixes the marked points -/
structure Dif (p₀ : Fin m → S₀) (f : S₀ ≃ₜ S₀) : Prop where
  c1 : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 f
  c1_symm : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 f.symm
  fix : ∀ i, f (p₀ i) = p₀ i

lemma dif_of_aff {f : S₀ ≃ₜ S₀} (h : IsAffineHomeo a b 1 f) : Dif p₀ f :=
  ⟨(aff_c1 h).1, (aff_c1 (aff_symm h)).1, h.map_marked⟩

namespace Dif

variable {f g : S₀ ≃ₜ S₀}

lemma refl : Dif p₀ (Homeomorph.refl S₀) := ⟨contMDiff_id, contMDiff_id, fun _ => rfl⟩

lemma symm (h : Dif p₀ f) : Dif p₀ f.symm :=
  ⟨h.c1_symm, h.c1, fun i => by rw [Homeomorph.symm_apply_eq, h.fix]⟩

lemma trans (h : Dif p₀ f) (h' : Dif p₀ g) : Dif p₀ (f.trans g) :=
  ⟨h'.c1.comp h.c1, h.c1_symm.comp h'.c1_symm, fun i => by
    rw [Homeomorph.trans_apply, h.fix, h'.fix]⟩

variable (hinj : Function.Injective p₀)

/-- (D) the pull-back of a structure -/
noncomputable def pb (h : Dif p₀ f) (a : TranslationStructure S₀ p₀ κ) :
    TranslationStructure S₀ p₀ κ := (exists_pul hinj a h.c1 h.c1_symm h.fix).choose

lemma cv_pb (h : Dif p₀ f) (a : TranslationStructure S₀ p₀ κ) :
    cv (h.pb hinj a) = pul f (cv a) := (exists_pul hinj a h.c1 h.c1_symm h.fix).choose_spec

/-- `f` is an isomorphism of the pull-back with the structure -/
lemma aff_pb (h : Dif p₀ f) (a : TranslationStructure S₀ p₀ κ) :
    IsAffineHomeo (h.pb hinj a) a 1 f :=
  aff_of_pul h.c1 h.c1_symm h.fix (h.cv_pb hinj a).symm

/-- the subgroup of the maps that respect the level structure is normal -/
lemma isoL_pb (h : Dif p₀ f) (hab : IsoL a b) : IsoL (h.pb hinj a) (h.pb hinj b) := by
  obtain ⟨g, hg, hgL⟩ := hab
  have h1 := h.aff_pb hinj a
  have h2 := aff_symm (h.aff_pb hinj b)
  refine ⟨(f.trans g).trans f.symm, aff_trans (aff_trans h1 hg) h2, fun ξ hξ δ hδ => ?_⟩
  have hfδ := hδ.comp h1
  obtain ⟨n, hn⟩ := hgL _ (hξ.pul h2) _ hfδ
  rw [fP_pul (aff_c1 h2).1 (hfδ.comp hg).1, fP_pul (aff_c1 h2).1 hfδ.1] at hn
  simp only [Homeomorph.symm_apply_apply] at hn
  exact ⟨n, hn⟩

/-- (D) **the transformation of the space** by the pull-back along `f` -/
noncomputable def pbS (h : Dif p₀ f) : Sp p₀ κ → Sp p₀ κ :=
  Quotient.map (h.pb hinj) fun _ _ hab => h.isoL_pb hinj hab

lemma pbS_mk (h : Dif p₀ f) (a : TranslationStructure S₀ p₀ κ) :
    h.pbS hinj (mkS a) = mkS (h.pb hinj a) := rfl

lemma pbS_id (h : Dif p₀ (Homeomorph.refl S₀)) (x : Sp p₀ κ) : h.pbS hinj x = x := by
  obtain ⟨a, rfl⟩ := mkS_surj x
  rw [pbS_mk]
  exact mkS_eq.2 ⟨_, h.aff_pb hinj a, Lev.id⟩

lemma pbS_comp (h : Dif p₀ f) (h' : Dif p₀ g) (x : Sp p₀ κ) :
    (h.trans h').pbS hinj x = h.pbS hinj (h'.pbS hinj x) := by
  obtain ⟨a, rfl⟩ := mkS_surj x
  rw [pbS_mk, pbS_mk, pbS_mk]
  have h1 := aff_trans (h.aff_pb hinj (h'.pb hinj a)) (h'.aff_pb hinj a)
  exact mkS_eq.2 ((Iso₀.of_cv (((h.trans h').cv_pb hinj a).trans (aff_c1 h1).2)).isoL hinj)

lemma pbS_symm (h : Dif p₀ f) (x : Sp p₀ κ) : h.symm.pbS hinj (h.pbS hinj x) = x := by
  rw [← pbS_comp]
  obtain ⟨a, rfl⟩ := mkS_surj x
  rw [pbS_mk]
  refine mkS_eq.2 ((Iso₀.of_cv ?_).isoL hinj)
  rw [cv_pb]
  have h1 := aff_trans (aff_symm (h.aff_pb hinj a)) (h.aff_pb hinj a)
  exact (aff_c1 h1).2

lemma pbS_symm' (h : Dif p₀ f) (x : Sp p₀ κ) : h.pbS hinj (h.symm.pbS hinj x) = x :=
  h.symm.pbS_symm hinj x

/-- **the transformations are continuous** -/
theorem continuous_pbS (h : Dif p₀ f) : Continuous (h.pbS hinj : Sp p₀ κ → Sp p₀ κ) := by
  refine continuous_def.2 fun U hU T _ _ β hβ => ?_
  have h1 : TranslationStructure.IsContinuousFamily fun t => h.pb hinj (β t) :=
    family_of_conv fun t t₀ ht =>
      conv_pul h.c1 (fun n => h.cv_pb hinj _) (h.cv_pb hinj _) (Conv.of_family hβ ht)
  exact hU T _ h1

variable {d : ℕ} {γ : Fin d → ℝ → S₀} {θ : Fin d → FF S₀}

/-- **the transformation depends only on the matrix modulo three** -/
theorem pbS_congr (C : Coord p₀ γ θ) (h : Dif p₀ f) (h' : Dif p₀ g)
    (hfg : Dv 3 (Mt γ θ f - Mt γ θ g)) (x : Sp p₀ κ) : h.pbS C.inj x = h'.pbS C.inj x := by
  obtain ⟨a, rfl⟩ := mkS_surj x
  have h1 := h.aff_pb C.inj a
  have h2 := h'.aff_pb C.inj a
  rw [pbS_mk, pbS_mk]
  exact mkS_eq.2 ⟨_, aff_trans h1 (aff_symm h2), C.lev_of_mt (aff_trans h1 (aff_symm h2))
    (C.dv_mt h1 h2 hfg)⟩

/-- the surface does not change -/
lemma equiv_pbS (h : Dif p₀ f) (hb : mkS b = h.pbS hinj (mkS a)) :
    ∃ g : S₀ ≃ₜ S₀, IsAffineHomeo b a 1 g := by
  obtain ⟨g, hg, -⟩ := mkS_eq.1 hb
  exact ⟨_, aff_trans hg (h.aff_pb hinj a)⟩

end Dif

/-- **isomorphic surfaces differ by one of the transformations** -/
theorem exists_dif (hinj : Function.Injective p₀) {f : S₀ ≃ₜ S₀} (hf : IsAffineHomeo b a 1 f) :
    (dif_of_aff hf).pbS hinj (mkS a) = mkS b := by
  rw [Dif.pbS_mk]
  exact mkS_eq.2 ((Iso₀.of_cv (((dif_of_aff hf).cv_pb hinj a).trans (aff_c1 hf).2)).isoL hinj)

end Sat19
end RationalBilliards
