/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Strata.C02_MovingPoints

/-!
# Construction of a stratum, 3: the relative periods determine the surface near a given one

* `Iso₀.refl`, `.symm`, `.trans`: isomorphism by a homeomorphism that acts trivially on the relative
  homology is an equivalence relation;
* **`rigid`**: if `ω_a + ξ₀`, `ω_a + ξ₁` are small changes of `ω_a` (closed forms that vanish near
  the marked points) with the same relative periods, the two structures are isomorphic, by such a
  homeomorphism.  Together with `Sec13.exists_add` (every small change is a structure on the same
  surface) and `Sec13.family` (continuity) this says that the relative periods are local
  coordinates, for changes of this kind.

`Sec13.equiv_of_periods` has the statement for surfaces of a given stratum, from its clause on path
lifting; here no stratum is given.  No `sorry`, no axiom.
-/

open Set Filter Topology Metric MeasureTheory Dynamics
open scoped Manifold

namespace RationalBilliards
namespace Sat19

open Sec13 Sat12Com Sat13

set_option linter.unusedSectionVars false

variable {S₀ : Type} [TopologicalSpace S₀] [T2Space S₀] [CompactSpace S₀] [ConnectedSpace S₀]
  [bc : ChartedSpace ℂ S₀] [IsManifold 𝓘(ℝ, ℂ) ((⊤ : ℕ∞) : WithTop ℕ∞) S₀] {m : ℕ}
  {p₀ : Fin m → S₀} {κ : Fin m → ℕ} {a b c : TranslationStructure S₀ p₀ κ}

/-! ## The equivalence relation -/

lemma Tor.id : Tor p₀ κ fun x => x := fun _ _ _ => rfl

lemma Tor.comp {f : S₀ ≃ₜ S₀} {g : S₀ → S₀} (h : IsAffineHomeo a b 1 f) (hf : Tor p₀ κ f)
    (hg : Tor p₀ κ g) : Tor p₀ κ fun x => g (f x) := fun δ hδ c =>
  (hg _ (hδ.comp h) c).trans (hf δ hδ c)

lemma Tor.symm {g : S₀ ≃ₜ S₀} (h : IsAffineHomeo a b 1 g) (hg : Tor p₀ κ g) :
    Tor p₀ κ g.symm := fun δ hδ c => by
  have h1 := hg _ (hδ.comp (aff_symm h)) c
  simp only [Homeomorph.apply_symm_apply] at h1
  exact h1.symm

lemma Iso₀.refl (a : TranslationStructure S₀ p₀ κ) : Iso₀ a a :=
  ⟨Homeomorph.refl S₀, IsAffineHomeo.refl a, Tor.id⟩

lemma Iso₀.symm (h : Iso₀ a b) : Iso₀ b a := by
  obtain ⟨g, hg, ht⟩ := h
  exact ⟨g.symm, aff_symm hg, ht.symm hg⟩

lemma Iso₀.trans (h : Iso₀ a b) (h' : Iso₀ b c) : Iso₀ a c := by
  obtain ⟨f, hf, ht⟩ := h
  obtain ⟨g, hg, ht'⟩ := h'
  exact ⟨f.trans g, aff_trans hf hg, ht.comp hf ht'⟩

lemma Iso₀.equiv (h : Iso₀ a b) : a.IsMarkedDiffeoEquiv b := by
  obtain ⟨g, hg, -⟩ := h
  exact hg.isMarkedDiffeoEquiv

/-- structures with the same form -/
lemma Iso₀.of_cv (h : cv a = cv b) : Iso₀ a b := by
  refine ⟨Homeomorph.refl S₀, aff_of_pul contMDiff_id contMDiff_id (fun _ => rfl) ?_, Tor.id⟩
  rw [h]
  funext x
  have h1 : dm (Homeomorph.refl S₀) x = ContinuousLinearMap.id ℝ ℂ := (HD.id x).dm_eq
  change (cv b x).comp (dm (Homeomorph.refl S₀) x) = cv b x
  rw [h1, ContinuousLinearMap.comp_id]

/-! ## Rigidity -/

/-- a convex combination of small forms is small -/
lemma Small.segment {ξ₀ ξ₁ : FF S₀} (s₀ : Small a ξ₀) (s₁ : Small a ξ₁) {t : ℝ} (h0 : 0 ≤ t)
    (h1 : t ≤ 1) : Small a (ξ₀ + (t : ℂ) • (ξ₁ + (-1 : ℂ) • ξ₀)) := fun x v => by
  have e : (ξ₀ + (t : ℂ) • (ξ₁ + (-1 : ℂ) • ξ₀)) x v =
      ((1 - t : ℝ) : ℂ) * ξ₀ x v + (t : ℂ) * ξ₁ x v := by
    change ξ₀ x v + (t : ℂ) * (ξ₁ x v + (-1 : ℂ) * ξ₀ x v) = _
    push_cast; ring
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg h0,
    Real.norm_of_nonneg (sub_nonneg.2 h1)]
  have h2 := mul_le_mul_of_nonneg_left (s₀ x v) (sub_nonneg.2 h1)
  have h3 := mul_le_mul_of_nonneg_left (s₁ x v) h0
  linarith

/-- **the relative periods determine a small change of a translation structure**, up to an
isomorphism that acts trivially on the relative homology -/
theorem rigid (hm : 0 < m) (hinj : Function.Injective p₀) {b₀ b₁ : TranslationStructure S₀ p₀ κ}
    {ξ₀ ξ₁ : FF S₀} (h₀ : ξ₀ ∈ VF p₀) (h₁ : ξ₁ ∈ VF p₀) (s₀ : Small a ξ₀) (s₁ : Small a ξ₁)
    (e₀ : cv b₀ = cv a + ξ₀) (e₁ : cv b₁ = cv a + ξ₁)
    (hper : ∀ δ, Adm p₀ δ → fP ξ₀ δ = fP ξ₁ δ) : Iso₀ b₀ b₁ := by
  have hη : ξ₁ + (-1 : ℂ) • ξ₀ ∈ VF p₀ := Submodule.add_mem _ h₁ (Submodule.smul_mem _ _ h₀)
  obtain ⟨h, hh, hdh, hh0⟩ := exists_exact hm a hη fun δ hδ => by
    rw [fP_add h₁.1 (h₀.1.smul _) hδ.1, fP_smul, hper δ hδ]; ring
  have hV : ∀ t : unitInterval, ξ₀ + ((t : ℝ) : ℂ) • (ξ₁ + (-1 : ℂ) • ξ₀) ∈ VF p₀ := fun t =>
    Submodule.add_mem _ h₀ (Submodule.smul_mem _ _ hη)
  choose b hb using fun t : unitInterval =>
    exists_add hinj a (hV t) (Small.segment s₀ s₁ t.2.1 t.2.2)
  have key : ∀ t, ∀ᶠ s in 𝓝 t, Iso₀ (b s) (b t) := fun t => by
    obtain ⟨ε, hε, hmv⟩ := exists_move (b t) hh hh0
    have h1 : ∀ᶠ s : unitInterval in 𝓝 t, |(s : ℝ) - t| < ε := by
      have : Continuous fun s : unitInterval => |(s : ℝ) - t| := by fun_prop
      have h2 := this.tendsto t
      rw [sub_self, abs_zero] at h2
      exact h2.eventually (gt_mem_nhds hε)
    filter_upwards [h1] with s hs
    refine hmv _ hs (b s) ?_
    rw [hb, hb, hdh]
    push_cast
    module
  have h2 := chain (P := fun s t => Iso₀ (b s) (b t)) (fun t => .refl _) (fun _ _ => .symm)
    (fun _ _ _ => .trans) key 0 1
  refine (Iso₀.of_cv ?_).trans (h2.trans (Iso₀.of_cv ?_))
  · rw [hb, e₀, Set.Icc.coe_zero, Complex.ofReal_zero]; module
  · rw [hb, e₁]; simp only [Set.Icc.coe_one, Complex.ofReal_one, one_smul]; module

end Sat19
end RationalBilliards
