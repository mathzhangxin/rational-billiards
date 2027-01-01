/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Strata.C13_CountableBase

/-!
# Construction of a stratum, 14: moved structures; finite fibres and path lifting

* `exists_of_charts`: a field of linear maps with local primitives `e ^ (k + 1)` is the form of a
  translation structure (the argument of `Sat18TopAdd.exists_add`);
* `exists_pul`: a structure can be pulled back by a `C¹` diffeomorphism that fixes the marked
  points; `exists_scale`: it can be multiplied by a complex number that is not zero;
* **`finite_fibre`**: finitely many points of `Sp` have isomorphic surfaces (the clause of
  `surfaceModel` on finite fibres);
* **`path_lifting`**: the clause of `surfaceModel` on path lifting.

No `sorry`, no axiom.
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

/-- (D) a chart at `x` in which the form is `d (e ^ (k + 1))` -/
def Nc (p₀ : Fin m → S₀) (κ : Fin m → ℕ) (ω : FF S₀) (x : S₀) (e : OpenPartialHomeomorph S₀ ℂ) :
    Prop :=
  x ∈ e.source ∧ e x = 0 ∧ (∀ y ∈ e.source, HD (fun y => e y ^ (ordFun p₀ κ x + 1)) (ω y) y) ∧
    ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 e x ∧ ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 e.symm (0 : ℂ)

/-- **a form with such charts is the form of a structure** -/
theorem exists_of_charts (hinj : Function.Injective p₀) {ω : FF S₀} (h : ∀ x, ∃ e, Nc p₀ κ ω x e) :
    ∃ b : TranslationStructure S₀ p₀ κ, cv b = ω := by
  choose e he1 he2 he3 he4 he5 using h
  let H : ConeAtlas S₀ :=
    { chart := e
      deg := fun x => ordFun p₀ κ x + 1
      deg_ne := fun x => Nat.succ_ne_zero _
      mem := he1
      centre := he2
      compat := fun x y w hx hy => const_of_hd (η := ω)
        (by filter_upwards [(e x).open_source.mem_nhds hx] with z hz using he3 x z hz)
        (by filter_upwards [(e y).open_source.mem_nhds hy] with z hz using he3 y z hz) }
  let b : TranslationStructure S₀ p₀ κ := H.structureOn hinj
    (fun i => congrArg (· + 1) (ordFun_marked hinj i))
    (fun x hx => congrArg (· + 1) (ordFun_unmarked hx)) he4 he5
  refine ⟨b, funext fun x => ContinuousLinearMap.ext fun v => ?_⟩
  have hz : e x ∈ atlas ℂ (Cx b) := mem_range_self (f := H.chart) x
  have h1 := Cx.cov_coeff (α := b) (z := e x) hz (y := x) (he1 x) v
  have h2 : (Cx.om b).coeff (e x) (Cx.Z b (e x) x) = H.deg x * (e x x) ^ (H.deg x - 1) :=
    H.coeff_form x ((e x).map_source (he1 x))
  have h3 := hd_pow (HD.of_contMDiffAt (he4 x)) (H.deg x)
  have h4 := (he3 x x (he1 x)).unique h3
  rw [cv_apply, h1, h2, h4]
  rfl

/-- a structure has such charts -/
lemma exists_nc (hinj : Function.Injective p₀) (a : TranslationStructure S₀ p₀ κ) (x : S₀) :
    ∃ e, Nc p₀ κ (cv a) x e := by
  have h0 : Small a (0 : FF S₀) := fun x v => by
    change ‖(0 : ℂ)‖ ≤ _
    rw [norm_zero]; positivity
  obtain ⟨e, h1, h2, h3, h4⟩ := exists_new_chart hinj a (VF p₀).zero_mem h0 x
  exact ⟨e, h1, h2, by simpa only [add_zero] using h3, h4⟩

/-- **the pull-back of a structure** by a diffeomorphism that fixes the marked points -/
theorem exists_pul (hinj : Function.Injective p₀) (a : TranslationStructure S₀ p₀ κ) {f : S₀ ≃ₜ S₀}
    (h1 : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 f) (h2 : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 f.symm)
    (hp : ∀ i, f (p₀ i) = p₀ i) : ∃ b : TranslationStructure S₀ p₀ κ, cv b = pul f (cv a) := by
  refine exists_of_charts hinj fun x => ?_
  have ho : ordFun p₀ κ (f x) = ordFun p₀ κ x := by
    by_cases hx : x ∈ range p₀
    · obtain ⟨i, rfl⟩ := hx; rw [hp]
    · have hx' : f x ∉ range p₀ := by
        rintro ⟨i, hi⟩; exact hx ⟨i, f.injective ((hp i).trans hi)⟩
      rw [ordFun_unmarked hx, ordFun_unmarked hx']
  obtain ⟨e, e1, e2, e3, e4, e5⟩ := exists_nc hinj a (f x)
  refine ⟨f.toOpenPartialHomeomorph.trans e, ?_, e2, fun y hy => ?_, ?_, ?_⟩
  · rw [OpenPartialHomeomorph.trans_source]; exact ⟨mem_univ _, e1⟩
  · rw [OpenPartialHomeomorph.trans_source] at hy
    rw [← ho]
    exact (e3 (f y) hy.2).comp (HD.of_contMDiffAt (h1 y))
  · exact e4.comp x (h1 x)
  · have h3 : e.symm 0 = f x := by rw [← e2, e.left_inv e1]
    exact (h2 (e.symm 0)).comp (0 : ℂ) e5

/-- **a structure times a number** -/
theorem exists_scale (hinj : Function.Injective p₀) (a : TranslationStructure S₀ p₀ κ) {c : ℂ}
    (hc : c ≠ 0) : ∃ b : TranslationStructure S₀ p₀ κ, cv b = c • cv a := by
  refine exists_of_charts hinj fun x => ?_
  obtain ⟨e, e1, e2, e3, e4, e5⟩ := exists_nc hinj a x
  obtain ⟨u, hu⟩ := IsAlgClosed.exists_pow_nat_eq c (Nat.succ_pos (ordFun p₀ κ x))
  have hu' : u ^ (ordFun p₀ κ x + 1) = c := hu
  have hu0 : u ≠ 0 := by
    rintro rfl; rw [zero_pow (Nat.succ_ne_zero _)] at hu'; exact hc hu'.symm
  let U : ℂ ≃ₜ ℂ := Homeomorph.mulLeft₀ u hu0
  have hU : ContDiff ℝ 1 fun z : ℂ => u * z := contDiff_const.mul contDiff_id
  have hU' : ContDiff ℝ 1 fun z : ℂ => u⁻¹ * z := contDiff_const.mul contDiff_id
  refine ⟨e.trans U.toOpenPartialHomeomorph, ?_, ?_, fun y hy => ?_, ?_, ?_⟩
  · rw [OpenPartialHomeomorph.trans_source]; exact ⟨e1, mem_univ _⟩
  · change u * e x = 0
    rw [e2, mul_zero]
  · rw [OpenPartialHomeomorph.trans_source] at hy
    have h1 := (e3 y hy.1).const_smul c
    refine h1.congr (Eventually.of_forall fun z => ?_)
    change (u * e z) ^ _ = _
    rw [mul_pow, hu']
  · exact hU.contMDiff.contMDiffAt.comp x e4
  · have h1 : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 e.symm (u⁻¹ * 0) := by rwa [mul_zero]
    exact h1.comp (0 : ℂ) hU'.contMDiff.contMDiffAt

variable {d : ℕ} {γ : Fin d → ℝ → S₀} {θ : Fin d → FF S₀}

/-- an isomorphism whose matrix is `1` modulo three respects the level structure -/
lemma Coord.lev_of_mt (C : Coord p₀ γ θ) {g : S₀ ≃ₜ S₀} (hg : IsAffineHomeo a b 1 g)
    (h : Dv 3 (Mt γ θ g - 1)) : Lev p₀ g := by
  intro ξ hξ δ hδ
  choose n hn using h
  choose k hk using (C.expand hδ).1
  choose l hl using fun j => hξ.2 _ (C.gens.adm j)
  have h1 : ∀ i, fP (θ i) (fun t => g (δ t)) = k i + 3 * ∑ j, (k j : ℂ) * n i j := fun i => by
    rw [← fP_pul (aff_c1 hg).1 hδ.1, (C.expand hδ).2 _ ((C.dual.1 i).1.pul (aff_c1 hg).1),
      Finset.mul_sum]
    have h2 : ∀ j, fP (pul g (θ i)) (γ j) = (if i = j then 1 else 0) + 3 * (n i j : ℂ) := by
      intro j
      rw [fP_pul (aff_c1 hg).1 (C.gens.adm j).1, C.mt hg]
      have h3 := hn i j
      rw [Matrix.sub_apply, Matrix.one_apply] at h3
      have h4 : Mt γ θ g i j = (if i = j then 1 else 0) + 3 * n i j := by
        push_cast at h3; linear_combination h3
      rw [h4]; push_cast; rfl
    simp only [h2, hk, mul_add, Finset.sum_add_distrib, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    congr 1
    exact Finset.sum_congr rfl fun j _ => by ring
  refine ⟨∑ i, (∑ j, k j * n i j) * l i, ?_⟩
  rw [(C.expand (hδ.comp hg)).2 _ hξ.1.1, (C.expand hδ).2 _ hξ.1.1]
  simp only [h1, hk, hl]
  push_cast
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- isomorphisms with the same matrix modulo three differ by one that is trivial modulo three -/
lemma Coord.dv_mt (C : Coord p₀ γ θ) {f g : S₀ ≃ₜ S₀} (hf : IsAffineHomeo a c 1 f)
    (hg : IsAffineHomeo b c 1 g) (h : Dv 3 (Mt γ θ f - Mt γ θ g)) :
    Dv 3 (Mt γ θ (f.trans g.symm) - 1) := by
  have h3 := C.mt_comp hf (aff_symm hg)
  have e : (fun x => g.symm (f x)) = (f.trans g.symm : S₀ ≃ₜ S₀) := rfl
  rw [e] at h3
  obtain ⟨Y, hY⟩ := h.exists
  rw [h3, ← (C.mt_inv hg).2, ← mul_sub, hY, Matrix.mul_smul]
  exact dv_smul _ _

/-- **finite fibres**: finitely many points of the space have surfaces isomorphic to a given one -/
theorem finite_fibre (C : Coord p₀ γ θ) (α : Sp p₀ κ → TranslationStructure S₀ p₀ κ)
    (hα : ∀ x, mkS (α x) = x) (q : TranslationStructure S₀ p₀ κ) :
    {x : Sp p₀ κ | (α x).IsMarkedDiffeoEquiv q}.Finite := by
  choose f hf using fun x : {x : Sp p₀ κ | (α x).IsMarkedDiffeoEquiv q} =>
    IsAffineHomeo.of_markedDiffeo x.2
  let M : {x : Sp p₀ κ | (α x).IsMarkedDiffeoEquiv q} → Fin d → Fin d → ZMod 3 :=
    fun x i j => ((Mt γ θ (f x) i j : ℤ) : ZMod 3)
  have hM : Function.Injective M := by
    intro x y hxy
    have h1 := aff_trans (hf x) (aff_symm (hf y))
    have h2 := C.dv_mt (hf x) (hf y) fun i j => by
      rw [Matrix.sub_apply]
      exact (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ 3).1 (congrFun (congrFun hxy i) j).symm
    apply Subtype.ext
    rw [← hα x, ← hα y]
    exact mkS_eq.2 ⟨_, h1, C.lev_of_mt h1 h2⟩
  exact Set.finite_coe_iff.1 (Finite.of_injective M hM)

/-- **path lifting**, the clause of `surfaceModel`: a continuous path of structures that starts at a
surface isomorphic to that of `x₀` comes from a path of the space from `x₀` -/
theorem path_lifting (C : Coord p₀ γ θ) (α : Sp p₀ κ → TranslationStructure S₀ p₀ κ)
    (hα : ∀ x, mkS (α x) = x) (x₀ : Sp p₀ κ) (β : unitInterval → TranslationStructure S₀ p₀ κ)
    (hβ : TranslationStructure.IsContinuousFamily β) (h : (β 0).IsMarkedDiffeoEquiv (α x₀)) :
    ∃ c : unitInterval → Sp p₀ κ, Continuous c ∧ c 0 = x₀ ∧
      ∀ t : unitInterval, (α (c t)).IsMarkedDiffeoEquiv (β t) := by
  obtain ⟨f', hf'⟩ := IsAffineHomeo.of_markedDiffeo h
  have hf := aff_symm hf'
  set f := f'.symm
  choose b hb using fun t => exists_pul C.inj (β t) (aff_c1 hf).1 (aff_c1 (aff_symm hf)).1
    hf.map_marked
  have hbβ : ∀ t, IsAffineHomeo (b t) (β t) 1 f := fun t =>
    aff_of_pul (aff_c1 hf).1 (aff_c1 (aff_symm hf)).1 hf.map_marked (hb t).symm
  have hfam : TranslationStructure.IsContinuousFamily b := family_of_conv fun t t₀ ht =>
    conv_pul (aff_c1 hf).1 (fun n => hb _) (hb _) (Conv.of_family hβ ht)
  refine ⟨fun t => mkS (b t), continuous_family hfam, ?_, fun t => ?_⟩
  · rw [← hα x₀]
    exact mkS_eq.2 ((Iso₀.of_cv ((hb 0).trans (aff_c1 hf).2)).isoL C.inj)
  · obtain ⟨g, hg, -⟩ := mkS_eq.1 (hα (mkS (b t)))
    exact (aff_trans hg (hbβ t)).isMarkedDiffeoEquiv

end Sat19
end RationalBilliards
