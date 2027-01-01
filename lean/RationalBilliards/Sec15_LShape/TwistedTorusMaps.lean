/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Strata.E5_Tiling
import RationalBilliards.Strata.C17_NearIdentity
import RationalBilliards.Sec13_MarkedPoints.SameSurfaceNearby

/-!
# Maps to the torus twisted by a linear map

`a` is a translation structure with form `ω`, `L` a real linear map of the plane.

* `punct_const`, `near_const`: functions that are locally constant off a point;
* `TorM a L F`: (D) `F` is the integral of `L ω` modulo `ℤ[i]`; for `L = 1` this is `Sat20.TorMap`;
* **`TorM.push`**: an affine homeomorphism `a → a'` with derivative `B` carries a map twisted by
  `L B` to one twisted by `L`.

No `sorry`, no axiom.
-/

open Set Filter Topology Metric Dynamics Function
open scoped Manifold

namespace RationalBilliards
namespace OneH2

open Sec13 Sat12Com Sat13 Sat19 Sat20

section Punctured

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]

/-- a function that is locally constant near `x`, off `x`, is constant near `x`, off `x` -/
lemma punct_const {E : Type*} {D : S → E} {x : S}
    (h : ∀ᶠ y₀ in 𝓝 x, y₀ ≠ x → ∀ᶠ y in 𝓝 y₀, D y = D y₀) :
    ∃ e, ∀ᶠ y in 𝓝 x, y ≠ x → D y = e := by
  classical
  set c := chartAt ℂ x with hc
  have hx : x ∈ c.source := mem_chart_source ℂ x
  have h1 : Tendsto c.symm (𝓝 (c x)) (𝓝 x) := by
    have := (c.continuousAt_symm (c.map_source hx)).tendsto
    rwa [c.left_inv hx] at this
  obtain ⟨ρ, hρ, hb⟩ := Metric.eventually_nhds_iff_ball.1
    ((h1.eventually h).and (c.open_target.mem_nhds (c.map_source hx)))
  let P : Set ℂ := {z : ℂ | 0 < ‖z‖ ^ 1 ∧ ‖z‖ ^ 1 < ρ}
  have hP : IsPreconnected P := isPreconnected_annulus 0 ρ
  have hPm : ∀ {z : ℂ}, z ∈ P → c x + z ∈ ball (c x) ρ ∧ c.symm (c x + z) ≠ x := fun {z} hz => by
    have h2 : ‖z‖ < ρ := by simpa using hz.2
    have h3 : z ≠ 0 := by
      rintro rfl
      have := hz.1
      simp at this
    have h4 : c x + z ∈ ball (c x) ρ := by simpa [dist_eq_norm] using h2
    refine ⟨h4, fun h5 => h3 ?_⟩
    have h6 := c.right_inv (hb _ h4).2
    rw [h5] at h6
    simpa using h6.symm
  let G : P → E := fun z => D (c.symm (c x + z))
  have hG : IsLocallyConstant G := by
    refine (IsLocallyConstant.iff_eventually_eq G).2 fun z => ?_
    obtain ⟨h2, h3⟩ := hPm z.2
    obtain ⟨h4, h5⟩ := hb _ h2
    have h6 : ContinuousAt (fun z : P => c.symm (c x + z)) z :=
      ContinuousAt.comp (g := c.symm) (f := fun z : P => c x + (z : ℂ)) (c.continuousAt_symm h5)
        (by fun_prop)
    exact h6.tendsto.eventually (h4 h3)
  have hPc : PreconnectedSpace P := Subtype.preconnectedSpace hP
  have h0 : ((ρ / 2 : ℝ) : ℂ) ∈ P := by
    simp only [P, mem_ofPred_eq, pow_one, Complex.norm_real, Real.norm_of_nonneg (half_pos hρ).le]
    exact ⟨half_pos hρ, half_lt_self hρ⟩
  refine ⟨G ⟨_, h0⟩, ?_⟩
  have h7 : ∀ᶠ y in 𝓝 x, c y ∈ ball (c x) ρ :=
    (c.continuousAt hx).eventually (ball_mem_nhds _ hρ)
  filter_upwards [h7, c.open_source.mem_nhds hx] with y a1 a2 a3
  have h8 : c y - c x ∈ P := by
    simp only [P, mem_ofPred_eq, pow_one]
    refine ⟨norm_pos_iff.2 fun h => a3 (c.injOn a2 hx (sub_eq_zero.1 h)), by
      simpa [dist_eq_norm] using a1⟩
  have h9 := hG.apply_eq_of_isPreconnected isPreconnected_univ (mem_univ (⟨_, h8⟩ : P))
    (mem_univ ⟨_, h0⟩)
  rw [← h9]
  change D y = D (c.symm (c x + (c y - c x)))
  rw [add_sub_cancel, c.left_inv a2]

lemma neBot_punct (x : S) : (𝓝[≠] x).NeBot := by
  set c := chartAt ℂ x with hc
  have hx : x ∈ c.source := mem_chart_source ℂ x
  refine ⟨fun h => ?_⟩
  have h1 : ({x} : Set S) ∈ 𝓝 x := by
    have := mem_nhdsWithin_iff_eventually.1 (h ▸ mem_bot : (∅ : Set S) ∈ 𝓝[≠] x)
    filter_upwards [this] with y hy
    by_contra h2
    exact hy h2
  have h2 : Tendsto c.symm (𝓝 (c x)) (𝓝 x) := by
    have := (c.continuousAt_symm (c.map_source hx)).tendsto
    rwa [c.left_inv hx] at this
  have h3 : ({c x} : Set ℂ) ∈ 𝓝 (c x) := by
    filter_upwards [h2 h1, c.open_target.mem_nhds (c.map_source hx)] with w a b
    have a' : c.symm w = x := a
    rw [mem_singleton_iff, ← a', c.right_inv b]
  have h4 : (𝓝[≠] (c x)).NeBot := inferInstance
  refine h4.ne (empty_mem_iff_bot.1 ?_)
  have := inter_mem (mem_nhdsWithin_of_mem_nhds h3 : ({c x} : Set ℂ) ∈ 𝓝[≠] (c x))
    self_mem_nhdsWithin
  rwa [inter_compl_self] at this

/-- the same for a function that is continuous at `x` -/
lemma near_const {E : Type*} [TopologicalSpace E] [T2Space E] {D : S → E} {x : S}
    (hc : ContinuousAt D x)
    (h : ∀ᶠ y₀ in 𝓝 x, y₀ ≠ x → ∀ᶠ y in 𝓝 y₀, D y = D y₀) : ∀ᶠ y in 𝓝 x, D y = D x := by
  have := neBot_punct x
  obtain ⟨e, he⟩ := punct_const h
  have h1 : D x = e := by
    refine tendsto_nhds_unique (hc.tendsto.mono_left (nhdsWithin_le_nhds (s := {x}ᶜ))) ?_
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [mem_nhdsWithin_of_mem_nhds he, self_mem_nhdsWithin] with y a b using (a b).symm
  filter_upwards [he] with y hy
  by_cases h2 : y = x
  · rw [h2]
  · rw [hy h2, h1]

end Punctured

section Twisted

variable {S₀ : Type} [TopologicalSpace S₀] [T2Space S₀] [CompactSpace S₀] [ConnectedSpace S₀]
  [ChartedSpace ℂ S₀] [IsManifold 𝓘(ℝ, ℂ) ((⊤ : ℕ∞) : WithTop ℕ∞) S₀] {m : ℕ}
  {p₀ : Fin m → S₀} {κ : Fin m → ℕ} {a a' : TranslationStructure S₀ p₀ κ} {F : S₀ → T}
  {𝓛 : FlatLoc S₀ (range p₀)}

/-- (D) `F` is the integral of `L ω` modulo `ℤ[i]`, `ω` the form of `a`, `L` a real linear map -/
structure TorM (a : TranslationStructure S₀ p₀ κ) (L : ℂ →L[ℝ] ℂ) (F : S₀ → T) : Prop where
  marked : ∀ i, F (p₀ i) = 0
  loc : ∀ x, ∀ g : S₀ → ℂ, (∀ᶠ y in 𝓝 x, HD g (cv a y) y) →
    ∀ᶠ y in 𝓝 x, F y = F x + q (L (g y - g x))

/-- it is enough to check one primitive at each point -/
lemma loc_of_near {L : ℂ →L[ℝ] ℂ} {x : S₀} (h : ∃ g : S₀ → ℂ, (∀ᶠ y in 𝓝 x, HD g (cv a y) y) ∧
    ∀ᶠ y in 𝓝 x, F y = F x + q (L (g y - g x))) (g : S₀ → ℂ)
    (hg : ∀ᶠ y in 𝓝 x, HD g (cv a y) y) : ∀ᶠ y in 𝓝 x, F y = F x + q (L (g y - g x)) := by
  obtain ⟨g', h1, h2⟩ := h
  filter_upwards [h2, const_of_hd h1 hg] with y b1 b2
  rw [b1, show g' y - g' x = g y - g x by linear_combination b2]

lemma TorM.of_id (H : TorM a (ContinuousLinearMap.id ℝ ℂ) F) : TorMap a F := ⟨H.marked, H.loc⟩

lemma cont_of_loc {L : ℂ →L[ℝ] ℂ} {x : S₀} (h : ∀ g : S₀ → ℂ, (∀ᶠ y in 𝓝 x, HD g (cv a y) y) →
    ∀ᶠ y in 𝓝 x, F y = F x + q (L (g y - g x))) : ContinuousAt F x := by
  obtain ⟨g, hg, hgd⟩ := isCl_cv a x
  have h1 : ContinuousAt (fun y => F x + q (L (g y - g x))) x :=
    continuousAt_const.add (continuous_q.continuousAt.comp
      (L.continuous.continuousAt.comp (hg.continuousAt.sub continuousAt_const)))
  exact h1.congr (by filter_upwards [h g hgd] with y hy using hy.symm)

lemma TorM.continuous {L : ℂ →L[ℝ] ℂ} (H : TorM a L F) : Continuous F :=
  continuous_iff_continuousAt.2 fun x => cont_of_loc (H.loc x)

/-- the derivative of an affine homeomorphism, for the complex forms -/
lemma aff_hd {B : Matrix (Fin 2) (Fin 2) ℝ} {f : S₀ ≃ₜ S₀} (h : IsAffineHomeo a a' B f) {x : S₀}
    (hx : x ∉ range p₀) : HD f (dm f x) x ∧ (cv a' (f x)).comp (dm f x) = (lm B).comp (cv a x) := by
  refine ⟨HD.of_contMDiffAt (h.smooth.contMDiffAt ((isOpen_unmarked p₀).mem_nhds hx)), ?_⟩
  ext1 v
  have e1 : a.realCovector x v = ![(cv a x v).re, (cv a x v).im] :=
    TranslationStructure.realCovector_def _ _ _
  have e2 : a'.realCovector (f x) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f x v) =
      ![(cv a' (f x) (dm f x v)).re, (cv a' (f x) (dm f x v)).im] :=
    TranslationStructure.realCovector_def _ _ _
  have e' : ![(cv a' (f x) (dm f x v)).re, (cv a' (f x) (dm f x v)).im] =
      ![(lm B (cv a x v)).re, (lm B (cv a x v)).im] := by
    rw [← lm_vec B (cv a x v), ← e1, ← e2]; exact h.form x hx v
  exact Complex.ext (congrFun e' 0) (congrFun e' 1)

/-- **an affine homeomorphism with derivative `B` untwists** -/
theorem TorM.push {B : Matrix (Fin 2) (Fin 2) ℝ} {f : S₀ ≃ₜ S₀} (h : IsAffineHomeo a a' B f)
    {L : ℂ →L[ℝ] ℂ} (H : TorM a (L.comp (lm B)) F) : TorM a' L (F ∘ f.symm) where
  marked i := by rw [comp_apply, h.symm_marked, H.marked]
  loc x' g' hg' := by
    obtain ⟨x, rfl⟩ := f.surjective x'
    have hc : ContinuousAt g' (f x) := hg'.self_of_nhds.continuousAt
    let D : S₀ → T := fun y => F y - q (L (g' (f y)))
    have hD : ContinuousAt D x := H.continuous.continuousAt.sub (continuous_q.continuousAt.comp
      (L.continuous.continuousAt.comp (hc.comp f.continuous.continuousAt)))
    have hfin : ∀ᶠ y in 𝓝 x, y ∉ range p₀ \ {x} :=
      ((finite_range p₀).subset sdiff_subset).isClosed.isOpen_compl.mem_nhds fun h => h.2 rfl
    have key := near_const hD (by
      filter_upwards [hfin, (f.continuous.tendsto x).eventually hg'.eventually_nhds]
        with y₀ b1 b2 b3
      have hy : y₀ ∉ range p₀ := fun hy => b1 ⟨hy, b3⟩
      obtain ⟨g, -, hgd⟩ := isCl_cv a y₀
      have h1 : ∀ᶠ y in 𝓝 y₀, HD (fun y => g' (f y)) (((lm B).comp (cv a y))) y := by
        filter_upwards [(f.continuous.tendsto y₀).eventually b2,
          (isOpen_unmarked p₀).mem_nhds hy] with y c1 c2
        obtain ⟨d1, d2⟩ := aff_hd h c2
        rw [← d2]; exact c1.comp d1
      have h2 : ∀ᶠ y in 𝓝 y₀, HD (fun y => lm B (g y)) (((lm B).comp (cv a y))) y := by
        filter_upwards [hgd] with y hy using HD.outer (lm B).hasFDerivAt hy
      filter_upwards [H.loc y₀ g hgd, const_of_hd (η := fun y => (lm B).comp (cv a y)) h1 h2]
        with y c1 c2
      change F y - q (L (g' (f y))) = F y₀ - q (L (g' (f y₀)))
      have c3 : g' (f y) = lm B (g y - g y₀) + g' (f y₀) := by
        rw [map_sub]; linear_combination c2
      rw [c1, c3, map_add, map_add, ContinuousLinearMap.comp_apply]; abel)
    have h3 : Tendsto f.symm (𝓝 (f x)) (𝓝 x) := by
      have := f.symm.continuous.tendsto (f x)
      rwa [f.symm_apply_apply] at this
    filter_upwards [h3.eventually key] with y hy
    change F (f.symm y) - q (L (g' (f (f.symm y)))) = F x - q (L (g' (f x))) at hy
    rw [f.apply_symm_apply] at hy
    rw [comp_apply, comp_apply, f.symm_apply_apply, map_sub, map_sub, sub_eq_iff_eq_add.1 hy]
    abel

end Twisted
end OneH2
end RationalBilliards
