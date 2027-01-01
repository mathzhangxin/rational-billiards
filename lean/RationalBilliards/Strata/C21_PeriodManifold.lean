/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Strata.C20_AreaContinuous

/-!
# Construction of a stratum, 21: the space is an integral period manifold

* `chS`: the space `Sp` with the charts by relative periods;
* **`isIntegralPeriodManifold`**: with these charts, the actions of `SL(2, ℝ)` and of the positive
  numbers, and the flat area, `Sp` satisfies the field `periodManifold` of the class of strata;
* **`chart_clause`**: the clause of `surfaceModel` on the charts, without the formula for the area.

The hypothesis is `Coord p₀ γ θ` alone; it is proved for the surface of the L in
`Strata/C11_LSurface.lean`.
Nothing here uses the class of strata.  No `sorry`, no axiom.
-/

open Set Filter Topology Metric MeasureTheory Dynamics
open scoped Manifold MatrixGroups ENNReal

namespace RationalBilliards
namespace Sat19

open Sec13 Sat12Com Sat13

set_option linter.unusedSectionVars false

variable {S₀ : Type} [TopologicalSpace S₀] [T2Space S₀] [CompactSpace S₀] [ConnectedSpace S₀]
  [bc : ChartedSpace ℂ S₀] [IsManifold 𝓘(ℝ, ℂ) ((⊤ : ℕ∞) : WithTop ℕ∞) S₀] {m : ℕ}
  {p₀ : Fin m → S₀} {κ : Fin m → ℕ} {d : ℕ} {γ : Fin d → ℝ → S₀} {θ : Fin d → FF S₀}

/-- (D) a period chart with values in pairs of real vectors -/
noncomputable def rch (e : OpenPartialHomeomorph (Sp p₀ κ) (Fin d → ℂ)) :
    OpenPartialHomeomorph (Sp p₀ κ) (PeriodSpace d) := e.transHomeomorph (pcH d).symm

lemma rch_source (e : OpenPartialHomeomorph (Sp p₀ κ) (Fin d → ℂ)) : (rch e).source = e.source :=
  rfl

lemma rch_apply (e : OpenPartialHomeomorph (Sp p₀ κ) (Fin d → ℂ)) (x : Sp p₀ κ) :
    rch e x = (fun j => (e x j).re, fun j => (e x j).im) := rfl

/-- (D) **the space with its period charts** -/
@[implicit_reducible]
noncomputable def chS (C : Coord p₀ γ θ) : ChartedSpace (PeriodSpace d) (Sp p₀ κ) where
  atlas := {e' | ∃ e, IsPC γ θ e ∧ e' = rch e}
  chartAt x := rch (exists_isPC C x).choose
  mem_chart_source x := (exists_isPC C x).choose_spec.2
  chart_mem_atlas x := ⟨_, (exists_isPC C x).choose_spec.1, rfl⟩

/-- **the space of translation structures on `S₀` is an integral period manifold**: the field
`periodManifold` of the class of strata -/
theorem isIntegralPeriodManifold (C : Coord p₀ γ θ) :
    let _ := chS (κ := κ) C
    let _ := slAct (κ := κ) C.hm C.inj
    let _ := rsAct (κ := κ) C.inj
    IsIntegralPeriodManifold d (Sp p₀ κ) ar := by
  intro i1 i2 i3
  refine
    { isQuadraticConeScaling := ⟨continuous_ar C, ⟨continuous_rsm C⟩, ar_pos, ar_rsm C.inj⟩
      continuousSMul_sl2 := ⟨continuous_slm C⟩
      area_sl2_invariant := ar_slm C.hm C.inj
      smul_comm_posReal := fun B r x => rsm_slm C.inj C.hm B r x
      integral_transitions := ?_
      local_sl2_linear := ?_
      local_posReal_linear := ?_ }
  · rintro _ _ ⟨e₁, h₁, rfl⟩ ⟨e₂, h₂, rfl⟩ x ⟨hx₁, hx₂⟩
    obtain ⟨M, hM⟩ := h₁.transition C h₂ hx₁ hx₂
    obtain ⟨U, hU, hUo, hxU⟩ := _root_.mem_nhds_iff.1 (inter_mem hM
      ((e₁.open_source.inter e₂.open_source).mem_nhds ⟨hx₁, hx₂⟩))
    refine ⟨U, M, hUo, hxU, fun y hy => (hU hy).2, fun y hy => ?_⟩
    have h := (hU hy).1
    rw [rch_apply, rch_apply]
    refine Prod.ext (funext fun j => ?_) (funext fun j => ?_)
    · change (e₂ y j).re = ∑ i, ((M.val j i : ℤ) : ℝ) * (e₁ y i).re
      rw [h j, Complex.re_sum]
      exact Finset.sum_congr rfl fun i _ => by simp [Complex.mul_re]
    · change (e₂ y j).im = ∑ i, ((M.val j i : ℤ) : ℝ) * (e₁ y i).im
      rw [h j, Complex.im_sum]
      exact Finset.sum_congr rfl fun i _ => by simp [Complex.mul_im]
  · rintro _ ⟨e, he, rfl⟩ x hx
    have h1 := he.slm_linear C hx
    have h2 : Tendsto (fun B : SL(2, ℝ) => (B, x)) (𝓝 1) (𝓝 (1, x)) :=
      (continuous_id.prodMk continuous_const).tendsto 1
    filter_upwards [h2.eventually h1] with B ⟨a1, a2⟩
    refine ⟨a1, ?_⟩
    change rch e (slm C.hm C.inj B x) = _
    rw [rch_apply, rch_apply, a2]
    refine Prod.ext (funext fun j => ?_) (funext fun j => ?_)
    · simp [lm_re]
    · simp [lm_im]
  · rintro _ ⟨e, he, rfl⟩ x hx
    filter_upwards [he.rsm_linear C hx] with r ⟨a1, a2⟩
    refine ⟨a1, ?_⟩
    change rch e (rsm C.inj r x) = _
    rw [rch_apply, rch_apply, a2]
    refine Prod.ext (funext fun j => ?_) (funext fun j => ?_)
    · simp [Complex.mul_re]
    · simp [Complex.mul_im]

/-- **the clause of `surfaceModel` on the charts**, without the formula for the area: on the domain
of a chart there is a continuous family of representatives whose relative periods along fixed paths
are the coordinates -/
theorem chart_clause (C : Coord p₀ γ θ) (α : Sp p₀ κ → TranslationStructure S₀ p₀ κ)
    (hα : ∀ x, mkS (α x) = x) {e' : OpenPartialHomeomorph (Sp p₀ κ) (PeriodSpace d)}
    (he' : e' ∈ (chS (κ := κ) C).atlas) :
    ∃ β : e'.source → TranslationStructure S₀ p₀ κ, TranslationStructure.IsContinuousFamily β ∧
      (∀ y : e'.source, (β y).IsMarkedDiffeoEquiv (α y)) ∧
      ∀ y : e'.source, ∀ j, periodSpaceToComplex d (e' y) j = (β y).pathPeriod (γ j) := by
  obtain ⟨e, ⟨a, ε, ρ, F, hF, hρ, hρε, hs, hp⟩, rfl⟩ := he'
  have hε : ∀ v ∈ ball (0 : Fin d → ℂ) ρ, ‖v‖ < ε := fun v hv =>
    (mem_ball_zero_iff.1 hv).trans_le hρε
  let g : (rch e).source → Fin d → ℂ := fun y j => e y j - a.pathPeriod (γ j)
  have hg : ∀ y : (rch e).source, g y ∈ ball (0 : Fin d → ℂ) ρ ∧ mkS (F (g y)) = y := by
    rintro ⟨y, hy⟩
    obtain ⟨v, hv, rfl⟩ := hs ▸ (show y ∈ e.source from hy)
    have h1 : g ⟨mkS (F v), hy⟩ = v := funext fun j => by
      change e (mkS (F v)) j - _ = _
      rw [hp v hv]
      change (F v).pathPeriod (γ j) - _ = _
      rw [C.dual.period C.gens hF (hε v hv) j, add_sub_cancel_left]
    rw [h1]
    exact ⟨hv, rfl⟩
  have hgc : Continuous g := by
    refine continuous_pi fun j => ?_
    have h1 : Continuous fun y : (rch e).source => e y :=
      continuousOn_iff_continuous_restrict.1 e.continuousOn
    exact ((continuous_apply j).comp h1).sub continuous_const
  refine ⟨fun y => F (g y), hF.family hgc fun y => hε _ (hg y).1, fun y => ?_, fun y j => ?_⟩
  · obtain ⟨f, hf, -⟩ := mkS_eq.1 ((hg y).2.trans (hα y).symm)
    exact hf.isMarkedDiffeoEquiv
  · have h1 := hp _ (hg y).1
    rw [(hg y).2] at h1
    have h2 : periodSpaceToComplex d (rch e y) = e y := (pcH d).apply_symm_apply (e y)
    rw [h2, h1]

end Sat19

end RationalBilliards
