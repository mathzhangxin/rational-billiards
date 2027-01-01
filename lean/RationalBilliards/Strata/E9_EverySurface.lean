/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Strata.E8_PeriodData

/-!
# Every surface, 9: period data and the area formula for every marked translation surface

Paper v14, tex 752–776: the periods along a basis of `H₁(S₀, Σ; ℤ)` are coordinates of the stratum,
and the area is Riemann's bilinear expression in the absolute periods.

* `exists_period_gauss`: at a structure with Gaussian integral periods, in the period chart of
  `Tile.exists_coord`, the area is `∑ Im (conj (a_k) b_k)`;
* **`exists_period_data`**: for *every* translation structure `a` on a compact connected surface
  with `m ≥ 1` distinct marked points of orders `κ` there is a genus `g` with `2 g - 2 = ∑ κ`,
  period data `Coord` with `2 g + m - 1` paths, and a period chart, at a point of the component of
  `a` in the space of structures, in which the area is Riemann's form (`Rb`);
* `exists_period_data'`: the same with a chart at `a` itself.

There is no hypothesis: the genus is defined by the tiling of a nearby structure with Gaussian
integral periods (`exists_gauss`, `exists_tile`), and `2 g - 2 = ∑ κ` is Euler's formula
(`SqSys.genus_eq`).  No `sorry`, no axiom.
-/

open Set Filter Topology Metric MeasureTheory Dynamics
open scoped Manifold ComplexConjugate

namespace RationalBilliards
namespace Sat20

open Sec13 Sat12Com Sat13 Sat18 Sat19

set_option linter.unusedSectionVars false

variable {S₀ : Type} [TopologicalSpace S₀] [T2Space S₀] [CompactSpace S₀] [ConnectedSpace S₀]
  [bc : ChartedSpace ℂ S₀] [IsManifold 𝓘(ℝ, ℂ) ((⊤ : ℕ∞) : WithTop ℕ∞) S₀] {m : ℕ}
  {p₀ : Fin m → S₀} {κ : Fin m → ℕ} {a : TranslationStructure S₀ p₀ κ}
  {𝓛 : FlatLoc S₀ (range p₀)}

namespace Tile

variable (Q : Tile a 𝓛)

/-- the cocycle of a combination -/
lemma cc_lin (hm : 0 < m) (hinj : Function.Injective p₀) (h𝓛 : IsNatural a 𝓛) {d : ℕ}
    {θ : Fin d → FF S₀} (hθ : ∀ k, IsCl (θ k)) {φ : Fin d → (Q.I → ℤ) × (Q.I → ℤ)}
    (hc : ∀ k, Q.cc (θ k) = SqSys.cst (φ k)) {ξ : FF S₀} (hξ : IsCl ξ) (v : Fin d → ℂ) :
    Q.cc (ξ + Sec13.lin θ v) = Q.cc ξ + Q.lc φ v := by
  have hL : IsCl (Sec13.lin θ v) := by
    unfold Sec13.lin
    exact Finset.sum_induction _ IsCl (fun _ _ h h' => h.add h') IsCl.zero
      fun k _ => (hθ k).smul _
  have key : ∀ i α β, Q.lm (ξ + Sec13.lin θ v) i α β - Q.lm (ξ + Sec13.lin θ v) i false false =
      (Q.lm ξ i α β - Q.lm ξ i false false) +
        ∑ k, v k * (Q.lm (θ k) i α β - Q.lm (θ k) i false false) := fun i α β => by
    obtain ⟨γ, hγ, h⟩ := Q.exists_edge hm hinj h𝓛 i false false α β
    rw [← h _ (hξ.add hL), ← h _ hξ, fP_add hξ hL hγ.smooth, fP_lin hθ _ hγ.smooth]
    simp only [h _ (hθ _)]
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
  · refine (key i true false).trans (congrArg _ (Finset.sum_congr rfl fun k _ => ?_))
    exact congrArg (v k * ·) (congrFun (congrArg Prod.fst (hc k)) i)
  · refine (key i false true).trans (congrArg _ (Finset.sum_congr rfl fun k _ => ?_))
    exact congrArg (v k * ·) (congrFun (congrArg Prod.snd (hc k)) i)

/-- the cocycle of the structure itself -/
lemma cc_cv (hm : 0 < m) (hinj : Function.Injective p₀) (h𝓛 : IsNatural a 𝓛) :
    Q.cc (cv a) = (fun _ => 1, fun _ => Complex.I) := by
  have h1 : ∀ i α β, Q.lm (cv a) i α β = cp α β - ctr := fun i α β => by
    have h2 : Tendsto (fun z => z - ctr) (𝓝[Dm] (cp α β)) (𝓝 (cp α β - ctr)) :=
      ((continuous_id.sub continuous_const).tendsto _).mono_left nhdsWithin_le_nhds
    refine tendsto_nhds_unique_of_eventuallyEq
      (Q.lm_tendsto hm hinj h𝓛 (isCl_cv a) i α β) h2 ?_
    filter_upwards [self_mem_nhdsWithin] with z hz using Q.pr_cv h𝓛 i hz
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_) <;> simp [cc, h1, cp]

end Tile

/-- **period data at a structure with Gaussian integral periods**, with Riemann's formula for the
area -/
theorem exists_period_gauss (hm : 0 < m) (hinj : Function.Injective p₀) (hG : Gauss a) :
    ∃ (g : ℕ) (_ : IsAdmissibleAbelianStratum g κ) (h2 : 2 * g ≤ abelianPeriodDim g m)
      (γ : Fin (abelianPeriodDim g m) → ℝ → S₀) (θ : Fin (abelianPeriodDim g m) → FF S₀)
      (_ : Coord p₀ γ θ) (e₀ : OpenPartialHomeomorph (Sp p₀ κ) (Fin (abelianPeriodDim g m) → ℂ)),
      IsPC γ θ e₀ ∧ mkS a ∈ e₀.source ∧ Rb g h2 e₀ := by
  obtain ⟨𝓛, h𝓛⟩ := exists_natural a
  obtain ⟨Q⟩ := exists_tile hm hG h𝓛
  have : Nonempty Q.V := ⟨(Q.marked ⟨0, hm⟩).choose⟩
  obtain ⟨g, A, B, hAB, hAA, hBB, hs⟩ := Q.S.exists_basis
  have hg := Q.S.genus_eq hAB hAA hBB hs
  have h2 : 2 * g ≤ abelianPeriodDim g m := by rw [abelianPeriodDim_def]; omega
  obtain ⟨γ, θ, φ, C, hθp, hθc, hper⟩ := Q.exists_coord hm hinj h𝓛 hAB hAA hBB hs
  obtain ⟨e₀, ε, ρ, F, hF, hρ, hρε, hsrc, hx₀, hp⟩ := exists_chart C a
  refine ⟨g, Q.admissible hm hinj hg, h2, γ, θ, C, e₀,
    ⟨a, ε, ρ, F, hF, hρ, hρε, hsrc, hp⟩, hx₀, 1, fun x hx => ?_⟩
  obtain ⟨v, hv, rfl⟩ := hsrc ▸ hx
  have hvε : ‖v‖ < ε := (mem_ball_zero_iff.1 hv).trans_le hρε
  have hcc : Q.cc (cv (F v)) = Q.cc (cv a) + Q.lc φ v := by
    rw [hF.cv_eq v hvε]
    exact Q.cc_lin hm hinj h𝓛 (fun k => (C.dual.1 k).1) hθc (isCl_cv a) v
  rw [Q.cc_cv hm hinj h𝓛] at hcc
  have h3 := Q.S.area_alg hs (Q.cc_mem hm hinj h𝓛 (isCl_cv (F v)))
  rw [ar_mk, Q.area_eq hm hinj h𝓛 hF hθp hvε, hp v hv, rb, riemannBilinearArea_def]
  refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) (h3.trans
    (Finset.sum_congr rfl fun k _ => ?_))
  · simp only [hcc, Prod.fst_add, Prod.snd_add, Pi.add_apply, add_sub_add_left_eq_sub]
  · obtain ⟨h4, h5⟩ := hper k ⟨k, by omega⟩ ⟨g + k, by omega⟩ rfl rfl _ (isCl_cv (F v))
    rw [← h4, ← h5]
    simp [Matrix.one_apply, fP_cv]

/-- **period data for every marked translation surface**: `x₀` is a point of the component of the
structure in the space of translation structures -/
theorem exists_period_data (hm : 0 < m) (hinj : Function.Injective p₀)
    (a : TranslationStructure S₀ p₀ κ) :
    ∃ (g : ℕ) (_ : IsAdmissibleAbelianStratum g κ) (h2 : 2 * g ≤ abelianPeriodDim g m)
      (γ : Fin (abelianPeriodDim g m) → ℝ → S₀) (θ : Fin (abelianPeriodDim g m) → FF S₀)
      (_ : Coord p₀ γ θ) (x₀ : Sp p₀ κ)
      (e₀ : OpenPartialHomeomorph (Sp p₀ κ) (Fin (abelianPeriodDim g m) → ℂ)),
      IsPC γ θ e₀ ∧ x₀ ∈ e₀.source ∧ Rb g h2 e₀ ∧ mkS a ∈ connectedComponent x₀ := by
  obtain ⟨b, hb, hG⟩ := exists_gauss hinj a
  obtain ⟨g, hadm, h2, γ, θ, C, e₀, he₀, hx₀, hr⟩ := exists_period_gauss hm hinj hG
  refine ⟨g, hadm, h2, γ, θ, C, mkS b, e₀, he₀, hx₀, hr, ?_⟩
  rw [← connectedComponent_eq hb]; exact mem_connectedComponent

/-- the same with a chart at the structure itself -/
theorem exists_period_data' (hm : 0 < m) (hinj : Function.Injective p₀)
    (a : TranslationStructure S₀ p₀ κ) :
    ∃ (g : ℕ) (_ : IsAdmissibleAbelianStratum g κ) (h2 : 2 * g ≤ abelianPeriodDim g m)
      (γ : Fin (abelianPeriodDim g m) → ℝ → S₀) (θ : Fin (abelianPeriodDim g m) → FF S₀)
      (_ : Coord p₀ γ θ) (e₀ : OpenPartialHomeomorph (Sp p₀ κ) (Fin (abelianPeriodDim g m) → ℂ)),
      IsPC γ θ e₀ ∧ mkS a ∈ e₀.source ∧ Rb g h2 e₀ := by
  obtain ⟨g, hadm, h2, γ, θ, C, x₀, e₀, he₀, hx₀, hr, h⟩ := exists_period_data hm hinj a
  obtain ⟨e, he, hx⟩ := exists_isPC C (mkS a)
  exact ⟨g, hadm, h2, γ, θ, C, e, he, hx, rb_propagates C he₀ hx₀ hr he hx h⟩

end Sat20
end RationalBilliards
