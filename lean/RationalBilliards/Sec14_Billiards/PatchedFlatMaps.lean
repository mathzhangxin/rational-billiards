/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec14_Billiards.LaidSurfaceSimpleCorners

/-!
# Flat maps put together from closed pieces

`H` is a polygonal surface (`Sat18.GeoSys`).  `Patch H O D`: the map `D` from the open set `O` of
the plane to the surface is, on each of finitely many closed sets that cover `O`, a translation into
a closed piece followed by the projection.  Then

* `Patch.near`: the coordinate of the surface at `D w₀` pulls back to `w - w₀`;
* `Patch.order_eq_one`: the total angle at the points of `D O` is `2 π`;
* `Patch.flatOn`: `D` is flat off the marked points;
* `Patch.exists_rep`: every representative of `D w₀` is one of the pieces of `D` at `w₀`.
-/

open Set Filter Topology Metric Dynamics Function
open scoped Manifold

namespace RationalBilliards
namespace Sat18Cnt

open PolySystem Sat18 GeoSys

variable {ι : Type} {S : PolySystem ι} {H : GeoSys S}

/-- (D) a map of the plane put together from translations into the closed pieces -/
structure Patch (H : GeoSys S) (O : Set ℂ) (D : ℂ → H.Space) where
  isOpen : IsOpen O
  J : Type
  [fin : Finite J]
  A : J → Set ℂ
  closed : ∀ j, IsClosed (A j)
  i : J → ι
  q : J → ℂ
  cover : ∀ w ∈ O, ∃ j, w ∈ A j
  eq : ∀ j, ∀ w ∈ O, w ∈ A j → ∃ h : q j + w ∈ closure (S.piece (i j)), D w = H.pt (i j) (q j + w) h

namespace Patch

variable {O : Set ℂ} {D : ℂ → H.Space} (P : Patch H O D)
include P

/-- near a point only the closed sets through the point matter -/
lemma near_mem (w₀ : ℂ) : ∀ᶠ w in 𝓝 w₀, ∀ j, w ∈ P.A j → w₀ ∈ P.A j :=
  have := P.fin
  eventually_all.2 fun j => by
    by_cases h : w₀ ∈ P.A j
    · exact Eventually.of_forall fun _ _ => h
    · filter_upwards [(P.closed j).isOpen_compl.mem_nhds h] with w hw h1 using absurd h1 hw

/-- **the coordinate at `D w₀` pulls back to the difference** -/
lemma near {w₀ : ℂ} (hw : w₀ ∈ O) : ∀ᶠ w in 𝓝 w₀, D w ∈ (H.cht (D w₀)).source ∧
    H.cht (D w₀) (D w) ^ H.order (D w₀) = w - w₀ := by
  have hC := H.isConeChart (D w₀)
  filter_upwards [P.near_mem w₀, P.isOpen.mem_nhds hw, ball_mem_nhds w₀ hC.pos] with w h1 h2 h3
  obtain ⟨j, hj⟩ := P.cover w h2
  obtain ⟨a1, a2⟩ := P.eq j w h2 hj
  obtain ⟨b1, b2⟩ := P.eq j w₀ hw (h1 j hj)
  rw [mem_ball_iff_norm] at h3
  have h4 : ‖(P.q j + w) - (P.q j + w₀)‖ < H.rad (D w₀) := by rwa [add_sub_add_left_eq_sub]
  have h5 := hC.pow ⟨P.i j, P.q j + w, a1⟩ ⟨P.i j, P.q j + w₀, b1⟩ b2.symm rfl h4
  have h6 := (hC.mem_iff ⟨P.i j, P.q j + w, a1⟩).2 ⟨⟨P.i j, P.q j + w₀, b1⟩, b2.symm, rfl, h4⟩
  rw [a2]
  refine ⟨h6, ?_⟩
  refine Eq.trans ?_ (h5.trans (add_sub_add_left_eq_sub _ _ _))
  rfl

lemma continuousAt {w₀ : ℂ} (hw : w₀ ∈ O) : ContinuousAt D w₀ := by
  have := P.fin
  intro N hN
  rw [mem_map]
  have h1 : ∀ j, ∀ᶠ w in 𝓝 w₀, w ∈ O → w ∈ P.A j → D w ∈ N := fun j => by
    by_cases h : w₀ ∈ P.A j
    · obtain ⟨b1, b2⟩ := P.eq j w₀ hw h
      have h3 : Continuous fun z : closure (S.piece (P.i j)) => H.pt (P.i j) z z.2 :=
        continuous_mk.comp (continuous_sigmaMk (σ := fun i => closure (S.piece i)))
      have h4 := (h3.continuousAt (x := ⟨P.q j + w₀, b1⟩)).eventually
        (show ∀ᶠ y in 𝓝 (H.pt (P.i j) (P.q j + w₀) b1), y ∈ N by rw [← b2]; exact hN)
      rw [nhds_subtype_eq_comap_nhdsWithin, eventually_comap, eventually_nhdsWithin_iff] at h4
      have h5 : ContinuousAt (fun w => P.q j + w) w₀ := by fun_prop
      filter_upwards [h5.eventually h4] with w a1 a2 a3
      obtain ⟨c1, c2⟩ := P.eq j w a2 a3
      rw [c2]; exact a1 c1 ⟨_, c1⟩ rfl
    · filter_upwards [(P.closed j).isOpen_compl.mem_nhds h] with w hw _ h1 using absurd h1 hw
  filter_upwards [eventually_all.2 h1, P.isOpen.mem_nhds hw] with w a1 a2
  obtain ⟨j, hj⟩ := P.cover w a2
  exact a1 j a2 hj

/-- **the total angle is `2 π`**: there is no continuous root of `w - w₀` -/
theorem order_eq_one {w₀ : ℂ} (hw : w₀ ∈ O) : H.order (D w₀) = 1 := by
  set n := H.order (D w₀) with hn
  have hn0 : n ≠ 0 := (H.isConeChart (D w₀)).ne
  set f : ℂ → ℂ := fun w => H.cht (D w₀) (D w) with hf
  have h1 : ∀ᶠ w in 𝓝 w₀, ContinuousAt f w := by
    filter_upwards [P.near hw, P.isOpen.mem_nhds hw] with w a1 a2
    exact ((H.cht (D w₀)).continuousAt a1.1).comp (P.continuousAt a2)
  have h2 : ∀ᶠ w in 𝓝 w₀, f w ^ n = w - w₀ := (P.near hw).mono fun w h => h.2
  have h3 : AnalyticAt ℂ f w₀ := analyticAt_of_pow hn0 h1 h2 (by fun_prop)
  have h4 : f w₀ = 0 := (H.isConeChart (D w₀)).centre
  have h5 : HasDerivAt (fun w => f w ^ n) (n * f w₀ ^ (n - 1) * deriv f w₀) w₀ :=
    h3.differentiableAt.hasDerivAt.pow n
  have h6 : HasDerivAt (fun w => f w ^ n) 1 w₀ :=
    ((hasDerivAt_id w₀).sub_const w₀).congr_of_eventuallyEq h2
  have h7 := h5.unique h6
  rw [h4] at h7
  by_contra h8
  rw [zero_pow (by omega)] at h7
  simp at h7

/-- **every representative of `D w₀` is one of the pieces of `D`** -/
theorem exists_rep {w₀ b : ℂ} (hw : w₀ ∈ O) {i : ι} (hb : b ∈ closure (S.piece i))
    (h : H.pt i b hb = D w₀) : ∃ j, w₀ ∈ P.A j ∧ P.i j = i ∧ P.q j + w₀ = b := by
  have hC := H.isConeChart (D w₀)
  have h1 := P.order_eq_one hw
  have hc : ContinuousAt (fun u : ℂ => w₀ + (u - b)) b := by fun_prop
  have hc' : Tendsto (fun u : ℂ => w₀ + (u - b)) (𝓝 b) (𝓝 w₀) := by
    have := hc.tendsto; simpa using this
  have h2 := (hc'.eventually ((P.near hw).and ((P.near_mem w₀).and (P.isOpen.mem_nhds hw)))).and
    (ball_mem_nhds b hC.pos)
  obtain ⟨u, ⟨⟨⟨a1, a2⟩, a3, a4⟩, a5⟩, hu⟩ := (h2.and_frequently
    (mem_closure_iff_frequently.1 hb)).exists
  rw [dist_eq_norm] at a5
  have b1 := hC.pow ⟨i, u, subset_closure hu⟩ ⟨i, b, hb⟩ h rfl a5
  have b2 := (hC.mem_iff ⟨i, u, subset_closure hu⟩).2 ⟨⟨i, b, hb⟩, h, rfl, a5⟩
  have b3 : D (w₀ + (u - b)) = H.pt i u (subset_closure hu) := by
    refine (H.cht (D w₀)).injOn a1 b2 ?_
    rw [h1, pow_one] at a2 b1
    rw [a2]; refine Eq.trans ?_ b1.symm; ring
  obtain ⟨j, hj⟩ := P.cover _ a4
  obtain ⟨c1, c2⟩ := P.eq j _ a4 hj
  obtain ⟨d1, d2⟩ := H.pt_eq hu c1 (b3.symm.trans c2)
  exact ⟨j, a3 j hj, d1.symm, by linear_combination -d2⟩

/-- **a patch is flat off the marked points** -/
theorem flatOn {m : ℕ} {p₀ : Fin m → H.Space} {κ : Fin m → ℕ} (hinj : Injective p₀)
    (hκ : ∀ i, H.order (p₀ i) = κ i + 1) (hreg : ∀ x, x ∉ range p₀ → H.order x = 1)
    (hav : ∀ w ∈ O, D w ∉ range p₀) : FlatOn (H.translationStructure hinj hκ hreg) 1 O D where
  isOpen := P.isOpen
  geo w hw v := by
    refine geoAt_of_chart (H.flatChart_side hinj hκ hreg (hav w hw)) (c := w) ?_ v
    filter_upwards [P.near hw, P.isOpen.mem_nhds hw] with z a1 a2
    refine ⟨?_, ?_⟩
    · rw [sideFlat, OpenPartialHomeomorph.restrOpen_source]
      exact ⟨a1.1, hav z a2⟩
    · have := a1.2
      rw [P.order_eq_one hw, pow_one] at this
      exact this

end Patch

end Sat18Cnt
end RationalBilliards
