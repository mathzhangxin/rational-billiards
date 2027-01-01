/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Strata.Developing
import RationalBilliards.Strata.FormNearPoint
import TauCeti.Geometry.Manifold.Complex.Analytic

/-!
# The natural coordinates of a holomorphic one-form

On a Riemann surface with a holomorphic one-form `ω` of finite orders `k x`:

* `exists_chart_of_param`: an injective map from an open set of the plane, holomorphic with nonzero
  derivative in charts, is the inverse of a chart of the maximal atlas;
* `exists_normal_form`: near `x` there is a chart `w` with `ω = (k + 1) w ^ k dw` (tex 1676, "the
  conformal root coordinate");
* `exists_flatLoc`: these charts are natural coordinates in the sense of `Sat13TopDev`;
* `exists_natChart`: an injective developed disk is a chart of the maximal atlas, with the same
  expression of `ω` on the whole disk.
-/

open Set Filter Topology Metric IsManifold
open scoped Manifold

namespace RationalBilliards
namespace Sat13

open TauCeti.RiemannSurface

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X]

/-- **charts from parametrizations** -/
theorem exists_chart_of_param {U : Set ℂ} (hU : IsOpen U) {e : ℂ → X} (hinj : InjOn e U)
    (hloc : ∀ w ∈ U, ContinuousAt e w ∧ ∃ c ∈ maximalAtlas 𝓘(ℂ) 1 X, e w ∈ c.source ∧
      ContDiffAt ℂ 1 (fun z => c (e z)) w ∧ deriv (fun z => c (e z)) w ≠ 0) :
    ∃ C ∈ maximalAtlas 𝓘(ℂ) 1 X, C.source = e '' U ∧ C.target = U ∧ ∀ w ∈ U, C.symm w = e w := by
  classical
  rcases isEmpty_or_nonempty X with hX | hX
  · exact isEmptyElim (e 0)
  have hcont : ContinuousOn e U := fun w hw => (hloc w hw).1.continuousWithinAt
  have hnhds : ∀ w ∈ U, 𝓝 (e w) ≤ map e (𝓝 w) := fun w hw => by
    obtain ⟨h1, c, hc, hs, hd, hne⟩ := hloc w hw
    have h2 := (hd.hasStrictDerivAt (hd.differentiableAt one_ne_zero).hasDerivAt
      one_ne_zero).map_nhds_eq hne
    have h3 : map c.symm (𝓝 (c (e w))) = 𝓝 (e w) := by
      have := c.symm.map_nhds_eq (x := c (e w)) (c.map_source hs)
      rwa [c.left_inv hs] at this
    rw [← h3, ← h2, Filter.map_map]
    refine le_of_eq (Filter.map_congr ?_)
    filter_upwards [h1.eventually (c.open_source.mem_nhds hs)] with z hz
    exact c.left_inv hz
  let pe : PartialEquiv ℂ X := hinj.bijOn_image.toPartialEquiv e U (e '' U)
  have hpe : ∀ z, pe z = e z := fun z => rfl
  let D : OpenPartialHomeomorph ℂ X := OpenPartialHomeomorph.ofContinuousOpenRestrict pe hcont (by
    refine isOpenMap_iff_nhds_le.2 fun w => ?_
    refine (hnhds w w.2).trans ?_
    have h1 : map ((↑) : U → ℂ) (𝓝 w) = 𝓝 (w : ℂ) :=
      map_nhds_subtypeVal_eq_nhds w.2 (hU.mem_nhds w.2)
    rw [← h1, Filter.map_map]
    exact le_rfl) hU
  have hDs : D.source = U := rfl
  have hDt : D.target = e '' U := rfl
  have hDe : ∀ w, D w = e w := fun w => rfl
  refine ⟨D.symm, ?_, hDt, hDs, fun w _ => hDe w⟩
  rw [IsManifold.mem_maximalAtlas_iff_contMDiffOn]
  constructor
  · rintro _ ⟨w, hw, rfl⟩
    refine ContMDiffAt.contMDiffWithinAt ?_
    obtain ⟨h1, c, hc, hs, hd, hne⟩ := hloc w hw
    let G : OpenPartialHomeomorph ℂ ℂ := D.trans c
    have hG : ∀ z, G z = c (e z) := fun z => rfl
    have hwG : w ∈ G.source := by
      rw [OpenPartialHomeomorph.trans_source]; exact ⟨hw, hs⟩
    have hGw : G.symm (G w) = w := G.left_inv hwG
    have h2 : ContDiffAt ℂ 1 G.symm (G w) := by
      refine G.contDiffAt_symm_deriv hne (G.map_source hwG) ?_ ?_
      · rw [hGw]; exact (hd.differentiableAt one_ne_zero).hasDerivAt
      · rw [hGw]; exact hd
    have h3 : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) 1 (fun y => G.symm (c y)) (e w) :=
      ContMDiffAt.comp (I' := 𝓘(ℂ)) (e w) (g := G.symm) (f := c) h2.contMDiffAt
        (contMDiffAt_of_mem_maximalAtlas hc hs)
    refine h3.congr_of_eventuallyEq ?_
    have h4 : D.target ∩ c.source ∈ 𝓝 (e w) :=
      (D.open_target.inter c.open_source).mem_nhds ⟨⟨w, hw, rfl⟩, hs⟩
    filter_upwards [h4] with y hy
    show D.symm y = D.symm (c.symm (c y))
    rw [c.left_inv hy.2]
  · intro w hw
    refine ContMDiffAt.contMDiffWithinAt ?_
    obtain ⟨h1, c, hc, hs, hd, hne⟩ := hloc w hw
    have h3 : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) 1 (fun z => c.symm (c (e z))) w :=
      ContMDiffAt.comp (I' := 𝓘(ℂ)) w (g := c.symm) (f := fun z => c (e z))
        (contMDiffAt_symm_of_mem_maximalAtlas hc (c.map_source hs)) hd.contMDiffAt
    refine h3.congr_of_eventuallyEq ?_
    filter_upwards [h1.eventually (c.open_source.mem_nhds hs)] with z hz
    exact (c.left_inv hz).symm

variable {ω : OneForm X}

/-- **the root of a holomorphic function with a zero** and its derivative -/
theorem exists_root {h : ℂ → ℂ} {u₀ : ℂ} {k : ℕ} (hh : AnalyticAt ℂ h u₀)
    (hk : analyticOrderAt h u₀ = k) : ∃ ψ : ℂ → ℂ, AnalyticAt ℂ ψ u₀ ∧ ψ u₀ = 0 ∧
      deriv ψ u₀ ≠ 0 ∧ ∀ᶠ u in 𝓝 u₀, (k + 1 : ℂ) * ψ u ^ k * deriv ψ u = h u := by
  obtain ⟨ρ, hρ, hb⟩ := Metric.eventually_nhds_iff_ball.1 hh.eventually_analyticAt
  obtain ⟨F, hF⟩ := Sat10Top.exists_prim_ray (f := h) (c := u₀) (r := ρ)
    fun w hw => (hb w hw).differentiableAt.differentiableWithinAt
  have hFd : ∀ᶠ u in 𝓝 u₀, HasDerivAt F (h u) u := by
    filter_upwards [ball_mem_nhds u₀ (half_pos hρ)] with w hw using hF w hw
  have hFa : AnalyticAt ℂ F u₀ :=
    Complex.analyticAt_iff_eventually_differentiableAt.2 (hFd.mono fun u h => h.differentiableAt)
  have h1 := hFa.analyticOrderAt_deriv_add_one
  have h2 : deriv F =ᶠ[𝓝 u₀] h := hFd.mono fun u h => h.deriv
  rw [analyticOrderAt_congr h2, hk] at h1
  have hF1 : AnalyticAt ℂ (fun u => F u - F u₀) u₀ := hFa.sub analyticAt_const
  obtain ⟨G, hG, hG0, hGe⟩ := (hF1.analyticOrderAt_eq_natCast (n := k + 1)).1
    (by rw [← h1]; push_cast; rfl)
  set l : ℂ := (G u₀) ^ (((k + 1 : ℕ) : ℂ)⁻¹) with hl
  have hlN : l ^ (k + 1) = G u₀ := Complex.cpow_nat_inv_pow _ (Nat.succ_ne_zero k)
  have hl0 : l ≠ 0 := fun h0 => hG0 (by rw [← hlN, h0, zero_pow (Nat.succ_ne_zero k)])
  let θ : ℂ → ℂ := fun u => l * (G u / G u₀) ^ (((k + 1 : ℕ) : ℂ)⁻¹)
  have hθ : AnalyticAt ℂ θ u₀ := by
    refine analyticAt_const.mul (AnalyticAt.cpow (hG.div analyticAt_const hG0) analyticAt_const ?_)
    rw [div_self hG0]; exact Complex.one_mem_slitPlane
  have hθ0 : θ u₀ = l := by simp only [θ]; rw [div_self hG0]; simp
  have hid : AnalyticAt ℂ (fun u : ℂ => u - u₀) u₀ := analyticAt_id.sub analyticAt_const
  let ψ : ℂ → ℂ := fun u => (u - u₀) * θ u
  have hψ : AnalyticAt ℂ ψ u₀ := hid.mul hθ
  have hψN : ∀ᶠ u in 𝓝 u₀, ψ u ^ (k + 1) = F u - F u₀ := by
    filter_upwards [hGe] with u hu
    rw [hu, smul_eq_mul]
    simp only [ψ, θ]
    rw [mul_pow, mul_pow, hlN, Complex.cpow_nat_inv_pow _ (Nat.succ_ne_zero k),
      mul_div_cancel₀ _ hG0]
  have hψd : HasDerivAt ψ l u₀ := by
    have h3 := ((hasDerivAt_id u₀).sub_const u₀).mul hθ.differentiableAt.hasDerivAt
    refine h3.congr_deriv ?_
    simp [hθ0]
  refine ⟨ψ, hψ, by simp [ψ], by rw [hψd.deriv]; exact hl0, ?_⟩
  filter_upwards [hψN.eventually_nhds, hψ.eventually_analyticAt, hFd] with u hu1 hu2 hu3
  have h4 := (hu2.differentiableAt.hasDerivAt.fun_pow (k + 1))
  have h5 := (h4.congr_of_eventuallyEq (hu1.mono fun _ h => h.symm)).unique (hu3.sub_const _)
  rw [← h5]; push_cast; simp

/-- **the normal form** `ω = (k + 1) w ^ k dw` (tex 1676: "the conformal root coordinate") -/
theorem exists_normal_form {x : X} (hω : ω.HolomorphicAt x) {k : ℕ}
    (hk : ω.order x = ((k : ℤ) : WithTop ℤ)) {N : Set X} (hN : N ∈ 𝓝 x) :
    ∃ c ∈ maximalAtlas 𝓘(ℂ) 1 X, ∃ δ > 0, x ∈ c.source ∧ c x = 0 ∧ c.target = ball 0 δ ∧
      c.source ⊆ N ∧ ∀ w ∈ ball (0 : ℂ) δ, ω.coeff c w = (k + 1 : ℂ) * w ^ k := by
  set c₀ := chartAt ℂ x with hc₀
  have hc₀m : c₀ ∈ maximalAtlas 𝓘(ℂ) 1 X := chart_mem_maximalAtlas x
  have hx : x ∈ c₀.source := mem_chart_source ℂ x
  set u₀ := c₀ x with hu₀
  have hh : AnalyticAt ℂ (ω.coeff c₀) u₀ := (OneForm.holomorphicAt_def ω x).1 hω
  have hk' : analyticOrderAt (ω.coeff c₀) u₀ = k := by
    rw [OneForm.order_def, hh.meromorphicOrderAt_eq] at hk
    cases h : analyticOrderAt (ω.coeff c₀) u₀ with
    | top => rw [h] at hk; simp at hk
    | coe n =>
      rw [h] at hk
      have : (n : ℤ) = k := by simpa using hk
      exact_mod_cast this
  obtain ⟨ψ, hψ, hψ0, hψd, hψh⟩ := exists_root hh hk'
  have hstr : HasStrictDerivAt ψ (deriv ψ u₀) u₀ :=
    (hψ.contDiffAt (n := 1)).hasStrictDerivAt hψ.differentiableAt.hasDerivAt one_ne_zero
  have hfd := hstr.hasStrictFDerivAt_equiv hψd
  let H : OpenPartialHomeomorph ℂ ℂ := hfd.toOpenPartialHomeomorph ψ
  have hHψ : ∀ u, H u = ψ u := fun u => rfl
  have hu₀H : u₀ ∈ H.source := hfd.mem_toOpenPartialHomeomorph_source
  -- the good neighbourhood of `u₀`
  have hdc : ∀ᶠ u in 𝓝 u₀, deriv ψ u ≠ 0 := hψ.deriv.continuousAt.eventually_ne hψd
  have hsN : ∀ᶠ u in 𝓝 u₀, c₀.symm u ∈ N := by
    have := c₀.continuousAt_symm (c₀.map_source hx)
    rw [ContinuousAt, c₀.left_inv hx] at this
    exact this.eventually hN
  have hgood : ∀ᶠ u in 𝓝 u₀, u ∈ c₀.target ∧ c₀.symm u ∈ N ∧ deriv ψ u ≠ 0 ∧ AnalyticAt ℂ ψ u ∧
      (k + 1 : ℂ) * ψ u ^ k * deriv ψ u = ω.coeff c₀ u :=
    Eventually.and (c₀.open_target.mem_nhds (c₀.map_source hx))
      (hsN.and (hdc.and (hψ.eventually_analyticAt.and hψh)))
  have h0t : (0 : ℂ) ∈ H.target := by rw [← hψ0]; exact H.map_source hu₀H
  have hs0 : H.symm 0 = u₀ := by rw [← hψ0]; exact H.left_inv hu₀H
  have hback : Tendsto H.symm (𝓝 0) (𝓝 u₀) := by
    have := H.continuousAt_symm h0t
    rwa [ContinuousAt, hs0] at this
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.1
    ((hback.eventually hgood).and (H.open_target.mem_nhds h0t))
  have hHs : ∀ w ∈ ball (0 : ℂ) δ, ContDiffAt ℂ 1 H.symm w ∧
      HasDerivAt H.symm (deriv ψ (H.symm w))⁻¹ w := fun w hw => by
    obtain ⟨⟨-, -, h1, h2, -⟩, h3⟩ := hball w hw
    exact ⟨H.contDiffAt_symm_deriv h1 h3 h2.differentiableAt.hasDerivAt
      (h2.contDiffAt (n := 1)), H.hasDerivAt_symm h3 h1 h2.differentiableAt.hasDerivAt⟩
  let e : ℂ → X := fun w => c₀.symm (H.symm w)
  have hce : ∀ w ∈ ball (0 : ℂ) δ, (fun z => c₀ (e z)) =ᶠ[𝓝 w] H.symm := fun w hw => by
    filter_upwards [isOpen_ball.mem_nhds hw] with z hz
    exact c₀.right_inv (hball z hz).1.1
  have hinj : InjOn e (ball (0 : ℂ) δ) := fun w hw z hz h =>
    H.symm.injOn (hball w hw).2 (hball z hz).2
      (c₀.symm.injOn (hball w hw).1.1 (hball z hz).1.1 h)
  obtain ⟨C, hC, hCs, hCt, hCe⟩ := exists_chart_of_param isOpen_ball hinj fun w hw => by
    obtain ⟨⟨h1, -, h2, -, -⟩, h3⟩ := hball w hw
    refine ⟨ContinuousAt.comp (g := c₀.symm) (c₀.continuousAt_symm h1) (H.continuousAt_symm h3),
      c₀, hc₀m, c₀.map_target h1, (hHs w hw).1.congr_of_eventuallyEq (hce w hw), ?_⟩
    rw [(hce w hw).deriv_eq, (hHs w hw).2.deriv]
    exact inv_ne_zero h2
  have h0b : (0 : ℂ) ∈ ball (0 : ℂ) δ := mem_ball_self hδ
  have he0 : e 0 = x := by simp only [e]; rw [hs0]; exact c₀.left_inv hx
  have hxC : x ∈ C.source := by rw [hCs]; exact ⟨0, h0b, he0⟩
  refine ⟨C, hC, δ, hδ, hxC, ?_, hCt, ?_, fun w hw => ?_⟩
  · rw [← he0, ← hCe 0 h0b, C.right_inv (by rw [hCt]; exact h0b)]
  · rw [hCs]
    rintro _ ⟨w, hw, rfl⟩
    exact (hball w hw).1.2.1
  · obtain ⟨⟨h1, -, h2, h3, h4⟩, h5⟩ := hball w hw
    have hwt : w ∈ C.target := by rw [hCt]; exact hw
    have hes : C.symm w ∈ c₀.source := by rw [hCe w hw]; exact c₀.map_target h1
    have h6 := OneForm.coeff_eq_coeff_mul_deriv ω hc₀m hC hes (C.map_target hwt)
    have h7 : (c₀ ∘ C.symm) =ᶠ[𝓝 w] H.symm := by
      filter_upwards [hce w hw, isOpen_ball.mem_nhds hw] with z hz hz'
      rw [Function.comp_apply, hCe z hz']; exact hz
    rw [C.right_inv hwt, h7.deriv_eq, (hHs w hw).2.deriv, hCe w hw,
      show c₀ (e w) = H.symm w from c₀.right_inv h1, ← h4,
      show ψ (H.symm w) = w from H.right_inv h5] at h6
    rw [h6]; field_simp

/-- **the natural charts of a one-form** -/
theorem exists_flatLoc [T2Space X] (hω : ∀ x, ω.HolomorphicAt x) {Z : Set X} (hZ : Z.Finite)
    (k : X → ℕ) (hk : ∀ x, ω.order x = ((k x : ℤ) : WithTop ℤ)) (hkZ : ∀ x, x ∉ Z → k x = 0) :
    ∃ 𝓛 : FlatLoc X Z, 𝓛.k = k ∧ ∀ x, 𝓛.c x ∈ maximalAtlas 𝓘(ℂ) 1 X ∧
      ∀ w ∈ ball (0 : ℂ) (𝓛.δ x), ω.coeff (𝓛.c x) w = (k x + 1 : ℂ) * w ^ k x := by
  have hN : ∀ x, (Z \ {x})ᶜ ∈ 𝓝 x := fun x =>
    (hZ.subset sdiff_subset).isClosed.isOpen_compl.mem_nhds fun h => h.2 rfl
  choose c hc δ hδ hx hx0 ht hs hco using fun x => exists_normal_form (hω x) (hk x) (hN x)
  have hball : ∀ x, ball 0 (δ x) ⊆ (c x).target := fun x => (ht x).ge
  have hmem : ∀ x, ∀ w ∈ ball (0 : ℂ) (δ x), w ≠ 0 → (c x).symm w ∉ Z := fun x w hw h0 hwZ => by
    have h1 := (c x).map_target (hball x hw)
    refine hs x h1 ⟨hwZ, fun h2 => h0 ?_⟩
    have h3 : (c x).symm w = x := h2
    rw [← (c x).right_inv (hball x hw), h3, hx0]
  refine ⟨⟨k, δ, c, hδ, hx, hx0, hball, hkZ, hmem, fun x w₀ hw₀ h0 => ?_⟩, rfl,
    fun x => ⟨hc x, hco x⟩⟩
  set y := (c x).symm w₀ with hy
  have hky : k y = 0 := hkZ y (hmem x w₀ hw₀ h0)
  have hcont : ContinuousAt (c x).symm w₀ := (c x).continuousAt_symm (hball x hw₀)
  have hcy : ContinuousAt (c y) y := (c y).continuousAt (hx y)
  have hev : ∀ᶠ w in 𝓝 w₀, w ∈ ball (0 : ℂ) (δ x) ∧ (c x).symm w ∈ (c y).source ∧
      c y ((c x).symm w) ∈ ball (0 : ℂ) (δ y) := by
    refine Eventually.and (isOpen_ball.mem_nhds hw₀)
      ((hcont.eventually ((c y).open_source.mem_nhds (hx y))).and ?_)
    refine hcont.eventually (hcy.eventually (isOpen_ball.mem_nhds ?_))
    rw [hx0]; exact mem_ball_self (hδ y)
  obtain ⟨ε, hε, hεb⟩ := Metric.eventually_nhds_iff_ball.1 hev
  have hder : ∀ w ∈ ball w₀ ε, HasDerivAt (fun w => c y ((c x).symm w) - w ^ (k x + 1)) 0 w := by
    intro w hw
    obtain ⟨h1, h2, h3⟩ := hεb w hw
    have hwt := hball x h1
    have ha : AnalyticAt ℂ (c y ∘ (c x).symm) w := by
      have := TauCeti.analyticAt_symm_trans (hc x) (hc y) ((c x).map_target hwt) h2
      rwa [(c x).right_inv hwt] at this
    have h4 := OneForm.coeff_eq_coeff_mul_deriv ω (hc y) (hc x) h2 ((c x).map_target hwt)
    rw [(c x).right_inv hwt, hco x w h1, hco y _ h3, hky] at h4
    simp only [Nat.cast_zero, zero_add, pow_zero, mul_one, one_mul] at h4
    have h5 := ha.differentiableAt.hasDerivAt
    rw [← h4] at h5
    refine (h5.sub (hasDerivAt_pow (k x + 1) w)).congr_deriv ?_
    push_cast; simp
  have hconst := fun w (hw : w ∈ ball w₀ ε) =>
    (convex_ball w₀ ε).is_const_of_fderivWithin_eq_zero (𝕜 := ℂ)
      (f := fun w => c y ((c x).symm w) - w ^ (k x + 1))
      (fun z hz => (hder z hz).differentiableAt.differentiableWithinAt) (fun z hz => by
        rw [fderivWithin_of_isOpen isOpen_ball hz]
        have := (hder z hz).hasFDerivAt.fderiv
        rw [this]; ext; simp) hw (mem_ball_self hε)
  filter_upwards [ball_mem_nhds w₀ hε] with w hw
  have h6 := hconst w hw
  rw [show c y ((c x).symm w₀) = 0 from hx0 y] at h6
  linear_combination h6

/-- **an embedded developed disk is a chart of the maximal atlas**, with `ω = (k + 1) w ^ k dw` -/
theorem exists_natChart {Z : Set X} {𝓛 : FlatLoc X Z}
    (h𝓛 : ∀ x, 𝓛.c x ∈ maximalAtlas 𝓘(ℂ) 1 X ∧
      ∀ w ∈ ball (0 : ℂ) (𝓛.δ x), ω.coeff (𝓛.c x) w = (𝓛.k x + 1 : ℂ) * w ^ 𝓛.k x)
    {x : X} {e : ℂ → X} {R R₁ : ℝ} (he : Exp 𝓛 x e R) (hR : R₁ ≤ R)
    (hinj : InjOn e (ball 0 R₁)) :
    ∃ C ∈ maximalAtlas 𝓘(ℂ) 1 X, C.source = e '' ball 0 R₁ ∧ C.target = ball 0 R₁ ∧
      (∀ w ∈ ball (0 : ℂ) R₁, C.symm w = e w) ∧
      ∀ w ∈ ball (0 : ℂ) R₁, ω.coeff C w = (𝓛.k x + 1 : ℂ) * w ^ 𝓛.k x := by
  -- in the natural chart at `e w` the disk is a translation, resp. the identity
  have hloc : ∀ w ∈ ball (0 : ℂ) R₁, ContinuousAt e w ∧ ∃ (a : ℂ) (θ : ℂ → ℂ) (D : ℂ) (y : X),
      a ∈ ball (0 : ℂ) (𝓛.δ y) ∧ e w ∈ (𝓛.c y).source ∧ 𝓛.c y (e w) = a ∧
        ContDiffAt ℂ 1 θ w ∧ HasDerivAt θ D w ∧ D ≠ 0 ∧ (fun z => 𝓛.c y (e z)) =ᶠ[𝓝 w] θ ∧
          (𝓛.k y + 1 : ℂ) * a ^ 𝓛.k y * D = (𝓛.k x + 1 : ℂ) * w ^ 𝓛.k x := by
    intro w hw
    have hwR := ball_subset_ball hR hw
    refine ⟨he.continuousAt hwR, ?_⟩
    by_cases h0 : w = 0
    · subst h0
      refine ⟨0, id, 1, x, mem_ball_self (𝓛.δ_pos x), ?_, ?_, contDiffAt_id, hasDerivAt_id 0,
        one_ne_zero, ?_, by simp⟩
      · rw [he.zero]; exact 𝓛.mem x
      · rw [he.zero, 𝓛.c_self]
      · filter_upwards [he.germ, isOpen_ball.mem_nhds (mem_ball_self (𝓛.δ_pos x))] with z h1 h2
        rw [h1, (𝓛.c x).right_inv (𝓛.ball_sub x h2)]; rfl
    · have hs := he.sol w hwR h0
      have hd : HasDerivAt (fun z : ℂ => z ^ (𝓛.k x + 1) - w ^ (𝓛.k x + 1))
          ((𝓛.k x + 1 : ℂ) * w ^ 𝓛.k x) w :=
        ((hasDerivAt_pow (𝓛.k x + 1) w).sub_const _).congr_deriv (by push_cast; simp)
      refine ⟨0, _, _, e w, mem_ball_self (𝓛.δ_pos _), 𝓛.mem _, 𝓛.c_self _, ?_, hd, ?_, hs.dev, ?_⟩
      · fun_prop
      · exact mul_ne_zero (Nat.cast_add_one_ne_zero _) (pow_ne_zero _ h0)
      · rw [𝓛.k_zero _ hs.notMem]; simp
  obtain ⟨C, hC, hCs, hCt, hCe⟩ := exists_chart_of_param isOpen_ball hinj fun w hw => by
    obtain ⟨h1, a, θ, D, y, -, h2, -, h3, h4, h5, h6, -⟩ := hloc w hw
    exact ⟨h1, 𝓛.c y, (h𝓛 y).1, h2, h3.congr_of_eventuallyEq h6, by
      rw [h6.deriv_eq, h4.deriv]; exact h5⟩
  refine ⟨C, hC, hCs, hCt, hCe, fun w hw => ?_⟩
  obtain ⟨h1, a, θ, D, y, ha, h2, h2a, h3, h4, h5, h6, h7⟩ := hloc w hw
  have hwt : w ∈ C.target := by rw [hCt]; exact hw
  have h8 := OneForm.coeff_eq_coeff_mul_deriv ω (h𝓛 y).1 hC (by rw [hCe w hw]; exact h2)
    (C.map_target hwt)
  have h9 : (𝓛.c y ∘ C.symm) =ᶠ[𝓝 w] θ := by
    filter_upwards [h6, isOpen_ball.mem_nhds hw] with z hz hz'
    rw [Function.comp_apply, hCe z hz']; exact hz
  rw [C.right_inv hwt, h9.deriv_eq, h4.deriv, hCe w hw, h2a, (h𝓛 y).2 a ha, h7] at h8
  exact h8

end Sat13
end RationalBilliards
