/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Hodge.FormsUnderAffineMaps
import RationalBilliards.Strata.NaturalChartsSystole
import RationalBilliards.Sec13_MarkedPoints.CyclicCover

/-!
# Lemma 13.1, uniqueness of the deck group

"On any surface there is at most one such subgroup of order three.  Indeed, the group of translation
automorphisms fixing a specified zero of order `a` embeds, by its germ, into the cyclic group of
rotations of order `a+1` in a local coordinate with form `w^a dw`.  This germ is faithful, by
analytic continuation" (tex 5131–5136).

* `exists_germ`: near a fixed point a translation automorphism is `w ↦ ζ w` in the natural
  coordinate, `ζ^{a+1} = 1`;
* `eq_id_of_germ`: a translation automorphism that is the identity near one point is the identity;
* `IsDeckThree.eq_or_eq`: two generators of groups of order three are equal or inverse;
* `uniqueDeckThree`: so a surface with one such group has only one; in particular the deck group of
  `X̃ → X` is the unique one (`IsTripleCover.uniqueDeckThree`).
-/

open Set Filter Topology Metric Dynamics
open scoped Manifold MatrixGroups

namespace RationalBilliards
namespace Sec13

/-! ## A lemma on one complex variable -/

/-- a holomorphic function with `d(F^{k+1}) = d(w^{k+1})`, `F(0) = 0` is a rotation -/
lemma root_lemma {F : ℂ → ℂ} {R : ℝ} (hR : 0 < R) (hF : DifferentiableOn ℂ F (ball 0 R))
    (h0 : F 0 = 0) (k : ℕ)
    (h : ∀ w ∈ ball (0 : ℂ) R, w ≠ 0 → F w ^ k * deriv F w = w ^ k) :
    ∃ ζ : ℂ, ζ ^ (k + 1) = 1 ∧ ∀ w ∈ ball (0 : ℂ) R, F w = ζ * w := by
  have hb : IsOpen (ball (0 : ℂ) R) := isOpen_ball
  have h0b : (0 : ℂ) ∈ ball (0 : ℂ) R := mem_ball_self hR
  have hpre : IsPreconnected (ball (0 : ℂ) R) := (convex_ball _ _).isPreconnected
  have hd : ∀ w ∈ ball (0 : ℂ) R, HasDerivAt F (deriv F w) w := fun w hw =>
    ((hF w hw).differentiableAt (hb.mem_nhds hw)).hasDerivAt
  -- a set identity on the punctured ball extends to the centre
  have hext : ∀ {A B : ℂ → ℂ}, ContinuousOn A (ball 0 R) → ContinuousOn B (ball 0 R) →
      (∀ w ∈ ball (0 : ℂ) R, w ≠ 0 → A w = B w) → ∀ w ∈ ball (0 : ℂ) R, A w = B w := by
    intro A B hA hB hAB w hw
    by_cases hw0 : w = 0
    · subst hw0
      have h1 : Tendsto A (𝓝[≠] 0) (𝓝 (A 0)) :=
        ((hA 0 h0b).continuousAt (hb.mem_nhds h0b)).tendsto.mono_left nhdsWithin_le_nhds
      have h2 : Tendsto B (𝓝[≠] 0) (𝓝 (B 0)) :=
        ((hB 0 h0b).continuousAt (hb.mem_nhds h0b)).tendsto.mono_left nhdsWithin_le_nhds
      refine tendsto_nhds_unique (h1.congr' ?_) h2
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (hb.mem_nhds h0b)] with z hz hz'
      exact hAB z hz' hz
    · exact hAB w hw hw0
  have hdc : ContinuousOn (deriv F) (ball 0 R) := (hF.deriv hb).continuousOn
  have h' : ∀ w ∈ ball (0 : ℂ) R, F w ^ k * deriv F w = w ^ k :=
    hext ((hF.continuousOn.pow k).mul hdc) (continuous_pow k).continuousOn h
  -- `F^{k+1} = w^{k+1}`
  have hpow : ∀ w ∈ ball (0 : ℂ) R, F w ^ (k + 1) = w ^ (k + 1) := by
    have hG : ∀ w ∈ ball (0 : ℂ) R, HasDerivAt (fun w => F w ^ (k + 1) - w ^ (k + 1)) 0 w := by
      intro w hw
      have h1 := ((hd w hw).pow (k + 1)).sub (hasDerivAt_pow (k + 1) w)
      refine h1.congr_deriv ?_
      have := h' w hw
      simp only [Nat.add_sub_cancel]
      rw [mul_assoc, this, sub_self]
    intro w hw
    have h1 := hb.is_const_of_deriv_eq_zero hpre
      (fun w hw => (hG w hw).differentiableAt.differentiableWithinAt)
      (fun w hw => (hG w hw).deriv) hw h0b
    simp only [h0, ne_eq, Nat.add_eq_zero_iff, one_ne_zero, and_false, not_false_eq_true, zero_pow,
      sub_self] at h1
    exact sub_eq_zero.1 h1
  -- the quotient
  let r := dslope F 0
  have hr : DifferentiableOn ℂ r (ball 0 R) :=
    (Complex.differentiableOn_dslope (hb.mem_nhds h0b)).2 hF
  have hrw : ∀ w, F w = r w * w := fun w => by
    have := sub_smul_dslope F 0 w
    rw [h0, sub_zero, sub_zero, smul_eq_mul] at this
    rw [← this, mul_comm]
  have hr1 : ∀ w ∈ ball (0 : ℂ) R, r w ^ (k + 1) = 1 := by
    refine hext (hr.continuousOn.pow _) continuousOn_const fun w hw hw0 => ?_
    have h1 := hpow w hw
    rw [hrw, mul_pow] at h1
    exact mul_right_cancel₀ (pow_ne_zero (k + 1) hw0) (h1.trans (one_mul _).symm)
  have hrd : ∀ w ∈ ball (0 : ℂ) R, deriv r w = 0 := fun w hw => by
    have h1 := (((hr w hw).differentiableAt (hb.mem_nhds hw)).hasDerivAt).pow (k + 1)
    have h2 : HasDerivAt (fun w => r w ^ (k + 1)) 0 w :=
      (hasDerivAt_const w (1 : ℂ)).congr_of_eventuallyEq
        (by filter_upwards [hb.mem_nhds hw] with z hz using hr1 z hz)
    have h3 := h1.unique h2
    have h4 : r w ≠ 0 := fun h => by
      have := hr1 w hw
      rw [h, zero_pow (Nat.succ_ne_zero k)] at this
      exact zero_ne_one this
    have h5 : ((k + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.succ_ne_zero k)
    exact (mul_eq_zero.1 h3).resolve_left (mul_ne_zero h5 (pow_ne_zero _ h4))
  refine ⟨r 0, hr1 0 h0b, fun w hw => ?_⟩
  rw [hrw w, hb.is_const_of_deriv_eq_zero hpre hr hrd hw h0b]

/-! ## Translation automorphisms near a fixed point -/

open Cx Sat13 Sat14 TauCeti.RiemannSurface

variable {S₀ : Type} [TopologicalSpace S₀] [T2Space S₀] [CompactSpace S₀] [ConnectedSpace S₀]
  [bc : ChartedSpace ℂ S₀] [IsManifold 𝓘(ℝ, ℂ) ((⊤ : ℕ∞) : WithTop ℕ∞) S₀] {m : ℕ}
  {p₀ : Fin m → S₀} {κ : Fin m → ℕ} {α : TranslationStructure S₀ p₀ κ}

/-- a translation automorphism preserves the form, off the zeros -/
lemma pull_eq {f : S₀ ≃ₜ S₀} (h : IsAffineHomeo α α 1 f) {y : S₀} (hy : y ∉ range p₀) :
    pull (α := α) f α.ω y = α.ω y := by
  have key : ∀ v : ℂ, (show ℂ →L[ℂ] ℂ from pull (α := α) f α.ω y)
      ((show ℂ →L[ℝ] ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (toC α) y) v) =
      (show ℂ →L[ℂ] ℂ from α.ω y)
        ((show ℂ →L[ℝ] ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (toC α) y) v) := fun v => by
    rw [pull_apply h α.ω (h.mdifferentiableAt hy) v]
    have h1 := h.form y hy v
    rw [Matrix.one_mulVec] at h1
    exact Complex.ext (congrFun h1 0) (congrFun h1 1)
  have h1 := (contMDiff_toC α y).mdifferentiableAt one_ne_zero
  have h2 := (contMDiff_ofC α (toC α y)).mdifferentiableAt one_ne_zero
  have h3 := HasMFDerivAt.comp (toC α y) (g := toC α) (f := ofC α) h1.hasMFDerivAt h2.hasMFDerivAt
  have h4 : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (toC α ∘ ofC α) (toC α y)
      (ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, ℂ) (toC α y))) := hasMFDerivAt_id _
  have h5 := hasMFDerivAt_unique h3 h4
  refine ContinuousLinearMap.ext fun u => ?_
  have h6 := key ((show ℂ →L[ℝ] ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (ofC α) (toC α y)) u)
  have h7 : (show ℂ →L[ℝ] ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (toC α) y)
      ((show ℂ →L[ℝ] ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (ofC α) (toC α y)) u) = u :=
    congrArg (fun L : ℂ →L[ℝ] ℂ => L u) h5
  rw [h7] at h6
  exact h6

/-- **The germ of a translation automorphism at a fixed point** (tex 5132–5135): in the natural
coordinate `c` with form `(k+1) w^k dw` it is a rotation `w ↦ ζ w` with `ζ^{k+1} = 1` -/
theorem exists_germ {f : S₀ ≃ₜ S₀} (h : IsAffineHomeo α α 1 f) {𝓛 : FlatLoc S₀ (range p₀)}
    (h𝓛 : IsNatural α 𝓛) {x : S₀} (hx : f x = x) :
    ∃ ζ : ℂ, ζ ^ (𝓛.k x + 1) = 1 ∧ ∀ᶠ y in 𝓝 x, y ∈ (𝓛.c x).source ∧ f y ∈ (𝓛.c x).source ∧
      𝓛.c x (f y) = ζ * 𝓛.c x y := by
  obtain ⟨hcm, hco⟩ := h𝓛.2 x
  set c := 𝓛.c x with hc
  have hxs : x ∈ c.source := 𝓛.mem x
  have hcx : c x = 0 := 𝓛.c_self x
  have hc0 : c.symm 0 = x := 𝓛.symm_zero x
  -- a disk on which everything is defined
  have h1 : ∀ᶠ w in 𝓝 (0 : ℂ), w ∈ c.target ∧ f (c.symm w) ∈ c.source ∧
      f (c.symm w) ∈ c.symm '' ball 0 (𝓛.δ x) := by
    have t1 : Tendsto (fun w => f (c.symm w)) (𝓝 0) (𝓝 x) := by
      have h2 := (f.continuous.tendsto (c.symm 0)).comp
        (𝓛.continuousAt_symm x (mem_ball_self (𝓛.δ_pos x))).tendsto
      rwa [hc0, hx] at h2
    have h0t : (0 : ℂ) ∈ c.target := by rw [← hcx]; exact c.map_source hxs
    have h3 : c.symm '' ball 0 (𝓛.δ x) ∈ 𝓝 x :=
      (c.symm.isOpen_image_of_subset_source isOpen_ball (𝓛.ball_sub x)).mem_nhds
        ⟨0, mem_ball_self (𝓛.δ_pos x), hc0⟩
    filter_upwards [c.open_target.mem_nhds h0t, t1.eventually (c.open_source.mem_nhds hxs),
      t1.eventually h3] with w a1 a2 a3 using ⟨a1, a2, a3⟩
  obtain ⟨R₀, hR₀, hball⟩ := Metric.eventually_nhds_iff_ball.1 h1
  set R := min R₀ (𝓛.δ x) with hR
  have hRp : 0 < R := lt_min hR₀ (𝓛.δ_pos x)
  have hsub : ball (0 : ℂ) R ⊆ ball 0 R₀ := ball_subset_ball (min_le_left _ _)
  have hsub' : ball (0 : ℂ) R ⊆ ball 0 (𝓛.δ x) := ball_subset_ball (min_le_right _ _)
  let F : ℂ → ℂ := fun w => c (f (c.symm w))
  let c' : OpenPartialHomeomorph (Cx α) ℂ := c
  have hcm' : c' ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 (Cx α) := hcm
  have hF : ∀ w ∈ ball (0 : ℂ) R, DifferentiableAt ℂ F w := by
    intro w hw
    obtain ⟨a1, a2, -⟩ := hball w (hsub hw)
    have b1 : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (mapC α α f) (c'.symm w) :=
      mdifferentiableAt_of_affine h _
    have b2 : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) c'.symm w :=
      mdifferentiableAt_symm_of_mem_maximalAtlas hcm' a1
    have b3 : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) c' (mapC α α f (c'.symm w)) :=
      mdifferentiableAt_of_mem_maximalAtlas hcm' a2
    have b4 := MDifferentiableAt.comp (M' := Cx α) (M'' := Cx α) (I' := 𝓘(ℂ)) (I'' := 𝓘(ℂ)) w b1 b2
    have b5 := MDifferentiableAt.comp (M' := Cx α) (I' := 𝓘(ℂ)) (I'' := 𝓘(ℂ)) w b3 b4
    exact mdifferentiableAt_iff_differentiableAt.1 b5
  have hrel : ∀ w ∈ ball (0 : ℂ) R, w ≠ 0 → F w ^ 𝓛.k x * deriv F w = w ^ 𝓛.k x := by
    intro w hw hw0
    obtain ⟨a1, a2, u, hu, hu'⟩ := hball w (hsub hw)
    have hy : c.symm w ∉ range p₀ := 𝓛.notMem x w (hsub' hw) hw0
    have e1 := Pull.coeff_pullback (X := Cx α) (Y := Cx α) (om α) (f := mapC α α f)
      (x := c'.symm w) (e := c') (d := c') hcm' hcm' (c'.map_target a1) a2
      (mdifferentiableAt_of_affine h _)
    have e2 : (Pull.pullback (X := Cx α) (Y := Cx α) (om α) (mapC α α f)).coeff c' w =
        (om α).coeff c' w := by
      unfold OneForm.coeff
      exact congrArg (fun L : ℂ →L[ℂ] ℂ => L _) (pull_eq h hy)
    have e3 : c' (c'.symm w) = w := c'.right_inv a1
    rw [e3, e2] at e1
    have e4 : F w = u := by
      show c (f (c.symm w)) = u
      rw [← hu']; exact c.right_inv (𝓛.ball_sub x hu)
    have e5 : (om α).coeff c' (F w) = (𝓛.k x + 1 : ℂ) * F w ^ 𝓛.k x := by
      rw [e4]; exact hco u hu
    have e6 : (om α).coeff c' w = (𝓛.k x + 1 : ℂ) * w ^ 𝓛.k x := hco w (hsub' hw)
    have e7 : (𝓛.k x + 1 : ℂ) * w ^ 𝓛.k x = (𝓛.k x + 1 : ℂ) * F w ^ 𝓛.k x * deriv F w := by
      rw [← e6, ← e5]; exact e1
    have h5 : (𝓛.k x + 1 : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (𝓛.k x)
    rw [mul_assoc] at e7
    exact (mul_left_cancel₀ h5 e7).symm
  have hF0 : F 0 = 0 := by show c (f (c.symm 0)) = 0; rw [hc0, hx, hcx]
  obtain ⟨ζ, hζ, hζF⟩ := root_lemma hRp (fun w hw => (hF w hw).differentiableWithinAt) hF0 _ hrel
  refine ⟨ζ, hζ, ?_⟩
  have t1 : Tendsto c (𝓝 x) (𝓝 0) := by
    have := (c.continuousAt hxs).tendsto; rwa [hcx] at this
  filter_upwards [c.open_source.mem_nhds hxs, t1.eventually (ball_mem_nhds 0 hRp),
    (f.continuous.tendsto x).eventually (by rw [hx]; exact c.open_source.mem_nhds hxs)]
    with y y1 y2 y3
  refine ⟨y1, y3, ?_⟩
  have := hζF _ y2
  simp only [F] at this
  rwa [c.left_inv y1] at this

omit [T2Space S₀] [CompactSpace S₀] [ConnectedSpace S₀] bc
  [IsManifold 𝓘(ℝ, ℂ) ((⊤ : ℕ∞) : WithTop ℕ∞) S₀] in
/-- the identity near a point, from the germ -/
lemma eventually_eq_of_one {f : S₀ → S₀} {c : OpenPartialHomeomorph S₀ ℂ} {x : S₀}
    (h : ∀ᶠ y in 𝓝 x, y ∈ c.source ∧ f y ∈ c.source ∧ c (f y) = 1 * c y) :
    ∀ᶠ y in 𝓝 x, f y = y := by
  filter_upwards [h] with y ⟨h1, h2, h3⟩
  exact c.injOn h2 h1 (by rw [h3, one_mul])

/-- **"This germ is faithful, by analytic continuation"** (tex 5135–5136): a translation
automorphism that is the identity near one point is the identity -/
theorem eq_id_of_germ {f : S₀ ≃ₜ S₀} (h : IsAffineHomeo α α 1 f) {x₀ : S₀}
    (h0 : ∀ᶠ y in 𝓝 x₀, f y = y) (x : S₀) : f x = x := by
  obtain ⟨𝓛, h𝓛⟩ := exists_natural α
  let E : Set S₀ := {x | ∀ᶠ y in 𝓝 x, f y = y}
  have hEo : IsOpen E := isOpen_iff_mem_nhds.2 fun x hx => eventually_eventually_nhds.2 hx
  have hfix : IsClosed {y | f y = y} := isClosed_eq f.continuous continuous_id
  have hEc : IsClosed E := by
    refine isClosed_iff_frequently.2 fun x hx => ?_
    have hxf : f x = x := hfix.mem_of_frequently_of_tendsto
      (hx.mono fun y hy => (show f y = y from (hy : ∀ᶠ z in 𝓝 y, f z = z).self_of_nhds)) tendsto_id
    obtain ⟨ζ, -, hζ⟩ := exists_germ h h𝓛 hxf
    obtain ⟨y, hyE, y1, -, y3⟩ := (hx.and_eventually hζ).exists
    by_cases hyx : 𝓛.c x y = 0
    · have : y = x := (𝓛.c x).injOn y1 (𝓛.mem x) (by rw [hyx, 𝓛.c_self])
      rwa [this] at hyE
    · have h1 : f y = y := (hyE : ∀ᶠ z in 𝓝 y, f z = z).self_of_nhds
      rw [h1] at y3
      have h2 : ζ = 1 := by
        have : (1 : ℂ) * 𝓛.c x y = ζ * 𝓛.c x y := by rw [one_mul]; exact y3
        exact (mul_right_cancel₀ hyx this).symm
      subst h2
      exact eventually_eq_of_one hζ
  have h1 : E = univ := IsClopen.eq_univ ⟨hEc, hEo⟩ ⟨x₀, h0⟩
  have h2 : x ∈ E := by rw [h1]; trivial
  exact (h2 : ∀ᶠ z in 𝓝 x, f z = z).self_of_nhds

/-! ## Uniqueness -/

/-- **Uniqueness in Lemma 13.1** (tex 5131–5136): two translation automorphisms of order three that
fix the zeros are equal or inverse -/
theorem IsDeckThree.eq_or_eq [Nonempty (Fin m)] {τ τ' : S₀ ≃ₜ S₀} (h : IsDeckThree α τ)
    (h' : IsDeckThree α τ') : τ' = τ ∨ τ' = τ.symm := by
  obtain ⟨𝓛, h𝓛⟩ := exists_natural α
  obtain ⟨i⟩ := ‹Nonempty (Fin m)›
  set p := p₀ i
  set c := 𝓛.c p with hc
  -- the multiplier of a generator is a primitive third root of unity
  have key : ∀ {σ : S₀ ≃ₜ S₀}, IsDeckThree α σ → ∃ ζ : ℂ, ζ ^ 2 + ζ + 1 = 0 ∧
      ∀ᶠ y in 𝓝 p, y ∈ c.source ∧ σ y ∈ c.source ∧ c (σ y) = ζ * c y := by
    intro σ hσ
    have hp : σ p = p := hσ.aut.map_marked i
    obtain ⟨ζ, -, hζ⟩ := exists_germ hσ.aut h𝓛 hp
    refine ⟨ζ, ?_, hζ⟩
    have ht : Tendsto σ (𝓝 p) (𝓝 p) := by
      have := σ.continuous.tendsto p; rwa [hp] at this
    have hne : ζ ≠ 1 := by
      rintro rfl
      obtain ⟨x, hx⟩ := hσ.ne
      exact hx (eq_id_of_germ hσ.aut (eventually_eq_of_one hζ) x)
    have hcube : ζ ^ 3 = 1 := by
      have h3 : ∀ᶠ y in 𝓝 p, c y = ζ ^ 3 * c y := by
        filter_upwards [hζ, ht.eventually hζ, (ht.comp ht).eventually hζ] with y a b d
        have e := d.2.2
        simp only [Function.comp_apply] at e
        have b' := b.2.2
        have a' := a.2.2
        rw [hσ.cube, b', a'] at e
        refine e.trans ?_
        ring
      -- there is a point near `p` with `c y ≠ 0`
      have h4 : ∀ᶠ w in 𝓝 (0 : ℂ), w = ζ ^ 3 * w := by
        have h0t : (0 : ℂ) ∈ c.target := by
          rw [← 𝓛.c_self p]; exact c.map_source (𝓛.mem p)
        have t := (𝓛.continuousAt_symm p (mem_ball_self (𝓛.δ_pos p))).tendsto
        rw [𝓛.symm_zero] at t
        filter_upwards [t.eventually h3, c.open_target.mem_nhds h0t] with w e1 e2
        rwa [c.right_inv e2] at e1
      obtain ⟨r, hr, hb⟩ := Metric.eventually_nhds_iff_ball.1 h4
      have h5 := hb ((r / 2 : ℝ) : ℂ) (by
        rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg (by positivity)]; linarith)
      have h6 : ((r / 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (half_pos hr).ne'
      exact (mul_right_cancel₀ h6 (by rw [one_mul]; exact h5)).symm
    have h7 : (ζ - 1) * (ζ ^ 2 + ζ + 1) = 0 := by linear_combination hcube
    exact (mul_eq_zero.1 h7).resolve_left (sub_ne_zero.2 hne)
  obtain ⟨ζ, hζ, hg⟩ := key h
  obtain ⟨ζ', hζ', hg'⟩ := key h'
  have hp : τ p = p := h.aut.map_marked i
  have hp' : τ' p = p := h'.aut.map_marked i
  have ht : Tendsto τ (𝓝 p) (𝓝 p) := by have := τ.continuous.tendsto p; rwa [hp] at this
  have ht' : Tendsto τ' (𝓝 p) (𝓝 p) := by have := τ'.continuous.tendsto p; rwa [hp'] at this
  have h8 : (ζ' - ζ) * (ζ' + ζ + 1) = 0 := by linear_combination hζ' - hζ
  rcases mul_eq_zero.1 h8 with h9 | h9
  · -- the same germ
    left
    have h1 : IsAffineHomeo α α 1 (τ'.trans τ.symm) := by
      have := h'.aut.trans h.symm.aut
      rwa [Matrix.one_mul] at this
    have h2 : ∀ᶠ y in 𝓝 p, (τ'.trans τ.symm) y = y := by
      filter_upwards [hg, hg'] with y a b
      rw [Homeomorph.trans_apply, Homeomorph.symm_apply_eq]
      exact c.injOn b.2.1 a.2.1 (by rw [b.2.2, a.2.2, sub_eq_zero.1 h9])
    refine Homeomorph.ext fun x => ?_
    have := eq_id_of_germ h1 h2 x
    rwa [Homeomorph.trans_apply, Homeomorph.symm_apply_eq] at this
  · -- the inverse germ
    right
    have h1 : IsAffineHomeo α α 1 (τ'.trans τ) := by
      have := h'.aut.trans h.aut
      rwa [Matrix.one_mul] at this
    have h2 : ∀ᶠ y in 𝓝 p, (τ'.trans τ) y = y := by
      filter_upwards [hg', ht'.eventually hg] with y a b
      rw [Homeomorph.trans_apply]
      refine c.injOn b.2.1 a.1 ?_
      rw [b.2.2, a.2.2, ← mul_assoc]
      have : ζ * ζ' = 1 := by linear_combination ζ * h9 - hζ
      rw [this, one_mul]
    refine Homeomorph.ext fun x => ?_
    have := eq_id_of_germ h1 h2 x
    rw [Homeomorph.trans_apply] at this
    rw [eq_comm, Homeomorph.symm_apply_eq, this]

/-- a surface with one group of order three of translation automorphisms fixing the zeros has only
one -/
theorem IsDeckThree.unique [Nonempty (Fin m)] {τ : S₀ ≃ₜ S₀} (h : IsDeckThree α τ) :
    UniqueDeckThree α := ⟨τ, h, fun _ h' => h.eq_or_eq h'⟩

/-- **Lemma 13.1, first sentence** (tex 5118–5119): "The deck group of `X̃ → X` is the unique group
of order three of translation automorphisms of `X̃` fixing each zero" -/
theorem IsTripleCover.uniqueDeckThree {T₀ : Type} [TopologicalSpace T₀] [T2Space T₀]
    [CompactSpace T₀] [ConnectedSpace T₀] [ChartedSpace ℂ T₀]
    [IsManifold 𝓘(ℝ, ℂ) ((⊤ : ℕ∞) : WithTop ℕ∞) T₀] [Nonempty (Fin m)] {q₀ : Fin m → T₀}
    {α' : TranslationStructure T₀ q₀ (upOrder κ)} {π : T₀ → S₀} {τ : T₀ ≃ₜ T₀}
    (h : IsTripleCover α' α π τ) : UniqueDeckThree α' := h.deck.unique

end Sec13
end RationalBilliards
