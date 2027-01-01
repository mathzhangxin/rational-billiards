/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Strata.Moduli

/-!
# A local lower bound of the lengths of saddle connections (Section 2.3)

The systole is bounded below on compact sets of surfaces.  The paper reads this in [NRW20,
Theorem 2.3]; here it is proved by hand from the definitions of PaperLib, so that Theorem 1.10 does
not use that theorem for it.

The local facts (`exists_prim_ball`, `exists_local_prim`, `covector_inj`, `eta`) are in
`Strata/FormNearPoint.lean`.

* `pathVelocity_eq`: the velocity of a path in the chart;
  `continuousOn_eta`: joint continuity for a continuous family;
* `saddle_lb_of_annulus`: a saddle connection that leaves the disc about its starting point crosses
  an annulus, where the form is bounded below; one that stays in the disc has holonomy zero;
* `local_saddle_lb`: a positive lower bound of all lengths, for all nearby parameters.
-/

open Set Filter Topology Metric Dynamics
open scoped Manifold ContDiff

namespace RationalBilliards
namespace Sat10Top

variable {S₀ : Type} [TopologicalSpace S₀] [T2Space S₀] [CompactSpace S₀] [ConnectedSpace S₀]
  [bc : ChartedSpace ℂ S₀] [IsManifold 𝓘(ℝ, ℂ) ((⊤ : ℕ∞) : WithTop ℕ∞) S₀] {m : ℕ}
  {p₀ : Fin m → S₀} {κ : Fin m → ℕ}

/-- **The velocity of a path in the chart** -/
theorem pathVelocity_eq (α : TranslationStructure S₀ p₀ κ) {c : OpenPartialHomeomorph S₀ ℂ}
    (hc : c ∈ atlas ℂ S₀) {γ : ℝ → S₀} {t : ℝ} (hγ : MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ, ℂ) γ t)
    (ht : γ t ∈ c.source) :
    ∃ v : ℂ, HasDerivAt (fun s => c (γ s)) v t ∧ pathVelocity α γ t = eta α c (c (γ t)) v := by
  have h2 : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) c (γ t) := mdifferentiableAt_atlas hc ht
  have hζ : MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ, ℂ) (c ∘ γ) t := h2.comp t hγ
  have h1 : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) c.symm ((c ∘ γ) t) :=
    mdifferentiableAt_atlas_symm hc (c.map_source ht)
  have hev : γ =ᶠ[𝓝 t] c.symm ∘ (c ∘ γ) := by
    filter_upwards [hγ.continuousAt.preimage_mem_nhds (c.open_source.mem_nhds ht)] with s hs
    exact (c.left_inv hs).symm
  let C : S₀ → ℂ → ℂ := fun x v => α.complexCovector x v
  have h3 := hev.mfderiv_eq (I := 𝓘(ℝ)) (I' := 𝓘(ℝ, ℂ))
  have h4 := mfderiv_comp t h1 hζ
  let D : ℝ →L[ℝ] ℂ := mfderiv 𝓘(ℝ) 𝓘(ℝ, ℂ) (c ∘ γ) t
  have hD : HasFDerivAt (fun s => c (γ s)) D t := hζ.hasMFDerivAt.hasFDerivAt
  refine ⟨D 1, hD.hasDerivAt, ?_⟩
  · rw [eta_apply]
    have e1 : pathVelocity α γ t =
        C (γ t) ((show ℝ →L[ℝ] ℂ from mfderiv 𝓘(ℝ) 𝓘(ℝ, ℂ) γ t) 1) := rfl
    have e2 : (show ℝ →L[ℝ] ℂ from mfderiv 𝓘(ℝ) 𝓘(ℝ, ℂ) γ t) 1 =
        (show ℂ →L[ℝ] ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) c.symm (c (γ t)))
          ((show ℝ →L[ℝ] ℂ from mfderiv 𝓘(ℝ) 𝓘(ℝ, ℂ) (c ∘ γ) t) 1) := by
      have := congrArg (fun L : ℝ →L[ℝ] ℂ => L 1) (h3.trans h4)
      exact this
    rw [e1, e2]
    change C (γ t) _ = C (c.symm (c (γ t))) _
    rw [c.left_inv ht]
    rfl

/-- the form of a continuous family is jointly continuous -/
theorem continuousOn_eta {T : Type*} [TopologicalSpace T] {β : T → TranslationStructure S₀ p₀ κ}
    (hβ : TranslationStructure.IsContinuousFamily β) {c : OpenPartialHomeomorph S₀ ℂ}
    (hc : c ∈ atlas ℂ S₀) :
    ContinuousOn (fun q : T × (ℂ × ℂ) => eta (β q.1) c q.2.1 q.2.2)
      (univ ×ˢ (c.target ×ˢ univ)) := by
  have h1 : ∀ v : ℂ, ContinuousOn (fun q : T × (ℂ × ℂ) => eta (β q.1) c q.2.1 v)
      (univ ×ˢ (c.target ×ˢ univ)) := by
    intro v
    have h2 : ContinuousOn (fun q : T × (ℂ × ℂ) => (β q.1).realCovector (c.symm q.2.1)
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) c.symm q.2.1 ((NormedSpace.fromTangentSpace q.2.1).symm v)))
        (univ ×ˢ (c.target ×ˢ univ)) :=
      (hβ c hc v).comp (f := fun q : T × (ℂ × ℂ) => (q.1, q.2.1)) (by fun_prop)
        fun q hq => ⟨trivial, hq.2.1⟩
    have h3 : ∀ q : T × (ℂ × ℂ), eta (β q.1) c q.2.1 v =
        (((β q.1).realCovector (c.symm q.2.1)
          (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) c.symm q.2.1 ((NormedSpace.fromTangentSpace q.2.1).symm v)) 0 :
            ℝ) : ℂ) + (((β q.1).realCovector (c.symm q.2.1)
          (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) c.symm q.2.1 ((NormedSpace.fromTangentSpace q.2.1).symm v)) 1 :
            ℝ) : ℂ) * Complex.I := by
      intro q
      rw [eta_apply]
      exact (Complex.re_add_im _).symm
    simp_rw [h3]
    have h4 := continuousOn_pi.1 h2 0
    have h5 := continuousOn_pi.1 h2 1
    exact (Complex.continuous_ofReal.comp_continuousOn h4).add
      ((Complex.continuous_ofReal.comp_continuousOn h5).mul continuousOn_const)
  have h2 : ∀ q : T × (ℂ × ℂ), eta (β q.1) c q.2.1 q.2.2 =
      q.2.2.re • eta (β q.1) c q.2.1 1 + q.2.2.im • eta (β q.1) c q.2.1 Complex.I := by
    intro q
    rw [← map_smul, ← map_smul, ← map_add]
    congr 1
    simp only [Complex.real_smul, mul_one]
    exact (Complex.re_add_im _).symm
  simp_rw [h2]
  have h3 : ContinuousOn (fun q : T × (ℂ × ℂ) => q.2.2.re) (univ ×ˢ (c.target ×ˢ univ)) :=
    (Complex.continuous_re.comp (continuous_snd.comp continuous_snd)).continuousOn
  have h4 : ContinuousOn (fun q : T × (ℂ × ℂ) => q.2.2.im) (univ ×ˢ (c.target ×ˢ univ)) :=
    (Complex.continuous_im.comp (continuous_snd.comp continuous_snd)).continuousOn
  exact (h3.smul (h1 1)).add (h4.smul (h1 Complex.I))

/-! ## 4. The local lower bound of the lengths of saddle connections -/

/-- a mean value inequality on a segment, derivatives being needed in the interior only -/
lemma norm_sub_le_segment {f : ℝ → ℂ} {a b C : ℝ} (hab : a < b) (hf : ContinuousOn f (Icc a b))
    (hd : ∀ s ∈ Ioo a b, ∃ v, HasDerivAt f v s ∧ ‖v‖ ≤ C) : ‖f b - f a‖ ≤ C * (b - a) := by
  choose! f' h1 h2 using hd
  let u := f b - f a
  let L : ℂ →L[ℝ] ℝ := innerSL ℝ u
  have hL : ∀ z, L z = inner ℝ u z := fun z => rfl
  obtain ⟨ξ, hξ, h⟩ := exists_hasDerivAt_eq_slope (fun s => L (f s)) (fun s => L (f' s)) hab
    (L.continuous.comp_continuousOn hf)
    (fun s hs => L.hasFDerivAt.comp_hasDerivAt s (h1 s hs))
  have hba : 0 < b - a := sub_pos.2 hab
  rw [eq_div_iff hba.ne', ← map_sub, hL, hL, real_inner_self_eq_norm_sq] at h
  have h3 : inner ℝ u (f' ξ) ≤ ‖u‖ * C :=
    (real_inner_le_norm _ _).trans (by gcongr; exact h2 ξ hξ)
  have h4 : ‖u‖ ^ 2 ≤ ‖u‖ * (C * (b - a)) := by
    rw [← h]; nlinarith [mul_le_mul_of_nonneg_right h3 hba.le]
  rcases (norm_nonneg u).eq_or_lt with h5 | h5
  · have hC : 0 ≤ C := (norm_nonneg _).trans (h2 ξ hξ)
    change ‖u‖ ≤ _
    rw [← h5]; positivity
  · exact le_of_mul_le_mul_left (by rw [← sq]; exact h4) h5

/-- a uniform lower bound of the form on a compact annulus, for all nearby parameters -/
theorem exists_annulus_lb {T : Type*} [TopologicalSpace T]
    {β : T → TranslationStructure S₀ p₀ κ} (hβ : TranslationStructure.IsContinuousFamily β)
    {c : OpenPartialHomeomorph S₀ ℂ} (hc : c ∈ atlas ℂ S₀) (t₀ : T) {K : Set ℂ}
    (hK : IsCompact K) (hKt : K ⊆ c.target) (hKp : ∀ z ∈ K, c.symm z ∉ range p₀) :
    ∃ m > 0, ∀ᶠ t in 𝓝 t₀, ∀ z ∈ K, ∀ v : ℂ, m * ‖v‖ ≤ ‖eta (β t) c z v‖ := by
  let Q : Set (ℂ × ℂ) := K ×ˢ sphere 0 1
  have hQ : IsCompact Q := hK.prod (isCompact_sphere _ _)
  let N : T × (ℂ × ℂ) → ℝ := fun q => ‖eta (β q.1) c q.2.1 q.2.2‖
  have hN : ContinuousOn N (univ ×ˢ (c.target ×ˢ univ)) := (continuousOn_eta hβ hc).norm
  have hop : IsOpen ((univ : Set T) ×ˢ (c.target ×ˢ (univ : Set ℂ))) :=
    isOpen_univ.prod (c.open_target.prod isOpen_univ)
  have hNa : ∀ q ∈ Q, ContinuousAt N (t₀, q) := fun q hq =>
    hN.continuousAt (hop.mem_nhds ⟨trivial, hKt hq.1, trivial⟩)
  have hpos : ∀ q ∈ Q, 0 < N (t₀, q) := fun q hq => norm_pos_iff.2 fun h0 => by
    have h1 := eta_inj (β t₀) hc (hKt hq.1) (hKp _ hq.1) h0
    have h2 : ‖q.2‖ = 1 := mem_sphere_zero_iff_norm.1 hq.2
    rw [h1, norm_zero] at h2
    exact zero_ne_one h2
  have hN0 : ContinuousOn (fun q => N (t₀, q)) Q := fun q hq =>
    ((hNa q hq).comp (f := fun q : ℂ × ℂ => (t₀, q)) (by fun_prop)).continuousWithinAt
  obtain ⟨m, hm, hmQ⟩ : ∃ m > 0, ∀ q ∈ Q, m < N (t₀, q) := by
    rcases Q.eq_empty_or_nonempty with he | hne
    · exact ⟨1, one_pos, fun q hq => by simp [he] at hq⟩
    · obtain ⟨q₀, hq₀, hmin⟩ := hQ.exists_isMinOn hne hN0
      exact ⟨N (t₀, q₀) / 2, half_pos (hpos q₀ hq₀), fun q hq =>
        (half_lt_self (hpos q₀ hq₀)).trans_le (hmin hq)⟩
  refine ⟨m, hm, ?_⟩
  have h1 : ∀ᶠ t in 𝓝 t₀, ∀ q ∈ Q, m < N (t, q) :=
    hQ.eventually_forall_of_forall_eventually fun q hq =>
      (hNa q hq).eventually (lt_mem_nhds (hmQ q hq))
  filter_upwards [h1] with t ht z hz v
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  · have hv' : 0 < ‖v‖ := norm_pos_iff.2 hv
    have h2 : m < ‖eta (β t) c z (‖v‖⁻¹ • v)‖ := ht (z, ‖v‖⁻¹ • v) ⟨hz, by
      simp [hv'.ne']⟩
    rw [map_smul, norm_smul, norm_inv, norm_norm] at h2
    rw [inv_mul_eq_div, lt_div_iff₀ hv'] at h2
    exact h2.le

/-- **A saddle connection leaving a marked point crosses the annulus** -/
theorem saddle_lb_of_annulus {α : TranslationStructure S₀ p₀ κ} {i : Fin m}
    {c : OpenPartialHomeomorph S₀ ℂ} (hc : c ∈ atlas ℂ S₀) (hi : p₀ i ∈ c.source) {R l : ℝ}
    (hR : 0 < R) (hl : 0 < l) (hRt : closedBall (c (p₀ i)) R ⊆ c.target)
    (hRp : ∀ z ∈ closedBall (c (p₀ i)) R, c.symm z ∈ range p₀ → z = c (p₀ i))
    (hlb : ∀ z ∈ closedBall (c (p₀ i)) R \ ball (c (p₀ i)) (R / 2), ∀ v : ℂ,
      l * ‖v‖ ≤ ‖eta α c z v‖)
    {γ : ℝ → S₀} {h : ℂ} (hγ : IsSaddleConnection α γ h) (h0 : γ 0 = p₀ i) :
    l * (R / 2) ≤ ‖h‖ := by
  set z₀ := c (p₀ i) with hz₀
  let V : Set S₀ := c.source ∩ c ⁻¹' ball z₀ R
  have hVo : IsOpen V := c.isOpen_inter_preimage isOpen_ball
  let W : Set S₀ := c.symm '' closedBall z₀ R
  have hWc : IsClosed W := ((isCompact_closedBall z₀ R).image_of_continuousOn
    (c.continuousOn_symm.mono hRt)).isClosed
  have hVW : V ⊆ W := fun x hx => ⟨c x, ball_subset_closedBall hx.2, c.left_inv hx.1⟩
  have hWs : ∀ x ∈ W, x ∈ c.source ∧ c x ∈ closedBall z₀ R := by
    rintro x ⟨z, hz, rfl⟩
    exact ⟨c.map_target (hRt hz), by rw [c.right_inv (hRt hz)]; exact hz⟩
  have hiR : ∀ r : ℝ, 0 < r → c (p₀ i) ∈ ball z₀ r := fun r hr => mem_ball_self hr
  have h0V : γ 0 ∈ V := by rw [h0]; exact ⟨hi, hiR R hR⟩
  have hder : ∀ s ∈ Ioo (0 : ℝ) 1, γ s ∈ c.source → ∃ v : ℂ,
      HasDerivAt (fun s => c (γ s)) v s ∧ eta α c (c (γ s)) v = h := fun s hs hsc => by
    obtain ⟨v, h1, h2⟩ := pathVelocity_eq α hc (hγ.mdifferentiableAt s hs) hsc
    exact ⟨v, h1, h2 ▸ hγ.velocity s hs⟩
  have hζ : ∀ {a b : ℝ}, 0 ≤ a → b ≤ 1 → (∀ s ∈ Icc a b, γ s ∈ c.source) →
      ContinuousOn (fun s => c (γ s)) (Icc a b) := fun ha hb hs =>
    c.continuousOn.comp (hγ.continuousOn.mono (Icc_subset_Icc ha hb)) hs
  by_cases hin : ∀ s ∈ Icc (0 : ℝ) 1, γ s ∈ V
  · -- the saddle connection stays in the disc: its holonomy is zero
    exfalso
    obtain ⟨F, hF⟩ := exists_prim_ball (η := eta α c) hR
      fun z hz => eta_local_prim α hc (hRt hz)
    have h1 : c (γ 1) = z₀ := by
      have hm := hin 1 ⟨zero_le_one, le_rfl⟩
      refine hRp _ (ball_subset_closedBall hm.2) ?_
      rw [c.left_inv hm.1]
      exact hγ.right
    have hcF : ContinuousOn F (ball z₀ R) := fun z hz => (hF z hz).continuousAt.continuousWithinAt
    have h2 := norm_sub_le_segment (f := fun s : ℝ => F (c (γ s)) - s • h) (C := 0) zero_lt_one
      ((hcF.comp (hζ le_rfl le_rfl fun s hs => (hin s hs).1) fun s hs => (hin s hs).2).sub
        (by fun_prop)) (fun s hs => by
        have hsV := hin s (Ioo_subset_Icc_self hs)
        obtain ⟨v, hv, hvh⟩ := hder s hs hsV.1
        have h3 : HasDerivAt (fun s => F (c (γ s))) h s := by
          have := (hF _ hsV.2).comp_hasDerivAt s hv
          rwa [hvh] at this
        have h4 : HasDerivAt (fun s : ℝ => s • h) h s := by
          simpa using (hasDerivAt_id s).smul_const h
        exact ⟨_, h3.sub h4, by simp⟩)
    rw [h1, h0, ← hz₀] at h2
    simp only [one_smul, zero_smul, sub_zero, zero_mul, sub_sub_cancel_left, norm_neg] at h2
    exact hγ.ne_zero (norm_le_zero_iff.1 h2)
  · -- the first exit time
    push Not at hin
    let E : Set ℝ := Icc 0 1 ∩ γ ⁻¹' Vᶜ
    have hEc : IsCompact E := isCompact_Icc.of_isClosed_subset
      (hγ.continuousOn.preimage_isClosed_of_isClosed isClosed_Icc hVo.isClosed_compl)
      inter_subset_left
    obtain ⟨s₁, ⟨hs₁, hs₁V⟩, hleast⟩ := hEc.exists_isLeast
      (hin.imp fun s hs => ⟨hs.1, hs.2⟩)
    have hs0 : 0 < s₁ := hs₁.1.lt_of_ne fun h => hs₁V (h ▸ h0V)
    have hbef : ∀ s ∈ Ico 0 s₁, γ s ∈ V := fun s hs => by
      by_contra hcon
      exact absurd (hleast ⟨⟨hs.1, hs.2.le.trans hs₁.2⟩, hcon⟩) (not_le.2 hs.2)
    have hs₁W : γ s₁ ∈ W := by
      have hcl : s₁ ∈ closure (Ico 0 s₁) := by
        rw [closure_Ico hs0.ne]; exact ⟨hs0.le, le_rfl⟩
      have hcw : ContinuousWithinAt γ (Ico 0 s₁) s₁ := (hγ.continuousOn s₁ hs₁).mono
        fun s hs => ⟨hs.1, hs.2.le.trans hs₁.2⟩
      exact hWc.closure_subset (hcw.mem_closure hcl fun s hs => hVW (hbef s hs))
    have hWW : ∀ s ∈ Icc 0 s₁, γ s ∈ W := fun s hs => by
      rcases hs.2.eq_or_lt with h | h
      · rw [h]; exact hs₁W
      · exact hVW (hbef s ⟨hs.1, h⟩)
    have hfar : R ≤ dist (c (γ s₁)) z₀ := by
      by_contra hcon
      exact hs₁V ⟨(hWs _ hs₁W).1, not_le.1 hcon⟩
    have hζc := hζ le_rfl hs₁.2 fun s hs => (hWs _ (hWW s hs)).1
    -- the last time in the inner disc
    let D : Set ℝ := Icc 0 s₁ ∩ (fun s => c (γ s)) ⁻¹' closedBall z₀ (R / 2)
    have hDc : IsCompact D := isCompact_Icc.of_isClosed_subset
      (hζc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_closedBall) inter_subset_left
    obtain ⟨s₀, ⟨hs₀, hs₀D⟩, hgr⟩ := hDc.exists_isGreatest
      ⟨0, ⟨le_rfl, hs0.le⟩, by
        rw [mem_preimage, h0]
        exact ball_subset_closedBall (hiR _ (half_pos hR))⟩
    have hs₀D' : dist (c (γ s₀)) z₀ ≤ R / 2 := hs₀D
    have hlt : s₀ < s₁ := hs₀.2.lt_of_ne fun h => by rw [h] at hs₀D'; linarith
    have h5 := norm_sub_le_segment (f := fun s => c (γ s)) (C := ‖h‖ / l) hlt
      (hζc.mono (Icc_subset_Icc hs₀.1 le_rfl)) (fun s hs => by
        have hsW := hWs _ (hWW s ⟨hs₀.1.trans hs.1.le, hs.2.le⟩)
        obtain ⟨v, hv, hvh⟩ := hder s ⟨hs₀.1.trans_lt hs.1, hs.2.trans_le hs₁.2⟩ hsW.1
        refine ⟨v, hv, ?_⟩
        rw [le_div_iff₀ hl, mul_comm, ← hvh]
        refine hlb _ ⟨hsW.2, fun hcon => ?_⟩ v
        exact absurd (hgr ⟨⟨hs₀.1.trans hs.1.le, hs.2.le⟩, ball_subset_closedBall hcon⟩)
          (not_le.2 hs.1))
    have h6 : R / 2 ≤ ‖c (γ s₁) - c (γ s₀)‖ := by
      rw [← dist_eq_norm]
      linarith [dist_triangle (c (γ s₁)) (c (γ s₀)) z₀]
    have h7 : ‖h‖ / l * (s₁ - s₀) ≤ ‖h‖ / l :=
      mul_le_of_le_one_right (by positivity) (by linarith [hs₁.2, hs₀.1])
    have h8 := (h6.trans h5).trans h7
    rwa [le_div_iff₀ hl, mul_comm] at h8

/-- **The local lower bound of the lengths of saddle connections** in a continuous family of
translation structures with fixed marked points -/
theorem local_saddle_lb {T : Type*} [TopologicalSpace T] {β : T → TranslationStructure S₀ p₀ κ}
    (hβ : TranslationStructure.IsContinuousFamily β) (hp : Function.Injective p₀) (t₀ : T) :
    ∃ ε > 0, ∀ᶠ t in 𝓝 t₀, ∀ (γ : ℝ → S₀) (h : ℂ), IsSaddleConnection (β t) γ h → ε ≤ ‖h‖ := by
  have hone : ∀ i : Fin m, ∃ ε > 0, ∀ᶠ t in 𝓝 t₀, ∀ (γ : ℝ → S₀) (h : ℂ),
      IsSaddleConnection (β t) γ h → γ 0 = p₀ i → ε ≤ ‖h‖ := by
    intro i
    let c := chartAt ℂ (p₀ i)
    have hc : c ∈ atlas ℂ S₀ := chart_mem_atlas ℂ _
    have hi : p₀ i ∈ c.source := mem_chart_source ℂ _
    let O : Set S₀ := (p₀ '' {i}ᶜ)ᶜ
    have hO : IsOpen O := (Set.toFinite _).isClosed.isOpen_compl
    have hiO : p₀ i ∈ O := by
      rintro ⟨j, hj, hji⟩
      exact hj (hp hji)
    have hnh : c.target ∩ c.symm ⁻¹' O ∈ 𝓝 (c (p₀ i)) :=
      (c.isOpen_inter_preimage_symm hO).mem_nhds
        ⟨c.map_source hi, by change c.symm _ ∈ O; rw [c.left_inv hi]; exact hiO⟩
    obtain ⟨R, hR, hRs⟩ := Metric.nhds_basis_closedBall.mem_iff.1 hnh
    have hRt : closedBall (c (p₀ i)) R ⊆ c.target := fun z hz => (hRs hz).1
    have hRp : ∀ z ∈ closedBall (c (p₀ i)) R, c.symm z ∈ range p₀ → z = c (p₀ i) := by
      rintro z hz ⟨j, hj⟩
      have hji : j = i := by
        by_contra hne
        exact (hRs hz).2 ⟨j, hne, hj⟩
      rw [← hji, hj, c.right_inv (hRt hz)]
    obtain ⟨l, hl, hev⟩ := exists_annulus_lb hβ hc t₀
      (K := closedBall (c (p₀ i)) R \ ball (c (p₀ i)) (R / 2))
      ((isCompact_closedBall _ _).diff isOpen_ball) (fun z hz => hRt hz.1) (fun z hz hzp => by
        have := hRp z hz.1 hzp
        exact hz.2 (this ▸ mem_ball_self (half_pos hR)))
    refine ⟨l * (R / 2), by positivity, ?_⟩
    filter_upwards [hev] with t ht γ h hγ h0
    exact saddle_lb_of_annulus hc hi hR hl hRt hRp ht hγ h0
  choose ε hε hev using hone
  obtain ⟨e, he, hle⟩ : ∃ e > 0, ∀ i, e ≤ ε i := by
    rcases isEmpty_or_nonempty (Fin m) with h | h
    · exact ⟨1, one_pos, fun i => h.elim i⟩
    · obtain ⟨i₀, h₀⟩ := Finite.exists_min ε
      exact ⟨ε i₀, hε i₀, h₀⟩
  refine ⟨e, he, ?_⟩
  filter_upwards [eventually_all.2 hev] with t ht γ h hγ
  obtain ⟨i, hi⟩ := hγ.left
  exact (hle i).trans (ht i γ h hγ hi.symm)

end Sat10Top
end RationalBilliards
