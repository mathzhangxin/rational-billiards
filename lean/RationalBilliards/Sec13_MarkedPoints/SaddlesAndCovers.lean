/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec13_MarkedPoints.LimitsOfCovers

/-!
# Section 13: short saddle connections and triple covers

* `IsTripleCover.saddle_down`: a saddle connection upstairs maps to one downstairs, `√3` times as
  long;
* `Conv.saddle_lower_down`: **if the covers converge, the saddle connections of the surfaces below
  are bounded below**: a short saddle connection downstairs would join an obstacle to itself inside
  a small disk around the zero above, where the form has a primitive invariant under the deck group.

These two directions compare compactness upstairs and downstairs (used for the quotient map of
Lemma 13.1 and the properness of Lemma 13.2 (ii)).
-/

open Set Filter Topology Metric MeasureTheory Dynamics
open scoped ENNReal Manifold

namespace RationalBilliards
namespace Sec13

open Sat11Top Sat12Com Cx Sat13

set_option linter.unusedSectionVars false

section One

variable {S₀ : Type} [TopologicalSpace S₀] [T2Space S₀] [CompactSpace S₀] [ConnectedSpace S₀]
  [bc : ChartedSpace ℂ S₀] [IsManifold 𝓘(ℝ, ℂ) ((⊤ : ℕ∞) : WithTop ℕ∞) S₀] {m : ℕ}
  {p₀ : Fin m → S₀} {κ : Fin m → ℕ}
  {a : ℕ → TranslationStructure S₀ p₀ κ} {a₀ : TranslationStructure S₀ p₀ κ}

/-- (D) a primitive of the form near the marked point `p₀ i`, on a set `O` that contains the flat
disk of radius `δ` and no other marked point -/
structure PrimNear (α : TranslationStructure S₀ p₀ κ) (i : Fin m) (δ : ℝ) (O : Set S₀)
    (P : S₀ → ℂ) : Prop where
  isOpen : IsOpen O
  mem : p₀ i ∈ O
  prim : ∀ y ∈ O, IsPrimAt α P y
  zero : P (p₀ i) = 0
  ball : ∀ y, dR α (p₀ i) y < δ → y ∈ O
  only : ∀ j, p₀ j ∈ O → p₀ j = p₀ i

lemma isPrimAt_dev {α : TranslationStructure S₀ p₀ κ} {c : OpenPartialHomeomorph S₀ ℂ}
    (hc : c ∈ atlas ℂ S₀) {Φ : ℂ → ℂ} {y : S₀} (hy : y ∈ c.source)
    (hΦ : HasFDerivAt Φ (cvL α c (c y)) (c y)) : IsPrimAt α (fun y => Φ (c y)) y := by
  have d1 := ((contMDiffAt_c hc hy).mdifferentiableAt one_ne_zero).hasMFDerivAt
  have d2 : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Φ (c y) (cvL α c (c y)) := hΦ.hasMFDerivAt
  refine ⟨_, HasMFDerivAt.comp y d2 d1, fun v => ?_⟩
  -- the inverse coordinate undoes the coordinate
  have d4 := ((contMDiffAt_cs hc (c.map_source hy)).mdifferentiableAt one_ne_zero).hasMFDerivAt
  have d5 := HasMFDerivAt.comp y d4 d1
  have d6 : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (c.symm ∘ c) y
      (ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, ℂ) y)) :=
    (hasMFDerivAt_id y).congr_of_eventuallyEq (by
      filter_upwards [c.open_source.mem_nhds hy] with y hy using c.left_inv hy)
  let C : S₀ → ℂ → ℂ := fun x v => α.complexCovector x v
  let v' : ℂ := v
  have e4 : (show ℂ →L[ℝ] ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) c.symm (c y))
      ((show ℂ →L[ℝ] ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) c y) v') = v' :=
    congrArg (fun L : ℂ →L[ℝ] ℂ => L v') (hasMFDerivAt_unique d5 d6)
  change C (c.symm (c y)) ((show ℂ →L[ℝ] ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) c.symm (c y))
    ((show ℂ →L[ℝ] ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) c y) v')) = C y v'
  rw [e4, c.left_inv hy]

/-- **primitives near a marked point, uniformly in `n`**, in every neighbourhood -/
lemma Conv.exists_prim (h : Conv a a₀) (hp : Function.Injective p₀) (i : Fin m) :
    ∃ P : ℕ → S₀ → ℂ, ∃ O₀ ∈ 𝓝 (p₀ i), ∀ O ∈ 𝓝 (p₀ i), O ⊆ O₀ → IsOpen O → ∃ δ > 0,
      ∀ᶠ n in atTop, PrimNear (a n) i δ O (P n) := by
  set c := chartAt ℂ (p₀ i) with hcd
  have hc : c ∈ atlas ℂ S₀ := chart_mem_atlas ℂ _
  have hx : p₀ i ∈ c.source := mem_chart_source ℂ _
  obtain ⟨R, hR, hb⟩ := Metric.nhds_basis_closedBall.mem_iff.1
    (c.open_target.mem_nhds (c.map_source hx))
  choose Φ hΦ0 hΦ using fun n => exists_dev (a n) hc hR hb
  have e1 : ∀ᶠ y in 𝓝 (p₀ i), y ∉ range p₀ \ {p₀ i} :=
    ((finite_range p₀).subset sdiff_subset).isClosed.isOpen_compl.mem_nhds fun hh => hh.2 rfl
  refine ⟨fun n y => Φ n (c y), c.source ∩ c ⁻¹' ball (c (p₀ i)) R ∩ (range p₀ \ {p₀ i})ᶜ,
    inter_mem (inter_mem (c.open_source.mem_nhds hx)
      ((c.continuousAt hx).preimage_mem_nhds (ball_mem_nhds _ hR))) e1, fun O hO hsub hOo => ?_⟩
  obtain ⟨O', hO', δ, hδ, hfar⟩ := h.far (p₀ i) hO
  refine ⟨δ, hδ, hfar.mono fun n hn => ⟨hOo, mem_of_mem_nhds hO, fun y hy => ?_, hΦ0 n,
    fun y hy => ?_, fun j hj => ?_⟩⟩
  · have := hsub hy
    exact isPrimAt_dev hc this.1.1 (hΦ n _ this.1.2)
  · by_contra hcon
    have h2 := hn _ (mem_of_mem_nhds hO') y hcon
    have h3 := (ENNReal.ofReal_le_iff_le_toReal (flatDist_ne_top (a n) _ y)).1 h2
    exact absurd hy (not_lt.2 h3)
  · by_contra hcon
    exact (hsub hj).2 ⟨⟨j, rfl⟩, hcon⟩

/-- a primitive is continuous -/
lemma IsPrimAt.continuousAt {α : TranslationStructure S₀ p₀ κ} {f : S₀ → ℂ} {y : S₀}
    (h : IsPrimAt α f y) : ContinuousAt f y := by
  obtain ⟨L, hL, -⟩ := h
  exact hL.continuousAt

/-- a function on `(0, 1)` with constant derivative and the limit `0` at both ends has
derivative `0` -/
lemma eq_zero_of_deriv_const {f : ℝ → ℂ} {v : ℂ} (hd : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt f v t)
    (h0 : Tendsto f (𝓝[>] 0) (𝓝 0)) (h1 : Tendsto f (𝓝[<] 1) (𝓝 0)) : v = 0 := by
  have hg : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt (fun t : ℝ => f t - (t : ℂ) * v) 0 t := fun t ht => by
    have h2 : HasDerivAt (fun t : ℝ => ((t : ℝ) : ℂ)) 1 t := (hasDerivAt_id t).ofReal_comp
    have := (hd t ht).sub (h2.mul_const v)
    rwa [one_mul, sub_self] at this
  have hhalf : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  set k := f (1 / 2 : ℝ) - ((1 / 2 : ℝ) : ℂ) * v with hk
  have hconst : ∀ t ∈ Ioo (0 : ℝ) 1, f t = (t : ℂ) * v + k := fun t ht => by
    have := isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
      (fun t ht => (hg t ht).differentiableAt.differentiableWithinAt)
      (fun t ht => (hg t ht).deriv) ht hhalf
    rw [hk, ← this]; ring
  have hc : Continuous fun t : ℝ => (t : ℂ) * v + k := by fun_prop
  have e0 : (0 : ℂ) = ((0 : ℝ) : ℂ) * v + k := by
    refine tendsto_nhds_unique h0 (((hc.tendsto 0).mono_left nhdsWithin_le_nhds).congr' ?_)
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one (α := ℝ))] with t ht using (hconst t ht).symm
  have e1 : (0 : ℂ) = ((1 : ℝ) : ℂ) * v + k := by
    refine tendsto_nhds_unique h1 (((hc.tendsto 1).mono_left nhdsWithin_le_nhds).congr' ?_)
    filter_upwards [Ioo_mem_nhdsLT (zero_lt_one (α := ℝ))] with t ht using (hconst t ht).symm
  push_cast at e0 e1
  linear_combination e0 - e1

/-- a primitive composed with a translation automorphism is a primitive -/
lemma IsPrimAt.comp_aut {α : TranslationStructure S₀ p₀ κ} {τ : S₀ ≃ₜ S₀}
    (hτ : IsAffineHomeo α α 1 τ) {f : S₀ → ℂ} {y : S₀} (h : IsPrimAt α f (τ y)) :
    IsPrimAt α (fun y => f (τ y)) y := by
  obtain ⟨L, hL, hLv⟩ := h
  obtain ⟨h1, h2⟩ := (IsScale.of_affine hτ).contMDiff
  refine ⟨_, HasMFDerivAt.comp y hL (h1.mdifferentiable one_ne_zero y).hasMFDerivAt, fun v => ?_⟩
  refine (hLv _).trans ((h2 y v).trans ?_)
  rw [Complex.ofReal_one, one_mul]

/-- **near a zero the primitive is invariant under the deck group** -/
lemma prim_invariant {α : TranslationStructure S₀ p₀ κ} {τ : S₀ ≃ₜ S₀}
    (hτ : IsAffineHomeo α α 1 τ) {i : Fin m} {P : S₀ → ℂ} {c : OpenPartialHomeomorph S₀ ℂ}
    (hc : c ∈ atlas ℂ S₀) (hi : p₀ i ∈ c.source) {r : ℝ} (hr : 0 < r)
    (hb : ball (c (p₀ i)) r ⊆ c.target)
    (h1 : ∀ z ∈ ball (c (p₀ i)) r, IsPrimAt α P (c.symm z))
    (h2 : ∀ z ∈ ball (c (p₀ i)) r, IsPrimAt α P (τ (c.symm z))) :
    ∀ z ∈ ball (c (p₀ i)) r, P (τ (c.symm z)) = P (c.symm z) := by
  have hd : ∀ z ∈ ball (c (p₀ i)) r, HasFDerivAt (fun z => P (τ (c.symm z)) - P (c.symm z))
      (0 : ℂ →L[ℝ] ℂ) z := fun z hz => by
    obtain ⟨L₁, hL₁, e₁⟩ := h1 z hz
    obtain ⟨L₂, hL₂, e₂⟩ := IsPrimAt.comp_aut hτ (h2 z hz)
    have d := ((contMDiffAt_cs hc (hb hz)).mdifferentiableAt one_ne_zero).hasMFDerivAt
    let D : ℂ →L[ℝ] ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) c.symm z
    let M₁ : ℂ →L[ℝ] ℂ := L₁
    let M₂ : ℂ →L[ℝ] ℂ := L₂
    have d₁ : HasFDerivAt (fun z => P (c.symm z)) (M₁.comp D) z :=
      (HasMFDerivAt.comp z hL₁ d).hasFDerivAt
    have d₂ : HasFDerivAt (fun z => P (τ (c.symm z))) (M₂.comp D) z :=
      (HasMFDerivAt.comp z hL₂ d).hasFDerivAt
    refine (d₂.sub d₁).congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
    have e : M₂ (D v) = M₁ (D v) := (e₂ _).trans (e₁ _).symm
    change M₂ (D v) - M₁ (D v) = 0
    rw [e, sub_self]
  intro z hz
  have h3 := isOpen_ball.is_const_of_fderiv_eq_zero (convex_ball _ r).isPreconnected
    (fun z hz => (hd z hz).differentiableAt.differentiableWithinAt)
    (fun z hz => (hd z hz).fderiv) hz (mem_ball_self hr)
  simp only [c.left_inv hi, hτ.map_marked, sub_self] at h3
  exact sub_eq_zero.1 h3

/-- (D) all saddle connections are at least `ε` long -/
def Thick (α : TranslationStructure S₀ p₀ κ) (ε : ℝ) : Prop := ∀ ℓ ∈ saddleLengths α, ε ≤ ℓ

/-- a bound at each marked point gives a bound -/
lemma exists_thick {b : ℕ → TranslationStructure S₀ p₀ κ} (h : ∀ i, ∃ δ > 0, ∀ᶠ n in atTop,
    ∀ γ v, IsSaddleConnection (b n) γ v → γ 0 = p₀ i → δ ≤ ‖v‖) :
    ∃ ε > 0, ∀ᶠ n in atTop, Thick (b n) ε := by
  classical
  choose δ hδ hev using h
  rcases isEmpty_or_nonempty (Fin m) with hm | hm
  · refine ⟨1, one_pos, Eventually.of_forall fun n ℓ hℓ => ?_⟩
    obtain ⟨γ, v, hγ, -⟩ := hℓ
    obtain ⟨j, -⟩ := hγ.left
    exact hm.elim j
  refine ⟨Finset.univ.inf' Finset.univ_nonempty δ, (Finset.lt_inf'_iff _).2 fun i _ => hδ i, ?_⟩
  filter_upwards [eventually_all.2 hev] with n hn ℓ hℓ
  obtain ⟨γ, v, hγ, rfl⟩ := hℓ
  obtain ⟨j, hj⟩ := hγ.left
  exact (Finset.inf'_le δ (Finset.mem_univ j)).trans (hn j γ v hγ hj.symm)

end One

variable {T₀ S₀ : Type} [TopologicalSpace T₀] [T2Space T₀] [CompactSpace T₀] [ConnectedSpace T₀]
  [ChartedSpace ℂ T₀] [IsManifold 𝓘(ℝ, ℂ) ((⊤ : ℕ∞) : WithTop ℕ∞) T₀]
  [TopologicalSpace S₀] [T2Space S₀] [CompactSpace S₀] [ConnectedSpace S₀]
  [ChartedSpace ℂ S₀] [IsManifold 𝓘(ℝ, ℂ) ((⊤ : ℕ∞) : WithTop ℕ∞) S₀] {m : ℕ}
  {q₀ : Fin m → T₀} {p₀ : Fin m → S₀} {κ : Fin m → ℕ}
  {α' : TranslationStructure T₀ q₀ (upOrder κ)} {α : TranslationStructure S₀ p₀ κ}
  {a : ℕ → TranslationStructure T₀ q₀ (upOrder κ)} {a₀ : TranslationStructure T₀ q₀ (upOrder κ)}
  {b : ℕ → TranslationStructure S₀ p₀ κ} {π : T₀ → S₀} {τ : T₀ ≃ₜ T₀}

/-- **a saddle connection upstairs maps to one downstairs**, `√3` times as long -/
theorem IsTripleCover.saddle_down (h : IsTripleCover α' α π τ) {γ : ℝ → T₀} {v : ℂ}
    (hγ : IsSaddleConnection α' γ v) :
    IsSaddleConnection α (fun t => π (γ t)) ((√3 : ℝ) * v) where
  continuousOn := h.continuous.comp_continuousOn hγ.continuousOn
  left := by obtain ⟨j, hj⟩ := hγ.left; exact ⟨j, by rw [← hj, h.map_marked]⟩
  right := by obtain ⟨j, hj⟩ := hγ.right; exact ⟨j, by rw [← hj, h.map_marked]⟩
  interior t ht := h.notMem (hγ.interior t ht)
  ne_zero := mul_ne_zero (by simp) hγ.ne_zero
  mdifferentiableAt t ht :=
    (h.isScale.contMDiff.1.mdifferentiable one_ne_zero (γ t)).comp t (hγ.mdifferentiableAt t ht)
  velocity t ht := by rw [h.velocity (hγ.mdifferentiableAt t ht), hγ.velocity t ht]

/-- thickness downstairs gives thickness upstairs -/
theorem IsTripleCover.thick_up (h : IsTripleCover α' α π τ) {ε : ℝ} (hα : Thick α ε) :
    Thick α' (ε / √3) := by
  rintro _ ⟨γ, v, hγ, rfl⟩
  have h1 := hα _ ⟨_, _, h.saddle_down hγ, rfl⟩
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)] at h1
  rw [div_le_iff₀ (by positivity)]
  linarith

/-- the image of a neighbourhood of a zero is a neighbourhood of the obstacle below, in the sense
that points over nearby points are in it -/
lemma IsTripleCover.eventually_over (h : IsTripleCover α' α π τ) (i : Fin m) {N : Set T₀}
    (hN : N ∈ 𝓝 (q₀ i)) : ∀ᶠ s in 𝓝 (p₀ i), ∀ y, π y = s → y ∈ N := by
  obtain ⟨O, hO, hOo, hi⟩ := mem_nhds_iff.1 hN
  have hcl : IsClosed (π '' Oᶜ) := h.continuous.isClosedMap _ hOo.isClosed_compl
  have hmem : p₀ i ∉ π '' Oᶜ := by
    rintro ⟨y, hy, e⟩
    exact hy (by rw [h.fibre_marked i e]; exact hi)
  filter_upwards [hcl.isOpen_compl.mem_nhds hmem] with s hs y hy
  exact hO (not_not.1 fun hyO => hs ⟨y, hyO, hy⟩)

/-- **a saddle connection downstairs is not short** if the form upstairs has near the zero above a
primitive that is invariant under the deck group -/
lemma IsTripleCover.saddle_of_prim (h : IsTripleCover α' α π τ) {i : Fin m} {δ : ℝ} {O : Set T₀}
    {P : T₀ → ℂ} (hP : PrimNear α' i δ O P) (hq : Function.Injective q₀)
    (hinv : ∀ y ∈ O, ∀ y' ∈ O, π y = π y' → P y = P y') {γ : ℝ → S₀} {v : ℂ}
    (hγ : IsSaddleConnection α γ v) (h0 : γ 0 = p₀ i) : δ ≤ ‖v‖ := by
  by_contra hcon
  push Not at hcon
  have hO : ∀ t ∈ Icc (0 : ℝ) 1, ∃ u ∈ O, π u = γ t := fun t ht => by
    obtain ⟨w, hw⟩ := h.surjective (γ t)
    obtain ⟨w', hw', hd⟩ := h.orbit_dist hγ.continuousOn (fun s hs => ⟨hγ.interior s hs,
      hγ.mdifferentiableAt s hs, (congrArg norm (hγ.velocity s hs)).le⟩)
      (x := q₀ i) ((h.map_marked i).trans h0.symm) ht hw
    exact ⟨w', hP.ball _ (hd.trans_lt hcon), (((h.fibre w w').2 hw').symm).trans hw⟩
  choose! u huO hu using hO
  have h1 : γ 1 = p₀ i := by
    obtain ⟨j, hj⟩ := hγ.right
    have h2 := hu 1 (right_mem_Icc.2 zero_le_one)
    rw [← hj] at h2
    have h3 := huO 1 (right_mem_Icc.2 zero_le_one)
    rw [h.fibre_marked j h2] at h3
    rw [← hj, hq (hP.only j h3)]
  -- the primitive along the path
  have hlim : ∀ {l : Filter ℝ}, Tendsto γ l (𝓝 (p₀ i)) → (∀ᶠ t in l, t ∈ Icc (0 : ℝ) 1) →
      Tendsto (fun t => P (u t)) l (𝓝 0) := by
    intro l hl hl1 W hW
    change ∀ᶠ t in l, P (u t) ∈ W
    have h2 : P ⁻¹' W ∈ 𝓝 (q₀ i) := by
      refine (IsPrimAt.continuousAt (hP.prim _ hP.mem)).preimage_mem_nhds ?_
      rw [hP.zero]; exact hW
    filter_upwards [hl.eventually (h.eventually_over i h2), hl1] with t e1 e2
    exact e1 _ (hu t e2)
  have hv : ((√3 : ℝ) : ℂ)⁻¹ * v = 0 := by
    refine eq_zero_of_deriv_const (f := fun t => P (u t)) (fun t ht => ?_) (hlim ?_ ?_)
      (hlim ?_ ?_)
    · have ht' : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2.le⟩
      have hr : u t ∉ range q₀ := by
        rintro ⟨j, hj⟩
        exact hγ.interior t ht ⟨j, by rw [← hu t ht', ← hj, h.map_marked]⟩
      obtain ⟨η, hη, hηd, hηπ⟩ := h.exists_lift (hγ.mdifferentiableAt t ht) (hu t ht') hr
      have h2 := hasDerivAt_prim (f := P) (γ := η) (t := t)
        (by rw [hη]; exact hP.prim _ (huO t ht')) hηd
      have h3 := h.velocity hηd
      rw [pathVelocity_congr α hηπ, hγ.velocity t ht] at h3
      have h4 : pathVelocity α' η t = ((√3 : ℝ) : ℂ)⁻¹ * v := by
        rw [h3, inv_mul_cancel_left₀ (by simp)]
      rw [h4] at h2
      refine h2.congr_of_eventuallyEq ?_
      have h5 : ∀ᶠ s in 𝓝 t, η s ∈ O := hηd.continuousAt.eventually
        (hP.isOpen.mem_nhds (by rw [hη]; exact huO t ht'))
      filter_upwards [hηπ, h5, Ioo_mem_nhds ht.1 ht.2] with s e1 e2 e3
      have e3' : s ∈ Icc (0 : ℝ) 1 := ⟨e3.1.le, e3.2.le⟩
      exact hinv _ (huO s e3') _ e2 ((hu s e3').trans e1.symm)
    · have := (hγ.continuousOn 0 (left_mem_Icc.2 zero_le_one)).tendsto
      rw [h0] at this
      refine this.mono_left (nhdsWithin_le_iff.2 ?_)
      filter_upwards [Ioo_mem_nhdsGT (zero_lt_one (α := ℝ))] with t ht using ⟨ht.1.le, ht.2.le⟩
    · filter_upwards [Ioo_mem_nhdsGT (zero_lt_one (α := ℝ))] with t ht using ⟨ht.1.le, ht.2.le⟩
    · have := (hγ.continuousOn 1 (right_mem_Icc.2 zero_le_one)).tendsto
      rw [h1] at this
      refine this.mono_left (nhdsWithin_le_iff.2 ?_)
      filter_upwards [Ioo_mem_nhdsLT (zero_lt_one (α := ℝ))] with t ht using ⟨ht.1.le, ht.2.le⟩
    · filter_upwards [Ioo_mem_nhdsLT (zero_lt_one (α := ℝ))] with t ht using ⟨ht.1.le, ht.2.le⟩
  exact hγ.ne_zero ((mul_eq_zero.1 hv).resolve_left (by simp))

/-- **the saddle connections below converging covers are bounded below** -/
theorem Conv.saddle_lower_down {π : ℕ → T₀ → S₀} {τ : ℕ → T₀ ≃ₜ T₀} (h : Conv a a₀)
    (hq : Function.Injective q₀) (hF : ∀ n, IsTripleCover (a n) (b n) (π n) (τ n)) :
    ∃ ε > 0, ∀ᶠ n in atTop, Thick (b n) ε := by
  refine exists_thick fun i => ?_
  obtain ⟨P, O₀, hO₀, hP⟩ := h.exists_prim hq i
  obtain ⟨O₁, hO₁, hO₁o, hi₁⟩ := mem_nhds_iff.1 hO₀
  obtain ⟨δ₁, hδ₁, hev₁⟩ := hP O₁ (hO₁o.mem_nhds hi₁) hO₁ hO₁o
  obtain ⟨O₂, hO₂, hnear⟩ := h.near (q₀ i) hδ₁
  set c := chartAt ℂ (q₀ i) with hcd
  have hc : c ∈ atlas ℂ T₀ := chart_mem_atlas ℂ _
  have hx : q₀ i ∈ c.source := mem_chart_source ℂ _
  have hsy : Tendsto c.symm (𝓝 (c (q₀ i))) (𝓝 (q₀ i)) := by
    have := (c.continuousAt_symm (c.map_source hx)).tendsto
    rwa [c.left_inv hx] at this
  obtain ⟨r, hr, hb⟩ := Metric.eventually_nhds_iff_ball.1
    ((c.open_target.eventually_mem (c.map_source hx)).and
      ((hsy.eventually hO₂).and (hsy.eventually (hO₁o.mem_nhds hi₁))))
  have hOo : IsOpen (c.source ∩ c ⁻¹' ball (c (q₀ i)) r) := c.isOpen_inter_preimage isOpen_ball
  have hOsub : c.source ∩ c ⁻¹' ball (c (q₀ i)) r ⊆ O₀ := fun y hy => hO₁ (by
    have := (hb _ hy.2).2.2
    rwa [c.left_inv hy.1] at this)
  obtain ⟨δ, hδ, hev⟩ := hP _ (hOo.mem_nhds ⟨hx, mem_ball_self (x := c (q₀ i)) hr⟩) hOsub hOo
  refine ⟨δ, hδ, ?_⟩
  filter_upwards [hev, hev₁, hnear] with n e1 e2 e3 γ v hγ h0
  have hτ := (hF n).deck.aut
  have hball : ∀ z ∈ ball (c (q₀ i)) r, τ n (c.symm z) ∈ O₁ := fun z hz => by
    refine e2.ball _ ?_
    have h4 := (IsScale.of_affine hτ).flatDist_le (q₀ i) (c.symm z)
    rw [hτ.map_marked, Complex.ofReal_one, eNorm_one, one_mul] at h4
    have h5 := h4.trans_lt (e3 _ (hb z hz).2.1)
    have := (ENNReal.toReal_lt_toReal (flatDist_ne_top (a n) _ _) ENNReal.ofReal_ne_top).2 h5
    rwa [ENNReal.toReal_ofReal hδ₁.le] at this
  have hinv := prim_invariant hτ hc hx hr (fun z hz => (hb z hz).1)
    (fun z hz => e2.prim _ (hb z hz).2.2) (fun z hz => e2.prim _ (hball z hz))
  have hinv' : ∀ y ∈ c.source ∩ c ⁻¹' ball (c (q₀ i)) r, P n (τ n y) = P n y := fun y hy => by
    have := hinv _ hy.2
    rwa [c.left_inv hy.1] at this
  refine (hF n).saddle_of_prim e1 hq (fun y hy y' hy' e => ?_) hγ h0
  rcases ((hF n).fibre y y').1 e with rfl | rfl | rfl
  · rfl
  · exact (hinv' y hy).symm
  · have := hinv' _ hy'
    rw [(hF n).deck.cube] at this
    exact this

end Sec13
end RationalBilliards
