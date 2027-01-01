/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Strata.FlatAreaAffine
import RationalBilliards.Strata.NaturalChartsSystole

/-!
# A function whose differential is the difference of two harmonic forms, by paths

`φ : (S₀, α) → (S₀, β)` is an affine homeomorphism with linear part in `SL(2, ℝ)`; `ϑ'` is a
holomorphic form of `α`, `ϑ` one of `β`.  If `Re ∫_{φ γ} ϑ - Re ∫_γ ϑ' = f j - f i` for all relative
paths `γ` from the zero `i` to the zero `j`, then `φ^* Re ϑ - Re ϑ'` is the differential of a
function on the surface, continuous at the zeros too:

* `Local`: at every point the form has a primitive in a coordinate disk (`exists_local`);
* `Leg`: a `C¹` path from a zero to a regular point, with no zero after the start, together with the
  integral of the form along it;
* `Leg.unique`: the integral does not depend on the path, as two paths make a relative path from the
  zero to itself;
* `exists_primitive`: the function.

At the starting zero the image of a radial path under `φ` has bounded speed (`exists_leg`): in the
natural coordinates `W^{k+1} = B w^{k+1}`.
-/

open MeasureTheory Set Filter Topology Metric Dynamics
open scoped ENNReal Manifold Real MatrixGroups

namespace RationalBilliards
namespace Sat17

open TauCeti.RiemannSurface Sat11Top Sat12Com Sat13

/-! ## Paths in a disk of the plane -/

/-- two points of a disk are joined by a `C¹` path in the disk, constant near the ends, that avoids
the centre if the points do -/
theorem exists_disk_path {w₀ w₁ w₂ : ℂ} {r : ℝ} (h₁ : w₁ ∈ ball w₀ r) (h₂ : w₂ ∈ ball w₀ r) :
    ∃ q : ℝ → ℂ, ContDiff ℝ 1 q ∧ (∀ t ≤ 1 / 4, q t = w₁) ∧ (∀ t, 1 / 2 ≤ t → q t = w₂) ∧
      ∀ t, q t ∈ ball w₀ r ∧ (w₁ ≠ w₀ → w₂ ≠ w₀ → q t ≠ w₀) := by
  let s : ℝ → ℝ := fun t => Real.smoothTransition (4 * t - 1)
  have hs : ContDiff ℝ 1 s := Real.smoothTransition.contDiff.comp (by fun_prop)
  have hs0 : ∀ t ≤ 1 / 4, s t = 0 := fun t ht =>
    Real.smoothTransition.zero_of_nonpos (by linarith)
  have hs1 : ∀ t, 1 / 2 ≤ t → s t = 1 := fun t ht =>
    Real.smoothTransition.one_of_one_le (by linarith)
  have hsn : ∀ t, 0 ≤ s t := fun t => Real.smoothTransition.nonneg _
  have hsl : ∀ t, s t ≤ 1 := fun t => Real.smoothTransition.le_one _
  have hsC : ContDiff ℝ 1 fun t => ((s t : ℝ) : ℂ) := Complex.ofRealCLM.contDiff.comp hs
  by_cases h : w₁ ≠ w₀ ∧ w₂ ≠ w₀
  · have a1 : w₁ - w₀ ≠ 0 := sub_ne_zero.2 h.1
    have a2 : w₂ - w₀ ≠ 0 := sub_ne_zero.2 h.2
    let q : ℝ → ℂ := fun t => w₀ + Complex.exp ((1 - (s t : ℂ)) * Complex.log (w₁ - w₀) +
      (s t : ℂ) * Complex.log (w₂ - w₀))
    refine ⟨q, ?_, fun t ht => ?_, fun t ht => ?_, fun t => ⟨?_, fun _ _ => ?_⟩⟩
    · exact contDiff_const.add ((((contDiff_const.sub hsC).mul contDiff_const).add
        (hsC.mul contDiff_const)).cexp)
    · simp only [q, hs0 t ht, Complex.ofReal_zero, sub_zero, one_mul, zero_mul, add_zero,
        Complex.exp_log a1]; ring
    · simp only [q, hs1 t ht, Complex.ofReal_one, sub_self, one_mul, zero_mul, zero_add,
        Complex.exp_log a2]; ring
    · rw [mem_ball, dist_eq_norm] at h₁ h₂ ⊢
      have hr : 0 < r := (norm_nonneg _).trans_lt h₁
      have b1 := Real.log_lt_log (norm_pos_iff.2 a1) h₁
      have b2 := Real.log_lt_log (norm_pos_iff.2 a2) h₂
      have e : q t - w₀ = Complex.exp ((1 - (s t : ℂ)) * Complex.log (w₁ - w₀) +
        (s t : ℂ) * Complex.log (w₂ - w₀)) := by simp only [q]; ring
      rw [e, Complex.norm_exp, ← Real.exp_log hr]
      refine Real.exp_lt_exp.2 ?_
      have e2 : ((1 - (s t : ℂ)) * Complex.log (w₁ - w₀) + (s t : ℂ) * Complex.log (w₂ - w₀)).re =
          (1 - s t) * Real.log ‖w₁ - w₀‖ + s t * Real.log ‖w₂ - w₀‖ := by
        have : (1 - (s t : ℂ)) = ((1 - s t : ℝ) : ℂ) := by push_cast; rfl
        rw [this, Complex.add_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul, Complex.log_re,
          Complex.log_re]
      rw [e2]
      rcases (hsn t).eq_or_lt with h0 | h0
      · rw [← h0]; linarith
      · nlinarith [hsl t, mul_nonneg (sub_nonneg.2 (hsl t)) (sub_nonneg.2 b1.le),
          mul_pos h0 (sub_pos.2 b2)]
    · simp only [q, ne_eq, add_eq_left]
      exact Complex.exp_ne_zero _
  · let q : ℝ → ℂ := fun t => (1 - (s t : ℂ)) * w₁ + (s t : ℂ) * w₂
    refine ⟨q, ?_, fun t ht => ?_, fun t ht => ?_, fun t => ⟨?_, fun b1 b2 => absurd ⟨b1, b2⟩ h⟩⟩
    · exact ((contDiff_const.sub hsC).mul contDiff_const).add (hsC.mul contDiff_const)
    · simp [q, hs0 t ht]
    · simp [q, hs1 t ht]
    · have := convex_ball w₀ r h₁ h₂ (sub_nonneg.2 (hsl t)) (hsn t) (by ring)
      simpa [q, Complex.real_smul] using this

/-! ## Joining two functions on the line -/

/-- first `a` at double speed, then `b` at double speed -/
noncomputable def join {T : Type*} (a b : ℝ → T) (t : ℝ) : T :=
  if t ≤ 1 / 2 then a (2 * t) else b (2 * t - 1)

section Join

variable {T : Type*} {a b : ℝ → T} {y : T} (ha : ∀ t, 3 / 4 ≤ t → a t = y)
  (hb : ∀ t ≤ 1 / 4, b t = y)

include ha hb

lemma join_left {t : ℝ} (ht : t < 5 / 8) : join a b =ᶠ[𝓝 t] fun t => a (2 * t + 0) := by
  filter_upwards [Iio_mem_nhds ht] with s hs
  have hs : s < 5 / 8 := hs
  unfold join
  split_ifs with h
  · rw [add_zero]
  · rw [hb _ (by linarith), ha _ (by linarith)]

lemma join_right {t : ℝ} (ht : 3 / 8 < t) : join a b =ᶠ[𝓝 t] fun t => b (2 * t + -1) := by
  filter_upwards [Ioi_mem_nhds ht] with s hs
  have hs : 3 / 8 < s := hs
  unfold join
  split_ifs with h
  · rw [hb _ (by linarith), ha _ (by linarith)]
  · rw [sub_eq_add_neg]

end Join

/-! ## Velocities -/

section Surface

variable {S₀ : Type} [TopologicalSpace S₀] [T2Space S₀] [CompactSpace S₀] [ConnectedSpace S₀]
  [bc : ChartedSpace ℂ S₀] [IsManifold 𝓘(ℝ, ℂ) ((⊤ : ℕ∞) : WithTop ℕ∞) S₀] {m : ℕ}
  {p₀ : Fin m → S₀} {κ : Fin m → ℕ}

/-- the preferred chart of the Riemann surface of `α` at `x` -/
noncomputable def ch (α : TranslationStructure S₀ p₀ κ) (x : S₀) : OpenPartialHomeomorph S₀ ℂ :=
  @chartAt ℂ _ S₀ _ α.complexCharts x

lemma ch_mem (α : TranslationStructure S₀ p₀ κ) (x : S₀) :
    ch α x ∈ @IsManifold.maximalAtlas ℂ _ ℂ _ _ ℂ _ 𝓘(ℂ) 1 S₀ _ α.complexCharts :=
  @IsManifold.chart_mem_maximalAtlas ℂ _ ℂ _ _ ℂ _ 𝓘(ℂ) 1 S₀ _ α.complexCharts
    α.isRiemannSurface x

lemma mem_ch (α : TranslationStructure S₀ p₀ κ) (x : S₀) : x ∈ (ch α x).source :=
  @mem_chart_source ℂ S₀ _ _ α.complexCharts x

/-- the inverse of a complex chart is `C¹` for the smooth structure of the surface -/
lemma contMDiffAt_chart_symm (α : TranslationStructure S₀ p₀ κ) {c : OpenPartialHomeomorph S₀ ℂ}
    (hc : c ∈ @IsManifold.maximalAtlas ℂ _ ℂ _ _ ℂ _ 𝓘(ℂ) 1 S₀ _ α.complexCharts) {z : ℂ}
    (hz : z ∈ c.target) : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 c.symm z := by
  have h1 := @contMDiffAt_symm_real S₀ _ α.complexCharts α.isRiemannSurface c hc z hz
  exact @ContMDiffAt.comp ℝ _ ℂ _ _ ℂ _ 𝓘(ℝ, ℂ) ℂ _ ℂ _ _ ℂ _ 𝓘(ℝ, ℂ) S₀ _
    ℂ _ _ ℂ _ 𝓘(ℝ, ℂ) S₀ _ _ α.complexCharts bc c.symm 1 id z
    (α.contMDiff_id_fromComplex (c.symm z)) h1

variable (α : TranslationStructure S₀ p₀ κ) (η : @OneForm S₀ _ α.complexCharts)

lemma formVel_congr {γ γ' : ℝ → S₀} {t : ℝ} (hγ : MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ, ℂ) γ t)
    (h : γ =ᶠ[𝓝 t] γ') : formVel α η γ t = formVel α η γ' t := by
  have h0 := h.self_of_nhds
  obtain ⟨v, hv, h1⟩ := exists_vel_chart α (ch_mem α (γ t)) hγ (mem_ch α (γ t))
  obtain ⟨v', hv', h2⟩ := exists_vel_chart α (ch_mem α (γ t)) (hγ.congr_of_eventuallyEq h.symm)
    (h0 ▸ mem_ch α (γ t))
  have : v = v' := hv.unique (hv'.congr_of_eventuallyEq (h.fun_comp _))
  rw [h1 η, h2 η, this, h0]

lemma formVel_affine {γ : ℝ → S₀} {a b t : ℝ}
    (hγ : MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ, ℂ) γ (a * t + b)) :
    MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ, ℂ) (fun t => γ (a * t + b)) t ∧
      formVel α η (fun t => γ (a * t + b)) t = a * formVel α η γ (a * t + b) := by
  have hs : HasDerivAt (fun t : ℝ => a * t + b) a t := by
    simpa using ((hasDerivAt_id t).const_mul a).add_const b
  have h0 : MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ, ℂ) (fun t => γ (a * t + b)) t :=
    MDifferentiableAt.comp (I' := 𝓘(ℝ)) t (g := γ) (f := fun t => a * t + b) hγ
      hs.differentiableAt.mdifferentiableAt
  refine ⟨h0, ?_⟩
  obtain ⟨v, hv, h1⟩ := exists_vel_chart α (ch_mem α (γ (a * t + b))) hγ (mem_ch α _)
  obtain ⟨v', hv', h2⟩ := exists_vel_chart α (ch_mem α (γ (a * t + b))) h0 (mem_ch α _)
  have : v' = a * v := by
    have := hv.scomp t hs
    rw [Complex.real_smul] at this
    exact hv'.unique this
  rw [h1 η, h2 η, this]; ring

lemma formVel_const {γ : ℝ → S₀} {t : ℝ} {y : S₀} (h : γ =ᶠ[𝓝 t] fun _ => y) :
    formVel α η γ t = 0 := by
  have h0 : MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ, ℂ) γ t := mdifferentiableAt_const.congr_of_eventuallyEq h
  obtain ⟨v, hv, h1⟩ := exists_vel_chart α (ch_mem α (γ t)) h0 (mem_ch α _)
  have : v = 0 := hv.unique ((hasDerivAt_const t (ch α (γ t) y)).congr_of_eventuallyEq
    (h.fun_comp _))
  rw [h1 η, this, mul_zero]

/-! ## Primitives in coordinate disks -/

section Pair

variable {α β : TranslationStructure S₀ p₀ κ} (φ : S₀ ≃ₜ S₀) (ϑ : @OneForm S₀ _ β.complexCharts)
  (ϑ' : @OneForm S₀ _ α.complexCharts)

/-- `φ^* Re ϑ - Re ϑ'` on the velocity of a path -/
noncomputable def vel (γ : ℝ → S₀) (t : ℝ) : ℝ :=
  (formVel β ϑ (φ ∘ γ) t).re - (formVel α ϑ' γ t).re

/-- a primitive of `φ^* Re ϑ - Re ϑ'` in a coordinate disk at `x` -/
structure Loc (x : S₀) where
  c : OpenPartialHomeomorph S₀ ℂ
  C : OpenPartialHomeomorph S₀ ℂ
  r : ℝ
  F : ℂ → ℂ
  G : ℂ → ℂ
  hc : c ∈ @IsManifold.maximalAtlas ℂ _ ℂ _ _ ℂ _ 𝓘(ℂ) 1 S₀ _ α.complexCharts
  hC : C ∈ @IsManifold.maximalAtlas ℂ _ ℂ _ _ ℂ _ 𝓘(ℂ) 1 S₀ _ β.complexCharts
  hx : x ∈ c.source
  hr : 0 < r
  hb : ball (c x) r ⊆ c.target
  hmark : ∀ y ∈ c.source, c y ∈ ball (c x) r → y ∈ range p₀ → y = x
  hφ : ∀ y ∈ c.source, c y ∈ ball (c x) r → φ y ∈ C.source
  hF : ∀ y ∈ c.source, c y ∈ ball (c x) r →
    HasDerivAt F (@OneForm.coeff S₀ _ β.complexCharts ϑ C (C (φ y))) (C (φ y))
  hG : ∀ w ∈ ball (c x) r, HasDerivAt G (@OneForm.coeff S₀ _ α.complexCharts ϑ' c w) w

variable {φ ϑ ϑ'}

namespace Loc

variable {x : S₀} (D : Loc (α := α) φ ϑ ϑ' x)

/-- the disk -/
noncomputable def N : Set S₀ := D.c.source ∩ D.c ⁻¹' ball (D.c x) D.r

lemma isOpen_N : IsOpen D.N := D.c.isOpen_inter_preimage isOpen_ball

lemma mem_N : x ∈ D.N := ⟨D.hx, mem_ball_self (x := D.c x) D.hr⟩

/-- the primitive -/
noncomputable def f (y : S₀) : ℝ := (D.F (D.C (φ y))).re - (D.G (D.c y)).re

lemma continuousOn_f : ContinuousOn D.f D.N := fun y hy => by
  refine ContinuousAt.continuousWithinAt ?_
  have h1 : ContinuousAt (fun y => D.F (D.C (φ y))) y :=
    (D.hF y hy.1 hy.2).continuousAt.comp (f := fun y => D.C (φ y))
      ((D.C.continuousAt (D.hφ y hy.1 hy.2)).comp φ.continuous.continuousAt)
  have h2 : ContinuousAt (fun y => D.G (D.c y)) y :=
    (D.hG _ hy.2).continuousAt.comp (f := D.c) (D.c.continuousAt hy.1)
  exact (Complex.continuous_re.continuousAt.comp h1).sub
    (Complex.continuous_re.continuousAt.comp h2)

/-- **the primitive along a path** -/
lemma hasDerivAt {γ : ℝ → S₀} {t : ℝ} (hγ : MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ, ℂ) γ t)
    (hφγ : MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ, ℂ) (φ ∘ γ) t) (hN : γ t ∈ D.N) :
    HasDerivAt (fun t => D.f (γ t)) (vel φ ϑ ϑ' γ t) t := by
  obtain ⟨v, hv, h1⟩ := exists_vel_chart α D.hc hγ hN.1
  obtain ⟨V, hV, h2⟩ := exists_vel_chart β D.hC hφγ (D.hφ _ hN.1 hN.2)
  have e1 : HasDerivAt (fun t => D.F (D.C (φ (γ t)))) (formVel β ϑ (φ ∘ γ) t) t := by
    have := (D.hF _ hN.1 hN.2).scomp t hV
    rw [smul_eq_mul] at this
    rw [h2 ϑ, mul_comm]
    exact this
  have e2 : HasDerivAt (fun t => D.G (D.c (γ t))) (formVel α ϑ' γ t) t := by
    have := (D.hG _ hN.2).scomp t hv
    rw [smul_eq_mul] at this
    rw [h1 ϑ', mul_comm]
    exact this
  have a1 := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t e1
  have a2 := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t e2
  exact a1.sub a2

end Loc

variable (hϑ : ∀ x, @OneForm.HolomorphicAt S₀ _ β.complexCharts ϑ x)
  (hϑ' : ∀ x, @OneForm.HolomorphicAt S₀ _ α.complexCharts ϑ' x)

omit [T2Space S₀] [CompactSpace S₀] [ConnectedSpace S₀]
  [IsManifold 𝓘(ℝ, ℂ) ((⊤ : ℕ∞) : WithTop ℕ∞) S₀] bc in
/-- a holomorphic form has a primitive in a disk of any chart -/
lemma exists_prim_chart {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) 1 S]
    {η : OneForm S} (hη : ∀ x, η.HolomorphicAt x) {c : OpenPartialHomeomorph S ℂ}
    (hc : c ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 S) {x : S} (hx : x ∈ c.source) :
    ∃ r > 0, ball (c x) r ⊆ c.target ∧ ∃ G : ℂ → ℂ, ∀ w ∈ ball (c x) r,
      HasDerivAt G (η.coeff c w) w := by
  obtain ⟨r, hr, hb⟩ := Metric.mem_nhds_iff.1 (c.open_target.mem_nhds (c.map_source hx))
  obtain ⟨G, hG⟩ := Sat10Top.exists_prim_ray (f := η.coeff c) (c := c x) (r := r) fun w hw =>
    ((OneForm.holomorphicAt_symm_iff_of_mem_maximalAtlas hc (hb hw)).1
      (hη _)).differentiableAt.differentiableWithinAt
  exact ⟨r / 2, half_pos hr, (ball_subset_ball (by linarith)).trans hb, G, hG⟩

include hϑ hϑ' in
/-- **local primitives exist**, in given charts -/
theorem exists_local (x : S₀) {c C : OpenPartialHomeomorph S₀ ℂ}
    (hc : c ∈ @IsManifold.maximalAtlas ℂ _ ℂ _ _ ℂ _ 𝓘(ℂ) 1 S₀ _ α.complexCharts)
    (hC : C ∈ @IsManifold.maximalAtlas ℂ _ ℂ _ _ ℂ _ 𝓘(ℂ) 1 S₀ _ β.complexCharts)
    (hx : x ∈ c.source) (hφx : φ x ∈ C.source) :
    ∃ D : Loc (α := α) φ ϑ ϑ' x, D.c = c ∧ D.C = C := by
  obtain ⟨r₁, hr₁, hb₁, G, hG⟩ := @exists_prim_chart S₀ _ α.complexCharts α.isRiemannSurface ϑ' hϑ'
    c hc x hx
  obtain ⟨r₂, hr₂, hb₂, F, hF⟩ := @exists_prim_chart S₀ _ β.complexCharts β.isRiemannSurface ϑ hϑ
    C hC (φ x) hφx
  have hs : Tendsto c.symm (𝓝 (c x)) (𝓝 x) := by
    have := (c.continuousAt_symm (c.map_source hx)).tendsto
    rwa [c.left_inv hx] at this
  have e1 : ∀ᶠ y in 𝓝 x, y ∉ range p₀ \ {x} :=
    ((finite_range p₀).subset sdiff_subset).isClosed.isOpen_compl.mem_nhds fun hh => hh.2 rfl
  have e2 : ∀ᶠ y in 𝓝 x, φ y ∈ C.source ∧ C (φ y) ∈ ball (C (φ x)) r₂ :=
    φ.continuous.continuousAt.eventually ((C.open_source.eventually_mem hφx).and
      ((C.continuousAt hφx).eventually (isOpen_ball.mem_nhds (mem_ball_self hr₂))))
  obtain ⟨r₃, hr₃, hb₃⟩ := Metric.eventually_nhds_iff_ball.1 (hs.eventually (e1.and e2))
  have hsub : ∀ w ∈ ball (c x) (min r₁ r₃), w ∈ ball (c x) r₁ ∧ w ∈ ball (c x) r₃ := fun w hw =>
    ⟨ball_subset_ball (min_le_left _ _) hw, ball_subset_ball (min_le_right _ _) hw⟩
  refine ⟨⟨c, C, min r₁ r₃, F, G, hc, hC, hx, lt_min hr₁ hr₃, fun w hw => hb₁ (hsub w hw).1,
    fun y hy hyb hyP => ?_, fun y hy hyb => ?_, fun y hy hyb => ?_,
    fun w hw => hG w (hsub w hw).1⟩, rfl, rfl⟩
  · have := (hb₃ _ (hsub _ hyb).2).1
    rw [c.left_inv hy] at this
    by_contra hne
    exact this ⟨hyP, hne⟩
  · have := (hb₃ _ (hsub _ hyb).2).2.1
    rwa [c.left_inv hy] at this
  · have := (hb₃ _ (hsub _ hyb).2).2.2
    rw [c.left_inv hy] at this
    exact hF _ this

/-! ## Paths with a bounded speed -/

variable (φ ϑ ϑ') in
/-- `γ` is a path which is regular at the time `t`, and `U` a primitive along it, with bounds -/
structure GoodAt (γ : ℝ → S₀) (U : ℝ → ℝ) (K : ℝ) (t : ℝ) : Prop where
  smooth : ContMDiffAt 𝓘(ℝ) 𝓘(ℝ, ℂ) 1 γ t
  notMem : γ t ∉ range p₀
  deriv : HasDerivAt U (vel φ ϑ ϑ' γ t) t
  le₁ : ‖formVel β ϑ (φ ∘ γ) t‖ ≤ K
  le₂ : ‖formVel α ϑ' γ t‖ ≤ K

variable {B : SL(2, ℝ)} (hφ : IsAffineHomeo α β B.val φ)

include hφ

namespace GoodAt

variable {γ γ' : ℝ → S₀} {U U' : ℝ → ℝ} {K t : ℝ}

lemma mdiff (h : GoodAt φ ϑ ϑ' γ U K t) : MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ, ℂ) γ t ∧
    MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ, ℂ) (φ ∘ γ) t :=
  ⟨h.smooth.mdifferentiableAt one_ne_zero, ((hφ.contMDiffAt h.notMem).comp t
    h.smooth).mdifferentiableAt one_ne_zero⟩

lemma congr (h : GoodAt φ ϑ ϑ' γ U K t) (h1 : γ' =ᶠ[𝓝 t] γ) (h2 : U' =ᶠ[𝓝 t] U) :
    GoodAt φ ϑ ϑ' γ' U' K t := by
  obtain ⟨m1, m2⟩ := h.mdiff hφ
  have e1 := formVel_congr α ϑ' m1 h1.symm
  have e2 := formVel_congr β ϑ m2 (h1.symm.fun_comp φ)
  refine ⟨h.smooth.congr_of_eventuallyEq h1, h1.self_of_nhds ▸ h.notMem, ?_, ?_, ?_⟩
  · have : vel φ ϑ ϑ' γ' t = vel φ ϑ ϑ' γ t := by
      unfold vel; rw [e1, e2]
    rw [this]
    exact h.deriv.congr_of_eventuallyEq h2
  · refine (le_of_eq ?_).trans h.le₁
    rw [e2]
  · rw [← e1]; exact h.le₂

lemma affine {a b : ℝ} (h : GoodAt φ ϑ ϑ' γ U K (a * t + b)) :
    GoodAt φ ϑ ϑ' (fun t => γ (a * t + b)) (fun t => U (a * t + b)) (|a| * K) t := by
  obtain ⟨m1, m2⟩ := h.mdiff hφ
  have e1 := (formVel_affine α ϑ' m1).2
  have e2 : formVel β ϑ (φ ∘ fun t => γ (a * t + b)) t = a * formVel β ϑ (φ ∘ γ) (a * t + b) :=
    (formVel_affine β ϑ m2).2
  have hs : HasDerivAt (fun t : ℝ => a * t + b) a t := by
    simpa using ((hasDerivAt_id t).const_mul a).add_const b
  refine ⟨?_, h.notMem, ?_, ?_, ?_⟩
  · refine ContMDiffAt.comp (I' := 𝓘(ℝ)) (g := γ) (f := fun t : ℝ => a * t + b) t h.smooth ?_
    exact ContDiffAt.contMDiffAt (by fun_prop)
  · refine (h.deriv.scomp t hs).congr_deriv ?_
    unfold vel
    rw [e1, e2, Complex.re_ofReal_mul, Complex.re_ofReal_mul, smul_eq_mul]
    ring
  · rw [e2, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left h.le₁ (abs_nonneg _)
  · rw [e1, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left h.le₂ (abs_nonneg _)

omit hφ in
lemma mono {K' : ℝ} (h : GoodAt φ ϑ ϑ' γ U K t) (hK : K ≤ K') : GoodAt φ ϑ ϑ' γ U K' t :=
  ⟨h.smooth, h.notMem, h.deriv, h.le₁.trans hK, h.le₂.trans hK⟩

omit hφ in
lemma add_const (h : GoodAt φ ϑ ϑ' γ U K t) (a : ℝ) : GoodAt φ ϑ ϑ' γ (fun t => U t + a) K t :=
  ⟨h.smooth, h.notMem, h.deriv.add_const a, h.le₁, h.le₂⟩

end GoodAt

/-- **joining two good paths** -/
theorem goodAt_join {γ₁ γ₂ : ℝ → S₀} {U₁ U₂ : ℝ → ℝ} {K₁ K₂ : ℝ} {y : S₀} {a : ℝ} (hK₁ : 0 ≤ K₁)
    (hK₂ : 0 ≤ K₂) (h1 : ∀ t, 3 / 4 ≤ t → γ₁ t = y ∧ U₁ t = a)
    (h2 : ∀ t ≤ 1 / 4, γ₂ t = y ∧ U₂ t = a) {t : ℝ}
    (hg1 : t < 5 / 8 → GoodAt φ ϑ ϑ' γ₁ U₁ K₁ (2 * t + 0))
    (hg2 : 1 / 2 ≤ t → GoodAt φ ϑ ϑ' γ₂ U₂ K₂ (2 * t + -1)) :
    GoodAt φ ϑ ϑ' (join γ₁ γ₂) (join U₁ U₂) (2 * (K₁ + K₂)) t := by
  have h1γ := fun t ht => (h1 t ht).1
  have h1U := fun t ht => (h1 t ht).2
  have h2γ := fun t ht => (h2 t ht).1
  have h2U := fun t ht => (h2 t ht).2
  rcases lt_or_ge t (1 / 2) with ht | ht
  · refine (((hg1 (by linarith)).affine hφ).congr hφ (join_left h1γ h2γ (by linarith))
      (join_left h1U h2U (by linarith))).mono ?_
    rw [abs_of_pos two_pos]; linarith
  · refine (((hg2 ht).affine hφ).congr hφ (join_right h1γ h2γ (by linarith))
      (join_right h1U h2U (by linarith))).mono ?_
    rw [abs_of_pos two_pos]; linarith

/-! ## Legs -/

omit hφ in
/-- a continuous function on the line that vanishes off `[0, 1]` is bounded -/
lemma exists_bound {g : ℝ → ℂ} (hg : Continuous g) (h0 : ∀ t ∉ Icc (0 : ℝ) 1, g t = 0) :
    ∃ K, 0 ≤ K ∧ ∀ t, ‖g t‖ ≤ K := by
  obtain ⟨K, hK⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hg.continuousOn
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK 0 (left_mem_Icc.2 zero_le_one))
  refine ⟨K, hK0, fun t => ?_⟩
  by_cases ht : t ∈ Icc (0 : ℝ) 1
  · exact hK t ht
  · rw [h0 t ht, norm_zero]; exact hK0

variable (φ ϑ ϑ') in
/-- a `C¹` path from the zero `i` to the regular point `x`, with no zero after the start, of bounded
speed, along which the integral of `φ^* Re ϑ - Re ϑ'` is `a` -/
def Leg (i : Fin m) (x : S₀) (a : ℝ) : Prop :=
  ∃ (γ : ℝ → S₀) (U : ℝ → ℝ) (K : ℝ), 0 ≤ K ∧ ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) 1 γ ∧ γ 0 = p₀ i ∧ U 0 = 0 ∧
    Continuous U ∧ (∀ t, 3 / 4 ≤ t → γ t = x ∧ U t = a) ∧ ∀ t, 0 < t → GoodAt φ ϑ ϑ' γ U K t

/-- **the integral along a leg depends on the end point only**, if the periods from the zero to
itself vanish -/
theorem Leg.unique {i : Fin m} (hper : ∀ γ, IsRelPath p₀ κ i i γ →
      (formPeriod β ϑ (φ ∘ γ)).re - (formPeriod α ϑ' γ).re = 0) {x : S₀} {a b : ℝ}
    (h1 : Leg φ ϑ ϑ' i x a) (h2 : Leg φ ϑ ϑ' i x b) (hϑ : ∀ x,
      @OneForm.HolomorphicAt S₀ _ β.complexCharts ϑ x)
    (hϑ' : ∀ x, @OneForm.HolomorphicAt S₀ _ α.complexCharts ϑ' x) : a = b := by
  obtain ⟨γ₁, U₁, K₁, hK₁, hs₁, h0₁, hz₁, hc₁, he₁, hg₁⟩ := h1
  obtain ⟨γ₂, U₂, K₂, hK₂, hs₂, h0₂, hz₂, hc₂, he₂, hg₂⟩ := h2
  let δ : ℝ → S₀ := fun t => γ₂ (-1 * t + 1)
  let V : ℝ → ℝ := fun t => U₂ (-1 * t + 1) + (a - b)
  have hδ : ∀ t ≤ 1 / 4, δ t = x ∧ V t = a := fun t ht => by
    obtain ⟨e1, e2⟩ := he₂ (-1 * t + 1) (by linarith)
    exact ⟨e1, by simp only [V]; rw [e2]; ring⟩
  have hδs : ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) 1 δ := hs₂.comp (I' := 𝓘(ℝ))
    (ContDiff.contMDiff (by fun_prop : ContDiff ℝ 1 fun t : ℝ => -1 * t + 1))
  have hVc : Continuous V := (hc₂.comp (by fun_prop)).add continuous_const
  set γ := join γ₁ δ with hγ
  set U := join U₁ V with hU
  have hgood : ∀ t ∈ Ioo (0 : ℝ) 1, GoodAt φ ϑ ϑ' γ U (2 * (K₁ + K₂)) t := fun t ht => by
    refine goodAt_join hφ hK₁ hK₂ he₁ hδ (fun _ => hg₁ _ (by linarith [ht.1])) fun _ => ?_
    have := ((hg₂ (-1 * (2 * t + -1) + 1) (by linarith [ht.2])).affine hφ).add_const (a - b)
    rwa [abs_neg, abs_one, one_mul] at this
  have hsm : ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) 1 γ := fun t => by
    rcases lt_or_ge t (1 / 2) with ht | ht
    · refine ContMDiffAt.congr_of_eventuallyEq ?_ (join_left (fun t ht => (he₁ t ht).1)
        (fun t ht => (hδ t ht).1) (by linarith))
      exact (hs₁.comp (I' := 𝓘(ℝ))
        (ContDiff.contMDiff (by fun_prop : ContDiff ℝ 1 fun t : ℝ => 2 * t + 0))) t
    · refine ContMDiffAt.congr_of_eventuallyEq ?_ (join_right (fun t ht => (he₁ t ht).1)
        (fun t ht => (hδ t ht).1) (by linarith))
      exact (hδs.comp (I' := 𝓘(ℝ))
        (ContDiff.contMDiff (by fun_prop : ContDiff ℝ 1 fun t : ℝ => 2 * t + -1))) t
  have hUc : Continuous U := continuous_iff_continuousAt.2 fun t => by
    rcases lt_or_ge t (1 / 2) with ht | ht
    · exact (hc₁.comp (by fun_prop : Continuous fun t : ℝ => 2 * t + 0)).continuousAt.congr
        (join_left (fun t ht => (he₁ t ht).2) (fun t ht => (hδ t ht).2) (by linarith)).symm
    · exact (hVc.comp (by fun_prop : Continuous fun t : ℝ => 2 * t + -1)).continuousAt.congr
        (join_right (fun t ht => (he₁ t ht).2) (fun t ht => (hδ t ht).2) (by linarith)).symm
  have hγ0 : γ 0 = p₀ i := by
    simp only [hγ, join]; norm_num [h0₁]
  have hγ1 : γ 1 = p₀ i := by
    simp only [hγ, join, δ]; norm_num [h0₂]
  have hrel : IsRelPath p₀ κ i i γ := .arc hsm hγ0 hγ1 fun t ht => (hgood t ht).notMem
  have hi : ∀ g : ℝ → ℂ, (∀ t ∈ Ioo (0 : ℝ) 1, ContinuousAt g t ∧ ‖g t‖ ≤ 2 * (K₁ + K₂)) →
      IntervalIntegrable g volume 0 1 := fun g hg => by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]
    exact ⟨ContinuousOn.aestronglyMeasurable
      (fun t ht => (hg t ht).1.continuousWithinAt) measurableSet_Ioo,
      HasFiniteIntegral.of_bounded (C := 2 * (K₁ + K₂))
        (ae_restrict_of_forall_mem measurableSet_Ioo fun t ht => (hg t ht).2)⟩
  have i1 := hi (formVel β ϑ (φ ∘ γ)) fun t ht => ⟨continuousAt_formVel β hϑ
    ((hφ.contMDiffAt (hgood t ht).notMem).comp t (hgood t ht).smooth), (hgood t ht).le₁⟩
  have i2 := hi (formVel α ϑ' γ) fun t ht => ⟨continuousAt_formVel α hϑ' (hgood t ht).smooth,
    (hgood t ht).le₂⟩
  have r1 : IntervalIntegrable (fun t => (formVel β ϑ (φ ∘ γ) t).re) volume 0 1 :=
    ⟨Complex.reCLM.integrable_comp i1.1, Complex.reCLM.integrable_comp i1.2⟩
  have r2 : IntervalIntegrable (fun t => (formVel α ϑ' γ t).re) volume 0 1 :=
    ⟨Complex.reCLM.integrable_comp i2.1, Complex.reCLM.integrable_comp i2.2⟩
  have e1 := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hUc.continuousOn
    (fun t ht => (hgood t ht).deriv) (r1.sub r2)
  have e2 := hper γ hrel
  rw [formPeriod_eq, formPeriod_eq] at e2
  have e3 := Complex.reCLM.intervalIntegral_comp_comm i1
  have e4 := Complex.reCLM.intervalIntegral_comp_comm i2
  simp only [Complex.reCLM_apply] at e3 e4
  rw [← e3, ← e4, ← intervalIntegral.integral_sub r1 r2] at e2
  have e5 : ∫ t in (0 : ℝ)..1, vel φ ϑ ϑ' γ t = 0 := e2
  rw [e5] at e1
  have hU0 : U 0 = 0 := by simp only [hU, join]; norm_num [hz₁]
  have hU1 : U 1 = a - b := by simp only [hU, join, V]; norm_num; assumption
  rw [hU0, hU1] at e1
  linarith

/-- **a leg can be prolonged in a coordinate disk** -/
theorem Leg.extend {i : Fin m} (hϑ : ∀ x, @OneForm.HolomorphicAt S₀ _ β.complexCharts ϑ x)
    (hϑ' : ∀ x, @OneForm.HolomorphicAt S₀ _ α.complexCharts ϑ' x) {x : S₀}
    (D : Loc (α := α) φ ϑ ϑ' x) {y₁ y₂ : S₀} (h1 : y₁ ∈ D.N) (h2 : y₂ ∈ D.N)
    (hp1 : y₁ ∉ range p₀) (hp2 : y₂ ∉ range p₀) {a : ℝ} (h : Leg φ ϑ ϑ' i y₁ a) :
    Leg φ ϑ ϑ' i y₂ (a + (D.f y₂ - D.f y₁)) := by
  obtain ⟨γ₁, U₁, K₁, hK₁, hs₁, h0₁, hU₀, hc₁, he₁, hg₁⟩ := h
  obtain ⟨q, hq, hq0, hq1, hqb⟩ := exists_disk_path h1.2 h2.2
  let δ : ℝ → S₀ := fun t => D.c.symm (q t)
  have hcδ : ∀ t, D.c (δ t) = q t := fun t => D.c.right_inv (D.hb (hqb t).1)
  have hδN : ∀ t, δ t ∈ D.N := fun t =>
    ⟨D.c.map_target (D.hb (hqb t).1), by rw [mem_preimage, hcδ]; exact (hqb t).1⟩
  have hδP : ∀ t, δ t ∉ range p₀ := fun t hP => by
    have e := D.hmark _ (hδN t).1 (hδN t).2 hP
    have hx : x ∈ range p₀ := e ▸ hP
    have hne : ∀ y ∈ D.N, y ∉ range p₀ → D.c y ≠ D.c x := fun y hy hyP hc =>
      hyP (D.c.injOn hy.1 D.hx hc ▸ hx)
    refine (hqb t).2 (hne _ h1 hp1) (hne _ h2 hp2) ?_
    rw [← hcδ, e]
  have hδ0 : ∀ t ≤ 1 / 4, δ t = y₁ := fun t ht => by
    simp only [δ]; rw [hq0 t ht, D.c.left_inv h1.1]
  have hδ1 : ∀ t, 1 / 2 ≤ t → δ t = y₂ := fun t ht => by
    simp only [δ]; rw [hq1 t ht, D.c.left_inv h2.1]
  have hδs : ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) 1 δ := fun t =>
    ContMDiffAt.comp (I' := 𝓘(ℝ, ℂ)) (g := D.c.symm) (f := q) t
      (contMDiffAt_chart_symm α D.hc (D.hb (hqb t).1)) hq.contMDiff.contMDiffAt
  have hφδ : ∀ t, ContMDiffAt 𝓘(ℝ) 𝓘(ℝ, ℂ) 1 (φ ∘ δ) t := fun t =>
    (hφ.contMDiffAt (hδP t)).comp t (hδs t)
  have hconst : ∀ t ∉ Icc (0 : ℝ) 1, ∃ y, δ =ᶠ[𝓝 t] fun _ => y := fun t ht => by
    simp only [mem_Icc, not_and_or, not_le] at ht
    rcases ht with ht | ht
    · refine ⟨y₁, ?_⟩
      filter_upwards [Iio_mem_nhds ht] with s hs
      exact hδ0 s (by have : s < 0 := hs; linarith)
    · refine ⟨y₂, ?_⟩
      filter_upwards [Ioi_mem_nhds ht] with s hs
      exact hδ1 s (by have : 1 < s := hs; linarith)
  obtain ⟨B₁, hB₁, hb₁⟩ := exists_bound (g := formVel β ϑ (φ ∘ δ))
    (continuous_iff_continuousAt.2 fun t => continuousAt_formVel β hϑ (hφδ t)) fun t ht => by
      obtain ⟨y, hy⟩ := hconst t ht
      exact formVel_const β ϑ (y := φ y) (hy.fun_comp φ)
  obtain ⟨B₂, hB₂, hb₂⟩ := exists_bound (g := formVel α ϑ' δ)
    (continuous_iff_continuousAt.2 fun t => continuousAt_formVel α hϑ' (hδs t)) fun t ht => by
      obtain ⟨y, hy⟩ := hconst t ht
      exact formVel_const α ϑ' hy
  let V : ℝ → ℝ := fun t => D.f (δ t) + (a - D.f y₁)
  have hVg : ∀ t, GoodAt φ ϑ ϑ' δ V (B₁ + B₂) t := fun t =>
    ⟨hδs t, hδP t, (D.hasDerivAt ((hδs t).mdifferentiableAt one_ne_zero)
      ((hφδ t).mdifferentiableAt one_ne_zero) (hδN t)).add_const _,
      (hb₁ t).trans (by linarith), (hb₂ t).trans (by linarith)⟩
  have hVc : Continuous V := (continuousOn_univ.1
    (D.continuousOn_f.comp hδs.continuous.continuousOn fun t _ => hδN t)).add continuous_const
  have hδ : ∀ t ≤ 1 / 4, δ t = y₁ ∧ V t = a := fun t ht =>
    ⟨hδ0 t ht, by simp only [V]; rw [hδ0 t ht]; ring⟩
  refine ⟨join γ₁ δ, join U₁ V, 2 * (K₁ + (B₁ + B₂)), by positivity, fun t => ?_, ?_, ?_,
    continuous_iff_continuousAt.2 fun t => ?_, fun t ht => ?_, fun t ht => ?_⟩
  · rcases lt_or_ge t (1 / 2) with ht | ht
    · refine ContMDiffAt.congr_of_eventuallyEq ?_ (join_left (fun t ht => (he₁ t ht).1)
        (fun t ht => (hδ t ht).1) (by linarith))
      exact (hs₁.comp (I' := 𝓘(ℝ))
        (ContDiff.contMDiff (by fun_prop : ContDiff ℝ 1 fun t : ℝ => 2 * t + 0))) t
    · refine ContMDiffAt.congr_of_eventuallyEq ?_ (join_right (fun t ht => (he₁ t ht).1)
        (fun t ht => (hδ t ht).1) (by linarith))
      exact (hδs.comp (I' := 𝓘(ℝ))
        (ContDiff.contMDiff (by fun_prop : ContDiff ℝ 1 fun t : ℝ => 2 * t + -1))) t
  · simp only [join]; norm_num [h0₁]
  · simp only [join]; norm_num; assumption
  · rcases lt_or_ge t (1 / 2) with ht | ht
    · exact (hc₁.comp (by fun_prop : Continuous fun t : ℝ => 2 * t + 0)).continuousAt.congr
        (join_left (fun t ht => (he₁ t ht).2) (fun t ht => (hδ t ht).2) (by linarith)).symm
    · exact (hVc.comp (by fun_prop : Continuous fun t : ℝ => 2 * t + -1)).continuousAt.congr
        (join_right (fun t ht => (he₁ t ht).2) (fun t ht => (hδ t ht).2) (by linarith)).symm
  · have h3 : ¬ t ≤ 1 / 2 := by linarith
    simp only [join, h3, ↓reduceIte, V]
    rw [hδ1 _ (by linarith)]
    exact ⟨rfl, by ring⟩
  · exact goodAt_join hφ hK₁ (by positivity) he₁ hδ (fun _ => hg₁ _ (by linarith)) fun _ => hVg _

/-! ## The first leg, at a zero -/

omit hφ in
lemma matC_inv (B : SL(2, ℝ)) (v : ℂ) : matC (B⁻¹).val (matC B.val v) = v := by
  have hd : B.val 0 0 * B.val 1 1 - B.val 0 1 * B.val 1 0 = 1 := by
    rw [← Matrix.det_fin_two]; exact B.2
  have e : ∀ (M : Matrix (Fin 2) (Fin 2) ℝ) (v : ℂ),
      matC M v = ⟨M 0 0 * v.re + M 0 1 * v.im, M 1 0 * v.re + M 1 1 * v.im⟩ := fun M v =>
    matC_apply M (by ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct])
  rw [e, e]
  simp only [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val', Matrix.cons_val_fin_one]
  apply Complex.ext
  · simp only; linear_combination v.re * hd
  · simp only; linear_combination v.im * hd

/-- the velocity of the image of a path -/
lemma formVel_ω_affine {γ : ℝ → S₀} {t : ℝ} (hγ : MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ, ℂ) γ t)
    (ht : γ t ∉ range p₀) : formVel β β.ω (φ ∘ γ) t = matC B.val (formVel α α.ω γ t) := by
  refine (matC_apply _ ?_).symm
  have h1 := hφ.form (γ t) ht
    (mfderiv 𝓘(ℝ) 𝓘(ℝ, ℂ) γ t ((NormedSpace.fromTangentSpace t).symm 1))
  have hc' : formVel β β.ω (φ ∘ γ) t = β.complexCovector (φ (γ t)) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ (γ t)
      (mfderiv 𝓘(ℝ) 𝓘(ℝ, ℂ) γ t ((NormedSpace.fromTangentSpace t).symm 1))) := by
    rw [formVel_ω]
    simp only [pathVelocity]
    rw [mfderiv_comp t (hφ.mdifferentiableAt ht) hγ]
    rfl
  rw [hc']
  exact h1

/-- **there is a leg from every zero** -/
theorem exists_leg (hϑ : ∀ x, @OneForm.HolomorphicAt S₀ _ β.complexCharts ϑ x)
    (hϑ' : ∀ x, @OneForm.HolomorphicAt S₀ _ α.complexCharts ϑ' x) (i : Fin m) :
    ∃ x a, x ∉ range p₀ ∧ Leg φ ϑ ϑ' i x a := by
  obtain ⟨𝓛, hk, h𝓛⟩ := exists_natural α
  obtain ⟨𝓛', hk', h𝓛'⟩ := exists_natural β
  set p := p₀ i with hp
  set k := 𝓛.k p with hkp
  have hkk : 𝓛'.k p = k := by rw [hkp, hk, hk']
  have hφp : φ p = p := hφ.map_marked i
  obtain ⟨D, hDc, hDC⟩ := exists_local (φ := φ) hϑ hϑ' p (h𝓛 p).1 (h𝓛' p).1 (𝓛.mem p)
    (by rw [hφp]; exact 𝓛'.mem p)
  have hc0 : D.c p = 0 := by rw [hDc, 𝓛.c_self]
  have hC0 : D.C (φ p) = 0 := by rw [hDC, hφp, 𝓛'.c_self]
  -- the coefficient of `ϑ` is bounded near the zero
  have hcoef : ContinuousAt (@OneForm.coeff S₀ _ β.complexCharts ϑ D.C) 0 := by
    have h1 := D.hφ p D.hx (mem_ball_self (x := D.c p) D.hr)
    have h2 := (@OneForm.holomorphicAt_iff_of_mem_maximalAtlas S₀ _ β.complexCharts ϑ D.C
      β.isRiemannSurface (φ p) D.hC h1).1 (hϑ _)
    rw [hC0] at h2
    exact h2.continuousAt
  have hs : Tendsto D.c.symm (𝓝 0) (𝓝 p) := by
    have := (D.c.continuousAt_symm (D.c.map_source D.hx)).tendsto
    rwa [D.c.left_inv D.hx, hc0] at this
  have hW : Tendsto (fun w => D.C (φ (D.c.symm w))) (𝓝 0) (𝓝 0) := by
    have h1 : ContinuousAt (fun y => D.C (φ y)) p := (D.C.continuousAt
      (D.hφ p D.hx (mem_ball_self (x := D.c p) D.hr))).comp φ.continuous.continuousAt
    have h2 := h1.tendsto.comp hs
    rwa [hC0] at h2
  set M := ‖@OneForm.coeff S₀ _ β.complexCharts ϑ D.C 0‖ + 1 with hM
  have hM0 : 0 ≤ M := by positivity
  have ev : ∀ᶠ w in 𝓝 (0 : ℂ), w ∈ ball (0 : ℂ) D.r ∧ w ∈ ball (0 : ℂ) (𝓛.δ p) ∧
      D.C (φ (D.c.symm w)) ∈ ball (0 : ℂ) (𝓛'.δ p) ∧
      ‖@OneForm.coeff S₀ _ β.complexCharts ϑ D.C (D.C (φ (D.c.symm w)))‖ ≤ M := by
    refine (eventually_mem_set.2 (ball_mem_nhds _ D.hr)).and
      ((eventually_mem_set.2 (ball_mem_nhds _ (𝓛.δ_pos p))).and
        ((hW.eventually (ball_mem_nhds _ (𝓛'.δ_pos p))).and ?_))
    have h1 := (hcoef.norm.tendsto).comp hW
    exact (h1.eventually (Iio_mem_nhds (lt_add_one _))).mono fun w hw => le_of_lt hw
  obtain ⟨ρ, hρ, hb⟩ := Metric.eventually_nhds_iff_ball.1 ev
  -- the radial path
  let s : ℝ → ℝ := fun t => Real.smoothTransition (4 / 3 * t)
  have hsC : ContDiff ℝ 1 s := Real.smoothTransition.contDiff.comp (by fun_prop)
  have hsn : ∀ t, 0 ≤ s t := fun t => Real.smoothTransition.nonneg _
  have hsl : ∀ t, s t ≤ 1 := fun t => Real.smoothTransition.le_one _
  have hs0 : ∀ t ≤ 0, s t = 0 := fun t ht => Real.smoothTransition.zero_of_nonpos (by linarith)
  have hs1 : ∀ t, 3 / 4 ≤ t → s t = 1 := fun t ht =>
    Real.smoothTransition.one_of_one_le (by linarith)
  have hsp : ∀ t, 0 < t → 0 < s t := fun t ht => Real.smoothTransition.pos_of_pos (by linarith)
  let w : ℝ → ℂ := fun t => (s t : ℂ) * ((ρ / 2 : ℝ) : ℂ)
  have hwC : ContDiff ℝ 1 w := (Complex.ofRealCLM.contDiff.comp hsC).mul contDiff_const
  have hwb : ∀ t, w t ∈ ball (0 : ℂ) ρ := fun t => by
    rw [mem_ball_zero_iff]
    simp only [w]
    rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (hsn t), abs_of_pos (half_pos hρ)]
    nlinarith [hsl t, hsn t]
  have hw0 : ∀ t, 0 < t → w t ≠ 0 := fun t ht => mul_ne_zero
    (Complex.ofReal_ne_zero.2 (hsp t ht).ne') (Complex.ofReal_ne_zero.2 (half_pos hρ).ne')
  have hwd : ∀ t, HasDerivAt w (deriv w t) t := fun t =>
    (hwC.differentiable one_ne_zero t).hasDerivAt
  obtain ⟨K₀, hK₀, hwK⟩ := exists_bound (g := deriv w) (hwC.continuous_deriv le_rfl) fun t ht => by
    simp only [mem_Icc, not_and_or, not_le] at ht
    have : ∃ y, w =ᶠ[𝓝 t] fun _ => y := by
      rcases ht with ht | ht
      · refine ⟨0, ?_⟩
        filter_upwards [Iio_mem_nhds ht] with t' ht'
        simp only [w, hs0 t' (le_of_lt ht')]; simp
      · refine ⟨((ρ / 2 : ℝ) : ℂ), ?_⟩
        filter_upwards [Ioi_mem_nhds ht] with t' ht'
        simp only [w, hs1 t' (by have : 1 < t' := ht'; linarith)]; simp
    obtain ⟨y, hy⟩ := this
    rw [hy.deriv_eq, deriv_const]
  let γ : ℝ → S₀ := fun t => D.c.symm (w t)
  have hbt : ∀ t, w t ∈ D.c.target := fun t => D.hb (by rw [hc0]; exact (hb _ (hwb t)).1)
  have hcγ : ∀ t, D.c (γ t) = w t := fun t => D.c.right_inv (hbt t)
  have hγN : ∀ t, γ t ∈ D.N := fun t =>
    ⟨D.c.map_target (hbt t), by rw [mem_preimage, hcγ, hc0]; exact (hb _ (hwb t)).1⟩
  have hγ0 : γ 0 = p := by
    have : w 0 = D.c p := by simp only [w, hs0 0 le_rfl]; rw [hc0]; simp
    simp only [γ]; rw [this, D.c.left_inv D.hx]
  have hγP : ∀ t, 0 < t → γ t ∉ range p₀ := fun t ht hP => hw0 t ht (by
    have e := D.hmark _ (hγN t).1 (hγN t).2 hP
    rw [← hcγ, e, hc0])
  have hγs : ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) 1 γ := fun t =>
    ContMDiffAt.comp (I' := 𝓘(ℝ, ℂ)) (g := D.c.symm) (f := w) t
      (contMDiffAt_chart_symm α D.hc (hbt t)) hwC.contMDiff.contMDiffAt
  have hφγ : ∀ t, 0 < t → ContMDiffAt 𝓘(ℝ) 𝓘(ℝ, ℂ) 1 (φ ∘ γ) t := fun t ht =>
    (hφ.contMDiffAt (hγP t ht)).comp t (hγs t)
  -- the image path in the coordinate of `β`
  let W : ℝ → ℂ := fun t => D.C (φ (γ t))
  have hWc : Continuous W := continuous_iff_continuousAt.2 fun t =>
    ((D.C.continuousAt (D.hφ _ (hγN t).1 (hγN t).2)).comp φ.continuous.continuousAt).comp
      (f := γ) hγs.continuous.continuousAt
  have hωα : ∀ t, @OneForm.coeff S₀ _ α.complexCharts α.ω D.c (w t) = (k + 1 : ℂ) * w t ^ k :=
    fun t => by rw [hDc]; exact (h𝓛 p).2 _ (hb _ (hwb t)).2.1
  have hωβ : ∀ t, @OneForm.coeff S₀ _ β.complexCharts β.ω D.C (W t) = (k + 1 : ℂ) * W t ^ k :=
    fun t => by
      have := (h𝓛' p).2 (W t) (hb _ (hwb t)).2.2.1
      rwa [← hDC, hkk] at this
  have hvel : ∀ t, 0 < t → ∃ V, HasDerivAt W V t ∧ (∀ η, formVel β η (φ ∘ γ) t =
      @OneForm.coeff S₀ _ β.complexCharts η D.C (W t) * V) ∧
      (k + 1 : ℂ) * W t ^ k * V = matC B.val ((k + 1 : ℂ) * w t ^ k * deriv w t) := fun t ht => by
    obtain ⟨V, hV, h2⟩ := exists_vel_chart β D.hC ((hφγ t ht).mdifferentiableAt one_ne_zero)
      (D.hφ _ (hγN t).1 (hγN t).2)
    obtain ⟨v, hv, h1⟩ := exists_vel_chart α D.hc ((hγs t).mdifferentiableAt one_ne_zero) (hγN t).1
    have hvw : v = deriv w t := hv.unique ((hwd t).congr_of_eventuallyEq
      (Eventually.of_forall hcγ))
    refine ⟨V, hV, h2, ?_⟩
    have h3 := formVel_ω_affine hφ ((hγs t).mdifferentiableAt one_ne_zero) (hγP t ht)
    rw [h2, h1, hcγ, hωα, hvw] at h3
    rw [← h3]
    change _ = @OneForm.coeff S₀ _ β.complexCharts β.ω D.C (W t) * V
    rw [hωβ]
  -- the developed image is the linear image
  let E : ℝ → ℂ := fun t => W t ^ (k + 1) - matC B.val (w t ^ (k + 1))
  have hEc : Continuous E := (hWc.pow _).sub ((matC B.val).continuous.comp (hwC.continuous.pow _))
  have hEd : ∀ t, 0 < t → HasDerivAt E 0 t := fun t ht => by
    obtain ⟨V, hV, -, h3⟩ := hvel t ht
    have e1 := hV.fun_pow (k + 1)
    have e2 := (matC B.val).hasFDerivAt.comp_hasDerivAt t ((hwd t).fun_pow (k + 1))
    refine (e1.sub e2).congr_deriv ?_
    simp only [Nat.add_sub_cancel]
    push_cast
    rw [h3, sub_self]
  have hE : ∀ t, 0 < t → E t = 0 := fun t ht => by
    have h1 : ∀ u, 0 < u → E u = E t := fun u hu =>
      (isOpen_Ioi (a := (0 : ℝ))).is_const_of_deriv_eq_zero isPreconnected_Ioi
        (fun x hx => (hEd x hx).differentiableAt.differentiableWithinAt)
        (fun x hx => (hEd x hx).deriv) hu ht
    have h2 : Tendsto E (𝓝[>] 0) (𝓝 (E 0)) := hEc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have h3 : Tendsto E (𝓝[>] 0) (𝓝 (E t)) := tendsto_const_nhds.congr' (by
      filter_upwards [self_mem_nhdsWithin] with u hu using (h1 u hu).symm)
    have h4 : E 0 = 0 := by
      have a1 : W 0 = 0 := by simp only [W]; rw [hγ0, hC0]
      have a2 : w 0 = 0 := by simp only [w, hs0 0 le_rfl]; simp
      simp only [E, a1, a2]; simp
    rw [← tendsto_nhds_unique h2 h3, h4]
  -- the two coordinates are comparable
  set K₁ : ℝ := max 1 ‖matC (B⁻¹).val‖ with hK₁
  have hK₁1 : 1 ≤ K₁ := le_max_left _ _
  have hwW : ∀ t, 0 < t → ‖w t‖ ≤ K₁ * ‖W t‖ := fun t ht => by
    have h1 : W t ^ (k + 1) = matC B.val (w t ^ (k + 1)) := sub_eq_zero.1 (hE t ht)
    have h2 : ‖w t‖ ^ (k + 1) ≤ (K₁ * ‖W t‖) ^ (k + 1) := by
      calc ‖w t‖ ^ (k + 1) = ‖matC (B⁻¹).val (W t ^ (k + 1))‖ := by
            rw [h1, matC_inv, norm_pow]
        _ ≤ ‖matC (B⁻¹).val‖ * ‖W t‖ ^ (k + 1) := by
            rw [← norm_pow]; exact ContinuousLinearMap.le_opNorm _ _
        _ ≤ K₁ ^ (k + 1) * ‖W t‖ ^ (k + 1) := by
            exact mul_le_mul_of_nonneg_right ((le_max_right (1 : ℝ) _).trans
              (le_self_pow₀ hK₁1 (Nat.succ_ne_zero k))) (pow_nonneg (norm_nonneg _) _)
        _ = _ := (mul_pow _ _ _).symm
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) (Nat.succ_ne_zero k)).1 h2
  have hVle : ∀ t, 0 < t → ‖formVel β ϑ (φ ∘ γ) t‖ ≤ M * (‖matC B.val‖ * K₁ ^ k * K₀) :=
    fun t ht => by
      obtain ⟨V, -, h2, h3⟩ := hvel t ht
      rw [h2 ϑ, norm_mul]
      refine mul_le_mul (hb _ (hwb t)).2.2.2 ?_ (norm_nonneg _) hM0
      have hW0 : 0 < ‖W t‖ := by
        have := hwW t ht
        have h4 := norm_pos_iff.2 (hw0 t ht)
        rcases (norm_nonneg (W t)).eq_or_lt with h5 | h5
        · rw [← h5, mul_zero] at this; linarith
        · exact h5
      have hk1 : 0 < ‖(k + 1 : ℂ)‖ := norm_pos_iff.2 (Nat.cast_add_one_ne_zero k)
      have h4 : ‖(k + 1 : ℂ)‖ * ‖W t‖ ^ k * ‖V‖ ≤
          ‖matC B.val‖ * (‖(k + 1 : ℂ)‖ * ‖w t‖ ^ k * ‖deriv w t‖) := by
        have := ContinuousLinearMap.le_opNorm (matC B.val) ((k + 1 : ℂ) * w t ^ k * deriv w t)
        rw [← h3] at this
        simpa only [norm_mul, norm_pow] using this
      have h5 : ‖w t‖ ^ k * ‖deriv w t‖ ≤ K₁ ^ k * ‖W t‖ ^ k * K₀ := by
        rw [← mul_pow]
        exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (hwW t ht) k) (hwK t) (norm_nonneg _)
          (by positivity)
      have h6 : (‖(k + 1 : ℂ)‖ * ‖W t‖ ^ k) * ‖V‖ ≤
          (‖(k + 1 : ℂ)‖ * ‖W t‖ ^ k) * (‖matC B.val‖ * K₁ ^ k * K₀) := by
        refine h4.trans ?_
        have := mul_le_mul_of_nonneg_left h5 (mul_nonneg (norm_nonneg (matC B.val)) hk1.le)
        nlinarith [this]
      exact le_of_mul_le_mul_left h6 (by positivity)
  obtain ⟨K₂, hK₂, hb₂⟩ := exists_bound (g := formVel α ϑ' γ)
    (continuous_iff_continuousAt.2 fun t => continuousAt_formVel α hϑ' (hγs t)) fun t ht => by
      simp only [mem_Icc, not_and_or, not_le] at ht
      rcases ht with ht | ht
      · refine formVel_const α ϑ' (y := D.c.symm 0) ?_
        filter_upwards [Iio_mem_nhds ht] with t' ht'
        simp only [γ, w, hs0 t' (le_of_lt ht')]; simp
      · refine formVel_const α ϑ' (y := D.c.symm ((ρ / 2 : ℝ) : ℂ)) ?_
        filter_upwards [Ioi_mem_nhds ht] with t' ht'
        simp only [γ, w, hs1 t' (by have : 1 < t' := ht'; linarith)]; simp
  have hγ1 : ∀ t, 3 / 4 ≤ t → γ t = γ 1 := fun t ht => by
    simp only [γ, w, hs1 t ht, hs1 1 (by norm_num)]
  refine ⟨γ 1, D.f (γ 1) + -D.f p, hγP 1 one_pos, γ, fun t => D.f (γ t) + -D.f p,
    M * (‖matC B.val‖ * K₁ ^ k * K₀) + K₂, by positivity, hγs, hγ0, ?_, ?_,
    fun t ht => ⟨hγ1 t ht, by beta_reduce; rw [hγ1 t ht]⟩, fun t ht => ⟨hγs t, hγP t ht, ?_, ?_,
        ?_⟩⟩
  · simp only [hγ0]; ring
  · exact (continuousOn_univ.1 (D.continuousOn_f.comp hγs.continuous.continuousOn
      fun t _ => hγN t)).add continuous_const
  · exact (D.hasDerivAt ((hγs t).mdifferentiableAt one_ne_zero)
      ((hφγ t ht).mdifferentiableAt one_ne_zero) (hγN t)).add_const _
  · exact (hVle t ht).trans (by linarith)
  · exact (hb₂ t).trans (le_add_of_nonneg_left (by positivity))

/-! ## The function -/

/-- **`φ^* Re ϑ - Re ϑ'` is the differential of a function** `u` on the surface: at every point `u`
is a local primitive up to a constant, at the zeros too -/
theorem exists_primitive (hϑ : ∀ x, @OneForm.HolomorphicAt S₀ _ β.complexCharts ϑ x)
    (hϑ' : ∀ x, @OneForm.HolomorphicAt S₀ _ α.complexCharts ϑ' x) (i : Fin m)
    (hper : ∀ γ, IsRelPath p₀ κ i i γ →
      (formPeriod β ϑ (φ ∘ γ)).re - (formPeriod α ϑ' γ).re = 0)
    (D : ∀ x, Loc (α := α) φ ϑ ϑ' x) :
    ∃ u : S₀ → ℝ, ∀ x, ∃ a, ∀ y ∈ (D x).N, u y = (D x).f y + a := by
  classical
  have hdense : ∀ O : Set S₀, IsOpen O → O.Nonempty → ∃ y ∈ O, y ∉ range p₀ := by
    rintro O hO ⟨x, hx⟩
    have h1 : Tendsto (ch α x).symm (𝓝 (ch α x x)) (𝓝 x) := by
      have := ((ch α x).continuousAt_symm ((ch α x).map_source (mem_ch α x))).tendsto
      rwa [(ch α x).left_inv (mem_ch α x)] at this
    by_contra hcon
    push Not at hcon
    have h2 : ∀ᶠ w in 𝓝 (ch α x x), w ∈ (ch α x) '' (range p₀) := by
      filter_upwards [h1.eventually (hO.mem_nhds hx),
        (ch α x).open_target.mem_nhds ((ch α x).map_source (mem_ch α x))] with w hw hwt
      exact ⟨_, hcon _ hw, (ch α x).right_inv hwt⟩
    have h3 : (ch α x) '' (range p₀) ∈ 𝓝 (ch α x x) := h2
    exact (infinite_of_mem_nhds _ h3) ((finite_range p₀).image _)
  let R : Set S₀ := {x | x ∉ range p₀ ∧ ∃ a, Leg φ ϑ ϑ' i x a}
  have hloc : ∀ x, ∀ y₁ ∈ (D x).N, ∀ y₂ ∈ (D x).N, y₁ ∈ R → y₂ ∉ range p₀ → y₂ ∈ R :=
    fun x y₁ h1 y₂ h2 h3 h4 => ⟨h4, _, h3.2.choose_spec.extend hφ hϑ hϑ' (D x) h1 h2 h3.1 h4⟩
  let T : Set S₀ := {x | ∃ y ∈ (D x).N, y ∈ R}
  have hT : ∀ x x', x' ∈ (D x).N → (x ∈ T ↔ x' ∈ T) := by
    intro x x' hx'
    obtain ⟨z, hz, hzP⟩ := hdense ((D x).N ∩ (D x').N) ((D x).isOpen_N.inter (D x').isOpen_N)
      ⟨x', hx', (D x').mem_N⟩
    constructor
    · rintro ⟨y, hy, hyR⟩
      exact ⟨z, hz.2, hloc x y hy z hz.1 hyR hzP⟩
    · rintro ⟨y, hy, hyR⟩
      exact ⟨z, hz.1, hloc x' y hy z hz.2 hyR hzP⟩
  have hTclopen : IsClopen T := by
    refine ⟨isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 fun x hx => ?_),
      isOpen_iff_mem_nhds.2 fun x hx => ?_⟩
    · filter_upwards [(D x).isOpen_N.mem_nhds (D x).mem_N] with x' hx' h
      exact hx ((hT x x' hx').2 h)
    · filter_upwards [(D x).isOpen_N.mem_nhds (D x).mem_N] with x' hx'
      exact (hT x x' hx').1 hx
  obtain ⟨x₀, a₀, hx₀, hl₀⟩ := exists_leg hφ hϑ hϑ' i
  have hTu : T = univ := hTclopen.eq_univ ⟨x₀, x₀, (D x₀).mem_N, hx₀, a₀, hl₀⟩
  have hR : ∀ y ∉ range p₀, y ∈ R := fun y hy => by
    obtain ⟨z, hz, hzR⟩ : y ∈ T := hTu ▸ mem_univ y
    exact hloc y z hz y (D y).mem_N hzR hy
  choose! U hU using fun y (hy : y ∉ range p₀) => (hR y hy).2
  have hdiff : ∀ x, ∀ y₁ ∈ (D x).N, ∀ y₂ ∈ (D x).N, y₁ ∉ range p₀ → y₂ ∉ range p₀ →
      U y₂ - (D x).f y₂ = U y₁ - (D x).f y₁ := fun x y₁ h1 y₂ h2 h3 h4 => by
    have := Leg.unique hφ hper (hU y₂ h4) ((hU y₁ h3).extend hφ hϑ hϑ' (D x) h1 h2 h3 h4) hϑ hϑ'
    linarith
  choose b hbN hbP using fun x => hdense (D x).N (D x).isOpen_N ⟨x, (D x).mem_N⟩
  let A : S₀ → ℝ := fun x => U (b x) - (D x).f (b x)
  refine ⟨fun y => if y ∈ range p₀ then (D y).f y + A y else U y, fun x => ⟨A x, fun y hy => ?_⟩⟩
  by_cases hyP : y ∈ range p₀
  · have : y = x := (D x).hmark y hy.1 hy.2 hyP
    subst this
    simp only [hyP, ↓reduceIte]
  · simp only [hyP, ↓reduceIte, A]
    have := hdiff x _ (hbN x) y hy (hbP x) hyP
    linarith

end Pair

end Surface

end Sat17
end RationalBilliards
