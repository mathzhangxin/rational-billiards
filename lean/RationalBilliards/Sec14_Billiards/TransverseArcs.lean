/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec14_Billiards.CylindersPersistDistinct
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# The transverse arcs of a cylinder

Paper, Proposition 14.1, step "Continuity" (tex 5354–5359): "Take the core class `γ` and a
transverse arc `β` between obstacles on the two boundary circles, choosing longitudinal
displacement at most half the circumference in absolute value."

* `BadTop.half`: a straight segment that ends in an obstacle of the boundary line is a `C¹` path
  up to its end after a change of time (the root of order `k + 1` of the natural coordinate is
  smooth in `τ` for the time change `Real.smoothTransition`);
* `exists_arc`: the segment across the strip from an obstacle of the lower boundary line to an
  obstacle of the upper one is a `C¹` arc between marked points with constant direction `v d`;
  its period is `v d` (`arc_period`).
-/

open Set Filter Topology Metric Dynamics
open scoped Manifold MatrixGroups ENNReal

namespace RationalBilliards
namespace Sat18Cnt

open Sat11Top Sat12Com Sat13 Sec13 TauCeti.RiemannSurface

/-! ### The time change -/

/-- (D) the time change -/
local notation "θ" => Real.smoothTransition

/-- (D) the root of order `K` of the time change -/
noncomputable def root (K : ℕ) (x : ℝ) : ℝ := θ x ^ ((K : ℝ)⁻¹)

lemma root_eq {K : ℕ} (hK : 0 < K) (x : ℝ) : root K x =
    expNegInvGlue (K * x) * (expNegInvGlue x + expNegInvGlue (1 - x)) ^ (-(K : ℝ)⁻¹) := by
  have hKR : (0 : ℝ) < K := by exact_mod_cast hK
  have hd := Real.smoothTransition.pos_denom x
  rw [root, Real.smoothTransition, Real.div_rpow (expNegInvGlue.nonneg x) hd.le,
    Real.rpow_neg hd.le, div_eq_mul_inv]
  congr 1
  rcases le_or_gt x 0 with h | h
  · rw [expNegInvGlue.zero_of_nonpos h,
      expNegInvGlue.zero_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hKR.le h),
      Real.zero_rpow (inv_ne_zero hKR.ne')]
  · have h' : ¬ (K : ℝ) * x ≤ 0 := not_le.2 (mul_pos hKR h)
    simp only [expNegInvGlue, not_le.2 h, h', ↓reduceIte]
    rw [← Real.exp_mul]
    congr 1
    field_simp

lemma contDiff_root {K : ℕ} (hK : 0 < K) : ContDiff ℝ 1 (root K) := by
  have : root K = fun x => expNegInvGlue (K * x) *
      (expNegInvGlue x + expNegInvGlue (1 - x)) ^ (-(K : ℝ)⁻¹) := funext (root_eq hK)
  rw [this]
  have h1 : ContDiff ℝ 1 expNegInvGlue := expNegInvGlue.contDiff (n := 1)
  refine (h1.comp (by fun_prop)).mul (ContDiff.rpow_const_of_ne ?_ fun x =>
    (Real.smoothTransition.pos_denom x).ne')
  exact h1.add (h1.comp (by fun_prop))

lemma root_zero {K : ℕ} (hK : 0 < K) {x : ℝ} (hx : x ≤ 0) : root K x = 0 := by
  have hKR : (0 : ℝ) < K := by exact_mod_cast hK
  rw [root, Real.smoothTransition.zero_of_nonpos hx, Real.zero_rpow (inv_ne_zero hKR.ne')]

lemma theta_one_sub (x : ℝ) : 1 - θ x = θ (1 - x) := by
  have hd := Real.smoothTransition.pos_denom x
  rw [Real.smoothTransition, Real.smoothTransition, sub_sub_cancel,
      add_comm (expNegInvGlue (1 - x))]
  field_simp
  ring

section Surface

set_option linter.unusedSectionVars false

variable {S₀ : Type} [TopologicalSpace S₀] [T2Space S₀] [CompactSpace S₀] [ConnectedSpace S₀]
  [bc : ChartedSpace ℂ S₀] [IsManifold 𝓘(ℝ, ℂ) ((⊤ : ℕ∞) : WithTop ℕ∞) S₀] {m : ℕ}
  {p₀ : Fin m → S₀} {κ : Fin m → ℕ} {α : TranslationStructure S₀ p₀ κ}
  {𝓛 : FlatLoc S₀ (range p₀)}

/-- natural coordinates are `C¹` coordinates of the surface -/
lemma cdiff_natural (h𝓛 : IsNatural α 𝓛) (y : S₀) :
    ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 (𝓛.c y).symm (0 : ℂ) := by
  obtain ⟨hcm, hco⟩ := h𝓛.2 y
  have h0 : (0 : ℂ) ∈ (𝓛.c y).target := 𝓛.ball_sub _ (mem_ball_self (𝓛.δ_pos _))
  have h2 := @contMDiffAt_symm_real S₀ _ α.complexCharts α.isRiemannSurface (𝓛.c y) hcm 0 h0
  exact @ContMDiffAt.comp ℝ _ ℂ _ _ ℂ _ 𝓘(ℝ, ℂ) ℂ _ ℂ _ _ ℂ _ 𝓘(ℝ, ℂ) S₀ _
    ℂ _ _ ℂ _ 𝓘(ℝ, ℂ) S₀ _ _ α.complexCharts bc (𝓛.c y).symm 1 id 0
    (α.contMDiff_id_fromComplex ((𝓛.c y).symm 0)) h2

/-- a map with a smooth flat coordinate is `C¹` -/
lemma cdiff_of_sol (h𝓛 : IsNatural α 𝓛) {q : ℝ → S₀} {Φ : ℝ → ℂ} {t : ℝ} (hs : Sol 𝓛 q Φ t)
    (hΦ : ContDiffAt ℝ 1 Φ t) : ContMDiffAt 𝓘(ℝ) 𝓘(ℝ, ℂ) 1 q t := by
  have h1 := cdiff_natural h𝓛 (q t)
  have h2 : ContMDiffAt 𝓘(ℝ) 𝓘(ℝ, ℂ) 1 (fun s => (𝓛.c (q t)).symm (Φ s - Φ t)) t :=
    ContMDiffAt.comp (I' := 𝓘(ℝ, ℂ)) t (g := (𝓛.c (q t)).symm) (f := fun s => Φ s - Φ t)
      (by rw [sub_self]; exact h1) (hΦ.sub contDiffAt_const).contMDiffAt
  refine h2.congr_of_eventuallyEq ?_
  filter_upwards [hs.dev, hs.cont.eventually ((𝓛.c (q t)).open_source.mem_nhds (𝓛.mem _))]
    with s h3 h4
  rw [← h3, (𝓛.c (q t)).left_inv h4]

/-- **the end of a segment in an obstacle is `C¹`** after the change of time -/
lemma BadTop.half (h𝓛 : IsNatural α 𝓛) {v : ℂ} {E : ℂ → S₀} {b t : ℝ} {y : S₀} {A : ℂ} {ρ : ℝ}
    (h : BadTop 𝓛 v E b t y A ρ) {d : ℂ} (hd : 0 < d.im) :
    ∃ g : ℝ → S₀, (∀ x ≤ 0, ContMDiffAt 𝓘(ℝ) 𝓘(ℝ, ℂ) 1 g x ∧ g x = y) ∧
      ∃ ε > 0, ∀ x, 0 < x → x < ε → g x = E (pt t b - θ x * d) := by
  obtain ⟨-, -, hρ, -, h5⟩ := h
  set K := 𝓛.k y + 1 with hK
  have hK0 : 0 < K := Nat.succ_pos _
  set C : ℂ := A * (-d * Complex.I) ^ (((K : ℕ) : ℂ)⁻¹) with hC
  refine ⟨fun x => (𝓛.c y).symm (C * root K x), fun x hx => ⟨?_, ?_⟩, ?_⟩
  · refine ContMDiffAt.comp (I' := 𝓘(ℝ, ℂ)) x (g := (𝓛.c y).symm) (f := fun x => C * root K x) ?_ ?_
    · simp only [root_zero hK0 hx, Complex.ofReal_zero, mul_zero]
      exact cdiff_natural h𝓛 y
    · have h1 : ContDiff ℝ 1 fun x : ℝ => C * ((root K x : ℝ) : ℂ) :=
        contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (contDiff_root hK0))
      exact h1.contDiffAt.contMDiffAt
  · simp only [root_zero hK0 hx, Complex.ofReal_zero, mul_zero]
    exact 𝓛.symm_zero y
  · have hdn : 0 < ‖d‖ := norm_pos_iff.2 fun h => by rw [h] at hd; simp at hd
    have h1 : ∀ᶠ x in 𝓝 (0 : ℝ), θ x < ρ / ‖d‖ :=
      Real.smoothTransition.continuous.continuousAt.eventually_lt_const (by
        rw [Real.smoothTransition.zero]; positivity)
    obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff_ball.1 h1
    refine ⟨ε, hε, fun x hx hxε => ?_⟩
    have h2 := hb x (by rw [mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_pos hx]; exact hxε)
    have h3 := Real.smoothTransition.pos_of_pos hx
    rw [lt_div_iff₀ hdn] at h2
    have h4 := h5 (-(θ x * d)) (by rw [Complex.neg_im, Complex.im_ofReal_mul]; nlinarith)
      (by rwa [norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos h3])
    rw [← sub_eq_add_neg] at h4
    rw [h4]
    show (𝓛.c y).symm (C * root K x) = _
    congr 1
    have h6 : -d * Complex.I ≠ 0 := mul_ne_zero (neg_ne_zero.2 (norm_pos_iff.1 hdn))
        Complex.I_ne_zero
    rw [show -(↑(θ x) * d) * Complex.I = (θ x : ℂ) * (-d * Complex.I) by ring,
      cpow_real_mul h3 h6, hC, show root K x = θ x ^ ((K : ℝ)⁻¹) from rfl,
      Complex.ofReal_cpow h3.le]
    push_cast
    ring

/-- the integer translates of an obstacle of the boundary line -/
lemma BadTop.add_int {v : ℂ} {E : ℂ → S₀} {a b t : ℝ} (hE : Str 𝓛 v E a b) (hab : a < b) {y : S₀}
    {A : ℂ} {ρ : ℝ} (h : BadTop 𝓛 v E b t y A ρ) (k : ℤ) :
    BadTop 𝓛 v E b (t + k) y A (min ρ (b - a)) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  refine ⟨h1, h2, lt_min h3 (by linarith), (mul_le_mul_of_nonneg_right (min_le_left _ _)
    (norm_nonneg _)).trans h4, fun w hw hwρ => ?_⟩
  rw [← h5 w hw (hwρ.trans_le (min_le_left _ _))]
  have e : pt (t + k) b + w = pt t b + w + k := by
    apply Complex.ext
    · simp [pt]; ring
    · simp [pt]
  have h6 := (Complex.abs_im_le_norm w).trans_lt (hwρ.trans_le (min_le_right _ _))
  rw [abs_lt] at h6
  rw [e]
  exact hE.per_int k _ (by rw [pt_add_im]; linarith) (by rw [pt_add_im]; linarith)

/-- **the transverse arc** (tex 5355–5359) -/
theorem exists_arc (h𝓛 : IsNatural α 𝓛) {v : ℂ} {E : ℂ → S₀} {a b t t' : ℝ} {y y' : S₀}
    {A A' : ℂ} {ρ ρ' : ℝ} (hE : Str 𝓛 v E a b) (hab : a < b) (h : BadTop 𝓛 v E b t y A ρ)
    (h' : BadTop 𝓛 (-v) (fun z => E (-z)) (-a) t' y' A' ρ') :
    ∃ γ : ℝ → S₀, ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) 1 γ ∧ γ 0 ∈ range p₀ ∧ γ 1 ∈ range p₀ ∧
      ∀ τ, pathVelocity α γ τ = deriv θ τ • (v * ⟨t + t', b - a⟩) := by
  set d : ℂ := ⟨t + t', b - a⟩ with hd
  have hdi : 0 < d.im := by show 0 < b - a; linarith
  set z₀ : ℂ := -(pt t' (-a)) with hz₀
  have hz₁ : pt t b = z₀ + d := by
    apply Complex.ext
    · simp [pt, hz₀, hd]
    · simp [pt, hz₀, hd]
  have hz₀i : z₀.im = a := by simp [hz₀, pt]
  obtain ⟨g, hg, ε, hε, hgE⟩ := h.half h𝓛 hdi
  obtain ⟨g', hg', ε', hε', hgE'⟩ := h'.half h𝓛 hdi
  set γ : ℝ → S₀ := fun τ => if τ ≤ 0 then y' else if 1 ≤ τ then y else E (z₀ + θ τ * d) with hγ
  have hγ0 : ∀ τ ≤ 0, γ τ = y' := fun τ h => by simp only [hγ, h, ↓reduceIte]
  have hγ1 : ∀ τ, 1 ≤ τ → γ τ = y := fun τ h => by
    simp only [hγ, h, not_le.2 (zero_lt_one.trans_le h), ↓reduceIte]
  have hγm : ∀ τ, 0 < τ → τ < 1 → γ τ = E (z₀ + θ τ * d) := fun τ h h' => by
    simp only [hγ, not_le.2 h, not_le.2 h', ↓reduceIte]
  -- the straight path inside the strip
  have hq : ∀ s ∈ Ioo (0 : ℝ) 1, Sol 𝓛 (fun s : ℝ => E (z₀ + s * d)) (fun s => (s : ℂ) * (v * d))
      s := by
    intro s hs
    have him : (z₀ + s * d).im = a + s * (b - a) := by
      rw [Complex.add_im, hz₀i, Complex.im_ofReal_mul]
    refine (Sol.comp (g := fun s : ℝ => z₀ + s * d) (t' := s) (hE.sol _ ?_ ?_)
      (by fun_prop)).congr_coord (-(z₀ * v)) (Eventually.of_forall fun r => by
        simp only [Function.comp_apply]; ring)
    · rw [him]; nlinarith [hs.1]
    · rw [him]; nlinarith [hs.2]
  have hloc : ∀ τ ∈ Ioo (0 : ℝ) 1, γ =ᶠ[𝓝 τ] (fun s : ℝ => E (z₀ + s * d)) ∘ θ := fun τ hτ => by
    filter_upwards [Ioo_mem_nhds hτ.1 hτ.2] with s hs using hγm s hs.1 hs.2
  have hθm : ∀ τ ∈ Ioo (0 : ℝ) 1, θ τ ∈ Ioo (0 : ℝ) 1 := fun τ hτ =>
    ⟨Real.smoothTransition.pos_of_pos hτ.1, Real.smoothTransition.lt_one_of_lt_one hτ.2⟩
  have hθc : ContDiff ℝ 1 θ := Real.smoothTransition.contDiff (n := 1)
  have hsm : ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) 1 γ := by
    intro τ
    rcases le_or_gt τ 0 with h0 | h0
    · refine (hg' τ h0).1.congr_of_eventuallyEq ?_
      filter_upwards [Iio_mem_nhds (h0.trans_lt (lt_min hε' one_pos))] with s hs
      rcases le_or_gt s 0 with h1 | h1
      · rw [hγ0 s h1, (hg' s h1).2]
      · rw [hγm s h1 (lt_of_lt_of_le hs (min_le_right _ _)),
          hgE' s h1 (lt_of_lt_of_le hs (min_le_left _ _))]
        congr 1; rw [hz₀]; ring
    rcases le_or_gt 1 τ with h1 | h1
    · have h2 : ContMDiffAt 𝓘(ℝ) 𝓘(ℝ, ℂ) 1 (fun s => g (1 - s)) τ :=
        ContMDiffAt.comp (I' := 𝓘(ℝ)) τ (g := g) (f := fun s : ℝ => 1 - s) (hg _ (by linarith)).1
          (contDiff_const.sub contDiff_id).contDiffAt.contMDiffAt
      refine h2.congr_of_eventuallyEq ?_
      have h3 : 1 - min ε 1 < τ := by linarith [lt_min hε (one_pos (α := ℝ))]
      filter_upwards [Ioi_mem_nhds h3] with s hs
      have hs' : 1 - min ε 1 < s := hs
      rcases le_or_gt 1 s with h4 | h4
      · rw [hγ1 s h4, (hg _ (by linarith)).2]
      · rw [hγm s (by linarith [min_le_right ε 1]) h4,
          hgE _ (by linarith) (by linarith [min_le_left ε 1]), ← theta_one_sub]
        congr 1; rw [hz₁]; push_cast; ring
    · have h2 := cdiff_of_sol h𝓛 (hq _ (hθm τ ⟨h0, h1⟩))
        ((Complex.ofRealCLM.contDiff.mul contDiff_const).contDiffAt)
      exact (ContMDiffAt.comp (I' := 𝓘(ℝ)) τ (g := fun s : ℝ => E (z₀ + s * d)) (f := θ) h2
        hθc.contDiffAt.contMDiffAt).congr_of_eventuallyEq (hloc τ ⟨h0, h1⟩)
  refine ⟨γ, hsm, by rw [hγ0 0 le_rfl]; exact h'.1, by rw [hγ1 1 le_rfl]; exact h.1, ?_⟩
  -- the velocity
  have hθd : ∀ τ, HasDerivAt θ (deriv θ τ) τ := fun τ =>
    (hθc.differentiable one_ne_zero τ).hasDerivAt
  have hconst : ∀ (y : S₀) (τ : ℝ), pathVelocity α (fun _ => y) τ = 0 := fun y τ => by
    have h1 : pathVelocity α ((fun _ : ℝ => y) ∘ fun _ => (0 : ℝ)) τ = _ :=
      velocity_comp α (γ := fun _ : ℝ => y) (σ := fun _ => (0 : ℝ)) (s' := 0)
        mdifferentiableAt_const (hasDerivAt_const _ _)
    rw [zero_smul] at h1
    exact h1
  have hden : ∀ τ ∈ ({0, 1} : Set ℝ)ᶜ, pathVelocity α γ τ = deriv θ τ • (v * d) := by
    intro τ hτ
    simp only [mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or] at hτ
    rcases lt_or_gt_of_ne hτ.1 with h0 | h0
    · have e1 : γ =ᶠ[𝓝 τ] fun _ => y' := by
        filter_upwards [Iio_mem_nhds h0] with s hs using hγ0 s (le_of_lt hs)
      have e2 : θ =ᶠ[𝓝 τ] fun _ => 0 := by
        filter_upwards [Iio_mem_nhds h0] with s hs using
          Real.smoothTransition.zero_of_nonpos (le_of_lt hs)
      rw [pathVelocity_congr α e1, hconst, e2.deriv_eq, deriv_const, zero_smul]
    rcases lt_or_gt_of_ne hτ.2 with h1 | h1
    · obtain ⟨h2, h3⟩ := vel_of_sol h𝓛 (hq _ (hθm τ ⟨h0, h1⟩))
      rw [pathVelocity_congr α (hloc τ ⟨h0, h1⟩), velocity_comp α h2 (hθd τ), h3]
    · have e1 : γ =ᶠ[𝓝 τ] fun _ => y := by
        filter_upwards [Ioi_mem_nhds h1] with s hs using hγ1 s (le_of_lt hs)
      have e2 : θ =ᶠ[𝓝 τ] fun _ => 1 := by
        filter_upwards [Ioi_mem_nhds h1] with s hs using
          Real.smoothTransition.one_of_one_le (le_of_lt hs)
      rw [pathVelocity_congr α e1, hconst, e2.deriv_eq, deriv_const, zero_smul]
  have hcont : Continuous fun τ => pathVelocity α γ τ := continuous_pathVelocity α hsm
  have hcont' : Continuous fun τ => deriv θ τ • (v * d) :=
    (hθc.continuous_deriv le_rfl).smul continuous_const
  have hdense : Dense ({0, 1} : Set ℝ)ᶜ := (Set.toFinite _).countable.dense_compl ℝ
  exact fun τ => congrFun (hcont.ext_on hdense hcont' hden) τ

/-- the period of a path with this velocity -/
lemma arc_period {γ : ℝ → S₀} {w : ℂ} (h : ∀ τ, pathVelocity α γ τ = deriv θ τ • w) :
    α.pathPeriod γ = w := by
  have hθc : ContDiff ℝ 1 θ := Real.smoothTransition.contDiff (n := 1)
  have h1 : ∫ τ in (0 : ℝ)..1, deriv θ τ • w = w := by
    rw [intervalIntegral.integral_smul_const, intervalIntegral.integral_deriv_eq_sub
      (fun τ _ => hθc.differentiable one_ne_zero τ)
      ((hθc.continuous_deriv le_rfl).intervalIntegrable _ _), Real.smoothTransition.one,
      Real.smoothTransition.zero, sub_zero, one_smul]
  have h2 : α.pathPeriod γ = ∫ τ in (0 : ℝ)..1, pathVelocity α γ τ := rfl
  rw [h2]
  simp_rw [h]
  exact h1

end Surface

end Sat18Cnt
end RationalBilliards
