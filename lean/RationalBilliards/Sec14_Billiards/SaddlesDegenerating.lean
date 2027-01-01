/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec14_Billiards.SaddlesConverging

/-!
# Saddle connections that converge to a chain of saddle connections

For the step "Continuity" of the count of saddle connections; the analogue of the collapsing
cylinders in Proposition 14.1 (tex 5354–5373).  If saddle connections `γ n` of `a n → a₀` converge
to a path that meets a marked point `p` in the interior, then two fixed arcs between marked points
have periods for `a n` whose determinant is not zero and tends to zero
(`ArcLimit.degenerate`).

The two arcs are the parts of `γ n` before and after the time `τ₁` at which the limit is in `p`,
moved near `p` in a chart so that they end in `p` (`moved`).
-/

open Set Filter Topology Metric Dynamics
open scoped Manifold MatrixGroups ENNReal

namespace RationalBilliards
namespace Sat18Cnt
namespace SaddleLimits

open Moduli Sat11Top Sat12Com Sat13 Sec13 TauCeti.RiemannSurface

set_option linter.unusedSectionVars false

/-- (D) the time change -/
local notation "θ" => Real.smoothTransition

variable {S₀ : Type} [TopologicalSpace S₀] [T2Space S₀] [CompactSpace S₀] [ConnectedSpace S₀]
  [bc : ChartedSpace ℂ S₀] [IsManifold 𝓘(ℝ, ℂ) ((⊤ : ℕ∞) : WithTop ℕ∞) S₀] {m : ℕ}
  {p₀ : Fin m → S₀} {κ : Fin m → ℕ}
  {a : ℕ → TranslationStructure S₀ p₀ κ} {a₀ : TranslationStructure S₀ p₀ κ}

/-- the period of a piece of a path, when the path has the developed coordinate `F` -/
lemma period_piece {α : TranslationStructure S₀ p₀ κ} {q : ℝ → S₀}
    (hq : ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) 1 q) {F : ℝ → ℂ}
    (hF : ∀ τ, HasDerivAt F (pathVelocity α q τ) τ) (b s : ℝ) :
    ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) 1 (fun t => q (b + s * t)) ∧
      α.pathPeriod (fun t => q (b + s * t)) = F (b + s) - F b := by
  have hσ : ContDiff ℝ 1 fun t : ℝ => b + s * t := by fun_prop
  have h1 : ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) 1 (fun t => q (b + s * t)) :=
    hq.comp (I' := 𝓘(ℝ)) hσ.contMDiff
  refine ⟨h1, ?_⟩
  have hd : ∀ t : ℝ, HasDerivAt (fun t : ℝ => b + s * t) s t := fun t => by
    simpa using ((hasDerivAt_id t).const_mul s).const_add b
  have h2 : ∀ t, HasDerivAt (fun t : ℝ => F (b + s * t))
      (pathVelocity α (fun t => q (b + s * t)) t) t := fun t => by
    have h3 : pathVelocity α (q ∘ fun t : ℝ => b + s * t) t = _ :=
      velocity_comp α (hq.mdifferentiable one_ne_zero _) (hd t)
    have h4 := (hF (b + s * t)).scomp t (hd t)
    change HasDerivAt _ (pathVelocity α (q ∘ fun t : ℝ => b + s * t) t) t
    rw [h3]; exact h4
  have h5 := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1) (fun t _ => h2 t)
    ((continuous_pathVelocity α h1).intervalIntegrable _ _)
  rw [mul_one, mul_zero, add_zero] at h5
  exact h5

section Moved

variable {x : S₀} {c : OpenPartialHomeomorph S₀ ℂ} {R r τ₁ : ℝ}

open Classical in
/-- (D) the path `q`, moved near the time `τ₁` in the chart `c` so that it is in `x` at `τ₁` -/
noncomputable def moved (c : OpenPartialHomeomorph S₀ ℂ) (x : S₀) (r τ₁ : ℝ) (χ : ℝ → ℝ)
    (q : ℝ → S₀) (τ : ℝ) : S₀ :=
  if τ ∈ ball τ₁ r then c.symm (c x + ((1 - χ τ : ℝ) : ℂ) * (c (q τ) - c x)) else q τ

variable {χ : ℝ → ℝ} {q : ℝ → S₀}

lemma moved_of_mem {τ : ℝ} (h : τ ∈ ball τ₁ r) :
    moved c x r τ₁ χ q τ = c.symm (c x + ((1 - χ τ : ℝ) : ℂ) * (c (q τ) - c x)) := by
  simp only [moved, h, ↓reduceIte]

lemma moved_of_far (hχ0 : ∀ τ, r / 2 ≤ dist τ τ₁ → χ τ = 0)
    (hq : ∀ τ ∈ ball τ₁ r, q τ ∈ c.source) {τ : ℝ} (h : r / 2 ≤ dist τ τ₁) :
    moved c x r τ₁ χ q τ = q τ := by
  by_cases hτ : τ ∈ ball τ₁ r
  · rw [moved_of_mem hτ, hχ0 τ h, sub_zero, Complex.ofReal_one, one_mul, add_sub_cancel,
      c.left_inv (hq τ hτ)]
  · simp only [moved, hτ, ↓reduceIte]

lemma moved_center (hr : 0 < r) (hx : x ∈ c.source) (hχ1 : χ τ₁ = 1) :
    moved c x r τ₁ χ q τ₁ = x := by
  rw [moved_of_mem (mem_ball_self hr), hχ1, sub_self, Complex.ofReal_zero, zero_mul, add_zero,
    c.left_inv hx]

lemma combo_mem (hχ : ∀ τ, χ τ ∈ Icc (0 : ℝ) 1) {y : S₀} (hy : c y ∈ ball (c x) R) (τ : ℝ) :
    c x + ((1 - χ τ : ℝ) : ℂ) * (c y - c x) ∈ ball (c x) R := by
  rw [mem_ball, dist_eq_norm] at hy ⊢
  rw [add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (by linarith [(hχ τ).2])]
  exact (mul_le_of_le_one_left (norm_nonneg _) (by linarith [(hχ τ).1])).trans_lt hy

/-- the moved path is `C¹` -/
lemma contMDiff_moved (hc : c ∈ atlas ℂ S₀) (hR : ball (c x) R ⊆ c.target)
    (hr : 0 < r) (hχs : ContDiff ℝ 1 χ) (hχ : ∀ τ, χ τ ∈ Icc (0 : ℝ) 1)
    (hχ0 : ∀ τ, r / 2 ≤ dist τ τ₁ → χ τ = 0)
    (hq : ∀ τ ∈ ball τ₁ r, q τ ∈ c.source ∧ c (q τ) ∈ ball (c x) R)
    (hqs : ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) 1 q) : ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) 1 (moved c x r τ₁ χ q) := by
  intro τ
  by_cases hτ : τ ∈ ball τ₁ r
  · have h1 : ContDiffAt ℝ 1 (fun s => c (q s)) τ :=
      contMDiffAt_iff_contDiffAt.1 ((contMDiffAt_c hc (hq τ hτ).1).comp τ (hqs τ))
    have h2 : ContDiffAt ℝ 1 (fun s => c x + ((1 - χ s : ℝ) : ℂ) * (c (q s) - c x)) τ :=
      contDiffAt_const.add ((Complex.ofRealCLM.contDiff.contDiffAt.comp τ
        (contDiff_const.sub hχs).contDiffAt).mul (h1.sub contDiffAt_const))
    refine (ContMDiffAt.comp (I' := 𝓘(ℝ, ℂ)) (g := c.symm) τ
      (contMDiffAt_cs hc (hR (combo_mem hχ (hq τ hτ).2 τ))) h2.contMDiffAt).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_ball.mem_nhds hτ] with s hs using moved_of_mem hs
  · refine (hqs τ).congr_of_eventuallyEq ?_
    have h1 : r / 2 < dist τ τ₁ := by
      rw [mem_ball, not_lt] at hτ; linarith
    filter_upwards [(continuous_id.dist continuous_const).continuousAt.eventually_const_lt h1]
      with s hs using moved_of_far hχ0 (fun τ hτ => (hq τ hτ).1) (le_of_lt hs)

/-- moved paths converge if the paths do -/
lemma cconv_moved {l : Filter ℕ} (hR : ball (c x) R ⊆ c.target) (hr : 0 < r)
    (hχs : Continuous χ) (hχ : ∀ τ, χ τ ∈ Icc (0 : ℝ) 1)
    (hχ0 : ∀ τ, r / 2 ≤ dist τ τ₁ → χ τ = 0) {q : ℕ → ℝ → S₀} {q₀ : ℝ → S₀} (h : CConv l q q₀)
    (hq : ∀ᶠ n in l, ∀ τ ∈ ball τ₁ r, q n τ ∈ c.source ∧ c (q n τ) ∈ ball (c x) R)
    (hq₀ : ∀ τ ∈ ball τ₁ r, q₀ τ ∈ c.source ∧ c (q₀ τ) ∈ ball (c x) R) :
    CConv l (fun n => moved c x r τ₁ χ (q n)) (moved c x r τ₁ χ q₀) := by
  intro τ
  have hsnd : Tendsto (fun z : ℕ × ℝ => z.2) (l ×ˢ 𝓝 τ) (𝓝 τ) := tendsto_snd
  by_cases hτ : τ ∈ ball τ₁ r
  · rw [moved_of_mem hτ]
    have h1 : Tendsto (fun z : ℕ × ℝ => c (q z.1 z.2)) (l ×ˢ 𝓝 τ) (𝓝 (c (q₀ τ))) :=
      (c.continuousAt (hq₀ τ hτ).1).tendsto.comp (h τ)
    have h2 : Tendsto (fun z : ℕ × ℝ => ((1 - χ z.2 : ℝ) : ℂ)) (l ×ˢ 𝓝 τ)
        (𝓝 ((1 - χ τ : ℝ) : ℂ)) := by
      have : Continuous fun s : ℝ => ((1 - χ s : ℝ) : ℂ) := by fun_prop
      exact (this.tendsto τ).comp hsnd
    have h3 := (c.continuousAt_symm (hR (combo_mem hχ (hq₀ τ hτ).2 τ))).tendsto.comp
      ((h2.mul (h1.sub_const (c x))).const_add (c x))
    refine h3.congr' ?_
    filter_upwards [hsnd (isOpen_ball.mem_nhds hτ)] with z hz using (moved_of_mem hz).symm
  · have h1 : r / 2 < dist τ τ₁ := by
      rw [mem_ball, not_lt] at hτ; linarith
    rw [moved_of_far hχ0 (fun τ hτ => (hq₀ τ hτ).1) h1.le]
    refine (h τ).congr' ?_
    have h2 : ∀ᶠ s in 𝓝 τ, r / 2 < dist s τ₁ :=
      (continuous_id.dist continuous_const).continuousAt.eventually_const_lt h1
    filter_upwards [hq.prod_inl (𝓝 τ), h2.prod_inr l] with z h3 h4
    exact (moved_of_far hχ0 (fun τ hτ => (h3 τ hτ).1) h4.le).symm

end Moved

/-- a smooth bump at `τ₁` -/
lemma exists_bump (τ₁ : ℝ) {r : ℝ} (hr : 0 < r) : ∃ χ : ℝ → ℝ, ContDiff ℝ 1 χ ∧
    (∀ τ, χ τ ∈ Icc (0 : ℝ) 1) ∧ χ τ₁ = 1 ∧ ∀ τ, r / 2 ≤ dist τ τ₁ → χ τ = 0 := by
  let f : ContDiffBump τ₁ := ⟨r / 4, r / 2, by linarith, by linarith⟩
  exact ⟨f, f.contDiff, fun τ => ⟨f.nonneg, f.le_one⟩,
    f.one_of_mem_closedBall (mem_closedBall_self (by show (0 : ℝ) ≤ r / 4; linarith)),
    fun τ h => f.zero_of_le_dist h⟩

lemma cross_combo (t : ℝ) (v u : ℂ) :
    cross (((1 - t : ℝ) : ℂ) * v + u) ((t : ℂ) * v - u) = -cross v u := by
  simp only [cross, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
    Complex.re_ofReal_mul, Complex.im_ofReal_mul]
  ring

/-- parallel vectors -/
lemma exists_real_of_cross {v u : ℂ} (hv : v ≠ 0) (h : cross v u = 0) :
    ∃ s : ℝ, u = (s : ℂ) * v := by
  refine ⟨(u / v).re, ?_⟩
  have h1 : (u / v).im = 0 := by
    rw [Complex.div_im]
    simp only [cross] at h
    have : Complex.normSq v ≠ 0 := (Complex.normSq_pos.2 hv).ne'
    field_simp
    linear_combination h
  have h2 : (((u / v).re : ℝ) : ℂ) = u / v := Complex.ext (by simp) (by simp [h1])
  rw [h2, div_mul_cancel₀ _ hv]

/-- **the determinant of degenerating saddle connections**: it is not zero at the approximating
surfaces, for two fixed arcs between marked points, and it tends to zero -/
theorem ArcLimit.degenerate {l : Ultrafilter ℕ} (hl : (l : Filter ℕ) ≤ atTop) (h : Conv a a₀)
    {η : ℝ} (hη : 0 < η) (hth : ∀ᶠ n in atTop, Thick (a n) η) {γ : ℕ → ℝ → S₀} {v : ℕ → ℂ}
    {γ₀ : ℝ → S₀} {v₀ : ℂ} (H : ArcLimit a l γ v γ₀ v₀) {𝒟 : Set (ℝ → S₀)}
    (h𝒟 : Represents (p₀ := p₀) κ 𝒟) {τ₁ : ℝ} (hτ₁ : τ₁ ∈ Ioo (0 : ℝ) 1)
    (hm : γ₀ τ₁ ∈ range p₀) :
    ∃ δ ∈ 𝒟, ∃ δ' ∈ 𝒟, (∀ᶠ n in l, cross ((a n).pathPeriod δ') ((a n).pathPeriod δ) ≠ 0) ∧
      Tendsto (fun n => cross ((a n).pathPeriod δ') ((a n).pathPeriod δ)) l (𝓝 0) := by
  obtain ⟨i, hi⟩ := hm
  obtain ⟨O, P₀, P, HP⟩ := exists_nearPrims h (p₀ i)
  obtain ⟨O', hO'o, hiO', hO'O, hlift⟩ := exists_near_lift HP hη
  set x := p₀ i with hx
  set c := chartAt ℂ x with hcd
  have hc : c ∈ atlas ℂ S₀ := chart_mem_atlas ℂ x
  have hxs : x ∈ c.source := mem_chart_source ℂ x
  have hsy : Tendsto c.symm (𝓝 (c x)) (𝓝 x) := by
    have := (c.continuousAt_symm (c.map_source hxs)).tendsto
    rwa [c.left_inv hxs] at this
  obtain ⟨R, hR, hb⟩ := Metric.eventually_nhds_iff_ball.1
    ((c.open_target.eventually_mem (c.map_source hxs)).and (hsy.eventually (hO'o.mem_nhds hiO')))
  have hRt : ball (c x) R ⊆ c.target := fun z hz => (hb z hz).1
  -- the window
  obtain ⟨r₀, hr₀, h1, h2⟩ := H.exists_window (c.isOpen_inter_preimage (isOpen_ball (x := c x)
    (ε := R))) (τ₀ := τ₁) (by rw [← hi]; exact ⟨hxs, mem_ball_self (x := c x) hR⟩)
  set r := min r₀ (min τ₁ (1 - τ₁)) with hrd
  have hr : 0 < r := lt_min hr₀ (lt_min hτ₁.1 (by linarith [hτ₁.2]))
  have hrr : ball τ₁ r ⊆ ball τ₁ r₀ := ball_subset_ball (min_le_left _ _)
  have hr1 : r ≤ τ₁ := (min_le_right _ _).trans (min_le_left _ _)
  have hr2 : r ≤ 1 - τ₁ := (min_le_right _ _).trans (min_le_right _ _)
  have hr01 : ball τ₁ r ⊆ Ioo 0 1 := fun τ hτ => by
    rw [mem_ball, Real.dist_eq, abs_lt] at hτ
    exact ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
  have hVO' : ∀ y, y ∈ c.source ∧ c y ∈ ball (c x) R → y ∈ O' := fun y hy => by
    have := (hb _ hy.2).2
    rwa [c.left_inv hy.1] at this
  obtain ⟨χ, hχs, hχ, hχ1, hχ0⟩ := exists_bump τ₁ hr
  let q : ℕ → ℝ → S₀ := fun n τ => γ n (θ τ)
  let M : (ℝ → S₀) → ℝ → S₀ := moved c x r τ₁ χ
  have hqV : ∀ᶠ n in (l : Filter ℕ), ∀ τ ∈ ball τ₁ r, q n τ ∈ c.source ∧
      c (q n τ) ∈ ball (c x) R := h2.mono fun n hn τ hτ => hn τ (hrr hτ)
  have hq₀V : ∀ τ ∈ ball τ₁ r, γ₀ τ ∈ c.source ∧ c (γ₀ τ) ∈ ball (c x) R := fun τ hτ =>
    h1 τ (hrr hτ)
  have hMlim : CConv (l : Filter ℕ) (fun n => M (q n)) (M γ₀) :=
    cconv_moved hRt hr hχs.continuous hχ hχ0 H.lim hqV hq₀V
  -- the displacement
  let u : ℕ → ℂ := fun n => P n (q n τ₁)
  have hu : Tendsto u l (𝓝 0) := by
    have h3 := HP.tendsto hl (y₀ := γ₀ τ₁) (by rw [← hi]; exact HP.mem) (H.lim.pointwise τ₁)
    rwa [← hi, HP.zero₀] at h3
  set t := θ τ₁ with htd
  -- the arcs
  have hfar0 : r / 2 ≤ dist 0 τ₁ := by
    rw [Real.dist_eq, zero_sub, abs_neg, abs_of_pos hτ₁.1]; linarith
  have hfar1 : r / 2 ≤ dist 1 τ₁ := by
    rw [Real.dist_eq, abs_of_pos (by linarith [hτ₁.2])]; linarith
  have harc : ∀ᶠ n in (l : Filter ℕ), (IsArc p₀ (fun s => M (q n) (0 + τ₁ * s)) ∧
      (a n).pathPeriod (fun s => M (q n) (0 + τ₁ * s)) = (t : ℂ) * v n - u n) ∧
      IsArc p₀ (fun s => M (q n) (τ₁ + (1 - τ₁) * s)) ∧
      (a n).pathPeriod (fun s => M (q n) (τ₁ + (1 - τ₁) * s)) =
        ((1 - t : ℝ) : ℂ) * v n + u n := by
    filter_upwards [H.saddle, hqV] with n hn hV
    obtain ⟨g1, g2⟩ := isArc_of_saddle hn
    have hs : ∀ τ ∈ ball τ₁ r, q n τ ∈ c.source := fun τ hτ => (hV τ hτ).1
    have hMs : ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) 1 (M (q n)) :=
      contMDiff_moved hc hRt hr hχs hχ hχ0 hV g1.smooth
    have hMO : ∀ τ ∈ ball τ₁ r, M (q n) τ ∈ O := fun τ hτ => by
      have h3 := combo_mem hχ (hV τ hτ).2 τ
      show moved c x r τ₁ χ (q n) τ ∈ O
      rw [moved_of_mem hτ]
      exact hO'O (hb _ h3).2
    have hqO : ∀ τ ∈ ball τ₁ r, q n τ ∈ O := fun τ hτ => hO'O (hVO' _ (hV τ hτ))
    classical
    -- the developed coordinate
    let F : ℝ → ℂ := fun τ => (θ τ : ℂ) * v n +
      if τ ∈ ball τ₁ r then P n (M (q n) τ) - P n (q n τ) else 0
    have hθv : ∀ τ, HasDerivAt (fun τ => (θ τ : ℂ) * v n) (deriv θ τ • v n) τ := fun τ => by
      have h3 := (theta_hasDerivAt τ).ofReal_comp.mul_const (v n)
      rwa [← Complex.real_smul] at h3
    have hF : ∀ τ, HasDerivAt F (pathVelocity (a n) (M (q n)) τ) τ := by
      intro τ
      by_cases hτ : τ ∈ ball τ₁ r
      · have h3 := hasDerivAt_prim (HP.prim n _ (hMO τ hτ)) (hMs.mdifferentiable one_ne_zero τ)
        have h4 := hasDerivAt_prim (γ := q n) (HP.prim n _ (hqO τ hτ))
          (g1.smooth.mdifferentiable one_ne_zero τ)
        have h5 := (hθv τ).add (h3.sub h4)
        rw [show pathVelocity (a n) (q n) τ = deriv θ τ • v n from g2 τ, add_sub_cancel] at h5
        refine h5.congr_of_eventuallyEq ?_
        filter_upwards [isOpen_ball.mem_nhds hτ] with s hs
        simp only [F, hs, ↓reduceIte, Pi.add_apply, Pi.sub_apply]
      · have h3 : r / 2 < dist τ τ₁ := by
          rw [mem_ball, not_lt] at hτ; linarith
        have h4 : ∀ᶠ s in 𝓝 τ, r / 2 < dist s τ₁ :=
          (continuous_id.dist continuous_const).continuousAt.eventually_const_lt h3
        have h5 : M (q n) =ᶠ[𝓝 τ] q n := h4.mono fun s hsr => moved_of_far hχ0 hs hsr.le
        rw [pathVelocity_congr (a n) h5, show pathVelocity (a n) (q n) τ = _ from g2 τ]
        refine (hθv τ).congr_of_eventuallyEq ?_
        filter_upwards [h5] with s hs
        simp only [F, hs, sub_self, ite_self, add_zero]
    have h0b : (0 : ℝ) ∉ ball τ₁ r := fun h => lt_irrefl _ (hr01 h).1
    have h1b : (1 : ℝ) ∉ ball τ₁ r := fun h => lt_irrefl _ (hr01 h).2
    have hM1 : M (q n) τ₁ = x := moved_center hr hxs hχ1
    have F0 : F 0 = 0 := by simp only [F, h0b, ↓reduceIte, Real.smoothTransition.zero]; simp
    have F1 : F 1 = v n := by simp only [F, h1b, ↓reduceIte, Real.smoothTransition.one]; simp
    have Ft : F τ₁ = (t : ℂ) * v n - u n := by
      simp only [F, mem_ball_self hr, ↓reduceIte, hM1, HP.zero]; ring
    have hM0 : M (q n) 0 ∈ range p₀ := by
      rw [show M (q n) 0 = q n 0 from moved_of_far hχ0 hs hfar0]; exact g1.left
    have hM01 : M (q n) 1 ∈ range p₀ := by
      rw [show M (q n) 1 = q n 1 from moved_of_far hχ0 hs hfar1]; exact g1.right
    obtain ⟨k1, k2⟩ := period_piece hMs hF 0 τ₁
    obtain ⟨k3, k4⟩ := period_piece hMs hF τ₁ (1 - τ₁)
    refine ⟨⟨⟨k1, by simpa using hM0, ?_⟩, ?_⟩, ⟨k3, ?_, by simpa using hM01⟩, ?_⟩
    · simp only [mul_one, zero_add]; rw [hM1]; exact ⟨i, rfl⟩
    · rw [k2, zero_add, F0, Ft, sub_zero]
    · simp only [mul_zero, add_zero]; rw [hM1]; exact ⟨i, rfl⟩
    · rw [k4, add_sub_cancel, F1, Ft]; push_cast; ring
  have hcc : ∀ b s : ℝ, CConv (l : Filter ℕ) (fun n t => M (q n) (b + s * t))
      (fun t => M γ₀ (b + s * t)) := fun b s => by
    refine hMlim.comp (G := fun _ t => b + s * t) (g := fun t => b + s * t) fun t₀ => ?_
    have : Continuous fun t : ℝ => b + s * t := by fun_prop
    exact (this.tendsto t₀).comp tendsto_snd
  obtain ⟨δ, hδ, e1⟩ := h𝒟 l a _ _ (harc.mono fun n hn => hn.1.1) (hcc 0 τ₁)
  obtain ⟨δ', hδ', e2⟩ := h𝒟 l a _ _ (harc.mono fun n hn => hn.2.1) (hcc τ₁ (1 - τ₁))
  have e3 : ∀ᶠ n in (l : Filter ℕ), cross ((a n).pathPeriod δ') ((a n).pathPeriod δ) =
      -cross (v n) (u n) := by
    filter_upwards [e1, e2, harc] with n n1 n2 n3
    rw [← n1, ← n2, n3.1.2, n3.2.2, cross_combo]
  refine ⟨δ, hδ, δ', hδ', ?_, ?_⟩
  · -- the determinant is not zero
    have hv₀ := norm_pos_iff.2 H.ne
    have hm1 : τ₁ - r / 2 ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith [hτ₁.2]⟩
    have hm2 : τ₁ + r / 2 ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hτ₁.1], by linarith⟩
    have hm0 : τ₁ ∈ Icc (0 : ℝ) 1 := ⟨hτ₁.1.le, hτ₁.2.le⟩
    have s1 : θ (τ₁ - r / 2) < t := theta_strictMonoOn hm1 hm0 (by linarith)
    have s2 : t < θ (τ₁ + r / 2) := theta_strictMonoOn hm0 hm2 (by linarith)
    set ρ := min (θ (τ₁ + r / 2) - t) (t - θ (τ₁ - r / 2)) with hρd
    have hρ : 0 < ρ := lt_min (by linarith) (by linarith)
    have n1 : ∀ᶠ n in (l : Filter ℕ), ‖v₀‖ / 2 < ‖v n‖ :=
      H.vec.norm.eventually_const_lt (by linarith)
    have n2 : ∀ᶠ n in (l : Filter ℕ), ‖u n‖ < ρ * (‖v₀‖ / 2) := by
      refine hu.norm.eventually_lt_const ?_
      rw [norm_zero]; positivity
    filter_upwards [e3, n1, n2, H.saddle, hqV, hl hlift, hl hth] with n k1 k2 k3 hn hV k4 k5
    rw [k1, neg_ne_zero]
    intro h0
    obtain ⟨s, hs⟩ := exists_real_of_cross hn.ne_zero h0
    have hs1 : |s| < ρ := by
      rw [hs, norm_mul, Complex.norm_real, Real.norm_eq_abs] at k3
      by_contra hcon
      have h3 : ρ * (‖v₀‖ / 2) ≤ |s| * ‖v n‖ :=
        mul_le_mul (not_lt.1 hcon) k2.le (by positivity) (abs_nonneg _)
      linarith
    have hs2 := abs_lt.1 (hs1.trans_le (min_le_left _ _))
    have hs3 := abs_lt.1 (hs1.trans_le (min_le_right _ _))
    -- the time at which the segment is in the marked point
    obtain ⟨τ, hτ, hτs⟩ := intermediate_value_Icc (show τ₁ - r / 2 ≤ τ₁ + r / 2 by linarith)
      (Real.smoothTransition.continuous.continuousOn)
      (show t - s ∈ Icc (θ (τ₁ - r / 2)) (θ (τ₁ + r / 2)) from
        ⟨by linarith [hs3.2], by linarith [hs2.1]⟩)
    have hτb : τ ∈ ball τ₁ r := by
      rw [mem_ball, Real.dist_eq, abs_lt]
      exact ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
    obtain ⟨𝓛, h𝓛⟩ := exists_natural (a n)
    obtain ⟨e, he, hey⟩ := k4 k5 𝓛 h𝓛
    obtain ⟨w, -, hw1, hw2⟩ := hey _ (hVO' _ (hV τ hτb))
    have h3 := prim_along hn (HP.prim n) (convex_ball τ₁ r).ordConnected
      (fun τ hτ => hO'O (hVO' _ (hV τ hτ))) (mem_ball_self hr) hτb
    have h4 : P n (q n τ) = 0 := by
      have h5 : P n (q n τ) - u n = ((θ τ - t : ℝ) : ℂ) * v n := h3
      have h6 : θ τ = t - s := hτs
      rw [h6, hs] at h5
      push_cast at h5
      linear_combination h5
    rw [h4] at hw1
    have hw0 : w = 0 := pow_eq_zero_iff (Nat.succ_ne_zero _) |>.1 hw1
    rw [hw0, he.zero] at hw2
    exact hn.interior _ (theta_mem_Ioo (hr01 hτb)) ⟨i, hw2⟩
  · -- the limit
    have h3 : Tendsto (fun n => -cross (v n) (u n)) l (𝓝 0) := by
      have h4 : Continuous fun z : ℂ × ℂ => -cross z.1 z.2 := by
        unfold cross; fun_prop
      have h5 := (h4.tendsto (v₀, 0)).comp (H.vec.prodMk_nhds hu)
      simpa [cross, Function.comp_def] using h5
    exact h3.congr' (e3.mono fun n hn => hn.symm)

end SaddleLimits
end Sat18Cnt
end RationalBilliards
