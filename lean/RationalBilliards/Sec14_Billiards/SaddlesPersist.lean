/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec14_Billiards.SaddlesConverging
import RationalBilliards.Sec14_Billiards.StripLimits
import RationalBilliards.Sec14_Billiards.CylinderVectorCounting

/-!
# Saddle connections persist, distinctly

For the step "Continuity" of the count of saddle connections (the analogue of tex 5375–5391, with
cylinders replaced by saddle connections).  Structures `a n → a₀` on one surface.

* `exists_tube`: a compact piece of a straight segment is the middle line of a flat rectangle;
* `glue_start`: a straight segment that starts on a radius of the cone disk of a marked point `p`
  extends backwards to `p`;
* `persist_one`: for a saddle connection `σ` of `a₀` with holonomy `v` and large `n` there is one of
  `a n` with holonomy close to `v` and middle point close to that of `σ`.  Its holonomy is the sum
  of the displacements, for the form of `a n`, along `σ` from the initial point to a point close to
  it, to a point close to the final point, and to the final point.  With this velocity the straight
  segment of `a n` near `σ` has the displacements `τ v'` and `-τ v'` from the two marked points at
  the times `τ` and `1 - τ`, so it extends to both;
* `saddles_lower`: finitely many saddle connections persist to different ones.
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

section Flat

variable {S : Type*} [TopologicalSpace S] [T2Space S] {Z : Set S} {𝓛 : FlatLoc S Z}

/-- **a compact piece of a straight segment is the middle line of a flat rectangle** -/
theorem exists_tube {v : ℂ} (hv : v ≠ 0) {q : ℝ → S} {W W₁ : ℝ} (hW : W < W₁)
    (hq : ∀ t ∈ Ioo (-W₁) W₁, Sol 𝓛 q (fun t => (t : ℂ) * v) t) :
    ∃ d > 0, ∃ E : ℂ → S, (∀ z : ℂ, |z.re| < W → |z.im| < d → Sol 𝓛 E (fun w => w * v) z) ∧
      ∀ t : ℝ, |t| < W → E t = q t := by
  classical
  have hvn := norm_pos_iff.2 hv
  have hsub : ∀ t ∈ Icc (-W) W, t ∈ Ioo (-W₁) W₁ := fun t ht =>
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  -- the local solutions
  let ε : ℝ → ℝ := fun t => 𝓛.δ (q t) / ‖v‖
  have hε : ∀ t, 0 < ε t := fun t => div_pos (𝓛.δ_pos _) hvn
  let e : ℝ → ℂ → S := fun t z => (𝓛.c (q t)).symm ((z - t) * v)
  have he : ∀ t ∈ Icc (-W) W, ∀ z ∈ ball (t : ℂ) (ε t), Sol 𝓛 (e t) (fun w => w * v) z := by
    intro t ht z hz
    have hz' : (z - t) * v ∈ ball (0 : ℂ) (𝓛.δ (q t)) := by
      rw [mem_ball_zero_iff, norm_mul, ← lt_div_iff₀ hvn]
      rw [mem_ball, dist_eq_norm] at hz
      exact hz
    exact Sol.chart (b := fun z : ℂ => (z - t) * v) (q t) (by fun_prop) hz'
      (Or.inr (hq t (hsub t ht)).notMem) (-(t * v)) (Eventually.of_forall fun s => by
        rw [𝓛.k_zero _ (hq t (hsub t ht)).notMem]; ring)
  have heq : ∀ t ∈ Icc (-W) W, ∀ s ∈ Ioo (-W₁) W₁, (s : ℂ) ∈ ball (t : ℂ) (ε t) → e t s = q s := by
    intro t ht s hs hst
    have hconv : (Ioo (-W₁) W₁ ∩ (fun s : ℝ => (s : ℂ)) ⁻¹' ball (t : ℂ) (ε t)).OrdConnected := by
      refine ordConnected_Ioo.inter ?_
      have : (fun s : ℝ => (s : ℂ)) ⁻¹' ball (t : ℂ) (ε t) = ball t (ε t) := by
        ext s; simp only [mem_preimage, mem_ball, Complex.dist_eq, ← Complex.ofReal_sub,
          Complex.norm_real, Real.dist_eq, Real.norm_eq_abs]
      rw [this]; exact (convex_ball t _).ordConnected
    refine Sol.eqOn (𝓛 := 𝓛) (e₁ := fun s : ℝ => e t s) (e₂ := q) (Φ := fun s : ℝ => (s : ℂ) * v)
      hconv.isPreconnected (fun s hs => ?_) (fun s hs => hq s hs.1) (s₀ := t)
      ⟨hsub t ht, show (t : ℂ) ∈ ball (t : ℂ) (ε t) from mem_ball_self (hε t)⟩
      (by simp [e, 𝓛.symm_zero]) ⟨hs, hst⟩
    exact Sol.comp (g := fun s : ℝ => (s : ℂ)) (t' := s) (he t ht s hs.2) (by fun_prop)
  -- a common radius
  have hK : IsCompact ((fun t : ℝ => (t : ℂ)) '' Icc (-W) W) :=
    isCompact_Icc.image Complex.continuous_ofReal
  obtain ⟨d, hd, hball⟩ := lebesgue_number_lemma_of_metric
    (c := fun t : Icc (-W) W => ball ((t : ℝ) : ℂ) (ε t)) hK (fun _ => isOpen_ball) (by
      rintro _ ⟨t, ht, rfl⟩
      exact mem_iUnion.2 ⟨⟨t, ht⟩, mem_ball_self (hε t)⟩)
  have hball' : ∀ t : ℝ, ∃ i : ℝ, t ∈ Icc (-W) W → i ∈ Icc (-W) W ∧
      ball (t : ℂ) d ⊆ ball (i : ℂ) (ε i) := fun t => by
    by_cases ht : t ∈ Icc (-W) W
    · obtain ⟨i, hi⟩ := hball _ ⟨t, ht, rfl⟩
      exact ⟨i, fun _ => ⟨i.2, hi⟩⟩
    · exact ⟨0, fun h => absurd h ht⟩
  choose i hi using hball'
  have hag : ∀ t ∈ Icc (-W) W, ∀ t' ∈ Icc (-W) W, |t - t'| < d →
      ∀ z ∈ ball (t : ℂ) d ∩ ball (t' : ℂ) d, e (i t) z = e (i t') z := by
    intro t ht t' ht' htt z hz
    obtain ⟨a1, a2⟩ := hi t ht
    obtain ⟨b1, b2⟩ := hi t' ht'
    set s := (t + t') / 2 with hs
    have hsW : s ∈ Icc (-W) W := ⟨by linarith [ht.1, ht'.1], by linarith [ht.2, ht'.2]⟩
    have hs1 : (s : ℂ) ∈ ball (t : ℂ) d := by
      rw [mem_ball, Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
        show s - t = -((t - t') / 2) by rw [hs]; ring, abs_neg, abs_div, abs_two]
      linarith [abs_nonneg (t - t')]
    have hs2 : (s : ℂ) ∈ ball (t' : ℂ) d := by
      rw [mem_ball, Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
        show s - t' = (t - t') / 2 by rw [hs]; ring, abs_div, abs_two]
      linarith [abs_nonneg (t - t')]
    exact Sol.eqOn (𝓛 := 𝓛) ((convex_ball (t : ℂ) d).inter (convex_ball (t' : ℂ) d)).isPreconnected
      (fun z hz => he _ a1 z (a2 hz.1)) (fun z hz => he _ b1 z (b2 hz.2)) ⟨hs1, hs2⟩
      ((heq _ a1 s (hsub s hsW) (a2 hs1)).trans (heq _ b1 s (hsub s hsW) (b2 hs2)).symm) hz
  have hself : ∀ z : ℂ, |z.im| < d → z ∈ ball (z.re : ℂ) d := fun z hz => by
    rw [mem_ball, Complex.dist_eq]
    have : z - z.re = (z.im : ℂ) * Complex.I := by
      apply Complex.ext <;> simp
    rw [this, norm_mul, Complex.norm_I, mul_one, Complex.norm_real]; exact hz
  refine ⟨d, hd, fun z => e (i z.re) z, fun z h1 h2 => ?_, fun t ht => ?_⟩
  · have hzW : z.re ∈ Icc (-W) W := ⟨(abs_lt.1 h1).1.le, (abs_lt.1 h1).2.le⟩
    obtain ⟨a1, a2⟩ := hi _ hzW
    refine (he _ a1 z (a2 (hself z h2))).congr ?_
    have o1 : ∀ᶠ w : ℂ in 𝓝 z, |w.re| < W :=
      (Complex.continuous_re.abs).continuousAt.eventually_lt_const h1
    have o2 : ∀ᶠ w : ℂ in 𝓝 z, |w.im| < d :=
      (Complex.continuous_im.abs).continuousAt.eventually_lt_const h2
    have o3 : ∀ᶠ w : ℂ in 𝓝 z, |w.re - z.re| < d := by
      refine ((Complex.continuous_re.sub continuous_const).abs).continuousAt.eventually_lt_const ?_
      simpa using hd
    filter_upwards [o1, o2, o3, isOpen_ball.mem_nhds (hself z h2)] with w w1 w2 w3 w4
    exact hag _ ⟨(abs_lt.1 w1).1.le, (abs_lt.1 w1).2.le⟩ _ hzW w3 w ⟨hself w w2, w4⟩
  · have htW : t ∈ Icc (-W) W := ⟨(abs_lt.1 ht).1.le, (abs_lt.1 ht).2.le⟩
    obtain ⟨a1, a2⟩ := hi _ htW
    show e (i ((t : ℂ).re)) t = q t
    rw [Complex.ofReal_re]
    exact heq _ a1 t (hsub t htW) (a2 (mem_ball_self hd))

/-- **a straight segment that starts on a radius of the cone disk at `p` extends back to `p`** -/
theorem glue_start {v : ℂ} (hv : v ≠ 0) {γ : ℝ → S} {τ b κ : ℝ} (hτ : 0 < τ) (hκ : 0 < κ)
    (hτb : τ < b) (hγ : ∀ t ∈ Ioo (τ - κ) b, Sol 𝓛 γ (fun t => (t : ℂ) * v) t) {p : S} {e : ℂ → S}
    {R : ℝ} (he : Exp 𝓛 p e R) {w : ℂ} (hw : ‖w‖ < R) (hwp : w ^ (𝓛.k p + 1) = (τ : ℂ) * v)
    (hwe : e w = γ τ) :
    ∃ γ' : ℝ → S, (∀ t, τ ≤ t → γ' t = γ t) ∧ γ' 0 = p ∧ ContinuousWithinAt γ' (Ici 0) 0 ∧
      ∀ t ∈ Ioo 0 b, Sol 𝓛 γ' (fun t => (t : ℂ) * v) t := by
  have hτC : (τ : ℂ) ≠ 0 := by exact_mod_cast hτ.ne'
  have hw0 : w ≠ 0 := by
    rintro rfl
    rw [zero_pow (Nat.succ_ne_zero _)] at hwp
    exact mul_ne_zero hτC hv hwp.symm
  have hR : 0 < R := (norm_nonneg w).trans_lt hw
  let ς : ℝ → S := fun t => e (ray (𝓛.k p) w (t / τ))
  have hς : ∀ t, 0 < t → ‖ray (𝓛.k p) w (t / τ)‖ < R → Sol 𝓛 ς (fun t => (t : ℂ) * v) t := by
    intro t ht hr
    have h1 := Sol.comp (g := fun t : ℝ => t / τ) (t' := t)
      (he.sol_ray' hw0 (div_pos ht hτ) hr) (by fun_prop)
    refine h1.congr_coord 0 (Eventually.of_forall fun s => ?_)
    simp only [Function.comp_apply]
    rw [hwp]; push_cast; field_simp; ring
  have hςτ : ς τ = γ τ := by simp only [ς]; rw [div_self hτ.ne', ray_one, hwe]
  have hin : ∀ t, 0 < t → t < τ → ‖ray (𝓛.k p) w (t / τ)‖ < R := fun t h1 h2 =>
    (norm_ray_lt _ hw0 (div_pos h1 hτ).le ((div_lt_one hτ).2 h2)).trans hw
  -- agreement near `τ`
  have hnear : ∀ᶠ t in 𝓝 τ, ς t = γ t := by
    have h1 : ∀ᶠ t in 𝓝 τ, ‖ray (𝓛.k p) w (t / τ)‖ < R := by
      have h2 : Continuous fun t : ℝ => ‖ray (𝓛.k p) w (t / τ)‖ :=
        ((continuous_ray _ _).comp (continuous_id.div_const _)).norm
      refine h2.continuousAt.eventually_lt_const ?_
      show ‖ray (𝓛.k p) w (τ / τ)‖ < R
      rw [div_self hτ.ne', ray_one]; exact hw
    obtain ⟨r, hr, hb⟩ := Metric.eventually_nhds_iff_ball.1
      (h1.and ((lt_mem_nhds hτ).and (Ioo_mem_nhds (show τ - κ < τ by linarith) hτb)))
    filter_upwards [ball_mem_nhds τ hr] with t ht
    exact Sol.eqOn (𝓛 := 𝓛) (convex_ball τ r).isPreconnected
      (fun t ht => hς t (hb t ht).2.1 (hb t ht).1) (fun t ht => hγ t (hb t ht).2.2)
      (mem_ball_self hr) hςτ ht
  classical
  let γ' : ℝ → S := fun t => if t < τ then ς t else γ t
  have hlt : ∀ t, t < τ → γ' =ᶠ[𝓝 t] ς := fun t ht => by
    filter_upwards [Iio_mem_nhds ht] with s hs
    simp only [γ', show s < τ from hs, ↓reduceIte]
  have hge : ∀ t, τ ≤ t → γ' t = γ t := fun t ht => by
    simp only [γ', not_lt.2 ht, ↓reduceIte]
  have hge' : ∀ t, τ ≤ t → γ' =ᶠ[𝓝 t] γ := fun t ht => by
    rcases ht.eq_or_lt with h | h
    · rw [← h]
      filter_upwards [hnear] with s hs
      by_cases hsτ : s < τ
      · simp only [γ', hsτ, ↓reduceIte]; exact hs
      · exact hge s (not_lt.1 hsτ)
    · filter_upwards [Ioi_mem_nhds h] with s hs using hge s (le_of_lt hs)
  refine ⟨γ', hge, ?_, ?_, fun t ht => ?_⟩
  · rw [(hlt 0 hτ).self_of_nhds]
    simp only [ς, zero_div, ray_zero, he.zero]
  · refine ContinuousAt.continuousWithinAt (ContinuousAt.congr ?_ (hlt 0 hτ).symm)
    have h1 : Continuous fun t : ℝ => ray (𝓛.k p) w (t / τ) :=
      (continuous_ray _ _).comp (continuous_id.div_const _)
    refine ContinuousAt.comp (g := e) (f := fun t : ℝ => ray (𝓛.k p) w (t / τ)) ?_
      h1.continuousAt
    refine he.continuousAt ?_
    rw [zero_div, ray_zero]; exact mem_ball_self hR
  · rcases lt_or_ge t τ with h | h
    · exact (hς t ht.1 (hin t ht.1 h)).congr (hlt t h)
    · exact (hγ t ⟨by linarith, ht.2⟩).congr (hge' t h)

end Flat

variable {S₀ : Type} [TopologicalSpace S₀] [T2Space S₀] [CompactSpace S₀] [ConnectedSpace S₀]
  [bc : ChartedSpace ℂ S₀] [IsManifold 𝓘(ℝ, ℂ) ((⊤ : ℕ∞) : WithTop ℕ∞) S₀] {m : ℕ}
  {p₀ : Fin m → S₀} {κ : Fin m → ℕ}
  {a : ℕ → TranslationStructure S₀ p₀ κ} {a₀ : TranslationStructure S₀ p₀ κ}

/-- a primitive reads the flat coordinate up to one constant on a disk -/
lemma prim_on_ball {α : TranslationStructure S₀ p₀ κ} {𝓛 : FlatLoc S₀ (range p₀)}
    (h𝓛 : IsNatural α 𝓛) {E : ℂ → S₀} {G : ℂ → ℂ} {s : ℂ} {r : ℝ}
    (hE : ∀ z ∈ ball s r, Sol 𝓛 E G z) {O : Set S₀} (hO : IsOpen O) {P : S₀ → ℂ}
    (hP : ∀ y ∈ O, IsPrimAt α P y) (hEO : ∀ z ∈ ball s r, E z ∈ O) {z z' : ℂ} (hz : z ∈ ball s r)
    (hz' : z' ∈ ball s r) : P (E z) - P (E z') = G z - G z' := by
  have hd : ∀ w ∈ ball s r, HasFDerivAt (fun w => P (E w) - G w) (0 : ℂ →L[ℝ] ℂ) w := fun w hw => by
    have h1 := prim_of_sol h𝓛 (hE w hw)
      (by filter_upwards [hO.mem_nhds (hEO w hw)] with y hy using hP y hy)
    refine (hasFDerivAt_const (P (E w) - G w) w).congr_of_eventuallyEq ?_
    filter_upwards [h1] with u hu
    linear_combination hu
  have h5 := isOpen_ball.is_const_of_fderiv_eq_zero (convex_ball s r).isPreconnected
    (fun z hz => (hd z hz).differentiableAt.differentiableWithinAt)
    (fun z hz => (hd z hz).fderiv) hz hz'
  linear_combination h5

/-- **a saddle connection persists** -/
theorem persist_one (h : Conv a a₀) {η : ℝ} (hη : 0 < η) (hth : ∀ᶠ n in atTop, Thick (a n) η)
    {σ : ℝ → S₀} {v : ℂ} (hσ : IsSaddleConnection a₀ σ v) {U : Set S₀} (hU : U ∈ 𝓝 (σ (1 / 2)))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∃ γ v', IsSaddleConnection (a n) γ v' ∧ ‖v' - v‖ < ε ∧ γ (1 / 2) ∈ U := by
  obtain ⟨𝓛₀, h𝓛₀⟩ := exists_natural a₀
  have hV := norm_pos_iff.2 hσ.ne_zero
  set V := ‖v‖ with hVd
  obtain ⟨i, hi⟩ := hσ.left
  obtain ⟨i', hi'⟩ := hσ.right
  obtain ⟨O, P₀, P, HP⟩ := exists_nearPrims h (p₀ i)
  obtain ⟨O', P₀', P', HP'⟩ := exists_nearPrims h (p₀ i')
  obtain ⟨O₁, hO₁o, hiO₁, hO₁, hlift⟩ := exists_near_lift HP hη
  obtain ⟨O₁', hO₁o', hiO₁', hO₁', hlift'⟩ := exists_near_lift HP' hη
  -- the times near the ends
  obtain ⟨τ, hτ0, hτ1, hτO, hτO'⟩ : ∃ τ, 0 < τ ∧ τ < 1 / 4 ∧ (∀ t ∈ Icc 0 τ, σ t ∈ O₁) ∧
      ∀ t ∈ Icc (1 - τ) 1, σ t ∈ O₁' := by
    have h1 := hσ.continuousOn 0 ⟨le_rfl, zero_le_one⟩ (hO₁o.mem_nhds (by rw [← hi]; exact hiO₁))
    have h2 := hσ.continuousOn 1 ⟨zero_le_one, le_rfl⟩
      (hO₁o'.mem_nhds (by rw [← hi']; exact hiO₁'))
    obtain ⟨r, hr, hb⟩ := Metric.mem_nhdsWithin_iff.1 h1
    obtain ⟨r', hr', hb'⟩ := Metric.mem_nhdsWithin_iff.1 h2
    have hm : 0 < min (min r r') (1 / 4) := lt_min (lt_min hr hr') (by norm_num)
    have m1 := min_le_left (min r r') (1 / 4)
    have m2 := min_le_right (min r r') (1 / 4)
    refine ⟨min (min r r') (1 / 4) / 2, half_pos hm, by linarith, fun t ht => hb ⟨?_, ?_⟩,
      fun t ht => hb' ⟨?_, ?_⟩⟩
    · rw [mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
      linarith [ht.2, min_le_left r r']
    · exact ⟨ht.1, by linarith [ht.2]⟩
    · rw [mem_ball, Real.dist_eq, abs_sub_comm, abs_of_nonneg (by linarith [ht.2])]
      linarith [ht.1, min_le_right r r']
    · exact ⟨by linarith [ht.1], ht.2⟩
  -- the rectangle around the middle part
  obtain ⟨d, hd, E, hE, hEσ⟩ := exists_tube (𝓛 := 𝓛₀) hσ.ne_zero (q := fun t => σ (1 / 2 + t))
    (W := 1 / 2 - τ / 4) (W₁ := 1 / 2) (by linarith) fun t ht => by
      refine (Sol.comp (g := fun t : ℝ => 1 / 2 + t) (t' := t) (sol_of_saddle h𝓛₀ hσ
        (t := 1 / 2 + t) ⟨by linarith [ht.1], by linarith [ht.2]⟩) (by fun_prop)).congr_coord
        (-(1 / 2 * v)) (Eventually.of_forall fun s => ?_)
      simp only [Function.comp_apply]; push_cast; ring
  set W := 1 / 2 - τ / 2 with hWd
  have hW : 0 < W := by linarith
  have hd2 : 0 < d / 2 := half_pos hd
  have hell : ∀ z ∈ ellMap W (d / 2) '' closedBall 0 1, |z.re| < 1 / 2 - τ / 4 ∧ |z.im| < d := by
    rintro _ ⟨z, hz, rfl⟩
    rw [mem_closedBall_zero_iff] at hz
    have h1 := (Complex.abs_re_le_norm z).trans hz
    have h2 := (Complex.abs_im_le_norm z).trans hz
    rw [ellMap_apply]
    constructor
    · show |W * z.re| < _
      rw [abs_mul, abs_of_pos hW]; nlinarith [abs_nonneg z.re]
    · show |d / 2 * z.im| < _
      rw [abs_mul, abs_of_pos hd2]; nlinarith [abs_nonneg z.im]
  have hEllsub : ∀ z ∈ Ell W (d / 2), |z.re| < 1 / 2 - τ / 4 ∧ |z.im| < d := fun z hz =>
    hell z ⟨_, ball_subset_closedBall hz, ellMap_inv hW.ne' hd2.ne' z⟩
  -- the central segment
  obtain ⟨s₀, hs₀⟩ : ∃ s₀ : ℝ, s₀ = -(1 / 2 - τ) := ⟨_, rfl⟩
  obtain ⟨s₁, hs₁⟩ : ∃ s₁ : ℝ, s₁ = 1 / 2 - τ := ⟨_, rfl⟩
  have hs₀c : (s₀ : ℂ) = -(1 / 2 - τ) := by rw [hs₀]; push_cast; ring
  have hs₁c : (s₁ : ℂ) = 1 / 2 - τ := by rw [hs₁]; push_cast; ring
  set J : Set ℝ := Icc (s₀ - τ / 4) (s₁ + τ / 4) with hJ
  have hJE : (fun t : ℝ => (t : ℂ)) '' J ⊆ Ell W (d / 2) := by
    rintro _ ⟨t, ht, rfl⟩
    rw [mem_ell, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_pow two_ne_zero, add_zero,
      sq_lt_one_iff_abs_lt_one, abs_mul, abs_inv, abs_of_pos hW, inv_mul_lt_one₀ hW, abs_lt]
    constructor
    · linarith [ht.1]
    · linarith [ht.2]
  have hs₀J : s₀ ∈ J := ⟨by linarith, by linarith⟩
  have hs₁J : s₁ ∈ J := ⟨by linarith, by linarith⟩
  have h0J : (0 : ℝ) ∈ J := ⟨by linarith, by linarith⟩
  have hEat : ∀ t ∈ J, ContinuousAt E (t : ℂ) := fun t ht =>
    (hE _ (hEllsub _ (hJE ⟨t, ht, rfl⟩)).1 (hEllsub _ (hJE ⟨t, ht, rfl⟩)).2).cont
  have hEs₀ : E s₀ = σ τ := by
    have := hEσ s₀ (by rw [abs_lt]; constructor <;> linarith)
    rw [this]; congr 1; rw [hs₀]; ring
  have hEs₁ : E s₁ = σ (1 - τ) := by
    have := hEσ s₁ (by rw [abs_lt]; constructor <;> linarith)
    rw [this]; congr 1; rw [hs₁]; ring
  have hE0 : E ((0 : ℝ) : ℂ) = σ (1 / 2) := by
    have := hEσ 0 (by rw [abs_lt]; constructor <;> linarith)
    rw [this]; congr 1; ring
  obtain ⟨r₁, hr₁, hr₁b⟩ := (IsCompact.image (s := J) isCompact_Icc
    Complex.continuous_ofReal).exists_cthickening_subset_open (isOpen_ell _ _) hJE
  obtain ⟨r₂, hr₂, hr₂b⟩ := Metric.nhds_basis_ball.mem_iff.1
    ((hEat s₀ hs₀J).preimage_mem_nhds (hO₁o.mem_nhds (by
      rw [hEs₀]; exact hτO τ ⟨hτ0.le, le_rfl⟩)))
  obtain ⟨r₃, hr₃, hr₃b⟩ := Metric.nhds_basis_ball.mem_iff.1
    ((hEat s₁ hs₁J).preimage_mem_nhds (hO₁o'.mem_nhds (by
      rw [hEs₁]; exact hτO' (1 - τ) ⟨le_rfl, by linarith⟩)))
  obtain ⟨r₄, hr₄, hr₄b⟩ := Metric.nhds_basis_ball.mem_iff.1
    ((hEat 0 h0J).preimage_mem_nhds (by rw [hE0]; exact hU))
  set r₀ := min (min r₁ r₂) (min r₃ r₄) with hr₀d
  have hr₀ : 0 < r₀ := lt_min (lt_min hr₁ hr₂) (lt_min hr₃ hr₄)
  set r := r₀ / 2 with hrd
  have hr : 0 < r := half_pos hr₀
  have hrr : r < r₀ := half_lt_self hr₀
  have g1 : r₀ ≤ r₁ := (min_le_left _ _).trans (min_le_left _ _)
  have g2 : r₀ ≤ r₂ := (min_le_left _ _).trans (min_le_right _ _)
  have g3 : r₀ ≤ r₃ := (min_le_right _ _).trans (min_le_left _ _)
  have g4 : r₀ ≤ r₄ := (min_le_right _ _).trans (min_le_right _ _)
  have hballE : ∀ t ∈ J, closedBall (t : ℂ) r₀ ⊆ Ell W (d / 2) := fun t ht =>
    (closedBall_subset_closedBall g1).trans
      ((closedBall_subset_cthickening (mem_image_of_mem _ ht) r₁).trans hr₁b)
  -- the displacements of the limit
  have hA₀ : P₀ (σ τ) = (τ : ℂ) * v := by
    have hτI : τ ∈ Icc (0 : ℝ) 1 := ⟨hτ0.le, by linarith⟩
    have h1 := prim_along hσ HP.prim₀ (J := Icc 0 (thetaInv τ)) ordConnected_Icc
      (fun u hu => hO₁ (hτO _ ⟨(theta_mem u).1, by
        rw [← theta_thetaInv hτI]; exact Real.smoothTransition.monotone hu.2⟩))
      (s := 0) (t := thetaInv τ) ⟨le_rfl, (thetaInv_mem hτI).1⟩ ⟨(thetaInv_mem hτI).1, le_rfl⟩
    rw [theta_thetaInv hτI, Real.smoothTransition.zero, ← hi, HP.zero₀, sub_zero, sub_zero] at h1
    exact h1
  have hB₀ : P₀' (σ (1 - τ)) = -((τ : ℂ) * v) := by
    have hτI : 1 - τ ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
    have h1 := prim_along hσ HP'.prim₀ (J := Icc (thetaInv (1 - τ)) 1) ordConnected_Icc
      (fun u hu => hO₁' (hτO' _ ⟨by
        rw [← theta_thetaInv hτI]; exact Real.smoothTransition.monotone hu.1, (theta_mem u).2⟩))
      (s := 1) (t := thetaInv (1 - τ)) ⟨(thetaInv_mem hτI).2, le_rfl⟩
      ⟨le_rfl, (thetaInv_mem hτI).2⟩
    rw [theta_thetaInv hτI, Real.smoothTransition.one, ← hi', HP'.zero₀, sub_zero] at h1
    rw [h1]; push_cast; ring
  -- the tolerance
  set ε₂ := min (min (V / 16) (r * V / 20)) (ε / 4) with hε₂d
  have hε₂ : 0 < ε₂ := lt_min (lt_min (by positivity) (by positivity)) (by positivity)
  have q1 : ε₂ ≤ V / 16 := (min_le_left _ _).trans (min_le_left _ _)
  have q2 : ε₂ ≤ r * V / 20 := (min_le_left _ _).trans (min_le_right _ _)
  have q3 : ε₂ ≤ ε / 4 := min_le_right _ _
  have hAn : ∀ᶠ n in atTop, ‖P n (E s₀) - (τ : ℂ) * v‖ ≤ ε₂ := by
    filter_upwards [HP.unif ε₂ hε₂] with n hn
    rw [← hA₀, hEs₀]; exact hn _ (hO₁ (hτO τ ⟨hτ0.le, le_rfl⟩))
  have hBn : ∀ᶠ n in atTop, ‖P' n (E s₁) + (τ : ℂ) * v‖ ≤ ε₂ := by
    filter_upwards [HP'.unif ε₂ hε₂] with n hn
    have h1 := hn _ (hO₁' (hτO' (1 - τ) ⟨le_rfl, by linarith⟩))
    rw [hB₀, sub_neg_eq_add] at h1
    rw [hEs₁]; exact h1
  filter_upwards [h.pullback h𝓛₀ hσ.ne_zero hW hd2
    (fun z hz => hE z (hell z hz).1 (hell z hz).2) hε₂, hAn, hBn, hth, hlift, hlift']
    with n ⟨G, hG, hGl⟩ hA hB hthn hl hl'
  obtain ⟨𝓛, h𝓛⟩ := exists_natural (a n)
  have hGs := hG 𝓛 h𝓛
  -- the new holonomy
  set An := P n (E s₀) with hAnd
  set Bn := P' n (E s₁) with hBnd
  set v' : ℂ := An + (G s₁ - G s₀) - Bn with hv'
  have hGt : ∀ t ∈ J, ‖(G t - G s₀) - ((t - s₀ : ℝ) : ℂ) * v‖ ≤ ε₂ := fun t ht => by
    have h1 := hGl t (hJE ⟨t, ht, rfl⟩) s₀ (hJE ⟨s₀, hs₀J, rfl⟩)
    have e1 : (G t - t * v) - (G s₀ - s₀ * v) = (G t - G s₀) - ((t - s₀ : ℝ) : ℂ) * v := by
      push_cast; ring
    rw [e1] at h1
    refine h1.trans (mul_le_of_le_one_right hε₂.le ?_)
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_le]
    constructor
    · linarith [ht.1]
    · linarith [ht.2]
  have hvv : ‖v' - v‖ ≤ 3 * ε₂ := by
    have e1 : v' - v = (An - τ * v) + ((G s₁ - G s₀) - ((s₁ - s₀ : ℝ) : ℂ) * v) - (Bn + τ * v) := by
      rw [hv']; push_cast; linear_combination v * hs₁c - v * hs₀c
    rw [e1]
    have h1 := norm_sub_le ((An - τ * v) + ((G s₁ - G s₀) - ((s₁ - s₀ : ℝ) : ℂ) * v)) (Bn + τ * v)
    have h2 := norm_add_le (An - τ * v) ((G s₁ - G s₀) - ((s₁ - s₀ : ℝ) : ℂ) * v)
    have h3 := hGt s₁ hs₁J
    linarith
  have hv'n : V / 2 ≤ ‖v'‖ := by
    have h1 := norm_sub_norm_le v v'
    rw [norm_sub_rev v v'] at h1
    linarith
  have hv'0 : v' ≠ 0 := norm_pos_iff.1 (by linarith)
  have hv'p : 0 < ‖v'‖ := by linarith
  -- the coordinate with the velocity `v'`
  let g : ℂ → ℂ := fun z => (G z - G s₀ + An) / v'
  have hgv : ∀ z, g z * v' = G z - G s₀ + An := fun z => div_mul_cancel₀ _ hv'0
  have hg : NearId g (Ell W (d / 2)) (1 / 2) := by
    intro z hz z' hz'
    have e1 : (g z - z) - (g z' - z') =
        ((G z - z * v) - (G z' - z' * v) - (z - z') * (v' - v)) / v' := by
      rw [eq_div_iff hv'0]
      linear_combination hgv z - hgv z'
    rw [e1, norm_div, div_le_iff₀ hv'p]
    have h1 := norm_sub_le ((G z - z * v) - (G z' - z' * v)) ((z - z') * (v' - v))
    have h2 := hGl z hz z' hz'
    rw [norm_mul] at h1
    have h3 := norm_nonneg (z - z')
    nlinarith
  have hgt : ∀ t ∈ J, ‖(t : ℂ) + 1 / 2 - g t‖ ≤ r / 2 := fun t ht => by
    have e1 : (t : ℂ) + 1 / 2 - g t = (((t + 1 / 2 : ℝ) : ℂ) * (v' - v) -
        ((G t - G s₀) - ((t - s₀ : ℝ) : ℂ) * v) - (An - τ * v)) / v' := by
      rw [eq_div_iff hv'0, sub_mul, hgv]; push_cast; linear_combination v * hs₀c
    rw [e1, norm_div, div_le_iff₀ hv'p]
    have h1 := norm_sub_le (((t + 1 / 2 : ℝ) : ℂ) * (v' - v) -
        ((G t - G s₀) - ((t - s₀ : ℝ) : ℂ) * v)) (An - τ * v)
    have h2 := norm_sub_le (((t + 1 / 2 : ℝ) : ℂ) * (v' - v))
      ((G t - G s₀) - ((t - s₀ : ℝ) : ℂ) * v)
    have h3 := hGt t ht
    have h4 : ‖((t + 1 / 2 : ℝ) : ℂ) * (v' - v)‖ ≤ 3 * ε₂ := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith [ht.1])]
      exact (mul_le_of_le_one_left (norm_nonneg _) (by linarith [ht.2])).trans hvv
    nlinarith
  have hsur : ∀ t ∈ J, ∃ z ∈ closedBall (t : ℂ) r, g z = t + 1 / 2 := fun t ht =>
    hg.surj (by norm_num) le_rfl hr.le ((closedBall_subset_closedBall hrr.le).trans (hballE t ht))
      (hgt t ht)
  choose! ψ hψ hψg using hsur
  have hψE : ∀ t ∈ J, ψ t ∈ Ell W (d / 2) := fun t ht =>
    hballE t ht (closedBall_subset_closedBall hrr.le (hψ t ht))
  have hψb : ∀ t ∈ J, ψ t ∈ ball (t : ℂ) r₀ := fun t ht =>
    (mem_closedBall.1 (hψ t ht)).trans_lt hrr
  have hψc : ∀ t ∈ interior J, ContinuousAt ψ t := fun t ht => by
    have ht' := interior_subset ht
    have hl2 : ∀ s ∈ J, ‖ψ s - ψ t‖ ≤ 2 * |s - t| := fun s hs => by
      have := hg.lip le_rfl (hψE s hs) (hψE t ht')
      rw [hψg s hs, hψg t ht', add_sub_add_right_eq_sub, ← Complex.ofReal_sub, Complex.norm_real,
        Real.norm_eq_abs] at this
      exact this
    rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
    have h4 : Tendsto (fun s => 2 * |s - t|) (𝓝 t) (𝓝 0) := by
      have : ContinuousAt (fun s : ℝ => 2 * |s - t|) t := by fun_prop
      simpa [ContinuousAt] using this
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h4
    filter_upwards [mem_interior_iff_mem_nhds.1 ht] with s hs using hl2 s hs
  -- the straight segment near the middle part
  let q : ℝ → S₀ := fun t => E (ψ (t - 1 / 2))
  have hq : ∀ t ∈ Ioo (τ - τ / 4) (1 - τ + τ / 4), Sol 𝓛 q (fun t => (t : ℂ) * v') t := by
    intro t ht
    have ht' : t - 1 / 2 ∈ interior J := by
      rw [hJ, interior_Icc]
      exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have h1 := Sol.comp (g := fun t : ℝ => ψ (t - 1 / 2)) (t' := t)
      (hGs _ (hψE _ (interior_subset ht')))
      (ContinuousAt.comp (g := ψ) (f := fun t : ℝ => t - 1 / 2) (hψc _ ht') (by fun_prop))
    refine h1.congr_coord (An - G s₀) ?_
    have h2 : ∀ᶠ s in 𝓝 t, s - 1 / 2 ∈ J := by
      have : ContinuousAt (fun s : ℝ => s - 1 / 2) t := by fun_prop
      exact this.eventually (mem_interior_iff_mem_nhds.1 ht')
    filter_upwards [h2] with s hs
    simp only [Function.comp_apply]
    have h3 := hgv (ψ (s - 1 / 2))
    rw [hψg _ hs] at h3
    push_cast at h3
    linear_combination h3
  -- the displacement from the initial marked point
  have hqτ : q τ ∈ O₁ ∧ P n (q τ) = (τ : ℂ) * v' := by
    have e1 : τ - 1 / 2 = s₀ := by rw [hs₀]; ring
    have h1 : ψ s₀ ∈ ball (s₀ : ℂ) r₀ := hψb _ hs₀J
    have h2 := prim_on_ball h𝓛 (E := E) (G := G) (s := s₀) (r := r₀)
      (fun z hz => hGs z (hballE s₀ hs₀J (ball_subset_closedBall hz))) HP.isOpen (HP.prim n)
      (fun z hz => hO₁ (hr₂b (ball_subset_ball g2 hz))) h1 (mem_ball_self hr₀)
    show E (ψ (τ - 1 / 2)) ∈ O₁ ∧ P n (E (ψ (τ - 1 / 2))) = _
    rw [e1]
    refine ⟨hr₂b (ball_subset_ball g2 h1), ?_⟩
    have h3 := hgv (ψ s₀)
    rw [hψg _ hs₀J] at h3
    have h4 : (s₀ : ℂ) + 1 / 2 = τ := by rw [hs₀c]; ring
    rw [h4] at h3
    linear_combination h2 - h3
  -- the displacement from the final marked point
  have hqτ' : q (1 - τ) ∈ O₁' ∧ P' n (q (1 - τ)) = (τ : ℂ) * -v' := by
    have e1 : 1 - τ - 1 / 2 = s₁ := by rw [hs₁]; ring
    have h1 : ψ s₁ ∈ ball (s₁ : ℂ) r₀ := hψb _ hs₁J
    have h2 := prim_on_ball h𝓛 (E := E) (G := G) (s := s₁) (r := r₀)
      (fun z hz => hGs z (hballE s₁ hs₁J (ball_subset_closedBall hz))) HP'.isOpen (HP'.prim n)
      (fun z hz => hO₁' (hr₃b (ball_subset_ball g3 hz))) h1 (mem_ball_self hr₀)
    show E (ψ (1 - τ - 1 / 2)) ∈ O₁' ∧ P' n (E (ψ (1 - τ - 1 / 2))) = _
    rw [e1]
    refine ⟨hr₃b (ball_subset_ball g3 h1), ?_⟩
    have h3 := hgv (ψ s₁)
    rw [hψg _ hs₁J] at h3
    have h4 : (s₁ : ℂ) + 1 / 2 = 1 - τ := by rw [hs₁c]; ring
    rw [h4] at h3
    linear_combination h2 - h3 + hv'
  -- the two radii
  obtain ⟨e, he, hey⟩ := hl hthn 𝓛 h𝓛
  obtain ⟨w, w1, w2, w3⟩ := hey _ hqτ.1
  obtain ⟨e', he', hey'⟩ := hl' hthn 𝓛 h𝓛
  obtain ⟨w', w1', w2', w3'⟩ := hey' _ hqτ'.1
  rw [hqτ.2] at w2
  rw [hqτ'.2] at w2'
  obtain ⟨γ₁, k1, k2, k3, k4⟩ := glue_start hv'0 hτ0 (show 0 < τ / 4 by linarith)
    (show τ < 1 - τ + τ / 4 by linarith) hq he w1 w2 w3
  have hrev : ∀ t ∈ Ioo (τ - τ / 4) 1,
      Sol 𝓛 (fun s : ℝ => γ₁ (1 - s)) (fun t => (t : ℂ) * -v') t := fun t ht => by
    have h1 := Sol.comp (g := fun s : ℝ => 1 - s) (t' := t)
      (k4 (1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩) (by fun_prop)
    exact h1.congr_coord (-v') (Eventually.of_forall fun s => by
      simp only [Function.comp_apply]; push_cast; ring)
  obtain ⟨γ₂, j1, j2, j3, j4⟩ := glue_start (neg_ne_zero.2 hv'0) hτ0 (show 0 < τ / 4 by linarith)
    (show τ < 1 by linarith) hrev he' w1' w2' (by rw [w3', k1 (1 - τ) (by linarith)])
  have hγ₂ : IsSaddleConnection (a n) γ₂ (-v') := by
    refine saddle_of_sol h𝓛 (neg_ne_zero.2 hv'0) (fun t ht => ?_)
      (by rw [j2]; exact ⟨i', rfl⟩) ?_ j4
    · rcases ht.1.eq_or_lt with h0 | h0
      · rw [← h0]; exact j3.mono fun s hs => hs.1
      rcases ht.2.eq_or_lt with h1 | h1
      · rw [h1]
        have h2 : ContinuousWithinAt (fun s : ℝ => γ₁ (1 - s)) (Icc 0 1) 1 := by
          refine ContinuousWithinAt.comp (t := Ici 0) (g := γ₁) (f := fun s : ℝ => 1 - s)
            (by simpa using k3) (by fun_prop) fun s hs => sub_nonneg.2 hs.2
        refine h2.congr_of_eventuallyEq ?_ (j1 1 (by linarith))
        filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (show τ < 1 by linarith))]
          with s hs using j1 s (le_of_lt hs)
      · exact (j4 t ⟨h0, h1⟩).cont.continuousWithinAt
    · rw [j1 1 (by linarith), sub_self, k2]; exact ⟨i, rfl⟩
  have hγ₃ := reverse_saddle hγ₂
  rw [neg_neg] at hγ₃
  refine ⟨_, v', hγ₃, by linarith, ?_⟩
  show γ₂ (1 - 1 / 2) ∈ U
  rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, j1 _ (by linarith),
    show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, k1 _ (by linarith)]
  show E (ψ (1 / 2 - 1 / 2)) ∈ U
  rw [sub_self]
  exact hr₄b (ball_subset_ball g4 (hψb 0 h0J))

/-- **finitely many saddle connections persist, distinctly** -/
theorem saddles_lower (h : Conv a a₀) {η : ℝ} (hη : 0 < η) (hth : ∀ᶠ n in atTop, Thick (a n) η)
    (hne : ∀ᶠ n in atTop, Nonempty (Saddle (a n))) (F : Finset (Saddle a₀)) {ε : ℝ}
    (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∃ j : Saddle a₀ → Saddle (a n), InjOn j F ∧
      ∀ i ∈ F, Near (j i).vec i.vec ε := by
  classical
  choose σ hσ using fun D : Saddle a₀ => exists_param D
  -- separation of two saddle connections
  have hsep : ∀ D D' : Saddle a₀, D ≠ D' → ∃ U ∈ 𝓝 (σ D (1 / 2)), ∃ U' ∈ 𝓝 (σ D' (1 / 2)),
      ∃ e > 0, ∀ (n : ℕ) (c : Saddle (a n)) (γ γ' : ℝ → S₀) (v v' : ℂ), Parametrizes c γ v →
        Parametrizes c γ' v' → ‖v - D.vec‖ < e → ‖v' - D'.vec‖ < e → γ (1 / 2) ∈ U →
          γ' (1 / 2) ∈ U' → False := by
    intro D D' hD
    have hvec : ∀ {α : TranslationStructure S₀ p₀ κ} {c : Saddle α} {γ γ' : ℝ → S₀} {v v' : ℂ},
        Parametrizes c γ v → Parametrizes c γ' v' → v' = v ∨ v' = -v := by
      intro α c γ γ' v v' h1 h2
      rcases h1.vec with a | a <;> rcases h2.vec with b | b <;> rw [a] at b
      · exact Or.inl b.symm
      · exact Or.inr (neg_eq_iff_eq_neg.1 b.symm)
      · exact Or.inr b.symm
      · exact Or.inl (neg_injective b).symm
    have hneg : D'.vec ≠ -D.vec := fun e => not_pos_neg D.pos (e ▸ D'.pos)
    have e1 : 0 < ‖D'.vec + D.vec‖ := norm_pos_iff.2 fun e => hneg (eq_neg_of_add_eq_zero_left e)
    have hopp : ∀ {v v' : ℂ}, ‖v - D.vec‖ < ‖D'.vec + D.vec‖ / 2 →
        ‖v' - D'.vec‖ < ‖D'.vec + D.vec‖ / 2 → v' ≠ -v := by
      intro v v' h1 h2 h3
      have h4 := norm_add_le (v - D.vec) (v' - D'.vec)
      rw [show v - D.vec + (v' - D'.vec) = -(D'.vec + D.vec) by rw [h3]; ring, norm_neg] at h4
      linarith
    by_cases hv : D.vec = D'.vec
    · have hpt : σ D (1 / 2) ≠ σ D' (1 / 2) := fun e =>
        hD ((hσ D).eq_of_meet (by rw [hv]; exact hσ D') (t := 1 / 2) (t' := 1 / 2)
          ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ e)
      obtain ⟨U, U', hU, hU', hxU, hxU', hdis⟩ := t2_separation hpt
      refine ⟨U, hU.mem_nhds hxU, U', hU'.mem_nhds hxU', _, half_pos e1,
        fun n c γ γ' v v' h1 h2 h3 h4 h5 h6 => ?_⟩
      have h7 := (hvec h1 h2).resolve_right (hopp h3 h4)
      rw [h7] at h2
      have h8 := h1.eqOn h2 (show (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 from ⟨by norm_num, by norm_num⟩)
      exact Set.disjoint_left.1 hdis h5 (h8 ▸ h6)
    · have e2 : 0 < ‖D'.vec - D.vec‖ := norm_pos_iff.2 fun e => hv (sub_eq_zero.1 e).symm
      refine ⟨univ, univ_mem, univ, univ_mem, min (‖D'.vec + D.vec‖ / 2) (‖D'.vec - D.vec‖ / 2),
        lt_min (half_pos e1) (half_pos e2), fun n c γ γ' v v' h1 h2 h3 h4 _ _ => ?_⟩
      have h7 := (hvec h1 h2).resolve_right
        (hopp (h3.trans_le (min_le_left _ _)) (h4.trans_le (min_le_left _ _)))
      have h8 := norm_sub_le (v - D.vec) (v' - D'.vec)
      rw [h7, sub_sub_sub_cancel_left] at h8
      have h9 := h3.trans_le (min_le_right _ _)
      have h10 := h4.trans_le (min_le_right _ _)
      rw [h7] at h10
      linarith
  choose! U hU U' hU' e he hbad using hsep
  let N : Saddle a₀ → Set S₀ := fun D => ⋂ D' ∈ F.filter (· ≠ D), (U D D' ∩ U' D' D)
  have hN : ∀ D, N D ∈ 𝓝 (σ D (1 / 2)) := fun D => by
    refine (Filter.biInter_finset_mem _).2 fun D' hD' => ?_
    have h1 := (Finset.mem_filter.1 hD').2
    exact inter_mem (hU D D' h1.symm) (hU' D' D h1)
  have hex : ∀ D, ∃ e₀ > 0, e₀ ≤ ε ∧ ∀ D' ∈ F.filter (· ≠ D), e₀ ≤ e D D' ∧ e₀ ≤ e D' D := by
    intro D
    have h1 : ∀ᶠ x in 𝓝[>] (0 : ℝ), ∀ D' ∈ F.filter (· ≠ D), x ≤ e D D' ∧ x ≤ e D' D := by
      refine (Filter.eventually_all_finset _).2 fun D' hD' => ?_
      have h1 := (Finset.mem_filter.1 hD').2
      filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (he D D' h1.symm)),
        mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (he D' D h1))] with x x1 x2
      exact ⟨le_of_lt x1, le_of_lt x2⟩
    have h2 : ∀ᶠ x in 𝓝[>] (0 : ℝ), x < ε := mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hε)
    have h3 : ∀ᶠ x in 𝓝[>] (0 : ℝ), 0 < x := self_mem_nhdsWithin
    obtain ⟨x, x1, x2, x3⟩ := (h1.and (h2.and h3)).exists
    exact ⟨x, x3, x2.le, x1⟩
  choose e₀ he₀ he₀ε he₀e using hex
  have key : ∀ᶠ n in atTop, ∀ D ∈ F, ∃ c : Saddle (a n), ∃ γ v, Parametrizes c γ v ∧
      ‖v - D.vec‖ < e₀ D ∧ γ (1 / 2) ∈ N D := by
    refine (Finset.eventually_all F).2 fun D _ => ?_
    filter_upwards [persist_one h hη hth (hσ D).saddle (hN D) (he₀ D)] with n ⟨γ, v, h1, h2, h3⟩
    obtain ⟨c, hc⟩ := exists_saddle h1
    exact ⟨c, γ, v, hc, h2, h3⟩
  filter_upwards [key, hne] with n hn hne
  choose! j γ v hj1 hj2 hj3 using hn
  refine ⟨j, fun D hD D' hD' hDD => ?_, fun D hD => ?_⟩
  · by_contra hcon
    have m1 : D' ∈ F.filter (· ≠ D) := Finset.mem_filter.2 ⟨hD', Ne.symm hcon⟩
    have m2 : D ∈ F.filter (· ≠ D') := Finset.mem_filter.2 ⟨hD, hcon⟩
    have h1 := (mem_iInter₂.1 (hj3 D hD) D' m1).1
    have h2 := (mem_iInter₂.1 (hj3 D' hD') D m2).2
    have h3 := hj1 D' hD'
    rw [← hDD] at h3
    exact hbad D D' hcon n (j D) _ _ _ _ (hj1 D hD) h3 ((hj2 D hD).trans_le (he₀e D D' m1).1)
      ((hj2 D' hD').trans_le (he₀e D' D m2).2) h1 h2
  · have h1 := (hj2 D hD).trans_le (he₀ε D)
    rcases (hj1 D hD).vec with e | e
    · exact Or.inl (by rw [e]; exact h1)
    · refine Or.inr ?_
      rw [e, ← norm_neg]; convert h1 using 2; ring

end SaddleLimits
end Sat18Cnt
end RationalBilliards
