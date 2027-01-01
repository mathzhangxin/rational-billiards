/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Strata.SystoleSemicontinuous
import RationalBilliards.Sec14_Billiards.CollapsingCylinders
import RationalBilliards.Sec14_Billiards.SaddleConnections

/-!
# Saddle connections as arcs, and their parametrizations

For the step "Continuity" of the count of saddle connections (the analogue of Proposition 14.1,
tex 5344–5405, with cylinders replaced by saddle connections).

* `isArc_of_saddle`: a saddle connection `γ` with holonomy `v` is, after the change of time
  `Real.smoothTransition`, a `C¹` arc between marked points;
* `eqOn_of_meet`: two saddle connections with the same holonomy that meet in the interior are
  equal;
* `reverse_saddle`: the reversed saddle connection;
* `Parametrizes`: a parametrized segment runs along an element of `Saddle α`, in one of the two
  directions; `exists_saddle`: every parametrized segment does;
* `exists_sad_equiv`: the saddle connections of equivalent structures correspond.
-/

open Set Filter Topology Metric Dynamics
open scoped Manifold MatrixGroups ENNReal

namespace RationalBilliards
namespace Sat18Cnt
namespace SaddleLimits

open Moduli Sat11Top Sat12Com Sat13 Sec13 TauCeti.RiemannSurface

/-- (D) the time change -/
local notation "θ" => Real.smoothTransition

/-! ### The time change -/

lemma theta_strictMonoOn : StrictMonoOn θ (Icc 0 1) := by
  intro x hx y hy hxy
  rcases hx.1.eq_or_lt with h0 | h0
  · rw [← h0, Real.smoothTransition.zero]
    exact Real.smoothTransition.pos_of_pos (h0 ▸ hxy)
  rw [Real.smoothTransition, Real.smoothTransition,
    div_lt_div_iff₀ (Real.smoothTransition.pos_denom x) (Real.smoothTransition.pos_denom y)]
  have hx0 : ¬ x ≤ 0 := not_le.2 h0
  have hy0 : ¬ y ≤ 0 := not_le.2 (h0.trans hxy)
  have hx1 : ¬ 1 - x ≤ 0 := not_le.2 (by linarith [hy.2])
  have h1 : expNegInvGlue x < expNegInvGlue y := by
    simp only [expNegInvGlue, hx0, hy0, ↓reduceIte]
    exact Real.exp_lt_exp.2 (neg_lt_neg (inv_strictAnti₀ h0 hxy))
  have h2 : expNegInvGlue (1 - y) ≤ expNegInvGlue (1 - x) := by
    by_cases hy1 : 1 - y ≤ 0
    · rw [expNegInvGlue.zero_of_nonpos hy1]; exact expNegInvGlue.nonneg _
    · simp only [expNegInvGlue, hx1, hy1, ↓reduceIte]
      refine Real.exp_le_exp.2 (neg_le_neg (inv_anti₀ (not_le.1 hy1) (by linarith)))
  have h3 : 0 < expNegInvGlue (1 - x) := expNegInvGlue.pos_of_pos (not_le.1 hx1)
  have h4 := expNegInvGlue.nonneg x
  nlinarith

lemma theta_mem (τ : ℝ) : θ τ ∈ Icc (0 : ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg τ, Real.smoothTransition.le_one τ⟩

lemma theta_mem_Ioo {τ : ℝ} (hτ : τ ∈ Ioo (0 : ℝ) 1) : θ τ ∈ Ioo (0 : ℝ) 1 :=
  ⟨Real.smoothTransition.pos_of_pos hτ.1, Real.smoothTransition.lt_one_of_lt_one hτ.2⟩

lemma theta_half : θ (1 / 2) = 1 / 2 := by
  have h := theta_one_sub (1 / 2)
  rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at h
  linarith

lemma theta_contDiff : ContDiff ℝ 1 θ := Real.smoothTransition.contDiff (n := 1)

lemma theta_hasDerivAt (τ : ℝ) : HasDerivAt θ (deriv θ τ) τ :=
  (theta_contDiff.differentiable one_ne_zero τ).hasDerivAt

lemma theta_integral (c : ℂ) (a b : ℝ) :
    ∫ r in a..b, deriv θ r • c = ((θ b - θ a : ℝ) : ℂ) * c := by
  rw [intervalIntegral.integral_smul_const, intervalIntegral.integral_deriv_eq_sub
    (fun τ _ => theta_contDiff.differentiable one_ne_zero τ)
    ((theta_contDiff.continuous_deriv le_rfl).intervalIntegrable _ _), Complex.real_smul]

/-- (D) the inverse of the time change on `[0, 1]` -/
noncomputable def thetaInv : ℝ → ℝ := Function.invFunOn θ (Icc 0 1)

lemma theta_surjOn : SurjOn θ (Icc 0 1) (Icc 0 1) := by
  have h := intermediate_value_Icc (zero_le_one (α := ℝ))
    (Real.smoothTransition.continuous.continuousOn (s := Icc (0 : ℝ) 1))
  rwa [Real.smoothTransition.zero, Real.smoothTransition.one] at h

lemma thetaInv_mem {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : thetaInv t ∈ Icc (0 : ℝ) 1 :=
  Function.invFunOn_mem (theta_surjOn ht)

lemma theta_thetaInv {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : θ (thetaInv t) = t :=
  Function.invFunOn_eq (theta_surjOn ht)

lemma thetaInv_theta {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) : thetaInv (θ τ) = τ :=
  theta_strictMonoOn.injOn (thetaInv_mem (theta_mem τ)) hτ (theta_thetaInv (theta_mem τ))

lemma thetaInv_mem_Ioo {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) : thetaInv t ∈ Ioo (0 : ℝ) 1 := by
  have ht' : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2.le⟩
  have h1 := thetaInv_mem ht'
  have h2 := theta_thetaInv ht'
  refine ⟨h1.1.lt_of_ne fun h => ?_, h1.2.lt_of_ne fun h => ?_⟩
  · rw [← h, Real.smoothTransition.zero] at h2; exact ht.1.ne h2
  · rw [h, Real.smoothTransition.one] at h2; exact ht.2.ne h2.symm

lemma continuousOn_thetaInv : ContinuousOn thetaInv (Icc 0 1) := by
  have hmono : StrictMonoOn thetaInv (Icc 0 1) := fun s hs t ht hst => by
    by_contra hcon
    have := theta_strictMonoOn.monotoneOn (thetaInv_mem ht) (thetaInv_mem hs) (not_lt.1 hcon)
    rw [theta_thetaInv hs, theta_thetaInv ht] at this
    linarith
  refine fun t ht => ?_
  rw [Metric.continuousWithinAt_iff]
  by_contra hcon
  push Not at hcon
  obtain ⟨ε, hε, h⟩ := hcon
  choose s hs hst hsε using fun n : ℕ => h (1 / ((n : ℝ) + 1)) (by positivity)
  obtain ⟨u, hu, φ, hφ, hlim⟩ := isCompact_Icc.tendsto_subseq fun n => thetaInv_mem (hs n)
  have h1 : Tendsto s atTop (𝓝 t) := by
    rw [Metric.tendsto_atTop]
    intro η hη
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hη
    refine ⟨N, fun n hn => (hst n).trans (lt_of_le_of_lt ?_ hN)⟩
    exact one_div_le_one_div_of_le (by positivity) (by
      have : (N : ℝ) ≤ n := by exact_mod_cast hn
      linarith)
  have h2 : θ u = t := by
    refine tendsto_nhds_unique ((Real.smoothTransition.continuous.tendsto u).comp hlim)
      ((h1.comp hφ.tendsto_atTop).congr fun n => ?_)
    simp only [Function.comp_apply]
    rw [theta_thetaInv (hs _)]
  have h3 : u = thetaInv t := by rw [← h2, thetaInv_theta hu]
  rw [h3] at hlim
  obtain ⟨n, hn⟩ := (hlim.eventually (ball_mem_nhds _ hε)).exists
  exact absurd (mem_ball.1 hn) (not_lt.2 (hsε _))

section Surface

set_option linter.unusedSectionVars false

variable {S₀ : Type} [TopologicalSpace S₀] [T2Space S₀] [CompactSpace S₀] [ConnectedSpace S₀]
  [bc : ChartedSpace ℂ S₀] [IsManifold 𝓘(ℝ, ℂ) ((⊤ : ℕ∞) : WithTop ℕ∞) S₀] {m : ℕ}
  {p₀ : Fin m → S₀} {κ : Fin m → ℕ} {α β : TranslationStructure S₀ p₀ κ}
  {𝓛 : FlatLoc S₀ (range p₀)}

/-! ### Saddle connections in natural coordinates -/

lemma sol_of_saddle (h𝓛 : IsNatural α 𝓛) {γ : ℝ → S₀} {c : ℂ} (hγ : IsSaddleConnection α γ c)
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) : Sol 𝓛 γ (fun t => (t : ℂ) * c) t :=
  sol_of_vel h𝓛 (hγ.mdifferentiableAt t ht).continuousAt (hγ.interior t ht) (by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs using
      ⟨hγ.mdifferentiableAt s hs, hγ.velocity s hs⟩)

/-- a straight segment between marked points is a saddle connection -/
lemma saddle_of_sol (h𝓛 : IsNatural α 𝓛) {γ : ℝ → S₀} {c : ℂ} (hc : c ≠ 0)
    (hγ : ContinuousOn γ (Icc 0 1)) (h0 : γ 0 ∈ range p₀) (h1 : γ 1 ∈ range p₀)
    (hs : ∀ t ∈ Ioo (0 : ℝ) 1, Sol 𝓛 γ (fun t => (t : ℂ) * c) t) : IsSaddleConnection α γ c :=
  ⟨hγ, h0, h1, fun t ht => (hs t ht).notMem, hc, fun t ht => (vel_of_sol h𝓛 (hs t ht)).1,
    fun t ht => (vel_of_sol h𝓛 (hs t ht)).2⟩

/-- the reversed saddle connection -/
lemma reverse_saddle {γ : ℝ → S₀} {c : ℂ} (hγ : IsSaddleConnection α γ c) :
    IsSaddleConnection α (fun t => γ (1 - t)) (-c) := by
  obtain ⟨𝓛, h𝓛⟩ := exists_natural α
  refine saddle_of_sol h𝓛 (neg_ne_zero.2 hγ.ne_zero) ?_ (by simpa using hγ.right)
    (by simpa using hγ.left) fun t ht => ?_
  · exact hγ.continuousOn.comp (f := fun t : ℝ => 1 - t) (by fun_prop) fun t ht =>
      ⟨by linarith [ht.2], by linarith [ht.1]⟩
  · have h1 := Sol.comp (g := fun s : ℝ => 1 - s) (t' := t)
      (sol_of_saddle h𝓛 hγ (t := 1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩) (by fun_prop)
    exact h1.congr_coord (-c) (Eventually.of_forall fun s => by
      simp only [Function.comp_apply]; push_cast; ring)

/-- **a saddle connection is a `C¹` arc after the change of time** -/
theorem isArc_of_saddle {γ : ℝ → S₀} {c : ℂ} (hγ : IsSaddleConnection α γ c) :
    IsArc p₀ (fun τ => γ (θ τ)) ∧
      ∀ τ, pathVelocity α (fun τ => γ (θ τ)) τ = deriv θ τ • c := by
  obtain ⟨𝓛, h𝓛⟩ := exists_natural α
  have hsol : ∀ t ∈ Ioo (0 : ℝ) 1, Sol 𝓛 γ (fun t => (t : ℂ) * c) t := fun t ht =>
    sol_of_saddle h𝓛 hγ ht
  have hrev := reverse_saddle hγ
  have hsol' : ∀ t ∈ Ioo (0 : ℝ) 1, Sol 𝓛 (fun s : ℝ => γ (1 - s)) (fun t => (t : ℂ) * -c) t :=
    fun t ht => sol_of_saddle h𝓛 hrev ht
  have hcw : ∀ {γ : ℝ → S₀} {c : ℂ}, IsSaddleConnection α γ c → ContinuousWithinAt γ (Ioi 0) 0 :=
    fun {γ c} hγ => by
      have h1 := hγ.continuousOn 0 ⟨le_rfl, zero_le_one⟩
      refine h1.mono_of_mem_nhdsWithin ?_
      filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with s hs using ⟨hs.1.le, hs.2.le⟩
  obtain ⟨g', hg', ε', hε', hgE'⟩ := Usc.Sys.saddle_half h𝓛 (hcw hγ) hγ.left hsol
  obtain ⟨g, hg, ε, hε, hgE⟩ := Usc.Sys.saddle_half h𝓛 (hcw hrev)
    (by simpa using hγ.right) hsol'
  simp only [sub_zero] at hg
  set δ : ℝ → S₀ := fun τ => γ (θ τ) with hδ
  have hδ0 : ∀ τ ≤ 0, δ τ = γ 0 := fun τ h => by
    simp only [hδ, Real.smoothTransition.zero_of_nonpos h]
  have hδ1 : ∀ τ, 1 ≤ τ → δ τ = γ 1 := fun τ h => by
    simp only [hδ, Real.smoothTransition.one_of_one_le h]
  have hsm : ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) 1 δ := by
    intro τ
    rcases le_or_gt τ 0 with h0 | h0
    · refine (hg' τ h0).1.congr_of_eventuallyEq ?_
      filter_upwards [Iio_mem_nhds (h0.trans_lt hε')] with s hs
      rcases le_or_gt s 0 with h1 | h1
      · rw [hδ0 s h1, (hg' s h1).2]
      · rw [hgE' s h1 hs]
    rcases le_or_gt 1 τ with h1 | h1
    · have h2 : ContMDiffAt 𝓘(ℝ) 𝓘(ℝ, ℂ) 1 (fun s => g (1 - s)) τ :=
        ContMDiffAt.comp (I' := 𝓘(ℝ)) τ (g := g) (f := fun s : ℝ => 1 - s) (hg _ (by linarith)).1
          (contDiff_const.sub contDiff_id).contDiffAt.contMDiffAt
      refine h2.congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds (show 1 - ε < τ by linarith)] with s hs
      have hs' : 1 - ε < s := hs
      rcases le_or_gt 1 s with h4 | h4
      · rw [hδ1 s h4, (hg _ (by linarith)).2]
      · rw [hgE _ (by linarith) (by linarith), ← theta_one_sub, sub_sub_cancel]
    · have h2 := cdiff_of_sol h𝓛 (hsol _ (theta_mem_Ioo ⟨h0, h1⟩))
        ((Complex.ofRealCLM.contDiff.mul contDiff_const).contDiffAt)
      exact ContMDiffAt.comp (I' := 𝓘(ℝ)) τ (g := γ) (f := θ) h2
        theta_contDiff.contDiffAt.contMDiffAt
  refine ⟨⟨hsm, by rw [hδ0 0 le_rfl]; exact hγ.left, by rw [hδ1 1 le_rfl]; exact hγ.right⟩, ?_⟩
  -- the velocity
  have hconst : ∀ (y : S₀) (τ : ℝ), pathVelocity α (fun _ => y) τ = 0 := fun y τ => by
    have h1 : pathVelocity α ((fun _ : ℝ => y) ∘ fun _ => (0 : ℝ)) τ = _ :=
      velocity_comp α (γ := fun _ : ℝ => y) (σ := fun _ => (0 : ℝ)) (s' := 0)
        mdifferentiableAt_const (hasDerivAt_const _ _)
    rw [zero_smul] at h1
    exact h1
  have hden : ∀ τ ∈ ({0, 1} : Set ℝ)ᶜ, pathVelocity α δ τ = deriv θ τ • c := by
    intro τ hτ
    simp only [mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or] at hτ
    rcases lt_or_gt_of_ne hτ.1 with h0 | h0
    · have e1 : δ =ᶠ[𝓝 τ] fun _ => γ 0 := by
        filter_upwards [Iio_mem_nhds h0] with s hs using hδ0 s (le_of_lt hs)
      have e2 : θ =ᶠ[𝓝 τ] fun _ => 0 := by
        filter_upwards [Iio_mem_nhds h0] with s hs using
          Real.smoothTransition.zero_of_nonpos (le_of_lt hs)
      rw [pathVelocity_congr α e1, hconst, e2.deriv_eq, deriv_const, zero_smul]
    rcases lt_or_gt_of_ne hτ.2 with h1 | h1
    · obtain ⟨h2, h3⟩ := vel_of_sol h𝓛 (hsol _ (theta_mem_Ioo ⟨h0, h1⟩))
      show pathVelocity α (γ ∘ θ) τ = _
      rw [velocity_comp α h2 (theta_hasDerivAt τ), h3]
    · have e1 : δ =ᶠ[𝓝 τ] fun _ => γ 1 := by
        filter_upwards [Ioi_mem_nhds h1] with s hs using hδ1 s (le_of_lt hs)
      have e2 : θ =ᶠ[𝓝 τ] fun _ => 1 := by
        filter_upwards [Ioi_mem_nhds h1] with s hs using
          Real.smoothTransition.one_of_one_le (le_of_lt hs)
      rw [pathVelocity_congr α e1, hconst, e2.deriv_eq, deriv_const, zero_smul]
  have hcont : Continuous fun τ => pathVelocity α δ τ := continuous_pathVelocity α hsm
  have hcont' : Continuous fun τ => deriv θ τ • c :=
    (theta_contDiff.continuous_deriv le_rfl).smul continuous_const
  have hdense : Dense ({0, 1} : Set ℝ)ᶜ := (Set.toFinite _).countable.dense_compl ℝ
  exact fun τ => congrFun (hcont.ext_on hdense hcont' hden) τ

/-- **two saddle connections with the same holonomy that meet are equal** -/
theorem eqOn_of_meet {γ γ' : ℝ → S₀} {c : ℂ} (hγ : IsSaddleConnection α γ c)
    (hγ' : IsSaddleConnection α γ' c) {t t' : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1)
    (ht' : t' ∈ Ioo (0 : ℝ) 1) (h : γ t = γ' t') : EqOn γ γ' (Icc 0 1) := by
  obtain ⟨𝓛, h𝓛⟩ := exists_natural α
  -- not a proper translate
  have key : ∀ {γ γ' : ℝ → S₀} {t t' : ℝ}, IsSaddleConnection α γ c → IsSaddleConnection α γ' c →
      t ∈ Ioo (0 : ℝ) 1 → t' ∈ Ioo (0 : ℝ) 1 → γ t = γ' t' → ¬ t < t' := by
    intro γ γ' t t' hγ hγ' ht ht' h hlt
    set d := t' - t with hd
    have hd0 : 0 < d := sub_pos.2 hlt
    have hd1 : d < 1 := by linarith [ht.1, ht'.2]
    have h1 : EqOn γ (fun s => γ' (s + d)) (Ioo 0 (1 - d)) := by
      refine Sol.eqOn' (𝓛 := 𝓛) isPreconnected_Ioo (-(d * c))
        (Φ := fun s : ℝ => (s : ℂ) * c) (Φ₂ := fun s : ℝ => ((s + d : ℝ) : ℂ) * c) (s₀ := t)
        (fun s hs => sol_of_saddle h𝓛 hγ ⟨hs.1, by linarith [hs.2]⟩) (fun s hs => ?_)
        (fun s => by push_cast; ring) ⟨ht.1, by linarith [ht'.2]⟩ (by
          show γ t = γ' (t + d)
          rw [h, hd, add_sub_cancel])
      exact Sol.comp (g := fun s : ℝ => s + d) (t' := s) (sol_of_saddle h𝓛 hγ'
        ⟨by linarith [hs.1], by linarith [hs.2]⟩) (by fun_prop)
    have h1d : (1 - d) ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
    have a1 : Tendsto γ (𝓝[<] (1 - d)) (𝓝 (γ (1 - d))) :=
      (hγ.mdifferentiableAt _ h1d).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have a2 : Tendsto (fun s => γ' (s + d)) (𝓝[<] (1 - d)) (𝓝 (γ' 1)) := by
      have b1 := hγ'.continuousOn 1 ⟨zero_le_one, le_rfl⟩
      refine b1.tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
      · have : ContinuousAt (fun s : ℝ => s + d) (1 - d) := by fun_prop
        have := this.tendsto
        rw [sub_add_cancel] at this
        exact this.mono_left nhdsWithin_le_nhds
      · filter_upwards [Ioo_mem_nhdsLT h1d.1] with s hs
        exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have a3 : γ (1 - d) = γ' 1 := tendsto_nhds_unique a1 (a2.congr' (by
      filter_upwards [Ioo_mem_nhdsLT h1d.1] with s hs using (h1 hs).symm))
    exact hγ.interior _ h1d (a3 ▸ hγ'.right)
  have htt : t = t' := le_antisymm (not_lt.1 (key hγ' hγ ht' ht h.symm)) (not_lt.1
    (key hγ hγ' ht ht' h))
  subst htt
  have h1 : EqOn γ γ' (Ioo 0 1) := Sol.eqOn (𝓛 := 𝓛) isPreconnected_Ioo
    (fun s hs => sol_of_saddle h𝓛 hγ hs) (fun s hs => sol_of_saddle h𝓛 hγ' hs) ht h
  refine h1.of_subset_closure hγ.continuousOn hγ'.continuousOn Ioo_subset_Icc_self ?_
  rw [closure_Ioo zero_ne_one]

/-! ### The elements of `Saddle α` -/

/-- (D) the segment `γ` with holonomy `v` runs along the saddle connection `c`, in one of the two
directions -/
structure Parametrizes (c : Saddle α) (γ : ℝ → S₀) (v : ℂ) : Prop where
  saddle : IsSaddleConnection α γ v
  vec : c.vec = v ∨ c.vec = -v
  seg : c.seg = γ '' Ioo (0 : ℝ) 1

lemma exists_param (c : Saddle α) : ∃ γ, Parametrizes c γ c.vec := by
  obtain ⟨γ, h1, h2⟩ := c.exists_param
  exact ⟨γ, h1, Or.inl rfl, h2⟩

lemma image_reverse (γ : ℝ → S₀) : (fun t => γ (1 - t)) '' Ioo (0 : ℝ) 1 = γ '' Ioo (0 : ℝ) 1 := by
  ext x
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact ⟨1 - t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, rfl⟩
  · rintro ⟨t, ht, rfl⟩
    exact ⟨1 - t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, by simp⟩

lemma exists_saddle {γ : ℝ → S₀} {v : ℂ} (h : IsSaddleConnection α γ v) :
    ∃ c : Saddle α, Parametrizes c γ v := by
  rcases pos_or h.ne_zero with hv | hv
  · exact ⟨⟨(v, γ '' Ioo 0 1), hv, γ, h, rfl⟩, h, Or.inl rfl, rfl⟩
  · exact ⟨⟨(-v, γ '' Ioo 0 1), hv, _, reverse_saddle h, (image_reverse γ).symm⟩, h, Or.inr rfl,
      rfl⟩

lemma Parametrizes.reverse {c : Saddle α} {γ : ℝ → S₀} {v : ℂ} (h : Parametrizes c γ v) :
    Parametrizes c (fun t => γ (1 - t)) (-v) :=
  ⟨reverse_saddle h.saddle, by rw [neg_neg]; exact h.vec.symm, by rw [image_reverse]; exact h.seg⟩

lemma Parametrizes.norm {c : Saddle α} {γ : ℝ → S₀} {v : ℂ} (h : Parametrizes c γ v) :
    ‖c.vec‖ = ‖v‖ := by
  rcases h.vec with h | h <;> rw [h]; rw [norm_neg]

/-- parametrizations with the same holonomy that meet run along the same saddle connection -/
lemma Parametrizes.eq_of_meet {c c' : Saddle α} {γ γ' : ℝ → S₀} {v : ℂ} (h : Parametrizes c γ v)
    (h' : Parametrizes c' γ' v) {t t' : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) (ht' : t' ∈ Ioo (0 : ℝ) 1)
    (e : γ t = γ' t') : c = c' := by
  have h1 := eqOn_of_meet h.saddle h'.saddle ht ht' e
  refine Saddle.ext ?_ ?_
  · rcases h.vec with a | a <;> rcases h'.vec with b | b
    · rw [a, b]
    · exact absurd (b ▸ c'.pos) (not_pos_neg (a ▸ c.pos))
    · exact absurd (a ▸ c.pos) (not_pos_neg (b ▸ c'.pos))
    · rw [a, b]
  · rw [h.seg, h'.seg]
    exact image_congr fun t ht => h1 ⟨ht.1.le, ht.2.le⟩

/-- two parametrizations of one saddle connection with the same holonomy are equal -/
lemma Parametrizes.eqOn {c : Saddle α} {γ γ' : ℝ → S₀} {v : ℂ} (h : Parametrizes c γ v)
    (h' : Parametrizes c γ' v) : EqOn γ γ' (Icc 0 1) := by
  have h1 : γ (1 / 2) ∈ c.seg := by
    rw [h.seg]; exact mem_image_of_mem _ ⟨by norm_num, by norm_num⟩
  rw [h'.seg] at h1
  obtain ⟨t, ht, e⟩ := h1
  exact eqOn_of_meet h.saddle h'.saddle ⟨by norm_num, by norm_num⟩ ht e.symm

/-! ### Equivalent structures -/

lemma saddle_affine {f : S₀ ≃ₜ S₀} (h : IsAffineHomeo α β 1 f) {γ : ℝ → S₀} {v : ℂ}
    (hγ : IsSaddleConnection α γ v) : IsSaddleConnection β (f ∘ γ) v := by
  have h1 := hγ.affine h (by simp)
  convert h1 using 1
  apply Complex.ext <;> simp

/-- the saddle connections of equivalent structures correspond -/
lemma exists_sad_equiv (h : α.IsMarkedDiffeoEquiv β) :
    ∃ e : Saddle β ≃ Saddle α, ∀ c, c.vec = (e c).vec := by
  obtain ⟨f, hf⟩ := IsAffineHomeo.of_markedDiffeo h
  have hf' : IsAffineHomeo β α 1 f.symm := by simpa using hf.symm (by simp)
  have key : ∀ (α β : TranslationStructure S₀ p₀ κ) (f : S₀ ≃ₜ S₀), IsAffineHomeo α β 1 f →
      ∀ c : Saddle α, ∃ c' : Saddle β, c'.vec = c.vec ∧ c'.seg = f '' c.seg := by
    intro α β f h c
    obtain ⟨γ, h1, h2⟩ := c.exists_param
    exact ⟨⟨(c.vec, f '' c.seg), c.pos, f ∘ γ, saddle_affine h h1, by rw [h2, image_comp]⟩, rfl,
      rfl⟩
  choose F hF1 hF2 using key α β f hf
  choose G hG1 hG2 using key β α f.symm hf'
  refine ⟨⟨G, F, fun c => Saddle.ext ?_ ?_, fun c => Saddle.ext ?_ ?_⟩, fun c => (hG1 c).symm⟩
  · rw [hF1, hG1]
  · rw [hF2, hG2, ← image_comp]; simp
  · rw [hG1, hF1]
  · rw [hG2, hF2, ← image_comp]; simp

end Surface

end SaddleLimits
end Sat18Cnt
end RationalBilliards
