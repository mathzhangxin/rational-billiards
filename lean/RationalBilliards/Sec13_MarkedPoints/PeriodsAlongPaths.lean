/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec13_MarkedPoints.SaddlesAndCovers

/-!
# Section 13: periods along close paths

* `continuous_pathVelocity`: the velocity of a `C¹` path is continuous;
* `period_close`: if `C¹` paths `δ n` converge uniformly to `δ₀` and have the ends of `δ₀`, then for
  large `n` they have the period of `δ₀`, for every sequence of structures on the surface (the
  structures may change with `n`; the paths may pass through marked points).

This replaces "for each fixed monodromy the cover varies continuously" (tex 5194–5198) and is used
for the finite fibres of the quotient map.
-/

open Set Filter Topology Metric MeasureTheory Dynamics
open scoped ENNReal Manifold

namespace RationalBilliards
namespace Sec13

open Sat11Top Sat12Com Cx Sat13

set_option linter.unusedSectionVars false

variable {S₀ : Type} [TopologicalSpace S₀] [T2Space S₀] [CompactSpace S₀] [ConnectedSpace S₀]
  [bc : ChartedSpace ℂ S₀] [IsManifold 𝓘(ℝ, ℂ) ((⊤ : ℕ∞) : WithTop ℕ∞) S₀] {m : ℕ}
  {p₀ : Fin m → S₀} {κ : Fin m → ℕ}

/-- the velocity of a `C¹` path is continuous -/
lemma continuous_pathVelocity (α : TranslationStructure S₀ p₀ κ) {γ : ℝ → S₀}
    (hγ : ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) 1 γ) : Continuous (pathVelocity α γ) := by
  refine continuous_iff_continuousAt.2 fun t => ?_
  obtain ⟨f, hf, hfp⟩ := exists_c1_prim α (γ t)
  have h1 : ContDiffAt ℝ 1 (fun s => f (γ s)) t := contMDiffAt_iff_contDiffAt.1 (hf.comp t (hγ t))
  have h2 : ContinuousAt (deriv fun s => f (γ s)) t :=
    (h1.continuousAt_fderiv one_ne_zero).clm_apply continuousAt_const
  refine h2.congr ?_
  filter_upwards [hγ.continuous.continuousAt.eventually hfp] with s hs
  exact (hasDerivAt_prim hs (hγ.mdifferentiable one_ne_zero s)).deriv

/-- primitives of all structures on one neighbourhood of a point -/
lemma exists_prims (x : S₀) : ∃ O : Set S₀, IsOpen O ∧ x ∈ O ∧
    ∀ α : TranslationStructure S₀ p₀ κ, ∃ P : S₀ → ℂ, ∀ y ∈ O, IsPrimAt α P y := by
  set c := chartAt ℂ x with hcd
  have hc : c ∈ atlas ℂ S₀ := chart_mem_atlas ℂ _
  have hx : x ∈ c.source := mem_chart_source ℂ _
  obtain ⟨R, hR, hb⟩ := Metric.nhds_basis_closedBall.mem_iff.1
    (c.open_target.mem_nhds (c.map_source hx))
  refine ⟨c.source ∩ c ⁻¹' ball (c x) R, c.isOpen_inter_preimage isOpen_ball,
    ⟨hx, mem_ball_self (x := c x) hR⟩, fun α => ?_⟩
  obtain ⟨Φ, -, hΦ⟩ := exists_dev α hc hR hb
  exact ⟨fun y => Φ (c y), fun y hy => isPrimAt_dev hc hy.1 (hΦ _ hy.2)⟩

/-- two primitives differ by a constant near each common point, on a neighbourhood that does not
depend on the structure -/
lemma exists_diff_const {O₁ O₂ : Set S₀} (h₁ : IsOpen O₁) (h₂ : IsOpen O₂) {x : S₀} (hx₁ : x ∈ O₁)
    (hx₂ : x ∈ O₂) : ∃ W ∈ 𝓝 x, ∀ (α : TranslationStructure S₀ p₀ κ) (P₁ P₂ : S₀ → ℂ),
      (∀ y ∈ O₁, IsPrimAt α P₁ y) → (∀ y ∈ O₂, IsPrimAt α P₂ y) →
        ∀ y ∈ W, P₁ y - P₂ y = P₁ x - P₂ x := by
  set c := chartAt ℂ x with hcd
  have hc : c ∈ atlas ℂ S₀ := chart_mem_atlas ℂ _
  have hx : x ∈ c.source := mem_chart_source ℂ _
  have hsy : Tendsto c.symm (𝓝 (c x)) (𝓝 x) := by
    have := (c.continuousAt_symm (c.map_source hx)).tendsto
    rwa [c.left_inv hx] at this
  obtain ⟨r, hr, hb⟩ := Metric.eventually_nhds_iff_ball.1
    ((c.open_target.eventually_mem (c.map_source hx)).and
      ((hsy.eventually (h₁.mem_nhds hx₁)).and (hsy.eventually (h₂.mem_nhds hx₂))))
  refine ⟨c.source ∩ c ⁻¹' ball (c x) r, (c.isOpen_inter_preimage isOpen_ball).mem_nhds
    ⟨hx, mem_ball_self (x := c x) hr⟩, fun α P₁ P₂ hP₁ hP₂ y hy => ?_⟩
  have hd : ∀ z ∈ ball (c x) r, HasFDerivAt (fun z => P₁ (c.symm z) - P₂ (c.symm z))
      (0 : ℂ →L[ℝ] ℂ) z := fun z hz => by
    obtain ⟨L₁, hL₁, e₁⟩ := hP₁ _ (hb z hz).2.1
    obtain ⟨L₂, hL₂, e₂⟩ := hP₂ _ (hb z hz).2.2
    have d := ((contMDiffAt_cs hc (hb z hz).1).mdifferentiableAt one_ne_zero).hasMFDerivAt
    let D : ℂ →L[ℝ] ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) c.symm z
    let M₁ : ℂ →L[ℝ] ℂ := L₁
    let M₂ : ℂ →L[ℝ] ℂ := L₂
    have d₁ : HasFDerivAt (fun z => P₁ (c.symm z)) (M₁.comp D) z :=
      (HasMFDerivAt.comp z hL₁ d).hasFDerivAt
    have d₂ : HasFDerivAt (fun z => P₂ (c.symm z)) (M₂.comp D) z :=
      (HasMFDerivAt.comp z hL₂ d).hasFDerivAt
    refine (d₁.sub d₂).congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
    have e : M₁ (D v) = M₂ (D v) := (e₁ _).trans (e₂ _).symm
    change M₁ (D v) - M₂ (D v) = 0
    rw [e, sub_self]
  have h3 := isOpen_ball.is_const_of_fderiv_eq_zero (convex_ball _ r).isPreconnected
    (fun z hz => (hd z hz).differentiableAt.differentiableWithinAt)
    (fun z hz => (hd z hz).fderiv) hy.2 (mem_ball_self hr)
  simpa only [c.left_inv hx, c.left_inv hy.1] using h3

/-- the integral of the velocity along a piece of a path on which there is a primitive -/
lemma integral_velocity {α : TranslationStructure S₀ p₀ κ} {γ : ℝ → S₀}
    (hγ : ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) 1 γ) {P : S₀ → ℂ} {s t : ℝ} (hst : s ≤ t)
    (hP : ∀ u ∈ Icc s t, IsPrimAt α P (γ u)) :
    ∫ u in s..t, pathVelocity α γ u = P (γ t) - P (γ s) := by
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun u => P (γ u)) (fun u hu => ?_)
    ((continuous_pathVelocity α hγ).intervalIntegrable _ _)
  rw [uIcc_of_le hst] at hu
  exact hasDerivAt_prim (hP u hu) (hγ.mdifferentiable one_ne_zero u)

/-- **close paths with the same ends have the same period**, for all structures at once -/
theorem period_close {l : Filter ℕ} {a : ℕ → TranslationStructure S₀ p₀ κ} {δ : ℕ → ℝ → S₀}
    {δ₀ : ℝ → S₀} (hδ : ∀ n, ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) 1 (δ n)) (hδ₀ : ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) 1 δ₀)
    (hlim : CConv l δ δ₀) (h0 : ∀ n, δ n 0 = δ₀ 0) (h1 : ∀ n, δ n 1 = δ₀ 1) :
    ∀ᶠ n in l, (a n).pathPeriod (δ n) = (a n).pathPeriod δ₀ := by
  choose O hOo hxO hO using exists_prims (p₀ := p₀) (κ := κ)
  choose P hP using hO
  -- the cover of the interval
  have hI : ∀ s : Icc (0 : ℝ) 1, ∃ I : Set ℝ, IsOpen I ∧ (s : ℝ) ∈ I ∧ ∀ᶠ n in l, ∀ t ∈ I,
      δ n t ∈ O (δ₀ s) ∧ δ₀ t ∈ O (δ₀ s) := fun s => by
    obtain ⟨V, hV, hn⟩ := hlim.near (s : ℝ) ((hOo (δ₀ s)).mem_nhds (hxO _))
    have h2 : δ₀ ⁻¹' O (δ₀ s) ∈ 𝓝 (s : ℝ) :=
      hδ₀.continuous.continuousAt.preimage_mem_nhds ((hOo (δ₀ s)).mem_nhds (hxO _))
    obtain ⟨I, hIs, hIo, hsI⟩ := _root_.mem_nhds_iff.1 (inter_mem hV h2)
    exact ⟨I, hIo, hsI, hn.mono fun n hn t ht => ⟨hn t (hIs ht).1, (hIs ht).2⟩⟩
  choose I hIo hsI hIn using hI
  obtain ⟨t, ht0, htm, ⟨M, hM⟩, hts⟩ := exists_monotone_Icc_subset_open_cover_Icc zero_le_one
    (c := fun s : Icc (0 : ℝ) 1 => (Subtype.val ⁻¹' I s : Set (Icc (0 : ℝ) 1)))
    (fun s => (hIo s).preimage continuous_subtypeVal)
    (fun s _ => mem_iUnion.2 ⟨s, hsI s⟩)
  choose i hi using hts
  have hpiece : ∀ k, ∀ u ∈ Icc (t k : ℝ) (t (k + 1)), u ∈ I (i k) := fun k u hu => by
    have hu' : u ∈ Icc (0 : ℝ) 1 := ⟨(t k).2.1.trans hu.1, hu.2.trans (t (k + 1)).2.2⟩
    exact hi k (a := ⟨u, hu'⟩) ⟨hu.1, hu.2⟩
  -- the joints
  have hjoint : ∀ k, ∀ᶠ n in l,
      P (δ₀ (i k)) (a n) (δ n (t (k + 1))) - P (δ₀ (i k)) (a n) (δ₀ (t (k + 1))) =
      P (δ₀ (i (k + 1))) (a n) (δ n (t (k + 1))) -
        P (δ₀ (i (k + 1))) (a n) (δ₀ (t (k + 1))) := fun k => by
    rcases l.eq_or_neBot with rfl | hne
    · exact eventually_bot
    obtain ⟨n₁, hn₁⟩ := (hIn (i k)).exists
    obtain ⟨n₂, hn₂⟩ := (hIn (i (k + 1))).exists
    have hle : ∀ k, (t k : ℝ) ≤ t (k + 1) := fun k => htm (Nat.le_succ k)
    obtain ⟨W, hW, hWc⟩ := exists_diff_const (p₀ := p₀) (κ := κ) (hOo (δ₀ (i k)))
      (hOo (δ₀ (i (k + 1)))) (hn₁ _ (hpiece k _ (right_mem_Icc.2 (hle k)))).2
      (hn₂ _ (hpiece (k + 1) _ (left_mem_Icc.2 (hle (k + 1))))).2
    filter_upwards [(hlim.pointwise (t (k + 1) : ℝ)).eventually hW] with n hn
    have := hWc (a n) _ _ (hP (δ₀ (i k)) (a n)) (hP (δ₀ (i (k + 1))) (a n)) _ hn
    linear_combination this
  filter_upwards [(Filter.eventually_all_finset (Finset.range (M + 1))).2 fun k _ => hjoint k,
    (Filter.eventually_all_finset (Finset.range (M + 1))).2 fun k _ => hIn (i k)] with n e1 e2
  have hle : ∀ k, (t k : ℝ) ≤ t (k + 1) := fun k => htm (Nat.le_succ k)
  have key : ∀ k ≤ M, (∫ u in (0 : ℝ)..t k, pathVelocity (a n) (δ n) u) -
      ∫ u in (0 : ℝ)..t k, pathVelocity (a n) δ₀ u =
        P (δ₀ (i k)) (a n) (δ n (t k)) - P (δ₀ (i k)) (a n) (δ₀ (t k)) := by
    intro k
    induction k with
    | zero =>
      intro _
      have h2 : ((t 0 : Icc (0 : ℝ) 1) : ℝ) = 0 := by rw [ht0]
      rw [h2, h0]; simp
    | succ k ih =>
      intro hk
      have hkM : k ∈ Finset.range (M + 1) := Finset.mem_range.2 (by omega)
      have j1 := integral_velocity (α := a n) (hδ n) (P := P (δ₀ (i k)) (a n)) (hle k)
        fun u hu => hP _ _ _ (e2 k hkM u (hpiece k u hu)).1
      have j2 := integral_velocity (α := a n) hδ₀ (P := P (δ₀ (i k)) (a n)) (hle k)
        fun u hu => hP _ _ _ (e2 k hkM u (hpiece k u hu)).2
      have c1 := continuous_pathVelocity (a n) (hδ n)
      have c2 := continuous_pathVelocity (a n) hδ₀
      rw [← intervalIntegral.integral_add_adjacent_intervals (c1.intervalIntegrable 0 (t k))
        (c1.intervalIntegrable (t k) (t (k + 1))),
        ← intervalIntegral.integral_add_adjacent_intervals (c2.intervalIntegrable 0 (t k))
        (c2.intervalIntegrable (t k) (t (k + 1))), j1, j2]
      linear_combination ih (by omega) + e1 k hkM
  have h2 := key M le_rfl
  have h3 : ((t M : Icc (0 : ℝ) 1) : ℝ) = 1 := by rw [hM M le_rfl]
  rw [h3, h1, sub_self] at h2
  exact sub_eq_zero.1 h2

end Sec13
end RationalBilliards
