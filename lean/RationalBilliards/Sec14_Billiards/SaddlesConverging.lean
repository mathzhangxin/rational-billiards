/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec14_Billiards.SaddlesNearMarkedPoints
import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# Limits of saddle connections of bounded length

For the step "Continuity" of the count of saddle connections (the analogue of tex 5354–5405, with
cylinders replaced by saddle connections).  Structures `a n → a₀` on one surface, saddle connections
`γ n` of `a n` with holonomies `v n → v₀`, and the arcs `γ n ∘ θ` converge to a path `γ₀`
(`ArcLimit`).

* `ArcLimit.sol`: off the marked points `γ₀` is straight for `a₀`, with velocity `v₀`;
* `ArcLimit.exists_saddle`: if `γ₀` meets no marked point in the interior, it is a saddle connection
  of `a₀`;
* `ArcLimit.degenerate`: if `γ₀` meets a marked point `p` in the interior, there are two fixed arcs
  `δ, δ'` between marked points such that the determinant of their periods for `a n` is not zero and
  tends to zero.  The arcs are the two parts of `γ n`, moved near `p` so that they end in `p`.
  Their periods are `t v n - u n` and `(1 - t) v n + u n`, where `u n` is the displacement from `p`
  to `γ n`; if `u n` were parallel to `v n`, the segment `γ n` itself would pass through `p`;
* `eventually_unique`: two sequences of saddle connections whose arcs converge to one saddle
  connection agree eventually.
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

/-- the primitive along a piece of a saddle connection -/
lemma prim_along {α : TranslationStructure S₀ p₀ κ} {γ : ℝ → S₀} {v : ℂ}
    (hγ : IsSaddleConnection α γ v) {O : Set S₀} {P : S₀ → ℂ} (hP : ∀ y ∈ O, IsPrimAt α P y)
    {J : Set ℝ} (hJ : J.OrdConnected) (hO : ∀ τ ∈ J, γ (θ τ) ∈ O) {s t : ℝ} (hs : s ∈ J)
    (ht : t ∈ J) : P (γ (θ t)) - P (γ (θ s)) = ((θ t - θ s : ℝ) : ℂ) * v := by
  obtain ⟨h1, h2⟩ := isArc_of_saddle hγ
  have key : ∀ s ∈ J, ∀ t ∈ J, s ≤ t →
      P (γ (θ t)) - P (γ (θ s)) = ((θ t - θ s : ℝ) : ℂ) * v := fun s hs t ht hst => by
    have h3 := integral_velocity (α := α) h1.smooth (P := P) hst
      fun u hu => hP _ (hO u (hJ.out hs ht hu))
    rw [← h3, ← theta_integral]
    exact intervalIntegral.integral_congr fun u _ => h2 u
  rcases le_total s t with h | h
  · exact key s hs t ht h
  · have := key t ht s hs h
    push_cast at this ⊢
    linear_combination -this

/-- (D) saddle connections `γ n` of `a n` along the filter `l`, with holonomies that converge to
`v₀` and arcs that converge to `γ₀` -/
structure ArcLimit (a : ℕ → TranslationStructure S₀ p₀ κ) (l : Filter ℕ) (γ : ℕ → ℝ → S₀)
    (v : ℕ → ℂ) (γ₀ : ℝ → S₀) (v₀ : ℂ) : Prop where
  saddle : ∀ᶠ n in l, IsSaddleConnection (a n) (γ n) (v n)
  vec : Tendsto v l (𝓝 v₀)
  ne : v₀ ≠ 0
  lim : CConv l (fun n τ => γ n (θ τ)) γ₀

/-- **saddle connections of bounded length converge along an ultrafilter** -/
theorem exists_arcLimit (h : Conv a a₀) (l : Ultrafilter ℕ) (hl : (l : Filter ℕ) ≤ atTop) {η : ℝ}
    (hη : 0 < η) (hth : ∀ᶠ n in atTop, Thick (a n) η) {B : ℝ} {γ : ℕ → ℝ → S₀} {v : ℕ → ℂ}
    (hγ : ∀ᶠ n in l, IsSaddleConnection (a n) (γ n) (v n) ∧ ‖v n‖ ≤ B) :
    ∃ γ₀ v₀, ArcLimit a l γ v γ₀ v₀ ∧ ‖v₀‖ ≤ B := by
  obtain ⟨v₀, hB, hv₀⟩ := (isCompact_closedBall (0 : ℂ) B).ultrafilter_le_nhds (l.map v)
    (le_principal_iff.2 (hγ.mono fun n hn => mem_closedBall_zero_iff.2 hn.2))
  have hv : Tendsto v l (𝓝 v₀) := hv₀
  have hB0 : 0 ≤ B := by
    obtain ⟨n, hn⟩ := hγ.exists
    exact (norm_nonneg _).trans hn.2
  obtain ⟨C, hC0, hC⟩ := exists_theta_bound
  obtain ⟨γ₀, hγ₀⟩ := h.exists_limit l hl (V := C * B) (by positivity) (γ := fun n τ => γ n (θ τ))
    (by
      filter_upwards [hγ] with n ⟨h1, h2⟩
      obtain ⟨h3, h4⟩ := isArc_of_saddle h1
      refine ⟨h3.smooth, fun t => ?_⟩
      rw [h4, norm_smul, Real.norm_eq_abs]
      exact mul_le_mul (hC t) h2 (norm_nonneg _) hC0)
  refine ⟨γ₀, v₀, ⟨hγ.mono fun n hn => hn.1, hv, ?_, hγ₀⟩, mem_closedBall_zero_iff.1 hB⟩
  refine norm_pos_iff.1 (hη.trans_le (ge_of_tendsto hv.norm ?_))
  filter_upwards [hγ, hl hth] with n h1 h2 using h2 _ ⟨_, _, h1.1, rfl⟩

namespace ArcLimit

variable {l : Filter ℕ} {γ : ℕ → ℝ → S₀} {v : ℕ → ℂ} {γ₀ : ℝ → S₀} {v₀ : ℂ}

lemma continuous [l.NeBot] (H : ArcLimit a l γ v γ₀ v₀) : Continuous γ₀ := H.lim.continuous

/-- the limit depends on the time through the change of time only -/
lemma congr_theta [l.NeBot] (H : ArcLimit a l γ v γ₀ v₀) {τ τ' : ℝ} (h : θ τ = θ τ') :
    γ₀ τ = γ₀ τ' := by
  refine tendsto_nhds_unique (H.lim.pointwise τ) ((H.lim.pointwise τ').congr fun n => ?_)
  rw [h]

lemma end_mem [l.NeBot] (H : ArcLimit a l γ v γ₀ v₀) : γ₀ 0 ∈ range p₀ ∧ γ₀ 1 ∈ range p₀ := by
  constructor
  · refine (finite_range p₀).isClosed.mem_of_tendsto (H.lim.pointwise 0) ?_
    filter_upwards [H.saddle] with n hn
    rw [Real.smoothTransition.zero]; exact hn.left
  · refine (finite_range p₀).isClosed.mem_of_tendsto (H.lim.pointwise 1) ?_
    filter_upwards [H.saddle] with n hn
    rw [Real.smoothTransition.one]; exact hn.right

/-- near one time all paths are in a neighbourhood of the limit point -/
lemma exists_window [l.NeBot] (H : ArcLimit a l γ v γ₀ v₀) {O : Set S₀} (hO : IsOpen O) {τ₀ : ℝ}
    (hτ₀ : γ₀ τ₀ ∈ O) : ∃ r > 0, (∀ τ ∈ ball τ₀ r, γ₀ τ ∈ O) ∧
      ∀ᶠ n in l, ∀ τ ∈ ball τ₀ r, γ n (θ τ) ∈ O := by
  obtain ⟨V, hV, hn⟩ := H.lim.near τ₀ (hO.mem_nhds hτ₀)
  obtain ⟨r, hr, hb⟩ := Metric.mem_nhds_iff.1
    (inter_mem hV (H.continuous.continuousAt.preimage_mem_nhds (hO.mem_nhds hτ₀)))
  exact ⟨r, hr, fun τ hτ => (hb hτ).2, hn.mono fun n hn τ hτ => hn τ (hb hτ).1⟩

/-- the primitive of the limit structure along the limit path -/
lemma prim [l.NeBot] (hl : l ≤ atTop) (H : ArcLimit a l γ v γ₀ v₀) {x : S₀} {O : Set S₀}
    {P₀ : S₀ → ℂ} {P : ℕ → S₀ → ℂ} (HP : NearPrims a a₀ x O P₀ P) {τ₀ r : ℝ}
    (h1 : ∀ τ ∈ ball τ₀ r, γ₀ τ ∈ O) (h2 : ∀ᶠ n in l, ∀ τ ∈ ball τ₀ r, γ n (θ τ) ∈ O) {s t : ℝ}
    (hs : s ∈ ball τ₀ r) (ht : t ∈ ball τ₀ r) :
    P₀ (γ₀ t) - P₀ (γ₀ s) = ((θ t - θ s : ℝ) : ℂ) * v₀ := by
  have e1 := (HP.tendsto hl (h1 t ht) (H.lim.pointwise t)).sub
    (HP.tendsto hl (h1 s hs) (H.lim.pointwise s))
  refine tendsto_nhds_unique e1 (((H.vec.const_mul ((θ t - θ s : ℝ) : ℂ))).congr' ?_)
  filter_upwards [H.saddle, h2] with n h3 h4
  exact (prim_along h3 (HP.prim n) (convex_ball τ₀ r).ordConnected h4 hs ht).symm

/-- **off the marked points the limit is straight** -/
theorem sol [l.NeBot] (hl : l ≤ atTop) (h : Conv a a₀) (H : ArcLimit a l γ v γ₀ v₀)
    {𝓛₀ : FlatLoc S₀ (range p₀)} (h𝓛₀ : IsNatural a₀ 𝓛₀) {τ₀ : ℝ} (hreg : γ₀ τ₀ ∉ range p₀) :
    Sol 𝓛₀ γ₀ (fun τ => (θ τ : ℂ) * v₀) τ₀ := by
  obtain ⟨O, P₀, P, HP⟩ := exists_nearPrims h (γ₀ τ₀)
  obtain ⟨r, hr, h1, h2⟩ := H.exists_window HP.isOpen HP.mem
  refine sol_of_prim h𝓛₀ H.continuous.continuousAt hreg (P := P₀)
    (by filter_upwards [HP.isOpen.mem_nhds HP.mem] with y hy using HP.prim₀ y hy) ?_
  filter_upwards [ball_mem_nhds τ₀ hr] with s hs
  rw [H.prim hl HP h1 h2 (mem_ball_self hr) hs]
  push_cast; ring

/-- **a limit that meets no marked point in the interior is a saddle connection** -/
theorem exists_saddle [l.NeBot] (hl : l ≤ atTop) (h : Conv a a₀) (H : ArcLimit a l γ v γ₀ v₀)
    (hreg : ∀ τ ∈ Ioo (0 : ℝ) 1, γ₀ τ ∉ range p₀) :
    ∃ σ, IsSaddleConnection a₀ σ v₀ ∧ ∀ τ, σ (θ τ) = γ₀ τ := by
  obtain ⟨𝓛₀, h𝓛₀⟩ := exists_natural a₀
  have h01 : thetaInv 0 = 0 := by
    have := thetaInv_theta (τ := 0) ⟨le_rfl, zero_le_one⟩
    rwa [Real.smoothTransition.zero] at this
  have h11 : thetaInv 1 = 1 := by
    have := thetaInv_theta (τ := 1) ⟨zero_le_one, le_rfl⟩
    rwa [Real.smoothTransition.one] at this
  refine ⟨fun t => γ₀ (thetaInv t), saddle_of_sol h𝓛₀ H.ne
    (H.continuous.comp_continuousOn continuousOn_thetaInv) ?_ ?_ fun t ht => ?_, fun τ =>
      H.congr_theta (theta_thetaInv (theta_mem τ))⟩
  · show γ₀ (thetaInv 0) ∈ _
    rw [h01]; exact H.end_mem.1
  · show γ₀ (thetaInv 1) ∈ _
    rw [h11]; exact H.end_mem.2
  · have h1 := H.sol hl h h𝓛₀ (hreg _ (thetaInv_mem_Ioo ht))
    have h2 := Sol.comp (g := thetaInv) (t' := t) h1
      (continuousOn_thetaInv.continuousAt (Icc_mem_nhds ht.1 ht.2))
    refine h2.congr_coord 0 ?_
    filter_upwards [Icc_mem_nhds ht.1 ht.2] with s hs
    simp only [Function.comp_apply]
    rw [theta_thetaInv hs, add_zero]

end ArcLimit

/-! ### Saddle connections with one limit agree -/

/-- near a regular point the primitive of `a n` is injective, uniformly in `n` -/
lemma exists_injective_prim (h : Conv a a₀) {x : S₀} (hx : x ∉ range p₀) :
    ∃ O : Set S₀, IsOpen O ∧ x ∈ O ∧ ∃ P : ℕ → S₀ → ℂ, (∀ n, ∀ y ∈ O, IsPrimAt (a n) (P n) y) ∧
      ∀ᶠ n in atTop, InjOn (P n) O := by
  obtain ⟨𝓛₀, h𝓛₀⟩ := exists_natural a₀
  obtain ⟨O, hO, hxO, -, P₀, hP₀, P, hP, hlip⟩ := h.exists_lip hx
  have h1 := prim_sub_const (isPrimAt_natural h𝓛₀ hx) (Q := P₀)
    (by filter_upwards [hO.mem_nhds hxO] with y hy using hP₀ y hy)
  obtain ⟨O', hO', hO'o, hxO'⟩ := eventually_nhds_iff.1
    (h1.and ((hO.eventually_mem hxO).and ((𝓛₀.c x).open_source.eventually_mem (𝓛₀.mem x))))
  refine ⟨O', hO'o, hxO', P, fun n y hy => hP n y (hO' y hy).2.1, ?_⟩
  filter_upwards [hlip (1 / 2) (by norm_num)] with n hn y hy y' hy' e
  obtain ⟨a1, a2, a3⟩ := hO' y hy
  obtain ⟨b1, b2, b3⟩ := hO' y' hy'
  have h2 := hn y a2 y' b2
  have h3 : (P n y - P₀ y) - (P n y' - P₀ y') = -(P₀ y - P₀ y') := by rw [e]; ring
  rw [h3, norm_neg] at h2
  have h4 : P₀ y - P₀ y' = 0 := norm_le_zero_iff.1 (by linarith [norm_nonneg (P₀ y - P₀ y')])
  exact (𝓛₀.c x).injOn a3 b3 (by linear_combination a1 - b1 + h4)

/-- **two sequences of saddle connections with the same limit agree eventually**, if the limit is
regular at the middle -/
theorem eventually_unique {l : Filter ℕ} [l.NeBot] (hl : l ≤ atTop) (h : Conv a a₀)
    {γ γ' : ℕ → ℝ → S₀} {v v' : ℕ → ℂ} {γ₀ : ℝ → S₀} {v₀ v₀' : ℂ} (H : ArcLimit a l γ v γ₀ v₀)
    (H' : ArcLimit a l γ' v' γ₀ v₀') (hreg : γ₀ (1 / 2) ∉ range p₀) :
    ∀ᶠ n in l, v n = v' n ∧ γ n (1 / 2) = γ' n (1 / 2) := by
  have hsm := H.saddle.mono fun n hn => (isArc_of_saddle hn).1.smooth
  have hsm' := H'.saddle.mono fun n hn => (isArc_of_saddle hn).1.smooth
  have hend : ∀ {γ : ℕ → ℝ → S₀} {v : ℕ → ℂ} {v₀ : ℂ}, ArcLimit a l γ v γ₀ v₀ →
      ∀ᶠ n in l, γ n 0 = γ₀ 0 ∧ γ n 1 = γ₀ 1 := by
    intro γ v v₀ H
    have key : ∀ {x : ℕ → S₀} {x₀ : S₀}, Tendsto x l (𝓝 x₀) → (∀ᶠ n in l, x n ∈ range p₀) →
        ∀ᶠ n in l, x n = x₀ := by
      intro x x₀ hx hm
      have h1 : (range p₀ \ {x₀})ᶜ ∈ 𝓝 x₀ :=
        ((finite_range p₀).subset sdiff_subset).isClosed.isOpen_compl.mem_nhds fun h => h.2 rfl
      filter_upwards [hx.eventually h1, hm] with n h2 h3
      by_contra hne
      exact h2 ⟨h3, hne⟩
    have e0 := H.lim.pointwise 0
    have e1 := H.lim.pointwise 1
    simp only [Real.smoothTransition.zero, Real.smoothTransition.one] at e0 e1
    exact (key e0 (H.saddle.mono fun n hn => hn.left)).and
      (key e1 (H.saddle.mono fun n hn => hn.right))
  have h0 : ∀ᶠ n in l, γ n (θ 0) = γ' n (θ 0) := by
    filter_upwards [hend H, hend H'] with n h1 h2
    rw [Real.smoothTransition.zero, h1.1, h2.1]
  have hint : ∀ {γ : ℕ → ℝ → S₀} {v : ℕ → ℂ} {n : ℕ} (T : ℝ), IsSaddleConnection (a n) (γ n) (v n) →
      ∫ u in (0 : ℝ)..T, pathVelocity (a n) (fun τ => γ n (θ τ)) u = (θ T : ℂ) * v n := by
    intro γ v n T hn
    have h1 := theta_integral (v n) 0 T
    rw [Real.smoothTransition.zero, sub_zero] at h1
    rw [← h1]
    exact intervalIntegral.integral_congr fun u _ => (isArc_of_saddle hn).2 u
  -- the holonomies
  obtain ⟨O₁, P₁, Q₁, HP₁⟩ := exists_nearPrims h (γ₀ 1)
  have e1 := path_diff hsm hsm' H.lim H'.lim h0 zero_le_one HP₁.isOpen HP₁.mem HP₁.prim
  obtain ⟨O, hO, hxO, P, hP, hinj⟩ := exists_injective_prim h hreg
  have e2 := path_diff hsm hsm' H.lim H'.lim h0 (by norm_num : (0 : ℝ) ≤ 1 / 2) hO hxO hP
  have n1 := (H.lim.pointwise (1 / 2)).eventually (hO.mem_nhds hxO)
  have n2 := (H'.lim.pointwise (1 / 2)).eventually (hO.mem_nhds hxO)
  filter_upwards [e1, e2, H.saddle, H'.saddle, hend H, hend H', n1, n2, hl hinj]
    with n g1 g2 g3 g4 g5 g6 g7 g8 g9
  rw [hint 1 g3, hint 1 g4, Real.smoothTransition.one, g5.2, g6.2, sub_self] at g1
  have hv : v n = v' n := by push_cast at g1; linear_combination g1
  refine ⟨hv, ?_⟩
  rw [hint _ g3, hint _ g4, hv, sub_self] at g2
  simp only [theta_half] at g2 g7 g8
  exact g9 g7 g8 (sub_eq_zero.1 g2.symm)

end SaddleLimits
end Sat18Cnt
end RationalBilliards
