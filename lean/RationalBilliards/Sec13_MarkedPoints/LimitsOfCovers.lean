/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec13_MarkedPoints.LiftingPaths
import RationalBilliards.Sec13_MarkedPoints.DeckGroupPersists

/-!
# Section 13: a limit of triple covers is a triple cover

Let the structures `a n` converge to `a₀` on one surface and `b n` to `b₀` on another, and let every
`a n` be a cyclic triple cover of `b n`.  Then `a₀` is one of `b₀` (`Conv.triple_limit`): the
projections and the deck transformations converge along an ultrafilter (`exists_limit`,
`Conv.deck_limit`); the limit of the projections has the orbits of the limit group as fibres, since
short paths downstairs move the fibre by little (`IsTripleCover.orbit_dist`).

This is the form in which "Persistence" and the continuity of the quotient (tex 5138–5158) are used
for the orbit closure `M̃`.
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

/-- points whose flat distance to `x` tends to zero converge to `x` -/
lemma Conv.tendsto_of_dR (h : Conv a a₀) {l : Filter ℕ} (hl : l ≤ atTop) {x : S₀} {y : ℕ → S₀}
    {C : ℕ → ℝ} (hC : Tendsto C l (𝓝 0)) (hy : ∀ᶠ n in l, dR (a n) x (y n) ≤ C n) :
    Tendsto y l (𝓝 x) := by
  intro O hO
  obtain ⟨O', hO', δ, hδ, h1⟩ := h.far x hO
  change ∀ᶠ n in l, y n ∈ O
  filter_upwards [h1.filter_mono hl, hy, hC.eventually_lt_const hδ] with n a1 a2 a3
  by_contra hcon
  have h2 := a1 x (mem_of_mem_nhds hO') (y n) hcon
  have h3 := (ENNReal.ofReal_le_iff_le_toReal (flatDist_ne_top (a n) x (y n))).1 h2
  exact absurd (h3.trans a2) (not_le.2 a3)

/-- **short radial paths**: if `s n → p` then, for large `n`, there is a path from `s n` to `p`,
regular in between, whose speed for `b n` is at most `C n → 0` -/
lemma Conv.radial (h : Conv a a₀) {l : Filter ℕ} (hl : l ≤ atTop) {p : S₀} {s : ℕ → S₀}
    (hs : Tendsto s l (𝓝 p)) (hsp : ∀ᶠ n in l, s n ≠ p) :
    ∃ C : ℕ → ℝ, Tendsto C l (𝓝 0) ∧ ∀ᶠ n in l, ∃ γ : ℝ → S₀, Continuous γ ∧ γ 0 = s n ∧
      γ 1 = p ∧ ∀ t ∈ Ioo (0 : ℝ) 1, γ t ∉ range p₀ ∧ MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ, ℂ) γ t ∧
        ‖pathVelocity (a n) γ t‖ ≤ C n := by
  set c := chartAt ℂ p with hcd
  have hc : c ∈ atlas ℂ S₀ := chart_mem_atlas ℂ p
  have hp : p ∈ c.source := mem_chart_source ℂ p
  have hsy : Tendsto c.symm (𝓝 (c p)) (𝓝 p) := by
    have := (c.continuousAt_symm (c.map_source hp)).tendsto
    rwa [c.left_inv hp] at this
  have e1 : ∀ᶠ y in 𝓝 p, y ∉ range p₀ \ {p} :=
    ((finite_range p₀).subset sdiff_subset).isClosed.isOpen_compl.mem_nhds fun hh => hh.2 rfl
  obtain ⟨R, hR, hb⟩ := Metric.nhds_basis_closedBall.mem_iff.1
    ((c.open_target.eventually_mem (c.map_source hp)).and (hsy.eventually e1))
  obtain ⟨M₀, hM₀⟩ := (isCompact_closedBall (c p) R).exists_bound_of_continuousOn
    ((continuousOn_cvL a₀ hc).mono fun z hz => (hb hz).1)
  have hM0 : 0 ≤ M₀ := (norm_nonneg _).trans (hM₀ (c p) (mem_closedBall_self hR.le))
  have hcs : Tendsto (fun n => c (s n)) l (𝓝 (c p)) := (c.continuousAt hp).tendsto.comp hs
  refine ⟨fun n => (M₀ + 1) * ‖c p - c (s n)‖, ?_, ?_⟩
  · have h1 : Tendsto (fun n => ‖c p - c (s n)‖) l (𝓝 0) := by
      have := (tendsto_const_nhds (x := c p)).sub hcs
      rw [sub_self] at this
      simpa using this.norm
    simpa using h1.const_mul (M₀ + 1)
  filter_upwards [hs.eventually (c.open_source.mem_nhds hp), hsp,
    hcs.eventually (closedBall_mem_nhds _ hR),
    (h c hc _ (fun z hz => (hb hz).1) (isCompact_closedBall (c p) R) 1 one_pos).filter_mono hl]
    with n q1 q2 q3 q4
  let u : ℝ → ℝ := fun t => max 0 (min 1 t)
  have huI : ∀ t, u t ∈ Icc (0 : ℝ) 1 := fun t =>
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have huc : Continuous u := by fun_prop
  have hu : ∀ t ∈ Ioo (0 : ℝ) 1, u =ᶠ[𝓝 t] id := fun t ht => by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
    simp only [u, id, min_eq_right hs.2.le, max_eq_right hs.1.le]
  let ζ : ℝ → ℂ := fun t => c (s n) + ((u t : ℝ) : ℂ) * (c p - c (s n))
  have hζb : ∀ t, ζ t ∈ closedBall (c p) R := fun t => by
    have h1 := (convex_closedBall (c p) R) q3 (mem_closedBall_self hR.le)
      (sub_nonneg.2 (huI t).2) (huI t).1 (sub_add_cancel _ _)
    have h2 : ζ t = (1 - u t) • c (s n) + u t • c p := by
      simp only [ζ, Complex.real_smul]; push_cast; ring
    rw [h2]; exact h1
  have hζc : Continuous ζ := by fun_prop
  have hne : c p ≠ c (s n) := fun e => q2 (c.injOn q1 hp e.symm)
  have hd : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt ζ (c p - c (s n)) t := fun t ht => by
    have h1 : HasDerivAt (fun t : ℝ => ((t : ℝ) : ℂ)) 1 t := (hasDerivAt_id t).ofReal_comp
    have h2 := (h1.mul_const (c p - c (s n))).const_add (c (s n))
    rw [one_mul] at h2
    refine h2.congr_of_eventuallyEq ?_
    filter_upwards [hu t ht] with s hs
    simp only [ζ, hs, id]
  refine ⟨fun t => c.symm (ζ t), ?_, ?_, ?_, fun t ht => ?_⟩
  · exact c.continuousOn_symm.comp_continuous hζc fun t => (hb (hζb t)).1
  · have : u 0 = 0 := by simp [u]
    simp [ζ, this, c.left_inv q1]
  · have : u 1 = 1 := by simp [u]
    simp [ζ, this, c.left_inv hp]
  have hzt : ζ t ∈ c.target := (hb (hζb t)).1
  have hut : u t = t := (hu t ht).self_of_nhds
  have hmd : MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ, ℂ) (fun t => c.symm (ζ t)) t :=
    ((contMDiffAt_cs hc hzt).mdifferentiableAt one_ne_zero).comp t
      (hd t ht).differentiableAt.mdifferentiableAt
  refine ⟨fun hm => ?_, hmd, ?_⟩
  · have h1 : c.symm (ζ t) = p := by
      by_contra hcon; exact (hb (hζb t)).2 ⟨hm, hcon⟩
    have h2 : ζ t = c p := by rw [← h1, c.right_inv hzt]
    have h3 : ((1 - t : ℝ) : ℂ) * (c p - c (s n)) = 0 := by
      have h4 : c (s n) + ((t : ℝ) : ℂ) * (c p - c (s n)) = c p := by
        have h5 := h2; simp only [ζ, hut] at h5; exact h5
      push_cast; linear_combination -h4
    rcases mul_eq_zero.1 h3 with h4 | h4
    · exact absurd (Complex.ofReal_eq_zero.1 h4) (sub_pos.2 ht.2).ne'
    · exact hne (sub_eq_zero.1 h4)
  · obtain ⟨w, hw, hv⟩ := velocity_chart (a n) hc hmd (c.map_target hzt)
    have hcz : ∀ t, c (c.symm (ζ t)) = ζ t := fun t => c.right_inv (hb (hζb t)).1
    simp only [hcz] at hw
    rw [hv, hw.unique (hd t ht)]
    simp only [hcz]
    have h1 := q4 (ζ t) (hζb t) (c p - c (s n))
    have h2 := (ContinuousLinearMap.le_opNorm (cvL a₀ c (ζ t)) (c p - c (s n))).trans
      (mul_le_mul_of_nonneg_right (hM₀ _ (hζb t)) (norm_nonneg _))
    have h3 := norm_le_norm_add_norm_sub' (cvL (a n) c (ζ t) (c p - c (s n)))
      (cvL a₀ c (ζ t) (c p - c (s n)))
    linarith

end One

variable {T₀ S₀ : Type} [TopologicalSpace T₀] [T2Space T₀] [CompactSpace T₀] [ConnectedSpace T₀]
  [ChartedSpace ℂ T₀] [IsManifold 𝓘(ℝ, ℂ) ((⊤ : ℕ∞) : WithTop ℕ∞) T₀]
  [TopologicalSpace S₀] [T2Space S₀] [CompactSpace S₀] [ConnectedSpace S₀]
  [ChartedSpace ℂ S₀] [IsManifold 𝓘(ℝ, ℂ) ((⊤ : ℕ∞) : WithTop ℕ∞) S₀] {m : ℕ}
  {q₀ : Fin m → T₀} {p₀ : Fin m → S₀} {κ : Fin m → ℕ}
  {a : ℕ → TranslationStructure T₀ q₀ (upOrder κ)} {a₀ : TranslationStructure T₀ q₀ (upOrder κ)}
  {b : ℕ → TranslationStructure S₀ p₀ κ} {b₀ : TranslationStructure S₀ p₀ κ}
  {π : ℕ → T₀ → S₀} {τ : ℕ → T₀ ≃ₜ T₀}

/-- the fibre over the limit point comes close to `x`: there are points `w n` over `p = lim π_n x`
that converge to `x` -/
lemma Conv.exists_fibre (h : Conv a a₀) (h' : Conv b b₀)
    (hF : ∀ n, IsTripleCover (a n) (b n) (π n) (τ n)) (l : Ultrafilter ℕ)
    (hl : (l : Filter ℕ) ≤ atTop) {x : T₀} {p : S₀}
    (hx : Tendsto (fun n => π n x) l (𝓝 p)) {v : ℕ → T₀} (hv : ∀ n, π n (v n) = p) :
    ∃ w : ℕ → T₀, Tendsto w l (𝓝 x) ∧
      ∀ᶠ n in (l : Filter ℕ), w n = v n ∨ w n = τ n (v n) ∨ w n = τ n (τ n (v n)) := by
  classical
  by_cases hsp : ∀ᶠ n in (l : Filter ℕ), π n x ≠ p
  · obtain ⟨C, hC, hγ⟩ := h'.radial hl hx hsp
    have key : ∀ᶠ n in (l : Filter ℕ), ∃ w', (w' = v n ∨ w' = τ n (v n) ∨ w' = τ n (τ n (v n))) ∧
        dR (a n) x w' ≤ C n := by
      filter_upwards [hγ] with n ⟨γ, g1, g2, g3, g4⟩
      exact (hF n).orbit_dist g1.continuousOn g4 g2.symm (right_mem_Icc.2 zero_le_one)
        ((hv n).trans g3.symm)
    let w : ℕ → T₀ := fun n => if hn : ∃ w', (w' = v n ∨ w' = τ n (v n) ∨ w' = τ n (τ n (v n))) ∧
        dR (a n) x w' ≤ C n then hn.choose else x
    have hw : ∀ᶠ n in (l : Filter ℕ), (w n = v n ∨ w n = τ n (v n) ∨ w n = τ n (τ n (v n))) ∧
        dR (a n) x (w n) ≤ C n := by
      filter_upwards [key] with n hn
      simp only [w, hn, ↓reduceDIte]
      exact hn.choose_spec
    exact ⟨w, h.tendsto_of_dR hl hC (hw.mono fun _ h => h.2), hw.mono fun _ h => h.1⟩
  · have h1 : ∀ᶠ n in (l : Filter ℕ), π n x = p := by
      have := Ultrafilter.eventually_not.2 hsp
      exact this.mono fun n hn => not_not.1 hn
    exact ⟨fun _ => x, tendsto_const_nhds, h1.mono fun n hn =>
      ((hF n).fibre (v n) x).1 ((hv n).trans hn.symm)⟩

/-- **along an ultrafilter, cyclic triple covers converge to a cyclic triple cover** -/
theorem Conv.triple_ultralimit (h : Conv a a₀) (h' : Conv b b₀)
    (hF : ∀ n, IsTripleCover (a n) (b n) (π n) (τ n)) (l : Ultrafilter ℕ)
    (hl : (l : Filter ℕ) ≤ atTop) :
    ∃ π₀ τ₀, IsTripleCover a₀ b₀ π₀ τ₀ ∧ CConv (l : Filter ℕ) π π₀ := by
  obtain ⟨f, hf, hc⟩ := exists_limit h h' (fun n => (hF n).isScale) l hl
  obtain ⟨τ₀, hτ₀, hcτ⟩ := h.deck_limit (fun n => (hF n).deck) l hl
  have hmark : ∀ i, f (q₀ i) = p₀ i := fun i =>
    tendsto_nhds_unique (hc.pointwise (q₀ i))
      (tendsto_const_nhds.congr fun n => ((hF n).map_marked i).symm)
  have hfτ : ∀ x, f (τ₀ x) = f x := fun x =>
    tendsto_nhds_unique ((hc.comp hcτ).pointwise x)
      ((hc.pointwise x).congr fun n => ((hF n).map_deck x).symm)
  -- the fibres
  have hfib : ∀ x y, f x = f y → y = x ∨ y = τ₀ x ∨ y = τ₀ (τ₀ x) := by
    intro x y hxy
    choose v hv using fun n => (hF n).surjective (f x)
    obtain ⟨w, hw, hwv⟩ := h.exists_fibre h' hF l hl (hc.pointwise x) hv
    obtain ⟨w', hw', hwv'⟩ := h.exists_fibre h' hF l hl
      (by rw [hxy]; exact hc.pointwise y) hv
    have hdisj : ∀ᶠ n in (l : Filter ℕ), w' n = w n ∨ w' n = τ n (w n) ∨
        w' n = τ n (τ n (w n)) := by
      filter_upwards [hwv, hwv'] with n e1 e2
      refine ((hF n).fibre (w n) (w' n)).1 ?_
      rw [← ((hF n).fibre (v n) (w n)).2 e1, ← ((hF n).fibre (v n) (w' n)).2 e2]
    have lim : ∀ {F : ℕ → T₀ → T₀} {g : T₀ → T₀}, CConv (l : Filter ℕ) F g →
        Tendsto (fun n => F n (w n)) l (𝓝 (g x)) := fun hF' =>
      (hF' x).comp (tendsto_id.prodMk hw)
    rcases Ultrafilter.eventually_or.1 hdisj with e | e
    · exact Or.inl (tendsto_nhds_unique hw' (hw.congr' (e.mono fun _ h => h.symm)))
    rcases Ultrafilter.eventually_or.1 e with e | e
    · exact Or.inr (Or.inl (tendsto_nhds_unique hw' ((lim hcτ).congr' (e.mono fun _ h => h.symm))))
    · exact Or.inr (Or.inr (tendsto_nhds_unique hw'
        ((lim (hcτ.comp hcτ)).congr' (e.mono fun _ h => h.symm))))
  have hreg : ∀ x, x ∉ range q₀ → f x ∉ range p₀ := by
    rintro x hx ⟨i, hi⟩
    have hq : τ₀ (q₀ i) = q₀ i := hτ₀.aut.map_marked i
    rcases hfib (q₀ i) x ((hmark i).trans hi) with e | e | e
    · exact hx ⟨i, e.symm⟩
    · exact hx ⟨i, by rw [e, hq]⟩
    · exact hx ⟨i, by rw [e, hq, hq]⟩
  have hloc := fun x (hx : x ∉ range q₀) =>
    limit_affine h h' (fun n => (hF n).isScale) hl hf hc (hreg x hx)
  refine ⟨f, τ₀, ⟨hf, fun s => ?_, hmark, hτ₀, fun x y => ⟨hfib x y, ?_⟩,
    fun x hx => hτ₀.free hx, fun x hx => (hloc x hx).1.contMDiffWithinAt, fun x hx v => ?_⟩, hc⟩
  · choose v hv using fun n => (hF n).surjective s
    obtain ⟨x, -, hx⟩ := isCompact_univ.ultrafilter_le_nhds (l.map v) (by simp)
    refine ⟨x, tendsto_nhds_unique ((hc x).comp (tendsto_id.prodMk hx)) ?_⟩
    exact tendsto_const_nhds.congr fun n => (hv n).symm
  · rintro (rfl | rfl | rfl)
    · rfl
    · exact (hfτ x).symm
    · rw [hfτ, hfτ]
  · have h1 := (hloc x hx).2 v
    refine funext fun i => ?_
    fin_cases i
    · exact (congrArg Complex.re h1).trans (Complex.re_ofReal_mul _ _)
    · exact (congrArg Complex.im h1).trans (Complex.im_ofReal_mul _ _)

/-- **a limit of cyclic triple covers is a cyclic triple cover** -/
theorem Conv.triple_limit (h : Conv a a₀) (h' : Conv b b₀)
    (hF : ∀ n, IsTripleCover (a n) (b n) (π n) (τ n)) : ∃ π₀ τ₀, IsTripleCover a₀ b₀ π₀ τ₀ := by
  obtain ⟨π₀, τ₀, h₀, -⟩ := h.triple_ultralimit h' hF (Ultrafilter.of atTop)
    (Ultrafilter.of_le atTop)
  exact ⟨π₀, τ₀, h₀⟩

end Sec13
end RationalBilliards
