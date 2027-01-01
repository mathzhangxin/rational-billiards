/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec14_Billiards.StripPersistence

/-!
# Limits of strips

Paper, Proposition 14.1, step "Continuity" (tex 5394–5398): "After the exclusions above their
heights are bounded below, so the trajectories stay a uniform distance from every obstacle.  By
compactness and local flat convergence, a subsequence tends to a regular closed geodesic of positive
length."

* `Conv.barrier`: for structures `a n → a₀` a point close to an obstacle has no large regular disk,
  uniformly in `n`;
* `Conv.strip_limit`: strips of `a n` over one fixed interval of heights, with periods `v n → v ≠
0`,
  converge along an ultrafilter to a strip of `a₀` with period `v`.
-/

open Set Filter Topology Metric Dynamics
open scoped Manifold MatrixGroups ENNReal

namespace RationalBilliards
namespace Sat18Cnt

open Sat11Top Sat12Com Sat13 Sec13 TauCeti.RiemannSurface

set_option linter.unusedSectionVars false

/-! ### Maps close to the identity -/

/-- (D) `g` differs from the identity by a function with Lipschitz constant `1/2` -/
def NearId (g : ℂ → ℂ) (s : Set ℂ) (c : ℝ) : Prop :=
  ∀ z ∈ s, ∀ z' ∈ s, ‖(g z - z) - (g z' - z')‖ ≤ c * ‖z - z'‖

lemma NearId.lip {g : ℂ → ℂ} {s : Set ℂ} {c : ℝ} (h : NearId g s c) (hc : c ≤ 1 / 2) {z z' : ℂ}
    (hz : z ∈ s) (hz' : z' ∈ s) : ‖z - z'‖ ≤ 2 * ‖g z - g z'‖ := by
  have h1 := h z hz z' hz'
  have h2 : z - z' = (g z - g z') - ((g z - z) - (g z' - z')) := by ring
  have h3 := norm_sub_le (g z - g z') ((g z - z) - (g z' - z'))
  rw [← h2] at h3
  nlinarith [norm_nonneg (z - z')]

lemma NearId.surj {g : ℂ → ℂ} {s : Set ℂ} {c : ℝ} (h : NearId g s c) (hc0 : 0 ≤ c) (hc : c ≤ 1 / 2)
    {b : ℂ} {r : ℝ} (hr : 0 ≤ r) (hb : closedBall b r ⊆ s) {w : ℂ} (hw : ‖w - g b‖ ≤ r / 2) :
    ∃ z ∈ closedBall b r, g z = w := by
  have hap : ApproximatesLinearOn g ((ContinuousLinearEquiv.refl ℝ ℂ : ℂ ≃L[ℝ] ℂ) : ℂ →L[ℝ] ℂ)
      s ⟨c, hc0⟩ := by
    intro z hz z' hz'
    have := h z hz z' hz'
    have e : g z - g z' - ((ContinuousLinearEquiv.refl ℝ ℂ : ℂ ≃L[ℝ] ℂ) : ℂ →L[ℝ] ℂ) (z - z') =
        (g z - z) - (g z' - z') := by simp; ring
    rw [e]; exact this
  have h1 := hap.surjOn_closedBall_of_nonlinearRightInverse
    (ContinuousLinearEquiv.refl ℝ ℂ).toNonlinearRightInverse hr hb
  have h2 : ((ContinuousLinearEquiv.refl ℝ ℂ : ℂ ≃L[ℝ] ℂ).toNonlinearRightInverse.nnNorm : ℝ) = 1 :=
    ContinuousLinearMap.norm_id
  have h3 : w ∈ closedBall (g b)
      (((((ContinuousLinearEquiv.refl ℝ ℂ : ℂ ≃L[ℝ] ℂ).toNonlinearRightInverse.nnNorm : ℝ))⁻¹ -
        (⟨c, hc0⟩ : NNReal)) * r) := by
    rw [mem_closedBall, dist_eq_norm, h2]
    refine hw.trans ?_
    show r / 2 ≤ (1⁻¹ - c) * r
    nlinarith
  obtain ⟨z, hz, hz2⟩ := h1 h3
  exact ⟨z, hz, hz2⟩

section Surface

variable {S₀ : Type} [TopologicalSpace S₀] [T2Space S₀] [CompactSpace S₀] [ConnectedSpace S₀]
  [bc : ChartedSpace ℂ S₀] [IsManifold 𝓘(ℝ, ℂ) ((⊤ : ℕ∞) : WithTop ℕ∞) S₀] {m : ℕ}
  {p₀ : Fin m → S₀} {κ : Fin m → ℕ}
  {a : ℕ → TranslationStructure S₀ p₀ κ} {a₀ : TranslationStructure S₀ p₀ κ}
  {𝓛 : ℕ → FlatLoc S₀ (range p₀)} {𝓛₀ : FlatLoc S₀ (range p₀)}

/-- a path has flat coordinate `Φ` if `Φ` has its velocity as derivative -/
theorem sol_of_deriv {α : TranslationStructure S₀ p₀ κ} {𝓛 : FlatLoc S₀ (range p₀)}
    (h𝓛 : IsNatural α 𝓛) {γ : ℝ → S₀} {Φ : ℝ → ℂ} {t : ℝ} (hc : ContinuousAt γ t)
    (hreg : γ t ∉ range p₀) (hd : ∀ᶠ s in 𝓝 t, MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ, ℂ) γ s ∧
      HasDerivAt Φ (pathVelocity α γ s) s) : Sol 𝓛 γ Φ t := by
  obtain ⟨P, -, hP⟩ := exists_c1_prim α (γ t)
  refine sol_of_prim h𝓛 hc hreg hP ?_
  obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff_ball.1 ((hc.eventually hP).and hd)
  have hder : ∀ s ∈ ball t ε, HasDerivAt (fun s => P (γ s) - Φ s) 0 s := fun s hs => by
    obtain ⟨h1, h2, h3⟩ := hb s hs
    have := (hasDerivAt_prim h1 h2).sub h3
    rwa [sub_self] at this
  filter_upwards [ball_mem_nhds t hε] with s hs
  have h8 := isOpen_ball.is_const_of_deriv_eq_zero (convex_ball t ε).isPreconnected
    (fun s hs => (hder s hs).differentiableAt.differentiableWithinAt)
    (fun s hs => (hder s hs).deriv) hs (mem_ball_self hε)
  linear_combination h8

/-- **near an obstacle there are no large regular disks, uniformly in `n`** -/
theorem _root_.RationalBilliards.Sec13.Conv.barrier (h : Conv a a₀)
    (h𝓛 : ∀ n, IsNatural (a n) (𝓛 n)) (i : Fin m) {δ : ℝ} (hδ : 0 < δ) :
    ∃ O ∈ 𝓝 (p₀ i), ∀ᶠ n in atTop, ∀ y ∈ O, y ∉ range p₀ → ∀ e, ¬ Exp (𝓛 n) y e δ := by
  set p := p₀ i with hpi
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
  have hbt : closedBall (c p) R ⊆ c.target := fun z hz => (hb hz).1
  obtain ⟨M₀, hM₀⟩ := (isCompact_closedBall (c p) R).exists_bound_of_continuousOn
    ((continuousOn_cvL a₀ hc).mono hbt)
  have hM0 : 0 ≤ M₀ := (norm_nonneg _).trans (hM₀ (c p) (mem_closedBall_self hR.le))
  set M := M₀ + 1 with hM
  have hMp : 0 < M := by linarith
  set r := min (R / 2) (δ / (2 * M)) with hr
  have hr0 : 0 < r := lt_min (by positivity) (by positivity)
  refine ⟨c.source ∩ c ⁻¹' ball (c p) r, inter_mem (c.open_source.mem_nhds hp)
    ((c.continuousAt hp).preimage_mem_nhds (ball_mem_nhds _ hr0)), ?_⟩
  filter_upwards [h c hc _ hbt (isCompact_closedBall _ _) 1 one_pos] with n hn y hy hyZ e he
  have hyp : y ≠ p := fun h => hyZ ⟨i, h.symm⟩
  have hyr : ‖c y - c p‖ < r := by rw [← dist_eq_norm]; exact hy.2
  set u := c p - c y with hu
  have hun : ‖u‖ < r := by rw [hu, norm_sub_rev]; exact hyr
  have hu0 : u ≠ 0 := fun h => hyp (c.injOn hy.1 hp (sub_eq_zero.1 h).symm)
  let ζ : ℝ → ℂ := fun t => c y + (t : ℂ) * u
  have hζc : Continuous ζ := by fun_prop
  have hζd : ∀ t, HasDerivAt ζ u t := fun t => by
    have h1 : HasDerivAt (fun t : ℝ => ((t : ℝ) : ℂ)) 1 t := (hasDerivAt_id t).ofReal_comp
    have h2 := (h1.mul_const u).const_add (c y)
    rwa [one_mul] at h2
  -- on `(-1/2, 3/2)` the path stays in the chart
  have hζb : ∀ t ∈ Ioo (-1 / 2 : ℝ) (3 / 2), ζ t ∈ closedBall (c p) R := fun t ht => by
    rw [mem_closedBall, dist_eq_norm]
    have : ζ t - c p = ((t - 1 : ℝ) : ℂ) * u := by simp only [ζ, hu]; push_cast; ring
    rw [this, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have h1 : |t - 1| ≤ 2 := abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have h2 : r ≤ R / 2 := min_le_left _ _
    nlinarith [abs_nonneg (t - 1), norm_nonneg u]
  let γ : ℝ → S₀ := fun t => c.symm (ζ t)
  have hγ1 : γ 1 = p := by simp [γ, ζ, hu, c.left_inv hp]
  have hγ0 : γ 0 = y := by simp [γ, ζ, c.left_inv hy.1]
  have hγc : ∀ t ∈ Ioo (-1 / 2 : ℝ) (3 / 2), ContinuousAt γ t := fun t ht =>
    ContinuousAt.comp (g := c.symm) (c.continuousAt_symm (hbt (hζb t ht))) hζc.continuousAt
  have hmd : ∀ t ∈ Ioo (-1 / 2 : ℝ) (3 / 2), MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ, ℂ) γ t := fun t ht =>
    ((contMDiffAt_cs hc (hbt (hζb t ht))).mdifferentiableAt one_ne_zero).comp t
      (hζd t).differentiableAt.mdifferentiableAt
  have hvel : ∀ t ∈ Ioo (-1 / 2 : ℝ) (3 / 2), pathVelocity (a n) γ t = cvL (a n) c (ζ t) u := by
    intro t ht
    obtain ⟨w, hw, hv⟩ := velocity_chart (a n) hc (hmd t ht) (c.map_target (hbt (hζb t ht)))
    have h1 : (fun s => c (γ s)) =ᶠ[𝓝 t] ζ := by
      filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs using c.right_inv (hbt (hζb s hs))
    have h2 : w = u := hw.unique ((hζd t).congr_of_eventuallyEq h1)
    rw [hv, h2]
    show cvL (a n) c (c (c.symm (ζ t))) u = _
    rw [c.right_inv (hbt (hζb t ht))]
  have hreg : ∀ t ∈ Ico (0 : ℝ) 1, γ t ∉ range p₀ := fun t ht hmem => by
    have ht' : t ∈ Ioo (-1 / 2 : ℝ) (3 / 2) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have h1 : γ t = p := by
      by_contra hcon; exact (hb (hζb t ht')).2 ⟨hmem, hcon⟩
    have h2 : ζ t = c p := by rw [← h1]; exact (c.right_inv (hbt (hζb t ht'))).symm
    have h3 : ((1 - t : ℝ) : ℂ) * u = 0 := by
      simp only [ζ, hu] at h2 ⊢; push_cast; linear_combination -h2
    rcases mul_eq_zero.1 h3 with h4 | h4
    · exact absurd (Complex.ofReal_eq_zero.1 h4) (sub_pos.2 ht.2).ne'
    · exact hu0 h4
  -- the developed path
  let vel : ℝ → ℂ := fun t => cvL (a n) c (ζ t) u
  have hvc : ContinuousOn vel (Ioo (-1 / 2 : ℝ) (3 / 2)) := by
    have h1 : ContinuousOn (fun t => cvL (a n) c (ζ t)) (Ioo (-1 / 2 : ℝ) (3 / 2)) :=
      (continuousOn_cvL (a n) hc).comp hζc.continuousOn fun t ht => hbt (hζb t ht)
    exact h1.clm_apply continuousOn_const
  have hvb : ∀ t ∈ Ioo (-1 / 2 : ℝ) (3 / 2), ‖vel t‖ ≤ δ / 2 := fun t ht => by
    have h1 := hn (ζ t) (hζb t ht) u
    have h2 : ‖cvL a₀ c (ζ t) u‖ ≤ M₀ * ‖u‖ := (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right (hM₀ _ (hζb t ht)) (norm_nonneg _))
    have h3 := norm_le_norm_add_norm_sub' (cvL (a n) c (ζ t) u) (cvL a₀ c (ζ t) u)
    have h4 : ‖u‖ ≤ δ / (2 * M) := hun.le.trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at h4
    show ‖cvL (a n) c (ζ t) u‖ ≤ _
    nlinarith
  let Φ : ℝ → ℂ := fun t => ∫ s in (0 : ℝ)..t, vel s
  have hint : ∀ t ∈ Ioo (-1 / 2 : ℝ) (3 / 2), IntervalIntegrable vel MeasureTheory.volume 0 t := by
    intro t ht
    refine (hvc.mono fun s hs => ?_).intervalIntegrable
    rw [mem_uIcc] at hs
    rcases hs with hs | hs
    · exact ⟨by linarith [hs.1], by linarith [hs.2, ht.2]⟩
    · exact ⟨by linarith [hs.1, ht.1], by linarith [hs.2]⟩
  have hΦd : ∀ t ∈ Ioo (-1 / 2 : ℝ) (3 / 2), HasDerivAt Φ (vel t) t := fun t ht =>
    intervalIntegral.integral_hasDerivAt_right (hint t ht)
      (hvc.stronglyMeasurableAtFilter isOpen_Ioo t ht) (hvc.continuousAt (Ioo_mem_nhds ht.1 ht.2))
  have hΦb : ∀ t ∈ Icc (0 : ℝ) 1, ‖Φ t‖ ≤ δ / 2 := fun t ht => by
    have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (f := vel) (a := 0) (b := t)
      (C := δ / 2) fun s hs => by
        rw [uIoc_of_le ht.1] at hs
        exact hvb s ⟨by linarith [hs.1], by linarith [hs.2, ht.2]⟩
    rw [sub_zero, abs_of_nonneg ht.1] at h1
    exact h1.trans (mul_le_of_le_one_right (by positivity) ht.2)
  have hk := (𝓛 n).k_zero y hyZ
  have hesol : ∀ w ∈ ball (0 : ℂ) δ, Sol (𝓛 n) e (fun w => w) w := fun w hw => by
    have h1 : Sol (𝓛 n) e (fun w => w ^ ((𝓛 n).k y + 1)) w := by
      by_cases h0 : w = 0
      · rw [h0]; exact he.sol_zero hyZ
      · exact he.sol _ hw h0
    exact h1.congr_coord 0 (Eventually.of_forall fun s => by rw [hk]; ring)
  have hIn : ∀ t ∈ Icc (0 : ℝ) 1, Φ t ∈ ball (0 : ℂ) δ := fun t ht =>
    mem_ball_zero_iff.2 ((hΦb t ht).trans_lt (by linarith))
  have heq : EqOn γ (fun t => e (Φ t)) (Ico 0 1) := by
    refine Sol.eqOn (𝓛 := 𝓛 n) (Φ := Φ) isPreconnected_Ico (fun t ht => ?_) (fun t ht => ?_)
      (left_mem_Ico.2 one_pos) (by simp [Φ, hγ0, he.zero])
    · have ht' : t ∈ Ioo (-1 / 2 : ℝ) (3 / 2) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
      refine sol_of_deriv (h𝓛 n) (hγc t ht') (hreg t ht) ?_
      filter_upwards [Ioo_mem_nhds ht'.1 ht'.2] with s hs
      refine ⟨hmd s hs, ?_⟩
      rw [hvel s hs]; exact hΦd s hs
    · have ht' : t ∈ Ioo (-1 / 2 : ℝ) (3 / 2) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
      exact Sol.comp (g := Φ) (hesol _ (hIn t ⟨ht.1, ht.2.le⟩)) (hΦd t ht').continuousAt
  have h1' : (1 : ℝ) ∈ Ioo (-1 / 2 : ℝ) (3 / 2) := by norm_num
  have hsol1 := hesol _ (hIn 1 ⟨zero_le_one, le_rfl⟩)
  have t1 : Tendsto (fun t => e (Φ t)) (𝓝[<] 1) (𝓝 (e (Φ 1))) :=
    (hsol1.cont.tendsto.comp (hΦd 1 h1').continuousAt.tendsto).mono_left nhdsWithin_le_nhds
  have t2 : Tendsto (fun t => e (Φ t)) (𝓝[<] 1) (𝓝 p) := by
    have h3 := (hγc 1 h1').tendsto.mono_left (nhdsWithin_le_nhds (s := Iio 1))
    rw [hγ1] at h3
    refine h3.congr' ?_
    filter_upwards [Ico_mem_nhdsLT one_pos] with t ht using heq ht
  exact hsol1.notMem (tendsto_nhds_unique t1 t2 ▸ ⟨i, rfl⟩)

/-- **Limits of strips** (tex 5394–5398) -/
theorem _root_.RationalBilliards.Sec13.Conv.strip_limit (h : Conv a a₀) (h𝓛₀ : IsNatural a₀ 𝓛₀)
    (h𝓛 : ∀ n, IsNatural (a n) (𝓛 n)) (l : Ultrafilter ℕ) (hl : (l : Filter ℕ) ≤ atTop)
    {v : ℕ → ℂ} {v₀ : ℂ} (hv : Tendsto v l (𝓝 v₀)) (hv₀ : v₀ ≠ 0) {F : ℕ → ℂ → S₀} {A B : ℝ}
    (hF : ∀ᶠ n in l, Str (𝓛 n) (v n) (F n) A B) :
    ∃ F₀, Str 𝓛₀ v₀ F₀ A B ∧ ∀ z : ℂ, A < z.im → z.im < B → ∀ w : ℕ → ℂ, Tendsto w l (𝓝 z) →
      Tendsto (fun n => F n (w n)) l (𝓝 (F₀ z)) := by
  have hv₀n := norm_pos_iff.2 hv₀
  have hvn : ∀ᶠ n in l, ‖v₀‖ / 2 < ‖v n‖ := hv.norm.eventually_const_lt (by linarith)
  -- the pointwise limit
  have hex : ∀ z : ℂ, ∃ x, Tendsto (fun n => F n z) l (𝓝 x) := fun z => by
    obtain ⟨x, -, hx⟩ := isCompact_univ.ultrafilter_le_nhds (l.map fun n => F n z) (by simp)
    exact ⟨x, hx⟩
  choose F₀ hF₀ using hex
  -- the local form
  have key : ∀ z₀ : ℂ, A < z₀.im → z₀.im < B → F₀ z₀ ∉ range p₀ ∧ ∃ ρ > 0, ∀ w : ℂ, ‖w‖ < ρ →
      ‖w * v₀‖ < 𝓛₀.δ (F₀ z₀) ∧ ∀ ω : ℕ → ℂ, Tendsto ω l (𝓝 (z₀ + w)) →
        Tendsto (fun n => F n (ω n)) l (𝓝 ((𝓛₀.c (F₀ z₀)).symm (w * v₀))) := by
    intro z₀ hA hB
    set x := F₀ z₀ with hx
    obtain ⟨r, hr, hrA, hrB⟩ : ∃ r > 0, A ≤ z₀.im - r ∧ z₀.im + r ≤ B :=
      ⟨min (z₀.im - A) (B - z₀.im), lt_min (by linarith) (by linarith),
        by linarith [min_le_left (z₀.im - A) (B - z₀.im)],
        by linarith [min_le_right (z₀.im - A) (B - z₀.im)]⟩
    -- the limit is regular
    have hreg : x ∉ range p₀ := by
      rintro ⟨i, hi⟩
      obtain ⟨O, hO, hOn⟩ := h.barrier h𝓛 i (δ := r * (‖v₀‖ / 2)) (by positivity)
      rw [hi] at hO
      obtain ⟨n, h1, h2, h3, h4⟩ := (hF.and (hvn.and ((hF₀ z₀).eventually hO |>.and
        (hOn.filter_mono hl)))).exists
      have hvn0 : v n ≠ 0 := norm_pos_iff.1 (by linarith)
      have h5 := h1.exp hvn0 hr hrA hrB
      exact h4 _ h3 (h1.sol z₀ hA hB).notMem _ (h5.mono (by gcongr))
    refine ⟨hreg, ?_⟩
    obtain ⟨O, hO, hxO, -, P₀, hP₀, P, hP, hlip⟩ := h.exists_lip hreg
    set c := 𝓛₀.c x with hc
    have hsy : Tendsto c.symm (𝓝 (0 : ℂ)) (𝓝 x) := by
      have := 𝓛₀.continuousAt_symm x (mem_ball_self (𝓛₀.δ_pos x))
      rwa [ContinuousAt, 𝓛₀.symm_zero] at this
    -- a disk in the natural chart, inside `O`, on which `P₀` is the coordinate
    have h1 : ∀ᶠ y in 𝓝 x, c y - P₀ y = c x - P₀ x := prim_sub_const
      (isPrimAt_natural h𝓛₀ hreg) (by filter_upwards [hO.mem_nhds hxO] with y hy using hP₀ y hy)
    obtain ⟨R, hR, hRb⟩ := Metric.eventually_nhds_iff_ball.1
      ((hsy.eventually (h1.and (hO.mem_nhds hxO))).and
        (isOpen_ball.mem_nhds (mem_ball_self (x := (0 : ℂ)) (𝓛₀.δ_pos x))))
    have hcs : ∀ u ∈ ball (0 : ℂ) R, c.symm u ∈ O ∧ P₀ (c.symm u) = u + P₀ x := fun u hu => by
      obtain ⟨⟨h2, h3⟩, h4⟩ := hRb u hu
      refine ⟨h3, ?_⟩
      rw [c.right_inv (𝓛₀.ball_sub x h4), 𝓛₀.c_self] at h2
      linear_combination -h2
    have hcsc : ∀ u ∈ ball (0 : ℂ) R, ContinuousAt c.symm u := fun u hu =>
      𝓛₀.continuousAt_symm x (hRb u hu).2
    -- the coordinate of `F n z₀`
    let u : ℕ → ℂ := fun n => c (F n z₀)
    have hu : Tendsto u l (𝓝 0) := by
      have := (c.continuousAt (𝓛₀.mem x)).tendsto.comp (hF₀ z₀)
      rwa [𝓛₀.c_self] at this
    have huF : ∀ᶠ n in l, F n z₀ = c.symm (u n) := by
      filter_upwards [(hF₀ z₀).eventually (c.open_source.mem_nhds (𝓛₀.mem x))] with n hn
      exact (c.left_inv hn).symm
    set ρ := min r (R / (32 * (‖v₀‖ + 1))) with hρ
    have hρ0 : 0 < ρ := lt_min hr (by positivity)
    have hρ1 : ρ * (‖v₀‖ + 1) ≤ R / 32 := by
      have : ρ ≤ R / (32 * (‖v₀‖ + 1)) := min_le_right _ _
      rw [le_div_iff₀ (by positivity)] at this
      linarith
    -- for good `n` the strip is given by the inverse of the coordinate of `a n`
    have hform : ∀ ε, 0 < ε → ε ≤ 1 / 2 → ∀ᶠ n in l, ∀ w : ℂ, ‖w‖ < ρ → ∃ s ∈ ball (0 : ℂ) R,
        F n (z₀ + w) = c.symm s ∧ ‖s - u n - w * v n‖ ≤ 2 * ε * R := by
      intro ε hε hε2
      filter_upwards [hF, (hlip ε hε).filter_mono hl, huF,
        hu.eventually (ball_mem_nhds 0 (by positivity : 0 < R / 4)),
        hv.norm.eventually_lt_const (by linarith : ‖v₀‖ < ‖v₀‖ + 1)] with n g1 g2 g3 g4 g5
      have g4' : ‖u n‖ < R / 4 := mem_ball_zero_iff.1 g4
      let g : ℂ → ℂ := fun s => P n (c.symm s) - P n (c.symm (u n))
      have hg : NearId g (ball 0 R) ε := by
        intro s hs s' hs'
        obtain ⟨q1, q2⟩ := hcs s hs
        obtain ⟨q3, q4⟩ := hcs s' hs'
        have q5 := g2 _ q1 _ q3
        have e1 : (g s - s) - (g s' - s') = (P n (c.symm s) - P₀ (c.symm s)) -
            (P n (c.symm s') - P₀ (c.symm s')) := by
          rw [q2, q4]; simp only [g]; ring
        have e2 : P₀ (c.symm s) - P₀ (c.symm s') = s - s' := by rw [q2, q4]; ring
        rw [e1, ← e2]; exact q5
      have hgu : g (u n) = 0 := by simp [g]
      have hball : closedBall (u n) (R / 4) ⊆ ball 0 R := fun s hs => by
        rw [mem_closedBall, dist_eq_norm] at hs
        rw [mem_ball_zero_iff]
        have := norm_add_le (s - u n) (u n)
        rw [sub_add_cancel] at this
        linarith
      have hw : ∀ w : ℂ, ‖w‖ < ρ → ‖w * v n - g (u n)‖ ≤ R / 4 / 2 := fun w hw => by
        rw [hgu, sub_zero, norm_mul]
        have : ‖w‖ * ‖v n‖ ≤ ρ * (‖v₀‖ + 1) := by gcongr
        linarith
      have hsur := fun w hw' => hg.surj hε.le hε2 (by positivity : 0 ≤ R / 4) hball (hw w hw')
      choose! s hs hsg using hsur
      have hsR : ∀ w, ‖w‖ < ρ → s w ∈ ball (0 : ℂ) R := fun w hw' => hball (hs w hw')
      have hsc : ∀ w ∈ ball (0 : ℂ) ρ, ContinuousAt s w := fun w hw' => by
        have hlip' : ∀ w' ∈ ball (0 : ℂ) ρ, ‖s w' - s w‖ ≤ 2 * ‖v n‖ * ‖w' - w‖ := fun w' hw'' => by
          have := hg.lip hε2 (hsR w' (mem_ball_zero_iff.1 hw'')) (hsR w (mem_ball_zero_iff.1 hw'))
          rw [hsg w' (mem_ball_zero_iff.1 hw''), hsg w (mem_ball_zero_iff.1 hw'), ← sub_mul,
            norm_mul] at this
          linarith
        rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
        have h4 : Tendsto (fun w' => 2 * ‖v n‖ * ‖w' - w‖) (𝓝 w) (𝓝 0) := by
          have : ContinuousAt (fun w' : ℂ => 2 * ‖v n‖ * ‖w' - w‖) w := by fun_prop
          simpa [ContinuousAt] using this
        refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h4
        filter_upwards [isOpen_ball.mem_nhds hw'] with w' hw'' using hlip' w' hw''
      have hs0 : s 0 = u n := by
        have := hg.lip hε2 (hsR 0 (by simpa using hρ0))
          (hball (mem_closedBall_self (by positivity)))
        rw [hsg 0 (by simpa using hρ0), hgu, zero_mul, sub_zero, norm_zero, mul_zero] at this
        exact sub_eq_zero.1 (norm_le_zero_iff.1 this)
      have heq : EqOn (fun w => F n (w + z₀)) (fun w => c.symm (s w)) (ball 0 ρ) := by
        refine Sol.eqOn (𝓛 := 𝓛 n) (Φ := fun w => w * v n) (convex_ball _ _).isPreconnected
          (fun w hw' => Sol.shift (g1.sol _ ?_ ?_)) (fun w hw' => ?_) (mem_ball_self hρ0) ?_
        · have := (Complex.abs_im_le_norm w).trans_lt ((mem_ball_zero_iff.1 hw').trans_le
            (min_le_left _ _))
          rw [abs_lt] at this; rw [Complex.add_im]; linarith
        · have := (Complex.abs_im_le_norm w).trans_lt ((mem_ball_zero_iff.1 hw').trans_le
            (min_le_left _ _))
          rw [abs_lt] at this; rw [Complex.add_im]; linarith
        · have q1 := hcs _ (hsR w (mem_ball_zero_iff.1 hw'))
          refine sol_of_prim (h𝓛 n)
            (ContinuousAt.comp (g := c.symm) (hcsc _ (hsR w (mem_ball_zero_iff.1 hw'))) (hsc w hw'))
            (fun hm => (𝓛₀.notMem x) _ (hRb _ (hsR w (mem_ball_zero_iff.1 hw'))).2 ?_ hm) (P := P n)
            (by filter_upwards [hO.mem_nhds q1.1] with y hy using hP n y hy) ?_
          · intro h0
            rw [h0, 𝓛₀.symm_zero] at hm
            exact hreg hm
          · filter_upwards [isOpen_ball.mem_nhds hw'] with w' hw''
            have q2 := hsg w (mem_ball_zero_iff.1 hw')
            have q3 := hsg w' (mem_ball_zero_iff.1 hw'')
            simp only [g] at q2 q3
            linear_combination q3 - q2
        · simp only [zero_add]; rw [hs0]; exact g3
      intro w hw'
      refine ⟨s w, hsR w hw', ?_, ?_⟩
      · have := heq (mem_ball_zero_iff.2 hw')
        rw [add_comm]; exact this
      · have q1 := hg _ (hsR w hw') _ (hball (mem_closedBall_self (by positivity)))
        rw [hsg w hw', hgu] at q1
        have q2 : s w - u n - w * v n = -((w * v n - s w) - (0 - u n)) := by ring
        rw [q2, norm_neg]
        refine q1.trans ?_
        have q3 := hs w hw'
        rw [mem_closedBall, dist_eq_norm] at q3
        nlinarith
    refine ⟨ρ, hρ0, fun w hw => ?_⟩
    have hwR : ‖w * v₀‖ < R := by
      rw [norm_mul]
      have : ‖w‖ * ‖v₀‖ ≤ ρ * (‖v₀‖ + 1) := by gcongr; linarith
      linarith
    refine ⟨mem_ball_zero_iff.1 (hRb _ (mem_ball_zero_iff.2 hwR)).2, fun ω hω => ?_⟩
    -- the coordinates converge
    have hω' : Tendsto (fun n => ω n - z₀) l (𝓝 w) := by
      have := hω.sub_const z₀
      rwa [add_sub_cancel_left] at this
    have hωρ : ∀ᶠ n in l, ‖ω n - z₀‖ < ρ := hω'.norm.eventually_lt_const hw
    have hlim : ∀ N ∈ 𝓝 (w * v₀), ∀ᶠ n in l, ∃ s ∈ N, F n (ω n) = c.symm s := by
      intro N hN
      obtain ⟨η, hη, hηN⟩ := Metric.mem_nhds_iff.1 hN
      set ε := min (1 / 2) (η / (8 * R)) with hε
      have hε0 : 0 < ε := lt_min (by norm_num) (by positivity)
      have hε1 : 2 * ε * R ≤ η / 4 := by
        have : ε ≤ η / (8 * R) := min_le_right _ _
        rw [le_div_iff₀ (by positivity)] at this
        linarith
      have hsum : Tendsto (fun n => u n + (ω n - z₀) * v n) l (𝓝 (w * v₀)) := by
        have := hu.add (hω'.mul hv)
        rwa [zero_add] at this
      filter_upwards [hform ε hε0 (min_le_left _ _), hωρ,
        hsum.eventually (ball_mem_nhds _ (half_pos hη))] with n g1 g2 g3
      obtain ⟨s, -, hs1, hs2⟩ := g1 _ g2
      rw [add_sub_cancel] at hs1
      refine ⟨s, hηN ?_, hs1⟩
      rw [dist_eq_norm] at g3
      rw [mem_ball, dist_eq_norm]
      have q1 : s - w * v₀ = (s - u n - (ω n - z₀) * v n) + (u n + (ω n - z₀) * v n - w * v₀) := by
        ring
      rw [q1]
      have := norm_add_le (s - u n - (ω n - z₀) * v n) (u n + (ω n - z₀) * v n - w * v₀)
      linarith
    intro N hN
    obtain hN' := (hcsc _ (mem_ball_zero_iff.2 hwR)).preimage_mem_nhds hN
    show ∀ᶠ n in (l : Filter ℕ), F n (ω n) ∈ N
    filter_upwards [hlim _ hN'] with n ⟨s, hs, hs2⟩
    rw [hs2]; exact hs
  have hval : ∀ z₀ : ℂ, A < z₀.im → z₀.im < B → ∃ ρ > 0, ∀ w : ℂ, ‖w‖ < ρ →
      F₀ (z₀ + w) = (𝓛₀.c (F₀ z₀)).symm (w * v₀) ∧ ‖w * v₀‖ < 𝓛₀.δ (F₀ z₀) := by
    intro z₀ hA hB
    obtain ⟨-, ρ, hρ, h1⟩ := key z₀ hA hB
    refine ⟨ρ, hρ, fun w hw => ⟨?_, (h1 w hw).1⟩⟩
    exact tendsto_nhds_unique (hF₀ (z₀ + w)) ((h1 w hw).2 (fun _ => z₀ + w) tendsto_const_nhds)
  refine ⟨F₀, ⟨fun z₀ hA hB => ?_, fun z hA hB => ?_⟩, fun z hA hB w hw => ?_⟩
  · obtain ⟨hreg, -⟩ := key z₀ hA hB
    obtain ⟨ρ, hρ, h1⟩ := hval z₀ hA hB
    have h2 : Sol 𝓛₀ (fun z => (𝓛₀.c (F₀ z₀)).symm ((z - z₀) * v₀)) (fun w => w * v₀) z₀ := by
      refine Sol.chart (b := fun z => (z - z₀) * v₀) (F₀ z₀) (by fun_prop) (by
        rw [sub_self, zero_mul]; exact mem_ball_self (𝓛₀.δ_pos _)) (Or.inr hreg) (-(z₀ * v₀))
        (Eventually.of_forall fun s => by rw [𝓛₀.k_zero _ hreg]; ring)
    refine h2.congr ?_
    filter_upwards [ball_mem_nhds z₀ hρ] with z hz
    rw [mem_ball, dist_eq_norm] at hz
    have := (h1 (z - z₀) hz).1
    rwa [add_sub_cancel] at this
  · refine tendsto_nhds_unique (hF₀ (z + 1)) ((hF₀ z).congr' ?_)
    filter_upwards [hF] with n hn using (hn.per z hA hB).symm
  · obtain ⟨-, ρ, hρ, h1⟩ := key z hA hB
    have h2 := (h1 0 (by simpa using hρ)).2 w (by simpa using hw)
    rwa [zero_mul, 𝓛₀.symm_zero] at h2

end Surface

end Sat18Cnt
end RationalBilliards
