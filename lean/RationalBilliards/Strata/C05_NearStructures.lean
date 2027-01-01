/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Strata.C04_SmallDifference
import RationalBilliards.Sec13_MarkedPoints.DeckGroupPersists

/-!
# Construction of a stratum, 5: near structures with the same relative periods are isomorphic

* `Conv.tendsto_period`: the periods of converging structures converge;
* `Conv.saddle_lb`, `unif_small`: along converging structures the saddle connections are bounded
  below, and a primitive of the difference of the forms tends to zero uniformly;
* `Conv.eventually_iso`: if `b n → a`, `c n → a` and the relative periods of `b n` and `c n` agree,
  then `b n ≅ c n` for large `n`;
* `Gens`: finitely many relative paths that generate `H₁(S₀, Σ; ℤ)`;
* **`near_rigid`**: with such paths, `b n ≅ c n` for large `n` by homeomorphisms that act trivially
  on the relative homology;
* **`near_lin`**: with closed forms `θ` dual to the paths, every structure near `a` is isomorphic in
  this way to a structure with the form `ω_a + ∑ v_i θ_i`, `v` the change of the periods.

So the relative periods are local coordinates on the structures on `S₀` modulo such isomorphisms:
`Sec13.exists_add` (existence) and `near_lin` (uniqueness).  Nothing here uses the class of strata.
No `sorry`, no axiom.
-/

open Set Filter Topology Metric MeasureTheory Dynamics
open scoped Manifold ENNReal

namespace RationalBilliards
namespace Sat19

open Sec13 Sat12Com Sat13

set_option linter.unusedSectionVars false

variable {S₀ : Type} [TopologicalSpace S₀] [T2Space S₀] [CompactSpace S₀] [ConnectedSpace S₀]
  [bc : ChartedSpace ℂ S₀] [IsManifold 𝓘(ℝ, ℂ) ((⊤ : ℕ∞) : WithTop ℕ∞) S₀] {m : ℕ}
  {p₀ : Fin m → S₀} {κ : Fin m → ℕ} {a : TranslationStructure S₀ p₀ κ}
  {b c : ℕ → TranslationStructure S₀ p₀ κ}

/-! ## Convergence of periods -/

/-- the velocity in a smooth chart -/
lemma fv_chart (η : FF S₀) {e : OpenPartialHomeomorph S₀ ℂ} (he : e ∈ atlas ℂ S₀) {δ : ℝ → S₀}
    {t : ℝ} (hδ : MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ, ℂ) δ t) (ht : δ t ∈ e.source) :
    fv η δ t = ch η e (e (δ t)) (deriv (fun s => e (δ s)) t) := by
  let D : ℝ →L[ℝ] ℂ := mfderiv 𝓘(ℝ) 𝓘(ℝ, ℂ) δ t
  have h1 : HasFDerivAt (e ∘ δ) ((dm e (δ t)).comp D) t :=
    (HasMFDerivAt.comp t (HD.of_contMDiffAt (contMDiffAt_c he ht)) hδ.hasMFDerivAt).hasFDerivAt
  have h2 : deriv (fun s => e (δ s)) t = dm e (δ t) (D 1) := h1.hasDerivAt.deriv
  rw [h2]
  simp only [ch, ContinuousLinearMap.comp_apply, dm_cs_c he ht, e.left_inv ht]
  rfl

/-- **the periods of converging structures converge** -/
theorem tendsto_period (h : Conv b a) {δ : ℝ → S₀} (hδ : ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) 1 δ) :
    Tendsto (fun n => (b n).pathPeriod δ) atTop (𝓝 (a.pathPeriod δ)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hloc : ∀ t₀ : ℝ, ∃ V ∈ 𝓝 t₀, ∀ᶠ n in atTop, ∀ t ∈ V,
      ‖fv (cv (b n)) δ t - fv (cv a) δ t‖ ≤ ε / 2 := by
    intro t₀
    set e := chartAt ℂ (δ t₀) with he
    have hea : e ∈ atlas ℂ S₀ := chart_mem_atlas ℂ _
    have hs : δ t₀ ∈ e.source := mem_chart_source ℂ _
    obtain ⟨R, hR, hb⟩ := Metric.nhds_basis_closedBall.mem_iff.1
      (e.open_target.mem_nhds (e.map_source hs))
    have h1 : ContDiffAt ℝ 1 (fun s => e (δ s)) t₀ :=
      contMDiffAt_iff_contDiffAt.1 ((contMDiffAt_c hea hs).comp t₀ (hδ t₀))
    have h2 : ContinuousAt (deriv fun s => e (δ s)) t₀ :=
      (h1.continuousAt_fderiv one_ne_zero).clm_apply continuousAt_const
    set M := ‖deriv (fun s => e (δ s)) t₀‖ + 1 with hM
    have hM0 : 0 < M := by positivity
    refine ⟨{t | (δ t ∈ e.source ∧ e (δ t) ∈ closedBall (e (δ t₀)) R) ∧
      ‖deriv (fun s => e (δ s)) t‖ < M}, ?_, ?_⟩
    · refine inter_mem ((hδ.continuous.continuousAt.eventually
        (e.open_source.mem_nhds hs)).and ?_) (h2.norm.eventually (gt_mem_nhds (lt_add_one _)))
      exact ((e.continuousAt hs).comp (f := δ) hδ.continuous.continuousAt).eventually
        (closedBall_mem_nhds _ hR)
    · filter_upwards [h e hea _ hb (isCompact_closedBall _ _) (ε / (2 * M)) (by positivity)]
        with n hn t ht
      have hmd := hδ.mdifferentiable one_ne_zero t
      rw [fv_chart _ hea hmd ht.1.1, fv_chart _ hea hmd ht.1.1, ch_cv, ch_cv]
      refine (hn _ ht.1.2 _).trans ?_
      calc ε / (2 * M) * ‖deriv (fun s => e (δ s)) t‖ ≤ ε / (2 * M) * M :=
            mul_le_mul_of_nonneg_left (le_of_lt ht.2) (by positivity)
        _ = ε / 2 := by field_simp
  have hunif : ∀ᶠ n in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fv (cv (b n)) δ t - fv (cv a) δ t‖ ≤ ε / 2 := by
    choose V hV hVn using hloc
    obtain ⟨T, -, hT⟩ := isCompact_Icc.elim_nhds_subcover (s := Icc (0 : ℝ) 1) V fun t _ => hV t
    filter_upwards [(Filter.eventually_all_finset T).2 fun t _ => hVn t] with n hn t ht
    obtain ⟨s, hs, hst⟩ := mem_iUnion₂.1 (hT ht)
    exact hn s hs t hst
  filter_upwards [hunif] with n hn
  rw [dist_eq_norm, ← fP_cv, ← fP_cv, fP, fP, ← intervalIntegral.integral_sub
    (((isCl_cv _).continuous_fv hδ).intervalIntegrable _ _)
    (((isCl_cv _).continuous_fv hδ).intervalIntegrable _ _)]
  have h3 := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
    (C := ε / 2) (f := fun t => fv (cv (b n)) δ t - fv (cv a) δ t) fun t ht => by
      rw [uIoc_of_le zero_le_one] at ht
      exact hn t ⟨ht.1.le, ht.2⟩
  simp only [sub_zero, abs_one, mul_one] at h3
  linarith

/-! ## Uniform bounds -/

/-- **along converging structures the saddle connections are bounded below** -/
theorem saddle_lb (h : Conv b a) (hp : Function.Injective p₀) :
    ∃ ε > 0, ∀ᶠ n in atTop, ∀ ℓ ∈ saddleLengths (b n), ε ≤ ℓ := by
  refine exists_thick fun i => ?_
  let e := chartAt ℂ (p₀ i)
  have he : e ∈ atlas ℂ S₀ := chart_mem_atlas ℂ _
  have hi : p₀ i ∈ e.source := mem_chart_source ℂ _
  let O : Set S₀ := (p₀ '' {i}ᶜ)ᶜ
  have hO : IsOpen O := (Set.toFinite _).isClosed.isOpen_compl
  have hiO : p₀ i ∈ O := by
    rintro ⟨j, hj, hji⟩
    exact hj (hp hji)
  have hnh : e.target ∩ e.symm ⁻¹' O ∈ 𝓝 (e (p₀ i)) :=
    (e.isOpen_inter_preimage_symm hO).mem_nhds
      ⟨e.map_source hi, by change e.symm _ ∈ O; rw [e.left_inv hi]; exact hiO⟩
  obtain ⟨R, hR, hRs⟩ := Metric.nhds_basis_closedBall.mem_iff.1 hnh
  have hRt : closedBall (e (p₀ i)) R ⊆ e.target := fun z hz => (hRs hz).1
  have hRp : ∀ z ∈ closedBall (e (p₀ i)) R, e.symm z ∈ range p₀ → z = e (p₀ i) := by
    rintro z hz ⟨j, hj⟩
    have hji : j = i := by
      by_contra hne
      exact (hRs hz).2 ⟨j, hne, hj⟩
    rw [← hji, hj, e.right_inv (hRt hz)]
  set K := closedBall (e (p₀ i)) R \ ball (e (p₀ i)) (R / 2) with hK
  have hKc : IsCompact K := (isCompact_closedBall _ _).diff isOpen_ball
  obtain ⟨l, hl, hlb⟩ := exists_lower a he hKc (fun z hz => hRt hz.1) fun z hz hzp =>
    hz.2 (hRp z hz.1 hzp ▸ mem_ball_self (half_pos hR))
  refine ⟨l / 2 * (R / 2), by positivity, ?_⟩
  filter_upwards [h e he K (fun z hz => hRt hz.1) hKc (l / 2) (half_pos hl)] with n hn γ v hγ h0
  refine Sat10Top.saddle_lb_of_annulus he hi hR (half_pos hl) hRt hRp (fun z hz v => ?_) hγ h0
  have h1 := hn z hz v
  have h2 := hlb z hz v
  have h3 : ‖cvL a e z v‖ ≤ ‖cvL (b n) e z v‖ + ‖cvL (b n) e z v - cvL a e z v‖ := by
    rw [← norm_neg (cvL (b n) e z v - cvL a e z v)]
    refine le_trans (le_of_eq ?_) (norm_add_le _ _)
    congr 1; ring
  have h4 : Sat10Top.eta (b n) e z v = cvL (b n) e z v := by
    rw [Sat10Top.eta_apply, cvL_apply]; rfl
  rw [h4]
  linarith

/-- **the primitives of the differences tend to zero uniformly** -/
theorem unif_small (hm : 0 < m) (h : Conv b a) (h' : Conv c a) {u : ℕ → S₀ → ℂ}
    (hu : ∀ n, ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 (u n)) (hd : ∀ n, cv (b n) = cv (c n) + dm (u n))
    (h0 : ∀ n i, u n (p₀ i) = 0) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ n in atTop, ∀ x, ‖u n x‖ < ε := by
  -- the oscillation is locally small
  have hosc : ∀ x, ∃ O ∈ 𝓝 x, ∀ ε > 0, ∀ᶠ n in atTop, ∀ y ∈ O, ‖u n y - u n x‖ ≤ ε := by
    intro x
    set e := chartAt ℂ x with hed
    have he : e ∈ atlas ℂ S₀ := chart_mem_atlas ℂ _
    have hx : x ∈ e.source := mem_chart_source ℂ _
    obtain ⟨R, hR, hb⟩ := Metric.nhds_basis_closedBall.mem_iff.1
      (e.open_target.mem_nhds (e.map_source hx))
    refine ⟨e.source ∩ e ⁻¹' ball (e x) R, (e.isOpen_inter_preimage isOpen_ball).mem_nhds
      ⟨hx, mem_ball_self (x := e x) hR⟩, fun ε hε => ?_⟩
    filter_upwards [h e he _ hb (isCompact_closedBall _ _) (ε / (2 * R)) (by positivity),
      h' e he _ hb (isCompact_closedBall _ _) (ε / (2 * R)) (by positivity)] with n h1 h2 y hy
    have h3 := (convex_ball (e x) R).norm_image_sub_le_of_norm_hasFDerivWithin_le
      (f := fun z => u n (e.symm z)) (f' := fun z => (dm (u n) (e.symm z)).comp (dm e.symm z))
      (C := ε / R) (fun z hz => ?_) (fun z hz => ?_) (mem_ball_self hR) hy.2
    · simp only [e.left_inv hx, e.left_inv hy.1] at h3
      refine h3.trans ?_
      have h4 : ‖e y - e x‖ ≤ R := by rw [← dist_eq_norm]; exact (le_of_lt hy.2)
      calc ε / R * ‖e y - e x‖ ≤ ε / R * R := mul_le_mul_of_nonneg_left h4 (by positivity)
        _ = ε := by field_simp
    · have hzt := hb (ball_subset_closedBall hz)
      exact (hd_iff.1 ((HD.of_contMDiffAt (hu n _)).comp
        (HD.of_contMDiffAt (contMDiffAt_cs he hzt)))).hasFDerivWithinAt
    · refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
      have e1 : (dm (u n) (e.symm z)).comp (dm e.symm z) v =
          (cvL (b n) e z v - cvL a e z v) - (cvL (c n) e z v - cvL a e z v) := by
        rw [← ch_cv (b n), ← ch_cv (c n), hd n]
        change _ = ((cv (c n) (e.symm z) (dm e.symm z v) + dm (u n) (e.symm z) (dm e.symm z v)) - _)
          - (cv (c n) (e.symm z) (dm e.symm z v) - _)
        simp only [ContinuousLinearMap.comp_apply]
        ring
      rw [e1]
      refine (norm_sub_le _ _).trans ((add_le_add (h1 z (ball_subset_closedBall hz) v)
        (h2 z (ball_subset_closedBall hz) v)).trans (le_of_eq ?_))
      field_simp; ring
  choose O hO hOn using hosc
  -- pointwise convergence is clopen
  have hpt : ∀ x, Tendsto (fun n => u n x) atTop (𝓝 0) := by
    let A : Set S₀ := {x | Tendsto (fun n => u n x) atTop (𝓝 0)}
    have hA : ∀ x, ∀ y ∈ O x, x ∈ A ↔ y ∈ A := fun x y hy => by
      have h1 : Tendsto (fun n => u n y - u n x) atTop (𝓝 0) := by
        rw [Metric.tendsto_nhds]
        intro ε hε
        filter_upwards [hOn x (ε / 2) (half_pos hε)] with n hn
        rw [dist_zero_right]
        linarith [hn y hy]
      constructor
      · intro hx
        have := h1.add hx
        change Tendsto (fun n => u n y) atTop (𝓝 0)
        simpa using this
      · intro hy'
        have := (show Tendsto (fun n => u n y) atTop (𝓝 0) from hy').sub h1
        change Tendsto (fun n => u n x) atTop (𝓝 0)
        simpa using this
    have hAc : IsClopen A := by
      refine ⟨isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 fun x hx => ?_),
        isOpen_iff_mem_nhds.2 fun x hx => ?_⟩
      · filter_upwards [hO x] with y hy hyA using hx ((hA x y hy).2 hyA)
      · filter_upwards [hO x] with y hy using (hA x y hy).1 hx
    have h1 := hAc.eq_univ ⟨p₀ ⟨0, hm⟩, by
      change Tendsto _ _ _
      simp only [h0]; exact tendsto_const_nhds⟩
    exact fun x => h1.ge (mem_univ x)
  obtain ⟨T, -, hT⟩ := isCompact_univ.elim_nhds_subcover O fun x _ => hO x
  filter_upwards [(Filter.eventually_all_finset T).2 fun x _ => hOn x (ε / 2) (half_pos hε),
    (Filter.eventually_all_finset T).2 fun x _ =>
      (Metric.tendsto_nhds.1 (hpt x)) (ε / 2) (half_pos hε)] with n h1 h2 y
  obtain ⟨x, hx, hxy⟩ := mem_iUnion₂.1 (hT (mem_univ y))
  have h3 := h1 x hx y hxy
  have h4 := h2 x hx
  rw [dist_zero_right] at h4
  calc ‖u n y‖ = ‖(u n y - u n x) + u n x‖ := by rw [sub_add_cancel]
    _ ≤ _ := norm_add_le _ _
    _ < ε := by linarith

/-! ## Isomorphisms -/

/-- **near structures with the same relative periods are isomorphic**, by maps that are close to the
identity near a given regular point -/
theorem eventually_iso (hm : 0 < m) (hinj : Function.Injective p₀) (h : Conv b a) (h' : Conv c a)
    (hper : ∀ n δ, Adm p₀ δ → (b n).pathPeriod δ = (c n).pathPeriod δ) {x : S₀}
    (hx : x ∉ range p₀) : ∃ V ∈ 𝓝 x, ∃ u : ℕ → ℝ, Tendsto u atTop (𝓝 0) ∧ ∀ᶠ n in atTop,
      ∃ f : S₀ ≃ₜ S₀, IsAffineHomeo (b n) (c n) 1 f ∧ ∀ y ∈ V, dR (c n) y (f y) ≤ u n := by
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  -- the functions
  have hex : ∀ n, ∃ u : S₀ → ℂ, ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 u ∧
      dm u = cv (b n) + (-1 : ℂ) • cv (c n) ∧ ∀ i, u (p₀ i) = 0 := fun n =>
    exists_exact' hm (b n) ((isCl_cv _).add ((isCl_cv _).smul _)) fun δ hδ => by
      rw [fP_add (isCl_cv _) ((isCl_cv _).smul _) hδ.1, fP_smul, fP_cv, fP_cv, hper n δ hδ]; ring
  choose u hu hud hu0 using hex
  have hd : ∀ n, cv (b n) = cv (c n) + dm (u n) := fun n => by rw [hud]; module
  -- the scale
  obtain ⟨ε₁, hε₁, hs₁⟩ := saddle_lb h hinj
  obtain ⟨ε₂, hε₂, hs₂⟩ := saddle_lb h' hinj
  -- a neighbourhood of `x` away from the marked points
  obtain ⟨V, hV, hVc, hVp⟩ : ∃ V ∈ 𝓝 x, IsClosed V ∧ ∀ i, p₀ i ∉ V := by
    obtain ⟨V, hV, hVo, hVc⟩ := local_compact_nhds ((isOpen_unmarked p₀).mem_nhds hx)
    exact ⟨V, hV, hVc.isClosed, fun i hi => hVo hi (mem_range_self i)⟩
  have hfar : ∀ i, ∃ δ > 0, ∀ᶠ n in atTop, ∀ y ∈ V, ENNReal.ofReal δ ≤ flatDist (b n) (p₀ i) y :=
    fun i => by
      obtain ⟨O', hO', δ, hδ, h1⟩ := h.far (p₀ i) (hVc.isOpen_compl.mem_nhds (hVp i))
      exact ⟨δ, hδ, h1.mono fun n hn y hy => hn _ (mem_of_mem_nhds hO') y (not_not.2 hy)⟩
  choose δ hδ hδn using hfar
  obtain ⟨δ₀, hδ₀, hδle⟩ : ∃ δ₀ > 0, ∀ i, δ₀ ≤ δ i := by
    obtain ⟨i₀, h₀⟩ := Finite.exists_min δ
    exact ⟨δ i₀, hδ i₀, h₀⟩
  obtain ⟨r, hr, h1, h2, h3⟩ : ∃ r > 0, 50 * r ≤ ε₁ ∧ 50 * r ≤ ε₂ ∧ 3 * r < δ₀ := by
    refine ⟨min (min (ε₁ / 50) (ε₂ / 50)) (δ₀ / 4), by positivity, ?_, ?_, ?_⟩
    · have := (min_le_left (min (ε₁ / 50) (ε₂ / 50)) (δ₀ / 4)).trans (min_le_left _ _); linarith
    · have := (min_le_left (min (ε₁ / 50) (ε₂ / 50)) (δ₀ / 4)).trans (min_le_right _ _); linarith
    · have := min_le_right (min (ε₁ / 50) (ε₂ / 50)) (δ₀ / 4); linarith
  have hsup : ∀ n, BddAbove (range fun y => ‖u n y‖) := fun n =>
    (isCompact_range (hu n).continuous.norm).bddAbove
  refine ⟨V, hV, fun n => ⨆ y, ‖u n y‖, ?_, ?_⟩
  · rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [unif_small hm h h' hu hd hu0 (half_pos hε)] with n hn
    have h4 : (⨆ y, ‖u n y‖) ≤ ε / 2 := by
      have : Nonempty S₀ := inferInstance
      exact ciSup_le fun y => (hn y).le
    have h5 : 0 ≤ ⨆ y, ‖u n y‖ := Real.iSup_nonneg fun y => norm_nonneg _
    rw [dist_zero_right, Real.norm_of_nonneg h5]
    linarith
  · filter_upwards [unif_small hm h h' hu hd hu0 (by positivity : 0 < r / 8), hs₁, hs₂,
      eventually_all.2 hδn] with n k1 k2 k3 k4
    obtain ⟨N⟩ := natCharts_of_saddle hinj (b n) hr fun ℓ hℓ => h1.trans (k2 ℓ hℓ)
    obtain ⟨N'⟩ := natCharts_of_saddle hinj (c n) hr fun ℓ hℓ => h2.trans (k3 ℓ hℓ)
    have H : Pr (b n) (c n) r (u n) := ⟨hr, hu n, hd n, hu0 n, k1⟩
    obtain ⟨f, hf, hfd⟩ := H.exists_iso hm N N'
    refine ⟨f, hf, fun y hy => ?_⟩
    have hyO : y ∈ Out N (3 * r) := fun i hi hiR => by
      by_contra hcon
      push Not at hcon
      have h4 := flatDist_chart_le (b n) (N.hc i)
        (ball_subset_closedBall.trans (N.hball i)) (N.hω i) hiR
      rw [(N.c i).left_inv hi, ← N.hp0 i, (N.c i).left_inv (N.hp i)] at h4
      have h5 := (k4 i y hy).trans h4
      rw [ENNReal.ofReal_le_ofReal_iff (by positivity)] at h5
      linarith [hδle i]
    have h6 := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hfd y hyO)
    rw [ENNReal.toReal_ofReal (norm_nonneg _)] at h6
    exact h6.trans (le_ciSup (hsup n) y)

/-! ## Generators of the relative homology -/

/-- (D) finitely many relative paths that generate `H₁(S₀, Σ; ℤ)`: the class of a relative path is
an integral combination of their classes, tested on all closed forms -/
structure Gens (p₀ : Fin m → S₀) {d : ℕ} (γ : Fin d → ℝ → S₀) : Prop where
  adm : ∀ j, Adm p₀ (γ j)
  gen : ∀ δ, Adm p₀ δ → ∃ n : Fin d → ℤ, ∀ ξ : FF S₀, IsCl ξ → fP ξ δ = ∑ j, n j * fP ξ (γ j)

variable {d : ℕ} {γ : Fin d → ℝ → S₀}

/-- triviality on the generators is triviality -/
lemma Gens.tor (hγ : Gens p₀ γ) {b c : TranslationStructure S₀ p₀ κ} {f : S₀ ≃ₜ S₀}
    (hf : IsAffineHomeo b c 1 f) (h : ∀ j, SameP p₀ κ (fun t => f (γ j t)) (γ j)) :
    Tor p₀ κ f := fun δ hδ e => by
  obtain ⟨n, hn⟩ := hγ.gen δ hδ
  have hfc := (aff_c1 hf).1
  rw [← fP_cv, ← fP_pul hfc hδ.1, hn _ ((isCl_cv e).pul hfc), ← fP_cv, hn _ (isCl_cv e)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [fP_pul hfc (hγ.adm j).1, fP_cv, fP_cv, h j e]

/-- the periods along the generators determine all relative periods -/
lemma Gens.period (hγ : Gens p₀ γ) {b c : TranslationStructure S₀ p₀ κ}
    (h : ∀ j, b.pathPeriod (γ j) = c.pathPeriod (γ j)) {δ : ℝ → S₀} (hδ : Adm p₀ δ) :
    b.pathPeriod δ = c.pathPeriod δ := by
  obtain ⟨n, hn⟩ := hγ.gen δ hδ
  rw [← fP_cv, ← fP_cv, hn _ (isCl_cv b), hn _ (isCl_cv c)]
  exact Finset.sum_congr rfl fun j _ => by rw [fP_cv, fP_cv, h j]

/-- **near structures with the same relative periods are isomorphic, trivially on the relative
homology** -/
theorem near_rigid (hm : 0 < m) (hinj : Function.Injective p₀) (hγ : Gens p₀ γ) (h : Conv b a)
    (h' : Conv c a) (hper : ∀ n j, (b n).pathPeriod (γ j) = (c n).pathPeriod (γ j)) :
    ∀ᶠ n in atTop, Iso₀ (b n) (c n) := by
  obtain ⟨x, hx⟩ := exists_regular p₀
  obtain ⟨V, hV, u, hul, hev⟩ := eventually_iso hm hinj h h'
    (fun n δ hδ => hγ.period (hper n) hδ) hx
  by_contra hcon
  obtain ⟨φ, hφ, hh⟩ := extraction_of_frequently_atTop
    ((not_eventually.1 hcon).and_eventually hev)
  choose hno f hf hfd using hh
  have hφt := hφ.tendsto_atTop
  let l : Ultrafilter ℕ := Ultrafilter.of atTop
  have hl : (l : Filter ℕ) ≤ atTop := Ultrafilter.of_le atTop
  obtain ⟨f₀, hf₀, hc⟩ := limit_aff (h.subseq hφt) (h'.subseq hφt) hf l hl
  have h1 : ∀ y ∈ V, f₀ y = y := fun y hy =>
    tendsto_nhds_unique (hc.pointwise y) ((h'.subseq hφt).tendsto_of_dR hl
      ((hul.comp hφt).mono_left hl) (Eventually.of_forall fun n => hfd n y hy))
  have h2 : ∀ y, f₀ y = y := eq_id_of_germ hf₀ (x₀ := x)
    (by filter_upwards [hV] with y hy using h1 y hy)
  have h3 := Filter.eventually_all.2 fun j => same_of_limit hf hf₀ hc (hγ.adm j)
  obtain ⟨n, hn⟩ := h3.exists
  refine hno n ⟨f n, hf n, hγ.tor (hf n) fun j e => ?_⟩
  have := hn j e
  simpa only [h2] using this

/-! ## Period coordinates -/

/-- (D) closed forms that vanish near the marked points, dual to the paths `γ` -/
def Dual (p₀ : Fin m → S₀) (γ : Fin d → ℝ → S₀) (θ : Fin d → FF S₀) : Prop :=
  (∀ i, θ i ∈ VF p₀) ∧ ∀ i j, fP (θ i) (γ j) = if i = j then 1 else 0

/-- the periods of a structure of the linear family along the generators -/
lemma Dual.period {θ : Fin d → FF S₀} (hθ : Dual p₀ γ θ) (hγ : Gens p₀ γ) {ε : ℝ}
    {B : (Fin d → ℂ) → TranslationStructure S₀ p₀ κ} (hB : LinFam a θ ε B) {v : Fin d → ℂ}
    (hv : ‖v‖ < ε) (j : Fin d) : (B v).pathPeriod (γ j) = a.pathPeriod (γ j) + v j := by
  rw [hB.period hv (hγ.adm j).1]
  simp [hθ.2]

/-- **period coordinates**: every structure near a member `B v₀` of the linear family is isomorphic,
trivially on the relative homology, to the member `B v` with the same relative periods; and
`v → v₀` -/
theorem near_lin (hm : 0 < m) (hinj : Function.Injective p₀) (hγ : Gens p₀ γ) {θ : Fin d → FF S₀}
    (hθ : Dual p₀ γ θ) {ε : ℝ} {B : (Fin d → ℂ) → TranslationStructure S₀ p₀ κ}
    (hB : LinFam a θ ε B) {v₀ : Fin d → ℂ} (hv₀ : ‖v₀‖ < ε) (h : Conv b (B v₀)) :
    Tendsto (fun n j => (b n).pathPeriod (γ j) - a.pathPeriod (γ j)) atTop (𝓝 v₀) ∧
      ∀ᶠ n in atTop, Iso₀ (b n) (B fun j => (b n).pathPeriod (γ j) - a.pathPeriod (γ j)) := by
  set v : ℕ → Fin d → ℂ := fun n j => (b n).pathPeriod (γ j) - a.pathPeriod (γ j) with hvd
  have hv : Tendsto v atTop (𝓝 v₀) := tendsto_pi_nhds.2 fun j => by
    have := (tendsto_period h (hγ.adm j).1).sub_const (a.pathPeriod (γ j))
    rwa [hθ.period hγ hB hv₀, add_sub_cancel_left] at this
  refine ⟨hv, ?_⟩
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hv.norm.eventually (gt_mem_nhds hv₀))
  have hs := tendsto_add_atTop_nat N
  have h1 := near_rigid hm hinj hγ (h.subseq hs)
    (hB.conv (v := fun n => v (n + N)) (fun n => hN _ (Nat.le_add_left N n)) hv₀ (hv.comp hs))
    fun n j => by
      rw [hθ.period hγ hB (hN _ (Nat.le_add_left N n))]
      simp [v]
  obtain ⟨M, hM⟩ := eventually_atTop.1 h1
  filter_upwards [eventually_ge_atTop (M + N)] with n hn
  have := hM (n - N) (by omega)
  rwa [Nat.sub_add_cancel (by omega)] at this

end Sat19
end RationalBilliards
