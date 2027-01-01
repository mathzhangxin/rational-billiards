/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec14_Billiards.SaddlesAsArcs

/-!
# Primitives of converging structures, and lifts to the cone disk

For the step "Continuity" of the count of saddle connections.  Structures `a n → a₀` on one surface
(`Sec13.Conv`).

* `NearPrims`, `exists_nearPrims`: near every point, marked or not, the forms of `a n` and `a₀`
  have primitives that vanish at the point and converge uniformly;
* `exp_lift`: a short path that starts at a marked point lifts to the developed cone disk;
  `exists_near_lift`: a point `y` close to a marked point `p` is `e w` with `w ^ (k + 1)` the value
  of the primitive at `y`, uniformly in `n`; so the primitive vanishes at `p` only;
* `path_diff`: two paths with the same initial point that converge to one path have, up to the time
  `T`, periods that differ by the difference of the primitive at their final points.
-/

open Set Filter Topology Metric Dynamics
open scoped Manifold MatrixGroups ENNReal

namespace RationalBilliards
namespace Sat18Cnt
namespace SaddleLimits

open Moduli Sat11Top Sat12Com Sat13 Sec13 TauCeti.RiemannSurface

set_option linter.unusedSectionVars false

variable {S₀ : Type} [TopologicalSpace S₀] [T2Space S₀] [CompactSpace S₀] [ConnectedSpace S₀]
  [bc : ChartedSpace ℂ S₀] [IsManifold 𝓘(ℝ, ℂ) ((⊤ : ℕ∞) : WithTop ℕ∞) S₀] {m : ℕ}
  {p₀ : Fin m → S₀} {κ : Fin m → ℕ}
  {a : ℕ → TranslationStructure S₀ p₀ κ} {a₀ : TranslationStructure S₀ p₀ κ}

/-! ### Primitives -/

/-- (D) primitives of `a₀` and `a n` on the neighbourhood `O` of `x`, zero at `x`, that converge
uniformly -/
structure NearPrims (a : ℕ → TranslationStructure S₀ p₀ κ) (a₀ : TranslationStructure S₀ p₀ κ)
    (x : S₀) (O : Set S₀) (P₀ : S₀ → ℂ) (P : ℕ → S₀ → ℂ) : Prop where
  isOpen : IsOpen O
  mem : x ∈ O
  prim₀ : ∀ y ∈ O, IsPrimAt a₀ P₀ y
  zero₀ : P₀ x = 0
  prim : ∀ n, ∀ y ∈ O, IsPrimAt (a n) (P n) y
  zero : ∀ n, P n x = 0
  unif : ∀ ε > 0, ∀ᶠ n in atTop, ∀ y ∈ O, ‖P n y - P₀ y‖ ≤ ε

theorem exists_nearPrims (h : Conv a a₀) (x : S₀) : ∃ O P₀ P, NearPrims a a₀ x O P₀ P := by
  set c := chartAt ℂ x with hcd
  have hc : c ∈ atlas ℂ S₀ := chart_mem_atlas ℂ x
  have hxs : x ∈ c.source := mem_chart_source ℂ x
  obtain ⟨R, hR, hbt⟩ := Metric.nhds_basis_closedBall.mem_iff.1
    (c.open_target.mem_nhds (c.map_source hxs))
  obtain ⟨Φ₀, h0, hΦ₀⟩ := exists_dev a₀ hc hR hbt
  choose Φ hz hΦ using fun n => exists_dev (a n) hc hR hbt
  refine ⟨c.source ∩ c ⁻¹' ball (c x) R, fun y => Φ₀ (c y), fun n y => Φ n (c y),
    c.isOpen_inter_preimage isOpen_ball, ⟨hxs, mem_ball_self (x := c x) hR⟩,
    fun y hy => isPrimAt_dev hc hy.1 (hΦ₀ _ hy.2), h0,
    fun n y hy => isPrimAt_dev hc hy.1 (hΦ n _ hy.2), hz, fun ε hε => ?_⟩
  filter_upwards [h c hc _ hbt (isCompact_closedBall _ _) (ε / R) (by positivity)] with n hn y hy
  have h1 := (convex_ball (c x) R).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (f := fun z => Φ n z - Φ₀ z) (f' := fun z => cvL (a n) c z - cvL a₀ c z) (C := ε / R)
    (fun z hz => ((hΦ n z hz).sub (hΦ₀ z hz)).hasFDerivWithinAt)
    (fun z hz => ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v =>
      hn z (ball_subset_closedBall hz) v) (mem_ball_self hR) hy.2
  rw [hz n, h0, sub_zero, sub_zero] at h1
  refine h1.trans ?_
  have h2 : ‖c y - c x‖ ≤ R := by rw [← dist_eq_norm]; exact (mem_ball.1 hy.2).le
  calc ε / R * ‖c y - c x‖ ≤ ε / R * R := by gcongr
    _ = ε := by field_simp

namespace NearPrims

variable {x : S₀} {O : Set S₀} {P₀ : S₀ → ℂ} {P : ℕ → S₀ → ℂ}

lemma mono (h : NearPrims a a₀ x O P₀ P) {O' : Set S₀} (hO : IsOpen O') (hx : x ∈ O')
    (hs : O' ⊆ O) : NearPrims a a₀ x O' P₀ P :=
  ⟨hO, hx, fun y hy => h.prim₀ y (hs hy), h.zero₀, fun n y hy => h.prim n y (hs hy), h.zero,
    fun ε hε => (h.unif ε hε).mono fun _ hn y hy => hn y (hs hy)⟩

lemma tendsto (h : NearPrims a a₀ x O P₀ P) {l : Filter ℕ} (hl : l ≤ atTop) {y : ℕ → S₀} {y₀ : S₀}
    (hy₀ : y₀ ∈ O) (hy : Tendsto y l (𝓝 y₀)) : Tendsto (fun n => P n (y n)) l (𝓝 (P₀ y₀)) := by
  have h1 : Tendsto (fun n => P₀ (y n)) l (𝓝 (P₀ y₀)) :=
    (IsPrimAt.continuousAt (h.prim₀ _ hy₀)).tendsto.comp hy
  rw [Metric.tendsto_nhds] at h1 ⊢
  intro ε hε
  filter_upwards [h1 (ε / 2) (half_pos hε), hl (h.unif (ε / 4) (by linarith)),
    hy.eventually (h.isOpen.mem_nhds hy₀)] with n h2 h3 h4
  have h5 := h3 _ h4
  rw [← dist_eq_norm] at h5
  linarith [dist_triangle (P n (y n)) (P₀ (y n)) (P₀ y₀)]

end NearPrims

/-! ### Lifts to the cone disk -/

/-- the development of a `C¹` path in the natural coordinates -/
lemma dev_path {b : TranslationStructure S₀ p₀ κ} {𝓛 : FlatLoc S₀ (range p₀)} (h𝓛 : IsNatural b 𝓛)
    {δ : ℝ → S₀} (hδ : ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) 1 δ) (t₀ : ℝ) :
    ∀ᶠ t in 𝓝 t₀, 𝓛.c (δ t₀) (δ t) ^ (𝓛.k (δ t₀) + 1) =
      (∫ s in (0 : ℝ)..t, pathVelocity b δ s) - ∫ s in (0 : ℝ)..t₀, pathVelocity b δ s :=
  Usc.Sys.dev_path h𝓛 hδ t₀

/-- the cone disk at a marked point exists up to the length of the shortest saddle connection -/
lemma exists_cone {b : TranslationStructure S₀ p₀ κ} {𝓛 : FlatLoc S₀ (range p₀)}
    (h𝓛 : IsNatural b 𝓛) {s : ℝ} (hs0 : 0 < s) (hs : Thick b s) (i : Fin m) :
    ∃ e, Exp 𝓛 (p₀ i) e (rt (𝓛.k (p₀ i)) s) := by
  refine cone_exp (Z := range p₀) (σ := s) (fun p hpZ R e ζ hR he hζ hb => ?_) ⟨i, rfl⟩
    (rt_pos _ hs0) (rt_pow _ hs0.le).le
  subst hζ
  obtain ⟨γ, hγ⟩ := saddle_of_bad h𝓛 hpZ (norm_pos_iff.1 hR) he hb
  exact (hs _ ⟨γ, _, hγ, rfl⟩).trans (norm_pow _ _).le

/-- **a short path that starts at a marked point lifts to the cone disk** -/
theorem exp_lift {b : TranslationStructure S₀ p₀ κ} {𝓛 : FlatLoc S₀ (range p₀)}
    (h𝓛 : IsNatural b 𝓛) {s : ℝ} (hs0 : 0 < s) {δ : ℝ → S₀} (hδs : ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) 1 δ)
    {e : ℂ → S₀} (he : Exp 𝓛 (δ 0) e (rt (𝓛.k (δ 0)) s))
    (hsm : ∀ t ∈ Icc (0 : ℝ) 1, ‖∫ r in (0 : ℝ)..t, pathVelocity b δ r‖ < s) :
    ∃ w : ℂ, ‖w‖ < rt (𝓛.k (δ 0)) s ∧
      w ^ (𝓛.k (δ 0) + 1) = ∫ r in (0 : ℝ)..1, pathVelocity b δ r ∧ e w = δ 1 := by
  set D : ℝ → ℂ := fun t => ∫ r in (0 : ℝ)..t, pathVelocity b δ r with hD
  have hfc := continuous_pathVelocity b hδs
  have hDc : Continuous D := intervalIntegral.continuous_primitive
    (fun _ _ => hfc.intervalIntegrable _ _) 0
  have hD0 : D 0 = 0 := intervalIntegral.integral_same
  set p := δ 0 with hp
  set K := 𝓛.k p with hK
  -- the times at which the path is developed
  let A : Set ℝ := {t | ∃ w : ℂ, w ^ (K + 1) = D t ∧ e w = δ t}
  have hball : ∀ t ∈ Icc (0 : ℝ) 1, ∀ w : ℂ, w ^ (K + 1) = D t → ‖w‖ < rt K s := fun t ht w hw => by
    rw [lt_rt K hs0.le, ← norm_pow, hw]; exact hsm t ht
  have hopen : ∀ t ∈ Icc (0 : ℝ) 1, t ∈ A → ∀ᶠ t' in 𝓝 t, t' ∈ A := by
    rintro t ht ⟨w₀, hw₀, hew₀⟩
    have hwb := hball t ht w₀ hw₀
    have hdev := dev_path h𝓛 hδs t
    by_cases h0 : w₀ = 0
    · -- at the centre
      subst h0
      have hpt : δ t = p := by rw [← hew₀, he.zero]
      have hDt : D t = 0 := by rw [← hw₀, zero_pow (Nat.succ_ne_zero _)]
      have h1 : Tendsto (fun t' => 𝓛.c p (δ t')) (𝓝 t) (𝓝 0) := by
        have h2 : ContinuousAt (fun t' => 𝓛.c p (δ t')) t :=
          ((𝓛.c p).continuousAt (by rw [hpt]; exact 𝓛.mem p)).comp hδs.continuous.continuousAt
        have h3 := h2.tendsto
        rwa [hpt, 𝓛.c_self] at h3
      have h4 : ∀ᶠ t' in 𝓝 t, δ t' ∈ (𝓛.c p).source :=
        hδs.continuous.continuousAt.eventually
          ((𝓛.c p).open_source.mem_nhds (by rw [hpt]; exact 𝓛.mem p))
      filter_upwards [hdev, h1.eventually he.germ, h4] with t' h5 h6 h7
      refine ⟨𝓛.c p (δ t'), ?_, by rw [h6, (𝓛.c p).left_inv h7]⟩
      rw [hpt] at h5
      rw [hK, h5]
      change D t' - D t = D t'
      rw [hDt, sub_zero]
    · -- off the centre
      have hsol := he.sol w₀ (mem_ball_zero_iff.2 hwb) h0
      have hy : e w₀ ∉ range p₀ := hsol.notMem
      have hW0 : w₀ ^ (K + 1) ≠ 0 := pow_ne_zero _ h0
      let r : ℝ → ℂ := fun t' => w₀ * (D t' / w₀ ^ (K + 1)) ^ (((K + 1 : ℕ) : ℂ)⁻¹)
      have hr : ∀ t', r t' ^ (K + 1) = D t' := fun t' => by
        simp only [r]
        rw [mul_pow, Complex.cpow_nat_inv_pow _ (Nat.succ_ne_zero K)]
        field_simp
      have hr0 : r t = w₀ := by
        simp only [r]; rw [← hw₀, div_self hW0, Complex.one_cpow, mul_one]
      have hrc : ContinuousAt r t := by
        refine continuousAt_const.mul (ContinuousAt.cpow (hDc.continuousAt.div_const _)
          continuousAt_const ?_)
        rw [← hw₀, div_self hW0]; exact Complex.one_mem_slitPlane
      have h1 : Tendsto r (𝓝 t) (𝓝 w₀) := by have := hrc.tendsto; rwa [hr0] at this
      have hsrc : (𝓛.c (e w₀)).source ∈ 𝓝 (e w₀) := (𝓛.c _).open_source.mem_nhds (𝓛.mem _)
      filter_upwards [hdev, h1.eventually hsol.dev, h1.eventually (hsol.cont.eventually hsrc),
        hδs.continuous.continuousAt.eventually (by rw [← hew₀]; exact hsrc)] with t' h2 h3 h4 h5
      refine ⟨r t', hr t', (𝓛.c (e w₀)).injOn h4 h5 ?_⟩
      rw [← hew₀, 𝓛.k_zero _ hy, zero_add, pow_one] at h2
      rw [h3, h2, hr, hw₀]
  have hclosed : IsClosed (Icc (0 : ℝ) 1 ∩ A) := by
    refine isSeqClosed_iff_isClosed.1 fun u t hu hut => ?_
    have ht : t ∈ Icc (0 : ℝ) 1 := isClosed_Icc.mem_of_tendsto hut (Eventually.of_forall
      fun n => (hu n).1)
    refine ⟨ht, ?_⟩
    choose w hw hew using fun n => (hu n).2
    obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_isMaxOn
      ⟨0, le_rfl, zero_le_one⟩ hDc.norm.continuousOn
    have hwM : ∀ n, w n ∈ closedBall (0 : ℂ) (rt K ‖D M‖) := fun n => by
      rw [mem_closedBall_zero_iff]
      refine le_of_pow_le_pow_left₀ (Nat.succ_ne_zero K)
        (Real.rpow_nonneg (norm_nonneg _) _) ?_
      rw [Nat.succ_eq_add_one, ← norm_pow, hw, rt_pow K (norm_nonneg _)]
      exact hM.2 (hu n).1
    obtain ⟨w', -, φ, hφ, hφw⟩ := (isCompact_closedBall _ _).tendsto_subseq hwM
    have h1 : w' ^ (K + 1) = D t := by
      refine tendsto_nhds_unique (hφw.pow (K + 1)) ?_
      have h2 := (hDc.tendsto t).comp (hut.comp hφ.tendsto_atTop)
      exact h2.congr fun n => (hw (φ n)).symm
    refine ⟨w', h1, ?_⟩
    have h2 := (he.continuousAt (mem_ball_zero_iff.2 (hball t ht w' h1))).tendsto.comp hφw
    have h3 := (hδs.continuous.tendsto t).comp (hut.comp hφ.tendsto_atTop)
    exact tendsto_nhds_unique h2 (h3.congr fun n => (hew (φ n)).symm)
  have hall : Icc (0 : ℝ) 1 ⊆ A := by
    have h0 : (0 : ℝ) ∈ A := ⟨0, by rw [hD0, zero_pow (Nat.succ_ne_zero _)], he.zero⟩
    refine (IsClosed.Icc_subset_of_forall_mem_nhdsWithin (s := A) (by rwa [inter_comm] at hclosed)
      h0 fun t ht => ?_)
    exact mem_nhdsWithin_of_mem_nhds (hopen t ⟨ht.2.1, ht.2.2.le⟩ ht.1)
  obtain ⟨w, hw, hew⟩ := hall ⟨zero_le_one, le_rfl⟩
  exact ⟨w, hball 1 ⟨zero_le_one, le_rfl⟩ w hw, hw, hew⟩

/-- **points close to a marked point lie in its cone disk, where the primitive is `w ^ (k + 1)`**,
uniformly in `n` -/
theorem exists_near_lift {i : Fin m} {O : Set S₀} {P₀ : S₀ → ℂ} {P : ℕ → S₀ → ℂ}
    (H : NearPrims a a₀ (p₀ i) O P₀ P) {η : ℝ} (hη : 0 < η) :
    ∃ O' : Set S₀, IsOpen O' ∧ p₀ i ∈ O' ∧ O' ⊆ O ∧ ∀ᶠ n in atTop, Thick (a n) η →
      ∀ 𝓛, IsNatural (a n) 𝓛 → ∃ e, Exp 𝓛 (p₀ i) e (rt (𝓛.k (p₀ i)) η) ∧
        ∀ y ∈ O', ∃ w : ℂ, ‖w‖ < rt (𝓛.k (p₀ i)) η ∧ w ^ (𝓛.k (p₀ i) + 1) = P n y ∧ e w = y := by
  set x := p₀ i with hx
  set c := chartAt ℂ x with hcd
  have hc : c ∈ atlas ℂ S₀ := chart_mem_atlas ℂ x
  have hxs : x ∈ c.source := mem_chart_source ℂ x
  have hsy : Tendsto c.symm (𝓝 (c x)) (𝓝 x) := by
    have := (c.continuousAt_symm (c.map_source hxs)).tendsto
    rwa [c.left_inv hxs] at this
  have hsm : ∀ᶠ y in 𝓝 x, ‖P₀ y‖ < η / 2 := by
    have h1 := (IsPrimAt.continuousAt (H.prim₀ _ H.mem)).norm
    refine h1.eventually_lt_const ?_
    show ‖P₀ x‖ < η / 2
    rw [H.zero₀, norm_zero]; exact half_pos hη
  obtain ⟨R, hR, hb⟩ := Metric.eventually_nhds_iff_ball.1
    ((c.open_target.eventually_mem (c.map_source hxs)).and
      ((hsy.eventually (H.isOpen.mem_nhds H.mem)).and (hsy.eventually hsm)))
  refine ⟨c.source ∩ c ⁻¹' ball (c x) R, c.isOpen_inter_preimage isOpen_ball,
    ⟨hxs, mem_ball_self (x := c x) hR⟩, fun y hy => ?_, ?_⟩
  · have := (hb _ hy.2).2.1
    rwa [c.left_inv hy.1] at this
  filter_upwards [H.unif (η / 4) (by linarith)] with n hn hth 𝓛 h𝓛
  obtain ⟨e, he⟩ := exists_cone h𝓛 hη hth i
  refine ⟨e, he, fun y hy => ?_⟩
  -- the straight path in the chart
  let σ := Real.smoothTransition
  let ζ : ℝ → ℂ := fun s => c x + (σ s : ℂ) * (c y - c x)
  have hζc : ContDiff ℝ 1 ζ := contDiff_const.add
    ((Complex.ofRealCLM.contDiff.comp theta_contDiff).mul contDiff_const)
  have hζb : ∀ s, ζ s ∈ ball (c x) R := fun s => by
    rw [mem_ball, dist_eq_norm]
    simp only [ζ, add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    rw [abs_of_nonneg (Real.smoothTransition.nonneg s)]
    have h1 : dist (c y) (c x) < R := hy.2
    rw [dist_eq_norm] at h1
    exact (mul_le_of_le_one_left (norm_nonneg _) (Real.smoothTransition.le_one s)).trans_lt h1
  let δ : ℝ → S₀ := fun s => c.symm (ζ s)
  have hδs : ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) 1 δ := fun s =>
    ContMDiffAt.comp (I' := 𝓘(ℝ, ℂ)) (g := c.symm) (f := ζ) s
      (contMDiffAt_cs hc (hb _ (hζb s)).1) hζc.contMDiff.contMDiffAt
  have hδ0 : δ 0 = x := by
    simp only [δ, ζ, σ, Real.smoothTransition.zero]; simp [c.left_inv hxs]
  have hδ1 : δ 1 = y := by
    simp only [δ, ζ, σ, Real.smoothTransition.one]; simp [c.left_inv hy.1]
  have hint : ∀ t ∈ Icc (0 : ℝ) 1, ∫ r in (0 : ℝ)..t, pathVelocity (a n) δ r = P n (δ t) :=
    fun t ht => by
      rw [integral_velocity hδs ht.1 fun u _ => H.prim n _ (hb _ (hζb u)).2.1, hδ0, H.zero,
        sub_zero]
  have hlift := exp_lift h𝓛 hη hδs (e := e) (by rw [hδ0]; exact he) (fun t ht => by
    rw [hint t ht]
    have h1 := hn _ (hb _ (hζb t)).2.1
    have h2 := (hb _ (hζb t)).2.2
    have h3 := norm_le_norm_add_norm_sub' (P n (δ t)) (P₀ (δ t))
    have h4 : ‖P₀ (δ t)‖ < η / 2 := h2
    have h5 : ‖P n (δ t) - P₀ (δ t)‖ ≤ η / 4 := h1
    linarith)
  rw [hδ0, hδ1, hint 1 ⟨zero_le_one, le_rfl⟩, hδ1] at hlift
  exact hlift

/-! ### Paths close to one path -/

/-- **periods of paths close to one path**, with a common initial point: they differ by the
difference of the primitive at the final points -/
theorem path_diff {l : Filter ℕ} {b : ℕ → TranslationStructure S₀ p₀ κ} {δ δ' : ℕ → ℝ → S₀}
    {δ₀ : ℝ → S₀} (hδ : ∀ᶠ n in l, ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) 1 (δ n))
    (hδ' : ∀ᶠ n in l, ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) 1 (δ' n)) (hlim : CConv l δ δ₀)
    (hlim' : CConv l δ' δ₀) (h0 : ∀ᶠ n in l, δ n 0 = δ' n 0) {T : ℝ} (hT : 0 ≤ T) {U : Set S₀}
    (hU : IsOpen U) (hTU : δ₀ T ∈ U) {Q : ℕ → S₀ → ℂ} (hQ : ∀ n, ∀ y ∈ U, IsPrimAt (b n) (Q n) y) :
    ∀ᶠ n in l, (∫ u in (0 : ℝ)..T, pathVelocity (b n) (δ n) u) -
      ∫ u in (0 : ℝ)..T, pathVelocity (b n) (δ' n) u = Q n (δ n T) - Q n (δ' n T) := by
  choose O hOo hxO hO using exists_prims (p₀ := p₀) (κ := κ)
  choose P hP using hO
  rcases l.eq_or_neBot with rfl | hne
  · exact eventually_bot
  have hcont := hlim.continuous
  have hI : ∀ s : Icc (0 : ℝ) T, ∃ I : Set ℝ, IsOpen I ∧ (s : ℝ) ∈ I ∧ (∀ t ∈ I, δ₀ t ∈ O (δ₀ s)) ∧
      ∀ᶠ n in l, ∀ t ∈ I, δ n t ∈ O (δ₀ s) ∧ δ' n t ∈ O (δ₀ s) := fun s => by
    obtain ⟨V, hV, hn⟩ := hlim.near (s : ℝ) ((hOo (δ₀ s)).mem_nhds (hxO _))
    obtain ⟨V', hV', hn'⟩ := hlim'.near (s : ℝ) ((hOo (δ₀ s)).mem_nhds (hxO _))
    have hV'' : δ₀ ⁻¹' O (δ₀ s) ∈ 𝓝 (s : ℝ) :=
      hcont.continuousAt.preimage_mem_nhds ((hOo (δ₀ s)).mem_nhds (hxO _))
    obtain ⟨I, hIs, hIo, hsI⟩ := _root_.mem_nhds_iff.1 (inter_mem (inter_mem hV hV') hV'')
    exact ⟨I, hIo, hsI, fun t ht => (hIs ht).2, (hn.and hn').mono fun n hn t ht =>
      ⟨hn.1 t (hIs ht).1.1, hn.2 t (hIs ht).1.2⟩⟩
  choose I hIo hsI hIO hIn using hI
  obtain ⟨t, ht0, htm, ⟨M, hM⟩, hts⟩ := exists_monotone_Icc_subset_open_cover_Icc hT
    (c := fun s : Icc (0 : ℝ) T => (Subtype.val ⁻¹' I s : Set (Icc (0 : ℝ) T)))
    (fun s => (hIo s).preimage continuous_subtypeVal)
    (fun s _ => mem_iUnion.2 ⟨s, hsI s⟩)
  choose i hi using hts
  have hpiece : ∀ k, ∀ u ∈ Icc (t k : ℝ) (t (k + 1)), u ∈ I (i k) := fun k u hu => by
    have hu' : u ∈ Icc (0 : ℝ) T := ⟨(t k).2.1.trans hu.1, hu.2.trans (t (k + 1)).2.2⟩
    exact hi k (a := ⟨u, hu'⟩) ⟨hu.1, hu.2⟩
  have hle : ∀ k, (t k : ℝ) ≤ t (k + 1) := fun k => htm (Nat.le_succ k)
  -- the joints: on a neighbourhood of the limit point the primitives differ by a constant
  have hjoint : ∀ k, ∀ᶠ n in l,
      P (δ₀ (i k)) (b n) (δ n (t (k + 1))) - P (δ₀ (i k)) (b n) (δ' n (t (k + 1))) =
      P (δ₀ (i (k + 1))) (b n) (δ n (t (k + 1))) -
        P (δ₀ (i (k + 1))) (b n) (δ' n (t (k + 1))) := fun k => by
    obtain ⟨W, hW, hWc⟩ := exists_diff_const (p₀ := p₀) (κ := κ) (hOo (δ₀ (i k)))
      (hOo (δ₀ (i (k + 1)))) (hIO _ _ (hpiece k _ (right_mem_Icc.2 (hle k))))
      (hIO _ _ (hpiece (k + 1) _ (left_mem_Icc.2 (hle (k + 1)))))
    filter_upwards [(hlim.pointwise (t (k + 1) : ℝ)).eventually hW,
      (hlim'.pointwise (t (k + 1) : ℝ)).eventually hW] with n e1 e2
    have c1 := hWc (b n) _ _ (hP (δ₀ (i k)) (b n)) (hP (δ₀ (i (k + 1))) (b n)) _ e1
    have c2 := hWc (b n) _ _ (hP (δ₀ (i k)) (b n)) (hP (δ₀ (i (k + 1))) (b n)) _ e2
    linear_combination c1 - c2
  have h3 : ((t M : Icc (0 : ℝ) T) : ℝ) = T := by rw [hM M le_rfl]
  -- the last joint
  have hlast : ∀ᶠ n in l, P (δ₀ (i M)) (b n) (δ n T) - P (δ₀ (i M)) (b n) (δ' n T) =
      Q n (δ n T) - Q n (δ' n T) := by
    have hTM : δ₀ T ∈ O (δ₀ (i M)) := hIO _ _ (h3 ▸ hpiece M _ (left_mem_Icc.2 (hle M)))
    obtain ⟨W, hW, hWc⟩ := exists_diff_const (p₀ := p₀) (κ := κ) (hOo (δ₀ (i M))) hU hTM hTU
    filter_upwards [(hlim.pointwise T).eventually hW, (hlim'.pointwise T).eventually hW]
      with n e1 e2
    have c1 := hWc (b n) _ _ (hP (δ₀ (i M)) (b n)) (hQ n) _ e1
    have c2 := hWc (b n) _ _ (hP (δ₀ (i M)) (b n)) (hQ n) _ e2
    linear_combination c1 - c2
  filter_upwards [(Filter.eventually_all_finset (Finset.range (M + 1))).2 fun k _ => hjoint k,
    (Filter.eventually_all_finset (Finset.range (M + 1))).2 fun k _ => hIn (i k), h0, hlast, hδ,
      hδ'] with n e1 e2 h0 hlast hδ hδ'
  have key : ∀ k ≤ M, (∫ u in (0 : ℝ)..t k, pathVelocity (b n) (δ n) u) -
      ∫ u in (0 : ℝ)..t k, pathVelocity (b n) (δ' n) u =
        P (δ₀ (i k)) (b n) (δ n (t k)) - P (δ₀ (i k)) (b n) (δ' n (t k)) := by
    intro k
    induction k with
    | zero =>
      intro _
      have h2 : ((t 0 : Icc (0 : ℝ) T) : ℝ) = 0 := by rw [ht0]
      rw [h2, h0]; simp
    | succ k ih =>
      intro hk
      have hkM : k ∈ Finset.range (M + 1) := Finset.mem_range.2 (by omega)
      have j1 := integral_velocity (α := b n) hδ (P := P (δ₀ (i k)) (b n)) (hle k)
        fun u hu => hP _ _ _ (e2 k hkM u (hpiece k u hu)).1
      have j2 := integral_velocity (α := b n) hδ' (P := P (δ₀ (i k)) (b n)) (hle k)
        fun u hu => hP _ _ _ (e2 k hkM u (hpiece k u hu)).2
      have c1 := continuous_pathVelocity (b n) hδ
      have c2 := continuous_pathVelocity (b n) hδ'
      rw [← intervalIntegral.integral_add_adjacent_intervals (c1.intervalIntegrable 0 (t k))
        (c1.intervalIntegrable (t k) (t (k + 1))),
        ← intervalIntegral.integral_add_adjacent_intervals (c2.intervalIntegrable 0 (t k))
        (c2.intervalIntegrable (t k) (t (k + 1))), j1, j2]
      linear_combination ih (by omega) + e1 k hkM
  have h2 := key M le_rfl
  rw [h3, hlast] at h2
  exact h2

end SaddleLimits
end Sat18Cnt
end RationalBilliards
