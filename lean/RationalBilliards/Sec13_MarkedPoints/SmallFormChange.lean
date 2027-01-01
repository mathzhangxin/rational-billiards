/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec13_MarkedPoints.ClosedForms

/-!
# Section 13: a small change of the form of a translation structure

* `exists_bound`: a closed form that vanishes near the marked points is bounded by a multiple of the
  form of a structure;
* `exists_add`: if `η` vanishes near the marked points and `|η| ≤ |a| / 2`, then `a + η` is the form
  of a translation structure with the same zeros: its charts are primitives off the marked points,
  and the natural charts of `a` at the marked points;
* `family`: structures whose forms depend continuously on finitely many coefficients are a
  continuous family.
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

/-- (D) `η` is at most half as large as the form of `a` -/
def Small (a : TranslationStructure S₀ p₀ κ) (η : FF S₀) : Prop :=
  ∀ x v, ‖η x v‖ ≤ 1 / 2 * ‖cv a x v‖

lemma dm_cs_c {c : OpenPartialHomeomorph S₀ ℂ} (hc : c ∈ atlas ℂ S₀) {y : S₀} (hy : y ∈ c.source)
    (v : ℂ) : dm c.symm (c y) (dm c y v) = v := by
  have h1 := HD.of_contMDiffAt (contMDiffAt_c hc hy)
  have h2 := HD.of_contMDiffAt (contMDiffAt_cs hc (c.map_source hy))
  have h3 : HD (fun y => c.symm (c y)) (ContinuousLinearMap.id ℝ ℂ) y :=
    (HD.id y).congr (by filter_upwards [c.open_source.mem_nhds hy] with z hz using c.left_inv hz)
  exact congrArg (fun L : ℂ →L[ℝ] ℂ => L v) ((h2.comp h1).unique h3)

/-- **a closed form that vanishes near the marked points is bounded by the form of `a`** -/
theorem exists_bound (a : TranslationStructure S₀ p₀ κ) {η : FF S₀} (h : η ∈ VF p₀) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x v, ‖η x v‖ ≤ C * ‖cv a x v‖ := by
  have hloc : ∀ x, ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ y in 𝓝 x, ∀ v, ‖η y v‖ ≤ C * ‖cv a y v‖ := by
    intro x
    by_cases hx : x ∈ range p₀
    · obtain ⟨i, rfl⟩ := hx
      exact ⟨0, le_rfl, by filter_upwards [h.2 i] with y hy v; rw [hy]; simp⟩
    set c := chartAt ℂ x with hcd
    have hc : c ∈ atlas ℂ S₀ := chart_mem_atlas ℂ x
    have hxc : x ∈ c.source := mem_chart_source ℂ x
    have hsy : Tendsto c.symm (𝓝 (c x)) (𝓝 x) := by
      have := (c.continuousAt_symm (c.map_source hxc)).tendsto
      rwa [c.left_inv hxc] at this
    obtain ⟨r, hr, hb⟩ := Metric.nhds_basis_closedBall.mem_iff.1
      ((c.open_target.eventually_mem (c.map_source hxc)).and
        (hsy.eventually ((isOpen_unmarked p₀).mem_nhds hx)))
    obtain ⟨b, hb0, hbK⟩ := exists_lower a hc (isCompact_closedBall (c x) r)
      (fun z hz => (hb hz).1) fun z hz => (hb hz).2
    obtain ⟨C, hC⟩ := (isCompact_closedBall (c x) r).exists_bound_of_continuousOn
      ((h.1.continuousOn_ch hc).mono fun z hz => (hb hz).1)
    have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC (c x) (mem_closedBall_self hr.le))
    refine ⟨C / b, by positivity, ?_⟩
    filter_upwards [c.open_source.mem_nhds hxc,
      (c.continuousAt hxc).preimage_mem_nhds (closedBall_mem_nhds _ hr)] with y hy hyb v
    have e : ∀ θ : FF S₀, ch θ c (c y) (dm c y v) = θ y v := fun θ => by
      simp only [ch, ContinuousLinearMap.comp_apply, dm_cs_c hc hy, c.left_inv hy]
    have h1 := (ContinuousLinearMap.le_opNorm (ch η c (c y)) (dm c y v)).trans
      (mul_le_mul_of_nonneg_right (hC _ hyb) (norm_nonneg _))
    have h2 := hbK _ hyb (dm c y v)
    rw [← ch_cv, e] at h2
    rw [e] at h1
    rw [div_mul_eq_mul_div, le_div_iff₀ hb0]
    nlinarith
  choose C hC0 hC using hloc
  obtain ⟨t, -, ht⟩ := isCompact_univ.elim_nhds_subcover _ fun x _ => hC x
  refine ⟨∑ x ∈ t, C x, Finset.sum_nonneg fun x _ => hC0 x, fun x v => ?_⟩
  obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.1 (ht (mem_univ x))
  exact (hxy v).trans (mul_le_mul_of_nonneg_right
    (Finset.single_le_sum (fun x _ => hC0 x) hy) (norm_nonneg _))

/-- (D) the combination of finitely many forms -/
noncomputable def lin {S : Type} {d : ℕ} (η : Fin d → FF S) (v : Fin d → ℂ) : FF S :=
  ∑ i, v i • η i

lemma lin_apply {S : Type} {d : ℕ} (η : Fin d → FF S) (v : Fin d → ℂ) (x : S) (u : ℂ) :
    lin η v x u = ∑ i, v i * η i x u := by
  let E : FF S →+ ℂ :=
    { toFun := fun η => η x u
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  exact map_sum E _ _

lemma lin_mem {d : ℕ} {η : Fin d → FF S₀} (h : ∀ i, η i ∈ VF p₀) (v : Fin d → ℂ) :
    lin η v ∈ VF p₀ := Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (h i)

/-- small combinations are small -/
theorem exists_small (a : TranslationStructure S₀ p₀ κ) {d : ℕ} {η : Fin d → FF S₀}
    (h : ∀ i, η i ∈ VF p₀) : ∃ ε : ℝ, 0 < ε ∧ ∀ v : Fin d → ℂ, ‖v‖ < ε →
      Small a (lin η v) := by
  choose C hC0 hC using fun i => exists_bound a (h i)
  set K := ∑ i, C i with hK
  have hK0 : 0 ≤ K := Finset.sum_nonneg fun i _ => hC0 i
  refine ⟨1 / (2 * (K + 1)), by positivity, fun v hv x u => ?_⟩
  rw [lin_apply]
  calc ‖∑ i, v i * η i x u‖ ≤ ∑ i, ‖v‖ * (C i * ‖cv a x u‖) := by
        refine norm_sum_le_of_le _ fun i _ => ?_
        rw [norm_mul]
        exact mul_le_mul (norm_le_pi_norm v i) (hC i x u) (norm_nonneg _) (norm_nonneg _)
    _ = ‖v‖ * K * ‖cv a x u‖ := by rw [← Finset.mul_sum, ← Finset.sum_mul, ← hK]; ring
    _ ≤ 1 / 2 * ‖cv a x u‖ := by
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        rw [lt_div_iff₀ (by positivity)] at hv
        nlinarith [norm_nonneg v]

/-! ## Charts -/

/-- a chart of the complex structure is `C¹` for the smooth structure -/
lemma contMDiffAt_nat (a : TranslationStructure S₀ p₀ κ) {c : OpenPartialHomeomorph S₀ ℂ}
    (hc : c ∈ @IsManifold.maximalAtlas ℂ _ ℂ _ _ ℂ _ 𝓘(ℂ) 1 S₀ _ a.complexCharts) {y : S₀}
    (hy : y ∈ c.source) : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 c y := by
  have h1 := @contMDiffAt_real_of_holo S₀ _ a.complexCharts a.isRiemannSurface c y (by
    filter_upwards [c.open_source.mem_nhds hy] with y' hy'
    exact (@form_apply S₀ _ a.complexCharts c hc y' hy').1)
  exact @ContMDiffAt.comp ℝ _ ℂ _ _ ℂ _ 𝓘(ℝ, ℂ) S₀ _ ℂ _ _ ℂ _ 𝓘(ℝ, ℂ) S₀ _
    ℂ _ _ ℂ _ 𝓘(ℝ, ℂ) ℂ _ bc a.complexCharts _ id 1 c y h1 (a.contMDiff_id_toComplex y)

lemma contMDiffAt_nat_symm (a : TranslationStructure S₀ p₀ κ) {c : OpenPartialHomeomorph S₀ ℂ}
    (hc : c ∈ @IsManifold.maximalAtlas ℂ _ ℂ _ _ ℂ _ 𝓘(ℂ) 1 S₀ _ a.complexCharts) {z : ℂ}
    (hz : z ∈ c.target) : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 c.symm z :=
  @ContMDiffAt.comp ℝ _ ℂ _ _ ℂ _ 𝓘(ℝ, ℂ) ℂ _ ℂ _ _ ℂ _ 𝓘(ℝ, ℂ) S₀ _
    ℂ _ _ ℂ _ 𝓘(ℝ, ℂ) S₀ _ _ a.complexCharts bc c.symm 1 id z
    (a.contMDiff_id_fromComplex (c.symm z))
    (@contMDiffAt_symm_real S₀ _ a.complexCharts a.isRiemannSurface c hc z hz)

/-- the derivative of a power of a chart -/
lemma hd_pow {f : S₀ → ℂ} {L : ℂ →L[ℝ] ℂ} {y : S₀} (h : HD f L y) (n : ℕ) :
    HD (fun y => f y ^ n) (((n : ℂ) * f y ^ (n - 1)) • L) y := by
  have h1 : HasFDerivAt (fun z : ℂ => z ^ n)
      (((n : ℂ) * f y ^ (n - 1)) • ContinuousLinearMap.id ℝ ℂ) (f y) := by
    refine ((hasDerivAt_pow n (f y)).hasFDerivAt.restrictScalars ℝ).congr_fderiv ?_
    ext v; simp [mul_comm]
  have h2 := h.outer h1
  have e : (((n : ℂ) * f y ^ (n - 1)) • ContinuousLinearMap.id ℝ ℂ).comp L =
      ((n : ℂ) * f y ^ (n - 1)) • L := by ext; simp
  rwa [e] at h2

/-- the power of the natural chart is a primitive -/
lemma hd_natural {a : TranslationStructure S₀ p₀ κ} {𝓛 : FlatLoc S₀ (range p₀)}
    (h𝓛 : IsNatural a 𝓛) (x : S₀) {y : S₀} (hy : y ∈ (𝓛.c x).source)
    (hyb : 𝓛.c x y ∈ ball (0 : ℂ) (𝓛.δ x)) :
    HD (fun y => 𝓛.c x y ^ (𝓛.k x + 1)) (cv a y) y := by
  obtain ⟨hcm, hco⟩ := h𝓛.2 x
  set c := 𝓛.c x
  obtain ⟨h1, h2⟩ := @form_apply S₀ _ a.complexCharts c hcm y hy
  obtain ⟨L, hL, hLv⟩ := @Sat10Top.hasMFDerivAt_real S₀ _ a.complexCharts c y h1
  have h3 := ((contMDiff_toC a y).mdifferentiableAt one_ne_zero).hasMFDerivAt
  let L' : ℂ →L[ℝ] ℂ := L
  let D : ℂ →L[ℝ] ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (toC a) y
  have h4 : HD c (L'.comp D) y := HasMFDerivAt.comp (g := fun y : Cx a => c y) y hL h3
  have h5 := hd_pow h4 (𝓛.k x + 1)
  have e : (((𝓛.k x + 1 : ℕ) : ℂ) * c y ^ (𝓛.k x + 1 - 1)) • L'.comp D = cv a y := by
    ext v
    have h6 := h2 a.ω (D v)
    rw [hco _ hyb] at h6
    have h7 : cv a y v = ((𝓛.k x : ℂ) + 1) * c y ^ 𝓛.k x * L' (D v) := by
      refine (show cv a y v = _ from h6).trans ?_
      exact congrArg (fun t : ℂ => ((𝓛.k x : ℂ) + 1) * c y ^ 𝓛.k x * t) (hLv (D v)).symm
    rw [h7]
    simp
  rwa [e] at h5

/-- a primitive with injective derivative is a chart near the point -/
lemma exists_flat_chart {f : S₀ → ℂ} {x : S₀} {ω : FF S₀}
    (hf : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 f x) (hfd : ∀ᶠ y in 𝓝 x, HD f (ω y) y)
    (hinj : ∀ v, ω x v = 0 → v = 0) : ∃ e : OpenPartialHomeomorph S₀ ℂ, x ∈ e.source ∧ e x = 0 ∧
      (∀ y ∈ e.source, HD e (ω y) y) ∧ ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 e x ∧
        ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 e.symm (0 : ℂ) := by
  set c := chartAt ℂ x with hcd
  have hc : c ∈ atlas ℂ S₀ := chart_mem_atlas ℂ x
  have hx : x ∈ c.source := mem_chart_source ℂ x
  have hz := c.map_source hx
  let F : ℂ → ℂ := fun z => f (c.symm z) - f x
  have hcs := contMDiffAt_cs hc hz
  have hF : ContDiffAt ℝ 1 F (c x) := by
    refine ContDiffAt.sub (contMDiffAt_iff_contDiffAt.1 (ContMDiffAt.comp (c x) ?_ hcs))
      contDiffAt_const
    rwa [c.left_inv hx]
  let L₀ : ℂ →L[ℝ] ℂ := (ω x).comp (dm c.symm (c x))
  have hFd : HasFDerivAt F L₀ (c x) := by
    have h1 : HD f (ω x) (c.symm (c x)) := by rw [c.left_inv hx]; exact hfd.self_of_nhds
    exact (hd_iff.1 (h1.comp (HD.of_contMDiffAt hcs))).sub_const _
  have hker : LinearMap.ker (L₀ : ℂ →ₗ[ℝ] ℂ) = ⊥ :=
    LinearMap.ker_eq_bot'.2 fun v hv => cs_inj hc hz (hinj _ hv)
  let L : ℂ ≃L[ℝ] ℂ := ContinuousLinearEquiv.ofBijective L₀ hker
    (LinearMap.range_eq_top.2 (LinearMap.surjective_of_injective (LinearMap.ker_eq_bot.1 hker)))
  have hL : HasFDerivAt F (L : ℂ →L[ℝ] ℂ) (c x) := hFd.congr_fderiv (by ext v; rfl)
  let E := hF.toOpenPartialHomeomorph F hL one_ne_zero
  have hEx : c x ∈ E.source := hF.mem_toOpenPartialHomeomorph_source hL one_ne_zero
  have hE : ∀ z, E z = F z := fun z => rfl
  obtain ⟨O, hO, hOo, hxO⟩ := eventually_nhds_iff.1 hfd
  let e := (c.trans E).restrOpen O hOo
  have hes : e.source = (c.trans E).source ∩ O := (c.trans E).restrOpen_source O hOo
  have hval : ∀ y ∈ c.source, e y = f y - f x := fun y hy => by
    change f (c.symm (c y)) - f x = _
    rw [c.left_inv hy]
  have hxe : x ∈ e.source := by
    rw [hes, OpenPartialHomeomorph.trans_source]
    exact ⟨⟨hx, hEx⟩, hxO⟩
  have hsub : ∀ y ∈ e.source, y ∈ c.source ∧ y ∈ O := fun y hy => by
    rw [hes, OpenPartialHomeomorph.trans_source] at hy
    exact ⟨hy.1.1, hy.2⟩
  have hev : ∀ y ∈ e.source, e =ᶠ[𝓝 y] fun y => f y - f x := fun y hy => by
    filter_upwards [c.open_source.mem_nhds (hsub y hy).1] with z hz using hval z hz
  refine ⟨e, hxe, (hval x hx).trans (sub_self _), fun y hy => ?_, ?_, ?_⟩
  · have h1 := (hO y (hsub y hy).2).add (HD.const (-f x) y)
    rw [add_zero] at h1
    exact (h1.congr (Eventually.of_forall fun z => sub_eq_add_neg _ _)).congr (hev y hy)
  · exact (hf.sub contMDiffAt_const).congr_of_eventuallyEq (hev x hxe)
  · have h1 := hF.to_localInverse hL one_ne_zero
    have h2 : F (c x) = 0 := by simp only [F, c.left_inv hx, sub_self]
    rw [h2] at h1
    have h3 : hF.localInverse hL one_ne_zero 0 = c x := by
      have := E.left_inv hEx
      rwa [hE, h2] at this
    have h4 : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 (c.symm ∘ hF.localInverse hL one_ne_zero) (0 : ℂ) :=
      ContMDiffAt.comp (0 : ℂ) (by rw [h3]; exact hcs) h1.contMDiffAt
    exact h4

/-! ## The new structure -/

/-- the charts of the new structure -/
lemma exists_new_chart (hinj : Function.Injective p₀) (a : TranslationStructure S₀ p₀ κ) {η : FF S₀}
    (h : η ∈ VF p₀) (hs : Small a η) (x : S₀) : ∃ e : OpenPartialHomeomorph S₀ ℂ, x ∈ e.source ∧
      e x = 0 ∧ (∀ y ∈ e.source, HD (fun y => e y ^ (ordFun p₀ κ x + 1)) ((cv a + η) y) y) ∧
      ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 e x ∧ ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 e.symm (0 : ℂ) := by
  by_cases hx : x ∈ range p₀
  · obtain ⟨i, rfl⟩ := hx
    obtain ⟨𝓛, h𝓛⟩ := exists_natural a
    obtain ⟨O, hO, hOo, hxO⟩ := eventually_nhds_iff.1 (h.2 i)
    set c := 𝓛.c (p₀ i) with hcd
    have hbo : IsOpen (O ∩ (c.source ∩ c ⁻¹' ball 0 (𝓛.δ (p₀ i)))) :=
      hOo.inter (c.isOpen_inter_preimage isOpen_ball)
    let e := c.restrOpen _ hbo
    have hes : e.source = c.source ∩ _ := c.restrOpen_source _ hbo
    have h0 : (0 : ℂ) ∈ c.target := 𝓛.ball_sub _ (mem_ball_self (𝓛.δ_pos _))
    refine ⟨e, ?_, 𝓛.c_self _, fun y hy => ?_, contMDiffAt_nat a (h𝓛.2 _).1 (𝓛.mem _),
      contMDiffAt_nat_symm a (h𝓛.2 _).1 h0⟩
    · rw [hes]
      refine ⟨𝓛.mem _, hxO, 𝓛.mem _, ?_⟩
      rw [mem_preimage, hcd, 𝓛.c_self]
      exact mem_ball_self (𝓛.δ_pos _)
    · rw [hes] at hy
      have h1 := hd_natural h𝓛 (p₀ i) hy.1 hy.2.2.2
      rw [h𝓛.1] at h1
      rw [Pi.add_apply, hO y hy.2.1, add_zero]
      exact h1
  · obtain ⟨f, hf, hfd⟩ := ((isCl_cv a).add h.1) x
    obtain ⟨e, h1, h2, h3, h4, h5⟩ := exists_flat_chart hf hfd fun v hv => by
      have h6 := hs x v
      have h7 : cv a x v = -η x v := eq_neg_of_add_eq_zero_left hv
      rw [h7, norm_neg] at h6
      have h8 : ‖η x v‖ = 0 := by linarith [norm_nonneg (η x v)]
      refine cv_inj a hx (h7.trans ?_)
      rw [norm_eq_zero.1 h8, neg_zero]
    refine ⟨e, h1, h2, fun y hy => ?_, h4, h5⟩
    rw [ordFun_unmarked hx]
    exact (h3 y hy).congr (Eventually.of_forall fun z => by simp)

/-- **a small change of the form gives a translation structure** with the same zeros -/
theorem exists_add (hinj : Function.Injective p₀) (a : TranslationStructure S₀ p₀ κ) {η : FF S₀}
    (h : η ∈ VF p₀) (hs : Small a η) : ∃ b : TranslationStructure S₀ p₀ κ, cv b = cv a + η := by
  choose e he1 he2 he3 he4 he5 using exists_new_chart hinj a h hs
  let H : ConeAtlas S₀ :=
    { chart := e
      deg := fun x => ordFun p₀ κ x + 1
      deg_ne := fun x => Nat.succ_ne_zero _
      mem := he1
      centre := he2
      compat := fun x y w hx hy => const_of_hd (η := cv a + η)
        (by filter_upwards [(e x).open_source.mem_nhds hx] with z hz using he3 x z hz)
        (by filter_upwards [(e y).open_source.mem_nhds hy] with z hz using he3 y z hz) }
  let b : TranslationStructure S₀ p₀ κ := H.structureOn hinj
    (fun i => congrArg (· + 1) (ordFun_marked hinj i))
    (fun x hx => congrArg (· + 1) (ordFun_unmarked hx)) he4 he5
  refine ⟨b, funext fun x => ContinuousLinearMap.ext fun v => ?_⟩
  have hz : e x ∈ atlas ℂ (Cx b) := mem_range_self (f := H.chart) x
  have h1 := cov_coeff (α := b) (z := e x) hz (y := x) (he1 x) v
  have h2 : (om b).coeff (e x) (Z b (e x) x) = H.deg x * (e x x) ^ (H.deg x - 1) :=
    H.coeff_form x ((e x).map_source (he1 x))
  have h3 := hd_pow (HD.of_contMDiffAt (he4 x)) (H.deg x)
  have h4 := (he3 x x (he1 x)).unique h3
  rw [cv_apply, h1, h2, h4]
  rfl

/-- two structures with the same form are equivalent -/
lemma equiv_of_cv {a b : TranslationStructure S₀ p₀ κ} (h : cv a = cv b) :
    a.IsMarkedDiffeoEquiv b := by
  obtain ⟨f, hf, hfd⟩ := TranslationStructure.IsMarkedDiffeoEquiv.refl a
  refine ⟨f, hf, fun x v => ?_⟩
  rw [← hfd x v, TranslationStructure.realCovector_def, TranslationStructure.realCovector_def]
  have e : ∀ x v, b.complexCovector x v = a.complexCovector x v := fun x v =>
    (congrArg (fun η : FF S₀ => η x v) h).symm
  rw [e]

/-- **a family of forms with continuous coefficients is a continuous family of structures** -/
theorem family {T : Type*} [TopologicalSpace T] (a : TranslationStructure S₀ p₀ κ) {d : ℕ}
    {η : Fin d → FF S₀} (h : ∀ i, IsCl (η i)) {g : T → Fin d → ℂ} (hg : Continuous g)
    {b : T → TranslationStructure S₀ p₀ κ} (hb : ∀ t, cv (b t) = cv a + lin η (g t)) :
    TranslationStructure.IsContinuousFamily b := by
  intro c hc v
  let G : T × ℂ → ℂ := fun q => ch (cv a) c q.2 v + ∑ i, g q.1 i * ch (η i) c q.2 v
  have hG : ContinuousOn G (univ ×ˢ c.target) := by
    have h1 : ∀ θ : FF S₀, IsCl θ → ContinuousOn (fun q : T × ℂ => ch θ c q.2 v)
        (univ ×ˢ c.target) := fun θ hθ =>
      ((hθ.continuousOn_ch hc).comp continuousOn_snd (fun q hq => (mem_prod.1 hq).2)).clm_apply
          continuousOn_const
    refine (h1 _ (isCl_cv a)).add (continuousOn_finsetSum _ fun i _ => ?_)
    exact (((continuous_apply i).comp hg).comp continuous_fst).continuousOn.mul (h1 _ (h i))
  have e : ∀ q : T × ℂ, (b q.1).complexCovector (c.symm q.2)
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) c.symm q.2 ((NormedSpace.fromTangentSpace q.2).symm v)) = G q := by
    intro q
    have h1 : (b q.1).complexCovector (c.symm q.2)
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) c.symm q.2 ((NormedSpace.fromTangentSpace q.2).symm v)) =
        ch (cv (b q.1)) c q.2 v := rfl
    rw [h1, hb]
    exact congrArg (ch (cv a) c q.2 v + ·) (lin_apply η (g q.1) _ _)
  refine continuousOn_pi.2 fun i => ?_
  fin_cases i
  · exact (Complex.continuous_re.comp_continuousOn hG).congr fun q _ => congrArg Complex.re (e q)
  · exact (Complex.continuous_im.comp_continuousOn hG).congr fun q _ => congrArg Complex.im (e q)

end Sec13
end RationalBilliards
