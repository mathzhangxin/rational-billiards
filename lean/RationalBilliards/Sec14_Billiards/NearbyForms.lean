/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec14_Billiards.CylindersSaddles
import RationalBilliards.Sec13_MarkedPoints.PeriodsAlongPaths

/-!
# Pulling back the nearby forms by a developing map

Paper, Proposition 14.1, step "Continuity" (tex 5378–5383): "In the annular cover, continue a
compact fundamental strip with an overlap at its ends in a finite chain of flat charts.  The gluing
at the ends is by the new core period."

For structures `a n → a₀` on one surface (`Sec13.Conv`):
* `isPrimAt_natural`: a natural coordinate at a regular point is a primitive of the form;
* `sol_of_prim`: a map has flat coordinate `Φ` if a primitive of the form reads `Φ + const` on it;
* `Conv.exists_lip`: near a regular point the primitives of `a n` and `a₀` differ by functions with
  small Lipschitz constant in the flat coordinate;
* `Conv.pullback`: a developing map `E` of `a₀` on an ellipse has, for large `n`, a flat coordinate
  `G` for `a n` with `G - (·) v` of small Lipschitz constant.
-/

open Set Filter Topology Metric Dynamics
open scoped Manifold MatrixGroups ENNReal

namespace RationalBilliards
namespace Sat18Cnt

open Sat11Top Sat12Com Sat13 Sec13 TauCeti.RiemannSurface

set_option linter.unusedSectionVars false

section One

variable {S₀ : Type} [TopologicalSpace S₀] [T2Space S₀] [CompactSpace S₀] [ConnectedSpace S₀]
  [bc : ChartedSpace ℂ S₀] [IsManifold 𝓘(ℝ, ℂ) ((⊤ : ℕ∞) : WithTop ℕ∞) S₀] {m : ℕ}
  {p₀ : Fin m → S₀} {κ : Fin m → ℕ} {α : TranslationStructure S₀ p₀ κ}
  {𝓛 : FlatLoc S₀ (range p₀)}

/-- a holomorphic function whose differential is `ω` at `y` is a primitive in the smooth structure
-/
lemma isPrimAt_of_holo (α : TranslationStructure S₀ p₀ κ) {f : S₀ → ℂ} {y : S₀}
    (h1 : @MDifferentiableAt ℂ _ ℂ _ _ ℂ _ 𝓘(ℂ) S₀ _ α.complexCharts ℂ _ _ ℂ _ 𝓘(ℂ) ℂ _ _ f y)
    (h2 : ∀ v : @TangentSpace ℂ _ ℂ _ _ ℂ _ 𝓘(ℂ) S₀ _ α.complexCharts y,
      @mvfderiv ℂ _ ℂ _ _ ℂ _ 𝓘(ℂ) S₀ _ α.complexCharts ℂ _ _ f y v = α.ω y v) :
    IsPrimAt α f y := by
  obtain ⟨L, hL, hLv⟩ := @Sat10Top.hasMFDerivAt_real S₀ _ α.complexCharts f y h1
  have h3 := @ContMDiffAt.mdifferentiableAt ℝ _ ℂ _ _ ℂ _ 𝓘(ℝ, ℂ) S₀ _ bc ℂ _ _ ℂ _ 𝓘(ℝ, ℂ) S₀ _
    α.complexCharts id y 1 (α.contMDiff_id_toComplex y) one_ne_zero
  have h5 := @MDifferentiableAt.hasMFDerivAt ℝ _ ℂ _ _ ℂ _ 𝓘(ℝ, ℂ) S₀ _ bc ℂ _ _ ℂ _ 𝓘(ℝ, ℂ) S₀ _
    α.complexCharts id y h3
  have h4 := @HasMFDerivAt.comp ℝ _ ℂ _ _ ℂ _ 𝓘(ℝ, ℂ) S₀ _ bc ℂ _ _ ℂ _ 𝓘(ℝ, ℂ) S₀ _
    α.complexCharts ℂ _ _ ℂ _ 𝓘(ℝ, ℂ) ℂ _ _ id y f _ _ hL h5
  refine ⟨_, h4, fun v => ?_⟩
  rw [TranslationStructure.complexCovector_def, ← h2]
  exact hLv _

/-- **a natural coordinate at a regular point is a primitive** -/
lemma isPrimAt_natural (h𝓛 : IsNatural α 𝓛) {x : S₀} (hx : x ∉ range p₀) :
    ∀ᶠ y in 𝓝 x, IsPrimAt α (𝓛.c x) y := by
  obtain ⟨hcm, hco⟩ := h𝓛.2 x
  have h1 : ∀ᶠ y in 𝓝 x, y ∈ (𝓛.c x).source ∧ 𝓛.c x y ∈ ball (0 : ℂ) (𝓛.δ x) := by
    refine Eventually.and ((𝓛.c x).open_source.mem_nhds (𝓛.mem x))
      (((𝓛.c x).continuousAt (𝓛.mem x)).eventually (isOpen_ball.mem_nhds ?_))
    rw [𝓛.c_self]; exact mem_ball_self (𝓛.δ_pos x)
  filter_upwards [h1] with y ⟨h2, h3⟩
  obtain ⟨h4, h5⟩ := @form_apply S₀ _ α.complexCharts (𝓛.c x) hcm y h2
  refine isPrimAt_of_holo α h4 fun v => ?_
  rw [h5 α.ω v, hco _ h3, 𝓛.k_zero x hx]
  simp

/-- two primitives near a point differ by a constant -/
lemma prim_sub_const {P Q : S₀ → ℂ} {x : S₀} (hP : ∀ᶠ y in 𝓝 x, IsPrimAt α P y)
    (hQ : ∀ᶠ y in 𝓝 x, IsPrimAt α Q y) : ∀ᶠ y in 𝓝 x, P y - Q y = P x - Q x := by
  obtain ⟨O₁, h1, hO₁, hx₁⟩ := eventually_nhds_iff.1 hP
  obtain ⟨O₂, h2, hO₂, hx₂⟩ := eventually_nhds_iff.1 hQ
  obtain ⟨W, hW, h⟩ := exists_diff_const (p₀ := p₀) (κ := κ) hO₁ hO₂ hx₁ hx₂
  filter_upwards [hW] with y hy using h α P Q h1 h2 y hy

/-- **a map has flat coordinate `Φ` if a primitive reads `Φ` on it, up to a constant** -/
theorem sol_of_prim (h𝓛 : IsNatural α 𝓛) {T : Type*} [TopologicalSpace T] {e : T → S₀} {Φ : T → ℂ}
    {t : T} (hc : ContinuousAt e t) (hreg : e t ∉ range p₀) {P : S₀ → ℂ}
    (hP : ∀ᶠ y in 𝓝 (e t), IsPrimAt α P y) (hΦ : ∀ᶠ s in 𝓝 t, P (e s) - P (e t) = Φ s - Φ t) :
    Sol 𝓛 e Φ t := by
  refine ⟨hc, hreg, ?_⟩
  filter_upwards [hc.eventually (prim_sub_const (isPrimAt_natural h𝓛 hreg) hP), hΦ] with s h1 h2
  rw [𝓛.c_self] at h1
  rw [← h2]
  linear_combination h1

/-- conversely every primitive reads `Φ` up to a constant -/
theorem prim_of_sol (h𝓛 : IsNatural α 𝓛) {T : Type*} [TopologicalSpace T] {e : T → S₀} {Φ : T → ℂ}
    {t : T} (h : Sol 𝓛 e Φ t) {P : S₀ → ℂ} (hP : ∀ᶠ y in 𝓝 (e t), IsPrimAt α P y) :
    ∀ᶠ s in 𝓝 t, P (e s) - P (e t) = Φ s - Φ t := by
  filter_upwards [h.cont.eventually (prim_sub_const (isPrimAt_natural h𝓛 h.notMem) hP), h.dev]
    with s h1 h2
  rw [𝓛.c_self] at h1
  rw [← h2]
  linear_combination -h1

/-- a developing map is differentiable -/
lemma mdiff_of_sol (h𝓛 : IsNatural α 𝓛) {v : ℂ} {E : ℂ → S₀} {z : ℂ}
    (hs : Sol 𝓛 E (fun w => w * v) z) : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) E z := by
  set c := 𝓛.c (E z) with hc
  obtain ⟨hcm, hco⟩ := h𝓛.2 (E z)
  have h0 : (0 : ℂ) ∈ c.target := 𝓛.ball_sub _ (mem_ball_self (𝓛.δ_pos _))
  have hsrc : ∀ᶠ s in 𝓝 z, E s ∈ c.source :=
    hs.cont.eventually (c.open_source.mem_nhds (𝓛.mem _))
  have h1 : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 c.symm (0 : ℂ) := by
    have h2 := @contMDiffAt_symm_real S₀ _ α.complexCharts α.isRiemannSurface c hcm 0 h0
    exact @ContMDiffAt.comp ℝ _ ℂ _ _ ℂ _ 𝓘(ℝ, ℂ) ℂ _ ℂ _ _ ℂ _ 𝓘(ℝ, ℂ) S₀ _
      ℂ _ _ ℂ _ 𝓘(ℝ, ℂ) S₀ _ _ α.complexCharts bc c.symm 1 id 0
      (α.contMDiff_id_fromComplex (c.symm 0)) h2
  have hθ : DifferentiableAt ℝ (fun s : ℂ => s * v - z * v) z := by fun_prop
  have h2 : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun s => c.symm (s * v - z * v)) z :=
    MDifferentiableAt.comp (I' := 𝓘(ℝ, ℂ)) z (g := c.symm) (f := fun s : ℂ => s * v - z * v)
      (by rw [sub_self]; exact h1.mdifferentiableAt one_ne_zero) hθ.mdifferentiableAt
  refine h2.congr_of_eventuallyEq ?_
  filter_upwards [hs.dev, hsrc] with s h3 h4
  rw [← h3, c.left_inv h4]

/-- the derivative of a primitive along a map, the same for all primitives -/
lemma hasFDerivAt_prim_comp {P Q : S₀ → ℂ} {E : ℂ → S₀} {z : ℂ} (hP : IsPrimAt α P (E z))
    (hQ : IsPrimAt α Q (E z)) (hE : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) E z) :
    ∃ L : ℂ →L[ℝ] ℂ, HasFDerivAt (fun w => P (E w)) L z ∧ HasFDerivAt (fun w => Q (E w)) L z := by
  obtain ⟨L₁, hL₁, h₁⟩ := hP
  obtain ⟨L₂, hL₂, h₂⟩ := hQ
  let D : ℂ →L[ℝ] ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) E z
  let M₁ : ℂ →L[ℝ] ℂ := L₁
  let M₂ : ℂ →L[ℝ] ℂ := L₂
  have d₁ : HasFDerivAt (fun z => P (E z)) (M₁.comp D) z :=
    (HasMFDerivAt.comp z hL₁ hE.hasMFDerivAt).hasFDerivAt
  have d₂ : HasFDerivAt (fun z => Q (E z)) (M₂.comp D) z :=
    (HasMFDerivAt.comp z hL₂ hE.hasMFDerivAt).hasFDerivAt
  refine ⟨M₁.comp D, d₁, d₂.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)⟩
  exact ((h₁ _).trans (h₂ _).symm).symm

end One

section Conv

variable {S₀ : Type} [TopologicalSpace S₀] [T2Space S₀] [CompactSpace S₀] [ConnectedSpace S₀]
  [bc : ChartedSpace ℂ S₀] [IsManifold 𝓘(ℝ, ℂ) ((⊤ : ℕ∞) : WithTop ℕ∞) S₀] {m : ℕ}
  {p₀ : Fin m → S₀} {κ : Fin m → ℕ}
  {a : ℕ → TranslationStructure S₀ p₀ κ} {a₀ : TranslationStructure S₀ p₀ κ}

/-- **near a regular point the flat coordinates of `a n` and `a₀` differ by little**, in the
Lipschitz sense -/
theorem _root_.RationalBilliards.Sec13.Conv.exists_lip (h : Conv a a₀) {x : S₀}
    (hx : x ∉ range p₀) :
    ∃ O : Set S₀, IsOpen O ∧ x ∈ O ∧ O ⊆ (range p₀)ᶜ ∧ ∃ P₀ : S₀ → ℂ, (∀ y ∈ O, IsPrimAt a₀ P₀ y) ∧
      ∃ P : ℕ → S₀ → ℂ, (∀ n, ∀ y ∈ O, IsPrimAt (a n) (P n) y) ∧ ∀ ε > 0, ∀ᶠ n in atTop,
        ∀ y ∈ O, ∀ y' ∈ O, ‖(P n y - P₀ y) - (P n y' - P₀ y')‖ ≤ ε * ‖P₀ y - P₀ y'‖ := by
  set c := chartAt ℂ x with hcd
  have hc : c ∈ atlas ℂ S₀ := chart_mem_atlas ℂ x
  have hxs : x ∈ c.source := mem_chart_source ℂ x
  have hsy : Tendsto c.symm (𝓝 (c x)) (𝓝 x) := by
    have := (c.continuousAt_symm (c.map_source hxs)).tendsto
    rwa [c.left_inv hxs] at this
  obtain ⟨R, hR, hb⟩ := Metric.nhds_basis_closedBall.mem_iff.1
    ((c.open_target.eventually_mem (c.map_source hxs)).and
      (hsy.eventually ((isOpen_unmarked p₀).mem_nhds hx)))
  have hbt : closedBall (c x) R ⊆ c.target := fun z hz => (hb hz).1
  -- the lower bound of the form
  obtain ⟨b, hb0, hbl⟩ := exists_lower a₀ hc (isCompact_closedBall (c x) R) hbt
    fun z hz => (hb hz).2
  set L₀ := cvL a₀ c (c x) with hL₀
  have hcont : ContinuousAt (cvL a₀ c) (c x) :=
    (continuousOn_cvL a₀ hc).continuousAt (c.open_target.mem_nhds (c.map_source hxs))
  obtain ⟨r₁, hr₁, hr₁b⟩ := Metric.eventually_nhds_iff_ball.1
    (hcont.eventually (ball_mem_nhds _ (half_pos hb0)))
  set r := min R r₁ with hr
  have hr0 : 0 < r := lt_min hR hr₁
  have hrR : ball (c x) r ⊆ closedBall (c x) R :=
    (ball_subset_ball (min_le_left _ _)).trans ball_subset_closedBall
  obtain ⟨Φ₀, -, hΦ₀⟩ := exists_dev a₀ hc hR hbt
  choose Φ _ hΦ using fun n => exists_dev (a n) hc hR hbt
  have hrb : ball (c x) r ⊆ ball (c x) R := ball_subset_ball (min_le_left _ _)
  -- `Φ₀` expands distances
  have hexp : ∀ z ∈ ball (c x) r, ∀ z' ∈ ball (c x) r, b / 2 * ‖z - z'‖ ≤ ‖Φ₀ z - Φ₀ z'‖ := by
    intro z hz z' hz'
    have h1 := (convex_ball (c x) r).norm_image_sub_le_of_norm_hasFDerivWithin_le
      (f := fun z => Φ₀ z - L₀ z) (f' := fun z => cvL a₀ c z - L₀) (C := b / 2)
      (fun z hz => ((hΦ₀ z (hrb hz)).sub L₀.hasFDerivAt).hasFDerivWithinAt)
      (fun z hz => by
        have := hr₁b z (ball_subset_ball (min_le_right _ _) hz)
        rw [dist_eq_norm] at this
        exact this.le) hz' hz
    have h2 := hbl (c x) (mem_closedBall_self hR.le) (z - z')
    have h3 : L₀ (z - z') = (Φ₀ z - Φ₀ z') - ((Φ₀ z - L₀ z) - (Φ₀ z' - L₀ z')) := by
      rw [map_sub]; ring
    have h4 := norm_sub_le (Φ₀ z - Φ₀ z') ((Φ₀ z - L₀ z) - (Φ₀ z' - L₀ z'))
    rw [← h3] at h4
    linarith
  refine ⟨c.source ∩ c ⁻¹' ball (c x) r, c.isOpen_inter_preimage isOpen_ball,
    ⟨hxs, mem_ball_self (x := c x) hr0⟩, fun y hy => ?_, fun y => Φ₀ (c y),
    fun y hy => isPrimAt_dev hc hy.1 (hΦ₀ _ (hrb hy.2)), fun n y => Φ n (c y),
    fun n y hy => isPrimAt_dev hc hy.1 (hΦ n _ (hrb hy.2)), fun ε hε => ?_⟩
  · have := (hb (hrR hy.2)).2
    rwa [c.left_inv hy.1] at this
  · filter_upwards [h c hc _ hbt (isCompact_closedBall _ _) (ε * (b / 2)) (by positivity)]
      with n hn y hy y' hy'
    have h1 := (convex_ball (c x) r).norm_image_sub_le_of_norm_hasFDerivWithin_le
      (f := fun z => Φ n z - Φ₀ z) (f' := fun z => cvL (a n) c z - cvL a₀ c z) (C := ε * (b / 2))
      (fun z hz => ((hΦ n z (hrb hz)).sub (hΦ₀ z (hrb hz))).hasFDerivWithinAt)
      (fun z hz => ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v =>
        hn z (hrR hz) v) hy'.2 hy.2
    refine h1.trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hexp _ hy.2 _ hy'.2) hε.le

/-- the linear map of the ellipse with half axes `W`, `d` -/
noncomputable def ellMap (W d : ℝ) : ℂ →L[ℝ] ℂ :=
  Complex.equivRealProdCLM.symm.toContinuousLinearMap.comp
    ((W • Complex.reCLM).prod (d • Complex.imCLM))

lemma ellMap_apply (W d : ℝ) (z : ℂ) : ellMap W d z = ⟨W * z.re, d * z.im⟩ := by
  apply Complex.ext <;> simp [ellMap]

lemma ellMap_inv {W d : ℝ} (hW : W ≠ 0) (hd : d ≠ 0) (z : ℂ) :
    ellMap W d (ellMap W⁻¹ d⁻¹ z) = z := by
  rw [ellMap_apply, ellMap_apply]; apply Complex.ext <;> simp <;> field_simp

lemma ellMap_inv' {W d : ℝ} (hW : W ≠ 0) (hd : d ≠ 0) (z : ℂ) :
    ellMap W⁻¹ d⁻¹ (ellMap W d z) = z := by
  rw [ellMap_apply, ellMap_apply]; apply Complex.ext <;> simp <;> field_simp

/-- (D) the open ellipse with half axes `W`, `d` around `0` -/
noncomputable def Ell (W d : ℝ) : Set ℂ := ellMap W⁻¹ d⁻¹ ⁻¹' ball 0 1

lemma isOpen_ell (W d : ℝ) : IsOpen (Ell W d) := isOpen_ball.preimage (ellMap W⁻¹ d⁻¹).continuous

lemma convex_ell (W d : ℝ) : Convex ℝ (Ell W d) :=
  (convex_ball (0 : ℂ) 1).linear_preimage (ellMap W⁻¹ d⁻¹).toLinearMap

lemma mem_ell {W d : ℝ} {z : ℂ} : z ∈ Ell W d ↔ (W⁻¹ * z.re) ^ 2 + (d⁻¹ * z.im) ^ 2 < 1 := by
  rw [Ell, mem_preimage, mem_ball_zero_iff, ellMap_apply, Complex.norm_eq_sqrt_sq_add_sq,
    Real.sqrt_lt' one_pos, one_pow]

/-- **the pullback of the form of `a n` by a developing map of `a₀`** -/
theorem _root_.RationalBilliards.Sec13.Conv.pullback (h : Conv a a₀) {𝓛₀ : FlatLoc S₀ (range p₀)}
    (h𝓛₀ : IsNatural a₀ 𝓛₀) {v : ℂ} (hv : v ≠ 0) {E : ℂ → S₀} {W d : ℝ} (hW : 0 < W) (hd : 0 < d)
    (hE : ∀ z ∈ ellMap W d '' closedBall 0 1, Sol 𝓛₀ E (fun w => w * v) z) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∃ G : ℂ → ℂ,
      (∀ 𝓛 : FlatLoc S₀ (range p₀), IsNatural (a n) 𝓛 → ∀ z ∈ Ell W d, Sol 𝓛 E G z) ∧
      ∀ z ∈ Ell W d, ∀ z' ∈ Ell W d, ‖(G z - z * v) - (G z' - z' * v)‖ ≤ ε * ‖z - z'‖ := by
  classical
  have hvn := norm_pos_iff.2 hv
  set K := ellMap W d '' closedBall 0 1 with hK
  have hKc : IsCompact K := (isCompact_closedBall _ _).image (ellMap W d).continuous
  have hEll : Ell W d ⊆ K := fun z hz =>
    ⟨_, ball_subset_closedBall hz, ellMap_inv hW.ne' hd.ne' z⟩
  -- a primitive at every point, for every structure
  choose Q hQ using fun (β : TranslationStructure S₀ p₀ κ) (y : S₀) =>
    exists_c1_prim β y
  let η : ℕ → ℂ → ℂ →L[ℝ] ℂ := fun n w => fderiv ℝ (fun z => Q (a n) (E w) (E z)) w
  have hη : ∀ n, ∀ w ∈ K, ∀ P : S₀ → ℂ, IsPrimAt (a n) P (E w) →
      HasFDerivAt (fun z => P (E z)) (η n w) w := by
    intro n w hw P hP
    obtain ⟨L, h1, h2⟩ := hasFDerivAt_prim_comp hP (hQ (a n) (E w)).2.self_of_nhds
      (mdiff_of_sol h𝓛₀ (hE w hw))
    have : η n w = L := h2.fderiv
    rw [this]; exact h1
  let V : ℂ →L[ℝ] ℂ := (ContinuousLinearMap.mul ℝ ℂ).flip v
  have hV : ∀ z, V z = z * v := fun z => rfl
  -- the bound, near every point
  have hbd : ∀ᶠ n in atTop, ∀ w ∈ K, ‖η n w - V‖ ≤ ε := by
    have hloc : ∀ z ∈ K, ∃ O ∈ 𝓝 z, ∀ᶠ n in atTop, ∀ w ∈ O ∩ K, ‖η n w - V‖ ≤ ε := by
      intro z hz
      have hs := hE z hz
      obtain ⟨O, hO, hzO, -, P₀, hP₀, P, hP, hlip⟩ := h.exists_lip hs.notMem
      have h1 := prim_of_sol h𝓛₀ hs (P := P₀) (by
        filter_upwards [hO.mem_nhds hzO] with y hy using hP₀ y hy)
      have h2 : ∀ᶠ w in 𝓝 z, E w ∈ O := hs.cont.eventually (hO.mem_nhds hzO)
      obtain ⟨ρ, hρ, hb⟩ := Metric.eventually_nhds_iff_ball.1 (h1.and h2)
      refine ⟨ball z ρ, ball_mem_nhds z hρ, ?_⟩
      filter_upwards [hlip (ε / ‖v‖) (by positivity)] with n hn w ⟨hw, hwK⟩
      have hd1 := (hη n w hwK (P n) (hP n _ (hb w hw).2)).sub (V.hasFDerivAt (x := w))
      refine hd1.le_of_lip' hε.le ?_
      filter_upwards [isOpen_ball.mem_nhds hw] with w' hw'
      have h3 := hn _ (hb w' hw').2 _ (hb w hw).2
      have e1 := (hb w' hw').1
      have e2 := (hb w hw).1
      have h4 : P₀ (E w') - P₀ (E w) = (w' - w) * v := by linear_combination e1 - e2
      rw [h4, norm_mul] at h3
      have h5 : P n (E w') - V w' - (P n (E w) - V w) =
          (P n (E w') - P₀ (E w')) - (P n (E w) - P₀ (E w)) := by
        rw [hV, hV]; linear_combination h4
      show ‖P n (E w') - V w' - (P n (E w) - V w)‖ ≤ _
      rw [h5]
      refine h3.trans (le_of_eq ?_)
      field_simp
    choose! O hO hOn using hloc
    obtain ⟨t, ht, hcov⟩ := hKc.elim_nhds_subcover O hO
    filter_upwards [(Filter.eventually_all_finset t).2 fun z hz => hOn z (ht z hz)] with n hn w hw
    obtain ⟨z, hz, hwz⟩ := mem_iUnion₂.1 (hcov hw)
    exact hn z hz w ⟨hwz, hw⟩
  filter_upwards [hbd] with n hn
  -- the primitive on the ellipse
  let T := ellMap W d
  let T' := ellMap W⁻¹ d⁻¹
  have hTT' : ∀ z, T (T' z) = z := ellMap_inv hW.ne' hd.ne'
  have hT'T : ∀ z, T' (T z) = z := ellMap_inv' hW.ne' hd.ne'
  have hlocp : ∀ w ∈ K, ∃ F : ℂ → ℂ, ∀ᶠ w' in 𝓝 w, w' ∈ K → HasFDerivAt F (η n w') w' := by
    intro w hw
    refine ⟨fun z => Q (a n) (E w) (E z), ?_⟩
    filter_upwards [(hE w hw).cont.eventually (hQ (a n) (E w)).2] with w' h1 h2
    exact hη n w' h2 _ h1
  -- extend past the closed ball: the solutions exist on a neighbourhood
  obtain ⟨F, hF⟩ : ∃ F, ∀ z ∈ ball (0 : ℂ) 1, HasFDerivAt F ((η n (T z)).comp T) z := by
    -- exhaust the open ball by closed balls of radius `< 1`
    have hstep : ∀ ρ, 0 < ρ → ρ < 1 → ∃ F, ∀ z ∈ ball (0 : ℂ) ρ,
        HasFDerivAt F ((η n (T z)).comp T) z := by
      intro ρ hρ hρ1
      obtain ⟨F, hF⟩ := Sat10Top.exists_prim_ball (η := fun z => (η n (T z)).comp T) (z₀ := 0) hρ
        (fun z hz => by
          have hzb : z ∈ ball (0 : ℂ) 1 := closedBall_subset_ball hρ1 hz
          obtain ⟨F, hF⟩ := hlocp (T z) ⟨z, ball_subset_closedBall hzb, rfl⟩
          refine ⟨fun w => F (T w), ?_⟩
          filter_upwards [(T.continuous.continuousAt (x := z)).eventually hF,
            isOpen_ball.mem_nhds hzb] with w h1 h2
          exact (h1 ⟨w, ball_subset_closedBall h2, rfl⟩).comp w T.hasFDerivAt)
      exact ⟨F, hF⟩
    choose! f hf using hstep
    let F : ℂ → ℂ := fun z => f ((‖z‖ + 1) / 2) z - f ((‖z‖ + 1) / 2) 0
    have hrad : ∀ z ∈ ball (0 : ℂ) 1, 0 < (‖z‖ + 1) / 2 ∧ (‖z‖ + 1) / 2 < 1 ∧
        ‖z‖ < (‖z‖ + 1) / 2 := fun z hz => by
      have h1 := mem_ball_zero_iff.1 hz
      have h2 := norm_nonneg z
      refine ⟨by positivity, by linarith, by linarith⟩
    have hcst : ∀ ρ₁ ρ₂, 0 < ρ₁ → ρ₁ < 1 → 0 < ρ₂ → ρ₂ < 1 → ∀ z ∈ ball (0 : ℂ) (min ρ₁ ρ₂),
        f ρ₁ z - f ρ₁ 0 = f ρ₂ z - f ρ₂ 0 := by
      intro ρ₁ ρ₂ h1 h2 h3 h4 z hz
      have hd : ∀ w ∈ ball (0 : ℂ) (min ρ₁ ρ₂), HasFDerivAt (fun z => f ρ₁ z - f ρ₂ z)
          (0 : ℂ →L[ℝ] ℂ) w := fun w hw => by
        have := (hf ρ₁ h1 h2 w (ball_subset_ball (min_le_left _ _) hw)).sub
          (hf ρ₂ h3 h4 w (ball_subset_ball (min_le_right _ _) hw))
        rwa [sub_self] at this
      have h5 := isOpen_ball.is_const_of_fderiv_eq_zero (convex_ball _ _).isPreconnected
        (fun z hz => (hd z hz).differentiableAt.differentiableWithinAt)
        (fun z hz => (hd z hz).fderiv) hz (mem_ball_self (lt_min h1 h3))
      linear_combination h5
    refine ⟨F, fun z hz => ?_⟩
    obtain ⟨h1, h2, h3⟩ := hrad z hz
    refine ((hf _ h1 h2 z (mem_ball_zero_iff.2 h3)).sub_const (f ((‖z‖ + 1) / 2) 0))
      |>.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.2 h3), isOpen_ball.mem_nhds hz]
      with w h4 h5
    obtain ⟨h6, h7, h8⟩ := hrad w h5
    exact hcst _ _ h6 h7 h1 h2 w (mem_ball_zero_iff.2 (lt_min h8 (mem_ball_zero_iff.1 h4)))
  let G : ℂ → ℂ := fun z => F (T' z)
  have hG : ∀ z ∈ Ell W d, HasFDerivAt G (η n z) z := by
    intro z hz
    have h1 := (hF (T' z) hz).comp z T'.hasFDerivAt
    rw [hTT'] at h1
    refine h1.congr_fderiv (ContinuousLinearMap.ext fun u => ?_)
    show η n z (T (T' u)) = η n z u
    rw [hTT']
  refine ⟨G, fun 𝓛 h𝓛 z hz => ?_, fun z hz z' hz' => ?_⟩
  · have hs := hE z (hEll hz)
    obtain ⟨-, hP⟩ := hQ (a n) (E z)
    refine sol_of_prim h𝓛 hs.cont hs.notMem hP ?_
    obtain ⟨ρ, hρ, hb⟩ := Metric.eventually_nhds_iff_ball.1
      ((hs.cont.eventually hP).and ((isOpen_ell W d).mem_nhds hz))
    have hd : ∀ w ∈ ball z ρ, HasFDerivAt (fun z' => Q (a n) (E z) (E z') - G z')
        (0 : ℂ →L[ℝ] ℂ) w := fun w hw => by
      have := (hη n w (hEll (hb w hw).2) _ (hb w hw).1).sub (hG w (hb w hw).2)
      rwa [sub_self] at this
    filter_upwards [ball_mem_nhds z hρ] with w hw
    have h5 := isOpen_ball.is_const_of_fderiv_eq_zero (convex_ball _ _).isPreconnected
      (fun z hz => (hd z hz).differentiableAt.differentiableWithinAt)
      (fun z hz => (hd z hz).fderiv) hw (mem_ball_self hρ)
    linear_combination h5
  · exact (convex_ell W d).norm_image_sub_le_of_norm_hasFDerivWithin_le
      (f := fun z => G z - z * v) (f' := fun z => η n z - V) (C := ε)
      (fun z hz => ((hG z hz).sub (V.hasFDerivAt (x := z))).hasFDerivWithinAt)
      (fun z hz => hn z (hEll hz)) hz' hz

end Conv

end Sat18Cnt
end RationalBilliards
