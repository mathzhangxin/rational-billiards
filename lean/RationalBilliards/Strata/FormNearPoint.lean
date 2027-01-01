/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import PaperLib.Dynamics.HomogeneousTeichmullerRigidity.EskinMirzakhaniMohammadi

/-!
# The form of a translation structure near a point

The abelian differential of a translation structure has local primitives in the smooth structure of
the surface (`exists_local_prim`), does not vanish off the marked points, and a form with local
primitives has a primitive on a disc; a holomorphic function on a disc has a primitive
(`exists_prim_ray`).
-/

/-! ## 1. Primitives -/

namespace RationalBilliards
namespace Sat10Top
section Prim
open Set Filter Topology Metric MeasureTheory

set_option maxHeartbeats 400000 in
/-- **A holomorphic function on a disc has a primitive on the disc of half the radius**, by the ray
integral `F(w) = ∫₀¹ f(c + t (w - c)) (w - c) dt`. -/
lemma exists_prim_ray {f : ℂ → ℂ} {c : ℂ} {r : ℝ} (hf : DifferentiableOn ℂ f (ball c r)) :
    ∃ F : ℂ → ℂ, ∀ w ∈ ball c (r / 2), HasDerivAt F (f w) w := by
  have hdf : DifferentiableOn ℂ (deriv f) (ball c r) := hf.deriv isOpen_ball
  let G : ℂ → ℝ → ℂ := fun w t => f (c + t * (w - c)) * (w - c)
  let G' : ℂ → ℝ → ℂ := fun w t => deriv f (c + t * (w - c)) * t * (w - c) + f (c + t * (w - c))
  have hin : ∀ {ρ : ℝ} {w : ℂ} {t : ℝ}, w ∈ closedBall c ρ → t ∈ Icc (0 : ℝ) 1 →
      c + t * (w - c) ∈ closedBall c ρ := by
    intro ρ w t hw ht
    rw [mem_closedBall, dist_eq_norm] at hw ⊢
    rw [add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans hw
  refine ⟨fun w => ∫ t in (0 : ℝ)..1, G w t, fun w hw => ?_⟩
  have hr : 0 < r := by linarith [pos_of_mem_ball hw]
  have hsub : closedBall c (r / 2) ⊆ ball c r := closedBall_subset_ball (by linarith)
  have hcont : ∀ v ∈ ball c (r / 2), ContinuousOn (fun t : ℝ => c + (t : ℂ) * (v - c)) (Icc 0 1) :=
    fun v _ => by fun_prop
  have hmaps : ∀ v ∈ ball c (r / 2), MapsTo (fun t : ℝ => c + (t : ℂ) * (v - c)) (Icc 0 1)
      (ball c r) := fun v hv t ht => hsub (hin (ball_subset_closedBall hv) ht)
  have hGc : ∀ v ∈ ball c (r / 2), ContinuousOn (G v) (Icc 0 1) := fun v hv =>
    (hf.continuousOn.comp (hcont v hv) (hmaps v hv)).mul continuousOn_const
  have hG'c : ∀ v ∈ ball c (r / 2), ContinuousOn (G' v) (Icc 0 1) := fun v hv =>
    (((hdf.continuousOn.comp (hcont v hv) (hmaps v hv)).mul (by fun_prop)).mul
      continuousOn_const).add (hf.continuousOn.comp (hcont v hv) (hmaps v hv))
  obtain ⟨B₁, hB₁⟩ := (isCompact_closedBall c (r / 2)).exists_bound_of_continuousOn
    (hdf.continuousOn.mono hsub)
  obtain ⟨B₂, hB₂⟩ := (isCompact_closedBall c (r / 2)).exists_bound_of_continuousOn
    (hf.continuousOn.mono hsub)
  have huI : Set.uIcc (0 : ℝ) 1 = Icc 0 1 := uIcc_of_le zero_le_one
  have huO : uIoc (0 : ℝ) 1 ⊆ Icc 0 1 := by rw [uIoc_of_le zero_le_one]; exact Ioc_subset_Icc_self
  have key := (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (𝕜 := ℂ)
    (μ := volume) (a := 0) (b := 1) (F := G) (F' := G') (x₀ := w) (s := ball c (r / 2))
    (bound := fun _ => B₁ * (r / 2) + B₂) (isOpen_ball.mem_nhds hw) ?_ ?_ ?_ ?_ ?_ ?_).2
  · convert key using 1
    -- the integrand is the derivative of `t ↦ t f(c + t (w - c))`
    have h1 : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun t : ℝ => (t : ℂ) * f (c + t * (w - c)))
        (G' w t) t := by
      intro t ht
      rw [huI] at ht
      have h2 : HasDerivAt f (deriv f (c + t * (w - c))) (c + t * (w - c)) :=
        ((hf _ (hmaps w hw ht)).differentiableAt (isOpen_ball.mem_nhds (hmaps w hw ht))).hasDerivAt
      have h3 : HasDerivAt (fun t : ℝ => c + (t : ℂ) * (w - c)) (1 * (w - c)) t :=
        ((Complex.ofRealCLM.hasDerivAt (x := t)).mul_const (w - c)).const_add c
      have h5 : HasDerivAt (fun t : ℝ => f (c + (t : ℂ) * (w - c)))
          (deriv f (c + t * (w - c)) * (1 * (w - c))) t := h2.comp t h3
      have h6 : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 t := Complex.ofRealCLM.hasDerivAt (x := t)
      refine (h6.mul h5).congr_deriv ?_
      change _ = deriv f (c + t * (w - c)) * t * (w - c) + f (c + t * (w - c))
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h1
      ((huI ▸ hG'c w hw : ContinuousOn (G' w) (uIcc 0 1)).intervalIntegrable)]
    simp
  · filter_upwards [isOpen_ball.mem_nhds hw] with v hv
    exact ((hGc v hv).mono huO).aestronglyMeasurable measurableSet_uIoc
  · exact (huI ▸ hGc w hw : ContinuousOn (G w) (uIcc 0 1)).intervalIntegrable
  · exact ((hG'c w hw).mono huO).aestronglyMeasurable measurableSet_uIoc
  · refine Eventually.of_forall fun t ht v hv => ?_
    have ht' := huO ht
    have hm := hin (ball_subset_closedBall hv) ht'
    have e1 := hB₁ _ hm
    have e2 := hB₂ _ hm
    have e3 : ‖v - c‖ ≤ r / 2 := by rw [← dist_eq_norm]; exact (mem_ball.1 hv).le
    have hB : 0 ≤ B₁ := (norm_nonneg _).trans e1
    refine (norm_add_le _ _).trans (add_le_add ?_ e2)
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht'.1]
    calc _ ≤ B₁ * 1 * (r / 2) := by
          have h0 := ht'.1
          have h1 := ht'.2
          gcongr
      _ = _ := by ring
  · exact intervalIntegrable_const
  · refine Eventually.of_forall fun t ht v hv => ?_
    have ht' := huO ht
    have h2 : HasDerivAt f (deriv f (c + t * (v - c))) (c + t * (v - c)) :=
      ((hf _ (hmaps v hv ht')).differentiableAt (isOpen_ball.mem_nhds (hmaps v hv ht'))).hasDerivAt
    have h3 : HasDerivAt (fun v : ℂ => c + (t : ℂ) * (v - c)) ((t : ℂ) * 1) v :=
      (((hasDerivAt_id v).sub_const c).const_mul (t : ℂ)).const_add c
    have h5 : HasDerivAt (fun v : ℂ => f (c + (t : ℂ) * (v - c)))
        (deriv f (c + t * (v - c)) * ((t : ℂ) * 1)) v :=
      HasDerivAt.comp (h₂ := f) (h := fun v : ℂ => c + (t : ℂ) * (v - c)) v h2 h3
    have h6 : HasDerivAt (fun v : ℂ => v - c) 1 v := (hasDerivAt_id v).sub_const c
    refine (h5.mul h6).congr_deriv ?_
    change _ = deriv f (c + t * (v - c)) * t * (v - c) + f (c + t * (v - c))
    ring

/-- `F` is a primitive of the form `η` on `U` -/
def IsPrim (η : ℂ → ℂ →L[ℝ] ℂ) (U : Set ℂ) (F : ℂ → ℂ) : Prop := ∀ w ∈ U, HasFDerivAt F (η w) w

lemma IsPrim.sub_const {η : ℂ → ℂ →L[ℝ] ℂ} {U V : Set ℂ} {F G : ℂ → ℂ} (hU : IsOpen U)
    (hV : IsOpen V) (cU : Convex ℝ U) (cV : Convex ℝ V) (hF : IsPrim η U F) (hG : IsPrim η V G)
    {a b : ℂ} (ha : a ∈ U ∩ V) (hb : b ∈ U ∩ V) : F a - G a = F b - G b := by
  have hd : ∀ w ∈ U ∩ V, HasFDerivAt (fun w => F w - G w) (0 : ℂ →L[ℝ] ℂ) w := fun w hw => by
    have h := (hF w hw.1).sub (hG w hw.2)
    rw [sub_self] at h
    exact h
  exact (hU.inter hV).is_const_of_fderiv_eq_zero (𝕜 := ℝ) (cU.inter cV).isPreconnected
    (fun w hw => (hd w hw).differentiableAt.differentiableWithinAt)
    (fun w hw => (hd w hw).fderiv) ha hb

/-- one extension step -/
lemma prim_step {η : ℂ → ℂ →L[ℝ] ℂ} {z₀ : ℂ} {r δ : ℝ} (hδ : 0 < δ) (hr : δ ≤ r)
    (hloc : ∀ a ∈ ball z₀ r, ∃ F, IsPrim η (ball a δ) F)
    (h : ∃ F, IsPrim η (ball z₀ r) F) : ∃ F, IsPrim η (ball z₀ (r + δ / 4)) F := by
  classical
  obtain ⟨F, hF⟩ := h
  -- the centre of the local ball
  let c : ℂ → ℂ := fun w => z₀ + (((r - δ / 4) / ‖w - z₀‖ : ℝ) : ℂ) * (w - z₀)
  have hcn : ∀ w, r ≤ ‖w - z₀‖ → c w ∈ ball z₀ r := fun w hw => by
    have h0 : 0 < ‖w - z₀‖ := by linarith
    rw [mem_ball, dist_eq_norm]
    simp only [c, add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    rw [abs_of_nonneg (div_nonneg (by linarith) h0.le), div_mul_cancel₀ _ h0.ne']
    linarith
  have hcw : ∀ w, r ≤ ‖w - z₀‖ → w ∈ ball z₀ (r + δ / 4) → w ∈ ball (c w) (3 * δ / 4) := by
    intro w hw hwb
    rw [mem_ball, dist_eq_norm] at hwb
    have h0 : 0 < ‖w - z₀‖ := by linarith
    have e : w - c w = (((‖w - z₀‖ - (r - δ / 4)) / ‖w - z₀‖ : ℝ) : ℂ) * (w - z₀) := by
      have : ((‖w - z₀‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast h0.ne'
      simp only [c]; push_cast; field_simp; ring
    rw [mem_ball, dist_eq_norm, e, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (div_nonneg (by linarith) h0.le), div_mul_cancel₀ _ h0.ne']
    linarith
  -- normalized local primitives
  have hloc' : ∀ a ∈ ball z₀ r, ∃ G, IsPrim η (ball a δ) G ∧
      ∀ w ∈ ball a δ ∩ ball z₀ r, G w = F w := by
    intro a ha
    obtain ⟨G, hG⟩ := hloc a ha
    refine ⟨fun w => G w + (F a - G a), fun w hw => (hG w hw).add_const _, fun w hw => ?_⟩
    have := IsPrim.sub_const isOpen_ball isOpen_ball (convex_ball _ _) (convex_ball _ _) hF hG
      ⟨ha, mem_ball_self hδ⟩ ⟨hw.2, hw.1⟩
    rw [this]; ring
  choose! G hG hGF using hloc'
  let F' : ℂ → ℂ := fun w => if w ∈ ball z₀ r then F w else G (c w) w
  have key : ∀ a ∈ ball z₀ r, ∀ w ∈ ball a δ ∩ ball z₀ (r + δ / 4), F' w = G a w := by
    intro a ha w hw
    by_cases hwr : w ∈ ball z₀ r
    · simp only [F', hwr, ite_true]; exact (hGF a ha w ⟨hw.1, hwr⟩).symm
    · simp only [F', hwr, ite_false]
      have hw' : r ≤ ‖w - z₀‖ := by rw [mem_ball, dist_eq_norm] at hwr; exact not_lt.1 hwr
      have hb := hcn w hw'
      have hwb := hcw w hw' hw.2
      set b := c w
      have hab : ‖a - b‖ < 7 * δ / 4 := by
        have h1 := mem_ball.1 hw.1
        have h2 := mem_ball.1 hwb
        rw [← dist_eq_norm]
        calc dist a b ≤ dist a w + dist w b := dist_triangle _ _ _
          _ < _ := by rw [dist_comm a w]; linarith
      set m := midpoint ℝ a b with hm
      have hma : m ∈ ball a δ := by
        rw [mem_ball, hm, dist_midpoint_left, dist_eq_norm]
        norm_num; linarith
      have hmb : m ∈ ball b δ := by
        rw [mem_ball, hm, dist_midpoint_right, dist_eq_norm]
        norm_num; linarith
      have hmr : m ∈ ball z₀ r := (convex_ball z₀ r).midpoint_mem ha hb
      have h1 := IsPrim.sub_const isOpen_ball isOpen_ball (convex_ball _ _) (convex_ball _ _)
        (hG a ha) (hG b hb) ⟨hma, hmb⟩ ⟨hw.1, ball_subset_ball (by linarith) hwb⟩
      rw [hGF a ha m ⟨hma, hmr⟩, hGF b hb m ⟨hmb, hmr⟩, sub_self] at h1
      exact (sub_eq_zero.1 h1.symm).symm
  refine ⟨F', fun w hw => ?_⟩
  by_cases hwr : w ∈ ball z₀ r
  · refine (hF w hwr).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_ball.mem_nhds hwr] with w' hw'
    simp only [F', hw', ite_true]
  · have hw' : r ≤ ‖w - z₀‖ := by rw [mem_ball, dist_eq_norm] at hwr; exact not_lt.1 hwr
    have hb := hcn w hw'
    have hwb : w ∈ ball (c w) δ := ball_subset_ball (by linarith) (hcw w hw' hw)
    refine (hG _ hb w hwb).congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_ball.inter isOpen_ball).mem_nhds ⟨hwb, hw⟩] with w' h1
    exact key _ hb w' h1

/-- **A locally exact continuous form is exact on discs**: local primitives near every point of a
closed disc give a primitive on the open disc. -/
theorem exists_prim_ball {η : ℂ → ℂ →L[ℝ] ℂ} {z₀ : ℂ} {R : ℝ} (hR : 0 < R)
    (hloc : ∀ z ∈ closedBall z₀ R, ∃ F, ∀ᶠ w in 𝓝 z, HasFDerivAt F (η w) w) :
    ∃ F, IsPrim η (ball z₀ R) F := by
  have h1 : ∀ z ∈ closedBall z₀ R, ∃ ε > 0, ∃ F, IsPrim η (ball z ε) F := fun z hz => by
    obtain ⟨F, hF⟩ := hloc z hz
    obtain ⟨ε, hε, h⟩ := Metric.eventually_nhds_iff_ball.1 hF
    exact ⟨ε, hε, F, h⟩
  choose! ε hε hFε using h1
  obtain ⟨δ, hδ, hball⟩ := lebesgue_number_lemma_of_metric (c := fun z : closedBall z₀ R =>
    ball (z : ℂ) (ε z)) (isCompact_closedBall z₀ R) (fun z => isOpen_ball)
    fun z hz => mem_iUnion.2 ⟨⟨z, hz⟩, mem_ball_self (hε z hz)⟩
  set d := min δ R with hd
  have hd0 : 0 < d := lt_min hδ hR
  have hloc' : ∀ a ∈ closedBall z₀ R, ∃ F, IsPrim η (ball a d) F := fun a ha => by
    obtain ⟨z, hz⟩ := hball a ha
    obtain ⟨F, hF⟩ := hFε z z.2
    exact ⟨F, fun w hw => hF w (hz (ball_subset_ball (min_le_left _ _) hw))⟩
  have h2 : ∀ n : ℕ, ∃ F, IsPrim η (ball z₀ (min (d + n * (d / 4)) R)) F := by
    intro n
    induction n with
    | zero =>
      obtain ⟨F, hF⟩ := hloc' z₀ (mem_closedBall_self hR.le)
      exact ⟨F, fun w hw => hF w (ball_subset_ball (by simp) hw)⟩
    | succ n ih =>
      have hle : d ≤ min (d + n * (d / 4)) R := le_min (by
        have : 0 ≤ (n : ℝ) * (d / 4) := by positivity
        linarith) (min_le_right _ _)
      obtain ⟨F, hF⟩ := prim_step hd0 hle (fun a ha => hloc' a (ball_subset_closedBall
        (ball_subset_ball (min_le_right _ _) ha))) ih
      refine ⟨F, fun w hw => hF w (ball_subset_ball ?_ hw)⟩
      rcases le_total (d + n * (d / 4)) R with h | h
      · rw [min_eq_left h]
        refine (min_le_left _ _).trans (le_of_eq ?_); push_cast; ring
      · rw [min_eq_right h]
        exact (min_le_right _ _).trans (by linarith)
  obtain ⟨n, hn⟩ := exists_nat_gt (R / (d / 4))
  obtain ⟨F, hF⟩ := h2 n
  refine ⟨F, fun w hw => hF w (ball_subset_ball (le_min ?_ le_rfl) hw)⟩
  rw [div_lt_iff₀ (by positivity)] at hn
  linarith

end Prim
end Sat10Top
end RationalBilliards

/-! ## 2. Two facts about holomorphic one-forms

Copied from TauCeti (`Primitive.lean` and `IdentityTheorem.lean` in
`Analysis/Complex/RiemannSurface/Differential`, Apache 2.0, "The Tau Ceti contributors"), whose
modules are not part of the compiled dependencies. -/

namespace RationalBilliards.Sat10Top.OneFormAux

open Filter Function IsManifold Set Topology TauCeti.RiemannSurface TauCeti.RiemannSurface.OneForm
open scoped Manifold

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
  [IsManifold 𝓘(ℂ) 1 X] {ω : OneForm X}

private theorem isOpen_order_locus (p : WithTop ℤ → Prop)
    (hp : ∀ x : X, IsOpen {z : (chartAt ℂ x).target |
      p (_root_.meromorphicOrderAt (ω.coeff (chartAt ℂ x)) z)}) :
    IsOpen {x | p (ω.order x)} := by
  rw [ChartedSpace.isOpen_iff (H := ℂ)]
  intro x
  have ho := (chartAt ℂ x).open_target.isOpenEmbedding_subtypeVal.isOpenMap _ (hp x)
  convert ho using 1
  ext z
  simp only [mem_image, mem_inter_iff, mem_ofPred_eq, Subtype.exists, exists_prop]
  constructor
  · rintro ⟨y, ⟨hy, hys⟩, rfl⟩
    exact ⟨chartAt ℂ x y, (chartAt ℂ x).map_source hy, by
      rwa [← order_eq_of_mem_maximalAtlas (chart_mem_maximalAtlas x) hy], rfl⟩
  · rintro ⟨w, hw, hωw, rfl⟩
    refine ⟨(chartAt ℂ x).symm w, ⟨(chartAt ℂ x).map_target hw, ?_⟩,
      (chartAt ℂ x).right_inv hw⟩
    rwa [order_eq_of_mem_maximalAtlas (chart_mem_maximalAtlas x)
      ((chartAt ℂ x).map_target hw), (chartAt ℂ x).right_inv hw]

/-- The infinite-order locus of an everywhere meromorphic differential is clopen. -/
theorem isClopen_setOfPred_order_eq_top (hω : ∀ x, ω.MeromorphicAt x) :
    IsClopen {x | ω.order x = ⊤} := by
  have hchart (x : X) :
      IsClopen {z : (chartAt ℂ x).target |
        _root_.meromorphicOrderAt (ω.coeff (chartAt ℂ x)) z = ⊤} := by
    apply MeromorphicOn.isClopen_setOfPred_meromorphicOrderAt_eq_top
    intro z hz
    have h := (meromorphicAt_iff_of_mem_maximalAtlas (chart_mem_maximalAtlas x)
      ((chartAt ℂ x).map_target hz)).1 (hω ((chartAt ℂ x).symm z))
    simpa only [(chartAt ℂ x).right_inv hz] using h
  exact ⟨isOpen_compl_iff.1 (isOpen_order_locus (fun a ↦ a ≠ ⊤)
    fun x ↦ (hchart x).isClosed.isOpen_compl),
    isOpen_order_locus (fun a ↦ a = ⊤) fun x ↦ (hchart x).isOpen⟩

/-- A holomorphic differential of infinite order at a point vanishes at that point. -/
theorem apply_eq_zero_of_order_eq_top {x : X} (hω : ω.HolomorphicAt x)
    (hx : ω.order x = ⊤) : ω x = 0 := by
  have ha := (holomorphicAt_def ω x).1 hω
  have hc : ω.coeff (chartAt ℂ x) (chartAt ℂ x x) = 0 := by
    have ho := (order_def ω x).symm.trans hx
    rw [ha.meromorphicOrderAt_eq, ENat.map_eq_top_iff] at ho
    exact (analyticOrderAt_eq_top.1 ho).self_of_nhds
  rw [← (coeff_eq_iff ω (chart_mem_maximalAtlas x) (mem_chart_source ℂ x)).1 rfl,
    hc, zero_smul]

/-- **Unique continuation.** On a connected surface, a holomorphic differential has infinite
order at a point exactly when it is the zero differential. -/
theorem order_eq_top_iff_eq_zero [PreconnectedSpace X] (hω : ∀ x, ω.HolomorphicAt x) (x : X) :
    ω.order x = ⊤ ↔ ω = 0 := by
  refine ⟨fun hx ↦ ?_, fun h ↦ by simp [h]⟩
  have hu := (isClopen_setOfPred_order_eq_top fun y ↦ (hω y).meromorphicAt).eq_univ ⟨x, hx⟩
  funext y
  exact apply_eq_zero_of_order_eq_top (hω y) (eq_univ_iff_forall.1 hu y)

/-- **Local primitives.** A `1`-form holomorphic at `x` is, near `x`, the differential of a
function holomorphic near `x`. -/
theorem exists_mvfderiv_eventuallyEq {x : X} (hω : ω.HolomorphicAt x) :
    ∃ f : X → ℂ, (∀ᶠ y in 𝓝 x, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f y) ∧
      ∀ᶠ y in 𝓝 x, mvfderiv 𝓘(ℂ) f y = ω y := by
  -- In the chart `c` at `x`, `ω = c' dc` for a primitive `G` of the coefficient on a disc.
  let c := chartAt ℂ x
  have hc : c ∈ maximalAtlas 𝓘(ℂ) 1 X := chart_mem_maximalAtlas x
  have hx : x ∈ c.source := mem_chart_source ℂ x
  have hev : ∀ᶠ z in 𝓝 (c x), AnalyticAt ℂ (ω.coeff c) z ∧ z ∈ c.target :=
    ((holomorphicAt_def ω x).1 hω).eventually_analyticAt.and
      (c.open_target.mem_nhds (c.map_source hx))
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 hev
  obtain ⟨G, hG⟩ := exists_prim_ray (f := ω.coeff c) (c := c x) (r := r)
    fun z hz ↦ (hball hz).1.differentiableAt.differentiableWithinAt
  have hnear : ∀ᶠ y in 𝓝 x, y ∈ c.source ∧ c y ∈ Metric.ball (c x) (r / 2) :=
    (c.open_source.eventually_mem hx).and
      (c.continuousAt hx |>.eventually
        (Metric.isOpen_ball.eventually_mem (Metric.mem_ball_self (half_pos hr))))
  refine ⟨G ∘ c, hnear.mono fun y hy ↦ ?_, hnear.mono fun y hy ↦ ?_⟩
  · exact (hG _ hy.2).differentiableAt.mdifferentiableAt.comp y
      (mdifferentiableAt_atlas (chart_mem_atlas ℂ x) hy.1)
  · -- The chart representative of `G ∘ c` is `G` near `c y`.
    have hrep : G ∘ c ∘ c.symm =ᶠ[𝓝 (c y)] G := by
      filter_upwards [c.open_target.mem_nhds (c.map_source hy.1)] with z hz
      simp [c.right_inv hz]
    rw [mvfderiv_eq_deriv_smul hc hy.1, ← (coeff_eq_iff ω hc hy.1).1 rfl, comp_assoc,
      hrep.deriv_eq, (hG _ hy.2).deriv]

end RationalBilliards.Sat10Top.OneFormAux

open Set Filter Topology Metric Dynamics
open scoped Manifold ContDiff

namespace RationalBilliards
namespace Sat10Top

variable {S₀ : Type} [TopologicalSpace S₀] [T2Space S₀] [CompactSpace S₀] [ConnectedSpace S₀]
  [bc : ChartedSpace ℂ S₀] [IsManifold 𝓘(ℝ, ℂ) ((⊤ : ℕ∞) : WithTop ℕ∞) S₀] {m : ℕ}
  {p₀ : Fin m → S₀} {κ : Fin m → ℕ}

/-- real differentials of complex functions on a Riemann surface -/
lemma hasMFDerivAt_real {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] {f : S → ℂ} {x : S}
    (hf : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f x) :
    ∃ L : TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] ℂ, HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f x L ∧
      ∀ v : ℂ, L v = mfderiv 𝓘(ℂ) 𝓘(ℂ) f x v := by
  have h := hf.hasMFDerivAt
  refine ⟨(show ℂ →L[ℂ] ℂ from mfderiv 𝓘(ℂ) 𝓘(ℂ) f x).restrictScalars ℝ, ⟨h.1, ?_⟩, fun v => rfl⟩
  exact h.2.restrictScalars ℝ

/-- **Local primitives of `ω`** in the base smooth structure -/
theorem exists_local_prim (α : TranslationStructure S₀ p₀ κ) (x : S₀) :
    ∃ f : S₀ → ℂ, ∀ᶠ y in 𝓝 x, ∃ L : TangentSpace 𝓘(ℝ, ℂ) y →L[ℝ] ℂ,
      HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f y L ∧ ∀ v, L v = α.complexCovector y v := by
  obtain ⟨f, hf, hdf⟩ := @OneFormAux.exists_mvfderiv_eventuallyEq
    S₀ _ α.complexCharts α.isRiemannSurface α.ω x (α.holomorphic x)
  refine ⟨f, ?_⟩
  filter_upwards [hf, hdf] with y h1 h2
  obtain ⟨L, hL, hLv⟩ := @hasMFDerivAt_real S₀ _ α.complexCharts f y h1
  have h3 := @ContMDiffAt.mdifferentiableAt ℝ _ ℂ _ _ ℂ _ 𝓘(ℝ, ℂ) S₀ _ bc ℂ _ _ ℂ _ 𝓘(ℝ, ℂ) S₀ _
    α.complexCharts id y 1 (α.contMDiff_id_toComplex y) one_ne_zero
  have h5 := @MDifferentiableAt.hasMFDerivAt ℝ _ ℂ _ _ ℂ _ 𝓘(ℝ, ℂ) S₀ _ bc ℂ _ _ ℂ _ 𝓘(ℝ, ℂ) S₀ _
    α.complexCharts id y h3
  have h4 := @HasMFDerivAt.comp ℝ _ ℂ _ _ ℂ _ 𝓘(ℝ, ℂ) S₀ _ bc ℂ _ _ ℂ _ 𝓘(ℝ, ℂ) S₀ _
    α.complexCharts ℂ _ _ ℂ _ 𝓘(ℝ, ℂ) ℂ _ _ id y f _ _ hL h5
  refine ⟨_, h4, fun v => ?_⟩
  rw [TranslationStructure.complexCovector_def, ← h2]
  exact hLv _

/-- `ω` does not vanish off the marked points -/
theorem ω_ne_zero (α : TranslationStructure S₀ p₀ κ) {x : S₀} (hx : x ∉ range p₀) :
    α.ω x ≠ 0 := by
  have hmer : ∀ y, @TauCeti.RiemannSurface.OneForm.MeromorphicAt S₀ _ α.complexCharts α.ω y :=
    fun y => @TauCeti.RiemannSurface.OneForm.HolomorphicAt.meromorphicAt S₀ _ α.complexCharts α.ω y
      (α.holomorphic y)
  have h1 := @TauCeti.RiemannSurface.OneForm.coeff_divisor S₀ _ α.complexCharts α.isRiemannSurface
    α.ω _ hmer x
  have h2 : @TauCeti.RiemannSurface.OneForm.order S₀ _ α.complexCharts α.ω x ≠ ⊤ := fun h => by
    obtain ⟨y, hy⟩ := α.ne_zero
    have h3 := (@OneFormAux.order_eq_top_iff_eq_zero S₀ _ α.complexCharts α.isRiemannSurface α.ω _
      α.holomorphic x).1 h
    exact hy (congrFun h3 y)
  refine (@TauCeti.RiemannSurface.OneForm.HolomorphicAt.order_eq_zero_iff S₀ _ α.complexCharts α.ω x
    α.isRiemannSurface (α.holomorphic x)).1 ?_
  rw [α.divisor_eq] at h1
  have h4 : TauCeti.AlgebraicGeometry.WeilDivisor.coeff (∑ i : Fin m, (κ i : ℤ) •
      TauCeti.AlgebraicGeometry.WeilDivisor.ofPoint (p₀ i)) x = 0 := by
    have hadd : ∀ s : Finset (Fin m), TauCeti.AlgebraicGeometry.WeilDivisor.coeff
        (∑ i ∈ s, (κ i : ℤ) • TauCeti.AlgebraicGeometry.WeilDivisor.ofPoint (p₀ i)) x = 0 := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert i s hi ih =>
        have : p₀ i ≠ x := fun h => hx ⟨i, h⟩
        rw [Finset.sum_insert hi, TauCeti.AlgebraicGeometry.WeilDivisor.coeff_add, ih,
          TauCeti.AlgebraicGeometry.WeilDivisor.coeff_zsmul]
        simp [this.symm]
    exact hadd _
  rw [h4] at h1
  exact ((WithTop.untop₀_eq_zero).1 h1.symm).resolve_right h2

/-- the real covector is injective off the marked points -/
theorem covector_inj (α : TranslationStructure S₀ p₀ κ) {x : S₀} (hx : x ∉ range p₀)
    {v : TangentSpace 𝓘(ℝ, ℂ) x} (hv : α.complexCovector x v = 0) : v = 0 := by
  have h1 := @ContMDiffAt.mdifferentiableAt ℝ _ ℂ _ _ ℂ _ 𝓘(ℝ, ℂ) S₀ _ bc ℂ _ _ ℂ _ 𝓘(ℝ, ℂ) S₀ _
    α.complexCharts id x 1 (α.contMDiff_id_toComplex x) one_ne_zero
  have h1' := @MDifferentiableAt.hasMFDerivAt ℝ _ ℂ _ _ ℂ _ 𝓘(ℝ, ℂ) S₀ _ bc ℂ _ _ ℂ _ 𝓘(ℝ, ℂ) S₀ _
    α.complexCharts id x h1
  have h2 := @ContMDiffAt.mdifferentiableAt ℝ _ ℂ _ _ ℂ _ 𝓘(ℝ, ℂ) S₀ _ α.complexCharts ℂ _ _ ℂ _
    𝓘(ℝ, ℂ) S₀ _ bc id x 1 (α.contMDiff_id_fromComplex x) one_ne_zero
  have h2' := @MDifferentiableAt.hasMFDerivAt ℝ _ ℂ _ _ ℂ _ 𝓘(ℝ, ℂ) S₀ _ α.complexCharts ℂ _ _ ℂ _
    𝓘(ℝ, ℂ) S₀ _ bc id x h2
  have h3 := @HasMFDerivAt.comp ℝ _ ℂ _ _ ℂ _ 𝓘(ℝ, ℂ) S₀ _ bc ℂ _ _ ℂ _ 𝓘(ℝ, ℂ) S₀ _
    α.complexCharts ℂ _ _ ℂ _ 𝓘(ℝ, ℂ) S₀ _ bc id x id _ _ h2' h1'
  have h4 : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (id : S₀ → S₀) x
    (ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, ℂ) x)) := hasMFDerivAt_id x
  have h5 := hasMFDerivAt_unique h3 h4
  -- the covector is `ω x ≠ 0` applied to `d id v`
  set w : ℂ := @mfderiv ℝ _ ℂ _ _ ℂ _ 𝓘(ℝ, ℂ) S₀ _ bc ℂ _ _ ℂ _ 𝓘(ℝ, ℂ) S₀ _ α.complexCharts id x v
    with hw
  have h6 : (show ℂ →L[ℂ] ℂ from α.ω x) w = 0 := hv
  have h7 : w = 0 := by
    by_contra h0
    refine ω_ne_zero α hx ?_
    have h8 : (show ℂ →L[ℂ] ℂ from α.ω x) 1 = 0 := by
      have h9 : (show ℂ →L[ℂ] ℂ from α.ω x) (w • (1 : ℂ)) = w • (show ℂ →L[ℂ] ℂ from α.ω x) 1 :=
        map_smul _ _ _
      rw [smul_eq_mul, mul_one, h6] at h9
      exact (smul_eq_zero.1 h9.symm).resolve_left h0
    have h10 : (show ℂ →L[ℂ] ℂ from α.ω x) = 0 := ContinuousLinearMap.ext_ring h8
    exact h10
  have h11 := congrArg (fun L : ℂ →L[ℝ] ℂ => L v) h5
  have h12 : (show ℂ →L[ℝ] ℂ from @mfderiv ℝ _ ℂ _ _ ℂ _ 𝓘(ℝ, ℂ) S₀ _ α.complexCharts ℂ _ _ ℂ _
    𝓘(ℝ, ℂ) S₀ _ bc id x) w = v := h11
  rw [h7, map_zero] at h12
  exact h12.symm

/-! ## 3. The form in a chart of the base structure -/

/-- the covector of `α` as a real linear map -/
noncomputable def covL (α : TranslationStructure S₀ p₀ κ) (x : S₀) : ℂ →L[ℝ] ℂ :=
  (exists_local_prim α x).choose_spec.self_of_nhds.choose

lemma covL_apply (α : TranslationStructure S₀ p₀ κ) (x : S₀) (v : ℂ) :
    covL α x v = α.complexCovector x v :=
  (exists_local_prim α x).choose_spec.self_of_nhds.choose_spec.2 v

/-- the form of `α` read in a chart `c` of the base structure -/
noncomputable def eta (α : TranslationStructure S₀ p₀ κ) (c : OpenPartialHomeomorph S₀ ℂ) (z : ℂ) :
    ℂ →L[ℝ] ℂ :=
  (covL α (c.symm z)).comp (show ℂ →L[ℝ] ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) c.symm z)

lemma eta_apply (α : TranslationStructure S₀ p₀ κ) (c : OpenPartialHomeomorph S₀ ℂ) (z v : ℂ) :
    eta α c z v = α.complexCovector (c.symm z) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) c.symm z v) :=
  covL_apply α _ _

/-- the form has local primitives in the chart -/
theorem eta_local_prim (α : TranslationStructure S₀ p₀ κ) {c : OpenPartialHomeomorph S₀ ℂ}
    (hc : c ∈ atlas ℂ S₀) {z : ℂ} (hz : z ∈ c.target) :
    ∃ F : ℂ → ℂ, ∀ᶠ w in 𝓝 z, HasFDerivAt F (eta α c w) w := by
  obtain ⟨f, hf⟩ := exists_local_prim α (c.symm z)
  refine ⟨f ∘ c.symm, ?_⟩
  filter_upwards [(c.continuousAt_symm hz).eventually hf, c.open_target.mem_nhds hz] with w hw hwt
  obtain ⟨L, hL, hLv⟩ := hw
  have h1 : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) c.symm w := mdifferentiableAt_atlas_symm hc hwt
  have h2 := (HasMFDerivAt.comp w hL h1.hasMFDerivAt).hasFDerivAt
  refine h2.congr_fderiv ?_
  exact ContinuousLinearMap.ext fun v => (hLv _).trans (eta_apply α c w v).symm

omit [T2Space S₀] [CompactSpace S₀] [ConnectedSpace S₀] in
/-- `d c.symm` is injective on the target -/
lemma mfderiv_symm_inj {c : OpenPartialHomeomorph S₀ ℂ} (hc : c ∈ atlas ℂ S₀) {z : ℂ}
    (hz : z ∈ c.target) {v : ℂ}
    (hv : (show ℂ →L[ℝ] ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) c.symm z) v = 0) : v = 0 := by
  have h1 : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) c.symm z := mdifferentiableAt_atlas_symm hc hz
  have h2 : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) c (c.symm z) :=
    mdifferentiableAt_atlas hc (c.map_target hz)
  let A : ℂ →L[ℝ] ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) c (c.symm z)
  let B : ℂ →L[ℝ] ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) c.symm z
  have h3 : HasFDerivAt (c ∘ c.symm) (A.comp B) z :=
    (HasMFDerivAt.comp z h2.hasMFDerivAt h1.hasMFDerivAt).hasFDerivAt
  have h4 : HasFDerivAt (c ∘ c.symm) (ContinuousLinearMap.id ℝ ℂ) z :=
    (hasFDerivAt_id z).congr_of_eventuallyEq (by
      filter_upwards [c.open_target.mem_nhds hz] with w hw using c.right_inv hw)
  have h5 := congrArg (fun L : ℂ →L[ℝ] ℂ => L v) (h3.unique h4)
  have h6 : A (B v) = v := h5
  have h7 : B v = 0 := hv
  rw [h7, map_zero] at h6
  exact h6.symm

lemma eta_inj (α : TranslationStructure S₀ p₀ κ) {c : OpenPartialHomeomorph S₀ ℂ}
    (hc : c ∈ atlas ℂ S₀) {z : ℂ} (hz : z ∈ c.target) (hp : c.symm z ∉ range p₀) {v : ℂ}
    (hv : eta α c z v = 0) : v = 0 := by
  rw [eta_apply] at hv
  exact mfderiv_symm_inj hc hz (covector_inj α hp hv)

end Sat10Top
end RationalBilliards
